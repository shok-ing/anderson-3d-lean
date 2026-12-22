import Anderson3D.GapB3
import Anderson3D.GapB5

/-!
# Part B, section 6: Success-Side Export (for the commit step, Part C)

`AdaptiveHeat.completed_cell_satisfies_HeatClearingSuccessBounds` turns a completed heat branch
plus cell data into `StageState.HeatClearingSuccessBounds` at every energy of the cell.  On the
concrete process (`HeatExec.richRun`) the following hypotheses are discharged here:

* `T_ext ⊆ extCoords`, contact location `dist₁(x, B) ≤ t^{-4}` (`RichInvariant`),
* `|T_ext| < t^{-(1+e_h)}` off `concreteTotalNumFail` (`GapB5.richRun_counters_ok_of_not_fail`),
* damping of survivors and core, realness off `A₀ \ T_ext` (`RichInvariant.y_props`),
* the inverse identities and positive definiteness at the representative `E₀ = E_cur`
  (from the cell data at `E₀ ∈ [cellLo, cellHi]`, `RichInvariant.hcell_sub`).

The other hypotheses are collected, verbatim, in the named input `CompletedCellData`:
the representative exterior bounds `(2)` (`hrep_*`), the core-completion data
(`vB_tor`, `G_sharp`), and the across-cell Woodbury/score transfer `hcell` (cell reconstruction).
`GapBIn.completed_cell_success` (module `GapBIn16`) proves the success bounds without them.


`heat_success_of_not_mem_heatNumFail` states the export against `GapB.HeatTrialInputs`: off
`heatNumFail s y`, every completed branch of every heat-trial input at `(s, y)` satisfies
`HeatClearingSuccessBounds` on its whole cell, given `CompletedCellData` for that branch.
-/

namespace Anderson3D.GapB

open scoped BigOperators ENNReal NNReal Matrix ComplexOrder
open Filter MeasureTheory Set Topology
open Anderson3D
open Anderson3D.StageState
open Anderson3D.AdaptiveHeat
open Anderson3D.HeatScores
open Anderson3D.HeatDynamics
open Anderson3D.HeatExec
open Anderson3D.ResetGeom
open Anderson3D.Multiscale
open AndersonTools
open AndersonTools.Freedman
open AndersonTools.Replay
open AndersonTools.Traces

noncomputable section

/-- **Named input: completed-cell data** of a completed concrete heat branch state `r`
(hypotheses of `completed_cell_satisfies_HeatClearingSuccessBounds`,
with `T_ext = r.T_ext`, `y_pre = r.yCur`, cell `[r.cellLo, r.cellHi]`, representative `r.E_cur`). -/
structure CompletedCellData {L : ℕ} [NeZero L] (ctx : HeatExecCtx L) (r : RichHeatState ctx) where
  C_rep : ℝ
  hCrep : 0 ≤ C_rep
  α : ℝ
  hα : 0 < α
  /-- Core installation potential. -/
  vB_tor : Torus3D L → ℂ
  hvB_supp : ∀ x, x ∉ ctx.D.inp.B → vB_tor x = 0
  /-- Exterior change at the representative and the representative bounds `(2)`. -/
  ΔG₀ : Matrix (Torus3D L) (Torus3D L) ℂ
  hrep_sp : ∀ i ∈ ctx.D.inp.A0, ∀ j ∈ ctx.D.inp.A0,
    (1 + (torusL1Dist L i j : ℝ)) ^ betaPar * ‖ΔG₀ i j‖ ≤ C_rep * ctx.D.inp.t ^ (sPar / 2)
  hrep_l2 : ∀ i ∈ ctx.D.inp.A0,
    Real.sqrt (ctx.D.inp.t * ∑ j ∈ ctx.D.inp.A0, ‖ΔG₀ i j‖ ^ 2) ≤ C_rep * ctx.D.inp.t ^ (sPar / 2)
  hrep_l4 : ∀ i ∈ ctx.D.inp.A0,
    Real.sqrt (Real.sqrt (ctx.D.inp.t ^ 2 * ∑ j ∈ ctx.D.inp.A0, ‖ΔG₀ i j‖ ^ 4)) ≤
      C_rep * ctx.D.inp.t ^ (sPar / 2) * ctx.D.inp.t ^ ((1 + deltaPar) / 4)
  hrep_hs : ctx.D.inp.t * ∑ i ∈ ctx.D.inp.A0, ∑ j ∈ ctx.D.inp.A0, ‖ΔG₀ i j‖ ^ 2 ≤
    C_rep * ctx.D.inp.t ^ (-(1 + (1 / 2 : ℝ) * deltaPar))
  hrep_diag : ∃ a b₀ : Torus3D L → ℂ, (∀ i ∈ ctx.D.inp.A0, ΔG₀ i i = a i + b₀ i) ∧
    (∑ i ∈ ctx.D.inp.A0, ‖a i‖ ^ 2 ≤ C_rep * ctx.D.inp.t ^ (-(1 : ℝ) + (58 / 100 : ℝ) * deltaPar)) ∧
    (∀ i ∈ ctx.D.inp.A0, ‖b₀ i‖ ≤ C_rep * ctx.D.inp.t ^ ((31 / 100 : ℝ) * deltaPar))
  /-- Cell reconstruction: exterior changes, prestate and sharp inverses across the cell. -/
  ΔG : ℝ → Matrix (Torus3D L) (Torus3D L) ℂ
  G_pre : ℝ → Matrix {x // x ∈ ctx.D.inp.Q} {x // x ∈ ctx.D.inp.Q} ℂ
  G_sharp : ℝ → Matrix {x // x ∈ ctx.D.inp.Q} {x // x ∈ ctx.D.inp.Q} ℂ
  C_G : ℝ → ℝ
  C_Gs : ℝ → ℝ
  hM0 : (regMat (cutBoxX ctx.D.inp.Q r.yCur (qFilter ctx.D.inp.Q (ctx.D.inp.A0 \ (ctx.D.inp.B ∪ r.T_ext)))
      (qFilter ctx.D.inp.Q ctx.D.inp.B) (G_pre r.E_cur))
    (weightedGreenCol (cutBoxD ctx.D.inp.Q r.yCur) (qFilter ctx.D.inp.Q ctx.D.inp.B) (G_pre r.E_cur)) 0 α).PosDef
  /-- Completion score cap at the representative. -/
  hscore0 : ∀ i : {x // x ∈ qFilter ctx.D.inp.Q (ctx.D.inp.A0 \ (ctx.D.inp.B ∪ r.T_ext))},
    rowScore (cutBoxX ctx.D.inp.Q r.yCur (qFilter ctx.D.inp.Q (ctx.D.inp.A0 \ (ctx.D.inp.B ∪ r.T_ext)))
        (qFilter ctx.D.inp.Q ctx.D.inp.B) (G_pre r.E_cur))
      (weightedGreenCol (cutBoxD ctx.D.inp.Q r.yCur) (qFilter ctx.D.inp.Q ctx.D.inp.B) (G_pre r.E_cur))
      0 α hM0 i ≤ 2 * ctx.D.inp.t ^ (1 + ePar)
  /-- Across-cell transfer (Woodbury, score shift, core completion). -/
  hcell : ∀ E ∈ Set.Icc r.cellLo r.cellHi,
    (∀ i ∈ ctx.D.inp.A0, ∀ j ∈ ctx.D.inp.A0, ‖ΔG E i j - ΔG₀ i j‖ ≤ 2 * ctx.D.inp.t ^ (5500 : ℕ)) ∧
    0 ≤ C_G E ∧ 0 ≤ C_Gs E ∧ α * C_G E ≤ 1 ∧ α * C_Gs E ≤ 1 ∧
    Real.sqrt ((2 * |E - r.E_cur| * Real.sqrt (C_G E) / Real.sqrt α) ^ 2 + (|E - r.E_cur| * C_G E) ^ 2) ≤
      (1 / 8 : ℝ) * ctx.D.inp.t ^ (1 + ePar) ∧
    cutSchrodingerMat L ctx.D.inp.Q r.yCur E * G_pre E = 1 ∧
    G_pre E * cutSchrodingerMat L ctx.D.inp.Q r.yCur E = 1 ∧
    (cutSchrodingerMat L ctx.D.inp.Q r.yCur E +
      Matrix.diagonal (fun i : {x // x ∈ ctx.D.inp.Q} => vB_tor i.1)) * G_sharp E = 1 ∧
    G_sharp E * (cutSchrodingerMat L ctx.D.inp.Q r.yCur E +
      Matrix.diagonal (fun i : {x // x ∈ ctx.D.inp.Q} => vB_tor i.1)) = 1 ∧
    (G_sharp E)ᵀ = G_sharp E ∧ OpNormLe (G_pre E) (C_G E) ∧ OpNormLe (G_sharp E) (C_Gs E) ∧
    OpNormLe (scatteringMat (cutBoxD ctx.D.inp.Q r.yCur)
      (qFilter ctx.D.inp.Q (ctx.D.inp.A0 \ (ctx.D.inp.B ∪ r.T_ext))) (G_sharp E)) 1 ∧
    OpNormLe (weightedGreenCol (cutBoxD ctx.D.inp.Q r.yCur)
      (qFilter ctx.D.inp.Q (ctx.D.inp.A0 \ (ctx.D.inp.B ∪ r.T_ext))) (G_sharp E)) (Real.sqrt (C_Gs E)) ∧
    (regMat (cutBoxX ctx.D.inp.Q r.yCur (qFilter ctx.D.inp.Q (ctx.D.inp.A0 \ (ctx.D.inp.B ∪ r.T_ext)))
        (qFilter ctx.D.inp.Q ctx.D.inp.B) (G_pre E))
      (weightedGreenCol (cutBoxD ctx.D.inp.Q r.yCur) (qFilter ctx.D.inp.Q ctx.D.inp.B) (G_pre E)) 0 α).PosDef

/-- Core-change matrix extended by zero to the torus. -/
def CompletedCellData.DG {L : ℕ} [NeZero L] {ctx : HeatExecCtx L} {r : RichHeatState ctx}
    (d : CompletedCellData ctx r) (E : ℝ) : Matrix (Torus3D L) (Torus3D L) ℂ :=
  fun i j => if hi : i ∈ ctx.D.inp.Q then if hj : j ∈ ctx.D.inp.Q then
    (d.G_sharp E - d.G_pre E) ⟨i, hi⟩ ⟨j, hj⟩ else 0 else 0

/-- Output constant of the success bounds. -/
def CompletedCellData.C_out {L : ℕ} [NeZero L] {ctx : HeatExecCtx L} {r : RichHeatState ctx}
    (d : CompletedCellData ctx r) : ℝ :=
  max (2 * d.C_rep + 8) (10000 / (min ctx.D.c_D 1) ^ 4)

/-- **Completed concrete branch ⇒ success bounds on its whole cell.** Off `concreteTotalNumFail`,
a completed branch of the concrete heat process, given its `CompletedCellData`, satisfies
`HeatClearingSuccessBounds` at every energy of its cell. -/
theorem completed_branch_success {L : ℕ} [NeZero L] (ctx : HeatExecCtx L)
    (a : HeatBranchAddr ctx.M_init ctx.M_child ctx.J_max)
    (ω : {x // x ∈ ctx.D.extCoords} → Bool) (hω : ω ∉ concreteTotalNumFail ctx)
    (hcomp : (richRun ctx a ctx.N ω).status = .completed)
    (d : CompletedCellData ctx (richRun ctx a ctx.N ω)) :
    ∀ E ∈ Set.Icc (richRun ctx a ctx.N ω).cellLo (richRun ctx a ctx.N ω).cellHi,
      StageState.HeatClearingSuccessBounds L ctx.D.inp (richRun ctx a ctx.N ω).T_ext
        (d.ΔG E) (d.DG E) d.C_out := by
  have hr : RichInvariant ctx (richRun ctx a ctx.N ω) := richRun_invariant ctx a ctx.N ω
  have hnd : (richRun ctx a ctx.N ω).status ≠ .deadBranch := by rw [hcomp]; decide
  have hωa : ω ∉ concreteBranchFail ctx a := fun h => hω (Set.mem_iUnion.mpr ⟨a, h⟩)
  have hcnt := (richRun_counters_ok_of_not_fail ctx a hωa).2.2.2.2
  have hy := hr.y_props ctx
  have hE₀ : (richRun ctx a ctx.N ω).E_cur ∈ Set.Icc (richRun ctx a ctx.N ω).cellLo (richRun ctx a ctx.N ω).cellHi := (hr.hcell_sub hnd).2.2.2.2
  have hc0 := d.hcell (richRun ctx a ctx.N ω).E_cur hE₀
  have hT_disjB : ∀ x ∈ ctx.D.inp.B, x ∉ (richRun ctx a ctx.N ω).T_ext := fun x hxB hxT =>
    (Finset.mem_sdiff.mp (hr.hT_sub hxT)).2 hxB
  intro E hE
  exact completed_cell_satisfies_HeatClearingSuccessBounds ctx.D ctx.ht1 (richRun ctx a ctx.N ω).T_ext (richRun ctx a ctx.N ω).yCur d.vB_tor
    (richRun ctx a ctx.N ω).cellLo (richRun ctx a ctx.N ω).cellHi (richRun ctx a ctx.N ω).E_cur d.hCrep d.hα hr.hT_sub hcnt hr.hT_loc
    (fun x hx => (hy.2.2 x (Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hx).1,
      fun hxT => (Finset.mem_sdiff.mp hx).2 (Finset.mem_union_right _ hxT)⟩)).1)
    (fun x hxB => (hy.2.2 x (Finset.mem_sdiff.mpr ⟨ctx.D.inp.hB_sub_A0 hxB, hT_disjB x hxB⟩)).1)
    hy.2.1 d.hvB_supp d.ΔG₀ d.hrep_sp d.hrep_l2 d.hrep_l4 d.hrep_hs d.hrep_diag d.ΔG d.G_pre
    d.G_sharp d.C_G d.C_Gs hc0.2.2.2.2.2.2.1 hc0.2.2.2.2.2.2.2.1 d.hM0 d.hscore0 d.hcell E hE

/-- **Success-side export against the heat-trial input map.** Off `heatNumFail s y` at a clearing
stage, every completed branch of every heat-trial input at `(s, y)` along `ω` (with its
`CompletedCellData`) satisfies `HeatClearingSuccessBounds` at every energy of its cell. -/
theorem heat_success_of_not_mem_heatNumFail {P : ScaleParams} {H : HorizonConfig P}
    {PrivCoord : Type} [Fintype PrivCoord] [DecidableEq PrivCoord]
    {PrivVal : PrivCoord → Type} [∀ c, Fintype (PrivVal c)] [∀ c, DecidableEq (PrivVal c)]
    {P_priv : Replay.FiniteProductSpace PrivCoord PrivVal} {privSite : PrivCoord → Torus3D H.L}
    {sw : SweepResetExecContract P H PrivCoord PrivVal P_priv privSite} {K : HeatConsts}
    (I : HeatTrialInputs P H PrivCoord PrivVal P_priv privSite sw K)
    {s : Fin H.m} {y : Torus3D H.L} (hJ : s.val + 1 ≤ H.J_clear)
    {ω : FullOmega H.L H.m PrivCoord PrivVal} (hω : ω ∉ I.heatNumFail s y)
    {ctx : HeatExecCtx H.L} (hctx : ctx ∈ I.inputs s y ω)
    (a : HeatBranchAddr ctx.M_init ctx.M_child ctx.J_max)
    (hcomp : (richRun ctx a ctx.N (fun x => fullOmegaTrueSign ω x.1)).status = .completed)
    (d : CompletedCellData ctx (richRun ctx a ctx.N (fun x => fullOmegaTrueSign ω x.1))) :
    ∀ E ∈ Set.Icc (richRun ctx a ctx.N (fun x => fullOmegaTrueSign ω x.1)).cellLo
        (richRun ctx a ctx.N (fun x => fullOmegaTrueSign ω x.1)).cellHi,
      StageState.HeatClearingSuccessBounds H.L ctx.D.inp
        (richRun ctx a ctx.N (fun x => fullOmegaTrueSign ω x.1)).T_ext (d.ΔG E) (d.DG E) d.C_out :=
  completed_branch_success ctx a _ (HeatTrialInputs.not_trialFail_of_not_mem_heatNumFail I hJ hω hctx)
    hcomp d

end

end Anderson3D.GapB
