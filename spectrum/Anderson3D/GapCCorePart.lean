import Anderson3D.GapCCoreFields
import Anderson3D.GapCGlueCore
import Anderson3D.GapCRowBuf

/-!
# Part C, commit core, part 4: `ResetPart` and the commit family

* `StoredReset` : the stored values of the second reset (`rs`, `rs_const`, `rs_near`). This is the
  only input left open here.
* `resetPart_of_rows` : `GapCGlue.ResetPart` for any installed set, failed set and cuts, from
  `CommitRows`, the active fraction, invertibility of the terminal block, and the mid-stage predicate
  at every energy off the cuts. The origin of `CommitRows` does not enter.
* `resetPart_of_buf` : the same for `V = clrV`, `F = clrF`, when the cuts contain `GapCRow.poleCuts`.
* `exists_commitFamily` : the commit family of the assembly for all small `σ` and every horizon.
-/

namespace Anderson3D.GapCCore

open Set
open Anderson3D Anderson3D.StageState Anderson3D.StageTrans Anderson3D.SweepReset
open Anderson3D.HeatExec Anderson3D.Multiscale Anderson3D.Multiscale.MasterRepair3
open Anderson3D.GapBIn Anderson3D.GapCGlue Anderson3D.GapCLegal Anderson3D.GapALegal
open Anderson3D.GapCRow Anderson3D.GapAReset2 Anderson3D.FullAssemblyRepaired3
open Anderson3D.FullAssemblyRepaired (bandP)
open Anderson3D.Stage0Discharge AndersonTools

noncomputable section

variable {P : ScaleParams} {H : HorizonConfig P}
  {PrivCoord : Type} [Fintype PrivCoord] [DecidableEq PrivCoord]
  {PrivVal : PrivCoord → Type} [∀ c, Fintype (PrivVal c)] [∀ c, DecidableEq (PrivVal c)]

/-- Ball radius of the second reset at stage `s + 1`. -/
def coreRad (H : HorizonConfig P) (K : ℝ) (s : ℕ) : ℝ := 1 / (K * Real.log (2 / H.clock (s + 1)))

/-- **Stored values of the second reset** for given installed set, failed set, cuts and ball radius:
constant on the cells and within `t^5000` of the exact root. -/
structure StoredReset (ω : FullOmega H.L H.m PrivCoord PrivVal) (s : ℕ)
    (pre : StageTransitionOutput P H (fullOmegaTrueSign ω) s) (V F : ℝ → Finset (Torus3D H.L))
    (cuts : Finset ℝ) (b : ℝ) where
  rs : ℝ → Torus3D H.L → ℂ
  rs_const : ∀ E₁ ∈ Set.Ioo P.u P.v, ∀ E₂ ∈ Set.Ioo P.u P.v, Replay.sameCell cuts E₁ E₂ →
    rs E₁ = rs E₂
  rs_near : ∀ E ∈ Set.Ioo P.u P.v, E ∉ (cuts : Set ℝ) →
    ∀ i : {x // x ∈ (cst P.σ (fullOmegaTrueSign ω) (pre.nextState E) (V E) (F E)).activeSet},
    ‖rs E i.1 - (((cst P.σ (fullOmegaTrueSign ω) (pre.nextState E) (V E) (F E)).site i.1).rExact +
      secondResetZ (P := P) (H := H) b (fullOmegaTrueSign ω) (pre.nextState E) (V E) (F E) i)‖ ≤
        (pre.nextState E).t ^ (5000 : ℕ)

/-- **What `core_clause` provides**, as a property of the constants `K`, `Cθ`, `t₀` chosen from the
reference parameters `P₀`. -/
def CoreConsts (P₀ : ScaleParams) (C_out C₁ K Cθ t₀ : ℝ) : Prop :=
  ∀ (P : ScaleParams) (_ : ParEq P₀ P) (H : HorizonConfig P) (I : Buf0.Incl P) (π : Buf0.Par) (s : ℕ)
    (η : Torus3D H.L → Bool) (st : GlobalStageState H.L) (V F : Finset (Torus3D H.L))
    (leaf : Torus3D H.L → Prop) (ε₀ : ℝ),
    H.clock s ≤ t₀ → CommitRows P H η st V F leaf C_out →
    H.L ^ 3 ≤ 2 * (cst P.σ η st V F).activeSet.card →
    IsUnit (termBlockReal (cst P.σ η st V F)).det →
    BufferedLegal P H (Buf0.BfMid P H I π) (s + 1) η st → midRoom P H π C₁ (s + 1) η st →
    Buf0.AllRooms P H I π s ε₀ → Cθ * rootEps st.t ≤ ε₀ →
    ∃ (C : PreCommitCore (bufP (Buf0.Bf P H I π) (Buf0.Bf_ord P H I π) (s + 1))
        (bufH H (Buf0.Bf_ord P H I π) (s + 1)) η s st V F
        ((Buf0.BfMid P H I π).c_r (s + 1)) ((Buf0.BfMid P H I π).C_r (s + 1))
        ((Buf0.BfMid P H I π).c_A (s + 1)) ((Buf0.BfMid P H I π).C_A (s + 1)))
      (R_F C_inv : ℝ),
      SecondResetInputs C R_F (1 / (K * Real.log (2 / st.t))) C_inv
        ((Buf0.BfMid P H I π).c_κ (s + 1)) ((Buf0.BfMid P H I π).C_κ (s + 1)) ∧
      C.θ₂ ≤ ε₀ ∧
      (2 * (Buf0.Bf P H I π).M_aux (s + 1) + 2 * st.t * (Buf0.BfMid P H I π).C_r (s + 1) +
        st.t * C.θ₂) * C.θ₂ ≤ ε₀ ∧
      (1 - (5 + 12 * ((Buf0.BfMid P H I π).C_r (s + 1) / (Buf0.BfMid P H I π).c_r (s + 1)) ^ 2) *
        (C.θ₂ / (Buf0.BfMid P H I π).c_r (s + 1)))⁻¹ * C.C_sharp_comm ≤ csLevel P π (s + 1)

theorem exists_coreConsts (P₀ : ScaleParams) {C_out C₁ : ℝ} (hCo : 0 ≤ C_out) (hC₁ : 0 ≤ C₁)
    (hgap : stage0Csharp (bandDelta P₀.u P₀.v) < P₀.C_sharp) :
    ∃ K : ℝ, 0 < K ∧ ∃ Cθ : ℝ, 0 < Cθ ∧ ∃ t₀ : ℝ, 0 < t₀ ∧ t₀ ≤ 1 / 4 ∧
      CoreConsts P₀ C_out C₁ K Cθ t₀ := core_clause P₀ hCo hC₁ hgap

variable {I : Buf0.Incl P} {π : Buf0.Par} {ω : FullOmega H.L H.m PrivCoord PrivVal}

/-- **`ResetPart` from `CommitRows` and the mid-stage clauses**, for any installed set, failed set and
cuts. -/
def resetPart_of_rows {P₀ : ScaleParams} {C_out C₁ K Cθ t₀ : ℝ} (hK : CoreConsts P₀ C_out C₁ K Cθ t₀)
    (N : ParEq P₀ P) {s : ℕ} (hcl : H.clock s ≤ t₀)
    (pre : StageTransitionOutput P H (fullOmegaTrueSign ω) s) {V F : ℝ → Finset (Torus3D H.L)}
    {cuts : Finset ℝ} (hcuts : pre.stageCuts ⊆ cuts) {leaf : Torus3D H.L → Prop} {ε₀ : ℝ}
    (hR : Buf0.AllRooms P H I π s ε₀) (hε : Cθ * rootEps (H.clock (s + 1)) ≤ ε₀)
    (hrows : ∀ E ∈ Set.Ioo P.u P.v, E ∉ cuts → Nonempty (CommitRows P H (fullOmegaTrueSign ω)
      (pre.nextState E) (V E) (F E) leaf C_out))
    (hfrac : ∀ E ∈ Set.Ioo P.u P.v, E ∉ cuts → H.L ^ 3 ≤
      2 * (cst P.σ (fullOmegaTrueSign ω) (pre.nextState E) (V E) (F E)).activeSet.card)
    (hTT : ∀ E ∈ Set.Ioo P.u P.v, E ∉ cuts →
      IsUnit (termBlockReal (cst P.σ (fullOmegaTrueSign ω) (pre.nextState E) (V E) (F E))).det)
    (hbuf : ∀ E ∈ Set.Ioo P.u P.v, E ∉ pre.stageCuts → BufferedLegal P H (Buf0.BfMid P H I π) (s + 1)
      (fullOmegaTrueSign ω) (pre.nextState E))
    (hroom : ∀ E ∈ Set.Ioo P.u P.v, E ∉ pre.stageCuts →
      midRoom P H π C₁ (s + 1) (fullOmegaTrueSign ω) (pre.nextState E))
    (S : StoredReset ω s pre V F cuts (coreRad H K s)) : ResetPart I π ω s pre V F cuts ε₀ where
  rs := S.rs
  b := coreRad H K s
  rs_const := S.rs_const
  core := fun E hE hc => by
    have hc' : E ∉ cuts := by exact_mod_cast hc
    have hF : E ∉ pre.stageCuts := fun h => hc' (hcuts h)
    have hb := hbuf E hE hF
    have ht : (pre.nextState E).t = H.clock (s + 1) := by rw [hb.legal.t_eq, hb.stage_eq]
    obtain ⟨R⟩ := hrows E hE hc'
    have h := hK P N H I π s (fullOmegaTrueSign ω) (pre.nextState E) (V E) (F E) leaf ε₀ hcl R
      (hfrac E hE hc') (hTT E hE hc') hb (hroom E hE hF) hR (by rw [ht]; exact hε)
    have hrad : 1 / (K * Real.log (2 / (pre.nextState E).t)) = coreRad H K s := by rw [ht]; rfl
    rw [hrad] at h
    exact h
  rs_near := S.rs_near

/-- **`ResetPart` for the installed and failed sets of the glue**, from the mid-stage buffer. The cuts
contain the terminal poles `poleCuts`. -/
def resetPart_of_buf {P₀ : ScaleParams} {C C₁ K Cθ t₀ : ℝ} (hK : CoreConsts P₀ (cOut P C) C₁ K Cθ t₀)
    (N : ParEq P₀ P) {C_ord c_o : ℝ} {Qmx : FamPred H PrivCoord PrivVal} {s : Fin H.m}
    (hcl : H.clock s.val ≤ t₀) (hNum : InstallNumerics P H (stdScales H C_ord c_o))
    (h4 : H.clock 0 ≤ 1 / 4) (hok : HeatEntryClockOK P (H.clock (s.val + 1)))
    (hJ : s.val + 1 ≤ H.J_clear) (hS : RowSmall P (H.clock (s.val + 1)))
    (hT : RowTail P (H.clock (s.val + 1))) (hC : 0 ≤ C)
    (pre : StageTransitionOutput P H (fullOmegaTrueSign ω) s.val)
    (hb : bufMidC I π C_ord c_o (ExtraQm π C₁ Qmx) (s.val + 1) ω pre.nextState pre.stageCuts)
    {node : Torus3D H.L → Finset ℝ} {B0 : ℕ} (hrc : RecConst pre node) {extra : Finset ℝ}
    (hpole : poleCuts pre node B0 C ⊆ extra) {ε₀ : ℝ} (hR : Buf0.AllRooms P H I π s.val ε₀)
    (hε : Cθ * rootEps (H.clock (s.val + 1)) ≤ ε₀)
    (S : StoredReset ω s.val pre (clrV pre node B0 C (clrCuts pre node B0 ∪ extra))
      (clrF pre node B0 C (clrCuts pre node B0 ∪ extra)) (clrCuts pre node B0 ∪ extra)
      (coreRad H K s.val)) :
    ResetPart I π ω s.val pre (clrV pre node B0 C (clrCuts pre node B0 ∪ extra))
      (clrF pre node B0 C (clrCuts pre node B0 ∪ extra)) (clrCuts pre node B0 ∪ extra) ε₀ :=
  resetPart_of_rows (leaf := fun _ => True) hK N hcl pre
    (stageCuts_sub_clrCuts.trans Finset.subset_union_left) hR hε
    (fun _ hE hc => commitRows_of_buf hNum h4 hok hJ hS hT hb hrc hC Finset.subset_union_left hE hc)
    (fun _ hE hc => (clr_geometry hNum h4 hok hJ hb hrc Finset.subset_union_left hE hc).2)
    (fun _ hE hc => termBlock_of_poleCuts hb.1.2 hrc Finset.subset_union_left hE hc
      fun h => hc (Finset.mem_union_right _ (hpole h)))
    (fun E hE hF => (hb.1.1 E hE (by exact_mod_cast hF)).1.buf)
    (fun E hE hF => hb.2.room E hE (by exact_mod_cast hF)) S

end

end Anderson3D.GapCCore
