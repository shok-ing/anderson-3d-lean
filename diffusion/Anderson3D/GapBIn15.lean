import Anderson3D.GapBIn14
import Anderson3D.GapCGlueRule

/-!
# Part B inputs, section 15: every other failure of the test is a numerical failure

* `run_accept` : off `concreteTotalNumFail`, a branch which is neither dead nor stopped spatially is
  accepted at time `N` (`Accept C`, `C ≥ 1/5`).
* `accept_of_not_heatNumFail`, `otherFails` : the same for the contexts of `mkHeatTrialInputs` and the
  true signs of the run, off `heatNumFail`; this is the input `GapCGlue.OtherFails` of the clearing rule.
* `clearing_leaf_heat` : a component whose decision installs nothing has a birth leaf within `t^{-8}`,
  without any hypothesis on the outcome of the heat run.
-/

namespace Anderson3D.GapBIn

open Set
open Anderson3D
open Anderson3D.StageState
open Anderson3D.StageTrans
open Anderson3D.AdaptiveHeat
open Anderson3D.HeatExec
open Anderson3D.ResetGeom
open Anderson3D.Multiscale
open Anderson3D.GapB
open AndersonTools
open AndersonTools.Freedman

noncomputable section

/-- **Outcome of a branch off the numerical failure event.** -/
theorem run_accept {L : ℕ} [NeZero L] (ctx : HeatExecCtx L) {C : ℝ} (hC : 1 / 5 ≤ C)
    {ω : {x // x ∈ ctx.D.extCoords} → Bool} (hω : ω ∉ concreteTotalNumFail ctx) (a : Addr ctx)
    (hnd : (richRun ctx a ctx.N ω).status ≠ .deadBranch)
    (hns : (richRun ctx a ctx.N ω).status ≠ .spatialFail) : Accept C (richRun ctx a ctx.N ω) := by
  have hωa : ω ∉ concreteBranchFail ctx a := fun h => hω (Set.mem_iUnion.mpr ⟨a, h⟩)
  have h1 := richRun_counters_ok_of_not_fail ctx a hωa
  have h2 := richRun_no_numFail_of_not_fail ctx a hωa ctx.N le_rfl
  have hc : (richRun ctx a ctx.N ω).status = .completed := by
    have h3 := h1.2.2.2.1
    cases h : (richRun ctx a ctx.N ω).status <;> simp_all
  exact ⟨hc, h1.2.2.2.2, (completed_exteriorBounds ctx hc hωa hC).test (by linarith only [hC])⟩

section Inputs

variable {P : ScaleParams} {H : HorizonConfig P}
    {PrivCoord : Type} [Fintype PrivCoord] [DecidableEq PrivCoord]
    {PrivVal : PrivCoord → Type} [∀ c, Fintype (PrivVal c)] [∀ c, DecidableEq (PrivVal c)]
    {P_priv : Replay.FiniteProductSpace PrivCoord PrivVal} {privSite : PrivCoord → Torus3D H.L}

/-- Off `heatNumFail`, a run of the inputs which is neither dead nor stopped spatially is accepted. -/
theorem accept_of_not_heatNumFail {sw : SweepResetExecContract P H PrivCoord PrivVal P_priv privSite}
    {K : HeatConsts} (I : HeatTrialInputs P H PrivCoord PrivVal P_priv privSite sw K) {C : ℝ} (hC : 1 / 5 ≤ C)
    {s : Fin H.m} {y : Torus3D H.L} (hJ : s.val + 1 ≤ H.J_clear) {ω : FullOmega H.L H.m PrivCoord PrivVal}
    (hω : ω ∉ I.heatNumFail s y) {ctx : HeatExecCtx H.L} (hctx : ctx ∈ I.inputs s y ω) (a : Addr ctx)
    (hnd : (richRun ctx a ctx.N (reps ctx ω)).status ≠ .deadBranch)
    (hns : (richRun ctx a ctx.N (reps ctx ω)).status ≠ .spatialFail) :
    Accept C (richRun ctx a ctx.N (reps ctx ω)) :=
  run_accept ctx hC (HeatTrialInputs.not_trialFail_of_not_mem_heatNumFail I hJ hω hctx) a hnd hns

variable {pre : ∀ (ω : FullOmega H.L H.m PrivCoord PrivVal) (s : Fin H.m),
      StageTransitionOutput P H (fullOmegaTrueSign ω) s.val}

/-- **`OtherFails` for every trial family with the inputs `heatInputs`.** -/
theorem otherFails {sw : SweepResetExecContract P H PrivCoord PrivVal P_priv privSite} {K : HeatConsts}
    (I : HeatTrialInputs P H PrivCoord PrivVal P_priv privSite sw K)
    {node : FullOmega H.L H.m PrivCoord PrivVal → Fin H.m → Torus3D H.L → Finset ℝ} {B0 : ℕ}
    (hI : I.inputs = heatInputs pre node B0) {C : ℝ} (hC : 1 / 5 ≤ C) :
    GapCGlue.OtherFails pre node B0 C I.heatNumFail := fun ω s y ctx hctx a hnd hns hA => by
  by_contra hω
  have hJ := ((mem_heatInputs pre node B0).mp hctx).1
  exact hA (accept_of_not_heatNumFail I hC hJ hω (hI ▸ hctx) a hnd hns)

variable (sw : SweepResetExecContract P H PrivCoord PrivVal P_priv privSite)
    (hrep : PostSweepReplay P H PrivCoord PrivVal privSite pre (swNode sw))
    (hok : ∀ s : Fin H.m, s.val + 1 ≤ H.J_clear → HeatEntryClockOK P (H.clock (s.val + 1))) {B0 : ℕ}

/-- **`OtherFails` for the inputs of the run.** -/
theorem otherFails_run {C : ℝ} (hC : 1 / 5 ≤ C) :
    GapCGlue.OtherFails pre (swNode sw) B0 C (mkHeatTrialInputs sw hrep hok B0).heatNumFail :=
  otherFails _ rfl hC

/-- **Birth leaf of a component whose decision installs nothing.** -/
theorem clearing_leaf_heat {C : ℝ} (hC : 1 / 5 ≤ C) (hlam : H.lam ≤ (heatConstsOf P B0).lamStar)
    (hsmall : H.clock 0 ≤ (heatConstsOf P B0).tStar) (hBR : BPar ≤ B0) {Cχ : ℝ} (hCχ : 10 ≤ Cχ)
    (h4 : H.clock 0 ≤ 1 / 4) {s : Fin H.m} (hJ : s.val + 1 ≤ H.J_clear)
    {ω : FullOmega H.L H.m PrivCoord PrivVal} {E : ℝ} (hE : E ∈ Ioo P.u P.v)
    (hF : E ∉ (pre ω s).stageCuts) {B : Finset (Torus3D H.L)}
    (hB : B ∈ eligibleSmallComponents ((pre ω s).nextState E)
      (clearingRConn ((pre ω s).nextState E).t)) (hU : E ∉ swNode sw ω s (compAnchor B))
    (hV : (runDec pre (swNode sw) B0 C ω s E (compAnchor B)).V = ∅) :
    ∃ b ∈ B, ∃ z, (torusL1Dist H.L b z : ℝ) ≤ ((pre ω s).nextState E).t ^ (-(8 : ℝ)) ∧
      (ω ∈ (mkHeatTrialInputs sw hrep hok B0).heatNumFail s z ∨ (H.clock (s.val + 1) ^ aPar < H.lam ∧
        fullOmegaFlips ω ∈ spatialCountAlarmFlipEvent H.L H.m (s.val + 1)
          (Nat.ceil (Cχ * H.clock (s.val + 1) ^ (-chiPar))) z)) :=
  GapCGlue.clearing_leaf hrep hok (le_trans (by norm_num) hC) hlam hsmall hBR hCχ h4
    (otherFails_run sw hrep hok hC) hJ hE hF hB hU hV

end Inputs

end

end Anderson3D.GapBIn
