import Anderson3D.GapBIn15

/-!
# Part B inputs, section 16: completed cells and the outcome at an eligible component

* `completed_cell_success` : off `concreteBranchFail`, a branch completed at time `N` satisfies
  `HeatClearingSuccessBounds` at every energy of its exit region, with no further hypothesis (this
  replaces the hypotheses of `CompletedCellData`).
* `clearing_trichotomy` : at an eligible component, off the cuts, either the followed run is installed
  with the success bounds, or the sample is in `heatNumFail` at the anchor, or the run stops spatially.
* `exists_clockOK_thresh` : the clock hypothesis of `mkHeatTrialInputs` holds if the first clock is small.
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

/-- **Completed cells.** -/
theorem completed_cell_success {L : ℕ} [NeZero L] (ctx : HeatExecCtx L) {a : Addr ctx}
    {ω : {x // x ∈ ctx.D.extCoords} → Bool} (hω : ω ∉ concreteBranchFail ctx a)
    (hc : (richRun ctx a ctx.N ω).status = .completed) {E : ℝ}
    (hE : E ∈ exitRegion (richRun ctx a ctx.N ω)) :
    HeatClearingSuccessBounds L ctx.D.inp (richRun ctx a ctx.N ω).T_ext
      (extChange (richRun ctx a ctx.N ω) E) (coreChange (richRun ctx a ctx.N ω) E)
      (max (2 * (1 / 5) + 8) (10000 / (min ctx.D.c_D 1) ^ 4)) :=
  completed_exit_success (richRun_invariant ctx a ctx.N ω) hc
    (richRun_counters_ok_of_not_fail ctx a hω).2.2.2.2 (by norm_num)
    (completed_exteriorBounds ctx hc hω le_rfl) hE

variable {P : ScaleParams} {H : HorizonConfig P}
    {PrivCoord : Type} [Fintype PrivCoord] [DecidableEq PrivCoord]
    {PrivVal : PrivCoord → Type} [∀ c, Fintype (PrivVal c)] [∀ c, DecidableEq (PrivVal c)]
    {P_priv : Replay.FiniteProductSpace PrivCoord PrivVal} {privSite : PrivCoord → Torus3D H.L}
    {pre : ∀ (ω : FullOmega H.L H.m PrivCoord PrivVal) (s : Fin H.m),
      StageTransitionOutput P H (fullOmegaTrueSign ω) s.val}
    (sw : SweepResetExecContract P H PrivCoord PrivVal P_priv privSite)
    (hrep : PostSweepReplay P H PrivCoord PrivVal privSite pre (swNode sw))
    (hok : ∀ s : Fin H.m, s.val + 1 ≤ H.J_clear → HeatEntryClockOK P (H.clock (s.val + 1))) {B0 : ℕ}

/-- **The three outcomes at an eligible component.** -/
theorem clearing_trichotomy {C : ℝ} (hC : 1 / 5 ≤ C) (hlam : H.lam ≤ (heatConstsOf P B0).lamStar)
    (hsmall : H.clock 0 ≤ (heatConstsOf P B0).tStar) {s : Fin H.m} (hJ : s.val + 1 ≤ H.J_clear)
    {ω : FullOmega H.L H.m PrivCoord PrivVal} {E : ℝ} (hE : E ∈ Ioo P.u P.v)
    (hF : E ∉ (pre ω s).stageCuts) {B : Finset (Torus3D H.L)}
    (hB : B ∈ eligibleSmallComponents ((pre ω s).nextState E)
      (clearingRConn ((pre ω s).nextState E).t)) (hU : E ∉ swNode sw ω s (compAnchor B)) :
    ∃ ctx ∈ (mkHeatTrialInputs sw hrep hok B0).inputs s (compAnchor B) ω, ∃ a : Addr ctx,
      E ∈ Ioo ctx.D.E_lo ctx.D.E_hi ∧ BoxOfState P H ((pre ω s).nextState E) B ctx.D.inp ∧
      ((runDec pre (swNode sw) B0 C ω s E (compAnchor B) =
            ⟨B ∪ (richRun ctx a ctx.N (reps ctx ω)).T_ext, ∅⟩ ∧
          HeatClearingSuccessBounds H.L ctx.D.inp (richRun ctx a ctx.N (reps ctx ω)).T_ext
            (extChange (richRun ctx a ctx.N (reps ctx ω)) E)
            (coreChange (richRun ctx a ctx.N (reps ctx ω)) E) (cOut P C)) ∨
        ω ∈ (mkHeatTrialInputs sw hrep hok B0).heatNumFail s (compAnchor B) ∨
        (richRun ctx a ctx.N (reps ctx ω)).status = .spatialFail) := by
  obtain ⟨ctx, hctx, a, hEin, hbox, hnd, hgr, _, _, hout⟩ :=
    clearing_outcome hrep hok hE hF hlam hsmall (le_trans (by norm_num) hC) hJ hB hU
  refine ⟨ctx, hctx, a, hEin, hbox, ?_⟩
  rcases hout with ⟨_, hd, hs⟩ | ⟨hA, _⟩
  · exact Or.inl ⟨by rw [hd, hgr], hs⟩
  · refine Or.inr ?_
    by_contra h
    exact hA (accept_of_not_heatNumFail (mkHeatTrialInputs sw hrep hok B0) hC hJ
      (fun h' => h (Or.inl h')) hctx a hnd fun h' => h (Or.inr h'))

/-- The clock hypothesis from a threshold on the first clock. -/
theorem exists_clockOK_thresh (P : ScaleParams) : ∃ τ : ℝ, 0 < τ ∧ ∀ H : HorizonConfig P, H.clock 0 ≤ τ →
    ∀ s : Fin H.m, s.val + 1 ≤ H.J_clear → HeatEntryClockOK P (H.clock (s.val + 1)) := by
  obtain ⟨τ, h0, _, h⟩ := exists_heatEntry_thresh P
  refine ⟨τ, h0, fun H hH s _ => h (H.clock_pos _) (le_trans ?_ hH)⟩
  exact HeatTrialInputs.clock_succ_le_clock0 s.val

end

end Anderson3D.GapBIn
