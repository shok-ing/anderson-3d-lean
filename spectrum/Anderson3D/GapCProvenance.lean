import Anderson3D.GapCCommit

/-!
# Part C: newly-pending sites come from the sweep (reduction of `newPending_sub_abort` to Part A)

If Part A's `runSweepReset` sets a new pending flag at `y` only on a named failure event
`Fail s y` (`SweepPendingProvenance`), and the commit step creates no pending site
(e.g. `commitCoreOfData` with `failPending ⊆ pending`), then every newly pending site of the run is
in `Fail s y`.  Taking `postCutoffAbort := Fail` discharges `RunGeometryContract.newPending_sub_abort`.
-/

namespace Anderson3D.GapC

open scoped BigOperators
open Anderson3D Anderson3D.StageState Anderson3D.Multiscale AndersonTools

noncomputable section

/-- **Required of Part A (pending provenance).** A site newly pending in the output of
`runSweepReset` at stage `s + 1` (open cell `E`) witnesses the failure event `Fail s y`. -/
def SweepPendingProvenance {P : ScaleParams} {H : HorizonConfig P}
    {PrivCoord : Type} [Fintype PrivCoord] [DecidableEq PrivCoord]
    {PrivVal : PrivCoord → Type} [∀ c, Fintype (PrivVal c)] [∀ c, DecidableEq (PrivVal c)]
    {P_priv : Replay.FiniteProductSpace PrivCoord PrivVal} {privSite : PrivCoord → Torus3D H.L}
    (sw : SweepResetExecContract P H PrivCoord PrivVal P_priv privSite)
    (Fail : Fin H.m → Torus3D H.L → Finset (FullOmega H.L H.m PrivCoord PrivVal)) : Prop :=
  ∀ (ω : FullOmega H.L H.m PrivCoord PrivVal) (s : Fin H.m) (st_in : ℝ → GlobalStageState H.L)
    (prevCuts : Finset ℝ) (hleg : ∀ E ∈ Set.Ioo P.u P.v, E ∉ (prevCuts : Set ℝ) →
      (st_in E).stage = s.val ∧ LegalStageBoundary P H (fullOmegaTrueSign ω) (st_in E))
    (E : ℝ) (y : Torus3D H.L), E ∈ Set.Ioo P.u P.v →
    E ∉ ((sw.runSweepReset ω s st_in prevCuts hleg).stageCuts : Set ℝ) →
    y ∈ ((sw.runSweepReset ω s st_in prevCuts hleg).nextState E).pendingSet →
    y ∉ (st_in E).pendingSet → ω ∈ Fail s y

/-- The commit step creates no pending site. -/
def CommitNoNewPending {P : ScaleParams} {H : HorizonConfig P}
    {PrivCoord : Type} [Fintype PrivCoord] [DecidableEq PrivCoord]
    {PrivVal : PrivCoord → Type} [∀ c, Fintype (PrivVal c)] [∀ c, DecidableEq (PrivVal c)]
    (cm : CommitCoreContract P H PrivCoord PrivVal) : Prop :=
  ∀ ω s hclear (pre : StageTransitionOutput P H (fullOmegaTrueSign ω) s.val) E,
    ((cm.runCommitReset ω s hclear pre).nextState E).pendingSet ⊆ (pre.nextState E).pendingSet

/-- `commitCoreOfData` satisfies `CommitNoNewPending` when failed groups keep only pending sites. -/
theorem commitCoreOfData_commitNoNewPending (P : ScaleParams) (H : HorizonConfig P)
    {PrivCoord : Type} [Fintype PrivCoord] [DecidableEq PrivCoord]
    {PrivVal : PrivCoord → Type} [∀ c, Fintype (PrivVal c)] [∀ c, DecidableEq (PrivVal c)]
    (D : ∀ (ω : FullOmega H.L H.m PrivCoord PrivVal) (s : Fin H.m), s.val + 1 ≤ H.J_clear →
      ∀ pre : StageTransitionOutput P H (fullOmegaTrueSign ω) s.val,
        CommitStepData P H (fullOmegaTrueSign ω) s.val pre)
    (hF : ∀ ω s hclear pre E, (D ω s hclear pre).failPending E ⊆ (pre.nextState E).pendingSet) :
    CommitNoNewPending (commitCoreOfData P H D) := by
  intro ω s hclear pre E
  rw [commitCoreOfData_no_new_pending P H D hF ω s hclear pre E]
  exact Finset.sdiff_subset

lemma repairedStep_sweepCuts_subset (P : ScaleParams) (H : HorizonConfig P)
    (I : RepairedStageReplayInputs P H) (ω : FullOmega H.L H.m I.PrivCoord I.PrivVal)
    (s : Fin H.m) (acc : StageExecAcc P H (fullOmegaTrueSign ω) s.val) :
    (I.sw.runSweepReset ω s acc.state acc.cuts acc.legal).stageCuts ⊆
      (repairedStep P H I ω s acc).stageCuts := by
  unfold repairedStep
  split_ifs with h
  · exact I.cm.commitCuts_mono ω s h _
  · exact le_rfl

/-- **Reduction.** Under sweep provenance and no-new-pending commits, every newly pending site of
the run lies in the sweep failure event. -/
theorem runNewPendingEv_subset_fail (P : ScaleParams) (H : HorizonConfig P)
    (S0 : Stage0StartData P H) (I : RepairedStageReplayInputs P H)
    (Fail : Fin H.m → Torus3D H.L → Finset (FullOmega H.L H.m I.PrivCoord I.PrivVal))
    (hprov : SweepPendingProvenance I.sw Fail) (hcm : CommitNoNewPending I.cm)
    (s : Fin H.m) (y : Torus3D H.L) :
    runNewPendingEv P H S0 I s y ⊆ Fail s y := by
  intro ω hω
  obtain ⟨E, hE, hnc, hy, hy_prev⟩ := mem_runNewPendingEv.mp hω
  let acc := repairedRun P H S0 I ω s.val s.isLt.le
  have hnc' : E ∉ ((I.sw.runSweepReset ω s acc.state acc.cuts acc.legal).stageCuts : Set ℝ) :=
    fun h => hnc (repairedStep_sweepCuts_subset P H I ω s acc h)
  have hy' : y ∈ ((I.sw.runSweepReset ω s acc.state acc.cuts acc.legal).nextState E).pendingSet :=
    repairedStep_pendingSet_subset_sweep P H I hcm ω s acc E hy
  exact hprov ω s acc.state acc.cuts acc.legal E y hE hnc' hy' hy_prev

end

end Anderson3D.GapC
