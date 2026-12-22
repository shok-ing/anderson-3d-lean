import Anderson3D.GapCRepair

/-!
# Part C: the concrete commit operator from `StageTrans.clearing_stage_transition`

Builds `CommitCoreContract` from per-step commit data, where `runCommitReset` IS
`StageTrans.clearing_stage_transition` applied to the sweep output `pre` (the cell-constancy of
`pre` discharges `hpre1_active_const`), and proves the pending-flag bookkeeping of the commit:
with `failPending ⊆` the pending set (failed groups keep their pending sites),
the commit + second reset creates no new pending site.
-/

namespace Anderson3D.GapC

open scoped BigOperators
open Anderson3D Anderson3D.StageState Anderson3D.Multiscale AndersonTools

noncomputable section

/-! ## 1. Pending bookkeeping of the commit primitives -/

lemma updateActiveR_pendingSet {L : ℕ} [NeZero L] (st : GlobalStageState L)
    (rNew rStoredNew : {i // i ∈ st.activeSet} → ℂ) :
    (SweepReset.updateActiveR st rNew rStoredNew).pendingSet = st.pendingSet := rfl

lemma updateActiveR_activeSet {L : ℕ} [NeZero L] (st : GlobalStageState L)
    (rNew rStoredNew : {i // i ∈ st.activeSet} → ℂ) :
    (SweepReset.updateActiveR st rNew rStoredNew).activeSet = st.activeSet := rfl

lemma applySimultaneousCommit_pendingSet {L : ℕ} [NeZero L] (st : GlobalStageState L) (σ : ℝ)
    (η : Torus3D L → Bool) (V_del failPending : Finset (Torus3D L)) :
    (StageTrans.applySimultaneousCommit st σ η V_del failPending).pendingSet =
      (st.pendingSet ∪ (failPending ∩ st.activeSet)) \ V_del := by
  ext x
  simp only [GlobalStageState.pendingSet, GlobalStageState.activeSet,
    StageTrans.applySimultaneousCommit, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_sdiff, Finset.mem_union, Finset.mem_inter]
  by_cases hV : x ∈ V_del
  · simp [hV]
  · by_cases hF : x ∈ failPending
    · simp [hV, hF]
      tauto
    · simp [hV, hF]

/-- With `failPending ⊆` the pending set, commit creates no new pending site. -/
lemma applySimultaneousCommit_pendingSet_subset {L : ℕ} [NeZero L] (st : GlobalStageState L)
    (σ : ℝ) (η : Torus3D L → Bool) (V_del failPending : Finset (Torus3D L))
    (hF : failPending ⊆ st.pendingSet) :
    (StageTrans.applySimultaneousCommit st σ η V_del failPending).pendingSet =
      st.pendingSet \ V_del := by
  rw [applySimultaneousCommit_pendingSet]
  congr 1
  refine Finset.union_eq_left.mpr fun x hx => hF (Finset.mem_inter.mp hx).1

/-! ## 2. Commit step data and the concrete operator -/

/-- **Per-step commit data** at a clearing stage `s + 1 ≤ H.J_clear`, applied to the sweep output
`pre`: deleted (installed) set `V_del`, failed-pending set, second-reset corrections `z₂` with stored
values `rStored₂`, refined cuts, and the second-reset legality (the conclusion of
`StageTrans.secondReset_legalStageBoundary`, whose analytic hypotheses come from
`commit_collapsed_metric_and_active_frac`, `commit_survivor_K_fourth_and_defect`,
`commit_simultaneous_real_form_comparison_A` and Part B's heat outputs). -/
structure CommitStepData (P : ScaleParams) (H : HorizonConfig P) (η : Torus3D H.L → Bool) (s : ℕ)
    (pre : StageTransitionOutput P H η s) where
  V_del : ℝ → Finset (Torus3D H.L)
  failPending : ℝ → Finset (Torus3D H.L)
  z₂ : (E : ℝ) → {i // i ∈ (StageTrans.applySimultaneousCommit (pre.nextState E) P.σ η (V_del E)
    (failPending E)).activeSet} → ℂ
  rStored₂ : (E : ℝ) → {i // i ∈ (StageTrans.applySimultaneousCommit (pre.nextState E) P.σ η
    (V_del E) (failPending E)).activeSet} → ℂ
  stageCuts : Finset ℝ
  cellBound : ℕ
  cuts_sup : pre.stageCuts ⊆ stageCuts
  hlegal : ∀ E ∈ Set.Ioo P.u P.v, E ∉ (stageCuts : Set ℝ) →
    let st_comm := StageTrans.applySimultaneousCommit (pre.nextState E) P.σ η (V_del E)
      (failPending E)
    let st_next := SweepReset.updateActiveR st_comm (fun i => (st_comm.site i.1).rExact + z₂ E i)
      (rStored₂ E)
    st_next.stage = s + 1 ∧ LegalStageBoundary P H η st_next
  hVdel_const : ∀ E₁ ∈ Set.Ioo P.u P.v, ∀ E₂ ∈ Set.Ioo P.u P.v,
    Replay.sameCell stageCuts E₁ E₂ → V_del E₁ = V_del E₂

lemma sameCell_mono {c₁ c₂ : Finset ℝ} (h : c₁ ⊆ c₂) {E₁ E₂ : ℝ}
    (hs : Replay.sameCell c₂ E₁ E₂) : Replay.sameCell c₁ E₁ E₂ :=
  fun c hc => hs c (h hc)

/-- The concrete clearing-stage operator: `StageTrans.clearing_stage_transition` on `pre`. -/
def commitOfData {P : ScaleParams} {H : HorizonConfig P} {η : Torus3D H.L → Bool} {s : ℕ}
    (pre : StageTransitionOutput P H η s) (D : CommitStepData P H η s pre) :
    StageTransitionOutput P H η s :=
  StageTrans.clearing_stage_transition P H η s pre.nextState D.V_del D.failPending D.z₂ D.rStored₂
    D.stageCuts D.cellBound D.hlegal
    (fun E₁ h1 E₂ h2 hs => pre.active_const_on_cells E₁ h1 E₂ h2 (sameCell_mono D.cuts_sup hs))
    D.hVdel_const

lemma commitOfData_nextState {P : ScaleParams} {H : HorizonConfig P} {η : Torus3D H.L → Bool}
    {s : ℕ} (pre : StageTransitionOutput P H η s) (D : CommitStepData P H η s pre) (E : ℝ) :
    (commitOfData pre D).nextState E =
      SweepReset.updateActiveR
        (StageTrans.applySimultaneousCommit (pre.nextState E) P.σ η (D.V_del E) (D.failPending E))
        (fun i => ((StageTrans.applySimultaneousCommit (pre.nextState E) P.σ η (D.V_del E)
          (D.failPending E)).site i.1).rExact + D.z₂ E i) (D.rStored₂ E) := rfl

lemma commitOfData_E {P : ScaleParams} {H : HorizonConfig P} {η : Torus3D H.L → Bool}
    {s : ℕ} (pre : StageTransitionOutput P H η s) (D : CommitStepData P H η s pre) (E : ℝ) :
    ((commitOfData pre D).nextState E).E = (pre.nextState E).E := rfl

/-- Pending set after commit + second reset. -/
lemma commitOfData_pendingSet {P : ScaleParams} {H : HorizonConfig P} {η : Torus3D H.L → Bool}
    {s : ℕ} (pre : StageTransitionOutput P H η s) (D : CommitStepData P H η s pre) (E : ℝ) :
    ((commitOfData pre D).nextState E).pendingSet =
      ((pre.nextState E).pendingSet ∪ (D.failPending E ∩ (pre.nextState E).activeSet)) \ D.V_del E := by
  rw [commitOfData_nextState, updateActiveR_pendingSet, applySimultaneousCommit_pendingSet]

/-- **Part C core contract from commit data** (fields `runCommitReset`, `commitCuts_mono`,
`commitEvalE_eq` all discharged; `runCommitReset` is literally `clearing_stage_transition`). -/
def commitCoreOfData (P : ScaleParams) (H : HorizonConfig P)
    {PrivCoord : Type} [Fintype PrivCoord] [DecidableEq PrivCoord]
    {PrivVal : PrivCoord → Type} [∀ c, Fintype (PrivVal c)] [∀ c, DecidableEq (PrivVal c)]
    (D : ∀ (ω : FullOmega H.L H.m PrivCoord PrivVal) (s : Fin H.m), s.val + 1 ≤ H.J_clear →
      ∀ pre : StageTransitionOutput P H (fullOmegaTrueSign ω) s.val,
        CommitStepData P H (fullOmegaTrueSign ω) s.val pre) :
    CommitCoreContract P H PrivCoord PrivVal where
  runCommitReset ω s hclear pre := commitOfData pre (D ω s hclear pre)
  commitCuts_mono ω s hclear pre := (D ω s hclear pre).cuts_sup
  commitEvalE_eq ω s hclear pre hE E hEm hnc := by
    rw [commitOfData_E]
    exact hE E hEm (fun h => hnc ((D ω s hclear pre).cuts_sup h))

/-- With failed groups keeping only already-pending sites, the commit + second reset step of
`commitCoreOfData` never creates a pending site. -/
theorem commitCoreOfData_no_new_pending (P : ScaleParams) (H : HorizonConfig P)
    {PrivCoord : Type} [Fintype PrivCoord] [DecidableEq PrivCoord]
    {PrivVal : PrivCoord → Type} [∀ c, Fintype (PrivVal c)] [∀ c, DecidableEq (PrivVal c)]
    (D : ∀ (ω : FullOmega H.L H.m PrivCoord PrivVal) (s : Fin H.m), s.val + 1 ≤ H.J_clear →
      ∀ pre : StageTransitionOutput P H (fullOmegaTrueSign ω) s.val,
        CommitStepData P H (fullOmegaTrueSign ω) s.val pre)
    (hF : ∀ ω s hclear pre E, (D ω s hclear pre).failPending E ⊆ (pre.nextState E).pendingSet)
    (ω : FullOmega H.L H.m PrivCoord PrivVal) (s : Fin H.m) (hclear : s.val + 1 ≤ H.J_clear)
    (pre : StageTransitionOutput P H (fullOmegaTrueSign ω) s.val) (E : ℝ) :
    (((commitCoreOfData P H D).runCommitReset ω s hclear pre).nextState E).pendingSet =
      (pre.nextState E).pendingSet \ (D ω s hclear pre).V_del E := by
  change ((commitOfData pre (D ω s hclear pre)).nextState E).pendingSet = _
  rw [commitOfData_nextState, updateActiveR_pendingSet,
    applySimultaneousCommit_pendingSet_subset _ _ _ _ _ (hF ω s hclear pre E)]

/-! ## 3. Pending provenance of the repaired run -/

/-- At every stage the run's pending set is contained in the pending set of the sweep output
whenever the commit keeps only already-pending sites (`failPending ⊆ pending`). Hence any newly
pending site of the run was created by the sweep (Part A). -/
theorem repairedStep_pendingSet_subset_sweep (P : ScaleParams) (H : HorizonConfig P)
    (I : RepairedStageReplayInputs P H)
    (hno : ∀ ω s hclear (pre : StageTransitionOutput P H (fullOmegaTrueSign ω) s.val) E,
      ((I.cm.runCommitReset ω s hclear pre).nextState E).pendingSet ⊆ (pre.nextState E).pendingSet)
    (ω : FullOmega H.L H.m I.PrivCoord I.PrivVal) (s : Fin H.m)
    (acc : StageExecAcc P H (fullOmegaTrueSign ω) s.val) (E : ℝ) :
    ((repairedStep P H I ω s acc).nextState E).pendingSet ⊆
      ((I.sw.runSweepReset ω s acc.state acc.cuts acc.legal).nextState E).pendingSet := by
  unfold repairedStep
  split_ifs with h
  · exact hno ω s h _ E
  · exact le_rfl

end

end Anderson3D.GapC

namespace Anderson3D.GapC

open Anderson3D Anderson3D.StageState Anderson3D.Multiscale

/-- Sanity remark: the operator part alone is trivially inhabited (commit = identity on the sweep
output); all Part C content therefore sits in `RunGeometryContract` (pending ancestry, abort,
terminal split), which fails for the identity commit unless the sweep never leaves small pending
components. -/
def CommitCoreContract.identity (P : ScaleParams) (H : HorizonConfig P)
    (PrivCoord : Type) [Fintype PrivCoord] [DecidableEq PrivCoord]
    (PrivVal : PrivCoord → Type) [∀ c, Fintype (PrivVal c)] [∀ c, DecidableEq (PrivVal c)] :
    CommitCoreContract P H PrivCoord PrivVal where
  runCommitReset _ _ _ pre := pre
  commitCuts_mono _ _ _ _ := subset_refl _
  commitEvalE_eq _ _ _ _ h := h

end Anderson3D.GapC
