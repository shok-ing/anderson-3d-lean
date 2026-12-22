import Anderson3D.ReplayDAG

/-!
# Part A, section 2: `SweepResetExecContract` from a concrete sweep execution

`SweepExecution P H … K` is the assembly interface for the preliminary ordinary sweep + first
reset of one stage `s → s + 1`:

* the post-sweep, pre-reset state family `sweepState`, the reset
  displacement `z₁` and stored solution `rStored₁`, and the stage cut set;
* legality of the post-reset state `updateActiveR (sweepState E) (r + z₁) rStored₁` on open cells
  (this is the hypothesis of `StageTrans.nonClearing_stage_transition`; it comes from
  `StageTrans.prelimSweep_and_firstReset_legal` from the first-violation induction);
* the replay cut sets `dagCuts` with the cut-count recurrence at *all* nodes of
  `stageReplayDAG` and the per-layer log bounds;
* the ordinary numerical failure event `ordNumFail` with its locality and conditional one-history
  cylinder covering;
* pending provenance of the sweep: a site pending
  after the sweep is within the guard radius `C_g t_{s+1}^{-u}` of a site pending before the
  sweep, or of a birth leaf (ordinary numerical failure / late spatial count alarm); a *newly*
  pending site is within that radius of a birth leaf.

The constants are bundled in `SweepConsts`, a *parameter* of the structure, so that
uniform-in-horizon bounds hold by `rfl` (`sweepResetContract_consts`).

From any `X : SweepExecution P H … K` we build
`sweepResetContract X : SweepResetExecContract P H …` and export, as theorems about it:
* `sweepResetContract_dag_step`, `sweepResetContract_dagBound_heat` (Part B's `SwDagProps`);
* `sweepResetContract_pending_guard`, `sweepResetContract_pending_fresh` (Part C's provenance).
-/

namespace Anderson3D.GapA

open scoped BigOperators
open Set
open Anderson3D
open Anderson3D.StageState
open Anderson3D.StageTrans
open Anderson3D.Multiscale
open AndersonTools

noncomputable section

/-- Uniform constants of the ordinary sweep (independent of the horizon `H` and of `σ`). -/
structure SweepConsts where
  C_ord_cut : ℝ
  C_heat_cut : ℝ
  c_fail : ℝ
  γ_fail : ℝ
  C_chi : ℝ
  C_u : ℝ
  C_g : ℝ
  hCord_nn : 0 ≤ C_ord_cut
  hCheat_nn : 0 ≤ C_heat_cut
  hc_pos : 0 < c_fail
  hγ_pos : 0 < γ_fail
  hCchi_ge1 : 1 ≤ C_chi
  hCu_ge1 : 1 ≤ C_u
  hCg_nn : 0 ≤ C_g

variable {P : ScaleParams} {H : HorizonConfig P}

/-- Guard radius at stage `j`: `C_g t_j^{-u}` (edits within `C_B t^{-u}`). -/
def guardRad (H : HorizonConfig P) (K : SweepConsts) (j : ℕ) : ℝ :=
  K.C_g * (H.clock j) ^ (-Freedman.uPar)

lemma guardRad_nonneg (H : HorizonConfig P) (K : SweepConsts) (j : ℕ) : 0 ≤ guardRad H K j :=
  mul_nonneg K.hCg_nn (Real.rpow_nonneg (H.clock_pos j).le _)

/-- Legal entering family at stage `s` (the hypothesis of `runSweepReset`). -/
def LegalEntering (P : ScaleParams) (H : HorizonConfig P) (η : Torus3D H.L → Bool) (s : ℕ)
    (st_in : ℝ → GlobalStageState H.L) (prevCuts : Finset ℝ) : Prop :=
  ∀ E ∈ Set.Ioo P.u P.v, E ∉ (prevCuts : Set ℝ) →
    (st_in E).stage = s ∧ LegalStageBoundary P H η (st_in E)

/-- Late spatial count alarm at stage `s + 1`, site `y` (BFS birth-leaf clause). -/
def lateAlarm (H : HorizonConfig P) (K : SweepConsts)
    {PrivCoord : Type} {PrivVal : PrivCoord → Type}
    (s : Fin H.m) (y : Torus3D H.L) (ω : FullOmega H.L H.m PrivCoord PrivVal) : Prop :=
  (H.clock (s.val + 1)) ^ Freedman.aPar < H.lam ∧
    fullOmegaFlips ω ∈ spatialCountAlarmFlipEvent H.L H.m (s.val + 1)
      (Nat.ceil (K.C_chi * (H.clock (s.val + 1)) ^ (-Freedman.chiPar))) y

/-- **Concrete preliminary sweep + first reset execution (assembly interface for Part A).** -/
structure SweepExecution (P : ScaleParams) (H : HorizonConfig P)
    (PrivCoord : Type) [Fintype PrivCoord] [DecidableEq PrivCoord]
    (PrivVal : PrivCoord → Type) [∀ c, Fintype (PrivVal c)] [∀ c, DecidableEq (PrivVal c)]
    (P_priv : Replay.FiniteProductSpace PrivCoord PrivVal)
    (privSite : PrivCoord → Torus3D H.L) (K : SweepConsts) where
  /-- Post-sweep, pre-reset state at stage `s + 1` (energy `E`). -/
  sweepState : ∀ (ω : FullOmega H.L H.m PrivCoord PrivVal) (s : Fin H.m)
    (st_in : ℝ → GlobalStageState H.L) (prevCuts : Finset ℝ),
    LegalEntering P H (fullOmegaTrueSign ω) s.val st_in prevCuts → ℝ → GlobalStageState H.L
  /-- First-reset displacement of the exact active variables. -/
  z₁ : ∀ ω s st_in prevCuts hleg (E : ℝ),
    {i // i ∈ (sweepState ω s st_in prevCuts hleg E).activeSet} → ℂ
  /-- Stored approximation of the post-reset solution. -/
  rStored₁ : ∀ ω s st_in prevCuts hleg (E : ℝ),
    {i // i ∈ (sweepState ω s st_in prevCuts hleg E).activeSet} → ℂ
  /-- Energy cuts after the sweep and the first reset. -/
  sweepCuts : ∀ (ω : FullOmega H.L H.m PrivCoord PrivVal) (s : Fin H.m)
    (st_in : ℝ → GlobalStageState H.L) (prevCuts : Finset ℝ),
    LegalEntering P H (fullOmegaTrueSign ω) s.val st_in prevCuts → Finset ℝ
  cellBound : ∀ (ω : FullOmega H.L H.m PrivCoord PrivVal) (s : Fin H.m)
    (st_in : ℝ → GlobalStageState H.L) (prevCuts : Finset ℝ),
    LegalEntering P H (fullOmegaTrueSign ω) s.val st_in prevCuts → ℕ
  cuts_mono : ∀ ω s st_in prevCuts hleg, prevCuts ⊆ sweepCuts ω s st_in prevCuts hleg
  evalE : ∀ ω s st_in (prevCuts : Finset ℝ) hleg,
    (∀ E ∈ Set.Ioo P.u P.v, E ∉ (prevCuts : Set ℝ) → (st_in E).E = E) →
    ∀ E ∈ Set.Ioo P.u P.v, E ∉ (sweepCuts ω s st_in prevCuts hleg : Set ℝ) →
      (sweepState ω s st_in prevCuts hleg E).E = E
  /-- Legality of the post-reset state on every open cell (comes from
  `StageTrans.prelimSweep_and_firstReset_legal`). -/
  legal_reset : ∀ ω s st_in prevCuts hleg,
    ∀ E ∈ Set.Ioo P.u P.v, E ∉ (sweepCuts ω s st_in prevCuts hleg : Set ℝ) →
      let st_sw := sweepState ω s st_in prevCuts hleg E
      let st_pre1 := SweepReset.updateActiveR st_sw
        (fun i => (st_sw.site i.1).rExact + z₁ ω s st_in prevCuts hleg E i)
        (rStored₁ ω s st_in prevCuts hleg E)
      st_pre1.stage = s.val + 1 ∧ LegalStageBoundary P H (fullOmegaTrueSign ω) st_pre1
  /-- The active set of the sweep output is constant on energy cells. -/
  active_const : ∀ ω s st_in prevCuts hleg,
    ∀ E₁ ∈ Set.Ioo P.u P.v, ∀ E₂ ∈ Set.Ioo P.u P.v,
      Replay.sameCell (sweepCuts ω s st_in prevCuts hleg) E₁ E₂ →
      (sweepState ω s st_in prevCuts hleg E₁).activeSet =
        (sweepState ω s st_in prevCuts hleg E₂).activeSet
  /-- Replay cut sets at the nodes of `stageReplayDAG` and their branch bounds. -/
  dagCuts : FullOmega H.L H.m PrivCoord PrivVal → ReplayNode H.L P.Nc H.m → Finset ℝ
  dagBound : ReplayNode H.L P.Nc H.m → ℕ
  hdagBound_pos : ∀ v, 1 ≤ dagBound v
  hdagBound_ord : ∀ v : ReplayNode H.L P.Nc H.m, v.isClearingLayer = false →
    Real.log (dagBound v : ℝ) ≤ K.C_ord_cut * (1 + H.zClock v.stageIdx)
  hdagBound_heat : ∀ v : ReplayNode H.L P.Nc H.m, v.isClearingLayer = true →
    Real.log (dagBound v : ℝ) ≤ K.C_heat_cut * (1 + H.zClock v.stageIdx) ^ 2
  /-- Cut-count recurrence of the replay at every node. -/
  hdag_step : ∀ (ω : FullOmega H.L H.m PrivCoord PrivVal) (v : ReplayNode H.L P.Nc H.m),
    Replay.cellCount (dagCuts ω v) ≤
      dagBound v * Replay.cellCount
        (((stageReplayDAG H.L P.Nc H.m (replayStepRadius P H)).preds v).biUnion (dagCuts ω))
  /-- Ordinary numerical failure event at stage `s + 1`, site `y`. -/
  ordNumFail : Fin H.m → Torus3D H.L → Finset (FullOmega H.L H.m PrivCoord PrivVal)
  ordNumFail_supp : ∀ (s : Fin H.m) (y : Torus3D H.L),
    ResetGeom.dependsOnlyOn
      (fullSpatialSupport (m := H.m) privSite
        (Finset.univ.filter fun u : Torus3D H.L =>
          (ResetGeom.torusL1Dist H.L y u : ℝ) ≤ (H.clock (s.val + 1)) ^ (-11 : ℝ)))
      (ordNumFail s y)
  ordNumFail_cyl : ∀ (s : Fin H.m) (y : Torus3D H.L),
    ∃ (α : Type) (_ : Fintype α) (A : Finset α)
      (C Fail : α → Finset (FullOmega H.L H.m PrivCoord PrivVal)),
      (∀ ω, (A.filter fun a => ω ∈ C a).card =
        Replay.cellCount (((stageReplayDAG H.L P.Nc H.m (replayStepRadius P H)).preds
          (.prelimReset s y)).biUnion (dagCuts ω))) ∧
      (∀ a ∈ A, (fullProductSpace H.L P.q P.hq0 P.hq_lt1 H.m PrivCoord PrivVal P_priv).eventProb (Fail a) ≤
        Real.exp (-K.c_fail * (H.clock (s.val + 1)) ^ (-K.γ_fail)) *
          (fullProductSpace H.L P.q P.hq0 P.hq_lt1 H.m PrivCoord PrivVal P_priv).eventProb (C a)) ∧
      ordNumFail s y ⊆ A.biUnion Fail
  /-- Guard provenance: a site pending after the sweep was pending before it nearby, or has a
  nearby birth leaf. -/
  pending_guard : ∀ ω s st_in prevCuts hleg,
    ∀ E ∈ Set.Ioo P.u P.v, E ∉ (sweepCuts ω s st_in prevCuts hleg : Set ℝ) →
    ∀ y ∈ (sweepState ω s st_in prevCuts hleg E).pendingSet,
      (∃ y' ∈ (st_in E).pendingSet,
        (ResetGeom.torusL1Dist H.L y y' : ℝ) ≤ guardRad H K (s.val + 1)) ∨
      (∃ y'', (ResetGeom.torusL1Dist H.L y y'' : ℝ) ≤ guardRad H K (s.val + 1) ∧
        (ω ∈ ordNumFail s y'' ∨ lateAlarm H K s y'' ω))

section Build

variable {PrivCoord : Type} [Fintype PrivCoord] [DecidableEq PrivCoord]
  {PrivVal : PrivCoord → Type} [∀ c, Fintype (PrivVal c)] [∀ c, DecidableEq (PrivVal c)]
  {P_priv : Replay.FiniteProductSpace PrivCoord PrivVal} {privSite : PrivCoord → Torus3D H.L}
  {K : SweepConsts}

/-- The first-reset update leaves the pending set unchanged. -/
lemma updateActiveR_pendingSet {L : ℕ} [NeZero L] (st : GlobalStageState L)
    (rNew rStoredNew : {i // i ∈ st.activeSet} → ℂ) :
    (SweepReset.updateActiveR st rNew rStoredNew).pendingSet = st.pendingSet := by
  ext x
  simp only [GlobalStageState.pendingSet, Finset.mem_filter, Finset.mem_univ, true_and]
  rfl

/-- The first-reset update leaves the energy label unchanged. -/
lemma updateActiveR_E {L : ℕ} [NeZero L] (st : GlobalStageState L)
    (rNew rStoredNew : {i // i ∈ st.activeSet} → ℂ) :
    (SweepReset.updateActiveR st rNew rStoredNew).E = st.E := rfl

/-- The stage transition `s → s + 1` of the sweep + first reset. -/
def sweepTransition (X : SweepExecution P H PrivCoord PrivVal P_priv privSite K)
    (ω : FullOmega H.L H.m PrivCoord PrivVal) (s : Fin H.m)
    (st_in : ℝ → GlobalStageState H.L) (prevCuts : Finset ℝ)
    (hleg : LegalEntering P H (fullOmegaTrueSign ω) s.val st_in prevCuts) :
    StageTransitionOutput P H (fullOmegaTrueSign ω) s.val :=
  nonClearing_stage_transition P H (fullOmegaTrueSign ω) s.val
    (X.sweepState ω s st_in prevCuts hleg) (X.z₁ ω s st_in prevCuts hleg)
    (X.rStored₁ ω s st_in prevCuts hleg) (X.sweepCuts ω s st_in prevCuts hleg)
    (X.cellBound ω s st_in prevCuts hleg) (X.legal_reset ω s st_in prevCuts hleg)
    (X.active_const ω s st_in prevCuts hleg)

lemma sweepTransition_stageCuts (X : SweepExecution P H PrivCoord PrivVal P_priv privSite K)
    (ω : FullOmega H.L H.m PrivCoord PrivVal) (s : Fin H.m)
    (st_in : ℝ → GlobalStageState H.L) (prevCuts : Finset ℝ)
    (hleg : LegalEntering P H (fullOmegaTrueSign ω) s.val st_in prevCuts) :
    (sweepTransition X ω s st_in prevCuts hleg).stageCuts = X.sweepCuts ω s st_in prevCuts hleg :=
  rfl

lemma sweepTransition_pendingSet (X : SweepExecution P H PrivCoord PrivVal P_priv privSite K)
    (ω : FullOmega H.L H.m PrivCoord PrivVal) (s : Fin H.m)
    (st_in : ℝ → GlobalStageState H.L) (prevCuts : Finset ℝ)
    (hleg : LegalEntering P H (fullOmegaTrueSign ω) s.val st_in prevCuts) (E : ℝ) :
    ((sweepTransition X ω s st_in prevCuts hleg).nextState E).pendingSet =
      (X.sweepState ω s st_in prevCuts hleg E).pendingSet :=
  updateActiveR_pendingSet (X.sweepState ω s st_in prevCuts hleg E)
    (fun i => ((X.sweepState ω s st_in prevCuts hleg E).site i.1).rExact +
      X.z₁ ω s st_in prevCuts hleg E i)
    (X.rStored₁ ω s st_in prevCuts hleg E)

/-- **`SweepResetExecContract` from a concrete sweep execution.** -/
def sweepResetContract (X : SweepExecution P H PrivCoord PrivVal P_priv privSite K) :
    SweepResetExecContract P H PrivCoord PrivVal P_priv privSite where
  C_ord_cut := K.C_ord_cut
  hCord_nn := K.hCord_nn
  c_tile_fail := K.c_fail
  γ_tile_fail := K.γ_fail
  hc_tile_pos := K.hc_pos
  hγ_tile_pos := K.hγ_pos
  C_chi := K.C_chi
  hCchi_ge1 := K.hCchi_ge1
  C_u := K.C_u
  hCu_ge1 := K.hCu_ge1
  runSweepReset := fun ω s st_in prevCuts hleg => sweepTransition X ω s st_in prevCuts hleg
  cuts_mono := fun ω s st_in prevCuts hleg => X.cuts_mono ω s st_in prevCuts hleg
  evalE_eq := fun ω s st_in prevCuts hleg hE E hEuv hnc => by
    exact X.evalE ω s st_in prevCuts hleg hE E hEuv hnc
  dagCuts := X.dagCuts
  dagBound := X.dagBound
  hdagBound_pos := X.hdagBound_pos
  hdagBound_ord := X.hdagBound_ord
  ordNumFail := X.ordNumFail
  ordNumFail_supp := X.ordNumFail_supp
  ordNumFail_cyl := X.ordNumFail_cyl

variable (X : SweepExecution P H PrivCoord PrivVal P_priv privSite K)

/-- Constants of `sweepResetContract X` are those of `K` (uniform in the horizon). -/
theorem sweepResetContract_consts :
    (sweepResetContract X).C_ord_cut = K.C_ord_cut ∧
    (sweepResetContract X).c_tile_fail = K.c_fail ∧
    (sweepResetContract X).γ_tile_fail = K.γ_fail ∧
    (sweepResetContract X).C_chi = K.C_chi ∧
    (sweepResetContract X).C_u = K.C_u := ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Part B's `SwDagProps.hstep`: the cut-count recurrence at every DAG node. -/
theorem sweepResetContract_dag_step (ω : FullOmega H.L H.m PrivCoord PrivVal)
    (v : ReplayNode H.L P.Nc H.m) :
    Replay.cellCount ((sweepResetContract X).dagCuts ω v) ≤
      (sweepResetContract X).dagBound v * Replay.cellCount
        (((stageReplayDAG H.L P.Nc H.m (replayStepRadius P H)).preds v).biUnion
          ((sweepResetContract X).dagCuts ω)) :=
  X.hdag_step ω v

/-- Part B's `SwDagProps.hheat`: the clearing-node branch bound. -/
theorem sweepResetContract_dagBound_heat (v : ReplayNode H.L P.Nc H.m)
    (hv : v.isClearingLayer = true) :
    Real.log ((sweepResetContract X).dagBound v : ℝ) ≤
      K.C_heat_cut * (1 + H.zClock v.stageIdx) ^ 2 :=
  X.hdagBound_heat v hv

/-- Guard provenance of `runSweepReset` (Part C's `SweepGuardProvenance`, sweep-level form). -/
theorem sweepResetContract_pending_guard (ω : FullOmega H.L H.m PrivCoord PrivVal) (s : Fin H.m)
    (st_in : ℝ → GlobalStageState H.L) (prevCuts : Finset ℝ)
    (hleg : ∀ E ∈ Set.Ioo P.u P.v, E ∉ (prevCuts : Set ℝ) →
      (st_in E).stage = s.val ∧ LegalStageBoundary P H (fullOmegaTrueSign ω) (st_in E))
    (E : ℝ) (y : Torus3D H.L) (hE : E ∈ Set.Ioo P.u P.v)
    (hnc : E ∉ (((sweepResetContract X).runSweepReset ω s st_in prevCuts hleg).stageCuts : Set ℝ))
    (hy : y ∈ (((sweepResetContract X).runSweepReset ω s st_in prevCuts hleg).nextState E).pendingSet) :
    (∃ y' ∈ (st_in E).pendingSet,
      (ResetGeom.torusL1Dist H.L y y' : ℝ) ≤ guardRad H K (s.val + 1)) ∨
    (∃ y'', (ResetGeom.torusL1Dist H.L y y'' : ℝ) ≤ guardRad H K (s.val + 1) ∧
      (ω ∈ (sweepResetContract X).ordNumFail s y'' ∨ lateAlarm H K s y'' ω)) := by
  have hy' : y ∈ (X.sweepState ω s st_in prevCuts hleg E).pendingSet := by
    rw [← sweepTransition_pendingSet X ω s st_in prevCuts hleg E]; exact hy
  exact X.pending_guard ω s st_in prevCuts hleg E hE hnc y hy'

/-- Fresh-pending provenance of `runSweepReset`: if no site was pending before the sweep at
energy `E`, every pending site after it has a birth leaf within the guard radius (consequence of
`pending_guard`; this is the form used for post-cutoff first aborts). -/
theorem sweepResetContract_pending_fresh (ω : FullOmega H.L H.m PrivCoord PrivVal) (s : Fin H.m)
    (st_in : ℝ → GlobalStageState H.L) (prevCuts : Finset ℝ)
    (hleg : ∀ E ∈ Set.Ioo P.u P.v, E ∉ (prevCuts : Set ℝ) →
      (st_in E).stage = s.val ∧ LegalStageBoundary P H (fullOmegaTrueSign ω) (st_in E))
    (E : ℝ) (y : Torus3D H.L) (hE : E ∈ Set.Ioo P.u P.v)
    (hnc : E ∉ (((sweepResetContract X).runSweepReset ω s st_in prevCuts hleg).stageCuts : Set ℝ))
    (hy : y ∈ (((sweepResetContract X).runSweepReset ω s st_in prevCuts hleg).nextState E).pendingSet)
    (hempty : (st_in E).pendingSet = ∅) :
    ∃ y'', (ResetGeom.torusL1Dist H.L y y'' : ℝ) ≤ guardRad H K (s.val + 1) ∧
      (ω ∈ (sweepResetContract X).ordNumFail s y'' ∨ lateAlarm H K s y'' ω) := by
  rcases sweepResetContract_pending_guard X ω s st_in prevCuts hleg E y hE hnc hy with
    ⟨y', hy', _⟩ | h
  · rw [hempty] at hy'; exact absurd hy' (Finset.notMem_empty y')
  · exact h

open Classical in
/-- The named failure event for new pending sites: a birth leaf within the guard radius. -/
def newPendFail (s : Fin H.m) (y : Torus3D H.L) : Finset (FullOmega H.L H.m PrivCoord PrivVal) :=
  Finset.univ.filter fun ω => ∃ y'', (ResetGeom.torusL1Dist H.L y y'' : ℝ) ≤ guardRad H K (s.val + 1) ∧
    (ω ∈ X.ordNumFail s y'' ∨ lateAlarm H K s y'' ω)

open Classical in
/-- `newPendFail` is covered by the ordinary failures and late alarms in the guard ball. -/
theorem newPendFail_subset (s : Fin H.m) (y : Torus3D H.L) :
    newPendFail X s y ⊆
      (Finset.univ.filter fun y'' : Torus3D H.L =>
          (ResetGeom.torusL1Dist H.L y y'' : ℝ) ≤ guardRad H K (s.val + 1)).biUnion
        (fun y'' => X.ordNumFail s y'' ∪
          (if (H.clock (s.val + 1)) ^ Freedman.aPar < H.lam then
            liftFlipEvent (spatialCountAlarmFlipEvent H.L H.m (s.val + 1)
              (Nat.ceil (K.C_chi * (H.clock (s.val + 1)) ^ (-Freedman.chiPar))) y'')
          else ∅)) := by
  intro ω hω
  obtain ⟨y'', hd, hfail⟩ := (Finset.mem_filter.mp hω).2
  refine Finset.mem_biUnion.mpr ⟨y'', Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd⟩, ?_⟩
  rcases hfail with h | ⟨hlate, hfl⟩
  · exact Finset.mem_union_left _ h
  · refine Finset.mem_union_right _ ?_
    split_ifs
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfl⟩

end Build

end

end Anderson3D.GapA
