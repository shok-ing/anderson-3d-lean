import Anderson3D.GapAContract

/-!
# Part A, section 2B: buffered sweep execution

Buffered variant of `GapA.SweepExecution` for the buffered master route
(`MasterRepair2Buffered`): the fixed constants of `LegalStageBoundary` leave no stage buffer, so the
honest sweep is only required on entering families satisfying a buffer predicate `Buf s` off the
previous cuts, and must return a buffered stage-`(s + 1)` output (`buf_next`).

`Buf : ℕ → (Torus3D H.L → Bool) → GlobalStageState H.L → Prop` and
`BufIn P H Buf s η st cuts := ∀ E ∈ Ioo u v, E ∉ cuts → Buf s η (st E)` have exactly the shapes of
`Multiscale.MasterRepair2` (definitionally equal, so adapters are one-liners).

Exports: `sweepTransitionB` (the stage transition, via `StageTrans.nonClearing_stage_transition`),
`sweepTransitionB_buf_next`, `sweepTransitionB_cuts_mono`, `sweepTransitionB_evalE`,
`sweepTransitionB_pendingSet`, `sweepTransitionB_pending_guard`, `sweepTransitionB_pending_fresh`.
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

variable {P : ScaleParams} {H : HorizonConfig P}

/-- Buffered entering family (shape of `MasterRepair2.BufIn`). -/
def BufIn (P : ScaleParams) (H : HorizonConfig P)
    (Buf : ℕ → (Torus3D H.L → Bool) → GlobalStageState H.L → Prop) (s : ℕ)
    (η : Torus3D H.L → Bool) (st : ℝ → GlobalStageState H.L) (cuts : Finset ℝ) : Prop :=
  ∀ E ∈ Set.Ioo P.u P.v, E ∉ (cuts : Set ℝ) → Buf s η (st E)

structure SweepExecutionB (P : ScaleParams) (H : HorizonConfig P)
    (PrivCoord : Type) [Fintype PrivCoord] [DecidableEq PrivCoord]
    (PrivVal : PrivCoord → Type) [∀ c, Fintype (PrivVal c)] [∀ c, DecidableEq (PrivVal c)]
    (P_priv : Replay.FiniteProductSpace PrivCoord PrivVal)
    (privSite : PrivCoord → Torus3D H.L) (K : SweepConsts)
    (Buf : ℕ → (Torus3D H.L → Bool) → GlobalStageState H.L → Prop) where
  /-- Post-sweep, pre-reset state at stage `s + 1` (energy `E`). -/
  sweepState : ∀ (ω : FullOmega H.L H.m PrivCoord PrivVal) (s : Fin H.m)
    (st_in : ℝ → GlobalStageState H.L) (prevCuts : Finset ℝ),
    LegalEntering P H (fullOmegaTrueSign ω) s.val st_in prevCuts →
    BufIn P H Buf s.val (fullOmegaTrueSign ω) st_in prevCuts → ℝ → GlobalStageState H.L
  /-- First-reset displacement of the exact active variables. -/
  z₁ : ∀ ω s st_in prevCuts hleg hb (E : ℝ),
    {i // i ∈ (sweepState ω s st_in prevCuts hleg hb E).activeSet} → ℂ
  /-- Stored approximation of the post-reset solution. -/
  rStored₁ : ∀ ω s st_in prevCuts hleg hb (E : ℝ),
    {i // i ∈ (sweepState ω s st_in prevCuts hleg hb E).activeSet} → ℂ
  /-- Energy cuts after the sweep and the first reset. -/
  sweepCuts : ∀ (ω : FullOmega H.L H.m PrivCoord PrivVal) (s : Fin H.m)
    (st_in : ℝ → GlobalStageState H.L) (prevCuts : Finset ℝ),
    LegalEntering P H (fullOmegaTrueSign ω) s.val st_in prevCuts →
    BufIn P H Buf s.val (fullOmegaTrueSign ω) st_in prevCuts → Finset ℝ
  cellBound : ∀ (ω : FullOmega H.L H.m PrivCoord PrivVal) (s : Fin H.m)
    (st_in : ℝ → GlobalStageState H.L) (prevCuts : Finset ℝ),
    LegalEntering P H (fullOmegaTrueSign ω) s.val st_in prevCuts →
    BufIn P H Buf s.val (fullOmegaTrueSign ω) st_in prevCuts → ℕ
  cuts_mono : ∀ ω s st_in prevCuts hleg hb, prevCuts ⊆ sweepCuts ω s st_in prevCuts hleg hb
  evalE : ∀ ω s st_in (prevCuts : Finset ℝ) hleg hb,
    (∀ E ∈ Set.Ioo P.u P.v, E ∉ (prevCuts : Set ℝ) → (st_in E).E = E) →
    ∀ E ∈ Set.Ioo P.u P.v, E ∉ (sweepCuts ω s st_in prevCuts hleg hb : Set ℝ) →
      (sweepState ω s st_in prevCuts hleg hb E).E = E
  /-- Legality of the post-reset state on every open cell (comes from
  `StageTrans.prelimSweep_and_firstReset_legal`). -/
  legal_reset : ∀ ω s st_in prevCuts hleg hb,
    ∀ E ∈ Set.Ioo P.u P.v, E ∉ (sweepCuts ω s st_in prevCuts hleg hb : Set ℝ) →
      let st_sw := sweepState ω s st_in prevCuts hleg hb E
      let st_pre1 := SweepReset.updateActiveR st_sw
        (fun i => (st_sw.site i.1).rExact + z₁ ω s st_in prevCuts hleg hb E i)
        (rStored₁ ω s st_in prevCuts hleg hb E)
      st_pre1.stage = s.val + 1 ∧ LegalStageBoundary P H (fullOmegaTrueSign ω) st_pre1
  /-- The post-reset state is buffered at stage `s + 1` on every open cell. -/
  buf_next : ∀ ω s st_in prevCuts hleg hb,
    ∀ E ∈ Set.Ioo P.u P.v, E ∉ (sweepCuts ω s st_in prevCuts hleg hb : Set ℝ) →
      let st_sw := sweepState ω s st_in prevCuts hleg hb E
      Buf (s.val + 1) (fullOmegaTrueSign ω) (SweepReset.updateActiveR st_sw
        (fun i => (st_sw.site i.1).rExact + z₁ ω s st_in prevCuts hleg hb E i)
        (rStored₁ ω s st_in prevCuts hleg hb E))
  /-- The active set of the sweep output is constant on energy cells. -/
  active_const : ∀ ω s st_in prevCuts hleg hb,
    ∀ E₁ ∈ Set.Ioo P.u P.v, ∀ E₂ ∈ Set.Ioo P.u P.v,
      Replay.sameCell (sweepCuts ω s st_in prevCuts hleg hb) E₁ E₂ →
      (sweepState ω s st_in prevCuts hleg hb E₁).activeSet =
        (sweepState ω s st_in prevCuts hleg hb E₂).activeSet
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
  pending_guard : ∀ ω s st_in prevCuts hleg hb,
    ∀ E ∈ Set.Ioo P.u P.v, E ∉ (sweepCuts ω s st_in prevCuts hleg hb : Set ℝ) →
    ∀ y ∈ (sweepState ω s st_in prevCuts hleg hb E).pendingSet,
      (∃ y' ∈ (st_in E).pendingSet,
        (ResetGeom.torusL1Dist H.L y y' : ℝ) ≤ guardRad H K (s.val + 1)) ∨
      (∃ y'', (ResetGeom.torusL1Dist H.L y y'' : ℝ) ≤ guardRad H K (s.val + 1) ∧
        (ω ∈ ordNumFail s y'' ∨ lateAlarm H K s y'' ω))


section BuildB

variable {PrivCoord : Type} [Fintype PrivCoord] [DecidableEq PrivCoord]
  {PrivVal : PrivCoord → Type} [∀ c, Fintype (PrivVal c)] [∀ c, DecidableEq (PrivVal c)]
  {P_priv : Replay.FiniteProductSpace PrivCoord PrivVal} {privSite : PrivCoord → Torus3D H.L}
  {K : SweepConsts} {Buf : ℕ → (Torus3D H.L → Bool) → GlobalStageState H.L → Prop}

variable (X : SweepExecutionB P H PrivCoord PrivVal P_priv privSite K Buf)

/-- The buffered stage transition `s → s + 1` of the sweep + first reset. -/
def sweepTransitionB (ω : FullOmega H.L H.m PrivCoord PrivVal) (s : Fin H.m)
    (st_in : ℝ → GlobalStageState H.L) (prevCuts : Finset ℝ)
    (hleg : LegalEntering P H (fullOmegaTrueSign ω) s.val st_in prevCuts)
    (hb : BufIn P H Buf s.val (fullOmegaTrueSign ω) st_in prevCuts) :
    StageTransitionOutput P H (fullOmegaTrueSign ω) s.val :=
  nonClearing_stage_transition P H (fullOmegaTrueSign ω) s.val
    (X.sweepState ω s st_in prevCuts hleg hb) (X.z₁ ω s st_in prevCuts hleg hb)
    (X.rStored₁ ω s st_in prevCuts hleg hb) (X.sweepCuts ω s st_in prevCuts hleg hb)
    (X.cellBound ω s st_in prevCuts hleg hb) (X.legal_reset ω s st_in prevCuts hleg hb)
    (X.active_const ω s st_in prevCuts hleg hb)

variable (ω : FullOmega H.L H.m PrivCoord PrivVal) (s : Fin H.m)
  (st_in : ℝ → GlobalStageState H.L) (prevCuts : Finset ℝ)
  (hleg : LegalEntering P H (fullOmegaTrueSign ω) s.val st_in prevCuts)
  (hb : BufIn P H Buf s.val (fullOmegaTrueSign ω) st_in prevCuts)

theorem sweepTransitionB_stageCuts :
    (sweepTransitionB X ω s st_in prevCuts hleg hb).stageCuts =
      X.sweepCuts ω s st_in prevCuts hleg hb := rfl

/-- The output is buffered at stage `s + 1` off its cuts. -/
theorem sweepTransitionB_buf_next :
    BufIn P H Buf (s.val + 1) (fullOmegaTrueSign ω)
      (sweepTransitionB X ω s st_in prevCuts hleg hb).nextState
      (sweepTransitionB X ω s st_in prevCuts hleg hb).stageCuts :=
  fun E hE hnc => X.buf_next ω s st_in prevCuts hleg hb E hE hnc

theorem sweepTransitionB_cuts_mono :
    prevCuts ⊆ (sweepTransitionB X ω s st_in prevCuts hleg hb).stageCuts :=
  X.cuts_mono ω s st_in prevCuts hleg hb

theorem sweepTransitionB_evalE
    (hE : ∀ E ∈ Set.Ioo P.u P.v, E ∉ (prevCuts : Set ℝ) → (st_in E).E = E) :
    ∀ E ∈ Set.Ioo P.u P.v,
      E ∉ ((sweepTransitionB X ω s st_in prevCuts hleg hb).stageCuts : Set ℝ) →
      ((sweepTransitionB X ω s st_in prevCuts hleg hb).nextState E).E = E :=
  fun E hEuv hnc => X.evalE ω s st_in prevCuts hleg hb hE E hEuv hnc

theorem sweepTransitionB_pendingSet (E : ℝ) :
    ((sweepTransitionB X ω s st_in prevCuts hleg hb).nextState E).pendingSet =
      (X.sweepState ω s st_in prevCuts hleg hb E).pendingSet :=
  updateActiveR_pendingSet (X.sweepState ω s st_in prevCuts hleg hb E)
    (fun i => ((X.sweepState ω s st_in prevCuts hleg hb E).site i.1).rExact +
      X.z₁ ω s st_in prevCuts hleg hb E i)
    (X.rStored₁ ω s st_in prevCuts hleg hb E)

/-- Guard provenance of the buffered transition. -/
theorem sweepTransitionB_pending_guard (E : ℝ) (y : Torus3D H.L) (hE : E ∈ Set.Ioo P.u P.v)
    (hnc : E ∉ ((sweepTransitionB X ω s st_in prevCuts hleg hb).stageCuts : Set ℝ))
    (hy : y ∈ ((sweepTransitionB X ω s st_in prevCuts hleg hb).nextState E).pendingSet) :
    (∃ y' ∈ (st_in E).pendingSet,
      (ResetGeom.torusL1Dist H.L y y' : ℝ) ≤ guardRad H K (s.val + 1)) ∨
    (∃ y'', (ResetGeom.torusL1Dist H.L y y'' : ℝ) ≤ guardRad H K (s.val + 1) ∧
      (ω ∈ X.ordNumFail s y'' ∨ lateAlarm H K s y'' ω)) := by
  have hy' : y ∈ (X.sweepState ω s st_in prevCuts hleg hb E).pendingSet := by
    rw [← sweepTransitionB_pendingSet X ω s st_in prevCuts hleg hb E]; exact hy
  exact X.pending_guard ω s st_in prevCuts hleg hb E hE hnc y hy'

/-- Fresh-pending provenance of the buffered transition. -/
theorem sweepTransitionB_pending_fresh (E : ℝ) (y : Torus3D H.L) (hE : E ∈ Set.Ioo P.u P.v)
    (hnc : E ∉ ((sweepTransitionB X ω s st_in prevCuts hleg hb).stageCuts : Set ℝ))
    (hy : y ∈ ((sweepTransitionB X ω s st_in prevCuts hleg hb).nextState E).pendingSet)
    (hempty : (st_in E).pendingSet = ∅) :
    ∃ y'', (ResetGeom.torusL1Dist H.L y y'' : ℝ) ≤ guardRad H K (s.val + 1) ∧
      (ω ∈ X.ordNumFail s y'' ∨ lateAlarm H K s y'' ω) := by
  rcases sweepTransitionB_pending_guard X ω s st_in prevCuts hleg hb E y hE hnc hy with
    ⟨y', hy', _⟩ | h
  · rw [hempty] at hy'; exact absurd hy' (Finset.notMem_empty y')
  · exact h

end BuildB

end

end Anderson3D.GapA
