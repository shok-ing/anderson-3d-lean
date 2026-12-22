import Anderson3D.GapCGeoBirth
import Anderson3D.MasterRepair3FamRegular
import Anderson3D.MasterRepair2Wiring

/-!
# Master repair 3: wiring Part A and Part C to the two-level buffered run

* `GapA.SweepExecutionB2 … K Buf BufMid`: Part A's sweep execution for the two-level run
  `Buf s → sweep → BufMid (s+1) → commit → Buf (s+1)`.  Differences from `GapA.SweepExecutionB`:
  the output satisfies `BufMid (s+1)` (`buf_mid`) and, on non-clearing stages, `Buf (s+1)`
  (`buf_noclear`); and there is NO `pending_guard` field.  That field quantified over every
  buffered `st_in` (which may depend on `ω`) while the failure event `ordNumFail s y` is fixed; it is
  replaced by `RunPendingGuard`, the same statement at the honest run's own inputs only.
* `sweepTransitionB2` and its lemmas; `SweepExecutionB2.toSweepProbData`, `.toFamSweep`;
  `SweepExecutionB.toB2` (single-level sweeps are an instance, with `Buf = BufMid`) and
  `runPendingGuard_of_sweepExecutionB` (the old field implies the run-restricted one).
* `runSweepOut_eq_famRun`: Part C's `runSweepOut` is the honest sweep at the honest run `famRun`.
* `swOfF_dagProps`, `runSweepGuardProvenance_ofF`, `runCommitDataOfF`: Part B's DAG properties, Part C's
  guard provenance (P1) and `RunCommitData` on the two-level run.

`Buf` and `BufMid` are free family predicates (`FamPred`) throughout.
-/

namespace Anderson3D.GapA

open scoped BigOperators
open Set
open Anderson3D
open Anderson3D.StageState
open Anderson3D.StageTrans
open Anderson3D.Multiscale
open Anderson3D.Multiscale.MasterRepair3 (FamPred)
open AndersonTools

noncomputable section

variable {P : ScaleParams} {H : HorizonConfig P}

/-- **Two-level buffered sweep execution** (`Buf s → BufMid (s + 1)`), without guard provenance. -/
structure SweepExecutionB2 (P : ScaleParams) (H : HorizonConfig P)
    (PrivCoord : Type) [Fintype PrivCoord] [DecidableEq PrivCoord]
    (PrivVal : PrivCoord → Type) [∀ c, Fintype (PrivVal c)] [∀ c, DecidableEq (PrivVal c)]
    (P_priv : Replay.FiniteProductSpace PrivCoord PrivVal)
    (privSite : PrivCoord → Torus3D H.L) (K : SweepConsts)
    (Buf BufMid : FamPred H PrivCoord PrivVal) where
  /-- Post-sweep, pre-reset state at stage `s + 1` (energy `E`). -/
  sweepState : ∀ (ω : FullOmega H.L H.m PrivCoord PrivVal) (s : Fin H.m)
    (st_in : ℝ → GlobalStageState H.L) (prevCuts : Finset ℝ),
    LegalEntering P H (fullOmegaTrueSign ω) s.val st_in prevCuts →
    Buf s.val ω st_in prevCuts → ℝ → GlobalStageState H.L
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
    Buf s.val ω st_in prevCuts → Finset ℝ
  cellBound : ∀ (ω : FullOmega H.L H.m PrivCoord PrivVal) (s : Fin H.m)
    (st_in : ℝ → GlobalStageState H.L) (prevCuts : Finset ℝ),
    LegalEntering P H (fullOmegaTrueSign ω) s.val st_in prevCuts →
    Buf s.val ω st_in prevCuts → ℕ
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
  /-- The post-reset family satisfies `BufMid (s + 1)` with the new cuts. -/
  buf_mid : ∀ ω s st_in prevCuts hleg hb,
    BufMid (s.val + 1) ω (fun E => SweepReset.updateActiveR
      (sweepState ω s st_in prevCuts hleg hb E)
      (fun i => ((sweepState ω s st_in prevCuts hleg hb E).site i.1).rExact +
        z₁ ω s st_in prevCuts hleg hb E i)
      (rStored₁ ω s st_in prevCuts hleg hb E)) (sweepCuts ω s st_in prevCuts hleg hb)
  /-- The post-reset family satisfies `Buf (s + 1)` at non-clearing stages (no commit follows). -/
  buf_noclear : ∀ ω s st_in prevCuts hleg hb, ¬ (s.val + 1 ≤ H.J_clear) →
    Buf (s.val + 1) ω (fun E => SweepReset.updateActiveR
      (sweepState ω s st_in prevCuts hleg hb E)
      (fun i => ((sweepState ω s st_in prevCuts hleg hb E).site i.1).rExact +
        z₁ ω s st_in prevCuts hleg hb E i)
      (rStored₁ ω s st_in prevCuts hleg hb E)) (sweepCuts ω s st_in prevCuts hleg hb)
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

section BuildB2

variable {PrivCoord : Type} [Fintype PrivCoord] [DecidableEq PrivCoord]
  {PrivVal : PrivCoord → Type} [∀ c, Fintype (PrivVal c)] [∀ c, DecidableEq (PrivVal c)]
  {P_priv : Replay.FiniteProductSpace PrivCoord PrivVal} {privSite : PrivCoord → Torus3D H.L}
  {K : SweepConsts} {Buf BufMid : FamPred H PrivCoord PrivVal}

/-- The probability / DAG data of Part A's buffered sweep (constants from `K`). -/
def SweepExecutionB2.toSweepProbData (X : SweepExecutionB2 P H PrivCoord PrivVal P_priv privSite K Buf BufMid) :
    Multiscale.MasterRepair2.SweepProbData P H PrivCoord PrivVal P_priv privSite where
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
  dagCuts := X.dagCuts
  dagBound := X.dagBound
  hdagBound_pos := X.hdagBound_pos
  hdagBound_ord := X.hdagBound_ord
  ordNumFail := X.ordNumFail
  ordNumFail_supp := X.ordNumFail_supp
  ordNumFail_cyl := X.ordNumFail_cyl

/-- A single-level sweep execution is a two-level one with `BufMid = Buf`. -/
def SweepExecutionB.toB2 {Buf : ℕ → (Torus3D H.L → Bool) → GlobalStageState H.L → Prop}
    (X : SweepExecutionB P H PrivCoord PrivVal P_priv privSite K Buf) :
    SweepExecutionB2 P H PrivCoord PrivVal P_priv privSite K
      (FamPred.ofPointwise Buf) (FamPred.ofPointwise Buf) where
  sweepState := X.sweepState
  z₁ := X.z₁
  rStored₁ := X.rStored₁
  sweepCuts := X.sweepCuts
  cellBound := X.cellBound
  cuts_mono := X.cuts_mono
  evalE := X.evalE
  legal_reset := X.legal_reset
  buf_mid := X.buf_next
  buf_noclear := fun ω s st_in prevCuts hleg hb _ => X.buf_next ω s st_in prevCuts hleg hb
  active_const := X.active_const
  dagCuts := X.dagCuts
  dagBound := X.dagBound
  hdagBound_pos := X.hdagBound_pos
  hdagBound_ord := X.hdagBound_ord
  hdagBound_heat := X.hdagBound_heat
  hdag_step := X.hdag_step
  ordNumFail := X.ordNumFail
  ordNumFail_supp := X.ordNumFail_supp
  ordNumFail_cyl := X.ordNumFail_cyl

variable (X : SweepExecutionB2 P H PrivCoord PrivVal P_priv privSite K Buf BufMid)

/-- The buffered stage transition `s → s + 1` of the sweep + first reset. -/
def sweepTransitionB2 (ω : FullOmega H.L H.m PrivCoord PrivVal) (s : Fin H.m)
    (st_in : ℝ → GlobalStageState H.L) (prevCuts : Finset ℝ)
    (hleg : LegalEntering P H (fullOmegaTrueSign ω) s.val st_in prevCuts)
    (hb : Buf s.val ω st_in prevCuts) :
    StageTransitionOutput P H (fullOmegaTrueSign ω) s.val :=
  nonClearing_stage_transition P H (fullOmegaTrueSign ω) s.val
    (X.sweepState ω s st_in prevCuts hleg hb) (X.z₁ ω s st_in prevCuts hleg hb)
    (X.rStored₁ ω s st_in prevCuts hleg hb) (X.sweepCuts ω s st_in prevCuts hleg hb)
    (X.cellBound ω s st_in prevCuts hleg hb) (X.legal_reset ω s st_in prevCuts hleg hb)
    (X.active_const ω s st_in prevCuts hleg hb)

variable (ω : FullOmega H.L H.m PrivCoord PrivVal) (s : Fin H.m)
  (st_in : ℝ → GlobalStageState H.L) (prevCuts : Finset ℝ)
  (hleg : LegalEntering P H (fullOmegaTrueSign ω) s.val st_in prevCuts)
  (hb : Buf s.val ω st_in prevCuts)

theorem sweepTransitionB2_stageCuts :
    (sweepTransitionB2 X ω s st_in prevCuts hleg hb).stageCuts =
      X.sweepCuts ω s st_in prevCuts hleg hb := rfl

/-- The output satisfies `BufMid (s + 1)` off its cuts. -/
theorem sweepTransitionB2_buf_mid :
    BufMid (s.val + 1) ω
      (sweepTransitionB2 X ω s st_in prevCuts hleg hb).nextState
      (sweepTransitionB2 X ω s st_in prevCuts hleg hb).stageCuts :=
  X.buf_mid ω s st_in prevCuts hleg hb

/-- On non-clearing stages the output satisfies `Buf (s + 1)` off its cuts. -/
theorem sweepTransitionB2_buf_noclear (hnc : ¬ (s.val + 1 ≤ H.J_clear)) :
    Buf (s.val + 1) ω
      (sweepTransitionB2 X ω s st_in prevCuts hleg hb).nextState
      (sweepTransitionB2 X ω s st_in prevCuts hleg hb).stageCuts :=
  X.buf_noclear ω s st_in prevCuts hleg hb hnc

theorem sweepTransitionB2_cuts_mono :
    prevCuts ⊆ (sweepTransitionB2 X ω s st_in prevCuts hleg hb).stageCuts :=
  X.cuts_mono ω s st_in prevCuts hleg hb

theorem sweepTransitionB2_evalE
    (hE : ∀ E ∈ Set.Ioo P.u P.v, E ∉ (prevCuts : Set ℝ) → (st_in E).E = E) :
    ∀ E ∈ Set.Ioo P.u P.v,
      E ∉ ((sweepTransitionB2 X ω s st_in prevCuts hleg hb).stageCuts : Set ℝ) →
      ((sweepTransitionB2 X ω s st_in prevCuts hleg hb).nextState E).E = E :=
  fun E hEuv hnc => X.evalE ω s st_in prevCuts hleg hb hE E hEuv hnc

theorem sweepTransitionB2_pendingSet (E : ℝ) :
    ((sweepTransitionB2 X ω s st_in prevCuts hleg hb).nextState E).pendingSet =
      (X.sweepState ω s st_in prevCuts hleg hb E).pendingSet :=
  updateActiveR_pendingSet (X.sweepState ω s st_in prevCuts hleg hb E)
    (fun i => ((X.sweepState ω s st_in prevCuts hleg hb E).site i.1).rExact +
      X.z₁ ω s st_in prevCuts hleg hb E i)
    (X.rStored₁ ω s st_in prevCuts hleg hb E)

/-- Guard provenance of the sweep AT ONE INPUT: a site pending after the sweep was pending before
it nearby, or has a nearby birth leaf. -/
def SweepExecutionB2.PendingGuardAt : Prop :=
  ∀ E ∈ Set.Ioo P.u P.v, E ∉ (X.sweepCuts ω s st_in prevCuts hleg hb : Set ℝ) →
    ∀ y ∈ (X.sweepState ω s st_in prevCuts hleg hb E).pendingSet,
      (∃ y' ∈ (st_in E).pendingSet,
        (ResetGeom.torusL1Dist H.L y y' : ℝ) ≤ guardRad H K (s.val + 1)) ∨
      (∃ y'', (ResetGeom.torusL1Dist H.L y y'' : ℝ) ≤ guardRad H K (s.val + 1) ∧
        (ω ∈ X.ordNumFail s y'' ∨ lateAlarm H K s y'' ω))

/-- Birth form of the guard provenance AT ONE INPUT (`GapC.RunSweepBirthProvenance`): the guard
radius of `PendingGuardAt`, or a birth leaf within `gL` and a pending component of more than
`e^{ν z}` sites.  A rejected tile makes all its active sites pending, so its label may be farther
away than the guard radius. -/
def SweepExecutionB2.BirthGuardAt (gL : ℕ → ℝ) (Rc : ℕ → ℕ) : Prop :=
  ∀ E ∈ Set.Ioo P.u P.v, E ∉ (X.sweepCuts ω s st_in prevCuts hleg hb : Set ℝ) →
    ∀ y ∈ (X.sweepState ω s st_in prevCuts hleg hb E).pendingSet,
      (∃ y' ∈ (st_in E).pendingSet,
        (ResetGeom.torusL1Dist H.L y y' : ℝ) ≤ guardRad H K (s.val + 1)) ∨
      (∃ y'', (ResetGeom.torusL1Dist H.L y y'' : ℝ) ≤ guardRad H K (s.val + 1) ∧
        (ω ∈ X.ordNumFail s y'' ∨ lateAlarm H K s y'' ω)) ∨
      ((∃ y'', (ResetGeom.torusL1Dist H.L y y'' : ℝ) ≤ gL (s.val + 1) ∧
          (ω ∈ X.ordNumFail s y'' ∨ lateAlarm H K s y'' ω)) ∧
        Real.exp (Freedman.nuPar * H.zClock (s.val + 1)) <
          ((StageTrans.pendComp (X.sweepState ω s st_in prevCuts hleg hb E).pendingSet
            (Rc (s.val + 1)) y).card : ℝ))

end BuildB2

/-- The two-level sweep as a `MasterRepair3.FamSweep` (`run := sweepTransitionB2 X`). -/
def SweepExecutionB2.toFamSweep
    {PrivCoord : Type} [Fintype PrivCoord] [DecidableEq PrivCoord]
    {PrivVal : PrivCoord → Type} [∀ c, Fintype (PrivVal c)] [∀ c, DecidableEq (PrivVal c)]
    {P_priv : Replay.FiniteProductSpace PrivCoord PrivVal} {privSite : PrivCoord → Torus3D H.L}
    {K : SweepConsts} {Buf BufMid : FamPred H PrivCoord PrivVal}
    (X : SweepExecutionB2 P H PrivCoord PrivVal P_priv privSite K Buf BufMid) :
    Multiscale.MasterRepair3.FamSweep P H PrivCoord PrivVal Buf BufMid where
  run ω s st_in prevCuts hleg hb := sweepTransitionB2 X ω s st_in prevCuts hleg hb
  buf_mid ω s st_in prevCuts hleg hb := sweepTransitionB2_buf_mid X ω s st_in prevCuts hleg hb
  buf_noclear ω s st_in prevCuts hleg hb hnc :=
    sweepTransitionB2_buf_noclear X ω s st_in prevCuts hleg hb hnc
  cuts_mono ω s st_in prevCuts hleg hb := sweepTransitionB2_cuts_mono X ω s st_in prevCuts hleg hb
  evalE_eq ω s st_in prevCuts hleg hb hE := sweepTransitionB2_evalE X ω s st_in prevCuts hleg hb hE

end

end Anderson3D.GapA

namespace Anderson3D.Multiscale.MasterRepair3

open Anderson3D Anderson3D.StageState Anderson3D.Multiscale AndersonTools
open Anderson3D.Multiscale.MasterRepair2 (SweepProbData)

noncomputable section

variable {P : ScaleParams} {H : HorizonConfig P}
    {PrivCoord : Type} [Fintype PrivCoord] [DecidableEq PrivCoord]
    {PrivVal : PrivCoord → Type} [∀ c, Fintype (PrivVal c)] [∀ c, DecidableEq (PrivVal c)]
    {P_priv : Replay.FiniteProductSpace PrivCoord PrivVal}
    {privSite : PrivCoord → Torus3D H.L}
    {Buf BufMid : FamPred H PrivCoord PrivVal}

/-- The honest sweep only depends on the accumulator it is run on. -/
lemma famSweep_congr (SW : FamSweep P H PrivCoord PrivVal Buf BufMid)
    (ω : FullOmega H.L H.m PrivCoord PrivVal) (s : Fin H.m)
    (acc : FamAcc Buf ω s.val)
    (a : StageExecAcc P H (fullOmegaTrueSign ω) s.val) (h : a = acc.toStageExecAcc)
    (hb : Buf s.val ω a.state a.cuts) :
    SW.run ω s a.state a.cuts a.legal hb = SW.run ω s acc.state acc.cuts acc.legal acc.buf := by
  subst h; rfl

/-- **On the run, Part C's `runSweepOut` is the honest sweep at the honest run `famRun`.** -/
theorem runSweepOut_eq_famRun (SP : SweepProbData P H PrivCoord PrivVal P_priv privSite)
    (SW : FamSweep P H PrivCoord PrivVal Buf BufMid)
    (CM : FamCommit P H PrivCoord PrivVal Buf BufMid) (S0 : Stage0StartData P H)
    (hbuf0 : ∀ ω : FullOmega H.L H.m PrivCoord PrivVal, Buf 0 ω (initStageState P H S0) S0.initCuts)
    (ht : HeatProcessExecContract P H PrivCoord PrivVal P_priv privSite (swOfF SP SW CM S0 hbuf0))
    (ω : FullOmega H.L H.m PrivCoord PrivVal) (k : ℕ) (hk : k + 1 ≤ H.m) :
    GapC.runSweepOut P H S0 (inputsOfF SP SW CM S0 hbuf0 ht) ω k hk =
      SW.run ω ⟨k, Nat.lt_of_succ_le hk⟩
        (famRun SW CM S0 hbuf0 ω k (Nat.le_of_succ_le hk)).state
        (famRun SW CM S0 hbuf0 ω k (Nat.le_of_succ_le hk)).cuts
        (famRun SW CM S0 hbuf0 ω k (Nat.le_of_succ_le hk)).legal
        (famRun SW CM S0 hbuf0 ω k (Nat.le_of_succ_le hk)).buf :=
  (runSweepOut_eqF SP SW CM S0 hbuf0 ht ω k hk).trans
    (famSweep_congr SW ω ⟨k, Nat.lt_of_succ_le hk⟩ _ _
      (repairedRun_eq_famRun SP SW CM S0 hbuf0 ht ω k (Nat.le_of_succ_le hk)) _)

section GapAWiring

variable {K : GapA.SweepConsts}
    (X : GapA.SweepExecutionB2 P H PrivCoord PrivVal P_priv privSite K Buf BufMid)
    (CM : FamCommit P H PrivCoord PrivVal Buf BufMid)
    (S0 : Stage0StartData P H)
    (hbuf0 : ∀ ω : FullOmega H.L H.m PrivCoord PrivVal, Buf 0 ω (initStageState P H S0) S0.initCuts)

/-- Part B's DAG properties for `swOfF` built from Part A's two-level sweep, for any heat cut-count
constant `C ≥ K.C_heat_cut`. -/
theorem swOfF_dagProps {C : ℝ} (hC : K.C_heat_cut ≤ C) :
    GapB.SwDagProps (swOfF X.toSweepProbData X.toFamSweep CM S0 hbuf0) C where
  hC_nn := K.hCheat_nn.trans hC
  hstep := X.hdag_step
  hheat v hv := (X.hdagBound_heat v hv).trans
    (mul_le_mul_of_nonneg_right hC (sq_nonneg _))

/-- **Guard provenance of the sweep, required only at the honest run's own inputs.** Stated on
`famRun`, before any heat contract is chosen. -/
def RunPendingGuard : Prop :=
  ∀ (ω : FullOmega H.L H.m PrivCoord PrivVal) (s : Fin H.m),
    X.PendingGuardAt ω s
      (famRun X.toFamSweep CM S0 hbuf0 ω s.val s.isLt.le).state
      (famRun X.toFamSweep CM S0 hbuf0 ω s.val s.isLt.le).cuts
      (famRun X.toFamSweep CM S0 hbuf0 ω s.val s.isLt.le).legal
      (famRun X.toFamSweep CM S0 hbuf0 ω s.val s.isLt.le).buf

/-- **Run-restricted guard provenance (P1)**, radius `guardRad H K`. -/
theorem runSweepGuardProvenance_ofF (hG : RunPendingGuard X CM S0 hbuf0)
    (ht : HeatProcessExecContract P H PrivCoord PrivVal P_priv privSite
      (swOfF X.toSweepProbData X.toFamSweep CM S0 hbuf0)) :
    GapC.RunSweepGuardProvenance P H S0
      (inputsOfF X.toSweepProbData X.toFamSweep CM S0 hbuf0 ht) (GapA.guardRad H K) := by
  intro ω k hk E y hE hnc hy
  rw [runSweepOut_eq_famRun X.toSweepProbData X.toFamSweep CM S0 hbuf0 ht ω k hk] at hnc hy
  rw [repairedRun_eq_famRun X.toSweepProbData X.toFamSweep CM S0 hbuf0 ht ω k
    (Nat.le_of_succ_le hk)]
  have hy' := (GapA.sweepTransitionB2_pendingSet X ω ⟨k, Nat.lt_of_succ_le hk⟩ _ _ _ _ E).subset hy
  rcases hG ω ⟨k, Nat.lt_of_succ_le hk⟩ E hE hnc y hy' with h | ⟨y'', hd, hf⟩
  · exact Or.inl h
  · refine Or.inr ⟨y'', hd, ?_⟩
    rcases hf with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inr h)

/-- **Birth form of the guard provenance, required only at the honest run's own inputs.** -/
def RunBirthGuard (gL : ℕ → ℝ) (Rc : ℕ → ℕ) : Prop :=
  ∀ (ω : FullOmega H.L H.m PrivCoord PrivVal) (s : Fin H.m),
    X.BirthGuardAt ω s
      (famRun X.toFamSweep CM S0 hbuf0 ω s.val s.isLt.le).state
      (famRun X.toFamSweep CM S0 hbuf0 ω s.val s.isLt.le).cuts
      (famRun X.toFamSweep CM S0 hbuf0 ω s.val s.isLt.le).legal
      (famRun X.toFamSweep CM S0 hbuf0 ω s.val s.isLt.le).buf gL Rc

variable {X CM S0 hbuf0} in
theorem RunPendingGuard.toBirth (h : RunPendingGuard X CM S0 hbuf0) (gL : ℕ → ℝ) (Rc : ℕ → ℕ) :
    RunBirthGuard X CM S0 hbuf0 gL Rc := fun ω s E hE hc y hy =>
  (h ω s E hE hc y hy).imp id Or.inl

/-- **Run-restricted birth provenance (P1)**, guard radius `guardRad H K`. -/
theorem runSweepBirthProvenance_ofF {gL : ℕ → ℝ} {Rc : ℕ → ℕ}
    (hG : RunBirthGuard X CM S0 hbuf0 gL Rc)
    (ht : HeatProcessExecContract P H PrivCoord PrivVal P_priv privSite
      (swOfF X.toSweepProbData X.toFamSweep CM S0 hbuf0)) :
    GapC.RunSweepBirthProvenance P H S0
      (inputsOfF X.toSweepProbData X.toFamSweep CM S0 hbuf0 ht) (GapA.guardRad H K) gL Rc := by
  intro ω k hk E y hE hnc hy
  rw [runSweepOut_eq_famRun X.toSweepProbData X.toFamSweep CM S0 hbuf0 ht ω k hk] at hnc hy ⊢
  rw [repairedRun_eq_famRun X.toSweepProbData X.toFamSweep CM S0 hbuf0 ht ω k
    (Nat.le_of_succ_le hk)]
  have hset := GapA.sweepTransitionB2_pendingSet X ω ⟨k, Nat.lt_of_succ_le hk⟩
    (famRun X.toFamSweep CM S0 hbuf0 ω k (Nat.le_of_succ_le hk)).state
    (famRun X.toFamSweep CM S0 hbuf0 ω k (Nat.le_of_succ_le hk)).cuts
    (famRun X.toFamSweep CM S0 hbuf0 ω k (Nat.le_of_succ_le hk)).legal
    (famRun X.toFamSweep CM S0 hbuf0 ω k (Nat.le_of_succ_le hk)).buf E
  have hleaf : ∀ y'', (ω ∈ X.ordNumFail ⟨k, Nat.lt_of_succ_le hk⟩ y'' ∨
      GapA.lateAlarm H K ⟨k, Nat.lt_of_succ_le hk⟩ y'' ω) →
      GapC.birthLeaf P H (inputsOfF X.toSweepProbData X.toFamSweep CM S0 hbuf0 ht)
        ⟨k, Nat.lt_of_succ_le hk⟩ y'' ω := fun y'' h => h.imp id Or.inr
  rcases hG ω ⟨k, Nat.lt_of_succ_le hk⟩ E hE hnc y (hset.subset hy) with
    h | ⟨y'', hd, hf⟩ | ⟨⟨y'', hd, hf⟩, hbig⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl ⟨y'', hd, hleaf y'' hf⟩)
  · refine Or.inr (Or.inr ⟨⟨y'', hd, hleaf y'' hf⟩, ?_⟩)
    exact hbig.trans_eq (by rw [← hset]; rfl)

end GapAWiring

/-- The all-inputs `pending_guard` field of a single-level sweep gives the run-restricted one. -/
theorem runPendingGuard_of_sweepExecutionB {K : GapA.SweepConsts}
    {Buf : ℕ → (Torus3D H.L → Bool) → GlobalStageState H.L → Prop}
    (X : GapA.SweepExecutionB P H PrivCoord PrivVal P_priv privSite K Buf)
    (CM : FamCommit P H PrivCoord PrivVal (FamPred.ofPointwise Buf) (FamPred.ofPointwise Buf))
    (S0 : Stage0StartData P H)
    (hbuf0 : ∀ ω : FullOmega H.L H.m PrivCoord PrivVal,
      FamPred.ofPointwise Buf 0 ω (initStageState P H S0) S0.initCuts) :
    RunPendingGuard X.toB2 CM S0 hbuf0 :=
  fun ω s => X.pending_guard ω s _ _ _ _

section GapCWiring

variable (SP : SweepProbData P H PrivCoord PrivVal P_priv privSite)
    (SW : FamSweep P H PrivCoord PrivVal Buf BufMid)
    (D : ∀ (ω : FullOmega H.L H.m PrivCoord PrivVal) (s : Fin H.m), s.val + 1 ≤ H.J_clear →
      ∀ pre : StageTransitionOutput P H (fullOmegaTrueSign ω) s.val,
      BufMid (s.val + 1) ω pre.nextState pre.stageCuts →
        GapC.CommitStepData P H (fullOmegaTrueSign ω) s.val pre)
    (hD : ∀ ω s hclear pre hb,
      Buf (s.val + 1) ω
        (GapC.commitOfData pre (D ω s hclear pre hb)).nextState
        (GapC.commitOfData pre (D ω s hclear pre hb)).stageCuts)
    (S0 : Stage0StartData P H)
    (hbuf0 : ∀ ω : FullOmega H.L H.m PrivCoord PrivVal, Buf 0 ω (initStageState P H S0) S0.initCuts)
    (ht : HeatProcessExecContract P H PrivCoord PrivVal P_priv privSite
      (swOfF SP SW (FamCommit.ofData Buf BufMid D hD) S0 hbuf0))

/-- **Part C's `RunCommitData` for the honest commit**: on the run, `runCommitReset` (= `cmOfF`) is
`commitOfData` for the commit data `D` at the run's own (`BufMid`) sweep output. -/
def runCommitDataOfF :
    GapC.RunCommitData P H S0 (inputsOfF SP SW (FamCommit.ofData Buf BufMid D hD) S0 hbuf0 ht) where
  D ω k hk hclear := D ω ⟨k, Nat.lt_of_succ_le hk⟩ hclear _
    (runSweepOut_bufMidF SP SW (FamCommit.ofData Buf BufMid D hD) S0 hbuf0 ht ω k hk)
  cuts_eq ω k hk hclear := by
    rw [show (inputsOfF SP SW (FamCommit.ofData Buf BufMid D hD) S0 hbuf0 ht).cm =
      cmOfF SW (FamCommit.ofData Buf BufMid D hD) S0 hbuf0 from rfl,
      cmOfF_run_of_buf SW (FamCommit.ofData Buf BufMid D hD) S0 hbuf0 ω _ hclear _
        (runSweepOut_bufMidF SP SW (FamCommit.ofData Buf BufMid D hD) S0 hbuf0 ht ω k hk)]
    rfl
  next_eq ω k hk hclear := by
    rw [show (inputsOfF SP SW (FamCommit.ofData Buf BufMid D hD) S0 hbuf0 ht).cm =
      cmOfF SW (FamCommit.ofData Buf BufMid D hD) S0 hbuf0 from rfl,
      cmOfF_run_of_buf SW (FamCommit.ofData Buf BufMid D hD) S0 hbuf0 ω _ hclear _
        (runSweepOut_bufMidF SP SW (FamCommit.ofData Buf BufMid D hD) S0 hbuf0 ht ω k hk)]
    rfl

/-- The data of `runCommitDataOfF` is `D` at the run's own sweep output. -/
theorem runCommitDataOfF_D (ω : FullOmega H.L H.m PrivCoord PrivVal) (k : ℕ) (hk : k + 1 ≤ H.m)
    (hclear : k + 1 ≤ H.J_clear) :
    (runCommitDataOfF SP SW D hD S0 hbuf0 ht).D ω k hk hclear =
      D ω ⟨k, Nat.lt_of_succ_le hk⟩ hclear _
        (runSweepOut_bufMidF SP SW (FamCommit.ofData Buf BufMid D hD) S0 hbuf0 ht ω k hk) := rfl

end GapCWiring

end

end Anderson3D.Multiscale.MasterRepair3
