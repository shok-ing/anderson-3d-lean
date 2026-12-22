import Anderson3D.MasterRepair2Buffered
import Anderson3D.GapAContractB
import Anderson3D.GapALegalBuffer
import Anderson3D.GapB2
import Anderson3D.GapCRunRestricted

/-!
# Master repair 2: wiring Part A (`SweepExecutionB`) and Part C (`RunCommitData`) to the buffered run

* `GapA.SweepExecutionB.toSweepProbData X` / `.toBufferedSweep X`: adapters from Part A's buffered
  sweep execution (`run := sweepTransitionB X`).
* `swOf_dagProps`: Part B's `SwDagProps` for `swOf` (the DAG fields are Part A's, unchanged).
* `runSweepOut_eq`: on the run, Part C's `runSweepOut` IS the honest sweep `SW.run` (the fallback
  is never taken).
* `runSweepGuardProvenance_ofB`: Part C's run-restricted guard provenance (P1) from Part A's
  `sweepTransitionB_pending_guard`, with radius `guardRad H K`.
* `runCommitDataOf`: Part C's `RunCommitData` for the honest commit `BufferedCommit.ofData`, whose
  `cuts_eq` / `next_eq` are given by `cmOf_run_of_buf` on the run.
-/

namespace Anderson3D.GapA.SweepExecutionB

open Anderson3D Anderson3D.StageState Anderson3D.Multiscale AndersonTools

noncomputable section

variable {P : ScaleParams} {H : HorizonConfig P}
    {PrivCoord : Type} [Fintype PrivCoord] [DecidableEq PrivCoord]
    {PrivVal : PrivCoord → Type} [∀ c, Fintype (PrivVal c)] [∀ c, DecidableEq (PrivVal c)]
    {P_priv : Replay.FiniteProductSpace PrivCoord PrivVal}
    {privSite : PrivCoord → Torus3D H.L} {K : SweepConsts}
    {Buf : ℕ → (Torus3D H.L → Bool) → GlobalStageState H.L → Prop}

/-- The probability / DAG data of Part A's buffered sweep (constants from `K`). -/
def toSweepProbData (X : SweepExecutionB P H PrivCoord PrivVal P_priv privSite K Buf) :
    MasterRepair2.SweepProbData P H PrivCoord PrivVal P_priv privSite where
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

/-- Part A's buffered sweep as a `MasterRepair2.BufferedSweep` (`run := sweepTransitionB X`). -/
def toBufferedSweep (X : SweepExecutionB P H PrivCoord PrivVal P_priv privSite K Buf) :
    MasterRepair2.BufferedSweep P H PrivCoord PrivVal Buf where
  run ω s st_in prevCuts hleg hb := sweepTransitionB X ω s st_in prevCuts hleg hb
  buf_next ω s st_in prevCuts hleg hb := sweepTransitionB_buf_next X ω s st_in prevCuts hleg hb
  cuts_mono ω s st_in prevCuts hleg hb := sweepTransitionB_cuts_mono X ω s st_in prevCuts hleg hb
  evalE_eq ω s st_in prevCuts hleg hb hE := sweepTransitionB_evalE X ω s st_in prevCuts hleg hb hE

end

end Anderson3D.GapA.SweepExecutionB

namespace Anderson3D.Multiscale.MasterRepair2

open Anderson3D Anderson3D.StageState Anderson3D.Multiscale AndersonTools

noncomputable section

variable {P : ScaleParams} {H : HorizonConfig P}
    {PrivCoord : Type} [Fintype PrivCoord] [DecidableEq PrivCoord]
    {PrivVal : PrivCoord → Type} [∀ c, Fintype (PrivVal c)] [∀ c, DecidableEq (PrivVal c)]
    {P_priv : Replay.FiniteProductSpace PrivCoord PrivVal}
    {privSite : PrivCoord → Torus3D H.L}
    {Buf : ℕ → (Torus3D H.L → Bool) → GlobalStageState H.L → Prop}

section Generic

variable (SP : SweepProbData P H PrivCoord PrivVal P_priv privSite)
    (SW : BufferedSweep P H PrivCoord PrivVal Buf) (CM : BufferedCommit P H PrivCoord PrivVal Buf)
    (S0 : Stage0StartData P H)
    (hbuf0 : ∀ η : Torus3D H.L → Bool, BufIn P H Buf 0 η (initStageState P H S0) S0.initCuts)
    (ht : HeatProcessExecContract P H PrivCoord PrivVal P_priv privSite (swOf SP SW CM S0 hbuf0))

/-- **On the run, Part C's `runSweepOut` is the honest buffered sweep** (no fallback). -/
theorem runSweepOut_eq (ω : FullOmega H.L H.m PrivCoord PrivVal) (k : ℕ) (hk : k + 1 ≤ H.m) :
    GapC.runSweepOut P H S0 (inputsOf SP SW CM S0 hbuf0 ht) ω k hk =
      SW.run ω ⟨k, Nat.lt_of_succ_le hk⟩
        (GapC.repairedRun P H S0 (inputsOf SP SW CM S0 hbuf0 ht) ω k (Nat.le_of_succ_le hk)).state
        (GapC.repairedRun P H S0 (inputsOf SP SW CM S0 hbuf0 ht) ω k (Nat.le_of_succ_le hk)).cuts
        (GapC.repairedRun P H S0 (inputsOf SP SW CM S0 hbuf0 ht) ω k (Nat.le_of_succ_le hk)).legal
        (repairedRun_buffered SP SW CM S0 hbuf0 ht ω k (Nat.le_of_succ_le hk)) :=
  swOf_run_of_buf SP SW CM S0 hbuf0 ω ⟨k, Nat.lt_of_succ_le hk⟩ _ _ _ _

/-- The run's sweep output is buffered at stage `k + 1`. -/
theorem runSweepOut_buffered (ω : FullOmega H.L H.m PrivCoord PrivVal) (k : ℕ) (hk : k + 1 ≤ H.m) :
    BufIn P H Buf (k + 1) (fullOmegaTrueSign ω)
      (GapC.runSweepOut P H S0 (inputsOf SP SW CM S0 hbuf0 ht) ω k hk).nextState
      (GapC.runSweepOut P H S0 (inputsOf SP SW CM S0 hbuf0 ht) ω k hk).stageCuts := by
  rw [runSweepOut_eq SP SW CM S0 hbuf0 ht ω k hk]
  exact SW.buf_next _ _ _ _ _ _

end Generic

section GapAWiring

variable {K : GapA.SweepConsts}
    (X : GapA.SweepExecutionB P H PrivCoord PrivVal P_priv privSite K Buf)
    (CM : BufferedCommit P H PrivCoord PrivVal Buf)
    (S0 : Stage0StartData P H)
    (hbuf0 : ∀ η : Torus3D H.L → Bool, BufIn P H Buf 0 η (initStageState P H S0) S0.initCuts)

/-- Part B's DAG properties for `swOf` built from Part A's buffered sweep, for any heat cut-count
constant `C ≥ K.C_heat_cut`. -/
theorem swOf_dagProps {C : ℝ} (hC : K.C_heat_cut ≤ C) :
    GapB.SwDagProps (swOf X.toSweepProbData X.toBufferedSweep CM S0 hbuf0) C where
  hC_nn := K.hCheat_nn.trans hC
  hstep := X.hdag_step
  hheat v hv := (X.hdagBound_heat v hv).trans
    (mul_le_mul_of_nonneg_right hC (sq_nonneg _))

/-- **Run-restricted guard provenance (P1)** from Part A's buffered sweep, radius `guardRad H K`. -/
theorem runSweepGuardProvenance_ofB
    (ht : HeatProcessExecContract P H PrivCoord PrivVal P_priv privSite
      (swOf X.toSweepProbData X.toBufferedSweep CM S0 hbuf0)) :
    GapC.RunSweepGuardProvenance P H S0
      (inputsOf X.toSweepProbData X.toBufferedSweep CM S0 hbuf0 ht) (GapA.guardRad H K) := by
  intro ω k hk E y hE hnc hy
  rw [runSweepOut_eq X.toSweepProbData X.toBufferedSweep CM S0 hbuf0 ht ω k hk] at hnc hy
  rcases GapA.sweepTransitionB_pending_guard X ω ⟨k, Nat.lt_of_succ_le hk⟩ _ _ _ _ E y hE hnc hy with
    h | ⟨y'', hd, hf⟩
  · exact Or.inl h
  · refine Or.inr ⟨y'', hd, ?_⟩
    rcases hf with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inr h)

end GapAWiring

section GapCWiring

variable (SP : SweepProbData P H PrivCoord PrivVal P_priv privSite)
    (SW : BufferedSweep P H PrivCoord PrivVal Buf)
    (D : ∀ (ω : FullOmega H.L H.m PrivCoord PrivVal) (s : Fin H.m), s.val + 1 ≤ H.J_clear →
      ∀ pre : StageTransitionOutput P H (fullOmegaTrueSign ω) s.val,
      BufIn P H Buf (s.val + 1) (fullOmegaTrueSign ω) pre.nextState pre.stageCuts →
        GapC.CommitStepData P H (fullOmegaTrueSign ω) s.val pre)
    (hD : ∀ ω s hclear pre hb,
      BufIn P H Buf (s.val + 1) (fullOmegaTrueSign ω)
        (GapC.commitOfData pre (D ω s hclear pre hb)).nextState
        (GapC.commitOfData pre (D ω s hclear pre hb)).stageCuts)
    (S0 : Stage0StartData P H)
    (hbuf0 : ∀ η : Torus3D H.L → Bool, BufIn P H Buf 0 η (initStageState P H S0) S0.initCuts)
    (ht : HeatProcessExecContract P H PrivCoord PrivVal P_priv privSite
      (swOf SP SW (BufferedCommit.ofData Buf D hD) S0 hbuf0))

/-- **Part C's `RunCommitData` for the honest commit**: on the run, `runCommitReset` (= `cmOf`) is
`commitOfData` for the commit data `D` at the run's own (buffered) sweep output. -/
def runCommitDataOf :
    GapC.RunCommitData P H S0 (inputsOf SP SW (BufferedCommit.ofData Buf D hD) S0 hbuf0 ht) where
  D ω k hk hclear := D ω ⟨k, Nat.lt_of_succ_le hk⟩ hclear _
    (runSweepOut_buffered SP SW (BufferedCommit.ofData Buf D hD) S0 hbuf0 ht ω k hk)
  cuts_eq ω k hk hclear := by
    rw [show (inputsOf SP SW (BufferedCommit.ofData Buf D hD) S0 hbuf0 ht).cm =
      cmOf SW (BufferedCommit.ofData Buf D hD) S0 hbuf0 from rfl,
      cmOf_run_of_buf SW (BufferedCommit.ofData Buf D hD) S0 hbuf0 ω _ hclear _
        (runSweepOut_buffered SP SW (BufferedCommit.ofData Buf D hD) S0 hbuf0 ht ω k hk)]
    rfl
  next_eq ω k hk hclear := by
    rw [show (inputsOf SP SW (BufferedCommit.ofData Buf D hD) S0 hbuf0 ht).cm =
      cmOf SW (BufferedCommit.ofData Buf D hD) S0 hbuf0 from rfl,
      cmOf_run_of_buf SW (BufferedCommit.ofData Buf D hD) S0 hbuf0 ω _ hclear _
        (runSweepOut_buffered SP SW (BufferedCommit.ofData Buf D hD) S0 hbuf0 ht ω k hk)]
    rfl

/-- The data of `runCommitDataOf` is `D` at the run's own sweep output. -/
theorem runCommitDataOf_D (ω : FullOmega H.L H.m PrivCoord PrivVal) (k : ℕ) (hk : k + 1 ≤ H.m)
    (hclear : k + 1 ≤ H.J_clear) :
    (runCommitDataOf SP SW D hD S0 hbuf0 ht).D ω k hk hclear =
      D ω ⟨k, Nat.lt_of_succ_le hk⟩ hclear _
        (runSweepOut_buffered SP SW (BufferedCommit.ofData Buf D hD) S0 hbuf0 ht ω k hk) := rfl

end GapCWiring

end

end Anderson3D.Multiscale.MasterRepair2
