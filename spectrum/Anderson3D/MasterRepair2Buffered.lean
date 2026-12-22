import Anderson3D.GapCCommit

/-!
# Master repair 2: buffered legality carried by the run

`LegalStageBoundary` uses fixed constants without an interior buffer, so an honest sweep cannot map
EVERY legal stage-`s` family to a legal stage-`(s+1)` family, as `SweepResetExecContract.runSweepReset`
(and `GapC.CommitCoreContract.runCommitReset`, through `CommitStepData.hlegal` for every `pre`)
demand.  The honest operators are only defined on families satisfying a stage-indexed buffered
predicate `Buf s η st` (Part A's `BufferedLegal`; here an arbitrary predicate).

Repair without changing any downstream type:

1. `BufferedSweep Buf` / `BufferedCommit Buf`: the honest operators, defined ONLY on buffered
   inputs, returning legal outputs that are again buffered.
2. `bufRun`: the honest run (from `S0`, the honest sweep and the honest commit), carrying legality,
   energy labels and the buffered invariant.
3. `swOf` / `cmOf`: a `SweepResetExecContract` / `GapC.CommitCoreContract` that applies the honest
   operator on buffered inputs and, ON NON-BUFFERED INPUTS ONLY, a FALLBACK: the honest run's own
   stage-`(s+1)` output along `ω` (with the input cuts added).  The fallback only serves to inhabit
   the contracts' ∀-legal-input generality; it is NEVER used on the run.  The probability fields of
   `swOf` (`dagCuts`, `ordNumFail`, …) are those of the honest buffered sweep (`SweepProbData`),
   copied unchanged and independent of the fallback (`swOf_prob_fields`).
4. **Key lemma** `repairedRun_eq_bufRun`: `GapC.repairedRun` with these contracts (and any heat
   contract) IS the honest run, at every stage.  Hence `GapC.repairedFinalState`, `runPendingEv`,
   `runNewPendingEv` and everything Part C's geometry and the master theorem speak about are about
   the honest buffered run (`repairedFinalState_eq_bufRun`, `repairedRun_buffered`).
-/

namespace Anderson3D.Multiscale.MasterRepair2

open scoped BigOperators
open Anderson3D Anderson3D.StageState Anderson3D.Multiscale AndersonTools

noncomputable section

variable {P : ScaleParams} {H : HorizonConfig P}
    {PrivCoord : Type} [Fintype PrivCoord] [DecidableEq PrivCoord]
    {PrivVal : PrivCoord → Type} [∀ c, Fintype (PrivVal c)] [∀ c, DecidableEq (PrivVal c)]
    {P_priv : Replay.FiniteProductSpace PrivCoord PrivVal}
    {privSite : PrivCoord → Torus3D H.L}

/-- Buffered on every open-cell energy off the cuts. -/
def BufIn (P : ScaleParams) (H : HorizonConfig P)
    (Buf : ℕ → (Torus3D H.L → Bool) → GlobalStageState H.L → Prop) (s : ℕ)
    (η : Torus3D H.L → Bool) (st : ℝ → GlobalStageState H.L) (cuts : Finset ℝ) : Prop :=
  ∀ E ∈ Set.Ioo P.u P.v, E ∉ (cuts : Set ℝ) → Buf s η (st E)

/-- The probability / DAG fields of `SweepResetExecContract` (copied verbatim; no run fields). -/
structure SweepProbData (P : ScaleParams) (H : HorizonConfig P)
    (PrivCoord : Type) [Fintype PrivCoord] [DecidableEq PrivCoord]
    (PrivVal : PrivCoord → Type) [∀ c, Fintype (PrivVal c)] [∀ c, DecidableEq (PrivVal c)]
    (P_priv : Replay.FiniteProductSpace PrivCoord PrivVal)
    (privSite : PrivCoord → Torus3D H.L) where
  -- Uniform polynomial cut-count, stretched-exp failure, and spatial-radius parameters
  C_ord_cut : ℝ
  hCord_nn : 0 ≤ C_ord_cut
  c_tile_fail : ℝ
  γ_tile_fail : ℝ
  hc_tile_pos : 0 < c_tile_fail
  hγ_tile_pos : 0 < γ_tile_fail
  C_chi : ℝ
  hCchi_ge1 : 1 ≤ C_chi
  C_u : ℝ
  hCu_ge1 : 1 ≤ C_u
  dagCuts : FullOmega H.L H.m PrivCoord PrivVal → ReplayNode H.L P.Nc H.m → Finset ℝ
  dagBound : ReplayNode H.L P.Nc H.m → ℕ
  hdagBound_pos : ∀ v, 1 ≤ dagBound v
  hdagBound_ord : ∀ v : ReplayNode H.L P.Nc H.m, v.isClearingLayer = false →
    Real.log (dagBound v : ℝ) ≤ C_ord_cut * (1 + H.zClock v.stageIdx)
  /-- Ordinary-sweep numerical failure event `ordNumFail s y` at stage `s + 1`, site `y`. -/
  ordNumFail : Fin H.m → Torus3D H.L → Finset (FullOmega H.L H.m PrivCoord PrivVal)
  /-- Spatial coordinate support of `ordNumFail s y` lies inside `B₁(y, t_{s+1}^{-11})`. -/
  ordNumFail_supp : ∀ (s : Fin H.m) (y : Torus3D H.L),
    ResetGeom.dependsOnlyOn
      (fullSpatialSupport (m := H.m) privSite
        (Finset.univ.filter fun u : Torus3D H.L =>
          (ResetGeom.torusL1Dist H.L y u : ℝ) ≤ (H.clock (s.val + 1)) ^ (-11 : ℝ)))
      (ordNumFail s y)
  /-- Conditional one-history cylinder covering of `ordNumFail s y` at the `prelimReset s y` DAG node,
  ready for `stageReplayDAG_simultaneous_numFail_bound` (supplied by M1's `single_tile_numerical_fail_prob`). -/
  ordNumFail_cyl : ∀ (s : Fin H.m) (y : Torus3D H.L),
    ∃ (α : Type) (_ : Fintype α) (A : Finset α)
      (C Fail : α → Finset (FullOmega H.L H.m PrivCoord PrivVal)),
      (∀ ω, (A.filter fun a => ω ∈ C a).card =
        Replay.cellCount (((stageReplayDAG H.L P.Nc H.m (replayStepRadius P H)).preds
          (.prelimReset s y)).biUnion (dagCuts ω))) ∧
      (∀ a ∈ A, (fullProductSpace H.L P.q P.hq0 P.hq_lt1 H.m PrivCoord PrivVal P_priv).eventProb (Fail a) ≤
        Real.exp (-c_tile_fail * (H.clock (s.val + 1)) ^ (-γ_tile_fail)) *
          (fullProductSpace H.L P.q P.hq0 P.hq_lt1 H.m PrivCoord PrivVal P_priv).eventProb (C a)) ∧
      ordNumFail s y ⊆ A.biUnion Fail

/-- **Honest buffered sweep + first reset** (Part A): defined only on stage-`s` families that are
legal AND buffered off the cuts; returns a legal output that is buffered at stage `s + 1`. -/
structure BufferedSweep (P : ScaleParams) (H : HorizonConfig P)
    (PrivCoord : Type) [Fintype PrivCoord] [DecidableEq PrivCoord]
    (PrivVal : PrivCoord → Type) [∀ c, Fintype (PrivVal c)] [∀ c, DecidableEq (PrivVal c)]
    (Buf : ℕ → (Torus3D H.L → Bool) → GlobalStageState H.L → Prop) where
  run : ∀ (ω : FullOmega H.L H.m PrivCoord PrivVal) (s : Fin H.m)
    (st_in : ℝ → GlobalStageState H.L) (prevCuts : Finset ℝ),
    (∀ E ∈ Set.Ioo P.u P.v, E ∉ (prevCuts : Set ℝ) →
      (st_in E).stage = s.val ∧ LegalStageBoundary P H (fullOmegaTrueSign ω) (st_in E)) →
    BufIn P H Buf s.val (fullOmegaTrueSign ω) st_in prevCuts →
    StageTransitionOutput P H (fullOmegaTrueSign ω) s.val
  buf_next : ∀ ω s st_in prevCuts hleg hb,
    BufIn P H Buf (s.val + 1) (fullOmegaTrueSign ω) (run ω s st_in prevCuts hleg hb).nextState
      (run ω s st_in prevCuts hleg hb).stageCuts
  cuts_mono : ∀ ω s st_in prevCuts hleg hb,
    prevCuts ⊆ (run ω s st_in prevCuts hleg hb).stageCuts
  evalE_eq : ∀ ω s st_in (prevCuts : Finset ℝ) hleg hb,
    (∀ E ∈ Set.Ioo P.u P.v, E ∉ (prevCuts : Set ℝ) → (st_in E).E = E) →
    ∀ E ∈ Set.Ioo P.u P.v, E ∉ ((run ω s st_in prevCuts hleg hb).stageCuts : Set ℝ) →
      ((run ω s st_in prevCuts hleg hb).nextState E).E = E

/-- **Honest buffered commit + second reset** (Part C): defined only on buffered sweep outputs. -/
structure BufferedCommit (P : ScaleParams) (H : HorizonConfig P)
    (PrivCoord : Type) [Fintype PrivCoord] [DecidableEq PrivCoord]
    (PrivVal : PrivCoord → Type) [∀ c, Fintype (PrivVal c)] [∀ c, DecidableEq (PrivVal c)]
    (Buf : ℕ → (Torus3D H.L → Bool) → GlobalStageState H.L → Prop) where
  run : ∀ (ω : FullOmega H.L H.m PrivCoord PrivVal) (s : Fin H.m), s.val + 1 ≤ H.J_clear →
    ∀ pre : StageTransitionOutput P H (fullOmegaTrueSign ω) s.val,
    BufIn P H Buf (s.val + 1) (fullOmegaTrueSign ω) pre.nextState pre.stageCuts →
    StageTransitionOutput P H (fullOmegaTrueSign ω) s.val
  buf_next : ∀ ω s hclear pre hb,
    BufIn P H Buf (s.val + 1) (fullOmegaTrueSign ω) (run ω s hclear pre hb).nextState
      (run ω s hclear pre hb).stageCuts
  cuts_mono : ∀ ω s hclear pre hb, pre.stageCuts ⊆ (run ω s hclear pre hb).stageCuts
  evalE_eq : ∀ ω s hclear (pre : StageTransitionOutput P H (fullOmegaTrueSign ω) s.val) hb,
    (∀ E ∈ Set.Ioo P.u P.v, E ∉ (pre.stageCuts : Set ℝ) → (pre.nextState E).E = E) →
    ∀ E ∈ Set.Ioo P.u P.v, E ∉ ((run ω s hclear pre hb).stageCuts : Set ℝ) →
      ((run ω s hclear pre hb).nextState E).E = E

/-- Part C's commit data, required only on buffered `pre`, gives a `BufferedCommit`
(`runCommitReset = clearing_stage_transition`, as in `GapC.commitCoreOfData`). -/
def BufferedCommit.ofData
    (Buf : ℕ → (Torus3D H.L → Bool) → GlobalStageState H.L → Prop)
    (D : ∀ (ω : FullOmega H.L H.m PrivCoord PrivVal) (s : Fin H.m), s.val + 1 ≤ H.J_clear →
      ∀ pre : StageTransitionOutput P H (fullOmegaTrueSign ω) s.val,
      BufIn P H Buf (s.val + 1) (fullOmegaTrueSign ω) pre.nextState pre.stageCuts →
        GapC.CommitStepData P H (fullOmegaTrueSign ω) s.val pre)
    (hD : ∀ ω s hclear pre hb,
      BufIn P H Buf (s.val + 1) (fullOmegaTrueSign ω)
        (GapC.commitOfData pre (D ω s hclear pre hb)).nextState
        (GapC.commitOfData pre (D ω s hclear pre hb)).stageCuts) :
    BufferedCommit P H PrivCoord PrivVal Buf where
  run ω s hclear pre hb := GapC.commitOfData pre (D ω s hclear pre hb)
  buf_next := hD
  cuts_mono ω s hclear pre hb := (D ω s hclear pre hb).cuts_sup
  evalE_eq ω s hclear pre hb hE E hEm hnc := by
    rw [GapC.commitOfData_E]
    exact hE E hEm (fun h => hnc ((D ω s hclear pre hb).cuts_sup h))

/-! ## The honest buffered run -/

section Run

variable {Buf : ℕ → (Torus3D H.L → Bool) → GlobalStageState H.L → Prop}
    (SW : BufferedSweep P H PrivCoord PrivVal Buf) (CM : BufferedCommit P H PrivCoord PrivVal Buf)

/-- Accumulator of the honest run: legal accumulator + buffered invariant. -/
structure BufAcc (Buf : ℕ → (Torus3D H.L → Bool) → GlobalStageState H.L → Prop)
    (η : Torus3D H.L → Bool) (s : ℕ) extends StageExecAcc P H η s where
  buf : BufIn P H Buf s η state cuts

/-- One honest stage: buffered sweep, then (clearing stages) buffered commit. -/
def bufStep (ω : FullOmega H.L H.m PrivCoord PrivVal) (s : Fin H.m)
    (acc : BufAcc Buf (fullOmegaTrueSign ω) s.val) :
    StageTransitionOutput P H (fullOmegaTrueSign ω) s.val :=
  if h : s.val + 1 ≤ H.J_clear then
    CM.run ω s h (SW.run ω s acc.state acc.cuts acc.legal acc.buf)
      (SW.buf_next ω s acc.state acc.cuts acc.legal acc.buf)
  else SW.run ω s acc.state acc.cuts acc.legal acc.buf

lemma bufStep_buf (ω : FullOmega H.L H.m PrivCoord PrivVal) (s : Fin H.m)
    (acc : BufAcc Buf (fullOmegaTrueSign ω) s.val) :
    BufIn P H Buf (s.val + 1) (fullOmegaTrueSign ω) (bufStep SW CM ω s acc).nextState
      (bufStep SW CM ω s acc).stageCuts := by
  unfold bufStep
  split_ifs with h
  · exact CM.buf_next _ _ _ _ _
  · exact SW.buf_next _ _ _ _ _ _

lemma bufStep_evalE (ω : FullOmega H.L H.m PrivCoord PrivVal) (s : Fin H.m)
    (acc : BufAcc Buf (fullOmegaTrueSign ω) s.val) :
    ∀ E ∈ Set.Ioo P.u P.v, E ∉ ((bufStep SW CM ω s acc).stageCuts : Set ℝ) →
      ((bufStep SW CM ω s acc).nextState E).E = E := by
  intro E hE hnc
  unfold bufStep at hnc ⊢
  split_ifs at hnc ⊢ with h
  · exact CM.evalE_eq _ _ _ _ _ (SW.evalE_eq _ _ _ _ _ _ acc.evalE) E hE hnc
  · exact SW.evalE_eq _ _ _ _ _ _ acc.evalE E hE hnc

/-- Accumulator form of one honest stage. -/
def bufStepAcc (ω : FullOmega H.L H.m PrivCoord PrivVal) (s : Fin H.m)
    (acc : BufAcc Buf (fullOmegaTrueSign ω) s.val) :
    BufAcc Buf (fullOmegaTrueSign ω) (s.val + 1) where
  state := (bufStep SW CM ω s acc).nextState
  cuts := (bufStep SW CM ω s acc).stageCuts
  legal := (bufStep SW CM ω s acc).legal_next
  evalE := bufStep_evalE SW CM ω s acc
  buf := bufStep_buf SW CM ω s acc

variable (S0 : Stage0StartData P H)
    (hbuf0 : ∀ η : Torus3D H.L → Bool, BufIn P H Buf 0 η (initStageState P H S0) S0.initCuts)

/-- **The honest buffered run** from `S0`. -/
def bufRun (ω : FullOmega H.L H.m PrivCoord PrivVal) :
    ∀ k : ℕ, k ≤ H.m → BufAcc Buf (fullOmegaTrueSign ω) k
  | 0, _ => { toStageExecAcc := stage0ExecAcc P H S0 (fullOmegaTrueSign ω),
              buf := hbuf0 (fullOmegaTrueSign ω) }
  | k + 1, hk => bufStepAcc SW CM ω ⟨k, Nat.lt_of_succ_le hk⟩ (bufRun ω k (Nat.le_of_succ_le hk))

/-- The FALLBACK output at stage `s` (used only on non-buffered inputs, never on the run): the
honest run's own stage-`(s+1)` output along `ω`, with the extra cuts `extra` added. -/
def fallbackOut (ω : FullOmega H.L H.m PrivCoord PrivVal) (s : Fin H.m) (extra : Finset ℝ) :
    StageTransitionOutput P H (fullOmegaTrueSign ω) s.val where
  nextState := (bufStep SW CM ω s (bufRun SW CM S0 hbuf0 ω s.val s.isLt.le)).nextState
  stageCuts := (bufStep SW CM ω s (bufRun SW CM S0 hbuf0 ω s.val s.isLt.le)).stageCuts ∪ extra
  cellBound := (bufStep SW CM ω s (bufRun SW CM S0 hbuf0 ω s.val s.isLt.le)).cellBound
  legal_next := fun E hE hnc =>
    (bufStep SW CM ω s (bufRun SW CM S0 hbuf0 ω s.val s.isLt.le)).legal_next E hE
      (fun h => hnc (Finset.mem_union_left _ h))
  active_const_on_cells := fun E₁ h1 E₂ h2 hs =>
    (bufStep SW CM ω s (bufRun SW CM S0 hbuf0 ω s.val s.isLt.le)).active_const_on_cells E₁ h1 E₂ h2
      (GapC.sameCell_mono Finset.subset_union_left hs)

lemma fallbackOut_evalE (ω : FullOmega H.L H.m PrivCoord PrivVal) (s : Fin H.m) (extra : Finset ℝ) :
    ∀ E ∈ Set.Ioo P.u P.v, E ∉ ((fallbackOut SW CM S0 hbuf0 ω s extra).stageCuts : Set ℝ) →
      ((fallbackOut SW CM S0 hbuf0 ω s extra).nextState E).E = E := fun E hE hnc =>
  bufStep_evalE SW CM ω s _ E hE (fun h => hnc (Finset.mem_union_left _ h))

end Run

/-! ## Contracts from the honest operators (fallback off the buffered domain) -/

section Contracts

variable {Buf : ℕ → (Torus3D H.L → Bool) → GlobalStageState H.L → Prop}
    (SP : SweepProbData P H PrivCoord PrivVal P_priv privSite)
    (SW : BufferedSweep P H PrivCoord PrivVal Buf) (CM : BufferedCommit P H PrivCoord PrivVal Buf)
    (S0 : Stage0StartData P H)
    (hbuf0 : ∀ η : Torus3D H.L → Bool, BufIn P H Buf 0 η (initStageState P H S0) S0.initCuts)

open Classical in
/-- **Sweep contract from the honest buffered sweep.** On buffered inputs `runSweepReset` IS the
honest sweep `SW.run`; on non-buffered inputs it returns the FALLBACK `fallbackOut` (the honest
run's own next output).  The contract's ∀-legal-input generality is never used on the run
(`repairedRun_eq_bufRun`).  All probability / DAG fields are the honest sweep's (`SP`). -/
def swOf : SweepResetExecContract P H PrivCoord PrivVal P_priv privSite where
  C_ord_cut := SP.C_ord_cut
  hCord_nn := SP.hCord_nn
  c_tile_fail := SP.c_tile_fail
  γ_tile_fail := SP.γ_tile_fail
  hc_tile_pos := SP.hc_tile_pos
  hγ_tile_pos := SP.hγ_tile_pos
  C_chi := SP.C_chi
  hCchi_ge1 := SP.hCchi_ge1
  C_u := SP.C_u
  hCu_ge1 := SP.hCu_ge1
  runSweepReset ω s st_in prevCuts hleg :=
    if hb : BufIn P H Buf s.val (fullOmegaTrueSign ω) st_in prevCuts then
      SW.run ω s st_in prevCuts hleg hb
    else fallbackOut SW CM S0 hbuf0 ω s prevCuts
  cuts_mono ω s st_in prevCuts hleg := by
    split_ifs with hb
    · exact SW.cuts_mono _ _ _ _ _ _
    · exact Finset.subset_union_right
  evalE_eq ω s st_in prevCuts hleg hE := by
    split_ifs with hb
    · exact SW.evalE_eq _ _ _ _ _ _ hE
    · exact fallbackOut_evalE SW CM S0 hbuf0 ω s prevCuts
  dagCuts := SP.dagCuts
  dagBound := SP.dagBound
  hdagBound_pos := SP.hdagBound_pos
  hdagBound_ord := SP.hdagBound_ord
  ordNumFail := SP.ordNumFail
  ordNumFail_supp := SP.ordNumFail_supp
  ordNumFail_cyl := SP.ordNumFail_cyl

open Classical in
/-- **Commit core contract from the honest buffered commit.** On buffered `pre` it IS `CM.run`; on
non-buffered `pre` (never met by the run) it returns the FALLBACK `fallbackOut`. -/
def cmOf : GapC.CommitCoreContract P H PrivCoord PrivVal where
  runCommitReset ω s hclear pre :=
    if hb : BufIn P H Buf (s.val + 1) (fullOmegaTrueSign ω) pre.nextState pre.stageCuts then
      CM.run ω s hclear pre hb
    else fallbackOut SW CM S0 hbuf0 ω s pre.stageCuts
  commitCuts_mono ω s hclear pre := by
    split_ifs with hb
    · exact CM.cuts_mono _ _ _ _ _
    · exact Finset.subset_union_right
  commitEvalE_eq ω s hclear pre hE := by
    split_ifs with hb
    · exact CM.evalE_eq _ _ _ _ _ hE
    · exact fallbackOut_evalE SW CM S0 hbuf0 ω s pre.stageCuts

/-- The probability / DAG fields of `swOf` are exactly the honest sweep's (independent of the
fallback). -/
theorem swOf_prob_fields :
    (swOf SP SW CM S0 hbuf0).dagCuts = SP.dagCuts ∧ (swOf SP SW CM S0 hbuf0).dagBound = SP.dagBound ∧
    (swOf SP SW CM S0 hbuf0).ordNumFail = SP.ordNumFail ∧
    (swOf SP SW CM S0 hbuf0).C_chi = SP.C_chi ∧ (swOf SP SW CM S0 hbuf0).C_u = SP.C_u ∧
    (swOf SP SW CM S0 hbuf0).c_tile_fail = SP.c_tile_fail ∧
    (swOf SP SW CM S0 hbuf0).γ_tile_fail = SP.γ_tile_fail ∧
    (swOf SP SW CM S0 hbuf0).C_ord_cut = SP.C_ord_cut :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Repaired inputs from the honest operators and a heat contract over `swOf`. -/
def inputsOf
    (ht : HeatProcessExecContract P H PrivCoord PrivVal P_priv privSite (swOf SP SW CM S0 hbuf0)) :
    GapC.RepairedStageReplayInputs P H where
  PrivCoord := PrivCoord
  instFin := inferInstance
  instDec := inferInstance
  PrivVal := PrivVal
  instFinVal := inferInstance
  instDecVal := inferInstance
  P_priv := P_priv
  privSite := privSite
  sw := swOf SP SW CM S0 hbuf0
  ht := ht
  cm := cmOf SW CM S0 hbuf0

omit [Fintype PrivCoord] [DecidableEq PrivCoord] [∀ c, Fintype (PrivVal c)]
  [∀ c, DecidableEq (PrivVal c)] in
lemma stageExecAcc_ext {η : Torus3D H.L → Bool} {s : ℕ} {a₁ a₂ : StageExecAcc P H η s}
    (h1 : a₁.state = a₂.state) (h2 : a₁.cuts = a₂.cuts) : a₁ = a₂ := by
  cases a₁; cases a₂; cases h1; cases h2; rfl

/-- On buffered inputs, `swOf` runs the honest sweep. -/
theorem swOf_run_of_buf (ω : FullOmega H.L H.m PrivCoord PrivVal) (s : Fin H.m)
    (st_in : ℝ → GlobalStageState H.L) (prevCuts : Finset ℝ)
    (hleg : ∀ E ∈ Set.Ioo P.u P.v, E ∉ (prevCuts : Set ℝ) →
      (st_in E).stage = s.val ∧ LegalStageBoundary P H (fullOmegaTrueSign ω) (st_in E))
    (hb : BufIn P H Buf s.val (fullOmegaTrueSign ω) st_in prevCuts) :
    (swOf SP SW CM S0 hbuf0).runSweepReset ω s st_in prevCuts hleg = SW.run ω s st_in prevCuts hleg hb :=
  dite_eq_left hb

/-- On buffered `pre`, `cmOf` runs the honest commit. -/
theorem cmOf_run_of_buf (ω : FullOmega H.L H.m PrivCoord PrivVal) (s : Fin H.m)
    (hclear : s.val + 1 ≤ H.J_clear) (pre : StageTransitionOutput P H (fullOmegaTrueSign ω) s.val)
    (hb : BufIn P H Buf (s.val + 1) (fullOmegaTrueSign ω) pre.nextState pre.stageCuts) :
    (cmOf SW CM S0 hbuf0).runCommitReset ω s hclear pre = CM.run ω s hclear pre hb :=
  dite_eq_left hb

/-- **Key lemma: Part C's run with these contracts is the honest buffered run**, at every stage. The
fallback branches are never taken, because the run's inputs are always buffered. -/
theorem repairedRun_eq_bufRun
    (ht : HeatProcessExecContract P H PrivCoord PrivVal P_priv privSite (swOf SP SW CM S0 hbuf0))
    (ω : FullOmega H.L H.m PrivCoord PrivVal) :
    ∀ (k : ℕ) (hk : k ≤ H.m),
      GapC.repairedRun P H S0 (inputsOf SP SW CM S0 hbuf0 ht) ω k hk =
        (bufRun SW CM S0 hbuf0 ω k hk).toStageExecAcc := by
  intro k
  induction k with
  | zero => intro hk; rfl
  | succ k ih =>
    intro hk
    have ih' := ih (Nat.le_of_succ_le hk)
    let s : Fin H.m := ⟨k, Nat.lt_of_succ_le hk⟩
    let acc := bufRun SW CM S0 hbuf0 ω k (Nat.le_of_succ_le hk)
    have hstep : GapC.repairedStep P H (inputsOf SP SW CM S0 hbuf0 ht) ω s acc.toStageExecAcc =
        bufStep SW CM ω s acc := by
      by_cases hc : k + 1 ≤ H.J_clear
      · have e1 : GapC.repairedStep P H (inputsOf SP SW CM S0 hbuf0 ht) ω s acc.toStageExecAcc =
            (cmOf SW CM S0 hbuf0).runCommitReset ω s hc
              ((swOf SP SW CM S0 hbuf0).runSweepReset ω s acc.state acc.cuts acc.legal) :=
          dite_eq_left hc
        have e2 : (cmOf SW CM S0 hbuf0).runCommitReset ω s hc
              ((swOf SP SW CM S0 hbuf0).runSweepReset ω s acc.state acc.cuts acc.legal) =
            (cmOf SW CM S0 hbuf0).runCommitReset ω s hc (SW.run ω s acc.state acc.cuts acc.legal acc.buf) :=
          congrArg (fun pre => (cmOf SW CM S0 hbuf0).runCommitReset ω s hc pre)
            (swOf_run_of_buf SP SW CM S0 hbuf0 ω s acc.state acc.cuts acc.legal acc.buf)
        have e3 := cmOf_run_of_buf SW CM S0 hbuf0 ω s hc (SW.run ω s acc.state acc.cuts acc.legal acc.buf)
          (SW.buf_next ω s acc.state acc.cuts acc.legal acc.buf)
        have e4 : bufStep SW CM ω s acc = CM.run ω s hc (SW.run ω s acc.state acc.cuts acc.legal acc.buf)
            (SW.buf_next ω s acc.state acc.cuts acc.legal acc.buf) := dite_eq_left hc
        exact e1.trans (e2.trans (e3.trans e4.symm))
      · have e1 : GapC.repairedStep P H (inputsOf SP SW CM S0 hbuf0 ht) ω s acc.toStageExecAcc =
            (swOf SP SW CM S0 hbuf0).runSweepReset ω s acc.state acc.cuts acc.legal :=
          dite_eq_right hc
        have e4 : bufStep SW CM ω s acc = SW.run ω s acc.state acc.cuts acc.legal acc.buf :=
          dite_eq_right hc
        exact e1.trans ((swOf_run_of_buf SP SW CM S0 hbuf0 ω s acc.state acc.cuts acc.legal acc.buf).trans
          e4.symm)
    have hstep' : GapC.repairedStep P H (inputsOf SP SW CM S0 hbuf0 ht) ω s
        (GapC.repairedRun P H S0 (inputsOf SP SW CM S0 hbuf0 ht) ω k (Nat.le_of_succ_le hk)) =
        bufStep SW CM ω s acc :=
      (congrArg (GapC.repairedStep P H (inputsOf SP SW CM S0 hbuf0 ht) ω s) ih').trans hstep
    apply stageExecAcc_ext
    · exact congrArg StageTransitionOutput.nextState hstep'
    · exact congrArg StageTransitionOutput.stageCuts hstep'

/-- The final family of Part C's run is the honest buffered run's final family. -/
theorem repairedFinalState_eq_bufRun
    (ht : HeatProcessExecContract P H PrivCoord PrivVal P_priv privSite (swOf SP SW CM S0 hbuf0))
    (ω : FullOmega H.L H.m PrivCoord PrivVal) :
    GapC.repairedFinalState P H S0 (inputsOf SP SW CM S0 hbuf0 ht) ω =
        (bufRun SW CM S0 hbuf0 ω H.m le_rfl).state ∧
      GapC.repairedFinalCuts P H S0 (inputsOf SP SW CM S0 hbuf0 ht) ω =
        (bufRun SW CM S0 hbuf0 ω H.m le_rfl).cuts := by
  have h := repairedRun_eq_bufRun SP SW CM S0 hbuf0 ht ω H.m le_rfl
  exact ⟨congrArg StageExecAcc.state h, congrArg StageExecAcc.cuts h⟩

/-- Every stage of Part C's run is buffered off its cuts (the invariant the honest operators need). -/
theorem repairedRun_buffered
    (ht : HeatProcessExecContract P H PrivCoord PrivVal P_priv privSite (swOf SP SW CM S0 hbuf0))
    (ω : FullOmega H.L H.m PrivCoord PrivVal) (k : ℕ) (hk : k ≤ H.m) :
    BufIn P H Buf k (fullOmegaTrueSign ω)
      (GapC.repairedRun P H S0 (inputsOf SP SW CM S0 hbuf0 ht) ω k hk).state
      (GapC.repairedRun P H S0 (inputsOf SP SW CM S0 hbuf0 ht) ω k hk).cuts := by
  rw [repairedRun_eq_bufRun SP SW CM S0 hbuf0 ht ω k hk]
  exact (bufRun SW CM S0 hbuf0 ω k hk).buf

end Contracts

end

end Anderson3D.Multiscale.MasterRepair2
