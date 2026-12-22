import Anderson3D.MasterRepair2Buffered
import Anderson3D.GapCBFS

/-!
# Master repair 3: two-level buffered run (`Buf s → sweep → BufMid (s+1) → commit → Buf (s+1)`)

Variant of `MasterRepair2` in which the sweep output need only satisfy an intermediate predicate
`BufMid (s+1)` and the commit (second reset) restores the stage-boundary predicate `Buf (s+1)`.
This leaves the second reset room (the single-level version required both outputs to satisfy
`Buf (s+1)`).  On non-clearing stages (`J_clear < s + 1`) there is no commit, so the sweep itself
delivers `Buf (s+1)` there (`BufferedSweep3.buf_noclear`).  Both predicates are ABSTRACT here.

Same construction as `MasterRepair2`:
* `BufferedSweep3` / `BufferedCommit3`: honest operators on their buffered domains;
* `bufRun3`: the honest two-level run;
* `swOf3` / `cmOf3`: contracts applying the honest operator on buffered inputs and, ON NON-BUFFERED
  INPUTS ONLY, a FALLBACK (the honest run's own next output with the input cuts added).  The
  fallback only inhabits the contracts' ∀-legal-input generality and is never used on the run; the
  probability fields of `swOf3` are the honest sweep's (`swOf3_prob_fields`);
* **key check** `repairedRun_eq_bufRun3`: Part C's run with these contracts IS the honest two-level
  run at every stage.
-/

namespace Anderson3D.Multiscale.MasterRepair3

open scoped BigOperators
open Anderson3D Anderson3D.StageState Anderson3D.Multiscale AndersonTools
open Anderson3D.Multiscale.MasterRepair2 (BufIn SweepProbData stageExecAcc_ext)

noncomputable section

variable {P : ScaleParams} {H : HorizonConfig P}
    {PrivCoord : Type} [Fintype PrivCoord] [DecidableEq PrivCoord]
    {PrivVal : PrivCoord → Type} [∀ c, Fintype (PrivVal c)] [∀ c, DecidableEq (PrivVal c)]
    {P_priv : Replay.FiniteProductSpace PrivCoord PrivVal}
    {privSite : PrivCoord → Torus3D H.L}

/-- **Honest sweep + first reset, two-level**: defined on legal families with `Buf s` off the
cuts; the output satisfies `BufMid (s+1)`, and `Buf (s+1)` on non-clearing stages. -/
structure BufferedSweep3 (P : ScaleParams) (H : HorizonConfig P)
    (PrivCoord : Type) [Fintype PrivCoord] [DecidableEq PrivCoord]
    (PrivVal : PrivCoord → Type) [∀ c, Fintype (PrivVal c)] [∀ c, DecidableEq (PrivVal c)]
    (Buf BufMid : ℕ → (Torus3D H.L → Bool) → GlobalStageState H.L → Prop) where
  run : ∀ (ω : FullOmega H.L H.m PrivCoord PrivVal) (s : Fin H.m)
    (st_in : ℝ → GlobalStageState H.L) (prevCuts : Finset ℝ),
    (∀ E ∈ Set.Ioo P.u P.v, E ∉ (prevCuts : Set ℝ) →
      (st_in E).stage = s.val ∧ LegalStageBoundary P H (fullOmegaTrueSign ω) (st_in E)) →
    BufIn P H Buf s.val (fullOmegaTrueSign ω) st_in prevCuts →
    StageTransitionOutput P H (fullOmegaTrueSign ω) s.val
  buf_mid : ∀ ω s st_in prevCuts hleg hb,
    BufIn P H BufMid (s.val + 1) (fullOmegaTrueSign ω) (run ω s st_in prevCuts hleg hb).nextState
      (run ω s st_in prevCuts hleg hb).stageCuts
  buf_noclear : ∀ ω s st_in prevCuts hleg hb, ¬ (s.val + 1 ≤ H.J_clear) →
    BufIn P H Buf (s.val + 1) (fullOmegaTrueSign ω) (run ω s st_in prevCuts hleg hb).nextState
      (run ω s st_in prevCuts hleg hb).stageCuts
  cuts_mono : ∀ ω s st_in prevCuts hleg hb,
    prevCuts ⊆ (run ω s st_in prevCuts hleg hb).stageCuts
  evalE_eq : ∀ ω s st_in (prevCuts : Finset ℝ) hleg hb,
    (∀ E ∈ Set.Ioo P.u P.v, E ∉ (prevCuts : Set ℝ) → (st_in E).E = E) →
    ∀ E ∈ Set.Ioo P.u P.v, E ∉ ((run ω s st_in prevCuts hleg hb).stageCuts : Set ℝ) →
      ((run ω s st_in prevCuts hleg hb).nextState E).E = E

/-- **Honest commit + second reset, two-level**: defined on sweep outputs with `BufMid (s+1)`,
returning `Buf (s+1)`. -/
structure BufferedCommit3 (P : ScaleParams) (H : HorizonConfig P)
    (PrivCoord : Type) [Fintype PrivCoord] [DecidableEq PrivCoord]
    (PrivVal : PrivCoord → Type) [∀ c, Fintype (PrivVal c)] [∀ c, DecidableEq (PrivVal c)]
    (Buf BufMid : ℕ → (Torus3D H.L → Bool) → GlobalStageState H.L → Prop) where
  run : ∀ (ω : FullOmega H.L H.m PrivCoord PrivVal) (s : Fin H.m), s.val + 1 ≤ H.J_clear →
    ∀ pre : StageTransitionOutput P H (fullOmegaTrueSign ω) s.val,
    BufIn P H BufMid (s.val + 1) (fullOmegaTrueSign ω) pre.nextState pre.stageCuts →
    StageTransitionOutput P H (fullOmegaTrueSign ω) s.val
  buf_next : ∀ ω s hclear pre hb,
    BufIn P H Buf (s.val + 1) (fullOmegaTrueSign ω) (run ω s hclear pre hb).nextState
      (run ω s hclear pre hb).stageCuts
  cuts_mono : ∀ ω s hclear pre hb, pre.stageCuts ⊆ (run ω s hclear pre hb).stageCuts
  evalE_eq : ∀ ω s hclear (pre : StageTransitionOutput P H (fullOmegaTrueSign ω) s.val) hb,
    (∀ E ∈ Set.Ioo P.u P.v, E ∉ (pre.stageCuts : Set ℝ) → (pre.nextState E).E = E) →
    ∀ E ∈ Set.Ioo P.u P.v, E ∉ ((run ω s hclear pre hb).stageCuts : Set ℝ) →
      ((run ω s hclear pre hb).nextState E).E = E

/-- Part C's commit data on `BufMid`-buffered `pre` gives a `BufferedCommit3`. -/
def BufferedCommit3.ofData
    (Buf BufMid : ℕ → (Torus3D H.L → Bool) → GlobalStageState H.L → Prop)
    (D : ∀ (ω : FullOmega H.L H.m PrivCoord PrivVal) (s : Fin H.m), s.val + 1 ≤ H.J_clear →
      ∀ pre : StageTransitionOutput P H (fullOmegaTrueSign ω) s.val,
      BufIn P H BufMid (s.val + 1) (fullOmegaTrueSign ω) pre.nextState pre.stageCuts →
        GapC.CommitStepData P H (fullOmegaTrueSign ω) s.val pre)
    (hD : ∀ ω s hclear pre hb,
      BufIn P H Buf (s.val + 1) (fullOmegaTrueSign ω)
        (GapC.commitOfData pre (D ω s hclear pre hb)).nextState
        (GapC.commitOfData pre (D ω s hclear pre hb)).stageCuts) :
    BufferedCommit3 P H PrivCoord PrivVal Buf BufMid where
  run ω s hclear pre hb := GapC.commitOfData pre (D ω s hclear pre hb)
  buf_next := hD
  cuts_mono ω s hclear pre hb := (D ω s hclear pre hb).cuts_sup
  evalE_eq ω s hclear pre hb hE E hEm hnc := by
    rw [GapC.commitOfData_E]
    exact hE E hEm (fun h => hnc ((D ω s hclear pre hb).cuts_sup h))

/-! ## The honest two-level run -/

section Run

variable {Buf BufMid : ℕ → (Torus3D H.L → Bool) → GlobalStageState H.L → Prop}
    (SW : BufferedSweep3 P H PrivCoord PrivVal Buf BufMid)
    (CM : BufferedCommit3 P H PrivCoord PrivVal Buf BufMid)

/-- One honest stage: sweep (to `BufMid`), then on clearing stages the commit (back to `Buf`). -/
def bufStep3 (ω : FullOmega H.L H.m PrivCoord PrivVal) (s : Fin H.m)
    (acc : MasterRepair2.BufAcc Buf (fullOmegaTrueSign ω) s.val) :
    StageTransitionOutput P H (fullOmegaTrueSign ω) s.val :=
  if h : s.val + 1 ≤ H.J_clear then
    CM.run ω s h (SW.run ω s acc.state acc.cuts acc.legal acc.buf)
      (SW.buf_mid ω s acc.state acc.cuts acc.legal acc.buf)
  else SW.run ω s acc.state acc.cuts acc.legal acc.buf

lemma bufStep3_buf (ω : FullOmega H.L H.m PrivCoord PrivVal) (s : Fin H.m)
    (acc : MasterRepair2.BufAcc Buf (fullOmegaTrueSign ω) s.val) :
    BufIn P H Buf (s.val + 1) (fullOmegaTrueSign ω) (bufStep3 SW CM ω s acc).nextState
      (bufStep3 SW CM ω s acc).stageCuts := by
  unfold bufStep3
  split_ifs with h
  · exact CM.buf_next _ _ _ _ _
  · exact SW.buf_noclear _ _ _ _ _ _ h

lemma bufStep3_evalE (ω : FullOmega H.L H.m PrivCoord PrivVal) (s : Fin H.m)
    (acc : MasterRepair2.BufAcc Buf (fullOmegaTrueSign ω) s.val) :
    ∀ E ∈ Set.Ioo P.u P.v, E ∉ ((bufStep3 SW CM ω s acc).stageCuts : Set ℝ) →
      ((bufStep3 SW CM ω s acc).nextState E).E = E := by
  intro E hE hnc
  unfold bufStep3 at hnc ⊢
  split_ifs at hnc ⊢ with h
  · exact CM.evalE_eq _ _ _ _ _ (SW.evalE_eq _ _ _ _ _ _ acc.evalE) E hE hnc
  · exact SW.evalE_eq _ _ _ _ _ _ acc.evalE E hE hnc

/-- Accumulator form of one honest stage. -/
def bufStepAcc3 (ω : FullOmega H.L H.m PrivCoord PrivVal) (s : Fin H.m)
    (acc : MasterRepair2.BufAcc Buf (fullOmegaTrueSign ω) s.val) :
    MasterRepair2.BufAcc Buf (fullOmegaTrueSign ω) (s.val + 1) where
  state := (bufStep3 SW CM ω s acc).nextState
  cuts := (bufStep3 SW CM ω s acc).stageCuts
  legal := (bufStep3 SW CM ω s acc).legal_next
  evalE := bufStep3_evalE SW CM ω s acc
  buf := bufStep3_buf SW CM ω s acc

variable (S0 : Stage0StartData P H)
    (hbuf0 : ∀ η : Torus3D H.L → Bool, BufIn P H Buf 0 η (initStageState P H S0) S0.initCuts)

/-- **The honest two-level run** from `S0`. -/
def bufRun3 (ω : FullOmega H.L H.m PrivCoord PrivVal) :
    ∀ k : ℕ, k ≤ H.m → MasterRepair2.BufAcc Buf (fullOmegaTrueSign ω) k
  | 0, _ => { toStageExecAcc := stage0ExecAcc P H S0 (fullOmegaTrueSign ω),
              buf := hbuf0 (fullOmegaTrueSign ω) }
  | k + 1, hk => bufStepAcc3 SW CM ω ⟨k, Nat.lt_of_succ_le hk⟩ (bufRun3 ω k (Nat.le_of_succ_le hk))

/-- The FALLBACK output at stage `s` (used only on non-buffered inputs, never on the run). -/
def fallbackOut3 (ω : FullOmega H.L H.m PrivCoord PrivVal) (s : Fin H.m) (extra : Finset ℝ) :
    StageTransitionOutput P H (fullOmegaTrueSign ω) s.val where
  nextState := (bufStep3 SW CM ω s (bufRun3 SW CM S0 hbuf0 ω s.val s.isLt.le)).nextState
  stageCuts := (bufStep3 SW CM ω s (bufRun3 SW CM S0 hbuf0 ω s.val s.isLt.le)).stageCuts ∪ extra
  cellBound := (bufStep3 SW CM ω s (bufRun3 SW CM S0 hbuf0 ω s.val s.isLt.le)).cellBound
  legal_next := fun E hE hnc =>
    (bufStep3 SW CM ω s (bufRun3 SW CM S0 hbuf0 ω s.val s.isLt.le)).legal_next E hE
      (fun h => hnc (Finset.mem_union_left _ h))
  active_const_on_cells := fun E₁ h1 E₂ h2 hs =>
    (bufStep3 SW CM ω s (bufRun3 SW CM S0 hbuf0 ω s.val s.isLt.le)).active_const_on_cells E₁ h1 E₂ h2
      (GapC.sameCell_mono Finset.subset_union_left hs)

lemma fallbackOut3_evalE (ω : FullOmega H.L H.m PrivCoord PrivVal) (s : Fin H.m) (extra : Finset ℝ) :
    ∀ E ∈ Set.Ioo P.u P.v, E ∉ ((fallbackOut3 SW CM S0 hbuf0 ω s extra).stageCuts : Set ℝ) →
      ((fallbackOut3 SW CM S0 hbuf0 ω s extra).nextState E).E = E := fun E hE hnc =>
  bufStep3_evalE SW CM ω s _ E hE (fun h => hnc (Finset.mem_union_left _ h))

end Run

/-! ## Contracts from the honest two-level operators (fallback off the buffered domains) -/

section Contracts

variable {Buf BufMid : ℕ → (Torus3D H.L → Bool) → GlobalStageState H.L → Prop}
    (SP : SweepProbData P H PrivCoord PrivVal P_priv privSite)
    (SW : BufferedSweep3 P H PrivCoord PrivVal Buf BufMid)
    (CM : BufferedCommit3 P H PrivCoord PrivVal Buf BufMid)
    (S0 : Stage0StartData P H)
    (hbuf0 : ∀ η : Torus3D H.L → Bool, BufIn P H Buf 0 η (initStageState P H S0) S0.initCuts)

open Classical in
/-- **Sweep contract from the honest two-level sweep.** On `Buf s`-buffered inputs
`runSweepReset` IS `SW.run`; on other inputs it returns the FALLBACK `fallbackOut3` (never used on
the run, `repairedRun_eq_bufRun3`).  All probability / DAG fields are the honest sweep's (`SP`). -/
def swOf3 : SweepResetExecContract P H PrivCoord PrivVal P_priv privSite where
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
    else fallbackOut3 SW CM S0 hbuf0 ω s prevCuts
  cuts_mono ω s st_in prevCuts hleg := by
    split_ifs with hb
    · exact SW.cuts_mono _ _ _ _ _ _
    · exact Finset.subset_union_right
  evalE_eq ω s st_in prevCuts hleg hE := by
    split_ifs with hb
    · exact SW.evalE_eq _ _ _ _ _ _ hE
    · exact fallbackOut3_evalE SW CM S0 hbuf0 ω s prevCuts
  dagCuts := SP.dagCuts
  dagBound := SP.dagBound
  hdagBound_pos := SP.hdagBound_pos
  hdagBound_ord := SP.hdagBound_ord
  ordNumFail := SP.ordNumFail
  ordNumFail_supp := SP.ordNumFail_supp
  ordNumFail_cyl := SP.ordNumFail_cyl

open Classical in
/-- **Commit core contract from the honest two-level commit.** On `BufMid (s+1)`-buffered `pre`
it IS `CM.run`; otherwise (never on the run) the FALLBACK `fallbackOut3`. -/
def cmOf3 : GapC.CommitCoreContract P H PrivCoord PrivVal where
  runCommitReset ω s hclear pre :=
    if hb : BufIn P H BufMid (s.val + 1) (fullOmegaTrueSign ω) pre.nextState pre.stageCuts then
      CM.run ω s hclear pre hb
    else fallbackOut3 SW CM S0 hbuf0 ω s pre.stageCuts
  commitCuts_mono ω s hclear pre := by
    split_ifs with hb
    · exact CM.cuts_mono _ _ _ _ _
    · exact Finset.subset_union_right
  commitEvalE_eq ω s hclear pre hE := by
    split_ifs with hb
    · exact CM.evalE_eq _ _ _ _ _ hE
    · exact fallbackOut3_evalE SW CM S0 hbuf0 ω s pre.stageCuts

/-- The probability / DAG fields of `swOf3` are exactly the honest sweep's. -/
theorem swOf3_prob_fields :
    (swOf3 SP SW CM S0 hbuf0).dagCuts = SP.dagCuts ∧ (swOf3 SP SW CM S0 hbuf0).dagBound = SP.dagBound ∧
    (swOf3 SP SW CM S0 hbuf0).ordNumFail = SP.ordNumFail ∧
    (swOf3 SP SW CM S0 hbuf0).C_chi = SP.C_chi ∧ (swOf3 SP SW CM S0 hbuf0).C_u = SP.C_u ∧
    (swOf3 SP SW CM S0 hbuf0).c_tile_fail = SP.c_tile_fail ∧
    (swOf3 SP SW CM S0 hbuf0).γ_tile_fail = SP.γ_tile_fail ∧
    (swOf3 SP SW CM S0 hbuf0).C_ord_cut = SP.C_ord_cut :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Repaired inputs from the honest two-level operators and a heat contract over `swOf3`. -/
def inputsOf3
    (ht : HeatProcessExecContract P H PrivCoord PrivVal P_priv privSite (swOf3 SP SW CM S0 hbuf0)) :
    GapC.RepairedStageReplayInputs P H where
  PrivCoord := PrivCoord
  instFin := inferInstance
  instDec := inferInstance
  PrivVal := PrivVal
  instFinVal := inferInstance
  instDecVal := inferInstance
  P_priv := P_priv
  privSite := privSite
  sw := swOf3 SP SW CM S0 hbuf0
  ht := ht
  cm := cmOf3 SW CM S0 hbuf0

/-- On `Buf s`-buffered inputs, `swOf3` runs the honest sweep. -/
theorem swOf3_run_of_buf (ω : FullOmega H.L H.m PrivCoord PrivVal) (s : Fin H.m)
    (st_in : ℝ → GlobalStageState H.L) (prevCuts : Finset ℝ)
    (hleg : ∀ E ∈ Set.Ioo P.u P.v, E ∉ (prevCuts : Set ℝ) →
      (st_in E).stage = s.val ∧ LegalStageBoundary P H (fullOmegaTrueSign ω) (st_in E))
    (hb : BufIn P H Buf s.val (fullOmegaTrueSign ω) st_in prevCuts) :
    (swOf3 SP SW CM S0 hbuf0).runSweepReset ω s st_in prevCuts hleg = SW.run ω s st_in prevCuts hleg hb :=
  dite_eq_left hb

/-- On `BufMid (s+1)`-buffered `pre`, `cmOf3` runs the honest commit. -/
theorem cmOf3_run_of_buf (ω : FullOmega H.L H.m PrivCoord PrivVal) (s : Fin H.m)
    (hclear : s.val + 1 ≤ H.J_clear) (pre : StageTransitionOutput P H (fullOmegaTrueSign ω) s.val)
    (hb : BufIn P H BufMid (s.val + 1) (fullOmegaTrueSign ω) pre.nextState pre.stageCuts) :
    (cmOf3 SW CM S0 hbuf0).runCommitReset ω s hclear pre = CM.run ω s hclear pre hb :=
  dite_eq_left hb

/-- **Key check: Part C's run with these contracts is the honest two-level run**, at every stage.
The fallback branches are never taken. -/
theorem repairedRun_eq_bufRun3
    (ht : HeatProcessExecContract P H PrivCoord PrivVal P_priv privSite (swOf3 SP SW CM S0 hbuf0))
    (ω : FullOmega H.L H.m PrivCoord PrivVal) :
    ∀ (k : ℕ) (hk : k ≤ H.m),
      GapC.repairedRun P H S0 (inputsOf3 SP SW CM S0 hbuf0 ht) ω k hk =
        (bufRun3 SW CM S0 hbuf0 ω k hk).toStageExecAcc := by
  intro k
  induction k with
  | zero => intro hk; rfl
  | succ k ih =>
    intro hk
    have ih' := ih (Nat.le_of_succ_le hk)
    let s : Fin H.m := ⟨k, Nat.lt_of_succ_le hk⟩
    let acc := bufRun3 SW CM S0 hbuf0 ω k (Nat.le_of_succ_le hk)
    have hstep : GapC.repairedStep P H (inputsOf3 SP SW CM S0 hbuf0 ht) ω s acc.toStageExecAcc =
        bufStep3 SW CM ω s acc := by
      by_cases hc : k + 1 ≤ H.J_clear
      · have e1 : GapC.repairedStep P H (inputsOf3 SP SW CM S0 hbuf0 ht) ω s acc.toStageExecAcc =
            (cmOf3 SW CM S0 hbuf0).runCommitReset ω s hc
              ((swOf3 SP SW CM S0 hbuf0).runSweepReset ω s acc.state acc.cuts acc.legal) :=
          dite_eq_left hc
        have e2 : (cmOf3 SW CM S0 hbuf0).runCommitReset ω s hc
              ((swOf3 SP SW CM S0 hbuf0).runSweepReset ω s acc.state acc.cuts acc.legal) =
            (cmOf3 SW CM S0 hbuf0).runCommitReset ω s hc (SW.run ω s acc.state acc.cuts acc.legal acc.buf) :=
          congrArg (fun pre => (cmOf3 SW CM S0 hbuf0).runCommitReset ω s hc pre)
            (swOf3_run_of_buf SP SW CM S0 hbuf0 ω s acc.state acc.cuts acc.legal acc.buf)
        have e3 := cmOf3_run_of_buf SW CM S0 hbuf0 ω s hc (SW.run ω s acc.state acc.cuts acc.legal acc.buf)
          (SW.buf_mid ω s acc.state acc.cuts acc.legal acc.buf)
        have e4 : bufStep3 SW CM ω s acc = CM.run ω s hc (SW.run ω s acc.state acc.cuts acc.legal acc.buf)
            (SW.buf_mid ω s acc.state acc.cuts acc.legal acc.buf) := dite_eq_left hc
        exact e1.trans (e2.trans (e3.trans e4.symm))
      · have e1 : GapC.repairedStep P H (inputsOf3 SP SW CM S0 hbuf0 ht) ω s acc.toStageExecAcc =
            (swOf3 SP SW CM S0 hbuf0).runSweepReset ω s acc.state acc.cuts acc.legal :=
          dite_eq_right hc
        have e4 : bufStep3 SW CM ω s acc = SW.run ω s acc.state acc.cuts acc.legal acc.buf :=
          dite_eq_right hc
        exact e1.trans ((swOf3_run_of_buf SP SW CM S0 hbuf0 ω s acc.state acc.cuts acc.legal acc.buf).trans
          e4.symm)
    have hstep' : GapC.repairedStep P H (inputsOf3 SP SW CM S0 hbuf0 ht) ω s
        (GapC.repairedRun P H S0 (inputsOf3 SP SW CM S0 hbuf0 ht) ω k (Nat.le_of_succ_le hk)) =
        bufStep3 SW CM ω s acc :=
      (congrArg (GapC.repairedStep P H (inputsOf3 SP SW CM S0 hbuf0 ht) ω s) ih').trans hstep
    apply stageExecAcc_ext
    · exact congrArg StageTransitionOutput.nextState hstep'
    · exact congrArg StageTransitionOutput.stageCuts hstep'

/-- The final family of Part C's run is the honest two-level run's final family. -/
theorem repairedFinalState_eq_bufRun3
    (ht : HeatProcessExecContract P H PrivCoord PrivVal P_priv privSite (swOf3 SP SW CM S0 hbuf0))
    (ω : FullOmega H.L H.m PrivCoord PrivVal) :
    GapC.repairedFinalState P H S0 (inputsOf3 SP SW CM S0 hbuf0 ht) ω =
        (bufRun3 SW CM S0 hbuf0 ω H.m le_rfl).state ∧
      GapC.repairedFinalCuts P H S0 (inputsOf3 SP SW CM S0 hbuf0 ht) ω =
        (bufRun3 SW CM S0 hbuf0 ω H.m le_rfl).cuts := by
  have h := repairedRun_eq_bufRun3 SP SW CM S0 hbuf0 ht ω H.m le_rfl
  exact ⟨congrArg StageExecAcc.state h, congrArg StageExecAcc.cuts h⟩

/-- Every stage boundary of Part C's run satisfies `Buf`. -/
theorem repairedRun_buffered3
    (ht : HeatProcessExecContract P H PrivCoord PrivVal P_priv privSite (swOf3 SP SW CM S0 hbuf0))
    (ω : FullOmega H.L H.m PrivCoord PrivVal) (k : ℕ) (hk : k ≤ H.m) :
    BufIn P H Buf k (fullOmegaTrueSign ω)
      (GapC.repairedRun P H S0 (inputsOf3 SP SW CM S0 hbuf0 ht) ω k hk).state
      (GapC.repairedRun P H S0 (inputsOf3 SP SW CM S0 hbuf0 ht) ω k hk).cuts := by
  rw [repairedRun_eq_bufRun3 SP SW CM S0 hbuf0 ht ω k hk]
  exact (bufRun3 SW CM S0 hbuf0 ω k hk).buf

/-- On the run, Part C's `runSweepOut` is the honest sweep (no fallback). -/
theorem runSweepOut_eq3
    (ht : HeatProcessExecContract P H PrivCoord PrivVal P_priv privSite (swOf3 SP SW CM S0 hbuf0))
    (ω : FullOmega H.L H.m PrivCoord PrivVal) (k : ℕ) (hk : k + 1 ≤ H.m) :
    GapC.runSweepOut P H S0 (inputsOf3 SP SW CM S0 hbuf0 ht) ω k hk =
      SW.run ω ⟨k, Nat.lt_of_succ_le hk⟩
        (GapC.repairedRun P H S0 (inputsOf3 SP SW CM S0 hbuf0 ht) ω k (Nat.le_of_succ_le hk)).state
        (GapC.repairedRun P H S0 (inputsOf3 SP SW CM S0 hbuf0 ht) ω k (Nat.le_of_succ_le hk)).cuts
        (GapC.repairedRun P H S0 (inputsOf3 SP SW CM S0 hbuf0 ht) ω k (Nat.le_of_succ_le hk)).legal
        (repairedRun_buffered3 SP SW CM S0 hbuf0 ht ω k (Nat.le_of_succ_le hk)) :=
  swOf3_run_of_buf SP SW CM S0 hbuf0 ω ⟨k, Nat.lt_of_succ_le hk⟩ _ _ _ _

/-- The run's sweep output satisfies `BufMid (k+1)` (the commit's input condition). -/
theorem runSweepOut_bufMid3
    (ht : HeatProcessExecContract P H PrivCoord PrivVal P_priv privSite (swOf3 SP SW CM S0 hbuf0))
    (ω : FullOmega H.L H.m PrivCoord PrivVal) (k : ℕ) (hk : k + 1 ≤ H.m) :
    BufIn P H BufMid (k + 1) (fullOmegaTrueSign ω)
      (GapC.runSweepOut P H S0 (inputsOf3 SP SW CM S0 hbuf0 ht) ω k hk).nextState
      (GapC.runSweepOut P H S0 (inputsOf3 SP SW CM S0 hbuf0 ht) ω k hk).stageCuts := by
  rw [runSweepOut_eq3 SP SW CM S0 hbuf0 ht ω k hk]
  exact SW.buf_mid _ _ _ _ _ _

end Contracts

end

end Anderson3D.Multiscale.MasterRepair3
