import Anderson3D.MasterRepair3Buffered

/-!
# Master repair 3: two-level run with FAMILY-level predicates

Generalization of `MasterRepair3Buffered`: `Buf` and `BufMid` are predicates
`FamPred := stage → ω → (ℝ → GlobalStageState) → cuts → Prop` on the whole entering family, instead of
pointwise predicates `stage → η → state → Prop`.  Two facts an honest sweep needs cannot be stated
pointwise in `(η, state)`:

* **regularity in the energy**: a pointwise-legal family may have a different active set at every
  energy, so no finite cut set makes the output's active set constant on cells
  (`active_const`); the run's own families are regular on the cells of their cuts;
* **consistency with `ω`**: the current signs of the coupled sites are the stage-`s` reports of `ω`
  (`η` alone does not determine them before the last stage).

Both can be clauses of a `FamPred`, proved along the run.  Pointwise predicates are the instance
`FamPred.ofPointwise`.  Everything else is as in `MasterRepair3Buffered` (same construction, same
proofs): `FamSweep` / `FamCommit` are the honest operators on their domains, `famRun` is the honest
run, `swOfF` / `cmOfF` are the contracts with a fallback off the domains, and
`repairedRun_eq_famRun` shows that Part C's run with these contracts IS the honest run.
-/

namespace Anderson3D.Multiscale.MasterRepair3

open scoped BigOperators
open Anderson3D Anderson3D.StageState Anderson3D.Multiscale AndersonTools
open Anderson3D.Multiscale.MasterRepair2 (SweepProbData stageExecAcc_ext)

noncomputable section

variable {P : ScaleParams} {H : HorizonConfig P}
    {PrivCoord : Type} [Fintype PrivCoord] [DecidableEq PrivCoord]
    {PrivVal : PrivCoord → Type} [∀ c, Fintype (PrivVal c)] [∀ c, DecidableEq (PrivVal c)]
    {P_priv : Replay.FiniteProductSpace PrivCoord PrivVal}
    {privSite : PrivCoord → Torus3D H.L}

/-- Predicate on a whole energy FAMILY with its cuts, at stage `s` along the sample `ω`. -/
abbrev FamPred {P : ScaleParams} (H : HorizonConfig P) (PrivCoord : Type) (PrivVal : PrivCoord → Type) :
    Type :=
  ℕ → FullOmega H.L H.m PrivCoord PrivVal → (ℝ → GlobalStageState H.L) → Finset ℝ → Prop

/-- The family predicate of a pointwise buffer predicate `B s η st` (off the cuts). -/
def FamPred.ofPointwise {P : ScaleParams} {H : HorizonConfig P} {PrivCoord : Type}
    {PrivVal : PrivCoord → Type} (B : ℕ → (Torus3D H.L → Bool) → GlobalStageState H.L → Prop) :
    FamPred H PrivCoord PrivVal :=
  fun s ω st cuts => MasterRepair2.BufIn P H B s (fullOmegaTrueSign ω) st cuts

/-- Execution accumulator carrying the family predicate. -/
structure FamAcc (Buf : FamPred H PrivCoord PrivVal) (ω : FullOmega H.L H.m PrivCoord PrivVal)
    (s : ℕ) extends StageExecAcc P H (fullOmegaTrueSign ω) s where
  buf : Buf s ω state cuts

/-- **Honest sweep + first reset, two-level**: defined on legal families satisfying `Buf s`; the output satisfies `BufMid (s+1)`, and `Buf (s+1)` on non-clearing stages. -/
structure FamSweep (P : ScaleParams) (H : HorizonConfig P)
    (PrivCoord : Type) [Fintype PrivCoord] [DecidableEq PrivCoord]
    (PrivVal : PrivCoord → Type) [∀ c, Fintype (PrivVal c)] [∀ c, DecidableEq (PrivVal c)]
    (Buf BufMid : FamPred H PrivCoord PrivVal) where
  run : ∀ (ω : FullOmega H.L H.m PrivCoord PrivVal) (s : Fin H.m)
    (st_in : ℝ → GlobalStageState H.L) (prevCuts : Finset ℝ),
    (∀ E ∈ Set.Ioo P.u P.v, E ∉ (prevCuts : Set ℝ) →
      (st_in E).stage = s.val ∧ LegalStageBoundary P H (fullOmegaTrueSign ω) (st_in E)) →
    Buf s.val ω st_in prevCuts →
    StageTransitionOutput P H (fullOmegaTrueSign ω) s.val
  buf_mid : ∀ ω s st_in prevCuts hleg hb,
    BufMid (s.val + 1) ω (run ω s st_in prevCuts hleg hb).nextState
      (run ω s st_in prevCuts hleg hb).stageCuts
  buf_noclear : ∀ ω s st_in prevCuts hleg hb, ¬ (s.val + 1 ≤ H.J_clear) →
    Buf (s.val + 1) ω (run ω s st_in prevCuts hleg hb).nextState
      (run ω s st_in prevCuts hleg hb).stageCuts
  cuts_mono : ∀ ω s st_in prevCuts hleg hb,
    prevCuts ⊆ (run ω s st_in prevCuts hleg hb).stageCuts
  evalE_eq : ∀ ω s st_in (prevCuts : Finset ℝ) hleg hb,
    (∀ E ∈ Set.Ioo P.u P.v, E ∉ (prevCuts : Set ℝ) → (st_in E).E = E) →
    ∀ E ∈ Set.Ioo P.u P.v, E ∉ ((run ω s st_in prevCuts hleg hb).stageCuts : Set ℝ) →
      ((run ω s st_in prevCuts hleg hb).nextState E).E = E

/-- **Honest commit + second reset, two-level**: defined on sweep outputs with `BufMid (s+1)`,
returning `Buf (s+1)`. -/
structure FamCommit (P : ScaleParams) (H : HorizonConfig P)
    (PrivCoord : Type) [Fintype PrivCoord] [DecidableEq PrivCoord]
    (PrivVal : PrivCoord → Type) [∀ c, Fintype (PrivVal c)] [∀ c, DecidableEq (PrivVal c)]
    (Buf BufMid : FamPred H PrivCoord PrivVal) where
  run : ∀ (ω : FullOmega H.L H.m PrivCoord PrivVal) (s : Fin H.m), s.val + 1 ≤ H.J_clear →
    ∀ pre : StageTransitionOutput P H (fullOmegaTrueSign ω) s.val,
    BufMid (s.val + 1) ω pre.nextState pre.stageCuts →
    StageTransitionOutput P H (fullOmegaTrueSign ω) s.val
  buf_next : ∀ ω s hclear pre hb,
    Buf (s.val + 1) ω (run ω s hclear pre hb).nextState
      (run ω s hclear pre hb).stageCuts
  cuts_mono : ∀ ω s hclear pre hb, pre.stageCuts ⊆ (run ω s hclear pre hb).stageCuts
  evalE_eq : ∀ ω s hclear (pre : StageTransitionOutput P H (fullOmegaTrueSign ω) s.val) hb,
    (∀ E ∈ Set.Ioo P.u P.v, E ∉ (pre.stageCuts : Set ℝ) → (pre.nextState E).E = E) →
    ∀ E ∈ Set.Ioo P.u P.v, E ∉ ((run ω s hclear pre hb).stageCuts : Set ℝ) →
      ((run ω s hclear pre hb).nextState E).E = E

/-- Part C's commit data on `BufMid`-buffered `pre` gives a `FamCommit`. -/
def FamCommit.ofData
    (Buf BufMid : FamPred H PrivCoord PrivVal)
    (D : ∀ (ω : FullOmega H.L H.m PrivCoord PrivVal) (s : Fin H.m), s.val + 1 ≤ H.J_clear →
      ∀ pre : StageTransitionOutput P H (fullOmegaTrueSign ω) s.val,
      BufMid (s.val + 1) ω pre.nextState pre.stageCuts →
        GapC.CommitStepData P H (fullOmegaTrueSign ω) s.val pre)
    (hD : ∀ ω s hclear pre hb,
      Buf (s.val + 1) ω
        (GapC.commitOfData pre (D ω s hclear pre hb)).nextState
        (GapC.commitOfData pre (D ω s hclear pre hb)).stageCuts) :
    FamCommit P H PrivCoord PrivVal Buf BufMid where
  run ω s hclear pre hb := GapC.commitOfData pre (D ω s hclear pre hb)
  buf_next := hD
  cuts_mono ω s hclear pre hb := (D ω s hclear pre hb).cuts_sup
  evalE_eq ω s hclear pre hb hE E hEm hnc := by
    rw [GapC.commitOfData_E]
    exact hE E hEm (fun h => hnc ((D ω s hclear pre hb).cuts_sup h))

/-! ## The honest two-level run -/

section Run

variable {Buf BufMid : FamPred H PrivCoord PrivVal}
    (SW : FamSweep P H PrivCoord PrivVal Buf BufMid)
    (CM : FamCommit P H PrivCoord PrivVal Buf BufMid)

/-- One honest stage: sweep (to `BufMid`), then on clearing stages the commit (back to `Buf`). -/
def famStep (ω : FullOmega H.L H.m PrivCoord PrivVal) (s : Fin H.m)
    (acc : FamAcc Buf ω s.val) :
    StageTransitionOutput P H (fullOmegaTrueSign ω) s.val :=
  if h : s.val + 1 ≤ H.J_clear then
    CM.run ω s h (SW.run ω s acc.state acc.cuts acc.legal acc.buf)
      (SW.buf_mid ω s acc.state acc.cuts acc.legal acc.buf)
  else SW.run ω s acc.state acc.cuts acc.legal acc.buf

lemma famStep_buf (ω : FullOmega H.L H.m PrivCoord PrivVal) (s : Fin H.m)
    (acc : FamAcc Buf ω s.val) :
    Buf (s.val + 1) ω (famStep SW CM ω s acc).nextState
      (famStep SW CM ω s acc).stageCuts := by
  unfold famStep
  split_ifs with h
  · exact CM.buf_next _ _ _ _ _
  · exact SW.buf_noclear _ _ _ _ _ _ h

lemma famStep_evalE (ω : FullOmega H.L H.m PrivCoord PrivVal) (s : Fin H.m)
    (acc : FamAcc Buf ω s.val) :
    ∀ E ∈ Set.Ioo P.u P.v, E ∉ ((famStep SW CM ω s acc).stageCuts : Set ℝ) →
      ((famStep SW CM ω s acc).nextState E).E = E := by
  intro E hE hnc
  unfold famStep at hnc ⊢
  split_ifs at hnc ⊢ with h
  · exact CM.evalE_eq _ _ _ _ _ (SW.evalE_eq _ _ _ _ _ _ acc.evalE) E hE hnc
  · exact SW.evalE_eq _ _ _ _ _ _ acc.evalE E hE hnc

/-- Accumulator form of one honest stage. -/
def famStepAcc (ω : FullOmega H.L H.m PrivCoord PrivVal) (s : Fin H.m)
    (acc : FamAcc Buf ω s.val) :
    FamAcc Buf ω (s.val + 1) where
  state := (famStep SW CM ω s acc).nextState
  cuts := (famStep SW CM ω s acc).stageCuts
  legal := (famStep SW CM ω s acc).legal_next
  evalE := famStep_evalE SW CM ω s acc
  buf := famStep_buf SW CM ω s acc

variable (S0 : Stage0StartData P H)
    (hbuf0 : ∀ ω : FullOmega H.L H.m PrivCoord PrivVal, Buf 0 ω (initStageState P H S0) S0.initCuts)

/-- **The honest two-level run** from `S0`. -/
def famRun (ω : FullOmega H.L H.m PrivCoord PrivVal) :
    ∀ k : ℕ, k ≤ H.m → FamAcc Buf ω k
  | 0, _ => { toStageExecAcc := stage0ExecAcc P H S0 (fullOmegaTrueSign ω),
              buf := hbuf0 ω }
  | k + 1, hk => famStepAcc SW CM ω ⟨k, Nat.lt_of_succ_le hk⟩ (famRun ω k (Nat.le_of_succ_le hk))

/-- The FALLBACK output at stage `s` (used only on non-buffered inputs, never on the run). -/
def famFallback (ω : FullOmega H.L H.m PrivCoord PrivVal) (s : Fin H.m) (extra : Finset ℝ) :
    StageTransitionOutput P H (fullOmegaTrueSign ω) s.val where
  nextState := (famStep SW CM ω s (famRun SW CM S0 hbuf0 ω s.val s.isLt.le)).nextState
  stageCuts := (famStep SW CM ω s (famRun SW CM S0 hbuf0 ω s.val s.isLt.le)).stageCuts ∪ extra
  cellBound := (famStep SW CM ω s (famRun SW CM S0 hbuf0 ω s.val s.isLt.le)).cellBound
  legal_next := fun E hE hnc =>
    (famStep SW CM ω s (famRun SW CM S0 hbuf0 ω s.val s.isLt.le)).legal_next E hE
      (fun h => hnc (Finset.mem_union_left _ h))
  active_const_on_cells := fun E₁ h1 E₂ h2 hs =>
    (famStep SW CM ω s (famRun SW CM S0 hbuf0 ω s.val s.isLt.le)).active_const_on_cells E₁ h1 E₂ h2
      (GapC.sameCell_mono Finset.subset_union_left hs)

lemma famFallback_evalE (ω : FullOmega H.L H.m PrivCoord PrivVal) (s : Fin H.m) (extra : Finset ℝ) :
    ∀ E ∈ Set.Ioo P.u P.v, E ∉ ((famFallback SW CM S0 hbuf0 ω s extra).stageCuts : Set ℝ) →
      ((famFallback SW CM S0 hbuf0 ω s extra).nextState E).E = E := fun E hE hnc =>
  famStep_evalE SW CM ω s _ E hE (fun h => hnc (Finset.mem_union_left _ h))

end Run

/-! ## Contracts from the honest two-level operators (fallback off the buffered domains) -/

section Contracts

variable {Buf BufMid : FamPred H PrivCoord PrivVal}
    (SP : SweepProbData P H PrivCoord PrivVal P_priv privSite)
    (SW : FamSweep P H PrivCoord PrivVal Buf BufMid)
    (CM : FamCommit P H PrivCoord PrivVal Buf BufMid)
    (S0 : Stage0StartData P H)
    (hbuf0 : ∀ ω : FullOmega H.L H.m PrivCoord PrivVal, Buf 0 ω (initStageState P H S0) S0.initCuts)

open Classical in
/-- **Sweep contract from the honest two-level sweep.** On `Buf s`-buffered inputs
`runSweepReset` IS `SW.run`; on other inputs it returns the FALLBACK `famFallback` (never used on
the run, `repairedRun_eq_famRun`).  All probability / DAG fields are the honest sweep's (`SP`). -/
def swOfF : SweepResetExecContract P H PrivCoord PrivVal P_priv privSite where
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
    if hb : Buf s.val ω st_in prevCuts then
      SW.run ω s st_in prevCuts hleg hb
    else famFallback SW CM S0 hbuf0 ω s prevCuts
  cuts_mono ω s st_in prevCuts hleg := by
    split_ifs with hb
    · exact SW.cuts_mono _ _ _ _ _ _
    · exact Finset.subset_union_right
  evalE_eq ω s st_in prevCuts hleg hE := by
    split_ifs with hb
    · exact SW.evalE_eq _ _ _ _ _ _ hE
    · exact famFallback_evalE SW CM S0 hbuf0 ω s prevCuts
  dagCuts := SP.dagCuts
  dagBound := SP.dagBound
  hdagBound_pos := SP.hdagBound_pos
  hdagBound_ord := SP.hdagBound_ord
  ordNumFail := SP.ordNumFail
  ordNumFail_supp := SP.ordNumFail_supp
  ordNumFail_cyl := SP.ordNumFail_cyl

open Classical in
/-- **Commit core contract from the honest two-level commit.** On `BufMid (s+1)`-buffered `pre`
it IS `CM.run`; otherwise (never on the run) the FALLBACK `famFallback`. -/
def cmOfF : GapC.CommitCoreContract P H PrivCoord PrivVal where
  runCommitReset ω s hclear pre :=
    if hb : BufMid (s.val + 1) ω pre.nextState pre.stageCuts then
      CM.run ω s hclear pre hb
    else famFallback SW CM S0 hbuf0 ω s pre.stageCuts
  commitCuts_mono ω s hclear pre := by
    split_ifs with hb
    · exact CM.cuts_mono _ _ _ _ _
    · exact Finset.subset_union_right
  commitEvalE_eq ω s hclear pre hE := by
    split_ifs with hb
    · exact CM.evalE_eq _ _ _ _ _ hE
    · exact famFallback_evalE SW CM S0 hbuf0 ω s pre.stageCuts

/-- The probability / DAG fields of `swOfF` are exactly the honest sweep's. -/
theorem swOfF_prob_fields :
    (swOfF SP SW CM S0 hbuf0).dagCuts = SP.dagCuts ∧ (swOfF SP SW CM S0 hbuf0).dagBound = SP.dagBound ∧
    (swOfF SP SW CM S0 hbuf0).ordNumFail = SP.ordNumFail ∧
    (swOfF SP SW CM S0 hbuf0).C_chi = SP.C_chi ∧ (swOfF SP SW CM S0 hbuf0).C_u = SP.C_u ∧
    (swOfF SP SW CM S0 hbuf0).c_tile_fail = SP.c_tile_fail ∧
    (swOfF SP SW CM S0 hbuf0).γ_tile_fail = SP.γ_tile_fail ∧
    (swOfF SP SW CM S0 hbuf0).C_ord_cut = SP.C_ord_cut :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Repaired inputs from the honest two-level operators and a heat contract over `swOfF`. -/
def inputsOfF
    (ht : HeatProcessExecContract P H PrivCoord PrivVal P_priv privSite (swOfF SP SW CM S0 hbuf0)) :
    GapC.RepairedStageReplayInputs P H where
  PrivCoord := PrivCoord
  instFin := inferInstance
  instDec := inferInstance
  PrivVal := PrivVal
  instFinVal := inferInstance
  instDecVal := inferInstance
  P_priv := P_priv
  privSite := privSite
  sw := swOfF SP SW CM S0 hbuf0
  ht := ht
  cm := cmOfF SW CM S0 hbuf0

/-- On `Buf s`-buffered inputs, `swOfF` runs the honest sweep. -/
theorem swOfF_run_of_buf (ω : FullOmega H.L H.m PrivCoord PrivVal) (s : Fin H.m)
    (st_in : ℝ → GlobalStageState H.L) (prevCuts : Finset ℝ)
    (hleg : ∀ E ∈ Set.Ioo P.u P.v, E ∉ (prevCuts : Set ℝ) →
      (st_in E).stage = s.val ∧ LegalStageBoundary P H (fullOmegaTrueSign ω) (st_in E))
    (hb : Buf s.val ω st_in prevCuts) :
    (swOfF SP SW CM S0 hbuf0).runSweepReset ω s st_in prevCuts hleg = SW.run ω s st_in prevCuts hleg hb :=
  dite_eq_left hb

/-- On `BufMid (s+1)`-buffered `pre`, `cmOfF` runs the honest commit. -/
theorem cmOfF_run_of_buf (ω : FullOmega H.L H.m PrivCoord PrivVal) (s : Fin H.m)
    (hclear : s.val + 1 ≤ H.J_clear) (pre : StageTransitionOutput P H (fullOmegaTrueSign ω) s.val)
    (hb : BufMid (s.val + 1) ω pre.nextState pre.stageCuts) :
    (cmOfF SW CM S0 hbuf0).runCommitReset ω s hclear pre = CM.run ω s hclear pre hb :=
  dite_eq_left hb

/-- **Key check: Part C's run with these contracts is the honest two-level run**, at every stage.
The fallback branches are never taken. -/
theorem repairedRun_eq_famRun
    (ht : HeatProcessExecContract P H PrivCoord PrivVal P_priv privSite (swOfF SP SW CM S0 hbuf0))
    (ω : FullOmega H.L H.m PrivCoord PrivVal) :
    ∀ (k : ℕ) (hk : k ≤ H.m),
      GapC.repairedRun P H S0 (inputsOfF SP SW CM S0 hbuf0 ht) ω k hk =
        (famRun SW CM S0 hbuf0 ω k hk).toStageExecAcc := by
  intro k
  induction k with
  | zero => intro hk; rfl
  | succ k ih =>
    intro hk
    have ih' := ih (Nat.le_of_succ_le hk)
    let s : Fin H.m := ⟨k, Nat.lt_of_succ_le hk⟩
    let acc := famRun SW CM S0 hbuf0 ω k (Nat.le_of_succ_le hk)
    have hstep : GapC.repairedStep P H (inputsOfF SP SW CM S0 hbuf0 ht) ω s acc.toStageExecAcc =
        famStep SW CM ω s acc := by
      by_cases hc : k + 1 ≤ H.J_clear
      · have e1 : GapC.repairedStep P H (inputsOfF SP SW CM S0 hbuf0 ht) ω s acc.toStageExecAcc =
            (cmOfF SW CM S0 hbuf0).runCommitReset ω s hc
              ((swOfF SP SW CM S0 hbuf0).runSweepReset ω s acc.state acc.cuts acc.legal) :=
          dite_eq_left hc
        have e2 : (cmOfF SW CM S0 hbuf0).runCommitReset ω s hc
              ((swOfF SP SW CM S0 hbuf0).runSweepReset ω s acc.state acc.cuts acc.legal) =
            (cmOfF SW CM S0 hbuf0).runCommitReset ω s hc (SW.run ω s acc.state acc.cuts acc.legal acc.buf) :=
          congrArg (fun pre => (cmOfF SW CM S0 hbuf0).runCommitReset ω s hc pre)
            (swOfF_run_of_buf SP SW CM S0 hbuf0 ω s acc.state acc.cuts acc.legal acc.buf)
        have e3 := cmOfF_run_of_buf SW CM S0 hbuf0 ω s hc (SW.run ω s acc.state acc.cuts acc.legal acc.buf)
          (SW.buf_mid ω s acc.state acc.cuts acc.legal acc.buf)
        have e4 : famStep SW CM ω s acc = CM.run ω s hc (SW.run ω s acc.state acc.cuts acc.legal acc.buf)
            (SW.buf_mid ω s acc.state acc.cuts acc.legal acc.buf) := dite_eq_left hc
        exact e1.trans (e2.trans (e3.trans e4.symm))
      · have e1 : GapC.repairedStep P H (inputsOfF SP SW CM S0 hbuf0 ht) ω s acc.toStageExecAcc =
            (swOfF SP SW CM S0 hbuf0).runSweepReset ω s acc.state acc.cuts acc.legal :=
          dite_eq_right hc
        have e4 : famStep SW CM ω s acc = SW.run ω s acc.state acc.cuts acc.legal acc.buf :=
          dite_eq_right hc
        exact e1.trans ((swOfF_run_of_buf SP SW CM S0 hbuf0 ω s acc.state acc.cuts acc.legal acc.buf).trans
          e4.symm)
    have hstep' : GapC.repairedStep P H (inputsOfF SP SW CM S0 hbuf0 ht) ω s
        (GapC.repairedRun P H S0 (inputsOfF SP SW CM S0 hbuf0 ht) ω k (Nat.le_of_succ_le hk)) =
        famStep SW CM ω s acc :=
      (congrArg (GapC.repairedStep P H (inputsOfF SP SW CM S0 hbuf0 ht) ω s) ih').trans hstep
    apply stageExecAcc_ext
    · exact congrArg StageTransitionOutput.nextState hstep'
    · exact congrArg StageTransitionOutput.stageCuts hstep'

/-- The final family of Part C's run is the honest two-level run's final family. -/
theorem repairedFinalState_eq_famRun
    (ht : HeatProcessExecContract P H PrivCoord PrivVal P_priv privSite (swOfF SP SW CM S0 hbuf0))
    (ω : FullOmega H.L H.m PrivCoord PrivVal) :
    GapC.repairedFinalState P H S0 (inputsOfF SP SW CM S0 hbuf0 ht) ω =
        (famRun SW CM S0 hbuf0 ω H.m le_rfl).state ∧
      GapC.repairedFinalCuts P H S0 (inputsOfF SP SW CM S0 hbuf0 ht) ω =
        (famRun SW CM S0 hbuf0 ω H.m le_rfl).cuts := by
  have h := repairedRun_eq_famRun SP SW CM S0 hbuf0 ht ω H.m le_rfl
  exact ⟨congrArg StageExecAcc.state h, congrArg StageExecAcc.cuts h⟩

/-- Every stage boundary of Part C's run satisfies `Buf`. -/
theorem repairedRun_bufF
    (ht : HeatProcessExecContract P H PrivCoord PrivVal P_priv privSite (swOfF SP SW CM S0 hbuf0))
    (ω : FullOmega H.L H.m PrivCoord PrivVal) (k : ℕ) (hk : k ≤ H.m) :
    Buf k ω
      (GapC.repairedRun P H S0 (inputsOfF SP SW CM S0 hbuf0 ht) ω k hk).state
      (GapC.repairedRun P H S0 (inputsOfF SP SW CM S0 hbuf0 ht) ω k hk).cuts := by
  rw [repairedRun_eq_famRun SP SW CM S0 hbuf0 ht ω k hk]
  exact (famRun SW CM S0 hbuf0 ω k hk).buf

/-- On the run, Part C's `runSweepOut` is the honest sweep (no fallback). -/
theorem runSweepOut_eqF
    (ht : HeatProcessExecContract P H PrivCoord PrivVal P_priv privSite (swOfF SP SW CM S0 hbuf0))
    (ω : FullOmega H.L H.m PrivCoord PrivVal) (k : ℕ) (hk : k + 1 ≤ H.m) :
    GapC.runSweepOut P H S0 (inputsOfF SP SW CM S0 hbuf0 ht) ω k hk =
      SW.run ω ⟨k, Nat.lt_of_succ_le hk⟩
        (GapC.repairedRun P H S0 (inputsOfF SP SW CM S0 hbuf0 ht) ω k (Nat.le_of_succ_le hk)).state
        (GapC.repairedRun P H S0 (inputsOfF SP SW CM S0 hbuf0 ht) ω k (Nat.le_of_succ_le hk)).cuts
        (GapC.repairedRun P H S0 (inputsOfF SP SW CM S0 hbuf0 ht) ω k (Nat.le_of_succ_le hk)).legal
        (repairedRun_bufF SP SW CM S0 hbuf0 ht ω k (Nat.le_of_succ_le hk)) :=
  swOfF_run_of_buf SP SW CM S0 hbuf0 ω ⟨k, Nat.lt_of_succ_le hk⟩ _ _ _ _

/-- The run's sweep output satisfies `BufMid (k+1)` (the commit's input condition). -/
theorem runSweepOut_bufMidF
    (ht : HeatProcessExecContract P H PrivCoord PrivVal P_priv privSite (swOfF SP SW CM S0 hbuf0))
    (ω : FullOmega H.L H.m PrivCoord PrivVal) (k : ℕ) (hk : k + 1 ≤ H.m) :
    BufMid (k + 1) ω
      (GapC.runSweepOut P H S0 (inputsOfF SP SW CM S0 hbuf0 ht) ω k hk).nextState
      (GapC.runSweepOut P H S0 (inputsOfF SP SW CM S0 hbuf0 ht) ω k hk).stageCuts := by
  rw [runSweepOut_eqF SP SW CM S0 hbuf0 ht ω k hk]
  exact SW.buf_mid ω ⟨k, Nat.lt_of_succ_le hk⟩ _ _ _ _

end Contracts

end

end Anderson3D.Multiscale.MasterRepair3
