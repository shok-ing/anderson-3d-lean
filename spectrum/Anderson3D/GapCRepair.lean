import Anderson3D.GapCObstruction

/-!
# Part C repaired interface: commit core contract + run-tied geometry contract

`GapCObstruction.lean` shows that the original `CommitResetExecContract` cannot be inhabited
faithfully: its `endpoint_clean_and_terminal_split` quantifies over arbitrary legal stage-`H.m`
families.  This file splits Part C into

1. `CommitCoreContract`: the concrete clearing-stage operator `runCommitReset` (now receiving the
   whole sweep output `pre : StageTransitionOutput`, so that the cell-constancy
   `pre.active_const_on_cells` needed by `StageTrans.clearing_stage_transition` is available),
   with cut monotonicity and energy-label preservation;
2. `RepairedStageReplayInputs`: Part A + Part B + commit core;
3. `repairedRun`: the concrete `m`-stage run built from these inputs (same accumulator
   `StageExecAcc` as `PendingGeometry.runMultiscaleStages`);
4. `runPendingEv` / `runFreshPendingEv` / `runNewPendingEv`: the pending events OF THAT RUN;
5. `RunGeometryContract P H S0 I`: a separate structure over the assembled inputs (no circularity)
   carrying the geometry of the run, with `stagePendingEv` required to contain the run's
   own pending event and `postCutoffAbort` required to cover the run's own fresh-pending event;
   the terminal split is stated only for the run's own final family;
6. `run_final_pending_empty` and `RunGeometryContract.endpoint_clean_and_terminal_split`: the
   original endpoint field, proved for the run's final family (clause 1 by induction over the
   post-cutoff stages, clause 2 from the run-tied terminal-split field);
7. `RepairedUniformStageReplayFamily`: the repaired uniform-in-horizon bundle.
-/

namespace Anderson3D.GapC

open scoped BigOperators
open Anderson3D Anderson3D.StageState Anderson3D.Multiscale Anderson3D.Stage0Discharge
  AndersonTools

noncomputable section

/-! ## 1. Commit core contract and repaired inputs -/

/-- **Commit core contract (Part C operator part).** Concrete clearing-stage simultaneous commit +
second reset `s → s + 1` (`s + 1 ≤ H.J_clear`), applied to the sweep + first-reset output `pre`. -/
structure CommitCoreContract (P : ScaleParams) (H : HorizonConfig P)
    (PrivCoord : Type) [Fintype PrivCoord] [DecidableEq PrivCoord]
    (PrivVal : PrivCoord → Type) [∀ c, Fintype (PrivVal c)] [∀ c, DecidableEq (PrivVal c)] where
  runCommitReset : ∀ (ω : FullOmega H.L H.m PrivCoord PrivVal) (s : Fin H.m),
    s.val + 1 ≤ H.J_clear →
    StageTransitionOutput P H (fullOmegaTrueSign ω) s.val →
    StageTransitionOutput P H (fullOmegaTrueSign ω) s.val
  commitCuts_mono : ∀ ω s hclear (pre : StageTransitionOutput P H (fullOmegaTrueSign ω) s.val),
    pre.stageCuts ⊆ (runCommitReset ω s hclear pre).stageCuts
  commitEvalE_eq : ∀ ω s hclear (pre : StageTransitionOutput P H (fullOmegaTrueSign ω) s.val),
    (∀ E ∈ Set.Ioo P.u P.v, E ∉ (pre.stageCuts : Set ℝ) → (pre.nextState E).E = E) →
    ∀ E ∈ Set.Ioo P.u P.v, E ∉ ((runCommitReset ω s hclear pre).stageCuts : Set ℝ) →
      ((runCommitReset ω s hclear pre).nextState E).E = E

/-- Repaired per-horizon bundle: Part A + Part B + commit core. -/
structure RepairedStageReplayInputs (P : ScaleParams) (H : HorizonConfig P) where
  PrivCoord : Type
  instFin : Fintype PrivCoord
  instDec : DecidableEq PrivCoord
  PrivVal : PrivCoord → Type
  instFinVal : ∀ c, Fintype (PrivVal c)
  instDecVal : ∀ c, DecidableEq (PrivVal c)
  P_priv : Replay.FiniteProductSpace PrivCoord PrivVal
  privSite : PrivCoord → Torus3D H.L
  sw : SweepResetExecContract P H PrivCoord PrivVal P_priv privSite
  ht : HeatProcessExecContract P H PrivCoord PrivVal P_priv privSite sw
  cm : CommitCoreContract P H PrivCoord PrivVal

attribute [instance] RepairedStageReplayInputs.instFin RepairedStageReplayInputs.instDec
  RepairedStageReplayInputs.instFinVal RepairedStageReplayInputs.instDecVal

/-! ## 2. The concrete run -/

/-- One stage `s → s + 1` of the run: sweep + first reset, then (clearing stages only) commit +
second reset applied to the sweep output. -/
def repairedStep (P : ScaleParams) (H : HorizonConfig P) (I : RepairedStageReplayInputs P H)
    (ω : FullOmega H.L H.m I.PrivCoord I.PrivVal) (s : Fin H.m)
    (acc : StageExecAcc P H (fullOmegaTrueSign ω) s.val) :
    StageTransitionOutput P H (fullOmegaTrueSign ω) s.val :=
  if h : s.val + 1 ≤ H.J_clear then
    I.cm.runCommitReset ω s h (I.sw.runSweepReset ω s acc.state acc.cuts acc.legal)
  else I.sw.runSweepReset ω s acc.state acc.cuts acc.legal

lemma repairedStep_cuts_mono (P : ScaleParams) (H : HorizonConfig P)
    (I : RepairedStageReplayInputs P H) (ω : FullOmega H.L H.m I.PrivCoord I.PrivVal)
    (s : Fin H.m) (acc : StageExecAcc P H (fullOmegaTrueSign ω) s.val) :
    acc.cuts ⊆ (repairedStep P H I ω s acc).stageCuts := by
  unfold repairedStep
  split_ifs with h
  · exact (I.sw.cuts_mono ω s acc.state acc.cuts acc.legal).trans (I.cm.commitCuts_mono ω s h _)
  · exact I.sw.cuts_mono ω s acc.state acc.cuts acc.legal

lemma repairedStep_evalE (P : ScaleParams) (H : HorizonConfig P)
    (I : RepairedStageReplayInputs P H) (ω : FullOmega H.L H.m I.PrivCoord I.PrivVal)
    (s : Fin H.m) (acc : StageExecAcc P H (fullOmegaTrueSign ω) s.val) :
    ∀ E ∈ Set.Ioo P.u P.v, E ∉ ((repairedStep P H I ω s acc).stageCuts : Set ℝ) →
      ((repairedStep P H I ω s acc).nextState E).E = E := by
  intro E hE hnc
  unfold repairedStep at hnc ⊢
  split_ifs at hnc ⊢ with h
  · exact I.cm.commitEvalE_eq ω s h _
      (I.sw.evalE_eq ω s acc.state acc.cuts acc.legal acc.evalE) E hE hnc
  · exact I.sw.evalE_eq ω s acc.state acc.cuts acc.legal acc.evalE E hE hnc

/-- Accumulator form of one stage. -/
def repairedStepAcc (P : ScaleParams) (H : HorizonConfig P) (I : RepairedStageReplayInputs P H)
    (ω : FullOmega H.L H.m I.PrivCoord I.PrivVal) (s : Fin H.m)
    (acc : StageExecAcc P H (fullOmegaTrueSign ω) s.val) :
    StageExecAcc P H (fullOmegaTrueSign ω) (s.val + 1) where
  state := (repairedStep P H I ω s acc).nextState
  cuts := (repairedStep P H I ω s acc).stageCuts
  legal := (repairedStep P H I ω s acc).legal_next
  evalE := repairedStep_evalE P H I ω s acc

/-- **The concrete `k`-stage run** (`0 ≤ k ≤ H.m`) from stage-0 data `S0` and repaired inputs. -/
def repairedRun (P : ScaleParams) (H : HorizonConfig P) (S0 : Stage0StartData P H)
    (I : RepairedStageReplayInputs P H) (ω : FullOmega H.L H.m I.PrivCoord I.PrivVal) :
    ∀ k : ℕ, k ≤ H.m → StageExecAcc P H (fullOmegaTrueSign ω) k
  | 0, _ => stage0ExecAcc P H S0 (fullOmegaTrueSign ω)
  | k + 1, hk =>
    repairedStepAcc P H I ω ⟨k, Nat.lt_of_succ_le hk⟩
      (repairedRun P H S0 I ω k (Nat.le_of_succ_le hk))

/-- Final stage-`H.m` state family of the run. -/
def repairedFinalState (P : ScaleParams) (H : HorizonConfig P) (S0 : Stage0StartData P H)
    (I : RepairedStageReplayInputs P H) (ω : FullOmega H.L H.m I.PrivCoord I.PrivVal) :
    ℝ → GlobalStageState H.L :=
  (repairedRun P H S0 I ω H.m le_rfl).state

/-- Final cut set of the run. -/
def repairedFinalCuts (P : ScaleParams) (H : HorizonConfig P) (S0 : Stage0StartData P H)
    (I : RepairedStageReplayInputs P H) (ω : FullOmega H.L H.m I.PrivCoord I.PrivVal) :
    Finset ℝ :=
  (repairedRun P H S0 I ω H.m le_rfl).cuts

theorem repairedFinal_legal (P : ScaleParams) (H : HorizonConfig P) (S0 : Stage0StartData P H)
    (I : RepairedStageReplayInputs P H) (ω : FullOmega H.L H.m I.PrivCoord I.PrivVal)
    {E : ℝ} (hE : E ∈ Set.Ioo P.u P.v) (hnc : E ∉ (repairedFinalCuts P H S0 I ω : Set ℝ)) :
    (repairedFinalState P H S0 I ω E).stage = H.m ∧
      LegalStageBoundary P H (fullOmegaTrueSign ω) (repairedFinalState P H S0 I ω E) :=
  (repairedRun P H S0 I ω H.m le_rfl).legal E hE hnc

theorem repairedFinal_evalE (P : ScaleParams) (H : HorizonConfig P) (S0 : Stage0StartData P H)
    (I : RepairedStageReplayInputs P H) (ω : FullOmega H.L H.m I.PrivCoord I.PrivVal)
    {E : ℝ} (hE : E ∈ Set.Ioo P.u P.v) (hnc : E ∉ (repairedFinalCuts P H S0 I ω : Set ℝ)) :
    (repairedFinalState P H S0 I ω E).E = E :=
  (repairedRun P H S0 I ω H.m le_rfl).evalE E hE hnc

lemma repairedRun_cuts_succ (P : ScaleParams) (H : HorizonConfig P) (S0 : Stage0StartData P H)
    (I : RepairedStageReplayInputs P H) (ω : FullOmega H.L H.m I.PrivCoord I.PrivVal)
    (k : ℕ) (hk : k + 1 ≤ H.m) :
    (repairedRun P H S0 I ω k (Nat.le_of_succ_le hk)).cuts ⊆
      (repairedRun P H S0 I ω (k + 1) hk).cuts :=
  repairedStep_cuts_mono P H I ω ⟨k, Nat.lt_of_succ_le hk⟩ _

/-! ## 3. Pending events of the run -/

open Classical in
/-- **Run pending event**: `x` is pending at stage `j` for some open-cell energy of the run. -/
def runPendingEv (P : ScaleParams) (H : HorizonConfig P) (S0 : Stage0StartData P H)
    (I : RepairedStageReplayInputs P H) (j : ℕ) (x : Torus3D H.L) :
    Finset (FullOmega H.L H.m I.PrivCoord I.PrivVal) :=
  if hj : j ≤ H.m then
    Finset.univ.filter fun ω => ∃ E ∈ Set.Ioo P.u P.v,
      E ∉ ((repairedRun P H S0 I ω j hj).cuts : Set ℝ) ∧
      x ∈ ((repairedRun P H S0 I ω j hj).state E).pendingSet
  else ∅

open Classical in
/-- **Run newly-pending event** at stage `s + 1`: `y` is pending at stage `s + 1` for some
open-cell energy `E` but was not pending at stage `s` for that `E`. -/
def runNewPendingEv (P : ScaleParams) (H : HorizonConfig P) (S0 : Stage0StartData P H)
    (I : RepairedStageReplayInputs P H) (s : Fin H.m) (y : Torus3D H.L) :
    Finset (FullOmega H.L H.m I.PrivCoord I.PrivVal) :=
  Finset.univ.filter fun ω => ∃ E ∈ Set.Ioo P.u P.v,
    E ∉ ((repairedRun P H S0 I ω (s.val + 1) s.isLt).cuts : Set ℝ) ∧
    y ∈ ((repairedRun P H S0 I ω (s.val + 1) s.isLt).state E).pendingSet ∧
    y ∉ ((repairedRun P H S0 I ω s.val s.isLt.le).state E).pendingSet

lemma mem_runPendingEv {P : ScaleParams} {H : HorizonConfig P} {S0 : Stage0StartData P H}
    {I : RepairedStageReplayInputs P H} {j : ℕ} (hj : j ≤ H.m) {x : Torus3D H.L}
    {ω : FullOmega H.L H.m I.PrivCoord I.PrivVal} :
    ω ∈ runPendingEv P H S0 I j x ↔ ∃ E ∈ Set.Ioo P.u P.v,
      E ∉ ((repairedRun P H S0 I ω j hj).cuts : Set ℝ) ∧
      x ∈ ((repairedRun P H S0 I ω j hj).state E).pendingSet := by
  unfold runPendingEv
  simp only [hj, ↓reduceDIte, Finset.mem_filter, Finset.mem_univ, true_and]

lemma mem_runNewPendingEv {P : ScaleParams} {H : HorizonConfig P} {S0 : Stage0StartData P H}
    {I : RepairedStageReplayInputs P H} {s : Fin H.m} {y : Torus3D H.L}
    {ω : FullOmega H.L H.m I.PrivCoord I.PrivVal} :
    ω ∈ runNewPendingEv P H S0 I s y ↔ ∃ E ∈ Set.Ioo P.u P.v,
      E ∉ ((repairedRun P H S0 I ω (s.val + 1) s.isLt).cuts : Set ℝ) ∧
      y ∈ ((repairedRun P H S0 I ω (s.val + 1) s.isLt).state E).pendingSet ∧
      y ∉ ((repairedRun P H S0 I ω s.val s.isLt.le).state E).pendingSet := by
  unfold runNewPendingEv
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

open Classical in
/-- **Run fresh-pending event** at stage `s + 1`: `y` is pending at stage `s + 1` for some
open-cell energy `E` whose stage-`s` pending set was empty (a pending site appearing from a clean
state can only come from a failure; post-cutoff this is an abort). -/
def runFreshPendingEv (P : ScaleParams) (H : HorizonConfig P) (S0 : Stage0StartData P H)
    (I : RepairedStageReplayInputs P H) (s : Fin H.m) (y : Torus3D H.L) :
    Finset (FullOmega H.L H.m I.PrivCoord I.PrivVal) :=
  Finset.univ.filter fun ω => ∃ E ∈ Set.Ioo P.u P.v,
    E ∉ ((repairedRun P H S0 I ω (s.val + 1) s.isLt).cuts : Set ℝ) ∧
    y ∈ ((repairedRun P H S0 I ω (s.val + 1) s.isLt).state E).pendingSet ∧
    ((repairedRun P H S0 I ω s.val s.isLt.le).state E).pendingSet = ∅

lemma mem_runFreshPendingEv {P : ScaleParams} {H : HorizonConfig P} {S0 : Stage0StartData P H}
    {I : RepairedStageReplayInputs P H} {s : Fin H.m} {y : Torus3D H.L}
    {ω : FullOmega H.L H.m I.PrivCoord I.PrivVal} :
    ω ∈ runFreshPendingEv P H S0 I s y ↔ ∃ E ∈ Set.Ioo P.u P.v,
      E ∉ ((repairedRun P H S0 I ω (s.val + 1) s.isLt).cuts : Set ℝ) ∧
      y ∈ ((repairedRun P H S0 I ω (s.val + 1) s.isLt).state E).pendingSet ∧
      ((repairedRun P H S0 I ω s.val s.isLt.le).state E).pendingSet = ∅ := by
  unfold runFreshPendingEv
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

/-- No pending sites at stage `0` (the stage-0 state has all flags `false`). -/
theorem runPendingEv_zero (P : ScaleParams) (H : HorizonConfig P) (S0 : Stage0StartData P H)
    (I : RepairedStageReplayInputs P H) (x : Torus3D H.L) :
    runPendingEv P H S0 I 0 x = ∅ := by
  refine Finset.eq_empty_of_forall_notMem fun ω hω => ?_
  obtain ⟨E, _, _, hx⟩ := (mem_runPendingEv (Nat.zero_le H.m)).mp hω
  simp [repairedRun, stage0ExecAcc, initStageState, GlobalStageState.pendingSet] at hx

/-- **Endpoint clause 1, proved for the run**: if nothing is pending at `H.J_clear` and no site
appears from a clean state at any post-cutoff stage, the run's final family has no pending site. -/
theorem run_final_pending_empty (P : ScaleParams) (H : HorizonConfig P)
    (S0 : Stage0StartData P H) (I : RepairedStageReplayInputs P H)
    (ω : FullOmega H.L H.m I.PrivCoord I.PrivVal)
    (hnoPend : ∀ x, ω ∉ runPendingEv P H S0 I H.J_clear x)
    (hnoNew : ∀ (s : Fin H.m) (y : Torus3D H.L), H.J_clear ≤ s.val →
      ω ∉ runFreshPendingEv P H S0 I s y) :
    ∀ E ∈ Set.Ioo P.u P.v, E ∉ (repairedFinalCuts P H S0 I ω : Set ℝ) →
      (repairedFinalState P H S0 I ω E).pendingSet = ∅ := by
  have hJm : H.J_clear ≤ H.m := (StageTrans.J_clear_lt_m P H).le
  have key : ∀ k, H.J_clear ≤ k → ∀ hk : k ≤ H.m, ∀ E ∈ Set.Ioo P.u P.v,
      E ∉ ((repairedRun P H S0 I ω k hk).cuts : Set ℝ) →
      ((repairedRun P H S0 I ω k hk).state E).pendingSet = ∅ := by
    intro k hJk
    induction k, hJk using Nat.le_induction with
    | base =>
      intro hk E hE hnc
      refine Finset.eq_empty_of_forall_notMem fun x hx => hnoPend x ?_
      exact (mem_runPendingEv hk).mpr ⟨E, hE, hnc, hx⟩
    | succ k hJk ih =>
      intro hk E hE hnc
      refine Finset.eq_empty_of_forall_notMem fun x hx => ?_
      have hnc' : E ∉ ((repairedRun P H S0 I ω k (Nat.le_of_succ_le hk)).cuts : Set ℝ) :=
        fun h => hnc (repairedRun_cuts_succ P H S0 I ω k hk h)
      have hprev := ih (Nat.le_of_succ_le hk) E hE hnc'
      exact hnoNew ⟨k, Nat.lt_of_succ_le hk⟩ x hJk
        (mem_runFreshPendingEv.mpr ⟨E, hE, hnc, hx, hprev⟩)
  exact key H.m hJm le_rfl

/-! ## 4. Run-tied geometry contract -/

/-- **Run-tied geometry contract over assembled inputs.** Same geometric content as the original
`CommitResetExecContract`, but `stagePendingEv` must contain the run's own pending event,
`postCutoffAbort` must contain the run's own newly-pending event, and the terminal split is stated
only for the run's own final family. -/
structure RunGeometryContract (P : ScaleParams) (H : HorizonConfig P) (S0 : Stage0StartData P H)
    (I : RepairedStageReplayInputs P H) where
  C_exp : ℝ
  hCexp_ge1 : 1 ≤ C_exp
  C_guard : ℝ
  hCguard_ge1 : 1 ≤ C_guard
  C_clr_rad : ℝ
  hCclr_ge1 : 1 ≤ C_clr_rad
  c_ord_cut : ℝ
  hc_ord_pos : 0 < c_ord_cut
  c_clr_cut : ℝ
  hc_clr_pos : 0 < c_clr_cut
  /-- Pending event used by the probabilistic BFS (faithful choice: `runPendingEv`). -/
  stagePendingEv : ℕ → Torus3D H.L → Finset (FullOmega H.L H.m I.PrivCoord I.PrivVal)
  stagePendingEv_zero : ∀ x, stagePendingEv 0 x = ∅
  /-- Tie to the run: the run's own pending event is contained in `stagePendingEv`. -/
  runPending_sub : ∀ j, j ≤ H.J_clear → ∀ x, runPendingEv P H S0 I j x ⊆ stagePendingEv j x
  /-- Pending-ancestry BFS, verbatim from the original contract. -/
  pending_ancestry_bfs : ∀ {j r : ℕ}, 1 ≤ j → j ≤ H.J_clear → r < j →
    ∀ (x : Torus3D H.L) (ω : FullOmega H.L H.m I.PrivCoord I.PrivVal),
    ω ∈ stagePendingEv j x →
    (∃ (s : Fin H.m) (y : Torus3D H.L),
      r < s.val + 1 ∧ s.val + 1 ≤ j ∧
      (ResetGeom.torusL1Dist H.L x y : ℝ) ≤ (H.clock j) ^ (-Freedman.K0Par) / 2 ∧
      (ω ∈ I.sw.ordNumFail s y ∨ ω ∈ I.ht.heatNumFail s y ∨
        ((H.clock (s.val + 1)) ^ Freedman.aPar < H.lam ∧
          fullOmegaFlips ω ∈ spatialCountAlarmFlipEvent H.L H.m (s.val + 1)
            (Nat.ceil (I.sw.C_chi * (H.clock (s.val + 1)) ^ (-Freedman.chiPar))) y))) ∨
    (1 ≤ r ∧ ∃ (E_exp : Finset (Torus3D H.L)) (anc : Torus3D H.L → Torus3D H.L),
      1 + Nat.floor (Real.exp (Freedman.nuPar * H.zClock j)) ≤ E_exp.card ∧
      (∀ w ∈ E_exp, (ResetGeom.torusL1Dist H.L x w : ℝ) ≤
        C_exp * Real.exp ((8 + Freedman.nuPar) * H.zClock j)) ∧
      (∀ w ∈ E_exp, (ResetGeom.torusL1Dist H.L w (anc w) : ℝ) ≤
        C_guard * Real.exp (Freedman.uPar * H.zClock j) ∧
        ω ∈ stagePendingEv r (anc w)))
  /-- Post-cutoff first-abort event. -/
  postCutoffAbort : Fin H.m → Torus3D H.L → Finset (FullOmega H.L H.m I.PrivCoord I.PrivVal)
  /-- Tie to the run: a pending site appearing from a clean state at a post-cutoff stage is an
  abort (at some anchor `y'`). -/
  newPending_sub_abort : ∀ (s : Fin H.m) (y : Torus3D H.L) (ω : FullOmega H.L H.m I.PrivCoord I.PrivVal),
    H.J_clear ≤ s.val → ω ∈ runFreshPendingEv P H S0 I s y → ∃ y', ω ∈ postCutoffAbort s y'
  /-- Abort covering, verbatim from the original contract. -/
  postCutoffAbort_cover : ∀ (s : Fin H.m) (y : Torus3D H.L), H.J_clear ≤ s.val →
    ∃ (α : Type) (_ : Fintype α) (A_all A_feas : Finset α)
      (C Fail : α → Finset (FullOmega H.L H.m I.PrivCoord I.PrivVal)),
      A_feas ⊆ A_all ∧
      (∀ ω, (A_all.filter fun a => ω ∈ C a).card ≤
        Replay.cellCount (((stageReplayDAG H.L P.Nc H.m (replayStepRadius P H)).preds
          (.prelimReset s y)).biUnion (I.sw.dagCuts ω))) ∧
      (∀ a ∈ A_feas,
        (fullProductSpace H.L P.q P.hq0 P.hq_lt1 H.m I.PrivCoord I.PrivVal I.P_priv).eventProb
            (Fail a) ≤
          Real.exp (-I.sw.c_tile_fail * (H.clock (s.val + 1)) ^ (-I.sw.γ_tile_fail)) *
            (fullProductSpace H.L P.q P.hq0 P.hq_lt1 H.m I.PrivCoord I.PrivVal I.P_priv).eventProb
              (C a)) ∧
      postCutoffAbort s y ⊆ A_feas.biUnion Fail ∪
        (if (H.clock (s.val + 1)) ^ Freedman.aPar < H.lam then
          liftFlipEvent (spatialCountAlarmFlipEvent H.L H.m (s.val + 1)
            (Nat.ceil (I.sw.C_chi * (H.clock (s.val + 1)) ^ (-Freedman.chiPar))) y)
        else ∅)
  /-- Retained/omitted terminal split for the RUN's final family only. -/
  terminal_split :
    ∀ (ω : FullOmega H.L H.m I.PrivCoord I.PrivVal),
      (∀ x : Torus3D H.L, ω ∉ stagePendingEv H.J_clear x) →
      (∀ (s : Fin H.m) (y : Torus3D H.L), H.J_clear ≤ s.val → ω ∉ postCutoffAbort s y) →
      ∀ (n k₁ k₂ : ℕ), 1 ≤ n →
        (∀ j, j < k₁ → (c_ord_cut / (n : ℝ)) ^ (1 / (3 * Freedman.uPar)) < H.clock j) →
        (∀ j, j < k₂ → (c_clr_cut / (n : ℝ)) ^ (1 / (1 + Freedman.ehPar)) < H.clock j) →
        ∀ E ∈ Set.Ioo P.u P.v, E ∉ (repairedFinalCuts P H S0 I ω : Set ℝ) →
          ∃ T_ret T_omit : Finset (Torus3D H.L),
            (repairedFinalState P H S0 I ω E).terminalSet ⊆ T_ret ∪ T_omit ∧
            (∀ x₀ y : Torus3D H.L,
              (ResetGeom.torusL1Dist H.L x₀ y : ℝ) / 2 - (n : ℝ) / 4 ≤
                ResetGeom.collapsedDist H.L T_ret x₀ y) ∧
            (∀ v ∈ T_omit,
              (∃ j ∈ Finset.Ico k₁ (H.m + 1),
                1 ≤ j ∧ (H.clock j) ^ Freedman.aPar < H.lam ∧
                fullOmegaFlips ω ∈ ordInstallFlipEvent H.L H.m j
                  (Nat.ceil (I.sw.C_u * (H.clock j) ^ (-Freedman.uPar))) v) ∨
              (∃ j ∈ Finset.Ico k₂ (H.J_clear + 1), 1 ≤ j ∧
                (∃ y : Torus3D H.L,
                  (ResetGeom.torusL1Dist H.L v y : ℝ) ≤ C_clr_rad * (H.clock j) ^ (-4 : ℝ) ∧
                  (ω ∈ stagePendingEv (j - 1) y ∨
                    ∃ (s : Fin H.m), s.val + 1 = j ∧
                      (ω ∈ I.sw.ordNumFail s y ∨ ω ∈ I.ht.heatNumFail s y ∨
                        ((H.clock j) ^ Freedman.aPar < H.lam ∧
                          fullOmegaFlips ω ∈ spatialCountAlarmFlipEvent H.L H.m j
                            (Nat.ceil (I.sw.C_chi * (H.clock j) ^ (-Freedman.chiPar))) y))))))

/-- Global discard of the repaired bundle (same shape as `PendingGeometry.globalDiscardEvent`). -/
def RunGeometryContract.globalDiscard {P : ScaleParams} {H : HorizonConfig P}
    {S0 : Stage0StartData P H} {I : RepairedStageReplayInputs P H}
    (G : RunGeometryContract P H S0 I) : Finset (FullOmega H.L H.m I.PrivCoord I.PrivVal) :=
  (Finset.univ.biUnion fun x : Torus3D H.L => G.stagePendingEv H.J_clear x) ∪
    (((Finset.univ.filter fun s : Fin H.m => H.J_clear ≤ s.val) ×ˢ
      (Finset.univ : Finset (Torus3D H.L))).biUnion fun p => G.postCutoffAbort p.1 p.2)

/-- **The original endpoint field, proved for the run's own final family.** -/
theorem RunGeometryContract.endpoint_clean_and_terminal_split {P : ScaleParams}
    {H : HorizonConfig P} {S0 : Stage0StartData P H} {I : RepairedStageReplayInputs P H}
    (G : RunGeometryContract P H S0 I) (ω : FullOmega H.L H.m I.PrivCoord I.PrivVal)
    (hnoPend : ∀ x : Torus3D H.L, ω ∉ G.stagePendingEv H.J_clear x)
    (hnoAbort : ∀ (s : Fin H.m) (y : Torus3D H.L), H.J_clear ≤ s.val → ω ∉ G.postCutoffAbort s y) :
    (∀ E ∈ Set.Ioo P.u P.v, E ∉ (repairedFinalCuts P H S0 I ω : Set ℝ) →
      (repairedFinalState P H S0 I ω E).pendingSet = ∅) ∧
    (∀ (n k₁ k₂ : ℕ), 1 ≤ n →
        (∀ j, j < k₁ → (G.c_ord_cut / (n : ℝ)) ^ (1 / (3 * Freedman.uPar)) < H.clock j) →
        (∀ j, j < k₂ → (G.c_clr_cut / (n : ℝ)) ^ (1 / (1 + Freedman.ehPar)) < H.clock j) →
        ∀ E ∈ Set.Ioo P.u P.v, E ∉ (repairedFinalCuts P H S0 I ω : Set ℝ) →
          ∃ T_ret T_omit : Finset (Torus3D H.L),
            (repairedFinalState P H S0 I ω E).terminalSet ⊆ T_ret ∪ T_omit ∧
            (∀ x₀ y : Torus3D H.L,
              (ResetGeom.torusL1Dist H.L x₀ y : ℝ) / 2 - (n : ℝ) / 4 ≤
                ResetGeom.collapsedDist H.L T_ret x₀ y) ∧
            (∀ v ∈ T_omit,
              (∃ j ∈ Finset.Ico k₁ (H.m + 1),
                1 ≤ j ∧ (H.clock j) ^ Freedman.aPar < H.lam ∧
                fullOmegaFlips ω ∈ ordInstallFlipEvent H.L H.m j
                  (Nat.ceil (I.sw.C_u * (H.clock j) ^ (-Freedman.uPar))) v) ∨
              (∃ j ∈ Finset.Ico k₂ (H.J_clear + 1), 1 ≤ j ∧
                (∃ y : Torus3D H.L,
                  (ResetGeom.torusL1Dist H.L v y : ℝ) ≤ G.C_clr_rad * (H.clock j) ^ (-4 : ℝ) ∧
                  (ω ∈ G.stagePendingEv (j - 1) y ∨
                    ∃ (s : Fin H.m), s.val + 1 = j ∧
                      (ω ∈ I.sw.ordNumFail s y ∨ ω ∈ I.ht.heatNumFail s y ∨
                        ((H.clock j) ^ Freedman.aPar < H.lam ∧
                          fullOmegaFlips ω ∈ spatialCountAlarmFlipEvent H.L H.m j
                            (Nat.ceil (I.sw.C_chi * (H.clock j) ^ (-Freedman.chiPar))) y))))))) := by
  refine ⟨run_final_pending_empty P H S0 I ω
    (fun x hx => hnoPend x (G.runPending_sub H.J_clear le_rfl x hx))
    (fun s y hs hy => by
      obtain ⟨y', hy'⟩ := G.newPending_sub_abort s y ω hs hy
      exact hnoAbort s y' hs hy'), ?_⟩
  exact G.terminal_split ω hnoPend hnoAbort

/-- Faithfulness check: the repaired endpoint statement is about the run, so the all-pending
obstruction does not apply; in particular a non-discarded sample has a pending-free final
family which is legal. -/
theorem RunGeometryContract.final_legal_clean {P : ScaleParams} {H : HorizonConfig P}
    {S0 : Stage0StartData P H} {I : RepairedStageReplayInputs P H}
    (G : RunGeometryContract P H S0 I) (ω : FullOmega H.L H.m I.PrivCoord I.PrivVal)
    (hω : ω ∉ G.globalDiscard) {E : ℝ} (hE : E ∈ Set.Ioo P.u P.v)
    (hnc : E ∉ (repairedFinalCuts P H S0 I ω : Set ℝ)) :
    LegalStageBoundary P H (fullOmegaTrueSign ω) (repairedFinalState P H S0 I ω E) ∧
      (repairedFinalState P H S0 I ω E).pendingSet = ∅ := by
  have hnoPend : ∀ x : Torus3D H.L, ω ∉ G.stagePendingEv H.J_clear x := fun x hx =>
    hω (Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨x, Finset.mem_univ _, hx⟩))
  have hnoAbort : ∀ (s : Fin H.m) (y : Torus3D H.L), H.J_clear ≤ s.val →
      ω ∉ G.postCutoffAbort s y := fun s y hs hy =>
    hω (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
      ⟨(s, y), Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs⟩,
        Finset.mem_univ _⟩, hy⟩))
  exact ⟨(repairedFinal_legal P H S0 I ω hE hnc).2,
    (G.endpoint_clean_and_terminal_split ω hnoPend hnoAbort).1 E hE hnc⟩

/-! ## 5. Repaired uniform-in-horizon family -/

/-- **Repaired uniform family** (replaces `UniformStageReplayFamily`): repaired inputs plus a
run-tied geometry contract for every stage-0 datum, with uniform constants. -/
structure RepairedUniformStageReplayFamily (a b : ℝ) (ha : -6 < a) (hab : a ≤ b) (hb : b < 6) where
  q : ℝ
  hq_lo : 3 / 4 < q
  hq_lt1 : q < 1
  Nc : ℕ
  hNc : 1 ≤ Nc
  σ_exec : ℝ
  hσ_exec_pos : 0 < σ_exec
  C_ord_cut : ℝ
  C_heat_cut : ℝ
  c_fail : ℝ
  γ_fail : ℝ
  C_chi : ℝ
  C_u : ℝ
  C_exp : ℝ
  C_guard : ℝ
  C_clr_rad : ℝ
  c_ord_cut : ℝ
  c_clr_cut : ℝ
  hCord_nn : 0 ≤ C_ord_cut
  hCheat_nn : 0 ≤ C_heat_cut
  hcfail_pos : 0 < c_fail
  hγfail_pos : 0 < γ_fail
  hCchi_ge1 : 1 ≤ C_chi
  hCu_ge1 : 1 ≤ C_u
  hCexp_ge1 : 1 ≤ C_exp
  hCguard_ge1 : 1 ≤ C_guard
  hCclr_ge1 : 1 ≤ C_clr_rad
  hcord_pos : 0 < c_ord_cut
  hcclr_pos : 0 < c_clr_cut
  inputs : ∀ (σ : ℝ) (hσ0 : 0 < σ) (hσ_lt : σ < min σ_exec (stage0SigmaThresh a b))
    (H : HorizonConfig (mkMultiscaleScaleParams ha hab hb q hq_lo hq_lt1 Nc hNc σ hσ0
      (lt_of_lt_of_le hσ_lt (min_le_right _ _)))),
    RepairedStageReplayInputs (mkMultiscaleScaleParams ha hab hb q hq_lo hq_lt1 Nc hNc σ hσ0
      (lt_of_lt_of_le hσ_lt (min_le_right _ _))) H
  geometry : ∀ (σ : ℝ) (hσ0 : 0 < σ) (hσ_lt : σ < min σ_exec (stage0SigmaThresh a b))
    (H : HorizonConfig (mkMultiscaleScaleParams ha hab hb q hq_lo hq_lt1 Nc hNc σ hσ0
      (lt_of_lt_of_le hσ_lt (min_le_right _ _))))
    (S0 : Stage0StartData (mkMultiscaleScaleParams ha hab hb q hq_lo hq_lt1 Nc hNc σ hσ0
      (lt_of_lt_of_le hσ_lt (min_le_right _ _))) H),
    RunGeometryContract (mkMultiscaleScaleParams ha hab hb q hq_lo hq_lt1 Nc hNc σ hσ0
      (lt_of_lt_of_le hσ_lt (min_le_right _ _))) H S0 (inputs σ hσ0 hσ_lt H)
  hconsts : ∀ σ hσ0 hσ_lt H,
    let I := inputs σ hσ0 hσ_lt H
    I.sw.C_ord_cut ≤ C_ord_cut ∧
    I.ht.C_heat_cut ≤ C_heat_cut ∧
    c_fail ≤ I.sw.c_tile_fail ∧ γ_fail ≤ I.sw.γ_tile_fail ∧
    c_fail ≤ I.ht.c_heat_fail ∧ γ_fail ≤ I.ht.γ_heat_fail ∧
    I.sw.C_chi ≤ C_chi ∧ I.sw.C_u ≤ C_u
  hgeom_consts : ∀ σ hσ0 hσ_lt H S0,
    let G := geometry σ hσ0 hσ_lt H S0
    G.C_exp ≤ C_exp ∧ G.C_guard ≤ C_guard ∧ G.C_clr_rad ≤ C_clr_rad ∧
    G.c_ord_cut ≤ c_ord_cut ∧ G.c_clr_cut ≤ c_clr_cut

end

end Anderson3D.GapC
