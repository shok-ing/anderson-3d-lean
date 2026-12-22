import Anderson3D.DensFreeze

/-!
# Site densities: freezing on the finished run

For one horizon `z` and the finished run `fin3` (the run `repairedRun` of the assembled inputs):

* `fin_core_step` : `run_core_step` for `fin3`.
* `stRec`, `stRec_const`, `stRec_eq` : the stored record of a site at a stage boundary is constant on the
  cells of the cuts of this site and is the record of the run off the cuts of the run.
* `siteCuts_card` : the number of these cuts is bounded by the cut recursion of the replay graph.
* `fin_freeze` : freezing of the entries for the run, at every stage `n` and every energy off the cuts.
-/

namespace Anderson3D.Dens

open scoped BigOperators
open Set
open Anderson3D Anderson3D.StageState Anderson3D.Buf0 Anderson3D.Multiscale Anderson3D.GapC
open Anderson3D.Multiscale.MasterRepair3 (FamPred FamRegular FamAcc famRun famStep)
open Anderson3D.FullAssemblyRepaired (bandP)
open Anderson3D.FullAssemblyRepaired3
open Anderson3D.GapA.Exec Anderson3D.GapA.Sched Anderson3D.GapLoc Anderson3D.GapCGlue
open AndersonTools

noncomputable section

variable {a b : ℝ} {ha : -6 < a} {hab : a ≤ b} {hb : b < 6} {k : Consts3 ha hab hb}
  {z : Hz k} {T : StoredData z.I}

section Run

variable (L : LocalRow z T) (h1 : SoundRow z T) (h2 : RetryRow z T) (h3 : FirstNearRow z T)
  (h4 : JoinRow z T) (h5 : SecondNearRow z T)
  (G : SweepDagData z.P z.H (privSpace z.I) (privSite z.I) k.KS)
  (hmid : ∀ ω s x, midCuts (RL3 z T) ω s x ⊆ G.dagCuts ω (.prelimReset s x))

/-- The assembled inputs of the horizon. -/
abbrev in3 : RepairedStageReplayInputs z.P z.H :=
  (core3 L h1 h2 h3 h4 h5 G).inputs (ht3 L h1 h2 h3 h4 h5 G hmid)

/-- **The finished run** of the horizon. -/
abbrev fin3 (ω : z.Om) (n : ℕ) (hn : n ≤ z.H.m) : StageExecAcc z.P z.H (fullOmegaTrueSign ω) n :=
  repairedRun z.P z.H z.S0 (in3 L h1 h2 h3 h4 h5 G hmid) ω n hn

lemma fin3_eq (ω : z.Om) (n : ℕ) (hn : n ≤ z.H.m) :
    fin3 L h1 h2 h3 h4 h5 G hmid ω n hn = (run3 L h1 h2 h3 h4 h5 G ω n hn).toStageExecAcc :=
  (core3 L h1 h2 h3 h4 h5 G).run_eq_famRun (ht3 L h1 h2 h3 h4 h5 G hmid) ω n hn

/-- One stage of the finished run. -/
theorem fin_core_step (ω : z.Om) (n : ℕ) (hn : n + 1 ≤ z.H.m) {E : ℝ} (hE : E ∈ Ioo z.P.u z.P.v)
    (hc : E ∉ ((fin3 L h1 h2 h3 h4 h5 G hmid ω (n + 1) hn).cuts : Set ℝ)) {i : Torus3D z.H.L}
    (hk : (((fin3 L h1 h2 h3 h4 h5 G hmid ω (n + 1) hn).state E).site i).kind = .coupled) :
    (((fin3 L h1 h2 h3 h4 h5 G hmid ω n (Nat.le_of_succ_le hn)).state E).site i).kind = .coupled ∧
      ‖coreR (((fin3 L h1 h2 h3 h4 h5 G hmid ω (n + 1) hn).state E).site i).a
          (((fin3 L h1 h2 h3 h4 h5 G hmid ω (n + 1) hn).state E).site i).rExact -
        coreR (((fin3 L h1 h2 h3 h4 h5 G hmid ω n (Nat.le_of_succ_le hn)).state E).site i).a
          (((fin3 L h1 h2 h3 h4 h5 G hmid ω n (Nat.le_of_succ_le hn)).state E).site i).rExact‖ ≤
        stepBd z n := by
  rw [fin3_eq] at hc hk
  rw [fin3_eq, fin3_eq]
  exact run_core_step L h1 h2 h3 h4 h5 G ω n hn hE hc hk

variable (z T) in
/-- Stored record of the site `i` at the boundary of stage `n`. -/
def stRec (ω : z.Om) (n : ℕ) (E : ℝ) (i : Torus3D z.H.L) : SiteData :=
  ((runPair (RL3 z T) z.P.u z.P.v ω n).2 E i).site

variable (z T) in
/-- Cuts of the site `i` at the boundary of stage `n`. -/
def siteCuts (ω : z.Om) (n : ℕ) (i : Torus3D z.H.L) : Finset ℝ :=
  (runPair (RL3 z T) z.P.u z.P.v ω n).1 i

include L in
lemma stRec_const (ω : z.Om) (n : ℕ) (i : Torus3D z.H.L) {E₁ E₂ : ℝ}
    (h : Replay.sameCell (siteCuts z T ω n i) E₁ E₂) : stRec z T ω n E₁ i = stRec z T ω n E₂ i :=
  congrArg SRec.site (runPair_const ω (schedRunLocOK _ _ _ _ L.ok z.S0) n i E₁ E₂ h)

lemma stRec_eq (ω : z.Om) (n : ℕ) (hn : n ≤ z.H.m) {E : ℝ} (hE : E ∈ Ioo z.P.u z.P.v)
    (hc : E ∉ ((fin3 L h1 h2 h3 h4 h5 G hmid ω n hn).cuts : Set ℝ)) (i : Torus3D z.H.L) :
    let s := ((fin3 L h1 h2 h3 h4 h5 G hmid ω n hn).state E).site i
    s.kind = (stRec z T ω n E i).kind ∧ s.a = (stRec z T ω n E i).a ∧
      s.rStored = (stRec z T ω n E i).rStored := by
  rw [fin3_eq] at hc ⊢
  have h := (run3 L h1 h2 h3 h4 h5 G ω n hn).buf.2.rest.1.1 E hE hc i
  obtain ⟨g1, g2, -, g4, -⟩ := eraseExact_eq_iff.mp h
  exact ⟨g1, g2, g4⟩

include L hmid in
/-- The number of cells of the record of one site at the boundary of stage `n < m`. -/
lemma siteCuts_card (ω : z.Om) (s : Fin z.H.m) (i : Torus3D z.H.L)
    (hstep : ∀ v, Replay.cellCount (G.dagCuts ω v) ≤ G.dagBound v * Replay.cellCount
      (((stageReplayDAG z.H.L z.P.Nc z.H.m (replayStepRadius z.P z.H)).preds v).biUnion (G.dagCuts ω))) :
    (siteCuts z T ω s.val i).card ≤ Replay.treeBound
      (stageReplayDAG z.H.L z.P.Nc z.H.m (replayStepRadius z.P z.H)) G.dagBound (.prelimReset s i) := by
  have hD := schedRunLocOK (privFam z.I) (aPass3 k.Cin) k.B0 k.C₅ L.ok z.S0
  have e1 : siteCuts z T ω s.val i ⊆ midCuts (RL3 z T) ω s i :=
    (sweepPre_cuts_mono (hD.sweep s) z.P.u z.P.v ω (runPair (RL3 z T) z.P.u z.P.v ω s.val) (Nat.zero_le _)
      le_rfl i).trans (sweep_cuts_sub_mid hD ω s _ i)
  refine (Finset.card_le_card (e1.trans (hmid ω s i))).trans ((Nat.le_succ _).trans ?_)
  exact Replay.dag_cellCount_le_treeBound _ G.dagBound (G.dagCuts ω) hstep (.prelimReset s i)

/-- The installation mark of the finished run. -/
abbrev Mark3 (j : ℕ) (i : Torus3D z.H.L) (ω : z.Om) : Prop :=
  InstallMark z.P z.H z.S0 (in3 L h1 h2 h3 h4 h5 G hmid) (1 + 60 * (Freedman.BPar : ℝ)) j i ω

/-- **Freezing (6) on the finished run.** At an energy off the final cuts, with no pending site at the
endpoint, and for a site without installation mark after stage `n`: the site is active at the endpoint iff
its stored record of stage `n` is coupled, and its stored endpoint variable is the frozen one up to the sum of the
stage bounds. -/
theorem fin_freeze (hp : PrecSmall z.P z.H) (hord : ∀ s y, ordFail (RL3 z T) s y ⊆ G.ordNumFail s y)
    (ω : z.Om) {E : ℝ} (hE : E ∈ Ioo z.P.u z.P.v)
    (hnc : E ∉ ((fin3 L h1 h2 h3 h4 h5 G hmid ω z.H.m le_rfl).cuts : Set ℝ))
    (hpend : ((fin3 L h1 h2 h3 h4 h5 G hmid ω z.H.m le_rfl).state E).pendingSet = ∅)
    {n : ℕ} (hn : n ≤ z.H.m) {i : Torus3D z.H.L}
    (hmark : ∀ j, n < j → j ≤ z.H.m → ¬ Mark3 L h1 h2 h3 h4 h5 G hmid j i ω) :
    (i ∈ ((fin3 L h1 h2 h3 h4 h5 G hmid ω z.H.m le_rfl).state E).activeSet ↔
      (stRec z T ω n E i).kind = .coupled) ∧
    (i ∈ ((fin3 L h1 h2 h3 h4 h5 G hmid ω z.H.m le_rfl).state E).activeSet →
      ‖(((fin3 L h1 h2 h3 h4 h5 G hmid ω z.H.m le_rfl).state E).site i).rStored -
        frozenR z.P (finRep ω i) (stRec z T ω n E i)‖ ≤ freezeK z.P *
        ((∑ s ∈ Finset.Ico n z.H.m, stepBd z s) +
          8 * z.H.clock n ^ (5000 : ℕ) / (z.P.c_r ^ 2 * z.P.c_κ ^ 2))) := by
  have Pv := prov3 L h1 h2 h3 h4 h5 G hmid hord
  have hnc' : E ∉ ((fin3 L h1 h2 h3 h4 h5 G hmid ω n hn).cuts : Set ℝ) := fun hc =>
    hnc (run_cuts_mono (S0 := z.S0) (I := in3 L h1 h2 h3 h4 h5 G hmid) ω n hn z.H.m hn le_rfl hc)
  obtain ⟨g1, g2, g3⟩ := stRec_eq L h1 h2 h3 h4 h5 G hmid ω n hn hE hnc' i
  have key := freeze_of_step (S0 := z.S0) (I := in3 L h1 h2 h3 h4 h5 G hmid) (e := stepBd z) hp Pv.guard
    Pv.install Pv.rule.installSpecSmall
    (fun j _ _ => geoN5 z.H (by positivity : 0 ≤ 60 * (Freedman.BPar : ℝ)) j) ω hE (i := i)
    (fun n hn hc hk => fin_core_step L h1 h2 h3 h4 h5 G hmid ω n hn hE hc hk) hnc hpend hn hmark
  rw [← frozenR_congr z.P (finRep ω i) g1 g2 g3, ← g1]
  exact key

end Run

end

end Anderson3D.Dens
