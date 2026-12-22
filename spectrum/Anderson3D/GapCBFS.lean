import Anderson3D.GapCProvenance

/-!
# Part C: the pending-ancestry BFS (BFS paragraph) for the run

Deterministic derivation of `RunGeometryContract.pending_ancestry_bfs` for the run's own pending
event `runPendingEv` from two provenance properties of the operators:

* `SweepGuardProvenance I g` (Part A): a site pending after the stage-`(s+1)` sweep was pending at
  stage `s` within the guard radius `g (s+1)`, or has a birth leaf within `g (s+1)`;
* `CommitComponentProvenance I Rf D` (Part C commit): a site pending after the commit was pending
  after the sweep and either has a (heat-failure) birth leaf within `Rf (s+1)`, or lies in an
  oversized snapshot component, from which `1 + ⌊e^{ν z}⌋` post-sweep pending sites within `D (s+1)`
  can be explored;

plus four numerical inequalities on `g, D, Rf`.  The tracing lemma `run_pending_trace` follows a
pending site back through pending/guard ancestry to a birth after `r` or a pending site at `r`.
-/

namespace Anderson3D.GapC

open scoped BigOperators
open Anderson3D Anderson3D.StageState Anderson3D.Multiscale AndersonTools

noncomputable section

/-- Birth leaf at stage `s + 1` at site `y`: the disjunction of BFS clause (i). -/
def birthLeaf (P : ScaleParams) (H : HorizonConfig P) (I : RepairedStageReplayInputs P H)
    (s : Fin H.m) (y : Torus3D H.L) (ω : FullOmega H.L H.m I.PrivCoord I.PrivVal) : Prop :=
  ω ∈ I.sw.ordNumFail s y ∨ ω ∈ I.ht.heatNumFail s y ∨
    ((H.clock (s.val + 1)) ^ Freedman.aPar < H.lam ∧
      fullOmegaFlips ω ∈ spatialCountAlarmFlipEvent H.L H.m (s.val + 1)
        (Nat.ceil (I.sw.C_chi * (H.clock (s.val + 1)) ^ (-Freedman.chiPar))) y)

/-- **Required of Part A (guard provenance).** -/
def SweepGuardProvenance (P : ScaleParams) (H : HorizonConfig P)
    (I : RepairedStageReplayInputs P H) (g : ℕ → ℝ) : Prop :=
  ∀ (ω : FullOmega H.L H.m I.PrivCoord I.PrivVal) (s : Fin H.m) (st_in : ℝ → GlobalStageState H.L)
    (prevCuts : Finset ℝ) (hleg : ∀ E ∈ Set.Ioo P.u P.v, E ∉ (prevCuts : Set ℝ) →
      (st_in E).stage = s.val ∧ LegalStageBoundary P H (fullOmegaTrueSign ω) (st_in E))
    (E : ℝ) (y : Torus3D H.L), E ∈ Set.Ioo P.u P.v →
    E ∉ ((I.sw.runSweepReset ω s st_in prevCuts hleg).stageCuts : Set ℝ) →
    y ∈ ((I.sw.runSweepReset ω s st_in prevCuts hleg).nextState E).pendingSet →
    (∃ y' ∈ (st_in E).pendingSet, (ResetGeom.torusL1Dist H.L y y' : ℝ) ≤ g (s.val + 1)) ∨
    (∃ y'', (ResetGeom.torusL1Dist H.L y y'' : ℝ) ≤ g (s.val + 1) ∧ birthLeaf P H I s y'' ω)

/-- **Commit (snapshot-component) provenance** of Part C's own clearing operator. -/
def CommitComponentProvenance (P : ScaleParams) (H : HorizonConfig P)
    (I : RepairedStageReplayInputs P H) (Rf D : ℕ → ℝ) : Prop :=
  ∀ (ω : FullOmega H.L H.m I.PrivCoord I.PrivVal) (s : Fin H.m) (hclear : s.val + 1 ≤ H.J_clear)
    (pre : StageTransitionOutput P H (fullOmegaTrueSign ω) s.val) (E : ℝ) (x : Torus3D H.L),
    E ∈ Set.Ioo P.u P.v → E ∉ ((I.cm.runCommitReset ω s hclear pre).stageCuts : Set ℝ) →
    x ∈ ((I.cm.runCommitReset ω s hclear pre).nextState E).pendingSet →
    x ∈ (pre.nextState E).pendingSet ∧
    ((∃ y, (ResetGeom.torusL1Dist H.L x y : ℝ) ≤ Rf (s.val + 1) ∧ birthLeaf P H I s y ω) ∨
     ∃ X : Finset (Torus3D H.L),
       1 + Nat.floor (Real.exp (Freedman.nuPar * H.zClock (s.val + 1))) ≤ X.card ∧
       ∀ w ∈ X, (ResetGeom.torusL1Dist H.L x w : ℝ) ≤ D (s.val + 1) ∧
         w ∈ (pre.nextState E).pendingSet)

/-- The sweep output inside the run at stage `k → k + 1`. -/
def runSweepOut (P : ScaleParams) (H : HorizonConfig P) (S0 : Stage0StartData P H)
    (I : RepairedStageReplayInputs P H) (ω : FullOmega H.L H.m I.PrivCoord I.PrivVal)
    (k : ℕ) (hk : k + 1 ≤ H.m) : StageTransitionOutput P H (fullOmegaTrueSign ω) k :=
  I.sw.runSweepReset ω ⟨k, Nat.lt_of_succ_le hk⟩
    (repairedRun P H S0 I ω k (Nat.le_of_succ_le hk)).state
    (repairedRun P H S0 I ω k (Nat.le_of_succ_le hk)).cuts
    (repairedRun P H S0 I ω k (Nat.le_of_succ_le hk)).legal

section Trace

variable {P : ScaleParams} {H : HorizonConfig P} {S0 : Stage0StartData P H}
  {I : RepairedStageReplayInputs P H}

lemma runSweepOut_cuts_sub (ω : FullOmega H.L H.m I.PrivCoord I.PrivVal) (k : ℕ)
    (hk : k + 1 ≤ H.m) :
    (runSweepOut P H S0 I ω k hk).stageCuts ⊆ (repairedRun P H S0 I ω (k + 1) hk).cuts :=
  repairedStep_sweepCuts_subset P H I ω ⟨k, Nat.lt_of_succ_le hk⟩ _

lemma run_cuts_sub_sweep (ω : FullOmega H.L H.m I.PrivCoord I.PrivVal) (k : ℕ)
    (hk : k + 1 ≤ H.m) :
    (repairedRun P H S0 I ω k (Nat.le_of_succ_le hk)).cuts ⊆
      (runSweepOut P H S0 I ω k hk).stageCuts :=
  I.sw.cuts_mono ω ⟨k, Nat.lt_of_succ_le hk⟩ _ _ _

lemma run_succ_pending_sub_sweep {Rf D : ℕ → ℝ} (hP2 : CommitComponentProvenance P H I Rf D)
    (ω : FullOmega H.L H.m I.PrivCoord I.PrivVal) (k : ℕ) (hk : k + 1 ≤ H.m) {E : ℝ}
    (hE : E ∈ Set.Ioo P.u P.v) (hnc : E ∉ ((repairedRun P H S0 I ω (k + 1) hk).cuts : Set ℝ))
    {x : Torus3D H.L} (hx : x ∈ ((repairedRun P H S0 I ω (k + 1) hk).state E).pendingSet) :
    x ∈ ((runSweepOut P H S0 I ω k hk).nextState E).pendingSet := by
  change E ∉ ((repairedStep P H I ω ⟨k, Nat.lt_of_succ_le hk⟩
    (repairedRun P H S0 I ω k (Nat.le_of_succ_le hk))).stageCuts : Set ℝ) at hnc
  change x ∈ ((repairedStep P H I ω ⟨k, Nat.lt_of_succ_le hk⟩
    (repairedRun P H S0 I ω k (Nat.le_of_succ_le hk))).nextState E).pendingSet at hx
  unfold repairedStep at hnc hx
  split_ifs at hnc hx with h
  · exact (hP2 ω _ h _ E x hE hnc hx).1
  · exact hx

lemma run_cuts_mono (ω : FullOmega H.L H.m I.PrivCoord I.PrivVal) (r : ℕ) (hr : r ≤ H.m) :
    ∀ k, r ≤ k → ∀ hk : k ≤ H.m,
      (repairedRun P H S0 I ω r hr).cuts ⊆ (repairedRun P H S0 I ω k hk).cuts := by
  intro k hrk
  induction k, hrk using Nat.le_induction with
  | base => intro _; exact subset_refl _
  | succ k _ ih =>
    intro hk
    exact (ih (Nat.le_of_succ_le hk)).trans (repairedRun_cuts_succ P H S0 I ω k hk)

lemma run_zero_pending_empty (ω : FullOmega H.L H.m I.PrivCoord I.PrivVal) (h0 : 0 ≤ H.m)
    (E : ℝ) : ((repairedRun P H S0 I ω 0 h0).state E).pendingSet = ∅ := by
  refine Finset.eq_empty_of_forall_notMem fun x hx => ?_
  simp [repairedRun, stage0ExecAcc, initStageState, GlobalStageState.pendingSet] at hx

/-- **Tracing lemma.** A pending site at stage `k ≥ r` traces back to a birth leaf at a stage in
`(r, k]` or to a pending site at stage `r`, within the accumulated guard radius. -/
theorem run_pending_trace {g Rf D : ℕ → ℝ} (hg : ∀ i, 0 ≤ g i)
    (hP1 : SweepGuardProvenance P H I g) (hP2 : CommitComponentProvenance P H I Rf D)
    (ω : FullOmega H.L H.m I.PrivCoord I.PrivVal) {E : ℝ} (hE : E ∈ Set.Ioo P.u P.v)
    (r : ℕ) (hr : r ≤ H.m) :
    ∀ k, r ≤ k → ∀ hk : k ≤ H.m, E ∉ ((repairedRun P H S0 I ω k hk).cuts : Set ℝ) →
      ∀ y ∈ ((repairedRun P H S0 I ω k hk).state E).pendingSet,
        (∃ (s : Fin H.m) (y'' : Torus3D H.L), r < s.val + 1 ∧ s.val + 1 ≤ k ∧
          (ResetGeom.torusL1Dist H.L y y'' : ℝ) ≤ ∑ i ∈ Finset.Ioc r k, g i ∧
          birthLeaf P H I s y'' ω) ∨
        (∃ a ∈ ((repairedRun P H S0 I ω r hr).state E).pendingSet,
          (ResetGeom.torusL1Dist H.L y a : ℝ) ≤ ∑ i ∈ Finset.Ioc r k, g i) := by
  intro k hrk
  induction k, hrk using Nat.le_induction with
  | base =>
    intro _ _ y hy
    right
    exact ⟨y, hy, by simp [ResetGeom.torusL1Dist_self]⟩
  | succ k hrk ih =>
    intro hk hnc y hy
    have hy' := run_succ_pending_sub_sweep hP2 ω k hk hE hnc hy
    have hnc' : E ∉ ((runSweepOut P H S0 I ω k hk).stageCuts : Set ℝ) :=
      fun h => hnc (runSweepOut_cuts_sub ω k hk h)
    have hsum : ∑ i ∈ Finset.Ioc r (k + 1), g i = ∑ i ∈ Finset.Ioc r k, g i + g (k + 1) :=
      Finset.sum_Ioc_succ_top hrk g
    have hS0 : 0 ≤ ∑ i ∈ Finset.Ioc r k, g i := Finset.sum_nonneg fun i _ => hg i
    rcases hP1 ω ⟨k, Nat.lt_of_succ_le hk⟩ _ _ _ E y hE hnc' hy' with
      ⟨y', hy'mem, hdy⟩ | ⟨y'', hdy, hleaf⟩
    · have hnck : E ∉ ((repairedRun P H S0 I ω k (Nat.le_of_succ_le hk)).cuts : Set ℝ) :=
        fun h => hnc (repairedRun_cuts_succ P H S0 I ω k hk h)
      rcases ih (Nat.le_of_succ_le hk) hnck y' hy'mem with
        ⟨s, y'', h1, h2, h3, h4⟩ | ⟨a, ha, h3⟩
      · left
        refine ⟨s, y'', h1, by omega, ?_, h4⟩
        have ht : (ResetGeom.torusL1Dist H.L y y'' : ℝ) ≤
            ResetGeom.torusL1Dist H.L y y' + ResetGeom.torusL1Dist H.L y' y'' := by
          exact_mod_cast ResetGeom.torusL1Dist_triangle H.L y y' y''
        rw [hsum]; linarith
      · right
        refine ⟨a, ha, ?_⟩
        have ht : (ResetGeom.torusL1Dist H.L y a : ℝ) ≤
            ResetGeom.torusL1Dist H.L y y' + ResetGeom.torusL1Dist H.L y' a := by
          exact_mod_cast ResetGeom.torusL1Dist_triangle H.L y y' a
        rw [hsum]; linarith
    · left
      refine ⟨⟨k, Nat.lt_of_succ_le hk⟩, y'', by simp only; omega, le_rfl, ?_, hleaf⟩
      rw [hsum]; linarith

/-- Post-sweep form of the tracing lemma (one sweep step, then `run_pending_trace`). -/
theorem sweep_pending_trace {g Rf D : ℕ → ℝ} (hg : ∀ i, 0 ≤ g i)
    (hP1 : SweepGuardProvenance P H I g) (hP2 : CommitComponentProvenance P H I Rf D)
    (ω : FullOmega H.L H.m I.PrivCoord I.PrivVal) {E : ℝ} (hE : E ∈ Set.Ioo P.u P.v)
    (r : ℕ) (hr : r ≤ H.m) (k : ℕ) (hrk : r ≤ k) (hk : k + 1 ≤ H.m)
    (hnc : E ∉ ((runSweepOut P H S0 I ω k hk).stageCuts : Set ℝ))
    {w : Torus3D H.L} (hw : w ∈ ((runSweepOut P H S0 I ω k hk).nextState E).pendingSet) :
    (∃ (s : Fin H.m) (y'' : Torus3D H.L), r < s.val + 1 ∧ s.val + 1 ≤ k + 1 ∧
      (ResetGeom.torusL1Dist H.L w y'' : ℝ) ≤ ∑ i ∈ Finset.Ioc r (k + 1), g i ∧
      birthLeaf P H I s y'' ω) ∨
    (∃ a ∈ ((repairedRun P H S0 I ω r hr).state E).pendingSet,
      (ResetGeom.torusL1Dist H.L w a : ℝ) ≤ ∑ i ∈ Finset.Ioc r (k + 1), g i) := by
  have hsum : ∑ i ∈ Finset.Ioc r (k + 1), g i = ∑ i ∈ Finset.Ioc r k, g i + g (k + 1) :=
    Finset.sum_Ioc_succ_top hrk g
  have hS0 : 0 ≤ ∑ i ∈ Finset.Ioc r k, g i := Finset.sum_nonneg fun i _ => hg i
  rcases hP1 ω ⟨k, Nat.lt_of_succ_le hk⟩ _ _ _ E w hE hnc hw with
    ⟨y', hy'mem, hdy⟩ | ⟨y'', hdy, hleaf⟩
  · have hnck : E ∉ ((repairedRun P H S0 I ω k (Nat.le_of_succ_le hk)).cuts : Set ℝ) :=
      fun h => hnc (run_cuts_sub_sweep ω k hk h)
    rcases run_pending_trace hg hP1 hP2 ω hE r hr k hrk (Nat.le_of_succ_le hk) hnck y' hy'mem with
      ⟨s, y'', h1, h2, h3, h4⟩ | ⟨a, ha, h3⟩
    · left
      refine ⟨s, y'', h1, by omega, ?_, h4⟩
      have ht : (ResetGeom.torusL1Dist H.L w y'' : ℝ) ≤
          ResetGeom.torusL1Dist H.L w y' + ResetGeom.torusL1Dist H.L y' y'' := by
        exact_mod_cast ResetGeom.torusL1Dist_triangle H.L w y' y''
      rw [hsum]; linarith
    · right
      refine ⟨a, ha, ?_⟩
      have ht : (ResetGeom.torusL1Dist H.L w a : ℝ) ≤
          ResetGeom.torusL1Dist H.L w y' + ResetGeom.torusL1Dist H.L y' a := by
        exact_mod_cast ResetGeom.torusL1Dist_triangle H.L w y' a
      rw [hsum]; linarith
  · left
    refine ⟨⟨k, Nat.lt_of_succ_le hk⟩, y'', by simp only; omega, le_rfl, ?_, hleaf⟩
    rw [hsum]; linarith

end Trace

/-- **Pending-ancestry BFS for the run** (the `pending_ancestry_bfs` field of
`RunGeometryContract` with `stagePendingEv := runPendingEv`), from guard/commit provenance and
four numerical inequalities. -/
theorem run_pending_ancestry_bfs (P : ScaleParams) (H : HorizonConfig P)
    (S0 : Stage0StartData P H) (I : RepairedStageReplayInputs P H)
    {g Rf D : ℕ → ℝ} (hg : ∀ i, 0 ≤ g i)
    (hP1 : SweepGuardProvenance P H I g) (hP2 : CommitComponentProvenance P H I Rf D)
    {C_exp C_guard : ℝ}
    (hN1 : ∀ j, 1 ≤ j → j ≤ H.J_clear →
      ∑ i ∈ Finset.Ioc 0 j, g i ≤ C_guard * Real.exp (Freedman.uPar * H.zClock j))
    (hN2 : ∀ j, 1 ≤ j → j ≤ H.J_clear →
      D j + ∑ i ∈ Finset.Ioc 0 j, g i ≤ (H.clock j) ^ (-Freedman.K0Par) / 2)
    (hN3 : ∀ j, 1 ≤ j → j ≤ H.J_clear →
      D j ≤ C_exp * Real.exp ((8 + Freedman.nuPar) * H.zClock j))
    (hN4 : ∀ j, 1 ≤ j → j ≤ H.J_clear → Rf j ≤ (H.clock j) ^ (-Freedman.K0Par) / 2) :
    ∀ {j r : ℕ}, 1 ≤ j → j ≤ H.J_clear → r < j →
    ∀ (x : Torus3D H.L) (ω : FullOmega H.L H.m I.PrivCoord I.PrivVal),
    ω ∈ runPendingEv P H S0 I j x →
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
        ω ∈ runPendingEv P H S0 I r (anc w))) := by
  intro j r hj1 hjJ hrj x ω hω
  have hJm := StageTrans.J_clear_lt_m P H
  obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
  have hk : k + 1 ≤ H.m := by omega
  have hrk : r ≤ k := by omega
  have hr : r ≤ H.m := by omega
  obtain ⟨E, hE, hnc0, hx0⟩ := (mem_runPendingEv hk).mp hω
  have hclear : (⟨k, Nat.lt_of_succ_le hk⟩ : Fin H.m).val + 1 ≤ H.J_clear := hjJ
  have hstep : repairedStep P H I ω ⟨k, Nat.lt_of_succ_le hk⟩
      (repairedRun P H S0 I ω k (Nat.le_of_succ_le hk)) =
      I.cm.runCommitReset ω ⟨k, Nat.lt_of_succ_le hk⟩ hclear (runSweepOut P H S0 I ω k hk) := by
    unfold repairedStep
    exact dite_eq_left hclear
  have hnc : E ∉ ((I.cm.runCommitReset ω ⟨k, Nat.lt_of_succ_le hk⟩ hclear
      (runSweepOut P H S0 I ω k hk)).stageCuts : Set ℝ) := by
    rw [← hstep]; exact hnc0
  have hx : x ∈ ((I.cm.runCommitReset ω ⟨k, Nat.lt_of_succ_le hk⟩ hclear
      (runSweepOut P H S0 I ω k hk)).nextState E).pendingSet := by
    rw [← hstep]; exact hx0
  obtain ⟨_, hcase⟩ := hP2 ω _ hclear _ E x hE hnc hx
  have hnc_sw : E ∉ ((runSweepOut P H S0 I ω k hk).stageCuts : Set ℝ) :=
    fun h => hnc (I.cm.commitCuts_mono _ _ _ _ h)
  have hsub : ∑ i ∈ Finset.Ioc r (k + 1), g i ≤ ∑ i ∈ Finset.Ioc 0 (k + 1), g i :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ioc_subset_Ioc_left (Nat.zero_le r))
      (fun i _ _ => hg i)
  rcases hcase with ⟨y, hdy, hleaf⟩ | ⟨X, hXcard, hX⟩
  · left
    exact ⟨⟨k, Nat.lt_of_succ_le hk⟩, y, by simp only; omega, le_rfl,
      hdy.trans (hN4 _ hj1 hjJ), hleaf⟩
  · by_cases hall : ∀ w ∈ X, ∃ a ∈ ((repairedRun P H S0 I ω r hr).state E).pendingSet,
        (ResetGeom.torusL1Dist H.L w a : ℝ) ≤ ∑ i ∈ Finset.Ioc r (k + 1), g i
    · rcases Nat.eq_zero_or_pos r with hr0 | hr0
      · exfalso
        have hXne : X.Nonempty := Finset.card_pos.mp (by omega)
        obtain ⟨w, hw⟩ := hXne
        obtain ⟨a, ha, _⟩ := hall w hw
        subst hr0
        rw [run_zero_pending_empty ω hr E] at ha
        exact Finset.notMem_empty a ha
      · right
        classical
        refine ⟨hr0, X, fun w => if hw : w ∈ X then Classical.choose (hall w hw) else w,
          hXcard, fun w hw => (hX w hw).1.trans (hN3 _ hj1 hjJ), fun w hw => ?_⟩
        have hspec := Classical.choose_spec (hall w hw)
        simp only [hw, ↓reduceDIte]
        refine ⟨hspec.2.trans (hsub.trans (le_trans (by linarith [hN2 _ hj1 hjJ,
          (hN1 _ hj1 hjJ)]) (hN1 _ hj1 hjJ))), ?_⟩
        refine (mem_runPendingEv hr).mpr ⟨E, hE, fun h => hnc0 ?_, hspec.1⟩
        exact run_cuts_mono ω r hr (k + 1) (by omega) hk h
    · obtain ⟨w, hwX, hw⟩ : ∃ w ∈ X, ¬ ∃ a ∈ ((repairedRun P H S0 I ω r hr).state E).pendingSet,
          (ResetGeom.torusL1Dist H.L w a : ℝ) ≤ ∑ i ∈ Finset.Ioc r (k + 1), g i := by
        by_contra hcon
        exact hall fun w hw => by_contra fun h => hcon ⟨w, hw, h⟩
      rcases sweep_pending_trace hg hP1 hP2 ω hE r hr k hrk hk hnc_sw (hX w hwX).2 with
        ⟨s, y'', h1, h2, h3, h4⟩ | hanc
      · left
        refine ⟨s, y'', h1, h2, ?_, h4⟩
        have ht : (ResetGeom.torusL1Dist H.L x y'' : ℝ) ≤
            ResetGeom.torusL1Dist H.L x w + ResetGeom.torusL1Dist H.L w y'' := by
          exact_mod_cast ResetGeom.torusL1Dist_triangle H.L x w y''
        have hxw := (hX w hwX).1
        linarith [hN2 _ hj1 hjJ]
      · exact absurd hanc hw

end

end Anderson3D.GapC
