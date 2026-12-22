import Anderson3D.GapCGeoBirth

/-!
# Part C geometry: BFS and terminal split from the weaker provenance

The ancestry BFS, the terminal split and the geometry contract from `RunSweepBirthProvenance`,
`RunCommitLeafProvenance` and `RunCommitInstallSpecSmall` (`GapCGeoBirth.lean`).

In the tracing lemma a leaf costs one radius `Rf ≥ gL` per line, not one per stage; it is added in
`N2`. Ancestors are reached through guards only, so `C_guard` is unchanged. In the terminal split an
installed site is near an eligible component, which excludes the third case of (P1), so `C_clr_rad`
is unchanged. The clock threshold `geoClockNum` is unchanged too (`geoN2F`): the exponents `8 + ν`
and `K0 = 12` leave more than two powers of the clock.
-/

namespace Anderson3D.GapC

open scoped BigOperators
open Anderson3D Anderson3D.StageState Anderson3D.Multiscale AndersonTools

noncomputable section

variable {P : ScaleParams} {H : HorizonConfig P} {S0 : Stage0StartData P H}
  {I : RepairedStageReplayInputs P H}

/-! ## 1. Tracing -/

/-- One run step backwards: a pending site was pending after the sweep, or has a leaf within `Rf`. -/
lemma run_succ_pending_cases {Rf D : ℕ → ℝ} (hP2 : RunCommitLeafProvenance P H S0 I Rf D)
    (ω : FullOmega H.L H.m I.PrivCoord I.PrivVal) (k : ℕ) (hk : k + 1 ≤ H.m) {E : ℝ}
    (hE : E ∈ Set.Ioo P.u P.v) (hnc : E ∉ ((repairedRun P H S0 I ω (k + 1) hk).cuts : Set ℝ))
    {x : Torus3D H.L} (hx : x ∈ ((repairedRun P H S0 I ω (k + 1) hk).state E).pendingSet) :
    x ∈ ((runSweepOut P H S0 I ω k hk).nextState E).pendingSet ∨
      ∃ y, (ResetGeom.torusL1Dist H.L x y : ℝ) ≤ Rf (k + 1) ∧
        birthLeaf P H I ⟨k, Nat.lt_of_succ_le hk⟩ y ω := by
  change E ∉ ((repairedStep P H I ω ⟨k, Nat.lt_of_succ_le hk⟩
    (repairedRun P H S0 I ω k (Nat.le_of_succ_le hk))).stageCuts : Set ℝ) at hnc
  change x ∈ ((repairedStep P H I ω ⟨k, Nat.lt_of_succ_le hk⟩
    (repairedRun P H S0 I ω k (Nat.le_of_succ_le hk))).nextState E).pendingSet at hx
  unfold repairedStep at hnc hx
  split_ifs at hnc hx with h
  · rcases hP2 ω k hk h E x hE hnc hx with h1 | h1
    · exact Or.inr h1
    · exact Or.inl h1.1
  · exact Or.inl hx

/-- One sweep step of the tracing argument. -/
lemma sweep_trace_step {g gL Rf : ℕ → ℝ} {Rc : ℕ → ℕ} (hg : ∀ i, 0 ≤ g i) (hRf0 : ∀ i, 0 ≤ Rf i)
    (hRf : Monotone Rf) (hgL : ∀ i, gL i ≤ Rf i)
    (hP1 : RunSweepBirthProvenance P H S0 I g gL Rc)
    (ω : FullOmega H.L H.m I.PrivCoord I.PrivVal) {E : ℝ} (hE : E ∈ Set.Ioo P.u P.v)
    (r : ℕ) (hr : r ≤ H.m) (k : ℕ) (hrk : r ≤ k) (hk : k + 1 ≤ H.m)
    (hnc : E ∉ ((runSweepOut P H S0 I ω k hk).stageCuts : Set ℝ))
    (ih : ∀ y ∈ ((repairedRun P H S0 I ω k (Nat.le_of_succ_le hk)).state E).pendingSet,
        (∃ (s : Fin H.m) (y'' : Torus3D H.L), r < s.val + 1 ∧ s.val + 1 ≤ k ∧
          (ResetGeom.torusL1Dist H.L y y'' : ℝ) ≤ ∑ i ∈ Finset.Ioc r k, g i + Rf k ∧
          birthLeaf P H I s y'' ω) ∨
        (∃ a ∈ ((repairedRun P H S0 I ω r hr).state E).pendingSet,
          (ResetGeom.torusL1Dist H.L y a : ℝ) ≤ ∑ i ∈ Finset.Ioc r k, g i))
    {w : Torus3D H.L} (hw : w ∈ ((runSweepOut P H S0 I ω k hk).nextState E).pendingSet) :
    (∃ (s : Fin H.m) (y'' : Torus3D H.L), r < s.val + 1 ∧ s.val + 1 ≤ k + 1 ∧
      (ResetGeom.torusL1Dist H.L w y'' : ℝ) ≤ ∑ i ∈ Finset.Ioc r (k + 1), g i + Rf (k + 1) ∧
      birthLeaf P H I s y'' ω) ∨
    (∃ a ∈ ((repairedRun P H S0 I ω r hr).state E).pendingSet,
      (ResetGeom.torusL1Dist H.L w a : ℝ) ≤ ∑ i ∈ Finset.Ioc r (k + 1), g i) := by
  have hsum : ∑ i ∈ Finset.Ioc r (k + 1), g i = ∑ i ∈ Finset.Ioc r k, g i + g (k + 1) :=
    Finset.sum_Ioc_succ_top hrk g
  have hS0 : 0 ≤ ∑ i ∈ Finset.Ioc r k, g i := Finset.sum_nonneg fun i _ => hg i
  have hg1 := hg (k + 1)
  have hR1 := hRf0 (k + 1)
  have hR2 := hRf (Nat.le_succ k)
  have hR3 := hgL (k + 1)
  rcases hP1 ω k hk E w hE hnc hw with
    ⟨y', hy'mem, hdy⟩ | ⟨y'', hdy, hleaf⟩ | ⟨⟨y'', hdy, hleaf⟩, _⟩
  · rcases ih y' hy'mem with ⟨s, y'', h1, h2, h3, h4⟩ | ⟨a, ha, h3⟩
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
  · left
    refine ⟨⟨k, Nat.lt_of_succ_le hk⟩, y'', by simp only; omega, le_rfl, ?_, hleaf⟩
    rw [hsum]; linarith

/-- **Tracing lemma.** A pending site at stage `k ≥ r` traces back to a birth leaf at a stage in
`(r, k]`, within the accumulated guard radius plus `Rf k`, or to a pending site at stage `r`, within
the accumulated guard radius. -/
theorem run_pending_trace_leaf {g gL Rf D : ℕ → ℝ} {Rc : ℕ → ℕ} (hg : ∀ i, 0 ≤ g i)
    (hRf0 : ∀ i, 0 ≤ Rf i) (hRf : Monotone Rf) (hgL : ∀ i, gL i ≤ Rf i)
    (hP1 : RunSweepBirthProvenance P H S0 I g gL Rc)
    (hP2 : RunCommitLeafProvenance P H S0 I Rf D)
    (ω : FullOmega H.L H.m I.PrivCoord I.PrivVal) {E : ℝ} (hE : E ∈ Set.Ioo P.u P.v)
    (r : ℕ) (hr : r ≤ H.m) :
    ∀ k, r ≤ k → ∀ hk : k ≤ H.m, E ∉ ((repairedRun P H S0 I ω k hk).cuts : Set ℝ) →
      ∀ y ∈ ((repairedRun P H S0 I ω k hk).state E).pendingSet,
        (∃ (s : Fin H.m) (y'' : Torus3D H.L), r < s.val + 1 ∧ s.val + 1 ≤ k ∧
          (ResetGeom.torusL1Dist H.L y y'' : ℝ) ≤ ∑ i ∈ Finset.Ioc r k, g i + Rf k ∧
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
    rcases run_succ_pending_cases hP2 ω k hk hE hnc hy with hy' | ⟨y'', hdy, hleaf⟩
    · exact sweep_trace_step hg hRf0 hRf hgL hP1 ω hE r hr k hrk hk
        (fun h => hnc (runSweepOut_cuts_sub ω k hk h))
        (ih (Nat.le_of_succ_le hk) fun h => hnc (repairedRun_cuts_succ P H S0 I ω k hk h)) hy'
    · left
      have hS : 0 ≤ ∑ i ∈ Finset.Ioc r (k + 1), g i := Finset.sum_nonneg fun i _ => hg i
      exact ⟨⟨k, Nat.lt_of_succ_le hk⟩, y'', by simp only; omega, le_rfl, by linarith, hleaf⟩

/-! ## 2. The ancestry BFS -/

/-- **Pending-ancestry BFS for the run** from the weaker provenance. -/
theorem run_pending_ancestry_bfs_leaf (P : ScaleParams) (H : HorizonConfig P)
    (S0 : Stage0StartData P H) (I : RepairedStageReplayInputs P H)
    {g gL Rf D : ℕ → ℝ} {Rc : ℕ → ℕ} (hg : ∀ i, 0 ≤ g i) (hRf0 : ∀ i, 0 ≤ Rf i)
    (hRf : Monotone Rf) (hgL : ∀ i, gL i ≤ Rf i) (hD0 : ∀ i, 0 ≤ D i)
    (hP1 : RunSweepBirthProvenance P H S0 I g gL Rc) (hP2 : RunCommitLeafProvenance P H S0 I Rf D)
    {C_exp C_guard : ℝ}
    (hN1 : ∀ j, 1 ≤ j → j ≤ H.J_clear →
      ∑ i ∈ Finset.Ioc 0 j, g i ≤ C_guard * Real.exp (Freedman.uPar * H.zClock j))
    (hN2 : ∀ j, 1 ≤ j → j ≤ H.J_clear →
      D j + Rf j + ∑ i ∈ Finset.Ioc 0 j, g i ≤ (H.clock j) ^ (-Freedman.K0Par) / 2)
    (hN3 : ∀ j, 1 ≤ j → j ≤ H.J_clear →
      D j ≤ C_exp * Real.exp ((8 + Freedman.nuPar) * H.zClock j)) :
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
  have hnc_sw : E ∉ ((runSweepOut P H S0 I ω k hk).stageCuts : Set ℝ) :=
    fun h => hnc (I.cm.commitCuts_mono _ _ _ _ h)
  have hsub : ∑ i ∈ Finset.Ioc r (k + 1), g i ≤ ∑ i ∈ Finset.Ioc 0 (k + 1), g i :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ioc_subset_Ioc_left (Nat.zero_le r))
      (fun i _ _ => hg i)
  have hS0 : 0 ≤ ∑ i ∈ Finset.Ioc 0 (k + 1), g i := Finset.sum_nonneg fun i _ => hg i
  have hnum := hN2 _ hj1 hjJ
  rcases hP2 ω k hk hclear E x hE hnc hx with ⟨y, hdy, hleaf⟩ | ⟨_, X, hXcard, hX⟩
  · left
    exact ⟨⟨k, Nat.lt_of_succ_le hk⟩, y, by simp only; omega, le_rfl,
      by linarith [hD0 (k + 1)], hleaf⟩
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
        refine ⟨hspec.2.trans (hsub.trans (hN1 _ hj1 hjJ)), ?_⟩
        refine (mem_runPendingEv hr).mpr ⟨E, hE, fun h => hnc0 ?_, hspec.1⟩
        exact run_cuts_mono ω r hr (k + 1) (by omega) hk h
    · obtain ⟨w, hwX, hw⟩ : ∃ w ∈ X, ¬ ∃ a ∈ ((repairedRun P H S0 I ω r hr).state E).pendingSet,
          (ResetGeom.torusL1Dist H.L w a : ℝ) ≤ ∑ i ∈ Finset.Ioc r (k + 1), g i := by
        by_contra hcon
        exact hall fun w hw => by_contra fun h => hcon ⟨w, hw, h⟩
      have hnck : E ∉ ((repairedRun P H S0 I ω k (Nat.le_of_succ_le hk)).cuts : Set ℝ) :=
        fun h => hnc_sw (run_cuts_sub_sweep ω k hk h)
      rcases sweep_trace_step hg hRf0 hRf hgL hP1 ω hE r hr k hrk hk hnc_sw
          (run_pending_trace_leaf hg hRf0 hRf hgL hP1 hP2 ω hE r hr k hrk (Nat.le_of_succ_le hk)
            hnck)
          (hX w hwX).2 with ⟨s, y'', h1, h2, h3, h4⟩ | hanc
      · left
        refine ⟨s, y'', h1, h2, ?_, h4⟩
        have ht : (ResetGeom.torusL1Dist H.L x y'' : ℝ) ≤
            ResetGeom.torusL1Dist H.L x w + ResetGeom.torusL1Dist H.L w y'' := by
          exact_mod_cast ResetGeom.torusL1Dist_triangle H.L x w y''
        have hxw := (hX w hwX).1
        linarith
      · exact absurd hanc hw

/-- A pending site appearing from a clean state has a birth leaf at that stage. -/
theorem runFreshPendingEv_birthLeaf_leaf {g gL Rf D : ℕ → ℝ} {Rc : ℕ → ℕ}
    (hP1 : RunSweepBirthProvenance P H S0 I g gL Rc) (hP2 : RunCommitLeafProvenance P H S0 I Rf D)
    (s : Fin H.m) (y : Torus3D H.L) (ω : FullOmega H.L H.m I.PrivCoord I.PrivVal)
    (hω : ω ∈ runFreshPendingEv P H S0 I s y) : ∃ y'', birthLeaf P H I s y'' ω := by
  obtain ⟨E, hE, hnc, hy, hempty⟩ := mem_runFreshPendingEv.mp hω
  have hk : s.val + 1 ≤ H.m := s.isLt
  rcases run_succ_pending_cases hP2 ω s.val hk hE hnc hy with hy' | ⟨y'', _, hleaf⟩
  · have hnc' : E ∉ ((runSweepOut P H S0 I ω s.val hk).stageCuts : Set ℝ) :=
      fun h => hnc (runSweepOut_cuts_sub ω s.val hk h)
    rcases hP1 ω s.val hk E y hE hnc' hy' with
      ⟨y', hy'mem, _⟩ | ⟨y'', _, hleaf⟩ | ⟨⟨y'', _, hleaf⟩, _⟩
    · exfalso
      have hmem : y' ∈ ((repairedRun P H S0 I ω s.val s.isLt.le).state E).pendingSet := hy'mem
      rw [hempty] at hmem
      exact Finset.notMem_empty y' hmem
    · exact ⟨y'', hleaf⟩
    · exact ⟨y'', hleaf⟩
  · exact ⟨y'', hleaf⟩

/-! ## 3. The terminal split -/

/-- **Terminal split for the run** from the weaker (P1) and the small form of (T2). -/
theorem terminal_split_of_birth {g gL R4 : ℕ → ℝ} {Rc : ℕ → ℕ} {C_clr_rad c_ord_cut c_clr_cut : ℝ}
    (hP1 : RunSweepBirthProvenance P H S0 I g gL Rc)
    (hT1 : RunSweepInstallProvenance P H S0 I) (hT2 : RunCommitInstallSpecSmall P H S0 I R4 Rc)
    (hN5 : ∀ j, 1 ≤ j → j ≤ H.J_clear → R4 j + g j ≤ C_clr_rad * (H.clock j) ^ (-4 : ℝ))
    (hmet : EarlyTerminalMetric P H S0 I c_ord_cut c_clr_cut)
    (ω : FullOmega H.L H.m I.PrivCoord I.PrivVal)
    (hnoPend : ∀ x : Torus3D H.L, ω ∉ runPendingEv P H S0 I H.J_clear x)
    (n k₁ k₂ : ℕ) (hn : 1 ≤ n)
    (hk₁ : ∀ j, j < k₁ → (c_ord_cut / (n : ℝ)) ^ (1 / (3 * Freedman.uPar)) < H.clock j)
    (hk₂ : ∀ j, j < k₂ → (c_clr_cut / (n : ℝ)) ^ (1 / (1 + Freedman.ehPar)) < H.clock j)
    (E : ℝ) (hE : E ∈ Set.Ioo P.u P.v) (hnc : E ∉ (repairedFinalCuts P H S0 I ω : Set ℝ)) :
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
            (ω ∈ runPendingEv P H S0 I (j - 1) y ∨
              ∃ (s : Fin H.m), s.val + 1 = j ∧
                (ω ∈ I.sw.ordNumFail s y ∨ ω ∈ I.ht.heatNumFail s y ∨
                  ((H.clock j) ^ Freedman.aPar < H.lam ∧
                    fullOmegaFlips ω ∈ spatialCountAlarmFlipEvent H.L H.m j
                      (Nat.ceil (I.sw.C_chi * (H.clock j) ^ (-Freedman.chiPar))) y)))))) := by
  classical
  refine ⟨retainedTerminals P H S0 I ω E k₁ k₂, omittedTerminals P H S0 I ω E k₁ k₂, ?_,
    hmet ω hnoPend n k₁ k₂ hn hk₁ hk₂ E hE hnc, ?_⟩
  · intro v hv
    by_cases hlate : lateOrdInstalled P H S0 I ω E k₁ v ∨ lateClrInstalled P H S0 I ω E k₂ v
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hv, hlate⟩)
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hv, hlate⟩)
  · intro v hv
    obtain ⟨_, hlate⟩ := Finset.mem_filter.mp hv
    rcases hlate with ⟨k, hk, hk1, hvnot, hvin⟩ | ⟨k, hk, hk2, hkJ, hvnot, hvin⟩
    · left
      have hnck1 : E ∉ ((repairedRun P H S0 I ω (k + 1) hk).cuts : Set ℝ) :=
        fun h => hnc (final_cuts_sub (k + 1) hk h)
      have hnc_sw : E ∉ ((runSweepOut P H S0 I ω k hk).stageCuts : Set ℝ) :=
        fun h => hnck1 (runSweepOut_cuts_sub ω k hk h)
      obtain ⟨hlam, hflip⟩ := hT1 ω k hk E v hE hnc_sw hvin hvnot
      exact ⟨k + 1, Finset.mem_Ico.mpr ⟨hk1, by omega⟩, by omega, hlam, hflip⟩
    · right
      have hclear : (⟨k, Nat.lt_of_succ_le hk⟩ : Fin H.m).val + 1 ≤ H.J_clear := hkJ
      have hstep : repairedStep P H I ω ⟨k, Nat.lt_of_succ_le hk⟩
          (repairedRun P H S0 I ω k (Nat.le_of_succ_le hk)) =
          I.cm.runCommitReset ω ⟨k, Nat.lt_of_succ_le hk⟩ hclear (runSweepOut P H S0 I ω k hk) := by
        unfold repairedStep
        exact dite_eq_left hclear
      have hnck1 : E ∉ ((repairedRun P H S0 I ω (k + 1) hk).cuts : Set ℝ) :=
        fun h => hnc (final_cuts_sub (k + 1) hk h)
      have hnc_cm : E ∉ ((I.cm.runCommitReset ω ⟨k, Nat.lt_of_succ_le hk⟩ hclear
          (runSweepOut P H S0 I ω k hk)).stageCuts : Set ℝ) := by
        rw [← hstep]; exact hnck1
      have hvin' : v ∈ ((I.cm.runCommitReset ω ⟨k, Nat.lt_of_succ_le hk⟩ hclear
          (runSweepOut P H S0 I ω k hk)).nextState E).terminalSet := by
        rw [← hstep]; exact hvin
      obtain ⟨y', hy'pend, hdy', hsmall⟩ := hT2 ω k hk hclear E v hE hnc_cm hvin' hvnot
      have hnc_sw : E ∉ ((runSweepOut P H S0 I ω k hk).stageCuts : Set ℝ) :=
        fun h => hnc_cm (I.cm.commitCuts_mono _ _ _ _ h)
      have hN := hN5 (k + 1) (by omega) hkJ
      refine ⟨k + 1, Finset.mem_Ico.mpr ⟨hk2, by omega⟩, by omega, ?_⟩
      rcases hP1 ω k hk E y' hE hnc_sw hy'pend with
        ⟨y'', hy''pend, hdy''⟩ | ⟨y'', hdy'', hleaf⟩ | ⟨_, hbig⟩
      · refine ⟨y'', ?_, Or.inl ?_⟩
        · have ht : (ResetGeom.torusL1Dist H.L v y'' : ℝ) ≤
              ResetGeom.torusL1Dist H.L v y' + ResetGeom.torusL1Dist H.L y' y'' := by
            exact_mod_cast ResetGeom.torusL1Dist_triangle H.L v y' y''
          linarith
        · have hkm : k ≤ H.m := Nat.le_of_succ_le hk
          refine (mem_runPendingEv (j := k + 1 - 1) (by omega)).mpr ⟨E, hE, ?_, ?_⟩
          · intro h
            exact hnc (final_cuts_sub k hkm h)
          · exact hy''pend
      · refine ⟨y'', ?_, Or.inr ⟨⟨k, Nat.lt_of_succ_le hk⟩, rfl, hleaf⟩⟩
        have ht : (ResetGeom.torusL1Dist H.L v y'' : ℝ) ≤
            ResetGeom.torusL1Dist H.L v y' + ResetGeom.torusL1Dist H.L y' y'' := by
          exact_mod_cast ResetGeom.torusL1Dist_triangle H.L v y' y''
        linarith
      · exact absurd hbig (not_lt.mpr hsmall)

/-! ## 4. The contract -/

/-- **Full assembly of the run-tied geometry contract** from the weaker provenance. Compared with
`RunGeometryContract.ofProvenanceFull_R`, `N4` is contained in `N2`. -/
def RunGeometryContract.ofLeafProvenance (P : ScaleParams) (H : HorizonConfig P)
    (S0 : Stage0StartData P H) (I : RepairedStageReplayInputs P H)
    {g gL Rf D R4 : ℕ → ℝ} {Rc : ℕ → ℕ} (hg : ∀ i, 0 ≤ g i) (hRf0 : ∀ i, 0 ≤ Rf i)
    (hRf : Monotone Rf) (hgL : ∀ i, gL i ≤ Rf i) (hD0 : ∀ i, 0 ≤ D i)
    (hP1 : RunSweepBirthProvenance P H S0 I g gL Rc) (hP2 : RunCommitLeafProvenance P H S0 I Rf D)
    (hT1 : RunSweepInstallProvenance P H S0 I) (hT2 : RunCommitInstallSpecSmall P H S0 I R4 Rc)
    (C_exp C_guard C_clr_rad c_ord_cut c_clr_cut : ℝ)
    (hCexp_ge1 : 1 ≤ C_exp) (hCguard_ge1 : 1 ≤ C_guard) (hCclr_ge1 : 1 ≤ C_clr_rad)
    (hc_ord_pos : 0 < c_ord_cut) (hc_clr_pos : 0 < c_clr_cut)
    (hN1 : ∀ j, 1 ≤ j → j ≤ H.J_clear →
      ∑ i ∈ Finset.Ioc 0 j, g i ≤ C_guard * Real.exp (Freedman.uPar * H.zClock j))
    (hN2 : ∀ j, 1 ≤ j → j ≤ H.J_clear →
      D j + Rf j + ∑ i ∈ Finset.Ioc 0 j, g i ≤ (H.clock j) ^ (-Freedman.K0Par) / 2)
    (hN3 : ∀ j, 1 ≤ j → j ≤ H.J_clear →
      D j ≤ C_exp * Real.exp ((8 + Freedman.nuPar) * H.zClock j))
    (hN5 : ∀ j, 1 ≤ j → j ≤ H.J_clear → R4 j + g j ≤ C_clr_rad * (H.clock j) ^ (-4 : ℝ))
    (postCutoffAbort : Fin H.m → Torus3D H.L → Finset (FullOmega H.L H.m I.PrivCoord I.PrivVal))
    (hleaf_abort : ∀ (s : Fin H.m) (y : Torus3D H.L) (ω : FullOmega H.L H.m I.PrivCoord I.PrivVal),
      H.J_clear ≤ s.val → birthLeaf P H I s y ω → ω ∈ postCutoffAbort s y)
    (hcover : ∀ (s : Fin H.m) (y : Torus3D H.L), H.J_clear ≤ s.val →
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
          else ∅))
    (hmet : EarlyTerminalMetric P H S0 I c_ord_cut c_clr_cut) :
    RunGeometryContract P H S0 I where
  C_exp := C_exp
  hCexp_ge1 := hCexp_ge1
  C_guard := C_guard
  hCguard_ge1 := hCguard_ge1
  C_clr_rad := C_clr_rad
  hCclr_ge1 := hCclr_ge1
  c_ord_cut := c_ord_cut
  hc_ord_pos := hc_ord_pos
  c_clr_cut := c_clr_cut
  hc_clr_pos := hc_clr_pos
  stagePendingEv := runPendingEv P H S0 I
  stagePendingEv_zero := runPendingEv_zero P H S0 I
  runPending_sub := fun _ _ _ => subset_refl _
  pending_ancestry_bfs :=
    run_pending_ancestry_bfs_leaf P H S0 I hg hRf0 hRf hgL hD0 hP1 hP2 hN1 hN2 hN3
  postCutoffAbort := postCutoffAbort
  newPending_sub_abort := fun s y ω hs hω => by
    obtain ⟨y'', hleaf⟩ := runFreshPendingEv_birthLeaf_leaf hP1 hP2 s y ω hω
    exact ⟨y'', hleaf_abort s y'' ω hs hleaf⟩
  postCutoffAbort_cover := hcover
  terminal_split := fun ω hnoPend _ n k₁ k₂ hn hk₁ hk₂ E hE hnc =>
    terminal_split_of_birth hP1 hT1 hT2 hN5 hmet ω hnoPend n k₁ k₂ hn hk₁ hk₂ E hE hnc

/-! ## 5. Radii and numerics -/

/-- Leaf radius of the commit, `2 t_j^{-(8+ν)}`: the component's diameter and the leaf distance
`t^{-8}` give one `t^{-(8+ν)}`, the contact range `t^{-4}` is below another. -/
def geoRfc (H : HorizonConfig P) (j : ℕ) : ℝ := 2 * geoRf H j

lemma geoRf_nonneg (H : HorizonConfig P) (j : ℕ) : 0 ≤ geoRf H j :=
  Real.rpow_nonneg (H.clock_pos j).le _

lemma geoRf_le_geoRfc (H : HorizonConfig P) (j : ℕ) : geoRf H j ≤ geoRfc H j := by
  have := geoRf_nonneg H j
  unfold geoRfc
  linarith

lemma geoRfc_nonneg (H : HorizonConfig P) (j : ℕ) : 0 ≤ geoRfc H j :=
  (geoRf_nonneg H j).trans (geoRf_le_geoRfc H j)

lemma geoD_nonneg (H : HorizonConfig P) (j : ℕ) : 0 ≤ geoD H j :=
  mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

lemma geoRfc_mono (H : HorizonConfig P) : Monotone (geoRfc H) := by
  refine monotone_nat_of_le_succ fun j => mul_le_mul_of_nonneg_left ?_ (by norm_num)
  have h : H.clock (j + 1) ≤ H.clock j := by
    rw [H.clock_succ]; exact mul_le_of_le_one_left (H.clock_pos j).le P.hq_lt1.le
  exact Real.rpow_le_rpow_of_nonpos (H.clock_pos (j + 1)) h
    (by unfold Freedman.nuPar; norm_num)

/-- `t^{-4} + t^{-(8+ν)} ≤ geoRfc`. -/
lemma contact_add_geoRf_le (H : HorizonConfig P) (j : ℕ) :
    (H.clock j) ^ (-4 : ℝ) + geoRf H j ≤ geoRfc H j := by
  have h : (H.clock j) ^ (-(4 : ℝ)) ≤ geoRf H j :=
    clock_rpow_neg_mono H (by unfold Freedman.nuPar; norm_num) j
  unfold geoRfc
  linarith

/-- `N2` with the leaf radius included, under the same clock threshold as `geoN2`. -/
theorem geoN2F (H : HorizonConfig P) {C_g : ℝ} (hCg : 0 ≤ C_g)
    (hsmall : H.clock 0 ≤ geoClockNum P.q C_g) (j : ℕ) :
    geoD H j + geoRfc H j + ∑ i ∈ Finset.Ioc 0 j, geoGuard H C_g i ≤
      (H.clock j) ^ (-Freedman.K0Par) / 2 := by
  have hG := one_le_geoCguard P.hq0 P.hq_lt1 hCg
  have h1 := geoN1 H hCg j
  rw [exp_mul_zClock P H] at h1
  have h2 : (H.clock j) ^ (-Freedman.uPar) ≤ geoRf H j :=
    clock_rpow_neg_mono H (by unfold Freedman.uPar Freedman.nuPar; norm_num) j
  have h3 : 2 * (1 + geoCguard P.q C_g) * H.clock 0 ≤ 1 := by
    have hpos : 0 < 2 * (1 + geoCguard P.q C_g) := by linarith
    have := (le_div_iff₀ hpos).mp hsmall
    linarith
  have h4 := const_mul_clock_rpow_neg_le H (x := 8 + Freedman.nuPar) (y := 9 + Freedman.nuPar)
    (by linarith) (by linarith) h3 j
  have h4' := hsmall.trans (geoClockNum_le P.hq0 P.hq_lt1 hCg)
  have h7 := const_mul_clock_rpow_neg_le H (A := 2) (x := 9 + Freedman.nuPar)
    (y := Freedman.K0Par) (by norm_num) (by unfold Freedman.K0Par Freedman.nuPar; norm_num)
    (by linarith) j
  have h5 : geoCguard P.q C_g * (H.clock j) ^ (-Freedman.uPar) ≤ geoCguard P.q C_g * geoRf H j :=
    mul_le_mul_of_nonneg_left h2 (by linarith)
  have h6 := geoD_le H j
  have h8 : geoRf H j ≤ geoCguard P.q C_g * geoRf H j :=
    le_mul_of_one_le_left (geoRf_nonneg H j) hG
  change 2 * (1 + geoCguard P.q C_g) * geoRf H j ≤ _ at h4
  unfold geoRfc
  linarith

end

end Anderson3D.GapC
