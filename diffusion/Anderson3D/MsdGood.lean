import Anderson3D.MsdMaskRun
import Anderson3D.MomRunMarks

/-!
# The good event

`badEv I j₀ r` is one event of the full sample space, free of the energy: some site is pending at stage `j₀`; or at some
stage from `j₀` on a first trial fails numerically, a heat trial fails or the spatial alarm rings; or some component of the
common mask reaches distance `r`.

* `badEv_prob`: `P(badEv) ≤ C t_m ^ 9000` for `z_{j₀} ≥ z_m / 100`, `r ≥ t_m ^ (-1/12)`, `L ≤ 4 t_m ^ (-20)`.
* `Rows.exists_good`: for the finished run, with `C` and the threshold for the first clock free of `σ`, the horizon and the
  volume; off the event, at every stage `n ≥ j₀` and every energy off the cuts nothing is pending, every active site is
  coupled, every terminal site is in the mask, and all components of the mask are shorter than `r`.
* `Rows.exists_components`: the component bounds of the finished run with all moments up to order `10 ^ 5`.
-/

set_option linter.unusedSectionVars false

namespace Anderson3D.Msd

open scoped BigOperators Classical
open Finset
open Anderson3D Anderson3D.StageState Anderson3D.Stage0Discharge Anderson3D.Multiscale Anderson3D.Multiscale.MasterRepair
open AndersonTools

noncomputable section

variable {P : ScaleParams} {H : HorizonConfig P}

/-- The late spatial alarm of stage `j` at `y`, as an event of the full space. -/
def alarmEv (I : ReplayCore P H) (j : ℕ) (y : Torus3D H.L) : Finset (FullOmega H.L H.m I.PrivCoord I.PrivVal) :=
  if (H.clock j) ^ Freedman.aPar < H.lam then
    liftFlipEvent (spatialCountAlarmFlipEvent H.L H.m j (Nat.ceil (I.sw.C_chi * (H.clock j) ^ (-Freedman.chiPar))) y) else ∅

/-- Failures of stage `s + 1` at `y`. -/
def failEv (I : ReplayCore P H) (s : Fin H.m) (y : Torus3D H.L) : Finset (FullOmega H.L H.m I.PrivCoord I.PrivVal) :=
  (I.sw.ordNumFail s y ∪ alarmEv I (s.val + 1) y) ∪ (if s.val + 1 ≤ H.J_clear then I.ht.heatNumFail s y else ∅)

/-- **The bad event.** -/
def badEv (I : ReplayCore P H) (j₀ r : ℕ) : Finset (FullOmega H.L H.m I.PrivCoord I.PrivVal) :=
  (univ.biUnion fun x => I.cm.stagePendingEv j₀ x ∪ reachEv I x r) ∪
    (univ.filter fun s : Fin H.m => j₀ ≤ s.val).biUnion fun s => univ.biUnion fun y => failEv I s y

lemma card_le {t : ℝ} (ht : 0 < t) {L : ℕ} [NeZero L] (hL : (L : ℝ) ≤ 4 * t ^ (-20 : ℝ)) :
    (Fintype.card (Torus3D L) : ℝ) ≤ 64 * t ^ (-60 : ℝ) := by
  rw [TraceBridge.card_torus3D]
  push_cast
  refine (pow_le_pow_left₀ (Nat.cast_nonneg _) hL 3).trans (le_of_eq ?_)
  rw [mul_pow, ← Real.rpow_natCast (t ^ (-20 : ℝ)) 3, ← Real.rpow_mul ht.le]
  norm_num

/-- A stage from `j₀` on has a clock below `t_m ^ (1 / 100)`. -/
lemma clock_late {j₀ j : ℕ} (hz : H.zClock H.m / 100 ≤ H.zClock j₀) (hj : j₀ ≤ j) :
    H.clock j ≤ (H.clock H.m) ^ (1 / 100 : ℝ) := by
  have h1 : H.clock j ≤ H.clock j₀ := by
    rw [clock_eq_clock0_mul_pow P H j, clock_eq_clock0_mul_pow P H j₀]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one P.hq0.le P.hq_lt1.le hj) (H.clock_pos 0).le
  refine h1.trans ?_
  have h2 := exp_neg_mul_zClock P H j₀ 1
  rw [Real.rpow_one] at h2
  rw [← h2, ← exp_neg_mul_zClock P H H.m (1 / 100)]
  exact Real.exp_le_exp.2 (by linarith)

theorem badEv_prob (I : ReplayCore P H) {Cp cn ξ C c η : ℝ} (hM : Marks I Cp cn ξ) (hC : CompBounds I 1000000 C c η)
    (hL : (H.L : ℝ) ≤ 4 * (H.clock H.m) ^ (-20 : ℝ)) {j₀ r : ℕ} (hj : j₀ ≤ H.J_clear)
    (hz : H.zClock H.m / 100 ≤ H.zClock j₀) (hr : (H.clock H.m) ^ (-(1 / 12) : ℝ) ≤ r) :
    (fullP I).eventProb (badEv I j₀ r) ≤
      64 * (2 + 3 / (1 - P.q ^ (1 / 2 : ℝ))) * (H.clock H.m) ^ (9000 : ℝ) := by
  set T := H.clock H.m with hT
  have hT0 : 0 < T := H.clock_pos _
  have hT1 : T ≤ 1 := H.clock_le_one _
  set N : ℝ := ((Fintype.card (Torus3D H.L) : ℕ) : ℝ) with hN
  have hN0 : 0 ≤ N := Nat.cast_nonneg _
  have hN1 : N ≤ 64 * T ^ (-60 : ℝ) := card_le hT0 hL
  set W := T ^ (9999 : ℝ) with hW
  have hW0 : 0 < W := Real.rpow_pos_of_pos hT0 _
  -- one late clock
  have hlate : ∀ j, j₀ ≤ j → ∀ e : ℝ, 999900 ≤ e → (H.clock j) ^ e ≤ W := fun j hj' e he => by
    refine (Real.rpow_le_rpow (H.clock_pos j).le (clock_late hz hj') (by linarith)).trans ?_
    rw [← Real.rpow_mul hT0.le]
    exact Real.rpow_le_rpow_of_exponent_ge hT0 hT1 (by linarith)
  have hw : 0 < 1 - P.q ^ (1 / 2 : ℝ) := sub_pos.2 (Real.rpow_lt_one P.hq0.le P.hq_lt1 (by norm_num))
  -- first part
  have h1 : (fullP I).eventProb (univ.biUnion fun x => I.cm.stagePendingEv j₀ x ∪ reachEv I x r) ≤ N * (2 * W) := by
    refine ((fullP I).eventProb_biUnion_le _ _).trans ?_
    refine (sum_le_sum (g := fun _ => 2 * W) fun x _ => ?_).trans (le_of_eq (by rw [sum_const, card_univ, nsmul_eq_mul]))
    have hr1 : 1 ≤ r := by
      have h : (1 : ℝ) ≤ r := (Real.one_le_rpow_of_pos_of_le_one_of_nonpos hT0 hT1 (by norm_num)).trans hr
      exact_mod_cast h
    have a1 := (hM.pend j₀ hj x).trans (hlate j₀ le_rfl failPow (by norm_num [failPow]))
    have a2 := hC.reach r hr1 x
    have a3 : 1 / (r : ℝ) ^ (2 * 1000000 + 3) ≤ W := by
      have h0 : (0 : ℝ) < T ^ (-(1 / 12) : ℝ) := Real.rpow_pos_of_pos hT0 _
      refine (one_div_le_one_div_of_le (pow_pos h0 _) (pow_le_pow_left₀ h0.le hr _)).trans ?_
      rw [one_div, ← Real.rpow_natCast, ← Real.rpow_mul hT0.le, ← Real.rpow_neg hT0.le]
      exact Real.rpow_le_rpow_of_exponent_ge hT0 hT1 (by push_cast; norm_num)
    linarith [ep_union_le (fullP I) (I.cm.stagePendingEv j₀ x) (reachEv I x r)]
  -- failures
  have h2 : ∀ s : Fin H.m, j₀ ≤ s.val →
      (fullP I).eventProb (univ.biUnion fun y => failEv I s y) ≤ N * (3 * W * (H.clock (s.val + 1)) ^ (1 / 2 : ℝ)) := by
    intro s hs
    refine ((fullP I).eventProb_biUnion_le _ _).trans ?_
    refine (sum_le_sum (g := fun _ => 3 * W * (H.clock (s.val + 1)) ^ (1 / 2 : ℝ)) fun y _ => ?_).trans
      (le_of_eq (by rw [sum_const, card_univ, nsmul_eq_mul]))
    have ht := H.clock_pos (s.val + 1)
    have hx : (H.clock (s.val + 1)) ^ failPow ≤ W * (H.clock (s.val + 1)) ^ (1 / 2 : ℝ) := by
      have h := mul_le_mul_of_nonneg_right (hlate (s.val + 1) (by omega) 999999.5 (by norm_num))
        (Real.rpow_nonneg ht.le (1 / 2 : ℝ))
      rw [← Real.rpow_add ht] at h
      refine le_trans (le_of_eq ?_) h
      congr 1; norm_num [failPow]
    have hx0 := (Real.rpow_pos_of_pos ht failPow).le
    have b1 := hM.ord s y
    have b2 : (fullP I).eventProb (alarmEv I (s.val + 1) y) ≤ (H.clock (s.val + 1)) ^ failPow := by
      unfold alarmEv
      split_ifs with h
      · refine le_trans (le_of_eq ?_) (hM.alarm (s.val + 1) (by omega) h y)
        exact fullProductSpace_liftFlip_eventProb _ _ _ _ _ _ _
      · simp only [Replay.FiniteProductSpace.eventProb, sum_empty]; exact hx0
    have b3 : (fullP I).eventProb (if s.val + 1 ≤ H.J_clear then I.ht.heatNumFail s y else ∅) ≤
        (H.clock (s.val + 1)) ^ failPow := by
      split_ifs with h
      · exact hM.heat s y h
      · simp only [Replay.FiniteProductSpace.eventProb, sum_empty]; exact hx0
    have c1 := ep_union_le (fullP I) (I.sw.ordNumFail s y ∪ alarmEv I (s.val + 1) y)
      (if s.val + 1 ≤ H.J_clear then I.ht.heatNumFail s y else ∅)
    have c2 := ep_union_le (fullP I) (I.sw.ordNumFail s y) (alarmEv I (s.val + 1) y)
    unfold failEv
    linarith
  have h3 : ∑ s : Fin H.m, (H.clock (s.val + 1)) ^ (1 / 2 : ℝ) ≤ 1 / (1 - P.q ^ (1 / 2 : ℝ)) := by
    have e1 : ∑ s : Fin H.m, (H.clock (s.val + 1)) ^ (1 / 2 : ℝ) = ∑ j ∈ Icc 1 H.m, (H.clock j) ^ (1 / 2 : ℝ) := by
      rw [Fin.sum_univ_eq_sum_range (fun i => (H.clock (i + 1)) ^ (1 / 2 : ℝ)) H.m, range_eq_Ico,
        sum_Ico_add' (fun i => (H.clock i) ^ (1 / 2 : ℝ)) 0 H.m 1]
      exact sum_congr (by ext; simp only [mem_Ico, mem_Icc]; omega) fun _ _ => rfl
    rw [e1]
    refine (clock_half_sum P H H.hm_pos).trans (div_le_div_of_nonneg_right ?_ hw.le)
    exact Real.rpow_le_one (H.clock_pos 0).le (H.clock_le_one 0) (by norm_num)
  have h4 : (fullP I).eventProb ((univ.filter fun s : Fin H.m => j₀ ≤ s.val).biUnion fun s => univ.biUnion fun y => failEv I s y) ≤
      N * (3 * W * (1 / (1 - P.q ^ (1 / 2 : ℝ)))) := by
    refine ((fullP I).eventProb_biUnion_le _ _).trans ?_
    refine (sum_le_sum fun s hs => h2 s (mem_filter.1 hs).2).trans ?_
    rw [← mul_sum, ← mul_sum]
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (le_trans ?_ h3) (by positivity)) hN0
    exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun s _ _ => Real.rpow_nonneg (H.clock_pos _).le _
  have h5 := (ep_union_le (fullP I) _ _).trans (add_le_add h1 h4)
  have hK : 0 ≤ 2 + 3 / (1 - P.q ^ (1 / 2 : ℝ)) := by positivity
  calc _ ≤ N * (2 * W) + N * (3 * W * (1 / (1 - P.q ^ (1 / 2 : ℝ)))) := h5
    _ = (2 + 3 / (1 - P.q ^ (1 / 2 : ℝ))) * (N * W) := by ring
    _ ≤ (2 + 3 / (1 - P.q ^ (1 / 2 : ℝ))) * (64 * T ^ (9000 : ℝ)) := by
        refine mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right hN1 hW0.le).trans ?_) hK
        rw [mul_assoc, hW, ← Real.rpow_add hT0]
        exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hT0 hT1 (by norm_num)) (by norm_num)
    _ = _ := by ring

lemma mem_runPending {S0 : Stage0StartData P H} (I : GapC.RepairedStageReplayInputs P H)
    {ω : FullOmega H.L H.m I.PrivCoord I.PrivVal} {j : ℕ} (hj : j ≤ H.m) {E : ℝ} (hE : E ∈ Set.Ioo P.u P.v)
    (hc : E ∉ ((GapC.repairedRun P H S0 I ω j hj).cuts : Set ℝ)) {x : Torus3D H.L}
    (hx : x ∈ ((GapC.repairedRun P H S0 I ω j hj).state E).pendingSet) : ω ∈ GapC.runPendingEv P H S0 I j x := by
  unfold GapC.runPendingEv
  rw [dite_eq_left hj]
  exact mem_filter.2 ⟨mem_univ _, E, hE, hc, hx⟩

/-- What the complement of the bad event excludes. -/
lemma good_facts (I : ReplayCore P H) {j₀ r : ℕ} (hr : 1 ≤ r) {ω : FullOmega H.L H.m I.PrivCoord I.PrivVal}
    (h : ω ∉ badEv I j₀ r) :
    (∀ x, ω ∉ I.cm.stagePendingEv j₀ x) ∧
      (∀ s : Fin H.m, j₀ ≤ s.val → ∀ y, ω ∉ I.sw.ordNumFail s y ∧
        ¬((H.clock (s.val + 1)) ^ Freedman.aPar < H.lam ∧ fullOmegaFlips ω ∈ spatialCountAlarmFlipEvent H.L H.m (s.val + 1)
          (Nat.ceil (I.sw.C_chi * (H.clock (s.val + 1)) ^ (-Freedman.chiPar))) y) ∧
        (s.val + 1 ≤ H.J_clear → ω ∉ I.ht.heatNumFail s y)) ∧
      ∀ x, compRad (torusGeo H.L) (Tmask I ω) x < r := by
  simp only [badEv, mem_union, mem_biUnion, mem_univ, true_and, mem_filter, not_or, not_exists, not_and] at h
  obtain ⟨h1, h2⟩ := h
  refine ⟨fun x => (h1 x).1, fun s hs y => ?_, fun x => ?_⟩
  · have h3 := h2 s hs y
    simp only [failEv, mem_union, not_or] at h3
    obtain ⟨⟨h4, h5⟩, h6⟩ := h3
    refine ⟨h4, fun h7 => h5 ?_, fun h7 => ?_⟩
    · rw [alarmEv, ite_eq_left h7.1]
      exact mem_filter.2 ⟨mem_univ _, h7.2⟩
    · rwa [ite_eq_left h7] at h6
  · by_contra h3
    exact (h1 x).2 (mem_filter.2 ⟨mem_univ _, reaches_of_rad hr (not_lt.1 h3)⟩)

end

end Anderson3D.Msd

namespace Anderson3D.MomRun

open scoped BigOperators
open Set
open Anderson3D Anderson3D.StageState Anderson3D.Multiscale Anderson3D.GapC Anderson3D.Msd
open Anderson3D.Multiscale.MasterRepair (coreOfRun)
open Anderson3D.FullAssemblyRepaired3 Anderson3D.Dens
open AndersonTools

noncomputable section

variable {a b : ℝ} {ha : -6 < a} {hab : a ≤ b} {hb : b < 6} {k : Consts3 ha hab hb}

/-- **The good event of the finished run.** -/
theorem Rows.exists_good (R : Rows k) :
    ∃ t₀ C : ℝ, 0 < t₀ ∧ 0 < C ∧ ∀ z : Hz k, z.H.clock 0 ≤ t₀ → (z.H.L : ℝ) ≤ 4 * (z.H.clock z.H.m) ^ (-20 : ℝ) →
      ∀ j₀ r : ℕ, j₀ ≤ z.H.J_clear → z.H.zClock z.H.m / 100 ≤ z.H.zClock j₀ →
        (z.H.clock z.H.m) ^ (-(1 / 12) : ℝ) ≤ r →
        (fullP (coreOfRun (R.inp z) (R.geo z))).eventProb (badEv (coreOfRun (R.inp z) (R.geo z)) j₀ r) ≤
          C * (z.H.clock z.H.m) ^ (9000 : ℝ) ∧
        ∀ ω ∉ badEv (coreOfRun (R.inp z) (R.geo z)) j₀ r,
          (∀ s : Fin z.H.m, j₀ ≤ s.val → ∀ y, ω ∉ (R.dag z).ordNumFail s y ∧ ¬Leaf3 (R.dag z) s y ω) ∧
          (∀ x, compRad (torusGeo z.H.L) (Tmask (coreOfRun (R.inp z) (R.geo z)) ω) x < r) ∧
          ∀ n (hn : n ≤ z.H.m), j₀ ≤ n → ∀ E ∈ Ioo z.P.u z.P.v,
            E ∉ ((repairedRun z.P z.H z.S0 (R.inp z) ω n hn).cuts : Set ℝ) →
            ((repairedRun z.P z.H z.S0 (R.inp z) ω n hn).state E).pendingSet = ∅ ∧
            (∀ i ∈ ((repairedRun z.P z.H z.S0 (R.inp z) ω n hn).state E).activeSet,
              (((repairedRun z.P z.H z.S0 (R.inp z) ω n hn).state E).site i).kind = .coupled) ∧
            ∀ i ∈ ((repairedRun z.P z.H z.S0 (R.inp z) ω n hn).state E).terminalSet,
              Tmask (coreOfRun (R.inp z) (R.geo z)) ω i := by
  obtain ⟨t₁, Cp, cn, ξ, ht1, -, -, -, hmk⟩ := exists_marks ha hab hb R.fam
  obtain ⟨t₂, C, c, η, ht2, -, -, -, hcb⟩ := exists_compBounds ha hab hb R.fam (n := 1000000) (by norm_num) (by norm_num)
  have hq0 : 0 < k.q := by linarith [k.hq_lo]
  have hw : 0 < 1 - k.q ^ (1 / 2 : ℝ) := sub_pos.2 (Real.rpow_lt_one hq0.le k.hq_lt1 (by norm_num))
  refine ⟨min t₁ t₂, 64 * (2 + 3 / (1 - k.q ^ (1 / 2 : ℝ))), lt_min ht1 ht2, by positivity, ?_⟩
  intro z hz0 hL j₀ r hj hz hr
  obtain ⟨hM, hcov⟩ := hmk z.σ z.hσ0 z.hσ_lt z.H z.ht0 (hz0.trans (min_le_left _ _))
  have hC := (hcb z.σ z.hσ0 z.hσ_lt z.H z.ht0 (hz0.trans (min_le_right _ _))).1
  refine ⟨badEv_prob (coreOfRun (R.inp z) (R.geo z)) hM hC hL hj hz hr, fun ω hω => ?_⟩
  have hr1 : 1 ≤ r := by
    have h : (1 : ℝ) ≤ r := (Real.one_le_rpow_of_pos_of_le_one_of_nonpos (z.H.clock_pos _) (z.H.clock_le_one _)
      (by norm_num)).trans hr
    exact_mod_cast h
  obtain ⟨f1, f2, f3⟩ := good_facts _ hr1 hω
  have hleaf : ∀ s : Fin z.H.m, j₀ ≤ s.val → ∀ y, ω ∉ (R.dag z).ordNumFail s y ∧ ¬Leaf3 (R.dag z) s y ω := fun s hs y =>
    ⟨(f2 s hs y).1, fun h => h.elim (f2 s hs y).1 (f2 s hs y).2.1⟩
  refine ⟨hleaf, f3, fun n hn hjn E hE hc => ?_⟩
  have hjm : j₀ ≤ z.H.m := hjn.trans hn
  have e : ∀ n hn, repairedRun z.P z.H z.S0 (R.inp z) ω n hn =
      (run3 (R.hLocal z) (R.hSound z) (R.hRetry z) (R.hFirst z) (R.hJoin z) (R.hSecond z) (R.dag z) ω n hn).toStageExecAcc :=
    fun n hn => fin3_eq (R.hLocal z) (R.hSound z) (R.hRetry z) (R.hFirst z) (R.hJoin z) (R.hSecond z) (R.dag z)
      (R.hDag z).mid ω n hn
  have hc0 : E ∉ ((repairedRun z.P z.H z.S0 (R.inp z) ω j₀ hjm).cuts : Set ℝ) := fun h =>
    hc (run_cuts_mono (S0 := z.S0) (I := R.inp z) ω j₀ hjm n hjn hn h)
  have hp0 : ((repairedRun z.P z.H z.S0 (R.inp z) ω j₀ hjm).state E).pendingSet = ∅ := by
    refine Finset.eq_empty_of_forall_notMem fun x hx => f1 x ((R.geo z).runPending_sub j₀ hj x ?_)
    exact mem_runPending (R.inp z) hjm hE hc0 hx
  have hterm : ∀ i ∈ ((repairedRun z.P z.H z.S0 (R.inp z) ω n hn).state E).terminalSet,
      Tmask (coreOfRun (R.inp z) (R.geo z)) ω i := fun i hi => by
    obtain ⟨j, h1, h2, h3⟩ := Rows.terminal_mark R z ω hn hE hc hi
    exact hcov ω j i h1 (h2.trans hn) h3
  rw [e] at hc hp0
  have hp := quiet_run (R.hLocal z) (R.hSound z) (R.hRetry z) (R.hFirst z) (R.hJoin z) (R.hSecond z) (R.dag z)
    (R.hDag z).mid (fun _ _ => Finset.Subset.refl _) ω hjn hn hE hc hp0 fun s h1 _ y => (hleaf s h1 y).2
  refine ⟨by rw [e]; exact hp, fun i hi => ?_, hterm⟩
  rw [e] at hi ⊢
  exact quiet_coupled (R.hLocal z) (R.hSound z) (R.hRetry z) (R.hFirst z) (R.hJoin z) (R.hSecond z) (R.dag z) ω n hn hE hc hp hi

/-- **Components of the common mask of the finished run**: all moments up to order `10 ^ 5`, with explicit bounds, and the
split of a long component into a flip-only event and a numerical event. The threshold and the constants are free of `σ`, the
horizon and the volume. -/
theorem Rows.exists_components (R : Rows k) :
    ∃ t₀ C c η : ℝ, 0 < t₀ ∧ 0 < C ∧ 0 < c ∧ 0 < η ∧ ∀ z : Hz k, z.H.clock 0 ≤ t₀ →
      CompBounds (coreOfRun (R.inp z) (R.geo z)) 1000000 C c η ∧
      ∀ q ≤ 100000, ∀ x, Ex (fullP (coreOfRun (R.inp z) (R.geo z)))
        (fun ω => ((comp (torusGeo z.H.L) (Tmask (coreOfRun (R.inp z) (R.geo z)) ω) x).card : ℝ) ^ q) ≤ 1 + 2 * 27 ^ q := by
  obtain ⟨t₂, C, c, η, ht2, h1, h2, h3, hcb⟩ := exists_compBounds ha hab hb R.fam (n := 1000000) (by norm_num) (by norm_num)
  refine ⟨t₂, C, c, η, ht2, h1, h2, h3, fun z hz => ?_⟩
  have hC := (hcb z.σ z.hσ0 z.hσ_lt z.H z.ht0 hz).1
  exact ⟨hC, fun q hq x => comp_moment (fullP (coreOfRun (R.inp z) (R.geo z))) (β := 2 * 1000000 + 3) (by omega) x
    fun r hr => hC.reach r hr x⟩

end

end Anderson3D.MomRun
