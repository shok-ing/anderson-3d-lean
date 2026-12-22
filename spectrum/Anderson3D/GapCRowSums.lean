import Anderson3D.GapCRowLocal

/-!
# Part C, rows after a commit, part 4: sums over a row and over a cube

`LocalRows` is the conclusion of `row_change_local`. From it and the local bounds of each core
(`LocalBounds`, which is what `StageTrans.heatSuccess_combined_local_bounds` proves) follow, for the
change `D = G' - G` between surviving sites and without a volume factor:

* `LocalRows.row_sq` (H1), `row_four`, `diag`, `spatial` : the row, diagonal and spatial sums;
* `LocalRows.cube_sq` (H2) : square mass in a set of diameter `≤ t^-5`;
* `LocalRows.diag_split` : the splitting `a + b` of the diagonal change.
-/

namespace Anderson3D.GapCRow

open scoped BigOperators Matrix
open Anderson3D Anderson3D.StageState Anderson3D.SweepReset Anderson3D.GapALegal
open Anderson3D.ResetGeom Anderson3D.StageTrans Anderson3D.HeatExec
open AndersonTools

noncomputable section

variable {L : ℕ} [NeZero L]

/-- Every row of `D` in `A'` is a local change up to `κ exp(-ν dist)`. -/
def LocalRows (A' : Finset (Torus3D L)) (D : Matrix (Torus3D L) (Torus3D L) ℂ)
    (Succ : Finset (Finset (Torus3D L))) (near : Finset (Torus3D L) → Torus3D L → Prop)
    (Rl : Finset (Torus3D L) → Finset (Torus3D L))
    (δ : Finset (Torus3D L) → Matrix (Torus3D L) (Torus3D L) ℂ) (κ ν : ℝ) : Prop :=
  ∀ i ∈ A', ((¬ ∃ B ∈ Succ, near B i) ∧
      ∀ j ∈ A', ‖D i j‖ ≤ κ * Real.exp (-(ν * dR i j))) ∨
    ∃ B ∈ Succ, near B i ∧ i ∈ Rl B ∧ Rl B ⊆ A' ∧
      ∀ j ∈ A', ‖D i j - (if j ∈ Rl B then δ B i j else 0)‖ ≤ κ * Real.exp (-(ν * dR i j))

/-- Local bounds of one core on the surviving sites `R` of its box. -/
structure LocalBounds (R : Finset (Torus3D L)) (δ : Matrix (Torus3D L) (Torus3D L) ℂ) (C t : ℝ) :
    Prop where
  l2 : ∀ i ∈ R, t * ∑ j ∈ R, ‖δ i j‖ ^ 2 ≤ C * t ^ Freedman.sPar
  l4 : ∀ i ∈ R, t ^ 2 * ∑ j ∈ R, ‖δ i j‖ ^ 4 ≤
    C * (t ^ (Freedman.sPar / 2) * t ^ ((1 + Freedman.deltaPar) / 4)) ^ 4
  hs : t * ∑ i ∈ R, ∑ j ∈ R, ‖δ i j‖ ^ 2 ≤ C * t ^ (-(1 + (1 / 2 : ℝ) * Freedman.deltaPar))
  sp : ∀ i ∈ R, ∀ j ∈ R, dR i j ≤ t ^ (-3 : ℝ) →
    (1 + dR i j) ^ Freedman.betaPar * ‖δ i j‖ ≤ C * t ^ (Freedman.sPar / 2)
  split : ∃ a b : Torus3D L → ℂ, (∀ i ∈ R, δ i i = a i + b i) ∧
    (∑ i ∈ R, ‖a i‖ ^ 2 ≤ C * t ^ (-(1 : ℝ) + Freedman.ePar - Freedman.nuPar)) ∧
    (∀ i ∈ R, ‖b i‖ ≤ C * t ^ ((31 / 100 : ℝ) * Freedman.deltaPar))

/-- Constant of the local bounds. -/
def locC (C_out : ℝ) : ℝ :=
  4 * C_out + (C_out + Real.sqrt C_out) ^ 2 + (C_out + C_out ^ (1 / 4 : ℝ)) ^ 4

lemma locC_nonneg {C_out : ℝ} (h : 0 ≤ C_out) : 0 ≤ locC C_out := by unfold locC; positivity

/-- The local bounds from the success statement of the heat run. -/
theorem localBounds_of_success (inp : HeatBoxInput L) (T_ext : Finset (Torus3D L))
    (ΔG DG : Matrix (Torus3D L) (Torus3D L) ℂ) {C_out : ℝ} (ht1 : inp.t ≤ 1) (hC : 0 ≤ C_out)
    (hb : HeatClearingSuccessBounds L inp T_ext ΔG DG C_out) :
    LocalBounds (inp.A0 \ (inp.B ∪ T_ext)) (ΔG + DG) (locC C_out) inp.t := by
  obtain ⟨h1, h2, h3, h4, a, b, h5, h6, h7⟩ :=
    heatSuccess_combined_local_bounds inp T_ext ΔG DG ht1 hC hb
  have ht := inp.ht_pos
  have hp2 : 0 ≤ (C_out + Real.sqrt C_out) ^ 2 := by positivity
  have hp4 : 0 ≤ (C_out + C_out ^ (1 / 4 : ℝ)) ^ 4 := by positivity
  have hle : ∀ {c x : ℝ}, c ≤ locC C_out → 0 ≤ x → c * x ≤ locC C_out * x := fun hc hx =>
    mul_le_mul_of_nonneg_right hc hx
  refine ⟨fun i hi => ?_, fun i hi => ?_, ?_, fun i hi j hj hd => ?_, a, b, h5, ?_, fun i hi => ?_⟩
  · have h0 : 0 ≤ inp.t * ∑ j ∈ inp.A0 \ (inp.B ∪ T_ext), ‖(ΔG + DG) i j‖ ^ 2 := by positivity
    have h := pow_le_pow_left₀ (Real.sqrt_nonneg _) (h1 i hi) 2
    rw [Real.sq_sqrt h0, mul_pow, ← Real.rpow_natCast (inp.t ^ _), ← Real.rpow_mul ht.le] at h
    refine (h.trans (le_of_eq ?_)).trans (hle (c := (C_out + Real.sqrt C_out) ^ 2) ?_
      (Real.rpow_nonneg ht.le _))
    · congr 2; push_cast; ring
    · unfold locC; linarith
  · have h0 : 0 ≤ inp.t ^ 2 * ∑ j ∈ inp.A0 \ (inp.B ∪ T_ext), ‖(ΔG + DG) i j‖ ^ 4 := by positivity
    have h := pow_le_pow_left₀ (Real.rpow_nonneg h0 _) (h2 i hi) 4
    rw [← Real.rpow_natCast (_ ^ (1 / 4 : ℝ)), ← Real.rpow_mul h0] at h
    rw [show (1 / 4 : ℝ) * ((4 : ℕ) : ℝ) = 1 by norm_num, Real.rpow_one] at h
    refine le_trans (le_trans h (le_of_eq ?_))
      (hle (c := (C_out + C_out ^ (1 / 4 : ℝ)) ^ 4) ?_ (by positivity))
    · rw [mul_assoc, mul_pow]
    · unfold locC; linarith
  · exact h3.trans (hle (by unfold locC; linarith) (Real.rpow_nonneg ht.le _))
  · exact (h4 i hi j hj hd).trans (hle (by unfold locC; linarith) (Real.rpow_nonneg ht.le _))
  · exact h6.trans (hle (by unfold locC; linarith) (Real.rpow_nonneg ht.le _))
  · exact (h7 i hi).trans (hle (by unfold locC; linarith) (Real.rpow_nonneg ht.le _))

lemma pow_le_rpow_small {t a : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) {n : ℕ} (h : a ≤ n) :
    t ^ n ≤ t ^ a := by
  rw [← Real.rpow_natCast t n]; exact Real.rpow_le_rpow_of_exponent_ge ht ht1 h

section Sums

variable {A' : Finset (Torus3D L)} {D : Matrix (Torus3D L) (Torus3D L) ℂ}
  {Succ : Finset (Finset (Torus3D L))} {near : Finset (Torus3D L) → Torus3D L → Prop}
  {Rl : Finset (Torus3D L) → Finset (Torus3D L)}
  {δ : Finset (Torus3D L) → Matrix (Torus3D L) (Torus3D L) ℂ} {κ ν C t : ℝ}

/-- Square and fourth sums of the error, and its size. -/
lemma err_sums (hν : 0 < ν) (hκ : 0 ≤ κ) (hκt : κ * (1 + Zsum ν) ≤ t ^ (10 : ℕ))
    {i : Torus3D L} (S : Finset (Torus3D L)) {e : Torus3D L → ℝ} (he0 : ∀ j ∈ S, 0 ≤ e j)
    (he : ∀ j ∈ S, e j ≤ κ * Real.exp (-(ν * dR i j))) :
    (∀ j ∈ S, e j ≤ t ^ (10 : ℕ)) ∧ ∑ j ∈ S, e j ^ 2 ≤ t ^ (20 : ℕ) ∧
      ∑ j ∈ S, e j ^ 4 ≤ t ^ (40 : ℕ) := by
  have hZ := (Zsum_pos hν).le
  have hκ1 : κ ≤ t ^ (10 : ℕ) := by nlinarith
  have hκZ : κ * Zsum ν ≤ t ^ (10 : ℕ) := by nlinarith
  have h10 : (0 : ℝ) ≤ t ^ (10 : ℕ) := hκ.trans hκ1
  have h1 : ∀ j ∈ S, e j ≤ t ^ (10 : ℕ) := fun j hj => by
    refine (he j hj).trans ((mul_le_of_le_one_right hκ (Real.exp_le_one_iff.2 ?_)).trans hκ1)
    have := mul_nonneg hν.le (dR_nonneg i j); linarith
  have hsum : ∑ j ∈ S, e j ≤ t ^ (10 : ℕ) := by
    calc ∑ j ∈ S, e j ≤ ∑ j ∈ S, κ * Real.exp (-(ν * dR i j)) := Finset.sum_le_sum he
      _ = κ * expSum ν S i := by unfold expSum; rw [Finset.mul_sum]
      _ ≤ κ * Zsum ν := mul_le_mul_of_nonneg_left (expSum_le_Zsum hν S i) hκ
      _ ≤ _ := hκZ
  refine ⟨h1, ?_, ?_⟩
  · calc ∑ j ∈ S, e j ^ 2 ≤ ∑ j ∈ S, t ^ (10 : ℕ) * e j := Finset.sum_le_sum fun j hj => by
          rw [sq]; exact mul_le_mul_of_nonneg_right (h1 j hj) (he0 j hj)
      _ = t ^ (10 : ℕ) * ∑ j ∈ S, e j := (Finset.mul_sum _ _ _).symm
      _ ≤ t ^ (10 : ℕ) * t ^ (10 : ℕ) := mul_le_mul_of_nonneg_left hsum h10
      _ = _ := by ring
  · calc ∑ j ∈ S, e j ^ 4 ≤ ∑ j ∈ S, (t ^ (10 : ℕ)) ^ 3 * e j := Finset.sum_le_sum fun j hj => by
          rw [pow_succ (e j) 3]
          exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (he0 j hj) (h1 j hj) 3) (he0 j hj)
      _ = (t ^ (10 : ℕ)) ^ 3 * ∑ j ∈ S, e j := (Finset.mul_sum _ _ _).symm
      _ ≤ (t ^ (10 : ℕ)) ^ 3 * t ^ (10 : ℕ) := mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = _ := by ring

lemma norm_sq_split (x y : ℂ) : ‖x‖ ^ 2 ≤ 2 * ‖y‖ ^ 2 + 2 * ‖x - y‖ ^ 2 := by
  have h : ‖x‖ ≤ ‖y‖ + ‖x - y‖ := by
    calc ‖x‖ = ‖y + (x - y)‖ := by congr 1; ring
      _ ≤ _ := norm_add_le _ _
  nlinarith [norm_nonneg x, sq_nonneg (‖y‖ - ‖x - y‖)]

lemma norm_four_split (x y : ℂ) : ‖x‖ ^ 4 ≤ 8 * ‖y‖ ^ 4 + 8 * ‖x - y‖ ^ 4 := by
  have h := norm_sq_split x y
  have h2 := pow_le_pow_left₀ (sq_nonneg ‖x‖) h 2
  nlinarith [sq_nonneg (‖y‖ ^ 2 - ‖x - y‖ ^ 2)]

omit [NeZero L] in
lemma sum_ite_pow {R S : Finset (Torus3D L)} (hR : R ⊆ S) (f : Torus3D L → ℂ) {n : ℕ} (hn : n ≠ 0) :
    ∑ j ∈ S, ‖(if j ∈ R then f j else 0)‖ ^ n = ∑ j ∈ R, ‖f j‖ ^ n := by
  rw [← Finset.sum_subset hR]
  · exact Finset.sum_congr rfl fun j hj => by rw [ite_eq_left hj]
  · intro j _ hj; rw [ite_eq_right hj]; simp [hn]

/-- **H1, row square sum.** -/
theorem LocalRows.row_sq (h : LocalRows A' D Succ near Rl δ κ ν)
    (hb : ∀ B ∈ Succ, LocalBounds (Rl B) (δ B) C t) (hC : 0 ≤ C) (ht : 0 < t) (ht1 : t ≤ 1)
    (hν : 0 < ν) (hκ : 0 ≤ κ) (hκt : κ * (1 + Zsum ν) ≤ t ^ (10 : ℕ)) {i : Torus3D L} (hi : i ∈ A') :
    t * ∑ j ∈ A', ‖D i j‖ ^ 2 ≤ (2 * C + 2) * t ^ Freedman.sPar := by
  have hs : t ^ (21 : ℕ) ≤ t ^ Freedman.sPar :=
    pow_le_rpow_small ht ht1 (by unfold Freedman.sPar; norm_num)
  have h0 : 0 ≤ t ^ Freedman.sPar := Real.rpow_nonneg ht.le _
  rcases h i hi with ⟨-, h1⟩ | ⟨B, hB, -, hiR, hsub, h1⟩
  · have h2 := (err_sums hν hκ hκt A' (fun j _ => norm_nonneg (D i j)) h1).2.1
    have h3 := mul_le_mul_of_nonneg_left h2 ht.le
    have h4 : t * t ^ (20 : ℕ) = t ^ (21 : ℕ) := by ring
    nlinarith [mul_nonneg hC h0]
  · have h2 := (err_sums hν hκ hκt A' (fun j _ => norm_nonneg _) h1).2.1
    have h3 := mul_le_mul_of_nonneg_left h2 ht.le
    have h4 : t * t ^ (20 : ℕ) = t ^ (21 : ℕ) := by ring
    have h5 := (hb B hB).l2 i hiR
    have h6 : ∑ j ∈ A', ‖D i j‖ ^ 2 ≤ 2 * ∑ j ∈ Rl B, ‖δ B i j‖ ^ 2 +
        2 * ∑ j ∈ A', ‖D i j - (if j ∈ Rl B then δ B i j else 0)‖ ^ 2 := by
      rw [← sum_ite_pow hsub (δ B i) two_ne_zero, Finset.mul_sum, Finset.mul_sum,
        ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun j _ => norm_sq_split _ _
    have h7 := mul_le_mul_of_nonneg_left h6 ht.le
    linarith

/-- **Row fourth sum.** -/
theorem LocalRows.row_four (h : LocalRows A' D Succ near Rl δ κ ν)
    (hb : ∀ B ∈ Succ, LocalBounds (Rl B) (δ B) C t) (hC : 0 ≤ C) (ht : 0 < t) (ht1 : t ≤ 1)
    (hν : 0 < ν) (hκ : 0 ≤ κ) (hκt : κ * (1 + Zsum ν) ≤ t ^ (10 : ℕ)) {i : Torus3D L} (hi : i ∈ A') :
    t ^ 2 * ∑ j ∈ A', ‖D i j‖ ^ 4 ≤
      (8 * C + 8) * (t ^ (Freedman.sPar / 2) * t ^ ((1 + Freedman.deltaPar) / 4)) ^ 4 := by
  set X : ℝ := (t ^ (Freedman.sPar / 2) * t ^ ((1 + Freedman.deltaPar) / 4)) ^ 4 with hX
  have h0 : 0 ≤ X := by positivity
  have hs : t ^ (42 : ℕ) ≤ X := by
    rw [hX, ← Real.rpow_add ht, ← Real.rpow_natCast (t ^ _) 4, ← Real.rpow_mul ht.le]
    exact pow_le_rpow_small ht ht1 (by unfold Freedman.sPar Freedman.deltaPar; norm_num)
  rcases h i hi with ⟨-, h1⟩ | ⟨B, hB, -, hiR, hsub, h1⟩
  · have h2 := (err_sums hν hκ hκt A' (fun j _ => norm_nonneg (D i j)) h1).2.2
    have h3 := mul_le_mul_of_nonneg_left h2 (sq_nonneg t)
    have h4 : t ^ 2 * t ^ (40 : ℕ) = t ^ (42 : ℕ) := by ring
    nlinarith [mul_nonneg hC h0]
  · have h2 := (err_sums hν hκ hκt A' (fun j _ => norm_nonneg _) h1).2.2
    have h3 := mul_le_mul_of_nonneg_left h2 (sq_nonneg t)
    have h4 : t ^ 2 * t ^ (40 : ℕ) = t ^ (42 : ℕ) := by ring
    have h5 := (hb B hB).l4 i hiR
    have h6 : ∑ j ∈ A', ‖D i j‖ ^ 4 ≤ 8 * ∑ j ∈ Rl B, ‖δ B i j‖ ^ 4 +
        8 * ∑ j ∈ A', ‖D i j - (if j ∈ Rl B then δ B i j else 0)‖ ^ 4 := by
      rw [← sum_ite_pow hsub (δ B i) four_ne_zero, Finset.mul_sum, Finset.mul_sum,
        ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun j _ => norm_four_split _ _
    have h7 := mul_le_mul_of_nonneg_left h6 (sq_nonneg t)
    linarith

/-- **Weighted change at distance `≤ t^-3`.** -/
theorem LocalRows.spatial (h : LocalRows A' D Succ near Rl δ κ ν)
    (hb : ∀ B ∈ Succ, LocalBounds (Rl B) (δ B) C t) (hC : 0 ≤ C) (ht : 0 < t) (ht1 : t ≤ 1)
    (hν : 0 < ν) (hκ : 0 ≤ κ) (hκt : κ * (1 + Zsum ν) ≤ t ^ (10 : ℕ)) {i j : Torus3D L} (hi : i ∈ A')
    (hj : j ∈ A') (hd : dR i j ≤ t ^ (-3 : ℝ)) :
    (1 + dR i j) ^ Freedman.betaPar * ‖D i j‖ ≤ (C + 2) * t ^ (Freedman.sPar / 2) := by
  have hd0 := dR_nonneg i j
  have hβ1 : Freedman.betaPar ≤ 1 := by unfold Freedman.betaPar; norm_num
  have hw : (1 + dR i j) ^ Freedman.betaPar ≤ 2 * t ^ (-3 : ℝ) := by
    have h1 : (1 + dR i j) ^ Freedman.betaPar ≤ (1 + dR i j) ^ (1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) hβ1
    have h2 : (1 : ℝ) ≤ t ^ (-3 : ℝ) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos ht ht1 (by norm_num)
    rw [Real.rpow_one] at h1; linarith
  have hw0 : 0 ≤ (1 + dR i j) ^ Freedman.betaPar := by positivity
  have hs0 : 0 ≤ t ^ (Freedman.sPar / 2) := Real.rpow_nonneg ht.le _
  have hsm : (1 + dR i j) ^ Freedman.betaPar * t ^ (10 : ℕ) ≤ 2 * t ^ (Freedman.sPar / 2) := by
    calc _ ≤ 2 * t ^ (-3 : ℝ) * t ^ (10 : ℕ) := mul_le_mul_of_nonneg_right hw (by positivity)
      _ = 2 * t ^ ((7 : ℕ) : ℝ) := by
          rw [mul_assoc, ← Real.rpow_natCast t 10, ← Real.rpow_add ht]; norm_num
      _ ≤ _ := by
          rw [Real.rpow_natCast]
          exact mul_le_mul_of_nonneg_left
            (pow_le_rpow_small ht ht1 (by unfold Freedman.sPar; norm_num)) (by norm_num)
  rcases h i hi with ⟨-, h1⟩ | ⟨B, hB, -, hiR, hsub, h1⟩
  · have h2 := (err_sums hν hκ hκt A' (fun j _ => norm_nonneg (D i j)) h1).1 j hj
    have := mul_le_mul_of_nonneg_left h2 hw0
    nlinarith [mul_nonneg hC hs0]
  · have h2 := (err_sums hν hκ hκt A' (fun j _ => norm_nonneg _) h1).1 j hj
    by_cases hjR : j ∈ Rl B
    · rw [ite_eq_left hjR] at h2
      have h3 := (hb B hB).sp i hiR j hjR hd
      have h4 : ‖D i j‖ ≤ ‖δ B i j‖ + ‖D i j - δ B i j‖ := by
        calc ‖D i j‖ = ‖δ B i j + (D i j - δ B i j)‖ := by congr 1; ring
          _ ≤ _ := norm_add_le _ _
      have h5 := mul_le_mul_of_nonneg_left (h4.trans (add_le_add le_rfl h2)) hw0
      rw [mul_add] at h5
      linarith
    · rw [ite_eq_right hjR, sub_zero] at h2
      have := mul_le_mul_of_nonneg_left h2 hw0
      nlinarith [mul_nonneg hC hs0]

/-- **Diagonal change.** -/
theorem LocalRows.diag (h : LocalRows A' D Succ near Rl δ κ ν)
    (hb : ∀ B ∈ Succ, LocalBounds (Rl B) (δ B) C t) (hC : 0 ≤ C) (ht : 0 < t) (ht1 : t ≤ 1)
    (hν : 0 < ν) (hκ : 0 ≤ κ) (hκt : κ * (1 + Zsum ν) ≤ t ^ (10 : ℕ)) {i : Torus3D L} (hi : i ∈ A') :
    ‖D i i‖ ≤ (C + 2) * t ^ (Freedman.sPar / 2) := by
  have hz : dR i i = 0 := by unfold dR; rw [torusL1Dist_self]; simp
  have h1 := h.spatial hb hC ht ht1 hν hκ hκt hi hi (by rw [hz]; positivity)
  rw [hz] at h1; simpa using h1

/-- **H2, square mass in a set of diameter `≤ t^-5`.** Distinct cores are too far apart to be both
near such a set. -/
theorem LocalRows.cube_sq (h : LocalRows A' D Succ near Rl δ κ ν)
    (huniq : ∀ B ∈ Succ, ∀ B' ∈ Succ, ∀ i i', near B i → near B' i' → dR i i' ≤ t ^ (-5 : ℝ) → B = B')
    (hb : ∀ B ∈ Succ, LocalBounds (Rl B) (δ B) C t) (hC : 0 ≤ C) (ht : 0 < t) (ht1 : t ≤ 1)
    (hν : 0 < ν) (hκ : 0 ≤ κ) (hκt : κ * (1 + Zsum ν) ≤ t ^ (10 : ℕ)) (Qc : Finset (Torus3D L))
    (hQ : ∀ x ∈ Qc, ∀ y ∈ Qc, (torusL1Dist L x y : ℝ) ≤ t ^ (-5 : ℝ)) :
    t * ∑ i ∈ A' ∩ Qc, ∑ j ∈ A' ∩ Qc, ‖D i j‖ ^ 2 ≤
      (2 * C + 54) * t ^ (-(1 + (1 / 2 : ℝ) * Freedman.deltaPar)) := by
  classical
  set S := A' ∩ Qc with hS
  have hSA : S ⊆ A' := Finset.inter_subset_left
  set Y : ℝ := t ^ (-(1 + (1 / 2 : ℝ) * Freedman.deltaPar)) with hY
  have hY1 : 1 ≤ Y := Real.one_le_rpow_of_pos_of_le_one_of_nonpos ht ht1
    (by unfold Freedman.deltaPar; norm_num)
  have h51 : (1 : ℝ) ≤ t ^ (-5 : ℝ) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos ht ht1 (by norm_num)
  -- number of sites
  have hcard : (S.card : ℝ) * t ^ (20 : ℕ) ≤ 27 := by
    rcases S.eq_empty_or_nonempty with he | ⟨x0, hx0⟩
    · rw [he]; simp
    · have hsub : S ⊆ Finset.univ.filter fun y : Torus3D L =>
          torusL1Dist L x0 y ≤ Nat.floor (t ^ (-5 : ℝ)) := fun y hy =>
        Finset.mem_filter.2 ⟨Finset.mem_univ y, Nat.le_floor
          (hQ x0 (Finset.mem_inter.1 hx0).2 y (Finset.mem_inter.1 hy).2)⟩
      have h1 : S.card ≤ (2 * Nat.floor (t ^ (-5 : ℝ)) + 1) ^ 3 :=
        (Finset.card_le_card hsub).trans (card_torus_l1_ball_le x0 _)
      have h2 : (S.card : ℝ) ≤ (2 * (Nat.floor (t ^ (-5 : ℝ)) : ℝ) + 1) ^ 3 := by exact_mod_cast h1
      have h3 : (Nat.floor (t ^ (-5 : ℝ)) : ℝ) ≤ t ^ (-5 : ℝ) := Nat.floor_le (by positivity)
      have h4 : (S.card : ℝ) ≤ (3 * t ^ (-5 : ℝ)) ^ 3 :=
        h2.trans (pow_le_pow_left₀ (by positivity) (by linarith) 3)
      have h5 : (3 * t ^ (-5 : ℝ)) ^ 3 * t ^ (20 : ℕ) = 27 * t ^ (5 : ℕ) := by
        have h6 : t ^ (-5 : ℝ) = (t ^ (5 : ℕ))⁻¹ := by
          rw [Real.rpow_neg ht.le]; congr 1; exact_mod_cast Real.rpow_natCast t 5
        rw [h6]; field_simp; ring
      have h7 := mul_le_mul_of_nonneg_right h4 (by positivity : (0 : ℝ) ≤ t ^ (20 : ℕ))
      have h8 : t ^ (5 : ℕ) ≤ 1 := pow_le_one₀ ht.le ht1
      linarith
  -- the error part of one row
  have herr : ∀ {i : Torus3D L} {e : Torus3D L → ℝ}, (∀ j ∈ A', 0 ≤ e j) →
      (∀ j ∈ A', e j ≤ κ * Real.exp (-(ν * dR i j))) → ∑ j ∈ S, e j ^ 2 ≤ t ^ (20 : ℕ) :=
    fun h0 h1 => (err_sums hν hκ hκt S (fun j hj => h0 j (hSA hj)) fun j hj => h1 j (hSA hj)).2.1
  by_cases hex : ∃ i ∈ S, ∃ B ∈ Succ, near B i
  · obtain ⟨i0, hi0, B, hB, hn0⟩ := hex
    have hrow : ∀ i ∈ S, ∑ j ∈ S, ‖D i j‖ ^ 2 ≤
        2 * (if i ∈ Rl B then ∑ j ∈ Rl B, ‖δ B i j‖ ^ 2 else 0) + 2 * t ^ (20 : ℕ) := fun i hi => by
      rcases h i (hSA hi) with ⟨-, h1⟩ | ⟨B', hB', hn, hiR, hsub, h1⟩
      · have h2 := herr (fun j _ => norm_nonneg (D i j)) h1
        have h3 : 0 ≤ (if i ∈ Rl B then ∑ j ∈ Rl B, ‖δ B i j‖ ^ 2 else 0) := by
          split_ifs <;> positivity
        have : (0 : ℝ) ≤ t ^ (20 : ℕ) := by positivity
        linarith
      · have hBB : B' = B := huniq B' hB' B hB i i0 hn hn0
          (hQ i (Finset.mem_inter.1 hi).2 i0 (Finset.mem_inter.1 hi0).2)
        subst hBB
        rw [ite_eq_left hiR]
        have h2 := herr (fun j _ => norm_nonneg _) h1
        have h3 : ∑ j ∈ S, ‖(if j ∈ Rl B' then δ B' i j else 0)‖ ^ 2 ≤ ∑ j ∈ Rl B', ‖δ B' i j‖ ^ 2 := by
          rw [← sum_ite_pow hsub (δ B' i) two_ne_zero]
          exact Finset.sum_le_sum_of_subset_of_nonneg hSA fun _ _ _ => by positivity
        calc ∑ j ∈ S, ‖D i j‖ ^ 2 ≤ ∑ j ∈ S, (2 * ‖(if j ∈ Rl B' then δ B' i j else 0)‖ ^ 2 +
              2 * ‖D i j - (if j ∈ Rl B' then δ B' i j else 0)‖ ^ 2) :=
              Finset.sum_le_sum fun j _ => norm_sq_split _ _
          _ = 2 * ∑ j ∈ S, ‖(if j ∈ Rl B' then δ B' i j else 0)‖ ^ 2 +
              2 * ∑ j ∈ S, ‖D i j - (if j ∈ Rl B' then δ B' i j else 0)‖ ^ 2 := by
              rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
          _ ≤ _ := by linarith
    have hsum1 : ∑ i ∈ S, (if i ∈ Rl B then ∑ j ∈ Rl B, ‖δ B i j‖ ^ 2 else 0) ≤
        ∑ i ∈ Rl B, ∑ j ∈ Rl B, ‖δ B i j‖ ^ 2 := by
      rw [← Finset.sum_filter]
      exact Finset.sum_le_sum_of_subset_of_nonneg (fun i hi => (Finset.mem_filter.1 hi).2)
        fun _ _ _ => by positivity
    have hsum2 : ∑ i ∈ S, ∑ j ∈ S, ‖D i j‖ ^ 2 ≤
        2 * ∑ i ∈ Rl B, ∑ j ∈ Rl B, ‖δ B i j‖ ^ 2 + 2 * ((S.card : ℝ) * t ^ (20 : ℕ)) := by
      refine (Finset.sum_le_sum hrow).trans ?_
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
      linarith
    have h1 := mul_le_mul_of_nonneg_left hsum2 ht.le
    have h2 := (hb B hB).hs
    have h3 : t * (2 * ((S.card : ℝ) * t ^ (20 : ℕ))) ≤ 54 * Y := by nlinarith
    linarith
  · push Not at hex
    have hrow : ∀ i ∈ S, ∑ j ∈ S, ‖D i j‖ ^ 2 ≤ t ^ (20 : ℕ) := fun i hi => by
      rcases h i (hSA hi) with ⟨-, h1⟩ | ⟨B', hB', hn, -⟩
      · exact herr (fun j _ => norm_nonneg (D i j)) h1
      · exact absurd hn (hex i hi B' hB')
    have h1 : ∑ i ∈ S, ∑ j ∈ S, ‖D i j‖ ^ 2 ≤ (S.card : ℝ) * t ^ (20 : ℕ) := by
      refine (Finset.sum_le_sum hrow).trans ?_
      rw [Finset.sum_const, nsmul_eq_mul]
    have h2 := mul_le_mul_of_nonneg_left (h1.trans hcard) ht.le
    nlinarith

/-- **Splitting of the diagonal change near a row**. -/
theorem LocalRows.diag_split (h : LocalRows A' D Succ near Rl δ κ ν)
    (huniq : ∀ B ∈ Succ, ∀ B' ∈ Succ, ∀ i i', near B i → near B' i' → dR i i' ≤ t ^ (-5 : ℝ) → B = B')
    (hb : ∀ B ∈ Succ, LocalBounds (Rl B) (δ B) C t) (hC : 0 ≤ C) (ht : 0 < t) (ht1 : t ≤ 1 / 2)
    (hν : 0 < ν) (hκ : 0 ≤ κ) (hκt : κ * (1 + Zsum ν) ≤ t ^ (10 : ℕ)) (i : Torus3D L) :
    ∃ a b : Torus3D L → ℂ, (∀ j, D j j = a j + b j) ∧
      (∀ j, ‖a j‖ ≤ 2 * C) ∧
      (∑ j ∈ A'.filter (fun j => dR i j ≤ t ^ (-3 : ℝ)), ‖a j‖ ^ 2 ≤
        C * t ^ (-(1 : ℝ) + Freedman.ePar - Freedman.nuPar)) ∧
      (∀ j ∈ A', dR i j ≤ t ^ (-3 : ℝ) →
        ‖b j‖ ≤ (C + 1) * t ^ ((31 / 100 : ℝ) * Freedman.deltaPar)) := by
  classical
  have ht1' : t ≤ 1 := by linarith
  have h10 : t ^ (10 : ℕ) ≤ t ^ ((31 / 100 : ℝ) * Freedman.deltaPar) :=
    pow_le_rpow_small ht ht1' (by unfold Freedman.deltaPar; norm_num)
  have hp0 : 0 ≤ t ^ ((31 / 100 : ℝ) * Freedman.deltaPar) := Real.rpow_nonneg ht.le _
  have hz : ∀ j : Torus3D L, dR j j = 0 := fun j => by unfold dR; rw [torusL1Dist_self]; simp
  have h35 : 2 * t ^ (-3 : ℝ) ≤ t ^ (-5 : ℝ) := by
    have h1 : t ^ (-3 : ℝ) = t ^ (2 : ℕ) * t ^ (-5 : ℝ) := by
      rw [← Real.rpow_natCast t 2, ← Real.rpow_add ht]; norm_num
    have h2 : t ^ 2 ≤ 1 / 4 := by nlinarith
    have h3 : 0 ≤ t ^ (-5 : ℝ) := Real.rpow_nonneg ht.le _
    rw [h1]; nlinarith
  by_cases hex : ∃ j ∈ A', dR i j ≤ t ^ (-3 : ℝ) ∧ ∃ B ∈ Succ, near B j
  · obtain ⟨j0, -, hj0, B, hB, hn0⟩ := hex
    obtain ⟨a, b, hab, ha, hbb⟩ := (hb B hB).split
    refine ⟨fun j => if near B j ∧ j ∈ Rl B then a j else 0, fun j => D j j - if near B j ∧ j ∈ Rl B then a j else 0,
      fun j => by ring, fun j => ?_, ?_, fun j hj hd => ?_⟩
    · dsimp only
      split_ifs with hjR'
      · have hjR := hjR'.2
        have h1 : a j = δ B j j - b j := by rw [hab j hjR]; ring
        have h2 := (hb B hB).sp j hjR j hjR (by rw [hz]; positivity)
        rw [hz, add_zero, Real.one_rpow, one_mul] at h2
        have h3 : t ^ (Freedman.sPar / 2) ≤ 1 :=
          Real.rpow_le_one ht.le ht1' (by unfold Freedman.sPar; norm_num)
        have h4 : t ^ ((31 / 100 : ℝ) * Freedman.deltaPar) ≤ 1 :=
          Real.rpow_le_one ht.le ht1' (by unfold Freedman.deltaPar; norm_num)
        rw [h1]
        refine (norm_sub_le _ _).trans ?_
        have h5 := hbb j hjR
        nlinarith
      · rw [norm_zero]; positivity
    · refine le_trans ?_ ha
      calc _ ≤ ∑ j ∈ (A'.filter fun j => dR i j ≤ t ^ (-3 : ℝ)).filter (fun j => near B j ∧ j ∈ Rl B),
            ‖a j‖ ^ 2 := by
            rw [Finset.sum_filter (s := A'.filter fun j => dR i j ≤ t ^ (-3 : ℝ))]
            exact le_of_eq (Finset.sum_congr rfl fun j _ => by
              change ‖(if near B j ∧ j ∈ Rl B then a j else 0)‖ ^ 2 = _
              by_cases hc : near B j ∧ j ∈ Rl B
              · rw [ite_eq_left hc, ite_eq_left hc]
              · rw [ite_eq_right hc, ite_eq_right hc]; simp)
        _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (fun j hj => (Finset.mem_filter.1 hj).2.2)
            fun _ _ _ => by positivity
    · dsimp only
      rcases h j hj with ⟨hnn, h1⟩ | ⟨B', hB', hn, hjR, hsub, h1⟩
      · have h2 := (err_sums hν hκ hκt A' (fun j' _ => norm_nonneg (D j j')) h1).1 j hj
        rw [ite_eq_right (fun hc => hnn ⟨B, hB, hc.1⟩), sub_zero]; nlinarith
      · have hBB : B' = B := huniq B' hB' B hB j j0 hn hn0 (by
          have h2 := dR_triangle j i j0
          rw [dR_comm j i] at h2; linarith)
        subst hBB
        have h2 := (err_sums hν hκ hκt A' (fun j' _ => norm_nonneg _) h1).1 j hj
        rw [ite_eq_left hjR] at h2
        rw [ite_eq_left ⟨hn, hjR⟩]
        have h3 : D j j - a j = (D j j - δ B' j j) + b j := by rw [hab j hjR]; ring
        rw [h3]
        refine (norm_add_le _ _).trans ?_
        have h4 := hbb j hjR
        nlinarith
  · refine ⟨0, fun j => D j j, fun j => by simp, fun j => by simp; positivity, ?_, fun j hj hd => ?_⟩
    · simp; positivity
    · rcases h j hj with ⟨-, h1⟩ | ⟨B', hB', hn, -⟩
      · have h2 := (err_sums hν hκ hκt A' (fun j' _ => norm_nonneg (D j j')) h1).1 j hj
        nlinarith
      · exact absurd ⟨j, hj, hd, B', hB', hn⟩ hex

end Sums

end

end Anderson3D.GapCRow
