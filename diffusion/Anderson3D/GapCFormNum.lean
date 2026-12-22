import Anderson3D.GapCFormCompare

/-!
# Part C: the relative error is `O(t^{s/2})`

`commitEps_le`: with cubes of side `~ t^{-4}` (`cubeR t`), at most `2 t^{-(1+e_h)}` deletions per cube,
`m₁ = C_H t^s` and `n₁ = C_H t^{-(1+δ/2)}`, the error `commitEps` is at most `C t^{s/2}` below a
clock threshold; `C` and the threshold depend only on `P` and `C_H`.
-/

namespace Anderson3D.GapCForm

open Anderson3D Anderson3D.StageState
open AndersonTools

noncomputable section

/-- Side parameter of the cubes. -/
def cubeR (t : ℝ) : ℕ := Nat.ceil (t ^ (-4 : ℝ))

lemma rpow_neg4 {t : ℝ} (ht : 0 < t) : t ^ (-4 : ℝ) = (t⁻¹) ^ 4 := by
  rw [Real.rpow_neg ht.le, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, inv_pow]

lemma cubeR_ge {t : ℝ} (ht : 0 < t) : (t⁻¹) ^ 4 ≤ (cubeR t : ℝ) := by
  rw [← rpow_neg4 ht]; exact Nat.le_ceil _

lemma cubeR_le {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) : (cubeR t : ℝ) ≤ 2 * (t⁻¹) ^ 4 := by
  have h1 : (cubeR t : ℝ) < t ^ (-4 : ℝ) + 1 := Nat.ceil_lt_add_one (Real.rpow_nonneg ht.le _)
  rw [rpow_neg4 ht] at h1
  have h2 : (1 : ℝ) ≤ (t⁻¹) ^ 4 := one_le_pow₀ ((one_le_inv₀ ht).mpr ht1)
  linarith

lemma cubeR_pos {t : ℝ} (ht : 0 < t) : 1 ≤ cubeR t :=
  Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (Real.rpow_pos_of_pos ht _)).ne'

/-- `1 / (1 - e^{-y}) ≤ 1 + 1/y`. -/
lemma inv_one_sub_exp_le {y : ℝ} (hy : 0 < y) : 1 / (1 - Real.exp (-y)) ≤ 1 + 1 / y := by
  have h1 : Real.exp (-y) ≤ 1 / (1 + y) := by
    rw [Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (by linarith) (by linarith [Real.add_one_le_exp y])
  have h2 : y / (1 + y) ≤ 1 - Real.exp (-y) := by
    have : 1 - 1 / (1 + y) = y / (1 + y) := by field_simp; ring
    linarith
  calc 1 / (1 - Real.exp (-y)) ≤ 1 / (y / (1 + y)) := one_div_le_one_div_of_le (by positivity) h2
    _ = 1 + 1 / y := by field_simp; ring

lemma farT_le {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) (R : ℕ) :
    farT c R ≤ 625000 * (c⁻¹) ^ 6 * Real.exp (-(c / 4 * (R : ℝ))) := by
  have hi : 1 ≤ c⁻¹ := (one_le_inv₀ hc).mpr hc1
  have h1 := inv_one_sub_exp_le (y := c / 2 / 2) (by positivity)
  have h2 : 1 / (1 - Real.exp (-(c / 2 / 2))) ≤ 5 * c⁻¹ := by
    refine h1.trans ?_
    have : 1 / (c / 2 / 2) = 4 * c⁻¹ := by field_simp; norm_num
    linarith
  have h3 : (1 + 12 / (c / 2)) ^ 3 ≤ (25 * c⁻¹) ^ 3 := by
    refine pow_le_pow_left₀ (by positivity) ?_ 3
    have : 12 / (c / 2) = 24 * c⁻¹ := by field_simp; norm_num
    linarith
  have h4 : 0 ≤ 1 / (1 - Real.exp (-(c / 2 / 2))) := by
    have : Real.exp (-(c / 2 / 2)) < 1 := Real.exp_lt_one_iff.2 (by linarith)
    have : 0 < 1 - Real.exp (-(c / 2 / 2)) := by linarith
    positivity
  have h5 := mul_le_mul h3 h2 h4 (by positivity)
  have h6 : 8 / c ^ 2 = 8 * (c⁻¹) ^ 2 := by field_simp
  unfold farT
  rw [h6, div_eq_mul_one_div ((1 + 12 / (c / 2)) ^ 3)]
  have h7 : c / 2 / 2 * (R : ℝ) = c / 4 * R := by ring
  rw [h7]
  calc _ ≤ 8 * (c⁻¹) ^ 2 * ((25 * c⁻¹) ^ 3 * (5 * c⁻¹) * Real.exp (-(c / 4 * (R : ℝ)))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h5 (Real.exp_pos _).le) (by positivity)
    _ = _ := by ring

lemma expT_le {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) (R : ℕ) :
    expT c R ≤ 625000 * (c⁻¹) ^ 6 * Real.exp (-(c / 4 * (R : ℝ))) := by
  have hi : 1 ≤ c⁻¹ := (one_le_inv₀ hc).mpr hc1
  have h1 := inv_one_sub_exp_le (y := c / 2) (by positivity)
  have h2 : 1 / (1 - Real.exp (-(c / 2))) ≤ 3 * c⁻¹ := by
    refine h1.trans ?_
    have : 1 / (c / 2) = 2 * c⁻¹ := by field_simp
    linarith
  have h3 : (1 + 12 / c) ^ 3 ≤ (13 * c⁻¹) ^ 3 := by
    refine pow_le_pow_left₀ (by positivity) ?_ 3
    rw [div_eq_mul_inv]; linarith
  have h4 : 0 ≤ 1 / (1 - Real.exp (-(c / 2))) := by
    have : Real.exp (-(c / 2)) < 1 := Real.exp_lt_one_iff.2 (by linarith)
    have : 0 < 1 - Real.exp (-(c / 2)) := by linarith
    positivity
  have h5 := mul_le_mul h3 h2 h4 (by positivity)
  have h6 : (13 * c⁻¹) ^ 3 * (3 * c⁻¹) ≤ 625000 * (c⁻¹) ^ 6 := by
    have : (c⁻¹) ^ 4 ≤ (c⁻¹) ^ 6 := pow_le_pow_right₀ hi (by norm_num)
    have h0 : 0 ≤ (c⁻¹) ^ 6 := by positivity
    calc _ = 6591 * (c⁻¹) ^ 4 := by ring
      _ ≤ _ := by linarith
  have h7 : Real.exp (-(c / 2 * (R : ℝ))) ≤ Real.exp (-(c / 4 * (R : ℝ))) :=
    Real.exp_le_exp.2 (by have : 0 ≤ c * (R : ℝ) := by positivity
                          linarith)
  unfold expT
  rw [div_eq_mul_one_div ((1 + 12 / c) ^ 3)]
  exact mul_le_mul (h5.trans h6) h7 (Real.exp_pos _).le (by positivity)

variable (P : ScaleParams)

/-- **The exponential parts are `O(t)`.** -/
lemma exp_parts_le : ∃ C : ℝ, 0 < C ∧ ∃ t₁ : ℝ, 0 < t₁ ∧ ∀ t : ℝ, 0 < t → t ≤ t₁ →
    t * decG t P.c_r (P.C_met * t ^ (-(103 / 100 : ℝ))) ^ 2 * farT (t * P.c_r / 24) (cubeR t) ≤ C * t ∧
    t * decG t P.c_r (P.C_met * t ^ (-(103 / 100 : ℝ))) ^ 2 * expT (t * P.c_r / 24) (cubeR t) ≤ C * t := by
  have hcr := P.hcr_pos; have hmet := P.hCmet_pos
  set a : ℝ := P.c_r / 192 with ha
  have ha0 : 0 < a := by positivity
  refine ⟨4 / P.c_r ^ 2 * (625000 * (24 / P.c_r) ^ 6) * (Nat.factorial 8 / a ^ 8), by positivity,
    min 1 (min (24 / P.c_r) (1 / (16 * P.C_met + 1))), by positivity, fun t ht htle => ?_⟩
  have ht1 : t ≤ 1 := htle.trans (min_le_left _ _)
  have ht2 : t ≤ 24 / P.c_r := htle.trans ((min_le_right _ _).trans (min_le_left _ _))
  have ht3 : t ≤ 1 / (16 * P.C_met + 1) := htle.trans ((min_le_right _ _).trans (min_le_right _ _))
  set u : ℝ := t⁻¹ with hu
  have hu0 : 0 < u := inv_pos.mpr ht
  have hu1 : 1 ≤ u := (one_le_inv₀ ht).mpr ht1
  have htu : t * u = 1 := mul_inv_cancel₀ ht.ne'
  have hu3 : 16 * P.C_met ≤ u := by
    have := (one_div_le_one_div_of_le ht ht3)
    rw [one_div_one_div, one_div] at this; linarith
  set c := t * P.c_r / 24 with hc
  have hc0 : 0 < c := by positivity
  have hc1 : c ≤ 1 := by rw [hc, div_le_one (by norm_num)]; rwa [le_div_iff₀ hcr] at ht2
  have hci : c⁻¹ = 24 / P.c_r * u := by rw [hc, hu]; field_simp
  -- the prefactor
  have hB : t * P.c_r / 24 * (P.C_met * t ^ (-(103 / 100 : ℝ))) ≤ P.c_r * P.C_met / 24 * u := by
    have h1 : t ^ (-(103 / 100 : ℝ)) ≤ t ^ (-2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_ge ht ht1 (by norm_num)
    have h2 : t ^ (-2 : ℝ) = u ^ 2 := by
      rw [Real.rpow_neg ht.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, hu, inv_pow]
    rw [h2] at h1
    calc _ ≤ t * P.c_r / 24 * (P.C_met * u ^ 2) := by gcongr
      _ = P.c_r * P.C_met / 24 * u * (t * u) := by ring
      _ = _ := by rw [htu, mul_one]
  have hg : t * decG t P.c_r (P.C_met * t ^ (-(103 / 100 : ℝ))) ^ 2 ≤
      4 / P.c_r ^ 2 * u * Real.exp (P.c_r * P.C_met / 12 * u) := by
    unfold decG
    rw [mul_pow, ← Real.exp_nat_mul]
    have h1 : t * (2 / (t * P.c_r)) ^ 2 = 4 / P.c_r ^ 2 * u := by rw [hu]; field_simp; norm_num
    rw [← mul_assoc, h1]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
    push_cast; linarith
  -- the exponentials
  have hexp : Real.exp (P.c_r * P.C_met / 12 * u) * Real.exp (-(c / 4 * (cubeR t : ℝ))) ≤
      Nat.factorial 8 / (a * u) ^ 8 := by
    rw [← Real.exp_add]
    have h1 : c / 4 * (cubeR t : ℝ) ≥ P.c_r / 96 * u ^ 3 := by
      calc c / 4 * (cubeR t : ℝ) ≥ c / 4 * u ^ 4 := by
            have := cubeR_ge ht; gcongr
        _ = P.c_r / 96 * u ^ 3 * (t * u) := by rw [hc]; ring
        _ = _ := by rw [htu, mul_one]
    have h2 : P.c_r * P.C_met / 12 * u ≤ P.c_r / 192 * u ^ 3 := by
      have h3 : 16 * P.C_met * u ≤ u ^ 3 := by nlinarith [mul_le_mul hu3 hu1 zero_le_one hu0.le]
      have := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ P.c_r / 192)
      linarith
    have h4 : u ≤ u ^ 3 := by nlinarith [mul_le_mul hu1 hu1 zero_le_one hu0.le]
    have h5 : a * u ≤ a * u ^ 3 := mul_le_mul_of_nonneg_left h4 ha0.le
    have h6 : P.c_r * P.C_met / 12 * u + -(c / 4 * (cubeR t : ℝ)) ≤ -(a * u) := by
      rw [ha] at h5 ⊢; linarith
    refine (Real.exp_le_exp.2 h6).trans ?_
    rw [Real.exp_neg, ← one_div, div_le_div_iff₀ (Real.exp_pos _) (by positivity), one_mul]
    have h7 := Real.pow_div_factorial_le_exp (a * u) (by positivity) 8
    rw [div_le_iff₀ (by positivity)] at h7
    linarith
  have hboth : ∀ T : ℝ, 0 ≤ T → T ≤ 625000 * (c⁻¹) ^ 6 * Real.exp (-(c / 4 * (cubeR t : ℝ))) →
      t * decG t P.c_r (P.C_met * t ^ (-(103 / 100 : ℝ))) ^ 2 * T ≤
        4 / P.c_r ^ 2 * (625000 * (24 / P.c_r) ^ 6) * (Nat.factorial 8 / a ^ 8) * t := fun T hT0 hT => by
    calc _ ≤ 4 / P.c_r ^ 2 * u * Real.exp (P.c_r * P.C_met / 12 * u) *
          (625000 * (c⁻¹) ^ 6 * Real.exp (-(c / 4 * (cubeR t : ℝ)))) :=
          mul_le_mul hg hT hT0 (by positivity)
      _ = 4 / P.c_r ^ 2 * u * (625000 * (c⁻¹) ^ 6) * (Real.exp (P.c_r * P.C_met / 12 * u) *
          Real.exp (-(c / 4 * (cubeR t : ℝ)))) := by ring
      _ ≤ 4 / P.c_r ^ 2 * u * (625000 * (c⁻¹) ^ 6) * (Nat.factorial 8 / (a * u) ^ 8) :=
          mul_le_mul_of_nonneg_left hexp (by positivity)
      _ = _ := by rw [hci, hu]; field_simp
  exact ⟨hboth _ (farT_nonneg hc0 _) (farT_le hc0 hc1 _), hboth _ (expT_nonneg hc0 _) (expT_le hc0 hc1 _)⟩

/-- Edge constants of a commit at clock `t`. -/
def e3 (C_H t t0 : ℝ) : ℝ :=
  eps3 (P.C_r ^ 2 * (C_H * t ^ Freedman.sPar)) (P.C_r ^ 2 * (C_H * t ^ (-(1 + Freedman.deltaPar / 2))))
    (4 * (P.C_r ^ 2 * (t * decG t P.c_r (P.C_met * t ^ (-(103 / 100 : ℝ))) ^ 2)))
    (t * P.c_r / 24) (t0 * t) (cubeR t)

/-- Edge constants of a commit at clock `t`, edges at deleted sites. -/
def e4 (t t0 : ℝ) : ℝ :=
  eps4 (P.C_r ^ 2 * (Real.sqrt (2 * t ^ (-(1 + Freedman.ehPar)) *
      ((3 / 4 : ℝ) * t ^ (1 + Freedman.deltaPar))) / P.c_A ^ 2 +
      t * decG t P.c_r (P.C_met * t ^ (-(103 / 100 : ℝ))) ^ 2 * expT (t * P.c_r / 24) (cubeR t)))
    (P.C_r ^ 2 * wardW P) (2 * t ^ (-(1 + Freedman.ehPar)))
    (P.C_r ^ 2 * (t * decG t P.c_r (P.C_met * t ^ (-(103 / 100 : ℝ))) ^ 2))
    (t * P.c_r / 24) (t0 * t) (cubeR t)

lemma third_split {A B x y : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) {t : ℝ} (ht : 0 < t) :
    (A * t ^ x) ^ (1 / 3 : ℝ) * (B * t ^ y) ^ (2 / 3 : ℝ) =
      A ^ (1 / 3 : ℝ) * B ^ (2 / 3 : ℝ) * t ^ (x / 3 + 2 * y / 3) := by
  rw [Real.mul_rpow hA (Real.rpow_nonneg ht.le _), Real.mul_rpow hB (Real.rpow_nonneg ht.le _),
    ← Real.rpow_mul ht.le, ← Real.rpow_mul ht.le, Real.rpow_add ht,
    show x * (1 / 3) = x / 3 by ring, show y * (2 / 3) = 2 * y / 3 by ring]
  ring

lemma lin3 {A T B' B K' F b C Ce : ℝ} (hT : 0 ≤ T) (h1 : b * B' ≤ B * T)
    (h2 : 4 * C ^ 2 * (b * (K' * F)) ≤ 4 * C ^ 2 * (Ce * T)) :
    3 * (A * T) + 3 / 2 * b * (2808000 * B' + 4 * (C ^ 2 * K') * F) ≤
      (3 * A + 3 / 2 * (2808000 * B + 4 * C ^ 2 * Ce) + 1) * T := by
  calc _ = 3 * (A * T) + 3 / 2 * (2808000 * (b * B') + 4 * C ^ 2 * (b * (K' * F))) := by ring
    _ ≤ 3 * (A * T) + 3 / 2 * (2808000 * (B * T) + 4 * C ^ 2 * (Ce * T)) + T := by linarith
    _ = _ := by ring

lemma lin4 {X M T B' B K' F b C Ce : ℝ} (h0 : C ^ 2 * X ≤ C ^ 2 * (M * T)) (h1 : b * B' ≤ B * T)
    (h2 : C ^ 2 * (b * (K' * F)) ≤ C ^ 2 * (Ce * T)) :
    3 * (C ^ 2 * X) + 3 / 2 * b * (2808000 * B' + C ^ 2 * K' * F) ≤
      (3 * (C ^ 2 * M) + 3 / 2 * (2808000 * B + C ^ 2 * Ce)) * T := by
  calc _ = 3 * (C ^ 2 * X) + 3 / 2 * (2808000 * (b * B') + C ^ 2 * (b * (K' * F))) := by ring
    _ ≤ 3 * (C ^ 2 * (M * T)) + 3 / 2 * (2808000 * (B * T) + C ^ 2 * (Ce * T)) := by linarith
    _ = _ := by ring

/-- **The relative error of the commit.** -/
theorem commitEps_le {C_H : ℝ} (hCH : 0 ≤ C_H) : ∃ C : ℝ, 0 < C ∧ ∃ t₁ : ℝ, 0 < t₁ ∧
    ∀ t t0 : ℝ, 0 < t → t ≤ t₁ → 0 < t0 → t0 ≤ 1 →
      commitEps P (e3 P C_H t t0) (e4 P t t0) ≤ C * t ^ (Freedman.sPar / 2) := by
  obtain ⟨Ce, hCe, t₁, ht₁, hexp⟩ := exp_parts_le P
  have hcA := P.hcA_pos
  have hCr : 0 < P.C_r := P.hcr_pos.trans_le P.hcr_le
  have hCb : 0 < P.C_broad := P.hcbroad_pos.trans_le P.hcbroad_le
  have hcb := P.hcbroad_pos
  have hW := wardW_nonneg P
  set A3 : ℝ := P.C_r ^ 2 * C_H with hA3
  have hA30 : 0 ≤ A3 := by positivity
  set B3 : ℝ := A3 ^ (1 / 3 : ℝ) * A3 ^ (2 / 3 : ℝ) with hB3
  have hB30 : 0 ≤ B3 := by positivity
  set A4 : ℝ := P.C_r ^ 2 * wardW P with hA4
  have hA40 : 0 ≤ A4 := by positivity
  set B4 : ℝ := A4 ^ (1 / 3 : ℝ) * (4 * A4) ^ (2 / 3 : ℝ) with hB4
  have hB40 : 0 ≤ B4 := by positivity
  set C3 : ℝ := 3 * A3 + 3 / 2 * (2808000 * B3 + 4 * P.C_r ^ 2 * Ce) + 1 with hC3
  set C4 : ℝ := 3 * (P.C_r ^ 2 * (2 / P.c_A ^ 2 + Ce)) + 3 / 2 * (2808000 * B4 + P.C_r ^ 2 * Ce) with hC4
  have hC30 : 0 < C3 := by positivity
  have hC40 : 0 ≤ C4 := by positivity
  refine ⟨(2 * Real.sqrt (C3 * P.c_broad⁻¹) + C3 + C4) * P.C_broad, by positivity, min 1 t₁,
    by positivity, fun t t0 ht htle ht0 ht01 => ?_⟩
  have ht1 : t ≤ 1 := htle.trans (min_le_left _ _)
  obtain ⟨hE1, hE2⟩ := hexp t ht (htle.trans (min_le_right _ _))
  set s := Freedman.sPar with hs
  have hmono : ∀ {x : ℝ}, s ≤ x → t ^ x ≤ t ^ s := fun h => Real.rpow_le_rpow_of_exponent_ge ht ht1 h
  have hts : t ≤ t ^ s := by
    have := hmono (x := 1) (by rw [hs]; unfold Freedman.sPar; norm_num)
    rwa [Real.rpow_one] at this
  have hts0 : 0 < t ^ s := Real.rpow_pos_of_pos ht _
  have hbt : t0 * t ≤ t := by nlinarith
  have hbt0 : 0 ≤ t0 * t := by positivity
  set K := t * decG t P.c_r (P.C_met * t ^ (-(103 / 100 : ℝ))) ^ 2 with hK
  have hc0 : 0 < t * P.c_r / 24 := by have := P.hcr_pos; positivity
  have hfar0 := farT_nonneg hc0 (cubeR t)
  have hKt : t0 * t * (K * farT (t * P.c_r / 24) (cubeR t)) ≤ Ce * t ^ s := by
    have h0 : 0 ≤ K * farT (t * P.c_r / 24) (cubeR t) := by positivity
    calc _ ≤ 1 * (Ce * t) := mul_le_mul (hbt.trans ht1) hE1 h0 zero_le_one
      _ ≤ _ := by rw [one_mul]; exact mul_le_mul_of_nonneg_left hts hCe.le
  have hlat : ∀ {B x : ℝ}, 0 ≤ B → s ≤ 1 + x → t0 * t * (B * t ^ x) ≤ B * t ^ s := fun {B x} hB hx => by
    have h0 : 0 ≤ B * t ^ x := mul_nonneg hB (Real.rpow_nonneg ht.le _)
    calc _ ≤ t * (B * t ^ x) := mul_le_mul_of_nonneg_right hbt h0
      _ = B * t ^ (1 + x) := by rw [Real.rpow_add ht, Real.rpow_one]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hmono hx) hB
  have h3 : e3 P C_H t t0 ≤ C3 * t ^ s := by
    unfold e3 eps3 edgeC
    rw [← mul_assoc (P.C_r ^ 2) C_H, ← mul_assoc (P.C_r ^ 2) C_H, ← hA3,
      third_split hA30 hA30 ht, ← hB3]
    have h1 := hlat (x := s / 3 + 2 * (-(1 + Freedman.deltaPar / 2)) / 3) hB30 (by
      rw [hs]; unfold Freedman.sPar Freedman.deltaPar; norm_num)
    have h2 := mul_le_mul_of_nonneg_left hKt (by positivity : 0 ≤ 4 * P.C_r ^ 2)
    rw [hC3]
    exact lin3 hts0.le h1 h2
  have h4 : e4 P t t0 ≤ C4 * t ^ s := by
    unfold e4 eps4 edgeC
    have hrw : 2 * (2 * t ^ (-(1 + Freedman.ehPar))) * (P.C_r ^ 2 * wardW P) =
        4 * A4 * t ^ (-(1 + Freedman.ehPar)) := by rw [hA4]; ring
    have hrw0 : P.C_r ^ 2 * wardW P = A4 * t ^ (0 : ℝ) := by rw [Real.rpow_zero, mul_one]
    rw [hrw, hrw0, third_split hA40 (by positivity) ht, ← hB4]
    have h1 := hlat (x := 0 / 3 + 2 * (-(1 + Freedman.ehPar)) / 3) hB40 (by
      rw [hs]; unfold Freedman.sPar Freedman.ehPar; norm_num)
    have h2 := mul_le_mul_of_nonneg_left hKt (sq_nonneg P.C_r)
    have hsq : Real.sqrt (2 * t ^ (-(1 + Freedman.ehPar)) * ((3 / 4 : ℝ) * t ^ (1 + Freedman.deltaPar))) ≤
        2 * t ^ s := by
      refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
      have h5 : 2 * t ^ (-(1 + Freedman.ehPar)) * ((3 / 4 : ℝ) * t ^ (1 + Freedman.deltaPar)) =
          3 / 2 * t ^ (-(1 + Freedman.ehPar) + (1 + Freedman.deltaPar)) := by
        rw [Real.rpow_add ht (-(1 + Freedman.ehPar)) (1 + Freedman.deltaPar)]; ring
      have h6 : (2 * t ^ s) ^ 2 = 4 * t ^ (s + s) := by rw [Real.rpow_add ht]; ring
      rw [h5, h6]
      have h7 : t ^ (-(1 + Freedman.ehPar) + (1 + Freedman.deltaPar)) ≤ t ^ (s + s) :=
        Real.rpow_le_rpow_of_exponent_ge ht ht1 (by
          rw [hs]; unfold Freedman.sPar Freedman.ehPar Freedman.deltaPar; norm_num)
      have h8 : 0 < t ^ (s + s) := Real.rpow_pos_of_pos ht _
      linarith
    have h9 : Real.sqrt (2 * t ^ (-(1 + Freedman.ehPar)) * ((3 / 4 : ℝ) * t ^ (1 + Freedman.deltaPar))) /
        P.c_A ^ 2 + K * expT (t * P.c_r / 24) (cubeR t) ≤ (2 / P.c_A ^ 2 + Ce) * t ^ s := by
      have h10 := div_le_div_of_nonneg_right hsq (by positivity : 0 ≤ P.c_A ^ 2)
      have h11 := hE2.trans (mul_le_mul_of_nonneg_left hts hCe.le)
      calc _ ≤ 2 * t ^ s / P.c_A ^ 2 + Ce * t ^ s := add_le_add h10 h11
        _ = _ := by ring
    have h12 := mul_le_mul_of_nonneg_left h9 (sq_nonneg P.C_r)
    rw [hC4]
    exact lin4 h12 h1 h2
  unfold commitEps
  have hsq : Real.sqrt (e3 P C_H t t0 * P.c_broad⁻¹) ≤
      Real.sqrt (C3 * P.c_broad⁻¹) * t ^ (s / 2) := by
    have h5 : t ^ (s / 2) = Real.sqrt (t ^ s) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul ht.le]; congr 1; ring
    rw [h5, ← Real.sqrt_mul (by positivity)]
    refine Real.sqrt_le_sqrt ?_
    have := mul_le_mul_of_nonneg_right h3 (inv_pos.mpr hcb).le
    linarith
  have hs2 : t ^ s ≤ t ^ (s / 2) := Real.rpow_le_rpow_of_exponent_ge ht ht1 (by
    rw [hs]; unfold Freedman.sPar; norm_num)
  have h6 := h3.trans (mul_le_mul_of_nonneg_left hs2 hC30.le)
  have h7 := h4.trans (mul_le_mul_of_nonneg_left hs2 hC40)
  calc _ ≤ ((2 * (Real.sqrt (C3 * P.c_broad⁻¹) * t ^ (s / 2)) + C3 * t ^ (s / 2) + C4 * t ^ (s / 2)) *
        P.C_broad) := mul_le_mul_of_nonneg_right (by linarith) hCb.le
    _ = _ := by ring

end

end Anderson3D.GapCForm
