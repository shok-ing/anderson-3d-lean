import Anderson3D.GapLocReset
import Anderson3D.GapLocEnt

/-!
# Entering inverses of a stored trial: uniform clock threshold

* `ent_num` discharges the numerical hypotheses of `GapLoc.ent_rows` and `GapLoc.ent_tail` with
  `X = t⁻¹`, `η = t^4900`, damping `c = t κ`, decay rate `t^2`, stored precision `D t^5000`, cut width
  `t^6000` and radii at least `t⁻⁴` in boxes of at most `t⁻²⁵` points, for `t` below a threshold
  depending only on `κ`, `D` and `C_met`.
-/

namespace Anderson3D.GapCCore

open Anderson3D Anderson3D.GapALegal Anderson3D.GapCRow Anderson3D.GapLoc

noncomputable section

/-- Absorption of a constant by one power of the clock. -/
lemma absorb {t F x : ℝ} {m n : ℕ} (ht : 0 < t) (ht1 : t ≤ 1) (hF : 0 ≤ F) (hFt : t * F ≤ 1)
    (hmn : n + 1 ≤ m) (h : x ≤ F * t ^ m) : x ≤ t ^ n := by
  have h1 : t ^ m ≤ t ^ (n + 1) := pow_le_pow_of_le_one ht.le ht1 hmn
  have h2 : (0 : ℝ) < t ^ n := pow_pos ht n
  calc x ≤ F * t ^ (n + 1) := h.trans (mul_le_mul_of_nonneg_left h1 hF)
    _ = (t * F) * t ^ n := by rw [pow_succ]; ring
    _ ≤ 1 * t ^ n := mul_le_mul_of_nonneg_right hFt h2.le
    _ = t ^ n := one_mul _

/-- `Zsum` at a rate `t^2 / k`. -/
lemma zsum_le {t k : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) (hk : 1 ≤ k) :
    Zsum (t ^ 2 / k) ≤ 8789 * k ^ 4 * (t⁻¹) ^ 8 := by
  have hk0 : 0 < k := by linarith
  have h0 : t ^ 2 / k ≤ 1 := by
    rw [div_le_one hk0]; nlinarith
  have h2 := one_add_Zsum_le (ν := t ^ 2 / k) (by positivity) h0
  have h3 : 8789 / (t ^ 2 / k) ^ 4 = 8789 * k ^ 4 * (t⁻¹) ^ 8 := by field_simp
  rw [h3] at h2; linarith

/-- Boundary term with the powers of the clock as letters. -/
lemma cut_aux {k u z D CN e Z m : ℝ} (hk : 0 ≤ k) (hz : 0 ≤ z) (hD : 0 ≤ D) (hCN : 0 ≤ CN)
    (he : e ≤ CN * z) (hZ : Z ≤ m * u ^ 8) (hZ0 : 0 ≤ Z) :
    k * u ^ 2 * (D * z + 12 * e) * Z ≤ k * (D + 12 * CN) * m * (u ^ 10 * z) := by
  calc k * u ^ 2 * (D * z + 12 * e) * Z ≤ k * u ^ 2 * (D * z + 12 * (CN * z)) * (m * u ^ 8) := by
        gcongr
    _ = _ := by ring

/-- Tail term with the powers of the clock as letters. -/
lemma tail_aux {k u z CN e Z m : ℝ} (hk : 0 ≤ k) (he0 : 0 ≤ e) (he : e ≤ CN * z) (hZ : Z ≤ m * u ^ 8)
    (hZ0 : 0 ≤ Z) : k * u ^ 2 * e ^ 2 * Z ≤ k * CN ^ 2 * m * (u ^ 10 * z ^ 2) := by
  calc k * u ^ 2 * e ^ 2 * Z ≤ k * u ^ 2 * (CN * z) ^ 2 * (m * u ^ 8) := by gcongr
    _ = _ := by ring

/-- Energy term with the powers of the clock as letters. -/
lemma var_aux {q u z : ℝ} (hq0 : 0 ≤ q) (hq : q ≤ u ^ 25) :
    2 * (q * (q ^ 2 * (Real.sqrt 2 * q * z)) ^ 2) ≤ 4 * (u ^ 175 * z ^ 2) := by
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  calc _ = 2 * Real.sqrt 2 ^ 2 * q ^ 7 * z ^ 2 := by ring
    _ = 4 * q ^ 7 * z ^ 2 := by rw [hs2]; ring
    _ ≤ 4 * (u ^ 25) ^ 7 * z ^ 2 := by gcongr
    _ = _ := by rw [← pow_mul]; ring

/-- Square of the boundary term. -/
lemma sq_aux {c A z Z m u : ℝ} (hc0 : 0 ≤ c) (hc : c ≤ A * z) (hZ : Z ≤ m * u ^ 8) (hZ0 : 0 ≤ Z) :
    2 * (c ^ 2 * Z) ≤ 2 * (A ^ 2 * m) * (u ^ 8 * z ^ 2) := by
  calc 2 * (c ^ 2 * Z) ≤ 2 * ((A * z) ^ 2 * (m * u ^ 8)) := by gcongr
    _ = _ := by ring

/-- Tail of a row, numbers. -/
lemma tail_num {t κ E F CN : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) (hκ : 0 < κ)
    (hF : F = 36 / κ ^ 2 * CN ^ 2 * 8789) (hFt : t * F ≤ 1) (hE0 : 0 ≤ E)
    (hE : E ≤ CN * t ^ (5000 : ℕ)) : (6 / (t * κ) * E) ^ 2 * Zsum (t ^ 2) ≤ t ^ 9796 := by
  have hg : (6 / (t * κ)) ^ 2 = 36 / κ ^ 2 * (t⁻¹) ^ 2 := by field_simp; norm_num
  have hZ := zsum_le ht ht1 (le_refl (1 : ℝ))
  rw [div_one, one_pow, mul_one] at hZ
  have hZ0 : 0 ≤ Zsum (t ^ 2) := (Zsum_pos (by positivity)).le
  have e2 : (t⁻¹) ^ 10 * t ^ (9990 + 10) = t ^ 9990 := inv_pow_mul_pow ht 10 9990
  refine absorb (m := 9990) (F := F) ht ht1 (by rw [hF]; positivity) hFt (by norm_num) ?_
  rw [mul_pow, hg]
  refine (tail_aux (by positivity) hE0 hE hZ hZ0).trans (le_of_eq ?_)
  rw [← pow_mul, hF, ← e2]

/-- Boundary term, numbers. -/
lemma cut_num {t κ D CN R A : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) (hκ : 0 < κ) (hD : 0 ≤ D)
    (hCN : 0 ≤ CN) (hA : A = 36 / κ ^ 2 * (D + 12 * CN) * (8789 * 4 ^ 4))
    (hE : Real.exp (-(t ^ 2 / 2 * R)) ≤ CN * t ^ (5000 : ℕ)) :
    cutErr (6 / (t * κ)) (t ^ 2) (D * t ^ (5000 : ℕ)) R ≤ A * t ^ 4990 := by
  have hg : (6 / (t * κ)) ^ 2 = 36 / κ ^ 2 * (t⁻¹) ^ 2 := by field_simp; norm_num
  have hZ1 := zsum_le ht ht1 (show (1 : ℝ) ≤ 4 by norm_num)
  have hZ10 : 0 ≤ Zsum (t ^ 2 / 4) := (Zsum_pos (by positivity)).le
  have e1 : (t⁻¹) ^ 10 * t ^ (4990 + 10) = t ^ 4990 := inv_pow_mul_pow ht 10 4990
  unfold cutErr
  rw [hg]
  refine (cut_aux (by positivity) (pow_pos ht 5000).le hD hCN hE hZ1 hZ10).trans (le_of_eq ?_)
  rw [hA, ← e1]

/-- Boundary and energy terms, numbers. -/
lemma sum_num {t A F c q : ℝ} (ht : 0 < t) (ht1 : t ≤ 1)
    (hF : F = 2 * (A ^ 2 * (8789 * 2 ^ 4)) + 4) (hFt : t * F ≤ 1) (hc0 : 0 ≤ c)
    (hc : c ≤ A * t ^ 4990) (hq0 : 0 ≤ q) (hq : q ≤ (t⁻¹) ^ 25) :
    2 * (c ^ 2 * Zsum (t ^ 2 / 2)) +
      2 * (q * (q ^ 2 * (Real.sqrt 2 * q * t ^ (6000 : ℕ))) ^ 2) ≤ t ^ 9796 := by
  have hZ2 := zsum_le ht ht1 (show (1 : ℝ) ≤ 2 by norm_num)
  have hZ20 : 0 ≤ Zsum (t ^ 2 / 2) := (Zsum_pos (by positivity)).le
  have e2 : (t⁻¹) ^ 8 * t ^ (9972 + 8) = t ^ 9972 := inv_pow_mul_pow ht 8 9972
  have e3 : (t⁻¹) ^ 175 * t ^ (11825 + 175) = t ^ 11825 := inv_pow_mul_pow ht 175 11825
  refine absorb (m := 9972) (F := F) ht ht1 (by rw [hF]; positivity) hFt (by norm_num) ?_
  rw [hF, add_mul]
  refine add_le_add ((sq_aux hc0 hc hZ2 hZ20).trans (le_of_eq ?_)) ((var_aux hq0 hq).trans ?_)
  · rw [← pow_mul, ← e2]
  · rw [← pow_mul, show 6000 * 2 = 11825 + 175 by norm_num, e3]
    have := pow_le_pow_of_le_one ht.le ht1 (show 9972 ≤ 11825 by norm_num)
    linarith

/-- **Uniform threshold for the entering inverses.** -/
theorem ent_num (κ D C_met : ℝ) (hκ : 0 < κ) (hD : 0 ≤ D) (hC : 0 ≤ C_met) :
    ∃ t₀ : ℝ, 0 < t₀ ∧ t₀ ≤ 1 / 5 ∧ ∀ t : ℝ, 0 < t → t ≤ t₀ →
      ∀ b : ℝ, b = C_met * t ^ (-(103 / 100 : ℝ)) →
      t * κ ≤ 12 ∧ t ^ 2 ≤ t * κ / 48 ∧ 2 * t ^ 2 * b ≤ 1 ∧
      6 / (t * κ) ^ 2 ≤ ((t⁻¹) ^ 2) ^ 2 ∧ 6 / (t * κ) ≤ (t⁻¹) ^ 2 ∧
      D * t ^ (5000 : ℕ) ≤ t ^ (4900 : ℕ) ∧
      ∀ ρ : ℝ, (t⁻¹) ^ 4 ≤ ρ → 2 * b + 1 < ρ ∧
        (6 / (t * κ) * Real.exp (-(t ^ 2 / 2 * ρ))) ^ 2 * Zsum (t ^ 2) ≤
          ((t⁻¹) ^ 2 * t ^ (4900 : ℕ)) ^ 2 ∧
        ∀ q : ℝ, 0 ≤ q → q ≤ (t⁻¹) ^ 25 →
          2 * (cutErr (6 / (t * κ)) (t ^ 2) (D * t ^ (5000 : ℕ)) (ρ - (2 * b + 2)) ^ 2 *
              Zsum (t ^ 2 / 2)) +
            2 * (q * (q ^ 2 * (Real.sqrt 2 * q * t ^ (6000 : ℕ))) ^ 2) ≤
              ((t⁻¹) ^ 2 * t ^ (4900 : ℕ)) ^ 2 := by
  obtain ⟨CN, hCN, hexp⟩ := exp_small 5000
  obtain ⟨A, hA⟩ : ∃ A, A = 36 / κ ^ 2 * (D + 12 * CN) * (8789 * 4 ^ 4) := ⟨_, rfl⟩
  have hA0 : 0 < A := by rw [hA]; positivity
  obtain ⟨F, hF⟩ : ∃ F, F = 2 * (A ^ 2 * (8789 * 2 ^ 4)) + 4 := ⟨_, rfl⟩
  have hF0 : 0 < F := by rw [hF]; positivity
  obtain ⟨F', hF'⟩ : ∃ F', F' = 36 / κ ^ 2 * CN ^ 2 * 8789 := ⟨_, rfl⟩
  have hF'0 : 0 < F' := by rw [hF']; positivity
  refine ⟨min (1 / 5) (min (12 / κ) (min (κ / 48) (min ((1 / (2 * C_met + 1)) ^ 2)
    (min (1 / F) (min (1 / F') (min (κ ^ 2 / 6) (min (κ / 6) (1 / (D + 1))))))))),
    by positivity, min_le_left _ _, fun t ht htt b hb => ?_⟩
  simp only [le_min_iff] at htt
  obtain ⟨h5, h12, h48, hCt, hFt, hF't, h6, h6', hDt⟩ := htt
  rw [le_div_iff₀ hκ] at h12
  rw [le_div_iff₀ hF0] at hFt
  rw [le_div_iff₀ hF'0] at hF't
  rw [le_div_iff₀ (by positivity)] at hDt
  have ht1 : t ≤ 1 := by linarith
  have htu : t * t⁻¹ = 1 := mul_inv_cancel₀ ht.ne'
  have hu0 : 0 < t⁻¹ := by positivity
  have hu5 : 5 ≤ t⁻¹ := by nlinarith
  obtain ⟨g1, g2, -, -, -⟩ := reset_geo (c_r := 2 * κ) hC ht h5 (by linarith) hCt hb
  rw [show t * (2 * κ / 2) = t * κ by ring] at g1
  have hrhs : ((t⁻¹) ^ 2 * t ^ (4900 : ℕ)) ^ 2 = t ^ 9796 := by
    rw [show (4900 : ℕ) = 4898 + 2 by norm_num, inv_pow_mul_pow ht 2 4898, ← pow_mul]
  refine ⟨h12, g1, g2, ?_, ?_, absorb ht ht1 (F := D + 1) (m := 5000) (by positivity) hDt
    (by norm_num) (mul_le_mul_of_nonneg_right (by linarith) (by positivity)), fun ρ hρ => ?_⟩
  · have e : 6 / (t * κ) ^ 2 = 6 / κ ^ 2 * (t⁻¹) ^ 2 := by field_simp
    rw [e, ← pow_mul, show 2 * 2 = 2 + 2 by norm_num, pow_add]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    rw [div_le_iff₀ (by positivity)]
    rw [le_div_iff₀ (by norm_num)] at h6
    have h7 : 1 ≤ t⁻¹ := by linarith
    have h8 : 6 = (t * 6) * t⁻¹ := by rw [mul_right_comm, htu, one_mul]
    calc (6 : ℝ) = (t * 6) * t⁻¹ := h8
      _ ≤ κ ^ 2 * t⁻¹ := mul_le_mul_of_nonneg_right h6 hu0.le
      _ ≤ κ ^ 2 * (t⁻¹) ^ 2 := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity); nlinarith
      _ = (t⁻¹) ^ 2 * κ ^ 2 := mul_comm _ _
  · have e : 6 / (t * κ) = 6 / κ * t⁻¹ := by field_simp
    rw [e, sq]
    refine mul_le_mul_of_nonneg_right ?_ hu0.le
    rw [div_le_iff₀ hκ]
    calc (6 : ℝ) = t⁻¹ * (t * 6) := by rw [← mul_assoc, mul_comm t⁻¹ t, htu, one_mul]
      _ ≤ t⁻¹ * κ := mul_le_mul_of_nonneg_left (by linarith) hu0.le
  have h2b : 2 * b ≤ (t⁻¹) ^ 2 := by
    have h1 : (2 * t ^ 2 * b) * (t⁻¹) ^ 2 = 2 * b * (t * t⁻¹) ^ 2 := by ring
    rw [htu, one_pow, mul_one] at h1
    rw [← h1]; exact mul_le_of_le_one_left (by positivity) g2
  have hu2 : 25 ≤ (t⁻¹) ^ 2 := by nlinarith
  have h4 : 25 * (t⁻¹) ^ 2 ≤ (t⁻¹) ^ 4 := by
    rw [show (t⁻¹) ^ 4 = (t⁻¹) ^ 2 * (t⁻¹) ^ 2 by ring]
    exact mul_le_mul_of_nonneg_right hu2 (by positivity)
  have h4t : 1 / (4 * t) = t⁻¹ / 4 := by field_simp
  have hexp2 : ∀ R : ℝ, (t⁻¹) ^ 4 / 2 ≤ R → Real.exp (-(t ^ 2 / 2 * R)) ≤ CN * t ^ (5000 : ℕ) := by
    intro R hR
    refine (Real.exp_le_exp.2 (neg_le_neg ?_)).trans (hexp t ht)
    have h2 := mul_le_mul_of_nonneg_left hR (show 0 ≤ t ^ 2 / 2 by positivity)
    have h3 : t ^ 2 / 2 * ((t⁻¹) ^ 4 / 2) = (t⁻¹) ^ 2 / 4 := by
      calc t ^ 2 / 2 * ((t⁻¹) ^ 4 / 2) = (t * t⁻¹) ^ 2 * ((t⁻¹) ^ 2 / 4) := by ring
        _ = _ := by rw [htu]; ring
    rw [h4t]; nlinarith
  rw [hrhs]
  exact ⟨by linarith,
    tail_num ht ht1 hκ hF' hF't (Real.exp_pos _).le (hexp2 ρ (by linarith [pow_pos hu0 4])),
    fun q hq0 hq => sum_num ht ht1 hF hFt (cutErr_nonneg (by positivity) (by positivity))
      (cut_num ht ht1 hκ hD hCN.le hA (hexp2 _ (by linarith))) hq0 hq⟩

end

end Anderson3D.GapCCore
