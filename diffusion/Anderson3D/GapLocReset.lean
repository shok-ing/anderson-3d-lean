import Anderson3D.GapLocRstep
import Anderson3D.GapLocLayer
import Anderson3D.GapCRowSmall

/-!
# Stored reset, part 3: size of one step

With boxes of radius `⌈t⁻⁴⌉` and level cuts of width `t^6000` one box half-step
differs from the exact one by at most `t^5500`, for `t` below a threshold depending only on `c_r`,
`C_met` and the bound `M_1` of `A`.
-/

namespace Anderson3D.GapLoc

open scoped BigOperators Matrix
open Anderson3D Anderson3D.StageState Anderson3D.ResetGeom Anderson3D.GapALegal Anderson3D.GapCRow
open Anderson3D.SweepReset Anderson3D.GapAReset2 Anderson3D.ResetGeom.ResetParams
open AndersonTools

noncomputable section

lemma exp_small (N : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 0 < t → Real.exp (-(1 / (4 * t))) ≤ C * t ^ N := by
  refine ⟨(Nat.factorial N : ℝ) * 4 ^ N, by positivity, fun t ht => ?_⟩
  have h1 := Real.pow_div_factorial_le_exp (1 / (4 * t)) (by positivity) N
  have h2 : 0 < (1 / (4 * t)) ^ N / (Nat.factorial N : ℝ) := by positivity
  rw [Real.exp_neg]
  refine (inv_anti₀ h2 h1).trans (le_of_eq ?_)
  rw [inv_div, div_pow, one_pow, mul_pow]
  field_simp

/-- Radius of the boxes of a stored reset. -/
def resetRad (t : ℝ) : ℕ := ⌈(t⁻¹) ^ 4⌉₊

/-- Geometry of the boxes of a stored reset. -/
lemma reset_geo {c_r C_met t b : ℝ} (hC : 0 ≤ C_met) (ht : 0 < t) (h5 : t ≤ 1 / 5)
    (h96 : t ≤ c_r / 96) (hCt : t ≤ (1 / (2 * C_met + 1)) ^ 2)
    (hb : b = C_met * t ^ (-(103 / 100 : ℝ))) :
    t ^ 2 ≤ t * (c_r / 2) / 48 ∧ 2 * t ^ 2 * b ≤ 1 ∧ 2 * b + 1 < (resetRad t : ℝ) + 1 ∧
      (t⁻¹) ^ 4 / 2 ≤ (resetRad t : ℝ) + 1 - (2 * b + 2) ∧
      ((2 * resetRad t + 1 : ℕ) : ℝ) ^ 3 ≤ (t⁻¹) ^ 15 := by
  have ht1 : t ≤ 1 := by linarith
  have hνb : 2 * t ^ 2 * b ≤ 1 := by
    have h1 : t ^ 2 * t ^ (-(103 / 100 : ℝ)) = t ^ (97 / 100 : ℝ) := by
      rw [← Real.rpow_natCast t 2, ← Real.rpow_add ht]; norm_num
    have h2 : t ^ (97 / 100 : ℝ) ≤ t ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_ge ht ht1 (by norm_num)
    have h3 : t ^ (1 / 2 : ℝ) ≤ 1 / (2 * C_met + 1) := by
      rw [← Real.sqrt_eq_rpow]; exact Real.sqrt_le_iff.2 ⟨by positivity, hCt⟩
    calc 2 * t ^ 2 * b = 2 * C_met * (t ^ 2 * t ^ (-(103 / 100 : ℝ))) := by rw [hb]; ring
      _ ≤ 2 * C_met * (1 / (2 * C_met + 1)) :=
          mul_le_mul_of_nonneg_left (h1 ▸ h2.trans h3) (by positivity)
      _ ≤ 1 := by rw [mul_one_div, div_le_one (by positivity)]; linarith
  have hn1 : (t⁻¹) ^ 4 ≤ (resetRad t : ℝ) := Nat.le_ceil _
  have hn2 : (resetRad t : ℝ) ≤ (t⁻¹) ^ 4 + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  have htu : t * t⁻¹ = 1 := mul_inv_cancel₀ ht.ne'
  have hu0 : 0 < t⁻¹ := by positivity
  push_cast
  generalize t⁻¹ = u at *
  generalize (resetRad t : ℝ) = n at *
  have hu5 : 5 ≤ u := by nlinarith
  have h2b : 2 * b ≤ u ^ 2 := by
    have h1 : (2 * t ^ 2 * b) * u ^ 2 = 2 * b * (t * u) ^ 2 := by ring
    rw [htu, one_pow, mul_one] at h1
    rw [← h1]; exact mul_le_of_le_one_left (by positivity) hνb
  have hu2 : 25 ≤ u ^ 2 := by nlinarith
  have hu4 : u ^ 4 = u ^ 2 * u ^ 2 := by ring
  have h4 : 25 * u ^ 2 ≤ u ^ 4 := by rw [hu4]; exact mul_le_mul_of_nonneg_right hu2 (by positivity)
  refine ⟨by nlinarith, hνb, by linarith, by linarith, ?_⟩
  have h1 : 2 * n + 1 ≤ u ^ 5 := by
    have h3 : u ^ 5 = u * u ^ 4 := by ring
    rw [h3]; nlinarith
  calc (2 * n + 1) ^ 3 ≤ (u ^ 5) ^ 3 := pow_le_pow_left₀ (by linarith) h1 3
    _ = u ^ 15 := by rw [← pow_mul]

/-- The boundary part of a step. -/
lemma reset_cut {c_r t z e R : ℝ} (hc : 0 < c_r) (ht : 0 < t) (ht1 : t ≤ 1) (hz : 0 < z)
    (he : Real.exp (-(1 / (4 * t))) ≤ e * z) (he0 : 0 < e) (h1 : 1 ≤ t⁻¹)
    (hR : (t⁻¹) ^ 4 / 2 ≤ R) :
    cutErr (6 / (t * (c_r / 2))) (t ^ 2) 0 R ≤
      144 / c_r ^ 2 * 12 * e * (8789 * 256) * ((t⁻¹) ^ 10 * z) := by
  have htu : t * t⁻¹ = 1 := mul_inv_cancel₀ ht.ne'
  have h4 : 1 / (4 * t) = t⁻¹ / 4 := by field_simp
  have hexp : Real.exp (-(t ^ 2 / 2 * R)) ≤ e * z := by
    refine (Real.exp_le_exp.2 (neg_le_neg ?_)).trans he
    have h2 := mul_le_mul_of_nonneg_left hR (show 0 ≤ t ^ 2 / 2 by positivity)
    have h3 : t ^ 2 / 2 * ((t⁻¹) ^ 4 / 2) = (t⁻¹) ^ 2 / 4 := by
      calc t ^ 2 / 2 * ((t⁻¹) ^ 4 / 2) = (t * t⁻¹) ^ 2 * ((t⁻¹) ^ 2 / 4) := by ring
        _ = _ := by rw [htu]; ring
    rw [h4]; nlinarith
  have hZ : Zsum (t ^ 2 / 4) ≤ 8789 * 256 * (t⁻¹) ^ 8 := by
    have h2 := one_add_Zsum_le (ν := t ^ 2 / 4) (by positivity) (by nlinarith)
    have h3 : 8789 / (t ^ 2 / 4) ^ 4 = 8789 * 256 * (t⁻¹) ^ 8 := by field_simp; norm_num
    rw [h3] at h2; linarith
  have hZ0 : 0 ≤ Zsum (t ^ 2 / 4) := (Zsum_pos (by positivity)).le
  have hg : (6 / (t * (c_r / 2))) ^ 2 = 144 / c_r ^ 2 * (t⁻¹) ^ 2 := by field_simp; norm_num
  unfold cutErr
  rw [hg, zero_add]
  calc 144 / c_r ^ 2 * (t⁻¹) ^ 2 * (12 * Real.exp (-(t ^ 2 / 2 * R))) * Zsum (t ^ 2 / 4)
      ≤ 144 / c_r ^ 2 * (t⁻¹) ^ 2 * (12 * (e * z)) * (8789 * 256 * (t⁻¹) ^ 8) := by gcongr
    _ = _ := by ring

/-- The energy part of a step. -/
lemma reset_var {q u z : ℝ} (hq : 0 ≤ q) (hz : 0 ≤ z) (h : q ≤ u ^ 15) :
    ((1 + 12) * q) ^ 2 * (Real.sqrt 2 * q * z) ≤ 338 * (u ^ 45 * z) := by
  have hs2 : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_iff]; norm_num
  calc ((1 + 12) * q) ^ 2 * (Real.sqrt 2 * q * z) = 169 * Real.sqrt 2 * q ^ 3 * z := by ring
    _ ≤ 169 * 2 * (u ^ 15) ^ 3 * z := by gcongr
    _ = _ := by ring

lemma inv_pow_mul_pow {t : ℝ} (ht : 0 < t) (a k : ℕ) : (t⁻¹) ^ a * t ^ (k + a) = t ^ k := by
  rw [pow_add, mul_left_comm, ← mul_pow, inv_mul_cancel₀ ht.ne', one_pow, mul_one]

/-- **Size of one step.** -/
theorem reset_err (c_r C_met M_1 : ℝ) (hc : 0 < c_r) (hC : 0 ≤ C_met) :
    ∃ t₀ : ℝ, 0 < t₀ ∧ t₀ ≤ 1 / 5 ∧ ∀ t : ℝ, 0 < t → t ≤ t₀ →
      ∀ b : ℝ, b = C_met * t ^ (-(103 / 100 : ℝ)) →
      t * (c_r / 2) ≤ 12 ∧ t ^ 2 ≤ t * (c_r / 2) / 48 ∧ 2 * t ^ 2 * b ≤ 1 ∧
      2 * b + 1 < (resetRad t : ℝ) + 1 ∧
      ∀ q : ℝ, 0 ≤ q → q ≤ ((2 * resetRad t + 1 : ℕ) : ℝ) ^ 3 →
        M_1 ^ 2 * (((1 + 6 / (t * (c_r / 2)) * (t * c_r)) * q) ^ 2 * (Real.sqrt 2 * q * t ^ (6000 : ℕ)) +
          cutErr (6 / (t * (c_r / 2))) (t ^ 2) 0 ((resetRad t : ℝ) + 1 - (2 * b + 2))) ≤
            t ^ (5500 : ℕ) := by
  obtain ⟨CN, hCN, hexp⟩ := exp_small 5600
  obtain ⟨C₂, hC₂⟩ : ∃ C₂, C₂ = 144 / c_r ^ 2 * 12 * CN * (8789 * 256) := ⟨_, rfl⟩
  have hC₂0 : 0 < C₂ := by rw [hC₂]; positivity
  obtain ⟨F, hF⟩ : ∃ F, F = M_1 ^ 2 * (338 + C₂) + 1 := ⟨_, rfl⟩
  have hF0 : 0 < F := by rw [hF]; positivity
  refine ⟨min (1 / 5) (min (24 / c_r) (min (c_r / 96) (min ((1 / (2 * C_met + 1)) ^ 2) (1 / F)))),
    by positivity, min_le_left _ _, fun t ht htt b hb => ?_⟩
  simp only [le_min_iff] at htt
  obtain ⟨h5, h24, h96, hCt, hFt⟩ := htt
  rw [le_div_iff₀ hc] at h24
  rw [le_div_iff₀ hF0] at hFt
  have ht1 : t ≤ 1 := by linarith
  obtain ⟨g1, g2, g3, g4, g5⟩ := reset_geo hC ht h5 h96 hCt hb
  refine ⟨by linarith, g1, g2, g3, fun q hq0 hq => ?_⟩
  have hg1 : 6 / (t * (c_r / 2)) * (t * c_r) = 12 := by field_simp; norm_num
  rw [hg1]
  have hT1 := reset_var hq0 (pow_pos ht 6000).le (hq.trans g5)
  have hT2 := reset_cut hc ht ht1 (pow_pos ht 5600) (hexp t ht) hCN (one_le_inv₀ ht |>.2 ht1) g4
  have e1 : (t⁻¹) ^ 45 * t ^ (6000 : ℕ) = t ^ (5955 : ℕ) := inv_pow_mul_pow ht 45 5955
  have e2 : (t⁻¹) ^ 10 * t ^ (5600 : ℕ) = t ^ (5590 : ℕ) := inv_pow_mul_pow ht 10 5590
  rw [e1] at hT1
  rw [e2, ← hC₂] at hT2
  have h8 : t ^ (5955 : ℕ) ≤ t ^ (5590 : ℕ) := pow_le_pow_of_le_one ht.le ht1 (by norm_num)
  have h9 : t ^ (5590 : ℕ) ≤ t * t ^ (5500 : ℕ) := by
    have h10 := pow_le_pow_of_le_one ht.le ht1 (show 1 + 5500 ≤ 5590 by norm_num)
    rwa [pow_add, pow_one] at h10
  have h11 : (0 : ℝ) < t ^ (5500 : ℕ) := pow_pos ht _
  clear hexp e1 e2
  generalize ((1 + 12) * q) ^ 2 * (Real.sqrt 2 * q * t ^ (6000 : ℕ)) = T1 at hT1 ⊢
  generalize cutErr (6 / (t * (c_r / 2))) (t ^ 2) 0 ((resetRad t : ℝ) + 1 - (2 * b + 2)) = T2 at hT2 ⊢
  generalize t ^ (5955 : ℕ) = z1 at hT1 h8
  generalize t ^ (5590 : ℕ) = z2 at hT2 h8 h9
  generalize t ^ (5500 : ℕ) = z3 at h9 h11 ⊢
  calc M_1 ^ 2 * (T1 + T2) ≤ M_1 ^ 2 * ((338 + C₂) * (t * z3)) := by
        refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
        linarith [mul_le_mul_of_nonneg_left h9 hC₂0.le]
    _ = (t * (M_1 ^ 2 * (338 + C₂))) * z3 := by ring
    _ ≤ 1 * z3 := by
        refine mul_le_mul_of_nonneg_right (le_trans ?_ hFt) h11.le
        exact mul_le_mul_of_nonneg_left (by rw [hF]; linarith) ht.le
    _ = z3 := one_mul _

lemma quadPhi_mono {t c_r A_min M_G M_A M_a M_r R_F : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1) (hcr : 0 < c_r)
    (hAmin : 0 < A_min) (hMG : 0 ≤ M_G) (hMA : 0 ≤ M_A) (hMa : 0 ≤ M_a) (hMr : 0 ≤ M_r) (hRF : 0 ≤ R_F) :
    quadPhi t c_r A_min M_G M_A M_a M_r R_F ≤ quadPhi 1 c_r A_min M_G M_A M_a M_r R_F := by
  have hm : 0 ≤ max (1 / A_min) M_G := le_max_of_le_right hMG
  unfold quadPhi quadU
  gcongr

lemma quadPhi_nonneg {t c_r A_min M_G M_A M_a M_r R_F : ℝ} (ht : 0 ≤ t) (hcr : 0 < c_r)
    (hAmin : 0 < A_min) (hMG : 0 ≤ M_G) (hMA : 0 ≤ M_A) (hMa : 0 ≤ M_a) (hMr : 0 ≤ M_r) (hRF : 0 ≤ R_F) :
    0 ≤ quadPhi t c_r A_min M_G M_A M_a M_r R_F := by
  have hm : 0 ≤ max (1 / A_min) M_G := le_max_of_le_right hMG
  unfold quadPhi quadU
  positivity

end

end Anderson3D.GapLoc
