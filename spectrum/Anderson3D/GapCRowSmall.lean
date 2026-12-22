import Anderson3D.GapCRowFields

/-!
# Part C, rows after a commit, part 7: the smallness conditions hold below a uniform clock

`exists_row_thresh` : `RowSmall` and `RowTail` hold for `t ≤ t₀`, with `t₀` chosen from a lower bound
of `c_r` and an upper bound of `C_met` only, before the scale parameters (so before `σ`).
-/

namespace Anderson3D.GapCRow

open Anderson3D Anderson3D.StageState Anderson3D.HeatExec Anderson3D.GapALegal
open AndersonTools

noncomputable section

/-- Polynomial bound of the lattice sum. -/
lemma one_add_Zsum_le {ν : ℝ} (hν : 0 < ν) (h1 : ν ≤ 1) : 1 + Zsum ν ≤ 8789 / ν ^ 4 := by
  have h2 : ν / 4 ≤ 1 - Real.exp (-(ν / 2)) := by
    have h3 : Real.exp (-(ν / 2)) ≤ 1 / (1 + ν / 2) := by
      rw [Real.exp_neg, ← one_div]
      exact one_div_le_one_div_of_le (by linarith) (by linarith [Real.add_one_le_exp (ν / 2)])
    have h4 : 1 / (1 + ν / 2) ≤ 1 - ν / 4 := by
      rw [div_le_iff₀ (by linarith)]; nlinarith
    linarith
  have h5 : 1 + 12 / ν ≤ 13 / ν := by
    rw [show (13 : ℝ) / ν = 1 / ν + 12 / ν by ring]
    linarith [(one_le_div hν).2 h1]
  have h6 : Zsum ν ≤ (13 / ν) ^ 3 / (ν / 4) := by
    unfold Zsum
    exact div_le_div₀ (by positivity) (pow_le_pow_left₀ (by positivity) h5 3) (by positivity) h2
  have h7 : (13 / ν) ^ 3 / (ν / 4) = 8788 / ν ^ 4 := by field_simp; norm_num
  have h8 : 1 ≤ 1 / ν ^ 4 := (one_le_div (by positivity)).2 (pow_le_one₀ hν.le h1)
  rw [h7] at h6
  have h9 : 8789 / ν ^ 4 = 1 / ν ^ 4 + 8788 / ν ^ 4 := by ring
  linarith

/-- Constant of `exp (-1/(4 t)) ≤ expC t^30`. -/
def expC : ℝ := (Nat.factorial 30 : ℝ) * 4 ^ 30

lemma expC_pos : 0 < expC := by unfold expC; positivity

lemma exp_inv_le {t : ℝ} (ht : 0 < t) : Real.exp (-(1 / (4 * t))) ≤ expC * t ^ 30 := by
  have h1 := Real.pow_div_factorial_le_exp (1 / (4 * t)) (by positivity) 30
  have h2 : 0 < (1 / (4 * t)) ^ 30 / (Nat.factorial 30 : ℝ) := by positivity
  rw [Real.exp_neg]
  refine (inv_anti₀ h2 h1).trans (le_of_eq ?_)
  unfold expC
  field_simp

/-- Constant of the threshold. -/
def rowK (c_r : ℝ) : ℝ := 288 / c_r ^ 2 * (1 + 12 * expC) * (8789 * 256) ^ 2

lemma rowK_pos {c_r : ℝ} (h : 0 < c_r) : 0 < rowK c_r := by
  have := expC_pos; unfold rowK; positivity

/-- **Uniform threshold.** -/
theorem exists_row_thresh {c_r C_met : ℝ} (hc : 0 < c_r) (hC : 0 ≤ C_met) :
    ∃ t₀ : ℝ, 0 < t₀ ∧ t₀ ≤ 1 / 4 ∧ ∀ (P : ScaleParams), c_r ≤ P.c_r → P.C_met ≤ C_met →
      ∀ t : ℝ, 0 < t → t ≤ t₀ → HeatEntryClockOK P t → RowSmall P t ∧ RowTail P t := by
  have hK := rowK_pos hc
  have hE := expC_pos
  refine ⟨min (1 / 4) (min (c_r / 96) (min (1 / rowK c_r) ((1 / (2 * C_met + 1)) ^ 2))),
    by positivity, min_le_left _ _, fun P hP hPC t ht htt hent => ?_⟩
  simp only [le_min_iff] at htt
  obtain ⟨h4, h96, hKt, hCt⟩ := htt
  have ht1 : t ≤ 1 := by linarith
  have hKt1 : rowK c_r * t ≤ 1 := by
    rw [le_div_iff₀ hK] at hKt; linarith
  have hcD : 0 < cDamp P t := by have := P.hcr_pos; unfold cDamp; positivity
  have hg : 6 / cDamp P t ≤ 12 / (c_r * t) := by
    have h1 : c_r * t / 2 ≤ cDamp P t := by unfold cDamp; nlinarith
    calc 6 / cDamp P t ≤ 6 / (c_r * t / 2) := div_le_div_of_nonneg_left (by norm_num) (by positivity) h1
      _ = _ := by field_simp; norm_num
  have hg2 : (6 / cDamp P t) ^ 2 ≤ 144 / (c_r ^ 2 * t ^ 2) := by
    refine (pow_le_pow_left₀ (by positivity) hg 2).trans (le_of_eq ?_)
    rw [div_pow, mul_pow]; norm_num
  have hexp4 := exp_inv_le ht
  have ht2 : t ^ 2 ≤ 1 := pow_le_one₀ ht.le ht1
  have hZ4 : 1 + Zsum (t ^ 2 / 4) ≤ 8789 * 256 / t ^ 8 := by
    refine (one_add_Zsum_le (by positivity) (by linarith)).trans (le_of_eq ?_)
    field_simp; norm_num
  have hZ4' : 0 ≤ Zsum (t ^ 2 / 4) := (Zsum_pos (by positivity)).le
  have hZ1 : 1 + Zsum (t ^ 2) ≤ 8789 / t ^ 8 := by
    refine (one_add_Zsum_le (by positivity) ht2).trans (le_of_eq ?_)
    rw [← pow_mul]
  have hZ1' : 0 ≤ Zsum (t ^ 2) := (Zsum_pos (by positivity)).le
  have hK12 : rowK c_r * t ^ 12 ≤ t ^ 10 := by
    calc rowK c_r * t ^ 12 = rowK c_r * t * (t * t ^ 10) := by ring
      _ ≤ 1 * (1 * t ^ 10) := by
          refine mul_le_mul hKt1 (mul_le_mul_of_nonneg_right ht1 (by positivity)) (by positivity)
            zero_le_one
      _ = _ := by ring
  refine ⟨⟨hent, ?_, ?_, ?_⟩, ?_⟩
  · unfold cDamp
    have h1 : t * t ≤ t * (P.c_r / 96) := mul_le_mul_of_nonneg_left (by linarith) ht.le
    nlinarith
  · have h1 : t ^ 2 * t ^ (-(103 / 100 : ℝ)) ≤ Real.sqrt t := by
      rw [← Real.rpow_natCast t 2, ← Real.rpow_add ht, Real.sqrt_eq_rpow]
      exact Real.rpow_le_rpow_of_exponent_ge ht ht1 (by norm_num)
    have h2 : Real.sqrt t ≤ 1 / (2 * C_met + 1) := Real.sqrt_le_iff.2 ⟨by positivity, hCt⟩
    have h3 : 0 ≤ t ^ 2 * t ^ (-(103 / 100 : ℝ)) := by positivity
    calc 2 * t ^ 2 * (P.C_met * t ^ (-(103 / 100 : ℝ)))
        = 2 * P.C_met * (t ^ 2 * t ^ (-(103 / 100 : ℝ))) := by ring
      _ ≤ 2 * C_met * (t ^ 2 * t ^ (-(103 / 100 : ℝ))) :=
          mul_le_mul_of_nonneg_right (by linarith) h3
      _ ≤ 2 * C_met * (1 / (2 * C_met + 1)) := mul_le_mul_of_nonneg_left (h1.trans h2) (by positivity)
      _ ≤ 1 := by rw [mul_one_div, div_le_one (by positivity)]; linarith
  · unfold tauErr cutErr
    have h1 : t ^ 2 / 2 * (1 / 2 * t ^ (-4 : ℝ)) = 1 / (4 * t ^ 2) := by
      rw [Real.rpow_neg ht.le, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      field_simp; norm_num
    have h2 : Real.exp (-(t ^ 2 / 2 * (1 / 2 * t ^ (-4 : ℝ)))) ≤ expC * t ^ 30 := by
      refine le_trans (Real.exp_le_exp.2 ?_) hexp4
      rw [h1]
      refine neg_le_neg (one_div_le_one_div_of_le (by positivity) ?_)
      nlinarith
    have h3 : t ^ 5001 ≤ t ^ 30 := pow_le_pow_of_le_one ht.le ht1 (by norm_num)
    have h4 : t ^ 5001 + 12 * Real.exp (-(t ^ 2 / 2 * (1 / 2 * t ^ (-4 : ℝ)))) ≤
        (1 + 12 * expC) * t ^ 30 := by linarith
    have h5 : Zsum (t ^ 2 / 4) ≤ 8789 * 256 / t ^ 8 := by linarith
    calc _ ≤ 2 * (144 / (c_r ^ 2 * t ^ 2) * ((1 + 12 * expC) * t ^ 30) * (8789 * 256 / t ^ 8)) *
          (8789 * 256 / t ^ 8) := by gcongr
      _ = rowK c_r * t ^ 12 := by unfold rowK; field_simp; ring
      _ ≤ _ := hK12
  · unfold RowTail
    have h1 : Real.exp (-(1 / (2 * t))) ≤ expC * t ^ 30 := by
      refine le_trans (Real.exp_le_exp.2 (neg_le_neg ?_)) hexp4
      exact one_div_le_one_div_of_le (by positivity) (by linarith)
    have h2 : 1 + 2 / t ^ 2 ≤ 3 / t ^ 2 := by
      have := (one_le_div (show 0 < t ^ 2 by positivity)).2 ht2
      rw [show (3 : ℝ) / t ^ 2 = 1 / t ^ 2 + 2 / t ^ 2 by ring]; linarith
    calc _ ≤ 144 / (c_r ^ 2 * t ^ 2) * (8789 / t ^ 8) * (3 / t ^ 2) * (expC * t ^ 30) := by gcongr
      _ = 144 / c_r ^ 2 * 8789 * 3 * expC * t ^ 18 := by field_simp
      _ ≤ rowK c_r * t ^ 12 := by
          refine mul_le_mul ?_ (pow_le_pow_of_le_one ht.le ht1 (by norm_num)) (by positivity) hK.le
          have h3 : 0 < 1 / c_r ^ 2 := by positivity
          have e1 : 144 / c_r ^ 2 * 8789 * 3 * expC = 1 / c_r ^ 2 * (144 * 8789 * 3 * expC) := by ring
          have e2 : rowK c_r = 1 / c_r ^ 2 * (288 * (1 + 12 * expC) * (8789 * 256) ^ 2) := by
            unfold rowK; ring
          rw [e1, e2]
          refine mul_le_mul_of_nonneg_left ?_ h3.le
          nlinarith
      _ ≤ _ := hK12

end

end Anderson3D.GapCRow
