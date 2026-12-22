import Anderson3D.GapCCoreUnif

/-!
# Part C, commit core, part 2: scalar facts

Logarithmic thresholds, the clock before and after the sweep, and the relative errors
`ε_form`, `ε_p` of the second reset against the displacement bound.
-/

namespace Anderson3D.GapCCore

open Anderson3D Anderson3D.StageState Anderson3D.GapAReset2 AndersonTools

noncomputable section

/-- `t^e log(2/t)^2` is eventually small. -/
lemma exists_log_sq_le {e K c : ℝ} (he : 0 < e) (hc : 0 < c) :
    ∃ t₀ : ℝ, 0 < t₀ ∧ t₀ ≤ 1 ∧ ∀ t : ℝ, 0 < t → t ≤ t₀ →
      (K * Real.log (2 / t)) ^ 2 * t ^ e ≤ c := by
  let A : ℝ := (2 ^ (e / 4) / (e / 4)) ^ 2 * K ^ 2 + 1
  have hA : 0 < A := by positivity
  refine ⟨min 1 ((c / A) ^ (e / 2)⁻¹), by positivity, min_le_left _ _, fun t ht htt => ?_⟩
  have ht1 : t ≤ 1 := htt.trans (min_le_left _ _)
  have h1 := Buf0.rpow_mul_log_le (α := e / 2) ht (by positivity : 0 < e / 4)
  rw [show e / 2 - e / 4 = e / 4 by ring] at h1
  have h0 : 0 ≤ t ^ (e / 2) * Real.log (2 / t) := by
    have := log_two_div_ge ht ht1
    exact mul_nonneg (Real.rpow_nonneg ht.le _) (by linarith)
  have h2 := pow_le_pow_left₀ h0 h1 2
  have h3 : (K * Real.log (2 / t)) ^ 2 * t ^ e = K ^ 2 * (t ^ (e / 2) * Real.log (2 / t)) ^ 2 := by
    have : t ^ e = (t ^ (e / 2)) ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul ht.le]; congr 1; push_cast; ring
    rw [this]; ring
  have h4 : (2 ^ (e / 4) / (e / 4) * t ^ (e / 4)) ^ 2 =
      (2 ^ (e / 4) / (e / 4)) ^ 2 * t ^ (e / 2) := by
    have : t ^ (e / 2) = (t ^ (e / 4)) ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul ht.le]; congr 1; push_cast; ring
    rw [this]; ring
  have h5 := Real.rpow_le_rpow ht.le (htt.trans (min_le_right _ _)) (by positivity : 0 ≤ e / 2)
  rw [← Real.rpow_mul (by positivity), inv_mul_cancel₀ (by positivity), Real.rpow_one,
    le_div_iff₀ hA] at h5
  have hx : 0 ≤ t ^ (e / 2) := Real.rpow_nonneg ht.le _
  rw [h3]
  calc _ ≤ K ^ 2 * ((2 ^ (e / 4) / (e / 4)) ^ 2 * t ^ (e / 2)) := by
        rw [← h4]; exact mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
    _ = t ^ (e / 2) * ((2 ^ (e / 4) / (e / 4)) ^ 2 * K ^ 2) := by ring
    _ ≤ t ^ (e / 2) * A := mul_le_mul_of_nonneg_left (by simp only [A]; linarith) hx
    _ ≤ c := h5

/-- The error scale at the clock after the sweep against the clock entering it. -/
lemma rootEps_le_entering {q T t : ℝ} (hq : 3 / 4 < q) (hq1 : q < 1) (hT : 0 < T) (hT1 : T ≤ 1)
    (h : t = q * T) :
    rootEps t ≤ 2 * (T ^ (Freedman.sPar / 2) * Real.log (2 / T)) := by
  have ht : 0 < t := by rw [h]; positivity
  have htT : t ≤ T := by rw [h]; exact mul_le_of_le_one_left hT.le hq1.le
  have h2 : 2 ≤ 2 / T := by rw [le_div_iff₀ hT]; linarith
  have h3 : 2 / t ≤ (2 / T) ^ 2 := by
    have h4 : 2 / t ≤ 2 * (2 / T) := by
      rw [h, div_le_iff₀ (by positivity)]
      have : 2 * (2 / T) * (q * T) = 4 * q := by field_simp; norm_num
      rw [this]; linarith
    nlinarith
  have h5 : Real.log (2 / t) ≤ 2 * Real.log (2 / T) := by
    have := Real.log_le_log (by positivity) h3
    rwa [Real.log_pow] at this
  have h6 : 0 ≤ Real.log (2 / t) := by linarith [log_two_div_ge ht (htT.trans hT1)]
  have h7 : t ^ (Freedman.sPar / 2) ≤ T ^ (Freedman.sPar / 2) :=
    Real.rpow_le_rpow ht.le htT (by unfold Freedman.sPar; norm_num)
  calc rootEps t = t ^ (Freedman.sPar / 2) * Real.log (2 / t) := rfl
    _ ≤ T ^ (Freedman.sPar / 2) * (2 * Real.log (2 / T)) :=
        mul_le_mul h7 h5 h6 (Real.rpow_nonneg hT.le _)
    _ = _ := by ring

/-- Constants of the relative errors. -/
def cForm (P : ScaleParams) : ℝ := (5 + 12 * (P.C_r / P.c_r) ^ 2) / P.c_r
def cP (P : ScaleParams) : ℝ := 2 / P.c_r + 2 * GapCRow.lA P / P.c_A

lemma lA_pos (P : ScaleParams) : 0 < GapCRow.lA P := by
  have := P.hMaux_pos; have := P.hcr_pos.trans_le P.hcr_le; unfold GapCRow.lA; positivity
lemma cForm_pos (P : ScaleParams) : 0 < cForm P := by
  have := P.hcr_pos; unfold cForm; positivity
lemma cP_pos (P : ScaleParams) : 0 < cP P := by
  have := P.hcr_pos; have := P.hcA_pos; have := lA_pos P; unfold cP; positivity

/-- The relative errors of the second reset are at most a constant times the displacement. -/
lemma form_errs (P : ScaleParams) {c C A LA θ : ℝ} (hc : P.c_r ≤ c) (hcC : c ≤ C) (hC : C ≤ P.C_r)
    (hA : P.c_A ≤ A) (hL0 : 0 ≤ LA) (hL : LA ≤ GapCRow.lA P) (hθ : 0 ≤ θ) :
    0 ≤ (5 + 12 * (C / c) ^ 2) * (θ / c) ∧ (5 + 12 * (C / c) ^ 2) * (θ / c) ≤ cForm P * θ ∧
      0 ≤ 2 * θ / c + 2 * LA * θ / A ∧ 2 * θ / c + 2 * LA * θ / A ≤ cP P * θ := by
  have hcr := P.hcr_pos
  have hcA := P.hcA_pos
  have hc0 : 0 < c := hcr.trans_le hc
  have hA0 : 0 < A := hcA.trans_le hA
  have hC0 : 0 < C := hc0.trans_le hcC
  have hCr : 0 < P.C_r := hC0.trans_le hC
  have hl := lA_pos P
  refine ⟨by positivity, ?_, by positivity, ?_⟩
  · calc _ ≤ (5 + 12 * (P.C_r / P.c_r) ^ 2) * (θ / P.c_r) := by gcongr
      _ = _ := by unfold cForm; ring
  · calc _ ≤ 2 * θ / P.c_r + 2 * GapCRow.lA P * θ / P.c_A := by gcongr
      _ = _ := by unfold cP; ring

end

end Anderson3D.GapCCore
