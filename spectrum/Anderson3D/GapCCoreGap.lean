import Anderson3D.GapTransDec
import Anderson3D.GapAUniformFld

/-!
# Transfer stored → exact: the room between the three levels of thresholds

* `exists_gapC` : `GapTrans.GapC` with `X = t⁻¹`, below a threshold which depends on `fld P₀` and on the
  passive cap only, for every `P` with `fld P = fld P₀` (so for every `σ`), horizon, stage and colour.
-/

namespace Anderson3D.GapCCore

open Anderson3D Anderson3D.StageState Anderson3D.OrdinaryTile Anderson3D.GapTrans Anderson3D.GapAUniform
open AndersonTools

noncomputable section

/-- A power of the clock with exponent at most `599` is far above `t^600`. -/
lemma pow600_le {t e : ℝ} (ht : 0 < t) (h20 : t ≤ 1 / 20) (he : e ≤ 599) :
    ((t⁻¹) ^ 600)⁻¹ ≤ 1 / 20 * t ^ e := by
  have e1 : ((t⁻¹) ^ 600)⁻¹ = t ^ (1 : ℝ) * t ^ (599 : ℝ) := by
    rw [inv_pow, inv_inv, ← Real.rpow_add ht, ← Real.rpow_natCast]; norm_num
  rw [e1, Real.rpow_one]
  exact mul_le_mul h20 (Real.rpow_le_rpow_of_exponent_ge ht (by linarith) he)
    (Real.rpow_nonneg ht.le _) (by norm_num)

/-- **Room between the levels**, uniform in the horizon and in `σ`. -/
theorem exists_gapC (P₀ : ScaleParams) {A : ℝ} (hA : 1 ≤ A) : ∃ t₀ : ℝ, 0 < t₀ ∧ t₀ ≤ 1 / 20 ∧
    ∀ P : ScaleParams, fld P = fld P₀ → ∀ (H : HorizonConfig P) (s l : ℕ) (T : TileConfig P H s l),
      H.clock s ≤ t₀ → GapC T (H.clock s)⁻¹ A := by
  have hd0 := P₀.hd_col_pos
  have hA0 : 0 < A := by linarith
  refine ⟨min (1 / 20) (min (1 / A) ((2 / 5 : ℝ) ^ (2 / P₀.d_col))), by positivity, min_le_left _ _,
    fun P hP H s l T htt => ?_⟩
  have hd : P.d_col = P₀.d_col := congrArg Fld.d_col hP
  simp only [le_min_iff] at htt
  obtain ⟨h20, hAt, h25⟩ := htt
  have ht := H.clock_pos s
  have hdP := P.hd_col_pos
  have hTt : T.t = H.clock s := rfl
  have hl : (0 : ℝ) ≤ (l : ℝ) * P.d_col := by positivity
  have hr : T.rExp - P.d_col ≤ 599 := by
    have h1 : Freedman.deltaPar / 2 + Freedman.etaPar / 4 ≤ 599 := by
      unfold Freedman.deltaPar Freedman.etaPar; norm_num
    have h2 : T.rExp = Freedman.deltaPar / 2 + Freedman.etaPar / 4 - (l : ℝ) * P.d_col := rfl
    rw [h2]; linarith
  refine ⟨rfl, hA, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [le_inv_comm₀ hA0 ht, ← one_div]; exact hAt
  · rw [hTt]; exact pow600_le ht h20 (by unfold Freedman.sPar; norm_num)
  · have e1 : T.Hscale * T.t ^ (Freedman.kPar / 4) =
        H.clock s ^ (1 + Freedman.deltaPar + Freedman.kPar / 4) := by
      rw [Real.rpow_add ht]; rfl
    rw [mul_assoc, e1]
    exact pow600_le ht h20 (by unfold Freedman.deltaPar Freedman.kPar Freedman.aStarPar Freedman.sPar; norm_num)
  · rw [hTt]
    refine (pow600_le ht h20 hr).trans (mul_le_mul_of_nonneg_right (by norm_num) ?_)
    exact Real.rpow_nonneg ht.le _
  · rw [hTt, show T.rExp - P.d_col / 2 = P.d_col / 2 + (T.rExp - P.d_col) by ring, Real.rpow_add ht]
    refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg ht.le _)
    have h1 := Real.rpow_le_rpow ht.le h25 (show 0 ≤ P₀.d_col / 2 by positivity)
    rw [hd]
    rwa [← Real.rpow_mul (by norm_num), show 2 / P₀.d_col * (P₀.d_col / 2) = 1 by field_simp,
      Real.rpow_one] at h1
  · rw [hTt]; exact pow600_le ht h20 (by unfold Freedman.aStarPar Freedman.sPar; norm_num)

end

end Anderson3D.GapCCore
