import Anderson3D.GapALegalNext
import Anderson3D.GapAExec

/-!
# Part A: the first-reset solution fields of `PreResetAnalytic` (part 1: core lemmas)

Compare Lemma 6.1 of the spectral paper.

`GapALegal.PreResetAnalytic` bundles the hypotheses of
`StageTrans.prelimSweep_and_firstReset_legal`. Six of its fields concern the first-reset
solution `z₁` and the stored solution `rStored₁`:
`hz₁, hBP₁, hU_zero₁, hstored₁, hWdiag, hκ_post`. This file holds the core lemmas:

* `resetParams_ball_unique`: the reset root is unique in the ball `‖z‖ ≤ b`, with no extra
  side conditions (the `∃!` of `stage_reset_exists_unique` is stated on a conjunction, so it
  does not by itself identify an arbitrary ball solution such as `GapA.Exec.firstResetZ`).
* `wdiag_sq_diff_le`: exact algebra at a root (`W_ii = U_i = 0` on coupled sites,
  `W_ii = (r_i + z_i)/ℓ_i` on auxiliary ones) gives `hWdiag` with an explicit `M_diag`.
* `inv_shift_norm_le`: `|1/(r+z) - 1/r| ≤ 2 θ / c²`, giving `hκ_post` from a pre-reset `κ`
  bound with that margin.
-/

namespace Anderson3D.GapAReset

open Anderson3D Anderson3D.StageState Anderson3D.SweepReset
open AndersonTools
open scoped Matrix

noncomputable section

/-! ## 1. Uniqueness of the reset root in the ball -/

/-- Any two roots of `U(r + ·) = 0` in the ball `‖·‖ ≤ b` coincide, under the contraction
hypotheses of `ResetParams.reset_fixed_point_exists_unique`. -/
theorem resetParams_ball_unique {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (P_r : ResetGeom.ResetParams Ω) (r : Ω → ℂ) (hA : ∀ i, P_r.siteA r i ≠ 0)
    (hIK : IsUnit (1 - P_r.matK r).det) {b C_inv C_L : ℝ} (hCinv : 0 ≤ C_inv)
    (hP_linf : ∀ v : Ω → ℂ, ‖fun i => P_r.siteA r i * ((1 - P_r.matK r)⁻¹ *ᵥ v) i‖ ≤ C_inv * ‖v‖)
    (hT_lip : ∀ z₁ z₂ : Ω → ℂ, ‖z₁‖ ≤ b → ‖z₂‖ ≤ b →
      ‖P_r.resetT r z₂ - P_r.resetT r z₁‖ ≤ C_L * (‖P_r.siteU r‖ + b) * ‖z₂ - z₁‖)
    (hcontr : C_inv * C_L * (‖P_r.siteU r‖ + b) ≤ 1 / 2) {z z' : Ω → ℂ} (hz : ‖z‖ ≤ b)
    (hz' : ‖z'‖ ≤ b) (hU : P_r.siteU (r + z) = 0) (hU' : P_r.siteU (r + z') = 0) : z = z' := by
  have hdiff : P_r.resetT r z' - P_r.resetT r z =
      (1 - P_r.matK r) *ᵥ ((fun j => z' j / P_r.siteA r j) - (fun j => z j / P_r.siteA r j)) := by
    unfold ResetGeom.ResetParams.resetT; rw [hU, hU', Matrix.mulVec_sub]; abel
  have hrec : z' - z = fun i => P_r.siteA r i *
      ((1 - P_r.matK r)⁻¹ *ᵥ (P_r.resetT r z' - P_r.resetT r z)) i := by
    rw [hdiff, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hIK, Matrix.one_mulVec]
    funext i
    simp only [Pi.sub_apply]
    rw [mul_sub, mul_div_cancel₀ _ (hA i), mul_div_cancel₀ _ (hA i)]
  have hle : ‖z' - z‖ ≤ (C_inv * C_L * (‖P_r.siteU r‖ + b)) * ‖z' - z‖ := by
    calc ‖z' - z‖ = ‖fun i => P_r.siteA r i *
          ((1 - P_r.matK r)⁻¹ *ᵥ (P_r.resetT r z' - P_r.resetT r z)) i‖ := by rw [← hrec]
      _ ≤ C_inv * ‖P_r.resetT r z' - P_r.resetT r z‖ := hP_linf _
      _ ≤ C_inv * (C_L * (‖P_r.siteU r‖ + b) * ‖z' - z‖) :=
          mul_le_mul_of_nonneg_left (hT_lip z z' hz hz') hCinv
      _ = (C_inv * C_L * (‖P_r.siteU r‖ + b)) * ‖z' - z‖ := by ring
  have h2 := mul_le_mul_of_nonneg_right hcontr (norm_nonneg (z' - z))
  have h0 : ‖z' - z‖ = 0 := le_antisymm (by linarith) (norm_nonneg _)
  exact (sub_eq_zero.1 (norm_eq_zero.1 h0)).symm

/-! ## 2. Exact algebra at a root: `hWdiag` and `hκ_post` -/

/-- **`W_ii` change at a reset root.** At a root of `U(r + z) = 0`: on coupled sites
`W_ii(r + z) = U_i(r + z) = 0` and `W_ii(r) = U_i(r)`; on auxiliary sites
`W_ii(r + z) = (r_i + z_i)/ℓ_i` and `W_ii(r) = U_i(r) + r_i/ℓ_i`. Hence the explicit bound. -/
theorem wdiag_sq_diff_le {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (P_r : ResetGeom.ResetParams Ω)
    (r z : Ω → ℂ) {θ C_r c_ℓ : ℝ} (hcℓ : 0 < c_ℓ) (hℓ : ∀ i, c_ℓ ≤ P_r.ℓ i)
    (hr : ∀ i, ‖r i‖ ≤ C_r) (hz : ‖z‖ ≤ θ) (hU : P_r.siteU (r + z) = 0) (i : Ω) :
    ‖(P_r.siteWdiag (r + z) i) ^ 2 - (P_r.siteWdiag r i) ^ 2‖ ≤
      (θ / c_ℓ + ‖P_r.siteU r‖) * ((2 * C_r + θ) / c_ℓ + ‖P_r.siteU r‖) := by
  have hθ0 : 0 ≤ θ := (norm_nonneg z).trans hz
  have hCr0 : 0 ≤ C_r := (norm_nonneg _).trans (hr i)
  have hu0 : 0 ≤ ‖P_r.siteU r‖ := norm_nonneg _
  have hui : ‖P_r.siteU r i‖ ≤ ‖P_r.siteU r‖ := norm_le_pi_norm _ i
  have hzi : ‖z i‖ ≤ θ := (norm_le_pi_norm z i).trans hz
  have hUi : P_r.siteU (r + z) i = 0 := by rw [hU]; rfl
  have hd1 : 0 ≤ θ / c_ℓ := div_nonneg hθ0 hcℓ.le
  have hd2 : 0 ≤ (2 * C_r + θ) / c_ℓ := div_nonneg (by linarith) hcℓ.le
  have hA_nn : 0 ≤ θ / c_ℓ + ‖P_r.siteU r‖ := by linarith
  by_cases hc : P_r.isCoupled i = true
  · have hW1 : P_r.siteWdiag (r + z) i = 0 := by
      simp only [ResetGeom.ResetParams.siteWdiag, hc, ↓reduceIte]; exact hUi
    have hW0 : P_r.siteWdiag r i = P_r.siteU r i := by
      simp only [ResetGeom.ResetParams.siteWdiag, hc, ↓reduceIte]
    rw [hW1, hW0, show (0 : ℂ) ^ 2 - P_r.siteU r i ^ 2 = -(P_r.siteU r i ^ 2) by ring, norm_neg,
      norm_pow, sq]
    exact mul_le_mul (by linarith) (by linarith) (norm_nonneg _) hA_nn
  · have hℓi : 0 < P_r.ℓ i := lt_of_lt_of_le hcℓ (hℓ i)
    have hU' : (P_r.ℓ i : ℂ) * P_r.matG (r + z) i i = (r i + z i) / (P_r.ℓ i : ℂ) := by
      have h := hUi
      simp only [ResetGeom.ResetParams.siteU, hc, Bool.false_eq_true, ↓reduceIte, Replay.U_aux] at h
      have h2 := sub_eq_zero.1 h
      rw [Pi.add_apply] at h2
      exact h2
    have hW1 : P_r.siteWdiag (r + z) i = (r i + z i) / (P_r.ℓ i : ℂ) := by
      simp only [ResetGeom.ResetParams.siteWdiag, hc, Bool.false_eq_true, ↓reduceIte]; exact hU'
    have hW0 : P_r.siteWdiag r i = P_r.siteU r i + r i / (P_r.ℓ i : ℂ) := by
      simp only [ResetGeom.ResetParams.siteWdiag, ResetGeom.ResetParams.siteU, hc, Bool.false_eq_true,
        ↓reduceIte, Replay.U_aux]
      ring
    rw [hW1, hW0]
    have hfac : ((r i + z i) / (P_r.ℓ i : ℂ)) ^ 2 - (P_r.siteU r i + r i / (P_r.ℓ i : ℂ)) ^ 2 =
        (z i / (P_r.ℓ i : ℂ) - P_r.siteU r i) *
          ((2 * r i + z i) / (P_r.ℓ i : ℂ) + P_r.siteU r i) := by ring
    rw [hfac, norm_mul]
    have hℓn : ‖(P_r.ℓ i : ℂ)‖ = P_r.ℓ i := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hℓi]
    have hn1 : ‖z i / (P_r.ℓ i : ℂ)‖ ≤ θ / c_ℓ := by
      rw [norm_div, hℓn]; exact div_le_div₀ hθ0 hzi hcℓ (hℓ i)
    have hn2 : ‖(2 * r i + z i) / (P_r.ℓ i : ℂ)‖ ≤ (2 * C_r + θ) / c_ℓ := by
      rw [norm_div, hℓn]
      have h2r : ‖2 * r i + z i‖ ≤ 2 * C_r + θ := by
        calc ‖2 * r i + z i‖ ≤ ‖2 * r i‖ + ‖z i‖ := norm_add_le _ _
          _ ≤ 2 * C_r + θ := by
            rw [norm_mul, show ‖(2 : ℂ)‖ = 2 by simp]; linarith [hr i]
      exact div_le_div₀ (by linarith) h2r hcℓ (hℓ i)
    exact mul_le_mul ((norm_sub_le _ _).trans (by linarith)) ((norm_add_le _ _).trans (by linarith))
      (norm_nonneg _) hA_nn

/-- `|1/(r+z) - 1/r| ≤ 2 θ / c²` when `Im r ≥ c > 0`, `‖z‖ ≤ θ`, `θ / c ≤ 1/4`. -/
theorem inv_shift_norm_le (r z : ℂ) {c θ : ℝ} (hc : 0 < c) (hr : c ≤ r.im) (hz : ‖z‖ ≤ θ)
    (hθ : θ / c ≤ 1 / 4) : ‖(r + z)⁻¹ - r⁻¹‖ ≤ 2 * θ / c ^ 2 := by
  have hθ' : θ ≤ c / 4 := by rw [div_le_iff₀ hc] at hθ; linarith
  have hθ0 : 0 ≤ θ := (norm_nonneg z).trans hz
  have hzim := abs_le.1 ((Complex.abs_im_le_norm z).trans hz)
  have hrn : c ≤ ‖r‖ := hr.trans ((le_abs_self _).trans (Complex.abs_im_le_norm r))
  have hrzim : 3 * c / 4 ≤ (r + z).im := by rw [Complex.add_im]; linarith [hzim.1]
  have hrzn : 3 * c / 4 ≤ ‖r + z‖ :=
    hrzim.trans ((le_abs_self _).trans (Complex.abs_im_le_norm _))
  have hr0 : r ≠ 0 := fun h => by rw [h, norm_zero] at hrn; linarith
  have hrz0 : r + z ≠ 0 := fun h => by rw [h, norm_zero] at hrzn; linarith
  have heq : (r + z)⁻¹ - r⁻¹ = -z / (r * (r + z)) := by field_simp; ring
  rw [heq, norm_div, norm_neg, norm_mul]
  calc ‖z‖ / (‖r‖ * ‖r + z‖) ≤ θ / (c * (3 * c / 4)) :=
        div_le_div₀ hθ0 hz (by positivity) (mul_le_mul hrn hrzn (by positivity) (by linarith))
    _ ≤ 2 * θ / c ^ 2 := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [mul_nonneg hθ0 (sq_nonneg c)]

end

end Anderson3D.GapAReset
