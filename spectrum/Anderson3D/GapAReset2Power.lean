import Anderson3D.GapAReset2Exec

/-!
# Contraction facts around a reset root, at `ResetParams` level

The map is the half step `Φ(r) = r + ½ A(r) U(r)`, with derivative `L = D_A B(K) D_A⁻¹`,
`B = (1 + K)/2`, at a root.

* `halfStepPhi_quad_at_root` (estimate (5)): `‖Φ(r + e) - r - L e‖ ≤ C_Q ‖e‖²`, explicit `C_Q`.
* `tilted_matB_gap`: the tilted norm gap from a weighted row sum of `K` (sharper than
  `tilted_resetB_opNorm_gap`, whose uniform exponential constant is too large under the collapsed
  metric).
* `entry_le_of_tilt`, `mulVec_le_of_tilt`, `tilted_tail_opNorm`: sup-norm bounds for `B^m` and
  `B^m (1 - K)⁻¹` from the tilted cap.
* `halfStep_pow_bounds` (estimate (6)): bounded powers and one small power of `L` in sup norm.
-/

namespace Anderson3D.GapAReset2

open Anderson3D Anderson3D.ResetGeom Anderson3D.ResetGeom.ResetParams
open AndersonTools
open scoped Matrix

noncomputable section

variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω]

/-- The derivative `D_A B(K) D_A⁻¹` of the half-step map at a root, as in
`SweepReset.postReset_stored_t5000_on_cells`. -/
def halfStepL (P : ResetParams Ω) (r : Ω → ℂ) : Matrix Ω Ω ℂ :=
  Matrix.diagonal (P.siteA r) * P.matB r * Matrix.diagonal (fun j => (P.siteA r j)⁻¹)

/-- The explicit quadratic constant of `U` (second conjunct of `resetT_bounds_and_lipschitz`). -/
def quadU (t c_r A_min M_G M_A M_a M_r R_F : ℝ) : ℝ :=
  M_A * (Real.sqrt (M_G / c_r) * (2 / c_r) * max (1 / A_min) M_G * (Real.sqrt R_F + Real.sqrt t)) +
    (2 * M_a + 2 * t * M_r) * (2 * Real.sqrt (M_G / c_r) * max (1 / A_min) M_G * (Real.sqrt R_F + Real.sqrt t)) +
    t * (M_G + 2 * Real.sqrt (M_G / c_r) * max (1 / A_min) M_G * (Real.sqrt R_F + Real.sqrt t) * (c_r / 2))

/-- The explicit quadratic constant of the half-step map at a root. -/
def quadPhi (t c_r A_min M_G M_A M_a M_r R_F : ℝ) : ℝ :=
  (1 / 2) * M_A * quadU t c_r A_min M_G M_A M_a M_r R_F +
    (1 / 2) * (2 * M_a + 2 * t * M_r + t * (c_r / 2)) *
      ((1 + R_F) / A_min + quadU t c_r A_min M_G M_A M_a M_r R_F * (c_r / 2))

/-- **Estimate (5).** At a root `r` of `U`, the half-step map is `r + L e` up to `C_Q ‖e‖²`. -/
theorem halfStepPhi_quad_at_root (P : ResetParams Ω) (r : Ω → ℂ)
    {c_r A_min M_G M_A M_a M_r R_F : ℝ} (hcr : 0 < c_r) (hAmin : 0 < A_min) (hMG : 0 ≤ M_G)
    (hMA : 0 ≤ M_A) (hMa : 0 ≤ M_a) (hMr : 0 ≤ M_r) (hRF : 0 ≤ R_F) (hr : ∀ i, c_r ≤ (r i).im)
    (hA_lo : ∀ i, A_min ≤ ‖P.siteA r i‖) (hA_hi : ∀ i, ‖P.siteA r i‖ ≤ M_A)
    (hGdiag : ∀ i, ‖P.matG r i i‖ ≤ M_G) (ha_hi : ∀ i, |P.a i| ≤ M_a) (hr_hi : ∀ i, ‖r i‖ ≤ M_r)
    (hFrow : ∀ i, ∑ j : Ω, P.matF r i j ≤ R_F) (hU0 : P.siteU r = 0) (z : Ω → ℂ)
    (hz : ‖z‖ ≤ c_r / 2) :
    ‖P.halfStepPhi (r + z) - r - halfStepL P r *ᵥ z‖ ≤
      quadPhi P.t c_r A_min M_G M_A M_a M_r R_F * ‖z‖ ^ 2 := by
  have ht0 : 0 < P.t := P.ht
  have hA : ∀ i, P.siteA r i ≠ 0 := fun i => norm_pos_iff.1 (lt_of_lt_of_le hAmin (hA_lo i))
  have hbounds := P.resetT_bounds_and_lipschitz r hcr hAmin hMG hMA hMa hMr hRF hr hA_lo hA_hi
    hGdiag ha_hi hr_hi hFrow
  let C_quad : ℝ := quadU P.t c_r A_min M_G M_A M_a M_r R_F
  have hCR_nn : 0 ≤ max (1 / A_min) M_G := le_trans (by positivity) (le_max_left _ _)
  have hCquad_nn : 0 ≤ C_quad := by dsimp only [C_quad, quadU]; positivity
  have hquad_U : ∀ z : Ω → ℂ, ‖z‖ ≤ c_r / 2 →
      ‖P.siteU (r + z) - P.siteU r - P.dULinear r z‖ ≤ C_quad * ‖z‖ ^ 2 := hbounds.2.1
  let Lmat : Matrix Ω Ω ℂ := Matrix.diagonal (P.siteA r) * P.matB r * Matrix.diagonal (fun j => (P.siteA r j)⁻¹)
  have hL_eq : ∀ z : Ω → ℂ, (Lmat *ᵥ z) = z + ((1 : ℂ) / 2) • (fun i => P.siteA r i * P.dULinear r z i) := fun z => by
    funext i; have hAi := hA i; change (Lmat *ᵥ z) i = z i + ((1 : ℂ) / 2) * (P.siteA r i * P.dULinear r z i)
    have hL : (Lmat *ᵥ z) i = ∑ j : Ω, P.siteA r i * (((1 : ℂ) / 2) * ((if i = j then 1 else 0) + P.matK r i j)) * (P.siteA r j)⁻¹ * z j := by
      rw [Matrix.mulVec, dotProduct]; refine Finset.sum_congr rfl fun j _ => ?_
      simp only [Lmat, matB, Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply, smul_eq_mul]
    have hR : P.dULinear r z i = ∑ j : Ω, (-(if i = j then (1 : ℂ) else 0) + P.matK r i j) * (z j / P.siteA r j) := by simp [dULinear, hU0, Matrix.mulVec, dotProduct, Matrix.one_apply]
    rw [hL, hR, show z i = ∑ j : Ω, if i = j then z j else 0 by simp, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hij : i = j
    · subst hij; simp only [↓reduceIte]; field_simp [hAi]; ring
    · simp only [hij, ↓reduceIte, zero_add, neg_zero]; ring
  let C_dU : ℝ := (1 + R_F) / A_min
  have hCdU_nn : 0 ≤ C_dU := by positivity
  have hdU_le : ∀ z : Ω → ℂ, ‖P.dULinear r z‖ ≤ C_dU * ‖z‖ := fun z => by
    rw [pi_norm_le_iff_of_nonneg (mul_nonneg hCdU_nn (norm_nonneg z))]
    intro i
    have hR : P.dULinear r z i = -(z i / P.siteA r i) + ∑ j : Ω, P.matK r i j * (z j / P.siteA r j) := by
      simp [dULinear, hU0, Matrix.add_mulVec, Matrix.neg_mulVec, Matrix.mulVec, dotProduct]
    have hq : ∀ j, ‖z j / P.siteA r j‖ ≤ ‖z‖ / A_min := fun j => by
      rw [norm_div]; exact div_le_div₀ (norm_nonneg z) (norm_le_pi_norm z j) hAmin (hA_lo j)
    have hsum : ‖∑ j : Ω, P.matK r i j * (z j / P.siteA r j)‖ ≤ R_F * (‖z‖ / A_min) := by
      calc ‖∑ j : Ω, P.matK r i j * (z j / P.siteA r j)‖
          ≤ ∑ j : Ω, P.matF r i j * (‖z‖ / A_min) := (norm_sum_le _ _).trans
            (Finset.sum_le_sum fun j _ => by
              rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hq j) (norm_nonneg _))
        _ = (∑ j : Ω, P.matF r i j) * (‖z‖ / A_min) := (Finset.sum_mul _ _ _).symm
        _ ≤ R_F * (‖z‖ / A_min) := mul_le_mul_of_nonneg_right (hFrow i) (by positivity)
    rw [hR]
    calc ‖-(z i / P.siteA r i) + ∑ j : Ω, P.matK r i j * (z j / P.siteA r j)‖
        ≤ ‖z‖ / A_min + R_F * (‖z‖ / A_min) :=
          (norm_add_le _ _).trans (add_le_add (by rw [norm_neg]; exact hq i) hsum)
      _ = C_dU * ‖z‖ := by dsimp only [C_dU]; ring
  let C_Phi : ℝ := (1 / 2) * M_A * C_quad + (1 / 2) * (2 * M_a + 2 * P.t * M_r + P.t * (c_r / 2)) * (C_dU + C_quad * (c_r / 2))
  have hCPhi_nn : 0 ≤ C_Phi := by dsimp only [C_Phi]; positivity
  change ‖P.halfStepPhi (r + z) - r - Lmat *ᵥ z‖ ≤ C_Phi * ‖z‖ ^ 2
  rw [pi_norm_le_iff_of_nonneg (mul_nonneg hCPhi_nn (sq_nonneg _))]; intro i
  change ‖P.halfStepPhi (r + z) i - r i - (Lmat *ᵥ z) i‖ ≤ C_Phi * ‖z‖ ^ 2; rw [hL_eq z]
  have hrew : P.halfStepPhi (r + z) i - r i - (z + ((1 : ℂ) / 2) • fun k => P.siteA r k * P.dULinear r z k) i =
      ((1 : ℂ) / 2) * P.siteA r i * (P.siteU (r + z) i - P.siteU r i - P.dULinear r z i) + ((1 : ℂ) / 2) * (P.siteA (r + z) i - P.siteA r i) * P.siteU (r + z) i := by
    simp only [halfStepPhi, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hU0, Pi.zero_apply]; ring
  rw [hrew]
  have hU_z : ‖P.siteU (r + z) i‖ ≤ (C_dU + C_quad * (c_r / 2)) * ‖z‖ := by
    have htri := norm_add_le (P.dULinear r z) (P.siteU (r + z) - P.siteU r - P.dULinear r z)
    rw [show P.dULinear r z + (P.siteU (r + z) - P.siteU r - P.dULinear r z) = P.siteU (r + z) by simp [hU0]] at htri
    have h1 := (norm_le_pi_norm (P.siteU (r + z)) i).trans (htri.trans (add_le_add (hdU_le z) (hquad_U z hz)))
    have h2 : C_quad * ‖z‖ ^ 2 ≤ C_quad * (c_r / 2) * ‖z‖ := by rw [sq]; nlinarith [mul_le_mul_of_nonneg_left hz hCquad_nn, norm_nonneg z]
    linarith
  have hAdiff : ‖P.siteA (r + z) i - P.siteA r i‖ ≤ (2 * M_a + 2 * P.t * M_r + P.t * (c_r / 2)) * ‖z‖ := by
    by_cases hc : P.isCoupled i
    · have hAd : P.siteA (r + z) i - P.siteA r i = (2 * (P.a i : ℂ) - 2 * (P.t : ℂ) * r i) * z i - (P.t : ℂ) * (z i) ^ 2 := by
        simp [siteA, Replay.A_coupled, hc, Pi.add_apply]; ring
      rw [hAd]
      have h1 : ‖(2 * (P.a i : ℂ) - 2 * (P.t : ℂ) * r i) * z i‖ ≤ (2 * M_a + 2 * P.t * M_r) * ‖z‖ := by
        rw [norm_mul]
        have ha1 : ‖2 * (P.a i : ℂ)‖ ≤ 2 * M_a := by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, show ‖(2 : ℂ)‖ = 2 by simp]; linarith [ha_hi i]
        have hr1 : ‖2 * (P.t : ℂ) * r i‖ ≤ 2 * P.t * M_r := by
          rw [norm_mul, norm_mul, show ‖(2 : ℂ)‖ = 2 by simp, Complex.norm_real, Real.norm_eq_abs, abs_of_pos P.ht]
          nlinarith [hr_hi i, P.ht]
        exact mul_le_mul ((norm_sub_le _ _).trans (add_le_add ha1 hr1)) (norm_le_pi_norm z i) (norm_nonneg _) (by positivity)
      have h2 : ‖(P.t : ℂ) * (z i) ^ 2‖ ≤ P.t * (c_r / 2) * ‖z‖ := by
        rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos P.ht]; have hz1 := norm_le_pi_norm z i
        have hsq : ‖z i‖ ^ 2 ≤ (c_r / 2) * ‖z‖ := by
          calc ‖z i‖ ^ 2 = ‖z i‖ * ‖z i‖ := sq _
            _ ≤ (c_r / 2) * ‖z‖ := mul_le_mul (hz1.trans hz) hz1 (norm_nonneg _) (by positivity)
        nlinarith [P.ht]
      exact (norm_sub_le _ _).trans (by linarith)
    · have h0 : P.siteA (r + z) i - P.siteA r i = 0 := by
        simp only [siteA, ite_eq_right hc, sub_self]
      rw [h0, norm_zero]; positivity
  have ht1 : ‖((1 : ℂ) / 2) * P.siteA r i * (P.siteU (r + z) i - P.siteU r i - P.dULinear r z i)‖ ≤ (1 / 2) * M_A * C_quad * ‖z‖ ^ 2 := by
    rw [norm_mul, norm_mul, show ‖((1 : ℂ) / 2)‖ = 1 / 2 by simp]
    have hrem_i := (norm_le_pi_norm (P.siteU (r + z) - P.siteU r - P.dULinear r z) i).trans (hquad_U z hz)
    have h1 := mul_le_mul (mul_le_mul_of_nonneg_left (show ‖P.siteA r i‖ ≤ M_A from hA_hi i) (by norm_num : (0 : ℝ) ≤ 1 / 2))
      hrem_i (norm_nonneg _) (by positivity)
    exact h1.trans_eq (by ring)
  have ht2 : ‖((1 : ℂ) / 2) * (P.siteA (r + z) i - P.siteA r i) * P.siteU (r + z) i‖ ≤ (1 / 2) * (2 * M_a + 2 * P.t * M_r + P.t * (c_r / 2)) * (C_dU + C_quad * (c_r / 2)) * ‖z‖ ^ 2 := by
    rw [norm_mul, norm_mul, show ‖((1 : ℂ) / 2)‖ = 1 / 2 by simp]
    have h1 := mul_le_mul (mul_le_mul_of_nonneg_left hAdiff (by norm_num : (0 : ℝ) ≤ 1 / 2))
      hU_z (norm_nonneg _) (by positivity)
    exact h1.trans_eq (by ring)
  exact (norm_add_le _ _).trans (by dsimp only [C_Phi]; linarith)

/-! ## Tilted bounds -/

/-- The norm of `K` is symmetric. -/
lemma matK_norm_symm (P : ResetParams Ω) (r : Ω → ℂ) (hr : ∀ i, 0 < (r i).im) (i j : Ω) :
    ‖P.matK r i j‖ = ‖P.matK r j i‖ := by
  by_cases h : i = j
  · subst h; rfl
  · have h' : ¬ j = i := fun e => h e.symm
    simp only [matK, h, h', ↓reduceIte]
    rw [P.matG_sym r hr i j]; congr 1; ring

/-- **Tilted norm gap from a weighted row sum**. -/
theorem tilted_matB_gap (P : ResetParams Ω) (r : Ω → ℂ) (hr : ∀ i, 0 < (r i).im) (d : Ω → Ω → ℝ)
    {β S ρ : ℝ} (hβ : 0 ≤ β) (hS : 0 ≤ S) (hdsym : ∀ i j, d i j = d j i)
    (hdtri : ∀ x i j, |d x i - d x j| ≤ d i j)
    (hsum : ∀ i, ∑ j : Ω, ‖P.matK r i j‖ * (d i j * Real.exp (β * d i j)) ≤ S)
    (hBop : Traces.OpNormLe (P.matB r) ρ) (x : Ω) : Traces.OpNormLe
      (Matrix.diagonal (fun i => (Real.exp (β * d x i) : ℂ)) * P.matB r *
        Matrix.diagonal (fun i => (Real.exp (-(β * d x i)) : ℂ))) (ρ + (1 / 2) * β * S) := by
  let D : Matrix Ω Ω ℂ := Matrix.diagonal (fun i => (Real.exp (β * d x i) : ℂ))
  let Dinv : Matrix Ω Ω ℂ := Matrix.diagonal (fun i => (Real.exp (-(β * d x i)) : ℂ))
  let Δ : Matrix Ω Ω ℂ := D * P.matB r * Dinv - P.matB r
  have hexp_lip : ∀ s : ℝ, |Real.exp s - 1| ≤ |s| * Real.exp |s| := fun s => by
    have hpos : ∀ u : ℝ, 0 ≤ u → Real.exp u - 1 ≤ u * Real.exp u := fun u _ => by
      have h1 := Real.add_one_le_exp (-u); have h2 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos u).le; rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h2; linarith
    by_cases hs : 0 ≤ s
    · rw [abs_of_nonneg (by linarith [Real.one_le_exp hs]), abs_of_nonneg hs]; exact hpos s hs
    · push Not at hs; have h1 : Real.exp s < 1 := Real.exp_lt_one_iff.2 hs
      rw [abs_of_neg (by linarith), abs_of_neg hs]
      have h2 : -(Real.exp s - 1) = Real.exp s * (Real.exp (-s) - 1) := by rw [mul_sub, mul_one, ← Real.exp_add, add_neg_cancel, Real.exp_zero]; ring
      rw [h2]
      calc Real.exp s * (Real.exp (-s) - 1) ≤ 1 * ((-s) * Real.exp (-s)) := mul_le_mul h1.le (hpos (-s) (by linarith)) (by linarith [Real.one_le_exp (show 0 ≤ -s by linarith)]) zero_le_one
        _ = (-s) * Real.exp (-s) := one_mul _
  have hΔ_ent : ∀ i j : Ω, ‖Δ i j‖ ≤ (1 / 2) * β * (‖P.matK r i j‖ * (d i j * Real.exp (β * d i j))) := fun i j => by
    have heq : Δ i j = ((1 : ℂ) / 2) * ((Real.exp (β * (d x i - d x j)) - 1 : ℝ) : ℂ) * P.matK r i j := by
      simp only [Δ, D, Dinv, matB, Matrix.sub_apply, Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply, smul_eq_mul]
      by_cases hij : i = j
      · subst hij; simp only [↓reduceIte, sub_self, mul_zero, Real.exp_zero, Complex.ofReal_zero, zero_mul]
        have hexp : (Real.exp (β * d x i) : ℂ) * (Real.exp (-(β * d x i)) : ℂ) = 1 := by rw [← Complex.ofReal_mul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, Complex.ofReal_one]
        linear_combination ((1 : ℂ) / 2 * (1 + P.matK r i i)) * hexp
      · simp only [hij, ↓reduceIte, zero_add]
        have hexp : (Real.exp (β * d x i) : ℂ) * (((1 : ℂ) / 2) * P.matK r i j) * (Real.exp (-(β * d x j)) : ℂ) =
            ((1 : ℂ) / 2) * ((Real.exp (β * (d x i - d x j)) : ℝ) : ℂ) * P.matK r i j := by
          rw [show β * (d x i - d x j) = β * d x i + -(β * d x j) by ring, Real.exp_add, Complex.ofReal_mul]; ring
        rw [hexp, Complex.ofReal_sub, Complex.ofReal_one]; ring
    rw [heq, norm_mul, norm_mul, show ‖((1 : ℂ) / 2)‖ = 1 / 2 by simp, Complex.norm_real, Real.norm_eq_abs]
    have hdij : 0 ≤ d i j := le_trans (abs_nonneg _) (hdtri x i j)
    have hlip : |Real.exp (β * (d x i - d x j)) - 1| ≤ β * d i j * Real.exp (β * d i j) := by
      calc |Real.exp (β * (d x i - d x j)) - 1|
          ≤ |β * (d x i - d x j)| * Real.exp |β * (d x i - d x j)| := hexp_lip _
        _ ≤ (β * d i j) * Real.exp (β * d i j) := by
            rw [abs_mul, abs_of_nonneg hβ]
            exact mul_le_mul (mul_le_mul_of_nonneg_left (hdtri x i j) hβ)
              (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (hdtri x i j) hβ))
              (Real.exp_pos _).le (mul_nonneg hβ hdij)
    calc (1 / 2) * |Real.exp (β * (d x i - d x j)) - 1| * ‖P.matK r i j‖
        ≤ (1 / 2) * (β * d i j * Real.exp (β * d i j)) * ‖P.matK r i j‖ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlip (by norm_num)) (norm_nonneg _)
      _ = (1 / 2) * β * (‖P.matK r i j‖ * (d i j * Real.exp (β * d i j))) := by ring
  have hΔ_op : Traces.OpNormLe Δ ((1 / 2) * β * S) := by
    have hbound : 0 ≤ (1 / 2) * β * S := by positivity
    have hrow : ∀ i, ∑ j : Ω, ‖Δ i j‖ ≤ (1 / 2) * β * S := fun i =>
      (Finset.sum_le_sum fun j _ => hΔ_ent i j).trans (by
        rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left (hsum i) (by positivity))
    have hcol : ∀ j, ∑ i : Ω, ‖Δ i j‖ ≤ (1 / 2) * β * S := fun j =>
      (Finset.sum_le_sum fun i _ => (hΔ_ent i j).trans_eq (by
        rw [hdsym i j, matK_norm_symm P r hr i j])).trans (by
        rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left (hsum j) (by positivity))
    have hs := opNormLe_of_row_col_sum Δ hbound hbound hrow hcol
    rwa [Real.sqrt_mul_self hbound] at hs
  have hrew : D * P.matB r * Dinv = P.matB r + Δ := by dsimp only [Δ]; abel
  rw [hrew]; exact Traces.opNormLe_add hBop hΔ_op

/-- Entry decay from the tilted norms of `M`. -/
theorem entry_le_of_tilt (M : Matrix Ω Ω ℂ) (d : Ω → Ω → ℝ) {β θ : ℝ} (hd0 : ∀ x, d x x = 0)
    (htilt : ∀ x : Ω, Traces.OpNormLe
      (Matrix.diagonal (fun i => (Real.exp (β * d x i) : ℂ)) * M *
        Matrix.diagonal (fun i => (Real.exp (-(β * d x i)) : ℂ))) θ) (i k : Ω) :
    ‖M i k‖ ≤ θ * Real.exp (-(β * d k i)) := by
  have h := tilted_matB_pow_entry_le M d hd0 htilt 1 i k
  simpa only [pow_one] using h

/-- Sup-norm bound from the tilted norms of `M` and an exponential row sum. -/
theorem mulVec_le_of_tilt (M : Matrix Ω Ω ℂ) (d : Ω → Ω → ℝ) {β θ S : ℝ} (hθ : 0 ≤ θ)
    (hd0 : ∀ x, d x x = 0)
    (htilt : ∀ x : Ω, Traces.OpNormLe
      (Matrix.diagonal (fun i => (Real.exp (β * d x i) : ℂ)) * M *
        Matrix.diagonal (fun i => (Real.exp (-(β * d x i)) : ℂ))) θ)
    (hS0 : 0 ≤ S) (hS : ∀ i, ∑ k : Ω, Real.exp (-(β * d k i)) ≤ S) (v : Ω → ℂ) :
    ‖M *ᵥ v‖ ≤ θ * S * ‖v‖ := by
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro i
  calc ‖(M *ᵥ v) i‖ ≤ ∑ k : Ω, θ * Real.exp (-(β * d k i)) * ‖v‖ := by
        rw [Matrix.mulVec, dotProduct]
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
        rw [norm_mul]
        exact mul_le_mul (entry_le_of_tilt M d hd0 htilt i k) (norm_le_pi_norm v k) (norm_nonneg _)
          (by positivity)
    _ = θ * (∑ k : Ω, Real.exp (-(β * d k i))) * ‖v‖ := by rw [Finset.mul_sum, Finset.sum_mul]
    _ ≤ θ * S * ‖v‖ := by gcongr; exact hS i

/-- `D_x B^m D_x⁻¹` has norm at most `ρ'^m`. -/
theorem tilted_pow_opNorm (B : Matrix Ω Ω ℂ) (w : Ω → ℝ) {ρ' : ℝ}
    (htilt : Traces.OpNormLe (Matrix.diagonal (fun i => (Real.exp (w i) : ℂ)) * B *
        Matrix.diagonal (fun i => (Real.exp (-(w i)) : ℂ))) ρ') (m : ℕ) :
    Traces.OpNormLe (Matrix.diagonal (fun i => (Real.exp (w i) : ℂ)) * B ^ m *
        Matrix.diagonal (fun i => (Real.exp (-(w i)) : ℂ))) (ρ' ^ m) := by
  let D : Matrix Ω Ω ℂ := Matrix.diagonal (fun i => (Real.exp (w i) : ℂ))
  let Di : Matrix Ω Ω ℂ := Matrix.diagonal (fun i => (Real.exp (-(w i)) : ℂ))
  have hDi : Di * D = 1 := by
    simp only [D, Di, Matrix.diagonal_mul_diagonal, ← Complex.ofReal_mul, ← Real.exp_add,
      neg_add_cancel, Real.exp_zero, Complex.ofReal_one, Matrix.diagonal_one]
  have hD : D * Di = 1 := by
    simp only [D, Di, Matrix.diagonal_mul_diagonal, ← Complex.ofReal_mul, ← Real.exp_add,
      add_neg_cancel, Real.exp_zero, Complex.ofReal_one, Matrix.diagonal_one]
  have hconj : ∀ k : ℕ, D * B ^ k * Di = (D * B * Di) ^ k := by
    intro k; induction k with
    | zero => simp [hD]
    | succ k ih =>
      rw [pow_succ, pow_succ, ← ih]
      calc D * (B ^ k * B) * Di = D * B ^ k * (1 * (B * Di)) := by
            rw [Matrix.one_mul]; simp only [Matrix.mul_assoc]
        _ = D * B ^ k * Di * (D * B * Di) := by rw [← hDi]; simp only [Matrix.mul_assoc]
  change Traces.OpNormLe (D * B ^ m * Di) (ρ' ^ m)
  rw [hconj]
  induction m with
  | zero => rw [pow_zero, pow_zero]; exact ⟨zero_le_one, fun v => by rw [Matrix.one_mulVec, one_mul]⟩
  | succ m ih => rw [pow_succ, pow_succ]; exact Traces.opNormLe_mul ih htilt

/-- `D_x B^m (1 - K)⁻¹ D_x⁻¹` has norm at most `ρ'^m / (2 (1 - ρ'))`. -/
theorem tilted_tail_opNorm (P : ResetParams Ω) (r : Ω → ℂ) (w : Ω → ℝ) {ρ' : ℝ} (hρ' : ρ' < 1)
    (hIK : IsUnit (1 - P.matK r).det)
    (htilt : Traces.OpNormLe (Matrix.diagonal (fun i => (Real.exp (w i) : ℂ)) * P.matB r *
        Matrix.diagonal (fun i => (Real.exp (-(w i)) : ℂ))) ρ') (m : ℕ) :
    Traces.OpNormLe (Matrix.diagonal (fun i => (Real.exp (w i) : ℂ)) *
      ((P.matB r) ^ m * (1 - P.matK r)⁻¹) *
        Matrix.diagonal (fun i => (Real.exp (-(w i)) : ℂ))) (ρ' ^ m * (1 / (2 * (1 - ρ')))) := by
  let D : Matrix Ω Ω ℂ := Matrix.diagonal (fun i => (Real.exp (w i) : ℂ))
  let Di : Matrix Ω Ω ℂ := Matrix.diagonal (fun i => (Real.exp (-(w i)) : ℂ))
  have hDi : Di * D = 1 := by
    simp only [D, Di, Matrix.diagonal_mul_diagonal, ← Complex.ofReal_mul, ← Real.exp_add,
      neg_add_cancel, Real.exp_zero, Complex.ofReal_one, Matrix.diagonal_one]
  have hD : D * Di = 1 := by
    simp only [D, Di, Matrix.diagonal_mul_diagonal, ← Complex.ofReal_mul, ← Real.exp_add,
      add_neg_cancel, Real.exp_zero, Complex.ofReal_one, Matrix.diagonal_one]
  let X : Matrix Ω Ω ℂ := D * (1 - P.matK r)⁻¹ * Di
  have h1 : (0 : ℝ) < 2 * (1 - ρ') := by linarith
  have hPinv : (1 - P.matK r)⁻¹ = ((1 : ℂ) / 2) • 1 + P.matB r * (1 - P.matK r)⁻¹ := by
    have h2B : P.matB r = 1 - ((1 : ℂ) / 2) • (1 - P.matK r) := by
      ext a b
      simp only [matB, Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply, smul_eq_mul]; ring
    rw [h2B, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_nonsing_inv _ hIK, Matrix.one_mul]; abel
  have hXeq : X = ((1 : ℂ) / 2) • 1 + (D * P.matB r * Di) * X := by
    have h2 : (D * P.matB r * Di) * X = D * (P.matB r * (1 - P.matK r)⁻¹) * Di := by
      calc (D * P.matB r * Di) * X = D * P.matB r * (Di * D) * (1 - P.matK r)⁻¹ * Di := by
            simp only [X, Matrix.mul_assoc]
        _ = _ := by rw [hDi]; simp only [Matrix.mul_one, Matrix.mul_assoc]
    rw [h2]
    calc X = D * (((1 : ℂ) / 2) • 1 + P.matB r * (1 - P.matK r)⁻¹) * Di := by rw [← hPinv]
      _ = _ := by
        rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hD]
  have hXop : Traces.OpNormLe X (1 / (2 * (1 - ρ'))) := by
    refine ⟨by positivity, fun v => ?_⟩
    have hv : X *ᵥ v = ((1 : ℂ) / 2) • v + (D * P.matB r * Di) *ᵥ (X *ᵥ v) := by
      conv_lhs => rw [hXeq]
      rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.mulVec_mulVec]
    have h3 : Traces.vecNorm (X *ᵥ v) ≤ (1 / 2) * Traces.vecNorm v + ρ' * Traces.vecNorm (X *ᵥ v) := by
      conv_lhs => rw [hv]
      refine (Traces.vecNorm_add_le _ _).trans (add_le_add ?_ (htilt.2 _))
      have hhalf : Traces.OpNormLe (((1 : ℂ) / 2) • (1 : Matrix Ω Ω ℂ)) (1 / 2) := by
        have := Traces.opNormLe_smul ((1 : ℂ) / 2)
          (⟨zero_le_one, fun v => by rw [Matrix.one_mulVec, one_mul]⟩ :
            Traces.OpNormLe (1 : Matrix Ω Ω ℂ) 1)
        rwa [show ‖((1 : ℂ) / 2)‖ * 1 = 1 / 2 by simp] at this
      have := hhalf.2 v
      rwa [Matrix.smul_mulVec, Matrix.one_mulVec] at this
    rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ h1]; linarith
  have hprod : D * ((P.matB r) ^ m * (1 - P.matK r)⁻¹) * Di = (D * (P.matB r) ^ m * Di) * X := by
    symm
    calc (D * (P.matB r) ^ m * Di) * X
        = D * (P.matB r) ^ m * (Di * D) * (1 - P.matK r)⁻¹ * Di := by simp only [X, Matrix.mul_assoc]
      _ = _ := by rw [hDi]; simp only [Matrix.mul_one, Matrix.mul_assoc]
  change Traces.OpNormLe (D * ((P.matB r) ^ m * (1 - P.matK r)⁻¹) * Di) _
  rw [hprod]
  exact Traces.opNormLe_mul (tilted_pow_opNorm _ w htilt m) hXop

/-- `L^j = D_A B^j D_A⁻¹`. -/
theorem halfStepL_pow (P : ResetParams Ω) (r : Ω → ℂ) (hA : ∀ i, P.siteA r i ≠ 0) (j : ℕ) :
    halfStepL P r ^ j =
      Matrix.diagonal (P.siteA r) * (P.matB r) ^ j * Matrix.diagonal (fun i => (P.siteA r i)⁻¹) := by
  have h1 : Matrix.diagonal (fun i => (P.siteA r i)⁻¹) * Matrix.diagonal (P.siteA r) = 1 := by
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]; congr 1; funext i
    exact inv_mul_cancel₀ (hA i)
  have h2 : Matrix.diagonal (P.siteA r) * Matrix.diagonal (fun i => (P.siteA r i)⁻¹) = 1 := by
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]; congr 1; funext i
    exact mul_inv_cancel₀ (hA i)
  induction j with
  | zero => rw [pow_zero, pow_zero, Matrix.mul_one, h2]
  | succ j ih =>
    rw [pow_succ, ih, pow_succ]; unfold halfStepL
    calc _ = Matrix.diagonal (P.siteA r) * (P.matB r) ^ j *
          (Matrix.diagonal (fun i => (P.siteA r i)⁻¹) * Matrix.diagonal (P.siteA r)) *
          P.matB r * Matrix.diagonal (fun i => (P.siteA r i)⁻¹) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [h1]; simp only [Matrix.mul_one, Matrix.mul_assoc]

/-- Sup-norm bounds pass from `B^j` to `L^j` at the cost `M_A / A_min`. -/
theorem halfStepL_pow_le (P : ResetParams Ω) (r : Ω → ℂ) {A_min M_A C : ℝ} (hAmin : 0 < A_min)
    (hMA : 0 ≤ M_A) (hC : 0 ≤ C) (hA_lo : ∀ i, A_min ≤ ‖P.siteA r i‖)
    (hA_hi : ∀ i, ‖P.siteA r i‖ ≤ M_A) (j : ℕ)
    (hB : ∀ v : Ω → ℂ, ‖(P.matB r) ^ j *ᵥ v‖ ≤ C * ‖v‖) (v : Ω → ℂ) :
    ‖(halfStepL P r ^ j) *ᵥ v‖ ≤ M_A / A_min * C * ‖v‖ := by
  have hA : ∀ i, P.siteA r i ≠ 0 := fun i => norm_pos_iff.1 (lt_of_lt_of_le hAmin (hA_lo i))
  rw [halfStepL_pow P r hA, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  have h1 : ‖Matrix.diagonal (fun i => (P.siteA r i)⁻¹) *ᵥ v‖ ≤ 1 / A_min * ‖v‖ := by
    rw [pi_norm_le_iff_of_nonneg (by positivity)]; intro i
    rw [Matrix.mulVec_diagonal, norm_mul, norm_inv, ← one_div]
    exact mul_le_mul (one_div_le_one_div_of_le hAmin (hA_lo i)) (norm_le_pi_norm v i)
      (norm_nonneg _) (by positivity)
  rw [pi_norm_le_iff_of_nonneg (by positivity)]; intro i
  rw [Matrix.mulVec_diagonal, norm_mul]
  calc ‖P.siteA r i‖ * ‖((P.matB r) ^ j *ᵥ (Matrix.diagonal (fun i => (P.siteA r i)⁻¹) *ᵥ v)) i‖
      ≤ M_A * (C * (1 / A_min * ‖v‖)) := mul_le_mul (hA_hi i)
        ((norm_le_pi_norm _ i).trans ((hB _).trans (mul_le_mul_of_nonneg_left h1 hC)))
        (norm_nonneg _) hMA
    _ = M_A / A_min * C * ‖v‖ := by ring

end

end Anderson3D.GapAReset2
