import Anderson3D.MsdCross

/-!
# Cross blocks with a truncation by the size of the terminal components

A bound of a Schatten norm of `Y` is one way to count its large singular values. A splitting
`Y = Y₁ + Y₂` with `‖Y₁‖ ≤ M / 2` and a small Hilbert-Schmidt norm of `Y₂` serves the same purpose.

* `exists_trunc_split`: then `Y` has a truncation of norm `M` that changes it by a matrix of rank at most
  `4 ‖Y₂‖₂² / M²`.
* `cross_block_rank`: `cross_block` (`MsdCross`) for a given truncation. The proof is the same.
-/

set_option linter.unusedSectionVars false

namespace Anderson3D.Msd

open Finset Matrix AndersonTools.Traces
open scoped BigOperators ComplexOrder

noncomputable section

variable {n : Type*} [Fintype n] [DecidableEq n]

lemma rank_proj {Q : Matrix n n ℂ} (hQh : Qᴴ = Q) (hQQ : Q * Q = Q) : (Q.rank : ℂ) = Q.trace := by
  have hH : Q.IsHermitian := hQh
  have hev : ∀ i, hH.eigenvalues i = 0 ∨ hH.eigenvalues i = 1 := fun i => by
    have h1 := mulVec_eigenvectorBasis_csmul hH i
    have h2 : Q *ᵥ (Q *ᵥ ⇑(hH.eigenvectorBasis i)) = Q *ᵥ ⇑(hH.eigenvectorBasis i) := by rw [Matrix.mulVec_mulVec, hQQ]
    rw [h1, Matrix.mulVec_smul, h1, smul_smul] at h2
    have h3 := congrArg (fun v => cInner (⇑(hH.eigenvectorBasis i)) v) h2
    simp only [cInner_smul_right, cInner_eigenvectorBasis, ↓reduceIte, mul_one] at h3
    have h4 : hH.eigenvalues i * hH.eigenvalues i = hH.eigenvalues i := by exact_mod_cast h3
    rcases eq_or_ne (hH.eigenvalues i) 0 with h | h
    · exact Or.inl h
    · exact Or.inr (mul_left_cancel₀ h (by rw [h4, mul_one]))
  rw [hH.rank_eq_card_non_zero_eigs, hH.trace_eq_sum_eigenvalues, Fintype.card_subtype, card_filter]
  push_cast
  refine sum_congr rfl fun i _ => ?_
  rcases hev i with h | h <;> simp [h]

/-- **Truncation from a splitting.** -/
theorem exists_trunc_split {Y Y₁ Y₂ : Matrix n n ℂ} (e : Y = Y₁ + Y₂) {M : ℝ} (hM : 0 < M) (h1 : OpNormLe Y₁ (M / 2)) :
    ∃ Q : Matrix n n ℂ, OpNormLe (Y * Q) M ∧ OpNormLe Q 1 ∧ ((Y - Y * Q).rank : ℝ) ≤ 4 * hsNormSq Y₂ / M ^ 2 := by
  obtain ⟨Q₀, a1, a2, a3⟩ := exists_trunc Y₂ (half_pos hM) 1
  have hsch : schat 1 Y₂ = hsNormSq Y₂ := by
    have hP := isHermitian_conjTranspose_mul_self Y₂
    rw [hsNormSq_eq_trace_conjTranspose_mul, hP.trace_eq_sum_eigenvalues, Complex.re_sum, schat]
    exact sum_congr rfl fun i _ => by simp
  obtain ⟨R, b1, b2, b3, b4⟩ := exists_proj (Y₂ - Y₂ * Q₀)
  have hRr : R.rank = (Y₂ - Y₂ * Q₀).rank := by
    have := (rank_proj b1 b2).trans b4
    exact_mod_cast this
  have hQ : OpNormLe (1 - R) 1 := by
    have hh : (1 - R)ᴴ * (1 - R) = 1 - R := by
      rw [conjTranspose_sub, conjTranspose_one, b1]
      calc (1 - R) * (1 - R) = 1 - R - R + R * R := by noncomm_ring
        _ = _ := by rw [b2]; abel
    refine (opNormLe_iff_sq _ zero_le_one).2 fun v => ?_
    have h2 : vecNormSq ((1 - R) *ᵥ v) + vecNormSq (R *ᵥ v) = vecNormSq v := by
      rw [← quad_gram, ← quad_gram, hh, b1, b2, ← Complex.add_re, ← cInner_add_right, ← Matrix.add_mulVec,
        sub_add_cancel, Matrix.one_mulVec, cInner_self_re]
    have := vecNormSq_nonneg (R *ᵥ v)
    linarith
  refine ⟨1 - R, ?_, hQ, ?_⟩
  · have e2 : Y₂ * (1 - R) = (Y₂ * Q₀) * (1 - R) := by
      have : (Y₂ - Y₂ * Q₀) * (1 - R) = 0 := by rw [mul_sub, mul_one, b3, sub_self]
      rw [sub_mul, sub_eq_zero] at this; exact this
    rw [e, add_mul, e2]
    have h3 := opNormLe_add (opNormLe_mul h1 hQ) (opNormLe_mul a1 hQ)
    rwa [mul_one, add_halves] at h3
  · have e3 : Y - Y * (1 - R) = Y * R := by noncomm_ring
    have h4 : ((Y - Y * (1 - R)).rank : ℝ) ≤ (Y₂ - Y₂ * Q₀).rank := by
      rw [e3, ← hRr]; exact_mod_cast rank_mul_le_right _ _
    rw [hsch] at a3
    rw [le_div_iff₀ (by positivity)]
    have h5 := mul_le_mul_of_nonneg_right h4 (sq_nonneg M)
    have e4 : (M / 2) ^ (2 * 1) = M ^ 2 / 4 := by ring
    rw [e4] at a3
    linarith

/-- **A cross block at real energies, for a given truncation.** -/
theorem cross_block_rank {X : n → ℝ} (hX : ∀ a, 0 ≤ X a) (hX1 : ∀ a, X a ≤ 1) {A Y : Matrix n n ℂ} {V : n → ℂ}
    (hY : Y = A + Y * diagonal V * A) (hY1 : Y = A + A * diagonal V * Y) {α v0 M lam : ℝ} (hA : OpNormLe A α)
    (hα : 1 ≤ α) (hV : ∀ a, ‖V a‖ ≤ v0) (hv0 : 1 ≤ v0) (hM : 1 ≤ M) (hl : 0 < lam) (hl1 : lam ≤ 1) (r : ℕ)
    {Q : Matrix n n ℂ} (hQ1 : OpNormLe (Y * Q) M) (hQ2 : OpNormLe Q 1)
    {I₁ I₂ : Finset n} (h1 : ∀ a ∈ I₁, X a = 0) (h2 : ∀ a ∈ I₂, X a = 1)
    (hC : OpNormLe (projMat I₁ * Y * projMat I₂) 1) {sc : ℝ} (hsc : 0 ≤ sc) :
    gd ((sc : ℂ) • (projMat I₁ * Y * projMat I₂)) ≤
      2 * (sc * r.factorial * (4 * α * v0 * M) * (30 * α * v0 ^ 2 * M) ^ r) ^ 2 *
          (lam ^ (2 * r) * hsNormSq A + (lam ^ (2 * r))⁻¹ * momS X r A) +
        (r + 1) * ((Y - Y * Q).rank : ℝ) * Real.log (1 + sc ^ 2) := by
  have hDV : OpNormLe (diagonal V) v0 := opNormLe_diagonal _ (by linarith) hV
  have hYs : hsNorm (Y * Q) ≤ (1 + M * v0) * hsNorm A := by
    have e : Y * Q = A * Q + A * (diagonal V * (Y * Q)) := by
      conv_lhs => rw [hY1]
      noncomm_ring
    rw [e]
    refine (hsNorm_add_le _ _).trans ((add_le_add (hs_mul_right hQ2) (hs_mul_right (opNormLe_mul hDV hQ1))).trans
      (le_of_eq (by ring)))
  obtain ⟨Z, hZr, hZs⟩ := cross_decomp hX hX1 hY hY1 hA hα hV hv0 (by linarith : (0 : ℝ) ≤ M) hl hl1 hQ1 hYs rfl rfl rfl r
  set c : ℂ := (sc : ℂ) * ((-1) ^ r * (r.factorial : ℂ)) with hc
  have hcn : ‖c‖ = sc * r.factorial := by
    rw [hc, norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg hsc, Complex.norm_natCast]
  have hP : ∀ I : Finset n, OpNormLe (projMat I) 1 := fun I => opNormLe_diagonal _ zero_le_one fun i => by
    split_ifs <;> simp
  have hblock : (sc : ℂ) • (projMat I₁ * Y * projMat I₂) = c • (projMat I₁ * dd X r Y * projMat I₂) := by
    funext a b
    simp only [Matrix.smul_apply, projMat, Matrix.mul_diagonal, Matrix.diagonal_mul, smul_eq_mul, dd]
    split_ifs with ha hb
    · rw [h1 a ha, h2 b hb, hc]
      have hf : (r.factorial : ℂ) ≠ 0 := by exact_mod_cast r.factorial_ne_zero
      have h3 : ((-1 : ℂ) ^ r) * (-1) ^ r = 1 := by rw [← mul_pow]; simp
      push_cast
      rw [zero_sub]
      field_simp
      linear_combination (-(sc : ℂ) * Y a b) * h3
    all_goals simp
  set A' := c • (projMat I₁ * Z * projMat I₂) with hA'
  set B' := c • (projMat I₁ * (dd X r Y - Z) * projMat I₂) with hB'
  have hAB : (sc : ℂ) • (projMat I₁ * Y * projMat I₂) = A' + B' := by
    rw [hblock, hA', hB', ← smul_add]; congr 1; noncomm_ring
  have hop : OpNormLe ((sc : ℂ) • (projMat I₁ * Y * projMat I₂)) sc := by
    have := opNormLe_smul (sc : ℂ) hC
    rwa [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hsc, mul_one] at this
  refine (gd_lowRank hAB hop).trans (add_le_add ?_ ?_)
  · have e1 : hsNorm A' ≤ sc * r.factorial * hsNorm Z := by
      have : A' = (c • projMat I₁) * Z * projMat I₂ := by rw [hA', Matrix.smul_mul, Matrix.smul_mul]
      rw [this]
      refine (hs_mul_right (hP I₂)).trans ?_
      rw [mul_one, ← hcn]
      have h5 := hsNorm_mul_le_opNorm_mul_hsNorm (B := Z) (opNormLe_smul c (hP I₁))
      rwa [mul_one] at h5
    have g1 : 1 + M * v0 ≤ 2 * v0 * M := by nlinarith
    have g0 : 0 ≤ 1 + M * v0 := by positivity
    have g2 : 2 * (1 + M * v0) * α ≤ 4 * α * v0 * M := by nlinarith
    have g3 : 3 * (1 + 3 * (1 + M * v0) * α * v0) ≤ 30 * α * v0 ^ 2 * M := by
      have k1 : 3 * (1 + M * v0) * α * v0 ≤ 3 * (2 * v0 * M) * α * v0 := by gcongr
      have k2 : 1 ≤ α * v0 ^ 2 * M := one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le hα (one_le_pow₀ hv0)) hM
      nlinarith
    set a0 := hsNorm A
    set L := Real.sqrt (momS X r A)
    have ha0 : 0 ≤ a0 := hsNorm_nonneg A
    have hL0 : 0 ≤ L := Real.sqrt_nonneg _
    have hLs : L ^ 2 = momS X r A := Real.sq_sqrt (momS_nonneg X r A)
    have e2 : hsNorm A' ≤ sc * r.factorial * (4 * α * v0 * M) * (30 * α * v0 ^ 2 * M) ^ r *
        (lam ^ r * a0 + (lam ^ r)⁻¹ * L) := by
      refine e1.trans ?_
      have hp : (3 * (1 + 3 * (1 + M * v0) * α * v0)) ^ r ≤ (30 * α * v0 ^ 2 * M) ^ r :=
        pow_le_pow_left₀ (by positivity) g3 r
      calc _ ≤ sc * r.factorial * (2 * (1 + M * v0) * α * (3 * (1 + 3 * (1 + M * v0) * α * v0)) ^ r *
            (lam ^ r * a0 + (lam ^ r)⁻¹ * L)) := mul_le_mul_of_nonneg_left hZs (by positivity)
        _ ≤ sc * r.factorial * (4 * α * v0 * M * (30 * α * v0 ^ 2 * M) ^ r * (lam ^ r * a0 + (lam ^ r)⁻¹ * L)) := by gcongr
        _ = _ := by ring
    rw [← hsNorm_sq]
    refine (pow_le_pow_left₀ (hsNorm_nonneg _) e2 2).trans ?_
    rw [mul_pow, ← hLs, ← hsNorm_sq]
    have e3 : (lam ^ r * a0 + (lam ^ r)⁻¹ * L) ^ 2 ≤ 2 * (lam ^ (2 * r) * a0 ^ 2 + (lam ^ (2 * r))⁻¹ * L ^ 2) := by
      have h6 : lam ^ (2 * r) = (lam ^ r) ^ 2 := by rw [mul_comm, pow_mul]
      have h7 : ((lam ^ r) ^ 2)⁻¹ = ((lam ^ r)⁻¹) ^ 2 := (inv_pow _ _).symm
      rw [h6, h7, ← mul_pow, ← mul_pow]
      nlinarith [sq_nonneg (lam ^ r * a0 - (lam ^ r)⁻¹ * L)]
    refine (mul_le_mul_of_nonneg_left e3 (sq_nonneg _)).trans (le_of_eq (by ring))
  · refine mul_le_mul_of_nonneg_right ?_ (Real.log_nonneg (by nlinarith [sq_nonneg sc]))
    have e1 : B'.rank ≤ (r + 1) * (Y - Y * Q).rank := by
      have : B' = (c • projMat I₁) * (dd X r Y - Z) * projMat I₂ := by rw [hB', Matrix.smul_mul, Matrix.smul_mul]
      rw [this]
      exact (rank_mul_le_left _ _).trans ((rank_mul_le_right _ _).trans hZr)
    exact_mod_cast e1

end

end Anderson3D.Msd
