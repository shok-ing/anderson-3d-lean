import Anderson3D.TraceOrliczBridge

/-!
# Site densities: dissipative matrices, existence of inverses and change of the endpoint damping

* `ker_vanish`, `exists_inv_of_ker` : a kernel vector of `H - E - d` with `Im d ≥ 0` vanishes where `Im d > 0`.
* `exists_inv_pos` : `H - E - d` is invertible if `Im d > 0` everywhere.
* `exists_inv_of_inv` : it is invertible if `d` vanishes off a set on which `Im d > 0`, and if there is an inverse
  for a damping supported in this set.
* `endpoint_perturb` : the diagonal bound of the endpoint survives a small change of the damping.

-/

namespace Anderson3D.Dens

open scoped BigOperators
open AndersonTools.Traces

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma ker_vanish {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (E : ℝ) {d : ι → ℂ} (hd : ∀ i, 0 ≤ (d i).im)
    {v : ι → ℂ} (hv : (H - (E : ℂ) • 1 - Matrix.diagonal d).mulVec v = 0) (i : ι) (hi : 0 < (d i).im) :
    v i = 0 := by
  have hH_im : (cInner v ((H - (E : ℂ) • 1).mulVec v)).im = 0 := by
    have hconj : star (cInner v ((H - (E : ℂ) • 1).mulVec v)) = cInner v ((H - (E : ℂ) • 1).mulVec v) := by
      rw [cInner_conj_symm, cInner_mulVec_left, Matrix.conjTranspose_sub, hH.eq, Matrix.conjTranspose_smul,
        Matrix.conjTranspose_one]
      simp
    exact Complex.conj_eq_iff_im.mp hconj
  have hq : (cInner v ((Matrix.diagonal d).mulVec v)).im = ∑ j, (d j).im * ‖v j‖ ^ 2 := by
    unfold cInner
    rw [Complex.im_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.mulVec_diagonal]
    have h1 : star (v j) * (d j * v j) = d j * ((‖v j‖ ^ 2 : ℝ) : ℂ) := by
      calc star (v j) * (d j * v j) = d j * (star (v j) * v j) := by ring
        _ = d j * ((‖v j‖ ^ 2 : ℝ) : ℂ) := by rw [Complex.star_def, Complex.conj_mul']; push_cast; ring
    rw [h1, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]; ring
  have h0 : ∑ j, (d j).im * ‖v j‖ ^ 2 = 0 := by
    have h := congrArg (fun w => (cInner v w).im) hv
    rw [Matrix.sub_mulVec, cInner_sub_right, Complex.sub_im, hH_im, hq] at h
    simpa [cInner] using h
  have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => mul_nonneg (hd j) (sq_nonneg _)).mp h0 i
    (Finset.mem_univ i)
  rcases mul_eq_zero.mp h1 with h | h
  · exact absurd h hi.ne'
  · exact norm_eq_zero.mp (sq_eq_zero_iff.mp h)

lemma exists_inv_of_ker {M : Matrix ι ι ℂ} (h : ∀ v, M.mulVec v = 0 → v = 0) :
    ∃ U : Matrix ι ι ℂ, M * U = 1 ∧ U * M = 1 := by
  have hdet : M.det ≠ 0 := fun h0 => by
    obtain ⟨v, hv, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
    exact hv (h v hv0)
  have hu : IsUnit M.det := isUnit_iff_ne_zero.mpr hdet
  exact ⟨M⁻¹, Matrix.mul_nonsing_inv M hu, Matrix.nonsing_inv_mul M hu⟩

lemma exists_inv_pos {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (E : ℝ) {d : ι → ℂ} (hd : ∀ i, 0 < (d i).im) :
    ∃ U : Matrix ι ι ℂ, (H - (E : ℂ) • 1 - Matrix.diagonal d) * U = 1 ∧
      U * (H - (E : ℂ) • 1 - Matrix.diagonal d) = 1 :=
  exists_inv_of_ker fun _ hv => funext fun i => ker_vanish hH E (fun i => (hd i).le) hv i (hd i)

lemma exists_inv_of_inv {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (E : ℝ) {d d' : ι → ℂ} {S : Finset ι}
    {U : Matrix ι ι ℂ} (hU : U * (H - (E : ℂ) • 1 - Matrix.diagonal d) = 1) (hd : ∀ i ∉ S, d i = 0)
    (hd' : ∀ i ∉ S, d' i = 0) (hpos : ∀ i ∈ S, 0 < (d' i).im) :
    ∃ U' : Matrix ι ι ℂ, (H - (E : ℂ) • 1 - Matrix.diagonal d') * U' = 1 ∧
      U' * (H - (E : ℂ) • 1 - Matrix.diagonal d') = 1 := by
  have hnn : ∀ i, 0 ≤ (d' i).im := fun i => by
    by_cases hi : i ∈ S
    · exact (hpos i hi).le
    · rw [hd' i hi]; exact le_rfl
  refine exists_inv_of_ker fun v hv => ?_
  have hS : ∀ i ∈ S, v i = 0 := fun i hi => ker_vanish hH E hnn hv i (hpos i hi)
  have h1 : (Matrix.diagonal d').mulVec v = 0 := by
    funext i; rw [Matrix.mulVec_diagonal]
    by_cases hi : i ∈ S
    · rw [hS i hi, mul_zero]; rfl
    · rw [hd' i hi, zero_mul]; rfl
  have h2 : (Matrix.diagonal d).mulVec v = 0 := by
    funext i; rw [Matrix.mulVec_diagonal]
    by_cases hi : i ∈ S
    · rw [hS i hi, mul_zero]; rfl
    · rw [hd i hi, zero_mul]; rfl
  have h3 : (H - (E : ℂ) • 1 - Matrix.diagonal d).mulVec v = 0 := by
    rw [Matrix.sub_mulVec, h2]
    rwa [Matrix.sub_mulVec, h1] at hv
  calc v = (U * (H - (E : ℂ) • 1 - Matrix.diagonal d)).mulVec v := by rw [hU, Matrix.one_mulVec]
    _ = 0 := by rw [← Matrix.mulVec_mulVec, h3, Matrix.mulVec_zero]

/-- **Change of the endpoint damping.** `d` and `d'` vanish off `A`, `Im d ≥ s` on `A`, and `|d - d'| ≤ s/8`. -/
theorem endpoint_perturb {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (E : ℝ) {d d' : ι → ℂ} {A : Finset ι}
    {U : Matrix ι ι ℂ} {s C : ℝ} (hs : 0 < s)
    (hU1 : (H - (E : ℂ) • 1 - Matrix.diagonal d) * U = 1) (hU2 : U * (H - (E : ℂ) • 1 - Matrix.diagonal d) = 1)
    (hd : ∀ i ∉ A, d i = 0) (hd' : ∀ i ∉ A, d' i = 0) (him : ∀ i ∈ A, s ≤ (d i).im)
    (hdd : ∀ i ∈ A, ‖d' i - d i‖ ≤ s / 8) (hC : ∀ i ∈ A, (U i i).im ≤ C) :
    ∃ U' : Matrix ι ι ℂ, (H - (E : ℂ) • 1 - Matrix.diagonal d') * U' = 1 ∧
      U' * (H - (E : ℂ) • 1 - Matrix.diagonal d') = 1 ∧ ∀ i ∈ A, (U' i i).im ≤ 2 * C := by
  have him' : ∀ i ∈ A, s / 2 ≤ (d' i).im := fun i hi => by
    have h1 := (Complex.abs_im_le_norm (d' i - d i)).trans (hdd i hi)
    rw [Complex.sub_im] at h1
    linarith [(abs_le.mp h1).1, him i hi]
  obtain ⟨U', h1, h2⟩ := exists_inv_of_inv hH E hU2 hd hd' fun i hi => by linarith [him' i hi]
  refine ⟨U', h1, h2, fun x hx => ?_⟩
  have e1 : U' - U = U' * Matrix.diagonal (fun i => d' i - d i) * U := by
    have h3 : Matrix.diagonal (fun i => d' i - d i) =
        (H - (E : ℂ) • 1 - Matrix.diagonal d) - (H - (E : ℂ) • 1 - Matrix.diagonal d') := by
      rw [← Matrix.diagonal_sub]; abel
    rw [h3, Matrix.mul_sub, Matrix.sub_mul, h2, Matrix.one_mul, Matrix.mul_assoc, hU1, Matrix.mul_one]
  have hw : ∀ (e : ι → ℂ) (W : ι → ℝ) (c : ℝ), (∀ i ∉ A, e i = 0) → (∀ i ∈ A, c ≤ (e i).im) → 0 ≤ c →
      c * ∑ i ∈ A, W i ^ 2 ≤ ∑ i, (e i).im * W i ^ 2 := fun e W c h0 h3 hc => by
    rw [Finset.mul_sum, ← Finset.sum_subset (Finset.subset_univ A) fun i _ hi => by rw [h0 i hi]; simp]
    exact Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_right (h3 i hi) (sq_nonneg _)
  have a1 : (s / 2) * ∑ i ∈ A, ‖U' x i‖ ^ 2 ≤ (U' x x).im := by
    rw [(im_diag_eq_sum_dissipative hH E h1 h2 x).2]
    exact hw d' _ _ hd' him' (by linarith)
  have a2 : s * ∑ i ∈ A, ‖U i x‖ ^ 2 ≤ (U x x).im := by
    rw [(im_diag_eq_sum_dissipative hH E hU1 hU2 x).1]
    exact hw d _ _ hd him hs.le
  have a3 : (U' x x).im - (U x x).im ≤ s / 8 * ∑ i ∈ A, ‖U' x i‖ * ‖U i x‖ := by
    rw [← Complex.sub_im, ← Matrix.sub_apply, e1]
    refine ((le_abs_self _).trans (Complex.abs_im_le_norm _)).trans ?_
    rw [Matrix.mul_apply, Finset.mul_sum,
      ← Finset.sum_subset (Finset.subset_univ A) fun i _ hi => by
        rw [Matrix.mul_diagonal, hd i hi, hd' i hi]; simp]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi => ?_)
    rw [Matrix.mul_diagonal, norm_mul, norm_mul]
    nlinarith [hdd i hi, mul_nonneg (norm_nonneg (U' x i)) (norm_nonneg (U i x))]
  have a4 : ∑ i ∈ A, ‖U' x i‖ * ‖U i x‖ ≤ (∑ i ∈ A, ‖U' x i‖ ^ 2 + ∑ i ∈ A, ‖U i x‖ ^ 2) / 2 := by
    rw [← Finset.sum_add_distrib, Finset.sum_div]
    exact Finset.sum_le_sum fun i _ => by nlinarith [sq_nonneg (‖U' x i‖ - ‖U i x‖)]
  have a5 := mul_le_mul_of_nonneg_left a4 hs.le
  have a6 : 0 ≤ s * ∑ i ∈ A, ‖U i x‖ ^ 2 := mul_nonneg hs.le (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have := hC x hx
  linarith

end

end Anderson3D.Dens
