import Anderson3D.Cauchy2DNoise

/-!
# Finite resolvents with site-dependent absorption

`A` is a real symmetric matrix on a finite set `V`, `z : V → ℂ` a diagonal, `gr A z = (A + diag z)⁻¹`. The number
`-(z x).im` is the absorption at `x`. No geometry is used in this file.

* `energy_ineq`: the weighted energy inequality behind all decay, cutting and cutoff estimates.
* `ward`: `∑_y (absorption at y) ‖G y x‖² = Im G x x`.
* `gr_update`: the rank-one formula.
-/

open MeasureTheory Filter Topology Matrix Finset

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false

namespace Anderson3D.Cauchy2D

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- `A + diag z`. -/
noncomputable def op (A : Matrix V V ℝ) (z : V → ℂ) : Matrix V V ℂ := A.map (fun r => (r : ℂ)) + diagonal z

/-- The resolvent `(A + diag z)⁻¹`. -/
noncomputable def gr (A : Matrix V V ℝ) (z : V → ℂ) : Matrix V V ℂ := (op A z)⁻¹

/-- Real potential `v` and absorption `T`. -/
noncomputable def pot (v T : V → ℝ) : V → ℂ := fun x => (v x : ℂ) - Complex.I * T x

@[simp] lemma pot_im (v T : V → ℝ) (x : V) : (pot v T x).im = -T x := by simp [pot]

@[simp] lemma pot_re (v T : V → ℝ) (x : V) : (pot v T x).re = v x := by simp [pot]

lemma op_mulVec (A : Matrix V V ℝ) (z : V → ℂ) (u : V → ℂ) (x : V) :
    (op A z *ᵥ u) x = ∑ y, (A x y : ℂ) * u y + z x * u x := by
  rw [op, add_mulVec, Pi.add_apply, mulVec_diagonal]
  simp [mulVec, dotProduct]

lemma op_apply (A : Matrix V V ℝ) (z : V → ℂ) (x y : V) :
    op A z x y = (A x y : ℂ) + if x = y then z x else 0 := by
  simp [op, diagonal_apply]

/-- The weighted energy identity. -/
lemma energy_id {A : Matrix V V ℝ} (hA : A.IsSymm) (z : V → ℂ) (u : V → ℂ) (h : V → ℝ) :
    ∑ x, -(z x).im * h x * ‖u x‖ ^ 2
      = (1 / 2) * ∑ x, ∑ y, A x y * (h x - h y) * ((starRingEnd ℂ) (u x) * u y).im
        - ∑ x, h x * ((starRingEnd ℂ) (u x) * (op A z *ᵥ u) x).im := by
  have h1 : ∀ x, ((starRingEnd ℂ) (u x) * (op A z *ᵥ u) x).im
      = ∑ y, A x y * ((starRingEnd ℂ) (u x) * u y).im + (z x).im * ‖u x‖ ^ 2 := by
    intro x
    rw [op_mulVec, mul_add, Finset.mul_sum, Complex.add_im, Complex.im_sum]
    congr 1
    · refine Finset.sum_congr rfl fun y _ => ?_
      rw [mul_left_comm, Complex.im_ofReal_mul]
    · rw [mul_left_comm, Complex.conj_mul', ← Complex.ofReal_pow, Complex.im_mul_ofReal]
  have h2 : ∑ x, ∑ y, A x y * (h x - h y) * ((starRingEnd ℂ) (u x) * u y).im
      = 2 * ∑ x, h x * ∑ y, A x y * ((starRingEnd ℂ) (u x) * u y).im := by
    have e1 : ∑ x, ∑ y, A x y * h y * ((starRingEnd ℂ) (u x) * u y).im
        = -∑ x, ∑ y, A x y * h x * ((starRingEnd ℂ) (u x) * u y).im := by
      rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [hA.apply x y]
      simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im]
      ring
    have e2 : ∑ x, ∑ y, A x y * (h x - h y) * ((starRingEnd ℂ) (u x) * u y).im
        = ∑ x, ∑ y, A x y * h x * ((starRingEnd ℂ) (u x) * u y).im
          - ∑ x, ∑ y, A x y * h y * ((starRingEnd ℂ) (u x) * u y).im := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun y _ => by ring
    rw [e2, e1, sub_neg_eq_add, ← two_mul]
    congr 1
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun y _ => by ring
  rw [h2]
  simp only [h1, mul_add, Finset.sum_add_distrib]
  have : ∑ x, -(z x).im * h x * ‖u x‖ ^ 2 = -∑ x, h x * ((z x).im * ‖u x‖ ^ 2) := by
    rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun x _ => by ring
  rw [this]; ring

/-- **Weighted energy inequality.** -/
theorem energy_ineq {A : Matrix V V ℝ} (hA : A.IsSymm) (z : V → ℂ) (u : V → ℂ) {h : V → ℝ} (hh : ∀ x, 0 ≤ h x) :
    ∑ x, -(z x).im * h x * ‖u x‖ ^ 2
      ≤ (1 / 2) * ∑ x, ∑ y, |A x y| * |h x - h y| * (‖u x‖ * ‖u y‖) + ∑ x, h x * (‖u x‖ * ‖(op A z *ᵥ u) x‖) := by
  rw [energy_id hA, sub_eq_add_neg]
  refine add_le_add (mul_le_mul_of_nonneg_left ?_ (by norm_num)) ?_
  · refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
    refine (le_abs_self _).trans ?_
    rw [abs_mul, abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine (Complex.abs_im_le_norm _).trans ?_
    rw [norm_mul, Complex.norm_conj]
  · rw [← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun x _ => ?_
    rw [← mul_neg]
    refine mul_le_mul_of_nonneg_left ?_ (hh x)
    refine (neg_le_abs _).trans ((Complex.abs_im_le_norm _).trans ?_)
    rw [norm_mul, Complex.norm_conj]

/-- Positive absorption everywhere makes the matrix invertible. -/
lemma det_ne_zero {A : Matrix V V ℝ} (hA : A.IsSymm) {z : V → ℂ} (hz : ∀ x, (z x).im < 0) : (op A z).det ≠ 0 := by
  intro h0
  obtain ⟨u, hu, h1⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
  have h2 := energy_id hA z u (fun _ => 1)
  simp only [h1, mul_one, sub_self, mul_zero, zero_mul, Finset.sum_const_zero, Pi.zero_apply, Complex.zero_im] at h2
  refine hu (funext fun x => ?_)
  have h3 := (Finset.sum_eq_zero_iff_of_nonneg (fun x _ => mul_nonneg (by linarith [hz x]) (sq_nonneg ‖u x‖))).1 h2 x
    (Finset.mem_univ x)
  have h4 : ‖u x‖ ^ 2 = 0 := (mul_eq_zero.1 h3).resolve_left (by linarith [hz x])
  simpa using h4

lemma op_symm {A : Matrix V V ℝ} (hA : A.IsSymm) (z : V → ℂ) : (op A z)ᵀ = op A z := by
  ext x y
  rw [transpose_apply, op_apply, op_apply, hA.apply]
  by_cases h : x = y
  · subst h; rfl
  · simp [h, Ne.symm h]

lemma gr_symm {A : Matrix V V ℝ} (hA : A.IsSymm) (z : V → ℂ) (x y : V) : gr A z x y = gr A z y x := by
  have : (gr A z)ᵀ = gr A z := by rw [gr, transpose_nonsing_inv, op_symm hA]
  rw [← transpose_apply (gr A z) y x, this]

lemma op_mul_gr {A : Matrix V V ℝ} {z : V → ℂ} (h : (op A z).det ≠ 0) : op A z * gr A z = 1 :=
  mul_nonsing_inv _ (isUnit_iff_ne_zero.2 h)

lemma gr_mul_op {A : Matrix V V ℝ} {z : V → ℂ} (h : (op A z).det ≠ 0) : gr A z * op A z = 1 :=
  nonsing_inv_mul _ (isUnit_iff_ne_zero.2 h)

/-- The column of the resolvent started at `x`. -/
lemma op_mulVec_col {A : Matrix V V ℝ} {z : V → ℂ} (h : (op A z).det ≠ 0) (x y : V) :
    (op A z *ᵥ fun y => gr A z y x) y = if y = x then 1 else 0 := by
  have := congrFun (congrFun (op_mul_gr h) y) x
  rwa [mul_apply, one_apply] at this

/-- **Ward identity.** -/
theorem ward {A : Matrix V V ℝ} (hA : A.IsSymm) {z : V → ℂ} (h : (op A z).det ≠ 0) (x : V) :
    ∑ y, -(z y).im * ‖gr A z y x‖ ^ 2 = (gr A z x x).im := by
  have := energy_id hA z (fun y => gr A z y x) (fun _ => 1)
  simp only [op_mulVec_col h, mul_one, sub_self, mul_zero, zero_mul, Finset.sum_const_zero, one_mul] at this
  rw [this, Finset.sum_eq_single x (fun y _ hy => by simp [hy]) (by simp)]
  simp

lemma ward' {A : Matrix V V ℝ} (hA : A.IsSymm) {z : V → ℂ} (h : (op A z).det ≠ 0) (x : V) :
    ∑ y, -(z y).im * ‖gr A z x y‖ ^ 2 = (gr A z x x).im := by
  rw [← ward hA h]; exact Finset.sum_congr rfl fun y _ => by rw [gr_symm hA]

lemma mul_sq_le_im {A : Matrix V V ℝ} (hA : A.IsSymm) {z : V → ℂ} (hz : ∀ x, (z x).im < 0) (x y : V) :
    -(z y).im * ‖gr A z y x‖ ^ 2 ≤ (gr A z x x).im := by
  rw [← ward hA (det_ne_zero hA hz)]
  exact Finset.single_le_sum (f := fun y => -(z y).im * ‖gr A z y x‖ ^ 2)
    (fun y _ => mul_nonneg (by linarith [hz y]) (sq_nonneg _)) (Finset.mem_univ y)

lemma im_gr_nonneg {A : Matrix V V ℝ} (hA : A.IsSymm) {z : V → ℂ} (hz : ∀ x, (z x).im < 0) (x : V) :
    0 ≤ (gr A z x x).im :=
  (mul_nonneg (by linarith [hz x]) (sq_nonneg _)).trans (mul_sq_le_im hA hz x x)

lemma norm_gr_diag_le {A : Matrix V V ℝ} (hA : A.IsSymm) {z : V → ℂ} (hz : ∀ x, (z x).im < 0) (x : V) :
    ‖gr A z x x‖ ≤ (-(z x).im)⁻¹ := by
  have h0 : 0 < -(z x).im := by linarith [hz x]
  have h1 := (mul_sq_le_im hA hz x x).trans ((le_abs_self _).trans (Complex.abs_im_le_norm _))
  rcases (norm_nonneg (gr A z x x)).eq_or_lt with h | h
  · rw [← h]; positivity
  · rw [le_inv_comm₀ h h0, inv_eq_one_div, le_div_iff₀ h]
    by_contra hc
    push Not at hc
    nlinarith

lemma im_gr_le {A : Matrix V V ℝ} (hA : A.IsSymm) {z : V → ℂ} (hz : ∀ x, (z x).im < 0) (x : V) :
    (gr A z x x).im ≤ (-(z x).im)⁻¹ :=
  ((le_abs_self _).trans (Complex.abs_im_le_norm _)).trans (norm_gr_diag_le hA hz x)

lemma norm_gr_sq_le {A : Matrix V V ℝ} (hA : A.IsSymm) {z : V → ℂ} (hz : ∀ x, (z x).im < 0) (x y : V) :
    ‖gr A z x y‖ ^ 2 ≤ (-(z x).im)⁻¹ * (-(z y).im)⁻¹ := by
  have h0 : 0 < -(z x).im := by linarith [hz x]
  have h1 := (mul_sq_le_im hA hz y x).trans (im_gr_le hA hz y)
  rw [inv_mul_eq_div, le_div_iff₀ h0]
  linarith

/-! ### Rank-one change of the diagonal -/

lemma gr_sub_gr {A A' : Matrix V V ℝ} {z z' : V → ℂ} (h : (op A z).det ≠ 0) (h' : (op A' z').det ≠ 0) :
    gr A' z' - gr A z = gr A z * (op A z - op A' z') * gr A' z' := by
  rw [mul_sub, sub_mul, gr_mul_op h, one_mul, mul_assoc, op_mul_gr h', mul_one]

/-- The resolvent after adding `s` to the diagonal at `e`. -/
lemma gr_update {A : Matrix V V ℝ} {z : V → ℂ} {e : V} {s : ℂ} (h : (op A z).det ≠ 0)
    (h' : (op A (z + Pi.single e s)).det ≠ 0) :
    1 + s * gr A z e e ≠ 0 ∧ ∀ x y, gr A (z + Pi.single e s) x y - gr A z x y
      = -(s / (1 + s * gr A z e e)) * (gr A z x e * gr A z e y) := by
  have h1 : ∀ x y, gr A (z + Pi.single e s) x y - gr A z x y = -s * gr A z x e * gr A (z + Pi.single e s) e y := by
    intro x y
    have h2 := congrFun (congrFun (gr_sub_gr h h') x) y
    rw [Matrix.sub_apply] at h2
    rw [h2]
    have h3 : op A z - op A (z + Pi.single e s) = Matrix.single e e (-s) := by
      ext a b
      rw [Matrix.sub_apply, op_apply, op_apply, Matrix.single_apply]
      by_cases hab : a = b
      · subst hab
        by_cases hae : e = a
        · subst hae; simp
        · simp [hae, Ne.symm hae]
      · by_cases hae : e = a
        · subst hae; simp [hab]
        · simp [hab, hae]
    rw [h3, mul_assoc, mul_apply, Finset.sum_eq_single e]
    · simp only [Matrix.single_mul_apply_same]; ring
    · intro b _ hb
      rw [Matrix.single_mul_apply_of_ne _ _ _ _ _ hb, mul_zero]
    · simp
  have h4 : ∀ y, gr A (z + Pi.single e s) e y * (1 + s * gr A z e e) = gr A z e y := fun y => by
    linear_combination h1 e y
  have h5 : 1 + s * gr A z e e ≠ 0 := by
    intro h0
    have h6 := h4 e
    rw [h0, mul_zero] at h6
    rw [← h6, mul_zero, add_zero] at h0
    exact one_ne_zero h0
  refine ⟨h5, fun x y => ?_⟩
  rw [h1 x y, ← h4 y]
  field_simp

/-! ### Regularity in the diagonal -/

lemma continuous_op_det (A : Matrix V V ℝ) : Continuous fun z : V → ℂ => (op A z).det := by
  refine Continuous.matrix_det ?_
  unfold op
  exact continuous_const.add (Continuous.matrix_diagonal continuous_id)

lemma gr_apply (A : Matrix V V ℝ) (z : V → ℂ) (x y : V) : gr A z x y = ((op A z).det)⁻¹ * (op A z).adjugate x y := by
  rw [gr, Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul]

lemma measurable_gr (A : Matrix V V ℝ) (x y : V) : Measurable fun z : V → ℂ => gr A z x y := by
  simp only [gr_apply]
  refine (continuous_op_det A).measurable.inv.mul ?_
  have : Continuous fun z : V → ℂ => (op A z).adjugate := by
    refine Continuous.matrix_adjugate ?_
    unfold op
    exact continuous_const.add (Continuous.matrix_diagonal continuous_id)
  exact (this.matrix_elem x y).measurable

lemma continuousAt_gr {A : Matrix V V ℝ} {z : V → ℂ} (h : (op A z).det ≠ 0) (x y : V) :
    ContinuousAt (fun z : V → ℂ => gr A z x y) z := by
  simp only [gr_apply]
  refine ((continuous_op_det A).continuousAt.inv₀ h).mul ?_
  have : Continuous fun z : V → ℂ => (op A z).adjugate := by
    refine Continuous.matrix_adjugate ?_
    unfold op
    exact continuous_const.add (Continuous.matrix_diagonal continuous_id)
  exact (this.matrix_elem x y).continuousAt

lemma differentiableAt_det {M : ℂ → Matrix V V ℂ} {w : ℂ} (h : ∀ x y, DifferentiableAt ℂ (fun w => M w x y) w) :
    DifferentiableAt ℂ (fun w => (M w).det) w := by
  simp only [det_apply]
  refine DifferentiableAt.fun_sum fun σ _ => DifferentiableAt.fun_const_smul ?_ _
  exact DifferentiableAt.fun_finsetProd fun i _ => h _ _

lemma differentiableAt_gr {A : Matrix V V ℝ} {z : ℂ → V → ℂ} {w : ℂ} (hz : ∀ x, DifferentiableAt ℂ (fun w => z w x) w)
    (h : (op A (z w)).det ≠ 0) (x y : V) : DifferentiableAt ℂ (fun w => gr A (z w) x y) w := by
  simp only [gr_apply]
  have h1 : ∀ x y, DifferentiableAt ℂ (fun w => op A (z w) x y) w := by
    intro x y
    simp only [op_apply]
    by_cases hxy : x = y
    · simpa [hxy] using (hz y).const_add (A y y : ℂ)
    · simp [hxy]
  refine ((differentiableAt_det h1).inv h).mul ?_
  simp only [adjugate_apply]
  refine differentiableAt_det fun a b => ?_
  simp only [updateRow_apply]
  by_cases hab : a = y
  · simp [hab]
  · simpa [hab] using h1 a b

end Anderson3D.Cauchy2D
