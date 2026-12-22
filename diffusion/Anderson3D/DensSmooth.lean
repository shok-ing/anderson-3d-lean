import Anderson3D.DensDamp
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Site densities: the smooth test

Two resolvents with constant positive dampings at distance `δ` differ, tested against a smooth function of the
energy with compact support, by at most `c(ψ) δ`; the bound does not depend on the size of the dampings.

Proof: for `h_j(s) = ∫ ψ^(j)(E) F(E + i s) dE` one has `h_j' = -i h_(j+1)`, so
`G = h_0 + i s h_1 - s² h_2 / 2` has the derivative `i s² h_3 / 2`; and `|F(E + i s)| ≤ δ / s²`.
-/

namespace Anderson3D.Dens

open scoped BigOperators Matrix ContDiff
open Set MeasureTheory Filter Topology
open AndersonTools.Traces

noncomputable section

section Strip

variable {F : ℂ → ℂ} {γ : ℝ} (hγ : 0 < γ) (hF : DifferentiableOn ℂ F {z | -γ < z.im})

lemma isOpen_strip (γ : ℝ) : IsOpen {z : ℂ | -γ < z.im} := isOpen_lt continuous_const Complex.continuous_im

lemma strip_mem {s : ℝ} (hs : -γ < s) (E : ℝ) : (E : ℂ) + (s : ℂ) * Complex.I ∈ {z : ℂ | -γ < z.im} := by simpa using hs

include hF in
lemma strip_cont {s : ℝ} (hs : -γ < s) : Continuous fun E : ℝ => F ((E : ℂ) + (s : ℂ) * Complex.I) :=
  hF.continuousOn.comp_continuous (by fun_prop) (strip_mem hs)

include hF in
lemma strip_hasDerivAt {s : ℝ} (hs : -γ < s) (E : ℝ) :
    HasDerivAt F (deriv F ((E : ℂ) + (s : ℂ) * Complex.I)) ((E : ℂ) + (s : ℂ) * Complex.I) :=
  (hF.differentiableAt ((isOpen_strip γ).mem_nhds (strip_mem hs E))).hasDerivAt

include hγ hF in
/-- Derivative in `s` of `∫ φ(E) F(E + i s) dE`. -/
lemma strip_deriv {φ : ℝ → ℂ} (hφ : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ) {s : ℝ} (hs : 0 ≤ s) :
    HasDerivAt (fun s : ℝ => ∫ E : ℝ, φ E * F ((E : ℂ) + (s : ℂ) * Complex.I))
      (-Complex.I * ∫ E : ℝ, deriv φ E * F ((E : ℂ) + (s : ℂ) * Complex.I)) s := by
  have hF' : ContinuousOn (deriv F) {z | -γ < z.im} := (hF.deriv (isOpen_strip γ)).continuousOn
  have hφc := hφ.continuous
  have hsγ : -γ < s := by linarith
  -- bound on a compact box
  have hK : IsCompact (Icc (s - γ / 2) (s + γ / 2) ×ˢ tsupport φ) := isCompact_Icc.prod hc
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn
    (f := fun p : ℝ × ℝ => φ p.2 * (deriv F ((p.2 : ℂ) + (p.1 : ℂ) * Complex.I) * Complex.I)) (by
      refine ContinuousOn.mul (by fun_prop) (ContinuousOn.mul ?_ continuousOn_const)
      refine hF'.comp (by fun_prop) fun p hp => strip_mem ?_ _
      have := hp.1.1; linarith)
  have hball : ∀ x ∈ Metric.ball s (γ / 2), -γ < x := fun x hx => by
    have := (abs_lt.mp (by simpa [Real.dist_eq] using hx)).1; linarith
  have h1 := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (F := fun (s : ℝ) (E : ℝ) => φ E * F ((E : ℂ) + (s : ℂ) * Complex.I))
    (F' := fun (s : ℝ) (E : ℝ) => φ E * (deriv F ((E : ℂ) + (s : ℂ) * Complex.I) * Complex.I))
    (bound := (tsupport φ).indicator fun _ => B) (Metric.ball_mem_nhds s (half_pos hγ))
    (by
      filter_upwards [Metric.ball_mem_nhds s (half_pos hγ)] with x hx
      exact (hφc.mul (strip_cont hF (hball x hx))).aestronglyMeasurable)
    ((hφc.mul (strip_cont hF hsγ)).integrable_of_hasCompactSupport hc.mul_right)
    (by
      refine (hφc.mul (Continuous.mul ?_ continuous_const)).aestronglyMeasurable
      exact hF'.comp_continuous (by fun_prop) (strip_mem hsγ))
    (ae_of_all _ fun E x hx => by
      by_cases hE : E ∈ tsupport φ
      · rw [indicator_of_mem hE]
        have h2 := abs_lt.mp (by simpa [Real.dist_eq] using hx)
        exact hB (x, E) ⟨⟨by linarith [h2.1], by linarith [h2.2]⟩, hE⟩
      · rw [indicator_of_notMem hE, image_eq_zero_of_notMem_tsupport hE, zero_mul, norm_zero])
    ((integrable_indicator_iff (isClosed_tsupport φ).measurableSet).mpr
      (integrableOn_const (hc.measure_lt_top.ne)))
    (ae_of_all _ fun E x hx => by
      have h2 := strip_hasDerivAt hF (hball x hx) E
      have h3 : HasDerivAt (fun x : ℝ => (E : ℂ) + (x : ℂ) * Complex.I) Complex.I x := by
        simpa using ((Complex.ofRealCLM.hasDerivAt (x := x)).mul_const Complex.I).const_add (E : ℂ)
      exact (HasDerivAt.comp x h2 h3).const_mul (φ E))).2
  -- integration by parts
  have h4 : ∫ E : ℝ, φ E * deriv F ((E : ℂ) + (s : ℂ) * Complex.I) =
      -∫ E : ℝ, deriv φ E * F ((E : ℂ) + (s : ℂ) * Complex.I) := by
    refine integral_mul_deriv_eq_deriv_mul_of_integrable (u := φ) (u' := deriv φ)
      (v := fun E : ℝ => F ((E : ℂ) + (s : ℂ) * Complex.I)) (v' := fun E : ℝ => deriv F ((E : ℂ) + (s : ℂ) * Complex.I))
      (fun E _ => (hφ.differentiable one_ne_zero E).hasDerivAt) (fun E _ => ?_) ?_ ?_ ?_
    · have h2 := strip_hasDerivAt hF hsγ E
      have h3 : HasDerivAt (fun x : ℝ => (x : ℂ) + (s : ℂ) * Complex.I) 1 E := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := E)).add_const ((s : ℂ) * Complex.I)
      exact (HasDerivAt.comp E h2 h3).congr_deriv (mul_one _)
    · exact (hφc.mul (hF'.comp_continuous (by fun_prop) (strip_mem hsγ))).integrable_of_hasCompactSupport hc.mul_right
    · exact ((hφ.continuous_deriv le_rfl).mul (strip_cont hF hsγ)).integrable_of_hasCompactSupport hc.deriv.mul_right
    · exact (hφc.mul (strip_cont hF hsγ)).integrable_of_hasCompactSupport hc.mul_right
  convert h1 using 1
  simp_rw [← mul_assoc]
  rw [integral_mul_const, h4]; ring

/-- The constant of the smooth test. -/
def cTest (ψ : ℝ → ℂ) : ℝ :=
  (∫ E, ‖ψ E‖) + (∫ E, ‖deriv ψ E‖) + (∫ E, ‖deriv (deriv ψ) E‖) + ∫ E, ‖deriv (deriv (deriv ψ)) E‖

lemma cTest_nonneg (ψ : ℝ → ℂ) : 0 ≤ cTest ψ := by
  unfold cTest
  have h : ∀ f : ℝ → ℂ, 0 ≤ ∫ E, ‖f E‖ := fun f => integral_nonneg fun _ => norm_nonneg _
  linarith [h ψ, h (deriv ψ), h (deriv (deriv ψ)), h (deriv (deriv (deriv ψ)))]

include hF in
lemma strip_bound {φ : ℝ → ℂ} (hφ : Continuous φ) (hc : HasCompactSupport φ) {s M : ℝ} (hs : -γ < s)
    (hM : ∀ E : ℝ, ‖F ((E : ℂ) + (s : ℂ) * Complex.I)‖ ≤ M) :
    ‖∫ E : ℝ, φ E * F ((E : ℂ) + (s : ℂ) * Complex.I)‖ ≤ (∫ E, ‖φ E‖) * M := by
  have h1 := (hφ.mul (strip_cont hF hs)).integrable_of_hasCompactSupport (μ := volume) hc.mul_right
  have h2 := hφ.integrable_of_hasCompactSupport (μ := volume) hc
  refine (norm_integral_le_integral_norm _).trans ?_
  rw [← integral_mul_const]
  refine integral_mono h1.norm (h2.norm.mul_const M) fun E => ?_
  simp only [norm_mul]
  exact mul_le_mul_of_nonneg_left (hM E) (norm_nonneg _)

include hγ hF in
/-- **Smooth test for a function on a strip** with `|F(E + i s)| ≤ δ / s²`. -/
theorem strip_test {ψ : ℝ → ℂ} (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ) {δ : ℝ}
    (hδ : ∀ s : ℝ, 0 < s → ∀ E : ℝ, ‖F ((E : ℂ) + (s : ℂ) * Complex.I)‖ ≤ δ / s ^ 2) :
    ‖∫ E : ℝ, ψ E * F (E : ℂ)‖ ≤ cTest ψ * δ := by
  have d1 : ContDiff ℝ ∞ (deriv ψ) := (contDiff_infty_iff_deriv.mp hψ).2
  have d2 : ContDiff ℝ ∞ (deriv (deriv ψ)) := (contDiff_infty_iff_deriv.mp d1).2
  have d3 : ContDiff ℝ ∞ (deriv (deriv (deriv ψ))) := (contDiff_infty_iff_deriv.mp d2).2
  let h : (ℝ → ℂ) → ℝ → ℂ := fun φ s => ∫ E : ℝ, φ E * F ((E : ℂ) + (s : ℂ) * Complex.I)
  have hder : ∀ φ : ℝ → ℂ, ContDiff ℝ ∞ φ → HasCompactSupport φ → ∀ s : ℝ, 0 ≤ s →
      HasDerivAt (h φ) (-Complex.I * h (deriv φ) s) s := fun φ h1 h2 s hs =>
    strip_deriv hγ hF (h1.of_le (by exact_mod_cast le_top)) h2 hs
  have hbd : ∀ φ : ℝ → ℂ, Continuous φ → HasCompactSupport φ → ∀ s : ℝ, 0 < s →
      ‖h φ s‖ ≤ (∫ E, ‖φ E‖) * (δ / s ^ 2) := fun φ h1 h2 s hs => strip_bound hF h1 h2 (by linarith) (hδ s hs)
  let G : ℝ → ℂ := fun s => h ψ s + Complex.I * (s : ℂ) * h (deriv ψ) s - (s : ℂ) ^ 2 / 2 * h (deriv (deriv ψ)) s
  have hof : ∀ s : ℝ, HasDerivAt (fun s : ℝ => (s : ℂ)) 1 s := fun s =>
    (Complex.ofRealCLM.hasDerivAt (x := s)).congr_deriv (by simp)
  have hG : ∀ s : ℝ, 0 ≤ s → HasDerivAt G (Complex.I * (s : ℂ) ^ 2 / 2 * h (deriv (deriv (deriv ψ))) s) s := by
    intro s hs
    have e0 := hder ψ hψ hc s hs
    have e1 := hder _ d1 hc.deriv s hs
    have e2 := hder _ d2 hc.deriv.deriv s hs
    have e3 := (e0.add (((hof s).const_mul Complex.I).mul e1)).sub ((((hof s).pow 2).div_const 2).mul e2)
    refine e3.congr_deriv ?_
    have hI : Complex.I ^ 2 = -1 := Complex.I_sq
    simp only [Pi.pow_apply]
    push_cast
    linear_combination -(s : ℂ) * h (deriv (deriv ψ)) s * hI
  have hδ0 : 0 ≤ δ := by simpa using (norm_nonneg _).trans (hδ 1 one_pos 0)
  have a : ∀ f : ℝ → ℂ, 0 ≤ ∫ E, ‖f E‖ := fun f => integral_nonneg fun _ => norm_nonneg _
  have hmv := norm_image_sub_le_of_norm_deriv_le_segment' (f := G) (a := 0) (b := 1)
    (C := (∫ E, ‖deriv (deriv (deriv ψ)) E‖) * δ)
    (fun s hs => (hG s hs.1).hasDerivWithinAt) (fun s hs => by
      rcases hs.1.eq_or_lt with h0 | h0
      · subst h0; simpa using mul_nonneg (a _) hδ0
      · have h1 := hbd _ d3.continuous hc.deriv.deriv.deriv s h0
        have h2 : ‖Complex.I * (s : ℂ) ^ 2 / 2‖ = s ^ 2 / 2 := by
          simp [Complex.norm_real, abs_of_pos h0]
        rw [norm_mul, h2]
        calc s ^ 2 / 2 * ‖h (deriv (deriv (deriv ψ))) s‖
            ≤ s ^ 2 / 2 * ((∫ E, ‖deriv (deriv (deriv ψ)) E‖) * (δ / s ^ 2)) :=
              mul_le_mul_of_nonneg_left h1 (by positivity)
          _ = (∫ E, ‖deriv (deriv (deriv ψ)) E‖) * δ / 2 := by field_simp
          _ ≤ _ := half_le_self (mul_nonneg (a _) hδ0)) 1 (right_mem_Icc.mpr zero_le_one)
  have hG0 : G 0 = ∫ E : ℝ, ψ E * F (E : ℂ) := by simp [G, h]
  have hG1 : ‖G 1‖ ≤ ((∫ E, ‖ψ E‖) + (∫ E, ‖deriv ψ E‖) + ∫ E, ‖deriv (deriv ψ) E‖) * δ := by
    have b0 := hbd ψ hψ.continuous hc 1 one_pos
    have b1 := hbd _ d1.continuous hc.deriv 1 one_pos
    have b2 := hbd _ d2.continuous hc.deriv.deriv 1 one_pos
    simp only [one_pow, div_one] at b0 b1 b2
    have e : G 1 = h ψ 1 + Complex.I * h (deriv ψ) 1 - 1 / 2 * h (deriv (deriv ψ)) 1 := by simp [G]
    rw [e]
    have n1 : ‖Complex.I * h (deriv ψ) 1‖ = ‖h (deriv ψ) 1‖ := by simp
    have n2 : ‖(1 / 2 : ℂ) * h (deriv (deriv ψ)) 1‖ = 1 / 2 * ‖h (deriv (deriv ψ)) 1‖ := by simp
    have := norm_sub_le (h ψ 1 + Complex.I * h (deriv ψ) 1) (1 / 2 * h (deriv (deriv ψ)) 1)
    have := norm_add_le (h ψ 1) (Complex.I * h (deriv ψ) 1)
    have := norm_nonneg (h (deriv (deriv ψ)) 1)
    linarith
  rw [← hG0]
  have h5 : ‖G 0‖ ≤ ‖G 1‖ + ‖G 1 - G 0‖ := by
    have := norm_sub_le (G 1) (G 1 - G 0); simpa using this
  simp only [sub_zero, mul_one] at hmv
  unfold cTest
  linarith

end Strip

section Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {H : Matrix ι ι ℂ} (hH : H.IsHermitian)

/-- Resolvent entry at a complex energy. -/
def cres (H : Matrix ι ι ℂ) (d : ι → ℂ) (x y : ι) (z : ℂ) : ℂ := (H - z • 1 - Matrix.diagonal d)⁻¹ x y

lemma cres_eq (H : Matrix ι ι ℂ) (d : ι → ℂ) (x y : ι) (E s : ℝ) :
    cres H d x y ((E : ℂ) + (s : ℂ) * Complex.I) = dres H (fun i => d i + (s : ℂ) * Complex.I) E x y := by
  unfold cres dres
  have e : H - ((E : ℂ) + (s : ℂ) * Complex.I) • 1 - Matrix.diagonal d =
      H - (E : ℂ) • 1 - Matrix.diagonal fun i => d i + (s : ℂ) * Complex.I := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp; ring
    · simp [hij]
  rw [e]

lemma cres_eq0 (H : Matrix ι ι ℂ) (d : ι → ℂ) (x y : ι) (E : ℝ) : cres H d x y (E : ℂ) = dres H d E x y := rfl

include hH in
lemma cres_differentiableOn {d : ι → ℂ} {γ : ℝ} (hd : ∀ i, γ ≤ (d i).im) (x y : ι) :
    DifferentiableOn ℂ (cres H d x y) {z | -γ < z.im} := by
  have hM : ∀ i j, Differentiable ℂ fun z : ℂ => (H - z • 1 - Matrix.diagonal d) i j := fun i j => by
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; fun_prop
  have hdet : Differentiable ℂ fun z : ℂ => (H - z • 1 - Matrix.diagonal d).det := by
    simp only [Matrix.det_apply]
    exact Differentiable.fun_sum fun s _ => (Differentiable.fun_finsetProd fun i _ => hM _ _).const_smul _
  have hadj : Differentiable ℂ fun z : ℂ => (H - z • 1 - Matrix.diagonal d).adjugate x y := by
    simp only [Matrix.adjugate_apply, Matrix.det_apply]
    refine Differentiable.fun_sum fun s _ => (Differentiable.fun_finsetProd fun i _ => ?_).const_smul _
    by_cases h : s i = y
    · simp only [h, Matrix.updateRow_self]; exact differentiable_const _
    · simp only [Matrix.updateRow_ne h]; exact hM _ _
  intro z hz
  have hne : (H - z • 1 - Matrix.diagonal d).det ≠ 0 := by
    have h := dres_inv hH z.re (d := fun i => d i + (z.im : ℂ) * Complex.I) fun i => by
      have h1 := hd i
      have h2 : -γ < z.im := hz
      simp; linarith
    have e : H - ((z.re : ℝ) : ℂ) • 1 - Matrix.diagonal (fun i => d i + (z.im : ℂ) * Complex.I) =
        H - z • 1 - Matrix.diagonal d := by
      ext i j
      by_cases hij : i = j
      · subst hij
        simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq, Matrix.diagonal_apply_eq, smul_eq_mul,
          mul_one]
        linear_combination -(Complex.re_add_im z)
      · simp [hij]
    rw [e] at h
    exact (Matrix.isUnit_iff_isUnit_det _).mp (IsUnit.of_mul_eq_one _ h.1) |>.ne_zero
  have e : cres H d x y = fun z => ((H - z • 1 - Matrix.diagonal d).det)⁻¹ * (H - z • 1 - Matrix.diagonal d).adjugate x y := by
    funext w
    unfold cres
    rw [Matrix.inv_def, Matrix.smul_apply, Ring.inverse_eq_inv', smul_eq_mul]
  rw [e]
  exact ((hdet z).inv hne).mul (hadj z) |>.differentiableWithinAt

include hH in
lemma dres_diff_le {d₁ d₂ : ι → ℂ} {δ s E : ℝ} (hs : 0 < s) (h1 : ∀ i, s ≤ (d₁ i).im) (h2 : ∀ i, s ≤ (d₂ i).im)
    (hδ : ∀ i, ‖d₁ i - d₂ i‖ ≤ δ) (x y : ι) : ‖dres H d₁ E x y - dres H d₂ E x y‖ ≤ δ / s ^ 2 := by
  obtain ⟨a1, a2⟩ := dres_inv hH E fun i => hs.trans_le (h1 i)
  obtain ⟨b1, b2⟩ := dres_inv hH E fun i => hs.trans_le (h2 i)
  have col : ∀ {d : ι → ℂ}, (∀ i, s ≤ (d i).im) → ∀ {U : Matrix ι ι ℂ},
      (H - (E : ℂ) • 1 - Matrix.diagonal d) * U = 1 → U * (H - (E : ℂ) • 1 - Matrix.diagonal d) = 1 → ∀ j,
      ∑ i, ‖U i j‖ ^ 2 ≤ s⁻¹ ^ 2 ∧ ∑ i, ‖U j i‖ ^ 2 ≤ s⁻¹ ^ 2 := by
    intro d hd U e1 e2 j
    have h := im_diag_eq_sum_dissipative hH E e1 e2 j
    have key : ∀ S : ℝ, (U j j).im = S → ∀ T : ℝ, s * T ≤ S → ‖U j j‖ ^ 2 ≤ T → 0 ≤ T → T ≤ s⁻¹ ^ 2 := by
      intro S hS T hT hU hT0
      have h3 : s * T ≤ ‖U j j‖ := hT.trans (hS ▸ Complex.im_le_norm _)
      have h4 : (s * T) ^ 2 ≤ T := (pow_le_pow_left₀ (by positivity) h3 2).trans hU
      rcases hT0.eq_or_lt with h0 | h0
      · rw [← h0]; positivity
      · rw [inv_pow, ← one_div, le_div_iff₀ (by positivity)]
        have h5 : T * (T * s ^ 2) ≤ T * 1 := by nlinarith
        exact le_of_mul_le_mul_left h5 h0
    constructor
    · refine key _ h.1 _ ?_ (Finset.single_le_sum (f := fun i => ‖U i j‖ ^ 2) (fun _ _ => sq_nonneg _)
        (Finset.mem_univ j)) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      rw [Finset.mul_sum]; exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hd i) (sq_nonneg _)
    · refine key _ h.2 _ ?_ (Finset.single_le_sum (f := fun i => ‖U j i‖ ^ 2) (fun _ _ => sq_nonneg _)
        (Finset.mem_univ j)) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      rw [Finset.mul_sum]; exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hd i) (sq_nonneg _)
  have hδ0 : 0 ≤ δ := (norm_nonneg _).trans (hδ x)
  rw [← Matrix.sub_apply, inv_sub a2 b1]
  calc ‖∑ i, dres H d₁ E x i * (d₁ i - d₂ i) * dres H d₂ E i y‖
      ≤ ∑ i, δ * (‖dres H d₁ E x i‖ * ‖dres H d₂ E i y‖) := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
        rw [norm_mul, norm_mul, mul_right_comm, mul_comm]
        exact mul_le_mul_of_nonneg_right (hδ i) (by positivity)
    _ = δ * ∑ i, ‖dres H d₁ E x i‖ * ‖dres H d₂ E i y‖ := (Finset.mul_sum _ _ _).symm
    _ ≤ δ * (s⁻¹ * s⁻¹) := mul_le_mul_of_nonneg_left
        (sum_mul_sqrt_le _ _ _ (inv_pos.mpr hs).le (inv_pos.mpr hs).le (col h1 a1 a2 x).2 (col h2 b1 b2 y).1) hδ0
    _ = δ / s ^ 2 := by field_simp

include hH in
/-- **Smooth test for resolvents** with constant dampings. -/
theorem smooth_test {d₁ d₂ : ι → ℂ} (h1 : ∀ i, 0 < (d₁ i).im) (h2 : ∀ i, 0 < (d₂ i).im) {δ : ℝ}
    (hδ : ∀ i, ‖d₁ i - d₂ i‖ ≤ δ) {ψ : ℝ → ℂ} (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ) (x y : ι) :
    ‖∫ E : ℝ, ψ E * (dres H d₁ E x y - dres H d₂ E x y)‖ ≤ cTest ψ * δ := by
  obtain ⟨γ, hγ, hγ1, hγ2⟩ : ∃ γ : ℝ, 0 < γ ∧ (∀ i, γ ≤ (d₁ i).im) ∧ ∀ i, γ ≤ (d₂ i).im := by
    have : Nonempty ι := ⟨x⟩
    obtain ⟨i, hi⟩ := Finite.exists_min fun i => min (d₁ i).im (d₂ i).im
    exact ⟨_, lt_min (h1 i) (h2 i), fun j => (hi j).trans (min_le_left _ _), fun j => (hi j).trans (min_le_right _ _)⟩
  refine strip_test (F := fun z => cres H d₁ x y z - cres H d₂ x y z) hγ
    ((cres_differentiableOn hH hγ1 x y).sub (cres_differentiableOn hH hγ2 x y)) hψ hc fun s hs E => ?_
  simp only [cres_eq]
  refine dres_diff_le hH hs (fun i => ?_) (fun i => ?_) (fun i => ?_) x y
  · have := h1 i; simp; linarith
  · have := h2 i; simp; linarith
  · simpa using hδ i

end Matrix

end

end Anderson3D.Dens
