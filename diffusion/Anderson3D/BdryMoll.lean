import Mathlib

/-!
# Boundary values of holomorphic functions, part 1: smoothing

General functions on the upper half plane; nothing here refers to an operator or a run.

* `HalfPlane F C` : `F` is holomorphic on `0 < Im z` with `‖F z‖ ≤ C (1 + 1 / Im z)`. Cauchy transforms of finite measures and bounded holomorphic functions are examples.
* `WeakBdry F f u v` : `F(E + iη)` tends to `f` on `(u, v)`, tested against smooth functions with compact support.
* `moll φ F` : smoothing in the real direction by a test function.
* **`moll_bdry`** : the smoothed function converges to its boundary value at the rate `√η`, uniformly in `E`.
* `moll_near_bdry` : if `f` is within `ε` of a constant on an interval, so is the smoothed function near the boundary.
-/

namespace Anderson3D.Bdry

open Set Filter Topology MeasureTheory

noncomputable section

/-- Smooth real functions with compact support. -/
structure IsTest (φ : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ (↑(⊤ : ℕ∞)) φ
  supp : HasCompactSupport φ

/-- Holomorphic on the upper half plane, with the growth of a Cauchy transform. -/
structure HalfPlane (F : ℂ → ℂ) (C : ℝ) : Prop where
  diff : DifferentiableOn ℂ F {z : ℂ | 0 < z.im}
  growth : ∀ z : ℂ, 0 < z.im → ‖F z‖ ≤ C * (1 + 1 / z.im)

/-- Weak boundary value `f` on `(u, v)`. -/
def WeakBdry (F : ℂ → ℂ) (f : ℝ → ℂ) (u v : ℝ) : Prop :=
  ∀ φ : ℝ → ℝ, IsTest φ → tsupport φ ⊆ Ioo u v →
    Tendsto (fun η : ℝ => ∫ E : ℝ, (φ E : ℂ) * F (E + η * Complex.I)) (𝓝[>] 0) (𝓝 (∫ E : ℝ, (φ E : ℂ) * f E))

/-- Smoothing in the real direction. -/
def moll (φ : ℝ → ℝ) (F : ℂ → ℂ) (z : ℂ) : ℂ := ∫ s : ℝ, (φ s : ℂ) * F (z - s)

lemma isOpen_uhp : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const Complex.continuous_im

variable {φ : ℝ → ℝ} {F : ℂ → ℂ} {C : ℝ}

/-! ## Test functions -/

namespace IsTest

lemma cont (h : IsTest φ) : Continuous φ := h.smooth.continuous

lemma differentiable (h : IsTest φ) : Differentiable ℝ φ := (contDiff_infty_iff_deriv.1 h.smooth).1

lemma deriv (h : IsTest φ) : IsTest (deriv φ) := ⟨(contDiff_infty_iff_deriv.1 h.smooth).2, h.supp.deriv⟩

lemma suppC (h : IsTest φ) : HasCompactSupport fun s => (φ s : ℂ) :=
  h.supp.comp_left (g := fun x : ℝ => (x : ℂ)) Complex.ofReal_zero

lemma integrable_mul (h : IsTest φ) {G : ℝ → ℂ} (hG : Continuous G) : Integrable fun s => (φ s : ℂ) * G s :=
  ((Complex.continuous_ofReal.comp h.cont).mul hG).integrable_of_hasCompactSupport h.suppC.mul_right

lemma integrable_abs (h : IsTest φ) : Integrable fun s => |φ s| :=
  (h.cont.integrable_of_hasCompactSupport h.supp).abs

/-- Reflection and translation. -/
lemma reflect (h : IsTest φ) (x : ℝ) : IsTest fun E => φ (x - E) :=
  ⟨h.smooth.comp (contDiff_const.sub contDiff_id), h.supp.comp_homeomorph (Homeomorph.subLeft x)⟩

lemma tsupport_reflect (x : ℝ) {δ : ℝ} (hs : tsupport φ ⊆ Icc (-δ) δ) :
    tsupport (fun E => φ (x - E)) ⊆ Icc (x - δ) (x + δ) := by
  refine closure_minimal (fun E hE => ?_) isClosed_Icc
  have h1 := hs (subset_tsupport _ (show x - E ∈ Function.support φ from hE))
  exact ⟨by linarith [h1.2], by linarith [h1.1]⟩

/-- A locally integrable function times a test function. -/
lemma integrable_loc (h : IsTest φ) {f : ℝ → ℂ} {u v : ℝ} (hf : LocallyIntegrableOn f (Ioo u v))
    (hs : tsupport φ ⊆ Ioo u v) : Integrable fun E => (φ E : ℂ) * f E := by
  have h1 : IntegrableOn (fun E => (φ E : ℂ) * f E) (tsupport φ) :=
    IntegrableOn.continuousOn_mul (Complex.continuous_ofReal.comp h.cont).continuousOn
      (hf.integrableOn_compact_subset hs h.supp) h.supp
  refine (integrableOn_iff_integrable_of_support_subset fun E hE => subset_tsupport φ fun h0 => hE ?_).1 h1
  simp only [h0, Complex.ofReal_zero, zero_mul]

end IsTest

/-- Mollifiers. -/
structure IsMoll (φ : ℝ → ℝ) (δ : ℝ) : Prop where
  test : IsTest φ
  nonneg : ∀ s, 0 ≤ φ s
  mass : ∫ s, φ s = 1
  supp : tsupport φ ⊆ Icc (-δ) δ

lemma exists_moll {δ : ℝ} (hδ : 0 < δ) : ∃ φ, IsMoll φ δ := by
  let b : ContDiffBump (0 : ℝ) := ⟨δ / 2, δ, by linarith, by linarith⟩
  refine ⟨b.normed volume, ⟨b.contDiff_normed, b.hasCompactSupport_normed⟩, b.nonneg_normed, b.integral_normed, ?_⟩
  rw [b.tsupport_normed_eq, Real.closedBall_eq_Icc, zero_sub, zero_add]

/-- A weighted mean of values near `c` is near `c`. -/
lemma mean_near {ψ : ℝ → ℝ} (h0 : ∀ s, 0 ≤ ψ s) (h1 : ∫ s, ψ s = 1) {g : ℝ → ℂ}
    (hg : Integrable fun s => (ψ s : ℂ) * g s) {c : ℂ} {ε : ℝ} (h : ∀ᵐ s : ℝ, ψ s ≠ 0 → ‖g s - c‖ ≤ ε) :
    ‖(∫ s, (ψ s : ℂ) * g s) - c‖ ≤ ε := by
  have hi : Integrable ψ := by
    by_contra hn
    rw [integral_undef hn] at h1
    exact zero_ne_one h1
  have e : (∫ s, (ψ s : ℂ) * g s) - c = ∫ s, (ψ s : ℂ) * (g s - c) := by
    have hi' : Integrable fun s => (ψ s : ℂ) := hi.ofReal
    have e1 := integral_sub hg (hi'.mul_const c)
    have e2 : ∫ s, (ψ s : ℂ) = 1 := by
      have e3 := integral_ofReal (𝕜 := ℂ) (μ := volume) (f := ψ)
      rw [h1] at e3
      exact e3.trans (by simp)
    rw [integral_mul_const, e2, one_mul] at e1
    rw [← e1]
    exact integral_congr_ae (Eventually.of_forall fun s => (mul_sub _ _ _).symm)
  rw [e]
  have h2 := norm_integral_le_of_norm_le (hi.mul_const ε) (f := fun s => (ψ s : ℂ) * (g s - c)) (by
    filter_upwards [h] with s hs
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (h0 s)]
    by_cases hz : ψ s = 0
    · simp [hz]
    · exact mul_le_mul_of_nonneg_left (hs hz) (h0 s))
  rwa [integral_mul_const, h1, one_mul] at h2

/-! ## Smoothing -/

namespace HalfPlane

lemma nonneg (h : HalfPlane F C) : 0 ≤ C := by
  have h1 := (norm_nonneg _).trans (h.growth Complex.I (by simp))
  norm_num at h1
  linarith

lemma sub_const (h : HalfPlane F C) (c : ℂ) : HalfPlane (fun z => F z - c) (C + ‖c‖) := by
  refine ⟨h.diff.sub_const c, fun z hz => (norm_sub_le _ _).trans ?_⟩
  have h1 := h.growth z hz
  have h2 : 0 ≤ ‖c‖ * (1 / z.im) := by positivity
  nlinarith

lemma line (h : HalfPlane F C) {z : ℂ} (hz : 0 < z.im) : Continuous fun s : ℝ => F (z - s) :=
  h.diff.continuousOn.comp_continuous (by fun_prop) fun s => by simpa using hz

lemma hasDerivAt (h : HalfPlane F C) {z : ℂ} (hz : 0 < z.im) : HasDerivAt F (deriv F z) z :=
  (h.diff.differentiableAt (isOpen_uhp.mem_nhds hz)).hasDerivAt

lemma deriv_line (h : HalfPlane F C) {z : ℂ} (hz : 0 < z.im) : Continuous fun s : ℝ => deriv F (z - s) :=
  (h.diff.deriv isOpen_uhp).continuousOn.comp_continuous (by fun_prop) fun s => by simpa using hz

/-- Cauchy estimate. -/
lemma deriv_le (h : HalfPlane F C) {z : ℂ} {y : ℝ} (hy : 0 < y) (hz : 2 * y ≤ z.im) :
    ‖deriv F z‖ ≤ C * (1 + 1 / y) / y := by
  have hb : ∀ w ∈ Metric.closedBall z y, y ≤ w.im := fun w hw => by
    have h1 := (abs_le.1 ((Complex.abs_im_le_norm (w - z)).trans (by simpa [dist_eq_norm] using hw))).1
    rw [Complex.sub_im] at h1
    linarith
  refine Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hy ?_ fun w hw => ?_
  · refine DifferentiableOn.diffContOnCl (h.diff.mono fun w hw => ?_)
    rw [closure_ball z hy.ne'] at hw
    exact hy.trans_le (hb w hw)
  · have h1 := hb w (Metric.sphere_subset_closedBall hw)
    exact (h.growth w (hy.trans_le h1)).trans
      (mul_le_mul_of_nonneg_left (by gcongr) h.nonneg)

end HalfPlane

lemma moll_norm (h : HalfPlane F C) (hφ : IsTest φ) {z : ℂ} (hz : 0 < z.im) :
    ‖moll φ F z‖ ≤ (∫ s, |φ s|) * C * (1 + 1 / z.im) := by
  have h1 := norm_integral_le_of_norm_le (hφ.integrable_abs.mul_const (C * (1 + 1 / z.im)))
    (f := fun s : ℝ => (φ s : ℂ) * F (z - s)) (Eventually.of_forall fun s => by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have := h.growth (z - s) (by simpa using hz)
      simp only [Complex.sub_im, Complex.ofReal_im, sub_zero] at this
      exact mul_le_mul_of_nonneg_left this (abs_nonneg _))
  rw [integral_mul_const, ← mul_assoc] at h1
  exact h1

/-- **The derivative of the smoothed function falls on the test function.** -/
lemma moll_hasDerivAt (h : HalfPlane F C) (hφ : IsTest φ) {z : ℂ} (hz : 0 < z.im) :
    HasDerivAt (moll φ F) (moll (deriv φ) F z) z := by
  set y := z.im / 4 with hy
  have hy0 : 0 < y := by positivity
  have hball : ∀ w ∈ Metric.ball z (z.im / 2), 2 * y ≤ w.im := fun w hw => by
    have h1 := (abs_le.1 ((Complex.abs_im_le_norm (w - z)).trans (by simpa [dist_eq_norm] using (Metric.mem_ball.1 hw).le))).1
    rw [Complex.sub_im] at h1
    linarith
  have key := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (F := fun (w : ℂ) (s : ℝ) => (φ s : ℂ) * F (w - s)) (F' := fun (w : ℂ) (s : ℝ) => (φ s : ℂ) * deriv F (w - s))
    (x₀ := z) (s := Metric.ball z (z.im / 2)) (bound := fun s => |φ s| * (C * (1 + 1 / y) / y))
    (Metric.ball_mem_nhds z (by positivity))
    (by
      filter_upwards [isOpen_uhp.mem_nhds hz] with w hw
      exact (hφ.integrable_mul (h.line hw)).aestronglyMeasurable)
    (hφ.integrable_mul (h.line hz)) (hφ.integrable_mul (h.deriv_line hz)).aestronglyMeasurable
    (Eventually.of_forall fun s w hw => by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (h.deriv_le hy0 (by simpa using hball w hw)) (abs_nonneg _))
    (hφ.integrable_abs.mul_const _)
    (Eventually.of_forall fun s w hw => by
      have h1 : 0 < (w - (s : ℂ)).im := by
        have := hball w hw
        simp only [Complex.sub_im, Complex.ofReal_im, sub_zero]; linarith
      have h2 := (h.hasDerivAt h1).comp w ((hasDerivAt_id w).sub_const (s : ℂ))
      rw [mul_one] at h2
      exact h2.const_mul _)).2
  have e : ∫ s : ℝ, (φ s : ℂ) * deriv F (z - s) = moll (deriv φ) F z := by
    have h1 := integral_mul_deriv_eq_deriv_mul_of_integrable (u := fun s : ℝ => (φ s : ℂ))
      (v := fun s : ℝ => -F (z - s)) (u' := fun s => ((deriv φ s : ℝ) : ℂ)) (v' := fun s : ℝ => deriv F (z - s))
      (fun s _ => (hφ.differentiable s).hasDerivAt.ofReal_comp)
      (fun s _ => by
        have h3 : HasDerivAt (fun s : ℝ => z - (s : ℂ)) (-1) s := by
          simpa using ((hasDerivAt_id s).ofReal_comp).const_sub z
        have h2 := (h.hasDerivAt (z := z - s) (by simpa using hz)).comp s h3
        have h4 : HasDerivAt (fun s : ℝ => -F (z - s)) (-(deriv F (z - s) * -1)) s := h2.neg
        rwa [mul_neg, mul_one, neg_neg] at h4)
      (hφ.integrable_mul (h.deriv_line hz)) (hφ.deriv.integrable_mul (h.line hz).neg)
      (hφ.integrable_mul (h.line hz).neg)
    rw [h1, moll, ← integral_neg]
    refine integral_congr_ae (Eventually.of_forall fun s => ?_)
    ring
  rw [e] at key
  exact key

lemma im_line (x y : ℝ) : ((x : ℂ) + y * Complex.I).im = y := by simp

/-- **Uniform Cauchy property at the boundary**, with the constant. -/
lemma moll_cauchy_const (h : HalfPlane F C) (hφ : IsTest φ) {x y y' : ℝ} (hy : 0 < y) (hyy : y ≤ y') (hy1 : y' ≤ 1) :
    ‖moll φ F (x + y' * Complex.I) - moll φ F (x + y * Complex.I)‖ ≤
      8 * ((∫ s, |φ s|) * C + (∫ s, |deriv φ s|) * C + (∫ s, |deriv (deriv φ) s|) * C) * Real.sqrt y' := by
  have hC := h.nonneg
  set A : ℝ := (∫ s, |φ s|) * C + (∫ s, |deriv φ s|) * C + (∫ s, |deriv (deriv φ) s|) * C with hA
  have p0 : 0 ≤ (∫ s, |φ s|) * C := mul_nonneg (integral_nonneg fun _ => abs_nonneg _) hC
  have p1 : 0 ≤ (∫ s, |deriv φ s|) * C := mul_nonneg (integral_nonneg fun _ => abs_nonneg _) hC
  have p2 : 0 ≤ (∫ s, |deriv (deriv φ) s|) * C := mul_nonneg (integral_nonneg fun _ => abs_nonneg _) hC
  have hA0 : 0 ≤ A := by positivity
  have dl : ∀ {ψ : ℝ → ℝ}, IsTest ψ → ∀ x y : ℝ, 0 < y →
      HasDerivAt (fun y : ℝ => moll ψ F (x + y * Complex.I)) (moll (deriv ψ) F (x + y * Complex.I) * Complex.I) y :=
    fun {ψ} hψ x y hy => by
      have h3 : HasDerivAt (fun y : ℝ => (x : ℂ) + y * Complex.I) Complex.I y := by
        simpa using (((hasDerivAt_id y).ofReal_comp).mul_const Complex.I).const_add (x : ℂ)
      exact (moll_hasDerivAt h hψ (z := x + y * Complex.I) (by rwa [im_line])).comp y h3
  have b2 : ∀ x y : ℝ, 0 < y → y ≤ 1 → ‖moll (deriv (deriv φ)) F (x + y * Complex.I)‖ ≤ 2 * A / y := fun x y hy hy1 => by
    have h1 := moll_norm h hφ.deriv.deriv (z := x + y * Complex.I) (by rwa [im_line])
    rw [im_line] at h1
    have h2 : 1 ≤ 1 / y := by rw [le_div_iff₀ hy]; linarith
    calc _ ≤ _ := h1
      _ ≤ A * (1 / y + 1 / y) := mul_le_mul (by linarith) (by linarith) (by positivity) hA0
      _ = _ := by ring
  have b1 : ∀ x y : ℝ, 0 < y → y ≤ 1 → ‖moll (deriv φ) F (x + y * Complex.I)‖ ≤ 4 * A / Real.sqrt y := fun x y hy hy1 => by
    have hs := Real.sqrt_pos.2 hy
    have h1 := image_norm_le_of_norm_deriv_right_le_deriv_boundary' (a := y) (b := 1)
      (f := fun s : ℝ => moll (deriv φ) F (x + s * Complex.I) - moll (deriv φ) F (x + y * Complex.I))
      (f' := fun s : ℝ => moll (deriv (deriv φ)) F (x + s * Complex.I) * Complex.I)
      (B := fun s => 4 * A / Real.sqrt y - 4 * A * (Real.sqrt s)⁻¹) (B' := fun s => 2 * A / s / Real.sqrt s)
      (fun s hs => ((dl hφ.deriv x s (hy.trans_le hs.1)).sub_const _).continuousAt.continuousWithinAt)
      (fun s hs => ((dl hφ.deriv x s (hy.trans_le hs.1)).sub_const _).hasDerivWithinAt)
      (by simp [div_eq_mul_inv])
      (ContinuousOn.sub continuousOn_const (ContinuousOn.mul continuousOn_const
        (Real.continuous_sqrt.continuousOn.inv₀ fun s hs => (Real.sqrt_pos.2 (hy.trans_le hs.1)).ne')))
      (fun s hs => by
        have hs0 := hy.trans_le hs.1
        have hr := Real.sqrt_pos.2 hs0
        have h2 := (((Real.hasDerivAt_sqrt hs0.ne').inv hr.ne').const_mul (4 * A)).const_sub (4 * A / Real.sqrt y)
        have h3 : -(4 * A * (-(1 / (2 * Real.sqrt s)) / Real.sqrt s ^ 2)) = 2 * A / s / Real.sqrt s := by
          rw [Real.sq_sqrt hs0.le]; field_simp; ring
        rw [h3] at h2
        exact h2.hasDerivWithinAt)
      (fun s hs => by
        have hs0 := hy.trans_le hs.1
        rw [norm_mul, Complex.norm_I, mul_one]
        refine (b2 x s hs0 hs.2.le).trans ?_
        rw [le_div_iff₀ (Real.sqrt_pos.2 hs0)]
        exact mul_le_of_le_one_right (by positivity) (Real.sqrt_le_one.2 hs.2.le))
      (right_mem_Icc.2 hy1)
    have h4 := moll_norm h hφ.deriv (z := x + (1 : ℝ) * Complex.I) (by rw [im_line]; exact one_pos)
    rw [im_line] at h4
    simp only [Real.sqrt_one, inv_one, mul_one] at h1
    have h5 := norm_sub_norm_le (moll (deriv φ) F (x + y * Complex.I)) (moll (deriv φ) F (x + (1 : ℝ) * Complex.I))
    rw [norm_sub_rev] at h5
    have h6 : ‖moll (deriv φ) F (x + (1 : ℝ) * Complex.I)‖ ≤ 2 * A := by
      refine h4.trans ?_
      norm_num
      linarith
    linarith
  have h1 := image_norm_le_of_norm_deriv_right_le_deriv_boundary' (a := y) (b := y')
    (f := fun s : ℝ => moll φ F (x + s * Complex.I) - moll φ F (x + y * Complex.I))
    (f' := fun s : ℝ => moll (deriv φ) F (x + s * Complex.I) * Complex.I)
    (B := fun s => 8 * A * Real.sqrt s) (B' := fun s => 4 * A / Real.sqrt s)
    (fun s hs => ((dl hφ x s (hy.trans_le hs.1)).sub_const _).continuousAt.continuousWithinAt)
    (fun s hs => ((dl hφ x s (hy.trans_le hs.1)).sub_const _).hasDerivWithinAt)
    (by simp only [sub_self, norm_zero]; positivity)
    (continuousOn_const.mul Real.continuous_sqrt.continuousOn)
    (fun s hs => by
      have hs0 := hy.trans_le hs.1
      have hr := Real.sqrt_pos.2 hs0
      have h2 := (Real.hasDerivAt_sqrt hs0.ne').const_mul (8 * A)
      have h3 : 8 * A * (1 / (2 * Real.sqrt s)) = 4 * A / Real.sqrt s := by field_simp; ring
      rw [h3] at h2
      exact h2.hasDerivWithinAt)
    (fun s hs => by
      rw [norm_mul, Complex.norm_I, mul_one]
      exact b1 x s (hy.trans_le hs.1) (hs.2.le.trans hy1))
    (right_mem_Icc.2 hyy)
  exact h1

/-- **Uniform Cauchy property at the boundary.** -/
lemma moll_cauchy (h : HalfPlane F C) (hφ : IsTest φ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x y y' : ℝ, 0 < y → y ≤ y' → y' ≤ 1 →
      ‖moll φ F (x + y' * Complex.I) - moll φ F (x + y * Complex.I)‖ ≤ K * Real.sqrt y' := by
  have hC := h.nonneg
  have p0 : 0 ≤ (∫ s, |φ s|) * C := mul_nonneg (integral_nonneg fun _ => abs_nonneg _) hC
  have p1 : 0 ≤ (∫ s, |deriv φ s|) * C := mul_nonneg (integral_nonneg fun _ => abs_nonneg _) hC
  have p2 : 0 ≤ (∫ s, |deriv (deriv φ) s|) * C := mul_nonneg (integral_nonneg fun _ => abs_nonneg _) hC
  exact ⟨_, by positivity, fun x y y' => moll_cauchy_const h hφ⟩

/-! ## Boundary values -/

lemma moll_eq (φ : ℝ → ℝ) (F : ℂ → ℂ) (x y : ℝ) :
    moll φ F (x + y * Complex.I) = ∫ E : ℝ, (φ (x - E) : ℂ) * F (E + y * Complex.I) := by
  unfold moll
  rw [← integral_sub_left_eq_self (fun s : ℝ => (φ s : ℂ) * F (x + y * Complex.I - s)) volume x]
  refine integral_congr_ae (Eventually.of_forall fun E => ?_)
  dsimp only
  congr 2
  push_cast
  ring

/-- **The smoothed function reaches its boundary value at the rate `√η`, uniformly in the energy.** -/
theorem moll_bdry (h : HalfPlane F C) {f : ℝ → ℂ} {u v : ℝ} (hw : WeakBdry F f u v) (hφ : IsTest φ) {δ : ℝ}
    (hs : tsupport φ ⊆ Icc (-δ) δ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x : ℝ, u + δ < x → x < v - δ → ∀ y : ℝ, 0 < y → y ≤ 1 →
      ‖moll φ F (x + y * Complex.I) - ∫ E : ℝ, (φ (x - E) : ℂ) * f E‖ ≤ K * Real.sqrt y := by
  obtain ⟨K, hK, h1⟩ := moll_cauchy h hφ
  refine ⟨K, hK, fun x hx hx' y hy hy1 => ?_⟩
  have h2 := hw _ (hφ.reflect x) ((IsTest.tsupport_reflect x hs).trans (Icc_subset_Ioo (by linarith) (by linarith)))
  simp_rw [← moll_eq] at h2
  refine le_of_tendsto (h2.const_sub (moll φ F (x + y * Complex.I))).norm ?_
  filter_upwards [Ioc_mem_nhdsGT hy] with y0 hy0
  exact h1 x y0 y hy0.1 hy0.2 hy1

/-- If the boundary value is within `ε` of `c` on `(p, q)`, the smoothed function is so near the boundary. -/
theorem moll_near_bdry (h : HalfPlane F C) {f : ℝ → ℂ} {u v : ℝ} (hw : WeakBdry F f u v)
    (hf : LocallyIntegrableOn f (Ioo u v)) {δ : ℝ} (hφ : IsMoll φ δ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (p q ε : ℝ) (c : ℂ), u ≤ p → q ≤ v → (∀ᵐ E : ℝ, E ∈ Ioo p q → ‖f E - c‖ ≤ ε) →
      ∀ x : ℝ, p + δ < x → x < q - δ → ∀ y : ℝ, 0 < y → y ≤ 1 →
        ‖moll φ F (x + y * Complex.I) - c‖ ≤ ε + K * Real.sqrt y := by
  obtain ⟨K, hK, h1⟩ := moll_bdry h hw hφ.test hφ.supp
  refine ⟨K, hK, fun p q ε c hp hq hc x hx hx' y hy hy1 => ?_⟩
  have h2 := h1 x (by linarith) (by linarith) y hy hy1
  have hsup := IsTest.tsupport_reflect x hφ.supp
  have h3 : ‖(∫ E : ℝ, (φ (x - E) : ℂ) * f E) - c‖ ≤ ε := by
    refine mean_near (ψ := fun E => φ (x - E)) (fun E => hφ.nonneg _)
      ((integral_sub_left_eq_self φ volume x).trans hφ.mass)
      ((hφ.test.reflect x).integrable_loc hf (hsup.trans (Icc_subset_Ioo (by linarith) (by linarith)))) ?_
    filter_upwards [hc] with E hE h0
    have h4 := hsup (subset_tsupport _ (show E ∈ Function.support fun E => φ (x - E) from h0))
    exact hE ⟨by linarith [h4.1], by linarith [h4.2]⟩
  have h5 := norm_sub_le_norm_sub_add_norm_sub (moll φ F (x + y * Complex.I)) (∫ E : ℝ, (φ (x - E) : ℂ) * f E) c
  linarith

/-- The smoothed function is near the function itself. -/
lemma moll_near (h : HalfPlane F C) {δ : ℝ} (hφ : IsMoll φ δ) {z : ℂ} (hz : 0 < z.im) {c : ℂ} {τ : ℝ}
    (hc : ∀ s ∈ Icc (-δ) δ, ‖F (z - (s : ℝ)) - c‖ ≤ τ) : ‖moll φ F z - c‖ ≤ τ :=
  mean_near hφ.nonneg hφ.mass (hφ.test.integrable_mul (h.line hz))
    (Eventually.of_forall fun s hs => hc s (hφ.supp (subset_tsupport _ hs)))

/-- A locally bounded holomorphic function with boundary values almost everywhere has them weakly. -/
lemma weakBdry_of_ae {f : ℝ → ℂ} {u v M : ℝ} (hd : DifferentiableOn ℂ F {z : ℂ | 0 < z.im})
    (hb : ∀ E ∈ Ioo u v, ∀ η : ℝ, 0 < η → η ≤ 1 → ‖F (E + η * Complex.I)‖ ≤ M)
    (hl : ∀ᵐ E : ℝ, E ∈ Ioo u v → Tendsto (fun η : ℝ => F (E + η * Complex.I)) (𝓝[>] 0) (𝓝 (f E))) :
    WeakBdry F f u v := by
  intro φ hφ hs
  have h0 : ∀ E, φ E ≠ 0 → E ∈ Ioo u v := fun E hE => hs (subset_tsupport φ hE)
  refine tendsto_integral_filter_of_dominated_convergence (fun E => |φ E| * M) ?_ ?_
    (hφ.integrable_abs.mul_const M) ?_
  · filter_upwards [self_mem_nhdsWithin] with η hη
    refine (hφ.integrable_mul (G := fun E : ℝ => F (E + η * Complex.I)) ?_).aestronglyMeasurable
    exact hd.continuousOn.comp_continuous (by fun_prop) fun s => by simpa using hη
  · filter_upwards [Ioc_mem_nhdsGT one_pos] with η hη
    refine Eventually.of_forall fun E => ?_
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    by_cases hE : φ E = 0
    · simp [hE]
    · exact mul_le_mul_of_nonneg_left (hb E (h0 E hE) η hη.1 hη.2) (abs_nonneg _)
  · filter_upwards [hl] with E hE
    by_cases h1 : φ E = 0
    · simp [h1]
    · exact (hE (h0 E h1)).const_mul _

end

end Anderson3D.Bdry
