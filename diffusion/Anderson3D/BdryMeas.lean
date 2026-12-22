import Anderson3D.BdryCont
import Anderson3D.BdryCells

/-!
# Boundary values of holomorphic functions, part 3: Cauchy transforms and the rate in time

`cauchyT μ z = ∫ (λ - z)⁻¹ dμ(λ)` for a finite measure `μ` on the line. A matrix element of a resolvent is a difference of two such functions.

* `cauchyT_halfPlane` : the growth condition of part 1.
* `poisson_test` : `∫ φ(E) Im cauchyT μ (E + iη) dE → π ∫ φ dμ`.
* `density_test` : if `cauchyT μ - cauchyT ν` has the weak boundary value `f` on `(u, v)`, then `μ - ν` has there the density `Im f / π`, tested against smooth functions.
* `CellApprox.regulated` : functions with the cell approximation of part 2 are regulated.
* **`cells_boundary`** : if in addition `f` is bounded and has the cell approximation, `cauchyT μ - cauchyT ν` extends continuously to `(u, v)`, with the same bound, and the integral of `exp (-i s λ)` over any interval `(a, b) ⊆ (u, v)` against `μ - ν` is at most `C exp (-c (log (2 + |s|))^(1/3))`. The rate `c` comes from the cell count alone.
-/

namespace Anderson3D.Bdry

open Set Filter Topology MeasureTheory

noncomputable section

/-- Cauchy transform of a measure. -/
def cauchyT (μ : Measure ℝ) (z : ℂ) : ℂ := ∫ l : ℝ, ((l : ℂ) - z)⁻¹ ∂μ

variable {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]

lemma sub_im_ne {z : ℂ} (hz : 0 < z.im) (l : ℝ) : (l : ℂ) - z ≠ 0 := fun h => by
  have h1 := congrArg Complex.im h
  simp only [Complex.sub_im, Complex.ofReal_im, zero_sub, Complex.zero_im] at h1
  linarith

lemma norm_inv_le {z : ℂ} {y : ℝ} (hy : 0 < y) (hz : y ≤ z.im) (l : ℝ) : ‖((l : ℂ) - z)⁻¹‖ ≤ 1 / y := by
  rw [norm_inv, one_div]
  refine inv_anti₀ hy (hz.trans ?_)
  have h1 := Complex.abs_im_le_norm ((l : ℂ) - z)
  rw [Complex.sub_im, Complex.ofReal_im, zero_sub, abs_neg] at h1
  exact (le_abs_self _).trans h1

lemma cont_inv {z : ℂ} (hz : 0 < z.im) : Continuous fun l : ℝ => ((l : ℂ) - z)⁻¹ :=
  Continuous.inv₀ (by fun_prop) (sub_im_ne hz)

lemma integrable_inv {z : ℂ} (hz : 0 < z.im) : Integrable (fun l : ℝ => ((l : ℂ) - z)⁻¹) μ :=
  Integrable.of_bound (cont_inv hz).aestronglyMeasurable (1 / z.im) (Eventually.of_forall (norm_inv_le hz le_rfl))

variable (μ) in
lemma cauchyT_hasDerivAt {z : ℂ} (hz : 0 < z.im) :
    HasDerivAt (cauchyT μ) (∫ l : ℝ, (((l : ℂ) - z)⁻¹) ^ 2 ∂μ) z := by
  have hball : ∀ w ∈ Metric.ball z (z.im / 2), z.im / 2 ≤ w.im := fun w hw => by
    have h1 := (abs_le.1 ((Complex.abs_im_le_norm (w - z)).trans (by simpa [dist_eq_norm] using (Metric.mem_ball.1 hw).le))).1
    rw [Complex.sub_im] at h1
    linarith
  have hz2 : 0 < z.im / 2 := by positivity
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ) (F := fun (w : ℂ) (l : ℝ) => ((l : ℂ) - w)⁻¹)
    (F' := fun (w : ℂ) (l : ℝ) => (((l : ℂ) - w)⁻¹) ^ 2) (x₀ := z) (s := Metric.ball z (z.im / 2))
    (bound := fun _ => (1 / (z.im / 2)) ^ 2) (Metric.ball_mem_nhds z hz2)
    (by
      filter_upwards [isOpen_uhp.mem_nhds hz] with w hw
      exact (cont_inv hw).aestronglyMeasurable)
    (integrable_inv hz) ((cont_inv hz).pow 2).aestronglyMeasurable
    (Eventually.of_forall fun l w hw => by
      rw [norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (norm_inv_le hz2 (hball w hw) l) 2)
    (integrable_const _)
    (Eventually.of_forall fun l w hw => by
      have h1 := ((hasDerivAt_id' w).const_sub (l : ℂ)).fun_inv (sub_im_ne (hz2.trans_le (hball w hw)) l)
      have e : -(-1 : ℂ) / ((l : ℂ) - w) ^ 2 = (((l : ℂ) - w)⁻¹) ^ 2 := by rw [neg_neg, one_div, inv_pow]
      rwa [e] at h1)).2

lemma cauchyT_norm {z : ℂ} (hz : 0 < z.im) : ‖cauchyT μ z‖ ≤ μ.real univ * (1 / z.im) := by
  have := norm_integral_le_of_norm_le_const (μ := μ) (Eventually.of_forall (norm_inv_le hz le_rfl))
  rwa [mul_comm] at this

lemma cauchyT_halfPlane (μ ν : Measure ℝ) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    HalfPlane (fun z => cauchyT μ z - cauchyT ν z) (μ.real univ + ν.real univ) := by
  refine ⟨fun z hz => ((cauchyT_hasDerivAt μ hz).sub (cauchyT_hasDerivAt ν hz)).differentiableAt.differentiableWithinAt,
    fun z hz => (norm_sub_le _ _).trans ?_⟩
  have h1 := cauchyT_norm (μ := μ) hz
  have h2 := cauchyT_norm (μ := ν) hz
  have h3 : 0 ≤ μ.real univ := measureReal_nonneg
  have h4 : 0 ≤ ν.real univ := measureReal_nonneg
  linarith

/-! ## The density -/

lemma im_inv (l E η : ℝ) : (((l : ℂ) - (E + η * Complex.I))⁻¹).im = η / ((l - E) ^ 2 + η ^ 2) := by
  rw [Complex.inv_im, Complex.normSq_apply]
  simp
  ring

/-- Substitution in the Poisson integral. -/
lemma poisson_subst (φ : ℝ → ℝ) (l : ℝ) {η : ℝ} (hη : 0 < η) :
    ∫ E : ℝ, φ E * (η / ((l - E) ^ 2 + η ^ 2)) = ∫ t : ℝ, φ (l + η * t) * (1 + t ^ 2)⁻¹ := by
  have h1 := Measure.integral_comp_mul_left (fun E : ℝ => φ (l + E) * (η / ((l - (l + E)) ^ 2 + η ^ 2))) η
  have h2 := integral_add_left_eq_self (μ := (volume : Measure ℝ)) (fun E : ℝ => φ E * (η / ((l - E) ^ 2 + η ^ 2))) l
  rw [← h2]
  rw [smul_eq_mul, abs_of_pos (inv_pos.2 hη)] at h1
  have h3 : ∫ E : ℝ, φ (l + E) * (η / ((l - (l + E)) ^ 2 + η ^ 2)) =
      η * ∫ t : ℝ, φ (l + η * t) * (η / ((l - (l + η * t)) ^ 2 + η ^ 2)) := by
    rw [h1, ← mul_assoc, mul_inv_cancel₀ hη.ne', one_mul]
  rw [h3, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  have h4 : (0 : ℝ) < 1 + t ^ 2 := by positivity
  have h5 : (l - (l + η * t)) ^ 2 + η ^ 2 = η ^ 2 * (1 + t ^ 2) := by ring
  dsimp only
  rw [h5]
  field_simp

/-- **Stieltjes inversion against a test function.** -/
lemma poisson_test {φ : ℝ → ℝ} (hφ : Continuous φ) (hφc : HasCompactSupport φ) :
    Tendsto (fun η : ℝ => ∫ E : ℝ, φ E * (cauchyT μ (E + η * Complex.I)).im) (𝓝[>] 0) (𝓝 (Real.pi * ∫ l, φ l ∂μ)) := by
  obtain ⟨M, hM⟩ := hφc.exists_bound_of_continuous hφ
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have hker : Integrable fun t : ℝ => M * (1 + t ^ 2)⁻¹ := integrable_inv_one_add_sq.const_mul M
  have e1 : ∀ η : ℝ, 0 < η → ∫ E : ℝ, φ E * (cauchyT μ (E + η * Complex.I)).im =
      ∫ l, (∫ t : ℝ, φ (l + η * t) * (1 + t ^ 2)⁻¹) ∂μ := fun η hη => by
    have h1 : ∀ E : ℝ, φ E * (cauchyT μ (E + η * Complex.I)).im = ∫ l, φ E * (η / ((l - E) ^ 2 + η ^ 2)) ∂μ := fun E => by
      have h2 : (cauchyT μ (E + η * Complex.I)).im = ∫ l : ℝ, (((l : ℂ) - (E + η * Complex.I))⁻¹).im ∂μ :=
        (Complex.imCLM.integral_comp_comm (integrable_inv (by simpa using hη))).symm
      rw [h2, ← integral_const_mul]
      simp_rw [im_inv]
    simp_rw [h1]
    rw [integral_integral_swap]
    · exact integral_congr_ae (Eventually.of_forall fun l => poisson_subst φ l hη)
    · have hc : Continuous fun p : ℝ × ℝ => φ p.1 * (η / ((p.2 - p.1) ^ 2 + η ^ 2)) :=
        (hφ.comp continuous_fst).mul (Continuous.div (by fun_prop) (by fun_prop) fun p => by positivity)
      have hd : Integrable (fun p : ℝ × ℝ => |φ p.1| * (1 / η)) (volume.prod μ) :=
        (hφ.integrable_of_hasCompactSupport hφc).abs.mul_prod (integrable_const (1 / η))
      refine hd.mono' hc.aestronglyMeasurable (Eventually.of_forall fun p => ?_)
      dsimp only [Function.uncurry]
      rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      rw [div_le_div_iff₀ (by positivity) hη]
      nlinarith [sq_nonneg (p.2 - p.1)]
  have hin : ∀ l η : ℝ, ‖∫ t : ℝ, φ (l + η * t) * (1 + t ^ 2)⁻¹‖ ≤ M * Real.pi := fun l η => by
    have h1 := norm_integral_le_of_norm_le hker (f := fun t : ℝ => φ (l + η * t) * (1 + t ^ 2)⁻¹)
      (Eventually.of_forall fun t => by
        rw [norm_mul, Real.norm_of_nonneg (show (0 : ℝ) ≤ (1 + t ^ 2)⁻¹ by positivity)]
        exact mul_le_mul_of_nonneg_right (hM _) (by positivity))
    rwa [integral_const_mul, integral_univ_inv_one_add_sq] at h1
  have key : Tendsto (fun η : ℝ => ∫ l, (∫ t : ℝ, φ (l + η * t) * (1 + t ^ 2)⁻¹) ∂μ) (𝓝[>] 0)
      (𝓝 (∫ l, φ l * Real.pi ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => M * Real.pi) (Eventually.of_forall fun η => ?_)
      (Eventually.of_forall fun η => Eventually.of_forall fun l => hin l η) (integrable_const _)
      (Eventually.of_forall fun l => ?_)
    · refine Continuous.aestronglyMeasurable ?_
      refine continuous_of_dominated (bound := fun t : ℝ => M * (1 + t ^ 2)⁻¹) (fun l => ?_)
        (fun l => Eventually.of_forall fun t => ?_) hker (Eventually.of_forall fun t => by fun_prop)
      · refine Continuous.aestronglyMeasurable ((hφ.comp (by fun_prop)).mul (Continuous.inv₀ (by fun_prop) fun t => by positivity))
      · rw [norm_mul, Real.norm_of_nonneg (show (0 : ℝ) ≤ (1 + t ^ 2)⁻¹ by positivity)]
        exact mul_le_mul_of_nonneg_right (hM _) (by positivity)
    · have h1 : Tendsto (fun η : ℝ => ∫ t : ℝ, φ (l + η * t) * (1 + t ^ 2)⁻¹) (𝓝 0)
          (𝓝 (∫ t : ℝ, φ (l + 0 * t) * (1 + t ^ 2)⁻¹)) := by
        refine tendsto_integral_filter_of_dominated_convergence (fun t : ℝ => M * (1 + t ^ 2)⁻¹)
          (Eventually.of_forall fun η => ?_) (Eventually.of_forall fun η => Eventually.of_forall fun t => ?_) hker
          (Eventually.of_forall fun t => ?_)
        · exact Continuous.aestronglyMeasurable ((hφ.comp (by fun_prop)).mul (Continuous.inv₀ (by fun_prop) fun t => by positivity))
        · rw [norm_mul, Real.norm_of_nonneg (show (0 : ℝ) ≤ (1 + t ^ 2)⁻¹ by positivity)]
          exact mul_le_mul_of_nonneg_right (hM _) (by positivity)
        · exact Continuous.tendsto (by fun_prop : Continuous fun η : ℝ => φ (l + η * t) * (1 + t ^ 2)⁻¹) 0
      simp only [zero_mul, add_zero] at h1
      rw [integral_const_mul, integral_univ_inv_one_add_sq] at h1
      exact h1.mono_left nhdsWithin_le_nhds
  rw [integral_mul_const, mul_comm] at key
  refine key.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with η hη
  exact (e1 η hη).symm

variable {f : ℝ → ℂ} {u v : ℝ}

/-- **The density of `μ - ν` is `Im f / π`**, for test functions. -/
lemma density_test (hw : WeakBdry (fun z => cauchyT μ z - cauchyT ν z) f u v) (hf : LocallyIntegrableOn f (Ioo u v))
    {φ : ℝ → ℝ} (hφ : IsTest φ) (hs : tsupport φ ⊆ Ioo u v) :
    Real.pi * ((∫ l, φ l ∂μ) - ∫ l, φ l ∂ν) = ∫ E : ℝ, φ E * (f E).im := by
  have t1 := (Complex.continuous_im.tendsto _).comp (hw φ hφ hs)
  have t2 := (poisson_test (μ := μ) hφ.cont hφ.supp).sub (poisson_test (μ := ν) hφ.cont hφ.supp)
  have e1 : ∀ {g : ℝ → ℂ}, Integrable (fun E => (φ E : ℂ) * g E) →
      (∫ E : ℝ, (φ E : ℂ) * g E).im = ∫ E : ℝ, φ E * (g E).im := fun {g} hg => by
    have h1 : (∫ E : ℝ, (φ E : ℂ) * g E).im = ∫ E : ℝ, ((φ E : ℂ) * g E).im := (Complex.imCLM.integral_comp_comm hg).symm
    rw [h1]
    exact integral_congr_ae (Eventually.of_forall fun E => Complex.im_ofReal_mul _ _)
  rw [e1 (hφ.integrable_loc hf hs)] at t1
  rw [mul_sub]
  refine tendsto_nhds_unique (t2.congr' ?_) t1
  filter_upwards [self_mem_nhdsWithin] with η hη
  have hl : ∀ (κ : Measure ℝ) [IsFiniteMeasure κ], Continuous fun E : ℝ => cauchyT κ (E + η * Complex.I) := fun κ _ =>
    ContinuousOn.comp_continuous (g := cauchyT κ) (f := fun E : ℝ => (E : ℂ) + η * Complex.I) (s := {z : ℂ | 0 < z.im})
      (fun z hz => (cauchyT_hasDerivAt κ hz).continuousAt.continuousWithinAt) (by fun_prop) fun E => by simpa using hη
  have hi : ∀ (κ : Measure ℝ) [IsFiniteMeasure κ],
      Integrable fun E : ℝ => φ E * (cauchyT κ (E + η * Complex.I)).im := fun κ _ =>
    (hφ.cont.mul (Complex.continuous_im.comp (hl κ))).integrable_of_hasCompactSupport hφ.supp.mul_right
  have e2 := e1 (g := fun E : ℝ => cauchyT μ (E + η * Complex.I) - cauchyT ν (E + η * Complex.I))
    (hφ.integrable_mul ((hl μ).sub (hl ν)))
  rw [Function.comp_apply, e2, ← integral_sub (hi μ) (hi ν)]
  exact integral_congr_ae (Eventually.of_forall fun E => by dsimp only; rw [Complex.sub_im, mul_sub])

/-- Smooth functions increasing to an interval. -/
lemma exists_cutoff (a b : ℝ) : ∃ φ : ℕ → ℝ → ℝ, (∀ n, IsTest (φ n)) ∧ (∀ n, tsupport (φ n) ⊆ Ioo a b) ∧
    (∀ n l, 0 ≤ φ n l ∧ φ n l ≤ 1) ∧ ∀ l, Tendsto (fun n => φ n l) atTop (𝓝 ((Ioo a b).indicator (fun _ => 1) l)) := by
  have h1 : ∀ n : ℕ, ∃ φ : ℝ → ℝ, IsTest φ ∧ tsupport φ ⊆ Ioo a b ∧ (∀ l, 0 ≤ φ l ∧ φ l ≤ 1) ∧
      ∀ l ∈ Icc (a + 1 / ((n : ℝ) + 1)) (b - 1 / ((n : ℝ) + 1)), φ l = 1 := fun n => by
    have h2 : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    -- smoothing of the indicator of a slightly larger interval
    set d : ℝ := 1 / ((n : ℝ) + 1) with hd
    obtain ⟨ψ, hψ⟩ := exists_moll (δ := d / 4) (by positivity)
    have hi : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Icc (a + d / 2) (b - d / 2)) := by simp
    have hind : Integrable ((Icc (a + d / 2) (b - d / 2)).indicator fun _ : ℝ => (1 : ℝ)) :=
      hi.integrable_indicator measurableSet_Icc
    have hψi : Integrable ψ := hψ.test.cont.integrable_of_hasCompactSupport hψ.test.supp
    set J : ℝ → ℝ := (Icc (a + d / 2) (b - d / 2)).indicator fun _ : ℝ => (1 : ℝ) with hJ
    have hJ0 : ∀ l, 0 ≤ J l ∧ J l ≤ 1 := fun l => by
      rw [hJ]; by_cases h : l ∈ Icc (a + d / 2) (b - d / 2) <;> simp [h]
    refine ⟨fun l => ∫ t, ψ t * J (l - t), ⟨?_, ?_⟩, ?_, fun l => ⟨?_, ?_⟩, fun l hl => ?_⟩
    · exact hψ.test.supp.contDiff_convolution_left (ContinuousLinearMap.mul ℝ ℝ) hψ.test.smooth hind.locallyIntegrable
    · refine HasCompactSupport.of_support_subset_isCompact (K := Icc (a + d / 4) (b - d / 4)) isCompact_Icc fun l hl => ?_
      by_contra hn
      refine hl (integral_eq_zero_of_ae (Eventually.of_forall fun t => ?_))
      by_cases ht : ψ t = 0
      · simp [ht]
      · have h3 := hψ.supp (subset_tsupport _ ht)
        have h4 : l - t ∉ Icc (a + d / 2) (b - d / 2) := fun h5 => hn ⟨by linarith [h3.1, h5.1], by linarith [h3.2, h5.2]⟩
        simp [hJ, indicator_of_notMem h4]
    · refine (closure_minimal (t := Icc (a + d / 4) (b - d / 4)) (fun l hl => ?_) isClosed_Icc).trans
        (Icc_subset_Ioo (by linarith) (by linarith))
      by_contra hn
      refine hl (integral_eq_zero_of_ae (Eventually.of_forall fun t => ?_))
      by_cases ht : ψ t = 0
      · simp [ht]
      · have h3 := hψ.supp (subset_tsupport _ ht)
        have h4 : l - t ∉ Icc (a + d / 2) (b - d / 2) := fun h5 => hn ⟨by linarith [h3.1, h5.1], by linarith [h3.2, h5.2]⟩
        simp [hJ, indicator_of_notMem h4]
    · exact integral_nonneg fun t => mul_nonneg (hψ.nonneg t) (hJ0 _).1
    · rw [← hψ.mass]
      exact integral_mono_of_nonneg (Eventually.of_forall fun t => mul_nonneg (hψ.nonneg t) (hJ0 _).1) hψi
        (Eventually.of_forall fun t => mul_le_of_le_one_right (hψ.nonneg t) (hJ0 _).2)
    · rw [← hψ.mass]
      refine integral_congr_ae (Eventually.of_forall fun t => ?_)
      dsimp only
      by_cases ht : ψ t = 0
      · simp [ht]
      · have h3 := hψ.supp (subset_tsupport _ ht)
        have h4 : l - t ∈ Icc (a + d / 2) (b - d / 2) := ⟨by linarith [h3.2, hl.1], by linarith [h3.1, hl.2]⟩
        rw [hJ, indicator_of_mem h4, mul_one]
  choose φ g1 g2 g3 g4 using h1
  refine ⟨φ, g1, g2, g3, fun l => ?_⟩
  by_cases hl : l ∈ Ioo a b
  · rw [indicator_of_mem hl]
    have t := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [t.eventually_lt_const (sub_pos.2 hl.1), t.eventually_lt_const (sub_pos.2 hl.2)] with n h2 h3
    exact (g4 n l ⟨by linarith, by linarith⟩).symm
  · rw [indicator_of_notMem hl]
    refine tendsto_const_nhds.congr fun n => ?_
    by_contra hne
    exact hl (g2 n (subset_tsupport _ (Ne.symm hne)))

/-- **The density on an interval, against a smooth function.** -/
theorem density_int (hw : WeakBdry (fun z => cauchyT μ z - cauchyT ν z) f u v)
    (hfm : AEStronglyMeasurable f (volume.restrict (Ioo u v))) {M : ℝ} (hb : ∀ᵐ E : ℝ, E ∈ Ioo u v → ‖f E‖ ≤ M)
    {ψ : ℝ → ℝ} (hψ : ContDiff ℝ (↑(⊤ : ℕ∞)) ψ) {P : ℝ} (hP : ∀ l, |ψ l| ≤ P) {a b : ℝ} (ha : u ≤ a) (hbv : b ≤ v) :
    Real.pi * ((∫ l in Ioo a b, ψ l ∂μ) - ∫ l in Ioo a b, ψ l ∂ν) = ∫ E in Ioo a b, ψ E * (f E).im := by
  have hfi : IntegrableOn f (Ioo u v) := by
    refine Integrable.of_bound hfm M ?_
    rw [ae_restrict_iff' measurableSet_Ioo]
    exact hb
  obtain ⟨φ, g1, g2, g3, g4⟩ := exists_cutoff a b
  have hP0 : 0 ≤ P := (abs_nonneg _).trans (hP 0)
  have hsub : Ioo a b ⊆ Ioo u v := Ioo_subset_Ioo ha hbv
  have hprod : ∀ n, IsTest fun l => φ n l * ψ l := fun n => ⟨(g1 n).smooth.mul hψ, (g1 n).supp.mul_right⟩
  have hts : ∀ n, tsupport (fun l => φ n l * ψ l) ⊆ Ioo a b := fun n =>
    (tsupport_mul_subset_left (f := φ n) (g := ψ)).trans (g2 n)
  -- limits for a finite measure
  have lim : ∀ (κ : Measure ℝ) [IsFiniteMeasure κ],
      Tendsto (fun n => ∫ l, φ n l * ψ l ∂κ) atTop (𝓝 (∫ l in Ioo a b, ψ l ∂κ)) := fun κ _ => by
    rw [← integral_indicator measurableSet_Ioo]
    refine tendsto_integral_of_dominated_convergence (fun _ => P) (fun n => (hprod n).cont.aestronglyMeasurable)
      (integrable_const P) (fun n => Eventually.of_forall fun l => ?_) (Eventually.of_forall fun l => ?_)
    · rw [norm_mul, Real.norm_of_nonneg (g3 n l).1, Real.norm_eq_abs]
      exact (mul_le_of_le_one_left (abs_nonneg _) (g3 n l).2).trans (hP l)
    · have := (g4 l).mul_const (ψ l)
      by_cases hl : l ∈ Ioo a b
      · rw [indicator_of_mem hl] at this ⊢
        rwa [one_mul] at this
      · rw [indicator_of_notMem hl] at this ⊢
        rwa [zero_mul] at this
  have himI : IntegrableOn (fun E => (f E).im) (Ioo a b) := (hfi.mono_set hsub).im
  have lim2 : Tendsto (fun n => ∫ E, φ n E * ψ E * (f E).im) atTop (𝓝 (∫ E in Ioo a b, ψ E * (f E).im)) := by
    have e : ∀ n, ∫ E, φ n E * ψ E * (f E).im = ∫ E in Ioo a b, φ n E * ψ E * (f E).im := fun n => by
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
      intro E hE
      have : φ n E = 0 := by
        by_contra hne
        exact hE (g2 n (subset_tsupport _ hne))
      rw [this, zero_mul, zero_mul]
    simp_rw [e]
    refine tendsto_integral_of_dominated_convergence (fun E => P * |(f E).im|)
      (fun n => (hprod n).cont.aestronglyMeasurable.mul himI.aestronglyMeasurable) (himI.abs.const_mul P)
      (fun n => Eventually.of_forall fun E => ?_) ?_
    · rw [norm_mul, norm_mul, Real.norm_of_nonneg (g3 n E).1, Real.norm_eq_abs, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right ((mul_le_of_le_one_left (abs_nonneg _) (g3 n E).2).trans (hP E)) (abs_nonneg _)
    · rw [ae_restrict_iff' measurableSet_Ioo]
      refine Eventually.of_forall fun E hE => ?_
      have := ((g4 E).mul_const (ψ E)).mul_const (f E).im
      rwa [indicator_of_mem hE, one_mul] at this
  have hloc : LocallyIntegrableOn f (Ioo u v) := hfi.locallyIntegrableOn
  refine tendsto_nhds_unique (((lim μ).sub (lim ν)).const_mul Real.pi) (lim2.congr fun n => ?_)
  exact (density_test hw hloc (hprod n) ((hts n).trans hsub)).symm

/-! ## The combined statement -/

/-- A cell approximation at every scale makes the function regulated. -/
lemma CellApprox.regulated {A κ M : ℝ} {N j₀ : ℕ} (hκ : 0 < κ) (h : CellApprox f u v A κ M N j₀) : Regulated f u v := by
  intro a ha ε hε
  have t : Tendsto (fun j : ℕ => M * Real.exp (-(κ * j))) atTop (𝓝 (M * 0)) :=
    (Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_natCast_atTop_atTop.const_mul_atTop hκ)).const_mul M
  rw [mul_zero] at t
  obtain ⟨j, h1, h2⟩ := ((eventually_ge_atTop j₀).and (t.eventually_le_const (half_pos hε))).exists
  obtain ⟨S, g, -, h3, h4⟩ := h j h1
  obtain ⟨r, hr, c₁, c₂, k1, k2⟩ := h3.side_limits a (half_pos hε)
  have m1 := min_le_left r (min (a - u) (v - a))
  have m2 := (min_le_right r (min (a - u) (v - a))).trans (min_le_left _ _)
  have m3 := (min_le_right r (min (a - u) (v - a))).trans (min_le_right _ _)
  refine ⟨min r (min (a - u) (v - a)), lt_min hr (lt_min (sub_pos.2 ha.1) (sub_pos.2 ha.2)), by linarith, by linarith,
    c₁, c₂, ?_, ?_⟩
  · filter_upwards [h4] with E hE hEI
    have q1 := hE ⟨by linarith [hEI.1, ha.1], by linarith [hEI.2]⟩
    have q2 := k1 E ⟨hEI.1, by linarith [hEI.2]⟩
    linarith [norm_sub_le_norm_sub_add_norm_sub (f E) (g E) c₁]
  · filter_upwards [h4] with E hE hEI
    have q1 := hE ⟨by linarith [hEI.1], by linarith [hEI.2, ha.2]⟩
    have q2 := k2 E ⟨by linarith [hEI.1], hEI.2⟩
    linarith [norm_sub_le_norm_sub_add_norm_sub (f E) (g E) c₂]

/-- A continuous function which is almost everywhere bounded on an open interval is bounded there. -/
lemma bound_of_ae {g : ℝ → ℂ} (hg : ContinuousOn g (Ioo u v)) {M : ℝ} (h : ∀ᵐ E : ℝ, E ∈ Ioo u v → ‖g E‖ ≤ M) :
    ∀ E ∈ Ioo u v, ‖g E‖ ≤ M := by
  intro E hE
  by_contra hcon
  rw [not_le] at hcon
  have hopen : IsOpen (Ioo u v ∩ (fun E => ‖g E‖) ⁻¹' Ioi M) := hg.norm.isOpen_inter_preimage isOpen_Ioo isOpen_Ioi
  have hpos := hopen.measure_pos volume ⟨E, hE, hcon⟩
  refine hpos.ne' (measure_mono_null (fun x hx => ?_) h)
  exact fun h1 => absurd (h1 hx.1) (not_le.2 hx.2)

/-- **Continuity and rate from a cell approximation.** For two finite measures `μ, ν` whose Cauchy transforms differ on
`(u, v)` by a bounded function with the cell approximation. -/
theorem cells_boundary {A κ : ℝ} (hA : 0 < A) (hκ : 0 < κ) : ∃ c : ℝ, 0 < c ∧
    ∀ (μ ν : Measure ℝ) [IsFiniteMeasure μ] [IsFiniteMeasure ν] (f : ℝ → ℂ) (u v M : ℝ) (N j₀ : ℕ), u < v → 0 ≤ M →
      AEStronglyMeasurable f (volume.restrict (Ioo u v)) → (∀ᵐ E : ℝ, E ∈ Ioo u v → ‖f E‖ ≤ M) →
      WeakBdry (fun z => cauchyT μ z - cauchyT ν z) f u v → CellApprox f u v A κ M N j₀ →
      (∃ g : ℝ → ℂ, ContinuousOn g (Ioo u v) ∧ (∀ E ∈ Ioo u v, ‖g E‖ ≤ M) ∧
        ∀ E ∈ Ioo u v, Tendsto (fun z => cauchyT μ z - cauchyT ν z) (𝓝[{z : ℂ | 0 < z.im}] (E : ℂ)) (𝓝 (g E))) ∧
      ∃ C : ℝ, 0 ≤ C ∧ ∀ s a b : ℝ, u ≤ a → a ≤ b → b ≤ v →
        ‖(∫ l in Ioo a b, Complex.exp (-(Complex.I * s * l)) ∂μ) - ∫ l in Ioo a b, Complex.exp (-(Complex.I * s * l)) ∂ν‖ ≤
          C * Real.exp (-(c * Real.log (2 + |s|) ^ (1 / 3 : ℝ))) := by
  obtain ⟨c, hc, hdec⟩ := CellApprox.decay hA hκ
  refine ⟨c, hc, fun μ ν _ _ f u v M N j₀ huv hM hfm hfb hw hf => ?_⟩
  have hfi : IntegrableOn f (Ioo u v) := by
    refine Integrable.of_bound hfm M ?_
    rw [ae_restrict_iff' measurableSet_Ioo]
    exact hfb
  refine ⟨?_, ?_⟩
  · obtain ⟨g, g1, g2, g3⟩ := boundary_continuous (cauchyT_halfPlane μ ν) hw hfi.locallyIntegrableOn (hf.regulated hκ)
    refine ⟨g, g1, bound_of_ae g1 ?_, g2⟩
    filter_upwards [g3, hfb] with E h1 h2 h3
    rw [← h1 h3]; exact h2 h3
  · obtain ⟨C, hC, hb⟩ := hdec (fun E => ((f E).im : ℂ)) u v M N j₀ huv hM
      (Complex.continuous_ofReal.comp_aestronglyMeasurable hfm.im) (by
        filter_upwards [hfb] with E hE hEI
        rw [Complex.norm_real]
        exact (Complex.abs_im_le_norm _).trans (hE hEI)) hf.imag
    refine ⟨C / Real.pi, by positivity, fun s a b ha hab hbv => ?_⟩
    have hsub : Ioo a b ⊆ Ioo u v := Ioo_subset_Ioo ha hbv
    -- real and imaginary part of the exponential
    have hexp : ∀ l : ℝ, Complex.exp (-(Complex.I * s * l)) =
        ((Real.cos (s * l) : ℝ) : ℂ) - ((Real.sin (s * l) : ℝ) : ℂ) * Complex.I := fun l => by
      rw [show -(Complex.I * s * l) = ((-(s * l) : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.exp_mul_I,
        ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
      push_cast
      ring
    have split : ∀ (κ : Measure ℝ) [IsFiniteMeasure κ], ∫ l in Ioo a b, Complex.exp (-(Complex.I * s * l)) ∂κ =
        ((∫ l in Ioo a b, Real.cos (s * l) ∂κ : ℝ) : ℂ) - ((∫ l in Ioo a b, Real.sin (s * l) ∂κ : ℝ) : ℂ) * Complex.I :=
      fun κ _ => by
        have i1 : Integrable (fun l : ℝ => ((Real.cos (s * l) : ℝ) : ℂ)) (κ.restrict (Ioo a b)) :=
          Integrable.of_bound (Continuous.aestronglyMeasurable (by fun_prop)) 1 (Eventually.of_forall fun l => by
            rw [Complex.norm_real]; exact Real.abs_cos_le_one _)
        have i2 : Integrable (fun l : ℝ => ((Real.sin (s * l) : ℝ) : ℂ)) (κ.restrict (Ioo a b)) :=
          Integrable.of_bound (Continuous.aestronglyMeasurable (by fun_prop)) 1 (Eventually.of_forall fun l => by
            rw [Complex.norm_real]; exact Real.abs_sin_le_one _)
        simp_rw [hexp]
        rw [integral_sub i1 (i2.mul_const _), integral_mul_const, integral_complex_ofReal, integral_complex_ofReal]
    have d1 := density_int hw hfm hfb (ψ := fun l => Real.cos (s * l)) (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id))
      (P := 1) (fun l => Real.abs_cos_le_one _) ha hbv
    have d2 := density_int hw hfm hfb (ψ := fun l => Real.sin (s * l)) (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id))
      (P := 1) (fun l => Real.abs_sin_le_one _) ha hbv
    have himI : IntegrableOn (fun E => (f E).im) (Ioo a b) := (hfi.mono_set hsub).im
    have e3 : ∫ E in a..b, ((f E).im : ℂ) * Complex.exp (-(Complex.I * s * E)) =
        ((∫ E in Ioo a b, Real.cos (s * E) * (f E).im : ℝ) : ℂ) -
          ((∫ E in Ioo a b, Real.sin (s * E) * (f E).im : ℝ) : ℂ) * Complex.I := by
      have j1 : IntegrableOn (fun E => Real.cos (s * E) * (f E).im) (Ioo a b) :=
        himI.bdd_mul (c := 1) (Continuous.aestronglyMeasurable (by fun_prop)) (Eventually.of_forall fun l => Real.abs_cos_le_one _)
      have j2 : IntegrableOn (fun E => Real.sin (s * E) * (f E).im) (Ioo a b) :=
        himI.bdd_mul (c := 1) (Continuous.aestronglyMeasurable (by fun_prop)) (Eventually.of_forall fun l => Real.abs_sin_le_one _)
      have j1' : Integrable (fun E => ((Real.cos (s * E) * (f E).im : ℝ) : ℂ)) (volume.restrict (Ioo a b)) := j1.ofReal
      have j2' : Integrable (fun E => ((Real.sin (s * E) * (f E).im : ℝ) : ℂ)) (volume.restrict (Ioo a b)) := j2.ofReal
      rw [intervalIntegral.integral_of_le hab, integral_Ioc_eq_integral_Ioo, ← integral_complex_ofReal,
        ← integral_complex_ofReal, ← integral_mul_const, ← integral_sub j1' (j2'.mul_const _)]
      refine integral_congr_ae (Eventually.of_forall fun E => ?_)
      dsimp only
      rw [hexp]
      push_cast
      ring
    have e4 : (Real.pi : ℂ) * ((∫ l in Ioo a b, Complex.exp (-(Complex.I * s * l)) ∂μ) -
        ∫ l in Ioo a b, Complex.exp (-(Complex.I * s * l)) ∂ν) =
          ∫ E in a..b, ((f E).im : ℂ) * Complex.exp (-(Complex.I * s * E)) := by
      rw [e3, split μ, split ν, ← d1, ← d2]
      push_cast
      ring
    have h5 := hb s a b ha hab hbv
    rw [← e4, norm_mul, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le] at h5
    rw [div_mul_eq_mul_div, le_div_iff₀ Real.pi_pos, mul_comm]
    exact h5

end

end Anderson3D.Bdry
