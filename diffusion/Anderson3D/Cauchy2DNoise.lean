import Mathlib

/-!
# Exact averages under a standard Cauchy variable

`cau` is the standard Cauchy law on `ℝ`.

* `cau_mean`: a function that is bounded and continuous on `Im w ≤ 0` and holomorphic on `Im w < 0` has mean `f (-i)`.
* `cau_submean`: for such a function `‖f (-i)‖ ^ (1/2) ≤ E ‖f‖ ^ (1/2)`.
* `cau_herglotz`: if moreover `0 < Re f`, then `E ‖f‖ ^ s ≤ ‖f (-i)‖ ^ s / cos (π s / 2)` for `0 < s < 1`.
* `cau_add`: `a X + b Y` has the law of `(a + b) X` for independent standard Cauchy `X`, `Y` and `a, b ≥ 0`.
-/

open MeasureTheory Filter Topology Set

namespace Anderson3D.Cauchy2D

/-- The standard Cauchy law. -/
noncomputable def cau : Measure ℝ := ProbabilityTheory.cauchyMeasure 0 1

instance : IsProbabilityMeasure cau := by unfold cau; infer_instance

lemma cau_eq : cau = volume.withDensity (fun x : ℝ => ENNReal.ofReal (Real.pi⁻¹ * (1 + x ^ 2)⁻¹)) := by
  unfold cau
  rw [ProbabilityTheory.cauchyMeasure_of_scale_ne_zero 0 one_ne_zero]
  congr 1
  ext x
  simp [ProbabilityTheory.cauchyPDF, ProbabilityTheory.cauchyPDFReal, add_comm]

lemma cau_ac : cau ≪ volume := by rw [cau_eq]; exact withDensity_absolutelyContinuous _ _

lemma lintegral_cau (f : ℝ → ENNReal) (hf : Measurable f) :
    ∫⁻ x, f x ∂cau = ∫⁻ x, ENNReal.ofReal (Real.pi⁻¹ * (1 + x ^ 2)⁻¹) * f x := by
  rw [cau_eq, lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) hf]
  rfl

/-- The angle `-2 arctan w`. -/
noncomputable def ang (w : ℝ) : ℝ := -2 * Real.arctan w

lemma ang_mem (w : ℝ) : ang w ∈ Ioo (-Real.pi) Real.pi := by
  have h1 := Real.arctan_lt_pi_div_two w
  have h2 := Real.neg_pi_div_two_lt_arctan w
  constructor <;> unfold ang <;> linarith

lemma measurable_ang : Measurable ang := by unfold ang; fun_prop

lemma ang_image (s : Set ℝ) : ang '' (ang ⁻¹' s) = s ∩ Ioo (-Real.pi) Real.pi := by
  rw [image_preimage_eq_inter_range]
  congr 1
  ext θ
  constructor
  · rintro ⟨w, rfl⟩; exact ang_mem w
  · intro h
    refine ⟨Real.tan (-θ / 2), ?_⟩
    unfold ang
    rw [Real.arctan_tan (by linarith [h.2]) (by linarith [h.1])]
    ring

lemma map_ang : cau.map ang = ENNReal.ofReal ((2 * Real.pi)⁻¹) • volume.restrict (Ioo (-Real.pi) Real.pi) := by
  ext s hs
  rw [Measure.map_apply measurable_ang hs, Measure.smul_apply, Measure.restrict_apply hs, ← ang_image s,
    ← setLIntegral_one (ang '' (ang ⁻¹' s)),
    lintegral_image_eq_lintegral_abs_deriv_mul (f := ang) (f' := fun x => -2 * (1 / (1 + x ^ 2))) (measurable_ang hs)
      (fun x _ => ((Real.hasDerivAt_arctan x).const_mul (-2)).hasDerivWithinAt)
      (fun a _ b _ h => Real.arctan_injective (by unfold ang at h; linarith)),
    cau_eq, withDensity_apply _ (measurable_ang hs), smul_eq_mul, ← lintegral_const_mul _ (by fun_prop)]
  refine setLIntegral_congr_fun (measurable_ang hs) fun x _ => ?_
  have hx : (0 : ℝ) < 1 + x ^ 2 := by positivity
  simp only [mul_one]
  rw [← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [abs_mul, abs_of_pos (show (0 : ℝ) < 1 / (1 + x ^ 2) by positivity)]
  have := Real.pi_pos
  simp only [abs_neg, Nat.abs_ofNat]
  field_simp

/-- The map from the unit disk to the lower half plane, `0 ↦ -i`. -/
noncomputable def cay (z : ℂ) : ℂ := -Complex.I * (1 - z) / (1 + z)

lemma one_add_ne {z : ℂ} (hz : ‖z‖ < 1) : 1 + z ≠ 0 := by
  intro h
  have : z = -1 := by linear_combination h
  simp [this] at hz

lemma cay_im {z : ℂ} (hz : ‖z‖ < 1) : (cay z).im < 0 := by
  have h0 := one_add_ne hz
  have h1 : 0 < Complex.normSq (1 + z) := Complex.normSq_pos.2 h0
  have h2 : Complex.normSq z < 1 := by
    rw [Complex.normSq_eq_norm_sq]; nlinarith [norm_nonneg z]
  have : (cay z).im = -(1 - Complex.normSq z) / Complex.normSq (1 + z) := by
    unfold cay
    rw [Complex.div_im]
    simp only [Complex.mul_im, Complex.mul_re, Complex.neg_im, Complex.neg_re, Complex.I_im, Complex.I_re,
      Complex.sub_im, Complex.sub_re, Complex.one_im, Complex.one_re, Complex.add_im, Complex.add_re,
      Complex.normSq_apply]
    ring
  rw [this]
  exact div_neg_of_neg_of_pos (by linarith) h1

lemma exp_ang (w : ℝ) : Complex.exp ((ang w : ℂ) * Complex.I) = (1 - Complex.I * w) / (1 + Complex.I * w) := by
  have hs : (0 : ℝ) < 1 + w ^ 2 := by positivity
  have h1 : (1 + Complex.I * w : ℂ) ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this
  have hc : Complex.exp (-(Real.arctan w : ℂ) * Complex.I) = (1 - Complex.I * w) / (Real.sqrt (1 + w ^ 2) : ℂ) := by
    rw [Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_arctan, Real.sin_arctan]
    push_cast
    ring
  have : (ang w : ℂ) * Complex.I = -(Real.arctan w : ℂ) * Complex.I + -(Real.arctan w : ℂ) * Complex.I := by
    unfold ang; push_cast; ring
  rw [this, Complex.exp_add, hc, div_mul_div_comm, ← Complex.ofReal_mul, Real.mul_self_sqrt hs.le,
    div_eq_div_iff (by exact_mod_cast hs.ne') h1]
  push_cast
  ring_nf
  simp only [Complex.I_sq, show Complex.I ^ 3 = -Complex.I by rw [pow_succ, Complex.I_sq]; ring]
  ring

lemma one_add_exp_ang (w : ℝ) : 1 + Complex.exp ((ang w : ℂ) * Complex.I) ≠ 0 := by
  have h1 : (1 + Complex.I * w : ℂ) ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this
  have h2 : 1 + Complex.exp ((ang w : ℂ) * Complex.I) = 2 / (1 + Complex.I * w) := by
    rw [exp_ang]; field_simp; ring
  rw [h2]
  exact div_ne_zero two_ne_zero h1

lemma cay_exp_ang (w : ℝ) : cay (Complex.exp ((ang w : ℂ) * Complex.I)) = w := by
  have h1 : (1 + Complex.I * w : ℂ) ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this
  have h2 := one_add_exp_ang w
  unfold cay
  rw [exp_ang] at *
  rw [div_eq_iff h2]
  field_simp
  ring_nf
  simp only [Complex.I_sq]
  ring

/-- The closed lower half plane. -/
def LH : Set ℂ := {w | w.im ≤ 0}

lemma ofReal_mem_LH (x : ℝ) : (x : ℂ) ∈ LH := by simp [LH]

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

lemma circleAverage_eq_cau (h : ℂ → F) (r : ℝ) :
    Real.circleAverage h 0 r = ∫ w, h (r * Complex.exp ((ang w : ℂ) * Complex.I)) ∂cau := by
  have hper : (fun θ : ℝ => h (circleMap 0 r θ)).Periodic (2 * Real.pi) := fun x => by
    simp [periodic_circleMap 0 r x]
  have e1 := hper.intervalIntegral_add_eq 0 (-Real.pi)
  rw [zero_add, show -Real.pi + 2 * Real.pi = Real.pi by ring] at e1
  rw [Real.circleAverage_def, e1, intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),
    integral_Ioc_eq_integral_Ioo]
  have hme : MeasurableEmbedding ang := by
    refine Continuous.measurableEmbedding ?_ (fun a b h => Real.arctan_injective (by unfold ang at h; linarith))
    unfold ang; fun_prop
  have e2 := hme.integral_map (μ := cau) (fun θ : ℝ => h (circleMap 0 r θ))
  rw [map_ang, integral_smul_measure, ENNReal.toReal_ofReal (by positivity)] at e2
  rw [e2]
  simp [circleMap]

/-- Circle averages at radius `r → 1` tend to the Cauchy average on the boundary line. -/
lemma tendsto_circleAverage {h : ℂ → F} {C : ℝ} (hc : ContinuousOn h LH) (hb : ∀ w ∈ LH, ‖h w‖ ≤ C) :
    Tendsto (fun r : ℝ => Real.circleAverage (fun z => h (cay z)) 0 r) (𝓝[<] 1) (𝓝 (∫ w : ℝ, h (w : ℂ) ∂cau)) := by
  simp_rw [circleAverage_eq_cau]
  have hr : ∀ᶠ r : ℝ in 𝓝[<] 1, 0 < r ∧ r < 1 := by
    filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with r hr using hr
  have hn : ∀ r : ℝ, 0 < r ∧ r < 1 → ∀ w : ℝ, ‖(r : ℂ) * Complex.exp ((ang w : ℂ) * Complex.I)‖ < 1 := by
    intro r hr w
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr.1]
    exact hr.2
  have hcay : ∀ z : ℂ, 1 + z ≠ 0 → ContinuousAt cay z := by
    intro z hz
    unfold cay
    exact ContinuousAt.div (by fun_prop) (by fun_prop) hz
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => C) ?_ ?_ (integrable_const C) ?_
  · filter_upwards [hr] with r hr
    refine Continuous.aestronglyMeasurable ?_
    rw [← continuousOn_univ]
    refine hc.comp (fun w _ => ?_) (fun w _ => (cay_im (hn r hr w)).le)
    refine ContinuousAt.continuousWithinAt ?_
    refine ContinuousAt.comp (g := cay) (hcay _ (one_add_ne (hn r hr w))) ?_
    unfold ang
    fun_prop
  · filter_upwards [hr] with r hr
    exact Eventually.of_forall fun w => hb _ (cay_im (hn r hr w)).le
  · refine Eventually.of_forall fun w => ?_
    have h1 : Tendsto (fun r : ℝ => cay ((r : ℂ) * Complex.exp ((ang w : ℂ) * Complex.I))) (𝓝[<] 1) (𝓝 (w : ℂ)) := by
      have h2 := (hcay _ (one_add_exp_ang w)).tendsto
      rw [cay_exp_ang] at h2
      refine h2.comp ?_
      have : Continuous fun r : ℝ => (r : ℂ) * Complex.exp ((ang w : ℂ) * Complex.I) := by fun_prop
      have h3 := (this.tendsto 1).mono_left (nhdsWithin_le_nhds (s := Iio 1))
      simpa using h3
    refine (hc (w : ℂ) (ofReal_mem_LH w)).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨h1, ?_⟩)
    filter_upwards [hr] with r hr using (cay_im (hn r hr w)).le

lemma cay_zero : cay 0 = -Complex.I := by simp [cay]

lemma diff_cay {z : ℂ} (hz : ‖z‖ < 1) : DifferentiableAt ℂ cay z := by
  unfold cay
  exact DifferentiableAt.div (by fun_prop) (by fun_prop) (one_add_ne hz)

lemma isOpen_LH : IsOpen {w : ℂ | w.im < 0} := isOpen_lt Complex.continuous_im continuous_const

lemma analytic_comp_cay {f : ℂ → ℂ} (hd : DifferentiableOn ℂ f {w | w.im < 0}) {r : ℝ} (h0 : 0 < r) (h1 : r < 1) :
    AnalyticOnNhd ℂ (fun z => f (cay z)) (Metric.closedBall 0 |r|) := by
  have : AnalyticOnNhd ℂ (fun z => f (cay z)) (Metric.ball 0 1) := by
    refine DifferentiableOn.analyticOnNhd (fun z hz => ?_) Metric.isOpen_ball
    have hz' : ‖z‖ < 1 := by simpa using hz
    exact ((hd.differentiableAt (isOpen_LH.mem_nhds (cay_im hz'))).comp z (diff_cay hz')).differentiableWithinAt
  refine this.mono fun z hz => ?_
  rw [abs_of_pos h0] at hz
  simp only [Metric.mem_closedBall, dist_zero_right, Metric.mem_ball] at *
  linarith

/-- **Exact Cauchy average**: the mean of a bounded analytic function is its value at `-i`. -/
theorem cau_mean {f : ℂ → ℂ} {C : ℝ} (hc : ContinuousOn f LH) (hd : DifferentiableOn ℂ f {w | w.im < 0})
    (hb : ∀ w ∈ LH, ‖f w‖ ≤ C) : ∫ w : ℝ, f (w : ℂ) ∂cau = f (-Complex.I) := by
  refine tendsto_nhds_unique (tendsto_circleAverage hc hb) ?_
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with r hr
  have := (analytic_comp_cay hd hr.1 hr.2).differentiableOn.diffContOnCl_ball (c := 0) (R := |r|) subset_rfl
  rw [this.circleAverage, cay_zero]


lemma sqrt_submean_circle {g : ℂ → ℂ} {r : ℝ} (h0 : 0 < r) (hg : AnalyticOnNhd ℂ g (Metric.closedBall 0 |r|)) :
    √‖g 0‖ ≤ Real.circleAverage (fun z => √‖g z‖) 0 r := by
  have hsub : Metric.sphere (0 : ℂ) |r| ⊆ Metric.closedBall 0 |r| := Metric.sphere_subset_closedBall
  have hci : CircleIntegrable (fun z => √‖g z‖) 0 r := by
    refine ContinuousOn.circleIntegrable' ?_
    exact (Real.continuous_sqrt.comp_continuousOn (hg.continuousOn.mono hsub).norm)
  by_cases hz : g 0 = 0
  · rw [hz, norm_zero, Real.sqrt_zero]
    exact Real.circleAverage_nonneg_of_nonneg fun z _ => Real.sqrt_nonneg _
  set m := √‖g 0‖ with hm
  have hmpos : 0 < m := Real.sqrt_pos.2 (norm_pos_iff.2 hz)
  have hlog : Real.log ‖g 0‖ = 2 * Real.log m := by
    rw [hm, Real.log_sqrt (norm_nonneg _)]; ring
  have hJ := hg.circleAverage_log_norm h0.ne' hz
  have hJ' : Real.log ‖g 0‖ ≤ Real.circleAverage (fun z => Real.log ‖g z‖) 0 r := by
    rw [hJ]
    refine le_add_of_nonneg_left (finsum_nonneg fun u => ?_)
    by_cases hu : u ∈ Metric.closedBall (0 : ℂ) |r|
    · refine mul_nonneg (mod_cast (MeromorphicOn.AnalyticOnNhd.divisor_nonneg hg) u) ?_
      by_cases hu0 : u = 0
      · simp [hu0]
      · refine Real.log_nonneg ?_
        rw [zero_sub, norm_neg, ← div_eq_mul_inv, one_le_div (norm_pos_iff.2 hu0)]
        simpa [abs_of_pos h0] using hu
    · simp [Function.locallyFinsuppWithin.apply_eq_zero_of_notMem _ hu]
  let G : ℂ → ℝ := fun z => if g z = 0 then 2 * (Real.log m - 1) else Real.log ‖g z‖
  have hcod : (fun z => Real.log ‖g z‖) =ᶠ[codiscreteWithin (Metric.sphere (0 : ℂ) |r|)] G := by
    have h1 : {z | g z ≠ 0} ∈ codiscreteWithin (Metric.closedBall (0 : ℂ) |r|) := by
      have := AnalyticOnNhd.preimage_zero_mem_codiscreteWithin (x := (0 : ℂ)) hg hz (by simp)
        ((convex_closedBall (0 : ℂ) |r|).isConnected ⟨0, by simp⟩)
      filter_upwards [this] with z hz1 hz2
      exact hz1 (by simp [hz2])
    filter_upwards [codiscreteWithin_mono hsub h1] with z hz1
    simp only [G, ite_eq_right hz1]
  have hGi : CircleIntegrable G 0 r :=
    CircleIntegrable.congr_codiscreteWithin hcod (hg.mono hsub).meromorphicOn.circleIntegrable_log_norm
  rw [Real.circleAverage_congr_codiscreteWithin hcod h0.ne'] at hJ'
  have hle : ∀ z, G z ≤ (2 / m) * √‖g z‖ + 2 * (Real.log m - 1) := by
    intro z
    by_cases h : g z = 0
    · simp [G, h]
    · simp only [G, ite_eq_right h]
      have hp : 0 < √‖g z‖ := Real.sqrt_pos.2 (norm_pos_iff.2 h)
      have h1 := Real.log_le_sub_one_of_pos (div_pos hp hmpos)
      rw [Real.log_div hp.ne' hmpos.ne'] at h1
      have h2 : Real.log ‖g z‖ = 2 * Real.log √‖g z‖ := by rw [Real.log_sqrt (norm_nonneg _)]; ring
      rw [h2]
      have : (2 / m) * √‖g z‖ = 2 * (√‖g z‖ / m) := by ring
      linarith
  have hmono := Real.circleAverage_mono (c := 0) (R := r) hGi
    ((hci.const_fun_smul (a := 2 / m)).add (circleIntegrable_const (2 * (Real.log m - 1)) 0 r))
    (fun z _ => by simpa using hle z)
  rw [Real.circleAverage_add (hci.const_fun_smul (a := 2 / m)) (circleIntegrable_const _ 0 r),
    Real.circleAverage_const, Real.circleAverage_fun_smul, smul_eq_mul] at hmono
  have h3 : 1 ≤ Real.circleAverage (fun z => √‖g z‖) 0 r / m := by
    have e : 2 / m * Real.circleAverage (fun z => √‖g z‖) 0 r
        = 2 * (Real.circleAverage (fun z => √‖g z‖) 0 r / m) := by ring
    rw [e] at hmono
    linarith
  rwa [one_le_div hmpos] at h3

/-- **Submean inequality** for the square root of a bounded analytic function in the lower half plane. -/
theorem cau_submean {f : ℂ → ℂ} {C : ℝ} (hc : ContinuousOn f LH) (hd : DifferentiableOn ℂ f {w | w.im < 0})
    (hb : ∀ w ∈ LH, ‖f w‖ ≤ C) : √‖f (-Complex.I)‖ ≤ ∫ w : ℝ, √‖f (w : ℂ)‖ ∂cau := by
  have hc' : ContinuousOn (fun w => √‖f w‖) LH := Real.continuous_sqrt.comp_continuousOn hc.norm
  have hb' : ∀ w ∈ LH, ‖√‖f w‖‖ ≤ √C := fun w hw => by
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact Real.sqrt_le_sqrt (hb w hw)
  refine ge_of_tendsto (tendsto_circleAverage hc' hb') ?_
  filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with r hr
  have := sqrt_submean_circle hr.1 (analytic_comp_cay hd hr.1 hr.2)
  simpa only [cay_zero] using this

/-- **Fractional moment of a function with positive real part.** -/
theorem cau_herglotz {f : ℂ → ℂ} {C s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (hc : ContinuousOn f LH)
    (hd : DifferentiableOn ℂ f {w | w.im < 0}) (hb : ∀ w ∈ LH, ‖f w‖ ≤ C) (hre : ∀ w ∈ LH, 0 < (f w).re) :
    ∫ w : ℝ, ‖f (w : ℂ)‖ ^ s ∂cau ≤ ‖f (-Complex.I)‖ ^ s / Real.cos (Real.pi * s / 2) := by
  have hpi := Real.pi_pos
  have hcos : 0 < Real.cos (Real.pi * s / 2) := Real.cos_pos_of_mem_Ioo ⟨by nlinarith, by nlinarith⟩
  have hsl : ∀ w ∈ LH, f w ∈ Complex.slitPlane := fun w hw => Or.inl (hre w hw)
  have hc' : ContinuousOn (fun w => f w ^ (s : ℂ)) LH := hc.cpow_const hsl
  have hd' : DifferentiableOn ℂ (fun w => f w ^ (s : ℂ)) {w | w.im < 0} :=
    fun w hw => (hd w hw).cpow_const (hsl w (le_of_lt (show w.im < 0 from hw)))
  have hb' : ∀ w ∈ LH, ‖f w ^ (s : ℂ)‖ ≤ C ^ s := fun w hw => by
    rw [Complex.norm_cpow_real]
    exact Real.rpow_le_rpow (norm_nonneg _) (hb w hw) hs0.le
  have hm := cau_mean hc' hd' hb'
  have hcr : Continuous fun w : ℝ => f (w : ℂ) ^ (s : ℂ) := by
    rw [← continuousOn_univ]
    exact hc'.comp (by fun_prop) (fun w _ => ofReal_mem_LH w)
  have hcn : Continuous fun w : ℝ => ‖f (w : ℂ)‖ ^ s := by
    simpa only [Complex.norm_cpow_real] using hcr.norm
  have hi1 : Integrable (fun w : ℝ => f (w : ℂ) ^ (s : ℂ)) cau :=
    Integrable.of_bound hcr.aestronglyMeasurable (C ^ s) (Eventually.of_forall fun w => hb' _ (ofReal_mem_LH w))
  have hi2 : Integrable (fun w : ℝ => ‖f (w : ℂ)‖ ^ s) cau := by
    simpa only [Complex.norm_cpow_real] using hi1.norm
  rw [le_div_iff₀ hcos]
  calc (∫ w : ℝ, ‖f (w : ℂ)‖ ^ s ∂cau) * Real.cos (Real.pi * s / 2)
      = ∫ w : ℝ, ‖f (w : ℂ)‖ ^ s * Real.cos (Real.pi * s / 2) ∂cau := (integral_mul_const _ _).symm
    _ ≤ ∫ w : ℝ, (f (w : ℂ) ^ (s : ℂ)).re ∂cau := by
        refine integral_mono (hi2.mul_const _) hi1.re fun w => ?_
        simp only [Complex.cpow_ofReal_re]
        refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (norm_nonneg _) _)
        have h1 : |(f (w : ℂ)).arg| ≤ Real.pi / 2 :=
          Complex.abs_arg_le_pi_div_two_iff.2 (hre _ (ofReal_mem_LH w)).le
        rw [← Real.cos_abs ((f (w : ℂ)).arg * s), abs_mul, abs_of_pos hs0]
        refine Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (by nlinarith) (by nlinarith)
    _ = (∫ w : ℝ, f (w : ℂ) ^ (s : ℂ) ∂cau).re := by
        simpa using (reCLM_integral hi1)
    _ ≤ ‖f (-Complex.I)‖ ^ s := by
        rw [hm, ← Complex.norm_cpow_real]; exact Complex.re_le_norm _
where
  reCLM_integral {h : ℝ → ℂ} (hi : Integrable h cau) : ∫ w, (h w).re ∂cau = (∫ w, h w ∂cau).re :=
    Complex.reCLM.integral_comp_comm hi

lemma charFun_cau_neg {k : ℝ} (hk : 0 ≤ k) : charFun cau (-k) = Real.exp (-k) := by
  have hn : ∀ w : ℂ, ‖Complex.exp (-Complex.I * k * w)‖ = Real.exp (k * w.im) := fun w => by
    rw [Complex.norm_exp]; congr 1; simp
  have := cau_mean (f := fun w => Complex.exp (-Complex.I * k * w)) (C := 1) (by fun_prop) (by fun_prop)
    (fun w hw => by
      rw [hn]; exact Real.exp_le_one_iff.2 (mul_nonpos_of_nonneg_of_nonpos hk hw))
  rw [charFun_apply_real]
  have e : -Complex.I * k * -Complex.I = ((-k : ℝ) : ℂ) := by
    push_cast; linear_combination (k : ℂ) * Complex.I_mul_I
  rw [e, ← Complex.ofReal_exp] at this
  rw [← this]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only
  congr 1
  push_cast; ring

lemma charFun_cau (t : ℝ) : charFun cau t = Real.exp (-|t|) := by
  rcases le_total t 0 with h | h
  · have := charFun_cau_neg (k := -t) (by linarith)
    rw [neg_neg] at this
    rw [this, abs_of_nonpos h, neg_neg]
  · have h1 := charFun_cau_neg h
    have h2 := charFun_neg (μ := cau) (-t)
    rw [neg_neg] at h2
    rw [h2, h1, abs_of_nonneg h, Complex.conj_ofReal]

lemma prob_map {f : ℝ → ℝ} (hf : Measurable f) : IsProbabilityMeasure (cau.map f) :=
  (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).2 inferInstance

/-- `a X + b Y` has the law of `(a + b) X`. -/
theorem cau_add {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (cau.prod cau).map (fun p : ℝ × ℝ => a * p.1 + b * p.2) = cau.map (fun x => (a + b) * x) := by
  have e1 : (cau.prod cau).map (fun p : ℝ × ℝ => a * p.1 + b * p.2) = (cau.map (a * ·)) ∗ (cau.map (b * ·)) := by
    rw [Measure.conv, Measure.map_prod_map _ _ (by fun_prop) (by fun_prop),
      Measure.map_map (by fun_prop) (by fun_prop)]
    rfl
  have : IsProbabilityMeasure (cau.map (a * ·)) := prob_map (by fun_prop)
  have : IsProbabilityMeasure (cau.map (b * ·)) := prob_map (by fun_prop)
  have : IsProbabilityMeasure (cau.map (fun x => (a + b) * x)) := prob_map (by fun_prop)
  rw [e1]
  refine Measure.ext_of_charFun (funext fun t => ?_)
  rw [charFun_conv, charFun_map_mul, charFun_map_mul, charFun_map_mul, charFun_cau, charFun_cau, charFun_cau,
    ← Complex.ofReal_mul, ← Real.exp_add]
  congr 2
  rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb, abs_of_nonneg (add_nonneg ha hb)]
  ring

/-! ### Products -/

variable {V : Type*} [Fintype V]

/-- Independent standard Cauchy variables, one for each point of `V`. -/
noncomputable def cauV (V : Type*) [Fintype V] : Measure (V → ℝ) := Measure.pi fun _ => cau

instance : IsProbabilityMeasure (cauV V) := by unfold cauV; infer_instance

theorem cauV_add (a b : V → ℝ) (ha : ∀ x, 0 ≤ a x) (hb : ∀ x, 0 ≤ b x) :
    MeasurePreserving (fun p : (V → ℝ) × (V → ℝ) => fun x => a x * p.1 x + b x * p.2 x)
      ((cauV V).prod (cauV V)) (Measure.pi fun x => cau.map (fun u => (a x + b x) * u)) := by
  have h1 := (measurePreserving_arrowProdEquivProdArrow ℝ ℝ V (fun _ => cau) (fun _ => cau)).symm
  have : ∀ x, IsProbabilityMeasure (cau.map (fun u => (a x + b x) * u)) := fun x =>
    prob_map (by fun_prop)
  have h2 := measurePreserving_pi (fun _ : V => cau.prod cau) (fun x => cau.map (fun u => (a x + b x) * u))
    (f := fun x p => a x * p.1 + b x * p.2) (fun x => ⟨by fun_prop, cau_add (ha x) (hb x)⟩)
  exact h2.comp h1

theorem cauV_scale (c : V → ℝ) : MeasurePreserving (fun X : V → ℝ => fun x => c x * X x) (cauV V)
    (Measure.pi fun x => cau.map (fun u => c x * u)) := by
  have : ∀ x, IsProbabilityMeasure (cau.map (fun u => c x * u)) := fun x =>
    prob_map (by fun_prop)
  exact measurePreserving_pi _ _ fun x => ⟨by fun_prop, rfl⟩

/-- Adding independent Cauchy noises, as an identity between integrals. -/
theorem lintegral_cauV_add (a b : V → ℝ) (ha : ∀ x, 0 ≤ a x) (hb : ∀ x, 0 ≤ b x) {F : (V → ℝ) → ENNReal}
    (hF : Measurable F) :
    ∫⁻ X, ∫⁻ Y, F (fun x => a x * X x + b x * Y x) ∂cauV V ∂cauV V = ∫⁻ X, F (fun x => (a x + b x) * X x) ∂cauV V := by
  rw [(cauV_scale (fun x => a x + b x)).lintegral_comp hF, ← (cauV_add a b ha hb).lintegral_comp hF,
    lintegral_prod _ (by fun_prop)]

end Anderson3D.Cauchy2D
