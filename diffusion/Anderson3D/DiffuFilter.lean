import Anderson3D.DiffuPl

/-!
# Diffusion, analytic part: spectral measures as kernels, and filters

* `measurable_vectorMeasure`: `(ω, ψ) ↦ μ_ψ` is measurable.
* `vectorMeasure_filter`: `μ_{F(H)v} = |F|² μ_v`.
* `filter_replace`: in the resolvent integral, `F(H)v` may be replaced by `F(E)v` up to `C √η`.
-/

namespace Anderson3D.Diffu

open MeasureTheory Set Filter Topology Anderson3D Anderson3D.Operator Anderson3D.VectorSpectral
open scoped InnerProductSpace ENNReal ComplexConjugate NNReal

noncomputable section

variable {σ : ℝ}

instance : TopologicalSpace.SeparableSpace Hilb3D := by
  have h1 : (range (siteBasis)).Countable := countable_range _
  have h2 := (h1.isSeparable.span (R := ℂ)).closure
  have h3 : closure (Submodule.span ℂ (range siteBasis) : Set Hilb3D) = univ := by
    refine eq_univ_of_forall fun ψ => ?_
    refine mem_closure_of_tendsto (hasSum_site ψ) (Eventually.of_forall fun s => ?_)
    exact Submodule.sum_mem _ fun x _ => Submodule.smul_mem _ _ (Submodule.subset_span (mem_range_self x))
  rw [h3] at h2
  exact TopologicalSpace.isSeparable_univ_iff.1 h2

instance : SecondCountableTopology Hilb3D := UniformSpace.secondCountable_of_separable Hilb3D

/-- Ramp: `1` on `(-∞, t]`, `0` on `[t + 1/(n+1), ∞)`. -/
def rmp (t : ℝ) (n : ℕ) (x : ℝ) : ℝ := max 0 (min 1 (1 - ((n : ℝ) + 1) * (x - t)))

lemma continuous_rmp (t : ℝ) (n : ℕ) : Continuous (rmp t n) := by unfold rmp; fun_prop

lemma rmp_mem (t : ℝ) (n : ℕ) (x : ℝ) : 0 ≤ rmp t n x ∧ rmp t n x ≤ 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

lemma tendsto_rmp (t x : ℝ) : Tendsto (fun n => rmp t n x) atTop (𝓝 ((Iic t).indicator (fun _ => (1 : ℝ)) x)) := by
  by_cases h : x ≤ t
  · rw [indicator_of_mem (mem_Iic.2 h)]
    refine tendsto_const_nhds.congr fun n => ?_
    have : 0 ≤ ((n : ℝ) + 1) * (t - x) := mul_nonneg (by positivity) (by linarith)
    rw [rmp, min_eq_left (by nlinarith), max_eq_right zero_le_one]
  · rw [indicator_of_notMem (by simpa using h)]
    push Not at h
    refine tendsto_const_nhds.congr' ?_
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / (x - t))
    filter_upwards [eventually_ge_atTop N] with n hn
    have h1 : 1 / (x - t) < (n : ℝ) + 1 := hN.trans_le (by have : (N : ℝ) ≤ n := by exact_mod_cast hn
                                                           linarith)
    rw [div_lt_iff₀ (by linarith)] at h1
    rw [rmp, max_eq_left ((min_le_right _ _).trans (by linarith))]

lemma cont_inner_cfcC {g : ℝ → ℂ} (hg : Continuous g) :
    Continuous fun p : Config3D × Hilb3D => ⟪p.2, cfcC g (ham3D σ p.1) p.2⟫_ℂ :=
  continuous_snd.inner (continuous_cfcC₂ hg)

lemma measurable_integral_vm {f : ℝ → ℝ} (hf : Continuous f) :
    Measurable fun p : Config3D × Hilb3D => ∫ t, f t ∂(vectorMeasure σ p.1 p.2) := by
  have h : (fun p : Config3D × Hilb3D => ∫ t, f t ∂(vectorMeasure σ p.1 p.2)) =
      fun p => (⟪p.2, cfcC (fun t => (f t : ℂ)) (ham3D σ p.1) p.2⟫_ℂ).re := by
    funext p; rw [integral_vectorMeasure σ p.1 p.2 hf, cfcC_ofReal]
  rw [h]
  exact (Complex.continuous_re.comp (cont_inner_cfcC (Complex.continuous_ofReal.comp hf))).measurable

/-- `(ω, ψ) ↦ μ_ψ` is measurable. -/
theorem measurable_vectorMeasure (σ : ℝ) :
    Measurable fun p : Config3D × Hilb3D => vectorMeasure σ p.1 p.2 := by
  refine Measurable.measure_of_isPiSystem (S := range Iic) (borel_eq_generateFrom_Iic ℝ ▸ BorelSpace.measurable_eq)
    isPiSystem_Iic ?_ ?_
  · rintro _ ⟨t, rfl⟩
    have h1 : ∀ p : Config3D × Hilb3D, Tendsto (fun n => ∫ x, rmp t n x ∂(vectorMeasure σ p.1 p.2)) atTop
        (𝓝 ((vectorMeasure σ p.1 p.2).real (Iic t))) := fun p => by
      have h2 := tendsto_integral_of_dominated_convergence (μ := vectorMeasure σ p.1 p.2) (F := fun n x => rmp t n x)
        (f := (Iic t).indicator (fun _ => (1 : ℝ))) (fun _ => 1)
        (fun n => (continuous_rmp t n).aestronglyMeasurable) (integrable_const _)
        (fun n => Eventually.of_forall fun x => by
          rw [Real.norm_of_nonneg (rmp_mem t n x).1]; exact (rmp_mem t n x).2)
        (Eventually.of_forall fun x => tendsto_rmp t x)
      rwa [integral_indicator_const _ measurableSet_Iic, smul_eq_mul, mul_one] at h2
    have h3 : Measurable fun p : Config3D × Hilb3D => (vectorMeasure σ p.1 p.2).real (Iic t) :=
      measurable_of_tendsto_metrizable (fun n => measurable_integral_vm (continuous_rmp t n)) (tendsto_pi_nhds.2 h1)
    have h4 : (fun p : Config3D × Hilb3D => vectorMeasure σ p.1 p.2 (Iic t)) =
        fun p => ENNReal.ofReal ((vectorMeasure σ p.1 p.2).real (Iic t)) := funext fun p => by simp [measureReal_def]
    rw [h4]; exact h3.ennreal_ofReal
  · simp only [vectorMeasure_univ]
    exact Measurable.ennreal_ofReal ((continuous_snd.norm.pow 2).measurable)

lemma integrable_vm {ω : Config3D} {ψ : Hilb3D} {f : ℝ → ℂ} (hf : Continuous f) :
    Integrable f (vectorMeasure σ ω ψ) := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := -(6 + |σ|)) (b := 6 + |σ|)).exists_bound_of_continuousOn hf.continuousOn
  refine Integrable.of_bound hf.aestronglyMeasurable C ?_
  have h := vectorMeasure_compl_Icc_eq_zero σ ω ψ
  filter_upwards [compl_mem_ae_iff.2 h] with t ht
  exact hC t (by simpa using ht)

/-- `μ_{F(H)v} = |F|² μ_v`. -/
theorem vectorMeasure_filter (ω : Config3D) (v : Hilb3D) {F : ℝ → ℂ} (hF : Continuous F) :
    vectorMeasure σ ω (cfcC F (ham3D σ ω) v) =
      (vectorMeasure σ ω v).withDensity fun l => ENNReal.ofReal (‖F l‖ ^ 2) := by
  have hi : Integrable (fun l => ‖F l‖ ^ 2) (vectorMeasure σ ω v) := by
    have := (integrable_vm (σ := σ) (ω := ω) (ψ := v) (f := fun l => ((‖F l‖ ^ 2 : ℝ) : ℂ)) (by fun_prop)).re
    simpa only [RCLike.re_to_complex, Complex.ofReal_re] using this
  have : IsFiniteMeasure ((vectorMeasure σ ω v).withDensity fun l => ENNReal.ofReal (‖F l‖ ^ 2)) :=
    isFiniteMeasure_withDensity_ofReal hi.2
  refine (vectorMeasure_unique σ ω _ fun f hf => ?_).symm
  have h1 : ∫ t, f t ∂((vectorMeasure σ ω v).withDensity fun l => ENNReal.ofReal (‖F l‖ ^ 2)) =
      ∫ t, ‖F t‖ ^ 2 * f t ∂(vectorMeasure σ ω v) := by
    have := integral_withDensity_eq_integral_toReal_smul (μ := vectorMeasure σ ω v)
      (f := fun l => ENNReal.ofReal (‖F l‖ ^ 2)) (by fun_prop) (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) f
    rw [this]
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    simp only [smul_eq_mul]
    rw [ENNReal.toReal_ofReal (by positivity)]
  have h2 : ⟪cfcC F (ham3D σ ω) v, cfc f (ham3D σ ω) (cfcC F (ham3D σ ω) v)⟫_ℂ =
      ∫ t, ((‖F t‖ ^ 2 * f t : ℝ) : ℂ) ∂(vectorMeasure σ ω v) := by
    have hfc : Continuous fun t : ℝ => (f t : ℂ) := Complex.continuous_ofReal.comp hf
    rw [integral_vectorMeasure_complex σ ω v (g := fun t => ((‖F t‖ ^ 2 * f t : ℝ) : ℂ)) (by fun_prop), ← cfcC_ofReal]
    have e : (fun t => ((‖F t‖ ^ 2 * f t : ℝ) : ℂ)) = fun t => star (F t) * ((f t : ℂ) * F t) := by
      funext t
      rw [mul_left_comm, Complex.star_def, mul_comm (conj _), Complex.mul_conj, Complex.normSq_eq_norm_sq]
      push_cast; ring
    rw [e]
    have h3 := cfcC_mul (T := ham3D σ ω) (g₁ := fun l => star (F l)) (g₂ := fun t => (f t : ℂ) * F t)
      hF.star.continuousOn (hfc.mul hF).continuousOn
    rw [cfcC_star, cfcC_mul hfc.continuousOn hF.continuousOn] at h3
    refine Eq.trans ?_ (congrArg (fun A : Op3D => ⟪v, A v⟫_ℂ) h3.symm)
    exact (ContinuousLinearMap.adjoint_inner_right _ _ _).symm
  rw [h1, h2, integral_complex_ofReal, Complex.ofReal_re]

/-! ### Replacing `F(H)` by `F(E)` -/

/-- Filters: Lipschitz with compact support. -/
structure Filt (F : ℝ → ℝ) : Prop where
  lip : ∃ K : ℝ≥0, LipschitzWith K F
  cpt : HasCompactSupport F

lemma Filt.cont {F : ℝ → ℝ} (h : Filt F) : Continuous F := h.lip.choose_spec.continuous
lemma Filt.contC {F : ℝ → ℝ} (h : Filt F) : Continuous fun t => (F t : ℂ) := Complex.continuous_ofReal.comp h.cont

lemma Filt.bdd {F : ℝ → ℝ} (h : Filt F) : ∃ M : ℝ, 0 ≤ M ∧ ∀ t, |F t| ≤ M := by
  obtain ⟨M, hM⟩ := h.cpt.exists_bound_of_continuous h.cont
  exact ⟨M, (norm_nonneg _).trans (hM 0), hM⟩

lemma Filt.quad {F : ℝ → ℝ} (h : Filt F) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ l E, (F l - F E) ^ 2 ≤ C * ((l - E) ^ 2 * (1 + (l - E) ^ 2)⁻¹) := by
  obtain ⟨K, hK⟩ := h.lip
  obtain ⟨M, hM0, hM⟩ := h.bdd
  refine ⟨4 * M ^ 2 + K ^ 2, by positivity, fun l E => ?_⟩
  have h1 : |F l - F E| ≤ K * |l - E| := by simpa [Real.dist_eq] using hK.dist_le_mul l E
  have h2 : |F l - F E| ≤ 2 * M := (abs_sub _ _).trans (by linarith [hM l, hM E])
  have h3 : (F l - F E) ^ 2 ≤ K ^ 2 * (l - E) ^ 2 := by
    rw [← sq_abs (F l - F E), ← sq_abs (l - E), ← mul_pow]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
  have h4 : (F l - F E) ^ 2 ≤ 4 * M ^ 2 := by
    rw [← sq_abs (F l - F E), show 4 * M ^ 2 = (2 * M) ^ 2 by ring]; exact pow_le_pow_left₀ (abs_nonneg _) h2 2
  rw [← mul_assoc, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_right h4 (sq_nonneg (l - E))]

/-- `R(E+iη)(F(H) - F(E))v`. -/
def dres (σ : ℝ) (F : ℝ → ℝ) (ω : Config3D) (v : Hilb3D) (E η : ℝ) : Hilb3D :=
  resolvent3D σ ω (E + η * Complex.I) (cfcC (fun t => (F t : ℂ)) (ham3D σ ω) v) -
    (F E : ℂ) • resolvent3D σ ω (E + η * Complex.I) v

lemma norm_dres_sq {F : ℝ → ℝ} (hF : Filt F) (ω : Config3D) (v : Hilb3D) (E : ℝ) {η : ℝ} (hη : 0 < η) :
    ‖dres σ F ω v E η‖ ^ 2 = ∫ l, (F l - F E) ^ 2 * ((l - E) ^ 2 + η ^ 2)⁻¹ ∂(vectorMeasure σ ω v) := by
  have him : 0 < ((E : ℂ) + η * Complex.I).im := by simp [hη]
  have hr := cont_res him
  have hc : Continuous fun l : ℝ => ((l : ℂ) - (E + η * Complex.I))⁻¹ * ((F l : ℂ) - (F E : ℂ)) :=
    hr.mul (hF.contC.sub continuous_const)
  have e : dres σ F ω v E η = cfcC (fun l : ℝ => ((l : ℂ) - (E + η * Complex.I))⁻¹ * ((F l : ℂ) - (F E : ℂ)))
      (ham3D σ ω) v := by
    have h1 := cfcC_mul (T := ham3D σ ω) (g₂ := fun l : ℝ => (F l : ℂ) - (F E : ℂ)) hr.continuousOn
      (hF.contC.sub continuous_const).continuousOn
    have h2 := cfcC_sub (T := ham3D σ ω) (g₁ := fun l : ℝ => (F l : ℂ)) (g₂ := fun _ => (F E : ℂ))
      hF.contC.continuousOn continuous_const.continuousOn
    rw [h1, h2, cfcC_const _ (isSelfAdjoint_ham3D σ ω), mul_sub]
    change _ = resolvent3D σ ω (E + η * Complex.I) (cfcC (fun t => (F t : ℂ)) (ham3D σ ω) v) -
      resolvent3D σ ω (E + η * Complex.I) ((F E : ℂ) • v)
    rw [map_smul]; rfl
  rw [e, norm_cfcC_sq ω hc v]
  refine integral_congr_ae (Eventually.of_forall fun l => ?_)
  simp only
  rw [norm_mul, mul_pow, norm_inv, inv_pow, ← Complex.normSq_eq_norm_sq, mul_comm, ← Complex.ofReal_sub,
    Complex.norm_real, Real.norm_eq_abs, sq_abs]
  congr 2
  rw [Complex.normSq_apply]; simp; ring

lemma lintegral_dres {F : ℝ → ℝ} (hF : Filt F) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (ω : Config3D) (v : Hilb3D) (η : ℝ), 0 < η →
    ∫⁻ E, ‖dres σ F ω v E η‖ₑ ^ 2 ≤ ENNReal.ofReal (C * ‖v‖ ^ 2) := by
  obtain ⟨C, hC, h⟩ := hF.quad
  refine ⟨C * Real.pi, by positivity, fun ω v η hη => ?_⟩
  have hF' := hF.cont
  have hcont : Continuous fun q : ℝ × ℝ => (F q.2 - F q.1) ^ 2 * ((q.2 - q.1) ^ 2 + η ^ 2)⁻¹ :=
    Continuous.mul (by fun_prop) (Continuous.inv₀ (by fun_prop) fun q => by positivity)
  have hb : ∀ E l, (F l - F E) ^ 2 * ((l - E) ^ 2 + η ^ 2)⁻¹ ≤ C * (1 + (l - E) ^ 2)⁻¹ := fun E l => by
    rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]
    refine (h l E).trans ?_
    rw [mul_assoc, mul_comm ((l - E) ^ 2)]
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)) hC
  have e : ∀ E, ‖dres σ F ω v E η‖ₑ ^ 2 =
      ∫⁻ l, ENNReal.ofReal ((F l - F E) ^ 2 * ((l - E) ^ 2 + η ^ 2)⁻¹) ∂(vectorMeasure σ ω v) := fun E => by
    rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), norm_dres_sq hF ω v E hη,
      ofReal_integral_eq_lintegral_ofReal]
    · refine Integrable.of_bound (Continuous.aestronglyMeasurable (hcont.comp (Continuous.prodMk_right E))) C
        (Eventually.of_forall fun l => ?_)
      rw [Real.norm_of_nonneg (by positivity)]
      refine (hb E l).trans (mul_le_of_le_one_right hC (inv_le_one_of_one_le₀ (by nlinarith [sq_nonneg (l - E)])))
    · exact Eventually.of_forall fun l => by positivity
  rw [lintegral_congr e, lintegral_lintegral_swap hcont.measurable.ennreal_ofReal.aemeasurable]
  have h2 : ∀ l, ∫⁻ E, ENNReal.ofReal ((F l - F E) ^ 2 * ((l - E) ^ 2 + η ^ 2)⁻¹) ≤ ENNReal.ofReal (C * Real.pi) := by
    intro l
    refine (lintegral_mono fun E => ENNReal.ofReal_le_ofReal (hb E l)).trans ?_
    have h3 : ∀ E : ℝ, C * (1 + (l - E) ^ 2)⁻¹ = (fun x : ℝ => C * (1 + x ^ 2)⁻¹) (l - E) := fun _ => rfl
    rw [lintegral_congr fun E => congrArg ENNReal.ofReal (h3 E),
      lintegral_sub_left_eq_self (fun x : ℝ => ENNReal.ofReal (C * (1 + x ^ 2)⁻¹)) l,
      ← ofReal_integral_eq_lintegral_ofReal (integrable_inv_one_add_sq.const_mul C)
        (Eventually.of_forall fun x => by positivity), integral_const_mul, integral_univ_inv_one_add_sq]
  refine (lintegral_mono h2).trans ?_
  rw [lintegral_const, vectorMeasure_univ, ← ENNReal.ofReal_mul (by positivity)]

lemma phase_diff_le (p : Fin 3 → ℝ) (A B : Hilb3D) {δ : ℝ} (hδ : 0 < δ) :
    δ ^ 2 * ‖⟪A, phase p A⟫_ℂ - ⟪B, phase p B⟫_ℂ‖ ≤ δ * (‖A - B‖ ^ 2 + δ ^ 2 * (‖A‖ ^ 2 + ‖B‖ ^ 2)) := by
  have h1 : ⟪A, phase p A⟫_ℂ - ⟪B, phase p B⟫_ℂ = ⟪A - B, phase p A⟫_ℂ + ⟪B, phase p (A - B)⟫_ℂ := by
    rw [map_sub, inner_sub_left, inner_sub_right]; ring
  have h2 : ‖⟪A, phase p A⟫_ℂ - ⟪B, phase p B⟫_ℂ‖ ≤ ‖A - B‖ * (‖A‖ + ‖B‖) := by
    rw [h1]
    refine (norm_add_le _ _).trans ?_
    have h3 := norm_inner_le_norm (𝕜 := ℂ) (A - B) (phase p A)
    have h4 := norm_inner_le_norm (𝕜 := ℂ) B (phase p (A - B))
    rw [norm_phase_apply] at h3 h4
    nlinarith
  have h5 : δ * (‖A - B‖ * (‖A‖ + ‖B‖)) ≤ ‖A - B‖ ^ 2 + δ ^ 2 * (‖A‖ ^ 2 + ‖B‖ ^ 2) := by
    nlinarith [sq_nonneg (‖A - B‖ - δ * ‖A‖), sq_nonneg (‖A - B‖ - δ * ‖B‖)]
  calc _ ≤ δ ^ 2 * (‖A - B‖ * (‖A‖ + ‖B‖)) := mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = δ * (δ * (‖A - B‖ * (‖A‖ + ‖B‖))) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h5 hδ.le

lemma cont_resPhase (ω : Config3D) (φ : Hilb3D) (p : Fin 3 → ℝ) {η : ℝ} (hη : 0 < η) :
    Continuous fun E => resPhase σ ω φ p E η :=
  (cont_resolvent_E ω φ hη).inner ((phase p).continuous.comp (cont_resolvent_E ω φ hη))

lemma norm_resPhase_le (ω : Config3D) (φ : Hilb3D) (p : Fin 3 → ℝ) (E η : ℝ) :
    ‖resPhase σ ω φ p E η‖ ≤ ‖resolvent3D σ ω (E + η * Complex.I) φ‖ ^ 2 := by
  refine (norm_inner_le_norm _ _).trans ?_
  rw [norm_phase_apply, sq]

lemma integrable_res_sq (ω : Config3D) (φ : Hilb3D) {η : ℝ} (hη : 0 < η) :
    Integrable (fun E : ℝ => ‖resolvent3D σ ω (E + η * Complex.I) φ‖ ^ 2) ∧
      ∫ E : ℝ, ‖resolvent3D σ ω (E + η * Complex.I) φ‖ ^ 2 = Real.pi / η * ‖φ‖ ^ 2 := by
  have hm : AEStronglyMeasurable (fun E : ℝ => ‖resolvent3D σ ω (E + η * Complex.I) φ‖ ^ 2) volume :=
    ((cont_resolvent_E ω φ hη).norm.pow 2).aestronglyMeasurable
  have h := lintegral_res (σ := σ) ω φ hη
  have e : ∀ E : ℝ, ENNReal.ofReal (‖resolvent3D σ ω (E + η * Complex.I) φ‖ ^ 2) =
      ‖resolvent3D σ ω (E + η * Complex.I) φ‖ₑ ^ 2 := fun E => by
    rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  have h2 : ENNReal.ofReal (Real.pi / η) * ‖φ‖ₑ ^ 2 = ENNReal.ofReal (Real.pi / η * ‖φ‖ ^ 2) := by
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  constructor
  · refine ⟨hm, (hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun E => by positivity)).2 ?_⟩
    simp only [e]; rw [h, h2]; exact ENNReal.ofReal_lt_top
  · rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun E => by positivity) hm]
    simp only [e]; rw [h, h2, ENNReal.toReal_ofReal (by positivity)]

lemma integrable_resPhase (ω : Config3D) (φ : Hilb3D) (p : Fin 3 → ℝ) {η : ℝ} (hη : 0 < η) :
    Integrable fun E => resPhase σ ω φ p E η :=
  (integrable_res_sq ω φ hη).1.mono' (cont_resPhase ω φ p hη).aestronglyMeasurable
    (Eventually.of_forall fun E => norm_resPhase_le ω φ p E η)

lemma norm_filter_le {F : ℝ → ℝ} (hF : Filt F) : ∃ M : ℝ, 0 ≤ M ∧ (∀ t, |F t| ≤ M) ∧
    ∀ (ω : Config3D) (v : Hilb3D), ‖cfcC (fun t => (F t : ℂ)) (ham3D σ ω) v‖ ≤ M * ‖v‖ := by
  obtain ⟨M, h0, h⟩ := hF.bdd
  refine ⟨M, h0, h, fun ω v => (ContinuousLinearMap.le_opNorm _ _).trans ?_⟩
  refine mul_le_mul_of_nonneg_right (norm_cfcC_le hF.contC.continuousOn h0 fun t _ => ?_) (norm_nonneg _)
  rw [Complex.norm_real]; exact h t

/-- In the resolvent integral, `F(H)v` may be replaced by `F(E)v`. -/
theorem filter_replace {F : ℝ → ℝ} (hF : Filt F) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (ω : Config3D) (v : Hilb3D) (p : Fin 3 → ℝ) (η : ℝ), 0 < η →
      ‖(η : ℂ) * (∫ E, resPhase σ ω (cfcC (fun t => (F t : ℂ)) (ham3D σ ω) v) p E η) -
        ∫ E, ((F E ^ 2 : ℝ) : ℂ) * ((η : ℂ) * resPhase σ ω v p E η)‖ ≤ C * ‖v‖ ^ 2 * √η := by
  obtain ⟨C, hC, h1⟩ := lintegral_dres (σ := σ) hF
  obtain ⟨M, hM0, hM, hMv⟩ := norm_filter_le (σ := σ) hF
  refine ⟨C + 2 * Real.pi * M ^ 2, by positivity, fun ω v p η hη => ?_⟩
  set φ := cfcC (fun t => (F t : ℂ)) (ham3D σ ω) v with hφ
  have hs : 0 < √η := Real.sqrt_pos.2 hη
  have hss : √η ^ 2 = η := Real.sq_sqrt hη.le
  have hFb : ∀ E, F E ^ 2 ≤ M ^ 2 := fun E => by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hM E) 2
  -- pointwise bound
  have hp : ∀ E, ‖(η : ℂ) * resPhase σ ω φ p E η - ((F E ^ 2 : ℝ) : ℂ) * ((η : ℂ) * resPhase σ ω v p E η)‖ ≤
      √η * (‖dres σ F ω v E η‖ ^ 2 + η * (‖resolvent3D σ ω (E + η * Complex.I) φ‖ ^ 2 +
        M ^ 2 * ‖resolvent3D σ ω (E + η * Complex.I) v‖ ^ 2)) := fun E => by
    have h2 := phase_diff_le p (resolvent3D σ ω (E + η * Complex.I) φ)
      ((F E : ℂ) • resolvent3D σ ω (E + η * Complex.I) v) hs
    rw [hss] at h2
    have h3 : ⟪(F E : ℂ) • resolvent3D σ ω (E + η * Complex.I) v,
        phase p ((F E : ℂ) • resolvent3D σ ω (E + η * Complex.I) v)⟫_ℂ =
        ((F E ^ 2 : ℝ) : ℂ) * resPhase σ ω v p E η := by
      rw [map_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal, resPhase]; push_cast; ring
    rw [h3] at h2
    have h4 : ‖(F E : ℂ) • resolvent3D σ ω (E + η * Complex.I) v‖ ^ 2 ≤
        M ^ 2 * ‖resolvent3D σ ω (E + η * Complex.I) v‖ ^ 2 := by
      rw [norm_smul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      exact mul_le_mul_of_nonneg_right (hFb E) (by positivity)
    calc _ = η * ‖resPhase σ ω φ p E η - ((F E ^ 2 : ℝ) : ℂ) * resPhase σ ω v p E η‖ := by
          rw [mul_left_comm, ← mul_sub, norm_mul, Complex.norm_real, Real.norm_of_nonneg hη.le]
      _ ≤ _ := h2
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_left (add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ hη.le)) hs.le
          exact add_le_add le_rfl h4
  -- integrability
  have hdm : AEStronglyMeasurable (fun E => ‖dres σ F ω v E η‖ ^ 2) volume :=
    (((cont_resolvent_E ω φ hη).sub (hF.contC.smul (cont_resolvent_E ω v hη))).norm.pow 2).aestronglyMeasurable
  have hde : ∀ E, ENNReal.ofReal (‖dres σ F ω v E η‖ ^ 2) = ‖dres σ F ω v E η‖ₑ ^ 2 := fun E => by
    rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  have hdi : Integrable fun E => ‖dres σ F ω v E η‖ ^ 2 := by
    refine ⟨hdm, (hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun E => by positivity)).2 ?_⟩
    simp only [hde]; exact (h1 ω v η hη).trans_lt ENNReal.ofReal_lt_top
  have hdb : ∫ E, ‖dres σ F ω v E η‖ ^ 2 ≤ C * ‖v‖ ^ 2 := by
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun E => by positivity) hdm]
    simp only [hde]
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) (h1 ω v η hη)
  obtain ⟨hi1, he1⟩ := integrable_res_sq (σ := σ) ω φ hη
  obtain ⟨hi2, he2⟩ := integrable_res_sq (σ := σ) ω v hη
  have hI1 : Integrable fun E => (η : ℂ) * resPhase σ ω φ p E η := (integrable_resPhase ω φ p hη).const_mul _
  have hI2 : Integrable fun E => ((F E ^ 2 : ℝ) : ℂ) * ((η : ℂ) * resPhase σ ω v p E η) := by
    refine ((integrable_resPhase (σ := σ) ω v p hη).const_mul (η : ℂ)).bdd_mul (c := M ^ 2)
      (Continuous.aestronglyMeasurable (by have := hF.cont; fun_prop)) (Eventually.of_forall fun E => ?_)
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]; exact hFb E
  rw [← integral_const_mul, ← integral_sub hI1 hI2]
  refine (norm_integral_le_of_norm_le ((hdi.add ((hi1.add (hi2.const_mul (M ^ 2))).const_mul η)).const_mul √η)
    (Eventually.of_forall hp)).trans ?_
  have hsum : ∫ E, √η * (‖dres σ F ω v E η‖ ^ 2 + η * (‖resolvent3D σ ω (E + η * Complex.I) φ‖ ^ 2 +
      M ^ 2 * ‖resolvent3D σ ω (E + η * Complex.I) v‖ ^ 2)) =
      √η * ((∫ E, ‖dres σ F ω v E η‖ ^ 2) + η * (Real.pi / η * ‖φ‖ ^ 2 + M ^ 2 * (Real.pi / η * ‖v‖ ^ 2))) := by
    rw [integral_const_mul]
    congr 1
    have a1 : ∫ E : ℝ, (‖dres σ F ω v E η‖ ^ 2 + η * (‖resolvent3D σ ω (E + η * Complex.I) φ‖ ^ 2 +
      M ^ 2 * ‖resolvent3D σ ω (E + η * Complex.I) v‖ ^ 2)) = (∫ E, ‖dres σ F ω v E η‖ ^ 2) +
        ∫ E : ℝ, η * (‖resolvent3D σ ω (E + η * Complex.I) φ‖ ^ 2 +
          M ^ 2 * ‖resolvent3D σ ω (E + η * Complex.I) v‖ ^ 2) :=
      integral_add hdi ((hi1.add (hi2.const_mul (M ^ 2))).const_mul η)
    have a2 : ∫ E : ℝ, (‖resolvent3D σ ω (E + η * Complex.I) φ‖ ^ 2 +
          M ^ 2 * ‖resolvent3D σ ω (E + η * Complex.I) v‖ ^ 2) =
        (∫ E : ℝ, ‖resolvent3D σ ω (E + η * Complex.I) φ‖ ^ 2) +
          ∫ E : ℝ, M ^ 2 * ‖resolvent3D σ ω (E + η * Complex.I) v‖ ^ 2 := integral_add hi1 (hi2.const_mul _)
    rw [a1, integral_const_mul, a2, integral_const_mul, he1, he2]
  refine hsum.le.trans ?_
  have hφ2 : ‖φ‖ ^ 2 ≤ M ^ 2 * ‖v‖ ^ 2 := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (hMv ω v) 2
  have e3 : η * (Real.pi / η * ‖φ‖ ^ 2 + M ^ 2 * (Real.pi / η * ‖v‖ ^ 2)) =
      Real.pi * ‖φ‖ ^ 2 + Real.pi * (M ^ 2 * ‖v‖ ^ 2) := by field_simp
  rw [e3, mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ hs.le
  nlinarith [mul_le_mul_of_nonneg_left hφ2 Real.pi_pos.le]

end

end Anderson3D.Diffu
