import Anderson3D.DiffuProfMass
import Mathlib.MeasureTheory.Function.ContinuousMapDense

/-!
# Diffusion, analytic part: limits of the Poisson masses against bounded measurable functions

`mass_limit`: for bounded measurable `f` on a compact part of the window,
`𝔼 |∫ f(E) η ‖R(E + iη)φ‖² dE - π ∫ f dμ_φ| → 0`.
-/

namespace Anderson3D.Diffu

open MeasureTheory Set Filter Topology Anderson3D Anderson3D.Operator Anderson3D.VectorSpectral ProbabilityTheory
open scoped InnerProductSpace ENNReal ComplexConjugate NNReal

noncomputable section

variable {σ u v : ℝ}

/-- Normalized mass of a column. -/
def msc (σ : ℝ) (φ : Hilb3D) (η : ℝ) (ω : Config3D) (E : ℝ) : ℝ := η * ‖resolvent3D σ ω (E + η * Complex.I) φ‖ ^ 2

lemma ms_nonneg (φ : Hilb3D) {η : ℝ} (hη : 0 < η) (ω : Config3D) (E : ℝ) : 0 ≤ msc σ φ η ω E := by unfold msc; positivity

lemma cont_res2 (φ : Hilb3D) {η : ℝ} (hη : 0 < η) :
    Continuous fun q : Config3D × ℝ => resolvent3D σ q.1 (q.2 + η * Complex.I) φ := by
  have h2 : Continuous fun q : Config3D × ℝ => (q.2, q.1, φ) := by fun_prop
  have h := Continuous.comp (cont_resolvent (σ := σ) hη) h2
  simp only [Function.comp_def] at h
  exact h

lemma cont_ms (φ : Hilb3D) {η : ℝ} (hη : 0 < η) : Continuous fun q : Config3D × ℝ => msc σ φ η q.1 q.2 :=
  continuous_const.mul ((cont_res2 φ hη).norm.pow 2)

lemma ms_cauchy (φ : Hilb3D) {η : ℝ} (hη : 0 < η) (ω : Config3D) (E : ℝ) :
    msc σ φ η ω E = (Bdry.cauchyT (vectorMeasure σ ω φ) (E + η * Complex.I)).im := by
  have hz : 0 < ((E : ℂ) + η * Complex.I).im := by simpa using hη
  have h2 : (Bdry.cauchyT (vectorMeasure σ ω φ) (E + η * Complex.I)).im =
      ∫ l : ℝ, η / ((l - E) ^ 2 + η ^ 2) ∂(vectorMeasure σ ω φ) := by
    rw [Bdry.cauchyT]
    refine (Complex.imCLM.integral_comp_comm (Bdry.integrable_inv hz)).symm.trans ?_
    exact integral_congr_ae (Eventually.of_forall fun l => Bdry.im_inv l E η)
  have hm : Measurable fun l : ℝ => η / ((l - E) ^ 2 + η ^ 2) :=
    (Continuous.div (by fun_prop) (by fun_prop) fun p => by positivity).measurable
  rw [h2, integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun l => by positivity) hm.aestronglyMeasurable]
  have h3 := mass_lint (σ := σ) ω φ E hη
  unfold pk at h3
  rw [← h3, ENNReal.toReal_ofReal (by positivity), msc]

lemma lint_ms (φ : Hilb3D) {η : ℝ} (hη : 0 < η) (ω : Config3D) :
    ∫⁻ E, ENNReal.ofReal (msc σ φ η ω E) = ENNReal.ofReal (Real.pi * ‖φ‖ ^ 2) := by
  have h := lintegral_res (σ := σ) ω φ hη
  simp only [msc, ENNReal.ofReal_mul hη.le, ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  rw [lintegral_const_mul _ (((cont_resolvent_E ω φ hη).enorm.measurable).pow_const 2), h, ← mul_assoc, ← ENNReal.ofReal_mul hη.le,
    ENNReal.ofReal_mul Real.pi_pos.le, ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  congr 2; field_simp

lemma integrable_ms (φ : Hilb3D) {η : ℝ} (hη : 0 < η) (ω : Config3D) : Integrable (msc σ φ η ω) :=
  (integrable_res_sq ω φ hη).1.const_mul η

/-- Integrals against the masses, in mean. -/
lemma mean_ms_le (φ : Hilb3D) {η : ℝ} (hη : 0 < η) {g : ℝ → ℝ} (hg : Measurable g) :
    ∫⁻ ω, ‖∫ E, g E * msc σ φ η ω E‖ₑ ∂bernoulliMeasure3D ≤ ∫⁻ E, ‖g E‖ₑ * mb σ φ η E := by
  have h1 : ∀ ω, ‖∫ E, g E * msc σ φ η ω E‖ₑ ≤ ∫⁻ E, ‖g E‖ₑ * ENNReal.ofReal (msc σ φ η ω E) := fun ω => by
    refine (enorm_integral_le_lintegral_enorm _).trans (le_of_eq (lintegral_congr fun E => ?_))
    rw [enorm_mul, Real.enorm_of_nonneg (ms_nonneg φ hη ω E)]
  have hm : Measurable fun q : Config3D × ℝ => ENNReal.ofReal (msc σ φ η q.1 q.2) := (cont_ms φ hη).measurable.ennreal_ofReal
  refine (lintegral_mono h1).trans (le_of_eq ?_)
  rw [lintegral_lintegral_swap ((hg.enorm.comp measurable_snd).mul hm).aemeasurable]
  refine lintegral_congr fun E => ?_
  rw [lintegral_const_mul]
  · rfl
  · have h := Measurable.comp hm (measurable_id.prodMk (measurable_const (a := E)))
    simp only [Function.comp_def] at h
    exact h

lemma mean_vm_le (φ : Hilb3D) {g : ℝ → ℝ} (hg : Measurable g) :
    ∫⁻ ω, ‖∫ l, g l ∂(vectorMeasure σ ω φ)‖ₑ ∂bernoulliMeasure3D ≤ ∫⁻ l, ‖g l‖ₑ ∂(nuB σ φ) := by
  rw [nuB_lint φ hg.enorm]
  exact lintegral_mono fun ω => enorm_integral_le_lintegral_enorm _

/-- The limit for continuous functions. -/
lemma mass_limit_cont (φ : Hilb3D) {g : ℝ → ℝ} (hg : Continuous g) (hgc : HasCompactSupport g) :
    Tendsto (fun η : ℝ => ∫⁻ ω, ‖(∫ E, g E * msc σ φ η ω E) - Real.pi * ∫ l, g l ∂(vectorMeasure σ ω φ)‖ₑ ∂bernoulliMeasure3D)
      (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨M, hM⟩ := hgc.exists_bound_of_continuous hg
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have hmv : Measurable fun ω => ∫ l, g l ∂(vectorMeasure σ ω φ) := by
    have h := Measurable.comp (measurable_integral_vm (σ := σ) hg) (measurable_id.prodMk (measurable_const (a := φ)))
    simp only [Function.comp_def] at h
    exact h
  have h0 : Tendsto (fun η : ℝ => ∫⁻ ω, ‖(∫ E, g E * msc σ φ η ω E) - Real.pi * ∫ l, g l ∂(vectorMeasure σ ω φ)‖ₑ ∂bernoulliMeasure3D)
      (𝓝[>] 0) (𝓝 (∫⁻ _, 0 ∂bernoulliMeasure3D)) := by
    refine tendsto_lintegral_filter_of_dominated_convergence (fun _ => ENNReal.ofReal (2 * (M * (Real.pi * ‖φ‖ ^ 2)))) ?_ ?_ ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with η hη
      have h1 : StronglyMeasurable fun ω => ∫ E, g E * msc σ φ η ω E :=
        ((hg.comp continuous_snd).mul (cont_ms φ hη)).stronglyMeasurable.integral_prod_right'
      exact (h1.measurable.sub (hmv.const_mul _)).enorm
    · filter_upwards [self_mem_nhdsWithin] with η hη
      refine Eventually.of_forall fun ω => ?_
      rw [← ofReal_norm]
      refine ENNReal.ofReal_le_ofReal ((norm_sub_le _ _).trans ?_)
      have e : ∫ E, msc σ φ η ω E = Real.pi * ‖φ‖ ^ 2 := by
        simp only [msc]
        rw [integral_const_mul, (integrable_res_sq ω φ hη).2]
        have : (η : ℝ) ≠ 0 := (show (0 : ℝ) < η from hη).ne'
        field_simp
      have h1 : ‖∫ E, g E * msc σ φ η ω E‖ ≤ M * (Real.pi * ‖φ‖ ^ 2) := by
        rw [← e, ← integral_const_mul]
        refine norm_integral_le_of_norm_le ((integrable_ms φ hη ω).const_mul M) (Eventually.of_forall fun E => ?_)
        rw [norm_mul, Real.norm_of_nonneg (ms_nonneg φ hη ω E)]
        exact mul_le_mul_of_nonneg_right (hM E) (ms_nonneg φ hη ω E)
      have h2 : ‖∫ l, g l ∂(vectorMeasure σ ω φ)‖ ≤ M * ‖φ‖ ^ 2 := by
        refine (norm_integral_le_of_norm_le_const (Eventually.of_forall hM)).trans (le_of_eq ?_)
        rw [measureReal_def, vectorMeasure_univ, ENNReal.toReal_ofReal (by positivity)]
      rw [norm_mul, Real.norm_of_nonneg Real.pi_pos.le]
      have := mul_le_mul_of_nonneg_left h2 Real.pi_pos.le
      linarith
    · rw [lintegral_const, measure_univ, mul_one]; exact ENNReal.ofReal_ne_top
    · refine Eventually.of_forall fun ω => ?_
      have h1 := (Bdry.poisson_test (μ := vectorMeasure σ ω φ) hg hgc).sub_const (Real.pi * ∫ l, g l ∂(vectorMeasure σ ω φ))
      rw [sub_self] at h1
      have h2 := h1.enorm
      rw [enorm_zero] at h2
      refine h2.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with η hη
      simp only [ms_cauchy φ hη]
  rwa [lintegral_zero] at h0

/-- **Limit of the masses against a bounded measurable function.** -/
theorem mass_limit (h : ACw σ u v) (φ : Hilb3D) {K : Set ℝ} (hK : IsCompact K) (hKW : K ⊆ Ioo u v) {f : ℝ → ℝ}
    (hf : Measurable f) {M : ℝ} (hM0 : 0 ≤ M) (hM : ∀ x, |f x| ≤ M) (hfK : ∀ x, x ∉ K → f x = 0) :
    Tendsto (fun η : ℝ => ∫⁻ ω, ‖(∫ E, f E * msc σ φ η ω E) - Real.pi * ∫ l, f l ∂(vectorMeasure σ ω φ)‖ₑ ∂bernoulliMeasure3D)
      (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨K', hK', hKK', hK'W⟩ := exists_compact_between hK isOpen_Ioo hKW
  obtain ⟨χ, hχ1, hχ0, -, hχ⟩ := exists_continuous_one_zero_of_isCompact hK (isOpen_interior (s := K')).isClosed_compl
    (disjoint_compl_right_iff_subset.2 hKK')
  have hfi : Integrable f := by
    have h1 : IntegrableOn f K := Measure.integrableOn_of_bounded hK.measure_lt_top.ne hf.aestronglyMeasurable (Eventually.of_forall hM)
    exact h1.integrable_of_forall_notMem_eq_zero hfK
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  set π' : ℝ≥0∞ := ENNReal.ofReal Real.pi
  have hπ0 : π' ≠ 0 := (ENNReal.ofReal_pos.2 Real.pi_pos).ne'
  have hπt : π' ≠ ⊤ := ENNReal.ofReal_ne_top
  have hε3 : 0 < ε / 3 := ENNReal.div_pos hε.ne' (by norm_num)
  have hε4 : 0 < min (ε / 3) (ε / 3 / π') := lt_min hε3 (ENNReal.div_pos hε3.ne' hπt)
  obtain ⟨δ, hδ, hui⟩ := ui h φ hK' hK'W (2 * M).toNNReal hε4
  obtain ⟨g, -, hg1, hg2, -⟩ := hfi.exists_hasCompactSupport_lintegral_sub_le hδ.ne'
  set g' : ℝ → ℝ := fun x => χ x * max (-M) (min M (g x)) with hg'
  have hg'c : Continuous g' := by fun_prop
  have hcl : ∀ x, |max (-M) (min M (g x))| ≤ M := fun x =>
    abs_le.2 ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  have hg'M : ∀ x, |g' x| ≤ M := fun x => by
    rw [hg', abs_mul, abs_of_nonneg (hχ x).1]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hχ x).2).trans (hcl x)
  have hg'0 : ∀ x, x ∉ K' → g' x = 0 := fun x hx => by
    have : χ x = 0 := hχ0 fun hc => hx (interior_subset hc)
    rw [hg']; simp [this]
  have hg'K : HasCompactSupport g' := HasCompactSupport.intro hK' hg'0
  have hle : ∀ x, |f x - g' x| ≤ |f x - g x| := fun x => by
    by_cases hx : x ∈ K
    · have e : χ x = 1 := hχ1 hx
      have h1 := abs_le.1 (hM x)
      rw [hg']; simp only [e, one_mul]
      rcases le_total (g x) (-M) with h2 | h2
      · rw [min_eq_right (by linarith), max_eq_left h2, abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith
      · rcases le_total (g x) M with h3 | h3
        · rw [min_eq_right h3, max_eq_right h2]
        · rw [min_eq_left h3, max_eq_right (by linarith), abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith
    · rw [hfK x hx, zero_sub, zero_sub, abs_neg, abs_neg, hg', abs_mul, abs_of_nonneg (hχ x).1]
      refine (mul_le_of_le_one_left (abs_nonneg _) (hχ x).2).trans ?_
      rw [abs_le]
      constructor
      · exact le_max_of_le_right (le_min ((neg_nonpos.2 (abs_nonneg _)).trans hM0) (neg_abs_le _))
      · exact max_le (by linarith [abs_nonneg (g x)]) ((min_le_right _ _).trans (le_abs_self _))
  have hdm : Measurable fun x => f x - g' x := hf.sub hg'c.measurable
  have hu := hui (fun x => ‖f x - g' x‖ₑ) hdm.enorm (fun x => by
      rw [Real.enorm_eq_ofReal_abs, ENNReal.ofReal]
      refine ENNReal.coe_le_coe.2 (Real.toNNReal_le_toNNReal ?_)
      exact (abs_sub _ _).trans (by linarith [hM x, hg'M x]))
    (fun x hx => by rw [hfK x fun hc => hx (interior_subset (hKK' hc)), hg'0 x hx, sub_zero, enorm_zero])
    (le_trans (lintegral_mono fun x => by
      rw [Real.enorm_eq_ofReal_abs, Real.enorm_eq_ofReal_abs]; exact ENNReal.ofReal_le_ofReal (hle x)) hg1)
  have hc := (ENNReal.tendsto_nhds_zero.1 (mass_limit_cont (σ := σ) φ hg'c hg'K)) (ε / 3) hε3
  filter_upwards [hc, self_mem_nhdsWithin, Ioc_mem_nhdsGT one_pos] with η h1 hη hη1
  have hη0 : 0 < η := hη
  have him : ∀ ω, ∀ q : ℝ → ℝ, Measurable q → (∀ x, |q x| ≤ M) → Integrable fun E => q E * msc σ φ η ω E := fun ω q hq hb =>
    (integrable_ms φ hη0 ω).bdd_mul hq.aestronglyMeasurable (Eventually.of_forall hb)
  have hiv : ∀ ω, ∀ q : ℝ → ℝ, Measurable q → (∀ x, |q x| ≤ M) → Integrable q (vectorMeasure σ ω φ) := fun ω q hq hb =>
    Integrable.of_bound hq.aestronglyMeasurable M (Eventually.of_forall hb)
  have hp : ∀ ω, ‖(∫ E, f E * msc σ φ η ω E) - Real.pi * ∫ l, f l ∂(vectorMeasure σ ω φ)‖ₑ ≤
      ‖∫ E, (f E - g' E) * msc σ φ η ω E‖ₑ + (‖(∫ E, g' E * msc σ φ η ω E) - Real.pi * ∫ l, g' l ∂(vectorMeasure σ ω φ)‖ₑ +
        π' * ‖∫ l, (f l - g' l) ∂(vectorMeasure σ ω φ)‖ₑ) := fun ω => by
    have e1 : ∫ E, (f E - g' E) * msc σ φ η ω E = (∫ E, f E * msc σ φ η ω E) - ∫ E, g' E * msc σ φ η ω E := by
      rw [← integral_sub (him ω f hf hM) (him ω g' hg'c.measurable hg'M)]
      exact integral_congr_ae (Eventually.of_forall fun E => sub_mul _ _ _)
    have e2 := integral_sub (hiv ω f hf hM) (hiv ω g' hg'c.measurable hg'M)
    have e3 : (∫ E, f E * msc σ φ η ω E) - Real.pi * ∫ l, f l ∂(vectorMeasure σ ω φ) =
        (∫ E, (f E - g' E) * msc σ φ η ω E) + (((∫ E, g' E * msc σ φ η ω E) - Real.pi * ∫ l, g' l ∂(vectorMeasure σ ω φ)) +
          -(Real.pi * ∫ l, (f l - g' l) ∂(vectorMeasure σ ω φ))) := by
      rw [e1, e2]; ring
    have e4 : π' = ‖Real.pi‖ₑ := (Real.enorm_of_nonneg Real.pi_pos.le).symm
    rw [e3, e4, ← enorm_mul, ← enorm_neg (Real.pi * ∫ l, (f l - g' l) ∂(vectorMeasure σ ω φ))]
    exact (enorm_add_le _ _).trans (add_le_add le_rfl (enorm_add_le _ _))
  have hm1 : Measurable fun ω => ‖∫ E, (f E - g' E) * msc σ φ η ω E‖ₑ :=
    ((hdm.comp measurable_snd).mul (cont_ms φ hη0).measurable).stronglyMeasurable.integral_prod_right'.measurable.enorm
  have hm2 : Measurable fun ω => ‖(∫ E, g' E * msc σ φ η ω E) - Real.pi * ∫ l, g' l ∂(vectorMeasure σ ω φ)‖ₑ := by
    have h1 : StronglyMeasurable fun ω => ∫ E, g' E * msc σ φ η ω E :=
      ((hg'c.comp continuous_snd).mul (cont_ms φ hη0)).stronglyMeasurable.integral_prod_right'
    have h := Measurable.comp (measurable_integral_vm (σ := σ) hg'c) (measurable_id.prodMk (measurable_const (a := φ)))
    simp only [Function.comp_def] at h
    exact (h1.measurable.sub (h.const_mul _)).enorm
  refine (lintegral_mono hp).trans ?_
  rw [lintegral_add_left hm1, lintegral_add_left hm2, lintegral_const_mul' _ _ hπt]
  have b1 := (mean_ms_le (σ := σ) φ hη0 hdm).trans (hu.1 η hη0 hη1.2)
  have b2 : π' * ∫⁻ ω, ‖∫ l, (f l - g' l) ∂(vectorMeasure σ ω φ)‖ₑ ∂bernoulliMeasure3D ≤ ε / 3 := by
    refine (mul_le_mul_right ((mean_vm_le (σ := σ) φ hdm).trans (hu.2.trans (min_le_right _ _))) _).trans ?_
    exact ENNReal.mul_div_le
  calc _ ≤ ε / 3 + (ε / 3 + ε / 3) := add_le_add (b1.trans (min_le_left _ _)) (add_le_add h1 b2)
    _ = ε := by rw [← add_assoc]; exact ENNReal.add_thirds ε

end

end Anderson3D.Diffu
