import Anderson3D.DiffuLimit
import Anderson3D.DiffuLevy
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Probability.Kernel.Composition.Prod

/-!
# Diffusion, analytic part: general packets

* `posInt σ ω ψ T Φ = ∑ₓ |(e^{-iTH}ψ)(x)|² Φ(x/√T)`: the position law at time `T`, tested with `Φ`.
* `limInt σ D ω ψ Φ = ∫ (∫ Φ(√(2D(E)) z) dγ(z)) dμ_ψ(E)`: the mixture of centered Gaussian laws.
* `packet_limit`: the weak Abel profile on `(a,b)` gives convergence in probability of the first to the second, for
  every measurable random packet in the range of the spectral projection of `(a,b)` and every bounded continuous `Φ`.
-/

namespace Anderson3D.Diffu

open MeasureTheory Set Filter Topology Anderson3D Anderson3D.Operator Anderson3D.VectorSpectral ProbabilityTheory
open scoped InnerProductSpace ENNReal ComplexConjugate NNReal

noncomputable section

attribute [local irreducible] filt vectorMeasure evol timePhase

variable {σ : ℝ}

/-- Scaled position. -/
def spos (T : ℝ) (x : Site3D) : R3 := fun i => (√T)⁻¹ * (x i : ℝ)

/-- Position law at time `T`, tested with `Φ`. -/
def posInt (σ : ℝ) (ω : Config3D) (ψ : Hilb3D) (T : ℝ) (Φ : R3 → ℝ) : ℝ :=
  ∑' x, ‖evol σ ω T ψ x‖ ^ 2 * Φ (spos T x)

/-- Mixture of centered Gaussian laws of covariance `2 D(E)`, tested with `Φ`. -/
def limInt (σ : ℝ) (D : ℝ → ℝ) (ω : Config3D) (ψ : Hilb3D) (Φ : R3 → ℝ) : ℝ :=
  ∫ E, ∫ z, Φ (√(2 * D E) • z) ∂gamma3 ∂(vectorMeasure σ ω ψ)

/-! ### Stability in the vector -/

lemma posInt_eq (ω : Config3D) (ψ : Hilb3D) (T : ℝ) {Φ : R3 → ℝ} {B : ℝ} (hB0 : 0 ≤ B) (hB : ∀ x, |Φ x| ≤ B) :
    (posInt σ ω ψ T Φ : ℂ) = ⟪evol σ ω T ψ, diagOp3D (fun x => (Φ (spos T x) : ℂ)) B hB0
      (fun x => by rw [Complex.norm_real]; exact hB _) (evol σ ω T ψ)⟫_ℂ := by
  rw [lp.inner_eq_tsum, posInt, Complex.ofReal_tsum]
  refine tsum_congr fun x => ?_
  change _ = ⟪evol σ ω T ψ x, (Φ (spos T x) : ℂ) * evol σ ω T ψ x⟫_ℂ
  rw [RCLike.inner_apply, mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  push_cast; ring

lemma norm_diag_apply_le {d : Site3D → ℂ} {B : ℝ} (hB0 : 0 ≤ B) (hB : ∀ x, ‖d x‖ ≤ B) (ψ : Hilb3D) :
    ‖diagOp3D d B hB0 hB ψ‖ ≤ B * ‖ψ‖ :=
  ContinuousLinearMap.le_of_opNorm_le _ (LinearMap.mkContinuous_norm_le _ hB0 _) ψ

lemma posInt_stab (ω : Config3D) (ψ φ : Hilb3D) (T : ℝ) {Φ : R3 → ℝ} {B : ℝ} (hB : ∀ x, |Φ x| ≤ B) :
    |posInt σ ω ψ T Φ - posInt σ ω φ T Φ| ≤ B * (‖ψ‖ + ‖φ‖) * ‖ψ - φ‖ := by
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  rw [← Real.norm_eq_abs, ← Complex.norm_real, Complex.ofReal_sub, posInt_eq ω ψ T hB0 hB, posInt_eq ω φ T hB0 hB]
  set A := diagOp3D (fun x => (Φ (spos T x) : ℂ)) B hB0 (fun x => by rw [Complex.norm_real]; exact hB _)
  set U := evol σ ω T
  have hA : ∀ w, ‖A w‖ ≤ B * ‖w‖ := norm_diag_apply_le hB0 _
  have hU : ∀ w, ‖U w‖ = ‖w‖ := norm_evol_apply ω T
  have e : ⟪U ψ, A (U ψ)⟫_ℂ - ⟪U φ, A (U φ)⟫_ℂ = ⟪U (ψ - φ), A (U ψ)⟫_ℂ + ⟪U φ, A (U (ψ - φ))⟫_ℂ := by
    rw [map_sub, map_sub, inner_sub_left, inner_sub_right]; ring
  rw [e]
  refine (norm_add_le _ _).trans ((add_le_add (norm_inner_le_norm _ _) (norm_inner_le_norm _ _)).trans ?_)
  have h1 := mul_le_mul_of_nonneg_left (hA (U ψ)) (norm_nonneg (U (ψ - φ)))
  have h2 := mul_le_mul_of_nonneg_left (hA (U (ψ - φ))) (norm_nonneg (U φ))
  simp only [hU] at h1 h2 ⊢
  nlinarith

lemma vm_real_stab (ω : Config3D) (ψ φ : Hilb3D) {S : Set ℝ} (hS : MeasurableSet S) :
    |(vectorMeasure σ ω ψ).real S - (vectorMeasure σ ω φ).real S| ≤ (‖ψ‖ + ‖φ‖) * ‖ψ - φ‖ := by
  have hP : ∀ w, ‖spectralProj σ ω hS w‖ ≤ ‖w‖ := fun w => by
    refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
    rw [norm_spectralProj_sq, ← real_univ (σ := σ) ω w]
    exact measureReal_mono (subset_univ _)
  rw [← norm_spectralProj_sq σ ω hS, ← norm_spectralProj_sq σ ω hS, sq_sub_sq, abs_mul,
    abs_of_nonneg (by positivity)]
  refine mul_le_mul (add_le_add (hP _) (hP _)) ((abs_norm_sub_norm_le _ _).trans ?_) (abs_nonneg _) (by positivity)
  rw [← map_sub]; exact hP _

lemma vm_stab (ω : Config3D) (ψ φ : Hilb3D) {g : ℝ → ℝ} (hg : Measurable g) {B : ℝ} (hB : ∀ x, |g x| ≤ B) :
    |∫ E, g E ∂(vectorMeasure σ ω ψ) - ∫ E, g E ∂(vectorMeasure σ ω φ)| ≤ 3 * B * ((‖ψ‖ + ‖φ‖) * ‖ψ - φ‖) := by
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  set f : ℝ → ℝ := fun x => g x + B with hf
  have hf0 : ∀ x, 0 ≤ f x := fun x => by have := neg_abs_le (g x); have := hB x; simp only [hf]; linarith
  have hf1 : ∀ x, f x ≤ 2 * B := fun x => by have := le_abs_self (g x); have := hB x; simp only [hf]; linarith
  have hgi : ∀ χ, Integrable g (vectorMeasure σ ω χ) := fun χ =>
    Integrable.of_bound hg.aestronglyMeasurable B (Eventually.of_forall hB)
  have hfi : ∀ χ, Integrable f (vectorMeasure σ ω χ) := fun χ => (hgi χ).add (integrable_const _)
  have e : ∀ χ, ∫ E, g E ∂(vectorMeasure σ ω χ) =
      (∫ t in Ioc 0 (2 * B), (vectorMeasure σ ω χ).real {x | t ≤ f x}) - B * (vectorMeasure σ ω χ).real univ := fun χ => by
    rw [← (hfi χ).integral_eq_integral_Ioc_meas_le (Eventually.of_forall hf0) (Eventually.of_forall hf1),
      hf, integral_add (hgi χ) (integrable_const _), integral_const, smul_eq_mul]
    ring
  have hmi : ∀ χ, IntegrableOn (fun t => (vectorMeasure σ ω χ).real {x | t ≤ f x}) (Ioc 0 (2 * B)) := fun χ => by
    have ha : Antitone fun t => (vectorMeasure σ ω χ).real {x | t ≤ f x} := fun s t hst =>
      measureReal_mono fun x (hx : t ≤ f x) => hst.trans hx
    exact (ha.intervalIntegrable (a := 0) (b := 2 * B)).1
  set K := (‖ψ‖ + ‖φ‖) * ‖ψ - φ‖ with hK
  have h1 : |(∫ t in Ioc 0 (2 * B), (vectorMeasure σ ω ψ).real {x | t ≤ f x}) -
      ∫ t in Ioc 0 (2 * B), (vectorMeasure σ ω φ).real {x | t ≤ f x}| ≤ 2 * B * K := by
    rw [← integral_sub (hmi ψ) (hmi φ)]
    have := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := Ioc 0 (2 * B)) (C := K)
      (f := fun t => (vectorMeasure σ ω ψ).real {x | t ≤ f x} - (vectorMeasure σ ω φ).real {x | t ≤ f x})
      (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top) fun t _ => vm_real_stab ω ψ φ (measurableSet_le measurable_const (hg.add_const B))
    refine this.trans (le_of_eq ?_)
    rw [measureReal_def, Real.volume_Ioc, ENNReal.toReal_ofReal (by linarith)]; ring
  have h2 := vm_real_stab (σ := σ) ω ψ φ MeasurableSet.univ
  rw [e, e]
  have h3 := mul_le_mul_of_nonneg_left h2 hB0
  rw [← abs_of_nonneg hB0, ← abs_mul, abs_of_nonneg hB0] at h3
  have a1 := abs_le.1 h1
  have a2 := abs_le.1 h3
  rw [abs_le]
  constructor <;> nlinarith

lemma limInt_inner_meas {D : ℝ → ℝ} (hD : Measurable D) {Φ : R3 → ℝ} (hΦ : Continuous Φ) :
    Measurable fun E => ∫ z, Φ (√(2 * D E) • z) ∂gamma3 := by
  have h : Measurable fun p : ℝ × R3 => Φ (√(2 * D p.1) • p.2) := by
    refine hΦ.measurable.comp (Measurable.smul (f := fun p : ℝ × R3 => √(2 * D p.1)) ?_ measurable_snd)
    exact (Real.continuous_sqrt.measurable.comp ((hD.const_mul 2).comp measurable_fst))
  exact (h.stronglyMeasurable.integral_prod_right' (ν := gamma3)).measurable

lemma limInt_inner_le {D : ℝ → ℝ} {Φ : R3 → ℝ} {B : ℝ} (hB : ∀ x, |Φ x| ≤ B) (E : ℝ) :
    |∫ z, Φ (√(2 * D E) • z) ∂gamma3| ≤ B := by
  have h := norm_integral_le_of_norm_le (μ := gamma3) (f := fun z => Φ (√(2 * D E) • z)) (integrable_const B)
    (Eventually.of_forall fun z => hB _)
  rwa [integral_const, probReal_univ, one_smul] at h

/-! ### Filtered vectors: from plane waves to continuous tests -/

section

variable {D : ℝ → ℝ} (hD0 : ∀ E, 0 ≤ D E) (hD : Measurable D)

/-- Position law as a kernel. -/
def posK (σ : ℝ) {φ : Config3D → Hilb3D} (hφ : Continuous φ) (T : ℝ) : Kernel Config3D R3 where
  toFun ω := Measure.sum fun x : Site3D => ENNReal.ofReal (‖evol σ ω T (φ ω) x‖ ^ 2) • Measure.dirac (spos T x)
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
    simp only [Measure.sum_apply _ hs, Measure.smul_apply, smul_eq_mul]
    refine Measurable.tsum fun x => Measurable.mul_const ?_ _
    have h1 : Continuous fun ω : Config3D => (T, ω, φ ω) := by fun_prop
    have h2 := Continuous.comp (continuous_evol_apply σ) h1
    simp only [Function.comp_def] at h2
    exact (((measurable_coord x).comp h2.measurable).norm.pow_const 2).ennreal_ofReal

lemma summable_evol (ω : Config3D) (ψ : Hilb3D) (T : ℝ) : Summable fun x => ‖evol σ ω T ψ x‖ ^ 2 := summable_norm_sq _

lemma posK_univ {φ : Config3D → Hilb3D} (hφ : Continuous φ) (T : ℝ) (ω : Config3D) :
    posK σ hφ T ω univ = ENNReal.ofReal (‖φ ω‖ ^ 2) := by
  change Measure.sum _ univ = _
  rw [Measure.sum_apply _ MeasurableSet.univ]
  simp only [Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun x => sq_nonneg _) (summable_evol ω _ T), ← norm_sq_eq_tsum, norm_evol_apply]

lemma integral_posK {φ : Config3D → Hilb3D} (hφ : Continuous φ) (T : ℝ) (ω : Config3D) {G : Type*}
    [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G] [SecondCountableTopology G] {g : R3 → G}
    (hg : Continuous g) {B : ℝ} (hB : ∀ x, ‖g x‖ ≤ B) :
    ∫ x, g x ∂(posK σ hφ T ω) = ∑' x, ‖evol σ ω T (φ ω) x‖ ^ 2 • g (spos T x) := by
  have : IsFiniteMeasure (posK σ hφ T ω) := ⟨by rw [posK_univ]; exact ENNReal.ofReal_lt_top⟩
  have hi : Integrable g (posK σ hφ T ω) := Integrable.of_bound hg.aestronglyMeasurable B (Eventually.of_forall hB)
  change Integrable g (Measure.sum _) at hi
  change ∫ x, g x ∂(Measure.sum _) = _
  rw [integral_sum_measure hi]
  refine tsum_congr fun x => ?_
  rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (sq_nonneg _)]

/-- Limit law as a kernel. -/
def limK (σ : ℝ) (D : ℝ → ℝ) (φ : Config3D → Hilb3D) (hφ : Measurable φ) : Kernel Config3D R3 :=
  ((specK σ φ hφ) ×ₖ (Kernel.const Config3D gamma3)).map fun p : ℝ × R3 => √(2 * D p.1) • p.2

include hD

lemma meas_scale : Measurable fun p : ℝ × R3 => √(2 * D p.1) • p.2 :=
  Measurable.smul (f := fun p : ℝ × R3 => √(2 * D p.1))
    (Real.continuous_sqrt.measurable.comp ((hD.const_mul 2).comp measurable_fst)) measurable_snd

lemma limK_apply {φ : Config3D → Hilb3D} (hφ : Measurable φ) {C : ℝ} (hC : ∀ ω, ‖φ ω‖ ≤ C) (ω : Config3D) :
    limK σ D φ hφ ω = ((vectorMeasure σ ω (φ ω)).prod gamma3).map fun p : ℝ × R3 => √(2 * D p.1) • p.2 := by
  have := sfinite_specK (σ := σ) hφ hC
  rw [limK, Kernel.map_apply _ (meas_scale hD), Kernel.prod_apply, Kernel.const_apply]
  rfl

lemma limK_univ {φ : Config3D → Hilb3D} (hφ : Measurable φ) {C : ℝ} (hC : ∀ ω, ‖φ ω‖ ≤ C) (ω : Config3D) :
    limK σ D φ hφ ω univ = ENNReal.ofReal (‖φ ω‖ ^ 2) := by
  rw [limK_apply hD hφ hC, Measure.map_apply (meas_scale hD) MeasurableSet.univ, preimage_univ, ← univ_prod_univ,
    Measure.prod_prod, measure_univ (μ := gamma3), mul_one, vectorMeasure_univ]

lemma integral_limK {φ : Config3D → Hilb3D} (hφ : Measurable φ) {C : ℝ} (hC : ∀ ω, ‖φ ω‖ ≤ C) (ω : Config3D)
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G] [SecondCountableTopology G] {g : R3 → G}
    (hg : Continuous g) {B : ℝ} (hB : ∀ x, ‖g x‖ ≤ B) :
    ∫ x, g x ∂(limK σ D φ hφ ω) = ∫ E, ∫ z, g (√(2 * D E) • z) ∂gamma3 ∂(vectorMeasure σ ω (φ ω)) := by
  rw [limK_apply hD hφ hC, integral_map (meas_scale hD).aemeasurable hg.aestronglyMeasurable, integral_prod]
  borelize G
  exact Integrable.of_bound (hg.measurable.comp (meas_scale hD)).aestronglyMeasurable B (Eventually.of_forall fun _ => hB _)

lemma meas_diff {φ : Config3D → Hilb3D} (hφ : Continuous φ) (hC : ∃ C : ℝ, 0 ≤ C ∧ ∀ ω, ‖φ ω‖ ≤ C)
    {Φ : R3 → ℝ} (hΦ : Continuous Φ) {B : ℝ} (hB : ∀ x, |Φ x| ≤ B) (T : ℝ) :
    Measurable fun ω => posInt σ ω (φ ω) T Φ - limInt σ D ω (φ ω) Φ := by
  obtain ⟨C, -, hC⟩ := hC
  have e : (fun ω => posInt σ ω (φ ω) T Φ - limInt σ D ω (φ ω) Φ) = fun ω =>
      ∫ x, Φ x ∂(posK σ hφ T ω) - ∫ x, Φ x ∂(limK σ D φ hφ.measurable ω) := by
    funext ω
    rw [integral_posK hφ T ω hΦ hB, integral_limK hD hφ.measurable hC ω hΦ hB]
    rfl
  rw [e]
  exact (hΦ.stronglyMeasurable.integral_kernel (κ := posK σ hφ T)).measurable.sub
    (hΦ.stronglyMeasurable.integral_kernel (κ := limK σ D φ hφ.measurable)).measurable

include hD0

/-- Bounded continuous tests for filtered vectors, in mean. -/
theorem filt_limit {a b : ℝ} (hW : WeakAbel σ a b D) {F : ℝ → ℝ} (hF : Filt F) (hs : tsupport F ⊆ Ioo a b)
    {v : Hilb3D} (hv : v ∈ FinSupp) {Φ : R3 → ℝ} (hΦ : Continuous Φ) {B : ℝ} (hB : ∀ x, |Φ x| ≤ B) :
    Tendsto (fun T : ℝ => ∫⁻ ω, ‖posInt σ ω (filt σ F v ω) T Φ - limInt σ D ω (filt σ F v ω) Φ‖ₑ ∂bernoulliMeasure3D)
      atTop (𝓝 0) := by
  obtain ⟨C, hC0, hC⟩ := exists_filt_bound (σ := σ) hF v
  have hφ := continuous_filt (σ := σ) hF.cont v
  have hee : ∀ ξ, Continuous (ee ξ) := fun ξ => by unfold ee; fun_prop
  have hCC : ∀ ω, ENNReal.ofReal (‖filt σ F v ω‖ ^ 2) ≤ ENNReal.ofReal (C ^ 2) := fun ω =>
    ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) (hC ω) 2)
  have h := levy_in_mean (P := bernoulliMeasure3D) (l := (atTop : Filter ℝ)) (κ := fun T => posK σ hφ T)
    (κ₀ := limK σ D _ hφ.measurable) (C := C ^ 2) (by positivity) (fun T ω => (posK_univ hφ T ω).le.trans (hCC ω))
    (fun ω => (limK_univ hD hφ.measurable hC ω).le.trans (hCC ω)) (fun ξ => ?_) hΦ hB
  · refine h.congr fun T => lintegral_congr fun ω => ?_
    rw [integral_posK hφ T ω hΦ hB, integral_limK hD hφ.measurable hC ω hΦ hB]
    rfl
  · refine (time_limit (σ := σ) hD0 hD hF v ξ hW hs hv).congr fun T => lintegral_congr fun ω => ?_
    rw [integral_posK hφ T ω (hee ξ) (fun x => (norm_ee ξ x).le),
      integral_limK hD hφ.measurable hC ω (hee ξ) (fun x => (norm_ee ξ x).le)]
    congr 2
    · unfold ZT
      rw [one_mul]
      unfold timePhase
      rw [inner_phase]
      refine tsum_congr fun x => ?_
      rw [Complex.real_smul, mul_comm]
      congr 1
      rw [pw, ee, dotp]
      congr 3
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Pi.smul_apply, smul_eq_mul, spos]; ring
    · unfold Zinf
      rw [← integral_complex_ofReal]
      refine integral_congr_ae (Eventually.of_forall fun E => ?_)
      have e1 : ∀ z, ee ξ (√(2 * D E) • z) = ee z (√(2 * D E) • ξ) := fun z => by
        rw [ee, ee]; congr 3; refine Finset.sum_congr rfl fun i _ => ?_
        simp only [Pi.smul_apply, smul_eq_mul]; ring
      simp only [e1]
      rw [fourier_gamma3, gW]
      congr 2
      have : ∑ i, (√(2 * D E) • ξ) i ^ 2 = 2 * D E * nsq ξ := by
        rw [nsq, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Pi.smul_apply, smul_eq_mul, mul_pow, Real.sq_sqrt (by have := hD0 E; positivity)]
      rw [this]; ring

end

/-! ### Dense family of filtered vectors -/

/-- Cutoff in energy, `0` near the ends of `(a, b)`. -/
def ecut (a b : ℝ) (m : ℕ) (t : ℝ) : ℝ := max 0 (min 1 (((m : ℝ) + 1) * min (t - a) (b - t) - 1))

lemma ecut_mem (a b : ℝ) (m : ℕ) (t : ℝ) : 0 ≤ ecut a b m t ∧ ecut a b m t ≤ 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

lemma ecut_supp (a b : ℝ) (m : ℕ) : tsupport (ecut a b m) ⊆ {t | 1 / ((m : ℝ) + 1) ≤ min (t - a) (b - t)} := by
  refine closure_minimal (fun t ht => ?_) (isClosed_le continuous_const (by fun_prop))
  by_contra h
  rw [mem_ofPred_eq, not_le, lt_div_iff₀ (by positivity)] at h
  refine ht ?_
  rw [ecut, max_eq_left ((min_le_right _ _).trans (by nlinarith))]

lemma ecut_supp' (a b : ℝ) (m : ℕ) : tsupport (ecut a b m) ⊆ Ioo a b := fun t ht => by
  have h := ecut_supp a b m ht
  rw [mem_ofPred_eq, le_min_iff] at h
  have : 0 < 1 / ((m : ℝ) + 1) := by positivity
  constructor <;> linarith

lemma ecut_filt (a b : ℝ) (m : ℕ) : Filt (ecut a b m) where
  lip := by
    refine ⟨((m : ℝ≥0) + 1) * 1, ?_⟩
    have h1 : LipschitzWith 1 fun t : ℝ => t - a := by
      refine LipschitzWith.of_dist_le_mul fun x y => ?_
      rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul]; apply le_of_eq; congr 1; ring
    have h2 : LipschitzWith 1 fun t : ℝ => b - t := by
      refine LipschitzWith.of_dist_le_mul fun x y => ?_
      rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul, abs_sub_comm x y]; apply le_of_eq; congr 1; ring
    have h3 : LipschitzWith 1 fun t : ℝ => min (t - a) (b - t) := by simpa using h1.min h2
    have h4 : LipschitzWith (((m : ℝ≥0) + 1) * 1) fun t : ℝ => ((m : ℝ) + 1) * min (t - a) (b - t) - 1 := by
      refine LipschitzWith.of_dist_le_mul fun x y => ?_
      have := h3.dist_le_mul x y
      rw [Real.dist_eq] at this ⊢
      rw [show ((m : ℝ) + 1) * min (x - a) (b - x) - 1 - (((m : ℝ) + 1) * min (y - a) (b - y) - 1) =
        ((m : ℝ) + 1) * (min (x - a) (b - x) - min (y - a) (b - y)) by ring, abs_mul, abs_of_nonneg (by positivity)]
      push_cast at this ⊢
      rw [mul_one]; exact mul_le_mul_of_nonneg_left (by simpa using this) (by positivity)
    exact (h4.const_min 1).const_max 0
  cpt := by
    refine HasCompactSupport.intro (isCompact_Icc (a := a) (b := b)) fun t ht => ?_
    by_contra h
    exact ht (Ioo_subset_Icc_self (ecut_supp' a b m (subset_tsupport _ h)))

lemma tendsto_ecut {a b t : ℝ} (ht : t ∈ Ioo a b) : Tendsto (fun m => ecut a b m t) atTop (𝓝 1) := by
  have h0 : 0 < min (t - a) (b - t) := lt_min (by linarith [ht.1]) (by linarith [ht.2])
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (2 / min (t - a) (b - t))] with m hm
  rw [div_le_iff₀ h0] at hm
  rw [ecut, min_eq_left (by nlinarith), max_eq_right zero_le_one]

/-- The cutoffs converge on packets of the window. -/
lemma tendsto_filt {a b : ℝ} (ω : Config3D) {ψ : Hilb3D}
    (h : ψ ∈ range (spectralProj σ ω (measurableSet_Ioo (a := a) (b := b)))) :
    Tendsto (fun m => ‖filt σ (ecut a b m) ψ ω - ψ‖) atTop (𝓝 0) := by
  have h0 := vectorMeasure_compl_of_range σ ω _ h
  have e : ∀ m, ‖filt σ (ecut a b m) ψ ω - ψ‖ ^ 2 = ∫ E, (ecut a b m E - 1) ^ 2 ∂(vectorMeasure σ ω ψ) := fun m => by
    have hc := (ecut_filt a b m).contC
    have h1 := norm_cfcC_sq (σ := σ) ω (g := fun t => (ecut a b m t : ℂ) - 1) (hc.sub continuous_const) ψ
    rw [cfcC_sub hc.continuousOn continuousOn_const, cfcC_const 1 (isSelfAdjoint_ham3D σ ω), one_smul] at h1
    unfold filt
    refine Eq.trans h1 (integral_congr_ae (Eventually.of_forall fun E => ?_))
    simp only
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have h1 : Tendsto (fun m => ∫ E, (ecut a b m E - 1) ^ 2 ∂(vectorMeasure σ ω ψ)) atTop
      (𝓝 (∫ _E, (0 : ℝ) ∂(vectorMeasure σ ω ψ))) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => 1)
      (fun m => (((ecut_filt a b m).cont.sub continuous_const).pow 2).aestronglyMeasurable) (integrable_const _)
      (fun m => Eventually.of_forall fun E => ?_) ?_
    · have := ecut_mem a b m E
      rw [Real.norm_of_nonneg (sq_nonneg _)]; nlinarith
    · filter_upwards [compl_mem_ae_iff.2 h0] with E hE
      rw [compl_compl] at hE
      have := ((tendsto_ecut hE).sub_const 1).pow 2
      simpa using this
  rw [integral_zero] at h1
  have h2 := (Real.continuous_sqrt.tendsto _).comp (h1.congr fun m => (e m).symm)
  simp only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] at h2
  exact h2

lemma dense_finSupp : Dense (FinSupp : Set Hilb3D) := fun ψ => by
  refine mem_closure_of_tendsto (hasSum_site ψ) (Eventually.of_forall fun s => ?_)
  exact Submodule.sum_mem _ fun x _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨x, rfl⟩)

/-- A countable family of finitely supported vectors and cutoffs that approximates every packet of the window. -/
lemma exists_family (σ a b : ℝ) : ∃ (m : ℕ → ℕ) (v : ℕ → Hilb3D), (∀ n, v n ∈ FinSupp) ∧
    ∀ (ω : Config3D) (ψ : Hilb3D), ψ ∈ range (spectralProj σ ω (measurableSet_Ioo (a := a) (b := b))) →
      ∀ ε > 0, ∃ n, ‖ψ - filt σ (ecut a b (m n)) (v n) ω‖ < ε := by
  have h1 : ∀ p : ℕ × ℕ, ∃ w ∈ FinSupp, ‖TopologicalSpace.denseSeq Hilb3D p.1 - w‖ < 1 / ((p.2 : ℝ) + 1) := fun p => by
    obtain ⟨w, hw, h⟩ := Metric.dense_iff.1 dense_finSupp (TopologicalSpace.denseSeq Hilb3D p.1) (1 / ((p.2 : ℝ) + 1))
      (by positivity)
    exact ⟨w, h, by rw [← dist_eq_norm, dist_comm]; exact hw⟩
  choose w hw1 hw2 using h1
  obtain ⟨f, hf⟩ := exists_surjective_nat (ℕ × ℕ × ℕ)
  refine ⟨fun n => (f n).1, fun n => w (f n).2, fun n => hw1 _, fun ω ψ hψ ε hε => ?_⟩
  obtain ⟨m, hm⟩ := ((tendsto_filt ω hψ).eventually (gt_mem_nhds (show 0 < ε / 3 by positivity))).exists
  obtain ⟨j, hj⟩ := exists_nat_one_div_lt (show 0 < ε / 3 by positivity)
  obtain ⟨k, hk⟩ := (TopologicalSpace.denseRange_denseSeq Hilb3D).exists_dist_lt ψ (show 0 < ε / 3 by positivity)
  obtain ⟨n, hn⟩ := hf (m, k, j)
  refine ⟨n, ?_⟩
  simp only [hn]
  have hle : ‖filt σ (ecut a b m) ψ ω - filt σ (ecut a b m) (w (k, j)) ω‖ ≤ ‖ψ - w (k, j)‖ := by
    unfold filt
    rw [← map_sub]
    refine (ContinuousLinearMap.le_of_opNorm_le _ (norm_cfcC_le (M := 1) ((ecut_filt a b m).contC.continuousOn) zero_le_one
      fun t _ => ?_) _).trans (one_mul _).le
    have := ecut_mem a b m t
    rw [Complex.norm_real, Real.norm_of_nonneg this.1]; exact this.2
  have h3 := hw2 (k, j)
  have h4 : ‖ψ - w (k, j)‖ < ε / 3 + ε / 3 := by
    calc _ = ‖(ψ - TopologicalSpace.denseSeq Hilb3D k) + (TopologicalSpace.denseSeq Hilb3D k - w (k, j))‖ := by
          rw [sub_add_sub_cancel]
      _ ≤ _ := norm_add_le _ _
      _ < _ := add_lt_add (by rwa [← dist_eq_norm]) (h3.trans hj)
  calc _ = ‖(ψ - filt σ (ecut a b m) ψ ω) + (filt σ (ecut a b m) ψ ω - filt σ (ecut a b m) (w (k, j)) ω)‖ := by
        rw [sub_add_sub_cancel]
    _ ≤ _ := norm_add_le _ _
    _ < ε / 3 + (ε / 3 + ε / 3) := add_lt_add_of_lt_of_le (by rwa [norm_sub_rev]) (hle.trans h4.le)
    _ = ε := by ring

/-- **Packets.** The weak Abel profile gives the diffusive limit in probability, for every measurable random packet
in the range of the spectral projection of the window. -/
theorem packet_limit {a b : ℝ} {D : ℝ → ℝ} (hD0 : ∀ E, 0 ≤ D E) (hD : Measurable D) (hW : WeakAbel σ a b D)
    {ψ : Config3D → Hilb3D} (hψ : AEStronglyMeasurable ψ bernoulliMeasure3D)
    (hr : ∀ᵐ ω ∂bernoulliMeasure3D, ψ ω ∈ range (spectralProj σ ω (measurableSet_Ioo (a := a) (b := b))))
    {Φ : R3 → ℝ} (hΦ : Continuous Φ) {B : ℝ} (hB : ∀ x, |Φ x| ≤ B) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun T : ℝ => bernoulliMeasure3D {ω | ε ≤ |posInt σ ω (ψ ω) T Φ - limInt σ D ω (ψ ω) Φ|}) atTop (𝓝 0) := by
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  obtain ⟨m, v, hv, hfam⟩ := exists_family σ a b
  set φ : ℕ → Config3D → Hilb3D := fun n => filt σ (ecut a b (m n)) (v n) with hφ
  have hφc : ∀ n, Continuous (φ n) := fun n => continuous_filt (ecut_filt a b (m n)).cont (v n)
  -- pointwise stability
  have hst : ∀ n ω T, |posInt σ ω (ψ ω) T Φ - limInt σ D ω (ψ ω) Φ| ≤
      |posInt σ ω (φ n ω) T Φ - limInt σ D ω (φ n ω) Φ| + 4 * B * ((‖ψ ω‖ + ‖φ n ω‖) * ‖ψ ω - φ n ω‖) := by
    intro n ω T
    have h1 := posInt_stab (σ := σ) ω (ψ ω) (φ n ω) T hB
    have h2 := vm_stab (σ := σ) ω (ψ ω) (φ n ω) (limInt_inner_meas hD hΦ) (limInt_inner_le (D := D) hB)
    change |limInt σ D ω (ψ ω) Φ - limInt σ D ω (φ n ω) Φ| ≤ _ at h2
    have a1 := abs_le.1 h1; have a2 := abs_le.1 h2
    have a3 := le_abs_self (posInt σ ω (φ n ω) T Φ - limInt σ D ω (φ n ω) Φ)
    have a4 := neg_abs_le (posInt σ ω (φ n ω) T Φ - limInt σ D ω (φ n ω) Φ)
    rw [abs_le]; constructor <;> nlinarith
  set A : ℕ → Set Config3D := fun n => {ω | ε / 2 ≤ 4 * B * ((‖ψ ω‖ + ‖φ n ω‖) * ‖ψ ω - φ n ω‖)} with hA
  have hAm : ∀ n, NullMeasurableSet (A n) bernoulliMeasure3D := fun n => by
    refine nullMeasurableSet_le aemeasurable_const (AEMeasurable.const_mul (AEMeasurable.mul ?_ ?_) _)
    · exact (hψ.norm.aemeasurable).add (hφc n).norm.measurable.aemeasurable
    · exact (hψ.sub (hφc n).aestronglyMeasurable).norm.aemeasurable
  have hA0 : bernoulliMeasure3D (⋂ n, A n) = 0 := by
    refine measure_mono_null ?_ (ae_iff.1 hr)
    intro ω hω hmem
    rw [mem_iInter] at hω
    obtain ⟨n, hn⟩ := hfam ω (ψ ω) hmem (min 1 (ε / (8 * (B + 1) * (2 * ‖ψ ω‖ + 1) + 1))) (by positivity)
    have h1 := hω n
    rw [hA, mem_ofPred_eq] at h1
    have h2 := hn.trans_le (min_le_left _ _)
    have h3 := hn.trans_le (min_le_right _ _)
    rw [lt_div_iff₀ (by positivity)] at h3
    change ‖ψ ω - φ n ω‖ < 1 at h2
    change ‖ψ ω - φ n ω‖ * _ < ε at h3
    have h4 : ‖φ n ω‖ ≤ ‖ψ ω‖ + 1 := by
      have := norm_sub_norm_le (φ n ω) (ψ ω); rw [norm_sub_rev] at this; linarith
    have h5 : 4 * B * ((‖ψ ω‖ + ‖φ n ω‖) * ‖ψ ω - φ n ω‖) ≤ 4 * (B + 1) * ((2 * ‖ψ ω‖ + 1) * ‖ψ ω - φ n ω‖) := by
      have h6 : ‖ψ ω‖ + ‖φ n ω‖ ≤ 2 * ‖ψ ω‖ + 1 := by linarith
      exact mul_le_mul (by linarith) (mul_le_mul_of_nonneg_right h6 (norm_nonneg _)) (by positivity) (by positivity)
    nlinarith [norm_nonneg (ψ ω - φ n ω)]
  rw [ENNReal.tendsto_nhds_zero]
  intro δ hδ
  -- finitely many members suffice
  have hfin : Tendsto (fun N => bernoulliMeasure3D (⋂ n ≤ N, A n)) atTop (𝓝 0) := by
    rw [← hA0]; exact tendsto_measure_iInter_le hAm ⟨0, measure_ne_top _ _⟩
  obtain ⟨N, hN⟩ := (hfin.eventually (gt_mem_nhds (show 0 < δ / 2 from ENNReal.half_pos hδ.ne'))).exists
  have hsum : Tendsto (fun T : ℝ => ∑ n ∈ Finset.range (N + 1), (ENNReal.ofReal (ε / 2))⁻¹ *
      ∫⁻ ω, ‖posInt σ ω (φ n ω) T Φ - limInt σ D ω (φ n ω) Φ‖ₑ ∂bernoulliMeasure3D) atTop (𝓝 0) := by
    have h1 : ∀ n ∈ Finset.range (N + 1), Tendsto (fun T : ℝ => (ENNReal.ofReal (ε / 2))⁻¹ *
        ∫⁻ ω, ‖posInt σ ω (φ n ω) T Φ - limInt σ D ω (φ n ω) Φ‖ₑ ∂bernoulliMeasure3D) atTop (𝓝 0) := fun n _ => by
      have h2 := ENNReal.Tendsto.const_mul (a := (ENNReal.ofReal (ε / 2))⁻¹)
        (filt_limit (σ := σ) hD0 hD hW (ecut_filt a b (m n)) (ecut_supp' a b (m n)) (hv n) hΦ hB)
        (Or.inr (by simpa using hε))
      simpa using h2
    simpa using tendsto_finsetSum _ h1
  filter_upwards [hsum.eventually (gt_mem_nhds (show 0 < δ / 2 from ENNReal.half_pos hδ.ne'))] with T hT
  have hsub : {ω | ε ≤ |posInt σ ω (ψ ω) T Φ - limInt σ D ω (ψ ω) Φ|} ⊆ (⋂ n ≤ N, A n) ∪
      ⋃ n ∈ Finset.range (N + 1), {ω | ENNReal.ofReal (ε / 2) ≤ ‖posInt σ ω (φ n ω) T Φ - limInt σ D ω (φ n ω) Φ‖ₑ} := by
    intro ω hω
    by_contra h
    simp only [mem_union, mem_iInter, mem_iUnion, not_or, not_forall, not_exists] at h
    obtain ⟨⟨n, hn, h1⟩, h2⟩ := h
    have h3 := h2 n (Finset.mem_range.2 (by omega))
    rw [hA, mem_ofPred_eq, not_le] at h1
    rw [mem_ofPred_eq, ← ofReal_norm, ENNReal.ofReal_le_ofReal_iff (norm_nonneg _), not_le, Real.norm_eq_abs] at h3
    have := hst n ω T
    rw [mem_ofPred_eq] at hω
    linarith
  calc _ ≤ _ := measure_mono hsub
    _ ≤ _ := measure_union_le _ _
    _ ≤ δ / 2 + δ / 2 := by
        refine add_le_add hN.le (((measure_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun n _ => ?_)).trans hT.le)
        rw [mul_comm, ← div_eq_mul_inv]
        refine meas_ge_le_lintegral_div ?_ (by simpa using hε) ENNReal.ofReal_ne_top
        exact (meas_diff hD (hφc n) (exists_filt_bound (ecut_filt a b (m n)) (v n)) hΦ hB T).enorm.aemeasurable
    _ = δ := ENNReal.add_halves δ

/-! ### Explicit forms -/

/-- The scaled standard Gaussian law is the centered Gaussian law of variance `c` in each coordinate. -/
lemma map_gamma3 {c : ℝ} (hc : 0 ≤ c) :
    gamma3.map (fun z => √c • z) = Measure.pi fun _ : Fin 3 => gaussianReal 0 c.toNNReal := by
  have h := Measure.pi_map_pi (μ := fun _ : Fin 3 => gaussianReal 0 1) (f := fun _ (t : ℝ) => √c * t)
    (fun _ => by fun_prop)
  simp only [gaussianReal_map_const_mul] at h
  refine Eq.trans h ?_
  congr 1; funext _
  congr 1
  · simp
  · rw [mul_one]; ext; rw [NNReal.coe_mk, Real.sq_sqrt hc, Real.coe_toNNReal _ hc]

lemma limInt_eq {D : ℝ → ℝ} (hD0 : ∀ E, 0 ≤ D E) (ω : Config3D) (ψ : Hilb3D) {Φ : R3 → ℝ} (hΦ : Continuous Φ) :
    limInt σ D ω ψ Φ = ∫ E, ∫ y, Φ y ∂(Measure.pi fun _ : Fin 3 => gaussianReal 0 (2 * D E).toNNReal)
      ∂(vectorMeasure σ ω ψ) := by
  refine integral_congr_ae (Eventually.of_forall fun E => ?_)
  simp only
  rw [← map_gamma3 (by have := hD0 E; positivity), integral_map (by fun_prop) hΦ.aestronglyMeasurable]

section

attribute [local irreducible] spectralProj

lemma proj_idem (ω : Config3D) {B : Set ℝ} (hB : MeasurableSet B) (v : Hilb3D) :
    spectralProj σ ω hB (spectralProj σ ω hB v) = spectralProj σ ω hB v :=
  congrArg (fun T : Op3D => T v) (spectralProj_mul_self σ ω hB)

lemma vm_rest (ω : Config3D) {B : Set ℝ} (hB : MeasurableSet B) (v : Hilb3D) :
    vectorMeasure σ ω (v - spectralProj σ ω hB v) B = 0 := by
  have h4 := norm_spectralProj_sq σ ω hB (v - spectralProj σ ω hB v)
  rw [map_sub, proj_idem, sub_self, norm_zero, zero_pow two_ne_zero, measureReal_def] at h4
  exact ((ENNReal.toReal_eq_zero_iff _).1 h4.symm).resolve_right (measure_ne_top _ _)

lemma filt_proj (a b : ℝ) (m : ℕ) (ω : Config3D) (v : Hilb3D) :
    filt σ (ecut a b m) v ω = filt σ (ecut a b m) (spectralProj σ ω (measurableSet_Ioo (a := a) (b := b)) v) ω := by
  have h3 := vm_rest (σ := σ) ω (measurableSet_Ioo (a := a) (b := b)) v
  generalize spectralProj σ ω (measurableSet_Ioo (a := a) (b := b)) v = w at h3
  have h6 : ‖filt σ (ecut a b m) (v - w) ω‖ ^ 2 = 0 := by
    unfold filt
    rw [norm_cfcC_sq ω (ecut_filt a b m).contC]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [compl_mem_ae_iff.2 h3] with t ht
    have h0 : ecut a b m t = 0 := by
      by_contra h; exact ht (ecut_supp' a b m (subset_tsupport _ h))
    simp [h0]
  have h7 := norm_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 h6)
  unfold filt at h7 ⊢
  rw [map_sub] at h7
  exact sub_eq_zero.1 h7

/-- The spectral projection of a fixed vector is a measurable packet. -/
lemma meas_proj (a b : ℝ) (v : Hilb3D) :
    Measurable fun ω : Config3D => spectralProj σ ω (measurableSet_Ioo (a := a) (b := b)) v := by
  refine measurable_of_tendsto_metrizable (f := fun m ω => filt σ (ecut a b m) v ω)
    (fun m => (continuous_filt (ecut_filt a b m).cont v).measurable) (tendsto_pi_nhds.2 fun ω => ?_)
  have h1 := tendsto_filt (σ := σ) (a := a) (b := b) ω (ψ := spectralProj σ ω (measurableSet_Ioo (a := a) (b := b)) v)
    (mem_range_self v)
  refine (tendsto_iff_norm_sub_tendsto_zero.2 h1).congr fun m => (filt_proj a b m ω v).symm

end

end

end Anderson3D.Diffu
