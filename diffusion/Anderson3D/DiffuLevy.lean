import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Probability.Kernel.MeasurableIntegral
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Diffusion, analytic part: from plane waves to bounded continuous tests, in mean

`levy_in_mean`: let `κ i`, `κ` be finite kernels from a probability space to `ℝ³` whose Fourier transforms converge
in first mean at every frequency. Then the integrals of every bounded continuous function converge in first mean.
(Mathlib has Lévy's continuity theorem for deterministic measures; here a random version is needed and proved
directly by Gaussian smoothing.)
-/

namespace Anderson3D.Diffu

open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped ENNReal NNReal

noncomputable section

abbrev R3 := Fin 3 → ℝ

/-- `exp(i ξ·x)` on `ℝ³`. -/
def ee (ξ x : R3) : ℂ := Complex.exp (((∑ i, ξ i * x i : ℝ) : ℂ) * Complex.I)

lemma norm_ee (ξ x : R3) : ‖ee ξ x‖ = 1 := Complex.norm_exp_ofReal_mul_I _
lemma cont_ee : Continuous fun p : R3 × R3 => ee p.1 p.2 := by unfold ee; fun_prop

/-- `exp(-|z|²/2)`. -/
def gW (z : R3) : ℝ := Real.exp (-(∑ i, z i ^ 2) / 2)

lemma cont_gW : Continuous gW := by unfold gW; fun_prop
lemma gW_pos (z : R3) : 0 < gW z := Real.exp_pos _

/-- Standard Gaussian law on `ℝ³`. -/
def gamma3 : Measure R3 := Measure.pi fun _ : Fin 3 => gaussianReal 0 1

instance : IsProbabilityMeasure gamma3 := by unfold gamma3; infer_instance

/-- Fourier transform of the Gaussian law. -/
lemma fourier_gamma3 (x : R3) : ∫ ξ, ee ξ x ∂gamma3 = (gW x : ℂ) := by
  have e : ∀ ξ : R3, ee ξ x = ∏ i, Complex.exp (((ξ i * x i : ℝ) : ℂ) * Complex.I) := fun ξ => by
    rw [ee, ← Complex.exp_sum, Complex.ofReal_sum, Finset.sum_mul]
  simp only [e, gamma3]
  rw [integral_fintype_prod_eq_prod (μ := fun _ : Fin 3 => gaussianReal 0 1)
    (f := fun i (t : ℝ) => Complex.exp (((t * x i : ℝ) : ℂ) * Complex.I))]
  have h : ∀ i, ∫ t, Complex.exp (((t * x i : ℝ) : ℂ) * Complex.I) ∂(gaussianReal 0 1) =
      Complex.exp (-((x i : ℂ) ^ 2) / 2) := fun i => by
    have h1 := charFun_gaussianReal (μ := 0) (v := 1) (x i)
    rw [charFun_apply_real] at h1
    have h2 : ∀ t : ℝ, Complex.exp (((t * x i : ℝ) : ℂ) * Complex.I) = Complex.exp ((x i : ℂ) * t * Complex.I) :=
      fun t => by push_cast; ring_nf
    simp only [h2]
    rw [h1]; congr 1; simp; ring
  simp only [h]
  rw [← Complex.exp_sum, gW, Complex.ofReal_exp]
  congr 1; push_cast; rw [← Finset.sum_div, Finset.sum_neg_distrib]

lemma integrable_exp_nsq {c : ℝ} (hc : 0 < c) : Integrable fun z : R3 => Real.exp (-c * ∑ i, z i ^ 2) := by
  have e : (fun z : R3 => Real.exp (-c * ∑ i, z i ^ 2)) = fun z => ∏ i, Real.exp (-c * z i ^ 2) := by
    funext z; rw [← Real.exp_sum, Finset.mul_sum]
  rw [e]
  exact Integrable.fintype_prod (f := fun _ (t : ℝ) => Real.exp (-c * t ^ 2)) fun _ => integrable_exp_neg_mul_sq hc

lemma integrable_gW : Integrable gW := by
  have := integrable_exp_nsq (c := 1 / 2) (by norm_num)
  refine this.congr (Eventually.of_forall fun z => ?_)
  simp only [gW]; congr 1; ring

lemma integrable_gW2 : Integrable fun z : R3 => (∑ i, z i ^ 2) * gW z := by
  refine ((integrable_exp_nsq (c := 1 / 4) (by norm_num)).const_mul 4).mono'
    (Continuous.aestronglyMeasurable (by have := cont_gW; fun_prop)) (Eventually.of_forall fun z => ?_)
  set q := ∑ i, z i ^ 2 with hq
  have hq0 : 0 ≤ q := Finset.sum_nonneg fun _ _ => sq_nonneg _
  rw [Real.norm_of_nonneg (mul_nonneg hq0 (gW_pos z).le), gW, ← hq,
    show -q / 2 = q * (-(1 / 4)) + -(1 / 4) * q by ring, Real.exp_add, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
  have h1 := Real.add_one_le_exp (q / 4)
  have h2 : Real.exp (q * (-(1 / 4))) * Real.exp (q / 4) = 1 := by rw [← Real.exp_add]; simp; ring
  nlinarith [Real.exp_pos (q * (-(1 / 4)))]

lemma gW_int_pos : 0 < ∫ z, gW z :=
  integral_pos_iff_support_of_nonneg (fun z => (gW_pos z).le) integrable_gW |>.2 (by
    have : Function.support gW = univ := eq_univ_of_forall fun z => (gW_pos z).ne'
    rw [this]; simp)

lemma norm_sq_le_sum (z : R3) : ‖z‖ ^ 2 ≤ ∑ i, z i ^ 2 := by
  have hq0 : 0 ≤ ∑ i, z i ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have : ‖z‖ ≤ √(∑ i, z i ^ 2) := (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun i => by
    rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (Finset.single_le_sum (f := fun i => z i ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i))
  calc _ ≤ (√(∑ i, z i ^ 2)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) this 2
    _ = _ := Real.sq_sqrt hq0

/-- Gaussian smoothing at scale `r`. -/
def smooth (Φ : R3 → ℝ) (r : ℝ) (x : R3) : ℝ := (∫ z, gW z)⁻¹ * ∫ z, Φ (x - r • z) * gW z

lemma smooth_close {Φ : R3 → ℝ} (hΦ : Continuous Φ) (hc : HasCompactSupport Φ) {ε : ℝ} (hε : 0 < ε) :
    ∃ r > 0, ∀ x, |smooth Φ r x - Φ x| ≤ ε := by
  obtain ⟨B, hB⟩ := hc.exists_bound_of_continuous hΦ
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  obtain ⟨δ, hδ, h1⟩ := Metric.uniformContinuous_iff.1 (hc.uniformContinuous_of_continuous hΦ) (ε / 2) (by positivity)
  set J := ∫ z : R3, (∑ i, z i ^ 2) * gW z with hJ
  have hJ0 : 0 ≤ J := integral_nonneg fun z => mul_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (gW_pos z).le
  have hI := gW_int_pos
  set I := ∫ z, gW z with hId
  obtain ⟨r, hr, hr1⟩ : ∃ r : ℝ, 0 < r ∧ 2 * B * r ^ 2 / δ ^ 2 * J ≤ ε / 2 * I := by
    have : Tendsto (fun r : ℝ => 2 * B * r ^ 2 / δ ^ 2 * J) (𝓝[>] 0) (𝓝 0) := by
      have hc : Continuous fun r : ℝ => 2 * B * r ^ 2 / δ ^ 2 * J := by fun_prop
      simpa using (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    obtain ⟨r, h2, h3⟩ := ((this.eventually (gt_mem_nhds (show 0 < ε / 2 * I by positivity))).and self_mem_nhdsWithin).exists
    exact ⟨r, h3, h2.le⟩
  refine ⟨r, hr, fun x => ?_⟩
  have hp : ∀ z, |(Φ (x - r • z) - Φ x) * gW z| ≤ ε / 2 * gW z + 2 * B * r ^ 2 / δ ^ 2 * ((∑ i, z i ^ 2) * gW z) := by
    intro z
    have hq0 : 0 ≤ ∑ i, z i ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    rw [abs_mul, abs_of_pos (gW_pos z), ← mul_assoc, ← add_mul]
    refine mul_le_mul_of_nonneg_right ?_ (gW_pos z).le
    by_cases h : ‖r • z‖ < δ
    · have h2 : dist (Φ (x - r • z)) (Φ x) < ε / 2 := h1 (by rwa [dist_eq_norm, sub_sub_cancel_left, norm_neg])
      rw [Real.dist_eq] at h2
      have : 0 ≤ 2 * B * r ^ 2 / δ ^ 2 * ∑ i, z i ^ 2 := by positivity
      linarith
    · push Not at h
      rw [norm_smul, Real.norm_of_nonneg hr.le] at h
      have h3 : δ ^ 2 ≤ r ^ 2 * ∑ i, z i ^ 2 := by
        calc _ ≤ (r * ‖z‖) ^ 2 := pow_le_pow_left₀ hδ.le h 2
          _ = r ^ 2 * ‖z‖ ^ 2 := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left (norm_sq_le_sum z) (by positivity)
      have h4 : 2 * B ≤ 2 * B * r ^ 2 / δ ^ 2 * ∑ i, z i ^ 2 := by
        rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity), mul_assoc (2 * B)]
        exact mul_le_mul_of_nonneg_left h3 (by positivity)
      have h5 : |Φ (x - r • z) - Φ x| ≤ 2 * B := (abs_sub _ _).trans (by
        have := hB (x - r • z); have := hB x; simp only [Real.norm_eq_abs] at *; linarith)
      linarith
  have hi1 : Integrable fun z => Φ (x - r • z) * gW z :=
    integrable_gW.bdd_mul (c := B) (Continuous.aestronglyMeasurable (by fun_prop)) (Eventually.of_forall fun z => hB _)
  have e : smooth Φ r x - Φ x = I⁻¹ * ∫ z, (Φ (x - r • z) - Φ x) * gW z := by
    have : ∫ z, (Φ (x - r • z) - Φ x) * gW z = (∫ z, Φ (x - r • z) * gW z) - Φ x * I := by
      rw [hId, ← integral_const_mul, ← integral_sub hi1 (integrable_gW.const_mul _)]
      exact integral_congr_ae (Eventually.of_forall fun z => by simp only; ring)
    rw [this, smooth, ← hId]; field_simp
  rw [e, abs_mul, abs_of_pos (inv_pos.2 hI), inv_mul_le_iff₀ hI]
  have hgi : Integrable fun z => ε / 2 * gW z + 2 * B * r ^ 2 / δ ^ 2 * ((∑ i, z i ^ 2) * gW z) :=
    (integrable_gW.const_mul _).add (integrable_gW2.const_mul _)
  refine (norm_integral_le_of_norm_le (f := fun z => (Φ (x - r • z) - Φ x) * gW z) hgi (Eventually.of_forall hp)).trans ?_
  have : ∫ z, (ε / 2 * gW z + 2 * B * r ^ 2 / δ ^ 2 * ((∑ i, z i ^ 2) * gW z)) = ε / 2 * I + 2 * B * r ^ 2 / δ ^ 2 * J := by
    have h6 := integral_add (integrable_gW.const_mul (ε / 2)) (integrable_gW2.const_mul (2 * B * r ^ 2 / δ ^ 2))
    rw [integral_const_mul, integral_const_mul] at h6
    exact h6
  refine this.le.trans ?_
  linarith

/-- Fourier formula for the integral of a smoothed function. -/
lemma smooth_fourier {Φ : R3 → ℝ} (hΦ : Continuous Φ) (hc : HasCompactSupport Φ) {r : ℝ} (hr : 0 < r)
    (ν : Measure R3) [IsFiniteMeasure ν] :
    ((∫ x, smooth Φ r x ∂ν : ℝ) : ℂ) = (((∫ z, gW z)⁻¹ * r⁻¹ ^ 3 : ℝ) : ℂ) *
      ∫ y, (Φ y : ℂ) * ∫ ξ, ee (-(r⁻¹ • ξ)) y * ∫ x, ee (r⁻¹ • ξ) x ∂ν ∂gamma3 := by
  have hΦi : Integrable Φ := hΦ.integrable_of_hasCompactSupport hc
  -- pointwise formula
  have h1 : ∀ x, ((∫ z, Φ (x - r • z) * gW z : ℝ) : ℂ) =
      ((r⁻¹ ^ 3 : ℝ) : ℂ) * ∫ y, (Φ y : ℂ) * ∫ ξ, ee (-(r⁻¹ • ξ)) y * ee (r⁻¹ • ξ) x ∂gamma3 := fun x => by
    have a1 : ∫ z, Φ (x - r • z) * gW z = r⁻¹ ^ 3 * ∫ y, Φ y * gW (r⁻¹ • (x - y)) := by
      have b1 := Measure.integral_comp_smul (volume : Measure R3) (fun w => Φ (x - w) * gW (r⁻¹ • w)) r
      have b2 := integral_sub_left_eq_self (fun y => Φ y * gW (r⁻¹ • (x - y))) (volume : Measure R3) x
      simp only [sub_sub_cancel] at b2
      rw [b2, Module.finrank_fin_fun, abs_of_pos (by positivity), smul_eq_mul, ← inv_pow] at b1
      rw [← b1]
      refine integral_congr_ae (Eventually.of_forall fun z => ?_)
      simp only [smul_smul, inv_mul_cancel₀ hr.ne', one_smul]
    rw [a1, Complex.ofReal_mul, ← integral_complex_ofReal]
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp only
    rw [Complex.ofReal_mul, ← fourier_gamma3]
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
    simp only
    rw [ee, ee, ee, ← Complex.exp_add, ← add_mul, ← Complex.ofReal_add, ← Finset.sum_add_distrib]
    congr 4; funext i; simp only [Pi.neg_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]; ring
  have hee : Continuous fun q : (R3 × R3) × R3 => ee (-(r⁻¹ • q.2)) q.1.2 * ee (r⁻¹ • q.2) q.1.1 := by
    unfold ee; fun_prop
  -- exchange `x` and `y`
  have hI1 : Integrable (Function.uncurry fun (x y : R3) =>
      (Φ y : ℂ) * ∫ ξ, ee (-(r⁻¹ • ξ)) y * ee (r⁻¹ • ξ) x ∂gamma3) (ν.prod volume) := by
    have hd : Integrable (fun q : R3 × R3 => (1 : ℝ) * ‖Φ q.2‖) (ν.prod volume) := (integrable_const _).mul_prod hΦi.norm
    refine hd.mono' ?_ (Eventually.of_forall fun q => ?_)
    · refine ((Complex.continuous_ofReal.comp (hΦ.comp continuous_snd)).aestronglyMeasurable).mul ?_
      exact (hee.stronglyMeasurable.integral_prod_right' (ν := gamma3)).aestronglyMeasurable
    · simp only [Function.uncurry]
      rw [norm_mul, Complex.norm_real, one_mul]
      refine mul_le_of_le_one_right (norm_nonneg _) ?_
      refine (norm_integral_le_of_norm_le (integrable_const (1 : ℝ)) (Eventually.of_forall fun ξ => ?_)).trans (by simp)
      rw [norm_mul, norm_ee, norm_ee, one_mul]
  rw [← integral_complex_ofReal]
  simp only [smooth, Complex.ofReal_mul ((∫ z, gW z)⁻¹), h1]
  rw [integral_const_mul, integral_const_mul, integral_integral_swap hI1, ← mul_assoc]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp only
  rw [integral_const_mul]
  congr 1
  rw [integral_integral_swap]
  · exact integral_congr_ae (Eventually.of_forall fun ξ => integral_const_mul _ _)
  · refine (integrable_const (1 : ℝ)).mono' (Continuous.aestronglyMeasurable (by unfold Function.uncurry ee; fun_prop))
      (Eventually.of_forall fun q => ?_)
    simp only [Function.uncurry]; rw [norm_mul, norm_ee, norm_ee, one_mul]

lemma tendsto_zero_of_approx {ι : Type*} {l : Filter ι} {f : ι → ℝ≥0∞}
    (h : ∀ ε > 0, ∃ (g : ι → ℝ≥0∞) (c : ℝ≥0∞), c < ε ∧ Tendsto g l (𝓝 c) ∧ ∀ i, f i ≤ g i) : Tendsto f l (𝓝 0) := by
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  obtain ⟨g, c, hc, hg, hf⟩ := h ε hε
  filter_upwards [hg.eventually (gt_mem_nhds hc)] with i hi
  exact (hf i).trans hi.le

section

variable {Ω : Type*} [MeasurableSpace Ω]

lemma finite_of_bound {κ : Kernel Ω R3} {C : ℝ} (hC : ∀ ω, κ ω univ ≤ ENNReal.ofReal C) : IsFiniteKernel κ :=
  ⟨⟨ENNReal.ofReal C, ENNReal.ofReal_lt_top, hC⟩⟩

lemma real_le_of_bound {κ : Kernel Ω R3} {C : ℝ} (hC0 : 0 ≤ C) (hC : ∀ ω, κ ω univ ≤ ENNReal.ofReal C) (ω : Ω) :
    (κ ω).real univ ≤ C := ENNReal.toReal_le_of_le_ofReal hC0 (hC ω)

/-- Fourier transform of a kernel is jointly measurable. -/
lemma meas_fourier (κ : Kernel Ω R3) [IsFiniteKernel κ] :
    Measurable fun q : Ω × R3 => ∫ x, ee q.2 x ∂(κ q.1) := by
  have h : Measurable fun z : (Ω × R3) × R3 => ee z.1.2 z.2 :=
    cont_ee.measurable.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
  exact (h.stronglyMeasurable.integral_kernel_prod_right (κ := κ.comap Prod.fst measurable_fst)
    (f := fun (q : Ω × R3) x => ee q.2 x)).measurable

lemma norm_fourier_le {κ : Kernel Ω R3} [IsFiniteKernel κ] (ω : Ω) (ξ : R3) :
    ‖∫ x, ee ξ x ∂(κ ω)‖ ≤ (κ ω).real univ := by
  refine (norm_integral_le_of_norm_le (integrable_const (1 : ℝ)) (Eventually.of_forall fun x => (norm_ee ξ x).le)).trans ?_
  rw [integral_const, smul_eq_mul, mul_one]

variable {P : Measure Ω} [IsProbabilityMeasure P] {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
  {κ : ι → Kernel Ω R3} {κ₀ : Kernel Ω R3} {C : ℝ}

/-- Continuous tests with compact support. -/
lemma levy_cc (hC0 : 0 ≤ C) (hC : ∀ i ω, κ i ω univ ≤ ENNReal.ofReal C) (hC' : ∀ ω, κ₀ ω univ ≤ ENNReal.ofReal C)
    (h : ∀ ξ : R3, Tendsto (fun i => ∫⁻ ω, ‖∫ x, ee ξ x ∂(κ i ω) - ∫ x, ee ξ x ∂(κ₀ ω)‖ₑ ∂P) l (𝓝 0))
    {Φ : R3 → ℝ} (hΦ : Continuous Φ) (hc : HasCompactSupport Φ) :
    Tendsto (fun i => ∫⁻ ω, ‖∫ x, Φ x ∂(κ i ω) - ∫ x, Φ x ∂(κ₀ ω)‖ₑ ∂P) l (𝓝 0) := by
  have : ∀ i, IsFiniteKernel (κ i) := fun i => finite_of_bound (hC i)
  have := finite_of_bound hC'
  obtain ⟨B, hB⟩ := hc.exists_bound_of_continuous hΦ
  have hΦi : Integrable Φ := hΦ.integrable_of_hasCompactSupport hc
  refine tendsto_zero_of_approx fun ε hε => ?_
  -- choice of the smoothing
  obtain ⟨e, he0, he⟩ : ∃ e : ℝ, 0 < e ∧ ENNReal.ofReal (2 * (e * C)) < ε := by
    have h1 : Tendsto (fun e : ℝ => ENNReal.ofReal (2 * (e * C))) (𝓝[>] 0) (𝓝 0) := by
      have hc : Continuous fun e : ℝ => ENNReal.ofReal (2 * (e * C)) := ENNReal.continuous_ofReal.comp (by fun_prop)
      simpa using (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    obtain ⟨e, h2, h3⟩ := ((h1.eventually (gt_mem_nhds hε)).and self_mem_nhdsWithin).exists
    exact ⟨e, h3, h2⟩
  obtain ⟨r, hr, hs⟩ := smooth_close hΦ hc he0
  set c : ℝ := (∫ z, gW z)⁻¹ * r⁻¹ ^ 3 with hcd
  set H : ι → Ω → R3 → ℂ := fun i ω ξ => ∫ x, ee (r⁻¹ • ξ) x ∂(κ i ω) - ∫ x, ee (r⁻¹ • ξ) x ∂(κ₀ ω) with hH
  have hsm : Measurable fun q : Ω × R3 => (q.1, r⁻¹ • q.2) := by fun_prop
  have hHm : ∀ i, Measurable fun q : Ω × R3 => H i q.1 q.2 := fun i =>
    ((meas_fourier (κ i)).comp hsm).sub ((meas_fourier κ₀).comp hsm)
  set f : ι → R3 → ℝ≥0∞ := fun i ξ => ∫⁻ ω, ‖H i ω ξ‖ₑ ∂P with hf
  have hfm : ∀ i, Measurable (f i) := fun i => (hHm i).enorm.lintegral_prod_left'
  have hHb : ∀ i ω ξ, ‖H i ω ξ‖ ≤ C + C := fun i ω ξ => (norm_sub_le _ _).trans (add_le_add
    ((norm_fourier_le _ _).trans (real_le_of_bound hC0 (hC i) ω)) ((norm_fourier_le _ _).trans (real_le_of_bound hC0 hC' ω)))
  have hfl : Tendsto (fun i => ∫⁻ ξ, f i ξ ∂gamma3) l (𝓝 0) := by
    have e0 : (0 : ℝ≥0∞) = ∫⁻ _ξ, (0 : ℝ≥0∞) ∂gamma3 := by simp
    rw [e0]
    refine tendsto_lintegral_filter_of_dominated_convergence (fun _ => ENNReal.ofReal (C + C))
      (Eventually.of_forall hfm) (Eventually.of_forall fun i => Eventually.of_forall fun ξ => ?_) (by simp)
      (Eventually.of_forall fun ξ => h (r⁻¹ • ξ))
    refine (lintegral_mono fun ω => ?_).trans (le_of_eq (by rw [lintegral_const, measure_univ, mul_one]))
    rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (hHb i ω ξ)
  refine ⟨fun i => ENNReal.ofReal (2 * (e * C)) + ‖(c : ℂ)‖ₑ * ((∫⁻ y, ‖Φ y‖ₑ) * ∫⁻ ξ, f i ξ ∂gamma3), _, he, ?_, fun i => ?_⟩
  · have h1 : Tendsto (fun i => ENNReal.ofReal (2 * (e * C)) + ‖(c : ℂ)‖ₑ * ((∫⁻ y, ‖Φ y‖ₑ) * ∫⁻ ξ, f i ξ ∂gamma3)) l
        (𝓝 (ENNReal.ofReal (2 * (e * C)) + ‖(c : ℂ)‖ₑ * ((∫⁻ y, ‖Φ y‖ₑ) * 0))) := by
      refine tendsto_const_nhds.add (ENNReal.Tendsto.const_mul (ENNReal.Tendsto.const_mul hfl (Or.inr ?_)) (Or.inr (by simp)))
      exact hΦi.2.ne
    simpa using h1
  -- pointwise estimate
  have hp : ∀ ω, ‖∫ x, Φ x ∂(κ i ω) - ∫ x, Φ x ∂(κ₀ ω)‖ₑ ≤ ENNReal.ofReal (2 * (e * C)) +
      ‖(c : ℂ)‖ₑ * ((∫⁻ y, ‖Φ y‖ₑ) * ∫⁻ ξ, ‖H i ω ξ‖ₑ ∂gamma3) := by
    intro ω
    have hclose : ∀ (ν : Measure R3) [IsFiniteMeasure ν], ν.real univ ≤ C →
        ‖∫ x, Φ x ∂ν - ∫ x, smooth Φ r x ∂ν‖ ≤ e * C ∧ Integrable Φ ν := fun ν _ hν => by
      have i1 : Integrable Φ ν := Integrable.of_bound hΦ.aestronglyMeasurable B (Eventually.of_forall hB)
      have hsc : Continuous (smooth Φ r) := by
        unfold smooth
        refine continuous_const.mul (continuous_of_dominated (bound := fun z => B * gW z) (fun x => ?_) (fun x => ?_)
          (integrable_gW.const_mul _) (Eventually.of_forall fun z => ?_))
        · exact Continuous.aestronglyMeasurable (by have := cont_gW; fun_prop)
        · exact Eventually.of_forall fun z => by
            rw [norm_mul, Real.norm_of_nonneg (gW_pos z).le]; exact mul_le_mul_of_nonneg_right (hB _) (gW_pos z).le
        · fun_prop
      have i2 : Integrable (smooth Φ r) ν := Integrable.of_bound hsc.aestronglyMeasurable (B + e)
        (Eventually.of_forall fun x => by
          have h1 := hs x; have h2 := hB x
          rw [Real.norm_eq_abs] at h2 ⊢
          have := abs_sub_abs_le_abs_sub (smooth Φ r x) (Φ x); linarith)
      refine ⟨?_, i1⟩
      rw [← integral_sub i1 i2]
      refine (norm_integral_le_of_norm_le (integrable_const e) (Eventually.of_forall fun x => ?_)).trans ?_
      · rw [Real.norm_eq_abs, abs_sub_comm]; exact hs x
      · rw [integral_const, smul_eq_mul, mul_comm]; exact mul_le_mul_of_nonneg_left hν he0.le
    have a1 := (hclose (κ i ω) (real_le_of_bound hC0 (hC i) ω)).1
    have a2 := (hclose (κ₀ ω) (real_le_of_bound hC0 hC' ω)).1
    have a3 : ‖∫ x, Φ x ∂(κ i ω) - ∫ x, Φ x ∂(κ₀ ω)‖ ≤ 2 * (e * C) +
        ‖((∫ x, smooth Φ r x ∂(κ i ω) : ℝ) : ℂ) - ((∫ x, smooth Φ r x ∂(κ₀ ω) : ℝ) : ℂ)‖ := by
      rw [← Complex.ofReal_sub, Complex.norm_real]
      simp only [Real.norm_eq_abs] at *
      have := abs_le.1 a1; have := abs_le.1 a2
      have := le_abs_self (∫ x, smooth Φ r x ∂(κ i ω) - ∫ x, smooth Φ r x ∂(κ₀ ω))
      have := neg_abs_le (∫ x, smooth Φ r x ∂(κ i ω) - ∫ x, smooth Φ r x ∂(κ₀ ω))
      rw [abs_le]; constructor <;> linarith
    have a4 := ENNReal.ofReal_le_ofReal a3
    rw [ofReal_norm, ENNReal.ofReal_add (by positivity) (norm_nonneg _), ofReal_norm] at a4
    refine a4.trans (add_le_add le_rfl ?_)
    rw [smooth_fourier hΦ hc hr, smooth_fourier hΦ hc hr, ← mul_sub, enorm_mul]
    refine mul_le_mul_of_nonneg_left ?_ zero_le
    -- linearity
    have hA : ∀ (κ' : Kernel Ω R3) [IsFiniteKernel κ'], Measurable fun ξ : R3 => ∫ x, ee (r⁻¹ • ξ) x ∂(κ' ω) := fun κ' _ => by
      have h1 : Measurable fun ξ : R3 => (ω, r⁻¹ • ξ) := by fun_prop
      exact (meas_fourier κ').comp h1
    have hin : ∀ (κ' : Kernel Ω R3) [IsFiniteKernel κ'] (y : R3),
        Integrable (fun ξ => ee (-(r⁻¹ • ξ)) y * ∫ x, ee (r⁻¹ • ξ) x ∂(κ' ω)) gamma3 := fun κ' _ y => by
      refine Integrable.of_bound (Measurable.aestronglyMeasurable (Measurable.mul (Continuous.measurable
        (by unfold ee; fun_prop)) (hA κ'))) ((κ' ω).real univ) (Eventually.of_forall fun ξ => ?_)
      rw [norm_mul, norm_ee, one_mul]; exact norm_fourier_le ω _
    have hout : ∀ (κ' : Kernel Ω R3) [IsFiniteKernel κ'],
        Integrable (fun y => (Φ y : ℂ) * ∫ ξ, ee (-(r⁻¹ • ξ)) y * ∫ x, ee (r⁻¹ • ξ) x ∂(κ' ω) ∂gamma3) := fun κ' _ => by
      refine (hΦi.norm.mul_const ((κ' ω).real univ)).mono' ?_ (Eventually.of_forall fun y => ?_)
      · refine ((Complex.continuous_ofReal.comp hΦ).aestronglyMeasurable).mul ?_
        have h1 : Measurable fun q : R3 × R3 => ee (-(r⁻¹ • q.2)) q.1 * ∫ x, ee (r⁻¹ • q.2) x ∂(κ' ω) :=
          Measurable.mul (Continuous.measurable (by unfold ee; fun_prop)) ((hA κ').comp measurable_snd)
        exact (h1.stronglyMeasurable.integral_prod_right' (ν := gamma3)).aestronglyMeasurable
      · rw [norm_mul, Complex.norm_real]
        refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
        refine (norm_integral_le_of_norm_le (integrable_const ((κ' ω).real univ)) (Eventually.of_forall fun ξ => ?_)).trans (by simp)
        rw [norm_mul, norm_ee, one_mul]; exact norm_fourier_le ω _
    rw [← integral_sub (hout (κ i)) (hout κ₀)]
    refine (enorm_integral_le_lintegral_enorm _).trans ?_
    rw [← lintegral_mul_const _ hΦ.enorm.measurable]
    refine lintegral_mono fun y => ?_
    rw [← mul_sub, enorm_mul, ← integral_sub (hin (κ i) y) (hin κ₀ y)]
    have e1 : ‖(Φ y : ℂ)‖ₑ = ‖Φ y‖ₑ := by rw [← ofReal_norm, Complex.norm_real, ofReal_norm]
    rw [e1]
    refine mul_le_mul_of_nonneg_left ((enorm_integral_le_lintegral_enorm _).trans (lintegral_mono fun ξ => ?_)) zero_le
    rw [← mul_sub, enorm_mul, ← ofReal_norm (ee _ _), norm_ee, ENNReal.ofReal_one, one_mul]
  refine (lintegral_mono hp).trans (le_of_eq ?_)
  have hm1 : Measurable fun ω => ∫⁻ ξ, ‖H i ω ξ‖ₑ ∂gamma3 := (hHm i).enorm.lintegral_prod_right'
  rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one, lintegral_const_mul _ (hm1.const_mul _),
    lintegral_const_mul _ hm1, lintegral_lintegral_swap (hHm i).enorm.aemeasurable]

/-- Cutoff. -/
def cut (R : ℝ) (x : R3) : ℝ := max 0 (min 1 (R + 1 - ‖x‖))

lemma cont_cut (R : ℝ) : Continuous (cut R) := by unfold cut; fun_prop
lemma cut_mem (R : ℝ) (x : R3) : 0 ≤ cut R x ∧ cut R x ≤ 1 := ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
lemma cut_cpt (R : ℝ) : HasCompactSupport (cut R) :=
  HasCompactSupport.intro (isCompact_closedBall (0 : R3) (R + 1)) fun x hx => by
    rw [mem_closedBall_zero_iff, not_le] at hx
    rw [cut, max_eq_left ((min_le_right _ _).trans (by linarith))]
lemma tendsto_cut (x : R3) : Tendsto (fun n : ℕ => cut n x) atTop (𝓝 1) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop ‖x‖] with n hn
  rw [cut, min_eq_left (by linarith), max_eq_right zero_le_one]

/-- **Random continuity theorem.** -/
theorem levy_in_mean (hC0 : 0 ≤ C) (hC : ∀ i ω, κ i ω univ ≤ ENNReal.ofReal C)
    (hC' : ∀ ω, κ₀ ω univ ≤ ENNReal.ofReal C)
    (h : ∀ ξ : R3, Tendsto (fun i => ∫⁻ ω, ‖∫ x, ee ξ x ∂(κ i ω) - ∫ x, ee ξ x ∂(κ₀ ω)‖ₑ ∂P) l (𝓝 0))
    {Φ : R3 → ℝ} (hΦ : Continuous Φ) {B : ℝ} (hB : ∀ x, |Φ x| ≤ B) :
    Tendsto (fun i => ∫⁻ ω, ‖∫ x, Φ x ∂(κ i ω) - ∫ x, Φ x ∂(κ₀ ω)‖ₑ ∂P) l (𝓝 0) := by
  have : ∀ i, IsFiniteKernel (κ i) := fun i => finite_of_bound (hC i)
  have := finite_of_bound hC'
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  -- the mass outside large balls under the limit
  set t : ℕ → ℝ≥0∞ := fun n => ∫⁻ ω, ENNReal.ofReal (2 * B * ∫ x, (1 - cut n x) ∂(κ₀ ω)) ∂P with ht
  have htm : ∀ n : ℕ, Measurable fun ω => ENNReal.ofReal (2 * B * ∫ x, (1 - cut n x) ∂(κ₀ ω)) := fun n => by
    have h1 : StronglyMeasurable fun x : R3 => 1 - cut n x := (continuous_const.sub (cont_cut n)).stronglyMeasurable
    exact ((h1.integral_kernel (κ := κ₀)).measurable.const_mul _).ennreal_ofReal
  have hcutb : ∀ (n : ℕ) x, ‖1 - cut n x‖ ≤ 1 := fun n x => by
    have := cut_mem n x; rw [Real.norm_of_nonneg (by linarith)]; linarith
  have htl : Tendsto t atTop (𝓝 0) := by
    have e0 : (0 : ℝ≥0∞) = ∫⁻ _ω, (0 : ℝ≥0∞) ∂P := by simp
    rw [e0]
    refine tendsto_lintegral_of_dominated_convergence (fun _ => ENNReal.ofReal (2 * B * C)) htm
      (fun n => Eventually.of_forall fun ω => ?_) (by simp) (Eventually.of_forall fun ω => ?_)
    · refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ (by positivity))
      refine (le_abs_self _).trans ((norm_integral_le_of_norm_le (integrable_const (1 : ℝ))
        (Eventually.of_forall (hcutb n))).trans ?_)
      rw [integral_const, smul_eq_mul, mul_one]; exact real_le_of_bound hC0 hC' ω
    · have h1 : Tendsto (fun n : ℕ => ∫ x, (1 - cut n x) ∂(κ₀ ω)) atTop (𝓝 (∫ _x, (0 : ℝ) ∂(κ₀ ω))) := by
        refine tendsto_integral_of_dominated_convergence (fun _ => 1)
          (fun n => (continuous_const.sub (cont_cut n)).aestronglyMeasurable) (integrable_const _)
          (fun n => Eventually.of_forall (hcutb n)) (Eventually.of_forall fun x => ?_)
        have := (tendsto_cut x).const_sub 1; simpa using this
      rw [integral_zero] at h1
      have h2 := (ENNReal.continuous_ofReal.tendsto _).comp (h1.const_mul (2 * B))
      simpa [Function.comp_def] using h2
  refine tendsto_zero_of_approx fun ε hε => ?_
  obtain ⟨n, hn⟩ := (htl.eventually (gt_mem_nhds hε)).exists
  have hΦc : Continuous fun x => Φ x * cut n x := hΦ.mul (cont_cut n)
  have h1 := levy_cc (P := P) hC0 hC hC' h hΦc ((cut_cpt n).mul_left)
  have h2 := levy_cc (P := P) hC0 hC hC' h (cont_cut n) (cut_cpt n)
  have h3 := h 0
  refine ⟨fun i => t n + ((∫⁻ ω, ‖∫ x, Φ x * cut n x ∂(κ i ω) - ∫ x, Φ x * cut n x ∂(κ₀ ω)‖ₑ ∂P) +
    (ENNReal.ofReal B * (∫⁻ ω, ‖∫ x, cut n x ∂(κ i ω) - ∫ x, cut n x ∂(κ₀ ω)‖ₑ ∂P) +
      ENNReal.ofReal B * ∫⁻ ω, ‖∫ x, ee 0 x ∂(κ i ω) - ∫ x, ee 0 x ∂(κ₀ ω)‖ₑ ∂P)), t n, hn, ?_, fun i => ?_⟩
  · have h4 := (tendsto_const_nhds (x := t n)).add (h1.add ((ENNReal.Tendsto.const_mul (a := ENNReal.ofReal B) h2
      (Or.inr ENNReal.ofReal_ne_top)).add (ENNReal.Tendsto.const_mul (a := ENNReal.ofReal B) h3
      (Or.inr ENNReal.ofReal_ne_top))))
    simpa using h4
  -- pointwise estimate
  have hK : ∀ {g : R3 → ℝ} (_ : Continuous g) {b : ℝ} (_ : ∀ x, |g x| ≤ b) (κ' : Kernel Ω R3) [IsFiniteKernel κ'],
      Measurable (fun ω => ∫ x, g x ∂(κ' ω)) ∧ ∀ ω, Integrable g (κ' ω) := fun {g} hg {b} hb κ' _ =>
    ⟨(hg.stronglyMeasurable.integral_kernel (κ := κ')).measurable, fun ω =>
      Integrable.of_bound hg.aestronglyMeasurable b (Eventually.of_forall hb)⟩
  have hcb : ∀ x, |cut n x| ≤ 1 := fun x => by rw [abs_of_nonneg (cut_mem n x).1]; exact (cut_mem n x).2
  have hΦb : ∀ x, |Φ x * cut n x| ≤ B := fun x => by
    rw [abs_mul]; exact (mul_le_mul (hB x) (hcb x) (abs_nonneg _) hB0).trans (mul_one _).le
  have hp : ∀ ω, ‖∫ x, Φ x ∂(κ i ω) - ∫ x, Φ x ∂(κ₀ ω)‖ₑ ≤ ENNReal.ofReal (2 * B * ∫ x, (1 - cut n x) ∂(κ₀ ω)) +
      (‖∫ x, Φ x * cut n x ∂(κ i ω) - ∫ x, Φ x * cut n x ∂(κ₀ ω)‖ₑ +
      (ENNReal.ofReal B * ‖∫ x, cut n x ∂(κ i ω) - ∫ x, cut n x ∂(κ₀ ω)‖ₑ +
        ENNReal.ofReal B * ‖∫ x, ee 0 x ∂(κ i ω) - ∫ x, ee 0 x ∂(κ₀ ω)‖ₑ)) := by
    intro ω
    have hd : ∀ (κ' : Kernel Ω R3) [IsFiniteKernel κ'], |∫ x, Φ x ∂(κ' ω) - ∫ x, Φ x * cut n x ∂(κ' ω)| ≤
        B * ∫ x, (1 - cut n x) ∂(κ' ω) ∧ ∫ x, (1 - cut n x) ∂(κ' ω) = (κ' ω).real univ - ∫ x, cut n x ∂(κ' ω) := by
      intro κ' _
      have i1 := (hK hΦ hB κ').2 ω
      have i2 := (hK hΦc hΦb κ').2 ω
      have i3 := (hK (cont_cut n) hcb κ').2 ω
      have e2 : ∫ x, (1 - cut n x) ∂(κ' ω) = (κ' ω).real univ - ∫ x, cut n x ∂(κ' ω) := by
        rw [integral_sub (integrable_const _) i3, integral_const, smul_eq_mul, mul_one]
      refine ⟨?_, e2⟩
      rw [← integral_sub i1 i2, ← integral_const_mul]
      have i4 : Integrable (fun x => B * (1 - cut n x)) (κ' ω) := ((integrable_const (1 : ℝ)).sub i3).const_mul B
      refine norm_integral_le_of_norm_le (f := fun x => Φ x - Φ x * cut n x) i4 (Eventually.of_forall fun x => ?_)
      have := cut_mem n x
      rw [Real.norm_eq_abs, show Φ x - Φ x * cut n x = Φ x * (1 - cut n x) by ring, abs_mul,
        abs_of_nonneg (show 0 ≤ 1 - cut n x by linarith)]
      exact mul_le_mul_of_nonneg_right (hB x) (by linarith)
    obtain ⟨a1, a2⟩ := hd (κ i)
    obtain ⟨b1, b2⟩ := hd κ₀
    have hee : ∀ (κ' : Kernel Ω R3) [IsFiniteKernel κ'], ∫ x, ee 0 x ∂(κ' ω) = (((κ' ω).real univ : ℝ) : ℂ) := fun κ' _ => by
      have : ∀ x, ee 0 x = 1 := fun x => by simp [ee]
      simp only [this]; simp
    have hr : ‖∫ x, Φ x ∂(κ i ω) - ∫ x, Φ x ∂(κ₀ ω)‖ ≤ 2 * B * (∫ x, (1 - cut n x) ∂(κ₀ ω)) +
        (‖∫ x, Φ x * cut n x ∂(κ i ω) - ∫ x, Φ x * cut n x ∂(κ₀ ω)‖ +
        (B * ‖∫ x, cut n x ∂(κ i ω) - ∫ x, cut n x ∂(κ₀ ω)‖ +
          B * ‖∫ x, ee 0 x ∂(κ i ω) - ∫ x, ee 0 x ∂(κ₀ ω)‖)) := by
      rw [hee, hee, ← Complex.ofReal_sub, Complex.norm_real]
      simp only [Real.norm_eq_abs]
      have c1 : ∫ x, (1 - cut n x) ∂(κ i ω) ≤ ∫ x, (1 - cut n x) ∂(κ₀ ω) +
          |∫ x, cut n x ∂(κ i ω) - ∫ x, cut n x ∂(κ₀ ω)| + |(κ i ω).real univ - (κ₀ ω).real univ| := by
        rw [a2, b2]
        linarith [neg_abs_le (∫ x, cut n x ∂(κ i ω) - ∫ x, cut n x ∂(κ₀ ω)), le_abs_self ((κ i ω).real univ - (κ₀ ω).real univ)]
      have c2 := mul_le_mul_of_nonneg_left c1 hB0
      have c3 : |∫ x, Φ x ∂(κ i ω) - ∫ x, Φ x ∂(κ₀ ω)| ≤ |∫ x, Φ x ∂(κ i ω) - ∫ x, Φ x * cut n x ∂(κ i ω)| +
          |∫ x, Φ x * cut n x ∂(κ i ω) - ∫ x, Φ x * cut n x ∂(κ₀ ω)| +
          |∫ x, Φ x ∂(κ₀ ω) - ∫ x, Φ x * cut n x ∂(κ₀ ω)| := by
        have d1 := abs_add_le (∫ x, Φ x ∂(κ i ω) - ∫ x, Φ x * cut n x ∂(κ i ω))
          (∫ x, Φ x * cut n x ∂(κ i ω) - ∫ x, Φ x * cut n x ∂(κ₀ ω))
        have d2 := abs_sub (∫ x, Φ x ∂(κ i ω) - ∫ x, Φ x * cut n x ∂(κ i ω) +
          (∫ x, Φ x * cut n x ∂(κ i ω) - ∫ x, Φ x * cut n x ∂(κ₀ ω))) (∫ x, Φ x ∂(κ₀ ω) - ∫ x, Φ x * cut n x ∂(κ₀ ω))
        rw [show ∫ x, Φ x ∂(κ i ω) - ∫ x, Φ x * cut n x ∂(κ i ω) +
          (∫ x, Φ x * cut n x ∂(κ i ω) - ∫ x, Φ x * cut n x ∂(κ₀ ω)) - (∫ x, Φ x ∂(κ₀ ω) - ∫ x, Φ x * cut n x ∂(κ₀ ω)) =
          ∫ x, Φ x ∂(κ i ω) - ∫ x, Φ x ∂(κ₀ ω) by ring] at d2
        linarith
      linarith
    have hint0 : 0 ≤ ∫ x, (1 - cut n x) ∂(κ₀ ω) := integral_nonneg fun x => by have := cut_mem n x; simp only [Pi.zero_apply]; linarith
    have := ENNReal.ofReal_le_ofReal hr
    rwa [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul hB0, ENNReal.ofReal_mul hB0,
      ofReal_norm, ofReal_norm, ofReal_norm, ofReal_norm] at this
  refine (lintegral_mono hp).trans (le_of_eq ?_)
  have m1 : Measurable fun ω => ‖∫ x, Φ x * cut n x ∂(κ i ω) - ∫ x, Φ x * cut n x ∂(κ₀ ω)‖ₑ :=
    ((hK hΦc hΦb (κ i)).1.sub (hK hΦc hΦb κ₀).1).enorm
  have m2 : Measurable fun ω => ENNReal.ofReal B * ‖∫ x, cut n x ∂(κ i ω) - ∫ x, cut n x ∂(κ₀ ω)‖ₑ :=
    (((hK (cont_cut n) hcb (κ i)).1.sub (hK (cont_cut n) hcb κ₀).1).enorm).const_mul _
  rw [lintegral_add_left (htm n), lintegral_add_left m1, lintegral_add_left m2,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]

end

end

end Anderson3D.Diffu
