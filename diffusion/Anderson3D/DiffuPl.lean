import Anderson3D.DiffuCov
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Diffusion, analytic part: Laplace average = resolvent integral

`plancherel_aec`: Plancherel for integrable bounded a.e. continuous functions on the line (proved by a Gaussian
weight; Mathlib's Plancherel theorem is not used).
`laplace_resolvent`: `∫ ⟪R(E+iη)φ, U_p R(E+iη)φ⟫ dE = 2π ∫_0^∞ exp(-2ηs) ⟪exp(-isH)φ, U_p exp(-isH)φ⟫ ds`.
-/

namespace Anderson3D.Diffu

open MeasureTheory Set Filter Topology Anderson3D Anderson3D.Operator Anderson3D.VectorSpectral
open scoped InnerProductSpace ENNReal ComplexConjugate

noncomputable section

/-- `ĝ(E) = ∫ exp(iEs) g(s) ds`. -/
def ft (g : ℝ → ℂ) (E : ℝ) : ℂ := ∫ s : ℝ, Complex.exp (Complex.I * E * s) * g s

lemma norm_expI (a b : ℝ) : ‖Complex.exp (Complex.I * a * b)‖ = 1 := by
  rw [show Complex.I * (a : ℂ) * b = ((a * b : ℝ) : ℂ) * Complex.I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

lemma continuous_ft {g : ℝ → ℂ} (hg : Integrable g) : Continuous (ft g) := by
  refine continuous_of_dominated (bound := fun s => ‖g s‖) (fun E => ?_) (fun E => ?_) hg.norm ?_
  · exact (Continuous.aestronglyMeasurable (by fun_prop)).mul hg.aestronglyMeasurable
  · exact Eventually.of_forall fun s => by rw [norm_mul, norm_expI, one_mul]
  · exact Eventually.of_forall fun s => by fun_prop

lemma norm_ft_le (g : ℝ → ℂ) (E : ℝ) : ‖ft g E‖ ≤ ∫ s, ‖g s‖ :=
  (norm_integral_le_integral_norm _).trans (le_of_eq (integral_congr_ae (Eventually.of_forall fun s => by
    change ‖Complex.exp (Complex.I * E * s) * g s‖ = _
    rw [norm_mul, norm_expI, one_mul])))

/-- Gaussian weight. -/
def gw (δ x : ℝ) : ℝ := Real.exp (-(δ ^ 2 / 4) * x ^ 2)

lemma integrable_gw {δ : ℝ} (hδ : 0 < δ) : Integrable (gw δ) := integrable_exp_neg_mul_sq (by positivity)

lemma gauss_int {δ : ℝ} (hδ : 0 < δ) (x : ℝ) :
    ∫ E : ℝ, Complex.exp (Complex.I * E * x) * (gw δ E : ℂ) =
      ((2 * √Real.pi / δ * Real.exp (-(x / δ) ^ 2) : ℝ) : ℂ) := by
  have h := fourierIntegral_gaussian (b := ((δ ^ 2 / 4 : ℝ) : ℂ)) (by rw [Complex.ofReal_re]; positivity) (x : ℂ)
  have e : (fun E : ℝ => Complex.exp (Complex.I * E * x) * (gw δ E : ℂ)) =
      fun E : ℝ => Complex.exp (Complex.I * x * E) * Complex.exp (-((δ ^ 2 / 4 : ℝ) : ℂ) * E ^ 2) := by
    funext E
    rw [gw]; push_cast; ring_nf
  rw [e, h]
  have h1 : ((Real.pi : ℂ) / ((δ ^ 2 / 4 : ℝ) : ℂ)) ^ (1 / 2 : ℂ) = ((2 * √Real.pi / δ : ℝ) : ℂ) := by
    rw [← Complex.ofReal_div, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_cpow (by positivity), ← Real.sqrt_eq_rpow]
    congr 1
    rw [show Real.pi / (δ ^ 2 / 4) = Real.pi * (2 / δ) ^ 2 by field_simp; ring, Real.sqrt_mul Real.pi_pos.le,
      Real.sqrt_sq (by positivity)]
    ring
  rw [h1, Complex.ofReal_mul]
  congr 1
  push_cast
  congr 1
  have : (δ : ℂ) ≠ 0 := by exact_mod_cast hδ.ne'
  field_simp

/-- Weighted Plancherel identity. -/
lemma weighted {g : ℝ → ℂ} (hg : Integrable g) {δ : ℝ} (hδ : 0 < δ) :
    ((∫ E, gw δ E * ‖ft g E‖ ^ 2 : ℝ) : ℂ) =
      ∫ s, g s * ∫ w, conj (g (s + δ * w)) * ((2 * √Real.pi * Real.exp (-w ^ 2) : ℝ) : ℂ) := by
  have hc := continuous_ft hg
  -- first exchange
  have h1 : ((∫ E, gw δ E * ‖ft g E‖ ^ 2 : ℝ) : ℂ) =
      ∫ E : ℝ, ∫ s : ℝ, (gw δ E : ℂ) * conj (ft g E) * (Complex.exp (Complex.I * E * s) * g s) := by
    rw [← integral_complex_ofReal]
    refine integral_congr_ae (Eventually.of_forall fun E => ?_)
    simp only
    rw [integral_const_mul, mul_assoc, show (∫ s : ℝ, Complex.exp (Complex.I * E * s) * g s) = ft g E from rfl,
      mul_comm (conj _), Complex.mul_conj, Complex.normSq_eq_norm_sq]
    push_cast; ring
  have hi1 : Integrable (Function.uncurry fun E s : ℝ =>
      (gw δ E : ℂ) * conj (ft g E) * (Complex.exp (Complex.I * E * s) * g s)) (volume.prod volume) := by
    have hd : Integrable (fun p : ℝ × ℝ => (gw δ p.1 * ∫ s, ‖g s‖) * ‖g p.2‖) (volume.prod volume) :=
      ((integrable_gw hδ).mul_const _).mul_prod hg.norm
    refine hd.mono' ?_ (Eventually.of_forall fun p => ?_)
    · have : Continuous (gw δ) := by unfold gw; fun_prop
      refine AEStronglyMeasurable.mul (Continuous.aestronglyMeasurable ?_)
        (AEStronglyMeasurable.mul (Continuous.aestronglyMeasurable (by fun_prop)) hg.aestronglyMeasurable.comp_snd)
      exact (Complex.continuous_ofReal.comp (this.comp continuous_fst)).mul
        (Complex.continuous_conj.comp (hc.comp continuous_fst))
    · simp only [Function.uncurry, norm_mul, norm_expI, one_mul, RCLike.norm_conj, Complex.norm_real]
      have h0 : 0 < gw δ p.1 := Real.exp_pos _
      rw [Real.norm_of_nonneg h0.le]
      gcongr
      exact norm_ft_le g p.1
  rw [h1, integral_integral_swap hi1]
  refine integral_congr_ae (Eventually.of_forall fun s => ?_)
  simp only
  -- second exchange, for fixed `s`
  have h2 : (∫ E : ℝ, (gw δ E : ℂ) * conj (ft g E) * (Complex.exp (Complex.I * E * s) * g s)) =
      g s * ∫ E : ℝ, ∫ r : ℝ, conj (g r) * (Complex.exp (Complex.I * E * ((s - r : ℝ) : ℂ)) * (gw δ E : ℂ)) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun E => ?_)
    simp only
    have h3 : conj (ft g E) = ∫ r : ℝ, conj (Complex.exp (Complex.I * E * r) * g r) := integral_conj.symm
    rw [h3, show (gw δ E : ℂ) * (∫ r : ℝ, conj (Complex.exp (Complex.I * E * r) * g r)) *
      (Complex.exp (Complex.I * E * s) * g s) = g s * ((gw δ E * Complex.exp (Complex.I * E * s)) *
        ∫ r : ℝ, conj (Complex.exp (Complex.I * E * r) * g r)) by ring, ← integral_const_mul]
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun r => ?_)
    simp only [map_mul, ← Complex.exp_conj, Complex.conj_I, Complex.conj_ofReal]
    rw [show Complex.I * (E : ℂ) * ((s - r : ℝ) : ℂ) = Complex.I * E * s + -Complex.I * E * r by push_cast; ring,
      Complex.exp_add]
    ring
  have hi2 : Integrable (Function.uncurry fun E r : ℝ =>
      conj (g r) * (Complex.exp (Complex.I * E * ((s - r : ℝ) : ℂ)) * (gw δ E : ℂ))) (volume.prod volume) := by
    have hd : Integrable (fun p : ℝ × ℝ => gw δ p.1 * ‖g p.2‖) (volume.prod volume) :=
      (integrable_gw hδ).mul_prod hg.norm
    refine hd.mono' ?_ (Eventually.of_forall fun p => ?_)
    · have : Continuous (gw δ) := by unfold gw; fun_prop
      refine AEStronglyMeasurable.mul ?_ (Continuous.aestronglyMeasurable ?_)
      · exact Complex.continuous_conj.comp_aestronglyMeasurable hg.aestronglyMeasurable.comp_snd
      · exact Continuous.mul (by fun_prop) (Complex.continuous_ofReal.comp (this.comp continuous_fst))
    · simp only [Function.uncurry, norm_mul, norm_expI, one_mul, RCLike.norm_conj, Complex.norm_real]
      have h0 : 0 < gw δ p.1 := Real.exp_pos _
      rw [Real.norm_of_nonneg h0.le, mul_comm]
  rw [h2, integral_integral_swap hi2]
  congr 1
  -- substitution `r = s + δ w`
  have h4 : ∀ r, (∫ E : ℝ, conj (g r) * (Complex.exp (Complex.I * E * ((s - r : ℝ) : ℂ)) * (gw δ E : ℂ))) =
      conj (g r) * ((2 * √Real.pi / δ * Real.exp (-((s - r) / δ) ^ 2) : ℝ) : ℂ) := fun r => by
    rw [integral_const_mul, gauss_int hδ]
  simp only [h4]
  have h5 := Measure.integral_comp_mul_left
    (fun w => conj (g (s + w)) * ((2 * √Real.pi / δ * Real.exp (-((s - (s + w)) / δ) ^ 2) : ℝ) : ℂ)) δ
  rw [integral_add_left_eq_self
    (fun r => conj (g r) * ((2 * √Real.pi / δ * Real.exp (-((s - r) / δ) ^ 2) : ℝ) : ℂ)) s] at h5
  rw [abs_of_pos (inv_pos.2 hδ), eq_comm, inv_smul_eq_iff₀ hδ.ne', ← integral_smul] at h5
  rw [h5]
  refine integral_congr_ae (Eventually.of_forall fun w => ?_)
  simp only [Complex.real_smul]
  have h6 : (s - (s + δ * w)) / δ = -w := by field_simp; ring
  rw [h6, neg_sq, mul_left_comm, ← Complex.ofReal_mul]
  congr 2
  field_simp

/-- **Plancherel** for integrable, bounded, almost everywhere continuous functions. -/
theorem plancherel_aec {g : ℝ → ℂ} (hg : Integrable g) {M : ℝ} (hM : ∀ s, ‖g s‖ ≤ M)
    (hc : ∀ᵐ s, ContinuousAt g s) :
    ∫⁻ E, ‖ft g E‖ₑ ^ 2 = ENNReal.ofReal (2 * Real.pi * ∫ s, ‖g s‖ ^ 2) := by
  set δ : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1) with hδ
  have hpos : ∀ n, 0 < δ n := fun n => by positivity
  have hlim : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have hcf := continuous_ft hg
  have hgw : Integrable fun w : ℝ => 2 * √Real.pi * Real.exp (-w ^ 2) := by
    have := (integrable_exp_neg_mul_sq (b := 1) one_pos).const_mul (2 * √Real.pi)
    simpa using this
  have hgi : ∫ w : ℝ, 2 * √Real.pi * Real.exp (-w ^ 2) = 2 * Real.pi := by
    have := integral_gaussian 1
    simp only [neg_mul, one_mul, div_one] at this
    rw [integral_const_mul, this, mul_assoc, Real.mul_self_sqrt Real.pi_pos.le]
  -- the limit of the right sides
  have hR : Tendsto (fun n => ∫ s, g s * ∫ w, conj (g (s + δ n * w)) *
      ((2 * √Real.pi * Real.exp (-w ^ 2) : ℝ) : ℂ)) atTop (𝓝 ((2 * Real.pi * ∫ s, ‖g s‖ ^ 2 : ℝ) : ℂ)) := by
    have hm : ∀ n s, AEStronglyMeasurable (fun w => conj (g (s + δ n * w)) *
        ((2 * √Real.pi * Real.exp (-w ^ 2) : ℝ) : ℂ)) volume := fun n s => by
      refine (Complex.continuous_conj.comp_aestronglyMeasurable ?_).mul
        (Complex.continuous_ofReal.comp_aestronglyMeasurable hgw.aestronglyMeasurable)
      have h1 := (hg.comp_add_left s).comp_mul_left' (hpos n).ne'
      exact h1.aestronglyMeasurable
    have hb : ∀ n s w, ‖conj (g (s + δ n * w)) * ((2 * √Real.pi * Real.exp (-w ^ 2) : ℝ) : ℂ)‖ ≤
        M * (2 * √Real.pi * Real.exp (-w ^ 2)) := fun n s w => by
      rw [norm_mul, RCLike.norm_conj, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_right (hM _) (by positivity)
    have he : ((2 * Real.pi * ∫ s, ‖g s‖ ^ 2 : ℝ) : ℂ) = ∫ s, g s * (conj (g s) * ((2 * Real.pi : ℝ) : ℂ)) := by
      rw [← integral_const_mul, ← integral_complex_ofReal]
      refine integral_congr_ae (Eventually.of_forall fun s => ?_)
      simp only
      rw [← mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; ring
    rw [he]
    refine tendsto_integral_of_dominated_convergence (fun s => ‖g s‖ * (M * (2 * Real.pi))) (fun n => ?_)
      (hg.norm.mul_const _) (fun n => Eventually.of_forall fun s => ?_) ?_
    · refine hg.aestronglyMeasurable.mul ?_
      have h2 : AEStronglyMeasurable (fun p : ℝ × ℝ => conj (g (p.1 + δ n * p.2)) *
          ((2 * √Real.pi * Real.exp (-p.2 ^ 2) : ℝ) : ℂ)) (volume.prod volume) := by
        refine (Complex.continuous_conj.comp_aestronglyMeasurable ?_).mul
          (Continuous.aestronglyMeasurable (by fun_prop))
        have hq : Measure.QuasiMeasurePreserving (fun p : ℝ × ℝ => p.1 + δ n * p.2) (volume.prod volume) volume := by
          refine QuasiMeasurePreserving.prod_of_left (by fun_prop) (Eventually.of_forall fun w => ?_)
          exact (measurePreserving_add_right volume (δ n * w)).quasiMeasurePreserving
        exact hg.aestronglyMeasurable.comp_quasiMeasurePreserving hq
      exact h2.integral_prod_right'
    · rw [norm_mul]
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      refine (norm_integral_le_of_norm_le (hgw.const_mul M) (Eventually.of_forall (hb n s))).trans ?_
      rw [integral_const_mul, hgi]
    · filter_upwards [hc] with s hs
      refine tendsto_const_nhds.mul ?_
      have h7 : conj (g s) * ((2 * Real.pi : ℝ) : ℂ) =
          ∫ w, conj (g s) * ((2 * √Real.pi * Real.exp (-w ^ 2) : ℝ) : ℂ) := by
        rw [integral_const_mul, integral_complex_ofReal, hgi]
      rw [h7]
      refine tendsto_integral_of_dominated_convergence _ (fun n => hm n s) (hgw.const_mul M)
        (fun n => Eventually.of_forall (hb n s)) (Eventually.of_forall fun w => ?_)
      refine Tendsto.mul_const _ ((Complex.continuous_conj.tendsto _).comp (hs.tendsto.comp ?_))
      have := (hlim.mul_const w).const_add s
      simpa using this
  have hR2 : Tendsto (fun n => ∫ E, gw (δ n) E * ‖ft g E‖ ^ 2) atTop (𝓝 (2 * Real.pi * ∫ s, ‖g s‖ ^ 2)) := by
    have h8 := (Complex.continuous_re.tendsto _).comp hR
    refine h8.congr fun n => ?_
    simp only [Function.comp_apply]
    rw [← weighted hg (hpos n), Complex.ofReal_re]
  have hgint : ∀ n, Integrable fun E => gw (δ n) E * ‖ft g E‖ ^ 2 := fun n => by
    refine ((integrable_gw (hpos n)).mul_const ((∫ s, ‖g s‖) ^ 2)).mono' ?_ (Eventually.of_forall fun E => ?_)
    · unfold gw; exact Continuous.aestronglyMeasurable (by fun_prop)
    · have h0 : 0 < gw (δ n) E := Real.exp_pos _
      rw [Real.norm_of_nonneg (by positivity)]
      gcongr
      exact norm_ft_le g E
  have hL : Tendsto (fun n => ∫⁻ E, ENNReal.ofReal (gw (δ n) E * ‖ft g E‖ ^ 2)) atTop
      (𝓝 (∫⁻ E, ‖ft g E‖ₑ ^ 2)) := by
    refine lintegral_tendsto_of_tendsto_of_monotone (fun n => (hgint n).aemeasurable.ennreal_ofReal)
      (Eventually.of_forall fun E n m hnm => ?_) (Eventually.of_forall fun E => ?_)
    · refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ (by positivity))
      refine Real.exp_le_exp.2 ?_
      have h9 : δ m ≤ δ n := one_div_le_one_div_of_le (by positivity) (by simpa using hnm)
      have : δ m ^ 2 ≤ δ n ^ 2 := pow_le_pow_left₀ (hpos m).le h9 2
      nlinarith [sq_nonneg E]
    · have h9 : Tendsto (fun n => ENNReal.ofReal (gw (δ n) E * ‖ft g E‖ ^ 2)) atTop
          (𝓝 (ENNReal.ofReal (1 * ‖ft g E‖ ^ 2))) := by
        refine (ENNReal.continuous_ofReal.tendsto _).comp (Tendsto.mul_const _ ?_)
        have : Tendsto (fun n => Real.exp (-(δ n ^ 2 / 4) * E ^ 2)) atTop (𝓝 (Real.exp (-(0 ^ 2 / 4) * E ^ 2))) :=
          (Continuous.tendsto (f := fun d : ℝ => Real.exp (-(d ^ 2 / 4) * E ^ 2)) (by fun_prop) 0).comp hlim
        simpa [gw] using this
      rwa [one_mul, ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm] at h9
  refine tendsto_nhds_unique hL ?_
  refine ((ENNReal.continuous_ofReal.tendsto _).comp hR2).congr fun n => ?_
  exact ofReal_integral_eq_lintegral_ofReal (hgint n) (Eventually.of_forall fun E => by
    have h0 : 0 < gw (δ n) E := Real.exp_pos _
    positivity)

/-! ### Resolvent as a Laplace transform -/

variable {σ : ℝ}

lemma integral4 {ι : Type*} [MeasurableSpace ι] {μ : Measure ι} {f₁ f₂ f₃ f₄ : ι → ℂ} (h₁ : Integrable f₁ μ)
    (h₂ : Integrable f₂ μ) (h₃ : Integrable f₃ μ) (h₄ : Integrable f₄ μ) :
    ∫ s, (f₁ s - f₂ s - f₃ s + f₄ s) ∂μ = ∫ s, f₁ s ∂μ - ∫ s, f₂ s ∂μ - ∫ s, f₃ s ∂μ + ∫ s, f₄ s ∂μ := by
  have e1 : ∫ s, (f₁ s - f₂ s - f₃ s + f₄ s) ∂μ = ∫ s, (f₁ s - f₂ s - f₃ s) ∂μ + ∫ s, f₄ s ∂μ :=
    integral_add ((h₁.sub h₂).sub h₃) h₄
  have e2 : ∫ s, (f₁ s - f₂ s - f₃ s) ∂μ = ∫ s, (f₁ s - f₂ s) ∂μ - ∫ s, f₃ s ∂μ := integral_sub (h₁.sub h₂) h₃
  rw [e1, e2, integral_sub h₁ h₂]

/-- Polarization: a scalar integral identity for diagonal matrix elements extends to all matrix elements. -/
lemma polarize {ι : Type*} [MeasurableSpace ι] {μ : Measure ι} {A : Op3D} {B : ι → Op3D} {c : ι → ℂ}
    (hi : ∀ ψ, Integrable (fun s => c s * ⟪ψ, B s ψ⟫_ℂ) μ)
    (h : ∀ ψ, ⟪ψ, A ψ⟫_ℂ = ∫ s, c s * ⟪ψ, B s ψ⟫_ℂ ∂μ) (x y : Hilb3D) :
    ⟪x, A y⟫_ℂ = ∫ s, c s * ⟪x, B s y⟫_ℂ ∂μ := by
  have hp : ∀ T : Op3D, ⟪x, T y⟫_ℂ = (1 / 4 : ℂ) * ⟪x + y, T (x + y)⟫_ℂ - (1 / 4 : ℂ) * ⟪x - y, T (x - y)⟫_ℂ -
      (Complex.I / 4) * ⟪x + Complex.I • y, T (x + Complex.I • y)⟫_ℂ +
      (Complex.I / 4) * ⟪x - Complex.I • y, T (x - Complex.I • y)⟫_ℂ := by
    intro T
    simp only [map_add, map_sub, map_smul, inner_add_left, inner_add_right, inner_sub_left, inner_sub_right,
      inner_smul_left, inner_smul_right, Complex.conj_I]
    ring_nf
    simp only [Complex.I_sq]; ring
  have e : (fun s => c s * ⟪x, B s y⟫_ℂ) = fun s =>
      (1 / 4 : ℂ) * (c s * ⟪x + y, B s (x + y)⟫_ℂ) - (1 / 4 : ℂ) * (c s * ⟪x - y, B s (x - y)⟫_ℂ) -
      (Complex.I / 4) * (c s * ⟪x + Complex.I • y, B s (x + Complex.I • y)⟫_ℂ) +
      (Complex.I / 4) * (c s * ⟪x - Complex.I • y, B s (x - Complex.I • y)⟫_ℂ) := by
    funext s; rw [hp (B s)]; ring
  rw [e, integral4 ((hi _).const_mul _) ((hi _).const_mul _) ((hi _).const_mul _) ((hi _).const_mul _),
    integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul, ← h, ← h, ← h, ← h]
  exact hp A

lemma cont_evol (ω : Config3D) (ψ : Hilb3D) : Continuous fun s => evol σ ω s ψ := by
  have h2 : Continuous fun s : ℝ => (s, ω, ψ) := by fun_prop
  have h := Continuous.comp (continuous_evol_apply σ) h2
  simp only [Function.comp_def] at h
  exact h

lemma norm_expzs (E η s : ℝ) : ‖Complex.exp ((Complex.I * E - η) * s)‖ = Real.exp (-η * s) := by
  rw [Complex.norm_exp]; congr 1; simp

lemma cont_res {z : ℂ} (hz : 0 < z.im) : Continuous fun t : ℝ => ((t : ℂ) - z)⁻¹ := by
  refine Continuous.inv₀ (by fun_prop) fun t h => ?_
  have : ((t : ℂ) - z).im = 0 := by rw [h]; rfl
  simp at this; exact hz.ne' this

lemma laplace_scalar (E l : ℝ) {η : ℝ} (hη : 0 < η) :
    ∫ s in Ioi (0 : ℝ), (Complex.I * Complex.exp ((Complex.I * E - η) * s)) * Complex.exp (-(Complex.I * s * l)) =
      ((l : ℂ) - (E + η * Complex.I))⁻¹ := by
  have h : ∀ s : ℝ, (Complex.I * Complex.exp ((Complex.I * E - η) * s)) * Complex.exp (-(Complex.I * s * l)) =
      Complex.I * Complex.exp ((Complex.I * (E - l) - η) * s) := fun s => by
    rw [mul_assoc, ← Complex.exp_add]; congr 2; ring
  simp only [h]
  have hre : (Complex.I * ((E : ℂ) - l) - η).re < 0 := by simp [hη]
  rw [integral_const_mul, integral_exp_mul_complex_Ioi hre]
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero]
  have h0 : Complex.I * ((E : ℂ) - l) - η ≠ 0 := fun h' => by rw [h'] at hre; simp at hre
  have h1 : (l : ℂ) - (E + η * Complex.I) ≠ 0 := fun h' => by
    have := congrArg Complex.im h'
    simp at this; exact hη.ne' this
  rw [mul_div_assoc', div_eq_iff h0, eq_comm, inv_mul_eq_iff_eq_mul₀ h1]
  linear_combination (-(η : ℂ)) * Complex.I_mul_I

lemma integrable_expneg {η : ℝ} (hη : 0 < η) : IntegrableOn (fun s => Real.exp (-η * s)) (Ioi 0) :=
  integrableOn_exp_mul_Ioi (by linarith) 0

lemma laplace_diag (ω : Config3D) (ψ : Hilb3D) (E : ℝ) {η : ℝ} (hη : 0 < η) :
    ⟪ψ, resolvent3D σ ω (E + η * Complex.I) ψ⟫_ℂ =
      ∫ s in Ioi (0 : ℝ), (Complex.I * Complex.exp ((Complex.I * E - η) * s)) * ⟪ψ, evol σ ω s ψ⟫_ℂ := by
  have him : 0 < ((E : ℂ) + η * Complex.I).im := by simp [hη]
  rw [resolvent3D, ← integral_vectorMeasure_complex σ ω ψ (cont_res him)]
  have e : ∀ s : ℝ, ⟪ψ, evol σ ω s ψ⟫_ℂ = ∫ l, Complex.exp (-(Complex.I * s * l)) ∂(vectorMeasure σ ω ψ) :=
    fun s => (integral_vectorMeasure_complex σ ω ψ (cont_ev s)).symm
  simp only [e, ← integral_const_mul]
  have hi : Integrable (Function.uncurry fun (s l : ℝ) =>
      (Complex.I * Complex.exp ((Complex.I * E - η) * s)) * Complex.exp (-(Complex.I * s * l)))
      ((volume.restrict (Ioi (0 : ℝ))).prod (vectorMeasure σ ω ψ)) := by
    have hd := (integrable_expneg hη).mul_prod (integrable_const (μ := vectorMeasure σ ω ψ) (1 : ℝ))
    refine hd.mono' (Continuous.aestronglyMeasurable (by unfold Function.uncurry; fun_prop))
      (Eventually.of_forall fun p => ?_)
    simp only [Function.uncurry, norm_mul, Complex.norm_I, norm_expzs, one_mul, norm_ev]; exact le_rfl
  rw [integral_integral_swap hi]
  exact integral_congr_ae (Eventually.of_forall fun l => (laplace_scalar E l hη).symm)

lemma integrable_lap (ω : Config3D) (χ ψ : Hilb3D) (E : ℝ) {η : ℝ} (hη : 0 < η) :
    IntegrableOn (fun s : ℝ => (Complex.I * Complex.exp ((Complex.I * E - η) * s)) * ⟪χ, evol σ ω s ψ⟫_ℂ) (Ioi 0) := by
  refine ((integrable_expneg hη).mul_const (‖χ‖ * ‖ψ‖)).mono' ?_ (Eventually.of_forall fun s => ?_)
  · exact Continuous.aestronglyMeasurable (Continuous.mul (by fun_prop) (continuous_const.inner (cont_evol ω ψ)))
  · rw [norm_mul, norm_mul, Complex.norm_I, one_mul, norm_expzs]
    refine mul_le_mul_of_nonneg_left ((norm_inner_le_norm _ _).trans ?_) (Real.exp_pos _).le
    rw [norm_evol_apply]

lemma laplace_coord (ω : Config3D) (ψ : Hilb3D) (E : ℝ) {η : ℝ} (hη : 0 < η) (x : Site3D) :
    resolvent3D σ ω (E + η * Complex.I) ψ x =
      ∫ s in Ioi (0 : ℝ), (Complex.I * Complex.exp ((Complex.I * E - η) * s)) * evol σ ω s ψ x := by
  have h := polarize (μ := volume.restrict (Ioi (0 : ℝ))) (fun φ => integrable_lap (σ := σ) ω φ φ E hη)
    (fun φ => laplace_diag (σ := σ) ω φ E hη) (siteBasis x) ψ
  simp only [inner_siteBasis_eq] at h
  exact h

lemma norm_coord_le (ψ : Hilb3D) (x : Site3D) : ‖ψ x‖ ≤ ‖ψ‖ := lp.norm_apply_le_norm (by norm_num) ψ x

/-- Plancherel for one coordinate. -/
lemma plancherel_coord (ω : Config3D) (ψ : Hilb3D) {η : ℝ} (hη : 0 < η) (x : Site3D) :
    ∫⁻ E : ℝ, ‖resolvent3D σ ω (E + η * Complex.I) ψ x‖ₑ ^ 2 =
      ENNReal.ofReal (2 * Real.pi * ∫ s in Ioi (0 : ℝ), Real.exp (-(2 * η) * s) * ‖evol σ ω s ψ x‖ ^ 2) := by
  set g : ℝ → ℂ := (Ioi (0 : ℝ)).indicator fun s => Complex.I * Complex.exp (-(η : ℂ) * s) * evol σ ω s ψ x with hg
  have hcx : Continuous fun s => evol σ ω s ψ x := by
    have h := continuous_const.inner (cont_evol (σ := σ) ω ψ) (𝕜 := ℂ) (f := fun _ => siteBasis x)
    simpa only [inner_siteBasis_eq] using h
  have hc0 : Continuous fun s : ℝ => Complex.I * Complex.exp (-(η : ℂ) * s) * evol σ ω s ψ x := by fun_prop
  have hn : ∀ s : ℝ, ‖Complex.I * Complex.exp (-(η : ℂ) * s) * evol σ ω s ψ x‖ =
      Real.exp (-η * s) * ‖evol σ ω s ψ x‖ := fun s => by
    rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_exp]; congr 2; simp
  have hle : ∀ s, ‖evol σ ω s ψ x‖ ≤ ‖ψ‖ := fun s => (norm_coord_le _ x).trans (norm_evol_apply ω s ψ).le
  have hgi : Integrable g := by
    rw [hg, integrable_indicator_iff measurableSet_Ioi]
    refine ((integrable_expneg hη).mul_const ‖ψ‖).mono' hc0.aestronglyMeasurable (Eventually.of_forall fun s => ?_)
    rw [hn]; exact mul_le_mul_of_nonneg_left (hle s) (Real.exp_pos _).le
  have hgM : ∀ s, ‖g s‖ ≤ ‖ψ‖ := fun s => by
    rw [hg]
    by_cases hs : s ∈ Ioi (0 : ℝ)
    · rw [indicator_of_mem hs, hn]
      have : Real.exp (-η * s) ≤ 1 := Real.exp_le_one_iff.2 (by have := mem_Ioi.1 hs; nlinarith)
      calc _ ≤ 1 * ‖ψ‖ := mul_le_mul this (hle s) (norm_nonneg _) zero_le_one
        _ = _ := one_mul _
    · rw [indicator_of_notMem hs, norm_zero]; exact norm_nonneg _
  have hgc : ∀ᵐ s, ContinuousAt g s := by
    have h0 : ∀ᵐ s : ℝ, s ≠ 0 := by simp [ae_iff]
    filter_upwards [h0] with s hs
    rcases lt_or_gt_of_ne hs with h | h
    · refine continuousAt_const.congr (f := fun _ => (0 : ℂ)) ?_
      filter_upwards [gt_mem_nhds h] with r hr
      rw [hg, indicator_of_notMem (by simpa using hr.le)]
    · refine hc0.continuousAt.congr ?_
      filter_upwards [lt_mem_nhds h] with r hr
      rw [hg, indicator_of_mem (mem_Ioi.2 hr)]
  have h := plancherel_aec hgi hgM hgc
  have h1 : ∀ E : ℝ, ft g E = resolvent3D σ ω (E + η * Complex.I) ψ x := fun E => by
    rw [laplace_coord ω ψ E hη x, ft, ← integral_indicator measurableSet_Ioi]
    refine integral_congr_ae (Eventually.of_forall fun s => ?_)
    simp only [hg]
    by_cases hs : s ∈ Ioi (0 : ℝ)
    · rw [indicator_of_mem hs, indicator_of_mem hs,
        show (Complex.I * (E : ℂ) - η) * s = Complex.I * E * s + -(η : ℂ) * s by ring, Complex.exp_add]
      ring
    · rw [indicator_of_notMem hs, indicator_of_notMem hs, mul_zero]
  simp only [h1] at h
  rw [h, ← integral_indicator measurableSet_Ioi]
  congr 2
  refine integral_congr_ae (Eventually.of_forall fun s => ?_)
  simp only [hg]
  by_cases hs : s ∈ Ioi (0 : ℝ)
  · rw [indicator_of_mem hs, indicator_of_mem hs, hn, mul_pow, ← Real.exp_nat_mul]
    congr 2; push_cast; ring
  · rw [indicator_of_notMem hs, indicator_of_notMem hs]; simp

/-- `⟪R(E+iη)φ, U_p R(E+iη)φ⟫`. -/
def resPhase (σ : ℝ) (ω : Config3D) (φ : Hilb3D) (p : Fin 3 → ℝ) (E η : ℝ) : ℂ :=
  ⟪resolvent3D σ ω (E + η * Complex.I) φ, phase p (resolvent3D σ ω (E + η * Complex.I) φ)⟫_ℂ

/-- `⟪exp(-isH)φ, U_p exp(-isH)φ⟫`. -/
def timePhase (σ : ℝ) (ω : Config3D) (φ : Hilb3D) (p : Fin 3 → ℝ) (s : ℝ) : ℂ :=
  ⟪evol σ ω s φ, phase p (evol σ ω s φ)⟫_ℂ

lemma cont_resolvent {η : ℝ} (hη : 0 < η) :
    Continuous fun q : ℝ × Config3D × Hilb3D => resolvent3D σ q.2.1 (q.1 + η * Complex.I) q.2.2 := by
  refine continuous_cfcC_apply σ (Y := ℝ) (g := fun E t => ((t : ℂ) - (E + η * Complex.I))⁻¹) ?_
  unfold Function.uncurry
  refine Continuous.inv₀ (by fun_prop) fun p h => ?_
  have := congrArg Complex.im h
  simp at this; exact hη.ne' this

lemma cont_resolvent_E (ω : Config3D) (φ : Hilb3D) {η : ℝ} (hη : 0 < η) :
    Continuous fun E : ℝ => resolvent3D σ ω (E + η * Complex.I) φ := by
  have h2 : Continuous fun s : ℝ => (s, ω, φ) := by fun_prop
  have h := Continuous.comp (cont_resolvent (σ := σ) hη) h2
  simp only [Function.comp_def] at h
  exact h

lemma cont_coord {Y : Type*} [TopologicalSpace Y] {f : Y → Hilb3D} (hf : Continuous f) (x : Site3D) :
    Continuous fun y => f y x := by
  have h := continuous_const.inner hf (𝕜 := ℂ) (f := fun _ => siteBasis x)
  simpa only [inner_siteBasis_eq] using h

lemma plancherel_coord' (ω : Config3D) (ψ : Hilb3D) {η : ℝ} (hη : 0 < η) (x : Site3D) :
    ∫⁻ E : ℝ, ‖resolvent3D σ ω (E + η * Complex.I) ψ x‖ₑ ^ 2 = ENNReal.ofReal (2 * Real.pi) *
      ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-(2 * η) * s)) * ‖evol σ ω s ψ x‖ₑ ^ 2 := by
  rw [plancherel_coord ω ψ hη x, ENNReal.ofReal_mul (by positivity), ofReal_integral_eq_lintegral_ofReal]
  · congr 1
    refine lintegral_congr fun s => ?_
    rw [ENNReal.ofReal_mul (Real.exp_pos _).le, ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  · refine ((integrable_expneg (η := 2 * η) (by positivity)).mul_const (‖ψ‖ ^ 2)).mono' ?_
      (Eventually.of_forall fun s => ?_)
    · have := cont_coord (cont_evol (σ := σ) ω ψ) x
      exact Continuous.aestronglyMeasurable (by fun_prop)
    · rw [Real.norm_of_nonneg (by positivity)]
      refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) ?_ 2) (Real.exp_pos _).le
      exact (norm_coord_le _ x).trans (norm_evol_apply ω s ψ).le
  · exact Eventually.of_forall fun s => by positivity

lemma lintegral_expneg {η : ℝ} (hη : 0 < η) :
    ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-(2 * η) * s)) = ENNReal.ofReal (1 / (2 * η)) := by
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_expneg (η := 2 * η) (by positivity))
    (Eventually.of_forall fun s => (Real.exp_pos _).le), integral_exp_mul_Ioi (by linarith) 0]
  congr 1; simp

lemma sum_time (ω : Config3D) (φ : Hilb3D) {η : ℝ} (hη : 0 < η) :
    ∑' x, ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-(2 * η) * s)) * ‖evol σ ω s φ x‖ₑ ^ 2 =
      ENNReal.ofReal (1 / (2 * η)) * ‖φ‖ₑ ^ 2 := by
  rw [← lintegral_tsum fun x => ?_]
  · simp only [ENNReal.tsum_mul_left, ← enorm_sq_eq_tsum]
    have : ∀ s, ‖evol σ ω s φ‖ₑ = ‖φ‖ₑ := fun s => by rw [← ofReal_norm, norm_evol_apply, ofReal_norm]
    simp only [this]
    rw [lintegral_mul_const _ (by fun_prop), lintegral_expneg hη]
  · have := cont_coord (cont_evol (σ := σ) ω φ) x
    exact Measurable.aemeasurable (by fun_prop)

lemma lintegral_res (ω : Config3D) (φ : Hilb3D) {η : ℝ} (hη : 0 < η) :
    ∫⁻ E : ℝ, ‖resolvent3D σ ω (E + η * Complex.I) φ‖ₑ ^ 2 = ENNReal.ofReal (Real.pi / η) * ‖φ‖ₑ ^ 2 := by
  simp only [enorm_sq_eq_tsum (resolvent3D σ ω _ φ)]
  rw [lintegral_tsum fun x => ((cont_coord (cont_resolvent_E (σ := σ) ω φ hη) x).enorm.measurable.pow_const 2).aemeasurable]
  simp only [plancherel_coord' ω φ hη]
  rw [ENNReal.tsum_mul_left, sum_time ω φ hη, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
  congr 2; field_simp

/-- **Laplace average = resolvent integral.** -/
theorem laplace_resolvent (ω : Config3D) (φ : Hilb3D) (p : Fin 3 → ℝ) {η : ℝ} (hη : 0 < η) :
    ∫ E, resPhase σ ω φ p E η =
      (2 * Real.pi : ℝ) * ∫ s in Ioi (0 : ℝ), (Real.exp (-(2 * η) * s) : ℂ) * timePhase σ ω φ p s := by
  have hf : ∀ E, resPhase σ ω φ p E η =
      ∑' x, pw p x * ((‖resolvent3D σ ω (E + η * Complex.I) φ x‖ ^ 2 : ℝ) : ℂ) := fun E => inner_phase _ _
  have hg : ∀ s : ℝ, (Real.exp (-(2 * η) * s) : ℂ) * timePhase σ ω φ p s =
      ∑' x, pw p x * ((Real.exp (-(2 * η) * s) * ‖evol σ ω s φ x‖ ^ 2 : ℝ) : ℂ) := fun s => by
    rw [timePhase, inner_phase, ← tsum_mul_left]
    refine tsum_congr fun x => ?_
    push_cast; ring
  have hen : ∀ (a : ℝ) x, 0 ≤ a → ‖pw p x * (a : ℂ)‖ₑ = ENNReal.ofReal a := fun a x ha => by
    rw [← ofReal_norm, norm_mul, norm_pw, one_mul, Complex.norm_real, Real.norm_of_nonneg ha]
  have hc1 : ∀ x, Continuous fun E : ℝ => resolvent3D σ ω (E + η * Complex.I) φ x :=
    fun x => cont_coord (cont_resolvent_E (σ := σ) ω φ hη) x
  have hc2 : ∀ x, Continuous fun s : ℝ => evol σ ω s φ x := fun x => cont_coord (cont_evol (σ := σ) ω φ) x
  have hs2 : ∑' x, ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-(2 * η) * s)) * ‖evol σ ω s φ x‖ₑ ^ 2 ≠ ⊤ := by
    rw [sum_time ω φ hη]; exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (by simp)
  simp only [hf, hg]
  rw [integral_tsum, integral_tsum, ← tsum_mul_left]
  · refine tsum_congr fun x => ?_
    rw [integral_const_mul, integral_const_mul, mul_left_comm]
    congr 1
    rw [integral_complex_ofReal, integral_complex_ofReal, ← Complex.ofReal_mul]
    congr 1
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun E => by positivity)
      (Continuous.aestronglyMeasurable (by have := hc1 x; fun_prop))]
    have h := plancherel_coord (σ := σ) ω φ hη x
    have e : ∀ E : ℝ, ENNReal.ofReal (‖resolvent3D σ ω (E + η * Complex.I) φ x‖ ^ 2) =
        ‖resolvent3D σ ω (E + η * Complex.I) φ x‖ₑ ^ 2 := fun E => by
      rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
    simp only [e]
    rw [h, ENNReal.toReal_ofReal]
    exact mul_nonneg (by positivity) (integral_nonneg fun s => by positivity)
  · exact fun x => Continuous.aestronglyMeasurable (by have := hc2 x; fun_prop)
  · refine ne_of_eq_of_ne (tsum_congr fun x => lintegral_congr fun s => ?_) hs2
    rw [hen _ _ (by positivity), ENNReal.ofReal_mul (Real.exp_pos _).le, ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  · exact fun x => Continuous.aestronglyMeasurable (by have := hc1 x; fun_prop)
  · have h3 : ∑' x, ∫⁻ E : ℝ, ‖resolvent3D σ ω (E + η * Complex.I) φ x‖ₑ ^ 2 ≠ ⊤ := by
      simp only [plancherel_coord' ω φ hη]
      rw [ENNReal.tsum_mul_left]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hs2
    refine ne_of_eq_of_ne (tsum_congr fun x => lintegral_congr fun s => ?_) h3
    rw [hen _ _ (by positivity), ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

end

end Anderson3D.Diffu
