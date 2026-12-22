import Anderson3D.DiffuOp
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.PSeries

/-!
# Generalized eigenfunctions of `ham3D`

`ae_exists_solution`: for every `σ`, `ω` and every site `y`, for almost every `t` with respect to the spectral measure
of `y`, there is a real function `u` on `ℤ³` with `u y ≠ 0`, `|u x| ≤ C ∏ (1 + x_i²)`, and `H u = t u` pointwise.

Proof: `ρ = ∑_x c_x μ_x` with summable weights `c_x = ∏ (1 + x_i²)⁻¹`. The measures of `e_x + e_y` and `e_x - e_y` have
bounded densities with respect to `ρ`; a quarter of their difference is `u x`. This is deterministic.
-/

namespace Anderson3D.Corollary

open MeasureTheory Set Filter
open Anderson3D Anderson3D.Operator Anderson3D.VectorSpectral Anderson3D.Diffu
open scoped InnerProductSpace ENNReal

noncomputable section

/-! ## Weights -/

/-- `∏ (1 + x_i²)`. -/
def gw (x : Site3D) : ℝ := (1 + (x 0 : ℝ) ^ 2) * ((1 + (x 1 : ℝ) ^ 2) * (1 + (x 2 : ℝ) ^ 2))

lemma gw_pos (x : Site3D) : 0 < gw x := by unfold gw; positivity

lemma summable_one : Summable fun n : ℤ => (1 + (n : ℝ) ^ 2)⁻¹ := by
  have h := (Real.summable_one_div_int_pow (p := 2)).2 (by norm_num)
  refine Summable.of_norm_bounded_eventually h ?_
  have h1 : ∀ᶠ n : ℤ in cofinite, n ≠ 0 := by
    simpa using (Set.finite_singleton (0 : ℤ)).compl_mem_cofinite
  filter_upwards [h1] with n hn
  have h2 : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
  rw [Real.norm_of_nonneg (by positivity), one_div]
  exact inv_anti₀ h2 (by linarith)

lemma summable_gw : Summable fun x : Site3D => (gw x)⁻¹ := by
  have h0 : ∀ n : ℤ, 0 ≤ (1 + (n : ℝ) ^ 2)⁻¹ := fun n => by positivity
  have h1 := summable_one.mul_of_nonneg summable_one h0 h0
  have h2 := summable_one.mul_of_nonneg h1 h0 fun p => mul_nonneg (h0 _) (h0 _)
  have hi : Function.Injective fun x : Site3D => (x 0, x 1, x 2) := fun x y h => by
    simp only [Prod.mk.injEq] at h
    funext i; fin_cases i
    · exact h.1
    · exact h.2.1
    · exact h.2.2
  refine (h2.comp_injective hi).congr fun x => ?_
  simp only [Function.comp, gw, mul_inv]

variable (σ : ℝ) (ω : Config3D)

/-! ## Comparison of spectral measures -/

lemma vm_eq {B : Set ℝ} (hB : MeasurableSet B) (ψ : Hilb3D) :
    vectorMeasure σ ω ψ B = ENNReal.ofReal (‖spectralProj σ ω hB ψ‖ ^ 2) := by
  rw [norm_spectralProj_sq, ofReal_measureReal]

/-- Reference measure `ρ = ∑ c_x μ_x`. -/
def rhoM : Measure ℝ := Measure.sum fun x : Site3D => ENNReal.ofReal (gw x)⁻¹ • vectorMeasure σ ω (siteBasis x)

instance : IsFiniteMeasure (rhoM σ ω) := by
  refine ⟨?_⟩
  rw [rhoM, Measure.sum_apply _ MeasurableSet.univ]
  simp only [Measure.smul_apply, vectorMeasure_univ, norm_siteBasis, smul_eq_mul, one_pow, ENNReal.ofReal_one, mul_one]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun x => (inv_pos.2 (gw_pos x)).le) summable_gw]
  exact ENNReal.ofReal_lt_top

lemma vm_site_le (x : Site3D) {B : Set ℝ} (hB : MeasurableSet B) :
    vectorMeasure σ ω (siteBasis x) B ≤ ENNReal.ofReal (gw x) * rhoM σ ω B := by
  have h1 : ENNReal.ofReal (gw x)⁻¹ * vectorMeasure σ ω (siteBasis x) B ≤ rhoM σ ω B := by
    rw [rhoM, Measure.sum_apply _ hB]
    exact ENNReal.le_tsum (f := fun x : Site3D => (ENNReal.ofReal (gw x)⁻¹ • vectorMeasure σ ω (siteBasis x)) B) x
  calc vectorMeasure σ ω (siteBasis x) B
      = ENNReal.ofReal (gw x) * (ENNReal.ofReal (gw x)⁻¹ * vectorMeasure σ ω (siteBasis x) B) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (gw_pos x).le, mul_inv_cancel₀ (gw_pos x).ne', ENNReal.ofReal_one,
          one_mul]
    _ ≤ _ := mul_le_mul_right h1 _

lemma vm_ac_rho (y : Site3D) : vectorMeasure σ ω (siteBasis y) ≪ rhoM σ ω :=
  Measure.AbsolutelyContinuous.mk fun B hB h0 => by
    have := vm_site_le σ ω y hB
    rw [h0, mul_zero] at this
    exact nonpos_iff_eq_zero.1 this

/-- For a unit factor `s` the measure of `e_x + s e_y` is at most `2 (c_x⁻¹ + c_y⁻¹) ρ`. -/
lemma vm_pair_le (x y : Site3D) {s : ℂ} (hs : ‖s‖ = 1) {B : Set ℝ} (hB : MeasurableSet B) :
    vectorMeasure σ ω (siteBasis x + s • siteBasis y) B ≤ ENNReal.ofReal (2 * (gw x + gw y)) * rhoM σ ω B := by
  have h1 : vectorMeasure σ ω (siteBasis x + s • siteBasis y) B ≤
      ENNReal.ofReal 2 * (vectorMeasure σ ω (siteBasis x) B + vectorMeasure σ ω (siteBasis y) B) := by
    rw [vm_eq σ ω hB, vm_eq σ ω hB, vm_eq σ ω hB, ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_mul zero_le_two, map_add, map_smul]
    refine ENNReal.ofReal_le_ofReal ?_
    have h2 := norm_add_le (spectralProj σ ω hB (siteBasis x)) (s • spectralProj σ ω hB (siteBasis y))
    rw [norm_smul, hs, one_mul] at h2
    have h3 := pow_le_pow_left₀ (norm_nonneg _) h2 2
    nlinarith [sq_nonneg (‖spectralProj σ ω hB (siteBasis x)‖ - ‖spectralProj σ ω hB (siteBasis y)‖)]
  refine h1.trans ?_
  rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_add (gw_pos x).le (gw_pos y).le, mul_assoc, add_mul]
  exact mul_le_mul_right (add_le_add (vm_site_le σ ω x hB) (vm_site_le σ ω y hB)) _

/-! ## The kernel -/

/-- Density of the measure of `e_x + s e_y` with respect to `ρ`. -/
def dens (s : ℂ) (x y : Site3D) (t : ℝ) : ℝ :=
  ((vectorMeasure σ ω (siteBasis x + s • siteBasis y)).rnDeriv (rhoM σ ω) t).toReal

/-- The candidate for the generalized eigenfunction, as a function of `x`. -/
def ker (x y : Site3D) (t : ℝ) : ℝ := (dens σ ω 1 x y t - dens σ ω (-1) x y t) / 4

lemma pair_ac (x y : Site3D) {s : ℂ} (hs : ‖s‖ = 1) :
    vectorMeasure σ ω (siteBasis x + s • siteBasis y) ≪ rhoM σ ω :=
  Measure.AbsolutelyContinuous.mk fun B hB h0 => by
    have := vm_pair_le σ ω x y hs hB
    rw [h0, mul_zero] at this
    exact nonpos_iff_eq_zero.1 this

lemma measurable_dens (s : ℂ) (x y : Site3D) : Measurable (dens σ ω s x y) :=
  (Measure.measurable_rnDeriv _ _).ennreal_toReal

lemma measurable_ker (x y : Site3D) : Measurable (ker σ ω x y) :=
  ((measurable_dens σ ω 1 x y).sub (measurable_dens σ ω (-1) x y)).div_const 4

lemma dens_le (x y : Site3D) {s : ℂ} (hs : ‖s‖ = 1) :
    ∀ᵐ t ∂(rhoM σ ω), 0 ≤ dens σ ω s x y t ∧ dens σ ω s x y t ≤ 2 * (gw x + gw y) := by
  have h : (vectorMeasure σ ω (siteBasis x + s • siteBasis y)).rnDeriv (rhoM σ ω) ≤ᵐ[rhoM σ ω]
      fun _ => ENNReal.ofReal (2 * (gw x + gw y)) := by
    refine ae_le_of_forall_setLIntegral_le_of_sigmaFinite (Measure.measurable_rnDeriv _ _) fun B hB _ => ?_
    refine (Measure.setLIntegral_rnDeriv_le B).trans ((vm_pair_le σ ω x y hs hB).trans_eq ?_)
    rw [setLIntegral_const]
  filter_upwards [h] with t ht
  have h0 : 0 ≤ 2 * (gw x + gw y) := by have := gw_pos x; have := gw_pos y; positivity
  exact ⟨ENNReal.toReal_nonneg, ENNReal.toReal_le_of_le_ofReal h0 ht⟩

lemma ker_le (x y : Site3D) : ∀ᵐ t ∂(rhoM σ ω), |ker σ ω x y t| ≤ gw x + gw y := by
  filter_upwards [dens_le σ ω x y (s := 1) (by simp), dens_le σ ω x y (s := -1) (by simp)] with t h1 h2
  have := gw_pos x
  have := gw_pos y
  rw [ker, abs_le]
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

lemma integral_dens (x y : Site3D) {s : ℂ} (hs : ‖s‖ = 1) {f : ℝ → ℝ} (hf : Continuous f) :
    ∫ t, f t * dens σ ω s x y t ∂(rhoM σ ω) =
      (⟪siteBasis x + s • siteBasis y, cfc f (ham3D σ ω) (siteBasis x + s • siteBasis y)⟫_ℂ).re := by
  rw [← integral_vectorMeasure σ ω _ hf, ← integral_rnDeriv_smul (pair_ac σ ω x y hs)]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  simp only [dens, smul_eq_mul, mul_comm]

lemma integrable_mul_of_bound {f g : ℝ → ℝ} (hf : Continuous f) (hc : HasCompactSupport f) (hg : Measurable g)
    {C : ℝ} (h : ∀ᵐ t ∂(rhoM σ ω), |g t| ≤ C) : Integrable (fun t => f t * g t) (rhoM σ ω) := by
  obtain ⟨D, hD⟩ := hc.exists_bound_of_continuous hf
  refine Integrable.of_bound (hf.measurable.mul hg).aestronglyMeasurable (D * C) ?_
  filter_upwards [h] with t ht
  rw [norm_mul]
  exact mul_le_mul (hD t) ht (norm_nonneg _) ((norm_nonneg _).trans (hD t))

/-- `∫ f(t) u_x(t) dρ = Re (f(H) e_y)(x)`. -/
lemma integral_ker (x y : Site3D) {f : ℝ → ℝ} (hf : Continuous f) (hc : HasCompactSupport f) :
    ∫ t, f t * ker σ ω x y t ∂(rhoM σ ω) = ((cfc f (ham3D σ ω) (siteBasis y)) x).re := by
  have e : (fun t => f t * ker σ ω x y t) =
      fun t => (f t * dens σ ω 1 x y t - f t * dens σ ω (-1) x y t) / 4 := by
    funext t; rw [ker]; ring
  have hb : ∀ s : ℂ, ‖s‖ = 1 → ∀ᵐ t ∂(rhoM σ ω), |dens σ ω s x y t| ≤ 2 * (gw x + gw y) := fun s hs => by
    filter_upwards [dens_le σ ω x y hs] with t ht
    rw [abs_of_nonneg ht.1]; exact ht.2
  rw [e, integral_div, integral_sub
    (integrable_mul_of_bound σ ω hf hc (measurable_dens σ ω _ x y) (hb 1 (by simp)))
    (integrable_mul_of_bound σ ω hf hc (measurable_dens σ ω _ x y) (hb (-1) (by simp))),
    integral_dens σ ω x y (by simp) hf, integral_dens σ ω x y (by simp) hf]
  have h1 : ⟪siteBasis y, cfc f (ham3D σ ω) (siteBasis x)⟫_ℂ =
      (starRingEnd ℂ) ⟪siteBasis x, cfc f (ham3D σ ω) (siteBasis y)⟫_ℂ := by
    rw [inner_conj_symm]; exact (inner_act_left σ ω f _ _).symm
  rw [← inner_siteBasis_eq x]
  simp only [one_smul, neg_smul, map_add, map_neg, inner_add_left, inner_add_right, inner_neg_left, inner_neg_right,
    Complex.add_re, Complex.neg_re, h1, Complex.conj_re]
  ring

/-! ## The equation -/

/-- The real equation `H u = t u`, pointwise. -/
def IsSol (u : Site3D → ℝ) (t : ℝ) : Prop :=
  ∀ x, -(∑ k : Fin 6, u (x - unitStep3D k)) + σ * signVal (ω x) * u x = t * u x

lemma cfc_id_mul {f : ℝ → ℝ} (hf : Continuous f) (ψ : Hilb3D) :
    cfc (fun t => t * f t) (ham3D σ ω) ψ = ham3D σ ω (cfc f (ham3D σ ω) ψ) := by
  rw [cfc_mul (fun t => t) f (ham3D σ ω) continuous_id.continuousOn hf.continuousOn,
    cfc_id' ℝ (ham3D σ ω) (isSelfAdjoint_ham3D σ ω)]
  rfl

lemma ker_eq (x y : Site3D) : ∀ᵐ t ∂(rhoM σ ω),
    -(∑ k : Fin 6, ker σ ω (x - unitStep3D k) y t) + σ * signVal (ω x) * ker σ ω x y t = t * ker σ ω x y t := by
  set g : ℝ → ℝ := fun t =>
    -(∑ k : Fin 6, ker σ ω (x - unitStep3D k) y t) + σ * signVal (ω x) * ker σ ω x y t with hg
  have hii : ∀ z, Integrable (ker σ ω z y) (rhoM σ ω) := fun z =>
    Integrable.of_bound (measurable_ker σ ω z y).aestronglyMeasurable _ (ker_le σ ω z y)
  have hgi : LocallyIntegrable g (rhoM σ ω) :=
    ((integrable_finsetSum _ fun k _ => hii _).neg.add ((hii x).const_mul _)).locallyIntegrable
  have hki : LocallyIntegrable (fun t => t * ker σ ω x y t) (rhoM σ ω) :=
    (hii x).locallyIntegrable.continuous_mul continuous_id
  have h := ae_eq_of_integral_contDiff_smul_eq hgi hki fun f hf hc => by
    have hfc : Continuous f := hf.continuous
    have hfc' : Continuous fun t => t * f t := continuous_id.mul hfc
    have hc' : HasCompactSupport fun t => t * f t := hc.mul_left
    have e1 : (fun t => f t • g t) = fun t => -(∑ k : Fin 6, f t * ker σ ω (x - unitStep3D k) y t) +
        σ * signVal (ω x) * (f t * ker σ ω x y t) := by
      funext t; simp only [hg, smul_eq_mul, mul_add, mul_neg, Finset.mul_sum]; ring
    have e2 : (fun t => f t • (t * ker σ ω x y t)) = fun t => (t * f t) * ker σ ω x y t := by
      funext t; simp only [smul_eq_mul]; ring
    have hi : ∀ z, Integrable (fun t => f t * ker σ ω z y t) (rhoM σ ω) := fun z =>
      integrable_mul_of_bound σ ω hfc hc (measurable_ker σ ω z y) (ker_le σ ω z y)
    have hs : Integrable (fun t => -(∑ k : Fin 6, f t * ker σ ω (x - unitStep3D k) y t)) (rhoM σ ω) :=
      (integrable_finsetSum _ fun k _ => hi _).neg
    rw [e1, e2, integral_add hs ((hi x).const_mul _), integral_neg,
      integral_finsetSum _ fun k _ => hi _, integral_const_mul, integral_ker σ ω x y hfc hc,
      integral_ker σ ω x y hfc' hc', cfc_id_mul σ ω hfc, ham3D_apply]
    simp only [integral_ker σ ω _ y hfc hc, Complex.add_re, Complex.neg_re, Complex.re_sum]
    rw [← Complex.ofReal_mul, Complex.re_ofReal_mul]
  exact h

/-! ## Nonvanishing -/

lemma ker_self_pos (y : Site3D) : ∀ᵐ t ∂(vectorMeasure σ ω (siteBasis y)), 0 < ker σ ω y y t := by
  have h0 : siteBasis y + (-1 : ℂ) • siteBasis y = 0 := by rw [neg_one_smul, add_neg_cancel]
  have h1 : vectorMeasure σ ω (0 : Hilb3D) = 0 := by
    refine Measure.measure_univ_eq_zero.1 ?_
    rw [vectorMeasure_univ, norm_zero]; simp
  have h2 : ∀ᵐ t ∂(rhoM σ ω), dens σ ω (-1) y y t = 0 := by
    filter_upwards [Measure.rnDeriv_zero (rhoM σ ω)] with t ht
    rw [dens, h0, h1, ht]; rfl
  have h4 : vectorMeasure σ ω (siteBasis y) ≪ vectorMeasure σ ω (siteBasis y + (1 : ℂ) • siteBasis y) := by
    refine Measure.AbsolutelyContinuous.mk fun B hB hz => ?_
    rw [vectorMeasure_eq_zero_iff σ ω hB] at hz ⊢
    rw [one_smul, map_add, ← two_smul ℂ] at hz
    exact (smul_eq_zero.1 hz).resolve_left two_ne_zero
  have h5 := h4.ae_le (Measure.rnDeriv_pos (pair_ac σ ω y y (s := 1) (by simp)))
  have h6 := (vm_ac_rho σ ω y).ae_le
    (Measure.rnDeriv_ne_top (vectorMeasure σ ω (siteBasis y + (1 : ℂ) • siteBasis y)) (rhoM σ ω))
  filter_upwards [h5, h6, (vm_ac_rho σ ω y).ae_le h2] with t k1 k2 k3
  rw [ker, k3, sub_zero]
  exact div_pos (ENNReal.toReal_pos k1.ne' k2) (by norm_num)

/-- **Generalized eigenfunctions.** For almost every `t` with respect to the spectral measure of the site `y` there
is a real solution of `H u = t u` on `ℤ³` with polynomial growth and `u y ≠ 0`. -/
theorem ae_exists_solution (y : Site3D) : ∀ᵐ t ∂(vectorMeasure σ ω (siteBasis y)),
    ∃ u : Site3D → ℝ, u y ≠ 0 ∧ (∃ C : ℝ, ∀ x, |u x| ≤ C * gw x) ∧ IsSol σ ω u t := by
  have h1 := (vm_ac_rho σ ω y).ae_le (ae_all_iff.2 fun x => ker_le σ ω x y)
  have h2 := (vm_ac_rho σ ω y).ae_le (ae_all_iff.2 fun x => ker_eq σ ω x y)
  filter_upwards [h1, h2, ker_self_pos σ ω y] with t k1 k2 k3
  refine ⟨fun x => ker σ ω x y t, k3.ne', ⟨1 + gw y, fun x => (k1 x).trans ?_⟩, k2⟩
  have h3 : 1 ≤ gw x := by
    unfold gw
    exact one_le_mul_of_one_le_of_one_le (by nlinarith [sq_nonneg (x 0 : ℝ)])
      (one_le_mul_of_one_le_of_one_le (by nlinarith [sq_nonneg (x 1 : ℝ)]) (by nlinarith [sq_nonneg (x 2 : ℝ)]))
  nlinarith [gw_pos y]

end

end Anderson3D.Corollary
