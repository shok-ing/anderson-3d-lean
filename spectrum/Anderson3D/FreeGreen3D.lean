import Anderson3D.Defs
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ComplexDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.ExpDecay
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Matrix.Diagonal
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Tactic

/-!
# Free 3D Lattice Green Function, Self-Consistent Start, Ward Normalization & Comparison Form (A)

Formalizes the initialization of the construction (Section 4 of the spectral paper, Proposition 4.1)
with zero `Hyp` structures and zero axioms beyond standard Lean foundations.
-/

namespace Anderson3D.FreeStart

open MeasureTheory Complex Real Finset Filter Topology
open scoped BigOperators Matrix

/-! ## Section 1: 1D Bessel Integral, Dispersion, Continuum Free Green Function & Fourier Identity -/

/-- 1D lattice Bessel integral `b_m(s) = (2π)⁻¹ ∫_{-π}^π exp(i(m θ - 2 s cos θ)) dθ`. -/
noncomputable def bessel1D (m : ℤ) (s : ℝ) : ℂ :=
  (2 * Real.pi : ℂ)⁻¹ * ∫ θ in (-Real.pi)..Real.pi, Complex.exp (Complex.I * ((m : ℂ) * (θ : ℂ) - 2 * (s : ℂ) * (Real.cos θ : ℂ)))

/-- 3D free lattice dispersion relation `d(k) = -2 ∑_{j=0}^2 cos(k_j)`. -/
noncomputable def disp3D (k : Fin 3 → ℝ) : ℝ := -2 * ∑ j : Fin 3, Real.cos (k j)

/-- Continuum normalized Fourier average `(2π)^{-3} ∫_{-π}^π ∫_{-π}^π ∫_{-π}^π f(k) dk₂ dk₁ dk₀`. -/
noncomputable def contAvg3D (f : (Fin 3 → ℝ) → ℂ) : ℂ :=
  ((2 * Real.pi : ℂ)⁻¹ ^ 3) * ∫ k₀ in (-Real.pi)..Real.pi, ∫ k₁ in (-Real.pi)..Real.pi, ∫ k₂ in (-Real.pi)..Real.pi, f ![k₀, k₁, k₂]

/-- Free 3D lattice Green function via the Laplace–Bessel integral on `Set.Ioi 0`. -/
noncomputable def freeGreen3D (z : ℂ) (x : Site3D) : ℂ :=
  Complex.I * ∫ s in Set.Ioi (0 : ℝ), Complex.exp (Complex.I * (s : ℂ) * z) * ∏ j : Fin 3, bessel1D (x j) (-s)

/-- Continuum mean Green function `g(z) = G^∞_{0,0}(z)`. -/
noncomputable def freeGreenZero (z : ℂ) : ℂ := freeGreen3D z 0

/-- Derivative of the continuum mean Green function `g'(z) = -∫_0^∞ s e^{i s z} b₀(s)³ ds`. -/
noncomputable def freeGreenZeroDeriv (z : ℂ) : ℂ := -∫ s in Set.Ioi (0 : ℝ), (s : ℂ) * Complex.exp (Complex.I * (s : ℂ) * z) * (bessel1D 0 s) ^ 3

private lemma vec3_two (a b c : ℝ) : (![a, b, c] : Fin 3 → ℝ) 2 = c := rfl
private lemma continuous_vec3_last (k₀ k₁ : ℝ) : Continuous (fun k₂ : ℝ => ![k₀, k₁, k₂]) :=
  continuous_pi fun j => by fin_cases j <;> simp [vec3_two] <;> fun_prop
private lemma continuous_vec3_prod : Continuous (fun p : (ℝ × ℝ) × ℝ => ![p.1.1, p.1.2, p.2]) :=
  continuous_pi fun j => by fin_cases j <;> simp [vec3_two] <;> fun_prop
private lemma disp3D_vec3 (a b c : ℝ) : disp3D ![a, b, c] = -2 * (Real.cos a + Real.cos b + Real.cos c) := by simp [disp3D, Fin.sum_univ_three, vec3_two]

lemma two_pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
private lemma abs_pi_sub_neg_pi : |Real.pi - (-Real.pi)| = 2 * Real.pi := by rw [sub_neg_eq_add, abs_of_pos (by linarith [Real.pi_pos])]; ring

lemma norm_exp_I_mul_ofReal (x : ℝ) : ‖Complex.exp (Complex.I * (x : ℂ))‖ = 1 := by rw [Complex.norm_exp]; simp [Complex.mul_re]

lemma bessel1D_abs_le_one (m : ℤ) (s : ℝ) : ‖bessel1D m s‖ ≤ 1 := by
  unfold bessel1D; rw [norm_mul, norm_inv, show (2 * Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl, Complex.norm_of_nonneg (le_of_lt two_pi_pos)]
  have hint : ‖∫ θ in (-Real.pi)..Real.pi,
      Complex.exp (Complex.I * ((m : ℂ) * (θ : ℂ) - 2 * (s : ℂ) * (Real.cos θ : ℂ)))‖ ≤
      1 * |Real.pi - (-Real.pi)| :=
    intervalIntegral.norm_integral_le_of_norm_le_const (fun θ _ => by
      have hre : (Complex.I * ((m : ℂ) * (θ : ℂ) - 2 * (s : ℂ) * (Real.cos θ : ℂ))).re = 0 := by simp [Complex.mul_re]
      rw [Complex.norm_exp, hre, Real.exp_zero])
  rw [abs_pi_sub_neg_pi, one_mul] at hint
  exact (mul_le_mul_of_nonneg_left hint (inv_nonneg.mpr (le_of_lt two_pi_pos))).trans_eq
    (inv_mul_cancel₀ (ne_of_gt two_pi_pos))

lemma bessel1D_neg_time (m : ℤ) (s : ℝ) : bessel1D m (-s) = ((-1 : ℂ) ^ m) * bessel1D m s := by
  unfold bessel1D
  let f : ℝ → ℂ := fun θ => Complex.exp (Complex.I * ((m : ℂ) * (θ : ℂ) - 2 * ((-s : ℝ) : ℂ) * (Real.cos θ : ℂ)))
  have hper : Function.Periodic f (2 * Real.pi) := fun θ => by
    simp only [f, Real.cos_add_two_pi]
    rw [show Complex.I * ((m : ℂ) * ((θ + 2 * Real.pi : ℝ) : ℂ) - 2 * ((-s : ℝ) : ℂ) * (Real.cos θ : ℂ)) =
        Complex.I * ((m : ℂ) * (θ : ℂ) - 2 * ((-s : ℝ) : ℂ) * (Real.cos θ : ℂ)) + (m : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring,
      Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  have hint_eq : ∫ θ in (-Real.pi)..Real.pi, f θ = ∫ θ in (-Real.pi)..Real.pi, f (θ + Real.pi) := by
    have h1 := hper.intervalIntegral_add_eq (-Real.pi) 0; have h4 := intervalIntegral.integral_comp_add_right f Real.pi (a := -Real.pi) (b := Real.pi)
    rw [show (-Real.pi : ℝ) + 2 * Real.pi = Real.pi by ring, zero_add] at h1
    rw [show (-Real.pi : ℝ) + Real.pi = 0 by ring, show Real.pi + Real.pi = 2 * Real.pi by ring] at h4; exact h1.trans h4.symm
  have hshift : ∀ θ : ℝ, f (θ + Real.pi) = ((-1 : ℂ) ^ m) *
      Complex.exp (Complex.I * ((m : ℂ) * (θ : ℂ) - 2 * (s : ℂ) * (Real.cos θ : ℂ))) := fun θ => by
    simp only [f, Real.cos_add_pi]
    rw [show Complex.I * ((m : ℂ) * ((θ + Real.pi : ℝ) : ℂ) - 2 * ((-s : ℝ) : ℂ) * ((-Real.cos θ : ℝ) : ℂ)) =
        (m : ℂ) * (Real.pi * Complex.I) + Complex.I * ((m : ℂ) * (θ : ℂ) - 2 * (s : ℂ) * (Real.cos θ : ℂ)) by push_cast; ring,
      Complex.exp_add, Complex.exp_int_mul, Complex.exp_pi_mul_I]
  change (2 * Real.pi : ℂ)⁻¹ * ∫ θ in (-Real.pi)..Real.pi, f θ = _; rw [hint_eq]; simp_rw [hshift]; rw [intervalIntegral.integral_const_mul]; ring

lemma norm_bessel1D_neg_time (m : ℤ) (s : ℝ) : ‖bessel1D m (-s)‖ = ‖bessel1D m s‖ := by
  rw [bessel1D_neg_time, norm_mul, norm_zpow, norm_neg, norm_one, one_zpow, one_mul]

lemma bessel1D_neg_m (m : ℤ) (s : ℝ) : bessel1D (-m) s = bessel1D m s := by
  unfold bessel1D; congr 1
  have h := intervalIntegral.integral_comp_neg
    (fun θ : ℝ => Complex.exp (Complex.I * ((m : ℂ) * (θ : ℂ) - 2 * (s : ℂ) * (Real.cos θ : ℂ))))
    (a := -Real.pi) (b := Real.pi)
  rw [neg_neg] at h; rw [← h]
  exact intervalIntegral.integral_congr (fun θ _ => by rw [Real.cos_neg]; congr 1; push_cast; ring)

lemma bessel1D_continuous (m : ℤ) : Continuous (fun s : ℝ => bessel1D m s) :=
  continuous_const.mul (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (by fun_prop : Continuous fun p : ℝ × ℝ => Complex.exp (Complex.I * ((m : ℂ) * (p.2 : ℂ) - 2 * (p.1 : ℂ) * (Real.cos p.2 : ℂ))))
    (-Real.pi) Real.pi)

lemma freeGreenZero_eq (z : ℂ) : freeGreenZero z = Complex.I * ∫ s in Set.Ioi (0 : ℝ), Complex.exp (Complex.I * (s : ℂ) * z) * (bessel1D 0 s) ^ 3 := by
  unfold freeGreenZero freeGreen3D; congr 1; refine setIntegral_congr_fun measurableSet_Ioi (fun s _ => ?_)
  have hb : bessel1D 0 (-s) = bessel1D 0 s := by rw [bessel1D_neg_time, zpow_zero, one_mul]
  simp [hb, pow_three]

lemma freeGreen3D_eq_parity_mul (z : ℂ) (x : Site3D) :
    freeGreen3D z x = ((-1 : ℂ) ^ (x 0 + x 1 + x 2)) * Complex.I *
      ∫ s in Set.Ioi (0 : ℝ), Complex.exp (Complex.I * (s : ℂ) * z) * ∏ j : Fin 3, bessel1D (x j) s := by
  unfold freeGreen3D
  have hprod : ∀ s : ℝ, Complex.exp (Complex.I * (s : ℂ) * z) * ∏ j : Fin 3, bessel1D (x j) (-s) =
      ((-1 : ℂ) ^ (x 0 + x 1 + x 2)) * (Complex.exp (Complex.I * (s : ℂ) * z) * ∏ j : Fin 3, bessel1D (x j) s) := fun s => by
    simp only [Fin.prod_univ_three, bessel1D_neg_time]; rw [zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0)]; ring
  simp_rw [hprod]; rw [integral_const_mul]; ring

/-! ### Elementary Improper Integrals & Triple-Fubini Helper -/

private lemma integrableOn_Ioi_one_add_rpow_neg {p : ℝ} (hp : 1 < p) :
    IntegrableOn (fun s : ℝ => (1 + s) ^ (-p)) (Set.Ioi 0) volume ∧ ∫ s in Set.Ioi (0 : ℝ), (1 + s) ^ (-p) = (p - 1)⁻¹ := by
  let F : ℝ → ℝ := fun s => -((p - 1)⁻¹) * (1 + s) ^ (1 - p)
  have hderiv : ∀ s ∈ Set.Ioi (0 : ℝ), HasDerivAt F ((1 + s) ^ (-p)) s := fun s hs => by
    have h1 : HasDerivAt (fun t : ℝ => 1 + t) 1 s := (hasDerivAt_id s).const_add 1
    have h2 : HasDerivAt (fun t : ℝ => (1 + t) ^ (1 - p)) (1 * (1 - p) * (1 + s) ^ (1 - p - 1)) s :=
      h1.rpow_const (Or.inl (ne_of_gt (by linarith [Set.mem_Ioi.mp hs])))
    convert h2.const_mul (-((p - 1)⁻¹)) using 1
    rw [show 1 - p - 1 = -p by ring, one_mul, ← mul_assoc,
      show -((p - 1)⁻¹) * (1 - p) = 1 by rw [show 1 - p = -(p - 1) by ring]; field_simp [ne_of_gt (by linarith : 0 < p - 1)],
      one_mul]
  have hcont0 : ContinuousWithinAt F (Set.Ici 0) 0 :=
    (((continuousAt_const.add continuousAt_id).rpow_const (Or.inl (by norm_num))).const_mul _).continuousWithinAt
  have htend : Tendsto F atTop (𝓝 0) := by
    have h2 : Tendsto (fun s : ℝ => (1 + s) ^ (1 - p)) atTop (𝓝 0) :=
      ((tendsto_rpow_neg_atTop (by linarith : 0 < p - 1)).comp
        (tendsto_atTop_add_const_left atTop 1 tendsto_id)).congr (fun s => by simp only [Function.comp_apply, id_eq, show -(p - 1) = 1 - p by ring])
    simpa [F] using h2.const_mul (-((p - 1)⁻¹))
  have hnn : ∀ s ∈ Set.Ioi (0 : ℝ), 0 ≤ (1 + s) ^ (-p) := fun s hs => Real.rpow_nonneg (by linarith [Set.mem_Ioi.mp hs]) (-p)
  exact ⟨integrableOn_Ioi_deriv_of_nonneg hcont0 hderiv hnn htend, by
    rw [integral_Ioi_of_hasDerivAt_of_nonneg hcont0 hderiv hnn htend]; simp [F]⟩

private lemma integrableOn_Ioi_exp_neg_mul_from {v a : ℝ} (hv : 0 < v) :
    IntegrableOn (fun s : ℝ => Real.exp (-v * s)) (Set.Ioi a) volume ∧ ∫ s in Set.Ioi a, Real.exp (-v * s) = v⁻¹ * Real.exp (-v * a) := by
  let F : ℝ → ℝ := fun s => -(v⁻¹) * Real.exp (-v * s)
  have hderiv : ∀ s ∈ Set.Ioi a, HasDerivAt F (Real.exp (-v * s)) s := fun s _ => by
    have hlin : HasDerivAt (fun t : ℝ => -v * t) (-v) s := by simpa [mul_one] using (hasDerivAt_id s).const_mul (-v)
    convert hlin.exp.const_mul (-(v⁻¹)) using 1
    field_simp [ne_of_gt hv]
  have htend : Tendsto F atTop (𝓝 0) := by
    simpa [F] using (Real.tendsto_exp_atBot.comp
      (tendsto_id.const_mul_atTop_of_neg (by linarith : -v < 0))).const_mul (-(v⁻¹))
  have hnn : ∀ s ∈ Set.Ioi a, 0 ≤ Real.exp (-v * s) := fun _ _ => le_of_lt (Real.exp_pos _)
  exact ⟨integrableOn_Ioi_deriv_of_nonneg (by fun_prop : Continuous F).continuousWithinAt hderiv hnn htend, by
    rw [integral_Ioi_of_hasDerivAt_of_nonneg (by fun_prop : Continuous F).continuousWithinAt hderiv hnn htend]; simp [F]⟩

private lemma integrableOn_Ioi_exp_neg_mul {v : ℝ} (hv : 0 < v) :
    IntegrableOn (fun s : ℝ => Real.exp (-v * s)) (Set.Ioi 0) volume ∧ ∫ s in Set.Ioi (0 : ℝ), Real.exp (-v * s) = v⁻¹ := by
  simpa using integrableOn_Ioi_exp_neg_mul_from (a := 0) hv

private lemma norm_exp_I_mul_s_mul_z (s : ℝ) (z : ℂ) : ‖Complex.exp (Complex.I * (s : ℂ) * z)‖ = Real.exp (-z.im * s) := by
  rw [Complex.norm_exp]; congr 1; simp [Complex.mul_re]; ring

private lemma mul_exp_neg_half_le {v s : ℝ} (hv : 0 < v) : s * Real.exp (-(v / 2) * s) ≤ 2 / v := by
  have hle : (v / 2) * s ≤ Real.exp ((v / 2) * s) := le_trans (by linarith) (Real.add_one_le_exp _)
  rw [show s * Real.exp (-(v / 2) * s) = (2 / v) * (((v / 2) * s) * Real.exp (-((v / 2) * s))) by
    rw [show -((v / 2) * s) = -(v / 2) * s by ring]; field_simp [ne_of_gt hv]]
  have h2 : ((v / 2) * s) * Real.exp (-((v / 2) * s)) ≤ 1 := by rw [Real.exp_neg, ← div_eq_mul_inv]; exact (div_le_one (Real.exp_pos _)).mpr hle
  nlinarith [div_pos (by norm_num : (0 : ℝ) < 2) hv]

private lemma integrableOn_Ioi_mul_exp_neg_mul {v : ℝ} (hv : 0 < v) : IntegrableOn (fun s : ℝ => s * Real.exp (-v * s)) (Set.Ioi 0) volume := by
  refine ((integrableOn_Ioi_exp_neg_mul (by linarith : 0 < v / 2)).1.const_mul (2 / v)).mono'
    (by fun_prop : Continuous fun s : ℝ => s * Real.exp (-v * s)).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  rw [Real.norm_of_nonneg (mul_nonneg (le_of_lt (Set.mem_Ioi.mp hs)) (le_of_lt (Real.exp_pos _))),
    show Real.exp (-v * s) = Real.exp (-(v / 2) * s) * Real.exp (-(v / 2) * s) by
      rw [← Real.exp_add]; congr 1; ring, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_exp_neg_half_le hv) (le_of_lt (Real.exp_pos _))

private lemma integral_Ioi_exp_I_mul_of_im_pos {w : ℂ} (hw : 0 < w.im) :
    IntegrableOn (fun s : ℝ => Complex.exp (Complex.I * (s : ℂ) * w)) (Set.Ioi 0) volume ∧
      Complex.I * ∫ s in Set.Ioi (0 : ℝ), Complex.exp (Complex.I * (s : ℂ) * w) = (-w)⁻¹ := by
  have hw0 : w ≠ 0 := fun h => by rw [h] at hw; simp at hw
  have hIw0 : Complex.I * w ≠ 0 := mul_ne_zero Complex.I_ne_zero hw0
  have hint : IntegrableOn (fun s : ℝ => Complex.exp (Complex.I * (s : ℂ) * w)) (Set.Ioi 0) volume :=
    (integrableOn_Ioi_exp_neg_mul hw).1.mono'
      (by fun_prop : Continuous fun s : ℝ => Complex.exp (Complex.I * (s : ℂ) * w)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun s => by rw [norm_exp_I_mul_s_mul_z])
  let F : ℝ → ℂ := fun s => (Complex.I * w)⁻¹ * Complex.exp (Complex.I * (s : ℂ) * w)
  have hderiv : ∀ s ∈ Set.Ici (0 : ℝ), HasDerivAt F (Complex.exp (Complex.I * (s : ℂ) * w)) s := fun s _ => by
    have hlin : HasDerivAt (fun t : ℝ => Complex.I * (t : ℂ) * w) (Complex.I * w) s := by
      simpa [mul_one] using (Complex.ofRealCLM.hasDerivAt.const_mul Complex.I).mul_const w
    convert hlin.cexp.const_mul (Complex.I * w)⁻¹ using 1; field_simp [hIw0]
  have htend : Tendsto F atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simp_rw [show ∀ s, ‖F s‖ = ‖(Complex.I * w)⁻¹‖ * Real.exp (-w.im * s) from fun s => by simp only [F, norm_mul, norm_exp_I_mul_s_mul_z]]
    simpa using (Real.tendsto_exp_atBot.comp
      (tendsto_id.const_mul_atTop_of_neg (by linarith : -w.im < 0))).const_mul ‖(Complex.I * w)⁻¹‖
  exact ⟨hint, by
    rw [integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint htend]; simp only [F, Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero, mul_one, zero_sub]
    field_simp [hIw0, hw0]⟩

private lemma integral_Ioi_mul_exp_I_mul_of_im_pos {w : ℂ} (hw : 0 < w.im) :
    IntegrableOn (fun s : ℝ => (s : ℂ) * Complex.exp (Complex.I * (s : ℂ) * w)) (Set.Ioi 0) volume ∧
      -∫ s in Set.Ioi (0 : ℝ), (s : ℂ) * Complex.exp (Complex.I * (s : ℂ) * w) = ((-w)⁻¹) ^ 2 := by
  have hw0 : w ≠ 0 := fun h => by rw [h] at hw; simp at hw
  have hIw0 : Complex.I * w ≠ 0 := mul_ne_zero Complex.I_ne_zero hw0
  have hint : IntegrableOn (fun s : ℝ => (s : ℂ) * Complex.exp (Complex.I * (s : ℂ) * w)) (Set.Ioi 0) volume := by
    refine (integrableOn_Ioi_mul_exp_neg_mul hw).mono'
      (by fun_prop : Continuous fun s : ℝ => (s : ℂ) * Complex.exp (Complex.I * (s : ℂ) * w)).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (le_of_lt (Set.mem_Ioi.mp hs)), norm_exp_I_mul_s_mul_z]
  let F : ℝ → ℂ := fun s => ((s : ℂ) * (Complex.I * w)⁻¹ - ((Complex.I * w)⁻¹) ^ 2) * Complex.exp (Complex.I * (s : ℂ) * w)
  have hderiv : ∀ s ∈ Set.Ici (0 : ℝ), HasDerivAt F ((s : ℂ) * Complex.exp (Complex.I * (s : ℂ) * w)) s := fun s _ => by
    have h1 : HasDerivAt (fun t : ℝ => (t : ℂ) * (Complex.I * w)⁻¹ - ((Complex.I * w)⁻¹) ^ 2) ((Complex.I * w)⁻¹) s := by
      simpa [one_mul] using (Complex.ofRealCLM.hasDerivAt.mul_const (Complex.I * w)⁻¹).sub_const (((Complex.I * w)⁻¹) ^ 2)
    have hlin : HasDerivAt (fun t : ℝ => Complex.I * (t : ℂ) * w) (Complex.I * w) s := by
      simpa [mul_one] using (Complex.ofRealCLM.hasDerivAt.const_mul Complex.I).mul_const w
    convert h1.mul hlin.cexp using 1; field_simp [hIw0]; ring
  have htend : Tendsto F atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hdom : ∀ᶠ s : ℝ in atTop,
        ‖F s‖ ≤ (2 / w.im * ‖(Complex.I * w)⁻¹‖ + ‖((Complex.I * w)⁻¹) ^ 2‖) * Real.exp (-(w.im / 2) * s) := by
      filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with s hs0
      have hsplit : Real.exp (-w.im * s) = Real.exp (-(w.im / 2) * s) * Real.exp (-(w.im / 2) * s) := by rw [← Real.exp_add]; congr 1; ring
      have hexp1 : Real.exp (-(w.im / 2) * s) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
      have htri : ‖(s : ℂ) * (Complex.I * w)⁻¹ - ((Complex.I * w)⁻¹) ^ 2‖ ≤
          s * ‖(Complex.I * w)⁻¹‖ + ‖((Complex.I * w)⁻¹) ^ 2‖ :=
        (norm_sub_le _ _).trans_eq (by rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hs0])
      calc
        ‖F s‖ = ‖(s : ℂ) * (Complex.I * w)⁻¹ - ((Complex.I * w)⁻¹) ^ 2‖ * Real.exp (-w.im * s) := by simp only [F, norm_mul, norm_exp_I_mul_s_mul_z]
        _ ≤ (s * Real.exp (-(w.im / 2) * s) * ‖(Complex.I * w)⁻¹‖ +
              ‖((Complex.I * w)⁻¹) ^ 2‖ * Real.exp (-(w.im / 2) * s)) * Real.exp (-(w.im / 2) * s) := by
          rw [hsplit]; nlinarith [Real.exp_pos (-(w.im / 2) * s)]
        _ ≤ _ := mul_le_mul_of_nonneg_right (by
          have hA := mul_le_mul_of_nonneg_right (mul_exp_neg_half_le hw (s := s)) (norm_nonneg (Complex.I * w)⁻¹)
          nlinarith [norm_nonneg (((Complex.I * w)⁻¹) ^ 2)]) (le_of_lt (Real.exp_pos _))
    exact squeeze_zero' (Filter.Eventually.of_forall fun _ => norm_nonneg _) hdom
      (by simpa using (Real.tendsto_exp_atBot.comp
        (tendsto_id.const_mul_atTop_of_neg (by linarith : -(w.im / 2) < 0))).const_mul _)
  exact ⟨hint, by
    rw [integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint htend]
    simp only [F, Complex.ofReal_zero, zero_mul, zero_sub, mul_zero, Complex.exp_zero, mul_one, neg_neg]
    rw [inv_pow, inv_pow, mul_pow, Complex.I_sq, neg_sq, neg_one_mul]; ring⟩

private lemma integral_Ioi_s_exp_neg_mul_one_add_le {v : ℝ} (hv : 0 < v) :
    IntegrableOn (fun s : ℝ => s * Real.exp (-v * s) * (1 + s) ^ (-(3 / 2 : ℝ))) (Set.Ioi 0) volume ∧
      ∫ s in Set.Ioi (0 : ℝ), s * Real.exp (-v * s) * (1 + s) ^ (-(3 / 2 : ℝ)) ≤ 3 * v ^ (-(1 / 2 : ℝ)) := by
  let g : ℝ → ℝ := fun s => s * Real.exp (-v * s) * (1 + s) ^ (-(3 / 2 : ℝ))
  have hint : IntegrableOn g (Set.Ioi 0) volume := by
    refine (integrableOn_Ioi_mul_exp_neg_mul hv).mono'
      (((by fun_prop : Continuous fun s : ℝ => s * Real.exp (-v * s)).aestronglyMeasurable).mul
        (ContinuousOn.aestronglyMeasurable (fun s hs => by
          have h1s : (1 : ℝ) + s ≠ 0 := ne_of_gt (by linarith [Set.mem_Ioi.mp hs])
          exact ((continuousAt_const.add continuousAt_id).rpow_const (Or.inl h1s)).continuousWithinAt)
          measurableSet_Ioi)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    have hs0 : 0 < s := Set.mem_Ioi.mp hs; have hrp : (1 + s) ^ (-(3 / 2 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)
    rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (le_of_lt hs0) (le_of_lt (Real.exp_pos _)))
      (Real.rpow_nonneg (by linarith) _))]
    nlinarith [mul_nonneg (le_of_lt hs0) (le_of_lt (Real.exp_pos (-v * s)))]
  refine ⟨hint, ?_⟩; have hv_inv : 0 < v⁻¹ := inv_pos.mpr hv; have hint1 : IntegrableOn g (Set.Ioc 0 v⁻¹) volume := hint.mono_set Set.Ioc_subset_Ioi_self
  have hint2 : IntegrableOn g (Set.Ioi v⁻¹) volume := hint.mono_set (Set.Ioi_subset_Ioi (le_of_lt hv_inv))
  have hpart : ∫ s in Set.Ioi (0 : ℝ), g s = (∫ s in Set.Ioc (0 : ℝ) v⁻¹, g s) + (∫ s in Set.Ioi v⁻¹, g s) := by
    rw [← Set.Ioc_union_Ioi_eq_Ioi (le_of_lt hv_inv), setIntegral_union (Set.Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi hint1 hint2]
  have hg_le : ∀ s : ℝ, 0 < s → g s ≤ s ^ (-(1 / 2 : ℝ)) * Real.exp (-v * s) := fun s hs => by
    have hpow := Real.rpow_le_rpow_of_nonpos hs (by linarith : s ≤ 1 + s) (by norm_num : -(3 / 2 : ℝ) ≤ 0)
    have hprod : s * s ^ (-(3 / 2 : ℝ)) = s ^ (-(1 / 2 : ℝ)) := by
      rw [show s * s ^ (-(3 / 2 : ℝ)) = s ^ (1 : ℝ) * s ^ (-(3 / 2 : ℝ)) by rw [Real.rpow_one], ← Real.rpow_add hs]; congr 1; norm_num
    calc g s = (s * (1 + s) ^ (-(3 / 2 : ℝ))) * Real.exp (-v * s) := by simp [g]; ring
      _ ≤ (s * s ^ (-(3 / 2 : ℝ))) * Real.exp (-v * s) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow (le_of_lt hs)) (le_of_lt (Real.exp_pos _))
      _ = _ := by rw [hprod]
  have hpart1 : ∫ s in Set.Ioc (0 : ℝ) v⁻¹, g s ≤ 2 * v ^ (-(1 / 2 : ℝ)) := by
    have h_int_rpow : IntegrableOn (fun s : ℝ => s ^ (-(1 / 2 : ℝ))) (Set.Ioc 0 v⁻¹) volume :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le (le_of_lt hv_inv)).mp
        (intervalIntegral.intervalIntegrable_rpow' (by norm_num))
    have hmono := setIntegral_mono_on hint1 h_int_rpow measurableSet_Ioc (fun s hs =>
      (hg_le s hs.1).trans (by
        have hexp : Real.exp (-v * s) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [hs.1]); nlinarith [Real.rpow_nonneg (le_of_lt hs.1) (-(1 / 2 : ℝ))]))
    have hval : ∫ s in Set.Ioc (0 : ℝ) v⁻¹, s ^ (-(1 / 2 : ℝ)) = 2 * v ^ (-(1 / 2 : ℝ)) := by
      rw [← intervalIntegral.integral_of_le (le_of_lt hv_inv),
        integral_rpow (Or.inl (by norm_num : (-1 : ℝ) < -(1 / 2 : ℝ))),
        Real.zero_rpow (by norm_num), sub_zero, show -(1 / 2 : ℝ) + 1 = 1 / 2 by norm_num,
        Real.inv_rpow (le_of_lt hv), ← Real.rpow_neg (le_of_lt hv)]; ring
    linarith
  have hpart2 : ∫ s in Set.Ioi v⁻¹, g s ≤ v ^ (-(1 / 2 : ℝ)) := by
    have hexp_from := integrableOn_Ioi_exp_neg_mul_from (a := v⁻¹) hv
    have hmono := setIntegral_mono_on hint2 (hexp_from.1.const_mul (v ^ (1 / 2 : ℝ))) measurableSet_Ioi
      (fun s hs => (hg_le s (lt_trans hv_inv hs)).trans (mul_le_mul_of_nonneg_right (by
        have h1 := Real.rpow_le_rpow_of_nonpos hv_inv (le_of_lt hs) (by norm_num : -(1 / 2 : ℝ) ≤ 0)
        rw [Real.inv_rpow (le_of_lt hv), ← Real.rpow_neg (le_of_lt hv)] at h1; simpa using h1)
        (le_of_lt (Real.exp_pos _))))
    have hval : ∫ s in Set.Ioi v⁻¹, v ^ ((1 / 2 : ℝ)) * Real.exp (-v * s) ≤ v ^ (-(1 / 2 : ℝ)) := by
      rw [integral_const_mul, hexp_from.2]
      have hexp1 : Real.exp (-v * v⁻¹) ≤ 1 := Real.exp_le_one_iff.mpr (by rw [neg_mul, mul_inv_cancel₀ (ne_of_gt hv)]; norm_num)
      have hv_id : v ^ ((1 / 2 : ℝ)) * v⁻¹ = v ^ (-(1 / 2 : ℝ)) := by rw [← Real.rpow_neg_one v, ← Real.rpow_add hv]; congr 1; norm_num
      exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexp1 (le_of_lt hv_inv))
        (Real.rpow_nonneg (le_of_lt hv) _)).trans_eq (by rw [mul_one, hv_id])
    linarith
  change ∫ s in Set.Ioi (0 : ℝ), g s ≤ 3 * v ^ (-(1 / 2 : ℝ)); linarith

private lemma bessel1D_zero_cube_bound {C₀ : ℝ} (hb0 : ∀ s : ℝ, 0 ≤ s → ‖bessel1D 0 s‖ ≤ C₀ * (1 + s) ^ (-(1 : ℝ) / 2)) {s : ℝ} (hs : 0 ≤ s) :
    ‖bessel1D 0 s‖ ^ 3 ≤ C₀ ^ 3 * (1 + s) ^ (-(3 / 2 : ℝ)) := by
  have h1 := pow_le_pow_left₀ (norm_nonneg _) (hb0 s hs) 3
  rw [mul_pow, ← Real.rpow_natCast ((1 + s) ^ (-(1 : ℝ) / 2)) 3, ← Real.rpow_mul (by linarith : 0 ≤ 1 + s)] at h1
  convert h1 using 2; norm_num

/-! ### Boundedness, Continuity, Lipschitz & Fourier Representation of `freeGreen3D` -/

theorem freeGreenZero_integrableOn {C₀ : ℝ} (hb0 : ∀ s : ℝ, 0 ≤ s → ‖bessel1D 0 s‖ ≤ C₀ * (1 + s) ^ (-(1 : ℝ) / 2)) {z : ℂ} (hz : 0 ≤ z.im) :
    IntegrableOn (fun s : ℝ => Complex.exp (Complex.I * (s : ℂ) * z) * (bessel1D 0 s) ^ 3) (Set.Ioi 0) volume := by
  refine ((integrableOn_Ioi_one_add_rpow_neg (by norm_num : (1 : ℝ) < 3 / 2)).1.const_mul (C₀ ^ 3)).mono'
    ((by fun_prop : Continuous fun s : ℝ => Complex.exp (Complex.I * (s : ℂ) * z)).mul
      ((bessel1D_continuous 0).pow 3)).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  rw [norm_mul, norm_exp_I_mul_s_mul_z, norm_pow]; have hs0 : 0 ≤ s := le_of_lt (Set.mem_Ioi.mp hs)
  exact (mul_le_mul (Real.exp_le_one_iff.mpr (by nlinarith)) (bessel1D_zero_cube_bound hb0 hs0)
    (pow_nonneg (norm_nonneg _) 3) zero_le_one).trans_eq (one_mul _)

/-- Uniform boundedness of `g(z)` on `{Im z ≥ 0}`. -/
theorem freeGreenZero_norm_le {C₀ : ℝ} (hb0 : ∀ s : ℝ, 0 ≤ s → ‖bessel1D 0 s‖ ≤ C₀ * (1 + s) ^ (-(1 : ℝ) / 2)) {z : ℂ} (hz : 0 ≤ z.im) :
    ‖freeGreenZero z‖ ≤ 2 * C₀ ^ 3 := by
  rw [freeGreenZero_eq, norm_mul, Complex.norm_I, one_mul]; have hint_dom := integrableOn_Ioi_one_add_rpow_neg (by norm_num : (1 : ℝ) < 3 / 2)
  refine (norm_integral_le_of_norm_le (hint_dom.1.const_mul (C₀ ^ 3)) ?_).trans ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    have hs0 : 0 ≤ s := le_of_lt (Set.mem_Ioi.mp hs); rw [norm_mul, norm_exp_I_mul_s_mul_z, norm_pow]
    exact (mul_le_mul (Real.exp_le_one_iff.mpr (by nlinarith)) (bessel1D_zero_cube_bound hb0 hs0)
      (pow_nonneg (norm_nonneg _) 3) zero_le_one).trans_eq (one_mul _)
  · rw [integral_const_mul, hint_dom.2]; norm_num; linarith

/-- Continuity of `g(z)` up to and including the real axis `{Im z ≥ 0}`. -/
theorem freeGreenZero_continuousOn {C₀ : ℝ} (hb0 : ∀ s : ℝ, 0 ≤ s → ‖bessel1D 0 s‖ ≤ C₀ * (1 + s) ^ (-(1 : ℝ) / 2)) :
    ContinuousOn freeGreenZero {z : ℂ | 0 ≤ z.im} := by
  rw [show freeGreenZero = fun z => Complex.I * ∫ s in Set.Ioi (0 : ℝ), Complex.exp (Complex.I * (s : ℂ) * z) * (bessel1D 0 s) ^ 3 from funext freeGreenZero_eq]
  refine continuousOn_const.mul (continuousOn_of_dominated
    (bound := fun s : ℝ => C₀ ^ 3 * (1 + s) ^ (-(3 / 2 : ℝ)))
    (fun z _ => ((by fun_prop : Continuous fun s : ℝ => Complex.exp (Complex.I * (s : ℂ) * z)).mul
      ((bessel1D_continuous 0).pow 3)).aestronglyMeasurable)
    (fun z hz => by
      have hzim : 0 ≤ z.im := hz
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      have hs0 : 0 ≤ s := le_of_lt (Set.mem_Ioi.mp hs); rw [norm_mul, norm_exp_I_mul_s_mul_z, norm_pow]
      exact (mul_le_mul (Real.exp_le_one_iff.mpr (by nlinarith)) (bessel1D_zero_cube_bound hb0 hs0)
        (pow_nonneg (norm_nonneg _) 3) zero_le_one).trans_eq (one_mul _))
    ((integrableOn_Ioi_one_add_rpow_neg (by norm_num : (1 : ℝ) < 3 / 2)).1.const_mul (C₀ ^ 3))
    (Filter.Eventually.of_forall fun s => (by fun_prop : Continuous fun z : ℂ => Complex.exp (Complex.I * (s : ℂ) * z) * (bessel1D 0 s) ^ 3).continuousOn))

/-- Derivative bound `‖g'(z)‖ ≤ 3 C₀³ (Im z)^{-1/2}`. -/
theorem freeGreenZeroDeriv_norm_le {C₀ : ℝ} (hC0 : 0 ≤ C₀) (hb0 : ∀ s : ℝ, 0 ≤ s → ‖bessel1D 0 s‖ ≤ C₀ * (1 + s) ^ (-(1 : ℝ) / 2)) {z : ℂ} (hz : 0 < z.im) :
    ‖freeGreenZeroDeriv z‖ ≤ 3 * C₀ ^ 3 * (z.im) ^ (-(1 / 2 : ℝ)) := by
  unfold freeGreenZeroDeriv; rw [norm_neg]; have hdom := integral_Ioi_s_exp_neg_mul_one_add_le hz
  refine (norm_integral_le_of_norm_le (hdom.1.const_mul (C₀ ^ 3)) ?_).trans ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    have hs0 : 0 ≤ s := le_of_lt (Set.mem_Ioi.mp hs); rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hs0, norm_exp_I_mul_s_mul_z, norm_pow]
    exact (mul_le_mul_of_nonneg_left (bessel1D_zero_cube_bound hb0 hs0)
      (mul_nonneg hs0 (le_of_lt (Real.exp_pos _)))).trans_eq (by ring)
  · rw [integral_const_mul]
    exact (mul_le_mul_of_nonneg_left hdom.2 (pow_nonneg hC0 3)).trans_eq (by ring)

private lemma norm_exp_I_mul_sub_le {s v₀ : ℝ} (hs : 0 ≤ s) {z₁ z₂ : ℂ} (hz₁ : v₀ ≤ z₁.im) (hz₂ : v₀ ≤ z₂.im) :
    ‖Complex.exp (Complex.I * (s : ℂ) * z₁) - Complex.exp (Complex.I * (s : ℂ) * z₂)‖ ≤ s * Real.exp (-v₀ * s) * ‖z₁ - z₂‖ := by
  let γ : ℝ → ℂ := fun τ => Complex.exp (Complex.I * (s : ℂ) * (z₂ + (τ : ℂ) * (z₁ - z₂)))
  have hderiv : ∀ τ ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt γ (Complex.I * (s : ℂ) * (z₁ - z₂) * γ τ) τ := fun τ _ => by
    have hlin : HasDerivAt (fun t : ℝ => Complex.I * (s : ℂ) * (z₂ + (t : ℂ) * (z₁ - z₂)))
        (Complex.I * (s : ℂ) * (z₁ - z₂)) τ := by
      simpa [one_mul] using ((Complex.ofRealCLM.hasDerivAt.mul_const (z₁ - z₂)).const_add z₂).const_mul (Complex.I * (s : ℂ))
    convert hlin.cexp using 1; ring
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((by fun_prop : Continuous fun τ : ℝ => Complex.I * (s : ℂ) * (z₁ - z₂) * γ τ).intervalIntegrable 0 1)
  rw [show Complex.exp (Complex.I * (s : ℂ) * z₁) = γ 1 by simp [γ], show Complex.exp (Complex.I * (s : ℂ) * z₂) = γ 0 by simp [γ], ← hftc]
  have hres : ‖∫ τ in (0 : ℝ)..1, Complex.I * (s : ℂ) * (z₁ - z₂) * γ τ‖ ≤
      (s * Real.exp (-v₀ * s) * ‖z₁ - z₂‖) * |1 - 0| :=
    intervalIntegral.norm_integral_le_of_norm_le_const (fun τ hτ => by
      rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hτ
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_of_nonneg hs]
      have him : v₀ ≤ (z₂ + (τ : ℂ) * (z₁ - z₂)).im := by
        simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.sub_im, zero_mul, add_zero]; nlinarith [hτ.1, hτ.2]
      have hγn : ‖γ τ‖ ≤ Real.exp (-v₀ * s) := by simp only [γ, norm_exp_I_mul_s_mul_z]; exact Real.exp_le_exp.mpr (by nlinarith)
      exact (mul_le_mul_of_nonneg_left hγn (mul_nonneg hs (norm_nonneg _))).trans_eq (by ring))
  simpa using hres

/-- Lipschitz bound on `g(z)` in `{Im z ≥ v₀}`. -/
theorem freeGreenZero_lipschitz {C₀ : ℝ} (hC0 : 0 ≤ C₀) (hb0 : ∀ s : ℝ, 0 ≤ s → ‖bessel1D 0 s‖ ≤ C₀ * (1 + s) ^ (-(1 : ℝ) / 2))
    {v₀ : ℝ} (hv₀ : 0 < v₀) {z₁ z₂ : ℂ} (hz₁ : v₀ ≤ z₁.im) (hz₂ : v₀ ≤ z₂.im) :
    ‖freeGreenZero z₁ - freeGreenZero z₂‖ ≤ 3 * C₀ ^ 3 * v₀ ^ (-(1 / 2 : ℝ)) * ‖z₁ - z₂‖ := by
  rw [freeGreenZero_eq, freeGreenZero_eq, ← mul_sub, norm_mul, Complex.norm_I, one_mul,
    ← integral_sub (freeGreenZero_integrableOn hb0 (le_trans (le_of_lt hv₀) hz₁))
      (freeGreenZero_integrableOn hb0 (le_trans (le_of_lt hv₀) hz₂))]
  have hdom := integral_Ioi_s_exp_neg_mul_one_add_le hv₀; refine (norm_integral_le_of_norm_le (hdom.1.const_mul (C₀ ^ 3 * ‖z₁ - z₂‖)) ?_).trans ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    have hs0 : 0 ≤ s := le_of_lt (Set.mem_Ioi.mp hs); rw [← sub_mul, norm_mul, norm_pow]
    exact (mul_le_mul (norm_exp_I_mul_sub_le hs0 hz₁ hz₂) (bessel1D_zero_cube_bound hb0 hs0)
      (pow_nonneg (norm_nonneg _) 3)
      (mul_nonneg (mul_nonneg hs0 (le_of_lt (Real.exp_pos _))) (norm_nonneg _))).trans_eq (by ring)
  · rw [integral_const_mul]
    exact (mul_le_mul_of_nonneg_left hdom.2 (mul_nonneg (pow_nonneg hC0 3) (norm_nonneg _))).trans_eq (by ring)

private lemma integral_Ioi_intervalIntegral_swap {f : ℝ → ℝ → ℂ} {g : ℝ → ℝ}
    (hf_cont : Continuous (Function.uncurry f)) (hg_int : IntegrableOn g (Set.Ioi 0) volume)
    (hf_bound : ∀ s ∈ Set.Ioi (0 : ℝ), ∀ θ ∈ Set.Ioc (-Real.pi) Real.pi, ‖f s θ‖ ≤ g s) :
    ∫ s in Set.Ioi (0 : ℝ), (∫ θ in (-Real.pi)..Real.pi, f s θ) = ∫ θ in (-Real.pi)..Real.pi, (∫ s in Set.Ioi (0 : ℝ), f s θ) := by
  simp_rw [intervalIntegral.integral_of_le (by linarith [Real.pi_pos] : -Real.pi ≤ Real.pi)]
  refine MeasureTheory.integral_integral_swap
    ((hg_int.integrable.comp_fst (volume.restrict (Set.Ioc (-Real.pi) Real.pi))).mono'
      hf_cont.aestronglyMeasurable ?_)
  rw [Measure.prod_restrict]
  filter_upwards [ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioc)] with p hp
  exact hf_bound p.1 hp.1 p.2 hp.2

private lemma integral_Ioi_triple_swap {F : ℝ → ℝ → ℝ → ℝ → ℂ} {g : ℝ → ℝ} (hF_cont : Continuous (fun p : ℝ × ℝ × ℝ × ℝ => F p.1 p.2.1 p.2.2.1 p.2.2.2))
    (hg_int : IntegrableOn g (Set.Ioi 0) volume)
    (hF_bd : ∀ s ∈ Set.Ioi (0 : ℝ), ∀ k₀ k₁ k₂ : ℝ, ‖F s k₀ k₁ k₂‖ ≤ g s) :
    ∫ s in Set.Ioi (0 : ℝ), ∫ k₀ in (-Real.pi)..Real.pi, ∫ k₁ in (-Real.pi)..Real.pi,
        ∫ k₂ in (-Real.pi)..Real.pi, F s k₀ k₁ k₂ =
      ∫ k₀ in (-Real.pi)..Real.pi, ∫ k₁ in (-Real.pi)..Real.pi, ∫ k₂ in (-Real.pi)..Real.pi, ∫ s in Set.Ioi (0 : ℝ), F s k₀ k₁ k₂ := by
  have hc2 : Continuous (fun p : (ℝ × ℝ × ℝ) × ℝ => F p.1.1 p.1.2.1 p.1.2.2 p.2) :=
    hF_cont.comp (continuous_fst.fst.prodMk (continuous_fst.snd.fst.prodMk
      (continuous_fst.snd.snd.prodMk continuous_snd)))
  have hI2 : Continuous (fun p : ℝ × ℝ × ℝ => ∫ k₂ in (-Real.pi)..Real.pi, F p.1 p.2.1 p.2.2 k₂) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hc2 (-Real.pi) Real.pi
  have hc1 : Continuous (fun p : (ℝ × ℝ) × ℝ => ∫ k₂ in (-Real.pi)..Real.pi, F p.1.1 p.1.2 p.2 k₂) :=
    hI2.comp (continuous_fst.fst.prodMk (continuous_fst.snd.prodMk continuous_snd))
  have hI1 : Continuous (fun p : ℝ × ℝ => ∫ k₁ in (-Real.pi)..Real.pi, ∫ k₂ in (-Real.pi)..Real.pi, F p.1 p.2 k₁ k₂) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hc1 (-Real.pi) Real.pi
  have hswap1 := integral_Ioi_intervalIntegral_swap
    (f := fun s k₀ => ∫ k₁ in (-Real.pi)..Real.pi, ∫ k₂ in (-Real.pi)..Real.pi, F s k₀ k₁ k₂)
    hI1 (hg_int.const_mul ((2 * Real.pi) ^ 2)) (fun s hs k₀ _ => by
    have h2 : ∀ k₁ ∈ Set.uIoc (-Real.pi) Real.pi,
        ‖∫ k₂ in (-Real.pi)..Real.pi, F s k₀ k₁ k₂‖ ≤ g s * (2 * Real.pi) := fun k₁ _ => by
      have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := -Real.pi) (b := Real.pi)
        (f := fun k₂ => F s k₀ k₁ k₂) (fun k₂ _ => hF_bd s hs k₀ k₁ k₂)
      rwa [abs_pi_sub_neg_pi] at h
    have h1 := intervalIntegral.norm_integral_le_of_norm_le_const h2; rw [abs_pi_sub_neg_pi] at h1
    linarith [show g s * (2 * Real.pi) * (2 * Real.pi) = (2 * Real.pi) ^ 2 * g s by ring])
  have hswap2 : ∀ k₀ : ℝ,
      ∫ s in Set.Ioi (0 : ℝ), ∫ k₁ in (-Real.pi)..Real.pi, ∫ k₂ in (-Real.pi)..Real.pi, F s k₀ k₁ k₂ =
      ∫ k₁ in (-Real.pi)..Real.pi, ∫ s in Set.Ioi (0 : ℝ), ∫ k₂ in (-Real.pi)..Real.pi, F s k₀ k₁ k₂ := fun k₀ =>
    integral_Ioi_intervalIntegral_swap
      (hI2.comp (continuous_fst.prodMk (continuous_const.prodMk continuous_snd)))
      (hg_int.const_mul (2 * Real.pi)) (fun s hs k₁ _ => by
        have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := -Real.pi) (b := Real.pi)
          (f := fun k₂ => F s k₀ k₁ k₂) (fun k₂ _ => hF_bd s hs k₀ k₁ k₂)
        rw [abs_pi_sub_neg_pi] at h; linarith [show g s * (2 * Real.pi) = (2 * Real.pi) * g s by ring])
  have hswap3 : ∀ k₀ k₁ : ℝ,
      ∫ s in Set.Ioi (0 : ℝ), ∫ k₂ in (-Real.pi)..Real.pi, F s k₀ k₁ k₂ =
      ∫ k₂ in (-Real.pi)..Real.pi, ∫ s in Set.Ioi (0 : ℝ), F s k₀ k₁ k₂ := fun k₀ k₁ =>
    integral_Ioi_intervalIntegral_swap
      (hF_cont.comp (continuous_fst.prodMk (continuous_const.prodMk (continuous_const.prodMk continuous_snd))))
      hg_int (fun s hs k₂ _ => hF_bd s hs k₀ k₁ k₂)
  rw [hswap1]; simp_rw [hswap2, hswap3]

private lemma bessel1D_neg_time_prod_eq_iterated (x : Site3D) (s : ℝ) :
    ∏ j : Fin 3, bessel1D (x j) (-s) = ((2 * Real.pi : ℂ)⁻¹ ^ 3) *
      ∫ k₀ in (-Real.pi)..Real.pi, ∫ k₁ in (-Real.pi)..Real.pi, ∫ k₂ in (-Real.pi)..Real.pi,
        Complex.exp (Complex.I * (∑ j : Fin 3, (x j : ℂ) * (![k₀, k₁, k₂] j : ℂ) - (s : ℂ) * (disp3D ![k₀, k₁, k₂] : ℂ))) := by
  simp only [Fin.prod_univ_three, bessel1D, disp3D_vec3, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, vec3_two]
  have hexp : ∀ k₀ k₁ k₂ : ℝ,
      Complex.exp (Complex.I * ((x 0 : ℂ) * (k₀ : ℂ) + (x 1 : ℂ) * (k₁ : ℂ) + (x 2 : ℂ) * (k₂ : ℂ) -
        (s : ℂ) * ((-2 * (Real.cos k₀ + Real.cos k₁ + Real.cos k₂) : ℝ) : ℂ))) =
      Complex.exp (Complex.I * ((x 0 : ℂ) * (k₀ : ℂ) - 2 * ((-s : ℝ) : ℂ) * (Real.cos k₀ : ℂ))) *
      (Complex.exp (Complex.I * ((x 1 : ℂ) * (k₁ : ℂ) - 2 * ((-s : ℝ) : ℂ) * (Real.cos k₁ : ℂ))) *
       Complex.exp (Complex.I * ((x 2 : ℂ) * (k₂ : ℂ) - 2 * ((-s : ℝ) : ℂ) * (Real.cos k₂ : ℂ)))) := fun k₀ k₁ k₂ => by
    rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
  simp_rw [hexp, intervalIntegral.integral_const_mul, intervalIntegral.integral_mul_const]; ring

/-- Exact Fourier integral representation of `freeGreen3D z x` for `0 < z.im`. -/
theorem freeGreen3D_fourier {z : ℂ} (hz : 0 < z.im) (x : Site3D) :
    freeGreen3D z x = contAvg3D (fun k => Complex.exp (Complex.I * ∑ j : Fin 3, (x j : ℂ) * (k j : ℂ)) * ((disp3D k : ℂ) - z)⁻¹) := by
  unfold freeGreen3D contAvg3D; simp_rw [bessel1D_neg_time_prod_eq_iterated]
  let F : ℝ → ℝ → ℝ → ℝ → ℂ := fun s k₀ k₁ k₂ =>
    Complex.exp (Complex.I * (s : ℂ) * z) * Complex.exp (Complex.I * (∑ j : Fin 3, (x j : ℂ) * (![k₀, k₁, k₂] j : ℂ) - (s : ℂ) * (disp3D ![k₀, k₁, k₂] : ℂ)))
  have hpull : ∀ s : ℝ,
      Complex.exp (Complex.I * (s : ℂ) * z) * (((2 * Real.pi : ℂ)⁻¹ ^ 3) *
        ∫ k₀ in (-Real.pi)..Real.pi, ∫ k₁ in (-Real.pi)..Real.pi, ∫ k₂ in (-Real.pi)..Real.pi,
          Complex.exp (Complex.I * (∑ j : Fin 3, (x j : ℂ) * (![k₀, k₁, k₂] j : ℂ) - (s : ℂ) * (disp3D ![k₀, k₁, k₂] : ℂ)))) =
      ((2 * Real.pi : ℂ)⁻¹ ^ 3) * ∫ k₀ in (-Real.pi)..Real.pi, ∫ k₁ in (-Real.pi)..Real.pi, ∫ k₂ in (-Real.pi)..Real.pi, F s k₀ k₁ k₂ := fun s => by
    rw [← mul_assoc, mul_comm (Complex.exp (Complex.I * (s : ℂ) * z)), mul_assoc]; congr 1; simp_rw [← intervalIntegral.integral_const_mul]; rfl
  simp_rw [hpull, integral_const_mul]; rw [← mul_assoc, mul_comm Complex.I, mul_assoc]; congr 1
  have hF_cont : Continuous (fun p : ℝ × ℝ × ℝ × ℝ => F p.1 p.2.1 p.2.2.1 p.2.2.2) := by simp only [F, disp3D_vec3, Fin.sum_univ_three, vec3_two]; fun_prop
  have hF_bd : ∀ s ∈ Set.Ioi (0 : ℝ), ∀ k₀ k₁ k₂ : ℝ, ‖F s k₀ k₁ k₂‖ ≤ Real.exp (-z.im * s) := fun s _ k₀ k₁ k₂ => by
    refine le_of_eq ?_; simp only [F, norm_mul, norm_exp_I_mul_s_mul_z]
    have hre : (Complex.I * (∑ j : Fin 3, (x j : ℂ) * (![k₀, k₁, k₂] j : ℂ) -
        (s : ℂ) * (disp3D ![k₀, k₁, k₂] : ℂ))).re = 0 := by simp [Complex.mul_re, Fin.sum_univ_three]
    rw [Complex.norm_exp, hre, Real.exp_zero, mul_one]
  rw [integral_Ioi_triple_swap hF_cont (integrableOn_Ioi_exp_neg_mul hz).1 hF_bd]; simp_rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr (fun k₀ _ => intervalIntegral.integral_congr (fun k₁ _ => intervalIntegral.integral_congr (fun k₂ _ => ?_)))
  have hF_rew : ∀ s : ℝ, F s k₀ k₁ k₂ =
      Complex.exp (Complex.I * ∑ j : Fin 3, (x j : ℂ) * (![k₀, k₁, k₂] j : ℂ)) *
        Complex.exp (Complex.I * (s : ℂ) * (z - (disp3D ![k₀, k₁, k₂] : ℂ))) := fun s => by
    simp only [F]; rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; ring
  simp_rw [hF_rew, integral_const_mul]; have hlap := (integral_Ioi_exp_I_mul_of_im_pos (w := z - (disp3D ![k₀, k₁, k₂] : ℂ)) (by simpa using hz)).2
  rw [show -(z - (disp3D ![k₀, k₁, k₂] : ℂ)) = (disp3D ![k₀, k₁, k₂] : ℂ) - z by ring] at hlap
  calc _ = Complex.exp (Complex.I * ∑ j : Fin 3, (x j : ℂ) * (![k₀, k₁, k₂] j : ℂ)) *
        (Complex.I * ∫ s in Set.Ioi (0 : ℝ), Complex.exp (Complex.I * (s : ℂ) * (z - (disp3D ![k₀, k₁, k₂] : ℂ)))) := by ring
    _ = _ := by rw [hlap]

theorem freeGreenZero_fourier {z : ℂ} (hz : 0 < z.im) : freeGreenZero z = contAvg3D (fun k => ((disp3D k : ℂ) - z)⁻¹) := by
  simpa [freeGreenZero] using freeGreen3D_fourier hz 0

/-- Exact Fourier integral representation of `g'(z)` for `0 < z.im`. -/
theorem freeGreenZeroDeriv_fourier {z : ℂ} (hz : 0 < z.im) : freeGreenZeroDeriv z = contAvg3D (fun k => ((disp3D k : ℂ) - z)⁻¹ ^ 2) := by
  unfold freeGreenZeroDeriv contAvg3D
  have hb0_eq : ∀ s : ℝ, (bessel1D 0 s) ^ 3 = ∏ j : Fin 3, bessel1D ((0 : Site3D) j) (-s) := fun s => by
    have hb : bessel1D 0 (-s) = bessel1D 0 s := by rw [bessel1D_neg_time, zpow_zero, one_mul]
    simp [hb, pow_three]
  simp_rw [hb0_eq, bessel1D_neg_time_prod_eq_iterated]
  let F : ℝ → ℝ → ℝ → ℝ → ℂ := fun s k₀ k₁ k₂ => (s : ℂ) * Complex.exp (Complex.I * (s : ℂ) * (z - (disp3D ![k₀, k₁, k₂] : ℂ)))
  have hpull : ∀ s : ℝ,
      (s : ℂ) * Complex.exp (Complex.I * (s : ℂ) * z) * (((2 * Real.pi : ℂ)⁻¹ ^ 3) *
        ∫ k₀ in (-Real.pi)..Real.pi, ∫ k₁ in (-Real.pi)..Real.pi, ∫ k₂ in (-Real.pi)..Real.pi,
          Complex.exp (Complex.I * (∑ j : Fin 3, ((0 : Site3D) j : ℂ) * (![k₀, k₁, k₂] j : ℂ) - (s : ℂ) * (disp3D ![k₀, k₁, k₂] : ℂ)))) =
      ((2 * Real.pi : ℂ)⁻¹ ^ 3) * ∫ k₀ in (-Real.pi)..Real.pi, ∫ k₁ in (-Real.pi)..Real.pi, ∫ k₂ in (-Real.pi)..Real.pi, F s k₀ k₁ k₂ := fun s => by
    have harg : ∀ k₀ k₁ k₂ : ℝ, (s : ℂ) * Complex.exp (Complex.I * (s : ℂ) * z) *
        Complex.exp (Complex.I * (∑ j : Fin 3, ((0 : Site3D) j : ℂ) * (![k₀, k₁, k₂] j : ℂ) -
          (s : ℂ) * (disp3D ![k₀, k₁, k₂] : ℂ))) = F s k₀ k₁ k₂ := fun k₀ k₁ k₂ => by
      simp only [F, Pi.zero_apply, Int.cast_zero, zero_mul, Finset.sum_const_zero, zero_sub, mul_assoc, ← Complex.exp_add]; congr 2; ring
    rw [← mul_assoc, mul_comm ((s : ℂ) * Complex.exp (Complex.I * (s : ℂ) * z)), mul_assoc]; congr 1; simp_rw [← intervalIntegral.integral_const_mul, harg]
  simp_rw [hpull, integral_const_mul, ← mul_neg]; congr 1
  have hF_cont : Continuous (fun p : ℝ × ℝ × ℝ × ℝ => F p.1 p.2.1 p.2.2.1 p.2.2.2) := by simp only [F, disp3D_vec3]; fun_prop
  have hF_bd : ∀ s ∈ Set.Ioi (0 : ℝ), ∀ k₀ k₁ k₂ : ℝ, ‖F s k₀ k₁ k₂‖ ≤ s * Real.exp (-z.im * s) :=
    fun s hs k₀ k₁ k₂ => le_of_eq (by
      simp only [F, norm_mul, Complex.norm_real, Real.norm_of_nonneg (le_of_lt (Set.mem_Ioi.mp hs)),
        norm_exp_I_mul_s_mul_z, Complex.sub_im, Complex.ofReal_im, sub_zero])
  rw [integral_Ioi_triple_swap hF_cont (integrableOn_Ioi_mul_exp_neg_mul hz) hF_bd]; simp_rw [← intervalIntegral.integral_neg]
  refine intervalIntegral.integral_congr (fun k₀ _ => intervalIntegral.integral_congr (fun k₁ _ => intervalIntegral.integral_congr (fun k₂ _ => ?_)))
  have hlap := (integral_Ioi_mul_exp_I_mul_of_im_pos (w := z - (disp3D ![k₀, k₁, k₂] : ℂ)) (by simpa using hz)).2
  rwa [show -(z - (disp3D ![k₀, k₁, k₂] : ℂ)) = (disp3D ![k₀, k₁, k₂] : ℂ) - z by ring] at hlap

private lemma intervalIntegral_exp_I_int_mul (m : ℤ) :
    ∫ θ in (-Real.pi)..Real.pi, Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ)) = if m = 0 then (2 * Real.pi : ℂ) else 0 := by
  by_cases hm : m = 0
  · subst hm; simp [two_mul]
  · rw [ite_eq_right (fun h => absurd h hm)]
    have hm0 : Complex.I * (m : ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero (Int.cast_ne_zero.mpr hm)
    let F : ℝ → ℂ := fun θ => (Complex.I * (m : ℂ))⁻¹ * Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ))
    have hderiv : ∀ θ ∈ Set.uIcc (-Real.pi) Real.pi,
        HasDerivAt F (Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ))) θ := fun θ _ => by
      have hlin : HasDerivAt (fun t : ℝ => Complex.I * (m : ℂ) * (t : ℂ)) (Complex.I * (m : ℂ)) θ := by
        simpa [mul_one] using Complex.ofRealCLM.hasDerivAt.const_mul (Complex.I * (m : ℂ))
      convert hlin.cexp.const_mul (Complex.I * (m : ℂ))⁻¹ using 1; field_simp [hm0]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((by fun_prop : Continuous fun θ : ℝ => Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ))).intervalIntegrable _ _)]
    simp only [F, ← mul_sub]
    rw [show Complex.exp (Complex.I * (m : ℂ) * (Real.pi : ℂ)) =
        Complex.exp (Complex.I * (m : ℂ) * ((-Real.pi : ℝ) : ℂ)) by
      rw [show Complex.I * (m : ℂ) * (Real.pi : ℂ) =
          Complex.I * (m : ℂ) * ((-Real.pi : ℝ) : ℂ) + (m : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring,
        Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one], sub_self, mul_zero]

private lemma contAvg3D_continuous_inner {g : (Fin 3 → ℝ) → ℂ} (hg : Continuous g) :
    Continuous (fun k₀ : ℝ => ∫ k₁ in (-Real.pi)..Real.pi, ∫ k₂ in (-Real.pi)..Real.pi, g ![k₀, k₁, k₂]) ∧
    ∀ k₀ : ℝ, Continuous (fun k₁ : ℝ => ∫ k₂ in (-Real.pi)..Real.pi, g ![k₀, k₁, k₂]) := by
  have h3 : Continuous (fun p : (ℝ × ℝ) × ℝ => g ![p.1.1, p.1.2, p.2]) := hg.comp (continuous_pi fun j => by fin_cases j <;> simp [vec3_two] <;> fun_prop)
  have h1 : Continuous (fun p : ℝ × ℝ => ∫ k₂ in (-Real.pi)..Real.pi, g ![p.1, p.2, k₂]) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' h3 (-Real.pi) Real.pi
  exact ⟨intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' h1 (-Real.pi) Real.pi,
    fun k₀ => h1.comp (continuous_const.prodMk continuous_id)⟩

private lemma contAvg3D_sub {g₁ g₂ : (Fin 3 → ℝ) → ℂ} (hg₁ : Continuous g₁) (hg₂ : Continuous g₂) :
    contAvg3D g₁ - contAvg3D g₂ = contAvg3D (fun k => g₁ k - g₂ k) := by
  unfold contAvg3D; rw [← mul_sub]; congr 1; have ⟨hc₁0, hc₁1⟩ := contAvg3D_continuous_inner hg₁; have ⟨hc₂0, hc₂1⟩ := contAvg3D_continuous_inner hg₂
  rw [← intervalIntegral.integral_sub (hc₁0.intervalIntegrable _ _) (hc₂0.intervalIntegrable _ _)]; refine intervalIntegral.integral_congr (fun k₀ _ => ?_)
  rw [← intervalIntegral.integral_sub ((hc₁1 k₀).intervalIntegrable _ _) ((hc₂1 k₀).intervalIntegrable _ _)]
  refine intervalIntegral.integral_congr (fun k₁ _ => ?_)
  have hmk : Continuous (fun k₂ : ℝ => ![k₀, k₁, k₂]) := continuous_pi fun j => by fin_cases j <;> simp [vec3_two] <;> fun_prop
  exact (intervalIntegral.integral_sub (f := fun k₂ => g₁ ![k₀, k₁, k₂]) (g := fun k₂ => g₂ ![k₀, k₁, k₂])
    ((hg₁.comp hmk).intervalIntegrable _ _) ((hg₂.comp hmk).intervalIntegrable _ _)).symm

private lemma contAvg3D_const_mul (c : ℂ) (g : (Fin 3 → ℝ) → ℂ) : c * contAvg3D g = contAvg3D (fun k => c * g k) := by
  unfold contAvg3D; simp_rw [intervalIntegral.integral_const_mul]; ring

private lemma contAvg3D_finsetSum {ι : Type*} (s : Finset ι) {f : ι → (Fin 3 → ℝ) → ℂ} (hf : ∀ i ∈ s, Continuous (f i)) :
    ∑ i ∈ s, contAvg3D (f i) = contAvg3D (fun k => ∑ i ∈ s, f i k) := by
  unfold contAvg3D; rw [← Finset.mul_sum]; congr 1
  rw [← intervalIntegral.integral_finsetSum (fun i hi => (contAvg3D_continuous_inner (hf i hi)).1.intervalIntegrable _ _)]
  refine intervalIntegral.integral_congr (fun k₀ _ => ?_)
  rw [← intervalIntegral.integral_finsetSum (fun i hi => ((contAvg3D_continuous_inner (hf i hi)).2 k₀).intervalIntegrable _ _)]
  refine intervalIntegral.integral_congr (fun k₁ _ => ?_)
  have hmk : Continuous (fun k₂ : ℝ => ![k₀, k₁, k₂]) := continuous_pi fun j => by fin_cases j <;> simp [vec3_two] <;> fun_prop
  exact (intervalIntegral.integral_finsetSum (f := fun i k₂ => f i ![k₀, k₁, k₂])
    (fun i hi => ((hf i hi).comp hmk).intervalIntegrable _ _)).symm

/-- Exact infinite-lattice resolvent equation `(-Adj - z) G^∞_{0,·} = δ_0` for `0 < z.im`. -/
theorem freeGreen3D_resolvent_eq {z : ℂ} (hz : 0 < z.im) (w : Site3D) :
    -∑ s : Fin 6, freeGreen3D z (w + unitStep3D s) - z * freeGreen3D z w = if w = 0 then 1 else 0 := by
  simp_rw [freeGreen3D_fourier hz]
  have hdisp_ne : ∀ k : Fin 3 → ℝ, (disp3D k : ℂ) - z ≠ 0 := fun k h => by have := congrArg Complex.im h; simp at this; linarith
  have hcont_fn : ∀ x : Site3D, Continuous (fun k : Fin 3 → ℝ =>
      Complex.exp (Complex.I * ∑ j : Fin 3, (x j : ℂ) * (k j : ℂ)) * ((disp3D k : ℂ) - z)⁻¹) := fun x =>
    Continuous.mul (by fun_prop) (Continuous.inv₀
      ((Complex.continuous_ofReal.comp (by unfold disp3D; fun_prop)).sub continuous_const) hdisp_ne)
  have hc1 : Continuous (fun k : Fin 3 → ℝ => (-1 : ℂ) * ∑ s : Fin 6,
      Complex.exp (Complex.I * ∑ j : Fin 3, ((w + unitStep3D s) j : ℂ) * (k j : ℂ)) * ((disp3D k : ℂ) - z)⁻¹) :=
    Continuous.mul continuous_const (continuous_finsetSum _ fun s _ => hcont_fn (w + unitStep3D s))
  have hc2 : Continuous (fun k : Fin 3 → ℝ =>
      z * (Complex.exp (Complex.I * ∑ j : Fin 3, (w j : ℂ) * (k j : ℂ)) * ((disp3D k : ℂ) - z)⁻¹)) :=
    Continuous.mul continuous_const (hcont_fn w)
  rw [contAvg3D_finsetSum Finset.univ (fun s _ => hcont_fn (w + unitStep3D s)),
    show -contAvg3D (fun k => ∑ s : Fin 6, Complex.exp (Complex.I * ∑ j : Fin 3,
      ((w + unitStep3D s) j : ℂ) * (k j : ℂ)) * ((disp3D k : ℂ) - z)⁻¹) = (-1 : ℂ) * contAvg3D _ by ring,
    contAvg3D_const_mul, contAvg3D_const_mul, contAvg3D_sub hc1 hc2]
  have hpt : ∀ k : Fin 3 → ℝ, (-1 : ℂ) * (∑ s : Fin 6,
        Complex.exp (Complex.I * ∑ j : Fin 3, ((w + unitStep3D s) j : ℂ) * (k j : ℂ)) * ((disp3D k : ℂ) - z)⁻¹) -
      z * (Complex.exp (Complex.I * ∑ j : Fin 3, (w j : ℂ) * (k j : ℂ)) * ((disp3D k : ℂ) - z)⁻¹) =
      Complex.exp (Complex.I * ∑ j : Fin 3, (w j : ℂ) * (k j : ℂ)) := fun k => by
    have hsum : ∑ s : Fin 6, Complex.exp (Complex.I * ∑ j : Fin 3, ((w + unitStep3D s) j : ℂ) * (k j : ℂ)) =
        Complex.exp (Complex.I * ∑ j : Fin 3, (w j : ℂ) * (k j : ℂ)) * (-(disp3D k : ℂ)) := by
      simp_rw [show ∀ s : Fin 6,
        Complex.exp (Complex.I * ∑ j : Fin 3, ((w + unitStep3D s) j : ℂ) * (k j : ℂ)) =
          Complex.exp (Complex.I * ∑ j : Fin 3, (w j : ℂ) * (k j : ℂ)) *
            Complex.exp (Complex.I * ∑ j : Fin 3, (unitStep3D s j : ℂ) * (k j : ℂ)) from fun s => by
          rw [← Complex.exp_add]; congr 1; simp only [Pi.add_apply, Int.cast_add, add_mul, Finset.sum_add_distrib, mul_add], ← Finset.mul_sum]
      congr 1
      have hcos : ∀ θ : ℝ, Complex.exp (Complex.I * (θ : ℂ)) + Complex.exp (-(Complex.I * (θ : ℂ))) =
          2 * (Real.cos θ : ℂ) := fun θ => by
        rw [Complex.ofReal_cos, Complex.cos, show (θ : ℂ) * Complex.I = Complex.I * (θ : ℂ) by ring]; ring
      rw [show ∑ s : Fin 6, Complex.exp (Complex.I * ∑ j : Fin 3, (unitStep3D s j : ℂ) * (k j : ℂ)) =
        (Complex.exp (Complex.I * (k 0 : ℂ)) + Complex.exp (-(Complex.I * (k 0 : ℂ)))) +
        (Complex.exp (Complex.I * (k 1 : ℂ)) + Complex.exp (-(Complex.I * (k 1 : ℂ)))) +
        (Complex.exp (Complex.I * (k 2 : ℂ)) + Complex.exp (-(Complex.I * (k 2 : ℂ)))) by
        simp [Fin.sum_univ_six, Fin.sum_univ_three, unitStep3D]; ring]
      simp_rw [hcos]; simp only [disp3D, Fin.sum_univ_three]; push_cast; ring
    rw [← Finset.sum_mul, hsum]
    calc _ = Complex.exp (Complex.I * ∑ j : Fin 3, (w j : ℂ) * (k j : ℂ)) *
          (((disp3D k : ℂ) - z) * ((disp3D k : ℂ) - z)⁻¹) := by ring
      _ = _ := by rw [mul_inv_cancel₀ (hdisp_ne k), mul_one]
  simp_rw [hpt]; unfold contAvg3D
  simp_rw [show ∀ k₀ k₁ k₂ : ℝ, Complex.exp (Complex.I * ∑ j : Fin 3, (w j : ℂ) * (![k₀, k₁, k₂] j : ℂ)) =
      Complex.exp (Complex.I * (w 0 : ℂ) * (k₀ : ℂ)) * (Complex.exp (Complex.I * (w 1 : ℂ) * (k₁ : ℂ)) * Complex.exp (Complex.I * (w 2 : ℂ) * (k₂ : ℂ)))
    from fun k₀ k₁ k₂ => by
      rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; simp [Fin.sum_univ_three, vec3_two]; ring,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_mul_const, intervalIntegral_exp_I_int_mul]
  have hpi0 : (2 * Real.pi : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt two_pi_pos
  by_cases hw0 : w = 0
  · subst hw0; simp only [Pi.zero_apply, ↓reduceIte]; field_simp [hpi0]
  · rw [ite_eq_right (fun h => absurd h hw0)]
    have hne : w 0 ≠ 0 ∨ w 1 ≠ 0 ∨ w 2 ≠ 0 := by
      by_contra h; push Not at h; apply hw0; ext j; fin_cases j <;> simp [h]
    rcases hne with h0 | h1 | h2
    · simp [h0]
    · simp [h1]
    · simp [h2]

/-! ## Section 2: Torus DFT, Parseval, Grid Error & Interior-Band Patch Lower Bound -/

noncomputable def torusAngle1D (L : ℕ) (a : ZMod L) : ℝ := 2 * Real.pi * (a.val : ℝ) / (L : ℝ)
noncomputable def torusAngle (L : ℕ) (k : Torus3D L) : Fin 3 → ℝ := fun j => torusAngle1D L (k j)
def centeredRepZMod (L : ℕ) (a : ZMod L) : ℤ := if 2 * a.val ≤ L then (a.val : ℤ) else (a.val : ℤ) - (L : ℤ)
def torusCenteredRep (L : ℕ) (x : Torus3D L) : Site3D := fun j => centeredRepZMod L (x j)
noncomputable def torusFreqCoord (L : ℕ) (a : ZMod L) : ℝ := 2 * Real.pi * (centeredRepZMod L a : ℝ) / (L : ℝ)
noncomputable def torusFreqVec (L : ℕ) (ξ : Torus3D L) : Fin 3 → ℝ := fun j => torusFreqCoord L (ξ j)
noncomputable def torusFreqNormSq (L : ℕ) (ξ : Torus3D L) : ℝ := ∑ j : Fin 3, (torusFreqCoord L (ξ j)) ^ 2
noncomputable def torusFreqNorm (L : ℕ) (ξ : Torus3D L) : ℝ := Real.sqrt (torusFreqNormSq L ξ)
def torusLinfDist (L : ℕ) (x : Torus3D L) : ℕ := linfDist3D 0 (torusCenteredRep L x)
def torusL1Dist (L : ℕ) (x : Torus3D L) : ℕ := l1Dist3D 0 (torusCenteredRep L x)
def torusStep3D (L : ℕ) (s : Fin 6) : Torus3D L := fun j => ((unitStep3D s j : ℤ) : ZMod L)
def torusAdj3D (L : ℕ) : Matrix (Torus3D L) (Torus3D L) ℂ := fun x y => ∑ s : Fin 6, if y = x + torusStep3D L s then (1 : ℂ) else 0
noncomputable def torusDisp (L : ℕ) (k : Torus3D L) : ℝ := disp3D (torusAngle L k)
noncomputable def torusLapSymbol (L : ℕ) (ξ : Torus3D L) : ℝ := 6 + torusDisp L ξ
noncomputable def torusAvg (L : ℕ) [NeZero L] (f : Torus3D L → ℂ) : ℂ := ((L : ℂ) ^ 3)⁻¹ * ∑ k : Torus3D L, f k
noncomputable def torusRes (L : ℕ) (z : ℂ) (k : Torus3D L) : ℂ := ((torusDisp L k : ℂ) - z)⁻¹
noncomputable def torusMeanR (L : ℕ) [NeZero L] (z : ℂ) : ℂ := torusAvg L (torusRes L z)
noncomputable def zmodChar (L : ℕ) (a b : ZMod L) : ℂ := Complex.exp (Complex.I * ((2 * Real.pi * ((a.val * b.val : ℕ) : ℝ) / (L : ℝ) : ℝ) : ℂ))
noncomputable def torusChar (L : ℕ) (k x : Torus3D L) : ℂ := ∏ j : Fin 3, zmodChar L (k j) (x j)
noncomputable def torusDFT (L : ℕ) [NeZero L] (f : Torus3D L → ℂ) (ξ : Torus3D L) : ℂ := ∑ x : Torus3D L, torusChar L (-ξ) x * f x
noncomputable def torusFreeGreen3D (L : ℕ) [NeZero L] (z : ℂ) (x : Torus3D L) : ℂ := torusAvg L (fun k => torusChar L k x * torusRes L z k)
noncomputable def torusFreeGreenMat (L : ℕ) [NeZero L] (z : ℂ) : Matrix (Torus3D L) (Torus3D L) ℂ := fun x y => torusFreeGreen3D L z (x - y)

private lemma exp_two_pi_div_eq_of_zmodEq (L : ℕ) [NeZero L] {m n : ℤ} (h : (m : ZMod L) = (n : ZMod L)) :
    Complex.exp (Complex.I * ((2 * Real.pi * (m : ℝ) / (L : ℝ) : ℝ) : ℂ)) = Complex.exp (Complex.I * ((2 * Real.pi * (n : ℝ) / (L : ℝ) : ℝ) : ℂ)) := by
  have hL : (L : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne L)
  have hdvd : (L : ℤ) ∣ (m - n) := (ZMod.intCast_zmod_eq_zero_iff_dvd (m - n) L).mp (by push_cast; exact sub_eq_zero.mpr h); obtain ⟨q, hq⟩ := hdvd
  have hm : (m : ℂ) = (n : ℂ) + (L : ℂ) * (q : ℂ) := by exact_mod_cast (show m = n + (L : ℤ) * q by linarith)
  have harg : Complex.I * ((2 * Real.pi * (m : ℝ) / (L : ℝ) : ℝ) : ℂ) =
      Complex.I * ((2 * Real.pi * (n : ℝ) / (L : ℝ) : ℝ) : ℂ) + (q : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast; rw [hm]; field_simp [hL]
  rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

private lemma zmodChar_eq_int (L : ℕ) [NeZero L] (a b : ZMod L) {m : ℤ} (hm : (m : ZMod L) = a * b) :
    zmodChar L a b = Complex.exp (Complex.I * ((2 * Real.pi * (m : ℝ) / (L : ℝ) : ℝ) : ℂ)) := by
  unfold zmodChar
  have h1 : (((a.val * b.val : ℕ) : ℤ) : ZMod L) = (m : ZMod L) := by rw [hm]; simp
  simpa using exp_two_pi_div_eq_of_zmodEq L h1

private lemma zmodChar_zero_left (L : ℕ) (b : ZMod L) : zmodChar L 0 b = 1 := by simp [zmodChar]
private lemma zmodChar_zero_right (L : ℕ) (a : ZMod L) : zmodChar L a 0 = 1 := by simp [zmodChar]
private lemma zmodChar_comm (L : ℕ) (a b : ZMod L) : zmodChar L a b = zmodChar L b a := by simp [zmodChar, mul_comm]

private lemma zmodChar_add_right (L : ℕ) [NeZero L] (a b₁ b₂ : ZMod L) : zmodChar L a (b₁ + b₂) = zmodChar L a b₁ * zmodChar L a b₂ := by
  rw [zmodChar_eq_int L a (b₁ + b₂) (m := (a.val * b₁.val : ℕ) + (a.val * b₂.val : ℕ)) (by simp [mul_add])]
  unfold zmodChar; rw [← Complex.exp_add]; congr 1; push_cast; ring

private lemma zmodChar_add_left (L : ℕ) [NeZero L] (a₁ a₂ b : ZMod L) : zmodChar L (a₁ + a₂) b = zmodChar L a₁ b * zmodChar L a₂ b := by
  rw [zmodChar_comm L (a₁ + a₂) b, zmodChar_add_right, zmodChar_comm L b a₁, zmodChar_comm L b a₂]

private lemma zmodChar_neg_left (L : ℕ) [NeZero L] (a b : ZMod L) : zmodChar L (-a) b = star (zmodChar L a b) := by
  rw [zmodChar_eq_int L (-a) b (m := -((a.val * b.val : ℕ) : ℤ)) (by simp)]; unfold zmodChar; rw [RCLike.star_def, ← Complex.exp_conj]; congr 1
  simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]; push_cast; ring

private lemma zmodChar_sum_orthog (L : ℕ) [NeZero L] (a : ZMod L) : ∑ x : ZMod L, zmodChar L a x = if a = 0 then (L : ℂ) else 0 := by
  by_cases ha : a = 0
  · subst ha; simp [zmodChar_zero_left, ZMod.card]
  · rw [ite_eq_right (fun h => absurd h ha)]
    have hshift : ∑ x : ZMod L, zmodChar L a x = zmodChar L a 1 * ∑ x : ZMod L, zmodChar L a x := by
      rw [Finset.mul_sum]; refine (Equiv.sum_comp (Equiv.addRight (1 : ZMod L)) (fun x => zmodChar L a x)).symm.trans ?_
      exact Finset.sum_congr rfl (fun x _ => by simp [zmodChar_add_right, mul_comm])
    have hne1 : zmodChar L a 1 ≠ 1 := by
      rw [zmodChar_eq_int L a 1 (m := (a.val : ℤ)) (by simp), ne_eq, Complex.exp_eq_one_iff]
      rintro ⟨n, hn⟩
      have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (NeZero.pos L); have ha_pos : 0 < a.val := Nat.pos_of_ne_zero (fun h => ha ((ZMod.val_eq_zero a).mp h))
      have him := congrArg Complex.im hn
      simp only [Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, one_mul, add_zero, mul_zero, Complex.intCast_re, Complex.intCast_im,
        Complex.re_ofNat, Complex.im_ofNat] at him
      have hdiv : (a.val : ℝ) / (L : ℝ) = (n : ℝ) := by
        have h1 : 2 * Real.pi * ((a.val : ℝ) / (L : ℝ)) = 2 * Real.pi * (n : ℝ) := by
          have h2 : (2 * Real.pi * (a.val : ℝ)) / (L : ℝ) = (n : ℝ) * (2 * Real.pi) := by simpa using him
          rw [mul_div_assoc] at h2; linarith
        exact mul_left_cancel₀ (ne_of_gt two_pi_pos) h1
      have h0 : (0 : ℤ) < n := by exact_mod_cast (show (0 : ℝ) < (n : ℝ) by
        rw [← hdiv]; exact div_pos (Nat.cast_pos.mpr ha_pos) hLpos)
      have h1 : n < (1 : ℤ) := by exact_mod_cast (show (n : ℝ) < 1 by
        rw [← hdiv, div_lt_one hLpos]; exact_mod_cast ZMod.val_lt a)
      omega
    have hzero : (1 - zmodChar L a 1) * ∑ x : ZMod L, zmodChar L a x = 0 := by rw [sub_mul, one_mul, ← hshift, sub_self]
    exact (mul_eq_zero.mp hzero).resolve_left (sub_ne_zero.mpr hne1.symm)

lemma torusChar_add_left (L : ℕ) [NeZero L] (k₁ k₂ x : Torus3D L) : torusChar L (k₁ + k₂) x = torusChar L k₁ x * torusChar L k₂ x := by
  simp [torusChar, zmodChar_add_left, Finset.prod_mul_distrib]
lemma torusChar_add_right (L : ℕ) [NeZero L] (k x₁ x₂ : Torus3D L) : torusChar L k (x₁ + x₂) = torusChar L k x₁ * torusChar L k x₂ := by
  simp [torusChar, zmodChar_add_right, Finset.prod_mul_distrib]
lemma torusChar_neg_left (L : ℕ) [NeZero L] (k x : Torus3D L) : torusChar L (-k) x = star (torusChar L k x) := by simp [torusChar, zmodChar_neg_left]
lemma torusChar_zero_left (L : ℕ) (x : Torus3D L) : torusChar L 0 x = 1 := by simp [torusChar, zmodChar_zero_left]
lemma torusChar_zero_right (L : ℕ) (k : Torus3D L) : torusChar L k 0 = 1 := by simp [torusChar, zmodChar_zero_right]
lemma torusChar_comm (L : ℕ) (k x : Torus3D L) : torusChar L k x = torusChar L x k := by simp [torusChar, zmodChar_comm]
lemma norm_torusChar (L : ℕ) (k x : Torus3D L) : ‖torusChar L k x‖ = 1 := by
  simp only [torusChar, norm_prod]; exact Finset.prod_eq_one (fun j _ => norm_exp_I_mul_ofReal _)

lemma torusChar_sum_orthog (L : ℕ) [NeZero L] (k : Torus3D L) : ∑ x : Torus3D L, torusChar L k x = if k = 0 then (L : ℂ) ^ 3 else 0 := by
  unfold torusChar; rw [(Fintype.prod_sum (fun (j : Fin 3) (a : ZMod L) => zmodChar L (k j) a)).symm]; simp_rw [zmodChar_sum_orthog]
  by_cases hk : k = 0
  · subst hk; simp
  · rw [ite_eq_right (fun h => absurd h hk)]
    obtain ⟨j, hj⟩ : ∃ j : Fin 3, k j ≠ 0 := by by_contra h; push Not at h; exact hk (funext h)
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj])

private lemma torusDFT_inner_eq (L : ℕ) [NeZero L] (f g : Torus3D L → ℂ) :
    ((L : ℂ) ^ 3) * (∑ x : Torus3D L, star (f x) * g x) = ∑ ξ : Torus3D L, star (torusDFT L f ξ) * torusDFT L g ξ := by
  symm
  have hexp : ∀ ξ : Torus3D L, star (torusDFT L f ξ) * torusDFT L g ξ =
      ∑ x : Torus3D L, ∑ y : Torus3D L, (star (f x) * g y) * torusChar L ξ (x - y) := fun ξ => by
    simp only [torusDFT, star_sum, star_mul', Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun y _ => ?_))
    have hch : star (torusChar L (-ξ) x) * torusChar L (-ξ) y = torusChar L ξ (x - y) := by
      rw [← torusChar_neg_left, neg_neg, sub_eq_add_neg, torusChar_add_right]
      congr 1; rw [torusChar_neg_left, torusChar_comm L ξ (-y), torusChar_neg_left, torusChar_comm L y ξ]
    calc star (torusChar L (-ξ) x) * star (f x) * (torusChar L (-ξ) y * g y)
        = (star (f x) * g y) * (star (torusChar L (-ξ) x) * torusChar L (-ξ) y) := by ring
      _ = _ := by rw [hch]
  simp_rw [hexp]; rw [Finset.sum_comm]
  have hmid : ∀ x : Torus3D L, ∑ ξ : Torus3D L, ∑ y : Torus3D L, (star (f x) * g y) * torusChar L ξ (x - y) =
      ((L : ℂ) ^ 3) * (star (f x) * g x) := fun x => by
    rw [Finset.sum_comm]
    have hinner : ∀ y : Torus3D L, ∑ ξ : Torus3D L, (star (f x) * g y) * torusChar L ξ (x - y) =
        (star (f x) * g y) * if x - y = 0 then (L : ℂ) ^ 3 else 0 := fun y => by
      rw [← Finset.mul_sum]; congr 1; simp_rw [torusChar_comm L _ (x - y)]; exact torusChar_sum_orthog L (x - y)
    simp_rw [hinner]; rw [Finset.sum_eq_single x]
    · simp [mul_comm]
    · intro y _ hyx; simp [sub_eq_zero.not.mpr (Ne.symm hyx)]
    · intro hx; exact absurd (Finset.mem_univ x) hx
  simp_rw [hmid, Finset.mul_sum]

/-- Exact Parseval identity for `torusDFT`. -/
theorem torusDFT_parseval (L : ℕ) [NeZero L] (f : Torus3D L → ℂ) : ∑ ξ : Torus3D L, ‖torusDFT L f ξ‖ ^ 2 = (L : ℝ) ^ 3 * ∑ x : Torus3D L, ‖f x‖ ^ 2 := by
  have hnorm : ∀ w : ℂ, (‖w‖ : ℂ) ^ 2 = star w * w := fun w => by
    rw [← Complex.ofReal_pow, RCLike.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hC : ((∑ ξ : Torus3D L, ‖torusDFT L f ξ‖ ^ 2 : ℝ) : ℂ) =
      ((L : ℂ) ^ 3) * ((∑ x : Torus3D L, ‖f x‖ ^ 2 : ℝ) : ℂ) := by
    push_cast; simp_rw [hnorm]; exact (torusDFT_inner_eq L f f).symm
  exact_mod_cast hC

/-- Convolution theorem for a translation-invariant (circulant) matrix `M x y = m (x - y)`. -/
theorem torusDFT_circulant_mulVec (L : ℕ) [NeZero L] (m f : Torus3D L → ℂ) (ξ : Torus3D L) :
    torusDFT L ((Matrix.of fun x y => m (x - y)) *ᵥ f) ξ = torusDFT L m ξ * torusDFT L f ξ := by
  simp only [torusDFT, Matrix.mulVec, dotProduct, Matrix.of_apply, Finset.mul_sum, Finset.sum_mul]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun y _ => ?_)
  refine (Equiv.sum_comp (Equiv.addRight y)
    (fun x => torusChar L (-ξ) x * (m (x - y) * f y))).symm.trans ?_
  refine Finset.sum_congr rfl (fun d _ => ?_); change torusChar L (-ξ) (d + y) * (m (d + y - y) * f y) = _; rw [add_sub_cancel_right, torusChar_add_right]; ring

/-- Plancherel quadratic form for a circulant matrix `M x y = m (x - y)`. -/
theorem torusCirculant_quadForm (L : ℕ) [NeZero L] (m f : Torus3D L → ℂ) :
    ((L : ℂ) ^ 3) * (∑ x : Torus3D L, star (f x) * ((Matrix.of fun a b => m (a - b)) *ᵥ f) x) =
      ∑ ξ : Torus3D L, torusDFT L m ξ * ((‖torusDFT L f ξ‖ ^ 2 : ℝ) : ℂ) := by
  rw [torusDFT_inner_eq]; refine Finset.sum_congr rfl (fun ξ _ => ?_); rw [torusDFT_circulant_mulVec]
  have hnorm : star (torusDFT L f ξ) * torusDFT L f ξ = ((‖torusDFT L f ξ‖ ^ 2 : ℝ) : ℂ) := by
    rw [RCLike.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  calc star (torusDFT L f ξ) * (torusDFT L m ξ * torusDFT L f ξ)
      = torusDFT L m ξ * (star (torusDFT L f ξ) * torusDFT L f ξ) := by ring
    _ = _ := by rw [hnorm]

/-- Exact `ℓ²` operator-norm bound for circulant matrices via `sup_ξ ‖m̂(ξ)‖`. -/
theorem torusCirculant_l2_norm_le (L : ℕ) [NeZero L] (m f : Torus3D L → ℂ) {B : ℝ} (hm : ∀ ξ : Torus3D L, ‖torusDFT L m ξ‖ ≤ B) :
    ∑ x : Torus3D L, ‖((Matrix.of fun a b => m (a - b)) *ᵥ f) x‖ ^ 2 ≤ B ^ 2 * ∑ x : Torus3D L, ‖f x‖ ^ 2 := by
  have hL3 : (0 : ℝ) < (L : ℝ) ^ 3 := pow_pos (Nat.cast_pos.mpr (NeZero.pos L)) 3
  have hle : ∑ ξ : Torus3D L, ‖torusDFT L ((Matrix.of fun a b => m (a - b)) *ᵥ f) ξ‖ ^ 2 ≤
      B ^ 2 * ∑ ξ : Torus3D L, ‖torusDFT L f ξ‖ ^ 2 := by
    rw [Finset.mul_sum]; refine Finset.sum_le_sum (fun ξ _ => ?_); rw [torusDFT_circulant_mulVec, norm_mul, mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hm ξ) 2) (sq_nonneg _)
  rw [torusDFT_parseval, torusDFT_parseval] at hle; nlinarith

/-- Inverse DFT: `torusDFT L (fun x => torusAvg L (fun k => torusChar L k x * g k)) ξ = g ξ`. -/
theorem torusDFT_inv (L : ℕ) [NeZero L] (g : Torus3D L → ℂ) (ξ : Torus3D L) : torusDFT L (fun x => torusAvg L (fun k => torusChar L k x * g k)) ξ = g ξ := by
  have hL3 : (L : ℂ) ^ 3 ≠ 0 := pow_ne_zero 3 (Nat.cast_ne_zero.mpr (NeZero.ne L)); simp only [torusDFT, torusAvg, Finset.mul_sum]; rw [Finset.sum_comm]
  simp_rw [show ∀ k : Torus3D L,
      ∑ x : Torus3D L, torusChar L (-ξ) x * (((L : ℂ) ^ 3)⁻¹ * (torusChar L k x * g k)) =
        (((L : ℂ) ^ 3)⁻¹ * g k) * ∑ x : Torus3D L, torusChar L (k - ξ) x from fun k => by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun x _ => by rw [sub_eq_add_neg, torusChar_add_left]; ring),
    torusChar_sum_orthog]
  rw [Finset.sum_eq_single ξ]
  · simp only [sub_self, ↓reduceIte]
    rw [mul_comm (((L : ℂ) ^ 3)⁻¹) (g ξ), mul_assoc, inv_mul_cancel₀ hL3, mul_one]
  · intro k _ hk; simp [sub_eq_zero.not.mpr hk]
  · intro hξ; exact absurd (Finset.mem_univ ξ) hξ

/-- Discrete Fourier convolution theorem for entrywise products. -/
theorem torusDFT_entrywise_mul (L : ℕ) [NeZero L] (u v : Torus3D L → ℂ) (ξ : Torus3D L) :
    torusDFT L (fun x => u x * v x) ξ = torusAvg L (fun k => torusDFT L u k * torusDFT L v (ξ - k)) := by
  have hL3 : (L : ℂ) ^ 3 ≠ 0 := pow_ne_zero 3 (Nat.cast_ne_zero.mpr (NeZero.ne L))
  symm
  have hterm : ∀ k : Torus3D L, torusDFT L u k * torusDFT L v (ξ - k) =
      ∑ x : Torus3D L, ∑ y : Torus3D L, (torusChar L (-ξ) y * u x * v y) * torusChar L k (y - x) := fun k => by
    simp only [torusDFT, Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun y _ => ?_))
    have hch : torusChar L (-k) x * torusChar L (-(ξ - k)) y = torusChar L (-ξ) y * torusChar L k (y - x) := by
      rw [show -(ξ - k) = -ξ + k by abel, torusChar_add_left, sub_eq_add_neg, torusChar_add_right]
      have hkx : torusChar L (-k) x = torusChar L k (-x) := by rw [torusChar_neg_left, torusChar_comm, ← torusChar_neg_left, torusChar_comm]
      rw [hkx]; ring
    calc torusChar L (-k) x * u x * (torusChar L (-(ξ - k)) y * v y)
        = (u x * v y) * (torusChar L (-k) x * torusChar L (-(ξ - k)) y) := by ring
      _ = (torusChar L (-ξ) y * u x * v y) * torusChar L k (y - x) := by rw [hch]; ring
  unfold torusAvg; simp_rw [hterm]; rw [Finset.sum_comm, Finset.mul_sum]; refine Finset.sum_congr rfl (fun x _ => ?_); rw [Finset.sum_comm]
  have hinner : ∀ y : Torus3D L, ∑ k : Torus3D L, (torusChar L (-ξ) y * u x * v y) * torusChar L k (y - x) =
      (torusChar L (-ξ) y * u x * v y) * if y - x = 0 then (L : ℂ) ^ 3 else 0 := fun y => by
    rw [← Finset.mul_sum]; congr 1; simp_rw [torusChar_comm L _ (y - x)]; exact torusChar_sum_orthog L (y - x)
  simp_rw [hinner]; rw [Finset.sum_eq_single x]
  · simp only [sub_self, ↓reduceIte]
    calc ((L : ℂ) ^ 3)⁻¹ * (torusChar L (-ξ) x * u x * v x * (L : ℂ) ^ 3)
        = (torusChar L (-ξ) x * (u x * v x)) * (((L : ℂ) ^ 3)⁻¹ * (L : ℂ) ^ 3) := by ring
      _ = torusChar L (-ξ) x * (u x * v x) := by rw [inv_mul_cancel₀ hL3, mul_one]
  · intro y _ hyx; simp [sub_eq_zero.not.mpr hyx]
  · intro hx; exact absurd (Finset.mem_univ x) hx

lemma torusDFT_freeGreen3D (L : ℕ) [NeZero L] (z : ℂ) (ξ : Torus3D L) : torusDFT L (torusFreeGreen3D L z) ξ = torusRes L z ξ := torusDFT_inv L (torusRes L z) ξ

/-- Exact matrix inverse: `(-torusAdj3D L - z • 1) * torusFreeGreenMat L z = 1`. -/
theorem torusFreeGreenMat_mul_left (L : ℕ) [NeZero L] {z : ℂ} (hz : ∀ k : Torus3D L, (torusDisp L k : ℂ) - z ≠ 0) :
    (-torusAdj3D L - z • (1 : Matrix (Torus3D L) (Torus3D L) ℂ)) * torusFreeGreenMat L z = 1 := by
  ext x y
  simp only [Matrix.mul_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply,
    Matrix.one_apply, smul_eq_mul, torusAdj3D, torusFreeGreenMat, sub_mul, Finset.sum_sub_distrib]
  have h1 : ∑ a : Torus3D L, -(∑ s : Fin 6, if a = x + torusStep3D L s then (1 : ℂ) else 0) *
      torusFreeGreen3D L z (a - y) = -∑ s : Fin 6, torusFreeGreen3D L z ((x - y) + torusStep3D L s) := by
    simp_rw [neg_mul, Finset.sum_neg_distrib, Finset.sum_mul]; congr 1; rw [Finset.sum_comm]; refine Finset.sum_congr rfl (fun s _ => ?_)
    rw [Finset.sum_eq_single (x + torusStep3D L s)]
    · simp [add_sub_right_comm]
    · intro a _ ha; simp [ha]
    · intro hx; exact absurd (Finset.mem_univ _) hx
  have h2 : ∑ a : Torus3D L, z * (if x = a then 1 else 0) * torusFreeGreen3D L z (a - y) =
      z * torusFreeGreen3D L z (x - y) := by
    rw [Finset.sum_eq_single x]; · simp
    · intro a _ ha; simp [Ne.symm ha]
    · intro hx; exact absurd (Finset.mem_univ x) hx
  rw [h1, h2]; simp only [torusFreeGreen3D, torusAvg]
  have hpull :
      -(∑ s : Fin 6, ∑ k : Torus3D L, torusChar L k (x - y + torusStep3D L s) * torusRes L z k) - z * ∑ k : Torus3D L, torusChar L k (x - y) * torusRes L z k =
      ∑ k : Torus3D L, torusChar L k (x - y) := by
    rw [Finset.sum_comm, Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl (fun k _ => ?_)
    have hstep : ∑ s : Fin 6, torusChar L k (x - y + torusStep3D L s) =
        torusChar L k (x - y) * (-(torusDisp L k : ℂ)) := by
      simp_rw [torusChar_add_right, ← Finset.mul_sum]; congr 1
      have hcos : ∀ a : ZMod L, zmodChar L a 1 + zmodChar L a (-1) = 2 * (Real.cos (torusAngle1D L a) : ℂ) := fun a => by
        rw [zmodChar_eq_int L a 1 (m := (a.val : ℤ)) (by simp), zmodChar_eq_int L a (-1) (m := -(a.val : ℤ)) (by simp), Complex.ofReal_cos, Complex.cos]
        simp only [torusAngle1D, Int.cast_neg, Int.cast_natCast, mul_neg, neg_div]; set θ : ℝ := 2 * Real.pi * (a.val : ℝ) / (L : ℝ)
        rw [show Complex.I * ((-θ : ℝ) : ℂ) = -(θ : ℂ) * Complex.I by push_cast; ring, show Complex.I * (θ : ℂ) = (θ : ℂ) * Complex.I by ring]; ring
      rw [show ∑ s : Fin 6, torusChar L k (torusStep3D L s) =
        (zmodChar L (k 0) 1 + zmodChar L (k 0) (-1)) + (zmodChar L (k 1) 1 + zmodChar L (k 1) (-1)) +
        (zmodChar L (k 2) 1 + zmodChar L (k 2) (-1)) by
        simp [Fin.sum_univ_six, torusChar, Fin.prod_univ_three, torusStep3D, unitStep3D, zmodChar_zero_right]; ring]
      simp_rw [hcos]; simp only [torusDisp, disp3D, torusAngle, Fin.sum_univ_three]; push_cast; ring
    rw [← Finset.sum_mul, hstep, torusRes]
    calc _ = torusChar L k (x - y) * (((torusDisp L k : ℂ) - z) * ((torusDisp L k : ℂ) - z)⁻¹) := by ring
      _ = _ := by rw [mul_inv_cancel₀ (hz k), mul_one]
  rw [show -∑ s : Fin 6, ((L : ℂ) ^ 3)⁻¹ * ∑ k : Torus3D L,
        torusChar L k (x - y + torusStep3D L s) * torusRes L z k -
      z * (((L : ℂ) ^ 3)⁻¹ * ∑ k : Torus3D L, torusChar L k (x - y) * torusRes L z k) =
      ((L : ℂ) ^ 3)⁻¹ * (-(∑ s : Fin 6, ∑ k : Torus3D L,
          torusChar L k (x - y + torusStep3D L s) * torusRes L z k) -
        z * ∑ k : Torus3D L, torusChar L k (x - y) * torusRes L z k) by rw [← Finset.mul_sum]; ring,
    hpull]
  simp_rw [torusChar_comm L _ (x - y)]; rw [torusChar_sum_orthog]; have hL3 : (L : ℂ) ^ 3 ≠ 0 := pow_ne_zero 3 (Nat.cast_ne_zero.mpr (NeZero.ne L))
  by_cases hxy : x = y
  · subst hxy; simp [hL3]
  · simp [sub_eq_zero.not.mpr hxy, hxy]

/-! ### Centered Representatives & Torus Laplacian Symbol Bounds -/

lemma centeredRepZMod_cast (L : ℕ) [NeZero L] (a : ZMod L) : ((centeredRepZMod L a : ℤ) : ZMod L) = a := by unfold centeredRepZMod; split_ifs <;> simp

lemma centeredRepZMod_abs_le (L : ℕ) [NeZero L] (a : ZMod L) : |(centeredRepZMod L a : ℝ)| ≤ (L : ℝ) / 2 := by
  unfold centeredRepZMod
  have hlt : (a.val : ℝ) < (L : ℝ) := by exact_mod_cast ZMod.val_lt a
  split_ifs with h
  · rw [Int.cast_natCast, abs_of_nonneg (by positivity)]
    have h2 : 2 * (a.val : ℝ) ≤ (L : ℝ) := by exact_mod_cast h
    linarith
  · push Not at h
    have h1 : (L : ℝ) < 2 * (a.val : ℝ) := by exact_mod_cast h
    rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast, abs_of_neg (by linarith)]; linarith

lemma centeredRepZMod_eq_zero_iff (L : ℕ) [NeZero L] (a : ZMod L) : centeredRepZMod L a = 0 ↔ a = 0 :=
  ⟨fun h => by rw [← centeredRepZMod_cast L a, h, Int.cast_zero], fun h => by subst h; simp [centeredRepZMod]⟩

lemma torusFreqCoord_abs_le_pi (L : ℕ) [NeZero L] (a : ZMod L) : |torusFreqCoord L a| ≤ Real.pi := by
  unfold torusFreqCoord; have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (NeZero.pos L)
  rw [abs_div, abs_mul, abs_of_pos two_pi_pos, abs_of_pos hLpos, div_le_iff₀ hLpos]; nlinarith [centeredRepZMod_abs_le L a, Real.pi_pos]

lemma cos_torusFreqCoord_eq (L : ℕ) [NeZero L] (a : ZMod L) : Real.cos (torusFreqCoord L a) = Real.cos (torusAngle1D L a) := by
  unfold torusFreqCoord torusAngle1D centeredRepZMod; have hL : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne L)
  split_ifs
  · simp
  · push_cast
    rw [show 2 * Real.pi * ((a.val : ℝ) - (L : ℝ)) / (L : ℝ) = 2 * Real.pi * (a.val : ℝ) / (L : ℝ) - 2 * Real.pi by field_simp [hL], Real.cos_sub_two_pi]

lemma torusLapSymbol_eq_sin_sq (L : ℕ) [NeZero L] (ξ : Torus3D L) : torusLapSymbol L ξ = 4 * ∑ j : Fin 3, (Real.sin (torusFreqCoord L (ξ j) / 2)) ^ 2 := by
  unfold torusLapSymbol torusDisp disp3D torusAngle
  have hcos : ∀ j : Fin 3, 1 - Real.cos (torusAngle1D L (ξ j)) =
      2 * (Real.sin (torusFreqCoord L (ξ j) / 2)) ^ 2 := fun j => by
    rw [← cos_torusFreqCoord_eq L (ξ j)]; have h2 := Real.cos_two_mul' (torusFreqCoord L (ξ j) / 2)
    rw [show 2 * (torusFreqCoord L (ξ j) / 2) = torusFreqCoord L (ξ j) by ring] at h2; nlinarith [Real.sin_sq_add_cos_sq (torusFreqCoord L (ξ j) / 2)]
  rw [show (6 : ℝ) + -2 * ∑ j : Fin 3, Real.cos (torusAngle1D L (ξ j)) =
    2 * ∑ j : Fin 3, (1 - Real.cos (torusAngle1D L (ξ j))) by simp [Fin.sum_univ_three]; ring]
  simp_rw [hcos, ← Finset.mul_sum]; ring

lemma torusLapSymbol_bounds (L : ℕ) [NeZero L] (ξ : Torus3D L) :
    (4 / Real.pi ^ 2) * torusFreqNormSq L ξ ≤ torusLapSymbol L ξ ∧ torusLapSymbol L ξ ≤ torusFreqNormSq L ξ := by
  rw [torusLapSymbol_eq_sin_sq, torusFreqNormSq]
  constructor
  · rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum (fun j _ => ?_)
    let x := torusFreqCoord L (ξ j) / 2
    have habs : |x| ≤ Real.pi / 2 := by simp only [x, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith [torusFreqCoord_abs_le_pi L (ξ j)]
    have hjord : (2 / Real.pi) * |x| ≤ |Real.sin x| := by
      have h1 := Real.mul_le_sin (abs_nonneg x) habs
      have hsin_eq : Real.sin |x| = |Real.sin x| := by
        by_cases hx : 0 ≤ x
        · rw [abs_of_nonneg hx, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hx (by linarith [abs_le.mp habs, Real.pi_pos]))]
        · push Not at hx
          have hnn : 0 ≤ Real.sin (-x) := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [abs_le.mp habs, Real.pi_pos]); rw [Real.sin_neg] at hnn
          rw [abs_of_neg hx, Real.sin_neg, abs_of_nonpos (by linarith)]
      linarith
    have hsq := pow_le_pow_left₀ (mul_nonneg (by positivity) (abs_nonneg x)) hjord 2; rw [mul_pow, sq_abs, sq_abs, div_pow] at hsq
    simp only [x] at hsq; nlinarith [sq_nonneg (torusFreqCoord L (ξ j)), Real.pi_pos]
  · rw [Finset.mul_sum]
    refine Finset.sum_le_sum (fun j _ => ?_); have hsq := pow_le_pow_left₀ (abs_nonneg _) (Real.abs_sin_le_abs (x := torusFreqCoord L (ξ j) / 2)) 2
    rw [sq_abs, sq_abs] at hsq; nlinarith

lemma torusFreqNormSq_pos_of_ne_zero (L : ℕ) [NeZero L] {ξ : Torus3D L} (hξ : ξ ≠ 0) : 0 < torusFreqNormSq L ξ := by
  obtain ⟨j, hj⟩ : ∃ j : Fin 3, ξ j ≠ 0 := by by_contra h; push Not at h; exact hξ (funext h)
  have hcoord : torusFreqCoord L (ξ j) ≠ 0 := div_ne_zero
    (mul_ne_zero (ne_of_gt two_pi_pos) (Int.cast_ne_zero.mpr (mt (centeredRepZMod_eq_zero_iff L (ξ j)).mp hj)))
    (Nat.cast_ne_zero.mpr (NeZero.ne L))
  exact lt_of_lt_of_le (sq_pos_of_ne_zero hcoord)
    (Finset.single_le_sum (f := fun i : Fin 3 => (torusFreqCoord L (ξ i)) ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ j))

/-! ### 1D and 3D Lipschitz Grid Error Bounds -/

private lemma riemann_sum_1D_error (L : ℕ) [NeZero L] {g : ℝ → ℂ} {M : ℝ} (hM : 0 ≤ M)
    (hper : Function.Periodic g (2 * Real.pi)) (hlip : ∀ x y : ℝ, ‖g x - g y‖ ≤ M * |x - y|) :
    ‖((L : ℂ)⁻¹ * ∑ a : ZMod L, g (torusAngle1D L a)) - (2 * Real.pi : ℂ)⁻¹ * ∫ θ in (-Real.pi)..Real.pi, g θ‖ ≤ (2 * Real.pi / (L : ℝ)) * M := by
  have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (NeZero.pos L)
  have hcont : Continuous g := Metric.continuous_iff.mpr fun x ε hε =>
    ⟨ε / (M + 1), div_pos hε (by linarith), fun y hy => by
      rw [dist_eq_norm] at hy ⊢
      have hy' : |y - x| < ε / (M + 1) := by simpa [Real.norm_eq_abs] using hy
      calc ‖g y - g x‖ ≤ M * |y - x| := hlip y x
        _ < (M + 1) * (ε / (M + 1)) := by nlinarith [abs_nonneg (y - x), div_pos hε (by linarith : 0 < M + 1)]
        _ = ε := mul_div_cancel₀ ε (by linarith)⟩
  rw [show ∫ θ in (-Real.pi)..Real.pi, g θ = ∫ θ in (0 : ℝ)..(2 * Real.pi), g θ by
    have h := hper.intervalIntegral_add_eq (-Real.pi) 0; rwa [show (-Real.pi : ℝ) + 2 * Real.pi = Real.pi by ring, zero_add] at h]
  let pt : ℕ → ℝ := fun n => 2 * Real.pi * (n : ℝ) / (L : ℝ)
  have hsum_int : ∫ θ in (0 : ℝ)..(2 * Real.pi), g θ = ∑ n ∈ Finset.range L, ∫ θ in pt n..pt (n + 1), g θ := by
    have h := intervalIntegral.sum_integral_adjacent_intervals (a := pt) (n := L) (f := g) (μ := volume)
      (fun k _ => hcont.intervalIntegrable _ _)
    have hpt0 : pt 0 = 0 := by simp [pt]
    have hptL : pt L = 2 * Real.pi := by simp only [pt]; field_simp [ne_of_gt hLpos]
    rw [hpt0, hptL] at h; exact h.symm
  have hsum_zmod : ∑ a : ZMod L, g (torusAngle1D L a) = ∑ n ∈ Finset.range L, g (pt n) := by
    let e : Fin L ≃ ZMod L :=
      ⟨fun i => (i.val : ZMod L), fun a => ⟨a.val, ZMod.val_lt a⟩, fun i => Fin.ext (ZMod.val_natCast_of_lt i.isLt), fun a => ZMod.natCast_zmod_val a⟩
    rw [← Fintype.sum_equiv e (fun i : Fin L => g (pt i.val)) (fun a : ZMod L => g (torusAngle1D L a))
      (fun i => by simp only [torusAngle1D, pt, e, Equiv.coe_fn_mk, ZMod.val_natCast_of_lt i.isLt]),
      Fin.sum_univ_eq_sum_range (fun n => g (pt n)) L]
  rw [hsum_int, hsum_zmod]
  have hdiff : (L : ℂ)⁻¹ * ∑ n ∈ Finset.range L, g (pt n) -
        (2 * Real.pi : ℂ)⁻¹ * ∑ n ∈ Finset.range L, ∫ θ in pt n..pt (n + 1), g θ =
      (2 * Real.pi : ℂ)⁻¹ * ∑ n ∈ Finset.range L, ∫ θ in pt n..pt (n + 1), (g (pt n) - g θ) := by
    have hpi0 : (2 * Real.pi : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt two_pi_pos
    have hL0 : (L : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne L)
    have hterm : ∀ n ∈ Finset.range L,
        ((2 * Real.pi / (L : ℝ) : ℝ) : ℂ) * g (pt n) - ∫ θ in pt n..pt (n + 1), g θ = ∫ θ in pt n..pt (n + 1), (g (pt n) - g θ) := fun n _ => by
      rw [intervalIntegral.integral_sub intervalIntegrable_const (hcont.intervalIntegrable _ _),
        intervalIntegral.integral_const, Complex.real_smul,
        show pt (n + 1) - pt n = 2 * Real.pi / (L : ℝ) by
          simp only [pt, Nat.cast_add, Nat.cast_one]; field_simp [ne_of_gt hLpos]; ring]
    rw [← Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, mul_sub, ← Finset.mul_sum, ← mul_assoc]; congr 1; push_cast; field_simp [hpi0, hL0]
  rw [hdiff, norm_mul, norm_inv, show (2 * Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl, Complex.norm_of_nonneg (le_of_lt two_pi_pos)]
  have hsum_bd : ‖∑ n ∈ Finset.range L, ∫ θ in pt n..pt (n + 1), (g (pt n) - g θ)‖ ≤
      (L : ℝ) * (M * (2 * Real.pi / (L : ℝ)) * (2 * Real.pi / (L : ℝ))) := by
    refine (norm_sum_le _ _).trans ?_
    calc ∑ n ∈ Finset.range L, ‖∫ θ in pt n..pt (n + 1), (g (pt n) - g θ)‖
        ≤ ∑ _n ∈ Finset.range L, (M * (2 * Real.pi / (L : ℝ))) * (2 * Real.pi / (L : ℝ)) :=
          Finset.sum_le_sum fun n _ => by
            have hlen : pt (n + 1) - pt n = 2 * Real.pi / (L : ℝ) := by simp only [pt, Nat.cast_add, Nat.cast_one]; field_simp [ne_of_gt hLpos]; ring
            have hle : pt n ≤ pt (n + 1) := by linarith [div_pos two_pi_pos hLpos]
            have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := pt n) (b := pt (n + 1))
              (f := fun θ => g (pt n) - g θ) (C := M * (2 * Real.pi / (L : ℝ))) (fun θ hθ => by
                rw [Set.uIoc_of_le hle] at hθ
                exact (hlip (pt n) θ).trans (mul_le_mul_of_nonneg_left
                  (by rw [abs_sub_comm, abs_of_pos (sub_pos.mpr hθ.1)]; linarith [hθ.2]) hM))
            rw [hlen, abs_of_pos (div_pos two_pi_pos hLpos)] at h1; exact h1
      _ = (L : ℝ) * (M * (2 * Real.pi / (L : ℝ)) * (2 * Real.pi / (L : ℝ))) := by simp [Finset.sum_const, nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_left hsum_bd (inv_nonneg.mpr (le_of_lt two_pi_pos))).trans_eq
    (by field_simp [ne_of_gt two_pi_pos, ne_of_gt hLpos])

private noncomputable def avg1D (g : ℝ → ℂ) : ℂ := (2 * Real.pi : ℂ)⁻¹ * ∫ θ in (-Real.pi)..Real.pi, g θ

private noncomputable def sum1D (L : ℕ) [NeZero L] (g : ℝ → ℂ) : ℂ := (L : ℂ)⁻¹ * ∑ a : ZMod L, g (torusAngle1D L a)

private lemma norm_sum1D_le (L : ℕ) [NeZero L] (g : ℝ → ℂ) {B : ℝ} (hB : ∀ a : ZMod L, ‖g (torusAngle1D L a)‖ ≤ B) : ‖sum1D L g‖ ≤ B := by
  have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (NeZero.pos L); simp only [sum1D, norm_mul, norm_inv, Complex.norm_natCast]
  have h1 : ‖∑ a : ZMod L, g (torusAngle1D L a)‖ ≤ (L : ℝ) * B :=
    (norm_sum_le _ _).trans ((Finset.sum_le_sum fun a _ => hB a).trans_eq
      (by simp [Finset.sum_const, ZMod.card, nsmul_eq_mul]))
  exact (mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr (le_of_lt hLpos))).trans_eq
    (by rw [← mul_assoc, inv_mul_cancel₀ (ne_of_gt hLpos), one_mul])

private lemma norm_avg1D_le (g : ℝ → ℂ) {B : ℝ} (hB : ∀ θ ∈ Set.uIoc (-Real.pi) Real.pi, ‖g θ‖ ≤ B) : ‖avg1D g‖ ≤ B := by
  simp only [avg1D, norm_mul, norm_inv, show (2 * Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl, Complex.norm_of_nonneg (le_of_lt two_pi_pos)]
  have h1 := intervalIntegral.norm_integral_le_of_norm_le_const hB; rw [abs_pi_sub_neg_pi] at h1
  exact (mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr (le_of_lt two_pi_pos))).trans_eq
    (by rw [mul_comm B, ← mul_assoc, inv_mul_cancel₀ (ne_of_gt two_pi_pos), one_mul])

private lemma norm_sum1D_sub_le (L : ℕ) [NeZero L] {f g : ℝ → ℂ} {B : ℝ} (hB : ∀ a : ZMod L, ‖f (torusAngle1D L a) - g (torusAngle1D L a)‖ ≤ B) :
    ‖sum1D L f - sum1D L g‖ ≤ B := by
  rw [show sum1D L f - sum1D L g = sum1D L (fun x => f x - g x) by
    simp only [sum1D, ← mul_sub, ← Finset.sum_sub_distrib]]
  exact norm_sum1D_le L (fun x => f x - g x) hB

private lemma norm_avg1D_sub_le {f g : ℝ → ℂ} {B : ℝ} (hf : Continuous f) (hg : Continuous g) (hB : ∀ θ ∈ Set.uIoc (-Real.pi) Real.pi, ‖f θ - g θ‖ ≤ B) :
    ‖avg1D f - avg1D g‖ ≤ B := by
  rw [show avg1D f - avg1D g = avg1D (fun x => f x - g x) by
    simp only [avg1D, ← mul_sub]; congr 1; exact (intervalIntegral.integral_sub (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _)).symm]
  exact norm_avg1D_le (fun x => f x - g x) hB

private lemma norm_sub_le_three {x0 x1 x2 x3 : ℂ} {a : ℝ} (h1 : ‖x0 - x1‖ ≤ a) (h2 : ‖x1 - x2‖ ≤ a) (h3 : ‖x2 - x3‖ ≤ a) : ‖x0 - x3‖ ≤ 3 * a := by
  have ha := norm_add_le (x0 - x1) ((x1 - x2) + (x2 - x3)); have hb := norm_add_le (x1 - x2) (x2 - x3)
  rw [show (x0 - x1) + ((x1 - x2) + (x2 - x3)) = x0 - x3 by ring] at ha; linarith

private lemma sum1D_sub_avg1D_le (L : ℕ) [NeZero L] {g : ℝ → ℂ} {M : ℝ} (hM : 0 ≤ M) (hper : ∀ θ : ℝ, g (θ + 2 * Real.pi) = g θ)
    (hlip : ∀ θ₁ θ₂ : ℝ, ‖g θ₁ - g θ₂‖ ≤ M * |θ₁ - θ₂|) :
    ‖sum1D L g - avg1D g‖ ≤ (2 * Real.pi / (L : ℝ)) * M :=
  riemann_sum_1D_error L hM hper hlip

private noncomputable def avg3D_c (F : (Fin 3 → ℝ) → ℂ) (a b : ℝ) : ℂ := avg1D (fun c => F ![a, b, c])
private noncomputable def avg3D_bc (F : (Fin 3 → ℝ) → ℂ) (a : ℝ) : ℂ := avg1D (fun b => avg3D_c F a b)

private lemma torusAvg_eq_sum1D (L : ℕ) [NeZero L] (F : (Fin 3 → ℝ) → ℂ) :
    torusAvg L (fun k => F (torusAngle L k)) = sum1D L (fun a => sum1D L (fun b => sum1D L (fun c => F ![a, b, c]))) := by
  let e : Torus3D L ≃ ZMod L × ZMod L × ZMod L :=
    ⟨fun k => (k 0, k 1, k 2), fun p => ![p.1, p.2.1, p.2.2], fun k => by ext j; fin_cases j <;> rfl, fun ⟨_, _, _⟩ => rfl⟩
  have h3 : ∑ k : Torus3D L, F (torusAngle L k) =
      ∑ a : ZMod L, ∑ b : ZMod L, ∑ c : ZMod L, F ![torusAngle1D L a, torusAngle1D L b, torusAngle1D L c] := by
    rw [Fintype.sum_equiv e _ (fun p => F ![torusAngle1D L p.1, torusAngle1D L p.2.1, torusAngle1D L p.2.2])
      (fun k => by congr 1; ext j; fin_cases j <;> simp [e, torusAngle, vec3_two]), Fintype.sum_prod_type]
    refine Finset.sum_congr rfl (fun a _ => Fintype.sum_prod_type _)
  have hpow : ((L : ℂ) ^ 3)⁻¹ = (L : ℂ)⁻¹ * ((L : ℂ)⁻¹ * (L : ℂ)⁻¹) := by rw [← inv_pow]; ring
  simp only [torusAvg, sum1D, h3]; simp_rw [← Finset.mul_sum]; rw [hpow, mul_assoc, mul_assoc]

private lemma contAvg3D_eq_avg1D (F : (Fin 3 → ℝ) → ℂ) : contAvg3D F = avg1D (fun a => avg3D_bc F a) := by
  have hpow : ((2 * Real.pi : ℂ)⁻¹) ^ 3 = (2 * Real.pi : ℂ)⁻¹ * ((2 * Real.pi : ℂ)⁻¹ * (2 * Real.pi : ℂ)⁻¹) := by ring
  simp only [contAvg3D, avg3D_bc, avg3D_c, avg1D, intervalIntegral.integral_const_mul]; rw [hpow, mul_assoc, mul_assoc]

/-- 3D Lipschitz grid-average error bound `‖⟨F⟩_L - contAvg3D F‖ ≤ (6π / L) * M`. -/
theorem torusAvg_sub_contAvg3D_le (L : ℕ) [NeZero L] {F : (Fin 3 → ℝ) → ℂ} {M : ℝ} (hM : 0 ≤ M) (hper0 : ∀ a b c : ℝ, F ![a + 2 * Real.pi, b, c] = F ![a, b, c])
    (hper1 : ∀ a b c : ℝ, F ![a, b + 2 * Real.pi, c] = F ![a, b, c])
    (hper2 : ∀ a b c : ℝ, F ![a, b, c + 2 * Real.pi] = F ![a, b, c])
    (hlip : ∀ k k' : Fin 3 → ℝ, ‖F k - F k'‖ ≤ M * ∑ j : Fin 3, |k j - k' j|) :
    ‖torusAvg L (fun k => F (torusAngle L k)) - contAvg3D F‖ ≤ (6 * Real.pi / (L : ℝ)) * M := by
  have hlip0 : ∀ a a' b c : ℝ, ‖F ![a, b, c] - F ![a', b, c]‖ ≤ M * |a - a'| := fun a a' b c =>
    (hlip ![a, b, c] ![a', b, c]).trans_eq (by simp [Fin.sum_univ_three, vec3_two])
  have hlip1 : ∀ a b b' c : ℝ, ‖F ![a, b, c] - F ![a, b', c]‖ ≤ M * |b - b'| := fun a b b' c =>
    (hlip ![a, b, c] ![a, b', c]).trans_eq (by simp [Fin.sum_univ_three, vec3_two])
  have hlip2 : ∀ a b c c' : ℝ, ‖F ![a, b, c] - F ![a, b, c']‖ ≤ M * |c - c'| := fun a b c c' =>
    (hlip ![a, b, c] ![a, b, c']).trans_eq (by simp [Fin.sum_univ_three, vec3_two])
  have hFcont : Continuous F := Metric.continuous_iff.mpr fun k ε hε =>
    ⟨ε / (3 * M + 1), div_pos hε (by linarith), fun k' hk' => by
      rw [dist_eq_norm] at hk' ⊢
      have hc : ∀ j : Fin 3, |k' j - k j| < ε / (3 * M + 1) := fun j => lt_of_le_of_lt (by simpa [Real.norm_eq_abs] using norm_le_pi_norm (k' - k) j) hk'
      have hs : ∑ j : Fin 3, |k' j - k j| < 3 * (ε / (3 * M + 1)) := by simp only [Fin.sum_univ_three]; linarith [hc 0, hc 1, hc 2]
      calc ‖F k' - F k‖ ≤ M * ∑ j : Fin 3, |k' j - k j| := hlip k' k
        _ < (3 * M + 1) * (ε / (3 * M + 1)) := by
          nlinarith [Finset.sum_nonneg (s := Finset.univ) (fun j _ => abs_nonneg (k' j - k j)), div_pos hε (by linarith : 0 < 3 * M + 1)]
        _ = ε := mul_div_cancel₀ ε (by linarith)⟩
  have hc_c : ∀ a b : ℝ, Continuous (fun c : ℝ => F ![a, b, c]) := fun a b => hFcont.comp (continuous_vec3_last a b)
  have hc_b : ∀ a : ℝ, Continuous (fun b : ℝ => avg3D_c F a b) := fun a => by
    change Continuous (fun b => (2 * Real.pi : ℂ)⁻¹ * ∫ c in (-Real.pi)..Real.pi, F ![a, b, c])
    exact continuous_const.mul ((contAvg3D_continuous_inner hFcont).2 a)
  have h1 : ‖sum1D L (fun a => sum1D L (fun b => sum1D L (fun c => F ![a, b, c]))) -
      sum1D L (fun a => sum1D L (fun b => avg3D_c F a b))‖ ≤ (2 * Real.pi / (L : ℝ)) * M :=
    norm_sum1D_sub_le L fun a => norm_sum1D_sub_le L fun b => sum1D_sub_avg1D_le L hM (fun c => hper2 _ _ c) (hlip2 _ _)
  have h2 : ‖sum1D L (fun a => sum1D L (fun b => avg3D_c F a b)) -
      sum1D L (fun a => avg3D_bc F a)‖ ≤ (2 * Real.pi / (L : ℝ)) * M :=
    norm_sum1D_sub_le L fun a => sum1D_sub_avg1D_le L hM
      (fun b => by simp only [avg3D_c, avg1D]; congr 1; exact intervalIntegral.integral_congr (fun c _ => hper1 _ b c))
      (fun b b' => norm_avg1D_sub_le (hc_c _ b) (hc_c _ b') (fun c _ => hlip1 _ b b' c))
  have h3 : ‖sum1D L (fun a => avg3D_bc F a) - avg1D (fun a => avg3D_bc F a)‖ ≤ (2 * Real.pi / (L : ℝ)) * M :=
    sum1D_sub_avg1D_le L hM
      (fun a => by
        simp only [avg3D_bc, avg3D_c, avg1D]; congr 1; refine intervalIntegral.integral_congr (fun b _ => ?_)
        congr 1; exact intervalIntegral.integral_congr (fun c _ => hper0 a b c))
      (fun a a' => norm_avg1D_sub_le (hc_b a) (hc_b a')
        (fun b _ => norm_avg1D_sub_le (hc_c a b) (hc_c a' b) (fun c _ => hlip0 a a' b c)))
  rw [torusAvg_eq_sum1D, contAvg3D_eq_avg1D]; exact (norm_sub_le_three h1 h2 h3).trans_eq (by ring)

private lemma disp3D_lipschitz (k k' : Fin 3 → ℝ) :
    |disp3D k - disp3D k'| ≤ 2 * ∑ j : Fin 3, |k j - k' j| := by
  unfold disp3D
  rw [show -2 * ∑ j : Fin 3, Real.cos (k j) - -2 * ∑ j : Fin 3, Real.cos (k' j) =
      -2 * ∑ j : Fin 3, (Real.cos (k j) - Real.cos (k' j)) by rw [Finset.sum_sub_distrib]; ring,
    abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  exact mul_le_mul_of_nonneg_left
    ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => Real.abs_cos_sub_cos_le (k j) (k' j)))
    (by norm_num)

private lemma norm_disp3D_sub_ge_im (k : Fin 3 → ℝ) {z : ℂ} (hz : 0 < z.im) : z.im ≤ ‖(disp3D k : ℂ) - z‖ := by
  rw [← show |((disp3D k : ℂ) - z).im| = z.im by simp [abs_of_pos hz]]; exact Complex.abs_im_le_norm _

private lemma inv_disp3D_sub_lipschitz {v₀ : ℝ} (hv₀ : 0 < v₀) {z : ℂ} (hz : v₀ ≤ z.im) (k k' : Fin 3 → ℝ) :
    ‖((disp3D k : ℂ) - z)⁻¹ - ((disp3D k' : ℂ) - z)⁻¹‖ ≤ (2 / v₀ ^ 2) * ∑ j : Fin 3, |k j - k' j| := by
  have hz0 : 0 < z.im := lt_of_lt_of_le hv₀ hz; have h1 := le_trans hz (norm_disp3D_sub_ge_im k hz0); have h2 := le_trans hz (norm_disp3D_sub_ge_im k' hz0)
  have hne1 : (disp3D k : ℂ) - z ≠ 0 := fun h0 => by rw [h0, norm_zero] at h1; linarith
  have hne2 : (disp3D k' : ℂ) - z ≠ 0 := fun h0 => by rw [h0, norm_zero] at h2; linarith
  rw [show ((disp3D k : ℂ) - z)⁻¹ - ((disp3D k' : ℂ) - z)⁻¹ =
      ((disp3D k' : ℂ) - (disp3D k : ℂ)) * (((disp3D k : ℂ) - z) * ((disp3D k' : ℂ) - z))⁻¹ by
        field_simp [hne1, hne2]; ring,
    norm_mul, norm_inv, norm_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]
  exact (mul_le_mul (disp3D_lipschitz k k')
    (inv_anti₀ (mul_pos hv₀ hv₀) (mul_le_mul h1 h2 (le_of_lt hv₀) (norm_nonneg _)))
    (inv_nonneg.mpr (mul_nonneg (norm_nonneg _) (norm_nonneg _)))
    (mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => abs_nonneg _))).trans_eq (by ring)

/-- Grid error for `⟨R⟩_L` vs `g(z)`: `‖torusMeanR L z - freeGreenZero z‖ ≤ 12π / (L v²)`. -/
theorem torusMeanR_sub_freeGreenZero_le (L : ℕ) [NeZero L] {z : ℂ} (hz : 0 < z.im) :
    ‖torusMeanR L z - freeGreenZero z‖ ≤ 12 * Real.pi / ((L : ℝ) * (z.im) ^ 2) := by
  rw [freeGreenZero_fourier hz]
  refine (torusAvg_sub_contAvg3D_le L (F := fun k => ((disp3D k : ℂ) - z)⁻¹) (M := 2 / (z.im) ^ 2) (by positivity)
    (fun _ _ _ => by simp [disp3D_vec3, Real.cos_add_two_pi])
    (fun _ _ _ => by simp [disp3D_vec3, Real.cos_add_two_pi])
    (fun _ _ _ => by simp [disp3D_vec3, Real.cos_add_two_pi])
    (inv_disp3D_sub_lipschitz hz le_rfl)).trans_eq ?_
  field_simp [ne_of_gt (Nat.cast_pos.mpr (NeZero.pos L)), ne_of_gt hz]; ring

/-- Grid error for `⟨R(·, z₁) R(·, z₂)⟩_L` vs its continuum average. -/
theorem torusAvg_res_mul_sub_contAvg_le (L : ℕ) [NeZero L] {v₀ : ℝ} (hv₀ : 0 < v₀) {z₁ z₂ : ℂ} (hz₁ : v₀ ≤ z₁.im) (hz₂ : v₀ ≤ z₂.im) :
    ‖torusAvg L (fun k => torusRes L z₁ k * torusRes L z₂ k) -
        contAvg3D (fun k => ((disp3D k : ℂ) - z₁)⁻¹ * ((disp3D k : ℂ) - z₂)⁻¹)‖ ≤
      24 * Real.pi / ((L : ℝ) * v₀ ^ 3) := by
  have hbd : ∀ (w : ℂ) (q : Fin 3 → ℝ), v₀ ≤ w.im → ‖((disp3D q : ℂ) - w)⁻¹‖ ≤ v₀⁻¹ := fun w q hw => by
    rw [norm_inv]; exact inv_anti₀ hv₀ (le_trans hw (norm_disp3D_sub_ge_im q (lt_of_lt_of_le hv₀ hw)))
  refine (torusAvg_sub_contAvg3D_le L
    (F := fun k => ((disp3D k : ℂ) - z₁)⁻¹ * ((disp3D k : ℂ) - z₂)⁻¹) (M := 4 / v₀ ^ 3) (by positivity)
    (fun _ _ _ => by simp [disp3D_vec3, Real.cos_add_two_pi])
    (fun _ _ _ => by simp [disp3D_vec3, Real.cos_add_two_pi])
    (fun _ _ _ => by simp [disp3D_vec3, Real.cos_add_two_pi])
    (fun k k' => by
      have hA := mul_le_mul (inv_disp3D_sub_lipschitz hv₀ hz₁ k k') (hbd z₂ k hz₂) (norm_nonneg _)
        (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => abs_nonneg _))
      have hB := mul_le_mul (hbd z₁ k' hz₁) (inv_disp3D_sub_lipschitz hv₀ hz₂ k k') (norm_nonneg _)
        (inv_nonneg.mpr (le_of_lt hv₀))
      have htri : ‖((disp3D k : ℂ) - z₁)⁻¹ * ((disp3D k : ℂ) - z₂)⁻¹ -
            ((disp3D k' : ℂ) - z₁)⁻¹ * ((disp3D k' : ℂ) - z₂)⁻¹‖ ≤
          ‖((disp3D k : ℂ) - z₁)⁻¹ - ((disp3D k' : ℂ) - z₁)⁻¹‖ * ‖((disp3D k : ℂ) - z₂)⁻¹‖ +
          ‖((disp3D k' : ℂ) - z₁)⁻¹‖ * ‖((disp3D k : ℂ) - z₂)⁻¹ - ((disp3D k' : ℂ) - z₂)⁻¹‖ := by
        rw [show ((disp3D k : ℂ) - z₁)⁻¹ * ((disp3D k : ℂ) - z₂)⁻¹ -
            ((disp3D k' : ℂ) - z₁)⁻¹ * ((disp3D k' : ℂ) - z₂)⁻¹ =
          (((disp3D k : ℂ) - z₁)⁻¹ - ((disp3D k' : ℂ) - z₁)⁻¹) * ((disp3D k : ℂ) - z₂)⁻¹ +
          ((disp3D k' : ℂ) - z₁)⁻¹ * (((disp3D k : ℂ) - z₂)⁻¹ - ((disp3D k' : ℂ) - z₂)⁻¹) by ring]
        exact (norm_add_le _ _).trans_eq (by rw [norm_mul, norm_mul])
      calc _ ≤ (2 / v₀ ^ 2 * ∑ j : Fin 3, |k j - k' j|) * v₀⁻¹ +
            v₀⁻¹ * (2 / v₀ ^ 2 * ∑ j : Fin 3, |k j - k' j|) := htri.trans (add_le_add hA hB)
        _ = 4 / v₀ ^ 3 * ∑ j : Fin 3, |k j - k' j| := by field_simp [ne_of_gt hv₀]; ring)).trans_eq ?_
  field_simp [ne_of_gt (Nat.cast_pos.mpr (NeZero.pos L)), ne_of_gt hv₀]; ring

/-! ### Explicit Interior-Band Patch & Uniform Lower Bound on `Im g(u + i v)` -/

noncomputable def patchSMin (δ : ℝ) : ℝ := Real.sqrt (δ / 6) / 2
noncomputable def patchR (δ : ℝ) : ℝ := min (patchSMin δ / 2) (1 / 4)
noncomputable def patchR1 (δ : ℝ) : ℝ := (patchSMin δ / 8) * patchR δ
noncomputable def patchTheta0 (u : ℝ) : ℝ := Real.arccos (-u / 6)

lemma patchSMin_pos {δ : ℝ} (hδ : 0 < δ) : 0 < patchSMin δ := by unfold patchSMin; positivity
lemma patchR_pos {δ : ℝ} (hδ : 0 < δ) : 0 < patchR δ := lt_min (by linarith [patchSMin_pos hδ]) (by norm_num)
lemma patchR1_pos {δ : ℝ} (hδ : 0 < δ) : 0 < patchR1 δ := mul_pos (by linarith [patchSMin_pos hδ]) (patchR_pos hδ)

private lemma patch_sin_ge {δ u θ : ℝ} (hδ0 : 0 < δ) (hu : |u| ≤ 6 - δ) (hθ : |θ - patchTheta0 u| ≤ patchR δ) :
    0 < θ ∧ θ < Real.pi ∧ patchSMin δ ≤ Real.sin θ := by
  have hc0 : |-u / 6| ≤ 1 - δ / 6 := by rw [abs_div, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 6)]; linarith
  have hsin0 : 2 * patchSMin δ ≤ Real.sin (patchTheta0 u) := by
    unfold patchTheta0 patchSMin; rw [Real.sin_arccos]
    have hsq : δ / 6 ≤ 1 - (-u / 6) ^ 2 := by nlinarith [abs_le.mp hc0, sq_abs (-u / 6)]
    linarith [Real.sqrt_le_sqrt hsq]
  have hr_le : patchR δ ≤ patchSMin δ / 2 := min_le_left _ _
  have hθ0_ge : 2 * patchSMin δ ≤ patchTheta0 u := by have h := Real.sin_le (Real.arccos_nonneg (-u / 6)); unfold patchTheta0 at hsin0 ⊢; linarith
  have hθ0_le : patchTheta0 u ≤ Real.pi - 2 * patchSMin δ := by
    have h := Real.sin_le (show 0 ≤ Real.pi - Real.arccos (-u / 6) by linarith [Real.arccos_le_pi (-u / 6)])
    rw [Real.sin_pi_sub] at h; unfold patchTheta0 at hsin0 ⊢; linarith
  have h1 := abs_le.mp hθ; have h2 := abs_le.mp (Real.abs_sin_sub_sin_le θ (patchTheta0 u))
  exact ⟨by linarith [patchSMin_pos hδ0], by linarith [patchSMin_pos hδ0], by linarith⟩

private lemma patch_cos_sub_le {δ u α β : ℝ} (hδ0 : 0 < δ) (hu : |u| ≤ 6 - δ)
    (hα : |α - patchTheta0 u| ≤ patchR δ) (hβ : |β - patchTheta0 u| ≤ patchR δ) (hαβ : α ≤ β) :
    Real.cos β - Real.cos α ≤ -patchSMin δ * (β - α) := by
  rcases eq_or_lt_of_le hαβ with rfl | hlt
  · simp
  · obtain ⟨c, hc, hmv⟩ := exists_hasDerivAt_eq_slope Real.cos (fun x => -Real.sin x) hlt
      Real.continuous_cos.continuousOn (fun x _ => Real.hasDerivAt_cos x)
    have hsin_c := (patch_sin_ge hδ0 hu (θ := c) (abs_le.mpr ⟨by linarith [(abs_le.mp hα).1, hc.1], by linarith [(abs_le.mp hβ).2, hc.2]⟩)).2.2
    have hpos : β - α ≠ 0 := ne_of_gt (sub_pos.mpr hlt); field_simp [hpos] at hmv; nlinarith [sub_pos.mpr hlt]

private lemma patch_target_exists {δ u k₀ k₁ : ℝ} (hδ0 : 0 < δ) (hu : |u| ≤ 6 - δ)
    (hk₀ : |k₀ - patchTheta0 u| ≤ patchR1 δ) (hk₁ : |k₁ - patchTheta0 u| ≤ patchR1 δ) :
    ∃ k₂ : ℝ, |k₂ - patchTheta0 u| ≤ patchR δ / 2 ∧ Real.cos k₂ = 3 * Real.cos (patchTheta0 u) - Real.cos k₀ - Real.cos k₁ := by
  have hdiff_tgt : |(3 * Real.cos (patchTheta0 u) - Real.cos k₀ - Real.cos k₁) - Real.cos (patchTheta0 u)| ≤
      patchSMin δ * (patchR δ / 4) := by
    have h1 := (Real.abs_cos_sub_cos_le k₀ (patchTheta0 u)).trans hk₀; have h2 := (Real.abs_cos_sub_cos_le k₁ (patchTheta0 u)).trans hk₁
    rw [show (3 * Real.cos (patchTheta0 u) - Real.cos k₀ - Real.cos k₁) - Real.cos (patchTheta0 u) =
      -(Real.cos k₀ - Real.cos (patchTheta0 u)) - (Real.cos k₁ - Real.cos (patchTheta0 u)) by ring]
    have htri : |-(Real.cos k₀ - Real.cos (patchTheta0 u)) - (Real.cos k₁ - Real.cos (patchTheta0 u))| ≤
        |Real.cos k₀ - Real.cos (patchTheta0 u)| + |Real.cos k₁ - Real.cos (patchTheta0 u)| :=
      (abs_sub _ _).trans_eq (by rw [abs_neg])
    have hr1 : 2 * patchR1 δ = patchSMin δ * (patchR δ / 4) := by unfold patchR1; ring
    linarith
  have hr_pos := patchR_pos hδ0
  have ha_rad : |(patchTheta0 u - patchR δ / 2) - patchTheta0 u| ≤ patchR δ := by rw [sub_sub_cancel_left, abs_neg, abs_of_pos (half_pos hr_pos)]; linarith
  have hb_rad : |(patchTheta0 u + patchR δ / 2) - patchTheta0 u| ≤ patchR δ := by rw [add_sub_cancel_left, abs_of_pos (half_pos hr_pos)]; linarith
  have h0_rad : |patchTheta0 u - patchTheta0 u| ≤ patchR δ := by rw [sub_self, abs_zero]; exact le_of_lt hr_pos
  have hcos_a := patch_cos_sub_le hδ0 hu ha_rad h0_rad (by linarith); have hcos_b := patch_cos_sub_le hδ0 hu h0_rad hb_rad (by linarith)
  have htgt_mem : (3 * Real.cos (patchTheta0 u) - Real.cos k₀ - Real.cos k₁) ∈
      Set.Icc (Real.cos (patchTheta0 u + patchR δ / 2)) (Real.cos (patchTheta0 u - patchR δ / 2)) :=
    ⟨by nlinarith [(abs_le.mp hdiff_tgt).1, patchSMin_pos hδ0], by nlinarith [(abs_le.mp hdiff_tgt).2, patchSMin_pos hδ0]⟩
  obtain ⟨k₂, hk₂_mem, hk₂_eq⟩ := intermediate_value_Icc'
    (by linarith : patchTheta0 u - patchR δ / 2 ≤ patchTheta0 u + patchR δ / 2)
    Real.continuous_cos.continuousOn htgt_mem
  exact ⟨k₂, abs_le.mpr ⟨by linarith [hk₂_mem.1], by linarith [hk₂_mem.2]⟩, hk₂_eq⟩

private lemma intervalIntegral_sub_mono_const {f : ℝ → ℝ} {a b c : ℝ} (hc : Continuous f)
    (hnn : ∀ t : ℝ, 0 ≤ f t) (hab : a ≤ b) (hsub : Set.Ioc a b ⊆ Set.Ioc (-Real.pi) Real.pi)
    (hbd : ∀ t ∈ Set.Icc a b, c ≤ f t) :
    c * (b - a) ≤ ∫ t in (-Real.pi)..Real.pi, f t := by
  have hpi : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  have h1 : ∫ t in a..b, f t ≤ ∫ t in (-Real.pi)..Real.pi, f t := by
    rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hpi]
    exact setIntegral_mono_set hc.integrableOn_Ioc (Filter.Eventually.of_forall hnn) (Filter.Eventually.of_forall hsub)
  have h2 : ∫ _t in a..b, c ≤ ∫ t in a..b, f t := intervalIntegral.integral_mono_on hab intervalIntegrable_const (hc.intervalIntegrable a b) hbd
  rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm] at h2; linarith

private noncomputable def poissonKernel3D (u v : ℝ) (k : Fin 3 → ℝ) : ℝ := v / ((disp3D k - u) ^ 2 + v ^ 2)

private lemma poissonKernel3D_continuous (u : ℝ) {v : ℝ} (hv0 : 0 < v) : Continuous (poissonKernel3D u v) :=
  Continuous.div continuous_const
    (((by unfold disp3D; fun_prop : Continuous disp3D).sub continuous_const).pow 2 |>.add continuous_const)
    (fun k => by positivity)

private lemma freeGreenZero_im_eq_poisson (u : ℝ) {v : ℝ} (hv0 : 0 < v) :
    (freeGreenZero ((u : ℂ) + Complex.I * (v : ℂ))).im =
      ((2 * Real.pi)⁻¹ ^ 3) * ∫ k₀ in (-Real.pi)..Real.pi, ∫ k₁ in (-Real.pi)..Real.pi, ∫ k₂ in (-Real.pi)..Real.pi, poissonKernel3D u v ![k₀, k₁, k₂] := by
  let z : ℂ := (u : ℂ) + Complex.I * (v : ℂ)
  have hzpos : 0 < z.im := by simpa [z] using hv0
  rw [freeGreenZero_fourier hzpos]; unfold contAvg3D
  rw [show ((2 * Real.pi : ℂ)⁻¹ ^ 3) = (((2 * Real.pi)⁻¹ ^ 3 : ℝ) : ℂ) by push_cast; rfl, Complex.im_ofReal_mul]; congr 1
  have hc : Continuous (fun k : Fin 3 → ℝ => ((disp3D k : ℂ) - z)⁻¹) :=
    Continuous.inv₀ ((Complex.continuous_ofReal.comp (by unfold disp3D; fun_prop)).sub continuous_const)
      (fun k h => by have := congrArg Complex.im h; simp [z] at this; linarith)
  have ⟨hc0, hc1⟩ := contAvg3D_continuous_inner hc
  have h0 := Complex.imCLM.intervalIntegral_comp_comm (hc0.intervalIntegrable (μ := volume) (-Real.pi) Real.pi)
  simp only [Complex.imCLM_apply] at h0; rw [← h0]; refine intervalIntegral.integral_congr (fun k₀ _ => ?_)
  have h1 := Complex.imCLM.intervalIntegral_comp_comm ((hc1 k₀).intervalIntegrable (μ := volume) (-Real.pi) Real.pi)
  simp only [Complex.imCLM_apply] at h1; rw [← h1]; refine intervalIntegral.integral_congr (fun k₁ _ => ?_)
  have hmk : Continuous (fun k₂ : ℝ => ((disp3D ![k₀, k₁, k₂] : ℂ) - z)⁻¹) := hc.comp (continuous_vec3_last k₀ k₁)
  have h2 := Complex.imCLM.intervalIntegral_comp_comm (hmk.intervalIntegrable (μ := volume) (-Real.pi) Real.pi)
  simp only [Complex.imCLM_apply] at h2; rw [← h2]; refine intervalIntegral.integral_congr (fun k₂ _ => ?_)
  rw [Complex.inv_im, Complex.normSq_apply, poissonKernel3D]
  have hre : ((disp3D ![k₀, k₁, k₂] : ℂ) - z).re = disp3D ![k₀, k₁, k₂] - u := by simp [z]
  have him : ((disp3D ![k₀, k₁, k₂] : ℂ) - z).im = -v := by simp [z]
  rw [hre, him]; ring

private lemma poisson_inner_lower_bound {δ u v k₀ k₁ : ℝ} (hδ0 : 0 < δ) (hu : |u| ≤ 6 - δ) (hv0 : 0 < v) (hvr : v ≤ patchR δ)
    (hk₀ : |k₀ - patchTheta0 u| ≤ patchR1 δ) (hk₁ : |k₁ - patchTheta0 u| ≤ patchR1 δ) :
    (1 / 2 : ℝ) ≤ ∫ k₂ in (-Real.pi)..Real.pi, poissonKernel3D u v ![k₀, k₁, k₂] := by
  have hcos0 : Real.cos (patchTheta0 u) = -u / 6 := by
    have habs : |-u / 6| ≤ 1 := by rw [abs_div, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 6)]; linarith
    exact Real.cos_arccos (abs_le.mp habs).1 (abs_le.mp habs).2
  obtain ⟨k₂s, hk₂s_rad, hk₂s_eq⟩ := patch_target_exists hδ0 hu hk₀ hk₁
  have hsub : Set.Ioc (k₂s - v / 2) (k₂s + v / 2) ⊆ Set.Ioc (-Real.pi) Real.pi := fun t ht => by
    have hpos := patch_sin_ge hδ0 hu (θ := t) (abs_le.mpr ⟨by linarith [(abs_le.mp hk₂s_rad).1, ht.1], by linarith [(abs_le.mp hk₂s_rad).2, ht.2]⟩)
    exact ⟨by linarith [Real.pi_pos], le_of_lt hpos.2.1⟩
  have hmk : Continuous (fun k₂ : ℝ => poissonKernel3D u v ![k₀, k₁, k₂]) := (poissonKernel3D_continuous u hv0).comp (continuous_vec3_last k₀ k₁)
  have hle := intervalIntegral_sub_mono_const hmk (fun _ => by unfold poissonKernel3D; positivity)
    (by linarith) hsub (c := (2 * v)⁻¹) (fun t ht => by
      unfold poissonKernel3D
      have hd : |disp3D ![k₀, k₁, t] - u| ≤ v := by
        rw [show disp3D ![k₀, k₁, t] - u = -2 * (Real.cos t - Real.cos k₂s) by
          rw [disp3D_vec3, hk₂s_eq, hcos0]; ring, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        have ht_d : |t - k₂s| ≤ v / 2 := abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩; linarith [Real.abs_cos_sub_cos_le t k₂s]
      have hsq : (disp3D ![k₀, k₁, t] - u) ^ 2 ≤ v ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hd 2
      rw [inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith)
  have hval : (2 * v)⁻¹ * ((k₂s + v / 2) - (k₂s - v / 2)) = 1 / 2 := by field_simp [ne_of_gt hv0]; ring
  linarith

private lemma continuous_poisson_k1 (u : ℝ) {v : ℝ} (hv0 : 0 < v) (k₀ : ℝ) :
    Continuous (fun k₁ : ℝ => ∫ k₂ in (-Real.pi)..Real.pi, poissonKernel3D u v ![k₀, k₁, k₂]) := by
  have hc : Continuous (fun p : ℝ × ℝ => poissonKernel3D u v ![k₀, p.1, p.2]) :=
    (poissonKernel3D_continuous u hv0).comp
      (continuous_pi fun j => by fin_cases j <;> [exact continuous_const; exact continuous_fst; exact continuous_snd])
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hc (-Real.pi) Real.pi

/-- Uniform lower bound on `Im g(u + i v)` for `|u| ≤ 6 - δ` and `0 < v ≤ patchR δ`. -/
theorem freeGreenZero_im_lower_bound {δ u v : ℝ} (hδ0 : 0 < δ) (hu : |u| ≤ 6 - δ) (hv0 : 0 < v) (hvr : v ≤ patchR δ) :
    (patchR1 δ) ^ 2 / (4 * Real.pi ^ 3) ≤ (freeGreenZero ((u : ℂ) + Complex.I * (v : ℂ))).im := by
  rw [freeGreenZero_im_eq_poisson u hv0]
  have hpi : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  have hr1_le_r : patchR1 δ ≤ patchR δ := by
    have hsm_le : patchSMin δ ≤ 1 := by unfold patchSMin; linarith [Real.sqrt_le_sqrt (show δ / 6 ≤ 1 by linarith [abs_nonneg u]), Real.sqrt_one]
    unfold patchR1; nlinarith [patchR_pos hδ0, patchSMin_pos hδ0]
  have hsub01 : Set.Ioc (patchTheta0 u - patchR1 δ) (patchTheta0 u + patchR1 δ) ⊆ Set.Ioc (-Real.pi) Real.pi :=
    fun t ht => by
      have hpos := patch_sin_ge hδ0 hu (θ := t) (abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩); exact ⟨by linarith [Real.pi_pos], le_of_lt hpos.2.1⟩
  have h3c : Continuous (fun p : (ℝ × ℝ) × ℝ => poissonKernel3D u v ![p.1.1, p.1.2, p.2]) := (poissonKernel3D_continuous u hv0).comp continuous_vec3_prod
  have h2c : Continuous (fun p : ℝ × ℝ => ∫ k₂ in (-Real.pi)..Real.pi, poissonKernel3D u v ![p.1, p.2, k₂]) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' h3c (-Real.pi) Real.pi
  have hcont0 : Continuous (fun k₀ : ℝ => ∫ k₁ in (-Real.pi)..Real.pi,
      ∫ k₂ in (-Real.pi)..Real.pi, poissonKernel3D u v ![k₀, k₁, k₂]) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' h2c (-Real.pi) Real.pi
  have houter := intervalIntegral_sub_mono_const hcont0
    (fun k₀ => intervalIntegral.integral_nonneg hpi (fun k₁ _ => intervalIntegral.integral_nonneg hpi (fun _ _ => by unfold poissonKernel3D; positivity)))
    (by linarith [patchR1_pos hδ0]) hsub01 (c := patchR1 δ) (fun k₀ hk₀ => by
      have hmid := intervalIntegral_sub_mono_const (continuous_poisson_k1 u hv0 k₀)
        (fun k₁ => intervalIntegral.integral_nonneg hpi (fun _ _ => by unfold poissonKernel3D; positivity))
        (by linarith [patchR1_pos hδ0]) hsub01 (c := 1 / 2) (fun k₁ hk₁ =>
          poisson_inner_lower_bound hδ0 hu hv0 hvr
            (abs_le.mpr ⟨by linarith [hk₀.1], by linarith [hk₀.2]⟩)
            (abs_le.mpr ⟨by linarith [hk₁.1], by linarith [hk₁.2]⟩))
      linarith)
  rw [show (patchR1 δ) ^ 2 / (4 * Real.pi ^ 3) = ((2 * Real.pi)⁻¹ ^ 3) * (patchR1 δ * ((patchTheta0 u + patchR1 δ) - (patchTheta0 u - patchR1 δ))) by
    field_simp [ne_of_gt Real.pi_pos]; ring]
  exact mul_le_mul_of_nonneg_left houter (by positivity)

/-- Uniform lower bound on `Im g(u + i v)` down to `v = 0`. -/
theorem freeGreenZero_im_lower_bound_nonneg {C₀ δ u v : ℝ} (hb0 : ∀ s : ℝ, 0 ≤ s → ‖bessel1D 0 s‖ ≤ C₀ * (1 + s) ^ (-(1 : ℝ) / 2))
    (hδ0 : 0 < δ) (hu : |u| ≤ 6 - δ) (hv0 : 0 ≤ v) (hvr : v ≤ patchR δ) :
    (patchR1 δ) ^ 2 / (4 * Real.pi ^ 3) ≤ (freeGreenZero ((u : ℂ) + Complex.I * (v : ℂ))).im := by
  rcases eq_or_lt_of_le hv0 with rfl | hvpos
  · let seq : ℕ → ℂ := fun n => (u : ℂ) + Complex.I * ((min (patchR δ) ((n + 1 : ℝ)⁻¹) : ℝ) : ℂ)
    have htend_seq : Tendsto seq atTop (𝓝 ((u : ℂ) + Complex.I * (0 : ℂ))) := by
      have h0 : Tendsto (fun n : ℕ => min (patchR δ) ((n + 1 : ℝ)⁻¹)) atTop (𝓝 0) :=
        tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds tendsto_one_div_add_atTop_nhds_zero_nat
          (Filter.Eventually.of_forall fun _ => le_min (le_of_lt (patchR_pos hδ0)) (by positivity))
          (Filter.Eventually.of_forall fun n => by rw [one_div]; exact min_le_right _ _)
      exact tendsto_const_nhds.add (tendsto_const_nhds.mul (Complex.continuous_ofReal.continuousAt.tendsto.comp h0))
    have htend_g := Complex.continuous_im.continuousAt.tendsto.comp
      (((freeGreenZero_continuousOn hb0 _ (by simp)).tendsto).comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ htend_seq
          (Filter.Eventually.of_forall fun n => by show 0 ≤ (seq n).im; simp [seq]; exact ⟨le_of_lt (patchR_pos hδ0), by positivity⟩)))
    exact ge_of_tendsto' htend_g (fun n => freeGreenZero_im_lower_bound hδ0 hu (lt_min (patchR_pos hδ0) (by positivity)) (min_le_left _ _))
  · exact freeGreenZero_im_lower_bound hδ0 hu hvpos hvr

private lemma grid_interval_card_ge (L : ℕ) [NeZero L] {a b : ℝ} (ha : 0 < a) (hb : b < Real.pi) (hlen : 4 * Real.pi / (L : ℝ) ≤ b - a) (s : Bool) :
    ∃ S : Finset (ZMod L),
      (b - a) * (L : ℝ) / (4 * Real.pi) ≤ (S.card : ℝ) ∧
      ∀ m ∈ S, ∃ α ∈ Set.Icc a b,
        Real.cos (torusAngle1D L m) = Real.cos α ∧
        ∀ d : ℝ, Real.cos (torusAngle1D L m + (if s then 1 else -1) * d) = Real.cos (α + d) := by
  have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (NeZero.pos L)
  have hb_pos : 0 < b := by linarith [div_pos (by positivity : (0 : ℝ) < 4 * Real.pi) hLpos]
  let loN : ℕ := Nat.ceil (a * (L : ℝ) / (2 * Real.pi))
  let hiN : ℕ := Nat.floor (b * (L : ℝ) / (2 * Real.pi))
  have hhi_lt : hiN < L := by
    have h1 : (hiN : ℝ) ≤ b * (L : ℝ) / (2 * Real.pi) := Nat.floor_le (by positivity)
    have h2 : b * (L : ℝ) / (2 * Real.pi) < (L : ℝ) := (div_lt_iff₀ two_pi_pos).mpr (by nlinarith [Real.pi_pos]); exact Nat.cast_lt.mp (lt_of_le_of_lt h1 h2)
  have h3 : (2 : ℝ) ≤ (b - a) * (L : ℝ) / (2 * Real.pi) := by rw [le_div_iff₀ two_pi_pos]; linarith [(div_le_iff₀ hLpos).mp hlen]
  have h1c : (loN : ℝ) < a * (L : ℝ) / (2 * Real.pi) + 1 := Nat.ceil_lt_add_one (by positivity)
  have h2f : b * (L : ℝ) / (2 * Real.pi) - 1 < (hiN : ℝ) := Nat.sub_one_lt_floor _
  have hdiff : b * (L : ℝ) / (2 * Real.pi) - a * (L : ℝ) / (2 * Real.pi) = (b - a) * (L : ℝ) / (2 * Real.pi) := by ring
  have hlo_le_hi : loN ≤ hiN := by
    have hlt : (loN : ℝ) < ((hiN + 1 : ℕ) : ℝ) := by push_cast; linarith
    exact Nat.lt_succ_iff.mp (Nat.cast_lt.mp hlt)
  let I : Finset ℕ := Finset.Icc loN hiN
  let f : ℕ → ZMod L := fun n => if s then (n : ZMod L) else -(n : ZMod L)
  have hf_inj : Set.InjOn f I := fun n₁ hn₁ n₂ hn₂ heq => by
    have h1 := lt_of_le_of_lt (Finset.mem_Icc.mp hn₁).2 hhi_lt; have h2 := lt_of_le_of_lt (Finset.mem_Icc.mp hn₂).2 hhi_lt
    cases s <;> simp only [f, Bool.false_eq_true, ↓reduceIte, neg_inj] at heq <;>
      have hv := congrArg ZMod.val heq <;> rwa [ZMod.val_natCast_of_lt h1, ZMod.val_natCast_of_lt h2] at hv
  refine ⟨I.image f, ?_, fun m hm => ?_⟩
  · rw [Finset.card_image_of_injOn hf_inj, Nat.card_Icc,
      show ((hiN + 1 - loN : ℕ) : ℝ) = (hiN : ℝ) + 1 - (loN : ℝ) by rw [Nat.cast_sub (by omega)]; push_cast; ring]
    linarith [show (b - a) * (L : ℝ) / (4 * Real.pi) = ((b - a) * (L : ℝ) / (2 * Real.pi)) / 2 by ring]
  · rcases Finset.mem_image.mp hm with ⟨n, hn, rfl⟩
    have hn_lt : n < L := lt_of_le_of_lt (Finset.mem_Icc.mp hn).2 hhi_lt
    let α : ℝ := 2 * Real.pi * (n : ℝ) / (L : ℝ)
    have hα_mem : α ∈ Set.Icc a b := ⟨by
      have hle_n : (loN : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (Finset.mem_Icc.mp hn).1; have h1 := (div_le_iff₀ two_pi_pos).mp (le_trans (Nat.le_ceil _) hle_n)
      rw [le_div_iff₀ hLpos]; linarith, by
      have hle_n : (n : ℝ) ≤ (hiN : ℝ) := Nat.cast_le.mpr (Finset.mem_Icc.mp hn).2
      have h2 := (le_div_iff₀ two_pi_pos).mp (le_trans hle_n (Nat.floor_le (by positivity))); rw [div_le_iff₀ hLpos]; linarith⟩
    have hneg_val : s = false → (-(n : ZMod L)).val = L - n := fun _ => by
      have hn0 : n ≠ 0 := fun h0 => by subst h0; simp [α] at hα_mem; linarith
      rw [ZMod.neg_val, ite_eq_right (fun h0 => absurd ((by
        have := congrArg ZMod.val h0; rwa [ZMod.val_natCast_of_lt hn_lt, ZMod.val_zero] at this)) hn0),
        ZMod.val_natCast_of_lt hn_lt]
    refine ⟨α, hα_mem, ?_, fun d => ?_⟩
    · cases s
      · simp only [f, Bool.false_eq_true, ↓reduceIte, torusAngle1D, hneg_val rfl, Nat.cast_sub (le_of_lt hn_lt)]
        rw [show 2 * Real.pi * ((L : ℝ) - (n : ℝ)) / (L : ℝ) = 2 * Real.pi - α by
          simp only [α]; field_simp [ne_of_gt hLpos], Real.cos_two_pi_sub]
      · simp only [f, ↓reduceIte, torusAngle1D, ZMod.val_natCast_of_lt hn_lt, α]
    · cases s
      · simp only [f, Bool.false_eq_true, ↓reduceIte, torusAngle1D, hneg_val rfl, Nat.cast_sub (le_of_lt hn_lt)]
        rw [show 2 * Real.pi * ((L : ℝ) - (n : ℝ)) / (L : ℝ) + -1 * d = 2 * Real.pi - (α + d) by
          simp only [α]; field_simp [ne_of_gt hLpos]; ring, Real.cos_two_pi_sub]
      · simp only [f, ↓reduceIte, torusAngle1D, ZMod.val_natCast_of_lt hn_lt, one_mul, α]

/-- Discrete grid-point count in the interior-band patch with prescribed signs. -/
theorem torus_patch_grid_count (L : ℕ) [NeZero L] {δ u v : ℝ} (hδ0 : 0 < δ) (hu : |u| ≤ 6 - δ) (hv0 : 0 < v) (hvr : v ≤ patchR δ / 2)
    (hL1 : 2 * Real.pi / patchR1 δ ≤ (L : ℝ)) (hL2 : 4 * Real.pi / v ≤ (L : ℝ)) (σ : Fin 3 → Bool) :
    ∃ P : Finset (Torus3D L),
      ((patchR1 δ) ^ 2 / (16 * Real.pi ^ 3)) * v * (L : ℝ) ^ 3 ≤ (P.card : ℝ) ∧
      ∀ k ∈ P, |torusDisp L k - u| ≤ v ∧
        ∀ j : Fin 3, ∃ α ∈ Set.Icc (patchTheta0 u - 3 * patchR δ / 4) (patchTheta0 u + 3 * patchR δ / 4),
          Real.cos (torusAngle L k j) = Real.cos α ∧
          ∀ d : ℝ, Real.cos (torusAngle L k j + (if σ j then 1 else -1) * d) = Real.cos (α + d) := by
  have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (NeZero.pos L); have hr1_pos := patchR1_pos hδ0
  have hr1_le : patchR1 δ ≤ patchR δ / 2 := by
    have hsm_le : patchSMin δ ≤ 1 := by unfold patchSMin; linarith [Real.sqrt_le_sqrt (show δ / 6 ≤ 1 by linarith [abs_nonneg u]), Real.sqrt_one]
    unfold patchR1; nlinarith [patchR_pos hδ0, patchSMin_pos hδ0]
  have hlo_pos : 0 < patchTheta0 u - patchR1 δ := (patch_sin_ge hδ0 hu (by
    rw [sub_sub_cancel_left, abs_neg, abs_of_pos hr1_pos]; linarith [patchR_pos hδ0])).1
  have hhi_lt : patchTheta0 u + patchR1 δ < Real.pi := (patch_sin_ge hδ0 hu (by
    rw [add_sub_cancel_left, abs_of_pos hr1_pos]; linarith [patchR_pos hδ0])).2.1
  have hlen01 : 4 * Real.pi / (L : ℝ) ≤ (patchTheta0 u + patchR1 δ) - (patchTheta0 u - patchR1 δ) := by
    rw [show (patchTheta0 u + patchR1 δ) - (patchTheta0 u - patchR1 δ) = 2 * patchR1 δ by ring, div_le_iff₀ hLpos]; linarith [(div_le_iff₀ hr1_pos).mp hL1]
  obtain ⟨S₀, hS₀_card, hS₀_mem⟩ := grid_interval_card_ge L hlo_pos hhi_lt hlen01 (σ 0)
  obtain ⟨S₁, hS₁_card, hS₁_mem⟩ := grid_interval_card_ge L hlo_pos hhi_lt hlen01 (σ 1)
  have hcos0 : Real.cos (patchTheta0 u) = -u / 6 := by
    have habs : |-u / 6| ≤ 1 := by rw [abs_div, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 6)]; linarith
    exact Real.cos_arccos (abs_le.mp habs).1 (abs_le.mp habs).2
  have hfiber : ∀ m₀ ∈ S₀, ∀ m₁ ∈ S₁, ∃ S₂ : Finset (ZMod L), v * (L : ℝ) / (4 * Real.pi) ≤ (S₂.card : ℝ) ∧
      ∀ m₂ ∈ S₂, |torusDisp L ![m₀, m₁, m₂] - u| ≤ v ∧
        ∃ α₂ ∈ Set.Icc (patchTheta0 u - 3 * patchR δ / 4) (patchTheta0 u + 3 * patchR δ / 4),
          Real.cos (torusAngle1D L m₂) = Real.cos α₂ ∧
          ∀ d : ℝ, Real.cos (torusAngle1D L m₂ + (if σ 2 then 1 else -1) * d) = Real.cos (α₂ + d) := by
    intro m₀ hm₀ m₁ hm₁; obtain ⟨α₀, hα₀_mem, hα₀_cos, _⟩ := hS₀_mem m₀ hm₀; obtain ⟨α₁, hα₁_mem, hα₁_cos, _⟩ := hS₁_mem m₁ hm₁
    obtain ⟨k₂s, hk₂s_rad, hk₂s_eq⟩ := patch_target_exists hδ0 hu (k₀ := α₀) (k₁ := α₁)
      (abs_le.mpr ⟨by linarith [hα₀_mem.1], by linarith [hα₀_mem.2]⟩)
      (abs_le.mpr ⟨by linarith [hα₁_mem.1], by linarith [hα₁_mem.2]⟩)
    have ha₂_pos : 0 < k₂s - v / 2 := (patch_sin_ge hδ0 hu (θ := k₂s - v / 2) (abs_le.mpr
      ⟨by linarith [(abs_le.mp hk₂s_rad).1], by linarith [(abs_le.mp hk₂s_rad).2]⟩)).1
    have hb₂_lt : k₂s + v / 2 < Real.pi := (patch_sin_ge hδ0 hu (θ := k₂s + v / 2) (abs_le.mpr
      ⟨by linarith [(abs_le.mp hk₂s_rad).1], by linarith [(abs_le.mp hk₂s_rad).2]⟩)).2.1
    have hlen₂ : 4 * Real.pi / (L : ℝ) ≤ (k₂s + v / 2) - (k₂s - v / 2) := by
      rw [show (k₂s + v / 2) - (k₂s - v / 2) = v by ring, div_le_iff₀ hLpos]; linarith [(div_le_iff₀ hv0).mp hL2]
    obtain ⟨S₂, hS₂_card, hS₂_mem⟩ := grid_interval_card_ge L ha₂_pos hb₂_lt hlen₂ (σ 2)
    refine ⟨S₂, by simpa [show (k₂s + v / 2) - (k₂s - v / 2) = v by ring] using hS₂_card, fun m₂ hm₂ => ?_⟩
    obtain ⟨α₂, hα₂_mem, hα₂_cos, hα₂_shift⟩ := hS₂_mem m₂ hm₂
    refine ⟨?_, α₂, ⟨by linarith [(abs_le.mp hk₂s_rad).1, hα₂_mem.1], by linarith [(abs_le.mp hk₂s_rad).2, hα₂_mem.2]⟩, hα₂_cos, hα₂_shift⟩
    have hrew : torusDisp L ![m₀, m₁, m₂] - u = -2 * (Real.cos α₂ - Real.cos k₂s) := by
      simp only [torusDisp, torusAngle, disp3D, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one]
      have h2 : (![m₀, m₁, m₂] : Torus3D L) 2 = m₂ := rfl; rw [h2, hα₀_cos, hα₁_cos, hα₂_cos, hk₂s_eq, hcos0]; ring
    rw [hrew, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hα₂_d : |α₂ - k₂s| ≤ v / 2 := abs_le.mpr ⟨by linarith [hα₂_mem.1], by linarith [hα₂_mem.2]⟩; linarith [Real.abs_cos_sub_cos_le α₂ k₂s]
  choose S₂ hS₂_card hS₂_prop using hfiber
  let P : Finset (Torus3D L) := S₀.attach.biUnion fun ⟨m₀, hm₀⟩ => S₁.attach.biUnion fun ⟨m₁, hm₁⟩ => (S₂ m₀ hm₀ m₁ hm₁).image fun m₂ => ![m₀, m₁, m₂]
  refine ⟨P, ?_, fun k hk => ?_⟩
  · have hcard : P.card = ∑ p ∈ S₀.attach, ∑ q ∈ S₁.attach, (S₂ p.1 p.2 q.1 q.2).card := by
      simp only [P]
      rw [Finset.card_biUnion (fun p₁ _ p₂ _ hne => by
        change Disjoint _ _; rw [Finset.disjoint_left]; intro k hk₁ hk₂
        rcases Finset.mem_biUnion.mp hk₁ with ⟨q₁, _, hk₁'⟩; rcases Finset.mem_biUnion.mp hk₂ with ⟨q₂, _, hk₂'⟩
        rcases Finset.mem_image.mp hk₁' with ⟨a, _, rfl⟩; rcases Finset.mem_image.mp hk₂' with ⟨b, _, hEq⟩
        exact hne (Subtype.ext (by simpa using (congrFun hEq 0).symm)))]
      refine Finset.sum_congr rfl (fun p _ => ?_)
      rw [Finset.card_biUnion (fun q₁ _ q₂ _ hne => by
        change Disjoint _ _; rw [Finset.disjoint_left]; intro k hk₁ hk₂
        rcases Finset.mem_image.mp hk₁ with ⟨a, _, rfl⟩; rcases Finset.mem_image.mp hk₂ with ⟨b, _, hEq⟩
        exact hne (Subtype.ext (by simpa using (congrFun hEq 1).symm)))]
      exact Finset.sum_congr rfl (fun q _ => Finset.card_image_of_injective _ (fun x y hxy => by have h2 := congrFun hxy 2; exact h2))
    rw [hcard, Nat.cast_sum]
    have hlow : ∀ p ∈ S₀.attach, (S₁.card : ℝ) * (v * (L : ℝ) / (4 * Real.pi)) ≤
        ((∑ q ∈ S₁.attach, (S₂ p.1 p.2 q.1 q.2).card : ℕ) : ℝ) := fun p _ => by
      rw [Nat.cast_sum]; exact (Finset.sum_le_sum (fun q _ => hS₂_card p.1 p.2 q.1 q.2)).trans_eq' (by simp [Finset.sum_const, nsmul_eq_mul])
    have hsum_ge : (S₀.card : ℝ) * ((S₁.card : ℝ) * (v * (L : ℝ) / (4 * Real.pi))) ≤
        ∑ p ∈ S₀.attach, ((∑ q ∈ S₁.attach, (S₂ p.1 p.2 q.1 q.2).card : ℕ) : ℝ) :=
      (Finset.sum_le_sum hlow).trans_eq' (by simp [Finset.sum_const, nsmul_eq_mul])
    have h01 : patchR1 δ * (L : ℝ) / (2 * Real.pi) ≤ (S₀.card : ℝ) ∧
        patchR1 δ * (L : ℝ) / (2 * Real.pi) ≤ (S₁.card : ℝ) := by
      have hlen : ((patchTheta0 u + patchR1 δ) - (patchTheta0 u - patchR1 δ)) * (L : ℝ) / (4 * Real.pi) = patchR1 δ * (L : ℝ) / (2 * Real.pi) := by ring
      rw [hlen] at hS₀_card hS₁_card; exact ⟨hS₀_card, hS₁_card⟩
    have hfac_nn : 0 ≤ patchR1 δ * (L : ℝ) / (2 * Real.pi) := by positivity
    have hfac2_nn : 0 ≤ v * (L : ℝ) / (4 * Real.pi) := by positivity
    refine le_trans ?_ hsum_ge
    rw [show ((patchR1 δ) ^ 2 / (16 * Real.pi ^ 3)) * v * (L : ℝ) ^ 3 =
      (patchR1 δ * (L : ℝ) / (2 * Real.pi)) * ((patchR1 δ * (L : ℝ) / (2 * Real.pi)) * (v * (L : ℝ) / (4 * Real.pi))) by ring]
    exact mul_le_mul h01.1 (mul_le_mul_of_nonneg_right h01.2 hfac2_nn) (mul_nonneg hfac_nn hfac2_nn) (Nat.cast_nonneg _)
  · rcases Finset.mem_biUnion.mp hk with ⟨⟨m₀, hm₀⟩, _, hk1⟩
    rcases Finset.mem_biUnion.mp hk1 with ⟨⟨m₁, hm₁⟩, _, hk2⟩; rcases Finset.mem_image.mp hk2 with ⟨m₂, hm₂, rfl⟩
    obtain ⟨hdisp, α₂, hα₂_mem, hα₂_cos, hα₂_shift⟩ := hS₂_prop m₀ hm₀ m₁ hm₁ m₂ hm₂; obtain ⟨α₀, hα₀_mem, hα₀_cos, hα₀_shift⟩ := hS₀_mem m₀ hm₀
    obtain ⟨α₁, hα₁_mem, hα₁_cos, hα₁_shift⟩ := hS₁_mem m₁ hm₁; refine ⟨hdisp, fun j => ?_⟩
    fin_cases j
    · exact ⟨α₀, ⟨by linarith [hα₀_mem.1, patchR_pos hδ0], by linarith [hα₀_mem.2, patchR_pos hδ0]⟩, hα₀_cos, hα₀_shift⟩
    · exact ⟨α₁, ⟨by linarith [hα₁_mem.1, patchR_pos hδ0], by linarith [hα₁_mem.2, patchR_pos hδ0]⟩, hα₁_cos, hα₁_shift⟩
    · exact ⟨α₂, hα₂_mem, hα₂_cos, hα₂_shift⟩

/-! ## Section 3: Self-Consistent Fixed Point `r = A ⟨R⟩_L` & Infinite-Volume Limit -/

private lemma banach_fixedPoint_on_closed {S : Set ℂ} (hS : IsClosed S) {r₀ : ℂ} (hr₀ : r₀ ∈ S) {f : ℂ → ℂ} (hmap : ∀ r ∈ S, f r ∈ S)
    (hcon : ∀ r₁ ∈ S, ∀ r₂ ∈ S, ‖f r₁ - f r₂‖ ≤ (1 / 2 : ℝ) * ‖r₁ - r₂‖) :
    ∃! r, r ∈ S ∧ f r = r := by
  let seq : ℕ → ℂ := fun n => f^[n] r₀
  have hmem : ∀ n : ℕ, seq n ∈ S := fun n => by
    induction n with
    | zero => exact hr₀
    | succ k ih => simpa [seq, Function.iterate_succ_apply'] using hmap _ ih
  have hstep : ∀ n : ℕ, ‖seq (n + 1) - seq n‖ ≤ ‖f r₀ - r₀‖ * (1 / 2 : ℝ) ^ n := fun n => by
    induction n with
    | zero => simp [seq]
    | succ k ih =>
      have h1 := hcon _ (hmem (k + 1)) _ (hmem k); have hs1 : seq (k + 1 + 1) = f (seq (k + 1)) := Function.iterate_succ_apply' f (k + 1) r₀
      have hs2 : seq (k + 1) = f (seq k) := Function.iterate_succ_apply' f k r₀
      calc ‖seq (k + 1 + 1) - seq (k + 1)‖ = ‖f (seq (k + 1)) - f (seq k)‖ := by rw [hs1, hs2]
        _ ≤ (1 / 2 : ℝ) * ‖seq (k + 1) - seq k‖ := h1
        _ ≤ (1 / 2 : ℝ) * (‖f r₀ - r₀‖ * (1 / 2 : ℝ) ^ k) := mul_le_mul_of_nonneg_left ih (by norm_num)
        _ = ‖f r₀ - r₀‖ * (1 / 2 : ℝ) ^ (k + 1) := by rw [pow_succ]; ring
  have hcauchy : CauchySeq seq :=
    cauchySeq_of_le_geometric (1 / 2 : ℝ) ‖f r₀ - r₀‖ (by norm_num) (fun n => by simpa [dist_eq_norm, norm_sub_rev] using hstep n)
  obtain ⟨r, hr_lim⟩ := cauchySeq_tendsto_of_complete hcauchy; have hr_mem : r ∈ S := hS.mem_of_tendsto hr_lim (Filter.Eventually.of_forall hmem)
  have hf_eq : f r = r := by
    have h1 : Tendsto (fun n => f (seq n)) atTop (𝓝 (f r)) := by
      rw [Metric.tendsto_atTop] at hr_lim ⊢; intro ε hε; obtain ⟨N, hN⟩ := hr_lim ε hε; refine ⟨N, fun n hn => ?_⟩
      have hn' := hN n hn; rw [dist_eq_norm] at hn' ⊢; exact lt_of_le_of_lt (hcon _ (hmem n) _ hr_mem) (by linarith [norm_nonneg (seq n - r)])
    have h2 : Tendsto (fun n => f (seq n)) atTop (𝓝 r) := (hr_lim.comp (tendsto_add_atTop_nat 1)).congr (fun n => by simp [seq, Function.iterate_succ_apply'])
    exact tendsto_nhds_unique h1 h2
  refine ⟨r, ⟨hr_mem, hf_eq⟩, fun r' ⟨hr'_mem, hr'_eq⟩ => ?_⟩
  have hle : ‖r' - r‖ ≤ (1 / 2 : ℝ) * ‖r' - r‖ :=
    calc ‖r' - r‖ = ‖f r' - f r‖ := by rw [hr'_eq, hf_eq]
      _ ≤ (1 / 2 : ℝ) * ‖r' - r‖ := hcon r' hr'_mem r hr_mem
  have h0 : ‖r' - r‖ = 0 := by linarith [norm_nonneg (r' - r)]
  exact sub_eq_zero.mp (norm_eq_zero.mp h0)

private lemma fixedPoint_dist_le_two_mul {S : Set ℂ} {f g : ℂ → ℂ} {r₁ r₂ : ℂ} (hr₁ : r₁ ∈ S) (hr₂ : r₂ ∈ S) (hf₁ : f r₁ = r₁) (hg₂ : g r₂ = r₂)
    (hcon : ∀ x ∈ S, ∀ y ∈ S, ‖f x - f y‖ ≤ (1 / 2 : ℝ) * ‖x - y‖) :
    ‖r₁ - r₂‖ ≤ 2 * ‖f r₂ - g r₂‖ := by
  have h1 : ‖r₁ - r₂‖ ≤ ‖f r₁ - f r₂‖ + ‖f r₂ - g r₂‖ :=
    calc ‖r₁ - r₂‖ = ‖(f r₁ - f r₂) + (f r₂ - g r₂)‖ := by rw [hf₁, hg₂]; congr 1; ring
      _ ≤ ‖f r₁ - f r₂‖ + ‖f r₂ - g r₂‖ := norm_add_le _ _
  linarith [hcon r₁ hr₁ r₂ hr₂]

/-- Compact rectangle `R_K = {r : |Re r| ≤ M, m ≤ Im r ≤ M}` in the upper half-plane. -/
def startRect (M m : ℝ) : Set ℂ := {r : ℂ | |r.re| ≤ M ∧ m ≤ r.im ∧ r.im ≤ M}

lemma isClosed_startRect (M m : ℝ) : IsClosed (startRect M m) := by
  unfold startRect; have h1 : IsClosed {r : ℂ | |r.re| ≤ M} := isClosed_le (continuous_abs.comp Complex.continuous_re) continuous_const
  have h2 : IsClosed {r : ℂ | m ≤ r.im} := isClosed_le continuous_const Complex.continuous_im
  have h3 : IsClosed {r : ℂ | r.im ≤ M} := isClosed_le Complex.continuous_im continuous_const; exact h1.inter (h2.inter h3)

lemma norm_le_of_mem_startRect {M m : ℝ} (hM : 0 ≤ M) (hm : 0 ≤ m) {r : ℂ} (hr : r ∈ startRect M m) : ‖r‖ ≤ 2 * M := by
  have h1 : |r.re| ≤ M := hr.1; have h2 : |r.im| ≤ M := abs_le.mpr ⟨by linarith [hr.2.1, hr.2.2], hr.2.2⟩; linarith [Complex.norm_le_abs_re_add_abs_im r]

/-- Self-consistent gauge factor `A(r) = 1 + χ(2(a - c)r - t r²)`. -/
def startA (χ a c t : ℝ) (r : ℂ) : ℂ := 1 + (χ : ℂ) * (2 * ((a - c : ℝ) : ℂ) * r - (t : ℂ) * r ^ 2)

/-- Effective spectral parameter `z(r) = E - a + t r`. -/
def startZ (E a t : ℝ) (r : ℂ) : ℂ := ((E - a : ℝ) : ℂ) + (t : ℂ) * r

/-- Finite-torus self-consistent fixed-point map `r ↦ A(r) ⟨R(z(r))⟩_L`. -/
noncomputable def startMapL (L : ℕ) [NeZero L] (χ E a c t : ℝ) (r : ℂ) : ℂ := startA χ a c t r * torusMeanR L (startZ E a t r)

/-- Infinite-volume self-consistent fixed-point map `r ↦ A(r) g(z(r))`. -/
noncomputable def startMapInf (χ E a c t : ℝ) (r : ℂ) : ℂ := startA χ a c t r * freeGreenZero (startZ E a t r)

lemma torusMeanR_lipschitz (L : ℕ) [NeZero L] {C₀ v₀ : ℝ} (hC0 : 0 ≤ C₀) (hb0 : ∀ s : ℝ, 0 ≤ s → ‖bessel1D 0 s‖ ≤ C₀ * (1 + s) ^ (-(1 : ℝ) / 2))
    (hv₀ : 0 < v₀) {z₁ z₂ : ℂ} (hz₁ : v₀ ≤ z₁.im) (hz₂ : v₀ ≤ z₂.im) :
    ‖torusMeanR L z₁ - torusMeanR L z₂‖ ≤ (3 * C₀ ^ 3 * v₀ ^ (-(1 / 2 : ℝ)) + 24 * Real.pi / ((L : ℝ) * v₀ ^ 3)) * ‖z₁ - z₂‖ := by
  by_cases heq : z₁ = z₂
  · subst heq; simp
  · have hres_sub : ∀ k : Fin 3 → ℝ, ((disp3D k : ℂ) - z₁)⁻¹ - ((disp3D k : ℂ) - z₂)⁻¹ =
        (z₁ - z₂) * (((disp3D k : ℂ) - z₁)⁻¹ * ((disp3D k : ℂ) - z₂)⁻¹) := fun k => by
      have hne1 : (disp3D k : ℂ) - z₁ ≠ 0 := fun h => by have := congrArg Complex.im h; simp at this; linarith
      have hne2 : (disp3D k : ℂ) - z₂ ≠ 0 := fun h => by have := congrArg Complex.im h; simp at this; linarith
      field_simp [hne1, hne2]; ring
    have htor : torusMeanR L z₁ - torusMeanR L z₂ =
        (z₁ - z₂) * torusAvg L (fun k => torusRes L z₁ k * torusRes L z₂ k) := by
      unfold torusMeanR torusAvg torusRes
      calc ((L : ℂ) ^ 3)⁻¹ * ∑ k : Torus3D L, ((torusDisp L k : ℂ) - z₁)⁻¹ -
            ((L : ℂ) ^ 3)⁻¹ * ∑ k : Torus3D L, ((torusDisp L k : ℂ) - z₂)⁻¹
          = ((L : ℂ) ^ 3)⁻¹ * ∑ k : Torus3D L, (((torusDisp L k : ℂ) - z₁)⁻¹ - ((torusDisp L k : ℂ) - z₂)⁻¹) := by rw [← mul_sub, ← Finset.sum_sub_distrib]
        _ = ((L : ℂ) ^ 3)⁻¹ * ∑ k : Torus3D L,
              (z₁ - z₂) * (((torusDisp L k : ℂ) - z₁)⁻¹ * ((torusDisp L k : ℂ) - z₂)⁻¹) := by
            congr 1; exact Finset.sum_congr rfl (fun k _ => hres_sub (torusAngle L k))
        _ = (z₁ - z₂) * (((L : ℂ) ^ 3)⁻¹ * ∑ k : Torus3D L,
              ((torusDisp L k : ℂ) - z₁)⁻¹ * ((torusDisp L k : ℂ) - z₂)⁻¹) := by
            rw [← Finset.mul_sum]; ring
    have hcont_sub : freeGreenZero z₁ - freeGreenZero z₂ =
        (z₁ - z₂) * contAvg3D (fun k => ((disp3D k : ℂ) - z₁)⁻¹ * ((disp3D k : ℂ) - z₂)⁻¹) := by
      rw [freeGreenZero_fourier (lt_of_lt_of_le hv₀ hz₁), freeGreenZero_fourier (lt_of_lt_of_le hv₀ hz₂)]
      have hc : ∀ w : ℂ, v₀ ≤ w.im → Continuous (fun k : Fin 3 → ℝ => ((disp3D k : ℂ) - w)⁻¹) := fun w hw =>
        Continuous.inv₀ ((Complex.continuous_ofReal.comp (by unfold disp3D; fun_prop)).sub continuous_const)
          (fun k h => by have := congrArg Complex.im h; simp at this; linarith)
      rw [contAvg3D_sub (hc z₁ hz₁) (hc z₂ hz₂), contAvg3D_const_mul]; congr 1; funext k; exact hres_sub k
    have hcont_bd : ‖contAvg3D (fun k => ((disp3D k : ℂ) - z₁)⁻¹ * ((disp3D k : ℂ) - z₂)⁻¹)‖ ≤
        3 * C₀ ^ 3 * v₀ ^ (-(1 / 2 : ℝ)) := by
      have h1 := freeGreenZero_lipschitz hC0 hb0 hv₀ hz₁ hz₂; rw [hcont_sub, norm_mul] at h1
      have hpos : 0 < ‖z₁ - z₂‖ := norm_pos_iff.mpr (sub_ne_zero.mpr heq); nlinarith
    have hgrid := torusAvg_res_mul_sub_contAvg_le L hv₀ hz₁ hz₂
    have havg_bd : ‖torusAvg L (fun k => torusRes L z₁ k * torusRes L z₂ k)‖ ≤
        3 * C₀ ^ 3 * v₀ ^ (-(1 / 2 : ℝ)) + 24 * Real.pi / ((L : ℝ) * v₀ ^ 3) := by
      have htri := norm_add_le
        (torusAvg L (fun k => torusRes L z₁ k * torusRes L z₂ k) - contAvg3D (fun k => ((disp3D k : ℂ) - z₁)⁻¹ * ((disp3D k : ℂ) - z₂)⁻¹))
        (contAvg3D (fun k => ((disp3D k : ℂ) - z₁)⁻¹ * ((disp3D k : ℂ) - z₂)⁻¹))
      rw [sub_add_cancel] at htri; linarith
    rw [htor, norm_mul, mul_comm ‖z₁ - z₂‖]; exact mul_le_mul_of_nonneg_right havg_bd (norm_nonneg _)

/-- Existence and uniqueness of the finite-torus self-consistent fixed point `r = A ⟨R⟩_L`
uniformly across ALL `E ∈ [-(6 - 2δ), 6 - 2δ]` including `E = 0`. -/
theorem startSelfConsistent_exists_unique {C₀ δ M_R m_R : ℝ} (hC0 : 0 ≤ C₀) (hb0 : ∀ s : ℝ, 0 ≤ s → ‖bessel1D 0 s‖ ≤ C₀ * (1 + s) ^ (-(1 : ℝ) / 2))
    (hδ0 : 0 < δ) (hM : 4 * C₀ ^ 3 + 1 ≤ M_R) (hm0 : 0 < m_R)
    (hm_ub : 2 * m_R ≤ (patchR1 δ) ^ 2 / (4 * Real.pi ^ 3)) (hmM : 2 * m_R ≤ M_R)
    (L : ℕ) [NeZero L] {χ E a c t : ℝ} (hχ : χ = 0 ∨ χ = 1) (ht0 : 0 < t)
    (hE : |E| ≤ 6 - 2 * δ) (ha_shift : |a| + 2 * t * M_R ≤ δ) (ht_patch : t * M_R ≤ patchR δ)
    (hA_small : 4 * |a - c| * M_R + 4 * t * M_R ^ 2 ≤ min (m_R / (4 * (2 * C₀ ^ 3 + 1))) (1 / 8))
    (hgrid_val : 12 * Real.pi / ((L : ℝ) * (t * m_R) ^ 2) ≤ min (m_R / 4) (1 / 4))
    (hlip_small : 2 * (3 * C₀ ^ 3 * (t * m_R) ^ (-(1 / 2 : ℝ)) + 24 * Real.pi / ((L : ℝ) * (t * m_R) ^ 3)) * t +
      (2 * |a - c| + 4 * t * M_R) * (2 * C₀ ^ 3 + 1) ≤ 1 / 2) :
    ∃! r, r ∈ startRect M_R m_R ∧ startMapL L χ E a c t r = r := by
  have hMpos : 0 < M_R := by linarith [pow_nonneg hC0 3]
  have hχ_le : |χ| ≤ 1 := by rcases hχ with rfl | rfl <;> norm_num
  have hA_diff : ∀ r ∈ startRect M_R m_R, ‖startA χ a c t r - 1‖ ≤ 4 * |a - c| * M_R + 4 * t * M_R ^ 2 := fun r hr => by
    have hrn := norm_le_of_mem_startRect (le_of_lt hMpos) (le_of_lt hm0) hr
    unfold startA; rw [add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have h1 : ‖2 * ((a - c : ℝ) : ℂ) * r - (t : ℂ) * r ^ 2‖ ≤ 4 * |a - c| * M_R + 4 * t * M_R ^ 2 := by
      refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs]; nlinarith [abs_nonneg (a - c)]
      · rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (le_of_lt ht0)]
        have hsq : ‖r‖ ^ 2 ≤ (2 * M_R) ^ 2 := pow_le_pow_left₀ (norm_nonneg r) hrn 2; nlinarith
    exact (mul_le_mul_of_nonneg_right hχ_le (norm_nonneg _)).trans (by linarith)
  have hA_bd : ∀ r ∈ startRect M_R m_R, ‖startA χ a c t r‖ ≤ 2 := fun r hr => by
    have h1 := (hA_diff r hr).trans (le_trans hA_small (min_le_right _ _))
    have h2 := norm_add_le (startA χ a c t r - 1) 1; rw [sub_add_cancel, norm_one] at h2; linarith
  have hZ_props : ∀ r ∈ startRect M_R m_R, |(startZ E a t r).re| ≤ 6 - δ ∧
      t * m_R ≤ (startZ E a t r).im ∧ (startZ E a t r).im ≤ patchR δ := fun r hr => by
    have hre : (startZ E a t r).re = E - a + t * r.re := by simp [startZ]
    have him : (startZ E a t r).im = t * r.im := by simp [startZ]
    refine ⟨?_, by rw [him]; nlinarith [hr.2.1], by rw [him]; nlinarith [hr.2.2]⟩; rw [hre]
    have h1 : |E - a + t * r.re| ≤ |E| + |a| + t * |r.re| := by
      calc |E - a + t * r.re| ≤ |E - a| + |t * r.re| := abs_add_le _ _
        _ ≤ (|E| + |a|) + t * |r.re| := add_le_add (abs_sub E a) (by rw [abs_mul, abs_of_pos ht0])
        _ = _ := by ring
    nlinarith [hr.1]
  have hR_bd : ∀ r ∈ startRect M_R m_R, ‖torusMeanR L (startZ E a t r)‖ ≤ 2 * C₀ ^ 3 + 1 := fun r hr => by
    have hz := hZ_props r hr; have hzim : 0 < (startZ E a t r).im := lt_of_lt_of_le (mul_pos ht0 hm0) hz.2.1
    have hgrid := (torusMeanR_sub_freeGreenZero_le L hzim).trans (by
      have hsq : (t * m_R) ^ 2 ≤ (startZ E a t r).im ^ 2 := pow_le_pow_left₀ (le_of_lt (mul_pos ht0 hm0)) hz.2.1 2
      exact (div_le_div_of_nonneg_left (by positivity) (mul_pos (Nat.cast_pos.mpr (NeZero.pos L)) (by positivity))
        (mul_le_mul_of_nonneg_left hsq (Nat.cast_nonneg L))).trans (le_trans hgrid_val (min_le_right _ _)))
    have hg := freeGreenZero_norm_le hb0 (le_of_lt hzim)
    have htri := norm_add_le (torusMeanR L (startZ E a t r) - freeGreenZero (startZ E a t r)) (freeGreenZero (startZ E a t r))
    rw [sub_add_cancel] at htri; linarith
  refine banach_fixedPoint_on_closed (isClosed_startRect M_R m_R)
    (r₀ := Complex.I * (m_R : ℂ)) (by simp [startRect, le_of_lt hMpos]; linarith) ?_ ?_
  · intro r hr
    have hz := hZ_props r hr; have hzim : 0 < (startZ E a t r).im := lt_of_lt_of_le (mul_pos ht0 hm0) hz.2.1
    have hgrid : ‖torusMeanR L (startZ E a t r) - freeGreenZero (startZ E a t r)‖ ≤ min (m_R / 4) (1 / 4) := by
      refine (torusMeanR_sub_freeGreenZero_le L hzim).trans (le_trans ?_ hgrid_val)
      exact div_le_div_of_nonneg_left (by positivity) (mul_pos (Nat.cast_pos.mpr (NeZero.pos L)) (by positivity))
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (le_of_lt (mul_pos ht0 hm0)) hz.2.1 2) (Nat.cast_nonneg L))
    have hdiff : ‖startMapL L χ E a c t r - freeGreenZero (startZ E a t r)‖ ≤ m_R / 2 := by
      unfold startMapL
      rw [show startA χ a c t r * torusMeanR L (startZ E a t r) - freeGreenZero (startZ E a t r) =
        (startA χ a c t r - 1) * torusMeanR L (startZ E a t r) +
        (torusMeanR L (startZ E a t r) - freeGreenZero (startZ E a t r)) by ring]
      have h1 : ‖startA χ a c t r - 1‖ * ‖torusMeanR L (startZ E a t r)‖ ≤ m_R / 4 := by
        have hA1 := (hA_diff r hr).trans (le_trans hA_small (min_le_left _ _))
        have hpos : 0 < 2 * C₀ ^ 3 + 1 := by linarith [pow_nonneg hC0 3]
        exact (mul_le_mul hA1 (hR_bd r hr) (norm_nonneg _) (by positivity)).trans_eq
          (by field_simp [ne_of_gt hpos])
      calc _ ≤ ‖(startA χ a c t r - 1) * torusMeanR L (startZ E a t r)‖ +
            ‖torusMeanR L (startZ E a t r) - freeGreenZero (startZ E a t r)‖ := norm_add_le _ _
        _ ≤ m_R / 4 + m_R / 4 := add_le_add (by rwa [norm_mul]) (hgrid.trans (min_le_left _ _))
        _ = m_R / 2 := by ring
    have hg_bd := freeGreenZero_norm_le hb0 (le_of_lt hzim)
    have hg_im : 2 * m_R ≤ (freeGreenZero (startZ E a t r)).im := by
      have hz_eq : startZ E a t r = ((startZ E a t r).re : ℂ) + Complex.I * ((startZ E a t r).im : ℂ) := by apply Complex.ext <;> simp
      rw [hz_eq]; exact hm_ub.trans (freeGreenZero_im_lower_bound hδ0 hz.1 hzim hz.2.2)
    have hre_d := (Complex.abs_re_le_norm (startMapL L χ E a c t r - freeGreenZero (startZ E a t r))).trans hdiff
    have him_d := (Complex.abs_im_le_norm (startMapL L χ E a c t r - freeGreenZero (startZ E a t r))).trans hdiff
    have hgre := (Complex.abs_re_le_norm _).trans hg_bd; have hgim := (Complex.abs_im_le_norm _).trans hg_bd
    simp only [Complex.sub_re, Complex.sub_im, abs_le] at hre_d him_d hgre hgim; refine ⟨abs_le.mpr ⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  · intro r₁ hr₁ r₂ hr₂
    unfold startMapL
    rw [show startA χ a c t r₁ * torusMeanR L (startZ E a t r₁) - startA χ a c t r₂ * torusMeanR L (startZ E a t r₂) =
      (startA χ a c t r₁ - startA χ a c t r₂) * torusMeanR L (startZ E a t r₁) +
      startA χ a c t r₂ * (torusMeanR L (startZ E a t r₁) - torusMeanR L (startZ E a t r₂)) by ring]
    have hA_lip : ‖startA χ a c t r₁ - startA χ a c t r₂‖ ≤ (2 * |a - c| + 4 * t * M_R) * ‖r₁ - r₂‖ := by
      unfold startA
      rw [show (1 + (χ : ℂ) * (2 * ((a - c : ℝ) : ℂ) * r₁ - (t : ℂ) * r₁ ^ 2)) -
          (1 + (χ : ℂ) * (2 * ((a - c : ℝ) : ℂ) * r₂ - (t : ℂ) * r₂ ^ 2)) =
          (χ : ℂ) * (2 * ((a - c : ℝ) : ℂ) - (t : ℂ) * (r₁ + r₂)) * (r₁ - r₂) by ring,
        norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have hfac : ‖2 * ((a - c : ℝ) : ℂ) - (t : ℂ) * (r₁ + r₂)‖ ≤ 2 * |a - c| + 4 * t * M_R := by
        refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
        · rw [norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs]
        · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (le_of_lt ht0)]
          have hr12 := (norm_add_le r₁ r₂).trans (add_le_add
            (norm_le_of_mem_startRect (le_of_lt hMpos) (le_of_lt hm0) hr₁)
            (norm_le_of_mem_startRect (le_of_lt hMpos) (le_of_lt hm0) hr₂))
          nlinarith
      exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right hχ_le (norm_nonneg _)).trans (by linarith)) (norm_nonneg _)
    have hZ_diff : ‖startZ E a t r₁ - startZ E a t r₂‖ = t * ‖r₁ - r₂‖ := by
      unfold startZ; rw [show (((E - a : ℝ) : ℂ) + (t : ℂ) * r₁) - (((E - a : ℝ) : ℂ) + (t : ℂ) * r₂) = (t : ℂ) * (r₁ - r₂) by ring,
        norm_mul, Complex.norm_real, Real.norm_of_nonneg (le_of_lt ht0)]
    have hR_lip := torusMeanR_lipschitz L hC0 hb0 (mul_pos ht0 hm0) (hZ_props r₁ hr₁).2.1 (hZ_props r₂ hr₂).2.1; rw [hZ_diff] at hR_lip
    have hterm1 : ‖(startA χ a c t r₁ - startA χ a c t r₂) * torusMeanR L (startZ E a t r₁)‖ ≤
        (2 * |a - c| + 4 * t * M_R) * (2 * C₀ ^ 3 + 1) * ‖r₁ - r₂‖ := by
      rw [norm_mul]
      calc _ ≤ ((2 * |a - c| + 4 * t * M_R) * ‖r₁ - r₂‖) * (2 * C₀ ^ 3 + 1) :=
          mul_le_mul hA_lip (hR_bd r₁ hr₁) (norm_nonneg _) (mul_nonneg (by positivity) (norm_nonneg _))
        _ = _ := by ring
    have hterm2 : ‖startA χ a c t r₂ * (torusMeanR L (startZ E a t r₁) - torusMeanR L (startZ E a t r₂))‖ ≤
        2 * (3 * C₀ ^ 3 * (t * m_R) ^ (-(1 / 2 : ℝ)) + 24 * Real.pi / ((L : ℝ) * (t * m_R) ^ 3)) * t * ‖r₁ - r₂‖ := by
      rw [norm_mul]
      calc _ ≤ 2 * ((3 * C₀ ^ 3 * (t * m_R) ^ (-(1 / 2 : ℝ)) + 24 * Real.pi / ((L : ℝ) * (t * m_R) ^ 3)) * (t * ‖r₁ - r₂‖)) :=
          mul_le_mul (hA_bd r₂ hr₂) hR_lip (norm_nonneg _) (by norm_num)
        _ = _ := by ring
    calc _ ≤ ‖(startA χ a c t r₁ - startA χ a c t r₂) * torusMeanR L (startZ E a t r₁)‖ +
          ‖startA χ a c t r₂ * (torusMeanR L (startZ E a t r₁) - torusMeanR L (startZ E a t r₂))‖ := norm_add_le _ _
      _ ≤ ((2 * (3 * C₀ ^ 3 * (t * m_R) ^ (-(1 / 2 : ℝ)) + 24 * Real.pi / ((L : ℝ) * (t * m_R) ^ 3)) * t) +
          (2 * |a - c| + 4 * t * M_R) * (2 * C₀ ^ 3 + 1)) * ‖r₁ - r₂‖ := by linarith
      _ ≤ (1 / 2 : ℝ) * ‖r₁ - r₂‖ := mul_le_mul_of_nonneg_right hlip_small (norm_nonneg _)

/-- Energy Lipschitz estimate `‖r(E₁) - r(E₂)‖ ≤ C t^{-1/2} |E₁ - E₂|` for the self-consistent solution.
-/
theorem startSelfConsistent_lipschitz_energy {C₀ M_R m_R : ℝ} (hC0 : 0 ≤ C₀) (hb0 : ∀ s : ℝ, 0 ≤ s → ‖bessel1D 0 s‖ ≤ C₀ * (1 + s) ^ (-(1 : ℝ) / 2))
    (hm0 : 0 < m_R) (L : ℕ) [NeZero L] {χ E₁ E₂ a c t : ℝ} (ht0 : 0 < t)
    {r₁ r₂ : ℂ} (hr₁ : r₁ ∈ startRect M_R m_R) (hr₂ : r₂ ∈ startRect M_R m_R)
    (hfix₁ : startMapL L χ E₁ a c t r₁ = r₁) (hfix₂ : startMapL L χ E₂ a c t r₂ = r₂)
    (hA_bd : ‖startA χ a c t r₂‖ ≤ 2)
    (hcon : ∀ x ∈ startRect M_R m_R, ∀ y ∈ startRect M_R m_R, ‖startMapL L χ E₁ a c t x - startMapL L χ E₁ a c t y‖ ≤ (1 / 2 : ℝ) * ‖x - y‖) :
    ‖r₁ - r₂‖ ≤ 4 * (3 * C₀ ^ 3 * (t * m_R) ^ (-(1 / 2 : ℝ)) + 24 * Real.pi / ((L : ℝ) * (t * m_R) ^ 3)) * |E₁ - E₂| := by
  have h1 := fixedPoint_dist_le_two_mul hr₁ hr₂ hfix₁ hfix₂ hcon
  have h2 : ‖startMapL L χ E₁ a c t r₂ - startMapL L χ E₂ a c t r₂‖ ≤
      2 * (3 * C₀ ^ 3 * (t * m_R) ^ (-(1 / 2 : ℝ)) + 24 * Real.pi / ((L : ℝ) * (t * m_R) ^ 3)) * |E₁ - E₂| := by
    unfold startMapL; rw [← mul_sub, norm_mul]
    have hZ_im₁ : t * m_R ≤ (startZ E₁ a t r₂).im := by simp [startZ]; nlinarith [hr₂.2.1]
    have hZ_im₂ : t * m_R ≤ (startZ E₂ a t r₂).im := by simp [startZ]; nlinarith [hr₂.2.1]
    have hZ_diff : ‖startZ E₁ a t r₂ - startZ E₂ a t r₂‖ = |E₁ - E₂| := by
      unfold startZ
      rw [show (((E₁ - a : ℝ) : ℂ) + (t : ℂ) * r₂) - (((E₂ - a : ℝ) : ℂ) + (t : ℂ) * r₂) = ((E₁ - E₂ : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_real, Real.norm_eq_abs]
    have hR := torusMeanR_lipschitz L hC0 hb0 (mul_pos ht0 hm0) hZ_im₁ hZ_im₂; rw [hZ_diff] at hR
    calc _ ≤ 2 * ((3 * C₀ ^ 3 * (t * m_R) ^ (-(1 / 2 : ℝ)) + 24 * Real.pi / ((L : ℝ) * (t * m_R) ^ 3)) * |E₁ - E₂|) :=
        mul_le_mul hA_bd hR (norm_nonneg _) (by norm_num)
      _ = _ := by ring
  linarith

/-- Closeness of the finite-torus fixed point `r_L` to the infinite-volume fixed point `r_∞`:
`‖r_L - r_∞‖ ≤ 48π / (L t² m_R²)`. -/
theorem startSelfConsistent_torus_close_infVol {M_R m_R : ℝ} (hm0 : 0 < m_R) (L : ℕ) [NeZero L] {χ E a c t : ℝ} (ht0 : 0 < t)
    {rL rInf : ℂ} (hrL : rL ∈ startRect M_R m_R) (hrInf : rInf ∈ startRect M_R m_R)
    (hfixL : startMapL L χ E a c t rL = rL) (hfixInf : startMapInf χ E a c t rInf = rInf)
    (hA_bd : ‖startA χ a c t rInf‖ ≤ 2)
    (hcon : ∀ x ∈ startRect M_R m_R, ∀ y ∈ startRect M_R m_R, ‖startMapL L χ E a c t x - startMapL L χ E a c t y‖ ≤ (1 / 2 : ℝ) * ‖x - y‖) :
    ‖rL - rInf‖ ≤ 48 * Real.pi / ((L : ℝ) * (t * m_R) ^ 2) := by
  have h1 := fixedPoint_dist_le_two_mul hrL hrInf hfixL hfixInf hcon
  have hzim : t * m_R ≤ (startZ E a t rInf).im := by simp [startZ]; nlinarith [hrInf.2.1]
  have hgrid := (torusMeanR_sub_freeGreenZero_le L (lt_of_lt_of_le (mul_pos ht0 hm0) hzim)).trans
    (div_le_div_of_nonneg_left (by positivity) (mul_pos (Nat.cast_pos.mpr (NeZero.pos L)) (by positivity))
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (le_of_lt (mul_pos ht0 hm0)) hzim 2) (Nat.cast_nonneg L)))
  have h2 : ‖startMapL L χ E a c t rInf - startMapInf χ E a c t rInf‖ ≤
      24 * Real.pi / ((L : ℝ) * (t * m_R) ^ 2) := by
    unfold startMapL startMapInf; rw [← mul_sub, norm_mul]
    calc _ ≤ 2 * (12 * Real.pi / ((L : ℝ) * (t * m_R) ^ 2)) := mul_le_mul hA_bd hgrid (norm_nonneg _) (by norm_num)
      _ = 24 * Real.pi / ((L : ℝ) * (t * m_R) ^ 2) := by ring
  have h48 : 2 * (24 * Real.pi / ((L : ℝ) * (t * m_R) ^ 2)) = 48 * Real.pi / ((L : ℝ) * (t * m_R) ^ 2) := by ring
  linarith

/-! ## Section 4: Exact Ward Normalization, `Re K ≤ 0.6 I`, `‖(I + K)/2‖ ≤ 0.9` & Schur Preservation -/

/-- Gauged resolvent kernel `W(d) = A G^L(d) - χ r δ_{d,0}`. -/
noncomputable def startWKernel (L : ℕ) [NeZero L] (χ E a c t : ℝ) (r : ℂ) (d : Torus3D L) : ℂ :=
  startA χ a c t r * torusFreeGreen3D L (startZ E a t r) d - if d = 0 then (χ : ℂ) * r else 0

/-- Scaled kernel `h(d) = √t W(d)`. -/
noncomputable def startHKernel (L : ℕ) [NeZero L] (χ E a c t : ℝ) (r : ℂ) (d : Torus3D L) : ℂ := (Real.sqrt t : ℂ) * startWKernel L χ E a c t r d

/-- Complex-squared kernel `K(d) = h(d)²`. -/
noncomputable def startKKernel (L : ℕ) [NeZero L] (χ E a c t : ℝ) (r : ℂ) (d : Torus3D L) : ℂ := (startHKernel L χ E a c t r d) ^ 2

/-- Positive Ward kernel `F(d) = |h(d)|²`. -/
noncomputable def startFKernel (L : ℕ) [NeZero L] (χ E a c t : ℝ) (r : ℂ) (d : Torus3D L) : ℂ := ((‖startHKernel L χ E a c t r d‖ ^ 2 : ℝ) : ℂ)

/-- Matrix `K_{xy} = h_{xy}²` on `Torus3D L`. -/
noncomputable def startKMat (L : ℕ) [NeZero L] (χ E a c t : ℝ) (r : ℂ) : Matrix (Torus3D L) (Torus3D L) ℂ :=
  Matrix.of fun x y => startKKernel L χ E a c t r (x - y)

/-- Stochastic Ward matrix `F_{xy} = |h_{xy}|²` on `Torus3D L`. -/
noncomputable def startFMat (L : ℕ) [NeZero L] (χ E a c t : ℝ) (r : ℂ) : Matrix (Torus3D L) (Torus3D L) ℂ :=
  Matrix.of fun x y => startFKernel L χ E a c t r (x - y)

/-- Conductance weight `p = Im r / |A|`. -/
noncomputable def startP (χ a c t : ℝ) (r : ℂ) : ℝ := r.im / ‖startA χ a c t r‖

lemma im_div_startA_eq (χ a c t : ℝ) (r : ℂ) : (r / startA χ a c t r).im = (1 + χ * t * ‖r‖ ^ 2) * r.im / ‖startA χ a c t r‖ ^ 2 := by
  rw [div_eq_mul_inv, Complex.mul_im, Complex.inv_re, Complex.inv_im, Complex.normSq_eq_norm_sq]
  have h1 : r.re * (-(startA χ a c t r).im / ‖startA χ a c t r‖ ^ 2) +
      r.im * ((startA χ a c t r).re / ‖startA χ a c t r‖ ^ 2) =
      (r.im * (startA χ a c t r).re - r.re * (startA χ a c t r).im) / ‖startA χ a c t r‖ ^ 2 := by ring
  rw [h1]; congr 1
  have hnsq : ‖r‖ ^ 2 = r.re ^ 2 + r.im ^ 2 := by rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  rw [hnsq]; simp [startA, sq]; ring

/-- Exact Ward normalization identity `t |A|² ⟨|R|²⟩_L = 1 + χ t |r|²`. -/
theorem start_ward_norm_eq (L : ℕ) [NeZero L] {χ E a c t : ℝ} {r : ℂ} (hrim : 0 < r.im) (hA0 : startA χ a c t r ≠ 0) (hfix : startMapL L χ E a c t r = r) :
    t * ‖startA χ a c t r‖ ^ 2 *
      (((L : ℝ) ^ 3)⁻¹ * ∑ k : Torus3D L, ‖torusRes L (startZ E a t r) k‖ ^ 2) =
      1 + χ * t * ‖r‖ ^ 2 := by
  have hmean : torusMeanR L (startZ E a t r) = r / startA χ a c t r := by unfold startMapL at hfix; exact eq_div_of_mul_eq hA0 (by rwa [mul_comm])
  have him_lhs : (torusMeanR L (startZ E a t r)).im =
      t * r.im * (((L : ℝ) ^ 3)⁻¹ * ∑ k : Torus3D L, ‖torusRes L (startZ E a t r) k‖ ^ 2) := by
    unfold torusMeanR torusAvg; rw [show ((L : ℂ) ^ 3)⁻¹ = ((((L : ℝ) ^ 3)⁻¹ : ℝ) : ℂ) by push_cast; rfl, Complex.im_ofReal_mul, Complex.im_sum]
    have hterm : ∀ k : Torus3D L, (torusRes L (startZ E a t r) k).im =
        t * r.im * ‖torusRes L (startZ E a t r) k‖ ^ 2 := fun k => by
      unfold torusRes; rw [Complex.inv_im, norm_inv, inv_pow, Complex.normSq_eq_norm_sq]
      have hz : ((torusDisp L k : ℂ) - startZ E a t r).im = -(t * r.im) := by simp [startZ]
      rw [hz]; ring
    simp_rw [hterm, ← Finset.mul_sum]; ring
  have hEq := congrArg Complex.im hmean; rw [him_lhs, im_div_startA_eq] at hEq
  have hA2 : ‖startA χ a c t r‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hA0); have h1 := congrArg (fun x => x * ‖startA χ a c t r‖ ^ 2) hEq
  rw [div_mul_cancel₀ _ hA2] at h1
  have hmul : r.im * (t * ‖startA χ a c t r‖ ^ 2 *
      (((L : ℝ) ^ 3)⁻¹ * ∑ k : Torus3D L, ‖torusRes L (startZ E a t r) k‖ ^ 2)) =
      r.im * (1 + χ * t * ‖r‖ ^ 2) := by linarith
  exact mul_left_cancel₀ (ne_of_gt hrim) hmul

/-- Exact Ward stochasticity `∑_d F(d) = 1` and `F 1 = 1`. -/
theorem start_F_sum_eq_one (L : ℕ) [NeZero L] {χ E a c t : ℝ} {r : ℂ} (hχ : χ = 0 ∨ χ = 1) (ht0 : 0 < t) (hrim : 0 < r.im) (hA0 : startA χ a c t r ≠ 0)
    (hfix : startMapL L χ E a c t r = r) :
    ∑ d : Torus3D L, ‖startHKernel L χ E a c t r d‖ ^ 2 = 1 := by
  have hL3 : (0 : ℝ) < (L : ℝ) ^ 3 := pow_pos (Nat.cast_pos.mpr (NeZero.pos L)) 3
  have hG0 : startA χ a c t r * torusFreeGreen3D L (startZ E a t r) 0 = r := by
    have : torusFreeGreen3D L (startZ E a t r) 0 = torusMeanR L (startZ E a t r) := by simp [torusFreeGreen3D, torusMeanR, torusChar_zero_right]
    rw [this]; exact hfix
  have hW_norm : ∀ d : Torus3D L, ‖startWKernel L χ E a c t r d‖ ^ 2 =
      ‖startA χ a c t r‖ ^ 2 * ‖torusFreeGreen3D L (startZ E a t r) d‖ ^ 2 - if d = 0 then χ * ‖r‖ ^ 2 else 0 := fun d => by
    unfold startWKernel
    by_cases hd : d = 0
    · subst hd; simp only [↓reduceIte, hG0]
      have hA2G : ‖startA χ a c t r‖ ^ 2 * ‖torusFreeGreen3D L (startZ E a t r) 0‖ ^ 2 = ‖r‖ ^ 2 := by rw [← mul_pow, ← norm_mul, hG0]
      rw [hA2G, show r - (χ : ℂ) * r = ((1 - χ : ℝ) : ℂ) * r by push_cast; ring, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
      rcases hχ with rfl | rfl <;> ring
    · simp [hd, mul_pow]
  have hparseval : ∑ d : Torus3D L, ‖torusFreeGreen3D L (startZ E a t r) d‖ ^ 2 =
      ((L : ℝ) ^ 3)⁻¹ * ∑ k : Torus3D L, ‖torusRes L (startZ E a t r) k‖ ^ 2 := by
    have hp := torusDFT_parseval L (torusFreeGreen3D L (startZ E a t r)); simp_rw [torusDFT_freeGreen3D] at hp; rw [hp, inv_mul_cancel_left₀ (ne_of_gt hL3)]
  have hH_norm : ∀ d : Torus3D L, ‖startHKernel L χ E a c t r d‖ ^ 2 =
      t * ‖startWKernel L χ E a c t r d‖ ^ 2 := fun d => by
    unfold startHKernel; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg t), mul_pow, Real.sq_sqrt (le_of_lt ht0)]
  simp_rw [hH_norm, hW_norm, ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_ite_eq', Finset.mem_univ, ite_true, hparseval]
  have hward := start_ward_norm_eq L hrim hA0 hfix; linarith

theorem start_F_stochastic (L : ℕ) [NeZero L] {χ E a c t : ℝ} {r : ℂ} (hχ : χ = 0 ∨ χ = 1) (ht0 : 0 < t) (hrim : 0 < r.im) (hA0 : startA χ a c t r ≠ 0)
    (hfix : startMapL L χ E a c t r = r) :
    startFMat L χ E a c t r *ᵥ (fun _ => (1 : ℂ)) = fun _ => (1 : ℂ) := by
  ext x; simp only [Matrix.mulVec, dotProduct, startFMat, Matrix.of_apply, mul_one, startFKernel]
  have hbi : ∑ y : Torus3D L, ((‖startHKernel L χ E a c t r (x - y)‖ ^ 2 : ℝ) : ℂ) =
      ∑ d : Torus3D L, ((‖startHKernel L χ E a c t r d‖ ^ 2 : ℝ) : ℂ) :=
    Equiv.sum_comp (Equiv.subLeft x) (fun d => ((‖startHKernel L χ E a c t r d‖ ^ 2 : ℝ) : ℂ))
  rw [hbi, ← Complex.ofReal_sum, start_F_sum_eq_one L hχ ht0 hrim hA0 hfix, Complex.ofReal_one]

/-- Exact Fourier multiplier of `K`: `K̂(ξ) = t A² ⟨R(k) R(ξ - k)⟩_L - χ t r²`. -/
theorem startK_DFT_eq (L : ℕ) [NeZero L] {χ E a c t : ℝ} {r : ℂ} (hχ : χ = 0 ∨ χ = 1) (ht0 : 0 ≤ t) (hfix : startMapL L χ E a c t r = r) (ξ : Torus3D L) :
    torusDFT L (startKKernel L χ E a c t r) ξ =
      (t : ℂ) * (startA χ a c t r) ^ 2 * torusAvg L (fun k => torusRes L (startZ E a t r) k * torusRes L (startZ E a t r) (ξ - k)) -
      (χ : ℂ) * (t : ℂ) * r ^ 2 := by
  have hG0 : startA χ a c t r * torusFreeGreen3D L (startZ E a t r) 0 = r := by
    have : torusFreeGreen3D L (startZ E a t r) 0 = torusMeanR L (startZ E a t r) := by simp [torusFreeGreen3D, torusMeanR, torusChar_zero_right]
    rw [this]; exact hfix
  have hsq : ∀ d : Torus3D L, startKKernel L χ E a c t r d =
      (t : ℂ) * (startA χ a c t r) ^ 2 * (torusFreeGreen3D L (startZ E a t r) d * torusFreeGreen3D L (startZ E a t r) d) -
        if d = 0 then (χ : ℂ) * (t : ℂ) * r ^ 2 else 0 := fun d => by
    unfold startKKernel startHKernel startWKernel; rw [mul_pow, ← Complex.ofReal_pow, Real.sq_sqrt ht0]
    by_cases hd : d = 0
    · subst hd; simp only [↓reduceIte, hG0]
      have hA2 : (startA χ a c t r) ^ 2 * (torusFreeGreen3D L (startZ E a t r) 0 *
          torusFreeGreen3D L (startZ E a t r) 0) = r ^ 2 := by
        calc _ = (startA χ a c t r * torusFreeGreen3D L (startZ E a t r) 0) ^ 2 := by ring
          _ = r ^ 2 := by rw [hG0]
      rw [mul_assoc, hA2]; rcases hχ with rfl | rfl <;> simp
    · simp only [hd, ↓reduceIte, sub_zero]; ring
  unfold torusDFT
  simp_rw [hsq, mul_sub, Finset.sum_sub_distrib, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true, torusChar_zero_right, one_mul]; congr 1
  have hpull : ∑ x : Torus3D L, torusChar L (-ξ) x * ((t : ℂ) * (startA χ a c t r) ^ 2 *
      (torusFreeGreen3D L (startZ E a t r) x * torusFreeGreen3D L (startZ E a t r) x)) =
      (t : ℂ) * (startA χ a c t r) ^ 2 * torusDFT L (fun x => torusFreeGreen3D L (startZ E a t r) x * torusFreeGreen3D L (startZ E a t r) x) ξ := by
    unfold torusDFT; rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun x _ => by ring)
  rw [hpull, torusDFT_entrywise_mul]; simp_rw [torusDFT_freeGreen3D]

/-- Uniform bound `‖K̂(ξ)‖ ≤ 1`. -/
theorem startK_DFT_norm_le_one (L : ℕ) [NeZero L] {χ E a c t : ℝ} {r : ℂ} (hχ : χ = 0 ∨ χ = 1) (ht0 : 0 < t) (hrim : 0 < r.im) (hA0 : startA χ a c t r ≠ 0)
    (hfix : startMapL L χ E a c t r = r) (ξ : Torus3D L) :
    ‖torusDFT L (startKKernel L χ E a c t r) ξ‖ ≤ 1 := by
  unfold torusDFT startKKernel; refine (norm_sum_le _ _).trans_eq ?_
  calc ∑ x : Torus3D L, ‖torusChar L (-ξ) x * (startHKernel L χ E a c t r x) ^ 2‖
      = ∑ x : Torus3D L, ‖startHKernel L χ E a c t r x‖ ^ 2 := Finset.sum_congr rfl (fun x _ => by rw [norm_mul, norm_torusChar, one_mul, norm_pow])
    _ = 1 := start_F_sum_eq_one L hχ ht0 hrim hA0 hfix

/-- Operator norm bound `‖K‖_2 ≤ 1`. -/
theorem startK_l2_opNorm_le_one (L : ℕ) [NeZero L] {χ E a c t : ℝ} {r : ℂ} (hχ : χ = 0 ∨ χ = 1) (ht0 : 0 < t) (hrim : 0 < r.im) (hA0 : startA χ a c t r ≠ 0)
    (hfix : startMapL L χ E a c t r = r) (f : Torus3D L → ℂ) :
    ∑ x : Torus3D L, ‖(startKMat L χ E a c t r *ᵥ f) x‖ ^ 2 ≤ ∑ x : Torus3D L, ‖f x‖ ^ 2 := by
  simpa [startKMat] using torusCirculant_l2_norm_le L (startKKernel L χ E a c t r) f (B := 1)
    (startK_DFT_norm_le_one L hχ ht0 hrim hA0 hfix)

/-- Quantitative real-part cap `Re K̂(ξ) ≤ 1/2 + O(σ + √t + L⁻¹ t⁻²)`. -/
theorem startK_DFT_re_le (L : ℕ) [NeZero L] {C₀ χ E a c t : ℝ} {r : ℂ} (hC0 : 0 ≤ C₀) (hb0 : ∀ s : ℝ, 0 ≤ s → ‖bessel1D 0 s‖ ≤ C₀ * (1 + s) ^ (-(1 : ℝ) / 2))
    (hχ : χ = 0 ∨ χ = 1) (ht0 : 0 < t) (hrim : 0 < r.im) (hA0 : startA χ a c t r ≠ 0)
    (hfix : startMapL L χ E a c t r = r) (ξ : Torus3D L) :
    (torusDFT L (startKKernel L χ E a c t r) ξ).re ≤
      (1 / 2) * (1 + χ * t * ‖r‖ ^ 2) / ‖startA χ a c t r‖ ^ 2 +
      (1 / 2) * t * (3 * C₀ ^ 3 * (t * r.im) ^ (-(1 / 2 : ℝ)) + 24 * Real.pi / ((L : ℝ) * (t * r.im) ^ 3)) +
      ‖(startA χ a c t r) ^ 2 - 1‖ * ((1 + χ * t * ‖r‖ ^ 2) / ‖startA χ a c t r‖ ^ 2) +
      |χ| * t * ‖r‖ ^ 2 := by
  rw [startK_DFT_eq L hχ (le_of_lt ht0) hfix ξ]; set z : ℂ := startZ E a t r
  have hzim : z.im = t * r.im := by simp [z, startZ]
  have hzim_pos : 0 < z.im := by rw [hzim]; exact mul_pos ht0 hrim
  have hL3 : (0 : ℝ) < (L : ℝ) ^ 3 := pow_pos (Nat.cast_pos.mpr (NeZero.pos L)) 3; set R2avg : ℝ := ((L : ℝ) ^ 3)⁻¹ * ∑ k : Torus3D L, ‖torusRes L z k‖ ^ 2
  have hward : t * R2avg = (1 + χ * t * ‖r‖ ^ 2) / ‖startA χ a c t r‖ ^ 2 := by
    have hw := start_ward_norm_eq L hrim hA0 hfix; have hA2 : ‖startA χ a c t r‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hA0); field_simp [hA2]; linarith
  have hconv_cs : ‖torusAvg L (fun k => torusRes L z k * torusRes L z (ξ - k))‖ ≤ R2avg := by
    unfold torusAvg; rw [norm_mul, norm_inv, norm_pow, Complex.norm_natCast]
    have h1 : ‖∑ k : Torus3D L, torusRes L z k * torusRes L z (ξ - k)‖ ≤
        ∑ k : Torus3D L, ‖torusRes L z k‖ ^ 2 := by
      have hbi : ∑ k : Torus3D L, ‖torusRes L z (ξ - k)‖ ^ 2 = ∑ k : Torus3D L, ‖torusRes L z k‖ ^ 2 :=
        Equiv.sum_comp (Equiv.subLeft ξ) (fun k => ‖torusRes L z k‖ ^ 2)
      calc _ ≤ ∑ k : Torus3D L, ‖torusRes L z k‖ * ‖torusRes L z (ξ - k)‖ :=
            (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => le_of_eq (norm_mul _ _))
        _ ≤ ∑ k : Torus3D L, ((1 / 2 : ℝ) * (‖torusRes L z k‖ ^ 2 + ‖torusRes L z (ξ - k)‖ ^ 2)) :=
            Finset.sum_le_sum fun k _ => by nlinarith [sq_nonneg (‖torusRes L z k‖ - ‖torusRes L z (ξ - k)‖)]
        _ = ∑ k : Torus3D L, ‖torusRes L z k‖ ^ 2 := by rw [← Finset.mul_sum, Finset.sum_add_distrib, hbi]; ring
    exact mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr (le_of_lt hL3))
  have hconv_re : (torusAvg L (fun k => torusRes L z k * torusRes L z (ξ - k))).re ≤
      (1 / 2 : ℝ) * R2avg + (1 / 2 : ℝ) * (torusAvg L (fun k => (torusRes L z k) ^ 2)).re := by
    have him_pos : ∀ k : Torus3D L, 0 < (torusRes L z k).im := fun k => by
      unfold torusRes; rw [Complex.inv_im]
      have hz : ((torusDisp L k : ℂ) - z).im = -z.im := by simp
      rw [hz, neg_neg]
      exact div_pos hzim_pos (Complex.normSq_pos.mpr (fun h => by have := congrArg Complex.im h; simp at this; linarith))
    have hpt : ∀ k : Torus3D L, (torusRes L z k * torusRes L z (ξ - k)).re ≤
        (1 / 2 : ℝ) * ((torusRes L z k).re ^ 2 + (torusRes L z (ξ - k)).re ^ 2) := fun k => by
      rw [Complex.mul_re]; nlinarith [him_pos k, him_pos (ξ - k), sq_nonneg ((torusRes L z k).re - (torusRes L z (ξ - k)).re)]
    have hbi : ∑ k : Torus3D L, (torusRes L z (ξ - k)).re ^ 2 = ∑ k : Torus3D L, (torusRes L z k).re ^ 2 :=
      Equiv.sum_comp (Equiv.subLeft ξ) (fun k => (torusRes L z k).re ^ 2)
    have hre_sq : ∀ w : ℂ, w.re ^ 2 = (1 / 2 : ℝ) * (‖w‖ ^ 2 + (w ^ 2).re) := fun w => by
      have hnsq : ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := by rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
      rw [hnsq, pow_two w, Complex.mul_re]; ring
    unfold torusAvg
    rw [show ((L : ℂ) ^ 3)⁻¹ = ((((L : ℝ) ^ 3)⁻¹ : ℝ) : ℂ) by push_cast; rfl, Complex.re_ofReal_mul, Complex.re_ofReal_mul, Complex.re_sum, Complex.re_sum]
    have hsum_le : ∑ k : Torus3D L, (torusRes L z k * torusRes L z (ξ - k)).re ≤
        (1 / 2 : ℝ) * ∑ k : Torus3D L, ‖torusRes L z k‖ ^ 2 +
        (1 / 2 : ℝ) * ∑ k : Torus3D L, ((torusRes L z k) ^ 2).re := by
      calc _ ≤ ∑ k : Torus3D L, (1 / 2 : ℝ) * ((torusRes L z k).re ^ 2 + (torusRes L z (ξ - k)).re ^ 2) :=
            Finset.sum_le_sum fun k _ => hpt k
        _ = ∑ k : Torus3D L, (torusRes L z k).re ^ 2 := by rw [← Finset.mul_sum, Finset.sum_add_distrib, hbi]; ring
        _ = _ := by simp_rw [hre_sq, ← Finset.mul_sum, Finset.sum_add_distrib]; ring
    have := mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr (le_of_lt hL3)); linarith
  have hsq_bd : (torusAvg L (fun k => (torusRes L z k) ^ 2)).re ≤
      3 * C₀ ^ 3 * (t * r.im) ^ (-(1 / 2 : ℝ)) + 24 * Real.pi / ((L : ℝ) * (t * r.im) ^ 3) := by
    refine (Complex.re_le_norm _).trans ?_; have hgrid := torusAvg_res_mul_sub_contAvg_le L hzim_pos (z₁ := z) (z₂ := z) le_rfl le_rfl
    have hdg := freeGreenZeroDeriv_norm_le hC0 hb0 hzim_pos; rw [freeGreenZeroDeriv_fourier hzim_pos] at hdg; simp_rw [sq] at hdg ⊢
    have htri := norm_add_le
      (torusAvg L (fun k => torusRes L z k * torusRes L z k) - contAvg3D (fun k => ((disp3D k : ℂ) - z)⁻¹ * ((disp3D k : ℂ) - z)⁻¹))
      (contAvg3D (fun k => ((disp3D k : ℂ) - z)⁻¹ * ((disp3D k : ℂ) - z)⁻¹))
    rw [sub_add_cancel] at htri; rw [hzim] at hgrid hdg; linarith
  have hsplit : (t : ℂ) * (startA χ a c t r) ^ 2 * torusAvg L (fun k => torusRes L z k * torusRes L z (ξ - k)) =
      (t : ℂ) * torusAvg L (fun k => torusRes L z k * torusRes L z (ξ - k)) +
      (t : ℂ) * ((startA χ a c t r) ^ 2 - 1) * torusAvg L (fun k => torusRes L z k * torusRes L z (ξ - k)) := by ring
  rw [hsplit, Complex.sub_re, Complex.add_re, Complex.re_ofReal_mul]
  have hterm2 : ((t : ℂ) * ((startA χ a c t r) ^ 2 - 1) *
      torusAvg L (fun k => torusRes L z k * torusRes L z (ξ - k))).re ≤
      ‖(startA χ a c t r) ^ 2 - 1‖ * ((1 + χ * t * ‖r‖ ^ 2) / ‖startA χ a c t r‖ ^ 2) := by
    refine (Complex.re_le_norm _).trans ?_; rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (le_of_lt ht0)]
    calc _ ≤ t * ‖(startA χ a c t r) ^ 2 - 1‖ * R2avg :=
          mul_le_mul_of_nonneg_left hconv_cs (mul_nonneg (le_of_lt ht0) (norm_nonneg _))
      _ = ‖(startA χ a c t r) ^ 2 - 1‖ * (t * R2avg) := by ring
      _ = _ := by rw [hward]
  have hterm3 : -((χ : ℂ) * (t : ℂ) * r ^ 2).re ≤ |χ| * t * ‖r‖ ^ 2 := by
    have h1 := (neg_le_abs _).trans (Complex.abs_re_le_norm ((χ : ℂ) * (t : ℂ) * r ^ 2))
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_of_nonneg (le_of_lt ht0), norm_pow] at h1; exact h1
  have hterm1 : t * (torusAvg L (fun k => torusRes L z k * torusRes L z (ξ - k))).re ≤
      (1 / 2) * (1 + χ * t * ‖r‖ ^ 2) / ‖startA χ a c t r‖ ^ 2 +
      (1 / 2) * t * (3 * C₀ ^ 3 * (t * r.im) ^ (-(1 / 2 : ℝ)) + 24 * Real.pi / ((L : ℝ) * (t * r.im) ^ 3)) := by
    have hrew : (1 / 2 : ℝ) * (1 + χ * t * ‖r‖ ^ 2) / ‖startA χ a c t r‖ ^ 2 = (1 / 2 : ℝ) * (t * R2avg) := by rw [hward]; ring
    rw [hrew]; nlinarith
  linarith

/-- Half-step contraction `‖(I + K) / 2‖ ≤ √0.8 < 0.9` from `‖K̂(ξ)‖ ≤ 1` and `Re K̂(ξ) ≤ 0.6`. -/
theorem start_half_I_add_K_opNorm_le (L : ℕ) [NeZero L] {χ E a c t : ℝ} {r : ℂ}
    (hχ : χ = 0 ∨ χ = 1) (ht0 : 0 < t) (hrim : 0 < r.im) (hA0 : startA χ a c t r ≠ 0)
    (hfix : startMapL L χ E a c t r = r)
    (hre : ∀ ξ : Torus3D L, (torusDFT L (startKKernel L χ E a c t r) ξ).re ≤ 3 / 5)
    (f : Torus3D L → ℂ) :
    ∑ x : Torus3D L, ‖((((1 / 2 : ℂ) • ((1 : Matrix (Torus3D L) (Torus3D L) ℂ) + startKMat L χ E a c t r)) *ᵥ f) x)‖ ^ 2 ≤
      (4 / 5 : ℝ) * ∑ x : Torus3D L, ‖f x‖ ^ 2 := by
  let m : Torus3D L → ℂ := fun d => (1 / 2 : ℂ) * ((if d = 0 then 1 else 0) + startKKernel L χ E a c t r d)
  have hmat : (1 / 2 : ℂ) • ((1 : Matrix (Torus3D L) (Torus3D L) ℂ) + startKMat L χ E a c t r) =
      Matrix.of fun x y => m (x - y) := by
    ext x y; simp [m, startKMat, Matrix.one_apply, sub_eq_zero]
  rw [hmat]
  have hmult : ∀ ξ : Torus3D L, torusDFT L m ξ = (1 + torusDFT L (startKKernel L χ E a c t r) ξ) / 2 := fun ξ => by
    unfold torusDFT m
    simp_rw [mul_left_comm (torusChar L (-ξ) _) (1 / 2 : ℂ), ← Finset.mul_sum, mul_add, Finset.sum_add_distrib,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true, torusChar_zero_right]
    ring
  have hbd : ∀ ξ : Torus3D L, ‖torusDFT L m ξ‖ ≤ Real.sqrt (4 / 5) := fun ξ => by
    rw [hmult ξ, ← Real.sqrt_sq (norm_nonneg _)]; refine Real.sqrt_le_sqrt ?_; set w : ℂ := torusDFT L (startKKernel L χ E a c t r) ξ
    have hw1 : ‖w‖ ≤ 1 := startK_DFT_norm_le_one L hχ ht0 hrim hA0 hfix ξ; have hw_re : w.re ≤ 3 / 5 := hre ξ
    have hsq : ‖(1 + w) / 2‖ ^ 2 = (1 + 2 * w.re + ‖w‖ ^ 2) / 4 := by
      rw [norm_div, Complex.norm_ofNat, div_pow, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
        Complex.normSq_apply, Complex.normSq_apply]; simp; ring
    rw [hsq]; nlinarith [norm_nonneg w]
  have hres := torusCirculant_l2_norm_le L m f hbd; rwa [Real.sq_sqrt (by norm_num)] at hres

/-- Schur elimination preserves `‖K‖ ≤ 1` and `Re(I - K) ≥ 0.4 I`. -/
theorem schur_preserves_norm_and_re_gap {V : Type*} [Fintype V] [DecidableEq V] (K : Matrix V V ℂ) (D : Finset V) (u : V → ℂ)
    (hnorm : ∑ i : V, ‖(K *ᵥ u) i‖ ^ 2 ≤ ∑ i : V, ‖u i‖ ^ 2)
    (hgap : (2 / 5 : ℝ) * ∑ i : V, ‖u i‖ ^ 2 ≤ (∑ i : V, star (u i) * (u i - (K *ᵥ u) i)).re)
    (hharm : ∀ i ∈ D, (K *ᵥ u) i = u i) :
    (∑ i ∈ Dᶜ, ‖(K *ᵥ u) i‖ ^ 2 ≤ ∑ i ∈ Dᶜ, ‖u i‖ ^ 2) ∧
    (2 / 5 : ℝ) * ∑ i ∈ Dᶜ, ‖u i‖ ^ 2 ≤ (∑ i ∈ Dᶜ, star (u i) * (u i - (K *ᵥ u) i)).re := by
  have hsplit_u := (Finset.sum_add_sum_compl D (fun i => ‖u i‖ ^ 2)).symm; have hsplit_Ku := (Finset.sum_add_sum_compl D (fun i => ‖(K *ᵥ u) i‖ ^ 2)).symm
  have hD_eq : ∑ i ∈ D, ‖(K *ᵥ u) i‖ ^ 2 = ∑ i ∈ D, ‖u i‖ ^ 2 := Finset.sum_congr rfl (fun i hi => by rw [hharm i hi])
  have hD_zero : ∑ i ∈ D, star (u i) * (u i - (K *ᵥ u) i) = 0 := Finset.sum_eq_zero (fun i hi => by rw [hharm i hi, sub_self, mul_zero])
  have hsplit_q : ∑ i : V, star (u i) * (u i - (K *ᵥ u) i) = ∑ i ∈ Dᶜ, star (u i) * (u i - (K *ᵥ u) i) := by
    rw [← Finset.sum_add_sum_compl D (fun i => star (u i) * (u i - (K *ᵥ u) i)), hD_zero, zero_add]
  have hD_nn : 0 ≤ ∑ i ∈ D, ‖u i‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _; exact ⟨by linarith, by rw [hsplit_q] at hgap; linarith⟩

/-- Unshifted contraction lower bound `‖(I - w K_*) x‖² ≥ (1 - 1.2 w) ‖x‖² + w² ‖K_* x‖²`. -/
theorem unshifted_cap_lower_bound {V : Type*} [Fintype V] [DecidableEq V] (K : Matrix V V ℂ) (x : V → ℂ) {w : ℝ} (hw : 0 ≤ w)
    (hre : (∑ i : V, star (x i) * (K *ᵥ x) i).re ≤ (3 / 5 : ℝ) * ∑ i : V, ‖x i‖ ^ 2) :
    (1 - (6 / 5 : ℝ) * w) * (∑ i : V, ‖x i‖ ^ 2) + w ^ 2 * ∑ i : V, ‖(K *ᵥ x) i‖ ^ 2 ≤ ∑ i : V, ‖(((1 : Matrix V V ℂ) - (w : ℂ) • K) *ᵥ x) i‖ ^ 2 := by
  have hpt : ∀ i : V, ‖(((1 : Matrix V V ℂ) - (w : ℂ) • K) *ᵥ x) i‖ ^ 2 =
      ‖x i‖ ^ 2 - 2 * w * (star (x i) * (K *ᵥ x) i).re + w ^ 2 * ‖(K *ᵥ x) i‖ ^ 2 := fun i => by
    have hv : (((1 : Matrix V V ℂ) - (w : ℂ) • K) *ᵥ x) i = x i - (w : ℂ) * (K *ᵥ x) i := by simp [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec]
    rw [hv, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
      Complex.normSq_apply, Complex.normSq_apply, Complex.normSq_apply]
    simp [RCLike.star_def]; ring
  simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]; rw [Complex.re_sum] at hre; nlinarith

/-- Fair-sign zero-energy symmetry on an even torus `L = 2 m`: `Re r = 0` and `K̂(π 1) = -1`. -/
theorem start_zero_energy_parity_symm {m : ℕ} [NeZero (2 * m)] {M_R m_R χ t : ℝ} {r : ℂ}
    (hχ : χ = 0 ∨ χ = 1) (ht0 : 0 < t) (hrim : 0 < r.im) (hA0 : startA χ 0 0 t r ≠ 0)
    (huniq : ∀ r' ∈ startRect M_R m_R, startMapL (2 * m) χ 0 0 0 t r' = r' → r' = r)
    (hr : r ∈ startRect M_R m_R) (hfix : startMapL (2 * m) χ 0 0 0 t r = r) :
    r.re = 0 ∧ torusDFT (2 * m) (startKKernel (2 * m) χ 0 0 0 t r) (fun _ => (m : ZMod (2 * m))) = -1 := by
  let L := 2 * m
  let piVec : Torus3D L := fun _ => (m : ZMod L)
  have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (NeZero.pos L)
  have hdisp_shift : ∀ k : Torus3D L, torusDisp L (k + piVec) = -torusDisp L k := fun k => by
    unfold torusDisp disp3D torusAngle
    rw [show -(-2 * ∑ j : Fin 3, Real.cos (torusAngle1D L (k j))) = -2 * ∑ j : Fin 3, (-Real.cos (torusAngle1D L (k j))) by simp [Finset.sum_neg_distrib]]
    congr 1; refine Finset.sum_congr rfl (fun j _ => ?_)
    have hcos_eq : Real.cos (torusAngle1D L (k j + m)) = Real.cos (torusAngle1D L (k j) + Real.pi) := by
      have hdiv := exp_two_pi_div_eq_of_zmodEq L (m := ((k j + m).val : ℤ)) (n := ((k j).val + m : ℤ)) (by simp)
      have hre2 : ∀ x : ℝ, (Complex.exp (Complex.I * (x : ℂ))).re = Real.cos x := fun x => by rw [mul_comm, Complex.exp_ofReal_mul_I_re]
      have h1 := congrArg Complex.re hdiv; rw [hre2, hre2] at h1
      convert h1 using 2
      · simp [torusAngle1D]
      · have hm0 : (m : ℝ) ≠ 0 := fun hm => NeZero.ne (2 * m) (by
          have : m = 0 := Nat.cast_eq_zero.mp hm; simp [this])
        simp only [torusAngle1D, L]; push_cast; field_simp [ne_of_gt hLpos, hm0]
    simpa [piVec, Real.cos_add_pi] using hcos_eq
  have hconj_fix : startMapL L χ 0 0 0 t (-star r) = -star r := by
    have hA_conj : startA χ 0 0 t (-star r) = star (startA χ 0 0 t r) := by unfold startA; simp [RCLike.star_def]
    have hZ_conj : startZ 0 0 t (-star r) = -star (startZ 0 0 t r) := by unfold startZ; simp [RCLike.star_def]
    have hmean_conj : torusMeanR L (-star (startZ 0 0 t r)) = -star (torusMeanR L (startZ 0 0 t r)) := by
      unfold torusMeanR torusAvg; rw [RCLike.star_def, map_mul, map_inv₀, map_pow, map_natCast, map_sum, ← mul_neg, ← Finset.sum_neg_distrib]; congr 1
      refine (Equiv.sum_comp (Equiv.addRight piVec) (fun k => torusRes L (-star (startZ 0 0 t r)) k)).symm.trans ?_; refine Finset.sum_congr rfl (fun k _ => ?_)
      change ((torusDisp L (k + piVec) : ℂ) - -star (startZ 0 0 t r))⁻¹ = -starRingEnd ℂ ((torusDisp L k : ℂ) - startZ 0 0 t r)⁻¹
      rw [hdisp_shift k, map_inv₀, map_sub, Complex.conj_ofReal, ← inv_neg]; congr 1; simp [RCLike.star_def]; ring
    unfold startMapL at hfix ⊢; rw [hA_conj, hZ_conj, hmean_conj, mul_neg, RCLike.star_def, ← map_mul, hfix]
  have hneg_mem : -star r ∈ startRect M_R m_R := by refine ⟨?_, ?_, ?_⟩ <;> simp [RCLike.star_def, hr.1, hr.2.1, hr.2.2]
  have hr_eq : -star r = r := huniq (-star r) hneg_mem hconj_fix
  have hre0 : r.re = 0 := by have := congrArg Complex.re hr_eq; simp [RCLike.star_def] at this; linarith
  refine ⟨hre0, ?_⟩
  have hA_real : (startA χ 0 0 t r).im = 0 := by simp [startA, sq, hre0]
  have hZ_re : (startZ 0 0 t r).re = 0 := by simp [startZ, hre0]
  rw [startK_DFT_eq L hχ (le_of_lt ht0) hfix piVec]
  have hA2 : (startA χ 0 0 t r) ^ 2 = ((‖startA χ 0 0 t r‖ ^ 2 : ℝ) : ℂ) := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hA_real]; apply Complex.ext <;> simp [sq, hA_real]
  have hr2 : r ^ 2 = -((‖r‖ ^ 2 : ℝ) : ℂ) := by rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hre0]; apply Complex.ext <;> simp [sq, hre0]
  have hdisp_neg : ∀ k : Torus3D L, torusDisp L (-k) = torusDisp L k := fun k => by
    unfold torusDisp disp3D torusAngle; congr 1; refine Finset.sum_congr rfl (fun j _ => ?_)
    have h1 := exp_two_pi_div_eq_of_zmodEq L (m := ((-k j).val : ℤ)) (n := -((k j).val : ℤ)) (by simp)
    have hre2 : ∀ x : ℝ, (Complex.exp (Complex.I * (x : ℂ))).re = Real.cos x := fun x => by rw [mul_comm, Complex.exp_ofReal_mul_I_re]
    have h2 := congrArg Complex.re h1; rw [hre2, hre2] at h2; simp only [torusAngle1D, Int.cast_neg, Int.cast_natCast, mul_neg, neg_div, Real.cos_neg] at h2 ⊢
    exact h2
  have hres_prod : ∀ k : Torus3D L,
      torusRes L (startZ 0 0 t r) k * torusRes L (startZ 0 0 t r) (piVec - k) = -((‖torusRes L (startZ 0 0 t r) k‖ ^ 2 : ℝ) : ℂ) := fun k => by
    have hd : torusDisp L (piVec - k) = -torusDisp L k := by rw [show piVec - k = (-k) + piVec by abel, hdisp_shift (-k), hdisp_neg k]
    have hR : torusRes L (startZ 0 0 t r) (piVec - k) = -star (torusRes L (startZ 0 0 t r) k) := by
      unfold torusRes; rw [hd, RCLike.star_def, map_inv₀, map_sub, Complex.conj_ofReal, ← inv_neg]
      have hz_c : starRingEnd ℂ (startZ 0 0 t r) = -(startZ 0 0 t r) := by apply Complex.ext <;> simp [hZ_re]
      rw [hz_c]; congr 1; push_cast; ring
    rw [hR, mul_neg, RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  unfold torusAvg; simp_rw [hres_prod, Finset.sum_neg_distrib, mul_neg, hA2, hr2]
  rw [show ((L : ℂ) ^ 3)⁻¹ * ∑ k : Torus3D L, ((‖torusRes L (startZ 0 0 t r) k‖ ^ 2 : ℝ) : ℂ) =
      ((((L : ℝ) ^ 3)⁻¹ * ∑ k : Torus3D L, ‖torusRes L (startZ 0 0 t r) k‖ ^ 2 : ℝ) : ℂ) by push_cast; rfl]
  have hward := start_ward_norm_eq L hrim hA0 hfix
  have hwardC : (t : ℂ) * ((‖startA χ 0 0 t r‖ ^ 2 : ℝ) : ℂ) *
      ((((L : ℝ) ^ 3)⁻¹ * ∑ k : Torus3D L, ‖torusRes L (startZ 0 0 t r) k‖ ^ 2 : ℝ) : ℂ) =
      ((1 + χ * t * ‖r‖ ^ 2 : ℝ) : ℂ) := by exact_mod_cast hward
  rw [mul_neg, hwardC]; push_cast; ring

/-- Infinite-volume self-consistent fixed point `r_∞ = A(r_∞) g(z(r_∞))` uniformly through `E = 0`. -/
theorem startSelfConsistent_infVol_exists_unique {C₀ δ M_R m_R : ℝ} (hC0 : 0 ≤ C₀)
    (hb0 : ∀ s : ℝ, 0 ≤ s → ‖bessel1D 0 s‖ ≤ C₀ * (1 + s) ^ (-(1 : ℝ) / 2))
    (hδ0 : 0 < δ) (hM : 4 * C₀ ^ 3 + 1 ≤ M_R) (hm0 : 0 < m_R)
    (hm_ub : 2 * m_R ≤ (patchR1 δ) ^ 2 / (4 * Real.pi ^ 3)) (hmM : 2 * m_R ≤ M_R)
    {χ E a c t : ℝ} (hχ : χ = 0 ∨ χ = 1) (ht0 : 0 < t)
    (hE : |E| ≤ 6 - 2 * δ) (ha_shift : |a| + 2 * t * M_R ≤ δ) (ht_patch : t * M_R ≤ patchR δ)
    (hA_small : 4 * |a - c| * M_R + 4 * t * M_R ^ 2 ≤ min (m_R / (4 * (2 * C₀ ^ 3 + 1))) (1 / 8))
    (hlip_small : 6 * C₀ ^ 3 * (t * m_R) ^ (-(1 / 2 : ℝ)) * t + (2 * |a - c| + 4 * t * M_R) * (2 * C₀ ^ 3 + 1) ≤ 1 / 2) :
    ∃! r, r ∈ startRect M_R m_R ∧ startMapInf χ E a c t r = r := by
  have hMpos : 0 < M_R := by linarith [pow_nonneg hC0 3]
  have hχ_le : |χ| ≤ 1 := by rcases hχ with rfl | rfl <;> norm_num
  have hA_diff : ∀ r ∈ startRect M_R m_R, ‖startA χ a c t r - 1‖ ≤ 4 * |a - c| * M_R + 4 * t * M_R ^ 2 := fun r hr => by
    have hrn := norm_le_of_mem_startRect (le_of_lt hMpos) (le_of_lt hm0) hr
    unfold startA; rw [add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have h1 : ‖2 * ((a - c : ℝ) : ℂ) * r - (t : ℂ) * r ^ 2‖ ≤ 4 * |a - c| * M_R + 4 * t * M_R ^ 2 :=
      (norm_sub_le _ _).trans (add_le_add
        (by rw [norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs]; nlinarith [abs_nonneg (a - c)])
        (by rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (le_of_lt ht0)]; nlinarith [pow_le_pow_left₀ (norm_nonneg r) hrn 2]))
    exact (mul_le_mul_of_nonneg_right hχ_le (norm_nonneg _)).trans (by linarith)
  have hA_bd : ∀ r ∈ startRect M_R m_R, ‖startA χ a c t r‖ ≤ 2 := fun r hr => by
    have h1 := (hA_diff r hr).trans (le_trans hA_small (min_le_right _ _))
    have h2 := norm_add_le (startA χ a c t r - 1) 1; rw [sub_add_cancel, norm_one] at h2; linarith
  have hZ_props : ∀ r ∈ startRect M_R m_R, |(startZ E a t r).re| ≤ 6 - δ ∧
      t * m_R ≤ (startZ E a t r).im ∧ (startZ E a t r).im ≤ patchR δ := fun r hr => by
    have hre : (startZ E a t r).re = E - a + t * r.re := by simp [startZ]
    have him : (startZ E a t r).im = t * r.im := by simp [startZ]
    refine ⟨?_, by rw [him]; nlinarith [hr.2.1], by rw [him]; nlinarith [hr.2.2]⟩
    rw [hre]; have h1 : |E - a + t * r.re| ≤ |E| + |a| + t * |r.re| :=
      (abs_add_le _ _).trans (add_le_add (abs_sub E a) (by rw [abs_mul, abs_of_pos ht0]))
    nlinarith [hr.1]
  refine banach_fixedPoint_on_closed (isClosed_startRect M_R m_R) (r₀ := Complex.I * (m_R : ℂ))
    (by simp [startRect, le_of_lt hMpos]; linarith) ?_ ?_
  · intro r hr
    have hz := hZ_props r hr; have hzim : 0 < (startZ E a t r).im := lt_of_lt_of_le (mul_pos ht0 hm0) hz.2.1
    have hg_bd := freeGreenZero_norm_le hb0 (le_of_lt hzim)
    have hg_bd1 : ‖freeGreenZero (startZ E a t r)‖ ≤ 2 * C₀ ^ 3 + 1 := by linarith
    have hdiff : ‖startMapInf χ E a c t r - freeGreenZero (startZ E a t r)‖ ≤ m_R / 4 := by
      unfold startMapInf; rw [show startA χ a c t r * freeGreenZero (startZ E a t r) - freeGreenZero (startZ E a t r) =
        (startA χ a c t r - 1) * freeGreenZero (startZ E a t r) by ring, norm_mul]
      have hA1 := (hA_diff r hr).trans (le_trans hA_small (min_le_left _ _))
      have hpos : 0 < 2 * C₀ ^ 3 + 1 := by linarith [pow_nonneg hC0 3]
      exact (mul_le_mul hA1 hg_bd1 (norm_nonneg _) (by positivity)).trans_eq (by field_simp [ne_of_gt hpos])
    have hg_im : 2 * m_R ≤ (freeGreenZero (startZ E a t r)).im := by
      have hz_eq : startZ E a t r = ((startZ E a t r).re : ℂ) + Complex.I * ((startZ E a t r).im : ℂ) := by apply Complex.ext <;> simp
      rw [hz_eq]; exact hm_ub.trans (freeGreenZero_im_lower_bound hδ0 hz.1 hzim hz.2.2)
    have hre_d := (Complex.abs_re_le_norm _).trans hdiff; have him_d := (Complex.abs_im_le_norm _).trans hdiff
    have hgre := (Complex.abs_re_le_norm _).trans hg_bd; have hgim := (Complex.abs_im_le_norm _).trans hg_bd
    simp only [Complex.sub_re, Complex.sub_im, abs_le] at hre_d him_d hgre hgim
    exact ⟨abs_le.mpr ⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  · intro r₁ hr₁ r₂ hr₂; unfold startMapInf
    rw [show startA χ a c t r₁ * freeGreenZero (startZ E a t r₁) - startA χ a c t r₂ * freeGreenZero (startZ E a t r₂) =
      (startA χ a c t r₁ - startA χ a c t r₂) * freeGreenZero (startZ E a t r₁) +
      startA χ a c t r₂ * (freeGreenZero (startZ E a t r₁) - freeGreenZero (startZ E a t r₂)) by ring]
    have hA_lip : ‖startA χ a c t r₁ - startA χ a c t r₂‖ ≤ (2 * |a - c| + 4 * t * M_R) * ‖r₁ - r₂‖ := by
      unfold startA
      rw [show (1 + (χ : ℂ) * (2 * ((a - c : ℝ) : ℂ) * r₁ - (t : ℂ) * r₁ ^ 2)) -
          (1 + (χ : ℂ) * (2 * ((a - c : ℝ) : ℂ) * r₂ - (t : ℂ) * r₂ ^ 2)) =
          (χ : ℂ) * (2 * ((a - c : ℝ) : ℂ) - (t : ℂ) * (r₁ + r₂)) * (r₁ - r₂) by ring,
        norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have hfac : ‖2 * ((a - c : ℝ) : ℂ) - (t : ℂ) * (r₁ + r₂)‖ ≤ 2 * |a - c| + 4 * t * M_R := by
        refine (norm_sub_le _ _).trans (add_le_add (by rw [norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs]) ?_)
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (le_of_lt ht0)]
        have hr12 := (norm_add_le r₁ r₂).trans (add_le_add (norm_le_of_mem_startRect (le_of_lt hMpos) (le_of_lt hm0) hr₁)
          (norm_le_of_mem_startRect (le_of_lt hMpos) (le_of_lt hm0) hr₂))
        nlinarith
      exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right hχ_le (norm_nonneg _)).trans (by linarith)) (norm_nonneg _)
    have hZ_diff : ‖startZ E a t r₁ - startZ E a t r₂‖ = t * ‖r₁ - r₂‖ := by
      unfold startZ; rw [show (((E - a : ℝ) : ℂ) + (t : ℂ) * r₁) - (((E - a : ℝ) : ℂ) + (t : ℂ) * r₂) = (t : ℂ) * (r₁ - r₂) by ring,
        norm_mul, Complex.norm_real, Real.norm_of_nonneg (le_of_lt ht0)]
    have hg_lip := freeGreenZero_lipschitz hC0 hb0 (mul_pos ht0 hm0) (hZ_props r₁ hr₁).2.1 (hZ_props r₂ hr₂).2.1
    rw [hZ_diff] at hg_lip
    have hg1 : ‖freeGreenZero (startZ E a t r₁)‖ ≤ 2 * C₀ ^ 3 + 1 :=
      (freeGreenZero_norm_le hb0 (le_of_lt (lt_of_lt_of_le (mul_pos ht0 hm0) (hZ_props r₁ hr₁).2.1))).trans (by linarith)
    have ht1 : ‖(startA χ a c t r₁ - startA χ a c t r₂) * freeGreenZero (startZ E a t r₁)‖ ≤
        (2 * |a - c| + 4 * t * M_R) * (2 * C₀ ^ 3 + 1) * ‖r₁ - r₂‖ := by
      rw [norm_mul]; exact (mul_le_mul hA_lip hg1 (norm_nonneg _) (mul_nonneg (by positivity) (norm_nonneg _))).trans_eq (by ring)
    have ht2 : ‖startA χ a c t r₂ * (freeGreenZero (startZ E a t r₁) - freeGreenZero (startZ E a t r₂))‖ ≤
        6 * C₀ ^ 3 * (t * m_R) ^ (-(1 / 2 : ℝ)) * t * ‖r₁ - r₂‖ := by
      rw [norm_mul]; exact (mul_le_mul (hA_bd r₂ hr₂) hg_lip (norm_nonneg _) (by norm_num)).trans_eq (by ring)
    exact ((norm_add_le _ _).trans (by linarith)).trans (mul_le_mul_of_nonneg_right hlip_small (norm_nonneg _))

/-! ## Section 5: Spatial Decay, Exponential Conjugation, Periodization & Fourth-Moment Bound -/

private lemma half_le_log_two : (1 / 2 : ℝ) ≤ Real.log 2 := by
  have h1 : (2 : ℝ)⁻¹ ≤ (Real.exp (1 / 2 : ℝ))⁻¹ := by
    rw [← Real.exp_neg]; linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]
  have h2 : Real.exp (1 / 2 : ℝ) ≤ 2 := (inv_le_inv₀ (by norm_num) (Real.exp_pos _)).mp h1
  simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _) h2

private lemma two_le_pi_and_le_four : (2 : ℝ) ≤ Real.pi ∧ Real.pi ≤ 4 := by
  have hc : Continuous (fun x : ℝ => 1 / (1 + x ^ 2)) := continuous_const.div (by fun_prop) fun x => by positivity
  have heq : ∫ x in (0 : ℝ)..1, 1 / (1 + x ^ 2) = Real.pi / 4 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => Real.hasDerivAt_arctan x) (hc.intervalIntegrable (μ := volume) 0 1),
      Real.arctan_one, Real.arctan_zero, sub_zero]
  have hlo : (1 / 2 : ℝ) ≤ ∫ x in (0 : ℝ)..1, 1 / (1 + x ^ 2) := by
    have hm := intervalIntegral.integral_mono_on (by norm_num) (intervalIntegrable_const (c := (1 / 2 : ℝ)) (μ := volume))
      (hc.intervalIntegrable (μ := volume) 0 1) fun x hx => by
        rw [div_le_div_iff₀ (by norm_num) (by positivity)]; nlinarith [hx.1, hx.2]
    simpa using hm
  have hhi : ∫ x in (0 : ℝ)..1, 1 / (1 + x ^ 2) ≤ 1 := by
    have hm := intervalIntegral.integral_mono_on (by norm_num) (hc.intervalIntegrable (μ := volume) 0 1)
      (intervalIntegrable_const (c := (1 : ℝ)) (μ := volume)) fun x _ => by
        rw [div_le_one (by positivity)]; nlinarith [sq_nonneg x]
    simpa using hm
  rw [heq] at hlo hhi; exact ⟨by linarith, by linarith⟩

private lemma intervalIntegral_swap_continuousOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → ℝ → E} {a b c d : ℝ}
    (hf : ContinuousOn (fun p : ℝ × ℝ => f p.1 p.2) (Set.uIcc a b ×ˢ Set.uIcc c d)) :
    ∫ x in a..b, ∫ y in c..d, f x y = ∫ y in c..d, ∫ x in a..b, f x y := by
  have hle : ∀ {a₁ b₁ c₁ d₁ : ℝ} {g : ℝ → ℝ → E}, a₁ ≤ b₁ → c₁ ≤ d₁ →
      ContinuousOn (fun p : ℝ × ℝ => g p.1 p.2) (Set.Icc a₁ b₁ ×ˢ Set.Icc c₁ d₁) →
      ∫ x in a₁..b₁, ∫ y in c₁..d₁, g x y = ∫ y in c₁..d₁, ∫ x in a₁..b₁, g x y := by
    intro a₁ b₁ c₁ d₁ g hab hcd hg
    simp_rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hcd]
    have hint : Integrable (Function.uncurry g) ((volume.restrict (Set.Ioc a₁ b₁)).prod (volume.restrict (Set.Ioc c₁ d₁))) := by
      rw [Measure.prod_restrict]
      exact (hg.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
        (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
    exact MeasureTheory.integral_integral_swap hint
  rcases le_total a b with hab | hba <;> rcases le_total c d with hcd | hdc
  · exact hle hab hcd (by rwa [Set.uIcc_of_le hab, Set.uIcc_of_le hcd] at hf)
  · rw [intervalIntegral.integral_symm d c]; simp_rw [intervalIntegral.integral_symm d c, intervalIntegral.integral_neg]
    rw [hle hab hdc (by rwa [Set.uIcc_of_le hab, Set.uIcc_of_ge hdc] at hf)]
  · rw [intervalIntegral.integral_symm b a]; simp_rw [intervalIntegral.integral_symm b a, intervalIntegral.integral_neg]
    rw [hle hba hcd (by rwa [Set.uIcc_of_ge hba, Set.uIcc_of_le hcd] at hf)]
  · rw [intervalIntegral.integral_symm b a, intervalIntegral.integral_symm d c]
    simp_rw [intervalIntegral.integral_symm d c, intervalIntegral.integral_symm b a, intervalIntegral.integral_neg, neg_neg]
    exact hle hba hdc (by rwa [Set.uIcc_of_ge hba, Set.uIcc_of_ge hdc] at hf)

private noncomputable def fejerKernel (T x : ℝ) : ℝ := ∫ s in (-T)..T, (1 - |s| / T) * Real.cos (s * x)
private lemma fejerKernel_even (T x : ℝ) : fejerKernel T (-x) = fejerKernel T x :=
  intervalIntegral.integral_congr fun s _ => by rw [mul_neg, Real.cos_neg]
private lemma fejerKernel_continuous (T : ℝ) : Continuous (fejerKernel T) :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (by fun_prop : Continuous fun p : ℝ × ℝ => (1 - |p.2| / T) * Real.cos (p.2 * p.1)) (-T) T

private lemma fejerKernel_eq_two_mul_half {T : ℝ} (hT : 0 < T) (x : ℝ) :
    fejerKernel T x = 2 * ∫ s in (0 : ℝ)..T, (1 - s / T) * Real.cos (s * x) := by
  have hc : Continuous (fun s : ℝ => (1 - |s| / T) * Real.cos (s * x)) := by fun_prop
  unfold fejerKernel
  rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable (-T) 0) (hc.intervalIntegrable 0 T)]
  have hleft : ∫ s in (-T)..(0 : ℝ), (1 - |s| / T) * Real.cos (s * x) = ∫ s in (0 : ℝ)..T, (1 - |s| / T) * Real.cos (s * x) := by
    simpa [abs_neg, neg_mul, Real.cos_neg] using (intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := T)
      (fun s => (1 - |s| / T) * Real.cos (s * x))).symm
  rw [hleft, ← two_mul]; congr 1
  exact intervalIntegral.integral_congr fun s hs => by rw [Set.uIcc_of_le (le_of_lt hT)] at hs; rw [abs_of_nonneg hs.1]

private lemma fejerKernel_eval {T : ℝ} (hT : 0 < T) (x : ℝ) :
    fejerKernel T x = if x = 0 then T else 2 * (1 - Real.cos (T * x)) / (T * x ^ 2) := by
  rw [fejerKernel_eq_two_mul_half hT x]
  by_cases hx : x = 0
  · subst hx; simp only [↓reduceIte, mul_zero, Real.cos_zero, mul_one]
    have hd : ∀ s ∈ Set.uIcc (0 : ℝ) T, HasDerivAt (fun t : ℝ => t - t ^ 2 / (2 * T)) (1 - s / T) s := fun s _ => by
      have h0 : HasDerivAt (fun t : ℝ => t - t ^ 2 / (2 * T)) (1 - ((2 : ℕ) : ℝ) * s ^ (2 - 1) / (2 * T)) s :=
        (hasDerivAt_id s).sub ((hasDerivAt_pow 2 s).div_const (2 * T))
      convert h0 using 1; field_simp [ne_of_gt hT]; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd ((by fun_prop : Continuous fun s => 1 - s / T).intervalIntegrable (μ := volume) 0 T)]
    field_simp [ne_of_gt hT]; ring
  · simp only [hx, ↓reduceIte]
    let G : ℝ → ℝ := fun s => ((1 - s / T) * Real.sin (s * x)) / x - Real.cos (s * x) / (T * x ^ 2)
    have hd : ∀ s ∈ Set.uIcc (0 : ℝ) T, HasDerivAt G ((1 - s / T) * Real.cos (s * x)) s := fun s _ => by
      have hlin : HasDerivAt (fun t : ℝ => t * x) x s := by simpa using (hasDerivAt_id s).mul_const x
      have h1 : HasDerivAt (fun t : ℝ => 1 - t / T) (0 - 1 / T) s := (hasDerivAt_const s (1 : ℝ)).sub ((hasDerivAt_id s).div_const T)
      have h2 := ((h1.mul hlin.sin).div_const x).sub (hlin.cos.div_const (T * x ^ 2))
      convert h2 using 1; field_simp [ne_of_gt hT, hx]; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd ((by fun_prop : Continuous fun s => (1 - s / T) * Real.cos (s * x)).intervalIntegrable (μ := volume) 0 T)]
    simp only [G, div_self (ne_of_gt hT), sub_self, zero_mul, zero_div, zero_sub, Real.sin_zero, Real.cos_zero]
    field_simp [ne_of_gt hT, hx]; ring

private lemma fejerKernel_nonneg {T : ℝ} (hT : 0 < T) (x : ℝ) : 0 ≤ fejerKernel T x := by
  rw [fejerKernel_eval hT x]; split_ifs with hx
  · exact le_of_lt hT
  · have := Real.cos_le_one (T * x); positivity

private lemma fejerKernel_le_lorentzian {T : ℝ} (hT : 0 < T) (x : ℝ) :
    fejerKernel T x ≤ 8 * T / (1 + (T * x) ^ 2) := by
  have hle_T : fejerKernel T x ≤ T := by
    rw [fejerKernel_eq_two_mul_half hT x]
    have h1 := intervalIntegral.integral_mono_on (le_of_lt hT)
      ((by fun_prop : Continuous fun s => (1 - s / T) * Real.cos (s * x)).intervalIntegrable (μ := volume) 0 T)
      ((by fun_prop : Continuous fun s => 1 - s / T).intervalIntegrable (μ := volume) 0 T) fun s hs => by
        have hnn : 0 ≤ 1 - s / T := by rw [sub_nonneg, div_le_one hT]; exact hs.2
        nlinarith [Real.cos_le_one (s * x)]
    have h0 := fejerKernel_eval hT 0; rw [fejerKernel_eq_two_mul_half hT 0] at h0
    simp only [↓reduceIte, mul_zero, Real.cos_zero, mul_one] at h0; linarith
  by_cases h1 : |T * x| ≤ 1
  · have hsq : (T * x) ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg (T * x)]
    rw [le_div_iff₀ (by positivity)]; nlinarith
  · push Not at h1
    have hx : x ≠ 0 := fun hx0 => by subst hx0; simp at h1; linarith
    rw [fejerKernel_eval hT x, ite_eq_right (fun h => absurd h hx)]
    have hcos : 1 - Real.cos (T * x) ≤ 2 := by linarith [Real.neg_one_le_cos (T * x)]
    have hsq : 1 ≤ (T * x) ^ 2 := by rw [← sq_abs]; nlinarith
    have hden1 : 0 < T * x ^ 2 := by positivity
    calc 2 * (1 - Real.cos (T * x)) / (T * x ^ 2) ≤ 4 / (T * x ^ 2) := div_le_div_of_nonneg_right (by linarith) (le_of_lt hden1)
      _ ≤ 8 * T / (1 + (T * x) ^ 2) := by rw [div_le_div_iff₀ hden1 (by positivity)]; nlinarith

private lemma fejerKernel_integral_le {T : ℝ} (hT : 0 < T) {a b : ℝ} (hab : a ≤ b) (c : ℝ) :
    ∫ u in a..b, fejerKernel T (c - u) ≤ 8 * Real.pi := by
  have hcL : Continuous (fun u => fejerKernel T (c - u)) := (fejerKernel_continuous T).comp (continuous_const.sub continuous_id)
  have hcR : Continuous (fun u => 8 * T / (1 + (T * (u - c)) ^ 2)) := continuous_const.div (by fun_prop) fun u => by positivity
  have hmono := intervalIntegral.integral_mono_on hab (hcL.intervalIntegrable (μ := volume) a b) (hcR.intervalIntegrable (μ := volume) a b) fun u _ => by
    rw [show (T * (u - c)) ^ 2 = (T * (c - u)) ^ 2 by ring]; exact fejerKernel_le_lorentzian hT (c - u)
  have hd : ∀ u ∈ Set.uIcc a b, HasDerivAt (fun w => 8 * Real.arctan (T * (w - c))) (8 * T / (1 + (T * (u - c)) ^ 2)) u := fun u _ => by
    have hlin : HasDerivAt (fun w => T * (w - c)) T u := by simpa using ((hasDerivAt_id u).sub_const c).const_mul T
    convert (hlin.arctan).const_mul 8 using 1; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hcR.intervalIntegrable (μ := volume) a b)] at hmono
  linarith [Real.arctan_lt_pi_div_two (T * (b - c)), Real.neg_pi_div_two_lt_arctan (T * (a - c))]

private lemma integral_inv_sin_le {η : ℝ} (hη0 : 0 < η) (hη : η ≤ Real.pi / 2) :
    ∫ θ in η..(Real.pi - η), (Real.sin θ)⁻¹ ≤ Real.pi * Real.log (Real.pi / (2 * η)) := by
  have hc : ContinuousOn (fun θ => (Real.sin θ)⁻¹) (Set.uIcc η (Real.pi - η)) := fun θ hθ => by
    rw [Set.uIcc_of_le (by linarith)] at hθ
    exact (Real.continuous_sin.continuousAt.inv₀ (ne_of_gt (Real.sin_pos_of_pos_of_lt_pi (by linarith [hθ.1]) (by linarith [hθ.2])))).continuousWithinAt
  have hi1 : IntervalIntegrable (fun θ => (Real.sin θ)⁻¹) volume η (Real.pi / 2) :=
    (hc.mono (by rw [Set.uIcc_of_le hη, Set.uIcc_of_le (by linarith)]; exact Set.Icc_subset_Icc le_rfl (by linarith))).intervalIntegrable
  have hi2 : IntervalIntegrable (fun θ => (Real.sin θ)⁻¹) volume (Real.pi / 2) (Real.pi - η) :=
    (hc.mono (by rw [Set.uIcc_of_le (by linarith : Real.pi / 2 ≤ Real.pi - η), Set.uIcc_of_le (by linarith)]; exact Set.Icc_subset_Icc (by linarith) le_rfl)).intervalIntegrable
  have hsym : ∫ θ in (Real.pi / 2)..(Real.pi - η), (Real.sin θ)⁻¹ = ∫ θ in η..(Real.pi / 2), (Real.sin θ)⁻¹ := by
    simpa [Real.sin_pi_sub, show Real.pi - Real.pi / 2 = Real.pi / 2 by ring] using
      (intervalIntegral.integral_comp_sub_left (fun θ => (Real.sin θ)⁻¹) Real.pi (a := η) (b := Real.pi / 2)).symm
  rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2, hsym, ← two_mul]
  have hinv_c : ContinuousOn (fun θ : ℝ => (Real.pi / 2) * θ⁻¹) (Set.uIcc η (Real.pi / 2)) :=
    continuousOn_const.mul (continuousOn_inv₀.mono fun x hx => by rw [Set.uIcc_of_le hη] at hx; exact ne_of_gt (by linarith [hx.1]))
  have hdom := intervalIntegral.integral_mono_on hη hi1 (hinv_c.intervalIntegrable (μ := volume)) fun θ hθ => by
    have hθp : 0 < θ := lt_of_lt_of_le hη0 hθ.1
    have hsin : (2 / Real.pi) * θ ≤ Real.sin θ := Real.mul_le_sin (le_of_lt hθp) hθ.2
    calc (Real.sin θ)⁻¹ ≤ ((2 / Real.pi) * θ)⁻¹ := inv_anti₀ (mul_pos (div_pos (by norm_num) Real.pi_pos) hθp) hsin
      _ = (Real.pi / 2) * θ⁻¹ := by field_simp [ne_of_gt Real.pi_pos, ne_of_gt hθp]
  have hlog : ∫ θ in η..(Real.pi / 2), (Real.pi / 2) * θ⁻¹ = (Real.pi / 2) * Real.log (Real.pi / (2 * η)) := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun θ => (Real.pi / 2) * Real.log θ)
      (fun θ hθ => by rw [Set.uIcc_of_le hη] at hθ; exact (Real.hasDerivAt_log (ne_of_gt (lt_of_lt_of_le hη0 hθ.1))).const_mul (Real.pi / 2))
      (hinv_c.intervalIntegrable (μ := volume)), ← mul_sub, ← Real.log_div (by positivity) (ne_of_gt hη0), div_div, mul_comm 2 η]
  linarith

private noncomputable def besselArc (m : ℤ) (a b s : ℝ) : ℂ :=
  ∫ θ in a..b, Complex.exp (Complex.I * ((m : ℂ) * (θ : ℂ) - 2 * (s : ℂ) * (Real.cos θ : ℂ)))

private noncomputable def fejerSym1 (T θ φ : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (Real.sin θ)⁻¹ * (fejerKernel T (2 * Real.cos θ - 2 * Real.cos φ) * Real.sin φ)

private lemma fejerKernel_cos_double_integral_le {η T : ℝ} (hη0 : 0 < η) (hη : η ≤ Real.pi / 2) (hT : 0 < T) :
    ∫ θ in η..(Real.pi - η), ∫ φ in η..(Real.pi - η), fejerKernel T (2 * Real.cos θ - 2 * Real.cos φ) ≤
      4 * Real.pi ^ 2 * Real.log (Real.pi / (2 * η)) := by
  have hab : η ≤ Real.pi - η := by linarith
  have hKc : Continuous (fun p : ℝ × ℝ => fejerKernel T (2 * Real.cos p.1 - 2 * Real.cos p.2)) :=
    (fejerKernel_continuous T).comp (by fun_prop)
  have hsin_pos : ∀ θ ∈ Set.uIcc η (Real.pi - η), 0 < Real.sin θ := fun θ hθ => by
    rw [Set.uIcc_of_le hab] at hθ; exact Real.sin_pos_of_pos_of_lt_pi (by linarith [hθ.1]) (by linarith [hθ.2])
  have hcg1 : ContinuousOn (fun p : ℝ × ℝ => fejerSym1 T p.1 p.2) (Set.uIcc η (Real.pi - η) ×ˢ Set.uIcc η (Real.pi - η)) := fun ⟨θ, φ⟩ ⟨hθ, _⟩ => by
    unfold fejerSym1
    have ha : ContinuousAt (fun p : ℝ × ℝ => (1 / 2 : ℝ) * (Real.sin p.1)⁻¹) (θ, φ) :=
      continuousAt_const.mul ((Real.continuous_sin.comp continuous_fst).continuousAt.inv₀ (ne_of_gt (hsin_pos θ hθ)))
    have hb : ContinuousAt (fun p : ℝ × ℝ => fejerKernel T (2 * Real.cos p.1 - 2 * Real.cos p.2) * Real.sin p.2) (θ, φ) :=
      hKc.continuousAt.mul (Real.continuous_sin.comp continuous_snd).continuousAt
    exact (ha.mul hb).continuousWithinAt
  have hcg2 : ContinuousOn (fun p : ℝ × ℝ => fejerSym1 T p.2 p.1) (Set.uIcc η (Real.pi - η) ×ˢ Set.uIcc η (Real.pi - η)) := fun ⟨θ, φ⟩ ⟨_, hφ⟩ => by
    unfold fejerSym1
    have hKc' : Continuous (fun p : ℝ × ℝ => fejerKernel T (2 * Real.cos p.2 - 2 * Real.cos p.1)) :=
      (fejerKernel_continuous T).comp ((continuous_const.mul (Real.continuous_cos.comp continuous_snd)).sub (continuous_const.mul (Real.continuous_cos.comp continuous_fst)))
    have ha : ContinuousAt (fun p : ℝ × ℝ => (1 / 2 : ℝ) * (Real.sin p.2)⁻¹) (θ, φ) :=
      continuousAt_const.mul ((Real.continuous_sin.comp continuous_snd).continuousAt.inv₀ (ne_of_gt (hsin_pos φ hφ)))
    have hb : ContinuousAt (fun p : ℝ × ℝ => fejerKernel T (2 * Real.cos p.2 - 2 * Real.cos p.1) * Real.sin p.1) (θ, φ) :=
      hKc'.continuousAt.mul (Real.continuous_sin.comp continuous_fst).continuousAt
    exact (ha.mul hb).continuousWithinAt
  have hswap : ∫ θ in η..(Real.pi - η), ∫ φ in η..(Real.pi - η), fejerSym1 T φ θ =
      ∫ θ in η..(Real.pi - η), ∫ φ in η..(Real.pi - η), fejerSym1 T θ φ :=
    intervalIntegral_swap_continuousOn hcg2
  have hinner_c : Continuous (fun θ => ∫ φ in η..(Real.pi - η), fejerKernel T (2 * Real.cos θ - 2 * Real.cos φ) * Real.sin φ) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (hKc.mul (Real.continuous_sin.comp continuous_snd)) η (Real.pi - η)
  have hsin_c : ContinuousOn (fun θ => (Real.sin θ)⁻¹) (Set.uIcc η (Real.pi - η)) := fun θ hθ =>
    (Real.continuous_sin.continuousAt.inv₀ (ne_of_gt (hsin_pos θ hθ))).continuousWithinAt
  have hint_g1 : IntervalIntegrable (fun θ => ∫ φ in η..(Real.pi - η), fejerSym1 T θ φ) volume η (Real.pi - η) := by
    have heq : (fun θ => ∫ φ in η..(Real.pi - η), fejerSym1 T θ φ) = fun θ => (1 / 2 : ℝ) * (Real.sin θ)⁻¹ *
        ∫ φ in η..(Real.pi - η), fejerKernel T (2 * Real.cos θ - 2 * Real.cos φ) * Real.sin φ := funext fun θ => by
      simp only [fejerSym1, intervalIntegral.integral_const_mul]
    rw [heq]; exact ((continuousOn_const.mul hsin_c).mul hinner_c.continuousOn).intervalIntegrable (μ := volume)
  have hint_g2 : IntervalIntegrable (fun θ => ∫ φ in η..(Real.pi - η), fejerSym1 T φ θ) volume η (Real.pi - η) := by
    have hint2 : Integrable (fun p : ℝ × ℝ => fejerSym1 T p.2 p.1) ((volume.restrict (Set.Ioc η (Real.pi - η))).prod (volume.restrict (Set.Ioc η (Real.pi - η)))) := by
      rw [Measure.prod_restrict]
      exact (hcg2.integrableOn_compact (isCompact_uIcc.prod isCompact_uIcc)).mono_set
        (Set.prod_mono (Set.Ioc_subset_Icc_self.trans (by rw [Set.uIcc_of_le hab])) (Set.Ioc_subset_Icc_self.trans (by rw [Set.uIcc_of_le hab])))
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
    exact hint2.integral_prod_left.congr (Filter.Eventually.of_forall fun θ => (intervalIntegral.integral_of_le hab).symm)
  have hsym_le : ∫ θ in η..(Real.pi - η), ∫ φ in η..(Real.pi - η), fejerKernel T (2 * Real.cos θ - 2 * Real.cos φ) ≤
      ∫ θ in η..(Real.pi - η), (Real.sin θ)⁻¹ * ∫ φ in η..(Real.pi - η), fejerKernel T (2 * Real.cos θ - 2 * Real.cos φ) * Real.sin φ := by
    have hpt : ∀ θ ∈ Set.Icc η (Real.pi - η), ∫ φ in η..(Real.pi - η), fejerKernel T (2 * Real.cos θ - 2 * Real.cos φ) ≤
        (∫ φ in η..(Real.pi - η), fejerSym1 T θ φ) + (∫ φ in η..(Real.pi - η), fejerSym1 T φ θ) := fun θ hθ => by
      have hθu : θ ∈ Set.uIcc η (Real.pi - η) := by rwa [Set.uIcc_of_le hab]
      have hKθ : Continuous (fun φ : ℝ => fejerKernel T (2 * Real.cos θ - 2 * Real.cos φ)) :=
        (fejerKernel_continuous T).comp (continuous_const.sub (continuous_const.mul Real.continuous_cos))
      have hg1i : IntervalIntegrable (fun φ => fejerSym1 T θ φ) volume η (Real.pi - η) :=
        (continuous_const.mul (hKθ.mul Real.continuous_sin)).intervalIntegrable (μ := volume) η (Real.pi - η)
      have hsin_inv : ContinuousOn (fun φ => (Real.sin φ)⁻¹) (Set.uIcc η (Real.pi - η)) := hsin_c
      have hKθ' : Continuous (fun φ : ℝ => fejerKernel T (2 * Real.cos φ - 2 * Real.cos θ)) :=
        (fejerKernel_continuous T).comp ((continuous_const.mul Real.continuous_cos).sub continuous_const)
      have hg2i : IntervalIntegrable (fun φ => fejerSym1 T φ θ) volume η (Real.pi - η) :=
        ((continuousOn_const.mul hsin_inv).mul (hKθ'.continuousOn.mul continuousOn_const)).intervalIntegrable (μ := volume)
      rw [← intervalIntegral.integral_add hg1i hg2i]
      refine intervalIntegral.integral_mono_on hab (hKθ.intervalIntegrable (μ := volume) η (Real.pi - η)) (hg1i.add hg2i) fun φ hφ => ?_
      have hsθ := hsin_pos θ hθu; have hsφ := hsin_pos φ (by rwa [Set.uIcc_of_le hab])
      have hKnn := fejerKernel_nonneg hT (2 * Real.cos θ - 2 * Real.cos φ)
      have heven : fejerKernel T (2 * Real.cos φ - 2 * Real.cos θ) = fejerKernel T (2 * Real.cos θ - 2 * Real.cos φ) := by
        rw [show 2 * Real.cos φ - 2 * Real.cos θ = -(2 * Real.cos θ - 2 * Real.cos φ) by ring, fejerKernel_even]
      have hdiff : (1 / 2 : ℝ) * (Real.sin φ / Real.sin θ + Real.sin θ / Real.sin φ) - 1 =
          (Real.sin φ - Real.sin θ) ^ 2 / (2 * (Real.sin θ * Real.sin φ)) := by field_simp [ne_of_gt hsθ, ne_of_gt hsφ]; ring
      have ham : (1 : ℝ) ≤ (1 / 2 : ℝ) * (Real.sin φ / Real.sin θ + Real.sin θ / Real.sin φ) := by
        linarith [show 0 ≤ (Real.sin φ - Real.sin θ) ^ 2 / (2 * (Real.sin θ * Real.sin φ)) by positivity]
      have heq : fejerSym1 T θ φ + fejerSym1 T φ θ =
          ((1 / 2 : ℝ) * (Real.sin φ / Real.sin θ + Real.sin θ / Real.sin φ)) * fejerKernel T (2 * Real.cos θ - 2 * Real.cos φ) := by
        simp only [fejerSym1, heven]; ring
      rw [heq]; exact le_mul_of_one_le_left hKnn ham
    have hKc_out : Continuous (fun θ => ∫ φ in η..(Real.pi - η), fejerKernel T (2 * Real.cos θ - 2 * Real.cos φ)) :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hKc η (Real.pi - η)
    have hsum := intervalIntegral.integral_mono_on hab (hKc_out.intervalIntegrable (μ := volume) η (Real.pi - η)) (hint_g1.add hint_g2) hpt
    rw [intervalIntegral.integral_add hint_g1 hint_g2, hswap, ← two_mul] at hsum
    have h2g1 : 2 * ∫ θ in η..(Real.pi - η), ∫ φ in η..(Real.pi - η), fejerSym1 T θ φ =
        ∫ θ in η..(Real.pi - η), (Real.sin θ)⁻¹ * ∫ φ in η..(Real.pi - η), fejerKernel T (2 * Real.cos θ - 2 * Real.cos φ) * Real.sin φ := by
      rw [← intervalIntegral.integral_const_mul]; refine intervalIntegral.integral_congr fun θ _ => ?_
      simp only [fejerSym1, intervalIntegral.integral_const_mul]; ring
    exact hsum.trans_eq h2g1
  have hinner_bd : ∀ θ : ℝ, ∫ φ in η..(Real.pi - η), fejerKernel T (2 * Real.cos θ - 2 * Real.cos φ) * Real.sin φ ≤ 4 * Real.pi := fun θ => by
    have hsub := intervalIntegral.integral_comp_mul_deriv (a := η) (b := Real.pi - η)
      (f := fun φ => 2 * Real.cos φ) (f' := fun φ => -2 * Real.sin φ) (g := fun u => fejerKernel T (2 * Real.cos θ - u))
      (fun φ _ => by simpa using (Real.hasDerivAt_cos φ).const_mul 2)
      (by fun_prop : Continuous fun φ => -2 * Real.sin φ).continuousOn
      ((fejerKernel_continuous T).comp (continuous_const.sub continuous_id))
    have hrew : ∫ φ in η..(Real.pi - η), fejerKernel T (2 * Real.cos θ - 2 * Real.cos φ) * (-2 * Real.sin φ) =
        (-2 : ℝ) * ∫ φ in η..(Real.pi - η), fejerKernel T (2 * Real.cos θ - 2 * Real.cos φ) * Real.sin φ := by
      rw [← intervalIntegral.integral_const_mul]; exact intervalIntegral.integral_congr fun φ _ => by ring
    simp only [Function.comp_apply] at hsub
    rw [hrew, intervalIntegral.integral_symm (2 * Real.cos (Real.pi - η)) (2 * Real.cos η)] at hsub
    have hcos_le : 2 * Real.cos (Real.pi - η) ≤ 2 * Real.cos η := by
      rw [Real.cos_pi_sub]; linarith [Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hη⟩]
    have h1 := fejerKernel_integral_le hT hcos_le (2 * Real.cos θ)
    have h2 : ∫ φ in η..(Real.pi - η), fejerKernel T (2 * Real.cos θ - 2 * Real.cos φ) * Real.sin φ =
        (1 / 2 : ℝ) * ∫ u in (2 * Real.cos (Real.pi - η))..(2 * Real.cos η), fejerKernel T (2 * Real.cos θ - u) := by
      calc ∫ φ in η..(Real.pi - η), fejerKernel T (2 * Real.cos θ - 2 * Real.cos φ) * Real.sin φ
          = -(1 / 2 : ℝ) * ((-2 : ℝ) * ∫ φ in η..(Real.pi - η), fejerKernel T (2 * Real.cos θ - 2 * Real.cos φ) * Real.sin φ) := by ring
        _ = -(1 / 2 : ℝ) * (-(∫ u in (2 * Real.cos (Real.pi - η))..(2 * Real.cos η), fejerKernel T (2 * Real.cos θ - u))) := by rw [hsub]
        _ = (1 / 2 : ℝ) * ∫ u in (2 * Real.cos (Real.pi - η))..(2 * Real.cos η), fejerKernel T (2 * Real.cos θ - u) := by ring
    rw [h2]; exact (mul_le_mul_of_nonneg_left h1 (by norm_num)).trans_eq (by ring)
  have houter_bd : ∫ θ in η..(Real.pi - η), (Real.sin θ)⁻¹ * ∫ φ in η..(Real.pi - η), fejerKernel T (2 * Real.cos θ - 2 * Real.cos φ) * Real.sin φ ≤
      4 * Real.pi * ∫ θ in η..(Real.pi - η), (Real.sin θ)⁻¹ := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_mono_on hab ((hsin_c.mul hinner_c.continuousOn).intervalIntegrable (μ := volume))
      ((continuousOn_const.mul hsin_c).intervalIntegrable (μ := volume)) fun θ hθ => by
        have hs := inv_nonneg.mpr (le_of_lt (hsin_pos θ (by rwa [Set.uIcc_of_le hab])))
        exact (mul_le_mul_of_nonneg_left (hinner_bd θ) hs).trans_eq (mul_comm _ _)
  calc _ ≤ 4 * Real.pi * ∫ θ in η..(Real.pi - η), (Real.sin θ)⁻¹ := hsym_le.trans houter_bd
    _ ≤ 4 * Real.pi * (Real.pi * Real.log (Real.pi / (2 * η))) := mul_le_mul_of_nonneg_left (integral_inv_sin_le hη0 hη) (by positivity)
    _ = 4 * Real.pi ^ 2 * Real.log (Real.pi / (2 * η)) := by ring

private lemma besselArc_fejer_bound (m : ℤ) {η T : ℝ} (hη0 : 0 < η) (hη : η ≤ Real.pi / 2) (hT : 0 < T) :
    ∫ s in (-T)..T, (1 - |s| / T) * ‖besselArc m η (Real.pi - η) s‖ ^ 2 ≤ 4 * Real.pi ^ 2 * Real.log (Real.pi / (2 * η)) := by
  have hab : η ≤ Real.pi - η := by linarith
  have hpt : ∀ s : ℝ, ‖besselArc m η (Real.pi - η) s‖ ^ 2 =
      ∫ θ in η..(Real.pi - η), ∫ φ in η..(Real.pi - η), Real.cos ((m : ℝ) * (θ - φ) - s * (2 * Real.cos θ - 2 * Real.cos φ)) := fun s => by
    let e : ℝ → ℂ := fun θ => Complex.exp (Complex.I * ((m : ℂ) * (θ : ℂ) - 2 * (s : ℂ) * (Real.cos θ : ℂ)))
    have hce : Continuous e := by fun_prop
    have hst : star (besselArc m η (Real.pi - η) s) = ∫ φ in η..(Real.pi - η), star (e φ) := by
      simpa [besselArc, e, RCLike.star_def] using
        (Complex.conjCLE.toContinuousLinearMap.intervalIntegral_comp_comm (hce.intervalIntegrable (μ := volume) η (Real.pi - η))).symm
    have hmul : besselArc m η (Real.pi - η) s * star (besselArc m η (Real.pi - η) s) =
        ∫ θ in η..(Real.pi - η), ∫ φ in η..(Real.pi - η), e θ * star (e φ) := by
      rw [hst, besselArc, ← intervalIntegral.integral_mul_const]
      exact intervalIntegral.integral_congr fun θ _ => (intervalIntegral.integral_const_mul (e θ) _).symm
    have hre1 : ‖besselArc m η (Real.pi - η) s‖ ^ 2 = (besselArc m η (Real.pi - η) s * star (besselArc m η (Real.pi - η) s)).re := by
      rw [RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
    rw [hre1, hmul]
    have h2 : Continuous (fun p : ℝ × ℝ => e p.1 * star (e p.2)) := (hce.comp continuous_fst).mul (continuous_star.comp (hce.comp continuous_snd))
    have hc1 : Continuous (fun θ : ℝ => ∫ φ in η..(Real.pi - η), e θ * star (e φ)) :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' h2 η (Real.pi - η)
    change Complex.reCLM (∫ θ in η..(Real.pi - η), ∫ φ in η..(Real.pi - η), e θ * star (e φ)) = _
    rw [← Complex.reCLM.intervalIntegral_comp_comm (hc1.intervalIntegrable (μ := volume) η (Real.pi - η))]
    refine intervalIntegral.integral_congr fun θ _ => ?_
    have hc2 : Continuous (fun φ : ℝ => e θ * star (e φ)) := continuous_const.mul (continuous_star.comp hce)
    change Complex.reCLM (∫ φ in η..(Real.pi - η), e θ * star (e φ)) = _
    rw [← Complex.reCLM.intervalIntegral_comp_comm (hc2.intervalIntegrable (μ := volume) η (Real.pi - η))]
    refine intervalIntegral.integral_congr fun φ _ => ?_
    have hprod : e θ * star (e φ) = Complex.exp ((((m : ℝ) * (θ - φ) - s * (2 * Real.cos θ - 2 * Real.cos φ) : ℝ) : ℂ) * Complex.I) := by
      simp only [e, RCLike.star_def, ← Complex.exp_conj, ← Complex.exp_add, map_mul, map_sub,
        Complex.conj_I, Complex.conj_ofReal, map_intCast, map_ofNat]
      congr 1; push_cast; ring
    change (e θ * star (e φ)).re = _; rw [hprod, Complex.exp_ofReal_mul_I_re]
  simp_rw [hpt]
  have hpull : ∀ s : ℝ, (1 - |s| / T) * ∫ θ in η..(Real.pi - η), ∫ φ in η..(Real.pi - η),
      Real.cos ((m : ℝ) * (θ - φ) - s * (2 * Real.cos θ - 2 * Real.cos φ)) =
      ∫ θ in η..(Real.pi - η), ∫ φ in η..(Real.pi - η),
        (1 - |s| / T) * Real.cos ((m : ℝ) * (θ - φ) - s * (2 * Real.cos θ - 2 * Real.cos φ)) := fun s => by
    rw [← intervalIntegral.integral_const_mul]; exact intervalIntegral.integral_congr fun θ _ => (intervalIntegral.integral_const_mul _ _).symm
  simp_rw [hpull]
  have hcont_sθ : Continuous (fun p : ℝ × ℝ => ∫ φ in η..(Real.pi - η),
      (1 - |p.1| / T) * Real.cos ((m : ℝ) * (p.2 - φ) - p.1 * (2 * Real.cos p.2 - 2 * Real.cos φ))) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (by fun_prop : Continuous fun q : (ℝ × ℝ) × ℝ => (1 - |q.1.1| / T) * Real.cos ((m : ℝ) * (q.1.2 - q.2) - q.1.1 * (2 * Real.cos q.1.2 - 2 * Real.cos q.2)))
      η (Real.pi - η)
  rw [intervalIntegral_swap_continuousOn hcont_sθ.continuousOn]
  have hstep2 : ∀ θ : ℝ, ∫ s in (-T)..T, ∫ φ in η..(Real.pi - η), (1 - |s| / T) * Real.cos ((m : ℝ) * (θ - φ) - s * (2 * Real.cos θ - 2 * Real.cos φ)) =
      ∫ φ in η..(Real.pi - η), Real.cos ((m : ℝ) * (θ - φ)) * fejerKernel T (2 * Real.cos θ - 2 * Real.cos φ) := fun θ => by
    rw [intervalIntegral_swap_continuousOn (by fun_prop : Continuous fun p : ℝ × ℝ =>
      (1 - |p.1| / T) * Real.cos ((m : ℝ) * (θ - p.2) - p.1 * (2 * Real.cos θ - 2 * Real.cos p.2))).continuousOn]
    refine intervalIntegral.integral_congr fun φ _ => ?_
    have hodd : ∫ s in (-T)..T, (1 - |s| / T) * Real.sin (s * (2 * Real.cos θ - 2 * Real.cos φ)) = 0 := by
      have h1 := intervalIntegral.integral_comp_neg (a := -T) (b := T) (fun s => (1 - |s| / T) * Real.sin (s * (2 * Real.cos θ - 2 * Real.cos φ)))
      simp only [neg_neg, abs_neg, neg_mul, Real.sin_neg, mul_neg, intervalIntegral.integral_neg] at h1
      exact eq_zero_of_neg_eq h1
    have hexp : ∀ s : ℝ, (1 - |s| / T) * Real.cos ((m : ℝ) * (θ - φ) - s * (2 * Real.cos θ - 2 * Real.cos φ)) =
        Real.cos ((m : ℝ) * (θ - φ)) * ((1 - |s| / T) * Real.cos (s * (2 * Real.cos θ - 2 * Real.cos φ))) +
        Real.sin ((m : ℝ) * (θ - φ)) * ((1 - |s| / T) * Real.sin (s * (2 * Real.cos θ - 2 * Real.cos φ))) := fun s => by rw [Real.cos_sub]; ring
    simp_rw [hexp]
    have hc1 : Continuous (fun s => Real.cos ((m : ℝ) * (θ - φ)) * ((1 - |s| / T) * Real.cos (s * (2 * Real.cos θ - 2 * Real.cos φ)))) := by fun_prop
    have hc2 : Continuous (fun s => Real.sin ((m : ℝ) * (θ - φ)) * ((1 - |s| / T) * Real.sin (s * (2 * Real.cos θ - 2 * Real.cos φ)))) := by fun_prop
    rw [intervalIntegral.integral_add (hc1.intervalIntegrable (μ := volume) (-T) T) (hc2.intervalIntegrable (μ := volume) (-T) T),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hodd, mul_zero, add_zero]; rfl
  simp_rw [hstep2]
  have hKc : Continuous (fun p : ℝ × ℝ => fejerKernel T (2 * Real.cos p.1 - 2 * Real.cos p.2)) := (fejerKernel_continuous T).comp (by fun_prop)
  have hMc : Continuous (fun p : ℝ × ℝ => Real.cos ((m : ℝ) * (p.1 - p.2)) * fejerKernel T (2 * Real.cos p.1 - 2 * Real.cos p.2)) :=
    (by fun_prop : Continuous fun p : ℝ × ℝ => Real.cos ((m : ℝ) * (p.1 - p.2))).mul hKc
  have hKc_out : Continuous (fun θ => ∫ φ in η..(Real.pi - η), fejerKernel T (2 * Real.cos θ - 2 * Real.cos φ)) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hKc η (Real.pi - η)
  have hMc_out : Continuous (fun θ => ∫ φ in η..(Real.pi - η), Real.cos ((m : ℝ) * (θ - φ)) * fejerKernel T (2 * Real.cos θ - 2 * Real.cos φ)) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hMc η (Real.pi - η)
  have hleK : ∫ θ in η..(Real.pi - η), ∫ φ in η..(Real.pi - η),
        Real.cos ((m : ℝ) * (θ - φ)) * fejerKernel T (2 * Real.cos θ - 2 * Real.cos φ) ≤
      ∫ θ in η..(Real.pi - η), ∫ φ in η..(Real.pi - η), fejerKernel T (2 * Real.cos θ - 2 * Real.cos φ) :=
    intervalIntegral.integral_mono_on hab (hMc_out.intervalIntegrable (μ := volume) η (Real.pi - η))
      (hKc_out.intervalIntegrable (μ := volume) η (Real.pi - η)) fun θ _ => by
        have hKθ : Continuous (fun φ : ℝ => fejerKernel T (2 * Real.cos θ - 2 * Real.cos φ)) :=
          (fejerKernel_continuous T).comp (continuous_const.sub (continuous_const.mul Real.continuous_cos))
        have hMθ : Continuous (fun φ : ℝ => Real.cos ((m : ℝ) * (θ - φ)) * fejerKernel T (2 * Real.cos θ - 2 * Real.cos φ)) :=
          (by fun_prop : Continuous fun φ : ℝ => Real.cos ((m : ℝ) * (θ - φ))).mul hKθ
        exact intervalIntegral.integral_mono_on hab (hMθ.intervalIntegrable (μ := volume) η (Real.pi - η))
          (hKθ.intervalIntegrable (μ := volume) η (Real.pi - η)) fun φ _ =>
            mul_le_of_le_one_left (fejerKernel_nonneg hT _) (Real.cos_le_one _)
  exact hleK.trans (fejerKernel_cos_double_integral_le hη0 hη hT)

/-- Uniform dyadic `L²` bound `∫_U^{2U} ‖b_m(s)‖² ds ≤ 20 log(2 U)` for all `m : ℤ` and `U ≥ 1`. -/
theorem bessel1D_L2_dyadic_bound (m : ℤ) {U : ℝ} (hU : 1 ≤ U) :
    ∫ s in U..(2 * U), ‖bessel1D m s‖ ^ 2 ≤ 20 * Real.log (2 * U) := by
  have hUpos : 0 < U := by linarith
  have hpi := two_le_pi_and_le_four
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log (2 * U) := half_le_log_two.trans (Real.log_le_log (by norm_num) (by linarith))
  have hc_arc : ∀ (n : ℤ) (a b : ℝ), Continuous (fun s => ‖besselArc n a b s‖ ^ 2) := fun n a b =>
    (continuous_norm.comp (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (by fun_prop : Continuous fun p : ℝ × ℝ => Complex.exp (Complex.I * ((n : ℂ) * (p.2 : ℂ) - 2 * (p.1 : ℂ) * (Real.cos p.2 : ℂ)))) a b)).pow 2
  have hhalf : ∀ n : ℤ, ∫ s in U..(2 * U), ‖besselArc n 0 Real.pi s‖ ^ 2 ≤ (16 * Real.pi ^ 2 + 16) * Real.log (2 * U) := fun n => by
    let η : ℝ := (Real.sqrt U)⁻¹
    have hη0 : 0 < η := inv_pos.mpr (Real.sqrt_pos.mpr hUpos)
    have hη : η ≤ Real.pi / 2 := (inv_le_one_of_one_le₀ (by simpa using Real.sqrt_le_sqrt hU)).trans (by linarith)
    have hsplit_arc : ∀ s : ℝ, besselArc n 0 Real.pi s =
        besselArc n 0 η s + besselArc n η (Real.pi - η) s + besselArc n (Real.pi - η) Real.pi s := fun s => by
      have hc : Continuous (fun θ : ℝ => Complex.exp (Complex.I * ((n : ℂ) * (θ : ℂ) - 2 * (s : ℂ) * (Real.cos θ : ℂ)))) := by fun_prop
      unfold besselArc
      rw [intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable 0 η) (hc.intervalIntegrable η (Real.pi - η)),
        intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable 0 (Real.pi - η)) (hc.intervalIntegrable (Real.pi - η) Real.pi)]
    have htail_bd : ∀ s : ℝ, ‖besselArc n 0 η s‖ ≤ η ∧ ‖besselArc n (Real.pi - η) Real.pi s‖ ≤ η := fun s => by
      have hnorm : ∀ θ : ℝ, ‖Complex.exp (Complex.I * ((n : ℂ) * (θ : ℂ) - 2 * (s : ℂ) * (Real.cos θ : ℂ)))‖ ≤ 1 := fun θ => by
        rw [show Complex.I * ((n : ℂ) * (θ : ℂ) - 2 * (s : ℂ) * (Real.cos θ : ℂ)) =
          ((((n : ℝ) * θ - 2 * s * Real.cos θ : ℝ) : ℂ) * Complex.I) by push_cast; ring, Complex.norm_exp_ofReal_mul_I]
      refine ⟨?_, ?_⟩
      · have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := η) (C := 1) (fun θ _ => hnorm θ)
        rw [sub_zero, abs_of_pos hη0, one_mul] at h1; exact h1
      · have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := Real.pi - η) (b := Real.pi) (C := 1) (fun θ _ => hnorm θ)
        rw [sub_sub_cancel, abs_of_pos hη0, one_mul] at h1; exact h1
    have hpt : ∀ s : ℝ, ‖besselArc n 0 Real.pi s‖ ^ 2 ≤ 2 * ‖besselArc n η (Real.pi - η) s‖ ^ 2 + 8 * η ^ 2 := fun s => by
      have h1 : ‖besselArc n 0 Real.pi s‖ ≤ ‖besselArc n η (Real.pi - η) s‖ + 2 * η := by
        rw [hsplit_arc s, show besselArc n 0 η s + besselArc n η (Real.pi - η) s + besselArc n (Real.pi - η) Real.pi s =
          besselArc n η (Real.pi - η) s + (besselArc n 0 η s + besselArc n (Real.pi - η) Real.pi s) by ring]
        have ha := norm_add_le (besselArc n η (Real.pi - η) s) (besselArc n 0 η s + besselArc n (Real.pi - η) Real.pi s)
        have hb := norm_add_le (besselArc n 0 η s) (besselArc n (Real.pi - η) Real.pi s)
        linarith [(htail_bd s).1, (htail_bd s).2]
      nlinarith [sq_nonneg (‖besselArc n η (Real.pi - η) s‖ - 2 * η), norm_nonneg (besselArc n 0 Real.pi s)]
    have hstep : ∫ s in U..(2 * U), ‖besselArc n 0 Real.pi s‖ ^ 2 ≤
        2 * (∫ s in U..(2 * U), ‖besselArc n η (Real.pi - η) s‖ ^ 2) + 8 * η ^ 2 * U := by
      have hcL2 : Continuous (fun s => 2 * ‖besselArc n η (Real.pi - η) s‖ ^ 2) := continuous_const.mul (hc_arc n η (Real.pi - η))
      have hcR : Continuous (fun s => 2 * ‖besselArc n η (Real.pi - η) s‖ ^ 2 + 8 * η ^ 2) := hcL2.add continuous_const
      have hm := intervalIntegral.integral_mono_on (by linarith) ((hc_arc n 0 Real.pi).intervalIntegrable (μ := volume) U (2 * U))
        (hcR.intervalIntegrable (μ := volume) U (2 * U)) fun s _ => hpt s
      rw [intervalIntegral.integral_add (hcL2.intervalIntegrable (μ := volume) U (2 * U))
        (intervalIntegrable_const (c := 8 * η ^ 2) (μ := volume)), intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul] at hm
      linarith
    have hcf : Continuous (fun s => (1 - |s| / (4 * U)) * ‖besselArc n η (Real.pi - η) s‖ ^ 2) :=
      (by fun_prop : Continuous fun s => 1 - |s| / (4 * U)).mul (hc_arc n η (Real.pi - η))
    have hmid : ∫ s in U..(2 * U), ‖besselArc n η (Real.pi - η) s‖ ^ 2 ≤
        2 * ∫ s in (-(4 * U))..(4 * U), (1 - |s| / (4 * U)) * ‖besselArc n η (Real.pi - η) s‖ ^ 2 := by
      have h1 : ∫ s in U..(2 * U), ‖besselArc n η (Real.pi - η) s‖ ^ 2 ≤
          2 * ∫ s in U..(2 * U), (1 - |s| / (4 * U)) * ‖besselArc n η (Real.pi - η) s‖ ^ 2 := by
        rw [← intervalIntegral.integral_const_mul]
        exact intervalIntegral.integral_mono_on (by linarith) ((hc_arc n η (Real.pi - η)).intervalIntegrable (μ := volume) U (2 * U))
          ((continuous_const.mul hcf).intervalIntegrable (μ := volume) U (2 * U)) fun s hs => by
            rw [abs_of_nonneg (by linarith [hs.1])]
            have hle : s / (4 * U) ≤ 1 / 2 := by rw [div_le_iff₀ (by positivity)]; linarith [hs.2]
            nlinarith [sq_nonneg ‖besselArc n η (Real.pi - η) s‖]
      have hnn : ∀ s ∈ Set.Icc (-(4 * U)) (4 * U), 0 ≤ (1 - |s| / (4 * U)) * ‖besselArc n η (Real.pi - η) s‖ ^ 2 := fun s hs =>
        mul_nonneg (by rw [sub_nonneg, div_le_one (by positivity)]; exact abs_le.mpr hs) (sq_nonneg _)
      have h12 := (intervalIntegral.integral_add_adjacent_intervals (hcf.intervalIntegrable (μ := volume) (-(4 * U)) U) (hcf.intervalIntegrable (μ := volume) U (2 * U))).symm
      have h23 := (intervalIntegral.integral_add_adjacent_intervals (hcf.intervalIntegrable (μ := volume) (-(4 * U)) (2 * U)) (hcf.intervalIntegrable (μ := volume) (2 * U) (4 * U))).symm
      have ha_nn := intervalIntegral.integral_nonneg (μ := volume) (by linarith : -(4 * U) ≤ U) fun s hs => hnn s ⟨hs.1, by linarith [hs.2]⟩
      have hb_nn := intervalIntegral.integral_nonneg (μ := volume) (by linarith : 2 * U ≤ 4 * U) fun s hs => hnn s ⟨by linarith [hs.1], hs.2⟩
      linarith
    have hfej := besselArc_fejer_bound n hη0 hη (by positivity : 0 < 4 * U)
    have hlog_le : Real.log (Real.pi / (2 * η)) ≤ Real.log (2 * U) := by
      refine Real.log_le_log (by positivity) ?_
      have hsq : Real.sqrt U ≤ U := by nlinarith [Real.sq_sqrt (le_of_lt hUpos), Real.sqrt_nonneg U]
      rw [show Real.pi / (2 * η) = Real.pi * Real.sqrt U / 2 by simp only [η]; field_simp [ne_of_gt (Real.sqrt_pos.mpr hUpos)]]
      nlinarith
    have hη2U : η ^ 2 * U = 1 := by simp only [η, inv_pow, Real.sq_sqrt (le_of_lt hUpos)]; exact inv_mul_cancel₀ (ne_of_gt hUpos)
    nlinarith [Real.pi_pos]
  have hneg_arc : ∀ s : ℝ, besselArc m (-Real.pi) 0 s = besselArc (-m) 0 Real.pi s := fun s => by
    have h1 := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := Real.pi)
      (fun θ => Complex.exp (Complex.I * ((m : ℂ) * (θ : ℂ) - 2 * (s : ℂ) * (Real.cos θ : ℂ))))
    simpa [besselArc, Real.cos_neg] using h1.symm
  have hpt_b : ∀ s : ℝ, ‖bessel1D m s‖ ^ 2 ≤ (2 * Real.pi ^ 2)⁻¹ * (‖besselArc (-m) 0 Real.pi s‖ ^ 2 + ‖besselArc m 0 Real.pi s‖ ^ 2) := fun s => by
    have hsum : bessel1D m s = (2 * Real.pi : ℂ)⁻¹ * (besselArc (-m) 0 Real.pi s + besselArc m 0 Real.pi s) := by
      rw [← hneg_arc s]; unfold bessel1D besselArc; congr 1
      have hc : Continuous (fun θ : ℝ => Complex.exp (Complex.I * ((m : ℂ) * (θ : ℂ) - 2 * (s : ℂ) * (Real.cos θ : ℂ)))) := by fun_prop
      exact (intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable (-Real.pi) 0) (hc.intervalIntegrable 0 Real.pi)).symm
    rw [hsum, norm_mul, norm_inv, show (2 * Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_of_nonneg (le_of_lt two_pi_pos), mul_pow, inv_pow]
    have hsq : ‖besselArc (-m) 0 Real.pi s + besselArc m 0 Real.pi s‖ ^ 2 ≤
        2 * (‖besselArc (-m) 0 Real.pi s‖ ^ 2 + ‖besselArc m 0 Real.pi s‖ ^ 2) := by
      nlinarith [norm_add_le (besselArc (-m) 0 Real.pi s) (besselArc m 0 Real.pi s),
        norm_nonneg (besselArc (-m) 0 Real.pi s + besselArc m 0 Real.pi s),
        sq_nonneg (‖besselArc (-m) 0 Real.pi s‖ - ‖besselArc m 0 Real.pi s‖)]
    calc ((2 * Real.pi) ^ 2)⁻¹ * ‖besselArc (-m) 0 Real.pi s + besselArc m 0 Real.pi s‖ ^ 2
        ≤ ((2 * Real.pi) ^ 2)⁻¹ * (2 * (‖besselArc (-m) 0 Real.pi s‖ ^ 2 + ‖besselArc m 0 Real.pi s‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left hsq (by positivity)
      _ = (2 * Real.pi ^ 2)⁻¹ * (‖besselArc (-m) 0 Real.pi s‖ ^ 2 + ‖besselArc m 0 Real.pi s‖ ^ 2) := by
          field_simp [ne_of_gt Real.pi_pos]
  have hc_rhs : Continuous (fun s => (2 * Real.pi ^ 2)⁻¹ * (‖besselArc (-m) 0 Real.pi s‖ ^ 2 + ‖besselArc m 0 Real.pi s‖ ^ 2)) :=
    continuous_const.mul ((hc_arc (-m) 0 Real.pi).add (hc_arc m 0 Real.pi))
  have hmono := intervalIntegral.integral_mono_on (by linarith) (((continuous_norm.comp (bessel1D_continuous m)).pow 2).intervalIntegrable (μ := volume) U (2 * U))
    (hc_rhs.intervalIntegrable (μ := volume) U (2 * U)) fun s _ => hpt_b s
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add ((hc_arc (-m) 0 Real.pi).intervalIntegrable (μ := volume) U (2 * U))
    ((hc_arc m 0 Real.pi).intervalIntegrable (μ := volume) U (2 * U))] at hmono
  have hcoeff : (2 * Real.pi ^ 2)⁻¹ * (2 * (16 * Real.pi ^ 2 + 16)) ≤ 20 := by
    have hpi2 : (4 : ℝ) ≤ Real.pi ^ 2 := by nlinarith
    rw [show (2 * Real.pi ^ 2)⁻¹ * (2 * (16 * Real.pi ^ 2 + 16)) = 16 + 16 / Real.pi ^ 2 by field_simp [ne_of_gt Real.pi_pos]]
    have : 16 / Real.pi ^ 2 ≤ 4 := by rw [div_le_iff₀ (by positivity)]; linarith
    linarith
  have h12 := add_le_add (hhalf (-m)) (hhalf m)
  calc _ ≤ (2 * Real.pi ^ 2)⁻¹ * (2 * ((16 * Real.pi ^ 2 + 16) * Real.log (2 * U))) :=
        hmono.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
    _ = ((2 * Real.pi ^ 2)⁻¹ * (2 * (16 * Real.pi ^ 2 + 16))) * Real.log (2 * U) := by ring
    _ ≤ 20 * Real.log (2 * U) := mul_le_mul_of_nonneg_right hcoeff (by linarith)

private lemma dyadic_bessel3D_integral_le {C₁ : ℝ} (hC1 : 0 ≤ C₁)
    (hbm : ∀ m : ℤ, ∀ s : ℝ, 0 ≤ s → ‖bessel1D m s‖ ≤ C₁ * (1 + s) ^ (-(1 : ℝ) / 3))
    (x : Site3D) {U : ℝ} (hU : 1 ≤ U) :
    ∫ s in U..(2 * U), ‖∏ j : Fin 3, bessel1D (x j) (-s)‖ ≤ 20 * C₁ * U ^ (-(1 : ℝ) / 3) * Real.log (2 * U) := by
  have hUpos : 0 < U := by linarith
  have hpt : ∀ s ∈ Set.Icc U (2 * U), ‖∏ j : Fin 3, bessel1D (x j) (-s)‖ ≤
      (C₁ * U ^ (-(1 : ℝ) / 3)) * ((1 / 2 : ℝ) * (‖bessel1D (x 0) s‖ ^ 2 + ‖bessel1D (x 1) s‖ ^ 2)) := fun s hs => by
    rw [norm_prod, Fin.prod_univ_three, norm_bessel1D_neg_time, norm_bessel1D_neg_time, norm_bessel1D_neg_time]
    have hb2 : ‖bessel1D (x 2) s‖ ≤ C₁ * U ^ (-(1 : ℝ) / 3) :=
      (hbm (x 2) s (by linarith [hs.1])).trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos hUpos (by linarith [hs.1]) (by norm_num)) hC1)
    have ham : ‖bessel1D (x 0) s‖ * ‖bessel1D (x 1) s‖ ≤ (1 / 2 : ℝ) * (‖bessel1D (x 0) s‖ ^ 2 + ‖bessel1D (x 1) s‖ ^ 2) := by
      nlinarith [sq_nonneg (‖bessel1D (x 0) s‖ - ‖bessel1D (x 1) s‖)]
    calc ‖bessel1D (x 0) s‖ * ‖bessel1D (x 1) s‖ * ‖bessel1D (x 2) s‖
        ≤ ((1 / 2 : ℝ) * (‖bessel1D (x 0) s‖ ^ 2 + ‖bessel1D (x 1) s‖ ^ 2)) * (C₁ * U ^ (-(1 : ℝ) / 3)) :=
          mul_le_mul ham hb2 (norm_nonneg _) (by positivity)
      _ = _ := by ring
  have hcL : Continuous (fun s => ‖∏ j : Fin 3, bessel1D (x j) (-s)‖) :=
    continuous_norm.comp (continuous_finsetProd _ fun j _ => (bessel1D_continuous (x j)).comp continuous_neg)
  have hc0 : Continuous (fun s => ‖bessel1D (x 0) s‖ ^ 2) := (continuous_norm.comp (bessel1D_continuous (x 0))).pow 2
  have hc1 : Continuous (fun s => ‖bessel1D (x 1) s‖ ^ 2) := (continuous_norm.comp (bessel1D_continuous (x 1))).pow 2
  have hcR : Continuous (fun s => (C₁ * U ^ (-(1 : ℝ) / 3)) * ((1 / 2 : ℝ) * (‖bessel1D (x 0) s‖ ^ 2 + ‖bessel1D (x 1) s‖ ^ 2))) :=
    continuous_const.mul (continuous_const.mul (hc0.add hc1))
  have hm := intervalIntegral.integral_mono_on (by linarith) (hcL.intervalIntegrable (μ := volume) U (2 * U))
    (hcR.intervalIntegrable (μ := volume) U (2 * U)) hpt
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add (hc0.intervalIntegrable (μ := volume) U (2 * U)) (hc1.intervalIntegrable (μ := volume) U (2 * U))] at hm
  have h12 := add_le_add (bessel1D_L2_dyadic_bound (x 0) hU) (bessel1D_L2_dyadic_bound (x 1) hU)
  exact hm.trans ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h12 (by norm_num)) (by positivity)).trans_eq (by ring))

private lemma sum_n_plus_one_mul_pow_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (N : ℕ) :
    ∑ n ∈ Finset.range N, ((n : ℝ) + 1) * r ^ n ≤ (1 - r)⁻¹ ^ 2 := by
  have h1r : 0 < 1 - r := by linarith
  have hid : ∀ M : ℕ, (1 - r) * ∑ n ∈ Finset.range M, ((n : ℝ) + 1) * r ^ n = (∑ n ∈ Finset.range M, r ^ n) - (M : ℝ) * r ^ M := fun M => by
    induction M with
    | zero => simp
    | succ j ih =>
      rw [Finset.sum_range_succ, mul_add, ih, Finset.sum_range_succ]
      rw [Nat.cast_succ, pow_succ]; ring
  have hgeom : ∀ M : ℕ, (1 - r) * ∑ n ∈ Finset.range M, r ^ n = 1 - r ^ M := fun M => by
    induction M with
    | zero => simp
    | succ m ih => rw [Finset.sum_range_succ, mul_add, ih, pow_succ]; ring
  have hgeo_le : ∑ n ∈ Finset.range N, r ^ n ≤ (1 - r)⁻¹ := by
    have h1 : (1 - r) * ∑ n ∈ Finset.range N, r ^ n ≤ 1 := by linarith [hgeom N, pow_nonneg hr0 N]
    calc ∑ n ∈ Finset.range N, r ^ n = (1 - r)⁻¹ * ((1 - r) * ∑ n ∈ Finset.range N, r ^ n) := by
          rw [← mul_assoc, inv_mul_cancel₀ (ne_of_gt h1r), one_mul]
      _ ≤ (1 - r)⁻¹ * 1 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr (le_of_lt h1r))
      _ = (1 - r)⁻¹ := mul_one _
  have h2 : (1 - r) * ∑ n ∈ Finset.range N, ((n : ℝ) + 1) * r ^ n ≤ (1 - r)⁻¹ := by
    have : 0 ≤ (N : ℝ) * r ^ N := by positivity
    linarith [hid N]
  calc ∑ n ∈ Finset.range N, ((n : ℝ) + 1) * r ^ n = (1 - r)⁻¹ * ((1 - r) * ∑ n ∈ Finset.range N, ((n : ℝ) + 1) * r ^ n) := by
        rw [← mul_assoc, inv_mul_cancel₀ (ne_of_gt h1r), one_mul]
    _ ≤ (1 - r)⁻¹ * (1 - r)⁻¹ := mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr (le_of_lt h1r))
    _ = (1 - r)⁻¹ ^ 2 := (sq _).symm

private lemma bessel3D_Ioi_tail_integrable_and_bound {C₁ : ℝ} (hC1 : 0 ≤ C₁)
    (hbm : ∀ m : ℤ, ∀ s : ℝ, 0 ≤ s → ‖bessel1D m s‖ ≤ C₁ * (1 + s) ^ (-(1 : ℝ) / 3))
    (x : Site3D) {U₀ : ℝ} (hU₀ : 1 ≤ U₀) :
    IntegrableOn (fun s => ‖∏ j : Fin 3, bessel1D (x j) (-s)‖) (Set.Ioi U₀) volume ∧
      ∫ s in Set.Ioi U₀, ‖∏ j : Fin 3, bessel1D (x j) (-s)‖ ≤ 500 * C₁ * U₀ ^ (-(1 : ℝ) / 3) * Real.log (2 * U₀) := by
  have hU₀pos : 0 < U₀ := by linarith
  have hc : Continuous (fun s => ‖∏ j : Fin 3, bessel1D (x j) (-s)‖) :=
    continuous_norm.comp (continuous_finsetProd _ fun j _ => (bessel1D_continuous (x j)).comp continuous_neg)
  let r : ℝ := (2 : ℝ) ^ (-(1 : ℝ) / 3)
  have hr0 : 0 ≤ r := by positivity
  have hr_lt : r ≤ 4 / 5 := by
    have h1 : (2 : ℝ) ^ (-(1 : ℝ) / 3) = ((1 / 2 : ℝ)) ^ ((1 : ℝ) / 3) := by
      rw [show (-(1 : ℝ) / 3) = -(1 / 3 : ℝ) by ring, Real.rpow_neg (by norm_num), ← Real.inv_rpow (by norm_num)]; norm_num
    rw [show r = ((1 / 2 : ℝ)) ^ ((1 : ℝ) / 3) from h1]
    calc ((1 / 2 : ℝ)) ^ ((1 : ℝ) / 3) ≤ ((4 / 5 : ℝ) ^ (3 : ℕ)) ^ ((1 : ℝ) / 3) := Real.rpow_le_rpow (by norm_num) (by norm_num) (by norm_num)
      _ = 4 / 5 := by rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
  have h1r : (1 - r)⁻¹ ^ 2 ≤ 25 := by
    have hinv : (1 - r)⁻¹ ≤ 5 := by rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
    nlinarith [inv_nonneg.mpr (show 0 ≤ 1 - r by linarith)]
  have hfin : ∀ N : ℕ, ∫ s in U₀..((2 : ℝ) ^ N * U₀), ‖∏ j : Fin 3, bessel1D (x j) (-s)‖ ≤
      500 * C₁ * U₀ ^ (-(1 : ℝ) / 3) * Real.log (2 * U₀) := fun N => by
    have hsum : ∫ s in U₀..((2 : ℝ) ^ N * U₀), ‖∏ j : Fin 3, bessel1D (x j) (-s)‖ =
        ∑ n ∈ Finset.range N, ∫ s in ((2 : ℝ) ^ n * U₀)..(2 * ((2 : ℝ) ^ n * U₀)), ‖∏ j : Fin 3, bessel1D (x j) (-s)‖ := by
      induction N with
      | zero => simp
      | succ k ih =>
        rw [Finset.sum_range_succ, ← ih, show (2 : ℝ) ^ (k + 1) * U₀ = 2 * ((2 : ℝ) ^ k * U₀) by rw [pow_succ]; ring]
        exact (intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _)).symm
    rw [hsum]
    have hterm : ∀ n : ℕ, ∫ s in ((2 : ℝ) ^ n * U₀)..(2 * ((2 : ℝ) ^ n * U₀)), ‖∏ j : Fin 3, bessel1D (x j) (-s)‖ ≤
        (20 * C₁ * U₀ ^ (-(1 : ℝ) / 3) * Real.log (2 * U₀)) * (((n : ℝ) + 1) * r ^ n) := fun n => by
      have hUn : 1 ≤ (2 : ℝ) ^ n * U₀ := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) hU₀
      have hd := dyadic_bessel3D_integral_le hC1 hbm x hUn
      have hrpow : ((2 : ℝ) ^ n * U₀) ^ (-(1 : ℝ) / 3) = r ^ n * U₀ ^ (-(1 : ℝ) / 3) := by
        rw [Real.mul_rpow (by positivity) (le_of_lt hU₀pos), ← Real.rpow_natCast (2 : ℝ) n,
          ← Real.rpow_mul (by norm_num), mul_comm (n : ℝ), Real.rpow_mul (by norm_num), Real.rpow_natCast]
      have hlog : Real.log (2 * ((2 : ℝ) ^ n * U₀)) ≤ ((n : ℝ) + 1) * Real.log (2 * U₀) := by
        rw [show 2 * ((2 : ℝ) ^ n * U₀) = (2 : ℝ) ^ n * (2 * U₀) by ring, Real.log_mul (by positivity) (by positivity), Real.log_pow]
        nlinarith [Real.log_le_log (by norm_num : (0 : ℝ) < 2) (by linarith : (2 : ℝ) ≤ 2 * U₀), Nat.cast_nonneg (α := ℝ) n]
      calc _ ≤ 20 * C₁ * ((2 : ℝ) ^ n * U₀) ^ (-(1 : ℝ) / 3) * Real.log (2 * ((2 : ℝ) ^ n * U₀)) := hd
        _ ≤ 20 * C₁ * (r ^ n * U₀ ^ (-(1 : ℝ) / 3)) * (((n : ℝ) + 1) * Real.log (2 * U₀)) := by
            rw [hrpow]; exact mul_le_mul_of_nonneg_left hlog (by positivity)
        _ = _ := by ring
    calc _ ≤ (20 * C₁ * U₀ ^ (-(1 : ℝ) / 3) * Real.log (2 * U₀)) * ∑ n ∈ Finset.range N, ((n : ℝ) + 1) * r ^ n := by
          rw [Finset.mul_sum]; exact Finset.sum_le_sum fun n _ => hterm n
      _ ≤ (20 * C₁ * U₀ ^ (-(1 : ℝ) / 3) * Real.log (2 * U₀)) * 25 :=
          mul_le_mul_of_nonneg_left ((sum_n_plus_one_mul_pow_le hr0 (by linarith) N).trans h1r)
            (mul_nonneg (by positivity) (Real.log_nonneg (by linarith)))
      _ = 500 * C₁ * U₀ ^ (-(1 : ℝ) / 3) * Real.log (2 * U₀) := by ring
  have htend : Tendsto (fun N : ℕ => (2 : ℝ) ^ N * U₀) atTop atTop :=
    Filter.Tendsto.atTop_mul_const hU₀pos (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2))
  have hint : IntegrableOn (fun s => ‖∏ j : Fin 3, bessel1D (x j) (-s)‖) (Set.Ioi U₀) volume :=
    integrableOn_Ioi_of_intervalIntegral_norm_bounded (500 * C₁ * U₀ ^ (-(1 : ℝ) / 3) * Real.log (2 * U₀)) U₀
      (fun N => hc.integrableOn_Ioc) htend
      (Filter.Eventually.of_forall fun N => by simpa [Real.norm_of_nonneg (norm_nonneg _)] using hfin N)
  exact ⟨hint, le_of_tendsto' (intervalIntegral_tendsto_integral_Ioi U₀ hint htend) hfin⟩

/-- Absolute integrability of the Laplace integrand of `freeGreen3D z x` for ALL `x : Site3D` and `0 ≤ z.im`. -/
theorem freeGreen3D_integrableOn {C₁ : ℝ} (hC1 : 0 ≤ C₁)
    (hbm : ∀ m : ℤ, ∀ s : ℝ, 0 ≤ s → ‖bessel1D m s‖ ≤ C₁ * (1 + s) ^ (-(1 : ℝ) / 3))
    {z : ℂ} (hz : 0 ≤ z.im) (x : Site3D) :
    IntegrableOn (fun s : ℝ => Complex.exp (Complex.I * (s : ℂ) * z) * ∏ j : Fin 3, bessel1D (x j) (-s)) (Set.Ioi 0) volume := by
  have hc : Continuous (fun s : ℝ => Complex.exp (Complex.I * (s : ℂ) * z) * ∏ j : Fin 3, bessel1D (x j) (-s)) :=
    (Complex.continuous_exp.comp (by fun_prop)).mul (continuous_finsetProd _ fun j _ => (bessel1D_continuous (x j)).comp continuous_neg)
  have htail := (bessel3D_Ioi_tail_integrable_and_bound hC1 hbm x (U₀ := 1) le_rfl).1
  have hIoi1 : IntegrableOn (fun s : ℝ => Complex.exp (Complex.I * (s : ℂ) * z) * ∏ j : Fin 3, bessel1D (x j) (-s)) (Set.Ioi 1) volume :=
    htail.mono' hc.aestronglyMeasurable.restrict (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      rw [norm_mul, norm_exp_I_mul_s_mul_z]
      exact mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.mpr (by nlinarith [Set.mem_Ioi.mp hs])))
  exact (hc.integrableOn_Ioc.union hIoi1).mono_set fun s hs => if h1 : s ≤ 1 then Or.inl ⟨hs, h1⟩ else Or.inr (lt_of_not_ge h1)

/-- Spatial decay `‖freeGreen3D z x‖ ≤ C (1 + |x|_∞)^{-1/3} log(2 + |x|_∞)` uniformly for `0 ≤ z.im`. -/
theorem freeGreen3D_spatial_decay {C₁ C_tail : ℝ} (hC1 : 0 ≤ C₁) (hCt : 0 ≤ C_tail)
    (hbm : ∀ m : ℤ, ∀ s : ℝ, 0 ≤ s → ‖bessel1D m s‖ ≤ C₁ * (1 + s) ^ (-(1 : ℝ) / 3))
    (hbtail : ∀ m : ℤ, ∀ s : ℝ, 0 ≤ s → 4 * s ≤ |(m : ℝ)| → ‖bessel1D m s‖ ≤ C_tail * (1 + |(m : ℝ)|) ^ (-3 : ℝ))
    {z : ℂ} (hz : 0 ≤ z.im) (x : Site3D) :
    ‖freeGreen3D z x‖ ≤ (1000 * C₁ + C_tail + 4) *
      (1 + (linfDist3D 0 x : ℝ)) ^ (-(1 : ℝ) / 3) * Real.log (2 + (linfDist3D 0 x : ℝ)) := by
  let m : ℕ := linfDist3D 0 x
  have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  have h1m : (1 : ℝ) ≤ 1 + (m : ℝ) := by linarith
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log (2 + (m : ℝ)) := half_le_log_two.trans (Real.log_le_log (by norm_num) (by linarith))
  have hc_norm : Continuous (fun s => ‖∏ j : Fin 3, bessel1D (x j) (-s)‖) :=
    continuous_norm.comp (continuous_finsetProd _ fun j _ => (bessel1D_continuous (x j)).comp continuous_neg)
  have hprod_le_coord : ∀ (j₀ : Fin 3) (s : ℝ), ‖∏ j : Fin 3, bessel1D (x j) (-s)‖ ≤ ‖bessel1D (x j₀) s‖ := fun j₀ s => by
    rw [norm_prod, Fin.prod_univ_three, norm_bessel1D_neg_time, norm_bessel1D_neg_time, norm_bessel1D_neg_time]
    have b0 := bessel1D_abs_le_one (x 0) s; have b1 := bessel1D_abs_le_one (x 1) s; have b2 := bessel1D_abs_le_one (x 2) s
    have n0 := norm_nonneg (bessel1D (x 0) s); have n1 := norm_nonneg (bessel1D (x 1) s); have n2 := norm_nonneg (bessel1D (x 2) s)
    fin_cases j₀
    · exact (mul_le_of_le_one_right (mul_nonneg n0 n1) b2).trans (mul_le_of_le_one_right n0 b1)
    · exact (mul_le_of_le_one_right (mul_nonneg n0 n1) b2).trans (mul_le_of_le_one_left n1 b0)
    · exact mul_le_of_le_one_left n2 ((mul_le_of_le_one_right n0 b1).trans b0)
  have hnorm_le : ∀ U₀ : ℝ, 1 ≤ U₀ → ‖freeGreen3D z x‖ ≤
      (∫ s in (0 : ℝ)..U₀, ‖∏ j : Fin 3, bessel1D (x j) (-s)‖) + 500 * C₁ * U₀ ^ (-(1 : ℝ) / 3) * Real.log (2 * U₀) := fun U₀ hU₀ => by
    have htail := bessel3D_Ioi_tail_integrable_and_bound hC1 hbm x hU₀
    have hint_all : IntegrableOn (fun s => ‖∏ j : Fin 3, bessel1D (x j) (-s)‖) (Set.Ioi 0) volume :=
      (hc_norm.integrableOn_Ioc.union htail.1).mono_set fun s hs =>
        if h1 : s ≤ U₀ then Or.inl ⟨hs, h1⟩ else Or.inr (lt_of_not_ge h1)
    unfold freeGreen3D; rw [norm_mul, Complex.norm_I, one_mul]
    have h1 : ‖∫ s in Set.Ioi (0 : ℝ), Complex.exp (Complex.I * (s : ℂ) * z) * ∏ j : Fin 3, bessel1D (x j) (-s)‖ ≤
        ∫ s in Set.Ioi (0 : ℝ), ‖∏ j : Fin 3, bessel1D (x j) (-s)‖ :=
      (norm_integral_le_integral_norm _).trans (setIntegral_mono_on
        (freeGreen3D_integrableOn hC1 hbm hz x).norm hint_all measurableSet_Ioi fun s hs => by
          rw [norm_mul, norm_exp_I_mul_s_mul_z]
          exact mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.mpr (by nlinarith [Set.mem_Ioi.mp hs])))
    have hunion : Set.Ioi (0 : ℝ) = Set.Ioc (0 : ℝ) U₀ ∪ Set.Ioi U₀ := by
      ext s; simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioc]
      exact ⟨fun hs => if h : s ≤ U₀ then Or.inl ⟨hs, h⟩ else Or.inr (lt_of_not_ge h), fun h => h.elim (fun a => a.1) (fun b => by linarith)⟩
    have hsplit : ∫ s in Set.Ioi (0 : ℝ), ‖∏ j : Fin 3, bessel1D (x j) (-s)‖ =
        (∫ s in Set.Ioc (0 : ℝ) U₀, ‖∏ j : Fin 3, bessel1D (x j) (-s)‖) + (∫ s in Set.Ioi U₀, ‖∏ j : Fin 3, bessel1D (x j) (-s)‖) := by
      rw [hunion]; exact setIntegral_union (Set.disjoint_left.mpr fun s hs1 hs2 => not_lt_of_ge hs1.2 hs2)
        measurableSet_Ioi hc_norm.integrableOn_Ioc htail.1
    rw [intervalIntegral.integral_of_le (by linarith)]; linarith [h1, hsplit, htail.2]
  by_cases hm4 : 4 ≤ m
  · have hm4r : (4 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm4
    have hU₀ : (1 : ℝ) ≤ (m : ℝ) / 4 := by linarith
    have hmax : ∃ j : Fin 3, Int.natAbs (x j) = m := by
      have hm_eq : m = max (Int.natAbs (x 0)) (max (Int.natAbs (x 1)) (Int.natAbs (x 2))) := by simp [m, linfDist3D]
      rcases max_choice (Int.natAbs (x 0)) (max (Int.natAbs (x 1)) (Int.natAbs (x 2))) with h | h
      · exact ⟨0, by rw [hm_eq, h]⟩
      · rcases max_choice (Int.natAbs (x 1)) (Int.natAbs (x 2)) with h2 | h2
        · exact ⟨1, by rw [hm_eq, h, h2]⟩
        · exact ⟨2, by rw [hm_eq, h, h2]⟩
    obtain ⟨j₀, hj₀⟩ := hmax
    have habs_j : |(x j₀ : ℝ)| = (m : ℝ) := by
      rw [← hj₀, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
    have hhead : ∫ s in (0 : ℝ)..((m : ℝ) / 4), ‖∏ j : Fin 3, bessel1D (x j) (-s)‖ ≤
        C_tail * (1 + (m : ℝ)) ^ (-(1 : ℝ) / 3) * Real.log (2 + (m : ℝ)) := by
      have hpt : ∀ s ∈ Set.Icc (0 : ℝ) ((m : ℝ) / 4), ‖∏ j : Fin 3, bessel1D (x j) (-s)‖ ≤ C_tail * (1 + (m : ℝ)) ^ (-3 : ℝ) := fun s hs =>
        (hprod_le_coord j₀ s).trans (by simpa [habs_j] using hbtail (x j₀) s hs.1 (by rw [habs_j]; linarith [hs.2]))
      have hm_int := intervalIntegral.integral_mono_on (by linarith) (hc_norm.intervalIntegrable (μ := volume) 0 ((m : ℝ) / 4))
        (intervalIntegrable_const (μ := volume)) hpt
      rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hm_int
      have hpow : (m : ℝ) / 4 * (1 + (m : ℝ)) ^ (-3 : ℝ) ≤ (1 + (m : ℝ)) ^ (-(1 : ℝ) / 3) * Real.log (2 + (m : ℝ)) := by
        have h3 : (1 + (m : ℝ)) ^ (-3 : ℝ) = ((1 + (m : ℝ)) ^ (3 : ℕ))⁻¹ := by
          rw [show (-3 : ℝ) = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by positivity), Real.rpow_natCast]
        have h13 : (1 + (m : ℝ))⁻¹ ≤ (1 + (m : ℝ)) ^ (-(1 : ℝ) / 3) := by
          rw [← Real.rpow_neg_one]; exact Real.rpow_le_rpow_of_exponent_le h1m (by norm_num)
        have hm1 : (m : ℝ) / 4 * ((1 + (m : ℝ)) ^ (3 : ℕ))⁻¹ ≤ (1 / 4 : ℝ) * (1 + (m : ℝ))⁻¹ ^ 2 := by
          rw [inv_pow]; field_simp [ne_of_gt (by positivity : 0 < 1 + (m : ℝ))]; nlinarith
        have hinv : (1 + (m : ℝ))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h1m
        rw [h3]; nlinarith [inv_nonneg.mpr (show 0 ≤ 1 + (m : ℝ) by linarith), Real.rpow_nonneg (show 0 ≤ 1 + (m : ℝ) by linarith) (-(1 : ℝ) / 3)]
      calc _ ≤ ((m : ℝ) / 4) * (C_tail * (1 + (m : ℝ)) ^ (-3 : ℝ)) := hm_int
        _ = C_tail * (((m : ℝ) / 4) * (1 + (m : ℝ)) ^ (-3 : ℝ)) := by ring
        _ ≤ C_tail * ((1 + (m : ℝ)) ^ (-(1 : ℝ) / 3) * Real.log (2 + (m : ℝ))) := mul_le_mul_of_nonneg_left hpow hCt
        _ = _ := by ring
    have htail_rpow : ((m : ℝ) / 4) ^ (-(1 : ℝ) / 3) ≤ 2 * (1 + (m : ℝ)) ^ (-(1 : ℝ) / 3) := by
      have hm8 : (1 + (m : ℝ)) / 8 ≤ (m : ℝ) / 4 := by linarith
      calc ((m : ℝ) / 4) ^ (-(1 : ℝ) / 3) ≤ ((1 + (m : ℝ)) / 8) ^ (-(1 : ℝ) / 3) := Real.rpow_le_rpow_of_nonpos (by positivity) hm8 (by norm_num)
        _ = (8 : ℝ) ^ ((1 : ℝ) / 3) * (1 + (m : ℝ)) ^ (-(1 : ℝ) / 3) := by
            rw [div_eq_mul_inv, Real.mul_rpow (by positivity) (by positivity),
              show (8 : ℝ)⁻¹ ^ (-(1 : ℝ) / 3) = (8 : ℝ) ^ ((1 : ℝ) / 3) by
                rw [show (-(1 : ℝ) / 3) = -(1 / 3 : ℝ) by ring, Real.rpow_neg (by norm_num), Real.inv_rpow (by norm_num), inv_inv], mul_comm]
        _ = 2 * (1 + (m : ℝ)) ^ (-(1 : ℝ) / 3) := by
            congr 1; rw [show (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) by norm_num, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
    have htail_bd : 500 * C₁ * ((m : ℝ) / 4) ^ (-(1 : ℝ) / 3) * Real.log (2 * ((m : ℝ) / 4)) ≤
        1000 * C₁ * (1 + (m : ℝ)) ^ (-(1 : ℝ) / 3) * Real.log (2 + (m : ℝ)) := by
      have hlog : Real.log (2 * ((m : ℝ) / 4)) ≤ Real.log (2 + (m : ℝ)) := Real.log_le_log (by linarith) (by linarith)
      have h1 := mul_le_mul htail_rpow hlog (Real.log_nonneg (by linarith)) (by positivity)
      linarith [mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 500 * C₁)]
    have h0 := hnorm_le ((m : ℝ) / 4) hU₀
    have h4nn : 0 ≤ 4 * (1 + (m : ℝ)) ^ (-(1 : ℝ) / 3) * Real.log (2 + (m : ℝ)) := by positivity
    linarith
  · push Not at hm4
    have hm3 : (m : ℝ) ≤ 3 := by exact_mod_cast Nat.lt_succ_iff.mp hm4
    have h1m_rpow : (1 / 2 : ℝ) ≤ (1 + (m : ℝ)) ^ (-(1 : ℝ) / 3) := by
      calc (1 / 2 : ℝ) = (8 : ℝ) ^ (-(1 : ℝ) / 3) := by
            rw [show (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) by norm_num, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
              show ((3 : ℕ) : ℝ) * (-(1 : ℝ) / 3) = -1 by norm_num, Real.rpow_neg_one]; norm_num
        _ ≤ (1 + (m : ℝ)) ^ (-(1 : ℝ) / 3) := Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by norm_num)
    have hhead : ∫ s in (0 : ℝ)..1, ‖∏ j : Fin 3, bessel1D (x j) (-s)‖ ≤ 1 := by
      have hm_int := intervalIntegral.integral_mono_on (by norm_num) (hc_norm.intervalIntegrable (μ := volume) 0 1)
        (intervalIntegrable_const (c := (1 : ℝ)) (μ := volume)) fun s _ => (hprod_le_coord 0 s).trans (bessel1D_abs_le_one (x 0) s)
      simpa using hm_int
    have h1_le : (1 : ℝ) ≤ 4 * (1 + (m : ℝ)) ^ (-(1 : ℝ) / 3) * Real.log (2 + (m : ℝ)) := by nlinarith
    have htail_bd : 500 * C₁ * (1 : ℝ) ^ (-(1 : ℝ) / 3) * Real.log (2 * 1) ≤
        1000 * C₁ * (1 + (m : ℝ)) ^ (-(1 : ℝ) / 3) * Real.log (2 + (m : ℝ)) := by
      rw [Real.one_rpow, mul_one, mul_one]
      have hlog : Real.log 2 ≤ Real.log (2 + (m : ℝ)) := Real.log_le_log (by norm_num) (by linarith)
      have h2m : Real.log 2 ≤ 2 * (1 + (m : ℝ)) ^ (-(1 : ℝ) / 3) * Real.log (2 + (m : ℝ)) := by
        nlinarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)]
      nlinarith
    have h0 := hnorm_le 1 le_rfl
    have hCtnn : 0 ≤ C_tail * (1 + (m : ℝ)) ^ (-(1 : ℝ) / 3) * Real.log (2 + (m : ℝ)) := by positivity
    linarith

private lemma periodic_contour_shift_1D {g g' : ℂ → ℂ} {η : ℝ}
    (hper : ∀ t ∈ Set.uIcc (0 : ℝ) η, g ((Real.pi : ℂ) + Complex.I * (t : ℂ)) = g ((-Real.pi : ℂ) + Complex.I * (t : ℂ)))
    (hderiv : ∀ θ ∈ Set.uIcc (-Real.pi) Real.pi, ∀ t ∈ Set.uIcc (0 : ℝ) η,
      HasDerivAt g (g' ((θ : ℂ) + Complex.I * (t : ℂ))) ((θ : ℂ) + Complex.I * (t : ℂ)))
    (hg'c : ContinuousOn (fun p : ℝ × ℝ => g' ((p.1 : ℂ) + Complex.I * (p.2 : ℂ))) (Set.uIcc (-Real.pi) Real.pi ×ˢ Set.uIcc (0 : ℝ) η)) :
    ∫ θ in (-Real.pi)..Real.pi, g ((θ : ℂ) + Complex.I * (η : ℂ)) = ∫ θ in (-Real.pi)..Real.pi, g (θ : ℂ) := by
  have hdiff : ∀ θ ∈ Set.uIcc (-Real.pi) Real.pi,
      g ((θ : ℂ) + Complex.I * (η : ℂ)) - g (θ : ℂ) = ∫ t in (0 : ℝ)..η, Complex.I * g' ((θ : ℂ) + Complex.I * (t : ℂ)) := fun θ hθ => by
    have hd : ∀ t ∈ Set.uIcc (0 : ℝ) η,
        HasDerivAt (fun s : ℝ => g ((θ : ℂ) + Complex.I * (s : ℂ))) (Complex.I * g' ((θ : ℂ) + Complex.I * (t : ℂ))) t := fun t ht => by
      have hlin : HasDerivAt (fun s : ℝ => (θ : ℂ) + Complex.I * (s : ℂ)) Complex.I t := by
        have h0 := ((Complex.ofRealCLM.hasDerivAt (x := t)).const_mul Complex.I).const_add (θ : ℂ)
        simpa only [Complex.ofRealCLM_apply, Complex.ofReal_one, mul_one] using h0
      have hcomp := ((hderiv θ hθ t ht).hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t hlin
      exact hcomp.congr_deriv (by simp)
    have hint : IntervalIntegrable (fun t : ℝ => Complex.I * g' ((θ : ℂ) + Complex.I * (t : ℂ))) volume 0 η :=
      (continuousOn_const.mul (hg'c.comp (Continuous.continuousOn (continuous_const.prodMk continuous_id)) fun t ht => ⟨hθ, ht⟩)).intervalIntegrable (μ := volume)
    simpa using (intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint).symm
  have hzero : ∫ θ in (-Real.pi)..Real.pi, (g ((θ : ℂ) + Complex.I * (η : ℂ)) - g (θ : ℂ)) = 0 := by
    rw [intervalIntegral.integral_congr fun θ hθ => hdiff θ hθ, intervalIntegral_swap_continuousOn (continuousOn_const.mul hg'c)]
    have hinner0 : ∀ t ∈ Set.uIcc (0 : ℝ) η, ∫ θ in (-Real.pi)..Real.pi, Complex.I * g' ((θ : ℂ) + Complex.I * (t : ℂ)) = 0 := fun t ht => by
      have hdθ : ∀ θ ∈ Set.uIcc (-Real.pi) Real.pi,
          HasDerivAt (fun x : ℝ => Complex.I * g ((x : ℂ) + Complex.I * (t : ℂ))) (Complex.I * g' ((θ : ℂ) + Complex.I * (t : ℂ))) θ := fun θ hθ => by
        have hlin : HasDerivAt (fun x : ℝ => (x : ℂ) + Complex.I * (t : ℂ)) 1 θ := by
          simpa using Complex.ofRealCLM.hasDerivAt.add_const (Complex.I * (t : ℂ))
        have hcomp := ((hderiv θ hθ t ht).hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt θ hlin
        exact (hcomp.const_mul Complex.I).congr_deriv (by simp)
      have hintθ : IntervalIntegrable (fun θ : ℝ => Complex.I * g' ((θ : ℂ) + Complex.I * (t : ℂ))) volume (-Real.pi) Real.pi :=
        (continuousOn_const.mul (hg'c.comp (Continuous.continuousOn (continuous_id.prodMk continuous_const)) fun θ hθ => ⟨hθ, ht⟩)).intervalIntegrable (μ := volume)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hdθ hintθ]; simp only [Complex.ofReal_neg, hper t ht, sub_self]
    rw [intervalIntegral.integral_congr hinner0, intervalIntegral.integral_zero]
  have hgc : ∀ s ∈ Set.uIcc (0 : ℝ) η, IntervalIntegrable (fun θ : ℝ => g ((θ : ℂ) + Complex.I * (s : ℂ))) volume (-Real.pi) Real.pi := fun s hs => by
    refine ContinuousOn.intervalIntegrable (μ := volume) fun θ hθ => ?_
    have hlin : HasDerivAt (fun x : ℝ => (x : ℂ) + Complex.I * (s : ℂ)) 1 θ := by
      simpa using Complex.ofRealCLM.hasDerivAt.add_const (Complex.I * (s : ℂ))
    exact (((hderiv θ hθ s hs).hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt θ hlin).continuousAt.continuousWithinAt
  exact sub_eq_zero.mp ((intervalIntegral.integral_sub (hgc η Set.right_mem_uIcc) (by simpa using hgc 0 Set.left_mem_uIcc)).symm.trans hzero)

private lemma abs_sinh_le_two_mul {x : ℝ} (hx : |x| ≤ 1 / 2) : |Real.sinh x| ≤ 2 * |x| := by
  have hpos : ∀ t : ℝ, 0 ≤ t → t ≤ 1 / 2 → Real.sinh t ≤ 2 * t := fun t ht0 ht1 => by
    have hneg : 1 - t ≤ Real.exp (-t) := by linarith [Real.add_one_le_exp (-t)]
    have hexp : Real.exp t ≤ (1 - t)⁻¹ := by rw [← inv_inv (Real.exp t), ← Real.exp_neg]; exact inv_anti₀ (by linarith) hneg
    have h1 : (1 - t)⁻¹ ≤ 1 + 3 * t := by rw [inv_le_comm₀ (by linarith) (by linarith)]; rw [inv_le_iff_one_le_mul₀ (by linarith)]; nlinarith
    rw [Real.sinh_eq]; linarith
  rcases le_total 0 x with h | h
  · have hsnn : 0 ≤ Real.sinh x := by rw [Real.sinh_eq]; linarith [Real.exp_le_exp.mpr (show -x ≤ x by linarith)]
    rw [abs_of_nonneg h, abs_of_nonneg hsnn]; exact hpos x h (by rwa [abs_of_nonneg h] at hx)
  · have hsnp : Real.sinh x ≤ 0 := by rw [Real.sinh_eq]; linarith [Real.exp_le_exp.mpr (show x ≤ -x by linarith)]
    rw [abs_of_nonpos h, abs_of_nonpos hsnp, Real.sinh_eq]; rw [abs_of_nonpos h] at hx
    have h1 := hpos (-x) (by linarith) hx; rw [Real.sinh_eq, neg_neg] at h1; linarith

private noncomputable def disp3DC (w : Fin 3 → ℂ) : ℂ := -2 * ∑ j : Fin 3, Complex.cos (w j)

private noncomputable def contourIntegrand (x : Site3D) (z : ℂ) (w : Fin 3 → ℂ) : ℂ :=
  Complex.exp (Complex.I * ∑ j : Fin 3, (x j : ℂ) * w j) * (disp3DC w - z)⁻¹

private lemma disp3DC_den_im_ge {z : ℂ} (hz : 0 < z.im) (w : Fin 3 → ℂ)
    (hw : ∀ j : Fin 3, |(w j).im| ≤ min (z.im / 36) (1 / 3)) :
    z.im / 2 ≤ -(disp3DC w - z).im := by
  let α : ℝ := min (z.im / 36) (1 / 3)
  have hα3 : α ≤ 1 / 3 := min_le_right _ _
  have hαz : α ≤ z.im / 36 := min_le_left _ _
  have hcos_im : ∀ a b : ℝ, |b| ≤ α → |(Complex.cos ((a : ℂ) + Complex.I * (b : ℂ))).im| ≤ 2 * α := fun a b hb => by
    rw [Complex.cos_add, mul_comm Complex.I (b : ℂ), Complex.cos_mul_I, Complex.sin_mul_I]
    simp only [Complex.sub_im, Complex.mul_im, Complex.cos_ofReal_re, Complex.cos_ofReal_im, Complex.sin_ofReal_re,
      Complex.sin_ofReal_im, Complex.cosh_ofReal_re, Complex.cosh_ofReal_im, Complex.sinh_ofReal_re,
      Complex.sinh_ofReal_im, Complex.I_re, Complex.I_im, mul_zero, zero_mul, add_zero, mul_one, zero_sub, abs_neg, abs_mul]
    exact (mul_le_mul (Real.abs_sin_le_one a) (abs_sinh_le_two_mul (by linarith)) (abs_nonneg _) (by norm_num)).trans (by linarith)
  have h1 : ∀ j : Fin 3, |(Complex.cos (w j)).im| ≤ 2 * α := fun j => by
    have hwj : w j = ((w j).re : ℂ) + Complex.I * ((w j).im : ℂ) := by apply Complex.ext <;> simp
    rw [hwj]; exact hcos_im (w j).re (w j).im (hw j)
  have hsum : |(∑ j : Fin 3, Complex.cos (w j)).im| ≤ 6 * α := by
    rw [Complex.im_sum]; refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Fin.sum_univ_three]; linarith [h1 0, h1 1, h1 2]
  have hd : (disp3DC w).im = -2 * (∑ j : Fin 3, Complex.cos (w j)).im := by simp [disp3DC]
  rw [Complex.sub_im, hd]; linarith [(abs_le.mp hsum).1, (abs_le.mp hsum).2]

private lemma contour_shift_3D_coord {z : ℂ} (hz : 0 < z.im) (x : Site3D) (j : Fin 3) (w : Fin 3 → ℂ) {ηj : ℝ}
    (hηj : |ηj| ≤ min (z.im / 36) (1 / 3)) (hw : ∀ i : Fin 3, i ≠ j → |(w i).im| ≤ min (z.im / 36) (1 / 3)) :
    ∫ θ in (-Real.pi)..Real.pi, contourIntegrand x z (Function.update w j ((θ : ℂ) + Complex.I * (ηj : ℂ))) =
    ∫ θ in (-Real.pi)..Real.pi, contourIntegrand x z (Function.update w j (θ : ℂ)) := by
  have ht_bd : ∀ t ∈ Set.uIcc (0 : ℝ) ηj, |t| ≤ min (z.im / 36) (1 / 3) := fun t ht => by
    rcases le_total 0 ηj with h | h
    · rw [Set.uIcc_of_le h] at ht; rw [abs_of_nonneg ht.1]; rw [abs_of_nonneg h] at hηj; linarith [ht.2]
    · rw [Set.uIcc_of_ge h] at ht; rw [abs_of_nonpos ht.2]; rw [abs_of_nonpos h] at hηj; linarith [ht.1]
  let Cexp : ℂ := ∑ i ∈ Finset.univ.erase j, (x i : ℂ) * w i
  let Ccos : ℂ := ∑ i ∈ Finset.univ.erase j, Complex.cos (w i)
  have hE_eq : ∀ u : ℂ, ∑ i : Fin 3, (x i : ℂ) * Function.update w j u i = (x j : ℂ) * u + Cexp := fun u => by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j), Function.update_self]
    congr 1; exact Finset.sum_congr rfl fun i hi => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
  have hD_eq : ∀ u : ℂ, disp3DC (Function.update w j u) - z = -2 * (Complex.cos u + Ccos) - z := fun u => by
    unfold disp3DC; rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j), Function.update_self]
    congr 2; congr 1; exact Finset.sum_congr rfl fun i hi => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
  have hne_pt : ∀ (θ t : ℝ), t ∈ Set.uIcc (0 : ℝ) ηj → -2 * (Complex.cos ((θ : ℂ) + Complex.I * (t : ℂ)) + Ccos) - z ≠ 0 := fun θ t ht h0 => by
    have hge := disp3DC_den_im_ge hz (Function.update w j ((θ : ℂ) + Complex.I * (t : ℂ))) fun i => by
      by_cases hij : i = j
      · subst hij; rw [Function.update_self]; simpa using ht_bd t ht
      · rw [Function.update_of_ne hij]; exact hw i hij
    rw [hD_eq, h0, Complex.zero_im] at hge; linarith
  let g : ℂ → ℂ := fun u => contourIntegrand x z (Function.update w j u)
  let g' : ℂ → ℂ := fun u => Complex.exp (Complex.I * ((x j : ℂ) * u + Cexp)) *
    ((Complex.I * (x j : ℂ)) * (-2 * (Complex.cos u + Ccos) - z)⁻¹ - (2 * Complex.sin u) * ((-2 * (Complex.cos u + Ccos) - z) ^ 2)⁻¹)
  refine periodic_contour_shift_1D (g := g) (g' := g') (fun t _ => ?_) (fun θ _ t ht => ?_) ?_
  · simp only [g, contourIntegrand, hE_eq, hD_eq]
    have h1 : Complex.exp (Complex.I * ((x j : ℂ) * ((Real.pi : ℂ) + Complex.I * (t : ℂ)) + Cexp)) =
        Complex.exp (Complex.I * ((x j : ℂ) * ((-Real.pi : ℂ) + Complex.I * (t : ℂ)) + Cexp)) := by
      rw [show Complex.I * ((x j : ℂ) * ((Real.pi : ℂ) + Complex.I * (t : ℂ)) + Cexp) =
        Complex.I * ((x j : ℂ) * ((-Real.pi : ℂ) + Complex.I * (t : ℂ)) + Cexp) + (x j : ℂ) * (2 * Real.pi * Complex.I) by ring,
        Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    have h2 : Complex.cos ((Real.pi : ℂ) + Complex.I * (t : ℂ)) = Complex.cos ((-Real.pi : ℂ) + Complex.I * (t : ℂ)) := by
      rw [show (Real.pi : ℂ) + Complex.I * (t : ℂ) = ((-Real.pi : ℂ) + Complex.I * (t : ℂ)) + (2 * Real.pi : ℂ) by ring, Complex.cos_add_two_pi]
    rw [h1, h2]
  · have hne := hne_pt θ t ht
    have hg_eq : g = fun u => Complex.exp (Complex.I * ((x j : ℂ) * u + Cexp)) * (-2 * (Complex.cos u + Ccos) - z)⁻¹ :=
      funext fun u => by simp only [g, contourIntegrand, hE_eq, hD_eq]
    rw [hg_eq]
    have hlinE : HasDerivAt (fun u => Complex.I * ((x j : ℂ) * u + Cexp)) (Complex.I * (x j : ℂ)) ((θ : ℂ) + Complex.I * (t : ℂ)) := by
      simpa using (((hasDerivAt_id _).const_mul (x j : ℂ)).add_const Cexp).const_mul Complex.I
    have hlinD : HasDerivAt (fun u => -2 * (Complex.cos u + Ccos) - z) (2 * Complex.sin ((θ : ℂ) + Complex.I * (t : ℂ))) ((θ : ℂ) + Complex.I * (t : ℂ)) := by
      simpa using (((Complex.hasDerivAt_cos _).add_const Ccos).const_mul (-2 : ℂ)).sub_const z
    have hprod := hlinE.cexp.mul (hlinD.inv hne)
    convert hprod using 1; simp only [g', div_eq_mul_inv, Pi.inv_apply]; ring
  · have hcD : Continuous (fun p : ℝ × ℝ => -2 * (Complex.cos ((p.1 : ℂ) + Complex.I * (p.2 : ℂ)) + Ccos) - z) := by fun_prop
    have hcE : Continuous (fun p : ℝ × ℝ => Complex.exp (Complex.I * ((x j : ℂ) * ((p.1 : ℂ) + Complex.I * (p.2 : ℂ)) + Cexp))) := by fun_prop
    have hcS : Continuous (fun p : ℝ × ℝ => 2 * Complex.sin ((p.1 : ℂ) + Complex.I * (p.2 : ℂ))) := by fun_prop
    have hcDinv : ContinuousOn (fun p : ℝ × ℝ => (-2 * (Complex.cos ((p.1 : ℂ) + Complex.I * (p.2 : ℂ)) + Ccos) - z)⁻¹)
        (Set.uIcc (-Real.pi) Real.pi ×ˢ Set.uIcc (0 : ℝ) ηj) :=
      hcD.continuousOn.inv₀ fun p hp => hne_pt p.1 p.2 hp.2
    have hcD2inv : ContinuousOn (fun p : ℝ × ℝ => ((-2 * (Complex.cos ((p.1 : ℂ) + Complex.I * (p.2 : ℂ)) + Ccos) - z) ^ 2)⁻¹)
        (Set.uIcc (-Real.pi) Real.pi ×ˢ Set.uIcc (0 : ℝ) ηj) :=
      (hcD.pow 2).continuousOn.inv₀ fun p hp => pow_ne_zero 2 (hne_pt p.1 p.2 hp.2)
    exact hcE.continuousOn.mul ((continuousOn_const.mul hcDinv).sub (hcS.continuousOn.mul hcD2inv))

private lemma contourIntegrand_continuous {X : Type} [TopologicalSpace X] {z : ℂ} (hz : 0 < z.im) (x : Site3D)
    (f₀ f₁ f₂ : X → ℂ) (hf0 : Continuous f₀) (hf1 : Continuous f₁) (hf2 : Continuous f₂)
    (hb0 : ∀ p, |(f₀ p).im| ≤ min (z.im / 36) (1 / 3))
    (hb1 : ∀ p, |(f₁ p).im| ≤ min (z.im / 36) (1 / 3))
    (hb2 : ∀ p, |(f₂ p).im| ≤ min (z.im / 36) (1 / 3)) :
    Continuous (fun p => contourIntegrand x z ![f₀ p, f₁ p, f₂ p]) := by
  have hE : Continuous (fun p => Complex.exp (Complex.I * ((x 0 : ℂ) * f₀ p + (x 1 : ℂ) * f₁ p + (x 2 : ℂ) * f₂ p))) :=
    Complex.continuous_exp.comp (continuous_const.mul (((continuous_const.mul hf0).add (continuous_const.mul hf1)).add (continuous_const.mul hf2)))
  have hD : Continuous (fun p => -2 * (Complex.cos (f₀ p) + Complex.cos (f₁ p) + Complex.cos (f₂ p)) - z) :=
    (continuous_const.mul (((Complex.continuous_cos.comp hf0).add (Complex.continuous_cos.comp hf1)).add (Complex.continuous_cos.comp hf2))).sub continuous_const
  have hEq : (fun p => contourIntegrand x z ![f₀ p, f₁ p, f₂ p]) =
      fun p => Complex.exp (Complex.I * ((x 0 : ℂ) * f₀ p + (x 1 : ℂ) * f₁ p + (x 2 : ℂ) * f₂ p)) *
        (-2 * (Complex.cos (f₀ p) + Complex.cos (f₁ p) + Complex.cos (f₂ p)) - z)⁻¹ :=
    funext fun p => by simp only [contourIntegrand, disp3DC, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one]; rfl
  rw [hEq]
  exact hE.mul (hD.inv₀ fun p h0z => by
    have hge := disp3DC_den_im_ge hz ![f₀ p, f₁ p, f₂ p] fun i => by fin_cases i <;> [exact hb0 p; exact hb1 p; exact hb2 p]
    have hd : disp3DC ![f₀ p, f₁ p, f₂ p] - z = -2 * (Complex.cos (f₀ p) + Complex.cos (f₁ p) + Complex.cos (f₂ p)) - z := by
      simp only [disp3DC, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one]; rfl
    rw [hd, h0z, Complex.zero_im] at hge; linarith)

/-- Exponential decay of `freeGreen3D z x` via holomorphic contour shift. -/
theorem freeGreen3D_exp_decay {z : ℂ} (hz : 0 < z.im) (x : Site3D) :
    ‖freeGreen3D z x‖ ≤ (2 / z.im) * Real.exp (-min (z.im / 36) (1 / 3) * (l1Dist3D 0 x : ℝ)) := by
  let α : ℝ := min (z.im / 36) (1 / 3)
  have hα0 : 0 < α := lt_min (by linarith) (by norm_num)
  let η : Fin 3 → ℝ := fun j => if 0 ≤ x j then α else -α
  have hη_abs : ∀ j : Fin 3, |η j| ≤ min (z.im / 36) (1 / 3) := fun j => by
    simp only [η]; split_ifs
    · exact le_of_eq (abs_of_pos hα0)
    · rw [abs_neg]; exact le_of_eq (abs_of_pos hα0)
  have hshifted : freeGreen3D z x = ((2 * Real.pi : ℂ)⁻¹) ^ 3 *
      ∫ k₀ in (-Real.pi)..Real.pi, ∫ k₁ in (-Real.pi)..Real.pi, ∫ k₂ in (-Real.pi)..Real.pi,
        contourIntegrand x z ![((k₀ : ℂ) + Complex.I * (η 0 : ℂ)), ((k₁ : ℂ) + Complex.I * (η 1 : ℂ)), ((k₂ : ℂ) + Complex.I * (η 2 : ℂ))] := by
    rw [freeGreen3D_fourier hz x]; unfold contAvg3D; congr 1
    have hreal : ∀ k₀ k₁ k₂ : ℝ, Complex.exp (Complex.I * ∑ j : Fin 3, (x j : ℂ) * ((![k₀, k₁, k₂] j : ℝ) : ℂ)) * ((disp3D ![k₀, k₁, k₂] : ℂ) - z)⁻¹ =
        contourIntegrand x z ![(k₀ : ℂ), (k₁ : ℂ), (k₂ : ℂ)] := fun k₀ k₁ k₂ => by
      simp only [contourIntegrand, disp3DC, disp3D, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, vec3_two]; push_cast; rfl
    simp_rw [hreal]
    have h0le : |(0 : ℝ)| ≤ min (z.im / 36) (1 / 3) := by rw [abs_zero]; exact le_of_lt hα0
    have hs2 : ∀ k₀ k₁ : ℝ, ∫ k₂ in (-Real.pi)..Real.pi, contourIntegrand x z ![(k₀ : ℂ), (k₁ : ℂ), (k₂ : ℂ)] =
        ∫ k₂ in (-Real.pi)..Real.pi, contourIntegrand x z ![(k₀ : ℂ), (k₁ : ℂ), ((k₂ : ℂ) + Complex.I * (η 2 : ℂ))] := fun k₀ k₁ => by
      have h := (contour_shift_3D_coord hz x 2 ![(k₀ : ℂ), (k₁ : ℂ), 0] (hη_abs 2)
        (fun i hi => by fin_cases i <;> [simpa using h0le; simpa using h0le; exact absurd rfl hi])).symm
      exact (intervalIntegral.integral_congr fun k₂ _ => by congr 1; ext i; fin_cases i <;> simp).trans
        (h.trans (intervalIntegral.integral_congr fun k₂ _ => by congr 1; ext i; fin_cases i <;> simp))
    have hs1 : ∀ k₀ : ℝ, ∫ k₁ in (-Real.pi)..Real.pi, ∫ k₂ in (-Real.pi)..Real.pi, contourIntegrand x z ![(k₀ : ℂ), (k₁ : ℂ), ((k₂ : ℂ) + Complex.I * (η 2 : ℂ))] =
        ∫ k₁ in (-Real.pi)..Real.pi, ∫ k₂ in (-Real.pi)..Real.pi, contourIntegrand x z ![(k₀ : ℂ), ((k₁ : ℂ) + Complex.I * (η 1 : ℂ)), ((k₂ : ℂ) + Complex.I * (η 2 : ℂ))] := fun k₀ => by
      have hc12_0 : Continuous (fun p : ℝ × ℝ => contourIntegrand x z ![(k₀ : ℂ), (p.1 : ℂ), ((p.2 : ℂ) + Complex.I * (η 2 : ℂ))]) :=
        contourIntegrand_continuous (X := ℝ × ℝ) hz x (fun _ => (k₀ : ℂ)) (fun p => (p.1 : ℂ)) (fun p => (p.2 : ℂ) + Complex.I * (η 2 : ℂ))
          continuous_const (Complex.continuous_ofReal.comp continuous_fst) ((Complex.continuous_ofReal.comp continuous_snd).add continuous_const)
          (fun _ => by simpa using h0le) (fun _ => by simpa using h0le) (fun _ => by simpa using hη_abs 2)
      have hc12_1 : Continuous (fun p : ℝ × ℝ => contourIntegrand x z ![(k₀ : ℂ), ((p.1 : ℂ) + Complex.I * (η 1 : ℂ)), ((p.2 : ℂ) + Complex.I * (η 2 : ℂ))]) :=
        contourIntegrand_continuous (X := ℝ × ℝ) hz x (fun _ => (k₀ : ℂ)) (fun p => (p.1 : ℂ) + Complex.I * (η 1 : ℂ)) (fun p => (p.2 : ℂ) + Complex.I * (η 2 : ℂ))
          continuous_const ((Complex.continuous_ofReal.comp continuous_fst).add continuous_const) ((Complex.continuous_ofReal.comp continuous_snd).add continuous_const)
          (fun _ => by simpa using h0le) (fun _ => by simpa using hη_abs 1) (fun _ => by simpa using hη_abs 2)
      rw [intervalIntegral_swap_continuousOn (f := fun k₁ k₂ => contourIntegrand x z ![(k₀ : ℂ), (k₁ : ℂ), ((k₂ : ℂ) + Complex.I * (η 2 : ℂ))]) hc12_0.continuousOn,
        intervalIntegral_swap_continuousOn (f := fun k₁ k₂ => contourIntegrand x z ![(k₀ : ℂ), ((k₁ : ℂ) + Complex.I * (η 1 : ℂ)), ((k₂ : ℂ) + Complex.I * (η 2 : ℂ))]) hc12_1.continuousOn]
      refine intervalIntegral.integral_congr fun k₂ _ => ?_
      have h := (contour_shift_3D_coord hz x 1 ![(k₀ : ℂ), 0, ((k₂ : ℂ) + Complex.I * (η 2 : ℂ))] (hη_abs 1)
        (fun i hi => by fin_cases i <;> [simpa using h0le; exact absurd rfl hi; simpa using hη_abs 2])).symm
      exact (intervalIntegral.integral_congr fun k₁ _ => by congr 1; ext i; fin_cases i <;> simp).trans
        (h.trans (intervalIntegral.integral_congr fun k₁ _ => by congr 1; ext i; fin_cases i <;> simp))
    have hs0 : ∫ k₀ in (-Real.pi)..Real.pi, ∫ k₁ in (-Real.pi)..Real.pi, ∫ k₂ in (-Real.pi)..Real.pi,
          contourIntegrand x z ![(k₀ : ℂ), ((k₁ : ℂ) + Complex.I * (η 1 : ℂ)), ((k₂ : ℂ) + Complex.I * (η 2 : ℂ))] =
        ∫ k₀ in (-Real.pi)..Real.pi, ∫ k₁ in (-Real.pi)..Real.pi, ∫ k₂ in (-Real.pi)..Real.pi,
          contourIntegrand x z ![((k₀ : ℂ) + Complex.I * (η 0 : ℂ)), ((k₁ : ℂ) + Complex.I * (η 1 : ℂ)), ((k₂ : ℂ) + Complex.I * (η 2 : ℂ))] := by
      have hc012_0 : Continuous (fun p : (ℝ × ℝ) × ℝ => contourIntegrand x z ![(p.1.1 : ℂ), ((p.1.2 : ℂ) + Complex.I * (η 1 : ℂ)), ((p.2 : ℂ) + Complex.I * (η 2 : ℂ))]) :=
        contourIntegrand_continuous (X := (ℝ × ℝ) × ℝ) hz x
          (fun p => (p.1.1 : ℂ)) (fun p => (p.1.2 : ℂ) + Complex.I * (η 1 : ℂ)) (fun p => (p.2 : ℂ) + Complex.I * (η 2 : ℂ))
          (Complex.continuous_ofReal.comp (continuous_fst.comp continuous_fst))
          ((Complex.continuous_ofReal.comp (continuous_snd.comp continuous_fst)).add continuous_const)
          ((Complex.continuous_ofReal.comp continuous_snd).add continuous_const)
          (fun _ => by simpa using h0le) (fun _ => by simpa using hη_abs 1) (fun _ => by simpa using hη_abs 2)
      have hc012_1 : Continuous (fun p : (ℝ × ℝ) × ℝ => contourIntegrand x z ![((p.1.1 : ℂ) + Complex.I * (η 0 : ℂ)), ((p.1.2 : ℂ) + Complex.I * (η 1 : ℂ)), ((p.2 : ℂ) + Complex.I * (η 2 : ℂ))]) :=
        contourIntegrand_continuous (X := (ℝ × ℝ) × ℝ) hz x
          (fun p => (p.1.1 : ℂ) + Complex.I * (η 0 : ℂ)) (fun p => (p.1.2 : ℂ) + Complex.I * (η 1 : ℂ)) (fun p => (p.2 : ℂ) + Complex.I * (η 2 : ℂ))
          ((Complex.continuous_ofReal.comp (continuous_fst.comp continuous_fst)).add continuous_const)
          ((Complex.continuous_ofReal.comp (continuous_snd.comp continuous_fst)).add continuous_const)
          ((Complex.continuous_ofReal.comp continuous_snd).add continuous_const)
          (fun _ => by simpa using hη_abs 0) (fun _ => by simpa using hη_abs 1) (fun _ => by simpa using hη_abs 2)
      have hc01_0 : Continuous (fun p : ℝ × ℝ => ∫ k₂ in (-Real.pi)..Real.pi,
          contourIntegrand x z ![(p.1 : ℂ), ((p.2 : ℂ) + Complex.I * (η 1 : ℂ)), ((k₂ : ℂ) + Complex.I * (η 2 : ℂ))]) :=
        intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hc012_0 (-Real.pi) Real.pi
      have hc01_1 : Continuous (fun p : ℝ × ℝ => ∫ k₂ in (-Real.pi)..Real.pi,
          contourIntegrand x z ![((p.1 : ℂ) + Complex.I * (η 0 : ℂ)), ((p.2 : ℂ) + Complex.I * (η 1 : ℂ)), ((k₂ : ℂ) + Complex.I * (η 2 : ℂ))]) :=
        intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hc012_1 (-Real.pi) Real.pi
      rw [intervalIntegral_swap_continuousOn (f := fun k₀ k₁ => ∫ k₂ in (-Real.pi)..Real.pi, contourIntegrand x z ![(k₀ : ℂ), ((k₁ : ℂ) + Complex.I * (η 1 : ℂ)), ((k₂ : ℂ) + Complex.I * (η 2 : ℂ))]) hc01_0.continuousOn,
        intervalIntegral_swap_continuousOn (f := fun k₀ k₁ => ∫ k₂ in (-Real.pi)..Real.pi, contourIntegrand x z ![((k₀ : ℂ) + Complex.I * (η 0 : ℂ)), ((k₁ : ℂ) + Complex.I * (η 1 : ℂ)), ((k₂ : ℂ) + Complex.I * (η 2 : ℂ))]) hc01_1.continuousOn]
      refine intervalIntegral.integral_congr fun k₁ _ => ?_
      have hc02_0 : Continuous (fun p : ℝ × ℝ => contourIntegrand x z ![(p.1 : ℂ), ((k₁ : ℂ) + Complex.I * (η 1 : ℂ)), ((p.2 : ℂ) + Complex.I * (η 2 : ℂ))]) :=
        contourIntegrand_continuous (X := ℝ × ℝ) hz x (fun p => (p.1 : ℂ)) (fun _ => (k₁ : ℂ) + Complex.I * (η 1 : ℂ)) (fun p => (p.2 : ℂ) + Complex.I * (η 2 : ℂ))
          (Complex.continuous_ofReal.comp continuous_fst) continuous_const ((Complex.continuous_ofReal.comp continuous_snd).add continuous_const)
          (fun _ => by simpa using h0le) (fun _ => by simpa using hη_abs 1) (fun _ => by simpa using hη_abs 2)
      have hc02_1 : Continuous (fun p : ℝ × ℝ => contourIntegrand x z ![((p.1 : ℂ) + Complex.I * (η 0 : ℂ)), ((k₁ : ℂ) + Complex.I * (η 1 : ℂ)), ((p.2 : ℂ) + Complex.I * (η 2 : ℂ))]) :=
        contourIntegrand_continuous (X := ℝ × ℝ) hz x (fun p => (p.1 : ℂ) + Complex.I * (η 0 : ℂ)) (fun _ => (k₁ : ℂ) + Complex.I * (η 1 : ℂ)) (fun p => (p.2 : ℂ) + Complex.I * (η 2 : ℂ))
          ((Complex.continuous_ofReal.comp continuous_fst).add continuous_const) continuous_const ((Complex.continuous_ofReal.comp continuous_snd).add continuous_const)
          (fun _ => by simpa using hη_abs 0) (fun _ => by simpa using hη_abs 1) (fun _ => by simpa using hη_abs 2)
      rw [intervalIntegral_swap_continuousOn (f := fun k₀ k₂ => contourIntegrand x z ![(k₀ : ℂ), ((k₁ : ℂ) + Complex.I * (η 1 : ℂ)), ((k₂ : ℂ) + Complex.I * (η 2 : ℂ))]) hc02_0.continuousOn,
        intervalIntegral_swap_continuousOn (f := fun k₀ k₂ => contourIntegrand x z ![((k₀ : ℂ) + Complex.I * (η 0 : ℂ)), ((k₁ : ℂ) + Complex.I * (η 1 : ℂ)), ((k₂ : ℂ) + Complex.I * (η 2 : ℂ))]) hc02_1.continuousOn]
      refine intervalIntegral.integral_congr fun k₂ _ => ?_
      have h := (contour_shift_3D_coord hz x 0 ![0, ((k₁ : ℂ) + Complex.I * (η 1 : ℂ)), ((k₂ : ℂ) + Complex.I * (η 2 : ℂ))] (hη_abs 0)
        (fun i hi => by fin_cases i <;> [exact absurd rfl hi; simpa using hη_abs 1; simpa using hη_abs 2])).symm
      exact (intervalIntegral.integral_congr fun k₀ _ => by congr 1; ext i; fin_cases i <;> simp).trans
        (h.trans (intervalIntegral.integral_congr fun k₀ _ => by congr 1; ext i; fin_cases i <;> simp))
    exact (intervalIntegral.integral_congr fun k₀ _ => (intervalIntegral.integral_congr fun k₁ _ => hs2 k₀ k₁).trans (hs1 k₀)).trans hs0
  rw [hshifted, norm_mul, norm_pow, norm_inv, show (2 * Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl,
    Complex.norm_of_nonneg (le_of_lt two_pi_pos)]
  have hpt_bd : ∀ k₀ k₁ k₂ : ℝ, ‖contourIntegrand x z ![((k₀ : ℂ) + Complex.I * (η 0 : ℂ)), ((k₁ : ℂ) + Complex.I * (η 1 : ℂ)), ((k₂ : ℂ) + Complex.I * (η 2 : ℂ))]‖ ≤
      (2 / z.im) * Real.exp (-α * (l1Dist3D 0 x : ℝ)) := fun k₀ k₁ k₂ => by
    unfold contourIntegrand; rw [norm_mul, norm_inv, Complex.norm_exp]
    have hre : (Complex.I * ∑ j : Fin 3, (x j : ℂ) * ![((k₀ : ℂ) + Complex.I * (η 0 : ℂ)), ((k₁ : ℂ) + Complex.I * (η 1 : ℂ)), ((k₂ : ℂ) + Complex.I * (η 2 : ℂ))] j).re =
        -α * (l1Dist3D 0 x : ℝ) := by
      have hterm : ∀ j : Fin 3, -(x j : ℝ) * η j = -α * ((Int.natAbs (x j) : ℕ) : ℝ) := fun j => by
        have habs : ((Int.natAbs (x j) : ℕ) : ℝ) = |(x j : ℝ)| := by rw [← Int.cast_natCast, ← Int.abs_eq_natAbs, Int.cast_abs]
        rw [habs]; simp only [η]; split_ifs with h
        · rw [abs_of_nonneg (by exact_mod_cast h)]; ring
        · push Not at h; rw [abs_of_neg (by exact_mod_cast h)]; ring
      have hl1 : (l1Dist3D 0 x : ℝ) = ((Int.natAbs (x 0) : ℕ) : ℝ) + ((Int.natAbs (x 1) : ℕ) : ℝ) + ((Int.natAbs (x 2) : ℕ) : ℝ) := by
        simp [l1Dist3D, Fin.sum_univ_three]
      rw [hl1, Fin.sum_univ_three]
      have h2 : (![((k₀ : ℂ) + Complex.I * (η 0 : ℂ)), ((k₁ : ℂ) + Complex.I * (η 1 : ℂ)), ((k₂ : ℂ) + Complex.I * (η 2 : ℂ))] : Fin 3 → ℂ) 2 =
          (k₂ : ℂ) + Complex.I * (η 2 : ℂ) := rfl
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, h2]
      have h0 : (Complex.I * ((x 0 : ℂ) * ((k₀ : ℂ) + Complex.I * (η 0 : ℂ)) + (x 1 : ℂ) * ((k₁ : ℂ) + Complex.I * (η 1 : ℂ)) +
          (x 2 : ℂ) * ((k₂ : ℂ) + Complex.I * (η 2 : ℂ)))).re = -(x 0 : ℝ) * η 0 + -(x 1 : ℝ) * η 1 + -(x 2 : ℝ) * η 2 := by simp; ring
      rw [h0, hterm 0, hterm 1, hterm 2]; ring
    have hden_ge : z.im / 2 ≤ ‖disp3DC ![((k₀ : ℂ) + Complex.I * (η 0 : ℂ)), ((k₁ : ℂ) + Complex.I * (η 1 : ℂ)), ((k₂ : ℂ) + Complex.I * (η 2 : ℂ))] - z‖ := by
      have h1 := disp3DC_den_im_ge hz ![((k₀ : ℂ) + Complex.I * (η 0 : ℂ)), ((k₁ : ℂ) + Complex.I * (η 1 : ℂ)), ((k₂ : ℂ) + Complex.I * (η 2 : ℂ))]
        (fun i => by fin_cases i <;> [simpa using hη_abs 0; simpa using hη_abs 1; simpa using hη_abs 2])
      have h2 := Complex.abs_im_le_norm (disp3DC ![((k₀ : ℂ) + Complex.I * (η 0 : ℂ)), ((k₁ : ℂ) + Complex.I * (η 1 : ℂ)), ((k₂ : ℂ) + Complex.I * (η 2 : ℂ))] - z)
      linarith [neg_le_abs (disp3DC ![((k₀ : ℂ) + Complex.I * (η 0 : ℂ)), ((k₁ : ℂ) + Complex.I * (η 1 : ℂ)), ((k₂ : ℂ) + Complex.I * (η 2 : ℂ))] - z).im]
    rw [hre, mul_comm]
    have hinv : ‖disp3DC ![((k₀ : ℂ) + Complex.I * (η 0 : ℂ)), ((k₁ : ℂ) + Complex.I * (η 1 : ℂ)), ((k₂ : ℂ) + Complex.I * (η 2 : ℂ))] - z‖⁻¹ ≤ 2 / z.im := by
      rw [show 2 / z.im = (z.im / 2)⁻¹ by field_simp [ne_of_gt hz]]; exact inv_anti₀ (by linarith) hden_ge
    exact mul_le_mul_of_nonneg_right hinv (Real.exp_nonneg _)
  have hint3 : ‖∫ k₀ in (-Real.pi)..Real.pi, ∫ k₁ in (-Real.pi)..Real.pi, ∫ k₂ in (-Real.pi)..Real.pi,
        contourIntegrand x z ![((k₀ : ℂ) + Complex.I * (η 0 : ℂ)), ((k₁ : ℂ) + Complex.I * (η 1 : ℂ)), ((k₂ : ℂ) + Complex.I * (η 2 : ℂ))]‖ ≤
      (2 * Real.pi) ^ 3 * ((2 / z.im) * Real.exp (-α * (l1Dist3D 0 x : ℝ))) := by
    have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := -Real.pi) (b := Real.pi)
      (C := (2 * Real.pi) ^ 2 * ((2 / z.im) * Real.exp (-α * (l1Dist3D 0 x : ℝ)))) fun k₀ _ => by
        have h2 := intervalIntegral.norm_integral_le_of_norm_le_const (a := -Real.pi) (b := Real.pi)
          (C := (2 * Real.pi) * ((2 / z.im) * Real.exp (-α * (l1Dist3D 0 x : ℝ)))) fun k₁ _ => by
            have h3 := intervalIntegral.norm_integral_le_of_norm_le_const (a := -Real.pi) (b := Real.pi)
              (C := (2 / z.im) * Real.exp (-α * (l1Dist3D 0 x : ℝ))) fun k₂ _ => hpt_bd k₀ k₁ k₂
            rw [abs_pi_sub_neg_pi] at h3; linarith
        rw [abs_pi_sub_neg_pi] at h2; linarith
    rw [abs_pi_sub_neg_pi] at h1; linarith
  calc ((2 * Real.pi)⁻¹) ^ 3 * _ ≤ ((2 * Real.pi)⁻¹) ^ 3 * ((2 * Real.pi) ^ 3 * ((2 / z.im) * Real.exp (-α * (l1Dist3D 0 x : ℝ)))) :=
        mul_le_mul_of_nonneg_left hint3 (by positivity)
    _ = (2 / z.im) * Real.exp (-α * (l1Dist3D 0 x : ℝ)) := by field_simp [ne_of_gt Real.pi_pos]

private lemma summable_int_exp_neg {c : ℝ} (hc : 0 < c) :
    Summable (fun m : ℤ => Real.exp (-c * (Int.natAbs m : ℝ))) ∧
      ∑' m : ℤ, Real.exp (-c * (Int.natAbs m : ℝ)) = 1 + 2 * Real.exp (-c) / (1 - Real.exp (-c)) := by
  let q : ℝ := Real.exp (-c)
  have hq0 : 0 ≤ q := Real.exp_nonneg _
  have hq1 : q < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hpow : ∀ n : ℕ, Real.exp (-c * ((n + 1 : ℕ) : ℝ)) = q * q ^ n := fun n => by
    simp only [q, ← Real.exp_nat_mul, ← Real.exp_add]; congr 1; push_cast; ring
  have hsum_pos : HasSum (fun n : ℕ => Real.exp (-c * ((n + 1 : ℕ) : ℝ))) (q / (1 - q)) := by
    simp_rw [hpow, div_eq_mul_inv]; exact (hasSum_geometric_of_lt_one hq0 hq1).mul_left q
  let f0 : ℤ → ℝ := fun m => if m = 0 then 1 else 0
  let fp : ℤ → ℝ := fun m => if 0 < m then Real.exp (-c * (Int.natAbs m : ℝ)) else 0
  let fn : ℤ → ℝ := fun m => if m < 0 then Real.exp (-c * (Int.natAbs m : ℝ)) else 0
  have h0 : HasSum f0 1 := hasSum_ite_eq (0 : ℤ) (1 : ℝ)
  have hp : HasSum fp (q / (1 - q)) := by
    have hinj : Function.Injective (fun n : ℕ => ((n : ℤ) + 1)) := fun a b h => by
      have : (a : ℤ) = (b : ℤ) := by linarith
      exact_mod_cast this
    have h0 : ∀ m ∉ Set.range (fun n : ℕ => ((n : ℤ) + 1)), fp m = 0 := fun m hm => by
      simp only [fp]; split_ifs with h
      · exact absurd ⟨(m - 1).toNat, by dsimp; rw [Int.toNat_of_nonneg (by omega)]; ring⟩ hm
      · rfl
    refine (Function.Injective.hasSum_iff hinj h0).mp ?_
    refine hsum_pos.congr_fun fun n => ?_
    simp only [Function.comp_apply, fp]
    rw [ite_eq_left (by omega : 0 < ((n : ℤ) + 1)), show Int.natAbs ((n : ℤ) + 1) = n + 1 by omega]
  have hn : HasSum fn (q / (1 - q)) := by
    have hinj : Function.Injective (fun n : ℕ => -((n : ℤ) + 1)) := fun a b h => by
      have : (a : ℤ) = (b : ℤ) := by linarith
      exact_mod_cast this
    have h0 : ∀ m ∉ Set.range (fun n : ℕ => -((n : ℤ) + 1)), fn m = 0 := fun m hm => by
      simp only [fn]; split_ifs with h
      · exact absurd ⟨(-m - 1).toNat, by dsimp; rw [Int.toNat_of_nonneg (by omega)]; ring⟩ hm
      · rfl
    refine (Function.Injective.hasSum_iff hinj h0).mp ?_
    refine hsum_pos.congr_fun fun n => ?_
    simp only [Function.comp_apply, fn]
    rw [ite_eq_left (by omega : -((n : ℤ) + 1) < 0), show Int.natAbs (-((n : ℤ) + 1)) = n + 1 by omega]
  have htot : HasSum (fun m : ℤ => f0 m + (fp m + fn m)) (1 + (q / (1 - q) + q / (1 - q))) := h0.add (hp.add hn)
  have heq : (fun m : ℤ => f0 m + (fp m + fn m)) = fun m : ℤ => Real.exp (-c * (Int.natAbs m : ℝ)) := funext fun m => by
    simp only [f0, fp, fn]
    rcases lt_trichotomy m 0 with h | rfl | h
    · simp [ne_of_lt h, not_lt.mpr (le_of_lt h), h]
    · simp
    · simp [ne_of_gt h, not_lt.mpr (le_of_lt h), h]
  rw [heq, show 1 + (q / (1 - q) + q / (1 - q)) = 1 + 2 * q / (1 - q) by ring] at htot
  exact ⟨htot.summable, htot.tsum_eq⟩

private lemma summable_site3D_exp_neg {c : ℝ} (hc : 0 < c) :
    Summable (fun n : Site3D => Real.exp (-c * (l1Dist3D 0 n : ℝ))) ∧
      ∑' n : Site3D, Real.exp (-c * (l1Dist3D 0 n : ℝ)) = (1 + 2 * Real.exp (-c) / (1 - Real.exp (-c))) ^ 3 := by
  obtain ⟨hs1, ht1⟩ := summable_int_exp_neg hc
  let e : Site3D ≃ ℤ × ℤ × ℤ :=
    ⟨fun n => (n 0, n 1, n 2), fun p => ![p.1, p.2.1, p.2.2], fun n => by ext j; fin_cases j <;> rfl, fun ⟨_, _, _⟩ => rfl⟩
  let f1 : ℤ → ℝ := fun m => Real.exp (-c * (Int.natAbs m : ℝ))
  have hprod : ∀ n : Site3D, Real.exp (-c * (l1Dist3D 0 n : ℝ)) = f1 (n 0) * (f1 (n 1) * f1 (n 2)) := fun n => by
    have hl1 : (l1Dist3D 0 n : ℝ) = (Int.natAbs (n 0) : ℝ) + (Int.natAbs (n 1) : ℝ) + (Int.natAbs (n 2) : ℝ) := by
      simp [l1Dist3D, Fin.sum_univ_three]
    rw [hl1]; simp only [f1, ← Real.exp_add]; congr 1; ring
  have hs2 : Summable (fun p : ℤ × ℤ => f1 p.1 * f1 p.2) :=
    Summable.mul_of_nonneg hs1 hs1 (fun _ => Real.exp_nonneg _) (fun _ => Real.exp_nonneg _)
  have hs3 : Summable (fun p : ℤ × ℤ × ℤ => f1 p.1 * (f1 p.2.1 * f1 p.2.2)) :=
    Summable.mul_of_nonneg hs1 hs2 (fun _ => Real.exp_nonneg _) (fun _ => mul_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _))
  refine ⟨by simp_rw [hprod]; exact (e.summable_iff).mpr hs3, ?_⟩
  have heq : ∑' n : Site3D, Real.exp (-c * (l1Dist3D 0 n : ℝ)) = ∑' p : ℤ × ℤ × ℤ, f1 p.1 * (f1 p.2.1 * f1 p.2.2) := by
    simp_rw [hprod]; exact Equiv.tsum_eq e (fun p : ℤ × ℤ × ℤ => f1 p.1 * (f1 p.2.1 * f1 p.2.2))
  rw [heq, (tsum_mul_tsum_of_summable_norm hs1.norm hs2.norm).symm, (tsum_mul_tsum_of_summable_norm hs1.norm hs1.norm).symm]
  simp only [ht1]; ring

private lemma summable_freeGreen3D_translate (L : ℕ) [NeZero L] {z : ℂ} (hz : 0 < z.im) (x : Site3D) :
    Summable (fun n : Site3D => freeGreen3D z (fun j => x j + (L : ℤ) * n j)) := by
  let α : ℝ := min (z.im / 36) (1 / 3)
  have hα0 : 0 < α := lt_min (by linarith) (by norm_num)
  have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (NeZero.pos L)
  obtain ⟨hs, _⟩ := summable_site3D_exp_neg (mul_pos hα0 hLpos)
  refine Summable.of_norm_bounded (g := fun n : Site3D =>
    ((2 / z.im) * Real.exp (α * (l1Dist3D 0 x : ℝ))) * Real.exp (-(α * (L : ℝ)) * (l1Dist3D 0 n : ℝ))) (hs.mul_left _) fun n => ?_
  refine (freeGreen3D_exp_decay hz _).trans ?_
  rw [mul_assoc, ← Real.exp_add]; refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
  have htri : (L : ℝ) * (l1Dist3D 0 n : ℝ) ≤ (l1Dist3D 0 x : ℝ) + (l1Dist3D 0 (fun j => x j + (L : ℤ) * n j) : ℝ) := by
    have hl1 : ∀ y : Site3D, (l1Dist3D 0 y : ℝ) = (Int.natAbs (y 0) : ℝ) + (Int.natAbs (y 1) : ℝ) + (Int.natAbs (y 2) : ℝ) := fun y => by
      simp [l1Dist3D, Fin.sum_univ_three]
    rw [hl1, hl1, hl1]
    have h1 : ∀ j : Fin 3, (L : ℝ) * (Int.natAbs (n j) : ℝ) ≤ (Int.natAbs (x j) : ℝ) + (Int.natAbs (x j + (L : ℤ) * n j) : ℝ) := fun j => by
      have ha : Int.natAbs ((L : ℤ) * n j) ≤ Int.natAbs (x j) + Int.natAbs (x j + (L : ℤ) * n j) := by omega
      rw [Int.natAbs_mul, Int.natAbs_natCast] at ha; exact_mod_cast ha
    linarith [h1 0, h1 1, h1 2]
  nlinarith

/-- Exact periodization identity `G^L(x) = ∑_{n ∈ ℤ³} G^∞(x_rep + L n)`. -/
theorem torusFreeGreen3D_eq_tsum_freeGreen3D (L : ℕ) [NeZero L] {z : ℂ} (hz : 0 < z.im) (x : Torus3D L) :
    torusFreeGreen3D L z x = ∑' n : Site3D, freeGreen3D z (fun j => torusCenteredRep L x j + (L : ℤ) * n j) := by
  let P_ker : Torus3D L → ℂ := fun d => ∑' n : Site3D, freeGreen3D z (fun j => torusCenteredRep L d j + (L : ℤ) * n j)
  have hshift_rep : ∀ (y : Site3D) (d : Torus3D L), (∀ j, (y j : ZMod L) = d j) →
      ∑' n : Site3D, freeGreen3D z (fun j => y j + (L : ℤ) * n j) = P_ker d := fun y d hyd => by
    have hdiv : ∀ j : Fin 3, ∃ q : ℤ, y j = torusCenteredRep L d j + (L : ℤ) * q := fun j => by
      have heq : ((y j - torusCenteredRep L d j : ℤ) : ZMod L) = 0 := by
        rw [Int.cast_sub, hyd j, show ((torusCenteredRep L d j : ℤ) : ZMod L) = d j from centeredRepZMod_cast L (d j), sub_self]
      rcases (ZMod.intCast_zmod_eq_zero_iff_dvd _ L).mp heq with ⟨q, hq⟩; exact ⟨q, by linarith⟩
    choose q hq using hdiv
    have h1 : (fun n : Site3D => freeGreen3D z (fun j => y j + (L : ℤ) * n j)) =
        fun n : Site3D => freeGreen3D z (fun j => torusCenteredRep L d j + (L : ℤ) * ((Equiv.addLeft q) n j)) :=
      funext fun n => by congr 1; funext j; simp only [Equiv.coe_addLeft, Pi.add_apply, hq j]; ring
    rw [h1]; exact Equiv.tsum_eq (Equiv.addLeft q) (fun n : Site3D => freeGreen3D z (fun j => torusCenteredRep L d j + (L : ℤ) * n j))
  let A : Matrix (Torus3D L) (Torus3D L) ℂ := -torusAdj3D L - z • (1 : Matrix (Torus3D L) (Torus3D L) ℂ)
  let P : Matrix (Torus3D L) (Torus3D L) ℂ := Matrix.of fun u v => P_ker (u - v)
  have hAP : A * P = 1 := by
    ext u v
    simp only [Matrix.mul_apply, A, P, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply, Matrix.one_apply,
      Matrix.of_apply, smul_eq_mul, sub_mul, neg_mul, Finset.sum_sub_distrib, Finset.sum_neg_distrib,
      mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    have hadj : ∑ w : Torus3D L, torusAdj3D L u w * P_ker (w - v) = ∑ s : Fin 6, P_ker (u + torusStep3D L s - v) := by
      simp only [torusAdj3D, Finset.sum_mul]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun s _ => by simp [ite_mul, Finset.sum_ite_eq']
    rw [hadj]
    have hs_step : ∀ s : Fin 6, P_ker (u + torusStep3D L s - v) =
        ∑' n : Site3D, freeGreen3D z (fun j => torusCenteredRep L (u - v) j + (L : ℤ) * n j + unitStep3D s j) := fun s => by
      have hcast : ∀ j : Fin 3, ((torusCenteredRep L (u - v) j + unitStep3D s j : ℤ) : ZMod L) = (u + torusStep3D L s - v) j := fun j => by
        unfold torusCenteredRep; rw [Int.cast_add, centeredRepZMod_cast]; simp [torusStep3D]; ring
      rw [← hshift_rep (fun j => torusCenteredRep L (u - v) j + unitStep3D s j) (u + torusStep3D L s - v) hcast]
      congr 1; funext n; congr 1; funext j; ring
    simp_rw [hs_step]
    have hss : ∀ s ∈ (Finset.univ : Finset (Fin 6)), Summable (fun n : Site3D => freeGreen3D z (fun j => torusCenteredRep L (u - v) j + (L : ℤ) * n j + unitStep3D s j)) :=
      fun s _ => (summable_freeGreen3D_translate L hz (fun j => torusCenteredRep L (u - v) j + unitStep3D s j)).congr fun n => by congr 1; funext j; ring
    have h1s : Summable (fun n : Site3D => -∑ s : Fin 6, freeGreen3D z (fun j => torusCenteredRep L (u - v) j + (L : ℤ) * n j + unitStep3D s j)) :=
      (summable_sum hss).neg
    have h2s : Summable (fun n : Site3D => z * freeGreen3D z (fun j => torusCenteredRep L (u - v) j + (L : ℤ) * n j)) :=
      (summable_freeGreen3D_translate L hz (torusCenteredRep L (u - v))).mul_left z
    rw [(Summable.tsum_finsetSum hss).symm, ← tsum_neg, ← tsum_mul_left, ← h1s.tsum_sub h2s]
    have hcz : centeredRepZMod L 0 = 0 := by simp [centeredRepZMod]
    have hiff : ∀ n : Site3D, ((fun j => torusCenteredRep L (u - v) j + (L : ℤ) * n j) = 0) ↔ (u = v ∧ n = 0) := fun n => by
      constructor
      · intro h0
        have huv : u = v := by
          ext j; have hj := congrFun h0 j; simp only [Pi.zero_apply] at hj
          have hc : ((torusCenteredRep L (u - v) j + (L : ℤ) * n j : ℤ) : ZMod L) = 0 := by rw [hj]; simp
          unfold torusCenteredRep at hc
          rw [Int.cast_add, centeredRepZMod_cast, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul, add_zero] at hc
          exact sub_eq_zero.mp hc
        refine ⟨huv, ?_⟩; subst huv; ext j
        have hj := congrFun h0 j; simp only [sub_self, torusCenteredRep, Pi.zero_apply, hcz, zero_add] at hj
        exact (mul_eq_zero.mp hj).resolve_left (Int.natCast_ne_zero.mpr (NeZero.ne L))
      · rintro ⟨rfl, rfl⟩; ext j; simp [torusCenteredRep, hcz]
    simp_rw [show ∀ n : Site3D, (-∑ s : Fin 6, freeGreen3D z (fun j => torusCenteredRep L (u - v) j + (L : ℤ) * n j + unitStep3D s j)) -
        z * freeGreen3D z (fun j => torusCenteredRep L (u - v) j + (L : ℤ) * n j) =
        if (fun j => torusCenteredRep L (u - v) j + (L : ℤ) * n j) = 0 then (1 : ℂ) else 0 from
      fun n => freeGreen3D_resolvent_eq hz (fun j => torusCenteredRep L (u - v) j + (L : ℤ) * n j)]
    by_cases huv : u = v
    · subst huv; simp only [↓reduceIte]
      have hite : ∀ n : Site3D, (if (fun j => torusCenteredRep L (u - u) j + (L : ℤ) * n j) = 0 then (1 : ℂ) else 0) = if n = 0 then 1 else 0 :=
        fun n => by
          by_cases hn : n = 0
          · subst hn; simp only [↓reduceIte]; exact ite_eq_left (by ext j; simp [torusCenteredRep, hcz])
          · rw [ite_eq_right hn, ite_eq_right fun h => hn ((hiff n).mp h).2]
      simp_rw [hite]; exact (hasSum_ite_eq (0 : Site3D) (1 : ℂ)).tsum_eq
    · simp only [huv, ↓reduceIte]
      have h0 : ∀ n : Site3D, (if (fun j => torusCenteredRep L (u - v) j + (L : ℤ) * n j) = 0 then (1 : ℂ) else 0) = 0 :=
        fun n => ite_eq_right fun h => absurd ((hiff n).mp h).1 huv
      simp_rw [h0, tsum_zero]
  have hAG : A * torusFreeGreenMat L z = 1 := torusFreeGreenMat_mul_left L (fun k h => by have := congrArg Complex.im h; simp at this; linarith)
  have hAsym : Aᵀ = A := by
    ext u v; simp only [Matrix.transpose_apply, A, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    have hadj : torusAdj3D L v u = torusAdj3D L u v := by
      let opp : Fin 6 ≃ Fin 6 :=
        ⟨fun | 0 => 1 | 1 => 0 | 2 => 3 | 3 => 2 | 4 => 5 | 5 => 4,
         fun | 0 => 1 | 1 => 0 | 2 => 3 | 3 => 2 | 4 => 5 | 5 => 4,
         fun s => by fin_cases s <;> rfl, fun s => by fin_cases s <;> rfl⟩
      have hopp : ∀ s : Fin 6, torusStep3D L (opp s) = -torusStep3D L s := fun s => by
        fin_cases s <;> ext j <;> fin_cases j <;> simp [opp, torusStep3D, unitStep3D]
      unfold torusAdj3D
      refine (Equiv.sum_comp opp _).symm.trans (Finset.sum_congr rfl fun s _ => ?_)
      rw [hopp s]; congr 1; exact propext ⟨fun h => by rw [h]; abel, fun h => by rw [h]; abel⟩
    by_cases huv : u = v <;> simp [hadj, huv, eq_comm]
  have hGsym : (torusFreeGreenMat L z)ᵀ = torusFreeGreenMat L z := by
    ext u v; simp only [Matrix.transpose_apply, torusFreeGreenMat, torusFreeGreen3D, torusAvg]
    congr 1; refine (Equiv.sum_comp (Equiv.neg (Torus3D L)) _).symm.trans (Finset.sum_congr rfl fun k _ => ?_)
    have hdisp : torusDisp L (-k) = torusDisp L k := by
      unfold torusDisp disp3D torusAngle; congr 1; refine Finset.sum_congr rfl fun j _ => ?_
      have h1 := congrArg Complex.re (exp_two_pi_div_eq_of_zmodEq L (m := ((-k j).val : ℤ)) (n := -((k j).val : ℤ)) (by simp))
      have hre : ∀ a : ℝ, (Complex.exp (Complex.I * (a : ℂ))).re = Real.cos a := fun a => by rw [mul_comm, Complex.exp_ofReal_mul_I_re]
      rw [hre, hre] at h1; simpa [torusAngle1D, mul_neg, neg_div, Real.cos_neg] using h1
    have hch : torusChar L (-k) (v - u) = torusChar L k (u - v) := by
      rw [torusChar_neg_left, show v - u = -(u - v) by abel, torusChar_comm, torusChar_neg_left, torusChar_comm, star_star]
    simp only [Equiv.neg_apply, torusRes, hdisp, hch]
  have hGA : torusFreeGreenMat L z * A = 1 := by
    have ht := congrArg Matrix.transpose hAG
    rwa [Matrix.transpose_mul, Matrix.transpose_one, hAsym, hGsym] at ht
  have hGP : torusFreeGreenMat L z = P := by
    calc torusFreeGreenMat L z = torusFreeGreenMat L z * (A * P) := by rw [hAP, Matrix.mul_one]
      _ = (torusFreeGreenMat L z * A) * P := (Matrix.mul_assoc _ _ _).symm
      _ = P := by rw [hGA, Matrix.one_mul]
  simpa [torusFreeGreenMat, P, P_ker] using congrFun (congrFun hGP x) 0

/-- Exponential periodization tail `‖G^L(x) - G^∞(x_rep)‖ ≤ (30 / Im z) exp(-α L / 2)`. -/
theorem torusFreeGreen3D_sub_freeGreen3D_le (L : ℕ) [NeZero L] {z : ℂ} (hz : 0 < z.im)
    (hαL : 4 ≤ min (z.im / 36) (1 / 3) * (L : ℝ)) (x : Torus3D L) :
    ‖torusFreeGreen3D L z x - freeGreen3D z (torusCenteredRep L x)‖ ≤
      (30 / z.im) * Real.exp (-(min (z.im / 36) (1 / 3) * (L : ℝ)) / 2) := by
  let α : ℝ := min (z.im / 36) (1 / 3); let c : ℝ := α * (L : ℝ) / 2
  have hc2 : 2 ≤ c := by simp only [c, α]; linarith
  have hc0 : 0 < c := by linarith
  have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (NeZero.pos L)
  rw [torusFreeGreen3D_eq_tsum_freeGreen3D L hz x]
  let f : Site3D → ℂ := fun n => freeGreen3D z (fun j => torusCenteredRep L x j + (L : ℤ) * n j)
  have hsf : Summable f := summable_freeGreen3D_translate L hz (torusCenteredRep L x)
  have hs_ite_f : Summable (fun n : Site3D => if n = 0 then f 0 else 0) :=
    summable_of_ne_finset_zero (s := {(0 : Site3D)}) fun n hn => ite_eq_right (by simpa using hn)
  let f' : Site3D → ℂ := fun n => f n - if n = 0 then f 0 else 0
  have hsf' : Summable f' := hsf.sub hs_ite_f
  have hdiff_eq : (∑' n : Site3D, f n) - freeGreen3D z (torusCenteredRep L x) = ∑' n : Site3D, f' n := by
    have h0 : f 0 = freeGreen3D z (torusCenteredRep L x) := by simp [f]
    rw [← h0, ← (hasSum_ite_eq (0 : Site3D) (f 0)).tsum_eq, ← hsf.tsum_sub hs_ite_f]
  rw [hdiff_eq]
  obtain ⟨hs_exp, ht_exp⟩ := summable_site3D_exp_neg hc0
  have hs_ite_g : Summable (fun n : Site3D => if n = 0 then (2 / z.im : ℝ) else 0) :=
    summable_of_ne_finset_zero (s := {(0 : Site3D)}) fun n hn => ite_eq_right (by simpa using hn)
  let g' : Site3D → ℝ := fun n => (2 / z.im) * Real.exp (-c * (l1Dist3D 0 n : ℝ)) - if n = 0 then 2 / z.im else 0
  have hsg' : Summable g' := (hs_exp.mul_left (2 / z.im)).sub hs_ite_g
  have hdom : ∀ n : Site3D, ‖f' n‖ ≤ g' n := fun n => by
    by_cases hn : n = 0
    · simp [f', g', hn, l1Dist3D]
    · simp only [f', g', hn, ↓reduceIte, sub_zero]
      refine (freeGreen3D_exp_decay hz _).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity))
      have hcoord : ∀ j : Fin 3, ((L : ℝ) / 2) * (Int.natAbs (n j) : ℝ) ≤ (Int.natAbs (torusCenteredRep L x j + (L : ℤ) * n j) : ℝ) := fun j => by
        have hrep : (Int.natAbs (torusCenteredRep L x j) : ℝ) ≤ (L : ℝ) / 2 := by
          have hle := centeredRepZMod_abs_le L (x j)
          have habs : (Int.natAbs (torusCenteredRep L x j) : ℝ) = |(torusCenteredRep L x j : ℝ)| := by
            rw [← Int.cast_natCast, ← Int.abs_eq_natAbs, Int.cast_abs]
          unfold torusCenteredRep at habs ⊢; linarith
        by_cases hnj : n j = 0
        · simp [hnj]
        · have h1r : (1 : ℝ) ≤ (Int.natAbs (n j) : ℝ) := by exact_mod_cast Int.natAbs_pos.mpr hnj
          have ha : Int.natAbs ((L : ℤ) * n j) ≤ Int.natAbs (torusCenteredRep L x j) + Int.natAbs (torusCenteredRep L x j + (L : ℤ) * n j) := by omega
          rw [Int.natAbs_mul, Int.natAbs_natCast] at ha
          have hc' : (L : ℝ) * (Int.natAbs (n j) : ℝ) ≤ (Int.natAbs (torusCenteredRep L x j) : ℝ) + (Int.natAbs (torusCenteredRep L x j + (L : ℤ) * n j) : ℝ) := by exact_mod_cast ha
          nlinarith
      have hsum_c : ((L : ℝ) / 2) * (l1Dist3D 0 n : ℝ) ≤ (l1Dist3D 0 (fun j => torusCenteredRep L x j + (L : ℤ) * n j) : ℝ) := by
        have hl1 : ∀ y : Site3D, (l1Dist3D 0 y : ℝ) = (Int.natAbs (y 0) : ℝ) + (Int.natAbs (y 1) : ℝ) + (Int.natAbs (y 2) : ℝ) := fun y => by
          simp [l1Dist3D, Fin.sum_univ_three]
        rw [hl1, hl1]; linarith [hcoord 0, hcoord 1, hcoord 2]
      have hαnn : 0 ≤ α := le_min (by linarith) (by norm_num)
      have : c * (l1Dist3D 0 n : ℝ) = α * (((L : ℝ) / 2) * (l1Dist3D 0 n : ℝ)) := by simp only [c]; ring
      nlinarith
  have hnorm_sum : ‖∑' n : Site3D, f' n‖ ≤ ∑' n : Site3D, g' n :=
    (norm_tsum_le_tsum_norm hsf'.norm).trans (Summable.tsum_le_tsum hdom hsf'.norm hsg')
  have htsum_g' : ∑' n : Site3D, g' n = (2 / z.im) * ((1 + 2 * Real.exp (-c) / (1 - Real.exp (-c))) ^ 3 - 1) := by
    rw [(hs_exp.mul_left (2 / z.im)).tsum_sub hs_ite_g, tsum_mul_left, ht_exp, (hasSum_ite_eq (0 : Site3D) (2 / z.im)).tsum_eq]; ring
  have hec_le : Real.exp (-c) ≤ 1 / 4 := by
    have h1 : (4 : ℝ) ≤ Real.exp 2 := by
      have e1 := Real.add_one_le_exp (1 : ℝ)
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]; nlinarith
    rw [Real.exp_neg, one_div]
    exact (inv_le_inv₀ (Real.exp_pos c) (by norm_num)).mpr (h1.trans (Real.exp_le_exp.mpr hc2))
  set u : ℝ := 2 * Real.exp (-c) / (1 - Real.exp (-c))
  have hu_le : u ≤ (8 / 3 : ℝ) * Real.exp (-c) := by rw [div_le_iff₀ (by linarith)]; nlinarith [Real.exp_nonneg (-c)]
  have hu0 : 0 ≤ u := div_nonneg (by positivity) (by linarith)
  have hu23 : u ≤ 2 / 3 := by linarith
  have hu2 : u ^ 2 ≤ (2 / 3 : ℝ) * u := by nlinarith
  have hu3 : u ^ 3 ≤ (4 / 9 : ℝ) * u := by nlinarith
  have hcube : (1 + u) ^ 3 - 1 ≤ 15 * Real.exp (-c) := by nlinarith
  calc ‖∑' n : Site3D, f' n‖ ≤ (2 / z.im) * ((1 + u) ^ 3 - 1) := by rw [← htsum_g']; exact hnorm_sum
    _ ≤ (2 / z.im) * (15 * Real.exp (-c)) := mul_le_mul_of_nonneg_left hcube (by positivity)
    _ = (30 / z.im) * Real.exp (-(α * (L : ℝ)) / 2) := by simp only [c]; ring

private lemma log_two_add_le_rpow {u : ℝ} (hu : 0 ≤ u) :
    Real.log (2 + u) ≤ 24 * (1 + u) ^ ((1 : ℝ) / 12) := by
  have h1 : Real.log (2 + u) = 12 * Real.log ((2 + u) ^ ((1 : ℝ) / 12)) := by rw [Real.log_rpow (by linarith)]; ring
  have h2 : Real.log ((2 + u) ^ ((1 : ℝ) / 12)) ≤ (2 + u) ^ ((1 : ℝ) / 12) - 1 := Real.log_le_sub_one_of_pos (by positivity)
  have h3 : (2 + u) ^ ((1 : ℝ) / 12) ≤ 2 * (1 + u) ^ ((1 : ℝ) / 12) := by
    calc (2 + u) ^ ((1 : ℝ) / 12) ≤ (2 * (1 + u)) ^ ((1 : ℝ) / 12) := Real.rpow_le_rpow (by linarith) (by linarith) (by norm_num)
      _ = (2 : ℝ) ^ ((1 : ℝ) / 12) * (1 + u) ^ ((1 : ℝ) / 12) := Real.mul_rpow (by norm_num) (by linarith)
      _ ≤ 2 * (1 + u) ^ ((1 : ℝ) / 12) := mul_le_mul_of_nonneg_right
          ((Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num : (1 : ℝ) / 12 ≤ 1)).trans_eq (Real.rpow_one 2)) (by positivity)
  linarith

/-- Finite-torus spatial decay with both `(1+d)^{-1/4}` and `10^{-5}` exponents. -/
theorem torusFreeGreen3D_spatial_decay {C₁ C_tail : ℝ} (hC1 : 0 ≤ C₁) (hCt : 0 ≤ C_tail)
    (hbm : ∀ m : ℤ, ∀ s : ℝ, 0 ≤ s → ‖bessel1D m s‖ ≤ C₁ * (1 + s) ^ (-(1 : ℝ) / 3))
    (hbtail : ∀ m : ℤ, ∀ s : ℝ, 0 ≤ s → 4 * s ≤ |(m : ℝ)| → ‖bessel1D m s‖ ≤ C_tail * (1 + |(m : ℝ)|) ^ (-3 : ℝ))
    (L : ℕ) [NeZero L] {z : ℂ} (hz : 0 < z.im) (hαL : 4 ≤ min (z.im / 36) (1 / 3) * (L : ℝ))
    (htail : (30 / z.im) * Real.exp (-(min (z.im / 36) (1 / 3) * (L : ℝ)) / 2) ≤ (1 + (L : ℝ)) ^ (-(1 : ℝ) / 4))
    (x : Torus3D L) :
    ‖torusFreeGreen3D L z x‖ ≤ (24 * (1000 * C₁ + C_tail + 4) + 1) * (1 + (torusLinfDist L x : ℝ)) ^ (-(1 : ℝ) / 4) ∧
    ‖torusFreeGreen3D L z x‖ ≤ (24 * (1000 * C₁ + C_tail + 4) + 1) * (1 + (torusLinfDist L x : ℝ)) ^ (-(10 : ℝ) ^ (-5 : ℝ)) := by
  have hd_eq : linfDist3D 0 (torusCenteredRep L x) = torusLinfDist L x := by simp [linfDist3D, torusLinfDist, torusCenteredRep]
  have hd_le_L : (torusLinfDist L x : ℝ) ≤ (L : ℝ) := by
    have h1 : ∀ j : Fin 3, (Int.natAbs (torusCenteredRep L x j) : ℝ) ≤ (L : ℝ) := fun j => by
      have hle := centeredRepZMod_abs_le L (x j)
      have habs : (Int.natAbs (torusCenteredRep L x j) : ℝ) = |(torusCenteredRep L x j : ℝ)| := by
        rw [← Int.cast_natCast, ← Int.abs_eq_natAbs, Int.cast_abs]
      unfold torusCenteredRep at habs ⊢; linarith [Nat.cast_nonneg (α := ℝ) L]
    have hmax : torusLinfDist L x = max (Int.natAbs (torusCenteredRep L x 0)) (max (Int.natAbs (torusCenteredRep L x 1)) (Int.natAbs (torusCenteredRep L x 2))) := by
      simp [torusLinfDist, linfDist3D]
    rw [hmax, Nat.cast_max, Nat.cast_max]; exact max_le (h1 0) (max_le (h1 1) (h1 2))
  have hinf := freeGreen3D_spatial_decay hC1 hCt hbm hbtail (le_of_lt hz) (torusCenteredRep L x)
  rw [hd_eq] at hinf
  have hinf2 : ‖freeGreen3D z (torusCenteredRep L x)‖ ≤ 24 * (1000 * C₁ + C_tail + 4) * (1 + (torusLinfDist L x : ℝ)) ^ (-(1 : ℝ) / 4) := by
    have hmul : (1 + (torusLinfDist L x : ℝ)) ^ (-(1 : ℝ) / 3) * (1 + (torusLinfDist L x : ℝ)) ^ ((1 : ℝ) / 12) =
        (1 + (torusLinfDist L x : ℝ)) ^ (-(1 : ℝ) / 4) := by rw [← Real.rpow_add (by positivity)]; congr 1; norm_num
    calc _ ≤ (1000 * C₁ + C_tail + 4) * (1 + (torusLinfDist L x : ℝ)) ^ (-(1 : ℝ) / 3) * (24 * (1 + (torusLinfDist L x : ℝ)) ^ ((1 : ℝ) / 12)) :=
          hinf.trans (mul_le_mul_of_nonneg_left (log_two_add_le_rpow (Nat.cast_nonneg _)) (by positivity))
      _ = 24 * (1000 * C₁ + C_tail + 4) * ((1 + (torusLinfDist L x : ℝ)) ^ (-(1 : ℝ) / 3) * (1 + (torusLinfDist L x : ℝ)) ^ ((1 : ℝ) / 12)) := by ring
      _ = _ := by rw [hmul]
  have hrpow_mono : (1 + (L : ℝ)) ^ (-(1 : ℝ) / 4) ≤ (1 + (torusLinfDist L x : ℝ)) ^ (-(1 : ℝ) / 4) :=
    Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by norm_num)
  have hper := (torusFreeGreen3D_sub_freeGreen3D_le L hz hαL x).trans (htail.trans hrpow_mono)
  have htri := norm_add_le (torusFreeGreen3D L z x - freeGreen3D z (torusCenteredRep L x)) (freeGreen3D z (torusCenteredRep L x))
  rw [sub_add_cancel] at htri
  have h14 : ‖torusFreeGreen3D L z x‖ ≤ (24 * (1000 * C₁ + C_tail + 4) + 1) * (1 + (torusLinfDist L x : ℝ)) ^ (-(1 : ℝ) / 4) := by linarith
  refine ⟨h14, h14.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by linarith [Nat.cast_nonneg (α := ℝ) (torusLinfDist L x)]) ?_) (by positivity))⟩
  have : (10 : ℝ) ^ (-5 : ℝ) = (1 / 100000 : ℝ) := by
    rw [show (-5 : ℝ) = -((5 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by norm_num), Real.rpow_natCast]; norm_num
  linarith

/-- Fourth-moment bound `H_i = ∑_{x ≠ 0} ‖h(x)‖⁴ ≤ 27 |A|⁴ M_G⁴ t^{3/2} + |A|² C_sp² t^{13/12} = o(t^{1.01})`. -/
theorem start_fourth_moment_bound (L : ℕ) [NeZero L] {χ E a c t M_G C_sp : ℝ} {r : ℂ}
    (hχ : χ = 0 ∨ χ = 1) (ht0 : 0 < t) (ht1 : t ≤ 1) (hrim : 0 < r.im) (hA0 : startA χ a c t r ≠ 0)
    (hfix : startMapL L χ E a c t r = r) (hCsp : 0 ≤ C_sp)
    (hG_unif : ∀ x : Torus3D L, ‖torusFreeGreen3D L (startZ E a t r) x‖ ≤ M_G)
    (hG_dec : ∀ x : Torus3D L, ‖torusFreeGreen3D L (startZ E a t r) x‖ ≤ C_sp * (1 + (torusLinfDist L x : ℝ)) ^ (-(1 : ℝ) / 4)) :
    ∑ x ∈ Finset.univ.erase (0 : Torus3D L), ‖startHKernel L χ E a c t r x‖ ^ 4 ≤
      27 * ‖startA χ a c t r‖ ^ 4 * M_G ^ 4 * t ^ ((3 : ℝ) / 2) + ‖startA χ a c t r‖ ^ 2 * C_sp ^ 2 * t ^ ((13 : ℝ) / 12) := by
  let R : ℕ := Nat.floor (t ^ (-(1 : ℝ) / 6))
  have hR_ge1 : 1 ≤ R := Nat.le_floor (by simpa using Real.one_le_rpow_of_pos_of_le_one_of_nonpos ht0 ht1 (by norm_num))
  have hR_le : (R : ℝ) ≤ t ^ (-(1 : ℝ) / 6) := Nat.floor_le (by positivity)
  have hR_gt : t ^ (-(1 : ℝ) / 6) < (R : ℝ) + 1 := Nat.lt_floor_add_one _
  let S_all : Finset (Torus3D L) := Finset.univ.erase 0
  let S_in : Finset (Torus3D L) := S_all.filter fun x => torusLinfDist L x ≤ R
  let S_out : Finset (Torus3D L) := S_all.filter fun x => R < torusLinfDist L x
  have hSout_eq : S_out = S_all.filter fun x => ¬ (torusLinfDist L x ≤ R) := by
    ext x; simp [S_out, not_le]
  have hsplit : ∑ x ∈ S_all, ‖startHKernel L χ E a c t r x‖ ^ 4 =
      ∑ x ∈ S_in, ‖startHKernel L χ E a c t r x‖ ^ 4 + ∑ x ∈ S_out, ‖startHKernel L χ E a c t r x‖ ^ 4 := by
    rw [hSout_eq]; exact (Finset.sum_filter_add_sum_filter_not S_all (fun x => torusLinfDist L x ≤ R) _).symm
  have hH_ne : ∀ x : Torus3D L, x ≠ 0 → ‖startHKernel L χ E a c t r x‖ ^ 2 =
      t * ‖startA χ a c t r‖ ^ 2 * ‖torusFreeGreen3D L (startZ E a t r) x‖ ^ 2 := fun x hx => by
    unfold startHKernel startWKernel
    rw [ite_eq_right hx, sub_zero, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg t),
      mul_pow, mul_pow, Real.sq_sqrt (le_of_lt ht0)]; ring
  have hcard_in : (S_in.card : ℝ) ≤ 27 * t ^ (-(1 : ℝ) / 2) := by
    let box : Finset (Fin 3 → ℤ) := Fintype.piFinset fun _ : Fin 3 => Finset.Icc (-(R : ℤ)) (R : ℤ)
    have hinj : Set.InjOn (torusCenteredRep L) (S_in : Set (Torus3D L)) := fun x _ y _ hxy => by
      ext j; rw [← centeredRepZMod_cast L (x j), ← centeredRepZMod_cast L (y j)]
      exact congrArg (fun m : ℤ => (m : ZMod L)) (congrFun hxy j)
    have hmaps : Set.MapsTo (torusCenteredRep L) (S_in : Set (Torus3D L)) (box : Set (Fin 3 → ℤ)) := fun x hx => by
      simp only [Finset.mem_coe, box, Fintype.mem_piFinset, Finset.mem_Icc]
      have hd : max (Int.natAbs (torusCenteredRep L x 0)) (max (Int.natAbs (torusCenteredRep L x 1)) (Int.natAbs (torusCenteredRep L x 2))) ≤ R := by
        simpa [torusLinfDist, linfDist3D] using (Finset.mem_filter.mp hx).2
      intro j; have hj : Int.natAbs (torusCenteredRep L x j) ≤ R := by
        fin_cases j
        · exact le_trans (le_max_left _ _) hd
        · exact le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hd
        · exact le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hd
      omega
    have hbox : box.card = (2 * R + 1) ^ 3 := by
      simp only [box, Fintype.card_piFinset, Int.card_Icc, Finset.prod_const, Finset.card_univ, Fintype.card_fin]; congr 1; omega
    have h3R : (2 * (R : ℝ) + 1) ≤ 3 * t ^ (-(1 : ℝ) / 6) := by
      have h1 : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR_ge1
      linarith
    calc (S_in.card : ℝ) ≤ ((2 * R + 1) ^ 3 : ℕ) := by exact_mod_cast (Finset.card_le_card_of_injOn _ hmaps hinj).trans_eq hbox
      _ = (2 * (R : ℝ) + 1) ^ 3 := by push_cast; rfl
      _ ≤ (3 * t ^ (-(1 : ℝ) / 6)) ^ 3 := pow_le_pow_left₀ (by positivity) h3R 3
      _ = 27 * t ^ (-(1 : ℝ) / 2) := by rw [mul_pow, ← Real.rpow_natCast (t ^ _), ← Real.rpow_mul (le_of_lt ht0)]; norm_num
  have hsum_in : ∑ x ∈ S_in, ‖startHKernel L χ E a c t r x‖ ^ 4 ≤ 27 * ‖startA χ a c t r‖ ^ 4 * M_G ^ 4 * t ^ ((3 : ℝ) / 2) := by
    have hpt : ∀ x ∈ S_in, ‖startHKernel L χ E a c t r x‖ ^ 4 ≤ t ^ 2 * ‖startA χ a c t r‖ ^ 4 * M_G ^ 4 := fun x hx => by
      rw [show ‖startHKernel L χ E a c t r x‖ ^ 4 = (‖startHKernel L χ E a c t r x‖ ^ 2) ^ 2 by ring,
        hH_ne x (Finset.mem_erase.mp (Finset.mem_filter.mp hx).1).1]
      exact (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hG_unif x) 2) (by positivity)) 2).trans_eq (by ring)
    have htpow : t ^ (-(1 : ℝ) / 2) * t ^ 2 = t ^ ((3 : ℝ) / 2) := by rw [← Real.rpow_natCast t 2, ← Real.rpow_add ht0]; congr 1; norm_num
    calc _ ≤ (S_in.card : ℝ) * (t ^ 2 * ‖startA χ a c t r‖ ^ 4 * M_G ^ 4) := (Finset.sum_le_sum hpt).trans_eq (by simp [Finset.sum_const, nsmul_eq_mul])
      _ ≤ (27 * t ^ (-(1 : ℝ) / 2)) * (t ^ 2 * ‖startA χ a c t r‖ ^ 4 * M_G ^ 4) := mul_le_mul_of_nonneg_right hcard_in (by positivity)
      _ = 27 * ‖startA χ a c t r‖ ^ 4 * M_G ^ 4 * (t ^ (-(1 : ℝ) / 2) * t ^ 2) := by ring
      _ = _ := by rw [htpow]
  have hsum_out : ∑ x ∈ S_out, ‖startHKernel L χ E a c t r x‖ ^ 4 ≤ ‖startA χ a c t r‖ ^ 2 * C_sp ^ 2 * t ^ ((13 : ℝ) / 12) := by
    have hmax : ∀ x ∈ S_out, ‖startHKernel L χ E a c t r x‖ ^ 2 ≤ ‖startA χ a c t r‖ ^ 2 * C_sp ^ 2 * t ^ ((13 : ℝ) / 12) := fun x hx => by
      have hgt : R < torusLinfDist L x := (Finset.mem_filter.mp hx).2
      have hd_ge : t ^ (-(1 : ℝ) / 6) ≤ 1 + (torusLinfDist L x : ℝ) := by
        have h1 : (R : ℝ) + 1 ≤ (torusLinfDist L x : ℝ) := by exact_mod_cast hgt
        linarith
      have hpow : (1 + (torusLinfDist L x : ℝ)) ^ (-(1 : ℝ) / 4) ≤ t ^ ((1 : ℝ) / 24) :=
        (Real.rpow_le_rpow_of_nonpos (by positivity) hd_ge (by norm_num)).trans_eq (by rw [← Real.rpow_mul (le_of_lt ht0)]; norm_num)
      have hG2 : ‖torusFreeGreen3D L (startZ E a t r) x‖ ^ 2 ≤ C_sp ^ 2 * t ^ ((1 : ℝ) / 12) :=
        (pow_le_pow_left₀ (norm_nonneg _) ((hG_dec x).trans (mul_le_mul_of_nonneg_left hpow hCsp)) 2).trans_eq
          (by rw [mul_pow, ← Real.rpow_natCast (t ^ _), ← Real.rpow_mul (le_of_lt ht0)]; norm_num)
      rw [hH_ne x (Finset.mem_erase.mp (Finset.mem_filter.mp hx).1).1]
      have ht13 : t * t ^ ((1 : ℝ) / 12) = t ^ ((13 : ℝ) / 12) := by
        calc t * t ^ ((1 : ℝ) / 12) = t ^ (1 : ℝ) * t ^ ((1 : ℝ) / 12) := by rw [Real.rpow_one]
          _ = t ^ ((13 : ℝ) / 12) := by rw [← Real.rpow_add ht0]; congr 1; norm_num
      calc _ ≤ t * ‖startA χ a c t r‖ ^ 2 * (C_sp ^ 2 * t ^ ((1 : ℝ) / 12)) := mul_le_mul_of_nonneg_left hG2 (by positivity)
        _ = ‖startA χ a c t r‖ ^ 2 * C_sp ^ 2 * (t * t ^ ((1 : ℝ) / 12)) := by ring
        _ = _ := by rw [ht13]
    have hstoch : ∑ x ∈ S_out, ‖startHKernel L χ E a c t r x‖ ^ 2 ≤ 1 := by
      have h1 := Finset.sum_le_sum_of_subset_of_nonneg (s := S_out) (t := Finset.univ)
        (f := fun x => ‖startHKernel L χ E a c t r x‖ ^ 2) (Finset.subset_univ _) fun _ _ _ => sq_nonneg _
      rwa [start_F_sum_eq_one L hχ ht0 hrim hA0 hfix] at h1
    calc ∑ x ∈ S_out, ‖startHKernel L χ E a c t r x‖ ^ 4
        = ∑ x ∈ S_out, ‖startHKernel L χ E a c t r x‖ ^ 2 * ‖startHKernel L χ E a c t r x‖ ^ 2 := Finset.sum_congr rfl fun _ _ => by ring
      _ ≤ (‖startA χ a c t r‖ ^ 2 * C_sp ^ 2 * t ^ ((13 : ℝ) / 12)) * ∑ x ∈ S_out, ‖startHKernel L χ E a c t r x‖ ^ 2 := by
          rw [Finset.mul_sum]; exact Finset.sum_le_sum fun x hx => mul_le_mul_of_nonneg_right (hmax x hx) (sq_nonneg _)
      _ ≤ ‖startA χ a c t r‖ ^ 2 * C_sp ^ 2 * t ^ ((13 : ℝ) / 12) := mul_le_of_le_one_right (by positivity) hstoch
  rw [hsplit]; linarith

/-- Explicit `H_i ≤ 0.75 t^{1.01}` stage-boundary cap corollary. -/
theorem start_fourth_moment_le_cap (L : ℕ) [NeZero L] {χ E a c t M_G C_sp : ℝ} {r : ℂ}
    (hχ : χ = 0 ∨ χ = 1) (ht0 : 0 < t) (ht1 : t ≤ 1) (hrim : 0 < r.im) (hA0 : startA χ a c t r ≠ 0)
    (hfix : startMapL L χ E a c t r = r) (hCsp : 0 ≤ C_sp)
    (hG_unif : ∀ x : Torus3D L, ‖torusFreeGreen3D L (startZ E a t r) x‖ ≤ M_G)
    (hG_dec : ∀ x : Torus3D L, ‖torusFreeGreen3D L (startZ E a t r) x‖ ≤ C_sp * (1 + (torusLinfDist L x : ℝ)) ^ (-(1 : ℝ) / 4))
    (hsmall : 27 * ‖startA χ a c t r‖ ^ 4 * M_G ^ 4 * t ^ ((49 : ℝ) / 100) + ‖startA χ a c t r‖ ^ 2 * C_sp ^ 2 * t ^ ((11 : ℝ) / 150) ≤ 3 / 4) :
    ∑ x ∈ Finset.univ.erase (0 : Torus3D L), ‖startHKernel L χ E a c t r x‖ ^ 4 ≤ (3 / 4 : ℝ) * t ^ ((101 : ℝ) / 100) := by
  have h1 := start_fourth_moment_bound L hχ ht0 ht1 hrim hA0 hfix hCsp hG_unif hG_dec
  have he1 : t ^ ((3 : ℝ) / 2) = t ^ ((49 : ℝ) / 100) * t ^ ((101 : ℝ) / 100) := by rw [← Real.rpow_add ht0]; congr 1; norm_num
  have he2 : t ^ ((13 : ℝ) / 12) = t ^ ((11 : ℝ) / 150) * t ^ ((101 : ℝ) / 100) := by rw [← Real.rpow_add ht0]; congr 1; norm_num
  rw [he1, he2] at h1
  calc _ ≤ (27 * ‖startA χ a c t r‖ ^ 4 * M_G ^ 4 * t ^ ((49 : ℝ) / 100) + ‖startA χ a c t r‖ ^ 2 * C_sp ^ 2 * t ^ ((11 : ℝ) / 150)) * t ^ ((101 : ℝ) / 100) := by linarith
    _ ≤ (3 / 4 : ℝ) * t ^ ((101 : ℝ) / 100) := mul_le_mul_of_nonneg_right hsmall (by positivity)

/-! ## Section 6: High-Frequency Decay of `F̂`, Low-Frequency Two-Sided Bounds & Sharp Comparison Form `(A)` -/

private lemma torusFreqNormSq_nonneg (L : ℕ) [NeZero L] (ξ : Torus3D L) : 0 ≤ torusFreqNormSq L ξ :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

private lemma torusFreqNorm_nonneg (L : ℕ) [NeZero L] (ξ : Torus3D L) : 0 ≤ torusFreqNorm L ξ :=
  Real.sqrt_nonneg _

private lemma torusFreqNorm_sq (L : ℕ) [NeZero L] (ξ : Torus3D L) : (torusFreqNorm L ξ) ^ 2 = torusFreqNormSq L ξ :=
  Real.sq_sqrt (torusFreqNormSq_nonneg L ξ)

private lemma torusDisp_neg (L : ℕ) [NeZero L] (k : Torus3D L) : torusDisp L (-k) = torusDisp L k := by
  unfold torusDisp disp3D torusAngle; congr 1; refine Finset.sum_congr rfl fun j _ => ?_
  have h1 := congrArg Complex.re (exp_two_pi_div_eq_of_zmodEq L (m := ((-k j).val : ℤ)) (n := -((k j).val : ℤ)) (by simp))
  have hre : ∀ a : ℝ, (Complex.exp (Complex.I * (a : ℂ))).re = Real.cos a := fun a => by rw [mul_comm, Complex.exp_ofReal_mul_I_re]
  rw [hre, hre] at h1; simpa [torusAngle1D, mul_neg, neg_div, Real.cos_neg] using h1

private lemma torusFreeGreen3D_neg (L : ℕ) [NeZero L] (z : ℂ) (x : Torus3D L) :
    torusFreeGreen3D L z (-x) = torusFreeGreen3D L z x := by
  unfold torusFreeGreen3D torusAvg; congr 1
  refine (Equiv.sum_comp (Equiv.neg (Torus3D L)) _).symm.trans (Finset.sum_congr rfl fun k _ => ?_)
  have hch : torusChar L (-k) (-x) = torusChar L k x := by
    rw [torusChar_neg_left, torusChar_comm, torusChar_neg_left, torusChar_comm, star_star]
  simp only [Equiv.neg_apply, torusRes, torusDisp_neg, hch]

private lemma cos_torusAngle_add_freq (L : ℕ) [NeZero L] (a b : ZMod L) :
    Real.cos (torusAngle1D L a + torusFreqCoord L b) = Real.cos (torusAngle1D L (a + b)) := by
  have hz : (((a.val : ℤ) + centeredRepZMod L b : ℤ) : ZMod L) = (((a + b).val : ℤ) : ZMod L) := by
    rw [Int.cast_add, Int.cast_natCast, ZMod.natCast_zmod_val, centeredRepZMod_cast, Int.cast_natCast, ZMod.natCast_zmod_val]
  have h1 := congrArg Complex.re (exp_two_pi_div_eq_of_zmodEq L hz)
  have hre : ∀ t : ℝ, (Complex.exp (Complex.I * (t : ℂ))).re = Real.cos t := fun t => by rw [mul_comm, Complex.exp_ofReal_mul_I_re]
  rw [hre, hre] at h1
  have harg : 2 * Real.pi * ((((a.val : ℤ) + centeredRepZMod L b : ℤ) : ℝ)) / (L : ℝ) = torusAngle1D L a + torusFreqCoord L b := by
    unfold torusAngle1D torusFreqCoord; push_cast; ring
  rw [harg] at h1; simpa [torusAngle1D] using h1

private lemma torusDisp_add_eq (L : ℕ) [NeZero L] (k ξ : Torus3D L) :
    torusDisp L (k + ξ) = disp3D (fun j => torusAngle L k j + torusFreqCoord L (ξ j)) := by
  unfold torusDisp disp3D torusAngle; congr 1
  exact Finset.sum_congr rfl fun j _ => (cos_torusAngle_add_freq L (k j) (ξ j)).symm

/-- Exact Fourier symbol of `F`: `F̂(ξ) = t |A|² ⟨R(k) star(R(k + ξ))⟩_L - χ t |r|²`. -/
theorem startF_DFT_eq (L : ℕ) [NeZero L] {χ E a c t : ℝ} {r : ℂ} (hχ : χ = 0 ∨ χ = 1) (ht0 : 0 ≤ t)
    (hfix : startMapL L χ E a c t r = r) (ξ : Torus3D L) :
    torusDFT L (startFKernel L χ E a c t r) ξ =
      (t : ℂ) * ((‖startA χ a c t r‖ ^ 2 : ℝ) : ℂ) *
        torusAvg L (fun k => torusRes L (startZ E a t r) k * star (torusRes L (startZ E a t r) (k + ξ))) -
      ((χ * t * ‖r‖ ^ 2 : ℝ) : ℂ) := by
  set z : ℂ := startZ E a t r
  have hG0 : startA χ a c t r * torusFreeGreen3D L z 0 = r := by
    have : torusFreeGreen3D L z 0 = torusMeanR L z := by simp [torusFreeGreen3D, torusMeanR, torusChar_zero_right]
    rw [this]; exact hfix
  have hmul_conj : ∀ w : ℂ, ((‖w‖ ^ 2 : ℝ) : ℂ) = w * star w := fun w => by
    rw [← Complex.normSq_eq_norm_sq, Complex.star_def, Complex.mul_conj]
  have hF_eq : ∀ d : Torus3D L, startFKernel L χ E a c t r d =
      (t : ℂ) * ((‖startA χ a c t r‖ ^ 2 : ℝ) : ℂ) * (torusFreeGreen3D L z d * star (torusFreeGreen3D L z d)) -
        if d = 0 then ((χ * t * ‖r‖ ^ 2 : ℝ) : ℂ) else 0 := fun d => by
    unfold startFKernel startHKernel startWKernel
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg t), mul_pow, Real.sq_sqrt ht0]
    by_cases hd : d = 0
    · subst hd; simp only [↓reduceIte]; rw [show startZ E a t r = z from rfl, hG0]
      rw [show r - (χ : ℂ) * r = ((1 - χ : ℝ) : ℂ) * r by push_cast; ring, norm_mul, Complex.norm_real,
        Real.norm_eq_abs, mul_pow, sq_abs, ← hmul_conj, ← Complex.ofReal_mul, ← Complex.ofReal_mul, mul_assoc t,
        show ‖startA χ a c t r‖ ^ 2 * ‖torusFreeGreen3D L z 0‖ ^ 2 = ‖r‖ ^ 2 by rw [← mul_pow, ← norm_mul, hG0]]
      rcases hχ with rfl | rfl <;> (push_cast; ring)
    · simp only [hd, ↓reduceIte, sub_zero, norm_mul, mul_pow, ← hmul_conj]; push_cast; ring
  unfold torusDFT
  simp_rw [hF_eq, mul_sub, Finset.sum_sub_distrib, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true, torusChar_zero_right, one_mul]; congr 1
  have hpull : ∑ x : Torus3D L, torusChar L (-ξ) x * ((t : ℂ) * ((‖startA χ a c t r‖ ^ 2 : ℝ) : ℂ) *
        (torusFreeGreen3D L z x * star (torusFreeGreen3D L z x))) =
      (t : ℂ) * ((‖startA χ a c t r‖ ^ 2 : ℝ) : ℂ) *
        torusDFT L (fun x => torusFreeGreen3D L z x * star (torusFreeGreen3D L z x)) ξ := by
    unfold torusDFT; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ => by ring
  have hDFT_star : ∀ η : Torus3D L, torusDFT L (fun x => star (torusFreeGreen3D L z x)) η = star (torusRes L z η) := fun η => by
    unfold torusDFT
    have h1 : ∑ x : Torus3D L, torusChar L (-η) x * star (torusFreeGreen3D L z x) =
        star (∑ x : Torus3D L, torusChar L η x * torusFreeGreen3D L z x) := by
      rw [star_sum]; refine Finset.sum_congr rfl fun x _ => by rw [star_mul', torusChar_neg_left]
    rw [h1, show (∑ x : Torus3D L, torusChar L η x * torusFreeGreen3D L z x) = torusDFT L (torusFreeGreen3D L z) (-η) by
      unfold torusDFT; simp only [neg_neg], torusDFT_freeGreen3D, torusRes, torusDisp_neg]; rfl
  rw [hpull, torusDFT_entrywise_mul]; simp_rw [torusDFT_freeGreen3D, hDFT_star]
  congr 1; unfold torusAvg; congr 1
  refine (Equiv.sum_comp (Equiv.neg (Torus3D L)) _).symm.trans (Finset.sum_congr rfl fun k _ => ?_)
  simp only [Equiv.neg_apply, torusRes, torusDisp_neg, sub_neg_eq_add, add_comm]

/-- `F̂(ξ)` is purely real and satisfies `‖F̂(ξ)‖ ≤ 1`. -/
theorem startF_DFT_im_eq_zero (L : ℕ) [NeZero L] (χ E a c t : ℝ) (r : ℂ) (ξ : Torus3D L) :
    (torusDFT L (startFKernel L χ E a c t r) ξ).im = 0 := by
  have hFeven : ∀ d : Torus3D L, startFKernel L χ E a c t r (-d) = startFKernel L χ E a c t r d := fun d => by
    unfold startFKernel startHKernel startWKernel
    by_cases hd : d = 0 <;> simp [hd, torusFreeGreen3D_neg]
  have hconj : star (torusDFT L (startFKernel L χ E a c t r) ξ) = torusDFT L (startFKernel L χ E a c t r) ξ := by
    unfold torusDFT; rw [star_sum]
    refine (Equiv.sum_comp (Equiv.neg (Torus3D L)) _).symm.trans (Finset.sum_congr rfl fun x _ => ?_)
    simp only [Equiv.neg_apply, star_mul', ← torusChar_neg_left, neg_neg, hFeven]
    have hch : torusChar L ξ (-x) = torusChar L (-ξ) x := by
      rw [torusChar_comm, torusChar_neg_left, torusChar_comm, torusChar_neg_left]
    have hst : star (startFKernel L χ E a c t r x) = startFKernel L χ E a c t r x := by
      unfold startFKernel; exact Complex.conj_ofReal _
    rw [hch, hst]
  have him := congrArg Complex.im hconj; simp only [Complex.star_def, Complex.conj_im] at him; linarith

theorem startF_DFT_norm_le_one (L : ℕ) [NeZero L] {χ E a c t : ℝ} {r : ℂ} (hχ : χ = 0 ∨ χ = 1) (ht0 : 0 < t)
    (hrim : 0 < r.im) (hA0 : startA χ a c t r ≠ 0) (hfix : startMapL L χ E a c t r = r) (ξ : Torus3D L) :
    ‖torusDFT L (startFKernel L χ E a c t r) ξ‖ ≤ 1 := by
  unfold torusDFT startFKernel; refine (norm_sum_le _ _).trans_eq ?_
  calc ∑ x : Torus3D L, ‖torusChar L (-ξ) x * ((‖startHKernel L χ E a c t r x‖ ^ 2 : ℝ) : ℂ)‖
      = ∑ x : Torus3D L, ‖startHKernel L χ E a c t r x‖ ^ 2 := Finset.sum_congr rfl fun x _ => by
        rw [norm_mul, norm_torusChar, one_mul, Complex.norm_of_nonneg (sq_nonneg _)]
    _ = 1 := start_F_sum_eq_one L hχ ht0 hrim hA0 hfix

/-- Exact Dirichlet symbol identity `1 - F̂(ξ) = (1/2) t |A|² ⟨|R(k) - R(k + ξ)|²⟩_L`. -/
theorem startF_one_sub_eq (L : ℕ) [NeZero L] {χ E a c t : ℝ} {r : ℂ} (hχ : χ = 0 ∨ χ = 1) (ht0 : 0 ≤ t)
    (hrim : 0 < r.im) (hA0 : startA χ a c t r ≠ 0) (hfix : startMapL L χ E a c t r = r) (ξ : Torus3D L) :
    1 - (torusDFT L (startFKernel L χ E a c t r) ξ).re =
      (1 / 2 : ℝ) * t * ‖startA χ a c t r‖ ^ 2 *
        (((L : ℝ) ^ 3)⁻¹ * ∑ k : Torus3D L, ‖torusRes L (startZ E a t r) k - torusRes L (startZ E a t r) (k + ξ)‖ ^ 2) := by
  set z : ℂ := startZ E a t r
  have hF := congrArg Complex.re (startF_DFT_eq L hχ ht0 hfix ξ)
  have havg_re : (torusAvg L (fun k => torusRes L z k * star (torusRes L z (k + ξ)))).re =
      ((L : ℝ) ^ 3)⁻¹ * ∑ k : Torus3D L, (torusRes L z k * star (torusRes L z (k + ξ))).re := by
    unfold torusAvg
    rw [show ((L : ℂ) ^ 3)⁻¹ = ((((L : ℝ) ^ 3)⁻¹ : ℝ) : ℂ) by push_cast; rfl, Complex.re_ofReal_mul, Complex.re_sum]
  rw [Complex.sub_re, Complex.ofReal_re, ← Complex.ofReal_mul, Complex.re_ofReal_mul, havg_re] at hF
  have hward := start_ward_norm_eq L hrim hA0 hfix
  have hshift : ∑ k : Torus3D L, ‖torusRes L z (k + ξ)‖ ^ 2 = ∑ k : Torus3D L, ‖torusRes L z k‖ ^ 2 :=
    Equiv.sum_comp (Equiv.addRight ξ) (fun k => ‖torusRes L z k‖ ^ 2)
  have hdiff : ∀ u v : ℂ, ‖u - v‖ ^ 2 = ‖u‖ ^ 2 + ‖v‖ ^ 2 - 2 * (u * star v).re := fun u v => by
    simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im]; ring
  have hsum_diff : ∑ k : Torus3D L, ‖torusRes L z k - torusRes L z (k + ξ)‖ ^ 2 =
      2 * ∑ k : Torus3D L, ‖torusRes L z k‖ ^ 2 - 2 * ∑ k : Torus3D L, (torusRes L z k * star (torusRes L z (k + ξ))).re := by
    simp_rw [hdiff, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hshift]; ring
  rw [hF, hsum_diff]; linarith

private lemma bessel1D_two_time_1D (s w η : ℝ) :
    (2 * Real.pi : ℂ)⁻¹ * ∫ θ in (-Real.pi)..Real.pi,
        Complex.exp (Complex.I * (2 * ((s * Real.cos θ - w * Real.cos (θ + η) : ℝ) : ℂ))) =
      bessel1D 0 (Real.sqrt ((s - w) ^ 2 + 4 * s * w * (Real.sin (η / 2)) ^ 2)) := by
  let A : ℝ := s - w * Real.cos η
  let B : ℝ := w * Real.sin η
  let ρ : ℝ := Real.sqrt ((s - w) ^ 2 + 4 * s * w * (Real.sin (η / 2)) ^ 2)
  have hAB : A ^ 2 + B ^ 2 = (s - w) ^ 2 + 4 * s * w * (Real.sin (η / 2)) ^ 2 := by
    have hcos2 : Real.cos η = 1 - 2 * (Real.sin (η / 2)) ^ 2 := by
      have h1 := Real.cos_two_mul (η / 2); rw [show 2 * (η / 2) = η by ring] at h1
      nlinarith [Real.sin_sq_add_cos_sq (η / 2)]
    have hsc := Real.cos_sq_add_sin_sq η
    simp only [A, B]
    calc (s - w * Real.cos η) ^ 2 + (w * Real.sin η) ^ 2
        = s ^ 2 - 2 * s * w * Real.cos η + w ^ 2 * (Real.cos η ^ 2 + Real.sin η ^ 2) := by ring
      _ = s ^ 2 - 2 * s * w * (1 - 2 * (Real.sin (η / 2)) ^ 2) + w ^ 2 * 1 := by rw [hsc, hcos2]
      _ = (s - w) ^ 2 + 4 * s * w * (Real.sin (η / 2)) ^ 2 := by ring
  have hρ2 : ρ ^ 2 = A ^ 2 + B ^ 2 := by
    rw [show ρ = Real.sqrt (A ^ 2 + B ^ 2) by simp only [ρ, hAB], Real.sq_sqrt (by positivity)]
  have hneg : bessel1D 0 ρ = (2 * Real.pi : ℂ)⁻¹ * ∫ θ in (-Real.pi)..Real.pi, Complex.exp (Complex.I * (2 * (ρ : ℂ) * (Real.cos θ : ℂ))) := by
    have h := bessel1D_neg_time 0 ρ; rw [zpow_zero, one_mul] at h
    rw [← h]; unfold bessel1D; congr 1
    exact intervalIntegral.integral_congr fun θ _ => by congr 2; push_cast; ring
  rw [hneg]; congr 1
  have hlin : ∀ θ : ℝ, s * Real.cos θ - w * Real.cos (θ + η) = A * Real.cos θ + B * Real.sin θ := fun θ => by
    simp only [A, B, Real.cos_add]; ring
  by_cases hρ0 : ρ = 0
  · have hA0 : A = 0 := by nlinarith [sq_nonneg A, sq_nonneg B, hρ2]
    have hB0 : B = 0 := by nlinarith [sq_nonneg A, sq_nonneg B, hρ2]
    refine intervalIntegral.integral_congr fun θ _ => by rw [hlin θ, hA0, hB0, hρ0]; simp
  · have hρpos : 0 < ρ := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hρ0)
    have hAr : |A / ρ| ≤ 1 := by
      rw [abs_div, abs_of_pos hρpos, div_le_one hρpos]
      have : A ^ 2 ≤ ρ ^ 2 := by nlinarith [sq_nonneg B, hρ2]
      nlinarith [sq_abs A, abs_nonneg A]
    let φ₀ : ℝ := Real.arccos (A / ρ)
    let φ : ℝ := if 0 ≤ B then φ₀ else -φ₀
    have hcosφ : Real.cos φ = A / ρ := by
      have hc0 : Real.cos φ₀ = A / ρ := Real.cos_arccos (abs_le.mp hAr).1 (abs_le.mp hAr).2
      simp only [φ]; split_ifs <;> [exact hc0; rw [Real.cos_neg, hc0]]
    have hsinφ : Real.sin φ = B / ρ := by
      have hs0 : Real.sin φ₀ = |B| / ρ := by
        rw [Real.sin_arccos, show 1 - (A / ρ) ^ 2 = (B / ρ) ^ 2 by field_simp [hρ0]; linarith [hρ2],
          Real.sqrt_sq_eq_abs, abs_div, abs_of_pos hρpos]
      simp only [φ]; split_ifs with hB
      · rw [hs0, abs_of_nonneg hB]
      · rw [Real.sin_neg, hs0, abs_of_neg (lt_of_not_ge hB), neg_div, neg_neg]
    have hrew : ∀ θ : ℝ, s * Real.cos θ - w * Real.cos (θ + η) = ρ * Real.cos (θ - φ) := fun θ => by
      rw [hlin θ, Real.cos_sub, mul_add]
      have hA : ρ * Real.cos φ = A := by rw [hcosφ, mul_div_cancel₀ _ hρ0]
      have hB : ρ * Real.sin φ = B := by rw [hsinφ, mul_div_cancel₀ _ hρ0]
      rw [← hA, ← hB]; ring
    have hper : Function.Periodic (fun θ : ℝ => Complex.exp (Complex.I * (2 * (ρ : ℂ) * (Real.cos θ : ℂ)))) (2 * Real.pi) := fun θ => by
      simp [Real.cos_add_two_pi]
    have hshift := intervalIntegral.integral_comp_sub_right (a := -Real.pi) (b := Real.pi)
      (fun θ : ℝ => Complex.exp (Complex.I * (2 * (ρ : ℂ) * (Real.cos θ : ℂ)))) φ
    have hper_eq := hper.intervalIntegral_add_eq (-Real.pi - φ) (-Real.pi)
    rw [show -Real.pi - φ + 2 * Real.pi = Real.pi - φ by ring, show -Real.pi + 2 * Real.pi = Real.pi by ring] at hper_eq
    calc ∫ θ in (-Real.pi)..Real.pi, Complex.exp (Complex.I * (2 * ((s * Real.cos θ - w * Real.cos (θ + η) : ℝ) : ℂ)))
        = ∫ θ in (-Real.pi)..Real.pi, Complex.exp (Complex.I * (2 * (ρ : ℂ) * (Real.cos (θ - φ) : ℂ))) :=
          intervalIntegral.integral_congr fun θ _ => by rw [hrew θ]; congr 2; push_cast; ring
      _ = ∫ θ in (-Real.pi - φ)..(Real.pi - φ), Complex.exp (Complex.I * (2 * (ρ : ℂ) * (Real.cos θ : ℂ))) := hshift
      _ = ∫ θ in (-Real.pi)..Real.pi, Complex.exp (Complex.I * (2 * (ρ : ℂ) * (Real.cos θ : ℂ))) := hper_eq

private lemma two_time_rho_lower_bounds {s w η : ℝ} (hs : 0 ≤ s) (hw : 0 ≤ w) (hη : |η| ≤ Real.pi) :
    |s - w| ≤ Real.sqrt ((s - w) ^ 2 + 4 * s * w * (Real.sin (η / 2)) ^ 2) ∧
    (|η| / Real.pi) * (s + w) ≤ Real.sqrt ((s - w) ^ 2 + 4 * s * w * (Real.sin (η / 2)) ^ 2) := by
  refine ⟨?_, ?_⟩
  · rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by nlinarith [mul_nonneg hs hw, sq_nonneg (Real.sin (η / 2))])
  · have hsin : |η| / Real.pi ≤ |Real.sin (η / 2)| := by
      have h1 := Real.mul_le_sin (show 0 ≤ |η| / 2 by positivity) (show |η| / 2 ≤ Real.pi / 2 by linarith)
      have habs : Real.sin (|η| / 2) = |Real.sin (η / 2)| := by
        rcases le_total 0 η with h | h
        · rw [abs_of_nonneg h, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [abs_of_nonneg h]))]
        · have hsn : 0 ≤ Real.sin (-η / 2) := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [abs_of_nonpos h])
          rw [neg_div, Real.sin_neg] at hsn
          rw [abs_of_nonpos h, neg_div, Real.sin_neg, abs_of_nonpos (by linarith)]
      rw [← habs]; linarith [show (2 / Real.pi) * (|η| / 2) = |η| / Real.pi by field_simp [ne_of_gt Real.pi_pos]]
    have hsq1 : (|η| / Real.pi) ^ 2 ≤ (Real.sin (η / 2)) ^ 2 := by
      nlinarith [sq_abs (Real.sin (η / 2)), div_nonneg (abs_nonneg η) (le_of_lt Real.pi_pos), abs_nonneg (Real.sin (η / 2))]
    have hle1 : (|η| / Real.pi) ^ 2 ≤ 1 := by
      have : |η| / Real.pi ≤ 1 := (div_le_one Real.pi_pos).mpr hη
      nlinarith [div_nonneg (abs_nonneg η) (le_of_lt Real.pi_pos)]
    have hquad : ((|η| / Real.pi) * (s + w)) ^ 2 ≤ (s - w) ^ 2 + 4 * s * w * (Real.sin (η / 2)) ^ 2 := by
      have hmid : (s - w) ^ 2 + 4 * s * w * (|η| / Real.pi) ^ 2 =
          (1 - (|η| / Real.pi) ^ 2) * (s - w) ^ 2 + ((|η| / Real.pi) * (s + w)) ^ 2 := by ring
      nlinarith [mul_nonneg hs hw, sq_nonneg (s - w)]
    rw [← Real.sqrt_sq (mul_nonneg (div_nonneg (abs_nonneg η) (le_of_lt Real.pi_pos)) (by linarith))]
    exact Real.sqrt_le_sqrt hquad

private lemma integral_Ioi_one_add_abs_sub_le {s : ℝ} (hs : 0 ≤ s) :
    IntegrableOn (fun w : ℝ => (1 + |s - w|) ^ (-(5 : ℝ) / 4)) (Set.Ioi 0) volume ∧
      ∫ w in Set.Ioi (0 : ℝ), (1 + |s - w|) ^ (-(5 : ℝ) / 4) ≤ 8 := by
  have hint_tail : IntegrableOn (fun w : ℝ => (1 + (w - s)) ^ (-(5 : ℝ) / 4)) (Set.Ioi s) volume ∧
      ∫ w in Set.Ioi s, (1 + (w - s)) ^ (-(5 : ℝ) / 4) = 4 := by
    let F : ℝ → ℝ := fun x => -4 * (1 + (x - s)) ^ (-(1 : ℝ) / 4)
    have hderiv : ∀ w ∈ Set.Ioi s, HasDerivAt F ((1 + (w - s)) ^ (-(5 : ℝ) / 4)) w := fun w hw => by
      have hpos : 0 < 1 + (w - s) := by linarith [Set.mem_Ioi.mp hw]
      have h1 : HasDerivAt (fun x : ℝ => 1 + (x - s)) 1 w := by simpa using ((hasDerivAt_id w).sub_const s).const_add 1
      have h2 := (h1.rpow_const (Or.inl (ne_of_gt hpos)) (p := -(1 : ℝ) / 4)).const_mul (-4 : ℝ)
      convert h2 using 1
      rw [show -(1 : ℝ) / 4 - 1 = -(5 : ℝ) / 4 by norm_num]; ring
    have hcont0 : ContinuousWithinAt F (Set.Ici s) s :=
      (((continuousAt_const.add (continuousAt_id.sub continuousAt_const)).rpow_const
        (Or.inl (by norm_num : (1 : ℝ) + (s - s) ≠ 0))).const_mul (-4 : ℝ)).continuousWithinAt
    have htend : Filter.Tendsto F Filter.atTop (nhds 0) := by
      have h1 : Filter.Tendsto (fun x : ℝ => 1 + (x - s)) Filter.atTop Filter.atTop :=
        Filter.tendsto_atTop_add_const_left _ 1 (Filter.tendsto_id.atTop_add tendsto_const_nhds)
      have h2 := (tendsto_rpow_neg_atTop (show (0 : ℝ) < 1 / 4 by norm_num)).comp h1
      simpa [F, show (-(1 : ℝ) / 4) = -((1 : ℝ) / 4) by ring] using h2.const_mul (-4 : ℝ)
    have hnn : ∀ w ∈ Set.Ioi s, 0 ≤ (1 + (w - s)) ^ (-(5 : ℝ) / 4) := fun w hw => Real.rpow_nonneg (by linarith [Set.mem_Ioi.mp hw]) _
    have hint := MeasureTheory.integrableOn_Ioi_deriv_of_nonneg hcont0 hderiv hnn htend
    have heq := MeasureTheory.integral_Ioi_of_hasDerivAt_of_nonneg hcont0 hderiv hnn htend
    refine ⟨hint, ?_⟩; rw [heq]; simp [F]
  have hint_tail' : IntegrableOn (fun w : ℝ => (1 + |s - w|) ^ (-(5 : ℝ) / 4)) (Set.Ioi s) volume ∧
      ∫ w in Set.Ioi s, (1 + |s - w|) ^ (-(5 : ℝ) / 4) = 4 := by
    have hcongr : Set.EqOn (fun w : ℝ => (1 + |s - w|) ^ (-(5 : ℝ) / 4)) (fun w : ℝ => (1 + (w - s)) ^ (-(5 : ℝ) / 4)) (Set.Ioi s) :=
      fun w hw => by dsimp only; rw [abs_of_neg (by linarith [Set.mem_Ioi.mp hw]), neg_sub]
    exact ⟨hint_tail.1.congr_fun hcongr.symm measurableSet_Ioi, (MeasureTheory.setIntegral_congr_fun measurableSet_Ioi hcongr).trans hint_tail.2⟩
  have hc_loc : Continuous (fun w : ℝ => (1 + |s - w|) ^ (-(5 : ℝ) / 4)) :=
    (continuous_const.add (continuous_const.sub continuous_id).abs).rpow_const fun w =>
      Or.inl (by change 1 + |s - w| ≠ 0; exact ne_of_gt (by linarith [abs_nonneg (s - w)]))
  have hint_loc : IntegrableOn (fun w : ℝ => (1 + |s - w|) ^ (-(5 : ℝ) / 4)) (Set.Ioc 0 s) volume :=
    (hc_loc.intervalIntegrable (μ := volume) 0 s).1
  have hunion : Set.Ioi (0 : ℝ) = Set.Ioc 0 s ∪ Set.Ioi s := by
    ext w; simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioc]
    exact ⟨fun hw => by rcases le_or_gt w s with h | h <;> [exact Or.inl ⟨hw, h⟩; exact Or.inr h],
      fun h => by rcases h with ⟨hw, _⟩ | hw <;> linarith⟩
  have hdisj : Disjoint (Set.Ioc (0 : ℝ) s) (Set.Ioi s) := Set.disjoint_left.mpr fun w h1 h2 => not_lt_of_ge h1.2 h2
  have hint_all : IntegrableOn (fun w : ℝ => (1 + |s - w|) ^ (-(5 : ℝ) / 4)) (Set.Ioi 0) volume := by
    rw [hunion]; exact hint_loc.union hint_tail'.1
  refine ⟨hint_all, ?_⟩
  rw [hunion, MeasureTheory.setIntegral_union hdisj measurableSet_Ioi hint_loc hint_tail'.1, hint_tail'.2]
  have hloc_le : ∫ w in Set.Ioc (0 : ℝ) s, (1 + |s - w|) ^ (-(5 : ℝ) / 4) ≤ 4 := by
    rw [← intervalIntegral.integral_of_le hs]
    have hcongr : ∫ w in (0 : ℝ)..s, (1 + |s - w|) ^ (-(5 : ℝ) / 4) = ∫ w in (0 : ℝ)..s, (1 + (s - w)) ^ (-(5 : ℝ) / 4) :=
      intervalIntegral.integral_congr fun w hw => by rw [Set.uIcc_of_le hs] at hw; rw [abs_of_nonneg (by linarith [hw.2])]
    rw [hcongr, intervalIntegral.integral_comp_sub_left (fun u => (1 + u) ^ (-(5 : ℝ) / 4)) s, sub_self, sub_zero]
    have hd : ∀ u ∈ Set.uIcc (0 : ℝ) s, HasDerivAt (fun x : ℝ => -4 * (1 + x) ^ (-(1 : ℝ) / 4)) ((1 + u) ^ (-(5 : ℝ) / 4)) u := fun u hu => by
      rw [Set.uIcc_of_le hs] at hu
      have hpos : 0 < 1 + u := by linarith [hu.1]
      have h1 : HasDerivAt (fun x : ℝ => 1 + x) 1 u := (hasDerivAt_id u).const_add 1
      have h2 := (h1.rpow_const (Or.inl (ne_of_gt hpos)) (p := -(1 : ℝ) / 4)).const_mul (-4 : ℝ)
      convert h2 using 1
      rw [show -(1 : ℝ) / 4 - 1 = -(5 : ℝ) / 4 by norm_num]; ring
    have hi : IntervalIntegrable (fun u : ℝ => (1 + u) ^ (-(5 : ℝ) / 4)) volume 0 s :=
      (ContinuousOn.rpow_const (continuousOn_const.add continuousOn_id) fun u hu => by
        rw [Set.uIcc_of_le hs] at hu; exact Or.inl (by change 1 + u ≠ 0; exact ne_of_gt (by linarith [hu.1]))).intervalIntegrable (μ := volume)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi]
    have hnn : 0 ≤ (1 + s) ^ (-(1 : ℝ) / 4) := Real.rpow_nonneg (by linarith) _
    norm_num; linarith
  linarith

private lemma integral_Ioi_exp_neg_mul_one_add_quarter_le {v A : ℝ} (hv : 0 < v) (hA : 0 < A) :
    IntegrableOn (fun s : ℝ => Real.exp (-v * s) * (1 + A * s) ^ (-(1 : ℝ) / 4)) (Set.Ioi 0) volume ∧
      ∫ s in Set.Ioi (0 : ℝ), Real.exp (-v * s) * (1 + A * s) ^ (-(1 : ℝ) / 4) ≤
        (7 / 3 : ℝ) * v⁻¹ * (v / A) ^ ((1 : ℝ) / 4) := by
  let s₀ : ℝ := v⁻¹
  have hs₀ : 0 < s₀ := inv_pos.mpr hv
  have hf_int : IntegrableOn (fun s : ℝ => Real.exp (-v * s) * (1 + A * s) ^ (-(1 : ℝ) / 4)) (Set.Ioi 0) volume := by
    refine (integrableOn_Ioi_exp_neg_mul hv).1.mono' ?_ ((ae_restrict_mem measurableSet_Ioi).mono fun s hs => ?_)
    · have hc : ContinuousOn (fun s : ℝ => Real.exp (-v * s) * (1 + A * s) ^ (-(1 : ℝ) / 4)) (Set.Ioi 0) :=
        (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
          ((continuousOn_const.add (continuousOn_const.mul continuousOn_id)).rpow_const fun s hs =>
            Or.inl (by change 1 + A * s ≠ 0; exact ne_of_gt (by linarith [mul_pos hA (Set.mem_Ioi.mp hs)])))
      exact hc.aestronglyMeasurable measurableSet_Ioi
    · have hs0 : 0 < s := Set.mem_Ioi.mp hs
      rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_nonneg _) (Real.rpow_nonneg (by nlinarith) _))]
      exact mul_le_of_le_one_right (Real.exp_nonneg _) (Real.rpow_le_one_of_one_le_of_nonpos (by nlinarith) (by norm_num))
  refine ⟨hf_int, ?_⟩
  have hunion : Set.Ioi (0 : ℝ) = Set.Ioc 0 s₀ ∪ Set.Ioi s₀ := by
    ext s; simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioc]
    exact ⟨fun hs => by rcases le_or_gt s s₀ with h | h <;> [exact Or.inl ⟨hs, h⟩; exact Or.inr h],
      fun h => by rcases h with ⟨hs, _⟩ | hs <;> linarith⟩
  have hdisj : Disjoint (Set.Ioc (0 : ℝ) s₀) (Set.Ioi s₀) := Set.disjoint_left.mpr fun s h1 h2 => not_lt_of_ge h1.2 h2
  have hf_loc : IntegrableOn (fun s : ℝ => Real.exp (-v * s) * (1 + A * s) ^ (-(1 : ℝ) / 4)) (Set.Ioc 0 s₀) volume :=
    hf_int.mono_set (by rw [hunion]; exact Set.subset_union_left)
  have hf_tail : IntegrableOn (fun s : ℝ => Real.exp (-v * s) * (1 + A * s) ^ (-(1 : ℝ) / 4)) (Set.Ioi s₀) volume :=
    hf_int.mono_set (by rw [hunion]; exact Set.subset_union_right)
  rw [hunion, MeasureTheory.setIntegral_union hdisj measurableSet_Ioi hf_loc hf_tail]
  have hloc_le : ∫ s in Set.Ioc (0 : ℝ) s₀, Real.exp (-v * s) * (1 + A * s) ^ (-(1 : ℝ) / 4) ≤
      (4 / 3 : ℝ) * v⁻¹ * (v / A) ^ ((1 : ℝ) / 4) := by
    have hgi : IntervalIntegrable (fun s : ℝ => A ^ (-(1 : ℝ) / 4) * s ^ (-(1 : ℝ) / 4)) volume 0 s₀ :=
      (intervalIntegral.intervalIntegrable_rpow' (by norm_num : -(1 : ℝ) < -(1 : ℝ) / 4)).const_mul _
    have hdom : ∀ s ∈ Set.Ioc (0 : ℝ) s₀, Real.exp (-v * s) * (1 + A * s) ^ (-(1 : ℝ) / 4) ≤ A ^ (-(1 : ℝ) / 4) * s ^ (-(1 : ℝ) / 4) := fun s hs => by
      have hexp : Real.exp (-v * s) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [hs.1])
      have hpow : (1 + A * s) ^ (-(1 : ℝ) / 4) ≤ (A * s) ^ (-(1 : ℝ) / 4) :=
        Real.rpow_le_rpow_of_nonpos (mul_pos hA hs.1) (by linarith) (by norm_num)
      rw [Real.mul_rpow (le_of_lt hA) (le_of_lt hs.1)] at hpow
      exact (mul_le_of_le_one_left (Real.rpow_nonneg (by linarith [mul_pos hA hs.1]) _) hexp).trans hpow
    have hle1 : ∫ s in Set.Ioc (0 : ℝ) s₀, Real.exp (-v * s) * (1 + A * s) ^ (-(1 : ℝ) / 4) ≤
        ∫ s in Set.Ioc (0 : ℝ) s₀, A ^ (-(1 : ℝ) / 4) * s ^ (-(1 : ℝ) / 4) :=
      MeasureTheory.setIntegral_mono_on hf_loc hgi.1 measurableSet_Ioc hdom
    have hval : ∫ s in Set.Ioc (0 : ℝ) s₀, A ^ (-(1 : ℝ) / 4) * s ^ (-(1 : ℝ) / 4) =
        (4 / 3 : ℝ) * v⁻¹ * (v / A) ^ ((1 : ℝ) / 4) := by
      rw [← intervalIntegral.integral_of_le (le_of_lt hs₀), intervalIntegral.integral_const_mul,
        integral_rpow (Or.inl (by norm_num : -(1 : ℝ) < -(1 : ℝ) / 4))]
      have h34 : (-(1 : ℝ) / 4) + 1 = 3 / 4 := by norm_num
      rw [h34, Real.zero_rpow (by norm_num), sub_zero]
      have hrew : A ^ (-(1 : ℝ) / 4) * (s₀ ^ ((3 : ℝ) / 4) / (3 / 4 : ℝ)) = (4 / 3 : ℝ) * v⁻¹ * (v / A) ^ ((1 : ℝ) / 4) := by
        rw [show s₀ ^ ((3 : ℝ) / 4) / (3 / 4 : ℝ) = (4 / 3 : ℝ) * s₀ ^ ((3 : ℝ) / 4) by ring,
          Real.div_rpow (le_of_lt hv) (le_of_lt hA),
          show s₀ = v⁻¹ by rfl, Real.inv_rpow (le_of_lt hv), show -(1 : ℝ) / 4 = -((1 : ℝ) / 4) by ring, Real.rpow_neg (le_of_lt hA)]
        have hv1 : v⁻¹ * v ^ ((1 : ℝ) / 4) = (v ^ ((3 : ℝ) / 4))⁻¹ := by
          have h1 : v ^ ((3 : ℝ) / 4) * v ^ ((1 : ℝ) / 4) = v := by rw [← Real.rpow_add hv]; norm_num
          field_simp [ne_of_gt hv, ne_of_gt (Real.rpow_pos_of_pos hv ((3 : ℝ) / 4))]; linarith
        have : (A ^ ((1 : ℝ) / 4))⁻¹ * ((4 / 3 : ℝ) * (v ^ ((3 : ℝ) / 4))⁻¹) = (4 / 3 : ℝ) * (v⁻¹ * v ^ ((1 : ℝ) / 4)) / A ^ ((1 : ℝ) / 4) := by
          rw [hv1]; ring
        exact this.trans (by ring)
      exact hrew
    exact hle1.trans_eq hval
  have htail_le : ∫ s in Set.Ioi s₀, Real.exp (-v * s) * (1 + A * s) ^ (-(1 : ℝ) / 4) ≤
      v⁻¹ * (v / A) ^ ((1 : ℝ) / 4) := by
    obtain ⟨hexp_i, hexp_val⟩ := integrableOn_Ioi_exp_neg_mul_from hv (a := s₀)
    have hdom : ∀ s ∈ Set.Ioi s₀, Real.exp (-v * s) * (1 + A * s) ^ (-(1 : ℝ) / 4) ≤
        (v / A) ^ ((1 : ℝ) / 4) * Real.exp (-v * s) := fun s hs => by
      have h1 : (1 + A * s) ^ (-(1 : ℝ) / 4) ≤ (A * s₀) ^ (-(1 : ℝ) / 4) :=
        Real.rpow_le_rpow_of_nonpos (mul_pos hA hs₀) (by nlinarith [Set.mem_Ioi.mp hs]) (by norm_num)
      have h2 : (A * s₀) ^ (-(1 : ℝ) / 4) = (v / A) ^ ((1 : ℝ) / 4) := by
        rw [show A * s₀ = (v / A)⁻¹ by simp only [s₀]; field_simp [ne_of_gt hv, ne_of_gt hA],
          Real.inv_rpow (by positivity), show -(1 : ℝ) / 4 = -((1 : ℝ) / 4) by ring, Real.rpow_neg (by positivity), inv_inv]
      rw [h2] at h1
      exact (mul_le_mul_of_nonneg_left h1 (Real.exp_nonneg _)).trans_eq (mul_comm _ _)
    have hle := MeasureTheory.setIntegral_mono_on hf_tail (hexp_i.const_mul _) measurableSet_Ioi hdom
    rw [MeasureTheory.integral_const_mul, hexp_val] at hle
    have hexp1 : Real.exp (-v * s₀) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [hs₀])
    calc _ ≤ (v / A) ^ ((1 : ℝ) / 4) * (v⁻¹ * 1) :=
          hle.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexp1 (inv_nonneg.mpr (le_of_lt hv))) (Real.rpow_nonneg (by positivity) _))
      _ = v⁻¹ * (v / A) ^ ((1 : ℝ) / 4) := by ring
  linarith

private lemma contAvg3D_res_mul_conj_shift_eq {z : ℂ} (hz : 0 < z.im) (η : Fin 3 → ℝ) :
    contAvg3D (fun k => ((disp3D k : ℂ) - z)⁻¹ * star ((disp3D (fun j => k j + η j) : ℂ) - z)⁻¹) =
      ∫ s in Set.Ioi (0 : ℝ), ∫ w in Set.Ioi (0 : ℝ),
        Complex.exp (Complex.I * ((s - w : ℝ) : ℂ) * (z.re : ℂ) - (((s + w) * z.im : ℝ) : ℂ)) *
          ∏ j : Fin 3, bessel1D 0 (Real.sqrt ((s - w) ^ 2 + 4 * s * w * (Real.sin (η j / 2)) ^ 2)) := by
  let g : (Fin 3 → ℝ) → ℂ := fun k => star ((disp3D (fun j => k j + η j) : ℂ) - z)⁻¹
  have hg_cont : Continuous (fun p : ℝ × ℝ × ℝ => g ![p.1, p.2.1, p.2.2]) := by
    have hden : Continuous (fun p : ℝ × ℝ × ℝ => (disp3D (fun j => ![p.1, p.2.1, p.2.2] j + η j) : ℂ) - z) := by
      have heq : (fun p : ℝ × ℝ × ℝ => (disp3D (fun j => ![p.1, p.2.1, p.2.2] j + η j) : ℂ) - z) =
          fun p => ((-2 * (Real.cos (p.1 + η 0) + Real.cos (p.2.1 + η 1) + Real.cos (p.2.2 + η 2)) : ℝ) : ℂ) - z :=
        funext fun p => by simp [disp3D, Fin.sum_univ_three]
      rw [heq]; fun_prop
    exact Complex.continuous_conj.comp (hden.inv₀ fun p h0 => by have := congrArg Complex.im h0; simp at this; linarith)
  have hg_bd : ∀ k : Fin 3 → ℝ, ‖g k‖ ≤ z.im⁻¹ := fun k => by
    simp only [g, norm_star, norm_inv]
    exact inv_anti₀ hz (norm_disp3D_sub_ge_im (fun j => k j + η j) hz)
  -- Step 1: replace `((disp3D k : ℂ) - z)⁻¹` by its Laplace integral and swap with `contAvg3D`.
  let F1 : ℝ → ℝ → ℝ → ℝ → ℂ := fun s k₀ k₁ k₂ =>
    Complex.exp (Complex.I * (s : ℂ) * (z - (disp3D ![k₀, k₁, k₂] : ℂ))) * g ![k₀, k₁, k₂]
  have hF1_cont : Continuous (fun p : ℝ × ℝ × ℝ × ℝ => F1 p.1 p.2.1 p.2.2.1 p.2.2.2) := by
    have h1 : Continuous (fun p : ℝ × ℝ × ℝ × ℝ => Complex.exp (Complex.I * (p.1 : ℂ) * (z - (disp3D ![p.2.1, p.2.2.1, p.2.2.2] : ℂ)))) := by
      simp only [disp3D_vec3]; fun_prop
    exact h1.mul (hg_cont.comp continuous_snd)
  have hF1_bd : ∀ s ∈ Set.Ioi (0 : ℝ), ∀ k₀ k₁ k₂ : ℝ, ‖F1 s k₀ k₁ k₂‖ ≤ z.im⁻¹ * Real.exp (-z.im * s) := fun s _ k₀ k₁ k₂ => by
    simp only [F1, norm_mul, norm_exp_I_mul_s_mul_z, Complex.sub_im, Complex.ofReal_im, sub_zero]
    exact (mul_le_mul_of_nonneg_left (hg_bd _) (Real.exp_nonneg _)).trans_eq (mul_comm _ _)
  have hstep1 : contAvg3D (fun k => ((disp3D k : ℂ) - z)⁻¹ * g k) =
      Complex.I * ∫ s in Set.Ioi (0 : ℝ), contAvg3D (fun k => Complex.exp (Complex.I * (s : ℂ) * (z - (disp3D k : ℂ))) * g k) := by
    have hpt : ∀ k₀ k₁ k₂ : ℝ, ((disp3D ![k₀, k₁, k₂] : ℂ) - z)⁻¹ * g ![k₀, k₁, k₂] =
        Complex.I * ∫ s in Set.Ioi (0 : ℝ), F1 s k₀ k₁ k₂ := fun k₀ k₁ k₂ => by
      have hlap := (integral_Ioi_exp_I_mul_of_im_pos (w := z - (disp3D ![k₀, k₁, k₂] : ℂ)) (by simpa using hz)).2
      rw [show -(z - (disp3D ![k₀, k₁, k₂] : ℂ)) = (disp3D ![k₀, k₁, k₂] : ℂ) - z by ring] at hlap
      rw [← hlap, mul_assoc, ← MeasureTheory.integral_mul_const]
    unfold contAvg3D
    simp_rw [hpt, intervalIntegral.integral_const_mul]
    rw [← mul_assoc, mul_comm (((2 * Real.pi : ℂ)⁻¹) ^ 3) Complex.I, mul_assoc]; congr 1
    rw [← integral_Ioi_triple_swap hF1_cont ((integrableOn_Ioi_exp_neg_mul hz).1.const_mul _) hF1_bd, MeasureTheory.integral_const_mul]
  -- Step 2: for each fixed `s > 0`, replace `g k` by its conjugate Laplace integral and swap with `contAvg3D`.
  have hstep2 : ∀ s : ℝ, contAvg3D (fun k => Complex.exp (Complex.I * (s : ℂ) * (z - (disp3D k : ℂ))) * g k) =
      (-Complex.I) * ∫ w in Set.Ioi (0 : ℝ),
        Complex.exp (Complex.I * ((s - w : ℝ) : ℂ) * (z.re : ℂ) - (((s + w) * z.im : ℝ) : ℂ)) *
          ∏ j : Fin 3, bessel1D 0 (Real.sqrt ((s - w) ^ 2 + 4 * s * w * (Real.sin (η j / 2)) ^ 2)) := fun s => by
    let F2 : ℝ → ℝ → ℝ → ℝ → ℂ := fun w k₀ k₁ k₂ =>
      Complex.exp (Complex.I * (s : ℂ) * (z - (disp3D ![k₀, k₁, k₂] : ℂ))) *
        Complex.exp (-Complex.I * (w : ℂ) * (star z - (disp3D (fun j => ![k₀, k₁, k₂] j + η j) : ℂ)))
    have hF2_cont : Continuous (fun p : ℝ × ℝ × ℝ × ℝ => F2 p.1 p.2.1 p.2.2.1 p.2.2.2) := by
      have heq : (fun p : ℝ × ℝ × ℝ × ℝ => F2 p.1 p.2.1 p.2.2.1 p.2.2.2) = fun p =>
          Complex.exp (Complex.I * (s : ℂ) * (z - ((-2 * (Real.cos p.2.1 + Real.cos p.2.2.1 + Real.cos p.2.2.2) : ℝ) : ℂ))) *
          Complex.exp (-Complex.I * (p.1 : ℂ) * (star z - ((-2 * (Real.cos (p.2.1 + η 0) + Real.cos (p.2.2.1 + η 1) + Real.cos (p.2.2.2 + η 2)) : ℝ) : ℂ))) :=
        funext fun p => by simp only [F2, disp3D, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, vec3_two]
      rw [heq]; fun_prop
    have hF2_bd : ∀ w ∈ Set.Ioi (0 : ℝ), ∀ k₀ k₁ k₂ : ℝ, ‖F2 w k₀ k₁ k₂‖ ≤ Real.exp (-z.im * s) * Real.exp (-z.im * w) := fun w _ k₀ k₁ k₂ => by
      refine le_of_eq ?_
      have hn1 : ‖Complex.exp (Complex.I * (s : ℂ) * (z - (disp3D ![k₀, k₁, k₂] : ℂ)))‖ = Real.exp (-z.im * s) := by
        rw [norm_exp_I_mul_s_mul_z]; simp
      have hn2 : ‖Complex.exp (-Complex.I * (w : ℂ) * (star z - (disp3D (fun j => ![k₀, k₁, k₂] j + η j) : ℂ)))‖ = Real.exp (-z.im * w) := by
        rw [show -Complex.I * (w : ℂ) * (star z - (disp3D (fun j => ![k₀, k₁, k₂] j + η j) : ℂ)) =
          (starRingEnd ℂ) (Complex.I * (w : ℂ) * (z - (disp3D (fun j => ![k₀, k₁, k₂] j + η j) : ℂ))) by simp,
          Complex.exp_conj, Complex.norm_conj, norm_exp_I_mul_s_mul_z]; simp
      simp only [F2, norm_mul, hn1, hn2]
    have hglap : ∀ k : Fin 3 → ℝ, g k = (-Complex.I) * ∫ w in Set.Ioi (0 : ℝ),
        Complex.exp (-Complex.I * (w : ℂ) * (star z - (disp3D (fun j => k j + η j) : ℂ))) := fun k => by
      have hlap := congrArg (starRingEnd ℂ) (integral_Ioi_exp_I_mul_of_im_pos (w := z - (disp3D (fun j => k j + η j) : ℂ)) (by simpa using hz)).2
      rw [show -(z - (disp3D (fun j => k j + η j) : ℂ)) = (disp3D (fun j => k j + η j) : ℂ) - z by ring,
        map_mul, Complex.conj_I] at hlap
      have hcomm := (Complex.conjCLE.toContinuousLinearMap.integral_comp_comm
        (integral_Ioi_exp_I_mul_of_im_pos (w := z - (disp3D (fun j => k j + η j) : ℂ)) (by simpa using hz)).1).symm
      change (starRingEnd ℂ) (∫ w in Set.Ioi (0 : ℝ), _) = ∫ w in Set.Ioi (0 : ℝ), (starRingEnd ℂ) _ at hcomm
      rw [hcomm] at hlap
      unfold g; rw [Complex.star_def, ← hlap]; congr 1
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun w _ => ?_
      rw [← Complex.exp_conj]; congr 1; simp
    have hpt2 : ∀ k₀ k₁ k₂ : ℝ, Complex.exp (Complex.I * (s : ℂ) * (z - (disp3D ![k₀, k₁, k₂] : ℂ))) * g ![k₀, k₁, k₂] =
        (-Complex.I) * ∫ w in Set.Ioi (0 : ℝ), F2 w k₀ k₁ k₂ := fun k₀ k₁ k₂ => by
      rw [hglap ![k₀, k₁, k₂], ← mul_assoc, mul_comm _ (-Complex.I), mul_assoc, ← MeasureTheory.integral_const_mul]
    unfold contAvg3D
    simp_rw [hpt2, intervalIntegral.integral_const_mul]
    rw [← mul_assoc, mul_comm (((2 * Real.pi : ℂ)⁻¹) ^ 3) (-Complex.I), mul_assoc]; congr 1
    rw [← integral_Ioi_triple_swap hF2_cont ((integrableOn_Ioi_exp_neg_mul hz).1.const_mul _) hF2_bd, ← MeasureTheory.integral_const_mul]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun w _ => ?_
    have hfac : ∀ k₀ k₁ k₂ : ℝ, F2 w k₀ k₁ k₂ =
        Complex.exp (Complex.I * ((s - w : ℝ) : ℂ) * (z.re : ℂ) - (((s + w) * z.im : ℝ) : ℂ)) *
        (Complex.exp (Complex.I * (2 * ((s * Real.cos k₀ - w * Real.cos (k₀ + η 0) : ℝ) : ℂ))) *
         (Complex.exp (Complex.I * (2 * ((s * Real.cos k₁ - w * Real.cos (k₁ + η 1) : ℝ) : ℂ))) *
          Complex.exp (Complex.I * (2 * ((s * Real.cos k₂ - w * Real.cos (k₂ + η 2) : ℝ) : ℂ))))) := fun k₀ k₁ k₂ => by
      simp only [F2, disp3D, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, vec3_two]
      rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]; congr 1
      apply Complex.ext <;> simp <;> ring
    simp_rw [hfac, intervalIntegral.integral_const_mul, intervalIntegral.integral_mul_const]
    rw [Fin.prod_univ_three, ← bessel1D_two_time_1D s w (η 0), ← bessel1D_two_time_1D s w (η 1), ← bessel1D_two_time_1D s w (η 2)]; ring
  rw [hstep1]; simp_rw [hstep2, MeasureTheory.integral_const_mul]
  rw [← mul_assoc, mul_neg, Complex.I_mul_I, neg_neg, one_mul]

private lemma contAvg3D_res_mul_conj_shift_bound {C₀ : ℝ} (hC0 : 0 ≤ C₀)
    (hb0 : ∀ s : ℝ, 0 ≤ s → ‖bessel1D 0 s‖ ≤ C₀ * (1 + s) ^ (-(1 : ℝ) / 2))
    {z : ℂ} (hz : 0 < z.im) {η : Fin 3 → ℝ} (hη : ∀ j : Fin 3, |η j| ≤ Real.pi)
    {M : ℝ} (hMpos : 0 < M) (hM : ∃ j : Fin 3, M ≤ |η j|) :
    ‖contAvg3D (fun k => ((disp3D k : ℂ) - z)⁻¹ * star ((disp3D (fun j => k j + η j) : ℂ) - z)⁻¹)‖ ≤
      20 * C₀ ^ 3 * z.im⁻¹ * (z.im / (M / Real.pi)) ^ ((1 : ℝ) / 4) := by
  rw [contAvg3D_res_mul_conj_shift_eq hz η]
  obtain ⟨j₀, hj₀⟩ := hM
  let A : ℝ := M / Real.pi
  have hApos : 0 < A := div_pos hMpos Real.pi_pos
  have hinner_pt : ∀ s > (0 : ℝ), ∀ w > (0 : ℝ),
      ‖Complex.exp (Complex.I * ((s - w : ℝ) : ℂ) * (z.re : ℂ) - (((s + w) * z.im : ℝ) : ℂ)) *
          ∏ j : Fin 3, bessel1D 0 (Real.sqrt ((s - w) ^ 2 + 4 * s * w * (Real.sin (η j / 2)) ^ 2))‖ ≤
        (C₀ ^ 3 * (Real.exp (-z.im * s) * (1 + A * s) ^ (-(1 : ℝ) / 4))) * (1 + |s - w|) ^ (-(5 : ℝ) / 4) := fun s hs w hw => by
    rw [norm_mul, norm_prod, Complex.norm_exp]
    have hre : (Complex.I * ((s - w : ℝ) : ℂ) * (z.re : ℂ) - (((s + w) * z.im : ℝ) : ℂ)).re = -(s + w) * z.im := by
      simp [Complex.mul_re]; ring
    rw [hre]
    have hexp_le : Real.exp (-(s + w) * z.im) ≤ Real.exp (-z.im * s) := Real.exp_le_exp.mpr (by nlinarith)
    have hprod_le : ∏ j : Fin 3, ‖bessel1D 0 (Real.sqrt ((s - w) ^ 2 + 4 * s * w * (Real.sin (η j / 2)) ^ 2))‖ ≤
        C₀ ^ 3 * (1 + A * s) ^ (-(1 : ℝ) / 4) * (1 + |s - w|) ^ (-(5 : ℝ) / 4) := by
      have hfac : ∀ j : Fin 3, ‖bessel1D 0 (Real.sqrt ((s - w) ^ 2 + 4 * s * w * (Real.sin (η j / 2)) ^ 2))‖ ≤
          C₀ * (1 + |s - w|) ^ (-(1 : ℝ) / 2) := fun j =>
        (hb0 _ (Real.sqrt_nonneg _)).trans (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_nonpos (by linarith [abs_nonneg (s - w)])
            (by linarith [(two_time_rho_lower_bounds (le_of_lt hs) (le_of_lt hw) (hη j)).1]) (by norm_num)) hC0)
      have hfac0 : ‖bessel1D 0 (Real.sqrt ((s - w) ^ 2 + 4 * s * w * (Real.sin (η j₀ / 2)) ^ 2))‖ ≤
          C₀ * (1 + |s - w|) ^ (-(1 : ℝ) / 4) * (1 + A * s) ^ (-(1 : ℝ) / 4) := by
        set ρ₀ := Real.sqrt ((s - w) ^ 2 + 4 * s * w * (Real.sin (η j₀ / 2)) ^ 2)
        have hρ_pos : 0 < 1 + ρ₀ := by linarith [Real.sqrt_nonneg ((s - w) ^ 2 + 4 * s * w * (Real.sin (η j₀ / 2)) ^ 2)]
        have hsplit : (1 + ρ₀) ^ (-(1 : ℝ) / 2) = (1 + ρ₀) ^ (-(1 : ℝ) / 4) * (1 + ρ₀) ^ (-(1 : ℝ) / 4) := by
          rw [← Real.rpow_add hρ_pos]; congr 1; norm_num
        have hb := two_time_rho_lower_bounds (le_of_lt hs) (le_of_lt hw) (hη j₀)
        have h1 : (1 + ρ₀) ^ (-(1 : ℝ) / 4) ≤ (1 + |s - w|) ^ (-(1 : ℝ) / 4) :=
          Real.rpow_le_rpow_of_nonpos (by linarith [abs_nonneg (s - w)]) (by linarith [hb.1]) (by norm_num)
        have hAs : A * s ≤ (|η j₀| / Real.pi) * (s + w) := by
          have : A ≤ |η j₀| / Real.pi := div_le_div_of_nonneg_right hj₀ (le_of_lt Real.pi_pos)
          nlinarith [div_nonneg (abs_nonneg (η j₀)) (le_of_lt Real.pi_pos)]
        have h2 : (1 + ρ₀) ^ (-(1 : ℝ) / 4) ≤ (1 + A * s) ^ (-(1 : ℝ) / 4) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith [hb.2]) (by norm_num)
        calc ‖bessel1D 0 ρ₀‖ ≤ C₀ * (1 + ρ₀) ^ (-(1 : ℝ) / 2) := hb0 ρ₀ (Real.sqrt_nonneg _)
          _ = C₀ * ((1 + ρ₀) ^ (-(1 : ℝ) / 4) * (1 + ρ₀) ^ (-(1 : ℝ) / 4)) := by rw [hsplit]
          _ ≤ C₀ * ((1 + |s - w|) ^ (-(1 : ℝ) / 4) * (1 + A * s) ^ (-(1 : ℝ) / 4)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul h1 h2 (Real.rpow_nonneg (le_of_lt hρ_pos) _) (Real.rpow_nonneg (by linarith [abs_nonneg (s - w)]) _)) hC0
          _ = _ := by ring
      have hpow54 : (1 + |s - w|) ^ (-(1 : ℝ) / 2) * (1 + |s - w|) ^ (-(1 : ℝ) / 2) * (1 + |s - w|) ^ (-(1 : ℝ) / 4) =
          (1 + |s - w|) ^ (-(5 : ℝ) / 4) := by
        have hp : 0 < 1 + |s - w| := by linarith [abs_nonneg (s - w)]
        rw [← Real.rpow_add hp, ← Real.rpow_add hp]; congr 1; norm_num
      rw [Fin.prod_univ_three]
      fin_cases j₀
      · calc _ ≤ (C₀ * (1 + |s - w|) ^ (-(1 : ℝ) / 4) * (1 + A * s) ^ (-(1 : ℝ) / 4)) *
              ((C₀ * (1 + |s - w|) ^ (-(1 : ℝ) / 2)) * (C₀ * (1 + |s - w|) ^ (-(1 : ℝ) / 2))) := by
                rw [mul_assoc]; exact mul_le_mul hfac0 (mul_le_mul (hfac 1) (hfac 2) (norm_nonneg _) (by positivity)) (by positivity) (by positivity)
          _ = C₀ ^ 3 * (1 + A * s) ^ (-(1 : ℝ) / 4) * ((1 + |s - w|) ^ (-(1 : ℝ) / 2) * (1 + |s - w|) ^ (-(1 : ℝ) / 2) * (1 + |s - w|) ^ (-(1 : ℝ) / 4)) := by ring
          _ = _ := by rw [hpow54]
      · calc _ ≤ (C₀ * (1 + |s - w|) ^ (-(1 : ℝ) / 2)) *
              ((C₀ * (1 + |s - w|) ^ (-(1 : ℝ) / 4) * (1 + A * s) ^ (-(1 : ℝ) / 4)) * (C₀ * (1 + |s - w|) ^ (-(1 : ℝ) / 2))) := by
                rw [mul_assoc]; exact mul_le_mul (hfac 0) (mul_le_mul hfac0 (hfac 2) (norm_nonneg _) (by positivity)) (by positivity) (by positivity)
          _ = C₀ ^ 3 * (1 + A * s) ^ (-(1 : ℝ) / 4) * ((1 + |s - w|) ^ (-(1 : ℝ) / 2) * (1 + |s - w|) ^ (-(1 : ℝ) / 2) * (1 + |s - w|) ^ (-(1 : ℝ) / 4)) := by ring
          _ = _ := by rw [hpow54]
      · calc _ ≤ (C₀ * (1 + |s - w|) ^ (-(1 : ℝ) / 2)) *
              ((C₀ * (1 + |s - w|) ^ (-(1 : ℝ) / 2)) * (C₀ * (1 + |s - w|) ^ (-(1 : ℝ) / 4) * (1 + A * s) ^ (-(1 : ℝ) / 4))) := by
                rw [mul_assoc]; exact mul_le_mul (hfac 0) (mul_le_mul (hfac 1) hfac0 (norm_nonneg _) (by positivity)) (by positivity) (by positivity)
          _ = C₀ ^ 3 * (1 + A * s) ^ (-(1 : ℝ) / 4) * ((1 + |s - w|) ^ (-(1 : ℝ) / 2) * (1 + |s - w|) ^ (-(1 : ℝ) / 2) * (1 + |s - w|) ^ (-(1 : ℝ) / 4)) := by ring
          _ = _ := by rw [hpow54]
    calc _ ≤ Real.exp (-z.im * s) * (C₀ ^ 3 * (1 + A * s) ^ (-(1 : ℝ) / 4) * (1 + |s - w|) ^ (-(5 : ℝ) / 4)) :=
          mul_le_mul hexp_le hprod_le (Finset.prod_nonneg fun _ _ => norm_nonneg _) (Real.exp_nonneg _)
      _ = _ := by ring
  have hinner_norm : ∀ s ∈ Set.Ioi (0 : ℝ),
      ‖∫ w in Set.Ioi (0 : ℝ), Complex.exp (Complex.I * ((s - w : ℝ) : ℂ) * (z.re : ℂ) - (((s + w) * z.im : ℝ) : ℂ)) *
          ∏ j : Fin 3, bessel1D 0 (Real.sqrt ((s - w) ^ 2 + 4 * s * w * (Real.sin (η j / 2)) ^ 2))‖ ≤
        8 * C₀ ^ 3 * (Real.exp (-z.im * s) * (1 + A * s) ^ (-(1 : ℝ) / 4)) := fun s hs => by
    have hs0 : 0 < s := Set.mem_Ioi.mp hs
    obtain ⟨hi_abs, hv_abs⟩ := integral_Ioi_one_add_abs_sub_le (le_of_lt hs0)
    have hcont_w : Continuous (fun w : ℝ => Complex.exp (Complex.I * ((s - w : ℝ) : ℂ) * (z.re : ℂ) - (((s + w) * z.im : ℝ) : ℂ)) *
        ∏ j : Fin 3, bessel1D 0 (Real.sqrt ((s - w) ^ 2 + 4 * s * w * (Real.sin (η j / 2)) ^ 2))) := by
      refine Continuous.mul (by fun_prop) (continuous_finsetProd _ fun j _ => (bessel1D_continuous 0).comp (by fun_prop))
    have hi_w : IntegrableOn (fun w : ℝ => Complex.exp (Complex.I * ((s - w : ℝ) : ℂ) * (z.re : ℂ) - (((s + w) * z.im : ℝ) : ℂ)) *
        ∏ j : Fin 3, bessel1D 0 (Real.sqrt ((s - w) ^ 2 + 4 * s * w * (Real.sin (η j / 2)) ^ 2))) (Set.Ioi 0) volume :=
      (hi_abs.const_mul _).mono' hcont_w.aestronglyMeasurable ((ae_restrict_mem measurableSet_Ioi).mono fun w hw => hinner_pt s hs0 w hw)
    calc _ ≤ ∫ w in Set.Ioi (0 : ℝ), ‖Complex.exp (Complex.I * ((s - w : ℝ) : ℂ) * (z.re : ℂ) - (((s + w) * z.im : ℝ) : ℂ)) *
              ∏ j : Fin 3, bessel1D 0 (Real.sqrt ((s - w) ^ 2 + 4 * s * w * (Real.sin (η j / 2)) ^ 2))‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ w in Set.Ioi (0 : ℝ), (C₀ ^ 3 * (Real.exp (-z.im * s) * (1 + A * s) ^ (-(1 : ℝ) / 4))) * (1 + |s - w|) ^ (-(5 : ℝ) / 4) :=
            MeasureTheory.setIntegral_mono_on hi_w.norm (hi_abs.const_mul _) measurableSet_Ioi fun w hw => hinner_pt s hs0 w hw
      _ = (C₀ ^ 3 * (Real.exp (-z.im * s) * (1 + A * s) ^ (-(1 : ℝ) / 4))) * ∫ w in Set.Ioi (0 : ℝ), (1 + |s - w|) ^ (-(5 : ℝ) / 4) :=
            MeasureTheory.integral_const_mul _ _
      _ ≤ (C₀ ^ 3 * (Real.exp (-z.im * s) * (1 + A * s) ^ (-(1 : ℝ) / 4))) * 8 :=
            mul_le_mul_of_nonneg_left hv_abs (by positivity)
      _ = _ := by ring
  obtain ⟨hi_out, hv_out⟩ := integral_Ioi_exp_neg_mul_one_add_quarter_le hz hApos
  have hmeas_out : AEStronglyMeasurable (fun s : ℝ => ∫ w in Set.Ioi (0 : ℝ),
      Complex.exp (Complex.I * ((s - w : ℝ) : ℂ) * (z.re : ℂ) - (((s + w) * z.im : ℝ) : ℂ)) *
        ∏ j : Fin 3, bessel1D 0 (Real.sqrt ((s - w) ^ 2 + 4 * s * w * (Real.sin (η j / 2)) ^ 2))) (volume.restrict (Set.Ioi 0)) := by
    have hc2 : Continuous (fun p : ℝ × ℝ => Complex.exp (Complex.I * ((p.1 - p.2 : ℝ) : ℂ) * (z.re : ℂ) - (((p.1 + p.2) * z.im : ℝ) : ℂ)) *
        ∏ j : Fin 3, bessel1D 0 (Real.sqrt ((p.1 - p.2) ^ 2 + 4 * p.1 * p.2 * (Real.sin (η j / 2)) ^ 2))) := by
      refine Continuous.mul (by fun_prop) (continuous_finsetProd _ fun j _ => (bessel1D_continuous 0).comp (by fun_prop))
    exact (hc2.measurable.stronglyMeasurable.integral_prod_right' (ν := volume.restrict (Set.Ioi 0))).aestronglyMeasurable
  have hi_tot : IntegrableOn (fun s : ℝ => ∫ w in Set.Ioi (0 : ℝ),
      Complex.exp (Complex.I * ((s - w : ℝ) : ℂ) * (z.re : ℂ) - (((s + w) * z.im : ℝ) : ℂ)) *
        ∏ j : Fin 3, bessel1D 0 (Real.sqrt ((s - w) ^ 2 + 4 * s * w * (Real.sin (η j / 2)) ^ 2))) (Set.Ioi 0) volume :=
    (hi_out.const_mul (8 * C₀ ^ 3)).mono' hmeas_out ((ae_restrict_mem measurableSet_Ioi).mono hinner_norm)
  calc _ ≤ ∫ s in Set.Ioi (0 : ℝ), ‖∫ w in Set.Ioi (0 : ℝ),
            Complex.exp (Complex.I * ((s - w : ℝ) : ℂ) * (z.re : ℂ) - (((s + w) * z.im : ℝ) : ℂ)) *
              ∏ j : Fin 3, bessel1D 0 (Real.sqrt ((s - w) ^ 2 + 4 * s * w * (Real.sin (η j / 2)) ^ 2))‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ s in Set.Ioi (0 : ℝ), 8 * C₀ ^ 3 * (Real.exp (-z.im * s) * (1 + A * s) ^ (-(1 : ℝ) / 4)) :=
          MeasureTheory.setIntegral_mono_on hi_tot.norm (hi_out.const_mul _) measurableSet_Ioi hinner_norm
    _ = 8 * C₀ ^ 3 * ∫ s in Set.Ioi (0 : ℝ), Real.exp (-z.im * s) * (1 + A * s) ^ (-(1 : ℝ) / 4) := MeasureTheory.integral_const_mul _ _
    _ ≤ 8 * C₀ ^ 3 * ((7 / 3 : ℝ) * z.im⁻¹ * (z.im / A) ^ ((1 : ℝ) / 4)) := mul_le_mul_of_nonneg_left hv_out (by positivity)
    _ ≤ 20 * C₀ ^ 3 * z.im⁻¹ * (z.im / A) ^ ((1 : ℝ) / 4) := by
          have hnn : 0 ≤ C₀ ^ 3 * z.im⁻¹ * (z.im / A) ^ ((1 : ℝ) / 4) := by positivity
          nlinarith

/-- High-frequency decay `‖F̂(ξ)‖ ≤ C (t / |ξ|)^{1/4} + O(L⁻¹ t⁻² + t)`. -/
theorem startF_high_freq_decay (L : ℕ) [NeZero L] {C₀ χ E a c t : ℝ} {r : ℂ} (hC0 : 0 ≤ C₀)
    (hb0 : ∀ s : ℝ, 0 ≤ s → ‖bessel1D 0 s‖ ≤ C₀ * (1 + s) ^ (-(1 : ℝ) / 2))
    (hχ : χ = 0 ∨ χ = 1) (ht0 : 0 < t) (hrim : 0 < r.im) (hfix : startMapL L χ E a c t r = r)
    {ξ : Torus3D L} (hξ : ξ ≠ 0) :
    ‖torusDFT L (startFKernel L χ E a c t r) ξ‖ ≤
      40 * C₀ ^ 3 * ‖startA χ a c t r‖ ^ 2 * r.im ^ (-(3 : ℝ) / 4) * (t / torusFreqNorm L ξ) ^ ((1 : ℝ) / 4) +
      24 * Real.pi * ‖startA χ a c t r‖ ^ 2 / ((L : ℝ) * t ^ 2 * r.im ^ 3) +
      |χ| * t * ‖r‖ ^ 2 := by
  set z : ℂ := startZ E a t r
  have hzim : z.im = t * r.im := by simp [z, startZ]
  have hz : 0 < z.im := by rw [hzim]; exact mul_pos ht0 hrim
  let η : Fin 3 → ℝ := torusFreqVec L ξ
  have hη : ∀ j : Fin 3, |η j| ≤ Real.pi := fun j => torusFreqCoord_abs_le_pi L (ξ j)
  have hnorm_pos : 0 < torusFreqNorm L ξ := Real.sqrt_pos.mpr (torusFreqNormSq_pos_of_ne_zero L hξ)
  let F : (Fin 3 → ℝ) → ℂ := fun k => ((disp3D k : ℂ) - z)⁻¹ * star ((disp3D (fun j => k j + η j) : ℂ) - z)⁻¹
  have hF_torus : ∀ k : Torus3D L, torusRes L z k * star (torusRes L z (k + ξ)) = F (torusAngle L k) := fun k => by
    unfold F torusRes; rw [torusDisp_add_eq]; rfl
  have hgrid : ‖torusAvg L (fun k => torusRes L z k * star (torusRes L z (k + ξ))) - contAvg3D F‖ ≤ 24 * Real.pi / ((L : ℝ) * z.im ^ 3) := by
    have hEq : torusAvg L (fun k => torusRes L z k * star (torusRes L z (k + ξ))) = torusAvg L (fun k => F (torusAngle L k)) := by
      unfold torusAvg; congr 1; exact Finset.sum_congr rfl fun k _ => hF_torus k
    rw [hEq]
    have hper : ∀ k k' : Fin 3 → ℝ, (∀ j, Real.cos (k j) = Real.cos (k' j) ∧ Real.cos (k j + η j) = Real.cos (k' j + η j)) → F k = F k' := fun k k' h => by
      simp only [F, disp3D]; rw [Finset.sum_congr rfl fun j _ => (h j).1, Finset.sum_congr rfl fun j _ => (h j).2]
    have hlip : ∀ k k' : Fin 3 → ℝ, ‖F k - F k'‖ ≤ (4 / z.im ^ 3) * ∑ j : Fin 3, |k j - k' j| := fun k k' => by
      have h1 : ‖((disp3D k : ℂ) - z)⁻¹ - ((disp3D k' : ℂ) - z)⁻¹‖ ≤ (2 / z.im ^ 2) * ∑ j : Fin 3, |k j - k' j| :=
        inv_disp3D_sub_lipschitz hz le_rfl k k'
      have h2 : ‖star ((disp3D (fun j => k j + η j) : ℂ) - z)⁻¹ - star ((disp3D (fun j => k' j + η j) : ℂ) - z)⁻¹‖ ≤
          (2 / z.im ^ 2) * ∑ j : Fin 3, |k j - k' j| := by
        rw [← star_sub, norm_star]
        have h := inv_disp3D_sub_lipschitz hz le_rfl (fun j => k j + η j) (fun j => k' j + η j)
        simpa [add_sub_add_right_eq_sub] using h
      have hb1 : ‖((disp3D k' : ℂ) - z)⁻¹‖ ≤ z.im⁻¹ := by rw [norm_inv]; exact inv_anti₀ hz (norm_disp3D_sub_ge_im k' hz)
      have hb2 : ‖star ((disp3D (fun j => k j + η j) : ℂ) - z)⁻¹‖ ≤ z.im⁻¹ := by
        rw [norm_star, norm_inv]; exact inv_anti₀ hz (norm_disp3D_sub_ge_im _ hz)
      have hsplit : F k - F k' = (((disp3D k : ℂ) - z)⁻¹ - ((disp3D k' : ℂ) - z)⁻¹) * star ((disp3D (fun j => k j + η j) : ℂ) - z)⁻¹ +
          ((disp3D k' : ℂ) - z)⁻¹ * (star ((disp3D (fun j => k j + η j) : ℂ) - z)⁻¹ - star ((disp3D (fun j => k' j + η j) : ℂ) - z)⁻¹) := by
        simp only [F]; ring
      rw [hsplit]
      calc _ ≤ ‖((disp3D k : ℂ) - z)⁻¹ - ((disp3D k' : ℂ) - z)⁻¹‖ * ‖star ((disp3D (fun j => k j + η j) : ℂ) - z)⁻¹‖ +
              ‖((disp3D k' : ℂ) - z)⁻¹‖ * ‖star ((disp3D (fun j => k j + η j) : ℂ) - z)⁻¹ - star ((disp3D (fun j => k' j + η j) : ℂ) - z)⁻¹‖ :=
            (norm_add_le _ _).trans (by rw [norm_mul, norm_mul])
        _ ≤ ((2 / z.im ^ 2) * ∑ j : Fin 3, |k j - k' j|) * z.im⁻¹ + z.im⁻¹ * ((2 / z.im ^ 2) * ∑ j : Fin 3, |k j - k' j|) :=
            add_le_add (mul_le_mul h1 hb2 (norm_nonneg _) (by positivity)) (mul_le_mul hb1 h2 (norm_nonneg _) (by positivity))
        _ = (4 / z.im ^ 3) * ∑ j : Fin 3, |k j - k' j| := by field_simp [ne_of_gt hz]; ring
    refine (torusAvg_sub_contAvg3D_le L (M := 4 / z.im ^ 3) (by positivity)
      (fun a b c => hper ![a + 2 * Real.pi, b, c] ![a, b, c] fun j => by
        fin_cases j
        · exact ⟨Real.cos_add_two_pi a, by show Real.cos (a + 2 * Real.pi + η 0) = Real.cos (a + η 0); rw [show a + 2 * Real.pi + η 0 = (a + η 0) + 2 * Real.pi by ring, Real.cos_add_two_pi]⟩
        · exact ⟨rfl, rfl⟩
        · exact ⟨rfl, rfl⟩)
      (fun a b c => hper ![a, b + 2 * Real.pi, c] ![a, b, c] fun j => by
        fin_cases j
        · exact ⟨rfl, rfl⟩
        · exact ⟨Real.cos_add_two_pi b, by show Real.cos (b + 2 * Real.pi + η 1) = Real.cos (b + η 1); rw [show b + 2 * Real.pi + η 1 = (b + η 1) + 2 * Real.pi by ring, Real.cos_add_two_pi]⟩
        · exact ⟨rfl, rfl⟩)
      (fun a b c => hper ![a, b, c + 2 * Real.pi] ![a, b, c] fun j => by
        fin_cases j
        · exact ⟨rfl, rfl⟩
        · exact ⟨rfl, rfl⟩
        · exact ⟨Real.cos_add_two_pi c, by show Real.cos (c + 2 * Real.pi + η 2) = Real.cos (c + η 2); rw [show c + 2 * Real.pi + η 2 = (c + η 2) + 2 * Real.pi by ring, Real.cos_add_two_pi]⟩)
      hlip).trans_eq ?_
    field_simp [ne_of_gt hz, ne_of_gt (Nat.cast_pos.mpr (NeZero.pos L) : (0 : ℝ) < L)]; ring
  have hmax_ex : ∃ j : Fin 3, torusFreqNorm L ξ / Real.sqrt 3 ≤ |η j| := by
    by_contra h; push Not at h
    have hsq : ∀ j : Fin 3, (η j) ^ 2 < torusFreqNormSq L ξ / 3 := fun j => by
      have hj := h j
      have hlt : |η j| ^ 2 < (torusFreqNorm L ξ / Real.sqrt 3) ^ 2 := sq_lt_sq' (by linarith [abs_nonneg (η j), hnorm_pos, Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)]) hj
      rw [sq_abs, div_pow, torusFreqNorm_sq, Real.sq_sqrt (by norm_num)] at hlt; exact hlt
    have hsum : torusFreqNormSq L ξ < torusFreqNormSq L ξ := by
      have h0 : (torusFreqCoord L (ξ 0)) ^ 2 < torusFreqNormSq L ξ / 3 := hsq 0
      have h1 : (torusFreqCoord L (ξ 1)) ^ 2 < torusFreqNormSq L ξ / 3 := hsq 1
      have h2 : (torusFreqCoord L (ξ 2)) ^ 2 < torusFreqNormSq L ξ / 3 := hsq 2
      have hdef : torusFreqNormSq L ξ = (torusFreqCoord L (ξ 0)) ^ 2 + (torusFreqCoord L (ξ 1)) ^ 2 + (torusFreqCoord L (ξ 2)) ^ 2 := by
        unfold torusFreqNormSq; simp [Fin.sum_univ_three]
      linarith
    exact lt_irrefl _ hsum
  have hcont_bd : ‖contAvg3D F‖ ≤ 40 * C₀ ^ 3 * z.im⁻¹ * (z.im / torusFreqNorm L ξ) ^ ((1 : ℝ) / 4) := by
    have h1 := contAvg3D_res_mul_conj_shift_bound hC0 hb0 hz hη (M := torusFreqNorm L ξ / Real.sqrt 3)
      (div_pos hnorm_pos (Real.sqrt_pos.mpr (by norm_num))) hmax_ex
    have hpi3 : Real.pi * Real.sqrt 3 ≤ 16 := by
      have hpi4 := two_le_pi_and_le_four.2
      have hs3 : Real.sqrt 3 ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
      nlinarith [Real.pi_pos, Real.sqrt_nonneg 3]
    have hrat : (z.im / (torusFreqNorm L ξ / Real.sqrt 3 / Real.pi)) ^ ((1 : ℝ) / 4) ≤ 2 * (z.im / torusFreqNorm L ξ) ^ ((1 : ℝ) / 4) := by
      rw [show z.im / (torusFreqNorm L ξ / Real.sqrt 3 / Real.pi) = (Real.pi * Real.sqrt 3) * (z.im / torusFreqNorm L ξ) by
        field_simp [ne_of_gt hnorm_pos, ne_of_gt Real.pi_pos, ne_of_gt (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3))],
        Real.mul_rpow (by positivity) (by positivity)]
      have h16 : (Real.pi * Real.sqrt 3) ^ ((1 : ℝ) / 4) ≤ 2 := by
        calc (Real.pi * Real.sqrt 3) ^ ((1 : ℝ) / 4) ≤ (16 : ℝ) ^ ((1 : ℝ) / 4) := Real.rpow_le_rpow (by positivity) hpi3 (by norm_num)
          _ = 2 := by rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) by norm_num, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
      exact mul_le_mul_of_nonneg_right h16 (by positivity)
    calc ‖contAvg3D F‖ ≤ 20 * C₀ ^ 3 * z.im⁻¹ * (z.im / (torusFreqNorm L ξ / Real.sqrt 3 / Real.pi)) ^ ((1 : ℝ) / 4) := h1
      _ ≤ 20 * C₀ ^ 3 * z.im⁻¹ * (2 * (z.im / torusFreqNorm L ξ) ^ ((1 : ℝ) / 4)) := mul_le_mul_of_nonneg_left hrat (by positivity)
      _ = _ := by ring
  rw [startF_DFT_eq L hχ (le_of_lt ht0) hfix ξ]
  have havg_bd : ‖torusAvg L (fun k => torusRes L z k * star (torusRes L z (k + ξ)))‖ ≤
      40 * C₀ ^ 3 * z.im⁻¹ * (z.im / torusFreqNorm L ξ) ^ ((1 : ℝ) / 4) + 24 * Real.pi / ((L : ℝ) * z.im ^ 3) := by
    have htri := norm_sub_le (torusAvg L (fun k => torusRes L z k * star (torusRes L z (k + ξ))) - contAvg3D F) (-contAvg3D F)
    rw [sub_neg_eq_add, sub_add_cancel, norm_neg] at htri; linarith
  have hrew1 : t * ‖startA χ a c t r‖ ^ 2 * (40 * C₀ ^ 3 * z.im⁻¹ * (z.im / torusFreqNorm L ξ) ^ ((1 : ℝ) / 4)) =
      40 * C₀ ^ 3 * ‖startA χ a c t r‖ ^ 2 * r.im ^ (-(3 : ℝ) / 4) * (t / torusFreqNorm L ξ) ^ ((1 : ℝ) / 4) := by
    rw [hzim, show t * r.im / torusFreqNorm L ξ = r.im * (t / torusFreqNorm L ξ) by ring,
      Real.mul_rpow (le_of_lt hrim) (by positivity)]
    have hrim_pow : t * (t * r.im)⁻¹ * r.im ^ ((1 : ℝ) / 4) = r.im ^ (-(3 : ℝ) / 4) := by
      rw [mul_inv, show t * (t⁻¹ * r.im⁻¹) = r.im⁻¹ by field_simp [ne_of_gt ht0],
        show r.im⁻¹ = r.im ^ (-(1 : ℝ)) by rw [Real.rpow_neg_one], ← Real.rpow_add hrim]; congr 1; norm_num
    calc t * ‖startA χ a c t r‖ ^ 2 * (40 * C₀ ^ 3 * (t * r.im)⁻¹ * (r.im ^ ((1 : ℝ) / 4) * (t / torusFreqNorm L ξ) ^ ((1 : ℝ) / 4)))
        = 40 * C₀ ^ 3 * ‖startA χ a c t r‖ ^ 2 * (t * (t * r.im)⁻¹ * r.im ^ ((1 : ℝ) / 4)) * (t / torusFreqNorm L ξ) ^ ((1 : ℝ) / 4) := by ring
      _ = _ := by rw [hrim_pow]
  have hrew2 : t * ‖startA χ a c t r‖ ^ 2 * (24 * Real.pi / ((L : ℝ) * z.im ^ 3)) =
      24 * Real.pi * ‖startA χ a c t r‖ ^ 2 / ((L : ℝ) * t ^ 2 * r.im ^ 3) := by
    rw [hzim]; field_simp [ne_of_gt ht0, ne_of_gt hrim, ne_of_gt (Nat.cast_pos.mpr (NeZero.pos L) : (0 : ℝ) < L)]
  calc ‖(t : ℂ) * ((‖startA χ a c t r‖ ^ 2 : ℝ) : ℂ) * torusAvg L (fun k => torusRes L z k * star (torusRes L z (k + ξ))) - ((χ * t * ‖r‖ ^ 2 : ℝ) : ℂ)‖
      ≤ ‖(t : ℂ) * ((‖startA χ a c t r‖ ^ 2 : ℝ) : ℂ) * torusAvg L (fun k => torusRes L z k * star (torusRes L z (k + ξ)))‖ + ‖((χ * t * ‖r‖ ^ 2 : ℝ) : ℂ)‖ :=
        norm_sub_le _ _
    _ = t * ‖startA χ a c t r‖ ^ 2 * ‖torusAvg L (fun k => torusRes L z k * star (torusRes L z (k + ξ)))‖ + |χ| * t * ‖r‖ ^ 2 := by
        rw [norm_mul, norm_mul, Complex.norm_of_nonneg (le_of_lt ht0), Complex.norm_of_nonneg (sq_nonneg _),
          Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos ht0, abs_of_nonneg (sq_nonneg ‖r‖)]
    _ ≤ t * ‖startA χ a c t r‖ ^ 2 * (40 * C₀ ^ 3 * z.im⁻¹ * (z.im / torusFreqNorm L ξ) ^ ((1 : ℝ) / 4) + 24 * Real.pi / ((L : ℝ) * z.im ^ 3)) + |χ| * t * ‖r‖ ^ 2 := by
        gcongr
    _ = _ := by rw [mul_add, hrew1, hrew2]

/-- High-frequency `t^{1/8}` cap for `|ξ| ≥ √t`. -/
theorem startF_high_freq_decay_sqrt (L : ℕ) [NeZero L] {C₀ χ E a c t : ℝ} {r : ℂ} (hC0 : 0 ≤ C₀)
    (hb0 : ∀ s : ℝ, 0 ≤ s → ‖bessel1D 0 s‖ ≤ C₀ * (1 + s) ^ (-(1 : ℝ) / 2))
    (hχ : χ = 0 ∨ χ = 1) (ht0 : 0 < t) (hrim : 0 < r.im) (hfix : startMapL L χ E a c t r = r)
    {ξ : Torus3D L} (hξ : Real.sqrt t ≤ torusFreqNorm L ξ) :
    ‖torusDFT L (startFKernel L χ E a c t r) ξ‖ ≤
      40 * C₀ ^ 3 * ‖startA χ a c t r‖ ^ 2 * r.im ^ (-(3 : ℝ) / 4) * t ^ ((1 : ℝ) / 8) +
      24 * Real.pi * ‖startA χ a c t r‖ ^ 2 / ((L : ℝ) * t ^ 2 * r.im ^ 3) +
      |χ| * t * ‖r‖ ^ 2 := by
  have hne : ξ ≠ 0 := by
    intro h0; subst h0
    have h0' : torusFreqNorm L (0 : Torus3D L) = 0 := by
      unfold torusFreqNorm torusFreqNormSq torusFreqCoord; simp [centeredRepZMod]
    linarith [Real.sqrt_pos.mpr ht0]
  have hdiv : t / torusFreqNorm L ξ ≤ Real.sqrt t := by
    rw [div_le_iff₀ (lt_of_lt_of_le (Real.sqrt_pos.mpr ht0) hξ)]
    calc t = Real.sqrt t * Real.sqrt t := (Real.mul_self_sqrt (le_of_lt ht0)).symm
      _ ≤ Real.sqrt t * torusFreqNorm L ξ := mul_le_mul_of_nonneg_left hξ (Real.sqrt_nonneg t)
  have hpow : (t / torusFreqNorm L ξ) ^ ((1 : ℝ) / 4) ≤ t ^ ((1 : ℝ) / 8) := by
    calc (t / torusFreqNorm L ξ) ^ ((1 : ℝ) / 4) ≤ (Real.sqrt t) ^ ((1 : ℝ) / 4) :=
          Real.rpow_le_rpow (div_nonneg (le_of_lt ht0) (torusFreqNorm_nonneg L ξ)) hdiv (by norm_num)
      _ = (t ^ ((1 : ℝ) / 2)) ^ ((1 : ℝ) / 4) := by rw [Real.sqrt_eq_rpow]
      _ = t ^ ((1 : ℝ) / 8) := by rw [← Real.rpow_mul (le_of_lt ht0)]; norm_num
  exact (startF_high_freq_decay L hC0 hb0 hχ ht0 hrim hfix hne).trans (by gcongr)

/-- Upper bound `1 - F̂(ξ) ≤ min 2 (8 (1 + χ t |r|²) |ξ|² / (t Im r)²)`. -/
theorem startF_one_sub_upper_bound (L : ℕ) [NeZero L] {χ E a c t : ℝ} {r : ℂ} (hχ : χ = 0 ∨ χ = 1) (ht0 : 0 < t)
    (hrim : 0 < r.im) (hA0 : startA χ a c t r ≠ 0) (hfix : startMapL L χ E a c t r = r) (ξ : Torus3D L) :
    1 - (torusDFT L (startFKernel L χ E a c t r) ξ).re ≤
      min 2 (8 * (1 + χ * t * ‖r‖ ^ 2) * (torusFreqNormSq L ξ / (t * r.im) ^ 2)) := by
  refine le_min ?_ ?_
  · have h := (Complex.abs_re_le_norm _).trans (startF_DFT_norm_le_one L hχ ht0 hrim hA0 hfix ξ)
    linarith [(abs_le.mp h).1]
  · set z : ℂ := startZ E a t r
    have hzim : z.im = t * r.im := by simp [z, startZ]
    have hz : 0 < z.im := by rw [hzim]; exact mul_pos ht0 hrim
    have hdisp_le : ∀ k : Torus3D L, |torusDisp L (k + ξ) - torusDisp L k| ≤ 4 * torusFreqNorm L ξ := fun k => by
      rw [torusDisp_add_eq]; unfold torusDisp
      have hlip : |disp3D (fun j => torusAngle L k j + torusFreqCoord L (ξ j)) - disp3D (torusAngle L k)| ≤
          2 * ∑ j : Fin 3, |torusFreqCoord L (ξ j)| := by
        simpa [add_sub_cancel_left] using disp3D_lipschitz (fun j => torusAngle L k j + torusFreqCoord L (ξ j)) (torusAngle L k)
      have hcs : ∑ j : Fin 3, |torusFreqCoord L (ξ j)| ≤ 2 * torusFreqNorm L ξ := by
        have hsq : (∑ j : Fin 3, |torusFreqCoord L (ξ j)|) ^ 2 ≤ 4 * torusFreqNormSq L ξ := by
          unfold torusFreqNormSq; simp only [Fin.sum_univ_three]
          nlinarith [sq_abs (torusFreqCoord L (ξ 0)), sq_abs (torusFreqCoord L (ξ 1)), sq_abs (torusFreqCoord L (ξ 2)),
            sq_nonneg (|torusFreqCoord L (ξ 0)| - |torusFreqCoord L (ξ 1)|),
            sq_nonneg (|torusFreqCoord L (ξ 1)| - |torusFreqCoord L (ξ 2)|),
            sq_nonneg (|torusFreqCoord L (ξ 0)| - |torusFreqCoord L (ξ 2)|)]
        have hnn : 0 ≤ ∑ j : Fin 3, |torusFreqCoord L (ξ j)| := Finset.sum_nonneg fun _ _ => abs_nonneg _
        calc ∑ j : Fin 3, |torusFreqCoord L (ξ j)| = Real.sqrt ((∑ j : Fin 3, |torusFreqCoord L (ξ j)|) ^ 2) := (Real.sqrt_sq hnn).symm
          _ ≤ Real.sqrt (4 * torusFreqNormSq L ξ) := Real.sqrt_le_sqrt hsq
          _ = 2 * torusFreqNorm L ξ := by rw [Real.sqrt_mul (by norm_num), show Real.sqrt 4 = 2 by norm_num]; rfl
      linarith
    have hpt : ∀ k : Torus3D L, ‖torusRes L z k - torusRes L z (k + ξ)‖ ^ 2 ≤
        (16 * torusFreqNormSq L ξ / (t * r.im) ^ 2) * ‖torusRes L z k‖ ^ 2 := fun k => by
      have hne1 : (torusDisp L k : ℂ) - z ≠ 0 := fun h => by have := congrArg Complex.im h; simp at this; linarith
      have hne2 : (torusDisp L (k + ξ) : ℂ) - z ≠ 0 := fun h => by have := congrArg Complex.im h; simp at this; linarith
      have hsub : torusRes L z k - torusRes L z (k + ξ) =
          (((torusDisp L (k + ξ) - torusDisp L k : ℝ) : ℂ)) * (torusRes L z k * torusRes L z (k + ξ)) := by
        unfold torusRes; push_cast; field_simp [hne1, hne2]; ring
      have hb2 : ‖torusRes L z (k + ξ)‖ ≤ (t * r.im)⁻¹ := by
        unfold torusRes; rw [norm_inv, ← hzim]; exact inv_anti₀ hz (norm_disp3D_sub_ge_im (torusAngle L (k + ξ)) hz)
      have hn : ‖torusRes L z k - torusRes L z (k + ξ)‖ ≤ (4 * torusFreqNorm L ξ / (t * r.im)) * ‖torusRes L z k‖ := by
        rw [hsub, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
        calc _ ≤ (4 * torusFreqNorm L ξ) * (‖torusRes L z k‖ * (t * r.im)⁻¹) :=
              mul_le_mul (hdisp_le k) (mul_le_mul_of_nonneg_left hb2 (norm_nonneg _)) (by positivity)
                (mul_nonneg (by norm_num) (torusFreqNorm_nonneg L ξ))
          _ = _ := by ring
      have hsq := pow_le_pow_left₀ (norm_nonneg _) hn 2
      rw [mul_pow, div_pow, mul_pow, show (4 : ℝ) ^ 2 = 16 by norm_num, torusFreqNorm_sq] at hsq
      exact hsq
    rw [startF_one_sub_eq L hχ (le_of_lt ht0) hrim hA0 hfix ξ]
    have hsum : ∑ k : Torus3D L, ‖torusRes L z k - torusRes L z (k + ξ)‖ ^ 2 ≤
        (16 * torusFreqNormSq L ξ / (t * r.im) ^ 2) * ∑ k : Torus3D L, ‖torusRes L z k‖ ^ 2 := by
      rw [Finset.mul_sum]; exact Finset.sum_le_sum fun k _ => hpt k
    have hward := start_ward_norm_eq L hrim hA0 hfix
    calc (1 / 2 : ℝ) * t * ‖startA χ a c t r‖ ^ 2 * (((L : ℝ) ^ 3)⁻¹ * ∑ k : Torus3D L, ‖torusRes L z k - torusRes L z (k + ξ)‖ ^ 2)
        ≤ (1 / 2 : ℝ) * t * ‖startA χ a c t r‖ ^ 2 * (((L : ℝ) ^ 3)⁻¹ * ((16 * torusFreqNormSq L ξ / (t * r.im) ^ 2) * ∑ k : Torus3D L, ‖torusRes L z k‖ ^ 2)) := by
          gcongr
      _ = 8 * (t * ‖startA χ a c t r‖ ^ 2 * (((L : ℝ) ^ 3)⁻¹ * ∑ k : Torus3D L, ‖torusRes L z k‖ ^ 2)) * (torusFreqNormSq L ξ / (t * r.im) ^ 2) := by ring
      _ = 8 * (1 + χ * t * ‖r‖ ^ 2) * (torusFreqNormSq L ξ / (t * r.im) ^ 2) := by rw [hward]

/-- Low-frequency patch lower bound `1 - F̂(ξ) ≥ c_J min(1, |ξ|² / (t Im r)²)` for `|ξ| ≤ patchR δ / 4`. -/
theorem startF_one_sub_patch_lower_bound (L : ℕ) [NeZero L] {δ χ E a c t : ℝ} {r : ℂ}
    (hδ0 : 0 < δ) (hχ : χ = 0 ∨ χ = 1) (ht0 : 0 < t) (hrim : 0 < r.im) (hA0 : startA χ a c t r ≠ 0)
    (hfix : startMapL L χ E a c t r = r)
    (hu : |(startZ E a t r).re| ≤ 6 - δ) (hvr : t * r.im ≤ patchR δ / 2)
    (hL1 : 2 * Real.pi / patchR1 δ ≤ (L : ℝ)) (hL2 : 4 * Real.pi / (t * r.im) ≤ (L : ℝ))
    {ξ : Torus3D L} (hξ_small : torusFreqNorm L ξ ≤ patchR δ / 4) :
    (‖startA χ a c t r‖ ^ 2 / r.im) * ((patchR1 δ) ^ 2 * (patchSMin δ) ^ 2 / (2048 * Real.pi ^ 3)) *
        min 1 (torusFreqNormSq L ξ / (t * r.im) ^ 2) ≤
      1 - (torusDFT L (startFKernel L χ E a c t r) ξ).re := by
  set z : ℂ := startZ E a t r
  set u : ℝ := z.re; set v : ℝ := t * r.im
  have hv0 : 0 < v := mul_pos ht0 hrim
  have hzim : z.im = v := by simp [z, v, startZ]
  let σ : Fin 3 → Bool := fun j => decide (0 ≤ torusFreqCoord L (ξ j))
  obtain ⟨P, hP_card, hP_mem⟩ := torus_patch_grid_count L hδ0 hu hv0 hvr hL1 hL2 σ
  have hpt : ∀ k ∈ P, (patchSMin δ / 4) * torusFreqNorm L ξ / (v * (v + torusFreqNorm L ξ)) ≤
      ‖torusRes L z k - torusRes L z (k + ξ)‖ := fun k hk => by
    obtain ⟨hdisp_k, hcoords⟩ := hP_mem k hk
    have hcoord_le : ∀ j : Fin 3, Real.cos (torusAngle L (k + ξ) j) - Real.cos (torusAngle L k j) ≤
        -patchSMin δ * |torusFreqCoord L (ξ j)| := fun j => by
      obtain ⟨α, hα_mem, hα_cos, hα_shift⟩ := hcoords j
      have hsign : (if σ j then (1 : ℝ) else -1) * |torusFreqCoord L (ξ j)| = torusFreqCoord L (ξ j) := by
        simp only [σ]; split_ifs with h
        · rw [decide_eq_true_iff] at h; rw [one_mul, abs_of_nonneg h]
        · rw [decide_eq_true_iff, not_le] at h; rw [abs_of_neg h]; ring
      have hcos_shift : Real.cos (torusAngle L (k + ξ) j) = Real.cos (α + |torusFreqCoord L (ξ j)|) := by
        change Real.cos (torusAngle1D L (k j + ξ j)) = Real.cos (α + |torusFreqCoord L (ξ j)|)
        rw [← cos_torusAngle_add_freq L (k j) (ξ j)]
        conv_lhs => rw [← hsign]
        change Real.cos (torusAngle L k j + (if σ j then 1 else -1) * |torusFreqCoord L (ξ j)|) = _
        exact hα_shift |torusFreqCoord L (ξ j)|
      have hξj_le : |torusFreqCoord L (ξ j)| ≤ patchR δ / 4 := by
        have hsq : (torusFreqCoord L (ξ j)) ^ 2 ≤ torusFreqNormSq L ξ :=
          Finset.single_le_sum (f := fun i => (torusFreqCoord L (ξ i)) ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
        have : |torusFreqCoord L (ξ j)| ≤ torusFreqNorm L ξ := by
          rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hsq
        linarith
      rw [hcos_shift, hα_cos]
      have h1 := patch_cos_sub_le hδ0 hu (α := α) (β := α + |torusFreqCoord L (ξ j)|)
        (abs_le.mpr ⟨by linarith [hα_mem.1, patchR_pos hδ0], by linarith [hα_mem.2, patchR_pos hδ0]⟩)
        (abs_le.mpr ⟨by linarith [hα_mem.1, abs_nonneg (torusFreqCoord L (ξ j))], by linarith [hα_mem.2]⟩)
        (by linarith [abs_nonneg (torusFreqCoord L (ξ j))])
      simpa using h1
    have hl1_ge : torusFreqNorm L ξ ≤ ∑ j : Fin 3, |torusFreqCoord L (ξ j)| := by
      have hsq : torusFreqNormSq L ξ ≤ (∑ j : Fin 3, |torusFreqCoord L (ξ j)|) ^ 2 := by
        unfold torusFreqNormSq; simp only [Fin.sum_univ_three]
        nlinarith [sq_abs (torusFreqCoord L (ξ 0)), sq_abs (torusFreqCoord L (ξ 1)), sq_abs (torusFreqCoord L (ξ 2)),
          abs_nonneg (torusFreqCoord L (ξ 0)), abs_nonneg (torusFreqCoord L (ξ 1)), abs_nonneg (torusFreqCoord L (ξ 2))]
      calc torusFreqNorm L ξ ≤ Real.sqrt ((∑ j : Fin 3, |torusFreqCoord L (ξ j)|) ^ 2) := Real.sqrt_le_sqrt hsq
        _ = ∑ j : Fin 3, |torusFreqCoord L (ξ j)| := Real.sqrt_sq (Finset.sum_nonneg fun _ _ => abs_nonneg _)
    have hdd_ge : 2 * patchSMin δ * torusFreqNorm L ξ ≤ torusDisp L (k + ξ) - torusDisp L k := by
      have hsum : ∑ j : Fin 3, (Real.cos (torusAngle L (k + ξ) j) - Real.cos (torusAngle L k j)) ≤
          -patchSMin δ * ∑ j : Fin 3, |torusFreqCoord L (ξ j)| := by
        rw [Finset.mul_sum]; exact Finset.sum_le_sum fun j _ => hcoord_le j
      have hrew : torusDisp L (k + ξ) - torusDisp L k = -2 * ∑ j : Fin 3, (Real.cos (torusAngle L (k + ξ) j) - Real.cos (torusAngle L k j)) := by
        unfold torusDisp disp3D; rw [Finset.sum_sub_distrib]; ring
      rw [hrew]; nlinarith [patchSMin_pos hδ0]
    have hd1 : ‖(torusDisp L k : ℂ) - z‖ ≤ 2 * v := by
      have hsq : ‖(torusDisp L k : ℂ) - z‖ ^ 2 ≤ (2 * v) ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        simp only [Complex.sub_re, Complex.ofReal_re, Complex.sub_im, Complex.ofReal_im, hzim, zero_sub]
        have : (torusDisp L k - u) ^ 2 ≤ v ^ 2 := by nlinarith [abs_le.mp hdisp_k, sq_abs (torusDisp L k - u)]
        nlinarith
      nlinarith [norm_nonneg ((torusDisp L k : ℂ) - z)]
    have hlip_d : |torusDisp L (k + ξ) - torusDisp L k| ≤ 4 * torusFreqNorm L ξ := by
      rw [torusDisp_add_eq]; unfold torusDisp
      have h1 : |disp3D (fun j => torusAngle L k j + torusFreqCoord L (ξ j)) - disp3D (torusAngle L k)| ≤
          2 * ∑ j : Fin 3, |torusFreqCoord L (ξ j)| := by
        simpa [add_sub_cancel_left] using disp3D_lipschitz (fun j => torusAngle L k j + torusFreqCoord L (ξ j)) (torusAngle L k)
      have hcs : ∑ j : Fin 3, |torusFreqCoord L (ξ j)| ≤ 2 * torusFreqNorm L ξ := by
        have hsq : (∑ j : Fin 3, |torusFreqCoord L (ξ j)|) ^ 2 ≤ 4 * torusFreqNormSq L ξ := by
          unfold torusFreqNormSq; simp only [Fin.sum_univ_three]
          nlinarith [sq_abs (torusFreqCoord L (ξ 0)), sq_abs (torusFreqCoord L (ξ 1)), sq_abs (torusFreqCoord L (ξ 2)),
            sq_nonneg (|torusFreqCoord L (ξ 0)| - |torusFreqCoord L (ξ 1)|),
            sq_nonneg (|torusFreqCoord L (ξ 1)| - |torusFreqCoord L (ξ 2)|),
            sq_nonneg (|torusFreqCoord L (ξ 0)| - |torusFreqCoord L (ξ 2)|)]
        calc ∑ j : Fin 3, |torusFreqCoord L (ξ j)| = Real.sqrt ((∑ j : Fin 3, |torusFreqCoord L (ξ j)|) ^ 2) :=
              (Real.sqrt_sq (Finset.sum_nonneg fun _ _ => abs_nonneg _)).symm
          _ ≤ Real.sqrt (4 * torusFreqNormSq L ξ) := Real.sqrt_le_sqrt hsq
          _ = 2 * torusFreqNorm L ξ := by rw [Real.sqrt_mul (by norm_num), show Real.sqrt 4 = 2 by norm_num]; rfl
      linarith
    have hd2 : ‖(torusDisp L (k + ξ) : ℂ) - z‖ ≤ 4 * (v + torusFreqNorm L ξ) := by
      have htri := norm_add_le ((torusDisp L k : ℂ) - z) (((torusDisp L (k + ξ) - torusDisp L k : ℝ) : ℂ))
      rw [show ((torusDisp L k : ℂ) - z) + (((torusDisp L (k + ξ) - torusDisp L k : ℝ) : ℂ)) = (torusDisp L (k + ξ) : ℂ) - z by push_cast; ring,
        Complex.norm_real, Real.norm_eq_abs] at htri
      linarith
    have hne1 : (torusDisp L k : ℂ) - z ≠ 0 := fun h => by have := congrArg Complex.im h; simp [hzim] at this; linarith
    have hne2 : (torusDisp L (k + ξ) : ℂ) - z ≠ 0 := fun h => by have := congrArg Complex.im h; simp [hzim] at this; linarith
    have hsub : ‖torusRes L z k - torusRes L z (k + ξ)‖ =
        |torusDisp L (k + ξ) - torusDisp L k| / (‖(torusDisp L k : ℂ) - z‖ * ‖(torusDisp L (k + ξ) : ℂ) - z‖) := by
      have heq : torusRes L z k - torusRes L z (k + ξ) =
          (((torusDisp L (k + ξ) - torusDisp L k : ℝ) : ℂ)) / (((torusDisp L k : ℂ) - z) * ((torusDisp L (k + ξ) : ℂ) - z)) := by
        unfold torusRes; push_cast; field_simp [hne1, hne2]; ring
      rw [heq, norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    rw [hsub]
    have hden_pos : 0 < ‖(torusDisp L k : ℂ) - z‖ * ‖(torusDisp L (k + ξ) : ℂ) - z‖ := mul_pos (norm_pos_iff.mpr hne1) (norm_pos_iff.mpr hne2)
    have hden_le : ‖(torusDisp L k : ℂ) - z‖ * ‖(torusDisp L (k + ξ) : ℂ) - z‖ ≤ 8 * v * (v + torusFreqNorm L ξ) := by
      calc _ ≤ (2 * v) * (4 * (v + torusFreqNorm L ξ)) := mul_le_mul hd1 hd2 (norm_nonneg _) (by positivity)
        _ = _ := by ring
    have hnum_ge : 2 * patchSMin δ * torusFreqNorm L ξ ≤ |torusDisp L (k + ξ) - torusDisp L k| :=
      hdd_ge.trans (le_abs_self _)
    have hvξ : 0 < v + torusFreqNorm L ξ := add_pos_of_pos_of_nonneg hv0 (torusFreqNorm_nonneg L ξ)
    calc (patchSMin δ / 4) * torusFreqNorm L ξ / (v * (v + torusFreqNorm L ξ))
        = (2 * patchSMin δ * torusFreqNorm L ξ) / (8 * v * (v + torusFreqNorm L ξ)) := by
          field_simp [ne_of_gt hv0, ne_of_gt hvξ]; ring
      _ ≤ |torusDisp L (k + ξ) - torusDisp L k| / (8 * v * (v + torusFreqNorm L ξ)) :=
          div_le_div_of_nonneg_right hnum_ge (mul_nonneg (mul_nonneg (by norm_num) (le_of_lt hv0)) (le_of_lt hvξ))
      _ ≤ |torusDisp L (k + ξ) - torusDisp L k| / (‖(torusDisp L k : ℂ) - z‖ * ‖(torusDisp L (k + ξ) : ℂ) - z‖) :=
          div_le_div_of_nonneg_left (abs_nonneg _) hden_pos hden_le
  rw [startF_one_sub_eq L hχ (le_of_lt ht0) hrim hA0 hfix ξ]
  have hvξ : 0 < v + torusFreqNorm L ξ := add_pos_of_pos_of_nonneg hv0 (torusFreqNorm_nonneg L ξ)
  have hsum_ge : (P.card : ℝ) * ((patchSMin δ / 4) * torusFreqNorm L ξ / (v * (v + torusFreqNorm L ξ))) ^ 2 ≤
      ∑ k : Torus3D L, ‖torusRes L z k - torusRes L z (k + ξ)‖ ^ 2 := by
    calc (P.card : ℝ) * ((patchSMin δ / 4) * torusFreqNorm L ξ / (v * (v + torusFreqNorm L ξ))) ^ 2
        = ∑ _k ∈ P, ((patchSMin δ / 4) * torusFreqNorm L ξ / (v * (v + torusFreqNorm L ξ))) ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ k ∈ P, ‖torusRes L z k - torusRes L z (k + ξ)‖ ^ 2 :=
          Finset.sum_le_sum fun k hk => pow_le_pow_left₀
            (div_nonneg (mul_nonneg (div_nonneg (le_of_lt (patchSMin_pos hδ0)) (by norm_num)) (torusFreqNorm_nonneg L ξ))
              (mul_nonneg (le_of_lt hv0) (le_of_lt hvξ))) (hpt k hk) 2
      _ ≤ ∑ k : Torus3D L, ‖torusRes L z k - torusRes L z (k + ξ)‖ ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (s := P) (t := Finset.univ) (f := fun k => ‖torusRes L z k - torusRes L z (k + ξ)‖ ^ 2)
            (Finset.subset_univ _) fun _ _ _ => sq_nonneg _
  have hmin_le : (1 / 4 : ℝ) * min 1 (torusFreqNormSq L ξ / v ^ 2) ≤ torusFreqNormSq L ξ / (v + torusFreqNorm L ξ) ^ 2 := by
    rcases le_total (torusFreqNorm L ξ) v with h | h
    · have h1 : (v + torusFreqNorm L ξ) ^ 2 ≤ (2 * v) ^ 2 := pow_le_pow_left₀ (le_of_lt hvξ) (by linarith) 2
      calc (1 / 4 : ℝ) * min 1 (torusFreqNormSq L ξ / v ^ 2) ≤ (1 / 4 : ℝ) * (torusFreqNormSq L ξ / v ^ 2) :=
            mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num)
        _ = torusFreqNormSq L ξ / (2 * v) ^ 2 := by ring
        _ ≤ torusFreqNormSq L ξ / (v + torusFreqNorm L ξ) ^ 2 :=
            div_le_div_of_nonneg_left (torusFreqNormSq_nonneg L ξ) (pow_pos hvξ 2) h1
    · have h1 : (v + torusFreqNorm L ξ) ^ 2 ≤ (2 * torusFreqNorm L ξ) ^ 2 := pow_le_pow_left₀ (le_of_lt hvξ) (by linarith) 2
      have hsq : (2 * torusFreqNorm L ξ) ^ 2 = 4 * torusFreqNormSq L ξ := by rw [mul_pow, torusFreqNorm_sq]; ring
      have hpos : 0 < torusFreqNormSq L ξ := by nlinarith [torusFreqNorm_sq L ξ]
      calc (1 / 4 : ℝ) * min 1 (torusFreqNormSq L ξ / v ^ 2) ≤ (1 / 4 : ℝ) * 1 := mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num)
        _ = torusFreqNormSq L ξ / (2 * torusFreqNorm L ξ) ^ 2 := by rw [hsq]; field_simp [ne_of_gt hpos]
        _ ≤ torusFreqNormSq L ξ / (v + torusFreqNorm L ξ) ^ 2 :=
            div_le_div_of_nonneg_left (le_of_lt hpos) (pow_pos hvξ 2) h1
  have hL3pos : (0 : ℝ) < (L : ℝ) ^ 3 := pow_pos (Nat.cast_pos.mpr (NeZero.pos L)) 3
  have halg : (1 / 2 : ℝ) * t * ‖startA χ a c t r‖ ^ 2 *
        (((L : ℝ) ^ 3)⁻¹ * (((patchR1 δ) ^ 2 / (16 * Real.pi ^ 3) * v * (L : ℝ) ^ 3) *
          ((patchSMin δ / 4) * torusFreqNorm L ξ / (v * (v + torusFreqNorm L ξ))) ^ 2)) =
      (‖startA χ a c t r‖ ^ 2 / r.im) * ((patchR1 δ) ^ 2 * (patchSMin δ) ^ 2 / (512 * Real.pi ^ 3)) *
        (torusFreqNormSq L ξ / (v + torusFreqNorm L ξ) ^ 2) := by
    simp only [div_pow, mul_pow, torusFreqNorm_sq, v, inv_eq_one_div]
    have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (NeZero.pos L)
    have hvξ' : 0 < t * r.im + torusFreqNorm L ξ := hvξ
    field_simp [ne_of_gt ht0, ne_of_gt hrim, ne_of_gt hLpos, ne_of_gt hL3pos, ne_of_gt Real.pi_pos, ne_of_gt hvξ']; ring
  calc (‖startA χ a c t r‖ ^ 2 / r.im) * ((patchR1 δ) ^ 2 * (patchSMin δ) ^ 2 / (2048 * Real.pi ^ 3)) *
          min 1 (torusFreqNormSq L ξ / v ^ 2)
      = (‖startA χ a c t r‖ ^ 2 / r.im) * ((patchR1 δ) ^ 2 * (patchSMin δ) ^ 2 / (512 * Real.pi ^ 3)) *
          ((1 / 4 : ℝ) * min 1 (torusFreqNormSq L ξ / v ^ 2)) := by ring
    _ ≤ (‖startA χ a c t r‖ ^ 2 / r.im) * ((patchR1 δ) ^ 2 * (patchSMin δ) ^ 2 / (512 * Real.pi ^ 3)) *
          (torusFreqNormSq L ξ / (v + torusFreqNorm L ξ) ^ 2) :=
        mul_le_mul_of_nonneg_left hmin_le (by positivity)
    _ = (1 / 2 : ℝ) * t * ‖startA χ a c t r‖ ^ 2 *
          (((L : ℝ) ^ 3)⁻¹ * (((patchR1 δ) ^ 2 / (16 * Real.pi ^ 3) * v * (L : ℝ) ^ 3) *
            ((patchSMin δ / 4) * torusFreqNorm L ξ / (v * (v + torusFreqNorm L ξ))) ^ 2)) := halg.symm
    _ ≤ (1 / 2 : ℝ) * t * ‖startA χ a c t r‖ ^ 2 *
          (((L : ℝ) ^ 3)⁻¹ * ((P.card : ℝ) * ((patchSMin δ / 4) * torusFreqNorm L ξ / (v * (v + torusFreqNorm L ξ))) ^ 2)) := by
        gcongr
    _ ≤ _ := by gcongr

/-- Combined two-sided bound `c_lo min(1, |ξ|²/v²) ≤ 1 - F̂(ξ) ≤ C_hi min(1, |ξ|²/v²)` for all `ξ ≠ 0`. -/
theorem startF_one_sub_two_sided (L : ℕ) [NeZero L] {C₀ δ χ E a c t : ℝ} {r : ℂ} (hC0 : 0 ≤ C₀)
    (hb0 : ∀ s : ℝ, 0 ≤ s → ‖bessel1D 0 s‖ ≤ C₀ * (1 + s) ^ (-(1 : ℝ) / 2))
    (hδ0 : 0 < δ) (hχ : χ = 0 ∨ χ = 1) (ht0 : 0 < t) (hrim : 0 < r.im) (hA0 : startA χ a c t r ≠ 0)
    (hfix : startMapL L χ E a c t r = r)
    (hu : |(startZ E a t r).re| ≤ 6 - δ) (hvr : t * r.im ≤ patchR δ / 2)
    (hL1 : 2 * Real.pi / patchR1 δ ≤ (L : ℝ)) (hL2 : 4 * Real.pi / (t * r.im) ≤ (L : ℝ))
    (hhf_half : 40 * C₀ ^ 3 * ‖startA χ a c t r‖ ^ 2 * r.im ^ (-(3 : ℝ) / 4) * (4 * t / patchR δ) ^ ((1 : ℝ) / 4) +
      24 * Real.pi * ‖startA χ a c t r‖ ^ 2 / ((L : ℝ) * t ^ 2 * r.im ^ 3) + |χ| * t * ‖r‖ ^ 2 ≤ 1 / 2)
    {ξ : Torus3D L} (hξ : ξ ≠ 0) :
    min (1 / 2) ((‖startA χ a c t r‖ ^ 2 / r.im) * ((patchR1 δ) ^ 2 * (patchSMin δ) ^ 2 / (2048 * Real.pi ^ 3))) *
        min 1 (torusFreqNormSq L ξ / (t * r.im) ^ 2) ≤
      1 - (torusDFT L (startFKernel L χ E a c t r) ξ).re ∧
    1 - (torusDFT L (startFKernel L χ E a c t r) ξ).re ≤
      max 2 (8 * (1 + χ * t * ‖r‖ ^ 2)) * min 1 (torusFreqNormSq L ξ / (t * r.im) ^ 2) := by
  refine ⟨?_, ?_⟩
  · rcases le_or_gt (torusFreqNorm L ξ) (patchR δ / 4) with hle | hgt
    · exact (mul_le_mul_of_nonneg_right (min_le_right _ _)
        (le_min (by norm_num) (div_nonneg (torusFreqNormSq_nonneg L ξ) (sq_nonneg _)))).trans
        (startF_one_sub_patch_lower_bound L hδ0 hχ ht0 hrim hA0 hfix hu hvr hL1 hL2 hle)
    · have hdiv : t / torusFreqNorm L ξ ≤ 4 * t / patchR δ := by
        rw [div_le_div_iff₀ (lt_trans (by linarith [patchR_pos hδ0]) hgt) (patchR_pos hδ0)]; nlinarith
      have hpow : (t / torusFreqNorm L ξ) ^ ((1 : ℝ) / 4) ≤ (4 * t / patchR δ) ^ ((1 : ℝ) / 4) :=
        Real.rpow_le_rpow (div_nonneg (le_of_lt ht0) (torusFreqNorm_nonneg L ξ)) hdiv (by norm_num)
      have hhf : ‖torusDFT L (startFKernel L χ E a c t r) ξ‖ ≤
          40 * C₀ ^ 3 * ‖startA χ a c t r‖ ^ 2 * r.im ^ (-(3 : ℝ) / 4) * (4 * t / patchR δ) ^ ((1 : ℝ) / 4) +
          24 * Real.pi * ‖startA χ a c t r‖ ^ 2 / ((L : ℝ) * t ^ 2 * r.im ^ 3) + |χ| * t * ‖r‖ ^ 2 :=
        (startF_high_freq_decay L hC0 hb0 hχ ht0 hrim hfix hξ).trans (by gcongr)
      have hre := ((Complex.abs_re_le_norm _).trans hhf).trans hhf_half
      have hge : (1 / 2 : ℝ) ≤ 1 - (torusDFT L (startFKernel L χ E a c t r) ξ).re := by linarith [(abs_le.mp hre).2]
      calc min (1 / 2) _ * min 1 (torusFreqNormSq L ξ / (t * r.im) ^ 2)
          ≤ (1 / 2 : ℝ) * 1 := mul_le_mul (min_le_left _ _) (min_le_left _ _)
            (le_min (by norm_num) (div_nonneg (torusFreqNormSq_nonneg L ξ) (sq_nonneg _))) (by norm_num)
        _ ≤ _ := by linarith
  · have hub := startF_one_sub_upper_bound L hχ ht0 hrim hA0 hfix ξ
    rcases le_total 1 (torusFreqNormSq L ξ / (t * r.im) ^ 2) with h | h
    · rw [min_eq_left h, mul_one]; exact (hub.trans (min_le_left _ _)).trans (le_max_left _ _)
    · rw [min_eq_right h]
      exact (hub.trans (min_le_right _ _)).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (div_nonneg (torusFreqNormSq_nonneg L ξ) (sq_nonneg _)))

/-- Homogeneous Dirichlet quadratic form `D(f) = (1/2) p² ∑_{x,y} F(x - y) |f x - f y|²`. -/
noncomputable def startDirichletForm (L : ℕ) [NeZero L] (χ E a c t : ℝ) (r : ℂ) (f : Torus3D L → ℂ) : ℝ :=
  (1 / 2 : ℝ) * (startP χ a c t r) ^ 2 * ∑ x : Torus3D L, ∑ y : Torus3D L, ‖startHKernel L χ E a c t r (x - y)‖ ^ 2 * ‖f x - f y‖ ^ 2

/-- Inverse conductance quadratic form `X(z)` on neutral charges. -/
noncomputable def startInverseForm (L : ℕ) [NeZero L] (χ E a c t : ℝ) (r : ℂ) (z : Torus3D L → ℂ) : ℝ :=
  ((L : ℝ) ^ 3)⁻¹ * ∑ ξ ∈ Finset.univ.erase (0 : Torus3D L),
    ‖torusDFT L z ξ‖ ^ 2 / ((startP χ a c t r) ^ 2 * (1 - (torusDFT L (startFKernel L χ E a c t r) ξ).re))

/-- Inverse nearest-neighbor lattice Laplacian quadratic form `Λ⁺(z)` on neutral charges. -/
noncomputable def torusInvLapForm (L : ℕ) [NeZero L] (z : Torus3D L → ℂ) : ℝ :=
  ((L : ℝ) ^ 3)⁻¹ * ∑ ξ ∈ Finset.univ.erase (0 : Torus3D L), ‖torusDFT L z ξ‖ ^ 2 / torusLapSymbol L ξ

/-- Exact Fourier diagonalization `D(f) = L⁻³ ∑_ξ p² (1 - F̂(ξ)) |f̂(ξ)|²`. -/
theorem startDirichletForm_eq_fourier (L : ℕ) [NeZero L] {χ E a c t : ℝ} {r : ℂ} (hχ : χ = 0 ∨ χ = 1) (ht0 : 0 < t)
    (hrim : 0 < r.im) (hA0 : startA χ a c t r ≠ 0) (hfix : startMapL L χ E a c t r = r) (f : Torus3D L → ℂ) :
    startDirichletForm L χ E a c t r f =
      ((L : ℝ) ^ 3)⁻¹ * ∑ ξ : Torus3D L, (startP χ a c t r) ^ 2 * (1 - (torusDFT L (startFKernel L χ E a c t r) ξ).re) * ‖torusDFT L f ξ‖ ^ 2 := by
  have hL3pos : (0 : ℝ) < (L : ℝ) ^ 3 := pow_pos (Nat.cast_pos.mpr (NeZero.pos L)) 3
  have hsumF := start_F_sum_eq_one L hχ ht0 hrim hA0 hfix
  have hdiff : ∀ u v : ℂ, ‖u - v‖ ^ 2 = ‖u‖ ^ 2 + ‖v‖ ^ 2 - 2 * (star u * v).re := fun u v => by
    simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im]; ring
  have hquad : ∑ x : Torus3D L, ∑ y : Torus3D L, ‖startHKernel L χ E a c t r (x - y)‖ ^ 2 * (star (f x) * f y).re =
      ((L : ℝ) ^ 3)⁻¹ * ∑ ξ : Torus3D L, (torusDFT L (startFKernel L χ E a c t r) ξ).re * ‖torusDFT L f ξ‖ ^ 2 := by
    have hq := congrArg Complex.re (torusCirculant_quadForm L (startFKernel L χ E a c t r) f)
    have hL3c : ((L : ℂ) ^ 3) = (((L : ℝ) ^ 3 : ℝ) : ℂ) := by push_cast; rfl
    rw [hL3c, Complex.re_ofReal_mul] at hq
    have hquad_lhs : (∑ x : Torus3D L, star (f x) * (Matrix.of (fun x y => startFKernel L χ E a c t r (x - y)) *ᵥ f) x).re =
        ∑ x : Torus3D L, ∑ y : Torus3D L, ‖startHKernel L χ E a c t r (x - y)‖ ^ 2 * (star (f x) * f y).re := by
      rw [Complex.re_sum]; refine Finset.sum_congr rfl fun x _ => ?_
      simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Finset.mul_sum, Complex.re_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [show star (f x) * (startFKernel L χ E a c t r (x - y) * f y) =
        ((‖startHKernel L χ E a c t r (x - y)‖ ^ 2 : ℝ) : ℂ) * (star (f x) * f y) by unfold startFKernel; ring,
        Complex.re_ofReal_mul]
    have hquad_rhs : (∑ ξ : Torus3D L, torusDFT L (startFKernel L χ E a c t r) ξ * ((‖torusDFT L f ξ‖ ^ 2 : ℝ) : ℂ)).re =
        ∑ ξ : Torus3D L, (torusDFT L (startFKernel L χ E a c t r) ξ).re * ‖torusDFT L f ξ‖ ^ 2 := by
      rw [Complex.re_sum]; exact Finset.sum_congr rfl fun ξ _ => by rw [mul_comm, Complex.re_ofReal_mul]; ring
    rw [hquad_lhs, hquad_rhs] at hq
    calc _ = ((L : ℝ) ^ 3)⁻¹ * ((L : ℝ) ^ 3 * ∑ x : Torus3D L, ∑ y : Torus3D L, ‖startHKernel L χ E a c t r (x - y)‖ ^ 2 * (star (f x) * f y).re) := by
          rw [inv_mul_cancel_left₀ (ne_of_gt hL3pos)]
      _ = _ := by rw [hq]
  have hsum_x : ∑ x : Torus3D L, ∑ y : Torus3D L, ‖startHKernel L χ E a c t r (x - y)‖ ^ 2 * ‖f x‖ ^ 2 = ∑ x : Torus3D L, ‖f x‖ ^ 2 := by
    refine Finset.sum_congr rfl fun x _ => ?_
    have h1 : ∑ y : Torus3D L, ‖startHKernel L χ E a c t r (x - y)‖ ^ 2 = ∑ d : Torus3D L, ‖startHKernel L χ E a c t r d‖ ^ 2 :=
      Equiv.sum_comp (Equiv.subLeft x) (fun d => ‖startHKernel L χ E a c t r d‖ ^ 2)
    rw [← Finset.sum_mul, h1, hsumF, one_mul]
  have hsum_y : ∑ x : Torus3D L, ∑ y : Torus3D L, ‖startHKernel L χ E a c t r (x - y)‖ ^ 2 * ‖f y‖ ^ 2 = ∑ y : Torus3D L, ‖f y‖ ^ 2 := by
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun y _ => ?_
    have h1 : ∑ x : Torus3D L, ‖startHKernel L χ E a c t r (x - y)‖ ^ 2 = ∑ d : Torus3D L, ‖startHKernel L χ E a c t r d‖ ^ 2 :=
      Equiv.sum_comp (Equiv.subRight y) (fun d => ‖startHKernel L χ E a c t r d‖ ^ 2)
    rw [← Finset.sum_mul, h1, hsumF, one_mul]
  have hexp : ∑ x : Torus3D L, ∑ y : Torus3D L, ‖startHKernel L χ E a c t r (x - y)‖ ^ 2 * ‖f x - f y‖ ^ 2 =
      2 * (((L : ℝ) ^ 3)⁻¹ * ∑ ξ : Torus3D L, (1 - (torusDFT L (startFKernel L χ E a c t r) ξ).re) * ‖torusDFT L f ξ‖ ^ 2) := by
    simp_rw [hdiff, mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib, hsum_x, hsum_y,
      show ∀ x y : Torus3D L, ‖startHKernel L χ E a c t r (x - y)‖ ^ 2 * (2 * (star (f x) * f y).re) =
        2 * (‖startHKernel L χ E a c t r (x - y)‖ ^ 2 * (star (f x) * f y).re) by intros; ring,
      ← Finset.mul_sum, hquad]
    have hpar : ∑ x : Torus3D L, ‖f x‖ ^ 2 = ((L : ℝ) ^ 3)⁻¹ * ∑ ξ : Torus3D L, ‖torusDFT L f ξ‖ ^ 2 := by
      rw [torusDFT_parseval L f, inv_mul_cancel_left₀ (ne_of_gt hL3pos)]
    rw [hpar]; simp_rw [sub_mul, one_mul, Finset.sum_sub_distrib]; ring
  unfold startDirichletForm; rw [hexp]
  simp_rw [show ∀ ξ : Torus3D L, (startP χ a c t r) ^ 2 * (1 - (torusDFT L (startFKernel L χ E a c t r) ξ).re) * ‖torusDFT L f ξ‖ ^ 2 =
    (startP χ a c t r) ^ 2 * ((1 - (torusDFT L (startFKernel L χ E a c t r) ξ).re) * ‖torusDFT L f ξ‖ ^ 2) by intros; ring,
    ← Finset.mul_sum]; ring

/-- Duality inequality `|⟨z, f⟩|² ≤ X(z) · D(f)` for neutral charges `∑_x z x = 0`. -/
theorem startInverseForm_dual_le (L : ℕ) [NeZero L] {χ E a c t : ℝ} {r : ℂ} (hχ : χ = 0 ∨ χ = 1) (ht0 : 0 < t)
    (hrim : 0 < r.im) (hA0 : startA χ a c t r ≠ 0) (hfix : startMapL L χ E a c t r = r)
    (hpos : ∀ ξ : Torus3D L, ξ ≠ 0 → 0 < 1 - (torusDFT L (startFKernel L χ E a c t r) ξ).re)
    {z f : Torus3D L → ℂ} (hneut : ∑ x : Torus3D L, z x = 0) :
    ‖∑ x : Torus3D L, star (z x) * f x‖ ^ 2 ≤ startInverseForm L χ E a c t r z * startDirichletForm L χ E a c t r f := by
  have hL3pos : (0 : ℝ) < (L : ℝ) ^ 3 := pow_pos (Nat.cast_pos.mpr (NeZero.pos L)) 3
  have hp2 : 0 < (startP χ a c t r) ^ 2 := pow_pos (div_pos hrim (norm_pos_iff.mpr hA0)) 2
  have hz0 : torusDFT L z 0 = 0 := by unfold torusDFT; simp [torusChar_zero_left, hneut]
  have hinner : ‖∑ x : Torus3D L, star (z x) * f x‖ ≤
      ((L : ℝ) ^ 3)⁻¹ * ∑ ξ ∈ Finset.univ.erase (0 : Torus3D L), ‖torusDFT L z ξ‖ * ‖torusDFT L f ξ‖ := by
    have hpar := torusDFT_inner_eq L z f
    have heq : ∑ x : Torus3D L, star (z x) * f x = ((L : ℂ) ^ 3)⁻¹ * ∑ ξ : Torus3D L, star (torusDFT L z ξ) * torusDFT L f ξ := by
      have hL3c : ((L : ℂ) ^ 3) ≠ 0 := pow_ne_zero 3 (Nat.cast_ne_zero.mpr (NeZero.ne L))
      rw [← hpar, inv_mul_cancel_left₀ hL3c]
    rw [heq, norm_mul, norm_inv, norm_pow, Complex.norm_natCast]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : Torus3D L)), hz0, star_zero, zero_mul, zero_add]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun ξ _ => by rw [norm_mul, norm_star])
  have hcs : (∑ ξ ∈ Finset.univ.erase (0 : Torus3D L), ‖torusDFT L z ξ‖ * ‖torusDFT L f ξ‖) ^ 2 ≤
      (∑ ξ ∈ Finset.univ.erase (0 : Torus3D L), ‖torusDFT L z ξ‖ ^ 2 / ((startP χ a c t r) ^ 2 * (1 - (torusDFT L (startFKernel L χ E a c t r) ξ).re))) *
      (∑ ξ ∈ Finset.univ.erase (0 : Torus3D L), (startP χ a c t r) ^ 2 * (1 - (torusDFT L (startFKernel L χ E a c t r) ξ).re) * ‖torusDFT L f ξ‖ ^ 2) := by
    let α : Torus3D L → ℝ := fun ξ => ‖torusDFT L z ξ‖ / Real.sqrt ((startP χ a c t r) ^ 2 * (1 - (torusDFT L (startFKernel L χ E a c t r) ξ).re))
    let β : Torus3D L → ℝ := fun ξ => Real.sqrt ((startP χ a c t r) ^ 2 * (1 - (torusDFT L (startFKernel L χ E a c t r) ξ).re)) * ‖torusDFT L f ξ‖
    have h1 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ.erase (0 : Torus3D L)) α β
    have hαβ : ∀ ξ ∈ Finset.univ.erase (0 : Torus3D L), α ξ * β ξ = ‖torusDFT L z ξ‖ * ‖torusDFT L f ξ‖ := fun ξ hξ => by
      have hp : 0 < (startP χ a c t r) ^ 2 * (1 - (torusDFT L (startFKernel L χ E a c t r) ξ).re) := mul_pos hp2 (hpos ξ (Finset.mem_erase.mp hξ).1)
      simp only [α, β]; field_simp [ne_of_gt (Real.sqrt_pos.mpr hp)]
    have hα2 : ∀ ξ ∈ Finset.univ.erase (0 : Torus3D L), α ξ ^ 2 =
        ‖torusDFT L z ξ‖ ^ 2 / ((startP χ a c t r) ^ 2 * (1 - (torusDFT L (startFKernel L χ E a c t r) ξ).re)) := fun ξ hξ => by
      have hp : 0 ≤ (startP χ a c t r) ^ 2 * (1 - (torusDFT L (startFKernel L χ E a c t r) ξ).re) := le_of_lt (mul_pos hp2 (hpos ξ (Finset.mem_erase.mp hξ).1))
      simp only [α, div_pow, Real.sq_sqrt hp]
    have hβ2 : ∀ ξ ∈ Finset.univ.erase (0 : Torus3D L), β ξ ^ 2 =
        (startP χ a c t r) ^ 2 * (1 - (torusDFT L (startFKernel L χ E a c t r) ξ).re) * ‖torusDFT L f ξ‖ ^ 2 := fun ξ hξ => by
      have hp : 0 ≤ (startP χ a c t r) ^ 2 * (1 - (torusDFT L (startFKernel L χ E a c t r) ξ).re) := le_of_lt (mul_pos hp2 (hpos ξ (Finset.mem_erase.mp hξ).1))
      simp only [β, mul_pow, Real.sq_sqrt hp]
    simpa only [Finset.sum_congr rfl hαβ, Finset.sum_congr rfl hα2, Finset.sum_congr rfl hβ2] using h1
  have hD_ge : ((L : ℝ) ^ 3)⁻¹ * ∑ ξ ∈ Finset.univ.erase (0 : Torus3D L),
        (startP χ a c t r) ^ 2 * (1 - (torusDFT L (startFKernel L χ E a c t r) ξ).re) * ‖torusDFT L f ξ‖ ^ 2 ≤
      startDirichletForm L χ E a c t r f := by
    rw [startDirichletForm_eq_fourier L hχ ht0 hrim hA0 hfix f]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg (s := Finset.univ.erase 0) (t := Finset.univ)
      (f := fun ξ => (startP χ a c t r) ^ 2 * (1 - (torusDFT L (startFKernel L χ E a c t r) ξ).re) * ‖torusDFT L f ξ‖ ^ 2)
      (Finset.erase_subset _ _) fun ξ _ _ => ?_) (by positivity)
    have hle1 : (torusDFT L (startFKernel L χ E a c t r) ξ).re ≤ 1 :=
      (le_abs_self _).trans ((Complex.abs_re_le_norm _).trans (startF_DFT_norm_le_one L hχ ht0 hrim hA0 hfix ξ))
    exact mul_nonneg (mul_nonneg (le_of_lt hp2) (by linarith)) (sq_nonneg _)
  calc ‖∑ x : Torus3D L, star (z x) * f x‖ ^ 2
      ≤ (((L : ℝ) ^ 3)⁻¹ * ∑ ξ ∈ Finset.univ.erase (0 : Torus3D L), ‖torusDFT L z ξ‖ * ‖torusDFT L f ξ‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hinner 2
    _ = ((L : ℝ) ^ 3)⁻¹ * (((L : ℝ) ^ 3)⁻¹ * (∑ ξ ∈ Finset.univ.erase (0 : Torus3D L), ‖torusDFT L z ξ‖ * ‖torusDFT L f ξ‖) ^ 2) := by ring
    _ ≤ startInverseForm L χ E a c t r z * (((L : ℝ) ^ 3)⁻¹ * ∑ ξ ∈ Finset.univ.erase (0 : Torus3D L),
          (startP χ a c t r) ^ 2 * (1 - (torusDFT L (startFKernel L χ E a c t r) ξ).re) * ‖torusDFT L f ξ‖ ^ 2) := by
        unfold startInverseForm
        calc _ ≤ ((L : ℝ) ^ 3)⁻¹ * (((L : ℝ) ^ 3)⁻¹ * ((∑ ξ ∈ Finset.univ.erase (0 : Torus3D L),
                ‖torusDFT L z ξ‖ ^ 2 / ((startP χ a c t r) ^ 2 * (1 - (torusDFT L (startFKernel L χ E a c t r) ξ).re))) *
              (∑ ξ ∈ Finset.univ.erase (0 : Torus3D L),
                (startP χ a c t r) ^ 2 * (1 - (torusDFT L (startFKernel L χ E a c t r) ξ).re) * ‖torusDFT L f ξ‖ ^ 2))) := by gcongr
          _ = _ := by ring
    _ ≤ startInverseForm L χ E a c t r z * startDirichletForm L χ E a c t r f :=
        mul_le_mul_of_nonneg_left hD_ge (mul_nonneg (by positivity) (Finset.sum_nonneg fun ξ hξ =>
          div_nonneg (sq_nonneg _) (le_of_lt (mul_pos hp2 (hpos ξ (Finset.mem_erase.mp hξ).1)))))

/-- Broad two-sided comparison `X(z) ≍ ‖z‖₂² + (t Im r)² Λ⁺(z)` on neutral charges. -/
theorem start_comparison_broad (L : ℕ) [NeZero L] {χ E a c t c_lo C_hi : ℝ} {r : ℂ}
    (ht0 : 0 < t) (hrim : 0 < r.im) (hA0 : startA χ a c t r ≠ 0) (hc_lo : 0 < c_lo) (hC_hi : 0 < C_hi)
    (hbounds : ∀ ξ : Torus3D L, ξ ≠ 0 →
      c_lo * min 1 (torusFreqNormSq L ξ / (t * r.im) ^ 2) ≤ 1 - (torusDFT L (startFKernel L χ E a c t r) ξ).re ∧
      1 - (torusDFT L (startFKernel L χ E a c t r) ξ).re ≤ C_hi * min 1 (torusFreqNormSq L ξ / (t * r.im) ^ 2))
    {z : Torus3D L → ℂ} (hneut : ∑ x : Torus3D L, z x = 0) :
    (1 / (2 * C_hi * (startP χ a c t r) ^ 2)) * (∑ x : Torus3D L, ‖z x‖ ^ 2 + (4 / Real.pi ^ 2) * (t * r.im) ^ 2 * torusInvLapForm L z) ≤
      startInverseForm L χ E a c t r z ∧
    startInverseForm L χ E a c t r z ≤
      (1 / (c_lo * (startP χ a c t r) ^ 2)) * (∑ x : Torus3D L, ‖z x‖ ^ 2 + (t * r.im) ^ 2 * torusInvLapForm L z) := by
  have hL3pos : (0 : ℝ) < (L : ℝ) ^ 3 := pow_pos (Nat.cast_pos.mpr (NeZero.pos L)) 3
  have hp2 : 0 < (startP χ a c t r) ^ 2 := pow_pos (div_pos hrim (norm_pos_iff.mpr hA0)) 2
  have hv2 : 0 < (t * r.im) ^ 2 := pow_pos (mul_pos ht0 hrim) 2
  have hz0 : torusDFT L z 0 = 0 := by unfold torusDFT; simp [torusChar_zero_left, hneut]
  have hpar : ∑ x : Torus3D L, ‖z x‖ ^ 2 = ((L : ℝ) ^ 3)⁻¹ * ∑ ξ ∈ Finset.univ.erase (0 : Torus3D L), ‖torusDFT L z ξ‖ ^ 2 := by
    have h1 := torusDFT_parseval L z
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : Torus3D L)), hz0, norm_zero, zero_pow (by norm_num), zero_add] at h1
    rw [h1, inv_mul_cancel_left₀ (ne_of_gt hL3pos)]
  refine ⟨?_, ?_⟩
  · have hpt : ∀ ξ ∈ Finset.univ.erase (0 : Torus3D L),
        (1 / (2 * C_hi * (startP χ a c t r) ^ 2)) * (‖torusDFT L z ξ‖ ^ 2 + (4 / Real.pi ^ 2) * (t * r.im) ^ 2 * (‖torusDFT L z ξ‖ ^ 2 / torusLapSymbol L ξ)) ≤
          ‖torusDFT L z ξ‖ ^ 2 / ((startP χ a c t r) ^ 2 * (1 - (torusDFT L (startFKernel L χ E a c t r) ξ).re)) := fun ξ hξ => by
      have hne : ξ ≠ 0 := (Finset.mem_erase.mp hξ).1
      have hfn : 0 < torusFreqNormSq L ξ := torusFreqNormSq_pos_of_ne_zero L hne
      have hlap := torusLapSymbol_bounds L ξ
      have hlap_pos : 0 < torusLapSymbol L ξ := lt_of_lt_of_le (mul_pos (by positivity) hfn) hlap.1
      have hsym_pos : 0 < 1 - (torusDFT L (startFKernel L χ E a c t r) ξ).re :=
        lt_of_lt_of_le (mul_pos hc_lo (lt_min (by norm_num) (div_pos hfn hv2))) (hbounds ξ hne).1
      have h4pi : (4 / Real.pi ^ 2) / torusLapSymbol L ξ ≤ (torusFreqNormSq L ξ)⁻¹ := by
        rw [div_le_iff₀ hlap_pos, inv_mul_eq_div, le_div_iff₀ hfn]; linarith [hlap.1]
      have hmin_inv : (1 / 2 : ℝ) * (1 + (t * r.im) ^ 2 / torusFreqNormSq L ξ) ≤ (min 1 (torusFreqNormSq L ξ / (t * r.im) ^ 2))⁻¹ := by
        rcases le_total 1 (torusFreqNormSq L ξ / (t * r.im) ^ 2) with h | h
        · rw [min_eq_left h, inv_one]; have : (t * r.im) ^ 2 / torusFreqNormSq L ξ ≤ 1 := by rw [div_le_one hfn]; rwa [one_le_div hv2] at h
          linarith
        · rw [min_eq_right h, inv_div]; have : 1 ≤ (t * r.im) ^ 2 / torusFreqNormSq L ξ := by rw [one_le_div hfn]; rwa [div_le_one hv2] at h
          linarith
      have hinv : 1 / (2 * C_hi * (startP χ a c t r) ^ 2) * (1 + (4 / Real.pi ^ 2) * (t * r.im) ^ 2 / torusLapSymbol L ξ) ≤
          ((startP χ a c t r) ^ 2 * (1 - (torusDFT L (startFKernel L χ E a c t r) ξ).re))⁻¹ := by
        have h1 : (4 / Real.pi ^ 2) * (t * r.im) ^ 2 / torusLapSymbol L ξ ≤ (t * r.im) ^ 2 / torusFreqNormSq L ξ := by
          rw [show (4 / Real.pi ^ 2) * (t * r.im) ^ 2 / torusLapSymbol L ξ = (t * r.im) ^ 2 * ((4 / Real.pi ^ 2) / torusLapSymbol L ξ) by ring,
            div_eq_mul_inv]; exact mul_le_mul_of_nonneg_left h4pi (le_of_lt hv2)
        have h2 : (C_hi * min 1 (torusFreqNormSq L ξ / (t * r.im) ^ 2))⁻¹ ≤ (1 - (torusDFT L (startFKernel L χ E a c t r) ξ).re)⁻¹ :=
          inv_anti₀ hsym_pos (hbounds ξ hne).2
        rw [mul_inv] at h2 ⊢
        calc 1 / (2 * C_hi * (startP χ a c t r) ^ 2) * (1 + (4 / Real.pi ^ 2) * (t * r.im) ^ 2 / torusLapSymbol L ξ)
            = ((startP χ a c t r) ^ 2)⁻¹ * (C_hi⁻¹ * ((1 / 2 : ℝ) * (1 + (4 / Real.pi ^ 2) * (t * r.im) ^ 2 / torusLapSymbol L ξ))) := by
              field_simp [ne_of_gt hC_hi, ne_of_gt hp2]
          _ ≤ ((startP χ a c t r) ^ 2)⁻¹ * (C_hi⁻¹ * ((1 / 2 : ℝ) * (1 + (t * r.im) ^ 2 / torusFreqNormSq L ξ))) := by gcongr
          _ ≤ ((startP χ a c t r) ^ 2)⁻¹ * (C_hi⁻¹ * (min 1 (torusFreqNormSq L ξ / (t * r.im) ^ 2))⁻¹) := by gcongr
          _ ≤ ((startP χ a c t r) ^ 2)⁻¹ * (1 - (torusDFT L (startFKernel L χ E a c t r) ξ).re)⁻¹ := by gcongr
      calc _ = ‖torusDFT L z ξ‖ ^ 2 * (1 / (2 * C_hi * (startP χ a c t r) ^ 2) * (1 + (4 / Real.pi ^ 2) * (t * r.im) ^ 2 / torusLapSymbol L ξ)) := by ring
        _ ≤ ‖torusDFT L z ξ‖ ^ 2 * ((startP χ a c t r) ^ 2 * (1 - (torusDFT L (startFKernel L χ E a c t r) ξ).re))⁻¹ :=
          mul_le_mul_of_nonneg_left hinv (sq_nonneg _)
        _ = _ := by rw [div_eq_mul_inv]
    have hsum := Finset.sum_le_sum hpt
    rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
    unfold startInverseForm torusInvLapForm; rw [hpar]
    have hmul := mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr (le_of_lt hL3pos))
    linarith
  · have hpt : ∀ ξ ∈ Finset.univ.erase (0 : Torus3D L),
        ‖torusDFT L z ξ‖ ^ 2 / ((startP χ a c t r) ^ 2 * (1 - (torusDFT L (startFKernel L χ E a c t r) ξ).re)) ≤
          (1 / (c_lo * (startP χ a c t r) ^ 2)) * (‖torusDFT L z ξ‖ ^ 2 + (t * r.im) ^ 2 * (‖torusDFT L z ξ‖ ^ 2 / torusLapSymbol L ξ)) := fun ξ hξ => by
      have hne : ξ ≠ 0 := (Finset.mem_erase.mp hξ).1
      have hfn : 0 < torusFreqNormSq L ξ := torusFreqNormSq_pos_of_ne_zero L hne
      have hlap := torusLapSymbol_bounds L ξ
      have hlap_pos : 0 < torusLapSymbol L ξ := lt_of_lt_of_le (mul_pos (by positivity) hfn) hlap.1
      have hmin_pos : 0 < min 1 (torusFreqNormSq L ξ / (t * r.im) ^ 2) := lt_min (by norm_num) (div_pos hfn hv2)
      have hinv1 : (1 - (torusDFT L (startFKernel L χ E a c t r) ξ).re)⁻¹ ≤ (c_lo * min 1 (torusFreqNormSq L ξ / (t * r.im) ^ 2))⁻¹ :=
        inv_anti₀ (mul_pos hc_lo hmin_pos) (hbounds ξ hne).1
      have hmin_inv : (min 1 (torusFreqNormSq L ξ / (t * r.im) ^ 2))⁻¹ ≤ 1 + (t * r.im) ^ 2 / torusLapSymbol L ξ := by
        have hlap_le : (t * r.im) ^ 2 / torusFreqNormSq L ξ ≤ (t * r.im) ^ 2 / torusLapSymbol L ξ :=
          div_le_div_of_nonneg_left (le_of_lt hv2) hlap_pos hlap.2
        rcases le_total 1 (torusFreqNormSq L ξ / (t * r.im) ^ 2) with h | h
        · rw [min_eq_left h, inv_one]; linarith [div_nonneg (le_of_lt hv2) (le_of_lt hlap_pos)]
        · rw [min_eq_right h, inv_div]; linarith
      rw [div_eq_mul_inv, mul_inv]
      calc ‖torusDFT L z ξ‖ ^ 2 * (((startP χ a c t r) ^ 2)⁻¹ * (1 - (torusDFT L (startFKernel L χ E a c t r) ξ).re)⁻¹)
          ≤ ‖torusDFT L z ξ‖ ^ 2 * (((startP χ a c t r) ^ 2)⁻¹ * (c_lo⁻¹ * (1 + (t * r.im) ^ 2 / torusLapSymbol L ξ))) := by
            gcongr; exact hinv1.trans (by rw [mul_inv]; gcongr)
        _ = (1 / (c_lo * (startP χ a c t r) ^ 2)) * (‖torusDFT L z ξ‖ ^ 2 + (t * r.im) ^ 2 * (‖torusDFT L z ξ‖ ^ 2 / torusLapSymbol L ξ)) := by
            field_simp [ne_of_gt hc_lo, ne_of_gt hp2, ne_of_gt hlap_pos]
    have hsum := Finset.sum_le_sum hpt
    rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
    unfold startInverseForm torusInvLapForm; rw [hpar]
    have hmul := mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr (le_of_lt hL3pos))
    linarith

/-- Sharp Comparison Form `(A)`: `X(z) ≤ (1 + t^k) p⁻² ‖z‖₂² + C_J t Λ⁺(z)` for every fixed `0 < k < 1/8`. -/
theorem start_comparison_form_A (L : ℕ) [NeZero L] {χ E a c t k c_lo : ℝ} {r : ℂ}
    (ht0 : 0 < t) (ht1 : t ≤ 1) (hrim : 0 < r.im) (hA0 : startA χ a c t r ≠ 0) (hc_lo : 0 < c_lo)
    (hhf : ∀ ξ : Torus3D L, Real.sqrt t ≤ torusFreqNorm L ξ →
      (torusDFT L (startFKernel L χ E a c t r) ξ).re ≤ min (1 / 2) (t ^ k / 2))
    (hlo : ∀ ξ : Torus3D L, ξ ≠ 0 → torusFreqNorm L ξ < Real.sqrt t →
      c_lo * min 1 (torusFreqNormSq L ξ / (t * r.im) ^ 2) ≤ 1 - (torusDFT L (startFKernel L χ E a c t r) ξ).re)
    {z : Torus3D L → ℂ} (hneut : ∑ x : Torus3D L, z x = 0) :
    startInverseForm L χ E a c t r z ≤
      (1 + t ^ k) * (startP χ a c t r)⁻¹ ^ 2 * (∑ x : Torus3D L, ‖z x‖ ^ 2) +
      ((1 + r.im ^ 2) / (c_lo * (startP χ a c t r) ^ 2)) * t * torusInvLapForm L z := by
  have hL3pos : (0 : ℝ) < (L : ℝ) ^ 3 := pow_pos (Nat.cast_pos.mpr (NeZero.pos L)) 3
  have hp2 : 0 < (startP χ a c t r) ^ 2 := pow_pos (div_pos hrim (norm_pos_iff.mpr hA0)) 2
  have hv2 : 0 < (t * r.im) ^ 2 := pow_pos (mul_pos ht0 hrim) 2
  have hz0 : torusDFT L z 0 = 0 := by unfold torusDFT; simp [torusChar_zero_left, hneut]
  have hpar : ∑ x : Torus3D L, ‖z x‖ ^ 2 = ((L : ℝ) ^ 3)⁻¹ * ∑ ξ ∈ Finset.univ.erase (0 : Torus3D L), ‖torusDFT L z ξ‖ ^ 2 := by
    have h1 := torusDFT_parseval L z
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : Torus3D L)), hz0, norm_zero, zero_pow (by norm_num), zero_add] at h1
    rw [h1, inv_mul_cancel_left₀ (ne_of_gt hL3pos)]
  have hpt : ∀ ξ ∈ Finset.univ.erase (0 : Torus3D L),
      ‖torusDFT L z ξ‖ ^ 2 / ((startP χ a c t r) ^ 2 * (1 - (torusDFT L (startFKernel L χ E a c t r) ξ).re)) ≤
        (1 + t ^ k) * (startP χ a c t r)⁻¹ ^ 2 * ‖torusDFT L z ξ‖ ^ 2 +
        ((1 + r.im ^ 2) / (c_lo * (startP χ a c t r) ^ 2)) * t * (‖torusDFT L z ξ‖ ^ 2 / torusLapSymbol L ξ) := fun ξ hξ => by
    have hne : ξ ≠ 0 := (Finset.mem_erase.mp hξ).1
    have hfn : 0 < torusFreqNormSq L ξ := torusFreqNormSq_pos_of_ne_zero L hne
    have hlap := torusLapSymbol_bounds L ξ
    have hlap_pos : 0 < torusLapSymbol L ξ := lt_of_lt_of_le (mul_pos (by positivity) hfn) hlap.1
    rcases le_or_gt (Real.sqrt t) (torusFreqNorm L ξ) with hhigh | hlow
    · set α : ℝ := (torusDFT L (startFKernel L χ E a c t r) ξ).re
      have hα := hhf ξ hhigh
      have h1α : 0 < 1 - α := by linarith [le_trans hα (min_le_left _ _)]
      have hinv_le : (1 - α)⁻¹ ≤ 1 + t ^ k := by
        rcases le_total α 0 with hα0 | hα0
        · exact (inv_le_one_of_one_le₀ (by linarith)).trans (by linarith [Real.rpow_nonneg (le_of_lt ht0) k])
        · have hα_half : α ≤ 1 / 2 := le_trans hα (min_le_left _ _)
          have hα_tk : 2 * α ≤ t ^ k := by linarith [le_trans hα (min_le_right _ _)]
          have hprod : 1 ≤ (1 + 2 * α) * (1 - α) := by nlinarith
          have h1 : (1 - α)⁻¹ ≤ 1 + 2 * α := (inv_le_iff_one_le_mul₀ h1α).mpr hprod
          linarith
      have hfirst : ‖torusDFT L z ξ‖ ^ 2 / ((startP χ a c t r) ^ 2 * (1 - α)) ≤ (1 + t ^ k) * (startP χ a c t r)⁻¹ ^ 2 * ‖torusDFT L z ξ‖ ^ 2 := by
        rw [div_eq_mul_inv, mul_inv, inv_pow]
        calc ‖torusDFT L z ξ‖ ^ 2 * (((startP χ a c t r) ^ 2)⁻¹ * (1 - α)⁻¹)
            ≤ ‖torusDFT L z ξ‖ ^ 2 * (((startP χ a c t r) ^ 2)⁻¹ * (1 + t ^ k)) := by gcongr
          _ = _ := by ring
      exact hfirst.trans (le_add_of_nonneg_right (by positivity))
    · have hfn_lt : torusFreqNormSq L ξ < t := by
        have h1 : (torusFreqNorm L ξ) ^ 2 < (Real.sqrt t) ^ 2 := sq_lt_sq' (by linarith [Real.sqrt_nonneg t, torusFreqNorm_nonneg L ξ]) hlow
        rwa [torusFreqNorm_sq, Real.sq_sqrt (le_of_lt ht0)] at h1
      have hlap_le_t : torusLapSymbol L ξ ≤ t := le_trans hlap.2 (le_of_lt hfn_lt)
      have hmin_pos : 0 < min 1 (torusFreqNormSq L ξ / (t * r.im) ^ 2) := lt_min (by norm_num) (div_pos hfn hv2)
      have hinv1 : (1 - (torusDFT L (startFKernel L χ E a c t r) ξ).re)⁻¹ ≤ (c_lo * min 1 (torusFreqNormSq L ξ / (t * r.im) ^ 2))⁻¹ :=
        inv_anti₀ (mul_pos hc_lo hmin_pos) (hlo ξ hne hlow)
      have hmin_inv : (min 1 (torusFreqNormSq L ξ / (t * r.im) ^ 2))⁻¹ ≤ (1 + r.im ^ 2) * t / torusLapSymbol L ξ := by
        have h1 : 1 ≤ t / torusLapSymbol L ξ := (one_le_div hlap_pos).mpr hlap_le_t
        have h2 : (t * r.im) ^ 2 / torusFreqNormSq L ξ ≤ r.im ^ 2 * t / torusLapSymbol L ξ := by
          have ht2 : t ^ 2 ≤ t := by nlinarith
          calc (t * r.im) ^ 2 / torusFreqNormSq L ξ ≤ (t * r.im) ^ 2 / torusLapSymbol L ξ := div_le_div_of_nonneg_left (le_of_lt hv2) hlap_pos hlap.2
            _ = t ^ 2 * r.im ^ 2 / torusLapSymbol L ξ := by ring
            _ ≤ t * r.im ^ 2 / torusLapSymbol L ξ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ht2 (sq_nonneg _)) (le_of_lt hlap_pos)
            _ = r.im ^ 2 * t / torusLapSymbol L ξ := by ring
        rcases le_total 1 (torusFreqNormSq L ξ / (t * r.im) ^ 2) with h | h
        · rw [min_eq_left h, inv_one]; calc (1 : ℝ) ≤ t / torusLapSymbol L ξ := h1
            _ ≤ (1 + r.im ^ 2) * t / torusLapSymbol L ξ := div_le_div_of_nonneg_right (by nlinarith [sq_nonneg r.im]) (le_of_lt hlap_pos)
        · rw [min_eq_right h, inv_div]; calc (t * r.im) ^ 2 / torusFreqNormSq L ξ ≤ r.im ^ 2 * t / torusLapSymbol L ξ := h2
            _ ≤ (1 + r.im ^ 2) * t / torusLapSymbol L ξ := div_le_div_of_nonneg_right (by nlinarith) (le_of_lt hlap_pos)
      have hsecond : ‖torusDFT L z ξ‖ ^ 2 / ((startP χ a c t r) ^ 2 * (1 - (torusDFT L (startFKernel L χ E a c t r) ξ).re)) ≤
          ((1 + r.im ^ 2) / (c_lo * (startP χ a c t r) ^ 2)) * t * (‖torusDFT L z ξ‖ ^ 2 / torusLapSymbol L ξ) := by
        rw [div_eq_mul_inv, mul_inv]
        calc ‖torusDFT L z ξ‖ ^ 2 * (((startP χ a c t r) ^ 2)⁻¹ * (1 - (torusDFT L (startFKernel L χ E a c t r) ξ).re)⁻¹)
            ≤ ‖torusDFT L z ξ‖ ^ 2 * (((startP χ a c t r) ^ 2)⁻¹ * (c_lo⁻¹ * ((1 + r.im ^ 2) * t / torusLapSymbol L ξ))) := by
              gcongr; exact hinv1.trans (by rw [mul_inv]; gcongr)
          _ = ((1 + r.im ^ 2) / (c_lo * (startP χ a c t r) ^ 2)) * t * (‖torusDFT L z ξ‖ ^ 2 / torusLapSymbol L ξ) := by
              field_simp [ne_of_gt hc_lo, ne_of_gt hp2, ne_of_gt hlap_pos]
      exact hsecond.trans (le_add_of_nonneg_left (by positivity))
  have hsum := Finset.sum_le_sum hpt
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum
  unfold startInverseForm torusInvLapForm; rw [hpar]
  have hmul := mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr (le_of_lt hL3pos))
  linarith

/-- End-to-end sharp Comparison Form `(A)` directly from the Bessel bound `hb0`. -/
theorem start_comparison_form_A_complete (L : ℕ) [NeZero L] {C₀ δ χ E a c t k : ℝ} {r : ℂ} (hC0 : 0 ≤ C₀)
    (hb0 : ∀ s : ℝ, 0 ≤ s → ‖bessel1D 0 s‖ ≤ C₀ * (1 + s) ^ (-(1 : ℝ) / 2))
    (hδ0 : 0 < δ) (hχ : χ = 0 ∨ χ = 1) (ht0 : 0 < t) (ht1 : t ≤ 1) (hrim : 0 < r.im) (hA0 : startA χ a c t r ≠ 0)
    (hfix : startMapL L χ E a c t r = r)
    (hu : |(startZ E a t r).re| ≤ 6 - δ) (hvr : t * r.im ≤ patchR δ / 2)
    (hL1 : 2 * Real.pi / patchR1 δ ≤ (L : ℝ)) (hL2 : 4 * Real.pi / (t * r.im) ≤ (L : ℝ))
    (ht_patch : Real.sqrt t ≤ patchR δ / 4)
    (hhf_cap : 40 * C₀ ^ 3 * ‖startA χ a c t r‖ ^ 2 * r.im ^ (-(3 : ℝ) / 4) * t ^ ((1 : ℝ) / 8) +
      24 * Real.pi * ‖startA χ a c t r‖ ^ 2 / ((L : ℝ) * t ^ 2 * r.im ^ 3) + |χ| * t * ‖r‖ ^ 2 ≤ min (1 / 2) (t ^ k / 2))
    {z : Torus3D L → ℂ} (hneut : ∑ x : Torus3D L, z x = 0) :
    startInverseForm L χ E a c t r z ≤
      (1 + t ^ k) * (startP χ a c t r)⁻¹ ^ 2 * (∑ x : Torus3D L, ‖z x‖ ^ 2) +
      ((1 + r.im ^ 2) / (((‖startA χ a c t r‖ ^ 2 / r.im) * ((patchR1 δ) ^ 2 * (patchSMin δ) ^ 2 / (2048 * Real.pi ^ 3))) *
        (startP χ a c t r) ^ 2)) * t * torusInvLapForm L z := by
  let c_lo : ℝ := (‖startA χ a c t r‖ ^ 2 / r.im) * ((patchR1 δ) ^ 2 * (patchSMin δ) ^ 2 / (2048 * Real.pi ^ 3))
  have hc_lo : 0 < c_lo := by
    have hApos : 0 < ‖startA χ a c t r‖ := norm_pos_iff.mpr hA0
    have h1 := patchR1_pos hδ0; have h2 := patchSMin_pos hδ0; positivity
  exact start_comparison_form_A L ht0 ht1 hrim hA0 hc_lo
    (fun ξ hξ => ((le_abs_self _).trans ((Complex.abs_re_le_norm _).trans
      (startF_high_freq_decay_sqrt L hC0 hb0 hχ ht0 hrim hfix hξ))).trans hhf_cap)
    (fun ξ _ hξ => startF_one_sub_patch_lower_bound L hδ0 hχ ht0 hrim hA0 hfix hu hvr hL1 hL2 (le_trans (le_of_lt hξ) ht_patch))
    hneut

end Anderson3D.FreeStart
