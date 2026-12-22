import Anderson3D.MomTimeIface
import Anderson3D.MsdProduct
import Anderson3D.CauchyFlowPlanch

/-!
# Time transfer: the time average of the second moment

For a Hermitian matrix `H` and a real diagonal `X`:

* `planch_hs`: `∫₀^∞ e^{-2 s v} ‖[X,[X, e^{-i v H} F(H)]]‖₂² dv
  = (2π)⁻¹ ∫ ‖[X,[X, F(H) (H - E - i s)⁻¹]]‖₂² dE` (entrywise Plancherel, in `ℝ≥0∞`).
* `avg_bound`: if `G F = F`, `|F| ≤ pF`, `|G| ≤ pG` and `s T ≤ 1`, then
  `T ‖[X,[X, e^{-i T H} F(H)]]‖₂² ≤ 16 e² / π (pF² ∫ ‖[X,[X, G(H) R_s(E)]]‖₂² + pG² ∫ ‖[X,[X, F(H) R_s(E)]]‖₂²)`.
-/

set_option linter.unusedSectionVars false

namespace Anderson3D.MomTime

open Finset Matrix MeasureTheory AndersonTools.Traces Anderson3D.Msd Anderson3D.Damp
open scoped BigOperators ComplexOrder

noncomputable section

variable {n : Type*} [Fintype n] [DecidableEq n] {H : Matrix n n ℂ} (hH : H.IsHermitian) (X : n → ℝ)

/-- The coefficients `U a k F(λ_k) conj (U b k)`. -/
def cf (F : ℝ → ℂ) (a b k : n) : ℂ := Um hH a k * F (hH.eigenvalues k) * star (Um hH b k)

lemma fres_apply (F : ℝ → ℂ) (s E : ℝ) (a b : n) :
    fres hH F s E a b = ∑ k, cf hH F a b k * ((hH.eigenvalues k : ℂ) - E - Complex.I * s)⁻¹ := by
  rw [fres, fn_apply]
  refine sum_congr rfl fun k _ => ?_
  rw [cf, show ((hH.eigenvalues k : ℂ) - E - Complex.I * s) = (hH.eigenvalues k : ℂ) - (E + s * Complex.I) by ring]
  ring

lemma fev_apply (F : ℝ → ℂ) (v : ℝ) (a b : n) :
    fev hH F v a b = ∑ k, cf hH F a b k * Complex.exp (-(Complex.I * v) * hH.eigenvalues k) := by
  rw [fev, fn_apply]
  refine sum_congr rfl fun k _ => ?_
  rw [cf, show (-(Complex.I * v) * hH.eigenvalues k : ℂ) = -(Complex.I * ((v * hH.eigenvalues k : ℝ) : ℂ)) by
    push_cast; ring]
  ring

lemma hs2_nonneg (A : Matrix n n ℂ) : 0 ≤ hs2 X A := hsNormSq_nonneg _

lemma hs2_fres (F : ℝ → ℂ) (s E : ℝ) : hs2 X (fres hH F s E)
    = ∑ a, ∑ b, (X a - X b) ^ 4 * ‖∑ k, cf hH F a b k * ((hH.eigenvalues k : ℂ) - E - Complex.I * s)⁻¹‖ ^ 2 := by
  rw [hs2_eq]
  simp only [fres_apply]

lemma exp_hs2_fev (F : ℝ → ℂ) (s v : ℝ) : Real.exp (-(2 * s * v)) * hs2 X (fev hH F v)
    = ∑ a, ∑ b, (X a - X b) ^ 4 * (Real.exp (-(2 * s * v)) *
      ‖∑ k, cf hH F a b k * Complex.exp (-(Complex.I * v) * hH.eigenvalues k)‖ ^ 2) := by
  rw [hs2_eq, Finset.mul_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  refine sum_congr rfl fun b _ => ?_
  rw [fev_apply]
  ring

lemma int_fres {s : ℝ} (hs : 0 < s) (F : ℝ → ℂ) : Integrable fun E : ℝ => hs2 X (fres hH F s E) := by
  simp only [hs2_fres]
  exact integrable_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ =>
    (CauchyFlow.planch (cf hH F a b) hH.eigenvalues hs).1.const_mul _

lemma int_fev {s : ℝ} (hs : 0 < s) (F : ℝ → ℂ) :
    Integrable (fun v : ℝ => Real.exp (-(2 * s * v)) * hs2 X (fev hH F v)) (volume.restrict (Set.Ioi 0)) := by
  simp only [exp_hs2_fev]
  exact integrable_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ =>
    Integrable.const_mul (CauchyFlow.planch (cf hH F a b) hH.eigenvalues hs).2.1 _

/-- **Plancherel for the second moment.** -/
theorem planch_hs {s : ℝ} (hs : 0 < s) (F : ℝ → ℂ) :
    ∫⁻ v in Set.Ioi 0, ENNReal.ofReal (Real.exp (-(2 * s * v)) * hs2 X (fev hH F v))
      = ENNReal.ofReal ((2 * Real.pi)⁻¹) * ∫⁻ E, ENNReal.ofReal (hs2 X (fres hH F s E)) := by
  have P := fun a b => CauchyFlow.planch (cf hH F a b) hH.eigenvalues hs
  have J : ∫ E, hs2 X (fres hH F s E)
      = 2 * Real.pi * ∫ v in Set.Ioi 0, Real.exp (-(2 * s * v)) * hs2 X (fev hH F v) := by
    simp only [hs2_fres, exp_hs2_fev]
    rw [integral_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ => (P a b).1.const_mul _,
      integral_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ => Integrable.const_mul (P a b).2.1 _,
      Finset.mul_sum]
    refine sum_congr rfl fun a _ => ?_
    rw [integral_finsetSum _ fun b _ => (P a b).1.const_mul _,
      integral_finsetSum _ fun b _ => Integrable.const_mul (P a b).2.1 _, Finset.mul_sum]
    refine sum_congr rfl fun b _ => ?_
    rw [integral_const_mul, integral_const_mul, (P a b).2.2]
    ring
  have n1 : 0 ≤ᵐ[volume.restrict (Set.Ioi 0)] fun v : ℝ => Real.exp (-(2 * s * v)) * hs2 X (fev hH F v) :=
    Filter.Eventually.of_forall fun v => mul_nonneg (Real.exp_pos _).le (hs2_nonneg X _)
  have n2 : 0 ≤ᵐ[volume] fun E : ℝ => hs2 X (fres hH F s E) :=
    Filter.Eventually.of_forall fun E => hs2_nonneg X _
  have hp : (0 : ℝ) ≤ (2 * Real.pi)⁻¹ := by positivity
  have hq : (2 * Real.pi) ≠ 0 := by positivity
  rw [← ofReal_integral_eq_lintegral_ofReal (int_fev hH X hs F) n1,
    ← ofReal_integral_eq_lintegral_ofReal (int_fres hH X hs F) n2, J, ← ENNReal.ofReal_mul hp, ← mul_assoc,
    inv_mul_cancel₀ hq, one_mul]

lemma norm_exp_negI (r : ℝ) : ‖Complex.exp (-(Complex.I * (r : ℂ)))‖ = 1 := by
  rw [show -(Complex.I * (r : ℂ)) = ((-r : ℝ) : ℂ) * Complex.I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

lemma opNormLe_fev {F : ℝ → ℂ} {p : ℝ} (hp : 0 ≤ p) (hFb : ∀ x, ‖F x‖ ≤ p) (v : ℝ) :
    OpNormLe (fev hH F v) p := by
  rw [fev]
  refine opNormLe_fn hH hp fun k => ?_
  rw [norm_mul, norm_exp_negI, one_mul]
  exact hFb _

lemma fev_split {F G : ℝ → ℂ} (hGF : ∀ x, G x * F x = F x) (T v : ℝ) :
    fev hH F v * fev hH G (T - v) = fev hH F T := by
  rw [fev, fev, fn_mul, fev]
  congr 1
  funext x
  calc Complex.exp (-(Complex.I * ((v * x : ℝ) : ℂ))) * F x * (Complex.exp (-(Complex.I * (((T - v) * x : ℝ) : ℂ)))
        * G x) = Complex.exp (-(Complex.I * ((v * x : ℝ) : ℂ)) + -(Complex.I * (((T - v) * x : ℝ) : ℂ)))
          * (G x * F x) := by rw [Complex.exp_add]; ring
    _ = Complex.exp (-(Complex.I * ((T * x : ℝ) : ℂ))) * F x := by
          rw [hGF, show -(Complex.I * ((v * x : ℝ) : ℂ)) + -(Complex.I * (((T - v) * x : ℝ) : ℂ))
            = -(Complex.I * ((T * x : ℝ) : ℂ)) by push_cast; ring]

lemma pt_bound {T pF pG : ℝ} {F G : ℝ → ℂ} (hGF : ∀ x, G x * F x = F x) (hFb : ∀ x, ‖F x‖ ≤ pF)
    (hGb : ∀ x, ‖G x‖ ≤ pG) (v : ℝ) :
    hs2 X (fev hH F T) ≤ 32 * (pF ^ 2 * hs2 X (fev hH G (T - v)) + pG ^ 2 * hs2 X (fev hH F v)) := by
  have hpF : 0 ≤ pF := (norm_nonneg _).trans (hFb 0)
  have hpG : 0 ≤ pG := (norm_nonneg _).trans (hGb 0)
  have h := second_mul X (opNormLe_fev hH hpF hFb v) (opNormLe_fev hH hpG hGb (T - v))
  rw [fev_split hH hGF] at h
  have h2 := pow_le_pow_left₀ (hsNorm_nonneg _) h 2
  rw [hs2, hs2, hs2, ← hsNorm_sq, ← hsNorm_sq, ← hsNorm_sq]
  nlinarith [sq_nonneg (pF * hsNorm (cm X (cm X (fev hH G (T - v)))) - pG * hsNorm (cm X (cm X (fev hH F v))))]

/-- **Time average.** -/
theorem avg_bound {T s pF pG : ℝ} (hT : 0 < T) (hs : 0 < s) (hsT : s * T ≤ 1) (F G : ℝ → ℂ)
    (hGF : ∀ x, G x * F x = F x) (hFb : ∀ x, ‖F x‖ ≤ pF) (hGb : ∀ x, ‖G x‖ ≤ pG) :
    ENNReal.ofReal (T * hs2 X (fev hH F T)) ≤ ENNReal.ofReal (16 * Real.exp 2 / Real.pi) *
      (ENNReal.ofReal (pF ^ 2) * (∫⁻ E, ENNReal.ofReal (hs2 X (fres hH G s E)))
       + ENNReal.ofReal (pG ^ 2) * (∫⁻ E, ENNReal.ofReal (hs2 X (fres hH F s E)))) := by
  have hpF : 0 ≤ pF := (norm_nonneg _).trans (hFb 0)
  have hpG : 0 ≤ pG := (norm_nonneg _).trans (hGb 0)
  have c1 : (0 : ℝ) ≤ 32 * Real.exp 2 * pF ^ 2 := by positivity
  have c2 : (0 : ℝ) ≤ 32 * Real.exp 2 * pG ^ 2 := by positivity
  have hBm : AEMeasurable ((Set.Ioi (0 : ℝ)).indicator
      fun u => ENNReal.ofReal (Real.exp (-(2 * s * u)) * hs2 X (fev hH F u))) :=
    (aemeasurable_indicator_iff measurableSet_Ioi).2 (int_fev hH X hs F).aemeasurable.ennreal_ofReal
  have pt : ∀ v ∈ Set.Ioo 0 T, ENNReal.ofReal (hs2 X (fev hH F T))
      ≤ ENNReal.ofReal (32 * Real.exp 2 * pG ^ 2) * (Set.Ioi (0 : ℝ)).indicator
          (fun u => ENNReal.ofReal (Real.exp (-(2 * s * u)) * hs2 X (fev hH F u))) v
        + ENNReal.ofReal (32 * Real.exp 2 * pF ^ 2) * (Set.Ioi (0 : ℝ)).indicator
          (fun u => ENNReal.ofReal (Real.exp (-(2 * s * u)) * hs2 X (fev hH G u))) (T - v) := by
    intro v hv
    have m1 : v ∈ Set.Ioi (0 : ℝ) := hv.1
    have m2 : T - v ∈ Set.Ioi (0 : ℝ) := sub_pos.2 hv.2
    have n1 := hs2_nonneg X (fev hH F v)
    have n2 := hs2_nonneg X (fev hH G (T - v))
    have d1 : 0 ≤ Real.exp (-(2 * s * v)) * hs2 X (fev hH F v) := mul_nonneg (Real.exp_pos _).le n1
    have d2 : 0 ≤ Real.exp (-(2 * s * (T - v))) * hs2 X (fev hH G (T - v)) := mul_nonneg (Real.exp_pos _).le n2
    rw [Set.indicator_of_mem m1, Set.indicator_of_mem m2, ← ENNReal.ofReal_mul c2, ← ENNReal.ofReal_mul c1,
      ← ENNReal.ofReal_add (mul_nonneg c2 d1) (mul_nonneg c1 d2)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 := pt_bound hH X (T := T) hGF hFb hGb v
    have sv : s * v ≤ 1 := (mul_le_mul_of_nonneg_left hv.2.le hs.le).trans hsT
    have sv2 : s * (T - v) ≤ 1 := (mul_le_mul_of_nonneg_left (by linarith [hv.1]) hs.le).trans hsT
    have e1 : 1 ≤ Real.exp 2 * Real.exp (-(2 * s * v)) := by
      rw [← Real.exp_add]; exact Real.one_le_exp (by linarith)
    have e2 : 1 ≤ Real.exp 2 * Real.exp (-(2 * s * (T - v))) := by
      rw [← Real.exp_add]; exact Real.one_le_exp (by linarith)
    have k1 : pG ^ 2 * hs2 X (fev hH F v) ≤ pG ^ 2 * hs2 X (fev hH F v) * (Real.exp 2 * Real.exp (-(2 * s * v))) :=
      le_mul_of_one_le_right (mul_nonneg (sq_nonneg _) n1) e1
    have k2 : pF ^ 2 * hs2 X (fev hH G (T - v))
        ≤ pF ^ 2 * hs2 X (fev hH G (T - v)) * (Real.exp 2 * Real.exp (-(2 * s * (T - v)))) :=
      le_mul_of_one_le_right (mul_nonneg (sq_nonneg _) n2) e2
    linarith
  have hmain : ENNReal.ofReal (T * hs2 X (fev hH F T))
      ≤ ENNReal.ofReal (32 * Real.exp 2 * pG ^ 2) * (∫⁻ v, (Set.Ioi (0 : ℝ)).indicator
          (fun u => ENNReal.ofReal (Real.exp (-(2 * s * u)) * hs2 X (fev hH F u))) v)
        + ENNReal.ofReal (32 * Real.exp 2 * pF ^ 2) * (∫⁻ u, (Set.Ioi (0 : ℝ)).indicator
          (fun u => ENNReal.ofReal (Real.exp (-(2 * s * u)) * hs2 X (fev hH G u))) u) := by
    calc ENNReal.ofReal (T * hs2 X (fev hH F T))
          = ∫⁻ _ in Set.Ioo 0 T, ENNReal.ofReal (hs2 X (fev hH F T)) := by
            rw [setLIntegral_const, Real.volume_Ioo, sub_zero, ENNReal.ofReal_mul hT.le, mul_comm]
      _ ≤ _ := setLIntegral_mono' measurableSet_Ioo pt
      _ ≤ _ := setLIntegral_le_lintegral _ _
      _ = _ := by
            rw [lintegral_add_left' (hBm.const_mul _), lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
              lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
              lintegral_sub_left_eq_self (fun u => (Set.Ioi (0 : ℝ)).indicator
                (fun u => ENNReal.ofReal (Real.exp (-(2 * s * u)) * hs2 X (fev hH G u))) u) T]
  rw [lintegral_indicator measurableSet_Ioi, lintegral_indicator measurableSet_Ioi, planch_hs hH X hs G,
    planch_hs hH X hs F] at hmain
  refine hmain.trans (le_of_eq ?_)
  have hp : (0 : ℝ) ≤ 16 * Real.exp 2 / Real.pi := by positivity
  have k1 : ENNReal.ofReal (32 * Real.exp 2 * pF ^ 2) * ENNReal.ofReal ((2 * Real.pi)⁻¹)
      = ENNReal.ofReal (16 * Real.exp 2 / Real.pi) * ENNReal.ofReal (pF ^ 2) := by
    rw [← ENNReal.ofReal_mul c1, ← ENNReal.ofReal_mul hp]
    congr 1
    rw [div_eq_mul_inv, mul_inv]
    ring
  have k2 : ENNReal.ofReal (32 * Real.exp 2 * pG ^ 2) * ENNReal.ofReal ((2 * Real.pi)⁻¹)
      = ENNReal.ofReal (16 * Real.exp 2 / Real.pi) * ENNReal.ofReal (pG ^ 2) := by
    rw [← ENNReal.ofReal_mul c2, ← ENNReal.ofReal_mul hp]
    congr 1
    rw [div_eq_mul_inv, mul_inv]
    ring
  calc ENNReal.ofReal (32 * Real.exp 2 * pG ^ 2) * (ENNReal.ofReal ((2 * Real.pi)⁻¹)
          * ∫⁻ E, ENNReal.ofReal (hs2 X (fres hH F s E)))
        + ENNReal.ofReal (32 * Real.exp 2 * pF ^ 2) * (ENNReal.ofReal ((2 * Real.pi)⁻¹)
          * ∫⁻ E, ENNReal.ofReal (hs2 X (fres hH G s E)))
        = ENNReal.ofReal (32 * Real.exp 2 * pF ^ 2) * ENNReal.ofReal ((2 * Real.pi)⁻¹)
            * (∫⁻ E, ENNReal.ofReal (hs2 X (fres hH G s E)))
          + ENNReal.ofReal (32 * Real.exp 2 * pG ^ 2) * ENNReal.ofReal ((2 * Real.pi)⁻¹)
            * (∫⁻ E, ENNReal.ofReal (hs2 X (fres hH F s E))) := by ring
    _ = _ := by rw [k1, k2]; ring

end

end Anderson3D.MomTime
