import Anderson3D.MsdLogDet
import Mathlib.Analysis.Complex.JensenFormula
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Mean value inequality for the logarithmic size of an analytic matrix

`gd_circle`: `gd (Z 0)` is at most the circle average of `gd (Z w)`. This follows from Jensen's formula for the scalar
function `det (1 + Z(0)ᴴ Z(w))` and the Cauchy-Schwarz inequality for determinants.

`gd_halfPlane`: the same on the upper half plane, with boundary values outside a finite set of real energies.
-/

set_option linter.unusedSectionVars false

namespace Anderson3D.Msd

open Finset Matrix AndersonTools.Traces MeasureTheory Filter Topology Real
open scoped ComplexOrder

noncomputable section

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

lemma jensen_le {f : ℂ → ℂ} {ρ : ℝ} (hρ : 0 < ρ) (hf : AnalyticOnNhd ℂ f (Metric.closedBall 0 |ρ|)) (h0 : f 0 ≠ 0) :
    Real.log ‖f 0‖ ≤ circleAverage (fun w => Real.log ‖f w‖) 0 ρ := by
  rw [hf.circleAverage_log_norm hρ.ne' h0]
  refine le_add_of_nonneg_left (finsum_nonneg fun u => ?_)
  by_cases hu : u ∈ Metric.closedBall (0 : ℂ) |ρ|
  · refine mul_nonneg ?_ ?_
    · have := MeromorphicOn.AnalyticOnNhd.divisor_nonneg hf u
      exact_mod_cast this
    · by_cases h1 : u = 0
      · simp [h1]
      · refine Real.log_nonneg ?_
        have h2 : 0 < ‖(0 : ℂ) - u‖ := by simpa using h1
        have h3 : ‖(0 : ℂ) - u‖ ≤ ρ := by
          rw [abs_of_pos hρ] at hu; simpa using hu
        rw [← div_eq_mul_inv, le_div_iff₀ h2]; linarith
  · rw [Function.locallyFinsuppWithin.apply_eq_zero_of_notMem _ hu]; simp

lemma det_analytic {Z : ℂ → Matrix n n ℂ} {s : Set ℂ} (hZ : ∀ i j, AnalyticOnNhd ℂ (fun w => Z w i j) s) :
    AnalyticOnNhd ℂ (fun w => (Z w).det) s := by
  intro w hw
  simp only [Matrix.det_apply']
  exact Finset.analyticAt_fun_sum _ fun σ _ =>
    analyticAt_const.mul (Finset.analyticAt_fun_prod _ fun i _ => hZ _ _ w hw)

lemma continuous_gd : Continuous (gd : Matrix m n ℂ → ℝ) := by
  unfold gd ldet
  refine Continuous.log (Complex.continuous_re.comp (Continuous.matrix_det (by fun_prop))) fun Z => ?_
  exact (det_re_pos (posSemidef_conjTranspose_mul_self Z)).ne'

/-- **Mean value inequality on a circle.** -/
theorem gd_circle {Z : ℂ → Matrix m n ℂ} {ρ : ℝ} (hρ : 0 < ρ)
    (hZ : ∀ i j, AnalyticOnNhd ℂ (fun w => Z w i j) (Metric.closedBall 0 |ρ|)) :
    gd (Z 0) ≤ circleAverage (fun w => gd (Z w)) 0 ρ := by
  set f : ℂ → ℂ := fun w => (1 + (Z 0)ᴴ * Z w).det with hf
  have hfa : AnalyticOnNhd ℂ f (Metric.closedBall 0 |ρ|) := by
    refine det_analytic fun i j w hw => ?_
    simp only [Matrix.add_apply, Matrix.mul_apply]
    exact analyticAt_const.add (Finset.analyticAt_fun_sum _ fun l _ => analyticAt_const.mul (hZ l j w hw))
  have hs := det_cs_self (Z 0)
  have h00 : f 0 ≠ 0 := by
    have := (one_add_posDef (posSemidef_conjTranspose_mul_self (Z 0))).det_pos
    exact this.ne'
  have h1 := jensen_le hρ hfa h00
  have hsph : Metric.sphere (0 : ℂ) |ρ| ⊆ Metric.closedBall 0 |ρ| := Metric.sphere_subset_closedBall
  have hcont : ContinuousOn (fun w => gd (Z w)) (Metric.sphere 0 |ρ|) := by
    refine continuous_gd.comp_continuousOn (continuousOn_pi.2 fun i => continuousOn_pi.2 fun j => ?_)
    exact ((hZ i j).continuousOn).mono hsph
  have hci : CircleIntegrable (fun w => gd (Z w)) 0 ρ := hcont.circleIntegrable'
  have hli : CircleIntegrable (fun w => Real.log ‖f w‖) 0 ρ :=
    (hfa.mono hsph).meromorphicOn.circleIntegrable_log_norm
  have h2 : circleAverage (fun w => Real.log ‖f w‖) 0 ρ ≤
      circleAverage (fun w => (1 / 2 : ℝ) • (fun _ => gd (Z 0)) w + (1 / 2 : ℝ) • (fun w => gd (Z w)) w) 0 ρ := by
    refine circleAverage_mono hli ?_ fun w _ => ?_
    · exact ((circleIntegrable_const (gd (Z 0)) 0 ρ).const_smul).add hci.const_smul
    · have := det_cs (Z 0) (Z w)
      simp only [smul_eq_mul, hf]; linarith
  have h3 : circleAverage (fun w => (1 / 2 : ℝ) • (fun _ => gd (Z 0)) w + (1 / 2 : ℝ) • (fun w => gd (Z w)) w) 0 ρ =
      1 / 2 * gd (Z 0) + 1 / 2 * circleAverage (fun w => gd (Z w)) 0 ρ := by
    have e := circleAverage_add (c := 0) (R := ρ) ((circleIntegrable_const (gd (Z 0)) 0 ρ).const_smul (a := (1 / 2 : ℝ)))
      (hci.const_smul (a := (1 / 2 : ℝ)))
    have e' : (fun w => (1 / 2 : ℝ) • (fun _ => gd (Z 0)) w + (1 / 2 : ℝ) • (fun w => gd (Z w)) w) =
        ((1 / 2 : ℝ) • fun _ : ℂ => gd (Z 0)) + (1 / 2 : ℝ) • fun w => gd (Z w) := rfl
    rw [e', e, circleAverage_smul, circleAverage_smul, circleAverage_const, smul_eq_mul, smul_eq_mul]
  have h4 : Real.log ‖f 0‖ = gd (Z 0) := by simp only [hf]; linarith
  linarith

/-! ### Half plane -/

/-- Cayley map of the disc onto the upper half plane, `0 ↦ E + i t`. -/
def cay (E t : ℝ) (w : ℂ) : ℂ := E + Complex.I * t * ((1 + w) / (1 - w))

/-- Boundary energies. -/
def cayB (E t θ : ℝ) : ℝ := (cay E t (Complex.exp (θ * Complex.I))).re

lemma cay_zero (E t : ℝ) : cay E t 0 = E + Complex.I * t := by simp [cay]

lemma cay_im (E t : ℝ) {w : ℂ} (hw : w ≠ 1) : (cay E t w).im = t * ((1 - Complex.normSq w) / Complex.normSq (1 - w)) := by
  have h : Complex.normSq (1 - w) ≠ 0 := by rw [Ne, Complex.normSq_eq_zero, sub_eq_zero]; exact fun h => hw h.symm
  have e : (cay E t w).im = t * ((1 + w) / (1 - w)).re := by simp [cay]
  rw [e, Complex.div_re, ← add_div]
  congr 2
  simp [Complex.normSq_apply]; ring

lemma cay_im_pos {t : ℝ} (ht : 0 < t) (E : ℝ) {w : ℂ} (hw : ‖w‖ < 1) : 0 < (cay E t w).im := by
  have h1 : w ≠ 1 := by rintro rfl; simp at hw
  rw [cay_im E t h1]
  refine mul_pos ht (div_pos ?_ (Complex.normSq_pos.2 (sub_ne_zero.2 (Ne.symm h1))))
  rw [Complex.normSq_eq_norm_sq]; nlinarith [norm_nonneg w]

lemma cay_analytic (E t : ℝ) {w : ℂ} (hw : w ≠ 1) : AnalyticAt ℂ (cay E t) w := by
  unfold cay
  exact analyticAt_const.add (analyticAt_const.mul ((analyticAt_const.add analyticAt_id).div
    (analyticAt_const.sub analyticAt_id) (sub_ne_zero.2 (Ne.symm hw))))

lemma exp_ne_one {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 (2 * π)) : Complex.exp (θ * Complex.I) ≠ 1 := by
  intro h
  obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.1 h
  have h2 : (θ : ℂ) = k * (2 * π) := by
    have := mul_right_cancel₀ Complex.I_ne_zero (hk.trans (by ring : (k : ℂ) * (2 * π * Complex.I) = k * (2 * π) * Complex.I))
    exact this
  have h3 : θ = k * (2 * π) := by exact_mod_cast h2
  have hp := Real.pi_pos
  have h4 : (0 : ℝ) < k := by by_contra hc; push Not at hc; nlinarith [hθ.1]
  have h5 : (k : ℝ) < 1 := by by_contra hc; push Not at hc; nlinarith [hθ.2]
  have h6 : (0 : ℤ) < k := by exact_mod_cast h4
  have h7 : k < (1 : ℤ) := by exact_mod_cast h5
  omega

lemma cay_boundary (E t : ℝ) {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 (2 * π)) :
    cay E t (Complex.exp (θ * Complex.I)) = (cayB E t θ : ℂ) := by
  apply Complex.ext
  · rfl
  · rw [cay_im E t (exp_ne_one hθ), Complex.ofReal_im, Complex.normSq_eq_norm_sq, Complex.norm_exp_ofReal_mul_I]
    simp

lemma cay_inj {E t : ℝ} (ht : 0 < t) {w w' : ℂ} (hw : w ≠ 1) (hw' : w' ≠ 1) (h : cay E t w = cay E t w') : w = w' := by
  unfold cay at h
  have h1 : Complex.I * t ≠ 0 := mul_ne_zero Complex.I_ne_zero (by exact_mod_cast ht.ne')
  have h2 := mul_left_cancel₀ h1 (add_left_cancel h)
  rw [div_eq_div_iff (sub_ne_zero.2 (Ne.symm hw)) (sub_ne_zero.2 (Ne.symm hw'))] at h2
  linear_combination (1 / 2 : ℂ) * h2

/-- Angles with an exceptional boundary energy form a null set. -/
lemma cayB_null {E t : ℝ} (ht : 0 < t) {F : Set ℝ} (hF : F.Finite) :
    volume {θ | θ ∈ Set.Ioo 0 (2 * π) ∧ cayB E t θ ∈ F} = 0 := by
  refine (Set.Finite.measure_zero ?_ _)
  refine Set.Finite.of_finite_image (f := cayB E t) (hF.subset ?_) ?_
  · rintro _ ⟨θ, h, rfl⟩; exact h.2
  · intro a ha b hb hab
    have h1 : cay E t (Complex.exp (a * Complex.I)) = cay E t (Complex.exp (b * Complex.I)) := by
      rw [cay_boundary E t ha.1, cay_boundary E t hb.1, hab]
    have h2 := cay_inj ht (exp_ne_one ha.1) (exp_ne_one hb.1) h1
    obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.1 h2
    have h3 : (a : ℂ) = b + k * (2 * π) := by
      refine mul_right_cancel₀ Complex.I_ne_zero (hk.trans (by ring))
    have h4 : a = b + k * (2 * π) := by exact_mod_cast h3
    have hp := Real.pi_pos
    have h5 : (-1 : ℝ) < k := by by_contra hc; push Not at hc; nlinarith [ha.1.1, hb.1.2]
    have h6 : (k : ℝ) < 1 := by by_contra hc; push Not at hc; nlinarith [ha.1.2, hb.1.1]
    have h7 : (-1 : ℤ) < k := by exact_mod_cast h5
    have h8 : k < (1 : ℤ) := by exact_mod_cast h6
    have h9 : k = 0 := by omega
    rw [h4, h9]; simp

/-- **Mean value inequality on the half plane.** `Zb` are the boundary values, outside a finite set. -/
theorem gd_halfPlane {Z : ℂ → Matrix m n ℂ} {Zb : ℝ → Matrix m n ℂ} {E t c : ℝ} (ht : 0 < t) {F : Set ℝ} (hF : F.Finite)
    (hZ : ∀ i j, AnalyticOnNhd ℂ (fun z => Z z i j) {z | 0 < z.im}) (hc : ∀ z : ℂ, 0 < z.im → gd (Z z) ≤ c)
    (hb : ∀ e ∉ F, Tendsto Z (𝓝[{z | 0 < z.im}] (e : ℂ)) (𝓝 (Zb e))) :
    IntervalIntegrable (fun θ => gd (Zb (cayB E t θ))) volume 0 (2 * π) ∧
      gd (Z (E + Complex.I * t)) ≤ (2 * π)⁻¹ * ∫ θ in (0)..(2 * π), gd (Zb (cayB E t θ)) := by
  have hp := Real.pi_pos
  have h2p : (0 : ℝ) ≤ 2 * π := by positivity
  set ρ : ℕ → ℝ := fun k => 1 - 1 / ((k : ℝ) + 2) with hρd
  have hρ0 : ∀ k, 0 < ρ k := fun k => by
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    simp only [hρd]; rw [sub_pos, div_lt_one (by linarith)]; linarith
  have hρ1 : ∀ k, ρ k < 1 := fun k => by
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    simp only [hρd]; linarith [show 0 < 1 / ((k : ℝ) + 2) by positivity]
  have hρt : Tendsto ρ atTop (𝓝 1) := by
    have h1 : Tendsto (fun k : ℕ => 1 / ((k : ℝ) + 2)) atTop (𝓝 0) := by
      have := (tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add (tendsto_const_nhds (x := (2 : ℝ)))
      simp only [one_div]
      exact this.inv_tendsto_atTop
    have h2 := (tendsto_const_nhds (x := (1 : ℝ))).sub h1
    rw [sub_zero] at h2
    exact h2
  have hne : ∀ {w : ℂ}, ‖w‖ < 1 → w ≠ 1 := fun {w} hw h => by rw [h] at hw; simp at hw
  have hin : ∀ k θ, ‖circleMap 0 (ρ k) θ‖ < 1 := fun k θ => by
    rw [norm_circleMap_zero, abs_of_pos (hρ0 k)]; exact hρ1 k
  -- circles
  have hk : ∀ k, gd (Z (E + Complex.I * t)) ≤ (2 * π)⁻¹ * ∫ θ in (0)..(2 * π), gd (Z (cay E t (circleMap 0 (ρ k) θ))) := by
    intro k
    have h := gd_circle (Z := fun w => Z (cay E t w)) (hρ0 k) fun i j w hw => by
      have hw1 : ‖w‖ < 1 := by
        rw [abs_of_pos (hρ0 k)] at hw; exact lt_of_le_of_lt (by simpa using hw) (hρ1 k)
      exact (hZ i j _ (cay_im_pos ht E hw1)).comp (cay_analytic E t (hne hw1))
    simp only [cay_zero] at h
    rw [circleAverage_def, smul_eq_mul] at h
    exact h
  -- limit
  have hlim : ∀ᵐ θ ∂volume, θ ∈ Set.uIoc 0 (2 * π) →
      Tendsto (fun k => gd (Z (cay E t (circleMap 0 (ρ k) θ)))) atTop (𝓝 (gd (Zb (cayB E t θ)))) := by
    have h1 : ∀ᵐ θ : ℝ, θ ≠ 2 * π := by
      rw [ae_iff]; simp
    have h2 := cayB_null (E := E) ht hF
    rw [measure_eq_zero_iff_ae_notMem] at h2
    filter_upwards [h1, h2] with θ hθ1 hθ2 hθ
    rw [Set.uIoc_of_le h2p] at hθ
    have hθo : θ ∈ Set.Ioo 0 (2 * π) := ⟨hθ.1, lt_of_le_of_ne hθ.2 hθ1⟩
    have hθF : cayB E t θ ∉ F := fun h => hθ2 ⟨hθo, h⟩
    refine (continuous_gd.tendsto _).comp ((hb _ hθF).comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩))
    · rw [← cay_boundary E t hθo]
      refine ((cay_analytic E t (exp_ne_one hθo)).continuousAt.tendsto).comp ?_
      have e : Complex.exp (θ * Complex.I) = circleMap 0 1 θ := by simp [circleMap]
      rw [e]
      have : Continuous fun r : ℝ => circleMap 0 r θ := by unfold circleMap; fun_prop
      exact (this.tendsto 1).comp hρt
    · exact Eventually.of_forall fun k => cay_im_pos ht E (hin k θ)
  have hmeas : ∀ k, Continuous fun θ => gd (Z (cay E t (circleMap 0 (ρ k) θ))) := by
    intro k
    refine continuous_gd.comp (continuous_pi fun i => continuous_pi fun j => ?_)
    rw [continuous_iff_continuousAt]
    intro θ
    have h1 := ((hZ i j _ (cay_im_pos ht E (hin k θ))).comp (cay_analytic E t (hne (hin k θ)))).continuousAt
    exact ContinuousAt.comp (f := circleMap 0 (ρ k)) h1 (continuous_circleMap 0 (ρ k)).continuousAt
  have hbd : ∀ k, ∀ᵐ θ ∂volume, θ ∈ Set.uIoc 0 (2 * π) → ‖gd (Z (cay E t (circleMap 0 (ρ k) θ)))‖ ≤ c := by
    intro k
    refine Eventually.of_forall fun θ _ => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (gd_nonneg _)]
    exact hc _ (cay_im_pos ht E (hin k θ))
  have hdom := intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => c)
    (Eventually.of_forall fun k => (hmeas k).aestronglyMeasurable) (Eventually.of_forall hbd)
    (intervalIntegrable_const) hlim
  refine ⟨?_, ge_of_tendsto (hdom.const_mul _) (Eventually.of_forall hk)⟩
  have hlim' : ∀ᵐ θ ∂(volume.restrict (Set.uIoc 0 (2 * π))),
      Tendsto (fun k => gd (Z (cay E t (circleMap 0 (ρ k) θ)))) atTop (𝓝 (gd (Zb (cayB E t θ)))) :=
    (ae_restrict_iff' measurableSet_uIoc).2 hlim
  refine (intervalIntegrable_const (c := c)).mono_fun
    (aestronglyMeasurable_of_tendsto_ae atTop (fun k => (hmeas k).aestronglyMeasurable) hlim') ?_
  filter_upwards [hlim'] with θ hθ
  rw [Real.norm_eq_abs, abs_of_nonneg (gd_nonneg _)]
  exact (le_of_tendsto hθ (Eventually.of_forall fun k => hc _ (cay_im_pos ht E (hin k θ)))).trans (le_abs_self c)

/-- Averages over a finite sample space: a bound at almost all real energies passes to `E + i t`. -/
theorem gd_transfer {Ω : Type*} (s : Finset Ω) (q : Ω → ℝ) (hq : ∀ ω, 0 ≤ q ω) {Z : Ω → ℂ → Matrix m n ℂ}
    {Zb : Ω → ℝ → Matrix m n ℂ} {E t b : ℝ} {c : Ω → ℝ} (ht : 0 < t) {F : Set ℝ} (hF : F.Finite)
    (hZ : ∀ ω i j, AnalyticOnNhd ℂ (fun z => Z ω z i j) {z | 0 < z.im}) (hc : ∀ ω, ∀ z : ℂ, 0 < z.im → gd (Z ω z) ≤ c ω)
    (hb : ∀ ω, ∀ e ∉ F, Tendsto (Z ω) (𝓝[{z | 0 < z.im}] (e : ℂ)) (𝓝 (Zb ω e)))
    (hreal : ∀ e ∉ F, ∑ ω ∈ s, q ω * gd (Zb ω e) ≤ b) :
    ∑ ω ∈ s, q ω * gd (Z ω (E + Complex.I * t)) ≤ b := by
  have hp := Real.pi_pos
  have h2p : (0 : ℝ) ≤ 2 * π := by positivity
  have h := fun ω => gd_halfPlane (E := E) ht hF (hZ ω) (hc ω) (hb ω)
  calc _ ≤ ∑ ω ∈ s, q ω * ((2 * π)⁻¹ * ∫ θ in (0)..(2 * π), gd (Zb ω (cayB E t θ))) :=
        sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (h ω).2 (hq ω)
    _ = (2 * π)⁻¹ * ∫ θ in (0)..(2 * π), ∑ ω ∈ s, q ω * gd (Zb ω (cayB E t θ)) := by
        rw [intervalIntegral.integral_finsetSum fun ω _ => (h ω).1.const_mul (q ω), mul_sum]
        exact sum_congr rfl fun ω _ => by rw [intervalIntegral.integral_const_mul]; ring
    _ ≤ (2 * π)⁻¹ * ∫ _θ in (0)..(2 * π), b := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        refine intervalIntegral.integral_mono_ae_restrict h2p ?_ intervalIntegrable_const ?_
        · have := IntervalIntegrable.sum s fun ω _ => (h ω).1.const_mul (q ω)
          exact this.congr fun θ _ => by simp only [Finset.sum_apply]
        · rw [EventuallyLE, ae_restrict_iff' measurableSet_Icc]
          have h1 : ∀ᵐ θ : ℝ, θ ≠ 2 * π := by rw [ae_iff]; simp
          have h1' : ∀ᵐ θ : ℝ, θ ≠ 0 := by rw [ae_iff]; simp
          have h2 := cayB_null (E := E) ht hF
          rw [measure_eq_zero_iff_ae_notMem] at h2
          filter_upwards [h1, h1', h2] with θ hθ1 hθ0 hθ2 hθ
          exact hreal _ fun hc => hθ2 ⟨⟨lt_of_le_of_ne hθ.1 (Ne.symm hθ0), lt_of_le_of_ne hθ.2 hθ1⟩, hc⟩
    _ = b := by rw [intervalIntegral.integral_const, smul_eq_mul]; field_simp; try ring

end

end Anderson3D.Msd
