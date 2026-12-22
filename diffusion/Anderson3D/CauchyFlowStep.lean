import Anderson3D.Cauchy2DMono

/-!
# The exact drop of the mean energy when the absorption at one site is lowered

* `integral_kap_sq`: closed form of the second moment in `close_one_eq`.
* `Psi_step`: lowering the absorption at `e` by `c`, at fixed absorption plus noise width, lowers the mean energy by
  `E [4 c m² / (Im G e e - c ‖G e e‖²)]`, where `m = ∑_p τ_p (f p - f e) ‖G p e‖²`.
* `tendsto_rate`: the limit `c → 0` of this drop divided by `c`, uniformly in the noise.
-/

open MeasureTheory Filter Topology Matrix Finset
open Anderson3D.Cauchy2D

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false

namespace Anderson3D.CauchyFlow

variable {V : Type*} [Fintype V] [DecidableEq V]

lemma im_gr_pos {A : Matrix V V ℝ} (hA : A.IsSymm) {z : V → ℂ} (hz : ∀ x, (z x).im < 0) (x : V) :
    0 < (gr A z x x).im := by
  refine lt_of_le_of_ne (im_gr_nonneg hA hz x) fun h0 => ?_
  have h1 : ∀ y, gr A z y x = 0 := fun y => by
    have h2 := mul_sq_le_im hA hz x y
    rw [← h0] at h2
    have h3 : 0 < -(z y).im := by linarith [hz y]
    have h4 : ‖gr A z y x‖ ^ 2 ≤ 0 := by
      by_contra h
      push Not at h
      linarith [mul_pos h3 h]
    simpa using le_antisymm h4 (sq_nonneg _)
  have h5 := op_mulVec_col (det_ne_zero hA hz) x x
  simp [h1, op_mulVec] at h5

section Kap

variable {A : Matrix V V ℝ} (hA : A.IsSymm) {z : V → ℂ} (hz : ∀ x, (z x).im < 0) {e : V} {c : ℝ} (hc : 0 ≤ c)
  (hce : (z e).im + c < 0)
include hA hz hce

lemma den_pos : 0 < (gr A z e e).im - c * ‖gr A z e e‖ ^ 2 := by
  have h1 := mul_sq_le_im hA hz e e
  have h2 := im_gr_pos hA hz e
  have h3 : 0 < ‖gr A z e e‖ ^ 2 := by
    have : gr A z e e ≠ 0 := fun h => by rw [h] at h2; simp at h2
    positivity
  nlinarith

include hc

lemma kap_identity (w : ℝ) : c * ‖gr A (shut z e c w) e e‖ ^ 2
    = ‖gr A z e e‖ ^ 2 * ((kap A z e c w).im + ‖kap A z e c w‖ ^ 2 * (gr A z e e).im) := by
  have hw := ofReal_mem_LH w
  have h0 := (gr_update (det_ne_zero hA hz) (det_ne_zero hA (shut_im_neg hA hz hc hce hw))).1
  have h1 := shut_sub hA hz hc hce hw e e
  set g := gr A z e e
  set k := kap A z e c w with hk
  set u : ℂ := (c : ℂ) * (w + Complex.I) with hu
  have h2 : k = u * (1 - k * g) := by
    have h2' : k * (1 + u * g) = u := by
      rw [show k = u / (1 + u * g) from rfl]; exact div_mul_cancel₀ _ h0
    linear_combination h2'
  have h3 : gr A (shut z e c w) e e = g * (1 - k * g) := by linear_combination h1
  have h4 : c * Complex.normSq (1 - k * g) = k.im + Complex.normSq k * g.im := by
    have h5 : (u * ((1 - k * g) * (starRingEnd ℂ) (1 - k * g))).im = (k * (starRingEnd ℂ) (1 - k * g)).im := by
      rw [← mul_assoc, ← h2]
    rw [Complex.mul_conj, Complex.im_mul_ofReal] at h5
    have h6 : u.im = c := by simp [hu]
    rw [h6] at h5
    rw [h5]
    simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.sub_re, Complex.sub_im, Complex.mul_re,
      Complex.one_re, Complex.one_im, Complex.normSq_apply]
    ring
  rw [h3, norm_mul, mul_pow, ← Complex.normSq_eq_norm_sq (1 - k * g), ← Complex.normSq_eq_norm_sq k, ← h4]
  ring

theorem integral_kap_sq : ∫ w : ℝ, ‖kap A z e c w‖ ^ 2 ∂cau
    = c / ((gr A z e e).im - c * ‖gr A z e e‖ ^ 2) := by
  have hpos := im_gr_pos hA hz e
  have hg : gr A z e e ≠ 0 := fun h => by rw [h] at hpos; simp at hpos
  have hn : ‖gr A z e e‖ ^ 2 ≠ 0 := by positivity
  have h1 : ∀ w : ℝ, kap A z e c w = (gr A z e e - gr A (shut z e c w) e e) / (gr A z e e * gr A z e e) := fun w => by
    rw [eq_div_iff (mul_ne_zero hg hg)]
    linear_combination shut_sub hA hz hc hce (ofReal_mem_LH w) e e
  have hki : Integrable (fun w : ℝ => kap A z e c w) cau := by
    simp only [h1]
    exact ((integrable_const _).sub (integrable_shut hA hz hc hce e e)).div_const _
  have hk0 : ∫ w : ℝ, (kap A z e c w).im ∂cau = 0 := by
    have : ∫ w : ℝ, (kap A z e c w).im ∂cau = (∫ w : ℝ, kap A z e c w ∂cau).im :=
      Complex.imCLM.integral_comp_comm hki
    rw [this]
    simp only [h1]
    rw [integral_div, integral_sub (integrable_const _) (integrable_shut hA hz hc hce e e), mean_shut hA hz hc hce]
    simp
  have h2 : ∀ w : ℝ, ‖kap A z e c w‖ ^ 2 * (gr A z e e).im
      = c / ‖gr A z e e‖ ^ 2 * ‖gr A (shut z e c w) e e‖ ^ 2 - (kap A z e c w).im := fun w => by
    have := kap_identity hA hz hc hce w
    field_simp
    linear_combination -this
  have h3 : (∫ w : ℝ, ‖kap A z e c w‖ ^ 2 ∂cau) * (gr A z e e).im
      = c / ‖gr A z e e‖ ^ 2 * (‖gr A z e e‖ ^ 2
        + (∫ w : ℝ, ‖kap A z e c w‖ ^ 2 ∂cau) * (‖gr A z e e‖ ^ 2 * ‖gr A z e e‖ ^ 2)) := by
    have hkim : Integrable (fun w : ℝ => (kap A z e c w).im) cau := hki.im
    rw [← integral_mul_const, ← integral_mul_const, ← mean_shut_sq hA hz hc hce e e]
    simp only [h2]
    rw [integral_sub ((integrable_shut_sq hA hz hc hce e e).const_mul _) hkim, hk0, integral_const_mul, sub_zero]
  rw [eq_div_iff (den_pos hA hz hce).ne']
  field_simp at h3
  linear_combination h3

end Kap

/-! ### Site-dependent absorption `τ` and noise width `lam - τ` -/

/-- The diagonal `b + (lam - τ) X - i τ`. -/
noncomputable def zz (b : V → ℝ) (lam : ℝ) (τ X : V → ℝ) : V → ℂ := pot (fun x => b x + (lam - τ x) * X x) τ

lemma zz_im (b : V → ℝ) (lam : ℝ) (τ X : V → ℝ) (x : V) : (zz b lam τ X x).im = -τ x := pot_im _ _ _

lemma zz_neg {b : V → ℝ} {lam : ℝ} {τ : V → ℝ} (hτ : ∀ x, 0 < τ x) (X : V → ℝ) (x : V) :
    (zz b lam τ X x).im < 0 := by rw [zz_im]; linarith [hτ x]

lemma measurable_zz (b : V → ℝ) (lam : ℝ) (τ : V → ℝ) : Measurable (zz b lam τ) := by
  unfold zz pot; fun_prop

/-- Mean energy at site-dependent absorption. -/
noncomputable def Psi (A : Matrix V V ℝ) (b : V → ℝ) (lam : ℝ) (f τ : V → ℝ) : ℝ :=
  ∫ X, Qe (fun x => x) τ (gr A (zz b lam τ X)) f ∂cauV V

/-- Unnormalized drift at `e`. -/
noncomputable def drift (A : Matrix V V ℝ) (z : V → ℂ) (τ f : V → ℝ) (e : V) : ℝ :=
  ∑ p, τ p * (f p - f e) * ‖gr A z p e‖ ^ 2

/-- Drop of the energy at `e` divided by the amount `c` that is closed. -/
noncomputable def drop (A : Matrix V V ℝ) (z : V → ℂ) (τ f : V → ℝ) (e : V) (c : ℝ) : ℝ :=
  4 * (drift A z τ f e ^ 2 / ((gr A z e e).im - c * ‖gr A z e e‖ ^ 2))

lemma integrable_Qe {A : Matrix V V ℝ} (hA : A.IsSymm) (b : V → ℝ) (lam : ℝ) (f : V → ℝ) {τ : V → ℝ}
    (hτ : ∀ x, 0 < τ x) : Integrable (fun X => Qe (fun x => x) τ (gr A (zz b lam τ X)) f) (cauV V) := by
  refine Integrable.of_bound (measurable_Qe A (measurable_zz b lam τ) _ _ _).aestronglyMeasurable
    (Qbd (fun x => x) τ τ f) (Eventually.of_forall fun X => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (Qe_nonneg (fun p => (hτ p).le) _ _)]
  exact Qe_le_Qbd hA hτ (fun x => by rw [zz_im, neg_neg]) _ (fun p => (hτ p).le) f

/-- **Exact drop**, one site. -/
theorem Psi_step {A : Matrix V V ℝ} (hA : A.IsSymm) (b f : V → ℝ) {lam : ℝ} {τ : V → ℝ} (hτ : ∀ x, 0 < τ x)
    (hL : ∀ x, τ x ≤ lam) (e : V) {c : ℝ} (hc : 0 ≤ c) (hce : c < τ e) :
    Psi A b lam f τ - Psi A b lam f (τ - Pi.single e c) = c * ∫ X, drop A (zz b lam τ X) τ f e c ∂cauV V := by
  set s : V → ℝ := τ - Pi.single e c with hs
  have hsx : ∀ x, s x = τ x - if x = e then c else 0 := fun x => by simp [hs, Pi.single_apply]
  have h0 : ∀ x, 0 < s x := fun x => by
    rw [hsx]; split_ifs with h
    · subst h; linarith
    · linarith [hτ x]
  set F : (V → ℝ) → ℝ := fun Y => Qe (fun x => x) s (gr A (pot (fun x => b x + Y x) s)) f with hF
  have hFm : Measurable F := measurable_Qe A (by unfold pot; fun_prop) _ _ _
  have hFb : ∀ Y, |F Y| ≤ Qbd (fun x => x) s s f := fun Y => by
    rw [abs_of_nonneg (Qe_nonneg (fun p => (h0 p).le) _ _)]
    exact Qe_le_Qbd hA h0 (fun x => by simp) _ (fun p => (h0 p).le) f
  have hw0 : ∀ x, 0 ≤ (if x = e then c else 0 : ℝ) := fun x => by split_ifs; exacts [hc, le_rfl]
  have e1 := integral_cauV_add (a := fun x => lam - τ x) (b := fun x => if x = e then c else 0)
    (fun x => by linarith [hL x]) hw0 hFm hFb
  have e2 : ∫ X, F (fun x => (lam - τ x + if x = e then c else 0) * X x) ∂cauV V = Psi A b lam f s := by
    refine integral_congr_ae (Eventually.of_forall fun X => ?_)
    simp only [hF, zz, hsx]
    congr 3
    ext x; ring
  have hin : Integrable (fun X => ∫ Y, F (fun x => (lam - τ x) * X x + (if x = e then c else 0) * Y x) ∂cauV V)
      (cauV V) := by
    have : Integrable (fun p : (V → ℝ) × (V → ℝ) => F (fun x => (lam - τ x) * p.1 x + (if x = e then c else 0) * p.2 x))
        ((cauV V).prod (cauV V)) :=
      Integrable.of_bound (hFm.comp (by fun_prop)).aestronglyMeasurable _ (Eventually.of_forall fun p => hFb _)
    exact this.integral_prod_left
  rw [← e2, ← e1, Psi, ← integral_sub (integrable_Qe hA b lam f hτ) hin, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun X => ?_)
  have hzn := zz_neg (b := b) (lam := lam) hτ X
  have hzc : (zz b lam τ X e).im + c < 0 := by rw [zz_im]; linarith
  have e3 : ∫ Y, F (fun x => (lam - τ x) * X x + (if x = e then c else 0) * Y x) ∂cauV V
      = ∫ w : ℝ, Qe (fun x => x) (τ - Pi.single e c) (gr A (shut (zz b lam τ X) e c w)) f ∂cau := by
    have hev := measurePreserving_eval (fun _ : V => cau) e
    have hm : Measurable fun w : ℝ => F (fun x => (lam - τ x) * X x + (if x = e then c else 0) * w) :=
      hFm.comp (by fun_prop)
    have h1 : ∀ Y : V → ℝ, F (fun x => (lam - τ x) * X x + (if x = e then c else 0) * Y x)
        = F (fun x => (lam - τ x) * X x + (if x = e then c else 0) * Y e) := fun Y => by
      congr 1; ext x
      by_cases h : x = e
      · subst h; rfl
      · simp [h]
    simp only [h1]
    have h2 := integral_map (μ := cauV V) hev.measurable.aemeasurable (f := fun w : ℝ =>
      F (fun x => (lam - τ x) * X x + (if x = e then c else 0) * w)) hm.aestronglyMeasurable
    rw [show (cauV V).map (Function.eval e) = cau from hev.map_eq] at h2
    rw [show (∫ Y, F (fun x => (lam - τ x) * X x + (if x = e then c else 0) * Y e) ∂cauV V)
      = ∫ Y, F (fun x => (lam - τ x) * X x + (if x = e then c else 0) * Function.eval e Y) ∂cauV V from rfl, ← h2]
    refine integral_congr_ae (Eventually.of_forall fun w => ?_)
    simp only [hF]
    congr 2
    ext x
    rw [shut_apply]
    simp only [zz, pot, hsx]
    by_cases h : x = e
    · simp only [h, ite_true]; push_cast; ring
    · simp only [h, ite_false]; push_cast; ring
  have e4 := close_one_eq hA hzn hc hzc (σ := fun x : V => x) (a := τ) (p₀ := e)
    (fun x => by rw [zz_im, neg_neg, fib_id]) rfl f
  simp only
  rw [e3, e4, integral_kap_sq hA hzn hc hzc, drop, drift]
  ring

lemma sum_ward {A : Matrix V V ℝ} (hA : A.IsSymm) (b : V → ℝ) (lam : ℝ) {τ : V → ℝ} (hτ : ∀ x, 0 < τ x) (X : V → ℝ)
    (e : V) : ∑ p, τ p * ‖gr A (zz b lam τ X) p e‖ ^ 2 = (gr A (zz b lam τ X) e e).im := by
  rw [← ward hA (det_ne_zero hA (zz_neg hτ X))]
  exact Finset.sum_congr rfl fun y _ => by rw [zz_im, neg_neg]

lemma abs_drift_le {A : Matrix V V ℝ} (hA : A.IsSymm) (b : V → ℝ) (lam : ℝ) (f : V → ℝ) {τ : V → ℝ}
    (hτ : ∀ x, 0 < τ x) (X : V → ℝ) (e : V) :
    |drift A (zz b lam τ X) τ f e| ≤ (∑ p, |f p - f e|) * (gr A (zz b lam τ X) e e).im := by
  rw [← sum_ward hA b lam hτ X e, drift, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p _ => ?_)
  rw [abs_mul, abs_mul, abs_of_pos (hτ p), abs_of_nonneg (sq_nonneg ‖_‖), mul_assoc, mul_left_comm]
  exact mul_le_mul_of_nonneg_right (Finset.single_le_sum (f := fun p => |f p - f e|) (fun _ _ => abs_nonneg _)
    (Finset.mem_univ p)) (mul_nonneg (hτ p).le (sq_nonneg _))

/-- The drop is bounded by a constant that does not depend on the noise. -/
lemma drop_bound {A : Matrix V V ℝ} (hA : A.IsSymm) (b : V → ℝ) (lam : ℝ) (f : V → ℝ) {τ : V → ℝ} (hτ : ∀ x, 0 < τ x)
    (X : V → ℝ) (e : V) {c : ℝ} (hc : c ≤ τ e / 2) :
    0 ≤ drop A (zz b lam τ X) τ f e c ∧ drop A (zz b lam τ X) τ f e c ≤ 8 * (∑ p, |f p - f e|) ^ 2 * (τ e)⁻¹ := by
  have hzn := zz_neg (b := b) (lam := lam) hτ X
  have h1 := im_gr_pos hA hzn e
  have h2 := mul_sq_le_im hA hzn e e
  have h3 := im_gr_le hA hzn e
  have h4 := abs_drift_le hA b lam f hτ X e
  rw [zz_im, neg_neg] at h2 h3
  unfold drop
  set I := (gr A (zz b lam τ X) e e).im
  set N := ‖gr A (zz b lam τ X) e e‖ ^ 2 with hN
  set D := drift A (zz b lam τ X) τ f e
  set M := ∑ p, |f p - f e|
  have hN0 : 0 ≤ N := sq_nonneg _
  have h5 : I / 2 ≤ I - c * N := by nlinarith [mul_le_mul_of_nonneg_right hc hN0]
  have h6 : D ^ 2 ≤ (M * I) ^ 2 := by rw [← sq_abs D]; exact pow_le_pow_left₀ (abs_nonneg _) h4 2
  have h7 : 0 < I - c * N := by linarith
  refine ⟨by positivity, ?_⟩
  have h8 : D ^ 2 / (I - c * N) ≤ 2 * M ^ 2 * I := by
    rw [div_le_iff₀ h7]
    have : 0 ≤ 2 * M ^ 2 * I := by positivity
    nlinarith [mul_le_mul_of_nonneg_left h5 this]
  have h9 : M ^ 2 * I ≤ M ^ 2 * (τ e)⁻¹ := mul_le_mul_of_nonneg_left h3 (sq_nonneg _)
  linarith

lemma measurable_drop (A : Matrix V V ℝ) (b : V → ℝ) (lam : ℝ) (f τ : V → ℝ) (e : V) (c : ℝ) :
    Measurable fun X => drop A (zz b lam τ X) τ f e c := by
  have hg : ∀ x y, Measurable fun X => gr A (zz b lam τ X) x y := fun x y =>
    (measurable_gr A x y).comp (measurable_zz b lam τ)
  have h1 : Measurable fun X => drift A (zz b lam τ X) τ f e := by
    unfold drift
    exact Finset.measurable_fun_sum _ fun p _ => ((hg p e).norm.pow_const 2).const_mul _
  unfold drop
  exact ((h1.pow_const 2).div ((Complex.measurable_im.comp (hg e e)).sub
    (((hg e e).norm.pow_const 2).const_mul c))).const_mul 4

lemma integrable_drop {A : Matrix V V ℝ} (hA : A.IsSymm) (b : V → ℝ) (lam : ℝ) (f : V → ℝ) {τ : V → ℝ}
    (hτ : ∀ x, 0 < τ x) (e : V) {c : ℝ} (hc : c ≤ τ e / 2) :
    Integrable (fun X => drop A (zz b lam τ X) τ f e c) (cauV V) := by
  refine Integrable.of_bound (measurable_drop A b lam f τ e c).aestronglyMeasurable
    (8 * (∑ p, |f p - f e|) ^ 2 * (τ e)⁻¹) (Eventually.of_forall fun X => ?_)
  have h := drop_bound hA b lam f hτ X e hc
  rw [Real.norm_eq_abs, abs_of_nonneg h.1]
  exact h.2

/-- **Limit of the drop rate**, by bounded convergence. -/
theorem tendsto_rate {A : Matrix V V ℝ} (hA : A.IsSymm) (b : V → ℝ) (lam : ℝ) (f : V → ℝ) {t : ℝ} (ht : 0 < t)
    {l : Filter ℝ} [l.IsCountablyGenerated] {τ : ℝ → V → ℝ} (hτ : ∀ x, Tendsto (fun s => τ s x) l (𝓝 t))
    {c : ℝ → ℝ} (hc : Tendsto c l (𝓝 0)) (e : V) :
    Tendsto (fun s => ∫ X, drop A (zz b lam (τ s) X) (τ s) f e (c s) ∂cauV V) l
      (𝓝 (∫ X, drop A (zz b lam (fun _ => t) X) (fun _ => t) f e 0 ∂cauV V)) := by
  have h1 : ∀ᶠ s in l, ∀ x, t / 2 < τ s x :=
    eventually_all.2 fun x => (hτ x).eventually (lt_mem_nhds (by linarith))
  have h2 : ∀ᶠ s in l, c s < t / 4 := hc.eventually (gt_mem_nhds (by linarith))
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => 8 * (∑ p, |f p - f e|) ^ 2 * (t / 2)⁻¹)
    (Eventually.of_forall fun s => (measurable_drop A b lam f (τ s) e (c s)).aestronglyMeasurable) ?_
    (integrable_const _) (Eventually.of_forall fun X => ?_)
  · filter_upwards [h1, h2] with s h1 h2
    refine Eventually.of_forall fun X => ?_
    have hp : ∀ x, 0 < τ s x := fun x => by linarith [h1 x]
    have h := drop_bound hA b lam f hp X e (c := c s) (by linarith [h1 e])
    rw [Real.norm_eq_abs, abs_of_nonneg h.1]
    refine h.2.trans (mul_le_mul_of_nonneg_left (inv_anti₀ (by linarith) (h1 e).le) (by positivity))
  · have hzn := zz_neg (b := b) (lam := lam) (τ := fun _ => t) (fun _ => ht) X
    have hz : Tendsto (fun s => zz b lam (τ s) X) l (𝓝 (zz b lam (fun _ => t) X)) := by
      refine tendsto_pi_nhds.2 fun x => ?_
      have : Continuous fun r : ℝ => ((b x + (lam - r) * X x : ℝ) : ℂ) - Complex.I * (r : ℂ) := by fun_prop
      exact (this.tendsto t).comp (hτ x)
    have hg : ∀ x y, Tendsto (fun s => gr A (zz b lam (τ s) X) x y) l (𝓝 (gr A (zz b lam (fun _ => t) X) x y)) :=
      fun x y => (continuousAt_gr (det_ne_zero hA hzn) x y).tendsto.comp hz
    have hd : Tendsto (fun s => drift A (zz b lam (τ s) X) (τ s) f e) l
        (𝓝 (drift A (zz b lam (fun _ => t) X) (fun _ => t) f e)) := by
      unfold drift
      exact tendsto_finsetSum _ fun p _ => ((hτ p).mul_const _).mul ((hg p e).norm.pow 2)
    have hi : Tendsto (fun s => (gr A (zz b lam (τ s) X) e e).im) l (𝓝 (gr A (zz b lam (fun _ => t) X) e e).im) :=
      (Complex.continuous_im.tendsto _).comp (hg e e)
    unfold drop
    refine ((hd.pow 2).div (hi.sub (hc.mul ((hg e e).norm.pow 2))) ?_).const_mul 4
    rw [zero_mul, sub_zero]
    exact (im_gr_pos hA hzn e).ne'

end Anderson3D.CauchyFlow
