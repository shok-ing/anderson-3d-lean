import Anderson3D.Cauchy2DGreen

/-!
# Closing one absorbing port by a Cauchy variable

`P` is a finite set of ports, `σ p` the site of the port `p`, `a p` its strength. The absorption at a site is the sum
of the strengths there. `Qe σ a G f = 2 ∑ a_p a_q ‖G‖² (f_p - f_q)²` is the Dirichlet energy of the port data `f`.

* `close_one_eq`: replace a part `c` of the absorption at the port `p₀` by the real potential `c w`, `w` standard Cauchy.
  The mean energy drops by exactly `4 (∑_p a_p (f_p - f_{p₀}) ‖G‖²)² E |κ|²`.
* `close_one`: hence it does not increase.

`V` is any finite set, `A` any real symmetric matrix, the real potential is arbitrary. Symmetry of `A` is essential.
-/

open MeasureTheory Filter Topology Matrix Finset

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false

namespace Anderson3D.Cauchy2D

variable {V : Type*} [Fintype V] [DecidableEq V] {P : Type*} [Fintype P] [DecidableEq P]

/-- Total strength of the ports at `x`. -/
def fib (σ : P → V) (a : P → ℝ) (x : V) : ℝ := ∑ p, if σ p = x then a p else 0

/-- Dirichlet energy of the data `f` on the ports. -/
noncomputable def Qe (σ : P → V) (a : P → ℝ) (G : Matrix V V ℂ) (f : P → ℝ) : ℝ :=
  2 * ∑ p, ∑ q, a p * a q * ‖G (σ p) (σ q)‖ ^ 2 * (f p - f q) ^ 2

lemma Qe_nonneg {σ : P → V} {a : P → ℝ} (ha : ∀ p, 0 ≤ a p) (G : Matrix V V ℂ) (f : P → ℝ) : 0 ≤ Qe σ a G f :=
  mul_nonneg (by norm_num) (Finset.sum_nonneg fun p _ => Finset.sum_nonneg fun q _ =>
    mul_nonneg (mul_nonneg (mul_nonneg (ha p) (ha q)) (sq_nonneg _)) (sq_nonneg _))

lemma sum_fib (σ : P → V) (a : P → ℝ) (g : V → ℝ) : ∑ q, a q * g (σ q) = ∑ x, fib σ a x * g x := by
  simp only [fib, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [Finset.sum_eq_single (σ q)]
  · simp
  · intro x _ hx; simp [Ne.symm hx]
  · simp

/-- The energy in terms of the diagonal and the products `f_p f_q`. -/
lemma Qe_expand {A : Matrix V V ℝ} (hA : A.IsSymm) {z : V → ℂ} (h : (op A z).det ≠ 0) {σ : P → V} {a : P → ℝ}
    (hT : ∀ x, -(z x).im = fib σ a x) (f : P → ℝ) :
    Qe σ a (gr A z) f = 4 * ∑ p, a p * f p ^ 2 * (gr A z (σ p) (σ p)).im
      - 4 * ∑ p, ∑ q, a p * f p * (a q * f q) * ‖gr A z (σ p) (σ q)‖ ^ 2 := by
  have h1 : ∀ p, ∑ q, a q * ‖gr A z (σ p) (σ q)‖ ^ 2 = (gr A z (σ p) (σ p)).im := fun p => by
    rw [sum_fib σ a (fun y => ‖gr A z (σ p) y‖ ^ 2), ← ward' hA h]
    exact Finset.sum_congr rfl fun y _ => by rw [hT]
  have h2 : ∑ p, ∑ q, a p * a q * ‖gr A z (σ p) (σ q)‖ ^ 2 * f p ^ 2
      = ∑ p, a p * f p ^ 2 * (gr A z (σ p) (σ p)).im := by
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [← h1 p, Finset.mul_sum]
    exact Finset.sum_congr rfl fun q _ => by ring
  have h3 : ∑ p, ∑ q, a p * a q * ‖gr A z (σ p) (σ q)‖ ^ 2 * f q ^ 2
      = ∑ p, a p * f p ^ 2 * (gr A z (σ p) (σ p)).im := by
    rw [← h2, Finset.sum_comm]
    exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by rw [gr_symm hA]; ring
  have h4 : ∑ p, ∑ q, a p * a q * ‖gr A z (σ p) (σ q)‖ ^ 2 * (f p - f q) ^ 2
      = ∑ p, ∑ q, a p * a q * ‖gr A z (σ p) (σ q)‖ ^ 2 * f p ^ 2
        + ∑ p, ∑ q, a p * a q * ‖gr A z (σ p) (σ q)‖ ^ 2 * f q ^ 2
        - 2 * ∑ p, ∑ q, a p * f p * (a q * f q) * ‖gr A z (σ p) (σ q)‖ ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun q _ => by ring
  rw [Qe, h4, h2, h3]
  ring

lemma Qe_sub_const (σ : P → V) (a : P → ℝ) (G : Matrix V V ℂ) (f : P → ℝ) (c : ℝ) :
    Qe σ a G (fun p => f p - c) = Qe σ a G f := by
  simp only [Qe, sub_sub_sub_cancel_right]

/-- The diagonal after an amount `c` of the absorption at `e` has been turned into the potential `c w`. -/
noncomputable def shut (z : V → ℂ) (e : V) (c : ℝ) (w : ℂ) : V → ℂ := z + Pi.single e ((c : ℂ) * (w + Complex.I))

lemma shut_apply (z : V → ℂ) (e : V) (c : ℝ) (w : ℂ) (x : V) :
    shut z e c w x = z x + if x = e then (c : ℂ) * (w + Complex.I) else 0 := by
  simp [shut, Pi.single_apply]

lemma shut_neg_I (z : V → ℂ) (e : V) (c : ℝ) : shut z e c (-Complex.I) = z := by simp [shut]

lemma shut_im (z : V → ℂ) (e : V) (c : ℝ) (w : ℂ) (x : V) :
    (shut z e c w x).im = (z x).im + if x = e then c * (w.im + 1) else 0 := by
  rw [shut_apply]; split_ifs <;> simp

section Shut

variable {A : Matrix V V ℝ} (hA : A.IsSymm) {z : V → ℂ} (hz : ∀ x, (z x).im < 0) {e : V} {c : ℝ} (hc : 0 ≤ c)
  (hce : (z e).im + c < 0)
include hA hz hc hce

lemma shut_im_le {w : ℂ} (hw : w ∈ LH) (x : V) : (shut z e c w x).im ≤ (z x).im + if x = e then c else 0 := by
  rw [shut_im]
  split_ifs
  · have : w.im ≤ 0 := hw
    nlinarith
  · rfl

lemma shut_neg_im (x : V) : (z x).im + (if x = e then c else 0) < 0 := by
  split_ifs with h
  · rw [h]; exact hce
  · simpa using hz x

lemma shut_im_neg {w : ℂ} (hw : w ∈ LH) (x : V) : (shut z e c w x).im < 0 :=
  (shut_im_le hA hz hc hce hw x).trans_lt (shut_neg_im hA hz hc hce x)

lemma norm_shut_le {w : ℂ} (hw : w ∈ LH) (x y : V) : ‖gr A (shut z e c w) x y‖
    ≤ 1 + (-((z x).im + if x = e then c else 0))⁻¹ * (-((z y).im + if y = e then c else 0))⁻¹ := by
  have h1 := norm_gr_sq_le hA (shut_im_neg hA hz hc hce hw) x y
  have h2 : ∀ x, (-(shut z e c w x).im)⁻¹ ≤ (-((z x).im + if x = e then c else 0))⁻¹ := fun x =>
    inv_anti₀ (by linarith [shut_neg_im hA hz hc hce x]) (by linarith [shut_im_le hA hz hc hce hw x])
  have h3 : ∀ x, 0 ≤ (-(shut z e c w x).im)⁻¹ := fun x =>
    inv_nonneg.2 (by linarith [shut_im_neg hA hz hc hce hw x])
  have h4 := h1.trans (mul_le_mul (h2 x) (h2 y) (h3 y) ((h3 x).trans (h2 x)))
  nlinarith [sq_nonneg (‖gr A (shut z e c w) x y‖ - 1), norm_nonneg (gr A (shut z e c w) x y)]

lemma diff_shut {w : ℂ} (hw : w ∈ LH) (x y : V) : DifferentiableAt ℂ (fun w => gr A (shut z e c w) x y) w := by
  refine differentiableAt_gr (fun x => ?_) (det_ne_zero hA (shut_im_neg hA hz hc hce hw)) x y
  simp only [shut_apply]
  split_ifs <;> fun_prop

/-- The mean of the closed resolvent is the open one. -/
lemma mean_shut (x y : V) : ∫ w : ℝ, gr A (shut z e c w) x y ∂cau = gr A z x y := by
  have := cau_mean (f := fun w => gr A (shut z e c w) x y)
    (fun w hw => (diff_shut hA hz hc hce hw x y).continuousAt.continuousWithinAt)
    (fun w hw => (diff_shut hA hz hc hce (le_of_lt (show w.im < 0 from hw)) x y).differentiableWithinAt)
    (fun w hw => norm_shut_le hA hz hc hce hw x y)
  rw [this, shut_neg_I]

lemma cont_shut (x y : V) : Continuous fun w : ℝ => gr A (shut z e c w) x y := by
  refine continuous_iff_continuousAt.2 fun w => ?_
  exact (diff_shut hA hz hc hce (ofReal_mem_LH w) x y).continuousAt.comp (f := fun w : ℝ => (w : ℂ)) (by fun_prop)

lemma integrable_shut (x y : V) : Integrable (fun w : ℝ => gr A (shut z e c w) x y) cau :=
  Integrable.of_bound (cont_shut hA hz hc hce x y).aestronglyMeasurable _
    (Eventually.of_forall fun w => norm_shut_le hA hz hc hce (ofReal_mem_LH w) x y)

lemma integrable_shut_sq (x y : V) : Integrable (fun w : ℝ => ‖gr A (shut z e c w) x y‖ ^ 2) cau := by
  refine Integrable.of_bound ((cont_shut hA hz hc hce x y).norm.pow 2).aestronglyMeasurable
    ((1 + (-((z x).im + if x = e then c else 0))⁻¹ * (-((z y).im + if y = e then c else 0))⁻¹) ^ 2)
    (Eventually.of_forall fun w => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_shut_le hA hz hc hce (ofReal_mem_LH w) x y) 2

/-- The factor in the rank-one formula. -/
noncomputable def kap (A : Matrix V V ℝ) (z : V → ℂ) (e : V) (c : ℝ) (w : ℂ) : ℂ :=
  (c : ℂ) * (w + Complex.I) / (1 + (c : ℂ) * (w + Complex.I) * gr A z e e)

lemma shut_sub {w : ℂ} (hw : w ∈ LH) (x y : V) :
    gr A (shut z e c w) x y - gr A z x y = -kap A z e c w * (gr A z x e * gr A z e y) :=
  (gr_update (det_ne_zero hA hz) (det_ne_zero hA (shut_im_neg hA hz hc hce hw))).2 x y

/-- Second moment of the closed resolvent. -/
lemma mean_shut_sq (x y : V) : ∫ w : ℝ, ‖gr A (shut z e c w) x y‖ ^ 2 ∂cau
    = ‖gr A z x y‖ ^ 2 + ∫ w : ℝ, ‖kap A z e c w‖ ^ 2 * (‖gr A z x e‖ ^ 2 * ‖gr A z e y‖ ^ 2) ∂cau := by
  have h1 : ∀ w : ℝ, ‖kap A z e c w‖ ^ 2 * (‖gr A z x e‖ ^ 2 * ‖gr A z e y‖ ^ 2)
      = ‖gr A (shut z e c w) x y‖ ^ 2 + (‖gr A z x y‖ ^ 2
        - 2 * (gr A (shut z e c w) x y * (starRingEnd ℂ) (gr A z x y)).re) := by
    intro w
    rw [← mul_pow, ← mul_pow, ← norm_mul, ← norm_mul, ← norm_neg, ← neg_mul,
      ← shut_sub hA hz hc hce (ofReal_mem_LH w) x y, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
      ← Complex.normSq_eq_norm_sq, Complex.normSq_sub]
    ring
  have hi : Integrable (fun w : ℝ => (gr A (shut z e c w) x y * (starRingEnd ℂ) (gr A z x y)).re) cau :=
    ((integrable_shut hA hz hc hce x y).mul_const _).re
  have h2 : ∫ w : ℝ, (gr A (shut z e c w) x y * (starRingEnd ℂ) (gr A z x y)).re ∂cau = ‖gr A z x y‖ ^ 2 := by
    have : ∫ w : ℝ, (gr A (shut z e c w) x y * (starRingEnd ℂ) (gr A z x y)).re ∂cau
        = (∫ w : ℝ, gr A (shut z e c w) x y * (starRingEnd ℂ) (gr A z x y) ∂cau).re :=
      Complex.reCLM.integral_comp_comm ((integrable_shut hA hz hc hce x y).mul_const _)
    rw [this, integral_mul_const, mean_shut hA hz hc hce, Complex.mul_conj, Complex.ofReal_re,
      Complex.normSq_eq_norm_sq]
  have hi' : Integrable (fun w : ℝ => ‖gr A z x y‖ ^ 2
      - 2 * (gr A (shut z e c w) x y * (starRingEnd ℂ) (gr A z x y)).re) cau := (integrable_const _).sub (hi.const_mul 2)
  have h3 : ∫ w : ℝ, (‖gr A z x y‖ ^ 2 - 2 * (gr A (shut z e c w) x y * (starRingEnd ℂ) (gr A z x y)).re) ∂cau
      = ‖gr A z x y‖ ^ 2 - 2 * ‖gr A z x y‖ ^ 2 := by
    rw [integral_sub (integrable_const _) (hi.const_mul 2), integral_const_mul, h2]
    simp
  have h4 : ∫ w : ℝ, ‖kap A z e c w‖ ^ 2 * (‖gr A z x e‖ ^ 2 * ‖gr A z e y‖ ^ 2) ∂cau
      = ∫ w : ℝ, (‖gr A (shut z e c w) x y‖ ^ 2 + (‖gr A z x y‖ ^ 2
        - 2 * (gr A (shut z e c w) x y * (starRingEnd ℂ) (gr A z x y)).re)) ∂cau := integral_congr_ae (Eventually.of_forall h1)
  rw [h4, integral_add (integrable_shut_sq hA hz hc hce x y) hi', h3]
  ring

/-- **Exact drop of the mean energy** when a part `c` of the port `p₀` is closed by a Cauchy variable. -/
theorem close_one_eq {σ : P → V} {a : P → ℝ} (hT : ∀ x, -(z x).im = fib σ a x) {p₀ : P} (hp : σ p₀ = e) (f : P → ℝ) :
    ∫ w : ℝ, Qe σ (a - Pi.single p₀ c) (gr A (shut z e c w)) f ∂cau
      = Qe σ a (gr A z) f
        - 4 * ((∑ p, a p * (f p - f p₀) * ‖gr A z (σ p) e‖ ^ 2) ^ 2 * ∫ w : ℝ, ‖kap A z e c w‖ ^ 2 ∂cau) := by
  set g : P → ℝ := fun p => f p - f p₀ with hg
  have hg0 : ∀ p, (a - Pi.single p₀ c : P → ℝ) p * g p = a p * g p := by
    intro p
    by_cases h : p = p₀
    · subst h; simp [hg]
    · simp [h]
  have hT' : ∀ w : ℝ, ∀ x, -(shut z e c w x).im = fib σ (a - Pi.single p₀ c) x := by
    intro w x
    have h1 : fib σ (a - Pi.single p₀ c) x = fib σ a x - if x = e then c else 0 := by
      have h2 : (if x = e then c else 0) = ∑ p, if σ p = x then (Pi.single p₀ c : P → ℝ) p else 0 := by
        rw [Finset.sum_eq_single p₀]
        · simp [hp, eq_comm]
        · intro p _ h; simp [h]
        · simp
      rw [h2, fib, fib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun p _ => ?_
      by_cases h : σ p = x <;> simp [h]
    rw [h1, ← hT, shut_im]
    simp only [Complex.ofReal_im, zero_add, mul_one]
    ring
  have hexp : ∀ w : ℝ, Qe σ (a - Pi.single p₀ c) (gr A (shut z e c w)) f
      = 4 * ∑ p, a p * g p ^ 2 * (gr A (shut z e c w) (σ p) (σ p)).im
        - 4 * ∑ p, ∑ q, a p * g p * (a q * g q) * ‖gr A (shut z e c w) (σ p) (σ q)‖ ^ 2 := by
    intro w
    rw [← Qe_sub_const _ _ _ f (f p₀), Qe_expand hA (det_ne_zero hA (shut_im_neg hA hz hc hce (ofReal_mem_LH w))) (hT' w)]
    simp only [show ∀ p, f p - f p₀ = g p from fun _ => rfl, hg0]
    congr 2
    refine Finset.sum_congr rfl fun p _ => ?_
    have := hg0 p
    rw [pow_two, ← mul_assoc, this]
    ring
  have hI1 : ∀ p, Integrable (fun w : ℝ => a p * g p ^ 2 * (gr A (shut z e c w) (σ p) (σ p)).im) cau := fun p =>
    (integrable_shut hA hz hc hce _ _).im.const_mul _
  have hI2 : ∀ p q, Integrable (fun w : ℝ => a p * g p * (a q * g q) * ‖gr A (shut z e c w) (σ p) (σ q)‖ ^ 2) cau :=
    fun p q => (integrable_shut_sq hA hz hc hce _ _).const_mul _
  simp only [hexp]
  rw [integral_sub ((integrable_finsetSum _ fun p _ => hI1 p).const_mul 4)
      ((integrable_finsetSum _ fun p _ => integrable_finsetSum _ fun q _ => hI2 p q).const_mul 4),
    integral_const_mul, integral_const_mul, integral_finsetSum _ fun p _ => hI1 p,
    integral_finsetSum _ fun p _ => integrable_finsetSum _ fun q _ => hI2 p q]
  have him : ∀ x, ∫ w : ℝ, (gr A (shut z e c w) x x).im ∂cau = (gr A z x x).im := fun x => by
    have : ∫ w : ℝ, (gr A (shut z e c w) x x).im ∂cau = (∫ w : ℝ, gr A (shut z e c w) x x ∂cau).im :=
      Complex.imCLM.integral_comp_comm (integrable_shut hA hz hc hce x x)
    rw [this, mean_shut hA hz hc hce]
  simp only [integral_finsetSum _ fun q _ => hI2 _ q, integral_const_mul, him, mean_shut_sq hA hz hc hce,
    integral_mul_const, mul_add, Finset.sum_add_distrib]
  rw [← Qe_sub_const _ _ _ f (f p₀), Qe_expand hA (det_ne_zero hA hz) hT]
  have hsq : ∑ p, ∑ q, a p * g p * (a q * g q) *
      ((∫ w : ℝ, ‖kap A z e c w‖ ^ 2 ∂cau) * (‖gr A z (σ p) e‖ ^ 2 * ‖gr A z e (σ q)‖ ^ 2))
      = (∑ p, a p * g p * ‖gr A z (σ p) e‖ ^ 2) ^ 2 * ∫ w : ℝ, ‖kap A z e c w‖ ^ 2 ∂cau := by
    rw [pow_two, Finset.sum_mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [gr_symm hA z e (σ q)]
    ring
  rw [hsq]
  ring

/-- **Monotonicity.** Closing a part of a port by an independent Cauchy variable does not increase the
mean energy of data fixed beforehand. -/
theorem close_one {σ : P → V} {a : P → ℝ} (hT : ∀ x, -(z x).im = fib σ a x) {p₀ : P} (hp : σ p₀ = e) (f : P → ℝ) :
    ∫ w : ℝ, Qe σ (a - Pi.single p₀ c) (gr A (shut z e c w)) f ∂cau ≤ Qe σ a (gr A z) f := by
  rw [close_one_eq hA hz hc hce hT hp]
  have : 0 ≤ ∫ w : ℝ, ‖kap A z e c w‖ ^ 2 ∂cau := integral_nonneg fun w => sq_nonneg _
  nlinarith [mul_nonneg (sq_nonneg (∑ p, a p * (f p - f p₀) * ‖gr A z (σ p) e‖ ^ 2)) this]

end Shut

end Anderson3D.Cauchy2D
