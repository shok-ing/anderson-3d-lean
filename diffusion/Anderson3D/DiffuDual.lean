import Anderson3D.DiffuDefs

set_option linter.unusedSectionVars false

/-!
# Diffusion, analytic part: minimization of a Dirichlet form with a mass term, by duality

`gE w s r v = ∑_e w_e |v(s e) - v(r e)|²` for nonnegative weights on finitely many oriented edges. `exists_minim`:
the functional `gE + ∑ m |f - v|²` has a minimizer with values in the square that contains the values of `f`, and its
Euler equation holds. `dual_transfer`: two-sided comparison of dual forms gives closeness of the charges.
-/

namespace Anderson3D.Diffu

open Set Filter Topology Anderson3D AndersonTools
open scoped BigOperators ComplexConjugate

noncomputable section

variable {V E : Type*} [Fintype V] [Fintype E]

/-- Real pairing. -/
def rp (z h : V → ℂ) : ℝ := ∑ i, (conj (z i) * h i).re

lemma rp_eq (z h : V → ℂ) : rp z h = (Traces.cInner z h).re := by
  rw [rp, Traces.cInner, Complex.re_sum]; rfl

lemma rp_add_right (z h h' : V → ℂ) : rp z (h + h') = rp z h + rp z h' := by
  simp only [rp, Pi.add_apply, mul_add, Complex.add_re, Finset.sum_add_distrib]
lemma rp_sub_right (z h h' : V → ℂ) : rp z (h - h') = rp z h - rp z h' := by
  simp only [rp, Pi.sub_apply, mul_sub, Complex.sub_re, Finset.sum_sub_distrib]
lemma rp_sub_left (z z' h : V → ℂ) : rp (z - z') h = rp z h - rp z' h := by
  simp only [rp, Pi.sub_apply, map_sub, sub_mul, Complex.sub_re, Finset.sum_sub_distrib]
lemma rp_smul_right (c : ℝ) (z h : V → ℂ) : rp z (fun i => (c : ℂ) * h i) = c * rp z h := by
  simp only [rp, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [mul_left_comm, Complex.re_ofReal_mul]

/-- Graph energy. -/
def gE (w : E → ℝ) (s r : E → V) (v : V → ℂ) : ℝ := ∑ e, w e * ‖v (s e) - v (r e)‖ ^ 2

/-- Its real polar form. -/
def gB (w : E → ℝ) (s r : E → V) (v h : V → ℂ) : ℝ := ∑ e, w e * (conj (v (s e) - v (r e)) * (h (s e) - h (r e))).re

lemma nsq_add (a b : ℂ) : ‖a + b‖ ^ 2 = ‖a‖ ^ 2 + 2 * (conj a * b).re + ‖b‖ ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
    Complex.normSq_apply, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.conj_re, Complex.conj_im]; ring

variable {w : E → ℝ} {s r : E → V}

lemma gE_nonneg (hw : ∀ e, 0 ≤ w e) (v : V → ℂ) : 0 ≤ gE w s r v :=
  Finset.sum_nonneg fun e _ => mul_nonneg (hw e) (sq_nonneg _)

lemma gE_add (v h : V → ℂ) : gE w s r (v + h) = gE w s r v + 2 * gB w s r v h + gE w s r h := by
  simp only [gE, gB, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Pi.add_apply, Pi.add_apply, show v (s e) + h (s e) - (v (r e) + h (r e)) = (v (s e) - v (r e)) + (h (s e) - h (r e)) by ring,
    nsq_add]; ring

lemma gE_smul (c : ℝ) (v : V → ℂ) : gE w s r (fun i => (c : ℂ) * v i) = c ^ 2 * gE w s r v := by
  simp only [gE, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [← mul_sub, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]; ring

lemma gB_smul (c : ℝ) (v h : V → ℂ) : gB w s r v (fun i => (c : ℂ) * h i) = c * gB w s r v h := by
  simp only [gB, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [← mul_sub, mul_left_comm (conj _), Complex.re_ofReal_mul]; ring

lemma gB_self (v : V → ℂ) : gB w s r v v = gE w s r v := by
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [mul_comm (conj _), Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]

lemma gB_young (hw : ∀ e, 0 ≤ w e) (v h : V → ℂ) : 2 * gB w s r v h - gE w s r h ≤ gE w s r v := by
  simp only [gE, gB, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun e _ => ?_
  have h1 := sq_nonneg ‖(v (s e) - v (r e)) + -(h (s e) - h (r e))‖
  rw [nsq_add, norm_neg, mul_neg, Complex.neg_re] at h1
  nlinarith [hw e]

/-- Full functional. -/
def En (w : E → ℝ) (s r : E → V) (m : V → ℝ) (f v : V → ℂ) : ℝ := gE w s r v + ∑ i, m i * ‖f i - v i‖ ^ 2

/-- Clamp to the square of half side `R`. -/
def clamp (R : ℝ) (z : ℂ) : ℂ := ⟨max (-R) (min R z.re), max (-R) (min R z.im)⟩

lemma abs_clamp_sub (R x y : ℝ) : |max (-R) (min R x) - max (-R) (min R y)| ≤ |x - y| :=
  ((abs_max_sub_max_le_max (-R) (min R x) (-R) (min R y)).trans (by simp)).trans
    ((abs_min_sub_min_le_max R x R y).trans (by simp) : |min R x - min R y| ≤ |x - y|)

lemma norm_clamp_sub (R : ℝ) (x y : ℂ) : ‖clamp R x - clamp R y‖ ^ 2 ≤ ‖x - y‖ ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.normSq_apply]
  have h1 := sq_le_sq' (neg_le_of_abs_le ((abs_clamp_sub R x.re y.re).trans (le_refl _))) (le_of_abs_le (abs_clamp_sub R x.re y.re))
  have h2 := sq_le_sq' (neg_le_of_abs_le ((abs_clamp_sub R x.im y.im).trans (le_refl _))) (le_of_abs_le (abs_clamp_sub R x.im y.im))
  rw [sq_abs] at h1 h2
  simp only [clamp, Complex.sub_re, Complex.sub_im]
  nlinarith

lemma clamp_of_mem {R : ℝ} {z : ℂ} (h1 : |z.re| ≤ R) (h2 : |z.im| ≤ R) : clamp R z = z := by
  rw [abs_le] at h1 h2
  apply Complex.ext <;> simp [clamp, h1.1, h1.2, h2.1, h2.2]

lemma clamp_mem {R : ℝ} (hR : 0 ≤ R) (z : ℂ) : |(clamp R z).re| ≤ R ∧ |(clamp R z).im| ≤ R := by
  constructor <;> rw [abs_le] <;> exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

/-- **Bounded minimizer with its Euler equation.** -/
theorem exists_minim (hw : ∀ e, 0 ≤ w e) {m : V → ℝ} (hm : ∀ i, 0 ≤ m i) {f : V → ℂ} {R : ℝ} (hR : 0 ≤ R)
    (hf : ∀ i, |(f i).re| ≤ R ∧ |(f i).im| ≤ R) :
    ∃ v : V → ℂ, (∀ i, |(v i).re| ≤ R ∧ |(v i).im| ≤ R) ∧
      ∀ h, gB w s r v h = rp (fun i => (m i : ℂ) * (f i - v i)) h := by
  classical
  let K : Set (V → ℂ) := {v | ∀ i, |(v i).re| ≤ R ∧ |(v i).im| ≤ R}
  have hK : IsCompact K := by
    refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
    · have : K = ⋂ i, {v : V → ℂ | |(v i).re| ≤ R} ∩ {v : V → ℂ | |(v i).im| ≤ R} := by ext v; simp [K]
      rw [this]
      exact isClosed_iInter fun i => (isClosed_le (by fun_prop) continuous_const).inter (isClosed_le (by fun_prop) continuous_const)
    · refine (Metric.isBounded_closedBall (x := (0 : V → ℂ)) (r := R + R)).subset fun v hv => ?_
      rw [mem_closedBall_zero_iff]
      refine (pi_norm_le_iff_of_nonneg (by linarith)).2 fun i => ?_
      exact (Complex.norm_le_abs_re_add_abs_im _).trans (add_le_add (hv i).1 (hv i).2)
  obtain ⟨v, hv, hmin⟩ := hK.exists_isMinOn (f := En w s r m f) ⟨0, fun i => by simp [hR]⟩ (by
    unfold En gE; fun_prop)
  refine ⟨v, hv, fun h => ?_⟩
  have hall : ∀ g, En w s r m f v ≤ En w s r m f g := fun g => by
    refine (hmin (show (fun i => clamp R (g i)) ∈ K from fun i => clamp_mem hR (g i))).trans ?_
    unfold En gE
    refine add_le_add (Finset.sum_le_sum fun e _ => mul_le_mul_of_nonneg_left (norm_clamp_sub R _ _) (hw e))
      (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (hm i))
    have := norm_clamp_sub R (f i) (g i)
    rwa [clamp_of_mem (hf i).1 (hf i).2] at this
  -- expansion along a line
  have hexp : ∀ c : ℝ, En w s r m f (v + fun i => (c : ℂ) * h i) = En w s r m f v +
      2 * c * (gB w s r v h - rp (fun i => (m i : ℂ) * (f i - v i)) h) + c ^ 2 * (gE w s r h + ∑ i, m i * ‖h i‖ ^ 2) := fun c => by
    have h1 : ∑ i, m i * ‖f i - (v + fun i => (c : ℂ) * h i) i‖ ^ 2 = ∑ i, m i * ‖f i - v i‖ ^ 2 -
        2 * c * rp (fun i => (m i : ℂ) * (f i - v i)) h + c ^ 2 * ∑ i, m i * ‖h i‖ ^ 2 := by
      simp only [rp, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Pi.add_apply, show f i - (v i + (c : ℂ) * h i) = (f i - v i) + ((-c : ℝ) : ℂ) * h i by push_cast; ring, nsq_add,
        norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_left_comm (conj _), Complex.re_ofReal_mul, map_mul,
        Complex.conj_ofReal, mul_assoc (m i : ℂ), Complex.re_ofReal_mul]; ring
    rw [En, En, gE_add, gE_smul, gB_smul, h1]; ring
  set a := gB w s r v h - rp (fun i => (m i : ℂ) * (f i - v i)) h with ha
  set b := gE w s r h + ∑ i, m i * ‖h i‖ ^ 2 with hb
  have hb0 : 0 ≤ b := add_nonneg (gE_nonneg hw h) (Finset.sum_nonneg fun i _ => mul_nonneg (hm i) (sq_nonneg _))
  have h2 : ∀ c : ℝ, 0 ≤ 2 * c * a + c ^ 2 * b := fun c => by
    have := hall (v + fun i => (c : ℂ) * h i); rw [hexp] at this; linarith
  have h3 := h2 (-a / (b + 1))
  have h4 : 2 * (-a / (b + 1)) * a + (-a / (b + 1)) ^ 2 * b = -(a ^ 2 * (b + 2)) / (b + 1) ^ 2 := by
    field_simp; ring
  rw [h4, le_div_iff₀ (by positivity), zero_mul] at h3
  have h5 : a ^ 2 = 0 := by nlinarith [sq_nonneg a]
  linarith [pow_eq_zero_iff (two_ne_zero) |>.1 h5]

section Euler

variable {m : V → ℝ} {f v : V → ℂ} (hv : ∀ h, gB w s r v h = rp (fun i => (m i : ℂ) * (f i - v i)) h)
include hv

lemma euler_sum : ∑ i, (m i : ℂ) * (f i - v i) = 0 := by
  have h := hv fun _ => ∑ i, (m i : ℂ) * (f i - v i)
  rw [gB, rp] at h
  simp only [sub_self, mul_zero, Complex.zero_re, Finset.sum_const_zero] at h
  rw [← Complex.re_sum, ← Finset.sum_mul, ← map_sum, mul_comm, Complex.mul_conj, Complex.ofReal_re] at h
  exact Complex.normSq_eq_zero.1 h.symm

lemma euler_energy : rp (fun i => (m i : ℂ) * (f i - v i)) f = En w s r m f v := by
  have h1 := hv v
  rw [gB_self] at h1
  have h2 : rp (fun i => (m i : ℂ) * (f i - v i)) (f - v) = ∑ i, m i * ‖f i - v i‖ ^ 2 := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Pi.sub_apply, map_mul, Complex.conj_ofReal, mul_assoc, Complex.re_ofReal_mul, mul_comm (conj _), Complex.mul_conj,
      Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  rw [rp_sub_right, ← h1] at h2
  rw [En]; linarith

lemma euler_gap (h : V → ℂ) : En w s r m f h = En w s r m f v + gE w s r (h - v) + ∑ i, m i * ‖h i - v i‖ ^ 2 := by
  have h1 := gE_add (w := w) (s := s) (r := r) v (h - v)
  rw [add_sub_cancel, hv] at h1
  have h2 : ∑ i, m i * ‖f i - h i‖ ^ 2 = ∑ i, m i * ‖f i - v i‖ ^ 2 - 2 * rp (fun i => (m i : ℂ) * (f i - v i)) (h - v) +
      ∑ i, m i * ‖h i - v i‖ ^ 2 := by
    simp only [rp, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [show f i - h i = (f i - v i) + -(h i - v i) by ring, nsq_add, norm_neg, mul_neg, Complex.neg_re, Pi.sub_apply, map_mul,
      Complex.conj_ofReal, mul_assoc (m i : ℂ), Complex.re_ofReal_mul]; ring
  rw [En, En, h1, h2]; ring

lemma euler_young (hw : ∀ e, 0 ≤ w e) (h : V → ℂ) : 2 * rp (fun i => (m i : ℂ) * (f i - v i)) h - gE w s r h ≤ gE w s r v := by
  rw [← hv]; exact gB_young hw v h

end Euler

/-! ### Dual forms -/

/-- The set of which `dualForm` is the supremum is bounded. -/
def DBdd (D : (V → ℂ) → ℝ) (z : V → ℂ) : Prop := BddAbove {y : ℝ | ∃ f : V → ℂ, y = 2 * (Traces.cInner z f).re - D f}

lemma le_dual {D : (V → ℂ) → ℝ} {z : V → ℂ} (h : DBdd D z) (f : V → ℂ) : 2 * rp z f - D f ≤ SweepCommit.dualForm D z := by
  rw [rp_eq]; exact le_csSup h ⟨f, rfl⟩

lemma dual_le {D : (V → ℂ) → ℝ} {z : V → ℂ} {M : ℝ} (h : ∀ f, 2 * rp z f - D f ≤ M) : SweepCommit.dualForm D z ≤ M :=
  csSup_le ⟨_, 0, rfl⟩ fun y ⟨f, hy⟩ => by rw [hy, ← rp_eq]; exact h f

/-- The supremum of an unbounded set of reals is zero by convention, so a positive value means boundedness. -/
lemma dbdd_of_pos {D : (V → ℂ) → ℝ} {z : V → ℂ} (h : 0 < SweepCommit.dualForm D z) : DBdd D z := by
  by_contra hc
  have h2 : SweepCommit.dualForm D z = 0 := Real.sSup_of_not_bddAbove hc
  exact h.ne' h2

lemma dbdd_zero {D : (V → ℂ) → ℝ} (hD : ∀ f, 0 ≤ D f) : DBdd D (0 : V → ℂ) :=
  ⟨0, fun y ⟨f, hy⟩ => by rw [hy, ← rp_eq, rp]; simp [hD f]⟩

/-- Data of the comparison at the final stage. `D₁` is the final form with charge `ζ` of the input `f`, `D₀` the form of
the fixed stage; on the charges used, the dual of `D₁` is `α D₀* + (1-α) ∑ |z|²/p²` up to the factor `1 ± η`. -/
theorem dual_transfer {w₀ : E → ℝ} (hw : ∀ e, 0 ≤ w₀ e) {E' : Type*} [Fintype E'] {w₁ : E' → ℝ} (hw1 : ∀ e, 0 ≤ w₁ e)
    {s' r' : E' → V} {α η : ℝ} (hα : 0 < α) (hη : 0 ≤ η) (hη1 : η ≤ 1 / 2) {m : V → ℝ} (hm : ∀ i, 0 ≤ m i)
    {f v ζ : V → ℂ} (hζ : ∀ h, gB w₁ s' r' f h = rp ζ h) (hζm : ∀ i, m i = 0 → ζ i = 0)
    (hv : ∀ h, gB (fun e => α⁻¹ * w₀ e) s r v h = rp (fun i => (m i : ℂ) * (f i - v i)) h)
    (hb : DBdd (gE w₀ s r) ζ)
    (hb1 : DBdd (gE w₁ s' r') fun i => (m i : ℂ) * (f i - v i))
    (hlow : (1 - η) * (α * SweepCommit.dualForm (gE w₀ s r) ζ + ∑ i, ‖ζ i‖ ^ 2 / m i) ≤ SweepCommit.dualForm (gE w₁ s' r') ζ)
    (hup : SweepCommit.dualForm (gE w₁ s' r') (fun i => (m i : ℂ) * (f i - v i)) ≤
      (1 + η) * (α * SweepCommit.dualForm (gE w₀ s r) (fun i => (m i : ℂ) * (f i - v i)) + ∑ i, m i * ‖f i - v i‖ ^ 2)) :
    SweepCommit.dualForm (gE w₁ s' r') (ζ - fun i => (m i : ℂ) * (f i - v i)) ≤
      3 * η * En (fun e => α⁻¹ * w₀ e) s r m f v := by
  set z : V → ℂ := fun i => (m i : ℂ) * (f i - v i) with hz
  set 𝓔 := En (fun e => α⁻¹ * w₀ e) s r m f v with hE
  have hwα : ∀ e, 0 ≤ α⁻¹ * w₀ e := fun e => mul_nonneg (inv_nonneg.2 hα.le) (hw e)
  have hsc : ∀ h, gE (fun e => α⁻¹ * w₀ e) s r h = α⁻¹ * gE w₀ s r h := fun h => by
    simp only [gE, Finset.mul_sum, mul_assoc]
  have hE0 : 0 ≤ 𝓔 := add_nonneg (gE_nonneg hwα v) (Finset.sum_nonneg fun i _ => mul_nonneg (hm i) (sq_nonneg _))
  -- dual of the fixed stage at `z`
  have h1 : α * SweepCommit.dualForm (gE w₀ s r) z ≤ gE (fun e => α⁻¹ * w₀ e) s r v := by
    rw [← le_div_iff₀' hα]
    refine dual_le fun h => ?_
    rw [le_div_iff₀' hα]
    have := euler_young hv hwα fun i => (α : ℂ) * h i
    rw [rp_smul_right, gE_smul, hsc] at this
    calc _ = 2 * (α * rp z h) - α ^ 2 * (α⁻¹ * gE w₀ s r h) := by field_simp
      _ ≤ _ := this
  have h2 : SweepCommit.dualForm (gE w₁ s' r') z ≤ (1 + η) * 𝓔 := by
    refine hup.trans (mul_le_mul_of_nonneg_left ?_ (by linarith))
    rw [hE, En]; linarith
  -- the final form
  have h3 : rp ζ f = gE w₁ s' r' f := by rw [← hζ, gB_self]
  have h4 : SweepCommit.dualForm (gE w₁ s' r') ζ ≤ gE w₁ s' r' f := dual_le fun h => by rw [← hζ]; exact gB_young hw1 f h
  have hef : rp z f = 𝓔 := euler_energy hv
  -- upper bound of the final form
  set lam := (1 - η)⁻¹ with hlam
  have hη2 : 0 < 1 - η := by linarith
  have hlam0 : 0 < lam := inv_pos.2 hη2
  have h5 : 2 * rp ζ v ≤ lam * gE (fun e => α⁻¹ * w₀ e) s r v + (1 - η) * (α * SweepCommit.dualForm (gE w₀ s r) ζ) := by
    have := le_dual hb fun i => ((lam * α⁻¹ : ℝ) : ℂ) * v i
    rw [rp_smul_right, gE_smul] at this
    have h6 := mul_le_mul_of_nonneg_left this (mul_nonneg hη2.le hα.le)
    rw [hsc]
    have e1 : (1 - η) * α * (2 * (lam * α⁻¹ * rp ζ v) - (lam * α⁻¹) ^ 2 * gE w₀ s r v) =
        2 * rp ζ v - lam * (α⁻¹ * gE w₀ s r v) := by rw [hlam]; field_simp
    rw [e1] at h6; linarith
  have h6 : 2 * rp ζ (f - v) ≤ lam * ∑ i, m i * ‖f i - v i‖ ^ 2 + (1 - η) * ∑ i, ‖ζ i‖ ^ 2 / m i := by
    simp only [rp, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    rcases (hm i).eq_or_lt with h | h
    · rw [hζm i h.symm, ← h]; simp
    · have h7 : (conj (ζ i) * (f - v) i).re ≤ ‖ζ i‖ * ‖f i - v i‖ := by
        refine (Complex.re_le_norm _).trans ?_
        rw [norm_mul, RCLike.norm_conj]; rfl
      have h8 : 2 * (‖ζ i‖ * ‖f i - v i‖) ≤ lam * (m i * ‖f i - v i‖ ^ 2) + (1 - η) * (‖ζ i‖ ^ 2 / m i) := by
        have h9 : lam * (m i * ‖f i - v i‖ ^ 2) + (1 - η) * (‖ζ i‖ ^ 2 / m i) - 2 * (‖ζ i‖ * ‖f i - v i‖) =
            (m i * ‖f i - v i‖ - (1 - η) * ‖ζ i‖) ^ 2 / ((1 - η) * m i) := by rw [hlam]; field_simp; ring
        have : 0 ≤ (m i * ‖f i - v i‖ - (1 - η) * ‖ζ i‖) ^ 2 / ((1 - η) * m i) := by positivity
        linarith
      linarith
  have h7 : gE w₁ s' r' f ≤ lam * 𝓔 := by
    rw [rp_sub_right, h3] at h6
    have h8 : lam * 𝓔 = lam * gE (fun e => α⁻¹ * w₀ e) s r v + lam * ∑ i, m i * ‖f i - v i‖ ^ 2 := by rw [hE, En]; ring
    linarith
  have h8 : lam ≤ 1 + 2 * η := by
    rw [hlam, inv_le_iff_one_le_mul₀ hη2]; nlinarith
  refine dual_le fun h => ?_
  have h9 := le_dual hb1 (f - h)
  have h10 : gE w₁ s' r' (f - h) = gE w₁ s' r' f - 2 * rp ζ h + gE w₁ s' r' h := by
    have h11 := gE_add (w := w₁) (s := s') (r := r') f (fun i => ((-1 : ℝ) : ℂ) * h i)
    rw [gE_smul, gB_smul, hζ] at h11
    have e : (f + fun i => ((-1 : ℝ) : ℂ) * h i) = f - h := by funext i; simp [sub_eq_add_neg]
    rw [e] at h11; rw [h11]; ring
  rw [rp_sub_right, h10, hef] at h9
  rw [rp_sub_left]
  nlinarith

end

end Anderson3D.Diffu
