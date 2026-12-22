import Anderson3D.DiffuExt

set_option linter.unusedSectionVars false

/-!
# Diffusion, analytic part: from the two-sided dual comparison to the action of the final kernel

`final_det`: at one stage boundary, if the inverse form of the final record is `α X_s + (1-α) diag(p⁻²)` up to the
factor `1 ± η`, then `F β` is close to `p v` for every `v` that almost minimizes the fixed-stage functional.
-/

namespace Anderson3D.Diffu

open Set Filter Topology Anderson3D AndersonTools Anderson3D.Operator TrialUpdates
open scoped BigOperators ComplexConjugate Matrix

noncomputable section

variable {L : ℕ} [NeZero L]

lemma norm_sq_two (a b : ℂ) : ‖a + b‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := by
  have h := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le a b) 2
  nlinarith [sq_nonneg (‖a‖ - ‖b‖)]

lemma norm_sq_three (a b c : ℂ) : ‖a + (b + c)‖ ^ 2 ≤ 3 * ‖a‖ ^ 2 + 3 * ‖b‖ ^ 2 + 3 * ‖c‖ ^ 2 := by
  have h := pow_le_pow_left₀ (norm_nonneg _) ((norm_add_le a (b + c)).trans (add_le_add_right (norm_add_le b c) _)) 2
  nlinarith [sq_nonneg (‖a‖ - ‖b‖), sq_nonneg (‖a‖ - ‖c‖), sq_nonneg (‖b‖ - ‖c‖)]

lemma alg_fin {a A P b η α e N g x y : ℝ} (ha : 0 ≤ a) (hA : 0 ≤ A) (hP : 0 ≤ P) (hb : 0 ≤ b) (hη : 0 ≤ η) (hα : 0 ≤ α)
    (he : 0 ≤ e) (hN : 0 ≤ N) (hg : 0 ≤ g) (h1 : x ≤ a * (A * (η * N) + α * P * N) + b * e * N) (h2 : y ≤ g) :
    2 * x + 2 * y ≤ (2 * (a * (A + P) + b) + 2) * ((η + α + e) * N + g) := by
  have e1 : (a * (A + P) + b) * ((η + α + e) * N) - (a * (A * (η * N) + α * P * N) + b * e * N) =
      N * (a * (A * (α + e) + P * (η + e)) + b * (η + α)) := by ring
  have h3 : 0 ≤ N * (a * (A * (α + e) + P * (η + e)) + b * (η + α)) := by positivity
  have h4 : 0 ≤ (a * (A + P) + b) * g := by positivity
  have h5 : 0 ≤ (η + α + e) * N := by positivity
  linarith

/-- Edge weights of `dir`. -/
def dw (r : StageRec L) (t : ℝ) (e : Torus3D L × Torus3D L) : ℝ := 1 / 2 * (t * r.d e.1 * r.d e.2 * ‖r.g e.1 e.2‖ ^ 2)

lemma dir_eq (r : StageRec L) (t : ℝ) : r.dir t = gE (dw r t) Prod.fst Prod.snd := by
  funext f
  rw [StageRec.dir, gE, Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun l _ => by rw [dw]; ring

/-- Charge of a potential. -/
def ch (r : StageRec L) (t : ℝ) (f : Torus3D L → ℂ) (i : Torus3D L) : ℂ :=
  ∑ l, ((t * r.d i * r.d l * ‖r.g i l‖ ^ 2 : ℝ) : ℂ) * (f i - f l)

lemma gB_dw (r : StageRec L) (t : ℝ) (hs : r.gᵀ = r.g) (f h : Torus3D L → ℂ) :
    gB (dw r t) Prod.fst Prod.snd f h = rp (ch r t f) h := by
  have hg : ∀ i l, r.g l i = r.g i l := fun i l => congrFun (congrFun hs i) l
  set A : Torus3D L → Torus3D L → ℝ := fun i l => t * r.d i * r.d l * ‖r.g i l‖ ^ 2 with hA
  have hAs : ∀ i l, A l i = A i l := fun i l => by simp only [hA, hg i l]; ring
  have h1 : rp (ch r t f) h = ∑ i, ∑ l, A i l * (conj (f i - f l) * h i).re := by
    simp only [rp, ch, map_sum, Finset.sum_mul, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => ?_
    rw [map_mul, Complex.conj_ofReal, mul_assoc, Complex.re_ofReal_mul]
  have h2 : ∑ i, ∑ l, A i l * (conj (f i - f l) * h l).re = - rp (ch r t f) h := by
    rw [h1, Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [hAs, show f l - f i = -(f i - f l) by ring, map_neg, neg_mul, Complex.neg_re]; ring
  rw [gB, Fintype.sum_prod_type]
  have h3 : ∀ i l, dw r t (i, l) * (conj (f i - f l) * (h i - h l)).re =
      1 / 2 * (A i l * (conj (f i - f l) * h i).re) - 1 / 2 * (A i l * (conj (f i - f l) * h l).re) := fun i l => by
    rw [mul_sub, Complex.sub_re, dw]; ring
  simp only [h3, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [h2, ← h1]; ring

lemma dw_nonneg {r : StageRec L} {t : ℝ} (ht : 0 ≤ t) (hd : ∀ x, 0 ≤ r.d x) (e : Torus3D L × Torus3D L) : 0 ≤ dw r t e := by
  have := hd e.1; have := hd e.2; unfold dw; positivity

lemma ch_sum (r : StageRec L) (t : ℝ) (hs : r.gᵀ = r.g) (f : Torus3D L → ℂ) : ∑ i, ch r t f i = 0 := by
  have h := gB_dw r t hs f fun _ => ∑ i, ch r t f i
  rw [gB, rp] at h
  simp only [sub_self, mul_zero, Complex.zero_re, Finset.sum_const_zero] at h
  rw [← Complex.re_sum, ← Finset.sum_mul, ← map_sum, mul_comm, Complex.mul_conj, Complex.ofReal_re] at h
  exact Complex.normSq_eq_zero.1 h.symm

/-- Weights of the mass term. -/
def ms (rm : StageRec L) (α : ℝ) (x : Torus3D L) : ℝ := rm.p x ^ 2 / (1 - α)

/-- The fixed-stage functional with the input `β`. -/
def EnF (rs rm : StageRec L) (ts α : ℝ) (β v : Torus3D L → ℂ) : ℝ :=
  En (fun e => α⁻¹ * dw rs ts e) Prod.fst Prod.snd (ms rm α) (fun x => β x / rm.p x) v

/-- Constant in `final_det`. -/
def Kfin (c C cl B : ℝ) : ℝ :=
  2 * (3 * (c / C)⁻¹ ^ 2 * (6 * B ^ 2 / cl + (6 * (C / c) ^ 2 * (B / (c / C))) ^ 2) + 3 * B ^ 2) + 2

/-- Properties of the final record that are used. -/
structure FinRec (rm : StageRec L) (T c C e cl : ℝ) : Prop where
  c0 : 0 < c
  C0 : 0 < C
  cl0 : 0 < cl
  T0 : 0 < T
  e0 : 0 ≤ e
  e1 : e ≤ 1
  supp : ∀ x, x ∉ rm.D → rm.a x = 0 ∧ rm.d x = 0
  bounds : ∀ x ∈ rm.D, c ≤ rm.a x ∧ rm.a x ≤ C ∧ c ≤ rm.d x ∧ rm.d x ≤ C
  symm : rm.gᵀ = rm.g
  ward : ∀ x, (rm.g x x).im = T * ∑ l, rm.d l * ‖rm.g x l‖ ^ 2
  reset : ∀ x, |rm.d x * (rm.g x x).im - rm.p x ^ 2| ≤ e * rm.p x ^ 2
  bdd : ∀ z, rm.Neutral z → DBdd (rm.dir T) z
  low : ∀ z, rm.Neutral z → cl * Traces.vecNormSq z ≤ rm.inv T z

namespace FinRec

variable {rm : StageRec L} {T c C e cl : ℝ} (h : FinRec rm T c C e cl)
include h

lemma p_bounds {x : Torus3D L} (hx : x ∈ rm.D) : c / C ≤ rm.p x ∧ rm.p x ≤ C / c := by
  obtain ⟨h1, h2, h3, h4⟩ := h.bounds x hx
  have h5 : 0 < rm.a x := h.c0.trans_le h1
  exact ⟨div_le_div₀ (h.c0.le.trans h3) h3 h5 h2, div_le_div₀ h.C0.le h4 h.c0 h1⟩

lemma p_zero {x : Torus3D L} (hx : x ∉ rm.D) : rm.p x = 0 := by rw [StageRec.p, (h.supp x hx).2, zero_div]

lemma p_nonneg (x : Torus3D L) : 0 ≤ rm.p x := by
  by_cases hx : x ∈ rm.D
  · exact (div_pos h.c0 h.C0).le.trans (h.p_bounds hx).1
  · rw [h.p_zero hx]

lemma d_nonneg (x : Torus3D L) : 0 ≤ rm.d x := by
  by_cases hx : x ∈ rm.D
  · exact h.c0.le.trans (h.bounds x hx).2.2.1
  · rw [(h.supp x hx).2]

/-- Ward identity and reset: the charge of `β/p` is `p β - p F β` up to the reset error. -/
lemma charge_eq {β : Torus3D L → ℂ} {x : Torus3D L} (hx : x ∈ rm.D) :
    (rm.p x : ℂ) * rapp (rm.F T) β x = β x / rm.p x * ((rm.d x * (rm.g x x).im : ℝ) : ℂ) - ch rm T (fun x => β x / rm.p x) x := by
  have hp : (rm.p x : ℂ) ≠ 0 := by exact_mod_cast ((div_pos h.c0 h.C0).trans_le (h.p_bounds hx).1).ne'
  rw [h.ward, ch, rapp, Finset.mul_sum]
  simp only [mul_sub, Finset.sum_sub_distrib]
  have h1 : ∑ l, ((T * rm.d x * rm.d l * ‖rm.g x l‖ ^ 2 : ℝ) : ℂ) * (β x / rm.p x) =
      β x / rm.p x * ((rm.d x * (T * ∑ l, rm.d l * ‖rm.g x l‖ ^ 2) : ℝ) : ℂ) := by
    rw [← Finset.sum_mul, ← Complex.ofReal_sum, mul_comm]
    congr 2; rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ => by ring
  rw [h1, sub_sub_cancel]
  refine Finset.sum_congr rfl fun l _ => ?_
  by_cases hl : l ∈ rm.D
  · have hpl : (rm.p l : ℂ) ≠ 0 := by exact_mod_cast ((div_pos h.c0 h.C0).trans_le (h.p_bounds hl).1).ne'
    have ha : ∀ {y}, y ∈ rm.D → (rm.p y : ℝ) * rm.a y = rm.d y := fun {y} hy =>
      div_mul_cancel₀ _ (h.c0.trans_le (h.bounds y hy).1).ne'
    rw [StageRec.F, ← ha hx, ← ha hl]
    push_cast; field_simp
  · rw [StageRec.F, (h.supp l hl).1, (h.supp l hl).2]; simp

/-- **Action of the final kernel.** -/
theorem final_det {rs : StageRec L} {ts α η B : ℝ} (hts : 0 ≤ ts) (hds : ∀ x, 0 ≤ rs.d x) (hα : 0 < α) (hα1 : α ≤ 1 / 2)
    (hη : 0 ≤ η) (hη1 : η ≤ 1 / 2) (hB : 0 ≤ B) (hbs : ∀ z, rm.Neutral z → DBdd (rs.dir ts) z)
    (hcmp : ∀ z, rm.Neutral z → (1 - η) * (α * rs.inv ts z + (1 - α) * ∑ x, ‖z x‖ ^ 2 / rm.p x ^ 2) ≤ rm.inv T z ∧
      rm.inv T z ≤ (1 + η) * (α * rs.inv ts z + (1 - α) * ∑ x, ‖z x‖ ^ 2 / rm.p x ^ 2))
    {β : Torus3D L → ℂ} (hβ : ∀ x, ‖β x‖ ≤ B) :
    ∃ v₀ : Torus3D L → ℂ, (∀ x, ‖v₀ x‖ ≤ 2 * (B / (c / C))) ∧ EnF rs rm ts α β v₀ ≤ 2 * B ^ 2 * (L : ℝ) ^ 3 ∧
      ∀ v, ∑ x, ‖rapp (rm.F T) β x - rm.p x * v x‖ ^ 2 ≤
        Kfin c C cl B * ((η + α + e) * (L : ℝ) ^ 3 + (EnF rs rm ts α β v - EnF rs rm ts α β v₀)) := by
  have hq : 0 < c / C := div_pos h.c0 h.C0
  have hα2 : 0 < 1 - α := by linarith
  set f : Torus3D L → ℂ := fun x => β x / rm.p x with hf
  have hR : 0 ≤ B / (c / C) := by positivity
  have hfb : ∀ x, ‖f x‖ ≤ B / (c / C) := fun x => by
    by_cases hx : x ∈ rm.D
    · rw [hf]; dsimp only
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (h.p_nonneg x)]
      exact div_le_div₀ hB (hβ x) hq (h.p_bounds hx).1
    · rw [hf]; dsimp only
      rw [h.p_zero hx]; simpa using hR
  have hm : ∀ x, 0 ≤ ms rm α x := fun x => by unfold ms; positivity
  have hw : ∀ e, 0 ≤ dw rs ts e := dw_nonneg hts hds
  have hw1 : ∀ e, 0 ≤ dw rm T e := dw_nonneg h.T0.le h.d_nonneg
  have hwα : ∀ e, 0 ≤ α⁻¹ * dw rs ts e := fun e => mul_nonneg (inv_nonneg.2 hα.le) (hw e)
  obtain ⟨v₀, hv1, hv2⟩ := exists_minim (s := Prod.fst) (r := Prod.snd) hwα hm (f := f) hR fun x =>
    ⟨(Complex.abs_re_le_norm _).trans (hfb x), (Complex.abs_im_le_norm _).trans (hfb x)⟩
  have hv0b : ∀ x, ‖v₀ x‖ ≤ 2 * (B / (c / C)) := fun x => by
    have := Complex.norm_le_abs_re_add_abs_im (v₀ x)
    linarith [(hv1 x).1, (hv1 x).2]
  set z : Torus3D L → ℂ := fun x => (ms rm α x : ℂ) * (f x - v₀ x) with hz
  set ζ := ch rm T f with hζ
  have hmz : ∀ x, x ∉ rm.D → ms rm α x = 0 := fun x hx => by rw [ms, h.p_zero hx]; simp
  have hzN : rm.Neutral z := ⟨fun x hx => by simp [hz, hmz x hx], euler_sum hv2⟩
  have hζ0 : ∀ x, x ∉ rm.D → ζ x = 0 := fun x hx => by
    rw [hζ, ch]; exact Finset.sum_eq_zero fun l _ => by rw [(h.supp x hx).2]; simp
  have hζN : rm.Neutral ζ := ⟨hζ0, ch_sum rm T h.symm f⟩
  have hE0 : EnF rs rm ts α β v₀ ≤ 2 * B ^ 2 * (L : ℝ) ^ 3 := by
    have h1 : EnF rs rm ts α β 0 ≤ 2 * B ^ 2 * (L : ℝ) ^ 3 := by
      have h2 : ∀ x, ms rm α x * ‖f x - (0 : Torus3D L → ℂ) x‖ ^ 2 ≤ 2 * B ^ 2 := fun x => by
        by_cases hx : x ∈ rm.D
        · have hp : 0 < rm.p x := hq.trans_le (h.p_bounds hx).1
          rw [Pi.zero_apply, sub_zero, ms, hf]; dsimp only
          rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hp.le, div_pow, div_mul_div_comm, mul_comm (1 - α), mul_div_mul_left _ _ (by positivity),
            div_le_iff₀ hα2]
          have := pow_le_pow_left₀ (norm_nonneg _) (hβ x) 2
          nlinarith [sq_nonneg B]
        · rw [hmz x hx, zero_mul]; positivity
      rw [EnF, En]
      have h3 : gE (fun e => α⁻¹ * dw rs ts e) Prod.fst Prod.snd (0 : Torus3D L → ℂ) = 0 := by simp [gE]
      rw [h3, zero_add]
      refine (Finset.sum_le_card_nsmul _ _ _ fun x _ => h2 x).trans (le_of_eq ?_)
      rw [Finset.card_univ, nsmul_eq_mul, card_torus]; ring
    have h2 := euler_gap hv2 0
    have h3 := gE_nonneg (s := Prod.fst) (r := Prod.snd) hwα (0 - v₀)
    have h4 : 0 ≤ ∑ i, ms rm α i * ‖(0 : Torus3D L → ℂ) i - v₀ i‖ ^ 2 := Finset.sum_nonneg fun i _ => mul_nonneg (hm i) (sq_nonneg _)
    have h5 : EnF rs rm ts α β 0 = EnF rs rm ts α β v₀ + _ + _ := h2
    linarith
  refine ⟨v₀, hv0b, hE0, fun v => ?_⟩
  -- closeness of the charges
  have hsum1 : ∀ y : Torus3D L → ℂ, ∑ x, ‖y x‖ ^ 2 / ms rm α x = (1 - α) * ∑ x, ‖y x‖ ^ 2 / rm.p x ^ 2 := fun y => by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [ms]; by_cases hp : rm.p x = 0
    · simp [hp]
    · field_simp
  have hsum2 : ∑ x, ms rm α x * ‖f x - v₀ x‖ ^ 2 = (1 - α) * ∑ x, ‖z x‖ ^ 2 / rm.p x ^ 2 := by
    rw [← hsum1]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [hz]; dsimp only
    rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    by_cases hp : ms rm α x = 0
    · simp [hp]
    · field_simp
  have hbig := dual_transfer (V := Torus3D L) hw hw1 hα hη hη1 hm (f := f) (v := v₀) (ζ := ζ) (s := Prod.fst) (r := Prod.snd)
    (s' := Prod.fst) (r' := Prod.snd) (gB_dw rm T h.symm f) (fun x hx => by
      by_cases hxD : x ∈ rm.D
      · exfalso
        have hp : 0 < rm.p x := hq.trans_le (h.p_bounds hxD).1
        have : 0 < ms rm α x := by unfold ms; positivity
        exact this.ne' hx
      · exact hζ0 x hxD) hv2
    (by rw [← dir_eq]; exact hbs ζ hζN) (by rw [← dir_eq]; exact h.bdd z hzN)
    (by rw [← dir_eq, ← dir_eq, hsum1]; exact (hcmp ζ hζN).1)
    (by rw [← dir_eq, ← dir_eq, hsum2]; exact (hcmp z hzN).2)
  have hdiff : rm.Neutral (ζ - z) := ⟨fun x hx => by rw [Pi.sub_apply, hζ0 x hx, hzN.1 x hx, sub_zero], by
    simp only [Pi.sub_apply, Finset.sum_sub_distrib]; rw [hζN.2, hzN.2, sub_zero]⟩
  have hN : (0 : ℝ) < (L : ℝ) ^ 3 := by have := NeZero.pos L; positivity
  have hclose : ∑ x, ‖(ζ - z) x‖ ^ 2 ≤ 6 * B ^ 2 / cl * (η * (L : ℝ) ^ 3) := by
    have h0 : rm.inv T (ζ - z) ≤ 3 * η * EnF rs rm ts α β v₀ := by
      rw [StageRec.inv, dir_eq]; exact hbig
    have h1 := (h.low _ hdiff).trans h0
    have h2 : cl * ∑ x, ‖(ζ - z) x‖ ^ 2 ≤ 3 * η * (2 * B ^ 2 * (L : ℝ) ^ 3) :=
      h1.trans (mul_le_mul_of_nonneg_left hE0 (by positivity))
    rw [div_mul_eq_mul_div, le_div_iff₀ h.cl0]; linarith
  -- pointwise estimate
  set P2 : ℝ := (6 * (C / c) ^ 2 * (B / (c / C))) ^ 2 with hP2
  have hpt : ∀ x, ‖rapp (rm.F T) β x - rm.p x * v₀ x‖ ^ 2 ≤ 3 * (c / C)⁻¹ ^ 2 * (‖(ζ - z) x‖ ^ 2 + α * P2) + 3 * B ^ 2 * e := fun x => by
    by_cases hx : x ∈ rm.D
    · obtain ⟨hp1, hp2⟩ := h.p_bounds hx
      have hp : 0 < rm.p x := hq.trans_le hp1
      have hpc : (rm.p x : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
      set δ : ℝ := rm.d x * (rm.g x x).im - rm.p x ^ 2 with hδ
      have e1 : (rm.p x : ℂ) * (rapp (rm.F T) β x - rm.p x * v₀ x) = -(ζ - z) x + (-(α : ℂ) * z x + f x * (δ : ℂ)) := by
        have hz1 : (1 - α : ℂ) * z x = (rm.p x : ℂ) ^ 2 * (f x - v₀ x) := by
          have : (1 - α : ℂ) ≠ 0 := by exact_mod_cast hα2.ne'
          rw [hz]; dsimp only; rw [ms]; push_cast; field_simp
        have e2 := h.charge_eq (β := β) hx
        have e3 : ((rm.d x * (rm.g x x).im : ℝ) : ℂ) = (rm.p x : ℂ) ^ 2 + δ := by rw [hδ]; push_cast; ring
        rw [mul_sub, e2, e3, Pi.sub_apply]
        have e4 : β x / rm.p x = f x := rfl
        rw [e4]; linear_combination -hz1
      have hzb : ‖z x‖ ≤ 6 * (C / c) ^ 2 * (B / (c / C)) := by
        rw [hz]; dsimp only
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hm x)]
        have h1 : ms rm α x ≤ 2 * (C / c) ^ 2 := by
          rw [ms, div_le_iff₀ hα2]
          have := pow_le_pow_left₀ hp.le hp2 2
          nlinarith [sq_nonneg (C / c)]
        have h2 : ‖f x - v₀ x‖ ≤ 3 * (B / (c / C)) := by
          have := norm_sub_le (f x) (v₀ x); linarith [hfb x, hv0b x]
        calc _ ≤ 2 * (C / c) ^ 2 * (3 * (B / (c / C))) := mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
          _ = _ := by ring
      have hzα : ‖-(α : ℂ) * z x‖ ^ 2 ≤ α * P2 := by
        rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg hα.le, mul_pow]
        have h1 := pow_le_pow_left₀ (norm_nonneg _) hzb 2
        have h2 : α ^ 2 ≤ α := by nlinarith
        exact mul_le_mul h2 h1 (sq_nonneg _) hα.le
      have hδb : ‖f x * (δ : ℂ)‖ ^ 2 ≤ rm.p x ^ 2 * (B ^ 2 * e) := by
        have h1 : ‖f x‖ * rm.p x ≤ B := by
          rw [hf]; dsimp only
          rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hp.le, div_mul_cancel₀ _ hp.ne']; exact hβ x
        have h2 : ‖f x * (δ : ℂ)‖ ≤ rm.p x * (B * e) := by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          calc _ ≤ ‖f x‖ * (e * rm.p x ^ 2) := mul_le_mul_of_nonneg_left (h.reset x) (norm_nonneg _)
            _ = (‖f x‖ * rm.p x) * (e * rm.p x) := by ring
            _ ≤ B * (e * rm.p x) := mul_le_mul_of_nonneg_right h1 (mul_nonneg h.e0 hp.le)
            _ = _ := by ring
        calc _ ≤ (rm.p x * (B * e)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h2 2
          _ = rm.p x ^ 2 * (B ^ 2 * e ^ 2) := by ring
          _ ≤ _ := by
            have : e ^ 2 ≤ e := by nlinarith [h.e0, h.e1]
            gcongr
      have h3 : ‖(rm.p x : ℂ) * (rapp (rm.F T) β x - rm.p x * v₀ x)‖ ^ 2 ≤ 3 * (‖(ζ - z) x‖ ^ 2 + α * P2) + 3 * (rm.p x ^ 2 * (B ^ 2 * e)) := by
        rw [e1]
        have a1 := norm_sq_three (-(ζ - z) x) (-(α : ℂ) * z x) (f x * (δ : ℂ))
        rw [norm_neg] at a1
        linarith
      rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg hp.le] at h3
      have h4 : ‖rapp (rm.F T) β x - rm.p x * v₀ x‖ ^ 2 ≤
          (rm.p x)⁻¹ ^ 2 * (3 * (‖(ζ - z) x‖ ^ 2 + α * P2)) + 3 * (B ^ 2 * e) := by
        have h5 := mul_le_mul_of_nonneg_left h3 (sq_nonneg (rm.p x)⁻¹)
        have h6 : (rm.p x)⁻¹ ^ 2 * (rm.p x ^ 2 * ‖rapp (rm.F T) β x - rm.p x * v₀ x‖ ^ 2) = ‖rapp (rm.F T) β x - rm.p x * v₀ x‖ ^ 2 := by
          field_simp
        have h7 : (rm.p x)⁻¹ ^ 2 * (3 * (‖(ζ - z) x‖ ^ 2 + α * P2) + 3 * (rm.p x ^ 2 * (B ^ 2 * e))) =
            (rm.p x)⁻¹ ^ 2 * (3 * (‖(ζ - z) x‖ ^ 2 + α * P2)) + 3 * (B ^ 2 * e) := by field_simp
        rwa [h6, h7] at h5
      have h8 : (rm.p x)⁻¹ ^ 2 ≤ (c / C)⁻¹ ^ 2 := pow_le_pow_left₀ (inv_nonneg.2 hp.le) (inv_anti₀ hq hp1) 2
      have h9 : 0 ≤ 3 * (‖(ζ - z) x‖ ^ 2 + α * P2) := by positivity
      nlinarith [mul_le_mul_of_nonneg_right h8 h9]
    · have h1 : rapp (rm.F T) β x = 0 := by
        rw [rapp]; exact Finset.sum_eq_zero fun l _ => by rw [StageRec.F, (h.supp x hx).1]; simp
      rw [h1, h.p_zero hx]
      have := h.e0
      simp; positivity
  -- comparison with `v`
  have hgap : ∑ x, rm.p x ^ 2 * ‖v x - v₀ x‖ ^ 2 ≤ EnF rs rm ts α β v - EnF rs rm ts α β v₀ := by
    have h2 : EnF rs rm ts α β v = EnF rs rm ts α β v₀ + _ + _ := euler_gap hv2 v
    have h3 := gE_nonneg (s := Prod.fst) (r := Prod.snd) hwα (v - v₀)
    have h4 : ∑ x, rm.p x ^ 2 * ‖v x - v₀ x‖ ^ 2 ≤ ∑ x, ms rm α x * ‖v x - v₀ x‖ ^ 2 :=
      Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_right (by
        rw [ms, le_div_iff₀ hα2]; nlinarith [sq_nonneg (rm.p x)]) (sq_nonneg _)
    linarith
  have hgap0 : 0 ≤ EnF rs rm ts α β v - EnF rs rm ts α β v₀ := le_trans (Finset.sum_nonneg fun x _ => by positivity) hgap
  have hsplit : ∀ x, ‖rapp (rm.F T) β x - rm.p x * v x‖ ^ 2 ≤ 2 * ‖rapp (rm.F T) β x - rm.p x * v₀ x‖ ^ 2 +
      2 * (rm.p x ^ 2 * ‖v x - v₀ x‖ ^ 2) := fun x => by
    have e1 : rapp (rm.F T) β x - rm.p x * v x = (rapp (rm.F T) β x - rm.p x * v₀ x) - rm.p x * (v x - v₀ x) := by ring
    have a1 := norm_sq_two (rapp (rm.F T) β x - rm.p x * v₀ x) (-(rm.p x * (v x - v₀ x)))
    rw [← sub_eq_add_neg, ← e1, norm_neg] at a1
    have a2 : ‖(rm.p x : ℂ) * (v x - v₀ x)‖ ^ 2 = rm.p x ^ 2 * ‖v x - v₀ x‖ ^ 2 := by
      rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    rw [← a2]; exact a1
  have hN1 : ∑ _x : Torus3D L, (1 : ℝ) = (L : ℝ) ^ 3 := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, card_torus, mul_one]
  have hsumv : ∑ x, ‖rapp (rm.F T) β x - rm.p x * v₀ x‖ ^ 2 ≤
      3 * (c / C)⁻¹ ^ 2 * (6 * B ^ 2 / cl * (η * (L : ℝ) ^ 3) + α * P2 * (L : ℝ) ^ 3) + 3 * B ^ 2 * e * (L : ℝ) ^ 3 := by
    refine (Finset.sum_le_sum fun x _ => hpt x).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_add_distrib]
    have e1 : ∑ _x : Torus3D L, α * P2 = α * P2 * (L : ℝ) ^ 3 := by rw [← hN1, Finset.mul_sum]; simp
    have e2 : ∑ _x : Torus3D L, 3 * B ^ 2 * e = 3 * B ^ 2 * e * (L : ℝ) ^ 3 := by rw [← hN1, Finset.mul_sum]; simp
    rw [e1, e2]
    gcongr
  refine (Finset.sum_le_sum fun x _ => hsplit x).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have hA : 0 ≤ 6 * B ^ 2 / cl := by have := h.cl0; positivity
  exact alg_fin (by positivity) hA (sq_nonneg _) (by positivity) hη hα.le h.e0 hN.le hgap0 hsumv hgap

end FinRec

end

end Anderson3D.Diffu
