import Anderson3D.MsdPot
import Anderson3D.MsdOp
import Anderson3D.AugSweepRec

/-!
# The jump of one slot and its parts

Moment proof, step 6. The data of a slot are those of `AugSweep.StepData`, with `P = H = h` and `κ` the
complex conjugation; `StepData.record_eq` is the exact change of `|h|²`.

* `fillK`: the kernel after the slot on the survivors, filled by `M° = M + θ̂ M_x M_x` on pairs with a lost site.
* `jump = delSite (fillK) x θ - M`: the perturbation of the old kernel which gives the new potential (`pot_pivot`).
* `jump_split`: `jump = recR + err`, `recR` the real part of the record, `|err| ≤ 7 θ δ M_x M_x`, and `err = 0` if the pivot
  is lost.
* `recR_main`: `recR` is the main linear term up to the other linear terms and the quadratic terms.
-/

namespace Anderson3D.Msd

open Finset Anderson3D.AugSweep
open AndersonTools
open AndersonTools.Traces (vecNormSq vecNorm OpNormLe)
open scoped BigOperators Matrix ComplexConjugate

noncomputable section

set_option linter.unusedSectionVars false

variable {V U : Type*} [Fintype V] [DecidableEq V] [AddCommGroup V] [Fintype U]
variable {h : Matrix V V ℂ} {a R W O : ℝ}

/-- The record before restriction. -/
abbrev fullR (S : StepData V V U) (h : Matrix V V ℂ) (x : V) (u : U) : Matrix V V ℂ := S.full (starRingEnd ℂ) h h x u

/-- The real part of the record of a slot. -/
def recR (S : StepData V V U) (h : Matrix V V ℂ) (x : V) (u : U) : Matrix V V ℝ := fun i l =>
  if i ∈ S.W x u ∨ l ∈ S.W x u then 0 else (fullR S h x u i l).re

/-- `M + θ̂ M_x M_x`. -/
def pivK (h : Matrix V V ℂ) (x : V) (θh : ℝ) : Matrix V V ℝ := fun i l => sqM h i l + θh * (sqM h i x * sqM h x l)

/-- The kernel after the slot, filled on the lost pairs. -/
def fillK (S : StepData V V U) (h : Matrix V V ℂ) (h' : V → U → Matrix V V ℂ) (θh : V → ℝ) (x : V) (u : U) :
    Matrix V V ℝ := fun i l =>
  if i ∈ S.W x u ∨ l ∈ S.W x u then pivK h x (θh x) i l else ‖h' x u i l‖ ^ 2

/-- The perturbation of the old kernel. -/
def jump (S : StepData V V U) (h : Matrix V V ℂ) (h' : V → U → Matrix V V ℂ) (θ θh : V → ℝ) (x : V) (u : U) :
    Matrix V V ℝ := fun i l => delSite (fillK S h h' θh x u) x (θ x) i l - sqM h i l

/-- One slot of the kernel `h`. `θ` is the weight of the pivot, `θh = θ / (1 - θ M_xx)`. -/
structure SlotEq (S : StepData V V U) (h : Matrix V V ℂ) (h' : V → U → Matrix V V ℂ) (θ θh : V → ℝ) : Prop where
  symm : ∀ i j, h i j = h j i
  zero : (0 : V × V) ∈ S.Q
  hat : ∀ x, S.θ x = (θh x : ℂ)
  upd : ∀ x ∈ S.X, ∀ u, ∀ i ∉ S.W x u, ∀ l ∉ S.W x u,
    h' x u i l = h i l - ∑ p ∈ S.Q, S.c x u p * (h i (x + p.1) * h l (x + p.2))
  θ0 : ∀ x ∈ S.X, 0 ≤ θ x
  small : ∀ x ∈ S.X, θ x * sqM h x x ≤ 1 / 2
  hat_eq : ∀ x ∈ S.X, θh x * (1 - θ x * sqM h x x) = θ x

variable {S : StepData V V U} {h' : V → U → Matrix V V ℂ} {θ θh : V → ℝ}

lemma SlotEq.fill_eq (hS : SlotEq S h h' θ θh) {x : V} (hx : x ∈ S.X) (u : U) (i l : V) :
    fillK S h h' θh x u i l = pivK h x (θh x) i l + recR S h x u i l := by
  unfold fillK recR
  split_ifs with hl
  · rw [add_zero]
  · obtain ⟨hi, hl⟩ := not_or.1 hl
    have h1 := S.record_eq (starRingEnd ℂ) h h (fun z => Complex.conj_conj z) hS.zero x u (hS.upd x hx u i hi l hl)
    have e : ∀ z : ℂ, z * (starRingEnd ℂ) z = ((‖z‖ ^ 2 : ℝ) : ℂ) := fun z => by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [e, e, e, e, hS.hat x] at h1
    have h2 := congrArg Complex.re h1
    rw [Complex.add_re, Complex.add_re, Complex.ofReal_re, Complex.ofReal_re, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
      Complex.ofReal_re] at h2
    rw [h2]
    unfold pivK sqM
    rw [hS.symm x l]
    ring

/-- Removing the pivot's part from `M°` gives `M`. -/
lemma SlotEq.del_piv (hS : SlotEq S h h' θ θh) {x : V} (hx : x ∈ S.X) (i l : V) :
    delSite (pivK h x (θh x)) x (θ x) i l = sqM h i l := by
  have h1 := hS.small x hx
  have h2 := hS.hat_eq x hx
  have h3 : (1 - θ x * sqM h x x) ≠ 0 := by linarith
  have h4 : θh x = θ x / (1 - θ x * sqM h x x) := by rw [eq_div_iff h3]; exact h2
  have h5 : 1 + θ x * pivK h x (θh x) x x = 1 / (1 - θ x * sqM h x x) := by
    unfold pivK; rw [h4]; field_simp; ring
  unfold delSite
  rw [h5]
  unfold pivK
  rw [h4]
  field_simp
  ring

/-- The error of the split. -/
def errR (S : StepData V V U) (h : Matrix V V ℂ) (h' : V → U → Matrix V V ℂ) (θ θh : V → ℝ) (x : V) (u : U) :
    Matrix V V ℝ := fun i l => jump S h h' θ θh x u i l - recR S h x u i l

/-- The real estimate behind `jump_split`. -/
lemma err_alg {s A B δ di dl : ℝ} (hs1 : 1 ≤ s) (hs2 : s ≤ 2) (hA1 : 1 ≤ A) (hB1 : 1 ≤ B) (hAB : |B - A| ≤ δ / 2)
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1 / 2) (hdi : |di| ≤ δ) (hdl : |dl| ≤ δ) :
    |s ^ 2 * (B - A) / (A * B) - (s * di + s * dl + di * dl) / B| ≤ 7 * δ := by
  have hAB1 : 1 ≤ A * B := one_le_mul_of_one_le_of_one_le hA1 hB1
  have hs4 : s ^ 2 ≤ 4 := by nlinarith
  have hs0 : |s| ≤ 2 := by rw [abs_of_nonneg (by linarith)]; exact hs2
  have b1 : |s ^ 2 * (B - A) / (A * B)| ≤ 2 * δ := by
    rw [abs_div, abs_of_pos (by linarith : 0 < A * B), div_le_iff₀ (by linarith), abs_mul, abs_of_nonneg (sq_nonneg s)]
    calc _ ≤ 4 * (δ / 2) := mul_le_mul hs4 hAB (abs_nonneg _) (by norm_num)
      _ = 2 * δ * 1 := by ring
      _ ≤ 2 * δ * (A * B) := mul_le_mul_of_nonneg_left hAB1 (by linarith)
  have b2 : |(s * di + s * dl + di * dl) / B| ≤ 5 * δ := by
    rw [abs_div, abs_of_pos (by linarith : 0 < B), div_le_iff₀ (by linarith)]
    have q1 : |s * di| ≤ 2 * δ := by rw [abs_mul]; exact mul_le_mul hs0 hdi (abs_nonneg _) (by norm_num)
    have q2 : |s * dl| ≤ 2 * δ := by rw [abs_mul]; exact mul_le_mul hs0 hdl (abs_nonneg _) (by norm_num)
    have q3 : |di * dl| ≤ δ * δ := by rw [abs_mul]; exact mul_le_mul hdi hdl (abs_nonneg _) hδ0
    have q4 : δ * δ ≤ δ := by nlinarith
    calc _ ≤ |s * di| + |s * dl| + |di * dl| := (abs_add_le _ _).trans (add_le_add_left (abs_add_le _ _) _)
      _ ≤ 5 * δ * 1 := by linarith
      _ ≤ 5 * δ * B := mul_le_mul_of_nonneg_left hB1 (by linarith)
  have b3 := abs_sub (s ^ 2 * (B - A) / (A * B)) ((s * di + s * dl + di * dl) / B)
  linarith

/-- **The split of the jump.** `δ` bounds the record in the row of the pivot if the pivot survives. -/
theorem SlotEq.jump_split (hS : SlotEq S h h' θ θh) {x : V} (hx : x ∈ S.X) (u : U) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1 / 2)
    (hδ : x ∉ S.W x u → ∀ i, |recR S h x u i x| ≤ δ * sqM h i x ∧ |recR S h x u x i| ≤ δ * sqM h i x) (i l : V) :
    |errR S h h' θ θh x u i l| ≤ 7 * θ x * δ * (sqM h i x * sqM h l x) := by
  have hsym : ∀ i j, sqM h i j = sqM h j i := fun i j => by unfold sqM; rw [hS.symm]
  have hθ := hS.θ0 x hx
  have hsm := hS.small x hx
  have hM0 : ∀ i j, 0 ≤ sqM h i j := fun i j => sqM_nn i j
  set m := sqM h x x with hm
  set s := 1 / (1 - θ x * m) with hs
  have h3 : (1 - θ x * m) ≠ 0 := by linarith
  have hs1 : 1 ≤ s := by
    rw [hs, le_div_iff₀ (by linarith)]
    nlinarith [mul_nonneg hθ (hM0 x x)]
  have hs2 : s ≤ 2 := by rw [hs, div_le_iff₀ (by linarith)]; linarith
  have h4 : 1 + θh x * m = s := by
    have : θh x = θ x / (1 - θ x * m) := by rw [eq_div_iff h3]; exact hS.hat_eq x hx
    rw [this, hs]; field_simp; ring
  have p1 : ∀ i, pivK h x (θh x) i x = sqM h i x * s := fun i => by unfold pivK; rw [← h4]; ring
  have p2 : ∀ l, pivK h x (θh x) x l = sqM h l x * s := fun l => by unfold pivK; rw [← h4, hsym x l]; ring
  have hdel := hS.del_piv hx i l
  have e1 : errR S h h' θ θh x u i l =
      θ x * (pivK h x (θh x) i x * pivK h x (θh x) x l) / (1 + θ x * pivK h x (θh x) x x) -
      θ x * ((pivK h x (θh x) i x + recR S h x u i x) * (pivK h x (θh x) x l + recR S h x u x l)) /
        (1 + θ x * (pivK h x (θh x) x x + recR S h x u x x)) := by
    unfold errR jump
    rw [← hdel]
    unfold delSite
    rw [hS.fill_eq hx, hS.fill_eq hx, hS.fill_eq hx, hS.fill_eq hx]
    ring
  have hmi := hM0 i x
  have hml := hM0 l x
  by_cases hxW : x ∈ S.W x u
  · have z1 : ∀ i, recR S h x u i x = 0 := fun i => by unfold recR; exact ite_eq_left (Or.inr hxW)
    have z2 : ∀ l, recR S h x u x l = 0 := fun i => by unfold recR; exact ite_eq_left (Or.inl hxW)
    rw [e1, z1, z1, z2, add_zero, add_zero, add_zero, sub_self, abs_zero]
    positivity
  · obtain ⟨di, hdi, hdi'⟩ : ∃ d, recR S h x u i x = sqM h i x * d ∧ |d| ≤ δ := by
      rcases hmi.eq_or_lt with h0 | h0
      · refine ⟨0, ?_, by rw [abs_zero]; exact hδ0⟩
        have := (hδ hxW i).1; rw [← h0, mul_zero] at this
        rw [mul_zero]; exact abs_nonpos_iff.1 this
      · refine ⟨recR S h x u i x / sqM h i x, by field_simp, ?_⟩
        rw [abs_div, abs_of_pos h0, div_le_iff₀ h0]; exact (hδ hxW i).1
    obtain ⟨dl, hdl, hdl'⟩ : ∃ d, recR S h x u x l = sqM h l x * d ∧ |d| ≤ δ := by
      rcases hml.eq_or_lt with h0 | h0
      · refine ⟨0, ?_, by rw [abs_zero]; exact hδ0⟩
        have := (hδ hxW l).2; rw [← h0, mul_zero] at this
        rw [mul_zero]; exact abs_nonpos_iff.1 this
      · refine ⟨recR S h x u x l / sqM h l x, by field_simp, ?_⟩
        rw [abs_div, abs_of_pos h0, div_le_iff₀ h0]; exact (hδ hxW l).2
    have hxx := (hδ hxW x).1
    set r := recR S h x u x x with hr
    have hmx := hM0 x x
    have htm : 0 ≤ θ x * m := mul_nonneg hθ hmx
    obtain ⟨r1, r2⟩ := abs_le.1 hxx
    obtain ⟨i1, i2⟩ := abs_le.1 hdi'
    obtain ⟨l1, l2⟩ := abs_le.1 hdl'
    set A := 1 + θ x * (m * s) with hA
    set B := 1 + θ x * (m * s + r) with hB
    have hA1 : 1 ≤ A := by
      have q1 : 0 ≤ θ x * (m * s) := mul_nonneg hθ (mul_nonneg hmx (zero_le_one.trans hs1))
      linarith
    have hB1 : 1 ≤ B := by
      have q1 : m * 1 ≤ m * s := mul_le_mul_of_nonneg_left hs1 hmx
      have q2 : δ * m ≤ 1 / 2 * m := mul_le_mul_of_nonneg_right hδ1 hmx
      have q3 : 0 ≤ m * s + r := by linarith
      have q4 := mul_nonneg hθ q3
      linarith
    have hAB : |B - A| ≤ δ / 2 := by
      have : B - A = θ x * r := by rw [hA, hB]; ring
      rw [this, abs_mul, abs_of_nonneg hθ]
      calc _ ≤ θ x * (δ * m) := mul_le_mul_of_nonneg_left hxx hθ
        _ = δ * (θ x * m) := by ring
        _ ≤ δ * (1 / 2) := mul_le_mul_of_nonneg_left hsm hδ0
        _ = _ := by ring
    have e2 : errR S h h' θ θh x u i l = θ x * (sqM h i x * sqM h l x) *
        (s ^ 2 * (B - A) / (A * B) - (s * di + s * dl + di * dl) / B) := by
      rw [e1, p1, p2, p1, hdi, hdl]
      have hA0 : A ≠ 0 := by linarith
      have hB0 : B ≠ 0 := by linarith
      rw [← hA, ← hB]
      field_simp
      ring
    have b3 := err_alg hs1 hs2 hA1 hB1 hAB hδ0 hδ1 hdi' hdl'
    rw [e2, abs_mul, abs_of_nonneg (by positivity : 0 ≤ θ x * (sqM h i x * sqM h l x))]
    calc _ ≤ θ x * (sqM h i x * sqM h l x) * (7 * δ) := mul_le_mul_of_nonneg_left b3 (by positivity)
      _ = _ := by ring

/-! ### The record and its main term -/

/-- Absolute value of a linear kernel. -/
def absL (h : Matrix V V ℂ) (p : V × V) (x : V) : Matrix V V ℝ := fun i l => ‖h i (x + p.1)‖ * ‖h l (x + p.2)‖ * ‖h i l‖

/-- Absolute value of a quadratic kernel. -/
def absQ (h : Matrix V V ℂ) (p r : V × V) (x : V) : Matrix V V ℝ := fun i l =>
  ‖h i (x + p.1)‖ * ‖h i (x + r.1)‖ * (‖h l (x + p.2)‖ * ‖h l (x + r.2)‖)

lemma absL_nn (p : V × V) (x i l : V) : 0 ≤ absL h p x i l := by unfold absL; positivity
lemma absQ_nn (p r : V × V) (x i l : V) : 0 ≤ absQ h p r x i l := by unfold absQ; positivity

/-- The coefficient of a quadratic term. -/
abbrev gqR (S : StepData V V U) (x : V) (u : U) (p r : V × V) : ℂ := S.gq (starRingEnd ℂ) x u p r

lemma full_eq (S : StepData V V U) (h : Matrix V V ℂ) (x : V) (u : U) (i l : V) :
    fullR S h x u i l = -(∑ p ∈ S.Q, S.c x u p * (h i (x + p.1) * h l (x + p.2) * conj (h i l))) -
      conj (∑ p ∈ S.Q, S.c x u p * (h i (x + p.1) * h l (x + p.2) * conj (h i l))) +
      ∑ p ∈ S.Q, ∑ r ∈ S.Q, gqR S x u p r *
        (h i (x + p.1) * conj (h i (x + r.1)) * (h l (x + p.2) * conj (h l (x + r.2)))) := by
  unfold fullR StepData.full
  rw [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.map_apply, Matrix.sum_apply, Matrix.sum_apply]
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, StepData.kl, StepData.kq, lin, quad]

lemma norm_linK (h : Matrix V V ℂ) (p : V × V) (x i l : V) :
    ‖h i (x + p.1) * h l (x + p.2) * conj (h i l)‖ = absL h p x i l := by
  rw [norm_mul, norm_mul, RCLike.norm_conj]; rfl

lemma norm_quadK (h : Matrix V V ℂ) (p r : V × V) (x i l : V) :
    ‖h i (x + p.1) * conj (h i (x + r.1)) * (h l (x + p.2) * conj (h l (x + r.2)))‖ = absQ h p r x i l := by
  rw [norm_mul, norm_mul, norm_mul, RCLike.norm_conj, RCLike.norm_conj]; rfl

/-- The record in absolute value. -/
lemma full_abs (S : StepData V V U) (h : Matrix V V ℂ) (x : V) (u : U) (i l : V) :
    |(fullR S h x u i l).re| ≤ ∑ p ∈ S.Q, 2 * ‖S.c x u p‖ * absL h p x i l +
      ∑ p ∈ S.Q, ∑ r ∈ S.Q, ‖gqR S x u p r‖ * absQ h p r x i l := by
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [full_eq]
  have h1 : ‖∑ p ∈ S.Q, S.c x u p * (h i (x + p.1) * h l (x + p.2) * conj (h i l))‖ ≤
      ∑ p ∈ S.Q, ‖S.c x u p‖ * absL h p x i l :=
    (norm_sum_le _ _).trans (le_of_eq (sum_congr rfl fun p _ => by rw [norm_mul, norm_linK]))
  refine (norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans ?_) ?_)
  · rw [norm_neg, RCLike.norm_conj]
    calc _ ≤ _ := add_le_add h1 h1
      _ = _ := by rw [← sum_add_distrib]; exact sum_congr rfl fun p _ => by ring
  · refine (norm_sum_le _ _).trans (sum_le_sum fun p _ => (norm_sum_le _ _).trans (le_of_eq (sum_congr rfl fun r _ => ?_)))
    rw [norm_mul, norm_quadK]

/-- **The record minus its main linear term.** -/
theorem recR_main (S : StepData V V U) (h : Matrix V V ℂ) (h0 : (0 : V × V) ∈ S.Q) (x : V) (u : U) (i l : V) :
    |recR S h x u i l - mainA h (S.c x u 0) (S.W x u) x i l| ≤
      if i ∈ S.W x u ∨ l ∈ S.W x u then 0 else
        ∑ p ∈ S.Q.erase 0, 2 * ‖S.c x u p‖ * absL h p x i l +
          ∑ p ∈ S.Q, ∑ r ∈ S.Q, ‖gqR S x u p r‖ * absQ h p r x i l := by
  unfold recR mainA
  split_ifs
  · rw [sub_zero, abs_zero]
  set z : V × V → ℂ := fun p => S.c x u p * (h i (x + p.1) * h l (x + p.2) * conj (h i l)) with hz
  set q := ∑ p ∈ S.Q, ∑ r ∈ S.Q, gqR S x u p r *
    (h i (x + p.1) * conj (h i (x + r.1)) * (h l (x + p.2) * conj (h l (x + r.2)))) with hq
  have e0 : S.c x u 0 * (h i x * h l x * star (h i l)) = z 0 := by
    rw [hz]; simp only [Prod.fst_zero, Prod.snd_zero, add_zero]; rfl
  have e1 : (fullR S h x u i l).re - -2 * (S.c x u 0 * (h i x * h l x * star (h i l))).re =
      -2 * (∑ p ∈ S.Q.erase 0, z p).re + q.re := by
    rw [full_eq, e0, ← hq, ← add_sum_erase S.Q z h0]
    simp only [Complex.add_re, Complex.sub_re, Complex.neg_re, Complex.conj_re, map_add]
    ring
  rw [e1]
  refine (abs_add_le _ _).trans (add_le_add ?_ ((Complex.abs_re_le_norm _).trans ?_))
  · rw [abs_mul]
    calc _ ≤ |(-2 : ℝ)| * ∑ p ∈ S.Q.erase 0, ‖S.c x u p‖ * absL h p x i l :=
          mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm _).trans ((norm_sum_le _ _).trans
            (le_of_eq (sum_congr rfl fun p _ => by rw [hz]; dsimp only; rw [norm_mul, norm_linK])))) (abs_nonneg _)
      _ = _ := by rw [mul_sum]; exact sum_congr rfl fun p _ => by norm_num; ring
  · refine (norm_sum_le _ _).trans (sum_le_sum fun p _ => (norm_sum_le _ _).trans (le_of_eq (sum_congr rfl fun r _ => ?_)))
    rw [norm_mul, norm_quadK]

end

end Anderson3D.Msd
