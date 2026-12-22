import Anderson3D.MsdMean

/-!
# One outcome of one slot

Moment proof, step 5. For every outcome of a slot the true new potential is at most
`Λ (J + J Z J) Λᵀ` above the old one, entrywise, where `J` is the jump and `Z` has rows and columns at most `2 κ`
(`SlotOk.step`).

`SlotOk` collects the hypotheses on the prestate. The kernel vanishes off a finite box `B`. `newK` is the true kernel after
the slot, zero on lost sites. The gain `ε₀` bounds the sum over all displacements of `|c| |h|` in the row of a survivor.
-/

namespace Anderson3D.Msd

open Finset Anderson3D.AugSweep
open AndersonTools
open AndersonTools.Traces (vecNormSq vecNorm OpNormLe)
open scoped BigOperators Matrix ComplexConjugate

noncomputable section

set_option linter.unusedSectionVars false

variable {V U : Type*} [Fintype V] [DecidableEq V] [AddCommGroup V] [Fintype U]

/-- The kernel after the slot, zero on lost sites. -/
def newK (S : StepData V V U) (h' : V → U → Matrix V V ℂ) (x : V) (u : U) : Matrix V V ℝ := fun i l =>
  if i ∈ S.W x u ∨ l ∈ S.W x u then 0 else ‖h' x u i l‖ ^ 2

/-- Constants of a slot. -/
structure SlotC where
  a : ℝ
  R : ℝ
  W : ℝ
  O : ℝ
  η : ℝ
  lo : ℝ
  up : ℝ
  bm : ℝ
  ε₀ : ℝ
  δ : ℝ
  θm : ℝ

/-- Bound of the rows of the jump. -/
def SlotC.εJ (c : SlotC) : ℝ := c.R * (2 * c.ε₀ + c.ε₀ ^ 2 + 6 * c.θm * c.a ^ 2)
/-- Bound of the rows of the resolvent. -/
def SlotC.κr (c : SlotC) : ℝ := c.η⁻¹ * (c.up / c.lo)
/-- Bound of the rows of `B Λ`. -/
def SlotC.κP (c : SlotC) : ℝ := c.bm * c.κr

/-- The hypotheses of a slot. -/
structure SlotOk (S : StepData V V U) (h : Matrix V V ℂ) (h' : V → U → Matrix V V ℂ) (θ θh : V → ℝ) (B : Finset V)
    (b v : V → ℝ) (c : SlotC) : Prop where
  ker : Ker h c.a c.R c.W c.O
  eq : SlotEq S h h' θ θh
  symm' : ∀ x u i j, h' x u i j = h' x u j i
  box : ∀ i ∉ B, ∀ j, h i j = 0
  θle : ∀ x ∈ S.X, θ x ≤ c.θm
  θm0 : 0 ≤ c.θm
  b0 : ∀ i, 0 ≤ b i
  ble : ∀ i, b i ≤ c.bm
  bm0 : 0 ≤ c.bm
  bθ : ∀ x ∈ S.X, θ x ≤ b x
  con : Con (sqM h * Matrix.diagonal b) v c.η
  η1 : c.η ≤ 1 / 2
  lo0 : 0 < c.lo
  hup : 0 ≤ c.up
  vlo : ∀ i, c.lo ≤ v i
  vup : ∀ i, v i ≤ c.up
  ε0 : 0 ≤ c.ε₀
  gain₁ : ∀ x ∈ S.X, ∀ u, ∀ i ∉ S.W x u, ∑ p ∈ S.Q, ‖S.c x u p‖ * ‖h i (x + p.1)‖ ≤ c.ε₀
  gain₂ : ∀ x ∈ S.X, ∀ u, ∀ i ∉ S.W x u, ∑ p ∈ S.Q, ‖S.c x u p‖ * ‖h i (x + p.2)‖ ≤ c.ε₀
  δ0 : 0 ≤ c.δ
  δ1 : c.δ ≤ 1 / 2
  piv : ∀ x ∈ S.X, ∀ u, x ∉ S.W x u → ∀ i, |recR S h x u i x| ≤ c.δ * sqM h i x ∧ |recR S h x u x i| ≤ c.δ * sqM h i x
  small : 2 * c.κP * c.εJ ≤ 1

variable {S : StepData V V U} {h : Matrix V V ℂ} {h' : V → U → Matrix V V ℂ} {θ θh : V → ℝ} {B : Finset V}
  {b v : V → ℝ} {c : SlotC}

namespace SlotOk

variable (H : SlotOk S h h' θ θh B b v c)
include H

lemma R0 : 0 ≤ c.R := H.ker.R0
lemma εJ0 : 0 ≤ c.εJ := by
  have := H.R0; have := H.ε0; have := H.θm0; unfold SlotC.εJ; positivity
lemma up0 (i : V) : 0 < c.up := H.lo0.trans_le ((H.vlo i).trans (H.vup i))
lemma Msymm : (sqM h)ᵀ = sqM h := by ext i l; exact sqM_symm H.ker l i
lemma unit : IsUnit (1 - sqM h * Matrix.diagonal b) := H.con.unit

lemma row_abs (i y : V) : ∑ l, ‖h l y‖ * ‖h i l‖ ≤ c.R := by
  have h1 : ∑ l, ‖h l y‖ ^ 2 ≤ c.R := le_trans (le_of_eq (sum_congr rfl fun l _ => by rw [H.ker.symm l y])) (H.ker.row y)
  calc _ ≤ ∑ l, (‖h l y‖ ^ 2 + ‖h i l‖ ^ 2) / 2 := sum_le_sum fun l _ => by nlinarith [sq_nonneg (‖h l y‖ - ‖h i l‖)]
    _ = (∑ l, ‖h l y‖ ^ 2 + ∑ l, ‖h i l‖ ^ 2) / 2 := by rw [← sum_add_distrib, sum_div]
    _ ≤ _ := by linarith [H.ker.row i]

lemma θh_le {x : V} (hx : x ∈ S.X) : 0 ≤ θh x ∧ θh x ≤ 2 * θ x := by
  have h1 := H.eq.small x hx
  have h2 := H.eq.hat_eq x hx
  have h3 := H.eq.θ0 x hx
  have h4 : 0 ≤ θh x := by
    by_contra hn
    push Not at hn
    nlinarith
  exact ⟨h4, by nlinarith⟩

lemma M_piv (x i : V) : sqM h i x ≤ c.a ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (H.ker.entry i x) 2

/-- The change of the squares on survivors. -/
lemma row_change {x : V} (hx : x ∈ S.X) (u : U) {i : V} (hi : i ∉ S.W x u) :
    ∑ l, (if l ∈ S.W x u then 0 else |‖h' x u i l‖ ^ 2 - sqM h i l|) ≤ c.R * (2 * c.ε₀ + c.ε₀ ^ 2) := by
  set A : V × V → ℝ := fun p => ‖S.c x u p‖ * ‖h i (x + p.1)‖ with hA
  have hA0 : ∀ p, 0 ≤ A p := fun p => by rw [hA]; positivity
  have hAs : ∑ p ∈ S.Q, A p ≤ c.ε₀ := H.gain₁ x hx u i hi
  have hA00 : 0 ≤ ∑ p ∈ S.Q, A p := sum_nonneg fun p _ => hA0 p
  have pt : ∀ l, (if l ∈ S.W x u then 0 else |‖h' x u i l‖ ^ 2 - sqM h i l|) ≤
      2 * ∑ p ∈ S.Q, A p * (‖h l (x + p.2)‖ * ‖h i l‖) + c.ε₀ * ∑ p ∈ S.Q, A p * ‖h l (x + p.2)‖ ^ 2 := fun l => by
    have n0 : 0 ≤ ∑ p ∈ S.Q, A p * (‖h l (x + p.2)‖ * ‖h i l‖) := sum_nonneg fun p _ => mul_nonneg (hA0 p) (by positivity)
    have n1 : 0 ≤ ∑ p ∈ S.Q, A p * ‖h l (x + p.2)‖ ^ 2 := sum_nonneg fun p _ => mul_nonneg (hA0 p) (by positivity)
    split_ifs with hl
    · have := H.ε0; positivity
    set Δ := ∑ p ∈ S.Q, S.c x u p * (h i (x + p.1) * h l (x + p.2)) with hΔ
    have e1 : h' x u i l = h i l - Δ := H.eq.upd x hx u i hi l hl
    have b1 : ‖Δ‖ ≤ ∑ p ∈ S.Q, A p * ‖h l (x + p.2)‖ :=
      (norm_sum_le _ _).trans (le_of_eq (sum_congr rfl fun p _ => by rw [norm_mul, norm_mul, ← mul_assoc]))
    have b2 : ‖Δ‖ ^ 2 ≤ c.ε₀ * ∑ p ∈ S.Q, A p * ‖h l (x + p.2)‖ ^ 2 := by
      refine (pow_le_pow_left₀ (norm_nonneg _) b1 2).trans ?_
      have h1 := sum_mul_sq_le_sq_mul_sq S.Q (fun p => Real.sqrt (A p)) (fun p => Real.sqrt (A p) * ‖h l (x + p.2)‖)
      have e2 : ∑ p ∈ S.Q, Real.sqrt (A p) * (Real.sqrt (A p) * ‖h l (x + p.2)‖) = ∑ p ∈ S.Q, A p * ‖h l (x + p.2)‖ :=
        sum_congr rfl fun p _ => by rw [← mul_assoc, Real.mul_self_sqrt (hA0 p)]
      have e3 : ∑ p ∈ S.Q, Real.sqrt (A p) ^ 2 = ∑ p ∈ S.Q, A p := sum_congr rfl fun p _ => Real.sq_sqrt (hA0 p)
      have e4 : ∑ p ∈ S.Q, (Real.sqrt (A p) * ‖h l (x + p.2)‖) ^ 2 = ∑ p ∈ S.Q, A p * ‖h l (x + p.2)‖ ^ 2 :=
        sum_congr rfl fun p _ => by rw [mul_pow, Real.sq_sqrt (hA0 p)]
      rw [e2, e3, e4] at h1
      exact h1.trans (mul_le_mul_of_nonneg_right hAs n1)
    have b3 : |‖h i l - Δ‖ ^ 2 - ‖h i l‖ ^ 2| ≤ 2 * (‖Δ‖ * ‖h i l‖) + ‖Δ‖ ^ 2 := by
      have t1 := norm_sub_le (h i l) Δ
      have t2 := norm_sub_norm_le (h i l) (h i l - Δ)
      rw [sub_sub_cancel] at t2
      have t3 := norm_nonneg (h i l - Δ)
      have t4 := norm_nonneg Δ
      have t5 := norm_nonneg (h i l)
      rw [abs_le]
      constructor
      · by_cases hc : ‖h i l‖ ≤ ‖Δ‖
        · nlinarith
        · push Not at hc
          have := pow_le_pow_left₀ (by linarith) (by linarith : ‖h i l‖ - ‖Δ‖ ≤ ‖h i l - Δ‖) 2
          nlinarith
      · have := pow_le_pow_left₀ t3 t1 2
        nlinarith
    rw [e1]
    unfold sqM
    refine b3.trans (add_le_add (mul_le_mul_of_nonneg_left ?_ (by norm_num)) b2)
    refine (mul_le_mul_of_nonneg_right b1 (norm_nonneg _)).trans_eq ?_
    rw [sum_mul]; exact sum_congr rfl fun p _ => mul_assoc _ _ _
  refine (sum_le_sum fun l _ => pt l).trans ?_
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, sum_comm, sum_comm (s := univ) (t := S.Q)]
  have s1 : ∑ p ∈ S.Q, ∑ l, A p * (‖h l (x + p.2)‖ * ‖h i l‖) ≤ c.ε₀ * c.R := by
    calc _ = ∑ p ∈ S.Q, A p * ∑ l, ‖h l (x + p.2)‖ * ‖h i l‖ := sum_congr rfl fun p _ => (mul_sum _ _ _).symm
      _ ≤ ∑ p ∈ S.Q, A p * c.R := sum_le_sum fun p _ => mul_le_mul_of_nonneg_left (H.row_abs i _) (hA0 p)
      _ ≤ _ := by rw [← sum_mul]; exact mul_le_mul_of_nonneg_right hAs H.R0
  have s2 : ∑ p ∈ S.Q, ∑ l, A p * ‖h l (x + p.2)‖ ^ 2 ≤ c.ε₀ * c.R := by
    calc _ = ∑ p ∈ S.Q, A p * ∑ l, ‖h l (x + p.2)‖ ^ 2 := sum_congr rfl fun p _ => (mul_sum _ _ _).symm
      _ ≤ ∑ p ∈ S.Q, A p * c.R := sum_le_sum fun p _ => mul_le_mul_of_nonneg_left
          (le_trans (le_of_eq (sum_congr rfl fun l _ => by rw [H.ker.symm l])) (H.ker.row (x + p.2))) (hA0 p)
      _ ≤ _ := by rw [← sum_mul]; exact mul_le_mul_of_nonneg_right hAs H.R0
  have s3 := mul_le_mul_of_nonneg_left s2 H.ε0
  linarith

/-- Rows of the record. -/
lemma rec_row {x : V} (hx : x ∈ S.X) (u : U) (i : V) :
    ∑ l, |recR S h x u i l| ≤ c.R * (2 * c.ε₀ + c.ε₀ ^ 2 + 2 * c.θm * c.a ^ 2) := by
  have hR := H.R0
  have hε := H.ε0
  have hθ := H.θm0
  by_cases hi : i ∈ S.W x u
  · rw [sum_eq_zero fun l _ => by unfold recR; rw [ite_eq_left (Or.inl hi), abs_zero]]
    positivity
  obtain ⟨t0, t1⟩ := H.θh_le hx
  have t2 := H.θle x hx
  have pt : ∀ l, |recR S h x u i l| ≤ (if l ∈ S.W x u then 0 else |‖h' x u i l‖ ^ 2 - sqM h i l|) +
      2 * c.θm * c.a ^ 2 * sqM h x l := fun l => by
    have p0 : 0 ≤ 2 * c.θm * c.a ^ 2 * sqM h x l := mul_nonneg (by positivity) (sqM_nn _ _)
    by_cases hl : l ∈ S.W x u
    · unfold recR; rw [ite_eq_left (Or.inr hl), abs_zero, ite_eq_left hl, zero_add]; exact p0
    · have e1 := H.eq.fill_eq hx u i l
      unfold fillK at e1
      rw [ite_eq_right (not_or.2 ⟨hi, hl⟩)] at e1
      have e2 : recR S h x u i l = (‖h' x u i l‖ ^ 2 - sqM h i l) - θh x * (sqM h i x * sqM h x l) := by
        unfold pivK at e1; linarith
      rw [ite_eq_right hl, e2]
      refine (abs_sub _ _).trans (add_le_add le_rfl ?_)
      rw [abs_of_nonneg (mul_nonneg t0 (mul_nonneg (sqM_nn _ _) (sqM_nn _ _))), ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (mul_le_mul (by linarith) (H.M_piv x i) (sqM_nn _ _) (by positivity)) (sqM_nn _ _)
  refine (sum_le_sum fun l _ => pt l).trans ?_
  rw [sum_add_distrib, ← mul_sum]
  have h1 := H.row_change hx u hi
  have h2 : 2 * c.θm * c.a ^ 2 * ∑ l, sqM h x l ≤ 2 * c.θm * c.a ^ 2 * c.R :=
    mul_le_mul_of_nonneg_left (H.ker.row x) (by positivity)
  linarith

/-- Rows of the jump. -/
lemma jump_row {x : V} (hx : x ∈ S.X) (u : U) (i : V) : ∑ l, |jump S h h' θ θh x u i l| ≤ c.εJ := by
  have hR := H.R0
  have hθ := H.θm0
  have hδ := H.δ0
  have t0 := H.eq.θ0 x hx
  have pt : ∀ l, |jump S h h' θ θh x u i l| ≤ |recR S h x u i l| + 4 * c.θm * c.a ^ 2 * sqM h x l := fun l => by
    have h1 := H.eq.jump_split hx u H.δ0 H.δ1 (fun hW j => H.piv x hx u hW j) i l
    have e : jump S h h' θ θh x u i l = recR S h x u i l + errR S h h' θ θh x u i l := by unfold errR; ring
    rw [e]
    refine (abs_add_le _ _).trans (add_le_add le_rfl (h1.trans ?_))
    rw [sqM_symm H.ker x l, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (sqM_nn _ _)
    refine mul_le_mul ?_ (H.M_piv x i) (sqM_nn _ _) (by positivity)
    nlinarith [H.θle x hx, H.δ1, mul_nonneg t0 hδ]
  refine (sum_le_sum fun l _ => pt l).trans ?_
  rw [sum_add_distrib, ← mul_sum]
  have h1 := H.rec_row hx u i
  have h2 : 4 * c.θm * c.a ^ 2 * ∑ l, sqM h x l ≤ 4 * c.θm * c.a ^ 2 * c.R :=
    mul_le_mul_of_nonneg_left (H.ker.row x) (by positivity)
  unfold SlotC.εJ
  linarith

lemma fill_symm (x : V) (u : U) (i l : V) : fillK S h h' θh x u i l = fillK S h h' θh x u l i := by
  unfold fillK pivK
  rw [H.symm' x u i l, sqM_symm H.ker i l, sqM_symm H.ker i x, sqM_symm H.ker x l]
  simp only [or_comm (a := i ∈ S.W x u)]
  split_ifs
  · ring
  · rfl

lemma jump_symm (x : V) (u : U) : (jump S h h' θ θh x u)ᵀ = jump S h h' θ θh x u := by
  ext i l
  rw [Matrix.transpose_apply]
  unfold jump delSite
  rw [H.fill_symm x u l i, H.fill_symm x u l x, H.fill_symm x u x i, sqM_symm H.ker l i]
  ring

lemma fill_nn {x : V} (hx : x ∈ S.X) (u : U) (i l : V) : 0 ≤ fillK S h h' θh x u i l := by
  unfold fillK pivK
  split_ifs
  · exact add_nonneg (sqM_nn _ _) (mul_nonneg (H.θh_le hx).1 (mul_nonneg (sqM_nn _ _) (sqM_nn _ _)))
  · positivity

/-- The jump vanishes off the box. -/
lemma jump_box {x : V} (hx : x ∈ S.X) (u : U) {i : V} (hi : i ∉ B) (l : V) : jump S h h' θ θh x u i l = 0 := by
  have h0 : ∀ j, sqM h i j = 0 := fun j => by unfold sqM; rw [H.box i hi j, norm_zero, zero_pow two_ne_zero]
  have h1 : ∀ j, fillK S h h' θh x u i j = 0 := fun j => by
    unfold fillK pivK
    split_ifs with hl
    · rw [h0, h0]; ring
    · obtain ⟨hi', hl'⟩ := not_or.1 hl
      rw [H.eq.upd x hx u i hi' j hl', H.box i hi j, sum_eq_zero fun p _ => by rw [H.box i hi, zero_mul, mul_zero], sub_zero,
        norm_zero, zero_pow two_ne_zero]
  unfold jump delSite
  rw [h1, h1, h0]
  ring

/-- Sums against `b v`. -/
lemma small_row {T : V → ℝ} {e : ℝ} (hT : ∑ l, |T l| ≤ e) (he : e ≤ c.εJ) (b' : V → ℝ)
    (hb : ∀ i, b' i ≤ b i) (i : V) : ∑ l, |T l| * b' l * v l ≤ c.η / 2 * v i := by
  have hup := H.up0 i
  have hlo := H.lo0
  have hη := H.con.η0
  have hbm := H.bm0
  have hsm := H.small
  have h1 : c.εJ * (c.bm * c.up) ≤ c.η / 2 * c.lo := by
    unfold SlotC.κP SlotC.κr at hsm
    have e1 : 2 * (c.bm * (c.η⁻¹ * (c.up / c.lo))) * c.εJ = 2 * c.bm * c.up * c.εJ / (c.η * c.lo) := by field_simp
    rw [e1, div_le_one (by positivity)] at hsm
    linarith
  calc _ ≤ ∑ l, |T l| * (c.bm * c.up) := sum_le_sum fun l _ => by
        rw [mul_assoc]
        refine mul_le_mul_of_nonneg_left (mul_le_mul ((hb l).trans (H.ble l)) (H.vup l) (H.con.v0 l).le hbm) (abs_nonneg _)
    _ = (∑ l, |T l|) * (c.bm * c.up) := (sum_mul _ _ _).symm
    _ ≤ c.εJ * (c.bm * c.up) := mul_le_mul_of_nonneg_right (hT.trans he) (by positivity)
    _ ≤ c.η / 2 * c.lo := h1
    _ ≤ _ := mul_le_mul_of_nonneg_left (H.vlo i) (by linarith)

/-- `(M + J) B` is invertible. -/
lemma unit_jump {x : V} (hx : x ∈ S.X) (u : U) :
    IsUnit (1 - (sqM h + jump S h h' θ θh x u) * Matrix.diagonal b) := by
  have hη := H.con.η0
  refine isUnit_one_sub (A := fun i j => (sqM h i j + |jump S h h' θ θh x u i j|) * b j) (v := v) (η := c.η / 2)
    (fun i j => ?_) H.con.v0 (by linarith) fun i => ?_
  · rw [Matrix.mul_diagonal, Matrix.add_apply, abs_mul, abs_of_nonneg (H.b0 j)]
    refine mul_le_mul_of_nonneg_right ((abs_add_le _ _).trans (add_le_add ?_ le_rfl)) (H.b0 j)
    rw [abs_of_nonneg (sqM_nn _ _)]
  · have h1 := H.con.le i
    simp only [Matrix.mul_diagonal] at h1
    have h2 := H.small_row (H.jump_row hx u i) le_rfl b (fun _ => le_rfl) i
    calc _ = ∑ j, sqM h i j * b j * v j + ∑ j, |jump S h h' θ θh x u i j| * b j * v j := by
          rw [← sum_add_distrib]; exact sum_congr rfl fun j _ => by ring
      _ ≤ _ := by linarith

/-- `b` lowered at the pivot. -/
lemma fill_con {x : V} (hx : x ∈ S.X) (u : U) :
    Con (fillK S h h' θh x u * Matrix.diagonal fun i => b i - if i = x then θ x else 0) v (c.η / 2) := by
  have hη := H.con.η0
  set b'' : V → ℝ := fun i => b i - if i = x then θ x else 0 with hb''
  have b0 : ∀ i, 0 ≤ b'' i := fun i => by
    rw [hb'']; dsimp only; split_ifs with hi
    · rw [hi]; linarith [H.bθ x hx]
    · linarith [H.b0 i]
  have ble : ∀ i, b'' i ≤ b i := fun i => by
    rw [hb'']; dsimp only; split_ifs
    · linarith [H.eq.θ0 x hx]
    · linarith
  refine ⟨fun i j => ?_, H.con.v0, by linarith, fun i => ?_⟩
  · rw [Matrix.mul_diagonal]; exact mul_nonneg (H.fill_nn hx u i j) (b0 j)
  simp only [Matrix.mul_diagonal]
  -- the old row
  have old : ∀ i, ∑ j, sqM h i j * b'' j * v j + θ x * sqM h i x * v x ≤ (1 - c.η) * v i := fun i => by
    have h1 := H.con.le i
    simp only [Matrix.mul_diagonal] at h1
    refine le_trans (le_of_eq ?_) h1
    have e1 : ∀ j, sqM h i j * b j * v j = sqM h i j * b'' j * v j + if j = x then θ x * sqM h i x * v x else 0 := fun j => by
      rw [hb'']; dsimp only; split_ifs with hj
      · rw [hj]; ring
      · ring
    simp_rw [e1]
    rw [sum_add_distrib, sum_ite_eq' univ x, ite_eq_left (mem_univ x)]
  obtain ⟨t0, -⟩ := H.θh_le hx
  have hat := H.eq.hat_eq x hx
  have hvx := H.con.v0 x
  -- the sum over the column of the pivot
  have hs : θh x * ∑ j, sqM h x j * b'' j * v j ≤ θ x * v x := by
    have h1 := old x
    have h2 : ∑ j, sqM h x j * b'' j * v j ≤ (1 - θ x * sqM h x x) * v x := by nlinarith
    calc _ ≤ θh x * ((1 - θ x * sqM h x x) * v x) := mul_le_mul_of_nonneg_left h2 t0
      _ = (θh x * (1 - θ x * sqM h x x)) * v x := by ring
      _ = _ := by rw [hat]
  have hpiv : ∑ j, pivK h x (θh x) i j * b'' j * v j ≤ (1 - c.η) * v i := by
    refine le_trans ?_ (old i)
    calc _ = ∑ j, sqM h i j * b'' j * v j + sqM h i x * (θh x * ∑ j, sqM h x j * b'' j * v j) := by
          rw [mul_sum, mul_sum, ← sum_add_distrib]
          exact sum_congr rfl fun j _ => by unfold pivK; ring
      _ ≤ ∑ j, sqM h i j * b'' j * v j + sqM h i x * (θ x * v x) :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_left hs (sqM_nn _ _))
      _ = _ := by ring
  have hrec : c.R * (2 * c.ε₀ + c.ε₀ ^ 2 + 2 * c.θm * c.a ^ 2) ≤ c.εJ := by
    unfold SlotC.εJ
    have := H.θm0
    exact mul_le_mul_of_nonneg_left (by nlinarith [mul_nonneg H.θm0 (sq_nonneg c.a)]) H.R0
  have h2 := H.small_row (H.rec_row hx u i) hrec b'' ble i
  calc _ = ∑ j, pivK h x (θh x) i j * b'' j * v j + ∑ j, recR S h x u i j * b'' j * v j := by
        rw [← sum_add_distrib]
        exact sum_congr rfl fun j _ => by rw [H.eq.fill_eq hx u i j]; ring
    _ ≤ (1 - c.η) * v i + ∑ j, |recR S h x u i j| * b'' j * v j := add_le_add hpiv (sum_le_sum fun j _ =>
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self _) (b0 j)) (H.con.v0 j).le)
    _ ≤ _ := by linarith

/-- **One outcome.** -/
theorem step {x : V} (hx : x ∈ S.X) (u : U) {b' : V → ℝ} (hb0 : ∀ i, 0 ≤ b' i)
    (hb' : ∀ i, b' i ≤ b i - if i = x then θ x else 0) :
    ∃ Z : Matrix V V ℝ, (∀ i, ∑ j, |Z i j| ≤ 2 * c.κP) ∧ (∀ j, ∑ i, |Z i j| ≤ 2 * c.κP) ∧
      ∀ i j, pot (newK S h' x u) b' i j - pot (sqM h) b i j ≤
        (res (sqM h * Matrix.diagonal b) * (jump S h h' θ θh x u + jump S h h' θ θh x u * Z * jump S h h' θ θh x u) *
          (res (sqM h * Matrix.diagonal b))ᵀ) i j := by
  have hbm := H.bm0
  have hη := H.con.η0
  have hκr : 0 ≤ c.κr := by
    unfold SlotC.κr; exact mul_nonneg (inv_nonneg.2 hη.le) (div_nonneg (H.up0 x).le H.lo0.le)
  have hκP : 0 ≤ c.κP := mul_nonneg hbm hκr
  set J := jump S h h' θ θh x u with hJ
  set P : Matrix V V ℝ := Matrix.diagonal b * res (sqM h * Matrix.diagonal b) with hP
  have hPs : Pᵀ = P := by
    have h1 := res_transpose H.unit H.Msymm
    rw [hP, Matrix.transpose_mul, h1, Matrix.diagonal_transpose, Matrix.add_mul, Matrix.one_mul]
    conv_rhs => rw [res_eq' H.unit]
    unfold pot
    rw [Matrix.mul_add, Matrix.mul_one]
    simp only [Matrix.mul_assoc]
  have hPr : ∀ i, ∑ j, |P i j| ≤ c.κP := fun i => by
    have h1 := H.con.res_row H.lo0 H.vlo H.vup i
    calc _ = b i * ∑ j, res (sqM h * Matrix.diagonal b) i j := by
          rw [mul_sum]
          exact sum_congr rfl fun j _ => by
            rw [hP, Matrix.diagonal_mul, abs_of_nonneg (mul_nonneg (H.b0 i) (H.con.res_nn i j))]
      _ ≤ c.bm * c.κr := mul_le_mul (H.ble i) h1 (sum_nonneg fun j _ => H.con.res_nn i j) hbm
  obtain ⟨Z, hZ, z1, z2⟩ := exists_mid hPs (H.jump_symm x u) hκP H.εJ0 hPr (H.jump_row hx u) (by linarith [H.small])
  refine ⟨Z, z1, z2, fun i j => ?_⟩
  have hu := H.unit_jump hx u
  have e1 := pot_change H.unit H.Msymm hZ hu
  -- the pivot
  have hMJ : sqM h + J = delSite (fillK S h h' θh x u) x (θ x) := by
    ext i l; rw [Matrix.add_apply, hJ]; unfold jump; ring
  have hF := H.fill_con hx u
  have hθ := H.eq.θ0 x hx
  have e2 : pot (fillK S h h' θh x u) (fun i => b i - if i = x then θ x else 0) = pot (sqM h + J) b := by
    rw [hMJ]
    refine pot_pivot (fun i => by ring) ?_ ?_ hF.unit
    · have := mul_nonneg hθ (H.fill_nn hx u x x); linarith
    · rw [← hMJ]; exact hu
  have hNF : ∀ i l, newK S h' x u i l ≤ fillK S h h' θh x u i l := fun i l => by
    have h1 := H.fill_nn hx u i l
    unfold newK
    split_ifs with hl
    · exact h1
    · unfold fillK; rw [ite_eq_right hl]
  have hN0 : ∀ i l, 0 ≤ newK S h' x u i l := fun i l => by unfold newK; split_ifs <;> positivity
  have hNc : Con (newK S h' x u * Matrix.diagonal b') v (c.η / 2) := by
    refine ⟨fun i j => ?_, H.con.v0, hF.η0, fun i => le_trans (sum_le_sum fun j _ => ?_) (hF.le i)⟩
    · rw [Matrix.mul_diagonal]; exact mul_nonneg (hN0 i j) (hb0 j)
    · rw [Matrix.mul_diagonal, Matrix.mul_diagonal]
      exact mul_le_mul_of_nonneg_right (mul_le_mul (hNF i j) (hb' j) (hb0 j) (H.fill_nn hx u i j)) (H.con.v0 j).le
  have h3 := hNc.pot_mono hF.unit (hF.pot_nn (H.fill_nn hx u)) hN0 hNF hb0 hb' i j
  rw [e2, e1, Matrix.add_apply] at h3
  linarith

end SlotOk

end

end Anderson3D.Msd
