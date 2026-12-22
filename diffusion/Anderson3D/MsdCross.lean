import Anderson3D.MsdLogDet
import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# A cross block of a resolvent: small part plus low rank

`Y = A + A V Y` with a diagonal `V`; the entries of `A` decay in `|X a - X b|` in the sense of a high moment. `Y` may
have a few large singular values. `cross_block`: the block of `Y` between `{X = 0}` and `{X = 1}` is the sum of a matrix
with small Hilbert-Schmidt norm and a matrix of rank at most `(r+1)` times the number of large singular values. Its
logarithmic size is therefore small.

The commutator of order `r` with `X` is expanded by Leibniz' rule. The rank is controlled by a convolution identity for
formal power series (`diff_series`), not by an expansion into compositions of `r`. The Hilbert-Schmidt norm is
controlled by splitting `A` into a part near the diagonal and a far part; no Schatten interpolation is used.
-/

set_option linter.unusedSectionVars false

namespace Anderson3D.Msd

open Finset Matrix AndersonTools.Traces
open scoped BigOperators ComplexOrder

noncomputable section

section Series

open PowerSeries

variable {R : Type*} [Ring R]

/-- Comparison of two resolvent series: the difference is a convolution with `Y - Y'` in the middle. -/
theorem diff_series {A V Y Y' : R} {d y : R⟦X⟧} (h0 : constantCoeff d = 0) (hY : Y = A + Y * V * A)
    (hy : y = (C A + d) + (C A + d) * C V * y) :
    ∃ z l q : R⟦X⟧, z = C Y' + C (1 + Y' * V) * d * (1 + C V * z) ∧ y - z = l * C (Y - Y') * q := by
  have e1 : y = C Y + C (1 + Y * V) * (d + d * C V * y) := by
    have g : (1 + Y * V) * (1 - A * V) = 1 := by
      have : (1 + Y * V) * (1 - A * V) = 1 - (A + Y * V * A - Y) * V := by noncomm_ring
      rw [this, ← hY, sub_self, zero_mul, sub_zero]
    have g2 : (1 + Y * V) * A = Y := by conv_rhs => rw [hY]
                                        rw [add_mul, one_mul]
    have h1 : C (1 - A * V) * y = C A + (d + d * C V * y) := by
      rw [map_sub, map_one, map_mul, sub_mul, one_mul]
      nth_rewrite 1 [hy]
      noncomm_ring
    calc y = C ((1 + Y * V) * (1 - A * V)) * y := by rw [g, map_one, one_mul]
      _ = C (1 + Y * V) * (C (1 - A * V) * y) := by rw [map_mul, mul_assoc]
      _ = _ := by rw [h1, mul_add, ← map_mul, g2]
  set g := C (1 + Y' * V) with hg
  set φ : R⟦X⟧ := 1 - g * d * C V with hφ
  have hc : constantCoeff φ = ((1 : Rˣ) : R) := by simp [hφ, h0]
  have h2 := invOfUnit_mul φ 1 hc
  have h3 := mul_invOfUnit φ 1 hc
  set l := invOfUnit φ 1
  refine ⟨l * (C Y' + g * d), l, 1 + C V * (d + d * C V * y), ?_, ?_⟩
  · have : φ * (l * (C Y' + g * d)) = C Y' + g * d := by rw [← mul_assoc, h3, one_mul]
    rw [hφ, sub_mul, one_mul, sub_eq_iff_eq_add] at this
    refine this.trans ?_
    noncomm_ring
  · have h4 : φ * (y - l * (C Y' + g * d)) = C (Y - Y') * (1 + C V * (d + d * C V * y)) := by
      rw [mul_sub, ← mul_assoc, h3, one_mul, hφ, sub_mul, one_mul]
      nth_rewrite 1 [e1]
      rw [hg]
      simp only [map_add, map_sub, map_mul, map_one]
      noncomm_ring
    calc _ = l * (φ * (y - l * (C Y' + g * d))) := by rw [← mul_assoc, h2, one_mul]
      _ = _ := by rw [h4]; simp only [mul_assoc]

end Series

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Normalized commutator of order `k`. -/
def dd (X : n → ℝ) (k : ℕ) (Z : Matrix n n ℂ) : Matrix n n ℂ := fun a b => (((X a - X b) ^ k / k.factorial : ℝ) : ℂ) * Z a b

lemma dd_zero (X : n → ℝ) (Z : Matrix n n ℂ) : dd X 0 Z = Z := by funext a b; simp [dd]

/-- Leibniz' rule with a diagonal matrix in the middle. -/
lemma dd_leibniz (X : n → ℝ) (A Y : Matrix n n ℂ) (V : n → ℂ) (k : ℕ) :
    dd X k (A * diagonal V * Y) = ∑ p ∈ antidiagonal k, dd X p.1 A * diagonal V * dd X p.2 Y := by
  funext a b
  have em : ∀ P Q : Matrix n n ℂ, (P * diagonal V * Q) a b = ∑ c, P a c * V c * Q c b := fun P Q => by
    rw [Matrix.mul_apply]; exact sum_congr rfl fun c _ => by rw [Matrix.mul_diagonal]
  rw [Matrix.sum_apply]
  simp only [em]
  simp only [dd, em, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun c _ => ?_
  have h : (X a - X b) ^ k / (k.factorial : ℝ) =
      ∑ p ∈ antidiagonal k, (X a - X c) ^ p.1 / p.1.factorial * ((X c - X b) ^ p.2 / p.2.factorial) := by
    have e : X a - X b = (X a - X c) + (X c - X b) := by ring
    rw [e, (Commute.all _ _).add_pow', sum_div]
    refine sum_congr rfl fun p hp => ?_
    rw [mem_antidiagonal] at hp
    have h1 : (k.choose p.1 : ℝ) * (p.1.factorial * p.2.factorial) = k.factorial := by
      have := Nat.choose_mul_factorial_mul_factorial (show p.1 ≤ k by omega)
      rw [show k - p.1 = p.2 by omega] at this
      rw [← mul_assoc]; exact_mod_cast this
    have f0 : (k.factorial : ℝ) ≠ 0 := by positivity
    have f1 : (p.1.factorial : ℝ) ≠ 0 := by positivity
    have f2 : (p.2.factorial : ℝ) ≠ 0 := by positivity
    rw [nsmul_eq_mul, div_mul_div_comm, div_eq_div_iff f0 (mul_ne_zero f1 f2), ← h1]; ring
  rw [h, Complex.ofReal_sum, sum_mul]
  exact sum_congr rfl fun p _ => by push_cast; ring

lemma opNormLe_sum {ι : Type*} (s : Finset ι) {A : ι → Matrix n n ℂ} {c : ι → ℝ} (h : ∀ i ∈ s, OpNormLe (A i) (c i)) :
    OpNormLe (∑ i ∈ s, A i) (∑ i ∈ s, c i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [sum_empty, sum_empty]; exact ⟨le_rfl, fun v => by simp [vecNorm_zero]⟩
  | insert i s hi ih =>
    rw [sum_insert hi, sum_insert hi]
    exact opNormLe_add (h i (mem_insert_self _ _)) (ih fun j hj => h j (mem_insert_of_mem hj))

/-- A polynomial weight `(f a + g b) ^ k` on the entries. -/
lemma op_weight {A : Matrix n n ℂ} {α p q : ℝ} (hA : OpNormLe A α) (hp : 0 ≤ p) (hq : 0 ≤ q) {f g : n → ℝ}
    (hf : ∀ a, |f a| ≤ p) (hg : ∀ a, |g a| ≤ q) (k : ℕ) :
    OpNormLe (fun a b => (((f a + g b) ^ k : ℝ) : ℂ) * A a b : Matrix n n ℂ) ((p + q) ^ k * α) := by
  have e : (fun a b => (((f a + g b) ^ k : ℝ) : ℂ) * A a b : Matrix n n ℂ) =
      ∑ i ∈ range (k + 1), diagonal (fun a => ((f a ^ i : ℝ) : ℂ)) * A *
        diagonal (fun b => ((g b ^ (k - i) * (k.choose i) : ℝ) : ℂ)) := by
    funext a b
    rw [Matrix.sum_apply, add_pow, Complex.ofReal_sum, sum_mul]
    refine sum_congr rfl fun i _ => ?_
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul]; push_cast; ring
  rw [e, add_pow, sum_mul]
  refine opNormLe_sum _ fun i _ => ?_
  have h1 : OpNormLe (diagonal (fun a => ((f a ^ i : ℝ) : ℂ))) (p ^ i) :=
    opNormLe_diagonal _ (by positivity) fun a => by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hf a) i
  have h2 : OpNormLe (diagonal (fun b => ((g b ^ (k - i) * (k.choose i) : ℝ) : ℂ))) (q ^ (k - i) * (k.choose i)) :=
    opNormLe_diagonal _ (by positivity) fun a => by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _)]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (hg a) _) (Nat.cast_nonneg _)
  refine opNormLe_mono (opNormLe_mul (opNormLe_mul h1 hA) h2) (le_of_eq (by ring))

/-- Block index. -/
def blk (X : n → ℝ) (lam : ℝ) (a : n) : ℕ := ⌊X a / lam⌋₊

/-- Equal or neighbouring blocks. -/
def nearB (i j : ℕ) : Prop := i ≤ j + 1 ∧ j ≤ i + 1

instance (i j : ℕ) : Decidable (nearB i j) := inferInstanceAs (Decidable (_ ∧ _))

/-- Part near the diagonal. -/
def nearP (X : n → ℝ) (lam : ℝ) (Z : Matrix n n ℂ) : Matrix n n ℂ :=
  fun a b => if nearB (blk X lam a) (blk X lam b) then Z a b else 0

lemma blk_bounds {X : n → ℝ} (hX : ∀ a, 0 ≤ X a) {lam : ℝ} (hl : 0 < lam) (a : n) :
    lam * blk X lam a ≤ X a ∧ X a ≤ lam * blk X lam a + lam := by
  have h1 := Nat.floor_le (div_nonneg (hX a) hl.le)
  have h2 := (Nat.lt_floor_add_one (X a / lam)).le
  rw [le_div_iff₀ hl] at h1
  rw [div_le_iff₀ hl] at h2
  constructor <;> simp only [blk] <;> nlinarith

/-- Operator norm of the near part of a commutator. -/
lemma op_near {X : n → ℝ} (hX : ∀ a, 0 ≤ X a) {lam : ℝ} (hl : 0 < lam) {A : Matrix n n ℂ} {α : ℝ} (hA : OpNormLe A α)
    (k : ℕ) : OpNormLe (nearP X lam (dd X k A)) (2 * (3 * lam) ^ k * α) := by
  have hα := hA.1
  have hf1 : ((1 : ℝ) / k.factorial) ≤ 1 := by
    rw [div_le_one (by positivity)]; exact_mod_cast Nat.succ_le_of_lt (Nat.factorial_pos k)
  have hf0 : (0 : ℝ) ≤ 1 / k.factorial := by positivity
  rw [opNormLe_iff_sq _ (by positivity)]
  intro v
  set f : ℕ → n → ℝ := fun i a => if blk X lam a = i then X a - lam * i else 0 with hf
  set g : ℕ → n → ℝ := fun i b => if nearB i (blk X lam b) then lam * i - X b else 0 with hg
  set u : ℕ → n → ℂ := fun i b => if nearB i (blk X lam b) then v b else 0 with hu
  set B : ℕ → Matrix n n ℂ := fun i a b => (((f i a + g i b) ^ k : ℝ) : ℂ) * A a b with hB
  have hBn : ∀ i, OpNormLe (B i) ((lam + 2 * lam) ^ k * α) := fun i => by
    refine op_weight hA hl.le (by positivity) (fun a => ?_) (fun b => ?_) k
    · simp only [hf]; split_ifs with h
      · have := blk_bounds hX hl a; rw [h] at this; rw [abs_le]; constructor <;> linarith
      · simpa using hl.le
    · simp only [hg]; split_ifs with h
      · have := blk_bounds hX hl b
        have h1 : (i : ℝ) ≤ blk X lam b + 1 := by exact_mod_cast h.1
        have h2 : (blk X lam b : ℝ) ≤ i + 1 := by exact_mod_cast h.2
        rw [abs_le]; constructor <;> nlinarith
      · simpa using hl.le
  have key : ∀ a, (nearP X lam (dd X k A) *ᵥ v) a =
      (((1 : ℝ) / k.factorial : ℝ) : ℂ) * (B (blk X lam a) *ᵥ u (blk X lam a)) a := by
    intro a
    simp only [Matrix.mulVec, dotProduct, mul_sum]
    refine sum_congr rfl fun b _ => ?_
    simp only [nearP, hB, hu, hf, hg, dd, ite_true]
    split_ifs with h
    · rw [show X a - lam * (blk X lam a : ℝ) + (lam * (blk X lam a : ℝ) - X b) = X a - X b by ring]
      push_cast; ring
    · simp
  have h1 : ∀ a, ‖(nearP X lam (dd X k A) *ᵥ v) a‖ ^ 2 ≤ ‖(B (blk X lam a) *ᵥ u (blk X lam a)) a‖ ^ 2 := by
    intro a
    rw [key, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hf0]
    refine pow_le_pow_left₀ (by positivity) ?_ 2
    exact mul_le_of_le_one_left (norm_nonneg _) hf1
  set I := univ.image (blk X lam) with hI
  have hmem : ∀ a ∈ (univ : Finset n), blk X lam a ∈ I := fun a _ => mem_image_of_mem _ (mem_univ a)
  calc vecNormSq (nearP X lam (dd X k A) *ᵥ v) ≤ ∑ a, ‖(B (blk X lam a) *ᵥ u (blk X lam a)) a‖ ^ 2 :=
        sum_le_sum fun a _ => h1 a
    _ = ∑ i ∈ I, ∑ a ∈ univ.filter (fun a => blk X lam a = i), ‖(B (blk X lam a) *ᵥ u (blk X lam a)) a‖ ^ 2 :=
        (sum_fiberwise_of_maps_to hmem _).symm
    _ ≤ ∑ i ∈ I, vecNormSq (B i *ᵥ u i) := by
        refine sum_le_sum fun i _ => ?_
        have : ∑ a ∈ univ.filter (fun a => blk X lam a = i), ‖(B (blk X lam a) *ᵥ u (blk X lam a)) a‖ ^ 2 =
            ∑ a ∈ univ.filter (fun a => blk X lam a = i), ‖(B i *ᵥ u i) a‖ ^ 2 :=
          sum_congr rfl fun a ha => by rw [(mem_filter.1 ha).2]
        rw [this]
        exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => sq_nonneg _
    _ ≤ ∑ i ∈ I, ((lam + 2 * lam) ^ k * α) ^ 2 * vecNormSq (u i) :=
        sum_le_sum fun i _ => (opNormLe_iff_sq _ (hBn i).1).1 (hBn i) _
    _ = ((lam + 2 * lam) ^ k * α) ^ 2 * ∑ b, ∑ i ∈ I, ‖u i b‖ ^ 2 := by
        rw [← mul_sum]; congr 1; unfold vecNormSq; exact sum_comm
    _ ≤ ((lam + 2 * lam) ^ k * α) ^ 2 * ∑ b, 3 * ‖v b‖ ^ 2 := by
        refine mul_le_mul_of_nonneg_left (sum_le_sum fun b _ => ?_) (sq_nonneg _)
        have e : ∀ i, ‖u i b‖ ^ 2 = if nearB i (blk X lam b) then ‖v b‖ ^ 2 else 0 := fun i => by
          simp only [hu]; split_ifs <;> simp
        simp only [e]
        rw [← sum_filter, sum_const, nsmul_eq_mul]
        refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
        have hsub : I.filter (fun i => nearB i (blk X lam b)) ⊆ Icc (blk X lam b - 1) (blk X lam b + 1) := by
          intro i hi
          have := (mem_filter.1 hi).2
          rw [mem_Icc]; unfold nearB at this; omega
        have h3 := card_le_card hsub
        rw [Nat.card_Icc] at h3
        have h4 : (I.filter (fun i => nearB i (blk X lam b))).card ≤ 3 := by omega
        exact_mod_cast h4
    _ ≤ (2 * (3 * lam) ^ k * α) ^ 2 * vecNormSq v := by
        rw [← mul_sum]
        have e : (lam + 2 * lam) = 3 * lam := by ring
        rw [e]
        have : 0 ≤ ((3 * lam) ^ k * α) ^ 2 * vecNormSq v := mul_nonneg (sq_nonneg _) (vecNormSq_nonneg v)
        have e2 : ∑ b, ‖v b‖ ^ 2 = vecNormSq v := rfl
        rw [e2]; nlinarith

lemma op_dd {X : n → ℝ} (hX : ∀ a, 0 ≤ X a) (hX1 : ∀ a, X a ≤ 1) {A : Matrix n n ℂ} {α : ℝ} (hA : OpNormLe A α) (k : ℕ) :
    OpNormLe (dd X k A) (2 * 3 ^ k * α) := by
  have h := op_near hX (by norm_num : (0 : ℝ) < 2) hA k
  have h2 := op_weight hA zero_le_one zero_le_one (f := X) (g := fun b => -X b)
    (fun a => by rw [abs_of_nonneg (hX a)]; exact hX1 a) (fun a => by rw [abs_neg, abs_of_nonneg (hX a)]; exact hX1 a) k
  have e : dd X k A = (((1 : ℝ) / k.factorial : ℝ) : ℂ) • (fun a b => (((X a + -X b) ^ k : ℝ) : ℂ) * A a b : Matrix n n ℂ) := by
    funext a b
    change (((X a - X b) ^ k / k.factorial : ℝ) : ℂ) * A a b =
      (((1 : ℝ) / k.factorial : ℝ) : ℂ) * ((((X a + -X b) ^ k : ℝ) : ℂ) * A a b)
    push_cast; ring
  rw [e]
  refine opNormLe_mono (opNormLe_smul _ h2) ?_
  have hf1 : ((1 : ℝ) / k.factorial) ≤ 1 := by
    rw [div_le_one (by positivity)]; exact_mod_cast Nat.succ_le_of_lt (Nat.factorial_pos k)
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have h3 : ((1 : ℝ) + 1) ^ k ≤ 3 ^ k := pow_le_pow_left₀ (by norm_num) (by norm_num) k
  have h4 : 0 ≤ ((1 : ℝ) + 1) ^ k * α := mul_nonneg (by positivity) hA.1
  have h5 := mul_le_mul_of_nonneg_right h3 hA.1
  have h6 := mul_le_of_le_one_left h4 hf1
  have h7 : 0 ≤ (3 : ℝ) ^ k * α := mul_nonneg (by positivity) hA.1
  calc _ ≤ (1 + 1) ^ k * α := h6
    _ ≤ 3 ^ k * α := h5
    _ ≤ 2 * (3 ^ k * α) := by linarith
    _ = _ := by ring

/-- Hilbert-Schmidt norm of the near part. -/
lemma hs_near {X : n → ℝ} (hX : ∀ a, 0 ≤ X a) {lam : ℝ} (hl : 0 < lam) (A : Matrix n n ℂ) (k : ℕ) :
    hsNorm (nearP X lam (dd X k A)) ≤ (3 * lam) ^ k * hsNorm A := by
  rw [hsNorm, hsNorm, ← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ (3 * lam) ^ k), ← Real.sqrt_mul (sq_nonneg _)]
  refine Real.sqrt_le_sqrt ?_
  unfold hsNormSq
  simp only [mul_sum]
  refine sum_le_sum fun a _ => sum_le_sum fun b _ => ?_
  rw [← mul_pow]
  refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
  unfold nearP
  split_ifs with h
  · rw [dd, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_pow]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    have ha := blk_bounds hX hl a
    have hb := blk_bounds hX hl b
    have h1 : (blk X lam a : ℝ) ≤ blk X lam b + 1 := by exact_mod_cast h.1
    have h2 : (blk X lam b : ℝ) ≤ blk X lam a + 1 := by exact_mod_cast h.2
    have h3 : |X a - X b| ≤ 3 * lam := by rw [abs_le]; constructor <;> nlinarith
    refine (div_le_self (by positivity) ?_).trans (pow_le_pow_left₀ (abs_nonneg _) h3 k)
    rw [abs_of_nonneg (Nat.cast_nonneg _)]
    exact_mod_cast Nat.succ_le_of_lt (Nat.factorial_pos k)
  · rw [norm_zero]; positivity

/-- Moment of order `r`. -/
def momS (X : n → ℝ) (r : ℕ) (A : Matrix n n ℂ) : ℝ := ∑ a, ∑ b, (X a - X b) ^ (2 * r) * ‖A a b‖ ^ 2

lemma momS_nonneg (X : n → ℝ) (r : ℕ) (A : Matrix n n ℂ) : 0 ≤ momS X r A :=
  sum_nonneg fun a _ => sum_nonneg fun b _ => by rw [pow_mul]; positivity

/-- Hilbert-Schmidt norm of the far part. -/
lemma hs_far {X : n → ℝ} (hX : ∀ a, 0 ≤ X a) (hX1 : ∀ a, X a ≤ 1) {lam : ℝ} (hl : 0 < lam) (A : Matrix n n ℂ) (k r : ℕ) :
    hsNorm (dd X k A - nearP X lam (dd X k A)) ≤ (lam ^ r)⁻¹ * Real.sqrt (momS X r A) := by
  rw [hsNorm, ← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ (lam ^ r)⁻¹), ← Real.sqrt_mul (sq_nonneg _)]
  refine Real.sqrt_le_sqrt ?_
  unfold hsNormSq momS
  simp only [mul_sum]
  refine sum_le_sum fun a _ => sum_le_sum fun b _ => ?_
  rw [Matrix.sub_apply, nearP]
  split_ifs with h
  · rw [sub_self, norm_zero, zero_pow two_ne_zero]
    exact mul_nonneg (sq_nonneg _) (mul_nonneg (by rw [pow_mul]; positivity) (sq_nonneg _))
  · rw [sub_zero, dd, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_pow]
    have ha := blk_bounds hX hl a
    have hb := blk_bounds hX hl b
    have h3 : lam ≤ |X a - X b| := by
      unfold nearB at h
      rcases not_and_or.1 h with h | h
      · have h1 : (blk X lam b : ℝ) + 2 ≤ blk X lam a := by exact_mod_cast (by omega : blk X lam b + 2 ≤ blk X lam a)
        refine le_trans ?_ (le_abs_self _); nlinarith
      · have h1 : (blk X lam a : ℝ) + 2 ≤ blk X lam b := by exact_mod_cast (by omega : blk X lam a + 2 ≤ blk X lam b)
        rw [abs_sub_comm]
        refine le_trans ?_ (le_abs_self _); nlinarith
    have h4 : |X a - X b| ≤ 1 := by rw [abs_le]; constructor <;> linarith [hX a, hX b, hX1 a, hX1 b]
    have h5 : |X a - X b| ^ k / |(k.factorial : ℝ)| ≤ (lam ^ r)⁻¹ * |X a - X b| ^ r := by
      have h6 : |X a - X b| ^ k / |(k.factorial : ℝ)| ≤ 1 := by
        rw [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) k.factorial), div_le_one (by positivity)]
        refine (pow_le_one₀ (abs_nonneg _) h4).trans ?_
        exact_mod_cast Nat.succ_le_of_lt (Nat.factorial_pos k)
      refine h6.trans ?_
      rw [← div_eq_inv_mul, le_div_iff₀ (by positivity), one_mul]
      exact pow_le_pow_left₀ hl.le h3 r
    calc _ ≤ ((lam ^ r)⁻¹ * |X a - X b| ^ r * ‖A a b‖) ^ 2 :=
          pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right h5 (norm_nonneg _)) 2
      _ = _ := by rw [mul_pow, mul_pow, ← pow_mul, mul_comm r 2, pow_mul, sq_abs, ← pow_mul]; ring

lemma hsNorm_add_le (A B : Matrix n n ℂ) : hsNorm (A + B) ≤ hsNorm A + hsNorm B := by
  have h1 := real_sum_mul_sq_le (univ : Finset (n × n)) (fun p => ‖A p.1 p.2‖) (fun p => ‖B p.1 p.2‖)
  have hA : ∑ p : n × n, ‖A p.1 p.2‖ ^ 2 = hsNorm A ^ 2 := by rw [hsNorm_sq, hsNormSq, Fintype.sum_prod_type]
  have hB : ∑ p : n × n, ‖B p.1 p.2‖ ^ 2 = hsNorm B ^ 2 := by rw [hsNorm_sq, hsNormSq, Fintype.sum_prod_type]
  rw [hA, hB, ← mul_pow] at h1
  have h2 := abs_le_of_sq_le_sq h1 (mul_nonneg (hsNorm_nonneg A) (hsNorm_nonneg B))
  have h3 : hsNorm (A + B) ^ 2 ≤ (hsNorm A + hsNorm B) ^ 2 := by
    rw [add_sq, ← hA, ← hB, hsNorm_sq, hsNormSq, ← Fintype.sum_prod_type' (f := fun a b => ‖(A + B) a b‖ ^ 2)]
    have h4 : ∑ p : n × n, ‖(A + B) p.1 p.2‖ ^ 2 ≤ ∑ p : n × n, (‖A p.1 p.2‖ ^ 2 +
        2 * (‖A p.1 p.2‖ * ‖B p.1 p.2‖) + ‖B p.1 p.2‖ ^ 2) := by
      refine sum_le_sum fun p _ => ?_
      have := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (A p.1 p.2) (B p.1 p.2)) 2
      rw [Matrix.add_apply]; linarith [add_sq ‖A p.1 p.2‖ ‖B p.1 p.2‖]
    rw [sum_add_distrib, sum_add_distrib, ← mul_sum] at h4
    linarith [(le_abs_self _).trans h2]
  exact le_of_sq_le_sq h3 (add_nonneg (hsNorm_nonneg A) (hsNorm_nonneg B))

lemma hsNorm_sum_le {ι : Type*} (s : Finset ι) (A : ι → Matrix n n ℂ) : hsNorm (∑ i ∈ s, A i) ≤ ∑ i ∈ s, hsNorm (A i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hsNorm, hsNormSq]
  | insert i s hi ih =>
    rw [sum_insert hi, sum_insert hi]; exact (hsNorm_add_le _ _).trans (add_le_add_right ih _)

lemma hs_mul_right {A B : Matrix n n ℂ} {c : ℝ} (hB : OpNormLe B c) : hsNorm (A * B) ≤ hsNorm A * c := by
  rw [hsNorm, hsNorm, ← Real.sqrt_sq hB.1, ← Real.sqrt_mul (hsNormSq_nonneg A)]
  exact Real.sqrt_le_sqrt (hsNormSq_mul_le_hsNormSq_mul_opNormSq hB)

/-! ### The expansion -/

lemma rank_add_le' (A B : Matrix n n ℂ) : (A + B).rank ≤ A.rank + B.rank := by
  have h : LinearMap.range (A + B).mulVecLin ≤ LinearMap.range A.mulVecLin ⊔ LinearMap.range B.mulVecLin := by
    rintro _ ⟨v, rfl⟩
    rw [Matrix.mulVecLin_add]
    exact Submodule.add_mem_sup ⟨v, rfl⟩ ⟨v, rfl⟩
  exact (Submodule.finrank_mono h).trans (Submodule.finrank_add_le_finrank_add_finrank _ _)

lemma rank_sum_le {ι : Type*} (s : Finset ι) (A : ι → Matrix n n ℂ) : (∑ i ∈ s, A i).rank ≤ ∑ i ∈ s, (A i).rank := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [sum_insert hi, sum_insert hi]; exact (rank_add_le' _ _).trans (Nat.add_le_add_left ih _)

section Expansion

open PowerSeries in
/-- The approximants of the commutators, their recursion and the rank of the error. -/
lemma exists_seq (X : n → ℝ) {A Y Yt : Matrix n n ℂ} {V : n → ℂ} (hY : Y = A + Y * diagonal V * A)
    (hY1 : Y = A + A * diagonal V * Y) : ∃ z : ℕ → Matrix n n ℂ, z 0 = Yt ∧
      (∀ k, z (k + 1) = (1 + Yt * diagonal V) * dd X (k + 1) A +
        ∑ p ∈ antidiagonal k, (1 + Yt * diagonal V) * dd X (p.1 + 1) A * diagonal V * z p.2) ∧
      ∀ k, (dd X k Y - z k).rank ≤ (k + 1) * (Y - Yt).rank := by
  set d : PowerSeries (Matrix n n ℂ) := PowerSeries.mk fun k => if k = 0 then 0 else dd X k A with hd
  set y : PowerSeries (Matrix n n ℂ) := PowerSeries.mk fun k => dd X k Y with hy
  have h0 : constantCoeff d = 0 := by rw [← coeff_zero_eq_constantCoeff_apply, hd, coeff_mk]; simp
  have hAd : C A + d = PowerSeries.mk fun k => dd X k A := by
    ext1 k
    rw [map_add, coeff_C, hd, coeff_mk, coeff_mk]
    split_ifs with h
    · rw [h, dd_zero, add_zero]
    · rw [zero_add]
  have hyy : y = (C A + d) + (C A + d) * C (diagonal V) * y := by
    ext1 k
    rw [hAd, map_add, coeff_mul, coeff_mk, hy, coeff_mk]
    simp only [coeff_mul_C, coeff_mk]
    rw [← dd_leibniz]
    conv_lhs => rw [hY1]
    funext a b; simp only [dd, Matrix.add_apply]; ring
  obtain ⟨z, l, q, hz, hD⟩ := diff_series (Y' := Yt) h0 hY hyy
  have hz' : z = C Yt + C (1 + Yt * diagonal V) * d + C (1 + Yt * diagonal V) * d * C (diagonal V) * z := by
    conv_lhs => rw [hz]
    noncomm_ring
  refine ⟨fun k => coeff k z, ?_, fun k => ?_, fun k => ?_⟩
  · simp only
    conv_lhs => rw [hz]
    rw [coeff_zero_eq_constantCoeff_apply]; simp [h0]
  · simp only
    conv_lhs => rw [hz']
    rw [map_add, map_add, coeff_C, coeff_C_mul, coeff_mul, Finset.Nat.sum_antidiagonal_succ]
    simp only [coeff_mul_C, coeff_C_mul, hd, coeff_mk]
    simp
  · have e : dd X k Y - coeff k z = ∑ p ∈ antidiagonal k, coeff p.1 l * (Y - Yt) * coeff p.2 q := by
      have := congrArg (coeff k) hD
      rw [map_sub, coeff_mul, hy, coeff_mk] at this
      simpa only [coeff_mul_C] using this
    simp only
    rw [e]
    refine (rank_sum_le _ _).trans ?_
    refine (sum_le_card_nsmul _ _ (Y - Yt).rank fun p _ => ?_).trans (by rw [Finset.Nat.card_antidiagonal, smul_eq_mul])
    exact (rank_mul_le_left _ _).trans (rank_mul_le_right _ _)

lemma sum_anti (f : ℕ → ℝ) (k : ℕ) : ∑ p ∈ antidiagonal k, f p.2 = ∑ j ∈ range (k + 1), f j := by
  rw [← Finset.Nat.sum_antidiagonal_swap, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]; rfl

lemma geo_step {κ b : ℝ} (hb : b ≤ κ) (s : ℝ) (k : ℕ) :
    b + s * ∑ j ∈ range (k + 1), κ * (1 + s) ^ j ≤ κ * (1 + s) ^ (k + 1) := by
  have := geom_sum_mul (1 + s) (k + 1)
  rw [add_sub_cancel_left] at this
  rw [← mul_sum]
  have e : s * (κ * ∑ i ∈ range (k + 1), (1 + s) ^ i) = κ * ((1 + s) ^ (k + 1) - 1) := by rw [← this]; ring
  rw [e]; linarith

/-- **Small part and low rank part of a commutator of high order.** -/
theorem cross_decomp {X : n → ℝ} (hX : ∀ a, 0 ≤ X a) (hX1 : ∀ a, X a ≤ 1) {A Y Yt : Matrix n n ℂ} {V : n → ℂ}
    (hY : Y = A + Y * diagonal V * A) (hY1 : Y = A + A * diagonal V * Y) {α v0 M lam g κ s : ℝ} (hA : OpNormLe A α)
    (hα : 1 ≤ α) (hV : ∀ a, ‖V a‖ ≤ v0) (hv0 : 1 ≤ v0) (hM : 0 ≤ M) (hl : 0 < lam) (hl1 : lam ≤ 1)
    (hYt : OpNormLe Yt M) (hYs : hsNorm Yt ≤ g * hsNorm A) (hg : g = 1 + M * v0) (hκ : κ = 2 * g * α)
    (hs : s = 3 * g * α * v0) (r : ℕ) :
    ∃ Z, (dd X r Y - Z).rank ≤ (r + 1) * (Y - Yt).rank ∧
      hsNorm Z ≤ κ * (3 * (1 + s)) ^ r * (lam ^ r * hsNorm A + (lam ^ r)⁻¹ * Real.sqrt (momS X r A)) := by
  obtain ⟨z, hz0, hz, hrk⟩ := exists_seq (Yt := Yt) X hY hY1
  refine ⟨z r, hrk r, ?_⟩
  have hg1 : 1 ≤ g := by rw [hg]; nlinarith
  have hgα : g ≤ g * α := by nlinarith
  have hκg : g ≤ κ := by rw [hκ]; nlinarith
  have hκM : M ≤ κ := by nlinarith
  have hκ0 : 0 < κ := by linarith
  have hgv : 0 < g * α * v0 := by positivity
  have hs0 : 0 < s := by rw [hs]; linarith
  have hs1 : 2 * g * α * v0 ≤ s := by rw [hs]; linarith
  have hs2 : g * v0 + 2 * g * α * v0 ≤ s := by rw [hs]; nlinarith
  set h0 := hsNorm A with hh0
  have hh0' : 0 ≤ h0 := hsNorm_nonneg A
  set L := (lam ^ r)⁻¹ * Real.sqrt (momS X r A) with hL
  have hL0 : 0 ≤ L := mul_nonneg (by positivity) (Real.sqrt_nonneg _)
  set G := 1 + Yt * diagonal V with hG
  have hDV : OpNormLe (diagonal V) v0 := opNormLe_diagonal _ (by linarith) hV
  have hG1 : OpNormLe G g := by
    rw [hG, hg]
    exact opNormLe_add (opNormLe_of_unitary 1 (by simp)) (opNormLe_mul hYt hDV)
  set N : ℕ → Matrix n n ℂ := fun k => nearP X lam (dd X k A) with hN
  have hNo : ∀ k, OpNormLe (N k) (2 * (3 * lam) ^ k * α) := fun k => op_near hX hl hA k
  have hNh : ∀ k, hsNorm (N k) ≤ (3 * lam) ^ k * h0 := fun k => hs_near hX hl A k
  have hFh : ∀ k, hsNorm (dd X k A - N k) ≤ L := fun k => hs_far hX hX1 hl A k r
  have hdo : ∀ k, OpNormLe (dd X k A) (2 * 3 ^ k * α) := fun k => op_dd hX hX1 hA k
  have h3l : ∀ k, (3 * lam) ^ k ≤ 3 ^ k := fun k => pow_le_pow_left₀ (by positivity) (by linarith) k
  have main : ∀ k, OpNormLe (z k) (κ * (1 + s) ^ k * 3 ^ k) ∧ ∃ P Q, z k = P + Q ∧
      hsNorm P ≤ κ * (1 + s) ^ k * ((3 * lam) ^ k * h0) ∧ hsNorm Q ≤ κ * (1 + s) ^ k * (3 ^ k * L) := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      cases k with
      | zero =>
        rw [hz0]
        refine ⟨by simpa using opNormLe_mono hYt hκM, Yt, 0, (add_zero _).symm, ?_, ?_⟩
        · simp only [pow_zero, mul_one, one_mul]
          exact hYs.trans (mul_le_mul_of_nonneg_right hκg hh0')
        · have : hsNorm (0 : Matrix n n ℂ) = 0 := by simp [hsNorm, hsNormSq]
          rw [this]; positivity
      | succ k =>
        have hlt : ∀ p ∈ antidiagonal k, p.2 < k + 1 := fun p hp => by rw [mem_antidiagonal] at hp; omega
        have hpow : ∀ p ∈ antidiagonal k, ∀ x : ℝ, x ^ (p.1 + 1) * x ^ p.2 = x ^ (k + 1) := fun p hp x => by
          rw [mem_antidiagonal] at hp; rw [← pow_add]; congr 1; omega
        have hS0 : ∀ j, 0 ≤ κ * (1 + s) ^ j := fun j => by positivity
        constructor
        · rw [hz]
          refine opNormLe_mono (opNormLe_add (opNormLe_mul hG1 (hdo (k + 1))) (opNormLe_sum _
            (c := fun p => 3 ^ (k + 1) * (2 * g * α * v0 * (κ * (1 + s) ^ p.2))) fun p hp => ?_)) ?_
          · refine opNormLe_mono (opNormLe_mul (opNormLe_mul (opNormLe_mul hG1 (hdo (p.1 + 1))) hDV)
              (ih p.2 (hlt p hp)).1) (le_of_eq ?_)
            rw [← hpow p hp 3]; ring
          · rw [← mul_sum, ← mul_sum, sum_anti fun j => κ * (1 + s) ^ j]
            have h1 := geo_step (κ := κ) (b := 2 * g * α) hκ.ge s k
            have h2 := mul_le_mul_of_nonneg_right hs1 (sum_nonneg fun j (_ : j ∈ range (k + 1)) => hS0 j)
            have h3 : (0 : ℝ) < 3 ^ (k + 1) := by positivity
            have h4 := mul_le_mul_of_nonneg_left ((add_le_add_right h2 (2 * g * α)).trans h1) h3.le
            linarith
        · choose! P Q hPQ hP hQ using fun j hj => (ih j hj).2
          refine ⟨G * N (k + 1) + ∑ p ∈ antidiagonal k, G * N (p.1 + 1) * diagonal V * P p.2,
            G * (dd X (k + 1) A - N (k + 1)) + ∑ p ∈ antidiagonal k, (G * (dd X (p.1 + 1) A - N (p.1 + 1)) * diagonal V *
              z p.2 + G * N (p.1 + 1) * diagonal V * Q p.2), ?_, ?_, ?_⟩
          · rw [hz]
            have : ∀ p ∈ antidiagonal k, G * dd X (p.1 + 1) A * diagonal V * z p.2 =
                G * N (p.1 + 1) * diagonal V * P p.2 + (G * (dd X (p.1 + 1) A - N (p.1 + 1)) * diagonal V * z p.2 +
                  G * N (p.1 + 1) * diagonal V * Q p.2) := fun p hp => by
              have h5 := hPQ p.2 (hlt p hp)
              calc _ = G * N (p.1 + 1) * diagonal V * z p.2 + G * (dd X (p.1 + 1) A - N (p.1 + 1)) * diagonal V * z p.2 := by
                    noncomm_ring
                _ = G * N (p.1 + 1) * diagonal V * (P p.2 + Q p.2) +
                    G * (dd X (p.1 + 1) A - N (p.1 + 1)) * diagonal V * z p.2 := by rw [← h5]
                _ = _ := by noncomm_ring
            rw [sum_congr rfl this, sum_add_distrib]
            noncomm_ring
          · refine (hsNorm_add_le _ _).trans ?_
            have a1 : hsNorm (G * N (k + 1)) ≤ g * ((3 * lam) ^ (k + 1) * h0) :=
              (hsNorm_mul_le_opNorm_mul_hsNorm hG1).trans (mul_le_mul_of_nonneg_left (hNh _) hG1.1)
            have a2 : ∀ p ∈ antidiagonal k, hsNorm (G * N (p.1 + 1) * diagonal V * P p.2) ≤
                (3 * lam) ^ (k + 1) * h0 * (2 * g * α * v0 * (κ * (1 + s) ^ p.2)) := fun p hp => by
              refine (hsNorm_mul_le_opNorm_mul_hsNorm (opNormLe_mul (opNormLe_mul hG1 (hNo (p.1 + 1))) hDV)).trans ?_
              refine (mul_le_mul_of_nonneg_left (hP p.2 (hlt p hp)) (by positivity)).trans (le_of_eq ?_)
              rw [← hpow p hp (3 * lam)]; ring
            have a3 := (hsNorm_sum_le (antidiagonal k) fun p => G * N (p.1 + 1) * diagonal V * P p.2).trans (sum_le_sum a2)
            rw [← mul_sum, ← mul_sum, sum_anti fun j => κ * (1 + s) ^ j] at a3
            have h1 := geo_step (κ := κ) hκg s k
            have h2 := mul_le_mul_of_nonneg_right hs1 (sum_nonneg fun j (_ : j ∈ range (k + 1)) => hS0 j)
            have h3 : (0 : ℝ) ≤ (3 * lam) ^ (k + 1) * h0 := by positivity
            have h4 := mul_le_mul_of_nonneg_left ((add_le_add_right h2 g).trans h1) h3
            linarith
          · refine (hsNorm_add_le _ _).trans ?_
            have p3 : ∀ j : ℕ, (1 : ℝ) ≤ 3 ^ j := fun j => one_le_pow₀ (by norm_num)
            have a1 : hsNorm (G * (dd X (k + 1) A - N (k + 1))) ≤ 3 ^ (k + 1) * L * g := by
              refine ((hsNorm_mul_le_opNorm_mul_hsNorm hG1).trans (mul_le_mul_of_nonneg_left (hFh _) hG1.1)).trans ?_
              nlinarith [p3 (k + 1), mul_nonneg hG1.1 hL0]
            have a2 : ∀ p ∈ antidiagonal k, hsNorm (G * (dd X (p.1 + 1) A - N (p.1 + 1)) * diagonal V * z p.2 +
                G * N (p.1 + 1) * diagonal V * Q p.2) ≤
                3 ^ (k + 1) * L * ((g * v0 + 2 * g * α * v0) * (κ * (1 + s) ^ p.2)) := fun p hp => by
              have b1 : hsNorm (G * (dd X (p.1 + 1) A - N (p.1 + 1)) * diagonal V * z p.2) ≤
                  g * L * v0 * (κ * (1 + s) ^ p.2 * 3 ^ p.2) := by
                refine (hs_mul_right (ih p.2 (hlt p hp)).1).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
                refine (hs_mul_right hDV).trans (mul_le_mul_of_nonneg_right ?_ hDV.1)
                exact (hsNorm_mul_le_opNorm_mul_hsNorm hG1).trans (mul_le_mul_of_nonneg_left (hFh _) hG1.1)
              have b2 : hsNorm (G * N (p.1 + 1) * diagonal V * Q p.2) ≤
                  g * (2 * 3 ^ (p.1 + 1) * α) * v0 * (κ * (1 + s) ^ p.2 * (3 ^ p.2 * L)) := by
                refine (hsNorm_mul_le_opNorm_mul_hsNorm (opNormLe_mul (opNormLe_mul hG1
                  (opNormLe_mono (hNo (p.1 + 1)) ?_)) hDV)).trans
                    (mul_le_mul_of_nonneg_left (hQ p.2 (hlt p hp)) (by positivity))
                exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (h3l _) (by norm_num)) hA.1
              have b3 : (3 : ℝ) ^ p.2 ≤ 3 ^ (k + 1) := pow_le_pow_right₀ (by norm_num) (hlt p hp).le
              have b4 : g * L * v0 * (κ * (1 + s) ^ p.2 * 3 ^ p.2) ≤ g * L * v0 * (κ * (1 + s) ^ p.2 * 3 ^ (k + 1)) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left b3 (hS0 _)) (by positivity)
              refine (hsNorm_add_le _ _).trans ((add_le_add (b1.trans b4) b2).trans (le_of_eq ?_))
              rw [← hpow p hp 3]; ring
            have a3 := (hsNorm_sum_le (antidiagonal k) fun p => G * (dd X (p.1 + 1) A - N (p.1 + 1)) * diagonal V * z p.2 +
              G * N (p.1 + 1) * diagonal V * Q p.2).trans (sum_le_sum a2)
            rw [← mul_sum, ← mul_sum, sum_anti fun j => κ * (1 + s) ^ j] at a3
            have h1 := geo_step (κ := κ) hκg s k
            have h2 := mul_le_mul_of_nonneg_right hs2 (sum_nonneg fun j (_ : j ∈ range (k + 1)) => hS0 j)
            have h3 : (0 : ℝ) ≤ 3 ^ (k + 1) * L := by positivity
            have h4 := mul_le_mul_of_nonneg_left ((add_le_add_right h2 g).trans h1) h3
            linarith
  obtain ⟨P, Q, e, hP, hQ⟩ := (main r).2
  rw [e]
  refine (hsNorm_add_le _ _).trans ((add_le_add hP hQ).trans (le_of_eq ?_))
  rw [mul_pow, mul_pow]; ring

end Expansion

/-! ### Truncation of large singular values and the final bound -/

/-- Sum of the powers `2 q` of the singular values. -/
def schat (q : ℕ) (Y : Matrix n n ℂ) : ℝ := ∑ i, (isHermitian_conjTranspose_mul_self Y).eigenvalues i ^ q

lemma exists_trunc (Y : Matrix n n ℂ) {M : ℝ} (hM : 0 < M) (q : ℕ) : ∃ Q : Matrix n n ℂ, OpNormLe (Y * Q) M ∧ OpNormLe Q 1 ∧
    ((Y - Y * Q).rank : ℝ) * M ^ (2 * q) ≤ schat q Y := by
  have hH := isHermitian_conjTranspose_mul_self Y
  set ev := hH.eigenvalues with hev
  have hev0 : ∀ i, 0 ≤ ev i := (posSemidef_conjTranspose_mul_self Y).eigenvalues_nonneg
  set U : Matrix n n ℂ := (hH.eigenvectorUnitary : Matrix n n ℂ) with hU
  have hUU : U * star U = 1 := Unitary.coe_mul_star_self hH.eigenvectorUnitary
  have hUU' : star U * U = 1 := Unitary.coe_star_mul_self hH.eigenvectorUnitary
  have hs : Yᴴ * Y = U * diagonal (RCLike.ofReal ∘ ev) * star U := by
    conv_lhs => rw [hH.spectral_theorem, Unitary.conjStarAlgAut_apply]
  have hUa : ∀ v, vecNormSq (star U *ᵥ v) = vecNormSq v := fun v => by
    rw [← quad_gram, star_eq_conjTranspose, conjTranspose_conjTranspose, ← star_eq_conjTranspose, hUU, Matrix.one_mulVec,
      cInner_self_re]
  have hUb : ∀ v, vecNormSq (U *ᵥ v) = vecNormSq v := fun v => by
    rw [← quad_gram, ← star_eq_conjTranspose, hUU', Matrix.one_mulVec, cInner_self_re]
  set d : n → ℂ := fun i => if ev i ≤ M ^ 2 then 1 else 0 with hd
  have hYU : ∀ w : n → ℂ, vecNormSq (Y *ᵥ (U *ᵥ w)) = ∑ i, ev i * ‖w i‖ ^ 2 := fun w => by
    rw [← quad_gram, hs, cInner_mulVec_left, ← star_eq_conjTranspose, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    have e : star U * (U * diagonal (RCLike.ofReal ∘ ev) * star U) * U = diagonal (RCLike.ofReal ∘ ev) := by
      rw [mul_assoc (star U), mul_assoc _ (star U) U, hUU', mul_one, ← mul_assoc, hUU', one_mul]
    rw [e, cInner, Complex.re_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [Matrix.mulVec_diagonal]
    have : star (w i) * ((RCLike.ofReal ∘ ev) i * w i) = ((ev i * ‖w i‖ ^ 2 : ℝ) : ℂ) := by
      rw [show star (w i) * ((RCLike.ofReal ∘ ev) i * w i) = (ev i : ℂ) * (star (w i) * w i) by
        simp only [Function.comp_apply]; change star (w i) * ((ev i : ℂ) * w i) = _; ring, Complex.star_def, Complex.conj_mul']
      push_cast; ring
    rw [this, Complex.ofReal_re]
  have hdv : ∀ (w : n → ℂ) i, ‖(diagonal d *ᵥ w) i‖ ^ 2 = if ev i ≤ M ^ 2 then ‖w i‖ ^ 2 else 0 := fun w i => by
    rw [Matrix.mulVec_diagonal]; simp only [hd]; split_ifs <;> simp
  refine ⟨U * diagonal d * star U, ?_, ?_, ?_⟩
  · rw [opNormLe_iff_sq _ hM.le]
    intro v
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hYU, ← hUa v]
    unfold vecNormSq
    rw [mul_sum]
    refine sum_le_sum fun i _ => ?_
    rw [hdv]
    split_ifs with h
    · exact mul_le_mul_of_nonneg_right h (sq_nonneg _)
    · rw [mul_zero]; positivity
  · rw [opNormLe_iff_sq _ zero_le_one]
    intro v
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hUb, ← hUa v, one_pow, one_mul]
    refine sum_le_sum fun i _ => ?_
    rw [hdv]; split_ifs
    · exact le_rfl
    · positivity
  · set S := univ.filter fun i => ¬ ev i ≤ M ^ 2 with hS
    have e : Y - Y * (U * diagonal d * star U) = Y * U * diagonal (fun i => 1 - d i) * star U := by
      have : (diagonal fun i => 1 - d i) = 1 - diagonal d := by rw [← diagonal_one, diagonal_sub]
      rw [this]
      calc _ = Y * (U * star U) - Y * (U * diagonal d * star U) := by rw [hUU, mul_one]
        _ = _ := by noncomm_ring
    have hr : (Y - Y * (U * diagonal d * star U)).rank ≤ S.card := by
      rw [e]
      refine (rank_mul_le_left _ _).trans ((rank_mul_le_right _ _).trans ?_)
      rw [rank_diagonal, Fintype.card_subtype]
      refine card_le_card fun i hi => ?_
      simp only [hd, mem_filter, mem_univ, true_and, hS] at hi ⊢
      intro h; simp [h] at hi
    calc _ ≤ (S.card : ℝ) * M ^ (2 * q) := mul_le_mul_of_nonneg_right (by exact_mod_cast hr) (by positivity)
      _ = ∑ _i ∈ S, (M ^ 2) ^ q := by rw [sum_const, nsmul_eq_mul, pow_mul]
      _ ≤ ∑ i ∈ S, ev i ^ q := sum_le_sum fun i hi =>
          pow_le_pow_left₀ (by positivity) (not_le.1 (mem_filter.1 hi).2).le q
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun i _ _ => pow_nonneg (hev0 i) q

/-- **A cross block at real energies.** -/
theorem cross_block {X : n → ℝ} (hX : ∀ a, 0 ≤ X a) (hX1 : ∀ a, X a ≤ 1) {A Y : Matrix n n ℂ} {V : n → ℂ}
    (hY : Y = A + Y * diagonal V * A) (hY1 : Y = A + A * diagonal V * Y) {α v0 M lam : ℝ} (hA : OpNormLe A α)
    (hα : 1 ≤ α) (hV : ∀ a, ‖V a‖ ≤ v0) (hv0 : 1 ≤ v0) (hM : 1 ≤ M) (hl : 0 < lam) (hl1 : lam ≤ 1) (r q : ℕ)
    {I₁ I₂ : Finset n} (h1 : ∀ a ∈ I₁, X a = 0) (h2 : ∀ a ∈ I₂, X a = 1)
    (hC : OpNormLe (projMat I₁ * Y * projMat I₂) 1) {sc : ℝ} (hsc : 0 ≤ sc) :
    gd ((sc : ℂ) • (projMat I₁ * Y * projMat I₂)) ≤
      2 * (sc * r.factorial * (4 * α * v0 * M) * (30 * α * v0 ^ 2 * M) ^ r) ^ 2 *
          (lam ^ (2 * r) * hsNormSq A + (lam ^ (2 * r))⁻¹ * momS X r A) +
        (r + 1) * (schat q Y / M ^ (2 * q)) * Real.log (1 + sc ^ 2) := by
  obtain ⟨Q, hQ1, hQ2, hQ3⟩ := exists_trunc Y (lt_of_lt_of_le one_pos hM) q
  have hDV : OpNormLe (diagonal V) v0 := opNormLe_diagonal _ (by linarith) hV
  have hYs : hsNorm (Y * Q) ≤ (1 + M * v0) * hsNorm A := by
    have e : Y * Q = A * Q + A * (diagonal V * (Y * Q)) := by
      conv_lhs => rw [hY1]
      noncomm_ring
    rw [e]
    refine (hsNorm_add_le _ _).trans ((add_le_add (hs_mul_right hQ2) (hs_mul_right (opNormLe_mul hDV hQ1))).trans
      (le_of_eq (by ring)))
  obtain ⟨Z, hZr, hZs⟩ := cross_decomp hX hX1 hY hY1 hA hα hV hv0 (by linarith : (0 : ℝ) ≤ M) hl hl1 hQ1 hYs rfl rfl rfl r
  set c : ℂ := (sc : ℂ) * ((-1) ^ r * (r.factorial : ℂ)) with hc
  have hcn : ‖c‖ = sc * r.factorial := by
    rw [hc, norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg hsc, Complex.norm_natCast]
  have hP : ∀ I : Finset n, OpNormLe (projMat I) 1 := fun I => opNormLe_diagonal _ zero_le_one fun i => by
    split_ifs <;> simp
  have hblock : (sc : ℂ) • (projMat I₁ * Y * projMat I₂) = c • (projMat I₁ * dd X r Y * projMat I₂) := by
    funext a b
    simp only [Matrix.smul_apply, projMat, Matrix.mul_diagonal, Matrix.diagonal_mul, smul_eq_mul, dd]
    split_ifs with ha hb
    · rw [h1 a ha, h2 b hb, hc]
      have hf : (r.factorial : ℂ) ≠ 0 := by exact_mod_cast r.factorial_ne_zero
      have h3 : ((-1 : ℂ) ^ r) * (-1) ^ r = 1 := by rw [← mul_pow]; simp
      push_cast
      rw [zero_sub]
      field_simp
      linear_combination (-(sc : ℂ) * Y a b) * h3
    all_goals simp
  set A' := c • (projMat I₁ * Z * projMat I₂) with hA'
  set B' := c • (projMat I₁ * (dd X r Y - Z) * projMat I₂) with hB'
  have hAB : (sc : ℂ) • (projMat I₁ * Y * projMat I₂) = A' + B' := by
    rw [hblock, hA', hB', ← smul_add]; congr 1; noncomm_ring
  have hop : OpNormLe ((sc : ℂ) • (projMat I₁ * Y * projMat I₂)) sc := by
    have := opNormLe_smul (sc : ℂ) hC
    rwa [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hsc, mul_one] at this
  refine (gd_lowRank hAB hop).trans (add_le_add ?_ ?_)
  · have e1 : hsNorm A' ≤ sc * r.factorial * hsNorm Z := by
      have : A' = (c • projMat I₁) * Z * projMat I₂ := by rw [hA', Matrix.smul_mul, Matrix.smul_mul]
      rw [this]
      refine (hs_mul_right (hP I₂)).trans ?_
      rw [mul_one, ← hcn]
      have h5 := hsNorm_mul_le_opNorm_mul_hsNorm (B := Z) (opNormLe_smul c (hP I₁))
      rwa [mul_one] at h5
    have g1 : 1 + M * v0 ≤ 2 * v0 * M := by nlinarith
    have g0 : 0 ≤ 1 + M * v0 := by positivity
    have g2 : 2 * (1 + M * v0) * α ≤ 4 * α * v0 * M := by nlinarith
    have g3 : 3 * (1 + 3 * (1 + M * v0) * α * v0) ≤ 30 * α * v0 ^ 2 * M := by
      have k1 : 3 * (1 + M * v0) * α * v0 ≤ 3 * (2 * v0 * M) * α * v0 := by gcongr
      have k2 : 1 ≤ α * v0 ^ 2 * M := one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le hα (one_le_pow₀ hv0)) hM
      nlinarith
    set a0 := hsNorm A
    set L := Real.sqrt (momS X r A)
    have ha0 : 0 ≤ a0 := hsNorm_nonneg A
    have hL0 : 0 ≤ L := Real.sqrt_nonneg _
    have hLs : L ^ 2 = momS X r A := Real.sq_sqrt (momS_nonneg X r A)
    have e2 : hsNorm A' ≤ sc * r.factorial * (4 * α * v0 * M) * (30 * α * v0 ^ 2 * M) ^ r *
        (lam ^ r * a0 + (lam ^ r)⁻¹ * L) := by
      refine e1.trans ?_
      have hp : (3 * (1 + 3 * (1 + M * v0) * α * v0)) ^ r ≤ (30 * α * v0 ^ 2 * M) ^ r :=
        pow_le_pow_left₀ (by positivity) g3 r
      calc _ ≤ sc * r.factorial * (2 * (1 + M * v0) * α * (3 * (1 + 3 * (1 + M * v0) * α * v0)) ^ r *
            (lam ^ r * a0 + (lam ^ r)⁻¹ * L)) := mul_le_mul_of_nonneg_left hZs (by positivity)
        _ ≤ sc * r.factorial * (4 * α * v0 * M * (30 * α * v0 ^ 2 * M) ^ r * (lam ^ r * a0 + (lam ^ r)⁻¹ * L)) := by gcongr
        _ = _ := by ring
    rw [← hsNorm_sq]
    refine (pow_le_pow_left₀ (hsNorm_nonneg _) e2 2).trans ?_
    rw [mul_pow, ← hLs, ← hsNorm_sq]
    have e3 : (lam ^ r * a0 + (lam ^ r)⁻¹ * L) ^ 2 ≤ 2 * (lam ^ (2 * r) * a0 ^ 2 + (lam ^ (2 * r))⁻¹ * L ^ 2) := by
      have h6 : lam ^ (2 * r) = (lam ^ r) ^ 2 := by rw [mul_comm, pow_mul]
      have h7 : ((lam ^ r) ^ 2)⁻¹ = ((lam ^ r)⁻¹) ^ 2 := (inv_pow _ _).symm
      rw [h6, h7, ← mul_pow, ← mul_pow]
      nlinarith [sq_nonneg (lam ^ r * a0 - (lam ^ r)⁻¹ * L)]
    refine (mul_le_mul_of_nonneg_left e3 (sq_nonneg _)).trans (le_of_eq (by ring))
  · refine mul_le_mul_of_nonneg_right ?_ (Real.log_nonneg (by nlinarith [sq_nonneg sc]))
    have e1 : B'.rank ≤ (r + 1) * (Y - Y * Q).rank := by
      have : B' = (c • projMat I₁) * (dd X r Y - Z) * projMat I₂ := by rw [hB', Matrix.smul_mul, Matrix.smul_mul]
      rw [this]
      exact (rank_mul_le_left _ _).trans ((rank_mul_le_right _ _).trans hZr)
    have e2 : ((Y - Y * Q).rank : ℝ) ≤ schat q Y / M ^ (2 * q) := by
      rw [le_div_iff₀ (by positivity)]; exact hQ3
    calc (B'.rank : ℝ) ≤ (r + 1) * ((Y - Y * Q).rank : ℝ) := by exact_mod_cast e1
      _ ≤ _ := mul_le_mul_of_nonneg_left e2 (by positivity)

end

end Anderson3D.Msd
