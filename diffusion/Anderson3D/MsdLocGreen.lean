import Anderson3D.MsdWeight
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# The potential at the start of a group of stages is the Green kernel of the chain

Moment proof, step 15, for abstract data. With `F = a M a` and `b = (1 - α) a²`,

`a (α Ψ_b(M)) a = α ∑ₖ (1 - α)ᵏ F^(k+1)`.

* `Con.tendsto_series`: the partial sums of the potential.
* `conj_pow`: the powers.
* **`pot_le_of_series`**: a bound of all partial sums on the right, with any nonnegative weight, is a bound of the potential. This is the form
  in which the chain bound (`green_moment_split`) is stated.
* `sub_pow`, `sum_sub`: a kernel that vanishes off a set `A` and its restriction to the subtype of `A`.
-/

namespace Anderson3D.Msd

open Finset Filter Topology
open scoped BigOperators Matrix

noncomputable section

set_option linter.unusedSectionVars false

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Partial sums of the potential. -/
lemma pot_expand {M : Matrix V V ℝ} {b : V → ℝ} (hu : IsUnit (1 - M * Matrix.diagonal b)) (N : ℕ) :
    pot M b = ∑ k ∈ range N, (M * Matrix.diagonal b) ^ k * M + (M * Matrix.diagonal b) ^ N * pot M b := by
  unfold pot
  conv_lhs => rw [res_expand hu N]
  rw [Matrix.add_mul, Matrix.sum_mul, Matrix.mul_assoc]

/-- The partial sums converge. -/
theorem Con.tendsto_series {M : Matrix V V ℝ} {b v : V → ℝ} {η lo up : ℝ} (h : Con (M * Matrix.diagonal b) v η) (hη : η ≤ 1)
    (hlo : 0 < lo) (h1 : ∀ i, lo ≤ v i) (h2 : ∀ i, v i ≤ up) (hM : ∀ i j, 0 ≤ M i j) (i j : V) :
    Tendsto (fun N => ∑ k ∈ range N, ((M * Matrix.diagonal b) ^ k * M) i j) atTop (𝓝 (pot M b i j)) := by
  set A := M * Matrix.diagonal b with hA
  set S : ℝ := ∑ k, pot M b k j with hS
  have hP := h.pot_nn hM
  have hup : 0 ≤ up / lo := div_nonneg ((hlo.le.trans (h1 i)).trans (h2 i)) hlo.le
  have e : ∀ N, ∑ k ∈ range N, (A ^ k * M) i j = pot M b i j - (A ^ N * pot M b) i j := fun N => by
    have h3 := congrFun (congrFun (pot_expand h.unit N) i) j
    rw [Matrix.add_apply, Matrix.sum_apply] at h3
    linarith
  have h0 : ∀ N, 0 ≤ (A ^ N * pot M b) i j := fun N => by
    rw [Matrix.mul_apply]
    exact sum_nonneg fun k _ => mul_nonneg (pow_nn h.nn N i k) (hP k j)
  have h4 : ∀ N, (A ^ N * pot M b) i j ≤ up / lo * S * (1 - η) ^ N := fun N => by
    rw [Matrix.mul_apply]
    have h5 := h.pow_row hη hlo h1 h2 N i
    calc _ ≤ ∑ k, (A ^ N) i k * S := sum_le_sum fun k _ =>
          mul_le_mul_of_nonneg_left (single_le_sum (f := fun k => pot M b k j) (fun k _ => hP k j) (mem_univ k)) (pow_nn h.nn N i k)
      _ = (∑ k, (A ^ N) i k) * S := (sum_mul _ _ _).symm
      _ ≤ up / lo * (1 - η) ^ N * S := mul_le_mul_of_nonneg_right h5 (sum_nonneg fun k _ => hP k j)
      _ = _ := by ring
  have h6 : Tendsto (fun N : ℕ => up / lo * S * (1 - η) ^ N) atTop (𝓝 0) := by
    have h7 := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := 1 - η) (by linarith) (by linarith [h.η0])).const_mul (up / lo * S)
    rwa [mul_zero] at h7
  have h8 := squeeze_zero h0 h4 h6
  have h9 := (tendsto_const_nhds (x := pot M b i j)).sub h8
  rw [sub_zero] at h9
  exact h9.congr fun N => (e N).symm

/-- The kernel with the weight `a` at both ends. -/
def conjK (a : V → ℝ) (M : Matrix V V ℝ) : Matrix V V ℝ := fun i j => a i * M i j * a j

lemma conj_pow (a : V → ℝ) (M : Matrix V V ℝ) (q : ℝ) (k : ℕ) (i j : V) :
    a i * ((M * Matrix.diagonal fun x => q * a x ^ 2) ^ k * M) i j * a j = q ^ k * (conjK a M ^ (k + 1)) i j := by
  induction k generalizing i with
  | zero => simp [conjK]
  | succ k ih =>
    rw [pow_succ' (M * _) k, Matrix.mul_assoc, Matrix.mul_apply, pow_succ' (conjK a M) (k + 1), Matrix.mul_apply, mul_sum, mul_sum, sum_mul]
    refine sum_congr rfl fun l _ => ?_
    rw [Matrix.mul_diagonal]
    have h := ih l
    calc _ = q * (a i * M i l * a l) * (a l * ((M * Matrix.diagonal fun x => q * a x ^ 2) ^ k * M) l j * a j) := by ring
      _ = q * (a i * M i l * a l) * (q ^ k * (conjK a M ^ (k + 1)) l j) := by rw [h]
      _ = _ := by unfold conjK; ring

/-- **From the partial sums to the potential.** -/
theorem pot_le_of_series {M : Matrix V V ℝ} {a v : V → ℝ} {η lo up α X : ℝ} {g : V → V → ℝ}
    (h : Con (M * Matrix.diagonal fun x => (1 - α) * a x ^ 2) v η) (hη : η ≤ 1) (hlo : 0 < lo) (h1 : ∀ i, lo ≤ v i)
    (h2 : ∀ i, v i ≤ up) (hM : ∀ i j, 0 ≤ M i j)
    (hX : ∀ N : ℕ, α * ∑ k ∈ range N, (1 - α) ^ k * ∑ x, ∑ y, g x y * (conjK a M ^ (k + 1)) x y ≤ X) :
    α * ∑ x, ∑ y, g x y * (a x * pot M (fun x => (1 - α) * a x ^ 2) x y * a y) ≤ X := by
  have h3 : Tendsto (fun N : ℕ => α * ∑ x, ∑ y, g x y *
      (a x * (∑ k ∈ range N, ((M * Matrix.diagonal fun x => (1 - α) * a x ^ 2) ^ k * M : Matrix V V ℝ) x y) * a y)) atTop
      (𝓝 (α * ∑ x, ∑ y, g x y * (a x * pot M (fun x => (1 - α) * a x ^ 2) x y * a y))) := by
    refine Tendsto.const_mul _ (tendsto_finsetSum _ fun x _ => tendsto_finsetSum _ fun y _ => Tendsto.const_mul _ ?_)
    exact ((h.tendsto_series hη hlo h1 h2 hM x y).const_mul (a x)).mul_const (a y)
  refine le_of_tendsto h3 (Eventually.of_forall fun N => le_trans (le_of_eq ?_) (hX N))
  congr 1
  calc _ = ∑ x, ∑ y, ∑ k ∈ range N, g x y * ((1 - α) ^ k * (conjK a M ^ (k + 1)) x y) :=
        sum_congr rfl fun x _ => sum_congr rfl fun y _ => by
          rw [mul_sum, sum_mul, mul_sum]
          exact sum_congr rfl fun k _ => by rw [conj_pow]
    _ = ∑ x, ∑ k ∈ range N, ∑ y, g x y * ((1 - α) ^ k * (conjK a M ^ (k + 1)) x y) := sum_congr rfl fun x _ => sum_comm
    _ = ∑ k ∈ range N, ∑ x, ∑ y, g x y * ((1 - α) ^ k * (conjK a M ^ (k + 1)) x y) := sum_comm
    _ = _ := sum_congr rfl fun k _ => by
        rw [mul_sum]
        refine sum_congr rfl fun x _ => ?_
        rw [mul_sum]
        exact sum_congr rfl fun y _ => by ring

/-! ### Restriction to the active set -/

/-- A sum over the torus of a function that vanishes off `A`. -/
lemma sum_sub {A : Finset V} {f : V → ℝ} (h : ∀ x ∉ A, f x = 0) : ∑ x, f x = ∑ x : {x // x ∈ A}, f x := by
  rw [← sum_subset (subset_univ A) fun x _ hx => h x hx]
  exact (sum_coe_sort A f).symm

/-- The powers of a kernel that vanishes off `A`. -/
lemma sub_pow {A : Finset V} {F : Matrix V V ℝ} (hr : ∀ x ∉ A, ∀ y, F x y = 0) (hc : ∀ y ∉ A, ∀ x, F x y = 0) (k : ℕ) :
    (∀ x ∉ A, ∀ y, (F ^ (k + 1)) x y = 0) ∧ (∀ y ∉ A, ∀ x, (F ^ (k + 1)) x y = 0) ∧
      ∀ x y : {x // x ∈ A}, (F ^ (k + 1)) x y = ((F.submatrix (↑) (↑) : Matrix {x // x ∈ A} {x // x ∈ A} ℝ) ^ (k + 1)) x y := by
  induction k with
  | zero => simpa using ⟨fun x hx y => hr x hx y, fun y hy x => hc y hy x⟩
  | succ k ih =>
    refine ⟨fun x hx y => ?_, fun y hy x => ?_, fun x y => ?_⟩
    · rw [pow_succ', Matrix.mul_apply]
      exact sum_eq_zero fun l _ => by rw [hr x hx, zero_mul]
    · rw [pow_succ', Matrix.mul_apply]
      exact sum_eq_zero fun l _ => by rw [ih.2.1 y hy, mul_zero]
    · have e1 : (F ^ (k + 1 + 1)) (x : V) y = ∑ l, F x l * (F ^ (k + 1)) l y := by
        rw [pow_succ' F (k + 1), Matrix.mul_apply]
      have e2 : ((F.submatrix (↑) (↑) : Matrix {x // x ∈ A} {x // x ∈ A} ℝ) ^ (k + 1 + 1)) x y =
          ∑ l : {x // x ∈ A}, F x l * ((F.submatrix (↑) (↑) : Matrix {x // x ∈ A} {x // x ∈ A} ℝ) ^ (k + 1)) l y := by
        rw [pow_succ' _ (k + 1), Matrix.mul_apply]
        rfl
      rw [e1, e2, sum_sub (A := A) fun l hl => by rw [hc l hl, zero_mul]]
      exact sum_congr rfl fun l _ => by rw [ih.2.2 l y]

/-- The weighted sum of a power, on the active set. -/
lemma sum_sub_pow {A : Finset V} {F : Matrix V V ℝ} (hr : ∀ x ∉ A, ∀ y, F x y = 0) (hc : ∀ y ∉ A, ∀ x, F x y = 0) (g : V → V → ℝ)
    (k : ℕ) : ∑ x, ∑ y, g x y * (F ^ (k + 1)) x y = ∑ x : {x // x ∈ A}, ∑ y : {x // x ∈ A}, g x y *
      ((F.submatrix (↑) (↑) : Matrix {x // x ∈ A} {x // x ∈ A} ℝ) ^ (k + 1)) x y := by
  obtain ⟨h1, h2, h3⟩ := sub_pow hr hc k
  rw [sum_sub (A := A) fun x hx => sum_eq_zero fun y _ => by rw [h1 x hx, mul_zero]]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_sub (A := A) fun y hy => by rw [h2 y hy, mul_zero]]
  exact sum_congr rfl fun y _ => by rw [h3]

end

end Anderson3D.Msd
