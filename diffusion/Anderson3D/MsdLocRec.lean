import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic

/-!
# The recursion over the slots of a tile and over the tiles of a sweep

Moment proof, steps 11 and 12, for abstract data.

* `gron`: the discrete Gronwall inequality with an additive source.
* **`tile_mean`**: a nonnegative observable whose conditional drift at slot `k` of `n` is at most `κ / (n - k)` times (itself plus `D`).
  The conditional law enters through the atoms of a transcript.
* **`colour_mean`**: the tiles of one colour, one after another. The source of a tile is read at the start of the colour up to `ε`.
* `boxes_sum`: sums over disjoint boxes.
-/

namespace Anderson3D.Msd

open Finset
open scoped BigOperators

/-- The discrete Gronwall inequality. -/
theorem gron {n : ℕ} {y w : ℕ → ℝ} {D : ℝ} (hy : ∀ k ≤ n, 0 ≤ y k + D)
    (h : ∀ k < n, y (k + 1) ≤ y k + w k * (y k + D)) :
    y n + D ≤ Real.exp (∑ k ∈ range n, w k) * (y 0 + D) := by
  have key : ∀ k ≤ n, y k + D ≤ Real.exp (∑ j ∈ range k, w j) * (y 0 + D) := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      have h1 := h k (by omega)
      have h2 : y (k + 1) + D ≤ Real.exp (w k) * (y k + D) := by
        have h3 := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (w k)) (hy k (by omega))
        linarith
      rw [sum_range_succ, add_comm (∑ j ∈ range k, w j), Real.exp_add, mul_assoc]
      exact h2.trans (mul_le_mul_of_nonneg_left (ih (by omega)) (Real.exp_pos _).le)
  exact key n le_rfl

/-- `gron` with a small total weight. -/
theorem gron_small {n : ℕ} {y w : ℕ → ℝ} {D S : ℝ} (hy : ∀ k ≤ n, 0 ≤ y k + D)
    (h : ∀ k < n, y (k + 1) ≤ y k + w k * (y k + D)) (hS : ∑ k ∈ range n, w k ≤ S) (hS0 : 0 ≤ S) (hS1 : S ≤ 1) :
    y n ≤ y 0 + 2 * S * (y 0 + D) := by
  have h1 := gron hy h
  have h0 := hy 0 (Nat.zero_le _)
  have h2 : Real.exp (∑ k ∈ range n, w k) ≤ 1 + 2 * S := by
    refine (Real.exp_le_exp.2 hS).trans ?_
    have h3 := Real.abs_exp_sub_one_le (x := S) (by rw [abs_of_nonneg hS0]; exact hS1)
    rw [abs_of_nonneg hS0] at h3
    linarith [le_abs_self (Real.exp S - 1)]
  have h4 := mul_le_mul_of_nonneg_right h2 h0
  linarith

variable {Ω : Type*} [Fintype Ω]

/-- A bound on every atom of a transcript is a bound of the mean. -/
lemma mean_of_atoms {T : Type*} [Fintype T] [DecidableEq T] (τ : Ω → T) {f g : Ω → ℝ}
    (h : ∀ t, ∑ ω ∈ univ.filter (fun ω => τ ω = t), f ω ≤ ∑ ω ∈ univ.filter (fun ω => τ ω = t), g ω) :
    ∑ ω, f ω ≤ ∑ ω, g ω := by
  rw [← sum_fiberwise univ τ f, ← sum_fiberwise univ τ g]
  exact sum_le_sum fun t _ => h t

/-- **One tile.** `p` is the law, `Y k` the observable before slot `k`, `τ k` the transcript of the first `k` slots. -/
theorem tile_mean {T : ℕ → Type*} [∀ k, Fintype (T k)] [∀ k, DecidableEq (T k)] {p : Ω → ℝ} (hp : ∀ ω, 0 ≤ p ω)
    (hp1 : ∑ ω, p ω = 1) {n : ℕ} {Y : ℕ → Ω → ℝ} (hY : ∀ k ω, 0 ≤ Y k ω) (τ : ∀ k, Ω → T k) {κ D S : ℝ} (hD : 0 ≤ D)
    (h : ∀ k < n, ∀ t, ∑ ω ∈ univ.filter (fun ω => τ k ω = t), p ω * Y (k + 1) ω ≤
      ∑ ω ∈ univ.filter (fun ω => τ k ω = t), p ω * (Y k ω + κ / ((n - k : ℕ) : ℝ) * (Y k ω + D)))
    (hS : κ * ∑ k ∈ range n, 1 / ((n - k : ℕ) : ℝ) ≤ S) (hS0 : 0 ≤ S) (hS1 : S ≤ 1) :
    ∑ ω, p ω * Y n ω ≤ ∑ ω, p ω * Y 0 ω + 2 * S * (∑ ω, p ω * Y 0 ω + D) := by
  refine gron_small (y := fun k => ∑ ω, p ω * Y k ω) (w := fun k => κ / ((n - k : ℕ) : ℝ)) (fun k _ =>
    add_nonneg (sum_nonneg fun ω _ => mul_nonneg (hp ω) (hY k ω)) hD) (fun k hk => ?_) ?_ hS0 hS1
  · refine (mean_of_atoms (τ k) (h k hk)).trans (le_of_eq ?_)
    have e : ∀ ω, p ω * (Y k ω + κ / ((n - k : ℕ) : ℝ) * (Y k ω + D)) =
        p ω * Y k ω + κ / ((n - k : ℕ) : ℝ) * (p ω * Y k ω) + κ / ((n - k : ℕ) : ℝ) * D * p ω := fun ω => by ring
    simp only [e, sum_add_distrib, ← mul_sum, hp1]
    ring
  · refine le_trans (le_of_eq ?_) hS
    rw [mul_sum]
    exact sum_congr rfl fun k _ => by ring

/-- **One colour.** `y j` is the mean of the observable after `j` tiles, `D j` the mean source of tile `j` when it is entered, `D' j` the
mean source of tile `j` at the start of the colour. -/
theorem colour_mean {n : ℕ} {y D D' : ℕ → ℝ} {κ ε : ℝ} (hκ : 0 ≤ κ) (h : ∀ j < n, y (j + 1) ≤ y j + κ * D j + ε)
    (hD : ∀ j < n, D j ≤ D' j + ε) : y n ≤ y 0 + κ * ∑ j ∈ range n, D' j + n * ((κ + 1) * ε) := by
  have key : ∀ k ≤ n, y k ≤ y 0 + κ * ∑ j ∈ range k, D' j + k * ((κ + 1) * ε) := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      have h1 := h k (by omega)
      have h2 := mul_le_mul_of_nonneg_left (hD k (by omega)) hκ
      have h3 := ih (by omega)
      rw [sum_range_succ]
      push_cast
      linarith
  exact key n le_rfl

/-- Sums over disjoint boxes. -/
lemma boxes_sum {V J : Type*} [Fintype V] [DecidableEq V] (s : Finset J) (B : J → Finset V)
    (hB : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (B i) (B j)) {f : V → V → ℝ} (hf : ∀ a b, 0 ≤ f a b) :
    ∑ j ∈ s, ∑ a ∈ B j, ∑ b ∈ B j, f a b ≤ ∑ a, ∑ b, f a b := by
  have h1 : ∀ j ∈ s, ∑ a ∈ B j, ∑ b ∈ B j, f a b ≤ ∑ a ∈ B j, ∑ b, f a b := fun j _ => sum_le_sum fun a _ =>
    sum_le_sum_of_subset_of_nonneg (subset_univ _) fun b _ _ => hf a b
  refine (sum_le_sum h1).trans ?_
  rw [← sum_biUnion fun i hi j hj hij => hB i hi j hj hij]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun a _ _ => sum_nonneg fun b _ => hf a b

/-- The number of sites in disjoint boxes. -/
lemma boxes_card {V J : Type*} [Fintype V] [DecidableEq V] (s : Finset J) (B : J → Finset V)
    (hB : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (B i) (B j)) : ∑ j ∈ s, ((B j).card : ℝ) ≤ Fintype.card V := by
  rw [← Nat.cast_sum, ← card_biUnion fun i hi j hj hij => hB i hi j hj hij]
  exact_mod_cast card_le_univ _

end Anderson3D.Msd
