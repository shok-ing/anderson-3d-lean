import Anderson3D.MsdLocReset
import Anderson3D.MsdLocRec

/-!
# From the box of a tile to the torus

Moment proof, steps 10 to 12, for abstract data.

* `boxK B M`: the kernel `M` restricted to a set `B` of sites. `box_pot_le`: its potential is at most the one of `M`.
* **`rows_split`**: the change of the weighted potential on the torus is at most the change in the box, up to the errors of locality. Rows in
  the core of the box compare the torus with the box; all other rows do not change.
* `tile_step`: the mean over one tile, from the drift in the box (`tile_mean`).
* `box_source`: the source of the box is bounded by the potential of the box.
-/

namespace Anderson3D.Msd

open Finset
open scoped BigOperators Matrix

noncomputable section

set_option linter.unusedSectionVars false

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]

/-- Restriction to a box. -/
def boxK (B : Finset V) (M : Matrix V V ℝ) : Matrix V V ℝ := fun i j => if i ∈ B ∧ j ∈ B then M i j else 0

lemma boxK_nn {B : Finset V} {M : Matrix V V ℝ} (hM : ∀ i j, 0 ≤ M i j) (i j : V) : 0 ≤ boxK B M i j := by
  unfold boxK; split_ifs; exacts [hM i j, le_rfl]

lemma boxK_le {B : Finset V} {M : Matrix V V ℝ} (hM : ∀ i j, 0 ≤ M i j) (i j : V) : boxK B M i j ≤ M i j := by
  unfold boxK; split_ifs; exacts [le_rfl, hM i j]

/-- The restriction is a contraction of the same vector. -/
lemma Con.box {M : Matrix V V ℝ} {b v : V → ℝ} {η : ℝ} (h : Con (M * Matrix.diagonal b) v η) (hM : ∀ i j, 0 ≤ M i j)
    (hb : ∀ i, 0 ≤ b i) (B : Finset V) : Con (boxK B M * Matrix.diagonal b) v η := by
  refine ⟨mul_diag_nn (boxK_nn hM) hb, h.v0, h.η0, fun i => (sum_le_sum fun j _ => ?_).trans (h.le i)⟩
  rw [Matrix.mul_diagonal, Matrix.mul_diagonal]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (boxK_le hM i j) (hb j)) (h.v0 j).le

/-- The potential of the box is at most the potential of the torus. -/
lemma box_pot_le {M : Matrix V V ℝ} {b v : V → ℝ} {η : ℝ} (h : Con (M * Matrix.diagonal b) v η) (hM : ∀ i j, 0 ≤ M i j)
    (hb : ∀ i, 0 ≤ b i) (B : Finset V) (i j : V) : pot (boxK B M) b i j ≤ pot M b i j :=
  (h.box hM hb B).pot_mono h.unit (h.pot_nn hM) (boxK_nn hM) (boxK_le hM) hb (fun _ => le_rfl) i j

/-- The kernel is at most its potential. -/
lemma Con.le_pot {M : Matrix V V ℝ} {b v : V → ℝ} {η : ℝ} (h : Con (M * Matrix.diagonal b) v η) (hM : ∀ i j, 0 ≤ M i j)
    (hb : ∀ i, 0 ≤ b i) (i j : V) : M i j ≤ pot M b i j := by
  have h1 := congrFun (congrFun (pot_eq h.unit) i) j
  rw [Matrix.add_apply, Matrix.mul_apply] at h1
  rw [h1]
  exact le_add_of_nonneg_right (sum_nonneg fun k _ => mul_nonneg (mul_diag_nn hM hb i k) (h.pot_nn hM k j))

/-- **The change on the torus and the change in the box.** `P`, `P'` are the potentials on the torus before and after, `R`, `R'` the ones in
the box, `Cr` the core of the box. -/
theorem rows_split {w P P' R R' : Matrix V V ℝ} {W ε : ℝ} (hw0 : ∀ i j, 0 ≤ w i j) (hwW : ∀ i j, w i j ≤ W) (Cr : Finset V)
    (h1 : ∀ a ∈ Cr, ∑ j, |P a j - R a j| ≤ ε) (h2 : ∀ a ∈ Cr, ∑ j, |P' a j - R' a j| ≤ ε)
    (h3 : ∀ a ∉ Cr, ∑ j, |P' a j - P a j| ≤ ε) (h4 : ∀ a ∉ Cr, ∑ j, |R' a j - R a j| ≤ ε) :
    wsum w P' ≤ wsum w P + (wsum w R' - wsum w R) + Fintype.card V * (W * (2 * ε)) := by
  have key : ∀ a, ∑ j, w a j * (P' a j - P a j - (R' a j - R a j)) ≤ W * (2 * ε) := by
    intro a
    have hrow : ∀ {X Y : V → ℝ}, ∑ j, |X j| ≤ ε → ∑ j, |Y j| ≤ ε → ∑ j, w a j * (X j - Y j) ≤ W * (2 * ε) := fun {X Y} hX hY => by
      calc _ ≤ ∑ j, W * (|X j| + |Y j|) := sum_le_sum fun j _ => by
            have t1 : X j - Y j ≤ |X j| + |Y j| := by linarith [le_abs_self (X j), neg_abs_le (Y j)]
            exact (mul_le_mul_of_nonneg_left t1 (hw0 a j)).trans
              (mul_le_mul_of_nonneg_right (hwW a j) (add_nonneg (abs_nonneg _) (abs_nonneg _)))
        _ = W * (∑ j, |X j| + ∑ j, |Y j|) := by rw [← mul_sum, sum_add_distrib]
        _ ≤ _ := by
            rcases isEmpty_or_nonempty V with hV | ⟨⟨j⟩⟩
            · exact (hV.false a).elim
            · exact mul_le_mul_of_nonneg_left (by linarith) ((hw0 a j).trans (hwW a j))
    by_cases ha : a ∈ Cr
    · refine (le_of_eq (sum_congr rfl fun j _ => ?_)).trans (hrow (h2 a ha) (h1 a ha))
      ring
    · exact hrow (h3 a ha) (h4 a ha)
  have h5 := sum_le_sum fun a (_ : a ∈ (univ : Finset V)) => key a
  rw [sum_const, card_univ, nsmul_eq_mul] at h5
  have e : ∑ a, ∑ j, w a j * (P' a j - P a j - (R' a j - R a j)) =
      wsum w P' - wsum w P - (wsum w R' - wsum w R) := by
    unfold wsum
    simp only [mul_sub, sum_sub_distrib]
  rw [e] at h5
  linarith

/-- **One tile, on the torus.** `Y` is the observable of the box, `Yf` the one of the torus at the exit, `y₀` its value at the entry. -/
theorem tile_step {Ω : Type*} [Fintype Ω] {T : ℕ → Type*} [∀ k, Fintype (T k)] [∀ k, DecidableEq (T k)] {p : Ω → ℝ}
    (hp : ∀ ω, 0 ≤ p ω) (hp1 : ∑ ω, p ω = 1) {n : ℕ} {Y : ℕ → Ω → ℝ} (hY : ∀ k ω, 0 ≤ Y k ω) (τ : ∀ k, Ω → T k)
    {κ D S y₀ r₀ err : ℝ} (hD : 0 ≤ D)
    (h : ∀ k < n, ∀ t, ∑ ω ∈ univ.filter (fun ω => τ k ω = t), p ω * Y (k + 1) ω ≤
      ∑ ω ∈ univ.filter (fun ω => τ k ω = t), p ω * (Y k ω + κ / ((n - k : ℕ) : ℝ) * (Y k ω + D)))
    (hS : κ * ∑ k ∈ range n, 1 / ((n - k : ℕ) : ℝ) ≤ S) (hS0 : 0 ≤ S) (hS1 : S ≤ 1) (h0 : ∀ ω, Y 0 ω = r₀) {Yf : Ω → ℝ}
    (hYf : ∀ ω, Yf ω ≤ y₀ + (Y n ω - r₀) + err) : ∑ ω, p ω * Yf ω ≤ y₀ + 2 * S * (r₀ + D) + err := by
  have h1 := tile_mean hp hp1 hY τ hD h hS hS0 hS1
  have e0 : ∑ ω, p ω * Y 0 ω = r₀ := by simp only [h0]; rw [← sum_mul, hp1, one_mul]
  rw [e0] at h1
  have h2 : ∑ ω, p ω * Yf ω ≤ ∑ ω, (p ω * Y n ω + (y₀ - r₀ + err) * p ω) := sum_le_sum fun ω _ => by
    have := mul_le_mul_of_nonneg_left (hYf ω) (hp ω)
    linarith
  rw [sum_add_distrib, ← mul_sum, hp1] at h2
  linarith

/-- When the run is killed inside a tile, both observables are zero, and the comparison still holds. -/
lemma killed_le {w : Matrix V V ℝ} (hw0 : ∀ i j, 0 ≤ w i j) {M : Matrix V V ℝ} {b v : V → ℝ} {η err : ℝ}
    (h : Con (M * Matrix.diagonal b) v η) (hM : ∀ i j, 0 ≤ M i j) (hb : ∀ i, 0 ≤ b i) (B : Finset V) (he : 0 ≤ err) :
    0 ≤ wsum w (pot M b) + (0 - wsum w (pot (boxK B M) b)) + err := by
  linarith [wsum_mono hw0 (box_pot_le h hM hb B)]

/-- **The source of a box.** The weighted sum of the kernel is at most the one of its potential. -/
lemma box_source {ρ : V → V → ℝ} {C : ℝ} {Q : CutSys V E} (hρ : ∀ a b, 0 ≤ ρ a b)
    (hl : ∀ a b, ρ a b ≤ C * Q.tot a b) {M : Matrix V V ℝ} {b v : V → ℝ} {η : ℝ}
    (h : Con (M * Matrix.diagonal b) v η) (hM : ∀ i j, 0 ≤ M i j) (hb : ∀ i, 0 ≤ b i) :
    wsum ρ M ≤ C * wsum Q.tot (pot M b) := by
  unfold wsum
  rw [mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [mul_sum]
  refine sum_le_sum fun j _ => ?_
  rw [← mul_assoc]
  exact (mul_le_mul_of_nonneg_right (hl i j) (hM i j)).trans (mul_le_mul_of_nonneg_left (h.le_pot hM hb i j)
    ((hρ i j).trans (hl i j)))

end

end Anderson3D.Msd
