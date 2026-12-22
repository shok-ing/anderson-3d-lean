import Anderson3D.MsdLocTile
import Anderson3D.MsdLocGreen

/-!
# One colour, one sweep, one group of stages

Moment proof, steps 12 and 15, for abstract data.

* `pot_box_off`: the potential of a box vanishes off the box.
* **`boxes_source`**: the sources of disjoint boxes add up to the observable of the torus plus the number of sites.
* `pot_zero`: with the diagonal `0` the potential is the kernel; this is the end of a group of stages.
* **`group_bound`**: finitely many steps, each with a small relative error and a small source.
* **`group_moment`**: Proposition 5 from the bounds of its steps: the kernel at the end is bounded by the Green kernel of the chain at the
  start.
-/

namespace Anderson3D.Msd

open Finset
open scoped BigOperators Matrix

noncomputable section

set_option linter.unusedSectionVars false

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]

/-- The potential, read from the right. -/
lemma pot_eq' {M : Matrix V V ℝ} {b : V → ℝ} (h : IsUnit (1 - M * Matrix.diagonal b)) :
    pot M b = M + pot M b * Matrix.diagonal b * M := by
  have e1 : M * (1 - Matrix.diagonal b * M) = (1 - M * Matrix.diagonal b) * M := by noncomm_ring
  have e2 : pot M b * (1 - Matrix.diagonal b * M) = M := by
    unfold pot
    rw [Matrix.mul_assoc, e1, ← Matrix.mul_assoc, res_left h, Matrix.one_mul]
  have e3 : pot M b - pot M b * Matrix.diagonal b * M = M := by
    refine Eq.trans ?_ e2
    noncomm_ring
  exact sub_eq_iff_eq_add.1 e3

/-- With the diagonal `0` the potential is the kernel. -/
lemma pot_zero (M : Matrix V V ℝ) : pot M (fun _ => 0) = M := by
  have e : Matrix.diagonal (fun _ : V => (0 : ℝ)) = 0 := Matrix.diagonal_zero
  unfold pot res
  rw [e, Matrix.mul_zero, sub_zero, inv_one, Matrix.one_mul]

/-- The potential of a box vanishes off the box. -/
lemma pot_box_off {B : Finset V} {M : Matrix V V ℝ} {b : V → ℝ} (h : IsUnit (1 - boxK B M * Matrix.diagonal b)) {i j : V}
    (hij : ¬(i ∈ B ∧ j ∈ B)) : pot (boxK B M) b i j = 0 := by
  have h0 : boxK B M i j = 0 := by unfold boxK; exact ite_eq_right hij
  by_cases hi : i ∈ B
  · have hj : j ∉ B := fun hj => hij ⟨hi, hj⟩
    have h1 := congrFun (congrFun (pot_eq' h) i) j
    rw [Matrix.add_apply, h0, zero_add, Matrix.mul_apply] at h1
    rw [h1]
    refine sum_eq_zero fun k _ => ?_
    have : boxK B M k j = 0 := by unfold boxK; exact ite_eq_right fun h => hj h.2
    rw [this, mul_zero]
  · have h1 := congrFun (congrFun (pot_eq h) i) j
    rw [Matrix.add_apply, h0, zero_add, Matrix.mul_apply] at h1
    rw [h1]
    refine sum_eq_zero fun k _ => ?_
    have : boxK B M i k = 0 := by unfold boxK; exact ite_eq_right fun h => hi h.1
    rw [Matrix.mul_diagonal, this, zero_mul, zero_mul]

/-- A weighted sum of a kernel that vanishes off a box. -/
lemma wsum_box {w X Y : Matrix V V ℝ} (hw : ∀ i j, 0 ≤ w i j) {B : Finset V} (hX : ∀ i j, ¬(i ∈ B ∧ j ∈ B) → X i j = 0)
    (hXY : ∀ i j, X i j ≤ Y i j) : wsum w X ≤ ∑ a ∈ B, ∑ b ∈ B, w a b * Y a b := by
  have e : wsum w X = ∑ a ∈ B, ∑ b ∈ B, w a b * X a b := by
    unfold wsum
    rw [← sum_subset (subset_univ B) fun a _ ha => sum_eq_zero fun b _ => by rw [hX a b fun h => ha h.1, mul_zero]]
    refine sum_congr rfl fun a _ => ?_
    rw [← sum_subset (subset_univ B) fun b _ hb => by rw [hX a b fun h => hb h.2, mul_zero]]
  rw [e]
  exact sum_le_sum fun a _ => sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (hXY a b) (hw a b)

/-- **The sources of the boxes of one colour.** -/
theorem boxes_source {J : Type*} (s : Finset J) (B : J → Finset V) (hB : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (B i) (B j))
    {ρ : V → V → ℝ} (hρ : ∀ a b, 0 ≤ ρ a b) {C R₀ : ℝ} (hR₀ : 0 ≤ R₀) {Q : CutSys V E} (hQ : ∀ a b, 0 ≤ Q.tot a b)
    (hl : ∀ a b, ρ a b ≤ C * Q.tot a b) {M : Matrix V V ℝ} {b v : V → ℝ} {η : ℝ} (h : Con (M * Matrix.diagonal b) v η)
    (hM : ∀ i j, 0 ≤ M i j) (hb : ∀ i, 0 ≤ b i) :
    ∑ j ∈ s, (wsum Q.tot (pot (boxK (B j) M) b) + ((B j).card * R₀ + wsum ρ (boxK (B j) M))) ≤
      (1 + C) * wsum Q.tot (pot M b) + Fintype.card V * R₀ := by
  have h1 : ∑ j ∈ s, wsum Q.tot (pot (boxK (B j) M) b) ≤ wsum Q.tot (pot M b) := by
    refine (sum_le_sum fun j _ => wsum_box (Y := pot M b) hQ (fun a b' hab => pot_box_off (h.box hM hb (B j)).unit hab)
      (box_pot_le h hM hb (B j))).trans ?_
    exact boxes_sum s B hB (f := fun a b' => Q.tot a b' * pot M b a b') fun a b' => mul_nonneg (hQ a b') (h.pot_nn hM a b')
  have h2 : ∑ j ∈ s, wsum ρ (boxK (B j) M) ≤ C * wsum Q.tot (pot M b) := by
    refine le_trans ?_ (box_source hρ hl h hM hb)
    refine (sum_le_sum fun j _ => wsum_box (Y := M) hρ (fun a b' hab => by unfold boxK; exact ite_eq_right hab)
      (boxK_le hM)).trans ?_
    exact boxes_sum s B hB (f := fun a b' => ρ a b' * M a b') fun a b' => mul_nonneg (hρ a b') (hM a b')
  have h3 : ∑ j ∈ s, ((B j).card : ℝ) * R₀ ≤ Fintype.card V * R₀ := by
    rw [← sum_mul]; exact mul_le_mul_of_nonneg_right (boxes_card s B hB) hR₀
  rw [sum_add_distrib, sum_add_distrib]
  linarith

/-- **Finitely many steps with small errors.** -/
theorem group_bound {n : ℕ} {y : ℕ → ℝ} {ε D : ℝ} (hy : ∀ k ≤ n, 0 ≤ y k) (hD : 0 ≤ D) (hε : 0 ≤ ε)
    (h : ∀ k < n, y (k + 1) ≤ y k + ε * (y k + D)) (hn : n * ε ≤ 1) : y n ≤ y 0 + 2 * (n * ε) * (y 0 + D) := by
  refine gron_small (w := fun _ => ε) (fun k hk => add_nonneg (hy k hk) hD) h ?_ (mul_nonneg (Nat.cast_nonneg _) hε) hn
  rw [sum_const, card_range, nsmul_eq_mul]

/-- **Proposition 5, from its steps.** `y 0` is the observable at the start of the group, `y n` the one at the end, both as means over the
samples `ω` with the weights `p ω`. At the start the diagonal is `(1 - α) a²`, at the end it is `0`. The partial sums of the chain bound the
result. -/
theorem group_moment {Ω : Type*} [Fintype Ω] {p : Ω → ℝ} (hp : ∀ ω, 0 ≤ p ω) {n : ℕ} {y : ℕ → ℝ} {ε D α : ℝ} (hy : ∀ k ≤ n, 0 ≤ y k)
    (hD : 0 ≤ D) (hε : 0 ≤ ε) (h : ∀ k < n, y (k + 1) ≤ y k + ε * (y k + D)) (hn : n * ε ≤ 1) {g : V → V → ℝ}
    {M M' : Ω → Matrix V V ℝ} {a a' : Ω → V → ℝ} {v : Ω → V → ℝ} {η lo up : Ω → ℝ} {live : Ω → Prop} [DecidablePred live]
    (hcon : ∀ ω, live ω → Con (M ω * Matrix.diagonal fun x => (1 - α) * a ω x ^ 2) (v ω) (η ω)) (hη : ∀ ω, live ω → η ω ≤ 1)
    (hlo : ∀ ω, live ω → 0 < lo ω) (h1 : ∀ ω, live ω → ∀ i, lo ω ≤ v ω i) (h2 : ∀ ω, live ω → ∀ i, v ω i ≤ up ω)
    (hM : ∀ ω, live ω → ∀ i j, 0 ≤ M ω i j)
    (h0 : y 0 ≤ ∑ ω, p ω * if live ω then
      α * ∑ x, ∑ z, g x z * (a ω x * pot (M ω) (fun x => (1 - α) * a ω x ^ 2) x z * a ω z) else 0)
    (hend : ∑ ω, p ω * ∑ x, ∑ z, g x z * conjK (a' ω) (M' ω) x z ≤ y n) {X : Ω → ℝ}
    (hX : ∀ ω, live ω → ∀ N : ℕ, α * ∑ k ∈ range N, (1 - α) ^ k * ∑ x, ∑ z, g x z * (conjK (a ω) (M ω) ^ (k + 1)) x z ≤ X ω)
    (hX0 : ∀ ω, 0 ≤ X ω) :
    ∑ ω, p ω * ∑ x, ∑ z, g x z * conjK (a' ω) (M' ω) x z ≤
      (1 + 2 * (n * ε)) * ∑ ω, p ω * X ω + 2 * (n * ε) * D := by
  have h3 := group_bound hy hD hε h hn
  have h4 : y 0 ≤ ∑ ω, p ω * X ω := h0.trans (sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (by
    split_ifs with hω
    · exact pot_le_of_series (hcon ω hω) (hη ω hω) (hlo ω hω) (h1 ω hω) (h2 ω hω) (hM ω hω) (hX ω hω)
    · exact hX0 ω) (hp ω))
  have h5 : 0 ≤ 1 + 2 * (n * ε) := by positivity
  have h6 := mul_le_mul_of_nonneg_left h4 h5
  linarith

end

end Anderson3D.Msd
