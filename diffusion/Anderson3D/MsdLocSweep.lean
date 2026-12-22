import Anderson3D.MsdLocStage

/-!
# One colour and one sweep in the full space

Moment proof, step 12, for abstract data. The samples `ω` have the weights `q ω`. Before tile `j` the sample is alive on a
set `live j`, which decreases in `j`; the kernel is `M j ω`, the diagonal `b j ω`.

* `obs`: the mean of the weighted potential, zero off the set of samples alive.
* `srcB`: the source of a box: its potential, its number of sites and its kernel.
* `box_src_local`: this source changes little while the kernel and the diagonal on the box change little.
* **`colour_step`**: the tiles of one colour. The bound of one tile (`htile`) and locality (`hloc`) are inputs.
* **`sweep_step`**: the colours of one sweep, one after another.
-/

namespace Anderson3D.Msd

open Finset
open scoped BigOperators Matrix

noncomputable section

set_option linter.unusedSectionVars false

variable {V E Ω : Type*} [Fintype V] [DecidableEq V] [Fintype E] [Fintype Ω]

/-- The mean of the weighted potential over the samples alive. -/
def obs (q : Ω → ℝ) (Q : CutSys V E) (live : Ω → Prop) [DecidablePred live] (M : Ω → Matrix V V ℝ) (b : Ω → V → ℝ) : ℝ :=
  ∑ ω, q ω * if live ω then wsum Q.tot (pot (M ω) (b ω)) else 0

/-- The source of a box. -/
def srcB (ρ : V → V → ℝ) (Q : CutSys V E) (R₀ : ℝ) (B : Finset V) (M : Matrix V V ℝ) (b : V → ℝ) : ℝ :=
  wsum Q.tot (pot (boxK B M) b) + ((B.card : ℝ) * R₀ + wsum ρ (boxK B M))

lemma wsum_sub_le {w X Y : Matrix V V ℝ} {W ε : ℝ} (hw0 : ∀ i j, 0 ≤ w i j) (hwW : ∀ i j, w i j ≤ W)
    (h : ∀ i, ∑ j, |X i j - Y i j| ≤ ε) (hW : 0 ≤ W) : wsum w X ≤ wsum w Y + Fintype.card V * (W * ε) := by
  have h1 : wsum w X - wsum w Y ≤ ∑ _i : V, W * ε := by
    unfold wsum
    rw [← sum_sub_distrib]
    refine sum_le_sum fun i _ => ?_
    rw [← sum_sub_distrib]
    calc ∑ j, (w i j * X i j - w i j * Y i j) ≤ ∑ j, W * |X i j - Y i j| := sum_le_sum fun j _ => by
          rw [← mul_sub]
          exact (mul_le_mul_of_nonneg_left (le_abs_self _) (hw0 i j)).trans
            (mul_le_mul_of_nonneg_right (hwW i j) (abs_nonneg _))
      _ = W * ∑ j, |X i j - Y i j| := (mul_sum _ _ W).symm
      _ ≤ W * ε := mul_le_mul_of_nonneg_left (h i) hW
  rw [sum_const, card_univ, nsmul_eq_mul] at h1
  linarith

/-- **The source of a box changes little.** `ε` bounds the rows of the differences of the potentials and of the kernels of the box. -/
lemma box_src_local {ρ : V → V → ℝ} {Q : CutSys V E} {R₀ W ε : ℝ} {B : Finset V} {M M' : Matrix V V ℝ} {b b' : V → ℝ}
    (hW : 0 ≤ W) (hρ0 : ∀ i j, 0 ≤ ρ i j) (hρW : ∀ i j, ρ i j ≤ W) (hQ0 : ∀ i j, 0 ≤ Q.tot i j) (hQW : ∀ i j, Q.tot i j ≤ W)
    (h1 : ∀ i, ∑ j, |pot (boxK B M) b i j - pot (boxK B M') b' i j| ≤ ε) (h2 : ∀ i, ∑ j, |boxK B M i j - boxK B M' i j| ≤ ε) :
    srcB ρ Q R₀ B M b ≤ srcB ρ Q R₀ B M' b' + 2 * (Fintype.card V * (W * ε)) := by
  have e1 := wsum_sub_le (w := Q.tot) hQ0 hQW h1 hW
  have e2 := wsum_sub_le (w := ρ) hρ0 hρW h2 hW
  unfold srcB
  linarith

/-- **One colour.** -/
theorem colour_step {q : Ω → ℝ} (hq : ∀ ω, 0 ≤ q ω) (hq1 : ∑ ω, q ω = 1) {n : ℕ} (B : ℕ → Finset V)
    (hB : ∀ i < n, ∀ j < n, i ≠ j → Disjoint (B i) (B j)) {ρ : V → V → ℝ} (hρ : ∀ a b, 0 ≤ ρ a b) {C R₀ κ ε : ℝ}
    (hR₀ : 0 ≤ R₀) (hκ : 0 ≤ κ) (hε : 0 ≤ ε) {Q : CutSys V E} (hQ : ∀ a b, 0 ≤ Q.tot a b) (hl : ∀ a b, ρ a b ≤ C * Q.tot a b)
    (live : ℕ → Ω → Prop) [∀ j, DecidablePred (live j)] {M : ℕ → Ω → Matrix V V ℝ} {b : ℕ → Ω → V → ℝ}
    (hanti : ∀ j ≤ n, ∀ ω, live j ω → live 0 ω) {v : Ω → V → ℝ} {η : Ω → ℝ}
    (hcon : ∀ ω, live 0 ω → Con (M 0 ω * Matrix.diagonal (b 0 ω)) (v ω) (η ω)) (hM : ∀ ω, live 0 ω → ∀ i j, 0 ≤ M 0 ω i j)
    (hb : ∀ ω, live 0 ω → ∀ i, 0 ≤ b 0 ω i)
    (htile : ∀ j < n, obs q Q (live (j + 1)) (M (j + 1)) (b (j + 1)) ≤ obs q Q (live j) (M j) (b j) +
      κ * (∑ ω, q ω * if live j ω then srcB ρ Q R₀ (B j) (M j ω) (b j ω) else 0) + ε)
    (hloc : ∀ j < n, ∀ ω, live j ω → srcB ρ Q R₀ (B j) (M j ω) (b j ω) ≤ srcB ρ Q R₀ (B j) (M 0 ω) (b 0 ω) + ε) :
    obs q Q (live n) (M n) (b n) ≤ obs q Q (live 0) (M 0) (b 0) +
      κ * ((1 + C) * obs q Q (live 0) (M 0) (b 0) + Fintype.card V * R₀) + n * ((κ + 1) * ε) := by
  have hs0 : ∀ ω, live 0 ω → ∀ j, 0 ≤ srcB ρ Q R₀ (B j) (M 0 ω) (b 0 ω) := fun ω hω j => by
    have h1 := (hcon ω hω).box (hM ω hω) (hb ω hω) (B j)
    have h2 := wsum_nn hQ (h1.pot_nn (boxK_nn (hM ω hω)))
    have h3 := wsum_nn hρ (boxK_nn (B := B j) (hM ω hω))
    have h4 : (0 : ℝ) ≤ (B j).card * R₀ := mul_nonneg (Nat.cast_nonneg _) hR₀
    unfold srcB
    linarith
  have hD : ∀ j < n, (∑ ω, q ω * if live j ω then srcB ρ Q R₀ (B j) (M j ω) (b j ω) else 0) ≤
      (∑ ω, q ω * if live 0 ω then srcB ρ Q R₀ (B j) (M 0 ω) (b 0 ω) else 0) + ε := fun j hj => by
    have e : (∑ ω, q ω * if live 0 ω then srcB ρ Q R₀ (B j) (M 0 ω) (b 0 ω) else 0) + ε =
        ∑ ω, q ω * ((if live 0 ω then srcB ρ Q R₀ (B j) (M 0 ω) (b 0 ω) else 0) + ε) := by
      simp_rw [mul_add]
      rw [sum_add_distrib, ← sum_mul, hq1, one_mul]
    rw [e]
    refine sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left ?_ (hq ω)
    by_cases h : live j ω
    · have h0 := hanti j hj.le ω h
      simp only [h, h0, ite_true]
      exact hloc j hj ω h
    · simp only [h, ite_false]
      by_cases h0 : live 0 ω
      · simp only [h0, ite_true]
        linarith [hs0 ω h0 j]
      · simp only [h0, ite_false]
        linarith
  refine (colour_mean (y := fun j => obs q Q (live j) (M j) (b j)) hκ htile hD).trans ?_
  have hsum : ∑ j ∈ range n, (∑ ω, q ω * if live 0 ω then srcB ρ Q R₀ (B j) (M 0 ω) (b 0 ω) else 0) ≤
      (1 + C) * obs q Q (live 0) (M 0) (b 0) + Fintype.card V * R₀ := by
    rw [sum_comm]
    have hV : (0 : ℝ) ≤ Fintype.card V * R₀ := mul_nonneg (Nat.cast_nonneg _) hR₀
    have e : (1 + C) * obs q Q (live 0) (M 0) (b 0) + Fintype.card V * R₀ =
        ∑ ω, q ω * ((1 + C) * (if live 0 ω then wsum Q.tot (pot (M 0 ω) (b 0 ω)) else 0) + Fintype.card V * R₀) := by
      unfold obs
      simp_rw [mul_add]
      rw [sum_add_distrib, ← sum_mul, hq1, one_mul, mul_sum]
      congr 1
      exact sum_congr rfl fun ω _ => by ring
    rw [e]
    refine sum_le_sum fun ω _ => ?_
    rw [← mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (hq ω)
    by_cases h0 : live 0 ω
    · simp only [h0, ite_true]
      exact boxes_source (range n) B (fun i hi j hj hij => hB i (mem_range.1 hi) j (mem_range.1 hj) hij) hρ hR₀ hQ hl
        (hcon ω h0) (hM ω h0) (hb ω h0)
    · simp only [h0, ite_false, sum_const_zero, mul_zero, zero_add]
      exact hV
  have := mul_le_mul_of_nonneg_left hsum hκ
  linarith

/-- **One sweep.** `y c` is the observable before colour `c`, `N c` the number of its tiles. -/
theorem sweep_step {m : ℕ} {y : ℕ → ℝ} {N : ℕ → ℕ} {κ C D ε κ' : ℝ} (hy : ∀ c ≤ m, 0 ≤ y c) (hD : 0 ≤ D)
    (h : ∀ c < m, y (c + 1) ≤ y c + κ * ((1 + C) * y c + D) + N c * ((κ + 1) * ε)) (hN : ∀ c < m, N c * ((κ + 1) * ε) ≤ κ * D)
    (hκ : 0 ≤ κ) (hC : 0 ≤ C) (hκ' : κ * (2 + C) ≤ κ') (hm : m * κ' ≤ 1) :
    y m ≤ y 0 + 2 * (m * κ') * (y 0 + D) := by
  have h0 : 0 ≤ κ' := (mul_nonneg hκ (by linarith)).trans hκ'
  refine group_bound hy hD h0 (fun c hc => ?_) hm
  have h1 := h c hc
  have h2 := hN c hc
  have hyc := hy c hc.le
  have h3 : κ * (2 + C) * (y c + D) ≤ κ' * (y c + D) := mul_le_mul_of_nonneg_right hκ' (by linarith)
  have h4 : 0 ≤ κ * (y c + C * D) := mul_nonneg hκ (by have := mul_nonneg hC hD; linarith)
  have h5 : κ * (2 + C) * (y c + D) = κ * ((1 + C) * y c + D) + κ * D + κ * (y c + C * D) := by ring
  linarith

end

end Anderson3D.Msd
