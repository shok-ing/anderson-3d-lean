import Anderson3D.MsdJump
import Anderson3D.GapCFormDual
import Anderson3D.DiffuExt
import Anderson3D.GapAJoinForms

/-!
# The chain bound at a stage boundary

`F` is a symmetric nonnegative kernel on the active set `A`, `p` a positive weight with `F p ≤ (1 + ε) p`. If the dual
of the Dirichlet form with weights `p_i p_j F_ij` is comparable with `|z|² + b Λ⁺(z)` on neutral charges, and a
Poincare inequality with density holds at the scale `R = (α b)^(-1/2)`, then the moments of the powers of `F` at a geometric
time with mean `1/α` are bounded by the ones of `F` (`green_moment_split`). `legal_jump` is the jump bound at a legal stage boundary; the row bound for `F p` and the Poincare
inequality with density are hypotheses there.
-/

set_option linter.unusedSectionVars false

namespace Anderson3D.Msd

open Finset Anderson3D AndersonTools TrialUpdates GapALegalForm Anderson3D.StageState
open scoped BigOperators

noncomputable section

/-! ### Completion to a Markov chain by holding -/

section Hold

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The completed kernel. -/
def hold (F : Matrix V V ℝ) (p : V → ℝ) (ε : ℝ) : Matrix V V ℝ := fun i j =>
  F i j * p j / ((1 + ε) * p i) + if i = j then 1 - (∑ k, F i k * p k) / ((1 + ε) * p i) else 0

variable {F : Matrix V V ℝ} {p : V → ℝ} {ε : ℝ}

lemma hold_ge (hp : ∀ i, 0 < p i) (hε : 0 ≤ ε) (hrow : ∀ i, ∑ k, F i k * p k ≤ (1 + ε) * p i) (i j : V) :
    F i j * p j / ((1 + ε) * p i) ≤ hold F p ε i j := by
  have h : 0 < (1 + ε) * p i := mul_pos (by linarith) (hp i)
  unfold hold
  split_ifs
  · have := (div_le_one h).2 (hrow i); linarith
  · linarith

lemma hold_chain (hF : ∀ i j, 0 ≤ F i j) (hs : ∀ i j, F i j = F j i) (hp : ∀ i, 0 < p i) (hε : 0 ≤ ε)
    (hrow : ∀ i, ∑ k, F i k * p k ≤ (1 + ε) * p i) : RevChain (fun i => p i ^ 2) (hold F p ε) where
  mu0 i := sq_nonneg _
  nn i j := le_trans (div_nonneg (mul_nonneg (hF i j) (hp j).le) (mul_pos (by linarith) (hp i)).le) (hold_ge hp hε hrow i j)
  rev i j := by
    by_cases h : i = j
    · subst h; rfl
    · unfold hold
      rw [ite_eq_right h, ite_eq_right (Ne.symm h), hs i j, add_zero, add_zero]
      have h1 := (hp i).ne'; have h2 := (hp j).ne'; have h3 : (1 + ε) ≠ 0 := by linarith
      field_simp
      try ring
  row i := by
    unfold hold
    rw [sum_add_distrib, sum_ite_eq, ite_eq_left (mem_univ i), ← sum_div]; ring

lemma hold_dir (hp : ∀ i, 0 < p i) (hε : 0 ≤ ε) (u : V → ℝ) :
    dirF (fun i => p i ^ 2) (hold F p ε) u = (1 + ε)⁻¹ * ((1 / 2) * ∑ i, ∑ j, p i * p j * F i j * (u i - u j) ^ 2) := by
  have h3 : (1 + ε) ≠ 0 := by linarith
  unfold dirF
  rw [mul_left_comm, mul_sum (s := univ) (a := (1 + ε)⁻¹)]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun j _ => ?_
  by_cases h : i = j
  · subst h; simp
  · have h1 := (hp i).ne'
    unfold hold; rw [ite_eq_right h]; field_simp; ring

/-- Powers of the kernel against powers of the chain. -/
lemma pow_le_hold (hF : ∀ i j, 0 ≤ F i j) (hs : ∀ i j, F i j = F j i) (hp : ∀ i, 0 < p i) (hε : 0 ≤ ε)
    (hrow : ∀ i, ∑ k, F i k * p k ≤ (1 + ε) * p i) (k : ℕ) (i j : V) :
    0 ≤ (F ^ k) i j ∧ p i * (F ^ k) i j * p j ≤ (1 + ε) ^ k * (p i ^ 2 * (hold F p ε ^ k) i j) := by
  have hc := hold_chain hF hs hp hε hrow
  have hPk : ∀ k i j, 0 ≤ (hold F p ε ^ k) i j := fun k => by
    induction k with
    | zero => intro i j; rw [pow_zero, Matrix.one_apply]; split_ifs <;> norm_num
    | succ k ih => intro i j; rw [pow_succ, Matrix.mul_apply]; exact sum_nonneg fun l _ => mul_nonneg (ih i l) (hc.nn l j)
  induction k generalizing j with
  | zero =>
    rw [pow_zero, pow_zero, pow_zero, Matrix.one_apply]
    split_ifs with h
    · subst h; exact ⟨zero_le_one, le_of_eq (by ring)⟩
    · exact ⟨le_rfl, le_of_eq (by ring)⟩
  | succ k ih =>
    rw [pow_succ, Matrix.mul_apply, pow_succ (hold F p ε), Matrix.mul_apply]
    refine ⟨sum_nonneg fun l _ => mul_nonneg (ih l).1 (hF l j), ?_⟩
    rw [mul_sum, sum_mul, mul_sum, mul_sum]
    refine sum_le_sum fun l _ => ?_
    have h1 : F l j * p j ≤ (1 + ε) * p l * hold F p ε l j := by
      have h := hold_ge hp hε hrow l j
      rwa [div_le_iff₀ (mul_pos (by linarith) (hp l)), mul_comm (hold F p ε l j)] at h
    calc _ = p i * (F ^ k) i l * (F l j * p j) := by ring
      _ ≤ p i * (F ^ k) i l * ((1 + ε) * p l * hold F p ε l j) :=
          mul_le_mul_of_nonneg_left h1 (mul_nonneg (hp i).le (ih l).1)
      _ = (1 + ε) * hold F p ε l j * (p i * (F ^ k) i l * p l) := by ring
      _ ≤ (1 + ε) * hold F p ε l j * ((1 + ε) ^ k * (p i ^ 2 * (hold F p ε ^ k) i l)) :=
          mul_le_mul_of_nonneg_left (ih l).2 (mul_nonneg (by linarith) (hc.nn l j))
      _ = _ := by ring

/-- **Moments of the Green kernel of `F` at a geometric time**, from the jump bound for the completed chain. -/
theorem green_moment_split (hF : ∀ i j, 0 ≤ F i j) (hs : ∀ i j, F i j = F j i) (hp : ∀ i, 0 < p i) (hε : 0 ≤ ε)
    (hrow : ∀ i, ∑ k, F i k * p k ≤ (1 + ε) * p i) {f : V → ℝ} {len : V → V → ℝ} (hl0 : ∀ x y, 0 ≤ len x y)
    (hls : ∀ x y, len x y = len y x) (hld : ∀ x, len x x = 0) (hf : ∀ x y, |f y - f x| ≤ len x y) {R K κ α : ℝ} (hR : 0 < R)
    (hα0 : 0 < α) (hα : α ≤ 1) (hεα : 2 * ε ≤ α)
    (hJ : Jump (fun i => p i ^ 2) (hold F p ε) (fun x y => min 1 (len x y ^ 2 / R ^ 2)) K (α / 2)) (hK0 : 0 ≤ K) (hκ : 0 < κ)
    (hκ1 : κ ≤ 1) (hK : κ * K ≤ 1 / 4) {m : ℕ} (hm : ∀ x y, len x y ≤ 2 ^ m * R) (q N : ℕ) :
    α * ∑ k ∈ range N, (1 - α) ^ k * ∑ x, ∑ y, p x * (F ^ (k + 1)) x y * p y * |f y - f x| ^ (q + 1) ≤
      6 * (2 ^ q * (q + 1).factorial * (4 / κ) ^ (q + 1) * (16 / 3 * R ^ (q + 1) * ∑ x, p x ^ 2 +
        (m + 1) ^ (q + 2) * (10 / 3 * α⁻¹ * ∑ x, ∑ y, p x * F x y * p y * len x y ^ (q + 1)))) := by
  have hc := hold_chain hF hs hp hε hrow
  set P := hold F p ε with hP
  set T : ℕ → ℝ := fun k => ∑ x, ∑ y, p x ^ 2 * (P ^ k) x y * |f y - f x| ^ (q + 1) with hT
  have hPk : ∀ k i j, 0 ≤ (P ^ k) i j := fun k => by
    induction k with
    | zero => intro i j; rw [pow_zero, Matrix.one_apply]; split_ifs <;> norm_num
    | succ k ih => intro i j; rw [pow_succ, Matrix.mul_apply]; exact sum_nonneg fun l _ => mul_nonneg (ih i l) (hc.nn l j)
  have hT0 : ∀ k, 0 ≤ T k := fun k => sum_nonneg fun x _ => sum_nonneg fun y _ =>
    mul_nonneg (mul_nonneg (sq_nonneg _) (hPk k x y)) (by positivity)
  have h1 := chain_moment_split hc hl0 hls hf hR hJ hK0 hκ hκ1 hK (half_pos hα0) (by linarith) hm q (N + 1)
  -- the one-step moment
  have h2 : ∑ x, ∑ y, p x ^ 2 * P x y * len x y ^ (q + 1) ≤ ∑ x, ∑ y, p x * F x y * p y * len x y ^ (q + 1) := by
    refine sum_le_sum fun x _ => sum_le_sum fun y _ => ?_
    by_cases h : x = y
    · subst h; rw [hld, zero_pow (by omega), mul_zero, mul_zero]
    · refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (hl0 x y) _)
      rw [hP, hold, ite_eq_right h, add_zero]
      have hx := hp x
      have h3 : p x ^ 2 * (F x y * p y / ((1 + ε) * p x)) = p x * F x y * p y / (1 + ε) := by
        have h4 : (1 + ε) ≠ 0 := by linarith
        have := hx.ne'; field_simp
      rw [h3]
      exact div_le_self (mul_nonneg (mul_nonneg hx.le (hF x y)) (hp y).le) (by linarith)
  -- comparison of the powers
  have h3 : ∀ k, (1 - α) ^ k * ∑ x, ∑ y, p x * (F ^ (k + 1)) x y * p y * |f y - f x| ^ (q + 1) ≤
      3 * ((1 - α / 2) ^ (k + 1) * T (k + 1)) := by
    intro k
    have h4 : ∑ x, ∑ y, p x * (F ^ (k + 1)) x y * p y * |f y - f x| ^ (q + 1) ≤ (1 + ε) ^ (k + 1) * T (k + 1) := by
      simp only [hT, mul_sum]
      refine sum_le_sum fun x _ => sum_le_sum fun y _ => ?_
      have := mul_le_mul_of_nonneg_right (pow_le_hold hF hs hp hε hrow (k + 1) x y).2
        (by positivity : 0 ≤ |f y - f x| ^ (q + 1))
      refine this.trans (le_of_eq (by ring))
    have h5 : (1 - α) * (1 + ε) ≤ 1 - α / 2 := by nlinarith
    have h6 : (1 - α) ^ k * (1 + ε) ^ k ≤ (1 - α / 2) ^ k := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (mul_nonneg (by linarith) (by linarith)) h5 k
    have h7 : (1 + ε) ≤ 3 * (1 - α / 2) := by linarith
    calc _ ≤ (1 - α) ^ k * ((1 + ε) ^ (k + 1) * T (k + 1)) := mul_le_mul_of_nonneg_left h4 (pow_nonneg (by linarith) k)
      _ = ((1 - α) ^ k * (1 + ε) ^ k) * (1 + ε) * T (k + 1) := by ring
      _ ≤ (1 - α / 2) ^ k * (3 * (1 - α / 2)) * T (k + 1) := by
          refine mul_le_mul_of_nonneg_right ?_ (hT0 _)
          exact mul_le_mul h6 h7 (by linarith) (pow_nonneg (by linarith) k)
      _ = _ := by ring
  have h8 : ∑ k ∈ range N, (1 - α / 2) ^ (k + 1) * T (k + 1) ≤ ∑ k ∈ range (N + 1), (1 - α / 2) ^ k * T k := by
    rw [sum_range_succ']
    exact le_add_of_nonneg_right (mul_nonneg (pow_nonneg (by linarith) _) (hT0 _))
  have h9 : α * ∑ k ∈ range N, (1 - α) ^ k * ∑ x, ∑ y, p x * (F ^ (k + 1)) x y * p y * |f y - f x| ^ (q + 1) ≤
      6 * (α / 2 * ∑ k ∈ range (N + 1), (1 - α / 2) ^ k * T k) := by
    have h10 := (sum_le_sum fun k (_ : k ∈ range N) => h3 k)
    rw [← mul_sum] at h10
    nlinarith [mul_le_mul_of_nonneg_left (h10.trans (mul_le_mul_of_nonneg_left h8 (by norm_num))) hα0.le]
  refine h9.trans (mul_le_mul_of_nonneg_left (h1.trans ?_) (by norm_num))
  refine mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) (by positivity)
  have h11 : 5 / 3 * (α / 2)⁻¹ = 10 / 3 * α⁻¹ := by rw [inv_div]; ring
  rw [h11]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 (by positivity)) (by positivity)

end Hold

/-! ### The two form bounds on the torus -/

variable {L : ℕ} [NeZero L]

/-- Lattice steps. -/
def stp (d : Fin 3) (x : Torus3D L) : Torus3D L := x + torusBasis L d

lemma grad_re (v : Torus3D L → ℂ) : gradF (stp (L := L)) (fun x => (v x).re) ≤ torusGradNormSq L v := by
  unfold gradF torusGradNormSq stp
  refine sum_le_sum fun x _ => sum_le_sum fun d _ => ?_
  rw [← Complex.sub_re, ← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm _) 2

lemma grad_ofReal (v : Torus3D L → ℝ) : torusGradNormSq L (fun x => (v x : ℂ)) = gradF (stp (L := L)) v := by
  unfold gradF torusGradNormSq stp
  refine sum_congr rfl fun x _ => sum_congr rfl fun d _ => ?_
  rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, sq_abs]

/-- **The jump bound from the dual form bounds.** `K` depends only on the constants. -/
theorem jump_of_dual {A : Finset (Torus3D L)} (hA : A.Nonempty) {F : Matrix {i // i ∈ A} {i // i ∈ A} ℝ}
    {p : {i // i ∈ A} → ℝ} (hF : ∀ i j, 0 ≤ F i j) (hs : ∀ i j, F i j = F j i) (hp : ∀ i, 0 < p i) {ε pm pM b c C : ℝ}
    (hε : 0 ≤ ε) (hε1 : ε ≤ 1) (hrow : ∀ i, ∑ k, F i k * p k ≤ (1 + ε) * p i) (hpm : 0 < pm) (hpl : ∀ i, pm ≤ p i)
    (hpu : ∀ i, p i ≤ pM) (hb : 0 < b) (hc : 0 < c) (hC : 0 < C)
    (hform : ∀ z : {i // i ∈ A} → ℂ, ∑ i, z i = 0 →
      c * (Traces.vecNormSq z + b * torusInvLap L fun x => if hx : x ∈ A then z ⟨x, hx⟩ else 0) ≤
          SweepCommit.dualForm (portDirichlet p F) z ∧
        SweepCommit.dualForm (portDirichlet p F) z ≤
          C * (Traces.vecNormSq z + b * torusInvLap L fun x => if hx : x ∈ A then z ⟨x, hx⟩ else 0))
    {α R Λ c3 : ℝ} (hα0 : 0 < α) (hα : α ≤ 1) (hR : 0 < R) (hRb : α * R ^ 2 * b = 1) (hc3 : 0 ≤ c3) {f : Torus3D L → ℝ}
    (hf0 : ∀ x, 0 ≤ f x) (hfL : ∀ d x, |f (stp d x) - f x| ≤ Λ)
    (hD : ∀ v : Torus3D L → ℝ, ∑ x, v x ^ 2 ≤ c3 * (∑ x ∈ A, v x ^ 2 + R ^ 2 * gradF stp v)) :
    Jump (fun i => p i ^ 2) (hold F p ε) (fun x y => min 1 (|f y.1 - f x.1| ^ 2 / R ^ 2))
      (2 * (pM ^ 2 + 1) * C * (2 + 48 * c⁻¹ + 384 * c⁻¹ * (3 * Λ ^ 2 * (c3 * (pm⁻¹ ^ 2 + 1)))) +
        256 * c⁻¹ * (3 * Λ ^ 2 * (c3 * (pm⁻¹ ^ 2 + 1)))) α := by
  have hc' := hold_chain hF hs hp hε hrow
  have hw : ∀ i j, 0 ≤ p i * p j * F i j := fun i j => mul_nonneg (mul_nonneg (hp i).le (hp j).le) (hF i j)
  have hpD : ∀ g : {i // i ∈ A} → ℂ, 0 ≤ portDirichlet p F g := fun g => by
    unfold portDirichlet
    exact mul_nonneg (by norm_num) (sum_nonneg fun i _ => sum_nonneg fun j _ => mul_nonneg (hw i j) (sq_nonneg _))
  have hreal : ∀ u : {i // i ∈ A} → ℝ, portDirichlet p F (fun i => (u i : ℂ)) =
      (1 / 2) * ∑ i, ∑ j, p i * p j * F i j * (u i - u j) ^ 2 := fun u => by
    unfold portDirichlet
    congr 1
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hinv : (1 + ε)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have hinv2 : 1 / 2 ≤ (1 + ε)⁻¹ := by
    rw [one_div]; exact inv_anti₀ (by linarith) (by linarith)
  obtain ⟨i0, hi0⟩ := hA
  have hpM : 0 ≤ pM := ((hp ⟨i0, hi0⟩).le).trans (hpu _)
  have key := jump_of_form (E := Fin 3) (W := Torus3D L) hc' (fun i => i.1) (stp (L := L)) (f := f) (c1 := c⁻¹)
    (c2 := 2 * (pM ^ 2 + 1) * C) (c3 := c3 * (pm⁻¹ ^ 2 + 1)) (t := b) (α := α) (R := R) (Λ := Λ) (by positivity)
    (by positivity) (by positivity) hb hα0 hα hR hRb hf0 hfL ?_ ?_ ?_
  · simpa only [Fintype.card_fin, Nat.cast_ofNat] using key
  · intro v
    have h1 := GapCForm.dirichlet_le_split hb hc (fun i j => p i * p j * F i j) hw
      (fun i j => by rw [hs i j]; ring) (fun z hz => (hform z hz).1) (fun i => (v i.1 : ℂ)) (fun x => (v x : ℂ))
    have h2 : SweepCommit.dirichletFormC (fun i j => p i * p j * F i j) (fun i : {i // i ∈ A} => (v i.1 : ℂ)) =
        portDirichlet p F (fun i => (v i.1 : ℂ)) := rfl
    rw [h2, grad_ofReal] at h1
    simp only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sum_const_zero, zero_add] at h1
    rw [hold_dir hp hε, ← hreal]
    calc _ ≤ 1 * portDirichlet p F (fun i => (v i.1 : ℂ)) := mul_le_mul_of_nonneg_right hinv (hpD _)
      _ ≤ _ := by rw [one_mul]; exact h1.trans (le_of_eq (by rw [div_eq_mul_inv]; ring))
  · intro u
    have hbdd : ∀ z : {i // i ∈ A} → ℂ, ∑ i, z i = 0 → BddAbove (dualSet (portDirichlet p F) z) := by
      intro z hz
      by_cases h0 : z = 0
      · rw [h0]; exact Diffu.dbdd_zero hpD
      · refine Diffu.dbdd_of_pos (lt_of_lt_of_le ?_ (hform z hz).1)
        have h1 : 0 < Traces.vecNormSq z := by
          obtain ⟨i, hi⟩ := Function.ne_iff.1 h0
          exact sum_pos' (fun _ _ => sq_nonneg _) ⟨i, mem_univ i, by have := norm_pos_iff.2 hi; positivity⟩
        have h2 : 0 ≤ torusInvLap L fun x => if hx : x ∈ A then z ⟨x, hx⟩ else 0 :=
          sum_nonneg fun k _ => div_nonneg (sq_nonneg _) (mul_nonneg (by norm_num) (sum_nonneg fun _ _ => sq_nonneg _))
        exact mul_pos hc (add_pos_of_pos_of_nonneg h1 (mul_nonneg hb.le h2))
    obtain ⟨v, hv⟩ := exists_split_le ⟨i0, hi0⟩ hb hC (portDirichlet p F) (portDirichlet_smul p F) hbdd
      (fun z hz => (hform z hz).2) (fun i => (u i : ℂ))
    refine ⟨fun x => (v x).re, ?_⟩
    have hg := grad_re v
    have hg0 := gradF_nonneg (stp (L := L)) fun x => (v x).re
    have hD0 := hpD fun i => (u i : ℂ)
    have h1 : ∑ i, p i ^ 2 * (u i - (v i.1).re) ^ 2 ≤ pM ^ 2 * ∑ i, ‖(u i : ℂ) - v i.1‖ ^ 2 := by
      rw [mul_sum]
      refine sum_le_sum fun i _ => mul_le_mul (pow_le_pow_left₀ (hp i).le (hpu i) 2) ?_ (sq_nonneg _) (sq_nonneg _)
      have h3 : u i - (v i.1).re = ((u i : ℂ) - v i.1).re := by simp
      rw [h3, ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm _) 2
    have h4 : 1 / b * gradF (stp (L := L)) (fun x => (v x).re) ≤ b⁻¹ * torusGradNormSq L v := by
      rw [one_div]; exact mul_le_mul_of_nonneg_left hg (inv_pos.2 hb).le
    have hS : 0 ≤ ∑ i, ‖(u i : ℂ) - v i.1‖ ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
    have hG : 0 ≤ b⁻¹ * torusGradNormSq L v := mul_nonneg (inv_pos.2 hb).le (grad_nonneg v)
    rw [hold_dir hp hε, ← hreal]
    calc _ ≤ (pM ^ 2 + 1) * (∑ i, ‖(u i : ℂ) - v i.1‖ ^ 2 + b⁻¹ * torusGradNormSq L v) := by
          nlinarith [mul_nonneg (sq_nonneg pM) hG]
      _ ≤ (pM ^ 2 + 1) * (C * portDirichlet p F fun i => (u i : ℂ)) := mul_le_mul_of_nonneg_left hv (by positivity)
      _ = 2 * (pM ^ 2 + 1) * C * (1 / 2 * portDirichlet p F fun i => (u i : ℂ)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hinv2 hD0) (by positivity)
  · intro v
    refine (hD v).trans ?_
    have h1 : ∑ x ∈ A, v x ^ 2 ≤ pm⁻¹ ^ 2 * ∑ i : {i // i ∈ A}, p i ^ 2 * v i.1 ^ 2 := by
      rw [← sum_coe_sort A fun x => v x ^ 2, mul_sum]
      refine sum_le_sum fun i _ => ?_
      have h2 : 1 ≤ pm⁻¹ * p i := by rw [← div_eq_inv_mul, le_div_iff₀ hpm, one_mul]; exact hpl i
      have h3 : 1 ≤ (pm⁻¹ * p i) ^ 2 := one_le_pow₀ h2
      nlinarith [mul_le_mul_of_nonneg_right h3 (sq_nonneg (v i.1))]
    have h4 : 0 ≤ ∑ i : {i // i ∈ A}, p i ^ 2 * v i.1 ^ 2 := sum_nonneg fun _ _ => by positivity
    have h5 : 0 ≤ R ^ 2 * gradF (stp (L := L)) v := mul_nonneg (sq_nonneg _) (gradF_nonneg _ _)
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hc3
    nlinarith [mul_nonneg (sq_nonneg pm⁻¹) h5]

/-- **The jump bound at a legal stage boundary.** -/
theorem legal_jump {P : ScaleParams} {H : HorizonConfig P} {η : Torus3D H.L → Bool} {st : GlobalStageState H.L}
    (hleg : LegalStageBoundary P H η st) (hL : 3 ≤ H.L) (hA : st.activeSet.Nonempty) (ht : 0 < st.t0 * st.t) {ε : ℝ}
    (hε : 0 ≤ ε) (hε1 : ε ≤ 1) (hcr : 0 < P.c_r) (hcA : 0 < P.c_A) (hcb : 0 < P.c_broad) (hCb : 0 < P.C_broad)
    (hrow : ∀ i, ∑ k, st.activeF i k * st.siteP k.1 ≤ (1 + ε) * st.siteP i.1)
    {α R Λ c3 : ℝ} (hα0 : 0 < α) (hα : α ≤ 1) (hR : 0 < R) (hRb : α * R ^ 2 * (st.t0 * st.t) = 1) (hc3 : 0 ≤ c3)
    {f : Torus3D H.L → ℝ} (hf0 : ∀ x, 0 ≤ f x) (hfL : ∀ d x, |f (stp d x) - f x| ≤ Λ)
    (hD : ∀ v : Torus3D H.L → ℝ, ∑ x, v x ^ 2 ≤ c3 * (∑ x ∈ st.activeSet, v x ^ 2 + R ^ 2 * gradF stp v)) :
    Jump (fun i : {i // i ∈ st.activeSet} => st.siteP i.1 ^ 2) (hold st.activeF (fun i => st.siteP i.1) ε)
      (fun x y => min 1 (|f y.1 - f x.1| ^ 2 / R ^ 2))
      (2 * ((P.C_r / P.c_A) ^ 2 + 1) * P.C_broad *
          (2 + 48 * P.c_broad⁻¹ + 384 * P.c_broad⁻¹ * (3 * Λ ^ 2 * (c3 * ((P.c_r / P.C_A)⁻¹ ^ 2 + 1)))) +
        256 * P.c_broad⁻¹ * (3 * Λ ^ 2 * (c3 * ((P.c_r / P.C_A)⁻¹ ^ 2 + 1)))) α := by
  have hAp : ∀ i ∈ st.activeSet, 0 < ‖st.siteA i‖ := fun i hi => hcA.trans_le (hleg.A_bounds i hi).1
  have hCA : 0 < P.C_A := by
    obtain ⟨i, hi⟩ := hA
    exact (hAp i hi).trans_le (hleg.A_bounds i hi).2.1
  have hlo : ∀ i : {i // i ∈ st.activeSet}, P.c_r / P.C_A ≤ st.siteP i.1 := fun i =>
    div_le_div₀ (hcr.le.trans (hleg.r_bounds i.1 i.2).1) (hleg.r_bounds i.1 i.2).1 (hAp i.1 i.2) (hleg.A_bounds i.1 i.2).2.1
  have hup : ∀ i : {i // i ∈ st.activeSet}, st.siteP i.1 ≤ P.C_r / P.c_A := fun i =>
    div_le_div₀ ((hcr.le.trans (hleg.r_bounds i.1 i.2).1).trans (hleg.r_bounds i.1 i.2).2.1) (hleg.r_bounds i.1 i.2).2.1 hcA
      (hleg.A_bounds i.1 i.2).1
  exact jump_of_dual hA (fun _ _ => norm_nonneg _) (GapAJoin.activeF_symm hL st hleg.inv_left)
    (fun i => (div_pos hcr hCA).trans_le (hlo i)) hε hε1 hrow (div_pos hcr hCA) hlo hup ht hcb hCb
    (fun z hz => hleg.form_broad z hz) hα0 hα hR hRb hc3 hf0 hfL hD

end

end Anderson3D.Msd
