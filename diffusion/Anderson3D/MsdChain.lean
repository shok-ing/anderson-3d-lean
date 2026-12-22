import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Data.Matrix.Mul
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic

/-!
# Spatial moments of a reversible chain at a geometric time

A finite reversible Markov kernel `P` with weights `μ`, a real function `f`, a length `len ≥ |f x - f y|`, a killing
rate `α` and a scale `R`. The hypothesis `Jump`: the rate of jumps, truncated at `R`, is bounded as a quadratic form
by the Dirichlet form plus `α`.

`chain_moment_split`: the `p`-th moment of `f(Y_n) - f(Y_0)`, summed with weights `α (1-α)^n`, is at most
`(Cp)^(Cp) (R^p + (m+1)^(p+1) α⁻¹ · (one-step moment))`, where `m` is the number of dyadic classes of long jumps.

The proof uses exponential weights on short jumps and counts of long jumps. Both are weights `w` on the edges for which
the weighted kernel still satisfies the energy bound `form_le`. Only partial sums of nonnegative matrices occur.
-/

namespace Anderson3D.Msd

open Finset Matrix
open scoped BigOperators

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Reversible Markov kernel with weights `μ`. -/
structure RevChain (μ : V → ℝ) (P : Matrix V V ℝ) : Prop where
  mu0 : ∀ x, 0 ≤ μ x
  nn : ∀ x y, 0 ≤ P x y
  rev : ∀ x y, μ x * P x y = μ y * P y x
  row : ∀ x, ∑ y, P x y = 1

/-- Dirichlet form. -/
def dirF (μ : V → ℝ) (P : Matrix V V ℝ) (u : V → ℝ) : ℝ := (1 / 2) * ∑ x, ∑ y, μ x * P x y * (u x - u y) ^ 2

/-- Mass. -/
def massF (μ : V → ℝ) (u : V → ℝ) : ℝ := ∑ x, μ x * u x ^ 2

/-- Weighted kernel. -/
def wt (P w : Matrix V V ℝ) : Matrix V V ℝ := fun x y => P x y * w x y

variable {μ : V → ℝ} {P : Matrix V V ℝ} {α K κ : ℝ} {a w : Matrix V V ℝ}

omit [DecidableEq V] in
lemma RevChain.swap (h : RevChain μ P) (g : V → V → ℝ) :
    ∑ x, ∑ y, μ x * P x y * g x y = ∑ x, ∑ y, μ x * P x y * g y x := by
  rw [sum_comm]
  exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by rw [h.rev y x]

omit [DecidableEq V] in
lemma RevChain.sum_sq (h : RevChain μ P) (u : V → ℝ) : ∑ x, ∑ y, μ x * P x y * u x ^ 2 = massF μ u := by
  refine sum_congr rfl fun x _ => ?_
  rw [show (∑ y, μ x * P x y * u x ^ 2) = μ x * u x ^ 2 * ∑ y, P x y by
    rw [mul_sum]; exact sum_congr rfl fun y _ => by ring, h.row, mul_one]

omit [DecidableEq V] in
lemma RevChain.dir_eq (h : RevChain μ P) (u : V → ℝ) :
    dirF μ P u = massF μ u - ∑ x, ∑ y, μ x * P x y * (u x * u y) := by
  have h1 := h.sum_sq u
  have h2 := h.swap fun x _ => u x ^ 2
  have h3 : ∑ x, ∑ y, μ x * P x y * (u x - u y) ^ 2 = ∑ x, ∑ y, μ x * P x y * u x ^ 2 +
      ∑ x, ∑ y, μ x * P x y * u y ^ 2 - 2 * ∑ x, ∑ y, μ x * P x y * (u x * u y) := by
    simp only [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
    exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by ring
  rw [dirF, h3, ← h2, h1]; ring

omit [DecidableEq V] in
lemma massF_nonneg (h : RevChain μ P) (u : V → ℝ) : 0 ≤ massF μ u :=
  sum_nonneg fun x _ => mul_nonneg (h.mu0 x) (sq_nonneg _)

omit [DecidableEq V] in
lemma dirF_nonneg (h : RevChain μ P) (u : V → ℝ) : 0 ≤ dirF μ P u :=
  mul_nonneg (by norm_num) (sum_nonneg fun x _ => sum_nonneg fun y _ =>
    mul_nonneg (mul_nonneg (h.mu0 x) (h.nn x y)) (sq_nonneg _))

/-- Form bound for the truncated jump rate `a`. -/
def Jump (μ : V → ℝ) (P a : Matrix V V ℝ) (K α : ℝ) : Prop :=
  ∀ u : V → ℝ, ∑ x, ∑ y, μ x * P x y * (a x y * u x ^ 2) ≤ K * (dirF μ P u + α * massF μ u)

/-- An admissible edge weight. -/
structure Adm (a w : Matrix V V ℝ) (κ : ℝ) : Prop where
  nn : ∀ x y, 0 ≤ w x y
  sm : ∀ x y, |(w x y + w y x) / 2 - 1| ≤ κ * a x y

omit [DecidableEq V] in
/-- **Energy bound for the weighted kernel.** -/
theorem form_le (h : RevChain μ P) (ha : ∀ x y, a x y = a y x) (hJ : Jump μ P a K α) (hw : Adm a w κ)
    (hκ : 0 ≤ κ) (hK : κ * K ≤ 1 / 4) (hα0 : 0 ≤ α) (hα : α ≤ 1 / 2) (u : V → ℝ) :
    3 / 8 * (dirF μ P u + α * massF μ u) ≤
      massF μ u - (1 - α) * ∑ x, ∑ y, μ x * P x y * w x y * (u x * u y) := by
  have hD := dirF_nonneg h u
  have hM := massF_nonneg h u
  have e1 : ∑ x, ∑ y, μ x * P x y * w x y * (u x * u y) =
      ∑ x, ∑ y, μ x * P x y * ((w x y + w y x) / 2 * (u x * u y)) := by
    have := h.swap fun x y => w x y * (u x * u y)
    have e : ∑ x, ∑ y, μ x * P x y * ((w x y + w y x) / 2 * (u x * u y)) =
        (1 / 2) * (∑ x, ∑ y, μ x * P x y * (w x y * (u x * u y)) +
          ∑ x, ∑ y, μ x * P x y * (w y x * (u y * u x))) := by
      simp only [mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by ring
    rw [e, ← this]
    simp only [← mul_assoc]; ring
  have e2 : ∑ x, ∑ y, μ x * P x y * ((w x y + w y x) / 2 * (u x * u y)) ≤
      ∑ x, ∑ y, μ x * P x y * (u x * u y) + κ * ∑ x, ∑ y, μ x * P x y * (a x y * u x ^ 2) := by
    have s := h.swap fun x y => a x y * u x ^ 2
    have e3 : κ * ∑ x, ∑ y, μ x * P x y * (a x y * u x ^ 2) =
        ∑ x, ∑ y, μ x * P x y * (κ * a x y * ((u x ^ 2 + u y ^ 2) / 2)) := by
      have : ∑ x, ∑ y, μ x * P x y * (a x y * u x ^ 2) = (1 / 2) * (∑ x, ∑ y, μ x * P x y * (a x y * u x ^ 2) +
          ∑ x, ∑ y, μ x * P x y * (a y x * u y ^ 2)) := by rw [← s]; ring
      rw [this]
      simp only [mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by rw [ha y x]; ring
    rw [e3]
    simp only [← sum_add_distrib]
    refine sum_le_sum fun x _ => sum_le_sum fun y _ => ?_
    rw [← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (h.mu0 x) (h.nn x y))
    have h1 := hw.sm x y
    have h2 : |u x * u y| ≤ (u x ^ 2 + u y ^ 2) / 2 := by
      rw [abs_mul]; nlinarith [sq_nonneg (|u x| - |u y|), sq_abs (u x), sq_abs (u y)]
    have h3 : ((w x y + w y x) / 2 - 1) * (u x * u y) ≤ κ * a x y * ((u x ^ 2 + u y ^ 2) / 2) := by
      refine (le_abs_self _).trans ?_
      rw [abs_mul]
      exact mul_le_mul h1 h2 (abs_nonneg _) ((abs_nonneg _).trans h1)
    linarith
  have e4 := h.dir_eq u
  have e5 : κ * ∑ x, ∑ y, μ x * P x y * (a x y * u x ^ 2) ≤ 1 / 4 * (dirF μ P u + α * massF μ u) := by
    refine (mul_le_mul_of_nonneg_left (hJ u) hκ).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hK (by positivity)
  rw [e1]
  have e6 : ∑ x, ∑ y, μ x * P x y * ((w x y + w y x) / 2 * (u x * u y)) ≤
      massF μ u - 3 / 4 * dirF μ P u + 1 / 4 * (α * massF μ u) := by linarith
  have e7 := mul_le_mul_of_nonneg_left e6 (by linarith : (0 : ℝ) ≤ 1 - α)
  have e8 : 0 ≤ α * massF μ u := by positivity
  have e9 : 0 ≤ (1 / 2 - α) * dirF μ P u := mul_nonneg (by linarith) hD
  have e10 : 0 ≤ α * (α * massF μ u) := by positivity
  nlinarith

/-! ### Partial sums -/

/-- `∑_{n<N} β^n Q^n g`. -/
def psum (Q : Matrix V V ℝ) (β : ℝ) (g : V → ℝ) (N : ℕ) : V → ℝ := ∑ n ∈ range N, β ^ n • (Q ^ n *ᵥ g)

lemma pow_nonneg' {Q : Matrix V V ℝ} (hQ : ∀ x y, 0 ≤ Q x y) (n : ℕ) : ∀ x y, 0 ≤ (Q ^ n) x y := by
  induction n with
  | zero => intro x y; rw [pow_zero, Matrix.one_apply]; split_ifs <;> norm_num
  | succ n ih => intro x y; rw [pow_succ, Matrix.mul_apply]; exact sum_nonneg fun z _ => mul_nonneg (ih x z) (hQ z y)

omit [DecidableEq V] in
lemma mulVec_nonneg' {Q : Matrix V V ℝ} (hQ : ∀ x y, 0 ≤ Q x y) {g : V → ℝ} (hg : ∀ x, 0 ≤ g x) (x : V) :
    0 ≤ (Q *ᵥ g) x := sum_nonneg fun y _ => mul_nonneg (hQ x y) (hg y)

lemma psum_nonneg {Q : Matrix V V ℝ} (hQ : ∀ x y, 0 ≤ Q x y) {β : ℝ} (hβ : 0 ≤ β) {g : V → ℝ} (hg : ∀ x, 0 ≤ g x)
    (N : ℕ) (x : V) : 0 ≤ psum Q β g N x := by
  rw [psum, Finset.sum_apply]
  exact sum_nonneg fun n _ => mul_nonneg (pow_nonneg hβ n) (mulVec_nonneg' (pow_nonneg' hQ n) hg x)

lemma psum_eq (Q : Matrix V V ℝ) (β : ℝ) (g : V → ℝ) (N : ℕ) :
    psum Q β g N - β • (Q *ᵥ psum Q β g N) = g - β ^ N • (Q ^ N *ᵥ g) := by
  induction N with
  | zero => simp [psum]
  | succ N ih =>
    have e : psum Q β g (N + 1) = psum Q β g N + β ^ N • (Q ^ N *ᵥ g) := by rw [psum, sum_range_succ, ← psum]
    rw [e, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_mulVec, ← pow_succ', smul_add, smul_smul, ← pow_succ']
    calc _ = (psum Q β g N - β • (Q *ᵥ psum Q β g N)) + β ^ N • (Q ^ N *ᵥ g) - β ^ (N + 1) • (Q ^ (N + 1) *ᵥ g) := by
          abel
      _ = _ := by rw [ih]; abel

lemma psum_energy (h : RevChain μ P) (hw : ∀ x y, 0 ≤ w x y) {β : ℝ} (hβ : 0 ≤ β) {g : V → ℝ} (hg : ∀ x, 0 ≤ g x)
    (N : ℕ) : massF μ (psum (wt P w) β g N) -
      β * ∑ x, ∑ y, μ x * P x y * w x y * (psum (wt P w) β g N x * psum (wt P w) β g N y) ≤
        ∑ x, μ x * (psum (wt P w) β g N x * g x) := by
  set u := psum (wt P w) β g N with hu
  have hQ : ∀ x y, 0 ≤ wt P w x y := fun x y => mul_nonneg (h.nn x y) (hw x y)
  have hu0 : ∀ x, 0 ≤ u x := psum_nonneg hQ hβ hg N
  have e : massF μ u - β * ∑ x, ∑ y, μ x * P x y * w x y * (u x * u y) =
      ∑ x, μ x * (u x * (u - β • (wt P w *ᵥ u)) x) := by
    rw [massF, mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun x _ => ?_
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, wt, mul_sub, mul_sum]
    congr 1
    · ring
    · exact sum_congr rfl fun y _ => by ring
  rw [e]
  refine sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (hu0 x)) (h.mu0 x)
  rw [hu, psum_eq]
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  have := mul_nonneg (pow_nonneg hβ N) (mulVec_nonneg' (pow_nonneg' hQ N) hg x)
  linarith

/-- Total mass at a geometric time of the weighted chain. -/
theorem total_le (h : RevChain μ P) (ha : ∀ x y, a x y = a y x) (hJ : Jump μ P a K α) (hw : Adm a w κ)
    (hκ : 0 ≤ κ) (hK : κ * K ≤ 1 / 4) (hα0 : 0 < α) (hα : α ≤ 1 / 2) (N : ℕ) :
    α * ∑ x, μ x * psum (wt P w) (1 - α) 1 N x ≤ 8 / 3 * ∑ x, μ x := by
  set u := psum (wt P w) (1 - α) 1 N
  have h1 := form_le h ha hJ hw hκ hK hα0.le hα u
  have h2 := psum_energy h hw.nn (by linarith : (0 : ℝ) ≤ 1 - α) (g := 1) (fun _ => zero_le_one) N
  simp only [Pi.one_apply, mul_one] at h2
  have hD := dirF_nonneg h u
  have hcs : (∑ x, μ x * u x) ^ 2 ≤ (∑ x, μ x) * massF μ u := by
    have := sum_sq_le_sum_mul_sum_of_sq_le_mul univ (r := fun x => μ x * u x) (f := μ) (g := fun x => μ x * u x ^ 2)
      (fun x _ => h.mu0 x) (fun x _ => mul_nonneg (h.mu0 x) (sq_nonneg _)) (fun x _ => le_of_eq (by ring))
    exact this
  set s := ∑ x, μ x * u x
  set Z := ∑ x, μ x
  have hZ : 0 ≤ Z := sum_nonneg fun x _ => h.mu0 x
  have h3 : 3 / 8 * (α * massF μ u) ≤ s := by
    have := h1.trans h2; nlinarith
  have hs : 0 ≤ s := le_trans (by have := massF_nonneg h u; positivity) h3
  rcases hs.eq_or_lt with h0 | h0
  · rw [← h0, mul_zero]; positivity
  · have h4 : 3 / 8 * α * s ^ 2 ≤ Z * s := by nlinarith [mul_le_mul_of_nonneg_left hcs (by positivity : 0 ≤ 3 / 8 * α)]
    have h5 : 3 / 8 * α * s ≤ Z := by
      by_contra hc
      push Not at hc
      nlinarith
    linarith

/-- Returns to a set of edges. -/
theorem return_le (h : RevChain μ P) (ha : ∀ x y, a x y = a y x) (hJ : Jump μ P a K α) (hw : Adm a w κ)
    (hκ : 0 ≤ κ) (hK : κ * K ≤ 1 / 4) (hK0 : 0 ≤ K) (hα0 : 0 < α) (hα : α ≤ 1 / 2) {v : V → ℝ}
    (hv0 : ∀ x, 0 ≤ v x) (hv : ∀ x, v x ≤ ∑ y, P x y * a x y) (N : ℕ) :
    ∑ x, μ x * (v x * psum (wt P w) (1 - α) v N x) ≤ 8 / 3 * K * ∑ x, μ x * v x := by
  set u := psum (wt P w) (1 - α) v N
  have h1 := form_le h ha hJ hw hκ hK hα0.le hα u
  have h2 := psum_energy h hw.nn (by linarith : (0 : ℝ) ≤ 1 - α) (g := v) hv0 N
  have hcs : (∑ x, μ x * (v x * u x)) ^ 2 ≤ (∑ x, μ x * v x) * ∑ x, μ x * (v x * u x ^ 2) :=
    sum_sq_le_sum_mul_sum_of_sq_le_mul univ (fun x _ => mul_nonneg (h.mu0 x) (hv0 x))
      (fun x _ => mul_nonneg (h.mu0 x) (mul_nonneg (hv0 x) (sq_nonneg _))) (fun x _ => le_of_eq (by ring))
  have h3 : ∑ x, μ x * (v x * u x ^ 2) ≤ K * (dirF μ P u + α * massF μ u) := by
    refine le_trans (sum_le_sum fun x _ => ?_) (hJ u)
    calc μ x * (v x * u x ^ 2) ≤ μ x * ((∑ y, P x y * a x y) * u x ^ 2) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hv x) (sq_nonneg _)) (h.mu0 x)
      _ = _ := by rw [sum_mul, mul_sum]; exact sum_congr rfl fun y _ => by ring
  have h2' : ∑ x, μ x * (u x * v x) = ∑ x, μ x * (v x * u x) := sum_congr rfl fun x _ => by ring
  rw [h2'] at h2
  set s := ∑ x, μ x * (v x * u x)
  set Z := ∑ x, μ x * v x
  have hZ : 0 ≤ Z := sum_nonneg fun x _ => mul_nonneg (h.mu0 x) (hv0 x)
  have h4 : ∑ x, μ x * (v x * u x ^ 2) ≤ 8 / 3 * K * s := by
    have := h1.trans h2
    nlinarith [mul_le_mul_of_nonneg_left this hK0]
  have h5 : s ^ 2 ≤ Z * (8 / 3 * K * s) := hcs.trans (mul_le_mul_of_nonneg_left h4 hZ)
  by_contra hc
  push Not at hc
  have hs : 0 < s := lt_of_le_of_lt (by positivity) hc
  nlinarith

/-! ### Counting long jumps -/

lemma pow_one (h : RevChain μ P) (n : ℕ) : P ^ n *ᵥ (1 : V → ℝ) = 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ← Matrix.mulVec_mulVec]
    have : P *ᵥ (1 : V → ℝ) = 1 := by
      funext x; simp only [Matrix.mulVec, dotProduct, Pi.one_apply, mul_one]; exact h.row x
    rw [this, ih]

omit [DecidableEq V] in
lemma stat (h : RevChain μ P) (g : V → ℝ) : ∑ x, μ x * (P *ᵥ g) x = ∑ x, μ x * g x := by
  simp only [Matrix.mulVec, dotProduct, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  calc _ = ∑ x, μ y * P y x * g y := sum_congr rfl fun x _ => by rw [← h.rev x y]; ring
    _ = _ := by rw [← sum_mul, ← mul_sum, h.row, mul_one]

lemma disc {β : ℝ} (hβ : 0 ≤ β) (hβ1 : β ≤ 1) {x y : ℕ → ℝ} (h0 : x 0 = 0) (hx : ∀ n, 0 ≤ x n) (hy : ∀ n, 0 ≤ y n)
    (hs : ∀ n, x (n + 1) = x n + y n) (N : ℕ) :
    (1 - β) * ∑ n ∈ range N, β ^ n * x n ≤ ∑ n ∈ range N, β ^ n * y n := by
  have hB : ∀ N, 0 ≤ ∑ n ∈ range N, β ^ n * y n := fun N => sum_nonneg fun n _ => mul_nonneg (pow_nonneg hβ n) (hy n)
  have hA : ∀ N, 0 ≤ ∑ n ∈ range N, β ^ n * x n := fun N => sum_nonneg fun n _ => mul_nonneg (pow_nonneg hβ n) (hx n)
  cases N with
  | zero => simp
  | succ N =>
    have e : ∑ n ∈ range (N + 1), β ^ n * x n = β * ∑ n ∈ range N, β ^ n * x n + β * ∑ n ∈ range N, β ^ n * y n := by
      rw [sum_range_succ', h0, mul_zero, add_zero, mul_sum, mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun n _ => by rw [hs, pow_succ]; ring
    have m1 : ∑ n ∈ range N, β ^ n * x n ≤ ∑ n ∈ range (N + 1), β ^ n * x n := by
      rw [sum_range_succ]; linarith [mul_nonneg (pow_nonneg hβ N) (hx N)]
    have m2 : ∑ n ∈ range N, β ^ n * y n ≤ ∑ n ∈ range (N + 1), β ^ n * y n := by
      rw [sum_range_succ]; linarith [mul_nonneg (pow_nonneg hβ N) (hy N)]
    have m3 := mul_le_mul_of_nonneg_left m1 hβ
    have m4 := mul_le_of_le_one_left (hB N) hβ1
    linarith

/-- **Exponential moment of the number of jumps in a set of edges**, minus one, at a geometric time. -/
theorem count_le (h : RevChain μ P) (ha : ∀ x y, a x y = a y x) (hJ : Jump μ P a K α) {χ : Matrix V V ℝ}
    (hχ0 : ∀ x y, 0 ≤ χ x y) (hχs : ∀ x y, χ x y = χ y x) (hχa : ∀ x y, χ x y ≤ a x y)
    (hκ : 0 ≤ κ) (hK : κ * K ≤ 1 / 4) (hK0 : 0 ≤ K) (hα0 : 0 < α) (hα : α ≤ 1 / 2) (N : ℕ) :
    α ^ 2 * ∑ n ∈ range N, (1 - α) ^ n *
        (∑ x, μ x * ((wt P fun x y => 1 + κ * χ x y) ^ n *ᵥ (1 : V → ℝ)) x - ∑ x, μ x) ≤
      5 / 3 * κ * ∑ x, ∑ y, μ x * P x y * χ x y := by
  set w : Matrix V V ℝ := fun x y => 1 + κ * χ x y with hw
  set Q := wt P w with hQ
  set v : V → ℝ := fun x => ∑ y, P x y * χ x y with hv
  have hβ : 0 ≤ 1 - α := by linarith
  have hv0 : ∀ x, 0 ≤ v x := fun x => sum_nonneg fun y _ => mul_nonneg (h.nn x y) (hχ0 x y)
  have hva : ∀ x, v x ≤ ∑ y, P x y * a x y := fun x =>
    sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hχa x y) (h.nn x y)
  have hadm : Adm a w κ := by
    refine ⟨fun x y => add_nonneg zero_le_one (mul_nonneg hκ (hχ0 x y)), fun x y => ?_⟩
    have e : (w x y + w y x) / 2 - 1 = κ * χ x y := by simp only [hw]; rw [hχs y x]; ring
    rw [e, abs_of_nonneg (mul_nonneg hκ (hχ0 x y))]
    exact mul_le_mul_of_nonneg_left (hχa x y) hκ
  have hQ0 : ∀ x y, 0 ≤ Q x y := fun x y => mul_nonneg (h.nn x y) (hadm.nn x y)
  have hQg : ∀ g : V → ℝ, ∑ x, μ x * (Q *ᵥ g) x = ∑ x, μ x * g x + κ * ∑ x, μ x * (v x * g x) := by
    intro g
    have e1 : ∀ x, (Q *ᵥ g) x = (P *ᵥ g) x + κ * ∑ y, P x y * χ x y * g y := fun x => by
      simp only [Matrix.mulVec, dotProduct, hQ, wt, hw, mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun y _ => by ring
    simp only [e1, mul_add, sum_add_distrib]
    rw [stat h g]
    congr 1
    have e2 := h.swap fun x y => χ x y * g y
    calc _ = κ * ∑ x, ∑ y, μ x * P x y * (χ x y * g y) := by
          simp only [mul_sum]; exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by ring
      _ = κ * ∑ x, ∑ y, μ x * P x y * (χ y x * g x) := by rw [e2]
      _ = _ := by
          congr 1; refine sum_congr rfl fun x _ => ?_
          simp only [hv, sum_mul, mul_sum]
          exact sum_congr rfl fun y _ => by rw [hχs y x]; ring
  have hQ1 : Q *ᵥ (1 : V → ℝ) = 1 + κ • v := by
    funext x
    calc (Q *ᵥ (1 : V → ℝ)) x = ∑ y, (P x y + κ * (P x y * χ x y)) := by
          simp only [Matrix.mulVec, dotProduct, hQ, wt, hw, Pi.one_apply, mul_one]
          exact sum_congr rfl fun y _ => by ring
      _ = _ := by rw [sum_add_distrib, h.row, ← mul_sum]; rfl
  set q : ℕ → ℝ := fun n => ∑ x, μ x * (v x * (Q ^ n *ᵥ (1 : V → ℝ)) x) with hq
  set r : ℕ → ℝ := fun n => ∑ x, μ x * (v x * (Q ^ n *ᵥ v) x) with hr
  have hr0 : ∀ n, 0 ≤ r n := fun n => sum_nonneg fun x _ => mul_nonneg (h.mu0 x)
    (mul_nonneg (hv0 x) (mulVec_nonneg' (pow_nonneg' hQ0 n) hv0 x))
  have hq0 : ∀ n, 0 ≤ q n := fun n => sum_nonneg fun x _ => mul_nonneg (h.mu0 x)
    (mul_nonneg (hv0 x) (mulVec_nonneg' (pow_nonneg' hQ0 n) (fun _ => zero_le_one) x))
  have hqs : ∀ n, q (n + 1) = q n + κ * r n := fun n => by
    simp only [hq, hr, pow_succ, ← Matrix.mulVec_mulVec, hQ1, Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun x _ => by ring
  have hZ : q 0 = ∑ x, μ x * v x := by simp [hq]
  set Z := ∑ x, μ x * v x with hZd
  have hZ0 : 0 ≤ Z := sum_nonneg fun x _ => mul_nonneg (h.mu0 x) (hv0 x)
  have hqm : ∀ n, Z ≤ q n := fun n => by
    induction n with
    | zero => exact hZ.ge
    | succ n ih => rw [hqs]; linarith [mul_nonneg hκ (hr0 n)]
  -- first summation
  have d1 := disc hβ (by linarith) (x := fun n => q n - Z) (y := fun n => κ * r n) (by simp [hZ])
    (fun n => sub_nonneg.2 (hqm n)) (fun n => mul_nonneg hκ (hr0 n)) (fun n => by simp only [hqs]; ring) N
  have g1 : ∀ N, α * ∑ n ∈ range N, (1 - α) ^ n ≤ 1 := fun N => by
    have := disc hβ (by linarith) (x := fun n => 1 - (1 - α) ^ n) (y := fun n => α * (1 - α) ^ n) (by simp)
      (fun n => sub_nonneg.2 (pow_le_one₀ hβ (by linarith))) (fun n => mul_nonneg hα0.le (pow_nonneg hβ n))
      (fun n => by simp only [pow_succ]; ring) N
    have e := mul_neg_geom_sum (1 - α) N
    rw [sub_sub_cancel] at e
    rw [e]; linarith [pow_nonneg hβ N]
  have ret := return_le h ha hJ hadm hκ hK hK0 hα0 hα hv0 hva N
  have eret : ∑ x, μ x * (v x * psum Q (1 - α) v N x) = ∑ n ∈ range N, (1 - α) ^ n * r n := by
    simp only [psum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_sum, hr]
    rw [sum_comm]
    exact sum_congr rfl fun n _ => sum_congr rfl fun x _ => by ring
  rw [eret] at ret
  have s1 : α * ∑ n ∈ range N, (1 - α) ^ n * q n ≤ 5 / 3 * Z := by
    have e : ∑ n ∈ range N, (1 - α) ^ n * q n = ∑ n ∈ range N, (1 - α) ^ n * (q n - Z) +
        Z * ∑ n ∈ range N, (1 - α) ^ n := by
      rw [mul_sum, ← sum_add_distrib]; exact sum_congr rfl fun n _ => by ring
    have e2 : ∑ n ∈ range N, (1 - α) ^ n * (κ * r n) = κ * ∑ n ∈ range N, (1 - α) ^ n * r n := by
      rw [mul_sum]; exact sum_congr rfl fun n _ => by ring
    rw [sub_sub_cancel, e2] at d1
    have b1 := mul_le_mul_of_nonneg_left ret hκ
    have b2 := mul_le_mul_of_nonneg_right hK hZ0
    have b3 := mul_le_mul_of_nonneg_left (g1 N) hZ0
    rw [e, mul_add]
    nlinarith
  -- second summation
  have d2 := disc hβ (by linarith) (x := fun n => ∑ x, μ x * (Q ^ n *ᵥ (1 : V → ℝ)) x - ∑ x, μ x)
    (y := fun n => κ * q n) (by simp) (fun n => ?_) (fun n => mul_nonneg hκ (hq0 n)) (fun n => ?_) N
  · rw [sub_sub_cancel] at d2
    have e2 : ∑ n ∈ range N, (1 - α) ^ n * (κ * q n) = κ * ∑ n ∈ range N, (1 - α) ^ n * q n := by
      rw [mul_sum]; exact sum_congr rfl fun n _ => by ring
    rw [e2] at d2
    have e3 : ∑ x, ∑ y, μ x * P x y * χ x y = Z := by
      simp only [hZd, hv, mul_sum]
      exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by ring
    rw [e3, pow_two, mul_assoc]
    have b1 := mul_le_mul_of_nonneg_left d2 hα0.le
    have b2 := mul_le_mul_of_nonneg_left s1 hκ
    linarith
  · induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', ← Matrix.mulVec_mulVec, hQg]
      linarith [mul_nonneg hκ (hq0 n)]
  · simp only [pow_succ', ← Matrix.mulVec_mulVec, hQg]; ring

/-! ### Sums over paths -/

/-- Product over the edges of a path. -/
def pprod (A : Matrix V V ℝ) {n : ℕ} (γ : Fin (n + 1) → V) : ℝ := ∏ i : Fin n, A (γ i.castSucc) (γ i.succ)

lemma path_sum (A : Matrix V V ℝ) (n : ℕ) : ∀ g : V → V → ℝ,
    ∑ γ : Fin (n + 1) → V, g (γ 0) (γ (Fin.last n)) * pprod A γ = ∑ x, ∑ y, g x y * (A ^ n) x y := by
  induction n with
  | zero =>
    intro g
    simp only [pprod, univ_eq_empty, prod_empty, mul_one, pow_zero, Matrix.one_apply, mul_ite, mul_zero, sum_ite_eq,
      mem_univ, ite_true]
    exact Fintype.sum_equiv (Equiv.funUnique (Fin 1) V) _ _ fun γ => rfl
  | succ n ih =>
    intro g
    rw [← (Fin.consEquiv fun _ => V).sum_comp, Fintype.sum_prod_type]
    have e : ∀ (x : V) (γ : Fin (n + 1) → V), g ((Fin.consEquiv fun _ => V) (x, γ) 0)
        ((Fin.consEquiv fun _ => V) (x, γ) (Fin.last (n + 1))) * pprod A ((Fin.consEquiv fun _ => V) (x, γ)) =
          g x (γ (Fin.last n)) * A x (γ 0) * pprod A γ := by
      intro x γ
      have h1 : (Fin.consEquiv fun _ => V) (x, γ) = Fin.cons x γ := rfl
      rw [h1, pprod, Fin.prod_univ_succ, ← Fin.succ_last]
      simp only [Fin.cons_zero, Fin.cons_succ, Fin.castSucc_zero, Fin.castSucc_succ, pprod]
      ring
    simp only [e]
    rw [sum_comm]
    have e2 := ih fun z y => ∑ x, g x y * A x z
    calc _ = ∑ γ : Fin (n + 1) → V, (∑ x, g x (γ (Fin.last n)) * A x (γ 0)) * pprod A γ :=
          sum_congr rfl fun γ _ => by rw [sum_mul]
      _ = _ := e2
      _ = _ := by
          simp only [pow_succ', Matrix.mul_apply, mul_sum, sum_mul]
          rw [sum_comm, sum_congr rfl fun y _ => sum_comm, sum_comm]
          exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => sum_congr rfl fun z _ => by ring

/-- Expectation over paths of length `n`. -/
def pexp (μ : V → ℝ) (P : Matrix V V ℝ) (n : ℕ) (F : (Fin (n + 1) → V) → ℝ) : ℝ := ∑ γ, μ (γ 0) * pprod P γ * F γ

omit [DecidableEq V] in
lemma pexp_mono (h : RevChain μ P) {n : ℕ} {F G : (Fin (n + 1) → V) → ℝ} (hFG : ∀ γ, F γ ≤ G γ) :
    pexp μ P n F ≤ pexp μ P n G :=
  sum_le_sum fun γ _ => mul_le_mul_of_nonneg_left (hFG γ)
    (mul_nonneg (h.mu0 _) (prod_nonneg fun _ _ => h.nn _ _))

lemma pexp_ends (n : ℕ) (g : V → V → ℝ) :
    pexp μ P n (fun γ => g (γ 0) (γ (Fin.last n))) = ∑ x, ∑ y, μ x * (P ^ n) x y * g x y := by
  have := path_sum P n fun x y => μ x * g x y
  rw [pexp]
  calc _ = ∑ γ : Fin (n + 1) → V, μ (γ 0) * g (γ 0) (γ (Fin.last n)) * pprod P γ := sum_congr rfl fun γ _ => by ring
    _ = _ := this
    _ = _ := sum_congr rfl fun x _ => sum_congr rfl fun y _ => by ring

lemma pexp_wt (n : ℕ) (w : Matrix V V ℝ) :
    pexp μ P n (fun γ => pprod w γ) = ∑ x, μ x * ((wt P w) ^ n *ᵥ (1 : V → ℝ)) x := by
  have := path_sum (wt P w) n fun x _ => μ x
  rw [pexp]
  calc _ = ∑ γ : Fin (n + 1) → V, μ (γ 0) * pprod (wt P w) γ := sum_congr rfl fun γ _ => by
        simp only [pprod, wt, prod_mul_distrib]; ring
    _ = _ := this
    _ = _ := sum_congr rfl fun x _ => by simp [Matrix.mulVec, dotProduct, mul_sum]

omit [DecidableEq V] in
lemma pexp_add (n : ℕ) (F G : (Fin (n + 1) → V) → ℝ) :
    pexp μ P n (fun γ => F γ + G γ) = pexp μ P n F + pexp μ P n G := by
  simp only [pexp, mul_add, sum_add_distrib]

omit [DecidableEq V] in
lemma pexp_mul (n : ℕ) (c : ℝ) (F : (Fin (n + 1) → V) → ℝ) :
    pexp μ P n (fun γ => c * F γ) = c * pexp μ P n F := by
  simp only [pexp, mul_sum]; exact sum_congr rfl fun γ _ => by ring

omit [DecidableEq V] in
lemma pexp_sum {ι : Type*} (s : Finset ι) (n : ℕ) (F : ι → (Fin (n + 1) → V) → ℝ) :
    pexp μ P n (fun γ => ∑ i ∈ s, F i γ) = ∑ i ∈ s, pexp μ P n (F i) := by
  simp only [pexp, mul_sum]; exact sum_comm

lemma pexp_const (h : RevChain μ P) (n : ℕ) (c : ℝ) : pexp μ P n (fun _ => c) = c * ∑ x, μ x := by
  rw [pexp_ends n fun _ _ => c, mul_sum]
  refine sum_congr rfl fun x _ => ?_
  have h1 := congrFun (pow_one h n) x
  simp only [Matrix.mulVec, dotProduct, Pi.one_apply, mul_one] at h1
  rw [← sum_mul, ← mul_sum, h1]; ring

lemma tele {n : ℕ} (g : Fin (n + 1) → ℝ) : ∑ i : Fin n, (g i.succ - g i.castSucc) = g (Fin.last n) - g 0 := by
  have h1 := Fin.sum_univ_succ g
  have h2 := Fin.sum_univ_castSucc g
  rw [sum_sub_distrib]; linarith

/-! ### The moment bound -/

/-- Increment on short edges. -/
def shortInc (f : V → ℝ) (len : V → V → ℝ) (R : ℝ) (x y : V) : ℝ := if len x y ≤ R then f y - f x else 0

/-- Indicator of the long edges of class `k`. -/
def cls (len : V → V → ℝ) (R : ℝ) (k : ℕ) (x y : V) : ℝ :=
  if 2 ^ k * R < len x y ∧ len x y ≤ 2 ^ (k + 1) * R then 1 else 0

/-- Exponential weight of the short increments. -/
def wS (f : V → ℝ) (len : V → V → ℝ) (R l e : ℝ) : Matrix V V ℝ := fun x y => Real.exp (e * (l * shortInc f len R x y))

/-- Weight of the edges of class `k`. -/
def wC (len : V → V → ℝ) (R κ' : ℝ) (k : ℕ) : Matrix V V ℝ := fun x y => 1 + κ' * cls len R k x y

lemma lin_sum (α A b β : ℝ) (N : ℕ) (X Y S : ℕ → ℝ) :
    α * ∑ n ∈ range N, β ^ n * (A * (b * (X n + Y n) + S n)) =
      A * (b * (α * ∑ n ∈ range N, β ^ n * X n + α * ∑ n ∈ range N, β ^ n * Y n) +
        α * ∑ n ∈ range N, β ^ n * S n) := by
  simp only [mul_sum, mul_add, sum_add_distrib]
  congr 1
  · congr 1 <;> exact sum_congr rfl fun n _ => by ring
  · exact sum_congr rfl fun n _ => by ring

omit [Fintype V] [DecidableEq V] in
lemma cls_nonneg (len : V → V → ℝ) (R : ℝ) (k : ℕ) (x y : V) : 0 ≤ cls len R k x y := by
  unfold cls; split_ifs <;> norm_num

omit [Fintype V] [DecidableEq V] in
lemma len_le_cls {len : V → V → ℝ} {R : ℝ} (hR : 0 < R) {x y : V} (h1 : R < len x y) (m : ℕ) :
    len x y ≤ 2 ^ m * R → len x y ≤ ∑ k ∈ range m, 2 ^ (k + 1) * R * cls len R k x y := by
  induction m with
  | zero => intro h; rw [pow_zero, one_mul] at h; linarith
  | succ m ih =>
    intro h
    have h0 : ∀ m : ℕ, 0 ≤ ∑ k ∈ range m, 2 ^ (k + 1) * R * cls len R k x y := fun m =>
      sum_nonneg fun k _ => mul_nonneg (by positivity) (cls_nonneg _ _ _ _ _)
    rw [sum_range_succ]
    rcases le_or_gt (len x y) (2 ^ m * R) with hc | hc
    · exact (ih hc).trans (le_add_of_nonneg_right (mul_nonneg (by positivity) (cls_nonneg _ _ _ _ _)))
    · rw [cls, ite_eq_left ⟨hc, h⟩, mul_one]; linarith [h0 m]

omit [Fintype V] [DecidableEq V] in
lemma edge_le {f : V → ℝ} {len : V → V → ℝ} (hf : ∀ x y, |f y - f x| ≤ len x y) {R : ℝ} (hR : 0 < R) {m : ℕ}
    (hm : ∀ x y, len x y ≤ 2 ^ m * R) (x y : V) :
    |f y - f x - shortInc f len R x y| ≤ ∑ k ∈ range m, 2 ^ (k + 1) * R * cls len R k x y := by
  unfold shortInc
  split_ifs with h
  · rw [sub_self, abs_zero]
    exact sum_nonneg fun k _ => mul_nonneg (by positivity) (cls_nonneg _ _ _ _ _)
  · rw [sub_zero]
    exact (hf x y).trans (len_le_cls hR (not_le.1 h) m (hm x y))

lemma pow_le_exp_sub_one {x : ℝ} (hx : 0 ≤ x) (q : ℕ) : x ^ (q + 1) ≤ (q + 1).factorial * (Real.exp x - 1) := by
  have h := Real.sum_le_exp_of_nonneg hx (q + 2)
  rw [sum_range_succ, sum_range_succ'] at h
  have h0 : 0 ≤ ∑ k ∈ range q, x ^ (k + 1) / ((k + 1).factorial : ℝ) := sum_nonneg fun k _ => by positivity
  simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one] at h
  have hf : (0 : ℝ) < (q + 1).factorial := by positivity
  have h1 : x ^ (q + 1) / ((q + 1).factorial : ℝ) ≤ Real.exp x - 1 := by linarith
  rwa [div_le_iff₀ hf, mul_comm] at h1

lemma abs_pow_le_exp (x : ℝ) (q : ℕ) :
    |x| ^ (q + 1) ≤ (q + 1).factorial * (Real.exp x + Real.exp (-x)) := by
  refine (pow_le_exp_sub_one (abs_nonneg x) q).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  rcases abs_cases x with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> linarith [Real.exp_pos x, Real.exp_pos (-x)]

/-- **Moments of a reversible chain at a geometric time.** The number `m` of dyadic classes of long jumps stands only at
the one-step moment. In the main term `R ^ (q + 1)` there is no such factor; the application needs this, because there `m` is
of the order of the logarithm of the volume. -/
theorem chain_moment_split (h : RevChain μ P) {f : V → ℝ} {len : V → V → ℝ} (hl0 : ∀ x y, 0 ≤ len x y)
    (hls : ∀ x y, len x y = len y x) (hf : ∀ x y, |f y - f x| ≤ len x y) {R : ℝ} (hR : 0 < R)
    (hJ : Jump μ P (fun x y => min 1 (len x y ^ 2 / R ^ 2)) K α) (hK0 : 0 ≤ K) (hκ : 0 < κ) (hκ1 : κ ≤ 1)
    (hK : κ * K ≤ 1 / 4) (hα0 : 0 < α) (hα : α ≤ 1 / 2) {m : ℕ} (hm : ∀ x y, len x y ≤ 2 ^ m * R) (q N : ℕ) :
    α * ∑ n ∈ range N, (1 - α) ^ n * ∑ x, ∑ y, μ x * (P ^ n) x y * |f y - f x| ^ (q + 1) ≤
      2 ^ q * (q + 1).factorial * (4 / κ) ^ (q + 1) * (16 / 3 * R ^ (q + 1) * ∑ x, μ x +
        (m + 1) ^ (q + 2) * (5 / 3 * α⁻¹ * ∑ x, ∑ y, μ x * P x y * len x y ^ (q + 1))) := by
  set a : Matrix V V ℝ := fun x y => min 1 (len x y ^ 2 / R ^ 2) with ha
  have has : ∀ x y, a x y = a y x := fun x y => by simp only [ha]; rw [hls]
  have ha0 : ∀ x y, 0 ≤ a x y := fun x y => le_min zero_le_one (by positivity)
  set l := κ / R with hl
  have hl0' : 0 < l := div_pos hκ hR
  set Z := ∑ x, μ x with hZ
  have hZ0 : 0 ≤ Z := sum_nonneg fun x _ => h.mu0 x
  have hβ : 0 ≤ 1 - α := by linarith
  -- weights of the short increments
  have hs_anti : ∀ x y, shortInc f len R y x = -shortInc f len R x y := fun x y => by
    unfold shortInc; rw [hls y x]; split_ifs <;> ring
  have hs_len : ∀ x y, (l * shortInc f len R x y) ^ 2 ≤ κ * a x y := fun x y => by
    have hnn := mul_nonneg hκ.le (ha0 x y)
    unfold shortInc
    split_ifs with hc
    · have h1 : len x y ^ 2 / R ^ 2 ≤ 1 := by
        rw [div_le_one (by positivity)]; exact pow_le_pow_left₀ (hl0 x y) hc 2
      simp only [ha]
      rw [min_eq_right h1, mul_pow, hl, div_pow]
      have h2 : (f y - f x) ^ 2 ≤ len x y ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hf x y) 2
      calc κ ^ 2 / R ^ 2 * (f y - f x) ^ 2 ≤ κ ^ 2 / R ^ 2 * len x y ^ 2 := by gcongr
        _ = κ ^ 2 * (len x y ^ 2 / R ^ 2) := by ring
        _ ≤ κ * (len x y ^ 2 / R ^ 2) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity); nlinarith
    · rw [mul_zero]; simpa using hnn
  have hadm : ∀ e : ℝ, e ^ 2 = 1 → Adm a (wS f len R l e) κ := by
    intro e he
    refine ⟨fun x y => (Real.exp_pos _).le, fun x y => ?_⟩
    set z := e * (l * shortInc f len R x y) with hz
    have hz2 : z ^ 2 ≤ κ * a x y := by rw [hz, mul_pow, he, one_mul]; exact hs_len x y
    have hz1 : z ^ 2 ≤ 1 := hz2.trans ((mul_le_mul hκ1 (min_le_left _ _) (ha0 x y) zero_le_one).trans_eq (one_mul 1))
    have e1 : e * (l * shortInc f len R y x) = -z := by rw [hs_anti]; ring
    simp only [wS, e1]
    rw [← hz]
    rw [← Real.cosh_eq]
    have c1 := Real.one_le_cosh z
    have c2 := Real.cosh_le_exp_half_sq z
    have c3 := Real.abs_exp_sub_one_le (x := z ^ 2 / 2) (by rw [abs_of_nonneg (by positivity)]; linarith)
    rw [abs_of_nonneg (by positivity : 0 ≤ z ^ 2 / 2)] at c3
    have c4 := le_abs_self (Real.exp (z ^ 2 / 2) - 1)
    rw [abs_of_nonneg (by linarith)]
    linarith
  -- weights of the long classes
  set κ' := Real.exp (κ / 2) - 1 with hκ'
  have hκ'0 : 0 ≤ κ' := by have := Real.add_one_le_exp (κ / 2); linarith
  have hκ'1 : κ' ≤ κ := by
    have c3 := Real.abs_exp_sub_one_le (x := κ / 2) (by rw [abs_of_nonneg (by positivity)]; linarith)
    rw [abs_of_nonneg (by positivity : 0 ≤ κ / 2)] at c3
    linarith [le_abs_self (Real.exp (κ / 2) - 1)]
  have hK' : κ' * K ≤ 1 / 4 := (mul_le_mul_of_nonneg_right hκ'1 hK0).trans hK
  have hcs : ∀ k x y, cls len R k x y = cls len R k y x := fun k x y => by unfold cls; rw [hls]
  have hca : ∀ k x y, cls len R k x y ≤ a x y := fun k x y => by
    unfold cls
    split_ifs with hc
    · refine le_min le_rfl ?_
      rw [le_div_iff₀ (by positivity), one_mul]
      refine pow_le_pow_left₀ hR.le (le_trans ?_ hc.1.le) 2
      exact le_mul_of_one_le_left hR.le (one_le_pow₀ (by norm_num))
    · exact ha0 x y
  have hwk : ∀ k x y, Real.exp (κ / 2 * cls len R k x y) = 1 + κ' * cls len R k x y := fun k x y => by
    unfold cls; split_ifs <;> simp [hκ']
  -- the four families of expectations
  set W : ℝ → ℕ → ℝ := fun e n => ∑ x, μ x *
    ((wt P (wS f len R l e)) ^ n *ᵥ (1 : V → ℝ)) x with hW
  set U : ℕ → ℕ → ℝ := fun k n => ∑ x, μ x *
    ((wt P (wC len R κ' k)) ^ n *ᵥ (1 : V → ℝ)) x with hU
  have hWb : ∀ e : ℝ, e ^ 2 = 1 → α * ∑ n ∈ range N, (1 - α) ^ n * W e n ≤ 8 / 3 * Z := by
    intro e he
    have := total_le h has hJ (hadm e he) hκ.le hK hα0 hα N
    refine le_trans (le_of_eq ?_) this
    congr 1
    simp only [psum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_sum, hW]
    rw [sum_comm]
    exact sum_congr rfl fun n _ => sum_congr rfl fun x _ => by ring
  have hUb : ∀ k, α ^ 2 * ∑ n ∈ range N, (1 - α) ^ n * (U k n - Z) ≤
      5 / 3 * ∑ x, ∑ y, μ x * P x y * cls len R k x y := by
    intro k
    refine (count_le h has hJ (cls_nonneg len R k) (hcs k) (hca k) hκ'0 hK' hK0 hα0 hα N).trans ?_
    have h0 : 0 ≤ ∑ x, ∑ y, μ x * P x y * cls len R k x y := sum_nonneg fun x _ => sum_nonneg fun y _ =>
      mul_nonneg (mul_nonneg (h.mu0 x) (h.nn x y)) (cls_nonneg _ _ _ _ _)
    nlinarith [mul_le_mul_of_nonneg_right (hκ'1.trans hκ1) h0]
  set B := R / κ with hB
  have hB0 : 0 < B := div_pos hR hκ
  set c : ℕ → ℝ := fun k => (m + 1) * (2 ^ (k + 1) * R * (2 / κ)) with hc
  have hc0 : ∀ k, 0 ≤ c k := fun k => by simp only [hc]; positivity
  set A : ℝ := 2 ^ q * (q + 1).factorial with hA
  have hA0 : 0 ≤ A := by positivity
  -- pathwise bound
  have path : ∀ n (γ : Fin (n + 1) → V), |f (γ (Fin.last n)) - f (γ 0)| ^ (q + 1) ≤
      A * (B ^ (q + 1) * (pprod (wS f len R l 1) γ +
        pprod (wS f len R l (-1)) γ) +
        ∑ k ∈ range m, c k ^ (q + 1) * (pprod (wC len R κ' k) γ + -1)) := by
    intro n γ
    set S := ∑ i : Fin n, shortInc f len R (γ i.castSucc) (γ i.succ) with hS
    set Nk : ℕ → ℝ := fun k => ∑ i : Fin n, cls len R k (γ i.castSucc) (γ i.succ) with hNk
    have hN0 : ∀ k, 0 ≤ Nk k := fun k => sum_nonneg fun i _ => cls_nonneg _ _ _ _ _
    have p1 : ∀ e : ℝ, pprod (wS f len R l e) γ = Real.exp (e * (l * S)) := by
      intro e; simp only [pprod, wS, ← Real.exp_sum, hS, mul_sum]
    have p2 : ∀ k, pprod (wC len R κ' k) γ = Real.exp (κ / 2 * Nk k) := by
      intro k; simp only [pprod, wC, ← hwk, ← Real.exp_sum, hNk, mul_sum]
    have t1 : |f (γ (Fin.last n)) - f (γ 0)| ≤ |S| + ∑ k ∈ range m, 2 ^ (k + 1) * R * Nk k := by
      have e := tele fun i => f (γ i)
      have e2 : f (γ (Fin.last n)) - f (γ 0) = S + ∑ i : Fin n, (f (γ i.succ) - f (γ i.castSucc) -
          shortInc f len R (γ i.castSucc) (γ i.succ)) := by rw [sum_sub_distrib, e]; ring
      rw [e2]
      refine (abs_add_le _ _).trans (add_le_add_right ((abs_sum_le_sum_abs _ _).trans ?_) _)
      refine (sum_le_sum fun i _ => edge_le hf hR hm _ _).trans (le_of_eq ?_)
      rw [sum_comm]; simp only [hNk, mul_sum]
    have hx0 : ∀ k, 0 ≤ 2 ^ (k + 1) * R * Nk k := fun k => mul_nonneg (by positivity) (hN0 k)
    have pm : (∑ k ∈ range m, 2 ^ (k + 1) * R * Nk k) ^ (q + 1) ≤
        ∑ k ∈ range m, ((m + 1) * (2 ^ (k + 1) * R * Nk k)) ^ (q + 1) := by
      rcases Nat.eq_zero_or_pos m with h0 | h0
      · subst h0; simp
      · have pm := pow_sum_div_card_le_sum_pow (s := range m) (fun k _ => hx0 k) q
        rw [card_range, div_le_iff₀ (by positivity)] at pm
        refine pm.trans ?_
        rw [sum_mul]
        refine sum_le_sum fun k _ => ?_
        rw [mul_pow ((m : ℝ) + 1), mul_comm]
        refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (hx0 k) _)
        have h2 : (1 : ℝ) ≤ m + 1 := by have := Nat.cast_nonneg (α := ℝ) m; linarith
        calc (m : ℝ) ^ q ≤ (m + 1) ^ q := pow_le_pow_left₀ (Nat.cast_nonneg _) (by linarith) _
          _ ≤ (m + 1) ^ (q + 1) := pow_le_pow_right₀ h2 (Nat.le_succ q)
    have t2 := (pow_le_pow_left₀ (abs_nonneg _) t1 (q + 1)).trans
      ((add_pow_le (abs_nonneg S) (sum_nonneg fun k _ => hx0 k) (q + 1)).trans
        (mul_le_mul_of_nonneg_left (add_le_add_right pm _) (by positivity)))
    rw [Nat.add_sub_cancel] at t2
    have t3 : |S| ^ (q + 1) ≤ (q + 1).factorial * (B ^ (q + 1) *
        (Real.exp (1 * (l * S)) + Real.exp (-1 * (l * S)))) := by
      have e := abs_pow_le_exp (l * S) q
      have e1 : S = B * (l * S) := by rw [hB, hl]; field_simp
      have e2 : |S| ^ (q + 1) = B ^ (q + 1) * |l * S| ^ (q + 1) := by
        conv_lhs => rw [e1, abs_mul, abs_of_pos hB0, mul_pow]
      rw [e2, one_mul, neg_one_mul]
      calc _ ≤ B ^ (q + 1) * _ := mul_le_mul_of_nonneg_left e (by positivity)
        _ = _ := by ring
    have t4 : ∀ k, ((m + 1) * (2 ^ (k + 1) * R * Nk k)) ^ (q + 1) ≤ (q + 1).factorial * (c k ^ (q + 1) *
        (Real.exp (κ / 2 * Nk k) + -1)) := by
      intro k
      have e := pow_le_exp_sub_one (x := κ / 2 * Nk k) (mul_nonneg (by positivity) (hN0 k)) q
      have e1 : (m + 1) * (2 ^ (k + 1) * R * Nk k) = c k * (κ / 2 * Nk k) := by simp only [hc]; field_simp
      rw [e1, mul_pow, ← sub_eq_add_neg]
      calc _ ≤ c k ^ (q + 1) * _ := mul_le_mul_of_nonneg_left e (pow_nonneg (hc0 k) _)
        _ = _ := by ring
    have t5 := add_le_add t3 (sum_le_sum fun k (_ : k ∈ range m) => t4 k)
    rw [← mul_sum, ← mul_add] at t5
    simp only [p1, p2]
    refine t2.trans ((mul_le_mul_of_nonneg_left t5 (by positivity)).trans (le_of_eq ?_))
    simp only [hA]; ring
  -- expectation at a fixed time
  have fixed : ∀ n, ∑ x, ∑ y, μ x * (P ^ n) x y * |f y - f x| ^ (q + 1) ≤
      A * (B ^ (q + 1) * (W 1 n + W (-1) n) + ∑ k ∈ range m, c k ^ (q + 1) * (U k n - Z)) := by
    intro n
    rw [← pexp_ends n fun x y => |f y - f x| ^ (q + 1)]
    refine (pexp_mono h (path n)).trans (le_of_eq ?_)
    rw [pexp_mul, pexp_add, pexp_mul, pexp_add, pexp_sum, pexp_wt, pexp_wt]
    congr 2
    refine sum_congr rfl fun k _ => ?_
    rw [pexp_mul, pexp_add, pexp_wt, pexp_const h]
    simp only [hU, hZ]; ring
  -- summation in time
  have hM : ∀ k, c k ^ (q + 1) * ∑ x, ∑ y, μ x * P x y * cls len R k x y ≤
      ((m + 1) * (4 / κ)) ^ (q + 1) * ∑ x, ∑ y, μ x * P x y * len x y ^ (q + 1) := by
    intro k
    simp only [mul_sum]
    refine sum_le_sum fun x _ => sum_le_sum fun y _ => ?_
    have hp := mul_nonneg (h.mu0 x) (h.nn x y)
    unfold cls
    split_ifs with hcc
    · have : c k ^ (q + 1) ≤ ((m + 1) * (4 / κ)) ^ (q + 1) * len x y ^ (q + 1) := by
        rw [← mul_pow]
        refine pow_le_pow_left₀ (hc0 k) ?_ _
        have h1 := mul_le_mul_of_nonneg_left hcc.1.le (by positivity : 0 ≤ ((m : ℝ) + 1) * (4 / κ))
        refine le_trans (le_of_eq ?_) h1
        simp only [hc]; rw [pow_succ]; ring
      nlinarith [mul_le_mul_of_nonneg_left this hp]
    · rw [mul_zero, mul_zero]
      exact mul_nonneg (by positivity) (mul_nonneg hp (pow_nonneg (hl0 x y) _))
  set M := ∑ x, ∑ y, μ x * P x y * len x y ^ (q + 1) with hMd
  have hM0 : 0 ≤ M := sum_nonneg fun x _ => sum_nonneg fun y _ =>
    mul_nonneg (mul_nonneg (h.mu0 x) (h.nn x y)) (pow_nonneg (hl0 x y) _)
  have hUb' : ∀ k, α * ∑ n ∈ range N, (1 - α) ^ n * (U k n - Z) ≤
      α⁻¹ * (5 / 3 * ∑ x, ∑ y, μ x * P x y * cls len R k x y) := fun k => by
    rw [← div_eq_inv_mul, le_div_iff₀ hα0]
    calc _ = α ^ 2 * ∑ n ∈ range N, (1 - α) ^ n * (U k n - Z) := by ring
      _ ≤ _ := hUb k
  calc _ ≤ α * ∑ n ∈ range N, (1 - α) ^ n *
        (A * (B ^ (q + 1) * (W 1 n + W (-1) n) + ∑ k ∈ range m, c k ^ (q + 1) * (U k n - Z))) :=
        mul_le_mul_of_nonneg_left (sum_le_sum fun n _ =>
          mul_le_mul_of_nonneg_left (fixed n) (pow_nonneg hβ n)) hα0.le
    _ = A * (B ^ (q + 1) * (α * ∑ n ∈ range N, (1 - α) ^ n * W 1 n + α * ∑ n ∈ range N, (1 - α) ^ n * W (-1) n) +
          ∑ k ∈ range m, c k ^ (q + 1) * (α * ∑ n ∈ range N, (1 - α) ^ n * (U k n - Z))) := by
        have e1 : ∑ k ∈ range m, c k ^ (q + 1) * (α * ∑ n ∈ range N, (1 - α) ^ n * (U k n - Z)) =
            α * ∑ n ∈ range N, (1 - α) ^ n * ∑ k ∈ range m, c k ^ (q + 1) * (U k n - Z) := by
          simp only [mul_sum]
          rw [sum_comm]
          exact sum_congr rfl fun n _ => sum_congr rfl fun k _ => by ring
        rw [e1]
        exact lin_sum α A _ _ N _ _ _
    _ ≤ A * (B ^ (q + 1) * (8 / 3 * Z + 8 / 3 * Z) +
          ∑ k ∈ range m, α⁻¹ * (5 / 3 * (((m + 1) * (4 / κ)) ^ (q + 1) * M))) := by
        refine mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left
          (add_le_add (hWb 1 (by norm_num)) (hWb (-1) (by norm_num))) (by positivity)) (sum_le_sum fun k _ => ?_)) hA0
        calc _ ≤ c k ^ (q + 1) * (α⁻¹ * (5 / 3 * ∑ x, ∑ y, μ x * P x y * cls len R k x y)) :=
              mul_le_mul_of_nonneg_left (hUb' k) (pow_nonneg (hc0 k) _)
          _ = α⁻¹ * (5 / 3 * (c k ^ (q + 1) * ∑ x, ∑ y, μ x * P x y * cls len R k x y)) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hM k) (by norm_num)) (inv_nonneg.2 hα0.le)
    _ ≤ _ := by
        rw [sum_const, card_range, nsmul_eq_mul]
        have hBk : B ^ (q + 1) ≤ (4 / κ) ^ (q + 1) * R ^ (q + 1) := by
          rw [← mul_pow]
          refine pow_le_pow_left₀ hB0.le ?_ _
          rw [hB, div_eq_mul_inv, div_eq_mul_inv]
          nlinarith [mul_pos hR (inv_pos.2 hκ)]
        set k4 := (4 / κ) ^ (q + 1)
        have hk4 : 0 ≤ k4 := by positivity
        have hm1 : (1 : ℝ) ≤ m + 1 := by have := Nat.cast_nonneg (α := ℝ) m; linarith
        have x1 : 0 ≤ α⁻¹ * M := by positivity
        have y1 : B ^ (q + 1) * (8 / 3 * Z + 8 / 3 * Z) ≤ k4 * (16 / 3 * R ^ (q + 1) * Z) := by
          have z1 := mul_le_mul_of_nonneg_right hBk hZ0
          nlinarith
        have y2 : (m : ℝ) * (α⁻¹ * (5 / 3 * (((m + 1) * (4 / κ)) ^ (q + 1) * M))) ≤
            k4 * ((m + 1) ^ (q + 2) * (5 / 3 * α⁻¹ * M)) := by
          rw [mul_pow]
          have z2 : 0 ≤ ((m : ℝ) + 1) ^ (q + 1) * (k4 * (α⁻¹ * M)) := by positivity
          have z3 : ((m : ℝ) + 1) ^ (q + 2) = (m + 1) ^ (q + 1) * (m + 1) := pow_succ _ _
          rw [z3]
          nlinarith
        refine (mul_le_mul_of_nonneg_left (add_le_add y1 y2) hA0).trans (le_of_eq ?_)
        simp only [hA]; ring

end

end Anderson3D.Msd
