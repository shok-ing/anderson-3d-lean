import Anderson3D.MsdPot
import Anderson3D.MsdCut
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Convex.Mul

/-!
# The weighted sum of the resolvent of a contraction

Moment proof, step 4, "weighted sums". For a length `ℓ` with the triangle inequality, a power `p ≥ 1` and a
nonnegative matrix `A` whose powers have rows and columns at most `κ (1 - η)^n`:

`∑ ℓ^p (1 - A)⁻¹ ≤ κ² p! / η^(p+1) ∑ ℓ^p A` (`weighted_res`).

The factor for a path of `n` edges is `n^(p-1)` (convexity), not `C^n`. `Con.pow_row`, `Con.pow_col` supply the two bounds of the
powers for `A = M B`, `M` symmetric, from `Con`.
-/

namespace Anderson3D.Msd

open Finset
open scoped BigOperators Matrix Nat

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Convexity: the factor of one more edge. -/
lemma add_pow_edge {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (n p : ℕ) :
    (x + y) ^ (p + 1) ≤ ((n : ℝ) + 2) ^ p * (x ^ (p + 1) / ((n : ℝ) + 1) ^ p + y ^ (p + 1)) := by
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hn2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
  have m1 : x * (((n : ℝ) + 2) / ((n : ℝ) + 1)) ∈ Set.Ici (0 : ℝ) := Set.mem_Ici.2 (by positivity)
  have m2 : y * ((n : ℝ) + 2) ∈ Set.Ici (0 : ℝ) := Set.mem_Ici.2 (by positivity)
  have h := (convexOn_pow (𝕜 := ℝ) (p + 1)).2 m1 m2 (by positivity : (0 : ℝ) ≤ ((n : ℝ) + 1) / ((n : ℝ) + 2))
    (by positivity : (0 : ℝ) ≤ 1 / ((n : ℝ) + 2)) (by field_simp; ring)
  simp only [smul_eq_mul] at h
  have e1 : (n + 1 : ℝ) / (n + 2) * (x * ((n + 2) / (n + 1))) + 1 / (n + 2) * (y * (n + 2)) = x + y := by field_simp
  rw [e1] at h
  refine h.trans_eq ?_
  set u : ℝ := (n : ℝ) + 1 with hu
  set w : ℝ := (n : ℝ) + 2 with hw
  have g1 : u / w * (x * (w / u)) ^ (p + 1) = w ^ p * (x ^ (p + 1) / u ^ p) := by
    rw [mul_pow, div_pow, pow_succ w, pow_succ u]; field_simp
  have g2 : 1 / w * (y * w) ^ (p + 1) = w ^ p * y ^ (p + 1) := by
    rw [mul_pow, pow_succ w]; field_simp
  rw [g1, g2, mul_add]

/-- The weighted powers. `E n = ∑ A^k (ℓ^p A) A^(n-k)`. -/
def edgeSum (A Aw : Matrix V V ℝ) : ℕ → Matrix V V ℝ
  | 0 => Aw
  | n + 1 => edgeSum A Aw n * A + A ^ (n + 1) * Aw

lemma edgeSum_succ (A Aw : Matrix V V ℝ) (n : ℕ) : edgeSum A Aw (n + 1) = edgeSum A Aw n * A + A ^ (n + 1) * Aw := rfl

/-- The matrix with the weight `ℓ^p`. -/
def wM (ℓ : V → V → ℝ) (p : ℕ) (A : Matrix V V ℝ) : Matrix V V ℝ := fun i j => ℓ i j ^ p * A i j

variable {A : Matrix V V ℝ} {ℓ : V → V → ℝ} {p : ℕ}

lemma pow_nn (hA : ∀ i j, 0 ≤ A i j) (n : ℕ) (i j : V) : 0 ≤ (A ^ n) i j := by
  induction n generalizing i j with
  | zero => rw [pow_zero, Matrix.one_apply]; split_ifs <;> norm_num
  | succ n ih => rw [pow_succ, Matrix.mul_apply]; exact sum_nonneg fun k _ => mul_nonneg (ih i k) (hA k j)

lemma pow_edge (hA : ∀ i j, 0 ≤ A i j) (h0 : ∀ i j, 0 ≤ ℓ i j) (ht : ∀ i j k, ℓ i k ≤ ℓ i j + ℓ j k) (n : ℕ) (i j : V) :
    ℓ i j ^ (p + 1) * (A ^ (n + 1)) i j ≤
      ((n : ℝ) + 1) ^ p * edgeSum A (wM ℓ (p + 1) A) n i j := by
  induction n generalizing i j with
  | zero => simp [edgeSum, wM]
  | succ n ih =>
    have hn : (0 : ℝ) < ((n : ℝ) + 1) ^ p := by positivity
    rw [pow_succ A (n + 1), Matrix.mul_apply, mul_sum, edgeSum_succ, Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply,
      ← sum_add_distrib, mul_sum]
    refine sum_le_sum fun k _ => ?_
    have h1 := pow_nn hA (n + 1) i k
    have h2 := hA k j
    have h3 := (pow_le_pow_left₀ (h0 i j) (ht i k j) (p + 1)).trans (add_pow_edge (h0 i k) (h0 k j) n p)
    have h4 : ℓ i k ^ (p + 1) / ((n : ℝ) + 1) ^ p * (A ^ (n + 1)) i k ≤ edgeSum A (wM ℓ (p + 1) A) n i k := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hn, mul_comm (edgeSum _ _ _ _ _)]; exact ih i k
    have e : (((n + 1 : ℕ) : ℝ) + 1) = (n : ℝ) + 2 := by push_cast; ring
    rw [e]
    calc _ ≤ ((n : ℝ) + 2) ^ p * (ℓ i k ^ (p + 1) / ((n : ℝ) + 1) ^ p + ℓ k j ^ (p + 1)) * ((A ^ (n + 1)) i k * A k j) :=
          mul_le_mul_of_nonneg_right h3 (mul_nonneg h1 h2)
      _ = ((n : ℝ) + 2) ^ p * (ℓ i k ^ (p + 1) / ((n : ℝ) + 1) ^ p * (A ^ (n + 1)) i k * A k j +
          (A ^ (n + 1)) i k * (ℓ k j ^ (p + 1) * A k j)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_right h4 h2) le_rfl) (by positivity)

/-- The total of the weighted powers. -/
lemma edgeSum_total {κ r : ℝ} (hκ : 0 ≤ κ) (hr : 0 ≤ r) (hA : ∀ i j, 0 ≤ A i j)
    (hrow : ∀ n i, ∑ j, (A ^ n) i j ≤ κ * r ^ n) (hcol : ∀ n j, ∑ i, (A ^ n) i j ≤ κ * r ^ n) {Aw : Matrix V V ℝ}
    (hw : ∀ i j, 0 ≤ Aw i j) (n m : ℕ) :
    ∑ i, ∑ j, (edgeSum A Aw n * A ^ m) i j ≤ ((n : ℝ) + 1) * κ ^ 2 * r ^ (n + m) * ∑ i, ∑ j, Aw i j := by
  have hG : 0 ≤ ∑ i, ∑ j, Aw i j := sum_nonneg fun i _ => sum_nonneg fun j _ => hw i j
  -- one term
  have one : ∀ k m, ∑ i, ∑ j, (A ^ k * Aw * A ^ m) i j ≤ κ ^ 2 * r ^ (k + m) * ∑ i, ∑ j, Aw i j := fun k m => by
    have e : ∑ i, ∑ j, (A ^ k * Aw * A ^ m) i j = ∑ u, ∑ v, (∑ i, (A ^ k) i u) * Aw u v * ∑ j, (A ^ m) v j := by
      simp only [Matrix.mul_apply, sum_mul, mul_sum]
      calc _ = ∑ i, ∑ v, ∑ j, ∑ u, (A ^ k) i u * Aw u v * (A ^ m) v j := sum_congr rfl fun i _ => sum_comm
        _ = ∑ v, ∑ i, ∑ j, ∑ u, (A ^ k) i u * Aw u v * (A ^ m) v j := sum_comm
        _ = ∑ v, ∑ i, ∑ u, ∑ j, (A ^ k) i u * Aw u v * (A ^ m) v j :=
            sum_congr rfl fun v _ => sum_congr rfl fun i _ => sum_comm
        _ = ∑ v, ∑ u, ∑ i, ∑ j, (A ^ k) i u * Aw u v * (A ^ m) v j := sum_congr rfl fun v _ => sum_comm
        _ = ∑ u, ∑ v, ∑ i, ∑ j, (A ^ k) i u * Aw u v * (A ^ m) v j := sum_comm
        _ = _ := sum_congr rfl fun u _ => sum_congr rfl fun v _ => sum_comm
    rw [e, mul_sum]
    refine sum_le_sum fun u _ => ?_
    rw [mul_sum]
    refine sum_le_sum fun v _ => ?_
    have h1 : 0 ≤ ∑ j, (A ^ m) v j := sum_nonneg fun j _ => pow_nn hA m v j
    calc _ ≤ κ * r ^ k * Aw u v * (κ * r ^ m) :=
          mul_le_mul (mul_le_mul_of_nonneg_right (hcol k u) (hw u v)) (hrow m v) h1
            (mul_nonneg (mul_nonneg hκ (pow_nonneg hr k)) (hw u v))
      _ = _ := by rw [pow_add]; ring
  induction n generalizing m with
    | zero =>
      have := one 0 m
      rw [pow_zero, Matrix.one_mul] at this
      simpa [edgeSum] using this
    | succ n ih =>
      have e : edgeSum A Aw (n + 1) * A ^ m = edgeSum A Aw n * A ^ (m + 1) + A ^ (n + 1) * Aw * A ^ m := by
        rw [edgeSum_succ, Matrix.add_mul, Matrix.mul_assoc, ← pow_succ']
      rw [e]
      simp only [Matrix.add_apply, sum_add_distrib]
      have h1 := ih (m + 1)
      have h2 := one (n + 1) m
      have e2 : n + (m + 1) = n + 1 + m := by ring
      rw [e2] at h1
      push_cast
      linarith

/-- `∑ (n+1)^(p+1) r^n ≤ (p+1)! / (1-r)^(p+2)`. -/
lemma sum_pow_geom {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (q N : ℕ) :
    ∑ n ∈ range N, ((n : ℝ) + 1) ^ q * r ^ n ≤ q ! / (1 - r) ^ (q + 1) := by
  have hnorm : ‖r‖ < 1 := by rw [Real.norm_of_nonneg hr0]; exact hr1
  have hs := hasSum_choose_mul_geometric_of_norm_lt_one q hnorm
  have h1 : ∀ n : ℕ, ((n : ℝ) + 1) ^ q * r ^ n ≤ (q ! : ℝ) * (((n + q).choose q : ℕ) * r ^ n) := fun n => by
    have h2 : (n + 1) ^ q ≤ (n + 1).ascFactorial q := Nat.pow_succ_le_ascFactorial (n + 1) q
    rw [Nat.ascFactorial_eq_factorial_mul_choose] at h2
    have h3 : ((n : ℝ) + 1) ^ q ≤ (q ! : ℝ) * ((n + q).choose q : ℕ) := by exact_mod_cast h2
    calc _ ≤ _ := mul_le_mul_of_nonneg_right h3 (pow_nonneg hr0 n)
      _ = _ := mul_assoc _ _ _
  calc _ ≤ ∑ n ∈ range N, (q ! : ℝ) * (((n + q).choose q : ℕ) * r ^ n) := sum_le_sum fun n _ => h1 n
    _ = (q ! : ℝ) * ∑ n ∈ range N, (((n + q).choose q : ℕ) * r ^ n) := (mul_sum _ _ _).symm
    _ ≤ (q ! : ℝ) * (1 / (1 - r) ^ (q + 1)) := mul_le_mul_of_nonneg_left
        (sum_le_hasSum _ (fun n _ => mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hr0 n)) hs) (Nat.cast_nonneg _)
    _ = _ := by rw [mul_one_div]

/-- Finite expansion of the resolvent. -/
lemma res_expand (hu : IsUnit (1 - A)) (N : ℕ) : res A = ∑ n ∈ range N, A ^ n + A ^ N * res A := by
  induction N with
  | zero => rw [range_zero, sum_empty, zero_add, pow_zero, Matrix.one_mul]
  | succ N ih =>
    have h1 : A ^ N * res A = A ^ N + A ^ (N + 1) * res A := by
      conv_lhs => rw [res_eq hu]
      rw [Matrix.mul_add, Matrix.mul_one, ← Matrix.mul_assoc, ← pow_succ]
    rw [sum_range_succ, add_assoc, ← h1]
    exact ih

/-- The remainder of the finite expansion. -/
lemma res_split (hu : IsUnit (1 - A)) (hd : ∀ i, ℓ i i = 0) (p N : ℕ) (i j : V) :
    ℓ i j ^ (p + 1) * res A i j =
      ∑ n ∈ range N, ℓ i j ^ (p + 1) * (A ^ (n + 1)) i j + ℓ i j ^ (p + 1) * (A ^ (N + 1) * res A) i j := by
  have h1 := congrFun (congrFun (res_expand hu (N + 1)) i) j
  rw [Matrix.add_apply, Matrix.sum_apply, sum_range_succ', pow_zero] at h1
  have h2 : ℓ i j ^ (p + 1) * (1 : Matrix V V ℝ) i j = 0 := by
    by_cases hij : i = j
    · subst hij; rw [hd, zero_pow (Nat.succ_ne_zero p), zero_mul]
    · rw [Matrix.one_apply_ne hij, mul_zero]
  calc _ = ℓ i j ^ (p + 1) * (∑ n ∈ range N, (A ^ (n + 1)) i j + (1 : Matrix V V ℝ) i j + (A ^ (N + 1) * res A) i j) := by
        rw [← h1]
    _ = _ := by rw [mul_add, mul_add, h2, add_zero, mul_sum]

/-- **The weighted sum of the resolvent.** -/
theorem weighted_res {κ r : ℝ} (hκ : 0 ≤ κ) (hr0 : 0 ≤ r) (hr1 : r < 1) (hA : ∀ i j, 0 ≤ A i j)
    (hrow : ∀ n i, ∑ j, (A ^ n) i j ≤ κ * r ^ n) (hcol : ∀ n j, ∑ i, (A ^ n) i j ≤ κ * r ^ n) (hu : IsUnit (1 - A))
    (h0 : ∀ i j, 0 ≤ ℓ i j) (hd : ∀ i, ℓ i i = 0) (ht : ∀ i j k, ℓ i k ≤ ℓ i j + ℓ j k) (p : ℕ) :
    ∑ i, ∑ j, ℓ i j ^ (p + 1) * res A i j ≤
      κ ^ 2 * ((p + 1)! / (1 - r) ^ (p + 2)) * ∑ i, ∑ j, ℓ i j ^ (p + 1) * A i j := by
  set Aw : Matrix V V ℝ := wM ℓ (p + 1) A with hAw
  have hw : ∀ i j, 0 ≤ Aw i j := fun i j => mul_nonneg (pow_nonneg (h0 i j) _) (hA i j)
  set G := ∑ i, ∑ j, Aw i j with hG
  have hG0 : 0 ≤ G := sum_nonneg fun i _ => sum_nonneg fun j _ => hw i j
  set F : ℝ := ∑ i, ∑ j, ∑ k, ℓ i j ^ (p + 1) * (κ * |res A k j|) with hF
  have hterm : ∀ n : ℕ, ∑ i, ∑ j, ℓ i j ^ (p + 1) * (A ^ (n + 1)) i j ≤ ((n : ℝ) + 1) ^ (p + 1) * r ^ n * (κ ^ 2 * G) := fun n => by
    calc _ ≤ ∑ i, ∑ j, ((n : ℝ) + 1) ^ p * edgeSum A Aw n i j :=
          sum_le_sum fun i _ => sum_le_sum fun j _ => pow_edge hA h0 ht n i j
      _ = ((n : ℝ) + 1) ^ p * ∑ i, ∑ j, edgeSum A Aw n i j := by simp only [mul_sum]
      _ ≤ ((n : ℝ) + 1) ^ p * (((n : ℝ) + 1) * κ ^ 2 * r ^ n * G) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have := edgeSum_total hκ hr0 hA hrow hcol hw n 0
          rwa [pow_zero, Matrix.mul_one, add_zero] at this
      _ = _ := by ring
  have hN : ∀ N : ℕ, ∑ i, ∑ j, ℓ i j ^ (p + 1) * res A i j ≤
      κ ^ 2 * ((p + 1)! / (1 - r) ^ (p + 2)) * G + r ^ (N + 1) * F := fun N => by
    simp_rw [res_split hu hd p N, sum_add_distrib]
    refine add_le_add ?_ ?_
    · calc _ = ∑ n ∈ range N, ∑ i, ∑ j, ℓ i j ^ (p + 1) * (A ^ (n + 1)) i j := by
            rw [sum_comm]
            calc _ = ∑ j, ∑ n ∈ range N, ∑ i, ℓ i j ^ (p + 1) * (A ^ (n + 1)) i j := sum_congr rfl fun j _ => sum_comm
              _ = ∑ n ∈ range N, ∑ j, ∑ i, ℓ i j ^ (p + 1) * (A ^ (n + 1)) i j := sum_comm
              _ = _ := sum_congr rfl fun n _ => sum_comm
        _ ≤ ∑ n ∈ range N, ((n : ℝ) + 1) ^ (p + 1) * r ^ n * (κ ^ 2 * G) := sum_le_sum fun n _ => hterm n
        _ = (∑ n ∈ range N, ((n : ℝ) + 1) ^ (p + 1) * r ^ n) * (κ ^ 2 * G) := (sum_mul _ _ _).symm
        _ ≤ (p + 1)! / (1 - r) ^ (p + 1 + 1) * (κ ^ 2 * G) :=
            mul_le_mul_of_nonneg_right (sum_pow_geom hr0 hr1 (p + 1) N) (by positivity)
        _ = _ := by ring
    · rw [hF, mul_sum]
      refine sum_le_sum fun i _ => ?_
      rw [mul_sum]
      refine sum_le_sum fun j _ => ?_
      rw [Matrix.mul_apply, mul_sum, mul_sum]
      refine sum_le_sum fun k _ => ?_
      have h1 : (A ^ (N + 1)) i k ≤ κ * r ^ (N + 1) :=
        (single_le_sum (f := fun k => (A ^ (N + 1)) i k) (fun k _ => pow_nn hA _ i k) (mem_univ k)).trans (hrow _ i)
      have h2 : (A ^ (N + 1)) i k * res A k j ≤ κ * r ^ (N + 1) * |res A k j| :=
        (mul_le_mul_of_nonneg_left (le_abs_self _) (pow_nn hA _ i k)).trans
          (mul_le_mul_of_nonneg_right h1 (abs_nonneg _))
      calc _ ≤ ℓ i j ^ (p + 1) * (κ * r ^ (N + 1) * |res A k j|) :=
            mul_le_mul_of_nonneg_left h2 (pow_nonneg (h0 i j) _)
        _ = _ := by ring
  have hlim : Filter.Tendsto (fun N : ℕ => κ ^ 2 * ((p + 1)! / (1 - r) ^ (p + 2)) * G + r ^ (N + 1) * F) Filter.atTop
      (nhds (κ ^ 2 * ((p + 1)! / (1 - r) ^ (p + 2)) * G + 0 * F)) :=
    ((((tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).comp (Filter.tendsto_add_atTop_nat 1)).mul_const F).const_add _)
  have := ge_of_tendsto' hlim hN
  rwa [zero_mul, add_zero] at this

/-! ### The powers of `M B` -/

section Powers

variable {M : Matrix V V ℝ} {b v : V → ℝ} {η lo up : ℝ}

/-- Rows of the powers of a contraction. -/
lemma Con.pow_row (h : Con A v η) (hη : η ≤ 1) (hlo : 0 < lo) (h1 : ∀ i, lo ≤ v i) (h2 : ∀ i, v i ≤ up) (n : ℕ) (i : V) :
    ∑ j, (A ^ n) i j ≤ up / lo * (1 - η) ^ n := by
  have hr : 0 ≤ 1 - η := by linarith
  have key : ∀ n i, ∑ j, (A ^ n) i j * v j ≤ (1 - η) ^ n * v i := by
    intro n
    induction n with
    | zero => intro i; simp [Matrix.one_apply]
    | succ n ih =>
      intro i
      calc _ = ∑ k, A i k * ∑ j, (A ^ n) k j * v j := by
            simp only [pow_succ', Matrix.mul_apply, sum_mul, mul_sum]
            rw [sum_comm]
            exact sum_congr rfl fun k _ => sum_congr rfl fun j _ => by ring
        _ ≤ ∑ k, A i k * ((1 - η) ^ n * v k) := sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (ih k) (h.nn i k)
        _ = (1 - η) ^ n * ∑ k, A i k * v k := by rw [mul_sum]; exact sum_congr rfl fun k _ => by ring
        _ ≤ (1 - η) ^ n * ((1 - η) * v i) := mul_le_mul_of_nonneg_left (h.le i) (pow_nonneg hr n)
        _ = _ := by ring
  have h3 : lo * ∑ j, (A ^ n) i j ≤ (1 - η) ^ n * up := by
    calc _ = ∑ j, (A ^ n) i j * lo := by rw [mul_sum]; exact sum_congr rfl fun j _ => mul_comm _ _
      _ ≤ ∑ j, (A ^ n) i j * v j := sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (h1 j) (pow_nn h.nn n i j)
      _ ≤ _ := (key n i).trans (mul_le_mul_of_nonneg_left (h2 i) (pow_nonneg hr n))
  rw [div_mul_eq_mul_div, le_div_iff₀ hlo]; linarith

/-- `(M B)^n M` is symmetric. -/
lemma pow_mul_symm (hM : Mᵀ = M) (n : ℕ) :
    ((M * Matrix.diagonal b) ^ n * M)ᵀ = (M * Matrix.diagonal b) ^ n * M := by
  have h1 : ∀ n, (M * Matrix.diagonal b) ^ n * M = M * (Matrix.diagonal b * M) ^ n := fun n => by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ', Matrix.mul_assoc, ih, pow_succ']; simp only [Matrix.mul_assoc]
  rw [Matrix.transpose_mul, Matrix.transpose_pow, Matrix.transpose_mul, Matrix.diagonal_transpose, hM, h1]

/-- Columns of the powers of `M B`. -/
lemma Con.pow_col (h : Con (M * Matrix.diagonal b) v η) (hη : η ≤ 1 / 2) (hlo : 0 < lo) (h1 : ∀ i, lo ≤ v i)
    (h2 : ∀ i, v i ≤ up) (hM : Mᵀ = M) (hb : ∀ i, 0 ≤ b i) {bm K : ℝ} (hbm : ∀ i, b i ≤ bm)
    (hbm0 : 0 ≤ bm) (hK : ∀ i, ∑ j, M i j ≤ K) (hK0 : 0 ≤ K) (n : ℕ) (j : V) :
    ∑ i, ((M * Matrix.diagonal b) ^ n) i j ≤ (1 + 2 * (up / lo) * K * bm) * (1 - η) ^ n := by
  have hr : 1 / 2 ≤ 1 - η := by linarith
  have hr0 : 0 ≤ 1 - η := by linarith
  have hup : 0 ≤ up / lo := div_nonneg (hlo.le.trans ((h1 j).trans (h2 j))) hlo.le
  cases n with
  | zero =>
    rw [pow_zero, pow_zero, mul_one]
    simp only [Matrix.one_apply, sum_ite_eq', mem_univ, ite_true]
    linarith [mul_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hup) hK0) hbm0]
  | succ n =>
    set A := M * Matrix.diagonal b with hAdef
    have e1 : ∀ i, (A ^ (n + 1)) i j = (A ^ n * M) j i * b j := fun i => by
      rw [pow_succ, hAdef, ← Matrix.mul_assoc, Matrix.mul_diagonal, ← hAdef]
      congr 1
      exact (congrFun (congrFun (pow_mul_symm (b := b) hM n) i) j).symm
    have e2 : ∑ i, (A ^ n * M) j i ≤ up / lo * (1 - η) ^ n * K := by
      calc _ = ∑ k, (A ^ n) j k * ∑ i, M k i := by
            simp only [Matrix.mul_apply, mul_sum]; exact sum_comm
        _ ≤ ∑ k, (A ^ n) j k * K := sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hK k) (pow_nn h.nn n j k)
        _ ≤ _ := by
            rw [← sum_mul]
            exact mul_le_mul_of_nonneg_right (h.pow_row (by linarith) hlo h1 h2 n j) hK0
    have hpos : 0 ≤ up / lo * (1 - η) ^ n * K := mul_nonneg (mul_nonneg hup (pow_nonneg hr0 n)) hK0
    calc _ = (∑ i, (A ^ n * M) j i) * b j := by rw [sum_mul]; exact sum_congr rfl fun i _ => e1 i
      _ ≤ up / lo * (1 - η) ^ n * K * bm := mul_le_mul e2 (hbm j) (hb j) hpos
      _ = 2 * (up / lo) * K * bm * (1 - η) ^ n * (1 / 2) := by ring
      _ ≤ 2 * (up / lo) * K * bm * (1 - η) ^ n * (1 - η) := mul_le_mul_of_nonneg_left hr
          (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hup) hK0) hbm0) (pow_nonneg hr0 n))
      _ ≤ _ := by
          rw [pow_succ]
          nlinarith [mul_nonneg (pow_nonneg hr0 n) hr0]

end Powers

end

end Anderson3D.Msd
