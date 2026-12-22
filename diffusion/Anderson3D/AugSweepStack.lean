import Anderson3D.AugSweepRow

/-!
# The augmented sweep, part 5: from the site kernel to the stacked kernel

`Ker` lists the bounds of a symmetric kernel `h` on the sites. `Stack` says that the
rows of `U` (bits, reserves, measurement rows, zero if dead) and its columns have bounded absolute sums. Then `U * h`
and `U * h * Uᵀ` satisfy `Caps`, `Ker.caps`. The multiplier bounds come from `diag_gram`; no imaginary part is used,
and the bound of `mulR` is the same for every permutation.
-/

namespace Anderson3D.AugSweep

open scoped BigOperators Matrix
open AndersonTools
open AndersonTools.Traces (vecNormSq vecNorm OpNormLe)

noncomputable section

variable {ι Ω : Type*} [Fintype ι] [Fintype Ω]

/-- Bounds of the site kernel: entries, squares of rows, fourth powers of rows, operator norm. -/
structure Ker (h : Matrix Ω Ω ℂ) (a R V O : ℝ) : Prop where
  a0 : 0 ≤ a
  R0 : 0 ≤ R
  V0 : 0 ≤ V
  symm : ∀ x y, h x y = h y x
  entry : ∀ x y, ‖h x y‖ ≤ a
  row : ∀ x, ∑ y, ‖h x y‖ ^ 2 ≤ R
  row4 : ∀ x, ∑ y, ‖h x y‖ ^ 4 ≤ V
  op : OpNormLe h O

/-- Bounds of the stacking matrix. -/
structure Stack (U : Matrix ι Ω ℂ) (b : ℝ) : Prop where
  one_le : 1 ≤ b
  row : ∀ i, ∑ x, ‖U i x‖ ≤ b
  col : ∀ x, ∑ i, ‖U i x‖ ≤ b

lemma norm_sum_mul_sq_le (u f : Ω → ℂ) {b : ℝ} (hb : ∑ x, ‖u x‖ ≤ b) :
    ‖∑ x, u x * f x‖ ^ 2 ≤ b * ∑ x, ‖u x‖ * ‖f x‖ ^ 2 := by
  have h1 : ‖∑ x, u x * f x‖ ≤ ∑ x, Real.sqrt ‖u x‖ * (Real.sqrt ‖u x‖ * ‖f x‖) := by
    refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun x _ => ?_))
    rw [norm_mul, ← mul_assoc, Real.mul_self_sqrt (norm_nonneg _)]
  have h2 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun x => Real.sqrt ‖u x‖)
    (fun x => Real.sqrt ‖u x‖ * ‖f x‖)
  simp_rw [mul_pow, Real.sq_sqrt (norm_nonneg _)] at h2
  exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans (h2.trans
    (mul_le_mul_of_nonneg_right hb (Finset.sum_nonneg fun _ _ => by positivity)))

lemma norm_sum_mul_four_le (u f : Ω → ℂ) {b : ℝ} (hb : ∑ x, ‖u x‖ ≤ b) :
    ‖∑ x, u x * f x‖ ^ 4 ≤ b ^ 3 * ∑ x, ‖u x‖ * ‖f x‖ ^ 4 := by
  have hb0 : 0 ≤ b := (Finset.sum_nonneg fun _ _ => norm_nonneg _).trans hb
  have hS0 : 0 ≤ ∑ x, ‖u x‖ * ‖f x‖ ^ 2 := Finset.sum_nonneg fun _ _ => by positivity
  have h1 := norm_sum_mul_sq_le u f hb
  have h2 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun x => Real.sqrt ‖u x‖)
    (fun x => Real.sqrt ‖u x‖ * ‖f x‖ ^ 2)
  simp_rw [mul_pow, Real.sq_sqrt (norm_nonneg _), ← pow_mul, ← mul_assoc,
    Real.mul_self_sqrt (norm_nonneg _)] at h2
  have h3 : (∑ x, ‖u x‖ * ‖f x‖ ^ 2) ^ 2 ≤ b * ∑ x, ‖u x‖ * ‖f x‖ ^ 4 :=
    h2.trans (mul_le_mul_of_nonneg_right hb (Finset.sum_nonneg fun _ _ => by positivity))
  calc ‖∑ x, u x * f x‖ ^ 4 = (‖∑ x, u x * f x‖ ^ 2) ^ 2 := by ring
    _ ≤ (b * ∑ x, ‖u x‖ * ‖f x‖ ^ 2) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) h1 2
    _ = b ^ 2 * (∑ x, ‖u x‖ * ‖f x‖ ^ 2) ^ 2 := by ring
    _ ≤ b ^ 2 * (b * ∑ x, ‖u x‖ * ‖f x‖ ^ 4) := mul_le_mul_of_nonneg_left h3 (sq_nonneg _)
    _ = _ := by ring

/-- `diag_gram` with the Gram matrix bounded by operator norm and row norm. -/
theorem diag_gram_op {m n : Type*} [Fintype m] [Fintype n] (T : Matrix m n ℂ) (v : m → ℂ) {V R O : ℝ}
    (hR : 0 ≤ R) (hT : OpNormLe T O) (hrow : ∀ i, ∑ l, ‖T i l‖ ^ 2 ≤ R) (hV : ∑ i, ‖v i‖ ^ 4 ≤ V) :
    OpNormLe (fun i l => v i * T i l) (Real.sqrt (Real.sqrt (V * (O ^ 2 * R)))) := by
  refine diag_gram T v (by positivity) hV fun i => ?_
  have h1 : ∀ l, ‖(T * Tᴴ) i l‖ = ‖(T *ᵥ fun j => star (T i j)) l‖ := fun l => by
    rw [← norm_star]
    congr 1
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.mulVec, dotProduct, star_sum, star_mul',
      star_star]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  simp_rw [h1]
  refine ((Traces.opNormLe_iff_sq _ hT.1).1 hT _).trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
  refine (le_of_eq (Finset.sum_congr rfl fun j _ => ?_)).trans (hrow i)
  rw [norm_star]

namespace Ker

variable {h : Matrix Ω Ω ℂ} {a R V O : ℝ} (hh : Ker h a R V O) {U : Matrix ι Ω ℂ} {b : ℝ} (hU : Stack U b)

include hh hU

lemma P_entry (i : ι) (y : Ω) : ‖(U * h) i y‖ ≤ b * a := by
  rw [Matrix.mul_apply]
  refine (norm_sum_le _ _).trans ?_
  calc _ ≤ ∑ x, ‖U i x‖ * a := Finset.sum_le_sum fun x _ => by
        rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hh.entry x y) (norm_nonneg _)
    _ = (∑ x, ‖U i x‖) * a := (Finset.sum_mul _ _ _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right (hU.row i) hh.a0

lemma P_row (i : ι) : ∑ y, ‖(U * h) i y‖ ^ 2 ≤ b ^ 2 * R := by
  have hb0 : 0 ≤ b := zero_le_one.trans hU.one_le
  calc ∑ y, ‖(U * h) i y‖ ^ 2 ≤ ∑ y, b * ∑ x, ‖U i x‖ * ‖h x y‖ ^ 2 := Finset.sum_le_sum fun y _ => by
        rw [Matrix.mul_apply]; exact norm_sum_mul_sq_le _ _ (hU.row i)
    _ = b * ∑ x, ‖U i x‖ * ∑ y, ‖h x y‖ ^ 2 := by
        rw [← Finset.mul_sum, Finset.sum_comm]; simp_rw [Finset.mul_sum]
    _ ≤ b * ∑ x, ‖U i x‖ * R := mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hh.row x) (norm_nonneg _)) hb0
    _ = b * ((∑ x, ‖U i x‖) * R) := by rw [Finset.sum_mul]
    _ ≤ b * (b * R) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hU.row i) hh.R0) hb0
    _ = _ := by ring

lemma P_row4 (i : ι) : ∑ y, ‖(U * h) i y‖ ^ 4 ≤ b ^ 4 * V := by
  have hb0 : 0 ≤ b := zero_le_one.trans hU.one_le
  calc ∑ y, ‖(U * h) i y‖ ^ 4 ≤ ∑ y, b ^ 3 * ∑ x, ‖U i x‖ * ‖h x y‖ ^ 4 := Finset.sum_le_sum fun y _ => by
        rw [Matrix.mul_apply]; exact norm_sum_mul_four_le _ _ (hU.row i)
    _ = b ^ 3 * ∑ x, ‖U i x‖ * ∑ y, ‖h x y‖ ^ 4 := by
        rw [← Finset.mul_sum, Finset.sum_comm]; simp_rw [Finset.mul_sum]
    _ ≤ b ^ 3 * ∑ x, ‖U i x‖ * V := mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hh.row4 x) (norm_nonneg _)) (by positivity)
    _ = b ^ 3 * ((∑ x, ‖U i x‖) * V) := by rw [Finset.sum_mul]
    _ ≤ b ^ 3 * (b * V) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hU.row i) hh.V0) (by positivity)
    _ = _ := by ring

omit hh in
/-- Sum over the stacked index of a weighted average over the sites. -/
lemma col_avg (g : Ω → ℝ) (hg : ∀ x, 0 ≤ g x) : ∑ i, ∑ x, ‖U i x‖ * g x ≤ b * ∑ x, g x := by
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ => ?_
  rw [← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right (hU.col x) (hg x)

lemma P_col (y : Ω) : ∑ i, ‖(U * h) i y‖ ^ 2 ≤ b ^ 2 * R := by
  have hb0 : 0 ≤ b := zero_le_one.trans hU.one_le
  calc ∑ i, ‖(U * h) i y‖ ^ 2 ≤ ∑ i, b * ∑ x, ‖U i x‖ * ‖h x y‖ ^ 2 := Finset.sum_le_sum fun i _ => by
        rw [Matrix.mul_apply]; exact norm_sum_mul_sq_le _ _ (hU.row i)
    _ ≤ b * (b * ∑ x, ‖h x y‖ ^ 2) := by
        rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left (col_avg hU _ fun _ => sq_nonneg _) hb0
    _ ≤ b * (b * R) := by
        simp_rw [fun x => hh.symm x y]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hh.row y) hb0) hb0
    _ = _ := by ring

lemma P_col4 (y : Ω) : ∑ i, ‖(U * h) i y‖ ^ 4 ≤ b ^ 4 * V := by
  have hb0 : 0 ≤ b := zero_le_one.trans hU.one_le
  calc ∑ i, ‖(U * h) i y‖ ^ 4 ≤ ∑ i, b ^ 3 * ∑ x, ‖U i x‖ * ‖h x y‖ ^ 4 := Finset.sum_le_sum fun i _ => by
        rw [Matrix.mul_apply]; exact norm_sum_mul_four_le _ _ (hU.row i)
    _ ≤ b ^ 3 * (b * ∑ x, ‖h x y‖ ^ 4) := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (col_avg hU _ fun _ => by positivity) (by positivity)
    _ ≤ b ^ 3 * (b * V) := by
        simp_rw [fun x => hh.symm x y]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hh.row4 y) hb0) (by positivity)
    _ = _ := by ring

omit hh in
lemma op_stack : OpNormLe U b := by
  have hb0 : 0 ≤ b := zero_le_one.trans hU.one_le
  have h1 := SweepCommit.schur_test_opNorm U hb0 hb0 hU.row hU.col
  rwa [Real.sqrt_mul_self hb0] at h1

lemma P_op : OpNormLe (U * h) (b * O) := Traces.opNormLe_mul (op_stack hU) hh.op

lemma H_op : OpNormLe (U * h * Uᵀ) (b ^ 2 * O) :=
  Traces.opNormLe_mono (Traces.opNormLe_mul (P_op hh hU) (HeatScores.opNormLe_transpose (op_stack hU)))
    (le_of_eq (by ring))

lemma H_row (i : ι) : ∑ l, ‖(U * h * Uᵀ) i l‖ ^ 2 ≤ b ^ 4 * R := by
  have hb0 : 0 ≤ b := zero_le_one.trans hU.one_le
  have hent : ∀ l, (U * h * Uᵀ) i l = ∑ y, U l y * (U * h) i y := fun l => by
    rw [Matrix.mul_apply]; exact Finset.sum_congr rfl fun y _ => mul_comm _ _
  calc ∑ l, ‖(U * h * Uᵀ) i l‖ ^ 2 ≤ ∑ l, b * ∑ y, ‖U l y‖ * ‖(U * h) i y‖ ^ 2 :=
        Finset.sum_le_sum fun l _ => by rw [hent]; exact norm_sum_mul_sq_le _ _ (hU.row l)
    _ ≤ b * (b * ∑ y, ‖(U * h) i y‖ ^ 2) := by
        rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left (col_avg hU _ fun _ => sq_nonneg _) hb0
    _ ≤ b * (b * (b ^ 2 * R)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (P_row hh hU i) hb0) hb0
    _ = _ := by ring

/-- **The stacked kernel satisfies `Caps`.** -/
theorem caps {κ : ℂ →+* ℂ} (iso : ∀ z, ‖κ z‖ = ‖z‖) (inv : ∀ z, κ (κ z) = z) (real : ∀ r : ℝ, κ (r : ℂ) = r)
    (map_op : ∀ {A : Matrix ι ι ℂ} {C : ℝ}, OpNormLe A C → OpNormLe (A.map κ) C) :
    Caps κ (U * h) (U * h * Uᵀ) (b * a) (b ^ 4 * R) (b ^ 4 * V)
      (Real.sqrt (Real.sqrt (b ^ 12 * (V * (O ^ 2 * R))))) (b * O) := by
  have hb1 := hU.one_le
  have hb0 : 0 ≤ b := zero_le_one.trans hb1
  have hO0 := hh.op.1
  have hb24 : b ^ 2 * R ≤ b ^ 4 * R :=
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hb1 (by norm_num)) hh.R0
  refine ⟨iso, inv, real, mul_nonneg hb0 hh.a0, mul_nonneg (by positivity) hh.R0, mul_nonneg (by positivity) hh.V0,
    mul_nonneg hb0 hO0, ?_, P_entry hh hU, fun i => (P_row hh hU i).trans hb24, fun y => (P_col hh hU y).trans hb24,
    H_row hh hU, P_col4 hh hU, P_op hh hU, fun y => ?_, fun i τ => ?_⟩
  · intro i l
    have hs : (U * h * Uᵀ)ᵀ = U * h * Uᵀ := by
      have hht : hᵀ = h := by ext x y; exact hh.symm y x
      rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hht, Matrix.mul_assoc]
    exact congrFun (congrFun hs l) i
  · refine Traces.opNormLe_mono (diag_gram_op ((U * h * Uᵀ).map κ) (fun i => (U * h) i y)
      (mul_nonneg (by positivity) hh.R0 : 0 ≤ b ^ 4 * R) (map_op (H_op hh hU)) (fun i => ?_) (P_col4 hh hU y))
      (Real.sqrt_le_sqrt (Real.sqrt_le_sqrt (le_of_eq (by ring))))
    simp_rw [Matrix.map_apply, iso]
    exact H_row hh hU i
  · have hτ : ∑ y, ‖(U * h) i (τ y)‖ ^ 4 ≤ b ^ 4 * V := by
      rw [Equiv.sum_comp τ (fun y => ‖(U * h) i y‖ ^ 4)]; exact P_row4 hh hU i
    refine Traces.opNormLe_mono (diag_gram_op (U * h)ᵀ (fun y => (U * h) i (τ y))
      (mul_nonneg (by positivity) hh.R0 : 0 ≤ b ^ 2 * R) (HeatScores.opNormLe_transpose (P_op hh hU))
      (P_col hh hU) hτ) (Real.sqrt_le_sqrt (Real.sqrt_le_sqrt ?_))
    have h0 : 0 ≤ V * (O ^ 2 * R) := mul_nonneg hh.V0 (mul_nonneg (sq_nonneg _) hh.R0)
    calc b ^ 4 * V * ((b * O) ^ 2 * (b ^ 2 * R)) = b ^ 8 * (V * (O ^ 2 * R)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hb1 (by norm_num)) h0

end Ker

end

end Anderson3D.AugSweep
