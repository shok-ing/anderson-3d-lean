import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic

/-!
# The remaining-time potential and its exact change in one slot

Moment proof, steps 4 and 5, for abstract data. For a nonnegative kernel `M` and nonnegative numbers `b`,

`pot M b = (1 - M B)⁻¹ M = M + M B M + ...`, `B = diag b`,

if `M B` contracts a positive vector (`Con`). Results:

* `Con.res_nn`, `Con.res_vec`: the resolvent is nonnegative and bounded on that vector;
* `pot_change`: `pot (M + J) b - pot M b = Λ (J + J Z J) Λᵀ` with `Z = P + P J Z`, `P = B Λ`: two terms, no series;
* `pot_pivot`: lowering `b` at one site is the same as removing that site's part of the kernel;
* `Con.pot_mono`: the potential is monotone in the kernel and in `b`;
* `exists_mid`: the middle factor `Z` exists, is symmetric and has rows and columns at most `2κ`.
-/

namespace Anderson3D.Msd

open Finset
open scoped BigOperators Matrix

noncomputable section

set_option linter.unusedSectionVars false

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ### The minimum principle -/

/-- If `A ≥ 0` contracts a positive vector, then `A y ≤ y` implies `y ≥ 0`. -/
lemma min_principle {A : Matrix V V ℝ} {v : V → ℝ} {η : ℝ} (hA : ∀ i j, 0 ≤ A i j) (hv : ∀ i, 0 < v i) (hη : 0 < η)
    (hAv : ∀ i, ∑ j, A i j * v j ≤ (1 - η) * v i) {y : V → ℝ} (hy : ∀ i, ∑ j, A i j * y j ≤ y i) (i : V) : 0 ≤ y i := by
  have : Nonempty V := ⟨i⟩
  obtain ⟨k, hk⟩ := Finite.exists_min fun i => y i / v i
  by_contra hi
  have hi' := not_le.1 hi
  have hm : y k / v k < 0 := (hk i).trans_lt (div_neg_of_neg_of_pos hi' (hv i))
  set m := y k / v k with hmdef
  have h1 : ∀ j, m * v j ≤ y j := fun j => (le_div_iff₀ (hv j)).1 (hk j)
  have h2 : m * ((1 - η) * v k) ≤ y k := by
    calc _ ≤ m * ∑ j, A k j * v j := mul_le_mul_of_nonpos_left (hAv k) hm.le
      _ = ∑ j, A k j * (m * v j) := by rw [mul_sum]; exact sum_congr rfl fun j _ => by ring
      _ ≤ ∑ j, A k j * y j := sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (h1 j) (hA k j)
      _ ≤ _ := hy k
  have h3 : y k = m * v k := by rw [hmdef, div_mul_cancel₀ _ (hv k).ne']
  have h4 : 0 < (-m) * (η * v k) := mul_pos (neg_pos.2 hm) (mul_pos hη (hv k))
  rw [h3] at h2
  nlinarith

/-- `1 - A'` is invertible if `|A'| ≤ A` and `A` contracts a positive vector. -/
lemma isUnit_one_sub {A A' : Matrix V V ℝ} {v : V → ℝ} {η : ℝ} (hA : ∀ i j, |A' i j| ≤ A i j) (hv : ∀ i, 0 < v i)
    (hη : 0 < η) (hAv : ∀ i, ∑ j, A i j * v j ≤ (1 - η) * v i) : IsUnit (1 - A') := by
  rw [← Matrix.mulVec_injective_iff_isUnit]
  have h0 : ∀ y : V → ℝ, (1 - A') *ᵥ y = 0 → y = 0 := fun y hy => by
    have h1 : ∀ i, y i = ∑ j, A' i j * y j := fun i => by
      have := congrFun hy i
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply, Pi.zero_apply, sub_eq_zero] at this
      exact this
    funext i
    have h2 := min_principle (y := fun i => -|y i|) (fun i j => (abs_nonneg _).trans (hA i j)) hv hη hAv (fun i => by
      have h3 : |y i| ≤ ∑ j, A i j * |y j| := by
        conv_lhs => rw [h1 i]
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
        rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hA i j) (abs_nonneg _)
      simp only [mul_neg, sum_neg_distrib]; linarith) i
    exact abs_nonpos_iff.1 (by linarith)
  intro y z hyz
  have := h0 (y - z) (by rw [Matrix.mulVec_sub]; exact sub_eq_zero.2 hyz)
  exact sub_eq_zero.1 this

/-- The resolvent `(1 - A)⁻¹`. -/
def res (A : Matrix V V ℝ) : Matrix V V ℝ := (1 - A)⁻¹

lemma res_right {A : Matrix V V ℝ} (h : IsUnit (1 - A)) : (1 - A) * res A = 1 :=
  Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).1 h)

lemma res_left {A : Matrix V V ℝ} (h : IsUnit (1 - A)) : res A * (1 - A) = 1 :=
  Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).1 h)

lemma res_eq {A : Matrix V V ℝ} (h : IsUnit (1 - A)) : res A = 1 + A * res A := by
  have := res_right h
  rw [Matrix.sub_mul, Matrix.one_mul, sub_eq_iff_eq_add] at this
  exact this

lemma res_eq' {A : Matrix V V ℝ} (h : IsUnit (1 - A)) : res A = 1 + res A * A := by
  have := res_left h
  rw [Matrix.mul_sub, Matrix.mul_one, sub_eq_iff_eq_add] at this
  exact this

/-! ### Contractions -/

/-- The nonnegative matrix `A` contracts the positive vector `v` by the factor `1 - η`. -/
structure Con (A : Matrix V V ℝ) (v : V → ℝ) (η : ℝ) : Prop where
  nn : ∀ i j, 0 ≤ A i j
  v0 : ∀ i, 0 < v i
  η0 : 0 < η
  le : ∀ i, ∑ j, A i j * v j ≤ (1 - η) * v i

namespace Con

variable {A : Matrix V V ℝ} {v : V → ℝ} {η : ℝ}

lemma unit (h : Con A v η) : IsUnit (1 - A) :=
  isUnit_one_sub (fun i j => (abs_of_nonneg (h.nn i j)).le) h.v0 h.η0 h.le

lemma pos (h : Con A v η) {y : V → ℝ} (hy : ∀ i, ∑ j, A i j * y j ≤ y i) (i : V) : 0 ≤ y i :=
  min_principle h.nn h.v0 h.η0 h.le hy i

lemma res_nn (h : Con A v η) (i j : V) : 0 ≤ res A i j := by
  refine h.pos (y := fun i => res A i j) (fun i => ?_) i
  have h1 := congrFun (congrFun (res_eq h.unit) i) j
  rw [Matrix.add_apply, Matrix.mul_apply] at h1
  rw [h1]
  refine le_add_of_nonneg_left ?_
  rw [Matrix.one_apply]; split_ifs <;> norm_num

lemma res_vec (h : Con A v η) (i : V) : ∑ j, res A i j * v j ≤ η⁻¹ * v i := by
  have h0 := h.pos (y := fun i => η⁻¹ * v i - ∑ j, res A i j * v j) (fun i => ?_) i
  · linarith
  have h1 : ∑ j, res A i j * v j = v i + ∑ k, A i k * ∑ j, res A k j * v j := by
    have h2 : (res A *ᵥ v) i = ((1 + A * res A) *ᵥ v) i := by rw [← res_eq h.unit]
    rw [Matrix.add_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec] at h2
    exact h2
  have h3 : ∑ j, A i j * (η⁻¹ * v j - ∑ k, res A j k * v k) =
      η⁻¹ * ∑ j, A i j * v j - ∑ j, A i j * ∑ k, res A j k * v k := by
    rw [mul_sum, ← sum_sub_distrib]; exact sum_congr rfl fun j _ => by ring
  rw [h3]
  have h4 := mul_le_mul_of_nonneg_left (h.le i) (inv_nonneg.2 h.η0.le)
  have h5 : η⁻¹ * ((1 - η) * v i) = η⁻¹ * v i - v i := by have := h.η0.ne'; field_simp
  linarith

/-- Rows of the resolvent. -/
lemma res_row (h : Con A v η) {lo up : ℝ} (hlo : 0 < lo) (h1 : ∀ i, lo ≤ v i) (h2 : ∀ i, v i ≤ up) (i : V) :
    ∑ j, res A i j ≤ η⁻¹ * (up / lo) := by
  have h3 : lo * ∑ j, res A i j ≤ η⁻¹ * up := by
    calc _ = ∑ j, res A i j * lo := by rw [mul_sum]; exact sum_congr rfl fun j _ => mul_comm _ _
      _ ≤ ∑ j, res A i j * v j := sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (h1 j) (h.res_nn i j)
      _ ≤ _ := (h.res_vec i).trans (mul_le_mul_of_nonneg_left (h2 i) (inv_nonneg.2 h.η0.le))
  rw [← mul_div_assoc, le_div_iff₀ hlo]; linarith

end Con

/-! ### The potential -/

/-- The remaining-time potential. -/
def pot (M : Matrix V V ℝ) (b : V → ℝ) : Matrix V V ℝ := res (M * Matrix.diagonal b) * M

/-- The potential solves its equation, and is the only solution. -/
lemma pot_eq {M : Matrix V V ℝ} {b : V → ℝ} (h : IsUnit (1 - M * Matrix.diagonal b)) :
    pot M b = M + M * Matrix.diagonal b * pot M b := by
  unfold pot
  conv_lhs => rw [res_eq h]
  noncomm_ring

lemma pot_unique {M Y : Matrix V V ℝ} {b : V → ℝ} (h : IsUnit (1 - M * Matrix.diagonal b))
    (hY : (1 - M * Matrix.diagonal b) * Y = M) : Y = pot M b := by
  unfold pot
  calc Y = res (M * Matrix.diagonal b) * (1 - M * Matrix.diagonal b) * Y := by rw [res_left h, Matrix.one_mul]
    _ = _ := by rw [Matrix.mul_assoc, hY]

lemma pot_symm {M : Matrix V V ℝ} {b : V → ℝ} (h : IsUnit (1 - M * Matrix.diagonal b)) (hM : Mᵀ = M) :
    (pot M b)ᵀ = pot M b := by
  refine pot_unique h ?_
  -- `Ψᵀ = M (1 - B M)⁻¹`
  have h1 := pot_eq h
  have h2 : (pot M b)ᵀ = M + (pot M b)ᵀ * (Matrix.diagonal b * M) := by
    conv_lhs => rw [h1]
    rw [Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.diagonal_transpose, hM]
  have h3 : pot M b * (1 - Matrix.diagonal b * M) = M := by
    unfold pot
    have : M * (1 - Matrix.diagonal b * M) = (1 - M * Matrix.diagonal b) * M := by noncomm_ring
    rw [Matrix.mul_assoc, this, ← Matrix.mul_assoc, res_left h, Matrix.one_mul]
  -- transpose of `h3`
  have h4 := congrArg Matrix.transpose h3
  rw [Matrix.transpose_mul, Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_mul, Matrix.diagonal_transpose,
    hM] at h4
  exact h4

/-- `Λᵀ = 1 + B Λ M` for the resolvent `Λ` of `M B`. -/
lemma res_transpose {M : Matrix V V ℝ} {b : V → ℝ} (h : IsUnit (1 - M * Matrix.diagonal b)) (hM : Mᵀ = M) :
    (res (M * Matrix.diagonal b))ᵀ = 1 + Matrix.diagonal b * pot M b := by
  conv_lhs => rw [res_eq' h]
  rw [Matrix.transpose_add, Matrix.transpose_one, ← Matrix.mul_assoc]
  change 1 + (pot M b * Matrix.diagonal b)ᵀ = _
  rw [Matrix.transpose_mul, pot_symm h hM, Matrix.diagonal_transpose]

/-- **The exact change of the potential.** `Z` is any solution of `Z = P + P J Z`, `P = B Λ`. -/
theorem pot_change {M J Z : Matrix V V ℝ} {b : V → ℝ} (h : IsUnit (1 - M * Matrix.diagonal b)) (hM : Mᵀ = M)
    (hZ : Z = Matrix.diagonal b * res (M * Matrix.diagonal b) +
      Matrix.diagonal b * res (M * Matrix.diagonal b) * J * Z)
    (h' : IsUnit (1 - (M + J) * Matrix.diagonal b)) :
    pot (M + J) b = pot M b +
      res (M * Matrix.diagonal b) * (J + J * Z * J) * (res (M * Matrix.diagonal b))ᵀ := by
  symm
  refine pot_unique h' ?_
  set B := Matrix.diagonal b with hB
  set L := res (M * B) with hL
  have h1 : (1 - M * B) * L = 1 := res_right h
  have h2 : Lᵀ = 1 + B * L * M := by
    rw [hL, res_transpose h hM, Matrix.mul_assoc]; rfl
  have h3 : (1 - (M + J) * B) * L = 1 - J * (B * L) := by
    calc _ = (1 - M * B) * L - J * (B * L) := by noncomm_ring
      _ = _ := by rw [h1]
  have h4 : J * Z - J * (B * L) * J * Z = J * (B * L) := by
    have : J * Z = J * (B * L) + J * (B * L * J * Z) := by rw [← Matrix.mul_add, ← hZ]
    calc _ = J * Z - J * (B * L * J * Z) := by noncomm_ring
      _ = _ := by rw [this]; abel
  change (1 - (M + J) * B) * (L * M + L * (J + J * Z * J) * Lᵀ) = M + J
  calc _ = ((1 - (M + J) * B) * L) * (M + (J + J * Z * J) * Lᵀ) := by noncomm_ring
    _ = (1 - J * (B * L)) * (M + (J + J * Z * J) * Lᵀ) := by rw [h3]
    _ = M - J * (B * L) * M + (J + (J * Z - J * (B * L) * J * Z - J * (B * L)) * J) * Lᵀ := by noncomm_ring
    _ = M - J * (B * L) * M + J * Lᵀ := by rw [h4]; simp
    _ = M - J * (B * L) * M + J * (1 + B * L * M) := by rw [h2]
    _ = _ := by noncomm_ring

/-- The kernel with the part of a site removed. -/
def delSite (N : Matrix V V ℝ) (x : V) (θ : ℝ) : Matrix V V ℝ := fun i l =>
  N i l - θ * (N i x * N x l) / (1 + θ * N x x)

/-- **Lowering `b` at one site.** `b = b' + θ 1_x`. -/
theorem pot_pivot {N : Matrix V V ℝ} {b b' : V → ℝ} {x : V} {θ : ℝ} (hb : ∀ i, b i = b' i + if i = x then θ else 0)
    (hd : 1 + θ * N x x ≠ 0) (h : IsUnit (1 - delSite N x θ * Matrix.diagonal b))
    (h' : IsUnit (1 - N * Matrix.diagonal b')) : pot N b' = pot (delSite N x θ) b := by
  symm
  refine pot_unique h' ?_
  set T : Matrix V V ℝ := fun i l => if l = x then θ * N i x else 0 with hT
  have hTm : ∀ (Y : Matrix V V ℝ) i l, (T * Y) i l = θ * N i x * Y x l := fun Y i l => by
    rw [Matrix.mul_apply]
    simp [hT]
  have e1 : delSite N x θ + T * delSite N x θ = N := by
    ext i l
    rw [Matrix.add_apply, hTm]
    unfold delSite
    field_simp
    ring
  have e2 : N * Matrix.diagonal b = N * Matrix.diagonal b' + T := by
    ext i l
    rw [Matrix.add_apply, Matrix.mul_diagonal, Matrix.mul_diagonal, hb l, hT]
    dsimp only
    split_ifs with hl
    · subst hl; ring
    · ring
  have h1 : (1 - delSite N x θ * Matrix.diagonal b) * pot (delSite N x θ) b = delSite N x θ := by
    unfold pot; rw [← Matrix.mul_assoc, res_right h, Matrix.one_mul]
  calc _ = (1 + T - N * Matrix.diagonal b) * pot (delSite N x θ) b := by rw [e2]; congr 1; abel
    _ = ((1 + T) * (1 - delSite N x θ * Matrix.diagonal b)) * pot (delSite N x θ) b := by
        congr 1
        have : (1 + T) * (1 - delSite N x θ * Matrix.diagonal b) =
            1 + T - (delSite N x θ + T * delSite N x θ) * Matrix.diagonal b := by noncomm_ring
        rw [this, e1]
    _ = (1 + T) * delSite N x θ := by rw [Matrix.mul_assoc, h1]
    _ = delSite N x θ + T * delSite N x θ := by rw [Matrix.add_mul, Matrix.one_mul]
    _ = N := e1

/-! ### Signs and monotonicity -/

lemma mul_diag_nn {M : Matrix V V ℝ} {b : V → ℝ} (hM : ∀ i j, 0 ≤ M i j) (hb : ∀ i, 0 ≤ b i) (i j : V) :
    0 ≤ (M * Matrix.diagonal b) i j := by rw [Matrix.mul_diagonal]; exact mul_nonneg (hM i j) (hb j)

lemma Con.pot_nn {M : Matrix V V ℝ} {b v : V → ℝ} {η : ℝ} (h : Con (M * Matrix.diagonal b) v η) (hM : ∀ i j, 0 ≤ M i j)
    (i j : V) : 0 ≤ pot M b i j := by
  unfold pot; rw [Matrix.mul_apply]
  exact sum_nonneg fun k _ => mul_nonneg (h.res_nn i k) (hM k j)

/-- **Monotonicity.** Only the smaller kernel has to be a contraction, if the larger potential is nonnegative. -/
theorem Con.pot_mono {M N : Matrix V V ℝ} {b b' v : V → ℝ} {η : ℝ} (h : Con (M * Matrix.diagonal b) v η)
    (hN : IsUnit (1 - N * Matrix.diagonal b')) (hN0 : ∀ i j, 0 ≤ pot N b' i j) (hM : ∀ i j, 0 ≤ M i j)
    (hMN : ∀ i j, M i j ≤ N i j) (hb : ∀ i, 0 ≤ b i) (hbb : ∀ i, b i ≤ b' i) (i j : V) : pot M b i j ≤ pot N b' i j := by
  have h0 := h.pos (y := fun i => pot N b' i j - pot M b i j) (fun i => ?_) i
  · linarith
  have e : ∀ {M : Matrix V V ℝ} {b : V → ℝ}, IsUnit (1 - M * Matrix.diagonal b) →
      pot M b i j = M i j + ∑ k, M i k * b k * pot M b k j := fun {M b} hu => by
    have := congrFun (congrFun (pot_eq hu) i) j
    rw [Matrix.add_apply, Matrix.mul_apply] at this
    simpa only [Matrix.mul_diagonal] using this
  have h1 := e h.unit
  have h2 := e hN
  have h3 : ∑ k, M i k * b k * pot N b' k j ≤ ∑ k, N i k * b' k * pot N b' k j := sum_le_sum fun k _ =>
    mul_le_mul_of_nonneg_right (mul_le_mul (hMN i k) (hbb k) (hb k) ((hM i k).trans (hMN i k))) (hN0 k j)
  have h4 : ∑ k, (M * Matrix.diagonal b) i k * (pot N b' k j - pot M b k j) =
      ∑ k, M i k * b k * pot N b' k j - ∑ k, M i k * b k * pot M b k j := by
    rw [← sum_sub_distrib]; exact sum_congr rfl fun k _ => by rw [Matrix.mul_diagonal]; ring
  rw [h4]
  linarith [hMN i j]

/-! ### The middle factor -/

/-- Rows of a product of absolute values. -/
lemma abs_mul_row {A B : Matrix V V ℝ} {a b : ℝ} (ha : 0 ≤ b) (hA : ∀ i, ∑ j, |A i j| ≤ a) (hB : ∀ i, ∑ j, |B i j| ≤ b)
    (i : V) : ∑ j, ∑ k, |A i k| * |B k j| ≤ a * b := by
  rw [sum_comm]
  calc _ = ∑ k, |A i k| * ∑ j, |B k j| := sum_congr rfl fun k _ => (mul_sum _ _ _).symm
    _ ≤ ∑ k, |A i k| * b := sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hB k) (abs_nonneg _)
    _ ≤ _ := by rw [← sum_mul]; exact mul_le_mul_of_nonneg_right (hA i) ha

/-- **The middle factor.** `P`, `J` symmetric, rows of `P` at most `κ`, rows of `J` at most `ε`, `κ ε ≤ 1/2`. -/
theorem exists_mid {P J : Matrix V V ℝ} (hP : Pᵀ = P) (hJ : Jᵀ = J) {κ ε : ℝ} (hκ : 0 ≤ κ) (hε : 0 ≤ ε)
    (h1 : ∀ i, ∑ j, |P i j| ≤ κ) (h2 : ∀ i, ∑ j, |J i j| ≤ ε) (h : κ * ε ≤ 1 / 2) :
    ∃ Z : Matrix V V ℝ, Z = P + P * J * Z ∧ (∀ i, ∑ j, |Z i j| ≤ 2 * κ) ∧ ∀ j, ∑ i, |Z i j| ≤ 2 * κ := by
  set A : Matrix V V ℝ := fun i j => ∑ k, |P i k| * |J k j| with hA
  have hAA : ∀ i j, |(P * J) i j| ≤ A i j := fun i j => by
    rw [Matrix.mul_apply]
    exact (abs_sum_le_sum_abs _ _).trans (le_of_eq (sum_congr rfl fun k _ => abs_mul _ _))
  have hA1 : ∀ i, ∑ j, A i j ≤ 1 / 2 := fun i => (abs_mul_row hε h1 h2 i).trans h
  have hc : Con A (fun _ => 1) (1 / 2) := ⟨fun i j => (abs_nonneg _).trans (hAA i j), fun _ => one_pos, by norm_num,
    fun i => by simp only [mul_one]; linarith [hA1 i]⟩
  have hu : IsUnit (1 - P * J) := isUnit_one_sub hAA hc.v0 hc.η0 hc.le
  set Z := res (P * J) * P with hZ
  have hZe : Z = P + P * J * Z := by
    rw [hZ]; conv_lhs => rw [res_eq hu]
    noncomm_ring
  have hZs : Zᵀ = Z := by
    have e1 : P * (1 - J * P) = (1 - P * J) * P := by noncomm_ring
    have e2 : Z * (1 - J * P) = P := by rw [hZ, Matrix.mul_assoc, e1, ← Matrix.mul_assoc, res_left hu, Matrix.one_mul]
    have e3 := congrArg Matrix.transpose e2
    rw [Matrix.transpose_mul, Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_mul, hP, hJ] at e3
    calc Zᵀ = res (P * J) * (1 - P * J) * Zᵀ := by rw [res_left hu, Matrix.one_mul]
      _ = _ := by rw [Matrix.mul_assoc, e3]
  have hrow : ∀ i, ∑ j, |Z i j| ≤ 2 * κ := fun i => by
    have h0 := hc.pos (y := fun i => 2 * κ - ∑ j, |Z i j|) (fun i => ?_) i
    · linarith
    have h3 : ∑ j, |Z i j| ≤ κ + ∑ k, A i k * ∑ j, |Z k j| := by
      calc _ ≤ ∑ j, (|P i j| + ∑ k, A i k * |Z k j|) := sum_le_sum fun j _ => by
            conv_lhs => rw [hZe]
            rw [Matrix.add_apply]
            refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
            rw [Matrix.mul_apply]
            refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k _ => ?_)
            rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hAA i k) (abs_nonneg _)
        _ = ∑ j, |P i j| + ∑ k, A i k * ∑ j, |Z k j| := by
            rw [sum_add_distrib, sum_comm (s := (univ : Finset V)) (t := (univ : Finset V))]
            simp only [mul_sum]
        _ ≤ _ := add_le_add (h1 i) le_rfl
    have h4 : ∑ j, A i j * (2 * κ - ∑ k, |Z j k|) = 2 * κ * ∑ j, A i j - ∑ j, A i j * ∑ k, |Z j k| := by
      rw [mul_sum, ← sum_sub_distrib]; exact sum_congr rfl fun j _ => by ring
    rw [h4]
    have h5 := mul_le_mul_of_nonneg_left (hA1 i) (by linarith : 0 ≤ 2 * κ)
    linarith
  refine ⟨Z, hZe, hrow, fun j => ?_⟩
  refine le_trans (le_of_eq (sum_congr rfl fun i _ => ?_)) (hrow j)
  rw [← Matrix.transpose_apply Z, hZs]

end

end Anderson3D.Msd
