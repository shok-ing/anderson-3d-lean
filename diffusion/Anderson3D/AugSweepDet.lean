import Anderson3D.AugSweepExt

/-!
# The augmented sweep, part 18: the deterministic part of the estimate

The deterministic part of the sweep estimate, for abstract data and one sample. The output index is
`Ω ⊕ μ`: reserves and measurement rows.

* `mainV`: the image of a test under `(1 - w K V)⁻¹ (K, B)` and `Bᵀ + Bᵀ w V (1 - w K V)⁻¹ (K, B) + (0, C)`.
* `mainV_sup`, `mainV_norm`: it is bounded for a bounded test, and bounded in `ℓ²`.
* `EndData`: the kernel `K'` and the moduli `a'` after the resets, on the surviving indices `S'`.
* `det_end`: the image of a bounded test under the kernel after the stage differs from `mainV` by at most
  `20 C^7 (√(#(Ω ⊕ μ)) (τ + ε) + ‖J u‖ + √R)` in `ℓ²`. Here `u` is the extension of the test and `R` the number of lost
  indices. The test may depend on everything.
-/

namespace Anderson3D.AugSweep

open scoped BigOperators Matrix
open AndersonTools
open AndersonTools.Traces (vecNormSq vecNorm OpNormLe)

noncomputable section

set_option linter.unusedSectionVars false

variable {Ω μ : Type*} [Fintype Ω] [DecidableEq Ω] [Fintype μ] [DecidableEq μ]

lemma vecNorm_card {α : Type*} [Fintype α] (T : Finset α) (y : α → ℂ) {c : ℝ} (hc : 0 ≤ c) (h1 : ∀ x ∈ T, ‖y x‖ ≤ c)
    (h2 : ∀ x ∉ T, y x = 0) : vecNorm y ≤ Real.sqrt T.card * c := by
  rw [← Real.sqrt_sq hc, ← Real.sqrt_mul (Nat.cast_nonneg _)]
  refine Real.sqrt_le_sqrt ?_
  unfold vecNormSq
  rw [← Finset.sum_subset (Finset.subset_univ T) fun x _ hx => by rw [h2 x hx, norm_zero, zero_pow two_ne_zero]]
  refine (Finset.sum_le_sum fun x hx => pow_le_pow_left₀ (norm_nonneg _) (h1 x hx) 2).trans_eq ?_
  rw [Finset.sum_const, nsmul_eq_mul]

lemma vecNormSq_nn {α : Type*} [Fintype α] (y : α → ℂ) : 0 ≤ vecNormSq y := Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma sum_mul_sub {α : Type*} [Fintype α] (f g h : α → ℂ) :
    ∑ x, f x * (g x - h x) = ∑ x, f x * g x - ∑ x, f x * h x := by
  rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ => mul_sub _ _ _

lemma vecNorm_sum_le (v : Ω ⊕ μ → ℂ) : vecNorm v ≤ vecNorm (fun x => v (Sum.inl x)) + vecNorm (fun m => v (Sum.inr m)) := by
  unfold vecNorm
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  have h1 : vecNormSq v = vecNormSq (fun x => v (Sum.inl x)) + vecNormSq (fun m => v (Sum.inr m)) := by
    unfold vecNormSq; rw [Fintype.sum_sum_type]
  rw [h1, add_sq, Real.sq_sqrt (vecNormSq_nn _), Real.sq_sqrt (vecNormSq_nn _)]
  have := mul_nonneg (mul_nonneg zero_le_two (Real.sqrt_nonneg (vecNormSq fun x => v (Sum.inl x))))
    (Real.sqrt_nonneg (vecNormSq fun m => v (Sum.inr m)))
  linarith

lemma vecNorm_inl_le (v : Ω ⊕ μ → ℂ) : vecNorm (fun x => v (Sum.inl x)) ≤ vecNorm v := by
  refine Real.sqrt_le_sqrt ?_
  unfold vecNormSq; rw [Fintype.sum_sum_type]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => sq_nonneg _)

lemma vecNorm_inr_le (v : Ω ⊕ μ → ℂ) : vecNorm (fun m => v (Sum.inr m)) ≤ vecNorm v := by
  refine Real.sqrt_le_sqrt ?_
  unfold vecNormSq; rw [Fintype.sum_sum_type]
  exact le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ => sq_nonneg _)

lemma mulVec_congr' {α β : Type*} [Fintype β] {M : Matrix α β ℂ} {u v : β → ℂ} {i : α}
    (h : ∀ j, M i j * u j = M i j * v j) : (M *ᵥ u) i = (M *ᵥ v) i := Finset.sum_congr rfl fun j _ => h j

lemma mulVec_zero' {α β : Type*} [Fintype β] {M : Matrix α β ℂ} {u : β → ℂ} {i : α}
    (h : ∀ j, M i j * u j = 0) : (M *ᵥ u) i = 0 := Finset.sum_eq_zero fun j _ => h j

/-- The solution of the unperturbed equation. -/
def solS (K : Matrix Ω Ω ℂ) (V : Ω → ℂ) (w : ℝ) (g : Ω → ℂ) : Ω → ℂ :=
  (1 - (w : ℂ) • (K * Matrix.diagonal V))⁻¹ *ᵥ g

/-- The source of the unperturbed equation. -/
def srcG (a : Ω → ℝ) (N : Matrix Ω Ω ℂ) (Nb : Matrix Ω μ ℂ) (φ : Ω ⊕ μ → ℂ) : Ω → ℂ :=
  Kk a N *ᵥ (fun x => φ (Sum.inl x)) + Bk a Nb *ᵥ fun m => φ (Sum.inr m)

/-- **The main term.** -/
def mainV (a : Ω → ℝ) (N : Matrix Ω Ω ℂ) (Nb : Matrix Ω μ ℂ) (C : Matrix μ μ ℂ) (V : Ω → ℂ) (w : ℝ) (φ : Ω ⊕ μ → ℂ) :
    Ω ⊕ μ → ℂ
  | Sum.inl x => solS (Kk a N) V w (srcG a N Nb φ) x
  | Sum.inr m => ((Bk a Nb)ᵀ *ᵥ fun x => φ (Sum.inl x)) m +
      ((Bk a Nb)ᵀ *ᵥ fun x => w * V x * solS (Kk a N) V w (srcG a N Nb φ) x) m + (C *ᵥ fun m => φ (Sum.inr m)) m

/-- **The entering data.** `p` is a weight which `|K|` does not increase much, `C₀` one constant. -/
structure StartData (a : Ω → ℝ) (N : Matrix Ω Ω ℂ) (Nb : Matrix Ω μ ℂ) (C : Matrix μ μ ℂ) (A : Finset Ω) (V : Ω → ℂ)
    (w : ℝ) (p : Ω → ℝ) (C₀ : ℝ) : Prop where
  one : 1 ≤ C₀
  a_nn : ∀ x, 0 ≤ a x
  a_le : ∀ x, a x ≤ C₀
  a_zero : ∀ x ∉ A, a x = 0
  symN : ∀ x y, N x y = N y x
  row : ∀ x, (∑ y, ‖N x y‖) + ∑ m, ‖Nb x m‖ ≤ C₀
  col : ∀ m, (∑ x, ‖Nb x m‖) + ∑ m', ‖C m m'‖ ≤ C₀
  colT : ∀ m', ∑ m, ‖C m m'‖ ≤ C₀
  p_lo : ∀ x ∈ A, C₀⁻¹ ≤ p x
  p_hi : ∀ x, p x ≤ C₀
  p_nn : ∀ x, 0 ≤ p x
  /-- the diagonal of `K` is not removed, so the factor is `1 + O(t)` and not `1` -/
  ward : ∀ x, ∑ y, ‖Kk a N x y‖ * p y ≤ 2 * p x
  V_le : ∀ x, ‖V x‖ ≤ 1
  w0 : 0 ≤ w
  w1 : w ≤ 1 / 4

namespace StartData

variable {a : Ω → ℝ} {N : Matrix Ω Ω ℂ} {Nb : Matrix Ω μ ℂ} {C : Matrix μ μ ℂ} {A : Finset Ω} {V : Ω → ℂ} {w : ℝ}
  {p : Ω → ℝ} {C₀ : ℝ} (h : StartData a N Nb C A V w p C₀)

include h

lemma pos : 0 < C₀ := by linarith [h.one]

lemma K_op : OpNormLe (Kk a N) 2 := by
  refine weighted_schur (fun x y => ‖Kk a N x y‖) (Kk a N) p zero_le_two (fun _ _ => le_rfl) (fun x y => ?_) h.p_nn
    (fun x y hy => ?_) h.ward
  · unfold Kk; rw [h.symN x y]; congr 1; ring
  · have : y ∉ A := fun hA => absurd (h.p_lo y hA) (by rw [hy]; exact not_le.2 (inv_pos.2 h.pos))
    unfold Kk; rw [h.a_zero y this]; simp

lemma abs_a (x : Ω) : ‖(a x : ℂ)‖ ≤ C₀ := by rw [Complex.norm_real, Real.norm_of_nonneg (h.a_nn x)]; exact h.a_le x

lemma B_row (x : Ω) : ∑ m, ‖Bk a Nb x m‖ ≤ C₀ ^ 2 := by
  have h1 : ∑ m, ‖Nb x m‖ ≤ C₀ := (le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ => norm_nonneg _)).trans (h.row x)
  unfold Bk
  simp_rw [norm_mul]
  rw [← Finset.mul_sum, sq]
  exact mul_le_mul (h.abs_a x) h1 (Finset.sum_nonneg fun _ _ => norm_nonneg _) h.pos.le

lemma B_col (m : μ) : ∑ x, ‖Bk a Nb x m‖ ≤ C₀ ^ 2 := by
  have h1 : ∑ x, ‖Nb x m‖ ≤ C₀ := (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => norm_nonneg _)).trans (h.col m)
  unfold Bk
  simp_rw [norm_mul]
  rw [sq]
  refine (Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_right (h.abs_a x) (norm_nonneg _)).trans ?_
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left h1 h.pos.le

lemma BT_op : OpNormLe (Bk a Nb)ᵀ (C₀ ^ 2) := by
  have h1 := SweepCommit.schur_test_opNorm (Bk a Nb)ᵀ (sq_nonneg C₀) (sq_nonneg C₀) (fun m => h.B_col m) (fun x => h.B_row x)
  rwa [Real.sqrt_mul_self (sq_nonneg C₀)] at h1

lemma C_op : OpNormLe C C₀ := by
  have h1 := SweepCommit.schur_test_opNorm C h.pos.le h.pos.le (fun m => (le_add_of_nonneg_left
    (Finset.sum_nonneg fun _ _ => norm_nonneg _)).trans (h.col m)) h.colT
  rwa [Real.sqrt_mul_self h.pos.le] at h1

/-- The unperturbed equation is solvable. -/
lemma sol (g : Ω → ℂ) : (∀ x, solS (Kk a N) V w g x = (Kk a N *ᵥ fun y => w * V y * solS (Kk a N) V w g y) x + g x) ∧
    vecNorm (solS (Kk a N) V w g) ≤ 2 * vecNorm g := by
  have hw0 := h.w0
  have hw1 := h.w1
  have hV1 : OpNormLe (Matrix.diagonal V) 1 := Traces.opNormLe_diagonal V zero_le_one h.V_le
  have hN : OpNormLe (-((w : ℂ) • (Kk a N * Matrix.diagonal V))) (w * (2 * 1)) := by
    have h1 := Traces.opNormLe_neg (Traces.opNormLe_smul (w : ℂ) (Traces.opNormLe_mul h.K_op hV1))
    rwa [Complex.norm_real, Real.norm_of_nonneg hw0] at h1
  obtain ⟨Q, hQ1, hQ2, hQn⟩ := HeatScores.exists_inv_one_add_of_opNormLe hN (by linarith)
  rw [← sub_eq_add_neg] at hQ1 hQ2
  have hs : solS (Kk a N) V w g = Q *ᵥ g := by unfold solS; rw [Matrix.inv_eq_right_inv hQ1]
  constructor
  · intro x
    have h1 : (1 - (w : ℂ) • (Kk a N * Matrix.diagonal V)) *ᵥ solS (Kk a N) V w g = g := by
      rw [hs, Matrix.mulVec_mulVec, hQ1, Matrix.one_mulVec]
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec] at h1
    have h2 := congrFun h1 x
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at h2
    have h3 : (Kk a N *ᵥ fun y => (w : ℂ) * V y * solS (Kk a N) V w g y) x =
        w * (Kk a N *ᵥ (Matrix.diagonal V *ᵥ solS (Kk a N) V w g)) x := by
      have h4 : Matrix.diagonal V *ᵥ solS (Kk a N) V w g = fun y => V y * solS (Kk a N) V w g y := by
        funext y; rw [Matrix.mulVec_diagonal]
      rw [h4]
      simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
      exact Finset.sum_congr rfl fun y _ => by ring
    rw [h3, ← h2]; ring
  · rw [hs]
    refine (hQn.2 g).trans (mul_le_mul_of_nonneg_right ?_ (Traces.vecNorm_nonneg _))
    rw [inv_le_comm₀ (by linarith) two_pos]; linarith

/-- The solution is bounded by the weight. -/
lemma sol_sup {g : Ω → ℂ} {Gm : ℝ} (hG0 : 0 ≤ Gm) (hg : ∀ x, ‖g x‖ ≤ Gm * p x) (x : Ω) :
    ‖solS (Kk a N) V w g x‖ ≤ 2 * Gm * p x := by
  have hw0 := h.w0
  have hw1 := h.w1
  obtain ⟨hs, -⟩ := h.sol g
  set s := solS (Kk a N) V w g with hsd
  have hoff : ∀ y, p y = 0 → s y = 0 := fun y hp => by
    have hy : y ∉ A := fun hA => absurd (h.p_lo y hA) (by rw [hp]; exact not_le.2 (inv_pos.2 h.pos))
    rw [hs y]
    have h1 : (Kk a N *ᵥ fun z => (w : ℂ) * V z * s z) y = 0 :=
      Finset.sum_eq_zero fun z _ => by unfold Kk; rw [h.a_zero y hy]; simp
    rw [h1, zero_add]
    have := hg y
    rw [hp, mul_zero] at this
    exact norm_le_zero_iff.1 this
  obtain ⟨x₀, -, hx₀⟩ := Finset.exists_max_image Finset.univ (fun y => ‖s y‖ / p y) ⟨x, Finset.mem_univ x⟩
  set m := ‖s x₀‖ / p x₀ with hm
  have hm0 : 0 ≤ m := div_nonneg (norm_nonneg _) (h.p_nn _)
  have hle : ∀ y, ‖s y‖ ≤ m * p y := fun y => by
    by_cases hp : p y = 0
    · rw [hoff y hp, hp, norm_zero, mul_zero]
    · rw [← div_le_iff₀ (lt_of_le_of_ne (h.p_nn y) (Ne.symm hp))]
      exact hx₀ y (Finset.mem_univ y)
  have hm2 : m ≤ 2 * Gm := by
    by_cases hp : p x₀ = 0
    · rw [hm, hp, div_zero]; positivity
    · have hpp : 0 < p x₀ := lt_of_le_of_ne (h.p_nn _) (Ne.symm hp)
      have h1 : ‖s x₀‖ ≤ w * m * (2 * p x₀) + Gm * p x₀ := by
        rw [hs x₀]
        refine (norm_add_le _ _).trans (add_le_add ?_ (hg x₀))
        refine (norm_sum_le _ _).trans ?_
        calc _ ≤ ∑ y, w * m * (‖Kk a N x₀ y‖ * p y) := Finset.sum_le_sum fun y _ => by
              rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hw0]
              have h2 : ‖V y‖ * ‖s y‖ ≤ 1 * (m * p y) := mul_le_mul (h.V_le y) (hle y) (norm_nonneg _) zero_le_one
              calc ‖Kk a N x₀ y‖ * (w * ‖V y‖ * ‖s y‖) = w * ‖Kk a N x₀ y‖ * (‖V y‖ * ‖s y‖) := by ring
                _ ≤ w * ‖Kk a N x₀ y‖ * (1 * (m * p y)) := mul_le_mul_of_nonneg_left h2 (by positivity)
                _ = _ := by ring
          _ = w * m * ∑ y, ‖Kk a N x₀ y‖ * p y := by rw [Finset.mul_sum]
          _ ≤ _ := mul_le_mul_of_nonneg_left (h.ward x₀) (by positivity)
      have h2 : m * p x₀ = ‖s x₀‖ := by rw [hm, div_mul_cancel₀ _ hp]
      have h3 : m ≤ 2 * (w * m) + Gm := by
        have : m * p x₀ ≤ (2 * (w * m) + Gm) * p x₀ := by rw [h2]; linarith
        exact le_of_mul_le_mul_right this hpp
      nlinarith
  exact (hle x).trans (mul_le_mul_of_nonneg_right hm2 (h.p_nn x))

/-- The source of a bounded test. -/
lemma src_sup {φ : Ω ⊕ μ → ℂ} (hφ : ∀ i, ‖φ i‖ ≤ 1) (x : Ω) : ‖srcG a N Nb φ x‖ ≤ C₀ ^ 4 * p x := by
  have hC := h.pos
  have hC1 := h.one
  by_cases hx : x ∈ A
  · have h1 : ‖srcG a N Nb φ x‖ ≤ C₀ * (C₀ * C₀) * 1 := by
      unfold srcG
      rw [Pi.add_apply]
      have h2 : ‖(Kk a N *ᵥ fun y => φ (Sum.inl y)) x‖ ≤ C₀ * (C₀ * ∑ y, ‖N x y‖) := by
        refine (norm_sum_le _ _).trans ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_le_sum fun y _ => ?_
        unfold Kk
        rw [norm_mul, norm_mul, norm_mul]
        calc _ ≤ C₀ * ‖N x y‖ * C₀ * 1 := mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_right (h.abs_a x) (norm_nonneg _))
              (h.abs_a y) (norm_nonneg _) (by positivity)) (hφ _) (norm_nonneg _) (by positivity)
          _ = _ := by ring
      have h3 : ‖(Bk a Nb *ᵥ fun m => φ (Sum.inr m)) x‖ ≤ C₀ * (C₀ * ∑ m, ‖Nb x m‖) := by
        refine (norm_sum_le _ _).trans ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_le_sum fun m _ => ?_
        unfold Bk
        rw [norm_mul, norm_mul]
        calc _ ≤ C₀ * ‖Nb x m‖ * 1 := mul_le_mul (mul_le_mul_of_nonneg_right (h.abs_a x) (norm_nonneg _))
              (hφ _) (norm_nonneg _) (by positivity)
          _ ≤ C₀ * ‖Nb x m‖ * C₀ := mul_le_mul_of_nonneg_left hC1 (by positivity)
          _ = _ := by ring
      refine (norm_add_le _ _).trans ((add_le_add h2 h3).trans ?_)
      rw [← mul_add, ← mul_add, mul_one]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (h.row x) hC.le) hC.le
    refine h1.trans ?_
    calc C₀ * (C₀ * C₀) * 1 = C₀ ^ 4 * C₀⁻¹ := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (h.p_lo x hx) (by positivity)
  · have h1 : srcG a N Nb φ x = 0 := by
      unfold srcG
      rw [Pi.add_apply]
      have h2 : (Kk a N *ᵥ fun y => φ (Sum.inl y)) x = 0 := Finset.sum_eq_zero fun z _ => by
        unfold Kk; rw [h.a_zero x hx]; simp
      have h3 : (Bk a Nb *ᵥ fun m => φ (Sum.inr m)) x = 0 := Finset.sum_eq_zero fun z _ => by
        unfold Bk; rw [h.a_zero x hx]; simp
      rw [h2, h3, add_zero]
    rw [h1, norm_zero]
    exact mul_nonneg (by positivity) (h.p_nn x)

lemma B_op : OpNormLe (Bk a Nb) (C₀ ^ 2) := by
  have h1 := SweepCommit.schur_test_opNorm (Bk a Nb) (sq_nonneg C₀) (sq_nonneg C₀) (fun x => h.B_row x) (fun m => h.B_col m)
  rwa [Real.sqrt_mul_self (sq_nonneg C₀)] at h1

/-- **The main term is bounded.** -/
theorem mainV_sup {φ : Ω ⊕ μ → ℂ} (hφ : ∀ i, ‖φ i‖ ≤ 1) (i : Ω ⊕ μ) : ‖mainV a N Nb C V w φ i‖ ≤ 3 * C₀ ^ 7 := by
  have hC := h.pos
  have hC1 := h.one
  have hw0 := h.w0
  have hw1 := h.w1
  have hpow : ∀ {j k : ℕ}, j ≤ k → C₀ ^ j ≤ C₀ ^ k := fun hjk => pow_le_pow_right₀ hC1 hjk
  have hs : ∀ x, ‖solS (Kk a N) V w (srcG a N Nb φ) x‖ ≤ 2 * C₀ ^ 5 := fun x => by
    refine (h.sol_sup (by positivity) (h.src_sup hφ) x).trans ?_
    calc 2 * C₀ ^ 4 * p x ≤ 2 * C₀ ^ 4 * C₀ := mul_le_mul_of_nonneg_left (h.p_hi x) (by positivity)
      _ = _ := by ring
  rcases i with x | m
  · refine (hs x).trans ?_
    have := hpow (show 5 ≤ 7 by norm_num)
    nlinarith [pow_pos hC 5]
  · have hB : ∀ (y : Ω → ℂ) (c : ℝ), 0 ≤ c → (∀ x, ‖y x‖ ≤ c) → ‖((Bk a Nb)ᵀ *ᵥ y) m‖ ≤ C₀ ^ 2 * c := fun y c hc hy => by
      refine (norm_sum_le _ _).trans ?_
      refine le_trans ?_ (mul_le_mul_of_nonneg_right (h.B_col m) hc)
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun x _ => ?_
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hy x) (norm_nonneg _)
    have h1 := hB (fun x => φ (Sum.inl x)) 1 zero_le_one fun x => hφ _
    have h2 := hB (fun x => w * V x * solS (Kk a N) V w (srcG a N Nb φ) x) (C₀ ^ 5) (by positivity) fun x => by
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hw0]
      calc _ ≤ 1 / 4 * 1 * (2 * C₀ ^ 5) := mul_le_mul (mul_le_mul hw1 (h.V_le x) (norm_nonneg _) (by norm_num)) (hs x)
            (norm_nonneg _) (by norm_num)
        _ ≤ _ := by nlinarith [pow_pos hC 5]
    have h3 : ‖(C *ᵥ fun m => φ (Sum.inr m)) m‖ ≤ C₀ := by
      refine (norm_sum_le _ _).trans (le_trans (Finset.sum_le_sum fun m' _ => ?_)
        ((le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ => norm_nonneg _)).trans (h.col m)))
      rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) (hφ _)
    change ‖_ + _ + _‖ ≤ _
    refine (norm_add₃_le).trans ((add_le_add (add_le_add h1 h2) h3).trans ?_)
    have h4 := hpow (show 2 ≤ 7 by norm_num)
    have h5 := hpow (show 1 ≤ 7 by norm_num)
    rw [pow_one] at h5
    have h6 : C₀ ^ 2 * C₀ ^ 5 = C₀ ^ 7 := by ring
    rw [h6]; linarith

/-- **The main term is bounded in `ℓ²`.** -/
theorem mainV_norm (φ : Ω ⊕ μ → ℂ) : vecNorm (mainV a N Nb C V w φ) ≤ 10 * C₀ ^ 4 * vecNorm φ := by
  have hC := h.pos
  have hC1 := h.one
  have hw0 := h.w0
  have hw1 := h.w1
  have hpow : ∀ {j k : ℕ}, j ≤ k → C₀ ^ j ≤ C₀ ^ k := fun hjk => pow_le_pow_right₀ hC1 hjk
  set v := vecNorm φ
  have hv0 : 0 ≤ v := Traces.vecNorm_nonneg _
  have hl := vecNorm_inl_le φ
  have hr := vecNorm_inr_le φ
  have h2 := hpow (show 0 ≤ 2 by norm_num)
  rw [pow_zero] at h2
  have hsrc : vecNorm (srcG a N Nb φ) ≤ 3 * C₀ ^ 2 * v := by
    refine (Traces.vecNorm_add_le _ _).trans ((add_le_add ((h.K_op.2 _).trans (mul_le_mul_of_nonneg_left hl zero_le_two))
      ((h.B_op.2 _).trans (mul_le_mul_of_nonneg_left hr (by positivity)))).trans ?_)
    nlinarith
  have hs : vecNorm (solS (Kk a N) V w (srcG a N Nb φ)) ≤ 6 * C₀ ^ 2 * v := by
    refine ((h.sol _).2.trans (mul_le_mul_of_nonneg_left hsrc zero_le_two)).trans_eq (by ring)
  have hs' : vecNorm (fun x => w * V x * solS (Kk a N) V w (srcG a N Nb φ) x) ≤ 2 * C₀ ^ 2 * v := by
    refine (vecNorm_le_mul hw0 (w := solS (Kk a N) V w (srcG a N Nb φ)) fun x => ?_).trans
      ((mul_le_mul hw1 hs (Traces.vecNorm_nonneg _) (by norm_num)).trans (by nlinarith [mul_nonneg (sq_nonneg C₀) hv0]))
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hw0, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hw0
    exact mul_le_of_le_one_left (norm_nonneg _) (h.V_le x)
  refine (vecNorm_sum_le _).trans ?_
  have h3 : vecNorm (fun m => mainV a N Nb C V w φ (Sum.inr m)) ≤ C₀ ^ 2 * v + C₀ ^ 2 * (2 * C₀ ^ 2 * v) + C₀ * v := by
    refine (Traces.vecNorm_add_le (((Bk a Nb)ᵀ *ᵥ fun x => φ (Sum.inl x)) + (Bk a Nb)ᵀ *ᵥ fun x =>
      w * V x * solS (Kk a N) V w (srcG a N Nb φ) x) (C *ᵥ fun m => φ (Sum.inr m))).trans (add_le_add ?_ ?_)
    · exact (Traces.vecNorm_add_le _ _).trans (add_le_add
        ((h.BT_op.2 _).trans (mul_le_mul_of_nonneg_left hl (by positivity)))
        ((h.BT_op.2 _).trans (mul_le_mul_of_nonneg_left hs' (by positivity))))
    · exact (h.C_op.2 _).trans (mul_le_mul_of_nonneg_left hr hC.le)
  refine (add_le_add hs h3).trans ?_
  have h4 := hpow (show 2 ≤ 4 by norm_num)
  have h5 := hpow (show 1 ≤ 4 by norm_num)
  rw [pow_one] at h5
  have e : C₀ ^ 2 * (2 * C₀ ^ 2 * v) = 2 * (C₀ ^ 4 * v) := by ring
  rw [e]
  have h6 := mul_le_mul_of_nonneg_right h4 hv0
  have h7 := mul_le_mul_of_nonneg_right h5 hv0
  nlinarith

end StartData

lemma mainV_sub (a : Ω → ℝ) (N : Matrix Ω Ω ℂ) (Nb : Matrix Ω μ ℂ) (C : Matrix μ μ ℂ) (V : Ω → ℂ) (w : ℝ)
    (φ ψ : Ω ⊕ μ → ℂ) : mainV a N Nb C V w φ - mainV a N Nb C V w ψ = mainV a N Nb C V w (φ - ψ) := by
  have hsrc : srcG a N Nb (φ - ψ) = srcG a N Nb φ - srcG a N Nb ψ := by
    unfold srcG
    have e1 : (fun x => (φ - ψ) (Sum.inl x)) = (fun x => φ (Sum.inl x)) - fun x => ψ (Sum.inl x) := rfl
    have e2 : (fun x => (φ - ψ) (Sum.inr x)) = (fun x => φ (Sum.inr x)) - fun x => ψ (Sum.inr x) := rfl
    rw [e1, e2, Matrix.mulVec_sub, Matrix.mulVec_sub]; abel
  have hs : solS (Kk a N) V w (srcG a N Nb (φ - ψ)) = solS (Kk a N) V w (srcG a N Nb φ) -
      solS (Kk a N) V w (srcG a N Nb ψ) := by unfold solS; rw [hsrc, Matrix.mulVec_sub]
  funext i
  rcases i with x | m
  · exact (congrFun hs x).symm
  · simp only [mainV, Pi.sub_apply, hs]
    simp only [Matrix.mulVec, dotProduct]
    rw [sum_mul_sub, sum_mul_sub]
    have h2 : ∑ x, (Bk a Nb)ᵀ m x * (w * V x * (solS (Kk a N) V w (srcG a N Nb φ) x - solS (Kk a N) V w (srcG a N Nb ψ) x)) =
        ∑ x, (Bk a Nb)ᵀ m x * (w * V x * solS (Kk a N) V w (srcG a N Nb φ) x) -
          ∑ x, (Bk a Nb)ᵀ m x * (w * V x * solS (Kk a N) V w (srcG a N Nb ψ) x) := by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring
    rw [h2]; ring

/-- The weight of an output index. -/
def wgt (a : Ω → ℝ) : Ω ⊕ μ → ℝ
  | Sum.inl x => a x
  | Sum.inr _ => 1

/-- **The kernel after the stage**: `K'` on the surviving indices `S'`, `Me` the kernel at the end of the sweep, `τ` the
error of the resets. -/
structure EndData (a a' : Ω → ℝ) (Me K' : Matrix (Ω ⊕ μ) (Ω ⊕ μ) ℂ) (S' : Finset (Ω ⊕ μ)) (C₀ τ : ℝ) : Prop where
  τ0 : 0 ≤ τ
  row : ∀ i ∈ S', ∑ j ∈ S', ‖K' i j‖ ≤ C₀
  close : ∀ i ∈ S', ∑ j ∈ S', ‖K' i j - Me i j‖ ≤ τ
  wgt_le : ∀ i ∈ S', |wgt a' i| ≤ C₀
  wgt_close : ∀ i ∈ S', |wgt a' i - wgt a i| ≤ τ

/-- The image of a test after the stage. -/
def endV (a' : Ω → ℝ) (K' : Matrix (Ω ⊕ μ) (Ω ⊕ μ) ℂ) (S' : Finset (Ω ⊕ μ)) (φ : Ω ⊕ μ → ℂ) (i : Ω ⊕ μ) : ℂ :=
  if i ∈ S' then wgt a' i * ∑ j ∈ S', K' i j * (wgt a' j * φ j) else 0

/-- The indices which are live before the sweep. -/
structure LiveData (N : Matrix Ω Ω ℂ) (Nb : Matrix Ω μ ℂ) (C : Matrix μ μ ℂ) (A : Finset Ω) (S₀ : Finset (Ω ⊕ μ)) :
    Prop where
  inl : ∀ x, Sum.inl x ∈ S₀ ↔ x ∈ A
  Nb_zero : ∀ x m, Sum.inr m ∉ S₀ → Nb x m = 0
  C_zero : ∀ m m', Sum.inr m ∉ S₀ ∨ Sum.inr m' ∉ S₀ → C m m' = 0

lemma mainV_congr {N : Matrix Ω Ω ℂ} {Nb : Matrix Ω μ ℂ} {C : Matrix μ μ ℂ} {A : Finset Ω} {S₀ : Finset (Ω ⊕ μ)}
    (h : LiveData N Nb C A S₀) {a : Ω → ℝ} (ha : ∀ x ∉ A, a x = 0) (V : Ω → ℂ) (w : ℝ) {φ ψ : Ω ⊕ μ → ℂ}
    (he : ∀ i ∈ S₀, φ i = ψ i) : mainV a N Nb C V w φ = mainV a N Nb C V w ψ := by
  have h1 : Kk a N *ᵥ (fun x => φ (Sum.inl x)) = Kk a N *ᵥ fun x => ψ (Sum.inl x) := by
    funext x
    refine mulVec_congr' fun y => ?_
    by_cases hy : y ∈ A
    · rw [he _ ((h.inl y).2 hy)]
    · unfold Kk; rw [ha y hy]; simp
  have h2 : Bk a Nb *ᵥ (fun m => φ (Sum.inr m)) = Bk a Nb *ᵥ fun m => ψ (Sum.inr m) := by
    funext x
    refine mulVec_congr' fun m => ?_
    by_cases hm : (Sum.inr m : Ω ⊕ μ) ∈ S₀
    · rw [he _ hm]
    · unfold Bk; rw [h.Nb_zero x m hm]; simp
  have h3 : (Bk a Nb)ᵀ *ᵥ (fun x => φ (Sum.inl x)) = (Bk a Nb)ᵀ *ᵥ fun x => ψ (Sum.inl x) := by
    funext m
    refine mulVec_congr' fun y => ?_
    by_cases hy : y ∈ A
    · rw [he _ ((h.inl y).2 hy)]
    · rw [Matrix.transpose_apply]; unfold Bk; rw [ha y hy]; simp
  have h4 : C *ᵥ (fun m => φ (Sum.inr m)) = C *ᵥ fun m => ψ (Sum.inr m) := by
    funext m
    refine mulVec_congr' fun m' => ?_
    by_cases hm : (Sum.inr m' : Ω ⊕ μ) ∈ S₀
    · rw [he _ hm]
    · rw [h.C_zero m m' (Or.inr hm)]; simp
  have h5 : srcG a N Nb φ = srcG a N Nb ψ := by unfold srcG; rw [h1, h2]
  funext i
  rcases i with x | m
  · simp only [mainV, h5]
  · simp only [mainV, h5, h3, h4]

lemma mainV_dead {N : Matrix Ω Ω ℂ} {Nb : Matrix Ω μ ℂ} {C : Matrix μ μ ℂ} {A : Finset Ω} {S₀ : Finset (Ω ⊕ μ)}
    {V : Ω → ℂ} {w C₀ : ℝ} {p a : Ω → ℝ} (h : LiveData N Nb C A S₀) (h0 : StartData a N Nb C A V w p C₀)
    (φ : Ω ⊕ μ → ℂ) {i : Ω ⊕ μ} (hi : i ∉ S₀) : mainV a N Nb C V w φ i = 0 := by
  rcases i with x | m
  · have hx : x ∉ A := fun hA => hi ((h.inl x).2 hA)
    change solS (Kk a N) V w (srcG a N Nb φ) x = 0
    rw [(h0.sol _).1 x]
    have h1 : ∀ y : Ω → ℂ, (Kk a N *ᵥ y) x = 0 := fun y =>
      mulVec_zero' fun z => by unfold Kk; rw [h0.a_zero x hx]; simp
    have h2 : ∀ y : μ → ℂ, (Bk a Nb *ᵥ y) x = 0 := fun y =>
      mulVec_zero' fun z => by unfold Bk; rw [h0.a_zero x hx]; simp
    unfold srcG
    rw [h1, Pi.add_apply, h1, h2]; simp
  · have h1 : ∀ y : Ω → ℂ, ((Bk a Nb)ᵀ *ᵥ y) m = 0 := fun y =>
      mulVec_zero' fun z => by rw [Matrix.transpose_apply]; unfold Bk; rw [h.Nb_zero z m hi]; simp
    have h2 : ∀ y : μ → ℂ, (C *ᵥ y) m = 0 := fun y =>
      mulVec_zero' fun z => by rw [h.C_zero m z (Or.inl hi)]; simp
    simp only [mainV, h1, h2, add_zero]

/-- The test cut to the surviving indices. -/
def cutT (S' : Finset (Ω ⊕ μ)) (φ : Ω ⊕ μ → ℂ) (i : Ω ⊕ μ) : ℂ := if i ∈ S' then φ i else 0

/-- The test on the stacked index set. -/
def tstV (a : Ω → ℝ) (φ : Ω ⊕ μ → ℂ) : Stk Ω μ → ℂ := testV a (fun x => φ (Sum.inl x)) fun m => φ (Sum.inr m)

lemma tstV_inr (a : Ω → ℝ) (φ : Ω ⊕ μ → ℂ) (i : Ω ⊕ μ) : tstV a φ (Sum.inr i) = wgt a i * φ i := by
  rcases i with x | m <;> simp [tstV, testV, wgt]

/-- **The deterministic estimate.** `S₀ \ S'` are the indices which are lost during the stage. -/
theorem det_end {n : ℕ} {D : SweepData (Stk Ω μ) n} {N : Matrix Ω Ω ℂ} {Nb : Matrix Ω μ ℂ} {C : Matrix μ μ ℂ}
    {A Pv : Finset Ω} {a a' p : Ω → ℝ} {θs V : Ω → ℂ} {w ε C₀ τ : ℝ} {K' : Matrix (Ω ⊕ μ) (Ω ⊕ μ) ℂ}
    {S₀ S' : Finset (Ω ⊕ μ)} (hB : SweepBlocks D N Nb C A Pv a θs V w ε C₀) (h0 : StartData a N Nb C A V w p C₀)
    (hL : LiveData N Nb C A S₀) (hE : EndData a a' (fun i j => D.M n (Sum.inr i) (Sum.inr j)) K' S' C₀ τ)
    (hS : ∀ i ∈ S', (Sum.inr i : Stk Ω μ) ∈ D.S n) (hS0 : S' ⊆ S₀)
    (hPv : ∀ x ∈ A, x ∉ Pv → (Sum.inl x : Ω ⊕ μ) ∉ S') (φ : Ω ⊕ μ → ℂ) (hφ : ∀ i, ‖φ i‖ ≤ 1)
    (hsup : ∀ x, ‖(a x : ℂ) * ∑ l, D.M 0 (bit x) l * D.ext (tstV a (cutT S' φ)) l‖ ≤ C₀) :
    vecNorm (endV a' K' S' φ - mainV a N Nb C V w φ) ≤ 20 * C₀ ^ 7 * (Real.sqrt (Fintype.card (Ω ⊕ μ)) * (τ + ε) +
      vecNorm (D.Jtot *ᵥ D.ext (tstV a (cutT S' φ))) + Real.sqrt (S₀ \ S').card) := by
  have hC := h0.pos
  have hC1 := h0.one
  have hw0 := h0.w0
  have hw1 := h0.w1
  have hτ := hE.τ0
  have hε := hB.ε0
  set φ' := cutT S' φ with hφ'
  set u := D.ext (tstV a φ') with hu
  set j₀ := vecNorm (D.Jtot *ᵥ u) with hj
  set R := Real.sqrt ((S₀ \ S').card : ℝ) with hR
  set M := Real.sqrt (Fintype.card (Ω ⊕ μ)) with hM
  have hj0 : 0 ≤ j₀ := Traces.vecNorm_nonneg _
  have hR0 : 0 ≤ R := Real.sqrt_nonneg _
  have hM0 : 0 ≤ M := Real.sqrt_nonneg _
  have hφ1 : ∀ i, ‖φ' i‖ ≤ 1 := fun i => by
    simp only [hφ', cutT]; split_ifs
    · exact hφ i
    · rw [norm_zero]; exact zero_le_one
  have hwgt : ∀ i : Ω ⊕ μ, |wgt a i| ≤ C₀ := fun i => by
    rcases i with x | m
    · change |a x| ≤ _; rw [abs_of_nonneg (h0.a_nn x)]; exact h0.a_le x
    · change |(1 : ℝ)| ≤ _; rw [abs_one]; exact hC1
  -- the kernel at the end of the sweep on the test
  have hout : ∀ i : Ω ⊕ μ, outV D (tstV a φ') (Sum.inr i) =
      ∑ j ∈ S', D.M n (Sum.inr i) (Sum.inr j) * (wgt a j * φ j) := fun i => by
    unfold outV
    have e1 : ∑ l ∈ D.S n, D.M n (Sum.inr i) l * tstV a φ' l = ∑ l, D.M n (Sum.inr i) l * tstV a φ' l := by
      refine Finset.sum_subset (Finset.subset_univ _) fun l _ hl => ?_
      rcases l with x | j
      · simp [tstV, testV]
      · have : j ∉ S' := fun hj => hl (hS j hj)
        rw [tstV_inr]; simp [hφ', cutT, this]
    rw [e1, Fintype.sum_sum_type]
    have e2 : ∑ x, D.M n (Sum.inr i) (Sum.inl x) * tstV a φ' (Sum.inl x) = 0 :=
      Finset.sum_eq_zero fun x _ => by simp [tstV, testV]
    rw [e2, zero_add, ← Finset.sum_subset (Finset.subset_univ S')]
    · exact Finset.sum_congr rfl fun j hj => by rw [tstV_inr]; simp [hφ', cutT, hj]
    · intro j _ hj; rw [tstV_inr]; simp [hφ', cutT, hj]
  -- the block formula
  obtain ⟨-, hb1, hb2⟩ := block_formula hB h0.K_op h0.BT_op (by linarith) (fun x => φ' (Sum.inl x)) (fun m => φ' (Sum.inr m))
    (Bs := C₀) (fun x hx => by
      have : Sum.inl x ∉ S' := fun hc => hx (hS _ hc)
      simp [hφ', cutT, this]) (fun m hm => by
      have : Sum.inr m ∉ S' := fun hc => hm (hS _ hc)
      simp [hφ', cutT, this]) hsup
  set E := ε * (Real.sqrt (Fintype.card Ω) * C₀) + C₀ * j₀ + w * (Real.sqrt ((A \ Pv).card) * C₀) with hEd
  have hE0 : 0 ≤ E := by positivity
  have hEle : E ≤ C₀ * (M * ε + j₀ + R) := by
    have e1 : Real.sqrt (Fintype.card Ω) ≤ M := Real.sqrt_le_sqrt (by
      rw [Fintype.card_sum]; push_cast; exact le_add_of_nonneg_right (Nat.cast_nonneg _))
    have e2 : Real.sqrt ((A \ Pv).card) ≤ R := Real.sqrt_le_sqrt (by
      norm_cast
      refine Finset.card_le_card_of_injOn (fun x => (Sum.inl x : Ω ⊕ μ)) (fun x hx => ?_) fun x _ y _ hxy => Sum.inl.inj hxy
      obtain ⟨h1, h2⟩ := Finset.mem_sdiff.1 (Finset.mem_coe.1 hx)
      exact Finset.mem_coe.2 (Finset.mem_sdiff.2 ⟨(hL.inl x).2 h1, hPv x h1 h2⟩))
    have e3 : w * (Real.sqrt ((A \ Pv).card) * C₀) ≤ 1 * (R * C₀) :=
      mul_le_mul (by linarith) (mul_le_mul_of_nonneg_right e2 hC.le) (by positivity) zero_le_one
    have e4 : ε * (Real.sqrt (Fintype.card Ω) * C₀) ≤ ε * (M * C₀) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right e1 hC.le) hε
    rw [hEd]; nlinarith
  have hinv : (1 - w * 2)⁻¹ ≤ 2 := by rw [inv_le_comm₀ (by linarith) two_pos]; linarith
  have hinv0 : 0 ≤ (1 - w * 2)⁻¹ := inv_nonneg.2 (by linarith)
  -- the five parts
  let T₁ : Ω ⊕ μ → ℂ := fun i => if i ∈ S' then wgt a' i * ∑ j ∈ S', K' i j * (wgt a' j * φ j) -
    wgt a i * ∑ j ∈ S', D.M n (Sum.inr i) (Sum.inr j) * (wgt a j * φ j) else 0
  let T₂ : Ω ⊕ μ → ℂ := fun i => if i ∈ S' then wgt a i * outV D (tstV a φ') (Sum.inr i) - mainV a N Nb C V w φ' i -
    wgt a i * (D.Jtot *ᵥ u) (Sum.inr i) else 0
  let T₃ : Ω ⊕ μ → ℂ := fun i => if i ∈ S' then wgt a i * (D.Jtot *ᵥ u) (Sum.inr i) else 0
  let T₄ : Ω ⊕ μ → ℂ := fun i => if i ∈ S' then mainV a N Nb C V w (φ' - cutT S₀ φ) i else 0
  let T₅ : Ω ⊕ μ → ℂ := fun i => if i ∈ S' then 0 else -mainV a N Nb C V w φ i
  have hdec : endV a' K' S' φ - mainV a N Nb C V w φ = T₁ + T₂ + T₃ + T₄ + T₅ := by
    have hφ0 : mainV a N Nb C V w φ = mainV a N Nb C V w (cutT S₀ φ) :=
      mainV_congr hL h0.a_zero V w fun i hi => by simp [cutT, hi]
    funext i
    simp only [Pi.add_apply, Pi.sub_apply, endV, T₁, T₂, T₃, T₄, T₅]
    by_cases hi : i ∈ S'
    · simp only [hi, ↓reduceIte]
      rw [hout i, ← mainV_sub, ← hφ0, Pi.sub_apply]; ring
    · simp only [hi, ↓reduceIte]; ring
  have h1 : vecNorm T₁ ≤ M * (3 * C₀ ^ 2 * τ) := by
    refine (vecNorm_card Finset.univ T₁ (c := 3 * C₀ ^ 2 * τ) (by positivity) (fun i _ => ?_) fun i hi => absurd (Finset.mem_univ i) hi).trans
      (le_of_eq (by rw [Finset.card_univ]))
    simp only [T₁]
    split_ifs with hi
    swap
    · rw [norm_zero]; positivity
    have e : (wgt a' i : ℂ) * ∑ j ∈ S', K' i j * (wgt a' j * φ j) -
        wgt a i * ∑ j ∈ S', D.M n (Sum.inr i) (Sum.inr j) * (wgt a j * φ j) =
        ((wgt a' i - wgt a i : ℝ) : ℂ) * ∑ j ∈ S', K' i j * (wgt a' j * φ j) +
        wgt a i * ∑ j ∈ S', K' i j * (((wgt a' j - wgt a j : ℝ) : ℂ) * φ j) +
        wgt a i * ∑ j ∈ S', (K' i j - D.M n (Sum.inr i) (Sum.inr j)) * (wgt a j * φ j) := by
      push_cast
      have e1 : ∑ j ∈ S', K' i j * (wgt a' j * φ j) = ∑ j ∈ S', K' i j * (((wgt a' j : ℂ) - wgt a j) * φ j) +
          ∑ j ∈ S', (K' i j - D.M n (Sum.inr i) (Sum.inr j)) * (wgt a j * φ j) +
          ∑ j ∈ S', D.M n (Sum.inr i) (Sum.inr j) * (wgt a j * φ j) := by
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun _ _ => by ring
      rw [e1]; ring
    have hb : ∀ (X : Matrix (Ω ⊕ μ) (Ω ⊕ μ) ℂ) (y : Ω ⊕ μ → ℝ) (c₁ c₂ : ℝ), 0 ≤ c₂ → (∑ j ∈ S', ‖X i j‖ ≤ c₁) →
        (∀ j ∈ S', |y j| ≤ c₂) → ‖∑ j ∈ S', X i j * ((y j : ℂ) * φ j)‖ ≤ c₁ * c₂ := fun X y c₁ c₂ hc h1 h2 => by
      refine (norm_sum_le _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_right h1 hc))
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun j hj => ?_
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      exact (mul_le_mul (h2 j hj) (hφ j) (norm_nonneg _) hc).trans_eq (mul_one _)
    have g1 := hb K' (wgt a') C₀ C₀ hC.le (hE.row i hi) hE.wgt_le
    have g2 := hb K' (fun j => wgt a' j - wgt a j) C₀ τ hτ (hE.row i hi) hE.wgt_close
    have g3 := hb (fun i j => K' i j - D.M n (Sum.inr i) (Sum.inr j)) (wgt a) τ C₀ hC.le (hE.close i hi) fun j _ => hwgt j
    rw [e]
    refine norm_add₃_le.trans ?_
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
    have k1 := mul_le_mul (hE.wgt_close i hi) g1 (norm_nonneg _) hτ
    have k2 := mul_le_mul (hwgt i) g2 (norm_nonneg _) hC.le
    have k3 := mul_le_mul (hwgt i) g3 (norm_nonneg _) hC.le
    calc _ ≤ τ * (C₀ * C₀) + C₀ * (C₀ * τ) + C₀ * (τ * C₀) := add_le_add (add_le_add k1 k2) k3
      _ = _ := by ring
  have h2 : vecNorm T₂ ≤ 6 * C₀ ^ 2 * E := by
    have g1 : vecNorm (fun x => T₂ (Sum.inl x)) ≤ 2 * (2 * E) := by
      refine (vecNorm_mono fun x => ?_).trans (hb1.trans ((mul_le_mul_of_nonneg_right hinv (by positivity)).trans_eq
        rfl))
      simp only [T₂]
      split_ifs with hx hx'
      · exact le_of_eq (congrArg _ rfl)
      · exact absurd (hS _ hx) hx'
      · rw [norm_zero]; exact norm_nonneg _
      · exact le_rfl
    have g2 : vecNorm (fun m => T₂ (Sum.inr m)) ≤ C₀ ^ 2 * (2 * E) := by
      refine (vecNorm_mono fun m => ?_).trans (hb2.trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)))
      · simp only [T₂]
        split_ifs with hx hx'
        · refine le_of_eq (congrArg _ ?_)
          simp only [wgt, Complex.ofReal_one, one_mul]; rfl
        · exact absurd (hS _ hx) hx'
        · rw [norm_zero]; exact norm_nonneg _
        · exact le_rfl
      · have k1 : w * ((1 - w * 2)⁻¹ * (2 * E)) ≤ 1 / 4 * (2 * (2 * E)) :=
          mul_le_mul hw1 (mul_le_mul_of_nonneg_right hinv (by positivity)) (by positivity) (by norm_num)
        change w * ((1 - w * 2)⁻¹ * (2 * E)) + E ≤ 2 * E
        linarith
    refine (vecNorm_sum_le _).trans ((add_le_add g1 g2).trans ?_)
    nlinarith [one_le_pow₀ hC1 (n := 2)]
  have h3 : vecNorm T₃ ≤ C₀ * j₀ := by
    refine (vecNorm_le_mul hC.le (w := fun i => (D.Jtot *ᵥ u) (Sum.inr i)) fun i => ?_).trans
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) hC.le)
    · simp only [T₃]
      split_ifs
      · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (hwgt i) (norm_nonneg _)
      · rw [norm_zero]; positivity
    · unfold vecNormSq
      rw [Fintype.sum_sum_type (f := fun i : Stk Ω μ => ‖(D.Jtot *ᵥ u) i‖ ^ 2)]
      exact le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have h4 : vecNorm T₄ ≤ 10 * C₀ ^ 4 * R := by
    refine (vecNorm_mono (w := mainV a N Nb C V w (φ' - cutT S₀ φ)) fun i => ?_).trans ((h0.mainV_norm _).trans
      (mul_le_mul_of_nonneg_left ?_ (by positivity)))
    · simp only [T₄]; split_ifs
      · exact le_rfl
      · rw [norm_zero]; exact norm_nonneg _
    · refine (vecNorm_card (S₀ \ S') _ zero_le_one (fun i hi => ?_) fun i hi => ?_).trans_eq (mul_one _)
      · obtain ⟨k1, k2⟩ := Finset.mem_sdiff.1 hi
        simp only [Pi.sub_apply, hφ', cutT, k1, k2, ↓reduceIte, zero_sub, norm_neg]; exact hφ i
      · rw [Finset.mem_sdiff, not_and_not_right] at hi
        simp only [Pi.sub_apply, hφ', cutT]
        by_cases k1 : i ∈ S₀
        · simp [k1, hi k1]
        · have k2 : i ∉ S' := fun hc => k1 (hS0 hc)
          simp [k1, k2]
  have h5 : vecNorm T₅ ≤ R * (3 * C₀ ^ 7) := by
    refine vecNorm_card (S₀ \ S') T₅ (by positivity) (fun i hi => ?_) fun i hi => ?_
    · simp only [T₅, (Finset.mem_sdiff.1 hi).2, ↓reduceIte, norm_neg]; exact h0.mainV_sup hφ i
    · rw [Finset.mem_sdiff, not_and_not_right] at hi
      simp only [T₅]
      split_ifs with k1
      · rfl
      · rw [mainV_dead hL h0 φ fun hc => k1 (hi hc), neg_zero]
  rw [hdec]
  have hpow : ∀ {j k : ℕ}, j ≤ k → C₀ ^ j ≤ C₀ ^ k := fun hjk => pow_le_pow_right₀ hC1 hjk
  have p2 := hpow (show 2 ≤ 7 by norm_num)
  have p3 := hpow (show 3 ≤ 7 by norm_num)
  have p1 := hpow (show 1 ≤ 7 by norm_num)
  have p4 := hpow (show 4 ≤ 7 by norm_num)
  rw [pow_one] at p1
  have h2' : 6 * C₀ ^ 2 * E ≤ 6 * C₀ ^ 7 * (M * ε + j₀ + R) :=
    calc _ ≤ 6 * C₀ ^ 2 * (C₀ * (M * ε + j₀ + R)) := mul_le_mul_of_nonneg_left hEle (by positivity)
      _ = 6 * C₀ ^ 3 * (M * ε + j₀ + R) := by ring
      _ ≤ _ := by gcongr
  have h1' : M * (3 * C₀ ^ 2 * τ) ≤ 3 * C₀ ^ 7 * (M * τ) :=
    calc _ = 3 * C₀ ^ 2 * (M * τ) := by ring
      _ ≤ _ := by gcongr
  have h3' : C₀ * j₀ ≤ C₀ ^ 7 * j₀ := mul_le_mul_of_nonneg_right p1 hj0
  have h4' : 10 * C₀ ^ 4 * R ≤ 10 * C₀ ^ 7 * R := by gcongr
  have hsum : vecNorm (T₁ + T₂ + T₃ + T₄ + T₅) ≤ vecNorm T₁ + vecNorm T₂ + vecNorm T₃ + vecNorm T₄ + vecNorm T₅ :=
    (Traces.vecNorm_add_le _ _).trans (add_le_add ((Traces.vecNorm_add_le _ _).trans (add_le_add
      ((Traces.vecNorm_add_le _ _).trans (add_le_add (Traces.vecNorm_add_le _ _) le_rfl)) le_rfl)) le_rfl)
  have q1 : 0 ≤ C₀ ^ 7 * (M * τ) := by positivity
  have q2 : 0 ≤ C₀ ^ 7 * (M * ε) := by positivity
  have q3 : 0 ≤ C₀ ^ 7 * j₀ := by positivity
  have q4 : 0 ≤ C₀ ^ 7 * R := by positivity
  have hfin : 20 * C₀ ^ 7 * (M * (τ + ε) + j₀ + R) =
      20 * (C₀ ^ 7 * (M * τ)) + 20 * (C₀ ^ 7 * (M * ε)) + 20 * (C₀ ^ 7 * j₀) + 20 * (C₀ ^ 7 * R) := by ring
  rw [hfin]
  have h2'' : 6 * C₀ ^ 7 * (M * ε + j₀ + R) = 6 * (C₀ ^ 7 * (M * ε)) + 6 * (C₀ ^ 7 * j₀) + 6 * (C₀ ^ 7 * R) := by ring
  linarith

end

end Anderson3D.AugSweep
