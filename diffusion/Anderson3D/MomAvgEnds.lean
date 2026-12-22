import Anderson3D.MomAvgEnergy

/-!
# Step 27: end points

* `op_schur`: Schur's test for a matrix that need not be symmetric.
* `Local G P d A F B w`: every row `x` of the resolvent `G` with `x ∈ F` is a combination, with total weight at most `B`, of rows
  `b ∈ P` at distance at most `w` from `x`; valid for all columns farther than `w`.
* `ends_gd`: a cross block of `t G` with ends in `F` against the block of the compressed resolvent.
-/

set_option linter.unusedSectionVars false

namespace Anderson3D.Msd

open Finset Matrix AndersonTools.Traces
open scoped BigOperators ComplexOrder

noncomputable section

variable {n : Type*} [Fintype n] [DecidableEq n]

lemma op_schur {A : Matrix n n ℂ} {a : ℝ} (ha : 0 ≤ a) (hr : ∀ i, ∑ j, ‖A i j‖ ≤ a) (hc : ∀ j, ∑ i, ‖A i j‖ ≤ a) : OpNormLe A a := by
  rw [opNormLe_iff_sq _ ha]
  intro v
  unfold vecNormSq
  have h1 : ∀ i, ‖(A *ᵥ v) i‖ ^ 2 ≤ a * ∑ j, ‖A i j‖ * ‖v j‖ ^ 2 := fun i => by
    have h2 : ‖(A *ᵥ v) i‖ ≤ ∑ j, ‖A i j‖ * ‖v j‖ := by
      refine (norm_sum_le _ _).trans (le_of_eq (sum_congr rfl fun j _ => norm_mul _ _))
    have h4 : (∑ j, ‖A i j‖ * ‖v j‖) ^ 2 ≤ (∑ j, ‖A i j‖) * ∑ j, ‖A i j‖ * ‖v j‖ ^ 2 := by
      have h5 := sum_mul_sq_le_sq_mul_sq univ (fun j => Real.sqrt ‖A i j‖) (fun j => Real.sqrt ‖A i j‖ * ‖v j‖)
      have e1 : ∀ j, Real.sqrt ‖A i j‖ * (Real.sqrt ‖A i j‖ * ‖v j‖) = ‖A i j‖ * ‖v j‖ := fun j => by
        rw [← mul_assoc, Real.mul_self_sqrt (norm_nonneg _)]
      simp only [e1, mul_pow, Real.sq_sqrt (norm_nonneg _)] at h5
      exact h5
    refine (pow_le_pow_left₀ (norm_nonneg _) h2 2).trans (h4.trans ?_)
    exact mul_le_mul_of_nonneg_right (hr i) (sum_nonneg fun j _ => by positivity)
  refine (sum_le_sum fun i _ => h1 i).trans ?_
  rw [← mul_sum, sum_comm, pow_two, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ ha
  rw [mul_sum]
  refine sum_le_sum fun j _ => ?_
  rw [← sum_mul]
  exact mul_le_mul_of_nonneg_right (hc j) (sq_nonneg _)

/-- Rows of `G` at the sites of `F` through rows at sites of `P`. -/
structure Local (G : Matrix n n ℂ) (P : Finset n) (d : n → n → ℕ) (A : Matrix n n ℂ) (F : Finset n) (B : ℝ) (w : ℕ) : Prop where
  supp : ∀ x b, A x b ≠ 0 → b ∈ P ∧ d x b ≤ w
  eq : ∀ x ∈ F, ∀ l, w < d x l → G x l = ∑ b, A x b * G b l
  row : ∀ x, ∑ b, ‖A x b‖ ≤ B
  col : ∀ b, ∑ x, ‖A x b‖ ≤ B

/-- **Ends in `F`.** `I`, `J` contain the sites of `P` near `X₁`, `X₂`. -/
theorem ends_gd {G : Matrix n n ℂ} (hsym : Gᵀ = G) {H : Matrix n n ℂ} {P F : Finset n} {d : n → n → ℕ} {t : ℝ} {z : ℂ}
    (hG : G = (H - z • 1)⁻¹) (hop : OpNormLe ((t : ℂ) • G) 1) {A : Matrix n n ℂ} {B : ℝ} {w : ℕ} (hB : 0 ≤ B)
    (hA : Local G P d A F B w) {X₁ X₂ I J : Finset n} (h1 : X₁ ⊆ F) (h2 : X₂ ⊆ F) (hIP : I ⊆ P) (hJP : J ⊆ P)
    (hI : ∀ x ∈ X₁, ∀ b ∈ P, d x b ≤ w → b ∈ I) (hJ : ∀ x ∈ X₂, ∀ b ∈ P, d x b ≤ w → b ∈ J)
    (hfar : ∀ x ∈ X₁, ∀ l ∈ X₂, w < d x l) (hfar2 : ∀ l ∈ X₂, ∀ b ∈ I, w < d l b) :
    ∑ x ∈ X₁, ∑ l ∈ X₂, t ^ 2 * ‖G x l‖ ^ 2 ≤
      2 * gd (((B * B : ℝ) : ℂ) • (projMat I * cz H P t z * projMat J)) := by
  set R := (t : ℂ) • (projMat X₁ * G * projMat X₂) with hR
  set U := projMat X₁ * A with hU
  set W := (projMat X₂ * A)ᵀ with hW
  have hsy : ∀ a b, G a b = G b a := fun a b => congrFun (congrFun hsym b) a
  have eU : ∀ x b, U x b = if x ∈ X₁ then A x b else 0 := fun x b => by
    simp only [hU, projMat, Matrix.diagonal_mul]; split_ifs <;> simp
  have eW : ∀ b l, W b l = if l ∈ X₂ then A l b else 0 := fun b l => by
    simp only [hW, projMat, Matrix.transpose_apply, Matrix.diagonal_mul]; split_ifs <;> simp
  have eR : ∀ x l, R x l = if x ∈ X₁ ∧ l ∈ X₂ then (t : ℂ) * G x l else 0 := fun x l => by
    simp only [hR, projMat, Matrix.smul_apply, Matrix.mul_diagonal, Matrix.diagonal_mul, smul_eq_mul]
    by_cases a : x ∈ X₁ <;> by_cases b : l ∈ X₂ <;> simp [a, b]
  have eC : ∀ b b', (projMat I * cz H P t z * projMat J) b b' = if b ∈ I ∧ b' ∈ J then (t : ℂ) * G b b' else 0 := fun b b' => by
    simp only [cz, ← hG, projMat, Matrix.smul_apply, Matrix.mul_diagonal, Matrix.diagonal_mul, smul_eq_mul]
    by_cases a : b ∈ I <;> by_cases c : b' ∈ J <;> simp [a, c]
    simp [hIP a, hJP c]
  have key : R = U * (projMat I * cz H P t z * projMat J) * W := by
    funext x l
    rw [eR, Matrix.mul_apply]
    simp only [Matrix.mul_apply (M := U), eC, eU, eW]
    by_cases hx : x ∈ X₁
    · by_cases hl : l ∈ X₂
      · rw [ite_eq_left ⟨hx, hl⟩, hA.eq x (h1 hx) l (hfar x hx l hl), mul_sum]
        have e1 : ∀ b, (t : ℂ) * (A x b * G b l) = ∑ b', A x b * (if b ∈ I ∧ b' ∈ J then (t : ℂ) * G b b' else 0) * A l b' := fun b => by
          by_cases hb : A x b = 0
          · simp [hb]
          · obtain ⟨p1, p2⟩ := hA.supp x b hb
            have hbI := hI x hx b p1 p2
            rw [hsy b l, hA.eq l (h2 hl) b (hfar2 l hl b hbI), mul_sum, mul_sum]
            refine sum_congr rfl fun b' _ => ?_
            by_cases hb' : A l b' = 0
            · simp [hb']
            · obtain ⟨p3, p4⟩ := hA.supp l b' hb'
              rw [ite_eq_left ⟨hbI, hJ l hl b' p3 p4⟩, hsy b' b]; ring
        rw [sum_congr rfl fun b _ => e1 b, sum_comm]
        refine sum_congr rfl fun b' _ => ?_
        rw [sum_mul]
        exact sum_congr rfl fun b _ => by simp [hx, hl]
      · simp [hl]
    · simp [hx]
  have hUo : OpNormLe U B := op_schur hB
    (fun i => (sum_le_sum fun j _ => by rw [eU]; split_ifs <;> simp).trans (hA.row i))
    (fun j => (sum_le_sum fun i _ => by rw [eU]; split_ifs <;> simp).trans (hA.col j))
  have hWo : OpNormLe W B := op_schur hB
    (fun i => (sum_le_sum fun j _ => by rw [eW]; split_ifs <;> simp).trans (hA.col i))
    (fun j => (sum_le_sum fun i _ => by rw [eW]; split_ifs <;> simp).trans (hA.row j))
  have hRo : OpNormLe R 1 := by
    have e : R = projMat X₁ * ((t : ℂ) • G) * projMat X₂ := by rw [hR, Matrix.mul_smul, Matrix.smul_mul]
    rw [e]; exact op_block hop X₁ X₂
  refine le_trans (le_of_eq ?_) (hs_ends key hRo hUo hWo)
  unfold hsNormSq
  rw [sum_mem_ite X₁]
  refine sum_congr rfl fun x _ => ?_
  by_cases hx : x ∈ X₁
  · rw [ite_eq_left hx, sum_mem_ite X₂]
    refine sum_congr rfl fun l _ => ?_
    rw [eR]
    by_cases hl : l ∈ X₂
    · rw [ite_eq_left hl, ite_eq_left ⟨hx, hl⟩, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    · simp [hl]
  · simp [eR, hx]

end

end Anderson3D.Msd
