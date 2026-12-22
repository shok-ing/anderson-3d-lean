import Anderson3D.SweepAndCommit
import Anderson3D.TrialUpdates
import Anderson3D.HeatScores

/-!
# The augmented sweep, part 2: the kernels of one record

Section 5.3 of the diffusion paper, for abstract data. `H` is the stacked kernel, symmetric, on a finite
index set `ι`, and `P i y` is its column at the bit of the site `y`. `κ` is the identity (square case) or the complex
conjugation (main case). An update of `H` by `- ∑ c_{yz} P_{iy} P_{lz}` changes `H κ(H)` by multiples of

* `lin y z = P_{iy} P_{lz} κ(H_il)`,
* `quad y y' z z' = P_{iy} κ(P_{iy'}) P_{lz} κ(P_{lz'})`.

`Caps` lists the bounds of the prestate. The results are the maximum (`lin_norm`, `quad_norm`), the sum of squares over
the pivot (`lin_sq`, `quad_sq`), and the mean (`lin_mean`, `quad_mean`), where no power of the size of a cascade occurs.
`diag_gram` is the bound of a multiplier by fourth powers.
-/

namespace Anderson3D.AugSweep

open scoped BigOperators Matrix
open AndersonTools
open AndersonTools.Traces (vecNormSq vecNorm OpNormLe)

noncomputable section

variable {ι Ω : Type*} [Fintype ι] [Fintype Ω]

/-- **Multiplier bound.** `V` bounds the fourth powers of `v` and `G` the rows of the Gram matrix. -/
theorem diag_gram {m n : Type*} [Fintype m] [Fintype n] (T : Matrix m n ℂ) (v : m → ℂ) {V G : ℝ}
    (hG0 : 0 ≤ G) (hV : ∑ i, ‖v i‖ ^ 4 ≤ V) (hG : ∀ i, ∑ l, ‖(T * Tᴴ) i l‖ ^ 2 ≤ G) :
    OpNormLe (fun i l => v i * T i l) (Real.sqrt (Real.sqrt (V * G))) := by
  set B : Matrix m n ℂ := fun i l => v i * T i l with hB
  have hent : ∀ i l, (B * Bᴴ) i l = v i * star (v l) * (T * Tᴴ) i l := fun i l => by
    simp only [Matrix.mul_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    change v i * T i j * star (v l * T l j) = v i * star (v l) * (T i j * star (T l j))
    rw [star_mul']; ring
  have hsym : ∀ i l, ‖(T * Tᴴ) i l‖ = ‖(T * Tᴴ) l i‖ := fun i l => by
    rw [← Matrix.isHermitian_mul_conjTranspose_self T |>.apply i l, norm_star]
  have hsq : Traces.hsNormSq (B * Bᴴ) ≤ V * G := by
    have h1 : Traces.hsNormSq (B * Bᴴ) ≤
        ∑ i, ∑ l, (‖v i‖ ^ 4 * ‖(T * Tᴴ) i l‖ ^ 2 + ‖v l‖ ^ 4 * ‖(T * Tᴴ) l i‖ ^ 2) / 2 := by
      refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun l _ => ?_
      rw [hent, norm_mul, norm_mul, norm_star, ← hsym i l]
      have h2 : (‖v i‖ * ‖v l‖) ^ 2 ≤ (‖v i‖ ^ 4 + ‖v l‖ ^ 4) / 2 := by
        nlinarith [sq_nonneg (‖v i‖ ^ 2 - ‖v l‖ ^ 2)]
      nlinarith [mul_le_mul_of_nonneg_right h2 (sq_nonneg ‖(T * Tᴴ) i l‖)]
    refine h1.trans ?_
    simp_rw [← Finset.sum_div, Finset.sum_add_distrib]
    rw [Finset.sum_comm (f := fun i l => ‖v l‖ ^ 4 * ‖(T * Tᴴ) l i‖ ^ 2), add_self_div_two]
    simp_rw [← Finset.mul_sum]
    calc _ ≤ ∑ i, ‖v i‖ ^ 4 * G := Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hG i) (by positivity)
      _ = (∑ i, ‖v i‖ ^ 4) * G := (Finset.sum_mul _ _ _).symm
      _ ≤ V * G := mul_le_mul_of_nonneg_right hV hG0
  exact Traces.opNormLe_mono (TrialUpdates.opNormLe_sqrt_hsNorm_gram B)
    (Real.sqrt_le_sqrt (Real.sqrt_le_sqrt hsq))

/-- Bounds of the prestate. `a` entries, `R` squares of rows and columns, `V` fourth powers of the columns at bits,
`β` multipliers, `O` operator norm. -/
structure Caps (κ : ℂ →+* ℂ) (P : Matrix ι Ω ℂ) (H : Matrix ι ι ℂ) (a R V β O : ℝ) : Prop where
  iso : ∀ z, ‖κ z‖ = ‖z‖
  inv : ∀ z, κ (κ z) = z
  real : ∀ r : ℝ, κ (r : ℂ) = r
  a0 : 0 ≤ a
  R0 : 0 ≤ R
  V0 : 0 ≤ V
  O0 : 0 ≤ O
  symm : ∀ i l, H i l = H l i
  entry : ∀ i y, ‖P i y‖ ≤ a
  rowP : ∀ i, ∑ y, ‖P i y‖ ^ 2 ≤ R
  colP : ∀ y, ∑ i, ‖P i y‖ ^ 2 ≤ R
  rowH : ∀ i, ∑ l, ‖H i l‖ ^ 2 ≤ R
  col4 : ∀ y, ∑ i, ‖P i y‖ ^ 4 ≤ V
  opP : OpNormLe P O
  mulC : ∀ y, OpNormLe (fun i l => P i y * κ (H i l)) β
  mulR : ∀ i (τ : Ω ≃ Ω), OpNormLe (fun y l => P i (τ y) * P l y) β

/-- The kernel of a linear term. -/
def lin (κ : ℂ →+* ℂ) (P : Matrix ι Ω ℂ) (H : Matrix ι ι ℂ) (y z : Ω) : Matrix ι ι ℂ :=
  fun i l => P i y * P l z * κ (H i l)

/-- The kernel of a quadratic term. -/
def quad (κ : ℂ →+* ℂ) (P : Matrix ι Ω ℂ) (y y' z z' : Ω) : Matrix ι ι ℂ :=
  fun i l => (P i y * κ (P i y')) * (P l z * κ (P l z'))

/-- Cauchy-Schwarz in the form used here. -/
lemma sum_mul_le_of_sq {α : Type*} (s : Finset α) (f g : α → ℝ) {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hf : ∑ x ∈ s, f x ^ 2 ≤ A ^ 2) (hg : ∑ x ∈ s, g x ^ 2 ≤ B ^ 2) : ∑ x ∈ s, f x * g x ≤ A * B := by
  refine le_of_sq_le_sq ((Finset.sum_mul_sq_le_sq_mul_sq s f g).trans ?_) (mul_nonneg hA hB)
  rw [mul_pow]
  exact mul_le_mul hf hg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _)

namespace Caps

variable {κ : ℂ →+* ℂ} {P : Matrix ι Ω ℂ} {H : Matrix ι ι ℂ} {a R V β O : ℝ} (h : Caps κ P H a R V β O)

include h

lemma colH (l : ι) : ∑ i, ‖H i l‖ ^ 2 ≤ R := by
  simp_rw [fun i => h.symm i l]; exact h.rowH l

lemma row_mul (i : ι) (τ τ' : Ω ≃ Ω) : ∑ y, ‖P i (τ y)‖ * ‖P i (τ' y)‖ ≤ R := by
  have hs : ∀ σ : Ω ≃ Ω, ∑ y, ‖P i (σ y)‖ ^ 2 ≤ Real.sqrt R ^ 2 := fun σ => by
    rw [Real.sq_sqrt h.R0, Equiv.sum_comp σ (fun y => ‖P i y‖ ^ 2)]; exact h.rowP i
  exact (sum_mul_le_of_sq _ _ _ (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) (hs τ) (hs τ')).trans_eq
    (Real.mul_self_sqrt h.R0)

lemma col_mul (y y' : Ω) : ∑ i, ‖P i y‖ * ‖P i y'‖ ≤ R := by
  have hs : ∀ y, ∑ i, ‖P i y‖ ^ 2 ≤ Real.sqrt R ^ 2 := fun y => by rw [Real.sq_sqrt h.R0]; exact h.colP y
  exact (sum_mul_le_of_sq _ _ _ (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) (hs y) (hs y')).trans_eq
    (Real.mul_self_sqrt h.R0)

/-- `∑_l |P_lz| |H_il| ≤ R`. -/
lemma mixed (i : ι) (z : Ω) : ∑ l, ‖P l z‖ * ‖H i l‖ ≤ R := by
  exact (sum_mul_le_of_sq _ _ _ (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    (by rw [Real.sq_sqrt h.R0]; exact h.colP z) (by rw [Real.sq_sqrt h.R0]; exact h.rowH i)).trans_eq
    (Real.mul_self_sqrt h.R0)

/-- Maximum of a linear term. -/
theorem lin_norm [DecidableEq ι] (y z : Ω) : OpNormLe (lin κ P H y z) (β * a) := by
  have h1 := Traces.opNormLe_mul (h.mulC y)
    (Traces.opNormLe_diagonal (fun l => P l z) h.a0 fun l => h.entry l z)
  convert h1 using 1
  ext i l
  refine Eq.trans ?_ (Matrix.mul_diagonal (fun l => P l z) (fun i l => P i y * κ (H i l) : Matrix ι ι ℂ) i l).symm
  change P i y * P l z * κ (H i l) = P i y * κ (H i l) * P l z
  ring

lemma col_sq_mul (y y' : Ω) : vecNormSq (fun i => P i y * κ (P i y')) ≤ V := by
  have h1 : vecNormSq (fun i => P i y * κ (P i y')) ≤ ∑ i, (‖P i y‖ ^ 4 + ‖P i y'‖ ^ 4) / 2 := by
    refine Finset.sum_le_sum fun i _ => ?_
    rw [norm_mul, h.iso]
    nlinarith [sq_nonneg (‖P i y‖ ^ 2 - ‖P i y'‖ ^ 2)]
  refine h1.trans ?_
  rw [← Finset.sum_div, Finset.sum_add_distrib]
  linarith [h.col4 y, h.col4 y']

/-- Maximum of a quadratic term. -/
theorem quad_norm (y y' z z' : Ω) : OpNormLe (quad κ P y y' z z') V := by
  have h1 := HeatScores.opNormLe_outerProd (fun i => P i y * κ (P i y')) (fun l => P l z * κ (P l z'))
  refine Traces.opNormLe_mono h1 ?_
  have h2 : ∀ y y', vecNorm (fun i => P i y * κ (P i y')) ≤ Real.sqrt V := fun y y' =>
    Real.sqrt_le_sqrt (h.col_sq_mul y y')
  exact (mul_le_mul (h2 y y') (h2 z z') (Traces.vecNorm_nonneg _) (Real.sqrt_nonneg _)).trans_eq
    (Real.mul_self_sqrt h.V0)

/-- **Sum of squares of the linear terms over the pivot.** -/
theorem lin_sq (τ τ' : Ω ≃ Ω) (f : ι → ℂ) :
    ∑ y, vecNormSq (lin κ P H (τ y) (τ' y) *ᵥ f) ≤ β ^ 2 * R * vecNormSq f := by
  unfold vecNormSq
  rw [Finset.sum_comm]
  have hrow : ∀ i, ∑ y, ‖(lin κ P H (τ y) (τ' y) *ᵥ f) i‖ ^ 2 ≤ β ^ 2 * ∑ l, ‖H i l‖ ^ 2 * ‖f l‖ ^ 2 := fun i => by
    have h1 := h.mulR i (τ'.symm.trans τ)
    have h2 := (Traces.opNormLe_iff_sq _ h1.1).1 h1 (fun l => κ (H i l) * f l)
    unfold vecNormSq at h2
    rw [← Equiv.sum_comp τ'] at h2
    refine (le_of_eq ?_).trans (h2.trans (le_of_eq ?_))
    · refine Finset.sum_congr rfl fun y _ => ?_
      congr 2
      simp only [Matrix.mulVec, dotProduct, lin, Equiv.trans_apply, Equiv.symm_apply_apply]
      exact Finset.sum_congr rfl fun l _ => by ring
    · simp_rw [norm_mul, h.iso, mul_pow]
  refine (Finset.sum_le_sum fun i _ => hrow i).trans ?_
  rw [← Finset.mul_sum, Finset.sum_comm, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun l _ => ?_
  rw [← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right (h.colH l) (sq_nonneg _)

/-- **Sum of squares of the quadratic terms over the pivot.** -/
theorem quad_sq (τ₁ τ₂ τ₃ τ₄ : Ω ≃ Ω) (f : ι → ℂ) :
    ∑ y, vecNormSq (quad κ P (τ₁ y) (τ₂ y) (τ₃ y) (τ₄ y) *ᵥ f) ≤ V * R ^ 2 * vecNormSq f := by
  have hop : OpNormLe (fun y l => P l (τ₃ y) * κ (P l (τ₄ y))) R := by
    have h1 := SweepCommit.schur_test_opNorm (fun y l => P l (τ₃ y) * κ (P l (τ₄ y))) h.R0 h.R0
      (fun y => by simp_rw [norm_mul, h.iso]; exact h.col_mul _ _)
      (fun l => by simp_rw [norm_mul, h.iso]; exact h.row_mul l τ₃ τ₄)
    rwa [Real.sqrt_mul_self h.R0] at h1
  have h2 := (Traces.opNormLe_iff_sq _ h.R0).1 hop f
  have hterm : ∀ y, vecNormSq (quad κ P (τ₁ y) (τ₂ y) (τ₃ y) (τ₄ y) *ᵥ f) ≤
      V * ‖((fun y l => P l (τ₃ y) * κ (P l (τ₄ y)) : Matrix Ω ι ℂ) *ᵥ f) y‖ ^ 2 := fun y => by
    have he : quad κ P (τ₁ y) (τ₂ y) (τ₃ y) (τ₄ y) *ᵥ f =
        ((fun y l => P l (τ₃ y) * κ (P l (τ₄ y)) : Matrix Ω ι ℂ) *ᵥ f) y •
          (fun i => P i (τ₁ y) * κ (P i (τ₂ y))) := by
      funext i
      simp only [Matrix.mulVec, dotProduct, quad, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
      exact Finset.sum_congr rfl fun l _ => by ring
    rw [he, Traces.vecNormSq_smul, mul_comm]
    exact mul_le_mul_of_nonneg_right (h.col_sq_mul _ _) (sq_nonneg _)
  refine (Finset.sum_le_sum fun y _ => hterm y).trans ?_
  rw [← Finset.mul_sum, mul_assoc]
  exact mul_le_mul_of_nonneg_left h2 h.V0

/-- Row sums of the mean of the linear terms. -/
lemma lin_mean_row (τ τ' : Ω ≃ Ω) (z : Ω → ℂ) {ζ : ℝ} (hζ : 0 ≤ ζ) (hz : ∀ y, ‖z y‖ ≤ ζ) (i : ι) :
    ∑ l, ‖∑ y, z y * (P i (τ y) * P l (τ' y))‖ * ‖H i l‖ ≤ O * ζ * R := by
  set w : Ω → ℂ := fun y => z (τ'.symm y) * P i (τ (τ'.symm y)) with hw
  have hg : ∀ l, ∑ y, z y * (P i (τ y) * P l (τ' y)) = (P *ᵥ w) l := fun l => by
    change _ = ∑ y, P l y * w y
    rw [← Equiv.sum_comp τ' (fun y => P l y * w y)]
    refine Finset.sum_congr rfl fun y _ => ?_
    simp only [hw, Equiv.symm_apply_apply]; ring
  have hwn : vecNormSq w ≤ ζ ^ 2 * R := by
    unfold vecNormSq
    rw [← Equiv.sum_comp τ']
    calc _ ≤ ∑ y, ζ ^ 2 * ‖P i (τ y)‖ ^ 2 := Finset.sum_le_sum fun y _ => by
            simp only [hw, Equiv.symm_apply_apply, norm_mul, mul_pow]
            exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hz y) 2) (sq_nonneg _)
      _ = ζ ^ 2 * ∑ y, ‖P i y‖ ^ 2 := by rw [← Finset.mul_sum, Equiv.sum_comp τ (fun y => ‖P i y‖ ^ 2)]
      _ ≤ _ := mul_le_mul_of_nonneg_left (h.rowP i) (sq_nonneg _)
  simp_rw [hg]
  have hs := Real.sqrt_nonneg R
  have hR := Real.sq_sqrt h.R0
  refine (sum_mul_le_of_sq Finset.univ (fun l => ‖(P *ᵥ w) l‖) (fun l => ‖H i l‖)
    (mul_nonneg (mul_nonneg h.O0 hζ) hs) hs ?_ (by rw [hR]; exact h.rowH i)).trans_eq ?_
  · have h2 := (Traces.opNormLe_iff_sq _ h.O0).1 h.opP w
    refine h2.trans ((mul_le_mul_of_nonneg_left hwn (sq_nonneg _)).trans_eq ?_)
    rw [mul_pow, mul_pow, hR]; ring
  · rw [mul_assoc, Real.mul_self_sqrt h.R0]

/-- **Mean of the linear terms**: the small mean `ζ` of the coefficient times the operator norm. -/
theorem lin_mean (τ τ' : Ω ≃ Ω) (z : Ω → ℂ) {ζ : ℝ} (hζ : 0 ≤ ζ) (hz : ∀ y, ‖z y‖ ≤ ζ) :
    OpNormLe (∑ y, z y • lin κ P H (τ y) (τ' y)) (O * ζ * R) := by
  have h0 : 0 ≤ O * ζ * R := mul_nonneg (mul_nonneg h.O0 hζ) h.R0
  have hent : ∀ i l, ‖(∑ y, z y • lin κ P H (τ y) (τ' y)) i l‖ =
      ‖∑ y, z y * (P i (τ y) * P l (τ' y))‖ * ‖H i l‖ := fun i l => by
    rw [← h.iso (H i l), ← norm_mul, Finset.sum_mul, Matrix.sum_apply]
    congr 1
    refine Finset.sum_congr rfl fun y _ => ?_
    simp only [Matrix.smul_apply, smul_eq_mul, lin]; ring
  have h1 := SweepCommit.schur_test_opNorm (∑ y, z y • lin κ P H (τ y) (τ' y)) h0 h0
    (fun i => by simp_rw [hent]; exact h.lin_mean_row τ τ' z hζ hz i)
    (fun l => by
      simp_rw [hent]
      refine (le_of_eq ?_).trans (h.lin_mean_row τ' τ z hζ hz l)
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [h.symm i l]; simp_rw [mul_comm (P i _)])
  rwa [Real.sqrt_mul_self h0] at h1

/-- Row sums of the quadratic terms, with coefficients at most `ζ`. -/
lemma quad_mean_row (τ₁ τ₂ τ₃ τ₄ : Ω ≃ Ω) {ζ : ℝ} (hζ : 0 ≤ ζ) (i : ι) :
    ∑ l, ∑ y, ζ * ((‖P i (τ₁ y)‖ * ‖P i (τ₂ y)‖) * (‖P l (τ₃ y)‖ * ‖P l (τ₄ y)‖)) ≤ ζ * R ^ 2 := by
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ hζ
  calc _ ≤ ∑ y, (‖P i (τ₁ y)‖ * ‖P i (τ₂ y)‖) * R := Finset.sum_le_sum fun y _ =>
          mul_le_mul_of_nonneg_left (h.col_mul _ _) (by positivity)
    _ ≤ R * R := by rw [← Finset.sum_mul]; exact mul_le_mul_of_nonneg_right (h.row_mul i τ₁ τ₂) h.R0
    _ = R ^ 2 := (sq R).symm

/-- **Mean of the quadratic terms.** -/
theorem quad_mean (τ₁ τ₂ τ₃ τ₄ : Ω ≃ Ω) (z : Ω → ℂ) {ζ : ℝ} (hζ : 0 ≤ ζ) (hz : ∀ y, ‖z y‖ ≤ ζ) :
    OpNormLe (∑ y, z y • quad κ P (τ₁ y) (τ₂ y) (τ₃ y) (τ₄ y)) (ζ * R ^ 2) := by
  have h0 : 0 ≤ ζ * R ^ 2 := mul_nonneg hζ (sq_nonneg _)
  have hent : ∀ i l, ‖(∑ y, z y • quad κ P (τ₁ y) (τ₂ y) (τ₃ y) (τ₄ y)) i l‖ ≤
      ∑ y, ζ * ((‖P i (τ₁ y)‖ * ‖P i (τ₂ y)‖) * (‖P l (τ₃ y)‖ * ‖P l (τ₄ y)‖)) := fun i l => by
    rw [Matrix.sum_apply]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun y _ => ?_)
    simp only [Matrix.smul_apply, smul_eq_mul, quad, norm_mul, h.iso]
    exact mul_le_mul_of_nonneg_right (hz y) (by positivity)
  have h1 := SweepCommit.schur_test_opNorm (∑ y, z y • quad κ P (τ₁ y) (τ₂ y) (τ₃ y) (τ₄ y)) h0 h0
    (fun i => (Finset.sum_le_sum fun l _ => hent i l).trans (h.quad_mean_row τ₁ τ₂ τ₃ τ₄ hζ i))
    (fun l => (Finset.sum_le_sum fun i _ => hent i l).trans ((le_of_eq (by
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun y _ => ?_
      ring)).trans (h.quad_mean_row τ₃ τ₄ τ₁ τ₂ hζ l)))
  rwa [Real.sqrt_mul_self h0] at h1

end Caps

end

end Anderson3D.AugSweep
