import Anderson3D.AugSweepOne
import Mathlib.Algebra.Order.Chebyshev

/-!
# The augmented sweep, part 24: sums over the tiles

The sum over the tiles, for a finite family of matrices `M T` with index sets `B T`.

* `sum_box`: if `M T`, restricted to `B T`, has norm at most `ρ T`, and each index is in at most `n` sets, then the sum of
  the restrictions maps every function bounded by `1` to a vector of square norm at most `n ∑ ρ T ^ 2 |B T|`. The function
  may be chosen after the matrices.
* `sum_tail`: the entries outside the sets, with exponentially small bounds, are summed without a factor of the volume.
* `box_card`: the number of rows of the stacking matrix which touch a set of sites only.
-/

namespace Anderson3D.AugSweep

open scoped BigOperators Matrix
open AndersonTools
open AndersonTools.Traces (vecNormSq vecNorm OpNormLe)

noncomputable section

variable {ι τ : Type*} [Fintype ι] [DecidableEq ι] [Fintype τ]

lemma boxM_mulVec (B : Finset ι) (M : Matrix ι ι ℂ) (f : ι → ℂ) :
    boxM B M *ᵥ f = boxM B M *ᵥ fun l => if l ∈ B then f l else 0 := by
  funext i
  refine Finset.sum_congr rfl fun l _ => ?_
  unfold boxM
  by_cases h : l ∈ B
  · simp [h]
  · simp [h]

lemma boxM_mulVec_zero {B : Finset ι} (M : Matrix ι ι ℂ) (f : ι → ℂ) {i : ι} (hi : i ∉ B) : (boxM B M *ᵥ f) i = 0 :=
  Finset.sum_eq_zero fun l _ => by unfold boxM; simp [hi]

theorem sum_box {M : τ → Matrix ι ι ℂ} {B : τ → Finset ι} {ρ : τ → ℝ}
    (h : ∀ T, OpNormLe (boxM (B T) (M T)) (ρ T)) {n : ℕ} (hov : ∀ i, (Finset.univ.filter fun T => i ∈ B T).card ≤ n)
    {f : ι → ℂ} (hf : ∀ i, ‖f i‖ ≤ 1) :
    vecNormSq ((∑ T, boxM (B T) (M T)) *ᵥ f) ≤ n * ∑ T, ρ T ^ 2 * (B T).card := by
  have h1 : ∀ T, vecNormSq (boxM (B T) (M T) *ᵥ f) ≤ ρ T ^ 2 * (B T).card := fun T => by
    rw [boxM_mulVec]
    have h3 : vecNormSq (fun l => if l ∈ B T then f l else 0) ≤ (B T).card := by
      unfold vecNormSq
      rw [← Finset.sum_subset (Finset.subset_univ (B T)) fun l _ hl => by simp [hl]]
      refine (Finset.sum_le_card_nsmul _ _ 1 fun l hl => ?_).trans (by simp)
      change ‖(if l ∈ B T then f l else 0)‖ ^ 2 ≤ 1
      rw [ite_eq_left hl]
      exact pow_le_one₀ (norm_nonneg _) (hf l)
    have h4 : vecNormSq (boxM (B T) (M T) *ᵥ fun l => if l ∈ B T then f l else 0) ≤
        ρ T ^ 2 * vecNormSq (fun l => if l ∈ B T then f l else 0) := by
      have h5 := pow_le_pow_left₀ (Real.sqrt_nonneg _) ((h T).2 fun l => if l ∈ B T then f l else 0) 2
      unfold vecNorm at h5
      rwa [mul_pow, Real.sq_sqrt (vecNormSq_nn _), Real.sq_sqrt (vecNormSq_nn _)] at h5
    exact h4.trans (mul_le_mul_of_nonneg_left h3 (sq_nonneg _))
  have h2 : ∀ i, ‖((∑ T, boxM (B T) (M T)) *ᵥ f) i‖ ^ 2 ≤ n * ∑ T, ‖(boxM (B T) (M T) *ᵥ f) i‖ ^ 2 := fun i => by
    have e : ((∑ T, boxM (B T) (M T)) *ᵥ f) i = ∑ T ∈ Finset.univ.filter fun T => i ∈ B T, (boxM (B T) (M T) *ᵥ f) i := by
      rw [Matrix.sum_mulVec, Finset.sum_apply]
      refine (Finset.sum_subset (Finset.subset_univ _) fun T _ hT => ?_).symm
      exact boxM_mulVec_zero _ _ fun h' => hT (Finset.mem_filter.2 ⟨Finset.mem_univ _, h'⟩)
    rw [e]
    refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans (sq_sum_le_card_mul_sum_sq.trans ?_)
    refine mul_le_mul (by exact_mod_cast hov i) (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      fun _ _ _ => sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg _)
  unfold vecNormSq
  refine (Finset.sum_le_sum fun i _ => h2 i).trans ?_
  rw [← Finset.mul_sum, Finset.sum_comm]
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun T _ => h1 T) (Nat.cast_nonneg _)

theorem sum_tail {M : τ → Matrix ι ι ℂ} {B : τ → Finset ι} {η W W' : ℝ} {w : τ → ι → ℝ} (hη : 0 ≤ η)
    (hw : ∀ T i, 0 ≤ w T i) (hW : 0 ≤ W) (h : ∀ T i l, ¬ (i ∈ B T ∧ l ∈ B T) → ‖M T i l‖ ≤ η * (w T i * w T l))
    (h1 : ∀ T, ∑ l, w T l ≤ W) (h2 : ∀ i, ∑ T, w T i ≤ W') {f : ι → ℂ} (hf : ∀ i, ‖f i‖ ≤ 1) (i : ι) :
    ‖((∑ T, (M T - boxM (B T) (M T))) *ᵥ f) i‖ ≤ η * (W * W') := by
  rw [Matrix.sum_mulVec, Finset.sum_apply]
  have h3 : ∀ T, ‖((M T - boxM (B T) (M T)) *ᵥ f) i‖ ≤ η * (W * w T i) := fun T => by
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (g := fun l => η * (w T i * w T l)) fun l _ => ?_).trans ?_)
    · refine (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) (hf l)).trans ?_)
      change ‖M T i l - (if i ∈ B T ∧ l ∈ B T then M T i l else 0)‖ ≤ _
      split_ifs with hB
      · rw [sub_self, norm_zero]; exact mul_nonneg hη (mul_nonneg (hw T i) (hw T l))
      · rw [sub_zero]; exact h T i l hB
    · rw [← Finset.mul_sum, ← Finset.mul_sum, mul_comm W]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (h1 T) (hw T i)) hη
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun T _ => h3 T).trans ?_)
  rw [← Finset.mul_sum, ← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (h2 i) hW) hη

section Box

set_option linter.unusedSectionVars false

variable {Λ : Type*} [Fintype Λ] [DecidableEq Λ]

/-- The rows which touch sites of `Q` only. -/
def boxI (U : Matrix ι Λ ℂ) (Q : Finset Λ) : Finset ι :=
  open Classical in Finset.univ.filter fun i => ∀ z, U i z ≠ 0 → z ∈ Q

lemma mem_boxI {U : Matrix ι Λ ℂ} {Q : Finset Λ} {i : ι} : i ∈ boxI U Q ↔ ∀ z, U i z ≠ 0 → z ∈ Q := by simp [boxI]

theorem box_card {U : Matrix ι Λ ℂ} {n₀ : ℕ} (hne : ∀ i, ∃ z, U i z ≠ 0)
    (hcol : ∀ z, (Finset.univ.filter fun i => U i z ≠ 0).card ≤ n₀) (Q : Finset Λ) : (boxI U Q).card ≤ Q.card * n₀ := by
  refine (Finset.card_le_card (t := Q.biUnion fun z => Finset.univ.filter fun i => U i z ≠ 0) fun i hi => ?_).trans
    (Finset.card_biUnion_le_card_mul _ _ _ fun z _ => hcol z)
  obtain ⟨z, hz⟩ := hne i
  exact Finset.mem_biUnion.2 ⟨z, mem_boxI.1 hi z hz, Finset.mem_filter.2 ⟨Finset.mem_univ _, hz⟩⟩

/-- The overlap of the index sets is that of the sets of sites. -/
theorem box_overlap {U : Matrix ι Λ ℂ} (hne : ∀ i, ∃ z, U i z ≠ 0) {Q : τ → Finset Λ} {n : ℕ}
    (h : ∀ z, (Finset.univ.filter fun T => z ∈ Q T).card ≤ n) (i : ι) :
    (Finset.univ.filter fun T => i ∈ boxI U (Q T)).card ≤ n := by
  obtain ⟨z, hz⟩ := hne i
  refine (Finset.card_le_card fun T hT => ?_).trans (h z)
  exact Finset.mem_filter.2 ⟨Finset.mem_univ _, mem_boxI.1 (Finset.mem_filter.1 hT).2 z hz⟩

/-- The total size of sets with bounded overlap. -/
theorem sum_card_le {Q : τ → Finset Λ} {n : ℕ} (h : ∀ z, (Finset.univ.filter fun T => z ∈ Q T).card ≤ n) :
    ∑ T, (Q T).card ≤ n * Fintype.card Λ := by
  have e : ∀ T, (Q T).card = ∑ z, if z ∈ Q T then 1 else 0 := fun T => by simp
  simp only [e]
  rw [Finset.sum_comm, mul_comm, ← smul_eq_mul, ← Finset.card_univ]
  refine Finset.sum_le_card_nsmul _ _ _ fun z _ => ?_
  rw [Finset.sum_boole]; exact_mod_cast h z

end Box

end

end Anderson3D.AugSweep
