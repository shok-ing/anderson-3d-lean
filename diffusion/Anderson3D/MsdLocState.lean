import Anderson3D.MsdGroup
import Anderson3D.MsdLocReset
import Anderson3D.SweepAndReset
import Anderson3D.HeatScores

/-!
# The kernel of a state and a diagonal change of its operator

Moment proof, step 14, for a state of a stage.

* `rawG st`: `√t G` on pairs of active sites, zero elsewhere. `sqM_rawG`: its squared moduli are `kerSt st`.
* `rawG_symm`, `rawG_op`: it is symmetric, with operator norm at most `(c_r √t)⁻¹`.
* **`rawG_diag`**: a diagonal change of the operator gives `h' = h + mid h h' z` with `z = - d / √t`, the hypothesis of `reset_cls`.
-/

namespace Anderson3D.Msd

open Finset
open Anderson3D Anderson3D.StageState Anderson3D.SweepReset
open AndersonTools
open AndersonTools.Traces (vecNormSq vecNorm OpNormLe)
open scoped BigOperators Matrix

noncomputable section

set_option linter.unusedSectionVars false

/-- Extension by zero keeps the operator norm. -/
lemma op_extend {V : Type*} [Fintype V] [DecidableEq V] {S : Finset V} {A : Matrix V V ℂ} {C : ℝ}
    (h : OpNormLe (Traces.submat A S S) C) :
    OpNormLe (fun i j => if i ∈ S ∧ j ∈ S then A i j else 0 : Matrix V V ℂ) C := by
  refine ⟨h.1, fun v => ?_⟩
  refine le_trans (le_of_eq ?_) ((h.2 fun j => v j.1).trans (mul_le_mul_of_nonneg_left ?_ h.1))
  · unfold vecNorm vecNormSq
    congr 1
    rw [← Finset.sum_subset (Finset.subset_univ S)]
    · rw [← Finset.sum_coe_sort S]
      refine Finset.sum_congr rfl fun i _ => ?_
      congr 2
      change ∑ j, (if i.1 ∈ S ∧ j ∈ S then A i.1 j else 0) * v j = ∑ j : {x // x ∈ S}, A i.1 j.1 * v j.1
      rw [Finset.sum_coe_sort S fun j => A i.1 j * v j, ← Finset.sum_subset (Finset.subset_univ S)]
      · exact Finset.sum_congr rfl fun j hj => by simp [i.2, hj]
      · intro j _ hj; simp [hj]
    · intro i _ hi
      have e : ((fun i j => if i ∈ S ∧ j ∈ S then A i j else 0 : Matrix V V ℂ) *ᵥ v) i = 0 := by
        change ∑ j, (if i ∈ S ∧ j ∈ S then A i j else 0) * v j = 0
        exact Finset.sum_eq_zero fun j _ => by simp [hi]
      rw [e]; simp
  · unfold vecNorm vecNormSq
    refine Real.sqrt_le_sqrt ?_
    rw [Finset.sum_coe_sort S fun j => ‖v j‖ ^ 2]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) fun _ _ _ => sq_nonneg _

variable {L : ℕ} [NeZero L]

/-- The kernel `√t G` of a state on pairs of active sites. -/
def rawG (st : GlobalStageState L) : Matrix (Torus3D L) (Torus3D L) ℂ := fun i j =>
  if i ∈ st.activeSet ∧ j ∈ st.activeSet then (Real.sqrt st.t : ℂ) * st.fullRes i j else 0

lemma sqM_rawG {st : GlobalStageState L} (ht : 0 ≤ st.t) : sqM (rawG st) = kerSt st := by
  ext i j
  unfold sqM rawG kerSt
  split_ifs
  · rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt ht]
  · simp

lemma fullRes_symm (hL : 3 ≤ L) (st : GlobalStageState L) (i j : Torus3D L) : st.fullRes i j = st.fullRes j i := by
  have h : st.fullResᵀ = st.fullRes := by
    unfold GlobalStageState.fullRes; rw [Matrix.transpose_nonsing_inv, fullOp_transpose hL st]
  exact congrFun (congrFun h j) i

lemma rawG_symm (hL : 3 ≤ L) (st : GlobalStageState L) (i j : Torus3D L) : rawG st i j = rawG st j i := by
  unfold rawG
  rw [fullRes_symm hL st i j]
  simp only [and_comm]

/-- **The operator norm of the kernel.** -/
theorem rawG_op (hL : 3 ≤ L) {st : GlobalStageState L} {c_r : ℝ} (ht : 0 < st.t) (hcr : 0 < c_r)
    (hr : ∀ i ∈ st.activeSet, c_r ≤ (st.site i).rExact.im) (hR : st.fullOp * st.fullRes = 1) :
    OpNormLe (rawG st) ((c_r * Real.sqrt st.t)⁻¹) := by
  have h1 := op_extend (SweepReset.globalStageState_active_opNormLe hL st ht hcr hr hR (mul_eq_one_comm.1 hR))
  have hs : 0 < Real.sqrt st.t := Real.sqrt_pos.2 ht
  have h0 : 0 ≤ (c_r * Real.sqrt st.t)⁻¹ := by positivity
  refine ⟨h0, fun v => ?_⟩
  have e : rawG st *ᵥ v = (Real.sqrt st.t : ℂ) •
      ((fun i j => if i ∈ st.activeSet ∧ j ∈ st.activeSet then st.fullRes i j else 0 : Matrix (Torus3D L) (Torus3D L) ℂ) *ᵥ v) := by
    ext i
    rw [Pi.smul_apply, smul_eq_mul]
    change ∑ j, (if i ∈ st.activeSet ∧ j ∈ st.activeSet then (Real.sqrt st.t : ℂ) * st.fullRes i j else 0) * v j =
      (Real.sqrt st.t : ℂ) * ∑ j, (if i ∈ st.activeSet ∧ j ∈ st.activeSet then st.fullRes i j else 0) * v j
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> ring
  have e2 : ∀ w : Torus3D L → ℂ, vecNorm ((Real.sqrt st.t : ℂ) • w) = Real.sqrt st.t * vecNorm w := fun w => by
    unfold vecNorm vecNormSq
    have : ∑ i, ‖((Real.sqrt st.t : ℂ) • w) i‖ ^ 2 = Real.sqrt st.t ^ 2 * ∑ i, ‖w i‖ ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg hs.le]
    rw [this, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hs.le]
  rw [e, e2]
  refine (mul_le_mul_of_nonneg_left (h1.2 v) hs.le).trans (le_of_eq ?_)
  rw [← mul_assoc]
  congr 1
  have h3 : Real.sqrt st.t * Real.sqrt st.t = st.t := Real.mul_self_sqrt ht.le
  have h4 : st.t ≠ 0 := ht.ne'
  rw [mul_inv, mul_inv, ← mul_assoc]
  field_simp
  linarith

/-- **A diagonal change of the operator, for the kernel.** -/
theorem rawG_diag {M N : GlobalStageState L} (ht0 : 0 < M.t) (ht : N.t = M.t) (hA : N.activeSet = M.activeSet) {d : Torus3D L → ℂ}
    (hd : ∀ i ∉ M.activeSet, d i = 0) (h : N.fullRes - M.fullRes = -(M.fullRes * Matrix.diagonal d * N.fullRes)) (a b : Torus3D L) :
    rawG N a b = rawG M a b + mid (rawG M) (rawG N) (fun x => -d x / (Real.sqrt M.t : ℂ)) a b := by
  have hs : (Real.sqrt M.t : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.2 ht0).ne'
  unfold mid
  by_cases hab : a ∈ M.activeSet ∧ b ∈ M.activeSet
  · have h1 : N.fullRes a b = M.fullRes a b - ∑ x, M.fullRes a x * d x * N.fullRes x b := by
      have h2 := congrFun (congrFun h a) b
      rw [Matrix.sub_apply, Matrix.neg_apply, Matrix.mul_apply] at h2
      simp only [Matrix.mul_diagonal] at h2
      linear_combination h2
    have e : ∀ x, rawG M a x * (-d x / (Real.sqrt M.t : ℂ)) * rawG N x b =
        -((Real.sqrt M.t : ℂ) * (M.fullRes a x * d x * N.fullRes x b)) := fun x => by
      by_cases hx : x ∈ M.activeSet
      · unfold rawG
        simp only [hA, ht, hab.1, hab.2, hx, and_self, ite_true]
        field_simp
      · rw [hd x hx]; ring
    simp only [e]
    rw [Finset.sum_neg_distrib, ← Finset.mul_sum]
    unfold rawG
    simp only [hA, ht, hab.1, hab.2, and_self, ite_true]
    rw [h1]; ring
  · have e1 : rawG N a b = 0 := by unfold rawG; rw [hA]; exact ite_eq_right hab
    have e2 : rawG M a b = 0 := by unfold rawG; exact ite_eq_right hab
    rw [e1, e2, zero_add]
    refine (Finset.sum_eq_zero fun x _ => ?_).symm
    by_cases ha : a ∈ M.activeSet
    · have hb : b ∉ M.activeSet := fun hb => hab ⟨ha, hb⟩
      have : rawG N x b = 0 := by unfold rawG; rw [hA]; exact ite_eq_right fun h => hb h.2
      rw [this, mul_zero]
    · have : rawG M a x = 0 := by unfold rawG; exact ite_eq_right fun h => ha h.1
      rw [this, zero_mul, zero_mul]

/-- The size of the diagonal. -/
lemma diag_size {t β : ℝ} (ht : 0 < t) {d : ℂ} (h : ‖d‖ ≤ t * β) : ‖-d / (Real.sqrt t : ℂ)‖ ≤ Real.sqrt t * β := by
  have hs : 0 < Real.sqrt t := Real.sqrt_pos.2 ht
  rw [norm_div, norm_neg, Complex.norm_real, Real.norm_of_nonneg hs.le, div_le_iff₀ hs]
  have h3 : Real.sqrt t * Real.sqrt t = t := Real.mul_self_sqrt ht.le
  calc ‖d‖ ≤ t * β := h
    _ = Real.sqrt t * Real.sqrt t * β := by rw [h3]
    _ = Real.sqrt t * β * Real.sqrt t := by ring

end

end Anderson3D.Msd
