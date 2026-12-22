import Anderson3D.MsdFirst

/-!
# The mean of a linear jump

Moment proof, step 7 (i) and (iii), for abstract data. `hwh h ω σ τ` is `h ω hᵀ`, where `ω` is a diagonal
matrix followed by a shift. **`cutSum_op`**: the total weight of `Λ (|h ω hᵀ| |h|) Λᵀ` is small if `‖h‖ ‖ω‖` is small, also
with the weight across the jump: the sum over the middle site is split by the set `S` of the cut, and the two profiles are
decoupled there. No commutator and no interpolation is needed.
-/

namespace Anderson3D.Msd

open Finset Anderson3D.AugSweep
open AndersonTools
open AndersonTools.Traces (vecNormSq vecNorm OpNormLe)
open scoped BigOperators Matrix

noncomputable section

set_option linter.unusedSectionVars false

variable {V : Type*} [Fintype V] [DecidableEq V] {h : Matrix V V ℂ} {a R W O : ℝ}
variable {E : Type*} [Fintype E] {ρ : V → V → ℝ} {D C κ K₀ K₁ K₂ : ℝ} {Q : CutSys V E} {Λ : Matrix V V ℝ}

/-- `h ω hᵀ` with a shifted diagonal `ω`. -/
def hwh (h : Matrix V V ℂ) (ω : V → ℂ) (σ τ : V ≃ V) : Matrix V V ℂ := fun i l => ∑ x, ω x * (h i (σ x) * h l (τ x))

lemma hwh_row (hK : Ker h a R W O) (ω : V → ℂ) (σ τ : V ≃ V) (i : V) :
    ∑ l, ‖hwh h ω σ τ i l‖ ^ 2 ≤ O ^ 2 * ∑ x, ‖ω x‖ ^ 2 * ‖h i (σ x)‖ ^ 2 := by
  set v : V → ℂ := fun y => ω (τ.symm y) * h i (σ (τ.symm y)) with hv
  have e1 : ∀ l, hwh h ω σ τ i l = (h *ᵥ v) l := fun l => by
    unfold hwh
    simp only [Matrix.mulVec, dotProduct]
    symm
    rw [← Equiv.sum_comp τ]
    refine sum_congr rfl fun x _ => ?_
    rw [hv]; simp only [Equiv.symm_apply_apply]; ring
  have h2 := (Traces.opNormLe_iff_sq _ hK.op.1).1 hK.op v
  have e2 : vecNormSq v = ∑ x, ‖ω x‖ ^ 2 * ‖h i (σ x)‖ ^ 2 := by
    unfold vecNormSq
    rw [← Equiv.sum_comp τ]
    refine sum_congr rfl fun x _ => ?_
    rw [hv]; simp only [Equiv.symm_apply_apply]; rw [norm_mul, mul_pow]
  rw [e2] at h2
  simp_rw [e1]
  exact h2

lemma hwh_col (hK : Ker h a R W O) (ω : V → ℂ) (σ τ : V ≃ V) (l : V) :
    ∑ i, ‖hwh h ω σ τ i l‖ ^ 2 ≤ O ^ 2 * ∑ x, ‖ω x‖ ^ 2 * ‖h l (τ x)‖ ^ 2 := by
  refine le_trans (le_of_eq (sum_congr rfl fun i _ => ?_)) (hwh_row hK ω τ σ l)
  unfold hwh
  congr 2
  exact sum_congr rfl fun x _ => by ring

lemma amgm {μ : ℝ} (hμ : 0 < μ) (p q : ℝ) : p * q ≤ (μ * q ^ 2 + μ⁻¹ * p ^ 2) / 2 := by
  have h1 : 0 ≤ μ⁻¹ * (μ * q - p) ^ 2 := by positivity
  have h2 : μ⁻¹ * (μ * q - p) ^ 2 = μ * q ^ 2 - 2 * (p * q) + μ⁻¹ * p ^ 2 := by field_simp; ring
  linarith

/-- The hypotheses of the operator bound. -/
structure OpOk (h : Matrix V V ℂ) (ω : V → ℂ) (μ O : ℝ) : Prop where
  μ0 : 0 < μ
  le : ∀ x, O ^ 2 * ‖ω x‖ ^ 2 ≤ μ ^ 2

section

variable {ω : V → ℂ} {μ : ℝ} (hK : Ker h a R W O) (ho : OpOk h ω μ O) (σ τ : V ≃ V)
include hK ho

lemma op_sqr (S : V → Prop) [DecidablePred S] (i : V) :
    ∑ l, ‖hwh h (fun x => if S x then ω x else 0) σ τ i l‖ ^ 2 ≤ μ ^ 2 * ∑ x, if S x then sqM h i (σ x) else 0 := by
  refine (hwh_row hK _ σ τ i).trans ?_
  rw [mul_sum, mul_sum]
  refine sum_le_sum fun x _ => ?_
  split_ifs
  · rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (ho.le x) (sq_nonneg _)
  · simp

lemma op_sqc (S : V → Prop) [DecidablePred S] (l : V) :
    ∑ i, ‖hwh h (fun x => if S x then ω x else 0) σ τ i l‖ ^ 2 ≤ μ ^ 2 * ∑ x, if S x then sqM h l (τ x) else 0 := by
  refine (hwh_col hK _ σ τ l).trans ?_
  rw [mul_sum, mul_sum]
  refine sum_le_sum fun x _ => ?_
  split_ifs
  · rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (ho.le x) (sq_nonneg _)
  · simp

lemma op_row (hM : Cls ρ D K₂ (sqM h)) (i : V) : ∑ l, ‖hwh h ω σ τ i l‖ * ‖h i l‖ ≤ μ * K₂ := by
  have hμ := ho.μ0
  have h1 := op_sqr hK ho σ τ (fun _ => True) i
  simp only [ite_true] at h1
  rw [Equiv.sum_comp σ (fun y => sqM h i y)] at h1
  have h2 := hM.row i
  calc _ ≤ ∑ l, (μ * sqM h i l + μ⁻¹ * ‖hwh h ω σ τ i l‖ ^ 2) / 2 := sum_le_sum fun l _ => amgm hμ _ _
    _ = (μ * ∑ l, sqM h i l + μ⁻¹ * ∑ l, ‖hwh h ω σ τ i l‖ ^ 2) / 2 := by
        rw [mul_sum, mul_sum, ← sum_add_distrib, sum_div]
    _ ≤ (μ * K₂ + μ⁻¹ * (μ ^ 2 * K₂)) / 2 := by
        have h3 := mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left h2 (sq_nonneg μ))) (inv_nonneg.2 hμ.le)
        have h4 := mul_le_mul_of_nonneg_left h2 hμ.le
        linarith
    _ = _ := by field_simp; ring

lemma op_col (hM : Cls ρ D K₂ (sqM h)) (l : V) : ∑ i, ‖hwh h ω σ τ i l‖ * ‖h i l‖ ≤ μ * K₂ := by
  have hμ := ho.μ0
  have h1 := op_sqc hK ho σ τ (fun _ => True) l
  simp only [ite_true] at h1
  rw [Equiv.sum_comp τ (fun y => sqM h l y)] at h1
  have h2 := hM.row l
  calc _ ≤ ∑ i, (μ * sqM h l i + μ⁻¹ * ‖hwh h ω σ τ i l‖ ^ 2) / 2 := sum_le_sum fun i _ => by
        rw [sqM_symm hK l i]; exact amgm hμ _ _
    _ = (μ * ∑ i, sqM h l i + μ⁻¹ * ∑ i, ‖hwh h ω σ τ i l‖ ^ 2) / 2 := by
        rw [mul_sum, mul_sum, ← sum_add_distrib, sum_div]
    _ ≤ (μ * K₂ + μ⁻¹ * (μ ^ 2 * K₂)) / 2 := by
        have h3 := mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left h2 (sq_nonneg μ))) (inv_nonneg.2 hμ.le)
        have h4 := mul_le_mul_of_nonneg_left h2 hμ.le
        linarith
    _ = _ := by field_simp; ring

variable (hQ : Q.Ok ρ C) (hw : WOk ρ D C) (hM : Cls ρ D K₂ (sqM h))
include hQ hw hM

/-- One cut: the kernel is split at the set `S` of the cut. -/
lemma op_cut (e : E) (i l : V) : Q.φ e i * Q.ψ e l * (‖hwh h ω σ τ i l‖ * ‖h i l‖) ≤
    μ * (Q.φ e i * Q.ψ e l * sqM h i l) +
      C * μ⁻¹ / 2 * (Q.φ e i * ‖hwh h (fun x => if σ x ∉ Q.S e then ω x else 0) σ τ i l‖ ^ 2) +
      C * μ⁻¹ / 2 * (Q.ψ e l * ‖hwh h (fun x => if σ x ∈ Q.S e then ω x else 0) σ τ i l‖ ^ 2) := by
  have hμ := ho.μ0
  set U1 := ‖hwh h (fun x => if σ x ∉ Q.S e then ω x else 0) σ τ i l‖ with hU1
  set U2 := ‖hwh h (fun x => if σ x ∈ Q.S e then ω x else 0) σ τ i l‖ with hU2
  have e1 : ‖hwh h ω σ τ i l‖ ≤ U1 + U2 := by
    refine le_trans (le_of_eq ?_) (norm_add_le _ _)
    unfold hwh
    rw [← sum_add_distrib]
    congr 1
    refine sum_congr rfl fun x _ => ?_
    by_cases hx : σ x ∈ Q.S e <;> simp [hx]
  have p1 := hQ.φ0 e i
  have p2 := hQ.ψ0 e l
  have p3 := hQ.φC e i
  have p4 := hQ.ψC e l
  have m0 : 0 ≤ μ⁻¹ := inv_nonneg.2 hμ.le
  have a1 := amgm hμ U1 ‖h i l‖
  have a2 := amgm hμ U2 ‖h i l‖
  have a3 : ‖hwh h ω σ τ i l‖ * ‖h i l‖ ≤ μ * sqM h i l + μ⁻¹ / 2 * U1 ^ 2 + μ⁻¹ / 2 * U2 ^ 2 := by
    have := mul_le_mul_of_nonneg_right e1 (norm_nonneg (h i l))
    unfold sqM; linarith
  have a4 := mul_le_mul_of_nonneg_left a3 (mul_nonneg p1 p2)
  have a5 : Q.φ e i * Q.ψ e l * (μ⁻¹ / 2 * U1 ^ 2) ≤ C * μ⁻¹ / 2 * (Q.φ e i * U1 ^ 2) := by
    have h1 : 0 ≤ Q.φ e i * (μ⁻¹ / 2 * U1 ^ 2) := by positivity
    calc _ = Q.ψ e l * (Q.φ e i * (μ⁻¹ / 2 * U1 ^ 2)) := by ring
      _ ≤ C * (Q.φ e i * (μ⁻¹ / 2 * U1 ^ 2)) := mul_le_mul_of_nonneg_right p4 h1
      _ = _ := by ring
  have a6 : Q.φ e i * Q.ψ e l * (μ⁻¹ / 2 * U2 ^ 2) ≤ C * μ⁻¹ / 2 * (Q.ψ e l * U2 ^ 2) := by
    have h1 : 0 ≤ Q.ψ e l * (μ⁻¹ / 2 * U2 ^ 2) := by positivity
    calc _ = Q.φ e i * (Q.ψ e l * (μ⁻¹ / 2 * U2 ^ 2)) := by ring
      _ ≤ C * (Q.ψ e l * (μ⁻¹ / 2 * U2 ^ 2)) := mul_le_mul_of_nonneg_right p3 h1
      _ = _ := by ring
  calc _ ≤ _ := a4
    _ = μ * (Q.φ e i * Q.ψ e l * sqM h i l) + Q.φ e i * Q.ψ e l * (μ⁻¹ / 2 * U1 ^ 2) +
        Q.φ e i * Q.ψ e l * (μ⁻¹ / 2 * U2 ^ 2) := by ring
    _ ≤ _ := by linarith

omit hK ho in
lemma op_t1 : ∑ e, Q.w e * ∑ i, ∑ l, Q.φ e i * Q.ψ e l * sqM h i l ≤ C * (K₂ * D) := by
  calc _ = ∑ i, ∑ l, Q.tot i l * sqM h i l := by
        unfold CutSys.tot
        simp only [mul_sum, sum_mul]
        rw [sum_comm]
        refine sum_congr rfl fun i _ => ?_
        rw [sum_comm]
        exact sum_congr rfl fun l _ => sum_congr rfl fun e _ => by ring
    _ ≤ ∑ i, ∑ l, C * (ρ i l * sqM h i l) := sum_le_sum fun i _ => sum_le_sum fun l _ =>
        (mul_le_mul_of_nonneg_right (hQ.up i l) (sqM_nn _ _)).trans_eq (mul_assoc _ _ _)
    _ ≤ _ := by simp only [← mul_sum]; exact mul_le_mul_of_nonneg_left hM.wt hw.C0

lemma op_t2 : ∑ e, Q.w e * ∑ i, Q.φ e i * ∑ l, ‖hwh h (fun x => if σ x ∉ Q.S e then ω x else 0) σ τ i l‖ ^ 2 ≤
    μ ^ 2 * (C * (K₂ * D)) := by
  calc _ ≤ ∑ e, Q.w e * ∑ i, Q.φ e i * (μ ^ 2 * ∑ x, if σ x ∉ Q.S e then sqM h i (σ x) else 0) :=
        sum_le_sum fun e _ => mul_le_mul_of_nonneg_left (sum_le_sum fun i _ =>
          mul_le_mul_of_nonneg_left (op_sqr hK ho σ τ (fun x => σ x ∉ Q.S e) i) (hQ.φ0 e i)) (hQ.w0 e)
    _ = μ ^ 2 * ∑ y, ∑ e, (if y ∈ Q.S e then 0 else Q.w e * img (Q.φ e) (sqM h) y) := by
        rw [sum_comm, mul_sum]
        refine sum_congr rfl fun e _ => ?_
        simp_rw [fun i => Equiv.sum_comp σ (fun y => if y ∉ Q.S e then sqM h i y else 0)]
        simp only [img, mul_sum]
        rw [sum_comm]
        refine sum_congr rfl fun y _ => ?_
        by_cases hy : y ∈ Q.S e
        · simp [hy]
        · simp only [hy, not_false_eq_true, ite_true, ite_false, mul_sum]
          exact sum_congr rfl fun i _ => by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (hQ.one_sided_left hw hM) (sq_nonneg _)

lemma op_t3 (hst : ∀ x, ρ (σ x) (τ x) ≤ C) :
    ∑ e, Q.w e * ∑ l, Q.ψ e l * ∑ i, ‖hwh h (fun x => if σ x ∈ Q.S e then ω x else 0) σ τ i l‖ ^ 2 ≤
      μ ^ 2 * (2 * C ^ 3 * (K₂ * D)) := by
  have hC0 := hw.C0
  have hC := hw.C1
  calc _ ≤ ∑ e, Q.w e * ∑ l, Q.ψ e l * (μ ^ 2 * ∑ x, if σ x ∈ Q.S e then sqM h l (τ x) else 0) :=
        sum_le_sum fun e _ => mul_le_mul_of_nonneg_left (sum_le_sum fun l _ =>
          mul_le_mul_of_nonneg_left (op_sqc hK ho σ τ (fun x => σ x ∈ Q.S e) l) (hQ.ψ0 e l)) (hQ.w0 e)
    _ = μ ^ 2 * ∑ x, ∑ l, (∑ e, if σ x ∈ Q.S e then Q.w e * Q.ψ e l else 0) * sqM h l (τ x) := by
        simp only [mul_sum, sum_mul]
        calc _ = ∑ e, ∑ x, ∑ l, Q.w e * (Q.ψ e l * (μ ^ 2 * if σ x ∈ Q.S e then sqM h l (τ x) else 0)) :=
              sum_congr rfl fun e _ => sum_comm
          _ = ∑ x, ∑ e, ∑ l, Q.w e * (Q.ψ e l * (μ ^ 2 * if σ x ∈ Q.S e then sqM h l (τ x) else 0)) := sum_comm
          _ = ∑ x, ∑ l, ∑ e, Q.w e * (Q.ψ e l * (μ ^ 2 * if σ x ∈ Q.S e then sqM h l (τ x) else 0)) :=
              sum_congr rfl fun x _ => sum_comm
          _ = _ := sum_congr rfl fun x _ => sum_congr rfl fun l _ => sum_congr rfl fun e _ => by split_ifs <;> ring
    _ ≤ μ ^ 2 * ∑ x, ∑ l, 2 * C ^ 3 * (ρ l (τ x) * sqM h l (τ x)) := by
        refine mul_le_mul_of_nonneg_left (sum_le_sum fun x _ => sum_le_sum fun l _ => ?_) (sq_nonneg _)
        rw [← mul_assoc]
        refine mul_le_mul_of_nonneg_right ((hQ.decr (σ x) l).trans ?_) (sqM_nn _ _)
        have h1 := hw.tri (σ x) (τ x) l
        have h2 := hst x
        have h3 := hw.one (τ x) l
        rw [hw.symm l (τ x)]
        have h4 : ρ (σ x) l ≤ C * (2 * (C * ρ (τ x) l)) := h1.trans (mul_le_mul_of_nonneg_left (by nlinarith) hC0)
        calc _ ≤ C * (C * (2 * (C * ρ (τ x) l))) := mul_le_mul_of_nonneg_left h4 hC0
          _ = _ := by ring
    _ = μ ^ 2 * (2 * C ^ 3 * ∑ l, ∑ y, ρ l y * sqM h l y) := by
        rw [Equiv.sum_comp τ (fun y => ∑ l, 2 * C ^ 3 * (ρ l y * sqM h l y)), sum_comm]
        simp only [mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hM.wt (by positivity)) (sq_nonneg _)

/-- The weight across the jump. -/
lemma op_mid (low : ∀ a b, ρ a b ≤ C * Q.tot a b) (hst : ∀ x, ρ (σ x) (τ x) ≤ C) : ∑ i, ∑ l, ρ i l * (‖hwh h ω σ τ i l‖ * ‖h i l‖) ≤
    C * (μ * K₂ * D * (C + C ^ 2 / 2 + C ^ 4)) := by
  have hC0 := hw.C0
  have hμ := ho.μ0
  have t1 := op_t1 hQ hw hM
  have t2 := op_t2 hK ho σ τ hQ hw hM
  have t3 := op_t3 hK ho σ τ hQ hw hM hst
  calc _ ≤ ∑ i, ∑ l, C * (Q.tot i l * (‖hwh h ω σ τ i l‖ * ‖h i l‖)) := sum_le_sum fun i _ => sum_le_sum fun l _ =>
        (mul_le_mul_of_nonneg_right (low i l) (by positivity)).trans_eq (mul_assoc _ _ _)
    _ = C * ∑ e, Q.w e * ∑ i, ∑ l, Q.φ e i * Q.ψ e l * (‖hwh h ω σ τ i l‖ * ‖h i l‖) := by
        simp only [← mul_sum (a := C)]
        congr 1
        unfold CutSys.tot
        simp only [mul_sum, sum_mul]
        symm
        rw [sum_comm]
        refine sum_congr rfl fun i _ => ?_
        rw [sum_comm]
        exact sum_congr rfl fun l _ => sum_congr rfl fun e _ => by ring
    _ ≤ C * ∑ e, Q.w e * ∑ i, ∑ l, (μ * (Q.φ e i * Q.ψ e l * sqM h i l) +
        C * μ⁻¹ / 2 * (Q.φ e i * ‖hwh h (fun x => if σ x ∉ Q.S e then ω x else 0) σ τ i l‖ ^ 2) +
        C * μ⁻¹ / 2 * (Q.ψ e l * ‖hwh h (fun x => if σ x ∈ Q.S e then ω x else 0) σ τ i l‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left (sum_le_sum fun e _ => mul_le_mul_of_nonneg_left
          (sum_le_sum fun i _ => sum_le_sum fun l _ => op_cut hK ho σ τ hQ hw hM e i l) (hQ.w0 e)) hC0
    _ = C * (μ * ∑ e, Q.w e * ∑ i, ∑ l, Q.φ e i * Q.ψ e l * sqM h i l +
        C * μ⁻¹ / 2 * ∑ e, Q.w e * ∑ i, Q.φ e i *
          ∑ l, ‖hwh h (fun x => if σ x ∉ Q.S e then ω x else 0) σ τ i l‖ ^ 2 +
        C * μ⁻¹ / 2 * ∑ e, Q.w e * ∑ l, Q.ψ e l *
          ∑ i, ‖hwh h (fun x => if σ x ∈ Q.S e then ω x else 0) σ τ i l‖ ^ 2) := by
        congr 1
        rw [mul_sum, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
        refine sum_congr rfl fun e _ => ?_
        have c1 : ∑ i, ∑ l, C * μ⁻¹ / 2 * (Q.ψ e l * ‖hwh h (fun x => if σ x ∈ Q.S e then ω x else 0) σ τ i l‖ ^ 2) =
            C * μ⁻¹ / 2 * ∑ l, Q.ψ e l * ∑ i, ‖hwh h (fun x => if σ x ∈ Q.S e then ω x else 0) σ τ i l‖ ^ 2 := by
          rw [sum_comm]; simp only [mul_sum]
        have c2 : ∑ i, ∑ l, C * μ⁻¹ / 2 * (Q.φ e i * ‖hwh h (fun x => if σ x ∉ Q.S e then ω x else 0) σ τ i l‖ ^ 2) =
            C * μ⁻¹ / 2 * ∑ i, Q.φ e i * ∑ l, ‖hwh h (fun x => if σ x ∉ Q.S e then ω x else 0) σ τ i l‖ ^ 2 := by
          simp only [mul_sum]
        have c3 : ∑ i, ∑ l, μ * (Q.φ e i * Q.ψ e l * sqM h i l) = μ * ∑ i, ∑ l, Q.φ e i * Q.ψ e l * sqM h i l := by
          simp only [mul_sum]
        simp only [sum_add_distrib]
        rw [c1, c2, c3]
        ring
    _ ≤ C * (μ * (C * (K₂ * D)) + C * μ⁻¹ / 2 * (μ ^ 2 * (C * (K₂ * D))) +
        C * μ⁻¹ / 2 * (μ ^ 2 * (2 * C ^ 3 * (K₂ * D)))) := by
        have m0 : 0 ≤ C * μ⁻¹ / 2 := by positivity
        exact mul_le_mul_of_nonneg_left (add_le_add (add_le_add (mul_le_mul_of_nonneg_left t1 hμ.le)
          (mul_le_mul_of_nonneg_left t2 m0)) (mul_le_mul_of_nonneg_left t3 m0)) hC0
    _ = _ := by field_simp

end

/-- Expansion of the total weight over the two ends and the middle. -/
lemma cutSum_expand (hQ : Q.Ok ρ C) (hw : WOk ρ D C) (hΛ : Cls ρ D K₀ Λ) {N : Matrix V V ℝ} (hN0 : ∀ i l, 0 ≤ N i l) :
    cutSum Q Λ N ≤ C ^ 2 * K₀ * ∑ i, ∑ l, (∑ b, ρ b i * Λ b i) * N i l + C ^ 3 * K₀ ^ 2 * ∑ i, ∑ l, ρ i l * N i l +
      C ^ 3 * K₀ * ∑ i, ∑ l, (∑ b, ρ b l * Λ b l) * N i l := by
  have hC0 := hw.C0
  have k0 := hΛ.K0
  have e1 : cutSum Q Λ N = ∑ i, ∑ l, (∑ b, ∑ c, Q.tot b c * (Λ b i * Λ c l)) * N i l := by
    unfold cutSum
    simp only [mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun l _ => ?_
    have e3 : ∀ e, Q.w e * (endL Q Λ e i * N i l * endR Q Λ e l) =
        ∑ b, ∑ c, Q.w e * (Q.φ e b * Q.ψ e c) * (Λ b i * Λ c l) * N i l := fun e => by
      unfold endL endR img
      rw [sum_mul, sum_mul_sum, mul_sum]
      refine sum_congr rfl fun b _ => ?_
      rw [mul_sum]
      exact sum_congr rfl fun c _ => by ring
    simp_rw [e3]
    unfold CutSys.tot
    simp only [sum_mul]
    rw [sum_comm]
    exact sum_congr rfl fun b _ => sum_comm
  have e2 : ∀ i l, ∑ b, ∑ c, Q.tot b c * (Λ b i * Λ c l) ≤ C ^ 2 * K₀ * (∑ b, ρ b i * Λ b i) + C ^ 3 * K₀ ^ 2 * ρ i l +
      C ^ 3 * K₀ * ∑ b, ρ b l * Λ b l := fun i l => by
    have s1 : ∀ b c, Q.tot b c * (Λ b i * Λ c l) ≤ C ^ 2 * (ρ b i * Λ b i * Λ c l) + C ^ 3 * ρ i l * (Λ b i * Λ c l) +
        C ^ 3 * (Λ b i * (ρ c l * Λ c l)) := fun b c => by
      have h1 := hw.tri b i c
      have h2 := hw.tri i l c
      rw [hw.symm l c] at h2
      have h3 : Q.tot b c ≤ C ^ 2 * ρ b i + C ^ 3 * ρ i l + C ^ 3 * ρ c l := by
        calc _ ≤ C * ρ b c := hQ.up b c
          _ ≤ C * (C * (ρ b i + C * (ρ i l + ρ c l))) := mul_le_mul_of_nonneg_left
              (h1.trans (mul_le_mul_of_nonneg_left (by linarith) hC0)) hC0
          _ = _ := by ring
      exact (mul_le_mul_of_nonneg_right h3 (mul_nonneg (hΛ.nn b i) (hΛ.nn c l))).trans_eq (by ring)
    have c0 : ∀ j, 0 ≤ ∑ b, Λ b j := fun j => sum_nonneg fun b _ => hΛ.nn b j
    have r0 : ∀ j, 0 ≤ ∑ b, ρ b j * Λ b j := fun j => sum_nonneg fun b _ => mul_nonneg (hw.nn _ _) (hΛ.nn _ _)
    calc _ ≤ ∑ b, ∑ c, (C ^ 2 * (ρ b i * Λ b i * Λ c l) + C ^ 3 * ρ i l * (Λ b i * Λ c l) +
          C ^ 3 * (Λ b i * (ρ c l * Λ c l))) := sum_le_sum fun b _ => sum_le_sum fun c _ => s1 b c
      _ = C ^ 2 * ((∑ b, ρ b i * Λ b i) * ∑ c, Λ c l) + C ^ 3 * ρ i l * ((∑ b, Λ b i) * ∑ c, Λ c l) +
          C ^ 3 * ((∑ b, Λ b i) * ∑ c, ρ c l * Λ c l) := by
          simp only [sum_add_distrib, sum_mul_sum, ← mul_sum]
      _ ≤ C ^ 2 * ((∑ b, ρ b i * Λ b i) * K₀) + C ^ 3 * ρ i l * (K₀ * K₀) + C ^ 3 * (K₀ * ∑ c, ρ c l * Λ c l) := by
          have q1 := mul_le_mul_of_nonneg_left (hΛ.col l) (r0 i)
          have q2 := mul_le_mul (hΛ.col i) (hΛ.col l) (c0 l) k0
          have q3 := mul_le_mul_of_nonneg_right (hΛ.col i) (r0 l)
          have q4 : 0 ≤ C ^ 3 * ρ i l := mul_nonneg (by positivity) (hw.nn i l)
          exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left q1 (by positivity)) (mul_le_mul_of_nonneg_left q2 q4))
            (mul_le_mul_of_nonneg_left q3 (by positivity))
      _ = _ := by ring
  rw [e1]
  calc _ ≤ ∑ i, ∑ l, (C ^ 2 * K₀ * (∑ b, ρ b i * Λ b i) + C ^ 3 * K₀ ^ 2 * ρ i l +
        C ^ 3 * K₀ * ∑ b, ρ b l * Λ b l) * N i l :=
        sum_le_sum fun i _ => sum_le_sum fun l _ => mul_le_mul_of_nonneg_right (e2 i l) (hN0 i l)
    _ = _ := by
        simp only [add_mul, sum_add_distrib]
        simp only [mul_assoc, ← mul_sum]

/-- **The mean of a linear term.** -/
theorem cutSum_op {ω : V → ℂ} {μ : ℝ} (hK : Ker h a R W O) (ho : OpOk h ω μ O) (hQ : Q.Ok ρ C) (hw : WOk ρ D C)
    (hρ : Cuts ρ C) (hΛ : Cls ρ D K₀ Λ) (hM : Cls ρ D K₂ (sqM h)) (σ τ : V ≃ V) (hst : ∀ x, ρ (σ x) (τ x) ≤ C) :
    cutSum Q Λ (fun i l => ‖hwh h ω σ τ i l‖ * ‖h i l‖) ≤ 5 * C ^ 8 * (K₀ ^ 2 * K₂ * μ * D) := by
  have hC := hw.C1
  have hC0 := hw.C0
  have hD := hw.D0
  have k0 := hΛ.K0
  have k2 := hM.K0
  have hμ := ho.μ0
  set N : Matrix V V ℝ := fun i l => ‖hwh h ω σ τ i l‖ * ‖h i l‖ with hN
  have hmid : ∑ i, ∑ l, ρ i l * N i l ≤ C * (μ * K₂ * D * (C + C ^ 2 / 2 + C ^ 4)) :=
    let ⟨_, _, hQ₀, low⟩ := hρ
    op_mid hK ho σ τ hQ₀ hw hM low hst
  have hexp := cutSum_expand hQ hw hΛ (N := N) fun i l => by rw [hN]; positivity
  have r0 : ∀ j, 0 ≤ ∑ b, ρ b j * Λ b j := fun j => sum_nonneg fun b _ => mul_nonneg (hw.nn _ _) (hΛ.nn _ _)
  have hW : ∑ j, ∑ b, ρ b j * Λ b j ≤ K₀ * D := by rw [sum_comm]; exact hΛ.wt
  have p1 : ∑ i, ∑ l, (∑ b, ρ b i * Λ b i) * N i l ≤ K₀ * D * (μ * K₂) := by
    calc _ = ∑ i, (∑ b, ρ b i * Λ b i) * ∑ l, N i l := sum_congr rfl fun i _ => (mul_sum _ _ _).symm
      _ ≤ ∑ i, (∑ b, ρ b i * Λ b i) * (μ * K₂) := sum_le_sum fun i _ =>
          mul_le_mul_of_nonneg_left (op_row hK ho σ τ hM i) (r0 i)
      _ ≤ _ := by rw [← sum_mul]; exact mul_le_mul_of_nonneg_right hW (by positivity)
  have p3 : ∑ i, ∑ l, (∑ b, ρ b l * Λ b l) * N i l ≤ K₀ * D * (μ * K₂) := by
    calc _ = ∑ l, (∑ b, ρ b l * Λ b l) * ∑ i, N i l := by
          rw [sum_comm]; exact sum_congr rfl fun i _ => (mul_sum _ _ _).symm
      _ ≤ ∑ l, (∑ b, ρ b l * Λ b l) * (μ * K₂) := sum_le_sum fun i _ =>
          mul_le_mul_of_nonneg_left (op_col hK ho σ τ hM i) (r0 i)
      _ ≤ _ := by rw [← sum_mul]; exact mul_le_mul_of_nonneg_right hW (by positivity)
  set B : ℝ := K₀ ^ 2 * K₂ * μ * D with hB
  have hB0 : 0 ≤ B := by positivity
  have pw : ∀ m ≤ 8, C ^ m ≤ C ^ 8 := fun m hm => pow_le_pow_right₀ hC hm
  calc _ ≤ C ^ 2 * K₀ * (K₀ * D * (μ * K₂)) + C ^ 3 * K₀ ^ 2 * (C * (μ * K₂ * D * (C + C ^ 2 / 2 + C ^ 4))) +
        C ^ 3 * K₀ * (K₀ * D * (μ * K₂)) := hexp.trans (add_le_add (add_le_add
          (mul_le_mul_of_nonneg_left p1 (by positivity)) (mul_le_mul_of_nonneg_left hmid (by positivity)))
          (mul_le_mul_of_nonneg_left p3 (by positivity)))
    _ = (C ^ 2 + C ^ 3 + C ^ 5 + C ^ 6 / 2 + C ^ 8) * B := by rw [hB]; ring
    _ ≤ (5 * C ^ 8) * B := mul_le_mul_of_nonneg_right (by
        linarith [pw 2 (by norm_num), pw 3 (by norm_num), pw 5 (by norm_num), pw 6 (by norm_num),
          pow_nonneg hC0 6, pow_nonneg hC0 8]) hB0
    _ = _ := by ring

end

end Anderson3D.Msd
