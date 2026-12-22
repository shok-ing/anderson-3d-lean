import Anderson3D.GapALRec
import Anderson3D.GapAPreMain

/-!
# Part A, prefix legality: the comparison form of a prefix

`schur_le`: the graph form with the Schur complement weights is at most the original form (the trace
is a minimum). No connectivity is needed: if the eliminated block is singular the correction is `0`.
-/

namespace Anderson3D.OrdinaryTile.GapAPre

open scoped BigOperators Matrix ComplexOrder Matrix.Norms.L2Operator
open Anderson3D Anderson3D.StageState Anderson3D.GapA.Exec Anderson3D.GapAL
open AndersonTools

noncomputable section

section Schur

variable {α ι : Type*} [Fintype α] [DecidableEq α] [Fintype ι]

/-- Block of the graph Laplacian on the eliminated ports. -/
def elimD (W : α → α → ℝ) (B : α → ι → ℝ) : Matrix α α ℝ := fun u v =>
  if u = v then (∑ v' : α, if v' = u then 0 else W u v') + ∑ b, B u b else -W u v

lemma elimD_one (W : α → α → ℝ) (B : α → ι → ℝ) (u : α) :
    ∑ v, elimD W B u v = ∑ b, B u b := by
  have h : ∀ v, elimD W B u v = (if v = u then (∑ v' : α, if v' = u then 0 else W u v') + ∑ b, B u b
      else 0) - (if v = u then 0 else W u v) := by
    intro v
    unfold elimD
    by_cases hv : u = v
    · subst hv; simp
    · rw [ite_eq_right hv, ite_eq_right (Ne.symm hv), ite_eq_right (Ne.symm hv)]; ring
  simp_rw [h]
  rw [Finset.sum_sub_distrib, Finset.sum_ite_eq' Finset.univ u, ite_eq_left (Finset.mem_univ u)]
  ring

lemma elimD_symm {W : α → α → ℝ} (hW : ∀ u v, W v u = W u v) (B : α → ι → ℝ) :
    (elimD W B)ᵀ = elimD W B := by
  ext u v
  rw [Matrix.transpose_apply]
  unfold elimD
  by_cases h : u = v
  · subst h; rfl
  · rw [ite_eq_right h, ite_eq_right (Ne.symm h), hW]

lemma elimD_form {W : α → α → ℝ} (hW : ∀ u v, W v u = W u v) (B : α → ι → ℝ) (y : α → ℝ) :
    y ⬝ᵥ (elimD W B *ᵥ y) =
      (1 / 2 : ℝ) * ∑ u, ∑ v, W u v * (y u - y v) ^ 2 + ∑ u, (∑ b, B u b) * y u ^ 2 := by
  have h1 : ∀ u, (elimD W B *ᵥ y) u = ∑ v, W u v * (y u - y v) + (∑ b, B u b) * y u := by
    intro u
    have h : ∀ v, elimD W B u v * y v =
        elimD W B u v * y u + W u v * (y u - y v) := by
      intro v
      unfold elimD
      by_cases hv : u = v
      · subst hv; ring
      · rw [ite_eq_right hv]; ring
    change ∑ v, elimD W B u v * y v = _
    simp_rw [h]
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, elimD_one]; ring
  have h2 : ∑ u, ∑ v, W u v * (y u * (y u - y v)) = ∑ u, ∑ v, W u v * (y v * (y v - y u)) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by rw [hW]
  have h3 : ∑ u, ∑ v, W u v * (y u - y v) ^ 2 =
      ∑ u, ∑ v, W u v * (y u * (y u - y v)) + ∑ u, ∑ v, W u v * (y v * (y v - y u)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun v _ => by ring
  rw [h3, ← h2]
  unfold dotProduct
  simp_rw [h1, mul_add]
  rw [Finset.sum_add_distrib]
  have h4 : ∀ u, y u * ∑ v, W u v * (y u - y v) = ∑ v, W u v * (y u * (y u - y v)) := by
    intro u; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun v _ => by ring
  simp_rw [h4]
  have h5 : ∀ u, y u * ((∑ b, B u b) * y u) = (∑ b, B u b) * y u ^ 2 := fun u => by ring
  simp_rw [h5]; ring

/-- Schur weights. -/
def schurW (W : α → α → ℝ) (B : α → ι → ℝ) (a b : ι) : ℝ :=
  ∑ u, ∑ v, B u a * (elimD W B)⁻¹ u v * B v b

/-- **The Schur weights give the minimum over the eliminated ports**, real case. -/
theorem schur_real {W : α → α → ℝ} (hW : ∀ u v, W v u = W u v) (hW0 : ∀ u v, 0 ≤ W u v)
    {B : α → ι → ℝ} (hB : ∀ u a, 0 ≤ B u a) (y : α → ℝ) (x : ι → ℝ) :
    (1 / 2 : ℝ) * ∑ a, ∑ b, schurW W B a b * (x a - x b) ^ 2 ≤
      (1 / 2 : ℝ) * ∑ u, ∑ v, W u v * (y u - y v) ^ 2 + ∑ u, ∑ a, B u a * (y u - x a) ^ 2 := by
  have hpos : 0 ≤ (1 / 2 : ℝ) * ∑ u, ∑ v, W u v * (y u - y v) ^ 2 + ∑ u, ∑ a, B u a * (y u - x a) ^ 2 :=
    add_nonneg (mul_nonneg (by norm_num) (Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun v _ =>
      mul_nonneg (hW0 u v) (sq_nonneg _))) (Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun a _ =>
      mul_nonneg (hB u a) (sq_nonneg _))
  set D := elimD W B with hD
  by_cases hdet : IsUnit D.det
  swap
  · have h0 : D⁻¹ = 0 := by rw [Matrix.inv_def, Ring.inverse_non_unit _ hdet, zero_smul]
    have h1 : ∀ a b, schurW W B a b = 0 := fun a b => by
      unfold schurW; rw [← hD, h0]; simp
    simp_rw [h1]; simpa using hpos
  have hsym : Dᵀ = D := elimD_symm hW B
  have hisym : (D⁻¹)ᵀ = D⁻¹ := by rw [Matrix.transpose_nonsing_inv, hsym]
  set β : α → ℝ := fun u => ∑ b, B u b with hβ
  have hDone : D *ᵥ (fun _ => 1) = β := by
    funext u
    change ∑ v, D u v * 1 = _
    simp_rw [mul_one]; exact elimD_one W B u
  have hinv1 : D⁻¹ *ᵥ β = fun _ => 1 := by
    rw [← hDone, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]
  set g : α → ℝ := fun u => ∑ a, B u a * x a with hg
  set z : α → ℝ := D⁻¹ *ᵥ g with hz
  have hDz : D *ᵥ z = g := by
    rw [hz, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
  -- row sums of the Schur weights
  have hrow : ∀ a, ∑ b, schurW W B a b = ∑ u, B u a := by
    intro a
    unfold schurW
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.sum_comm]
    have : ∀ v, ∑ b, B u a * D⁻¹ u v * B v b = B u a * (D⁻¹ u v * β v) := by
      intro v; rw [← Finset.mul_sum]; ring
    simp_rw [← hD, this]
    rw [← Finset.mul_sum]
    have h2 := congrFun hinv1 u
    change ∑ v, D⁻¹ u v * β v = 1 at h2
    rw [h2, mul_one]
  have hssym : ∀ a b, schurW W B b a = schurW W B a b := by
    intro a b
    unfold schurW
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
    rw [← hD, show D⁻¹ v u = D⁻¹ u v from congrFun (congrFun hisym u) v]; ring
  have hquad : ∑ a, ∑ b, schurW W B a b * (x a * x b) = g ⬝ᵥ z := by
    have h1 : ∀ a b, schurW W B a b * (x a * x b) =
        ∑ u, ∑ v, (B u a * x a) * (D⁻¹ u v * (B v b * x b)) := by
      intro a b
      unfold schurW
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun v _ => by rw [← hD]; ring
    simp_rw [h1]
    have h2 : ∀ u, g u * z u = ∑ a, ∑ b, ∑ v, (B u a * x a) * (D⁻¹ u v * (B v b * x b)) := by
      intro u
      change (∑ a, B u a * x a) * ∑ v, D⁻¹ u v * ∑ b, B v b * x b = _
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum, Finset.sum_comm]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [← Finset.mul_sum, ← Finset.mul_sum]
    unfold dotProduct
    simp_rw [h2]
    symm
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_comm
  have hleft : (1 / 2 : ℝ) * ∑ a, ∑ b, schurW W B a b * (x a - x b) ^ 2 =
      ∑ u, ∑ a, B u a * x a ^ 2 - g ⬝ᵥ z := by
    have h1 : ∑ a, ∑ b, schurW W B a b * (x a - x b) ^ 2 =
        ∑ a, ∑ b, schurW W B a b * x a ^ 2 + ∑ a, ∑ b, schurW W B a b * x b ^ 2 -
          2 * ∑ a, ∑ b, schurW W B a b * (x a * x b) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun b _ => by ring
    have h2 : ∑ a, ∑ b, schurW W B a b * x b ^ 2 = ∑ a, ∑ b, schurW W B a b * x a ^ 2 := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by rw [hssym]
    have h3 : ∑ a, ∑ b, schurW W B a b * x a ^ 2 = ∑ u, ∑ a, B u a * x a ^ 2 := by
      rw [Finset.sum_comm (s := (Finset.univ : Finset α))]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← Finset.sum_mul, hrow, Finset.sum_mul]
    rw [h1, h2, h3, hquad]; ring
  have hright : (1 / 2 : ℝ) * ∑ u, ∑ v, W u v * (y u - y v) ^ 2 + ∑ u, ∑ a, B u a * (y u - x a) ^ 2 =
      y ⬝ᵥ (D *ᵥ y) - 2 * (y ⬝ᵥ g) + ∑ u, ∑ a, B u a * x a ^ 2 := by
    rw [elimD_form hW B y]
    have h1 : ∑ u, ∑ a, B u a * (y u - x a) ^ 2 =
        ∑ u, (∑ a, B u a) * y u ^ 2 - 2 * (y ⬝ᵥ g) + ∑ u, ∑ a, B u a * x a ^ 2 := by
      unfold dotProduct
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [hg]; dsimp only
      rw [Finset.sum_mul, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
        ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun a _ => by ring
    rw [h1]; ring
  have hsq : 0 ≤ (y - z) ⬝ᵥ (D *ᵥ (y - z)) := by
    rw [elimD_form hW B]
    exact add_nonneg (mul_nonneg (by norm_num) (Finset.sum_nonneg fun u _ => Finset.sum_nonneg
      fun v _ => mul_nonneg (hW0 u v) (sq_nonneg _)))
      (Finset.sum_nonneg fun u _ => mul_nonneg (Finset.sum_nonneg fun b _ => hB u b) (sq_nonneg _))
  have hzDy : z ⬝ᵥ (D *ᵥ y) = y ⬝ᵥ g := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hsym, hDz, dotProduct_comm]
  rw [Matrix.mulVec_sub, hDz, sub_dotProduct, dotProduct_sub, dotProduct_sub, hzDy,
    dotProduct_comm z g] at hsq
  rw [hleft, hright]
  linarith

/-- The complex case, by real and imaginary parts. -/
theorem schur_le {W : α → α → ℝ} (hW : ∀ u v, W v u = W u v) (hW0 : ∀ u v, 0 ≤ W u v)
    {B : α → ι → ℝ} (hB : ∀ u a, 0 ≤ B u a) (y : α → ℂ) (x : ι → ℂ) :
    (1 / 2 : ℝ) * ∑ a, ∑ b, schurW W B a b * ‖x a - x b‖ ^ 2 ≤
      (1 / 2 : ℝ) * ∑ u, ∑ v, W u v * ‖y u - y v‖ ^ 2 + ∑ u, ∑ a, B u a * ‖y u - x a‖ ^ 2 := by
  have hn : ∀ c : ℝ, ∀ p q : ℂ, c * ‖p - q‖ ^ 2 = c * (p.re - q.re) ^ 2 + c * (p.im - q.im) ^ 2 := by
    intro c p q
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re, Complex.sub_im]; ring
  have h1 := schur_real hW hW0 hB (fun u => (y u).re) (fun a => (x a).re)
  have h2 := schur_real hW hW0 hB (fun u => (y u).im) (fun a => (x a).im)
  simp_rw [hn, Finset.sum_add_distrib]
  linarith

end Schur

end

end Anderson3D.OrdinaryTile.GapAPre
