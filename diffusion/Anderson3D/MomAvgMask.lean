import Anderson3D.MomAvgReduce

/-!
# Step 23, second part: the truncation of the masked resolvent

With the notation of `MomAvgReduce`: `gs = (H - e - i t P)⁻¹` and `yt = t P_D gs P_D`.

* `hs_weight`: `t² Σ_{i, l ∈ D} m_i ^ s |gs_il|² ≤ K t Σ_i m_i ^ (2 s + 12)`.
* `op_small`: on `{m ≤ h}` the norm of `yt` is at most `2 K h ^ 3`.
* `exists_trunc_mask`: for `M ≥ 4 K h ^ 3` there is a truncation of `yt` at norm `M` whose defect has rank at most
  `8 K₃ t Σ_i m_i ^ (2 s + 12) / (h ^ s M ^ 2)`.
-/

set_option linter.unusedSectionVars false

namespace Anderson3D.Msd

open Finset Matrix AndersonTools.Traces
open scoped BigOperators ComplexOrder

noncomputable section

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The masked resolvent at a real energy. -/
def gs (H : Matrix n n ℂ) (P : Finset n) (t e : ℝ) : Matrix n n ℂ := (mz H P t (e : ℂ))⁻¹

/-- Its compression to the active set, in clock units. -/
def yt (H : Matrix n n ℂ) (P D : Finset n) (t e : ℝ) : Matrix n n ℂ :=
  (t : ℂ) • (projMat D * gs H P t e * projMat D)

lemma yt_apply (H : Matrix n n ℂ) (P D : Finset n) (t e : ℝ) (i j : n) :
    yt H P D t e i j = if i ∈ D ∧ j ∈ D then (t : ℂ) * gs H P t e i j else 0 := by
  simp only [yt, projMat, Matrix.smul_apply, Matrix.mul_diagonal, Matrix.diagonal_mul, smul_eq_mul]
  by_cases h1 : i ∈ D <;> by_cases h2 : j ∈ D <;> simp [h1, h2]

lemma sum_mem_ite (S : Finset n) (f : n → ℝ) : ∑ i ∈ S, f i = ∑ i, if i ∈ S then f i else 0 := by
  rw [← sum_filter, filter_mem_eq_inter, univ_inter]

variable {H : Matrix n n ℂ} {P D : Finset n} {t e c C h₀ : ℝ} {w : n → ℂ} {U : Matrix n n ℂ} {m : n → ℝ}
  {ι : Type*} [Fintype ι] [DecidableEq ι] {Co Th Bb : ι → Finset n}

namespace EndPt

variable (hE : EndPt H P D t e c C w U)
include hE

lemma mul_gs : mz H P t (e : ℂ) * gs H P t e = 1 := mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hE.det)

lemma gs_symm (i j : n) : gs H P t e i j = gs H P t e j i := by
  have h : (mz H P t (e : ℂ))ᵀ = mz H P t (e : ℂ) := by
    simp only [mz, projMat, Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_one, Matrix.diagonal_transpose, hE.symm]
  have h2 : (gs H P t e)ᵀ = gs H P t e := by rw [gs, Matrix.transpose_nonsing_inv, h]
  exact congrFun (congrFun h2 j) i

/-- Dissipation of a solution of the masked equation. -/
lemma dissip (v : n → ℂ) : t * ∑ i ∈ P, ‖v i‖ ^ 2 = -(cInner v (mz H P t (e : ℂ) *ᵥ v)).im := by
  rw [mz_im hE.herm P t (e : ℂ) v, Complex.ofReal_im, zero_mul, zero_add, neg_neg]
  congr 1
  unfold vecNormSq
  rw [sum_mem_ite P]
  refine sum_congr rfl fun i _ => ?_
  rw [projMat, Matrix.mulVec_diagonal]; split_ifs <;> simp

lemma mul_col (l : n) : mz H P t (e : ℂ) *ᵥ (fun i => gs H P t e i l) = Pi.single l 1 := by
  funext i
  have h2 := congrFun (congrFun hE.mul_gs i) l
  simp only [Matrix.mul_apply, Matrix.one_apply] at h2
  simp only [Matrix.mulVec, dotProduct, Pi.single_apply, h2]

lemma ward (l : n) : t * ∑ i ∈ P, ‖gs H P t e i l‖ ^ 2 ≤ ‖gs H P t e l l‖ := by
  rw [hE.dissip, hE.mul_col]
  have h2 : cInner (fun i => gs H P t e i l) (Pi.single l (1 : ℂ)) = star (gs H P t e l l) := by
    simp [cInner, Pi.single_apply]
  rw [h2]
  refine (neg_le_abs _).trans ((Complex.abs_im_le_norm _).trans (le_of_eq (norm_star _)))

lemma col (hC : Clus H P m h₀ Co Th Bb) (ht : 0 < t) (ht1 : t ≤ 1) (hC1 : 1 ≤ C)
    (hh : 0 ≤ h₀) (hsm : ∀ i, 4 * C ^ 2 * (t * m i) ≤ 1) {φ : n → ℝ} (hφ : ∀ i, 0 ≤ φ i)
    (hφc : ∀ κ, ∀ i ∈ Bb κ, ∀ j ∈ Bb κ, φ i = φ j) {l : n} (hl : l ∈ D) :
    ∑ i ∈ D, φ i * ‖gs H P t e i l‖ ^ 2 ≤
      kR C h₀ * (φ l * m l ^ 3 + ∑ i ∈ P, φ i * m i ^ 3 * ‖gs H P t e i l‖ ^ 2) := by
  refine (removal_vec hE hC ht ht1 hC1 hh hsm hφ hφc (hE.mul_col l) fun i hi => ?_).trans (le_of_eq ?_)
  · exact Pi.single_eq_of_ne (fun h : i = l => hi (by rw [h]; exact hl)) _
  · congr 1
    simp only [mul_add, sum_add_distrib]
    congr 1
    · rw [sum_eq_single l (fun i _ hi => by rw [Pi.single_eq_of_ne hi]; simp) (by simp)]; simp
    · rw [sum_mem_ite P]
      refine sum_congr rfl fun i _ => ?_
      by_cases h : i ∈ P <;> simp [h]

/-- Rows of the final inverse. -/
lemma row_U (hc : 0 < c) (ht : 0 < t) {i : n} (hi : i ∈ D) : c * t * ∑ j ∈ D, ‖U i j‖ ^ 2 ≤ C := by
  set T := H - (e : ℂ) • 1 - diagonal fun i => (t : ℂ) * w i with hT
  have hs : Uᵀ = U := by
    have h : Tᵀ = T := by
      simp only [hT, Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_one, Matrix.diagonal_transpose, hE.symm]
    have h1 := congrArg Matrix.transpose hE.inv1
    rw [Matrix.transpose_mul, h, Matrix.transpose_one] at h1
    calc Uᵀ = Uᵀ * (T * U) := by rw [hE.inv1, mul_one]
      _ = _ := by rw [← mul_assoc, h1, one_mul]
  set v : n → ℂ := fun j => U j i with hv
  have h1 : T *ᵥ v = Pi.single i 1 := by
    funext j
    have h2 := congrFun (congrFun hE.inv1 j) i
    simp only [Matrix.mul_apply, Matrix.one_apply] at h2
    simp only [Matrix.mulVec, dotProduct, Pi.single_apply, hv, hT, h2]
  have h2 : cInner v (T *ᵥ v) = star (U i i) := by rw [h1]; simp [cInner, Pi.single_apply, hv]
  have h3 : (cInner v (T *ᵥ v)).im = -∑ j, t * (w j).im * ‖v j‖ ^ 2 := by
    rw [hT, Matrix.sub_mulVec, Matrix.sub_mulVec, cInner_sub_right, cInner_sub_right, Matrix.smul_mulVec,
      Matrix.one_mulVec, cInner_smul_right, cInner_self, Complex.sub_im, Complex.sub_im, cInner_herm_im hE.herm]
    have h4 : (cInner v ((diagonal fun i => (t : ℂ) * w i) *ᵥ v)).im = ∑ j, t * (w j).im * ‖v j‖ ^ 2 := by
      rw [cInner, Complex.im_sum]
      refine sum_congr rfl fun j _ => ?_
      rw [Matrix.mulVec_diagonal]
      have : star (v j) * (t * w j * v j) = ((t * ‖v j‖ ^ 2 : ℝ) : ℂ) * w j := by
        rw [show star (v j) * (t * w j * v j) = t * w j * (star (v j) * v j) by ring, Complex.star_def, Complex.conj_mul']
        push_cast; ring
      rw [this, Complex.im_ofReal_mul]; ring
    rw [h4]; simp
  have h5 : ∑ j, t * (w j).im * ‖v j‖ ^ 2 = (U i i).im := by
    rw [h2, Complex.star_def, Complex.conj_im] at h3; linarith
  have h6 : c * t * ∑ j ∈ D, ‖U i j‖ ^ 2 ≤ ∑ j, t * (w j).im * ‖v j‖ ^ 2 := by
    rw [mul_sum]
    have h7 : ∀ j, 0 ≤ t * (w j).im * ‖v j‖ ^ 2 := fun j => by
      by_cases hj : j ∈ D
      · have h8 : 0 ≤ (w j).im := hc.le.trans (hE.w_im j hj); positivity
      · rw [hE.w_off j hj]; simp
    refine le_trans (sum_le_sum fun j hj => ?_) (sum_le_sum_of_subset_of_nonneg (subset_univ D) fun j _ _ => h7 j)
    have e1 : U i j = v j := congrFun (congrFun hs j) i
    rw [e1]
    exact mul_le_mul_of_nonneg_right (by nlinarith [hE.w_im j hj]) (sq_nonneg _)
  exact h6.trans (h5.le.trans ((le_abs_self _).trans ((Complex.abs_im_le_norm _).trans (hE.ent i hi i hi))))

/-- The masked resolvent in terms of the final inverse. -/
lemma gs_eq : gs H P t e = U + U * (diagonal fun i => (t : ℂ) * (Complex.I * (if i ∈ P then 1 else 0) - w i)) * gs H P t e := by
  have h1 : (diagonal fun i => (t : ℂ) * (Complex.I * (if i ∈ P then 1 else 0) - w i)) =
      (H - (e : ℂ) • 1 - diagonal fun i => (t : ℂ) * w i) - mz H P t (e : ℂ) := by
    have : (diagonal fun i => (t : ℂ) * (Complex.I * (if i ∈ P then 1 else 0) - w i)) =
        (Complex.I * t) • projMat P - diagonal fun i => (t : ℂ) * w i := by
      rw [projMat, ← diagonal_smul, diagonal_sub]
      congr 1; funext i; simp only [Pi.smul_apply, smul_eq_mul]; ring
    rw [this, mz]; abel
  rw [h1, mul_sub, sub_mul, hE.inv2, one_mul, mul_assoc, hE.mul_gs, mul_one]; abel

/-- Bound of a diagonal entry by a weighted column. -/
lemma diag_sq (hC : Clus H P m h₀ Co Th Bb) (hc : 0 < c) (ht : 0 < t) (ht1 : t ≤ 1) (hC1 : 1 ≤ C)
    (hh : 0 ≤ h₀) (hsm : ∀ i, 4 * C ^ 2 * (t * m i) ≤ 1) {i : n} (hi : i ∈ P) :
    ‖gs H P t e i i‖ ^ 2 ≤ (2 * C ^ 2 + 8 * C ^ 3 * kR C h₀ / c) *
      (1 + m i ^ 3 + t * ∑ j ∈ P, m j ^ 3 * ‖gs H P t e j i‖ ^ 2) := by
  have hiD := hE.sub hi
  have hC0 : 0 < C := by linarith
  have hK := kR_one C h₀
  have hK0 : 0 < kR C h₀ := by linarith
  set S := ∑ j ∈ D, ‖gs H P t e j i‖ ^ 2 with hS
  set R := ∑ j ∈ D, ‖U i j‖ ^ 2 with hR
  have hS0 : 0 ≤ S := sum_nonneg fun _ _ => sq_nonneg _
  have hR0 : 0 ≤ R := sum_nonneg fun _ _ => sq_nonneg _
  set X := ∑ j ∈ D, ‖U i j‖ * ‖gs H P t e j i‖ with hX
  have hX0 : 0 ≤ X := sum_nonneg fun _ _ => by positivity
  have h1 : ‖gs H P t e i i‖ ≤ C + 2 * C * t * X := by
    have e1 := congrFun (congrFun hE.gs_eq i) i
    rw [e1, Matrix.add_apply, Matrix.mul_apply]
    refine (norm_add_le _ _).trans (add_le_add (hE.ent i hiD i hiD) ((norm_sum_le _ _).trans ?_))
    rw [hX, mul_sum, sum_mem_ite D]
    refine sum_le_sum fun j _ => ?_
    rw [Matrix.mul_diagonal, norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht]
    by_cases h2 : j ∈ D
    · rw [ite_eq_left h2]
      have h3 : ‖Complex.I * (if j ∈ P then 1 else 0) - w j‖ ≤ 2 * C := by
        refine (norm_sub_le _ _).trans ?_
        have : ‖Complex.I * (if j ∈ P then 1 else 0)‖ ≤ 1 := by split_ifs <;> simp
        linarith [hE.w_norm j]
      have h4 := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ ‖U i j‖ * t * ‖gs H P t e j i‖)
      linarith
    · rw [ite_eq_right h2, ite_eq_right fun h => h2 (hE.sub h), hE.w_off j h2]; simp
  have h2 : X ^ 2 ≤ R * S := sum_mul_sq_le_sq_mul_sq _ _ _
  have h3 : t * R ≤ C / c := by
    rw [le_div_iff₀ hc]; have := hE.row_U hc ht hiD; linarith
  have h4 : S ≤ kR C h₀ * (m i ^ 3 + ∑ j ∈ P, m j ^ 3 * ‖gs H P t e j i‖ ^ 2) := by
    have := hE.col hC ht ht1 hC1 hh hsm (φ := fun _ => 1) (fun _ => zero_le_one) (fun _ _ _ _ _ => rfl) hiD
    simpa using this
  set V := ∑ j ∈ P, m j ^ 3 * ‖gs H P t e j i‖ ^ 2 with hV
  have hm : 1 ≤ m i ^ 3 := one_le_pow₀ (hC.one_le i)
  have hV0 : 0 ≤ V := sum_nonneg fun j _ => mul_nonneg (pow_nonneg (zero_le_one.trans (hC.one_le j)) 3) (sq_nonneg _)
  have h5 : (t * R) * (t * S) ≤ C / c * (t * (kR C h₀ * (m i ^ 3 + V))) :=
    mul_le_mul h3 (mul_le_mul_of_nonneg_left h4 ht.le) (by positivity) (by positivity)
  have hq : 0 ≤ 8 * C ^ 3 * kR C h₀ / c := by positivity
  calc _ ≤ (C + 2 * C * t * X) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    _ ≤ 2 * C ^ 2 + 8 * C ^ 2 * t ^ 2 * X ^ 2 := by nlinarith [sq_nonneg (C - 2 * C * t * X)]
    _ ≤ 2 * C ^ 2 + 8 * C ^ 2 * t ^ 2 * (R * S) := add_le_add_right (mul_le_mul_of_nonneg_left h2 (by positivity)) _
    _ = 2 * C ^ 2 + 8 * C ^ 2 * ((t * R) * (t * S)) := by ring
    _ ≤ 2 * C ^ 2 + 8 * C ^ 2 * (C / c * (t * (kR C h₀ * (m i ^ 3 + V)))) :=
        add_le_add_right (mul_le_mul_of_nonneg_left h5 (by positivity)) _
    _ = 2 * C ^ 2 + 8 * C ^ 3 * kR C h₀ / c * (t * m i ^ 3 + t * V) := by ring
    _ ≤ 2 * C ^ 2 * (1 + m i ^ 3 + t * V) + 8 * C ^ 3 * kR C h₀ / c * (1 + m i ^ 3 + t * V) := by
        refine add_le_add ?_ (mul_le_mul_of_nonneg_left ?_ hq)
        · exact le_mul_of_one_le_right (by positivity) (by nlinarith [mul_nonneg ht.le hV0])
        · nlinarith
    _ = _ := by ring

end EndPt

/-- Constant of `diag_sq`. -/
def kD (c C h₀ : ℝ) : ℝ := 2 * C ^ 2 + 8 * C ^ 3 * kR C h₀ / c

lemma kD_one {c C : ℝ} (h₀ : ℝ) (hc : 0 < c) (hC1 : 1 ≤ C) : 1 ≤ kD c C h₀ := by
  have hK := kR_one C h₀
  have hK0 : 0 < kR C h₀ := by linarith
  have hC0 : 0 < C := by linarith
  have : 0 ≤ 8 * C ^ 3 * kR C h₀ / c := by positivity
  unfold kD; nlinarith

/-- Constant of `hs_weight`. -/
def kS (c C h₀ : ℝ) : ℝ := 2 * kR C h₀ ^ 2 * (2 + 5 * kD c C h₀ ^ 2)

namespace EndPt

variable (hE : EndPt H P D t e c C w U) (hC : Clus H P m h₀ Co Th Bb) (hc : 0 < c) (ht : 0 < t) (ht1 : t ≤ 1) (hC1 : 1 ≤ C)
  (hh : 0 ≤ h₀) (hsm : ∀ i, 4 * C ^ 2 * (t * m i) ≤ 1)
include hE hC hc ht ht1 hC1 hh hsm

/-- Second moment of the diagonal. -/
lemma diag_sum : ∑ i ∈ P, ‖gs H P t e i i‖ ^ 2 ≤ 5 * kD c C h₀ ^ 2 * ∑ i ∈ P, m i ^ 6 := by
  set K₂ := kD c C h₀ with hK₂
  have hK1 : 1 ≤ K₂ := kD_one h₀ hc hC1
  set a : n → ℝ := fun i => ‖gs H P t e i i‖ with ha
  have hm0 : ∀ i, 0 ≤ m i := fun i => zero_le_one.trans (hC.one_le i)
  have h1 : ∑ i ∈ P, a i ^ 2 ≤ K₂ * (2 * ∑ i ∈ P, m i ^ 3 + ∑ j ∈ P, m j ^ 3 * a j) := by
    calc _ ≤ ∑ i ∈ P, K₂ * (2 * m i ^ 3 + t * ∑ j ∈ P, m j ^ 3 * ‖gs H P t e j i‖ ^ 2) := by
          refine sum_le_sum fun i hi => (hE.diag_sq hC hc ht ht1 hC1 hh hsm hi).trans ?_
          have : 1 ≤ m i ^ 3 := one_le_pow₀ (hC.one_le i)
          exact mul_le_mul_of_nonneg_left (by linarith) (by linarith : (0 : ℝ) ≤ K₂)
      _ = K₂ * (2 * ∑ i ∈ P, m i ^ 3 + ∑ j ∈ P, m j ^ 3 * (t * ∑ i ∈ P, ‖gs H P t e i j‖ ^ 2)) := by
          rw [← mul_sum, sum_add_distrib, ← mul_sum, ← mul_sum, sum_comm]
          congr 2
          rw [mul_sum]
          refine sum_congr rfl fun j _ => ?_
          rw [← mul_sum, sum_congr rfl fun i _ => by rw [hE.gs_symm j i]]; ring
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_left (add_le_add_right (sum_le_sum fun j _ => ?_) _) (by linarith)
          exact mul_le_mul_of_nonneg_left (hE.ward j) (pow_nonneg (hm0 j) 3)
  have h2 : ∀ i ∈ P, K₂ * (2 * m i ^ 3 + m i ^ 3 * a i) ≤ 5 / 2 * K₂ ^ 2 * m i ^ 6 + a i ^ 2 / 2 := fun i _ => by
    have g1 : 1 ≤ m i ^ 3 := one_le_pow₀ (hC.one_le i)
    have g2 : m i ^ 6 = (m i ^ 3) ^ 2 := by ring
    rw [g2]
    have g3 : K₂ * m i ^ 3 ≤ (K₂ * m i ^ 3) ^ 2 := by
      have : 1 ≤ K₂ * m i ^ 3 := one_le_mul_of_one_le_of_one_le hK1 g1
      nlinarith
    nlinarith [sq_nonneg (K₂ * m i ^ 3 - a i)]
  have h3 := sum_le_sum h2
  rw [← mul_sum, sum_add_distrib, ← mul_sum, sum_add_distrib, ← mul_sum, ← sum_div] at h3
  linarith

/-- **Weighted Hilbert-Schmidt bound.** -/
theorem hs_weight (s : ℕ) : t ^ 2 * ∑ l ∈ D, ∑ i ∈ D, m i ^ s * ‖gs H P t e i l‖ ^ 2 ≤
    kS c C h₀ * t * ∑ i, m i ^ (2 * s + 12) := by
  set K := kR C h₀ with hK
  have hK1 : 1 ≤ K := kR_one C h₀
  have hK0 : 0 < K := by linarith
  set g : n → n → ℝ := fun i l => ‖gs H P t e i l‖ ^ 2 with hg
  have hg0 : ∀ i l, 0 ≤ g i l := fun _ _ => sq_nonneg _
  have hgs : ∀ i l, g i l = g l i := fun i l => by simp only [hg]; rw [hE.gs_symm]
  set a : n → ℝ := fun i => ‖gs H P t e i i‖ with ha
  have ha0 : ∀ i, 0 ≤ a i := fun _ => norm_nonneg _
  have hm0 : ∀ i, 0 ≤ m i := fun i => zero_le_one.trans (hC.one_le i)
  have hmc : ∀ s : ℕ, ∀ κ, ∀ i ∈ Bb κ, ∀ j ∈ Bb κ, m i ^ s = m j ^ s := fun s κ i hi j hj => by rw [hC.const κ i hi j hj]
  have h1 : ∑ l ∈ D, ∑ i ∈ D, m i ^ s * g i l ≤ K * (∑ l ∈ D, m l ^ (s + 3) + ∑ i ∈ P, m i ^ (s + 3) * ∑ l ∈ D, g l i) := by
    calc _ ≤ ∑ l ∈ D, K * (m l ^ s * m l ^ 3 + ∑ i ∈ P, m i ^ s * m i ^ 3 * g i l) :=
          sum_le_sum fun l hl => hE.col hC ht ht1 hC1 hh hsm (fun i => pow_nonneg (hm0 i) s) (hmc s) hl
      _ = _ := by
          rw [← mul_sum, sum_add_distrib, sum_comm (s := D)]
          congr 2
          · exact sum_congr rfl fun l _ => by rw [pow_add]
          · refine sum_congr rfl fun i _ => ?_
            rw [mul_sum]
            exact sum_congr rfl fun l _ => by rw [pow_add, hgs i l]
  set Q := ∑ i ∈ P, ∑ l ∈ P, m i ^ (s + 3) * m l ^ 3 * g l i with hQ
  have h2 : ∑ i ∈ P, m i ^ (s + 3) * ∑ l ∈ D, g l i ≤ K * (∑ i ∈ P, m i ^ (s + 6) + Q) := by
    calc _ ≤ ∑ i ∈ P, m i ^ (s + 3) * (K * (m i ^ 3 + ∑ l ∈ P, m l ^ 3 * g l i)) := by
          refine sum_le_sum fun i hi => mul_le_mul_of_nonneg_left ?_ (pow_nonneg (hm0 i) _)
          have := hE.col hC ht ht1 hC1 hh hsm (φ := fun _ => 1) (fun _ => zero_le_one) (fun _ _ _ _ _ => rfl) (hE.sub hi)
          simpa using this
      _ = _ := by
          rw [hQ, ← sum_add_distrib, mul_sum]
          refine sum_congr rfl fun i _ => ?_
          rw [show s + 6 = s + 3 + 3 by ring, pow_add (m i) (s + 3) 3]
          have : ∑ l ∈ P, m i ^ (s + 3) * m l ^ 3 * g l i = m i ^ (s + 3) * ∑ l ∈ P, m l ^ 3 * g l i := by
            rw [mul_sum]; exact sum_congr rfl fun l _ => by ring
          rw [this]; ring
  have h3 : t * Q ≤ 2 * ∑ i ∈ P, m i ^ (s + 6) * a i := by
    have p1 : ∀ i l, m i ^ (s + 3) * m l ^ 3 * g l i ≤ (m i ^ (s + 6) + m l ^ (s + 6)) * g l i := fun i l => by
      refine mul_le_mul_of_nonneg_right ?_ (hg0 _ _)
      have q1 := pow_nonneg (hm0 i) (s + 6)
      have q2 := pow_nonneg (hm0 l) (s + 6)
      rcases le_total (m i) (m l) with h | h
      · calc _ ≤ m l ^ (s + 3) * m l ^ 3 := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (hm0 i) h _) (pow_nonneg (hm0 l) 3)
          _ = m l ^ (s + 6) := by rw [← pow_add]
          _ ≤ _ := by linarith
      · calc _ ≤ m i ^ (s + 3) * m i ^ 3 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hm0 l) h _) (pow_nonneg (hm0 i) _)
          _ = m i ^ (s + 6) := by rw [← pow_add]
          _ ≤ _ := by linarith
    have p2 : ∑ i ∈ P, ∑ l ∈ P, (m i ^ (s + 6) + m l ^ (s + 6)) * g l i = 2 * ∑ i ∈ P, m i ^ (s + 6) * ∑ l ∈ P, g l i := by
      simp only [add_mul, sum_add_distrib]
      rw [sum_comm (f := fun i l => m l ^ (s + 6) * g l i), two_mul]
      congr 1
      · exact sum_congr rfl fun i _ => by rw [mul_sum]
      · exact sum_congr rfl fun i _ => by rw [mul_sum]; exact sum_congr rfl fun l _ => by rw [hgs i l]
    calc _ ≤ t * (2 * ∑ i ∈ P, m i ^ (s + 6) * ∑ l ∈ P, g l i) :=
          mul_le_mul_of_nonneg_left ((sum_le_sum fun i _ => sum_le_sum fun l _ => p1 i l).trans p2.le) ht.le
      _ = 2 * ∑ i ∈ P, m i ^ (s + 6) * (t * ∑ l ∈ P, g l i) := by
          rw [mul_left_comm, mul_sum]; congr 1; exact sum_congr rfl fun i _ => by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (sum_le_sum fun i _ =>
          mul_le_mul_of_nonneg_left (hE.ward i) (pow_nonneg (hm0 i) _)) (by norm_num)
  set W := ∑ i, m i ^ (2 * s + 12) with hW
  have hsub : ∀ (S : Finset n) (k : ℕ), k ≤ 2 * s + 12 → ∑ i ∈ S, m i ^ k ≤ W := fun S k hk =>
    (sum_le_sum_of_subset_of_nonneg (subset_univ S) fun i _ _ => pow_nonneg (hm0 i) _).trans
      (sum_le_sum fun i _ => pow_le_pow_right₀ (hC.one_le i) hk)
  have h4 : ∑ i ∈ P, m i ^ (s + 6) * a i ≤ W + 5 * kD c C h₀ ^ 2 * W := by
    calc _ ≤ ∑ i ∈ P, (m i ^ (2 * s + 12) + a i ^ 2) := sum_le_sum fun i _ => by
          have : m i ^ (2 * s + 12) = (m i ^ (s + 6)) ^ 2 := by rw [← pow_mul]; congr 1; ring
          rw [this]; nlinarith [sq_nonneg (m i ^ (s + 6) - a i), pow_nonneg (hm0 i) (s + 6), ha0 i]
      _ ≤ _ := by
          rw [sum_add_distrib]
          refine add_le_add (hsub P _ le_rfl) ((hE.diag_sum hC hc ht ht1 hC1 hh hsm).trans ?_)
          exact mul_le_mul_of_nonneg_left (hsub P 6 (by omega)) (by positivity)
  have hW0 : 0 ≤ W := sum_nonneg fun i _ => pow_nonneg (hm0 i) _
  have hKK : K ≤ K ^ 2 := by nlinarith
  have htt : t ^ 2 ≤ t := by nlinarith
  have i1 := hsub D (s + 3) (by omega)
  have i2 := hsub P (s + 6) (by omega)
  have h5 := h3.trans (mul_le_mul_of_nonneg_left h4 (by norm_num : (0 : ℝ) ≤ 2))
  have h6 : ∑ l ∈ D, ∑ i ∈ D, m i ^ s * g i l ≤ K * (W + K * (W + Q)) := by
    refine h1.trans (mul_le_mul_of_nonneg_left (add_le_add i1 (h2.trans ?_)) hK0.le)
    exact mul_le_mul_of_nonneg_left (by linarith) hK0.le
  calc _ ≤ t ^ 2 * (K * (W + K * (W + Q))) := mul_le_mul_of_nonneg_left h6 (sq_nonneg t)
    _ = (K * t ^ 2) * W + (K ^ 2 * t ^ 2) * W + K ^ 2 * t * (t * Q) := by ring
    _ ≤ (K ^ 2 * t) * W + (K ^ 2 * t) * W + K ^ 2 * t * (2 * (W + 5 * kD c C h₀ ^ 2 * W)) := by
        refine add_le_add (add_le_add ?_ ?_) (mul_le_mul_of_nonneg_left h5 (by positivity))
        · exact mul_le_mul_of_nonneg_right (mul_le_mul hKK htt (sq_nonneg _) (sq_nonneg _)) hW0
        · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left htt (sq_nonneg _)) hW0
    _ = kS c C h₀ * t * W := by unfold kS; ring

/-- **The part of the masked resolvent on small clusters is bounded.** -/
theorem op_small {h : ℝ} (hh1 : 1 ≤ h) :
    OpNormLe (projMat (univ.filter fun i => m i ≤ h) * yt H P D t e * projMat (univ.filter fun i => m i ≤ h))
      (2 * kR C h₀ * h ^ 3) := by
  set K := kR C h₀ with hK
  have hK1 : 1 ≤ K := kR_one C h₀
  have hK0 : 0 < K := by linarith
  have hh0 : 0 < h := by linarith
  have hm0 : ∀ i, 0 < m i := fun i => zero_lt_one.trans_le (hC.one_le i)
  set S := D.filter fun i => m i ≤ h with hS
  refine (opNormLe_iff_sq _ (by positivity)).2 fun u => ?_
  set f : n → ℂ := fun i => if i ∈ S then u i else 0 with hf
  set v := gs H P t e *ᵥ f with hv
  have e0 : ∀ i j, (projMat (univ.filter fun i => m i ≤ h) * yt H P D t e * projMat (univ.filter fun i => m i ≤ h)) i j =
      if i ∈ S then (if j ∈ S then (t : ℂ) * gs H P t e i j else 0) else 0 := by
    intro i j
    rw [projMat, Matrix.mul_diagonal, Matrix.diagonal_mul, yt_apply]
    simp only [hS, mem_filter, mem_univ, true_and]
    by_cases h1 : i ∈ D <;> by_cases h2 : j ∈ D <;> by_cases h3 : m i ≤ h <;> by_cases h4 : m j ≤ h <;> simp [h1, h2, h3, h4]
  have e1 : ∀ i, ((projMat (univ.filter fun i => m i ≤ h) * yt H P D t e * projMat (univ.filter fun i => m i ≤ h)) *ᵥ u) i =
      if i ∈ S then (t : ℂ) * v i else 0 := by
    intro i
    simp only [Matrix.mulVec, dotProduct, e0]
    by_cases hi : i ∈ S
    · simp only [hi, ↓reduceIte, hv, Matrix.mulVec, dotProduct, mul_sum, hf]
      refine sum_congr rfl fun j _ => ?_
      by_cases hj : j ∈ S <;> simp [hj, mul_assoc]
    · simp [hi]
  have e2 : vecNormSq ((projMat (univ.filter fun i => m i ≤ h) * yt H P D t e * projMat (univ.filter fun i => m i ≤ h)) *ᵥ u) =
      t ^ 2 * ∑ i ∈ S, ‖v i‖ ^ 2 := by
    unfold vecNormSq
    simp only [e1]
    rw [mul_sum, sum_mem_ite S]
    refine sum_congr rfl fun i _ => ?_
    split_ifs
    · rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    · simp
  have hfu : vecNormSq f ≤ vecNormSq u := sum_le_sum fun i _ => by
    simp only [hf]; split_ifs
    · exact le_rfl
    · simp
  have hmv : mz H P t (e : ℂ) *ᵥ v = f := by rw [hv, Matrix.mulVec_mulVec, hE.mul_gs, Matrix.one_mulVec]
  have h1 := removal_vec hE hC ht ht1 hC1 hh hsm (φ := fun i => (m i ^ 3)⁻¹) (fun i => by have := hm0 i; positivity)
    (fun κ i hi j hj => by simp only [hC.const κ i hi j hj]) hmv
    fun i hi => by simp only [hf, hS, mem_filter, hi, false_and, ↓reduceIte]
  have h2 : ∑ i, (m i ^ 3)⁻¹ * m i ^ 3 * (‖f i‖ ^ 2 + if i ∈ P then ‖v i‖ ^ 2 else 0) = vecNormSq f + ∑ i ∈ P, ‖v i‖ ^ 2 := by
    have : ∀ i, (m i ^ 3)⁻¹ * m i ^ 3 = 1 := fun i => inv_mul_cancel₀ (pow_pos (hm0 i) 3).ne'
    simp only [this, one_mul, sum_add_distrib]
    congr 1
    exact (sum_mem_ite _ _).symm
  rw [h2] at h1
  set x := t ^ 2 * ∑ i ∈ S, ‖v i‖ ^ 2 with hx
  have hx0 : 0 ≤ x := mul_nonneg (sq_nonneg t) (sum_nonneg fun _ _ => sq_nonneg _)
  set q := vecNormSq f with hq
  have hq0 : 0 ≤ q := vecNormSq_nonneg f
  have h3 : ∑ i ∈ S, ‖v i‖ ^ 2 ≤ h ^ 3 * (K * (q + ∑ i ∈ P, ‖v i‖ ^ 2)) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h1 (by positivity))
    rw [mul_sum]
    refine (sum_le_sum fun i hi => ?_).trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun i _ _ => ?_)
    · have h4 := (mem_filter.1 hi).2
      have h5 : m i ^ 3 ≤ h ^ 3 := pow_le_pow_left₀ (hm0 i).le h4 3
      have h6 : 1 ≤ h ^ 3 * (m i ^ 3)⁻¹ := by rw [← div_eq_mul_inv, le_div_iff₀ (pow_pos (hm0 i) 3)]; linarith
      rw [← mul_assoc]
      exact le_mul_of_one_le_left (sq_nonneg _) h6
    · have := hm0 i; positivity
  -- dissipation
  set y := t * ∑ i ∈ P, ‖v i‖ ^ 2 with hy
  have hy0 : 0 ≤ y := mul_nonneg ht.le (sum_nonneg fun _ _ => sq_nonneg _)
  have h4 : y ^ 2 * t ^ 2 ≤ x * q := by
    have h5 : y ≤ ∑ i ∈ S, ‖v i‖ * ‖f i‖ := by
      rw [hy, hE.dissip, hmv]
      refine (neg_le_abs _).trans ((Complex.abs_im_le_norm _).trans ?_)
      unfold cInner
      refine (norm_sum_le _ _).trans ?_
      rw [sum_mem_ite S]
      refine sum_le_sum fun i _ => ?_
      rw [norm_mul, norm_star]
      split_ifs with hi
      · exact le_rfl
      · simp only [hf, ite_eq_right hi, norm_zero, mul_zero, le_refl]
    have h6 : (∑ i ∈ S, ‖v i‖ * ‖f i‖) ^ 2 ≤ (∑ i ∈ S, ‖v i‖ ^ 2) * q :=
      (sum_mul_sq_le_sq_mul_sq _ _ _).trans (mul_le_mul_of_nonneg_left
        (sum_le_sum_of_subset_of_nonneg (subset_univ S) fun _ _ _ => sq_nonneg _) (sum_nonneg fun _ _ => sq_nonneg _))
    have h7 := pow_le_pow_left₀ hy0 h5 2
    calc _ ≤ ((∑ i ∈ S, ‖v i‖ ^ 2) * q) * t ^ 2 := mul_le_mul_of_nonneg_right (h7.trans h6) (sq_nonneg t)
      _ = _ := by rw [hx]; ring
  set B := K * h ^ 3 with hB
  have hB1 : 1 ≤ B := one_le_mul_of_one_le_of_one_le hK1 (one_le_pow₀ hh1)
  have h5 : x ≤ B * (q + t * y) := by
    calc x ≤ t ^ 2 * (h ^ 3 * (K * (q + ∑ i ∈ P, ‖v i‖ ^ 2))) := mul_le_mul_of_nonneg_left h3 (sq_nonneg t)
      _ = B * (t ^ 2 * q + t * y) := by rw [hy, hB]; ring
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_left (add_le_add_left ?_ _) (by linarith)
          exact mul_le_of_le_one_left hq0 (pow_le_one₀ ht.le ht1)
  rw [e2]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hfu (sq_nonneg _))
  have h6 : (2 * K * h ^ 3) ^ 2 * q = 4 * B ^ 2 * q := by rw [hB]; ring
  rw [h6]
  by_contra hcon
  push Not at hcon
  have k0 : B * q ≤ B ^ 2 * q := mul_le_mul_of_nonneg_right (by nlinarith) hq0
  have k2 : (B * (t * y)) ^ 2 ≤ x ^ 2 / 4 := by
    calc _ = B ^ 2 * (y ^ 2 * t ^ 2) := by ring
      _ ≤ B ^ 2 * (x * q) := mul_le_mul_of_nonneg_left h4 (sq_nonneg _)
      _ = x * (4 * B ^ 2 * q) / 4 := by ring
      _ ≤ x * x / 4 := by have := mul_le_mul_of_nonneg_left hcon.le hx0; linarith
      _ = _ := by ring
  have k3 : B * (t * y) ≤ x / 2 := by
    refine (abs_le_of_sq_le_sq' (?_ : (B * (t * y)) ^ 2 ≤ (x / 2) ^ 2) (by linarith)).2
    refine k2.trans (le_of_eq (by ring))
  have k4 : 0 ≤ B ^ 2 * q := by positivity
  linarith

/-- **Truncation of the masked resolvent.** -/
theorem exists_trunc_mask (s : ℕ) {h M : ℝ} (hh1 : 1 ≤ h) (hM : 4 * kR C h₀ * h ^ 3 ≤ M) :
    ∃ Q : Matrix n n ℂ, OpNormLe (yt H P D t e * Q) M ∧ OpNormLe Q 1 ∧
      ((yt H P D t e - yt H P D t e * Q).rank : ℝ) ≤ 8 * kS c C h₀ * t * (∑ i, m i ^ (2 * s + 12)) / (h ^ s * M ^ 2) := by
  have hK1 : 1 ≤ kR C h₀ := kR_one C h₀
  have hK0 : 0 < kR C h₀ := by linarith
  have hh0 : 0 < h := by linarith
  have hM0 : 0 < M := lt_of_lt_of_le (by positivity) hM
  have hm0 : ∀ i, 0 ≤ m i := fun i => zero_le_one.trans (hC.one_le i)
  set S := univ.filter fun i => m i ≤ h with hS
  set Y := yt H P D t e with hY
  set Y₁ := projMat S * Y * projMat S with hY₁
  have h1 : OpNormLe Y₁ (M / 2) := opNormLe_mono (hE.op_small hC hc ht ht1 hC1 hh hsm hh1) (by linarith)
  obtain ⟨Q, q1, q2, q3⟩ := exists_trunc_split (Y := Y) (Y₁ := Y₁) (Y₂ := Y - Y₁) (by abel) hM0 h1
  refine ⟨Q, q1, q2, q3.trans ?_⟩
  have hhs : 0 < h ^ s := by positivity
  have h2 : hsNormSq (Y - Y₁) ≤ 2 * (kS c C h₀ * t * ∑ i, m i ^ (2 * s + 12)) / h ^ s := by
    set g : n → n → ℝ := fun i l => if i ∈ D ∧ l ∈ D then t ^ 2 * ‖gs H P t e i l‖ ^ 2 else 0 with hg
    have hg0 : ∀ i l, 0 ≤ g i l := fun i l => by simp only [hg]; split_ifs <;> positivity
    have hgs : ∀ i l, g i l = g l i := fun i l => by
      simp only [hg]; rw [hE.gs_symm i l]; simp only [and_comm]
    have p1 : ∀ i l, ‖(Y - Y₁) i l‖ ^ 2 ≤ (m i ^ s + m l ^ s) / h ^ s * g i l := by
      intro i l
      have e1 : (Y - Y₁) i l = if i ∈ S ∧ l ∈ S then 0 else Y i l := by
        rw [Matrix.sub_apply, hY₁, projMat, Matrix.mul_diagonal, Matrix.diagonal_mul]
        by_cases a1 : i ∈ S <;> by_cases a2 : l ∈ S <;> simp [a1, a2]
      have e2 : ‖Y i l‖ ^ 2 = g i l := by
        rw [hY, yt_apply]; simp only [hg]
        split_ifs
        · rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
        · simp
      have b0 : ∀ j, 0 ≤ m j ^ s := fun j => pow_nonneg (hm0 j) s
      rw [e1]
      split_ifs with a
      · rw [norm_zero, zero_pow two_ne_zero]
        exact mul_nonneg (div_nonneg (add_nonneg (b0 i) (b0 l)) hhs.le) (hg0 i l)
      · rw [e2]
        refine le_mul_of_one_le_left (hg0 i l) ?_
        rw [le_div_iff₀ hhs, one_mul]
        rcases not_and_or.1 a with a | a
        · have : h ≤ m i := by simp only [hS, mem_filter, mem_univ, true_and, not_le] at a; exact a.le
          have := pow_le_pow_left₀ hh0.le this s; linarith [b0 l]
        · have : h ≤ m l := by simp only [hS, mem_filter, mem_univ, true_and, not_le] at a; exact a.le
          have := pow_le_pow_left₀ hh0.le this s; linarith [b0 i]
    have p2 : ∑ l, ∑ i, m i ^ s * g i l = t ^ 2 * ∑ l ∈ D, ∑ i ∈ D, m i ^ s * ‖gs H P t e i l‖ ^ 2 := by
      rw [mul_sum, sum_mem_ite D]
      refine sum_congr rfl fun l _ => ?_
      by_cases hl : l ∈ D
      · rw [ite_eq_left hl, mul_sum, sum_mem_ite D]
        refine sum_congr rfl fun i _ => ?_
        simp only [hg, hl, and_true]
        split_ifs <;> ring
      · simp [hg, hl]
    unfold hsNormSq
    calc _ ≤ ∑ i, ∑ l, (m i ^ s + m l ^ s) / h ^ s * g i l := sum_le_sum fun i _ => sum_le_sum fun l _ => p1 i l
      _ = 2 * (∑ l, ∑ i, m i ^ s * g i l) / h ^ s := by
          have : ∑ i, ∑ l, (m i ^ s + m l ^ s) / h ^ s * g i l =
              (∑ i, ∑ l, m i ^ s * g i l + ∑ i, ∑ l, m l ^ s * g i l) / h ^ s := by
            rw [← sum_add_distrib, sum_div]
            refine sum_congr rfl fun i _ => ?_
            rw [← sum_add_distrib, sum_div]
            exact sum_congr rfl fun l _ => by ring
          have h3 : ∑ i, ∑ l, m l ^ s * g i l = ∑ l, ∑ i, m i ^ s * g i l :=
            sum_congr rfl fun i _ => sum_congr rfl fun l _ => by rw [hgs i l]
          rw [this, h3, sum_comm (f := fun i l => m i ^ s * g i l)]
          congr 1; ring
      _ ≤ _ := by
          rw [p2]
          exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hE.hs_weight hC hc ht ht1 hC1 hh hsm s) (by norm_num)) hhs.le
  calc 4 * hsNormSq (Y - Y₁) / M ^ 2 ≤ 4 * (2 * (kS c C h₀ * t * ∑ i, m i ^ (2 * s + 12)) / h ^ s) / M ^ 2 := by gcongr
    _ = _ := by field_simp; ring

end EndPt

end

end Anderson3D.Msd
