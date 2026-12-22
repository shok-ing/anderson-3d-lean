import Anderson3D.MomAvgMask

/-!
# Step 24, averaged: a cross block at one real energy

* `EndPt.yt_eq`, `EndPt.yt_eq'`: `Y = A + A V Y = A + Y V A` with `A = t P_D U P_D` and `V = i 1_P - w`.
* `EndPt.op_A`: `‖A‖ ≤ 1 / c`.
* `EndPt.block_one`: the cross block of one sample.
* `block_avg`: the average over the samples, from the moment bound of the active endpoints (Theorem A) and moments of the
  cluster sizes. The result is `N t` times an explicit factor.
-/

set_option linter.unusedSectionVars false

namespace Anderson3D.Msd

open Finset Matrix AndersonTools.Traces
open scoped BigOperators ComplexOrder

noncomputable section

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The final inverse on the active set in clock units. -/
def at0 (D : Finset n) (t : ℝ) (U : Matrix n n ℂ) : Matrix n n ℂ := (t : ℂ) • (projMat D * U * projMat D)

lemma at0_apply (D : Finset n) (t : ℝ) (U : Matrix n n ℂ) (i j : n) :
    at0 D t U i j = if i ∈ D ∧ j ∈ D then (t : ℂ) * U i j else 0 := by
  simp only [at0, projMat, Matrix.smul_apply, Matrix.mul_diagonal, Matrix.diagonal_mul, smul_eq_mul]
  by_cases h1 : i ∈ D <;> by_cases h2 : j ∈ D <;> simp [h1, h2]

/-- Weighted sum over the active endpoints, in clock units (the quantity of Theorem A). -/
def endMom (D : Finset n) (t : ℝ) (U : Matrix n n ℂ) (d : n → n → ℝ) (p : ℕ) : ℝ :=
  ∑ i ∈ D, ∑ l ∈ D, t * ‖U i l‖ ^ 2 * (Real.sqrt t * d i l) ^ p

variable {H : Matrix n n ℂ} {P D : Finset n} {t e c C h₀ : ℝ} {w : n → ℂ} {U : Matrix n n ℂ} {m : n → ℝ}
  {ι : Type*} [Fintype ι] [DecidableEq ι] {Co Th Bb : ι → Finset n}

lemma hs_at0 (D : Finset n) (t : ℝ) (U : Matrix n n ℂ) : hsNormSq (at0 D t U) = t ^ 2 * ∑ i ∈ D, ∑ l ∈ D, ‖U i l‖ ^ 2 := by
  unfold hsNormSq
  rw [mul_sum, sum_mem_ite D]
  refine sum_congr rfl fun i _ => ?_
  by_cases hi : i ∈ D
  · rw [ite_eq_left hi, mul_sum, sum_mem_ite D]
    refine sum_congr rfl fun l _ => ?_
    rw [at0_apply]
    by_cases hl : l ∈ D
    · rw [ite_eq_left ⟨hi, hl⟩, ite_eq_left hl, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    · simp [hl]
  · simp [at0_apply, hi]

lemma mom_at0 (D : Finset n) {t : ℝ} (ht : 0 < t) (U : Matrix n n ℂ) {d : n → n → ℝ} {X : n → ℝ} {κ : ℝ}
    (hX : ∀ a b, |X a - X b| ≤ κ * (Real.sqrt t * d a b)) (r : ℕ) :
    momS X r (at0 D t U) ≤ κ ^ (2 * r) * (t * endMom D t U d (2 * r)) := by
  have h1 : ∀ a b, (X a - X b) ^ (2 * r) ≤ κ ^ (2 * r) * (Real.sqrt t * d a b) ^ (2 * r) := fun a b => by
    rw [← mul_pow, ← (even_two_mul r).pow_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hX a b) _
  unfold momS endMom
  rw [mul_sum, mul_sum, sum_mem_ite D]
  refine sum_le_sum fun i _ => ?_
  by_cases hi : i ∈ D
  · rw [ite_eq_left hi, mul_sum, mul_sum, sum_mem_ite D]
    refine sum_le_sum fun l _ => ?_
    rw [at0_apply]
    by_cases hl : l ∈ D
    · rw [ite_eq_left ⟨hi, hl⟩, ite_eq_left hl, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      calc _ ≤ κ ^ (2 * r) * (Real.sqrt t * d i l) ^ (2 * r) * (t ^ 2 * ‖U i l‖ ^ 2) :=
            mul_le_mul_of_nonneg_right (h1 i l) (by positivity)
        _ = _ := by ring
    · simp [hl]
  · simp [at0_apply, hi]

lemma bz_real (H : Matrix n n ℂ) {P D : Finset n} (hPD : P ⊆ D) (t e : ℝ) (I J : Finset n) :
    projMat I * bz H P t (e : ℂ) * projMat J = projMat (I ∩ P) * yt H P D t e * projMat (J ∩ P) := by
  funext i j
  simp only [bz, projMat, Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.smul_apply, smul_eq_mul, yt_apply, gs, mem_inter]
  by_cases h1 : i ∈ I <;> by_cases h2 : j ∈ J <;> by_cases h3 : i ∈ P <;> by_cases h4 : j ∈ P <;>
    simp [h1, h2, h3, h4, hPD _]

namespace EndPt

variable (hE : EndPt H P D t e c C w U)
include hE

lemma gs_eq' : gs H P t e = U + gs H P t e * (diagonal fun i => (t : ℂ) * (Complex.I * (if i ∈ P then 1 else 0) - w i)) * U := by
  have hgm : gs H P t e * mz H P t (e : ℂ) = 1 := nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hE.det)
  have h1 : (diagonal fun i => (t : ℂ) * (Complex.I * (if i ∈ P then 1 else 0) - w i)) =
      (H - (e : ℂ) • 1 - diagonal fun i => (t : ℂ) * w i) - mz H P t (e : ℂ) := by
    have : (diagonal fun i => (t : ℂ) * (Complex.I * (if i ∈ P then 1 else 0) - w i)) =
        (Complex.I * t) • projMat P - diagonal fun i => (t : ℂ) * w i := by
      rw [projMat, ← diagonal_smul, diagonal_sub]
      congr 1; funext i; simp only [Pi.smul_apply, smul_eq_mul]; ring
    rw [this, mz]; abel
  rw [h1, mul_sub, hgm, sub_mul, one_mul, mul_assoc, hE.inv1, mul_one]; abel

lemma pot_off {i : n} (hi : i ∉ D) : Complex.I * (if i ∈ P then 1 else 0) - w i = 0 := by
  rw [ite_eq_right fun h => hi (hE.sub h), hE.w_off i hi]; simp

/-- The relation between the two compressed inverses. -/
lemma yt_eq : yt H P D t e = at0 D t U + at0 D t U * (diagonal fun i => Complex.I * (if i ∈ P then 1 else 0) - w i) * yt H P D t e := by
  funext i j
  rw [Matrix.add_apply, yt_apply, at0_apply, Matrix.mul_apply]
  simp only [Matrix.mul_diagonal, at0_apply, yt_apply]
  by_cases hij : i ∈ D ∧ j ∈ D
  · rw [ite_eq_left hij, ite_eq_left hij]
    conv_lhs => rw [hE.gs_eq, Matrix.add_apply, Matrix.mul_apply, mul_add, mul_sum]
    congr 1
    refine sum_congr rfl fun k _ => ?_
    rw [Matrix.mul_diagonal]
    by_cases hk : k ∈ D
    · simp only [hij.1, hij.2, hk, and_self, ↓reduceIte]; ring
    · rw [hE.pot_off hk]; simp
  · rw [ite_eq_right hij, ite_eq_right hij, zero_add]
    refine (sum_eq_zero fun k _ => ?_).symm
    rcases not_and_or.1 hij with h | h <;> simp [h]

lemma yt_eq' : yt H P D t e = at0 D t U + yt H P D t e * (diagonal fun i => Complex.I * (if i ∈ P then 1 else 0) - w i) * at0 D t U := by
  funext i j
  rw [Matrix.add_apply, yt_apply, at0_apply, Matrix.mul_apply]
  simp only [Matrix.mul_diagonal, at0_apply, yt_apply]
  by_cases hij : i ∈ D ∧ j ∈ D
  · rw [ite_eq_left hij, ite_eq_left hij]
    conv_lhs => rw [hE.gs_eq', Matrix.add_apply, Matrix.mul_apply, mul_add, mul_sum]
    congr 1
    refine sum_congr rfl fun k _ => ?_
    rw [Matrix.mul_diagonal]
    by_cases hk : k ∈ D
    · simp only [hij.1, hij.2, hk, and_self, ↓reduceIte]; ring
    · rw [hE.pot_off hk]; simp
  · rw [ite_eq_right hij, ite_eq_right hij, zero_add]
    refine (sum_eq_zero fun k _ => ?_).symm
    rcases not_and_or.1 hij with h | h <;> simp [h]

lemma op_A (hc : 0 < c) (ht : 0 < t) : OpNormLe (at0 D t U) (1 / c) := by
  refine ⟨by positivity, fun u => ?_⟩
  set f := projMat D *ᵥ u with hf
  set v := U *ᵥ f with hv
  set T := H - (e : ℂ) • 1 - diagonal fun i => (t : ℂ) * w i with hT
  have hTv : T *ᵥ v = f := by rw [hv, Matrix.mulVec_mulVec, hE.inv1, Matrix.one_mulVec]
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
  have hPv : vecNormSq (projMat D *ᵥ v) = ∑ i ∈ D, ‖v i‖ ^ 2 := by
    unfold vecNormSq
    rw [sum_mem_ite D]
    refine sum_congr rfl fun i _ => ?_
    rw [projMat, Matrix.mulVec_diagonal]; split_ifs <;> simp
  have h4 : c * t * vecNormSq (projMat D *ᵥ v) ≤ ∑ j, t * (w j).im * ‖v j‖ ^ 2 := by
    rw [hPv, mul_sum]
    have h7 : ∀ j, 0 ≤ t * (w j).im * ‖v j‖ ^ 2 := fun j => by
      by_cases hj : j ∈ D
      · have h8 : 0 ≤ (w j).im := hc.le.trans (hE.w_im j hj); positivity
      · rw [hE.w_off j hj]; simp
    refine le_trans (sum_le_sum fun j hj => ?_) (sum_le_sum_of_subset_of_nonneg (subset_univ D) fun j _ _ => h7 j)
    exact mul_le_mul_of_nonneg_right (by nlinarith [hE.w_im j hj]) (sq_nonneg _)
  have h5 : ∑ j, t * (w j).im * ‖v j‖ ^ 2 ≤ vecNorm (projMat D *ᵥ v) * vecNorm u := by
    have e1 : cInner v f = cInner (projMat D *ᵥ v) u := by
      rw [cInner_mulVec_left (projMat D) v u, projMat_conjTranspose]
    rw [hTv, e1] at h3
    have h6 := (neg_le_abs _).trans ((Complex.abs_im_le_norm _).trans (norm_cInner_le (projMat D *ᵥ v) u))
    linarith
  have e2 : at0 D t U *ᵥ u = (t : ℂ) • (projMat D *ᵥ v) := by
    rw [at0, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  rw [e2, vecNorm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht, div_mul_eq_mul_div, one_mul, le_div_iff₀ hc]
  rcases (vecNorm_nonneg (projMat D *ᵥ v)).eq_or_lt with h0 | h0
  · rw [← h0]; simpa using vecNorm_nonneg u
  · by_contra hcon
    push Not at hcon
    have h7 := h4.trans h5
    rw [← vecNorm_sq] at h7
    nlinarith

/-- The masked compression is a contraction at real energies. -/
lemma op_bz (ht : 0 < t) : OpNormLe (bz H P t (e : ℂ)) 1 := by
  refine ⟨zero_le_one, fun u => ?_⟩
  set f := projMat P *ᵥ u with hf
  set v := gs H P t e *ᵥ f with hv
  have hTv : mz H P t (e : ℂ) *ᵥ v = f := by rw [hv, Matrix.mulVec_mulVec, hE.mul_gs, Matrix.one_mulVec]
  have hPv : vecNormSq (projMat P *ᵥ v) = ∑ i ∈ P, ‖v i‖ ^ 2 := by
    unfold vecNormSq
    rw [sum_mem_ite P]
    refine sum_congr rfl fun i _ => ?_
    rw [projMat, Matrix.mulVec_diagonal]; split_ifs <;> simp
  have h4 : t * vecNorm (projMat P *ᵥ v) ^ 2 ≤ vecNorm (projMat P *ᵥ v) * vecNorm u := by
    have e1 : cInner v f = cInner (projMat P *ᵥ v) u := by
      rw [cInner_mulVec_left (projMat P) v u, projMat_conjTranspose]
    rw [vecNorm_sq, hPv, hE.dissip, hTv, e1]
    exact (neg_le_abs _).trans ((Complex.abs_im_le_norm _).trans (norm_cInner_le (projMat P *ᵥ v) u))
  have e2 : bz H P t (e : ℂ) *ᵥ u = (t : ℂ) • (projMat P *ᵥ v) := by
    rw [bz, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]; rfl
  rw [e2, vecNorm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht, one_mul]
  rcases (vecNorm_nonneg (projMat P *ᵥ v)).eq_or_lt with h0 | h0
  · rw [← h0]; simpa using vecNorm_nonneg u
  · by_contra hcon
    push Not at hcon
    nlinarith

end EndPt

/-- Factor of the average of a cross block: `B` stands for `30 (C + 1)² / c`, `A` for the moment of order `2 r`. -/
def blockF (c C h₀ Cm : ℝ) (κ lam h M A sc : ℝ) (r : ℕ) : ℝ :=
  2 * (sc * r.factorial * (30 * (1 / c) * (C + 1) ^ 2 * M) ^ (r + 1)) ^ 2 * (lam ^ (2 * r) * (C / c) + (lam ^ (2 * r))⁻¹ * (κ ^ (2 * r) * A)) +
    (r + 1) * (8 * kS c C h₀ * Cm / (h ^ 300 * M ^ 2)) * Real.log (1 + sc ^ 2)

lemma kS_nonneg {c C : ℝ} (h₀ : ℝ) : 0 ≤ kS c C h₀ := by unfold kS; positivity

namespace EndPt

variable (hE : EndPt H P D t e c C w U) (hC : Clus H P m h₀ Co Th Bb) (hc : 0 < c) (hcl : c ≤ 1) (ht : 0 < t) (ht1 : t ≤ 1)
  (hC1 : 1 ≤ C) (hh : 0 ≤ h₀) (hsm : ∀ i, 4 * C ^ 2 * (t * m i) ≤ 1)
include hE hC hc hcl ht ht1 hC1 hh hsm

/-- **A cross block of one sample.** -/
theorem block_one {X : n → ℝ} (hX : ∀ a, 0 ≤ X a) (hX1 : ∀ a, X a ≤ 1) {d : n → n → ℝ} {κ : ℝ}
    (hXd : ∀ a b, |X a - X b| ≤ κ * (Real.sqrt t * d a b)) {I J : Finset n} (hI : ∀ a ∈ I, X a = 0) (hJ : ∀ a ∈ J, X a = 1)
    {lam h M sc : ℝ} (hl : 0 < lam) (hl1 : lam ≤ 1) (hh1 : 1 ≤ h) (hM : 4 * kR C h₀ * h ^ 3 ≤ M) (hsc : 0 ≤ sc) (r : ℕ) :
    gd ((sc : ℂ) • (projMat I * bz H P t (e : ℂ) * projMat J)) ≤
      2 * (sc * r.factorial * (30 * (1 / c) * (C + 1) ^ 2 * M) ^ (r + 1)) ^ 2 *
          (lam ^ (2 * r) * (t * (C / c) * Fintype.card n) + (lam ^ (2 * r))⁻¹ * (κ ^ (2 * r) * (t * endMom D t U d (2 * r)))) +
        (r + 1) * (8 * kS c C h₀ * t * (∑ i, m i ^ 612) / (h ^ 300 * M ^ 2)) * Real.log (1 + sc ^ 2) := by
  have hK1 : 1 ≤ kR C h₀ := kR_one C h₀
  have hh3 : 1 ≤ h ^ 3 := one_le_pow₀ hh1
  have hM1 : 1 ≤ M := by nlinarith
  have hc1 : 1 ≤ 1 / c := by rw [le_div_iff₀ hc]; linarith
  obtain ⟨Q, q1, q2, q3⟩ := hE.exists_trunc_mask hC hc ht ht1 hC1 hh hsm 300 hh1 hM
  have hV : ∀ a, ‖Complex.I * (if a ∈ P then 1 else 0) - w a‖ ≤ C + 1 := fun a => by
    refine (norm_sub_le _ _).trans ?_
    have : ‖Complex.I * (if a ∈ P then 1 else 0)‖ ≤ 1 := by split_ifs <;> simp
    linarith [hE.w_norm a]
  have hC' : OpNormLe (projMat (I ∩ P) * yt H P D t e * projMat (J ∩ P)) 1 := by
    rw [← bz_real H hE.sub]; exact op_block (hE.op_bz ht) I J
  have key := cross_block_rank hX hX1 hE.yt_eq' hE.yt_eq (hE.op_A hc ht) hc1 hV (by linarith) hM1 hl hl1 r q1 q2
    (I₁ := I ∩ P) (I₂ := J ∩ P) (fun a ha => hI a (mem_inter.1 ha).1) (fun a ha => hJ a (mem_inter.1 ha).1) hC' hsc
  rw [bz_real H hE.sub]
  refine key.trans (add_le_add ?_ ?_)
  · have a1 : hsNormSq (at0 D t U) ≤ t * (C / c) * Fintype.card n := by
      rw [hs_at0]
      have h2 : ∀ i ∈ D, t * ∑ l ∈ D, ‖U i l‖ ^ 2 ≤ C / c := fun i hi => by
        rw [le_div_iff₀ hc]; have := hE.row_U hc ht hi; linarith
      calc _ = t * ∑ i ∈ D, t * ∑ l ∈ D, ‖U i l‖ ^ 2 := by rw [← mul_sum]; ring
        _ ≤ t * ∑ _i ∈ D, C / c := mul_le_mul_of_nonneg_left (sum_le_sum h2) ht.le
        _ ≤ t * (Fintype.card n * (C / c)) := by
            rw [sum_const, nsmul_eq_mul]
            refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ (by positivity)) ht.le
            exact_mod_cast card_le_univ D
        _ = _ := by ring
    have a2 := mom_at0 D ht U hXd r
    have a3 : sc * r.factorial * (4 * (1 / c) * (C + 1) * M) * (30 * (1 / c) * (C + 1) ^ 2 * M) ^ r ≤
        sc * r.factorial * (30 * (1 / c) * (C + 1) ^ 2 * M) ^ (r + 1) := by
      have g1 : C + 1 ≤ (C + 1) ^ 2 := by nlinarith
      have g2 : 4 * (1 / c) * (C + 1) * M ≤ 30 * (1 / c) * (C + 1) ^ 2 * M := by gcongr; norm_num
      calc _ = sc * r.factorial * (30 * (1 / c) * (C + 1) ^ 2 * M) ^ r * (4 * (1 / c) * (C + 1) * M) := by ring
        _ ≤ sc * r.factorial * (30 * (1 / c) * (C + 1) ^ 2 * M) ^ r * (30 * (1 / c) * (C + 1) ^ 2 * M) :=
            mul_le_mul_of_nonneg_left g2 (by positivity)
        _ = _ := by rw [pow_succ]; ring
    have a4 : 0 ≤ sc * r.factorial * (4 * (1 / c) * (C + 1) * M) * (30 * (1 / c) * (C + 1) ^ 2 * M) ^ r := by positivity
    refine mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ a4 a3 2) (by norm_num))
      (add_le_add (mul_le_mul_of_nonneg_left a1 (by positivity)) (mul_le_mul_of_nonneg_left a2 (by positivity))) ?_ (by positivity)
    exact add_nonneg (mul_nonneg (by positivity) (hsNormSq_nonneg _)) (mul_nonneg (by positivity) (momS_nonneg _ _ _))
  · refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left q3 (by positivity)) (Real.log_nonneg ?_)
    nlinarith [sq_nonneg sc]

end EndPt

/-- **Step 24, averaged over the samples.** `q` are weights, `s` the good samples; `hmom` is Theorem A at the order `2 r`,
`hsize` the moment of the cluster sizes. -/
theorem block_avg {Ω : Type*} (s : Finset Ω) {q : Ω → ℝ} (hq : ∀ ω, 0 ≤ q ω) (hq1 : ∑ ω ∈ s, q ω ≤ 1)
    {H : Ω → Matrix n n ℂ} {P D : Ω → Finset n} {w : Ω → n → ℂ} {U : Ω → Matrix n n ℂ} {m : Ω → n → ℝ}
    {Co Th Bb : Ω → ι → Finset n} (hE : ∀ ω ∈ s, EndPt (H ω) (P ω) (D ω) t e c C (w ω) (U ω))
    (hC : ∀ ω ∈ s, Clus (H ω) (P ω) (m ω) h₀ (Co ω) (Th ω) (Bb ω)) (hc : 0 < c) (hcl : c ≤ 1) (ht : 0 < t) (ht1 : t ≤ 1)
    (hC1 : 1 ≤ C) (hh : 0 ≤ h₀) (hsm : ∀ ω ∈ s, ∀ i, 4 * C ^ 2 * (t * m ω i) ≤ 1)
    {d : n → n → ℝ} {A Cm : ℝ} (r : ℕ)
    (hmom : ∑ ω ∈ s, q ω * endMom (D ω) t (U ω) d (2 * r) ≤ A * Fintype.card n)
    (hsize : ∑ ω ∈ s, q ω * ∑ i, m ω i ^ 612 ≤ Cm * Fintype.card n)
    {X : Ω → n → ℝ} (hX : ∀ ω a, 0 ≤ X ω a) (hX1 : ∀ ω a, X ω a ≤ 1) {κ : ℝ} (hκ : 0 ≤ κ)
    (hXd : ∀ ω a b, |X ω a - X ω b| ≤ κ * (Real.sqrt t * d a b)) {I J : Ω → Finset n} (hI : ∀ ω, ∀ a ∈ I ω, X ω a = 0)
    (hJ : ∀ ω, ∀ a ∈ J ω, X ω a = 1) {lam h M sc : ℝ} (hl : 0 < lam) (hl1 : lam ≤ 1) (hh1 : 1 ≤ h)
    (hM : 4 * kR C h₀ * h ^ 3 ≤ M) (hsc : 0 ≤ sc) :
    ∑ ω ∈ s, q ω * gd ((sc : ℂ) • (projMat (I ω) * bz (H ω) (P ω) t (e : ℂ) * projMat (J ω))) ≤
      blockF c C h₀ Cm κ lam h M A sc r * (t * Fintype.card n) := by
  have hK1 : 1 ≤ kR C h₀ := kR_one C h₀
  have hh3 : 1 ≤ h ^ 3 := one_le_pow₀ hh1
  have hM1 : 1 ≤ M := by nlinarith
  have hS0 := kS_nonneg (c := c) (C := C) h₀
  set F := 2 * (sc * r.factorial * (30 * (1 / c) * (C + 1) ^ 2 * M) ^ (r + 1)) ^ 2 with hF
  have hF0 : 0 ≤ F := by positivity
  set lg := Real.log (1 + sc ^ 2) with hlg
  have hlg0 : 0 ≤ lg := Real.log_nonneg (by nlinarith [sq_nonneg sc])
  set N : ℝ := ((Fintype.card n : ℕ) : ℝ) with hN
  have hN0 : 0 ≤ N := Nat.cast_nonneg _
  have h1 : ∀ ω ∈ s, q ω * gd ((sc : ℂ) • (projMat (I ω) * bz (H ω) (P ω) t (e : ℂ) * projMat (J ω))) ≤
      F * lam ^ (2 * r) * (t * (C / c) * N) * q ω +
        F * (lam ^ (2 * r))⁻¹ * κ ^ (2 * r) * t * (q ω * endMom (D ω) t (U ω) d (2 * r)) +
        (r + 1) * (8 * kS c C h₀ * t / (h ^ 300 * M ^ 2)) * lg * (q ω * ∑ i, m ω i ^ 612) := fun ω hω => by
    refine (mul_le_mul_of_nonneg_left ((hE ω hω).block_one (hC ω hω) hc hcl ht ht1 hC1 hh (hsm ω hω) (hX ω) (hX1 ω) (hXd ω)
      (hI ω) (hJ ω) hl hl1 hh1 hM hsc r) (hq ω)).trans (le_of_eq ?_)
    ring
  refine (sum_le_sum h1).trans ?_
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum]
  have b1 : F * lam ^ (2 * r) * (t * (C / c) * N) * ∑ ω ∈ s, q ω ≤ F * lam ^ (2 * r) * (t * (C / c) * N) * 1 :=
    mul_le_mul_of_nonneg_left hq1 (by positivity)
  have b2 := mul_le_mul_of_nonneg_left hmom (by positivity : 0 ≤ F * (lam ^ (2 * r))⁻¹ * κ ^ (2 * r) * t)
  have b3 := mul_le_mul_of_nonneg_left hsize (by positivity : 0 ≤ (r + 1) * (8 * kS c C h₀ * t / (h ^ 300 * M ^ 2)) * lg)
  refine (add_le_add (add_le_add b1 b2) b3).trans (le_of_eq ?_)
  unfold blockF
  rw [← hF, ← hlg]; ring

end

end Anderson3D.Msd
