import Anderson3D.DiffuDampSpec

/-!
# Removal of the damping: the damped resolvent of one sample

`Sys` : `B = T (H - E - T W)⁻¹` with a diagonal damping `W` carried by `D`, `c ≤ Im W` on `D`, `‖W‖ ≤ C`.
* `Sys.op_b` : `‖P B P‖ ≤ 1/c`.
* `Sys.rk_B` : `B` is bounded up to a rank given by the number of eigenvalues within `a T` of `E`.
* `Sys.b_split` : `P B P` is a matrix of controlled rank plus one with small Hilbert-Schmidt norm.
* `Sys.left`, `Sys.right` : comparison with the resolvent at height `T`.
-/

set_option linter.unusedSectionVars false

namespace Anderson3D.Damp

open Finset Matrix AndersonTools.Traces Anderson3D.Msd
open scoped BigOperators ComplexOrder

noncomputable section

variable {n : Type*} [Fintype n] [DecidableEq n] {H : Matrix n n ℂ}

lemma projMat_op (S : Finset n) : OpNormLe (projMat S) 1 := opNormLe_diagonal _ zero_le_one fun i => by split_ifs <;> simp

lemma one_op : OpNormLe (1 : Matrix n n ℂ) 1 := by
  rw [← diagonal_one]; exact opNormLe_diagonal _ zero_le_one fun i => by simp

lemma fn_op (hH : H.IsHermitian) {f : ℝ → ℂ} {M : ℝ} (hM : 0 ≤ M) (h : ∀ x, ‖f x‖ ≤ M) : OpNormLe (fn hH f) M := by
  have := opNormLe_mul (opNormLe_mul (opNormLe_of_unitary _ (Um2 hH)) (opNormLe_diagonal (fun k => f (hH.eigenvalues k)) hM fun k => h _))
    (opNormLe_of_unitary (Um hH)ᴴ (by rw [conjTranspose_conjTranspose]; exact Um1 hH))
  rwa [one_mul, mul_one] at this

lemma ta_op (hH : H.IsHermitian) {a T : ℝ} (ha : 0 < a) (hT : 0 < T) (E : ℝ) : OpNormLe (fn hH (ta (a * T) E T)) a⁻¹ :=
  fn_op hH (by positivity) fun x => by
    rw [ta]
    split_ifs with h
    · rw [norm_zero]; positivity
    · have h1 : a * T < |x - E| := not_le.1 h
      rw [Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos hT, div_le_iff₀ (lt_trans (by positivity) h1), inv_mul_eq_div, le_div_iff₀ ha]
      linarith

/-- The damped resolvent. -/
structure Sys (hH : H.IsHermitian) (E T : ℝ) (D : Finset n) (W : n → ℂ) (c C : ℝ) (B : Matrix n n ℂ) : Prop where
  T0 : 0 < T
  c0 : 0 < c
  C0 : 0 ≤ C
  supp : ∀ x, x ∉ D → W x = 0
  im : ∀ x ∈ D, c ≤ (W x).im
  le : ∀ x, ‖W x‖ ≤ C
  eq1 : (H - (E : ℂ) • (1 : Matrix n n ℂ)) * B = (T : ℂ) • (1 + diagonal W * B)
  eq2 : B * (H - (E : ℂ) • (1 : Matrix n n ℂ)) = (T : ℂ) • (1 + B * diagonal W)

lemma im_quad (hH : H.IsHermitian) (E : ℝ) (u : n → ℂ) : (cInner u ((H - (E : ℂ) • (1 : Matrix n n ℂ)) *ᵥ u)).im = 0 := by
  have h1 : (H - (E : ℂ) • (1 : Matrix n n ℂ))ᴴ = H - (E : ℂ) • (1 : Matrix n n ℂ) := by
    rw [conjTranspose_sub, hH.eq, conjTranspose_smul, conjTranspose_one, Complex.star_def, Complex.conj_ofReal]
  have h2 : star (cInner u ((H - (E : ℂ) • (1 : Matrix n n ℂ)) *ᵥ u)) = cInner u ((H - (E : ℂ) • (1 : Matrix n n ℂ)) *ᵥ u) := by
    rw [cInner_conj_symm, cInner_mulVec_left, h1]
  exact Complex.conj_eq_iff_im.1 h2

section

variable {hH : H.IsHermitian} {E T : ℝ} {D : Finset n} {W : n → ℂ} {c C : ℝ} {B : Matrix n n ℂ} (h : Sys hH E T D W c C B)
include h

lemma Sys.W_right : diagonal W * projMat D = diagonal W := by
  rw [projMat, diagonal_mul_diagonal]; congr 1; funext x
  split_ifs with hx
  · rw [mul_one]
  · rw [h.supp x hx, zero_mul]

lemma Sys.W_left : projMat D * diagonal W = diagonal W := by
  rw [projMat, diagonal_mul_diagonal]; congr 1; funext x
  split_ifs with hx
  · rw [one_mul]
  · rw [h.supp x hx, zero_mul]

lemma Sys.W_op : OpNormLe (diagonal W) C := opNormLe_diagonal _ h.C0 h.le

/-- Dissipation. -/
lemma Sys.dis (w : n → ℂ) : c * vecNormSq (projMat D *ᵥ (B *ᵥ w)) ≤ ‖cInner (B *ᵥ w) w‖ := by
  set u := B *ᵥ w with hu
  have h1 : (H - (E : ℂ) • (1 : Matrix n n ℂ)) *ᵥ u = (T : ℂ) • (w + diagonal W *ᵥ u) := by
    rw [hu, Matrix.mulVec_mulVec, h.eq1, Matrix.smul_mulVec, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.mulVec_mulVec]
  have h2 := im_quad hH E u
  rw [h1, cInner_smul_right, Complex.im_ofReal_mul, cInner_add_right, Complex.add_im] at h2
  have h3 : (cInner u w).im + (cInner u (diagonal W *ᵥ u)).im = 0 := (mul_eq_zero.1 h2).resolve_left h.T0.ne'
  have h4 : (cInner u (diagonal W *ᵥ u)).im = ∑ x, (W x).im * ‖u x‖ ^ 2 := by
    rw [cInner, Complex.im_sum]
    refine sum_congr rfl fun x _ => ?_
    have : star (u x) * (diagonal W *ᵥ u) x = W x * ((‖u x‖ ^ 2 : ℝ) : ℂ) := by
      rw [mulVec_diagonal, Complex.ofReal_pow, ← Complex.conj_mul', Complex.star_def]; ring
    rw [this, Complex.im_mul_ofReal]
  have h5 : c * vecNormSq (projMat D *ᵥ u) ≤ ∑ x, (W x).im * ‖u x‖ ^ 2 := by
    rw [vecNormSq, mul_sum]
    refine sum_le_sum fun x _ => ?_
    rw [projMat, mulVec_diagonal]
    split_ifs with hx
    · rw [one_mul]; exact mul_le_mul_of_nonneg_right (h.im x hx) (sq_nonneg _)
    · rw [zero_mul, norm_zero, h.supp x hx]; simp
  refine h5.trans ?_
  rw [← h4]
  have := Complex.abs_im_le_norm (cInner u w)
  linarith [neg_abs_le (cInner u w).im]

lemma Sys.op_b : OpNormLe (projMat D * B * projMat D) c⁻¹ := by
  have hc := h.c0
  refine ⟨by positivity, fun v => ?_⟩
  have e : (projMat D * B * projMat D) *ᵥ v = projMat D *ᵥ (B *ᵥ (projMat D *ᵥ v)) := by rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, mul_assoc]
  rw [e]
  have h1 := h.dis (projMat D *ᵥ v)
  set p := projMat D *ᵥ (B *ᵥ (projMat D *ᵥ v)) with hp
  have h2 : cInner (B *ᵥ (projMat D *ᵥ v)) (projMat D *ᵥ v) = cInner p v := by
    rw [cInner_mulVec_right, projMat_conjTranspose]
  rw [h2, ← vecNorm_sq] at h1
  have h3 := h1.trans (norm_cInner_le p v)
  rcases (vecNorm_nonneg p).eq_or_lt with h0 | h0
  · rw [← h0]; have := vecNorm_nonneg v; positivity
  · rw [inv_mul_eq_div, le_div_iff₀ hc]
    nlinarith

lemma Sys.split {a : ℝ} (ha : 0 ≤ a) : B = fn hH (lo a E) * B + fn hH (ta a E T) * (1 + diagonal W * B) := fn_split hH ha h.eq1

/-- **(23)**: bounded up to small rank. -/
theorem Sys.rk_B {a : ℝ} (ha : 0 < a) : rk (2 / a + C ^ 2 / (c * a ^ 2)) B ≤ cnt hH (a * T) E := by
  have hc := h.c0
  have hT := h.T0
  obtain ⟨Q, q1, -, q3, -, q5⟩ := exists_cut (fn hH (lo (a * T) E) * B)
  refine rk_le (Z := B * Q) ((rank_mul_le_right _ _).trans (q5.le.trans ((rank_mul_le_left _ _).trans (rank_lo hH _ _)))) ⟨by positivity, fun v => ?_⟩
  set w := (1 - Q) *ᵥ v with hw
  set y := B *ᵥ w with hy
  have e1 : (B - B * Q) *ᵥ v = y := by rw [hy, hw, Matrix.mulVec_mulVec]; congr 1; noncomm_ring
  have e2 : y = fn hH (ta (a * T) E T) *ᵥ (w + diagonal W *ᵥ y) := by
    have : B * (1 - Q) = fn hH (ta (a * T) E T) * ((1 + diagonal W * B) * (1 - Q)) := by
      conv_lhs => rw [h.split (a := a * T) (by positivity)]
      rw [add_mul, q1, zero_add, mul_assoc]
    have h1 := congrArg (· *ᵥ v) this
    simp only [← Matrix.mulVec_mulVec, ← hw, ← hy, Matrix.add_mulVec, Matrix.one_mulVec] at h1
    exact h1
  have hwv : vecNorm w ≤ vecNorm v := by have := q3.2 v; rwa [one_mul] at this
  have h2 : vecNorm (diagonal W *ᵥ y) ≤ C * vecNorm (projMat D *ᵥ y) := by
    have : ∀ y : n → ℂ, diagonal W *ᵥ y = diagonal W *ᵥ (projMat D *ᵥ y) := fun y => by rw [Matrix.mulVec_mulVec, h.W_right]
    rw [this]; exact h.W_op.2 _
  have h3 : a * vecNorm y ≤ vecNorm w + C * vecNorm (projMat D *ᵥ y) := by
    have h4 : vecNorm y ≤ a⁻¹ * vecNorm (w + diagonal W *ᵥ y) := by
      conv_lhs => rw [e2]
      exact (ta_op hH ha hT E).2 _
    rw [inv_mul_eq_div, le_div_iff₀ ha] at h4
    linarith [vecNorm_add_le w (diagonal W *ᵥ y)]
  have h5 : c * vecNorm (projMat D *ᵥ y) ^ 2 ≤ vecNorm y * vecNorm w := by
    rw [vecNorm_sq]; exact (h.dis w).trans (norm_cInner_le _ _)
  rw [e1]
  set s := vecNorm y
  set t := vecNorm w
  set p := vecNorm (projMat D *ᵥ y)
  have s0 : 0 ≤ s := vecNorm_nonneg _
  have t0 : 0 ≤ t := vecNorm_nonneg _
  have p0 : 0 ≤ p := vecNorm_nonneg _
  have h6 : C * p ≤ a * s / 2 + C ^ 2 * t / (2 * a * c) := by
    refine le_of_sq_le_sq ?_ (by positivity)
    have h7 : (C * p) ^ 2 ≤ C ^ 2 * s * t / c := by
      rw [le_div_iff₀ hc]; nlinarith [mul_le_mul_of_nonneg_left h5 (sq_nonneg C)]
    have h8 : C ^ 2 * s * t / c = 4 * (a * s / 2) * (C ^ 2 * t / (2 * a * c)) := by field_simp; ring
    nlinarith [sq_nonneg (a * s / 2 - C ^ 2 * t / (2 * a * c))]
  have h9 : s ≤ (2 / a + C ^ 2 / (c * a ^ 2)) * t := by
    have : a * s ≤ 2 * t + C ^ 2 * t / (a * c) := by
      have e : C ^ 2 * t / (a * c) = 2 * (C ^ 2 * t / (2 * a * c)) := by field_simp
      rw [e]; linarith
    have e : (2 / a + C ^ 2 / (c * a ^ 2)) * t = (2 * t + C ^ 2 * t / (a * c)) / a := by field_simp
    rw [e, le_div_iff₀ ha]; linarith
  exact h9.trans (mul_le_mul_of_nonneg_left hwv (by positivity))

/-- `(1 + W B) P` is bounded. -/
lemma Sys.op_WB : OpNormLe ((1 + diagonal W * B) * projMat D) (1 + C * c⁻¹) := by
  have e : (1 + diagonal W * B) * projMat D = projMat D + diagonal W * (projMat D * B * projMat D) := by
    rw [add_mul, one_mul]; congr 1
    rw [← mul_assoc, ← mul_assoc, h.W_right]
  rw [e]; exact opNormLe_add (projMat_op _) (opNormLe_mul h.W_op h.op_b)

/-- `P B P` is a matrix of controlled rank plus a tail. -/
theorem Sys.b_split {a : ℝ} (ha : 0 ≤ a) : ∃ Θ S : Matrix n n ℂ, projMat D * B * projMat D = Θ + S ∧ Θ.rank ≤ cnt hH a E ∧
    hsNorm S ≤ (1 + C * c⁻¹) * hsNorm (fn hH (ta a E T)) := by
  refine ⟨projMat D * (fn hH (lo a E) * B) * projMat D, projMat D * (fn hH (ta a E T) * ((1 + diagonal W * B) * projMat D)), ?_, ?_, ?_⟩
  · conv_lhs => rw [h.split ha]
    noncomm_ring
  · exact (rank_mul_le_left _ _).trans ((rank_mul_le_right _ _).trans ((rank_mul_le_left _ _).trans (rank_lo hH _ _)))
  · refine (hsNorm_mul_le_opNorm_mul_hsNorm (projMat_op D)).trans ?_
    rw [one_mul, mul_comm]; exact hs_mul_right h.op_WB

lemma shift_eq (X : Matrix n n ℂ) : diagonal W * X - Complex.I • X = (diagonal W - Complex.I • (1 : Matrix n n ℂ)) * X := by
  rw [sub_mul, Matrix.smul_mul, one_mul]

/-- `B` through the resolvent at height `T`, from the left. -/
lemma Sys.left : B = Rm hH E T * (1 + (diagonal W - Complex.I • (1 : Matrix n n ℂ)) * B) := by
  have hT : (T : ℂ) ≠ 0 := by exact_mod_cast h.T0.ne'
  have h1 : (H - ((E : ℂ) + T * Complex.I) • (1 : Matrix n n ℂ)) * B = (T : ℂ) • (1 + (diagonal W - Complex.I • (1 : Matrix n n ℂ)) * B) := by
    rw [add_smul, ← sub_sub, sub_mul, h.eq1, sub_mul, Matrix.smul_mul, Matrix.smul_mul, one_mul, ← smul_smul, ← smul_sub, add_sub_assoc]
  have h2 : (T : ℂ) • B = (T : ℂ) • (Rm hH E T * (1 + (diagonal W - Complex.I • (1 : Matrix n n ℂ)) * B)) := by
    rw [← Matrix.mul_smul, ← h1, ← mul_assoc, Rm_right hH h.T0, Matrix.smul_mul, one_mul]
  exact smul_right_injective _ hT h2

/-- `B` through the resolvent at height `T`, from the right. -/
lemma Sys.right : B = (1 + B * (diagonal W - Complex.I • (1 : Matrix n n ℂ))) * Rm hH E T := by
  have hT : (T : ℂ) ≠ 0 := by exact_mod_cast h.T0.ne'
  have h1 : B * (H - ((E : ℂ) + T * Complex.I) • (1 : Matrix n n ℂ)) = (T : ℂ) • (1 + B * (diagonal W - Complex.I • (1 : Matrix n n ℂ))) := by
    rw [add_smul, ← sub_sub, mul_sub, h.eq2, mul_sub, Matrix.mul_smul, Matrix.mul_smul, mul_one, ← smul_smul, ← smul_sub, add_sub_assoc]
  have h2 : (T : ℂ) • B = (T : ℂ) • ((1 + B * (diagonal W - Complex.I • (1 : Matrix n n ℂ))) * Rm hH E T) := by
    rw [← Matrix.smul_mul, ← h1, mul_assoc, Rm_left hH h.T0, Matrix.mul_smul, mul_one]
  exact smul_right_injective _ hT h2

lemma Sys.Wi_op : OpNormLe (diagonal W - Complex.I • (1 : Matrix n n ℂ)) (C + 1) := by
  have := opNormLe_smul Complex.I (one_op (n := n))
  rw [Complex.norm_I, one_mul] at this
  exact opNormLe_sub h.W_op this

/-- **(24)**, left: the rows of `B` outside `S`. -/
lemma Sys.rk_left (S : Matrix n n ℂ) {ε K : ℝ} (hε : 0 ≤ ε) (hK : 0 ≤ K) :
    rk (ε * (1 + (C + 1) * K)) (S * B) ≤ rk ε (S * Rm hH E T) + rk K B := by
  have hC := h.C0
  have e : S * B = S * Rm hH E T * (1 + (diagonal W - Complex.I • (1 : Matrix n n ℂ)) * B) := by
    conv_lhs => rw [h.left]
    rw [mul_assoc]
  rw [e]
  refine (rk_mul hε (by positivity)).trans (Nat.add_le_add_left ?_ _)
  refine (rk_add zero_le_one (by positivity)).trans ?_
  rw [rk_zero one_op, zero_add]
  exact rk_mul_left hK h.Wi_op

/-- **(24)**, right: the columns of `B` outside `S`. -/
lemma Sys.rk_right (S : Matrix n n ℂ) {ε K : ℝ} (hε : 0 ≤ ε) (hK : 0 ≤ K) :
    rk ((1 + K * (C + 1)) * ε) (B * S) ≤ rk ε (Rm hH E T * S) + rk K B := by
  have hC := h.C0
  have e : B * S = (1 + B * (diagonal W - Complex.I • (1 : Matrix n n ℂ))) * (Rm hH E T * S) := by
    conv_lhs => rw [h.right]
    rw [mul_assoc]
  rw [e, add_comm (rk ε _)]
  refine (rk_mul (by positivity) hε).trans (Nat.add_le_add_right ?_ _)
  refine (rk_add zero_le_one (by positivity)).trans ?_
  rw [rk_zero one_op, zero_add]
  exact rk_mul_right hK h.Wi_op

end

end

end Anderson3D.Damp
