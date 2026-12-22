import Anderson3D.MsdCross
import Mathlib.Algebra.Order.Floor.Semifield

/-!
# Products of commutators without Schatten interpolation

`prod_two`: `‖∂P ∂Q‖₂² ≤ 9 ‖P‖ ‖Q‖ ‖∂²P‖₂ ‖∂²Q‖₂`, from cyclicity of the trace.

`prod_levels`: for `i + j = r` the product `∂^i A ∂^j B` is bounded in Hilbert-Schmidt norm by `‖A‖ ‖∂^r B‖₂` and
`‖B‖ ‖∂^r A‖₂`, with a constant `C^r` and a factor for the number of dyadic levels.

Here `∂ Z = [X, Z]` for a real diagonal `X`.
-/

set_option linter.unusedSectionVars false

namespace Anderson3D.Msd

open Finset Matrix AndersonTools.Traces
open scoped BigOperators ComplexOrder

noncomputable section

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Commutator with the diagonal matrix of `X`. -/
def cm (X : n → ℝ) (Z : Matrix n n ℂ) : Matrix n n ℂ := fun a b => ((X a - X b : ℝ) : ℂ) * Z a b

lemma cm_eq (X : n → ℝ) (Z : Matrix n n ℂ) :
    cm X Z = diagonal (fun a => (X a : ℂ)) * Z - Z * diagonal (fun a => (X a : ℂ)) := by
  funext a b
  simp only [cm, Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal]; push_cast; ring

lemma cm_mul (X : n → ℝ) (A B : Matrix n n ℂ) : cm X (A * B) = cm X A * B + A * cm X B := by
  simp only [cm_eq]; noncomm_ring

lemma cm_trace (X : n → ℝ) (A : Matrix n n ℂ) : (cm X A).trace = 0 := by
  simp [Matrix.trace, cm]

lemma cm_adj (X : n → ℝ) (A : Matrix n n ℂ) : (cm X A)ᴴ = -cm X Aᴴ := by
  funext a b
  simp only [Matrix.conjTranspose_apply, cm, Matrix.neg_apply, star_mul', Complex.star_def, Complex.conj_ofReal]
  push_cast; ring

lemma hsNorm_neg (A : Matrix n n ℂ) : hsNorm (-A) = hsNorm A := by simp [hsNorm, hsNormSq]

lemma hsNorm_adj (A : Matrix n n ℂ) : hsNorm Aᴴ = hsNorm A := by rw [hsNorm, hsNorm, hsNormSq_conjTranspose]

lemma hs_mul_adj (A : Matrix n n ℂ) : hsNorm (A * Aᴴ) = hsNorm (Aᴴ * A) := by
  have h : ∀ B : Matrix n n ℂ, hsNormSq (B * Bᴴ) = (Matrix.trace (Bᴴ * B * (Bᴴ * B))).re := fun B => by
    rw [hsNormSq_eq_trace_conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose]
    rw [show B * Bᴴ * (B * Bᴴ) = B * (Bᴴ * (B * Bᴴ)) by simp only [mul_assoc], trace_mul_comm]
    simp only [mul_assoc]
  rw [hsNorm, hsNorm, h]
  have h2 := h Aᴴ
  rw [conjTranspose_conjTranspose] at h2
  rw [h2]
  congr 2
  rw [show A * Aᴴ * (A * Aᴴ) = A * (Aᴴ * (A * Aᴴ)) by simp only [mul_assoc], trace_mul_comm A]
  simp only [mul_assoc]

/-- Fourth order norm of a first commutator. -/
lemma four_le (X : n → ℝ) {P : Matrix n n ℂ} {p : ℝ} (hP : OpNormLe P p) :
    hsNorm ((cm X P)ᴴ * cm X P) ≤ 3 * p * hsNorm (cm X (cm X P)) := by
  set D := cm X P with hD
  set E := cm X D with hE
  have hp := hP.1
  -- integration by parts
  have h1 : Matrix.trace (D * (Dᴴ * D * Dᴴ)) = -Matrix.trace (P * cm X (Dᴴ * D * Dᴴ)) := by
    have h2 := cm_trace X (P * (Dᴴ * D * Dᴴ))
    rw [cm_mul, trace_add] at h2
    exact eq_neg_of_add_eq_zero_left h2
  have hDa : cm X Dᴴ = -Eᴴ := by rw [hE, cm_adj X D, neg_neg]
  have h3 : cm X (Dᴴ * D * Dᴴ) = -(Eᴴ * (D * Dᴴ)) + Dᴴ * E * Dᴴ - Dᴴ * D * Eᴴ := by
    rw [cm_mul, cm_mul, hDa, ← hE]; noncomm_ring
  set w := hsNorm (Dᴴ * D) with hw
  have hw' : hsNorm (D * Dᴴ) = w := hs_mul_adj D
  have hw0 : 0 ≤ w := hsNorm_nonneg _
  set e := hsNorm E with he
  have he0 : 0 ≤ e := hsNorm_nonneg _
  have hPhs : ∀ A : Matrix n n ℂ, hsNorm (P * A) ≤ p * hsNorm A := fun A => hsNorm_mul_le_opNorm_mul_hsNorm hP
  have t1 : ‖Matrix.trace (P * (Eᴴ * (D * Dᴴ)))‖ ≤ p * e * w := by
    rw [← mul_assoc]
    refine (norm_trace_mul_le_hsNorm _ _).trans ?_
    rw [hw']
    exact mul_le_mul_of_nonneg_right ((hPhs _).trans (by rw [hsNorm_adj])) hw0
  have t2 : ‖Matrix.trace (P * (Dᴴ * D * Eᴴ))‖ ≤ p * e * w := by
    rw [← mul_assoc]
    refine (norm_trace_mul_le_hsNorm _ _).trans ?_
    rw [hsNorm_adj]
    calc _ ≤ p * w * e := mul_le_mul_of_nonneg_right (hPhs _) he0
      _ = _ := by ring
  have t3 : ‖Matrix.trace (P * (Dᴴ * E * Dᴴ))‖ ≤ p * e * w := by
    -- `tr (P Dᴴ E Dᴴ) = tr ((Dᴴ P Dᴴ) E)`
    have e1 : Matrix.trace (P * (Dᴴ * E * Dᴴ)) = Matrix.trace (Dᴴ * P * Dᴴ * E) := by
      rw [show P * (Dᴴ * E * Dᴴ) = (P * Dᴴ * E) * Dᴴ by simp only [mul_assoc], trace_mul_comm]
      simp only [mul_assoc]
    rw [e1]
    refine (norm_trace_mul_le_hsNorm _ _).trans ?_
    have h5 : hsNorm (Dᴴ * P * Dᴴ) ≤ p * w := by
      -- `‖Dᴴ P Dᴴ‖² = tr (D Dᴴ (P Dᴴ D Pᴴ)) ≤ ‖D Dᴴ‖ ‖P Dᴴ D Pᴴ‖`
      have h6 : hsNormSq (Dᴴ * P * Dᴴ) ≤ (p * w) ^ 2 := by
        rw [← hsNormSq_conjTranspose, hsNormSq_eq_trace_conjTranspose_mul, conjTranspose_conjTranspose]
        have e2 : Matrix.trace (Dᴴ * P * Dᴴ * (Dᴴ * P * Dᴴ)ᴴ) = Matrix.trace ((D * Dᴴ) * (P * (Dᴴ * D) * Pᴴ)) := by
          simp only [conjTranspose_mul, conjTranspose_conjTranspose]
          rw [show Dᴴ * P * Dᴴ * (D * (Pᴴ * D)) = (Dᴴ * P * Dᴴ * D * Pᴴ) * D by simp only [mul_assoc], trace_mul_comm]
          simp only [mul_assoc]
        rw [e2]
        refine (Complex.re_le_norm _).trans ((norm_trace_mul_le_hsNorm _ _).trans ?_)
        rw [hw']
        have h7 : hsNorm (P * (Dᴴ * D) * Pᴴ) ≤ p * w * p :=
          (hs_mul_right (opNormLe_conjTranspose hP)).trans (mul_le_mul_of_nonneg_right (hPhs _) hp)
        nlinarith [mul_le_mul_of_nonneg_left h7 hw0]
      rw [hsNorm, ← Real.sqrt_sq (mul_nonneg hp hw0)]
      exact Real.sqrt_le_sqrt h6
    calc _ ≤ p * w * e := mul_le_mul_of_nonneg_right h5 he0
      _ = _ := by ring
  have h8 : w ^ 2 ≤ 3 * p * e * w := by
    have e3 : w ^ 2 = (Matrix.trace (D * (Dᴴ * D * Dᴴ))).re := by
      rw [hw, hsNorm_sq, hsNormSq_eq_trace_conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
        show D * (Dᴴ * D * Dᴴ) = (D * Dᴴ * D) * Dᴴ by simp only [mul_assoc], trace_mul_comm (D * Dᴴ * D)]
      simp only [mul_assoc]
    rw [e3, h1, h3]
    refine (Complex.re_le_norm _).trans ?_
    rw [norm_neg, mul_sub, mul_add, mul_neg, trace_sub, trace_add, trace_neg]
    refine (norm_sub_le _ _).trans ((add_le_add_left (norm_add_le _ _) _).trans ?_)
    rw [norm_neg]; linarith
  rcases hw0.eq_or_lt with h0 | h0
  · rw [← h0]; positivity
  · by_contra hc
    push Not at hc
    nlinarith

/-- **Two first commutators against two second commutators.** -/
theorem prod_two (X : n → ℝ) {P Q : Matrix n n ℂ} {p q : ℝ} (hP : OpNormLe P p) (hQ : OpNormLe Q q) :
    hsNorm (cm X P * cm X Q) ^ 2 ≤ 9 * p * q * hsNorm (cm X (cm X P)) * hsNorm (cm X (cm X Q)) := by
  set D := cm X P
  set F := cm X Q
  have h1 : hsNorm (D * F) ^ 2 ≤ hsNorm (Dᴴ * D) * hsNorm (F * Fᴴ) := by
    rw [hsNorm_sq, hsNormSq_eq_trace_conjTranspose_mul]
    have e : Matrix.trace ((D * F)ᴴ * (D * F)) = Matrix.trace ((Dᴴ * D) * (F * Fᴴ)) := by
      rw [conjTranspose_mul, show Fᴴ * Dᴴ * (D * F) = Fᴴ * (Dᴴ * D * F) by simp only [mul_assoc], trace_mul_comm]
      simp only [mul_assoc]
    rw [e]
    exact (Complex.re_le_norm _).trans (norm_trace_mul_le_hsNorm _ _)
  rw [hs_mul_adj] at h1
  refine h1.trans ((mul_le_mul (four_le X hP) (four_le X hQ) (hsNorm_nonneg _) ?_).trans (le_of_eq (by ring)))
  exact mul_nonneg (mul_nonneg (by norm_num) hP.1) (hsNorm_nonneg _)

lemma hsNorm_smul (c : ℂ) (A : Matrix n n ℂ) : hsNorm (c • A) = ‖c‖ * hsNorm A := by
  have h : hsNormSq (c • A) = ‖c‖ ^ 2 * hsNormSq A := by
    unfold hsNormSq
    simp only [mul_sum, Matrix.smul_apply, smul_eq_mul, norm_mul, mul_pow]
  rw [hsNorm, h, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg _), hsNorm]

/-- Mixed term of a second commutator. -/
lemma mixed_le (X : n → ℝ) {P Q : Matrix n n ℂ} {p q : ℝ} (hP : OpNormLe P p) (hQ : OpNormLe Q q) {e : ℝ} (he : 0 < e) :
    2 * hsNorm (cm X P * cm X Q) ≤ e * (p * hsNorm (cm X (cm X Q))) + 9 / e * (q * hsNorm (cm X (cm X P))) := by
  set A := p * hsNorm (cm X (cm X Q)) with hA
  set B := q * hsNorm (cm X (cm X P)) with hB
  have hA0 : 0 ≤ A := mul_nonneg hP.1 (hsNorm_nonneg _)
  have hB0 : 0 ≤ B := mul_nonneg hQ.1 (hsNorm_nonneg _)
  have h1 : hsNorm (cm X P * cm X Q) ^ 2 ≤ 9 * (A * B) := (prod_two X hP hQ).trans (le_of_eq (by rw [hA, hB]; ring))
  have h2 : (2 * hsNorm (cm X P * cm X Q)) ^ 2 ≤ (e * A + 9 / e * B) ^ 2 := by
    have h3 : (e * A + 9 / e * B) ^ 2 = (e * A - 9 / e * B) ^ 2 + 36 * (A * B) := by field_simp; ring
    rw [h3]; nlinarith [sq_nonneg (e * A - 9 / e * B)]
  exact (abs_le_of_sq_le_sq' h2 (by positivity)).2

lemma cm_cm_mul (X : n → ℝ) (A B : Matrix n n ℂ) :
    cm X (cm X (A * B)) = cm X (cm X A) * B + (2 : ℂ) • (cm X A * cm X B) + A * cm X (cm X B) := by
  have h : ∀ C D : Matrix n n ℂ, cm X (C + D) = cm X C + cm X D := fun C D => by
    funext a b; simp only [cm, Matrix.add_apply]; ring
  rw [cm_mul, h, cm_mul, cm_mul, two_smul]; abel

/-- **Second commutator of a product.** -/
theorem second_mul (X : n → ℝ) {P Q : Matrix n n ℂ} {p q : ℝ} (hP : OpNormLe P p) (hQ : OpNormLe Q q) :
    hsNorm (cm X (cm X (P * Q))) ≤ 4 * (p * hsNorm (cm X (cm X Q)) + q * hsNorm (cm X (cm X P))) := by
  rw [cm_cm_mul]
  have h1 := mixed_le X hP hQ (e := 3) (by norm_num)
  have h2 : hsNorm (cm X (cm X P) * Q) ≤ hsNorm (cm X (cm X P)) * q := hs_mul_right hQ
  have h3 : hsNorm (P * cm X (cm X Q)) ≤ p * hsNorm (cm X (cm X Q)) := hsNorm_mul_le_opNorm_mul_hsNorm hP
  have h4 : hsNorm ((2 : ℂ) • (cm X P * cm X Q)) = 2 * hsNorm (cm X P * cm X Q) := by rw [hsNorm_smul]; norm_num
  refine (hsNorm_add_le _ _).trans ((add_le_add_left (hsNorm_add_le _ _) _).trans ?_)
  rw [h4]; linarith

/-- **Change of the width at order two.** If `Y = c Z + i θ Z Y` with a small real `θ`, the second commutator of `Y` is
bounded by the one of `Z`. -/
theorem second_resolvent (X : n → ℝ) {Z Y : Matrix n n ℂ} {c θ : ℝ} (hc : 0 ≤ c) (hθ0 : 0 ≤ θ) (hθ : θ ≤ 1 / 4)
    (hZ : OpNormLe Z 1) (hY : OpNormLe Y 2) (e : Y = (c : ℂ) • Z + (Complex.I * θ) • (Z * Y)) :
    hsNorm (cm X (cm X Y)) ≤ (2 * c + 20) * hsNorm (cm X (cm X Z)) := by
  have hs : ∀ (a : ℂ) (C : Matrix n n ℂ), cm X (a • C) = a • cm X C := fun a C => by
    funext i j; simp only [cm, Matrix.smul_apply, smul_eq_mul]; ring
  have ha : ∀ C D : Matrix n n ℂ, cm X (C + D) = cm X C + cm X D := fun C D => by
    funext a b; simp only [cm, Matrix.add_apply]; ring
  set y := hsNorm (cm X (cm X Y)) with hy
  set z := hsNorm (cm X (cm X Z)) with hz
  have hy0 : 0 ≤ y := hsNorm_nonneg _
  have hz0 : 0 ≤ z := hsNorm_nonneg _
  have h1 : hsNorm (cm X (cm X (Z * Y))) ≤ 2 * y + 20 * z := by
    rw [cm_cm_mul]
    have h1 := mixed_le X hZ hY (e := 1) (by norm_num)
    have h2 : hsNorm (cm X (cm X Z) * Y) ≤ z * 2 := hs_mul_right hY
    have h3 : hsNorm (Z * cm X (cm X Y)) ≤ 1 * y := hsNorm_mul_le_opNorm_mul_hsNorm hZ
    have h4 : hsNorm ((2 : ℂ) • (cm X Z * cm X Y)) = 2 * hsNorm (cm X Z * cm X Y) := by rw [hsNorm_smul]; norm_num
    refine (hsNorm_add_le _ _).trans ((add_le_add_left (hsNorm_add_le _ _) _).trans ?_)
    rw [h4]; norm_num at h1; linarith
  have h2 : y ≤ c * z + θ * (2 * y + 20 * z) := by
    have e1 : cm X (cm X Y) = (c : ℂ) • cm X (cm X Z) + (Complex.I * θ) • cm X (cm X (Z * Y)) := by
      conv_lhs => rw [e]
      rw [ha, ha, hs, hs, hs, hs]
    have e2 : y = hsNorm ((c : ℂ) • cm X (cm X Z) + (Complex.I * θ) • cm X (cm X (Z * Y))) := congrArg hsNorm e1
    refine e2.le.trans ((hsNorm_add_le _ _).trans ?_)
    rw [hsNorm_smul, hsNorm_smul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hc, abs_of_nonneg hθ0]
    exact add_le_add_right (mul_le_mul_of_nonneg_left h1 hθ0) _
  have h3 : θ * (2 * y + 20 * z) ≤ 1 / 4 * (2 * y + 20 * z) := mul_le_mul_of_nonneg_right hθ (by positivity)
  nlinarith

/-! ### Dyadic levels -/

lemma near_mono_blk (X : n → ℝ) {lam : ℝ} {a b : n} (h : nearB (blk X lam a) (blk X lam b)) :
    nearB (blk X (2 * lam) a) (blk X (2 * lam) b) := by
  have e : ∀ c, blk X (2 * lam) c = blk X lam c / 2 := fun c => by
    unfold blk
    rw [mul_comm, ← div_div, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Nat.floor_div_natCast]
  rw [e, e]; unfold nearB at h ⊢; omega

/-- Entries of level `l`: near at width `2 lam`, not near at width `lam`. -/
lemma hs_shell {X : n → ℝ} (hX : ∀ a, 0 ≤ X a) {lam : ℝ} (hl : 0 < lam) (A : Matrix n n ℂ) {i j : ℕ} :
    hsNorm (nearP X (2 * lam) (dd X i A) - nearP X lam (dd X i A)) ≤ (lam ^ j)⁻¹ * Real.sqrt (momS X (i + j) A) := by
  rw [hsNorm, ← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ (lam ^ j)⁻¹), ← Real.sqrt_mul (sq_nonneg _)]
  refine Real.sqrt_le_sqrt ?_
  unfold hsNormSq momS
  simp only [mul_sum]
  refine sum_le_sum fun a _ => sum_le_sum fun b _ => ?_
  have hnn : 0 ≤ ((lam ^ j)⁻¹) ^ 2 * ((X a - X b) ^ (2 * (i + j)) * ‖A a b‖ ^ 2) :=
    mul_nonneg (sq_nonneg _) (mul_nonneg (by rw [pow_mul]; positivity) (sq_nonneg _))
  rw [Matrix.sub_apply, nearP, nearP]
  by_cases h : nearB (blk X lam a) (blk X lam b)
  · rw [ite_eq_left (near_mono_blk X h), ite_eq_left h, sub_self, norm_zero, zero_pow two_ne_zero]; exact hnn
  · rw [ite_eq_right h, sub_zero]
    split_ifs with h'
    · have ha := blk_bounds hX hl a
      have hb := blk_bounds hX hl b
      have h3 : lam ≤ |X a - X b| := by
        unfold nearB at h
        rcases not_and_or.1 h with h | h
        · have h1 : (blk X lam b : ℝ) + 2 ≤ blk X lam a := by exact_mod_cast (by omega : blk X lam b + 2 ≤ blk X lam a)
          refine le_trans ?_ (le_abs_self _); nlinarith
        · have h1 : (blk X lam a : ℝ) + 2 ≤ blk X lam b := by exact_mod_cast (by omega : blk X lam a + 2 ≤ blk X lam b)
          rw [abs_sub_comm]
          refine le_trans ?_ (le_abs_self _); nlinarith
      rw [dd, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_pow]
      have h5 : |X a - X b| ^ i / |(i.factorial : ℝ)| ≤ (lam ^ j)⁻¹ * |X a - X b| ^ (i + j) := by
        have h6 : |X a - X b| ^ i / |(i.factorial : ℝ)| ≤ |X a - X b| ^ i := by
          rw [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) i.factorial)]
          exact div_le_self (by positivity) (by exact_mod_cast Nat.succ_le_of_lt (Nat.factorial_pos i))
        refine h6.trans ?_
        rw [← div_eq_inv_mul, le_div_iff₀ (by positivity), pow_add]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hl.le h3 j) (by positivity)
      calc _ ≤ ((lam ^ j)⁻¹ * |X a - X b| ^ (i + j) * ‖A a b‖) ^ 2 :=
            pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right h5 (norm_nonneg _)) 2
        _ = _ := by rw [mul_pow, mul_pow, ← pow_mul, mul_comm (i + j) 2, pow_mul |X a - X b|, sq_abs, ← pow_mul]; ring
    · rw [norm_zero, zero_pow two_ne_zero]; exact hnn

/-- Summation by parts for two telescoping sequences. -/
lemma tele_prod {R : Type*} [Ring R] (a b : ℕ → R) (m : ℕ) : a m * b m = a 0 * b 0 +
    ∑ l ∈ range m, ((a (l + 1) - a l) * b (l + 1) + a l * (b (l + 1) - b l)) := by
  induction m with
  | zero => simp
  | succ m ih => rw [sum_range_succ, ← add_assoc, ← ih]; noncomm_ring

/-- **Product of two commutators, by dyadic levels.** The width `lam` is the smallest scale, `2 ^ m lam` the size of
`X`. -/
theorem prod_levels {X : n → ℝ} (hX : ∀ a, 0 ≤ X a) {lam : ℝ} (hl : 0 < lam) {m : ℕ} (hXm : ∀ a, X a ≤ 2 ^ m * lam)
    {A B : Matrix n n ℂ} {α β : ℝ} (hA : OpNormLe A α) (hB : OpNormLe B β) (i j : ℕ) :
    hsNorm (dd X i A * dd X j B) ≤ 2 * (3 * lam) ^ (i + j) * α * hsNorm B +
      m * (2 * 6 ^ (i + j) * (β * Real.sqrt (momS X (i + j) A) + α * Real.sqrt (momS X (i + j) B))) := by
  set w : ℕ → ℝ := fun l => 2 ^ l * lam with hw
  have hw0 : ∀ l, 0 < w l := fun l => by simp only [hw]; positivity
  have hws : ∀ l, w (l + 1) = 2 * w l := fun l => by simp only [hw]; rw [pow_succ]; ring
  have hall : ∀ Z : Matrix n n ℂ, nearP X (w m) Z = Z := fun Z => by
    funext a b
    have h1 : ∀ c, blk X (w m) c ≤ 1 := fun c => by
      unfold blk
      refine Nat.floor_le_of_le ?_
      rw [div_le_iff₀ (hw0 m)]; simpa using hXm c
    rw [nearP, ite_eq_left]
    have := h1 a; have := h1 b; unfold nearB; omega
  have hα := hA.1
  have hβ := hB.1
  have e := tele_prod (fun l => nearP X (w l) (dd X i A)) (fun l => nearP X (w l) (dd X j B)) m
  simp only [hall] at e
  rw [e]
  refine (hsNorm_add_le _ _).trans (add_le_add ?_ ((hsNorm_sum_le _ _).trans ?_))
  · have hw00 : w 0 = lam := by simp [hw]
    rw [hw00]
    refine (hsNorm_mul_le_opNorm_mul_hsNorm (op_near hX hl hA i)).trans ?_
    refine (mul_le_mul_of_nonneg_left (hs_near hX hl B j) (by positivity)).trans (le_of_eq ?_)
    rw [pow_add]; ring
  · have hterm : ∀ l ∈ range m, hsNorm ((nearP X (w (l + 1)) (dd X i A) - nearP X (w l) (dd X i A)) * nearP X (w (l + 1)) (dd X j B) +
        nearP X (w l) (dd X i A) * (nearP X (w (l + 1)) (dd X j B) - nearP X (w l) (dd X j B))) ≤
        2 * 6 ^ (i + j) * (β * Real.sqrt (momS X (i + j) A) + α * Real.sqrt (momS X (i + j) B)) := by
      intro l _
      rw [hws]
      have hq := hw0 l
      have sA := Real.sqrt_nonneg (momS X (i + j) A)
      have sB := Real.sqrt_nonneg (momS X (i + j) B)
      have k1 : (6 : ℝ) ^ j ≤ 6 ^ (i + j) := pow_le_pow_right₀ (by norm_num) (by omega)
      have k2 : (3 : ℝ) ^ i ≤ 6 ^ (i + j) :=
        (pow_le_pow_left₀ (by norm_num) (by norm_num) i).trans (pow_le_pow_right₀ (by norm_num) (by omega))
      refine (hsNorm_add_le _ _).trans ?_
      have t1 : hsNorm ((nearP X (2 * w l) (dd X i A) - nearP X (w l) (dd X i A)) * nearP X (2 * w l) (dd X j B)) ≤
          2 * 6 ^ (i + j) * (β * Real.sqrt (momS X (i + j) A)) := by
        have h1 := op_near hX (by positivity : 0 < 2 * w l) hB j
        refine (hs_mul_right h1).trans ((mul_le_mul_of_nonneg_right (hs_shell hX hq A (j := j)) h1.1).trans ?_)
        have e1 : ((w l) ^ j)⁻¹ * Real.sqrt (momS X (i + j) A) * (2 * (3 * (2 * w l)) ^ j * β) =
            2 * 6 ^ j * (β * Real.sqrt (momS X (i + j) A)) := by
          have hn : (w l) ^ j ≠ 0 := (pow_pos hq j).ne'
          rw [show 3 * (2 * w l) = 6 * w l by ring, mul_pow]
          calc _ = ((w l) ^ j)⁻¹ * (w l) ^ j * (2 * 6 ^ j * (β * Real.sqrt (momS X (i + j) A))) := by ring
            _ = _ := by rw [inv_mul_cancel₀ hn, one_mul]
        rw [e1]; gcongr
      have t2 : hsNorm (nearP X (w l) (dd X i A) * (nearP X (2 * w l) (dd X j B) - nearP X (w l) (dd X j B))) ≤
          2 * 6 ^ (i + j) * (α * Real.sqrt (momS X (i + j) B)) := by
        have h1 := op_near hX hq hA i
        have h2 := hs_shell hX hq B (i := j) (j := i)
        rw [add_comm j i] at h2
        refine (hsNorm_mul_le_opNorm_mul_hsNorm h1).trans ((mul_le_mul_of_nonneg_left h2 h1.1).trans ?_)
        have e1 : 2 * (3 * w l) ^ i * α * (((w l) ^ i)⁻¹ * Real.sqrt (momS X (i + j) B)) =
            2 * 3 ^ i * (α * Real.sqrt (momS X (i + j) B)) := by
          have hn : (w l) ^ i ≠ 0 := (pow_pos hq i).ne'
          rw [mul_pow]
          calc _ = ((w l) ^ i)⁻¹ * (w l) ^ i * (2 * 3 ^ i * (α * Real.sqrt (momS X (i + j) B))) := by ring
            _ = _ := by rw [inv_mul_cancel₀ hn, one_mul]
        rw [e1]; gcongr
      linarith
    refine (sum_le_sum hterm).trans (le_of_eq ?_)
    rw [sum_const, card_range, nsmul_eq_mul]

end

end Anderson3D.Msd
