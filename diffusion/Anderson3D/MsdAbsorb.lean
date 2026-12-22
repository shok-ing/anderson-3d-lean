import Anderson3D.MsdLogDet

/-!
# Removing an absorption: cross blocks of `B (1 + iB)⁻¹`

If `C = B - i B C` and `‖B‖ ≤ 1/2`, a cross block of `C` between two sets is a sum of few products, each with one cross
block of `B` between sets at a smaller distance, and a remainder that is exponentially small in the number of terms.
`absorb` states this for the logarithmic size `gd`.
-/

set_option linter.unusedSectionVars false

namespace Anderson3D.Msd

open Finset Matrix AndersonTools.Traces
open scoped BigOperators ComplexOrder

noncomputable section

variable {n : Type*} [Fintype n] [DecidableEq n]

lemma op_projMat (I : Finset n) : OpNormLe (projMat I) 1 := opNormLe_diagonal _ zero_le_one fun i => by split_ifs <;> simp

lemma op_one : OpNormLe (1 : Matrix n n ℂ) 1 := opNormLe_of_unitary 1 (by simp)

lemma op_pow {B : Matrix n n ℂ} {b : ℝ} (hB : OpNormLe B b) (k : ℕ) : OpNormLe (B ^ k) (b ^ k) := by
  induction k with
  | zero => simpa using op_one
  | succ k ih => rw [pow_succ, pow_succ]; exact opNormLe_mul ih hB

lemma projMat_mul (I J : Finset n) : projMat I * projMat J = projMat (I ∩ J) := by
  unfold projMat
  rw [diagonal_mul_diagonal]; congr 1; funext i
  by_cases h1 : i ∈ I <;> by_cases h2 : i ∈ J <;> simp [h1, h2]

/-- Sites below a level. -/
def lowS (D : n → ℝ) (a : ℝ) : Finset n := univ.filter fun x => D x ≤ a

/-- Sites above a level. -/
def highS (D : n → ℝ) (a : ℝ) : Finset n := univ.filter fun x => a < D x

lemma low_high (D : n → ℝ) (a : ℝ) : (1 : Matrix n n ℂ) = projMat (lowS D a) + projMat (highS D a) := by
  unfold projMat
  rw [diagonal_add, ← diagonal_one]; congr 1; funext i
  by_cases h : D i ≤ a
  · simp [lowS, highS, h, not_lt.2 h]
  · simp [lowS, highS, h, not_le.1 h]

/-- Left factors: paths that respect the levels. -/
def stay (I : Finset n) (B : Matrix n n ℂ) (D : n → ℝ) (h : ℝ) : ℕ → Matrix n n ℂ
  | 0 => projMat I
  | k + 1 => stay I B D h k * B * projMat (lowS D ((k + 1 : ℕ) * h))

lemma stay_op {B : Matrix n n ℂ} (hB : OpNormLe B 1) (I : Finset n) (D : n → ℝ) (h : ℝ) (k : ℕ) :
    OpNormLe (stay I B D h k) 1 := by
  induction k with
  | zero => exact op_projMat I
  | succ k ih =>
    have := opNormLe_mul (opNormLe_mul ih hB) (op_projMat (lowS D ((k + 1 : ℕ) * h)))
    rw [mul_one, mul_one] at this
    rw [stay]; exact this

lemma stay_proj {I : Finset n} {D : n → ℝ} (hI : ∀ x ∈ I, D x ≤ 0) (B : Matrix n n ℂ) (h : ℝ) (k : ℕ) :
    stay I B D h k * projMat (lowS D (k * h)) = stay I B D h k := by
  cases k with
  | zero =>
    rw [stay, projMat_mul]; congr 1
    refine inter_eq_left.2 fun x hx => ?_
    simpa [lowS] using hI x hx
  | succ k => rw [stay, mul_assoc, projMat_mul_self]

/-- First exit decomposition. -/
lemma first_exit (I : Finset n) (B : Matrix n n ℂ) (D : n → ℝ) (h : ℝ) (m : ℕ) :
    projMat I * B ^ m = stay I B D h m +
      ∑ j ∈ range m, stay I B D h j * B * projMat (highS D ((j + 1 : ℕ) * h)) * B ^ (m - 1 - j) := by
  induction m with
  | zero => simp [stay]
  | succ m ih =>
    have e1 : stay I B D h m * B = stay I B D h (m + 1) + stay I B D h m * B * projMat (highS D ((m + 1 : ℕ) * h)) := by
      rw [stay, ← mul_add, ← low_high, mul_one]
    rw [pow_succ, ← mul_assoc, ih, add_mul, e1, sum_range_succ, sum_mul, add_assoc]
    congr 1
    rw [add_comm]
    refine congrArg₂ (· + ·) (sum_congr rfl fun j hj => ?_) ?_
    · rw [mem_range] at hj
      rw [mul_assoc _ (B ^ _) B, ← pow_succ]; congr 2; omega
    · simp

lemma series_rest {B C : Matrix n n ℂ} (hC : C = B - Complex.I • (B * C)) (N : ℕ) :
    C = ∑ k ∈ range N, (-Complex.I) ^ k • B ^ (k + 1) + (-Complex.I) ^ N • (B ^ N * C) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_range_succ]
    have e : (-Complex.I) ^ N • (B ^ N * C) = (-Complex.I) ^ N • B ^ (N + 1) + (-Complex.I) ^ (N + 1) • (B ^ (N + 1) * C) := by
      conv_lhs => rw [hC]
      rw [mul_sub, smul_sub, ← pow_succ, mul_smul_comm, smul_smul, ← mul_assoc, ← pow_succ, sub_eq_add_neg, ← neg_smul,
        pow_succ (-Complex.I)]
      congr 2; ring
    rw [add_assoc, ← e]; exact ih

lemma hs_smul (c : ℂ) (A : Matrix n n ℂ) : hsNormSq (c • A) = ‖c‖ ^ 2 * hsNormSq A := by
  unfold hsNormSq
  simp only [Matrix.smul_apply, smul_eq_mul, norm_mul, mul_pow, mul_sum]

lemma gd_phase (c : ℂ) (A : Matrix n n ℂ) : gd (c • A) = gd (((‖c‖ : ℝ) : ℂ) • A) := by
  have h : ∀ v, vecNormSq ((c • A) *ᵥ v) = vecNormSq ((((‖c‖ : ℝ) : ℂ) • A) *ᵥ v) := fun v => by
    rw [Matrix.smul_mulVec, Matrix.smul_mulVec, vecNormSq_smul, vecNormSq_smul]; simp
  exact le_antisymm (gd_mono fun v => (h v).le) (gd_mono fun v => (h v).ge)

/-- Cross block of a power. -/
lemma power_block {D : n → ℝ} {I J : Finset n} (hI : ∀ x ∈ I, D x ≤ 0) (hJ : ∀ x ∈ J, 1 < D x) (B : Matrix n n ℂ) (k : ℕ) :
    projMat I * B ^ (k + 1) * projMat J = ∑ j ∈ range (k + 1), stay I B D (1 / ((k : ℝ) + 1)) j *
      (projMat (lowS D (j * (1 / ((k : ℝ) + 1)))) * B * projMat (highS D ((j + 1 : ℕ) * (1 / ((k : ℝ) + 1))))) *
        (B ^ (k - j) * projMat J) := by
  set h : ℝ := 1 / ((k : ℝ) + 1) with hh
  have hzero : stay I B D h (k + 1) * projMat J = 0 := by
    rw [← stay_proj hI, mul_assoc, projMat_mul]
    have : lowS D ((k + 1 : ℕ) * h) ∩ J = ∅ := by
      rw [eq_empty_iff_forall_notMem]
      intro x hx
      rw [mem_inter] at hx
      have h1 : D x ≤ (k + 1 : ℕ) * h := (mem_filter.1 hx.1).2
      have h2 : ((k + 1 : ℕ) : ℝ) * h = 1 := by rw [hh]; push_cast; field_simp
      rw [h2] at h1
      exact absurd (hJ x hx.2) (not_lt.2 h1)
    rw [this]; simp [projMat]
  rw [first_exit I B D h, add_mul, hzero, zero_add, sum_mul]
  refine sum_congr rfl fun j _ => ?_
  conv_lhs => rw [← stay_proj hI]
  rw [show k + 1 - 1 - j = k - j by omega]
  simp only [mul_assoc]

/-- One power. -/
lemma power_gd {B : Matrix n n ℂ} (hB1 : OpNormLe B 1) {D : n → ℝ} {I J : Finset n} (hI : ∀ x ∈ I, D x ≤ 0)
    (hJ : ∀ x ∈ J, 1 < D x) {N k : ℕ} (hkN : k < N) {s : ℝ} (hs : 0 ≤ s) :
    gd (((Real.sqrt ((N : ℝ) + 1) * s : ℝ) : ℂ) • (projMat I * B ^ (k + 1) * projMat J)) ≤
      ∑ j ∈ range (k + 1), gd (((s * (N + 1) : ℝ) : ℂ) •
        (projMat (lowS D (j * (1 / ((k : ℝ) + 1)))) * B * projMat (highS D ((j + 1 : ℕ) * (1 / ((k : ℝ) + 1)))))) := by
  have hN : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  rw [power_block hI hJ B k, smul_sum]
  refine (gd_sum _ _).trans (sum_le_sum fun j _ => ?_)
  rw [smul_smul, ← Complex.ofReal_mul, card_range]
  have hR : OpNormLe (B ^ (k - j) * projMat J) 1 := by
    have := opNormLe_mul (op_pow hB1 (k - j)) (op_projMat J)
    rwa [one_pow, mul_one] at this
  have h0 := gd_sandwich (Real.sqrt ((k + 1 : ℕ) : ℝ) * (Real.sqrt ((N : ℝ) + 1) * s))
    (stay_op hB1 I D (1 / ((k : ℝ) + 1)) j) hR
    (projMat (lowS D (j * (1 / ((k : ℝ) + 1)))) * B * projMat (highS D ((j + 1 : ℕ) * (1 / ((k : ℝ) + 1)))))
  rw [mul_one, mul_one] at h0
  refine h0.trans (gd_smul_mono _ (by positivity) ?_)
  have h1 : Real.sqrt ((k + 1 : ℕ) : ℝ) ≤ Real.sqrt ((N : ℝ) + 1) :=
    Real.sqrt_le_sqrt (by have : (k : ℝ) ≤ N := by exact_mod_cast hkN.le
                          push_cast; linarith)
  have h2 := Real.mul_self_sqrt hN.le
  calc _ ≤ Real.sqrt ((N : ℝ) + 1) * (Real.sqrt ((N : ℝ) + 1) * s) :=
        mul_le_mul_of_nonneg_right h1 (mul_nonneg (Real.sqrt_nonneg _) hs)
    _ = _ := by rw [← mul_assoc, h2]; ring

/-- **Removing the absorption.** -/
theorem absorb {B C : Matrix n n ℂ} (hC : C = B - Complex.I • (B * C)) (hB : OpNormLe B (1 / 2)) {D : n → ℝ}
    {I J : Finset n} (hI : ∀ x ∈ I, D x ≤ 0) (hJ : ∀ x ∈ J, 1 < D x) (N : ℕ) {s : ℝ} (hs : 0 ≤ s) :
    gd ((s : ℂ) • (projMat I * C * projMat J)) ≤
      ∑ k ∈ range N, ∑ j ∈ range (k + 1), gd (((s * (N + 1) : ℝ) : ℂ) •
        (projMat (lowS D (j * (1 / ((k : ℝ) + 1)))) * B * projMat (highS D ((j + 1 : ℕ) * (1 / ((k : ℝ) + 1)))))) +
      (s * (N + 1) * (1 / 2) ^ N) ^ 2 * hsNormSq C := by
  have hB1 : OpNormLe B 1 := opNormLe_mono hB (by norm_num)
  have hN : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  set F : ℕ → Matrix n n ℂ := fun k => if k < N then (s : ℂ) • ((-Complex.I) ^ k • (projMat I * B ^ (k + 1) * projMat J))
    else (s : ℂ) • ((-Complex.I) ^ N • (projMat I * (B ^ N * C) * projMat J)) with hF
  have e : (s : ℂ) • (projMat I * C * projMat J) = ∑ k ∈ range (N + 1), F k := by
    rw [sum_range_succ]
    have e1 : ∑ k ∈ range N, F k = ∑ k ∈ range N, (s : ℂ) • ((-Complex.I) ^ k • (projMat I * B ^ (k + 1) * projMat J)) :=
      sum_congr rfl fun k hk => by simp only [hF, mem_range.1 hk, ite_true]
    have e2 : F N = (s : ℂ) • ((-Complex.I) ^ N • (projMat I * (B ^ N * C) * projMat J)) := by simp [hF]
    rw [e1, e2, ← smul_sum, ← smul_add]
    conv_lhs => rw [series_rest hC N]
    rw [mul_add, add_mul, mul_sum, sum_mul]
    simp only [Matrix.mul_smul, Matrix.smul_mul]
  have hI1 : ∀ k : ℕ, ‖(-Complex.I) ^ k‖ = 1 := fun k => by rw [norm_pow, norm_neg, Complex.norm_I, one_pow]
  rw [e]
  have g := gd_sum (range (N + 1)) F
  have hcard : ((range (N + 1)).card : ℝ) = (N : ℝ) + 1 := by rw [card_range]; push_cast; rfl
  rw [hcard, sum_range_succ (fun i => gd (((Real.sqrt ((N : ℝ) + 1) : ℝ) : ℂ) • F i))] at g
  refine g.trans ?_
  refine add_le_add (sum_le_sum fun k hk => ?_) ?_
  · have hkN := mem_range.1 hk
    refine le_trans (le_of_eq ?_) (power_gd hB1 hI hJ hkN hs)
    have e4 : ((Real.sqrt ((N : ℝ) + 1) : ℝ) : ℂ) • F k =
        (((Real.sqrt ((N : ℝ) + 1) : ℝ) : ℂ) * ((s : ℂ) * (-Complex.I) ^ k)) • (projMat I * B ^ (k + 1) * projMat J) := by
      simp only [hF, hkN, ite_true]
      rw [smul_smul, smul_smul, mul_assoc]
    rw [e4, gd_phase]
    have hn : ‖((Real.sqrt ((N : ℝ) + 1) : ℝ) : ℂ) * ((s : ℂ) * (-Complex.I) ^ k)‖ = Real.sqrt ((N : ℝ) + 1) * s := by
      rw [norm_mul, norm_mul, hI1, mul_one, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg hs]
    rw [hn]
  · refine (gd_le_hs _).trans ?_
    have e2 : F N = (s : ℂ) • ((-Complex.I) ^ N • (projMat I * (B ^ N * C) * projMat J)) := by simp [hF]
    rw [e2, hs_smul, hs_smul, hs_smul, hI1, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs,
      sq_abs, Real.sq_sqrt hN.le]
    have h1 : hsNormSq (projMat I * (B ^ N * C) * projMat J) ≤ ((1 / 2) ^ N) ^ 2 * hsNormSq C := by
      refine (hsNormSq_mul_le_hsNormSq_mul_opNormSq (op_projMat J)).trans ?_
      rw [one_pow, mul_one]
      refine (hsNormSq_mul_le_opNormSq_mul_hsNormSq (op_projMat I)).trans ?_
      rw [one_pow, one_mul]
      exact hsNormSq_mul_le_opNormSq_mul_hsNormSq (op_pow hB N)
    have h2 : 0 ≤ ((1 / 2 : ℝ) ^ N) ^ 2 * hsNormSq C := mul_nonneg (sq_nonneg _) (hsNormSq_nonneg C)
    have h3 : (N : ℝ) + 1 ≤ ((N : ℝ) + 1) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) N]
    calc _ ≤ ((N : ℝ) + 1) * (s ^ 2 * (1 ^ 2 * (((1 / 2) ^ N) ^ 2 * hsNormSq C))) := by gcongr
      _ = ((N : ℝ) + 1) * (s ^ 2 * (((1 / 2) ^ N) ^ 2 * hsNormSq C)) := by ring
      _ ≤ ((N : ℝ) + 1) ^ 2 * (s ^ 2 * (((1 / 2) ^ N) ^ 2 * hsNormSq C)) :=
          mul_le_mul_of_nonneg_right h3 (mul_nonneg (sq_nonneg _) h2)
      _ = _ := by ring

/-- End points: coefficients of norm `e^a` cost a logarithm only. -/
theorem hs_ends {R C U W : Matrix n n ℂ} (hR : R = U * C * W) (hR1 : OpNormLe R 1) {b c : ℝ} (hU : OpNormLe U b)
    (hW : OpNormLe W c) : hsNormSq R ≤ 2 * gd (((b * c : ℝ) : ℂ) • C) := by
  refine (hs_le_gd hR1).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  have := gd_sandwich 1 hU hW C
  rw [Complex.ofReal_one, one_smul, one_mul, ← hR] at this
  exact this

end

end Anderson3D.Msd
