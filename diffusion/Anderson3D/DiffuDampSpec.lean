import Anderson3D.DiffuDampRk

/-!
# Removal of the damping: functions of a Hermitian matrix

`fn hH f` : the function `f` of the Hermitian matrix `H`. `rho hH η E x` : its local density at scale `η`.
* `hs_proj_fn` : Hilbert-Schmidt norm of some rows of `fn hH f`.
* `cnt_le`, `tail_hs` : eigenvalues within `a` of `E`, and the tail beyond `a`, in terms of the density at scale `a`.
* `fn_split` : solutions of `(H - E) Y = T G` are a matrix of rank `cnt a` plus one controlled by the tail.
-/

set_option linter.unusedSectionVars false

namespace Anderson3D.Damp

open Finset Matrix AndersonTools.Traces Anderson3D.Msd
open scoped BigOperators ComplexOrder

noncomputable section

variable {n : Type*} [Fintype n] [DecidableEq n] {H : Matrix n n ℂ} (hH : H.IsHermitian)

/-- Eigenvector matrix. -/
def Um : Matrix n n ℂ := (hH.eigenvectorUnitary : Matrix n n ℂ)

lemma Um1 : Um hH * (Um hH)ᴴ = 1 := Unitary.coe_mul_star_self hH.eigenvectorUnitary
lemma Um2 : (Um hH)ᴴ * Um hH = 1 := Unitary.coe_star_mul_self hH.eigenvectorUnitary

/-- Function of `H`. -/
def fn (f : ℝ → ℂ) : Matrix n n ℂ := Um hH * diagonal (fun k => f (hH.eigenvalues k)) * (Um hH)ᴴ

lemma fn_mul (f g : ℝ → ℂ) : fn hH f * fn hH g = fn hH fun x => f x * g x := by
  have e : fn hH f * fn hH g = Um hH * diagonal (fun k => f (hH.eigenvalues k)) * ((Um hH)ᴴ * Um hH) * diagonal (fun k => g (hH.eigenvalues k)) * (Um hH)ᴴ := by
    simp only [fn, mul_assoc]
  rw [e, Um2, mul_one, mul_assoc (Um hH), diagonal_mul_diagonal]; rfl

lemma fn_one : fn hH (fun _ => 1) = 1 := by
  rw [fn, show (diagonal fun _ : n => (1 : ℂ)) = 1 from diagonal_one, mul_one, Um1]

lemma fn_add (f g : ℝ → ℂ) : fn hH f + fn hH g = fn hH fun x => f x + g x := by
  rw [fn, fn, fn, ← add_mul, ← mul_add, diagonal_add]

lemma fn_smul (c : ℂ) (f : ℝ → ℂ) : fn hH (fun x => c * f x) = c • fn hH f := by
  have : (diagonal fun k => c * f (hH.eigenvalues k)) = c • diagonal fun k => f (hH.eigenvalues k) := by rw [← diagonal_smul]; rfl
  rw [fn, this, Matrix.mul_smul, Matrix.smul_mul]; rfl

lemma fn_id : fn hH (fun x => (x : ℂ)) = H := by
  have h := hH.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at h
  exact h.symm

lemma fn_shift (c : ℂ) : fn hH (fun x => (x : ℂ) - c) = H - c • (1 : Matrix n n ℂ) := by
  have h := fn_add hH (fun x => (x : ℂ)) fun _ => (-c) * 1
  rw [fn_id, fn_smul, fn_one] at h
  rw [sub_eq_add_neg, ← neg_smul, h]
  congr 1; funext x; ring

lemma fn_adj (f : ℝ → ℂ) : (fn hH f)ᴴ = fn hH fun x => star (f x) := by
  rw [fn, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, diagonal_conjTranspose, ← mul_assoc]; rfl

/-- Number of eigenvalues at distance at most `a` from `E`. -/
def cnt (a E : ℝ) : ℕ := (univ.filter fun k => |hH.eigenvalues k - E| ≤ a).card

/-- Local density at scale `η`. -/
def rho (η E : ℝ) (x : n) : ℝ := ∑ k, ‖Um hH x k‖ ^ 2 * (η / ((hH.eigenvalues k - E) ^ 2 + η ^ 2))

lemma rho_nonneg {η : ℝ} (hη : 0 ≤ η) (E : ℝ) (x : n) : 0 ≤ rho hH η E x := Finset.sum_nonneg fun k _ => by positivity

lemma col_one (k : n) : ∑ x, ‖Um hH x k‖ ^ 2 = 1 := by
  have h := congrArg Complex.re (congrFun (congrFun (Um2 hH) k) k)
  rw [Matrix.mul_apply, Matrix.one_apply_eq, Complex.re_sum, Complex.one_re] at h
  rw [← h]
  refine sum_congr rfl fun x _ => ?_
  rw [conjTranspose_apply, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]

lemma rho_sum (η E : ℝ) : ∑ x, rho hH η E x = ∑ k, η / ((hH.eigenvalues k - E) ^ 2 + η ^ 2) := by
  simp only [rho]
  rw [sum_comm]
  exact sum_congr rfl fun k _ => by rw [← sum_mul, col_one, one_mul]

lemma hs_unit (Y : Matrix n n ℂ) : hsNormSq (Y * (Um hH)ᴴ) = hsNormSq Y := by
  rw [hsNormSq_eq_trace_conjTranspose_mul, hsNormSq_eq_trace_conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, mul_assoc,
    Matrix.trace_mul_comm, mul_assoc, mul_assoc, Um2, mul_one]

/-- Some rows of a function of `H`. -/
lemma hs_proj_fn (S : Finset n) (f : ℝ → ℂ) : hsNormSq (projMat S * fn hH f) = ∑ x ∈ S, ∑ k, ‖Um hH x k‖ ^ 2 * ‖f (hH.eigenvalues k)‖ ^ 2 := by
  rw [fn, ← mul_assoc, hs_unit, ← mul_assoc, hsNormSq, ← Finset.sum_filter_add_sum_filter_not univ (fun x => x ∈ S)]
  have h2 : ∑ x with ¬x ∈ S, ∑ j, ‖(projMat S * Um hH * diagonal fun k => f (hH.eigenvalues k)) x j‖ ^ 2 = 0 := by
    refine Finset.sum_eq_zero fun x hx => Finset.sum_eq_zero fun j _ => ?_
    rw [mul_diagonal, projMat, diagonal_mul, ite_eq_right (mem_filter.1 hx).2]; simp
  rw [h2, add_zero, filter_univ_mem]
  refine sum_congr rfl fun x hx => sum_congr rfl fun j _ => ?_
  rw [mul_diagonal, projMat, diagonal_mul, ite_eq_left hx, one_mul, norm_mul, mul_pow]

lemma hs_fn (f : ℝ → ℂ) : hsNormSq (fn hH f) = ∑ k, ‖f (hH.eigenvalues k)‖ ^ 2 := by
  have h := hs_proj_fn hH univ f
  have e : projMat (univ : Finset n) = (1 : Matrix n n ℂ) := by simp [projMat]
  rw [e, one_mul, sum_comm] at h
  rw [h]
  exact sum_congr rfl fun k _ => by rw [← sum_mul, col_one, one_mul]

lemma rank_fn_le (f : ℝ → ℂ) : (fn hH f).rank ≤ (univ.filter fun k => f (hH.eigenvalues k) ≠ 0).card := by
  refine (rank_mul_le_left _ _).trans ((rank_mul_le_right _ _).trans ?_)
  rw [rank_diagonal, Fintype.card_subtype]

/-- Count from the density. -/
lemma cnt_le {a : ℝ} (ha : 0 < a) (E : ℝ) : (cnt hH a E : ℝ) ≤ 2 * a * ∑ x, rho hH a E x := by
  rw [rho_sum, cnt, Finset.card_filter, mul_sum]
  push_cast
  refine sum_le_sum fun k _ => ?_
  split_ifs with h
  · have h1 : (hH.eigenvalues k - E) ^ 2 ≤ a ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h 2
    rw [mul_div_assoc', le_div_iff₀ (by positivity)]
    nlinarith
  · positivity

/-- Low part and tail. -/
def lo (a E : ℝ) (x : ℝ) : ℂ := if |x - E| ≤ a then 1 else 0
/-- Tail of the inverse. -/
def ta (a E T : ℝ) (x : ℝ) : ℂ := if |x - E| ≤ a then 0 else ((T / (x - E) : ℝ) : ℂ)

lemma rank_lo (a E : ℝ) : (fn hH (lo a E)).rank ≤ cnt hH a E := by
  refine (rank_fn_le hH _).trans (le_of_eq ?_)
  rw [cnt]; congr 1
  ext k
  by_cases h : |hH.eigenvalues k - E| ≤ a <;> simp [lo, h]

lemma tail_hs {a T : ℝ} (ha : 0 < a) (E : ℝ) : hsNormSq (fn hH (ta a E T)) ≤ 2 * T ^ 2 / a * ∑ x, rho hH a E x := by
  rw [hs_fn, rho_sum, mul_sum]
  refine sum_le_sum fun k _ => ?_
  rw [ta]
  split_ifs with h
  · rw [norm_zero, zero_pow two_ne_zero]; positivity
  · have h1 : a ^ 2 ≤ (hH.eigenvalues k - E) ^ 2 := by rw [← sq_abs (_ - _)]; exact pow_le_pow_left₀ ha.le (not_le.1 h).le 2
    have h2 : 0 < (hH.eigenvalues k - E) ^ 2 := lt_of_lt_of_le (by positivity) h1
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, div_pow, div_mul_div_comm, div_le_div_iff₀ h2 (by positivity)]
    nlinarith [mul_nonneg (mul_nonneg (sq_nonneg T) ha.le) (sub_nonneg.2 h1)]

/-- **Solutions at the energy `E`** split at the scale `a`. -/
lemma fn_split {a E T : ℝ} (ha : 0 ≤ a) {Y G : Matrix n n ℂ} (h : (H - (E : ℂ) • (1 : Matrix n n ℂ)) * Y = (T : ℂ) • G) :
    Y = fn hH (lo a E) * Y + fn hH (ta a E T) * G := by
  have h1 : fn hH (fun x => ta a E 1 x * ((x : ℂ) - E)) = 1 - fn hH (lo a E) := by
    rw [eq_sub_iff_add_eq, fn_add, ← fn_one hH]
    congr 1; funext x
    simp only [ta, lo]
    split_ifs with hx
    · simp
    · have : ((x : ℂ) - E) ≠ 0 := by
        intro h0
        have : x - E = 0 := by exact_mod_cast h0
        exact hx (by rw [this, abs_zero]; exact ha)
      push_cast; field_simp; ring
  have h2 : fn hH (ta a E T) = (T : ℂ) • fn hH (ta a E 1) := by
    rw [← fn_smul]; congr 1; funext x
    simp only [ta]; split_ifs
    · simp
    · push_cast; ring
  rw [h2, Matrix.smul_mul, ← Matrix.mul_smul, ← h, ← fn_shift hH, ← mul_assoc, fn_mul, h1]; noncomm_ring

/-- The resolvent at height `T`, times `T`. -/
def Rm (E T : ℝ) : Matrix n n ℂ := fn hH fun x => (T : ℂ) * ((x : ℂ) - (E + T * Complex.I))⁻¹

lemma den_ne {T : ℝ} (hT : 0 < T) (E x : ℝ) : (x : ℂ) - (E + T * Complex.I) ≠ 0 := fun h => by
  have := congrArg Complex.im h
  simp at this; exact hT.ne' this

lemma Rm_left {T : ℝ} (hT : 0 < T) (E : ℝ) : (H - ((E : ℂ) + T * Complex.I) • (1 : Matrix n n ℂ)) * Rm hH E T = (T : ℂ) • 1 := by
  rw [← fn_shift hH, Rm, fn_mul, ← fn_one hH, ← fn_smul]
  congr 1; funext x
  have := den_ne hT E x
  field_simp

lemma Rm_right {T : ℝ} (hT : 0 < T) (E : ℝ) : Rm hH E T * (H - ((E : ℂ) + T * Complex.I) • (1 : Matrix n n ℂ)) = (T : ℂ) • 1 := by
  rw [← fn_shift hH, Rm, fn_mul, ← fn_one hH, ← fn_smul]
  congr 1; funext x
  have := den_ne hT E x
  field_simp

lemma Rm_norm (T E x : ℝ) : ‖(T : ℂ) * ((x : ℂ) - (E + T * Complex.I))⁻¹‖ ^ 2 = T * (T / ((x - E) ^ 2 + T ^ 2)) := by
  have h : ‖(x : ℂ) - (E + T * Complex.I)‖ ^ 2 = (x - E) ^ 2 + T ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp; ring
  rw [norm_mul, norm_inv, mul_pow, inv_pow, h, Complex.norm_real, Real.norm_eq_abs, sq_abs]; ring

/-- Rows of the resolvent on a set. -/
lemma Rm_hs_left (T E : ℝ) (S : Finset n) : hsNormSq (projMat S * Rm hH E T) = T * ∑ x ∈ S, rho hH T E x := by
  rw [Rm, hs_proj_fn, mul_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [rho, mul_sum]
  exact sum_congr rfl fun k _ => by rw [Rm_norm]; ring

/-- Columns of the resolvent on a set. -/
lemma Rm_hs_right (T E : ℝ) (S : Finset n) : hsNormSq (Rm hH E T * projMat S) = T * ∑ x ∈ S, rho hH T E x := by
  rw [← hsNormSq_conjTranspose, conjTranspose_mul, projMat_conjTranspose, Rm, fn_adj, hs_proj_fn, mul_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [rho, mul_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [norm_star, Rm_norm]; ring

end

end Anderson3D.Damp
