import AndersonTools.Traces
import Mathlib.Analysis.Matrix.Order
import Mathlib.Data.Complex.BigOperators
import Mathlib.Algebra.Order.Chebyshev

/-!
# The logarithmic size `log det (1 + Zᴴ Z)` of a matrix

`gd Z = log det (1 + Zᴴ Z)` counts large singular directions with a logarithmic weight. It is monotone, additive up to
constants, and comparable with the Hilbert-Schmidt norm for contractions. The main point is `gd_lowRank`: a part of rank
`h` costs only `h` times a logarithm.
-/

set_option linter.unusedSectionVars false

namespace Anderson3D.Msd

open Finset Matrix AndersonTools.Traces
open scoped BigOperators ComplexOrder

noncomputable section

variable {m n k : Type*} [Fintype m] [Fintype n] [Fintype k] [DecidableEq m] [DecidableEq n] [DecidableEq k]

/-- `log det (1 + A)`. -/
def ldet (A : Matrix n n ℂ) : ℝ := Real.log (1 + A).det.re

/-- Logarithmic size. -/
def gd (Z : Matrix m n ℂ) : ℝ := ldet (Zᴴ * Z)

lemma one_add_posDef {A : Matrix n n ℂ} (hA : A.PosSemidef) : (1 + A).PosDef := PosDef.one.add_posSemidef hA

lemma det_re {A : Matrix n n ℂ} (hA : A.PosSemidef) : (1 + A).det = ((1 + A).det.re : ℂ) := by
  have h := (Complex.lt_def.1 (one_add_posDef hA).det_pos).2
  apply Complex.ext <;> simp at h ⊢
  exact h.symm

lemma det_re_pos {A : Matrix n n ℂ} (hA : A.PosSemidef) : 0 < (1 + A).det.re := by
  have h := (Complex.lt_def.1 (one_add_posDef hA).det_pos).1
  simpa using h

lemma ldet_eig {A : Matrix n n ℂ} (hA : A.PosSemidef) : ldet A = ∑ i, Real.log (1 + hA.isHermitian.eigenvalues i) := by
  set U : Matrix n n ℂ := (hA.isHermitian.eigenvectorUnitary : Matrix n n ℂ) with hU
  have hUU : U * star U = 1 := Unitary.coe_mul_star_self hA.isHermitian.eigenvectorUnitary
  have hUU' : star U * U = 1 := Unitary.coe_star_mul_self hA.isHermitian.eigenvectorUnitary
  have hs : A = U * diagonal (RCLike.ofReal ∘ hA.isHermitian.eigenvalues) * star U := by
    conv_lhs => rw [hA.isHermitian.spectral_theorem, Unitary.conjStarAlgAut_apply]
  have h1 : 1 + A = U * (diagonal fun i => ((1 + hA.isHermitian.eigenvalues i : ℝ) : ℂ)) * star U := by
    have e : (diagonal fun i => ((1 + hA.isHermitian.eigenvalues i : ℝ) : ℂ)) =
        1 + diagonal (RCLike.ofReal ∘ hA.isHermitian.eigenvalues) := by
      rw [← diagonal_one, diagonal_add]; congr 1; funext i; simp
    rw [e, mul_add, add_mul, mul_one, hUU, ← hs]
  have h2 : (1 + A).det = ((∏ i, (1 + hA.isHermitian.eigenvalues i) : ℝ) : ℂ) := by
    rw [h1, det_mul_right_comm, hUU, one_mul, det_diagonal, Complex.ofReal_prod]
  rw [ldet, h2, Complex.ofReal_re, Real.log_prod]
  intro i _
  have := hA.eigenvalues_nonneg i
  positivity

lemma ldet_nonneg {A : Matrix n n ℂ} (hA : A.PosSemidef) : 0 ≤ ldet A := by
  rw [ldet_eig hA]
  exact sum_nonneg fun i _ => Real.log_nonneg (by linarith [hA.eigenvalues_nonneg i])

lemma ldet_le_trace {A : Matrix n n ℂ} (hA : A.PosSemidef) : ldet A ≤ A.trace.re := by
  rw [ldet_eig hA, hA.isHermitian.trace_eq_sum_eigenvalues, Complex.re_sum]
  refine sum_le_sum fun i _ => ?_
  have h := hA.eigenvalues_nonneg i
  have := Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + hA.isHermitian.eigenvalues i)
  simpa using this

/-- Adding a Gram matrix. -/
lemma ldet_add_gram {A : Matrix n n ℂ} (hA : A.PosSemidef) (M : Matrix m n ℂ) :
    (M * (1 + A)⁻¹ * Mᴴ).PosSemidef ∧ ldet (A + Mᴴ * M) = ldet A + ldet (M * (1 + A)⁻¹ * Mᴴ) := by
  have hS := one_add_posDef hA
  have hP : (M * (1 + A)⁻¹ * Mᴴ).PosSemidef := hS.inv.posSemidef.mul_mul_conjTranspose_same M
  refine ⟨hP, ?_⟩
  have hu : IsUnit (1 + A).det := (isUnit_iff_isUnit_det _).1 hS.isUnit
  have e : (1 + (A + Mᴴ * M)).det = (1 + A).det * (1 + M * (1 + A)⁻¹ * Mᴴ).det := by
    have e1 : 1 + (A + Mᴴ * M) = (1 + A) * (1 + ((1 + A)⁻¹ * Mᴴ) * M) := by
      rw [Matrix.mul_add, Matrix.mul_one, ← Matrix.mul_assoc, ← Matrix.mul_assoc, mul_nonsing_inv _ hu, Matrix.one_mul,
        add_assoc]
    rw [e1, det_mul, det_one_add_mul_comm, ← Matrix.mul_assoc]
  have h1 := det_re_pos hA
  have h2 := det_re_pos hP
  rw [ldet, e, det_re hA, det_re hP, ← Complex.ofReal_mul, Complex.ofReal_re, Real.log_mul h1.ne' h2.ne']
  simp only [ldet]

lemma exists_gram {A : Matrix n n ℂ} (hA : A.PosSemidef) : ∃ M : Matrix n n ℂ, A = Mᴴ * M := by
  open scoped MatrixOrder in
  exact CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hA.nonneg

lemma ldet_mono {A B : Matrix n n ℂ} (hA : A.PosSemidef) (hAB : (B - A).PosSemidef) : ldet A ≤ ldet B := by
  obtain ⟨M, hM⟩ := exists_gram hAB
  obtain ⟨h1, h2⟩ := ldet_add_gram hA M
  rw [← hM, add_sub_cancel] at h2
  linarith [ldet_nonneg h1]

lemma ldet_gram_comm (M : Matrix m n ℂ) : ldet (M * Mᴴ) = ldet (Mᴴ * M) := by
  rw [ldet, ldet, det_one_add_mul_comm]

lemma ldet_add_le {A B : Matrix n n ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef) : ldet (A + B) ≤ ldet A + ldet B := by
  obtain ⟨M, rfl⟩ := exists_gram hB
  obtain ⟨h1, h2⟩ := ldet_add_gram hA M
  rw [h2, ← ldet_gram_comm]
  refine add_le_add_right (ldet_mono h1 ?_) _
  have hS := one_add_posDef hA
  have hu : IsUnit (1 + A).det := (isUnit_iff_isUnit_det _).1 hS.isUnit
  have hAA : (A + Aᴴ * A).PosSemidef := hA.add (posSemidef_conjTranspose_mul_self A)
  have hi : (1 + A)⁻¹ᴴ = (1 + A)⁻¹ := hS.inv.isHermitian
  have e : 1 - (1 + A)⁻¹ = (1 + A)⁻¹ * (A + Aᴴ * A) * (1 + A)⁻¹ᴴ := by
    have e1 : A + Aᴴ * A = (1 + A) * ((1 + A) - 1) := by rw [hA.isHermitian.eq]; noncomm_ring
    rw [hi, e1, ← mul_assoc, nonsing_inv_mul _ hu, one_mul, sub_mul, mul_nonsing_inv _ hu, one_mul]
  have h3 := (hAA.mul_mul_conjTranspose_same (1 + A)⁻¹).mul_mul_conjTranspose_same M
  rw [← e, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one] at h3
  exact h3

lemma ldet_zero : ldet (0 : Matrix n n ℂ) = 0 := by simp [ldet]

lemma ldet_sum_le {ι : Type*} (s : Finset ι) (A : ι → Matrix n n ℂ) (hA : ∀ i, (A i).PosSemidef) :
    (∑ i ∈ s, A i).PosSemidef ∧ ldet (∑ i ∈ s, A i) ≤ ∑ i ∈ s, ldet (A i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [ldet_zero, PosSemidef.zero]
  | insert i s hi ih =>
    rw [sum_insert hi, sum_insert hi]
    exact ⟨(hA i).add ih.1, (ldet_add_le (hA i) ih.1).trans (add_le_add_right ih.2 _)⟩

omit [DecidableEq n] in
/-- Positivity from quadratic forms of Gram matrices. -/
lemma psd_of_quad {M : Matrix n n ℂ} (hM : M.IsHermitian) (h : ∀ v, 0 ≤ (cInner v (M *ᵥ v)).re) : M.PosSemidef := by
  refine PosSemidef.of_dotProduct_mulVec_nonneg hM fun v => ?_
  have e : star v ⬝ᵥ M *ᵥ v = cInner v (M *ᵥ v) := rfl
  have hc : star (cInner v (M *ᵥ v)) = cInner v (M *ᵥ v) := by
    rw [cInner_conj_symm, cInner_mulVec_left, hM.eq]
  rw [e, Complex.le_def]
  refine ⟨h v, ?_⟩
  have := congrArg Complex.im hc
  simp only [Complex.star_def, Complex.conj_im, Complex.zero_im] at this ⊢
  linarith

omit [DecidableEq m] [DecidableEq n] in
lemma quad_gram (A : Matrix m n ℂ) (v : n → ℂ) : (cInner v ((Aᴴ * A) *ᵥ v)).re = vecNormSq (A *ᵥ v) := by
  rw [← Matrix.mulVec_mulVec, ← cInner_mulVec_left, cInner_self_re]

/-- Comparison with a sum, from quadratic forms. -/
lemma gd_le_sum {ι : Type*} (s : Finset ι) (Z : Matrix m n ℂ) (A : ι → Matrix k n ℂ)
    (h : ∀ v, vecNormSq (Z *ᵥ v) ≤ ∑ i ∈ s, vecNormSq (A i *ᵥ v)) : gd Z ≤ ∑ i ∈ s, gd (A i) := by
  obtain ⟨h1, h2⟩ := ldet_sum_le s (fun i => (A i)ᴴ * A i) fun i => posSemidef_conjTranspose_mul_self _
  refine le_trans (ldet_mono (posSemidef_conjTranspose_mul_self _) (psd_of_quad ?_ fun v => ?_)) h2
  · exact h1.isHermitian.sub (isHermitian_conjTranspose_mul_self Z)
  · rw [Matrix.sub_mulVec, cInner_sub_right, Complex.sub_re, quad_gram, sum_mulVec, cInner_sum_right, Complex.re_sum]
    simp only [quad_gram]
    linarith [h v]

lemma gd_nonneg (Z : Matrix m n ℂ) : 0 ≤ gd Z := ldet_nonneg (posSemidef_conjTranspose_mul_self _)

lemma gd_mono {Z : Matrix m n ℂ} {A : Matrix k n ℂ} (h : ∀ v, vecNormSq (Z *ᵥ v) ≤ vecNormSq (A *ᵥ v)) : gd Z ≤ gd A := by
  have := gd_le_sum (univ : Finset (Fin 1)) Z (fun _ => A) (by simpa using h)
  simpa using this

lemma gd_conj (Z : Matrix m n ℂ) : gd Zᴴ = gd Z := by
  rw [gd, conjTranspose_conjTranspose, ldet_gram_comm, gd]

lemma gd_le_hs (Z : Matrix m n ℂ) : gd Z ≤ hsNormSq Z := by
  rw [hsNormSq_eq_trace_conjTranspose_mul]
  exact ldet_le_trace (posSemidef_conjTranspose_mul_self _)

lemma hs_le_gd {Z : Matrix m n ℂ} (hZ : OpNormLe Z 1) : hsNormSq Z ≤ 2 * gd Z := by
  have hP := posSemidef_conjTranspose_mul_self Z
  rw [hsNormSq_eq_trace_conjTranspose_mul, gd, ldet_eig hP, hP.isHermitian.trace_eq_sum_eigenvalues, Complex.re_sum,
    mul_sum]
  refine sum_le_sum fun i _ => ?_
  have h0 := hP.eigenvalues_nonneg i
  have h1 : hP.isHermitian.eigenvalues i ≤ 1 := by
    rw [← vecNormSq_mulVec_eigenvectorBasis_gram Z i]
    have := (opNormLe_iff_sq Z zero_le_one).1 hZ ⇑(hP.isHermitian.eigenvectorBasis i)
    rwa [vecNormSq_eigenvectorBasis, one_pow, one_mul] at this
  have h2 := Real.one_sub_inv_le_log_of_pos (by linarith : 0 < 1 + hP.isHermitian.eigenvalues i)
  have h3 : hP.isHermitian.eigenvalues i / 2 ≤ 1 - (1 + hP.isHermitian.eigenvalues i)⁻¹ := by
    rw [← one_div, one_sub_div (by positivity), div_le_div_iff₀ (by norm_num) (by positivity)]
    nlinarith
  have e : ((hP.isHermitian.eigenvalues i : ℂ)).re = hP.isHermitian.eigenvalues i := Complex.ofReal_re _
  change ((hP.isHermitian.eigenvalues i : ℂ)).re ≤ _
  rw [e]; linarith

omit [DecidableEq m] [DecidableEq n] [DecidableEq k] in
lemma smul_mul_vec_sq (c : ℝ) (Z : Matrix m n ℂ) (v : n → ℂ) :
    vecNormSq (((c : ℂ) • Z) *ᵥ v) = c ^ 2 * vecNormSq (Z *ᵥ v) := by
  rw [Matrix.smul_mulVec, vecNormSq_smul, Complex.norm_real, Real.norm_eq_abs, sq_abs]

lemma gd_smul_mono (Z : Matrix m n ℂ) {c d : ℝ} (hc : 0 ≤ c) (hcd : c ≤ d) : gd ((c : ℂ) • Z) ≤ gd ((d : ℂ) • Z) := by
  refine gd_mono fun v => ?_
  rw [smul_mul_vec_sq, smul_mul_vec_sq]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hc hcd 2) (vecNormSq_nonneg _)

lemma gd_mul_left {U : Matrix k m ℂ} {c : ℝ} (hU : OpNormLe U c) (Z : Matrix m n ℂ) : gd (U * Z) ≤ gd ((c : ℂ) • Z) := by
  refine gd_mono fun v => ?_
  rw [smul_mul_vec_sq, ← Matrix.mulVec_mulVec]
  exact (opNormLe_iff_sq U hU.1).1 hU _

lemma gd_mul_right {W : Matrix n k ℂ} {c : ℝ} (hW : OpNormLe W c) (Z : Matrix m n ℂ) :
    gd (Z * W) ≤ gd ((c : ℂ) • Z) := by
  rw [← gd_conj (Z * W), ← gd_conj ((c : ℂ) • Z), conjTranspose_mul, conjTranspose_smul]
  have e : star (c : ℂ) = (c : ℂ) := Complex.conj_ofReal c
  rw [e]
  exact gd_mul_left (opNormLe_conjTranspose hW) _

/-- Both sides, with a scalar in front. -/
lemma gd_sandwich {l : Type*} [Fintype l] [DecidableEq l] {U : Matrix k m ℂ} {W : Matrix n l ℂ} {b c : ℝ} (s : ℝ)
    (hU : OpNormLe U b) (hW : OpNormLe W c) (Z : Matrix m n ℂ) :
    gd ((s : ℂ) • (U * Z * W)) ≤ gd (((s * (b * c) : ℝ) : ℂ) • Z) := by
  have e1 : (s : ℂ) • (U * Z * W) = U * ((s : ℂ) • Z) * W := by rw [Matrix.mul_smul, Matrix.smul_mul]
  rw [e1]
  refine (gd_mul_right hW _).trans ?_
  rw [← Matrix.mul_smul]
  refine (gd_mul_left hU _).trans (le_of_eq ?_)
  rw [smul_smul, smul_smul]; congr 2; push_cast; ring

omit [DecidableEq m] [DecidableEq n] in
lemma vecNormSq_sum_le {ι : Type*} (s : Finset ι) (f : ι → m → ℂ) :
    vecNormSq (∑ i ∈ s, f i) ≤ s.card * ∑ i ∈ s, vecNormSq (f i) := by
  unfold vecNormSq
  rw [sum_comm, mul_sum]
  refine sum_le_sum fun a _ => ?_
  rw [Finset.sum_apply]
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_
  exact sq_sum_le_card_mul_sum_sq (s := s) (f := fun i => ‖f i a‖)

/-- Sum of `h` matrices. -/
lemma gd_sum {ι : Type*} (s : Finset ι) (A : ι → Matrix m n ℂ) :
    gd (∑ i ∈ s, A i) ≤ ∑ i ∈ s, gd (((Real.sqrt s.card : ℝ) : ℂ) • A i) := by
  refine gd_le_sum s _ _ fun v => ?_
  rw [sum_mulVec]
  refine (vecNormSq_sum_le s _).trans (le_of_eq ?_)
  rw [mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [smul_mul_vec_sq, Real.sq_sqrt (Nat.cast_nonneg _)]

/-! ### Low rank -/

/-- Orthogonal projection onto the row space. -/
lemma exists_proj (A : Matrix m n ℂ) : ∃ Q : Matrix n n ℂ, Qᴴ = Q ∧ Q * Q = Q ∧ A * Q = A ∧ Q.trace = A.rank := by
  have hH := isHermitian_conjTranspose_mul_self A
  set U : Matrix n n ℂ := (hH.eigenvectorUnitary : Matrix n n ℂ) with hU
  have hUU : U * star U = 1 := Unitary.coe_mul_star_self hH.eigenvectorUnitary
  have hUU' : star U * U = 1 := Unitary.coe_star_mul_self hH.eigenvectorUnitary
  have hs : Aᴴ * A = U * diagonal (RCLike.ofReal ∘ hH.eigenvalues) * star U := by
    conv_lhs => rw [hH.spectral_theorem, Unitary.conjStarAlgAut_apply]
  set d : n → ℂ := fun i => if hH.eigenvalues i ≠ 0 then 1 else 0 with hd
  have hdd : ∀ i, d i * d i = d i := fun i => by simp only [hd]; split_ifs <;> simp
  have hds : star (diagonal d) = diagonal d := by
    rw [star_eq_conjTranspose, diagonal_conjTranspose]; congr 1; funext i
    simp only [hd, Pi.star_apply]; split_ifs <;> simp
  have hQh : (U * diagonal d * star U)ᴴ = U * diagonal d * star U := by
    rw [← star_eq_conjTranspose, star_mul, star_mul, star_star, hds, mul_assoc]
  refine ⟨U * diagonal d * star U, hQh, ?_, ?_, ?_⟩
  · calc _ = U * diagonal d * (star U * U) * diagonal d * star U := by simp only [mul_assoc]
      _ = _ := by
        rw [hUU', mul_one, mul_assoc U, diagonal_mul_diagonal]; congr 3; funext i; exact hdd i
  · have h0 : A * (1 - U * diagonal d * star U) = 0 := by
      rw [← conjTranspose_mul_self_eq_zero, conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Aᴴ, hs]
      have e : U * diagonal (RCLike.ofReal ∘ hH.eigenvalues) * star U * (1 - U * diagonal d * star U) = 0 := by
        calc _ = U * diagonal (RCLike.ofReal ∘ hH.eigenvalues) * star U -
              U * diagonal (RCLike.ofReal ∘ hH.eigenvalues) * (star U * U) * diagonal d * star U := by
              rw [mul_sub, mul_one]; simp only [mul_assoc]
          _ = 0 := by
              rw [hUU', mul_one, mul_assoc U _ (diagonal d), diagonal_mul_diagonal, sub_eq_zero]
              congr 3; funext i
              simp only [hd, Function.comp_apply]; split_ifs with hc
              · simp
              · push Not at hc; simp [hc]
      rw [e, Matrix.mul_zero]
    rw [Matrix.mul_sub, Matrix.mul_one, sub_eq_zero] at h0
    exact h0.symm
  · rw [Matrix.trace_mul_cycle, hUU', one_mul, trace_diagonal, ← rank_conjTranspose_mul_self, hH.rank_eq_card_non_zero_eigs,
      Fintype.card_subtype]
    simp only [hd]
    rw [sum_boole]

/-- **A part of rank `h` costs `h` logarithms.** -/
theorem gd_lowRank {Z A B : Matrix m n ℂ} (hZ : Z = A + B) {c : ℝ} (hZc : OpNormLe Z c) :
    gd Z ≤ hsNormSq A + B.rank * Real.log (1 + c ^ 2) := by
  obtain ⟨Q, hQh, hQQ, hBQ, htr⟩ := exists_proj B
  have hQ1 : ∀ v, vecNormSq (Q *ᵥ v) + vecNormSq ((1 - Q) *ᵥ v) = vecNormSq v := by
    intro v
    rw [← quad_gram, ← quad_gram, hQh, hQQ, conjTranspose_sub, conjTranspose_one, hQh]
    have e : (1 - Q) * (1 - Q) = 1 - Q := by rw [sub_mul, one_mul, mul_sub, mul_one, hQQ, sub_self, sub_zero]
    rw [e, Matrix.sub_mulVec, Matrix.one_mulVec, cInner_sub_right, Complex.sub_re, cInner_self_re]; ring
  have hcQ : OpNormLe (1 - Q) 1 := by
    rw [opNormLe_iff_sq _ zero_le_one]; intro v
    linarith [hQ1 v, vecNormSq_nonneg (Q *ᵥ v)]
  -- split on the column side of the adjoint
  have h1 : gd Z ≤ gd (Z * (1 - Q)) + gd (Z * Q) := by
    rw [← gd_conj Z, ← gd_conj (Z * (1 - Q)), ← gd_conj (Z * Q)]
    have := gd_le_sum (univ : Finset (Fin 2)) Zᴴ ![(Z * (1 - Q))ᴴ, (Z * Q)ᴴ] fun v => by
      rw [Fin.sum_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, conjTranspose_mul, conjTranspose_sub, conjTranspose_one,
        hQh, ← Matrix.mulVec_mulVec]
      linarith [hQ1 (Zᴴ *ᵥ v)]
    rw [Fin.sum_univ_two] at this
    simpa using this
  have e1 : Z * (1 - Q) = A * (1 - Q) := by rw [hZ, Matrix.add_mul, Matrix.mul_sub B, Matrix.mul_one, hBQ, sub_self, add_zero]
  have h2 : gd (Z * (1 - Q)) ≤ hsNormSq A := by
    rw [e1]
    refine (gd_le_hs _).trans ((hsNormSq_mul_le_hsNormSq_mul_opNormSq hcQ).trans ?_)
    rw [one_pow, mul_one]
  have h3 : gd (Z * Q) ≤ B.rank * Real.log (1 + c ^ 2) := by
    refine (gd_mul_left hZc Q).trans ?_
    have e2 : ((c : ℂ) • Q)ᴴ * ((c : ℂ) • Q) = ((c ^ 2 : ℝ) : ℂ) • Q := by
      have e : star (c : ℂ) = (c : ℂ) := Complex.conj_ofReal c
      rw [conjTranspose_smul, e, hQh, smul_mul_smul_comm, hQQ]; congr 1; push_cast; ring
    have hP : (((c ^ 2 : ℝ) : ℂ) • Q).PosSemidef := e2 ▸ posSemidef_conjTranspose_mul_self _
    rw [gd, e2, ldet_eig hP]
    -- eigenvalues of a multiple of a projection
    have hc2 : 0 ≤ c ^ 2 := sq_nonneg c
    have key : ∀ i, Real.log (1 + hP.isHermitian.eigenvalues i) * c ^ 2 ≤
        hP.isHermitian.eigenvalues i * Real.log (1 + c ^ 2) := by
      intro i
      have h0 := mulVec_eigenvectorBasis_csmul hP.isHermitian i
      set e := ⇑(hP.isHermitian.eigenvectorBasis i)
      set lam := hP.isHermitian.eigenvalues i
      have hq : (((c ^ 2 : ℝ) : ℂ) • Q) * (((c ^ 2 : ℝ) : ℂ) • Q) = ((c ^ 2 : ℝ) : ℂ) • (((c ^ 2 : ℝ) : ℂ) • Q) := by
        rw [smul_mul_smul_comm, hQQ, smul_smul]
      have h4 := congrArg (fun M => (cInner e (M *ᵥ e)).re) hq
      simp only [← Matrix.mulVec_mulVec, h0, Matrix.mulVec_smul, Matrix.smul_mulVec ((c ^ 2 : ℝ) : ℂ) (((c ^ 2 : ℝ) : ℂ) • Q),
        cInner_smul_right, cInner_self] at h4
      have hn : vecNormSq e = 1 := vecNormSq_eigenvectorBasis hP.isHermitian i
      rw [hn] at h4
      norm_cast at h4
      simp only [mul_one] at h4
      have h5 : lam * (lam - c ^ 2) = 0 := by linarith
      rcases mul_eq_zero.1 h5 with h6 | h6
      · rw [h6]; simp
      · have : lam = c ^ 2 := by linarith
        rw [this, mul_comm]
    have htr' : ∑ i, hP.isHermitian.eigenvalues i = c ^ 2 * B.rank := by
      have := congrArg Complex.re hP.isHermitian.trace_eq_sum_eigenvalues
      rw [trace_smul, htr, Complex.re_sum] at this
      rw [smul_eq_mul, Complex.re_ofReal_mul, Complex.natCast_re] at this
      exact this.symm
    rcases hc2.eq_or_lt with h0 | h0
    · have hz : ∀ i, hP.isHermitian.eigenvalues i = 0 := by
        have : ∑ i, hP.isHermitian.eigenvalues i = 0 := by rw [htr', ← h0, zero_mul]
        intro i; exact (sum_eq_zero_iff_of_nonneg fun i _ => hP.eigenvalues_nonneg i).1 this i (mem_univ i)
      rw [sum_eq_zero fun i _ => by rw [hz i, add_zero, Real.log_one]]
      exact mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by linarith))
    · have h7 := sum_le_sum fun i (_ : i ∈ (univ : Finset n)) => key i
      rw [← sum_mul, ← sum_mul, htr'] at h7
      nlinarith
  linarith

/-- Cauchy-Schwarz inequality for determinants. -/
theorem det_cs (A B : Matrix m n ℂ) :
    2 * Real.log ‖(1 + Aᴴ * B).det‖ ≤ gd A + gd B := by
  have hA := posSemidef_conjTranspose_mul_self A
  have hB := posSemidef_conjTranspose_mul_self B
  have hS := one_add_posDef hA
  have hu : IsUnit (1 + Aᴴ * A).det := (isUnit_iff_isUnit_det _).1 hS.isUnit
  set S := 1 + Aᴴ * A with hSd
  set T := 1 + Aᴴ * B with hT
  -- `Tᴴ S⁻¹ T ≤ 1 + Bᴴ B`
  have hi : S⁻¹ᴴ = S⁻¹ := hS.inv.isHermitian
  obtain ⟨X, hX⟩ : ∃ X, X = S⁻¹ * T := ⟨_, rfl⟩
  have hSX : S * X = T := by rw [hX, ← mul_assoc, mul_nonsing_inv _ hu, one_mul]
  have hSh : Sᴴ = S := hS.isHermitian
  have key : (1 + Bᴴ * B) - Xᴴ * S * X = (1 - X)ᴴ * (1 - X) + (B - A * X)ᴴ * (B - A * X) := by
    have e1 : Xᴴ * T = Xᴴ * S * X := by rw [mul_assoc, hSX]
    have e2 : Tᴴ * X = Xᴴ * S * X := by rw [← hSX, conjTranspose_mul, hSh]
    have e3 : (1 - X)ᴴ * (1 - X) + (B - A * X)ᴴ * (B - A * X) =
        (1 + Bᴴ * B) - Xᴴ * T - Tᴴ * X + Xᴴ * S * X := by
      simp only [hT, hSd, conjTranspose_sub, conjTranspose_add, conjTranspose_mul, conjTranspose_one,
        conjTranspose_conjTranspose]
      simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one,
        Matrix.mul_assoc]
      abel
    rw [e3, e1, e2]; abel
  have hpsd : ((1 + Bᴴ * B) - Xᴴ * S * X).PosSemidef := by
    rw [key]; exact (posSemidef_conjTranspose_mul_self _).add (posSemidef_conjTranspose_mul_self _)
  by_cases hdT : T.det = 0
  · rw [hdT, norm_zero, Real.log_zero, mul_zero]; exact add_nonneg (gd_nonneg A) (gd_nonneg B)
  have hXS : (Xᴴ * S * X).PosDef := by
    refine hS.conjTranspose_mul_mul_same (mulVec_injective_of_isUnit ?_)
    rw [isUnit_iff_isUnit_det, hX, det_mul]
    exact (isUnit_nonsing_inv_det _ hu).mul (isUnit_iff_ne_zero.2 hdT)
  have hdet : (Xᴴ * S * X).det * S.det = star T.det * T.det := by
    have : Xᴴ * S * X = Tᴴ * X := by rw [← hSX, conjTranspose_mul, hSh]
    rw [this, det_mul, det_conjTranspose, hX, det_mul, det_nonsing_inv]
    calc _ = star T.det * T.det * (Ring.inverse S.det * S.det) := by ring
      _ = _ := by rw [Ring.inverse_mul_cancel _ hu, mul_one]
  -- monotonicity of the determinant
  have hmono : (Xᴴ * S * X).det.re ≤ (1 + Bᴴ * B).det.re := by
    obtain ⟨M, hM⟩ := exists_gram hpsd
    have hu' : IsUnit (Xᴴ * S * X).det := (isUnit_iff_isUnit_det _).1 hXS.isUnit
    have hP : (M * (Xᴴ * S * X)⁻¹ * Mᴴ).PosSemidef := hXS.inv.posSemidef.mul_mul_conjTranspose_same M
    have e : (1 + Bᴴ * B).det = (Xᴴ * S * X).det * (1 + M * (Xᴴ * S * X)⁻¹ * Mᴴ).det := by
      have e1 : 1 + Bᴴ * B = (Xᴴ * S * X) * (1 + ((Xᴴ * S * X)⁻¹ * Mᴴ) * M) := by
        rw [mul_add, mul_one, ← mul_assoc, ← mul_assoc, mul_nonsing_inv _ hu', one_mul, ← hM]; abel
      rw [e1, det_mul, det_one_add_mul_comm, ← Matrix.mul_assoc]
    have h1 := Complex.lt_def.1 hXS.det_pos
    have h2 := Real.exp_le_exp.2 (ldet_nonneg hP)
    rw [ldet, Real.exp_log (det_re_pos hP), Real.exp_zero] at h2
    rw [e, Complex.mul_re, ← h1.2]
    have h3 : 0 < (Xᴴ * S * X).det.re := h1.1
    simp only [Complex.zero_im, zero_mul, sub_zero]
    nlinarith
  have hSr := det_re hA
  have hn : (Xᴴ * S * X).det.re * S.det.re = ‖T.det‖ ^ 2 := by
    have h := congrArg Complex.re hdet
    rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re, hSr, Complex.re_mul_ofReal] at h
    exact h
  have hSp : 0 < S.det.re := det_re_pos hA
  have hBp := det_re_pos hB
  have hTp : 0 < ‖T.det‖ := norm_pos_iff.2 hdT
  have : 2 * Real.log ‖T.det‖ = Real.log (‖T.det‖ ^ 2) := by rw [Real.log_pow]; norm_num
  rw [this, gd, gd, ldet, ldet, ← Real.log_mul hSp.ne' hBp.ne']
  refine Real.log_le_log (by positivity) ?_
  rw [← hn, mul_comm]
  exact mul_le_mul_of_nonneg_left hmono hSp.le

lemma det_cs_self (A : Matrix m n ℂ) : 2 * Real.log ‖(1 + Aᴴ * A).det‖ = 2 * gd A := by
  have hA := posSemidef_conjTranspose_mul_self A
  rw [det_re hA, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (det_re_pos hA)]; rfl

end

end Anderson3D.Msd
