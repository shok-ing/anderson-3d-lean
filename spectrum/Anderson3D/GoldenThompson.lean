import Anderson3D.Defs
import AndersonTools.Freedman
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.MeasurableSpace
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Anderson3D Core Analytic Tools: Unconditional Golden–Thompson, Matrix Freedman & van der Corput

This module provides proofs of the core analytic tools
of the proof (compare Lemma 2.1 of the spectral paper):

* **Section 1**: Matrix exponential `matExp`, Hermitian spectral decomposition of `matExp`,
  Rayleigh-quotient largest eigenvalue `matMaxEig`, Lie–Trotter product formula, unconditional
  Golden–Thompson trace inequality `Re Tr(exp(A + B)) ≤ Re Tr(exp(A) * exp(B))` (via Gram–Schmidt
  unitary upper-triangularization of `X Y`, Cauchy–Schwarz, and Jensen convexity), and
  `goldenThompsonInstance : AndersonTools.Freedman.GoldenThompsonHyp D` (for `0 < D`).
* **Section 2**: Sharp scalar/operator exponential bound `e^{θ X} ≼ I + θ X + (e - 2) θ² X²`
  for `‖X‖ ≤ b`, `0 ≤ θ ≤ 1 / b`, and unconditional Matrix Freedman tail inequality
  `matrix_freedman_unconditional`.
* **Section 3**: 1D van der Corput oscillatory integral bounds (1st, 2nd, and 3rd derivative).
* **Section 4**: 1D lattice Bessel integral `bessel1D`, uniform `O((1+s)^{-1/3})` and zero-mode
  `O((1+s)^{-1/2})` decay, small-time `O((1+|m|)^{-3})` tail via 3 periodic integrations by parts,
  conjugation/parity symmetries, and the 3D Fourier product identity.
-/

namespace Anderson3D.Tools

noncomputable section

open scoped BigOperators ENNReal NNReal Matrix ComplexOrder InnerProductSpace
open scoped Matrix.Norms.L2Operator
open Filter MeasureTheory Set Topology
open AndersonTools.Freedman

section
open scoped Nat

/-!
## Section 1: Matrix Exponential, Spectral Calculus & Unconditional Golden–Thompson
-/

/-- Matrix exponential `exp(A)` on `D × D` complex matrices. -/
def matExp {D : ℕ} (A : Matrix (Fin D) (Fin D) ℂ) : Matrix (Fin D) (Fin D) ℂ :=
  NormedSpace.exp A

/-- Largest Hermitian eigenvalue via the numerical-range supremum `sup_{‖x‖=1} Re ⟨x, A x⟩`
(and `0` when `D = 0`). Globally 1-Lipschitz on `Matrix (Fin D) (Fin D) ℂ` and agrees with
`max_i (hA.eigenvalues i)` on Hermitian matrices when `0 < D`. -/
def matMaxEig {D : ℕ} (A : Matrix (Fin D) (Fin D) ℂ) : ℝ :=
  if 0 < D then
    sSup {r : ℝ | ∃ x : EuclideanSpace ℂ (Fin D), ‖x‖ = 1 ∧
      r = (@inner ℂ _ _ x (Matrix.toEuclideanLin A x)).re}
  else 0

private lemma onb_inner_self {ι E : Type*} [Fintype ι] [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (b : OrthonormalBasis ι ℂ E) (i : ι) :
    ⟪b i, b i⟫_ℂ = 1 := by
  rw [inner_self_eq_norm_sq_to_K, b.orthonormal.1 i]
  simp

private lemma toEuclideanLin_mul {D : ℕ} (A B : Matrix (Fin D) (Fin D) ℂ)
    (x : EuclideanSpace ℂ (Fin D)) :
    Matrix.toEuclideanLin (A * B) x = Matrix.toEuclideanLin A (Matrix.toEuclideanLin B x) := by
  ext i
  simp [Matrix.toLpLin_apply, Matrix.mulVec_mulVec]

private lemma rayleigh_inner_eq {D : ℕ} (A : Matrix (Fin D) (Fin D) ℂ)
    (x y : EuclideanSpace ℂ (Fin D)) :
    ⟪x, Matrix.toEuclideanLin A y⟫_ℂ = ⟪Matrix.toEuclideanLin Aᴴ x, y⟫_ℂ := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, Matrix.toLpLin_apply, dotProduct,
    Matrix.mulVec, Matrix.conjTranspose_apply, Pi.star_apply, Finset.sum_mul, Finset.mul_sum,
    star_sum, star_mul', star_star]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

private lemma norm_toEuclideanLin_le {D : ℕ} (A : Matrix (Fin D) (Fin D) ℂ)
    (x : EuclideanSpace ℂ (Fin D)) :
    ‖Matrix.toEuclideanLin A x‖ ≤ ‖A‖ * ‖x‖ := by
  simpa [Matrix.l2_opNorm_def] using
    ((Matrix.toEuclideanLin (𝕜 := ℂ) (m := Fin D) (n := Fin D)).trans
      LinearMap.toContinuousLinearMap A).le_opNorm x

private lemma norm_one_matrix_le (D : ℕ) :
    ‖(1 : Matrix (Fin D) (Fin D) ℂ)‖ ≤ 1 := by
  by_cases hD : D = 0
  · subst hD
    have h0 : (1 : Matrix (Fin 0) (Fin 0) ℂ) = 0 := Subsingleton.elim _ _
    rw [h0, norm_zero]
    norm_num
  · rw [← Matrix.diagonal_one, Matrix.l2_opNorm_diagonal]
    rw [pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    simp

private lemma spectral_decomp {D : ℕ} {A : Matrix (Fin D) (Fin D) ℂ} (hA : A.IsHermitian) :
    A = (hA.eigenvectorUnitary : Matrix (Fin D) (Fin D) ℂ) *
      Matrix.diagonal (fun i => (hA.eigenvalues i : ℂ)) *
      (hA.eigenvectorUnitary : Matrix (Fin D) (Fin D) ℂ)ᴴ := by
  have h := hA.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at h
  simpa [Matrix.star_eq_conjTranspose, Function.comp_def] using h

private lemma rayleigh_set_bddAbove {D : ℕ} (A : Matrix (Fin D) (Fin D) ℂ) :
    BddAbove {r : ℝ | ∃ x : EuclideanSpace ℂ (Fin D), ‖x‖ = 1 ∧
      r = (⟪x, Matrix.toEuclideanLin A x⟫_ℂ).re} := by
  refine ⟨‖A‖, ?_⟩
  rintro r ⟨x, hx, rfl⟩
  calc (⟪x, Matrix.toEuclideanLin A x⟫_ℂ).re
      ≤ ‖⟪x, Matrix.toEuclideanLin A x⟫_ℂ‖ := Complex.re_le_norm _
    _ ≤ ‖x‖ * ‖Matrix.toEuclideanLin A x‖ := norm_inner_le_norm _ _
    _ ≤ ‖x‖ * (‖A‖ * ‖x‖) := mul_le_mul_of_nonneg_left (norm_toEuclideanLin_le A x) (norm_nonneg x)
    _ = ‖A‖ := by rw [hx]; ring

private lemma rayleigh_set_nonempty {D : ℕ} (hD : 0 < D) (A : Matrix (Fin D) (Fin D) ℂ) :
    {r : ℝ | ∃ x : EuclideanSpace ℂ (Fin D), ‖x‖ = 1 ∧
      r = (⟪x, Matrix.toEuclideanLin A x⟫_ℂ).re}.Nonempty := by
  let e₀ : EuclideanSpace ℂ (Fin D) := EuclideanSpace.single ⟨0, hD⟩ (1 : ℂ)
  refine ⟨(⟪e₀, Matrix.toEuclideanLin A e₀⟫_ℂ).re, e₀, ?_, rfl⟩
  simp [e₀]

/-- `matMaxEig` is globally 1-Lipschitz in the L2 operator norm. -/
theorem matMaxEig_sub_le_norm {D : ℕ} (A B : Matrix (Fin D) (Fin D) ℂ) :
    |matMaxEig A - matMaxEig B| ≤ ‖A - B‖ := by
  by_cases hD : 0 < D
  · have hone : ∀ X Y : Matrix (Fin D) (Fin D) ℂ, matMaxEig X ≤ matMaxEig Y + ‖X - Y‖ := by
      intro X Y
      simp only [matMaxEig, ite_eq_left hD]
      refine csSup_le (rayleigh_set_nonempty hD X) ?_
      rintro r ⟨x, hx, rfl⟩
      have hdiff : (⟪x, Matrix.toEuclideanLin X x⟫_ℂ).re -
          (⟪x, Matrix.toEuclideanLin Y x⟫_ℂ).re ≤ ‖X - Y‖ := by
        have hsub : (⟪x, Matrix.toEuclideanLin X x⟫_ℂ).re -
            (⟪x, Matrix.toEuclideanLin Y x⟫_ℂ).re =
            (⟪x, Matrix.toEuclideanLin (X - Y) x⟫_ℂ).re := by
          rw [map_sub, LinearMap.sub_apply, inner_sub_right, Complex.sub_re]
        rw [hsub]
        calc (⟪x, Matrix.toEuclideanLin (X - Y) x⟫_ℂ).re
            ≤ ‖⟪x, Matrix.toEuclideanLin (X - Y) x⟫_ℂ‖ := Complex.re_le_norm _
          _ ≤ ‖x‖ * ‖Matrix.toEuclideanLin (X - Y) x‖ := norm_inner_le_norm _ _
          _ ≤ ‖x‖ * (‖X - Y‖ * ‖x‖) :=
              mul_le_mul_of_nonneg_left (norm_toEuclideanLin_le (X - Y) x) (norm_nonneg x)
          _ = ‖X - Y‖ := by rw [hx]; ring
      have hleY : (⟪x, Matrix.toEuclideanLin Y x⟫_ℂ).re ≤
          sSup {r : ℝ | ∃ y : EuclideanSpace ℂ (Fin D), ‖y‖ = 1 ∧
            r = (⟪y, Matrix.toEuclideanLin Y y⟫_ℂ).re} :=
        le_csSup (rayleigh_set_bddAbove Y) ⟨x, hx, rfl⟩
      linarith
    have h1 := hone A B
    have h2 := hone B A
    rw [norm_sub_rev] at h2
    exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
  · simp [matMaxEig, ite_eq_right hD]

theorem lipschitzWith_matMaxEig (D : ℕ) : LipschitzWith 1 (matMaxEig (D := D)) := by
  refine LipschitzWith.of_dist_le_mul fun A B => ?_
  simpa [Real.dist_eq, dist_eq_norm] using matMaxEig_sub_le_norm A B

theorem continuous_matMaxEig (D : ℕ) : Continuous (matMaxEig (D := D)) :=
  (lipschitzWith_matMaxEig D).continuous

theorem measurable_matMaxEig (D : ℕ) : Measurable (matMaxEig (D := D)) :=
  (continuous_matMaxEig D).measurable

/-- Positive homogeneity of `matMaxEig` under nonnegative real scalar multiplication. -/
theorem matMaxEig_smul_real {D : ℕ} (A : Matrix (Fin D) (Fin D) ℂ) {θ : ℝ} (hθ : 0 ≤ θ) :
    matMaxEig ((θ : ℂ) • A) = θ * matMaxEig A := by
  by_cases hD : 0 < D
  · rcases eq_or_lt_of_le hθ with rfl | hθpos
    · simp only [matMaxEig, ite_eq_left hD, Complex.ofReal_zero, zero_smul, map_zero,
        LinearMap.zero_apply, inner_zero_right, Complex.zero_re, zero_mul]
      let e₀ : EuclideanSpace ℂ (Fin D) := EuclideanSpace.single ⟨0, hD⟩ (1 : ℂ)
      have he₀ : ‖e₀‖ = 1 := by simp [e₀]
      apply le_antisymm
      · refine csSup_le ⟨0, e₀, he₀, rfl⟩ ?_
        rintro r ⟨_, _, rfl⟩; exact le_rfl
      · refine le_csSup ⟨0, ?_⟩ ⟨e₀, he₀, rfl⟩
        rintro r ⟨_, _, rfl⟩; exact le_rfl
    · simp only [matMaxEig, ite_eq_left hD]
      apply le_antisymm
      · refine csSup_le (rayleigh_set_nonempty hD _) ?_
        rintro r ⟨x, hx, rfl⟩
        have hre : (⟪x, Matrix.toEuclideanLin ((θ : ℂ) • A) x⟫_ℂ).re =
            θ * (⟪x, Matrix.toEuclideanLin A x⟫_ℂ).re := by
          rw [map_smul, LinearMap.smul_apply, inner_smul_right, Complex.re_ofReal_mul]
        rw [hre]
        exact mul_le_mul_of_nonneg_left
          (le_csSup (rayleigh_set_bddAbove A) ⟨x, hx, rfl⟩) hθ
      · rw [← le_div_iff₀' hθpos]
        refine csSup_le (rayleigh_set_nonempty hD A) ?_
        rintro r ⟨x, hx, rfl⟩
        rw [le_div_iff₀' hθpos]
        have hre : θ * (⟪x, Matrix.toEuclideanLin A x⟫_ℂ).re =
            (⟪x, Matrix.toEuclideanLin ((θ : ℂ) • A) x⟫_ℂ).re := by
          rw [map_smul, LinearMap.smul_apply, inner_smul_right, Complex.re_ofReal_mul]
        rw [hre]
        exact le_csSup (rayleigh_set_bddAbove ((θ : ℂ) • A)) ⟨x, hx, rfl⟩
  · simp [matMaxEig, ite_eq_right hD]

private lemma toEuclideanLin_eigenvectorBasis {D : ℕ} {A : Matrix (Fin D) (Fin D) ℂ}
    (hA : A.IsHermitian) (j : Fin D) :
    Matrix.toEuclideanLin A (hA.eigenvectorBasis j) =
      (hA.eigenvalues j : ℂ) • hA.eigenvectorBasis j := by
  ext i
  have h := congr_fun (hA.mulVec_eigenvectorBasis j) i
  simpa [Matrix.toLpLin_apply, Complex.real_smul] using h

private lemma hermitian_rayleigh_expansion {D : ℕ} {A : Matrix (Fin D) (Fin D) ℂ}
    (hA : A.IsHermitian) (x : EuclideanSpace ℂ (Fin D)) :
    (⟪x, Matrix.toEuclideanLin A x⟫_ℂ).re =
      ∑ i : Fin D, ‖⟪hA.eigenvectorBasis i, x⟫_ℂ‖ ^ 2 * hA.eigenvalues i := by
  let b := hA.eigenvectorBasis
  have hx : ∑ i : Fin D, ⟪b i, x⟫_ℂ • b i = x := b.sum_repr' x
  have hAx : Matrix.toEuclideanLin A x =
      ∑ i : Fin D, (⟪b i, x⟫_ℂ * (hA.eigenvalues i : ℂ)) • b i := by
    calc Matrix.toEuclideanLin A x
        = Matrix.toEuclideanLin A (∑ i : Fin D, ⟪b i, x⟫_ℂ • b i) := by rw [hx]
      _ = ∑ i : Fin D, (⟪b i, x⟫_ℂ * (hA.eigenvalues i : ℂ)) • b i := by
          rw [map_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [map_smul, toEuclideanLin_eigenvectorBasis hA i, smul_smul]
  have hinner : ⟪x, Matrix.toEuclideanLin A x⟫_ℂ =
      ∑ i : Fin D, (‖⟪b i, x⟫_ℂ‖ ^ 2 : ℂ) * (hA.eigenvalues i : ℂ) := by
    calc ⟪x, Matrix.toEuclideanLin A x⟫_ℂ
        = ⟪∑ i : Fin D, ⟪b i, x⟫_ℂ • b i,
            ∑ j : Fin D, (⟪b j, x⟫_ℂ * (hA.eigenvalues j : ℂ)) • b j⟫_ℂ := by rw [hx, hAx]
      _ = ∑ i : Fin D, (‖⟪b i, x⟫_ℂ‖ ^ 2 : ℂ) * (hA.eigenvalues i : ℂ) := by
          rw [sum_inner]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [inner_sum, Finset.sum_eq_single i]
          · rw [inner_smul_left, inner_smul_right, onb_inner_self b i, mul_one, ← mul_assoc,
              RCLike.conj_mul]
            rfl
          · intro j _ hji
            rw [inner_smul_left, inner_smul_right, b.orthonormal.2 hji.symm, mul_zero, mul_zero]
          · intro hi; exact absurd (Finset.mem_univ i) hi
  rw [hinner, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have : ((‖⟪b i, x⟫_ℂ‖ ^ 2 : ℂ) * (hA.eigenvalues i : ℂ)) =
      ((‖⟪b i, x⟫_ℂ‖ ^ 2 * hA.eigenvalues i : ℝ) : ℂ) := by push_cast; rfl
  rw [this, Complex.ofReal_re]

/-- For a Hermitian matrix of dimension `D > 0`, `matMaxEig A` equals the maximum eigenvalue. -/
theorem matMaxEig_eq_sup_eigenvalues {D : ℕ} (hD : 0 < D) {A : Matrix (Fin D) (Fin D) ℂ}
    (hA : A.IsHermitian) :
    matMaxEig A = Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hD⟩⟩) hA.eigenvalues := by
  let hne : (Finset.univ : Finset (Fin D)).Nonempty := Finset.univ_nonempty_iff.mpr ⟨⟨0, hD⟩⟩
  let M : ℝ := Finset.univ.sup' hne hA.eigenvalues
  simp only [matMaxEig, ite_eq_left hD]
  apply le_antisymm
  · refine csSup_le (rayleigh_set_nonempty hD A) ?_
    rintro r ⟨x, hx, rfl⟩
    rw [hermitian_rayleigh_expansion hA x]
    have hparseval : ∑ i : Fin D, ‖⟪hA.eigenvectorBasis i, x⟫_ℂ‖ ^ 2 = 1 := by
      have h := hA.eigenvectorBasis.sum_sq_norm_inner_right x
      rw [hx, one_pow] at h
      exact h
    calc ∑ i : Fin D, ‖⟪hA.eigenvectorBasis i, x⟫_ℂ‖ ^ 2 * hA.eigenvalues i
        ≤ ∑ i : Fin D, ‖⟪hA.eigenvectorBasis i, x⟫_ℂ‖ ^ 2 * M :=
          Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
            (Finset.le_sup' hA.eigenvalues (Finset.mem_univ i)) (sq_nonneg _)
      _ = (∑ i : Fin D, ‖⟪hA.eigenvectorBasis i, x⟫_ℂ‖ ^ 2) * M := by rw [← Finset.sum_mul]
      _ = M := by rw [hparseval, one_mul]
  · obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' hne hA.eigenvalues
    rw [hi₀]
    refine le_csSup (rayleigh_set_bddAbove A)
      ⟨hA.eigenvectorBasis i₀, hA.eigenvectorBasis.orthonormal.1 i₀, ?_⟩
    rw [toEuclideanLin_eigenvectorBasis hA i₀, inner_smul_right,
      onb_inner_self hA.eigenvectorBasis i₀, mul_one, Complex.ofReal_re]

/-- For Hermitian `A` (`0 < D`), `max (matMaxEig A) (matMaxEig (-A)) = ‖A‖`. -/
theorem max_matMaxEig_neg_eq_norm {D : ℕ} (hD : 0 < D) {A : Matrix (Fin D) (Fin D) ℂ}
    (hA : A.IsHermitian) :
    max (matMaxEig A) (matMaxEig (-A)) = ‖A‖ := by
  let M : ℝ := max (matMaxEig A) (matMaxEig (-A))
  have hM_nonneg : 0 ≤ M := by
    have h1 : matMaxEig A + matMaxEig (-A) ≥ 0 := by
      let e₀ : EuclideanSpace ℂ (Fin D) := EuclideanSpace.single ⟨0, hD⟩ (1 : ℂ)
      have he₀ : ‖e₀‖ = 1 := by simp [e₀]
      have ha : (⟪e₀, Matrix.toEuclideanLin A e₀⟫_ℂ).re ≤ matMaxEig A := by
        simp only [matMaxEig, ite_eq_left hD]
        exact le_csSup (rayleigh_set_bddAbove A) ⟨e₀, he₀, rfl⟩
      have hna : (⟪e₀, Matrix.toEuclideanLin (-A) e₀⟫_ℂ).re ≤ matMaxEig (-A) := by
        simp only [matMaxEig, ite_eq_left hD]
        exact le_csSup (rayleigh_set_bddAbove (-A)) ⟨e₀, he₀, rfl⟩
      have hneg : (⟪e₀, Matrix.toEuclideanLin (-A) e₀⟫_ℂ).re =
          -(⟪e₀, Matrix.toEuclideanLin A e₀⟫_ℂ).re := by
        rw [map_neg, LinearMap.neg_apply, inner_neg_right, Complex.neg_re]
      linarith
    have := le_max_left (matMaxEig A) (matMaxEig (-A))
    have := le_max_right (matMaxEig A) (matMaxEig (-A))
    linarith
  apply le_antisymm
  · refine max_le ?_ ?_
    · have := matMaxEig_sub_le_norm A 0
      have h0 : matMaxEig (0 : Matrix (Fin D) (Fin D) ℂ) = 0 := by
        simpa using matMaxEig_smul_real (0 : Matrix (Fin D) (Fin D) ℂ) (le_refl (0 : ℝ))
      rw [h0, sub_zero, sub_zero] at this
      exact le_trans (le_abs_self _) this
    · have := matMaxEig_sub_le_norm (-A) 0
      have h0 : matMaxEig (0 : Matrix (Fin D) (Fin D) ℂ) = 0 := by
        simpa using matMaxEig_smul_real (0 : Matrix (Fin D) (Fin D) ℂ) (le_refl (0 : ℝ))
      rw [h0, sub_zero, sub_zero, norm_neg] at this
      exact le_trans (le_abs_self _) this
  · rw [Matrix.l2_opNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ hM_nonneg fun x => ?_
    have heig_le : ∀ i : Fin D, |hA.eigenvalues i| ≤ M := by
      intro i
      rw [abs_le]
      have hpos : hA.eigenvalues i ≤ matMaxEig A := by
        rw [matMaxEig_eq_sup_eigenvalues hD hA]
        exact Finset.le_sup' hA.eigenvalues (Finset.mem_univ i)
      have hneg : -hA.eigenvalues i ≤ matMaxEig (-A) := by
        simp only [matMaxEig, ite_eq_left hD]
        refine le_csSup (rayleigh_set_bddAbove (-A))
          ⟨hA.eigenvectorBasis i, hA.eigenvectorBasis.orthonormal.1 i, ?_⟩
        rw [map_neg, LinearMap.neg_apply, toEuclideanLin_eigenvectorBasis hA i,
          inner_neg_right, inner_smul_right, onb_inner_self hA.eigenvectorBasis i,
          mul_one, Complex.neg_re, Complex.ofReal_re]
      exact ⟨by linarith [le_max_right (matMaxEig A) (matMaxEig (-A))],
        le_trans hpos (le_max_left _ _)⟩
    let b := hA.eigenvectorBasis
    have hAx_sq : ‖Matrix.toEuclideanLin A x‖ ^ 2 =
        ∑ i : Fin D, ‖⟪b i, x⟫_ℂ‖ ^ 2 * |hA.eigenvalues i| ^ 2 := by
      rw [← b.sum_sq_norm_inner_right (Matrix.toEuclideanLin A x)]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [rayleigh_inner_eq, hA.eq, toEuclideanLin_eigenvectorBasis hA i,
        inner_smul_left, Complex.conj_ofReal, norm_mul, Complex.norm_real,
        Real.norm_eq_abs, mul_pow, mul_comm]
    have hsq : ‖Matrix.toEuclideanLin A x‖ ^ 2 ≤ (M * ‖x‖) ^ 2 := by
      rw [hAx_sq, mul_pow, ← b.sum_sq_norm_inner_right x, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [mul_comm (M ^ 2)]
      refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
      exact (sq_le_sq₀ (abs_nonneg _) hM_nonneg).mpr (heig_le i)
    exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hM_nonneg (norm_nonneg x))).mp hsq

/-- Local `NormedAlgebra ℚ` instance on `Matrix (Fin D) (Fin D) ℂ` under the L2 operator norm. -/
private instance instNormedAlgebraRatMatrix {D : ℕ} :
    NormedAlgebra ℚ (Matrix (Fin D) (Fin D) ℂ) :=
  NormedAlgebra.restrictScalars ℚ ℂ (Matrix (Fin D) (Fin D) ℂ)

private lemma hasSum_matExp {D : ℕ} (A : Matrix (Fin D) (Fin D) ℂ) :
    HasSum (fun n : ℕ => ((n ! : ℂ)⁻¹) • A ^ n) (matExp A) := by
  have hs : Summable (fun n : ℕ => ((n ! : ℂ)⁻¹) • A ^ n) :=
    (NormedSpace.norm_expSeries_summable' (𝕂 := ℂ) A).of_norm
  have heq : ∑' n : ℕ, ((n ! : ℂ)⁻¹) • A ^ n = matExp A := by
    unfold matExp
    rw [NormedSpace.exp_eq_tsum ℂ]
  exact heq ▸ hs.hasSum

private lemma hasSum_real_exp (x : ℝ) :
    HasSum (fun n : ℕ => x ^ n / (n ! : ℝ)) (Real.exp x) := by
  have hs : Summable (fun n : ℕ => ((n ! : ℝ)⁻¹) • x ^ n) :=
    (NormedSpace.norm_expSeries_summable' (𝕂 := ℝ) x).of_norm
  have heq : ∑' n : ℕ, ((n ! : ℝ)⁻¹) • x ^ n = Real.exp x := by
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum ℝ]
  simpa [smul_eq_mul, div_eq_inv_mul] using (heq ▸ hs.hasSum)

private lemma hasSum_complex_exp (z : ℂ) :
    HasSum (fun n : ℕ => ((n ! : ℂ)⁻¹) • z ^ n) (Complex.exp z) := by
  have hs : Summable (fun n : ℕ => ((n ! : ℂ)⁻¹) • z ^ n) :=
    (NormedSpace.norm_expSeries_summable' (𝕂 := ℂ) z).of_norm
  have heq : ∑' n : ℕ, ((n ! : ℂ)⁻¹) • z ^ n = Complex.exp z := by
    rw [Complex.exp_eq_exp_ℂ, NormedSpace.exp_eq_tsum ℂ]
  exact heq ▸ hs.hasSum

private lemma hasSum_diagonal {D : ℕ} {f : ℕ → Fin D → ℂ} {g : Fin D → ℂ}
    (hf : ∀ i : Fin D, HasSum (fun n => f n i) (g i)) :
    HasSum (fun n => Matrix.diagonal (f n)) (Matrix.diagonal g) := by
  have hcoord : ∀ i : Fin D,
      HasSum (fun n => Matrix.diagonal (Pi.single i (f n i)))
        (Matrix.diagonal (Pi.single i (g i))) := by
    intro i
    let E : ℂ →L[ℂ] Matrix (Fin D) (Fin D) ℂ :=
      { toFun := fun z => Matrix.diagonal (Pi.single i z)
        map_add' := fun z₁ z₂ => by
          ext r c; by_cases hrc : r = c
          · subst hrc; by_cases hri : r = i <;> simp [hri]
          · simp [Matrix.diagonal_apply_ne _ hrc]
        map_smul' := fun c z => by
          ext r c'; by_cases hrc : r = c'
          · subst hrc; by_cases hri : r = i <;> simp [hri]
          · simp [Matrix.diagonal_apply_ne _ hrc]
        cont := by
          refine continuous_pi fun r => continuous_pi fun c => ?_
          by_cases hrc : r = c
          · subst hrc; by_cases hri : r = i
            · subst hri; simp; exact continuous_id
            · simp [hri, continuous_const]
          · simp [Matrix.diagonal_apply_ne _ hrc, continuous_const] }
    exact (hf i).map E.toLinearMap E.continuous
  have hsum := hasSum_sum (s := Finset.univ) (fun i _ => hcoord i)
  have hdiag_eq : ∀ v : Fin D → ℂ,
      ∑ i : Fin D, Matrix.diagonal (Pi.single i (v i)) = Matrix.diagonal v := by
    intro v
    ext r c
    rw [Matrix.sum_apply]
    by_cases hrc : r = c
    · subst hrc
      rw [Matrix.diagonal_apply_eq, Finset.sum_eq_single r]
      · simp
      · intro j _ hjr; simp [Matrix.diagonal_apply_eq, Pi.single_eq_of_ne hjr.symm]
      · intro hr; exact absurd (Finset.mem_univ r) hr
    · rw [Matrix.diagonal_apply_ne _ hrc]
      exact Finset.sum_eq_zero fun j _ => Matrix.diagonal_apply_ne _ hrc
  simpa only [hdiag_eq] using hsum

private lemma conj_diagonal_pow {D : ℕ} {U : Matrix (Fin D) (Fin D) ℂ}
    (hU : U * Uᴴ = 1) (hU' : Uᴴ * U = 1) (d : Fin D → ℂ) :
    ∀ n : ℕ, (U * Matrix.diagonal d * Uᴴ) ^ n = U * Matrix.diagonal (fun i => d i ^ n) * Uᴴ := by
  intro n
  induction n with
  | zero => simp [hU]
  | succ k ih =>
    rw [pow_succ, ih]
    calc (U * Matrix.diagonal (fun i => d i ^ k) * Uᴴ) * (U * Matrix.diagonal d * Uᴴ)
        = U * Matrix.diagonal (fun i => d i ^ k) * (Uᴴ * U) * Matrix.diagonal d * Uᴴ := by
          simp only [Matrix.mul_assoc]
      _ = U * (Matrix.diagonal (fun i => d i ^ k) * Matrix.diagonal d) * Uᴴ := by
          rw [hU', Matrix.mul_one]
          simp only [Matrix.mul_assoc]
      _ = U * Matrix.diagonal (fun i => d i ^ (k + 1)) * Uᴴ := by
          rw [Matrix.diagonal_mul_diagonal]
          rfl

private lemma matExp_conj_diagonal {D : ℕ} {U : Matrix (Fin D) (Fin D) ℂ}
    (hU : U * Uᴴ = 1) (hU' : Uᴴ * U = 1) (d : Fin D → ℂ) :
    matExp (U * Matrix.diagonal d * Uᴴ) =
      U * Matrix.diagonal (fun i => Complex.exp (d i)) * Uᴴ := by
  let L : Matrix (Fin D) (Fin D) ℂ →L[ℂ] Matrix (Fin D) (Fin D) ℂ :=
    { toFun := fun M => U * M * Uᴴ
      map_add' := fun M N => by simp [Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun c M => by simp
      cont := by fun_prop }
  have hD : HasSum (fun n : ℕ => Matrix.diagonal (fun i => ((n ! : ℂ)⁻¹) • d i ^ n))
      (Matrix.diagonal (fun i => Complex.exp (d i))) :=
    hasSum_diagonal fun i => hasSum_complex_exp (d i)
  have hA : HasSum (fun n : ℕ => ((n ! : ℂ)⁻¹) • (U * Matrix.diagonal d * Uᴴ) ^ n)
      (U * Matrix.diagonal (fun i => Complex.exp (d i)) * Uᴴ) := by
    refine (hD.map L.toLinearMap L.continuous).congr_fun fun n => ?_
    change ((n ! : ℂ)⁻¹) • (U * Matrix.diagonal d * Uᴴ) ^ n =
      U * Matrix.diagonal (fun i => ((n ! : ℂ)⁻¹) • d i ^ n) * Uᴴ
    rw [conj_diagonal_pow hU hU' d n]
    have hds : Matrix.diagonal (fun i => ((n ! : ℂ)⁻¹) • d i ^ n) =
        ((n ! : ℂ)⁻¹) • Matrix.diagonal (fun i => d i ^ n) := by
      ext i j; by_cases hij : i = j
      · subst hij; simp
      · simp [Matrix.diagonal_apply_ne _ hij]
    rw [hds, Matrix.mul_smul, Matrix.smul_mul]
  exact (hasSum_matExp _).unique hA

/-- Spectral decomposition of `matExp A` for Hermitian `A`:
`exp(A) = U * diag(exp(λ_i)) * Uᴴ`. -/
theorem matExp_spectral {D : ℕ} {A : Matrix (Fin D) (Fin D) ℂ} (hA : A.IsHermitian) :
    matExp A = (hA.eigenvectorUnitary : Matrix (Fin D) (Fin D) ℂ) *
      Matrix.diagonal (fun i => (Real.exp (hA.eigenvalues i) : ℂ)) *
      (hA.eigenvectorUnitary : Matrix (Fin D) (Fin D) ℂ)ᴴ := by
  conv_lhs => rw [spectral_decomp hA]
  rw [matExp_conj_diagonal (Unitary.coe_mul_star_self hA.eigenvectorUnitary)
    (Unitary.coe_star_mul_self hA.eigenvectorUnitary)]
  simp only [Complex.ofReal_exp]

theorem matExp_isHermitian {D : ℕ} {A : Matrix (Fin D) (Fin D) ℂ} (hA : A.IsHermitian) :
    (matExp A).IsHermitian := by
  rw [matExp_spectral hA]
  change ((hA.eigenvectorUnitary : Matrix (Fin D) (Fin D) ℂ) *
      Matrix.diagonal (fun i => (Real.exp (hA.eigenvalues i) : ℂ)) *
      (hA.eigenvectorUnitary : Matrix (Fin D) (Fin D) ℂ)ᴴ)ᴴ = _
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    Matrix.diagonal_conjTranspose, Matrix.mul_assoc]
  congr 2
  ext i j
  by_cases hij : i = j
  · subst hij
    simp only [Matrix.diagonal_apply_eq, Pi.star_apply, Complex.star_def, Complex.conj_ofReal]
  · simp [Matrix.diagonal_apply_ne _ hij]

theorem trace_matExp_eq {D : ℕ} {A : Matrix (Fin D) (Fin D) ℂ} (hA : A.IsHermitian) :
    Matrix.trace (matExp A) = ∑ i : Fin D, (Real.exp (hA.eigenvalues i) : ℂ) := by
  rw [matExp_spectral hA, Matrix.trace_mul_cycle]
  have hU : (hA.eigenvectorUnitary : Matrix (Fin D) (Fin D) ℂ)ᴴ *
      (hA.eigenvectorUnitary : Matrix (Fin D) (Fin D) ℂ) = 1 :=
    Unitary.coe_star_mul_self hA.eigenvectorUnitary
  rw [hU, Matrix.one_mul, Matrix.trace_diagonal]

theorem trace_matExp_re_eq {D : ℕ} {A : Matrix (Fin D) (Fin D) ℂ} (hA : A.IsHermitian) :
    (Matrix.trace (matExp A)).re = ∑ i : Fin D, Real.exp (hA.eigenvalues i) := by
  rw [trace_matExp_eq hA, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => Complex.ofReal_re _

theorem trace_matExp_re_nonneg {D : ℕ} {A : Matrix (Fin D) (Fin D) ℂ} (hA : A.IsHermitian) :
    0 ≤ (Matrix.trace (matExp A)).re := by
  rw [trace_matExp_re_eq hA]
  exact Finset.sum_nonneg fun i _ => (Real.exp_pos _).le

theorem exp_matMaxEig_le_trace_matExp {D : ℕ} (hD : 0 < D) {A : Matrix (Fin D) (Fin D) ℂ}
    (hA : A.IsHermitian) :
    Real.exp (matMaxEig A) ≤ (Matrix.trace (matExp A)).re := by
  rw [matMaxEig_eq_sup_eigenvalues hD hA, trace_matExp_re_eq hA]
  let hne : (Finset.univ : Finset (Fin D)).Nonempty := Finset.univ_nonempty_iff.mpr ⟨⟨0, hD⟩⟩
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' hne hA.eigenvalues
  rw [hi₀]
  exact Finset.single_le_sum (fun j _ => (Real.exp_pos _).le) (Finset.mem_univ i₀)

theorem matExp_posSemidef {D : ℕ} {A : Matrix (Fin D) (Fin D) ℂ} (hA : A.IsHermitian) :
    (matExp A).PosSemidef := by
  rw [matExp_spectral hA]
  have hdiag : (Matrix.diagonal (fun i => (Real.exp (hA.eigenvalues i) : ℂ))).PosSemidef := by
    rw [Matrix.posSemidef_diagonal_iff]
    intro i
    exact Complex.zero_le_real.mpr (Real.exp_pos _).le
  simpa [Matrix.mul_assoc] using
    hdiag.mul_mul_conjTranspose_same (hA.eigenvectorUnitary : Matrix (Fin D) (Fin D) ℂ)

private lemma matExp_smul_one {D : ℕ} (z : ℂ) :
    matExp (z • (1 : Matrix (Fin D) (Fin D) ℂ)) =
      (Complex.exp z) • (1 : Matrix (Fin D) (Fin D) ℂ) := by
  have h1 : z • (1 : Matrix (Fin D) (Fin D) ℂ) =
      (1 : Matrix (Fin D) (Fin D) ℂ) * Matrix.diagonal (fun _ => z) *
        (1 : Matrix (Fin D) (Fin D) ℂ)ᴴ := by
    ext i j; by_cases hij : i = j
    · subst hij; simp
    · simp [Matrix.one_apply_ne hij]
  rw [h1, matExp_conj_diagonal (by simp) (by simp)]
  ext i j; by_cases hij : i = j
  · subst hij; simp
  · simp [Matrix.one_apply_ne hij]

theorem matExp_scalar_shift {D : ℕ} (A : Matrix (Fin D) (Fin D) ℂ) (s : ℝ) :
    matExp (A - (s : ℂ) • (1 : Matrix (Fin D) (Fin D) ℂ)) =
      (Real.exp (-s) : ℂ) • matExp A := by
  have hcomm : Commute A (-((s : ℂ) • (1 : Matrix (Fin D) (Fin D) ℂ))) := by
    simpa [neg_smul] using (Commute.one_right A).smul_right (-(s : ℂ))
  have hsub : A - (s : ℂ) • (1 : Matrix (Fin D) (Fin D) ℂ) =
      A + (-((s : ℂ) • (1 : Matrix (Fin D) (Fin D) ℂ))) := sub_eq_add_neg _ _
  have hneg : -((s : ℂ) • (1 : Matrix (Fin D) (Fin D) ℂ)) =
      ((-s : ℝ) : ℂ) • (1 : Matrix (Fin D) (Fin D) ℂ) := by
    simp [neg_smul]
  rw [hsub]
  change NormedSpace.exp (A + -((s : ℂ) • (1 : Matrix (Fin D) (Fin D) ℂ))) = _
  rw [NormedSpace.exp_add_of_commute hcomm, hneg]
  change matExp A * matExp (((-s : ℝ) : ℂ) • (1 : Matrix (Fin D) (Fin D) ℂ)) = _
  rw [matExp_smul_one, ← Complex.ofReal_exp, Matrix.mul_smul, Matrix.mul_one]

theorem trace_matExp_scalar_shift_re {D : ℕ} (A : Matrix (Fin D) (Fin D) ℂ) (s : ℝ) :
    (Matrix.trace (matExp (A - (s : ℂ) • (1 : Matrix (Fin D) (Fin D) ℂ)))).re =
      Real.exp (-s) * (Matrix.trace (matExp A)).re := by
  rw [matExp_scalar_shift, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul]

/-- Norm estimate for matrix exponential: `‖exp(M)‖ ≤ exp(‖M‖)`. -/
private lemma norm_matExp_le {D : ℕ} (M : Matrix (Fin D) (Fin D) ℂ) :
    ‖matExp M‖ ≤ Real.exp ‖M‖ := by
  have hsum := hasSum_matExp M
  have hR_sum := hasSum_real_exp ‖M‖
  have hle : ∀ n : ℕ, ‖((n ! : ℂ)⁻¹) • M ^ n‖ ≤ ‖M‖ ^ n / (n ! : ℝ) := by
    intro n
    rw [norm_smul, norm_inv, Complex.norm_natCast, div_eq_inv_mul]
    have hpow : ‖M ^ n‖ ≤ ‖M‖ ^ n := by
      cases n with
      | zero => simpa using norm_one_matrix_le D
      | succ k => exact norm_pow_le' M (Nat.succ_pos k)
    exact mul_le_mul_of_nonneg_left hpow (by positivity)
  have hnorm_sum : Summable (fun n : ℕ => ‖((n ! : ℂ)⁻¹) • M ^ n‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hle hR_sum.summable
  calc ‖matExp M‖
      = ‖∑' n : ℕ, ((n ! : ℂ)⁻¹) • M ^ n‖ := by rw [hsum.tsum_eq]
    _ ≤ ∑' n : ℕ, ‖((n ! : ℂ)⁻¹) • M ^ n‖ := norm_tsum_le_tsum_norm hnorm_sum
    _ ≤ ∑' n : ℕ, ‖M‖ ^ n / (n ! : ℝ) := hnorm_sum.tsum_le_tsum hle hR_sum.summable
    _ = Real.exp ‖M‖ := hR_sum.tsum_eq

/-- Quadratic remainder bound for matrix exponential: `‖exp(M) - 1 - M‖ ≤ ‖M‖² * exp(‖M‖)`. -/
private lemma norm_matExp_sub_one_sub_le {D : ℕ} (M : Matrix (Fin D) (Fin D) ℂ) :
    ‖matExp M - 1 - M‖ ≤ ‖M‖ ^ 2 * Real.exp ‖M‖ := by
  have htail : HasSum (fun k : ℕ => (((k + 2)! : ℂ)⁻¹) • M ^ (k + 2)) (matExp M - 1 - M) := by
    have h2 := (hasSum_nat_add_iff' 2).mpr (hasSum_matExp M)
    have hinit : ∑ i ∈ Finset.range 2, ((i ! : ℂ)⁻¹) • M ^ i = 1 + M := by
      simp [Finset.sum_range_succ]
    rw [hinit, sub_add_eq_sub_sub] at h2
    exact h2
  have hR_sum : HasSum (fun k : ℕ => ‖M‖ ^ 2 * (‖M‖ ^ k / (k ! : ℝ))) (‖M‖ ^ 2 * Real.exp ‖M‖) :=
    (hasSum_real_exp ‖M‖).mul_left (‖M‖ ^ 2)
  have hle : ∀ k : ℕ, ‖(((k + 2)! : ℂ)⁻¹) • M ^ (k + 2)‖ ≤ ‖M‖ ^ 2 * (‖M‖ ^ k / (k ! : ℝ)) := by
    intro k
    rw [norm_smul, norm_inv, Complex.norm_natCast]
    have hpow : ‖M ^ (k + 2)‖ ≤ ‖M‖ ^ (k + 2) := norm_pow_le' M (Nat.succ_pos _)
    have hfac : (k ! : ℝ) ≤ ((k + 2)! : ℝ) := by
      exact_mod_cast Nat.factorial_le (Nat.le_add_right k 2)
    have hfac_pos : (0 : ℝ) < (k ! : ℝ) := by positivity
    have hinv : (((k + 2)! : ℝ)⁻¹) ≤ ((k ! : ℝ)⁻¹) := inv_anti₀ hfac_pos hfac
    calc ((k + 2)! : ℝ)⁻¹ * ‖M ^ (k + 2)‖
        ≤ ((k ! : ℝ)⁻¹) * ‖M‖ ^ (k + 2) :=
          mul_le_mul hinv hpow (norm_nonneg _) (by positivity)
      _ = ‖M‖ ^ 2 * (‖M‖ ^ k / (k ! : ℝ)) := by
          rw [pow_add, div_eq_inv_mul]; ring
  have hnorm_sum : Summable (fun k : ℕ => ‖(((k + 2)! : ℂ)⁻¹) • M ^ (k + 2)‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hle hR_sum.summable
  calc ‖matExp M - 1 - M‖
      = ‖∑' k : ℕ, (((k + 2)! : ℂ)⁻¹) • M ^ (k + 2)‖ := by rw [htail.tsum_eq]
    _ ≤ ∑' k : ℕ, ‖(((k + 2)! : ℂ)⁻¹) • M ^ (k + 2)‖ := norm_tsum_le_tsum_norm hnorm_sum
    _ ≤ ∑' k : ℕ, ‖M‖ ^ 2 * (‖M‖ ^ k / (k ! : ℝ)) :=
        hnorm_sum.tsum_le_tsum hle hR_sum.summable
    _ = ‖M‖ ^ 2 * Real.exp ‖M‖ := hR_sum.tsum_eq

/-- Telescoping power difference bound in any normed ring. -/
private lemma norm_pow_sub_pow_le {R : Type*} [NormedRing R] {U V : R} {C : ℝ}
    (hC : 0 ≤ C) (hU : ‖U‖ ≤ C) (hV : ‖V‖ ≤ C) :
    ∀ n : ℕ, 1 ≤ n → ‖U ^ n - V ^ n‖ ≤ (n : ℝ) * C ^ (n - 1) * ‖U - V‖ := by
  intro n hn
  induction n with
  | zero => exact absurd hn (by omega)
  | succ k ih =>
    rcases eq_or_ne k 0 with rfl | hk
    · simp
    · have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk
      have hdecomp : U ^ (k + 1) - V ^ (k + 1) = U * (U ^ k - V ^ k) + (U - V) * V ^ k := by
        rw [pow_succ', pow_succ']; noncomm_ring
      rw [hdecomp]
      have h1 : ‖U * (U ^ k - V ^ k)‖ ≤ C * ((k : ℝ) * C ^ (k - 1) * ‖U - V‖) := by
        calc ‖U * (U ^ k - V ^ k)‖ ≤ ‖U‖ * ‖U ^ k - V ^ k‖ := norm_mul_le _ _
          _ ≤ C * ((k : ℝ) * C ^ (k - 1) * ‖U - V‖) :=
              mul_le_mul hU (ih hk1) (norm_nonneg _) hC
      have h2 : ‖(U - V) * V ^ k‖ ≤ ‖U - V‖ * C ^ k := by
        calc ‖(U - V) * V ^ k‖ ≤ ‖U - V‖ * ‖V ^ k‖ := norm_mul_le _ _
          _ ≤ ‖U - V‖ * ‖V‖ ^ k :=
              mul_le_mul_of_nonneg_left (norm_pow_le' V hk1) (norm_nonneg _)
          _ ≤ ‖U - V‖ * C ^ k :=
              mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hV k) (norm_nonneg _)
      have hCpow : C * C ^ (k - 1) = C ^ k := by
        conv_rhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
      calc ‖U * (U ^ k - V ^ k) + (U - V) * V ^ k‖
          ≤ ‖U * (U ^ k - V ^ k)‖ + ‖(U - V) * V ^ k‖ := norm_add_le _ _
        _ ≤ C * ((k : ℝ) * C ^ (k - 1) * ‖U - V‖) + ‖U - V‖ * C ^ k := add_le_add h1 h2
        _ = ((k : ℝ) + 1) * C ^ k * ‖U - V‖ := by
            have : C * ((k : ℝ) * C ^ (k - 1) * ‖U - V‖) = (k : ℝ) * (C * C ^ (k - 1)) * ‖U - V‖ := by
              ring
            rw [this, hCpow]; ring
        _ = ((k + 1 : ℕ) : ℝ) * C ^ ((k + 1) - 1) * ‖U - V‖ := by simp

/-- Lie–Trotter product formula on `Matrix (Fin D) (Fin D) ℂ`:
`(exp(A / n) * exp(B / n)) ^ n → exp(A + B)` as `n → ∞`. -/
theorem tendsto_lie_trotter {D : ℕ} (A B : Matrix (Fin D) (Fin D) ℂ) :
    Tendsto (fun n : ℕ => (matExp (((n : ℂ)⁻¹) • A) * matExp (((n : ℂ)⁻¹) • B)) ^ n)
      atTop (nhds (matExp (A + B))) := by
  let r : ℝ := ‖A‖ + ‖B‖
  have hr : 0 ≤ r := add_nonneg (norm_nonneg A) (norm_nonneg B)
  let K : ℝ := r ^ 2 + (1 + r) * (2 * r ^ 2 * Real.exp r) +
      (r ^ 2 * Real.exp r) ^ 2 + r ^ 2 * Real.exp r
  have hbound : ∀ n : ℕ, 1 ≤ n →
      ‖(matExp (((n : ℂ)⁻¹) • A) * matExp (((n : ℂ)⁻¹) • B)) ^ n - matExp (A + B)‖ ≤
        (Real.exp r * K) / (n : ℝ) := by
    intro n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hinv_le : (n : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hn)
    let h : ℝ := (n : ℝ)⁻¹
    let hc : ℂ := ((n : ℂ)⁻¹)
    have hnorm_hc : ‖hc‖ = h := by simp [hc, h]
    let MA : Matrix (Fin D) (Fin D) ℂ := hc • A
    let MB : Matrix (Fin D) (Fin D) ℂ := hc • B
    have hMA : ‖MA‖ ≤ h * r := by
      rw [norm_smul, hnorm_hc]
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (norm_nonneg B)) (by positivity)
    have hMB : ‖MB‖ ≤ h * r := by
      rw [norm_smul, hnorm_hc]
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (norm_nonneg A)) (by positivity)
    have hMAB : ‖MA + MB‖ ≤ h * r := by
      calc ‖MA + MB‖ ≤ ‖MA‖ + ‖MB‖ := norm_add_le _ _
        _ = h * ‖A‖ + h * ‖B‖ := by rw [norm_smul, norm_smul, hnorm_hc]
        _ = h * r := by ring
    let U : Matrix (Fin D) (Fin D) ℂ := matExp MA * matExp MB
    let V : Matrix (Fin D) (Fin D) ℂ := matExp (MA + MB)
    have hVn : V ^ n = matExp (A + B) := by
      change (NormedSpace.exp (MA + MB)) ^ n = NormedSpace.exp (A + B)
      rw [← NormedSpace.exp_nsmul]
      congr 1
      have hnc : (n : ℂ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn)
      simp only [MA, MB, hc, ← smul_add]
      rw [← Nat.cast_smul_eq_nsmul ℂ n, smul_smul, mul_inv_cancel₀ hnc, one_smul]
    let C : ℝ := Real.exp (h * r)
    have hU_le : ‖U‖ ≤ C := by
      calc ‖U‖ ≤ ‖matExp MA‖ * ‖matExp MB‖ := norm_mul_le _ _
        _ ≤ Real.exp ‖MA‖ * Real.exp ‖MB‖ :=
            mul_le_mul (norm_matExp_le MA) (norm_matExp_le MB) (norm_nonneg _) (Real.exp_pos _).le
        _ = Real.exp (‖MA‖ + ‖MB‖) := (Real.exp_add _ _).symm
        _ = Real.exp (h * r) := by
            congr 1; rw [norm_smul, norm_smul, hnorm_hc]; ring
    have hV_le : ‖V‖ ≤ C :=
      le_trans (norm_matExp_le (MA + MB)) (Real.exp_le_exp.mpr hMAB)
    let RA := matExp MA - 1 - MA
    let RB := matExp MB - 1 - MB
    let RAB := matExp (MA + MB) - 1 - (MA + MB)
    have hhr_le : h * r ≤ r := by nlinarith
    have hRA : ‖RA‖ ≤ h ^ 2 * (r ^ 2 * Real.exp r) := by
      calc ‖RA‖ ≤ ‖MA‖ ^ 2 * Real.exp ‖MA‖ := norm_matExp_sub_one_sub_le MA
        _ ≤ (h * r) ^ 2 * Real.exp r :=
            mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hMA 2)
              (Real.exp_le_exp.mpr (le_trans hMA hhr_le)) (Real.exp_pos _).le (by positivity)
        _ = h ^ 2 * (r ^ 2 * Real.exp r) := by ring
    have hRB : ‖RB‖ ≤ h ^ 2 * (r ^ 2 * Real.exp r) := by
      calc ‖RB‖ ≤ ‖MB‖ ^ 2 * Real.exp ‖MB‖ := norm_matExp_sub_one_sub_le MB
        _ ≤ (h * r) ^ 2 * Real.exp r :=
            mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hMB 2)
              (Real.exp_le_exp.mpr (le_trans hMB hhr_le)) (Real.exp_pos _).le (by positivity)
        _ = h ^ 2 * (r ^ 2 * Real.exp r) := by ring
    have hRAB : ‖RAB‖ ≤ h ^ 2 * (r ^ 2 * Real.exp r) := by
      calc ‖RAB‖ ≤ ‖MA + MB‖ ^ 2 * Real.exp ‖MA + MB‖ := norm_matExp_sub_one_sub_le (MA + MB)
        _ ≤ (h * r) ^ 2 * Real.exp r :=
            mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hMAB 2)
              (Real.exp_le_exp.mpr (le_trans hMAB hhr_le)) (Real.exp_pos _).le (by positivity)
        _ = h ^ 2 * (r ^ 2 * Real.exp r) := by ring
    have hUV_eq : U - V = MA * MB + RA * (1 + MB) + (1 + MA) * RB + RA * RB - RAB := by
      have hA_eq : matExp MA = 1 + MA + RA := by simp [RA]
      have hB_eq : matExp MB = 1 + MB + RB := by simp [RB]
      have hAB_eq : matExp (MA + MB) = 1 + (MA + MB) + RAB := by simp [RAB]
      dsimp only [U, V]
      rw [hA_eq, hB_eq, hAB_eq]
      noncomm_ring
    have h1MB : ‖(1 : Matrix (Fin D) (Fin D) ℂ) + MB‖ ≤ 1 + r :=
      le_trans (norm_add_le _ _) (add_le_add (norm_one_matrix_le D) (le_trans hMB hhr_le))
    have h1MA : ‖(1 : Matrix (Fin D) (Fin D) ℂ) + MA‖ ≤ 1 + r :=
      le_trans (norm_add_le _ _) (add_le_add (norm_one_matrix_le D) (le_trans hMA hhr_le))
    have hUV_le : ‖U - V‖ ≤ h ^ 2 * K := by
      rw [hUV_eq]
      have ht1 : ‖MA * MB‖ ≤ h ^ 2 * r ^ 2 := by
        calc ‖MA * MB‖ ≤ ‖MA‖ * ‖MB‖ := norm_mul_le _ _
          _ ≤ (h * r) * (h * r) := mul_le_mul hMA hMB (norm_nonneg _) (by positivity)
          _ = h ^ 2 * r ^ 2 := by ring
      have ht2 : ‖RA * (1 + MB)‖ ≤ h ^ 2 * ((1 + r) * (r ^ 2 * Real.exp r)) := by
        calc ‖RA * (1 + MB)‖ ≤ ‖RA‖ * ‖1 + MB‖ := norm_mul_le _ _
          _ ≤ (h ^ 2 * (r ^ 2 * Real.exp r)) * (1 + r) :=
              mul_le_mul hRA h1MB (norm_nonneg _) (by positivity)
          _ = h ^ 2 * ((1 + r) * (r ^ 2 * Real.exp r)) := by ring
      have ht3 : ‖(1 + MA) * RB‖ ≤ h ^ 2 * ((1 + r) * (r ^ 2 * Real.exp r)) := by
        calc ‖(1 + MA) * RB‖ ≤ ‖1 + MA‖ * ‖RB‖ := norm_mul_le _ _
          _ ≤ (1 + r) * (h ^ 2 * (r ^ 2 * Real.exp r)) :=
              mul_le_mul h1MA hRB (norm_nonneg _) (by positivity)
          _ = h ^ 2 * ((1 + r) * (r ^ 2 * Real.exp r)) := by ring
      have ht4 : ‖RA * RB‖ ≤ h ^ 2 * (r ^ 2 * Real.exp r) ^ 2 := by
        have hh0 : 0 ≤ h := by positivity
        have hh2 : h ^ 2 ≤ 1 := by nlinarith
        have hh4 : h ^ 4 ≤ h ^ 2 := by
          have : h ^ 4 = h ^ 2 * h ^ 2 := by ring
          nlinarith [sq_nonneg h]
        calc ‖RA * RB‖ ≤ ‖RA‖ * ‖RB‖ := norm_mul_le _ _
          _ ≤ (h ^ 2 * (r ^ 2 * Real.exp r)) * (h ^ 2 * (r ^ 2 * Real.exp r)) :=
              mul_le_mul hRA hRB (norm_nonneg _) (by positivity)
          _ = h ^ 4 * (r ^ 2 * Real.exp r) ^ 2 := by ring
          _ ≤ h ^ 2 * (r ^ 2 * Real.exp r) ^ 2 :=
              mul_le_mul_of_nonneg_right hh4 (sq_nonneg _)
      calc ‖MA * MB + RA * (1 + MB) + (1 + MA) * RB + RA * RB - RAB‖
          ≤ ‖MA * MB + RA * (1 + MB) + (1 + MA) * RB + RA * RB‖ + ‖RAB‖ := norm_sub_le _ _
        _ ≤ ‖MA * MB + RA * (1 + MB) + (1 + MA) * RB‖ + ‖RA * RB‖ + ‖RAB‖ := by
            linarith [norm_add_le (MA * MB + RA * (1 + MB) + (1 + MA) * RB) (RA * RB)]
        _ ≤ ‖MA * MB + RA * (1 + MB)‖ + ‖(1 + MA) * RB‖ + ‖RA * RB‖ + ‖RAB‖ := by
            linarith [norm_add_le (MA * MB + RA * (1 + MB)) ((1 + MA) * RB)]
        _ ≤ ‖MA * MB‖ + ‖RA * (1 + MB)‖ + ‖(1 + MA) * RB‖ + ‖RA * RB‖ + ‖RAB‖ := by
            linarith [norm_add_le (MA * MB) (RA * (1 + MB))]
        _ ≤ h ^ 2 * K := by dsimp only [K]; linarith
    have hCpow : C ^ (n - 1) ≤ Real.exp r := by
      have h1 : 1 ≤ C := Real.one_le_exp (by positivity)
      calc C ^ (n - 1) ≤ C ^ n := pow_le_pow_right₀ h1 (Nat.sub_le n 1)
        _ = Real.exp ((n : ℝ) * (h * r)) := by dsimp only [C]; rw [← Real.exp_nat_mul]
        _ = Real.exp r := by
            congr 1; dsimp only [h]; field_simp [hn_pos.ne']
    rw [← hVn]
    calc ‖U ^ n - V ^ n‖ ≤ (n : ℝ) * C ^ (n - 1) * ‖U - V‖ :=
          norm_pow_sub_pow_le (Real.exp_pos _).le hU_le hV_le n hn
      _ ≤ (n : ℝ) * Real.exp r * (h ^ 2 * K) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left hCpow hn_pos.le) hUV_le
            (norm_nonneg _) (mul_nonneg hn_pos.le (Real.exp_pos _).le)
      _ = (Real.exp r * K) / (n : ℝ) := by
          dsimp only [h]; field_simp [hn_pos.ne']
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt ((Real.exp r * K) / ε)
  refine ⟨max N 1, fun n hn => ?_⟩
  have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
  have hnN : N ≤ n := le_trans (le_max_left _ _) hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  rw [dist_eq_norm]
  calc ‖(matExp (((n : ℂ)⁻¹) • A) * matExp (((n : ℂ)⁻¹) • B)) ^ n - matExp (A + B)‖
      ≤ (Real.exp r * K) / (n : ℝ) := hbound n hn1
    _ < ε := by
        rw [div_lt_iff₀ hn_pos]
        have hlt : (Real.exp r * K) / ε < (n : ℝ) := lt_of_lt_of_le hN (by exact_mod_cast hnN)
        rw [div_lt_iff₀ hε] at hlt
        linarith

/-- Trace cyclicity for powers of `Y * X² * Y`:
`Tr((Y * X² * Y)^p) = Tr((X² * Y²)^p)` for all `p ≥ 1`. -/
private lemma trace_pow_conj_eq {D : ℕ} (X Y : Matrix (Fin D) (Fin D) ℂ) :
    ∀ p : ℕ, 1 ≤ p →
      Matrix.trace ((Y * (X * X) * Y) ^ p) = Matrix.trace ((X * X * (Y * Y)) ^ p) := by
  have hpow : ∀ m : ℕ,
      (Y * (X * X) * Y) ^ (m + 1) = Y * (X * X * (Y * Y)) ^ m * (X * X) * Y := by
    intro m
    induction m with
    | zero => simp [Matrix.mul_assoc]
    | succ k ih =>
      rw [pow_succ, ih]
      calc Y * (X * X * (Y * Y)) ^ k * (X * X) * Y * (Y * (X * X) * Y)
          = Y * ((X * X * (Y * Y)) ^ k * (X * X * (Y * Y))) * (X * X) * Y := by
            simp only [Matrix.mul_assoc]
        _ = Y * (X * X * (Y * Y)) ^ (k + 1) * (X * X) * Y := by rw [← pow_succ]
  intro p hp
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hp
  rw [hpow m, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.trace_mul_comm]
  have hrhs : (X * X * (Y * Y)) ^ m * (X * X * Y) * Y = (X * X * (Y * Y)) ^ (m + 1) := by
    rw [pow_succ]
    simp only [Matrix.mul_assoc]
  simpa only [Matrix.mul_assoc] using congrArg Matrix.trace hrhs

/-- Trace of a power of a Hermitian matrix equals the sum of the powers of its eigenvalues. -/
private lemma trace_pow_hermitian_re {D : ℕ} {H : Matrix (Fin D) (Fin D) ℂ}
    (hH : H.IsHermitian) (m : ℕ) :
    (Matrix.trace (H ^ m)).re = ∑ i : Fin D, (hH.eigenvalues i) ^ m := by
  let U : Matrix (Fin D) (Fin D) ℂ := hH.eigenvectorUnitary
  have hU_mul : U * Uᴴ = 1 := Unitary.coe_mul_star_self hH.eigenvectorUnitary
  have hU_mul' : Uᴴ * U = 1 := Unitary.coe_star_mul_self hH.eigenvectorUnitary
  have hpow : H ^ m = U * Matrix.diagonal (fun i => (hH.eigenvalues i : ℂ) ^ m) * Uᴴ := by
    conv_lhs => rw [spectral_decomp hH]
    exact conj_diagonal_pow hU_mul hU_mul' (fun i => (hH.eigenvalues i : ℂ)) m
  rw [hpow, Matrix.trace_mul_cycle, hU_mul', Matrix.one_mul, Matrix.trace_diagonal, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Complex.ofReal_pow, Complex.ofReal_re]

/-- Core Golden–Thompson doubling step:
for `X = P²`, `Y = Q²` with Hermitian `P, Q` and `P` invertible, and `p ≥ 1`,
`Re Tr((X Y)^{2p}) ≤ Re Tr((X² Y²)^p)`. -/
private lemma trace_pow_two_mul_le {D : ℕ} {P Pinv Q : Matrix (Fin D) (Fin D) ℂ}
    (hP : P.IsHermitian) (hQ : Q.IsHermitian)
    (hPPinv : P * Pinv = 1) (hPinvP : Pinv * P = 1)
    {p : ℕ} (hp : 1 ≤ p) :
    let X := P * P
    let Y := Q * Q
    (Matrix.trace ((X * Y) ^ (2 * p))).re ≤ (Matrix.trace ((X * X * (Y * Y)) ^ p)).re := by
  intro X Y
  have hX : X.IsHermitian := by
    change (P * P)ᴴ = P * P; rw [Matrix.conjTranspose_mul, hP.eq]
  have hY : Y.IsHermitian := by
    change (Q * Q)ᴴ = Q * Q; rw [Matrix.conjTranspose_mul, hQ.eq]
  let H : Matrix (Fin D) (Fin D) ℂ := P * Y * P
  have hH : H.IsHermitian := by
    change (P * Y * P)ᴴ = P * Y * P
    simp only [Matrix.conjTranspose_mul, hP.eq, hY.eq, Matrix.mul_assoc]
  have hH_nonneg : ∀ j : Fin D, 0 ≤ hH.eigenvalues j := by
    intro j
    let vj : EuclideanSpace ℂ (Fin D) := hH.eigenvectorBasis j
    have heq : H = (P * Q) * (P * Q)ᴴ := by
      simp only [H, Y, Matrix.conjTranspose_mul, hP.eq, hQ.eq, Matrix.mul_assoc]
    have hval : (hH.eigenvalues j : ℂ) = ⟪vj, Matrix.toEuclideanLin H vj⟫_ℂ := by
      dsimp only [vj]
      rw [toEuclideanLin_eigenvectorBasis hH j, inner_smul_right,
        onb_inner_self hH.eigenvectorBasis j, mul_one]
    have hsq : hH.eigenvalues j = ‖Matrix.toEuclideanLin (P * Q)ᴴ vj‖ ^ 2 := by
      have h1 : ⟪vj, Matrix.toEuclideanLin H vj⟫_ℂ =
          ⟪Matrix.toEuclideanLin (P * Q)ᴴ vj, Matrix.toEuclideanLin (P * Q)ᴴ vj⟫_ℂ := by
        rw [heq, toEuclideanLin_mul, rayleigh_inner_eq]
      have h2 : (⟪Matrix.toEuclideanLin (P * Q)ᴴ vj, Matrix.toEuclideanLin (P * Q)ᴴ vj⟫_ℂ).re =
          ‖Matrix.toEuclideanLin (P * Q)ᴴ vj‖ ^ 2 := by
        simpa using inner_self_eq_norm_sq (𝕜 := ℂ) (Matrix.toEuclideanLin (P * Q)ᴴ vj)
      rw [← Complex.ofReal_re (hH.eigenvalues j), hval, h1, h2]
    rw [hsq]; positivity
  have hXY_sim : X * Y = P * H * Pinv := by
    simp only [X, H, Matrix.mul_assoc, hPPinv, Matrix.mul_one]
  have hXY_pow : ∀ m : ℕ, (X * Y) ^ m = P * H ^ m * Pinv := by
    intro m
    induction m with
    | zero => simp [hPPinv]
    | succ k ih =>
      rw [pow_succ, ih, hXY_sim]
      calc P * H ^ k * Pinv * (P * H * Pinv)
          = P * H ^ k * (Pinv * P) * H * Pinv := by simp only [Matrix.mul_assoc]
        _ = P * (H ^ k * H) * Pinv := by rw [hPinvP, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = P * H ^ (k + 1) * Pinv := by rw [← pow_succ]
  have hlhs : (Matrix.trace ((X * Y) ^ (2 * p))).re = ∑ j : Fin D, (hH.eigenvalues j) ^ (2 * p) := by
    rw [hXY_pow (2 * p), Matrix.trace_mul_cycle, hPinvP, Matrix.one_mul, trace_pow_hermitian_re hH]
  let w : Fin D → EuclideanSpace ℂ (Fin D) := fun j => Matrix.toEuclideanLin P (hH.eigenvectorBasis j)
  have hw_li : LinearIndependent ℂ w := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have h0 : Matrix.toEuclideanLin Pinv (∑ j : Fin D, c j • w j) = 0 := by rw [hc, map_zero]
    rw [map_sum] at h0
    have hsum : ∑ j : Fin D, c j • hH.eigenvectorBasis j = 0 := by
      convert h0 using 1
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_smul]; congr 1; dsimp only [w]
      rw [← toEuclideanLin_mul, hPinvP, Matrix.toLpLin_one, LinearMap.id_apply]
    exact Fintype.linearIndependent_iff.mp hH.eigenvectorBasis.toBasis.linearIndependent c hsum
  have hcard : Module.finrank ℂ (EuclideanSpace ℂ (Fin D)) = Fintype.card (Fin D) := by
    rw [finrank_euclideanSpace]
  let b : Module.Basis (Fin D) ℂ (EuclideanSpace ℂ (Fin D)) :=
    Module.Basis.mk hw_li (Submodule.eq_top_of_finrank_eq (by rw [finrank_span_eq_card hw_li, hcard])).ge
  have hb_apply : ∀ j : Fin D, b j = w j := fun j => Module.Basis.mk_apply hw_li _ j
  have hXY_w : ∀ j : Fin D, Matrix.toEuclideanLin (X * Y) (b j) = (hH.eigenvalues j : ℂ) • b j := by
    intro j
    rw [hb_apply j]; dsimp only [w]; rw [← toEuclideanLin_mul]
    have hmul : (X * Y) * P = P * H := by rw [hXY_sim, Matrix.mul_assoc, hPinvP, Matrix.mul_one]
    rw [hmul, toEuclideanLin_mul, toEuclideanLin_eigenvectorBasis hH j, map_smul]
  let u : OrthonormalBasis (Fin D) ℂ (EuclideanSpace ℂ (Fin D)) :=
    InnerProductSpace.gramSchmidtOrthonormalBasis hcard b
  have hu_eq : ∀ j : Fin D, u j = InnerProductSpace.gramSchmidtNormed ℂ b j := fun j =>
    InnerProductSpace.gramSchmidtOrthonormalBasis_apply hcard (by
      intro h0
      have hunit := InnerProductSpace.gramSchmidtNormed_unit_length j b.linearIndependent
      rw [h0, norm_zero] at hunit; norm_num at hunit)
  have hu_inner_XY : ∀ j : Fin D,
      ⟪u j, Matrix.toEuclideanLin (X * Y) (u j)⟫_ℂ = (hH.eigenvalues j : ℂ) := by
    intro j
    have hrepr : ∑ i : Fin D, (b.repr (u j) i) • b i = u j := b.sum_repr (u j)
    have hvanish : ∀ i : Fin D, i ≠ j → b.repr (u j) i * ⟪u j, b i⟫_ℂ = 0 := by
      intro i hij
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · rw [InnerProductSpace.gramSchmidtOrthonormalBasis_inv_triangular hcard b hlt, mul_zero]
      · have hzero : b.repr (u j) i = 0 := by
          rw [hu_eq j, InnerProductSpace.gramSchmidtNormed, map_smul, Finsupp.smul_apply,
            InnerProductSpace.gramSchmidt_triangular hgt b, smul_zero]
        rw [hzero, zero_mul]
    have hdiag_one : b.repr (u j) j * ⟪u j, b j⟫_ℂ = 1 := by
      have h1 : ⟪u j, ∑ i : Fin D, (b.repr (u j) i) • b i⟫_ℂ = 1 := by
        rw [hrepr, onb_inner_self u j]
      rw [inner_sum, Finset.sum_eq_single j] at h1
      · simpa [inner_smul_right] using h1
      · intro i _ hij; rw [inner_smul_right, hvanish i hij]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    calc ⟪u j, Matrix.toEuclideanLin (X * Y) (u j)⟫_ℂ
        = ⟪u j, Matrix.toEuclideanLin (X * Y) (∑ i : Fin D, (b.repr (u j) i) • b i)⟫_ℂ := by
            rw [hrepr]
      _ = ∑ i : Fin D, b.repr (u j) i * (hH.eigenvalues i : ℂ) * ⟪u j, b i⟫_ℂ := by
            rw [map_sum, inner_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [map_smul, hXY_w i, smul_smul, inner_smul_right]
      _ = b.repr (u j) j * (hH.eigenvalues j : ℂ) * ⟪u j, b j⟫_ℂ := by
            refine Finset.sum_eq_single j (fun i _ hij => ?_) (fun hj => absurd (Finset.mem_univ j) hj)
            calc b.repr (u j) i * (hH.eigenvalues i : ℂ) * ⟪u j, b i⟫_ℂ
                = (hH.eigenvalues i : ℂ) * (b.repr (u j) i * ⟪u j, b i⟫_ℂ) := by ring
              _ = 0 := by rw [hvanish i hij, mul_zero]
      _ = (hH.eigenvalues j : ℂ) := by
            calc b.repr (u j) j * (hH.eigenvalues j : ℂ) * ⟪u j, b j⟫_ℂ
                = (hH.eigenvalues j : ℂ) * (b.repr (u j) j * ⟪u j, b j⟫_ℂ) := by ring
              _ = (hH.eigenvalues j : ℂ) := by rw [hdiag_one, mul_one]
  let K : Matrix (Fin D) (Fin D) ℂ := Y * (X * X) * Y
  have hK_eq : K = (X * Y)ᴴ * (X * Y) := by
    simp only [K, Matrix.conjTranspose_mul, hX.eq, hY.eq, Matrix.mul_assoc]
  have hK : K.IsHermitian := by
    rw [hK_eq]; exact Matrix.isHermitian_conjTranspose_mul_self (X * Y)
  have hK_nonneg : ∀ i : Fin D, 0 ≤ hK.eigenvalues i := by
    intro i
    let ei : EuclideanSpace ℂ (Fin D) := hK.eigenvectorBasis i
    have hval : (hK.eigenvalues i : ℂ) = ⟪ei, Matrix.toEuclideanLin K ei⟫_ℂ := by
      dsimp only [ei]
      rw [toEuclideanLin_eigenvectorBasis hK i, inner_smul_right,
        onb_inner_self hK.eigenvectorBasis i, mul_one]
    have hsq : hK.eigenvalues i = ‖Matrix.toEuclideanLin (X * Y) ei‖ ^ 2 := by
      have h1 : ⟪ei, Matrix.toEuclideanLin K ei⟫_ℂ =
          ⟪Matrix.toEuclideanLin (X * Y) ei, Matrix.toEuclideanLin (X * Y) ei⟫_ℂ := by
        rw [hK_eq, toEuclideanLin_mul, rayleigh_inner_eq, Matrix.conjTranspose_conjTranspose]
      have h2 : (⟪Matrix.toEuclideanLin (X * Y) ei, Matrix.toEuclideanLin (X * Y) ei⟫_ℂ).re =
          ‖Matrix.toEuclideanLin (X * Y) ei‖ ^ 2 := by
        simpa using inner_self_eq_norm_sq (𝕜 := ℂ) (Matrix.toEuclideanLin (X * Y) ei)
      rw [← Complex.ofReal_re (hK.eigenvalues i), hval, h1, h2]
    rw [hsq]; positivity
  have hcs : ∀ j : Fin D, (hH.eigenvalues j) ^ 2 ≤ (⟪u j, Matrix.toEuclideanLin K (u j)⟫_ℂ).re := by
    intro j
    have h1 : hH.eigenvalues j ≤ ‖Matrix.toEuclideanLin (X * Y) (u j)‖ := by
      calc hH.eigenvalues j
          = ‖(hH.eigenvalues j : ℂ)‖ := by
              rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hH_nonneg j)]
        _ = ‖⟪u j, Matrix.toEuclideanLin (X * Y) (u j)⟫_ℂ‖ := by rw [hu_inner_XY j]
        _ ≤ ‖u j‖ * ‖Matrix.toEuclideanLin (X * Y) (u j)‖ := norm_inner_le_norm _ _
        _ = ‖Matrix.toEuclideanLin (X * Y) (u j)‖ := by rw [u.orthonormal.1 j, one_mul]
    have h2 : (⟪u j, Matrix.toEuclideanLin K (u j)⟫_ℂ).re =
        ‖Matrix.toEuclideanLin (X * Y) (u j)‖ ^ 2 := by
      have hinner : ⟪u j, Matrix.toEuclideanLin K (u j)⟫_ℂ =
          ⟪Matrix.toEuclideanLin (X * Y) (u j), Matrix.toEuclideanLin (X * Y) (u j)⟫_ℂ := by
        rw [hK_eq, toEuclideanLin_mul, rayleigh_inner_eq, Matrix.conjTranspose_conjTranspose]
      rw [hinner]
      simpa using inner_self_eq_norm_sq (𝕜 := ℂ) (Matrix.toEuclideanLin (X * Y) (u j))
    rw [h2]
    exact pow_le_pow_left₀ (hH_nonneg j) h1 2
  have hjensen : ∀ j : Fin D,
      (hH.eigenvalues j) ^ (2 * p) ≤
        ∑ i : Fin D, ‖⟪hK.eigenvectorBasis i, u j⟫_ℂ‖ ^ 2 * (hK.eigenvalues i) ^ p := by
    intro j
    have hray : (⟪u j, Matrix.toEuclideanLin K (u j)⟫_ℂ).re =
        ∑ i : Fin D, ‖⟪hK.eigenvectorBasis i, u j⟫_ℂ‖ ^ 2 * hK.eigenvalues i :=
      hermitian_rayleigh_expansion hK (u j)
    have hw_sum : ∑ i : Fin D, ‖⟪hK.eigenvectorBasis i, u j⟫_ℂ‖ ^ 2 = 1 := by
      have h := hK.eigenvectorBasis.sum_sq_norm_inner_right (u j)
      rw [u.orthonormal.1 j, one_pow] at h
      exact h
    have hconv := (convexOn_pow p).map_sum_le
      (t := Finset.univ)
      (w := fun i : Fin D => ‖⟪hK.eigenvectorBasis i, u j⟫_ℂ‖ ^ 2)
      (p := hK.eigenvalues)
      (fun i _ => sq_nonneg _) hw_sum (fun i _ => Set.mem_Ici.mpr (hK_nonneg i))
    have hpow2 : (hH.eigenvalues j) ^ (2 * p) = ((hH.eigenvalues j) ^ 2) ^ p := by rw [pow_mul]
    rw [hpow2]
    calc ((hH.eigenvalues j) ^ 2) ^ p
        ≤ ((⟪u j, Matrix.toEuclideanLin K (u j)⟫_ℂ).re) ^ p :=
          pow_le_pow_left₀ (sq_nonneg _) (hcs j) p
      _ = (∑ i : Fin D, ‖⟪hK.eigenvectorBasis i, u j⟫_ℂ‖ ^ 2 * hK.eigenvalues i) ^ p := by
          rw [hray]
      _ ≤ ∑ i : Fin D, ‖⟪hK.eigenvectorBasis i, u j⟫_ℂ‖ ^ 2 * (hK.eigenvalues i) ^ p := by
          simpa [smul_eq_mul] using hconv
  have hrhs : (Matrix.trace ((X * X * (Y * Y)) ^ p)).re = ∑ i : Fin D, (hK.eigenvalues i) ^ p := by
    rw [← trace_pow_conj_eq X Y p hp, trace_pow_hermitian_re hK]
  rw [hlhs, hrhs]
  calc ∑ j : Fin D, (hH.eigenvalues j) ^ (2 * p)
      ≤ ∑ j : Fin D, ∑ i : Fin D,
          ‖⟪hK.eigenvectorBasis i, u j⟫_ℂ‖ ^ 2 * (hK.eigenvalues i) ^ p :=
        Finset.sum_le_sum fun j _ => hjensen j
    _ = ∑ i : Fin D, ∑ j : Fin D,
          ‖⟪hK.eigenvectorBasis i, u j⟫_ℂ‖ ^ 2 * (hK.eigenvalues i) ^ p := Finset.sum_comm
    _ = ∑ i : Fin D, (∑ j : Fin D, ‖⟪u j, hK.eigenvectorBasis i⟫_ℂ‖ ^ 2) *
          (hK.eigenvalues i) ^ p := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [norm_inner_symm]
    _ = ∑ i : Fin D, (hK.eigenvalues i) ^ p := by
        refine Finset.sum_congr rfl fun i _ => ?_
        have hparseval := u.sum_sq_norm_inner_right (hK.eigenvectorBasis i)
        rw [hK.eigenvectorBasis.orthonormal.1 i, one_pow] at hparseval
        rw [hparseval, one_mul]

/-- Iterated trace doubling: for `X = P²`, `Y = Q²` with Hermitian `P, Q` and `P` invertible,
`Re Tr((X Y)^{2^k}) ≤ Re Tr(X^{2^k} Y^{2^k})`. -/
private lemma trace_pow_two_pow_le {D : ℕ} :
    ∀ k : ℕ, ∀ {P Pinv Q : Matrix (Fin D) (Fin D) ℂ},
      P.IsHermitian → Q.IsHermitian → P * Pinv = 1 → Pinv * P = 1 →
      (Matrix.trace (((P * P) * (Q * Q)) ^ (2 ^ k))).re ≤
        (Matrix.trace ((P * P) ^ (2 ^ k) * (Q * Q) ^ (2 ^ k))).re := by
  intro k
  induction k with
  | zero =>
    intro P Pinv Q _ _ _ _
    simp
  | succ m ih =>
    intro P Pinv Q hP hQ hPPinv hPinvP
    have hstep := trace_pow_two_mul_le hP hQ hPPinv hPinvP (p := 2 ^ m) (Nat.one_le_two_pow)
    have hpow_eq : 2 ^ (m + 1) = 2 * 2 ^ m := by ring
    rw [hpow_eq]
    have hP2 : (P * P).IsHermitian := by
      change (P * P)ᴴ = P * P; rw [Matrix.conjTranspose_mul, hP.eq]
    have hQ2 : (Q * Q).IsHermitian := by
      change (Q * Q)ᴴ = Q * Q; rw [Matrix.conjTranspose_mul, hQ.eq]
    have hP2_inv1 : (P * P) * (Pinv * Pinv) = 1 := by
      calc P * P * (Pinv * Pinv) = P * (P * Pinv) * Pinv := by simp only [Matrix.mul_assoc]
        _ = 1 := by rw [hPPinv, Matrix.mul_one, hPPinv]
    have hP2_inv2 : (Pinv * Pinv) * (P * P) = 1 := by
      calc Pinv * Pinv * (P * P) = Pinv * (Pinv * P) * P := by simp only [Matrix.mul_assoc]
        _ = 1 := by rw [hPinvP, Matrix.mul_one, hPinvP]
    have hih := ih hP2 hQ2 hP2_inv1 hP2_inv2
    have hsqX : ((P * P) * (P * P)) ^ (2 ^ m) = (P * P) ^ (2 * 2 ^ m) := by rw [← sq, ← pow_mul]
    have hsqY : ((Q * Q) * (Q * Q)) ^ (2 ^ m) = (Q * Q) ^ (2 * 2 ^ m) := by rw [← sq, ← pow_mul]
    rw [hsqX, hsqY] at hih
    exact le_trans hstep hih

/-- **Unconditional Golden–Thompson Trace Inequality**:
for all `D : ℕ` and all Hermitian `D × D` complex matrices `A, B`,
`Re Tr(exp(A + B)) ≤ Re Tr(exp(A) * exp(B))`. -/
theorem golden_thompson_unconditional {D : ℕ} {A B : Matrix (Fin D) (Fin D) ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) :
    (Matrix.trace (matExp (A + B))).re ≤ (Matrix.trace (matExp A * matExp B)).re := by
  have hle : ∀ k : ℕ,
      (Matrix.trace ((matExp (((2 ^ k : ℕ) : ℂ)⁻¹ • A) *
        matExp (((2 ^ k : ℕ) : ℂ)⁻¹ • B)) ^ (2 ^ k))).re ≤
      (Matrix.trace (matExp A * matExp B)).re := by
    intro k
    let cr : ℝ := ((2 ^ (k + 1) : ℕ) : ℝ)⁻¹
    let c : ℂ := (cr : ℂ)
    let P : Matrix (Fin D) (Fin D) ℂ := matExp (c • A)
    let Pinv : Matrix (Fin D) (Fin D) ℂ := matExp ((-c) • A)
    let Q : Matrix (Fin D) (Fin D) ℂ := matExp (c • B)
    have hP_herm : P.IsHermitian := by
      refine matExp_isHermitian ?_
      change (c • A)ᴴ = c • A
      rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, hA.eq]
    have hQ_herm : Q.IsHermitian := by
      refine matExp_isHermitian ?_
      change (c • B)ᴴ = c • B
      rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, hB.eq]
    have hPPinv : P * Pinv = 1 := by
      dsimp only [P, Pinv, matExp]
      rw [← NormedSpace.exp_add_of_commute ((Commute.refl A).smul_left c |>.smul_right (-c))]
      rw [← add_smul, add_neg_cancel, zero_smul, NormedSpace.exp_zero]
    have hPinvP : Pinv * P = 1 := by
      dsimp only [P, Pinv, matExp]
      rw [← NormedSpace.exp_add_of_commute ((Commute.refl A).smul_left (-c) |>.smul_right c)]
      rw [← add_smul, neg_add_cancel, zero_smul, NormedSpace.exp_zero]
    have hc_add : c + c = ((2 ^ k : ℕ) : ℂ)⁻¹ := by
      dsimp only [c, cr]; push_cast
      have h2k : (2 : ℂ) ^ k ≠ 0 := pow_ne_zero k (by norm_num)
      field_simp [h2k]; ring
    have hPP : P * P = matExp (((2 ^ k : ℕ) : ℂ)⁻¹ • A) := by
      dsimp only [P, matExp]
      rw [← NormedSpace.exp_add_of_commute ((Commute.refl A).smul_left c |>.smul_right c),
        ← add_smul, hc_add]
    have hQQ : Q * Q = matExp (((2 ^ k : ℕ) : ℂ)⁻¹ • B) := by
      dsimp only [Q, matExp]
      rw [← NormedSpace.exp_add_of_commute ((Commute.refl B).smul_left c |>.smul_right c),
        ← add_smul, hc_add]
    have hPP_pow : (P * P) ^ (2 ^ k) = matExp A := by
      rw [hPP]; dsimp only [matExp]; rw [← NormedSpace.exp_nsmul]; congr 1
      rw [← Nat.cast_smul_eq_nsmul ℂ (2 ^ k), smul_smul]
      have h2k : ((2 ^ k : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (pow_ne_zero k (by norm_num : (2 : ℕ) ≠ 0))
      rw [mul_inv_cancel₀ h2k, one_smul]
    have hQQ_pow : (Q * Q) ^ (2 ^ k) = matExp B := by
      rw [hQQ]; dsimp only [matExp]; rw [← NormedSpace.exp_nsmul]; congr 1
      rw [← Nat.cast_smul_eq_nsmul ℂ (2 ^ k), smul_smul]
      have h2k : ((2 ^ k : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (pow_ne_zero k (by norm_num : (2 : ℕ) ≠ 0))
      rw [mul_inv_cancel₀ h2k, one_smul]
    calc (Matrix.trace ((matExp (((2 ^ k : ℕ) : ℂ)⁻¹ • A) *
            matExp (((2 ^ k : ℕ) : ℂ)⁻¹ • B)) ^ (2 ^ k))).re
        = (Matrix.trace (((P * P) * (Q * Q)) ^ (2 ^ k))).re := by rw [hPP, hQQ]
      _ ≤ (Matrix.trace ((P * P) ^ (2 ^ k) * (Q * Q) ^ (2 ^ k))).re :=
          trace_pow_two_pow_le k hP_herm hQ_herm hPPinv hPinvP
      _ = (Matrix.trace (matExp A * matExp B)).re := by rw [hPP_pow, hQQ_pow]
  have h2pow_tend : Tendsto (fun k : ℕ => 2 ^ k) atTop atTop :=
    tendsto_atTop_mono (fun k => (Nat.lt_two_pow_self (n := k)).le) tendsto_id
  have htend : Tendsto
      (fun k : ℕ => (Matrix.trace ((matExp (((2 ^ k : ℕ) : ℂ)⁻¹ • A) *
        matExp (((2 ^ k : ℕ) : ℂ)⁻¹ • B)) ^ (2 ^ k))).re)
      atTop (nhds (Matrix.trace (matExp (A + B))).re) := by
    have htr_cont : Continuous (fun M : Matrix (Fin D) (Fin D) ℂ => (Matrix.trace M).re) := by
      have : (fun M : Matrix (Fin D) (Fin D) ℂ => (Matrix.trace M).re) =
          fun M => ∑ i : Fin D, (M i i).re := by ext M; simp [Matrix.trace, Complex.re_sum]
      rw [this]; fun_prop
    exact (htr_cont.tendsto _).comp ((tendsto_lie_trotter A B).comp h2pow_tend)
  exact le_of_tendsto htend (Eventually.of_forall hle)

/-- Unconditional `AndersonTools.Freedman.GoldenThompsonHyp D` instance for every `D > 0`.
(Note `GoldenThompsonHyp 0` is provably empty since `Real.exp (maxEig 0) > 0 = trace 0`.) -/
def goldenThompsonInstance (D : ℕ) (hD : 0 < D) :
    AndersonTools.Freedman.GoldenThompsonHyp D where
  mExp := matExp
  maxEig := matMaxEig
  mExp_zero := by unfold matExp; exact NormedSpace.exp_zero
  trace_re_nonneg := fun _ hA => trace_matExp_re_nonneg hA
  golden_thompson := fun _ _ hA hB => golden_thompson_unconditional hA hB
  exp_maxEig_le_trace := fun _ hA => exp_matMaxEig_le_trace_matExp hD hA
  scalar_shift := fun A _ s => trace_matExp_scalar_shift_re A s
  smul_real_maxEig := fun A _ θ hθ => matMaxEig_smul_real A hθ

/-- Witness that `GoldenThompsonHyp 0` is mathematically uninhabited. -/
theorem goldenThompsonHyp_zero_isEmpty :
    IsEmpty (AndersonTools.Freedman.GoldenThompsonHyp 0) :=
  ⟨fun gt => by
    have h0 : IsHermMat (0 : Matrix (Fin 0) (Fin 0) ℂ) := by simp [IsHermMat]
    have hle := gt.exp_maxEig_le_trace 0 h0
    have htr : (Matrix.trace (gt.mExp 0)).re = 0 := by simp [Matrix.trace]
    linarith [Real.exp_pos (gt.maxEig 0)]⟩

/-!
## Section 2: Sharp Loewner MGF Bound & Matrix Freedman Inequality
-/

private lemma exp_one_gt_five_halves : (5 / 2 : ℝ) < Real.exp 1 := by
  have h6 : (7 / 6 : ℝ) ≤ Real.exp (1 / 6) := by
    linarith [Real.add_one_le_exp (1 / 6 : ℝ)]
  have hpow : ((7 / 6 : ℝ)) ^ 6 ≤ (Real.exp (1 / 6)) ^ 6 :=
    pow_le_pow_left₀ (by norm_num) h6 6
  rw [← Real.exp_nat_mul] at hpow
  have harg : (6 : ℕ) * (1 / 6 : ℝ) = 1 := by norm_num
  rw [harg] at hpow
  have hnum : (5 / 2 : ℝ) < (7 / 6 : ℝ) ^ 6 := by norm_num
  linarith

/-- Sharp scalar exponential bound `exp(t) ≤ 1 + t + (e - 2) t²` for all `t ≤ 1`. -/
theorem exp_le_one_add_add_e_sub_two_sq {t : ℝ} (ht : t ≤ 1) :
    Real.exp t ≤ 1 + t + (Real.exp 1 - 2) * t ^ 2 := by
  have he_gt : (5 / 2 : ℝ) < Real.exp 1 := exp_one_gt_five_halves
  rcases le_or_gt t 0 with ht0 | ht0
  · let g : ℝ → ℝ := fun x => 1 + x + x ^ 2 / 2 - Real.exp x
    have hg_deriv : ∀ x : ℝ, HasDerivAt g (1 + x - Real.exp x) x := by
      intro x
      have h1 : HasDerivAt (fun s : ℝ => 1 + s) 1 x := (hasDerivAt_id x).const_add 1
      have h2 : HasDerivAt (fun s : ℝ => s ^ 2 / 2) x x := by
        convert ((hasDerivAt_pow 2 x).div_const 2) using 1; ring
      exact (h1.add h2).sub (Real.hasDerivAt_exp x)
    have hg_anti : Antitone g := by
      refine antitone_of_deriv_nonpos (fun x => (hg_deriv x).differentiableAt) fun x => ?_
      rw [(hg_deriv x).deriv]
      linarith [Real.add_one_le_exp x]
    have h0 : g 0 ≤ g t := hg_anti ht0
    have hextra : 0 ≤ (Real.exp 1 - 2 - 1 / 2) * t ^ 2 :=
      mul_nonneg (by linarith) (sq_nonneg t)
    dsimp only [g] at h0
    rw [Real.exp_zero] at h0
    linarith
  · have hsum_t : HasSum (fun k : ℕ => t ^ (k + 2) / ((k + 2)! : ℝ)) (Real.exp t - 1 - t) := by
      have h2 := (hasSum_nat_add_iff' 2).mpr (hasSum_real_exp t)
      have hinit : ∑ i ∈ Finset.range 2, t ^ i / (i ! : ℝ) = 1 + t := by
        simp [Finset.sum_range_succ]
      rw [hinit, sub_add_eq_sub_sub] at h2
      exact h2
    have hsum_1 : HasSum (fun k : ℕ => t ^ 2 * (1 / ((k + 2)! : ℝ))) (t ^ 2 * (Real.exp 1 - 2)) := by
      have h2 := (hasSum_nat_add_iff' 2).mpr (hasSum_real_exp 1)
      have hinit : ∑ i ∈ Finset.range 2, (1 : ℝ) ^ i / (i ! : ℝ) = 2 := by
        simp [Finset.sum_range_succ]; norm_num
      rw [hinit] at h2
      simpa [one_pow] using h2.mul_left (t ^ 2)
    have hterm : ∀ k : ℕ, t ^ (k + 2) / ((k + 2)! : ℝ) ≤ t ^ 2 * (1 / ((k + 2)! : ℝ)) := by
      intro k
      have htk : t ^ k ≤ 1 := pow_le_one₀ ht0.le ht
      rw [pow_add, mul_one_div, div_le_div_iff_of_pos_right (by positivity)]
      nlinarith [sq_nonneg t]
    have hle : Real.exp t - 1 - t ≤ t ^ 2 * (Real.exp 1 - 2) :=
      hasSum_le hterm hsum_t hsum_1
    linarith

/-- For two Hermitian PSD matrices `M` and `Δ`, `Re Tr(M * Δ) ≥ 0`. -/
theorem trace_mul_re_nonneg_of_posSemidef {D : ℕ} {M Δ : Matrix (Fin D) (Fin D) ℂ}
    (hM : M.PosSemidef) (hΔ : Δ.PosSemidef) :
    0 ≤ (Matrix.trace (M * Δ)).re := by
  let U : Matrix (Fin D) (Fin D) ℂ := hM.isHermitian.eigenvectorUnitary
  have hspec : M = U * Matrix.diagonal (fun i => (hM.isHermitian.eigenvalues i : ℂ)) * Uᴴ :=
    spectral_decomp hM.isHermitian
  have htr : Matrix.trace (M * Δ) =
      ∑ i : Fin D, (hM.isHermitian.eigenvalues i : ℂ) * (Uᴴ * Δ * U) i i := by
    conv_lhs => rw [hspec]
    rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.trace_mul_comm]
    rw [Matrix.mul_assoc, Matrix.trace]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Matrix.diag_apply, Matrix.diagonal_mul, Matrix.mul_assoc]
  rw [htr, Complex.re_sum]
  refine Finset.sum_nonneg fun i _ => ?_
  rw [Complex.re_ofReal_mul]
  have hΔ_conj : (Uᴴ * Δ * U).PosSemidef := by
    simpa [Matrix.mul_assoc] using hΔ.conjTranspose_mul_mul_same U
  have hdiag_nonneg : 0 ≤ ((Uᴴ * Δ * U) i i).re := by
    have h := hΔ_conj.re_dotProduct_nonneg (Pi.single i 1)
    simpa [Matrix.mulVec_single, dotProduct_single] using h
  exact mul_nonneg (hM.eigenvalues_nonneg i) hdiag_nonneg

/-- Hermitian operator Loewner-order MGF bound:
if Hermitian `X` has `‖X‖ ≤ b`, `0 ≤ θ`, and `θ * b ≤ 1`, then
`I + θ X + (e - 2) θ² X² - exp(θ X)` is positive semidefinite. -/
theorem matExp_loewner_mgf_posSemidef {D : ℕ} {X : Matrix (Fin D) (Fin D) ℂ}
    (hX : X.IsHermitian) {b θ : ℝ} (hnorm : ‖X‖ ≤ b) (hθ : 0 ≤ θ) (hθb : θ * b ≤ 1) :
    ((1 : Matrix (Fin D) (Fin D) ℂ) + (θ : ℂ) • X +
      (((Real.exp 1 - 2) * θ ^ 2 : ℝ) : ℂ) • (X * X) - matExp ((θ : ℂ) • X)).PosSemidef := by
  let U : Matrix (Fin D) (Fin D) ℂ := hX.eigenvectorUnitary
  have hU_mul : U * Uᴴ = 1 := Unitary.coe_mul_star_self hX.eigenvectorUnitary
  have hU_mul' : Uᴴ * U = 1 := Unitary.coe_star_mul_self hX.eigenvectorUnitary
  have hspec : X = U * Matrix.diagonal (fun i => (hX.eigenvalues i : ℂ)) * Uᴴ :=
    spectral_decomp hX
  have hsmul_diag : ∀ (c : ℂ) (f : Fin D → ℂ),
      c • (U * Matrix.diagonal f * Uᴴ) = U * Matrix.diagonal (fun i => c * f i) * Uᴴ := by
    intro c f
    rw [← Matrix.smul_mul, ← Matrix.mul_smul]
    congr 2; ext i j
    by_cases hij : i = j
    · subst hij; simp
    · simp [Matrix.diagonal_apply_ne _ hij]
  have hadd_diag : ∀ (f g : Fin D → ℂ),
      U * Matrix.diagonal f * Uᴴ + U * Matrix.diagonal g * Uᴴ =
        U * Matrix.diagonal (fun i => f i + g i) * Uᴴ := by
    intro f g
    rw [← Matrix.add_mul, ← Matrix.mul_add]
    congr 2; ext i j; by_cases hij : i = j
    · subst hij; simp
    · simp [Matrix.diagonal_apply_ne _ hij]
  have hsub_diag : ∀ (f g : Fin D → ℂ),
      U * Matrix.diagonal f * Uᴴ - U * Matrix.diagonal g * Uᴴ =
        U * Matrix.diagonal (fun i => f i - g i) * Uᴴ := by
    intro f g
    rw [← Matrix.sub_mul, ← Matrix.mul_sub]
    congr 2; ext i j; by_cases hij : i = j
    · subst hij; simp
    · simp [Matrix.diagonal_apply_ne _ hij]
  have hX2 : X * X = U * Matrix.diagonal (fun i => (hX.eigenvalues i : ℂ) ^ 2) * Uᴴ := by
    rw [← sq]
    conv_lhs => rw [hspec]
    exact conj_diagonal_pow hU_mul hU_mul' (fun i => (hX.eigenvalues i : ℂ)) 2
  have hθX_spec : matExp ((θ : ℂ) • X) =
      U * Matrix.diagonal (fun i => (Real.exp (θ * hX.eigenvalues i) : ℂ)) * Uᴴ := by
    conv_lhs => rw [hspec]
    rw [hsmul_diag, matExp_conj_diagonal hU_mul hU_mul']
    have hdiag_eq : (fun i : Fin D => Complex.exp ((θ : ℂ) * (hX.eigenvalues i : ℂ))) =
        fun i : Fin D => (Real.exp (θ * hX.eigenvalues i) : ℂ) := by
      ext i; rw [← Complex.ofReal_mul, Complex.ofReal_exp]
    rw [hdiag_eq]
  let d : Fin D → ℝ := fun i =>
    1 + θ * hX.eigenvalues i + (Real.exp 1 - 2) * θ ^ 2 * (hX.eigenvalues i) ^ 2 -
      Real.exp (θ * hX.eigenvalues i)
  have h1_eq : (1 : Matrix (Fin D) (Fin D) ℂ) = U * Matrix.diagonal (fun _ => (1 : ℂ)) * Uᴴ := by
    simp [Matrix.diagonal_one, hU_mul]
  have hdiff_eq : (1 : Matrix (Fin D) (Fin D) ℂ) + (θ : ℂ) • X +
      (((Real.exp 1 - 2) * θ ^ 2 : ℝ) : ℂ) • (X * X) - matExp ((θ : ℂ) • X) =
      U * Matrix.diagonal (fun i => (d i : ℂ)) * Uᴴ := by
    calc (1 : Matrix (Fin D) (Fin D) ℂ) + (θ : ℂ) • X +
            (((Real.exp 1 - 2) * θ ^ 2 : ℝ) : ℂ) • (X * X) - matExp ((θ : ℂ) • X)
        = U * Matrix.diagonal (fun _ => (1 : ℂ)) * Uᴴ +
            (θ : ℂ) • (U * Matrix.diagonal (fun i => (hX.eigenvalues i : ℂ)) * Uᴴ) +
            (((Real.exp 1 - 2) * θ ^ 2 : ℝ) : ℂ) •
              (U * Matrix.diagonal (fun i => (hX.eigenvalues i : ℂ) ^ 2) * Uᴴ) -
            U * Matrix.diagonal (fun i => (Real.exp (θ * hX.eigenvalues i) : ℂ)) * Uᴴ := by
          rw [← h1_eq, ← hspec, ← hX2, ← hθX_spec]
      _ = U * Matrix.diagonal (fun i => (d i : ℂ)) * Uᴴ := by
          rw [hsmul_diag, hsmul_diag, hadd_diag, hadd_diag, hsub_diag]
          congr 2; ext i; dsimp only [d]; push_cast; ring
  rw [hdiff_eq]
  have hdiag : (Matrix.diagonal (fun i => (d i : ℂ))).PosSemidef := by
    rw [Matrix.posSemidef_diagonal_iff]
    intro i
    refine Complex.zero_le_real.mpr ?_
    have heig_le : hX.eigenvalues i ≤ b := by
      have h1 : ‖(hX.eigenvalues i : ℂ)‖ ≤ ‖X‖ := by
        have hvec := norm_toEuclideanLin_le X (hX.eigenvectorBasis i)
        rw [toEuclideanLin_eigenvectorBasis hX i, norm_smul,
          hX.eigenvectorBasis.orthonormal.1 i, mul_one, mul_one] at hvec
        exact hvec
      rw [Complex.norm_real, Real.norm_eq_abs] at h1
      exact le_trans (le_abs_self _) (le_trans h1 hnorm)
    have hθl : θ * hX.eigenvalues i ≤ 1 := by
      calc θ * hX.eigenvalues i ≤ θ * b := mul_le_mul_of_nonneg_left heig_le hθ
        _ ≤ 1 := hθb
    have hexp := exp_le_one_add_add_e_sub_two_sq hθl
    dsimp only [d]
    have : (Real.exp 1 - 2) * (θ * hX.eigenvalues i) ^ 2 =
        (Real.exp 1 - 2) * θ ^ 2 * (hX.eigenvalues i) ^ 2 := by ring
    linarith
  simpa [Matrix.mul_assoc] using hdiag.mul_mul_conjTranspose_same U

/-- Trace form of the Hermitian MGF bound: for any Hermitian PSD `M`, Hermitian `X` with
`‖X‖ ≤ b`, and `0 ≤ θ ≤ 1 / b`:
`Re Tr(M * exp(θ X)) ≤ Re Tr(M * (I + θ X + (e - 2) θ² X²))`. -/
theorem trace_mul_matExp_le {D : ℕ} {M X : Matrix (Fin D) (Fin D) ℂ}
    (hM : M.PosSemidef) (hX : X.IsHermitian) {b θ : ℝ}
    (hb : 0 < b) (hnorm : ‖X‖ ≤ b) (hθ0 : 0 ≤ θ) (hθb : θ ≤ 1 / b) :
    (Matrix.trace (M * matExp ((θ : ℂ) • X))).re ≤
      (Matrix.trace (M * ((1 : Matrix (Fin D) (Fin D) ℂ) + (θ : ℂ) • X +
        (((Real.exp 1 - 2) * θ ^ 2 : ℝ) : ℂ) • (X * X)))).re := by
  have hθb' : θ * b ≤ 1 := by
    calc θ * b ≤ (1 / b) * b := mul_le_mul_of_nonneg_right hθb hb.le
      _ = 1 := by field_simp [hb.ne']
  have hpsd := matExp_loewner_mgf_posSemidef hX hnorm hθ0 hθb'
  have hnn := trace_mul_re_nonneg_of_posSemidef hM hpsd
  rw [Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re] at hnn
  linarith

/-- Continuous ℝ-bilinear map `(M, Y) ↦ Re Tr(M * Y)` on `D × D` complex matrices. -/
private def traceMulReCLM (D : ℕ) :
    Matrix (Fin D) (Fin D) ℂ →L[ℝ] Matrix (Fin D) (Fin D) ℂ →L[ℝ] ℝ :=
  LinearMap.mkContinuous₂
    { toFun := fun M =>
        { toFun := fun Y => (Matrix.trace (M * Y)).re
          map_add' := fun Y₁ Y₂ => by rw [Matrix.mul_add, Matrix.trace_add, Complex.add_re]
          map_smul' := fun r Y => by
            simp only [RingHom.id_apply, smul_eq_mul]
            rw [show r • Y = (r : ℂ) • Y from rfl, Matrix.mul_smul, Matrix.trace_smul,
              smul_eq_mul, Complex.re_ofReal_mul] }
      map_add' := fun M₁ M₂ => by
        ext Y; simp [Matrix.add_mul, Matrix.trace_add, Complex.add_re]
      map_smul' := fun r M => by
        ext Y
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, smul_eq_mul,
          RingHom.id_apply]
        rw [show r • M = (r : ℂ) • M from rfl, Matrix.smul_mul, Matrix.trace_smul,
          smul_eq_mul, Complex.re_ofReal_mul] }
    (D : ℝ)
    fun M Y => by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, Real.norm_eq_abs]
      calc |(Matrix.trace (M * Y)).re|
          ≤ ‖Matrix.trace (M * Y)‖ := Complex.abs_re_le_norm _
        _ ≤ ∑ i : Fin D, ‖(M * Y) i i‖ := norm_sum_le _ _
        _ ≤ ∑ _i : Fin D, ‖M * Y‖ := by
            refine Finset.sum_le_sum fun i _ => ?_
            have hvec := norm_toEuclideanLin_le (M * Y) (EuclideanSpace.single i (1 : ℂ))
            have hsingle : ‖(M * Y) i i‖ ≤
                ‖Matrix.toEuclideanLin (M * Y) (EuclideanSpace.single i (1 : ℂ))‖ := by
              have hcoord := PiLp.norm_apply_le
                (Matrix.toEuclideanLin (M * Y) (EuclideanSpace.single i (1 : ℂ))) i
              have hentry : (Matrix.toEuclideanLin (M * Y) (EuclideanSpace.single i (1 : ℂ))) i =
                  (M * Y) i i := by
                simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.mul_apply]
              rwa [hentry] at hcoord
            calc ‖(M * Y) i i‖
                ≤ ‖Matrix.toEuclideanLin (M * Y) (EuclideanSpace.single i (1 : ℂ))‖ := hsingle
              _ ≤ ‖M * Y‖ * ‖EuclideanSpace.single i (1 : ℂ)‖ := hvec
              _ = ‖M * Y‖ := by simp
        _ = (D : ℝ) * ‖M * Y‖ := by simp
        _ ≤ (D : ℝ) * (‖M‖ * ‖Y‖) := mul_le_mul_of_nonneg_left (norm_mul_le M Y) (Nat.cast_nonneg D)
        _ = (D : ℝ) * ‖M‖ * ‖Y‖ := by ring

/-- **Unconditional Matrix Freedman Tail Inequality**:
for any adapted `D × D` Hermitian martingale partial sum `S_k` (`S_0 = 0`, `X_k = S_{k+1} - S_k`
Hermitian with `‖X_k‖ ≤ b`, conditional mean zero `μ[X_k | ℱ k] = 0`, predictable scalar variance
majorant `μ[X_k² | ℱ k] ≼ v_k I`, `0 ≤ v_k`, `∑_{k < N} v_k ≤ V`), the maximum operator norm
crossing probability satisfies:
`μ {ω | ∃ k ≤ N, x ≤ ‖S k ω‖} ≤ 2 D exp(-min(1/(4(e - 2)), 1/2) * min(x²/V, x/b))`. -/
theorem matrix_freedman_unconditional {Ω : Type*} {mΩ : MeasurableSpace Ω} (μ : Measure Ω)
    [IsProbabilityMeasure μ] {D : ℕ} (N : ℕ)
    (ℱ : ℕ → MeasurableSpace Ω) (hℱ_le : ∀ k ≤ N, ℱ k ≤ mΩ) (hℱ_mono : Monotone ℱ)
    (S : ℕ → Ω → Matrix (Fin D) (Fin D) ℂ) (v : ℕ → Ω → ℝ)
    {V b x : ℝ} (hV : 0 < V) (hb : 0 < b) (hx : 0 < x)
    (hS_zero : ∀ ω, S 0 ω = 0)
    (hS_herm : ∀ k ≤ N, ∀ ω, (S k ω).IsHermitian)
    (hS_meas : ∀ k ≤ N, StronglyMeasurable[ℱ k] (S k))
    (hv_meas : ∀ k < N, StronglyMeasurable[ℱ k] (v k))
    (hv_nonneg : ∀ k < N, ∀ ω, 0 ≤ v k ω)
    (hv_sum : ∀ ω, ∑ k ∈ Finset.range N, v k ω ≤ V)
    (hinc_bd : ∀ k < N, ∀ ω, ‖S (k + 1) ω - S k ω‖ ≤ b)
    (hmart : ∀ k < N, μ[fun ω => S (k + 1) ω - S k ω | ℱ k] =ᵐ[μ] 0)
    (hvar : ∀ k < N, ∀ᵐ ω ∂μ,
      (((v k ω : ℂ) • (1 : Matrix (Fin D) (Fin D) ℂ)) -
        μ[fun ω => (S (k + 1) ω - S k ω) * (S (k + 1) ω - S k ω) | ℱ k] ω).PosSemidef) :
    μ {ω | ∃ k ≤ N, x ≤ ‖S k ω‖} ≤
      ENNReal.ofReal (2 * (D : ℝ) *
        Real.exp (-min (1 / (4 * (Real.exp 1 - 2))) (1 / 2) * min (x ^ 2 / V) (x / b))) := by
  by_cases hD : 0 < D
  · let gt := goldenThompsonInstance D hD
    let C : ℝ := Real.exp 1 - 2
    have hC : 0 < C := by
      have := exp_one_gt_five_halves; dsimp only [C]; linarith
    let V_cum : ℕ → Ω → ℝ := fun k ω => ∑ j ∈ Finset.range k, v j ω
    have hV_zero : ∀ ω, V_cum 0 ω = 0 := fun _ => by simp [V_cum]
    have hV_nonneg : ∀ k ≤ N, ∀ ω, 0 ≤ V_cum k ω := fun k hk ω =>
      Finset.sum_nonneg fun j hj => hv_nonneg j (lt_of_lt_of_le (Finset.mem_range.mp hj) hk) ω
    have hV_le : ∀ k ≤ N, ∀ ω, V_cum k ω ≤ V := fun k hk ω => by
      calc V_cum k ω ≤ ∑ j ∈ Finset.range N, v j ω :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hk)
              fun j hj _ => hv_nonneg j (Finset.mem_range.mp hj) ω
        _ ≤ V := hv_sum ω
    have hS_bd : ∀ k ≤ N, ∀ ω, ‖S k ω‖ ≤ (k : ℝ) * b := by
      intro k hk ω
      induction k with
      | zero => simp [hS_zero ω]
      | succ m ih =>
        have hm : m < N := Nat.lt_of_succ_le hk
        have hdecomp : S (m + 1) ω = S m ω + (S (m + 1) ω - S m ω) := by abel
        rw [hdecomp]
        calc ‖S m ω + (S (m + 1) ω - S m ω)‖ ≤ ‖S m ω‖ + ‖S (m + 1) ω - S m ω‖ := norm_add_le _ _
          _ ≤ (m : ℝ) * b + b := add_le_add (ih hm.le) (hinc_bd m hm ω)
          _ = ((m + 1 : ℕ) : ℝ) * b := by push_cast; ring
    have hS_meas_mΩ : ∀ k ≤ N, Measurable (S k) := fun k hk =>
      ((hS_meas k hk).mono (hℱ_le k hk)).measurable
    have hV_meas : ∀ k ≤ N, StronglyMeasurable[ℱ k] (V_cum k) := by
      intro k hk
      have hmeas : Measurable[ℱ k] (V_cum k) := by
        dsimp only [V_cum]
        refine Finset.measurable_sum (Finset.range k) fun j hj => ?_
        have hjk : j < k := Finset.mem_range.mp hj
        exact ((hv_meas j (lt_of_lt_of_le hjk hk)).mono (hℱ_mono hjk.le)).measurable
      exact hmeas.stronglyMeasurable
    have hsuper_side : ∀ (T : ℕ → Ω → Matrix (Fin D) (Fin D) ℂ),
        (∀ k ≤ N, ∀ ω, (T k ω).IsHermitian) →
        (∀ k ≤ N, StronglyMeasurable[ℱ k] (T k)) →
        (∀ k ≤ N, ∀ ω, ‖T k ω‖ ≤ (k : ℝ) * b) →
        (∀ k < N, ∀ ω, ‖T (k + 1) ω - T k ω‖ ≤ b) →
        (∀ k < N, μ[fun ω => T (k + 1) ω - T k ω | ℱ k] =ᵐ[μ] 0) →
        (∀ k < N, ∀ᵐ ω ∂μ,
          (((v k ω : ℂ) • (1 : Matrix (Fin D) (Fin D) ℂ)) -
            μ[fun ω => (T (k + 1) ω - T k ω) * (T (k + 1) ω - T k ω) | ℱ k] ω).PosSemidef) →
        let θ := min (x / (2 * C * V)) (1 / b)
        let τ := firstCrossingTime (fun k ω => gt.maxEig (T k ω)) N x
        ∀ k < N,
          ∫⁻ ω in {ω | k < τ ω},
            ENNReal.ofReal (Matrix.trace (gt.mExp ((θ : ℂ) • T (k + 1) ω -
              ((C * θ ^ 2 * V_cum (k + 1) ω : ℝ) : ℂ) • 1))).re ∂μ ≤
          ∫⁻ ω in {ω | k < τ ω},
            ENNReal.ofReal (Matrix.trace (gt.mExp ((θ : ℂ) • T k ω -
              ((C * θ ^ 2 * V_cum k ω : ℝ) : ℂ) • 1))).re ∂μ := by
      intro T hTherm hTmeas hTbd hTinc hTmart hTvar θ τ k hk
      have hopt := freedman_exponent_opt hC hV hb hx
      have hθ0 : 0 < θ := hopt.1
      have hθb : θ ≤ 1 / b := hopt.2.1
      let E : Set Ω := {ω | k < τ ω}
      have hE_meas_Fk : MeasurableSet[ℱ k] E := by
        have heq : E = ⋂ j ∈ Finset.range (k + 1), {ω | gt.maxEig (T j ω) < x} := by
          ext ω
          simp only [E, Set.mem_ofPred_eq, Set.mem_iInter, Finset.mem_range, Nat.lt_succ_iff]
          exact firstCrossingTime_gt_iff (fun k ω => gt.maxEig (T k ω)) N x ω hk
        rw [heq]
        refine Finset.measurableSet_biInter _ fun j hj => ?_
        have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        have hTj_Fk : Measurable[ℱ k] (T j) :=
          ((hTmeas j (le_trans hjk hk.le)).mono (hℱ_mono hjk)).measurable
        exact measurableSet_lt ((measurable_matMaxEig D).comp hTj_Fk) measurable_const
      have hE_meas : MeasurableSet E := hℱ_le k hk.le E hE_meas_Fk
      let H : ℕ → Ω → Matrix (Fin D) (Fin D) ℂ := fun m ω =>
        (θ : ℂ) • T m ω - ((C * θ ^ 2 * V_cum m ω : ℝ) : ℂ) • 1
      let X : Ω → Matrix (Fin D) (Fin D) ℂ := fun ω => T (k + 1) ω - T k ω
      let M : Ω → Matrix (Fin D) (Fin D) ℂ := fun ω => matExp (H k ω)
      let W : Ω → Matrix (Fin D) (Fin D) ℂ := fun ω =>
        ((Real.exp (-(C * θ ^ 2 * v k ω)) : ℝ) : ℂ) • M ω
      have hH_herm : ∀ m ≤ N, ∀ ω, (H m ω).IsHermitian := by
        intro m hm ω
        change ((θ : ℂ) • T m ω - ((C * θ ^ 2 * V_cum m ω : ℝ) : ℂ) • 1)ᴴ = _
        rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, Matrix.conjTranspose_smul,
          Matrix.conjTranspose_one, Complex.star_def, Complex.conj_ofReal, Complex.conj_ofReal,
          (hTherm m hm ω).eq]
      have hX_herm : ∀ ω, (X ω).IsHermitian := fun ω => by
        change (T (k + 1) ω - T k ω)ᴴ = _
        rw [Matrix.conjTranspose_sub, (hTherm (k + 1) hk ω).eq, (hTherm k hk.le ω).eq]
      have hM_psd : ∀ ω, (M ω).PosSemidef := fun ω => matExp_posSemidef (hH_herm k hk.le ω)
      have hW_psd : ∀ ω, (W ω).PosSemidef := fun ω =>
        (hM_psd ω).smul (Complex.zero_le_real.mpr (Real.exp_pos _).le)
      have hW_tr : ∀ ω, (Matrix.trace (W ω)).re =
          Real.exp (-(C * θ ^ 2 * v k ω)) * (Matrix.trace (M ω)).re := fun ω => by
        dsimp only [W]; rw [Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul]
      have hWX_tr : ∀ ω, (Matrix.trace (W ω * X ω)).re =
          Real.exp (-(C * θ ^ 2 * v k ω)) * (Matrix.trace (M ω * X ω)).re := fun ω => by
        dsimp only [W]; rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul]
      have hWX2_tr : ∀ ω, (Matrix.trace (W ω * (X ω * X ω))).re =
          Real.exp (-(C * θ ^ 2 * v k ω)) * (Matrix.trace (M ω * (X ω * X ω))).re := fun ω => by
        dsimp only [W]; rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul]
      have hH_step : ∀ ω, H (k + 1) ω =
          (H k ω + (θ : ℂ) • X ω) - ((C * θ ^ 2 * v k ω : ℝ) : ℂ) • 1 := by
        intro ω
        have hVstep : V_cum (k + 1) ω = V_cum k ω + v k ω := by
          simp [V_cum, Finset.sum_range_succ]
        dsimp only [H, X]; rw [hVstep]
        have hcast : ((C * θ ^ 2 * (V_cum k ω + v k ω) : ℝ) : ℂ) =
            ((C * θ ^ 2 * V_cum k ω : ℝ) : ℂ) + ((C * θ ^ 2 * v k ω : ℝ) : ℂ) := by
          push_cast; ring
        rw [hcast, add_smul, smul_sub]; abel
      have hpt : ∀ ω,
          (Matrix.trace (matExp (H (k + 1) ω))).re ≤
            (Matrix.trace (W ω)).re +
            θ * (Matrix.trace (W ω * X ω)).re +
            C * θ ^ 2 * (Matrix.trace (W ω * (X ω * X ω))).re := by
        intro ω
        rw [hH_step ω, trace_matExp_scalar_shift_re]
        have hθX_herm : ((θ : ℂ) • X ω).IsHermitian := by
          change ((θ : ℂ) • X ω)ᴴ = _
          rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, (hX_herm ω).eq]
        have hgt := golden_thompson_unconditional (hH_herm k hk.le ω) hθX_herm
        have hmgf := trace_mul_matExp_le (hM_psd ω) (hX_herm ω) hb (hTinc k hk ω) hθ0.le hθb
        have hcomb : (Matrix.trace (matExp (H k ω + (θ : ℂ) • X ω))).re ≤
            (Matrix.trace (M ω * ((1 : Matrix (Fin D) (Fin D) ℂ) + (θ : ℂ) • X ω +
              ((C * θ ^ 2 : ℝ) : ℂ) • (X ω * X ω)))).re := le_trans hgt hmgf
        have hlin : (Matrix.trace (M ω * ((1 : Matrix (Fin D) (Fin D) ℂ) + (θ : ℂ) • X ω +
              ((C * θ ^ 2 : ℝ) : ℂ) • (X ω * X ω)))).re =
            (Matrix.trace (M ω)).re + θ * (Matrix.trace (M ω * X ω)).re +
              C * θ ^ 2 * (Matrix.trace (M ω * (X ω * X ω))).re := by
          simp only [Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul, Matrix.trace_add,
            Matrix.trace_smul, smul_eq_mul, Complex.add_re, Complex.re_ofReal_mul]
        rw [hW_tr ω, hWX_tr ω, hWX2_tr ω]
        have hexp_nn : 0 ≤ Real.exp (-(C * θ ^ 2 * v k ω)) := (Real.exp_pos _).le
        rw [hlin] at hcomb
        calc Real.exp (-(C * θ ^ 2 * v k ω)) * (Matrix.trace (matExp (H k ω + (θ : ℂ) • X ω))).re
            ≤ Real.exp (-(C * θ ^ 2 * v k ω)) *
                ((Matrix.trace (M ω)).re + θ * (Matrix.trace (M ω * X ω)).re +
                  C * θ ^ 2 * (Matrix.trace (M ω * (X ω * X ω))).re) :=
              mul_le_mul_of_nonneg_left hcomb hexp_nn
          _ = Real.exp (-(C * θ ^ 2 * v k ω)) * (Matrix.trace (M ω)).re +
              θ * (Real.exp (-(C * θ ^ 2 * v k ω)) * (Matrix.trace (M ω * X ω)).re) +
              C * θ ^ 2 * (Real.exp (-(C * θ ^ 2 * v k ω)) * (Matrix.trace (M ω * (X ω * X ω))).re) := by
              ring
      have hContExp : Continuous (matExp (D := D)) := by
        unfold matExp; exact NormedSpace.exp_continuous
      have hH_meas_Fk : StronglyMeasurable[ℱ k] (H k) :=
        ((hTmeas k hk.le).const_smul (θ : ℂ)).sub
          ((Complex.continuous_ofReal.comp_stronglyMeasurable
            ((hV_meas k hk.le).const_mul (C * θ ^ 2))).smul stronglyMeasurable_const)
      have hM_meas_Fk : StronglyMeasurable[ℱ k] M := hContExp.comp_stronglyMeasurable hH_meas_Fk
      have hW_meas_Fk : StronglyMeasurable[ℱ k] W :=
        (Complex.continuous_ofReal.comp_stronglyMeasurable
          (Real.continuous_exp.comp_stronglyMeasurable
            (((hv_meas k hk).const_mul (C * θ ^ 2)).neg))).smul hM_meas_Fk
      have hH_bd : ∀ m ≤ N, ∀ ω, ‖H m ω‖ ≤ θ * ((m : ℝ) * b) + C * θ ^ 2 * V := by
        intro m hm ω
        calc ‖H m ω‖
            ≤ ‖(θ : ℂ) • T m ω‖ + ‖((C * θ ^ 2 * V_cum m ω : ℝ) : ℂ) • (1 : Matrix (Fin D) (Fin D) ℂ)‖ :=
              norm_sub_le _ _
          _ ≤ θ * ((m : ℝ) * b) + C * θ ^ 2 * V := by
              have ha : ‖(θ : ℂ) • T m ω‖ ≤ θ * ((m : ℝ) * b) := by
                rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hθ0.le]
                exact mul_le_mul_of_nonneg_left (hTbd m hm ω) hθ0.le
              have hb' : ‖((C * θ ^ 2 * V_cum m ω : ℝ) : ℂ) • (1 : Matrix (Fin D) (Fin D) ℂ)‖ ≤
                  C * θ ^ 2 * V := by
                rw [norm_smul, Complex.norm_real, Real.norm_eq_abs,
                  abs_of_nonneg (by have := hV_nonneg m hm ω; positivity)]
                calc C * θ ^ 2 * V_cum m ω * ‖(1 : Matrix (Fin D) (Fin D) ℂ)‖
                    ≤ C * θ ^ 2 * V_cum m ω * 1 :=
                      mul_le_mul_of_nonneg_left (norm_one_matrix_le D)
                        (by have := hV_nonneg m hm ω; positivity)
                  _ = C * θ ^ 2 * V_cum m ω := mul_one _
                  _ ≤ C * θ ^ 2 * V := mul_le_mul_of_nonneg_left (hV_le m hm ω) (by positivity)
              exact add_le_add ha hb'
      let BM : ℝ := Real.exp (θ * ((k : ℝ) * b) + C * θ ^ 2 * V)
      have hM_bd : ∀ ω, ‖M ω‖ ≤ BM := fun ω =>
        le_trans (norm_matExp_le (H k ω)) (Real.exp_le_exp.mpr (hH_bd k hk.le ω))
      have hW_bd : ∀ ω, ‖W ω‖ ≤ BM := fun ω => by
        dsimp only [W]
        rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        have hexp_le : Real.exp (-(C * θ ^ 2 * v k ω)) ≤ 1 :=
          Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by have := hv_nonneg k hk ω; positivity))
        calc Real.exp (-(C * θ ^ 2 * v k ω)) * ‖M ω‖ ≤ 1 * BM :=
              mul_le_mul hexp_le (hM_bd ω) (norm_nonneg _) zero_le_one
          _ = BM := one_mul _
      have hX_meas : StronglyMeasurable X :=
        ((hTmeas (k + 1) hk).mono (hℱ_le (k + 1) hk)).sub ((hTmeas k hk.le).mono (hℱ_le k hk.le))
      have hX_int : Integrable X μ :=
        Integrable.of_bound hX_meas.aestronglyMeasurable b (Eventually.of_forall (hTinc k hk))
      have hX2_meas : StronglyMeasurable (fun ω => X ω * X ω) := hX_meas.mul hX_meas
      have hX2_int : Integrable (fun ω => X ω * X ω) μ :=
        Integrable.of_bound hX2_meas.aestronglyMeasurable (b ^ 2)
          (Eventually.of_forall fun ω => by
            calc ‖X ω * X ω‖ ≤ ‖X ω‖ * ‖X ω‖ := norm_mul_le _ _
              _ ≤ b * b := mul_le_mul (hTinc k hk ω) (hTinc k hk ω) (norm_nonneg _) hb.le
              _ = b ^ 2 := (sq b).symm)
      have htr_cont : Continuous (fun A : Matrix (Fin D) (Fin D) ℂ => (Matrix.trace A).re) := by
        have : (fun A : Matrix (Fin D) (Fin D) ℂ => (Matrix.trace A).re) =
            fun A => ∑ i : Fin D, (A i i).re := by ext A; simp [Matrix.trace, Complex.re_sum]
        rw [this]; fun_prop
      have htr_bd : ∀ A : Matrix (Fin D) (Fin D) ℂ, |(Matrix.trace A).re| ≤ (D : ℝ) * ‖A‖ := by
        intro A
        have h := (traceMulReCLM D).le_opNorm₂ (1 : Matrix (Fin D) (Fin D) ℂ) A
        have hclm : ‖traceMulReCLM D‖ ≤ (D : ℝ) :=
          LinearMap.mkContinuous₂_norm_le _ (Nat.cast_nonneg D) _
        have hval : (traceMulReCLM D) 1 A = (Matrix.trace A).re := by simp [traceMulReCLM]
        rw [hval, Real.norm_eq_abs] at h
        calc |(Matrix.trace A).re| ≤ ‖traceMulReCLM D‖ * ‖(1 : Matrix (Fin D) (Fin D) ℂ)‖ * ‖A‖ := h
          _ ≤ (D : ℝ) * 1 * ‖A‖ := by have h1 := norm_one_matrix_le D; gcongr
          _ = (D : ℝ) * ‖A‖ := by ring
      have hW_int_tr : Integrable (fun ω => (Matrix.trace (W ω)).re) μ :=
        Integrable.of_bound
          (htr_cont.comp_stronglyMeasurable (hW_meas_Fk.mono (hℱ_le k hk.le))).aestronglyMeasurable
          ((D : ℝ) * BM) (Eventually.of_forall fun ω => by
            rw [Real.norm_eq_abs]
            exact le_trans (htr_bd _) (mul_le_mul_of_nonneg_left (hW_bd ω) (Nat.cast_nonneg D)))
      have hWX_int : Integrable (fun ω => (Matrix.trace (W ω * X ω)).re) μ :=
        Integrable.of_bound
          (htr_cont.comp_stronglyMeasurable ((hW_meas_Fk.mono (hℱ_le k hk.le)).mul hX_meas)).aestronglyMeasurable
          ((D : ℝ) * BM * b) (Eventually.of_forall fun ω => by
            rw [Real.norm_eq_abs]
            calc |(Matrix.trace (W ω * X ω)).re| ≤ (D : ℝ) * ‖W ω * X ω‖ := htr_bd _
              _ ≤ (D : ℝ) * (‖W ω‖ * ‖X ω‖) :=
                  mul_le_mul_of_nonneg_left (norm_mul_le _ _) (Nat.cast_nonneg D)
              _ ≤ (D : ℝ) * (BM * b) := mul_le_mul_of_nonneg_left
                  (mul_le_mul (hW_bd ω) (hTinc k hk ω) (norm_nonneg _) (Real.exp_pos _).le)
                  (Nat.cast_nonneg D)
              _ = (D : ℝ) * BM * b := by ring)
      have hWX2_int : Integrable (fun ω => (Matrix.trace (W ω * (X ω * X ω))).re) μ :=
        Integrable.of_bound
          (htr_cont.comp_stronglyMeasurable ((hW_meas_Fk.mono (hℱ_le k hk.le)).mul hX2_meas)).aestronglyMeasurable
          ((D : ℝ) * BM * b ^ 2) (Eventually.of_forall fun ω => by
            rw [Real.norm_eq_abs]
            calc |(Matrix.trace (W ω * (X ω * X ω))).re| ≤ (D : ℝ) * ‖W ω * (X ω * X ω)‖ := htr_bd _
              _ ≤ (D : ℝ) * (‖W ω‖ * ‖X ω * X ω‖) :=
                  mul_le_mul_of_nonneg_left (norm_mul_le _ _) (Nat.cast_nonneg D)
              _ ≤ (D : ℝ) * (BM * b ^ 2) := by
                  refine mul_le_mul_of_nonneg_left
                    (mul_le_mul (hW_bd ω) ?_ (norm_nonneg _) (Real.exp_pos _).le) (Nat.cast_nonneg D)
                  calc ‖X ω * X ω‖ ≤ ‖X ω‖ * ‖X ω‖ := norm_mul_le _ _
                    _ ≤ b * b := mul_le_mul (hTinc k hk ω) (hTinc k hk ω) (norm_nonneg _) hb.le
                    _ = b ^ 2 := (sq b).symm
              _ = (D : ℝ) * BM * b ^ 2 := by ring)
      have hvW_int : Integrable (fun ω => v k ω * (Matrix.trace (W ω)).re) μ := by
        have hv_bd : ∀ ω, |v k ω| ≤ V := fun ω => by
          rw [abs_of_nonneg (hv_nonneg k hk ω)]
          exact le_trans (Finset.single_le_sum (fun j hj => hv_nonneg j (Finset.mem_range.mp hj) ω)
            (Finset.mem_range.mpr hk)) (hv_sum ω)
        exact Integrable.of_bound
          (((hv_meas k hk).mono (hℱ_le k hk.le)).mul
            (htr_cont.comp_stronglyMeasurable (hW_meas_Fk.mono (hℱ_le k hk.le)))).aestronglyMeasurable
          (V * ((D : ℝ) * BM)) (Eventually.of_forall fun ω => by
            rw [Real.norm_eq_abs, abs_mul]
            exact mul_le_mul (hv_bd ω)
              (le_trans (htr_bd _) (mul_le_mul_of_nonneg_left (hW_bd ω) (Nat.cast_nonneg D)))
              (abs_nonneg _) hV.le)
      have hHk1_int : Integrable (fun ω => (Matrix.trace (matExp (H (k + 1) ω))).re) μ := by
        have hH1_meas : StronglyMeasurable (H (k + 1)) :=
          (((hTmeas (k + 1) hk).mono (hℱ_le (k + 1) hk)).const_smul (θ : ℂ)).sub
            ((Complex.continuous_ofReal.comp_stronglyMeasurable
              (((hV_meas (k + 1) hk).mono (hℱ_le (k + 1) hk)).const_mul (C * θ ^ 2))).smul
                stronglyMeasurable_const)
        exact Integrable.of_bound
          (htr_cont.comp_stronglyMeasurable (hContExp.comp_stronglyMeasurable hH1_meas)).aestronglyMeasurable
          ((D : ℝ) * Real.exp (θ * (((k + 1 : ℕ) : ℝ) * b) + C * θ ^ 2 * V))
          (Eventually.of_forall fun ω => by
            rw [Real.norm_eq_abs]
            exact le_trans (htr_bd _)
              (mul_le_mul_of_nonneg_left
                (le_trans (norm_matExp_le _) (Real.exp_le_exp.mpr (hH_bd (k + 1) hk ω)))
                (Nat.cast_nonneg D)))
      have hHk_int : Integrable (fun ω => (Matrix.trace (M ω)).re) μ :=
        Integrable.of_bound
          (htr_cont.comp_stronglyMeasurable (hM_meas_Fk.mono (hℱ_le k hk.le))).aestronglyMeasurable
          ((D : ℝ) * BM) (Eventually.of_forall fun ω => by
            rw [Real.norm_eq_abs]
            exact le_trans (htr_bd _) (mul_le_mul_of_nonneg_left (hM_bd ω) (Nat.cast_nonneg D)))
      have hI_X : ∫ ω in E, (Matrix.trace (W ω * X ω)).re ∂μ = 0 := by
        have hpull := condExp_bilin_of_stronglyMeasurable_left (traceMulReCLM D) hW_meas_Fk hWX_int hX_int
        have hset := setIntegral_condExp (hℱ_le k hk.le) hWX_int hE_meas_Fk
        rw [← hset]
        have hae : ∀ᵐ ω ∂(μ.restrict E),
            μ[fun ω => (Matrix.trace (W ω * X ω)).re | ℱ k] ω = 0 := by
          filter_upwards [ae_restrict_of_ae hpull, ae_restrict_of_ae (hTmart k hk)] with ω h1 h2
          change μ[fun ω => (traceMulReCLM D) (W ω) (X ω) | ℱ k] ω = 0
          rw [h1, h2, Pi.zero_apply, map_zero]
        exact integral_eq_zero_of_ae hae
      have hI_X2 : ∫ ω in E, (Matrix.trace (W ω * (X ω * X ω))).re ∂μ ≤
          ∫ ω in E, v k ω * (Matrix.trace (W ω)).re ∂μ := by
        have hpull := condExp_bilin_of_stronglyMeasurable_left (traceMulReCLM D) hW_meas_Fk hWX2_int hX2_int
        have hset := setIntegral_condExp (hℱ_le k hk.le) hWX2_int hE_meas_Fk
        rw [← hset]
        refine setIntegral_mono_ae_restrict (integrable_condExp.integrableOn) hvW_int.integrableOn ?_
        filter_upwards [ae_restrict_of_ae hpull, ae_restrict_of_ae (hTvar k hk)] with ω h1 h2
        change μ[fun ω => (traceMulReCLM D) (W ω) (X ω * X ω) | ℱ k] ω ≤ _
        rw [h1]
        have hnn := trace_mul_re_nonneg_of_posSemidef (hW_psd ω) h2
        rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_sub, Matrix.trace_smul,
          smul_eq_mul, Complex.sub_re, Complex.re_ofReal_mul] at hnn
        change (Matrix.trace (W ω * (μ[fun ω => X ω * X ω | ℱ k] ω))).re ≤
          v k ω * (Matrix.trace (W ω)).re
        linarith
      have hboch : ∫ ω in E, (Matrix.trace (matExp (H (k + 1) ω))).re ∂μ ≤
          ∫ ω in E, (Matrix.trace (M ω)).re ∂μ := by
        have hint12 : IntegrableOn (fun ω => (Matrix.trace (W ω)).re + θ * (Matrix.trace (W ω * X ω)).re) E μ :=
          hW_int_tr.integrableOn.add (hWX_int.const_mul θ).integrableOn
        have hint3 : IntegrableOn (fun ω => C * θ ^ 2 * (Matrix.trace (W ω * (X ω * X ω))).re) E μ :=
          (hWX2_int.const_mul (C * θ ^ 2)).integrableOn
        have h1 : ∫ ω in E, (Matrix.trace (matExp (H (k + 1) ω))).re ∂μ ≤
            ∫ ω in E, ((Matrix.trace (W ω)).re + θ * (Matrix.trace (W ω * X ω)).re +
              C * θ ^ 2 * (Matrix.trace (W ω * (X ω * X ω))).re) ∂μ :=
          setIntegral_mono_on hHk1_int.integrableOn (hint12.add hint3) hE_meas (fun ω _ => hpt ω)
        have h2 : ∫ ω in E, ((Matrix.trace (W ω)).re + θ * (Matrix.trace (W ω * X ω)).re +
              C * θ ^ 2 * (Matrix.trace (W ω * (X ω * X ω))).re) ∂μ =
            (∫ ω in E, (Matrix.trace (W ω)).re ∂μ) +
            θ * (∫ ω in E, (Matrix.trace (W ω * X ω)).re ∂μ) +
            C * θ ^ 2 * (∫ ω in E, (Matrix.trace (W ω * (X ω * X ω))).re ∂μ) := by
          rw [integral_add hint12 hint3,
              integral_add hW_int_tr.integrableOn (hWX_int.const_mul θ).integrableOn,
              integral_const_mul, integral_const_mul]
        have h3 : (∫ ω in E, (Matrix.trace (W ω)).re ∂μ) +
              C * θ ^ 2 * (∫ ω in E, v k ω * (Matrix.trace (W ω)).re ∂μ) ≤
            ∫ ω in E, (Matrix.trace (M ω)).re ∂μ := by
          rw [← integral_const_mul,
              ← integral_add hW_int_tr.integrableOn (hvW_int.const_mul (C * θ ^ 2)).integrableOn]
          refine setIntegral_mono_on
            (hW_int_tr.add (hvW_int.const_mul (C * θ ^ 2))).integrableOn
            hHk_int.integrableOn hE_meas fun ω _ => ?_
          rw [hW_tr ω]
          have hM_nn : 0 ≤ (Matrix.trace (M ω)).re := trace_matExp_re_nonneg (hH_herm k hk.le ω)
          have h1u : (1 + C * θ ^ 2 * v k ω) * Real.exp (-(C * θ ^ 2 * v k ω)) ≤ 1 := by
            have hle := Real.add_one_le_exp (C * θ ^ 2 * v k ω)
            have hexp_pos : 0 < Real.exp (-(C * θ ^ 2 * v k ω)) := Real.exp_pos _
            calc (1 + C * θ ^ 2 * v k ω) * Real.exp (-(C * θ ^ 2 * v k ω))
                ≤ Real.exp (C * θ ^ 2 * v k ω) * Real.exp (-(C * θ ^ 2 * v k ω)) :=
                  mul_le_mul_of_nonneg_right (by linarith) hexp_pos.le
              _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
          calc Real.exp (-(C * θ ^ 2 * v k ω)) * (Matrix.trace (M ω)).re +
                C * θ ^ 2 * (v k ω * (Real.exp (-(C * θ ^ 2 * v k ω)) * (Matrix.trace (M ω)).re))
              = ((1 + C * θ ^ 2 * v k ω) * Real.exp (-(C * θ ^ 2 * v k ω))) *
                  (Matrix.trace (M ω)).re := by ring
            _ ≤ 1 * (Matrix.trace (M ω)).re := mul_le_mul_of_nonneg_right h1u hM_nn
            _ = (Matrix.trace (M ω)).re := one_mul _
        have hCθ2 : 0 ≤ C * θ ^ 2 := by positivity
        have hmul := mul_le_mul_of_nonneg_left hI_X2 hCθ2
        rw [hI_X, mul_zero, add_zero] at h2
        linarith
      change ∫⁻ ω in E, ENNReal.ofReal (Matrix.trace (matExp (H (k + 1) ω))).re ∂μ ≤
        ∫⁻ ω in E, ENNReal.ofReal (Matrix.trace (M ω)).re ∂μ
      rw [← ofReal_integral_eq_lintegral_ofReal hHk1_int.integrableOn
            (Eventually.of_forall fun ω => trace_matExp_re_nonneg (hH_herm (k + 1) hk ω)),
          ← ofReal_integral_eq_lintegral_ofReal hHk_int.integrableOn
            (Eventually.of_forall fun ω => trace_matExp_re_nonneg (hH_herm k hk.le ω))]
      exact ENNReal.ofReal_le_ofReal hboch
    have hsuper_pos := hsuper_side S hS_herm hS_meas hS_bd hinc_bd hmart hvar
    have hsuper_neg := hsuper_side (fun k ω => -S k ω)
      (fun k hk ω => by
        change (-S k ω)ᴴ = -S k ω; rw [Matrix.conjTranspose_neg, (hS_herm k hk ω).eq])
      (fun k hk => (hS_meas k hk).neg)
      (fun k hk ω => by rw [norm_neg]; exact hS_bd k hk ω)
      (fun k hk ω => by
        have hneg_eq : -S (k + 1) ω - -S k ω = -(S (k + 1) ω - S k ω) := by
          ext i j; simp; ring
        rw [hneg_eq, norm_neg]; exact hinc_bd k hk ω)
      (fun k hk => by
        have hfun : (fun ω => -S (k + 1) ω - -S k ω) = fun ω => -(S (k + 1) ω - S k ω) := by
          ext ω i j; simp; ring
        rw [hfun]
        refine (condExp_neg _ _).trans ?_
        filter_upwards [hmart k hk] with ω hω
        simp [hω])
      (fun k hk => by
        have hfun : (fun ω => (-S (k + 1) ω - -S k ω) * (-S (k + 1) ω - -S k ω)) =
            fun ω => (S (k + 1) ω - S k ω) * (S (k + 1) ω - S k ω) := by
          ext ω
          have hneg_eq : -S (k + 1) ω - -S k ω = -(S (k + 1) ω - S k ω) := by
            ext i j; simp; ring
          rw [hneg_eq, neg_mul_neg]
        rw [hfun]
        exact hvar k hk)
    have hmain := matrix_freedman_tail_bound μ gt S V_cum N hC hV hb hx
      hS_zero hV_zero (fun k hk ω => (hS_herm k hk ω).eq) hV_le
      (fun j hj => (measurable_matMaxEig D).comp (hS_meas_mΩ j hj))
      (fun j hj => (measurable_matMaxEig D).comp (hS_meas_mΩ j hj).neg)
      hsuper_pos hsuper_neg
    have hevent : {ω | ∃ k ≤ N, x ≤ ‖S k ω‖} =
        {ω | ∃ k ≤ N, x ≤ max (gt.maxEig (S k ω)) (gt.maxEig (-S k ω))} := by
      ext ω
      simp only [Set.mem_ofPred_eq]
      refine exists_congr fun k => and_congr_right fun hk => ?_
      rw [show gt.maxEig (S k ω) = matMaxEig (S k ω) from rfl,
          show gt.maxEig (-S k ω) = matMaxEig (-S k ω) from rfl,
          max_matMaxEig_neg_eq_norm hD (hS_herm k hk ω)]
    rw [hevent]
    exact hmain
  · have hD0 : D = 0 := Nat.eq_zero_of_not_pos hD
    subst hD0
    have hempty : {ω | ∃ k ≤ N, x ≤ ‖S k ω‖} = ∅ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and, not_le]
      intro k _
      have h0 : S k ω = 0 := Subsingleton.elim _ _
      rw [h0, norm_zero]
      exact hx
    rw [hempty, measure_empty]
    exact bot_le

end

/-!
## Section 3: 1D van der Corput Oscillatory Integral Bounds
-/

private lemma norm_exp_I_ofReal (r : ℝ) : ‖Complex.exp (Complex.I * (r : ℂ))‖ = 1 := by
  rw [mul_comm, Complex.norm_exp_ofReal_mul_I]

private lemma norm_intervalIntegral_exp_le_sub {a b : ℝ} (hab : a ≤ b) (φ : ℝ → ℝ) :
    ‖∫ x in a..b, Complex.exp (Complex.I * (φ x : ℂ))‖ ≤ b - a := by
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := b) (C := (1 : ℝ))
    (f := fun x : ℝ => Complex.exp (Complex.I * (φ x : ℂ)))
    (fun x _ => (norm_exp_I_ofReal (φ x)).le)
  simpa [abs_of_nonneg (sub_nonneg.mpr hab)] using h

/-- Negating the real phase preserves the modulus of `∫_a^b exp(i φ(x)) dx`. -/
private lemma norm_intervalIntegral_exp_neg {a b : ℝ} {φ : ℝ → ℝ}
    (hcont : ContinuousOn φ (Set.uIcc a b)) :
    ‖∫ x in a..b, Complex.exp (Complex.I * ((-φ x : ℝ) : ℂ))‖ =
      ‖∫ x in a..b, Complex.exp (Complex.I * (φ x : ℂ))‖ := by
  have hconj : (fun x : ℝ => Complex.exp (Complex.I * ((-φ x : ℝ) : ℂ))) =
      fun x : ℝ => Complex.conjCLE.toContinuousLinearMap (Complex.exp (Complex.I * (φ x : ℂ))) := by
    ext x
    change Complex.exp (Complex.I * ((-φ x : ℝ) : ℂ)) =
      starRingEnd ℂ (Complex.exp (Complex.I * (φ x : ℂ)))
    rw [← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal]
    congr 1; push_cast; ring
  have hint : IntervalIntegrable (fun x : ℝ => Complex.exp (Complex.I * (φ x : ℂ))) volume a b :=
    (Complex.continuous_exp.comp_continuousOn
      (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn hcont))).intervalIntegrable
  rw [hconj, ContinuousLinearMap.intervalIntegral_comp_comm Complex.conjCLE.toContinuousLinearMap hint]
  change ‖starRingEnd ℂ _‖ = _
  exact RCLike.norm_conj _

private lemma const_sign_of_abs_ge {a b lam : ℝ} (hlam : 0 < lam) {g : ℝ → ℝ}
    (hcont : ContinuousOn g (Set.Icc a b)) (hlb : ∀ x ∈ Set.Icc a b, lam ≤ |g x|) :
    (∀ x ∈ Set.Icc a b, lam ≤ g x) ∨ (∀ x ∈ Set.Icc a b, g x ≤ -lam) := by
  by_contra hnot
  rw [not_or] at hnot
  rcases hnot with ⟨h1, h2⟩
  push Not at h1 h2
  rcases h1 with ⟨x₁, hx₁, hgx₁⟩
  rcases h2 with ⟨x₂, hx₂, hgx₂⟩
  have hneg₁ : g x₁ ≤ -lam := by
    have ha := hlb x₁ hx₁
    rcases le_or_gt 0 (g x₁) with h | h
    · rw [abs_of_nonneg h] at ha; linarith
    · rw [abs_of_neg h] at ha; linarith
  have hpos₂ : lam ≤ g x₂ := by
    have ha := hlb x₂ hx₂
    rcases le_or_gt 0 (g x₂) with h | h
    · rw [abs_of_nonneg h] at ha; linarith
    · rw [abs_of_neg h] at ha; linarith
  have hex0 : ∃ c ∈ Set.Icc a b, g c = 0 := by
    rcases le_total x₁ x₂ with h12 | h21
    · have hsub : Set.Icc x₁ x₂ ⊆ Set.Icc a b := Set.Icc_subset_Icc hx₁.1 hx₂.2
      obtain ⟨c, hc, hgc⟩ := intermediate_value_Icc h12 (hcont.mono hsub)
        (show (0 : ℝ) ∈ Set.Icc (g x₁) (g x₂) by constructor <;> linarith)
      exact ⟨c, hsub hc, hgc⟩
    · have hsub : Set.Icc x₂ x₁ ⊆ Set.Icc a b := Set.Icc_subset_Icc hx₂.1 hx₁.2
      obtain ⟨c, hc, hgc⟩ := intermediate_value_Icc' h21 (hcont.mono hsub)
        (show (0 : ℝ) ∈ Set.Icc (g x₁) (g x₂) by constructor <;> linarith)
      exact ⟨c, hsub hc, hgc⟩
  rcases hex0 with ⟨c, hc, hgc⟩
  have := hlb c hc
  rw [hgc, abs_zero] at this
  linarith

private lemma deriv_nonneg_of_monotoneOn {a b : ℝ} (hab : a < b) {f f' : ℝ → ℝ}
    (hmono : MonotoneOn f (Set.Icc a b))
    (hf : ∀ x ∈ Set.Icc a b, HasDerivAt f (f' x) x)
    (hf'_cont : ContinuousOn f' (Set.Icc a b)) :
    ∀ x ∈ Set.Icc a b, 0 ≤ f' x := by
  have hioo : ∀ x ∈ Set.Ioo a b, 0 ≤ f' x := by
    intro x hx
    have hslope := (hf x (Set.Ioo_subset_Icc_self hx)).tendsto_slope_zero_right
    have hev : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), 0 ≤ t⁻¹ • (f (x + t) - f x) := by
      filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr hx.2)] with t ht
      have hxt : x + t ∈ Set.Icc a b := ⟨by linarith [hx.1, ht.1], by linarith [ht.2]⟩
      have hle : f x ≤ f (x + t) := hmono (Set.Ioo_subset_Icc_self hx) hxt (by linarith [ht.1])
      rw [smul_eq_mul]
      exact mul_nonneg (inv_nonneg.mpr ht.1.le) (sub_nonneg.mpr hle)
    exact ge_of_tendsto hslope hev
  intro x hx
  rcases eq_or_lt_of_le hx.1 with rfl | hax
  · let u : ℕ → ℝ := fun n => a + (b - a) / ((n : ℝ) + 2)
    have hu_mem : ∀ n : ℕ, u n ∈ Set.Ioo a b := fun n => by
      dsimp only [u]
      have hpos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
      have hgt1 : (1 : ℝ) < (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      constructor
      · linarith [div_pos (sub_pos.mpr hab) hpos]
      · have hlt : (b - a) / ((n : ℝ) + 2) < b - a := div_lt_self (sub_pos.mpr hab) hgt1
        linarith
    have hu_tend : Tendsto u atTop (nhdsWithin a (Set.Icc a b)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
        (Eventually.of_forall fun n => Set.Ioo_subset_Icc_self (hu_mem n))
      have hdiv : Tendsto (fun n : ℕ => (b - a) / ((n : ℝ) + 2)) atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop
          ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds)
      simpa [u] using tendsto_const_nhds.add hdiv
    exact ge_of_tendsto ((hf'_cont a hx).tendsto.comp hu_tend)
      (Eventually.of_forall fun n => hioo (u n) (hu_mem n))
  · rcases eq_or_lt_of_le hx.2 with hxb_eq | hxb
    · rw [hxb_eq]
      let u : ℕ → ℝ := fun n => b - (b - a) / ((n : ℝ) + 2)
      have hu_mem : ∀ n : ℕ, u n ∈ Set.Ioo a b := fun n => by
        dsimp only [u]
        have hpos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
        have hgt1 : (1 : ℝ) < (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
        constructor
        · have hlt : (b - a) / ((n : ℝ) + 2) < b - a := div_lt_self (sub_pos.mpr hab) hgt1
          linarith
        · linarith [div_pos (sub_pos.mpr hab) hpos]
      have hu_tend : Tendsto u atTop (nhdsWithin b (Set.Icc a b)) := by
        refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
          (Eventually.of_forall fun n => Set.Ioo_subset_Icc_self (hu_mem n))
        have hdiv : Tendsto (fun n : ℕ => (b - a) / ((n : ℝ) + 2)) atTop (nhds 0) :=
          tendsto_const_nhds.div_atTop
            ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds)
        simpa [u] using tendsto_const_nhds.sub hdiv
      exact ge_of_tendsto ((hf'_cont b ⟨hab.le, le_rfl⟩).tendsto.comp hu_tend)
        (Eventually.of_forall fun n => hioo (u n) (hu_mem n))
    · exact hioo x ⟨hax, hxb⟩

private lemma mvt_lower_bound {a b lam : ℝ} {f f' : ℝ → ℝ}
    (hf : ∀ x ∈ Set.Icc a b, HasDerivAt f (f' x) x)
    (hlb : ∀ x ∈ Set.Icc a b, lam ≤ f' x)
    {u v : ℝ} (hu : u ∈ Set.Icc a b) (hv : v ∈ Set.Icc a b) (huv : u ≤ v) :
    lam * (v - u) ≤ f v - f u := by
  rcases eq_or_lt_of_le huv with rfl | hlt
  · simp
  · have hsub : Set.Icc u v ⊆ Set.Icc a b := Set.Icc_subset_Icc hu.1 hv.2
    have hcont : ContinuousOn f (Set.Icc u v) := fun x hx => (hf x (hsub hx)).continuousAt.continuousWithinAt
    obtain ⟨c, hc, hce⟩ := exists_hasDerivAt_eq_slope f f' hlt hcont
      (fun x hx => hf x (hsub (Set.Ioo_subset_Icc_self hx)))
    have hc_ge : lam ≤ (f v - f u) / (v - u) := hce ▸ hlb c (hsub (Set.Ioo_subset_Icc_self hc))
    exact (le_div_iff₀ (sub_pos.mpr hlt)).mp hc_ge

/-- Core sharp 1st-derivative van der Corput bound (`≤ 2 / lam`) for positive increasing `φ'`. -/
private lemma van_der_corput_first_pos_mono {a b lam : ℝ} (hab : a ≤ b) (hlam : 0 < lam)
    {φ φ' φ'' : ℝ → ℝ}
    (hφ : ∀ x ∈ Set.Icc a b, HasDerivAt φ (φ' x) x)
    (hφ' : ∀ x ∈ Set.Icc a b, HasDerivAt φ' (φ'' x) x)
    (hφ''_cont : ContinuousOn φ'' (Set.Icc a b))
    (hlb : ∀ x ∈ Set.Icc a b, lam ≤ φ' x)
    (hnn : ∀ x ∈ Set.Icc a b, 0 ≤ φ'' x) :
    ‖∫ x in a..b, Complex.exp (Complex.I * (φ x : ℂ))‖ ≤ 2 / lam := by
  have huIcc : Set.uIcc a b = Set.Icc a b := Set.uIcc_of_le hab
  have hφ_cont : ContinuousOn φ (Set.Icc a b) := fun x hx => (hφ x hx).continuousAt.continuousWithinAt
  have hφ'_cont : ContinuousOn φ' (Set.Icc a b) := fun x hx => (hφ' x hx).continuousAt.continuousWithinAt
  have hne : ∀ x ∈ Set.Icc a b, φ' x ≠ 0 := fun x hx => (lt_of_lt_of_le hlam (hlb x hx)).ne'
  let u : ℝ → ℂ := fun x => -Complex.I * ((φ' x : ℂ)⁻¹)
  let u' : ℝ → ℂ := fun x => Complex.I * ((φ'' x / (φ' x) ^ 2 : ℝ) : ℂ)
  let v : ℝ → ℂ := fun x => Complex.exp (Complex.I * (φ x : ℂ))
  let v' : ℝ → ℂ := fun x => (Complex.I * (φ' x : ℂ)) * v x
  have hu_deriv : ∀ x ∈ Set.uIcc a b, HasDerivAt u (u' x) x := by
    intro x hx
    rw [huIcc] at hx
    have h1 : HasDerivAt (fun t : ℝ => (φ' t : ℂ)) (φ'' x : ℂ) x := (hφ' x hx).ofReal_comp
    have h2 : HasDerivAt (fun t : ℝ => (φ' t : ℂ)⁻¹) (-(φ'' x : ℂ) / (φ' x : ℂ) ^ 2) x :=
      h1.inv (Complex.ofReal_ne_zero.mpr (hne x hx))
    have h3 := h2.const_mul (-Complex.I)
    convert h3 using 1
    dsimp only [u']
    push_cast
    ring
  have hv_deriv : ∀ x ∈ Set.uIcc a b, HasDerivAt v (v' x) x := by
    intro x hx
    rw [huIcc] at hx
    have h1 : HasDerivAt (fun t : ℝ => Complex.I * (φ t : ℂ)) (Complex.I * (φ' x : ℂ)) x :=
      (hφ x hx).ofReal_comp.const_mul Complex.I
    simpa [v, v', mul_comm] using h1.cexp
  have hu'_int : IntervalIntegrable u' volume a b := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [huIcc]
    refine continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn ?_)
    exact hφ''_cont.div (hφ'_cont.pow 2) fun x hx => pow_ne_zero 2 (hne x hx)
  have hv'_int : IntervalIntegrable v' volume a b := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [huIcc]
    exact (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn hφ'_cont)).mul
      (Complex.continuous_exp.comp_continuousOn
        (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn hφ_cont)))
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu_deriv hv_deriv hu'_int hv'_int
  have huv'_eq : ∫ x in a..b, u x * v' x = ∫ x in a..b, v x := by
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [huIcc] at hx
    dsimp only [u, v']
    have hneC : (φ' x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hne x hx)
    calc -Complex.I * (φ' x : ℂ)⁻¹ * (Complex.I * (φ' x : ℂ) * v x)
        = (-Complex.I * Complex.I) * ((φ' x : ℂ)⁻¹ * (φ' x : ℂ)) * v x := by ring
      _ = v x := by simp [inv_mul_cancel₀ hneC]
  rw [huv'_eq] at hibp
  have hnorm_uv : ∀ x ∈ Set.Icc a b, ‖u x * v x‖ = (φ' x)⁻¹ := fun x hx => by
    dsimp only [u, v]
    rw [norm_mul, norm_mul, norm_neg, Complex.norm_I, one_mul, norm_inv, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (lt_of_lt_of_le hlam (hlb x hx)), norm_exp_I_ofReal, mul_one]
  have hftc : ∫ x in a..b, φ'' x / (φ' x) ^ 2 = (φ' a)⁻¹ - (φ' b)⁻¹ := by
    have hF : ∀ x ∈ Set.uIcc a b, HasDerivAt (fun t => -(φ' t)⁻¹) (φ'' x / (φ' x) ^ 2) x := by
      intro x hx
      rw [huIcc] at hx
      have h1 := ((hφ' x hx).inv (hne x hx)).neg
      convert h1 using 1
      ring
    have hintR : IntervalIntegrable (fun x => φ'' x / (φ' x) ^ 2) volume a b := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [huIcc]
      exact hφ''_cont.div (hφ'_cont.pow 2) fun x hx => pow_ne_zero 2 (hne x hx)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF hintR]
    ring
  have hnorm_tail : ‖∫ x in a..b, u' x * v x‖ ≤ (φ' a)⁻¹ - (φ' b)⁻¹ := by
    calc ‖∫ x in a..b, u' x * v x‖
        ≤ ∫ x in a..b, ‖u' x * v x‖ := intervalIntegral.norm_integral_le_integral_norm hab
      _ = ∫ x in a..b, φ'' x / (φ' x) ^ 2 := by
          refine intervalIntegral.integral_congr fun x hx => ?_
          rw [huIcc] at hx
          dsimp only [u', v]
          rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
            norm_exp_I_ofReal, mul_one, abs_of_nonneg (div_nonneg (hnn x hx) (sq_nonneg _))]
      _ = (φ' a)⁻¹ - (φ' b)⁻¹ := hftc
  have hinv_a : (φ' a)⁻¹ ≤ lam⁻¹ := inv_anti₀ hlam (hlb a ⟨le_rfl, hab⟩)
  calc ‖∫ x in a..b, Complex.exp (Complex.I * (φ x : ℂ))‖
      = ‖u b * v b - u a * v a - ∫ x in a..b, u' x * v x‖ := by rw [hibp]
    _ ≤ ‖u b * v b - u a * v a‖ + ‖∫ x in a..b, u' x * v x‖ := norm_sub_le _ _
    _ ≤ (‖u b * v b‖ + ‖u a * v a‖) + ‖∫ x in a..b, u' x * v x‖ := by
        linarith [norm_sub_le (u b * v b) (u a * v a)]
    _ ≤ ((φ' b)⁻¹ + (φ' a)⁻¹) + ((φ' a)⁻¹ - (φ' b)⁻¹) := by
        rw [hnorm_uv b ⟨hab, le_rfl⟩, hnorm_uv a ⟨le_rfl, hab⟩]
        linarith
    _ = 2 * (φ' a)⁻¹ := by ring
    _ ≤ 2 * lam⁻¹ := by linarith
    _ = 2 / lam := by rw [div_eq_mul_inv]

/-- Sharp 1st-derivative van der Corput bound (`≤ 2 / lam`) for any `C^2` monotone derivative. -/
theorem van_der_corput_first_sharp {a b lam : ℝ} (hab : a ≤ b) (hlam : 0 < lam)
    {φ φ' φ'' : ℝ → ℝ}
    (hφ : ∀ x ∈ Set.Icc a b, HasDerivAt φ (φ' x) x)
    (hφ' : ∀ x ∈ Set.Icc a b, HasDerivAt φ' (φ'' x) x)
    (hφ''_cont : ContinuousOn φ'' (Set.Icc a b))
    (hlb : ∀ x ∈ Set.Icc a b, lam ≤ |φ' x|)
    (hmono : MonotoneOn φ' (Set.Icc a b) ∨ AntitoneOn φ' (Set.Icc a b)) :
    ‖∫ x in a..b, Complex.exp (Complex.I * (φ x : ℂ))‖ ≤ 2 / lam := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp; positivity
  have hmono_case : ∀ {ψ ψ' ψ'' : ℝ → ℝ},
      (∀ x ∈ Set.Icc a b, HasDerivAt ψ (ψ' x) x) →
      (∀ x ∈ Set.Icc a b, HasDerivAt ψ' (ψ'' x) x) →
      ContinuousOn ψ'' (Set.Icc a b) →
      (∀ x ∈ Set.Icc a b, lam ≤ |ψ' x|) →
      MonotoneOn ψ' (Set.Icc a b) →
      ‖∫ x in a..b, Complex.exp (Complex.I * (ψ x : ℂ))‖ ≤ 2 / lam := by
    intro ψ ψ' ψ'' hψ hψ' hψ'' hψlb hψm
    have hnn : ∀ x ∈ Set.Icc a b, 0 ≤ ψ'' x :=
      deriv_nonneg_of_monotoneOn hlt hψm hψ' hψ''
    have hψ'_cont : ContinuousOn ψ' (Set.Icc a b) := fun x hx => (hψ' x hx).continuousAt.continuousWithinAt
    rcases const_sign_of_abs_ge hlam hψ'_cont hψlb with hpos | hneg
    · exact van_der_corput_first_pos_mono hab hlam hψ hψ' hψ'' hpos hnn
    · -- Flip variable t ↦ -t on [-b, -a]: η(t) = ψ(-t), η'(t) = -ψ'(-t) ≥ lam, η''(t) = ψ''(-t) ≥ 0
      let η : ℝ → ℝ := fun t => ψ (-t)
      let η' : ℝ → ℝ := fun t => -ψ' (-t)
      let η'' : ℝ → ℝ := fun t => ψ'' (-t)
      have hmem : ∀ t ∈ Set.Icc (-b) (-a), -t ∈ Set.Icc a b := fun t ht =>
        ⟨by linarith [ht.2], by linarith [ht.1]⟩
      have hη : ∀ t ∈ Set.Icc (-b) (-a), HasDerivAt η (η' t) t := fun t ht => by
        simpa [η, η', Function.comp_def] using (hψ (-t) (hmem t ht)).comp t (hasDerivAt_neg t)
      have hη' : ∀ t ∈ Set.Icc (-b) (-a), HasDerivAt η' (η'' t) t := fun t ht => by
        simpa [η', η'', Function.comp_def, Pi.neg_def] using
          ((hψ' (-t) (hmem t ht)).comp t (hasDerivAt_neg t)).neg
      have hη'' : ContinuousOn η'' (Set.Icc (-b) (-a)) :=
        hψ''.comp continuous_neg.continuousOn hmem
      have hηlb : ∀ t ∈ Set.Icc (-b) (-a), lam ≤ η' t := fun t ht => by
        dsimp only [η']; linarith [hneg (-t) (hmem t ht)]
      have hηnn : ∀ t ∈ Set.Icc (-b) (-a), 0 ≤ η'' t := fun t ht => hnn (-t) (hmem t ht)
      have heq_int : ∫ t in (-b)..(-a), Complex.exp (Complex.I * (η t : ℂ)) =
          ∫ x in a..b, Complex.exp (Complex.I * (ψ x : ℂ)) := by
        simpa [η] using intervalIntegral.integral_comp_neg
          (f := fun x : ℝ => Complex.exp (Complex.I * (ψ x : ℂ))) (a := -b) (b := -a)
      rw [← heq_int]
      exact van_der_corput_first_pos_mono (neg_le_neg hab) hlam hη hη' hη'' hηlb hηnn
  rcases hmono with hm | ha
  · exact hmono_case hφ hφ' hφ''_cont hlb hm
  · have hφ_cont : ContinuousOn φ (Set.uIcc a b) := by
      rw [Set.uIcc_of_le hab]
      exact fun x hx => (hφ x hx).continuousAt.continuousWithinAt
    rw [← norm_intervalIntegral_exp_neg hφ_cont]
    exact hmono_case
      (fun x hx => (hφ x hx).neg)
      (fun x hx => (hφ' x hx).neg)
      hφ''_cont.neg
      (fun x hx => by simpa [abs_neg] using hlb x hx)
      (fun x hx y hy hxy => neg_le_neg (ha hx hy hxy))

/-- **1st-Derivative van der Corput Bound**:
if `φ` is `C^2` on `[a, b]` with `|φ'| ≥ λ > 0` and `φ'` monotone, then
`‖∫ x in a..b, exp(I * φ x)‖ ≤ 4 / λ`. -/
theorem van_der_corput_first {a b lam : ℝ} (hab : a ≤ b) (hlam : 0 < lam)
    {φ φ' φ'' : ℝ → ℝ}
    (hφ : ∀ x ∈ Set.Icc a b, HasDerivAt φ (φ' x) x)
    (hφ' : ∀ x ∈ Set.Icc a b, HasDerivAt φ' (φ'' x) x)
    (hφ''_cont : ContinuousOn φ'' (Set.Icc a b))
    (hlb : ∀ x ∈ Set.Icc a b, lam ≤ |φ' x|)
    (hmono : MonotoneOn φ' (Set.Icc a b) ∨ AntitoneOn φ' (Set.Icc a b)) :
    ‖∫ x in a..b, Complex.exp (Complex.I * (φ x : ℂ))‖ ≤ 4 / lam := by
  have h2 := van_der_corput_first_sharp hab hlam hφ hφ' hφ''_cont hlb hmono
  have h24 : 2 / lam ≤ 4 / lam := by
    rw [div_le_div_iff_of_pos_right hlam]; norm_num
  exact le_trans h2 h24

/-- **2nd-Derivative van der Corput Bound**:
if `φ` is `C^2` on `[a, b]` with `|φ''| ≥ λ > 0`, then
`‖∫ x in a..b, exp(I * φ x)‖ ≤ 8 / Real.sqrt λ`. -/
theorem van_der_corput_second {a b lam : ℝ} (hab : a ≤ b) (hlam : 0 < lam)
    {φ φ' φ'' : ℝ → ℝ}
    (hφ : ∀ x ∈ Set.Icc a b, HasDerivAt φ (φ' x) x)
    (hφ' : ∀ x ∈ Set.Icc a b, HasDerivAt φ' (φ'' x) x)
    (hφ''_cont : ContinuousOn φ'' (Set.Icc a b))
    (hlb : ∀ x ∈ Set.Icc a b, lam ≤ |φ'' x|) :
    ‖∫ x in a..b, Complex.exp (Complex.I * (φ x : ℂ))‖ ≤ 8 / Real.sqrt lam := by
  have hpos_case : ∀ {ψ ψ' ψ'' : ℝ → ℝ},
      (∀ x ∈ Set.Icc a b, HasDerivAt ψ (ψ' x) x) →
      (∀ x ∈ Set.Icc a b, HasDerivAt ψ' (ψ'' x) x) →
      ContinuousOn ψ'' (Set.Icc a b) →
      (∀ x ∈ Set.Icc a b, lam ≤ ψ'' x) →
      ‖∫ x in a..b, Complex.exp (Complex.I * (ψ x : ℂ))‖ ≤ 8 / Real.sqrt lam := by
    intro ψ ψ' ψ'' hψ hψ' hψ'' hψlb
    have hψ_cont : ContinuousOn ψ (Set.Icc a b) := fun x hx => (hψ x hx).continuousAt.continuousWithinAt
    have hψ'_cont : ContinuousOn ψ' (Set.Icc a b) := fun x hx => (hψ' x hx).continuousAt.continuousWithinAt
    have hψ'_mono : MonotoneOn ψ' (Set.Icc a b) := fun u hu v hv huv => by
      have h := mvt_lower_bound hψ' hψlb hu hv huv
      have hnn : 0 ≤ lam * (v - u) := mul_nonneg hlam.le (sub_nonneg.mpr huv)
      linarith
    have hint_sub : ∀ c d, a ≤ c → c ≤ d → d ≤ b →
        IntervalIntegrable (fun x : ℝ => Complex.exp (Complex.I * (ψ x : ℂ))) volume c d := by
      intro c d hac hcd hdb
      refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le hcd]
      exact Complex.continuous_exp.comp_continuousOn
        (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn
          (hψ_cont.mono (Set.Icc_subset_Icc hac hdb))))
    have hs_pos : 0 < Real.sqrt lam := Real.sqrt_pos.mpr hlam
    let δ : ℝ := (Real.sqrt lam)⁻¹
    have hδ_pos : 0 < δ := inv_pos.mpr hs_pos
    have hlamδ : lam * δ = Real.sqrt lam := by
      dsimp only [δ]
      conv_lhs => arg 1; rw [← Real.mul_self_sqrt hlam.le]
      rw [mul_assoc, mul_inv_cancel₀ hs_pos.ne', mul_one]
    have hwing : ∀ c d, a ≤ c → c ≤ d → d ≤ b → (∀ x ∈ Set.Icc c d, Real.sqrt lam ≤ |ψ' x|) →
        ‖∫ x in c..d, Complex.exp (Complex.I * (ψ x : ℂ))‖ ≤ 2 / Real.sqrt lam := by
      intro c d hac hcd hdb hcd_lb
      have hsub : Set.Icc c d ⊆ Set.Icc a b := Set.Icc_subset_Icc hac hdb
      exact van_der_corput_first_sharp hcd hs_pos
        (fun x hx => hψ x (hsub hx))
        (fun x hx => hψ' x (hsub hx))
        (hψ''.mono hsub) hcd_lb (Or.inl (hψ'_mono.mono hsub))
    by_cases ha0 : 0 ≤ ψ' a
    · let c := min b (a + δ)
      have hac : a ≤ c := le_min hab (by linarith)
      have hcb : c ≤ b := min_le_left _ _
      rw [← intervalIntegral.integral_add_adjacent_intervals (hint_sub a c le_rfl hac hcb)
            (hint_sub c b hac hcb le_rfl)]
      have h1 : ‖∫ x in a..c, Complex.exp (Complex.I * (ψ x : ℂ))‖ ≤ 1 / Real.sqrt lam := by
        calc ‖∫ x in a..c, Complex.exp (Complex.I * (ψ x : ℂ))‖ ≤ c - a :=
              norm_intervalIntegral_exp_le_sub hac ψ
          _ ≤ (a + δ) - a := by linarith [min_le_right b (a + δ)]
          _ = 1 / Real.sqrt lam := by dsimp only [δ]; ring
      have h2 : ‖∫ x in c..b, Complex.exp (Complex.I * (ψ x : ℂ))‖ ≤ 2 / Real.sqrt lam := by
        rcases eq_or_lt_of_le hcb with hcb_eq | hcb_lt
        · rw [hcb_eq, intervalIntegral.integral_same, norm_zero]; positivity
        · have hc_eq : c = a + δ := min_eq_right (le_of_lt (by
              have hlt : min b (a + δ) < b := hcb_lt
              rw [min_lt_iff] at hlt; exact hlt.resolve_left (lt_irrefl b)))
          refine hwing c b hac hcb le_rfl fun x hx => ?_
          have hmv := mvt_lower_bound hψ' hψlb ⟨le_rfl, hab⟩ ⟨le_trans hac hx.1, hx.2⟩
            (le_trans hac hx.1)
          have hge : Real.sqrt lam ≤ ψ' x := by
            have hxa : δ ≤ x - a := by linarith [hx.1, hc_eq]
            have := mul_le_mul_of_nonneg_left hxa hlam.le
            linarith
          exact le_trans hge (le_abs_self _)
      calc ‖(∫ x in a..c, _) + (∫ x in c..b, _)‖
          ≤ ‖∫ x in a..c, _‖ + ‖∫ x in c..b, _‖ := norm_add_le _ _
        _ ≤ 1 / Real.sqrt lam + 2 / Real.sqrt lam := add_le_add h1 h2
        _ ≤ 8 / Real.sqrt lam := by rw [← add_div, div_le_div_iff_of_pos_right hs_pos]; norm_num
    · push Not at ha0
      by_cases hb0 : ψ' b ≤ 0
      · let c := max a (b - δ)
        have hac : a ≤ c := le_max_left _ _
        have hcb : c ≤ b := max_le hab (by linarith)
        rw [← intervalIntegral.integral_add_adjacent_intervals (hint_sub a c le_rfl hac hcb)
              (hint_sub c b hac hcb le_rfl)]
        have h2 : ‖∫ x in c..b, Complex.exp (Complex.I * (ψ x : ℂ))‖ ≤ 1 / Real.sqrt lam := by
          calc ‖∫ x in c..b, Complex.exp (Complex.I * (ψ x : ℂ))‖ ≤ b - c :=
                norm_intervalIntegral_exp_le_sub hcb ψ
            _ ≤ b - (b - δ) := by linarith [le_max_right a (b - δ)]
            _ = 1 / Real.sqrt lam := by dsimp only [δ]; ring
        have h1 : ‖∫ x in a..c, Complex.exp (Complex.I * (ψ x : ℂ))‖ ≤ 2 / Real.sqrt lam := by
          rcases eq_or_lt_of_le hac with hac_eq | hac_lt
          · rw [← hac_eq, intervalIntegral.integral_same, norm_zero]; positivity
          · have hc_eq : c = b - δ := max_eq_right (le_of_lt (by
                have hlt : a < max a (b - δ) := hac_lt
                rw [lt_max_iff] at hlt; exact hlt.resolve_left (lt_irrefl a)))
            refine hwing a c le_rfl hac hcb fun x hx => ?_
            have hmv := mvt_lower_bound hψ' hψlb ⟨hx.1, le_trans hx.2 hcb⟩ ⟨hab, le_rfl⟩
              (le_trans hx.2 hcb)
            have hle : ψ' x ≤ -Real.sqrt lam := by
              have hbx : δ ≤ b - x := by linarith [hx.2, hc_eq]
              have := mul_le_mul_of_nonneg_left hbx hlam.le
              linarith
            exact le_trans (by linarith) (neg_le_abs _)
        calc ‖(∫ x in a..c, _) + (∫ x in c..b, _)‖
            ≤ ‖∫ x in a..c, _‖ + ‖∫ x in c..b, _‖ := norm_add_le _ _
          _ ≤ 2 / Real.sqrt lam + 1 / Real.sqrt lam := add_le_add h1 h2
          _ ≤ 8 / Real.sqrt lam := by rw [← add_div, div_le_div_iff_of_pos_right hs_pos]; norm_num
      · push Not at hb0
        obtain ⟨x₀, hx₀, hfx₀⟩ := intermediate_value_Icc hab hψ'_cont
          (show (0 : ℝ) ∈ Set.Icc (ψ' a) (ψ' b) by constructor <;> linarith)
        let c₁ := max a (x₀ - δ)
        let c₂ := min b (x₀ + δ)
        have hac₁ : a ≤ c₁ := le_max_left _ _
        have hc₁x₀ : c₁ ≤ x₀ := max_le hx₀.1 (by linarith)
        have hx₀c₂ : x₀ ≤ c₂ := le_min hx₀.2 (by linarith)
        have hc₁c₂ : c₁ ≤ c₂ := le_trans hc₁x₀ hx₀c₂
        have hc₂b : c₂ ≤ b := min_le_left _ _
        rw [← intervalIntegral.integral_add_adjacent_intervals
              (hint_sub a c₂ le_rfl (le_trans hac₁ hc₁c₂) hc₂b)
              (hint_sub c₂ b (le_trans hac₁ hc₁c₂) hc₂b le_rfl),
            ← intervalIntegral.integral_add_adjacent_intervals
              (hint_sub a c₁ le_rfl hac₁ (le_trans hc₁c₂ hc₂b))
              (hint_sub c₁ c₂ hac₁ hc₁c₂ hc₂b)]
        have hmid : ‖∫ x in c₁..c₂, Complex.exp (Complex.I * (ψ x : ℂ))‖ ≤ 2 / Real.sqrt lam := by
          calc ‖∫ x in c₁..c₂, Complex.exp (Complex.I * (ψ x : ℂ))‖ ≤ c₂ - c₁ :=
                norm_intervalIntegral_exp_le_sub hc₁c₂ ψ
            _ ≤ (x₀ + δ) - (x₀ - δ) := by
                linarith [min_le_right b (x₀ + δ), le_max_right a (x₀ - δ)]
            _ = 2 / Real.sqrt lam := by dsimp only [δ]; ring
        have hleft : ‖∫ x in a..c₁, Complex.exp (Complex.I * (ψ x : ℂ))‖ ≤ 2 / Real.sqrt lam := by
          rcases eq_or_lt_of_le hac₁ with hac₁_eq | hac₁_lt
          · rw [← hac₁_eq, intervalIntegral.integral_same, norm_zero]; positivity
          · have hc₁_eq : c₁ = x₀ - δ := max_eq_right (le_of_lt (by
                have hlt : a < max a (x₀ - δ) := hac₁_lt
                rw [lt_max_iff] at hlt; exact hlt.resolve_left (lt_irrefl a)))
            refine hwing a c₁ le_rfl hac₁ (le_trans hc₁c₂ hc₂b) fun x hx => ?_
            have hmv := mvt_lower_bound hψ' hψlb ⟨hx.1, le_trans hx.2 (le_trans hc₁c₂ hc₂b)⟩ hx₀
              (le_trans hx.2 hc₁x₀)
            have hle : ψ' x ≤ -Real.sqrt lam := by
              have hdx : δ ≤ x₀ - x := by linarith [hx.2, hc₁_eq]
              have := mul_le_mul_of_nonneg_left hdx hlam.le
              linarith
            exact le_trans (by linarith) (neg_le_abs _)
        have hright : ‖∫ x in c₂..b, Complex.exp (Complex.I * (ψ x : ℂ))‖ ≤ 2 / Real.sqrt lam := by
          rcases eq_or_lt_of_le hc₂b with hc₂b_eq | hc₂b_lt
          · rw [hc₂b_eq, intervalIntegral.integral_same, norm_zero]; positivity
          · have hc₂_eq : c₂ = x₀ + δ := min_eq_right (le_of_lt (by
                have hlt : min b (x₀ + δ) < b := hc₂b_lt
                rw [min_lt_iff] at hlt; exact hlt.resolve_left (lt_irrefl b)))
            refine hwing c₂ b (le_trans hac₁ hc₁c₂) hc₂b le_rfl fun x hx => ?_
            have hmv := mvt_lower_bound hψ' hψlb hx₀ ⟨le_trans (le_trans hac₁ hc₁c₂) hx.1, hx.2⟩
              (le_trans hx₀c₂ hx.1)
            have hge : Real.sqrt lam ≤ ψ' x := by
              have hdx : δ ≤ x - x₀ := by linarith [hx.1, hc₂_eq]
              have := mul_le_mul_of_nonneg_left hdx hlam.le
              linarith
            exact le_trans hge (le_abs_self _)
        calc ‖((∫ x in a..c₁, _) + (∫ x in c₁..c₂, _)) + (∫ x in c₂..b, _)‖
            ≤ ‖(∫ x in a..c₁, _) + (∫ x in c₁..c₂, _)‖ + ‖∫ x in c₂..b, _‖ := norm_add_le _ _
          _ ≤ (‖∫ x in a..c₁, _‖ + ‖∫ x in c₁..c₂, _‖) + ‖∫ x in c₂..b, _‖ := by
              linarith [norm_add_le (∫ x in a..c₁, Complex.exp (Complex.I * (ψ x : ℂ)))
                (∫ x in c₁..c₂, Complex.exp (Complex.I * (ψ x : ℂ)))]
          _ ≤ (2 / Real.sqrt lam + 2 / Real.sqrt lam) + 2 / Real.sqrt lam := by linarith
          _ ≤ 8 / Real.sqrt lam := by
              have : (2 / Real.sqrt lam + 2 / Real.sqrt lam) + 2 / Real.sqrt lam =
                  6 / Real.sqrt lam := by ring
              rw [this, div_le_div_iff_of_pos_right hs_pos]; norm_num
  rcases const_sign_of_abs_ge hlam hφ''_cont hlb with hpos | hneg
  · exact hpos_case hφ hφ' hφ''_cont hpos
  · have hφ_cont : ContinuousOn φ (Set.uIcc a b) := by
      rw [Set.uIcc_of_le hab]
      exact fun x hx => (hφ x hx).continuousAt.continuousWithinAt
    rw [← norm_intervalIntegral_exp_neg hφ_cont]
    exact hpos_case
      (fun x hx => (hφ x hx).neg)
      (fun x hx => (hφ' x hx).neg)
      hφ''_cont.neg
      (fun x hx => by linarith [hneg x hx])

/-- **3rd-Derivative van der Corput Bound**:
if `φ` is `C^3` on `[a, b]` with `|φ'''| ≥ λ > 0`, then
`‖∫ x in a..b, exp(I * φ x)‖ ≤ 18 * λ ^ (-(1 : ℝ) / 3)`. -/
theorem van_der_corput_third {a b lam : ℝ} (hab : a ≤ b) (hlam : 0 < lam)
    {φ φ' φ'' φ''' : ℝ → ℝ}
    (hφ : ∀ x ∈ Set.Icc a b, HasDerivAt φ (φ' x) x)
    (hφ' : ∀ x ∈ Set.Icc a b, HasDerivAt φ' (φ'' x) x)
    (hφ'' : ∀ x ∈ Set.Icc a b, HasDerivAt φ'' (φ''' x) x)
    (hφ'''_cont : ContinuousOn φ''' (Set.Icc a b))
    (hlb : ∀ x ∈ Set.Icc a b, lam ≤ |φ''' x|) :
    ‖∫ x in a..b, Complex.exp (Complex.I * (φ x : ℂ))‖ ≤ 18 * lam ^ (-(1 : ℝ) / 3) := by
  have hpos_case : ∀ {ψ ψ' ψ'' ψ''' : ℝ → ℝ},
      (∀ x ∈ Set.Icc a b, HasDerivAt ψ (ψ' x) x) →
      (∀ x ∈ Set.Icc a b, HasDerivAt ψ' (ψ'' x) x) →
      (∀ x ∈ Set.Icc a b, HasDerivAt ψ'' (ψ''' x) x) →
      ContinuousOn ψ''' (Set.Icc a b) →
      (∀ x ∈ Set.Icc a b, lam ≤ ψ''' x) →
      ‖∫ x in a..b, Complex.exp (Complex.I * (ψ x : ℂ))‖ ≤ 18 * lam ^ (-(1 : ℝ) / 3) := by
    intro ψ ψ' ψ'' ψ''' hψ hψ' hψ'' _ hψlb
    have hψ_cont : ContinuousOn ψ (Set.Icc a b) := fun x hx => (hψ x hx).continuousAt.continuousWithinAt
    have hψ''_cont : ContinuousOn ψ'' (Set.Icc a b) := fun x hx => (hψ'' x hx).continuousAt.continuousWithinAt
    have hint_sub : ∀ c d, a ≤ c → c ≤ d → d ≤ b →
        IntervalIntegrable (fun x : ℝ => Complex.exp (Complex.I * (ψ x : ℂ))) volume c d := by
      intro c d hac hcd hdb
      refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le hcd]
      exact Complex.continuous_exp.comp_continuousOn
        (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn
          (hψ_cont.mono (Set.Icc_subset_Icc hac hdb))))
    let δ : ℝ := lam ^ (-(1 : ℝ) / 3)
    have hδ_pos : 0 < δ := Real.rpow_pos_of_pos hlam _
    have hlamδ : lam * δ = lam ^ ((2 : ℝ) / 3) := by
      dsimp only [δ]
      conv_lhs => arg 1; rw [← Real.rpow_one lam]
      rw [← Real.rpow_add hlam]
      congr 1; norm_num
    have hsqrt_lamδ : 8 / Real.sqrt (lam * δ) = 8 * δ := by
      rw [hlamδ, Real.sqrt_eq_rpow, ← Real.rpow_mul hlam.le]
      have hexp : ((2 : ℝ) / 3) * ((1 : ℝ) / 2) = (1 : ℝ) / 3 := by norm_num
      rw [hexp, div_eq_mul_inv, ← Real.rpow_neg hlam.le]
      congr 1; dsimp only [δ]; congr 1; ring
    have hwing : ∀ c d, a ≤ c → c ≤ d → d ≤ b → (∀ x ∈ Set.Icc c d, lam * δ ≤ |ψ'' x|) →
        ‖∫ x in c..d, Complex.exp (Complex.I * (ψ x : ℂ))‖ ≤ 8 * δ := by
      intro c d hac hcd hdb hcd_lb
      have hsub : Set.Icc c d ⊆ Set.Icc a b := Set.Icc_subset_Icc hac hdb
      have h2 := van_der_corput_second hcd (mul_pos hlam hδ_pos)
        (fun x hx => hψ x (hsub hx))
        (fun x hx => hψ' x (hsub hx))
        (hψ''_cont.mono hsub) hcd_lb
      rwa [hsqrt_lamδ] at h2
    by_cases ha0 : 0 ≤ ψ'' a
    · let c := min b (a + δ)
      have hac : a ≤ c := le_min hab (by linarith)
      have hcb : c ≤ b := min_le_left _ _
      rw [← intervalIntegral.integral_add_adjacent_intervals (hint_sub a c le_rfl hac hcb)
            (hint_sub c b hac hcb le_rfl)]
      have h1 : ‖∫ x in a..c, Complex.exp (Complex.I * (ψ x : ℂ))‖ ≤ δ :=
        le_trans (norm_intervalIntegral_exp_le_sub hac ψ) (by linarith [min_le_right b (a + δ)])
      have h2 : ‖∫ x in c..b, Complex.exp (Complex.I * (ψ x : ℂ))‖ ≤ 8 * δ := by
        rcases eq_or_lt_of_le hcb with hcb_eq | hcb_lt
        · rw [hcb_eq, intervalIntegral.integral_same, norm_zero]; positivity
        · have hc_eq : c = a + δ := min_eq_right (le_of_lt (by
              have hlt : min b (a + δ) < b := hcb_lt
              rw [min_lt_iff] at hlt; exact hlt.resolve_left (lt_irrefl b)))
          refine hwing c b hac hcb le_rfl fun x hx => ?_
          have hmv := mvt_lower_bound hψ'' hψlb ⟨le_rfl, hab⟩ ⟨le_trans hac hx.1, hx.2⟩
            (le_trans hac hx.1)
          have hge : lam * δ ≤ ψ'' x := by
            have := mul_le_mul_of_nonneg_left (show δ ≤ x - a by linarith [hx.1, hc_eq]) hlam.le
            linarith
          exact le_trans hge (le_abs_self _)
      calc ‖(∫ x in a..c, _) + (∫ x in c..b, _)‖
          ≤ ‖∫ x in a..c, _‖ + ‖∫ x in c..b, _‖ := norm_add_le _ _
        _ ≤ δ + 8 * δ := add_le_add h1 h2
        _ ≤ 18 * δ := by linarith
    · push Not at ha0
      by_cases hb0 : ψ'' b ≤ 0
      · let c := max a (b - δ)
        have hac : a ≤ c := le_max_left _ _
        have hcb : c ≤ b := max_le hab (by linarith)
        rw [← intervalIntegral.integral_add_adjacent_intervals (hint_sub a c le_rfl hac hcb)
              (hint_sub c b hac hcb le_rfl)]
        have h2 : ‖∫ x in c..b, Complex.exp (Complex.I * (ψ x : ℂ))‖ ≤ δ :=
          le_trans (norm_intervalIntegral_exp_le_sub hcb ψ) (by linarith [le_max_right a (b - δ)])
        have h1 : ‖∫ x in a..c, Complex.exp (Complex.I * (ψ x : ℂ))‖ ≤ 8 * δ := by
          rcases eq_or_lt_of_le hac with hac_eq | hac_lt
          · rw [← hac_eq, intervalIntegral.integral_same, norm_zero]; positivity
          · have hc_eq : c = b - δ := max_eq_right (le_of_lt (by
                have hlt : a < max a (b - δ) := hac_lt
                rw [lt_max_iff] at hlt; exact hlt.resolve_left (lt_irrefl a)))
            refine hwing a c le_rfl hac hcb fun x hx => ?_
            have hmv := mvt_lower_bound hψ'' hψlb ⟨hx.1, le_trans hx.2 hcb⟩ ⟨hab, le_rfl⟩
              (le_trans hx.2 hcb)
            have hle : ψ'' x ≤ -(lam * δ) := by
              have := mul_le_mul_of_nonneg_left (show δ ≤ b - x by linarith [hx.2, hc_eq]) hlam.le
              linarith
            exact le_trans (by linarith) (neg_le_abs _)
        calc ‖(∫ x in a..c, _) + (∫ x in c..b, _)‖
            ≤ ‖∫ x in a..c, _‖ + ‖∫ x in c..b, _‖ := norm_add_le _ _
          _ ≤ 8 * δ + δ := add_le_add h1 h2
          _ ≤ 18 * δ := by linarith
      · push Not at hb0
        obtain ⟨x₀, hx₀, hfx₀⟩ := intermediate_value_Icc hab hψ''_cont
          (show (0 : ℝ) ∈ Set.Icc (ψ'' a) (ψ'' b) by constructor <;> linarith)
        let c₁ := max a (x₀ - δ)
        let c₂ := min b (x₀ + δ)
        have hac₁ : a ≤ c₁ := le_max_left _ _
        have hc₁x₀ : c₁ ≤ x₀ := max_le hx₀.1 (by linarith)
        have hx₀c₂ : x₀ ≤ c₂ := le_min hx₀.2 (by linarith)
        have hc₁c₂ : c₁ ≤ c₂ := le_trans hc₁x₀ hx₀c₂
        have hc₂b : c₂ ≤ b := min_le_left _ _
        rw [← intervalIntegral.integral_add_adjacent_intervals
              (hint_sub a c₂ le_rfl (le_trans hac₁ hc₁c₂) hc₂b)
              (hint_sub c₂ b (le_trans hac₁ hc₁c₂) hc₂b le_rfl),
            ← intervalIntegral.integral_add_adjacent_intervals
              (hint_sub a c₁ le_rfl hac₁ (le_trans hc₁c₂ hc₂b))
              (hint_sub c₁ c₂ hac₁ hc₁c₂ hc₂b)]
        have hmid : ‖∫ x in c₁..c₂, Complex.exp (Complex.I * (ψ x : ℂ))‖ ≤ 2 * δ :=
          le_trans (norm_intervalIntegral_exp_le_sub hc₁c₂ ψ)
            (by linarith [min_le_right b (x₀ + δ), le_max_right a (x₀ - δ)])
        have hleft : ‖∫ x in a..c₁, Complex.exp (Complex.I * (ψ x : ℂ))‖ ≤ 8 * δ := by
          rcases eq_or_lt_of_le hac₁ with hac₁_eq | hac₁_lt
          · rw [← hac₁_eq, intervalIntegral.integral_same, norm_zero]; positivity
          · have hc₁_eq : c₁ = x₀ - δ := max_eq_right (le_of_lt (by
                have hlt : a < max a (x₀ - δ) := hac₁_lt
                rw [lt_max_iff] at hlt; exact hlt.resolve_left (lt_irrefl a)))
            refine hwing a c₁ le_rfl hac₁ (le_trans hc₁c₂ hc₂b) fun x hx => ?_
            have hmv := mvt_lower_bound hψ'' hψlb ⟨hx.1, le_trans hx.2 (le_trans hc₁c₂ hc₂b)⟩ hx₀
              (le_trans hx.2 hc₁x₀)
            have hle : ψ'' x ≤ -(lam * δ) := by
              have := mul_le_mul_of_nonneg_left (show δ ≤ x₀ - x by linarith [hx.2, hc₁_eq]) hlam.le
              linarith
            exact le_trans (by linarith) (neg_le_abs _)
        have hright : ‖∫ x in c₂..b, Complex.exp (Complex.I * (ψ x : ℂ))‖ ≤ 8 * δ := by
          rcases eq_or_lt_of_le hc₂b with hc₂b_eq | hc₂b_lt
          · rw [hc₂b_eq, intervalIntegral.integral_same, norm_zero]; positivity
          · have hc₂_eq : c₂ = x₀ + δ := min_eq_right (le_of_lt (by
                have hlt : min b (x₀ + δ) < b := hc₂b_lt
                rw [min_lt_iff] at hlt; exact hlt.resolve_left (lt_irrefl b)))
            refine hwing c₂ b (le_trans hac₁ hc₁c₂) hc₂b le_rfl fun x hx => ?_
            have hmv := mvt_lower_bound hψ'' hψlb hx₀ ⟨le_trans (le_trans hac₁ hc₁c₂) hx.1, hx.2⟩
              (le_trans hx₀c₂ hx.1)
            have hge : lam * δ ≤ ψ'' x := by
              have := mul_le_mul_of_nonneg_left (show δ ≤ x - x₀ by linarith [hx.1, hc₂_eq]) hlam.le
              linarith
            exact le_trans hge (le_abs_self _)
        calc ‖((∫ x in a..c₁, _) + (∫ x in c₁..c₂, _)) + (∫ x in c₂..b, _)‖
            ≤ ‖(∫ x in a..c₁, _) + (∫ x in c₁..c₂, _)‖ + ‖∫ x in c₂..b, _‖ := norm_add_le _ _
          _ ≤ (‖∫ x in a..c₁, _‖ + ‖∫ x in c₁..c₂, _‖) + ‖∫ x in c₂..b, _‖ := by
              linarith [norm_add_le (∫ x in a..c₁, Complex.exp (Complex.I * (ψ x : ℂ)))
                (∫ x in c₁..c₂, Complex.exp (Complex.I * (ψ x : ℂ)))]
          _ ≤ (8 * δ + 2 * δ) + 8 * δ := by linarith
          _ = 18 * δ := by ring
  rcases const_sign_of_abs_ge hlam hφ'''_cont hlb with hpos | hneg
  · exact hpos_case hφ hφ' hφ'' hφ'''_cont hpos
  · have hφ_cont : ContinuousOn φ (Set.uIcc a b) := by
      rw [Set.uIcc_of_le hab]
      exact fun x hx => (hφ x hx).continuousAt.continuousWithinAt
    rw [← norm_intervalIntegral_exp_neg hφ_cont]
    exact hpos_case
      (fun x hx => (hφ x hx).neg)
      (fun x hx => (hφ' x hx).neg)
      (fun x hx => (hφ'' x hx).neg)
      hφ'''_cont.neg
      (fun x hx => by linarith [hneg x hx])

/-!
## Section 4: 1D Lattice Bessel Integral `bessel1D`, Decay Bounds & 3D Fourier Identity
-/

/-- 1D lattice Bessel integral `b_m(s) = (2π)⁻¹ ∫_{-π}^π exp(i (m θ - 2 s cos θ)) dθ`.
-/
def bessel1D (m : ℤ) (s : ℝ) : ℂ :=
  (2 * Real.pi : ℂ)⁻¹ *
    ∫ θ in (-Real.pi)..Real.pi, Complex.exp (Complex.I * ((m : ℂ) * θ - 2 * s * Real.cos θ))

/-- Uniform trivial bound `‖bessel1D m s‖ ≤ 1`. -/
theorem bessel1D_abs_le_one (m : ℤ) (s : ℝ) : ‖bessel1D m s‖ ≤ 1 := by
  unfold bessel1D
  have hpi : 0 < Real.pi := Real.pi_pos
  have hlen : -Real.pi ≤ Real.pi := by linarith
  have hnorm_pref : ‖(2 * Real.pi : ℂ)⁻¹‖ = (2 * Real.pi)⁻¹ := by
    rw [norm_inv, show (2 * Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  have hint : ‖∫ θ in (-Real.pi)..Real.pi,
      Complex.exp (Complex.I * ((m : ℂ) * θ - 2 * s * Real.cos θ))‖ ≤ 2 * Real.pi := by
    have h := norm_intervalIntegral_exp_le_sub hlen (fun θ => (m : ℝ) * θ - 2 * s * Real.cos θ)
    have heq : (fun θ : ℝ => Complex.exp (Complex.I * ((m : ℂ) * θ - 2 * s * Real.cos θ))) =
        fun θ : ℝ => Complex.exp (Complex.I * (((m : ℝ) * θ - 2 * s * Real.cos θ : ℝ) : ℂ)) := by
      ext θ; push_cast; rfl
    rw [heq]; linarith
  rw [norm_mul, hnorm_pref]
  calc (2 * Real.pi)⁻¹ * ‖∫ θ in (-Real.pi)..Real.pi,
          Complex.exp (Complex.I * ((m : ℂ) * θ - 2 * s * Real.cos θ))‖
      ≤ (2 * Real.pi)⁻¹ * (2 * Real.pi) := mul_le_mul_of_nonneg_left hint (by positivity)
    _ = 1 := inv_mul_cancel₀ (by positivity)

/-- Parity symmetry in the lattice index: `bessel1D (-m) s = bessel1D m s`. -/
theorem bessel1D_neg_m (m : ℤ) (s : ℝ) : bessel1D (-m) s = bessel1D m s := by
  unfold bessel1D
  congr 1
  have h := intervalIntegral.integral_comp_neg
    (f := fun θ : ℝ => Complex.exp (Complex.I * ((m : ℂ) * θ - 2 * s * Real.cos θ)))
    (a := -Real.pi) (b := Real.pi)
  rw [neg_neg] at h
  rw [← h]
  refine intervalIntegral.integral_congr fun θ _ => ?_
  simp only [Int.cast_neg, Complex.ofReal_neg, Real.cos_neg]
  congr 2; ring

/-- Complex conjugation symmetry: `conj (bessel1D m s) = bessel1D m (-s)`. -/
theorem bessel1D_conj_symm (m : ℤ) (s : ℝ) :
    starRingEnd ℂ (bessel1D m s) = bessel1D m (-s) := by
  unfold bessel1D
  rw [map_mul, map_inv₀]
  have hpiC : starRingEnd ℂ (2 * Real.pi : ℂ) = (2 * Real.pi : ℂ) := by
    rw [show (2 * Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl, Complex.conj_ofReal]
  rw [hpiC]
  congr 1
  have hint : IntervalIntegrable
      (fun θ : ℝ => Complex.exp (Complex.I * ((m : ℂ) * θ - 2 * s * Real.cos θ)))
      volume (-Real.pi) Real.pi := by
    refine Continuous.intervalIntegrable ?_ _ _
    fun_prop
  have hconj := (ContinuousLinearMap.intervalIntegral_comp_comm Complex.conjCLE.toContinuousLinearMap hint).symm
  change Complex.conjCLE.toContinuousLinearMap _ = _
  rw [hconj]
  have hcomp := intervalIntegral.integral_comp_neg
    (f := fun θ : ℝ => Complex.exp (Complex.I * ((m : ℂ) * θ - 2 * ((-s : ℝ) : ℂ) * Real.cos θ)))
    (a := -Real.pi) (b := Real.pi)
  rw [neg_neg] at hcomp
  rw [← hcomp]
  refine intervalIntegral.integral_congr fun θ _ => ?_
  change starRingEnd ℂ (Complex.exp (Complex.I * ((m : ℂ) * θ - 2 * s * Real.cos θ))) = _
  rw [← Complex.exp_conj, map_mul, Complex.conj_I, map_sub, map_mul, map_mul, map_mul,
    Complex.conj_ofReal, Complex.conj_ofReal, Complex.conj_ofReal,
    show starRingEnd ℂ (m : ℂ) = (m : ℂ) from by rw [← Complex.ofReal_intCast, Complex.conj_ofReal],
    show starRingEnd ℂ (2 : ℂ) = (2 : ℂ) from by rw [← Complex.ofReal_ofNat, Complex.conj_ofReal],
    Real.cos_neg, Complex.ofReal_neg, Complex.ofReal_neg]
  congr 1; ring

private lemma cos_ge_half_of_Icc {θ : ℝ} (hθ : θ ∈ Set.Icc (-(Real.pi / 3)) (Real.pi / 3)) :
    (1 / 2 : ℝ) ≤ Real.cos θ := by
  have habs : |θ| ≤ Real.pi / 3 := abs_le.mpr hθ
  have h := Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg θ) (by linarith [Real.pi_pos]) habs
  rw [Real.cos_pi_div_three, Real.cos_abs] at h
  exact h

private lemma cos_le_neg_half_of_Icc_pos {θ : ℝ} (hθ : θ ∈ Set.Icc (2 * Real.pi / 3) Real.pi) :
    Real.cos θ ≤ -(1 / 2 : ℝ) := by
  have h := Real.cos_le_cos_of_nonneg_of_le_pi (by linarith [Real.pi_pos]) hθ.2 hθ.1
  have hcos : Real.cos (2 * Real.pi / 3) = -(1 / 2 : ℝ) := by
    rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub, Real.cos_pi_div_three]
  linarith

private lemma cos_le_neg_half_of_Icc_neg {θ : ℝ} (hθ : θ ∈ Set.Icc (-Real.pi) (-(2 * Real.pi / 3))) :
    Real.cos θ ≤ -(1 / 2 : ℝ) := by
  rw [← Real.cos_neg]
  exact cos_le_neg_half_of_Icc_pos ⟨by linarith [hθ.2], by linarith [hθ.1]⟩

private lemma sin_ge_half_of_Icc_pos {θ : ℝ} (hθ : θ ∈ Set.Icc (Real.pi / 3) (2 * Real.pi / 3)) :
    (1 / 2 : ℝ) ≤ Real.sin θ := by
  have hsq3 : (1 / 2 : ℝ) ≤ Real.sqrt 3 / 2 := by
    have : (1 : ℝ) ≤ Real.sqrt 3 := by
      rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
    linarith
  rcases le_total θ (Real.pi / 2) with hle | hge
  · have h := Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) hle hθ.1
    rw [Real.sin_pi_div_three] at h; linarith
  · have h := Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos])
      (show Real.pi - θ ≤ Real.pi / 2 by linarith) (show Real.pi / 3 ≤ Real.pi - θ by linarith [hθ.2])
    rw [Real.sin_pi_sub, Real.sin_pi_div_three] at h; linarith

private lemma sin_le_neg_half_of_Icc_neg {θ : ℝ} (hθ : θ ∈ Set.Icc (-(2 * Real.pi / 3)) (-(Real.pi / 3))) :
    Real.sin θ ≤ -(1 / 2 : ℝ) := by
  have h := sin_ge_half_of_Icc_pos (θ := -θ) ⟨by linarith [hθ.2], by linarith [hθ.1]⟩
  rw [Real.sin_neg] at h; linarith

private lemma bessel_phase_derivs (m : ℤ) (s : ℝ) :
    let φ : ℝ → ℝ := fun θ => (m : ℝ) * θ - 2 * s * Real.cos θ
    let φ' : ℝ → ℝ := fun θ => (m : ℝ) + 2 * s * Real.sin θ
    let φ'' : ℝ → ℝ := fun θ => 2 * s * Real.cos θ
    let φ''' : ℝ → ℝ := fun θ => -(2 * s * Real.sin θ)
    (∀ θ, HasDerivAt φ (φ' θ) θ) ∧ (∀ θ, HasDerivAt φ' (φ'' θ) θ) ∧
      (∀ θ, HasDerivAt φ'' (φ''' θ) θ) := by
  refine ⟨fun θ => ?_, fun θ => ?_, fun θ => ?_⟩
  · have h1 : HasDerivAt (fun t : ℝ => (m : ℝ) * t) (m : ℝ) θ := by
      simpa using (hasDerivAt_id θ).const_mul (m : ℝ)
    have h2 : HasDerivAt (fun t : ℝ => 2 * s * Real.cos t) (2 * s * (-Real.sin θ)) θ :=
      (Real.hasDerivAt_cos θ).const_mul (2 * s)
    convert h1.sub h2 using 1; ring
  · have h2 : HasDerivAt (fun t : ℝ => 2 * s * Real.sin t) (2 * s * Real.cos θ) θ :=
      (Real.hasDerivAt_sin θ).const_mul (2 * s)
    simpa using h2.const_add (m : ℝ)
  · convert (Real.hasDerivAt_cos θ).const_mul (2 * s) using 1; ring

/-- **Zero-Mode Bessel Decay**:
`‖bessel1D 0 s‖ ≤ 10 * (1 + s) ^ (-(1 : ℝ) / 2)` for all `s ≥ 0`. -/
theorem bessel1D_zero_decay (s : ℝ) (hs : 0 ≤ s) :
    ‖bessel1D 0 s‖ ≤ 10 * (1 + s) ^ (-(1 : ℝ) / 2) := by
  have h1s : 0 < 1 + s := by linarith
  by_cases hs1 : s ≤ 1
  · have hpow : (2 : ℝ) ^ (-(1 : ℝ) / 2) ≤ (1 + s) ^ (-(1 : ℝ) / 2) :=
      Real.rpow_le_rpow_of_nonpos h1s (by linarith) (by norm_num)
    have h10 : 1 ≤ 10 * (2 : ℝ) ^ (-(1 : ℝ) / 2) := by
      rw [show (-(1 : ℝ) / 2) = -((1 : ℝ) / 2) by ring, Real.rpow_neg (by norm_num),
        ← Real.sqrt_eq_rpow]
      have hsq : Real.sqrt 2 ≤ 10 := by
        rw [Real.sqrt_le_left (by norm_num)]; norm_num
      have hpos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
      rw [← div_eq_mul_inv, one_le_div hpos]; exact hsq
    calc ‖bessel1D 0 s‖ ≤ 1 := bessel1D_abs_le_one 0 s
      _ ≤ 10 * (2 : ℝ) ^ (-(1 : ℝ) / 2) := h10
      _ ≤ 10 * (1 + s) ^ (-(1 : ℝ) / 2) := mul_le_mul_of_nonneg_left hpow (by norm_num)
  · push Not at hs1
    have hs_pos : 0 < s := by linarith
    let φ : ℝ → ℝ := fun θ => (0 : ℤ) * θ - 2 * s * Real.cos θ
    let φ' : ℝ → ℝ := fun θ => (0 : ℤ) + 2 * s * Real.sin θ
    let φ'' : ℝ → ℝ := fun θ => 2 * s * Real.cos θ
    have hd := bessel_phase_derivs 0 s
    have hint : ∀ a b : ℝ, IntervalIntegrable (fun θ => Complex.exp (Complex.I * (φ θ : ℂ))) volume a b :=
      fun a b => (Complex.continuous_exp.comp
        (continuous_const.mul (Complex.continuous_ofReal.comp (by dsimp only [φ]; fun_prop)))).intervalIntegrable a b
    have hpi := Real.pi_pos
    have hsplit : ∫ θ in (-Real.pi)..Real.pi, Complex.exp (Complex.I * (φ θ : ℂ)) =
        (∫ θ in (-Real.pi)..(-(2 * Real.pi / 3)), Complex.exp (Complex.I * (φ θ : ℂ))) +
        (∫ θ in (-(2 * Real.pi / 3))..(-(Real.pi / 2)), Complex.exp (Complex.I * (φ θ : ℂ))) +
        (∫ θ in (-(Real.pi / 2))..(-(Real.pi / 3)), Complex.exp (Complex.I * (φ θ : ℂ))) +
        (∫ θ in (-(Real.pi / 3))..(Real.pi / 3), Complex.exp (Complex.I * (φ θ : ℂ))) +
        (∫ θ in (Real.pi / 3)..(Real.pi / 2), Complex.exp (Complex.I * (φ θ : ℂ))) +
        (∫ θ in (Real.pi / 2)..(2 * Real.pi / 3), Complex.exp (Complex.I * (φ θ : ℂ))) +
        (∫ θ in (2 * Real.pi / 3)..Real.pi, Complex.exp (Complex.I * (φ θ : ℂ))) := by
      simp only [intervalIntegral.integral_add_adjacent_intervals (hint _ _) (hint _ _)]
    have hsec : ∀ a b : ℝ, a ≤ b → (∀ θ ∈ Set.Icc a b, s ≤ |φ'' θ|) →
        ‖∫ θ in a..b, Complex.exp (Complex.I * (φ θ : ℂ))‖ ≤ 8 / Real.sqrt s :=
      fun a b hab hlb => van_der_corput_second hab hs_pos
        (fun θ _ => hd.1 θ) (fun θ _ => hd.2.1 θ) (by fun_prop) hlb
    have hfir : ∀ a b : ℝ, a ≤ b → (∀ θ ∈ Set.Icc a b, s ≤ |φ' θ|) →
        (MonotoneOn φ' (Set.Icc a b) ∨ AntitoneOn φ' (Set.Icc a b)) →
        ‖∫ θ in a..b, Complex.exp (Complex.I * (φ θ : ℂ))‖ ≤ 4 / Real.sqrt s := by
      intro a b hab hlb hmono
      have h4 := van_der_corput_first hab hs_pos (fun θ _ => hd.1 θ) (fun θ _ => hd.2.1 θ)
        (by fun_prop) hlb hmono
      have hsq_le : Real.sqrt s ≤ s := by
        have h1 : (1 : ℝ) ≤ Real.sqrt s := by rw [Real.le_sqrt (by norm_num) hs]; linarith
        nlinarith [Real.mul_self_sqrt hs]
      exact le_trans h4 (div_le_div_of_nonneg_left (by norm_num) (Real.sqrt_pos.mpr hs_pos) hsq_le)
    have hI1 : ‖∫ θ in (-Real.pi)..(-(2 * Real.pi / 3)), Complex.exp (Complex.I * (φ θ : ℂ))‖ ≤ 8 / Real.sqrt s :=
      hsec _ _ (by linarith) fun θ hθ => by
        dsimp only [φ'']
        have hc := cos_le_neg_half_of_Icc_neg hθ
        exact le_trans (by nlinarith) (neg_le_abs _)
    have hI4 : ‖∫ θ in (-(Real.pi / 3))..(Real.pi / 3), Complex.exp (Complex.I * (φ θ : ℂ))‖ ≤ 8 / Real.sqrt s :=
      hsec _ _ (by linarith) fun θ hθ => by
        dsimp only [φ'']
        have hc := cos_ge_half_of_Icc hθ
        exact le_trans (by nlinarith) (le_abs_self _)
    have hI7 : ‖∫ θ in (2 * Real.pi / 3)..Real.pi, Complex.exp (Complex.I * (φ θ : ℂ))‖ ≤ 8 / Real.sqrt s :=
      hsec _ _ (by linarith) fun θ hθ => by
        dsimp only [φ'']
        have hc := cos_le_neg_half_of_Icc_pos hθ
        exact le_trans (by nlinarith) (neg_le_abs _)
    have hI2 : ‖∫ θ in (-(2 * Real.pi / 3))..(-(Real.pi / 2)), Complex.exp (Complex.I * (φ θ : ℂ))‖ ≤ 4 / Real.sqrt s :=
      hfir _ _ (by linarith)
        (fun θ hθ => by
          dsimp only [φ']; simp only [Int.cast_zero, zero_add]
          have hsin := sin_le_neg_half_of_Icc_neg ⟨hθ.1, by linarith [hθ.2]⟩
          exact le_trans (by nlinarith) (neg_le_abs _))
        (Or.inr fun u hu v hv huv => by
          dsimp only [φ']; simp only [Int.cast_zero, zero_add]
          have h1 := Real.sin_le_sin_of_le_of_le_pi_div_two
            (show -(Real.pi / 2) ≤ u + Real.pi by linarith [hu.1])
            (show v + Real.pi ≤ Real.pi / 2 by linarith [hv.2]) (by linarith)
          rw [Real.sin_add_pi, Real.sin_add_pi] at h1
          nlinarith)
    have hI3 : ‖∫ θ in (-(Real.pi / 2))..(-(Real.pi / 3)), Complex.exp (Complex.I * (φ θ : ℂ))‖ ≤ 4 / Real.sqrt s :=
      hfir _ _ (by linarith)
        (fun θ hθ => by
          dsimp only [φ']; simp only [Int.cast_zero, zero_add]
          have hsin := sin_le_neg_half_of_Icc_neg ⟨by linarith [hθ.1], hθ.2⟩
          exact le_trans (by nlinarith) (neg_le_abs _))
        (Or.inl fun u hu v hv huv => by
          dsimp only [φ']; simp only [Int.cast_zero, zero_add]
          have hsin := Real.sin_le_sin_of_le_of_le_pi_div_two hu.1 (by linarith [hv.2]) huv
          nlinarith)
    have hI5 : ‖∫ θ in (Real.pi / 3)..(Real.pi / 2), Complex.exp (Complex.I * (φ θ : ℂ))‖ ≤ 4 / Real.sqrt s :=
      hfir _ _ (by linarith)
        (fun θ hθ => by
          dsimp only [φ']; simp only [Int.cast_zero, zero_add]
          have hsin := sin_ge_half_of_Icc_pos ⟨hθ.1, by linarith [hθ.2]⟩
          exact le_trans (by nlinarith) (le_abs_self _))
        (Or.inl fun u hu v hv huv => by
          dsimp only [φ']; simp only [Int.cast_zero, zero_add]
          have hsin := Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [hu.1]) hv.2 huv
          nlinarith)
    have hI6 : ‖∫ θ in (Real.pi / 2)..(2 * Real.pi / 3), Complex.exp (Complex.I * (φ θ : ℂ))‖ ≤ 4 / Real.sqrt s :=
      hfir _ _ (by linarith)
        (fun θ hθ => by
          dsimp only [φ']; simp only [Int.cast_zero, zero_add]
          have hsin := sin_ge_half_of_Icc_pos ⟨by linarith [hθ.1], hθ.2⟩
          exact le_trans (by nlinarith) (le_abs_self _))
        (Or.inr fun u hu v hv huv => by
          dsimp only [φ']; simp only [Int.cast_zero, zero_add]
          have hsin := Real.sin_le_sin_of_le_of_le_pi_div_two
            (show -(Real.pi / 2) ≤ Real.pi - v by linarith [hv.2])
            (show Real.pi - u ≤ Real.pi / 2 by linarith [hu.1]) (by linarith)
          rw [Real.sin_pi_sub, Real.sin_pi_sub] at hsin
          nlinarith)
    have htot : ‖∫ θ in (-Real.pi)..Real.pi, Complex.exp (Complex.I * (φ θ : ℂ))‖ ≤ 40 / Real.sqrt s := by
      rw [hsplit]
      have htri : ∀ a b c d e f g : ℂ,
          ‖a + b + c + d + e + f + g‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ + ‖d‖ + ‖e‖ + ‖f‖ + ‖g‖ := fun a b c d e f g => by
        linarith [norm_add_le (a + b + c + d + e + f) g, norm_add_le (a + b + c + d + e) f,
          norm_add_le (a + b + c + d) e, norm_add_le (a + b + c) d,
          norm_add_le (a + b) c, norm_add_le a b]
      refine le_trans (htri _ _ _ _ _ _ _) ?_
      have hr : 8 / Real.sqrt s + 4 / Real.sqrt s + 4 / Real.sqrt s + 8 / Real.sqrt s +
          4 / Real.sqrt s + 4 / Real.sqrt s + 8 / Real.sqrt s = 40 / Real.sqrt s := by ring
      linarith
    have heq_b : bessel1D 0 s = (2 * Real.pi : ℂ)⁻¹ *
        ∫ θ in (-Real.pi)..Real.pi, Complex.exp (Complex.I * (φ θ : ℂ)) := by
      unfold bessel1D; congr 1; refine intervalIntegral.integral_congr fun θ _ => ?_
      dsimp only [φ]; push_cast; rfl
    rw [heq_b, norm_mul]
    have hnorm_pref : ‖(2 * Real.pi : ℂ)⁻¹‖ = (2 * Real.pi)⁻¹ := by
      rw [norm_inv, show (2 * Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
    rw [hnorm_pref]
    have h2pi_gt : (6 : ℝ) < 2 * Real.pi := by linarith [Real.pi_gt_three]
    have hsqrt_cmp : (Real.sqrt s)⁻¹ ≤ Real.sqrt 2 * (1 + s) ^ (-(1 : ℝ) / 2) := by
      rw [show (-(1 : ℝ) / 2) = -((1 : ℝ) / 2) by ring, Real.rpow_neg h1s.le, ← Real.sqrt_eq_rpow]
      have hle2s : Real.sqrt (1 + s) ≤ Real.sqrt 2 * Real.sqrt s := by
        rw [← Real.sqrt_mul (by norm_num)]
        exact Real.sqrt_le_sqrt (by linarith)
      rw [← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ (Real.sqrt_pos.mpr hs_pos) (Real.sqrt_pos.mpr h1s)]
      linarith
    have hsqrt2_le : Real.sqrt 2 ≤ 3 / 2 := by
      rw [Real.sqrt_le_left (by norm_num)]; norm_num
    calc (2 * Real.pi)⁻¹ * ‖∫ θ in (-Real.pi)..Real.pi, Complex.exp (Complex.I * (φ θ : ℂ))‖
        ≤ (2 * Real.pi)⁻¹ * (40 / Real.sqrt s) := mul_le_mul_of_nonneg_left htot (by positivity)
      _ = (40 / (2 * Real.pi)) * (Real.sqrt s)⁻¹ := by ring
      _ ≤ (40 / 6) * (Real.sqrt 2 * (1 + s) ^ (-(1 : ℝ) / 2)) := by
          refine mul_le_mul (div_le_div_of_nonneg_left (by norm_num) (by norm_num) h2pi_gt.le)
            hsqrt_cmp (by positivity) (by positivity)
      _ ≤ 10 * (1 + s) ^ (-(1 : ℝ) / 2) := by
          have hnn : 0 ≤ (1 + s) ^ (-(1 : ℝ) / 2) := Real.rpow_nonneg h1s.le _
          have hcoef : (40 / 6 : ℝ) * Real.sqrt 2 ≤ 10 := by linarith
          calc (40 / 6) * (Real.sqrt 2 * (1 + s) ^ (-(1 : ℝ) / 2))
              = ((40 / 6) * Real.sqrt 2) * (1 + s) ^ (-(1 : ℝ) / 2) := by ring
            _ ≤ 10 * (1 + s) ^ (-(1 : ℝ) / 2) := mul_le_mul_of_nonneg_right hcoef hnn

/-- **Uniform-in-`m` Bessel Decay**:
`‖bessel1D m s‖ ≤ 20 * (1 + s) ^ (-(1 : ℝ) / 3)` for all `m : ℤ` and `s ≥ 0`. -/
theorem bessel1D_uniform_decay (m : ℤ) (s : ℝ) (hs : 0 ≤ s) :
    ‖bessel1D m s‖ ≤ 20 * (1 + s) ^ (-(1 : ℝ) / 3) := by
  have h1s : 0 < 1 + s := by linarith
  by_cases hs1 : s ≤ 1
  · have hpow : (2 : ℝ) ^ (-(1 : ℝ) / 3) ≤ (1 + s) ^ (-(1 : ℝ) / 3) :=
      Real.rpow_le_rpow_of_nonpos h1s (by linarith) (by norm_num)
    have h20 : 1 ≤ 20 * (2 : ℝ) ^ (-(1 : ℝ) / 3) := by
      have h2le : (2 : ℝ) ^ ((1 : ℝ) / 3) ≤ 2 := by
        calc (2 : ℝ) ^ ((1 : ℝ) / 3) ≤ (2 : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
          _ = 2 := Real.rpow_one 2
      rw [show (-(1 : ℝ) / 3) = -((1 : ℝ) / 3) by ring, Real.rpow_neg (by norm_num),
        ← div_eq_mul_inv, one_le_div (Real.rpow_pos_of_pos (by norm_num) _)]
      linarith
    calc ‖bessel1D m s‖ ≤ 1 := bessel1D_abs_le_one m s
      _ ≤ 20 * (2 : ℝ) ^ (-(1 : ℝ) / 3) := h20
      _ ≤ 20 * (1 + s) ^ (-(1 : ℝ) / 3) := mul_le_mul_of_nonneg_left hpow (by norm_num)
  · push Not at hs1
    have hs_pos : 0 < s := by linarith
    let φ : ℝ → ℝ := fun θ => (m : ℝ) * θ - 2 * s * Real.cos θ
    let φ' : ℝ → ℝ := fun θ => (m : ℝ) + 2 * s * Real.sin θ
    let φ'' : ℝ → ℝ := fun θ => 2 * s * Real.cos θ
    let φ''' : ℝ → ℝ := fun θ => -(2 * s * Real.sin θ)
    have hd := bessel_phase_derivs m s
    have hint : ∀ a b : ℝ, IntervalIntegrable (fun θ => Complex.exp (Complex.I * (φ θ : ℂ))) volume a b :=
      fun a b => (Complex.continuous_exp.comp
        (continuous_const.mul (Complex.continuous_ofReal.comp (by dsimp only [φ]; fun_prop)))).intervalIntegrable a b
    have hpi := Real.pi_pos
    have hsplit : ∫ θ in (-Real.pi)..Real.pi, Complex.exp (Complex.I * (φ θ : ℂ)) =
        (∫ θ in (-Real.pi)..(-(2 * Real.pi / 3)), Complex.exp (Complex.I * (φ θ : ℂ))) +
        (∫ θ in (-(2 * Real.pi / 3))..(-(Real.pi / 3)), Complex.exp (Complex.I * (φ θ : ℂ))) +
        (∫ θ in (-(Real.pi / 3))..(Real.pi / 3), Complex.exp (Complex.I * (φ θ : ℂ))) +
        (∫ θ in (Real.pi / 3)..(2 * Real.pi / 3), Complex.exp (Complex.I * (φ θ : ℂ))) +
        (∫ θ in (2 * Real.pi / 3)..Real.pi, Complex.exp (Complex.I * (φ θ : ℂ))) := by
      simp only [intervalIntegral.integral_add_adjacent_intervals (hint _ _) (hint _ _)]
    have hsec : ∀ a b : ℝ, a ≤ b → (∀ θ ∈ Set.Icc a b, s ≤ |φ'' θ|) →
        ‖∫ θ in a..b, Complex.exp (Complex.I * (φ θ : ℂ))‖ ≤ 8 * s ^ (-(1 : ℝ) / 3) := by
      intro a b hab hlb
      have h2 := van_der_corput_second hab hs_pos (fun θ _ => hd.1 θ) (fun θ _ => hd.2.1 θ)
        (by fun_prop) hlb
      have hcmp : (Real.sqrt s)⁻¹ ≤ s ^ (-(1 : ℝ) / 3) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hs]
        exact Real.rpow_le_rpow_of_exponent_le hs1.le (by norm_num)
      calc ‖∫ θ in a..b, Complex.exp (Complex.I * (φ θ : ℂ))‖ ≤ 8 / Real.sqrt s := h2
        _ = 8 * (Real.sqrt s)⁻¹ := by rw [div_eq_mul_inv]
        _ ≤ 8 * s ^ (-(1 : ℝ) / 3) := mul_le_mul_of_nonneg_left hcmp (by norm_num)
    have hthd : ∀ a b : ℝ, a ≤ b → (∀ θ ∈ Set.Icc a b, s ≤ |φ''' θ|) →
        ‖∫ θ in a..b, Complex.exp (Complex.I * (φ θ : ℂ))‖ ≤ 18 * s ^ (-(1 : ℝ) / 3) :=
      fun a b hab hlb => van_der_corput_third hab hs_pos
        (fun θ _ => hd.1 θ) (fun θ _ => hd.2.1 θ) (fun θ _ => hd.2.2 θ) (by fun_prop) hlb
    have hI1 : ‖∫ θ in (-Real.pi)..(-(2 * Real.pi / 3)), Complex.exp (Complex.I * (φ θ : ℂ))‖ ≤ 8 * s ^ (-(1 : ℝ) / 3) :=
      hsec _ _ (by linarith) fun θ hθ => by
        dsimp only [φ'']; exact le_trans (by nlinarith [cos_le_neg_half_of_Icc_neg hθ]) (neg_le_abs _)
    have hI2 : ‖∫ θ in (-(2 * Real.pi / 3))..(-(Real.pi / 3)), Complex.exp (Complex.I * (φ θ : ℂ))‖ ≤ 18 * s ^ (-(1 : ℝ) / 3) :=
      hthd _ _ (by linarith) fun θ hθ => by
        dsimp only [φ''']; exact le_trans (by nlinarith [sin_le_neg_half_of_Icc_neg hθ]) (le_abs_self _)
    have hI3 : ‖∫ θ in (-(Real.pi / 3))..(Real.pi / 3), Complex.exp (Complex.I * (φ θ : ℂ))‖ ≤ 8 * s ^ (-(1 : ℝ) / 3) :=
      hsec _ _ (by linarith) fun θ hθ => by
        dsimp only [φ'']; exact le_trans (by nlinarith [cos_ge_half_of_Icc hθ]) (le_abs_self _)
    have hI4 : ‖∫ θ in (Real.pi / 3)..(2 * Real.pi / 3), Complex.exp (Complex.I * (φ θ : ℂ))‖ ≤ 18 * s ^ (-(1 : ℝ) / 3) :=
      hthd _ _ (by linarith) fun θ hθ => by
        dsimp only [φ''']; exact le_trans (by nlinarith [sin_ge_half_of_Icc_pos hθ]) (neg_le_abs _)
    have hI5 : ‖∫ θ in (2 * Real.pi / 3)..Real.pi, Complex.exp (Complex.I * (φ θ : ℂ))‖ ≤ 8 * s ^ (-(1 : ℝ) / 3) :=
      hsec _ _ (by linarith) fun θ hθ => by
        dsimp only [φ'']; exact le_trans (by nlinarith [cos_le_neg_half_of_Icc_pos hθ]) (neg_le_abs _)
    have htot : ‖∫ θ in (-Real.pi)..Real.pi, Complex.exp (Complex.I * (φ θ : ℂ))‖ ≤
        60 * s ^ (-(1 : ℝ) / 3) := by
      rw [hsplit]
      have htri : ∀ a b c d e : ℂ, ‖a + b + c + d + e‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ + ‖d‖ + ‖e‖ := fun a b c d e => by
        linarith [norm_add_le (a + b + c + d) e, norm_add_le (a + b + c) d,
          norm_add_le (a + b) c, norm_add_le a b]
      refine le_trans (htri _ _ _ _ _) ?_
      linarith
    have heq_b : bessel1D m s = (2 * Real.pi : ℂ)⁻¹ *
        ∫ θ in (-Real.pi)..Real.pi, Complex.exp (Complex.I * (φ θ : ℂ)) := by
      unfold bessel1D; congr 1; refine intervalIntegral.integral_congr fun θ _ => ?_
      dsimp only [φ]; push_cast; rfl
    rw [heq_b, norm_mul]
    have hnorm_pref : ‖(2 * Real.pi : ℂ)⁻¹‖ = (2 * Real.pi)⁻¹ := by
      rw [norm_inv, show (2 * Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
    rw [hnorm_pref]
    have h2pi_gt : (6 : ℝ) < 2 * Real.pi := by linarith [Real.pi_gt_three]
    have hpow_cmp : s ^ (-(1 : ℝ) / 3) ≤ 2 * (1 + s) ^ (-(1 : ℝ) / 3) := by
      have h2s : (1 + s) ^ ((1 : ℝ) / 3) ≤ (2 * s) ^ ((1 : ℝ) / 3) :=
        Real.rpow_le_rpow h1s.le (by linarith) (by norm_num)
      have h2le : (2 : ℝ) ^ ((1 : ℝ) / 3) ≤ 2 := by
        calc (2 : ℝ) ^ ((1 : ℝ) / 3) ≤ (2 : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
          _ = 2 := Real.rpow_one 2
      have hmul : (1 + s) ^ ((1 : ℝ) / 3) ≤ 2 * s ^ ((1 : ℝ) / 3) := by
        rw [Real.mul_rpow (by norm_num) hs] at h2s
        exact le_trans h2s (mul_le_mul_of_nonneg_right h2le (Real.rpow_nonneg hs _))
      rw [show (-(1 : ℝ) / 3) = -((1 : ℝ) / 3) by ring, Real.rpow_neg hs, Real.rpow_neg h1s.le,
        ← div_eq_mul_inv, inv_eq_one_div,
        div_le_div_iff₀ (Real.rpow_pos_of_pos hs_pos _) (Real.rpow_pos_of_pos h1s _)]
      linarith
    calc (2 * Real.pi)⁻¹ * ‖∫ θ in (-Real.pi)..Real.pi, Complex.exp (Complex.I * (φ θ : ℂ))‖
        ≤ (2 * Real.pi)⁻¹ * (60 * s ^ (-(1 : ℝ) / 3)) := mul_le_mul_of_nonneg_left htot (by positivity)
      _ = (60 / (2 * Real.pi)) * s ^ (-(1 : ℝ) / 3) := by ring
      _ ≤ (60 / 6) * (2 * (1 + s) ^ (-(1 : ℝ) / 3)) :=
          mul_le_mul (div_le_div_of_nonneg_left (by norm_num) (by norm_num) h2pi_gt.le)
            hpow_cmp (Real.rpow_nonneg hs _) (by positivity)
      _ = 20 * (1 + s) ^ (-(1 : ℝ) / 3) := by ring

/-- One periodic integration by parts on `[-π, π]` against `exp(i (m θ - 2 s cos θ))`. -/
private lemma periodic_ibp_bessel (m : ℤ) (s : ℝ) {f f' : ℝ → ℝ}
    (hne : ∀ θ : ℝ, (m : ℝ) + 2 * s * Real.sin θ ≠ 0)
    (hper : f Real.pi = f (-Real.pi))
    (hderiv : ∀ θ : ℝ, HasDerivAt (fun t => f t / ((m : ℝ) + 2 * s * Real.sin t)) (f' θ) θ)
    (hf'_cont : Continuous f') :
    ∫ θ in (-Real.pi)..Real.pi,
        (f θ : ℂ) * Complex.exp (Complex.I * ((m : ℂ) * θ - 2 * s * Real.cos θ)) =
      Complex.I * ∫ θ in (-Real.pi)..Real.pi,
        (f' θ : ℂ) * Complex.exp (Complex.I * ((m : ℂ) * θ - 2 * s * Real.cos θ)) := by
  let φ : ℝ → ℝ := fun θ => (m : ℝ) * θ - 2 * s * Real.cos θ
  let φ' : ℝ → ℝ := fun θ => (m : ℝ) + 2 * s * Real.sin θ
  have hd := bessel_phase_derivs m s
  let u : ℝ → ℂ := fun θ => -Complex.I * ((f θ / φ' θ : ℝ) : ℂ)
  let u' : ℝ → ℂ := fun θ => -Complex.I * (f' θ : ℂ)
  let v : ℝ → ℂ := fun θ => Complex.exp (Complex.I * (φ θ : ℂ))
  let v' : ℝ → ℂ := fun θ => (Complex.I * (φ' θ : ℂ)) * v θ
  have hu_deriv : ∀ θ ∈ Set.uIcc (-Real.pi) Real.pi, HasDerivAt u (u' θ) θ := fun θ _ =>
    (hderiv θ).ofReal_comp.const_mul (-Complex.I)
  have hv_deriv : ∀ θ ∈ Set.uIcc (-Real.pi) Real.pi, HasDerivAt v (v' θ) θ := fun θ _ => by
    have h1 : HasDerivAt (fun t : ℝ => Complex.I * (φ t : ℂ)) (Complex.I * (φ' θ : ℂ)) θ :=
      (hd.1 θ).ofReal_comp.const_mul Complex.I
    simpa [v, v', mul_comm] using h1.cexp
  have hu'_int : IntervalIntegrable u' volume (-Real.pi) Real.pi :=
    (continuous_const.mul (Complex.continuous_ofReal.comp hf'_cont)).intervalIntegrable _ _
  have hv'_int : IntervalIntegrable v' volume (-Real.pi) Real.pi := by
    refine Continuous.intervalIntegrable ?_ _ _
    dsimp only [v', v, φ, φ']; fun_prop
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu_deriv hv_deriv hu'_int hv'_int
  have hbdry : u Real.pi * v Real.pi - u (-Real.pi) * v (-Real.pi) = 0 := by
    have hu_eq : u Real.pi = u (-Real.pi) := by
      simp [u, φ', hper]
    have hv_eq : v Real.pi = v (-Real.pi) := by
      dsimp only [v, φ]
      have harg : Complex.I * (((m : ℝ) * Real.pi - 2 * s * Real.cos Real.pi : ℝ) : ℂ) =
          Complex.I * (((m : ℝ) * (-Real.pi) - 2 * s * Real.cos (-Real.pi) : ℝ) : ℂ) +
            (m : ℤ) * (2 * Real.pi * Complex.I) := by
        rw [Real.cos_neg]; push_cast; ring
      rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    rw [hu_eq, hv_eq, sub_self]
  rw [hbdry, zero_sub] at hibp
  have hlhs : ∫ θ in (-Real.pi)..Real.pi, u θ * v' θ =
      ∫ θ in (-Real.pi)..Real.pi,
        (f θ : ℂ) * Complex.exp (Complex.I * ((m : ℂ) * θ - 2 * s * Real.cos θ)) := by
    refine intervalIntegral.integral_congr fun θ _ => ?_
    have hv_cast : v θ = Complex.exp (Complex.I * ((m : ℂ) * θ - 2 * s * Real.cos θ)) := by
      dsimp only [v, φ]; push_cast; rfl
    have hdiv : ((f θ / φ' θ : ℝ) : ℂ) * (φ' θ : ℂ) = (f θ : ℂ) := by
      rw [← Complex.ofReal_mul, div_mul_cancel₀ _ (hne θ)]
    dsimp only [u, v']
    calc -Complex.I * ((f θ / φ' θ : ℝ) : ℂ) * (Complex.I * (φ' θ : ℂ) * v θ)
        = (-Complex.I * Complex.I) * (((f θ / φ' θ : ℝ) : ℂ) * (φ' θ : ℂ)) * v θ := by ring
      _ = (f θ : ℂ) * v θ := by rw [hdiv]; simp
      _ = (f θ : ℂ) * Complex.exp (Complex.I * ((m : ℂ) * θ - 2 * s * Real.cos θ)) := by rw [hv_cast]
  have hrhs : -∫ θ in (-Real.pi)..Real.pi, u' θ * v θ =
      Complex.I * ∫ θ in (-Real.pi)..Real.pi,
        (f' θ : ℂ) * Complex.exp (Complex.I * ((m : ℂ) * θ - 2 * s * Real.cos θ)) := by
    have hfun : (fun θ : ℝ => u' θ * v θ) = fun θ : ℝ =>
        (-Complex.I) * ((f' θ : ℂ) * Complex.exp (Complex.I * ((m : ℂ) * θ - 2 * s * Real.cos θ))) := by
      ext θ
      dsimp only [u', v, φ]
      push_cast; ring
    rw [hfun, intervalIntegral.integral_const_mul]
    ring
  rw [← hlhs, hibp, hrhs]

/-- **Small-Time Bessel Spatial Tail**:
for `0 ≤ s` and `4 * s ≤ |m|`, 3 periodic integrations by parts on `[-π, π]` yield
`‖bessel1D m s‖ ≤ 1664 * (1 + |(m : ℝ)|) ^ (-3 : ℝ)`. -/
theorem bessel1D_small_time_tail (m : ℤ) (s : ℝ) (hs0 : 0 ≤ s) (hsm : 4 * s ≤ |(m : ℝ)|) :
    ‖bessel1D m s‖ ≤ 1664 * (1 + |(m : ℝ)|) ^ (-3 : ℝ) := by
  by_cases hm0 : m = 0
  · subst hm0
    simp only [Int.cast_zero, abs_zero, add_zero, Real.one_rpow, mul_one]
    exact le_trans (bessel1D_abs_le_one 0 s) (by norm_num)
  · have hm_ge1 : (1 : ℝ) ≤ |(m : ℝ)| := by
      have h1 : (1 : ℤ) ≤ |m| := Int.one_le_abs hm0
      exact_mod_cast h1
    have hm_pos : 0 < |(m : ℝ)| := by linarith
    let d : ℝ → ℝ := fun θ => (m : ℝ) + 2 * s * Real.sin θ
    let d1 : ℝ → ℝ := fun θ => 2 * s * Real.cos θ
    let d2 : ℝ → ℝ := fun θ => -(2 * s * Real.sin θ)
    let d3 : ℝ → ℝ := fun θ => -(2 * s * Real.cos θ)
    have hd_lb : ∀ θ : ℝ, |(m : ℝ)| / 2 ≤ |d θ| := fun θ => by
      have hsin : |2 * s * Real.sin θ| ≤ 2 * s := by
        rw [abs_mul, abs_of_nonneg (by linarith)]
        calc 2 * s * |Real.sin θ| ≤ 2 * s * 1 := mul_le_mul_of_nonneg_left (Real.abs_sin_le_one θ) (by linarith)
          _ = 2 * s := mul_one _
      have htri := abs_sub_abs_le_abs_sub (m : ℝ) (-(2 * s * Real.sin θ))
      rw [sub_neg_eq_add, abs_neg] at htri
      dsimp only [d]; linarith
    have hd_ne : ∀ θ : ℝ, d θ ≠ 0 := fun θ h => by
      have := hd_lb θ; rw [h, abs_zero] at this; linarith
    have hdd1 : ∀ θ, HasDerivAt d (d1 θ) θ := fun θ => by
      simpa [d, d1] using ((Real.hasDerivAt_sin θ).const_mul (2 * s)).const_add (m : ℝ)
    have hd1d2 : ∀ θ, HasDerivAt d1 (d2 θ) θ := fun θ => by
      convert (Real.hasDerivAt_cos θ).const_mul (2 * s) using 1; dsimp only [d2]; ring
    have hd2d3 : ∀ θ, HasDerivAt d2 (d3 θ) θ := fun θ =>
      ((Real.hasDerivAt_sin θ).const_mul (2 * s)).neg
    let f₀ : ℝ → ℝ := fun _ => 1
    let f₁ : ℝ → ℝ := fun θ => -d1 θ / d θ ^ 2
    let f₂ : ℝ → ℝ := fun θ => -d2 θ / d θ ^ 3 + 3 * d1 θ ^ 2 / d θ ^ 4
    let f₃ : ℝ → ℝ := fun θ =>
      -d3 θ / d θ ^ 4 + 10 * d1 θ * d2 θ / d θ ^ 5 - 15 * d1 θ ^ 3 / d θ ^ 6
    have hf01 : ∀ θ, HasDerivAt (fun t => f₀ t / d t) (f₁ θ) θ := fun θ => by
      have h := (hasDerivAt_const θ (1 : ℝ)).div (hdd1 θ) (hd_ne θ)
      convert h using 1; dsimp only [f₁]; ring
    have hf12 : ∀ θ, HasDerivAt (fun t => f₁ t / d t) (f₂ θ) θ := fun θ => by
      have heq : (fun t => f₁ t / d t) = fun t => -d1 t / d t ^ 3 := by
        ext t; dsimp only [f₁]; ring
      rw [heq]
      have hnum : HasDerivAt (fun t => -d1 t) (-d2 θ) θ := (hd1d2 θ).neg
      have hden : HasDerivAt (fun t => d t ^ 3) (3 * d θ ^ 2 * d1 θ) θ := by
        simpa [Function.comp_def, mul_comm, mul_assoc] using (hasDerivAt_pow 3 (d θ)).comp θ (hdd1 θ)
      have hdiv := hnum.div hden (pow_ne_zero 3 (hd_ne θ))
      convert hdiv using 1
      dsimp only [f₂]
      have hdn := hd_ne θ
      field_simp [hdn]; ring
    have hf23 : ∀ θ, HasDerivAt (fun t => f₂ t / d t) (f₃ θ) θ := fun θ => by
      have heq : (fun t => f₂ t / d t) = fun t => -d2 t / d t ^ 4 + 3 * d1 t ^ 2 / d t ^ 5 := by
        ext t; dsimp only [f₂]; field_simp [hd_ne t]
      rw [heq]
      have h1_num : HasDerivAt (fun t => -d2 t) (-d3 θ) θ := (hd2d3 θ).neg
      have h1_den : HasDerivAt (fun t => d t ^ 4) (4 * d θ ^ 3 * d1 θ) θ := by
        simpa [Function.comp_def, mul_comm, mul_assoc] using (hasDerivAt_pow 4 (d θ)).comp θ (hdd1 θ)
      have h1 := h1_num.div h1_den (pow_ne_zero 4 (hd_ne θ))
      have h2_num : HasDerivAt (fun t => 3 * d1 t ^ 2) (6 * d1 θ * d2 θ) θ := by
        have hsq : HasDerivAt (fun t => d1 t ^ 2) (2 * d1 θ * d2 θ) θ := by
          simpa [Function.comp_def, mul_comm, mul_assoc] using (hasDerivAt_pow 2 (d1 θ)).comp θ (hd1d2 θ)
        convert hsq.const_mul (3 : ℝ) using 1; ring
      have h2_den : HasDerivAt (fun t => d t ^ 5) (5 * d θ ^ 4 * d1 θ) θ := by
        simpa [Function.comp_def, mul_comm, mul_assoc] using (hasDerivAt_pow 5 (d θ)).comp θ (hdd1 θ)
      have h2 := h2_num.div h2_den (pow_ne_zero 5 (hd_ne θ))
      convert h1.add h2 using 1
      dsimp only [f₃]
      have hdn := hd_ne θ
      field_simp [hdn]; ring
    have hd_cont : Continuous d := by dsimp only [d]; fun_prop
    have hd1_cont : Continuous d1 := by dsimp only [d1]; fun_prop
    have hd2_cont : Continuous d2 := by dsimp only [d2]; fun_prop
    have hd3_cont : Continuous d3 := by dsimp only [d3]; fun_prop
    have hf1_cont : Continuous f₁ := (hd1_cont.neg).div (hd_cont.pow 2) fun θ => pow_ne_zero 2 (hd_ne θ)
    have hf2_cont : Continuous f₂ :=
      ((hd2_cont.neg).div (hd_cont.pow 3) fun θ => pow_ne_zero 3 (hd_ne θ)).add
        ((continuous_const.mul (hd1_cont.pow 2)).div (hd_cont.pow 4) fun θ => pow_ne_zero 4 (hd_ne θ))
    have hf3_cont : Continuous f₃ :=
      (((hd3_cont.neg).div (hd_cont.pow 4) fun θ => pow_ne_zero 4 (hd_ne θ)).add
        (((continuous_const.mul hd1_cont).mul hd2_cont).div (hd_cont.pow 5) fun θ => pow_ne_zero 5 (hd_ne θ))).sub
        ((continuous_const.mul (hd1_cont.pow 3)).div (hd_cont.pow 6) fun θ => pow_ne_zero 6 (hd_ne θ))
    have hibp1 := periodic_ibp_bessel m s hd_ne rfl hf01 hf1_cont
    have hibp2 := periodic_ibp_bessel m s hd_ne
      (by simp [f₁, d, d1, Real.sin_pi, Real.sin_neg, Real.cos_neg]) hf12 hf2_cont
    have hibp3 := periodic_ibp_bessel m s hd_ne
      (by simp [f₂, d, d1, d2, Real.sin_pi, Real.sin_neg, Real.cos_neg]) hf23 hf3_cont
    have hint_eq : ∫ θ in (-Real.pi)..Real.pi,
          Complex.exp (Complex.I * ((m : ℂ) * θ - 2 * s * Real.cos θ)) =
        Complex.I ^ 3 * ∫ θ in (-Real.pi)..Real.pi,
          (f₃ θ : ℂ) * Complex.exp (Complex.I * ((m : ℂ) * θ - 2 * s * Real.cos θ)) := by
      have h0 : ∫ θ in (-Real.pi)..Real.pi,
            Complex.exp (Complex.I * ((m : ℂ) * θ - 2 * s * Real.cos θ)) =
          ∫ θ in (-Real.pi)..Real.pi,
            (f₀ θ : ℂ) * Complex.exp (Complex.I * ((m : ℂ) * θ - 2 * s * Real.cos θ)) := by
        simp [f₀]
      rw [h0, hibp1, hibp2, hibp3]; ring
    have hf3_bd : ∀ θ : ℝ, |f₃ θ| ≤ 208 / |(m : ℝ)| ^ 3 := by
      intro θ
      let M : ℝ := |(m : ℝ)| / 2
      have hM_pos : 0 < M := by dsimp only [M]; linarith
      have hdM : M ≤ |d θ| := hd_lb θ
      have hd1M : |d1 θ| ≤ M := by
        dsimp only [d1, M]
        rw [abs_mul, abs_of_nonneg (by linarith)]
        calc 2 * s * |Real.cos θ| ≤ 2 * s * 1 := mul_le_mul_of_nonneg_left (Real.abs_cos_le_one θ) (by linarith)
          _ ≤ |(m : ℝ)| / 2 := by linarith
      have hd2M : |d2 θ| ≤ M := by
        dsimp only [d2, M]
        rw [abs_neg, abs_mul, abs_of_nonneg (by linarith)]
        calc 2 * s * |Real.sin θ| ≤ 2 * s * 1 := mul_le_mul_of_nonneg_left (Real.abs_sin_le_one θ) (by linarith)
          _ ≤ |(m : ℝ)| / 2 := by linarith
      have hd3M : |d3 θ| ≤ M := by
        dsimp only [d3, M]
        rw [abs_neg, abs_mul, abs_of_nonneg (by linarith)]
        calc 2 * s * |Real.cos θ| ≤ 2 * s * 1 := mul_le_mul_of_nonneg_left (Real.abs_cos_le_one θ) (by linarith)
          _ ≤ |(m : ℝ)| / 2 := by linarith
      have ht1 : |-d3 θ / d θ ^ 4| ≤ 1 / M ^ 3 := by
        rw [abs_div, abs_neg, abs_pow]
        calc |d3 θ| / |d θ| ^ 4 ≤ M / M ^ 4 :=
              div_le_div₀ hM_pos.le hd3M (by positivity) (pow_le_pow_left₀ hM_pos.le hdM 4)
          _ = 1 / M ^ 3 := by field_simp [hM_pos.ne']
      have ht2 : |10 * d1 θ * d2 θ / d θ ^ 5| ≤ 10 / M ^ 3 := by
        rw [abs_div, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 10), abs_pow]
        calc 10 * |d1 θ| * |d2 θ| / |d θ| ^ 5 ≤ 10 * M * M / M ^ 5 :=
              div_le_div₀ (by positivity)
                (mul_le_mul (mul_le_mul_of_nonneg_left hd1M (by norm_num)) hd2M (abs_nonneg _) (by positivity))
                (by positivity) (pow_le_pow_left₀ hM_pos.le hdM 5)
          _ = 10 / M ^ 3 := by field_simp [hM_pos.ne']
      have ht3 : |15 * d1 θ ^ 3 / d θ ^ 6| ≤ 15 / M ^ 3 := by
        rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 15), abs_pow, abs_pow]
        calc 15 * |d1 θ| ^ 3 / |d θ| ^ 6 ≤ 15 * M ^ 3 / M ^ 6 :=
              div_le_div₀ (by positivity)
                (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hd1M 3) (by norm_num))
                (by positivity) (pow_le_pow_left₀ hM_pos.le hdM 6)
          _ = 15 / M ^ 3 := by field_simp [hM_pos.ne']
      have hM3 : 26 / M ^ 3 = 208 / |(m : ℝ)| ^ 3 := by dsimp only [M]; ring
      dsimp only [f₃]
      calc |-d3 θ / d θ ^ 4 + 10 * d1 θ * d2 θ / d θ ^ 5 - 15 * d1 θ ^ 3 / d θ ^ 6|
          ≤ |-d3 θ / d θ ^ 4 + 10 * d1 θ * d2 θ / d θ ^ 5| + |15 * d1 θ ^ 3 / d θ ^ 6| := abs_sub _ _
        _ ≤ |-d3 θ / d θ ^ 4| + |10 * d1 θ * d2 θ / d θ ^ 5| + |15 * d1 θ ^ 3 / d θ ^ 6| := by
            linarith [abs_add_le (-d3 θ / d θ ^ 4) (10 * d1 θ * d2 θ / d θ ^ 5)]
        _ ≤ 1 / M ^ 3 + 10 / M ^ 3 + 15 / M ^ 3 := by linarith
        _ = 26 / M ^ 3 := by ring
        _ = 208 / |(m : ℝ)| ^ 3 := hM3
    unfold bessel1D
    rw [hint_eq, norm_mul, norm_mul, norm_pow, Complex.norm_I, one_pow, one_mul]
    have hnorm_pref : ‖(2 * Real.pi : ℂ)⁻¹‖ = (2 * Real.pi)⁻¹ := by
      rw [norm_inv, show (2 * Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
    rw [hnorm_pref]
    have hnorm_int : ‖∫ θ in (-Real.pi)..Real.pi,
          (f₃ θ : ℂ) * Complex.exp (Complex.I * ((m : ℂ) * θ - 2 * s * Real.cos θ))‖ ≤
        (208 / |(m : ℝ)| ^ 3) * (2 * Real.pi) := by
      have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := -Real.pi) (b := Real.pi)
        (C := 208 / |(m : ℝ)| ^ 3)
        (f := fun θ : ℝ => (f₃ θ : ℂ) * Complex.exp (Complex.I * ((m : ℂ) * θ - 2 * s * Real.cos θ)))
        (fun θ _ => by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          have he : ‖Complex.exp (Complex.I * ((m : ℂ) * θ - 2 * s * Real.cos θ))‖ = 1 := by
            have : (m : ℂ) * θ - 2 * s * Real.cos θ = (((m : ℝ) * θ - 2 * s * Real.cos θ : ℝ) : ℂ) := by
              push_cast; rfl
            rw [this, norm_exp_I_ofReal]
          rw [he, mul_one]
          exact hf3_bd θ)
      have habs : |Real.pi - -Real.pi| = 2 * Real.pi := by
        rw [abs_of_pos (by linarith [Real.pi_pos])]; ring
      rwa [habs] at h
    have hpow_cmp : 208 / |(m : ℝ)| ^ 3 ≤ 1664 * (1 + |(m : ℝ)|) ^ (-3 : ℝ) := by
      rw [show (-3 : ℝ) = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by linarith),
        Real.rpow_natCast, ← div_eq_mul_inv,
        div_le_div_iff₀ (by positivity) (by positivity)]
      have h1m : (1 + |(m : ℝ)|) ^ 3 ≤ (2 * |(m : ℝ)|) ^ 3 :=
        pow_le_pow_left₀ (by linarith) (by linarith) 3
      have h8 : (2 * |(m : ℝ)|) ^ 3 = 8 * |(m : ℝ)| ^ 3 := by ring
      nlinarith
    calc (2 * Real.pi)⁻¹ * ‖∫ θ in (-Real.pi)..Real.pi,
            (f₃ θ : ℂ) * Complex.exp (Complex.I * ((m : ℂ) * θ - 2 * s * Real.cos θ))‖
        ≤ (2 * Real.pi)⁻¹ * ((208 / |(m : ℝ)| ^ 3) * (2 * Real.pi)) :=
          mul_le_mul_of_nonneg_left hnorm_int (by positivity)
      _ = 208 / |(m : ℝ)| ^ 3 := by field_simp [Real.pi_pos.ne']
      _ ≤ 1664 * (1 + |(m : ℝ)|) ^ (-3 : ℝ) := hpow_cmp

/-- **3D Fourier Product Identity**:
`(2π)⁻³ ∫_{[-π, π]³} exp(i (k · x - 2 s ∑ cos k_j)) dk = ∏_{j : Fin 3} bessel1D (x j) s`. -/
theorem bessel1D_fourier_prod_3D (x : Site3D) (s : ℝ) :
    ((2 * Real.pi : ℂ) ^ 3)⁻¹ *
      ∫ k in Set.univ.pi (fun _ : Fin 3 => Set.Icc (-Real.pi) Real.pi),
        Complex.exp (Complex.I * (∑ j : Fin 3, (x j : ℂ) * (k j : ℂ) -
          2 * (s : ℂ) * ∑ j : Fin 3, (Real.cos (k j) : ℂ))) =
      ∏ j : Fin 3, bessel1D (x j) s := by
  let box_cc : Set (Fin 3 → ℝ) := Set.univ.pi (fun _ : Fin 3 => Set.Icc (-Real.pi) Real.pi)
  let box_oc : Set (Fin 3 → ℝ) := Set.univ.pi (fun _ : Fin 3 => Set.Ioc (-Real.pi) Real.pi)
  have hbox_ae : (box_cc : Set (Fin 3 → ℝ)) =ᵐ[volume] box_oc := by
    have hdiff : box_cc \ box_oc ⊆ ⋃ j : Fin 3, {k : Fin 3 → ℝ | k j = -Real.pi} := by
      intro k hk
      simp only [box_cc, box_oc, Set.mem_sdiff, Set.mem_univ_pi, Set.mem_Icc, Set.mem_Ioc,
        not_forall] at hk
      rcases hk with ⟨hcc, j, hj⟩
      refine Set.mem_iUnion.mpr ⟨j, ?_⟩
      simp only [Set.mem_ofPred_eq]
      have h1j := hcc j
      push Not at hj
      by_contra hne
      have hlt : -Real.pi < k j := lt_of_le_of_ne h1j.1 (Ne.symm hne)
      linarith [hj hlt, h1j.2]
    have hmeas0 : volume (box_cc \ box_oc) = 0 := by
      refine measure_mono_null hdiff (measure_iUnion_null fun j => ?_)
      have hpre : {k : Fin 3 → ℝ | k j = -Real.pi} =
          Set.univ.pi (fun i : Fin 3 => if i = j then {-Real.pi} else Set.univ) := by
        ext k; simp
      rw [hpre, volume_pi_pi]
      refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
      simp
    have hsub : box_oc ⊆ box_cc := Set.pi_mono fun _ _ => Set.Ioc_subset_Icc_self
    exact (ae_eq_set.mpr ⟨hmeas0, by rw [Set.sdiff_eq_empty.mpr hsub, measure_empty]⟩)
  have hset_eq : ∫ k in box_cc, Complex.exp (Complex.I * (∑ j : Fin 3, (x j : ℂ) * (k j : ℂ) -
        2 * (s : ℂ) * ∑ j : Fin 3, (Real.cos (k j) : ℂ))) =
      ∫ k in box_oc, Complex.exp (Complex.I * (∑ j : Fin 3, (x j : ℂ) * (k j : ℂ) -
        2 * (s : ℂ) * ∑ j : Fin 3, (Real.cos (k j) : ℂ))) :=
    setIntegral_congr_set hbox_ae
  have hbox_meas : MeasurableSet box_oc := MeasurableSet.univ_pi fun _ => measurableSet_Ioc
  let g : Fin 3 → ℝ → ℂ := fun j θ =>
    (Set.Ioc (-Real.pi) Real.pi).indicator
      (fun t => Complex.exp (Complex.I * ((x j : ℂ) * t - 2 * s * Real.cos t))) θ
  have hind : ∫ k in box_oc, Complex.exp (Complex.I * (∑ j : Fin 3, (x j : ℂ) * (k j : ℂ) -
        2 * (s : ℂ) * ∑ j : Fin 3, (Real.cos (k j) : ℂ))) =
      ∫ k : Fin 3 → ℝ, ∏ j : Fin 3, g j (k j) := by
    rw [← integral_indicator hbox_meas]
    congr 1; ext k
    by_cases hk : k ∈ box_oc
    · rw [Set.indicator_of_mem hk]
      have hprod : ∏ j : Fin 3, g j (k j) =
          ∏ j : Fin 3, Complex.exp (Complex.I * ((x j : ℂ) * k j - 2 * s * Real.cos (k j))) :=
        Finset.prod_congr rfl fun j _ => Set.indicator_of_mem (hk j (Set.mem_univ j)) _
      rw [hprod, ← Complex.exp_sum]
      congr 1
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
    · rw [Set.indicator_of_notMem hk]
      simp only [box_oc, Set.mem_univ_pi, not_forall] at hk
      rcases hk with ⟨j, hj⟩
      exact (Finset.prod_eq_zero (Finset.mem_univ j) (Set.indicator_of_notMem hj _)).symm
  have hfub : ∫ k : Fin 3 → ℝ, ∏ j : Fin 3, g j (k j) = ∏ j : Fin 3, ∫ θ : ℝ, g j θ :=
    MeasureTheory.integral_fin_nat_prod_volume_eq_prod g
  have h1d : ∀ j : Fin 3, ∫ θ : ℝ, g j θ =
      ∫ θ in (-Real.pi)..Real.pi,
        Complex.exp (Complex.I * ((x j : ℂ) * θ - 2 * s * Real.cos θ)) := fun j => by
    dsimp only [g]
    rw [integral_indicator measurableSet_Ioc,
      intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
  rw [hset_eq, hind, hfub]
  simp_rw [h1d]
  unfold bessel1D
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, inv_pow]

end

end Anderson3D.Tools
