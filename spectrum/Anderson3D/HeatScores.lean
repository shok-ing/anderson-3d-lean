import Anderson3D.Defs
import AndersonTools.Traces
import AndersonTools.Replay
import AndersonTools.Freedman
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Block
import Mathlib.Data.Matrix.Diagonal
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic

/-!
# Anderson3D: Deterministic Heat Energy, Scattering Distortion, and Regularized Score Theory
Formalization of:
1. Deterministic part of the local clearing theorem (Section 9 of the spectral paper:
   a priori active-damping + terminal-propagation resolvent bounds, unitary scattering
   and Ward identities, Combes–Thomas exponential localization in the collapsed terminal
   metric `d_T`, relative column localization, regularized score variational characterization and
   monotonicity, Woodbury prefix transfer and energy-shift perturbation, core
   completion exterior scattering correction `Z`, and doubly exponential
   schedule level/branch counts).
2. Scattering scores through the stopping time (
   conjugate Loewner bound `J_0ᴴ M̄ J_0 ≤ 3 M`, full-column orthogonality bound `‖b‖ ≤ C √(m/t)`, exact
   rank-1 heat score update identities, **rank-1 trace-norm regularizer
   perturbation bound completely independent of `σ_min(M)`**, conditional `D_0` trace-norm bounds,
   `Z`-perturbation comparison, single-row score-cap increment moments,
   Lyapunov potential `Φ = P - 10 l A` and one-step negative drift, and conditional
   duration + iterated conditional Markov stretched-exponential tail).
Works generically over `[Fintype Ω] [DecidableEq Ω]` with `Matrix Ω Ω ℂ`, instantiating directly
at `Ω = Torus3D L` and finite cut boxes. Reuses `AndersonTools.Traces`,
`AndersonTools.Replay`, and `AndersonTools.Freedman` theorems directly.
-/

namespace Anderson3D.HeatScores

open scoped BigOperators Matrix ComplexOrder
open Matrix
open AndersonTools.Traces

noncomputable section

/-! ## Section 1: Matrix Toolkit Extensions, Trace-Norm Ideal & PosDef Spectral `sqrt`/`invSqrt` -/

section MatrixExtensions

variable {m n k : Type*} [Fintype m] [Fintype n] [Fintype k]
/-- Entrywise complex conjugate of a matrix. -/
def matConj (A : Matrix m n ℂ) : Matrix m n ℂ := A.map (starRingEnd ℂ)
/-- Entrywise complex conjugate of a vector. -/
def vecConj (v : n → ℂ) : n → ℂ := fun i => star (v i)
/-- Rank-1 outer product matrix `(outerProd a b) i j = a i * b j`. -/
def outerProd (a : m → ℂ) (b : n → ℂ) : Matrix m n ℂ := fun i j => a i * b j
/-- Row `i` of matrix `A` as a vector `n → ℂ`. -/
def matRow (A : Matrix m n ℂ) (i : m) : n → ℂ := fun j => A i j
/-- Column `j` of matrix `A` as a vector `m → ℂ`. -/
def matCol (A : Matrix m n ℂ) (j : n) : m → ℂ := fun i => A i j
/-- Hermitian Loewner partial order `A ≤ B` via quadratic forms. -/
def LoewnerLe (A B : Matrix n n ℂ) : Prop := ∀ v : n → ℂ, (cInner v (A *ᵥ v)).re ≤ (cInner v (B *ᵥ v)).re
lemma vecNormSq_vecConj (v : n → ℂ) : vecNormSq (vecConj v) = vecNormSq v := by unfold vecNormSq vecConj; exact Finset.sum_congr rfl fun i _ => by simp
lemma vecNorm_vecConj (v : n → ℂ) : vecNorm (vecConj v) = vecNorm v := by rw [vecNorm, vecNormSq_vecConj, vecNorm]
omit [Fintype n] in
lemma vecConj_vecConj (v : n → ℂ) : vecConj (vecConj v) = v := by funext i; simp [vecConj]
omit [Fintype m] [Fintype n] in
lemma matConj_apply (A : Matrix m n ℂ) (i : m) (j : n) : matConj A i j = star (A i j) := rfl
omit [Fintype m] [Fintype n] in
lemma matConj_conjTranspose (A : Matrix m n ℂ) : (matConj A)ᴴ = Aᵀ := by ext i j; simp [matConj, Matrix.conjTranspose_apply, Matrix.transpose_apply]
omit [Fintype m] [Fintype n] in
lemma matConj_transpose (A : Matrix m n ℂ) : (matConj A)ᵀ = Aᴴ := by ext i j; simp [matConj, Matrix.conjTranspose_apply, Matrix.transpose_apply]
omit [Fintype m] [Fintype n] in
lemma matConj_mul (A : Matrix m k ℂ) (B : Matrix k n ℂ) : matConj (A * B) = matConj A * matConj B := by
  ext i j; simp only [matConj, Matrix.map_apply, Matrix.mul_apply, map_sum, map_mul]
omit [Fintype m] in
lemma matConj_mulVec (A : Matrix m n ℂ) (v : n → ℂ) : matConj A *ᵥ vecConj v = vecConj (A *ᵥ v) := by
  funext i; simp only [matConj, vecConj, Matrix.mulVec, dotProduct, Matrix.map_apply, Complex.star_def, map_sum, map_mul]
omit [Fintype m] [Fintype n] in
lemma matConj_add (A B : Matrix m n ℂ) : matConj (A + B) = matConj A + matConj B := by ext i j; simp [matConj]
omit [Fintype m] [Fintype n] in
lemma matConj_smul (c : ℂ) (A : Matrix m n ℂ) : matConj (c • A) = star c • matConj A := by ext i j; simp [matConj]
omit [Fintype n] in
lemma matConj_one [DecidableEq n] : matConj (1 : Matrix n n ℂ) = 1 := by
  ext i j; by_cases h : i = j
  · subst h; simp [matConj]
  · simp [matConj, Matrix.one_apply_ne h]
omit [Fintype n] in
lemma matConj_eq_transpose_of_isHermitian {A : Matrix n n ℂ} (hA : A.IsHermitian) : matConj A = Aᵀ := by
  ext i j
  simpa [matConj, Matrix.transpose_apply, Matrix.conjTranspose_apply] using
    congrFun (congrFun hA.eq j) i
lemma opNormLe_one [DecidableEq n] : OpNormLe (1 : Matrix n n ℂ) 1 := by
  refine ⟨zero_le_one, fun v => by simp⟩
lemma opNormLe_zero : OpNormLe (0 : Matrix m n ℂ) 0 := by
  refine ⟨le_refl 0, fun v => by simp [vecNorm_zero]⟩
lemma opNormLe_matConj {A : Matrix m n ℂ} {C : ℝ} (hA : OpNormLe A C) : OpNormLe (matConj A) C := by
  refine ⟨hA.1, fun v => ?_⟩
  have hv : matConj A *ᵥ v = vecConj (A *ᵥ vecConj v) := by simpa [vecConj_vecConj] using matConj_mulVec A (vecConj v)
  rw [hv, vecNorm_vecConj, ← vecNorm_vecConj v]; exact hA.2 (vecConj v)
lemma opNormLe_transpose {A : Matrix m n ℂ} {C : ℝ} (hA : OpNormLe A C) : OpNormLe Aᵀ C := by
  rw [← matConj_conjTranspose]; exact opNormLe_conjTranspose (opNormLe_matConj hA)
lemma hsNormSq_matConj (A : Matrix m n ℂ) : hsNormSq (matConj A) = hsNormSq A := by
  unfold hsNormSq; exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by simp [matConj]
lemma hsNormSq_transpose (A : Matrix m n ℂ) : hsNormSq Aᵀ = hsNormSq A := by unfold hsNormSq; rw [Finset.sum_comm]; rfl
lemma norm_entry_le_of_opNormLe [DecidableEq n] {A : Matrix m n ℂ} {C : ℝ} (hA : OpNormLe A C) (i : m) (j : n) : ‖A i j‖ ≤ C := by
  have hcol : vecNorm (A *ᵥ Pi.single j 1) ≤ C := by
    have h1 : vecNorm (Pi.single j (1 : ℂ) : n → ℂ) = 1 := by
      unfold vecNorm vecNormSq
      have : ∑ k : n, ‖(Pi.single j (1 : ℂ) : n → ℂ) k‖ ^ 2 = 1 := by
        rw [Finset.sum_eq_single j]
        · simp
        · intro k _ hk; simp [Pi.single_eq_of_ne hk]
        · intro hj; exact (hj (Finset.mem_univ j)).elim
      rw [this, Real.sqrt_one]
    simpa [h1] using hA.2 (Pi.single j 1)
  have hle : ‖A i j‖ ≤ vecNorm (A *ᵥ Pi.single j 1) := by
    rw [vecNorm]
    refine Real.le_sqrt_of_sq_le ?_
    have hi : ‖(A *ᵥ Pi.single j 1) i‖ ^ 2 ≤ vecNormSq (A *ᵥ Pi.single j 1) :=
      Finset.single_le_sum (f := fun k => ‖(A *ᵥ Pi.single j 1) k‖ ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
    simpa [Matrix.mulVec_single_one] using hi
  exact hle.trans hcol
lemma vecNorm_matCol_le_of_opNormLe [DecidableEq n] {A : Matrix m n ℂ} {C : ℝ} (hA : OpNormLe A C) (j : n) : vecNorm (matCol A j) ≤ C := by
  have h1 : vecNorm (Pi.single j (1 : ℂ) : n → ℂ) = 1 := by
    unfold vecNorm vecNormSq
    have : ∑ k : n, ‖(Pi.single j (1 : ℂ) : n → ℂ) k‖ ^ 2 = 1 := by
      rw [Finset.sum_eq_single j]
      · simp
      · intro k _ hk; simp [Pi.single_eq_of_ne hk]
      · intro hj; exact (hj (Finset.mem_univ j)).elim
    rw [this, Real.sqrt_one]
  have heq : A *ᵥ Pi.single j 1 = matCol A j := by funext i; simp [matCol]
  simpa [heq, h1] using hA.2 (Pi.single j 1)
lemma vecNorm_matRow_le_of_opNormLe [DecidableEq m] {A : Matrix m n ℂ} {C : ℝ} (hA : OpNormLe A C) (i : m) : vecNorm (matRow A i) ≤ C :=
  vecNorm_matCol_le_of_opNormLe (opNormLe_transpose hA) i
lemma opNormLe_submat [DecidableEq n] {A : Matrix n n ℂ} {C : ℝ} (hA : OpNormLe A C) (S₁ S₂ : Finset n) : OpNormLe (submat A S₁ S₂) C := by
  rw [opNormLe_iff_sq _ hA.1]; intro v; let w : n → ℂ := fun j => if hj : j ∈ S₂ then v ⟨j, hj⟩ else 0
  have hw_norm : vecNormSq w = vecNormSq v := by
    unfold vecNormSq; rw [← Finset.sum_subset (Finset.subset_univ S₂)]
    · rw [← Finset.sum_coe_sort S₂ (fun j => ‖w j‖ ^ 2)]
      exact Finset.sum_congr rfl fun j _ => by simp [w, j.2]
    · intro j _ hj; simp [w, hj]
  have hsub_le : vecNormSq (submat A S₁ S₂ *ᵥ v) ≤ vecNormSq (A *ᵥ w) := by
    unfold vecNormSq
    calc ∑ i : {x // x ∈ S₁}, ‖(submat A S₁ S₂ *ᵥ v) i‖ ^ 2 = ∑ i : {x // x ∈ S₁}, ‖(A *ᵥ w) i.1‖ ^ 2 := Finset.sum_congr rfl fun i _ => by
          congr 2; change ∑ j : {x // x ∈ S₂}, A i.1 j.1 * v j = ∑ j : n, A i.1 j * w j; symm; rw [← Finset.sum_subset (Finset.subset_univ S₂)]
          · rw [← Finset.sum_coe_sort S₂ (fun j => A i.1 j * w j)]
            exact Finset.sum_congr rfl fun j _ => by simp [w, j.2]
          · intro j _ hj; simp [w, hj]
      _ ≤ ∑ i : n, ‖(A *ᵥ w) i‖ ^ 2 := by
          rw [Finset.sum_coe_sort S₁ (fun i => ‖(A *ᵥ w) i‖ ^ 2)]
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S₁) fun _ _ _ => sq_nonneg _
  exact hsub_le.trans (by simpa [hw_norm] using (opNormLe_iff_sq A hA.1).mp hA w)
lemma norm_cInner_mulVec_le {A : Matrix m n ℂ} {C : ℝ} (hA : OpNormLe A C) (u : m → ℂ) (v : n → ℂ) : ‖cInner u (A *ᵥ v)‖ ≤ C * vecNorm u * vecNorm v := by
  calc ‖cInner u (A *ᵥ v)‖ ≤ vecNorm u * vecNorm (A *ᵥ v) := norm_cInner_le u (A *ᵥ v)
    _ ≤ vecNorm u * (C * vecNorm v) := mul_le_mul_of_nonneg_left (hA.2 v) (vecNorm_nonneg u)
    _ = C * vecNorm u * vecNorm v := by ring
lemma hsNormSq_eq_sum_row (A : Matrix m n ℂ) : hsNormSq A = ∑ i : m, vecNormSq (matRow A i) := rfl
lemma hsNormSq_add_le (A B : Matrix m n ℂ) : hsNormSq (A + B) ≤ 2 * hsNormSq A + 2 * hsNormSq B := by
  unfold hsNormSq; rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  have h1 := sq_le_sq'
    (by linarith [norm_nonneg (A i j + B i j), norm_nonneg (A i j), norm_nonneg (B i j)]) (norm_add_le (A i j) (B i j))
  simp only [Matrix.add_apply]; nlinarith [sq_nonneg (‖A i j‖ - ‖B i j‖)]

/-! ### Outer Product & Trace-Norm Ideal Properties -/
omit [Fintype m] in
lemma outerProd_mulVec (a : m → ℂ) (b : n → ℂ) (v : n → ℂ) : outerProd a b *ᵥ v = (∑ j : n, b j * v j) • a := by
  funext i; simp only [outerProd, Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ => by ring
omit [Fintype m] [Fintype n] in
lemma outerProd_conjTranspose (a : m → ℂ) (b : n → ℂ) : (outerProd a b)ᴴ = outerProd (vecConj b) (vecConj a) := by
  ext i j; simp [outerProd, vecConj, Matrix.conjTranspose_apply, mul_comm]
lemma hsNormSq_outerProd (a : m → ℂ) (b : n → ℂ) : hsNormSq (outerProd a b) = vecNormSq a * vecNormSq b := by
  unfold hsNormSq vecNormSq outerProd; rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by rw [norm_mul, mul_pow]
lemma hsNorm_outerProd (a : m → ℂ) (b : n → ℂ) : hsNorm (outerProd a b) = vecNorm a * vecNorm b := by
  rw [hsNorm, hsNormSq_outerProd, Real.sqrt_mul (vecNormSq_nonneg a)]; rfl
lemma opNormLe_outerProd (a : m → ℂ) (b : n → ℂ) : OpNormLe (outerProd a b) (vecNorm a * vecNorm b) := by
  simpa [hsNorm_outerProd] using opNormLe_hsNorm (outerProd a b)
lemma traceNorm_neg [DecidableEq n] (L : Matrix m n ℂ) : traceNorm (-L) = traceNorm L := by
  unfold traceNorm; have h : (-L)ᴴ * (-L) = Lᴴ * L := by simp
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1; simp only [h]
lemma traceNorm_sub_le [DecidableEq n] (L₁ L₂ : Matrix m n ℂ) : traceNorm (L₁ - L₂) ≤ traceNorm L₁ + traceNorm L₂ := by
  rw [sub_eq_add_neg, ← traceNorm_neg L₂]; exact traceNorm_add_le L₁ (-L₂)
/-- Left ideal inequality for trace norm: `‖A * B‖₁ ≤ C * ‖B‖₁` when `‖A‖_op ≤ C`. -/
lemma traceNorm_mul_left_le [DecidableEq n] {A : Matrix m k ℂ} {B : Matrix k n ℂ} {C : ℝ} (hA : OpNormLe A C) : traceNorm (A * B) ≤ C * traceNorm B := by
  classical
  rcases exists_polar_contraction (A * B) with ⟨W₀, hW₀, htr⟩
  by_cases hC0 : C = 0
  · subst hC0
    have hAB0 : A * B = 0 := by
      ext i j; have h0 := norm_cInner_mulVec_le hA (fun x => if x = i then 1 else 0) (fun x => B x j)
      have hvec : (A *ᵥ fun x => B x j) i = (A * B) i j := rfl
      have hci : cInner (fun x => if x = i then (1 : ℂ) else 0) (A *ᵥ fun x => B x j) = (A * B) i j := by
        unfold cInner; rw [Finset.sum_eq_single i]
        · simp [hvec]
        · intro x _ hx; simp [hx]
        · intro hi; exact (hi (Finset.mem_univ i)).elim
      rw [hci] at h0; exact norm_eq_zero.mp (le_antisymm (by simpa using h0) (norm_nonneg _))
    rw [hAB0]
    have htr0 : traceNorm (0 : Matrix m n ℂ) = 0 := by
      rcases exists_polar_contraction (0 : Matrix m n ℂ) with ⟨W, _, hW⟩
      have h0 : (traceNorm (0 : Matrix m n ℂ) : ℂ) = 0 := by simpa using hW.symm
      exact_mod_cast h0
    simp [htr0]
  · have hCpos : 0 < C := lt_of_le_of_ne hA.1 (Ne.symm hC0)
    have hWA : OpNormLe (((C⁻¹ : ℝ) : ℂ) • (W₀ * A)) 1 := by
      have h1 := opNormLe_smul ((C⁻¹ : ℝ) : ℂ) (opNormLe_mul hW₀ hA)
      rwa [Complex.norm_of_nonneg (inv_nonneg.mpr hA.1), one_mul, inv_mul_cancel₀ hCpos.ne'] at h1
    have htr_le := norm_trace_mul_le_traceNorm (((C⁻¹ : ℝ) : ℂ) • (W₀ * A)) B hWA
    rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, norm_mul, Complex.norm_of_nonneg (inv_nonneg.mpr hA.1), Matrix.mul_assoc, htr, Complex.norm_of_nonneg (traceNorm_nonneg _)] at htr_le
    have := mul_le_mul_of_nonneg_left htr_le hA.1; rwa [← mul_assoc, mul_inv_cancel₀ hCpos.ne', one_mul] at this
private lemma traceNorm_conjTranspose_le [DecidableEq m] [DecidableEq n] (A : Matrix m n ℂ) : traceNorm Aᴴ ≤ traceNorm A := by
  rcases exists_polar_contraction Aᴴ with ⟨W₀, hW₀, htr⟩
  have htr_conj : Matrix.trace (W₀ᴴ * A) = star (Matrix.trace (W₀ * Aᴴ)) := by
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.trace_mul_comm]
  have hnorm : ‖Matrix.trace (W₀ᴴ * A)‖ = traceNorm Aᴴ := by rw [htr_conj, norm_star, htr, Complex.norm_of_nonneg (traceNorm_nonneg _)]
  rw [← hnorm]; exact norm_trace_mul_le_traceNorm W₀ᴴ A (opNormLe_conjTranspose hW₀)
/-- Trace norm is invariant under conjugate transpose: `‖Lᴴ‖₁ = ‖L‖₁`. -/
lemma traceNorm_conjTranspose [DecidableEq m] [DecidableEq n] (L : Matrix m n ℂ) : traceNorm Lᴴ = traceNorm L :=
  le_antisymm (traceNorm_conjTranspose_le L)
    (by simpa [Matrix.conjTranspose_conjTranspose] using traceNorm_conjTranspose_le Lᴴ)
/-- Right ideal inequality for trace norm: `‖A * B‖₁ ≤ ‖A‖₁ * C` when `‖B‖_op ≤ C`. -/
lemma traceNorm_mul_right_le [DecidableEq m] [DecidableEq k] [DecidableEq n] {A : Matrix m k ℂ} {B : Matrix k n ℂ} {C : ℝ} (hB : OpNormLe B C) :
    traceNorm (A * B) ≤ traceNorm A * C := by
  rw [← traceNorm_conjTranspose (A * B), Matrix.conjTranspose_mul, mul_comm]
  simpa [traceNorm_conjTranspose] using traceNorm_mul_left_le (A := Bᴴ) (B := Aᴴ) (opNormLe_conjTranspose hB)
/-- Trace norm of a rank-1 outer product: `‖a ⊗ b‖₁ ≤ ‖a‖₂ ‖b‖₂`. -/
lemma traceNorm_outerProd_le [DecidableEq n] (a : m → ℂ) (b : n → ℂ) : traceNorm (outerProd a b) ≤ vecNorm a * vecNorm b := by
  rcases exists_polar_contraction (outerProd a b) with ⟨W₀, hW₀, htr⟩
  have htr_eq : Matrix.trace (W₀ * outerProd a b) = cInner (vecConj b) (W₀ *ᵥ a) := by
    rw [Matrix.trace]; unfold cInner vecConj
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Matrix.diag, Matrix.mul_apply, outerProd, Matrix.mulVec, dotProduct, star_star, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [show traceNorm (outerProd a b) = ‖Matrix.trace (W₀ * outerProd a b)‖ by rw [htr, Complex.norm_of_nonneg (traceNorm_nonneg _)], htr_eq]
  calc ‖cInner (vecConj b) (W₀ *ᵥ a)‖ ≤ vecNorm (vecConj b) * vecNorm (W₀ *ᵥ a) := norm_cInner_le _ _
    _ ≤ vecNorm b * (1 * vecNorm a) := by rw [vecNorm_vecConj]; exact mul_le_mul_of_nonneg_left (hW₀.2 a) (vecNorm_nonneg b)
    _ = vecNorm a * vecNorm b := by ring
/-- Hilbert–Schmidt norm is bounded by trace norm: `‖L‖_HS ≤ ‖L‖₁`. -/
lemma hsNorm_le_traceNorm [DecidableEq n] (L : Matrix m n ℂ) : hsNorm L ≤ traceNorm L := by
  let hLL := Matrix.isHermitian_conjTranspose_mul_self L; rw [hsNorm, Real.sqrt_le_iff]
  refine ⟨traceNorm_nonneg L, ?_⟩
  rw [hsNormSq_eq_sum_eigenvectorBasis hLL L]
  have hsum : ∑ j : n, vecNormSq (L *ᵥ ⇑(hLL.eigenvectorBasis j)) = ∑ j : n, (Real.sqrt (hLL.eigenvalues j)) ^ 2 :=
    Finset.sum_congr rfl fun j _ => by rw [vecNormSq_mulVec_eigenvectorBasis_gram, Real.sq_sqrt (Matrix.eigenvalues_conjTranspose_mul_self_nonneg L j)]
  rw [hsum]; unfold traceNorm
  have hsq : ∀ (s : Finset n) (f : n → ℝ), (∀ i ∈ s, 0 ≤ f i) → ∑ i ∈ s, (f i) ^ 2 ≤ (∑ i ∈ s, f i) ^ 2 := by
    intro s f hf; rw [sq, Finset.sum_mul]
    refine Finset.sum_le_sum fun i hi => ?_
    rw [Finset.mul_sum, sq]; exact Finset.single_le_sum (fun j hj => mul_nonneg (hf i hi) (hf j hj)) hi
  exact hsq Finset.univ (fun j => Real.sqrt (hLL.eigenvalues j)) fun _ _ => Real.sqrt_nonneg _
/-- Operator norm is bounded by trace norm: `OpNormLe L ‖L‖₁`. -/
lemma opNormLe_traceNorm [DecidableEq n] (L : Matrix m n ℂ) : OpNormLe L (traceNorm L) :=
  opNormLe_mono (opNormLe_hsNorm L) (hsNorm_le_traceNorm L)
/-- Sum of diagonal entry moduli is bounded by trace norm (without group structure): `∑_i |L_{ii}| ≤ ‖L‖₁`. -/
lemma sum_abs_diag_le_traceNorm [DecidableEq n] (L : Matrix n n ℂ) : ∑ i : n, ‖L i i‖ ≤ traceNorm L := by
  let ph : n → ℂ := fun i => if L i i = 0 then 1 else star (L i i) / (‖L i i‖ : ℂ)
  have hph_norm : ∀ i, ‖ph i‖ = 1 := fun i => by
    simp only [ph]; by_cases h : L i i = 0
    · simp [h]
    · simp only [h, ↓reduceIte, norm_div, norm_star, Complex.norm_of_nonneg (norm_nonneg _)]
      exact div_self (norm_ne_zero_iff.mpr h)
  have hD_op : OpNormLe (Matrix.diagonal ph) 1 := opNormLe_diagonal ph zero_le_one fun i => (hph_norm i).le
  have htr : Matrix.trace (Matrix.diagonal ph * L) = ((∑ i : n, ‖L i i‖ : ℝ) : ℂ) := by
    rw [Matrix.trace, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Matrix.diag, Matrix.diagonal_mul, ph]
    by_cases h : L i i = 0
    · simp [h]
    · simp only [h, ↓reduceIte]
      have hne : (‖L i i‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr h); field_simp [hne]; rw [Complex.star_def, Complex.conj_mul']
  have hle := norm_trace_mul_le_traceNorm (Matrix.diagonal ph) L hD_op
  rwa [htr, Complex.norm_of_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _)] at hle
/-- Trace norm of `Eᴴ * E` is at most `‖E‖_HS²`. -/
lemma traceNorm_conjTranspose_mul_self_le_hsNormSq [DecidableEq m] [DecidableEq n] (E : Matrix m n ℂ) : traceNorm (Eᴴ * E) ≤ hsNormSq E := by
  have h1 := traceNorm_mul_le_hsNorm Eᴴ E; rw [hsNorm, hsNorm, hsNormSq_conjTranspose, Real.mul_self_sqrt (hsNormSq_nonneg E)] at h1; exact h1
/-- Trace norm of a Gram product `A * B` bounded by `‖A‖_op * ‖B‖₁` and `‖Eᴴ E‖₁ ≤ ‖E‖₁²`. -/
lemma traceNorm_conjTranspose_mul_self_le_sq [DecidableEq m] [DecidableEq n] (E : Matrix m n ℂ) : traceNorm (Eᴴ * E) ≤ (traceNorm E) ^ 2 := by
  calc traceNorm (Eᴴ * E) ≤ hsNormSq E := traceNorm_conjTranspose_mul_self_le_hsNormSq E
    _ = (hsNorm E) ^ 2 := (hsNorm_sq E).symm
    _ ≤ (traceNorm E) ^ 2 := sq_le_sq' (by linarith [hsNorm_nonneg E, traceNorm_nonneg E]) (hsNorm_le_traceNorm E)
/-- Trace of `A * B` bounded by `C * ‖B‖₁` when `‖A‖_op ≤ C`. -/
lemma norm_trace_mul_le_opNorm_mul_traceNorm [DecidableEq n] {A : Matrix n m ℂ} {B : Matrix m n ℂ} {C : ℝ} (hA : OpNormLe A C) :
    ‖Matrix.trace (A * B)‖ ≤ C * traceNorm B := by
  by_cases hC0 : C = 0
  · subst hC0
    have h0 : A * B = 0 := by
      ext i j; have hb := norm_cInner_mulVec_le hA (fun x => if x = i then 1 else 0) (fun x => B x j)
      have hci : cInner (fun x => if x = i then (1 : ℂ) else 0) (A *ᵥ fun x => B x j) = (A * B) i j := by
        unfold cInner; rw [Finset.sum_eq_single i]
        · simp [Matrix.mulVec, dotProduct, Matrix.mul_apply]
        · intro x _ hx; simp [hx]
        · intro hi; exact (hi (Finset.mem_univ i)).elim
      rw [hci] at hb; exact norm_eq_zero.mp (le_antisymm (by simpa using hb) (norm_nonneg _))
    simp [h0]
  · have hCpos : 0 < C := lt_of_le_of_ne hA.1 (Ne.symm hC0)
    have hA1 : OpNormLe (((C⁻¹ : ℝ) : ℂ) • A) 1 := by
      have h := opNormLe_smul ((C⁻¹ : ℝ) : ℂ) hA; rwa [Complex.norm_of_nonneg (inv_nonneg.mpr hA.1), inv_mul_cancel₀ hCpos.ne'] at h
    have hle := norm_trace_mul_le_traceNorm (((C⁻¹ : ℝ) : ℂ) • A) B hA1
    rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, norm_mul, Complex.norm_of_nonneg (inv_nonneg.mpr hA.1)] at hle
    have := mul_le_mul_of_nonneg_left hle hA.1; rwa [← mul_assoc, mul_inv_cancel₀ hCpos.ne', one_mul] at this

/-! ### Loewner Order & PosDef Spectral Square Root / Inverse Square Root -/
lemma loewnerLe_refl (A : Matrix n n ℂ) : LoewnerLe A A := fun _ => le_refl _
lemma loewnerLe_trans {A B C : Matrix n n ℂ} (h1 : LoewnerLe A B) (h2 : LoewnerLe B C) : LoewnerLe A C := fun v => (h1 v).trans (h2 v)
lemma loewnerLe_add {A₁ A₂ B₁ B₂ : Matrix n n ℂ} (h1 : LoewnerLe A₁ B₁) (h2 : LoewnerLe A₂ B₂) : LoewnerLe (A₁ + A₂) (B₁ + B₂) := fun v => by
  simp only [Matrix.add_mulVec, cInner_add_right, Complex.add_re]; exact add_le_add (h1 v) (h2 v)
lemma loewnerLe_smul {A B : Matrix n n ℂ} {c : ℝ} (hc : 0 ≤ c) (h : LoewnerLe A B) : LoewnerLe ((c : ℂ) • A) ((c : ℂ) • B) := fun v => by
  simp only [Matrix.smul_mulVec, cInner_smul_right, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  exact mul_le_mul_of_nonneg_left (h v) hc
lemma loewnerLe_conj {A B : Matrix m m ℂ} (C : Matrix m n ℂ) (h : LoewnerLe A B) : LoewnerLe (Cᴴ * A * C) (Cᴴ * B * C) := fun v => by
  have h1 : cInner v ((Cᴴ * A * C) *ᵥ v) = cInner (C *ᵥ v) (A *ᵥ (C *ᵥ v)) := by
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, cInner_mulVec_right, Matrix.conjTranspose_conjTranspose, ← Matrix.mulVec_mulVec]
  have h2 : cInner v ((Cᴴ * B * C) *ᵥ v) = cInner (C *ᵥ v) (B *ᵥ (C *ᵥ v)) := by
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, cInner_mulVec_right, Matrix.conjTranspose_conjTranspose, ← Matrix.mulVec_mulVec]
  rw [h1, h2]; exact h (C *ᵥ v)
lemma loewnerLe_of_gram_le {A B : Matrix n n ℂ} (h : LoewnerLe A B) : ∀ v : n → ℂ, (cInner v (A *ᵥ v)).re ≤ (cInner v (B *ᵥ v)).re := h
lemma opNormLe_of_gram_loewnerLe [DecidableEq n] {A : Matrix m n ℂ} {c : ℝ} (hc : 0 ≤ c)
    (h : LoewnerLe (Aᴴ * A) (((c ^ 2 : ℝ) : ℂ) • (1 : Matrix n n ℂ))) :
    OpNormLe A c := by
  rw [opNormLe_iff_sq A hc]; intro v; have hv := h v
  rw [← Matrix.mulVec_mulVec, cInner_mulVec_right, Matrix.conjTranspose_conjTranspose, cInner_self_re, Matrix.smul_mulVec, Matrix.one_mulVec, cInner_smul_right, cInner_self] at hv
  have hre : (((c ^ 2 : ℝ) : ℂ) * (vecNormSq v : ℂ)).re = c ^ 2 * vecNormSq v := by rw [← Complex.ofReal_mul, Complex.ofReal_re]
  rwa [hre] at hv
/-- Spectral square root `M^{1/2}` of a complex positive-definite Hermitian matrix `M`. -/
def posDefSqrt [DecidableEq n] (M : Matrix n n ℂ) (hM : M.PosDef) : Matrix n n ℂ :=
  (hM.1.eigenvectorUnitary : Matrix n n ℂ) *
    Matrix.diagonal (fun i => (Real.sqrt (hM.1.eigenvalues i) : ℂ)) * (hM.1.eigenvectorUnitary : Matrix n n ℂ)ᴴ
/-- Spectral inverse square root `M^{-1/2}` of a complex positive-definite Hermitian matrix `M`. -/
def posDefInvSqrt [DecidableEq n] (M : Matrix n n ℂ) (hM : M.PosDef) : Matrix n n ℂ :=
  (hM.1.eigenvectorUnitary : Matrix n n ℂ) *
    Matrix.diagonal (fun i => (((Real.sqrt (hM.1.eigenvalues i))⁻¹ : ℝ) : ℂ)) * (hM.1.eigenvectorUnitary : Matrix n n ℂ)ᴴ
lemma posDefSqrt_isHermitian [DecidableEq n] (M : Matrix n n ℂ) (hM : M.PosDef) : (posDefSqrt M hM).IsHermitian := by
  unfold posDefSqrt Matrix.IsHermitian; simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, diag_real_conjTranspose, Matrix.mul_assoc]
lemma posDefInvSqrt_isHermitian [DecidableEq n] (M : Matrix n n ℂ) (hM : M.PosDef) : (posDefInvSqrt M hM).IsHermitian := by
  unfold posDefInvSqrt Matrix.IsHermitian
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, diag_real_conjTranspose, Matrix.mul_assoc]
private lemma posDef_spectral_eq [DecidableEq n] (M : Matrix n n ℂ) (hM : M.PosDef) : M = (hM.1.eigenvectorUnitary : Matrix n n ℂ) *
        Matrix.diagonal (fun i => (hM.1.eigenvalues i : ℂ)) *
        (hM.1.eigenvectorUnitary : Matrix n n ℂ)ᴴ := by
  simpa [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def] using
    hM.1.spectral_theorem
lemma posDefSqrt_mul_self [DecidableEq n] (M : Matrix n n ℂ) (hM : M.PosDef) : posDefSqrt M hM * posDefSqrt M hM = M := by
  let U : Matrix n n ℂ := hM.1.eigenvectorUnitary; have hU'U : Uᴴ * U = 1 := Unitary.coe_star_mul_self hM.1.eigenvectorUnitary; unfold posDefSqrt
  calc U * Matrix.diagonal (fun i => (Real.sqrt (hM.1.eigenvalues i) : ℂ)) * Uᴴ * (U * Matrix.diagonal (fun i => (Real.sqrt (hM.1.eigenvalues i) : ℂ)) * Uᴴ)
      = U * (Matrix.diagonal (fun i => (Real.sqrt (hM.1.eigenvalues i) : ℂ)) *
          ((Uᴴ * U) * Matrix.diagonal (fun i => (Real.sqrt (hM.1.eigenvalues i) : ℂ)))) * Uᴴ := by
        simp only [Matrix.mul_assoc]
    _ = U * Matrix.diagonal (fun i => (hM.1.eigenvalues i : ℂ)) * Uᴴ := by
        rw [hU'U, Matrix.one_mul, Matrix.diagonal_mul_diagonal]; congr 2; ext i j; by_cases hij : i = j
        · subst hij; simp only [Matrix.diagonal_apply_eq]
          exact_mod_cast Real.mul_self_sqrt (hM.eigenvalues_pos i).le
        · simp [hij]
    _ = M := (posDef_spectral_eq M hM).symm
lemma posDefSqrt_mul_invSqrt [DecidableEq n] (M : Matrix n n ℂ) (hM : M.PosDef) : posDefSqrt M hM * posDefInvSqrt M hM = 1 := by
  let U : Matrix n n ℂ := hM.1.eigenvectorUnitary; have hU'U : Uᴴ * U = 1 := Unitary.coe_star_mul_self hM.1.eigenvectorUnitary
  have hUU' : U * Uᴴ = 1 := Unitary.coe_mul_star_self hM.1.eigenvectorUnitary; unfold posDefSqrt posDefInvSqrt
  calc U * Matrix.diagonal (fun i => (Real.sqrt (hM.1.eigenvalues i) : ℂ)) * Uᴴ *
        (U * Matrix.diagonal (fun i => (((Real.sqrt (hM.1.eigenvalues i))⁻¹ : ℝ) : ℂ)) * Uᴴ)
      = U * (Matrix.diagonal (fun i => (Real.sqrt (hM.1.eigenvalues i) : ℂ)) *
          ((Uᴴ * U) * Matrix.diagonal (fun i => (((Real.sqrt (hM.1.eigenvalues i))⁻¹ : ℝ) : ℂ)))) * Uᴴ := by
        simp only [Matrix.mul_assoc]
    _ = U * (1 : Matrix n n ℂ) * Uᴴ := by
        rw [hU'U, Matrix.one_mul, Matrix.diagonal_mul_diagonal]; congr 2; ext i j; by_cases hij : i = j
        · subst hij; simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq]
          have hpos : 0 < Real.sqrt (hM.1.eigenvalues i) := Real.sqrt_pos.mpr (hM.eigenvalues_pos i)
          exact_mod_cast mul_inv_cancel₀ hpos.ne'
        · simp [hij]
    _ = 1 := by rw [Matrix.mul_one, hUU']
lemma posDefInvSqrt_mul_sqrt [DecidableEq n] (M : Matrix n n ℂ) (hM : M.PosDef) : posDefInvSqrt M hM * posDefSqrt M hM = 1 :=
  AndersonTools.Replay.matrix_mul_eq_one_comm _ _ (posDefSqrt_mul_invSqrt M hM)
lemma posDefInvSqrt_mul_M_mul_invSqrt [DecidableEq n] (M : Matrix n n ℂ) (hM : M.PosDef) : posDefInvSqrt M hM * M * posDefInvSqrt M hM = 1 := by
  calc posDefInvSqrt M hM * M * posDefInvSqrt M hM
      = posDefInvSqrt M hM * (posDefSqrt M hM * posDefSqrt M hM) * posDefInvSqrt M hM := by rw [posDefSqrt_mul_self M hM]
    _ = (posDefInvSqrt M hM * posDefSqrt M hM) * (posDefSqrt M hM * posDefInvSqrt M hM) := by simp only [Matrix.mul_assoc]
    _ = 1 := by rw [posDefInvSqrt_mul_sqrt, posDefSqrt_mul_invSqrt, Matrix.one_mul]
lemma posDef_mul_invSqrt_sq [DecidableEq n] (M : Matrix n n ℂ) (hM : M.PosDef) : M * (posDefInvSqrt M hM * posDefInvSqrt M hM) = 1 := by
  calc M * (posDefInvSqrt M hM * posDefInvSqrt M hM)
      = posDefSqrt M hM * posDefSqrt M hM * (posDefInvSqrt M hM * posDefInvSqrt M hM) := by rw [posDefSqrt_mul_self M hM]
    _ = posDefSqrt M hM * (posDefSqrt M hM * posDefInvSqrt M hM) * posDefInvSqrt M hM := by simp only [Matrix.mul_assoc]
    _ = 1 := by rw [posDefSqrt_mul_invSqrt, Matrix.mul_one, posDefSqrt_mul_invSqrt]
lemma posDef_inv_eq_invSqrt_sq [DecidableEq n] (M : Matrix n n ℂ) (hM : M.PosDef) : M⁻¹ = posDefInvSqrt M hM * posDefInvSqrt M hM :=
  Matrix.inv_eq_right_inv (posDef_mul_invSqrt_sq M hM)

/-! ### Neumann Inversion & Second-Order Inverse Identities -/
/-- Construct an explicit two-sided matrix inverse from injectivity of `mulVecLin`. -/
private lemma exists_matrix_inv_of_mulVec_inj [DecidableEq n] (A : Matrix n n ℂ) (hinj : Function.Injective (Matrix.mulVecLin A)) :
    ∃ P : Matrix n n ℂ, A * P = 1 ∧ P * A = 1 := by
  have hbij : Function.Bijective (Matrix.mulVecLin A) := ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
  let e : (n → ℂ) ≃ₗ[ℂ] (n → ℂ) := LinearEquiv.ofBijective (Matrix.mulVecLin A) hbij
  let P : Matrix n n ℂ := Matrix.of fun i j => e.symm (Pi.single j 1) i
  have hAP : A * P = 1 := by
    ext i j; have hmul : (A * P) i j = (A *ᵥ e.symm (Pi.single j 1)) i := rfl
    have heval : A *ᵥ e.symm (Pi.single j 1) = Pi.single j 1 := e.apply_symm_apply (Pi.single j 1); rw [hmul, heval, Pi.single_apply, Matrix.one_apply]
  exact ⟨P, hAP, AndersonTools.Replay.matrix_mul_eq_one_comm A P hAP⟩
/-- If `‖K‖_op ≤ r < 1`, then `1 + K` is invertible with `‖(1 + K)⁻¹‖_op ≤ (1 - r)⁻¹`. -/
theorem exists_inv_one_add_of_opNormLe [DecidableEq n] {K : Matrix n n ℂ} {r : ℝ} (hK : OpNormLe K r) (hr : r < 1) :
    ∃ P : Matrix n n ℂ, (1 + K) * P = 1 ∧ P * (1 + K) = 1 ∧ OpNormLe P (1 - r)⁻¹ := by
  have h1r : 0 < 1 - r := sub_pos.mpr hr
  have hlow : ∀ v : n → ℂ, (1 - r) * vecNorm v ≤ vecNorm ((1 + K) *ᵥ v) := fun v => by
    have h2 : vecNorm v - vecNorm (K *ᵥ v) ≤ vecNorm ((1 + K) *ᵥ v) := by
      have hadd := vecNorm_add_le ((1 + K) *ᵥ v) (-(K *ᵥ v))
      have hneg : vecNorm (-(K *ᵥ v)) = vecNorm (K *ᵥ v) := by simpa using vecNorm_smul (-1 : ℂ) (K *ᵥ v)
      have heq : (1 + K) *ᵥ v + -(K *ᵥ v) = v := by simp [Matrix.add_mulVec]
      rw [heq, hneg] at hadd; linarith
    have hKv := hK.2 v; linarith
  have hinj : Function.Injective (Matrix.mulVecLin (1 + K)) := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; intro v hv
    have hv0 : vecNorm ((1 + K) *ᵥ v) = 0 := by change (1 + K) *ᵥ v = 0 at hv; rw [hv, vecNorm_zero]
    have hle := hlow v; rw [hv0] at hle; have hvn0 : vecNorm v = 0 := le_antisymm (by nlinarith) (vecNorm_nonneg v)
    have hsq0 : vecNormSq v = 0 := by rw [← vecNorm_sq v, hvn0]; norm_num
    unfold vecNormSq at hsq0; funext i; have hi := Finset.single_le_sum (f := fun j => ‖v j‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp (by linarith [sq_nonneg ‖v i‖]))
  obtain ⟨P, hPR, hPL⟩ := exists_matrix_inv_of_mulVec_inj (1 + K) hinj
  refine ⟨P, hPR, hPL, inv_nonneg.mpr h1r.le, fun v => ?_⟩
  have hlv := hlow (P *ᵥ v); rw [Matrix.mulVec_mulVec, hPR, Matrix.one_mulVec] at hlv
  calc vecNorm (P *ᵥ v) = (1 - r)⁻¹ * ((1 - r) * vecNorm (P *ᵥ v)) := by field_simp [h1r.ne']
    _ ≤ (1 - r)⁻¹ * vecNorm v := mul_le_mul_of_nonneg_left hlv (inv_nonneg.mpr h1r.le)
/-- Operator norm bound on `(1 + K)⁻¹` given a right inverse `P` and `‖K‖_op ≤ r < 1`. -/
lemma opNormLe_inv_one_add [DecidableEq n] {K P : Matrix n n ℂ} {r : ℝ} (hK : OpNormLe K r) (hr : r < 1) (hP : (1 + K) * P = 1) :
    OpNormLe P (1 - r)⁻¹ := by
  obtain ⟨P', hP'R, hP'L, hP'op⟩ := exists_inv_one_add_of_opNormLe hK hr
  have heq : P = P' := by
    calc P = (P' * (1 + K)) * P := by rw [hP'L, Matrix.one_mul]
      _ = P' * ((1 + K) * P) := Matrix.mul_assoc _ _ _
      _ = P' := by rw [hP, Matrix.mul_one]
  rwa [heq]
/-- First-order resolvent / inverse difference identity: `P₁ - P₀ = - P₁ * (A₁ - A₀) * P₀`. -/
lemma inv_sub_inv_eq [DecidableEq n] (A₀ A₁ P₀ P₁ : Matrix n n ℂ) (h0 : A₀ * P₀ = 1) (h1 : P₁ * A₁ = 1) : P₁ - P₀ = -(P₁ * (A₁ - A₀) * P₀) := by
  calc P₁ - P₀ = P₁ * (A₀ * P₀) - (P₁ * A₁) * P₀ := by rw [h0, h1, Matrix.mul_one, Matrix.one_mul]
    _ = P₁ * (A₀ - A₁) * P₀ := by simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
    _ = -(P₁ * (A₁ - A₀) * P₀) := by rw [show A₀ - A₁ = -(A₁ - A₀) by abel, Matrix.mul_neg, Matrix.neg_mul]
/-- Exact first- and second-order expansion of `(1 + D)⁻¹`. -/
lemma inv_one_add_identities [DecidableEq n] (D P : Matrix n n ℂ) (hPL : (1 + D) * P = 1) (hPR : P * (1 + D) = 1) : P - 1 = -(D * P) ∧
    P - 1 = -(P * D) ∧
    P - 1 = -D + D * D * P ∧
    P * D = D - D * D * P := by
  have h1 : P - 1 = -(D * P) := by
    have := hPL; rw [Matrix.add_mul, Matrix.one_mul] at this
    calc P - 1 = P - (P + D * P) := by rw [this]
      _ = -(D * P) := by abel
  have h2 : P - 1 = -(P * D) := by
    have := hPR; rw [Matrix.mul_add, Matrix.mul_one] at this
    calc P - 1 = P - (P + P * D) := by rw [this]
      _ = -(P * D) := by abel
  have h3 : P - 1 = -D + D * D * P := by
    calc P - 1 = -(D * P) := h1
      _ = -(D * (1 + (P - 1))) := by simp
      _ = -(D * (1 + -(D * P))) := by rw [h1]
      _ = -D + D * D * P := by simp only [Matrix.mul_add, Matrix.mul_one, Matrix.mul_neg, Matrix.mul_assoc]; abel
  have h4 : P * D = D - D * D * P := by
    have hneg : -(P * D) = -D + D * D * P := h2.symm.trans h3; have := congrArg Neg.neg hneg; simp only [neg_neg, neg_add] at this; rw [this]; abel
  exact ⟨h1, h2, h3, h4⟩

end MatrixExtensions

/-! ## Section 2: A Priori Resolvent Bounds, Unitary Scattering & Combes–Thomas Decay -/

section EnergyAndLocalization

variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
/-- Complex-symmetric dissipative Hamiltonian `H_y - E = H₀ - E I - i diag(D)`. -/
def shiftedDissipativeOp (H₀ : Matrix Ω Ω ℝ) (D_vec : Ω → ℝ) (E : ℝ) : Matrix Ω Ω ℂ :=
  H₀.map Complex.ofReal - (E : ℂ) • (1 : Matrix Ω Ω ℂ) -
    Matrix.diagonal (fun i => Complex.I * (D_vec i : ℂ))
/-- Active-set damping `ℓ²` bound: taking imaginary parts of `⟨u, (H_y - E) u⟩ = ⟨u, f⟩` yields `c * t * ∑_{i ∈ A}
|u_i|² ≤ ‖(H_y - E) u‖₂ ‖u‖₂`. -/
theorem damping_active_l2_bound (H₀ : Matrix Ω Ω ℝ) (hH₀ : H₀ᵀ = H₀)
    (D_vec : Ω → ℝ) (hD_nn : ∀ i, 0 ≤ D_vec i) (A : Finset Ω) {c t : ℝ} (hD_A : ∀ i ∈ A, c * t ≤ D_vec i) (E : ℝ) (u : Ω → ℂ) :
    c * t * (∑ i ∈ A, ‖u i‖ ^ 2) ≤ vecNorm (shiftedDissipativeOp H₀ D_vec E *ᵥ u) * vecNorm u := by
  let f := shiftedDissipativeOp H₀ D_vec E *ᵥ u
  have hH0_herm : (H₀.map Complex.ofReal).IsHermitian := by
    ext i j; simp only [Matrix.conjTranspose_apply, Matrix.map_apply, Complex.star_def, Complex.conj_ofReal]
    exact congrArg Complex.ofReal (congrFun (congrFun hH₀ i) j)
  have him_H0 : (cInner u ((H₀.map Complex.ofReal) *ᵥ u)).im = 0 := by
    have hconj : star (cInner u ((H₀.map Complex.ofReal) *ᵥ u)) = cInner u ((H₀.map Complex.ofReal) *ᵥ u) := by
      rw [cInner_conj_symm, cInner_mulVec_left, hH0_herm.eq]
    have := congrArg Complex.im hconj; simp only [Complex.star_def, Complex.conj_im] at this; linarith
  have him_E : (cInner u (((E : ℂ) • (1 : Matrix Ω Ω ℂ)) *ᵥ u)).im = 0 := by
    rw [Matrix.smul_mulVec, Matrix.one_mulVec, cInner_smul_right, cInner_self]; simp [Complex.mul_im]
  have him_D : (cInner u (Matrix.diagonal (fun i => Complex.I * (D_vec i : ℂ)) *ᵥ u)).im = ∑ i : Ω, D_vec i * ‖u i‖ ^ 2 := by
    unfold cInner; rw [Complex.im_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Matrix.mulVec_diagonal]
    have h1 : star (u i) * (Complex.I * (D_vec i : ℂ) * u i) = ((D_vec i * ‖u i‖ ^ 2 : ℝ) : ℂ) * Complex.I := by
      calc star (u i) * (Complex.I * (D_vec i : ℂ) * u i) = (D_vec i : ℂ) * (star (u i) * u i) * Complex.I := by ring
        _ = (D_vec i : ℂ) * ((‖u i‖ ^ 2 : ℝ) : ℂ) * Complex.I := by rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
        _ = ((D_vec i * ‖u i‖ ^ 2 : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [h1, Complex.mul_I_im, Complex.ofReal_re]
  have him_eq : -(cInner u f).im = ∑ i : Ω, D_vec i * ‖u i‖ ^ 2 := by
    have hsplit : cInner u f = cInner u ((H₀.map Complex.ofReal) *ᵥ u) - cInner u (((E : ℂ) • (1 : Matrix Ω Ω ℂ)) *ᵥ u) -
        cInner u (Matrix.diagonal (fun i => Complex.I * (D_vec i : ℂ)) *ᵥ u) := by
      simp only [f, shiftedDissipativeOp, Matrix.sub_mulVec, cInner_sub_right]
    rw [hsplit, Complex.sub_im, Complex.sub_im, him_H0, him_E, him_D]; ring
  have hsum_le : c * t * ∑ i ∈ A, ‖u i‖ ^ 2 ≤ ∑ i : Ω, D_vec i * ‖u i‖ ^ 2 := by
    rw [Finset.mul_sum]
    exact (Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_right (hD_A i hi) (sq_nonneg _)).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ A) fun i _ _ => mul_nonneg (hD_nn i) (sq_nonneg _))
  have hcs : -(cInner u f).im ≤ vecNorm f * vecNorm u := by
    calc -(cInner u f).im ≤ |(cInner u f).im| := neg_le_abs _
      _ ≤ ‖cInner u f‖ := Complex.abs_im_le_norm _
      _ ≤ vecNorm u * vecNorm f := norm_cInner_le u f
      _ = vecNorm f * vecNorm u := mul_comm _ _
  linarith
/-- **A Priori Invertibility & Resolvent Norm Bound Independent of Past Poles:** from `c * t * ‖u_A‖² ≤
‖f‖ ‖u‖` and a terminal-propagation bound `‖u‖ ≤ M (‖f‖ + ‖u_A‖)` (established via `max_row_propagation_on_goodSet` when every site
hits `A` in `≤ K` steps), `H_y - E` is invertible and its inverse `G` satisfies `OpNormLe G (2 * M + M² / (c * t))`. -/
theorem apriori_invertibility_and_resolvent_bound (H₀ : Matrix Ω Ω ℝ) (hH₀ : H₀ᵀ = H₀)
    (D_vec : Ω → ℝ) (hD_nn : ∀ i, 0 ≤ D_vec i) (A : Finset Ω) {c t M : ℝ} (hc : 0 < c) (ht : 0 < t) (hM : 0 ≤ M)
    (hD_A : ∀ i ∈ A, c * t ≤ D_vec i) (E : ℝ) (hprop : ∀ u : Ω → ℂ,
      vecNorm u ≤ M * (vecNorm (shiftedDissipativeOp H₀ D_vec E *ᵥ u) +
        Real.sqrt (∑ i ∈ A, ‖u i‖ ^ 2))) :
    ∃ G : Matrix Ω Ω ℂ,
      shiftedDissipativeOp H₀ D_vec E * G = 1 ∧
      G * shiftedDissipativeOp H₀ D_vec E = 1 ∧
      OpNormLe G (2 * M + M ^ 2 / (c * t)) := by
  let Op := shiftedDissipativeOp H₀ D_vec E; have hct : 0 < c * t := mul_pos hc ht
  have hbound_u : ∀ u : Ω → ℂ, vecNorm u ≤ (2 * M + M ^ 2 / (c * t)) * vecNorm (Op *ᵥ u) := fun u => by
    have hdamp := damping_active_l2_bound H₀ hH₀ D_vec hD_nn A hD_A E u
    have huA_sq : ∑ i ∈ A, ‖u i‖ ^ 2 ≤ vecNorm (Op *ᵥ u) * vecNorm u / (c * t) := (le_div_iff₀' hct).mpr hdamp
    have hsqrt_le : M * Real.sqrt (∑ i ∈ A, ‖u i‖ ^ 2) ≤ (1 / 2 : ℝ) * vecNorm u + (M ^ 2 / (2 * (c * t))) * vecNorm (Op *ᵥ u) := by
      have h1 : M * Real.sqrt (∑ i ∈ A, ‖u i‖ ^ 2) ≤ Real.sqrt ((M ^ 2 / (c * t) * vecNorm (Op *ᵥ u)) * vecNorm u) := by
        calc M * Real.sqrt (∑ i ∈ A, ‖u i‖ ^ 2) = Real.sqrt (M ^ 2) * Real.sqrt (∑ i ∈ A, ‖u i‖ ^ 2) := by rw [Real.sqrt_sq hM]
          _ = Real.sqrt (M ^ 2 * ∑ i ∈ A, ‖u i‖ ^ 2) := (Real.sqrt_mul (sq_nonneg M) _).symm
          _ ≤ Real.sqrt ((M ^ 2 / (c * t) * vecNorm (Op *ᵥ u)) * vecNorm u) := by
              refine Real.sqrt_le_sqrt ?_
              calc M ^ 2 * ∑ i ∈ A, ‖u i‖ ^ 2 ≤ M ^ 2 * (vecNorm (Op *ᵥ u) * vecNorm u / (c * t)) := mul_le_mul_of_nonneg_left huA_sq (sq_nonneg M)
                _ = M ^ 2 / (c * t) * vecNorm (Op *ᵥ u) * vecNorm u := by ring
      have hamgm : Real.sqrt ((M ^ 2 / (c * t) * vecNorm (Op *ᵥ u)) * vecNorm u) ≤
          (1 / 2 : ℝ) * vecNorm u + (M ^ 2 / (2 * (c * t))) * vecNorm (Op *ᵥ u) := by
        rw [Real.sqrt_le_iff]
        refine ⟨add_nonneg (mul_nonneg (by norm_num) (vecNorm_nonneg u))
          (mul_nonneg (div_nonneg (sq_nonneg M) (by positivity)) (vecNorm_nonneg _)), ?_⟩
        have hdiff : ((1 / 2 : ℝ) * vecNorm u + (M ^ 2 / (2 * (c * t))) * vecNorm (Op *ᵥ u)) ^ 2 - M ^ 2 / (c * t) * vecNorm (Op *ᵥ u) * vecNorm u =
            ((1 / 2 : ℝ) * vecNorm u - (M ^ 2 / (2 * (c * t))) * vecNorm (Op *ᵥ u)) ^ 2 := by ring
        linarith [sq_nonneg ((1 / 2 : ℝ) * vecNorm u - (M ^ 2 / (2 * (c * t))) * vecNorm (Op *ᵥ u))]
      exact h1.trans hamgm
    have hp : vecNorm u ≤ M * (vecNorm (Op *ᵥ u) + Real.sqrt (∑ i ∈ A, ‖u i‖ ^ 2)) := hprop u
    have hlin : (1 / 2 : ℝ) * vecNorm u ≤ (M + M ^ 2 / (2 * (c * t))) * vecNorm (Op *ᵥ u) := by
      linarith [mul_add M (vecNorm (Op *ᵥ u)) (Real.sqrt (∑ i ∈ A, ‖u i‖ ^ 2))]
    have h2eq : 2 * ((M + M ^ 2 / (2 * (c * t))) * vecNorm (Op *ᵥ u)) = (2 * M + M ^ 2 / (c * t)) * vecNorm (Op *ᵥ u) := by ring
    linarith
  have hinj : Function.Injective (Matrix.mulVecLin Op) := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; intro u hu
    have h0 : vecNorm (Op *ᵥ u) = 0 := by change Op *ᵥ u = 0 at hu; rw [hu, vecNorm_zero]
    have hvn := hbound_u u; rw [h0, mul_zero] at hvn; have hvn0 : vecNorm u = 0 := le_antisymm hvn (vecNorm_nonneg u)
    have hsq0 : vecNormSq u = 0 := by rw [← vecNorm_sq u, hvn0]; norm_num
    unfold vecNormSq at hsq0; funext i; have hi := Finset.single_le_sum (f := fun j => ‖u j‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp (by linarith [sq_nonneg ‖u i‖]))
  obtain ⟨G, hGR, hGL⟩ := exists_matrix_inv_of_mulVec_inj Op hinj
  refine ⟨G, hGR, hGL, by positivity, fun f => ?_⟩
  have hb := hbound_u (G *ᵥ f); rwa [Matrix.mulVec_mulVec, hGR, Matrix.one_mulVec] at hb
/-- Terminal-propagation `ℓ²` bound: if every site lies in `goodSet step A K` and `u` obeys the directed
terminal recurrence `|u_x| ≤ C_step * max_s |u_{x + step s}| + ‖f‖₂` on `Ω \ A`, then `‖u‖₂ ≤ √|Ω| * (C_step + 1)^K * (‖f‖₂ + ‖u_A‖₂)`.
-/
theorem terminal_propagation_vecNorm_le [AddCommGroup Ω]
    (step : Fin 6 → Ω) (A : Finset Ω) (K : ℕ) (hgood : ∀ x : Ω, x ∈ goodSet step A K) {C_step : ℝ} (hC : 1 ≤ C_step) (u f : Ω → ℂ) (hrec : ∀ x : Ω, x ∉ A →
      ‖u x‖ ≤ C_step * (Finset.univ.sup' ⟨0, Finset.mem_univ 0⟩ (fun s : Fin 6 => ‖u (x + step s)‖)) +
        vecNorm f) :
    vecNorm u ≤ Real.sqrt (Fintype.card Ω : ℝ) * (C_step + 1) ^ K *
      (vecNorm f + Real.sqrt (∑ i ∈ A, ‖u i‖ ^ 2)) := by
  let R : ℝ := vecNorm f + Real.sqrt (∑ i ∈ A, ‖u i‖ ^ 2); have hR_nn : 0 ≤ R := add_nonneg (vecNorm_nonneg f) (Real.sqrt_nonneg _)
  have hpt : ∀ k : ℕ, ∀ x ∈ goodSet step A k, ‖u x‖ ≤ (C_step + 1) ^ k * R := by
    intro k; induction k with
    | zero =>
        intro x hx; rw [goodSet_zero] at hx; simp only [pow_zero, one_mul]
        have hxA : ‖u x‖ ≤ Real.sqrt (∑ i ∈ A, ‖u i‖ ^ 2) :=
          Real.le_sqrt_of_sq_le (Finset.single_le_sum (f := fun i => ‖u i‖ ^ 2) (fun _ _ => sq_nonneg _) hx)
        linarith [vecNorm_nonneg f]
    | succ k ih =>
        intro x hx
        by_cases hxA : x ∈ A
        · have hxA' : ‖u x‖ ≤ R := by
            have := Real.le_sqrt_of_sq_le (Finset.single_le_sum (f := fun i => ‖u i‖ ^ 2) (fun _ _ => sq_nonneg _) hxA); linarith [vecNorm_nonneg f]
          have hpow1 : (1 : ℝ) ≤ (C_step + 1) ^ (k + 1) := one_le_pow₀ (by linarith); nlinarith
        · have hstep := ((mem_goodSet_iff step A (k + 1) x).mp hx).resolve_left hxA
          have hsup : Finset.univ.sup' ⟨0, Finset.mem_univ 0⟩ (fun s : Fin 6 => ‖u (x + step s)‖) ≤ (C_step + 1) ^ k * R :=
            Finset.sup'_le _ _ fun s _ => ih (x + step s) ((mem_goodSet_iff step A k _).mpr (hstep s))
          have hpow1 : (1 : ℝ) ≤ (C_step + 1) ^ k := one_le_pow₀ (by linarith)
          have hfx : vecNorm f ≤ (C_step + 1) ^ k * R := by nlinarith [Real.sqrt_nonneg (∑ i ∈ A, ‖u i‖ ^ 2), vecNorm_nonneg f]
          have hmul := mul_le_mul_of_nonneg_left hsup (by linarith : 0 ≤ C_step)
          have hring : (C_step + 1) ^ (k + 1) * R = C_step * ((C_step + 1) ^ k * R) + (C_step + 1) ^ k * R := by ring
          linarith [hrec x hxA]
  have hsq : vecNormSq u ≤ (Fintype.card Ω : ℝ) * ((C_step + 1) ^ K * R) ^ 2 := by
    unfold vecNormSq
    calc ∑ x : Ω, ‖u x‖ ^ 2 ≤ ∑ _x : Ω, ((C_step + 1) ^ K * R) ^ 2 := Finset.sum_le_sum fun x _ =>
          sq_le_sq' (by linarith [norm_nonneg (u x), mul_nonneg (pow_nonneg (by linarith : 0 ≤ C_step + 1) K) hR_nn])
            (hpt K x (hgood x))
      _ = (Fintype.card Ω : ℝ) * ((C_step + 1) ^ K * R) ^ 2 := by simp
  rw [vecNorm, Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  rw [mul_assoc, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]; exact hsq
/-- Scattering matrix `S = I + 2i W_A G_{AA} W_A` on active set `A`. -/
def scatteringMat (D_vec : Ω → ℝ) (A : Finset Ω) (G : Matrix Ω Ω ℂ) : Matrix {i // i ∈ A} {i // i ∈ A} ℂ :=
  let W_A : Matrix {i // i ∈ A} {i // i ∈ A} ℂ := Matrix.diagonal (fun i => (Real.sqrt (D_vec i.1) : ℂ))
  1 + (2 * Complex.I) • (W_A * submat G A A * W_A)
/-- Active-column weighted Green matrix `F = G_{:, A} W_A`. -/
def weightedGreenCol (D_vec : Ω → ℝ) (A : Finset Ω) (G : Matrix Ω Ω ℂ) : Matrix Ω {i // i ∈ A} ℂ :=
  fun i j => G i j.1 * (Real.sqrt (D_vec j.1) : ℂ)
/-- **Scattering & Conjugation Package:** extends
`complex_symm_ward_and_unitary_scattering` with complex symmetry `Sᵀ = S`, exact scattering conjugation `(matConj F) * S = F`,
factorization `F * Fᴴ = matIm G`, and active block norm `OpNormLe (submat G A A) (c * t)⁻¹`. -/
theorem scattering_eq5_package (H₀ : Matrix Ω Ω ℝ) (hH₀ : H₀ᵀ = H₀)
    (D_vec : Ω → ℝ) (hD_nn : ∀ i, 0 ≤ D_vec i) (A : Finset Ω) (hD_supp : ∀ i ∉ A, D_vec i = 0) (E : ℝ) (G : Matrix Ω Ω ℂ)
    (hAG : shiftedDissipativeOp H₀ D_vec E * G = 1) (hGA : G * shiftedDissipativeOp H₀ D_vec E = 1) :
    let S := scatteringMat D_vec A G; let F := weightedGreenCol D_vec A G
    Gᵀ = G ∧
    Sᴴ * S = 1 ∧ S * Sᴴ = 1 ∧ Sᵀ = S ∧
    matConj F * S = F ∧
    F * Fᴴ = matIm G ∧ (∀ C : ℝ, OpNormLe G C → OpNormLe F (Real.sqrt C)) ∧ (∀ {c t : ℝ}, 0 < c → 0 < t → (∀ i ∈ A, c * t ≤ D_vec i) →
      OpNormLe (submat G A A) (c * t)⁻¹) := by
  intro S F; have hbase := complex_symm_ward_and_unitary_scattering H₀ hH₀ D_vec hD_nn A hD_supp E G hAG hGA
  rcases hbase with ⟨hGT, hwardL, hwardR, _, hS1, hS2, hFop⟩
  have hST : Sᵀ = S := by
    ext i j; have hGij : G j.1 i.1 = G i.1 j.1 := congrFun (congrFun hGT i.1) j.1
    simp only [S, scatteringMat, Matrix.transpose_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.mul_diagonal, Matrix.diagonal_mul, submat, smul_eq_mul]
    rw [hGij]
    by_cases hij : i = j
    · subst hij; simp
    · have hji : j ≠ i := Ne.symm hij; simp [hij, hji]; ring
  have hconjFS : matConj F * S = F := by
    have hGdiff : G - Gᴴ = (2 * Complex.I) • (Gᴴ * Matrix.diagonal (fun i => (D_vec i : ℂ)) * G) := by
      have := congrArg (fun M => (2 * Complex.I : ℂ) • M) hwardL
      unfold matIm at this; rwa [smul_smul, mul_inv_cancel₀ (by simp [Complex.I_ne_zero]), one_smul] at this
    have hGconj : ∀ x y : Ω, star (G x y) = Gᴴ x y := fun x y => by
      have hsym : G y x = G x y := congrFun (congrFun hGT x) y; rw [Matrix.conjTranspose_apply, hsym]
    ext i a; have hga := congrFun (congrFun hGdiff i) a.1; simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] at hga; rw [Matrix.mul_apply]
    have hsum_S : ∑ b : {x // x ∈ A}, matConj F i b * S b a = star (G i a.1) * (Real.sqrt (D_vec a.1) : ℂ) +
        (2 * Complex.I) * (∑ b : {x // x ∈ A}, star (G i b.1) * (D_vec b.1 : ℂ) * G b.1 a.1) *
          (Real.sqrt (D_vec a.1) : ℂ) := by
      have hpt : ∀ b : {x // x ∈ A}, matConj F i b * S b a = (if b = a then star (G i a.1) * (Real.sqrt (D_vec a.1) : ℂ) else 0) +
          (2 * Complex.I) * (star (G i b.1) * (D_vec b.1 : ℂ) * G b.1 a.1) * (Real.sqrt (D_vec a.1) : ℂ) := by
        intro b
        simp only [matConj, Matrix.map_apply, F, weightedGreenCol, S, scatteringMat, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.mul_diagonal, Matrix.diagonal_mul, submat, smul_eq_mul, map_mul, Complex.conj_ofReal]
        have hsq : (Real.sqrt (D_vec b.1) : ℂ) * (Real.sqrt (D_vec b.1) : ℂ) = (D_vec b.1 : ℂ) := by exact_mod_cast Real.mul_self_sqrt (hD_nn b.1)
        by_cases hba : b = a
        · subst hba; simp only [↓reduceIte, Complex.star_def]; linear_combination
            2 * Complex.I * (starRingEnd ℂ) (G i b.1) * G b.1 b.1 * (Real.sqrt (D_vec b.1) : ℂ) * hsq
        · simp only [hba, ↓reduceIte, zero_add, Complex.star_def]; linear_combination
            2 * Complex.I * (starRingEnd ℂ) (G i b.1) * G b.1 a.1 * (Real.sqrt (D_vec a.1) : ℂ) * hsq
      simp_rw [hpt, Finset.sum_add_distrib]; simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, ← Finset.sum_mul, ← Finset.mul_sum]
    have hsum_full : ∑ b : {x // x ∈ A}, star (G i b.1) * (D_vec b.1 : ℂ) * G b.1 a.1 =
        (Gᴴ * Matrix.diagonal (fun k => (D_vec k : ℂ)) * G) i a.1 := by
      rw [Matrix.mul_apply, ← Finset.sum_subset (Finset.subset_univ A)]
      · rw [← Finset.sum_coe_sort A (fun k => (Gᴴ * Matrix.diagonal (fun j => (D_vec j : ℂ))) i k * G k a.1)]
        exact Finset.sum_congr rfl fun b _ => by rw [Matrix.mul_diagonal, hGconj]
      · intro k _ hk; rw [Matrix.mul_diagonal, hD_supp k hk]; simp
    rw [hsum_S, hsum_full, ← hGconj i a.1] at *
    simp only [F, weightedGreenCol]
    linear_combination (Real.sqrt (D_vec a.1) : ℂ) * hga.symm
  have hFF : F * Fᴴ = matIm G := by
    rw [hwardR]; ext i j
    change ∑ k : {x // x ∈ A}, F i k * star (F j k) =
      ∑ k : Ω, (G * Matrix.diagonal (fun l => (D_vec l : ℂ))) i k * Gᴴ k j
    symm; rw [← Finset.sum_subset (Finset.subset_univ A)]
    · rw [← Finset.sum_coe_sort A (fun k => (G * Matrix.diagonal (fun l => (D_vec l : ℂ))) i k * Gᴴ k j)]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [Matrix.mul_diagonal, F, weightedGreenCol, Matrix.conjTranspose_apply, star_mul', Complex.star_def, Complex.conj_ofReal]
      have hsq : (Real.sqrt (D_vec k.1) : ℂ) * (Real.sqrt (D_vec k.1) : ℂ) = (D_vec k.1 : ℂ) := by exact_mod_cast Real.mul_self_sqrt (hD_nn k.1)
      linear_combination -G i k.1 * (starRingEnd ℂ) (G j k.1) * hsq
    · intro k _ hk; rw [Matrix.mul_diagonal, hD_supp k hk]; simp
  have hGAA : ∀ {c t : ℝ}, 0 < c → 0 < t → (∀ i ∈ A, c * t ≤ D_vec i) → OpNormLe (submat G A A) (c * t)⁻¹ := fun {c t} hc ht hDA => by
    have hH0_herm : (H₀.map Complex.ofReal).IsHermitian := by
      ext i j; simp only [Matrix.conjTranspose_apply, Matrix.map_apply, Complex.star_def, Complex.conj_ofReal]
      exact congrArg Complex.ofReal (congrFun (congrFun hH₀ i) j)
    have hsub := opNormLe_submat_of_dissipative hH0_herm E
      (fun i => by simp [hD_nn i]) hAG hGA A A (mul_pos hc ht) (mul_pos hc ht)
      (fun i hi => by simp [hDA i hi]) (fun j hj => by simp [hDA j hj])
    rwa [Real.sqrt_mul_self (mul_pos hc ht).le] at hsub
  exact ⟨hGT, hS1, hS2, hST, hconjFS, hFF, hFop, hGAA⟩

/-! ### Combes–Thomas Exponential Localization in Collapsed Terminal Metric `d_T` -/
omit [DecidableEq Ω] in
/-- Schur test for bounded-degree matrices: if every row and column has `≤ deg` nonzero entries, each of norm `≤ B_ent`, then `OpNormLe
Δ (deg * B_ent)`. -/
theorem schur_test_opNormLe (Δ : Matrix Ω Ω ℂ) {deg : ℕ} {B_ent : ℝ} (hB : 0 ≤ B_ent)
    (hrow : ∀ i : Ω, ∑ j : Ω, ‖Δ i j‖ ≤ (deg : ℝ) * B_ent) (hcol : ∀ j : Ω, ∑ i : Ω, ‖Δ i j‖ ≤ (deg : ℝ) * B_ent) :
    OpNormLe Δ ((deg : ℝ) * B_ent) := by
  have hC : 0 ≤ (deg : ℝ) * B_ent := mul_nonneg (Nat.cast_nonneg deg) hB; rw [opNormLe_iff_sq Δ hC]; intro v; unfold vecNormSq
  have hrow_sq : ∀ i : Ω, ‖(Δ *ᵥ v) i‖ ^ 2 ≤ ((deg : ℝ) * B_ent) * ∑ j : Ω, ‖Δ i j‖ * ‖v j‖ ^ 2 := fun i => by
    have htri : ‖(Δ *ᵥ v) i‖ ≤ ∑ j : Ω, (Real.sqrt ‖Δ i j‖) * (Real.sqrt ‖Δ i j‖ * ‖v j‖) := by
      calc ‖(Δ *ᵥ v) i‖ ≤ ∑ j : Ω, ‖Δ i j * v j‖ := norm_sum_le _ _
        _ = ∑ j : Ω, (Real.sqrt ‖Δ i j‖) * (Real.sqrt ‖Δ i j‖ * ‖v j‖) :=
            Finset.sum_congr rfl fun j _ => by rw [norm_mul, ← mul_assoc, Real.mul_self_sqrt (norm_nonneg _)]
    have hcs := real_sum_mul_sq_le (Finset.univ : Finset Ω)
      (fun j => Real.sqrt ‖Δ i j‖) (fun j => Real.sqrt ‖Δ i j‖ * ‖v j‖)
    have hs1 : ∑ j : Ω, (Real.sqrt ‖Δ i j‖) ^ 2 = ∑ j : Ω, ‖Δ i j‖ := Finset.sum_congr rfl fun j _ => Real.sq_sqrt (norm_nonneg _)
    have hs2 : ∑ j : Ω, (Real.sqrt ‖Δ i j‖ * ‖v j‖) ^ 2 = ∑ j : Ω, ‖Δ i j‖ * ‖v j‖ ^ 2 :=
      Finset.sum_congr rfl fun j _ => by rw [mul_pow, Real.sq_sqrt (norm_nonneg _)]
    rw [hs1, hs2] at hcs
    have hsq := sq_le_sq' (by
      have hnn : 0 ≤ ∑ j : Ω, Real.sqrt ‖Δ i j‖ * (Real.sqrt ‖Δ i j‖ * ‖v j‖) :=
        Finset.sum_nonneg fun _ _ => mul_nonneg (Real.sqrt_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
      linarith [norm_nonneg ((Δ *ᵥ v) i)]) htri
    exact hsq.trans (hcs.trans (mul_le_mul_of_nonneg_right (hrow i)
      (Finset.sum_nonneg fun _ _ => mul_nonneg (norm_nonneg _) (sq_nonneg _))))
  calc ∑ i : Ω, ‖(Δ *ᵥ v) i‖ ^ 2 ≤ ∑ i : Ω, ((deg : ℝ) * B_ent) * ∑ j : Ω, ‖Δ i j‖ * ‖v j‖ ^ 2 := Finset.sum_le_sum fun i _ => hrow_sq i
    _ = ((deg : ℝ) * B_ent) * ∑ j : Ω, (∑ i : Ω, ‖Δ i j‖) * ‖v j‖ ^ 2 := by
        rw [← Finset.mul_sum, Finset.sum_comm]; congr 1; exact Finset.sum_congr rfl fun j _ => (Finset.sum_mul _ _ _).symm
    _ ≤ ((deg : ℝ) * B_ent) * ∑ j : Ω, ((deg : ℝ) * B_ent) * ‖v j‖ ^ 2 :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hcol j) (sq_nonneg _)) hC
    _ = ((deg : ℝ) * B_ent) ^ 2 * ∑ j : Ω, ‖v j‖ ^ 2 := by rw [← Finset.mul_sum]; ring
/-- Elementary exponential step bound: `|exp x - 1| ≤ 2 |x|` for `|x| ≤ 1`. -/
lemma abs_exp_sub_one_le_two_abs {x : ℝ} (hx : |x| ≤ 1) : |Real.exp x - 1| ≤ 2 * |x| := by
  have hx1 : x ≤ 1 := (le_abs_self x).trans hx; have h1 : Real.exp x ≤ 1 + x + x ^ 2 := AndersonTools.Freedman.exp_le_one_add_add_sq hx1
  have h2 : 1 + x ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
  have hsq : x ^ 2 ≤ |x| := by rw [← sq_abs]; nlinarith [abs_nonneg x]
  rw [abs_le]
  constructor
  · linarith [neg_abs_le x]
  · linarith [le_abs_self x]
/-- **Combes–Thomas Exponential Conjugation Bound on the Active Block:** for ANY real weight `φ : Ω → ℝ` that is
constant across terminal-incident edges of `H₀` (automatically satisfied by `φ(x) = c' t d_T(i, x)` since terminal edges have length 0)
and satisfies `|φ i - φ j| ≤ η ≤ 1` on active edges with `2 M_H deg η / (c t) ≤ 1/2`, the conjugated active resolvent satisfies
`OpNormLe (E_φ G_{AA} E_{-φ}) (2 / (c t))`, and hence `‖G i j‖ ≤ (2 / (c t)) * exp(-(φ i - φ j))` for all `i, j ∈ A`. -/
theorem combes_thomas_active_decay (H₀ : Matrix Ω Ω ℝ) (hH₀ : H₀ᵀ = H₀)
    (D_vec : Ω → ℝ) (hD_nn : ∀ i, 0 ≤ D_vec i) (A : Finset Ω) (hD_supp : ∀ i ∉ A, D_vec i = 0) (E : ℝ) (G : Matrix Ω Ω ℂ)
    (hAG : shiftedDissipativeOp H₀ D_vec E * G = 1) (hGA : G * shiftedDissipativeOp H₀ D_vec E = 1)
    {c t M_H η : ℝ} {deg : ℕ} (hc : 0 < c) (ht : 0 < t) (hMH : 0 ≤ M_H) (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (hD_A : ∀ i ∈ A, c * t ≤ D_vec i)
    (hH_row : ∀ i : Ω, ∑ j : Ω, (if i ≠ j then |H₀ i j| else 0) ≤ (deg : ℝ) * M_H) (φ : Ω → ℝ)
    (hφ_term : ∀ i j : Ω, (i ∉ A ∨ j ∉ A) → H₀ i j ≠ 0 → φ i = φ j) (hφ_step : ∀ i j : Ω, H₀ i j ≠ 0 → |φ i - φ j| ≤ η)
    (hsmall : (deg : ℝ) * (2 * M_H * η) * (c * t)⁻¹ ≤ 1 / 2) :
    let Eφ : Matrix {i // i ∈ A} {i // i ∈ A} ℂ := Matrix.diagonal (fun i => (Real.exp (φ i.1) : ℂ))
    let Eφinv : Matrix {i // i ∈ A} {i // i ∈ A} ℂ := Matrix.diagonal (fun i => (Real.exp (-(φ i.1)) : ℂ))
    OpNormLe (Eφ * submat G A A * Eφinv) (2 * (c * t)⁻¹) ∧
    ∀ i ∈ A, ∀ j ∈ A, ‖G i j‖ ≤ 2 * (c * t)⁻¹ * Real.exp (-(φ i - φ j)) := by
  intro Eφ Eφinv; let Op := shiftedDissipativeOp H₀ D_vec E; let Dφ : Matrix Ω Ω ℂ := Matrix.diagonal (fun i => (Real.exp (φ i) : ℂ))
  let Dφinv : Matrix Ω Ω ℂ := Matrix.diagonal (fun i => (Real.exp (-(φ i)) : ℂ))
  have hDD : Dφ * Dφinv = 1 := by
    rw [Matrix.diagonal_mul_diagonal]; ext i j; by_cases hij : i = j
    · subst hij; simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq]
      exact_mod_cast (Real.exp_add (φ i) (-(φ i))).symm.trans (by simp)
    · simp [hij]
  have hDD' : Dφinv * Dφ = 1 := AndersonTools.Replay.matrix_mul_eq_one_comm _ _ hDD; let Δ : Matrix Ω Ω ℂ := Dφ * Op * Dφinv - Op
  have hΔ_entry : ∀ i j : Ω, Δ i j = (H₀ i j : ℂ) * ((Real.exp (φ i - φ j) - 1 : ℝ) : ℂ) := fun i j => by
    simp only [Δ, Op, shiftedDissipativeOp, Dφ, Dφinv, Matrix.sub_apply, Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul]
    by_cases hij : i = j
    · subst hij
      simp only [sub_self, Real.exp_zero, Matrix.one_apply_eq, Matrix.diagonal_apply_eq, Complex.ofReal_zero, mul_zero, mul_one]
      have hexp : (Real.exp (φ i) : ℂ) * (Real.exp (-(φ i)) : ℂ) = 1 := by exact_mod_cast (Real.exp_add (φ i) (-(φ i))).symm.trans (by simp)
      linear_combination (H₀ i i - (E : ℂ) - Complex.I * (D_vec i : ℂ)) * hexp
    · simp only [Matrix.one_apply_ne hij, mul_zero, sub_zero, Matrix.diagonal_apply_ne _ hij]
      have hexp : (Real.exp (φ i) : ℂ) * (Real.exp (-(φ j)) : ℂ) = (Real.exp (φ i - φ j) : ℂ) := by
        exact_mod_cast (Real.exp_add (φ i) (-(φ j))).symm.trans (by rw [sub_eq_add_neg])
      rw [Complex.ofReal_sub, Complex.ofReal_one]
      linear_combination (H₀ i j : ℂ) * hexp
  have hΔ_supp : ∀ i j : Ω, (i ∉ A ∨ j ∉ A) → Δ i j = 0 := fun i j hnot => by
    rw [hΔ_entry]
    by_cases h0 : H₀ i j = 0
    · simp [h0]
    · rw [hφ_term i j hnot h0]; simp
  have hΔ_norm_row : ∀ i : Ω, ∑ j : Ω, ‖Δ i j‖ ≤ (deg : ℝ) * (2 * M_H * η) := fun i => by
    have hpt : ∀ j : Ω, ‖Δ i j‖ ≤ (2 * η) * (if i ≠ j then |H₀ i j| else 0) := fun j => by
      rw [hΔ_entry, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
      by_cases hij : i = j
      · subst hij; simp
      · simp only [hij, ne_eq, not_false_eq_true, ↓reduceIte]
        by_cases h0 : H₀ i j = 0
        · simp [h0]
        · have habs := (abs_exp_sub_one_le_two_abs ((hφ_step i j h0).trans hη1)).trans
            (mul_le_mul_of_nonneg_left (hφ_step i j h0) zero_le_two)
          nlinarith [abs_nonneg (H₀ i j)]
    calc ∑ j : Ω, ‖Δ i j‖ ≤ ∑ j : Ω, (2 * η) * (if i ≠ j then |H₀ i j| else 0) :=
          Finset.sum_le_sum fun j _ => hpt j
      _ = (2 * η) * ∑ j : Ω, (if i ≠ j then |H₀ i j| else 0) := (Finset.mul_sum _ _ _).symm
      _ ≤ (2 * η) * ((deg : ℝ) * M_H) := mul_le_mul_of_nonneg_left (hH_row i) (by positivity)
      _ = (deg : ℝ) * (2 * M_H * η) := by ring
  have hΔ_norm_col : ∀ j : Ω, ∑ i : Ω, ‖Δ i j‖ ≤ (deg : ℝ) * (2 * M_H * η) := fun j => by
    have hpt : ∀ i : Ω, ‖Δ i j‖ ≤ (2 * η) * (if j ≠ i then |H₀ j i| else 0) := fun i => by
      rw [hΔ_entry, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
      have hsym : H₀ i j = H₀ j i := congrFun (congrFun hH₀ j) i; rw [hsym]
      by_cases hij : j = i
      · subst hij; simp
      · simp only [hij, ne_eq, not_false_eq_true, ↓reduceIte]
        by_cases h0 : H₀ j i = 0
        · simp [h0]
        · have hstep : |φ i - φ j| ≤ η := hφ_step i j (by rwa [hsym])
          have habs := (abs_exp_sub_one_le_two_abs (hstep.trans hη1)).trans
            (mul_le_mul_of_nonneg_left hstep zero_le_two)
          nlinarith [abs_nonneg (H₀ j i)]
    calc ∑ i : Ω, ‖Δ i j‖ ≤ ∑ i : Ω, (2 * η) * (if j ≠ i then |H₀ j i| else 0) :=
          Finset.sum_le_sum fun i _ => hpt i
      _ = (2 * η) * ∑ i : Ω, (if j ≠ i then |H₀ j i| else 0) := (Finset.mul_sum _ _ _).symm
      _ ≤ (2 * η) * ((deg : ℝ) * M_H) := mul_le_mul_of_nonneg_left (hH_row j) (by positivity)
      _ = (deg : ℝ) * (2 * M_H * η) := by ring
  have hΔ_op : OpNormLe Δ ((deg : ℝ) * (2 * M_H * η)) := schur_test_opNormLe Δ (by positivity) hΔ_norm_row hΔ_norm_col
  have hΔAA_op : OpNormLe (submat Δ A A) ((deg : ℝ) * (2 * M_H * η)) := opNormLe_submat hΔ_op A A
  have hGAA_op : OpNormLe (submat G A A) (c * t)⁻¹ := (scattering_eq5_package H₀ hH₀ D_vec hD_nn A hD_supp E G hAG hGA).2.2.2.2.2.2.2 hc ht hD_A
  have hK_op : OpNormLe (submat G A A * submat Δ A A) (1 / 2) :=
    opNormLe_mono (opNormLe_mul hGAA_op hΔAA_op) (by linarith [mul_comm ((c * t)⁻¹) ((deg : ℝ) * (2 * M_H * η))])
  have hGφ_id : (1 + G * Δ) * (Dφ * G * Dφinv) = G := by
    have h1 : (Op + Δ) * (Dφ * G * Dφinv) = 1 := by
      have hOpΔ : Op + Δ = Dφ * Op * Dφinv := by simp [Δ]
      rw [hOpΔ]
      calc Dφ * Op * Dφinv * (Dφ * G * Dφinv) = Dφ * Op * (Dφinv * Dφ) * G * Dφinv := by simp only [Matrix.mul_assoc]
        _ = Dφ * (Op * G) * Dφinv := by rw [hDD', Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = 1 := by rw [hAG, Matrix.mul_one, hDD]
    calc (1 + G * Δ) * (Dφ * G * Dφinv) = (G * (Op + Δ)) * (Dφ * G * Dφinv) := by rw [Matrix.mul_add, hGA]
      _ = G * ((Op + Δ) * (Dφ * G * Dφinv)) := Matrix.mul_assoc _ _ _
      _ = G := by rw [h1, Matrix.mul_one]
  have hsub_eq : (1 + submat G A A * submat Δ A A) * (Eφ * submat G A A * Eφinv) = submat G A A := by
    have hsub := congrArg (fun M => submat M A A) hGφ_id; ext i j; have hij := congrFun (congrFun hsub i) j
    have hlhs : submat ((1 + G * Δ) * (Dφ * G * Dφinv)) A A i j = ((1 + submat G A A * submat Δ A A) * (Eφ * submat G A A * Eφinv)) i j := by
      simp only [submat, Matrix.mul_apply, Matrix.add_apply, Matrix.one_apply, Eφ, Eφinv, Dφ, Dφinv]
      have hterm1 : ∀ k : Ω, ((if i.1 = k then (1 : ℂ) else 0) + ∑ l : Ω, G i.1 l * Δ l k) *
          ((Real.exp (φ k) : ℂ) * G k j.1 * (Real.exp (-(φ j.1)) : ℂ)) =
          if k ∈ A then ((if i.1 = k then (1 : ℂ) else 0) + ∑ l : Ω, G i.1 l * Δ l k) *
            ((Real.exp (φ k) : ℂ) * G k j.1 * (Real.exp (-(φ j.1)) : ℂ)) else 0 := fun k => by
        by_cases hk : k ∈ A
        · simp [hk]
        · have hik : i.1 ≠ k := fun h => hk (h ▸ i.2)
          have h0 : ∑ l : Ω, G i.1 l * Δ l k = 0 := Finset.sum_eq_zero fun l _ => by rw [hΔ_supp l k (Or.inr hk), mul_zero]
          simp [hk, hik, h0]
      have hLHS_rw : ∑ k : Ω, ((if i.1 = k then (1 : ℂ) else 0) + ∑ l : Ω, G i.1 l * Δ l k) *
            (∑ l : Ω, (∑ m : Ω, Matrix.diagonal (fun x => (Real.exp (φ x) : ℂ)) k m * G m l) *
              Matrix.diagonal (fun x => (Real.exp (-(φ x)) : ℂ)) l j.1) =
          ∑ k : Ω, ((if i.1 = k then (1 : ℂ) else 0) + ∑ l : Ω, G i.1 l * Δ l k) *
            ((Real.exp (φ k) : ℂ) * G k j.1 * (Real.exp (-(φ j.1)) : ℂ)) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        congr 1
        have h1 : (Dφ * G * Dφinv) k j.1 = (Real.exp (φ k) : ℂ) * G k j.1 * (Real.exp (-(φ j.1)) : ℂ) := by
          simp [Dφ, Dφinv, Matrix.mul_diagonal, Matrix.diagonal_mul]
        exact h1
      have hRHS_rw : ∑ k : {x // x ∈ A}, ((if i = k then (1 : ℂ) else 0) + ∑ l : {x // x ∈ A}, G i.1 l.1 * Δ l.1 k.1) *
            (∑ l : {x // x ∈ A}, (∑ m : {x // x ∈ A}, Matrix.diagonal (fun x : {y // y ∈ A} => (Real.exp (φ x.1) : ℂ)) k m * G m.1 l.1) *
              Matrix.diagonal (fun x : {y // y ∈ A} => (Real.exp (-(φ x.1)) : ℂ)) l j) =
          ∑ k : {x // x ∈ A}, ((if i = k then (1 : ℂ) else 0) + ∑ l : {x // x ∈ A}, G i.1 l.1 * Δ l.1 k.1) *
            ((Real.exp (φ k.1) : ℂ) * G k.1 j.1 * (Real.exp (-(φ j.1)) : ℂ)) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        congr 1
        have h1 : (Eφ * submat G A A * Eφinv) k j = (Real.exp (φ k.1) : ℂ) * G k.1 j.1 * (Real.exp (-(φ j.1)) : ℂ) := by
          simp [Eφ, Eφinv, submat, Matrix.mul_diagonal, Matrix.diagonal_mul]
        exact h1
      rw [hLHS_rw, hRHS_rw]; rw [Finset.sum_congr rfl fun k _ => hterm1 k, ← Finset.sum_subset (Finset.subset_univ A)]
      · rw [← Finset.sum_coe_sort A]
        refine Finset.sum_congr rfl fun k _ => ?_
        simp only [k.2, ↓reduceIte, Subtype.ext_iff]; congr 1; congr 1; rw [← Finset.sum_subset (Finset.subset_univ A)]
        · exact (Finset.sum_coe_sort A (fun l => G i.1 l * Δ l k.1)).symm
        · intro l _ hl; rw [hΔ_supp l k.1 (Or.inl hl), mul_zero]
      · intro k _ hk; simp [hk]
    rwa [hlhs] at hij
  obtain ⟨P, _, hPL, hPop⟩ := exists_inv_one_add_of_opNormLe hK_op (by norm_num : (1 / 2 : ℝ) < 1)
  have hPop2 : OpNormLe P 2 := by
    have : (1 - (1 / 2 : ℝ))⁻¹ = 2 := by norm_num
    rwa [this] at hPop
  have hGφ_eq : Eφ * submat G A A * Eφinv = P * submat G A A := by
    calc Eφ * submat G A A * Eφinv = (P * (1 + submat G A A * submat Δ A A)) * (Eφ * submat G A A * Eφinv) := by rw [hPL, Matrix.one_mul]
      _ = P * ((1 + submat G A A * submat Δ A A) * (Eφ * submat G A A * Eφinv)) := Matrix.mul_assoc _ _ _
      _ = P * submat G A A := by rw [hsub_eq]
  have hop : OpNormLe (Eφ * submat G A A * Eφinv) (2 * (c * t)⁻¹) := by rw [hGφ_eq]; exact opNormLe_mul hPop2 hGAA_op
  refine ⟨hop, fun i hi j hj => ?_⟩
  have hent := norm_entry_le_of_opNormLe hop ⟨i, hi⟩ ⟨j, hj⟩
  simp only [Eφ, Eφinv, Matrix.mul_diagonal, Matrix.diagonal_mul, submat, norm_mul, Complex.norm_of_nonneg (Real.exp_pos _).le] at hent
  have hexp_pos : 0 < Real.exp (φ i - φ j) := Real.exp_pos _
  have hprod : Real.exp (φ i) * ‖G i j‖ * Real.exp (-(φ j)) = Real.exp (φ i - φ j) * ‖G i j‖ := by rw [mul_right_comm, ← Real.exp_add, ← sub_eq_add_neg]
  rw [hprod] at hent
  calc ‖G i j‖ = Real.exp (-(φ i - φ j)) * (Real.exp (φ i - φ j) * ‖G i j‖) := by
        rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
    _ ≤ Real.exp (-(φ i - φ j)) * (2 * (c * t)⁻¹) := mul_le_mul_of_nonneg_left hent (Real.exp_pos _).le
    _ = 2 * (c * t)⁻¹ * Real.exp (-(φ i - φ j)) := mul_comm _ _
/-- **Relative Column Localization:** for `u = G *ᵥ w` with `w` supported on core `B ⊆ A` (`R = A \
B`), and any distance function `distB : Ω → ℝ` vanishing on `B`, invariant across terminal edges, and `1`-Lipschitz on active edges:
with cutoff `χ(x) = 1` iff `distB x > 1`, `χ • u = G *ᵥ ([H₀, χ] *ᵥ u)`, where `[H₀, χ]` is supported strictly on `R × R` at `distB ≤
2`, yielding `‖u i‖ ≤ 2 * (c * t)⁻¹ * exp(2 * c' * t) * (deg * M_H) * exp(-c' * t * distB i) * ‖u_R‖₂` for all `i ∈ R` with `distB i >
1`. -/
theorem relative_column_localization (H₀ : Matrix Ω Ω ℝ) (hH₀ : H₀ᵀ = H₀)
    (D_vec : Ω → ℝ) (hD_nn : ∀ i, 0 ≤ D_vec i) (A B R : Finset Ω) (hD_supp : ∀ i ∉ A, D_vec i = 0) (hRA : R ⊆ A) (hAB_R : ∀ i ∈ A, i ∉ B → i ∈ R)
    (E : ℝ) (G : Matrix Ω Ω ℂ) (hAG : shiftedDissipativeOp H₀ D_vec E * G = 1) (hGA : G * shiftedDissipativeOp H₀ D_vec E = 1)
    {c t M_H c' : ℝ} {deg : ℕ} (hc : 0 < c) (ht : 0 < t) (hMH : 0 ≤ M_H) (hc' : 0 ≤ c') (hc't : c' * t ≤ 1) (hD_A : ∀ i ∈ A, c * t ≤ D_vec i)
    (hH_row : ∀ i : Ω, ∑ j : Ω, (if i ≠ j then |H₀ i j| else 0) ≤ (deg : ℝ) * M_H) (distB : Ω → ℝ) (hdist_B : ∀ x ∈ B, distB x = 0)
    (hdist_term : ∀ x y : Ω, (x ∉ A ∨ y ∉ A) → H₀ x y ≠ 0 → distB x = distB y) (hdist_lip : ∀ x y : Ω, H₀ x y ≠ 0 → |distB x - distB y| ≤ 1)
    (hsmall : (deg : ℝ) * (2 * M_H * (c' * t)) * (c * t)⁻¹ ≤ 1 / 2) (w : Ω → ℂ) (hw_supp : ∀ x, x ∉ B → w x = 0) :
    let u := G *ᵥ w
    ∀ i ∈ R, 1 < distB i →
      ‖u i‖ ≤ 2 * (c * t)⁻¹ * Real.exp (2 * c' * t) * ((deg : ℝ) * M_H) *
        Real.exp (-(c' * t * distB i)) * Real.sqrt (∑ j ∈ R, ‖u j‖ ^ 2) := by
  intro u i hiR hdi; let χ : Ω → ℝ := fun x => if 1 < distB x then 1 else 0; let χMat : Matrix Ω Ω ℂ := Matrix.diagonal (fun x => (χ x : ℂ))
  let Op := shiftedDissipativeOp H₀ D_vec E; let comm : Matrix Ω Ω ℂ := Op * χMat - χMat * Op
  have hcomm_entry : ∀ x y : Ω, comm x y = (H₀ x y : ℂ) * ((χ y - χ x : ℝ) : ℂ) := fun x y => by
    simp only [comm, Op, shiftedDissipativeOp, χMat, Matrix.sub_apply, Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul]
    by_cases hxy : x = y
    · subst hxy; simp; ring
    · simp only [Matrix.one_apply_ne hxy, mul_zero, sub_zero, Matrix.diagonal_apply_ne _ hxy]
      push_cast; ring
  have hcomm_supp : ∀ x y : Ω, comm x y ≠ 0 → x ∈ R ∧ y ∈ R ∧ distB x ≤ 2 ∧ distB y ≤ 2 := fun x y hne => by
    rw [hcomm_entry] at hne; have hHne : H₀ x y ≠ 0 := fun h0 => hne (by simp [h0]); have hχne : χ x ≠ χ y := fun heq => hne (by simp [heq])
    have hxA : x ∈ A := by by_contra hnot; exact hχne (by simp [χ, hdist_term x y (Or.inl hnot) hHne])
    have hyA : y ∈ A := by by_contra hnot; exact hχne (by simp [χ, hdist_term x y (Or.inr hnot) hHne])
    have hlip := hdist_lip x y hHne
    have hxnotB : x ∉ B := fun hxB => by
      have hdx : distB x = 0 := hdist_B x hxB; have hdy : distB y ≤ 1 := by linarith [(abs_le.mp hlip).1]
      exact hχne (by simp [χ, hdx, not_lt.mpr hdy])
    have hynotB : y ∉ B := fun hyB => by
      have hdy : distB y = 0 := hdist_B y hyB; have hdx : distB x ≤ 1 := by linarith [(abs_le.mp hlip).2]
      exact hχne (by simp [χ, hdy, not_lt.mpr hdx])
    have hmin1 : distB x ≤ 1 ∨ distB y ≤ 1 := by
      by_contra hall; push Not at hall
      exact hχne (by simp [χ, hall.1, hall.2])
    refine ⟨hAB_R x hxA hxnotB, hAB_R y hyA hynotB, ?_, ?_⟩
    · rcases hmin1 with hx1 | hy1
      · linarith
      · linarith [(abs_le.mp hlip).2]
    · rcases hmin1 with hx1 | hy1
      · linarith [(abs_le.mp hlip).1]
      · linarith
  have hχw : χMat *ᵥ w = 0 := by
    funext x; simp only [χMat, Matrix.mulVec_diagonal, Pi.zero_apply]
    by_cases hxB : x ∈ B
    · simp [χ, hdist_B x hxB]
    · simp [hw_supp x hxB]
  have hχu : χMat *ᵥ u = G *ᵥ (comm *ᵥ u) := by
    have h1 : Op *ᵥ (χMat *ᵥ u) = comm *ᵥ u := by
      have hOpu : Op *ᵥ u = w := by change Op *ᵥ (G *ᵥ w) = w; rw [Matrix.mulVec_mulVec, hAG, Matrix.one_mulVec]
      have hsplit : Op *ᵥ (χMat *ᵥ u) = comm *ᵥ u + χMat *ᵥ (Op *ᵥ u) := by simp only [comm, Matrix.sub_mulVec, Matrix.mulVec_mulVec]; abel
      rw [hsplit, hOpu, hχw, add_zero]
    calc χMat *ᵥ u = (G * Op) *ᵥ (χMat *ᵥ u) := by rw [hGA, Matrix.one_mulVec]
      _ = G *ᵥ (Op *ᵥ (χMat *ᵥ u)) := (Matrix.mulVec_mulVec _ _ _).symm
      _ = G *ᵥ (comm *ᵥ u) := by rw [h1]
  let φ : Ω → ℝ := fun x => c' * t * distB x
  have hφ_term : ∀ x y : Ω, (x ∉ A ∨ y ∉ A) → H₀ x y ≠ 0 → φ x = φ y := fun x y hnot hne => by simp [φ, hdist_term x y hnot hne]
  have hφ_step : ∀ x y : Ω, H₀ x y ≠ 0 → |φ x - φ y| ≤ c' * t := fun x y hne => by
    simp only [φ, ← mul_sub, abs_mul, abs_of_nonneg (mul_nonneg hc' ht.le)]; nlinarith [hdist_lip x y hne, mul_nonneg hc' ht.le]
  have hct := (combes_thomas_active_decay H₀ hH₀ D_vec hD_nn A hD_supp E G hAG hGA hc ht hMH
    (mul_nonneg hc' ht.le) hc't hD_A hH_row φ hφ_term hφ_step hsmall).1
  let Eφ : Matrix {x // x ∈ A} {x // x ∈ A} ℂ := Matrix.diagonal (fun x => (Real.exp (φ x.1) : ℂ))
  let Eφinv : Matrix {x // x ∈ A} {x // x ∈ A} ℂ := Matrix.diagonal (fun x => (Real.exp (-(φ x.1)) : ℂ))
  let gA : {x // x ∈ A} → ℂ := fun x => (Real.exp (φ x.1) : ℂ) * (comm *ᵥ u) x.1
  have hcomm_op : OpNormLe comm ((deg : ℝ) * M_H) := by
    refine schur_test_opNormLe comm hMH (fun x => ?_) (fun y => ?_)
    · refine (Finset.sum_le_sum fun y _ => ?_).trans (hH_row x)
      rw [hcomm_entry, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
      by_cases hxy : x = y
      · subst hxy; simp
      · simp only [hxy, ne_eq, not_false_eq_true, ↓reduceIte]
        have hχdiff : |χ y - χ x| ≤ 1 := by simp only [χ]; split_ifs <;> norm_num
        nlinarith [abs_nonneg (H₀ x y)]
    · refine (Finset.sum_le_sum fun x _ => ?_).trans (hH_row y)
      rw [hcomm_entry, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
      have hsym : H₀ x y = H₀ y x := congrFun (congrFun hH₀ y) x; rw [hsym]
      by_cases hxy : y = x
      · subst hxy; simp
      · simp only [hxy, ne_eq, not_false_eq_true, ↓reduceIte]
        have hχdiff : |χ y - χ x| ≤ 1 := by simp only [χ]; split_ifs <;> norm_num
        nlinarith [abs_nonneg (H₀ y x)]
  let uR : Ω → ℂ := fun y => if y ∈ R then u y else 0
  have hcomm_uR : comm *ᵥ u = comm *ᵥ uR := by
    funext x; simp only [Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun y _ => ?_
    by_cases h0 : comm x y = 0
    · simp [h0]
    · simp [uR, (hcomm_supp x y h0).2.1]
  have hgA_norm : vecNorm gA ≤ Real.exp (2 * c' * t) * ((deg : ℝ) * M_H) * Real.sqrt (∑ j ∈ R, ‖u j‖ ^ 2) := by
    have hsq : vecNormSq gA ≤ (Real.exp (2 * c' * t)) ^ 2 * vecNormSq (comm *ᵥ uR) := by
      unfold vecNormSq; rw [Finset.mul_sum]
      calc ∑ x : {a // a ∈ A}, ‖gA x‖ ^ 2 ≤ ∑ x : {a // a ∈ A}, (Real.exp (2 * c' * t)) ^ 2 * ‖(comm *ᵥ uR) x.1‖ ^ 2 := by
            refine Finset.sum_le_sum fun x _ => ?_
            simp only [gA, hcomm_uR, norm_mul, mul_pow, Complex.norm_of_nonneg (Real.exp_pos _).le]
            by_cases h0 : (comm *ᵥ uR) x.1 = 0
            · simp [h0]
            · have hx2 : distB x.1 ≤ 2 := by
                have hex : ∃ y : Ω, comm x.1 y ≠ 0 := by
                  by_contra hall; push Not at hall
                  exact h0 (Finset.sum_eq_zero fun y _ => by simp [hall y])
                rcases hex with ⟨y, hy⟩
                exact (hcomm_supp x.1 y hy).2.2.1
              have hexp_le : Real.exp (φ x.1) ≤ Real.exp (2 * c' * t) := Real.exp_le_exp.mpr (by dsimp [φ]; nlinarith [mul_nonneg hc' ht.le])
              exact mul_le_mul_of_nonneg_right
                (sq_le_sq' (by linarith [Real.exp_pos (φ x.1), Real.exp_pos (2 * c' * t)]) hexp_le)
                (sq_nonneg _)
        _ ≤ ∑ x : Ω, (Real.exp (2 * c' * t)) ^ 2 * ‖(comm *ᵥ uR) x‖ ^ 2 := by
            rw [Finset.sum_coe_sort A (fun x => (Real.exp (2 * c' * t)) ^ 2 * ‖(comm *ᵥ uR) x‖ ^ 2)]
            exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ A) fun _ _ _ => by positivity
    have h1 : vecNorm gA ≤ Real.exp (2 * c' * t) * vecNorm (comm *ᵥ uR) := by
      rw [vecNorm, vecNorm, ← Real.sqrt_sq (Real.exp_pos _).le, ← Real.sqrt_mul (sq_nonneg _)]; exact Real.sqrt_le_sqrt hsq
    have huR_norm : vecNorm uR = Real.sqrt (∑ j ∈ R, ‖u j‖ ^ 2) := by
      unfold vecNorm vecNormSq; congr 1; rw [← Finset.sum_subset (Finset.subset_univ R)]
      · exact Finset.sum_congr rfl fun j hj => by simp [uR, hj]
      · intro j _ hj; simp [uR, hj]
    calc vecNorm gA ≤ Real.exp (2 * c' * t) * vecNorm (comm *ᵥ uR) := h1
      _ ≤ Real.exp (2 * c' * t) * (((deg : ℝ) * M_H) * vecNorm uR) := mul_le_mul_of_nonneg_left (hcomm_op.2 uR) (Real.exp_pos _).le
      _ = Real.exp (2 * c' * t) * ((deg : ℝ) * M_H) * Real.sqrt (∑ j ∈ R, ‖u j‖ ^ 2) := by rw [huR_norm]; ring
  have hiA : i ∈ A := hRA hiR
  have hcomp : ((Eφ * submat G A A * Eφinv) *ᵥ gA) ⟨i, hiA⟩ = (Real.exp (φ i) : ℂ) * u i := by
    have hχui : (χMat *ᵥ u) i = u i := by simp only [χMat, Matrix.mulVec_diagonal, χ, hdi, ↓reduceIte, Complex.ofReal_one, one_mul]
    rw [← hχui, hχu]
    have hmul_entry : ∀ x : {a // a ∈ A}, (Eφ * submat G A A * Eφinv) ⟨i, hiA⟩ x =
        (Real.exp (φ i) : ℂ) * G i x.1 * (Real.exp (-(φ x.1)) : ℂ) := fun x => by
      simp [Eφ, Eφinv, submat, Matrix.mul_diagonal, Matrix.diagonal_mul]
    change ∑ x : {a // a ∈ A}, (Eφ * submat G A A * Eφinv) ⟨i, hiA⟩ x * gA x =
      (Real.exp (φ i) : ℂ) * ∑ x : Ω, G i x * (comm *ᵥ u) x
    rw [Finset.mul_sum, ← Finset.sum_subset (Finset.subset_univ A)]
    · rw [← Finset.sum_coe_sort A (fun x => (Real.exp (φ i) : ℂ) * (G i x * (comm *ᵥ u) x))]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [hmul_entry x]; dsimp only [gA]
      have hexp : (Real.exp (-(φ x.1)) : ℂ) * (Real.exp (φ x.1) : ℂ) = 1 := by exact_mod_cast (Real.exp_add (-(φ x.1)) (φ x.1)).symm.trans (by simp)
      linear_combination (Real.exp (φ i) : ℂ) * G i x.1 * (comm *ᵥ u) x.1 * hexp
    · intro x _ hxA
      have h0 : (comm *ᵥ u) x = 0 := Finset.sum_eq_zero fun y _ => by
        by_cases hne : comm x y = 0
        · simp [hne]
        · exact (hxA (hRA (hcomm_supp x y hne).1)).elim
      rw [h0, mul_zero, mul_zero]
  have hnorm_i : Real.exp (φ i) * ‖u i‖ ≤ vecNorm ((Eφ * submat G A A * Eφinv) *ᵥ gA) := by
    have hle : ‖((Eφ * submat G A A * Eφinv) *ᵥ gA) ⟨i, hiA⟩‖ ≤ vecNorm ((Eφ * submat G A A * Eφinv) *ᵥ gA) := by
      rw [vecNorm]; exact Real.le_sqrt_of_sq_le
        (Finset.single_le_sum (f := fun x : {a // a ∈ A} => ‖((Eφ * submat G A A * Eφinv) *ᵥ gA) x‖ ^ 2)
          (fun _ _ => sq_nonneg _) (Finset.mem_univ (⟨i, hiA⟩ : {a // a ∈ A})))
    simpa [hcomp, norm_mul, Complex.norm_of_nonneg (Real.exp_pos _).le] using hle
  have hmain := hnorm_i.trans ((hct.2 gA).trans (mul_le_mul_of_nonneg_left hgA_norm (by positivity)))
  calc ‖u i‖ = Real.exp (-(φ i)) * (Real.exp (φ i) * ‖u i‖) := by
        rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
    _ ≤ Real.exp (-(φ i)) * (2 * (c * t)⁻¹ * (Real.exp (2 * c' * t) * ((deg : ℝ) * M_H) *
          Real.sqrt (∑ j ∈ R, ‖u j‖ ^ 2))) := mul_le_mul_of_nonneg_left hmain (Real.exp_pos _).le
    _ = 2 * (c * t)⁻¹ * Real.exp (2 * c' * t) * ((deg : ℝ) * M_H) * Real.exp (-(c' * t * distB i)) * Real.sqrt (∑ j ∈ R, ‖u j‖ ^ 2) := by dsimp [φ]; ring

end EnergyAndLocalization

/-! ## Section 3: Regularized Score Matrix `U = X M^{-1/2}`, Variational Formula, Monotonicity & Energy-Shift Perturbation -/

section ScoreMatrixCore

variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
/-- Regularized Hermitian Gram matrix `M = Xᴴ X + β I + α Pᴴ P`. -/
def regMat {R B : Type*} [Fintype R] [Fintype B] [DecidableEq B] (X : Matrix R B ℂ) (P : Matrix Ω B ℂ) (β α : ℝ) : Matrix B B ℂ :=
  Xᴴ * X + (β : ℂ) • (1 : Matrix B B ℂ) + (α : ℂ) • (Pᴴ * P)
/-- Regularized score matrix `U = X M^{-1/2}`. -/
def scoreMat {R B : Type*} [Fintype R] [Fintype B] [DecidableEq B] (X : Matrix R B ℂ) (P : Matrix Ω B ℂ) (β α : ℝ) (hM : (regMat X P β α).PosDef) :
    Matrix R B ℂ :=
  X * posDefInvSqrt (regMat X P β α) hM
/-- Row score `m_i = ‖(X M^{-1/2})_{i:}‖₂²`. -/
def rowScore {R B : Type*} [Fintype R] [Fintype B] [DecidableEq B]
    (X : Matrix R B ℂ) (P : Matrix Ω B ℂ) (β α : ℝ) (hM : (regMat X P β α).PosDef) (i : R) : ℝ :=
  vecNormSq (matRow (scoreMat X P β α hM) i)
/-- Total score `A = ∑_{i ∈ R} m_i`. -/
def totalScore {R B : Type*} [Fintype R] [Fintype B] [DecidableEq B] (X : Matrix R B ℂ) (P : Matrix Ω B ℂ) (β α : ℝ) (hM : (regMat X P β α).PosDef) : ℝ :=
  ∑ i : R, rowScore X P β α hM i
/-- Squared score sum `P = ∑_{i ∈ R} m_i²`. -/
def scoreSqSum {R B : Type*} [Fintype R] [Fintype B] [DecidableEq B] (X : Matrix R B ℂ) (P : Matrix Ω B ℂ) (β α : ℝ) (hM : (regMat X P β α).PosDef) : ℝ :=
  ∑ i : R, (rowScore X P β α hM i) ^ 2
/-- Score duration potential `Φ = P - 10 l A`. -/
def scorePotential {R B : Type*} [Fintype R] [Fintype B] [DecidableEq B]
    (X : Matrix R B ℂ) (P : Matrix Ω B ℂ) (β α l : ℝ) (hM : (regMat X P β α).PosDef) : ℝ :=
  scoreSqSum X P β α hM - 10 * l * totalScore X P β α hM
omit [DecidableEq Ω] in
/-- Quadratic form identity `Re⟨v, M v⟩ = ‖X v‖₂² + β ‖v‖₂² + α ‖P v‖₂²`. -/
lemma regMat_quadForm {R B : Type*} [Fintype R] [Fintype B] [DecidableEq B] (X : Matrix R B ℂ) (P : Matrix Ω B ℂ) (β α : ℝ) (v : B → ℂ) :
    (cInner v (regMat X P β α *ᵥ v)).re =
      vecNormSq (X *ᵥ v) + β * vecNormSq v + α * vecNormSq (P *ᵥ v) := by
  have hX : (cInner v ((Xᴴ * X) *ᵥ v)).re = vecNormSq (X *ᵥ v) := by
    rw [← Matrix.mulVec_mulVec, cInner_mulVec_right, Matrix.conjTranspose_conjTranspose, cInner_self_re]
  have hP : (cInner v ((Pᴴ * P) *ᵥ v)).re = vecNormSq (P *ᵥ v) := by
    rw [← Matrix.mulVec_mulVec, cInner_mulVec_right, Matrix.conjTranspose_conjTranspose, cInner_self_re]
  simp only [regMat, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, cInner_add_right, cInner_smul_right, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, cInner_self_re, hX, hP]
omit [DecidableEq Ω] in
/-- `regMat X P β α` is Hermitian for all real `β, α`. -/
lemma regMat_isHermitian {R B : Type*} [Fintype R] [Fintype B] [DecidableEq B] (X : Matrix R B ℂ) (P : Matrix Ω B ℂ) (β α : ℝ) :
    (regMat X P β α).IsHermitian := by
  unfold regMat Matrix.IsHermitian
  simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_smul, Matrix.conjTranspose_one, Complex.star_def, Complex.conj_ofReal]
omit [DecidableEq Ω] in
/-- Positive definiteness of `M = Xᴴ X + β I + α Pᴴ P` whenever `β ≥ 0, α > 0` and `P` has injective columns (e.g. `P = G_{:B} W_B`
with invertible `G` and `D > 0` on `B`). -/
theorem regMat_posDef_of_P_inj {R B : Type*} [Fintype R] [Fintype B] [DecidableEq B]
    (X : Matrix R B ℂ) (P : Matrix Ω B ℂ) {β α : ℝ} (hβ : 0 ≤ β) (hα : 0 < α) (hPinj : ∀ v : B → ℂ, P *ᵥ v = 0 → v = 0) :
    (regMat X P β α).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨regMat_isHermitian X P β α, fun v hv => ?_⟩
  have hre : (star v ⬝ᵥ regMat X P β α *ᵥ v).re = vecNormSq (X *ᵥ v) + β * vecNormSq v + α * vecNormSq (P *ᵥ v) := by
    simpa [cInner, dotProduct] using regMat_quadForm X P β α v
  have hPv_ne : P *ᵥ v ≠ 0 := fun h0 => hv (hPinj v h0)
  have hPv_pos : 0 < vecNormSq (P *ᵥ v) := by
    have ⟨i, hi⟩ : ∃ i : Ω, (P *ᵥ v) i ≠ 0 := by by_contra hall; push Not at hall; exact hPv_ne (funext hall)
    exact lt_of_lt_of_le (sq_pos_of_pos (norm_pos_iff.mpr hi))
      (Finset.single_le_sum (f := fun j => ‖(P *ᵥ v) j‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i))
  have him : (star v ⬝ᵥ regMat X P β α *ᵥ v).im = 0 := by
    have hH := regMat_isHermitian X P β α
    have hconj : star (cInner v (regMat X P β α *ᵥ v)) = cInner v (regMat X P β α *ᵥ v) := by rw [cInner_conj_symm, cInner_mulVec_left, hH.eq]
    have := congrArg Complex.im hconj; simp only [Complex.star_def, Complex.conj_im] at this; change (cInner v (regMat X P β α *ᵥ v)).im = 0; linarith
  rw [Complex.pos_iff]; exact ⟨by linarith [vecNormSq_nonneg (X *ᵥ v), mul_nonneg hβ (vecNormSq_nonneg v), mul_pos hα hPv_pos], him.symm⟩
omit [DecidableEq Ω] in
/-- Positive definiteness of `M` when `β > 0, α ≥ 0` (even without column injectivity of `P`). -/
theorem regMat_posDef_of_beta_pos {R B : Type*} [Fintype R] [Fintype B] [DecidableEq B]
    (X : Matrix R B ℂ) (P : Matrix Ω B ℂ) {β α : ℝ} (hβ : 0 < β) (hα : 0 ≤ α) :
    (regMat X P β α).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨regMat_isHermitian X P β α, fun v hv => ?_⟩
  have hre : (star v ⬝ᵥ regMat X P β α *ᵥ v).re = vecNormSq (X *ᵥ v) + β * vecNormSq v + α * vecNormSq (P *ᵥ v) := by
    simpa [cInner, dotProduct] using regMat_quadForm X P β α v
  have hv_pos : 0 < vecNormSq v := by
    have ⟨i, hi⟩ : ∃ i : B, v i ≠ 0 := by by_contra hall; push Not at hall; exact hv (funext hall)
    exact lt_of_lt_of_le (sq_pos_of_pos (norm_pos_iff.mpr hi))
      (Finset.single_le_sum (f := fun j => ‖v j‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i))
  have him : (star v ⬝ᵥ regMat X P β α *ᵥ v).im = 0 := by
    have hH := regMat_isHermitian X P β α
    have hconj : star (cInner v (regMat X P β α *ᵥ v)) = cInner v (regMat X P β α *ᵥ v) := by rw [cInner_conj_symm, cInner_mulVec_left, hH.eq]
    have := congrArg Complex.im hconj; simp only [Complex.star_def, Complex.conj_im] at this; change (cInner v (regMat X P β α *ᵥ v)).im = 0; linarith
  rw [Complex.pos_iff]; exact ⟨by linarith [vecNormSq_nonneg (X *ᵥ v), mul_pos hβ hv_pos, mul_nonneg hα (vecNormSq_nonneg (P *ᵥ v))], him.symm⟩
/-- `P = G_{:B} W_B` has injective columns whenever `A_op * G = 1` and `D > 0` on `B`. -/
theorem weightedGreenCol_inj {A_op G : Matrix Ω Ω ℂ} (hAG : A_op * G = 1) (D_vec : Ω → ℝ) (B : Finset Ω) (hD_pos : ∀ i ∈ B, 0 < D_vec i) :
    ∀ v : {i // i ∈ B} → ℂ, weightedGreenCol D_vec B G *ᵥ v = 0 → v = 0 := by
  intro v hv; let w : Ω → ℂ := fun j => if hj : j ∈ B then (Real.sqrt (D_vec j) : ℂ) * v ⟨j, hj⟩ else 0
  have hGw : G *ᵥ w = 0 := by
    funext i; have hvi := congrFun hv i
    simp only [Matrix.mulVec, dotProduct, weightedGreenCol, Pi.zero_apply] at hvi ⊢; rw [← Finset.sum_subset (Finset.subset_univ B)]
    · rw [← Finset.sum_coe_sort B (fun j => G i j * w j)]
      convert hvi using 1
      exact Finset.sum_congr rfl fun j _ => by simp [w, j.2, mul_assoc]
    · intro j _ hj; simp [w, hj]
  have hw0 : w = 0 := by
    calc w = (A_op * G) *ᵥ w := by rw [hAG, Matrix.one_mulVec]
      _ = A_op *ᵥ (G *ᵥ w) := (Matrix.mulVec_mulVec _ _ _).symm
      _ = 0 := by rw [hGw, Matrix.mulVec_zero]
  funext j; have hwj := congrFun hw0 j.1; simp only [w, j.2, ↓reduceDIte, Pi.zero_apply] at hwj
  have hne : (Real.sqrt (D_vec j.1) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (hD_pos j.1 j.2)).ne'
  exact (mul_eq_zero.mp hwj).resolve_left hne
omit [DecidableEq Ω] in
/-- `Uᴴ U ≤ I`, `‖U‖_op ≤ 1`, and `‖√α P M^{-1/2}‖_op ≤ 1`. -/
theorem scoreMat_contraction_bounds {R B : Type*} [Fintype R] [Fintype B] [DecidableEq B]
    (X : Matrix R B ℂ) (P : Matrix Ω B ℂ) {β α : ℝ} (hβ : 0 ≤ β) (hα : 0 ≤ α) (hM : (regMat X P β α).PosDef) :
    let U := scoreMat X P β α hM; let AP := ((Real.sqrt α : ℝ) : ℂ) • (P * posDefInvSqrt (regMat X P β α) hM)
    LoewnerLe (Uᴴ * U) 1 ∧ OpNormLe U 1 ∧
    LoewnerLe (APᴴ * AP) 1 ∧ OpNormLe AP 1 ∧
    OpNormLe (1 - Uᴴ * U) 1 := by
  intro U AP; let Minv := posDefInvSqrt (regMat X P β α) hM; have hMinvH : Minvᴴ = Minv := (posDefInvSqrt_isHermitian _ hM).eq
  have hUM : ∀ w : B → ℂ, vecNormSq (U *ᵥ w) + β * vecNormSq (Minv *ᵥ w) + α * vecNormSq (P *ᵥ (Minv *ᵥ w)) = vecNormSq w := fun w => by
    have hq := regMat_quadForm X P β α (Minv *ᵥ w)
    have h1 : (cInner (Minv *ᵥ w) (regMat X P β α *ᵥ (Minv *ᵥ w))).re = vecNormSq w := by
      rw [cInner_mulVec_left, hMinvH, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, posDefInvSqrt_mul_M_mul_invSqrt, Matrix.one_mulVec, cInner_self_re]
    have hUw : U *ᵥ w = X *ᵥ (Minv *ᵥ w) := by change (X * Minv) *ᵥ w = X *ᵥ (Minv *ᵥ w); exact (Matrix.mulVec_mulVec _ _ _).symm
    rw [hUw, ← hq, h1]
  have hU_loew : LoewnerLe (Uᴴ * U) 1 := fun w => by
    rw [← Matrix.mulVec_mulVec, cInner_mulVec_right, Matrix.conjTranspose_conjTranspose, cInner_self_re, Matrix.one_mulVec, cInner_self_re]
    linarith [hUM w, mul_nonneg hβ (vecNormSq_nonneg (Minv *ᵥ w)),
      mul_nonneg hα (vecNormSq_nonneg (P *ᵥ (Minv *ᵥ w)))]
  have hU_op : OpNormLe U 1 := opNormLe_of_gram_loewnerLe zero_le_one (by simpa using hU_loew)
  have hAP_loew : LoewnerLe (APᴴ * AP) 1 := fun w => by
    rw [← Matrix.mulVec_mulVec, cInner_mulVec_right, Matrix.conjTranspose_conjTranspose, cInner_self_re, Matrix.one_mulVec, cInner_self_re]
    have hAPw : vecNormSq (AP *ᵥ w) = α * vecNormSq (P *ᵥ (Minv *ᵥ w)) := by
      have hpm : (P * posDefInvSqrt (regMat X P β α) hM) *ᵥ w = P *ᵥ (Minv *ᵥ w) := (Matrix.mulVec_mulVec _ _ _).symm
      simp only [AP, Matrix.smul_mulVec, vecNormSq_smul, Complex.norm_of_nonneg (Real.sqrt_nonneg α), Real.sq_sqrt hα, hpm]
    rw [hAPw]; linarith [hUM w, vecNormSq_nonneg (U *ᵥ w), mul_nonneg hβ (vecNormSq_nonneg (Minv *ᵥ w))]
  have hAP_op : OpNormLe AP 1 := opNormLe_of_gram_loewnerLe zero_le_one (by simpa using hAP_loew)
  have h1mU_op : OpNormLe (1 - Uᴴ * U) 1 := by
    let Q := 1 - Uᴴ * U
    have hQH : Q.IsHermitian := by unfold Q Matrix.IsHermitian; simp [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul]
    have hQ_eig : ∀ i : B, 0 ≤ hQH.eigenvalues i ∧ hQH.eigenvalues i ≤ 1 := fun i => by
      let v := ⇑(hQH.eigenvectorBasis i); have hv1 : vecNormSq v = 1 := vecNormSq_eigenvectorBasis hQH i
      have hquad : (cInner v (Q *ᵥ v)).re = hQH.eigenvalues i := by rw [mulVec_eigenvectorBasis_csmul hQH i, cInner_smul_right, cInner_self, hv1]; simp
      have hUv : (cInner v ((Uᴴ * U) *ᵥ v)).re = vecNormSq (U *ᵥ v) := by
        rw [← Matrix.mulVec_mulVec, cInner_mulVec_right, Matrix.conjTranspose_conjTranspose, cInner_self_re]
      have hsplit : (cInner v (Q *ᵥ v)).re = vecNormSq v - vecNormSq (U *ᵥ v) := by
        simp only [Q, Matrix.sub_mulVec, Matrix.one_mulVec, cInner_sub_right, Complex.sub_re, cInner_self_re, hUv]
      have hle1 : vecNormSq (U *ᵥ v) ≤ 1 := by simpa [hv1] using (opNormLe_iff_sq U zero_le_one).mp hU_op v
      rw [← hquad, hsplit, hv1]; exact ⟨by linarith, by linarith [vecNormSq_nonneg (U *ᵥ v)]⟩
    rw [opNormLe_iff_sq Q zero_le_one]; intro v; let αc : B → ℂ := fun i => cInner (⇑(hQH.eigenvectorBasis i)) v
    have hv : v = ∑ i : B, αc i • ⇑(hQH.eigenvectorBasis i) := eq_sum_eigenvectorBasis hQH v
    have hQv : Q *ᵥ v = ∑ i : B, (αc i * (hQH.eigenvalues i : ℂ)) • ⇑(hQH.eigenvectorBasis i) := by
      conv_lhs => rw [hv]
      rw [Matrix.mulVec_sum]; exact Finset.sum_congr rfl fun i _ => by rw [Matrix.mulVec_smul, mulVec_eigenvectorBasis_csmul hQH i, smul_smul]
    rw [hQv, vecNormSq_linearComb_eigenvectorBasis hQH, one_pow, one_mul]
    conv_rhs => rw [hv, vecNormSq_linearComb_eigenvectorBasis hQH]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [norm_mul, mul_pow, Complex.norm_of_nonneg (hQ_eig i).1]; have hsq1 : hQH.eigenvalues i ^ 2 ≤ 1 := by nlinarith [(hQ_eig i).1, (hQ_eig i).2]
    simpa using mul_le_mul_of_nonneg_left hsq1 (sq_nonneg ‖αc i‖)
  exact ⟨hU_loew, hU_op, hAP_loew, hAP_op, h1mU_op⟩
omit [DecidableEq Ω] in
/-- Basic score bounds: `0 ≤ m_i ≤ 1`, `m_i = (U Uᴴ)_{ii}`, and `∑_{i ∈ R} m_i ≤ |B|`. -/
theorem rowScore_basic_bounds {R B : Type*} [Fintype R] [Fintype B] [DecidableEq B]
    (X : Matrix R B ℂ) (P : Matrix Ω B ℂ) {β α : ℝ} (hβ : 0 ≤ β) (hα : 0 ≤ α) (hM : (regMat X P β α).PosDef) :
    (∀ i : R, 0 ≤ rowScore X P β α hM i) ∧ (∀ i : R, rowScore X P β α hM i ≤ 1) ∧
    (∀ i : R, (rowScore X P β α hM i : ℂ) = (scoreMat X P β α hM * (scoreMat X P β α hM)ᴴ) i i) ∧
    totalScore X P β α hM ≤ (Fintype.card B : ℝ) := by
  let U := scoreMat X P β α hM; have ⟨hU_loew, hU_op, _, _, _⟩ := scoreMat_contraction_bounds X P hβ hα hM
  have hdiag : ∀ i : R, (rowScore X P β α hM i : ℂ) = (U * Uᴴ) i i := fun i => by
    unfold rowScore vecNormSq matRow; rw [Complex.ofReal_sum, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.conjTranspose_apply, Complex.star_def, mul_comm, Complex.conj_mul', Complex.ofReal_pow]
  have hle1 : ∀ i : R, rowScore X P β α hM i ≤ 1 := fun i => by
    classical
    have hr := vecNorm_matRow_le_of_opNormLe hU_op i; have hsq := sq_le_sq' (by linarith [vecNorm_nonneg (matRow U i)]) hr
    simpa [rowScore, vecNorm_sq] using hsq
  have htot : totalScore X P β α hM ≤ (Fintype.card B : ℝ) := by
    have htr : totalScore X P β α hM = (Matrix.trace (Uᴴ * U)).re := by rw [← hsNormSq_eq_trace_conjTranspose_mul U]; rfl
    rw [htr, Matrix.trace, Complex.re_sum]
    calc ∑ j : B, ((Uᴴ * U) j j).re ≤ ∑ _j : B, (1 : ℝ) := Finset.sum_le_sum fun j _ => by
          have hv := hU_loew (Pi.single j 1)
          have h1 : cInner (Pi.single j (1 : ℂ)) ((Uᴴ * U) *ᵥ Pi.single j 1) = (Uᴴ * U) j j := by simp [cInner, Pi.single_apply]
          have h2 : cInner (Pi.single j (1 : ℂ)) ((1 : Matrix B B ℂ) *ᵥ Pi.single j 1) = 1 := by simp [cInner, Pi.single_apply]
          rw [h1, h2, Complex.one_re] at hv; exact hv
      _ = (Fintype.card B : ℝ) := by simp
  exact ⟨fun i => vecNormSq_nonneg _, hle1, hdiag, htot⟩
omit [DecidableEq Ω] in
/-- **Exact Variational Characterization of Row Score `m_i`:** 1. For EVERY `v : B → ℂ`, `‖(X *ᵥ v) i‖² ≤
m_i * (‖X v‖₂² + β ‖v‖₂² + α ‖P v‖₂²)`. 2. Equality is achieved at `v₀ = M^{-1/2} (star U_{i:})`, with `‖(X *ᵥ v₀) i‖² = m_i²` and `‖X
v₀‖₂² + β ‖v₀‖₂² + α ‖P v₀‖₂² = m_i`. 3. Consequently `m_i` is antitone in `(β, α)`. -/
theorem rowScore_variational_and_mono {R B : Type*} [Fintype R] [Fintype B] [DecidableEq B]
    (X : Matrix R B ℂ) (P : Matrix Ω B ℂ) (β α : ℝ) (hM : (regMat X P β α).PosDef) (i : R) :
    (∀ v : B → ℂ, ‖(X *ᵥ v) i‖ ^ 2 ≤
      rowScore X P β α hM i * (vecNormSq (X *ᵥ v) + β * vecNormSq v + α * vecNormSq (P *ᵥ v))) ∧
    (∃ v₀ : B → ℂ,
      ‖(X *ᵥ v₀) i‖ ^ 2 = (rowScore X P β α hM i) ^ 2 ∧
      vecNormSq (X *ᵥ v₀) + β * vecNormSq v₀ + α * vecNormSq (P *ᵥ v₀) = rowScore X P β α hM i) := by
  let Msqrt := posDefSqrt (regMat X P β α) hM; let Minv := posDefInvSqrt (regMat X P β α) hM; let U := scoreMat X P β α hM
  have hMsqrtH : Msqrtᴴ = Msqrt := (posDefSqrt_isHermitian (regMat X P β α) hM).eq
  have hquad_sqrt : ∀ v : B → ℂ, vecNormSq (X *ᵥ v) + β * vecNormSq v + α * vecNormSq (P *ᵥ v) = vecNormSq (Msqrt *ᵥ v) := fun v => by
    rw [← regMat_quadForm X P β α v]; have hsq : Msqrt * Msqrt = regMat X P β α := posDefSqrt_mul_self (regMat X P β α) hM
    rw [← hsq, ← Matrix.mulVec_mulVec, cInner_mulVec_right, hMsqrtH, cInner_self_re]
  have hXv_eq : ∀ v : B → ℂ, (X *ᵥ v) i = cInner (vecConj (matRow U i)) (Msqrt *ᵥ v) := fun v => by
    have hUM : U * Msqrt = X := by simp only [U, scoreMat, Msqrt, Matrix.mul_assoc, posDefInvSqrt_mul_sqrt, Matrix.mul_one]
    have h1 : (X *ᵥ v) i = (U *ᵥ (Msqrt *ᵥ v)) i := by rw [Matrix.mulVec_mulVec, hUM]
    rw [h1]; unfold cInner vecConj matRow Matrix.mulVec dotProduct; exact Finset.sum_congr rfl fun j _ => by simp
  constructor
  · intro v
    rw [hquad_sqrt v, hXv_eq v]; have hcs := norm_cInner_le (vecConj (matRow U i)) (Msqrt *ᵥ v)
    have hnn : - (vecNorm (vecConj (matRow U i)) * vecNorm (Msqrt *ᵥ v)) ≤ ‖cInner (vecConj (matRow U i)) (Msqrt *ᵥ v)‖ := by
      linarith [norm_nonneg (cInner (vecConj (matRow U i)) (Msqrt *ᵥ v)),
        mul_nonneg (vecNorm_nonneg (vecConj (matRow U i))) (vecNorm_nonneg (Msqrt *ᵥ v))]
    have hsq := sq_le_sq' hnn hcs; rwa [mul_pow, vecNorm_vecConj, vecNorm_sq, vecNorm_sq] at hsq
  · let w₀ : B → ℂ := vecConj (matRow U i)
    refine ⟨Minv *ᵥ w₀, ?_, ?_⟩
    · have hMw : Msqrt *ᵥ (Minv *ᵥ w₀) = w₀ := by
        rw [Matrix.mulVec_mulVec, posDefSqrt_mul_invSqrt, Matrix.one_mulVec]
      rw [hXv_eq, hMw, cInner_self, Complex.norm_of_nonneg (vecNormSq_nonneg w₀), vecNormSq_vecConj]; rfl
    · rw [hquad_sqrt, Matrix.mulVec_mulVec, posDefSqrt_mul_invSqrt, Matrix.one_mulVec, vecNormSq_vecConj]
      rfl
omit [DecidableEq Ω] in
/-- Exact monotonicity of row scores in regularization parameters `(β, α)`: increasing `β` or `α` can only decrease `m_i`.
-/
theorem rowScore_antitone_params {R B : Type*} [Fintype R] [Fintype B] [DecidableEq B]
    (X : Matrix R B ℂ) (P : Matrix Ω B ℂ) {β₁ β₂ α₁ α₂ : ℝ} (hβ : β₁ ≤ β₂) (hα : α₁ ≤ α₂)
    (hM₁ : (regMat X P β₁ α₁).PosDef) (hM₂ : (regMat X P β₂ α₂).PosDef) (i : R) :
    rowScore X P β₂ α₂ hM₂ i ≤ rowScore X P β₁ α₁ hM₁ i := by
  have h1 := (rowScore_variational_and_mono X P β₁ α₁ hM₁ i).1
  obtain ⟨v₀, hnum, hden⟩ := (rowScore_variational_and_mono X P β₂ α₂ hM₂ i).2
  have hden_le : vecNormSq (X *ᵥ v₀) + β₁ * vecNormSq v₀ + α₁ * vecNormSq (P *ᵥ v₀) ≤ rowScore X P β₂ α₂ hM₂ i := by
    rw [← hden]; have h1' : β₁ * vecNormSq v₀ ≤ β₂ * vecNormSq v₀ := mul_le_mul_of_nonneg_right hβ (vecNormSq_nonneg _)
    have h2' : α₁ * vecNormSq (P *ᵥ v₀) ≤ α₂ * vecNormSq (P *ᵥ v₀) := mul_le_mul_of_nonneg_right hα (vecNormSq_nonneg _); linarith
  have hstep := h1 v₀; rw [hnum] at hstep; have hm1_nn : 0 ≤ rowScore X P β₁ α₁ hM₁ i := vecNormSq_nonneg _
  have hmul : (rowScore X P β₂ α₂ hM₂ i) ^ 2 ≤ rowScore X P β₁ α₁ hM₁ i * rowScore X P β₂ α₂ hM₂ i :=
    hstep.trans (mul_le_mul_of_nonneg_left hden_le hm1_nn)
  by_cases h0 : rowScore X P β₂ α₂ hM₂ i = 0
  · rw [h0]; exact hm1_nn
  · have hpos : 0 < rowScore X P β₂ α₂ hM₂ i := lt_of_le_of_ne (vecNormSq_nonneg _) (Ne.symm h0)
    nlinarith

/-! ### Resolvent Energy Shift, Woodbury Transfer & Score Perturbation -/
/-- **Energy-Shift Resolvent Bound:** for `G = (H_y - E)⁻¹`, `G' = (H_y - (E + w))⁻¹`, `G' - G = w G' G`,
if `|w| * C_G ≤ 1/2` then `‖G'‖_op ≤ 2 C_G`, and on the active set `A₀` `‖(G' - G)_{A₀ A₀}‖_op ≤ |w| * √(C_G * C_G') / (c * t)`. -/
theorem resolvent_energy_shift_bound (H₀ : Matrix Ω Ω ℝ) (hH₀ : H₀ᵀ = H₀)
    (D_vec : Ω → ℝ) (hD_nn : ∀ i, 0 ≤ D_vec i) (A₀ : Finset Ω) (hD_supp : ∀ i ∉ A₀, D_vec i = 0) {c t C_G C_G' : ℝ}
    (hc : 0 < c) (ht : 0 < t) (hD_A : ∀ i ∈ A₀, c * t ≤ D_vec i) (E w : ℝ) (G G' : Matrix Ω Ω ℂ) (hAG : shiftedDissipativeOp H₀ D_vec E * G = 1)
    (hGA : G * shiftedDissipativeOp H₀ D_vec E = 1) (hAG' : shiftedDissipativeOp H₀ D_vec (E + w) * G' = 1)
    (hGA' : G' * shiftedDissipativeOp H₀ D_vec (E + w) = 1) (hGC : OpNormLe G C_G) (hGC' : OpNormLe G' C_G') :
    G' - G = (w : ℂ) • (G' * G) ∧ (|w| * C_G ≤ 1 / 2 → OpNormLe G' (2 * C_G)) ∧
    OpNormLe (submat (G' - G) A₀ A₀) (|w| * Real.sqrt (C_G' * C_G) * (c * t)⁻¹) := by
  have hdiff_op : shiftedDissipativeOp H₀ D_vec (E + w) - shiftedDissipativeOp H₀ D_vec E = -((w : ℂ) • (1 : Matrix Ω Ω ℂ)) := by
    ext i j; simp only [shiftedDissipativeOp, Matrix.sub_apply, Matrix.smul_apply, Matrix.neg_apply,
      smul_eq_mul, Complex.ofReal_add]
    ring
  have hres : G' - G = (w : ℂ) • (G' * G) := by
    have h := inv_sub_inv_eq _ _ G G' hAG hGA'
    rw [hdiff_op, Matrix.mul_neg, Matrix.neg_mul, neg_neg, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul] at h; exact h
  have h2CG : |w| * C_G ≤ 1 / 2 → OpNormLe G' (2 * C_G) := fun hhalf => by
    have h1 : (1 - (w : ℂ) • G) * G' = G := by
      have : G' - (w : ℂ) • (G * G') = G := by
        have hresR : G' - G = (w : ℂ) • (G * G') := by
          have h := inv_sub_inv_eq _ _ G' G hAG' hGA
          rw [show shiftedDissipativeOp H₀ D_vec E - shiftedDissipativeOp H₀ D_vec (E + w) = (w : ℂ) • (1 : Matrix Ω Ω ℂ) by have := congrArg Neg.neg hdiff_op; simpa [neg_sub] using this, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul] at h
          have := congrArg Neg.neg h; simpa [neg_sub] using this
        calc G' - (w : ℂ) • (G * G') = G' - (G' - G) := by rw [← hresR]
          _ = G := by abel
      simpa [Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul] using this
    have hwG : OpNormLe (-((w : ℂ) • G)) (1 / 2) := by
      have h := opNormLe_neg (opNormLe_smul (w : ℂ) hGC); rw [Complex.norm_real, Real.norm_eq_abs] at h; exact opNormLe_mono h hhalf
    obtain ⟨P, _, hPL, hPop⟩ := exists_inv_one_add_of_opNormLe hwG (by norm_num : (1 / 2 : ℝ) < 1)
    have hPop2 : OpNormLe P 2 := by
      have : (1 - (1 / 2 : ℝ))⁻¹ = 2 := by norm_num
      rwa [this] at hPop
    have hG'eq : G' = P * G := by
      calc G' = (P * (1 + -((w : ℂ) • G))) * G' := by rw [hPL, Matrix.one_mul]
        _ = P * ((1 - (w : ℂ) • G) * G') := by rw [← sub_eq_add_neg, Matrix.mul_assoc]
        _ = P * G := by rw [h1]
    rw [hG'eq]; exact opNormLe_mul hPop2 hGC
  have hosc : OpNormLe (submat (G' - G) A₀ A₀) (|w| * Real.sqrt (C_G' * C_G) * (c * t)⁻¹) := by
    have hpkg := scattering_eq5_package H₀ hH₀ D_vec hD_nn A₀ hD_supp E G hAG hGA
    have hpkg' := scattering_eq5_package H₀ hH₀ D_vec hD_nn A₀ hD_supp (E + w) G' hAG' hGA'; let F := weightedGreenCol D_vec A₀ G
    let F' := weightedGreenCol D_vec A₀ G'; have hFop : OpNormLe F (Real.sqrt C_G) := hpkg.2.2.2.2.2.2.1 C_G hGC
    have hF'op : OpNormLe F' (Real.sqrt C_G') := hpkg'.2.2.2.2.2.2.1 C_G' hGC'
    let Winvinv : Matrix {i // i ∈ A₀} {i // i ∈ A₀} ℂ := Matrix.diagonal (fun i => (((Real.sqrt (D_vec i.1))⁻¹ : ℝ) : ℂ))
    have hct : 0 < c * t := mul_pos hc ht
    have hWinv_op : OpNormLe Winvinv (Real.sqrt (c * t))⁻¹ :=
      opNormLe_diagonal _ (inv_nonneg.mpr (Real.sqrt_nonneg _)) fun i => by
        rw [Complex.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]; exact inv_anti₀ (Real.sqrt_pos.mpr hct) (Real.sqrt_le_sqrt (hD_A i.1 i.2))
    have hfac : submat (G' - G) A₀ A₀ = (w : ℂ) • (Winvinv * F'ᵀ * F * Winvinv) := by
      rw [hres]; ext i j
      have hWF' : ∀ a : {x // x ∈ A₀}, ∀ k : Ω, (Winvinv * F'ᵀ) a k = G' a.1 k := fun a k => by
        rw [Matrix.diagonal_mul]; simp only [Matrix.transpose_apply, F', weightedGreenCol]
        have hG'T : G' k a.1 = G' a.1 k := congrFun (congrFun hpkg'.1 a.1) k
        have hsa : (Real.sqrt (D_vec a.1) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (hct.trans_le (hD_A a.1 a.2))).ne'
        rw [hG'T, Complex.ofReal_inv]; field_simp [hsa]
      have hFW : ∀ k : Ω, ∀ b : {x // x ∈ A₀}, (F * Winvinv) k b = G k b.1 := fun k b => by
        rw [Matrix.mul_diagonal]; simp only [F, weightedGreenCol]
        have hsb : (Real.sqrt (D_vec b.1) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (hct.trans_le (hD_A b.1 b.2))).ne'
        rw [Complex.ofReal_inv]; field_simp [hsb]
      have hassoc : Winvinv * F'ᵀ * F * Winvinv = (Winvinv * F'ᵀ) * (F * Winvinv) := by simp only [Matrix.mul_assoc]
      rw [hassoc]; simp only [submat, Matrix.smul_apply, Matrix.mul_apply, smul_eq_mul, hWF', hFW]
    rw [hfac]
    have h1 := opNormLe_smul (w : ℂ)
      (opNormLe_mul (opNormLe_mul (opNormLe_mul hWinv_op (opNormLe_transpose hF'op)) hFop) hWinv_op)
    rw [Complex.norm_real, Real.norm_eq_abs] at h1
    have hconst : |w| * ((Real.sqrt (c * t))⁻¹ * Real.sqrt C_G' * Real.sqrt C_G * (Real.sqrt (c * t))⁻¹) =
        |w| * Real.sqrt (C_G' * C_G) * (c * t)⁻¹ := by
      have hsq : (Real.sqrt (c * t))⁻¹ * (Real.sqrt (c * t))⁻¹ = (c * t)⁻¹ := by rw [← mul_inv, Real.mul_self_sqrt hct.le]
      have hsr : Real.sqrt C_G' * Real.sqrt C_G = Real.sqrt (C_G' * C_G) := (Real.sqrt_mul hGC'.1 C_G).symm
      calc |w| * ((Real.sqrt (c * t))⁻¹ * Real.sqrt C_G' * Real.sqrt C_G * (Real.sqrt (c * t))⁻¹)
          = |w| * (Real.sqrt C_G' * Real.sqrt C_G) * ((Real.sqrt (c * t))⁻¹ * (Real.sqrt (c * t))⁻¹) := by ring
        _ = |w| * Real.sqrt (C_G' * C_G) * (c * t)⁻¹ := by rw [hsr, hsq]
    rwa [hconst] at h1
  exact ⟨hres, h2CG, hosc⟩
/-- **Exact Diagonal-Block Woodbury Identity:** for a diagonal perturbation `V_T` supported on `T ⊆
Ω`, `K := I_T + G⁰_{TT} V_T` and `K⁻¹ = I_T - G_{TT} V_T` satisfy `K * K⁻¹ = I_T`, `K⁻¹ * K = I_T`, and `G = G⁰ - G⁰_{:T} V_T K⁻¹
G⁰_{T:}` (for arbitrary block projections `S₁, S₂`). -/
theorem woodbury_diag_block_identity (A₀ G₀ G : Matrix Ω Ω ℂ) (T S₁ S₂ : Finset Ω)
    (vT : Ω → ℂ) (hv_supp : ∀ i ∉ T, vT i = 0) (_hA0 : A₀ * G₀ = 1) (hG0A : G₀ * A₀ = 1)
    (hAG : (A₀ + Matrix.diagonal vT) * G = 1) (hGA : G * (A₀ + Matrix.diagonal vT) = 1) :
    let V_T : Matrix {i // i ∈ T} {i // i ∈ T} ℂ := Matrix.diagonal (fun i => vT i.1)
    let K : Matrix {i // i ∈ T} {i // i ∈ T} ℂ := 1 + submat G₀ T T * V_T; let Kinv : Matrix {i // i ∈ T} {i // i ∈ T} ℂ := 1 - submat G T T * V_T
    K * Kinv = 1 ∧ Kinv * K = 1 ∧
    submat G S₁ S₂ = submat G₀ S₁ S₂ - submat G₀ S₁ T * V_T * Kinv * submat G₀ T S₂ ∧
    G = G₀ - (Matrix.of fun i (k : {x // x ∈ T}) => G₀ i k.1) * V_T * Kinv *
      (Matrix.of fun (k : {x // x ∈ T}) j => G₀ k.1 j) := by
  intro V_T K Kinv; let D := Matrix.diagonal vT
  have hres1 : G - G₀ = -(G₀ * D * G) := by
    have hL : A₀ * G = 1 - D * G := eq_sub_of_add_eq (by simpa [Matrix.add_mul] using hAG)
    calc G - G₀ = G₀ * (A₀ * G) - G₀ * 1 := by rw [← Matrix.mul_assoc, hG0A, Matrix.one_mul, Matrix.mul_one]
      _ = -(G₀ * D * G) := by rw [hL, Matrix.mul_sub, Matrix.mul_assoc]; abel
  have hmul_D : ∀ (M N : Matrix Ω Ω ℂ) (i j : Ω), (M * D * N) i j = ∑ k : {x // x ∈ T}, (M i k.1 * vT k.1) * N k.1 j := fun M N i j => by
    rw [Matrix.mul_apply, ← Finset.sum_subset (Finset.subset_univ T)]
    · rw [← Finset.sum_coe_sort T (fun k => (M * D) i k * N k j)]
      exact Finset.sum_congr rfl fun k _ => by simp [D, Matrix.mul_diagonal]
    · intro k _ hk; simp [D, Matrix.mul_diagonal, hv_supp k hk]
  have hK1 : K * Kinv = 1 := by
    ext i j; have h1 := congrFun (congrFun hres1 i.1) j.1; simp only [Matrix.sub_apply, Matrix.neg_apply, hmul_D] at h1
    have hK_ent : ∀ a b : {x // x ∈ T}, K a b = (if a = b then (1 : ℂ) else 0) + G₀ a.1 b.1 * vT b.1 :=
      fun a b => by simp [K, V_T, Matrix.mul_diagonal, submat, Matrix.one_apply]
    have hKinv_ent : ∀ a b : {x // x ∈ T}, Kinv a b = (if a = b then (1 : ℂ) else 0) - G a.1 b.1 * vT b.1 :=
      fun a b => by simp [Kinv, V_T, Matrix.mul_diagonal, submat, Matrix.one_apply]
    rw [Matrix.mul_apply, Matrix.one_apply]; simp_rw [hK_ent, hKinv_ent]
    have hsum : ∑ k : {x // x ∈ T}, ((if i = k then (1 : ℂ) else 0) + G₀ i.1 k.1 * vT k.1) *
          ((if k = j then (1 : ℂ) else 0) - G k.1 j.1 * vT j.1) =
        (if i = j then (1 : ℂ) else 0) +
          (G₀ i.1 j.1 - G i.1 j.1 - ∑ k : {x // x ∈ T}, (G₀ i.1 k.1 * vT k.1) * G k.1 j.1) * vT j.1 := by
      have hpt : ∀ k : {x // x ∈ T}, ((if i = k then (1 : ℂ) else 0) + G₀ i.1 k.1 * vT k.1) *
            ((if k = j then (1 : ℂ) else 0) - G k.1 j.1 * vT j.1) =
          (if i = k then (if k = j then (1 : ℂ) else 0) else 0) -
          (if i = k then G k.1 j.1 * vT j.1 else 0) +
          (if k = j then G₀ i.1 k.1 * vT k.1 else 0) -
          ((G₀ i.1 k.1 * vT k.1) * G k.1 j.1) * vT j.1 := fun k => by
        by_cases hik : i = k
        · subst hik; by_cases hkj : i = j <;> simp [hkj] <;> ring
        · by_cases hkj : k = j
          · subst hkj; simp [hik]; ring
          · simp [hik, hkj]; ring
      simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_sub_distrib]
      simp only [Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, ← Finset.sum_mul]; ring
    rw [hsum]; linear_combination -vT j.1 * h1
  have hK2 : Kinv * K = 1 := AndersonTools.Replay.matrix_mul_eq_one_comm K Kinv hK1
  let G0col : Matrix Ω {x // x ∈ T} ℂ := Matrix.of fun i k => G₀ i k.1; let G0row : Matrix {x // x ∈ T} Ω ℂ := Matrix.of fun k j => G₀ k.1 j
  let Grow : Matrix {x // x ∈ T} Ω ℂ := Matrix.of fun k j => G k.1 j
  have hV_mul : ∀ (i : Ω) (j : Ω), (G₀ * D * G) i j = (G0col * V_T * Grow) i j := fun i j => by
    rw [hmul_D, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hcol : (G0col * V_T) i k = G₀ i k.1 * vT k.1 := by rw [Matrix.mul_diagonal]; rfl
    rw [hcol]; rfl
  have hKT_row : K * Grow = G0row := by
    ext i j; have h1 := congrFun (congrFun hres1 i.1) j; simp only [Matrix.sub_apply, Matrix.neg_apply, hmul_D] at h1
    have hmul_K : (K * Grow) i j = Grow i j + ∑ k : {x // x ∈ T}, (G₀ i.1 k.1 * vT k.1) * Grow k j := by
      have hadd : K * Grow = (1 : Matrix {x // x ∈ T} {x // x ∈ T} ℂ) * Grow + (submat G₀ T T * V_T) * Grow := Matrix.add_mul _ _ _
      rw [hadd, Matrix.one_mul, Matrix.add_apply, Matrix.mul_apply]; congr 1; exact Finset.sum_congr rfl fun k _ => by rw [Matrix.mul_diagonal]; rfl
    rw [hmul_K]; simp only [Grow, G0row, Matrix.of_apply]
    linear_combination h1
  have hGrow_eq : Grow = Kinv * G0row := by
    calc Grow = (Kinv * K) * Grow := by rw [hK2, Matrix.one_mul]
      _ = Kinv * (K * Grow) := Matrix.mul_assoc _ _ _
      _ = Kinv * G0row := by rw [hKT_row]
  have hGfull : G = G₀ - G0col * V_T * Kinv * G0row := by
    ext i j; have h1 := congrFun (congrFun hres1 i) j; simp only [Matrix.sub_apply, Matrix.neg_apply, hV_mul, hGrow_eq] at h1 ⊢
    have hassoc : (G0col * V_T * (Kinv * G0row)) i j = (G0col * V_T * Kinv * G0row) i j := by simp only [Matrix.mul_assoc]
    rw [← hassoc]; linear_combination h1
  have hGsub : submat G S₁ S₂ = submat G₀ S₁ S₂ - submat G₀ S₁ T * V_T * Kinv * submat G₀ T S₂ := by
    ext i j; have h1 := congrFun (congrFun hGfull i.1) j.1
    have hcol : ∀ a : {x // x ∈ T}, (G0col * V_T) i.1 a = (submat G₀ S₁ T * V_T) i a := fun a => by simp [G0col, V_T, submat, Matrix.mul_diagonal]
    have hmid : ∀ b : {x // x ∈ T}, (G0col * V_T * Kinv) i.1 b = (submat G₀ S₁ T * V_T * Kinv) i b := fun b => by simp only [Matrix.mul_apply, hcol]
    change G i.1 j.1 = G₀ i.1 j.1 - ∑ b : {x // x ∈ T}, (submat G₀ S₁ T * V_T * Kinv) i b * G₀ b.1 j.1
    simpa only [Matrix.sub_apply, Matrix.mul_apply, hmid, G0row, Matrix.of_apply] using h1
  have _ := hGA; exact ⟨hK1, hK2, hGsub, hGfull⟩
/-- **Energy-Shift Bounds on `X` and `P`:** for `G' - G = w G' G`, `X = 2i W_R G_{RB} W_B`, `P =
G_{:B} W_B`: 1. `‖(X' - X) v‖₂ ≤ 2 |w| √(‖G'‖_op) ‖P v‖₂` 2. `‖(P' - P) v‖₂ ≤ |w| ‖G'‖_op ‖P v‖₂`. -/
theorem energy_shift_X_P_bounds (H₀ : Matrix Ω Ω ℝ) (hH₀ : H₀ᵀ = H₀) (D_vec : Ω → ℝ) (hD_nn : ∀ i, 0 ≤ D_vec i) (A B R : Finset Ω)
    (hD_supp : ∀ i ∉ A, D_vec i = 0) (hBA : B ⊆ A) (hRA : R ⊆ A) (hdisj : Disjoint B R) (E w : ℝ) (G G' : Matrix Ω Ω ℂ) {C_G' : ℝ}
    (hAG : shiftedDissipativeOp H₀ D_vec E * G = 1) (_hGA : G * shiftedDissipativeOp H₀ D_vec E = 1)
    (hAG' : shiftedDissipativeOp H₀ D_vec (E + w) * G' = 1) (hGA' : G' * shiftedDissipativeOp H₀ D_vec (E + w) = 1) (hGC' : OpNormLe G' C_G') :
    let X : Matrix {i // i ∈ R} {j // j ∈ B} ℂ := fun i j => (2 * Complex.I) * (Real.sqrt (D_vec i.1) : ℂ) * G i.1 j.1 * (Real.sqrt (D_vec j.1) : ℂ)
    let X' : Matrix {i // i ∈ R} {j // j ∈ B} ℂ := fun i j => (2 * Complex.I) * (Real.sqrt (D_vec i.1) : ℂ) * G' i.1 j.1 * (Real.sqrt (D_vec j.1) : ℂ)
    let P := weightedGreenCol D_vec B G; let P' := weightedGreenCol D_vec B G'; (∀ v : {j // j ∈ B} → ℂ, (P' - P) *ᵥ v = (w : ℂ) • (G' *ᵥ (P *ᵥ v))) ∧
    (∀ v : {j // j ∈ B} → ℂ, vecNorm ((P' - P) *ᵥ v) ≤ |w| * C_G' * vecNorm (P *ᵥ v)) ∧
    (∀ v : {j // j ∈ B} → ℂ, vecNorm ((X' - X) *ᵥ v) ≤ 2 * |w| * Real.sqrt C_G' * vecNorm (P *ᵥ v)) := by
  intro X X' P P'
  have hdiff_op : shiftedDissipativeOp H₀ D_vec (E + w) - shiftedDissipativeOp H₀ D_vec E = -((w : ℂ) • (1 : Matrix Ω Ω ℂ)) := by
    ext i j; simp only [shiftedDissipativeOp, Matrix.sub_apply, Matrix.smul_apply, Matrix.neg_apply,
      smul_eq_mul, Complex.ofReal_add]; ring
  have hres : G' - G = (w : ℂ) • (G' * G) := by
    have h := inv_sub_inv_eq _ _ G G' hAG hGA'
    rw [hdiff_op, Matrix.mul_neg, Matrix.neg_mul, neg_neg, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul] at h; exact h
  have hPdiff : ∀ v : {j // j ∈ B} → ℂ, (P' - P) *ᵥ v = (w : ℂ) • (G' *ᵥ (P *ᵥ v)) := fun v => by
    funext i; rw [Matrix.sub_mulVec, Pi.sub_apply]
    simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, P, P', weightedGreenCol]; rw [Finset.mul_sum]
    calc ∑ j : {x // x ∈ B}, G' i j.1 * (Real.sqrt (D_vec j.1) : ℂ) * v j - ∑ j : {x // x ∈ B}, G i j.1 * (Real.sqrt (D_vec j.1) : ℂ) * v j
        = ∑ j : {x // x ∈ B}, (G' - G) i j.1 * ((Real.sqrt (D_vec j.1) : ℂ) * v j) := by
          rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun j _ => by simp; ring
      _ = ∑ j : {x // x ∈ B}, ((w : ℂ) * ∑ k : Ω, G' i k * G k j.1) * ((Real.sqrt (D_vec j.1) : ℂ) * v j) := by
          exact Finset.sum_congr rfl fun j _ => by rw [hres]; simp [Matrix.mul_apply]
      _ = ∑ k : Ω, (w : ℂ) * (G' i k * ∑ j : {x // x ∈ B}, G k j.1 * (Real.sqrt (D_vec j.1) : ℂ) * v j) := by
          simp_rw [Finset.mul_sum, Finset.sum_mul]; rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => by ring
  have hPbound : ∀ v : {j // j ∈ B} → ℂ, vecNorm ((P' - P) *ᵥ v) ≤ |w| * C_G' * vecNorm (P *ᵥ v) := fun v => by
    rw [hPdiff v, vecNorm_smul, Complex.norm_real, Real.norm_eq_abs, mul_assoc]; exact mul_le_mul_of_nonneg_left (hGC'.2 (P *ᵥ v)) (abs_nonneg w)
  have hpkg' := scattering_eq5_package H₀ hH₀ D_vec hD_nn A hD_supp (E + w) G' hAG' hGA'
  have hF'op : OpNormLe (weightedGreenCol D_vec A G') (Real.sqrt C_G') := hpkg'.2.2.2.2.2.2.1 C_G' hGC'
  have hF'R_op : OpNormLe (weightedGreenCol D_vec R G')ᵀ (Real.sqrt C_G') := by
    have hF'R : OpNormLe (weightedGreenCol D_vec R G') (Real.sqrt C_G') := by
      rw [opNormLe_iff_sq _ (Real.sqrt_nonneg C_G')]; intro z; let zA : {x // x ∈ A} → ℂ := fun x => if hx : x.1 ∈ R then z ⟨x.1, hx⟩ else 0
      have hzA_norm : vecNormSq zA = vecNormSq z := by
        unfold vecNormSq
        have h1 : ∑ x : {a // a ∈ A}, ‖zA x‖ ^ 2 = ∑ x ∈ A, if hx : x ∈ R then ‖z ⟨x, hx⟩‖ ^ 2 else 0 := by
          rw [← Finset.sum_coe_sort A]; exact Finset.sum_congr rfl fun x _ => by dsimp [zA]; split_ifs <;> simp
        rw [h1, ← Finset.sum_subset hRA]
        · rw [← Finset.sum_coe_sort R]; exact Finset.sum_congr rfl fun x _ => by simp [x.2]
        · intro x _ hx; simp [hx]
      have hmul_eq : weightedGreenCol D_vec R G' *ᵥ z = weightedGreenCol D_vec A G' *ᵥ zA := by
        funext i; simp only [Matrix.mulVec, dotProduct, weightedGreenCol]; symm
        have h1 : ∑ x : {a // a ∈ A}, G' i x.1 * (Real.sqrt (D_vec x.1) : ℂ) * zA x =
            ∑ x ∈ A, if hx : x ∈ R then G' i x * (Real.sqrt (D_vec x) : ℂ) * z ⟨x, hx⟩ else 0 := by
          rw [← Finset.sum_coe_sort A]; exact Finset.sum_congr rfl fun x _ => by dsimp [zA]; split_ifs <;> simp
        rw [h1, ← Finset.sum_subset hRA]
        · rw [← Finset.sum_coe_sort R]; exact Finset.sum_congr rfl fun x _ => by simp [x.2]
        · intro x _ hx; simp [hx]
      rw [hmul_eq, ← hzA_norm]; exact (opNormLe_iff_sq _ (Real.sqrt_nonneg C_G')).mp hF'op zA
    exact opNormLe_transpose hF'R
  have hXdiff : ∀ v : {j // j ∈ B} → ℂ, (X' - X) *ᵥ v = ((2 * Complex.I) * (w : ℂ)) • ((weightedGreenCol D_vec R G')ᵀ *ᵥ (P *ᵥ v)) := fun v => by
    funext i; rw [Matrix.sub_mulVec, Pi.sub_apply]; have hPv := congrFun (hPdiff v) i.1; rw [Matrix.sub_mulVec, Pi.sub_apply] at hPv
    simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, X, X', Matrix.transpose_apply, weightedGreenCol, P, P'] at hPv ⊢
    have hG'T : ∀ k : Ω, G' i.1 k = G' k i.1 := fun k => (congrFun (congrFun hpkg'.1 i.1) k).symm
    have h1 : ∑ j : {x // x ∈ B}, 2 * Complex.I * (Real.sqrt (D_vec i.1) : ℂ) * G' i.1 j.1 * (Real.sqrt (D_vec j.1) : ℂ) * v j -
        ∑ j : {x // x ∈ B}, 2 * Complex.I * (Real.sqrt (D_vec i.1) : ℂ) * G i.1 j.1 * (Real.sqrt (D_vec j.1) : ℂ) * v j =
        (2 * Complex.I * (Real.sqrt (D_vec i.1) : ℂ)) *
          (∑ j : {x // x ∈ B}, G' i.1 j.1 * (Real.sqrt (D_vec j.1) : ℂ) * v j -
           ∑ j : {x // x ∈ B}, G i.1 j.1 * (Real.sqrt (D_vec j.1) : ℂ) * v j) := by
      rw [mul_sub, Finset.mul_sum, Finset.mul_sum]; congr 1 <;> exact Finset.sum_congr rfl fun j _ => by ring
    rw [h1, hPv, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hG'T k]; ring
  have _ := hBA; have _ := hdisj
  refine ⟨hPdiff, hPbound, fun v => ?_⟩
  rw [hXdiff v, vecNorm_smul, norm_mul, norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
  have hle := mul_le_mul_of_nonneg_left (hF'R_op.2 (P *ᵥ v)) (mul_nonneg zero_le_two (abs_nonneg w)); linarith
private lemma real_stacked_norm_pert {a a' da b2 p p' dp η : ℝ}
    (ha : 0 ≤ a) (ha' : 0 ≤ a') (hda : 0 ≤ da) (hb2 : 0 ≤ b2) (hp : 0 ≤ p) (hp' : 0 ≤ p') (hdp : 0 ≤ dp) (hη : 0 ≤ η)
    (h1 : a' ≤ a + da) (h2 : a ≤ a' + da) (h3 : p' ≤ p + dp) (h4 : p ≤ p' + dp) (hdiff : da ^ 2 + dp ^ 2 ≤ η ^ 2 * (a ^ 2 + b2 + p ^ 2)) :
    let N := Real.sqrt (a ^ 2 + b2 + p ^ 2); let N' := Real.sqrt (a' ^ 2 + b2 + p' ^ 2); (1 - η) * N ≤ N' ∧ N' ≤ (1 + η) * N := by
  intro N N'; have hN_nn : 0 ≤ N := Real.sqrt_nonneg _; have hN'_nn : 0 ≤ N' := Real.sqrt_nonneg _
  have hNsq : N ^ 2 = a ^ 2 + b2 + p ^ 2 := Real.sq_sqrt (by positivity); have hN'sq : N' ^ 2 = a' ^ 2 + b2 + p' ^ 2 := Real.sq_sqrt (by positivity)
  have hcs1 : a * da + p * dp ≤ η * N ^ 2 := by
    have hsq1 : (a * da + p * dp) ^ 2 ≤ (a ^ 2 + p ^ 2) * (da ^ 2 + dp ^ 2) := by nlinarith [sq_nonneg (a * dp - p * da)]
    have hsq2 : (a ^ 2 + p ^ 2) * (da ^ 2 + dp ^ 2) ≤ (η * N ^ 2) ^ 2 := by
      have : a ^ 2 + p ^ 2 ≤ N ^ 2 := by linarith
      calc (a ^ 2 + p ^ 2) * (da ^ 2 + dp ^ 2) ≤ N ^ 2 * (η ^ 2 * N ^ 2) := mul_le_mul this (by rw [hNsq]; exact hdiff) (by positivity) (sq_nonneg N)
        _ = (η * N ^ 2) ^ 2 := by ring
    nlinarith [mul_nonneg hη (sq_nonneg N)]
  have hcs2 : a' * da + p' * dp ≤ η * N' * N := by
    have hsq1 : (a' * da + p' * dp) ^ 2 ≤ (a' ^ 2 + p' ^ 2) * (da ^ 2 + dp ^ 2) := by nlinarith [sq_nonneg (a' * dp - p' * da)]
    have hsq2 : (a' ^ 2 + p' ^ 2) * (da ^ 2 + dp ^ 2) ≤ (η * N' * N) ^ 2 := by
      have : a' ^ 2 + p' ^ 2 ≤ N' ^ 2 := by linarith
      calc (a' ^ 2 + p' ^ 2) * (da ^ 2 + dp ^ 2) ≤ N' ^ 2 * (η ^ 2 * N ^ 2) := mul_le_mul this (by rw [hNsq]; exact hdiff) (by positivity) (sq_nonneg N')
        _ = (η * N' * N) ^ 2 := by ring
    nlinarith [mul_nonneg (mul_nonneg hη hN'_nn) hN_nn]
  constructor
  · have hcomb : N ^ 2 ≤ (N' + η * N) ^ 2 := by
      have ha2 : a ^ 2 ≤ (a' + da) ^ 2 := by nlinarith
      have hp2 : p ^ 2 ≤ (p' + dp) ^ 2 := by nlinarith
      nlinarith
    have hle : N ≤ N' + η * N := by nlinarith [mul_nonneg hη hN_nn]
    linarith
  · have hcomb : N' ^ 2 ≤ ((1 + η) * N) ^ 2 := by
      have ha2 : a' ^ 2 ≤ (a + da) ^ 2 := by nlinarith
      have hp2 : p' ^ 2 ≤ (p + dp) ^ 2 := by nlinarith
      nlinarith
    nlinarith [mul_nonneg (by linarith : 0 ≤ 1 + η) hN_nn]
omit [DecidableEq Ω] in
/-- **Score Perturbation Bound Under Energy Shift:** if `‖(X' - X) v‖₂ ≤ η_X N(v)` and `√α ‖(P' - P) v‖₂ ≤
η_P N(v)` where `N(v) = (‖X v‖₂² + β ‖v‖₂² + α ‖P v‖₂²)^{1/2}` and `η := √(η_X² + η_P²) ≤ 1/2`, then `|m'_i - m_i| ≤ 8 * η` for every
row `i ∈ R`. -/
theorem rowScore_energy_shift_bound {R B : Type*} [Fintype R] [Fintype B] [DecidableEq B]
    (X X' : Matrix R B ℂ) (P P' : Matrix Ω B ℂ) {β α η_X η_P : ℝ} (hβ : 0 ≤ β) (hα : 0 ≤ α) (hηX : 0 ≤ η_X) (hηP : 0 ≤ η_P)
    (hM : (regMat X P β α).PosDef) (hM' : (regMat X' P' β α).PosDef) (hX_pert : ∀ v : B → ℂ,
      vecNorm ((X' - X) *ᵥ v) ≤ η_X * Real.sqrt (vecNormSq (X *ᵥ v) + β * vecNormSq v + α * vecNormSq (P *ᵥ v)))
    (hP_pert : ∀ v : B → ℂ,
      Real.sqrt α * vecNorm ((P' - P) *ᵥ v) ≤ η_P * Real.sqrt (vecNormSq (X *ᵥ v) + β * vecNormSq v + α * vecNormSq (P *ᵥ v)))
    (hη_half : Real.sqrt (η_X ^ 2 + η_P ^ 2) ≤ 1 / 2) (i : R) :
    |rowScore X' P' β α hM' i - rowScore X P β α hM i| ≤
      8 * Real.sqrt (η_X ^ 2 + η_P ^ 2) := by
  let η : ℝ := Real.sqrt (η_X ^ 2 + η_P ^ 2); have hη_nn : 0 ≤ η := Real.sqrt_nonneg _
  have hηX_le : η_X ≤ η := by rw [← Real.sqrt_sq hηX]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg η_P])
  let N : (B → ℂ) → ℝ := fun v => Real.sqrt (vecNormSq (X *ᵥ v) + β * vecNormSq v + α * vecNormSq (P *ᵥ v))
  let N' : (B → ℂ) → ℝ := fun v => Real.sqrt (vecNormSq (X' *ᵥ v) + β * vecNormSq v + α * vecNormSq (P' *ᵥ v))
  have hN_nn : ∀ v, 0 ≤ N v := fun _ => Real.sqrt_nonneg _; have hN'_nn : ∀ v, 0 ≤ N' v := fun _ => Real.sqrt_nonneg _
  have hN_sq : ∀ v, (N v) ^ 2 = vecNormSq (X *ᵥ v) + β * vecNormSq v + α * vecNormSq (P *ᵥ v) := fun v =>
    Real.sq_sqrt (by positivity [vecNormSq_nonneg (X *ᵥ v), vecNormSq_nonneg v, vecNormSq_nonneg (P *ᵥ v)])
  have hN'_sq : ∀ v, (N' v) ^ 2 = vecNormSq (X' *ᵥ v) + β * vecNormSq v + α * vecNormSq (P' *ᵥ v) := fun v =>
    Real.sq_sqrt (by positivity [vecNormSq_nonneg (X' *ᵥ v), vecNormSq_nonneg v, vecNormSq_nonneg (P' *ᵥ v)])
  have hN_comp : ∀ v : B → ℂ, (1 - η) * N v ≤ N' v ∧ N' v ≤ (1 + η) * N v := fun v => by
    have htriX1 : vecNorm (X' *ᵥ v) ≤ vecNorm (X *ᵥ v) + vecNorm ((X' - X) *ᵥ v) := by
      have h := vecNorm_add_le (X *ᵥ v) ((X' - X) *ᵥ v); rwa [show X *ᵥ v + (X' - X) *ᵥ v = X' *ᵥ v by simp [Matrix.sub_mulVec]] at h
    have htriX2 : vecNorm (X *ᵥ v) ≤ vecNorm (X' *ᵥ v) + vecNorm ((X' - X) *ᵥ v) := by
      have h := abs_vecNorm_sub_le (X *ᵥ v) (X' *ᵥ v)
      have hneg : vecNorm (X *ᵥ v - X' *ᵥ v) = vecNorm ((X' - X) *ᵥ v) := by
        have h1 : X *ᵥ v - X' *ᵥ v = (-1 : ℂ) • ((X' - X) *ᵥ v) := by ext k; simp [Matrix.sub_mulVec]
        rw [h1, vecNorm_smul]; simp
      linarith
    have htriP1 : Real.sqrt α * vecNorm (P' *ᵥ v) ≤ Real.sqrt α * vecNorm (P *ᵥ v) + Real.sqrt α * vecNorm ((P' - P) *ᵥ v) := by
      have h := vecNorm_add_le (P *ᵥ v) ((P' - P) *ᵥ v); rw [show P *ᵥ v + (P' - P) *ᵥ v = P' *ᵥ v by simp [Matrix.sub_mulVec]] at h
      rw [← mul_add]; exact mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg α)
    have htriP2 : Real.sqrt α * vecNorm (P *ᵥ v) ≤ Real.sqrt α * vecNorm (P' *ᵥ v) + Real.sqrt α * vecNorm ((P' - P) *ᵥ v) := by
      have h := abs_vecNorm_sub_le (P *ᵥ v) (P' *ᵥ v)
      have hneg : vecNorm (P *ᵥ v - P' *ᵥ v) = vecNorm ((P' - P) *ᵥ v) := by
        have h1 : P *ᵥ v - P' *ᵥ v = (-1 : ℂ) • ((P' - P) *ᵥ v) := by ext k; simp [Matrix.sub_mulVec]
        rw [h1, vecNorm_smul]; simp
      rw [← mul_add]; exact mul_le_mul_of_nonneg_left (by linarith) (Real.sqrt_nonneg α)
    have hdiff : vecNorm ((X' - X) *ᵥ v) ^ 2 + (Real.sqrt α * vecNorm ((P' - P) *ᵥ v)) ^ 2 ≤
        η ^ 2 * (vecNorm (X *ᵥ v) ^ 2 + β * vecNormSq v + (Real.sqrt α * vecNorm (P *ᵥ v)) ^ 2) := by
      have h1 : vecNorm ((X' - X) *ᵥ v) ^ 2 ≤ η_X ^ 2 * (N v) ^ 2 := by
        have hnn : -(η_X * N v) ≤ vecNorm ((X' - X) *ᵥ v) := by linarith [vecNorm_nonneg ((X' - X) *ᵥ v), mul_nonneg hηX (hN_nn v)]
        simpa [mul_pow] using sq_le_sq' hnn (hX_pert v)
      have h2 : (Real.sqrt α * vecNorm ((P' - P) *ᵥ v)) ^ 2 ≤ η_P ^ 2 * (N v) ^ 2 := by
        have hnn : -(η_P * N v) ≤ Real.sqrt α * vecNorm ((P' - P) *ᵥ v) := by
          linarith [mul_nonneg (Real.sqrt_nonneg α) (vecNorm_nonneg ((P' - P) *ᵥ v)), mul_nonneg hηP (hN_nn v)]
        simpa [mul_pow] using sq_le_sq' hnn (hP_pert v)
      have hηsq : η ^ 2 = η_X ^ 2 + η_P ^ 2 := Real.sq_sqrt (by positivity)
      have hNeq : vecNorm (X *ᵥ v) ^ 2 + β * vecNormSq v + (Real.sqrt α * vecNorm (P *ᵥ v)) ^ 2 = (N v) ^ 2 := by
        rw [hN_sq v, vecNorm_sq, mul_pow, Real.sq_sqrt hα, vecNorm_sq]
      rw [hNeq, hηsq]; linarith
    have hpert := real_stacked_norm_pert (vecNorm_nonneg _) (vecNorm_nonneg _) (vecNorm_nonneg _)
      (mul_nonneg hβ (vecNormSq_nonneg v)) (mul_nonneg (Real.sqrt_nonneg α) (vecNorm_nonneg _))
      (mul_nonneg (Real.sqrt_nonneg α) (vecNorm_nonneg _))
      (mul_nonneg (Real.sqrt_nonneg α) (vecNorm_nonneg _)) hη_nn
      htriX1 htriX2 htriP1 htriP2 hdiff
    have hN1 : Real.sqrt (vecNorm (X *ᵥ v) ^ 2 + β * vecNormSq v + (Real.sqrt α * vecNorm (P *ᵥ v)) ^ 2) = N v := by
      congr 1; rw [vecNorm_sq, mul_pow, Real.sq_sqrt hα, vecNorm_sq]
    have hN2 : Real.sqrt (vecNorm (X' *ᵥ v) ^ 2 + β * vecNormSq v + (Real.sqrt α * vecNorm (P' *ᵥ v)) ^ 2) = N' v := by
      congr 1; rw [vecNorm_sq, mul_pow, Real.sq_sqrt hα, vecNorm_sq]
    simpa only [hN1, hN2] using hpert
  let sm := Real.sqrt (rowScore X P β α hM i); let sm' := Real.sqrt (rowScore X' P' β α hM' i)
  have hsm_le1 : sm ≤ 1 := by rw [Real.sqrt_le_one]; exact (rowScore_basic_bounds X P hβ hα hM).2.1 i
  have hsm'_le1 : sm' ≤ 1 := by rw [Real.sqrt_le_one]; exact (rowScore_basic_bounds X' P' hβ hα hM').2.1 i
  have hsm_nn : 0 ≤ sm := Real.sqrt_nonneg _; have hsm'_nn : 0 ≤ sm' := Real.sqrt_nonneg _
  have hent_diff : ∀ v : B → ℂ, ‖(X' *ᵥ v) i - (X *ᵥ v) i‖ ≤ η * N v := fun v => by
    have h1 : ‖((X' - X) *ᵥ v) i‖ ≤ vecNorm ((X' - X) *ᵥ v) := by
      rw [vecNorm]; exact Real.le_sqrt_of_sq_le
        (Finset.single_le_sum (f := fun k => ‖((X' - X) *ᵥ v) k‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i))
    have h2 : ((X' - X) *ᵥ v) i = (X' *ᵥ v) i - (X *ᵥ v) i := by simp [Matrix.sub_mulVec]
    rw [h2] at h1; exact h1.trans ((hX_pert v).trans (mul_le_mul_of_nonneg_right hηX_le (hN_nn v)))
  have hrow_nn : 0 ≤ rowScore X P β α hM i := (rowScore_basic_bounds X P hβ hα hM).1 i
  have hrow'_nn : 0 ≤ rowScore X' P' β α hM' i := (rowScore_basic_bounds X' P' hβ hα hM').1 i
  have hsm_sq : sm ^ 2 = rowScore X P β α hM i := Real.sq_sqrt hrow_nn; have hsm'_sq : sm' ^ 2 = rowScore X' P' β α hM' i := Real.sq_sqrt hrow'_nn
  have hup : sm' - sm ≤ 4 * η := by
    obtain ⟨v', hnum', hden'⟩ := (rowScore_variational_and_mono X' P' β α hM' i).2
    have hNv' : N' v' = sm' := by simp [N', sm', hden']
    have hX'v' : ‖(X' *ᵥ v') i‖ = rowScore X' P' β α hM' i := by nlinarith [norm_nonneg ((X' *ᵥ v') i), hrow'_nn, hnum']
    have hXv' : ‖(X *ᵥ v') i‖ ≤ sm * N v' := by
      have hv := (rowScore_variational_and_mono X P β α hM i).1 v'
      rw [← hN_sq v'] at hv; nlinarith [norm_nonneg ((X *ᵥ v') i), mul_nonneg hsm_nn (hN_nn v'), hsm_sq]
    have htri : ‖(X' *ᵥ v') i‖ ≤ ‖(X *ᵥ v') i‖ + η * N v' := by
      have := norm_add_le ((X *ᵥ v') i) ((X' *ᵥ v') i - (X *ᵥ v') i); simp only [add_sub_cancel] at this; linarith [hent_diff v']
    have hlowN := (hN_comp v').1; rw [hNv'] at hlowN
    have hsm'sq : (1 - η) * sm' ^ 2 ≤ (sm + η) * sm' := by
      have h1 : sm' ^ 2 ≤ (sm + η) * N v' := by rw [hsm'_sq, ← hX'v']; linarith
      have h2 := mul_le_mul_of_nonneg_left h1 (by linarith : 0 ≤ 1 - η); have h3 := mul_le_mul_of_nonneg_left hlowN (by linarith : 0 ≤ sm + η); nlinarith
    by_cases h0 : sm' = 0
    · linarith
    · have hpos : 0 < sm' := lt_of_le_of_ne hsm'_nn (Ne.symm h0)
      have hdiv : (1 - η) * sm' ≤ sm + η := by nlinarith only [hsm'sq, hpos]
      nlinarith only [hdiv, hsm'_le1, hη_half, hη_nn]
  have hdn : sm - sm' ≤ 2 * η := by
    obtain ⟨v, hnum, hden⟩ := (rowScore_variational_and_mono X P β α hM i).2
    have hNv : N v = sm := by simp [N, sm, hden]
    have hXv : ‖(X *ᵥ v) i‖ = rowScore X P β α hM i := by nlinarith only [norm_nonneg ((X *ᵥ v) i), hrow_nn, hnum]
    have hX'v : ‖(X' *ᵥ v) i‖ ≤ sm' * N' v := by
      have hv := (rowScore_variational_and_mono X' P' β α hM' i).1 v
      rw [← hN'_sq v] at hv; nlinarith only [norm_nonneg ((X' *ᵥ v) i), mul_nonneg hsm'_nn (hN'_nn v), hsm'_sq, hv]
    have htri : ‖(X *ᵥ v) i‖ ≤ ‖(X' *ᵥ v) i‖ + η * N v := by
      have := norm_sub_le ((X' *ᵥ v) i) ((X' *ᵥ v) i - (X *ᵥ v) i); simp only [sub_sub_cancel] at this; linarith only [this, hent_diff v]
    have hupN := (hN_comp v).2; rw [hNv] at hupN
    have hsmsq : sm ^ 2 ≤ (sm' * (1 + η) + η) * sm := by
      rw [hsm_sq, ← hXv]; rw [hNv] at htri; have h1 : sm' * N' v ≤ sm' * ((1 + η) * sm) := mul_le_mul_of_nonneg_left hupN hsm'_nn
      nlinarith only [htri, hX'v, h1]
    by_cases h0 : sm = 0
    · linarith only [h0, hsm'_nn, hη_nn]
    · have hpos : 0 < sm := lt_of_le_of_ne hsm_nn (Ne.symm h0)
      have hdiv : sm ≤ sm' * (1 + η) + η := by nlinarith only [hsmsq, hpos]
      nlinarith only [hdiv, hsm'_le1, hη_nn]
  have hdiff_eq : rowScore X' P' β α hM' i - rowScore X P β α hM i = (sm' - sm) * (sm' + sm) := by nlinarith only [hsm_sq, hsm'_sq]
  rw [hdiff_eq, abs_mul, abs_of_nonneg (by linarith only [hsm_nn, hsm'_nn] : 0 ≤ sm' + sm)]
  have habs : |sm' - sm| ≤ 4 * η := abs_le.mpr ⟨by linarith only [hdn, hη_nn], by linarith only [hup]⟩
  nlinarith only [habs, hsm_le1, hsm'_le1, hsm_nn, hsm'_nn, hη_nn]

end ScoreMatrixCore

/-! ## Section 4: Core Completion Exterior Scattering Correction `Z` & Schedule -/

section CoreCompletionAndSchedule

variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
omit [Fintype Ω] [DecidableEq Ω] in
/-- Factor-rank trace-norm and Hilbert–Schmidt bounds: if `L * R` has operator norm `≤ C` with inner dimension `k`, then `‖L * R‖₁ ≤
|k| * C` and `‖L * R‖_HS² ≤ |k| * C²`. -/
lemma traceNorm_and_hsNormSq_le_of_factor {m k n : Type*}
    [Fintype m] [Fintype k] [Fintype n] [DecidableEq n] (L : Matrix m k ℂ) (R : Matrix k n ℂ) {C : ℝ} (hLR : OpNormLe (L * R) C) :
    traceNorm (L * R) ≤ (Fintype.card k : ℝ) * C ∧
    hsNormSq (L * R) ≤ (Fintype.card k : ℝ) * C ^ 2 := by
  let W := LinearMap.ker (Matrix.mulVecLin R)
  have hker : ∀ x ∈ W, (L * R) *ᵥ x = 0 := fun x hx => by
    rw [← Matrix.mulVec_mulVec]; change L *ᵥ (Matrix.mulVecLin R x) = 0; rw [LinearMap.mem_ker.mp hx, Matrix.mulVec_zero]
  have hcodim : Fintype.card n ≤ Module.finrank ℂ W + Fintype.card k := by
    have hrn : Module.finrank ℂ (LinearMap.range (Matrix.mulVecLin R)) + Module.finrank ℂ W =
        Module.finrank ℂ (n → ℂ) := LinearMap.finrank_range_add_finrank_ker (Matrix.mulVecLin R)
    have hdom : Module.finrank ℂ (n → ℂ) = Fintype.card n := by simp
    have hrg : Module.finrank ℂ (LinearMap.range (Matrix.mulVecLin R)) ≤ Fintype.card k := by
      simpa using Submodule.finrank_le (LinearMap.range (Matrix.mulVecLin R))
    omega
  exact ⟨traceNorm_le_of_ker_codim (L * R) hLR W hker hcodim,
    hsNormSq_le_of_ker_codim (L * R) hLR W hker hcodim⟩
private lemma opNormLe_weightedGreenCol_subset (D_vec : Ω → ℝ) (A R : Finset Ω) (hRA : R ⊆ A)
    (G : Matrix Ω Ω ℂ) {C : ℝ} (hF : OpNormLe (weightedGreenCol D_vec A G) C) :
    OpNormLe (weightedGreenCol D_vec R G) C := ⟨hF.1, fun v => by
  let w : {x // x ∈ A} → ℂ := fun a => if h : a.1 ∈ R then v ⟨a.1, h⟩ else 0; let S_f := Finset.univ.filter (fun a : {x // x ∈ A} => a.1 ∈ R)
  have hwn : vecNorm w = vecNorm v := by
    unfold vecNorm vecNormSq; congr 1
    rw [← Finset.sum_subset (Finset.subset_univ S_f) (fun a _ ha => by have hnr : a.1 ∉ R := fun hr => ha (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr⟩); simp [w, hnr])]
    symm
    refine Finset.sum_bij (fun (r : {x // x ∈ R}) _ => (⟨r.1, hRA r.2⟩ : {x // x ∈ A}))
      (fun r _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, r.2⟩)
      (fun _ _ _ _ h => Subtype.ext (by simpa using h))
      (fun a ha => ⟨⟨a.1, (Finset.mem_filter.mp ha).2⟩, Finset.mem_univ _, Subtype.ext rfl⟩)
      (fun r _ => by simp [w, r.2])
  have hmul : weightedGreenCol D_vec R G *ᵥ v = weightedGreenCol D_vec A G *ᵥ w := by
    funext i; simp only [Matrix.mulVec, dotProduct]
    rw [← Finset.sum_subset (Finset.subset_univ S_f) (fun a _ ha => by have hnr : a.1 ∉ R := fun hr => ha (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr⟩); simp [w, hnr])]
    refine Finset.sum_bij (fun (r : {x // x ∈ R}) _ => (⟨r.1, hRA r.2⟩ : {x // x ∈ A}))
      (fun r _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, r.2⟩)
      (fun _ _ _ _ h => Subtype.ext (by simpa using h))
      (fun a ha => ⟨⟨a.1, (Finset.mem_filter.mp ha).2⟩, Finset.mem_univ _, Subtype.ext rfl⟩)
      (fun r _ => by simp [w, r.2, weightedGreenCol])
  rw [hmul, ← hwn]; exact hF.2 w⟩
omit [Fintype Ω] in
private lemma opNormLe_scatteringMat_subset (D_vec : Ω → ℝ) (A R : Finset Ω) (hRA : R ⊆ A)
    (G : Matrix Ω Ω ℂ) {C : ℝ} (hS : OpNormLe (scatteringMat D_vec A G) C) :
    OpNormLe (scatteringMat D_vec R G) C := ⟨hS.1, fun v => by
  let w : {x // x ∈ A} → ℂ := fun a => if h : a.1 ∈ R then v ⟨a.1, h⟩ else 0; let S_f := Finset.univ.filter (fun a : {x // x ∈ A} => a.1 ∈ R)
  have hwn : vecNorm w = vecNorm v := by
    unfold vecNorm vecNormSq; congr 1
    rw [← Finset.sum_subset (Finset.subset_univ S_f) (fun a _ ha => by have hnr : a.1 ∉ R := fun hr => ha (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr⟩); simp [w, hnr])]
    symm
    refine Finset.sum_bij (fun (r : {x // x ∈ R}) _ => (⟨r.1, hRA r.2⟩ : {x // x ∈ A}))
      (fun r _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, r.2⟩)
      (fun _ _ _ _ h => Subtype.ext (by simpa using h))
      (fun a ha => ⟨⟨a.1, (Finset.mem_filter.mp ha).2⟩, Finset.mem_univ _, Subtype.ext rfl⟩)
      (fun r _ => by simp [w, r.2])
  have hmul : ∀ r : {x // x ∈ R}, (scatteringMat D_vec R G *ᵥ v) r = (scatteringMat D_vec A G *ᵥ w) ⟨r.1, hRA r.2⟩ := fun r => by
    simp only [Matrix.mulVec, dotProduct]
    rw [← Finset.sum_subset (Finset.subset_univ S_f) (fun a _ ha => by have hnr : a.1 ∉ R := fun hr => ha (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr⟩); simp [w, hnr])]
    refine Finset.sum_bij (fun (x : {y // y ∈ R}) _ => (⟨x.1, hRA x.2⟩ : {y // y ∈ A}))
      (fun x _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩)
      (fun _ _ _ _ h => Subtype.ext (by simpa using h))
      (fun a ha => ⟨⟨a.1, (Finset.mem_filter.mp ha).2⟩, Finset.mem_univ _, Subtype.ext rfl⟩)
      (fun x _ => by
        have hent : scatteringMat D_vec R G r x = scatteringMat D_vec A G ⟨r.1, hRA r.2⟩ ⟨x.1, hRA x.2⟩ := by
          simp only [scatteringMat, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Matrix.mul_diagonal, Matrix.diagonal_mul, submat]
          by_cases hrx : r.1 = x.1
          · have h1 : r = x := Subtype.ext hrx
            simp only [h1, ↓reduceIte]
          · have h1 : r ≠ x := fun h => hrx (congrArg Subtype.val h)
            have h2 : (⟨r.1, hRA r.2⟩ : {y // y ∈ A}) ≠ ⟨x.1, hRA x.2⟩ := fun h => hrx (by simpa using h); simp [h1, h2]
        simp [w, x.2, hent])
  have hsub : vecNormSq (scatteringMat D_vec R G *ᵥ v) ≤ vecNormSq (scatteringMat D_vec A G *ᵥ w) := by
    unfold vecNormSq
    calc ∑ r : {x // x ∈ R}, ‖(scatteringMat D_vec R G *ᵥ v) r‖ ^ 2 = ∑ a ∈ S_f, ‖(scatteringMat D_vec A G *ᵥ w) a‖ ^ 2 :=
          Finset.sum_bij (fun (r : {x // x ∈ R}) _ => (⟨r.1, hRA r.2⟩ : {x // x ∈ A}))
            (fun r _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, r.2⟩)
            (fun _ _ _ _ h => Subtype.ext (by simpa using h))
            (fun a ha => ⟨⟨a.1, (Finset.mem_filter.mp ha).2⟩, Finset.mem_univ _, Subtype.ext rfl⟩)
            (fun r _ => by rw [hmul r])
      _ ≤ ∑ a : {x // x ∈ A}, ‖(scatteringMat D_vec A G *ᵥ w) a‖ ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S_f) fun _ _ _ => sq_nonneg _
  calc vecNorm (scatteringMat D_vec R G *ᵥ v) ≤ vecNorm (scatteringMat D_vec A G *ᵥ w) := Real.sqrt_le_sqrt hsub
    _ ≤ C * vecNorm w := hS.2 w
    _ = C * vecNorm v := by rw [hwn]⟩
omit [DecidableEq Ω] in
/-- **Far-Row Score Decay:** if row `i` satisfies `‖(X v)_i‖ ≤ ε ‖X v‖₂` for all `v`, then `m_i ≤ ε²` even
at `β = α = 0`. -/
theorem far_row_score_decay {R B : Type*} [Fintype R] [Fintype B] [DecidableEq B]
    (X : Matrix R B ℂ) (P : Matrix Ω B ℂ) {β α ε : ℝ} (hβ : 0 ≤ β) (hα : 0 ≤ α) (hε : 0 ≤ ε) (hM : (regMat X P β α).PosDef) (i : R)
    (hloc : ∀ v : B → ℂ, ‖(X *ᵥ v) i‖ ≤ ε * vecNorm (X *ᵥ v)) :
    rowScore X P β α hM i ≤ ε ^ 2 := by
  obtain ⟨v, hnum, hden⟩ := (rowScore_variational_and_mono X P β α hM i).2
  have hrow_nn : 0 ≤ rowScore X P β α hM i := (rowScore_basic_bounds X P hβ hα hM).1 i
  have hXv_le : vecNormSq (X *ᵥ v) ≤ rowScore X P β α hM i := by nlinarith [mul_nonneg hβ (vecNormSq_nonneg v), mul_nonneg hα (vecNormSq_nonneg (P *ᵥ v))]
  have hnn : -(ε * vecNorm (X *ᵥ v)) ≤ ‖(X *ᵥ v) i‖ := by linarith [norm_nonneg ((X *ᵥ v) i), mul_nonneg hε (vecNorm_nonneg (X *ᵥ v))]
  have hsq : ‖(X *ᵥ v) i‖ ^ 2 ≤ ε ^ 2 * vecNormSq (X *ᵥ v) := by simpa [mul_pow, vecNorm_sq] using sq_le_sq' hnn (hloc v)
  have hcomb : (rowScore X P β α hM i) ^ 2 ≤ ε ^ 2 * rowScore X P β α hM i := by rw [← hnum]; exact hsq.trans (mul_le_mul_of_nonneg_left hXv_le (sq_nonneg ε))
  by_cases h0 : rowScore X P β α hM i = 0
  · rw [h0]; exact sq_nonneg ε
  · have hpos : 0 < rowScore X P β α hM i := lt_of_le_of_ne hrow_nn (Ne.symm h0)
    nlinarith only [hcomb, hpos]
/-- **Woodbury Prefix Operator-Norm Transfer:** when `‖G⁰_{TT} V_T‖_op ≤ η < 1`, `‖K⁻¹‖_op ≤ (1 - η)⁻¹`,
`‖G - G⁰‖_op ≤ ‖G⁰‖_op² ‖V_T‖_op (1 - η)⁻¹`, and `‖G‖_op ≤ ‖G⁰‖_op + ‖G⁰‖_op² ‖V_T‖_op (1 - η)⁻¹`. -/
theorem woodbury_prefix_transfer (A₀ G₀ G : Matrix Ω Ω ℂ) (T : Finset Ω)
    (vT : Ω → ℂ) (hv_supp : ∀ i ∉ T, vT i = 0) (hA0 : A₀ * G₀ = 1) (hG0A : G₀ * A₀ = 1)
    (hAG : (A₀ + Matrix.diagonal vT) * G = 1) (hGA : G * (A₀ + Matrix.diagonal vT) = 1)
    {C_G0 C_V η : ℝ} (hG0 : OpNormLe G₀ C_G0) (hV : ∀ i ∈ T, ‖vT i‖ ≤ C_V) (hCV : 0 ≤ C_V) (hη_lt : η < 1)
    (hGV : OpNormLe (submat G₀ T T * Matrix.diagonal (fun i : {x // x ∈ T} => vT i.1)) η) :
    let V_T : Matrix {x // x ∈ T} {x // x ∈ T} ℂ := Matrix.diagonal (fun i => vT i.1)
    let Kinv : Matrix {x // x ∈ T} {x // x ∈ T} ℂ := 1 - submat G T T * V_T
    OpNormLe Kinv (1 - η)⁻¹ ∧
    OpNormLe (G - G₀) (C_G0 ^ 2 * C_V * (1 - η)⁻¹) ∧
    OpNormLe G (C_G0 + C_G0 ^ 2 * C_V * (1 - η)⁻¹) := by
  intro V_T Kinv
  obtain ⟨hK1, _, _, hGfull⟩ := woodbury_diag_block_identity A₀ G₀ G T T T vT hv_supp hA0 hG0A hAG hGA
  have hKinv_op : OpNormLe Kinv (1 - η)⁻¹ := opNormLe_inv_one_add hGV hη_lt hK1; let G0col : Matrix Ω {x // x ∈ T} ℂ := Matrix.of fun i k => G₀ i k.1
  let G0row : Matrix {x // x ∈ T} Ω ℂ := Matrix.of fun k j => G₀ k.1 j
  have hcol_op : OpNormLe G0col C_G0 := ⟨hG0.1, fun v => by
    let w : Ω → ℂ := fun i => if h : i ∈ T then v ⟨i, h⟩ else 0
    have hmul : G0col *ᵥ v = G₀ *ᵥ w := by
      funext i; simp only [Matrix.mulVec, dotProduct, G0col, Matrix.of_apply, w]
      rw [← Finset.sum_subset (Finset.subset_univ T) (fun k _ hk => by simp [hk]), ← Finset.sum_coe_sort T]
      exact Finset.sum_congr rfl fun k _ => by simp [k.2]
    have hwn : vecNorm w = vecNorm v := by
      unfold vecNorm vecNormSq; congr 1; rw [← Finset.sum_subset (Finset.subset_univ T) (fun k _ hk => by simp [w, hk]), ← Finset.sum_coe_sort T]
      exact Finset.sum_congr rfl fun k _ => by simp [w, k.2]
    rw [hmul, ← hwn]; exact hG0.2 w⟩
  have hrow_op : OpNormLe G0row C_G0 := ⟨hG0.1, fun v => by
    have h1 : vecNormSq (G0row *ᵥ v) ≤ vecNormSq (G₀ *ᵥ v) := by
      unfold vecNormSq
      have heq : ∑ k : {x // x ∈ T}, ‖(G0row *ᵥ v) k‖ ^ 2 = ∑ k ∈ T, ‖(G₀ *ᵥ v) k‖ ^ 2 := by rw [← Finset.sum_coe_sort T]; rfl
      rw [heq]; exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ T) fun _ _ _ => sq_nonneg _
    exact (Real.sqrt_le_sqrt h1).trans (hG0.2 v)⟩
  have hV_op : OpNormLe V_T C_V := opNormLe_diagonal _ hCV fun k => hV k.1 k.2
  have hdiff_op : OpNormLe (G - G₀) (C_G0 ^ 2 * C_V * (1 - η)⁻¹) := by
    have hdiff_eq : G - G₀ = -(G0col * V_T * Kinv * G0row) := by rw [hGfull]; abel
    rw [hdiff_eq]; have h1 := opNormLe_neg (opNormLe_mul (opNormLe_mul (opNormLe_mul hcol_op hV_op) hKinv_op) hrow_op)
    convert h1 using 1; ring
  have hG_op : OpNormLe G (C_G0 + C_G0 ^ 2 * C_V * (1 - η)⁻¹) := by simpa [add_sub_cancel] using opNormLe_add hG0 hdiff_op
  exact ⟨hKinv_op, hdiff_op, hG_op⟩
/-- **Core Completion Woodbury Factorization & `K = M^{1/2} T_0 (M^{1/2})ᵀ` Norm:** for `β = 0`, `G^\sharp
- G = P T_0 Pᵀ`, `Z = 2i W_R (G^\sharp - G)_{RR} W_R = (2i)⁻¹ X T_0 Xᵀ = (2i)⁻¹ U K Uᵀ`, `‖Z‖_op ≤ 2`, `‖Z‖₁ ≤ 2 |B|`, `‖Z‖_HS² ≤ 4
|B|`, and `‖K‖_op ≤ 4 + 4 √α (√C_G + √C_Gs) + α (C_G + C_Gs)`. -/
theorem core_completion_woodbury_and_Z_bounds (H₀ : Matrix Ω Ω ℝ) (hH₀ : H₀ᵀ = H₀)
    (D_vec : Ω → ℝ) (hD_nn : ∀ i, 0 ≤ D_vec i) (A B R : Finset Ω) (hD_supp : ∀ i ∉ A, D_vec i = 0) (_hBA : B ⊆ A) (hRA : R ⊆ A)
    (hDB_pos : ∀ j ∈ B, 0 < D_vec j) (E : ℝ) (G G_sharp : Matrix Ω Ω ℂ) (vB : Ω → ℂ) (hvB : ∀ i ∉ B, vB i = 0) {C_G C_Gs α : ℝ} (hα : 0 ≤ α)
    (hAG : shiftedDissipativeOp H₀ D_vec E * G = 1) (hGA : G * shiftedDissipativeOp H₀ D_vec E = 1)
    (hAGs : (shiftedDissipativeOp H₀ D_vec E + Matrix.diagonal vB) * G_sharp = 1)
    (hGAs : G_sharp * (shiftedDissipativeOp H₀ D_vec E + Matrix.diagonal vB) = 1) (hGs_sym : G_sharpᵀ = G_sharp)
    (hGC : OpNormLe G C_G) (hGCs : OpNormLe G_sharp C_Gs) (hS_sharp : OpNormLe (scatteringMat D_vec R G_sharp) 1)
    (hFR_sharp : OpNormLe (weightedGreenCol D_vec R G_sharp) (Real.sqrt C_Gs)) (hM : (regMat
      (fun (i : {x // x ∈ R}) (j : {x // x ∈ B}) =>
        (2 * Complex.I) * (Real.sqrt (D_vec i.1) : ℂ) * G i.1 j.1 * (Real.sqrt (D_vec j.1) : ℂ))
      (weightedGreenCol D_vec B G) 0 α).PosDef) :
    let X : Matrix {x // x ∈ R} {x // x ∈ B} ℂ := fun i j =>
      (2 * Complex.I) * (Real.sqrt (D_vec i.1) : ℂ) * G i.1 j.1 * (Real.sqrt (D_vec j.1) : ℂ)
    let P := weightedGreenCol D_vec B G; let U := scoreMat X P 0 α hM
    let V_B : Matrix {x // x ∈ B} {x // x ∈ B} ℂ := Matrix.diagonal (fun i => vB i.1)
    let W_Binv : Matrix {x // x ∈ B} {x // x ∈ B} ℂ := Matrix.diagonal (fun i => (((Real.sqrt (D_vec i.1))⁻¹ : ℝ) : ℂ))
    let T_0 : Matrix {x // x ∈ B} {x // x ∈ B} ℂ := -(W_Binv * V_B * (1 - submat G_sharp B B * V_B) * W_Binv)
    let W_R : Matrix {x // x ∈ R} {x // x ∈ R} ℂ := Matrix.diagonal (fun i => (Real.sqrt (D_vec i.1) : ℂ))
    let Z : Matrix {x // x ∈ R} {x // x ∈ R} ℂ := (2 * Complex.I) • (W_R * submat (G_sharp - G) R R * W_R)
    let K : Matrix {x // x ∈ B} {x // x ∈ B} ℂ := posDefSqrt (regMat X P 0 α) hM * T_0 * (posDefSqrt (regMat X P 0 α) hM)ᵀ
    G_sharp - G = P * T_0 * Pᵀ ∧
    Z = ((2 * Complex.I)⁻¹) • (X * T_0 * Xᵀ) ∧
    Z = ((2 * Complex.I)⁻¹) • (U * K * Uᵀ) ∧
    OpNormLe Z 2 ∧
    traceNorm Z ≤ 2 * (Fintype.card {x // x ∈ B} : ℝ) ∧
    hsNormSq Z ≤ 4 * (Fintype.card {x // x ∈ B} : ℝ) ∧
    OpNormLe K (4 + 4 * Real.sqrt α * (Real.sqrt C_G + Real.sqrt C_Gs) + α * (C_G + C_Gs)) := by
  intro X P U V_B W_Binv T_0 W_R Z K; have hpkg := scattering_eq5_package H₀ hH₀ D_vec hD_nn A hD_supp E G hAG hGA; have hG_sym : Gᵀ = G := hpkg.1
  have hSR_op : OpNormLe (scatteringMat D_vec R G) 1 := opNormLe_scatteringMat_subset D_vec A R hRA G (opNormLe_of_unitary _ hpkg.2.1)
  have hFR_op : OpNormLe (weightedGreenCol D_vec R G) (Real.sqrt C_G) := opNormLe_weightedGreenCol_subset D_vec A R hRA G (hpkg.2.2.2.2.2.2.1 C_G hGC)
  obtain ⟨_, _, _, hGfull⟩ := woodbury_diag_block_identity
    (shiftedDissipativeOp H₀ D_vec E) G G_sharp B R R vB hvB hAG hGA hAGs hGAs
  let Gcol : Matrix Ω {x // x ∈ B} ℂ := Matrix.of fun i k => G i k.1; let Grow : Matrix {x // x ∈ B} Ω ℂ := Matrix.of fun k j => G k.1 j
  have hPW : P * W_Binv = Gcol := by
    ext i k; rw [Matrix.mul_diagonal]; change G i k.1 * (Real.sqrt (D_vec k.1) : ℂ) * (((Real.sqrt (D_vec k.1))⁻¹ : ℝ) : ℂ) = G i k.1; rw [mul_assoc]
    have h1 : (Real.sqrt (D_vec k.1) : ℂ) * (((Real.sqrt (D_vec k.1))⁻¹ : ℝ) : ℂ) = 1 := by
      rw [← Complex.ofReal_mul, mul_inv_cancel₀ (Real.sqrt_ne_zero'.mpr (hDB_pos k.1 k.2)), Complex.ofReal_one]
    rw [h1, mul_one]
  have hWPt : W_Binv * Pᵀ = Grow := by
    ext k j; rw [Matrix.diagonal_mul]; change (((Real.sqrt (D_vec k.1))⁻¹ : ℝ) : ℂ) * (G j k.1 * (Real.sqrt (D_vec k.1) : ℂ)) = G k.1 j
    have hsym : G j k.1 = G k.1 j := congrFun (congrFun hG_sym k.1) j; rw [hsym]
    have h1 : (((Real.sqrt (D_vec k.1))⁻¹ : ℝ) : ℂ) * (Real.sqrt (D_vec k.1) : ℂ) = 1 := by
      rw [← Complex.ofReal_mul, inv_mul_cancel₀ (Real.sqrt_ne_zero'.mpr (hDB_pos k.1 k.2)), Complex.ofReal_one]
    linear_combination G k.1 j * h1
  have hDG : G_sharp - G = P * T_0 * Pᵀ := by
    have h1 : G_sharp - G = -(Gcol * V_B * (1 - submat G_sharp B B * V_B) * Grow) := by
      calc G_sharp - G = (G - Gcol * V_B * (1 - submat G_sharp B B * V_B) * Grow) - G := congrArg (· - G) hGfull
        _ = -(Gcol * V_B * (1 - submat G_sharp B B * V_B) * Grow) := by rw [sub_eq_add_neg, sub_eq_add_neg, add_comm G, add_assoc, add_neg_cancel, add_zero]
    calc G_sharp - G = -(Gcol * V_B * (1 - submat G_sharp B B * V_B) * Grow) := h1
      _ = -((P * W_Binv) * V_B * (1 - submat G_sharp B B * V_B) * (W_Binv * Pᵀ)) := by rw [← hPW, ← hWPt]
      _ = P * T_0 * Pᵀ := by simp only [T_0, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
  have hT0_sym : T_0ᵀ = T_0 := by
    have hGss : (submat G_sharp B B)ᵀ = submat G_sharp B B := by ext a b; exact congrFun (congrFun hGs_sym a.1) b.1
    have hVK : (V_B * (1 - submat G_sharp B B * V_B))ᵀ = V_B * (1 - submat G_sharp B B * V_B) := by
      rw [Matrix.mul_sub, Matrix.mul_one, Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.diagonal_transpose, hGss, Matrix.mul_assoc]
    have hWt : W_Binvᵀ = W_Binv := Matrix.diagonal_transpose _; have hVt : V_Bᵀ = V_B := Matrix.diagonal_transpose _
    have h2 : (1 - submat G_sharp B B * V_B)ᵀ * V_B = V_B * (1 - submat G_sharp B B * V_B) := by rw [← hVt, ← Matrix.transpose_mul, hVt, hVK]
    simp only [T_0, Matrix.transpose_neg, Matrix.transpose_mul, hWt, hVt]; rw [← Matrix.mul_assoc _ V_B, h2]; simp only [Matrix.mul_assoc]
  have hX_eq : ∀ i j, X i j = (2 * Complex.I) * (Real.sqrt (D_vec i.1) : ℂ) * P i.1 j := fun i j => by simp only [X, P, weightedGreenCol]; ring
  have hZ_X : Z = ((2 * Complex.I)⁻¹) • (X * T_0 * Xᵀ) := by
    ext i j
    have hXT : (X * T_0 * Xᵀ) i j = (2 * Complex.I) * (2 * Complex.I) *
        (Real.sqrt (D_vec i.1) : ℂ) * (P * T_0 * Pᵀ) i.1 j.1 * (Real.sqrt (D_vec j.1) : ℂ) := by
      simp only [Matrix.mul_apply, Matrix.transpose_apply, hX_eq, Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    have hZent : Z i j = (2 * Complex.I) * (Real.sqrt (D_vec i.1) : ℂ) * (G_sharp - G) i.1 j.1 * (Real.sqrt (D_vec j.1) : ℂ) := by
      simp only [Z, W_R, Matrix.smul_apply, smul_eq_mul, Matrix.mul_diagonal, Matrix.diagonal_mul, submat]; ring
    rw [Matrix.smul_apply, smul_eq_mul, hXT, ← hDG, hZent]; have h2i : (2 : ℂ) * Complex.I ≠ 0 := by norm_num [Complex.I_ne_zero]
    field_simp [h2i]
  have hZ_U : Z = ((2 * Complex.I)⁻¹) • (U * K * Uᵀ) := by
    rw [hZ_X]; congr 1; symm
    have h2 : (posDefSqrt (regMat X P 0 α) hM)ᵀ * (posDefInvSqrt (regMat X P 0 α) hM)ᵀ = 1 := by
      rw [← Matrix.transpose_mul, posDefInvSqrt_mul_sqrt, Matrix.transpose_one]
    calc U * K * Uᵀ = X * (posDefInvSqrt (regMat X P 0 α) hM * posDefSqrt (regMat X P 0 α) hM) * T_0 *
          ((posDefSqrt (regMat X P 0 α) hM)ᵀ * (posDefInvSqrt (regMat X P 0 α) hM)ᵀ) * Xᵀ := by
          simp only [U, scoreMat, K, Matrix.transpose_mul, Matrix.mul_assoc]
      _ = X * T_0 * Xᵀ := by rw [posDefInvSqrt_mul_sqrt, Matrix.mul_one, h2, Matrix.mul_one]
  have hZ_op : OpNormLe Z 2 := by
    have hSdiff : Z = scatteringMat D_vec R G_sharp - scatteringMat D_vec R G := by
      ext i j; simp only [Z, scatteringMat, W_R, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
        smul_eq_mul, Matrix.mul_diagonal, Matrix.diagonal_mul, submat]; ring
    rw [hSdiff, show (2 : ℝ) = 1 + 1 by norm_num]; exact opNormLe_sub hS_sharp hSR_op
  have hZ_fac : Z = (((2 * Complex.I)⁻¹) • (X * T_0)) * Xᵀ := by rw [hZ_X, Matrix.smul_mul]
  have hZ_th := traceNorm_and_hsNormSq_le_of_factor (((2 * Complex.I)⁻¹) • (X * T_0)) Xᵀ (hZ_fac ▸ hZ_op); let M := regMat X P 0 α
  let Mh := posDefSqrt M hM; let Mih := posDefInvSqrt M hM; let A_P : Matrix Ω {x // x ∈ B} ℂ := ((Real.sqrt α : ℂ) • P) * Mih
  have hU_op : OpNormLe U 1 := (scoreMat_contraction_bounds X P (le_refl 0) hα hM).2.1
  have hAP_op : OpNormLe A_P 1 := by
    have h := (scoreMat_contraction_bounds X P (le_refl 0) hα hM).2.2.2.1
    simpa only [A_P, Matrix.smul_mul] using h
  have hMh_eq : Mh = Uᴴ * X + A_Pᴴ * ((Real.sqrt α : ℂ) • P) := by
    have hM_eq : M = Xᴴ * X + ((Real.sqrt α : ℂ) • P)ᴴ * ((Real.sqrt α : ℂ) • P) := by
      simp only [M, regMat, Complex.ofReal_zero, zero_smul, add_zero, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Complex.star_def, Complex.conj_ofReal]
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt hα]
    have hMihH : Mihᴴ = Mih := posDefInvSqrt_isHermitian M hM
    calc Mh = Mih * M := by rw [← posDefSqrt_mul_self M hM, ← Matrix.mul_assoc, posDefInvSqrt_mul_sqrt, Matrix.one_mul]
      _ = Mih * (Xᴴ * X) + Mih * (((Real.sqrt α : ℂ) • P)ᴴ * ((Real.sqrt α : ℂ) • P)) := by rw [hM_eq, Matrix.mul_add]
      _ = Uᴴ * X + A_Pᴴ * ((Real.sqrt α : ℂ) • P) := by
          change Mih * (Xᴴ * X) + Mih * (((Real.sqrt α : ℂ) • P)ᴴ * ((Real.sqrt α : ℂ) • P)) =
            (X * Mih)ᴴ * X + (((Real.sqrt α : ℂ) • P) * Mih)ᴴ * ((Real.sqrt α : ℂ) • P)
          rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hMihH]; simp only [Matrix.mul_assoc]
  have hMht_eq : Mhᵀ = Xᵀ * matConj U + ((Real.sqrt α : ℂ) • P)ᵀ * matConj A_P := by
    rw [hMh_eq, Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_mul, ← matConj_transpose U, ← matConj_transpose A_P, Matrix.transpose_transpose, Matrix.transpose_transpose]
  have hK_split : K = Uᴴ * (X * T_0 * Xᵀ) * matConj U + Uᴴ * (X * T_0 * ((Real.sqrt α : ℂ) • P)ᵀ) * matConj A_P +
      A_Pᴴ * (((Real.sqrt α : ℂ) • P) * T_0 * Xᵀ) * matConj U +
      A_Pᴴ * (((Real.sqrt α : ℂ) • P) * T_0 * ((Real.sqrt α : ℂ) • P)ᵀ) * matConj A_P := by
    change Mh * T_0 * Mhᵀ = _; rw [hMht_eq, hMh_eq]; simp only [Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc]; abel
  have hB1 : OpNormLe (X * T_0 * Xᵀ) 4 := by
    have heq : X * T_0 * Xᵀ = (2 * Complex.I) • Z := by rw [hZ_X, smul_smul, mul_inv_cancel₀ (by norm_num [Complex.I_ne_zero]), one_smul]
    rw [heq]; have h1 := opNormLe_smul (2 * Complex.I) hZ_op; have hn : ‖(2 : ℂ) * Complex.I‖ = 2 := by simp
    rw [hn] at h1; convert h1 using 1; norm_num
  have hXTP_eq : X * T_0 * Pᵀ = (2 * Complex.I) • ((weightedGreenCol D_vec R G_sharp)ᵀ - (weightedGreenCol D_vec R G)ᵀ) := by
    ext i j
    have h1 : (X * T_0 * Pᵀ) i j = (2 * Complex.I) * (Real.sqrt (D_vec i.1) : ℂ) * (P * T_0 * Pᵀ) i.1 j := by
      simp only [Matrix.mul_apply, Matrix.transpose_apply, hX_eq, Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    rw [h1, ← hDG]; simp only [Matrix.smul_apply, smul_eq_mul, Matrix.sub_apply, Matrix.transpose_apply, weightedGreenCol]
    have hs1 : G_sharp j i.1 = G_sharp i.1 j := congrFun (congrFun hGs_sym i.1) j; have hs2 : G j i.1 = G i.1 j := congrFun (congrFun hG_sym i.1) j
    rw [hs1, hs2]; ring
  have hXTP_op : OpNormLe (X * T_0 * ((Real.sqrt α : ℂ) • P)ᵀ) (2 * Real.sqrt α * (Real.sqrt C_G + Real.sqrt C_Gs)) := by
    rw [Matrix.transpose_smul, Matrix.mul_smul, hXTP_eq, smul_smul]
    have hsm := opNormLe_smul ((Real.sqrt α : ℂ) * (2 * Complex.I)) (opNormLe_sub (opNormLe_transpose hFR_sharp) (opNormLe_transpose hFR_op))
    have hn : ‖(Real.sqrt α : ℂ) * (2 * Complex.I)‖ = 2 * Real.sqrt α := by rw [norm_mul, Complex.norm_of_nonneg (Real.sqrt_nonneg α), norm_mul]; simp; ring
    rw [hn] at hsm; convert hsm using 1; ring
  have hPTX_op : OpNormLe (((Real.sqrt α : ℂ) • P) * T_0 * Xᵀ) (2 * Real.sqrt α * (Real.sqrt C_G + Real.sqrt C_Gs)) := by
    have heq : ((Real.sqrt α : ℂ) • P) * T_0 * Xᵀ = (X * T_0 * ((Real.sqrt α : ℂ) • P)ᵀ)ᵀ := by
      rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hT0_sym, Matrix.mul_assoc]
    rw [heq]; exact opNormLe_transpose hXTP_op
  have hB4 : OpNormLe (((Real.sqrt α : ℂ) • P) * T_0 * ((Real.sqrt α : ℂ) • P)ᵀ) (α * (C_G + C_Gs)) := by
    have heq : ((Real.sqrt α : ℂ) • P) * T_0 * ((Real.sqrt α : ℂ) • P)ᵀ = (α : ℂ) • (G_sharp - G) := by
      rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← Complex.ofReal_mul, Real.mul_self_sqrt hα, hDG]
    rw [heq]; have hsm := opNormLe_smul (α : ℂ) (opNormLe_sub hGCs hGC); rw [Complex.norm_of_nonneg hα] at hsm; convert hsm using 1; ring
  have hK_op : OpNormLe K (4 + 4 * Real.sqrt α * (Real.sqrt C_G + Real.sqrt C_Gs) + α * (C_G + C_Gs)) := by
    rw [hK_split]; have ht1 := opNormLe_mul (opNormLe_mul (opNormLe_conjTranspose hU_op) hB1) (opNormLe_matConj hU_op)
    have ht2 := opNormLe_mul (opNormLe_mul (opNormLe_conjTranspose hU_op) hXTP_op) (opNormLe_matConj hAP_op)
    have ht3 := opNormLe_mul (opNormLe_mul (opNormLe_conjTranspose hAP_op) hPTX_op) (opNormLe_matConj hU_op)
    have ht4 := opNormLe_mul (opNormLe_mul (opNormLe_conjTranspose hAP_op) hB4) (opNormLe_matConj hAP_op)
    convert opNormLe_add (opNormLe_add (opNormLe_add ht1 ht2) ht3) ht4 using 1; ring
  exact ⟨hDG, hZ_X, hZ_U, hZ_op, by rw [hZ_fac]; linarith [hZ_th.1], by rw [hZ_fac]; linarith [hZ_th.2], hK_op⟩
omit [Fintype Ω] [DecidableEq Ω] in
/-- **Core Completion Score Estimates:** from `Z = (2i)⁻¹ • (U * K * Uᵀ)` with `‖U‖_op ≤ 1`,
`‖K‖_op ≤ C_K`, `‖Z‖₁ ≤ 2 r_*`, and `m_i = ‖U_{i:}‖₂² ≤ m_max`: 1. `|Z_{ij}| ≤ (C_K / 2) √(m_i m_j)` and `‖Z_{i:}‖₂² ≤ (C_K² / 4) m_i`
2. `∑_i |Z_{ii}| ≤ 2 r_*`, `∑_i |Z_{ii}|² ≤ C_K r_* m_max`, and `∑_j |Z_{ij}|⁴ ≤ (C_K⁴ / 16) m_i² m_max`. -/
theorem core_completion_score_estimates {R B : Type*} [Fintype R] [Fintype B] [DecidableEq R]
    (Z : Matrix R R ℂ) (U : Matrix R B ℂ) (K : Matrix B B ℂ) {C_K r_star m_max : ℝ} (hZ_U : Z = ((2 * Complex.I)⁻¹) • (U * K * Uᵀ))
    (hU : OpNormLe U 1) (hK : OpNormLe K C_K) (hZ_tr : traceNorm Z ≤ 2 * r_star) (hm_max : 0 ≤ m_max) (hm_le : ∀ i : R, vecNormSq (matRow U i) ≤ m_max) :
    (∀ i j : R, ‖Z i j‖ ≤ (C_K / 2) * Real.sqrt (vecNormSq (matRow U i) * vecNormSq (matRow U j))) ∧
    (∀ i : R, vecNormSq (matRow Z i) ≤ (C_K ^ 2 / 4) * vecNormSq (matRow U i)) ∧ (∑ i : R, ‖Z i i‖ ≤ 2 * r_star) ∧
    (∑ i : R, ‖Z i i‖ ^ 2 ≤ C_K * r_star * m_max) ∧ (∀ i : R, ∑ j : R, ‖Z i j‖ ^ 4 ≤ (C_K ^ 4 / 16) * (vecNormSq (matRow U i)) ^ 2 * m_max) := by
  have hCK_nn : 0 ≤ C_K := hK.1
  have hent : ∀ i j : R, ‖Z i j‖ ≤ (C_K / 2) * Real.sqrt (vecNormSq (matRow U i) * vecNormSq (matRow U j)) := fun i j => by
    have hZij : Z i j = (2 * Complex.I)⁻¹ * cInner (vecConj (matRow U i)) (K *ᵥ matRow U j) := by
      rw [hZ_U, Matrix.smul_apply, smul_eq_mul]; congr 1
      simp only [Matrix.mul_apply, Matrix.transpose_apply, cInner, vecConj, matRow, Matrix.mulVec, dotProduct, star_star, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    rw [hZij, norm_mul, norm_inv, show ‖(2 : ℂ) * Complex.I‖ = 2 by simp]; have hcs := norm_cInner_mulVec_le hK (vecConj (matRow U i)) (matRow U j)
    rw [vecNorm_vecConj, mul_assoc, vecNorm, vecNorm, ← Real.sqrt_mul (vecNormSq_nonneg _)] at hcs
    calc (2 : ℝ)⁻¹ * ‖cInner (vecConj (matRow U i)) (K *ᵥ matRow U j)‖
        ≤ 2⁻¹ * (C_K * Real.sqrt (vecNormSq (matRow U i) * vecNormSq (matRow U j))) := mul_le_mul_of_nonneg_left hcs (by positivity)
      _ = (C_K / 2) * Real.sqrt (vecNormSq (matRow U i) * vecNormSq (matRow U j)) := by ring
  have hrow : ∀ i : R, vecNormSq (matRow Z i) ≤ (C_K ^ 2 / 4) * vecNormSq (matRow U i) := fun i => by
    have hreq : matRow Z i = ((2 * Complex.I)⁻¹) • (U *ᵥ (Kᵀ *ᵥ matRow U i)) := by
      funext j; rw [matRow, hZ_U, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]; congr 1
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.mulVec, dotProduct, matRow, Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    have hv : vecNorm (matRow Z i) ≤ (C_K / 2) * vecNorm (matRow U i) := by
      rw [hreq, vecNorm_smul, norm_inv, show ‖(2 : ℂ) * Complex.I‖ = 2 by simp]
      have h1 : vecNorm (U *ᵥ (Kᵀ *ᵥ matRow U i)) ≤ C_K * vecNorm (matRow U i) := by
        have hu1 := hU.2 (Kᵀ *ᵥ matRow U i); rw [one_mul] at hu1; exact hu1.trans ((opNormLe_transpose hK).2 (matRow U i))
      calc (2 : ℝ)⁻¹ * vecNorm (U *ᵥ (Kᵀ *ᵥ matRow U i)) ≤ 2⁻¹ * (C_K * vecNorm (matRow U i)) := mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = (C_K / 2) * vecNorm (matRow U i) := by ring
    have hnn : -((C_K / 2) * vecNorm (matRow U i)) ≤ vecNorm (matRow Z i) := by
      linarith [vecNorm_nonneg (matRow Z i), mul_nonneg (by positivity : 0 ≤ C_K / 2) (vecNorm_nonneg (matRow U i))]
    have hsq := sq_le_sq' hnn hv; rw [vecNorm_sq, mul_pow, vecNorm_sq] at hsq
    calc vecNormSq (matRow Z i) ≤ (C_K / 2) ^ 2 * vecNormSq (matRow U i) := hsq
      _ = (C_K ^ 2 / 4) * vecNormSq (matRow U i) := by ring
  have hd1 : ∑ i : R, ‖Z i i‖ ≤ 2 * r_star := (sum_abs_diag_le_traceNorm Z).trans hZ_tr
  have hd2 : ∑ i : R, ‖Z i i‖ ^ 2 ≤ C_K * r_star * m_max := by
    calc ∑ i : R, ‖Z i i‖ ^ 2 ≤ ∑ i : R, ((C_K / 2) * m_max) * ‖Z i i‖ := Finset.sum_le_sum fun i _ => by
          have hi := hent i i; rw [Real.sqrt_mul_self (vecNormSq_nonneg _)] at hi
          rw [sq]; exact mul_le_mul_of_nonneg_right (hi.trans (mul_le_mul_of_nonneg_left (hm_le i) (by positivity))) (norm_nonneg _)
      _ = ((C_K / 2) * m_max) * ∑ i : R, ‖Z i i‖ := by rw [← Finset.mul_sum]
      _ ≤ ((C_K / 2) * m_max) * (2 * r_star) := mul_le_mul_of_nonneg_left hd1 (by positivity)
      _ = C_K * r_star * m_max := by ring
  have h4 : ∀ i : R, ∑ j : R, ‖Z i j‖ ^ 4 ≤ (C_K ^ 4 / 16) * (vecNormSq (matRow U i)) ^ 2 * m_max := fun i => by
    have hmi := vecNormSq_nonneg (matRow U i)
    calc ∑ j : R, ‖Z i j‖ ^ 4 ≤ ∑ j : R, ((C_K ^ 2 / 4) * vecNormSq (matRow U i) * m_max) * ‖Z i j‖ ^ 2 := Finset.sum_le_sum fun j _ => by
          have hnn : -((C_K / 2) * Real.sqrt (vecNormSq (matRow U i) * vecNormSq (matRow U j))) ≤ ‖Z i j‖ := by
            linarith [norm_nonneg (Z i j), mul_nonneg (by positivity : 0 ≤ C_K / 2)
              (Real.sqrt_nonneg (vecNormSq (matRow U i) * vecNormSq (matRow U j)))]
          have hsq := sq_le_sq' hnn (hent i j); rw [mul_pow, Real.sq_sqrt (mul_nonneg hmi (vecNormSq_nonneg _))] at hsq
          have hle : ‖Z i j‖ ^ 2 ≤ (C_K ^ 2 / 4) * vecNormSq (matRow U i) * m_max := by
            have h1 := hsq.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hm_le j) hmi) (sq_nonneg (C_K / 2)))
            linarith [show (C_K / 2) ^ 2 * (vecNormSq (matRow U i) * m_max) = (C_K ^ 2 / 4) * vecNormSq (matRow U i) * m_max by ring]
          calc ‖Z i j‖ ^ 4 = ‖Z i j‖ ^ 2 * ‖Z i j‖ ^ 2 := by ring
            _ ≤ ((C_K ^ 2 / 4) * vecNormSq (matRow U i) * m_max) * ‖Z i j‖ ^ 2 := mul_le_mul_of_nonneg_right hle (sq_nonneg _)
      _ = ((C_K ^ 2 / 4) * vecNormSq (matRow U i) * m_max) * vecNormSq (matRow Z i) := by rw [← Finset.mul_sum]; rfl
      _ ≤ ((C_K ^ 2 / 4) * vecNormSq (matRow U i) * m_max) * ((C_K ^ 2 / 4) * vecNormSq (matRow U i)) :=
          mul_le_mul_of_nonneg_left (hrow i) (by positivity)
      _ = (C_K ^ 4 / 16) * (vecNormSq (matRow U i)) ^ 2 * m_max := by ring
  exact ⟨hent, hrow, hd1, hd2, h4⟩
/-- Doubly exponential schedule `τ_0 = 1`, `τ_1 = t^64`, `τ_{j+1} = τ_j^2`. -/
def scheduleTau (t : ℝ) : ℕ → ℝ
  | 0 => 1
  | 1 => t ^ 64
  | j + 2 => (scheduleTau t (j + 1)) ^ 2
lemma scheduleTau_eq_pow (t : ℝ) : ∀ j : ℕ, 1 ≤ j → scheduleTau t j = t ^ (64 * 2 ^ (j - 1))
  | 0, h => absurd h (by omega)
  | 1, _ => by simp [scheduleTau]
  | j + 2, _ => by rw [scheduleTau, scheduleTau_eq_pow t (j + 1) (by omega), ← pow_mul]; congr 1; simp [Nat.pow_succ]; ring
omit [Fintype Ω] [DecidableEq Ω] in
/-- **Schedule Checkpoint Ratio & Level Count:** for `0 < t ≤ 1`, `τ_j / √τ_{j+1} ≤ t^{-32}` for all
`j`, and `64 * 2^(j-1) * (-log t) ≥ B` gives `τ_j ≤ exp(-B)`. -/
theorem scheduleTau_bounds {t : ℝ} (ht_pos : 0 < t) (ht_le : t ≤ 1) :
    (∀ j : ℕ, scheduleTau t j / Real.sqrt (scheduleTau t (j + 1)) ≤ (t ^ 32)⁻¹) ∧
    (∀ (j : ℕ) (B_target : ℝ), 1 ≤ j → B_target ≤ (64 * 2 ^ (j - 1) : ℕ) * (-Real.log t) →
      scheduleTau t j ≤ Real.exp (-B_target)) := by
  refine ⟨fun j => ?_, fun j B_target hj hB => ?_⟩
  · cases j with
    | zero =>
      simp only [scheduleTau]; rw [show t ^ 64 = (t ^ 32) ^ 2 by ring, Real.sqrt_sq (pow_nonneg ht_pos.le 32), one_div]
    | succ k =>
      have hpos : 0 < scheduleTau t (k + 1) := by rw [scheduleTau_eq_pow t (k + 1) (by omega)]; exact pow_pos ht_pos _
      rw [show scheduleTau t (k + 1 + 1) = (scheduleTau t (k + 1)) ^ 2 from rfl, Real.sqrt_sq hpos.le, div_self hpos.ne']
      exact (one_le_inv₀ (pow_pos ht_pos 32)).mpr (pow_le_one₀ ht_pos.le ht_le)
  · rw [scheduleTau_eq_pow t j hj, ← Real.rpow_natCast, Real.rpow_def_of_pos ht_pos, mul_comm]
    exact Real.exp_le_exp.mpr (by linarith)

end CoreCompletionAndSchedule

/-! ## Section 5: Full-Column Orthogonality & Rank-1 `σ_min(M)`-Free Score Update -/

section FullColumnAndRankOneScoreUpdate

variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
omit [Fintype Ω] in
private lemma sum_subtype_union_disjoint {M : Type*} [AddCommMonoid M] (A B R : Finset Ω) (hAB : A = B ∪ R) (hdisj : Disjoint B R) (f : {x // x ∈ A} → M) :
    ∑ a : {x // x ∈ A}, f a =
      (∑ b : {x // x ∈ B}, f ⟨b.1, hAB ▸ Finset.mem_union_left R b.2⟩) +
      (∑ r : {x // x ∈ R}, f ⟨r.1, hAB ▸ Finset.mem_union_right B r.2⟩) := by
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun a : {x // x ∈ A} => a.1 ∈ B)]; congr 1 <;> symm
  · refine Finset.sum_bij (fun (b : {x // x ∈ B}) _ => (⟨b.1, hAB ▸ Finset.mem_union_left R b.2⟩ : {x // x ∈ A}))
      (fun b _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, b.2⟩)
      (fun _ _ _ _ h => Subtype.ext (by simpa using h))
      (fun a ha => ⟨⟨a.1, (Finset.mem_filter.mp ha).2⟩, Finset.mem_univ _, Subtype.ext rfl⟩) (fun _ _ => rfl)
  · refine Finset.sum_bij (fun (r : {x // x ∈ R}) _ => (⟨r.1, hAB ▸ Finset.mem_union_right B r.2⟩ : {x // x ∈ A}))
      (fun r _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.disjoint_right.mp hdisj r.2⟩)
      (fun _ _ _ _ h => Subtype.ext (by simpa using h))
      (fun a ha => ⟨⟨a.1, (Finset.mem_union.mp (hAB ▸ a.2)).resolve_left (Finset.mem_filter.mp ha).2⟩,
        Finset.mem_univ _, Subtype.ext rfl⟩) (fun _ _ => rfl)
omit [Fintype Ω] in
private lemma sum_subtype_erase {M : Type*} [AddCommMonoid M] (R : Finset Ω) (x : {i // i ∈ R}) (f : {i // i ∈ R} → M) : ∑ r : {i // i ∈ R}, f r =
      f x + ∑ r : {i // i ∈ R.erase x.1}, f ⟨r.1, Finset.mem_of_mem_erase r.2⟩ := by
  rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ x)]; congr 1; symm
  refine Finset.sum_bij (fun (r : {i // i ∈ R.erase x.1}) _ => (⟨r.1, Finset.mem_of_mem_erase r.2⟩ : {i // i ∈ R}))
    (fun r _ => Finset.mem_erase.mpr ⟨fun h => (Finset.mem_erase.mp r.2).1 (congrArg Subtype.val h), Finset.mem_univ _⟩)
    (fun _ _ _ _ h => Subtype.ext (by simpa using h)) (fun r hr => ⟨⟨r.1, Finset.mem_erase.mpr ⟨fun h => (Finset.mem_erase.mp hr).1 (Subtype.ext h), r.2⟩⟩,
      Finset.mem_univ _, Subtype.ext rfl⟩) (fun _ _ => rfl)
/-- **Conjugate Loewner Bound:** for active partition `A = B ∪ R` (`Disjoint B R`), `J_0 = S_{BB}`, `Γ
= Xᴴ X`, `Q = Pᴴ P`, `M = Γ + β I + α Q`, and `α C_G ≤ 1`: `Γ = 1 - J_0ᴴ J_0`, `matConj Γ = 1 - J_0 J_0ᴴ`, `matConj P * J_0 = P -
matConj F_R * X`, `LoewnerLe (J_0ᴴ * matConj M * J_0) (3 M)`, and `OpNormLe (M^{-1/2} * J_0ᴴ * (M^{1/2})ᵀ) √3`. -/
theorem conjugate_M_loewner_bound (H₀ : Matrix Ω Ω ℝ) (hH₀ : H₀ᵀ = H₀)
    (D_vec : Ω → ℝ) (hD_nn : ∀ i, 0 ≤ D_vec i) (A B R : Finset Ω) (hAB : A = B ∪ R) (hdisj : Disjoint B R) (hD_supp : ∀ i ∉ A, D_vec i = 0)
    (E : ℝ) (G : Matrix Ω Ω ℂ) {C_G β α : ℝ} (hβ : 0 ≤ β) (hα : 0 ≤ α) (hαCG : α * C_G ≤ 1) (hAG : shiftedDissipativeOp H₀ D_vec E * G = 1)
    (hGA : G * shiftedDissipativeOp H₀ D_vec E = 1) (hGC : OpNormLe G C_G) (hM : (regMat
      (fun (i : {x // x ∈ R}) (j : {x // x ∈ B}) =>
        (2 * Complex.I) * (Real.sqrt (D_vec i.1) : ℂ) * G i.1 j.1 * (Real.sqrt (D_vec j.1) : ℂ))
      (weightedGreenCol D_vec B G) β α).PosDef) :
    let S := scatteringMat D_vec A G; let hBA : B ⊆ A := hAB ▸ Finset.subset_union_left
    let J₀ : Matrix {x // x ∈ B} {x // x ∈ B} ℂ := fun i j => S ⟨i.1, hBA i.2⟩ ⟨j.1, hBA j.2⟩
    let X : Matrix {x // x ∈ R} {x // x ∈ B} ℂ := fun i j =>
      (2 * Complex.I) * (Real.sqrt (D_vec i.1) : ℂ) * G i.1 j.1 * (Real.sqrt (D_vec j.1) : ℂ)
    let P := weightedGreenCol D_vec B G; let F_R := weightedGreenCol D_vec R G; let Γ := Xᴴ * X; let Q := Pᴴ * P; let M := regMat X P β α
    Γ = 1 - J₀ᴴ * J₀ ∧
    matConj Γ = 1 - J₀ * J₀ᴴ ∧
    matConj P * J₀ = P - matConj F_R * X ∧
    LoewnerLe (J₀ᴴ * matConj Γ * J₀) Γ ∧
    LoewnerLe (J₀ᴴ * matConj Q * J₀) ((2 : ℂ) • Q + ((2 * C_G : ℝ) : ℂ) • Γ) ∧
    LoewnerLe (J₀ᴴ * matConj M * J₀) ((3 : ℂ) • M) ∧
    OpNormLe (posDefInvSqrt M hM * J₀ᴴ * (posDefSqrt M hM)ᵀ) (Real.sqrt 3) := by
  intro S hBA J₀ X P F_R Γ Q M; have hRA : R ⊆ A := hAB ▸ Finset.subset_union_right
  have hpkg := scattering_eq5_package H₀ hH₀ D_vec hD_nn A hD_supp E G hAG hGA
  have hS_RB : ∀ (r : {x // x ∈ R}) (b : {x // x ∈ B}), S ⟨r.1, hRA r.2⟩ ⟨b.1, hBA b.2⟩ = X r b := fun r b => by
    have hne : (⟨r.1, hRA r.2⟩ : {x // x ∈ A}) ≠ ⟨b.1, hBA b.2⟩ := fun h =>
      Finset.disjoint_right.mp hdisj r.2 ((by simpa using h : r.1 = b.1) ▸ b.2)
    simp only [S, scatteringMat, X, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, hne, ↓reduceIte, zero_add, Matrix.mul_diagonal, Matrix.diagonal_mul, submat]; ring
  have hS_BR : ∀ (b : {x // x ∈ B}) (r : {x // x ∈ R}), S ⟨b.1, hBA b.2⟩ ⟨r.1, hRA r.2⟩ = X r b := fun b r => by
    simpa [S, Matrix.transpose_apply, hS_RB r b] using congrFun (congrFun hpkg.2.2.2.1 ⟨r.1, hRA r.2⟩) ⟨b.1, hBA b.2⟩
  have hite_eq : ∀ i j : {x // x ∈ B}, (if (⟨i.1, hBA i.2⟩ : {x // x ∈ A}) = ⟨j.1, hBA j.2⟩ then (1 : ℂ) else 0) = (if i = j then (1 : ℂ) else 0) :=
    fun i j => by
      by_cases hij : i = j
      · subst hij; simp
      · have hne : (⟨i.1, hBA i.2⟩ : {x // x ∈ A}) ≠ ⟨j.1, hBA j.2⟩ := fun h => hij (Subtype.ext (by simpa using h))
        simp [hij, hne]
  have hΓ_eq : Γ = 1 - J₀ᴴ * J₀ := by
    ext i j; have h1 := congrFun (congrFun hpkg.2.1 ⟨i.1, hBA i.2⟩) ⟨j.1, hBA j.2⟩
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] at h1; rw [sum_subtype_union_disjoint A B R hAB hdisj] at h1
    have hB : (J₀ᴴ * J₀) i j = ∑ b : {x // x ∈ B}, star (S ⟨b.1, hBA b.2⟩ ⟨i.1, hBA i.2⟩) * S ⟨b.1, hBA b.2⟩ ⟨j.1, hBA j.2⟩ := rfl
    have hR : Γ i j = ∑ r : {x // x ∈ R}, star (S ⟨r.1, hRA r.2⟩ ⟨i.1, hBA i.2⟩) * S ⟨r.1, hRA r.2⟩ ⟨j.1, hBA j.2⟩ := by
      simp only [Γ, Matrix.mul_apply, Matrix.conjTranspose_apply]; exact Finset.sum_congr rfl fun r _ => by rw [hS_RB r i, hS_RB r j]
    have h1' : (J₀ᴴ * J₀) i j + Γ i j = (1 : Matrix {x // x ∈ B} {x // x ∈ B} ℂ) i j := by rw [hB, hR, Matrix.one_apply, ← hite_eq i j]; exact h1
    simp only [Matrix.sub_apply]; linear_combination h1'
  have hΓc_eq : matConj Γ = 1 - J₀ * J₀ᴴ := by
    ext i j; have h1 := congrFun (congrFun hpkg.2.2.1 ⟨i.1, hBA i.2⟩) ⟨j.1, hBA j.2⟩
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] at h1; rw [sum_subtype_union_disjoint A B R hAB hdisj] at h1
    have hB : (J₀ * J₀ᴴ) i j = ∑ b : {x // x ∈ B}, S ⟨i.1, hBA i.2⟩ ⟨b.1, hBA b.2⟩ * star (S ⟨j.1, hBA j.2⟩ ⟨b.1, hBA b.2⟩) := rfl
    have hR : matConj Γ i j = ∑ r : {x // x ∈ R}, S ⟨i.1, hBA i.2⟩ ⟨r.1, hRA r.2⟩ * star (S ⟨j.1, hBA j.2⟩ ⟨r.1, hRA r.2⟩) := by
      simp only [matConj, Matrix.map_apply, Γ, Matrix.mul_apply, Matrix.conjTranspose_apply, map_sum, map_mul, Complex.star_def, Complex.conj_conj]
      exact Finset.sum_congr rfl fun r _ => by rw [hS_BR i r, hS_BR j r]
    have h1' : (J₀ * J₀ᴴ) i j + matConj Γ i j = (1 : Matrix {x // x ∈ B} {x // x ∈ B} ℂ) i j := by rw [hB, hR, Matrix.one_apply, ← hite_eq i j]; exact h1
    simp only [Matrix.sub_apply]; linear_combination h1'
  have hPJ : matConj P * J₀ = P - matConj F_R * X := by
    ext ω j; have h1 := congrFun (congrFun hpkg.2.2.2.2.1 ω) ⟨j.1, hBA j.2⟩
    simp only [Matrix.mul_apply, matConj, Matrix.map_apply] at h1; rw [sum_subtype_union_disjoint A B R hAB hdisj] at h1
    have hB : (matConj P * J₀) ω j = ∑ b : {x // x ∈ B}, (starRingEnd ℂ) (weightedGreenCol D_vec A G ω ⟨b.1, hBA b.2⟩) * S ⟨b.1, hBA b.2⟩ ⟨j.1, hBA j.2⟩ := rfl
    have hR : (matConj F_R * X) ω j = ∑ r : {x // x ∈ R}, (starRingEnd ℂ) (weightedGreenCol D_vec A G ω ⟨r.1, hRA r.2⟩) * S ⟨r.1, hRA r.2⟩ ⟨j.1, hBA j.2⟩ := by
      simp only [Matrix.mul_apply, matConj, Matrix.map_apply, F_R, weightedGreenCol]; exact Finset.sum_congr rfl fun r _ => by rw [hS_RB r j]
    have h1' : (matConj P * J₀) ω j + (matConj F_R * X) ω j = P ω j := by rw [hB, hR]; exact h1
    simp only [Matrix.sub_apply]; linear_combination h1'
  have hL_Γ : LoewnerLe (J₀ᴴ * matConj Γ * J₀) Γ := fun v => by
    have hJ : J₀ᴴ * J₀ = 1 - Γ := by rw [hΓ_eq]; abel
    have hprod : J₀ᴴ * matConj Γ * J₀ = Γ - Γ * Γ := by
      calc J₀ᴴ * matConj Γ * J₀ = J₀ᴴ * (1 - J₀ * J₀ᴴ) * J₀ := by rw [hΓc_eq]
        _ = (J₀ᴴ * J₀) - (J₀ᴴ * J₀) * (J₀ᴴ * J₀) := by simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.mul_assoc]
        _ = (1 - Γ) - (1 - Γ) * (1 - Γ) := by rw [hJ]
        _ = Γ - Γ * Γ := by simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_one]; abel
    rw [hprod, Matrix.sub_mulVec, cInner_sub_right, Complex.sub_re]; have hΓH : Γᴴ = Γ := Matrix.isHermitian_conjTranspose_mul_self X
    have hnn : 0 ≤ (cInner v ((Γ * Γ) *ᵥ v)).re := by rw [← Matrix.mulVec_mulVec, cInner_mulVec_right, hΓH, cInner_self_re]; exact vecNormSq_nonneg _
    linarith
  have hFR_op : OpNormLe F_R (Real.sqrt C_G) := opNormLe_weightedGreenCol_subset D_vec A R hRA G (hpkg.2.2.2.2.2.2.1 C_G hGC)
  have hL_Q : LoewnerLe (J₀ᴴ * matConj Q * J₀) ((2 : ℂ) • Q + ((2 * C_G : ℝ) : ℂ) • Γ) := fun v => by
    have hQc : matConj Q = (matConj P)ᴴ * matConj P := by
      ext i j; simp only [Q, matConj, Matrix.map_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
        map_sum, map_mul, Complex.star_def, Complex.conj_conj]
    have hL : (cInner v ((J₀ᴴ * matConj Q * J₀) *ᵥ v)).re = vecNormSq ((matConj P * J₀) *ᵥ v) := by
      have hfac : J₀ᴴ * matConj Q * J₀ = (matConj P * J₀)ᴴ * (matConj P * J₀) := by rw [hQc, Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
      rw [hfac, ← Matrix.mulVec_mulVec, cInner_mulVec_right, Matrix.conjTranspose_conjTranspose, cInner_self_re]
    have hQv : (cInner v (Q *ᵥ v)).re = vecNormSq (P *ᵥ v) := by
      rw [← Matrix.mulVec_mulVec, cInner_mulVec_right, Matrix.conjTranspose_conjTranspose, cInner_self_re]
    have hΓv : (cInner v (Γ *ᵥ v)).re = vecNormSq (X *ᵥ v) := by
      rw [← Matrix.mulVec_mulVec, cInner_mulVec_right, Matrix.conjTranspose_conjTranspose, cInner_self_re]
    have hR : (cInner v (((2 : ℂ) • Q + ((2 * C_G : ℝ) : ℂ) • Γ) *ᵥ v)).re = 2 * vecNormSq (P *ᵥ v) + (2 * C_G) * vecNormSq (X *ᵥ v) := by
      rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, cInner_add_right, Complex.add_re, cInner_smul_right, cInner_smul_right]; simp [Complex.mul_re, hQv, hΓv]
    rw [hL, hR, hPJ, Matrix.sub_mulVec]
    have hpar : vecNormSq (P *ᵥ v - (matConj F_R * X) *ᵥ v) ≤ 2 * vecNormSq (P *ᵥ v) + 2 * vecNormSq ((matConj F_R * X) *ᵥ v) := by
      unfold vecNormSq; rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun ω _ => ?_
      have htr : ‖(P *ᵥ v - (matConj F_R * X) *ᵥ v) ω‖ ≤ ‖(P *ᵥ v) ω‖ + ‖((matConj F_R * X) *ᵥ v) ω‖ := by
        simpa [Pi.sub_apply] using norm_sub_le ((P *ᵥ v) ω) (((matConj F_R * X) *ᵥ v) ω)
      have hnn : -(‖(P *ᵥ v) ω‖ + ‖((matConj F_R * X) *ᵥ v) ω‖) ≤ ‖(P *ᵥ v - (matConj F_R * X) *ᵥ v) ω‖ := by
        linarith [norm_nonneg ((P *ᵥ v) ω), norm_nonneg (((matConj F_R * X) *ᵥ v) ω), norm_nonneg ((P *ᵥ v - (matConj F_R * X) *ᵥ v) ω)]
      have hsq := sq_le_sq' hnn htr; nlinarith [sq_nonneg (‖(P *ᵥ v) ω‖ - ‖((matConj F_R * X) *ᵥ v) ω‖)]
    have hFX : vecNormSq ((matConj F_R * X) *ᵥ v) ≤ C_G * vecNormSq (X *ᵥ v) := by
      rw [← Matrix.mulVec_mulVec]
      simpa [Real.sq_sqrt hGC.1] using (opNormLe_iff_sq (matConj F_R) (Real.sqrt_nonneg C_G)).mp (opNormLe_matConj hFR_op) (X *ᵥ v)
    linarith
  have hL_M : LoewnerLe (J₀ᴴ * matConj M * J₀) ((3 : ℂ) • M) := fun v => by
    have hMc : matConj M = matConj Γ + (β : ℂ) • (1 : Matrix {x // x ∈ B} {x // x ∈ B} ℂ) + (α : ℂ) • matConj Q := by
      simp only [M, regMat, matConj_add, matConj_smul, matConj_one, Complex.star_def, Complex.conj_ofReal]; rfl
    have hsplit : J₀ᴴ * matConj M * J₀ = J₀ᴴ * matConj Γ * J₀ + (β : ℂ) • (J₀ᴴ * J₀) + (α : ℂ) • (J₀ᴴ * matConj Q * J₀) := by
      rw [hMc]; simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
    have hJle1 : LoewnerLe (J₀ᴴ * J₀) (1 : Matrix {x // x ∈ B} {x // x ∈ B} ℂ) := fun w => by
      have h1 : J₀ᴴ * J₀ = 1 - Γ := by rw [hΓ_eq]; abel
      rw [h1, Matrix.sub_mulVec, cInner_sub_right, Complex.sub_re]
      have hnn : 0 ≤ (cInner w (Γ *ᵥ w)).re := by
        rw [← Matrix.mulVec_mulVec, cInner_mulVec_right, Matrix.conjTranspose_conjTranspose, cInner_self_re]; exact vecNormSq_nonneg _
      linarith
    have h1 := hL_Γ v; have h2 := loewnerLe_smul hβ hJle1 v; have h3 := loewnerLe_smul hα hL_Q v
    have hΓv : (cInner v (Γ *ᵥ v)).re = vecNormSq (X *ᵥ v) := by
      rw [← Matrix.mulVec_mulVec, cInner_mulVec_right, Matrix.conjTranspose_conjTranspose, cInner_self_re]
    have hQv : (cInner v (Q *ᵥ v)).re = vecNormSq (P *ᵥ v) := by
      rw [← Matrix.mulVec_mulVec, cInner_mulVec_right, Matrix.conjTranspose_conjTranspose, cInner_self_re]
    have h1v : (cInner v (((β : ℂ) • (1 : Matrix {x // x ∈ B} {x // x ∈ B} ℂ)) *ᵥ v)).re = β * vecNormSq v := by
      rw [Matrix.smul_mulVec, Matrix.one_mulVec, cInner_smul_right, cInner_self]; simp [Complex.mul_re]
    have h3r : (cInner v (((α : ℂ) • ((2 : ℂ) • Q + ((2 * C_G : ℝ) : ℂ) • Γ)) *ᵥ v)).re =
        2 * α * vecNormSq (P *ᵥ v) + 2 * (α * C_G) * vecNormSq (X *ᵥ v) := by
      rw [Matrix.smul_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, cInner_smul_right, cInner_add_right, cInner_smul_right, cInner_smul_right]; simp [Complex.mul_re, hQv, hΓv]; ring
    have hquad_add : (cInner v ((J₀ᴴ * matConj M * J₀) *ᵥ v)).re =
        (cInner v ((J₀ᴴ * matConj Γ * J₀) *ᵥ v)).re + (cInner v (((β : ℂ) • (J₀ᴴ * J₀)) *ᵥ v)).re +
        (cInner v (((α : ℂ) • (J₀ᴴ * matConj Q * J₀)) *ᵥ v)).re := by
      rw [hsplit]; simp only [Matrix.add_mulVec, cInner_add_right, Complex.add_re]
    have hR3 : (cInner v (((3 : ℂ) • M) *ᵥ v)).re = 3 * (vecNormSq (X *ᵥ v) + β * vecNormSq v + α * vecNormSq (P *ᵥ v)) := by
      rw [Matrix.smul_mulVec, cInner_smul_right, Complex.mul_re]
      have hMquad : (cInner v (M *ᵥ v)).re = vecNormSq (X *ᵥ v) + β * vecNormSq v + α * vecNormSq (P *ᵥ v) := regMat_quadForm X P β α v; simp [hMquad]
    rw [hquad_add, hR3]; nlinarith [vecNormSq_nonneg (X *ᵥ v), vecNormSq_nonneg v, vecNormSq_nonneg (P *ᵥ v), h1, h2, h3, hΓv, h1v, h3r, hαCG, hβ, hα]
  have hKJ_op : OpNormLe (posDefInvSqrt M hM * J₀ᴴ * (posDefSqrt M hM)ᵀ) (Real.sqrt 3) := by
    let KJ := posDefInvSqrt M hM * J₀ᴴ * (posDefSqrt M hM)ᵀ
    have hMtH : ((posDefSqrt M hM)ᵀ)ᴴ = (posDefSqrt M hM)ᵀ := by
      calc ((posDefSqrt M hM)ᵀ)ᴴ = (matConj (posDefSqrt M hM))ᴴ := by
            rw [matConj_eq_transpose_of_isHermitian (posDefSqrt_isHermitian M hM)]
        _ = (posDefSqrt M hM)ᵀ := matConj_conjTranspose _
    have hMihH : (posDefInvSqrt M hM)ᴴ = posDefInvSqrt M hM := posDefInvSqrt_isHermitian M hM
    have hKJ_H : KJᴴ = (posDefSqrt M hM)ᵀ * J₀ * posDefInvSqrt M hM := by
      simp only [KJ, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hMihH, hMtH, Matrix.mul_assoc]
    have hH_op : OpNormLe KJᴴ (Real.sqrt 3) := (opNormLe_iff_sq KJᴴ (Real.sqrt_nonneg 3)).mpr fun w => by
      let z := posDefInvSqrt M hM *ᵥ w
      have hMt2 : (posDefSqrt M hM)ᵀ * (posDefSqrt M hM)ᵀ = matConj M := by
        rw [← Matrix.transpose_mul, posDefSqrt_mul_self, ← matConj_eq_transpose_of_isHermitian hM.1]
      have hsq_z : ∀ z' : {x // x ∈ B} → ℂ, vecNormSq ((posDefSqrt M hM)ᵀ *ᵥ (J₀ *ᵥ z')) = (cInner z' ((J₀ᴴ * matConj M * J₀) *ᵥ z')).re := fun z' => by
        rw [← cInner_self_re, cInner_mulVec_left, hMtH, Matrix.mulVec_mulVec, hMt2, cInner_mulVec_left, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
      have hsq : vecNormSq (KJᴴ *ᵥ w) = (cInner z ((J₀ᴴ * matConj M * J₀) *ᵥ z)).re := by
        have h1 : KJᴴ *ᵥ w = (posDefSqrt M hM)ᵀ *ᵥ (J₀ *ᵥ z) := by rw [hKJ_H]; simp only [z, ← Matrix.mulVec_mulVec]
        rw [h1, hsq_z z]
      have hM_z : (cInner z (M *ᵥ z)).re = vecNormSq w := by
        change (cInner (posDefInvSqrt M hM *ᵥ w) (M *ᵥ (posDefInvSqrt M hM *ᵥ w))).re = _
        rw [cInner_mulVec_left, hMihH, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, posDefInvSqrt_mul_M_mul_invSqrt, Matrix.one_mulVec, cInner_self_re]
      rw [hsq, Real.sq_sqrt (by norm_num)]; have hle := hL_M z; rw [Matrix.smul_mulVec, cInner_smul_right] at hle
      simpa [Complex.mul_re, hM_z] using hle
    simpa [Matrix.conjTranspose_conjTranspose] using opNormLe_conjTranspose hH_op
  exact ⟨hΓ_eq, hΓc_eq, hPJ, hL_Γ, hL_Q, hL_M, hKJ_op⟩
/-- **Full-Column Orthogonality Bound:** at a query `x ∈ R` (`R' = R \ {x}`), `Xᴴ S_{Rx} = - J_0ᴴ
X_{x:}`, `‖Uᴴ S_{Rx}‖₂ ≤ √3 √m_x`, and for `b = U_{R'}ᴴ v` with `v_i = √t G_{ix} √(d_i / d_x)`, `‖b‖₂ ≤ ((√3 + 1) / (2 d_x)) √(m_x /
t)`. -/
theorem full_column_orthogonality_bound (H₀ : Matrix Ω Ω ℝ) (hH₀ : H₀ᵀ = H₀)
    (D_vec d_vec : Ω → ℝ) (hD_nn : ∀ i, 0 ≤ D_vec i) (hd_nn : ∀ i, 0 ≤ d_vec i) (A B R : Finset Ω) (hAB : A = B ∪ R) (hdisj : Disjoint B R)
    (hD_supp : ∀ i ∉ A, D_vec i = 0) {t C_G β α : ℝ} (ht : 0 < t)
    (hD_eq : ∀ i ∈ A, D_vec i = t * d_vec i) (hβ : 0 ≤ β) (hα : 0 ≤ α) (hαCG : α * C_G ≤ 1) (E : ℝ) (G : Matrix Ω Ω ℂ)
    (hAG : shiftedDissipativeOp H₀ D_vec E * G = 1) (hGA : G * shiftedDissipativeOp H₀ D_vec E = 1) (hGC : OpNormLe G C_G) (hM : (regMat
      (fun (i : {x // x ∈ R}) (j : {x // x ∈ B}) =>
        (2 * Complex.I) * (Real.sqrt (D_vec i.1) : ℂ) * G i.1 j.1 * (Real.sqrt (D_vec j.1) : ℂ))
      (weightedGreenCol D_vec B G) β α).PosDef)
    (x : {i // i ∈ R}) (hdx : 0 < d_vec x.1) :
    let hBA : B ⊆ A := hAB ▸ Finset.subset_union_left; let hRA : R ⊆ A := hAB ▸ Finset.subset_union_right; let S := scatteringMat D_vec A G
    let J₀ : Matrix {x // x ∈ B} {x // x ∈ B} ℂ := fun i j => S ⟨i.1, hBA i.2⟩ ⟨j.1, hBA j.2⟩
    let X : Matrix {x // x ∈ R} {x // x ∈ B} ℂ := fun i j =>
      (2 * Complex.I) * (Real.sqrt (D_vec i.1) : ℂ) * G i.1 j.1 * (Real.sqrt (D_vec j.1) : ℂ)
    let P := weightedGreenCol D_vec B G; let U := scoreMat X P β α hM; let R' := R.erase x.1
    let U_R' : Matrix {i // i ∈ R'} {j // j ∈ B} ℂ := fun i j => U ⟨i.1, Finset.mem_of_mem_erase i.2⟩ j
    let S_Rx : {i // i ∈ R} → ℂ := fun i => S ⟨i.1, hRA i.2⟩ ⟨x.1, hRA x.2⟩
    let v : {i // i ∈ R'} → ℂ := fun i =>
      (Real.sqrt t : ℂ) * G i.1 x.1 * (Real.sqrt (d_vec i.1 / d_vec x.1) : ℂ)
    Xᴴ *ᵥ S_Rx = -(J₀ᴴ *ᵥ matRow X x) ∧
    vecNorm (Uᴴ *ᵥ S_Rx) ≤ Real.sqrt 3 * Real.sqrt (rowScore X P β α hM x) ∧ (∀ i : {r // r ∈ R'}, S_Rx ⟨i.1, Finset.mem_of_mem_erase i.2⟩ =
      (2 * Complex.I * (Real.sqrt t : ℂ) * (d_vec x.1 : ℂ)) * v i) ∧
    vecNorm (U_R'ᴴ *ᵥ v) ≤
      ((Real.sqrt 3 + 1) / (2 * d_vec x.1)) * Real.sqrt (rowScore X P β α hM x / t) := by
  intro hBA hRA S J₀ X P U R' U_R' S_Rx v; have hpkg := scattering_eq5_package H₀ hH₀ D_vec hD_nn A hD_supp E G hAG hGA
  have hloew := conjugate_M_loewner_bound H₀ hH₀ D_vec hD_nn A B R hAB hdisj hD_supp E G hβ hα hαCG hAG hGA hGC hM
  have hS_RB : ∀ (r : {i // i ∈ R}) (b : {i // i ∈ B}), S ⟨r.1, hRA r.2⟩ ⟨b.1, hBA b.2⟩ = X r b := fun r b => by
    have hne : (⟨r.1, hRA r.2⟩ : {i // i ∈ A}) ≠ ⟨b.1, hBA b.2⟩ := fun h =>
      Finset.disjoint_right.mp hdisj r.2 ((by simpa using h : r.1 = b.1) ▸ b.2)
    simp only [S, scatteringMat, X, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, hne, ↓reduceIte, zero_add, Matrix.mul_diagonal, Matrix.diagonal_mul, submat]; ring
  have hS_BR : ∀ (b : {i // i ∈ B}) (r : {i // i ∈ R}), S ⟨b.1, hBA b.2⟩ ⟨r.1, hRA r.2⟩ = X r b := fun b r => by
    simpa [S, Matrix.transpose_apply, hS_RB r b] using congrFun (congrFun hpkg.2.2.2.1 ⟨r.1, hRA r.2⟩) ⟨b.1, hBA b.2⟩
  have horth : Xᴴ *ᵥ S_Rx = -(J₀ᴴ *ᵥ matRow X x) := by
    funext j
    have hne : (⟨j.1, hBA j.2⟩ : {i // i ∈ A}) ≠ ⟨x.1, hRA x.2⟩ := fun h =>
      Finset.disjoint_right.mp hdisj x.2 ((by simpa using h : j.1 = x.1) ▸ j.2)
    have h1 := congrFun (congrFun hpkg.2.1 ⟨j.1, hBA j.2⟩) ⟨x.1, hRA x.2⟩
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, hne, ↓reduceIte] at h1
    rw [sum_subtype_union_disjoint A B R hAB hdisj] at h1
    have hB : (J₀ᴴ *ᵥ matRow X x) j = ∑ b : {i // i ∈ B}, star (S ⟨b.1, hBA b.2⟩ ⟨j.1, hBA j.2⟩) * S ⟨b.1, hBA b.2⟩ ⟨x.1, hRA x.2⟩ := by
      simp only [Matrix.mulVec, dotProduct, matRow]
      exact Finset.sum_congr rfl fun b _ => by
        have hJ : J₀ᴴ j b = star (S ⟨b.1, hBA b.2⟩ ⟨j.1, hBA j.2⟩) := rfl; rw [hJ, hS_BR b x]
    have hR : (Xᴴ *ᵥ S_Rx) j = ∑ r : {i // i ∈ R}, star (S ⟨r.1, hRA r.2⟩ ⟨j.1, hBA j.2⟩) * S ⟨r.1, hRA r.2⟩ ⟨x.1, hRA x.2⟩ := by
      simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, S_Rx]; exact Finset.sum_congr rfl fun r _ => by rw [hS_RB r j]
    have h2 : (J₀ᴴ *ᵥ matRow X x) j + (Xᴴ *ᵥ S_Rx) j = 0 := by rw [hB, hR]; exact h1
    simp only [Pi.neg_apply]; linear_combination h2
  have hUS_le : vecNorm (Uᴴ *ᵥ S_Rx) ≤ Real.sqrt 3 * Real.sqrt (rowScore X P β α hM x) := by
    let M := regMat X P β α
    have hrowX : matRow X x = (posDefSqrt M hM)ᵀ *ᵥ matRow U x := by
      funext j; simp only [matRow, Matrix.mulVec, dotProduct, Matrix.transpose_apply, U, scoreMat]
      have h1 : ∑ k : {i // i ∈ B}, posDefSqrt M hM k j * (X * posDefInvSqrt M hM) x k = (X * (posDefInvSqrt M hM * posDefSqrt M hM)) x j := by
        simp only [Matrix.mul_apply, Finset.mul_sum]; rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
      rw [h1, posDefInvSqrt_mul_sqrt, Matrix.mul_one]
    have heq : Uᴴ *ᵥ S_Rx = -((posDefInvSqrt M hM * J₀ᴴ * (posDefSqrt M hM)ᵀ) *ᵥ matRow U x) := by
      have hU_H : Uᴴ = posDefInvSqrt M hM * Xᴴ := by change (X * posDefInvSqrt M hM)ᴴ = _; rw [Matrix.conjTranspose_mul, posDefInvSqrt_isHermitian M hM]
      rw [hU_H, ← Matrix.mulVec_mulVec, horth, Matrix.mulVec_neg, hrowX, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
    have hneg : vecNorm (Uᴴ *ᵥ S_Rx) = vecNorm ((posDefInvSqrt M hM * J₀ᴴ * (posDefSqrt M hM)ᵀ) *ᵥ matRow U x) := by
      rw [heq]; have : -((posDefInvSqrt M hM * J₀ᴴ * (posDefSqrt M hM)ᵀ) *ᵥ matRow U x) =
        (-1 : ℂ) • ((posDefInvSqrt M hM * J₀ᴴ * (posDefSqrt M hM)ᵀ) *ᵥ matRow U x) := by funext; simp
      rw [this, vecNorm_smul]; simp
    rw [hneg]; exact hloew.2.2.2.2.2.2.2 (matRow U x)
  have hS_off : ∀ i : {r // r ∈ R'}, S_Rx ⟨i.1, Finset.mem_of_mem_erase i.2⟩ =
      (2 * Complex.I * (Real.sqrt t : ℂ) * (d_vec x.1 : ℂ)) * v i := fun i => by
    have hne : (⟨i.1, hRA (Finset.mem_of_mem_erase i.2)⟩ : {r // r ∈ A}) ≠ ⟨x.1, hRA x.2⟩ := fun h =>
      (Finset.mem_erase.mp i.2).1 (by simpa using h)
    simp only [S_Rx, S, scatteringMat, v, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, hne, ↓reduceIte, zero_add, Matrix.mul_diagonal, Matrix.diagonal_mul, submat]
    rw [hD_eq i.1 (hRA (Finset.mem_of_mem_erase i.2)), hD_eq x.1 (hRA x.2)]
    have h1 : Real.sqrt (t * d_vec i.1) * Real.sqrt (t * d_vec x.1) = t * d_vec x.1 * Real.sqrt (d_vec i.1 / d_vec x.1) := by
      rw [Real.sqrt_mul ht.le, Real.sqrt_mul ht.le, Real.sqrt_div (hd_nn i.1)]; have hne0 : Real.sqrt (d_vec x.1) ≠ 0 := Real.sqrt_ne_zero'.mpr hdx
      field_simp [hne0]; rw [Real.sq_sqrt ht.le, Real.sq_sqrt hdx.le]; ring
    have h2 : (Real.sqrt (t * d_vec i.1) : ℂ) * (Real.sqrt (t * d_vec x.1) : ℂ) =
        ((Real.sqrt t : ℂ) * (Real.sqrt t : ℂ)) * (d_vec x.1 : ℂ) * (Real.sqrt (d_vec i.1 / d_vec x.1) : ℂ) := by
      rw [← Complex.ofReal_mul, h1, ← Complex.ofReal_mul, Real.mul_self_sqrt ht.le]; push_cast; ring
    linear_combination (2 * Complex.I * G i.1 x.1) * h2
  have hb_le : vecNorm (U_R'ᴴ *ᵥ v) ≤ ((Real.sqrt 3 + 1) / (2 * d_vec x.1)) * Real.sqrt (rowScore X P β α hM x / t) := by
    let αc : ℂ := 2 * Complex.I * (Real.sqrt t : ℂ) * (d_vec x.1 : ℂ)
    have hsplit : αc • (U_R'ᴴ *ᵥ v) = Uᴴ *ᵥ S_Rx - (S_Rx x) • vecConj (matRow U x) := by
      funext j; simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
        Matrix.conjTranspose_apply, vecConj, matRow]
      rw [sum_subtype_erase R x]
      have hsum : ∑ r : {i // i ∈ R'}, star (U ⟨r.1, Finset.mem_of_mem_erase r.2⟩ j) *
            S_Rx ⟨r.1, Finset.mem_of_mem_erase r.2⟩ = αc * ∑ r : {i // i ∈ R'}, star (U_R' r j) * v r := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ => by rw [hS_off r]; simp only [U_R']; ring
      rw [hsum]; ring
    have hSxx_le : ‖S_Rx x‖ ≤ 1 := norm_entry_le_of_opNormLe (opNormLe_of_unitary S hpkg.2.1) ⟨x.1, hRA x.2⟩ ⟨x.1, hRA x.2⟩
    have hαc_norm : ‖αc‖ = 2 * Real.sqrt t * d_vec x.1 := by
      simp only [αc, norm_mul, Complex.norm_I, mul_one, Complex.norm_of_nonneg (Real.sqrt_nonneg t), Complex.norm_of_nonneg hdx.le]; norm_num
    have htri : ‖αc‖ * vecNorm (U_R'ᴴ *ᵥ v) ≤ (Real.sqrt 3 + 1) * Real.sqrt (rowScore X P β α hM x) := by
      rw [← vecNorm_smul, hsplit]
      have hsub : Uᴴ *ᵥ S_Rx - S_Rx x • vecConj (matRow U x) = Uᴴ *ᵥ S_Rx + (-S_Rx x) • vecConj (matRow U x) := by funext j; simp; ring
      have h1 : vecNorm (Uᴴ *ᵥ S_Rx - S_Rx x • vecConj (matRow U x)) ≤ vecNorm (Uᴴ *ᵥ S_Rx) + ‖S_Rx x‖ * vecNorm (matRow U x) := by
        rw [hsub]; have h := vecNorm_add_le (Uᴴ *ᵥ S_Rx) ((-S_Rx x) • vecConj (matRow U x)); rwa [vecNorm_smul, norm_neg, vecNorm_vecConj] at h
      have h2 : ‖S_Rx x‖ * vecNorm (matRow U x) ≤ Real.sqrt (rowScore X P β α hM x) := by
        have h := mul_le_mul_of_nonneg_right hSxx_le (vecNorm_nonneg (matRow U x)); rw [one_mul] at h; exact h
      linarith
    rw [hαc_norm] at htri; rw [Real.sqrt_div ((rowScore_basic_bounds X P hβ hα hM).1 x)]
    have hdiv : vecNorm (U_R'ᴴ *ᵥ v) ≤ ((Real.sqrt 3 + 1) * Real.sqrt (rowScore X P β α hM x)) / (2 * Real.sqrt t * d_vec x.1) :=
      (le_div_iff₀ (by positivity : 0 < 2 * Real.sqrt t * d_vec x.1)).mpr (by linarith)
    convert hdiv using 1; ring
  exact ⟨horth, hUS_le, hS_off, hb_le⟩
/-- **Rank-1 Heat Score Update Identities & `σ_min(M)`-Free Regularizer Trace-Norm Bound:** under a
single-site rank-1 update `G'_{ij} = G_{ij} + c √t G_{ix} G_{xj}` at `x ∈ R`: `Y = U_{R'} + c (v ⊗ u)`, `D_0 = (|c|² ‖v‖₂² - 1)(ū ⊗ u)
+ c(b ⊗ u) + c̄(ū ⊗ b̄)`, `E_P = (√α c / (2i √d_x))(G_{:x} ⊗ u)`, `Z = A_Pᴴ E_P + E_Pᴴ A_P + E_Pᴴ E_P`, `M' = M^{1/2}(1 + D_0 +
Z)M^{1/2}`, `m'_i = ((Y D_1⁻¹ Yᴴ)_{ii}).re`, `‖E_P‖₁ ≤ (√α ‖c‖ √C_G √m_x) / (2 d_x √t)`, and **`‖Z‖₁ ≤ 2 ‖E_P‖₁ + ‖E_P‖₁²` (independent
of `σ_min(M)`)**. -/
theorem rank1_heat_score_update_and_regularizer_bound (H₀ : Matrix Ω Ω ℝ) (hH₀ : H₀ᵀ = H₀)
    (D_vec d_vec : Ω → ℝ) (hD_nn : ∀ i, 0 ≤ D_vec i) (hd_nn : ∀ i, 0 ≤ d_vec i) (A B R : Finset Ω) (_hBA : B ⊆ A) (hRA : R ⊆ A)
    (hD_supp : ∀ i ∉ A, D_vec i = 0) {t C_G β α : ℝ} (ht : 0 < t) (hD_eq : ∀ i ∈ A, D_vec i = t * d_vec i) (hβ : 0 ≤ β) (hα : 0 ≤ α)
    (E : ℝ) (G G' : Matrix Ω Ω ℂ) (c : ℂ) (hAG : shiftedDissipativeOp H₀ D_vec E * G = 1) (hGA : G * shiftedDissipativeOp H₀ D_vec E = 1)
    (hGC : OpNormLe G C_G) (hM : (regMat
      (fun (i : {x // x ∈ R}) (j : {x // x ∈ B}) =>
        (2 * Complex.I) * (Real.sqrt (D_vec i.1) : ℂ) * G i.1 j.1 * (Real.sqrt (D_vec j.1) : ℂ))
      (weightedGreenCol D_vec B G) β α).PosDef)
    (x : {i // i ∈ R}) (hdx : 0 < d_vec x.1) (hG' : ∀ i j : Ω, G' i j = G i j + c * (Real.sqrt t : ℂ) * G i x.1 * G x.1 j) :
    let X : Matrix {i // i ∈ R} {j // j ∈ B} ℂ := fun i j =>
      (2 * Complex.I) * (Real.sqrt (D_vec i.1) : ℂ) * G i.1 j.1 * (Real.sqrt (D_vec j.1) : ℂ)
    let P := weightedGreenCol D_vec B G; let R' := R.erase x.1
    let X' : Matrix {i // i ∈ R'} {j // j ∈ B} ℂ := fun i j =>
      (2 * Complex.I) * (Real.sqrt (D_vec i.1) : ℂ) * G' i.1 j.1 * (Real.sqrt (D_vec j.1) : ℂ)
    let P' := weightedGreenCol D_vec B G'; let M := regMat X P β α; let M' := regMat X' P' β α; let U := scoreMat X P β α hM; let u := matRow U x
    let U_R' : Matrix {i // i ∈ R'} {j // j ∈ B} ℂ := fun i j => U ⟨i.1, Finset.mem_of_mem_erase i.2⟩ j
    let v : {i // i ∈ R'} → ℂ := fun i =>
      (Real.sqrt t : ℂ) * G i.1 x.1 * (Real.sqrt (d_vec i.1 / d_vec x.1) : ℂ)
    let b : {j // j ∈ B} → ℂ := U_R'ᴴ *ᵥ v; let Y := X' * posDefInvSqrt M hM; let D_0 := Yᴴ * Y - Uᴴ * U
    let A_P := ((Real.sqrt α : ℂ) • P) * posDefInvSqrt M hM; let E_P := ((Real.sqrt α : ℂ) • (P' - P)) * posDefInvSqrt M hM
    let Z := (α : ℂ) • (posDefInvSqrt M hM * (P'ᴴ * P' - Pᴴ * P) * posDefInvSqrt M hM)
    Y = U_R' + c • outerProd v u ∧
    D_0 = (((‖c‖ ^ 2 * vecNormSq v - 1 : ℝ) : ℂ) • outerProd (vecConj u) u +
      c • outerProd b u + star c • outerProd (vecConj u) (vecConj b)) ∧
    E_P = (((Real.sqrt α : ℂ) * c) / (2 * Complex.I * (Real.sqrt (d_vec x.1) : ℂ))) •
      outerProd (matCol G x.1) u ∧
    Z = A_Pᴴ * E_P + E_Pᴴ * A_P + E_Pᴴ * E_P ∧
    M' = posDefSqrt M hM * (1 + D_0 + Z) * posDefSqrt M hM ∧ (∀ (hM' : M'.PosDef) (D1inv : Matrix {j // j ∈ B} {j // j ∈ B} ℂ),
      (1 + (D_0 + Z)) * D1inv = 1 → ∀ i : {r // r ∈ R'},
        rowScore X' P' β α hM' i = ((Y * D1inv * Yᴴ) i i).re) ∧
    traceNorm E_P ≤
      (Real.sqrt α * ‖c‖ * Real.sqrt C_G * Real.sqrt (rowScore X P β α hM x)) /
        (2 * d_vec x.1 * Real.sqrt t) ∧
    traceNorm Z ≤ 2 * traceNorm E_P + (traceNorm E_P) ^ 2 := by
  intro X P R' X' P' M M' U u U_R' v b Y D_0 A_P E_P Z; have hpkg := scattering_eq5_package H₀ hH₀ D_vec hD_nn A hD_supp E G hAG hGA
  have hF_op : OpNormLe (weightedGreenCol D_vec A G) (Real.sqrt C_G) := hpkg.2.2.2.2.2.2.1 C_G hGC
  have hX'_ent : ∀ (i : {r // r ∈ R'}) (j : {k // k ∈ B}), X' i j = X ⟨i.1, Finset.mem_of_mem_erase i.2⟩ j + c * v i * X x j := fun i j => by
    have hr : Real.sqrt t * Real.sqrt (D_vec i.1) = Real.sqrt t * Real.sqrt (d_vec i.1 / d_vec x.1) * Real.sqrt (D_vec x.1) := by
      rw [hD_eq i.1 (hRA (Finset.mem_of_mem_erase i.2)), hD_eq x.1 (hRA x.2), Real.sqrt_mul ht.le, Real.sqrt_mul ht.le, Real.sqrt_div (hd_nn i.1)]
      field_simp [Real.sqrt_ne_zero'.mpr hdx]
    have hrc : (Real.sqrt t : ℂ) * (Real.sqrt (D_vec i.1) : ℂ) =
        (Real.sqrt t : ℂ) * (Real.sqrt (d_vec i.1 / d_vec x.1) : ℂ) * (Real.sqrt (D_vec x.1) : ℂ) := by
      exact_mod_cast hr
    simp only [X', X, v, hG']
    linear_combination (2 * Complex.I * c * G i.1 x.1 * G x.1 j.1 * (Real.sqrt (D_vec j.1) : ℂ)) * hrc
  have hY_eq : Y = U_R' + c • outerProd v u := by
    ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, outerProd]
    change (X' * posDefInvSqrt M hM) i j = (X * posDefInvSqrt M hM) ⟨i.1, Finset.mem_of_mem_erase i.2⟩ j +
      c * (v i * (X * posDefInvSqrt M hM) x j)
    simp only [Matrix.mul_apply]
    have hpt : ∀ k : {k // k ∈ B}, X' i k * posDefInvSqrt M hM k j = X ⟨i.1, Finset.mem_of_mem_erase i.2⟩ k * posDefInvSqrt M hM k j +
        (c * v i) * (X x k * posDefInvSqrt M hM k j) := fun k => by rw [hX'_ent i k]; ring
    rw [Finset.sum_congr rfl fun k _ => hpt k, Finset.sum_add_distrib, ← Finset.mul_sum]; ring
  have hD0_eq : D_0 = (((‖c‖ ^ 2 * vecNormSq v - 1 : ℝ) : ℂ) • outerProd (vecConj u) u +
      c • outerProd b u + star c • outerProd (vecConj u) (vecConj b)) := by
    ext j k
    have hUU : (Uᴴ * U) j k = (U_R'ᴴ * U_R') j k + star (u j) * u k := by
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]; rw [sum_subtype_erase R x]
      have hUR : ∑ r : {i // i ∈ R'}, star (U ⟨r.1, Finset.mem_of_mem_erase r.2⟩ j) * U ⟨r.1, Finset.mem_of_mem_erase r.2⟩ k = (U_R'ᴴ * U_R') j k := rfl
      rw [hUR]; change star (u j) * u k + (U_R'ᴴ * U_R') j k = _; ring
    have hYY : (Yᴴ * Y) j k = (U_R'ᴴ * U_R') j k + c * b j * u k + star c * star (u j) * star (b k) +
        ((‖c‖ ^ 2 * vecNormSq v : ℝ) : ℂ) * star (u j) * u k := by
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, hY_eq, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, outerProd]
      have hpt : ∀ i : {r // r ∈ R'}, star (U_R' i j + c * (v i * u j)) * (U_R' i k + c * (v i * u k)) =
          star (U_R' i j) * U_R' i k + c * (star (U_R' i j) * v i) * u k +
          star c * star (u j) * star (star (U_R' i k) * v i) + (star c * c * star (u j) * u k) * (star (v i) * v i) :=
        fun i => by simp only [star_add, star_mul, star_star]; ring
      simp_rw [hpt, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
      have hUR : ∑ i : {r // r ∈ R'}, star (U_R' i j) * U_R' i k = (U_R'ᴴ * U_R') j k := rfl
      have hbj : ∑ i : {r // r ∈ R'}, star (U_R' i j) * v i = b j := rfl
      have hbk : ∑ i : {r // r ∈ R'}, star (star (U_R' i k) * v i) = star (b k) := by
        simp only [b, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, map_sum, Complex.star_def]
      have hcc : star c * c = ((‖c‖ ^ 2 : ℝ) : ℂ) := by rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      have hvv : ∑ i : {r // r ∈ R'}, star (v i) * v i = ((vecNormSq v : ℝ) : ℂ) := by
        simp only [vecNormSq, Complex.ofReal_sum]
        exact Finset.sum_congr rfl fun i _ => by rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      rw [hUR, hbj, hbk, hvv, hcc]; push_cast; ring
    simp only [D_0, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, outerProd, vecConj]; rw [hYY, hUU]; push_cast; ring
  have hEP_eq : E_P = (((Real.sqrt α : ℂ) * c) / (2 * Complex.I * (Real.sqrt (d_vec x.1) : ℂ))) •
      outerProd (matCol G x.1) u := by
    have hPdiff : P' - P = (c / (2 * Complex.I * (Real.sqrt (d_vec x.1) : ℂ))) • outerProd (matCol G x.1) (matRow X x) := by
      ext i j; simp only [P', P, weightedGreenCol, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, outerProd, matCol, matRow, X, hG']
      rw [hD_eq x.1 (hRA x.2), Real.sqrt_mul ht.le]; have h2i : (2 : ℂ) * Complex.I ≠ 0 := by norm_num [Complex.I_ne_zero]
      have hsdx : (Real.sqrt (d_vec x.1) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr hdx); push_cast; field_simp [h2i, hsdx]; ring
    ext i j
    simp only [E_P, hPdiff, Matrix.smul_mul, smul_smul, Matrix.smul_apply, smul_eq_mul, outerProd, matCol, u, matRow, U, scoreMat, Matrix.mul_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have hZ_eq : Z = A_Pᴴ * E_P + E_Pᴴ * A_P + E_Pᴴ * E_P := by
    have hMihH : (posDefInvSqrt M hM)ᴴ = posDefInvSqrt M hM := posDefInvSqrt_isHermitian M hM
    have hsum : A_P + E_P = (Real.sqrt α : ℂ) • (P' * posDefInvSqrt M hM) := by
      simp only [A_P, E_P, ← Matrix.add_mul, ← smul_add, add_sub_cancel, Matrix.smul_mul]
    have hP'sq : (A_P + E_P)ᴴ * (A_P + E_P) = (α : ℂ) • (posDefInvSqrt M hM * (P'ᴴ * P') * posDefInvSqrt M hM) := by
      rw [hsum, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, hMihH, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, Real.mul_self_sqrt hα]
      simp only [Matrix.mul_assoc]
    have hPsq : A_Pᴴ * A_P = (α : ℂ) • (posDefInvSqrt M hM * (Pᴴ * P) * posDefInvSqrt M hM) := by
      have hAP : A_P = (Real.sqrt α : ℂ) • (P * posDefInvSqrt M hM) := Matrix.smul_mul _ _ _
      rw [hAP, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, hMihH, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, Real.mul_self_sqrt hα]
      simp only [Matrix.mul_assoc]
    have hdiff : Z = (A_P + E_P)ᴴ * (A_P + E_P) - A_Pᴴ * A_P := by rw [hP'sq, hPsq, ← smul_sub]; simp only [Z, Matrix.mul_sub, Matrix.sub_mul]
    rw [hdiff, Matrix.conjTranspose_add, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add]; abel
  have hM'_eq : M' = posDefSqrt M hM * (1 + D_0 + Z) * posDefSqrt M hM := by
    have hMihH : (posDefInvSqrt M hM)ᴴ = posDefInvSqrt M hM := posDefInvSqrt_isHermitian M hM
    have hconj : posDefInvSqrt M hM * M' * posDefInvSqrt M hM = 1 + D_0 + Z := by
      have h2 : posDefInvSqrt M hM * (M' - M) * posDefInvSqrt M hM = D_0 + Z := by
        have hsub : M' - M = (X'ᴴ * X' - Xᴴ * X) + (α : ℂ) • (P'ᴴ * P' - Pᴴ * P) := by simp only [M', M, regMat, smul_sub]; abel
        rw [hsub, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
        have hXpart : posDefInvSqrt M hM * (X'ᴴ * X' - Xᴴ * X) * posDefInvSqrt M hM = D_0 := by
          have hY' : Yᴴ * Y = posDefInvSqrt M hM * (X'ᴴ * X') * posDefInvSqrt M hM := by simp only [Y, Matrix.conjTranspose_mul, hMihH, Matrix.mul_assoc]
          have hU' : Uᴴ * U = posDefInvSqrt M hM * (Xᴴ * X) * posDefInvSqrt M hM := by
            change (X * posDefInvSqrt M hM)ᴴ * (X * posDefInvSqrt M hM) = _; rw [Matrix.conjTranspose_mul, hMihH]; simp only [Matrix.mul_assoc]
          rw [show D_0 = Yᴴ * Y - Uᴴ * U from rfl, hY', hU']; simp only [Matrix.mul_sub, Matrix.sub_mul]
        rw [hXpart]
      calc posDefInvSqrt M hM * M' * posDefInvSqrt M hM = posDefInvSqrt M hM * M * posDefInvSqrt M hM + posDefInvSqrt M hM * (M' - M) * posDefInvSqrt M hM := by
            simp only [Matrix.mul_sub, Matrix.sub_mul]; abel
        _ = 1 + D_0 + Z := by rw [posDefInvSqrt_mul_M_mul_invSqrt M hM, h2, add_assoc]
    calc M' = (posDefSqrt M hM * posDefInvSqrt M hM) * M' * (posDefInvSqrt M hM * posDefSqrt M hM) := by
          rw [posDefSqrt_mul_invSqrt, posDefInvSqrt_mul_sqrt, Matrix.one_mul, Matrix.mul_one]
      _ = posDefSqrt M hM * (posDefInvSqrt M hM * M' * posDefInvSqrt M hM) * posDefSqrt M hM := by simp only [Matrix.mul_assoc]
      _ = posDefSqrt M hM * (1 + D_0 + Z) * posDefSqrt M hM := by rw [hconj]
  have hscore_eq : ∀ (hM' : M'.PosDef) (D1inv : Matrix {j // j ∈ B} {j // j ∈ B} ℂ),
      (1 + (D_0 + Z)) * D1inv = 1 → ∀ i : {r // r ∈ R'}, rowScore X' P' β α hM' i = ((Y * D1inv * Yᴴ) i i).re :=
    fun hM' D1inv hD1 i => by
      let Rinv := posDefInvSqrt M hM * D1inv * posDefInvSqrt M hM
      have hMR : M' * Rinv = 1 := by
        calc M' * Rinv = posDefSqrt M hM * (1 + (D_0 + Z)) * (posDefSqrt M hM * posDefInvSqrt M hM) * D1inv * posDefInvSqrt M hM := by
              rw [hM'_eq, add_assoc]; simp only [Rinv, Matrix.mul_assoc]
          _ = posDefSqrt M hM * ((1 + (D_0 + Z)) * D1inv) * posDefInvSqrt M hM := by rw [posDefSqrt_mul_invSqrt, Matrix.mul_one]; simp only [Matrix.mul_assoc]
          _ = 1 := by rw [hD1, Matrix.mul_one, posDefSqrt_mul_invSqrt]
      have hsq_inv : posDefInvSqrt M' hM' * posDefInvSqrt M' hM' = Rinv := by
        have hL := AndersonTools.Replay.matrix_mul_eq_one_comm M' _ (posDef_mul_invSqrt_sq M' hM')
        calc posDefInvSqrt M' hM' * posDefInvSqrt M' hM'
            = ((posDefInvSqrt M' hM' * posDefInvSqrt M' hM') * M') * Rinv := by rw [Matrix.mul_assoc, hMR, Matrix.mul_one]
          _ = Rinv := by rw [hL, Matrix.one_mul]
      have hrow : rowScore X' P' β α hM' i = ((X' * (posDefInvSqrt M' hM' * posDefInvSqrt M' hM') * X'ᴴ) i i).re := by
        have h1 : (scoreMat X' P' β α hM' * (scoreMat X' P' β α hM')ᴴ) i i = (X' * (posDefInvSqrt M' hM' * posDefInvSqrt M' hM') * X'ᴴ) i i := by
          have hH : (posDefInvSqrt M' hM')ᴴ = posDefInvSqrt M' hM' := posDefInvSqrt_isHermitian M' hM'
          change (X' * posDefInvSqrt M' hM' * (X' * posDefInvSqrt M' hM')ᴴ) i i = _; rw [Matrix.conjTranspose_mul, hH]; simp only [Matrix.mul_assoc]
        rw [← h1]; simp only [rowScore, vecNormSq, matRow, Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.re_sum]
        exact Finset.sum_congr rfl fun j _ => by rw [Complex.sq_norm, Complex.normSq_apply, Complex.mul_re, Complex.star_def]; simp
      rw [hrow, hsq_inv]
      have hY_eq' : X' * Rinv * X'ᴴ = Y * D1inv * Yᴴ := by
        have hH : (posDefInvSqrt M hM)ᴴ = posDefInvSqrt M hM := posDefInvSqrt_isHermitian M hM
        change X' * (posDefInvSqrt M hM * D1inv * posDefInvSqrt M hM) * X'ᴴ = (X' * posDefInvSqrt M hM) * D1inv * (X' * posDefInvSqrt M hM)ᴴ
        rw [Matrix.conjTranspose_mul, hH]; simp only [Matrix.mul_assoc]
      rw [hY_eq']
  have hGx_le : vecNorm (matCol G x.1) ≤ Real.sqrt C_G / Real.sqrt (t * d_vec x.1) := by
    have hFx := vecNorm_matCol_le_of_opNormLe hF_op ⟨x.1, hRA x.2⟩
    have hcol : matCol (weightedGreenCol D_vec A G) ⟨x.1, hRA x.2⟩ = (Real.sqrt (t * d_vec x.1) : ℂ) • matCol G x.1 := by
      funext ω; simp only [matCol, weightedGreenCol, Pi.smul_apply, smul_eq_mul, hD_eq x.1 (hRA x.2)]; ring
    rw [hcol, vecNorm_smul, Complex.norm_of_nonneg (Real.sqrt_nonneg _)] at hFx; exact (le_div_iff₀ (Real.sqrt_pos.mpr (mul_pos ht hdx))).mpr (by linarith)
  have hEP_tr : traceNorm E_P ≤ (Real.sqrt α * ‖c‖ * Real.sqrt C_G * Real.sqrt (rowScore X P β α hM x)) / (2 * d_vec x.1 * Real.sqrt t) := by
    rw [hEP_eq]
    have h1 := (traceNorm_smul_le (((Real.sqrt α : ℂ) * c) / (2 * Complex.I * (Real.sqrt (d_vec x.1) : ℂ)))
      (outerProd (matCol G x.1) u)).trans
      (mul_le_mul_of_nonneg_left (traceNorm_outerProd_le (matCol G x.1) u) (norm_nonneg _))
    have hnorm : ‖((Real.sqrt α : ℂ) * c) / (2 * Complex.I * (Real.sqrt (d_vec x.1) : ℂ))‖ = (Real.sqrt α * ‖c‖) / (2 * Real.sqrt (d_vec x.1)) := by
      rw [norm_div, norm_mul, norm_mul, norm_mul, Complex.norm_of_nonneg (Real.sqrt_nonneg α), Complex.norm_of_nonneg (Real.sqrt_nonneg (d_vec x.1)), Complex.norm_I]; norm_num
    rw [hnorm] at h1; change _ ≤ _ at h1
    calc traceNorm _ ≤ (Real.sqrt α * ‖c‖) / (2 * Real.sqrt (d_vec x.1)) * (Real.sqrt C_G / Real.sqrt (t * d_vec x.1) * Real.sqrt (rowScore X P β α hM x)) :=
          h1.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hGx_le (Real.sqrt_nonneg _)) (by positivity))
      _ = (Real.sqrt α * ‖c‖ * Real.sqrt C_G * Real.sqrt (rowScore X P β α hM x)) / (2 * d_vec x.1 * Real.sqrt t) := by
          rw [Real.sqrt_mul ht.le]; have hne1 := Real.sqrt_ne_zero'.mpr hdx; have hne2 := Real.sqrt_ne_zero'.mpr ht
          field_simp [hne1, hne2]; rw [Real.sq_sqrt hdx.le]; ring
  have hZ_tr : traceNorm Z ≤ 2 * traceNorm E_P + (traceNorm E_P) ^ 2 := by
    have hAP_op : OpNormLe A_P 1 := by
      have h := (scoreMat_contraction_bounds X P hβ hα hM).2.2.2.1
      simpa only [A_P, Matrix.smul_mul] using h
    rw [hZ_eq]; have h1 := traceNorm_add_le (A_Pᴴ * E_P + E_Pᴴ * A_P) (E_Pᴴ * E_P); have h2 := traceNorm_add_le (A_Pᴴ * E_P) (E_Pᴴ * A_P)
    have h3 : traceNorm (A_Pᴴ * E_P) ≤ 1 * traceNorm E_P := traceNorm_mul_left_le (opNormLe_conjTranspose hAP_op)
    have h4 : traceNorm (E_Pᴴ * A_P) ≤ traceNorm E_P * 1 := by
      have h := traceNorm_mul_right_le (A := E_Pᴴ) hAP_op; rwa [traceNorm_conjTranspose] at h
    have h5 := traceNorm_conjTranspose_mul_self_le_sq E_P; linarith
  exact ⟨hY_eq, hD0_eq, hEP_eq, hZ_eq, hM'_eq, hscore_eq, hEP_tr, hZ_tr⟩

end FullColumnAndRankOneScoreUpdate

/-! ## Section 6: Conditional Score Moments, `Z`-Comparison & Lyapunov Drift -/

section ConditionalScoresAndPotentialDrift

variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
/-- **Ward Norm Identity for the Off-Diagonal Query Vector `v`:** `‖v‖₂² = Im(G_{xx}) / d_x - t
|G_{xx}|² - (t / d_x) ∑_{j ∈ B} d_j |G_{jx}|² ≤ Im(G_{xx}) / d_x`, together with `Im(r / A_coupled a t r) = (1 + t |r|²) Im(r) /
|A_coupled a t r|²`. -/
theorem v_normSq_ward_and_coupled_identities (H₀ : Matrix Ω Ω ℝ) (hH₀ : H₀ᵀ = H₀)
    (D_vec d_vec : Ω → ℝ) (hd_nn : ∀ i, 0 ≤ d_vec i) (A B R : Finset Ω) (hAB : A = B ∪ R) (hdisj : Disjoint B R)
    (hD_supp : ∀ i ∉ A, D_vec i = 0) {t : ℝ} (ht : 0 < t) (hD_eq : ∀ i ∈ A, D_vec i = t * d_vec i) (E : ℝ) (G : Matrix Ω Ω ℂ)
    (hAG : shiftedDissipativeOp H₀ D_vec E * G = 1) (hGA : G * shiftedDissipativeOp H₀ D_vec E = 1) (x : {i // i ∈ R}) (hdx : 0 < d_vec x.1) :
    let R' := R.erase x.1
    let v : {i // i ∈ R'} → ℂ := fun i =>
      (Real.sqrt t : ℂ) * G i.1 x.1 * (Real.sqrt (d_vec i.1 / d_vec x.1) : ℂ)
    vecNormSq v = (G x.1 x.1).im / d_vec x.1 - t * ‖G x.1 x.1‖ ^ 2 -
      (t / d_vec x.1) * ∑ j : {k // k ∈ B}, d_vec j.1 * ‖G j.1 x.1‖ ^ 2 ∧
    vecNormSq v ≤ (G x.1 x.1).im / d_vec x.1 ∧ (∀ (a : ℝ) (r : ℂ), (r / AndersonTools.Replay.A_coupled a t r).im =
      (1 + t * ‖r‖ ^ 2) * r.im / ‖AndersonTools.Replay.A_coupled a t r‖ ^ 2) := by
  intro R' v
  have hH₀H : (H₀.map Complex.ofReal).IsHermitian := by
    ext i j; simp only [Matrix.conjTranspose_apply, Matrix.map_apply, Complex.star_def, Complex.conj_ofReal]
    exact congrArg Complex.ofReal (congrFun (congrFun hH₀ i) j)
  have him := (im_diag_eq_sum_dissipative hH₀H E hAG hGA x.1).1
  have hsumA : (G x.1 x.1).im = ∑ a : {i // i ∈ A}, D_vec a.1 * ‖G a.1 x.1‖ ^ 2 := by
    rw [him, ← Finset.sum_subset (Finset.subset_univ A) (fun i _ hi => by simp [hD_supp i hi]), ← Finset.sum_coe_sort A]
    exact Finset.sum_congr rfl fun _ _ => by simp
  rw [sum_subtype_union_disjoint A B R hAB hdisj, sum_subtype_erase R x] at hsumA; have hBA : B ⊆ A := hAB ▸ Finset.subset_union_left
  have hRA : R ⊆ A := hAB ▸ Finset.subset_union_right
  have hv_eq : vecNormSq v * d_vec x.1 = ∑ r : {i // i ∈ R'}, D_vec r.1 * ‖G r.1 x.1‖ ^ 2 := by
    unfold vecNormSq; rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun r _ => ?_
    rw [hD_eq r.1 (hRA (Finset.mem_of_mem_erase r.2))]
    simp only [v, norm_mul, mul_pow, Complex.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt ht.le, Real.sq_sqrt (div_nonneg (hd_nn r.1) hdx.le)]
    field_simp [hdx.ne']
  have hB_eq : ∑ j : {k // k ∈ B}, D_vec j.1 * ‖G j.1 x.1‖ ^ 2 = t * ∑ j : {k // k ∈ B}, d_vec j.1 * ‖G j.1 x.1‖ ^ 2 := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by rw [hD_eq j.1 (hBA j.2)]; ring
  rw [hB_eq, hD_eq x.1 (hRA x.2), ← hv_eq] at hsumA
  have h1 : vecNormSq v = (G x.1 x.1).im / d_vec x.1 - t * ‖G x.1 x.1‖ ^ 2 - (t / d_vec x.1) * ∑ j : {k // k ∈ B}, d_vec j.1 * ‖G j.1 x.1‖ ^ 2 := by
    field_simp [hdx.ne']; linarith
  have h2 : vecNormSq v ≤ (G x.1 x.1).im / d_vec x.1 := by
    have hBnn : 0 ≤ ∑ j : {k // k ∈ B}, d_vec j.1 * ‖G j.1 x.1‖ ^ 2 := Finset.sum_nonneg fun j _ => mul_nonneg (hd_nn j.1) (sq_nonneg _)
    linarith [mul_nonneg ht.le (sq_nonneg ‖G x.1 x.1‖), mul_nonneg (div_nonneg ht.le hdx.le) hBnn]
  exact ⟨h1, h2, fun a r => AndersonTools.Replay.im_div_A_coupled a t r⟩
omit [Fintype Ω] [DecidableEq Ω] in
/-- Finite-law conditional expectation of a real random variable. -/
def finExp {ω : Type*} (S : Finset ω) (w : ω → ℝ) (f : ω → ℝ) : ℝ := ∑ a ∈ S, w a * f a
omit [Fintype Ω] [DecidableEq Ω] in
/-- Finite-law conditional expectation of a complex random variable. -/
def finExpC {ω : Type*} (S : Finset ω) (w : ω → ℝ) (f : ω → ℂ) : ℂ := ∑ a ∈ S, (w a : ℂ) * f a
omit [Fintype Ω] [DecidableEq Ω] in
/-- Finite-law conditional expectation of a matrix-valued random variable. -/
def finExpMat {ω m n : Type*} (S : Finset ω) (w : ω → ℝ) (F : ω → Matrix m n ℂ) : Matrix m n ℂ := ∑ a ∈ S, (w a : ℂ) • F a
omit [Fintype Ω] [DecidableEq Ω] in
private lemma traceNorm_zero_eq {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n] : traceNorm (0 : Matrix m n ℂ) = 0 :=
  le_antisymm (by simpa using traceNorm_smul_le (0 : ℂ) (0 : Matrix m n ℂ)) (traceNorm_nonneg _)
omit [Fintype Ω] [DecidableEq Ω] in
lemma traceNorm_finExpMat_le {ω m n : Type*} [DecidableEq ω] [Fintype m] [Fintype n] [DecidableEq n]
    (S : Finset ω) (w : ω → ℝ) (hw : ∀ a ∈ S, 0 ≤ w a) (F : ω → Matrix m n ℂ) :
    traceNorm (finExpMat S w F) ≤ finExp S w (fun a => traceNorm (F a)) := by
  induction S using Finset.induction_on with
  | empty => simp [finExpMat, finExp, traceNorm_zero_eq]
  | insert a s ha ih =>
    have hwa := hw a (Finset.mem_insert_self a s); simp only [finExpMat, finExp, Finset.sum_insert ha]
    calc traceNorm ((w a : ℂ) • F a + ∑ x ∈ s, (w x : ℂ) • F x) ≤ traceNorm ((w a : ℂ) • F a) + traceNorm (∑ x ∈ s, (w x : ℂ) • F x) := traceNorm_add_le _ _
      _ ≤ ‖(w a : ℂ)‖ * traceNorm (F a) + finExp s w (fun x => traceNorm (F x)) :=
          add_le_add (traceNorm_smul_le _ _) (ih fun x hx => hw x (Finset.mem_insert_of_mem hx))
      _ = w a * traceNorm (F a) + ∑ x ∈ s, w x * traceNorm (F x) := by rw [Complex.norm_of_nonneg hwa]; rfl
omit [Fintype Ω] [DecidableEq Ω] in
lemma trace_finExpMat {ω n : Type*} [Fintype n] (S : Finset ω) (w : ω → ℝ) (F : ω → Matrix n n ℂ) :
    Matrix.trace (finExpMat S w F) = finExpC S w (fun a => Matrix.trace (F a)) := by
  unfold finExpMat finExpC; rw [Matrix.trace_sum]; exact Finset.sum_congr rfl fun a _ => by simp
omit [Fintype Ω] [DecidableEq Ω] in
/-- Rank-3 update matrix `D_0(c) = (|c|² ‖v‖² - 1)(ū ⊗ u) + c (b ⊗ u) + c̄ (ū ⊗ b̄)`. -/
def rankOneD0 {B : Type*} (u b : B → ℂ) (v_sq : ℝ) (c : ℂ) : Matrix B B ℂ :=
  (((‖c‖ ^ 2 * v_sq - 1 : ℝ) : ℂ) • outerProd (vecConj u) u +
    c • outerProd b u + star c • outerProd (vecConj u) (vecConj b))
omit [Fintype Ω] [DecidableEq Ω] in
/-- **Conditional `D_0` Trace-Norm Bounds:** pathwise `‖D_0‖₁`, conditional mean `‖E[D_0]‖₁`, and
conditional second moment `E[‖D_0‖₁²]`. -/
theorem D0_traceNorm_bounds {ω B : Type*} [Fintype B] [DecidableEq B]
    (u b : B → ℂ) (v_sq : ℝ) (S : Finset ω) (w : ω → ℝ) (c : ω → ℂ) (hw_nn : ∀ a ∈ S, 0 ≤ w a) (hw_sum : ∑ a ∈ S, w a = 1) :
    (∀ c₀ : ℂ, traceNorm (rankOneD0 u b v_sq c₀) ≤
      |‖c₀‖ ^ 2 * v_sq - 1| * vecNormSq u + 2 * ‖c₀‖ * vecNorm b * vecNorm u) ∧
    traceNorm (finExpMat S w (fun a => rankOneD0 u b v_sq (c a))) ≤
      |finExp S w (fun a => ‖c a‖ ^ 2) * v_sq - 1| * vecNormSq u +
        2 * ‖finExpC S w c‖ * vecNorm b * vecNorm u ∧
    finExp S w (fun a => (traceNorm (rankOneD0 u b v_sq (c a))) ^ 2) ≤
      2 * (vecNormSq u) ^ 2 * finExp S w (fun a => (‖c a‖ ^ 2 * v_sq - 1) ^ 2) +
        8 * (vecNorm b) ^ 2 * vecNormSq u * finExp S w (fun a => ‖c a‖ ^ 2) := by
  have htr_gen : ∀ (α₀ : ℝ) (γ : ℂ), traceNorm ((α₀ : ℂ) • outerProd (vecConj u) u + γ • outerProd b u +
        star γ • outerProd (vecConj u) (vecConj b)) ≤
      |α₀| * vecNormSq u + 2 * ‖γ‖ * vecNorm b * vecNorm u := fun α₀ γ => by
    have h1 := traceNorm_add_le ((α₀ : ℂ) • outerProd (vecConj u) u + γ • outerProd b u) (star γ • outerProd (vecConj u) (vecConj b))
    have h2 := traceNorm_add_le ((α₀ : ℂ) • outerProd (vecConj u) u) (γ • outerProd b u)
    have ht1 : traceNorm ((α₀ : ℂ) • outerProd (vecConj u) u) ≤ |α₀| * vecNormSq u := by
      calc traceNorm ((α₀ : ℂ) • outerProd (vecConj u) u) ≤ ‖(α₀ : ℂ)‖ * traceNorm (outerProd (vecConj u) u) := traceNorm_smul_le _ _
        _ ≤ |α₀| * (vecNorm (vecConj u) * vecNorm u) := by rw [Complex.norm_real]; exact mul_le_mul_of_nonneg_left (traceNorm_outerProd_le _ _) (abs_nonneg _)
        _ = |α₀| * vecNormSq u := by rw [vecNorm_vecConj, ← sq, vecNorm_sq]
    have ht2 : traceNorm (γ • outerProd b u) ≤ ‖γ‖ * vecNorm b * vecNorm u := by
      calc traceNorm (γ • outerProd b u) ≤ ‖γ‖ * (vecNorm b * vecNorm u) :=
            (traceNorm_smul_le _ _).trans (mul_le_mul_of_nonneg_left (traceNorm_outerProd_le _ _) (norm_nonneg _))
        _ = ‖γ‖ * vecNorm b * vecNorm u := by ring
    have ht3 : traceNorm (star γ • outerProd (vecConj u) (vecConj b)) ≤ ‖γ‖ * vecNorm b * vecNorm u := by
      calc traceNorm (star γ • outerProd (vecConj u) (vecConj b)) ≤ ‖γ‖ * (vecNorm (vecConj u) * vecNorm (vecConj b)) := by
            simpa [norm_star] using (traceNorm_smul_le (star γ) _).trans
              (mul_le_mul_of_nonneg_left (traceNorm_outerProd_le _ _) (norm_nonneg _))
        _ = ‖γ‖ * vecNorm b * vecNorm u := by rw [vecNorm_vecConj, vecNorm_vecConj]; ring
    linarith
  have hpath : ∀ c₀ : ℂ, traceNorm (rankOneD0 u b v_sq c₀) ≤
      |‖c₀‖ ^ 2 * v_sq - 1| * vecNormSq u + 2 * ‖c₀‖ * vecNorm b * vecNorm u := fun c₀ => htr_gen _ c₀
  have hmean : traceNorm (finExpMat S w (fun a => rankOneD0 u b v_sq (c a))) ≤
      |finExp S w (fun a => ‖c a‖ ^ 2) * v_sq - 1| * vecNormSq u +
        2 * ‖finExpC S w c‖ * vecNorm b * vecNorm u := by
    have hmat_eq : finExpMat S w (fun a => rankOneD0 u b v_sq (c a)) =
        (((finExp S w (fun a => ‖c a‖ ^ 2) * v_sq - 1 : ℝ) : ℂ) • outerProd (vecConj u) u +
          finExpC S w c • outerProd b u + star (finExpC S w c) • outerProd (vecConj u) (vecConj b)) := by
      ext j k; have hw1 : ∑ a ∈ S, (w a : ℂ) = 1 := by exact_mod_cast hw_sum
      have hcoef1 : ∑ a ∈ S, (w a : ℂ) * ((‖c a‖ ^ 2 * v_sq - 1 : ℝ) : ℂ) = ((finExp S w (fun a => ‖c a‖ ^ 2) * v_sq - 1 : ℝ) : ℂ) := by
        have hr : ∑ a ∈ S, w a * (‖c a‖ ^ 2 * v_sq - 1) = finExp S w (fun a => ‖c a‖ ^ 2) * v_sq - 1 := by
          unfold finExp; simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib, hw_sum, ← mul_assoc, ← Finset.sum_mul]
        exact_mod_cast hr
      have hcoef3 : ∑ a ∈ S, (w a : ℂ) * star (c a) = star (finExpC S w c) := by simp only [finExpC, Complex.star_def, map_sum, map_mul, Complex.conj_ofReal]
      simp only [finExpMat, rankOneD0, Matrix.sum_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      have hpt : ∀ a ∈ S, (w a : ℂ) * (((‖c a‖ ^ 2 * v_sq - 1 : ℝ) : ℂ) * outerProd (vecConj u) u j k +
          c a * outerProd b u j k + star (c a) * outerProd (vecConj u) (vecConj b) j k) =
          ((w a : ℂ) * ((‖c a‖ ^ 2 * v_sq - 1 : ℝ) : ℂ)) * outerProd (vecConj u) u j k +
          ((w a : ℂ) * c a) * outerProd b u j k + ((w a : ℂ) * star (c a)) * outerProd (vecConj u) (vecConj b) j k :=
        fun _ _ => by ring
      rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul, ← Finset.sum_mul, hcoef1, hcoef3]; rfl
    rw [hmat_eq]; exact htr_gen _ _
  have hsq : finExp S w (fun a => (traceNorm (rankOneD0 u b v_sq (c a))) ^ 2) ≤
      2 * (vecNormSq u) ^ 2 * finExp S w (fun a => (‖c a‖ ^ 2 * v_sq - 1) ^ 2) +
        8 * (vecNorm b) ^ 2 * vecNormSq u * finExp S w (fun a => ‖c a‖ ^ 2) := by
    unfold finExp; rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun a ha => ?_
    have hnn : -(|‖c a‖ ^ 2 * v_sq - 1| * vecNormSq u + 2 * ‖c a‖ * vecNorm b * vecNorm u) ≤ traceNorm (rankOneD0 u b v_sq (c a)) := by
      have h1 := mul_nonneg (abs_nonneg (‖c a‖ ^ 2 * v_sq - 1)) (vecNormSq_nonneg u)
      have h2 := mul_nonneg (mul_nonneg (norm_nonneg (c a)) (vecNorm_nonneg b)) (vecNorm_nonneg u)
      linarith [traceNorm_nonneg (rankOneD0 u b v_sq (c a)), h1, h2]
    have hsq1 := sq_le_sq' hnn (hpath (c a))
    have hsq2 : (|‖c a‖ ^ 2 * v_sq - 1| * vecNormSq u + 2 * ‖c a‖ * vecNorm b * vecNorm u) ^ 2 ≤
        2 * (vecNormSq u) ^ 2 * (‖c a‖ ^ 2 * v_sq - 1) ^ 2 + 8 * (vecNorm b) ^ 2 * vecNormSq u * ‖c a‖ ^ 2 := by
      have ha2 : (|‖c a‖ ^ 2 * v_sq - 1| * vecNormSq u) ^ 2 = (vecNormSq u) ^ 2 * (‖c a‖ ^ 2 * v_sq - 1) ^ 2 := by rw [mul_pow, sq_abs]; ring
      have hb2 : (2 * ‖c a‖ * vecNorm b * vecNorm u) ^ 2 = 4 * (vecNorm b) ^ 2 * vecNormSq u * ‖c a‖ ^ 2 := by
        rw [mul_pow, mul_pow, mul_pow, vecNorm_sq, vecNorm_sq]; ring
      nlinarith [sq_nonneg (|‖c a‖ ^ 2 * v_sq - 1| * vecNormSq u - 2 * ‖c a‖ * vecNorm b * vecNorm u), ha2, hb2]
    have hmul := mul_le_mul_of_nonneg_left (hsq1.trans hsq2) (hw_nn a ha); linarith
  exact ⟨hpath, hmean, hsq⟩
omit [Fintype Ω] [DecidableEq Ω] in
private lemma mat_quad_diag_eq {R' B : Type*} [Fintype B] (Y : Matrix R' B ℂ) (A : Matrix B B ℂ) (i : R') :
    (Y * A * Yᴴ) i i = cInner (vecConj (matRow Y i)) (A *ᵥ vecConj (matRow Y i)) := by
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, cInner, vecConj, matRow, Matrix.mulVec, dotProduct, star_star, Finset.mul_sum, Finset.sum_mul]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
omit [Fintype Ω] [DecidableEq Ω] in
/-- **Regularizer `Z`-Perturbation Score Comparison:** `|m'_i - m̂'_i| ≤ 4 ‖Y_{i:}‖₂² ‖Z‖₁` and `∑_i
|m'_i - m̂'_i| ≤ 4 C_Y² ‖Z‖₁`. -/
theorem score_Z_perturbation_bounds {R' B : Type*} [Fintype R'] [Fintype B] [DecidableEq R'] [DecidableEq B]
    (Y : Matrix R' B ℂ) (D₀ Z D₀inv D₁inv : Matrix B B ℂ) {C_Y : ℝ} (hY : OpNormLe Y C_Y)
    (h0 : (1 + D₀) * D₀inv = 1) (h1 : (1 + (D₀ + Z)) * D₁inv = 1) (h0_op : OpNormLe D₀inv 2) (h1_op : OpNormLe D₁inv 2) :
    (∀ i : R', |((Y * D₁inv * Yᴴ) i i).re - ((Y * D₀inv * Yᴴ) i i).re| ≤
      4 * vecNormSq (matRow Y i) * traceNorm Z) ∧
    (∑ i : R', |((Y * D₁inv * Yᴴ) i i).re - ((Y * D₀inv * Yᴴ) i i).re| ≤
      4 * C_Y ^ 2 * traceNorm Z) := by
  have h1L := AndersonTools.Replay.matrix_mul_eq_one_comm _ _ h1
  have hdiff : D₁inv - D₀inv = -(D₁inv * Z * D₀inv) := by
    have h := inv_sub_inv_eq (1 + D₀) (1 + (D₀ + Z)) D₀inv D₁inv h0 h1L; rwa [show (1 + (D₀ + Z)) - (1 + D₀) = Z by abel] at h
  have hYdiff : Y * D₁inv * Yᴴ - Y * D₀inv * Yᴴ = -(Y * (D₁inv * Z * D₀inv) * Yᴴ) := by
    calc Y * D₁inv * Yᴴ - Y * D₀inv * Yᴴ = Y * (D₁inv - D₀inv) * Yᴴ := by simp only [Matrix.mul_sub, Matrix.sub_mul]
      _ = -(Y * (D₁inv * Z * D₀inv) * Yᴴ) := by rw [hdiff, Matrix.mul_neg, Matrix.neg_mul]
  have hZ_op : OpNormLe (D₁inv * Z * D₀inv) (4 * traceNorm Z) := by convert opNormLe_mul (opNormLe_mul h1_op (opNormLe_traceNorm Z)) h0_op using 1; ring
  have hrow : ∀ i : R', |((Y * D₁inv * Yᴴ) i i).re - ((Y * D₀inv * Yᴴ) i i).re| ≤ 4 * vecNormSq (matRow Y i) * traceNorm Z := fun i => by
    have heq : ((Y * D₁inv * Yᴴ) i i).re - ((Y * D₀inv * Yᴴ) i i).re = -((Y * (D₁inv * Z * D₀inv) * Yᴴ) i i).re := by
      simpa [Matrix.sub_apply, Matrix.neg_apply] using congrArg Complex.re (congrFun (congrFun hYdiff i) i)
    rw [heq, abs_neg]
    calc |((Y * (D₁inv * Z * D₀inv) * Yᴴ) i i).re| ≤ ‖(Y * (D₁inv * Z * D₀inv) * Yᴴ) i i‖ := Complex.abs_re_le_norm _
      _ ≤ (4 * traceNorm Z) * vecNorm (vecConj (matRow Y i)) * vecNorm (vecConj (matRow Y i)) := by rw [mat_quad_diag_eq]; exact norm_cInner_mulVec_le hZ_op _ _
      _ = 4 * vecNormSq (matRow Y i) * traceNorm Z := by rw [vecNorm_vecConj, mul_assoc, ← sq, vecNorm_sq]; ring
  have hsum : ∑ i : R', |((Y * D₁inv * Yᴴ) i i).re - ((Y * D₀inv * Yᴴ) i i).re| ≤ 4 * C_Y ^ 2 * traceNorm Z := by
    have htr : traceNorm (Y * (D₁inv * Z * D₀inv) * Yᴴ) ≤ 4 * C_Y ^ 2 * traceNorm Z := by
      calc traceNorm (Y * (D₁inv * Z * D₀inv) * Yᴴ) ≤ traceNorm (Y * (D₁inv * Z * D₀inv)) * C_Y := traceNorm_mul_right_le (opNormLe_conjTranspose hY)
        _ ≤ (C_Y * traceNorm (D₁inv * Z * D₀inv)) * C_Y := mul_le_mul_of_nonneg_right (traceNorm_mul_left_le hY) hY.1
        _ ≤ (C_Y * (traceNorm (D₁inv * Z) * 2)) * C_Y :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (traceNorm_mul_right_le h0_op) hY.1) hY.1
        _ ≤ (C_Y * ((2 * traceNorm Z) * 2)) * C_Y :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (traceNorm_mul_left_le h1_op) (by norm_num)) hY.1) hY.1
        _ = 4 * C_Y ^ 2 * traceNorm Z := by ring
    calc ∑ i : R', |((Y * D₁inv * Yᴴ) i i).re - ((Y * D₀inv * Yᴴ) i i).re| ≤ ∑ i : R', ‖(Y * (D₁inv * Z * D₀inv) * Yᴴ) i i‖ := Finset.sum_le_sum fun i _ => by
          have heq : ((Y * D₁inv * Yᴴ) i i).re - ((Y * D₀inv * Yᴴ) i i).re = -((Y * (D₁inv * Z * D₀inv) * Yᴴ) i i).re := by
            simpa [Matrix.sub_apply, Matrix.neg_apply] using congrArg Complex.re (congrFun (congrFun hYdiff i) i)
          rw [heq, abs_neg]; exact Complex.abs_re_le_norm _
      _ ≤ traceNorm (Y * (D₁inv * Z * D₀inv) * Yᴴ) := sum_abs_diag_le_traceNorm _
      _ ≤ 4 * C_Y ^ 2 * traceNorm Z := htr
  exact ⟨hrow, hsum⟩
omit [Fintype Ω] [DecidableEq Ω] in
private lemma vecNormSq_add_eq {n : Type*} [Fintype n] (u v : n → ℂ) : vecNormSq (u + v) = vecNormSq u + 2 * (cInner u v).re + vecNormSq v := by
  have h1 : cInner (u + v) (u + v) = cInner u u + cInner u v + cInner v u + cInner v v := by
    rw [cInner_add_right, ← cInner_conj_symm u (u + v), ← cInner_conj_symm v (u + v), cInner_add_right, cInner_add_right, star_add, star_add, cInner_conj_symm, cInner_conj_symm, cInner_conj_symm, cInner_conj_symm]; ring
  have hre := congrArg Complex.re h1; have hsym : (cInner v u).re = (cInner u v).re := by rw [← cInner_conj_symm u v, Complex.star_def, Complex.conj_re]
  simp only [cInner_self_re, Complex.add_re, hsym] at hre; linarith
omit [Fintype Ω] [DecidableEq Ω] in
/-- **Single-Row Score Increment Decomposition & Resolvent Expansion:** `m̂'_i - m_i = q_i + f_i` with
`q_i = 2 Re(c v_i ⟨u_i, u⟩) + |c|² |v_i|² m` and `f_i = -((Y D₀ Yᴴ)_{ii}).re + ((Y D₀ D₀inv D₀ Yᴴ)_{ii}).re`, plus second-order and
square bounds. -/
theorem single_row_score_hat_decomposition {R' B : Type*} [Fintype R'] [Fintype B] [DecidableEq B] (U_R' : Matrix R' B ℂ) (v : R' → ℂ) (u : B → ℂ) (c : ℂ)
    (D₀ D₀inv : Matrix B B ℂ) (hD0 : (1 + D₀) * D₀inv = 1) (hD0_op : OpNormLe D₀inv 2) (i : R') :
    let Y := U_R' + c • outerProd v u; let q_i := vecNormSq (matRow Y i) - vecNormSq (matRow U_R' i)
    let f_i := ((Y * D₀inv * Yᴴ) i i).re - vecNormSq (matRow Y i); ((Y * D₀inv * Yᴴ) i i).re - vecNormSq (matRow U_R' i) = q_i + f_i ∧
    q_i = 2 * (c * v i * cInner (matRow U_R' i) u).re + ‖c‖ ^ 2 * ‖v i‖ ^ 2 * vecNormSq u ∧
    f_i = -((Y * D₀ * Yᴴ) i i).re + ((Y * (D₀ * D₀ * D₀inv) * Yᴴ) i i).re ∧
    |f_i| ≤ 2 * vecNormSq (matRow Y i) * traceNorm D₀ ∧
    |((Y * (D₀ * D₀ * D₀inv) * Yᴴ) i i).re| ≤ 2 * vecNormSq (matRow Y i) * (traceNorm D₀) ^ 2 ∧
    q_i ^ 2 ≤ 8 * ‖c‖ ^ 2 * ‖v i‖ ^ 2 * vecNormSq (matRow U_R' i) * vecNormSq u +
      2 * ‖c‖ ^ 4 * ‖v i‖ ^ 4 * (vecNormSq u) ^ 2 := by
  intro Y q_i f_i
  have h1 : ((Y * D₀inv * Yᴴ) i i).re - vecNormSq (matRow U_R' i) = q_i + f_i := by dsimp only [q_i, f_i]; ring
  have hq : q_i = 2 * (c * v i * cInner (matRow U_R' i) u).re + ‖c‖ ^ 2 * ‖v i‖ ^ 2 * vecNormSq u := by
    have hrowY : matRow Y i = matRow U_R' i + (c * v i) • u := by funext j; simp [Y, matRow, outerProd, mul_assoc]
    dsimp only [q_i]; rw [hrowY, vecNormSq_add_eq, cInner_smul_right, vecNormSq_smul, norm_mul, mul_pow]; linarith
  have hYY : ((Y * (1 : Matrix B B ℂ) * Yᴴ) i i).re = vecNormSq (matRow Y i) := by
    rw [Matrix.mul_one]; simp only [vecNormSq, matRow, Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.re_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [Complex.sq_norm, Complex.normSq_apply, Complex.mul_re, Complex.star_def]; simp
  have hD0L : D₀inv * (1 + D₀) = 1 := AndersonTools.Replay.matrix_mul_eq_one_comm _ _ hD0; have hids := inv_one_add_identities D₀ D₀inv hD0 hD0L
  have hf_eq : f_i = -((Y * D₀ * Yᴴ) i i).re + ((Y * (D₀ * D₀ * D₀inv) * Yᴴ) i i).re := by
    dsimp only [f_i]; rw [← hYY]; have hsub : D₀inv - 1 = -D₀ + D₀ * D₀ * D₀inv := hids.2.2.1
    have hm : Y * D₀inv * Yᴴ - Y * (1 : Matrix B B ℂ) * Yᴴ = -(Y * D₀ * Yᴴ) + Y * (D₀ * D₀ * D₀inv) * Yᴴ := by
      calc Y * D₀inv * Yᴴ - Y * (1 : Matrix B B ℂ) * Yᴴ = Y * (D₀inv - 1) * Yᴴ := by simp only [Matrix.mul_sub, Matrix.sub_mul]
        _ = -(Y * D₀ * Yᴴ) + Y * (D₀ * D₀ * D₀inv) * Yᴴ := by rw [hsub]; simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_neg, Matrix.neg_mul]
    simpa [Matrix.sub_apply, Matrix.add_apply, Matrix.neg_apply] using congrArg Complex.re (congrFun (congrFun hm i) i)
  have hquad_le : ∀ (A : Matrix B B ℂ) {C : ℝ}, OpNormLe A C → |((Y * A * Yᴴ) i i).re| ≤ C * vecNormSq (matRow Y i) :=
    fun A {C} hA => by
      calc |((Y * A * Yᴴ) i i).re| ≤ ‖(Y * A * Yᴴ) i i‖ := Complex.abs_re_le_norm _
        _ ≤ C * vecNorm (vecConj (matRow Y i)) * vecNorm (vecConj (matRow Y i)) := by rw [mat_quad_diag_eq]; exact norm_cInner_mulVec_le hA _ _
        _ = C * vecNormSq (matRow Y i) := by rw [vecNorm_vecConj, mul_assoc, ← sq, vecNorm_sq]
  have hf_le : |f_i| ≤ 2 * vecNormSq (matRow Y i) * traceNorm D₀ := by
    have hsub : D₀inv - 1 = -(D₀inv * D₀) := hids.2.1
    have hm : Y * D₀inv * Yᴴ - Y * (1 : Matrix B B ℂ) * Yᴴ = -(Y * (D₀inv * D₀) * Yᴴ) := by
      calc Y * D₀inv * Yᴴ - Y * (1 : Matrix B B ℂ) * Yᴴ = Y * (D₀inv - 1) * Yᴴ := by simp only [Matrix.mul_sub, Matrix.sub_mul]
        _ = -(Y * (D₀inv * D₀) * Yᴴ) := by rw [hsub, Matrix.mul_neg, Matrix.neg_mul]
    have hre : f_i = -((Y * (D₀inv * D₀) * Yᴴ) i i).re := by
      dsimp only [f_i]; rw [← hYY]
      simpa [Matrix.sub_apply, Matrix.neg_apply] using congrArg Complex.re (congrFun (congrFun hm i) i)
    rw [hre, abs_neg]; linarith [hquad_le (D₀inv * D₀) (opNormLe_mul hD0_op (opNormLe_traceNorm D₀))]
  have hf2_le : |((Y * (D₀ * D₀ * D₀inv) * Yᴴ) i i).re| ≤ 2 * vecNormSq (matRow Y i) * (traceNorm D₀) ^ 2 := by
    have hA : OpNormLe (D₀ * D₀ * D₀inv) (2 * (traceNorm D₀) ^ 2) := by
      convert opNormLe_mul (opNormLe_mul (opNormLe_traceNorm D₀) (opNormLe_traceNorm D₀)) hD0_op using 1; ring
    linarith [hquad_le (D₀ * D₀ * D₀inv) hA]
  have hq_sq : q_i ^ 2 ≤ 8 * ‖c‖ ^ 2 * ‖v i‖ ^ 2 * vecNormSq (matRow U_R' i) * vecNormSq u + 2 * ‖c‖ ^ 4 * ‖v i‖ ^ 4 * (vecNormSq u) ^ 2 := by
    rw [hq]
    have hlin : |(c * v i * cInner (matRow U_R' i) u).re| ≤ ‖c‖ * ‖v i‖ * vecNorm (matRow U_R' i) * vecNorm u := by
      calc |(c * v i * cInner (matRow U_R' i) u).re| ≤ ‖c * v i * cInner (matRow U_R' i) u‖ := Complex.abs_re_le_norm _
        _ = ‖c‖ * ‖v i‖ * ‖cInner (matRow U_R' i) u‖ := by rw [norm_mul, norm_mul]
        _ ≤ ‖c‖ * ‖v i‖ * (vecNorm (matRow U_R' i) * vecNorm u) :=
            mul_le_mul_of_nonneg_left (norm_cInner_le _ _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
        _ = ‖c‖ * ‖v i‖ * vecNorm (matRow U_R' i) * vecNorm u := by ring
    have hnn : -(‖c‖ * ‖v i‖ * vecNorm (matRow U_R' i) * vecNorm u) ≤ |(c * v i * cInner (matRow U_R' i) u).re| := by
      linarith [abs_nonneg (c * v i * cInner (matRow U_R' i) u).re,
        mul_nonneg (mul_nonneg (mul_nonneg (norm_nonneg c) (norm_nonneg (v i))) (vecNorm_nonneg (matRow U_R' i))) (vecNorm_nonneg u)]
    have hlin2 : (2 * (c * v i * cInner (matRow U_R' i) u).re) ^ 2 ≤ 4 * ‖c‖ ^ 2 * ‖v i‖ ^ 2 * vecNormSq (matRow U_R' i) * vecNormSq u := by
      have hsq1 := sq_le_sq' hnn hlin; rw [sq_abs, mul_pow, mul_pow, mul_pow, vecNorm_sq, vecNorm_sq] at hsq1; linarith
    have hquad2 : (‖c‖ ^ 2 * ‖v i‖ ^ 2 * vecNormSq u) ^ 2 = ‖c‖ ^ 4 * ‖v i‖ ^ 4 * (vecNormSq u) ^ 2 := by ring
    nlinarith [sq_nonneg (2 * (c * v i * cInner (matRow U_R' i) u).re - ‖c‖ ^ 2 * ‖v i‖ ^ 2 * vecNormSq u), hlin2, hquad2]
  exact ⟨h1, hq, hf_eq, hf_le, hf2_le, hq_sq⟩
omit [Fintype Ω] [DecidableEq Ω] in
/-- **Lyapunov Potential `Φ = P - 10 l A` Basic Properties:** lower bound `-10 l r_*`, nonpositivity
on `m_i ≤ 10 l`, and ridge-decrease monotonicity. -/
theorem scorePotential_basic_props {R : Type*} [Fintype R] (m m' : R → ℝ) {l r_star : ℝ} (hl : 0 ≤ l) :
    ((∀ i, 0 ≤ m i) → (∑ i : R, m i ≤ r_star) → -(10 * l * r_star) ≤ (∑ i : R, m i ^ 2) - 10 * l * (∑ i : R, m i)) ∧
    ((∀ i, 0 ≤ m i ∧ m i ≤ 10 * l) → (∑ i : R, m i ^ 2) - 10 * l * (∑ i : R, m i) ≤ 0) ∧ ((∀ i, 0 ≤ m i ∧ m i ≤ m' i ∧ m' i ≤ 5 * l) →
      (∑ i : R, m' i ^ 2) - 10 * l * (∑ i : R, m' i) ≤ (∑ i : R, m i ^ 2) - 10 * l * (∑ i : R, m i)) := by
  refine ⟨fun _ hsum => by nlinarith [Finset.sum_nonneg (s := (Finset.univ : Finset R)) fun i _ => sq_nonneg (m i)], fun hle => ?_, fun hmono => ?_⟩
  · rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_nonpos fun i _ => by nlinarith [(hle i).1, (hle i).2]
  · have hdiff : ((∑ i : R, m' i ^ 2) - 10 * l * (∑ i : R, m' i)) -
        ((∑ i : R, m i ^ 2) - 10 * l * (∑ i : R, m i)) = ∑ i : R, (m' i - m i) * (m' i + m i - 10 * l) := by
      simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun i _ => by ring
    have hnp : ∑ i : R, (m' i - m i) * (m' i + m i - 10 * l) ≤ 0 :=
      Finset.sum_nonpos fun i _ => mul_nonpos_of_nonneg_of_nonpos (by linarith [(hmono i).2.1]) (by linarith [(hmono i).2.1, (hmono i).2.2])
    linarith
omit [Fintype Ω] [DecidableEq Ω] in
/-- **Total-Score Change Trace Cyclicity Identity & Mean Bound:** `∑_{i ∈ R'} m̂'_i - ∑_{i ∈ R} m_i
= Re Tr((1 - Uᴴ U) D₀inv D₀)` and `|E[ΔÂ]| ≤ ‖E[D₀]‖₁ + 2 E[‖D₀‖₁²]`. -/
theorem totalScore_hat_diff_trace_and_mean_bound {ω R R' B : Type*}
    [Fintype R] [Fintype R'] [Fintype B] [DecidableEq B] (U : Matrix R B ℂ) (hIUU : OpNormLe (1 - Uᴴ * U) 1)
    (S : Finset ω) (w : ω → ℝ) (hw_nn : ∀ a ∈ S, 0 ≤ w a) (Y : ω → Matrix R' B ℂ) (D₀ D₀inv : ω → Matrix B B ℂ)
    (hYY : ∀ a ∈ S, (Y a)ᴴ * Y a = Uᴴ * U + D₀ a) (hD0 : ∀ a ∈ S, (1 + D₀ a) * D₀inv a = 1) (hD0_op : ∀ a ∈ S, OpNormLe (D₀inv a) 2) :
    (∀ a ∈ S, (∑ i : R', ((Y a * D₀inv a * (Y a)ᴴ) i i).re) - (∑ i : R, vecNormSq (matRow U i)) =
        (Matrix.trace ((1 - Uᴴ * U) * (D₀inv a * D₀ a))).re) ∧
    |finExp S w (fun a => (∑ i : R', ((Y a * D₀inv a * (Y a)ᴴ) i i).re) - (∑ i : R, vecNormSq (matRow U i)))| ≤
      traceNorm (finExpMat S w D₀) + 2 * finExp S w (fun a => (traceNorm (D₀ a)) ^ 2) := by
  have hid : ∀ a ∈ S, (∑ i : R', ((Y a * D₀inv a * (Y a)ᴴ) i i).re) - (∑ i : R, vecNormSq (matRow U i)) =
      (Matrix.trace ((1 - Uᴴ * U) * (D₀inv a * D₀ a))).re := fun a ha => by
    have htrY : ∑ i : R', ((Y a * D₀inv a * (Y a)ᴴ) i i).re = (Matrix.trace (D₀inv a * ((Y a)ᴴ * Y a))).re := by
      have h1 : Matrix.trace (Y a * D₀inv a * (Y a)ᴴ) = Matrix.trace (D₀inv a * ((Y a)ᴴ * Y a)) := by
        calc Matrix.trace (Y a * D₀inv a * (Y a)ᴴ) = Matrix.trace ((Y a)ᴴ * (Y a * D₀inv a)) := Matrix.trace_mul_comm _ _
          _ = Matrix.trace (((Y a)ᴴ * Y a) * D₀inv a) := by rw [Matrix.mul_assoc]
          _ = Matrix.trace (D₀inv a * ((Y a)ᴴ * Y a)) := Matrix.trace_mul_comm _ _
      rw [← h1, Matrix.trace]; simp [Matrix.diag_apply, Complex.re_sum]
    have htrU : ∑ i : R, vecNormSq (matRow U i) = (Matrix.trace (Uᴴ * U)).re := by
      rw [← Matrix.trace_mul_comm U Uᴴ, Matrix.trace]
      simp only [Matrix.diag_apply, Complex.re_sum, vecNormSq, matRow, Matrix.mul_apply, Matrix.conjTranspose_apply]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
        rw [Complex.sq_norm, Complex.normSq_apply, Complex.mul_re, Complex.star_def]; simp
    rw [htrY, htrU, hYY a ha, ← Complex.sub_re, ← Matrix.trace_sub]; congr 1
    have hD0L := AndersonTools.Replay.matrix_mul_eq_one_comm _ _ (hD0 a ha)
    have hinv_sub : D₀inv a - 1 = -(D₀inv a * D₀ a) := (inv_one_add_identities (D₀ a) (D₀inv a) (hD0 a ha) hD0L).2.1
    have hmat : D₀inv a * (Uᴴ * U + D₀ a) - Uᴴ * U = (D₀inv a * D₀ a) * (1 - Uᴴ * U) := by
      calc D₀inv a * (Uᴴ * U + D₀ a) - Uᴴ * U = (D₀inv a - 1) * (Uᴴ * U) + D₀inv a * D₀ a := by
            simp only [Matrix.mul_add, Matrix.sub_mul, Matrix.one_mul]; abel
        _ = (D₀inv a * D₀ a) * (1 - Uᴴ * U) := by rw [hinv_sub]; simp only [Matrix.mul_sub, Matrix.mul_one, Matrix.neg_mul]; abel
    rw [hmat, Matrix.trace_mul_comm]
  have hmean : |finExp S w (fun a => (∑ i : R', ((Y a * D₀inv a * (Y a)ᴴ) i i).re) - (∑ i : R, vecNormSq (matRow U i)))| ≤
      traceNorm (finExpMat S w D₀) + 2 * finExp S w (fun a => (traceNorm (D₀ a)) ^ 2) := by
    have hsplit : finExp S w (fun a => (∑ i : R', ((Y a * D₀inv a * (Y a)ᴴ) i i).re) - (∑ i : R, vecNormSq (matRow U i))) =
        (Matrix.trace ((1 - Uᴴ * U) * finExpMat S w D₀)).re -
        finExp S w (fun a => (Matrix.trace ((1 - Uᴴ * U) * (D₀ a * D₀ a * D₀inv a))).re) := by
      have h1 : finExp S w (fun a => (∑ i : R', ((Y a * D₀inv a * (Y a)ᴴ) i i).re) - (∑ i : R, vecNormSq (matRow U i))) =
          ∑ a ∈ S, w a * (Matrix.trace ((1 - Uᴴ * U) * D₀ a)).re -
          ∑ a ∈ S, w a * (Matrix.trace ((1 - Uᴴ * U) * (D₀ a * D₀ a * D₀inv a))).re := by
        unfold finExp; rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun a ha => ?_
        dsimp only; rw [hid a ha]; have hD0L := AndersonTools.Replay.matrix_mul_eq_one_comm _ _ (hD0 a ha)
        have hdd : D₀inv a * D₀ a = D₀ a - D₀ a * D₀ a * D₀inv a := (inv_one_add_identities (D₀ a) (D₀inv a) (hD0 a ha) hD0L).2.2.2
        rw [hdd, Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re]; ring
      rw [h1]; congr 1
      have hmul : (1 - Uᴴ * U) * finExpMat S w D₀ = finExpMat S w (fun a => (1 - Uᴴ * U) * D₀ a) := by simp only [finExpMat, Matrix.mul_sum, Matrix.mul_smul]
      rw [hmul, trace_finExpMat, finExpC, Complex.re_sum]; exact Finset.sum_congr rfl fun a _ => by simp [Complex.mul_re]
    rw [hsplit]
    have ht1 : |(Matrix.trace ((1 - Uᴴ * U) * finExpMat S w D₀)).re| ≤ traceNorm (finExpMat S w D₀) := by
      have h := norm_trace_mul_le_opNorm_mul_traceNorm (B := finExpMat S w D₀) hIUU
      simpa [one_mul] using (Complex.abs_re_le_norm _).trans h
    have ht2 : |finExp S w (fun a => (Matrix.trace ((1 - Uᴴ * U) * (D₀ a * D₀ a * D₀inv a))).re)| ≤
        2 * finExp S w (fun a => (traceNorm (D₀ a)) ^ 2) := by
      unfold finExp; rw [Finset.mul_sum]
      calc |∑ a ∈ S, w a * (Matrix.trace ((1 - Uᴴ * U) * (D₀ a * D₀ a * D₀inv a))).re|
          ≤ ∑ a ∈ S, |w a * (Matrix.trace ((1 - Uᴴ * U) * (D₀ a * D₀ a * D₀inv a))).re| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ a ∈ S, 2 * (w a * (traceNorm (D₀ a)) ^ 2) := Finset.sum_le_sum fun a ha => by
            rw [abs_mul, abs_of_nonneg (hw_nn a ha)]
            have htrA : |(Matrix.trace ((1 - Uᴴ * U) * (D₀ a * D₀ a * D₀inv a))).re| ≤ 2 * (traceNorm (D₀ a)) ^ 2 := by
              calc |(Matrix.trace ((1 - Uᴴ * U) * (D₀ a * D₀ a * D₀inv a))).re| ≤ 1 * traceNorm ((D₀ a * D₀ a) * D₀inv a) :=
                    (Complex.abs_re_le_norm _).trans (norm_trace_mul_le_opNorm_mul_traceNorm hIUU)
                _ ≤ 1 * (traceNorm (D₀ a * D₀ a) * 2) := mul_le_mul_of_nonneg_left (traceNorm_mul_right_le (hD0_op a ha)) (by norm_num)
                _ ≤ 1 * ((traceNorm (D₀ a) * traceNorm (D₀ a)) * 2) :=
                    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (traceNorm_mul_left_le (opNormLe_traceNorm (D₀ a))) (by norm_num)) (by norm_num)
                _ = 2 * (traceNorm (D₀ a)) ^ 2 := by ring
            have := mul_le_mul_of_nonneg_left htrA (hw_nn a ha); linarith
    linarith [abs_sub (Matrix.trace ((1 - Uᴴ * U) * finExpMat S w D₀)).re
      (finExp S w (fun a => (Matrix.trace ((1 - Uᴴ * U) * (D₀ a * D₀ a * D₀inv a))).re))]
  exact ⟨hid, hmean⟩
omit [Fintype Ω] [DecidableEq Ω] in
/-- **Weighted Linear-Term Fourth-Sum Bound:** `|∑_i m_i * 2 Re(c v_i ⟨u_i, u⟩)| ≤ 2 ‖c‖ √m √(√(∑_i
m_i⁴) √(∑_i |v_i|⁴))`. -/
theorem scoreSqSum_linear_raw_fourth_sum_bound {R' B : Type*} [Fintype R'] [Fintype B]
    (U_R' : Matrix R' B ℂ) (hU : OpNormLe U_R' 1) (v : R' → ℂ) (u : B → ℂ) (c : ℂ) :
    |∑ i : R', vecNormSq (matRow U_R' i) * (2 * (c * v i * cInner (matRow U_R' i) u).re)| ≤
      2 * ‖c‖ * vecNorm u *
        Real.sqrt (Real.sqrt (∑ i : R', (vecNormSq (matRow U_R' i)) ^ 4) * Real.sqrt (∑ i : R', ‖v i‖ ^ 4)) := by
  let wv : R' → ℂ := fun i => ((vecNormSq (matRow U_R' i) : ℝ) : ℂ) * v i
  have hsum_eq : ∑ i : R', vecNormSq (matRow U_R' i) * (2 * (c * v i * cInner (matRow U_R' i) u).re) =
      2 * (c * cInner (vecConj (U_R'ᴴ *ᵥ wv)) u).re := by
    have hinner : cInner (vecConj (U_R'ᴴ *ᵥ wv)) u = ∑ i : R', ((vecNormSq (matRow U_R' i) : ℝ) : ℂ) * v i * cInner (matRow U_R' i) u := by
      simp only [cInner, vecConj, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, matRow, wv, star_star, Finset.mul_sum, Finset.sum_mul]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    rw [hinner, Finset.mul_sum, Complex.re_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have heq : c * (((vecNormSq (matRow U_R' i) : ℝ) : ℂ) * v i * cInner (matRow U_R' i) u) =
        ((vecNormSq (matRow U_R' i) : ℝ) : ℂ) * (c * v i * cInner (matRow U_R' i) u) := by ring
    rw [heq, Complex.mul_re]; simp; ring
  rw [hsum_eq, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  have hcs1 : |(c * cInner (vecConj (U_R'ᴴ *ᵥ wv)) u).re| ≤ ‖c‖ * vecNorm wv * vecNorm u := by
    calc |(c * cInner (vecConj (U_R'ᴴ *ᵥ wv)) u).re| ≤ ‖c‖ * ‖cInner (vecConj (U_R'ᴴ *ᵥ wv)) u‖ := by
          rw [← norm_mul]; exact Complex.abs_re_le_norm _
      _ ≤ ‖c‖ * (vecNorm (U_R'ᴴ *ᵥ wv) * vecNorm u) := by
          rw [← vecNorm_vecConj (U_R'ᴴ *ᵥ wv)]; exact mul_le_mul_of_nonneg_left (norm_cInner_le _ _) (norm_nonneg _)
      _ ≤ ‖c‖ * ((1 * vecNorm wv) * vecNorm u) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ((opNormLe_conjTranspose hU).2 wv) (vecNorm_nonneg _)) (norm_nonneg _)
      _ = ‖c‖ * vecNorm wv * vecNorm u := by ring
  have hwv_cs : vecNormSq wv ≤ Real.sqrt (∑ i : R', (vecNormSq (matRow U_R' i)) ^ 4) * Real.sqrt (∑ i : R', ‖v i‖ ^ 4) := by
    have hsq_eq : vecNormSq wv = ∑ i : R', (vecNormSq (matRow U_R' i)) ^ 2 * ‖v i‖ ^ 2 :=
      Finset.sum_congr rfl fun i _ => by simp only [wv, norm_mul, mul_pow, Complex.norm_of_nonneg (vecNormSq_nonneg _)]
    rw [hsq_eq, ← Real.sqrt_mul (Finset.sum_nonneg fun i _ => by positivity)]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset R') (fun i => (vecNormSq (matRow U_R' i)) ^ 2) (fun i => ‖v i‖ ^ 2)
    have hp1 : ∑ i : R', ((vecNormSq (matRow U_R' i)) ^ 2) ^ 2 = ∑ i : R', (vecNormSq (matRow U_R' i)) ^ 4 := Finset.sum_congr rfl fun _ _ => by ring
    have hp2 : ∑ i : R', (‖v i‖ ^ 2) ^ 2 = ∑ i : R', ‖v i‖ ^ 4 := Finset.sum_congr rfl fun _ _ => by ring
    rw [hp1, hp2] at hcs; exact Real.le_sqrt_of_sq_le hcs
  have hmul : ‖c‖ * vecNorm wv * vecNorm u ≤
      ‖c‖ * Real.sqrt (Real.sqrt (∑ i : R', (vecNormSq (matRow U_R' i)) ^ 4) * Real.sqrt (∑ i : R', ‖v i‖ ^ 4)) * vecNorm u :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hwv_cs) (norm_nonneg c)) (vecNorm_nonneg u)
  linarith
omit [Fintype Ω] [DecidableEq Ω] in
/-- **Lyapunov Potential One-Step Negative Drift:** on a primary (`2 l ≤ m_x`) with `E[err] ≤ 3 l² +
E_exc`, `E[ΔΦ] ≤ -l² + E_exc`; on an extra, `E[ΔΦ] ≤ E_bound`. -/
theorem scorePotential_one_step_drift {ω R' : Type*} [Fintype R']
    (S : Finset ω) (w : ω → ℝ) (hw_sum : ∑ a ∈ S, w a = 1) (m : R' → ℝ) (m' : ω → R' → ℝ) (m_x l : ℝ) (hl : 0 ≤ l) (ΔA : ω → ℝ) :
    let ΔΦ : ω → ℝ := fun a => ((∑ i : R', (m' a i) ^ 2) - (m_x ^ 2 + ∑ i : R', (m i) ^ 2)) - 10 * l * ΔA a
    let err : ω → ℝ := fun a => (∑ i : R', (2 * m i * (m' a i - m i) + (m' a i - m i) ^ 2)) - 10 * l * ΔA a
    (∀ a, ΔΦ a = -(m_x ^ 2) + err a) ∧ finExp S w ΔΦ = -(m_x ^ 2) + finExp S w err ∧
    (∀ E_exc : ℝ, 2 * l ≤ m_x → finExp S w err ≤ 3 * l ^ 2 + E_exc → finExp S w ΔΦ ≤ -(l ^ 2) + E_exc) ∧
    (∀ E_bound : ℝ, finExp S w err ≤ E_bound → finExp S w ΔΦ ≤ E_bound) := by
  intro ΔΦ err
  have hpt : ∀ a, ΔΦ a = -(m_x ^ 2) + err a := fun a => by
    dsimp only [ΔΦ, err]
    have hsum : (∑ i : R', (m' a i) ^ 2) - ∑ i : R', (m i) ^ 2 = ∑ i : R', (2 * m i * (m' a i - m i) + (m' a i - m i) ^ 2) := by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring
    linarith
  have hexp : finExp S w ΔΦ = -(m_x ^ 2) + finExp S w err := by unfold finExp; simp_rw [hpt, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hw_sum, one_mul]
  refine ⟨hpt, hexp, fun E_exc hprim herr => by nlinarith [hl, hprim, herr, hexp],
    fun E_bound herr => by nlinarith [sq_nonneg m_x, herr, hexp]⟩

end ConditionalScoresAndPotentialDrift

/-! ## Section 7: Conditional Duration & Iterated Conditional Markov Tail & Exponent Positivity -/

section ConditionalDurationAndMarkovTail

/-- **Expected Remaining Primary Count via Telescoping Potential:** `∑_{n < N} p_prim n ≤ (10 l r_*
+ ∑_{n < N} err n) / l²`. -/
theorem expected_remaining_primaries_le (N : ℕ) (E_Φ p_prim err : ℕ → ℝ)
    {l r_star : ℝ} (hl : 0 < l) (hinit : E_Φ 0 ≤ 0) (hlow : ∀ n ≤ N, -(10 * l * r_star) ≤ E_Φ n)
    (hdrift : ∀ n < N, E_Φ (n + 1) - E_Φ n ≤ -(l ^ 2) * p_prim n + err n) :
    ∑ n ∈ Finset.range N, p_prim n ≤ (10 * l * r_star + ∑ n ∈ Finset.range N, err n) / l ^ 2 := by
  have htel : E_Φ N - E_Φ 0 ≤ -(l ^ 2) * (∑ n ∈ Finset.range N, p_prim n) + ∑ n ∈ Finset.range N, err n := by
    rw [← Finset.sum_range_sub E_Φ N, Finset.mul_sum, ← Finset.sum_add_distrib]; exact Finset.sum_le_sum fun n hn => hdrift n (Finset.mem_range.mp hn)
  exact (le_div_iff₀ (sq_pos_of_pos hl)).mpr (by nlinarith [hlow N (le_refl N)])
/-- **Iterated Conditional Markov Stretched-Exponential Tail:** if `P 0 ≤ 1`, `0 ≤ P k`, and `P (k + 1) ≤
(1 / 2) * P k` for `k < K`, then `P K ≤ (1 / 2)^K = exp(-log 2 * K)`. -/
theorem iterated_conditional_markov_tail (K : ℕ) (P : ℕ → ℝ) (h0 : P 0 ≤ 1) (_hnn : ∀ k, 0 ≤ P k) (hstep : ∀ k < K, P (k + 1) ≤ (1 / 2 : ℝ) * P k) :
    P K ≤ (1 / 2 : ℝ) ^ K ∧ P K ≤ Real.exp (-(Real.log 2) * (K : ℝ)) := by
  have hpow : P K ≤ (1 / 2 : ℝ) ^ K := by
    induction K with
    | zero => simpa using h0
    | succ k ih =>
      calc P (k + 1) ≤ (1 / 2 : ℝ) * P k := hstep k (Nat.lt_succ_self k)
        _ ≤ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ k := mul_le_mul_of_nonneg_left (ih fun j hj => hstep j (Nat.lt_succ_of_lt hj)) (by norm_num)
        _ = (1 / 2 : ℝ) ^ (k + 1) := by rw [pow_succ']
  have hexp : (1 / 2 : ℝ) ^ K = Real.exp (-(Real.log 2) * (K : ℝ)) := by
    have hhalf : (1 / 2 : ℝ) = Real.exp (-(Real.log 2)) := by rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2), one_div]
    rw [hhalf, ← Real.exp_nat_mul]; congr 1; ring
  exact ⟨hpow, hexp ▸ hpow⟩
/-- **Heat-Score Exponent Positivity Certificate:** `-(14/1000) δ < (δ - 3 e - ν) / 4`, `0 < e_h - e -
ν`, and `δ < 3 e`. -/
theorem heat_score_exponents_check :
    -(14 / 1000 : ℝ) * AndersonTools.Freedman.deltaPar <
      (AndersonTools.Freedman.deltaPar - 3 * AndersonTools.Freedman.ePar -
        AndersonTools.Freedman.nuPar) / 4 ∧
    0 < AndersonTools.Freedman.ehPar - AndersonTools.Freedman.ePar -
      AndersonTools.Freedman.nuPar ∧
    AndersonTools.Freedman.deltaPar < 3 * AndersonTools.Freedman.ePar := by
  refine ⟨AndersonTools.Freedman.heat_duration_potential_margin, ?_,
    AndersonTools.Freedman.three_e_gt_delta⟩
  unfold AndersonTools.Freedman.ehPar AndersonTools.Freedman.ePar
    AndersonTools.Freedman.nuPar
  norm_num

end ConditionalDurationAndMarkovTail

end

end Anderson3D.HeatScores
