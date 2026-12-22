import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Diagonal
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic
import AndersonTools.Defs

/-!
# Traces, Compressed Resolvents, Boundary Contractions,
# Nonnormal Complex-Symmetric Resolvents, and Pinelis `ℓ^p`-Freedman Calculus

Formalizes the complete deterministic, matrix-spectral, and probabilistic-calculus core of:
1. Traces (Section 12 of the spectral paper; shift-injectivity
   `ℓ²` column propagation with no appeal to `Uᵀ = U`, compressed-resolvent peak-mass
   inequality `(1)`, independent-omission absorption `(2)`, stretched-exponential level
   summation `(5)`).
2. Boundary contractions (Dissipative contraction `‖(Im D')^{1/2} G (Im D')^{1/2}‖ ≤ 1`,
   pointwise resolvent comparisons `(3)`, exact `ε`-free trace norm cancellation `(4)`, and
   trace-to-shifted-diagonal duality `∑_x |L_{x, x+h}| ≤ ‖L‖_1`).
3. Complex-symmetric resolvents (Complex-symmetric Hilbert–Schmidt identity
   `‖G‖_HS² = Re Tr(G²) + 2 Tr(V²)`, PSD `Tr(V²) ≤ (Tr V)²`, nonnormal complex-symmetric
   resolvent bound `‖G‖ ≤ 2n / dist(E, spec H_y)`, Ward imaginary-part and unitary scattering
   identities `Sᴴ S = I`).
4. Physical updates (Exact rank-one physical heat update algebra,
   Sherman–Morrison update, and Pinelis `ℓ^p`-Freedman `p = 2, 4` calculus from scratch).
-/

namespace AndersonTools.Traces
open scoped BigOperators Matrix ComplexOrder
open Matrix
noncomputable section

/-! ## Section 0: Matrix Norms, Inner Products, Eigenvalue Counting, and Trace Norm -/
section MatrixCore
variable {m n k : Type*} [Fintype m] [Fintype n] [Fintype k]
def vecNormSq (v : n → ℂ) : ℝ := ∑ i : n, ‖v i‖ ^ 2
def vecNorm (v : n → ℂ) : ℝ := Real.sqrt (vecNormSq v)
def cInner (u v : n → ℂ) : ℂ := ∑ i : n, star (u i) * v i
def hsNormSq (A : Matrix m n ℂ) : ℝ := ∑ i : m, ∑ j : n, ‖A i j‖ ^ 2
def hsNorm (A : Matrix m n ℂ) : ℝ := Real.sqrt (hsNormSq A)
def OpNormLe (A : Matrix m n ℂ) (C : ℝ) : Prop := 0 ≤ C ∧ ∀ v : n → ℂ, vecNorm (A *ᵥ v) ≤ C * vecNorm v
def matIm (A : Matrix n n ℂ) : Matrix n n ℂ := ((2 * Complex.I)⁻¹ : ℂ) • (A - Aᴴ)
def entryIm (A : Matrix m n ℂ) : Matrix m n ℝ := fun i j => (A i j).im
def submat (A : Matrix n n ℂ) (S₁ S₂ : Finset n) : Matrix {i // i ∈ S₁} {j // j ∈ S₂} ℂ := fun i j => A i.1 j.1
def projMat [DecidableEq n] (S : Finset n) : Matrix n n ℂ := Matrix.diagonal (fun i => if i ∈ S then (1 : ℂ) else 0)
def eigCount [DecidableEq n] (c : ℝ) {A : Matrix n n ℂ} (hA : A.IsHermitian) : ℕ := (Finset.univ.filter (fun i => c ≤ hA.eigenvalues i)).card
def traceNorm [DecidableEq n] (L : Matrix m n ℂ) : ℝ := ∑ i : n, Real.sqrt ((Matrix.isHermitian_conjTranspose_mul_self L).eigenvalues i)
lemma vecNormSq_nonneg (v : n → ℂ) : 0 ≤ vecNormSq v := Finset.sum_nonneg fun _ _ => sq_nonneg _
lemma vecNorm_nonneg (v : n → ℂ) : 0 ≤ vecNorm v := Real.sqrt_nonneg _
lemma vecNorm_sq (v : n → ℂ) : vecNorm v ^ 2 = vecNormSq v := Real.sq_sqrt (vecNormSq_nonneg v)
lemma vecNormSq_zero : vecNormSq (0 : n → ℂ) = 0 := by simp [vecNormSq]
lemma vecNorm_zero : vecNorm (0 : n → ℂ) = 0 := by simp [vecNorm, vecNormSq_zero]
lemma vecNormSq_smul (c : ℂ) (v : n → ℂ) : vecNormSq (c • v) = ‖c‖ ^ 2 * vecNormSq v := by
  simp only [vecNormSq, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, Finset.mul_sum]
lemma vecNorm_smul (c : ℂ) (v : n → ℂ) : vecNorm (c • v) = ‖c‖ * vecNorm v := by
  rw [vecNorm, vecNormSq_smul, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg _), vecNorm]
lemma hsNormSq_nonneg (A : Matrix m n ℂ) : 0 ≤ hsNormSq A :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
lemma hsNorm_nonneg (A : Matrix m n ℂ) : 0 ≤ hsNorm A := Real.sqrt_nonneg _
lemma hsNorm_sq (A : Matrix m n ℂ) : hsNorm A ^ 2 = hsNormSq A := Real.sq_sqrt (hsNormSq_nonneg A)
lemma hsNormSq_conjTranspose (A : Matrix m n ℂ) : hsNormSq Aᴴ = hsNormSq A := by
  unfold hsNormSq; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by simp [Matrix.conjTranspose_apply]
lemma cInner_self (v : n → ℂ) : cInner v v = (vecNormSq v : ℂ) := by
  unfold cInner vecNormSq; rw [Complex.ofReal_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
lemma cInner_self_re (v : n → ℂ) : (cInner v v).re = vecNormSq v := by rw [cInner_self, Complex.ofReal_re]
lemma cInner_conj_symm (u v : n → ℂ) : star (cInner u v) = cInner v u := by
  unfold cInner; rw [star_sum]
  exact Finset.sum_congr rfl fun _ _ => by simp [mul_comm]
lemma cInner_add_right (u v₁ v₂ : n → ℂ) : cInner u (v₁ + v₂) = cInner u v₁ + cInner u v₂ := by
  simp [cInner, mul_add, Finset.sum_add_distrib]
lemma cInner_sub_left (u₁ u₂ v : n → ℂ) : cInner (u₁ - u₂) v = cInner u₁ v - cInner u₂ v := by
  simp [cInner, sub_mul, Finset.sum_sub_distrib]
lemma cInner_sub_right (u v₁ v₂ : n → ℂ) : cInner u (v₁ - v₂) = cInner u v₁ - cInner u v₂ := by
  simp [cInner, mul_sub, Finset.sum_sub_distrib]
lemma cInner_smul_left (c : ℂ) (u v : n → ℂ) : cInner (c • u) v = star c * cInner u v := by
  simp [cInner, mul_assoc, Finset.mul_sum]
lemma cInner_smul_right (c : ℂ) (u v : n → ℂ) : cInner u (c • v) = c * cInner u v := by
  simp only [cInner, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring
lemma cInner_sum_left {ι : Type*} (s : Finset ι) (f : ι → n → ℂ) (v : n → ℂ) :
    cInner (∑ i ∈ s, f i) v = ∑ i ∈ s, cInner (f i) v := by
  unfold cInner; simp only [Finset.sum_apply, star_sum, Finset.sum_mul]; exact Finset.sum_comm
lemma cInner_sum_right {ι : Type*} (s : Finset ι) (u : n → ℂ) (f : ι → n → ℂ) :
    cInner u (∑ i ∈ s, f i) = ∑ i ∈ s, cInner u (f i) := by
  unfold cInner; simp only [Finset.sum_apply, Finset.mul_sum]; exact Finset.sum_comm
omit [Fintype m] in
lemma mulVec_sum {ι : Type*} (s : Finset ι) (A : Matrix m n ℂ) (f : ι → n → ℂ) :
    A *ᵥ (∑ i ∈ s, f i) = ∑ i ∈ s, A *ᵥ f i := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Matrix.mulVec_add, ih, Finset.sum_insert ha]
lemma cInner_mulVec_right (A : Matrix m n ℂ) (u : m → ℂ) (v : n → ℂ) :
    cInner u (A *ᵥ v) = cInner (Aᴴ *ᵥ u) v := by
  unfold cInner
  simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, star_sum, star_mul',
    star_star, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
lemma cInner_mulVec_left (A : Matrix m n ℂ) (u : n → ℂ) (v : m → ℂ) :
    cInner (A *ᵥ u) v = cInner u (Aᴴ *ᵥ v) := by
  simpa [Matrix.conjTranspose_conjTranspose] using (cInner_mulVec_right Aᴴ u v).symm
omit [Fintype n] in
lemma diag_real_conjTranspose [DecidableEq n] (f : n → ℝ) :
    (Matrix.diagonal (fun i => (f i : ℂ)))ᴴ = Matrix.diagonal (fun i => (f i : ℂ)) := by
  ext i j; by_cases hij : i = j
  · subst hij; simp [Matrix.conjTranspose_apply]
  · simp [Matrix.conjTranspose_apply, Matrix.diagonal_apply_ne _ hij, Matrix.diagonal_apply_ne _ (Ne.symm hij)]
omit [Fintype n] in
lemma projMat_conjTranspose [DecidableEq n] (S : Finset n) : (projMat S)ᴴ = projMat S := by
  ext i j; by_cases hij : i = j
  · subst hij; by_cases hi : i ∈ S <;> simp [projMat, Matrix.conjTranspose_apply, hi]
  · simp [projMat, Matrix.conjTranspose_apply, Matrix.diagonal_apply_ne _ hij, Matrix.diagonal_apply_ne _ (Ne.symm hij)]
lemma projMat_mul_self [DecidableEq n] (S : Finset n) : projMat S * projMat S = projMat S := by
  ext i j; by_cases hij : i = j
  · subst hij; by_cases hi : i ∈ S <;> simp [projMat, hi]
  · simp [projMat, hij]
lemma sandwich_projMat_psd [DecidableEq n] {S_D : Matrix n n ℂ} (hSD : S_D.IsHermitian) (S : Finset n) :
    (S_D * projMat S * S_D).PosSemidef := by
  have hfac : S_D * projMat S * S_D = (projMat S * S_D)ᴴ * (projMat S * S_D) := by
    simp only [Matrix.conjTranspose_mul, hSD.eq, projMat_conjTranspose, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (projMat S), projMat_mul_self]
  rw [hfac]; exact Matrix.posSemidef_conjTranspose_mul_self _
/-- Real Cauchy–Schwarz on finite sums. -/
lemma real_sum_mul_sq_le {α : Type*} (s : Finset α) (f g : α → ℝ) :
    (∑ i ∈ s, f i * g i) ^ 2 ≤ (∑ i ∈ s, f i ^ 2) * (∑ i ∈ s, g i ^ 2) :=
  Finset.sum_mul_sq_le_sq_mul_sq s f g
/-- Complex Cauchy–Schwarz inequality `‖⟨u, v⟩‖ ≤ ‖u‖₂ ‖v‖₂`. -/
lemma norm_cInner_le (u v : n → ℂ) : ‖cInner u v‖ ≤ vecNorm u * vecNorm v := by
  have h1 : ‖cInner u v‖ ≤ ∑ i : n, ‖u i‖ * ‖v i‖ :=
    (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun _ _ => by simp))
  rw [vecNorm, vecNorm, ← Real.sqrt_mul (vecNormSq_nonneg u)]
  exact h1.trans (Real.le_sqrt_of_sq_le (real_sum_mul_sq_le Finset.univ (fun i => ‖u i‖) (fun i => ‖v i‖)))
lemma vecNorm_add_le (u v : n → ℂ) : vecNorm (u + v) ≤ vecNorm u + vecNorm v := by
  have hcs : ∑ i : n, ‖u i‖ * ‖v i‖ ≤ vecNorm u * vecNorm v := by
    rw [vecNorm, vecNorm, ← Real.sqrt_mul (vecNormSq_nonneg u)]
    exact Real.le_sqrt_of_sq_le (real_sum_mul_sq_le Finset.univ (fun i => ‖u i‖) (fun i => ‖v i‖))
  have hsum : vecNormSq (u + v) ≤ vecNormSq u + 2 * (∑ i : n, ‖u i‖ * ‖v i‖) + vecNormSq v := by
    unfold vecNormSq; rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    have hle := sq_le_sq' (by linarith [norm_nonneg (u i + v i), norm_nonneg (u i), norm_nonneg (v i)]) (norm_add_le (u i) (v i))
    simp only [Pi.add_apply]; linarith
  exact (Real.sqrt_le_iff).mpr ⟨add_nonneg (vecNorm_nonneg u) (vecNorm_nonneg v), by
    nlinarith [vecNorm_sq u, vecNorm_sq v]⟩
lemma abs_vecNorm_sub_le (u v : n → ℂ) : vecNorm u - vecNorm v ≤ vecNorm (u - v) := by
  have h := vecNorm_add_le (u - v) v; simp only [sub_add_cancel] at h; linarith
lemma opNormLe_iff_sq (A : Matrix m n ℂ) {C : ℝ} (hC : 0 ≤ C) :
    OpNormLe A C ↔ ∀ v : n → ℂ, vecNormSq (A *ᵥ v) ≤ C ^ 2 * vecNormSq v := by
  refine ⟨fun ⟨_, h⟩ v => ?_, fun h => ⟨hC, fun v => ?_⟩⟩
  · have hsq := sq_le_sq' (by linarith [vecNorm_nonneg (A *ᵥ v), mul_nonneg hC (vecNorm_nonneg v)]) (h v)
    rwa [mul_pow, vecNorm_sq, vecNorm_sq] at hsq
  · rw [vecNorm, vecNorm, ← Real.sqrt_sq hC, ← Real.sqrt_mul (sq_nonneg C)]
    exact Real.sqrt_le_sqrt (h v)
lemma opNormLe_mono {A : Matrix m n ℂ} {C₁ C₂ : ℝ} (h : OpNormLe A C₁) (hC : C₁ ≤ C₂) :
    OpNormLe A C₂ :=
  ⟨h.1.trans hC, fun v => (h.2 v).trans (mul_le_mul_of_nonneg_right hC (vecNorm_nonneg v))⟩
lemma opNormLe_smul {A : Matrix m n ℂ} {C : ℝ} (c : ℂ) (h : OpNormLe A C) :
    OpNormLe (c • A) (‖c‖ * C) :=
  ⟨mul_nonneg (norm_nonneg c) h.1, fun v => by
    rw [Matrix.smul_mulVec, vecNorm_smul, mul_assoc]; exact mul_le_mul_of_nonneg_left (h.2 v) (norm_nonneg c)⟩
lemma opNormLe_neg {A : Matrix m n ℂ} {C : ℝ} (h : OpNormLe A C) : OpNormLe (-A) C := by
  simpa using opNormLe_smul (-1 : ℂ) h
lemma opNormLe_add {A B : Matrix m n ℂ} {C₁ C₂ : ℝ} (hA : OpNormLe A C₁) (hB : OpNormLe B C₂) :
    OpNormLe (A + B) (C₁ + C₂) :=
  ⟨add_nonneg hA.1 hB.1, fun v => by
    rw [Matrix.add_mulVec]; linarith [vecNorm_add_le (A *ᵥ v) (B *ᵥ v), hA.2 v, hB.2 v]⟩
lemma opNormLe_sub {A B : Matrix m n ℂ} {C₁ C₂ : ℝ} (hA : OpNormLe A C₁) (hB : OpNormLe B C₂) :
    OpNormLe (A - B) (C₁ + C₂) := by rw [sub_eq_add_neg]; exact opNormLe_add hA (opNormLe_neg hB)
lemma opNormLe_mul {A : Matrix m k ℂ} {B : Matrix k n ℂ} {C₁ C₂ : ℝ}
    (hA : OpNormLe A C₁) (hB : OpNormLe B C₂) : OpNormLe (A * B) (C₁ * C₂) :=
  ⟨mul_nonneg hA.1 hB.1, fun v => by
    rw [← Matrix.mulVec_mulVec, mul_assoc]
    exact (hA.2 (B *ᵥ v)).trans (mul_le_mul_of_nonneg_left (hB.2 v) hA.1)⟩
lemma opNormLe_conjTranspose {A : Matrix m n ℂ} {C : ℝ} (hA : OpNormLe A C) : OpNormLe Aᴴ C := by
  refine ⟨hA.1, fun u => ?_⟩
  by_cases hu : vecNorm (Aᴴ *ᵥ u) = 0
  · rw [hu]; exact mul_nonneg hA.1 (vecNorm_nonneg u)
  · have hpos : 0 < vecNorm (Aᴴ *ᵥ u) := lt_of_le_of_ne (vecNorm_nonneg _) (Ne.symm hu)
    have hsq : vecNorm (Aᴴ *ᵥ u) ^ 2 ≤ C * vecNorm u * vecNorm (Aᴴ *ᵥ u) := by
      rw [vecNorm_sq, ← cInner_self_re, ← cInner_mulVec_right]
      calc (cInner u (A *ᵥ (Aᴴ *ᵥ u))).re ≤ vecNorm u * vecNorm (A *ᵥ (Aᴴ *ᵥ u)) :=
            (Complex.re_le_norm _).trans (norm_cInner_le _ _)
        _ ≤ vecNorm u * (C * vecNorm (Aᴴ *ᵥ u)) := mul_le_mul_of_nonneg_left (hA.2 _) (vecNorm_nonneg u)
        _ = C * vecNorm u * vecNorm (Aᴴ *ᵥ u) := by ring
    nlinarith
lemma opNormLe_diagonal [DecidableEq n] (d : n → ℂ) {C : ℝ} (hC : 0 ≤ C) (hd : ∀ i, ‖d i‖ ≤ C) :
    OpNormLe (Matrix.diagonal d) C := by
  rw [opNormLe_iff_sq _ hC]; intro v; unfold vecNormSq; rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  simp only [Matrix.mulVec_diagonal, norm_mul, mul_pow]
  exact mul_le_mul_of_nonneg_right (sq_le_sq' (by linarith [norm_nonneg (d i)]) (hd i)) (sq_nonneg _)
lemma opNormLe_of_unitary [DecidableEq n] (U : Matrix n n ℂ) (hU : Uᴴ * U = 1) : OpNormLe U 1 := by
  rw [opNormLe_iff_sq _ zero_le_one]; intro v
  have heq : vecNormSq (U *ᵥ v) = vecNormSq v := by
    rw [← cInner_self_re, cInner_mulVec_left, Matrix.mulVec_mulVec, hU, Matrix.one_mulVec, cInner_self_re]
  simp [heq]
lemma opNormLe_hsNorm (A : Matrix m n ℂ) : OpNormLe A (hsNorm A) := by
  rw [opNormLe_iff_sq _ (hsNorm_nonneg A), hsNorm_sq]; intro v
  unfold vecNormSq hsNormSq; rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  have htri : ‖(A *ᵥ v) i‖ ≤ ∑ j : n, ‖A i j‖ * ‖v j‖ := by
    simp only [Matrix.mulVec, dotProduct]
    exact (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun _ _ => by simp))
  have hnn : 0 ≤ ∑ j : n, ‖A i j‖ * ‖v j‖ := Finset.sum_nonneg fun _ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)
  exact (sq_le_sq' (by linarith [norm_nonneg ((A *ᵥ v) i)]) htri).trans
    (real_sum_mul_sq_le Finset.univ (fun j => ‖A i j‖) (fun j => ‖v j‖))
lemma hsNormSq_eq_trace_conjTranspose_mul (A : Matrix m n ℂ) :
    hsNormSq A = (Matrix.trace (Aᴴ * A)).re := by
  unfold hsNormSq Matrix.trace; rw [Finset.sum_comm]
  simp only [Matrix.diag, Complex.re_sum, Matrix.mul_apply, Matrix.conjTranspose_apply]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by
    rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
lemma hsNormSq_eq_sum_col [DecidableEq n] (A : Matrix m n ℂ) :
    hsNormSq A = ∑ j : n, vecNormSq (A *ᵥ Pi.single j 1) := by
  unfold hsNormSq vecNormSq; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by simp
lemma hsNormSq_mul_le_opNormSq_mul_hsNormSq [DecidableEq n]
    {A : Matrix m k ℂ} {B : Matrix k n ℂ} {C : ℝ} (hA : OpNormLe A C) :
    hsNormSq (A * B) ≤ C ^ 2 * hsNormSq B := by
  rw [hsNormSq_eq_sum_col (A * B), hsNormSq_eq_sum_col B, Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ => by
    rw [← Matrix.mulVec_mulVec]; exact (opNormLe_iff_sq A hA.1).mp hA (B *ᵥ Pi.single j 1)
lemma hsNorm_mul_le_opNorm_mul_hsNorm [DecidableEq n]
    {A : Matrix m k ℂ} {B : Matrix k n ℂ} {C : ℝ} (hA : OpNormLe A C) :
    hsNorm (A * B) ≤ C * hsNorm B := by
  rw [hsNorm, hsNorm, ← Real.sqrt_sq hA.1, ← Real.sqrt_mul (sq_nonneg C)]
  exact Real.sqrt_le_sqrt (hsNormSq_mul_le_opNormSq_mul_hsNormSq hA)
lemma hsNormSq_mul_le_hsNormSq_mul_opNormSq [DecidableEq m]
    {A : Matrix m k ℂ} {B : Matrix k n ℂ} {C : ℝ} (hB : OpNormLe B C) :
    hsNormSq (A * B) ≤ hsNormSq A * C ^ 2 := by
  rw [← hsNormSq_conjTranspose (A * B), Matrix.conjTranspose_mul, mul_comm]
  simpa [hsNormSq_conjTranspose] using
    hsNormSq_mul_le_opNormSq_mul_hsNormSq (A := Bᴴ) (B := Aᴴ) (opNormLe_conjTranspose hB)
lemma norm_trace_mul_le_hsNorm (A : Matrix n m ℂ) (B : Matrix m n ℂ) :
    ‖Matrix.trace (A * B)‖ ≤ hsNorm A * hsNorm B := by
  have h1 : ‖Matrix.trace (A * B)‖ ≤ ∑ p : n × m, ‖A p.1 p.2‖ * ‖B p.2 p.1‖ := by
    rw [Fintype.sum_prod_type, Matrix.trace]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    simp only [Matrix.diag, Matrix.mul_apply]
    exact (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun _ _ => by simp))
  have h2 : (∑ p : n × m, ‖A p.1 p.2‖ * ‖B p.2 p.1‖) ^ 2 ≤ hsNormSq A * hsNormSq B := by
    have hcs := real_sum_mul_sq_le (Finset.univ : Finset (n × m)) (fun p => ‖A p.1 p.2‖) (fun p => ‖B p.2 p.1‖)
    have hA : ∑ p : n × m, ‖A p.1 p.2‖ ^ 2 = hsNormSq A := by rw [Fintype.sum_prod_type]; rfl
    have hB : ∑ p : n × m, ‖B p.2 p.1‖ ^ 2 = hsNormSq B := by rw [Fintype.sum_prod_type, Finset.sum_comm]; rfl
    rwa [hA, hB] at hcs
  rw [hsNorm, hsNorm, ← Real.sqrt_mul (hsNormSq_nonneg A)]
  exact h1.trans (Real.le_sqrt_of_sq_le h2)

/-! ### Hermitian Spectral Toolkit, Eigenvalue Counting, and Trace Norm Duality -/
section SpectralToolkit
variable [DecidableEq n]
omit [DecidableEq n] in
lemma card_filter_lt_add_ge (f : n → ℝ) (c : ℝ) :
    (Finset.univ.filter (fun i => f i < c)).card + (Finset.univ.filter (fun i => c ≤ f i)).card = Fintype.card n := by
  have hneg : Finset.univ.filter (fun i => ¬ f i < c) = Finset.univ.filter (fun i => c ≤ f i) := by ext i; simp [not_lt]
  simpa [hneg] using Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset n)) (p := fun i => f i < c)
lemma trace_eq_sum_eigenvectorBasis {H : Matrix n n ℂ} (hH : H.IsHermitian) (M : Matrix n n ℂ) :
    Matrix.trace M = ∑ j : n, cInner (⇑(hH.eigenvectorBasis j)) (M *ᵥ ⇑(hH.eigenvectorBasis j)) := by
  let U : Matrix n n ℂ := hH.eigenvectorUnitary
  have hUU : U * Uᴴ = 1 := Unitary.coe_mul_star_self hH.eigenvectorUnitary
  have htr : Matrix.trace M = Matrix.trace (Uᴴ * M * U) := by rw [Matrix.trace_mul_cycle, hUU, Matrix.one_mul]
  rw [htr, Matrix.trace]; refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, cInner, Matrix.mulVec,
    dotProduct, Finset.mul_sum, Finset.sum_mul, U, Matrix.IsHermitian.eigenvectorUnitary_apply]
  rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
lemma hsNormSq_eq_sum_eigenvectorBasis {H : Matrix n n ℂ} (hH : H.IsHermitian) (A : Matrix m n ℂ) :
    hsNormSq A = ∑ j : n, vecNormSq (A *ᵥ ⇑(hH.eigenvectorBasis j)) := by
  rw [hsNormSq_eq_trace_conjTranspose_mul, trace_eq_sum_eigenvectorBasis hH, Complex.re_sum]
  exact Finset.sum_congr rfl fun j _ => by
    rw [← Matrix.mulVec_mulVec, cInner_mulVec_right, Matrix.conjTranspose_conjTranspose, cInner_self_re]
lemma cInner_eigenvectorBasis {H : Matrix n n ℂ} (hH : H.IsHermitian) (i j : n) :
    cInner (⇑(hH.eigenvectorBasis i)) (⇑(hH.eigenvectorBasis j)) = if i = j then 1 else 0 := by
  have horth := hH.eigenvectorBasis.orthonormal
  rw [show cInner (⇑(hH.eigenvectorBasis i)) (⇑(hH.eigenvectorBasis j)) =
      @inner ℂ (EuclideanSpace ℂ n) _ (hH.eigenvectorBasis i) (hH.eigenvectorBasis j) by
    simp [cInner, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]]
  by_cases hij : i = j
  · subst hij; simp [horth.1 i]
  · simp [hij, horth.2 hij]
lemma vecNormSq_eigenvectorBasis {H : Matrix n n ℂ} (hH : H.IsHermitian) (i : n) :
    vecNormSq (⇑(hH.eigenvectorBasis i)) = 1 := by
  have h := cInner_eigenvectorBasis hH i i; simp only [↓reduceIte] at h; rw [← cInner_self_re, h, Complex.one_re]
lemma vecNorm_eigenvectorBasis {H : Matrix n n ℂ} (hH : H.IsHermitian) (i : n) :
    vecNorm (⇑(hH.eigenvectorBasis i)) = 1 := by rw [vecNorm, vecNormSq_eigenvectorBasis, Real.sqrt_one]
lemma mulVec_eigenvectorBasis_csmul {H : Matrix n n ℂ} (hH : H.IsHermitian) (j : n) :
    H *ᵥ ⇑(hH.eigenvectorBasis j) = (hH.eigenvalues j : ℂ) • ⇑(hH.eigenvectorBasis j) := by
  rw [hH.mulVec_eigenvectorBasis j]; funext a; simp [Complex.real_smul]
lemma vecNormSq_mulVec_eigenvectorBasis_gram (L : Matrix m n ℂ) (j : n) :
    vecNormSq (L *ᵥ ⇑((Matrix.isHermitian_conjTranspose_mul_self L).eigenvectorBasis j)) =
      (Matrix.isHermitian_conjTranspose_mul_self L).eigenvalues j := by
  let hLL := Matrix.isHermitian_conjTranspose_mul_self L
  rw [← cInner_self_re, cInner_mulVec_left, Matrix.mulVec_mulVec, mulVec_eigenvectorBasis_csmul hLL j,
    cInner_smul_right, cInner_self, vecNormSq_eigenvectorBasis hLL j]; simp
lemma vecNorm_mulVec_eigenvectorBasis_gram (L : Matrix m n ℂ) (j : n) :
    vecNorm (L *ᵥ ⇑((Matrix.isHermitian_conjTranspose_mul_self L).eigenvectorBasis j)) =
      Real.sqrt ((Matrix.isHermitian_conjTranspose_mul_self L).eigenvalues j) := by
  rw [vecNorm, vecNormSq_mulVec_eigenvectorBasis_gram]
lemma cInner_linearComb_eigenvectorBasis {H : Matrix n n ℂ} (hH : H.IsHermitian) (α β : n → ℂ) :
    cInner (∑ i : n, α i • ⇑(hH.eigenvectorBasis i)) (∑ j : n, β j • ⇑(hH.eigenvectorBasis j)) =
      ∑ i : n, star (α i) * β i := by
  rw [cInner_sum_left]; exact Finset.sum_congr rfl fun i _ => by
    rw [cInner_smul_left, cInner_sum_right]; simp [cInner_smul_right, cInner_eigenvectorBasis]
lemma vecNormSq_linearComb_eigenvectorBasis {H : Matrix n n ℂ} (hH : H.IsHermitian) (α : n → ℂ) :
    vecNormSq (∑ i : n, α i • ⇑(hH.eigenvectorBasis i)) = ∑ i : n, ‖α i‖ ^ 2 := by
  rw [← cInner_self_re, cInner_linearComb_eigenvectorBasis, Complex.re_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
lemma hermitian_quadForm_linearComb {H : Matrix n n ℂ} (hH : H.IsHermitian) (α : n → ℂ) :
    (cInner (∑ i : n, α i • ⇑(hH.eigenvectorBasis i)) (H *ᵥ (∑ i : n, α i • ⇑(hH.eigenvectorBasis i)))).re =
      ∑ i : n, hH.eigenvalues i * ‖α i‖ ^ 2 := by
  have hmul : H *ᵥ (∑ i : n, α i • ⇑(hH.eigenvectorBasis i)) = ∑ i : n, (α i * (hH.eigenvalues i : ℂ)) • ⇑(hH.eigenvectorBasis i) := by
    rw [mulVec_sum]; exact Finset.sum_congr rfl fun i _ => by rw [Matrix.mulVec_smul, mulVec_eigenvectorBasis_csmul hH i, smul_smul]
  rw [hmul, cInner_linearComb_eigenvectorBasis, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [show star (α i) * (α i * (hH.eigenvalues i : ℂ)) = ((‖α i‖ ^ 2 * hH.eigenvalues i : ℝ) : ℂ) by
    rw [← mul_assoc, Complex.star_def, Complex.conj_mul']; push_cast; ring, Complex.ofReal_re, mul_comm]
lemma linearIndependent_eigenvectorBasis {H : Matrix n n ℂ} (hH : H.IsHermitian) :
    LinearIndependent ℂ (fun i : n => (⇑(hH.eigenvectorBasis i) : n → ℂ)) := by
  rw [Fintype.linearIndependent_iff]; intro α hα i
  have hsq := vecNormSq_linearComb_eigenvectorBasis hH α; rw [hα, vecNormSq_zero] at hsq
  have hle := Finset.single_le_sum (f := fun j => ‖α j‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp (by linarith [sq_nonneg ‖α i‖]))
lemma eq_sum_eigenvectorBasis {H : Matrix n n ℂ} (hH : H.IsHermitian) (x : n → ℂ) :
    x = ∑ i : n, cInner (⇑(hH.eigenvectorBasis i)) x • ⇑(hH.eigenvectorBasis i) := by
  let b := hH.eigenvectorBasis; funext a
  have hrepr : ∀ i : n, b.repr (WithLp.toLp 2 x) i = cInner (⇑(b i)) x := fun i => by
    rw [OrthonormalBasis.repr_apply_apply]; simp [cInner, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]
  simpa [hrepr, Finset.sum_apply] using (congrArg (fun (y : EuclideanSpace ℂ n) => y.ofLp a) (b.sum_repr (WithLp.toLp 2 x))).symm
def eigSubspace {H : Matrix n n ℂ} (hH : H.IsHermitian) (S : Finset n) : Submodule ℂ (n → ℂ) :=
  Submodule.span ℂ ((fun i => (⇑(hH.eigenvectorBasis i) : n → ℂ)) '' (S : Set n))
lemma finrank_eigSubspace {H : Matrix n n ℂ} (hH : H.IsHermitian) (S : Finset n) :
    Module.finrank ℂ (eigSubspace hH S) = S.card := by
  unfold eigSubspace
  have hlin : LinearIndependent ℂ (fun i : S => (⇑(hH.eigenvectorBasis i.1) : n → ℂ)) :=
    (linearIndependent_eigenvectorBasis hH).comp (fun i : S => i.1) Subtype.val_injective
  rw [show (fun i => (⇑(hH.eigenvectorBasis i) : n → ℂ)) '' (S : Set n) =
      Set.range (fun i : S => (⇑(hH.eigenvectorBasis i.1) : n → ℂ)) by ext v; simp,
    finrank_span_eq_card hlin, Fintype.card_coe]
lemma mem_eigSubspace_iff {H : Matrix n n ℂ} (hH : H.IsHermitian) (S : Finset n) (x : n → ℂ) :
    x ∈ eigSubspace hH S ↔ ∃ α : n → ℂ, (∀ i, i ∉ S → α i = 0) ∧ x = ∑ i : n, α i • ⇑(hH.eigenvectorBasis i) := by
  constructor
  · intro hx; rw [eigSubspace, Set.image_eq_range, Submodule.mem_span_range_iff_exists_fun] at hx
    rcases hx with ⟨c, rfl⟩
    refine ⟨fun i => if hi : i ∈ S then c ⟨i, hi⟩ else 0, fun i hi => by simp [hi], ?_⟩
    symm; rw [← Finset.sum_subset (Finset.subset_univ S)]
    · rw [← Finset.sum_attach S]; exact Finset.sum_congr rfl fun i _ => by simp [i.2]
    · intro i _ hi; simp [hi]
  · rintro ⟨α, hα, rfl⟩; refine Submodule.sum_mem _ fun i _ => ?_
    by_cases hi : i ∈ S
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, hi, rfl⟩)
    · rw [hα i hi, zero_smul]; exact Submodule.zero_mem _
lemma quadForm_ge_on_eigSubspace {H : Matrix n n ℂ} (hH : H.IsHermitian) (c : ℝ)
    {x : n → ℂ} (hx : x ∈ eigSubspace hH (Finset.univ.filter (fun i => c ≤ hH.eigenvalues i))) :
    c * vecNormSq x ≤ (cInner x (H *ᵥ x)).re := by
  rcases (mem_eigSubspace_iff hH _ x).mp hx with ⟨α, hα, rfl⟩
  rw [vecNormSq_linearComb_eigenvectorBasis, hermitian_quadForm_linearComb, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  by_cases hi : c ≤ hH.eigenvalues i
  · exact mul_le_mul_of_nonneg_right hi (sq_nonneg _)
  · simp [hα i (by simp [hi])]
lemma quadForm_lt_on_eigSubspace {H : Matrix n n ℂ} (hH : H.IsHermitian) (c : ℝ)
    {x : n → ℂ} (hx : x ∈ eigSubspace hH (Finset.univ.filter (fun i => hH.eigenvalues i < c))) (hne : x ≠ 0) :
    (cInner x (H *ᵥ x)).re < c * vecNormSq x := by
  rcases (mem_eigSubspace_iff hH _ x).mp hx with ⟨α, hα, rfl⟩
  rw [vecNormSq_linearComb_eigenvectorBasis, hermitian_quadForm_linearComb, Finset.mul_sum]
  have ⟨i₀, hi₀⟩ : ∃ i : n, α i ≠ 0 := by by_contra hall; push Not at hall; exact hne (by simp [hall])
  have hi₀_lt : hH.eigenvalues i₀ < c := by by_contra hge; exact hi₀ (hα i₀ (by simp [hge]))
  refine Finset.sum_lt_sum (fun i _ => ?_) ⟨i₀, Finset.mem_univ i₀, mul_lt_mul_of_pos_right hi₀_lt (sq_pos_of_pos (norm_pos_iff.mpr hi₀))⟩
  by_cases hi : hH.eigenvalues i < c
  · exact mul_le_mul_of_nonneg_right hi.le (sq_nonneg _)
  · simp [hα i (by simp [hi])]
/-- Master variational dimension bound: any subspace with `⟨x, H x⟩ ≥ c ‖x‖²` has `finrank ≤ eigCount c hH`. -/
lemma finrank_le_eigCount {H : Matrix n n ℂ} (hH : H.IsHermitian) (c : ℝ)
    (V : Submodule ℂ (n → ℂ)) (hV : ∀ x ∈ V, c * vecNormSq x ≤ (cInner x (H *ᵥ x)).re) :
    Module.finrank ℂ V ≤ eigCount c hH := by
  let S_lo := Finset.univ.filter (fun i => hH.eigenvalues i < c)
  have hdisj : V ⊓ eigSubspace hH S_lo = ⊥ := by
    rw [Submodule.eq_bot_iff]; intro x ⟨hxV, hxW⟩; by_contra hne
    linarith [hV x hxV, quadForm_lt_on_eigSubspace hH c hxW hne]
  have hmod := Submodule.finrank_sup_add_finrank_inf_eq V (eigSubspace hH S_lo)
  rw [hdisj, finrank_bot, add_zero, finrank_eigSubspace] at hmod
  have hle : Module.finrank ℂ (V ⊔ eigSubspace hH S_lo : Submodule ℂ (n → ℂ)) ≤ Fintype.card n := by
    simpa [Module.finrank_pi] using Submodule.finrank_le (V ⊔ eigSubspace hH S_lo : Submodule ℂ (n → ℂ))
  have hcard : S_lo.card + eigCount c hH = Fintype.card n := card_filter_lt_add_ge hH.eigenvalues c; omega
/-- Monotonicity of eigenvalue counts in the Loewner order. -/
lemma eigCount_mono_loewner {A B : Matrix n n ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian)
    (c : ℝ) (hAB : ∀ x : n → ℂ, (cInner x (A *ᵥ x)).re ≤ (cInner x (B *ᵥ x)).re) :
    eigCount c hA ≤ eigCount c hB := by
  let S_hi := Finset.univ.filter (fun i => c ≤ hA.eigenvalues i)
  have hcard : Module.finrank ℂ (eigSubspace hA S_hi) = eigCount c hA := finrank_eigSubspace hA S_hi
  rw [← hcard]
  exact finrank_le_eigCount hB c (eigSubspace hA S_hi) fun x hx => (quadForm_ge_on_eigSubspace hA c hx).trans (hAB x)
/-- Two-matrix Weyl eigenvalue counting inequality `N_{c₁ + c₂}(A + B) ≤ N_{c₁}(A) + N_{c₂}(B)`. -/
lemma eigCount_add_le {A B : Matrix n n ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian) (c₁ c₂ : ℝ) :
    eigCount (c₁ + c₂) (hA.add hB) ≤ eigCount c₁ hA + eigCount c₂ hB := by
  let V := eigSubspace (hA.add hB) (Finset.univ.filter (fun i => c₁ + c₂ ≤ (hA.add hB).eigenvalues i))
  let W₁ := eigSubspace hA (Finset.univ.filter (fun i => hA.eigenvalues i < c₁))
  let W₂ := eigSubspace hB (Finset.univ.filter (fun i => hB.eigenvalues i < c₂))
  have hdisj : V ⊓ (W₁ ⊓ W₂) = ⊥ := by
    rw [Submodule.eq_bot_iff]; intro x ⟨hxV, hx1, hx2⟩; by_contra hne
    have hadd : (cInner x ((A + B) *ᵥ x)).re = (cInner x (A *ᵥ x)).re + (cInner x (B *ᵥ x)).re := by
      rw [Matrix.add_mulVec, cInner_add_right, Complex.add_re]
    linarith [quadForm_ge_on_eigSubspace (hA.add hB) (c₁ + c₂) hxV,
      quadForm_lt_on_eigSubspace hA c₁ hx1 hne, quadForm_lt_on_eigSubspace hB c₂ hx2 hne]
  have hfin_le : ∀ W : Submodule ℂ (n → ℂ), Module.finrank ℂ W ≤ Fintype.card n := fun W => by
    simpa [Module.finrank_pi] using Submodule.finrank_le W
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq V (W₁ ⊓ W₂)
  rw [hdisj, finrank_bot, add_zero] at h1
  have h2 := Submodule.finrank_sup_add_finrank_inf_eq W₁ W₂
  have hV : Module.finrank ℂ V = eigCount (c₁ + c₂) (hA.add hB) := finrank_eigSubspace _ _
  have hW1 : Module.finrank ℂ W₁ + eigCount c₁ hA = Fintype.card n := by
    rw [finrank_eigSubspace]; exact card_filter_lt_add_ge hA.eigenvalues c₁
  have hW2 : Module.finrank ℂ W₂ + eigCount c₂ hB = Fintype.card n := by
    rw [finrank_eigSubspace]; exact card_filter_lt_add_ge hB.eigenvalues c₂
  have := hfin_le (V ⊔ (W₁ ⊓ W₂)); have := hfin_le (W₁ ⊔ W₂); omega
/-- Three-matrix Weyl eigenvalue counting inequality. -/
lemma eigCount_add3_le {A₁ A₂ A₃ : Matrix n n ℂ}
    (h1 : A₁.IsHermitian) (h2 : A₂.IsHermitian) (h3 : A₃.IsHermitian) (c₁ c₂ c₃ : ℝ) :
    eigCount (c₁ + c₂ + c₃) ((h1.add h2).add h3) ≤ eigCount c₁ h1 + eigCount c₂ h2 + eigCount c₃ h3 :=
  (eigCount_add_le (h1.add h2) h3 (c₁ + c₂) c₃).trans (Nat.add_le_add_right (eigCount_add_le h1 h2 c₁ c₂) _)
/-- Markov / trace upper bound on `eigCount c hA` for PSD Hermitian `A`. -/
lemma eigCount_le_trace_div {A : Matrix n n ℂ} (hA : A.PosSemidef) {c : ℝ} (hc : 0 < c) :
    (eigCount c hA.isHermitian : ℝ) ≤ (Matrix.trace A).re / c := by
  rw [le_div_iff₀ hc, hA.isHermitian.trace_eq_sum_eigenvalues, Complex.re_sum]
  let S := Finset.univ.filter (fun i => c ≤ hA.isHermitian.eigenvalues i)
  calc (eigCount c hA.isHermitian : ℝ) * c = ∑ _i ∈ S, c := by simp [eigCount, S]
    _ ≤ ∑ i ∈ S, hA.isHermitian.eigenvalues i := Finset.sum_le_sum fun i hi => (Finset.mem_filter.mp hi).2
    _ ≤ ∑ i : n, (hA.isHermitian.eigenvalues i : ℂ).re := by
        simpa using Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) fun i _ _ => hA.eigenvalues_nonneg i
/-- Pointwise Hilbert–Schmidt Chebyshev bound:
if `‖M‖_op ≤ δ` and `c > δ`, then `N_c(X) ≤ (c - δ)⁻² ‖X - M‖_HS²`. -/
lemma eigCount_le_hsNormSq_sub {X M : Matrix n n ℂ} (hX : X.IsHermitian)
    {c δ : ℝ} (hM : OpNormLe M δ) (hcd : δ < c) :
    (eigCount c hX : ℝ) ≤ (c - δ)⁻¹ ^ 2 * hsNormSq (X - M) := by
  have hpos : 0 < c - δ := sub_pos.mpr hcd
  rw [hsNormSq_eq_sum_eigenvectorBasis hX (X - M), inv_pow]
  let S := Finset.univ.filter (fun i => c ≤ hX.eigenvalues i)
  have hterm : ∀ i ∈ S, (c - δ) ^ 2 ≤ vecNormSq ((X - M) *ᵥ ⇑(hX.eigenvectorBasis i)) := fun i hi => by
    let u : n → ℂ := ⇑(hX.eigenvectorBasis i)
    have hu1 : vecNorm u = 1 := vecNorm_eigenvectorBasis hX i
    have hXu : (cInner u (X *ᵥ u)).re = hX.eigenvalues i := by
      rw [mulVec_eigenvectorBasis_csmul hX i, cInner_smul_right, cInner_self, vecNormSq_eigenvectorBasis hX i]; simp
    have hMu : (cInner u (M *ᵥ u)).re ≤ δ := by
      have := mul_le_mul_of_nonneg_left (hM.2 u) (vecNorm_nonneg u)
      calc (cInner u (M *ᵥ u)).re ≤ vecNorm u * vecNorm (M *ᵥ u) := (Complex.re_le_norm _).trans (norm_cInner_le _ _)
        _ ≤ δ := by rw [hu1] at this ⊢; linarith
    have hcs : (cInner u ((X - M) *ᵥ u)).re ≤ vecNorm ((X - M) *ᵥ u) := by
      simpa [hu1] using (Complex.re_le_norm _).trans (norm_cInner_le u ((X - M) *ᵥ u))
    have hsub : (cInner u ((X - M) *ᵥ u)).re = (cInner u (X *ᵥ u)).re - (cInner u (M *ᵥ u)).re := by
      rw [Matrix.sub_mulVec, cInner_sub_right, Complex.sub_re]
    have hsq := sq_le_sq' (by linarith [vecNorm_nonneg ((X - M) *ᵥ u)])
      (by linarith [(Finset.mem_filter.mp hi).2] : c - δ ≤ vecNorm ((X - M) *ᵥ u))
    rwa [vecNorm_sq] at hsq
  have hsum : (eigCount c hX : ℝ) * (c - δ) ^ 2 ≤ ∑ i : n, vecNormSq ((X - M) *ᵥ ⇑(hX.eigenvectorBasis i)) :=
    (by simp [eigCount, S] : (eigCount c hX : ℝ) * (c - δ) ^ 2 = ∑ _i ∈ S, (c - δ) ^ 2).trans_le
      ((Finset.sum_le_sum hterm).trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) fun _ _ _ => vecNormSq_nonneg _))
  rw [← div_eq_inv_mul, le_div_iff₀ (sq_pos_of_pos hpos)]; exact hsum
/-- Nonzero eigenvalue counting symmetry `N_c(Aᴴ A) = N_c(A Aᴴ)` for `c > 0`. -/
lemma eigCount_conjTranspose_mul_self_le [DecidableEq m] (A : Matrix m n ℂ) {c : ℝ} (hc : 0 < c) :
    eigCount c (Matrix.isHermitian_conjTranspose_mul_self A) ≤
      eigCount c (Matrix.isHermitian_mul_conjTranspose_self A) := by
  let hAA := Matrix.isHermitian_conjTranspose_mul_self A
  let S := Finset.univ.filter (fun i : n => c ≤ hAA.eigenvalues i)
  let f : S → (m → ℂ) := fun i => A *ᵥ ⇑(hAA.eigenvectorBasis i.1)
  have horth : ∀ i j : S, cInner (f i) (f j) = if i = j then (hAA.eigenvalues i.1 : ℂ) else 0 := fun i j => by
    simp only [f, cInner_mulVec_left, Matrix.mulVec_mulVec, mulVec_eigenvectorBasis_csmul hAA j.1,
      cInner_smul_right, cInner_eigenvectorBasis]
    by_cases hij : i = j
    · subst hij; simp
    · have hne : i.1 ≠ j.1 := fun h => hij (Subtype.ext h); simp [hij, hne]
  have hlin_comb : ∀ (β γ : S → ℂ),
      cInner (∑ i : S, β i • f i) (∑ j : S, γ j • f j) = ∑ i : S, star (β i) * γ i * (hAA.eigenvalues i.1 : ℂ) :=
    fun β γ => by
      rw [cInner_sum_left]; refine Finset.sum_congr rfl fun i _ => ?_
      rw [cInner_smul_left, cInner_sum_right]
      simp only [cInner_smul_right, horth, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]; ring
  have hlin : LinearIndependent ℂ f := by
    rw [Fintype.linearIndependent_iff]; intro α hα i
    have h0 : cInner (f i) (∑ j : S, α j • f j) = 0 := by rw [hα]; simp [cInner]
    rw [cInner_sum_right] at h0
    simp only [cInner_smul_right, horth, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] at h0
    exact (mul_eq_zero.mp h0).resolve_right
      (Complex.ofReal_ne_zero.mpr (ne_of_gt (hc.trans_le (Finset.mem_filter.mp i.2).2)))
  have hfin : Module.finrank ℂ (Submodule.span ℂ (Set.range f)) = eigCount c hAA := by
    rw [finrank_span_eq_card hlin, Fintype.card_coe]; rfl
  rw [← hfin]
  refine finrank_le_eigCount (Matrix.isHermitian_mul_conjTranspose_self A) c _ fun y hy => ?_
  rw [Submodule.mem_span_range_iff_exists_fun] at hy; rcases hy with ⟨α, rfl⟩
  have hmat : (A * Aᴴ) *ᵥ (∑ i : S, α i • f i) = ∑ i : S, (α i * (hAA.eigenvalues i.1 : ℂ)) • f i := by
    rw [mulVec_sum]; refine Finset.sum_congr rfl fun i _ => ?_
    change (A * Aᴴ) *ᵥ (α i • (A *ᵥ ⇑(hAA.eigenvectorBasis i.1))) = _
    rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.mul_assoc, ← Matrix.mulVec_mulVec,
      mulVec_eigenvectorBasis_csmul hAA i.1, Matrix.mulVec_smul, smul_smul]
  rw [← cInner_self_re, hmat, hlin_comb, hlin_comb, Complex.re_sum, Complex.re_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have h1 : (star (α i) * α i * (hAA.eigenvalues i.1 : ℂ)).re = ‖α i‖ ^ 2 * hAA.eigenvalues i.1 := by
    rw [Complex.star_def, Complex.conj_mul']; norm_cast
  have h2 : (star (α i) * (α i * (hAA.eigenvalues i.1 : ℂ)) * (hAA.eigenvalues i.1 : ℂ)).re =
      ‖α i‖ ^ 2 * hAA.eigenvalues i.1 * hAA.eigenvalues i.1 := by
    have : star (α i) * (α i * (hAA.eigenvalues i.1 : ℂ)) * (hAA.eigenvalues i.1 : ℂ) =
        ((‖α i‖ ^ 2 * hAA.eigenvalues i.1 * hAA.eigenvalues i.1 : ℝ) : ℂ) := by
      rw [← mul_assoc, Complex.star_def, Complex.conj_mul']; push_cast; ring
    rw [this, Complex.ofReal_re]
  rw [h1, h2]; nlinarith [mul_nonneg (sq_nonneg ‖α i‖) (hc.le.trans (Finset.mem_filter.mp i.2).2),
    (Finset.mem_filter.mp i.2).2]
lemma eigCount_conjTranspose_mul_self_eq [DecidableEq m] (A : Matrix m n ℂ) {c : ℝ} (hc : 0 < c) :
    eigCount c (Matrix.isHermitian_conjTranspose_mul_self A) =
      eigCount c (Matrix.isHermitian_mul_conjTranspose_self A) :=
  le_antisymm (eigCount_conjTranspose_mul_self_le A hc)
    (by simpa [Matrix.conjTranspose_conjTranspose] using eigCount_conjTranspose_mul_self_le Aᴴ hc)
lemma traceNorm_nonneg (L : Matrix m n ℂ) : 0 ≤ traceNorm L := Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _
/-- Trace duality upper bound: `‖Tr(W * L)‖ ≤ ‖L‖₁` for every contraction `W` (`‖W‖_op ≤ 1`). -/
lemma norm_trace_mul_le_traceNorm (W : Matrix n m ℂ) (L : Matrix m n ℂ) (hW : OpNormLe W 1) :
    ‖Matrix.trace (W * L)‖ ≤ traceNorm L := by
  let hLL := Matrix.isHermitian_conjTranspose_mul_self L
  rw [trace_eq_sum_eigenvectorBasis hLL (W * L)]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [← Matrix.mulVec_mulVec, cInner_mulVec_right]
  have hW1 : vecNorm (Wᴴ *ᵥ ⇑(hLL.eigenvectorBasis j)) ≤ 1 := by
    simpa [vecNorm_eigenvectorBasis hLL j] using (opNormLe_conjTranspose hW).2 (⇑(hLL.eigenvectorBasis j))
  have hcs := norm_cInner_le (Wᴴ *ᵥ ⇑(hLL.eigenvectorBasis j)) (L *ᵥ ⇑(hLL.eigenvectorBasis j))
  rw [vecNorm_mulVec_eigenvectorBasis_gram L j] at hcs
  exact hcs.trans (by nlinarith [Real.sqrt_nonneg (hLL.eigenvalues j)])
/-- Existence of a polar contraction `W₀` (`‖W₀‖_op ≤ 1`) achieving `Tr(W₀ * L) = ‖L‖₁`. -/
lemma exists_polar_contraction (L : Matrix m n ℂ) :
    ∃ W₀ : Matrix n m ℂ, OpNormLe W₀ 1 ∧ Matrix.trace (W₀ * L) = (traceNorm L : ℂ) := by
  let hLL := Matrix.isHermitian_conjTranspose_mul_self L
  let v : n → (n → ℂ) := fun j => ⇑(hLL.eigenvectorBasis j)
  let lam : n → ℝ := hLL.eigenvalues
  let s : n → ℝ := fun j => Real.sqrt (lam j)
  have hlam_nn : ∀ j, 0 ≤ lam j := Matrix.eigenvalues_conjTranspose_mul_self_nonneg L
  let u : n → (m → ℂ) := fun j => if lam j = 0 then 0 else ((s j)⁻¹ : ℂ) • (L *ᵥ v j)
  have hLv_inner : ∀ i j : n, cInner (L *ᵥ v i) (L *ᵥ v j) = if i = j then (lam j : ℂ) else 0 := fun i j => by
    rw [cInner_mulVec_left, Matrix.mulVec_mulVec, mulVec_eigenvectorBasis_csmul hLL j,
      cInner_smul_right, cInner_eigenvectorBasis]
    by_cases hij : i = j <;> simp [hij, lam]
  have hs_div : ∀ j, lam j ≠ 0 → ((s j)⁻¹ : ℂ) * (lam j : ℂ) = (s j : ℂ) := fun j hj => by
    have hs_pos : 0 < s j := Real.sqrt_pos.mpr (lt_of_le_of_ne (hlam_nn j) (Ne.symm hj))
    have hsq : (s j : ℂ) * (s j : ℂ) = (lam j : ℂ) := by norm_cast; exact Real.mul_self_sqrt (hlam_nn j)
    rw [← hsq]; field_simp [Complex.ofReal_ne_zero.mpr hs_pos.ne']
  have hu_inner : ∀ i j : n, cInner (u i) (u j) = if i = j ∧ lam j ≠ 0 then 1 else 0 := fun i j => by
    by_cases hi : lam i = 0
    · by_cases hij : i = j
      · subst hij; simp [u, hi, cInner]
      · simp [u, hi, hij, cInner]
    · by_cases hj : lam j = 0
      · simp [u, hi, hj, cInner]
      · simp only [u, hi, hj, ↓reduceIte, cInner_smul_left, cInner_smul_right, hLv_inner]
        by_cases hij : i = j
        · subst hij
          simp only [↓reduceIte, true_and, ne_eq, hi, not_false_eq_true, Complex.star_def, map_inv₀, Complex.conj_ofReal]
          rw [hs_div i hi]
          exact inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (lt_of_le_of_ne (hlam_nn i) (Ne.symm hi))).ne')
        · simp [hij]
  let W₀ : Matrix n m ℂ := fun a b => ∑ j : n, v j a * star (u j b)
  have hW₀_mulVec : ∀ x : m → ℂ, W₀ *ᵥ x = ∑ j : n, cInner (u j) x • v j := fun x => by
    funext a; simp only [Matrix.mulVec, dotProduct, W₀, cInner, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  refine ⟨W₀, ?_, ?_⟩
  · rw [opNormLe_iff_sq W₀ zero_le_one]; intro x
    rw [hW₀_mulVec x, vecNormSq_linearComb_eigenvectorBasis hLL, one_pow, one_mul]
    let y : m → ℂ := ∑ j : n, cInner (u j) x • u j
    have hxy : cInner y x = ∑ j : n, ((‖cInner (u j) x‖ ^ 2 : ℝ) : ℂ) := by
      rw [cInner_sum_left]; exact Finset.sum_congr rfl fun j _ => by
        rw [cInner_smul_left, Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
    have hyy : cInner y y = ∑ j : n, ((‖cInner (u j) x‖ ^ 2 : ℝ) : ℂ) := by
      rw [cInner_sum_left]; refine Finset.sum_congr rfl fun i _ => ?_
      rw [cInner_smul_left, cInner_sum_right]; simp only [cInner_smul_right, hu_inner]
      by_cases hi : lam i = 0
      · have hui : u i = 0 := by simp [u, hi]
        simp [hui, cInner]
      · have hsum_i : ∑ j : n, cInner (u j) x * (if i = j ∧ lam j ≠ 0 then (1 : ℂ) else 0) = cInner (u i) x := by
          have : ∀ j, cInner (u j) x * (if i = j ∧ lam j ≠ 0 then (1 : ℂ) else 0) = if j = i then cInner (u i) x else 0 := fun j => by
            by_cases hji : j = i
            · subst hji; simp [hi]
            · simp [hji, Ne.symm hji]
          simp [this]
        rw [hsum_i, Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
    have hexpand : vecNormSq (x - y) = vecNormSq x - ∑ j : n, ‖cInner (u j) x‖ ^ 2 := by
      rw [← cInner_self_re, cInner_sub_left, cInner_sub_right, cInner_sub_right]
      have hconj : (cInner x y).re = (cInner y x).re := by rw [← cInner_conj_symm, Complex.star_def, Complex.conj_re]
      simp only [Complex.sub_re, cInner_self_re, hconj, hxy, hyy, Complex.re_sum, Complex.ofReal_re]; ring
    linarith [vecNormSq_nonneg (x - y)]
  · rw [trace_eq_sum_eigenvectorBasis hLL (W₀ * L)]; unfold traceNorm; rw [Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Matrix.mulVec_mulVec, hW₀_mulVec, cInner_sum_right]
    have hterm : ∀ j : n, cInner (v k) (cInner (u j) (L *ᵥ v k) • v j) = if j = k then (s k : ℂ) else 0 := fun j => by
      rw [cInner_smul_right, cInner_eigenvectorBasis]
      by_cases hjk : j = k
      · subst hjk; simp only [↓reduceIte, mul_one]
        by_cases hj : lam j = 0
        · simp [u, s, hj, cInner]
        · simp only [u, hj, ↓reduceIte, cInner_smul_left, hLv_inner, Complex.star_def, map_inv₀, Complex.conj_ofReal]
          exact hs_div j hj
      · simp [hjk, Ne.symm hjk]
    change ∑ j : n, cInner (v k) (cInner (u j) (L *ᵥ v k) • v j) = (s k : ℂ); simp [hterm]
/-- Triangle inequality for the trace norm: `‖L₁ + L₂‖₁ ≤ ‖L₁‖₁ + ‖L₂‖₁`. -/
lemma traceNorm_add_le (L₁ L₂ : Matrix m n ℂ) : traceNorm (L₁ + L₂) ≤ traceNorm L₁ + traceNorm L₂ := by
  rcases exists_polar_contraction (L₁ + L₂) with ⟨W₀, hW₀, htr⟩
  rw [show traceNorm (L₁ + L₂) = ‖Matrix.trace (W₀ * (L₁ + L₂))‖ by rw [htr, Complex.norm_of_nonneg (traceNorm_nonneg _)],
    Matrix.mul_add, Matrix.trace_add]
  exact (norm_add_le _ _).trans (add_le_add (norm_trace_mul_le_traceNorm W₀ L₁ hW₀) (norm_trace_mul_le_traceNorm W₀ L₂ hW₀))
lemma traceNorm_smul_le (c : ℂ) (L : Matrix m n ℂ) : traceNorm (c • L) ≤ ‖c‖ * traceNorm L := by
  rcases exists_polar_contraction (c • L) with ⟨W₀, hW₀, htr⟩
  rw [show traceNorm (c • L) = ‖Matrix.trace (W₀ * (c • L))‖ by rw [htr, Complex.norm_of_nonneg (traceNorm_nonneg _)],
    Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, norm_mul]
  exact mul_le_mul_of_nonneg_left (norm_trace_mul_le_traceNorm W₀ L hW₀) (norm_nonneg c)
/-- Cauchy–Schwarz / Schatten-2 product bound: `‖A * B‖₁ ≤ ‖A‖_HS ‖B‖_HS`. -/
lemma traceNorm_mul_le_hsNorm [DecidableEq k] (A : Matrix m k ℂ) (B : Matrix k n ℂ) :
    traceNorm (A * B) ≤ hsNorm A * hsNorm B := by
  rcases exists_polar_contraction (A * B) with ⟨W₀, hW₀, htr⟩
  rw [show traceNorm (A * B) = ‖Matrix.trace ((W₀ * A) * B)‖ by rw [Matrix.mul_assoc, htr, Complex.norm_of_nonneg (traceNorm_nonneg _)]]
  exact (norm_trace_mul_le_hsNorm _ _).trans (by
    simpa using mul_le_mul_of_nonneg_right (hsNorm_mul_le_opNorm_mul_hsNorm hW₀) (hsNorm_nonneg B))
lemma card_pos_gram_eigs_le_of_ker_codim (L : Matrix m n ℂ) {r : ℕ}
    (W : Submodule ℂ (n → ℂ)) (hker : ∀ x ∈ W, L *ᵥ x = 0)
    (hcodim : Fintype.card n ≤ Module.finrank ℂ W + r) :
    (Finset.univ.filter (fun j : n => 0 < (Matrix.isHermitian_conjTranspose_mul_self L).eigenvalues j)).card ≤ r := by
  let hLL := Matrix.isHermitian_conjTranspose_mul_self L
  let S_pos := Finset.univ.filter (fun j : n => 0 < hLL.eigenvalues j)
  let V_pos := eigSubspace hLL S_pos
  have hdisj : V_pos ⊓ W = ⊥ := by
    rw [Submodule.eq_bot_iff]; intro x ⟨hxV, hxW⟩; by_contra hne
    rcases (mem_eigSubspace_iff hLL S_pos x).mp hxV with ⟨α, hα, rfl⟩
    have h0 : ∑ i : n, hLL.eigenvalues i * ‖α i‖ ^ 2 = 0 := by
      rw [← hermitian_quadForm_linearComb, ← Matrix.mulVec_mulVec, ← cInner_mulVec_left, cInner_self_re, hker _ hxW, vecNormSq_zero]
    have ⟨i₀, hi₀⟩ : ∃ i : n, α i ≠ 0 := by by_contra h; push Not at h; exact hne (by simp [h])
    have hi₀_pos : 0 < hLL.eigenvalues i₀ := by by_contra hle; exact hi₀ (hα i₀ (by simp [S_pos, hle]))
    have hpos : 0 < ∑ i : n, hLL.eigenvalues i * ‖α i‖ ^ 2 :=
      Finset.sum_pos' (fun i _ => mul_nonneg (Matrix.eigenvalues_conjTranspose_mul_self_nonneg L i) (sq_nonneg _))
        ⟨i₀, Finset.mem_univ i₀, mul_pos hi₀_pos (sq_pos_of_pos (norm_pos_iff.mpr hi₀))⟩
    linarith
  have hmod := Submodule.finrank_sup_add_finrank_inf_eq V_pos W; rw [hdisj, finrank_bot, add_zero] at hmod
  have hle : Module.finrank ℂ (V_pos ⊔ W : Submodule ℂ (n → ℂ)) ≤ Fintype.card n := by
    simpa [Module.finrank_pi] using Submodule.finrank_le (V_pos ⊔ W : Submodule ℂ (n → ℂ))
  have hV : Module.finrank ℂ V_pos = S_pos.card := finrank_eigSubspace hLL S_pos
  change S_pos.card ≤ r; omega
/-- Rank-times-operator-norm bound for the trace norm (`‖L‖₁ ≤ r * C`). -/
lemma traceNorm_le_of_ker_codim (L : Matrix m n ℂ) {C : ℝ} (hL : OpNormLe L C)
    {r : ℕ} (W : Submodule ℂ (n → ℂ)) (hker : ∀ x ∈ W, L *ᵥ x = 0)
    (hcodim : Fintype.card n ≤ Module.finrank ℂ W + r) : traceNorm L ≤ (r : ℝ) * C := by
  let hLL := Matrix.isHermitian_conjTranspose_mul_self L
  let S_pos := Finset.univ.filter (fun j : n => 0 < hLL.eigenvalues j)
  have hsum : traceNorm L = ∑ j ∈ S_pos, Real.sqrt (hLL.eigenvalues j) :=
    (Finset.sum_subset (Finset.subset_univ S_pos) fun j _ hj => by
      simp [le_antisymm (by simpa [S_pos] using hj) (Matrix.eigenvalues_conjTranspose_mul_self_nonneg L j)]).symm
  rw [hsum]
  calc ∑ j ∈ S_pos, Real.sqrt (hLL.eigenvalues j)
      ≤ ∑ _j ∈ S_pos, C := Finset.sum_le_sum fun j _ => by
        rw [← vecNorm_mulVec_eigenvectorBasis_gram L j]
        simpa [vecNorm_eigenvectorBasis hLL j] using hL.2 (⇑(hLL.eigenvectorBasis j))
    _ ≤ (r : ℝ) * C := by
        simpa using mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_pos_gram_eigs_le_of_ker_codim L W hker hcodim)) hL.1
/-- Rank-times-operator-norm bound for Hilbert–Schmidt norm (`‖L‖_HS² ≤ r * C²`). -/
lemma hsNormSq_le_of_ker_codim (L : Matrix m n ℂ) {C : ℝ} (hL : OpNormLe L C)
    {r : ℕ} (W : Submodule ℂ (n → ℂ)) (hker : ∀ x ∈ W, L *ᵥ x = 0)
    (hcodim : Fintype.card n ≤ Module.finrank ℂ W + r) : hsNormSq L ≤ (r : ℝ) * C ^ 2 := by
  let hLL := Matrix.isHermitian_conjTranspose_mul_self L
  let S_pos := Finset.univ.filter (fun j : n => 0 < hLL.eigenvalues j)
  rw [hsNormSq_eq_sum_eigenvectorBasis hLL L, ← Finset.sum_subset (Finset.subset_univ S_pos) fun j _ hj => by
    rw [vecNormSq_mulVec_eigenvectorBasis_gram]
    exact le_antisymm (by simpa [S_pos] using hj) (Matrix.eigenvalues_conjTranspose_mul_self_nonneg L j)]
  calc ∑ j ∈ S_pos, vecNormSq (L *ᵥ ⇑(hLL.eigenvectorBasis j))
      ≤ ∑ _j ∈ S_pos, C ^ 2 := Finset.sum_le_sum fun j _ => by
        simpa [vecNormSq_eigenvectorBasis hLL j] using (opNormLe_iff_sq L hL.1).mp hL (⇑(hLL.eigenvectorBasis j))
    _ ≤ (r : ℝ) * C ^ 2 := by
        simpa using mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_pos_gram_eigs_le_of_ker_codim L W hker hcodim)) (sq_nonneg C)
/-- Exact singular-value threshold splitting of an invertible matrix `Y⁻¹` at threshold `1/2`:
`Y⁻¹ = Y_hi + Y_lo` with `‖Y_hi‖_op ≤ 2` and `Y_lo` vanishing on a subspace `W_hi` of
codimension `≤ #{j : λ_j(Yᴴ Y) < 1/4}`. -/
lemma exists_inv_svd_split {B : Type*} [Fintype B] [DecidableEq B]
    (Y Yinv : Matrix B B ℂ) (hYY : Y * Yinv = 1) (hYinvY : Yinv * Y = 1) :
    ∃ (Y_hi Y_lo : Matrix B B ℂ) (W_hi : Submodule ℂ (B → ℂ)),
      Yinv = Y_hi + Y_lo ∧ OpNormLe Y_hi 2 ∧ (∀ x ∈ W_hi, Y_lo *ᵥ x = 0) ∧
      Fintype.card B ≤ Module.finrank ℂ W_hi +
        (Finset.univ.filter (fun j : B => (Matrix.isHermitian_conjTranspose_mul_self Y).eigenvalues j < (1 / 4 : ℝ))).card := by
  let hYY' := Matrix.isHermitian_conjTranspose_mul_self Y
  let S_hi := Finset.univ.filter (fun j : B => (1 / 4 : ℝ) ≤ hYY'.eigenvalues j)
  let S_lo := Finset.univ.filter (fun j : B => hYY'.eigenvalues j < (1 / 4 : ℝ))
  let U : Matrix B B ℂ := hYY'.eigenvectorUnitary
  let P_hi : Matrix B B ℂ := U * projMat S_hi * Uᴴ
  let P_lo : Matrix B B ℂ := U * projMat S_lo * Uᴴ
  have hPact : ∀ (S : Finset B) (j : B), (U * projMat S * Uᴴ) *ᵥ ⇑(hYY'.eigenvectorBasis j) =
      if j ∈ S then ⇑(hYY'.eigenvectorBasis j) else 0 := fun S j => by
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      show Uᴴ *ᵥ ⇑(hYY'.eigenvectorBasis j) = Pi.single j 1 from hYY'.star_eigenvectorUnitary_mulVec j]
    by_cases hj : j ∈ S
    · have hd : projMat S *ᵥ Pi.single j (1 : ℂ) = Pi.single j 1 := by ext a; by_cases ha : a = j <;> simp [projMat, ha, hj]
      rw [hd]; simp only [hj, ↓reduceIte]; exact hYY'.eigenvectorUnitary_mulVec j
    · have hd : projMat S *ᵥ Pi.single j (1 : ℂ) = 0 := by ext a; by_cases ha : a = j <;> simp [projMat, ha, hj]
      simp [hd, hj]
  have hPsum : P_hi + P_lo = 1 := by
    have hdiag : projMat S_hi + projMat S_lo = (1 : Matrix B B ℂ) := by
      ext i j; by_cases hij : i = j
      · subst hij; simp only [Matrix.add_apply, projMat, Matrix.diagonal_apply_eq, Matrix.one_apply_eq]
        by_cases hlt : hYY'.eigenvalues i < (1 / 4 : ℝ)
        · have h1 : i ∉ S_hi := by simp only [S_hi, Finset.mem_filter, Finset.mem_univ, true_and]; linarith
          have h2 : i ∈ S_lo := by simp only [S_lo, Finset.mem_filter, Finset.mem_univ, true_and]; exact hlt
          simp [h1, h2]
        · have h1 : i ∈ S_hi := by simp only [S_hi, Finset.mem_filter, Finset.mem_univ, true_and]; linarith
          have h2 : i ∉ S_lo := by simp only [S_lo, Finset.mem_filter, Finset.mem_univ, true_and]; exact hlt
          simp [h1, h2]
      · simp [projMat, hij]
    have hUU : U * Uᴴ = 1 := Unitary.coe_mul_star_self hYY'.eigenvectorUnitary
    rw [show P_hi + P_lo = U * (projMat S_hi + projMat S_lo) * Uᴴ by simp [P_hi, P_lo, Matrix.mul_add, Matrix.add_mul],
      hdiag, Matrix.mul_one, hUU]
  let f_hi : S_hi → (B → ℂ) := fun j => Y *ᵥ ⇑(hYY'.eigenvectorBasis j.1)
  have hlin_hi : LinearIndependent ℂ f_hi :=
    ((linearIndependent_eigenvectorBasis hYY').comp (fun j : S_hi => j.1) Subtype.val_injective).map'
      (Matrix.mulVecLin Y) (LinearMap.ker_eq_bot.mpr fun x₁ x₂ h => by
        simpa [Matrix.mulVec_mulVec, hYinvY] using congrArg (fun z => Yinv *ᵥ z) h)
  refine ⟨P_hi * Yinv, P_lo * Yinv, Submodule.span ℂ (Set.range f_hi),
    by rw [← Matrix.add_mul, hPsum, Matrix.one_mul], ?_, ?_, ?_⟩
  · rw [opNormLe_iff_sq (P_hi * Yinv) (by norm_num)]; intro w
    let z := Yinv *ᵥ w
    let α : B → ℂ := fun j => cInner (⇑(hYY'.eigenvectorBasis j)) z
    have hz : z = ∑ j : B, α j • ⇑(hYY'.eigenvectorBasis j) := eq_sum_eigenvectorBasis hYY' z
    have hY_hi_w : (P_hi * Yinv) *ᵥ w = ∑ j : B, (if j ∈ S_hi then α j else 0) • ⇑(hYY'.eigenvectorBasis j) := by
      rw [← Matrix.mulVec_mulVec, show Yinv *ᵥ w = z from rfl, hz, mulVec_sum]
      refine Finset.sum_congr rfl fun j _ => by rw [Matrix.mulVec_smul, hPact S_hi j]; by_cases hj : j ∈ S_hi <;> simp [hj]
    have hnorm_lhs : vecNormSq ((P_hi * Yinv) *ᵥ w) = ∑ j ∈ S_hi, ‖α j‖ ^ 2 := by
      rw [hY_hi_w, vecNormSq_linearComb_eigenvectorBasis hYY', ← Finset.sum_subset (Finset.subset_univ S_hi)]
      · exact Finset.sum_congr rfl fun j hj => by simp [hj]
      · intro j _ hj; simp [hj]
    have hnorm_w : vecNormSq w = ∑ j : B, hYY'.eigenvalues j * ‖α j‖ ^ 2 := by
      rw [show w = Y *ᵥ z by simp [z, Matrix.mulVec_mulVec, hYY], ← cInner_self_re,
        cInner_mulVec_left, Matrix.mulVec_mulVec, hz, hermitian_quadForm_linearComb]
    rw [hnorm_lhs, hnorm_w]
    have hle : ∑ j ∈ S_hi, ‖α j‖ ^ 2 ≤ 4 * ∑ j ∈ S_hi, hYY'.eigenvalues j * ‖α j‖ ^ 2 := by
      rw [Finset.mul_sum]; exact Finset.sum_le_sum fun j hj => by nlinarith [(Finset.mem_filter.mp hj).2, sq_nonneg ‖α j‖]
    have hsub := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S_hi) fun j _ _ =>
      mul_nonneg (Matrix.eigenvalues_conjTranspose_mul_self_nonneg Y j) (sq_nonneg ‖α j‖)
    nlinarith
  · intro x hx; rw [Submodule.mem_span_range_iff_exists_fun] at hx; rcases hx with ⟨c, rfl⟩
    rw [mulVec_sum]; refine Finset.sum_eq_zero fun j _ => ?_
    rw [Matrix.mulVec_smul]
    have hnotlo : j.1 ∉ S_lo := by simp only [S_lo, Finset.mem_filter, Finset.mem_univ, true_and]; linarith [(Finset.mem_filter.mp j.2).2]
    have hstep : (P_lo * Yinv) *ᵥ f_hi j = 0 := by
      change (P_lo * Yinv) *ᵥ (Y *ᵥ ⇑(hYY'.eigenvectorBasis j.1)) = 0
      rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, hYinvY, Matrix.mul_one, hPact S_lo j.1]
      simp only [hnotlo, ↓reduceIte]
    rw [hstep, smul_zero]
  · rw [finrank_span_eq_card hlin_hi, Fintype.card_coe]
    have hpart := card_filter_lt_add_ge hYY'.eigenvalues (1 / 4 : ℝ)
    change Fintype.card B ≤ S_hi.card + S_lo.card; change S_lo.card + S_hi.card = Fintype.card B at hpart; omega
end SpectralToolkit
end MatrixCore

/-! ## Section 1: Shift-Injectivity & `ℓ²` Column Propagation
 -/
section ShiftPropagation

abbrev Site3 := ℤ × ℤ × ℤ
abbrev Torus3 (L : ℕ) := ZMod L × ZMod L × ZMod L
def stepZ3 : Fin 6 → Site3
  | 0 => (1, 0, 0) | 1 => (2, 0, 0) | 2 => (1, 1, 0) | 3 => (1, -1, 0) | 4 => (1, 0, 1) | 5 => (1, 0, -1)
def stepTorus (L : ℕ) : Fin 6 → Torus3 L
  | 0 => (1, 0, 0) | 1 => (2, 0, 0) | 2 => (1, 1, 0) | 3 => (1, -1, 0) | 4 => (1, 0, 1) | 5 => (1, 0, -1)
def linfDistZ3 (x y : Site3) : ℤ := max (max |x.1 - y.1| |x.2.1 - y.2.1|) |x.2.2 - y.2.2|
lemma shift_injective {G : Type*} [AddCommGroup G] (s : G) : Function.Injective (fun i : G => i + s) := add_left_injective s
lemma shiftZ3_injective (k : Fin 6) : Function.Injective (fun i : Site3 => i + stepZ3 k) := shift_injective (stepZ3 k)
lemma shiftTorus_injective (L : ℕ) (k : Fin 6) : Function.Injective (fun i : Torus3 L => i + stepTorus L k) := shift_injective (stepTorus L k)
lemma stepZ3_injective : Function.Injective stepZ3 := fun a b hab => by fin_cases a <;> fin_cases b <;> simp_all [stepZ3]
def pathEnd {G : Type*} [AddCommGroup G] (step : Fin 6 → G) (i : G) {k : ℕ} (w : Fin k → Fin 6) : G := i + ∑ j : Fin k, step (w j)
def kStepOrigins {G : Type*} [AddCommGroup G] [DecidableEq G] (step : Fin 6 → G) (y : G) (k : ℕ) : Finset G :=
  Finset.univ.image (fun w : Fin k → Fin 6 => y - ∑ j : Fin k, step (w j))
lemma mem_kStepOrigins_iff {G : Type*} [AddCommGroup G] [DecidableEq G] (step : Fin 6 → G) (y i : G) (k : ℕ) :
    i ∈ kStepOrigins step y k ↔ ∃ w : Fin k → Fin 6, pathEnd step i w = y := by
  simp only [kStepOrigins, Finset.mem_image, Finset.mem_univ, true_and, pathEnd]
  exact ⟨fun ⟨w, hw⟩ => ⟨w, by rw [← hw, sub_add_cancel]⟩, fun ⟨w, hw⟩ => ⟨w, (eq_sub_of_add_eq hw).symm⟩⟩
/-- Exact `k`-step reachability multiplicity bound: at most `6^k` origins on any additive group. -/
theorem card_kStepOrigins_le {G : Type*} [AddCommGroup G] [DecidableEq G] (step : Fin 6 → G) (y : G) (k : ℕ) :
    (kStepOrigins step y k).card ≤ 6 ^ k := Finset.card_image_le.trans (by simp)
lemma stepZ3_coord_bounds (a : Fin 6) : |(stepZ3 a).1| ≤ 2 ∧ |(stepZ3 a).2.1| ≤ 1 ∧ |(stepZ3 a).2.2| ≤ 1 := by
  fin_cases a <;> decide
/-- Any `k`-step directed path on `ℤ³` moves at most `2k` in `ℓ^∞` distance. -/
lemma linfDistZ3_pathEnd_le (i : Site3) {k : ℕ} (w : Fin k → Fin 6) :
    linfDistZ3 i (pathEnd stepZ3 i w) ≤ 2 * (k : ℤ) := by
  have h1 : |i.1 - (pathEnd stepZ3 i w).1| ≤ 2 * (k : ℤ) := by
    rw [show i.1 - (pathEnd stepZ3 i w).1 = - ∑ j : Fin k, (stepZ3 (w j)).1 by simp [pathEnd, Prod.fst_sum], abs_neg]
    exact (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun j _ => (stepZ3_coord_bounds (w j)).1).trans (by simp [mul_comm]))
  have h2 : |i.2.1 - (pathEnd stepZ3 i w).2.1| ≤ 2 * (k : ℤ) := by
    rw [show i.2.1 - (pathEnd stepZ3 i w).2.1 = - ∑ j : Fin k, (stepZ3 (w j)).2.1 by simp [pathEnd, Prod.fst_sum, Prod.snd_sum], abs_neg]
    have := (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => (stepZ3_coord_bounds (w j)).2.1)
    simp at this; omega
  have h3 : |i.2.2 - (pathEnd stepZ3 i w).2.2| ≤ 2 * (k : ℤ) := by
    rw [show i.2.2 - (pathEnd stepZ3 i w).2.2 = - ∑ j : Fin k, (stepZ3 (w j)).2.2 by simp [pathEnd, Prod.snd_sum], abs_neg]
    have := (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => (stepZ3_coord_bounds (w j)).2.2)
    simp at this; omega
  exact max_le (max_le h1 h2) h3
/-- The closed `ℓ^∞` ball of radius `r` around `y` in `ℤ³`. -/
def linfBallZ3 (y : Site3) (r : ℕ) : Finset Site3 :=
  (Finset.Icc (y.1 - r) (y.1 + r)) ×ˢ
    ((Finset.Icc (y.2.1 - r) (y.2.1 + r)) ×ˢ (Finset.Icc (y.2.2 - r) (y.2.2 + r)))
lemma mem_linfBallZ3_iff (y i : Site3) (r : ℕ) : i ∈ linfBallZ3 y r ↔ linfDistZ3 i y ≤ (r : ℤ) := by
  simp only [linfBallZ3, Finset.mem_product, Finset.mem_Icc, linfDistZ3, max_le_iff, abs_le]; omega

/-- Exact cardinality of the `ℓ^∞` ball of radius `r` in `ℤ³`: `(2r + 1)³`. -/
theorem card_linfBallZ3 (y : Site3) (r : ℕ) : (linfBallZ3 y r).card = (2 * r + 1) ^ 3 := by
  have hIcc : ∀ a : ℤ, (Finset.Icc (a - r) (a + r)).card = 2 * r + 1 := fun a => by rw [Int.card_Icc]; omega
  simp only [linfBallZ3, Finset.card_product, hIcc]; ring

/-- Every target `y ∈ ℤ³` has at most `(4n + 1)³` origins reaching it in `≤ n` directed steps.
-/
theorem card_origins_le_2n_cube (y : Site3) (n : ℕ) :
    (Finset.biUnion (Finset.range (n + 1)) (kStepOrigins stepZ3 y)).card ≤ (4 * n + 1) ^ 3 := by
  have hsub : Finset.biUnion (Finset.range (n + 1)) (kStepOrigins stepZ3 y) ⊆ linfBallZ3 y (2 * n) := by
    intro i hi; simp only [Finset.mem_biUnion, Finset.mem_range, mem_kStepOrigins_iff] at hi
    rcases hi with ⟨k, hk, w, rfl⟩; rw [mem_linfBallZ3_iff]; have := linfDistZ3_pathEnd_le i w; omega
  exact (Finset.card_le_card hsub).trans_eq (by rw [card_linfBallZ3]; ring)

/-! ### Good Set `G_n` and `ℓ²` Column Propagation -/
section ColumnPropagation
variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω] [AddCommGroup Ω]
/-- `HitsIn step A k i` means every `k`-step directed path starting at `i` meets `A`. -/
def HitsIn (step : Fin 6 → Ω) (A : Finset Ω) : ℕ → Ω → Prop
  | 0, i => i ∈ A
  | k + 1, i => i ∈ A ∨ ∀ s : Fin 6, HitsIn step A k (i + step s)
/-- The `k`-step good set `G_k ⊆ Ω`: all sites from which every length-`k` directed path hits `A`. -/
def goodSet (step : Fin 6 → Ω) (A : Finset Ω) (k : ℕ) : Finset Ω :=
  by classical exact Finset.univ.filter (fun i => HitsIn step A k i)
omit [DecidableEq Ω] in
lemma mem_goodSet_iff (step : Fin 6 → Ω) (A : Finset Ω) (k : ℕ) (i : Ω) :
    i ∈ goodSet step A k ↔ HitsIn step A k i := by classical simp [goodSet]
/-- Prefix position along a directed word `w : Fin k → Fin 6` after `m ≤ k` steps. -/
def pathPrefix (step : Fin 6 → Ω) (i : Ω) {k : ℕ} (w : Fin k → Fin 6) (m : Fin (k + 1)) : Ω :=
  i + ∑ j : Fin k, if (j : ℕ) < (m : ℕ) then step (w j) else 0
omit [Fintype Ω] in
/-- Equivalence between `HitsIn` and the explicit path-hitting condition. -/
theorem hitsIn_iff_forall_path (step : Fin 6 → Ω) (A : Finset Ω) (k : ℕ) (i : Ω) :
    HitsIn step A k i ↔ ∀ w : Fin k → Fin 6, ∃ m : Fin (k + 1), pathPrefix step i w m ∈ A := by
  induction k generalizing i with
  | zero =>
      simp only [HitsIn, pathPrefix, Fin.sum_univ_zero, add_zero]
      exact ⟨fun hi _ => ⟨⟨0, Nat.zero_lt_one⟩, hi⟩, fun h => (h Fin.elim0).choose_spec⟩
  | succ k ih =>
      constructor
      · rintro (hi | hstep) w
        · exact ⟨⟨0, Nat.zero_lt_succ _⟩, by simpa [pathPrefix] using hi⟩
        · obtain ⟨m', hm'⟩ := (ih (i + step (w 0))).mp (hstep (w 0)) (fun j => w j.succ)
          refine ⟨m'.succ, ?_⟩
          have hpre : pathPrefix step i w m'.succ = pathPrefix step (i + step (w 0)) (fun j => w j.succ) m' := by
            simp only [pathPrefix, Fin.sum_univ_succ, Fin.val_zero, Fin.val_succ, Nat.zero_lt_succ, ↓reduceIte, Nat.succ_lt_succ_iff]; abel
          rwa [hpre]
      · intro hall; by_cases hi : i ∈ A
        · exact Or.inl hi
        · right; intro s; rw [ih (i + step s)]; intro w'
          obtain ⟨m, hm⟩ := hall (Fin.cons s w')
          cases m using Fin.cases with
          | zero => exfalso; exact hi (by simpa [pathPrefix] using hm)
          | succ m' =>
              refine ⟨m', ?_⟩
              have hpre : pathPrefix step i (Fin.cons s w') m'.succ = pathPrefix step (i + step s) w' m' := by
                simp only [pathPrefix, Fin.sum_univ_succ, Fin.val_zero, Fin.val_succ, Nat.zero_lt_succ, ↓reduceIte, Nat.succ_lt_succ_iff,
                  Fin.cons_zero, Fin.cons_succ]; abel
              rwa [← hpre]
omit [Fintype Ω] [DecidableEq Ω] in
lemma hitsIn_mono (step : Fin 6 → Ω) (A : Finset Ω) :
    ∀ {k : ℕ} {i : Ω}, HitsIn step A k i → HitsIn step A (k + 1) i
  | 0, _, hi => Or.inl hi
  | _ + 1, _, Or.inl hi => Or.inl hi
  | _ + 1, _, Or.inr h => Or.inr fun s => hitsIn_mono step A (h s)
omit [DecidableEq Ω] in
lemma subset_goodSet (step : Fin 6 → Ω) (A : Finset Ω) : ∀ k : ℕ, A ⊆ goodSet step A k
  | 0 => fun _ hi => (mem_goodSet_iff step A 0 _).mpr hi
  | k + 1 => fun i hi => (mem_goodSet_iff step A (k + 1) i).mpr
      (hitsIn_mono step A ((mem_goodSet_iff step A k i).mp (subset_goodSet step A k hi)))
omit [DecidableEq Ω] in
lemma goodSet_zero (step : Fin 6 → Ω) (A : Finset Ω) : goodSet step A 0 = A := by
  ext i; rw [mem_goodSet_iff]; rfl
/-- Resolvent recurrence on `Ω \ A`:
for `i ∉ A`, `‖u i‖ ≤ M * max_{s : Fin 6} ‖u (i + step s)‖ + 1_{i + step 0 = x}`. -/
def SatisfiesRecurrence (step : Fin 6 → Ω) (A : Finset Ω) (M : ℝ) (x : Ω) (u : Ω → ℂ) : Prop :=
  ∀ i : Ω, i ∉ A →
    ‖u i‖ ≤ M * (Finset.univ.sup' ⟨0, Finset.mem_univ 0⟩ (fun s : Fin 6 => ‖u (i + step s)‖)) +
      if i + step 0 = x then 1 else 0
omit [Fintype Ω] in
/-- Derivation of `SatisfiesRecurrence` directly from a nearest-neighbor resolvent equation at `i + e₁`. -/
lemma satisfiesRecurrence_of_nn_resolvent (step : Fin 6 → Ω) (A : Finset Ω)
    (diag : Ω → ℂ) (C_d : ℝ) (hC_d : 0 ≤ C_d) (hdiag : ∀ j, ‖diag j‖ ≤ C_d)
    (x : Ω) (u : Ω → ℂ)
    (heq : ∀ i : Ω, i ∉ A → u i = diag (i + step 0) * u (i + step 0)
      - (u (i + step 1) + u (i + step 2) + u (i + step 3) + u (i + step 4) + u (i + step 5))
      - (if i + step 0 = x then (1 : ℂ) else 0)) :
    SatisfiesRecurrence step A (C_d + 5) x u := by
  intro i hi; rw [heq i hi]
  let mx := Finset.univ.sup' ⟨0, Finset.mem_univ 0⟩ (fun s : Fin 6 => ‖u (i + step s)‖)
  have hle : ∀ s : Fin 6, ‖u (i + step s)‖ ≤ mx := fun s => Finset.le_sup' (fun s : Fin 6 => ‖u (i + step s)‖) (Finset.mem_univ s)
  have h1 : ‖diag (i + step 0) * u (i + step 0)‖ ≤ C_d * mx := by rw [norm_mul]; exact mul_le_mul (hdiag _) (hle 0) (norm_nonneg _) hC_d
  have h3 : ‖(if i + step 0 = x then (1 : ℂ) else 0)‖ = if i + step 0 = x then 1 else 0 := by by_cases h : i + step 0 = x <;> simp [h]
  linarith [norm_sub_le (diag (i + step 0) * u (i + step 0) - (u (i + step 1) + u (i + step 2) + u (i + step 3) + u (i + step 4) + u (i + step 5)))
      (if i + step 0 = x then (1 : ℂ) else 0),
    norm_sub_le (diag (i + step 0) * u (i + step 0)) (u (i + step 1) + u (i + step 2) + u (i + step 3) + u (i + step 4) + u (i + step 5)),
    norm_add_le (u (i + step 1) + u (i + step 2) + u (i + step 3) + u (i + step 4)) (u (i + step 5)),
    norm_add_le (u (i + step 1) + u (i + step 2) + u (i + step 3)) (u (i + step 4)),
    norm_add_le (u (i + step 1) + u (i + step 2)) (u (i + step 3)),
    norm_add_le (u (i + step 1)) (u (i + step 2)), hle 1, hle 2, hle 3, hle 4, hle 5]
/-- One-step `ℓ²` propagation via shift injectivity `i ↦ i + step s`:
`∑_{i ∈ G_{k+1}} |u_i|² ≤ (1 + 12 M²) ∑_{j ∈ G_k} |u_j|² + 2`. -/
lemma column_l2_step (step : Fin 6 → Ω) (A : Finset Ω) (M : ℝ) (x : Ω) (u : Ω → ℂ)
    (hrec : SatisfiesRecurrence step A M x u) (k : ℕ) :
    ∑ i ∈ goodSet step A (k + 1), ‖u i‖ ^ 2 ≤ (1 + 12 * M ^ 2) * (∑ j ∈ goodSet step A k, ‖u j‖ ^ 2) + 2 := by
  let Gk := goodSet step A k; let Gk1 := goodSet step A (k + 1)
  have hsplit : ∑ i ∈ Gk1, ‖u i‖ ^ 2 = ∑ i ∈ A, ‖u i‖ ^ 2 + ∑ i ∈ Gk1 \ A, ‖u i‖ ^ 2 := by
    rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset (subset_goodSet step A (k + 1))]
  have hA_le : ∑ i ∈ A, ‖u i‖ ^ 2 ≤ ∑ j ∈ Gk, ‖u j‖ ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg (subset_goodSet step A k) fun _ _ _ => sq_nonneg _
  have hpoint : ∀ i ∈ Gk1 \ A, ‖u i‖ ^ 2 ≤ 2 * M ^ 2 * (∑ s : Fin 6, ‖u (i + step s)‖ ^ 2) +
      2 * (if i + step 0 = x then (1 : ℝ) else 0) := fun i hi => by
    have h1 := hrec i (Finset.mem_sdiff.mp hi).2
    let mx := Finset.univ.sup' ⟨0, Finset.mem_univ 0⟩ (fun s : Fin 6 => ‖u (i + step s)‖)
    have hmx_sq : mx ^ 2 ≤ ∑ s : Fin 6, ‖u (i + step s)‖ ^ 2 := by
      obtain ⟨s₀, _, hs₀⟩ := Finset.exists_mem_eq_sup' ⟨0, Finset.mem_univ 0⟩ (fun s : Fin 6 => ‖u (i + step s)‖)
      rw [show mx = ‖u (i + step s₀)‖ from hs₀]
      exact Finset.single_le_sum (f := fun s : Fin 6 => ‖u (i + step s)‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ s₀)
    have hind_sq : (if i + step 0 = x then (1 : ℝ) else 0) ^ 2 = if i + step 0 = x then 1 else 0 := by
      by_cases h : i + step 0 = x <;> simp [h]
    have hsq1 := sq_le_sq' (by linarith [norm_nonneg (u i)]) h1
    have hsq3 : (M * mx) ^ 2 ≤ M ^ 2 * ∑ s : Fin 6, ‖u (i + step s)‖ ^ 2 := by
      rw [mul_pow]; exact mul_le_mul_of_nonneg_left hmx_sq (sq_nonneg M)
    nlinarith [sq_nonneg (M * mx - if i + step 0 = x then 1 else 0), hind_sq]
  have hshift_sum : ∑ i ∈ Gk1 \ A, ∑ s : Fin 6, ‖u (i + step s)‖ ^ 2 ≤ 6 * ∑ j ∈ Gk, ‖u j‖ ^ 2 := by
    rw [Finset.sum_comm]
    calc ∑ s : Fin 6, ∑ i ∈ Gk1 \ A, ‖u (i + step s)‖ ^ 2
        ≤ ∑ _s : Fin 6, ∑ j ∈ Gk, ‖u j‖ ^ 2 := Finset.sum_le_sum fun s _ => by
          calc ∑ i ∈ Gk1 \ A, ‖u (i + step s)‖ ^ 2
              = ∑ j ∈ (Gk1 \ A).image (fun i => i + step s), ‖u j‖ ^ 2 := by
                rw [Finset.sum_image (fun a _ b _ hab => shift_injective (step s) hab)]
            _ ≤ ∑ j ∈ Gk, ‖u j‖ ^ 2 :=
                Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr fun i hi => by
                  rcases Finset.mem_sdiff.mp hi with ⟨hi1, hnotA⟩
                  exact (mem_goodSet_iff step A k _).mpr (((mem_goodSet_iff step A (k + 1) i).mp hi1).resolve_left hnotA s))
                  fun _ _ _ => sq_nonneg _
      _ = 6 * ∑ j ∈ Gk, ‖u j‖ ^ 2 := by simp
  have hind_sum : ∑ i ∈ Gk1 \ A, (if i + step 0 = x then (1 : ℝ) else 0) ≤ 1 := by
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hcard : ((Gk1 \ A).filter (fun i => i + step 0 = x)).card ≤ 1 :=
      Finset.card_le_one.mpr fun a ha b hb =>
        shift_injective (step 0) ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm)
    exact_mod_cast hcard
  have hsdiff_le : ∑ i ∈ Gk1 \ A, ‖u i‖ ^ 2 ≤ 12 * M ^ 2 * (∑ j ∈ Gk, ‖u j‖ ^ 2) + 2 := by
    have h1 := Finset.sum_le_sum hpoint
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at h1
    nlinarith [mul_le_mul_of_nonneg_left hshift_sum (by positivity : 0 ≤ 2 * M ^ 2)]
  linarith

/-- **`ℓ²` COLUMN PROPAGATION THEOREM:**

Iterating the resolvent recurrence on `G_n` by shift injectivity yields
`∑_{i ∈ G_n} |u_i|² ≤ (1 + 12 M²)^n (∑_{i ∈ A} |u_i|² + 2)` with **no appeal to `Uᵀ = U`**. -/
theorem column_l2_propagation_no_symmetry (step : Fin 6 → Ω) (A : Finset Ω)
    {M : ℝ} (hM : 1 ≤ M) (x : Ω) (u : Ω → ℂ)
    (hrec : SatisfiesRecurrence step A M x u) (n : ℕ) :
    ∑ i ∈ goodSet step A n, ‖u i‖ ^ 2 ≤ (1 + 12 * M ^ 2) ^ n * ((∑ i ∈ A, ‖u i‖ ^ 2) + 2) := by
  have hB : 2 ≤ 1 + 12 * M ^ 2 := by nlinarith
  have hind : ∀ k, (∑ i ∈ goodSet step A k, ‖u i‖ ^ 2) + 2 ≤ (1 + 12 * M ^ 2) ^ k * ((∑ i ∈ A, ‖u i‖ ^ 2) + 2) := by
    intro k; induction k with
    | zero => simp [goodSet_zero]
    | succ k ih =>
        have hstep := column_l2_step step A M x u hrec k
        have h1 : (∑ i ∈ goodSet step A (k + 1), ‖u i‖ ^ 2) + 2 ≤ (1 + 12 * M ^ 2) * ((∑ j ∈ goodSet step A k, ‖u j‖ ^ 2) + 2) := by nlinarith
        exact h1.trans ((mul_le_mul_of_nonneg_left ih (by linarith)).trans (by rw [← mul_assoc, ← pow_succ']))
  linarith [hind n]

/-- `√t ‖P_G U e_x‖_2 ≤ C_0^n` bound (no appeal to `Uᵀ = U`). -/
theorem active_column_G_bound_no_symmetry (step : Fin 6 → Ω) (A : Finset Ω)
    {M C_A t : ℝ} (hM : 1 ≤ M) (hCA : 0 ≤ C_A) (ht0 : 0 < t) (ht1 : t ≤ 1)
    (x : Ω) (u : Ω → ℂ) (hrec : SatisfiesRecurrence step A M x u)
    (hA : ∑ i ∈ A, ‖u i‖ ^ 2 ≤ C_A / t) {n : ℕ} (hn : 1 ≤ n) :
    let C₀ : ℝ := Real.sqrt ((1 + 12 * M ^ 2) * (C_A + 2))
    ∑ i ∈ goodSet step A n, ‖u i‖ ^ 2 ≤ C₀ ^ (2 * n) / t ∧
      Real.sqrt t * Real.sqrt (∑ i ∈ goodSet step A n, ‖u i‖ ^ 2) ≤ C₀ ^ n := by
  intro C₀
  have hB_pos : 0 ≤ 1 + 12 * M ^ 2 := by positivity
  have hpow : C₀ ^ (2 * n) = (1 + 12 * M ^ 2) ^ n * (C_A + 2) ^ n := by
    rw [pow_mul, Real.sq_sqrt (mul_nonneg hB_pos (by linarith)), mul_pow]
  have hbase : (∑ i ∈ A, ‖u i‖ ^ 2) + 2 ≤ (C_A + 2) / t := by
    rw [add_div]; exact add_le_add hA ((le_div_iff₀ ht0).mpr (by linarith))
  have hmain : ∑ i ∈ goodSet step A n, ‖u i‖ ^ 2 ≤ C₀ ^ (2 * n) / t := by
    have hpow_ge : C_A + 2 ≤ (C_A + 2) ^ n := by simpa using pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ C_A + 2) hn
    calc ∑ i ∈ goodSet step A n, ‖u i‖ ^ 2
        ≤ (1 + 12 * M ^ 2) ^ n * ((C_A + 2) / t) :=
          (column_l2_propagation_no_symmetry step A hM x u hrec n).trans (mul_le_mul_of_nonneg_left hbase (pow_nonneg hB_pos n))
      _ ≤ ((1 + 12 * M ^ 2) ^ n * (C_A + 2) ^ n) / t := by
          rw [mul_div_assoc']; exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hpow_ge (pow_nonneg hB_pos n)) ht0.le
      _ = C₀ ^ (2 * n) / t := by rw [hpow]
  refine ⟨hmain, ?_⟩
  rw [← Real.sqrt_mul ht0.le, Real.sqrt_le_iff]
  have h1 := mul_le_mul_of_nonneg_left hmain ht0.le
  rw [mul_div_cancel₀ _ ht0.ne', mul_comm 2 n, pow_mul] at h1
  exact ⟨pow_nonneg (Real.sqrt_nonneg _) n, h1⟩
/-- Row `ℓ²(A)` max-propagation on `G_n`: `∀ i ∈ G_n, f i ≤ (M + 1)^n * (R + 1)`. -/
lemma max_row_propagation_on_goodSet (step : Fin 6 → Ω) (A : Finset Ω)
    {M R : ℝ} (hM : 1 ≤ M) (hR : 0 ≤ R) (f : Ω → ℝ) (hA : ∀ i ∈ A, f i ≤ R)
    (hrec : ∀ i, i ∉ A → f i ≤ M * (Finset.univ.sup' ⟨0, Finset.mem_univ 0⟩ (fun s : Fin 6 => f (i + step s))) + 1) :
    ∀ k : ℕ, ∀ i ∈ goodSet step A k, f i ≤ (M + 1) ^ k * (R + 1) := by
  intro k; induction k with
  | zero => intro i hi; rw [goodSet_zero] at hi; simp only [pow_zero, one_mul]; linarith [hA i hi]
  | succ k ih =>
      intro i hi
      by_cases hiA : i ∈ A
      · nlinarith [hA i hiA, one_le_pow₀ (by linarith : (1 : ℝ) ≤ M + 1) (n := k + 1)]
      · have hstep := ((mem_goodSet_iff step A (k + 1) i).mp hi).resolve_left hiA
        have hsup : Finset.univ.sup' ⟨0, Finset.mem_univ 0⟩ (fun s : Fin 6 => f (i + step s)) ≤ (M + 1) ^ k * (R + 1) :=
          Finset.sup'_le _ _ fun s _ => ih (i + step s) ((mem_goodSet_iff step A k _).mpr (hstep s))
        have hpow1 := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith : (1 : ℝ) ≤ M + 1) (n := k)) (by linarith : (1 : ℝ) ≤ R + 1)
        have hmul := mul_le_mul_of_nonneg_left hsup (by linarith : 0 ≤ M)
        have hring : (M + 1) ^ (k + 1) * (R + 1) = M * ((M + 1) ^ k * (R + 1)) + (M + 1) ^ k * (R + 1) := by ring
        linarith [hrec i hiA]
end ColumnPropagation
end ShiftPropagation

/-! ## Section 2: Dissipative Contraction, Pointwise Resolvent Comparisons,
## `ε`-Free Trace Norm Cancellation, and Shifted-Diagonal Duality -/
section BoundaryContraction
variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
lemma comap_codim_le {m n : Type*} [Fintype m] [Fintype n]
    (T : (n → ℂ) →ₗ[ℂ] (m → ℂ)) (W : Submodule ℂ (m → ℂ)) {r : ℕ}
    (hcodim : Fintype.card m ≤ Module.finrank ℂ W + r) : Fintype.card n ≤ Module.finrank ℂ (W.comap T) + r := by
  let Q := (Submodule.mkQ W).comp T
  have hker : LinearMap.ker Q = W.comap T := by ext x; simp [Q, LinearMap.mem_ker, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  have hrk := LinearMap.finrank_range_add_finrank_ker Q; rw [hker, Module.finrank_pi] at hrk
  have hr_le := Submodule.finrank_le (LinearMap.range Q)
  have hq := Submodule.finrank_quotient_add_finrank W; rw [Module.finrank_pi] at hq; omega
private lemma sub_star_eq_two_I_mul_im (z : ℂ) : z - star z = 2 * Complex.I * (z.im : ℂ) := by
  apply Complex.ext <;> simp; ring
omit [Fintype Ω] in
private lemma real_smul_one_conjTranspose (E : ℝ) : ((E : ℂ) • (1 : Matrix Ω Ω ℂ))ᴴ = (E : ℂ) • 1 := by
  ext i j; by_cases hij : i = j
  · subst hij; simp [Matrix.conjTranspose_apply]
  · simp [Matrix.conjTranspose_apply, Matrix.one_apply_ne hij, Matrix.one_apply_ne (Ne.symm hij)]

/-- Exact Ward / imaginary-part identity (left form): `matIm G = Gᴴ * matIm D' * G`. -/
theorem ward_matIm_left {H₀ D' G : Matrix Ω Ω ℂ} (hH₀ : H₀.IsHermitian) (E : ℝ)
    (hAG : (H₀ - (E : ℂ) • 1 - D') * G = 1) : matIm G = Gᴴ * matIm D' * G := by
  let A := H₀ - (E : ℂ) • (1 : Matrix Ω Ω ℂ) - D'
  have hdiff : A - Aᴴ = -(D' - D'ᴴ) := by
    simp only [A, Matrix.conjTranspose_sub, hH₀.eq, real_smul_one_conjTranspose]; abel
  have hGA' : Gᴴ * Aᴴ = 1 := by simpa [A, Matrix.conjTranspose_mul] using congrArg Matrix.conjTranspose hAG
  have hprod : Gᴴ * (A - Aᴴ) * G = Gᴴ - G := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc, hAG, Matrix.mul_one, hGA', Matrix.one_mul]
  rw [hdiff, Matrix.mul_neg, Matrix.neg_mul] at hprod
  have hGdiff : G - Gᴴ = Gᴴ * (D' - D'ᴴ) * G := by simpa [neg_sub] using (congrArg Neg.neg hprod).symm
  unfold matIm; rw [hGdiff, Matrix.mul_smul, Matrix.smul_mul]

/-- Exact Ward / imaginary-part identity (right form): `matIm G = G * matIm D' * Gᴴ`. -/
theorem ward_matIm_right {H₀ D' G : Matrix Ω Ω ℂ} (hH₀ : H₀.IsHermitian) (E : ℝ)
    (hGA : G * (H₀ - (E : ℂ) • 1 - D') = 1) : matIm G = G * matIm D' * Gᴴ := by
  let A := H₀ - (E : ℂ) • (1 : Matrix Ω Ω ℂ) - D'
  have hdiff : A - Aᴴ = -(D' - D'ᴴ) := by
    simp only [A, Matrix.conjTranspose_sub, hH₀.eq, real_smul_one_conjTranspose]; abel
  have hAG' : Aᴴ * Gᴴ = 1 := by simpa [A, Matrix.conjTranspose_mul] using congrArg Matrix.conjTranspose hGA
  have hprod : G * (A - Aᴴ) * Gᴴ = Gᴴ - G := by
    rw [Matrix.mul_sub, Matrix.sub_mul, hGA, Matrix.one_mul, Matrix.mul_assoc, hAG', Matrix.mul_one]
  rw [hdiff, Matrix.mul_neg, Matrix.neg_mul] at hprod
  have hGdiff : G - Gᴴ = G * (D' - D'ᴴ) * Gᴴ := by simpa [neg_sub] using (congrArg Neg.neg hprod).symm
  unfold matIm; rw [hGdiff, Matrix.mul_smul, Matrix.smul_mul]
omit [Fintype Ω] in
lemma matIm_diagonal (d : Ω → ℂ) : matIm (Matrix.diagonal d) = Matrix.diagonal (fun i => ((d i).im : ℂ)) := by
  ext i j; unfold matIm; by_cases hij : i = j
  · subst hij; simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.diagonal_apply_eq, Matrix.conjTranspose_apply, smul_eq_mul]
    rw [sub_star_eq_two_I_mul_im]; field_simp [show (2 * Complex.I : ℂ) ≠ 0 by simp [Complex.I_ne_zero]]
  · simp [hij]
omit [DecidableEq Ω] in
lemma quadForm_matIm_eq_im_cInner (G : Matrix Ω Ω ℂ) (v : Ω → ℂ) :
    (cInner v ((matIm G) *ᵥ v)).re = (cInner v (G *ᵥ v)).im := by
  unfold matIm
  rw [Matrix.smul_mulVec, cInner_smul_right, Matrix.sub_mulVec, cInner_sub_right,
    show cInner v (Gᴴ *ᵥ v) = star (cInner v (G *ᵥ v)) by rw [cInner_mulVec_right, Matrix.conjTranspose_conjTranspose, cInner_conj_symm],
    sub_star_eq_two_I_mul_im, ← mul_assoc, inv_mul_cancel₀ (by simp [Complex.I_ne_zero]), one_mul, Complex.ofReal_re]
lemma im_cInner_eq_sum_dissipative {H₀ G : Matrix Ω Ω ℂ} {d : Ω → ℂ}
    (hH₀ : H₀.IsHermitian) (E : ℝ)
    (hAG : (H₀ - (E : ℂ) • 1 - Matrix.diagonal d) * G = 1)
    (hGA : G * (H₀ - (E : ℂ) • 1 - Matrix.diagonal d) = 1) (v : Ω → ℂ) :
    (cInner v (G *ᵥ v)).im = ∑ i : Ω, (d i).im * ‖(G *ᵥ v) i‖ ^ 2 ∧
      (cInner v (G *ᵥ v)).im = ∑ i : Ω, (d i).im * ‖(Gᴴ *ᵥ v) i‖ ^ 2 := by
  have hdiag_quad : ∀ w : Ω → ℂ, (cInner w (Matrix.diagonal (fun i => ((d i).im : ℂ)) *ᵥ w)).re =
      ∑ i : Ω, (d i).im * ‖w i‖ ^ 2 := fun w => by
    unfold cInner; rw [Complex.re_sum]; refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Matrix.mulVec_diagonal]
    have : star (w i) * (((d i).im : ℂ) * w i) = ((‖w i‖ ^ 2 * (d i).im : ℝ) : ℂ) := by
      rw [mul_left_comm, Complex.star_def, Complex.conj_mul']; push_cast; ring
    rw [this, Complex.ofReal_re, mul_comm]
  have hL := ward_matIm_left hH₀ E hAG; have hR := ward_matIm_right hH₀ E hGA; rw [matIm_diagonal] at hL hR
  constructor
  · rw [← quadForm_matIm_eq_im_cInner, hL, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      cInner_mulVec_right, Matrix.conjTranspose_conjTranspose, hdiag_quad]
  · rw [← quadForm_matIm_eq_im_cInner, hR, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      cInner_mulVec_right, hdiag_quad]
lemma im_diag_eq_sum_dissipative {H₀ G : Matrix Ω Ω ℂ} {d : Ω → ℂ}
    (hH₀ : H₀.IsHermitian) (E : ℝ)
    (hAG : (H₀ - (E : ℂ) • 1 - Matrix.diagonal d) * G = 1)
    (hGA : G * (H₀ - (E : ℂ) • 1 - Matrix.diagonal d) = 1) (j : Ω) :
    (G j j).im = ∑ i : Ω, (d i).im * ‖G i j‖ ^ 2 ∧ (G j j).im = ∑ i : Ω, (d i).im * ‖G j i‖ ^ 2 := by
  have h := im_cInner_eq_sum_dissipative hH₀ E hAG hGA (Pi.single j 1)
  rw [show cInner (Pi.single j (1 : ℂ)) (G *ᵥ Pi.single j 1) = G j j by simp [cInner, Pi.single_apply]] at h
  exact ⟨by simpa [Matrix.mulVec_single_one] using h.1, by simpa [Matrix.mulVec_single_one, Matrix.conjTranspose_apply] using h.2⟩

/-- **Dissipative Contraction Theorem:**
`‖(Im D')^{1/2} (H₀ - E - D')⁻¹ (Im D')^{1/2}‖_op ≤ 1`. -/
theorem dissipative_contraction {H₀ G : Matrix Ω Ω ℂ} {d : Ω → ℂ}
    (hH₀ : H₀.IsHermitian) (E : ℝ) (hd : ∀ i, 0 ≤ (d i).im)
    (hAG : (H₀ - (E : ℂ) • 1 - Matrix.diagonal d) * G = 1)
    (hGA : G * (H₀ - (E : ℂ) • 1 - Matrix.diagonal d) = 1) :
    let W : Matrix Ω Ω ℂ := Matrix.diagonal (fun i => (Real.sqrt (d i).im : ℂ))
    OpNormLe (W * G * W) 1 := by
  intro W; refine ⟨zero_le_one, fun v => ?_⟩; rw [one_mul]
  by_cases hz : vecNorm ((W * G * W) *ᵥ v) = 0
  · rw [hz]; exact vecNorm_nonneg v
  · have hpos : 0 < vecNorm ((W * G * W) *ᵥ v) := lt_of_le_of_ne (vecNorm_nonneg _) (Ne.symm hz)
    have hsq : vecNorm ((W * G * W) *ᵥ v) ^ 2 = (cInner v ((W * G * W) *ᵥ v)).im := by
      rw [vecNorm_sq]
      have h1 : vecNormSq ((W * G * W) *ᵥ v) = ∑ i : Ω, (d i).im * ‖(G *ᵥ (W *ᵥ v)) i‖ ^ 2 :=
        Finset.sum_congr rfl fun i _ => by
          rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
          simp only [W, Matrix.mulVec_diagonal, norm_mul, mul_pow, Complex.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (hd i)]
      rw [h1, ← (im_cInner_eq_sum_dissipative hH₀ E hAG hGA (W *ᵥ v)).1]
      congr 1; rw [cInner_mulVec_left, diag_real_conjTranspose, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    have hle := (Complex.im_le_norm _).trans (norm_cInner_le v ((W * G * W) *ᵥ v))
    nlinarith

/-- Block operator norm bound from the dissipative contraction: `‖G_{S₁, S₂}‖_op ≤ (√(c₁ c₂))⁻¹`. -/
theorem opNormLe_submat_of_dissipative {H₀ G : Matrix Ω Ω ℂ} {d : Ω → ℂ}
    (hH₀ : H₀.IsHermitian) (E : ℝ) (hd : ∀ i, 0 ≤ (d i).im)
    (hAG : (H₀ - (E : ℂ) • 1 - Matrix.diagonal d) * G = 1)
    (hGA : G * (H₀ - (E : ℂ) • 1 - Matrix.diagonal d) = 1)
    (S₁ S₂ : Finset Ω) {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hS₁ : ∀ i ∈ S₁, c₁ ≤ (d i).im) (hS₂ : ∀ j ∈ S₂, c₂ ≤ (d j).im) :
    OpNormLe (submat G S₁ S₂) (Real.sqrt (c₁ * c₂))⁻¹ := by
  have hcontr := dissipative_contraction hH₀ E hd hAG hGA
  let W : Matrix Ω Ω ℂ := Matrix.diagonal (fun i => (Real.sqrt (d i).im : ℂ))
  rw [opNormLe_iff_sq _ (inv_nonneg.mpr (Real.sqrt_nonneg _))]; intro v
  let w : Ω → ℂ := fun j => if hj : j ∈ S₂ then ((Real.sqrt (d j).im)⁻¹ : ℂ) * v ⟨j, hj⟩ else 0
  have hWw : ∀ j, (W *ᵥ w) j = if hj : j ∈ S₂ then v ⟨j, hj⟩ else 0 := fun j => by
    simp only [W, Matrix.mulVec_diagonal, w]
    by_cases hj : j ∈ S₂
    · simp only [hj, ↓reduceDIte]
      have hne : (Real.sqrt (d j).im : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (hc₂.trans_le (hS₂ j hj))).ne'
      field_simp [hne]
    · simp [hj]
  have hstep1 : c₁ * vecNormSq (submat G S₁ S₂ *ᵥ v) ≤ vecNormSq ((W * G * W) *ᵥ w) := by
    unfold vecNormSq; rw [Finset.mul_sum]
    calc ∑ i : {x // x ∈ S₁}, c₁ * ‖(submat G S₁ S₂ *ᵥ v) i‖ ^ 2
        = ∑ i : {x // x ∈ S₁}, c₁ * ‖(G *ᵥ (W *ᵥ w)) i.1‖ ^ 2 := Finset.sum_congr rfl fun i _ => by
          congr 2; change ‖∑ j : {x // x ∈ S₂}, G i.1 j.1 * v j‖ = ‖∑ j : Ω, G i.1 j * (W *ᵥ w) j‖
          congr 1; simp_rw [hWw]; rw [← Finset.sum_subset (Finset.subset_univ S₂)]
          · rw [← Finset.sum_coe_sort S₂ (fun j => G i.1 j * if hj : j ∈ S₂ then v ⟨j, hj⟩ else 0)]
            exact Finset.sum_congr rfl fun j _ => by simp [j.2]
          · intro j _ hj; simp [hj]
      _ ≤ ∑ i : {x // x ∈ S₁}, ‖((W * G * W) *ᵥ w) i.1‖ ^ 2 := Finset.sum_le_sum fun i _ => by
          rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
          simp only [W, Matrix.mulVec_diagonal, norm_mul, mul_pow, Complex.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (hd i.1)]
          exact mul_le_mul_of_nonneg_right (hS₁ i.1 i.2) (sq_nonneg _)
      _ ≤ ∑ i : Ω, ‖((W * G * W) *ᵥ w) i‖ ^ 2 := by
          rw [Finset.sum_coe_sort S₁ (fun i => ‖((W * G * W) *ᵥ w) i‖ ^ 2)]
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S₁) fun _ _ _ => sq_nonneg _
  have hstep2 : vecNormSq ((W * G * W) *ᵥ w) ≤ vecNormSq w := by
    simpa using (opNormLe_iff_sq (W * G * W) zero_le_one).mp hcontr w
  have hstep3 : vecNormSq w ≤ c₂⁻¹ * vecNormSq v := by
    unfold vecNormSq; rw [← Finset.sum_subset (Finset.subset_univ S₂)]
    · rw [← Finset.sum_coe_sort S₂, Finset.mul_sum]; refine Finset.sum_le_sum fun j _ => ?_
      simp only [w, j.2, ↓reduceDIte, norm_mul, mul_pow, norm_inv, Complex.norm_of_nonneg (Real.sqrt_nonneg _), inv_pow, Real.sq_sqrt (hd j.1)]
      exact mul_le_mul_of_nonneg_right (inv_anti₀ hc₂ (hS₂ j.1 j.2)) (sq_nonneg _)
    · intro j _ hj; simp [w, hj]
  rw [inv_pow, Real.sq_sqrt (mul_pos hc₁ hc₂).le, mul_inv]
  have hcomb := hstep1.trans (hstep2.trans hstep3)
  calc vecNormSq (submat G S₁ S₂ *ᵥ v) = c₁⁻¹ * (c₁ * vecNormSq (submat G S₁ S₂ *ᵥ v)) := by field_simp [hc₁.ne']
    _ ≤ c₁⁻¹ * (c₂⁻¹ * vecNormSq v) := mul_le_mul_of_nonneg_left hcomb (inv_nonneg.mpr hc₁.le)
    _ = c₁⁻¹ * c₂⁻¹ * vecNormSq v := (mul_assoc _ _ _).symm

/-- Full-space operator norm bound `‖G‖_op ≤ c⁻¹` whenever `Im d ≥ c > 0` everywhere. -/
theorem opNormLe_of_dissipative {H₀ G : Matrix Ω Ω ℂ} {d : Ω → ℂ}
    (hH₀ : H₀.IsHermitian) (E : ℝ) {c : ℝ} (hc : 0 < c) (hd : ∀ i, c ≤ (d i).im)
    (hAG : (H₀ - (E : ℂ) • 1 - Matrix.diagonal d) * G = 1)
    (hGA : G * (H₀ - (E : ℂ) • 1 - Matrix.diagonal d) = 1) : OpNormLe G c⁻¹ := by
  have hsub := opNormLe_submat_of_dissipative hH₀ E (fun i => hc.le.trans (hd i)) hAG hGA
    Finset.univ Finset.univ hc hc (fun i _ => hd i) (fun j _ => hd j)
  rw [Real.sqrt_mul_self hc.le] at hsub
  refine ⟨inv_nonneg.mpr hc.le, fun v => ?_⟩
  let v' : {i // i ∈ (Finset.univ : Finset Ω)} → ℂ := fun i => v i.1
  have hv_eq : vecNorm v' = vecNorm v := congrArg Real.sqrt (Finset.sum_coe_sort Finset.univ (fun i => ‖v i‖ ^ 2))
  have hGv_eq : vecNorm (submat G Finset.univ Finset.univ *ᵥ v') = vecNorm (G *ᵥ v) := by
    refine congrArg Real.sqrt ((Finset.sum_congr rfl fun i _ => ?_).trans (Finset.sum_coe_sort Finset.univ (fun i => ‖(G *ᵥ v) i‖ ^ 2)))
    congr 2; exact Finset.sum_coe_sort Finset.univ (fun j => G i.1 j * v j)
  simpa [hv_eq, hGv_eq] using hsub.2 v'

/-- **Pointwise Resolvent Comparisons:**
1. `‖R_ε e_i‖₂ ≤ (C_D + 2) ε⁻¹ √(q_i / t)`
2. `|(R_ε - R)_{xy}| ≤ (C_D + 2)(C_D + 1) ε⁻¹ √(q_x q_y)`
3. `Im (R_ε)_{ii} ≤ (1 + (C_D + 2)(C_D + 1)) ε⁻¹ q_i`. -/
theorem pointwise_resolvent_comparisons {H₀ R R_eps : Matrix Ω Ω ℂ} {d : Ω → ℂ}
    (hH₀ : H₀.IsHermitian) (E : ℝ) {t ε C_D : ℝ}
    (ht : 0 < t) (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hCD : 0 ≤ C_D)
    (hd_norm : ∀ i, ‖d i‖ ≤ C_D) (hd_im : ∀ i, 0 ≤ (d i).im)
    (hR1 : (H₀ - (E : ℂ) • 1 - Matrix.diagonal (fun _ => Complex.I * (t : ℂ))) * R = 1)
    (hR2 : R * (H₀ - (E : ℂ) • 1 - Matrix.diagonal (fun _ => Complex.I * (t : ℂ))) = 1)
    (hRe1 : (H₀ - (E : ℂ) • 1 - Matrix.diagonal (fun i => (t : ℂ) * d i + Complex.I * (ε * t : ℂ))) * R_eps = 1)
    (hRe2 : R_eps * (H₀ - (E : ℂ) • 1 - Matrix.diagonal (fun i => (t : ℂ) * d i + Complex.I * (ε * t : ℂ))) = 1) :
    let q : Ω → ℝ := fun i => (R i i).im
    (∀ i, vecNorm (R_eps *ᵥ Pi.single i 1) ≤ (C_D + 2) * ε⁻¹ * Real.sqrt (q i / t)) ∧
    (∀ x y, ‖(R_eps - R) x y‖ ≤ (C_D + 2) * (C_D + 1) * ε⁻¹ * Real.sqrt (q x * q y)) ∧
    (∀ i, (R_eps i i).im ≤ (1 + (C_D + 2) * (C_D + 1)) * ε⁻¹ * q i) := by
  intro q
  have hq_col : ∀ i, q i = t * vecNormSq (R *ᵥ Pi.single i 1) := fun i => by
    have h := (im_diag_eq_sum_dissipative hH₀ E hR1 hR2 i).1
    simp only [Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, one_mul, zero_add] at h
    rw [← Finset.mul_sum] at h; simpa [q, vecNormSq, Matrix.mulVec_single_one] using h
  have hq_row : ∀ i, q i = t * vecNormSq (Rᴴ *ᵥ Pi.single i 1) := fun i => by
    have h := (im_diag_eq_sum_dissipative hH₀ E hR1 hR2 i).2
    simp only [Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, one_mul, zero_add] at h
    rw [← Finset.mul_sum] at h; simpa [q, vecNormSq, Matrix.mulVec_single_one, Matrix.conjTranspose_apply] using h
  have hq_nn : ∀ i, 0 ≤ q i := fun i => by rw [hq_col i]; exact mul_nonneg ht.le (vecNormSq_nonneg _)
  have hR_col : ∀ i, vecNorm (R *ᵥ Pi.single i 1) = Real.sqrt (q i / t) := fun i => by
    rw [vecNorm, hq_col i, mul_div_cancel_left₀ _ ht.ne']
  have hR_row : ∀ i, vecNorm (Rᴴ *ᵥ Pi.single i 1) = Real.sqrt (q i / t) := fun i => by
    rw [vecNorm, hq_row i, mul_div_cancel_left₀ _ ht.ne']
  have hRe_op : OpNormLe R_eps (ε * t)⁻¹ := opNormLe_of_dissipative hH₀ E (mul_pos hε0 ht) (fun i => by
    have : ((t : ℂ) * d i + Complex.I * (ε * t : ℂ)).im = t * (d i).im + ε * t := by simp [Complex.add_im, Complex.mul_im]
    linarith [mul_nonneg ht.le (hd_im i)]) hRe1 hRe2
  let Δ : Matrix Ω Ω ℂ := Matrix.diagonal (fun i => (t : ℂ) * d i + Complex.I * ((ε - 1) * t : ℂ))
  have hΔ_op : OpNormLe Δ ((C_D + 1) * t) := opNormLe_diagonal _ (mul_nonneg (by linarith) ht.le) fun i => by
    have h1 : ‖(t : ℂ) * d i‖ ≤ C_D * t := by rw [norm_mul, Complex.norm_of_nonneg ht.le]; nlinarith only [hd_norm i, ht]
    have h2 : ‖Complex.I * ((ε - 1) * t : ℂ)‖ ≤ t := by
      rw [norm_mul, Complex.norm_I, one_mul, show ((ε - 1) * t : ℂ) = (((ε - 1) * t : ℝ) : ℂ) by push_cast; rfl,
        Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos ht]
      nlinarith only [abs_le.mpr (⟨by linarith, by linarith⟩ : -1 ≤ ε - 1 ∧ ε - 1 ≤ 1), ht]
    linarith only [norm_add_le ((t : ℂ) * d i) (Complex.I * ((ε - 1) * t : ℂ)), h1, h2]
  have hA_diff : (H₀ - (E : ℂ) • 1 - Matrix.diagonal (fun _ => Complex.I * (t : ℂ))) -
      (H₀ - (E : ℂ) • 1 - Matrix.diagonal (fun i => (t : ℂ) * d i + Complex.I * (ε * t : ℂ))) = Δ := by
    ext i j; by_cases hij : i = j
    · subst hij; simp [Δ]; ring
    · simp [Δ, hij]
  have hresL : R_eps - R = R_eps * Δ * R := by
    calc R_eps - R = R_eps * ((H₀ - (E : ℂ) • 1 - Matrix.diagonal (fun _ => Complex.I * (t : ℂ))) * R) -
          (R_eps * (H₀ - (E : ℂ) • 1 - Matrix.diagonal (fun i => (t : ℂ) * d i + Complex.I * (ε * t : ℂ)))) * R := by
          rw [hR1, hRe2, Matrix.mul_one, Matrix.one_mul]
      _ = R_eps * Δ * R := by rw [← hA_diff]; simp only [Matrix.mul_assoc, Matrix.mul_sub, Matrix.sub_mul]
  have hresR : R_eps - R = R * Δ * R_eps := by
    calc R_eps - R = (R * (H₀ - (E : ℂ) • 1 - Matrix.diagonal (fun _ => Complex.I * (t : ℂ)))) * R_eps -
          R * ((H₀ - (E : ℂ) • 1 - Matrix.diagonal (fun i => (t : ℂ) * d i + Complex.I * (ε * t : ℂ))) * R_eps) := by
          rw [hR2, hRe1, Matrix.one_mul, Matrix.mul_one]
      _ = R * Δ * R_eps := by rw [← hA_diff]; simp only [Matrix.mul_assoc, Matrix.mul_sub, Matrix.sub_mul]
  have h1_le_inv : (1 : ℝ) ≤ ε⁻¹ := (one_le_inv₀ hε0).mpr hε1
  have hstep_gen : ∀ {M₀ M₁ D₀ : Matrix Ω Ω ℂ} (hres : M₁ - M₀ = M₁ * D₀ * M₀)
      (hM1 : OpNormLe M₁ (ε * t)⁻¹) (hD0 : OpNormLe D₀ ((C_D + 1) * t)) (i : Ω)
      (hnorm : vecNorm (M₀ *ᵥ Pi.single i 1) = Real.sqrt (q i / t)),
      vecNorm (M₁ *ᵥ Pi.single i 1) ≤ (C_D + 2) * ε⁻¹ * Real.sqrt (q i / t) := by
    intro M₀ M₁ D₀ hres hM1 hD0 i hnorm
    have hsplit : M₁ *ᵥ Pi.single i 1 = M₀ *ᵥ Pi.single i 1 + (M₁ * D₀) *ᵥ (M₀ *ᵥ Pi.single i 1) := by
      rw [Matrix.mulVec_mulVec, ← hres, Matrix.sub_mulVec]; abel
    have hprod : OpNormLe (M₁ * D₀) ((C_D + 1) * ε⁻¹) := by
      have hmul := opNormLe_mul hM1 hD0
      have heq : (ε * t)⁻¹ * ((C_D + 1) * t) = (C_D + 1) * ε⁻¹ := by field_simp [hε0.ne', ht.ne']
      rwa [heq] at hmul
    have hstep := hprod.2 (M₀ *ᵥ Pi.single i 1); rw [hnorm] at hstep
    have htri := vecNorm_add_le (M₀ *ᵥ Pi.single i 1) ((M₁ * D₀) *ᵥ (M₀ *ᵥ Pi.single i 1))
    rw [← hsplit, hnorm] at htri
    nlinarith only [htri, hstep, h1_le_inv, Real.sqrt_nonneg (q i / t)]
  have hcol_bound : ∀ i, vecNorm (R_eps *ᵥ Pi.single i 1) ≤ (C_D + 2) * ε⁻¹ * Real.sqrt (q i / t) :=
    fun i => hstep_gen hresL hRe_op hΔ_op i (hR_col i)
  have hrow_bound : ∀ i, vecNorm (R_epsᴴ *ᵥ Pi.single i 1) ≤ (C_D + 2) * ε⁻¹ * Real.sqrt (q i / t) :=
    fun i => hstep_gen (by simpa [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, Matrix.mul_assoc] using congrArg Matrix.conjTranspose hresR)
      (opNormLe_conjTranspose hRe_op) (opNormLe_conjTranspose hΔ_op) i (hR_row i)
  have hentry_bound : ∀ x y, ‖(R_eps - R) x y‖ ≤ (C_D + 2) * (C_D + 1) * ε⁻¹ * Real.sqrt (q x * q y) := fun x y => by
    have hent : (R_eps - R) x y = cInner (R_epsᴴ *ᵥ Pi.single x 1) (Δ *ᵥ (R *ᵥ Pi.single y 1)) := by
      rw [← cInner_mulVec_right, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← hresL]; simp [cInner, Pi.single_apply]
    rw [hent]
    calc ‖cInner (R_epsᴴ *ᵥ Pi.single x 1) (Δ *ᵥ (R *ᵥ Pi.single y 1))‖
        ≤ ((C_D + 2) * ε⁻¹ * Real.sqrt (q x / t)) * (((C_D + 1) * t) * Real.sqrt (q y / t)) :=
          (norm_cInner_le _ _).trans (mul_le_mul (hrow_bound x) (by simpa only [hR_col y] using hΔ_op.2 (R *ᵥ Pi.single y 1))
            (vecNorm_nonneg _) (by positivity))
      _ = (C_D + 2) * (C_D + 1) * ε⁻¹ * (t * (Real.sqrt (q x / t) * Real.sqrt (q y / t))) := by ring
      _ = (C_D + 2) * (C_D + 1) * ε⁻¹ * Real.sqrt (q x * q y) := by
          congr 1; rw [← Real.sqrt_mul (div_nonneg (hq_nn x) ht.le), div_mul_div_comm, ← pow_two,
            Real.sqrt_div (mul_nonneg (hq_nn x) (hq_nn y)), Real.sqrt_sq ht.le, mul_div_cancel₀ _ ht.ne']
  refine ⟨hcol_bound, hentry_bound, fun i => ?_⟩
  have hdiag := hentry_bound i i; rw [Real.sqrt_mul_self (hq_nn i)] at hdiag
  have him : (R_eps i i).im - q i = ((R_eps - R) i i).im := by simp [q]
  nlinarith only [him, Complex.im_le_norm ((R_eps - R) i i), hdiag, h1_le_inv, hq_nn i]

/-- **Exact Block-Resolvent Identity:**
`Y = I_B + z R_{BB}`, `Yinv = I_B - z Z_{BB}`, `Y * Yinv = 1`, `Yinv * Y = 1`, and
`(Z - R)_{S₁, S₂} = - z • (R_{S₁, B} * Yinv * R_{B, S₂})`. -/
theorem block_resolvent_identity (A_op R Z : Matrix Ω Ω ℂ) (z : ℂ) (B S₁ S₂ : Finset Ω)
    (hAR : A_op * R = 1) (hRA : R * A_op = 1)
    (hAZ : (A_op + z • projMat B) * Z = 1) (hZA : Z * (A_op + z • projMat B) = 1) :
    let Y : Matrix {i // i ∈ B} {i // i ∈ B} ℂ := 1 + z • submat R B B
    let Yinv : Matrix {i // i ∈ B} {i // i ∈ B} ℂ := 1 - z • submat Z B B
    Y * Yinv = 1 ∧ Yinv * Y = 1 ∧
      submat (Z - R) S₁ S₂ = (-z) • (submat R S₁ B * Yinv * submat R B S₂) := by
  intro Y Yinv
  have hZR1 : Z - R = (-z) • (R * projMat B * Z) := by
    have h1 : A_op * Z = 1 - z • (projMat B * Z) := eq_sub_of_add_eq (by simpa [Matrix.add_mul, Matrix.smul_mul] using hAZ)
    calc Z - R = R * (A_op * Z) - R * 1 := by rw [← Matrix.mul_assoc, hRA, Matrix.one_mul, Matrix.mul_one]
      _ = -(R * (z • (projMat B * Z))) := by rw [h1, Matrix.mul_sub]; abel
      _ = (-z) • (R * projMat B * Z) := by rw [Matrix.mul_smul, neg_smul, Matrix.mul_assoc]
  have hZR2 : Z - R = (-z) • (Z * projMat B * R) := by
    have h1 : Z * A_op = 1 - z • (Z * projMat B) := eq_sub_of_add_eq (by simpa [Matrix.mul_add, Matrix.mul_smul] using hZA)
    calc Z - R = (Z * A_op) * R - 1 * R := by rw [Matrix.mul_assoc, hAR, Matrix.mul_one, Matrix.one_mul]
      _ = -(z • (Z * projMat B) * R) := by rw [h1, Matrix.sub_mul]; abel
      _ = (-z) • (Z * projMat B * R) := by rw [Matrix.smul_mul, neg_smul]
  have hsub_mul : ∀ (M N : Matrix Ω Ω ℂ) (T₁ T₂ : Finset Ω),
      submat (M * projMat B * N) T₁ T₂ = submat M T₁ B * submat N B T₂ := fun M N T₁ T₂ => by
    ext i j; change ∑ b : Ω, (M * projMat B) i.1 b * N b j.1 = ∑ b : {x // x ∈ B}, M i.1 b.1 * N b.1 j.1
    rw [← Finset.sum_subset (Finset.subset_univ B)]
    · rw [← Finset.sum_coe_sort B (fun b => (M * projMat B) i.1 b * N b j.1)]
      exact Finset.sum_congr rfl fun b _ => by rw [projMat, Matrix.mul_diagonal]; simp [b.2]
    · intro b _ hb; rw [projMat, Matrix.mul_diagonal]; simp [hb]
  have hB1 : submat R B B - submat Z B B = z • (submat R B B * submat Z B B) := by
    have h := congrArg (fun M => -submat M B B) hZR1
    change -(submat Z B B - submat R B B) = -((-z) • submat (R * projMat B * Z) B B) at h
    simpa [neg_sub, neg_smul, hsub_mul] using h
  have hB2 : submat R B B - submat Z B B = z • (submat Z B B * submat R B B) := by
    have h := congrArg (fun M => -submat M B B) hZR2
    change -(submat Z B B - submat R B B) = -((-z) • submat (Z * projMat B * R) B B) at h
    simpa [neg_sub, neg_smul, hsub_mul] using h
  have hYYinv : Y * Yinv = 1 := by
    have h1 : z • submat R B B - z • submat Z B B = z • (z • (submat R B B * submat Z B B)) := by rw [← smul_sub, hB1]
    simp only [Y, Yinv, Matrix.add_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul, smul_add]
    calc 1 + z • submat R B B - (z • submat Z B B + z • (z • (submat R B B * submat Z B B)))
        = 1 + (z • submat R B B - z • submat Z B B - z • (z • (submat R B B * submat Z B B))) := by abel
      _ = 1 := by rw [h1, sub_self, add_zero]
  have hYinvY : Yinv * Y = 1 := by
    have h1 : z • submat R B B - z • submat Z B B = z • (z • (submat Z B B * submat R B B)) := by rw [← smul_sub, hB2]
    simp only [Y, Yinv, Matrix.sub_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul, smul_sub]
    calc 1 - z • submat Z B B + (z • submat R B B - z • (z • (submat Z B B * submat R B B)))
        = 1 + (z • submat R B B - z • submat Z B B - z • (z • (submat Z B B * submat R B B))) := by abel
      _ = 1 := by rw [h1, sub_self, add_zero]
  refine ⟨hYYinv, hYinvY, ?_⟩
  have hBS2 : Y * submat Z B S₂ = submat R B S₂ := by
    have hsub1 := congrArg (fun M => submat M B S₂) hZR1
    change submat Z B S₂ - submat R B S₂ = (-z) • submat (R * projMat B * Z) B S₂ at hsub1
    rw [hsub_mul] at hsub1
    simp only [Y, Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul]; rw [← sub_eq_zero]
    calc submat Z B S₂ + z • (submat R B B * submat Z B S₂) - submat R B S₂
        = (submat Z B S₂ - submat R B S₂) + z • (submat R B B * submat Z B S₂) := by abel
      _ = 0 := by rw [hsub1, neg_smul, neg_add_cancel]
  have hZBS2 : submat Z B S₂ = Yinv * submat R B S₂ := by rw [← hBS2, ← Matrix.mul_assoc, hYinvY, Matrix.one_mul]
  have hS12 := congrArg (fun M => submat M S₁ S₂) hZR1
  change submat (Z - R) S₁ S₂ = (-z) • submat (R * projMat B * Z) S₁ S₂ at hS12
  rw [hS12, hsub_mul, hZBS2, Matrix.mul_assoc]
private lemma hsNormSq_submat_le_sum_im_col {H₀ G : Matrix Ω Ω ℂ} {d : Ω → ℂ}
    (hH₀ : H₀.IsHermitian) (E : ℝ) (hd : ∀ i, 0 ≤ (d i).im)
    (hAG : (H₀ - (E : ℂ) • 1 - Matrix.diagonal d) * G = 1) (hGA : G * (H₀ - (E : ℂ) • 1 - Matrix.diagonal d) = 1)
    (S₁ S₂ : Finset Ω) {c : ℝ} (hS₁ : ∀ a ∈ S₁, c ≤ (d a).im) :
    c * hsNormSq (submat G S₁ S₂) ≤ ∑ b ∈ S₂, (G b b).im := by
  unfold hsNormSq; rw [Finset.sum_comm, Finset.mul_sum, ← Finset.sum_coe_sort S₂]
  refine Finset.sum_le_sum fun b _ => ?_
  rw [(im_diag_eq_sum_dissipative hH₀ E hAG hGA b.1).1, Finset.mul_sum]
  calc ∑ a : {i // i ∈ S₁}, c * ‖submat G S₁ S₂ a b‖ ^ 2
      ≤ ∑ a : {i // i ∈ S₁}, (d a.1).im * ‖G a.1 b.1‖ ^ 2 :=
        Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_right (hS₁ a.1 a.2) (sq_nonneg _)
    _ = ∑ a ∈ S₁, (d a).im * ‖G a b.1‖ ^ 2 := Finset.sum_coe_sort S₁ (fun a => (d a).im * ‖G a b.1‖ ^ 2)
    _ ≤ ∑ i : Ω, (d i).im * ‖G i b.1‖ ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S₁) fun i _ _ => mul_nonneg (hd i) (sq_nonneg _)
private lemma hsNormSq_submat_le_sum_im_row {H₀ G : Matrix Ω Ω ℂ} {d : Ω → ℂ}
    (hH₀ : H₀.IsHermitian) (E : ℝ) (hd : ∀ i, 0 ≤ (d i).im)
    (hAG : (H₀ - (E : ℂ) • 1 - Matrix.diagonal d) * G = 1) (hGA : G * (H₀ - (E : ℂ) • 1 - Matrix.diagonal d) = 1)
    (S₁ S₂ : Finset Ω) {c : ℝ} (hS₂ : ∀ a ∈ S₂, c ≤ (d a).im) :
    c * hsNormSq (submat G S₁ S₂) ≤ ∑ b ∈ S₁, (G b b).im := by
  unfold hsNormSq; rw [Finset.mul_sum, ← Finset.sum_coe_sort S₁]
  refine Finset.sum_le_sum fun b _ => ?_
  rw [(im_diag_eq_sum_dissipative hH₀ E hAG hGA b.1).2, Finset.mul_sum]
  calc ∑ a : {i // i ∈ S₂}, c * ‖submat G S₁ S₂ b a‖ ^ 2
      ≤ ∑ a : {i // i ∈ S₂}, (d a.1).im * ‖G b.1 a.1‖ ^ 2 :=
        Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_right (hS₂ a.1 a.2) (sq_nonneg _)
    _ = ∑ a ∈ S₂, (d a).im * ‖G b.1 a‖ ^ 2 := Finset.sum_coe_sort S₂ (fun a => (d a).im * ‖G b.1 a‖ ^ 2)
    _ ≤ ∑ i : Ω, (d i).im * ‖G b.1 i‖ ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S₂) fun i _ _ => mul_nonneg (hd i) (sq_nonneg _)

/-- **Exact `ε`-Free Trace Norm Cancellation Theorem:**
`‖(Z - V)_{AA}‖₁ ≤ (18 C_3 / c_A) ∑_{b ∈ B} q_b`, with exact cancellation of `ε` and `ε⁻¹`. -/
theorem eps_free_traceNorm_bound {H₀ R V Z : Matrix Ω Ω ℂ} {w : Ω → ℂ}
    (hH₀ : H₀.IsHermitian) (E : ℝ) (A G : Finset Ω) (hAG_sub : A ⊆ G)
    {t ε c_A C_W : ℝ} (ht : 0 < t) (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hcA : 0 < c_A) (hCW : 0 ≤ C_W)
    (hw_norm : ∀ i, ‖w i‖ ≤ C_W) (hw_im : ∀ i, 0 ≤ (w i).im) (hw_A : ∀ i ∈ A, c_A ≤ (w i).im)
    (hR1 : (H₀ - (E : ℂ) • 1 - Matrix.diagonal (fun _ => Complex.I * (t : ℂ))) * R = 1)
    (hR2 : R * (H₀ - (E : ℂ) • 1 - Matrix.diagonal (fun _ => Complex.I * (t : ℂ))) = 1)
    (hV1 : (H₀ - (E : ℂ) • 1 - Matrix.diagonal (fun i => (t : ℂ) * w i + Complex.I * (ε * t : ℂ))) * V = 1)
    (hV2 : V * (H₀ - (E : ℂ) • 1 - Matrix.diagonal (fun i => (t : ℂ) * w i + Complex.I * (ε * t : ℂ))) = 1)
    (hZ1 : (H₀ - (E : ℂ) • 1 - Matrix.diagonal (fun i => (t : ℂ) * w i +
      if i ∈ G then Complex.I * (ε * t : ℂ) else 0)) * Z = 1)
    (hZ2 : Z * (H₀ - (E : ℂ) • 1 - Matrix.diagonal (fun i => (t : ℂ) * w i +
      if i ∈ G then Complex.I * (ε * t : ℂ) else 0)) = 1) :
    let B : Finset Ω := Gᶜ
    let q : Ω → ℝ := fun i => (R i i).im
    let C₃ : ℝ := 1 + (C_W + 2) * (C_W + 1)
    traceNorm (submat (Z - V) A A) ≤ (18 * C₃ / c_A) * ∑ b ∈ B, q b := by
  intro B q C₃
  let dV : Ω → ℂ := fun i => (t : ℂ) * w i + Complex.I * (ε * t : ℂ)
  let dZ : Ω → ℂ := fun i => (t : ℂ) * w i + if i ∈ G then Complex.I * (ε * t : ℂ) else 0
  let A_op : Matrix Ω Ω ℂ := H₀ - (E : ℂ) • 1 - Matrix.diagonal dV
  have hZ_op : A_op + (Complex.I * (ε * t : ℂ)) • projMat B = H₀ - (E : ℂ) • 1 - Matrix.diagonal dZ := by
    ext i j; by_cases hij : i = j
    · subst hij; by_cases hi : i ∈ G
      · simp [A_op, dV, dZ, projMat, B, hi]
      · simp [A_op, dV, dZ, projMat, B, hi]; ring
    · simp [A_op, dV, dZ, projMat, hij]
  obtain ⟨hYYinv, hYinvY, hblock⟩ :=
    block_resolvent_identity A_op V Z (Complex.I * (ε * t : ℂ)) B A A hV1 hV2 (by rwa [hZ_op]) (by rwa [hZ_op])
  let Y : Matrix {i // i ∈ B} {i // i ∈ B} ℂ := 1 + (Complex.I * (ε * t : ℂ)) • submat V B B
  let Yinv : Matrix {i // i ∈ B} {i // i ∈ B} ℂ := 1 - (Complex.I * (ε * t : ℂ)) • submat Z B B
  obtain ⟨Y_hi, Y_lo, W_hi, hYsplit, hYhi_op, hYlo_ker, hYlo_codim⟩ := exists_inv_svd_split Y Yinv hYYinv hYinvY
  let zc : ℂ := -(Complex.I * (ε * t : ℂ))
  have hzc_norm : ‖zc‖ = ε * t := by simp [zc, abs_of_pos hε0, abs_of_pos ht]
  let L₁ := zc • (submat V A B * Y_hi * submat V B A)
  let L₂ := zc • (submat V A B * Y_lo * submat V B A)
  have hLsum : submat (Z - V) A A = L₁ + L₂ := by
    rw [show submat (Z - V) A A = zc • (submat V A B * Yinv * submat V B A) from hblock,
      hYsplit, Matrix.mul_add, Matrix.add_mul, smul_add]
  have hdV_im : ∀ i, (dV i).im = t * (w i).im + ε * t := fun i => by simp [dV]
  have hdZ_im : ∀ i, (dZ i).im = t * (w i).im + if i ∈ G then ε * t else 0 := fun i => by by_cases hi : i ∈ G <;> simp [dZ, hi]
  have hdV_nn : ∀ i, 0 ≤ (dV i).im := fun i => by rw [hdV_im]; exact add_nonneg (mul_nonneg ht.le (hw_im i)) (mul_nonneg hε0.le ht.le)
  have hdZ_nn : ∀ i, 0 ≤ (dZ i).im := fun i => by
    rw [hdZ_im]; by_cases hi : i ∈ G <;> simp [hi]
    · exact add_nonneg (mul_nonneg ht.le (hw_im i)) (mul_nonneg hε0.le ht.le)
    · exact mul_nonneg ht.le (hw_im i)
  have hdV_A : ∀ i ∈ A, c_A * t ≤ (dV i).im := fun i hi => by rw [hdV_im]; nlinarith [hw_A i hi, mul_pos hε0 ht]
  have hdV_B : ∀ b ∈ B, ε * t ≤ (dV b).im := fun b _ => by rw [hdV_im]; linarith [mul_nonneg ht.le (hw_im b)]
  have hdZ_A : ∀ i ∈ A, c_A * t ≤ (dZ i).im := fun i hi => by
    rw [hdZ_im]; simp only [hAG_sub hi, ↓reduceIte]; nlinarith [hw_A i hi, mul_pos hε0 ht]
  have hVAB_hs := hsNormSq_submat_le_sum_im_col hH₀ E hdV_nn hV1 hV2 A B hdV_A
  have hVBA_hs := hsNormSq_submat_le_sum_im_row hH₀ E hdV_nn hV1 hV2 B A hdV_A
  have hVBB_hs := hsNormSq_submat_le_sum_im_row hH₀ E hdV_nn hV1 hV2 B B hdV_B
  have hL1_tr : traceNorm L₁ ≤ (2 / c_A) * ε * ∑ b ∈ B, (V b b).im := by
    have h1 : traceNorm L₁ ≤ ε * t * (hsNorm (submat V A B * Y_hi) * hsNorm (submat V B A)) :=
      (traceNorm_smul_le _ _).trans (by rw [hzc_norm]; exact mul_le_mul_of_nonneg_left (traceNorm_mul_le_hsNorm _ _) (by positivity))
    have h2 : hsNorm (submat V A B * Y_hi) ≤ 2 * hsNorm (submat V A B) := by
      rw [hsNorm, hsNorm, ← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2), ← Real.sqrt_mul (by norm_num)]
      exact Real.sqrt_le_sqrt (by linarith [hsNormSq_mul_le_hsNormSq_mul_opNormSq (A := submat V A B) hYhi_op])
    have hamgm : 2 * (hsNorm (submat V A B) * hsNorm (submat V B A)) ≤ (2 / (c_A * t)) * ∑ b ∈ B, (V b b).im := by
      have hsum_hs : hsNormSq (submat V A B) + hsNormSq (submat V B A) ≤ (2 / (c_A * t)) * ∑ b ∈ B, (V b b).im := by
        rw [div_mul_eq_mul_div, le_div_iff₀ (mul_pos hcA ht)]; linarith
      nlinarith [sq_nonneg (hsNorm (submat V A B) - hsNorm (submat V B A)), hsNorm_sq (submat V A B), hsNorm_sq (submat V B A)]
    calc traceNorm L₁ ≤ ε * t * (2 * (hsNorm (submat V A B) * hsNorm (submat V B A))) := by
          nlinarith [mul_le_mul_of_nonneg_right h2 (hsNorm_nonneg (submat V B A)), mul_pos hε0 ht]
      _ ≤ ε * t * ((2 / (c_A * t)) * ∑ b ∈ B, (V b b).im) := mul_le_mul_of_nonneg_left hamgm (by positivity)
      _ = (2 / c_A) * ε * ∑ b ∈ B, (V b b).im := by field_simp [hcA.ne', ht.ne']
  have hZAA_op : OpNormLe (submat Z A A) (c_A * t)⁻¹ := by
    simpa [Real.sqrt_mul_self (mul_pos hcA ht).le] using opNormLe_submat_of_dissipative hH₀ E hdZ_nn hZ1 hZ2 A A (mul_pos hcA ht) (mul_pos hcA ht) hdZ_A hdZ_A
  have hVAA_op : OpNormLe (submat V A A) (c_A * t)⁻¹ := by
    simpa [Real.sqrt_mul_self (mul_pos hcA ht).le] using opNormLe_submat_of_dissipative hH₀ E hdV_nn hV1 hV2 A A (mul_pos hcA ht) (mul_pos hcA ht) hdV_A hdV_A
  have hVAB_op := opNormLe_submat_of_dissipative hH₀ E hdV_nn hV1 hV2 A B (mul_pos hcA ht) (mul_pos hε0 ht) hdV_A hdV_B
  have hVBA_op := opNormLe_submat_of_dissipative hH₀ E hdV_nn hV1 hV2 B A (mul_pos hε0 ht) (mul_pos hcA ht) hdV_B hdV_A
  have hL1_op : OpNormLe L₁ (2 * (c_A * t)⁻¹) := by
    have hmul := opNormLe_smul zc (opNormLe_mul (opNormLe_mul hVAB_op hYhi_op) hVBA_op)
    have hconst : ‖zc‖ * ((Real.sqrt (c_A * t * (ε * t)))⁻¹ * 2 * (Real.sqrt (ε * t * (c_A * t)))⁻¹) = 2 * (c_A * t)⁻¹ := by
      rw [hzc_norm, mul_comm (ε * t) (c_A * t)]
      have hne : Real.sqrt (c_A * t * (ε * t)) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
      field_simp [hne, hcA.ne', ht.ne', hε0.ne']; rw [Real.sq_sqrt (by positivity)]
    rwa [hconst] at hmul
  have hL2_op : OpNormLe L₂ (4 * (c_A * t)⁻¹) := by
    rw [show L₂ = submat Z A A - submat V A A - L₁ by rw [show submat Z A A - submat V A A = submat (Z - V) A A from rfl, hLsum]; abel]
    have h := opNormLe_sub (opNormLe_sub hZAA_op hVAA_op) hL1_op
    rwa [show (c_A * t)⁻¹ + (c_A * t)⁻¹ + 2 * (c_A * t)⁻¹ = 4 * (c_A * t)⁻¹ by ring] at h
  let S_lo := Finset.univ.filter (fun j : {i // i ∈ B} => (Matrix.isHermitian_conjTranspose_mul_self Y).eigenvalues j < (1 / 4 : ℝ))
  have hSlo_bound : (S_lo.card : ℝ) ≤ 4 * ε * t * ∑ b ∈ B, (V b b).im := by
    let hYY := Matrix.isHermitian_conjTranspose_mul_self Y
    have hterm : ∀ j ∈ S_lo, (1 : ℝ) ≤ 4 * (ε * t) ^ 2 * vecNormSq (submat V B B *ᵥ ⇑(hYY.eigenvectorBasis j)) := fun j hj => by
      let u := ⇑(hYY.eigenvectorBasis j)
      have hYu : vecNorm (Y *ᵥ u) < 1 / 2 := by
        rw [vecNorm_mulVec_eigenvectorBasis_gram Y j]
        exact (Real.sqrt_lt_sqrt (Matrix.eigenvalues_conjTranspose_mul_self_nonneg Y j) (Finset.mem_filter.mp hj).2).trans_eq (by norm_num)
      have htri : vecNorm u - vecNorm (Y *ᵥ u) ≤ (ε * t) * vecNorm (submat V B B *ᵥ u) := by
        have h1 := abs_vecNorm_sub_le u (Y *ᵥ u)
        rw [show u - Y *ᵥ u = zc • (submat V B B *ᵥ u) by simp [Y, zc, Matrix.add_mulVec, Matrix.smul_mulVec], vecNorm_smul, hzc_norm] at h1
        exact h1
      have hhalf : (1 / 2 : ℝ) ≤ (ε * t) * vecNorm (submat V B B *ᵥ u) := by linarith [vecNorm_eigenvectorBasis hYY j]
      have hsq := sq_le_sq' (by linarith [mul_nonneg (mul_nonneg hε0.le ht.le) (vecNorm_nonneg (submat V B B *ᵥ u))]) hhalf
      rw [mul_pow, vecNorm_sq] at hsq; nlinarith
    have hsum : (S_lo.card : ℝ) ≤ 4 * (ε * t) ^ 2 * hsNormSq (submat V B B) := by
      rw [hsNormSq_eq_sum_eigenvectorBasis hYY (submat V B B), Finset.mul_sum]
      exact (by simp : (S_lo.card : ℝ) = ∑ _j ∈ S_lo, (1 : ℝ)).trans_le ((Finset.sum_le_sum hterm).trans
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S_lo) fun _ _ _ => mul_nonneg (by positivity) (vecNormSq_nonneg _)))
    nlinarith [mul_pos hε0 ht]
  have hL2_tr : traceNorm L₂ ≤ (16 / c_A) * ε * ∑ b ∈ B, (V b b).im := by
    let W_A := W_hi.comap (Matrix.mulVecLin (submat V B A))
    have htr := traceNorm_le_of_ker_codim L₂ hL2_op W_A (fun x hx => by
      have h0 : Y_lo *ᵥ (submat V B A *ᵥ x) = 0 := hYlo_ker _ hx
      simp only [L₂, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec]; rw [h0, Matrix.mulVec_zero, smul_zero])
      (comap_codim_le (Matrix.mulVecLin (submat V B A)) W_hi hYlo_codim)
    calc traceNorm L₂ ≤ (4 * ε * t * ∑ b ∈ B, (V b b).im) * (4 * (c_A * t)⁻¹) :=
          htr.trans (mul_le_mul_of_nonneg_right hSlo_bound (by positivity))
      _ = (16 / c_A) * ε * ∑ b ∈ B, (V b b).im := by field_simp [hcA.ne', ht.ne']; ring
  have hcomp := (pointwise_resolvent_comparisons hH₀ E ht hε0 hε1 hCW hw_norm hw_im hR1 hR2 hV1 hV2).2.2
  have him_sum : ε * ∑ b ∈ B, (V b b).im ≤ C₃ * ∑ b ∈ B, q b := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun b _ => ?_
    have heq : ε * (C₃ * ε⁻¹ * q b) = C₃ * q b := by field_simp [hε0.ne']
    nlinarith [mul_le_mul_of_nonneg_left (hcomp b) hε0.le]
  calc traceNorm (submat (Z - V) A A) ≤ traceNorm L₁ + traceNorm L₂ := by rw [hLsum]; exact traceNorm_add_le L₁ L₂
    _ ≤ (2 / c_A) * ε * ∑ b ∈ B, (V b b).im + (16 / c_A) * ε * ∑ b ∈ B, (V b b).im := add_le_add hL1_tr hL2_tr
    _ = (18 / c_A) * (ε * ∑ b ∈ B, (V b b).im) := by ring
    _ ≤ (18 * C₃ / c_A) * ∑ b ∈ B, q b := by
        rw [show (18 * C₃ / c_A) * ∑ b ∈ B, q b = (18 / c_A) * (C₃ * ∑ b ∈ B, q b) by ring]
        exact mul_le_mul_of_nonneg_left him_sum (by positivity)

/-- **Trace-to-Shifted-Diagonal Duality:**
`∑ x, |L_{x, x + h}| ≤ ‖L‖₁`. -/
theorem sum_shifted_diag_le_traceNorm [AddCommGroup Ω] (L : Matrix Ω Ω ℂ) (h : Ω) :
    ∑ x : Ω, ‖L x (x + h)‖ ≤ traceNorm L := by
  let phase : Ω → ℂ := fun x => if L x (x + h) = 0 then 1 else star (L x (x + h)) / (‖L x (x + h)‖ : ℂ)
  have hphase_norm : ∀ x, star (phase x) * phase x = 1 := fun x => by
    simp only [phase]; by_cases hz : L x (x + h) = 0
    · simp [hz]
    · simp only [hz, ↓reduceIte, Complex.star_def, map_div₀, Complex.conj_conj, Complex.conj_ofReal]
      have hne : (‖L x (x + h)‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)
      field_simp [hne]; rw [mul_comm, Complex.conj_mul']
  let U : Matrix Ω Ω ℂ := Matrix.of fun y x => if y = x + h then phase x else 0
  have hU_unitary : Uᴴ * U = 1 := by
    ext x₁ x₂; rw [Matrix.mul_apply]
    simp_rw [show ∀ y, Uᴴ x₁ y * U y x₂ = star (if y = x₁ + h then phase x₁ else 0) * (if y = x₂ + h then phase x₂ else 0) from
      fun y => by simp [U, Matrix.conjTranspose_apply]]
    by_cases hx : x₁ = x₂
    · subst hx
      simp_rw [show ∀ y, star (if y = x₁ + h then phase x₁ else 0) * (if y = x₁ + h then phase x₁ else 0) =
        if y = x₁ + h then star (phase x₁) * phase x₁ else 0 from fun y => by by_cases hy : y = x₁ + h <;> simp [hy]]
      rw [Finset.sum_ite_eq']; simpa [Matrix.one_apply_eq] using hphase_norm x₁
    · rw [Matrix.one_apply_ne hx]; refine Finset.sum_eq_zero fun y _ => ?_
      by_cases hy1 : y = x₁ + h
      · simp [show y ≠ x₂ + h from fun h2 => hx (add_right_cancel (hy1.symm.trans h2))]
      · simp [hy1]
  have htr : Matrix.trace (U * L) = ((∑ x : Ω, ‖L x (x + h)‖ : ℝ) : ℂ) := by
    rw [Matrix.trace, Complex.ofReal_sum]
    simp_rw [show ∀ y, (U * L).diag y = ∑ x : Ω, (if y = x + h then phase x else 0) * L x y from
      fun y => by simp [Matrix.diag, Matrix.mul_apply, U]]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun x _ => ?_
    simp_rw [show ∀ y, (if y = x + h then phase x else 0) * L x y = if y = x + h then phase x * L x (x + h) else 0 from
      fun y => by by_cases hy : y = x + h <;> simp [hy]]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, phase]
    by_cases hz : L x (x + h) = 0
    · simp [hz]
    · simp only [hz, ↓reduceIte]
      have hne : (‖L x (x + h)‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)
      field_simp [hne]; rw [Complex.star_def, Complex.conj_mul']
  have hle := norm_trace_mul_le_traceNorm U L (opNormLe_of_unitary U hU_unitary)
  rwa [htr, Complex.norm_of_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _)] at hle
end BoundaryContraction

/-! ## Section 3: Compressed-Resolvent Peak Mass `(1)`, Independent-Omission Absorption `(2)`,
## and Stretched-Exponential Level Summation `(5)` -/
section PeakMassAndAbsorption
variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω]

/-- **Peak-Site Splitting:**
`(1/2) q_i ≤ t ‖R_{B, i}‖² + 2 t ‖(Z - R)_{G, i}‖²`. -/
theorem peak_site_splitting (R Z : Matrix Ω Ω ℂ) (G : Finset Ω) (i : Ω)
    {t M K C₃ : ℝ} {n : ℕ} (ht : 0 < t)
    (hq_def : (R i i).im = t * ∑ j : Ω, ‖R j i‖ ^ 2)
    (hq_gt : M < (R i i).im) (hMK : K ^ n ≤ M)
    (hZ_col : t * ∑ g ∈ G, ‖Z g i‖ ^ 2 ≤ C₃ ^ (2 * n)) (hK : 2 * C₃ ^ (2 * n) ≤ K ^ n / 2) :
    (1 / 2 : ℝ) * (R i i).im ≤ t * ∑ b ∈ Gᶜ, ‖R b i‖ ^ 2 + 2 * t * ∑ g ∈ G, ‖(Z - R) g i‖ ^ 2 := by
  have hpart : ∑ j : Ω, ‖R j i‖ ^ 2 = ∑ b ∈ Gᶜ, ‖R b i‖ ^ 2 + ∑ g ∈ G, ‖R g i‖ ^ 2 := by rw [add_comm, Finset.sum_add_sum_compl]
  have htri : ∑ g ∈ G, ‖R g i‖ ^ 2 ≤ 2 * ∑ g ∈ G, ‖Z g i‖ ^ 2 + 2 * ∑ g ∈ G, ‖(Z - R) g i‖ ^ 2 := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun g _ => ?_
    have h1 : ‖R g i‖ ≤ ‖Z g i‖ + ‖(Z - R) g i‖ := by rw [show R g i = Z g i - (Z - R) g i by simp]; exact norm_sub_le _ _
    have hsq := sq_le_sq' (by linarith [norm_nonneg (R g i), norm_nonneg (Z g i), norm_nonneg ((Z - R) g i)]) h1
    nlinarith [sq_nonneg (‖Z g i‖ - ‖(Z - R) g i‖)]
  have hq_le : (R i i).im ≤ t * ∑ b ∈ Gᶜ, ‖R b i‖ ^ 2 + 2 * (t * ∑ g ∈ G, ‖Z g i‖ ^ 2) + 2 * t * ∑ g ∈ G, ‖(Z - R) g i‖ ^ 2 := by
    rw [hq_def, hpart, mul_add]; nlinarith [mul_le_mul_of_nonneg_left htri ht.le]
  linarith

/-- **Compressed-Resolvent Peak-Mass Inequality
and Crude Trace Bound `≤ 6 * 128 * ∑_{b ∈ B} q_b`:**
Proved completely unconditionally via `exists_inv_svd_split` and `eigCount`. -/
theorem compressed_resolvent_peak_mass {H₀ R Z S_D : Matrix Ω Ω ℂ}
    (hH₀ : H₀.IsHermitian) (E : ℝ) (G : Finset Ω)
    {t M K C₃ : ℝ} {n : ℕ} (ht : 0 < t) (hMK : K ^ n ≤ M) (hK : 2 * C₃ ^ (2 * n) ≤ K ^ n / 2)
    (hR1 : (H₀ - (E : ℂ) • 1 - Matrix.diagonal (fun _ => Complex.I * (t : ℂ))) * R = 1)
    (hR2 : R * (H₀ - (E : ℂ) • 1 - Matrix.diagonal (fun _ => Complex.I * (t : ℂ))) = 1)
    (hZ1 : (H₀ - (E : ℂ) • 1 - Matrix.diagonal (fun i => if i ∈ G then Complex.I * (t : ℂ) else 0)) * Z = 1)
    (hZ2 : Z * (H₀ - (E : ℂ) • 1 - Matrix.diagonal (fun i => if i ∈ G then Complex.I * (t : ℂ) else 0)) = 1)
    (hZ_col : ∀ i ∈ G, t * ∑ g ∈ G, ‖Z g i‖ ^ 2 ≤ C₃ ^ (2 * n))
    (hSD_herm : S_D.IsHermitian) (hSD_sq : S_D * S_D = (t : ℂ) • matIm R) :
    let B : Finset Ω := Gᶜ
    let q : Ω → ℝ := fun i => (R i i).im
    let F : Finset Ω := Finset.univ.filter (fun i => M < q i)
    let hM_B := (sandwich_projMat_psd hSD_herm B).isHermitian
    ∑ i ∈ F, q i ≤ 128 * (∑ i ∈ B ∩ F, q i + t * hsNormSq (submat R B F) + t⁻¹ * (eigCount (1 / 4 : ℝ) hM_B : ℝ)) ∧
    128 * (∑ i ∈ B ∩ F, q i + t * hsNormSq (submat R B F) + t⁻¹ * (eigCount (1 / 4 : ℝ) hM_B : ℝ)) ≤
      6 * 128 * ∑ b ∈ B, q b := by
  intro B q F hM_B
  have hq_col : ∀ i, q i = t * ∑ j : Ω, ‖R j i‖ ^ 2 := fun i => by
    have h := (im_diag_eq_sum_dissipative hH₀ E hR1 hR2 i).1
    simp only [Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, one_mul, zero_add] at h
    rwa [← Finset.mul_sum] at h
  have hq_row : ∀ i, q i = t * ∑ j : Ω, ‖R i j‖ ^ 2 := fun i => by
    have h := (im_diag_eq_sum_dissipative hH₀ E hR1 hR2 i).2
    simp only [Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, one_mul, zero_add] at h
    rwa [← Finset.mul_sum] at h
  have hq_nn : ∀ i, 0 ≤ q i := fun i => by rw [hq_col i]; exact mul_nonneg ht.le (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  let FG : Finset Ω := F ∩ G
  let A_op : Matrix Ω Ω ℂ := H₀ - (E : ℂ) • 1 - Matrix.diagonal (fun _ => Complex.I * (t : ℂ))
  have hZ_op : A_op + (Complex.I * (t : ℂ)) • projMat B =
      H₀ - (E : ℂ) • 1 - Matrix.diagonal (fun i => if i ∈ G then Complex.I * (t : ℂ) else 0) := by
    ext i j; by_cases hij : i = j
    · subst hij; by_cases hi : i ∈ G <;> simp [A_op, projMat, B, hi]
    · simp [A_op, projMat, hij]
  obtain ⟨hYYinv, hYinvY, hblock⟩ :=
    block_resolvent_identity A_op R Z (Complex.I * (t : ℂ)) B G FG hR1 hR2 (by rwa [hZ_op]) (by rwa [hZ_op])
  let Y : Matrix {i // i ∈ B} {i // i ∈ B} ℂ := 1 + (Complex.I * (t : ℂ)) • submat R B B
  let Yinv : Matrix {i // i ∈ B} {i // i ∈ B} ℂ := 1 - (Complex.I * (t : ℂ)) • submat Z B B
  obtain ⟨Y_hi, Y_lo, W_hi, hYsplit, hYhi_op, hYlo_ker, hYlo_codim⟩ := exists_inv_svd_split Y Yinv hYYinv hYinvY
  let zc : ℂ := -(Complex.I * (t : ℂ))
  have hzc_norm : ‖zc‖ = t := by simp [zc, abs_of_pos ht]
  let T₁ := zc • (submat R G B * Y_hi * submat R B FG)
  let T₂ := zc • (submat R G B * Y_lo * submat R B FG)
  have hTsum : submat (Z - R) G FG = T₁ + T₂ := by
    rw [show submat (Z - R) G FG = zc • (submat R G B * Yinv * submat R B FG) from hblock,
      hYsplit, Matrix.mul_add, Matrix.add_mul, smul_add]
  have hRsub_op : ∀ S₁ S₂ : Finset Ω, OpNormLe (submat R S₁ S₂) t⁻¹ := fun S₁ S₂ => by
    simpa [Real.sqrt_mul_self ht.le] using opNormLe_submat_of_dissipative hH₀ E (fun _ => by simp [ht.le])
      hR1 hR2 S₁ S₂ ht ht (fun _ _ => by simp) (fun _ _ => by simp)
  have hZGFG_op : OpNormLe (submat Z G FG) t⁻¹ := by
    simpa [Real.sqrt_mul_self ht.le] using opNormLe_submat_of_dissipative hH₀ E
      (fun i => by by_cases hi : i ∈ G <;> simp [hi, ht.le]) hZ1 hZ2 G FG ht ht
      (fun i hi => by simp [hi]) (fun j hj => by simp [(Finset.mem_inter.mp hj).2])
  have hT1_hs : hsNormSq T₁ ≤ 4 * hsNormSq (submat R B F) := by
    have hL : OpNormLe (zc • (submat R G B * Y_hi)) 2 := by
      have h := opNormLe_smul zc (opNormLe_mul (hRsub_op G B) hYhi_op)
      rwa [show ‖zc‖ * (t⁻¹ * 2) = 2 by rw [hzc_norm]; field_simp [ht.ne']] at h
    have h1 : hsNormSq T₁ ≤ 4 * hsNormSq (submat R B FG) := by
      simpa [T₁, Matrix.smul_mul, show (2 : ℝ) ^ 2 = 4 by norm_num] using
        hsNormSq_mul_le_opNormSq_mul_hsNormSq (B := submat R B FG) hL
    have hsub : hsNormSq (submat R B FG) ≤ hsNormSq (submat R B F) := Finset.sum_le_sum fun b _ => by
      simp only [submat]; rw [Finset.sum_coe_sort FG (fun j => ‖R b.1 j‖ ^ 2), Finset.sum_coe_sort F (fun j => ‖R b.1 j‖ ^ 2)]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.inter_subset_left (s₁ := F) (s₂ := G)) fun _ _ _ => sq_nonneg _
    nlinarith
  have hT1_op : OpNormLe T₁ (2 * t⁻¹) := by
    have h := opNormLe_smul zc (opNormLe_mul (opNormLe_mul (hRsub_op G B) hYhi_op) (hRsub_op B FG))
    rwa [show ‖zc‖ * (t⁻¹ * 2 * t⁻¹) = 2 * t⁻¹ by rw [hzc_norm]; field_simp [ht.ne']] at h
  have hT2_op : OpNormLe T₂ (4 * t⁻¹) := by
    rw [show T₂ = submat Z G FG - submat R G FG - T₁ by
      rw [show submat Z G FG - submat R G FG = submat (Z - R) G FG from rfl, hTsum]; abel]
    have h := opNormLe_sub (opNormLe_sub hZGFG_op (hRsub_op G FG)) hT1_op
    rwa [show t⁻¹ + t⁻¹ + 2 * t⁻¹ = 4 * t⁻¹ by ring] at h
  let hYY := Matrix.isHermitian_conjTranspose_mul_self Y
  let S_lo := Finset.univ.filter (fun j : {i // i ∈ B} => hYY.eigenvalues j < (1 / 4 : ℝ))
  have hSlo_le : S_lo.card ≤ eigCount (1 / 4 : ℝ) hM_B := by
    let P_SD : Matrix Ω Ω ℂ := projMat B * S_D
    have hgram1 : P_SDᴴ * P_SD = S_D * projMat B * S_D := by
      simp only [P_SD, Matrix.conjTranspose_mul, hSD_herm.eq, projMat_conjTranspose, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (projMat B), projMat_mul_self]
    have hgram2 : P_SD * P_SDᴴ = projMat B * ((t : ℂ) • matIm R) * projMat B := by
      simp only [P_SD, Matrix.conjTranspose_mul, hSD_herm.eq, projMat_conjTranspose, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc S_D S_D, hSD_sq]
    have heq_cnt : eigCount (1 / 4 : ℝ) (Matrix.isHermitian_mul_conjTranspose_self P_SD) = eigCount (1 / 4 : ℝ) hM_B := by
      rw [← eigCount_conjTranspose_mul_self_eq P_SD (by norm_num)]; congr 1
    rw [← heq_cnt]
    let emb : ({i // i ∈ B} → ℂ) →ₗ[ℂ] (Ω → ℂ) :=
      { toFun := fun v i => if hi : i ∈ B then v ⟨i, hi⟩ else 0
        map_add' := fun u v => by funext i; by_cases hi : i ∈ B <;> simp [hi]
        map_smul' := fun c v => by funext i; by_cases hi : i ∈ B <;> simp [hi] }
    have hemb_inj : Function.Injective emb := fun u v h => by funext i; simpa [emb, i.2] using congrFun h i.1
    have hfin : Module.finrank ℂ ((eigSubspace hYY S_lo).map emb) = S_lo.card := by
      have h1 := (LinearEquiv.ofInjective (emb.domRestrict (eigSubspace hYY S_lo))
        (fun x y h => Subtype.ext (hemb_inj h))).finrank_eq.symm
      rw [LinearMap.range_domRestrict] at h1; rw [h1, finrank_eigSubspace hYY S_lo]
    rw [← hfin]; refine finrank_le_eigCount (Matrix.isHermitian_mul_conjTranspose_self P_SD) (1 / 4 : ℝ) _ ?_
    intro x hx; rcases Submodule.mem_map.mp hx with ⟨v, hv, rfl⟩
    by_cases hv0 : v = 0
    · subst hv0; simp [vecNormSq_zero, cInner]
    · have hYv_sq : vecNormSq (Y *ᵥ v) < (1 / 4 : ℝ) * vecNormSq v := by
        have hlt := quadForm_lt_on_eigSubspace hYY (1 / 4 : ℝ) hv hv0
        rwa [← cInner_self_re, cInner_mulVec_left, Matrix.mulVec_mulVec]
      have hYv : vecNorm (Y *ᵥ v) < (1 / 2 : ℝ) * vecNorm v := by
        rw [vecNorm, vecNorm, ← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2), ← Real.sqrt_mul (by norm_num)]
        exact Real.sqrt_lt_sqrt (vecNormSq_nonneg _) (by linarith)
      have htri : vecNorm v - vecNorm (Y *ᵥ v) ≤ t * vecNorm (submat R B B *ᵥ v) := by
        have h1 := abs_vecNorm_sub_le v (Y *ᵥ v)
        rw [show v - Y *ᵥ v = zc • (submat R B B *ᵥ v) by simp [Y, zc, Matrix.add_mulVec, Matrix.smul_mulVec],
          vecNorm_smul, hzc_norm] at h1; exact h1
      have hRBB_sq : (1 / 4 : ℝ) * vecNormSq v ≤ t ^ 2 * vecNormSq (submat R B B *ᵥ v) := by
        have hsq := sq_le_sq' (by linarith [vecNorm_nonneg v, mul_nonneg ht.le (vecNorm_nonneg (submat R B B *ᵥ v))])
          (by linarith : (1 / 2 : ℝ) * vecNorm v ≤ t * vecNorm (submat R B B *ᵥ v))
        rw [mul_pow, mul_pow, vecNorm_sq, vecNorm_sq] at hsq; linarith
      have hemb_norm : vecNormSq (emb v) = vecNormSq v := by
        unfold vecNormSq; rw [← Finset.sum_subset (Finset.subset_univ B)]
        · rw [← Finset.sum_attach B]; exact Finset.sum_congr rfl fun b _ => by simp [emb, b.2]
        · intro i _ hi; simp [emb, hi]
      have hP_emb : projMat B *ᵥ emb v = emb v := by
        ext i; simp only [projMat, Matrix.mulVec_diagonal, emb, LinearMap.coe_mk, AddHom.coe_mk]
        by_cases hi : i ∈ B <;> simp [hi]
      have hquad : (cInner (emb v) ((P_SD * P_SDᴴ) *ᵥ emb v)).re = t ^ 2 * vecNormSq (R *ᵥ emb v) := by
        rw [hgram2, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hP_emb, cInner_mulVec_right,
          projMat_conjTranspose, hP_emb, Matrix.smul_mulVec, cInner_smul_right,
          show ((t : ℂ) * cInner (emb v) ((matIm R) *ᵥ emb v)).re = t * (cInner (emb v) ((matIm R) *ᵥ emb v)).re by simp,
          quadForm_matIm_eq_im_cInner]
        have him := (im_cInner_eq_sum_dissipative hH₀ E hR1 hR2 (emb v)).1
        simp only [Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, one_mul, zero_add] at him
        rw [him, ← Finset.mul_sum]; unfold vecNormSq; ring
      have hsub_le : vecNormSq (submat R B B *ᵥ v) ≤ vecNormSq (R *ᵥ emb v) := by
        unfold vecNormSq
        calc ∑ b : {i // i ∈ B}, ‖(submat R B B *ᵥ v) b‖ ^ 2
            = ∑ b : {i // i ∈ B}, ‖(R *ᵥ emb v) b.1‖ ^ 2 := Finset.sum_congr rfl fun b _ => by
              congr 2; simp only [Matrix.mulVec, dotProduct, submat, emb, LinearMap.coe_mk, AddHom.coe_mk]
              rw [← Finset.sum_subset (Finset.subset_univ B)]
              · rw [← Finset.sum_coe_sort B (fun j => R b.1 j * if hj : j ∈ B then v ⟨j, hj⟩ else 0)]
                exact Finset.sum_congr rfl fun j _ => by simp [j.2]
              · intro j _ hj; simp [hj]
          _ ≤ ∑ i : Ω, ‖(R *ᵥ emb v) i‖ ^ 2 := by
              rw [Finset.sum_coe_sort B (fun b => ‖(R *ᵥ emb v) b‖ ^ 2)]
              exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ B) fun _ _ _ => sq_nonneg _
      rw [hemb_norm, hquad]; nlinarith only [hRBB_sq, hsub_le, sq_nonneg t]
  have hT2_hs : hsNormSq T₂ ≤ (eigCount (1 / 4 : ℝ) hM_B : ℝ) * (4 * t⁻¹) ^ 2 :=
    (hsNormSq_le_of_ker_codim T₂ hT2_op (W_hi.comap (Matrix.mulVecLin (submat R B FG)))
      (fun x hx => by
        have h0 : Y_lo *ᵥ (submat R B FG *ᵥ x) = 0 := hYlo_ker _ hx
        simp only [T₂, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec]; rw [h0, Matrix.mulVec_zero, smul_zero])
      (comap_codim_le (Matrix.mulVecLin (submat R B FG)) W_hi hYlo_codim)).trans
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hSlo_le) (sq_nonneg _))
  have hZR_hs : hsNormSq (submat (Z - R) G FG) ≤ 8 * hsNormSq (submat R B F) + 32 * t⁻¹ ^ 2 * (eigCount (1 / 4 : ℝ) hM_B : ℝ) := by
    have hadd : hsNormSq (submat (Z - R) G FG) ≤ 2 * hsNormSq T₁ + 2 * hsNormSq T₂ := by
      rw [hTsum]; unfold hsNormSq; rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ => ?_; rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun j _ => ?_; simp only [Matrix.add_apply]
      have hsq := sq_le_sq' (by linarith [norm_nonneg (T₁ i j + T₂ i j), norm_nonneg (T₁ i j), norm_nonneg (T₂ i j)])
        (norm_add_le (T₁ i j) (T₂ i j))
      nlinarith [sq_nonneg (‖T₁ i j‖ - ‖T₂ i j‖)]
    nlinarith [hT1_hs, hT2_hs]
  have hFG_sum : (1 / 2 : ℝ) * ∑ i ∈ FG, q i ≤ t * hsNormSq (submat R B F) + 2 * t * hsNormSq (submat (Z - R) G FG) := by
    rw [Finset.mul_sum]
    have hpt : ∑ i ∈ FG, (1 / 2 : ℝ) * q i ≤ t * ∑ i ∈ FG, ∑ b ∈ B, ‖R b i‖ ^ 2 + 2 * t * ∑ i ∈ FG, ∑ g ∈ G, ‖(Z - R) g i‖ ^ 2 := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun i hi => peak_site_splitting R Z G i ht (hq_col i)
        (Finset.mem_filter.mp (Finset.mem_inter.mp hi).1).2 hMK (hZ_col i (Finset.mem_inter.mp hi).2) hK
    have h1 : ∑ i ∈ FG, ∑ b ∈ B, ‖R b i‖ ^ 2 ≤ hsNormSq (submat R B F) := by
      rw [Finset.sum_comm]; unfold hsNormSq; simp only [submat]
      rw [← Finset.sum_coe_sort B (fun b => ∑ i ∈ FG, ‖R b i‖ ^ 2)]
      refine Finset.sum_le_sum fun b _ => ?_; rw [Finset.sum_coe_sort F (fun j => ‖R b.1 j‖ ^ 2)]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.inter_subset_left (s₁ := F) (s₂ := G)) fun _ _ _ => sq_nonneg _
    have h2 : ∑ i ∈ FG, ∑ g ∈ G, ‖(Z - R) g i‖ ^ 2 = hsNormSq (submat (Z - R) G FG) := by
      rw [Finset.sum_comm]; unfold hsNormSq; simp only [submat]
      rw [← Finset.sum_coe_sort G (fun g => ∑ i ∈ FG, ‖(Z - R) g i‖ ^ 2)]
      exact Finset.sum_congr rfl fun g _ => (Finset.sum_coe_sort FG (fun i => ‖(Z - R) g.1 i‖ ^ 2)).symm
    nlinarith [hpt, h1, h2]
  have hF_split : ∑ i ∈ F, q i = ∑ i ∈ B ∩ F, q i + ∑ i ∈ FG, q i := by
    have hdisj : Disjoint (B ∩ F) FG := Finset.disjoint_left.mpr fun i h1 h2 =>
      (Finset.mem_compl.mp (Finset.mem_inter.mp h1).1) (Finset.mem_inter.mp h2).2
    have hunion : (B ∩ F) ∪ FG = F := by
      ext i; simp only [Finset.mem_union, Finset.mem_inter, B, FG, Finset.mem_compl]; by_cases hg : i ∈ G <;> simp [hg]
    rw [← Finset.sum_union hdisj, hunion]
  have h1_main : ∑ i ∈ F, q i ≤ 128 * (∑ i ∈ B ∩ F, q i + t * hsNormSq (submat R B F) +
      t⁻¹ * (eigCount (1 / 4 : ℝ) hM_B : ℝ)) := by
    have ht_inv : t * t⁻¹ ^ 2 = t⁻¹ := by field_simp [ht.ne']
    have hFG2 : ∑ i ∈ FG, q i ≤ 34 * t * hsNormSq (submat R B F) + 128 * t⁻¹ * (eigCount (1 / 4 : ℝ) hM_B : ℝ) := by
      have := mul_le_mul_of_nonneg_left hZR_hs (by positivity : 0 ≤ 2 * t); nlinarith [hFG_sum, ht_inv]
    linarith [hF_split, hFG2, Finset.sum_nonneg (s := B ∩ F) fun i _ => hq_nn i,
      mul_nonneg ht.le (hsNormSq_nonneg (submat R B F)), mul_nonneg (inv_nonneg.mpr ht.le) (Nat.cast_nonneg (eigCount (1 / 4 : ℝ) hM_B))]
  refine ⟨h1_main, ?_⟩
  have hc1 : ∑ i ∈ B ∩ F, q i ≤ ∑ b ∈ B, q b := Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_left fun i _ _ => hq_nn i
  have hc2 : t * hsNormSq (submat R B F) ≤ ∑ b ∈ B, q b := by
    unfold hsNormSq; simp only [submat]; rw [Finset.mul_sum, ← Finset.sum_coe_sort B q]
    refine Finset.sum_le_sum fun b _ => ?_; rw [hq_row b.1]
    refine mul_le_mul_of_nonneg_left ?_ ht.le; rw [Finset.sum_coe_sort F (fun j => ‖R b.1 j‖ ^ 2)]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ F) fun _ _ _ => sq_nonneg _
  have hc3 : t⁻¹ * (eigCount (1 / 4 : ℝ) hM_B : ℝ) ≤ 4 * ∑ b ∈ B, q b := by
    have htr_le := eigCount_le_trace_div (sandwich_projMat_psd hSD_herm B) (c := (1 / 4 : ℝ)) (by norm_num)
    have htr_eq : (Matrix.trace (S_D * projMat B * S_D)).re = t * ∑ b ∈ B, q b := by
      rw [Matrix.trace_mul_cycle, hSD_sq, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul,
        show ((t : ℂ) * Matrix.trace (matIm R * projMat B)).re = t * (Matrix.trace (matIm R * projMat B)).re by simp]
      congr 1; rw [Matrix.trace, Complex.re_sum, ← Finset.sum_subset (Finset.subset_univ B)]
      · refine Finset.sum_congr rfl fun b hb => ?_
        change ((matIm R * projMat B) b b).re = q b; rw [show (matIm R * projMat B) b b = matIm R b b by simp [projMat, Matrix.mul_diagonal, hb]]
        have hq' := quadForm_matIm_eq_im_cInner R (Pi.single b 1)
        simpa [cInner, Pi.single_apply, q] using hq'
      · intro b _ hb; change ((matIm R * projMat B) b b).re = 0; simp [projMat, Matrix.mul_diagonal, hb]
    have h1 := mul_le_mul_of_nonneg_left (htr_le.trans_eq (by rw [htr_eq]; ring : (Matrix.trace (S_D * projMat B * S_D)).re / (1 / 4 : ℝ) = 4 * t * ∑ b ∈ B, q b)) (inv_nonneg.mpr ht.le)
    rwa [show t⁻¹ * (4 * t * ∑ b ∈ B, q b) = 4 * ∑ b ∈ B, q b by field_simp [ht.ne']] at h1
  linarith
/-- Positive-semidefinite 2×2 Cauchy–Schwarz bound: `‖D i j‖² ≤ (D i i).re * (D j j).re`. -/
lemma psd_entry_sq_le_diag_mul {D : Matrix Ω Ω ℂ} (hD : D.PosSemidef) (i j : Ω) :
    ‖D i j‖ ^ 2 ≤ (D i i).re * (D j j).re := by
  have hre_nn : ∀ k : Ω, 0 ≤ (D k k).re := fun k => by
    simpa [dotProduct, Pi.single_apply, Matrix.mulVec_single_one] using hD.re_dotProduct_nonneg (Pi.single k 1)
  have hji : D j i = star (D i j) := by
    simpa [Matrix.conjTranspose_apply] using (congrFun (congrFun hD.isHermitian.eq j) i).symm
  by_cases hij : i = j
  · subst hij
    have him : (D i i).im = 0 := by have h := congrArg Complex.im hji; simp only [Complex.star_def, Complex.conj_im] at h; linarith
    rw [show D i i = ((D i i).re : ℂ) from Complex.ext rfl him, Complex.norm_of_nonneg (hre_nn i), Complex.ofReal_re, sq]
  · have hquad : ∀ r : ℝ, 0 ≤ (D i i).re * ‖D i j‖ ^ 2 * r ^ 2 + 2 * ‖D i j‖ ^ 2 * r + (D j j).re := fun r => by
      let v : Ω → ℂ := ((r : ℂ) * D i j) • Pi.single i 1 + Pi.single j 1
      have hvi : v i = (r : ℂ) * D i j := by simp [v, hij]
      have hvj : v j = 1 := by simp [v, Ne.symm hij]
      have hv0 : ∀ k, k ≠ i → k ≠ j → v k = 0 := fun k hki hkj => by simp [v, hki, hkj]
      have hsum_v : ∀ f : Ω → ℂ, ∑ k, f k * v k = f i * v i + f j * v j := fun f => by
        rw [← Finset.sum_subset (Finset.subset_univ ({i, j} : Finset Ω))]
        · exact Finset.sum_pair hij
        · intro k _ hk; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk; rw [hv0 k hk.1 hk.2, mul_zero]
      have hsum_star : ∀ g : Ω → ℂ, ∑ k, star (v k) * g k = star (v i) * g i + star (v j) * g j := fun g => by
        rw [← Finset.sum_subset (Finset.subset_univ ({i, j} : Finset Ω))]
        · exact Finset.sum_pair hij
        · intro k _ hk; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk; rw [hv0 k hk.1 hk.2, star_zero, zero_mul]
      have hdot : star v ⬝ᵥ (D *ᵥ v) = star (v i) * (D i i * v i + D i j * v j) + star (v j) * (D j i * v i + D j j * v j) := by
        change ∑ k, star (v k) * (∑ l, D k l * v l) = _; rw [hsum_star]; congr 1 <;> congr 1 <;> exact hsum_v _
      have h0 := hD.re_dotProduct_nonneg v; rw [hdot, hvi, hvj, hji] at h0
      have hzz : (starRingEnd ℂ) (D i j) * D i j = ((‖D i j‖ ^ 2 : ℝ) : ℂ) := by rw [Complex.conj_mul', Complex.ofReal_pow]
      have h1 : star ((r : ℂ) * D i j) * (D i i * ((r : ℂ) * D i j)) = D i i * ((r ^ 2 * ‖D i j‖ ^ 2 : ℝ) : ℂ) := by
        rw [star_mul', Complex.star_def, Complex.conj_ofReal]
        calc (r : ℂ) * (starRingEnd ℂ) (D i j) * (D i i * ((r : ℂ) * D i j))
            = D i i * ((r : ℂ) * (r : ℂ) * ((starRingEnd ℂ) (D i j) * D i j)) := by ring
          _ = D i i * ((r ^ 2 * ‖D i j‖ ^ 2 : ℝ) : ℂ) := by rw [hzz]; push_cast; ring
      have h2 : star ((r : ℂ) * D i j) * (D i j * 1) = ((r * ‖D i j‖ ^ 2 : ℝ) : ℂ) := by
        rw [star_mul', Complex.star_def, Complex.conj_ofReal, mul_one, mul_assoc, hzz]; push_cast; ring
      have h3 : star (1 : ℂ) * (star (D i j) * ((r : ℂ) * D i j)) = ((r * ‖D i j‖ ^ 2 : ℝ) : ℂ) := by
        rw [star_one, one_mul, Complex.star_def, mul_left_comm, hzz]; push_cast; ring
      have hre : (star ((r : ℂ) * D i j) * (D i i * ((r : ℂ) * D i j) + D i j * 1) +
          star (1 : ℂ) * (star (D i j) * ((r : ℂ) * D i j) + D j j * 1)).re =
          (D i i).re * ‖D i j‖ ^ 2 * r ^ 2 + 2 * ‖D i j‖ ^ 2 * r + (D j j).re := by
        rw [mul_add, mul_add, h1, h2, h3, star_one, one_mul, mul_one]
        simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]; ring
      simpa only [RCLike.re_to_complex, hre] using h0
    by_cases ha : (D i i).re = 0
    · by_contra hgt
      have hpos : 0 < ‖D i j‖ ^ 2 := by nlinarith [hre_nn j]
      have hne : ‖D i j‖ ≠ 0 := fun h => by rw [h] at hpos; norm_num at hpos
      have hq := hquad (-((D j j).re + 1) / (2 * ‖D i j‖ ^ 2))
      rw [ha, zero_mul, zero_mul, zero_add,
        show 2 * ‖D i j‖ ^ 2 * (-((D j j).re + 1) / (2 * ‖D i j‖ ^ 2)) = -((D j j).re + 1) by field_simp [hne]] at hq
      linarith
    · have ha_pos : 0 < (D i i).re := lt_of_le_of_ne (hre_nn i) (Ne.symm ha)
      have hq := hquad (-(D i i).re⁻¹)
      rw [show (D i i).re * ‖D i j‖ ^ 2 * (-(D i i).re⁻¹) ^ 2 + 2 * ‖D i j‖ ^ 2 * (-(D i i).re⁻¹) =
        -(‖D i j‖ ^ 2 / (D i i).re) by field_simp [ha_pos.ne']; ring] at hq
      have hdiv : ‖D i j‖ ^ 2 / (D i i).re ≤ (D j j).re := by linarith
      rwa [div_le_iff₀ ha_pos, mul_comm] at hdiv
/-- Exact diagonal-sandwich Hilbert–Schmidt identity: `‖S_D diag(δ) S_D‖_HS² = ∑_{i, j} |D_{ij}|² δ_i δ_j`. -/
lemma hsNormSq_diag_sandwich {S_D : Matrix Ω Ω ℂ} (hSD : S_D.IsHermitian) (δ : Ω → ℝ) :
    let D := S_D * S_D
    let Δ := Matrix.diagonal (fun i => (δ i : ℂ))
    hsNormSq (S_D * Δ * S_D) = ∑ i : Ω, ∑ j : Ω, ‖D i j‖ ^ 2 * δ i * δ j := by
  intro D Δ
  have hΔ_herm : Δᴴ = Δ := diag_real_conjTranspose δ
  have hD_herm : D.IsHermitian := by rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, hSD.eq]
  rw [hsNormSq_eq_trace_conjTranspose_mul]
  have htr : Matrix.trace ((S_D * Δ * S_D)ᴴ * (S_D * Δ * S_D)) = Matrix.trace (D * Δ * D * Δ) := by
    simp only [Matrix.conjTranspose_mul, hSD.eq, hΔ_herm, Matrix.mul_assoc]
    calc Matrix.trace (S_D * (Δ * (S_D * (S_D * (Δ * S_D)))))
        = Matrix.trace (Δ * (S_D * (S_D * (Δ * S_D))) * S_D) := Matrix.trace_mul_comm _ _
      _ = Matrix.trace (Δ * (S_D * (S_D * (Δ * (S_D * S_D))))) := by simp only [Matrix.mul_assoc]
      _ = Matrix.trace ((S_D * (S_D * (Δ * (S_D * S_D)))) * Δ) := Matrix.trace_mul_comm _ _
      _ = Matrix.trace (D * (Δ * (D * Δ))) := by congr 1; simp only [D, Matrix.mul_assoc]
  rw [htr, Matrix.trace, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  change (((D * Δ * D) * Δ) i i).re = _
  rw [Matrix.mul_diagonal, Matrix.mul_apply, Finset.sum_mul, Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.mul_diagonal, show D j i = star (D i j) by simpa [Matrix.conjTranspose_apply] using (congrFun (congrFun hD_herm.eq j) i).symm]
  have heq : D i j * (δ j : ℂ) * star (D i j) * (δ i : ℂ) = ((‖D i j‖ ^ 2 * δ i * δ j : ℝ) : ℂ) := by
    calc D i j * (δ j : ℂ) * star (D i j) * (δ i : ℂ) = (star (D i j) * D i j) * (δ i : ℂ) * (δ j : ℂ) := by ring
      _ = ((‖D i j‖ ^ 2 * δ i * δ j : ℝ) : ℂ) := by rw [Complex.star_def, Complex.conj_mul']; push_cast; ring
  rw [heq, Complex.ofReal_re]
omit [Fintype Ω] in
private lemma finset_sum_union_le (s t : Finset Ω) (f : Ω → ℝ) (hf : ∀ x, 0 ≤ f x) :
    ∑ x ∈ s ∪ t, f x ≤ ∑ x ∈ s, f x + ∑ x ∈ t, f x := by
  linarith [Finset.sum_union_inter (s₁ := s) (s₂ := t) (f := f), Finset.sum_nonneg (s := s ∩ t) fun x _ => hf x]

/-- **Independent-Omission Absorption Theorem:**
1. Exact covariance expansion: `E[‖X - E X‖_HS²] ≤ Vol * (t M) * Tr D`
2. Peak-mass absorption: `∑_{i ∈ F} q_i ≤ 28 C₀ E[∑_{i ∈ Y} q_i] + 1152 C₀ Vol t M ∑_i q_i`. -/
theorem independent_omission_absorption {Sample : Type*} [Fintype Sample]
    (w : Sample → ℝ) (hw_nn : ∀ ω, 0 ≤ w ω) (hw_sum : ∑ ω : Sample, w ω = 1)
    (R S_D : Matrix Ω Ω ℂ) (q : Ω → ℝ) {t M p C₀ : ℝ}
    (ht : 0 < t) (hM_nn : 0 ≤ M) (hp0 : 0 ≤ p) (hC0 : 0 < C₀)
    (hp24 : p ≤ 1 / 24) (hp_abs : 14 * C₀ * p ≤ 1 / 2)
    (hq_nn : ∀ i, 0 ≤ q i)
    (hq_col : ∀ i, q i = t * ∑ j : Ω, ‖R j i‖ ^ 2)
    (hq_row : ∀ i, q i = t * ∑ j : Ω, ‖R i j‖ ^ 2)
    (hSD_herm : S_D.IsHermitian) (hD_op : OpNormLe (S_D * S_D) 1)
    (hD_diag : ∀ i, ((S_D * S_D) i i).re = t * q i)
    (B V Y : Sample → Finset Ω) (hBVY : ∀ ω, B ω ⊆ V ω ∪ Y ω)
    (hV_prob : ∀ i, ∑ ω : Sample, w ω * (if i ∈ V ω then (1 : ℝ) else 0) ≤ p)
    (Near : Ω → Ω → Prop) [DecidableRel Near] (Vol : ℕ)
    (hVol : ∀ i : Ω, (Finset.univ.filter (Near i)).card ≤ Vol)
    (hPairIndep : ∀ i j : Ω, ¬ Near i j →
      let μ := fun k => ∑ ω : Sample, w ω * (if k ∈ V ω then (1 : ℝ) else 0)
      ∑ ω : Sample, w ω * ((if i ∈ V ω then (1 : ℝ) else 0) - μ i) * ((if j ∈ V ω then (1 : ℝ) else 0) - μ j) = 0)
    (hPeak : ∀ ω : Sample,
      let F : Finset Ω := Finset.univ.filter (fun i => M < q i)
      let hMB := (sandwich_projMat_psd hSD_herm (B ω)).isHermitian
      ∑ i ∈ F, q i ≤ C₀ * (∑ i ∈ B ω ∩ F, q i + t * hsNormSq (submat R (B ω) F) + t⁻¹ * (eigCount (1 / 4 : ℝ) hMB : ℝ))) :
    let F : Finset Ω := Finset.univ.filter (fun i => M < q i)
    let D := S_D * S_D
    let μ : Ω → ℝ := fun k => ∑ ω : Sample, w ω * (if k ∈ V ω \ F then (1 : ℝ) else 0)
    let X : Sample → Matrix Ω Ω ℂ := fun ω => S_D * projMat (V ω \ F) * S_D
    let EX : Matrix Ω Ω ℂ := S_D * Matrix.diagonal (fun k => (μ k : ℂ)) * S_D
    (∑ ω : Sample, w ω * hsNormSq (X ω - EX)) ≤ (Vol : ℝ) * (t * M) * (Matrix.trace D).re ∧
    ∑ i ∈ F, q i ≤ 28 * C₀ * (∑ ω : Sample, w ω * ∑ i ∈ Y ω, q i) + 1152 * C₀ * (Vol : ℝ) * t * M * ∑ i : Ω, q i := by
  intro F D μ X EX
  have hD_psd : D.PosSemidef := by rw [show D = S_Dᴴ * S_D by rw [hSD_herm.eq]]; exact Matrix.posSemidef_conjTranspose_mul_self _
  have hM_psd : ∀ S : Finset Ω, (S_D * projMat S * S_D).PosSemidef := sandwich_projMat_psd hSD_herm
  have hM_tr : ∀ S : Finset Ω, (Matrix.trace (S_D * projMat S * S_D)).re = t * ∑ i ∈ S, q i := fun S => by
    rw [Matrix.trace_mul_cycle, Matrix.trace, Complex.re_sum, Finset.mul_sum, ← Finset.sum_subset (Finset.subset_univ S)]
    · refine Finset.sum_congr rfl fun i hi => ?_
      change ((D * projMat S) i i).re = t * q i; rw [projMat, Matrix.mul_diagonal]; simp only [hi, ↓reduceIte, mul_one]; exact hD_diag i
    · intro i _ hi; change ((D * projMat S) i i).re = 0; rw [projMat, Matrix.mul_diagonal]; simp [hi]
  have hD_tr : (Matrix.trace D).re = t * ∑ i : Ω, q i := by
    rw [Matrix.trace, Complex.re_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => hD_diag i
  have hcov : (∑ ω : Sample, w ω * hsNormSq (X ω - EX)) ≤ (Vol : ℝ) * (t * M) * (Matrix.trace D).re := by
    have hhs : ∀ ω, hsNormSq (X ω - EX) = ∑ i : Ω, ∑ j : Ω,
        ‖D i j‖ ^ 2 * ((if i ∈ V ω \ F then (1 : ℝ) else 0) - μ i) * ((if j ∈ V ω \ F then (1 : ℝ) else 0) - μ j) := fun ω => by
      rw [show X ω - EX = S_D * Matrix.diagonal (fun k => (((if k ∈ V ω \ F then (1 : ℝ) else 0) - μ k : ℝ) : ℂ)) * S_D by
        simp only [X, EX, ← Matrix.mul_sub, ← Matrix.sub_mul]; congr 2; ext i j
        by_cases hij : i = j
        · subst hij; rw [Matrix.sub_apply, projMat, Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq]
          by_cases hk : i ∈ V ω \ F <;> simp [hk]
        · simp [projMat, hij]]
      exact hsNormSq_diag_sandwich hSD_herm _
    simp_rw [hhs, Finset.mul_sum]; rw [Finset.sum_comm]
    have hswap : ∀ i : Ω, (∑ ω : Sample, ∑ j : Ω, w ω * (‖D i j‖ ^ 2 *
        ((if i ∈ V ω \ F then (1 : ℝ) else 0) - μ i) * ((if j ∈ V ω \ F then (1 : ℝ) else 0) - μ j))) =
        ∑ j : Ω, ‖D i j‖ ^ 2 * (∑ ω : Sample, w ω * ((if i ∈ V ω \ F then (1 : ℝ) else 0) - μ i) *
          ((if j ∈ V ω \ F then (1 : ℝ) else 0) - μ j)) := fun i => by
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun j _ => by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
    simp_rw [hswap]
    have hterm_le : ∀ i j : Ω, ‖D i j‖ ^ 2 * (∑ ω : Sample, w ω * ((if i ∈ V ω \ F then (1 : ℝ) else 0) - μ i) *
        ((if j ∈ V ω \ F then (1 : ℝ) else 0) - μ j)) ≤ if Near i j ∧ j ∉ F then ‖D i j‖ ^ 2 else 0 := fun i j => by
      by_cases hjF : j ∈ F
      · have h0 : ∀ ω, (if j ∈ V ω \ F then (1 : ℝ) else 0) = 0 := fun ω => by simp [show j ∉ V ω \ F from fun h => (Finset.mem_sdiff.mp h).2 hjF]
        have hμ0 : μ j = 0 := by simp only [μ]; simp_rw [h0]; simp
        simp_rw [h0]; simp [hjF, hμ0]
      · by_cases hiF : i ∈ F
        · have h0 : ∀ ω, (if i ∈ V ω \ F then (1 : ℝ) else 0) = 0 := fun ω => by simp [show i ∉ V ω \ F from fun h => (Finset.mem_sdiff.mp h).2 hiF]
          have hμ0 : μ i = 0 := by simp only [μ]; simp_rw [h0]; simp
          have hnn : 0 ≤ if Near i j ∧ j ∉ F then ‖D i j‖ ^ 2 else 0 := by by_cases h : Near i j ∧ j ∉ F <;> simp [h]
          simp_rw [h0]; simp only [hμ0, sub_self, mul_zero, zero_mul, Finset.sum_const_zero]; exact hnn
        · have heq_i : ∀ ω, (if i ∈ V ω \ F then (1 : ℝ) else 0) = if i ∈ V ω then 1 else 0 := fun ω => by simp [hiF]
          have heq_j : ∀ ω, (if j ∈ V ω \ F then (1 : ℝ) else 0) = if j ∈ V ω then 1 else 0 := fun ω => by simp [hjF]
          by_cases hnear : Near i j
          · simp only [hnear, hjF, not_false_eq_true, and_self, ↓reduceIte]
            have hμ_le1 : ∀ k, 0 ≤ μ k ∧ μ k ≤ 1 := fun k => ⟨Finset.sum_nonneg fun ω _ => mul_nonneg (hw_nn ω) (by split_ifs <;> norm_num),
              (Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (by split_ifs <;> norm_num : (if k ∈ V ω \ F then (1 : ℝ) else 0) ≤ 1) (hw_nn ω)).trans (by simp [hw_sum])⟩
            have hcov1 : ∑ ω : Sample, w ω * ((if i ∈ V ω \ F then (1 : ℝ) else 0) - μ i) * ((if j ∈ V ω \ F then (1 : ℝ) else 0) - μ j) ≤ 1 := by
              calc ∑ ω : Sample, w ω * ((if i ∈ V ω \ F then (1 : ℝ) else 0) - μ i) * ((if j ∈ V ω \ F then (1 : ℝ) else 0) - μ j)
                  ≤ ∑ ω : Sample, w ω * 1 := Finset.sum_le_sum fun ω _ => by
                    rw [mul_assoc]; refine mul_le_mul_of_nonneg_left ?_ (hw_nn ω)
                    have ha : |(if i ∈ V ω \ F then (1 : ℝ) else 0) - μ i| ≤ 1 := abs_le.mpr ⟨by split_ifs <;> linarith [(hμ_le1 i).1, (hμ_le1 i).2], by split_ifs <;> linarith [(hμ_le1 i).1, (hμ_le1 i).2]⟩
                    have hb : |(if j ∈ V ω \ F then (1 : ℝ) else 0) - μ j| ≤ 1 := abs_le.mpr ⟨by split_ifs <;> linarith [(hμ_le1 j).1, (hμ_le1 j).2], by split_ifs <;> linarith [(hμ_le1 j).1, (hμ_le1 j).2]⟩
                    exact (le_abs_self _).trans ((abs_mul _ _).trans_le (by nlinarith [abs_nonneg ((if i ∈ V ω \ F then (1 : ℝ) else 0) - μ i), abs_nonneg ((if j ∈ V ω \ F then (1 : ℝ) else 0) - μ j)]))
                _ = 1 := by simp [hw_sum]
            nlinarith [sq_nonneg ‖D i j‖]
          · have hμi : μ i = ∑ ω : Sample, w ω * (if i ∈ V ω then (1 : ℝ) else 0) := by simp only [μ, heq_i]
            have hμj : μ j = ∑ ω : Sample, w ω * (if j ∈ V ω then (1 : ℝ) else 0) := by simp only [μ, heq_j]
            simp only [hnear, false_and, ↓reduceIte, heq_i, heq_j, hμi, hμj]
            rw [hPairIndep i j hnear, mul_zero]
    calc ∑ i : Ω, ∑ j : Ω, ‖D i j‖ ^ 2 * (∑ ω : Sample, w ω * ((if i ∈ V ω \ F then (1 : ℝ) else 0) - μ i) * ((if j ∈ V ω \ F then (1 : ℝ) else 0) - μ j))
        ≤ ∑ i : Ω, ∑ j : Ω, (if Near i j ∧ j ∉ F then ‖D i j‖ ^ 2 else 0) := Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hterm_le i j
      _ ≤ ∑ i : Ω, (D i i).re * ((Vol : ℝ) * (t * M)) := Finset.sum_le_sum fun i _ => by
          have hDii_nn : 0 ≤ (D i i).re := by rw [hD_diag i]; exact mul_nonneg ht.le (hq_nn i)
          rw [← Finset.sum_filter]
          have h1 : ∑ j ∈ Finset.univ.filter (fun j => Near i j ∧ j ∉ F), ‖D i j‖ ^ 2 ≤ ∑ j ∈ Finset.univ.filter (Near i), (D i i).re * (t * M) :=
            (Finset.sum_le_sum fun j hj => (psd_entry_sq_le_diag_mul hD_psd i j).trans (mul_le_mul_of_nonneg_left
              (by rw [hD_diag j]; exact mul_le_mul_of_nonneg_left (by simpa [F] using (Finset.mem_filter.mp hj).2.2) ht.le) hDii_nn)).trans
              (Finset.sum_le_sum_of_subset_of_nonneg (fun j hj => by simp [(Finset.mem_filter.mp hj).2.1]) fun _ _ _ => mul_nonneg hDii_nn (mul_nonneg ht.le hM_nn))
          rw [Finset.sum_const, nsmul_eq_mul] at h1
          have hcard : ((Finset.univ.filter (Near i)).card : ℝ) ≤ (Vol : ℝ) := Nat.cast_le.mpr (hVol i)
          nlinarith [mul_nonneg hDii_nn (mul_nonneg ht.le hM_nn)]
      _ = (Vol : ℝ) * (t * M) * (Matrix.trace D).re := by rw [← Finset.sum_mul, Matrix.trace, Complex.re_sum]; simp only [Matrix.diag]; ring
  refine ⟨hcov, ?_⟩
  have hEX_op : OpNormLe EX p := by
    have hdiag_op : OpNormLe (Matrix.diagonal (fun k => (μ k : ℂ))) p := opNormLe_diagonal _ hp0 fun k => by
      rw [Complex.norm_of_nonneg (Finset.sum_nonneg fun ω _ => mul_nonneg (hw_nn ω) (by split_ifs <;> norm_num))]
      refine (Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left ?_ (hw_nn ω)).trans (hV_prob k)
      split_ifs with h1 h2
      · exact le_rfl
      · exact (h2 (Finset.mem_sdiff.mp h1).1).elim
      · exact zero_le_one
      · exact le_rfl
    have hSD_op : OpNormLe S_D 1 := (opNormLe_iff_sq S_D zero_le_one).mpr fun v => by
      rw [← cInner_self_re, cInner_mulVec_left, hSD_herm.eq, Matrix.mulVec_mulVec, one_pow, one_mul]
      calc (cInner v (D *ᵥ v)).re ≤ vecNorm v * vecNorm (D *ᵥ v) := (Complex.re_le_norm _).trans (norm_cInner_le _ _)
        _ ≤ vecNorm v * (1 * vecNorm v) := mul_le_mul_of_nonneg_left (hD_op.2 v) (vecNorm_nonneg v)
        _ = vecNormSq v := by rw [one_mul, ← sq, vecNorm_sq]
    simpa [one_mul, mul_one] using opNormLe_mul (opNormLe_mul hSD_op hdiag_op) hSD_op
  have hexp_peak : ∑ i ∈ F, q i ≤ C₀ * ((∑ ω, w ω * ∑ i ∈ B ω ∩ F, q i) +
      (∑ ω, w ω * (t * hsNormSq (submat R (B ω) F))) + (∑ ω, w ω * (t⁻¹ * (eigCount (1 / 4 : ℝ) (hM_psd (B ω)).isHermitian : ℝ)))) := by
    rw [show ∑ i ∈ F, q i = ∑ ω : Sample, w ω * ∑ i ∈ F, q i by rw [← Finset.sum_mul, hw_sum, one_mul],
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_le_sum fun ω _ => ?_
    have hmul := mul_le_mul_of_nonneg_left (hPeak ω) (hw_nn ω)
    have hring : w ω * (C₀ * (∑ i ∈ B ω ∩ F, q i + t * hsNormSq (submat R (B ω) F) + t⁻¹ * (eigCount (1 / 4 : ℝ) (hM_psd (B ω)).isHermitian : ℝ))) =
        C₀ * (w ω * ∑ i ∈ B ω ∩ F, q i + w ω * (t * hsNormSq (submat R (B ω) F)) + w ω * (t⁻¹ * (eigCount (1 / 4 : ℝ) (hM_psd (B ω)).isHermitian : ℝ))) := by ring
    linarith
  have hV_exp : (∑ ω : Sample, w ω * ∑ i ∈ V ω ∩ F, q i) ≤ p * ∑ i ∈ F, q i := by
    have hrw : ∀ ω, ∑ i ∈ V ω ∩ F, q i = ∑ i ∈ F, (if i ∈ V ω then (1 : ℝ) else 0) * q i := fun ω => by
      rw [← Finset.sum_subset (Finset.inter_subset_right (s₁ := V ω) (s₂ := F))]
      · exact Finset.sum_congr rfl fun i hi => by simp [(Finset.mem_inter.mp hi).1]
      · intro i hiF hiVF; simp [show i ∉ V ω from fun h => hiVF (Finset.mem_inter.mpr ⟨h, hiF⟩)]
    simp_rw [hrw, Finset.mul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [show ∑ ω, w ω * ((if i ∈ V ω then (1 : ℝ) else 0) * q i) = (∑ ω, w ω * (if i ∈ V ω then (1 : ℝ) else 0)) * q i by
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by ring]
    exact mul_le_mul_of_nonneg_right (hV_prob i) (hq_nn i)
  have hT1 : (∑ ω : Sample, w ω * ∑ i ∈ B ω ∩ F, q i) ≤ p * ∑ i ∈ F, q i + ∑ ω : Sample, w ω * ∑ i ∈ Y ω, q i := by
    have hpt : ∀ ω, ∑ i ∈ B ω ∩ F, q i ≤ ∑ i ∈ V ω ∩ F, q i + ∑ i ∈ Y ω, q i := fun ω =>
      (Finset.sum_le_sum_of_subset_of_nonneg (s := B ω ∩ F) (t := (V ω ∩ F) ∪ Y ω) (fun i hi => by
        rcases Finset.mem_inter.mp hi with ⟨hiB, hiF⟩
        rcases Finset.mem_union.mp (hBVY ω hiB) with hiV | hiY
        · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hiV, hiF⟩)
        · exact Finset.mem_union_right _ hiY) fun i _ _ => hq_nn i).trans (finset_sum_union_le _ _ q hq_nn)
    have hsum := Finset.sum_le_sum fun ω (_ : ω ∈ Finset.univ) => mul_le_mul_of_nonneg_left (hpt ω) (hw_nn ω)
    simp_rw [mul_add, Finset.sum_add_distrib] at hsum; linarith [hV_exp]
  have hT2 : (∑ ω : Sample, w ω * (t * hsNormSq (submat R (B ω) F))) ≤ p * ∑ i ∈ F, q i + ∑ ω : Sample, w ω * ∑ i ∈ Y ω, q i := by
    have hhs_eq : ∀ S : Finset Ω, hsNormSq (submat R S F) = ∑ b ∈ S, ∑ i ∈ F, ‖R b i‖ ^ 2 := fun S => by
      unfold hsNormSq; simp only [submat]; rw [Finset.sum_coe_sort S (fun b => ∑ i : {x // x ∈ F}, ‖R b i.1‖ ^ 2)]
      exact Finset.sum_congr rfl fun b _ => Finset.sum_coe_sort F (fun i => ‖R b i‖ ^ 2)
    have hpt : ∀ ω, t * hsNormSq (submat R (B ω) F) ≤ t * hsNormSq (submat R (V ω) F) + ∑ b ∈ Y ω, q b := fun ω => by
      rw [hhs_eq (B ω), hhs_eq (V ω)]
      have h1 := (Finset.sum_le_sum_of_subset_of_nonneg (hBVY ω) fun b _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg ‖R b _‖).trans
        (finset_sum_union_le (V ω) (Y ω) (fun b => ∑ i ∈ F, ‖R b i‖ ^ 2) fun b => Finset.sum_nonneg fun _ _ => sq_nonneg ‖R b _‖)
      have hY : t * ∑ b ∈ Y ω, ∑ i ∈ F, ‖R b i‖ ^ 2 ≤ ∑ b ∈ Y ω, q b := by
        rw [Finset.mul_sum]; refine Finset.sum_le_sum fun b _ => ?_; rw [hq_row b]
        exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ F) fun _ _ _ => sq_nonneg _) ht.le
      nlinarith only [mul_le_mul_of_nonneg_left h1 ht.le, hY]
    have hV_hs : (∑ ω : Sample, w ω * (t * hsNormSq (submat R (V ω) F))) ≤ p * ∑ i ∈ F, q i := by
      have hrw : ∀ ω, t * hsNormSq (submat R (V ω) F) = ∑ i ∈ F, t * ∑ b : Ω, (if b ∈ V ω then (1 : ℝ) else 0) * ‖R b i‖ ^ 2 := fun ω => by
        rw [hhs_eq (V ω), Finset.sum_comm, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => congrArg (t * ·) ?_
        rw [← Finset.sum_subset (Finset.subset_univ (V ω))]
        · exact Finset.sum_congr rfl fun b hb => by simp [hb]
        · intro b _ hb; simp [hb]
      have hrw2 : (∑ ω : Sample, w ω * (t * hsNormSq (submat R (V ω) F))) =
          ∑ i ∈ F, ∑ ω : Sample, w ω * (t * ∑ b : Ω, (if b ∈ V ω then (1 : ℝ) else 0) * ‖R b i‖ ^ 2) := by
        simp_rw [hrw]
        exact (Finset.sum_congr rfl fun ω _ => Finset.mul_sum _ _ _).trans Finset.sum_comm
      rw [hrw2, Finset.mul_sum]; refine Finset.sum_le_sum fun i _ => ?_
      have hinner : ∑ ω : Sample, w ω * (t * ∑ b : Ω, (if b ∈ V ω then (1 : ℝ) else 0) * ‖R b i‖ ^ 2) =
          t * ∑ b : Ω, (∑ ω : Sample, w ω * (if b ∈ V ω then (1 : ℝ) else 0)) * ‖R b i‖ ^ 2 := by
        have : ∀ ω, w ω * (t * ∑ b : Ω, (if b ∈ V ω then (1 : ℝ) else 0) * ‖R b i‖ ^ 2) =
            t * ∑ b : Ω, w ω * (if b ∈ V ω then (1 : ℝ) else 0) * ‖R b i‖ ^ 2 := fun ω => by
          rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
        simp_rw [this, ← Finset.mul_sum]; congr 1; rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => by rw [Finset.sum_mul]
      rw [hinner, hq_col i]
      have hle : ∑ b : Ω, (∑ ω, w ω * (if b ∈ V ω then (1 : ℝ) else 0)) * ‖R b i‖ ^ 2 ≤ p * ∑ b : Ω, ‖R b i‖ ^ 2 := by
        rw [Finset.mul_sum]; exact Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_right (hV_prob b) (sq_nonneg _)
      linarith [mul_le_mul_of_nonneg_left hle ht.le]
    have hsum := Finset.sum_le_sum fun ω (_ : ω ∈ Finset.univ) => mul_le_mul_of_nonneg_left (hpt ω) (hw_nn ω)
    simp_rw [mul_add, Finset.sum_add_distrib] at hsum; linarith [hV_hs]
  have hT3 : (∑ ω : Sample, w ω * (t⁻¹ * (eigCount (1 / 4 : ℝ) (hM_psd (B ω)).isHermitian : ℝ))) ≤
      12 * (∑ ω, w ω * ∑ i ∈ Y ω, q i) + 12 * p * ∑ i ∈ F, q i + 576 * (Vol : ℝ) * t * M * ∑ i : Ω, q i := by
    have hpt : ∀ ω, t⁻¹ * (eigCount (1 / 4 : ℝ) (hM_psd (B ω)).isHermitian : ℝ) ≤
        12 * ∑ i ∈ Y ω, q i + 12 * ∑ i ∈ V ω ∩ F, q i + 576 * t⁻¹ * hsNormSq (X ω - EX) := fun ω => by
      have hq_S : ∀ (S : Finset Ω) (x : Ω → ℂ), (cInner x ((S_D * projMat S * S_D) *ᵥ x)).re = ∑ i ∈ S, ‖(S_D *ᵥ x) i‖ ^ 2 := fun S x => by
        rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, cInner_mulVec_right, hSD_herm.eq]
        unfold cInner; rw [Complex.re_sum, ← Finset.sum_subset (Finset.subset_univ S)]
        · exact Finset.sum_congr rfl fun i hi => by
            simp only [projMat, Matrix.mulVec_diagonal, hi, ↓reduceIte, one_mul, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
        · intro i _ hi; simp [projMat, Matrix.mulVec_diagonal, hi]
      have hloew : ∀ x, (cInner x ((S_D * projMat (B ω) * S_D) *ᵥ x)).re ≤
          (cInner x ((((S_D * projMat (Y ω) * S_D) + (S_D * projMat (V ω ∩ F) * S_D)) + (S_D * projMat (V ω \ F) * S_D)) *ᵥ x)).re := fun x => by
        rw [Matrix.add_mulVec, Matrix.add_mulVec, cInner_add_right, cInner_add_right, Complex.add_re, Complex.add_re, hq_S, hq_S, hq_S, hq_S]
        have hsub : B ω ⊆ (Y ω ∪ (V ω ∩ F)) ∪ (V ω \ F) := fun i hi => by
          rcases Finset.mem_union.mp (hBVY ω hi) with hiV | hiY
          · by_cases hiF : i ∈ F
            · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hiV, hiF⟩))
            · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hiV, hiF⟩)
          · exact Finset.mem_union_left _ (Finset.mem_union_left _ hiY)
        linarith [Finset.sum_le_sum_of_subset_of_nonneg hsub fun i _ _ => sq_nonneg ‖(S_D *ᵥ x) i‖,
          finset_sum_union_le (Y ω ∪ (V ω ∩ F)) (V ω \ F) (fun i => ‖(S_D *ᵥ x) i‖ ^ 2) fun _ => sq_nonneg _,
          finset_sum_union_le (Y ω) (V ω ∩ F) (fun i => ‖(S_D *ᵥ x) i‖ ^ 2) fun _ => sq_nonneg _]
      have hcnt : eigCount (1 / 4 : ℝ) (hM_psd (B ω)).isHermitian ≤ eigCount (1 / 12 : ℝ) (hM_psd (Y ω)).isHermitian +
          eigCount (1 / 12 : ℝ) (hM_psd (V ω ∩ F)).isHermitian + eigCount (1 / 12 : ℝ) (hM_psd (V ω \ F)).isHermitian :=
        (eigCount_mono_loewner _ (((hM_psd (Y ω)).isHermitian.add (hM_psd (V ω ∩ F)).isHermitian).add (hM_psd (V ω \ F)).isHermitian) (1 / 4) hloew).trans
          (by rw [show (1 / 4 : ℝ) = 1 / 12 + 1 / 12 + 1 / 12 by norm_num]; exact eigCount_add3_le _ _ _ _ _ _)
      have hb1 : (eigCount (1 / 12 : ℝ) (hM_psd (Y ω)).isHermitian : ℝ) ≤ 12 * t * ∑ i ∈ Y ω, q i := by
        have := eigCount_le_trace_div (hM_psd (Y ω)) (c := (1 / 12 : ℝ)) (by norm_num); rw [hM_tr] at this; linarith
      have hb2 : (eigCount (1 / 12 : ℝ) (hM_psd (V ω ∩ F)).isHermitian : ℝ) ≤ 12 * t * ∑ i ∈ V ω ∩ F, q i := by
        have := eigCount_le_trace_div (hM_psd (V ω ∩ F)) (c := (1 / 12 : ℝ)) (by norm_num); rw [hM_tr] at this; linarith
      have hb3 : (eigCount (1 / 12 : ℝ) (hM_psd (V ω \ F)).isHermitian : ℝ) ≤ 576 * hsNormSq (X ω - EX) := by
        have hcheb := eigCount_le_hsNormSq_sub (hM_psd (V ω \ F)).isHermitian (opNormLe_mono hEX_op hp24) (c := (1 / 12 : ℝ)) (by norm_num)
        rwa [show ((1 / 12 : ℝ) - 1 / 24)⁻¹ ^ 2 = 576 by norm_num] at hcheb
      have hcast : (eigCount (1 / 4 : ℝ) (hM_psd (B ω)).isHermitian : ℝ) ≤
          12 * t * ∑ i ∈ Y ω, q i + 12 * t * ∑ i ∈ V ω ∩ F, q i + 576 * hsNormSq (X ω - EX) := by
        have : (eigCount (1 / 4 : ℝ) (hM_psd (B ω)).isHermitian : ℝ) ≤ (eigCount (1 / 12 : ℝ) (hM_psd (Y ω)).isHermitian : ℝ) +
            (eigCount (1 / 12 : ℝ) (hM_psd (V ω ∩ F)).isHermitian : ℝ) + (eigCount (1 / 12 : ℝ) (hM_psd (V ω \ F)).isHermitian : ℝ) := by exact_mod_cast hcnt
        linarith
      have hmul := mul_le_mul_of_nonneg_left hcast (inv_nonneg.mpr ht.le)
      have hs1 : t⁻¹ * (12 * t * ∑ i ∈ Y ω, q i) = 12 * ∑ i ∈ Y ω, q i := by field_simp [ht.ne']
      have hs2 : t⁻¹ * (12 * t * ∑ i ∈ V ω ∩ F, q i) = 12 * ∑ i ∈ V ω ∩ F, q i := by field_simp [ht.ne']
      linarith
    have hcov_scaled : 576 * t⁻¹ * (∑ ω : Sample, w ω * hsNormSq (X ω - EX)) ≤ 576 * (Vol : ℝ) * t * M * ∑ i : Ω, q i := by
      have h1 := mul_le_mul_of_nonneg_left hcov (by positivity : 0 ≤ 576 * t⁻¹); rw [hD_tr] at h1
      have h2 : 576 * t⁻¹ * ((Vol : ℝ) * (t * M) * (t * ∑ i : Ω, q i)) = 576 * (Vol : ℝ) * t * M * ∑ i : Ω, q i := by field_simp [ht.ne']
      linarith
    have hpull : ∀ (c : ℝ) (g : Sample → ℝ), ∑ ω, w ω * (c * g ω) = c * ∑ ω, w ω * g ω := fun c g => by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
    have hsum := Finset.sum_le_sum fun ω (_ : ω ∈ Finset.univ) => mul_le_mul_of_nonneg_left (hpt ω) (hw_nn ω)
    simp_rw [mul_add, Finset.sum_add_distrib] at hsum; rw [hpull 12, hpull 12, hpull (576 * t⁻¹)] at hsum
    linarith [hV_exp, hcov_scaled]
  have hcomb : ∑ i ∈ F, q i ≤ 14 * C₀ * p * ∑ i ∈ F, q i + 14 * C₀ * (∑ ω, w ω * ∑ i ∈ Y ω, q i) +
      576 * C₀ * (Vol : ℝ) * t * M * ∑ i : Ω, q i := by
    have := mul_le_mul_of_nonneg_left (add_le_add (add_le_add hT1 hT2) hT3) hC0.le; linarith [hexp_peak]
  nlinarith only [hcomb, hp_abs, Finset.sum_nonneg (s := F) fun i _ => hq_nn i]

/-! ### Stretched-Exponential Level Summation -/
lemma inv_sq_sum_le_two (N : ℕ) : ∑ n ∈ Finset.Icc 1 N, (1 : ℝ) / (n : ℝ) ^ 2 ≤ 2 := by
  have hstrong : ∀ N : ℕ, 1 ≤ N → ∑ n ∈ Finset.Icc 1 N, (1 : ℝ) / (n : ℝ) ^ 2 ≤ 2 - 1 / (N : ℝ) := by
    intro N hN; induction N, hN using Nat.le_induction with
    | base => simp; norm_num
    | succ k hk ih =>
        rw [show Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) by ext n; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
          Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
        have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
        have hstep : (1 : ℝ) / ((k : ℝ) + 1) ^ 2 ≤ 1 / (k : ℝ) - 1 / ((k : ℝ) + 1) := by
          rw [div_sub_div _ _ hk_pos.ne' (by linarith : (k : ℝ) + 1 ≠ 0), one_mul, mul_one, add_sub_cancel_left]
          exact div_le_div_of_nonneg_left zero_le_one (by positivity) (by nlinarith)
        push_cast; linarith
  rcases Nat.eq_zero_or_pos N with rfl | hpos
  · simp
  · linarith [hstrong N hpos, show (0 : ℝ) ≤ 1 / (N : ℝ) by positivity]
lemma pow_div_factorial_le_exp {x : ℝ} (hx : 0 ≤ x) (k : ℕ) : x ^ k / (Nat.factorial k : ℝ) ≤ Real.exp x :=
  (Finset.single_le_sum (f := fun j => x ^ j / (Nat.factorial j : ℝ))
    (fun _ _ => div_nonneg (pow_nonneg hx _) (Nat.cast_nonneg _)) (Finset.mem_range.mpr (Nat.lt_succ_self k))).trans
    (Real.sum_le_exp_of_nonneg hx (k + 1))
/-- Uniform-in-`N` stretched-exponential series bound for all `a > 0, ζ > 0`. -/
lemma stretched_exp_series_uniform_bound {a ζ : ℝ} (ha : 0 < a) (hζ : 0 < ζ) (N : ℕ) :
    let k := Nat.ceil (2 / ζ)
    ∑ n ∈ Finset.Icc 1 N, Real.exp (-a * (n : ℝ) ^ ζ) ≤ 2 * (Nat.factorial k : ℝ) / a ^ k := by
  intro k
  have hk_ge : (2 : ℝ) ≤ (k : ℝ) * ζ := (div_le_iff₀ hζ).mp (Nat.le_ceil (2 / ζ))
  have hterm : ∀ n ∈ Finset.Icc 1 N, Real.exp (-a * (n : ℝ) ^ ζ) ≤ ((Nat.factorial k : ℝ) / a ^ k) * (1 / (n : ℝ) ^ 2) := by
    intro n hn
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hn).1
    have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
    have hpow_ge : (n : ℝ) ^ 2 ≤ ((n : ℝ) ^ ζ) ^ k := by
      rw [← Real.rpow_natCast ((n : ℝ) ^ ζ) k, ← Real.rpow_mul hn_pos.le, ← Real.rpow_natCast (n : ℝ) 2]
      exact Real.rpow_le_rpow_of_exponent_le hn1 (by simpa [mul_comm] using hk_ge)
    have hlow : a ^ k * (n : ℝ) ^ 2 / (Nat.factorial k : ℝ) ≤ Real.exp (a * (n : ℝ) ^ ζ) :=
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hpow_ge (pow_nonneg ha.le k)) (Nat.cast_nonneg _)).trans
        (by rw [← mul_pow]; exact pow_div_factorial_le_exp (mul_nonneg ha.le (Real.rpow_nonneg hn_pos.le _)) k)
    have hinv := inv_anti₀ (div_pos (mul_pos (pow_pos ha k) (sq_pos_of_pos hn_pos)) (Nat.cast_pos.mpr (Nat.factorial_pos k))) hlow
    rw [← Real.exp_neg, ← neg_mul] at hinv
    rwa [show (a ^ k * (n : ℝ) ^ 2 / (Nat.factorial k : ℝ))⁻¹ = ((Nat.factorial k : ℝ) / a ^ k) * (1 / (n : ℝ) ^ 2) by
      field_simp [ha.ne', hn_pos.ne', (Nat.cast_pos.mpr (Nat.factorial_pos k)).ne']] at hinv
  calc ∑ n ∈ Finset.Icc 1 N, Real.exp (-a * (n : ℝ) ^ ζ)
      ≤ ((Nat.factorial k : ℝ) / a ^ k) * ∑ n ∈ Finset.Icc 1 N, (1 : ℝ) / (n : ℝ) ^ 2 := by
        rw [Finset.mul_sum]; exact Finset.sum_le_sum hterm
    _ ≤ ((Nat.factorial k : ℝ) / a ^ k) * 2 := mul_le_mul_of_nonneg_left (inv_sq_sum_le_two N) (by positivity)
    _ = 2 * (Nat.factorial k : ℝ) / a ^ k := by ring

/-- **Stretched-Exponential Level Summation Theorem:**
Uniform-in-`N` stretched-exponential logarithmic moment bound `Φ(q exp(c₂ [log(2 + q)]^ζ)) ≤ B < ∞`. -/
theorem stretched_exp_level_summation {α : Type*}
    (Φ : (α → ℝ) → ℝ)
    (hΦ_mono : ∀ f g : α → ℝ, (∀ x, f x ≤ g x) → Φ f ≤ Φ g)
    (hΦ_add : ∀ f g : α → ℝ, Φ (fun x => f x + g x) = Φ f + Φ g)
    (hΦ_smul : ∀ (r : ℝ) (f : α → ℝ), 0 ≤ r → Φ (fun x => r * f x) = r * Φ f)
    (hΦ_zero : Φ (fun _ => 0) = 0)
    (q : α → ℝ) {K ζ c C M₀ : ℝ} {N : ℕ}
    (hK : 1 < K) (hζ0 : 0 < ζ) (hc : 0 < c) (hC : 0 ≤ C) (hN : 1 ≤ N)
    (hq_nn : ∀ x, 0 ≤ q x) (hq_top : ∀ x, q x ≤ K ^ N) (hM₀ : Φ q ≤ M₀)
    (hTail : ∀ n ∈ Finset.Icc 1 (N - 1), Φ (fun x => if K ^ n < q x then q x else 0) ≤ C * Real.exp (-c * (n : ℝ) ^ ζ)) :
    let L_K : ℝ := Real.log (2 + K)
    let c₂ : ℝ := c / (2 * (2 * L_K) ^ ζ)
    let k : ℕ := Nat.ceil (2 / ζ)
    0 < c₂ ∧ Φ (fun x => q x * Real.exp (c₂ * (Real.log (2 + q x)) ^ ζ)) ≤
      Real.exp (c₂ * L_K ^ ζ) * M₀ + C * (2 * (Nat.factorial k : ℝ) / (c / 2) ^ k) := by
  intro L_K c₂ k
  have hLK_pos : 0 < L_K := Real.log_pos (by linarith)
  have hc2_pos : 0 < c₂ := div_pos hc (mul_pos two_pos (Real.rpow_pos_of_pos (by linarith) ζ))
  refine ⟨hc2_pos, ?_⟩
  have hΦ_sum : ∀ (s : Finset ℕ) (g : ℕ → α → ℝ), Φ (fun x => ∑ n ∈ s, g n x) = ∑ n ∈ s, Φ (g n) := by
    intro s g; induction s using Finset.induction with
    | empty => simpa using hΦ_zero
    | insert a s ha ih =>
        rw [show (fun x => ∑ n ∈ insert a s, g n x) = fun x => g a x + ∑ n ∈ s, g n x from funext fun _ => Finset.sum_insert ha,
          hΦ_add, ih, Finset.sum_insert ha]
  have hpt : ∀ x : α, q x * Real.exp (c₂ * (Real.log (2 + q x)) ^ ζ) ≤ Real.exp (c₂ * L_K ^ ζ) * q x +
      ∑ n ∈ Finset.Icc 1 (N - 1), Real.exp (c₂ * L_K ^ ζ * ((n : ℝ) + 1) ^ ζ) * (if K ^ n < q x then q x else 0) := fun x => by
    have hsum_nn : 0 ≤ ∑ n ∈ Finset.Icc 1 (N - 1), Real.exp (c₂ * L_K ^ ζ * ((n : ℝ) + 1) ^ ζ) * (if K ^ n < q x then q x else 0) :=
      Finset.sum_nonneg fun _ _ => mul_nonneg (Real.exp_pos _).le (by split_ifs <;> linarith [hq_nn x])
    by_cases hleK : q x ≤ K
    · have hlog : Real.log (2 + q x) ≤ L_K := Real.log_le_log (by linarith [hq_nn x]) (by linarith)
      have hexp := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (Real.log_nonneg (by linarith [hq_nn x])) hlog hζ0.le) hc2_pos.le)
      linarith [mul_le_mul_of_nonneg_left hexp (hq_nn x)]
    · push Not at hleK
      have hex_n : ∃ n ∈ Finset.Icc 1 (N - 1), K ^ n < q x ∧ q x ≤ K ^ (n + 1) := by
        let S := (Finset.Icc 1 (N - 1)).filter (fun n => K ^ n < q x)
        have hS_ne : S.Nonempty := ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, by
          by_contra hle; have hN1 : N = 1 := by omega
          subst hN1; linarith [hq_top x]⟩, by simpa using hleK⟩⟩
        rcases Finset.mem_filter.mp (Finset.max'_mem S hS_ne) with ⟨hn₀_icc, hn₀_lt⟩
        refine ⟨S.max' hS_ne, hn₀_icc, hn₀_lt, ?_⟩
        by_cases htop : S.max' hS_ne = N - 1
        · rw [show S.max' hS_ne + 1 = N by omega]; exact hq_top x
        · by_contra hgt; push Not at hgt
          have hleN1 := (Finset.mem_Icc.mp hn₀_icc).2
          have := Finset.le_max' S (S.max' hS_ne + 1) (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hgt⟩); omega
      rcases hex_n with ⟨n, hn_icc, hgt, hle⟩
      have h2K : ∀ m : ℕ, 1 ≤ m → 2 + K ^ m ≤ (2 + K) ^ m := fun m hm => by
        induction m, hm using Nat.le_induction with
        | base => simp
        | succ m _ ih =>
            have h1 : (1 : ℝ) ≤ (2 + K) ^ m := one_le_pow₀ (by linarith)
            have h2 : K ^ m ≤ (2 + K) ^ m := pow_le_pow_left₀ (by linarith) (by linarith) m
            calc 2 + K ^ (m + 1) = 2 + K * K ^ m := by ring
              _ ≤ 2 * (2 + K) ^ m + K * (2 + K) ^ m := by nlinarith
              _ = (2 + K) ^ (m + 1) := by ring
      have hlog : Real.log (2 + q x) ≤ ((n : ℝ) + 1) * L_K := by
        calc Real.log (2 + q x) ≤ Real.log ((2 + K) ^ (n + 1)) := Real.log_le_log (by linarith [hq_nn x]) (by linarith [h2K (n + 1) (Nat.succ_pos n)])
          _ = ((n + 1 : ℕ) : ℝ) * L_K := Real.log_pow (2 + K) (n + 1)
          _ = ((n : ℝ) + 1) * L_K := by push_cast; rfl
      have hrpow : (Real.log (2 + q x)) ^ ζ ≤ L_K ^ ζ * ((n : ℝ) + 1) ^ ζ := by
        rw [mul_comm, ← Real.mul_rpow (by positivity : 0 ≤ (n : ℝ) + 1) hLK_pos.le]
        exact Real.rpow_le_rpow (Real.log_nonneg (by linarith [hq_nn x])) hlog hζ0.le
      have hexp : Real.exp (c₂ * (Real.log (2 + q x)) ^ ζ) ≤ Real.exp (c₂ * L_K ^ ζ * ((n : ℝ) + 1) ^ ζ) :=
        Real.exp_le_exp.mpr (by rw [mul_assoc c₂]; exact mul_le_mul_of_nonneg_left hrpow hc2_pos.le)
      have hsingle : Real.exp (c₂ * L_K ^ ζ * ((n : ℝ) + 1) ^ ζ) * q x ≤
          ∑ m ∈ Finset.Icc 1 (N - 1), Real.exp (c₂ * L_K ^ ζ * ((m : ℝ) + 1) ^ ζ) * (if K ^ m < q x then q x else 0) := by
        simpa [hgt] using Finset.single_le_sum
          (f := fun m : ℕ => Real.exp (c₂ * L_K ^ ζ * ((m : ℝ) + 1) ^ ζ) * (if K ^ m < q x then q x else 0))
          (fun _ _ => mul_nonneg (Real.exp_pos _).le (by split_ifs <;> linarith [hq_nn x])) hn_icc
      nlinarith [mul_le_mul_of_nonneg_left hexp (hq_nn x), mul_nonneg (Real.exp_pos (c₂ * L_K ^ ζ)).le (hq_nn x)]
  have h1 := hΦ_mono _ _ hpt; rw [hΦ_add, hΦ_smul _ _ (Real.exp_pos _).le, hΦ_sum] at h1
  have htail_sum : ∑ n ∈ Finset.Icc 1 (N - 1), Φ (fun x => Real.exp (c₂ * L_K ^ ζ * ((n : ℝ) + 1) ^ ζ) * (if K ^ n < q x then q x else 0)) ≤
      C * (2 * (Nat.factorial k : ℝ) / (c / 2) ^ k) := by
    have hstep : ∀ n ∈ Finset.Icc 1 (N - 1), Φ (fun x => Real.exp (c₂ * L_K ^ ζ * ((n : ℝ) + 1) ^ ζ) * (if K ^ n < q x then q x else 0)) ≤
        C * Real.exp (-(c / 2) * (n : ℝ) ^ ζ) := fun n hn => by
      rw [hΦ_smul _ _ (Real.exp_pos _).le]
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hn).1
      have h2n : ((n : ℝ) + 1) ^ ζ ≤ (2 : ℝ) ^ ζ * (n : ℝ) ^ ζ := by
        rw [← Real.mul_rpow zero_le_two (by linarith)]; exact Real.rpow_le_rpow (by linarith) (by linarith) hζ0.le
      have hcancel : c₂ * L_K ^ ζ * (2 : ℝ) ^ ζ = c / 2 := by
        simp only [c₂]; rw [Real.mul_rpow zero_le_two hLK_pos.le]
        have hne : (2 : ℝ) ^ ζ * L_K ^ ζ ≠ 0 := mul_ne_zero (Real.rpow_pos_of_pos two_pos ζ).ne' (Real.rpow_pos_of_pos hLK_pos ζ).ne'
        field_simp [hne]
      have hexp_b : c₂ * L_K ^ ζ * ((n : ℝ) + 1) ^ ζ ≤ (c / 2) * (n : ℝ) ^ ζ := by
        have := mul_le_mul_of_nonneg_left h2n (mul_nonneg hc2_pos.le (Real.rpow_nonneg hLK_pos.le ζ))
        calc c₂ * L_K ^ ζ * ((n : ℝ) + 1) ^ ζ ≤ (c₂ * L_K ^ ζ * (2 : ℝ) ^ ζ) * (n : ℝ) ^ ζ := by linarith
          _ = (c / 2) * (n : ℝ) ^ ζ := by rw [hcancel]
      calc Real.exp (c₂ * L_K ^ ζ * ((n : ℝ) + 1) ^ ζ) * Φ (fun x => if K ^ n < q x then q x else 0)
          ≤ C * Real.exp (c₂ * L_K ^ ζ * ((n : ℝ) + 1) ^ ζ + -c * (n : ℝ) ^ ζ) := by
            rw [Real.exp_add]; linarith [mul_le_mul_of_nonneg_left (hTail n hn) (Real.exp_pos (c₂ * L_K ^ ζ * ((n : ℝ) + 1) ^ ζ)).le]
        _ ≤ C * Real.exp (-(c / 2) * (n : ℝ) ^ ζ) := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hC
    exact (Finset.sum_le_sum hstep).trans (by rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left (stretched_exp_series_uniform_bound (half_pos hc) hζ0 (N - 1)) hC)
  linarith [mul_le_mul_of_nonneg_left hM₀ (Real.exp_pos (c₂ * L_K ^ ζ)).le]
end PeakMassAndAbsorption

/-! ## Section 4: Nonnormal Complex-Symmetric Resolvent Bound & Unitary Scattering
 -/
section NonnormalResolventAndScattering
variable {n : Type*} [Fintype n] [DecidableEq n]
omit [DecidableEq n] in
/-- **Exact Complex-Symmetric Hilbert–Schmidt Identity:**
`‖G‖_HS² = Re Tr(G²) + 2 ∑_{i,j} (V_{ij})² = Re Tr(G²) + 2 Tr(V²)`. -/
theorem complex_symm_hsNormSq_identity (G : Matrix n n ℂ) (hG : Gᵀ = G) :
    hsNormSq G = (Matrix.trace (G * G)).re + 2 * ∑ i : n, ∑ j : n, (entryIm G i j) ^ 2 ∧
      ∑ i : n, ∑ j : n, (entryIm G i j) ^ 2 = Matrix.trace (entryIm G * entryIm G) := by
  have hsym : ∀ i j, G j i = G i j := fun i j => congrFun (congrFun hG i) j
  refine ⟨?_, ?_⟩
  · rw [Matrix.trace, Complex.re_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    unfold hsNormSq; refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Matrix.diag, Matrix.mul_apply, Complex.re_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hsym i j]; simp only [entryIm, Complex.sq_norm, Complex.normSq_apply, Complex.mul_re]; ring
  · rw [Matrix.trace]; refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Matrix.diag, Matrix.mul_apply, entryIm]
    exact Finset.sum_congr rfl fun j _ => by rw [congrArg Complex.im (hsym i j), sq]

/-- For any real symmetric PSD matrix `V`, `Tr(V²) ≤ (Tr V)²`. -/
theorem real_psd_trace_sq_le_sq_trace {V : Matrix n n ℝ} (hV : V.PosSemidef) :
    Matrix.trace (V * V) ≤ (Matrix.trace V) ^ 2 := by
  have hH := hV.isHermitian; let lam := hH.eigenvalues; let U : Matrix n n ℝ := hH.eigenvectorUnitary
  have hU'U : Uᴴ * U = 1 := Unitary.coe_star_mul_self hH.eigenvectorUnitary
  have hspec : V = U * Matrix.diagonal lam * Uᴴ := by
    simpa [U, lam, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using hH.spectral_theorem
  have hsq : V * V = U * (Matrix.diagonal lam * Matrix.diagonal lam) * Uᴴ := by
    rw [hspec]; calc U * Matrix.diagonal lam * Uᴴ * (U * Matrix.diagonal lam * Uᴴ)
        = U * Matrix.diagonal lam * (Uᴴ * U) * Matrix.diagonal lam * Uᴴ := by simp only [Matrix.mul_assoc]
      _ = U * (Matrix.diagonal lam * Matrix.diagonal lam) * Uᴴ := by rw [hU'U, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  have htr2 : Matrix.trace (V * V) = ∑ i : n, (lam i) ^ 2 := by
    rw [hsq, Matrix.trace_mul_cycle, hU'U, Matrix.one_mul, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal]
    exact Finset.sum_congr rfl fun _ _ => (sq _).symm
  rw [hH.trace_eq_sum_eigenvalues, htr2, sq, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_; rw [Finset.mul_sum, sq]
  exact Finset.single_le_sum (f := fun j => lam i * lam j) (fun j _ => mul_nonneg (hV.eigenvalues_nonneg i) (hV.eigenvalues_nonneg j)) (Finset.mem_univ i)

/-- **Nonnormal Complex-Symmetric Resolvent Bound:**
`‖G‖_op ≤ ‖G‖_HS ≤ 2 n / d`. -/
theorem nonnormal_complex_symm_resolvent_bound (G : Matrix n n ℂ) (hG : Gᵀ = G)
    (hV_psd : (entryIm G).PosSemidef) (E : ℝ) {d : ℝ} (hd : 0 < d) (μ : n → ℂ)
    (hdist : ∀ i, d ≤ ‖μ i - (E : ℂ)‖)
    (htr1 : Matrix.trace G = ∑ i : n, (μ i - (E : ℂ))⁻¹)
    (htr2 : Matrix.trace (G * G) = ∑ i : n, ((μ i - (E : ℂ))⁻¹) ^ 2) :
    hsNorm G ≤ 2 * (Fintype.card n : ℝ) / d ∧ OpNormLe G (2 * (Fintype.card n : ℝ) / d) := by
  have hinv : ∀ i, ‖(μ i - (E : ℂ))⁻¹‖ ≤ d⁻¹ := fun i => by rw [norm_inv]; exact inv_anti₀ hd (hdist i)
  have htrV : |Matrix.trace (entryIm G)| ≤ (Fintype.card n : ℝ) / d := by
    rw [show Matrix.trace (entryIm G) = (Matrix.trace G).im by simp [Matrix.trace, entryIm, Complex.im_sum]]
    exact (Complex.abs_im_le_norm _).trans (by rw [htr1]; exact (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ => hinv i).trans (by simp [div_eq_mul_inv])))
  have htrG2 : (Matrix.trace (G * G)).re ≤ (Fintype.card n : ℝ) / d ^ 2 := by
    calc (Matrix.trace (G * G)).re ≤ ‖Matrix.trace (G * G)‖ := Complex.re_le_norm _
      _ ≤ ∑ i : n, ‖((μ i - (E : ℂ))⁻¹) ^ 2‖ := by rw [htr2]; exact norm_sum_le _ _
      _ ≤ ∑ _i : n, (d⁻¹) ^ 2 := Finset.sum_le_sum fun i _ => by rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (hinv i) 2
      _ = (Fintype.card n : ℝ) / d ^ 2 := by simp [div_eq_mul_inv, inv_pow]
  have hid := complex_symm_hsNormSq_identity G hG
  have hV2 : Matrix.trace (entryIm G * entryIm G) ≤ ((Fintype.card n : ℝ) / d) ^ 2 :=
    (real_psd_trace_sq_le_sq_trace hV_psd).trans (by rw [← sq_abs]; exact sq_le_sq' (by linarith [abs_nonneg (Matrix.trace (entryIm G))]) htrV)
  have hhs_sq : hsNormSq G ≤ (2 * (Fintype.card n : ℝ) / d) ^ 2 := by
    rw [hid.1, hid.2]
    rcases Nat.eq_zero_or_pos (Fintype.card n) with h0 | hpos
    · simp only [h0, Nat.cast_zero, mul_zero, zero_div, zero_pow two_ne_zero] at htrG2 hV2 ⊢; linarith
    · have hn1 : (1 : ℝ) ≤ (Fintype.card n : ℝ) := by exact_mod_cast hpos
      have hcard_le : (Fintype.card n : ℝ) / d ^ 2 ≤ ((Fintype.card n : ℝ) / d) ^ 2 := by
        rw [div_pow]; exact div_le_div_of_nonneg_right (by nlinarith) (sq_nonneg d)
      have hsq4 : (2 * (Fintype.card n : ℝ) / d) ^ 2 = 4 * ((Fintype.card n : ℝ) / d) ^ 2 := by ring
      linarith [sq_nonneg ((Fintype.card n : ℝ) / d)]
  have hhs : hsNorm G ≤ 2 * (Fintype.card n : ℝ) / d := (Real.sqrt_le_iff).mpr ⟨by positivity, hhs_sq⟩
  exact ⟨hhs, opNormLe_mono (opNormLe_hsNorm G) hhs⟩

/-- **Ward Imaginary-Part & Unitary Scattering Identities:**
For real symmetric `H₀`, nonnegative diagonal `D = diag(D_vec)` supported on `A`,
`H_y = H₀ - i D`, `G = (H_y - E)⁻¹`:
1. Complex symmetry `Gᵀ = G`
2. Ward identities `matIm G = Gᴴ D G = G D Gᴴ` and PSD `(entryIm G).PosSemidef`
3. Unitary scattering matrix `S = I + 2i W_A G_{AA} W_A` satisfies `Sᴴ S = I` and `S Sᴴ = I`
4. `F = G_{:, A} W_A` satisfies `‖F‖_op ≤ √C` whenever `‖G‖_op ≤ C`. -/
theorem complex_symm_ward_and_unitary_scattering (H₀ : Matrix n n ℝ) (hH₀ : H₀ᵀ = H₀)
    (D_vec : n → ℝ) (hD_nn : ∀ i, 0 ≤ D_vec i) (A : Finset n) (hD_supp : ∀ i ∉ A, D_vec i = 0)
    (E : ℝ) (G : Matrix n n ℂ)
    (hAG : (H₀.map Complex.ofReal - (E : ℂ) • 1 -
      Matrix.diagonal (fun i => Complex.I * (D_vec i : ℂ))) * G = 1)
    (hGA : G * (H₀.map Complex.ofReal - (E : ℂ) • 1 -
      Matrix.diagonal (fun i => Complex.I * (D_vec i : ℂ))) = 1) :
    let D : Matrix n n ℂ := Matrix.diagonal (fun i => (D_vec i : ℂ))
    let W_A : Matrix {i // i ∈ A} {i // i ∈ A} ℂ :=
      Matrix.diagonal (fun i => (Real.sqrt (D_vec i.1) : ℂ))
    let S : Matrix {i // i ∈ A} {i // i ∈ A} ℂ := 1 + (2 * Complex.I) • (W_A * submat G A A * W_A)
    let F : Matrix n {i // i ∈ A} ℂ := fun i j => G i j.1 * (Real.sqrt (D_vec j.1) : ℂ)
    Gᵀ = G ∧
    matIm G = Gᴴ * D * G ∧
    matIm G = G * D * Gᴴ ∧
    (entryIm G).PosSemidef ∧
    Sᴴ * S = 1 ∧ S * Sᴴ = 1 ∧
    ∀ C : ℝ, OpNormLe G C → OpNormLe F (Real.sqrt C) := by
  intro D W_A S F
  have hH0_herm : (H₀.map Complex.ofReal).IsHermitian := by
    ext i j; simp only [Matrix.conjTranspose_apply, Matrix.map_apply, Complex.star_def, Complex.conj_ofReal]
    exact congrArg Complex.ofReal (congrFun (congrFun hH₀ i) j)
  have hG_symm : Gᵀ = G := by
    let M := H₀.map Complex.ofReal - (E : ℂ) • (1 : Matrix n n ℂ) - Matrix.diagonal (fun i => Complex.I * (D_vec i : ℂ))
    have hM_T : Mᵀ = M := by
      ext i j; simp only [M, Matrix.transpose_apply, Matrix.sub_apply, Matrix.map_apply, Matrix.smul_apply]
      have h1 : H₀ j i = H₀ i j := congrFun (congrFun hH₀ i) j
      by_cases hij : i = j
      · subst hij; simp
      · simp [h1, Matrix.one_apply_ne hij, Matrix.one_apply_ne (Ne.symm hij), Matrix.diagonal_apply_ne _ hij, Matrix.diagonal_apply_ne _ (Ne.symm hij)]
    have hT : Gᵀ * M = 1 := by
      have h := congrArg Matrix.transpose hAG; rw [Matrix.transpose_mul, Matrix.transpose_one, hM_T] at h; exact h
    calc Gᵀ = Gᵀ * (M * G) := by rw [hAG, Matrix.mul_one]
      _ = (Gᵀ * M) * G := (Matrix.mul_assoc _ _ _).symm
      _ = G := by rw [hT, Matrix.one_mul]
  have hmatD : matIm (Matrix.diagonal (fun i => Complex.I * (D_vec i : ℂ))) = D := by
    rw [matIm_diagonal]; ext i j; by_cases hij : i = j <;> simp [D, hij]
  have hwardL : matIm G = Gᴴ * D * G := by rw [← hmatD]; exact ward_matIm_left hH0_herm E hAG
  have hwardR : matIm G = G * D * Gᴴ := by rw [← hmatD]; exact ward_matIm_right hH0_herm E hGA
  have hentry_eq : ∀ i j, ((entryIm G i j : ℝ) : ℂ) = matIm G i j := fun i j => by
    unfold matIm entryIm; simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.conjTranspose_apply, smul_eq_mul]
    have hji : G j i = G i j := congrFun (congrFun hG_symm i) j
    rw [hji, sub_star_eq_two_I_mul_im]
    field_simp [show (2 * Complex.I : ℂ) ≠ 0 by simp [Complex.I_ne_zero]]
  have hV_psd : (entryIm G).PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨by ext i j; exact congrArg Complex.im (congrFun (congrFun hG_symm i) j), fun x => ?_⟩
    let xc : n → ℂ := fun i => (x i : ℂ)
    have hquad : (star x ⬝ᵥ (entryIm G *ᵥ x) : ℝ) = (cInner xc (matIm G *ᵥ xc)).re := by
      simp only [dotProduct, Matrix.mulVec, cInner, xc, star_trivial, Complex.re_sum, Complex.star_def, Complex.conj_ofReal]
      refine Finset.sum_congr rfl fun i _ => ?_; rw [Finset.mul_sum, Finset.mul_sum, Complex.re_sum]
      exact Finset.sum_congr rfl fun j _ => by rw [← hentry_eq i j]; norm_cast
    rw [hquad, quadForm_matIm_eq_im_cInner, (im_cInner_eq_sum_dissipative hH0_herm E hAG hGA xc).1]
    exact Finset.sum_nonneg fun i _ => by
      simp only [Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, one_mul, zero_add]
      exact mul_nonneg (hD_nn i) (sq_nonneg _)
  have hW_herm : W_Aᴴ = W_A := diag_real_conjTranspose (fun i : {x // x ∈ A} => Real.sqrt (D_vec i.1))
  have hW_sq : W_A * W_A = Matrix.diagonal (fun i : {x // x ∈ A} => (D_vec i.1 : ℂ)) := by
    rw [Matrix.diagonal_mul_diagonal]; ext i j; by_cases hij : i = j
    · subst hij; simp only [Matrix.diagonal_apply_eq]; norm_cast; exact Real.mul_self_sqrt (hD_nn i.1)
    · simp [hij]
  have hdiff_sub : ∀ {M₁ M₂ : Matrix n n ℂ}, matIm G = M₁ * D * M₂ →
      submat G A A - (submat G A A)ᴴ = (2 * Complex.I) • (submat M₁ A A * (W_A * W_A) * submat M₂ A A) := by
    intro M₁ M₂ hM
    have hdiff : G - Gᴴ = (2 * Complex.I) • (M₁ * D * M₂) := by
      have := congrArg (fun M => (2 * Complex.I : ℂ) • M) hM; unfold matIm at this
      rwa [smul_smul, mul_inv_cancel₀ (by simp [Complex.I_ne_zero]), one_smul] at this
    ext i j; have hij := congrFun (congrFun hdiff i.1) j.1
    simp only [submat, Matrix.sub_apply, Matrix.conjTranspose_apply, Matrix.smul_apply, smul_eq_mul] at hij ⊢
    rw [hij]; congr 1
    change ∑ k : n, (M₁ * D) i.1 k * M₂ k j.1 = ∑ k : {x // x ∈ A}, (submat M₁ A A * (W_A * W_A)) i k * submat M₂ A A k j
    rw [← Finset.sum_subset (Finset.subset_univ A)]
    · rw [← Finset.sum_coe_sort A (fun k => (M₁ * D) i.1 k * M₂ k j.1)]
      exact Finset.sum_congr rfl fun k _ => by simp only [D, hW_sq, Matrix.mul_diagonal, submat]
    · intro k _ hk; simp only [D, Matrix.mul_diagonal]; simp [hD_supp k hk]
  have hGAA_diffL := hdiff_sub hwardL; have hGAA_diffR := hdiff_sub hwardR
  have hS_adj : Sᴴ = 1 - (2 * Complex.I) • (W_A * (submat G A A)ᴴ * W_A) := by
    simp only [S, Matrix.conjTranspose_add, Matrix.conjTranspose_one, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, hW_herm, Matrix.mul_assoc]
    rw [show star (2 * Complex.I) = -(2 * Complex.I) by simp, neg_smul, sub_eq_add_neg]
  have h2I2 : (2 * Complex.I) * (2 * Complex.I) = (-4 : ℂ) := by
    calc (2 * Complex.I) * (2 * Complex.I) = 4 * (Complex.I * Complex.I) := by ring
      _ = -4 := by rw [Complex.I_mul_I]; ring
  have hSS1 : Sᴴ * S = 1 := by
    rw [hS_adj]; simp only [S, Matrix.sub_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul, smul_sub, smul_smul]
    have hsub : W_A * submat G A A * W_A - W_A * (submat G A A)ᴴ * W_A =
        (2 * Complex.I) • (W_A * (submat G A A)ᴴ * W_A * (W_A * submat G A A * W_A)) := by
      rw [← Matrix.sub_mul, ← Matrix.mul_sub, hGAA_diffL, Matrix.mul_smul, Matrix.smul_mul]; simp only [Matrix.mul_assoc]; rfl
    calc 1 - (2 * Complex.I) • (W_A * (submat G A A)ᴴ * W_A) + ((2 * Complex.I) • (W_A * submat G A A * W_A) -
          ((2 * Complex.I) * (2 * Complex.I)) • (W_A * (submat G A A)ᴴ * W_A * (W_A * submat G A A * W_A)))
        = 1 + (2 * Complex.I) • (W_A * submat G A A * W_A - W_A * (submat G A A)ᴴ * W_A) -
          (-4 : ℂ) • (W_A * (submat G A A)ᴴ * W_A * (W_A * submat G A A * W_A)) := by rw [smul_sub, h2I2]; abel
      _ = 1 := by rw [hsub, smul_smul, h2I2, add_sub_cancel_right]
  have hSS2 : S * Sᴴ = 1 := by
    rw [hS_adj]; simp only [S, Matrix.add_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul, smul_add, smul_smul]
    have hsub : W_A * submat G A A * W_A - W_A * (submat G A A)ᴴ * W_A =
        (2 * Complex.I) • (W_A * submat G A A * W_A * (W_A * (submat G A A)ᴴ * W_A)) := by
      rw [← Matrix.sub_mul, ← Matrix.mul_sub, hGAA_diffR, Matrix.mul_smul, Matrix.smul_mul]; simp only [Matrix.mul_assoc]; rfl
    calc 1 + (2 * Complex.I) • (W_A * submat G A A * W_A) - ((2 * Complex.I) • (W_A * (submat G A A)ᴴ * W_A) +
          ((2 * Complex.I) * (2 * Complex.I)) • (W_A * submat G A A * W_A * (W_A * (submat G A A)ᴴ * W_A)))
        = 1 + (2 * Complex.I) • (W_A * submat G A A * W_A - W_A * (submat G A A)ᴴ * W_A) -
          (-4 : ℂ) • (W_A * submat G A A * W_A * (W_A * (submat G A A)ᴴ * W_A)) := by rw [smul_sub, h2I2]; abel
      _ = 1 := by rw [hsub, smul_smul, h2I2, add_sub_cancel_right]
  have hF_op : ∀ C : ℝ, OpNormLe G C → OpNormLe F (Real.sqrt C) := fun C hGC => by
    have hFF : F * Fᴴ = matIm G := by
      rw [hwardR]; ext i j; change ∑ k : {x // x ∈ A}, F i k * star (F j k) = ∑ k : n, (G * D) i k * Gᴴ k j
      symm; rw [← Finset.sum_subset (Finset.subset_univ A)]
      · rw [← Finset.sum_coe_sort A (fun k => (G * D) i k * Gᴴ k j)]; refine Finset.sum_congr rfl fun k _ => ?_
        simp only [D, Matrix.mul_diagonal, F, Matrix.conjTranspose_apply]
        have hsq : (Real.sqrt (D_vec k.1) : ℂ) * star (Real.sqrt (D_vec k.1) : ℂ) = (D_vec k.1 : ℂ) := by
          simp only [Complex.star_def, Complex.conj_ofReal]; norm_cast; exact Real.mul_self_sqrt (hD_nn k.1)
        calc G i k.1 * (D_vec k.1 : ℂ) * star (G j k.1) = G i k.1 * ((Real.sqrt (D_vec k.1) : ℂ) * star (Real.sqrt (D_vec k.1) : ℂ)) * star (G j k.1) := by rw [hsq]
          _ = G i k.1 * (Real.sqrt (D_vec k.1) : ℂ) * star (G j k.1 * (Real.sqrt (D_vec k.1) : ℂ)) := by rw [star_mul']; ring
      · intro k _ hk; simp only [D, Matrix.mul_diagonal]; simp [hD_supp k hk]
    have hF'_op : OpNormLe Fᴴ (Real.sqrt C) := (opNormLe_iff_sq Fᴴ (Real.sqrt_nonneg C)).mpr fun u => by
      rw [Real.sq_sqrt hGC.1, ← cInner_self_re, cInner_mulVec_left, Matrix.conjTranspose_conjTranspose,
        Matrix.mulVec_mulVec, hFF, quadForm_matIm_eq_im_cInner]
      calc (cInner u (G *ᵥ u)).im ≤ vecNorm u * vecNorm (G *ᵥ u) := (Complex.im_le_norm _).trans (norm_cInner_le _ _)
        _ ≤ vecNorm u * (C * vecNorm u) := mul_le_mul_of_nonneg_left (hGC.2 u) (vecNorm_nonneg u)
        _ = C * vecNormSq u := by rw [← vecNorm_sq u]; ring
    simpa [Matrix.conjTranspose_conjTranspose] using opNormLe_conjTranspose hF'_op
  exact ⟨hG_symm, hwardL, hwardR, hV_psd, hSS1, hSS2, hF_op⟩
end NonnormalResolventAndScattering

/-! ## Section 5: Physical Heat Update Algebra & Pinelis `ℓ^p`-Freedman Calculus
 -/
section HeatUpdateAndPinelis

/-- **Exact Algebraic Rank-One Physical Heat Update Identities.** -/
theorem physical_heat_update_algebra (b t t_f lam Δ : ℝ) (r G_xx : ℂ)
    (hb : b ^ 2 + t = lam ^ 2) (hΔ : (b + Δ) ^ 2 + t_f = lam ^ 2) :
    let A_x : ℂ := 1 + 2 * (b : ℂ) * r - (t : ℂ) * r ^ 2
    let ξ : ℂ := (Δ : ℂ) + (t : ℂ) * r
    let U_x : ℂ := A_x * G_xx - r
    let z : ℂ := ξ / (A_x + r * ξ)
    Δ ^ 2 + 2 * b * Δ = t - t_f ∧ A_x + r * ξ = 1 + 2 * (b : ℂ) * r + r * (Δ : ℂ) ∧
    (1 + 2 * (b : ℂ) * r + r * (Δ : ℂ) ≠ 0 → z = (Δ : ℂ) + (t_f : ℂ) * r / (1 + 2 * (b : ℂ) * r + r * (Δ : ℂ))) ∧
    (0 < t → A_x ≠ 0 → A_x + r * ξ ≠ 0 → 1 + ξ * G_xx ≠ 0 →
      -(ξ / ((Real.sqrt t : ℂ) * (1 + ξ * G_xx))) = -(A_x / (Real.sqrt t : ℂ)) * (z / (1 + z * U_x))) := by
  intro A_x ξ U_x z
  have h1 : Δ ^ 2 + 2 * b * Δ = t - t_f := by linarith
  have h2 : A_x + r * ξ = 1 + 2 * (b : ℂ) * r + r * (Δ : ℂ) := by simp only [A_x, ξ]; ring
  refine ⟨h1, h2, fun hden => ?_, fun ht hAx hden hGden => ?_⟩
  · have h1c : (Δ : ℂ) ^ 2 + 2 * (b : ℂ) * (Δ : ℂ) = (t : ℂ) - (t_f : ℂ) := by exact_mod_cast h1
    simp only [z, h2]; rw [div_eq_iff hden, add_mul, div_mul_cancel₀ _ hden]; simp only [ξ]; linear_combination -r * h1c
  · have hsqt : (Real.sqrt t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr ht).ne'
    have h1zU : 1 + z * U_x = A_x * (1 + ξ * G_xx) / (A_x + r * ξ) := by
      simp only [z, U_x]; rw [eq_div_iff hden, add_mul, one_mul, mul_right_comm, div_mul_cancel₀ _ hden]; ring
    rw [h1zU]; simp only [z]; rw [div_div_div_cancel_right₀ hden]; field_simp [hsqt, hAx, hGden]

/-- Exact Sherman–Morrison rank-one matrix update:
for `A * G = 1`, `G' := G - (ξ / (1 + ξ G_{xx})) E_x(G)` satisfies `(A + ξ E_{xx}) * G' = 1`,
and in physical units `h = √t G`, `h'_{ij} = h_{ij} + c h_{ix} h_{xj}` with
`c = -ξ / (√t (1 + ξ G_{xx}))`. -/
theorem sherman_morrison_physical_update {n : Type*} [Fintype n] [DecidableEq n]
    (A G : Matrix n n ℂ) (hAG : A * G = 1) (x : n) (ξ : ℂ) {t : ℝ} (ht : 0 < t)
    (hden : 1 + ξ * G x x ≠ 0) :
    let E_xx : Matrix n n ℂ := Matrix.of fun i j => if i = x ∧ j = x then 1 else 0
    let G' : Matrix n n ℂ := Matrix.of fun i j => G i j - (ξ / (1 + ξ * G x x)) * (G i x * G x j)
    let c : ℂ := -(ξ / ((Real.sqrt t : ℂ) * (1 + ξ * G x x)))
    (A + ξ • E_xx) * G' = 1 ∧
    ∀ i j, (Real.sqrt t : ℂ) * G' i j =
      (Real.sqrt t : ℂ) * G i j + c * (((Real.sqrt t : ℂ) * G i x) * ((Real.sqrt t : ℂ) * G x j)) := by
  intro E_xx G' c; refine ⟨?_, fun i j => ?_⟩
  · ext i j; rw [Matrix.mul_apply]
    have hAGij : ∑ k : n, A i k * G k j = if i = j then 1 else 0 := by
      simpa [Matrix.mul_apply, Matrix.one_apply] using congrFun (congrFun hAG i) j
    have hAGix : ∑ k : n, A i k * G k x = if i = x then 1 else 0 := by
      simpa [Matrix.mul_apply, Matrix.one_apply] using congrFun (congrFun hAG i) x
    have hEsum : ∑ k : n, (ξ • E_xx) i k * G' k j = if i = x then ξ * G' x j else 0 := by
      by_cases hix : i = x
      · subst hix; simp_rw [show ∀ k, (ξ • E_xx) i k * G' k j = if k = i then ξ * G' i j else 0 from
          fun k => by by_cases hk : k = i <;> simp [E_xx, hk]]; simp
      · simp [E_xx, hix]
    have hAsum : ∑ k : n, A i k * G' k j = (if i = j then 1 else 0) - (if i = x then 1 else 0) * ((ξ / (1 + ξ * G x x)) * G x j) := by
      simp_rw [show ∀ k, A i k * G' k j = A i k * G k j - (A i k * G k x) * ((ξ / (1 + ξ * G x x)) * G x j) from
        fun k => by simp only [G', Matrix.of_apply]; ring, Finset.sum_sub_distrib, ← Finset.sum_mul, hAGij, hAGix]
    simp_rw [Matrix.add_apply, add_mul, Finset.sum_add_distrib]
    rw [hAsum, hEsum, Matrix.one_apply]
    by_cases hix : i = x
    · simp only [hix, ↓reduceIte, one_mul, G', Matrix.of_apply]
      have hcancel : -((ξ / (1 + ξ * G x x)) * G x j) + ξ * (G x j - ξ / (1 + ξ * G x x) * (G x x * G x j)) = 0 := by field_simp [hden]; ring
      linear_combination hcancel
    · simp [hix]
  · simp only [G', Matrix.of_apply, c]
    have hsqt : (Real.sqrt t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr ht).ne'
    field_simp [hsqt, hden]; ring

/-! ### Pinelis `ℓ^p`-Freedman (`p = 2, 4`) Calculus -/
private lemma hasDerivAt_of_eq {f g : ℝ → ℝ} {a b s : ℝ}
    (h : HasDerivAt f a s) (hf : ∀ x, f x = g x) (ha : a = b) : HasDerivAt g b s := by
  rw [← funext hf, ← ha]; exact h
lemma hasDerivAt_real_sinh (s : ℝ) : HasDerivAt Real.sinh (Real.cosh s) s :=
  hasDerivAt_of_eq (((Real.hasDerivAt_exp s).sub ((Real.hasDerivAt_exp (-s)).comp s (hasDerivAt_neg s))).div_const 2)
    (fun _ => by simp [Real.sinh_eq]) (by rw [Real.cosh_eq]; ring)
lemma hasDerivAt_real_cosh (s : ℝ) : HasDerivAt Real.cosh (Real.sinh s) s :=
  hasDerivAt_of_eq (((Real.hasDerivAt_exp s).add ((Real.hasDerivAt_exp (-s)).comp s (hasDerivAt_neg s))).div_const 2)
    (fun _ => by simp [Real.cosh_eq]) (by rw [Real.sinh_eq]; ring)

/-- From-scratch proof of `Real.tanh s ≤ s` for all `s ≥ 0`. -/
theorem real_tanh_le_self {s : ℝ} (hs : 0 ≤ s) : Real.tanh s ≤ s := by
  rw [Real.tanh_eq_sinh_div_cosh, div_le_iff₀ (Real.cosh_pos s)]
  let f : ℝ → ℝ := fun x => x * Real.cosh x - Real.sinh x
  have hderiv : ∀ x : ℝ, HasDerivAt f (x * Real.sinh x) x := fun x =>
    hasDerivAt_of_eq (((hasDerivAt_id x).mul (hasDerivAt_real_cosh x)).sub (hasDerivAt_real_sinh x))
      (fun _ => rfl) (by simp only [id_eq]; ring)
  have hmono : MonotoneOn f (Set.Ici 0) := monotoneOn_of_deriv_nonneg (convex_Ici 0)
    (fun x _ => (hderiv x).continuousAt.continuousWithinAt)
    (fun x _ => (hderiv x).differentiableAt.differentiableWithinAt)
    (fun x hx => by
      rw [(hderiv x).deriv]
      have hx0 : 0 ≤ x := le_of_lt (by simpa [interior_Ici] using hx)
      exact mul_nonneg hx0 (by rw [Real.sinh_eq]; linarith [Real.exp_le_exp.mpr (by linarith : -x ≤ x)]))
  linarith [hmono (Set.mem_Ici.mpr le_rfl) hs hs, show f 0 = 0 by simp [f]]

/-- Universal second-derivative bound for `g(s) = cosh(α r(s))`: `g''(s) ≤ p α² V² cosh(α r(s))`. -/
theorem cosh_second_deriv_bound {r r' : ℝ → ℝ} {s r'' α V p : ℝ}
    (hr_pos : 0 < r s) (hα : 0 ≤ α) (hV : 0 ≤ V) (hp : 1 ≤ p)
    (hr1 : HasDerivAt r (r' s) s) (hr2 : HasDerivAt r' r'' s)
    (hb1 : |r' s| ≤ V) (hb2 : r s * r'' ≤ (p - 1) * V ^ 2) :
    HasDerivAt (fun t => Real.cosh (α * r t)) (α * r' s * Real.sinh (α * r s)) s ∧
    ∃ g'' : ℝ, HasDerivAt (fun t => α * r' t * Real.sinh (α * r t)) g'' s ∧
      g'' ≤ p * α ^ 2 * V ^ 2 * Real.cosh (α * r s) := by
  have h1 : HasDerivAt (fun t => Real.cosh (α * r t)) (α * r' s * Real.sinh (α * r s)) s :=
    hasDerivAt_of_eq ((hasDerivAt_real_cosh (α * r s)).comp s (hr1.const_mul α)) (fun _ => rfl) (by ring)
  have h2 : HasDerivAt (fun t => α * r' t * Real.sinh (α * r t))
      (α * r'' * Real.sinh (α * r s) + α ^ 2 * (r' s) ^ 2 * Real.cosh (α * r s)) s :=
    hasDerivAt_of_eq ((hr2.const_mul α).mul ((hasDerivAt_real_sinh (α * r s)).comp s (hr1.const_mul α)))
      (fun _ => rfl) (by simp only [Function.comp_apply]; ring)
  refine ⟨h1, _, h2, ?_⟩
  have hcosh_pos : 0 < Real.cosh (α * r s) := Real.cosh_pos _
  have hsq : (r' s) ^ 2 ≤ V ^ 2 := by rw [← sq_abs (r' s)]; exact sq_le_sq' (by linarith [abs_nonneg (r' s)]) hb1
  have hterm1 : α ^ 2 * (r' s) ^ 2 * Real.cosh (α * r s) ≤ α ^ 2 * V ^ 2 * Real.cosh (α * r s) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsq (sq_nonneg α)) hcosh_pos.le
  have hterm2 : α * r'' * Real.sinh (α * r s) ≤ (p - 1) * α ^ 2 * V ^ 2 * Real.cosh (α * r s) := by
    by_cases hr2_nn : 0 ≤ r''
    · have hsinh : Real.sinh (α * r s) ≤ α * r s * Real.cosh (α * r s) := by
        have := real_tanh_le_self (mul_nonneg hα hr_pos.le); rwa [Real.tanh_eq_sinh_div_cosh, div_le_iff₀ hcosh_pos] at this
      calc α * r'' * Real.sinh (α * r s) ≤ α ^ 2 * (r s * r'') * Real.cosh (α * r s) := by
            linarith [mul_le_mul_of_nonneg_left hsinh (mul_nonneg hα hr2_nn)]
        _ ≤ (p - 1) * α ^ 2 * V ^ 2 * Real.cosh (α * r s) := by
            linarith [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb2 (sq_nonneg α)) hcosh_pos.le]
    · have hsinh_nn : 0 ≤ Real.sinh (α * r s) := by rw [Real.sinh_eq]; linarith [Real.exp_le_exp.mpr (by nlinarith : -(α * r s) ≤ α * r s)]
      have hle0 := mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hα (le_of_not_ge hr2_nn)) hsinh_nn
      have hge0 : 0 ≤ (p - 1) * α ^ 2 * V ^ 2 * Real.cosh (α * r s) := mul_nonneg (mul_nonneg (mul_nonneg (by linarith) (sq_nonneg _)) (sq_nonneg _)) hcosh_pos.le
      linarith
  linarith
section LpDirectionalDerivatives
variable {n : Type*} [Fintype n]
def lpNorm2 (x : n → ℂ) : ℝ := Real.sqrt (∑ i : n, ‖x i‖ ^ 2)
def lpNorm4 (x : n → ℂ) : ℝ := Real.sqrt (Real.sqrt (∑ i : n, ‖x i‖ ^ 4))
def r2Eps (x v : n → ℂ) (ε s : ℝ) : ℝ := Real.sqrt ((∑ i : n, ‖x i + (s : ℂ) * v i‖ ^ 2) + ε ^ 2)
def r4Eps (x v : n → ℂ) (ε s : ℝ) : ℝ := Real.sqrt (Real.sqrt ((∑ i : n, ‖x i + (s : ℂ) * v i‖ ^ 4) + ε ^ 4))
private lemma norm_add_mul_sq_poly (a b : ℂ) (s : ℝ) :
    ‖a + (s : ℂ) * b‖ ^ 2 = ‖a‖ ^ 2 + 2 * (a.re * b.re + a.im * b.im) * s + ‖b‖ ^ 2 * s ^ 2 := by
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]; ring
private lemma hasDerivAt_norm_sq_line (a b : ℂ) (s : ℝ) :
    HasDerivAt (fun t : ℝ => ‖a + (t : ℂ) * b‖ ^ 2) (2 * ((a + (s : ℂ) * b).re * b.re + (a + (s : ℂ) * b).im * b.im)) s :=
  hasDerivAt_of_eq (((hasDerivAt_const s (‖a‖ ^ 2)).add ((hasDerivAt_id s).const_mul (2 * (a.re * b.re + a.im * b.im)))).add
      ((hasDerivAt_pow 2 s).const_mul (‖b‖ ^ 2)))
    (fun t => (norm_add_mul_sq_poly a b t).symm)
    (by simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.sq_norm, Complex.normSq_apply]; ring)
private lemma real_inner_sq_le_norm_sq (z w : ℂ) : (z.re * w.re + z.im * w.im) ^ 2 ≤ ‖z‖ ^ 2 * ‖w‖ ^ 2 := by
  simp only [Complex.sq_norm, Complex.normSq_apply]; nlinarith [sq_nonneg (z.re * w.im - z.im * w.re)]

/-- **Exact Pinelis `p = 2` Directional Derivative Bounds.** -/
theorem pinelis_p2_directional_derivs (x v : n → ℂ) (ε s α : ℝ)
    (hpos : 0 < r2Eps x v ε s) (hα : 0 ≤ α) :
    let r := r2Eps x v ε
    let r' : ℝ → ℝ := fun t => (∑ i : n, ((x i + (t : ℂ) * v i).re * (v i).re + (x i + (t : ℂ) * v i).im * (v i).im)) / r t
    HasDerivAt r (r' s) s ∧ |r' s| ≤ lpNorm2 v ∧
    ∃ r'' : ℝ, HasDerivAt r' r'' s ∧ r s * r'' ≤ (2 - 1) * (lpNorm2 v) ^ 2 ∧
      ∃ g'' : ℝ, HasDerivAt (fun t => α * r' t * Real.sinh (α * r t)) g'' s ∧
        g'' ≤ 2 * α ^ 2 * (lpNorm2 v) ^ 2 * Real.cosh (α * r s) := by
  intro r r'
  let Φ : ℝ → ℝ := fun t => (∑ i : n, ‖x i + (t : ℂ) * v i‖ ^ 2) + ε ^ 2
  let ip : ℝ → ℝ := fun t => ∑ i : n, ((x i + (t : ℂ) * v i).re * (v i).re + (x i + (t : ℂ) * v i).im * (v i).im)
  have hΦ_pos : 0 < Φ s := by by_contra hle; push Not at hle; have : r s = 0 := Real.sqrt_eq_zero_of_nonpos hle; linarith
  have hr_ne : r s ≠ 0 := hpos.ne'
  have hr_sq : r s ^ 2 = Φ s := Real.sq_sqrt hΦ_pos.le
  have hΦ_d : HasDerivAt Φ (2 * ip s) s :=
    hasDerivAt_of_eq ((hasDerivAt_of_eq (HasDerivAt.sum (u := Finset.univ) (A := fun i (t : ℝ) => ‖x i + (t : ℂ) * v i‖ ^ 2)
      fun i _ => hasDerivAt_norm_sq_line (x i) (v i) s) (fun _ => by simp [Finset.sum_apply]) (by simp [ip, Finset.mul_sum])).add
      (hasDerivAt_const s (ε ^ 2))) (fun _ => rfl) (add_zero _)
  have hr_d : HasDerivAt r (r' s) s := hasDerivAt_of_eq (hΦ_d.sqrt hΦ_pos.ne') (fun _ => rfl)
    (by change 2 * ip s / (2 * r s) = ip s / r s; field_simp [hr_ne])
  have hip_d : HasDerivAt ip (∑ i : n, ‖v i‖ ^ 2) s :=
    hasDerivAt_of_eq (HasDerivAt.sum (u := Finset.univ)
      (A := fun i (t : ℝ) => (x i).re * (v i).re + (x i).im * (v i).im + ‖v i‖ ^ 2 * t) (A' := fun i => ‖v i‖ ^ 2)
      fun i _ => hasDerivAt_of_eq ((hasDerivAt_const s _).add ((hasDerivAt_id s).const_mul (‖v i‖ ^ 2))) (fun _ => rfl) (by ring))
      (fun t => by
        simp only [Finset.sum_apply, ip]; refine Finset.sum_congr rfl fun i _ => ?_
        simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.sq_norm, Complex.normSq_apply]; ring) rfl
  have hv_sq : (lpNorm2 v) ^ 2 = ∑ i : n, ‖v i‖ ^ 2 := Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hip_cs : (ip s) ^ 2 ≤ Φ s * (lpNorm2 v) ^ 2 := by
    have h1 : |ip s| ≤ ∑ i : n, ‖x i + (s : ℂ) * v i‖ * ‖v i‖ := (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => by
      have hsq := real_inner_sq_le_norm_sq (x i + (s : ℂ) * v i) (v i); rw [← mul_pow] at hsq
      exact abs_le_of_sq_le_sq hsq (mul_nonneg (norm_nonneg _) (norm_nonneg _)))
    have h3 : (ip s) ^ 2 ≤ (∑ i : n, ‖x i + (s : ℂ) * v i‖ ^ 2) * (∑ i : n, ‖v i‖ ^ 2) := by
      rw [← sq_abs (ip s)]; exact (sq_le_sq' (by linarith [abs_nonneg (ip s)]) h1).trans (real_sum_mul_sq_le Finset.univ _ _)
    rw [hv_sq]; nlinarith [sq_nonneg ε, Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => sq_nonneg ‖v i‖]
  have hb1 : |r' s| ≤ lpNorm2 v := abs_le_of_sq_le_sq (by simp only [r', div_pow, hr_sq]; rw [div_le_iff₀ hΦ_pos]; linarith) (Real.sqrt_nonneg _)
  have hr2_d : HasDerivAt r' (((∑ i : n, ‖v i‖ ^ 2) * r s - ip s * r' s) / (r s) ^ 2) s :=
    hasDerivAt_of_eq (hip_d.div hr_d hr_ne) (fun _ => rfl) rfl
  have hb2 : r s * (((∑ i : n, ‖v i‖ ^ 2) * r s - ip s * r' s) / (r s) ^ 2) ≤ (2 - 1) * (lpNorm2 v) ^ 2 := by
    rw [show r s * (((∑ i : n, ‖v i‖ ^ 2) * r s - ip s * r' s) / (r s) ^ 2) = (lpNorm2 v) ^ 2 - (r' s) ^ 2 by
      rw [hv_sq]; change r s * (((∑ i, ‖v i‖ ^ 2) * r s - ip s * (ip s / r s)) / (r s) ^ 2) = (∑ i, ‖v i‖ ^ 2) - (ip s / r s) ^ 2; field_simp [hr_ne]]
    linarith [sq_nonneg (r' s)]
  exact ⟨hr_d, hb1, _, hr2_d, hb2, (cosh_second_deriv_bound hpos hα (Real.sqrt_nonneg _) (by norm_num : (1 : ℝ) ≤ 2) hr_d hr2_d hb1 hb2).2⟩

/-- **Exact Pinelis `p = 4` Directional Derivative Bounds:**
Proved via two Cauchy–Schwarz inequalities (zero `rpow`!). -/
theorem pinelis_p4_directional_derivs (x v : n → ℂ) (ε s α : ℝ)
    (hpos : 0 < r4Eps x v ε s) (hα : 0 ≤ α) :
    let r := r4Eps x v ε
    let Φ' : ℝ → ℝ := fun t => 4 * ∑ i : n, ‖x i + (t : ℂ) * v i‖ ^ 2 * ((x i + (t : ℂ) * v i).re * (v i).re + (x i + (t : ℂ) * v i).im * (v i).im)
    let r' : ℝ → ℝ := fun t => Φ' t / (4 * (r t) ^ 3)
    HasDerivAt r (r' s) s ∧ |r' s| ≤ lpNorm4 v ∧
    ∃ r'' : ℝ, HasDerivAt r' r'' s ∧ r s * r'' ≤ (4 - 1) * (lpNorm4 v) ^ 2 ∧
      ∃ g'' : ℝ, HasDerivAt (fun t => α * r' t * Real.sinh (α * r t)) g'' s ∧
        g'' ≤ 4 * α ^ 2 * (lpNorm4 v) ^ 2 * Real.cosh (α * r s) := by
  intro r Φ' r'
  let u : n → ℝ → ℝ := fun i t => ‖x i + (t : ℂ) * v i‖ ^ 2
  let ip : n → ℝ → ℝ := fun i t => (x i + (t : ℂ) * v i).re * (v i).re + (x i + (t : ℂ) * v i).im * (v i).im
  let Φ : ℝ → ℝ := fun t => (∑ i : n, (u i t) ^ 2) + ε ^ 4
  have hΦ_eq : ∀ t, Φ t = (∑ i : n, ‖x i + (t : ℂ) * v i‖ ^ 4) + ε ^ 4 := fun t => by
    simp only [Φ, u]; congr 1; exact Finset.sum_congr rfl fun _ _ => by ring
  have hΦ_pos : 0 < Φ s := by
    by_contra hle; push Not at hle; linarith [show r s = 0 by simp only [r, r4Eps, ← hΦ_eq s, Real.sqrt_eq_zero_of_nonpos hle, Real.sqrt_zero]]
  have hr_ne : r s ≠ 0 := hpos.ne'
  have hr_sq : (r s) ^ 2 = Real.sqrt (Φ s) := by simp only [r, r4Eps, ← hΦ_eq s]; exact Real.sq_sqrt (Real.sqrt_nonneg _)
  have hr_pow4 : (r s) ^ 4 = Φ s := by
    calc (r s) ^ 4 = ((r s) ^ 2) ^ 2 := by ring
      _ = (Real.sqrt (Φ s)) ^ 2 := by rw [hr_sq]
      _ = Φ s := Real.sq_sqrt hΦ_pos.le
  have hu_d : ∀ i t, HasDerivAt (u i) (2 * ip i t) t := fun i t => hasDerivAt_norm_sq_line (x i) (v i) t
  have hip_d : ∀ i t, HasDerivAt (ip i) (‖v i‖ ^ 2) t := fun i t =>
    hasDerivAt_of_eq ((hasDerivAt_const t _).add ((hasDerivAt_id t).const_mul (‖v i‖ ^ 2)))
      (fun τ => by
        change (x i).re * (v i).re + (x i).im * (v i).im + ‖v i‖ ^ 2 * τ = ip i τ
        simp only [ip, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.sq_norm, Complex.normSq_apply]; ring) (by ring)
  have hΦ_d : HasDerivAt Φ (Φ' s) s :=
    hasDerivAt_of_eq ((hasDerivAt_of_eq (HasDerivAt.sum (u := Finset.univ) (A := fun i (t : ℝ) => (u i t) ^ 2)
      fun i _ => (hu_d i s).pow 2) (fun _ => by simp [Finset.sum_apply])
      (by simp only [Φ', Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_; change (2 : ℝ) * (u i s) ^ (2 - 1) * (2 * ip i s) = 4 * (u i s * ip i s); ring)).add
      (hasDerivAt_const s (ε ^ 4))) (fun _ => rfl) (add_zero _)
  have hr_d : HasDerivAt r (r' s) s :=
    hasDerivAt_of_eq ((hΦ_d.sqrt hΦ_pos.ne').sqrt (Real.sqrt_pos.mpr hΦ_pos).ne')
      (fun t => by simp only [r, r4Eps, hΦ_eq t])
      (by
        change (Φ' s / (2 * Real.sqrt (Φ s))) / (2 * Real.sqrt (Real.sqrt (Φ s))) = Φ' s / (4 * (r s) ^ 3)
        rw [show Real.sqrt (Real.sqrt (Φ s)) = r s by simp only [r, r4Eps, hΦ_eq s], ← hr_sq]; field_simp [hr_ne]; ring)
  have hv4_sq : (lpNorm4 v) ^ 4 = ∑ i : n, ‖v i‖ ^ 4 := by
    simp only [lpNorm4]
    calc (Real.sqrt (Real.sqrt (∑ i : n, ‖v i‖ ^ 4))) ^ 4 = ((Real.sqrt (Real.sqrt (∑ i : n, ‖v i‖ ^ 4))) ^ 2) ^ 2 := by ring
      _ = ∑ i : n, ‖v i‖ ^ 4 := by rw [Real.sq_sqrt (Real.sqrt_nonneg _), Real.sq_sqrt (Finset.sum_nonneg fun _ _ => by positivity)]
  have hcs2 : ∑ i : n, u i s * ‖v i‖ ^ 2 ≤ (r s) ^ 2 * (lpNorm4 v) ^ 2 := by
    have h1 := real_sum_mul_sq_le Finset.univ (fun i => u i s) (fun i => ‖v i‖ ^ 2)
    rw [show ∑ i : n, (‖v i‖ ^ 2) ^ 2 = (lpNorm4 v) ^ 4 by rw [hv4_sq]; exact Finset.sum_congr rfl fun _ _ => by ring] at h1
    have hsq : (∑ i : n, u i s * ‖v i‖ ^ 2) ^ 2 ≤ ((r s) ^ 2 * (lpNorm4 v) ^ 2) ^ 2 :=
      h1.trans ((mul_le_mul_of_nonneg_right (by linarith [show 0 ≤ ε ^ 4 by positivity] : ∑ i, (u i s) ^ 2 ≤ Φ s) (by positivity)).trans_eq (by rw [← hr_pow4]; ring))
    exact le_of_sq_le_sq hsq (mul_nonneg (sq_nonneg _) (sq_nonneg _))
  have hb1 : |r' s| ≤ lpNorm4 v := by
    have h1 : |Φ' s| ≤ 4 * ∑ i : n, u i s * (Real.sqrt (u i s) * ‖v i‖) := by
      simp only [Φ', abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
      refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)) (by norm_num)
      rw [abs_mul, abs_of_nonneg (sq_nonneg _)]; refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
      have hsq := real_inner_sq_le_norm_sq (x i + (s : ℂ) * v i) (v i); rw [← mul_pow] at hsq
      rw [Real.sqrt_sq (norm_nonneg _)]; exact abs_le_of_sq_le_sq hsq (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    have hcs1 := real_sum_mul_sq_le Finset.univ (fun i => u i s) (fun i => Real.sqrt (u i s) * ‖v i‖)
    rw [show ∑ i : n, (Real.sqrt (u i s) * ‖v i‖) ^ 2 = ∑ i : n, u i s * ‖v i‖ ^ 2 from Finset.sum_congr rfl fun _ _ => by rw [mul_pow, Real.sq_sqrt (sq_nonneg _)]] at hcs1
    have hsq : (∑ i : n, u i s * (Real.sqrt (u i s) * ‖v i‖)) ^ 2 ≤ ((r s) ^ 3 * lpNorm4 v) ^ 2 := by
      have h2 : ∑ i : n, (u i s) ^ 2 ≤ (r s) ^ 4 := by rw [hr_pow4]; linarith [show 0 ≤ ε ^ 4 by positivity]
      exact hcs1.trans ((mul_le_mul h2 hcs2 (Finset.sum_nonneg fun _ _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)) (by positivity)).trans_eq (by ring))
    have hΦ'_abs : |Φ' s| ≤ 4 * (r s) ^ 3 * lpNorm4 v := by linarith [le_of_sq_le_sq hsq (mul_nonneg (pow_nonneg hpos.le 3) (Real.sqrt_nonneg _))]
    simp only [r', abs_div, abs_of_pos (by positivity : 0 < 4 * (r s) ^ 3)]
    rw [div_le_iff₀ (by positivity : 0 < 4 * (r s) ^ 3)]; linarith
  let Φ'' : ℝ := 4 * ∑ i : n, (2 * (ip i s) ^ 2 + u i s * ‖v i‖ ^ 2)
  have hΦ'_d : HasDerivAt Φ' Φ'' s :=
    hasDerivAt_of_eq ((HasDerivAt.sum (u := Finset.univ) (A := fun i (t : ℝ) => u i t * ip i t) fun i _ => (hu_d i s).mul (hip_d i s)).const_mul 4)
      (fun _ => by simp only [Φ', u, ip, Finset.sum_apply]) (by simp only [Φ'']; congr 1; exact Finset.sum_congr rfl fun _ _ => by ring)
  have hΦ''_le : Φ'' ≤ 12 * (r s) ^ 2 * (lpNorm4 v) ^ 2 := by
    have hsum : ∑ i : n, (2 * (ip i s) ^ 2 + u i s * ‖v i‖ ^ 2) ≤ 3 * ∑ i : n, u i s * ‖v i‖ ^ 2 := by
      rw [Finset.mul_sum]; exact Finset.sum_le_sum fun i _ => by linarith [real_inner_sq_le_norm_sq (x i + (s : ℂ) * v i) (v i)]
    simp only [Φ'']; linarith
  have hden_d : HasDerivAt (fun t => 4 * (r t) ^ 3) (12 * (r s) ^ 2 * r' s) s :=
    hasDerivAt_of_eq ((hr_d.pow 3).const_mul 4) (fun _ => rfl) (by ring)
  have hr2_d : HasDerivAt r' ((Φ'' * (4 * (r s) ^ 3) - Φ' s * (12 * (r s) ^ 2 * r' s)) / (4 * (r s) ^ 3) ^ 2) s :=
    hasDerivAt_of_eq (hΦ'_d.div hden_d (by positivity)) (fun _ => rfl) rfl
  have hb2 : r s * ((Φ'' * (4 * (r s) ^ 3) - Φ' s * (12 * (r s) ^ 2 * r' s)) / (4 * (r s) ^ 3) ^ 2) ≤ (4 - 1) * (lpNorm4 v) ^ 2 := by
    have hΦ'_eq : Φ' s = 4 * (r s) ^ 3 * r' s := by change Φ' s = 4 * (r s) ^ 3 * (Φ' s / (4 * (r s) ^ 3)); field_simp [hr_ne]
    rw [show r s * ((Φ'' * (4 * (r s) ^ 3) - Φ' s * (12 * (r s) ^ 2 * r' s)) / (4 * (r s) ^ 3) ^ 2) = Φ'' / (4 * (r s) ^ 2) - 3 * (r' s) ^ 2 by
      rw [hΦ'_eq]; field_simp [hr_ne]; ring]
    have hdiv : Φ'' / (4 * (r s) ^ 2) ≤ 3 * (lpNorm4 v) ^ 2 := by rw [div_le_iff₀ (by positivity : 0 < 4 * (r s) ^ 2)]; linarith
    linarith [sq_nonneg (r' s)]
  exact ⟨hr_d, hb1, _, hr2_d, hb2, (cosh_second_deriv_bound hpos hα (Real.sqrt_nonneg _) (by norm_num : (1 : ℝ) ≤ 4) hr_d hr2_d hb1 hb2).2⟩
/-- Second-order Taylor bound on `[0, 1]`: if `g''(s) ≤ M`, then `g(1) ≤ g(0) + g'(0) + M / 2`. -/
lemma taylor_second_order_le {g g' : ℝ → ℝ} {M : ℝ}
    (hg1 : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivAt g (g' s) s)
    (hg2 : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∃ d : ℝ, HasDerivAt g' d s ∧ d ≤ M) :
    g 1 ≤ g 0 + g' 0 + M / 2 := by
  let h : ℝ → ℝ := fun s => g 0 + g' 0 * s + M / 2 * s ^ 2 - g s
  let h' : ℝ → ℝ := fun s => g' 0 + M * s - g' s
  have hh1 : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivAt h (h' s) s := fun s hs =>
    hasDerivAt_of_eq ((((hasDerivAt_const s (g 0)).add ((hasDerivAt_id s).const_mul (g' 0))).add ((hasDerivAt_pow 2 s).const_mul (M / 2))).sub (hg1 s hs))
      (fun _ => rfl) (by change 0 + g' 0 * 1 + M / 2 * (↑2 * s ^ (2 - 1)) - g' s = g' 0 + M * s - g' s; ring)
  have hh'_mono : MonotoneOn h' (Set.Icc 0 1) := monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
    (fun s hs => by rcases hg2 s hs with ⟨d, hd, _⟩; exact (((hasDerivAt_const s (g' 0)).add ((hasDerivAt_id s).const_mul M)).sub hd).continuousAt.continuousWithinAt)
    (fun s hs => by rcases hg2 s (interior_subset hs) with ⟨d, hd, _⟩; exact (((hasDerivAt_const s (g' 0)).add ((hasDerivAt_id s).const_mul M)).sub hd).differentiableAt.differentiableWithinAt)
    (fun s hs => by
      rcases hg2 s (interior_subset hs) with ⟨d, hd, hle⟩
      have hhd : HasDerivAt h' (M - d) s :=
        hasDerivAt_of_eq (((hasDerivAt_const s (g' 0)).add ((hasDerivAt_id s).const_mul M)).sub hd) (fun _ => rfl) (by ring)
      rw [hhd.deriv]; linarith)
  have hh_mono : MonotoneOn h (Set.Icc 0 1) := monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
    (fun s hs => (hh1 s hs).continuousAt.continuousWithinAt)
    (fun s hs => (hh1 s (interior_subset hs)).differentiableAt.differentiableWithinAt)
    (fun s hs => by rw [(hh1 s (interior_subset hs)).deriv]; linarith [hh'_mono ⟨le_rfl, zero_le_one⟩ (interior_subset hs) (interior_subset hs).1, show h' 0 = 0 by simp [h']])
  have h01 := hh_mono ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_le_one
  simp only [h, mul_one, one_pow, mul_zero, zero_pow two_ne_zero, add_zero, sub_self] at h01; linarith
lemma cosh_add_le_exp_mul_cosh {a b : ℝ} (hb : 0 ≤ b) : Real.cosh (a + b) ≤ Real.exp b * Real.cosh a := by
  rw [Real.cosh_eq, Real.cosh_eq, mul_div_assoc']
  have h2 : Real.exp b * (Real.exp a + Real.exp (-a)) = Real.exp (a + b) + Real.exp (b + -a) := by
    rw [mul_add, ← Real.exp_add, ← Real.exp_add, add_comm b a]
  rw [h2]; linarith [Real.exp_le_exp.mpr (by linarith : -(a + b) ≤ b + -a)]
end LpDirectionalDerivatives

/-- **Exact Pinelis Exponential Tail Optimization:**
`P ≤ 2 exp(-(1 / (4 C_p)) min(z² / V, z / D))`. -/
theorem pinelis_exp_tail_optimization {P C_p z V D : ℝ}
    (hCp : 1 / 2 ≤ C_p) (hz : 0 < z) (hV : 0 < V) (hD : 0 < D)
    (hMarkov : ∀ α : ℝ, 0 < α → α ≤ 1 / D → P ≤ 2 * Real.exp (C_p * α ^ 2 * V - α * z)) :
    P ≤ 2 * Real.exp (-(1 / (4 * C_p)) * min (z ^ 2 / V) (z / D)) := by
  have hCp_pos : 0 < C_p := by linarith
  let α : ℝ := min (z / (2 * C_p * V)) (1 / D)
  refine (hMarkov α (lt_min (div_pos hz (by positivity)) (div_pos one_pos hD)) (min_le_right _ _)).trans
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) zero_le_two)
  by_cases hcase : z / (2 * C_p * V) ≤ 1 / D
  · rw [show α = z / (2 * C_p * V) from min_eq_left hcase,
      show C_p * (z / (2 * C_p * V)) ^ 2 * V - z / (2 * C_p * V) * z = -(1 / (4 * C_p)) * (z ^ 2 / V) by field_simp [hCp_pos.ne', hV.ne']; ring]
    nlinarith [min_le_left (z ^ 2 / V) (z / D), show 0 ≤ 1 / (4 * C_p) by positivity]
  · push Not at hcase
    rw [show α = 1 / D from min_eq_right hcase.le]
    have hcross : C_p * (1 / D) * V < z / 2 := by
      have h1 := (lt_div_iff₀ (by positivity : 0 < 2 * C_p * V)).mp hcase; linarith
    have h1 : C_p * (1 / D) ^ 2 * V - (1 / D) * z ≤ -(1 / 2) * (z / D) := by
      have hmul : C_p * (1 / D) ^ 2 * V = (1 / D) * (C_p * (1 / D) * V) := by ring
      have hring : (1 / D) * (z / 2) - (1 / D) * z = -(1 / 2) * (z / D) := by ring
      have := mul_le_mul_of_nonneg_left hcross.le (div_nonneg zero_le_one hD.le); linarith
    have hc_le : 1 / (4 * C_p) ≤ 1 / 2 := by rw [div_le_div_iff₀ (by positivity) two_pos]; linarith
    nlinarith [min_le_right (z ^ 2 / V) (z / D), div_nonneg hz.le hD.le, show 0 ≤ 1 / (4 * C_p) by positivity]
end HeatUpdateAndPinelis
end
end AndersonTools.Traces
