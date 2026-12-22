import Anderson3D.Defs
import AndersonTools.Freedman
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.CStarAlgebra.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Unital
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Isometric
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Instances
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Continuity
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Restrict
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Unique
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Complex.Spectrum
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Measure.Stieltjes
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.ContinuousMap.StoneWeierstrass

/-!
# 3D Anderson–Bernoulli Operator, Spectral Measure, Combes–Thomas & Almost-Sure Full Spectrum

Formalization of the infinite-volume operator, exact
continuous functional calculus and Borel probability spectral measure (constructed via Stieltjes CDF
without Riesz–Markov), periodic torus Combes–Thomas resolvent comparison, Poisson–vague liminf
domination wired to `AndersonTools.Freedman`, and almost-sure full spectrum on
`(-6 + σ, 6 + σ)`.
-/

namespace Anderson3D.Operator

open MeasureTheory Filter Topology Set Polynomial
open scoped ENNReal NNReal ComplexConjugate InnerProductSpace

noncomputable section

/-- Shorthand for bounded linear operators on `Hilb3D = ℓ²(ℤ³)`. -/
abbrev Op3D := Hilb3D →L[ℂ] Hilb3D

/-!
### Convenience Star/Ring Rewrite Helpers for `Op3D`
-/

private lemma op3D_star_add (A B : Op3D) : star (A + B) = star A + star B := star_add A B
private lemma op3D_star_sub (A B : Op3D) : star (A - B) = star A - star B := star_sub A B
private lemma op3D_star_neg (A : Op3D) : star (-A) = -star A := star_neg A
private lemma op3D_star_smul (c : ℂ) (A : Op3D) : star (c • A) = star c • star A := star_smul c A
private lemma op3D_star_one : star (1 : Op3D) = 1 := star_one Op3D
private lemma op3D_star_zero : star (0 : Op3D) = 0 := star_zero Op3D
private lemma op3D_star_pow (A : Op3D) (n : ℕ) : star (A ^ n) = star A ^ n := star_pow A n
private lemma op3D_star_sum {ι : Type*} (s : Finset ι) (f : ι → Op3D) :
    star (∑ i ∈ s, f i) = ∑ i ∈ s, star (f i) := star_sum s f
private lemma op3D_mul_neg (A B : Op3D) : A * -B = -(A * B) := mul_neg A B
private lemma op3D_neg_mul (A B : Op3D) : -A * B = -(A * B) := neg_mul A B

private lemma hilb3D_real_smul (r : ℝ) (ψ : Hilb3D) : r • ψ = (r : ℂ) • ψ := by
  ext x
  change r • (ψ x) = (r : ℂ) * (ψ x)
  rw [Complex.real_smul]

private lemma inner_self_eq_ofReal_norm_sq (ψ : Hilb3D) :
    ⟪ψ, ψ⟫_ℂ = ((‖ψ‖ ^ 2 : ℝ) : ℂ) := by
  rw [inner_self_eq_norm_sq_to_K]
  push_cast
  rfl

instance instStarModuleRealOp3D : StarModule ℝ Op3D where
  star_smul r T := by
    have h1 : r • T = (r : ℂ) • T := by
      ext ψ x
      change r • (T ψ x) = (r : ℂ) * (T ψ x)
      rw [Complex.real_smul]
    have h2 : r • star T = (r : ℂ) • star T := by
      ext ψ x
      change r • ((star T) ψ x) = (r : ℂ) * ((star T) ψ x)
      rw [Complex.real_smul]
    rw [star_trivial r, h1, h2, op3D_star_smul, Complex.star_def, Complex.conj_ofReal]

instance instContinuousStarOp3D : ContinuousStar Op3D where
  continuous_star := ContinuousLinearMap.adjoint.continuous

/-!
## Section 1: Exact Bounded Self-Adjoint Operator on `ℓ²(ℤ³)` (`Hilb3D`)
-/

/-- Helper: `Memℓp` is invariant under lattice translation `x ↦ x - v`. -/
private lemma memℓp_translate (v : Site3D) (ψ : Hilb3D) :
    Memℓp (fun x : Site3D => ψ (x - v)) 2 := by
  rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
  have hψ : Summable (fun x : Site3D => ‖ψ x‖ ^ (2 : ℝ≥0∞).toReal) :=
    (lp.memℓp ψ).summable (by norm_num)
  exact (Equiv.subRight v).summable_iff.mpr hψ

/-- Isometric lattice translation `(shift3D v ψ) x = ψ (x - v)` on `ℓ²(ℤ³)`. -/
def shift3D (v : Site3D) : Hilb3D ≃ₗᵢ[ℂ] Hilb3D where
  toFun ψ := ⟨fun x => ψ (x - v), memℓp_translate v ψ⟩
  invFun ψ := ⟨fun x => ψ (x - (-v)), memℓp_translate (-v) ψ⟩
  left_inv ψ := by
    ext x
    simp [sub_eq_add_neg, add_assoc]
  right_inv ψ := by
    ext x
    simp [sub_eq_add_neg, add_assoc]
  map_add' ψ φ := by
    ext x
    rfl
  map_smul' c ψ := by
    ext x
    rfl
  norm_map' ψ := by
    have h2 : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
    have hsq : ‖(⟨fun x => ψ (x - v), memℓp_translate v ψ⟩ : Hilb3D)‖ ^ (2 : ℝ≥0∞).toReal =
        ‖ψ‖ ^ (2 : ℝ≥0∞).toReal := by
      rw [lp.norm_rpow_eq_tsum h2, lp.norm_rpow_eq_tsum h2]
      exact (Equiv.subRight v).tsum_eq (fun y => ‖ψ y‖ ^ (2 : ℝ≥0∞).toReal)
    exact Real.rpow_left_injOn h2.ne' (norm_nonneg _) (norm_nonneg _) hsq

@[simp]
lemma shift3D_apply (v : Site3D) (ψ : Hilb3D) (x : Site3D) :
    (shift3D v ψ) x = ψ (x - v) := rfl

lemma shift3D_symm (v : Site3D) : (shift3D v).symm = shift3D (-v) := by
  ext ψ x
  rfl

/-- Bounded linear operator corresponding to `shift3D v`. -/
def shift3DCLM (v : Site3D) : Op3D :=
  (shift3D v).toLinearIsometry.toContinuousLinearMap

@[simp]
lemma shift3DCLM_apply (v : Site3D) (ψ : Hilb3D) :
    shift3DCLM v ψ = shift3D v ψ := rfl

lemma shift3D_siteBasis (v x : Site3D) :
    shift3D v (siteBasis x) = siteBasis (x + v) := by
  ext y
  simp only [shift3D_apply, siteBasis_apply]
  congr 1
  exact propext (sub_eq_iff_eq_add (a := y) (b := v) (c := x))

/-- Inner-product adjoint relation `⟪shift3D v φ, ψ⟫ = ⟪φ, shift3D (-v) ψ⟫`. -/
lemma inner_shift3D_left (v : Site3D) (φ ψ : Hilb3D) :
    ⟪shift3D v φ, ψ⟫_ℂ = ⟪φ, shift3D (-v) ψ⟫_ℂ := by
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  change ∑' x : Site3D, ⟪φ (x - v), ψ x⟫_ℂ = ∑' y : Site3D, ⟪φ y, ψ (y - (-v))⟫_ℂ
  rw [← (Equiv.subRight v).tsum_eq (fun y : Site3D => ⟪φ y, ψ (y - (-v))⟫_ℂ)]
  congr 1
  ext x
  simp [Equiv.subRight_apply, sub_neg_eq_add]

/-- The adjoint (`star`) of `shift3DCLM v` is `shift3DCLM (-v)`. -/
lemma star_shift3DCLM (v : Site3D) :
    star (shift3DCLM v) = shift3DCLM (-v) := by
  rw [ContinuousLinearMap.star_eq_adjoint]
  symm
  refine (ContinuousLinearMap.eq_adjoint_iff (shift3DCLM (-v)) (shift3DCLM v)).mpr fun φ ψ => ?_
  simpa only [shift3DCLM_apply, neg_neg] using inner_shift3D_left (-v) φ ψ

/-- Opposite-step involution on `Fin 6` swapping `0↔1`, `2↔3`, `4↔5`. -/
def oppStep : Fin 6 ≃ Fin 6 where
  toFun
    | 0 => 1
    | 1 => 0
    | 2 => 3
    | 3 => 2
    | 4 => 5
    | 5 => 4
  invFun
    | 0 => 1
    | 1 => 0
    | 2 => 3
    | 3 => 2
    | 4 => 5
    | 5 => 4
  left_inv k := by fin_cases k <;> rfl
  right_inv k := by fin_cases k <;> rfl

lemma unitStep3D_oppStep (k : Fin 6) : unitStep3D (oppStep k) = -unitStep3D k := by
  fin_cases k <;> ext i <;> fin_cases i <;> rfl

/-- Nearest-neighbor adjacency operator on `ℓ²(ℤ³)`. -/
def adj3D : Op3D :=
  ∑ k : Fin 6, shift3DCLM (unitStep3D k)

lemma adj3D_apply (ψ : Hilb3D) (x : Site3D) :
    (adj3D ψ) x = ∑ k : Fin 6, ψ (x - unitStep3D k) := by
  have heval : ∀ (A : Op3D), (A ψ) x = ⟪siteBasis x, A ψ⟫_ℂ := fun A =>
    (inner_siteBasis_eq x (A ψ)).symm
  rw [heval adj3D, adj3D, FunLike.coe_sum, Finset.sum_apply, inner_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [inner_siteBasis_eq]
  rfl

lemma isSelfAdjoint_adj3D : IsSelfAdjoint adj3D := by
  rw [IsSelfAdjoint, adj3D, op3D_star_sum]
  have h1 : ∑ k : Fin 6, star (shift3DCLM (unitStep3D k)) =
      ∑ k : Fin 6, shift3DCLM (unitStep3D (oppStep k)) := by
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [star_shift3DCLM, unitStep3D_oppStep]
  rw [h1]
  exact Fintype.sum_equiv oppStep _ _ (fun _ => rfl)

lemma norm_adj3D_le : ‖adj3D‖ ≤ 6 := by
  rw [adj3D]
  calc ‖∑ k : Fin 6, shift3DCLM (unitStep3D k)‖
      ≤ ∑ k : Fin 6, ‖shift3DCLM (unitStep3D k)‖ := norm_sum_le _ _
    _ ≤ ∑ _k : Fin 6, (1 : ℝ) := by
        refine Finset.sum_le_sum fun k _ => ?_
        exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun ψ => by
          simp [shift3DCLM]
    _ = 6 := by norm_num

/-- Helper: bounded diagonal multiplication preserves `Memℓp _ 2`. -/
private lemma memℓp_diag (d : Site3D → ℂ) (M : ℝ) (hd : ∀ x, ‖d x‖ ≤ M) (ψ : Hilb3D) :
    Memℓp (fun x : Site3D => d x * ψ x) 2 := by
  rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
  have hψ : Summable (fun x : Site3D => ‖ψ x‖ ^ (2 : ℝ≥0∞).toReal) :=
    (lp.memℓp ψ).summable (by norm_num)
  have hM : 0 ≤ M := le_trans (norm_nonneg _) (hd 0)
  refine Summable.of_nonneg_of_le (fun x => by positivity) (fun x => ?_)
    (hψ.mul_left (M ^ (2 : ℝ≥0∞).toReal))
  rw [norm_mul, Real.mul_rpow (norm_nonneg _) (norm_nonneg _)]
  exact mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow (norm_nonneg _) (hd x) (by norm_num)) (by positivity)

/-- Bounded diagonal multiplication operator `ψ ↦ (x ↦ d x * ψ x)` on `ℓ²(ℤ³)`. -/
def diagOp3D (d : Site3D → ℂ) (M : ℝ) (hM : 0 ≤ M) (hd : ∀ x, ‖d x‖ ≤ M) : Op3D :=
  LinearMap.mkContinuous
    { toFun := fun ψ => ⟨fun x => d x * ψ x, memℓp_diag d M hd ψ⟩
      map_add' := fun ψ φ => by
        ext x
        change d x * (ψ x + φ x) = d x * ψ x + d x * φ x
        exact mul_add _ _ _
      map_smul' := fun c ψ => by
        ext x
        change d x * (c * ψ x) = c * (d x * ψ x)
        exact mul_left_comm _ _ _ }
    M
    (fun ψ => by
      have h2 : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
      have hsq : ‖(⟨fun x => d x * ψ x, memℓp_diag d M hd ψ⟩ : Hilb3D)‖ ^ (2 : ℝ≥0∞).toReal ≤
          (M * ‖ψ‖) ^ (2 : ℝ≥0∞).toReal := by
        rw [lp.norm_rpow_eq_tsum h2, Real.mul_rpow hM (norm_nonneg _),
          lp.norm_rpow_eq_tsum h2, ← tsum_mul_left]
        have hψ : Summable (fun x : Site3D => ‖ψ x‖ ^ (2 : ℝ≥0∞).toReal) :=
          (lp.memℓp ψ).summable (by norm_num)
        refine Summable.tsum_le_tsum (fun x => ?_)
          ((memℓp_diag d M hd ψ).summable h2) (hψ.mul_left _)
        simp only [norm_mul, Real.mul_rpow (norm_nonneg _) (norm_nonneg _)]
        exact mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow (norm_nonneg _) (hd x) (by norm_num)) (by positivity)
      exact (Real.rpow_le_rpow_iff (norm_nonneg _) (mul_nonneg hM (norm_nonneg _)) h2).mp hsq)

@[simp]
lemma diagOp3D_apply (d : Site3D → ℂ) (M : ℝ) (hM : 0 ≤ M) (hd : ∀ x, ‖d x‖ ≤ M)
    (ψ : Hilb3D) (x : Site3D) :
    (diagOp3D d M hM hd ψ) x = d x * ψ x := rfl

lemma norm_diagOp3D_le (d : Site3D → ℂ) (M : ℝ) (hM : 0 ≤ M) (hd : ∀ x, ‖d x‖ ≤ M) :
    ‖diagOp3D d M hM hd‖ ≤ M :=
  LinearMap.mkContinuous_norm_le _ hM _

lemma star_diagOp3D (d : Site3D → ℂ) (M : ℝ) (hM : 0 ≤ M) (hd : ∀ x, ‖d x‖ ≤ M) :
    star (diagOp3D d M hM hd) =
      diagOp3D (fun x => star (d x)) M hM (fun x => by simpa using hd x) := by
  rw [ContinuousLinearMap.star_eq_adjoint]
  symm
  refine (ContinuousLinearMap.eq_adjoint_iff
    (diagOp3D (fun x => star (d x)) M hM (fun x => by simpa using hd x))
    (diagOp3D d M hM hd)).mpr fun φ ψ => ?_
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  refine tsum_congr fun x => ?_
  simp only [diagOp3D_apply, RCLike.inner_apply, map_mul, starRingEnd_apply, star_star]
  ring

lemma isSelfAdjoint_diagOp3D_real (d : Site3D → ℝ) (M : ℝ) (hM : 0 ≤ M)
    (hd : ∀ x, |d x| ≤ M) :
    IsSelfAdjoint (diagOp3D (fun x => (d x : ℂ)) M hM (fun x => by simpa using hd x)) := by
  rw [IsSelfAdjoint, star_diagOp3D]
  ext ψ x
  simp

lemma diagOp3D_mul (d₁ d₂ : Site3D → ℂ) (M₁ M₂ : ℝ) (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂)
    (hd₁ : ∀ x, ‖d₁ x‖ ≤ M₁) (hd₂ : ∀ x, ‖d₂ x‖ ≤ M₂) :
    diagOp3D d₁ M₁ hM₁ hd₁ * diagOp3D d₂ M₂ hM₂ hd₂ =
      diagOp3D (fun x => d₁ x * d₂ x) (M₁ * M₂) (mul_nonneg hM₁ hM₂)
        (fun x => by rw [norm_mul]; exact mul_le_mul (hd₁ x) (hd₂ x) (norm_nonneg _) hM₁) := by
  ext ψ x
  change d₁ x * (d₂ x * ψ x) = (d₁ x * d₂ x) * ψ x
  exact (mul_assoc _ _ _).symm

/-- Diagonal Bernoulli random potential `(pot3D ω ψ) x = signVal (ω x) * ψ x`. -/
def pot3D (ω : Config3D) : Op3D :=
  diagOp3D (fun x => (signVal (ω x) : ℂ)) 1 zero_le_one (fun x => by
    unfold signVal
    cases ω x <;> simp)

@[simp]
lemma pot3D_apply (ω : Config3D) (ψ : Hilb3D) (x : Site3D) :
    (pot3D ω ψ) x = (signVal (ω x) : ℂ) * ψ x := rfl

lemma isSelfAdjoint_pot3D (ω : Config3D) : IsSelfAdjoint (pot3D ω) := by
  have h : ∀ x, |signVal (ω x)| ≤ 1 := fun x => by unfold signVal; cases ω x <;> simp
  exact isSelfAdjoint_diagOp3D_real (fun x => signVal (ω x)) 1 zero_le_one h

lemma norm_pot3D_le (ω : Config3D) : ‖pot3D ω‖ ≤ 1 :=
  norm_diagOp3D_le _ 1 zero_le_one _

/-- The 3D Anderson–Bernoulli Hamiltonian `H_ω = -Adj + σ diag(ω)` on `ℓ²(ℤ³)`. -/
def ham3D (σ : ℝ) (ω : Config3D) : Op3D :=
  -adj3D + (σ : ℂ) • pot3D ω

lemma ham3D_apply (σ : ℝ) (ω : Config3D) (ψ : Hilb3D) (x : Site3D) :
    (ham3D σ ω ψ) x = -(∑ k : Fin 6, ψ (x - unitStep3D k)) +
      (σ : ℂ) * (signVal (ω x) : ℂ) * ψ x := by
  have h : ham3D σ ω ψ = -(adj3D ψ) + (σ : ℂ) • (pot3D ω ψ) := rfl
  rw [h]
  change -((adj3D ψ) x) + (σ : ℂ) * ((pot3D ω ψ) x) = _
  rw [adj3D_apply, pot3D_apply, mul_assoc]

lemma isSelfAdjoint_ham3D (σ : ℝ) (ω : Config3D) : IsSelfAdjoint (ham3D σ ω) := by
  rw [IsSelfAdjoint, ham3D, op3D_star_add, op3D_star_neg, op3D_star_smul,
    isSelfAdjoint_adj3D.star_eq, (isSelfAdjoint_pot3D ω).star_eq]
  simp

lemma norm_ham3D_le (σ : ℝ) (ω : Config3D) : ‖ham3D σ ω‖ ≤ 6 + |σ| := by
  rw [ham3D]
  calc ‖-adj3D + (σ : ℂ) • pot3D ω‖
      ≤ ‖-adj3D‖ + ‖(σ : ℂ) • pot3D ω‖ := norm_add_le _ _
    _ = ‖adj3D‖ + |σ| * ‖pot3D ω‖ := by rw [norm_neg, norm_smul, Complex.norm_real, Real.norm_eq_abs]
    _ ≤ 6 + |σ| * 1 := add_le_add norm_adj3D_le (mul_le_mul_of_nonneg_left (norm_pot3D_le ω) (abs_nonneg _))
    _ = 6 + |σ| := by rw [mul_one]

/-!
## Section 2A: Isometric Continuous Functional Calculus for Self-Adjoint Operators on `Hilb3D`
-/

instance nontrivial_hilb3D : Nontrivial Hilb3D := by
  refine ⟨⟨siteBasis 0, 0, ?_⟩⟩
  intro h
  have h1 : ‖siteBasis (0 : Site3D)‖ = 1 := norm_siteBasis 0
  rw [h, norm_zero] at h1
  norm_num at h1

instance nontrivial_op3D : Nontrivial Op3D := by
  refine ⟨⟨1, 0, ?_⟩⟩
  intro h
  have h1 : (1 : Op3D) (siteBasis 0) = (0 : Op3D) (siteBasis 0) :=
    congrArg (fun T => T (siteBasis 0)) h
  change siteBasis (0 : Site3D) = 0 at h1
  have h2 : ‖siteBasis (0 : Site3D)‖ = 1 := norm_siteBasis 0
  rw [h1, norm_zero] at h2
  norm_num at h2

instance instCompactSpaceSpectrumRealOp3D (T : Op3D) : CompactSpace (spectrum ℝ T) :=
  isCompact_iff_compactSpace.mp (spectrum.isCompact T)

/-- For a self-adjoint operator `T` on `Hilb3D`, `⟪ψ, T ψ⟫` is purely real. -/
lemma inner_self_im_eq_zero_of_isSelfAdjoint {T : Op3D} (hT : IsSelfAdjoint T) (ψ : Hilb3D) :
    (⟪ψ, T ψ⟫_ℂ).im = 0 := by
  have hconj : star ⟪ψ, T ψ⟫_ℂ = ⟪ψ, T ψ⟫_ℂ := by
    calc star ⟪ψ, T ψ⟫_ℂ = ⟪T ψ, ψ⟫_ℂ := inner_conj_symm (T ψ) ψ
      _ = ⟪ψ, (star T) ψ⟫_ℂ := by
          rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
      _ = ⟪ψ, T ψ⟫_ℂ := by rw [hT.star_eq]
  exact Complex.conj_eq_iff_im.mp hconj

/-- Bounded-below operator with bounded-below adjoint is invertible with explicit inverse norm bound. -/
private lemma exists_inv_of_bounded_below {B : Op3D} {c : ℝ} (hc : 0 < c)
    (hB : ∀ ψ : Hilb3D, c * ‖ψ‖ ≤ ‖B ψ‖)
    (hBs : ∀ ψ : Hilb3D, c * ‖ψ‖ ≤ ‖(star B) ψ‖) :
    ∃ R : Op3D, B * R = 1 ∧ R * B = 1 ∧ ‖R‖ ≤ c⁻¹ := by
  have hinj : Function.Injective B := fun ψ φ hEq => by
    have h0 : c * ‖ψ - φ‖ ≤ 0 := by simpa [map_sub, hEq] using hB (ψ - φ)
    exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm (nonpos_of_mul_nonpos_right h0 hc) (norm_nonneg _)))
  have hclosed : IsClosed (LinearMap.range B.toLinearMap : Set Hilb3D) := by
    rw [← isSeqClosed_iff_isClosed]; intro u y hu hy
    choose v hv using hu
    have hv' : ∀ n, B (v n) = u n := hv
    have hvcauchy : CauchySeq v := Metric.cauchySeq_iff.mpr fun ε hε => by
      obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hy.cauchySeq (c * ε) (mul_pos hc hε)
      refine ⟨N, fun m hm n hn => ?_⟩
      rw [dist_eq_norm]
      have hstep : c * ‖v m - v n‖ < c * ε :=
        (hB (v m - v n)).trans_lt (by rw [map_sub, hv' m, hv' n, ← dist_eq_norm]; exact hN m hm n hn)
      exact lt_of_mul_lt_mul_left hstep hc.le
    obtain ⟨v₀, hv₀⟩ := cauchySeq_tendsto_of_complete hvcauchy
    have hBv : Tendsto (fun n => B (v n)) atTop (𝓝 (B v₀)) := B.continuous.continuousAt.tendsto.comp hv₀
    rw [show (fun n => B (v n)) = u from funext hv'] at hBv
    exact ⟨v₀, tendsto_nhds_unique hBv hy⟩
  have hsurj : Function.Surjective B := by
    let K : Submodule ℂ Hilb3D := LinearMap.range B.toLinearMap
    have : CompleteSpace K := hclosed.completeSpace_coe
    have hKorth : Kᗮ = ⊥ := by
      rw [Submodule.eq_bot_iff]; intro w hw
      have hsw : (star B) w = 0 := inner_self_eq_zero.mp <| by
        have hstep : ⟪(star B) w, (star B) w⟫_ℂ = ⟪B ((star B) w), w⟫_ℂ := by
          rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
        exact hstep.trans ((Submodule.mem_orthogonal K w).mp hw _ ⟨(star B) w, rfl⟩)
      have hle : c * ‖w‖ ≤ 0 := by simpa [hsw] using hBs w
      exact norm_eq_zero.mp (le_antisymm (nonpos_of_mul_nonpos_right hle hc) (norm_nonneg _))
    have hKtop : K = ⊤ := by rw [← K.orthogonal_orthogonal, hKorth, Submodule.bot_orthogonal_eq_top]
    intro y; exact (hKtop ▸ Submodule.mem_top : y ∈ K)
  let e : Hilb3D ≃ₗ[ℂ] Hilb3D := LinearEquiv.ofBijective B.toLinearMap ⟨hinj, hsurj⟩
  let R : Op3D := LinearMap.mkContinuous e.symm.toLinearMap c⁻¹ fun y => by
    have h1 : c * ‖e.symm y‖ ≤ ‖y‖ :=
      (hB (e.symm y)).trans_eq (congrArg norm (e.apply_symm_apply y))
    calc ‖e.symm y‖ = c⁻¹ * (c * ‖e.symm y‖) := by field_simp [hc.ne']
      _ ≤ c⁻¹ * ‖y‖ := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hc.le)
  exact ⟨R, ContinuousLinearMap.ext fun y => e.apply_symm_apply y,
    ContinuousLinearMap.ext fun ψ => e.symm_apply_apply ψ,
    LinearMap.mkContinuous_norm_le _ (inv_nonneg.mpr hc.le) _⟩

/-- For self-adjoint `T` and non-real `z : ℂ`, `T - z • 1` is invertible with inverse norm `≤ |z.im|⁻¹`. -/
lemma exists_inv_sub_smul_of_im_ne_zero {T : Op3D} (hT : IsSelfAdjoint T) {z : ℂ} (hz : z.im ≠ 0) :
    ∃ R : Op3D, (T - z • 1) * R = 1 ∧ R * (T - z • 1) = 1 ∧ ‖R‖ ≤ |z.im|⁻¹ := by
  have hlower : ∀ (w : ℂ), w.im ≠ 0 → ∀ ψ : Hilb3D, |w.im| * ‖ψ‖ ≤ ‖(T - w • 1) ψ‖ := by
    intro w hw ψ
    by_cases hψ : ψ = 0
    · simp [hψ]
    have him : (⟪ψ, (T - w • 1) ψ⟫_ℂ).im = -w.im * ‖ψ‖ ^ 2 := by
      have hBψ : (T - w • 1) ψ = T ψ - w • ψ := rfl
      rw [hBψ, inner_sub_right, inner_smul_right, Complex.sub_im,
        inner_self_im_eq_zero_of_isSelfAdjoint hT ψ, inner_self_eq_ofReal_norm_sq,
        Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
      ring
    have hcs : |w.im| * ‖ψ‖ ^ 2 ≤ ‖ψ‖ * ‖(T - w • 1) ψ‖ := by
      calc |w.im| * ‖ψ‖ ^ 2 = |-w.im * ‖ψ‖ ^ 2| := by
            rw [abs_mul, abs_neg, abs_of_nonneg (sq_nonneg ‖ψ‖)]
        _ = |(⟪ψ, (T - w • 1) ψ⟫_ℂ).im| := by rw [him]
        _ ≤ ‖⟪ψ, (T - w • 1) ψ⟫_ℂ‖ := Complex.abs_im_le_norm _
        _ ≤ ‖ψ‖ * ‖(T - w • 1) ψ‖ := norm_inner_le_norm _ _
    have hψpos : 0 < ‖ψ‖ := norm_pos_iff.mpr hψ
    nlinarith
  have hstar : star (T - z • 1) = T - star z • 1 := by
    rw [op3D_star_sub, op3D_star_smul, op3D_star_one, hT.star_eq]
  refine exists_inv_of_bounded_below (abs_pos.mpr hz) (hlower z hz) (fun ψ => ?_)
  rw [hstar]
  have hzim : (star z).im ≠ 0 := by simp [hz]
  simpa using hlower (star z) hzim ψ

/-- Every element of the complex spectrum of a self-adjoint operator on `Hilb3D` is real. -/
lemma spectrum_complex_im_eq_zero {T : Op3D} (hT : IsSelfAdjoint T) {z : ℂ} (hz : z ∈ spectrum ℂ T) :
    z.im = 0 := by
  by_contra him
  obtain ⟨R, hR1, hR2, _⟩ := exists_inv_sub_smul_of_im_ne_zero hT him
  have hu : IsUnit (algebraMap ℂ Op3D z - T) := by
    refine ⟨⟨algebraMap ℂ Op3D z - T, -R, ?_, ?_⟩, rfl⟩
    · have halg : algebraMap ℂ Op3D z = z • (1 : Op3D) := Algebra.algebraMap_eq_smul_one z
      rw [halg, op3D_mul_neg, ← op3D_neg_mul, neg_sub, hR1]
    · have halg : algebraMap ℂ Op3D z = z • (1 : Op3D) := Algebra.algebraMap_eq_smul_one z
      rw [halg, op3D_neg_mul, ← op3D_mul_neg, neg_sub, hR2]
  exact hz hu

/-- A real scalar belongs to `spectrum ℝ T` iff its complex cast belongs to `spectrum ℂ T`. -/
lemma mem_spectrum_real_iff_complex (T : Op3D) (r : ℝ) :
    r ∈ spectrum ℝ T ↔ (r : ℂ) ∈ spectrum ℂ T := by
  rfl

/-- Elementary Hilbert-space spectral radius theorem for self-adjoint operators:
`‖S‖` or `-‖S‖` belongs to `spectrum ℝ S`. -/
lemma exists_norm_eq_mem_spectrum_real {S : Op3D} (hS : IsSelfAdjoint S) :
    ∃ lam ∈ spectrum ℝ S, |lam| = ‖S‖ := by
  by_cases h0 : ‖S‖ = 0
  · refine ⟨0, ?_, by simp [h0]⟩
    rw [norm_eq_zero.mp h0, spectrum.mem_iff, map_zero, sub_zero]; exact not_isUnit_zero
  have hSpos : 0 < ‖S‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
  by_contra hnone; push Not at hnone
  have hu_pos : IsUnit ((‖S‖ : ℝ) • (1 : Op3D) - S) := by
    by_contra hnot
    exact hnone ‖S‖ (by rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one]; exact hnot) (abs_of_pos hSpos)
  have hu_neg : IsUnit ((-‖S‖ : ℝ) • (1 : Op3D) - S) := by
    by_contra hnot
    exact hnone (-‖S‖) (by rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one]; exact hnot)
      (by rw [abs_neg, abs_of_pos hSpos])
  have hprod : ((‖S‖ : ℝ) • (1 : Op3D) - S) * ((-‖S‖ : ℝ) • (1 : Op3D) - S) =
      S * S - (‖S‖ ^ 2 : ℝ) • (1 : Op3D) := by
    refine ContinuousLinearMap.ext fun ψ => ?_
    change ‖S‖ • ((-‖S‖) • ψ - S ψ) - S ((-‖S‖) • ψ - S ψ) = S (S ψ) - (‖S‖ ^ 2) • ψ
    rw [hilb3D_real_smul (-‖S‖) ψ, map_sub, map_smul, ← hilb3D_real_smul (-‖S‖) (S ψ),
      ← hilb3D_real_smul (-‖S‖) ψ, smul_sub, smul_smul, show ‖S‖ * -‖S‖ = -(‖S‖ ^ 2) by ring,
      neg_smul, neg_smul]; abel
  obtain ⟨u, hu⟩ : IsUnit (S * S - (‖S‖ ^ 2 : ℝ) • (1 : Op3D)) := hprod ▸ hu_pos.mul hu_neg
  let B : Op3D := (u⁻¹ : Op3Dˣ)
  have hBmul : B * (S * S - (‖S‖ ^ 2 : ℝ) • (1 : Op3D)) = 1 := by rw [← hu]; exact u.inv_mul
  let M : ℝ := ‖B‖ + 1
  let ε : ℝ := min (‖S‖ / 2) (1 / (4 * M ^ 2 * ‖S‖ ^ 3 + 1))
  have hεpos : 0 < ε := lt_min (by positivity) (by positivity)
  have hexv : ∃ v : Hilb3D, ‖v‖ = 1 ∧ ‖S‖ - ε < ‖S v‖ := by
    by_contra hall; push Not at hall
    have hbound : ‖S‖ ≤ ‖S‖ - ε :=
      ContinuousLinearMap.opNorm_le_bound S (by linarith [min_le_left (‖S‖ / 2) (1 / (4 * M ^ 2 * ‖S‖ ^ 3 + 1))]) fun ψ => by
        by_cases hψ : ψ = 0
        · simp [hψ]
        have hψpos : 0 < ‖ψ‖ := norm_pos_iff.mpr hψ
        have hv1 : ‖((‖ψ‖⁻¹ : ℝ) : ℂ) • ψ‖ = 1 := by
          rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hψpos),
            inv_mul_cancel₀ hψpos.ne']
        have hvle := hall _ hv1
        rw [map_smul, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hψpos)] at hvle
        have hmul := mul_le_mul_of_nonneg_right hvle hψpos.le
        rwa [inv_mul_eq_div, div_mul_cancel₀ _ hψpos.ne'] at hmul
    linarith
  obtain ⟨v, hv1, hvS⟩ := hexv
  have hSv_le : ‖S v‖ ≤ ‖S‖ := by simpa [hv1] using S.le_opNorm v
  have hre_inner : (⟪S (S v), v⟫_ℂ).re = ‖S v‖ ^ 2 := by
    have h1 : ⟪S (S v), v⟫_ℂ = ⟪S v, S v⟫_ℂ := by
      calc ⟪S (S v), v⟫_ℂ = ⟪S v, (star S) v⟫_ℂ := by
            rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
        _ = ⟪S v, S v⟫_ℂ := by rw [hS.star_eq]
    rw [h1, inner_self_eq_ofReal_norm_sq, Complex.ofReal_re]
  have hres_sq : ‖(S * S - (‖S‖ ^ 2 : ℝ) • (1 : Op3D)) v‖ ^ 2 ≤ ‖S‖ ^ 2 * (‖S‖ ^ 2 - ‖S v‖ ^ 2) := by
    change ‖S (S v) - (‖S‖ ^ 2 : ℝ) • v‖ ^ 2 ≤ _
    have hexpand := @norm_sub_sq ℂ Hilb3D _ _ _ (S (S v)) ((‖S‖ ^ 2 : ℝ) • v)
    simp only [RCLike.re_to_complex] at hexpand
    rw [hexpand, norm_smul, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg ‖S‖), hv1, mul_one,
      hilb3D_real_smul, inner_smul_right, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, hre_inner]
    have hsq1 : ‖S (S v)‖ ^ 2 ≤ (‖S‖ * ‖S v‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (S.le_opNorm (S v)) 2
    nlinarith
  have hres_bound : ‖(S * S - (‖S‖ ^ 2 : ℝ) • (1 : Op3D)) v‖ ^ 2 ≤ 2 * ‖S‖ ^ 3 * ε := by
    have hdiff : ‖S‖ ^ 2 - ‖S v‖ ^ 2 ≤ 2 * ‖S‖ * ε := by nlinarith [norm_nonneg (S v)]
    nlinarith [sq_nonneg ‖S‖]
  have h1_le : (1 : ℝ) ≤ M ^ 2 * ‖(S * S - (‖S‖ ^ 2 : ℝ) • (1 : Op3D)) v‖ ^ 2 := by
    have hinv : 1 ≤ M * ‖(S * S - (‖S‖ ^ 2 : ℝ) • (1 : Op3D)) v‖ := by
      calc (1 : ℝ) = ‖v‖ := hv1.symm
        _ = ‖B ((S * S - (‖S‖ ^ 2 : ℝ) • (1 : Op3D)) v)‖ := by
            change _ = ‖(B * (S * S - (‖S‖ ^ 2 : ℝ) • (1 : Op3D))) v‖; rw [hBmul]; rfl
        _ ≤ ‖B‖ * ‖(S * S - (‖S‖ ^ 2 : ℝ) • (1 : Op3D)) v‖ := B.le_opNorm _
        _ ≤ M * ‖(S * S - (‖S‖ ^ 2 : ℝ) • (1 : Op3D)) v‖ :=
            mul_le_mul_of_nonneg_right (by dsimp only [M]; linarith) (norm_nonneg _)
    nlinarith
  have hε2 : ε ≤ 1 / (4 * M ^ 2 * ‖S‖ ^ 3 + 1) := min_le_right _ _
  have hfinal : M ^ 2 * (2 * ‖S‖ ^ 3 * ε) < 1 := by
    have hlt : 2 * M ^ 2 * ‖S‖ ^ 3 * (1 / (4 * M ^ 2 * ‖S‖ ^ 3 + 1)) < 1 := by
      rw [mul_one_div, div_lt_one (by positivity)]; nlinarith [sq_nonneg M, pow_pos hSpos 3]
    nlinarith [mul_le_mul_of_nonneg_left hε2 (show 0 ≤ 2 * M ^ 2 * ‖S‖ ^ 3 by positivity)]
  nlinarith

/-- Self-adjointness is preserved by real polynomial evaluation. -/
private lemma isSelfAdjoint_aeval_real {T : Op3D} (hT : IsSelfAdjoint T) (p : Polynomial ℝ) :
    IsSelfAdjoint (Polynomial.aeval T p) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [IsSelfAdjoint, map_add, op3D_star_add, hp.star_eq, hq.star_eq]
  | monomial n a =>
    rw [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
    rw [IsSelfAdjoint, star_smul, op3D_star_pow, hT.star_eq, star_trivial]

/-- Forward polynomial spectral inclusion: `t ∈ σ(T) → p(t) ∈ σ(p(T))`. -/
private lemma eval_mem_spectrum_aeval_real {T : Op3D} (p : Polynomial ℝ) {t : ℝ}
    (ht : t ∈ spectrum ℝ T) : p.eval t ∈ spectrum ℝ (Polynomial.aeval T p) := by
  have hdvd : (X - C t) ∣ (p - C (p.eval t)) := by
    rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot, eval_sub, eval_C, sub_self]
  obtain ⟨q, hq⟩ := hdvd
  rw [spectrum.mem_iff] at ht ⊢
  intro hu
  have halg : Polynomial.aeval T (p - C (p.eval t)) =
      -(algebraMap ℝ Op3D (p.eval t) - Polynomial.aeval T p) := by
    rw [map_sub, Polynomial.aeval_C, neg_sub]
  have hfac : Polynomial.aeval T (p - C (p.eval t)) =
      (T - algebraMap ℝ Op3D t) * Polynomial.aeval T q := by
    rw [hq, map_mul, map_sub, Polynomial.aeval_X, Polynomial.aeval_C]
  have hcomm : Commute (T - algebraMap ℝ Op3D t) (Polynomial.aeval T q) := by
    change (T - algebraMap ℝ Op3D t) * Polynomial.aeval T q =
      Polynomial.aeval T q * (T - algebraMap ℝ Op3D t)
    have hmul : Polynomial.aeval T (X - C t) * Polynomial.aeval T q =
        Polynomial.aeval T q * Polynomial.aeval T (X - C t) := by
      rw [← map_mul, ← map_mul, mul_comm]
    simpa only [map_sub, Polynomial.aeval_X, Polynomial.aeval_C] using hmul
  have hu_prod : IsUnit ((T - algebraMap ℝ Op3D t) * Polynomial.aeval T q) := by
    rw [← hfac, halg]
    exact hu.neg
  have hu_left : IsUnit (T - algebraMap ℝ Op3D t) :=
    (hcomm.isUnit_mul_iff.mp hu_prod).1
  exact ht (by simpa only [neg_sub] using hu_left.neg)

/-- Helper: if a list product of operators is not a unit, some factor is not a unit. -/
private lemma exists_not_isUnit_of_not_isUnit_list_prod {l : List ℂ} {T : Op3D}
    (h : ¬ IsUnit ((l.map (fun r : ℂ => T - algebraMap ℂ Op3D r)).prod)) :
    ∃ r ∈ l, ¬ IsUnit (T - algebraMap ℂ Op3D r) := by
  induction l with
  | nil =>
    exfalso; exact h isUnit_one
  | cons a s ih =>
    rw [List.map_cons, List.prod_cons] at h
    by_cases ha : IsUnit (T - algebraMap ℂ Op3D a)
    · have hs : ¬ IsUnit ((s.map (fun r : ℂ => T - algebraMap ℂ Op3D r)).prod) :=
        fun hs' => h (ha.mul hs')
      obtain ⟨r, hr, hnr⟩ := ih hs
      exact ⟨r, List.mem_cons_of_mem a hr, hnr⟩
    · exact ⟨a, List.mem_cons_self, ha⟩

private lemma eval_map_ofReal (p : Polynomial ℝ) (t : ℝ) :
    (p.map (algebraMap ℝ ℂ)).eval (t : ℂ) = ((p.eval t : ℝ) : ℂ) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp [Polynomial.map_add, hp, hq]
  | monomial n a =>
    simp [Polynomial.map_monomial, Polynomial.eval_monomial]

/-- Backward polynomial spectral inclusion for self-adjoint `T`: `μ ∈ σ(p(T)) → ∃ t ∈ σ(T), p(t) = μ`. -/
private lemma mem_spectrum_aeval_real_exists {T : Op3D} (hT : IsSelfAdjoint T) (p : Polynomial ℝ)
    {μ : ℝ} (hμ : μ ∈ spectrum ℝ (Polynomial.aeval T p)) :
    ∃ t ∈ spectrum ℝ T, p.eval t = μ := by
  let pC : Polynomial ℂ := p.map (algebraMap ℝ ℂ)
  let q : Polynomial ℂ := pC - Polynomial.C (μ : ℂ)
  have haeval_eq : Polynomial.aeval T pC = Polynomial.aeval T p := Polynomial.aeval_map_algebraMap _ _ _
  by_cases hq0 : q = 0
  · obtain ⟨t, ht, _⟩ := exists_norm_eq_mem_spectrum_real hT
    refine ⟨t, ht, Complex.ofReal_injective ?_⟩
    rw [← eval_map_ofReal]; change pC.eval (t : ℂ) = (μ : ℂ); rw [sub_eq_zero.mp hq0, Polynomial.eval_C]
  · let l : List ℂ := q.roots.toList
    have hfac : q = Polynomial.C q.leadingCoeff * (l.map (fun r : ℂ => Polynomial.X - Polynomial.C r)).prod :=
      (IsAlgClosed.splits q).eq_prod_roots.trans <| by
        rw [← Multiset.prod_coe, ← Multiset.map_coe, Multiset.coe_toList]
    have hq_not_unit : ¬ IsUnit (Polynomial.aeval T q) := fun hu => by
      rw [spectrum.mem_iff] at hμ
      have hsub : Polynomial.aeval T q = -(algebraMap ℝ Op3D μ - Polynomial.aeval T p) := by
        dsimp only [q]; rw [map_sub, haeval_eq, Polynomial.aeval_C, neg_sub]; rfl
      rw [hsub] at hu; exact hμ (by simpa only [neg_neg] using hu.neg)
    have hq_eval : Polynomial.aeval T q =
        algebraMap ℂ Op3D q.leadingCoeff * (l.map (fun r : ℂ => T - algebraMap ℂ Op3D r)).prod := by
      conv_lhs => rw [hfac]
      rw [map_mul, Polynomial.aeval_C, map_list_prod, List.map_map]
      congr 2; exact List.map_congr_left fun r _ => by simp [Function.comp]
    have hlc_unit : IsUnit (algebraMap ℂ Op3D q.leadingCoeff) :=
      (isUnit_iff_ne_zero.mpr (Polynomial.leadingCoeff_ne_zero.mpr hq0)).map (algebraMap ℂ Op3D)
    obtain ⟨r, hr_mem, hr_not_unit⟩ := exists_not_isUnit_of_not_isUnit_list_prod
      (fun hp => hq_not_unit (by rw [hq_eval]; exact hlc_unit.mul hp))
    have hr_spec : r ∈ spectrum ℂ T := by
      rw [spectrum.mem_iff]; intro hu; exact hr_not_unit (by simpa only [neg_sub] using hu.neg)
    have hr_real : (r.re : ℂ) = r := Complex.ext rfl (by simp [spectrum_complex_im_eq_zero hT hr_spec])
    refine ⟨r.re, (mem_spectrum_real_iff_complex T r.re).mpr (hr_real.symm ▸ hr_spec), ?_⟩
    have hr_root : q.eval r = 0 := (Polynomial.mem_roots hq0).mp (Multiset.mem_toList.mp hr_mem)
    exact Complex.ofReal_injective <| (eval_map_ofReal p r.re).symm.trans <| by
      change pC.eval (r.re : ℂ) = (μ : ℂ); rw [hr_real]
      exact sub_eq_zero.mp (by simpa only [q, Polynomial.eval_sub, Polynomial.eval_C] using hr_root)

/-- Exact polynomial isometry: `‖aeval T p‖ = ‖p|_σ(T)‖_∞` for every self-adjoint `T : Op3D`. -/
lemma norm_aeval_real_poly_eq {T : Op3D} (hT : IsSelfAdjoint T) (p : Polynomial ℝ) :
    ‖Polynomial.aeval T p‖ = ‖Polynomial.toContinuousMapOnAlgHom (spectrum ℝ T) p‖ := by
  have hS : IsSelfAdjoint (Polynomial.aeval T p) := isSelfAdjoint_aeval_real hT p
  apply le_antisymm
  · obtain ⟨μ, hμ_spec, hμ_abs⟩ := exists_norm_eq_mem_spectrum_real hS
    obtain ⟨t, ht_spec, hpt⟩ := mem_spectrum_aeval_real_exists hT p hμ_spec
    calc ‖Polynomial.aeval T p‖ = |μ| := hμ_abs.symm
      _ = ‖(Polynomial.toContinuousMapOnAlgHom (spectrum ℝ T) p) ⟨t, ht_spec⟩‖ := by
          simp [Polynomial.toContinuousMapOnAlgHom_apply, hpt]
      _ ≤ ‖Polynomial.toContinuousMapOnAlgHom (spectrum ℝ T) p‖ :=
          ContinuousMap.norm_coe_le_norm _ _
  · refine (ContinuousMap.norm_le _ (norm_nonneg _)).mpr fun x => ?_
    have hmem : p.eval x.1 ∈ spectrum ℝ (Polynomial.aeval T p) :=
      eval_mem_spectrum_aeval_real p x.2
    have hle : |p.eval x.1| ≤ ‖Polynomial.aeval T p‖ := by
      simpa only [Real.norm_eq_abs] using spectrum.norm_le_norm_of_mem hmem
    simpa only [Polynomial.toContinuousMapOnAlgHom_apply, Polynomial.toContinuousMapOn_apply,
      Polynomial.toContinuousMap_apply, Real.norm_eq_abs] using hle

private lemma exists_poly_dist_lt (s : Set ℝ) [CompactSpace s] (f : C(s, ℝ)) (n : ℕ) :
    ∃ p : Polynomial ℝ,
      dist (Polynomial.toContinuousMapOnAlgHom s p) f < (1 : ℝ) / ((n : ℝ) + 1) := by
  have hmem : f ∈ (polynomialFunctions s).topologicalClosure := by
    rw [polynomialFunctions.topologicalClosure s]; trivial
  rcases Metric.mem_closure_iff.mp hmem ((1 : ℝ) / ((n : ℝ) + 1)) (by positivity) with
    ⟨_, ⟨p, _, rfl⟩, hg_dist⟩
  exact ⟨p, by rwa [dist_comm]⟩

/-- Choose a sequence of real polynomials converging uniformly to `f` on compact `s ⊆ ℝ`. -/
private def approxPolySeq (s : Set ℝ) [CompactSpace s] (f : C(s, ℝ)) : ℕ → Polynomial ℝ :=
  fun n => (exists_poly_dist_lt s f n).choose

private lemma tendsto_approxPolySeq (s : Set ℝ) [CompactSpace s] (f : C(s, ℝ)) :
    Tendsto (fun n => Polynomial.toContinuousMapOnAlgHom s (approxPolySeq s f n)) atTop (𝓝 f) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
  refine ⟨N, fun n hn => lt_trans (exists_poly_dist_lt s f n).choose_spec (lt_of_le_of_lt ?_ hN)⟩
  exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hn 1)

/-- Self-adjoint continuous functional calculus limit value `φ_T(f)`. -/
private def selfAdjointCFCFun {T : Op3D} (_hT : IsSelfAdjoint T)
    (f : C(spectrum ℝ T, ℝ)) : Op3D :=
  limUnder atTop (fun n => Polynomial.aeval T (approxPolySeq (spectrum ℝ T) f n))

private lemma dist_aeval_eq_dist_toC {T : Op3D} (hT : IsSelfAdjoint T) (p q : Polynomial ℝ) :
    dist (Polynomial.aeval T p) (Polynomial.aeval T q) =
      dist (Polynomial.toContinuousMapOnAlgHom (spectrum ℝ T) p)
        (Polynomial.toContinuousMapOnAlgHom (spectrum ℝ T) q) := by
  rw [dist_eq_norm, ← map_sub (Polynomial.aeval (R := ℝ) T), norm_aeval_real_poly_eq hT,
    map_sub (Polynomial.toContinuousMapOnAlgHom (spectrum ℝ T)), ← dist_eq_norm]

private lemma tendsto_selfAdjointCFCFun {T : Op3D} (hT : IsSelfAdjoint T)
    (f : C(spectrum ℝ T, ℝ)) (p : ℕ → Polynomial ℝ)
    (hp : Tendsto (fun n => Polynomial.toContinuousMapOnAlgHom (spectrum ℝ T) (p n)) atTop (𝓝 f)) :
    Tendsto (fun n => Polynomial.aeval T (p n)) atTop (𝓝 (selfAdjointCFCFun hT f)) := by
  let q := approxPolySeq (spectrum ℝ T) f
  have hq := tendsto_approxPolySeq (spectrum ℝ T) f
  have hcauchy : CauchySeq (fun n => Polynomial.aeval T (q n)) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hq.cauchySeq ε hε
    exact ⟨N, fun m hm n hn => by rw [dist_aeval_eq_dist_toC hT]; exact hN m hm n hn⟩
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hcauchy
  rw [show selfAdjointCFCFun hT f = L from hL.limUnder_eq]
  have hdist0 : Tendsto (fun n => dist (Polynomial.aeval T (p n)) (Polynomial.aeval T (q n)))
      atTop (𝓝 0) := by
    simp_rw [dist_aeval_eq_dist_toC hT]
    simpa only [dist_self] using hp.dist hq
  rw [Metric.tendsto_atTop] at hL hdist0 ⊢
  intro ε hε
  obtain ⟨N1, hN1⟩ := hdist0 (ε / 2) (by linarith)
  obtain ⟨N2, hN2⟩ := hL (ε / 2) (by linarith)
  refine ⟨max N1 N2, fun n hn => ?_⟩
  have h1 : dist (Polynomial.aeval T (p n)) (Polynomial.aeval T (q n)) < ε / 2 := by
    simpa [Real.dist_eq, abs_of_nonneg dist_nonneg] using hN1 n (le_trans (le_max_left _ _) hn)
  have h2 := hN2 n (le_trans (le_max_right _ _) hn)
  linarith [dist_triangle (Polynomial.aeval T (p n)) (Polynomial.aeval T (q n)) L]

private lemma selfAdjointCFCFun_poly {T : Op3D} (hT : IsSelfAdjoint T) (p : Polynomial ℝ) :
    selfAdjointCFCFun hT (Polynomial.toContinuousMapOnAlgHom (spectrum ℝ T) p) =
      Polynomial.aeval T p :=
  (tendsto_nhds_unique tendsto_const_nhds
    (tendsto_selfAdjointCFCFun hT _ (fun _ => p) tendsto_const_nhds)).symm

private lemma isometry_selfAdjointCFCFun {T : Op3D} (hT : IsSelfAdjoint T) :
    Isometry (selfAdjointCFCFun hT) := by
  rw [isometry_iff_dist_eq]
  intro f g
  let p := approxPolySeq (spectrum ℝ T) f
  let q := approxPolySeq (spectrum ℝ T) g
  have hp := tendsto_approxPolySeq (spectrum ℝ T) f
  have hq := tendsto_approxPolySeq (spectrum ℝ T) g
  have hL := (tendsto_selfAdjointCFCFun hT f p hp).dist (tendsto_selfAdjointCFCFun hT g q hq)
  simp_rw [dist_aeval_eq_dist_toC hT] at hL
  exact tendsto_nhds_unique hL (hp.dist hq)

private lemma isSelfAdjoint_selfAdjointCFCFun {T : Op3D} (hT : IsSelfAdjoint T)
    (f : C(spectrum ℝ T, ℝ)) : IsSelfAdjoint (selfAdjointCFCFun hT f) := by
  have hTp := tendsto_selfAdjointCFCFun hT f _ (tendsto_approxPolySeq (spectrum ℝ T) f)
  have hstar : Tendsto (fun n => star (Polynomial.aeval T (approxPolySeq (spectrum ℝ T) f n))) atTop
      (𝓝 (star (selfAdjointCFCFun hT f))) :=
    (continuous_star (R := Op3D)).continuousAt.tendsto.comp hTp
  simp_rw [(isSelfAdjoint_aeval_real hT _).star_eq] at hstar
  exact tendsto_nhds_unique hstar hTp

/-- Bundled isometric star `ℝ`-algebra homomorphism `C(spectrum ℝ T, ℝ) →⋆ₐ[ℝ] Op3D`. -/
private def selfAdjointCFCHom {T : Op3D} (hT : IsSelfAdjoint T) :
    C(spectrum ℝ T, ℝ) →⋆ₐ[ℝ] Op3D where
  toFun := selfAdjointCFCFun hT
  map_one' := by
    rw [show (1 : C(spectrum ℝ T, ℝ)) = Polynomial.toContinuousMapOnAlgHom (spectrum ℝ T) 1 from (map_one _).symm,
      selfAdjointCFCFun_poly hT, map_one]
  map_mul' f g := by
    have hp := tendsto_approxPolySeq (spectrum ℝ T) f
    have hq := tendsto_approxPolySeq (spectrum ℝ T) g
    have hL := tendsto_selfAdjointCFCFun hT (f * g)
      (fun n => approxPolySeq (spectrum ℝ T) f n * approxPolySeq (spectrum ℝ T) g n)
      (by simpa only [map_mul] using hp.mul hq)
    simp only [map_mul] at hL
    exact tendsto_nhds_unique hL
      ((tendsto_selfAdjointCFCFun hT f _ hp).mul (tendsto_selfAdjointCFCFun hT g _ hq))
  map_zero' := by
    rw [show (0 : C(spectrum ℝ T, ℝ)) = Polynomial.toContinuousMapOnAlgHom (spectrum ℝ T) 0 from (map_zero _).symm,
      selfAdjointCFCFun_poly hT, map_zero]
  map_add' f g := by
    have hp := tendsto_approxPolySeq (spectrum ℝ T) f
    have hq := tendsto_approxPolySeq (spectrum ℝ T) g
    have hL := tendsto_selfAdjointCFCFun hT (f + g)
      (fun n => approxPolySeq (spectrum ℝ T) f n + approxPolySeq (spectrum ℝ T) g n)
      (by simpa only [map_add] using hp.add hq)
    simp only [map_add] at hL
    exact tendsto_nhds_unique hL
      ((tendsto_selfAdjointCFCFun hT f _ hp).add (tendsto_selfAdjointCFCFun hT g _ hq))
  commutes' r := by
    have hr : algebraMap ℝ C(spectrum ℝ T, ℝ) r =
        Polynomial.toContinuousMapOnAlgHom (spectrum ℝ T) (Polynomial.C r) := by ext x; simp
    rw [hr, selfAdjointCFCFun_poly hT, Polynomial.aeval_C]
  map_star' f := (isSelfAdjoint_selfAdjointCFCFun hT f).star_eq.symm

private lemma selfAdjointCFCHom_id {T : Op3D} (hT : IsSelfAdjoint T) :
    selfAdjointCFCHom hT ((ContinuousMap.id ℝ).restrict (spectrum ℝ T)) = T := by
  have hx : ((ContinuousMap.id ℝ).restrict (spectrum ℝ T)) =
      Polynomial.toContinuousMapOnAlgHom (spectrum ℝ T) Polynomial.X := by ext x; simp
  change selfAdjointCFCFun hT _ = T
  rw [hx, selfAdjointCFCFun_poly hT, Polynomial.aeval_X]

private lemma selfAdjointCFCHom_map_spectrum {T : Op3D} (hT : IsSelfAdjoint T)
    (f : C(spectrum ℝ T, ℝ)) :
    spectrum ℝ (selfAdjointCFCHom hT f) = Set.range f := by
  ext r; constructor
  · intro hr; by_contra hnot
    have hne : ∀ x : spectrum ℝ T, r - f x ≠ 0 := fun x h => hnot ⟨x, (sub_eq_zero.mp h).symm⟩
    let g : C(spectrum ℝ T, ℝ) := ⟨fun x => (r - f x)⁻¹, (continuous_const.sub f.continuous).inv₀ hne⟩
    have hconst : selfAdjointCFCHom hT (ContinuousMap.const (spectrum ℝ T) r) = algebraMap ℝ Op3D r :=
      (selfAdjointCFCHom hT).commutes r
    exact hr ⟨⟨algebraMap ℝ Op3D r - selfAdjointCFCHom hT f, selfAdjointCFCHom hT g,
      by rw [← hconst, ← map_sub, ← map_mul, show (ContinuousMap.const _ r - f) * g = 1 by
        ext x; simp [g, mul_inv_cancel₀ (hne x)], map_one],
      by rw [← hconst, ← map_sub, ← map_mul, show g * (ContinuousMap.const _ r - f) = 1 by
        ext x; simp [g, inv_mul_cancel₀ (hne x)], map_one]⟩, rfl⟩
  · rintro ⟨x₀, rfl⟩ ⟨u, hu⟩
    let B : Op3D := (u⁻¹ : Op3Dˣ)
    have hBmul : B * (algebraMap ℝ Op3D (f x₀) - selfAdjointCFCHom hT f) = 1 := by rw [← hu]; exact u.inv_mul
    let ε : ℝ := (2 * (‖B‖ + 1))⁻¹
    have hε : 0 < ε := by positivity
    let g : C(spectrum ℝ T, ℝ) :=
      ⟨fun x => max 0 (1 - |f x - f x₀| / ε),
        continuous_const.max (continuous_const.sub (((f.continuous.sub continuous_const).abs).div_const ε))⟩
    have hiso := (isometry_selfAdjointCFCFun hT).norm_map_of_map_zero (map_zero (selfAdjointCFCHom hT))
    have hg_norm : ‖g‖ = 1 := le_antisymm
      ((ContinuousMap.norm_le _ zero_le_one).mpr fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (le_max_left 0 _)]
        exact max_le zero_le_one (by linarith [div_nonneg (abs_nonneg (f x - f x₀)) hε.le]))
      (by simpa [g] using ContinuousMap.norm_coe_le_norm g x₀)
    have hfg_norm : ‖(ContinuousMap.const (spectrum ℝ T) (f x₀) - f) * g‖ ≤ ε :=
      (ContinuousMap.norm_le _ hε.le).mpr fun x => by
        change |(f x₀ - f x) * max 0 (1 - |f x - f x₀| / ε)| ≤ ε
        rw [abs_mul, abs_of_nonneg (le_max_left (0 : ℝ) (1 - |f x - f x₀| / ε)), abs_sub_comm]
        by_cases hle : |f x - f x₀| ≤ ε
        · have hmax : max 0 (1 - |f x - f x₀| / ε) ≤ 1 :=
            max_le zero_le_one (by linarith [div_nonneg (abs_nonneg (f x - f x₀)) hε.le])
          nlinarith [le_max_left (0 : ℝ) (1 - |f x - f x₀| / ε)]
        · push Not at hle
          rw [max_eq_left (by linarith [(one_le_div hε).mpr hle.le]), mul_zero]; exact hε.le
    have hφfg_norm : ‖(algebraMap ℝ Op3D (f x₀) - selfAdjointCFCHom hT f) * selfAdjointCFCHom hT g‖ ≤ ε := by
      have hconst : selfAdjointCFCHom hT (ContinuousMap.const (spectrum ℝ T) (f x₀)) = algebraMap ℝ Op3D (f x₀) :=
        (selfAdjointCFCHom hT).commutes (f x₀)
      rw [← hconst, ← map_sub, ← map_mul]
      exact (le_of_eq (hiso _)).trans hfg_norm
    have hcontra : (1 : ℝ) ≤ ‖B‖ * ε := by
      calc (1 : ℝ) = ‖selfAdjointCFCHom hT g‖ := (hiso g ▸ hg_norm).symm
        _ = ‖B * ((algebraMap ℝ Op3D (f x₀) - selfAdjointCFCHom hT f) * selfAdjointCFCHom hT g)‖ := by
            rw [← mul_assoc, hBmul, one_mul]
        _ ≤ ‖B‖ * ε := le_trans (norm_mul_le _ _) (mul_le_mul_of_nonneg_left hφfg_norm (norm_nonneg _))
    have hlt : ‖B‖ * ε < 1 := by dsimp only [ε]; rw [mul_inv_lt_iff₀ (by positivity)]; linarith [norm_nonneg B]
    linarith

/-- Unconditional continuous functional calculus for self-adjoint operators on `Hilb3D`. -/
instance instCFC_Op3D : ContinuousFunctionalCalculus ℝ Op3D IsSelfAdjoint where
  predicate_zero := op3D_star_zero
  compactSpace_spectrum a := instCompactSpaceSpectrumRealOp3D a
  spectrum_nonempty a ha := by
    obtain ⟨lam, hlam, _⟩ := exists_norm_eq_mem_spectrum_real ha
    exact ⟨lam, hlam⟩
  exists_cfc_of_predicate a ha :=
    ⟨selfAdjointCFCHom ha,
      (isometry_selfAdjointCFCFun ha).continuous,
      (isometry_selfAdjointCFCFun ha).injective,
      selfAdjointCFCHom_id ha,
      selfAdjointCFCHom_map_spectrum ha,
      isSelfAdjoint_selfAdjointCFCFun ha⟩

/-- Unconditional isometric continuous functional calculus for self-adjoint operators on `Hilb3D`. -/
instance instIsometricCFC_Op3D : IsometricContinuousFunctionalCalculus ℝ Op3D IsSelfAdjoint where
  isometric a ha := by
    have heq : cfcHom ha (R := ℝ) = selfAdjointCFCHom ha :=
      cfcHom_eq_of_continuous_of_map_id ha (selfAdjointCFCHom ha)
        (isometry_selfAdjointCFCFun ha).continuous (selfAdjointCFCHom_id ha)
    rw [heq]
    exact isometry_selfAdjointCFCFun ha

/-- Operator norm bound for `cfc f T` directly from isometric functional calculus. -/
lemma norm_cfc_op3D_le {T : Op3D} {f : ℝ → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ t ∈ spectrum ℝ T, |f t| ≤ C) : ‖cfc f T‖ ≤ C := by
  by_cases h : IsSelfAdjoint T ∧ ContinuousOn f (spectrum ℝ T)
  · rw [cfc_apply f T h.1 h.2]
    have heq : cfcHom h.1 (R := ℝ) = selfAdjointCFCHom h.1 :=
      cfcHom_eq_of_continuous_of_map_id h.1 (selfAdjointCFCHom h.1)
        (isometry_selfAdjointCFCFun h.1).continuous (selfAdjointCFCHom_id h.1)
    rw [heq]
    have hiso := (isometry_selfAdjointCFCFun h.1).norm_map_of_map_zero
      (map_zero (selfAdjointCFCHom h.1)) ⟨_, h.2.domRestrict⟩
    change ‖selfAdjointCFCFun h.1 ⟨_, h.2.domRestrict⟩‖ ≤ C
    rw [hiso]
    exact (ContinuousMap.norm_le _ hC).mpr fun x => by
      simpa only [Real.norm_eq_abs, ContinuousMap.coe_mk, Set.domRestrict_apply] using hbound x.1 x.2
  · rw [cfc_apply_of_not_and T h, norm_zero]
    exact hC

/-!
## Section 2B: Positivity, Complex Continuous Functional Calculus & Resolvent
-/

/-- Positivity of `cfc`: if `f ≥ 0` on `spectrum ℝ T`, then `⟪ψ, cfc f T ψ⟫` is real and `≥ 0`. -/
lemma inner_cfc_nonneg {T : Op3D} (_hT : IsSelfAdjoint T) {f : ℝ → ℝ}
    (hf : ContinuousOn f (spectrum ℝ T)) (hf_nn : ∀ t ∈ spectrum ℝ T, 0 ≤ f t) (ψ : Hilb3D) :
    0 ≤ (⟪ψ, cfc f T ψ⟫_ℂ).re := by
  let g : ℝ → ℝ := fun t => Real.sqrt (f t)
  have hg : ContinuousOn g (spectrum ℝ T) := Real.continuous_sqrt.comp_continuousOn hf
  have hfg : cfc f T = cfc g T * cfc g T := by
    rw [← cfc_mul g g T hg hg]
    refine cfc_congr fun t ht => ?_
    exact (Real.mul_self_sqrt (hf_nn t ht)).symm
  have hg_sa : IsSelfAdjoint (cfc g T) := cfc_predicate g T
  have hinner : ⟪ψ, cfc f T ψ⟫_ℂ = ⟪cfc g T ψ, cfc g T ψ⟫_ℂ := by
    rw [hfg]
    change ⟪ψ, (cfc g T) ((cfc g T) ψ)⟫_ℂ = ⟪cfc g T ψ, cfc g T ψ⟫_ℂ
    rw [← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint,
      hg_sa.star_eq]
  rw [hinner, inner_self_eq_ofReal_norm_sq, Complex.ofReal_re]
  exact sq_nonneg _

lemma inner_cfc_im_eq_zero {T : Op3D} (f : ℝ → ℝ) (ψ : Hilb3D) :
    (⟪ψ, cfc f T ψ⟫_ℂ).im = 0 :=
  inner_self_im_eq_zero_of_isSelfAdjoint (cfc_predicate f T) ψ

/-- Monotonicity of `f ↦ Re ⟪ψ, cfc f T ψ⟫` on continuous real functions. -/
lemma inner_cfc_mono {T : Op3D} (hT : IsSelfAdjoint T) {f g : ℝ → ℝ}
    (hf : ContinuousOn f (spectrum ℝ T)) (hg : ContinuousOn g (spectrum ℝ T))
    (hle : ∀ t ∈ spectrum ℝ T, f t ≤ g t) (ψ : Hilb3D) :
    (⟪ψ, cfc f T ψ⟫_ℂ).re ≤ (⟪ψ, cfc g T ψ⟫_ℂ).re := by
  have hnn : 0 ≤ (⟪ψ, cfc (fun t => g t - f t) T ψ⟫_ℂ).re :=
    inner_cfc_nonneg hT (hg.sub hf) (fun t ht => sub_nonneg.mpr (hle t ht)) ψ
  rw [cfc_sub g f T hg hf] at hnn
  have hsub : (cfc g T - cfc f T) ψ = cfc g T ψ - cfc f T ψ := rfl
  rw [hsub, inner_sub_right, Complex.sub_re, sub_nonneg] at hnn
  exact hnn

/-- Complex-valued continuous functional calculus on self-adjoint operators:
`cfcC g T := cfc (Re ∘ g) T + I • cfc (Im ∘ g) T`. -/
def cfcC (g : ℝ → ℂ) (T : Op3D) : Op3D :=
  cfc (fun t : ℝ => (g t).re) T + Complex.I • cfc (fun t : ℝ => (g t).im) T

lemma cfcC_ofReal (f : ℝ → ℝ) (T : Op3D) :
    cfcC (fun t : ℝ => (f t : ℂ)) T = cfc f T := by
  simp [cfcC]

lemma cfcC_const (c : ℂ) {T : Op3D} (hT : IsSelfAdjoint T) :
    cfcC (fun _ : ℝ => c) T = c • (1 : Op3D) := by
  unfold cfcC
  rw [cfc_const c.re T hT, cfc_const c.im T hT,
    Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
  refine ContinuousLinearMap.ext fun ψ => ?_
  change (c.re : ℝ) • ψ + Complex.I • ((c.im : ℝ) • ψ) = c • ψ
  rw [hilb3D_real_smul c.re ψ, hilb3D_real_smul c.im ψ, smul_smul, ← add_smul, mul_comm Complex.I]
  congr 1
  exact Complex.re_add_im c

lemma cfcC_id {T : Op3D} (hT : IsSelfAdjoint T) :
    cfcC (fun t : ℝ => (t : ℂ)) T = T := by
  rw [cfcC_ofReal, cfc_id' ℝ T hT]

lemma cfcC_add {T : Op3D} {g₁ g₂ : ℝ → ℂ}
    (hg₁ : ContinuousOn g₁ (spectrum ℝ T)) (hg₂ : ContinuousOn g₂ (spectrum ℝ T)) :
    cfcC (fun t => g₁ t + g₂ t) T = cfcC g₁ T + cfcC g₂ T := by
  unfold cfcC; simp only [Complex.add_re, Complex.add_im]
  rw [cfc_add (f := fun t => (g₁ t).re) (g := fun t => (g₂ t).re) (a := T)
      (Complex.continuous_re.comp_continuousOn hg₁) (Complex.continuous_re.comp_continuousOn hg₂),
    cfc_add (f := fun t => (g₁ t).im) (g := fun t => (g₂ t).im) (a := T)
      (Complex.continuous_im.comp_continuousOn hg₁) (Complex.continuous_im.comp_continuousOn hg₂), smul_add]
  abel

lemma cfcC_sub {T : Op3D} {g₁ g₂ : ℝ → ℂ}
    (hg₁ : ContinuousOn g₁ (spectrum ℝ T)) (hg₂ : ContinuousOn g₂ (spectrum ℝ T)) :
    cfcC (fun t => g₁ t - g₂ t) T = cfcC g₁ T - cfcC g₂ T := by
  unfold cfcC; simp only [Complex.sub_re, Complex.sub_im]
  rw [cfc_sub (f := fun t => (g₁ t).re) (g := fun t => (g₂ t).re) (a := T)
      (Complex.continuous_re.comp_continuousOn hg₁) (Complex.continuous_re.comp_continuousOn hg₂),
    cfc_sub (f := fun t => (g₁ t).im) (g := fun t => (g₂ t).im) (a := T)
      (Complex.continuous_im.comp_continuousOn hg₁) (Complex.continuous_im.comp_continuousOn hg₂), smul_sub]
  abel

lemma cfcC_mul {T : Op3D} {g₁ g₂ : ℝ → ℂ}
    (hg₁ : ContinuousOn g₁ (spectrum ℝ T)) (hg₂ : ContinuousOn g₂ (spectrum ℝ T)) :
    cfcC (fun t => g₁ t * g₂ t) T = cfcC g₁ T * cfcC g₂ T := by
  have h1r := Complex.continuous_re.comp_continuousOn hg₁
  have h1i := Complex.continuous_im.comp_continuousOn hg₁
  have h2r := Complex.continuous_re.comp_continuousOn hg₂
  have h2i := Complex.continuous_im.comp_continuousOn hg₂
  unfold cfcC; simp only [Complex.mul_re, Complex.mul_im]
  rw [cfc_sub (f := fun t => (g₁ t).re * (g₂ t).re) (g := fun t => (g₁ t).im * (g₂ t).im) (a := T) (h1r.mul h2r) (h1i.mul h2i),
    cfc_add (f := fun t => (g₁ t).re * (g₂ t).im) (g := fun t => (g₁ t).im * (g₂ t).re) (a := T) (h1r.mul h2i) (h1i.mul h2r),
    cfc_mul (f := fun t => (g₁ t).re) (g := fun t => (g₂ t).re) (a := T) h1r h2r,
    cfc_mul (f := fun t => (g₁ t).im) (g := fun t => (g₂ t).im) (a := T) h1i h2i,
    cfc_mul (f := fun t => (g₁ t).re) (g := fun t => (g₂ t).im) (a := T) h1r h2i,
    cfc_mul (f := fun t => (g₁ t).im) (g := fun t => (g₂ t).re) (a := T) h1i h2r]
  refine ContinuousLinearMap.ext fun ψ => ?_
  let A := cfc (fun t => (g₁ t).re) T; let B := cfc (fun t => (g₁ t).im) T
  let C := cfc (fun t => (g₂ t).re) T; let D := cfc (fun t => (g₂ t).im) T
  change A (C ψ) - B (D ψ) + Complex.I • (A (D ψ) + B (C ψ)) =
    A (C ψ + Complex.I • D ψ) + Complex.I • B (C ψ + Complex.I • D ψ)
  rw [map_add, map_smul, map_add, map_smul, smul_add, smul_add, smul_smul, Complex.I_mul_I, neg_one_smul]
  abel

lemma cfcC_star {T : Op3D} (g : ℝ → ℂ) :
    cfcC (fun t => star (g t)) T = star (cfcC g T) := by
  unfold cfcC
  rw [op3D_star_add, op3D_star_smul, (cfc_predicate (fun t => (g t).re) T).star_eq,
    (cfc_predicate (fun t => (g t).im) T).star_eq]
  simp only [RCLike.star_def, Complex.conj_re, Complex.conj_im, cfc_neg, Complex.conj_I, smul_neg]
  exact ContinuousLinearMap.ext fun ψ => by
    change cfc (fun t => (g t).re) T ψ + -(Complex.I • cfc (fun t => (g t).im) T ψ) =
      cfc (fun t => (g t).re) T ψ + (-Complex.I) • cfc (fun t => (g t).im) T ψ
    rw [neg_smul]

lemma cfcC_congr {T : Op3D} {g₁ g₂ : ℝ → ℂ} (h : ∀ t ∈ spectrum ℝ T, g₁ t = g₂ t) :
    cfcC g₁ T = cfcC g₂ T := by
  unfold cfcC
  rw [cfc_congr (fun t ht => congrArg Complex.re (h t ht)), cfc_congr (fun t ht => congrArg Complex.im (h t ht))]

lemma norm_cfcC_le {T : Op3D} {g : ℝ → ℂ} (hg : ContinuousOn g (spectrum ℝ T)) {M : ℝ} (hM : 0 ≤ M)
    (hbound : ∀ t ∈ spectrum ℝ T, ‖g t‖ ≤ M) : ‖cfcC g T‖ ≤ M := by
  have hstar_cont : ContinuousOn (fun t : ℝ => star (g t)) (spectrum ℝ T) :=
    continuous_star.comp_continuousOn hg
  have hstar_mul : star (cfcC g T) * cfcC g T = cfc (fun t => ‖g t‖ ^ 2) T := by
    rw [← cfcC_star, ← cfcC_mul hstar_cont hg,
      show (fun t : ℝ => star (g t) * g t) = (fun t : ℝ => ((‖g t‖ ^ 2 : ℝ) : ℂ)) from
        funext fun t => by rw [RCLike.star_def, Complex.conj_mul']; simp, cfcC_ofReal]
  have hsq : ‖cfcC g T‖ ^ 2 ≤ M ^ 2 := by
    rw [sq, ← CStarRing.norm_star_mul_self, hstar_mul]
    exact norm_cfc_op3D_le (sq_nonneg M) fun t ht => by
      rw [abs_of_nonneg (sq_nonneg _)]; exact pow_le_pow_left₀ (norm_nonneg _) (hbound t ht) 2
  nlinarith [norm_nonneg (cfcC g T)]

/-- Exact resolvent `(H_ω - z I)⁻¹` defined via the continuous functional calculus. -/
def resolvent3D (σ : ℝ) (ω : Config3D) (z : ℂ) : Op3D :=
  cfcC (fun t : ℝ => ((t : ℂ) - z)⁻¹) (ham3D σ ω)

private lemma complex_ofReal_sub_ne_zero {z : ℂ} (hz : z.im ≠ 0) (t : ℝ) : (t : ℂ) - z ≠ 0 := by
  intro h; have him : ((t : ℂ) - z).im = 0 := congrArg Complex.im h
  simp only [Complex.sub_im, Complex.ofReal_im, zero_sub, neg_eq_zero] at him; exact hz him

lemma ham3D_sub_smul_mul_resolvent3D (σ : ℝ) (ω : Config3D) {z : ℂ} (hz : 0 < z.im) :
    (ham3D σ ω - z • 1) * resolvent3D σ ω z = 1 := by
  have hT := isSelfAdjoint_ham3D σ ω
  have hlin : ContinuousOn (fun t : ℝ => (t : ℂ) - z) (spectrum ℝ (ham3D σ ω)) :=
    (Complex.continuous_ofReal.sub continuous_const).continuousOn
  have hinv : ContinuousOn (fun t : ℝ => ((t : ℂ) - z)⁻¹) (spectrum ℝ (ham3D σ ω)) :=
    hlin.inv₀ fun t _ => complex_ofReal_sub_ne_zero hz.ne' t
  rw [show ham3D σ ω - z • (1 : Op3D) = cfcC (fun t : ℝ => (t : ℂ) - z) (ham3D σ ω) by
      rw [cfcC_sub Complex.continuous_ofReal.continuousOn continuousOn_const, cfcC_id hT, cfcC_const z hT],
    resolvent3D, ← cfcC_mul hlin hinv,
    cfcC_congr (g₂ := fun _ => (1 : ℂ)) fun t _ => mul_inv_cancel₀ (complex_ofReal_sub_ne_zero hz.ne' t),
    cfcC_const 1 hT, one_smul]

lemma resolvent3D_mul_ham3D_sub_smul (σ : ℝ) (ω : Config3D) {z : ℂ} (hz : 0 < z.im) :
    resolvent3D σ ω z * (ham3D σ ω - z • 1) = 1 := by
  have hT := isSelfAdjoint_ham3D σ ω
  have hlin : ContinuousOn (fun t : ℝ => (t : ℂ) - z) (spectrum ℝ (ham3D σ ω)) :=
    (Complex.continuous_ofReal.sub continuous_const).continuousOn
  have hinv : ContinuousOn (fun t : ℝ => ((t : ℂ) - z)⁻¹) (spectrum ℝ (ham3D σ ω)) :=
    hlin.inv₀ fun t _ => complex_ofReal_sub_ne_zero hz.ne' t
  rw [show ham3D σ ω - z • (1 : Op3D) = cfcC (fun t : ℝ => (t : ℂ) - z) (ham3D σ ω) by
      rw [cfcC_sub Complex.continuous_ofReal.continuousOn continuousOn_const, cfcC_id hT, cfcC_const z hT],
    resolvent3D, ← cfcC_mul hinv hlin,
    cfcC_congr (g₂ := fun _ => (1 : ℂ)) fun t _ => inv_mul_cancel₀ (complex_ofReal_sub_ne_zero hz.ne' t),
    cfcC_const 1 hT, one_smul]

lemma norm_resolvent3D_le (σ : ℝ) (ω : Config3D) {z : ℂ} (hz : 0 < z.im) :
    ‖resolvent3D σ ω z‖ ≤ z.im⁻¹ := by
  have hcont_inv : ContinuousOn (fun t : ℝ => ((t : ℂ) - z)⁻¹) (spectrum ℝ (ham3D σ ω)) :=
    (Complex.continuous_ofReal.sub continuous_const).continuousOn.inv₀
      (fun t _ => complex_ofReal_sub_ne_zero hz.ne' t)
  refine norm_cfcC_le hcont_inv (inv_nonneg.mpr hz.le) fun t _ => ?_
  rw [norm_inv]
  refine inv_anti₀ hz ?_
  calc z.im = |(-z.im)| := by rw [abs_neg, abs_of_pos hz]
    _ = |((t : ℂ) - z).im| := by simp
    _ ≤ ‖(t : ℂ) - z‖ := Complex.abs_im_le_norm _

lemma star_resolvent3D (σ : ℝ) (ω : Config3D) (z : ℂ) :
    star (resolvent3D σ ω z) = resolvent3D σ ω (star z) := by
  unfold resolvent3D
  rw [← cfcC_star]
  congr 1
  ext t
  simp

/-!
## Section 2C: Exact Borel Probability Spectral Measure via Stieltjes CDF (No Riesz–Markov!)
-/

/-- Continuous piecewise-linear ramp approximating `1_{(-∞, t]}` with transition width `ε > 0`. -/
def ramp (t ε s : ℝ) : ℝ :=
  max 0 (min 1 (1 - (s - t) / ε))

lemma continuous_ramp (t ε : ℝ) : Continuous (ramp t ε) :=
  continuous_const.max
    (continuous_const.min (continuous_const.sub ((continuous_id.sub continuous_const).div_const ε)))

lemma ramp_nonneg (t ε s : ℝ) : 0 ≤ ramp t ε s := le_max_left _ _

lemma ramp_le_one (t ε s : ℝ) : ramp t ε s ≤ 1 := max_le zero_le_one (min_le_left _ _)

lemma ramp_eq_one_of_le {t ε s : ℝ} (hε : 0 < ε) (hst : s ≤ t) : ramp t ε s = 1 := by
  unfold ramp
  have h1 : 1 ≤ 1 - (s - t) / ε := by
    have : (s - t) / ε ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hε.le
    linarith
  rw [min_eq_left h1, max_eq_right zero_le_one]

lemma ramp_eq_zero_of_le {t ε s : ℝ} (hε : 0 < ε) (hts : t + ε ≤ s) : ramp t ε s = 0 := by
  unfold ramp
  have h1 : 1 - (s - t) / ε ≤ 0 := by
    have : 1 ≤ (s - t) / ε := (one_le_div hε).mpr (by linarith)
    linarith
  rw [min_eq_right (le_trans h1 zero_le_one), max_eq_left h1]

lemma ramp_mono_left {t₁ t₂ ε s : ℝ} (hε : 0 < ε) (ht : t₁ ≤ t₂) :
    ramp t₁ ε s ≤ ramp t₂ ε s := by
  unfold ramp
  have h1 : 1 - (s - t₁) / ε ≤ 1 - (s - t₂) / ε := by
    have : (s - t₂) / ε ≤ (s - t₁) / ε := div_le_div_of_nonneg_right (by linarith) hε.le
    linarith
  exact max_le_max_left 0 (min_le_min_left 1 h1)

lemma ramp_mono_eps {t ε₁ ε₂ s : ℝ} (hε₁ : 0 < ε₁) (hε : ε₁ ≤ ε₂) :
    ramp t ε₁ s ≤ ramp t ε₂ s := by
  have hε₂ : 0 < ε₂ := lt_of_lt_of_le hε₁ hε
  by_cases hst : s ≤ t
  · rw [ramp_eq_one_of_le hε₁ hst, ramp_eq_one_of_le hε₂ hst]
  · push Not at hst
    unfold ramp
    have hdiv : (s - t) / ε₂ ≤ (s - t) / ε₁ :=
      div_le_div_of_nonneg_left (by linarith) hε₁ hε
    exact max_le_max_left 0 (min_le_min_left 1 (by linarith))

/-- Uniform Lipschitz-in-threshold shift bound: `ramp t₂ ε s ≤ ramp t₁ ε s + (t₂ - t₁) / ε`. -/
lemma ramp_shift_le {t₁ t₂ ε s : ℝ} (hε : 0 < ε) (ht : t₁ ≤ t₂) :
    ramp t₂ ε s ≤ ramp t₁ ε s + (t₂ - t₁) / ε := by
  have hd_nn : 0 ≤ (t₂ - t₁) / ε := div_nonneg (by linarith) hε.le
  by_cases hbig : ε ≤ t₂ - t₁
  · have hge1 : 1 ≤ (t₂ - t₁) / ε := (one_le_div hε).mpr hbig
    linarith [ramp_le_one t₂ ε s, ramp_nonneg t₁ ε s]
  · push Not at hbig
    by_cases hst : s ≤ t₂
    · have h1 : 1 - (t₂ - t₁) / ε ≤ 1 - (s - t₁) / ε := by
        have : (s - t₁) / ε ≤ (t₂ - t₁) / ε := div_le_div_of_nonneg_right (by linarith) hε.le
        linarith
      have hpos : 1 - (t₂ - t₁) / ε ≤ 1 := by linarith
      have hr1 : 1 - (t₂ - t₁) / ε ≤ ramp t₁ ε s :=
        le_trans (le_min hpos h1) (le_max_right _ _)
      linarith [ramp_le_one t₂ ε s]
    · push Not at hst
      have hle1 : 1 - (s - t₁) / ε ≤ 1 := by
        have : 0 ≤ (s - t₁) / ε := div_nonneg (by linarith) hε.le
        linarith
      have hr1 : 1 - (s - t₁) / ε ≤ ramp t₁ ε s := by
        unfold ramp
        rw [min_eq_right hle1]
        exact le_max_right _ _
      have hlin : 1 - (s - t₂) / ε = (1 - (s - t₁) / ε) + (t₂ - t₁) / ε := by
        field_simp [hε.ne']; ring
      have hle_rhs : min 1 (1 - (s - t₂) / ε) ≤ ramp t₁ ε s + (t₂ - t₁) / ε :=
        le_trans (min_le_right _ _) (by linarith)
      exact max_le (by linarith [ramp_nonneg t₁ ε s]) hle_rhs

/-- Real expectation state `f ↦ Re ⟪e_x, cfc f (ham3D σ ω) e_x⟫` on `ℝ → ℝ`. -/
def spectralState (σ : ℝ) (ω : Config3D) (x : Site3D) (f : ℝ → ℝ) : ℝ :=
  (⟪siteBasis x, cfc f (ham3D σ ω) (siteBasis x)⟫_ℂ).re

lemma spectrum_ham3D_subset (σ : ℝ) (ω : Config3D) :
    spectrum ℝ (ham3D σ ω) ⊆ Set.Icc (-(6 + |σ|)) (6 + |σ|) := by
  intro t ht
  have h1 : |t| ≤ ‖ham3D σ ω‖ := by
    simpa only [Real.norm_eq_abs] using spectrum.norm_le_norm_of_mem ht
  have h2 : |t| ≤ 6 + |σ| := le_trans h1 (norm_ham3D_le σ ω)
  exact abs_le.mp h2

lemma spectralState_mono (σ : ℝ) (ω : Config3D) (x : Site3D) {f g : ℝ → ℝ}
    (hf : ContinuousOn f (spectrum ℝ (ham3D σ ω)))
    (hg : ContinuousOn g (spectrum ℝ (ham3D σ ω)))
    (hle : ∀ t ∈ spectrum ℝ (ham3D σ ω), f t ≤ g t) :
    spectralState σ ω x f ≤ spectralState σ ω x g :=
  inner_cfc_mono (isSelfAdjoint_ham3D σ ω) hf hg hle (siteBasis x)

lemma spectralState_const (σ : ℝ) (ω : Config3D) (x : Site3D) (c : ℝ) :
    spectralState σ ω x (fun _ => c) = c := by
  unfold spectralState
  rw [cfc_const c (ham3D σ ω) (isSelfAdjoint_ham3D σ ω), Algebra.algebraMap_eq_smul_one]
  have h1 : (c • (1 : Op3D)) (siteBasis x) = (c : ℂ) • siteBasis x := by
    change c • siteBasis x = (c : ℂ) • siteBasis x
    exact hilb3D_real_smul c (siteBasis x)
  rw [h1, inner_smul_right, inner_self_eq_ofReal_norm_sq, norm_siteBasis]
  simp

lemma spectralState_zero (σ : ℝ) (ω : Config3D) (x : Site3D) :
    spectralState σ ω x (fun _ => 0) = 0 :=
  spectralState_const σ ω x 0

lemma spectralState_add (σ : ℝ) (ω : Config3D) (x : Site3D) {f g : ℝ → ℝ}
    (hf : ContinuousOn f (spectrum ℝ (ham3D σ ω)))
    (hg : ContinuousOn g (spectrum ℝ (ham3D σ ω))) :
    spectralState σ ω x (fun s => f s + g s) =
      spectralState σ ω x f + spectralState σ ω x g := by
  unfold spectralState
  rw [cfc_add (f := f) (g := g) (a := ham3D σ ω) hf hg]
  have h : (cfc f (ham3D σ ω) + cfc g (ham3D σ ω)) (siteBasis x) =
      cfc f (ham3D σ ω) (siteBasis x) + cfc g (ham3D σ ω) (siteBasis x) := rfl
  rw [h, inner_add_right, Complex.add_re]

lemma spectralState_sub (σ : ℝ) (ω : Config3D) (x : Site3D) {f g : ℝ → ℝ}
    (hf : ContinuousOn f (spectrum ℝ (ham3D σ ω)))
    (hg : ContinuousOn g (spectrum ℝ (ham3D σ ω))) :
    spectralState σ ω x (fun s => f s - g s) =
      spectralState σ ω x f - spectralState σ ω x g := by
  unfold spectralState
  rw [cfc_sub f g (ham3D σ ω) hf hg]
  have h : (cfc f (ham3D σ ω) - cfc g (ham3D σ ω)) (siteBasis x) =
      cfc f (ham3D σ ω) (siteBasis x) - cfc g (ham3D σ ω) (siteBasis x) := rfl
  rw [h, inner_sub_right, Complex.sub_re]

lemma spectralState_smul (σ : ℝ) (ω : Config3D) (x : Site3D) (c : ℝ) {f : ℝ → ℝ}
    (hf : ContinuousOn f (spectrum ℝ (ham3D σ ω))) :
    spectralState σ ω x (fun s => c * f s) = c * spectralState σ ω x f := by
  unfold spectralState
  have h : cfc (fun s => c * f s) (ham3D σ ω) = c • cfc f (ham3D σ ω) := by
    simpa only [smul_eq_mul] using cfc_smul c f (ham3D σ ω) hf
  rw [h]
  have h2 : (c • cfc f (ham3D σ ω)) (siteBasis x) = (c : ℂ) • cfc f (ham3D σ ω) (siteBasis x) := by
    change c • cfc f (ham3D σ ω) (siteBasis x) = _
    exact hilb3D_real_smul c _
  rw [h2, inner_smul_right, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
  ring

lemma spectralState_finset_sum {ι : Type*} (s : Finset ι) (σ : ℝ) (ω : Config3D) (x : Site3D)
    (f : ι → ℝ → ℝ) (hf : ∀ i ∈ s, ContinuousOn (f i) (spectrum ℝ (ham3D σ ω))) :
    spectralState σ ω x (fun t => ∑ i ∈ s, f i t) =
      ∑ i ∈ s, spectralState σ ω x (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp [spectralState_zero]
  | insert a s ha ih =>
    have hfa : ContinuousOn (f a) (spectrum ℝ (ham3D σ ω)) :=
      hf a (Finset.mem_insert_self a s)
    have hfs : ContinuousOn (fun t => ∑ i ∈ s, f i t) (spectrum ℝ (ham3D σ ω)) :=
      continuousOn_finsetSum s fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have heq : (fun t => ∑ i ∈ insert a s, f i t) = (fun t => f a t + ∑ i ∈ s, f i t) := by
      ext t; exact Finset.sum_insert ha
    rw [heq, spectralState_add σ ω x hfa hfs, Finset.sum_insert ha,
      ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))]

lemma abs_spectralState_le (σ : ℝ) (ω : Config3D) (x : Site3D) {f : ℝ → ℝ}
    {C : ℝ} (hC : 0 ≤ C) (hbound : ∀ t ∈ spectrum ℝ (ham3D σ ω), |f t| ≤ C) :
    |spectralState σ ω x f| ≤ C := by
  unfold spectralState
  calc |(⟪siteBasis x, cfc f (ham3D σ ω) (siteBasis x)⟫_ℂ).re|
      ≤ ‖⟪siteBasis x, cfc f (ham3D σ ω) (siteBasis x)⟫_ℂ‖ := Complex.abs_re_le_norm _
    _ ≤ ‖siteBasis x‖ * ‖cfc f (ham3D σ ω) (siteBasis x)‖ := norm_inner_le_norm _ _
    _ ≤ ‖siteBasis x‖ * (‖cfc f (ham3D σ ω)‖ * ‖siteBasis x‖) :=
        mul_le_mul_of_nonneg_left ((cfc f (ham3D σ ω)).le_opNorm _) (norm_nonneg _)
    _ = ‖cfc f (ham3D σ ω)‖ := by rw [norm_siteBasis]; ring
    _ ≤ C := norm_cfc_op3D_le hC hbound

/-- Underlying CDF function `F(t) = ⨅ n, Re ⟪e_x, cfc (ramp t (1/(n+1))) H e_x⟫`. -/
def spectralCDFFun (σ : ℝ) (ω : Config3D) (x : Site3D) (t : ℝ) : ℝ :=
  ⨅ n : ℕ, spectralState σ ω x (ramp t (1 / ((n : ℝ) + 1)))

private lemma spectralState_ramp_nonneg (σ : ℝ) (ω : Config3D) (x : Site3D) (t ε : ℝ) :
    0 ≤ spectralState σ ω x (ramp t ε) :=
  inner_cfc_nonneg (isSelfAdjoint_ham3D σ ω) (continuous_ramp t ε).continuousOn
    (fun s _ => ramp_nonneg t ε s) (siteBasis x)

private lemma spectralState_ramp_le_one (σ : ℝ) (ω : Config3D) (x : Site3D) (t ε : ℝ) :
    spectralState σ ω x (ramp t ε) ≤ 1 := by
  calc spectralState σ ω x (ramp t ε)
      ≤ spectralState σ ω x (fun _ => 1) :=
        spectralState_mono σ ω x (continuous_ramp t ε).continuousOn continuousOn_const
          (fun s _ => ramp_le_one t ε s)
    _ = 1 := spectralState_const σ ω x 1

private lemma spectralState_ramp_antitone (σ : ℝ) (ω : Config3D) (x : Site3D) (t : ℝ) :
    Antitone (fun n : ℕ => spectralState σ ω x (ramp t (1 / ((n : ℝ) + 1)))) := by
  intro m n hmn
  refine spectralState_mono σ ω x (continuous_ramp t _).continuousOn
    (continuous_ramp t _).continuousOn fun s _ => ?_
  refine ramp_mono_eps (by positivity) ?_
  exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hmn 1)

private lemma spectralState_ramp_bddBelow (σ : ℝ) (ω : Config3D) (x : Site3D) (t : ℝ) :
    BddBelow (Set.range fun n : ℕ => spectralState σ ω x (ramp t (1 / ((n : ℝ) + 1)))) :=
  ⟨0, by rintro _ ⟨n, rfl⟩; exact spectralState_ramp_nonneg σ ω x t _⟩

lemma tendsto_spectralState_ramp (σ : ℝ) (ω : Config3D) (x : Site3D) (t : ℝ) :
    Tendsto (fun n : ℕ => spectralState σ ω x (ramp t (1 / ((n : ℝ) + 1))))
      atTop (𝓝 (spectralCDFFun σ ω x t)) :=
  tendsto_atTop_ciInf (spectralState_ramp_antitone σ ω x t) (spectralState_ramp_bddBelow σ ω x t)

private lemma spectralCDFFun_mono (σ : ℝ) (ω : Config3D) (x : Site3D) :
    Monotone (spectralCDFFun σ ω x) := by
  intro t₁ t₂ ht
  refine ciInf_mono (spectralState_ramp_bddBelow σ ω x t₁) fun n => ?_
  exact spectralState_mono σ ω x (continuous_ramp t₁ _).continuousOn
    (continuous_ramp t₂ _).continuousOn (fun s _ => ramp_mono_left (by positivity) ht)

private lemma spectralCDFFun_right_continuous (σ : ℝ) (ω : Config3D) (x : Site3D) (t : ℝ) :
    ContinuousWithinAt (spectralCDFFun σ ω x) (Set.Ici t) t := by
  rw [Metric.continuousWithinAt_iff]
  intro δ hδ
  have hlt : ∃ n : ℕ, spectralState σ ω x (ramp t (1 / ((n : ℝ) + 1))) <
      spectralCDFFun σ ω x t + δ / 2 := by
    have hex := exists_lt_of_ciInf_lt (f := fun n : ℕ => spectralState σ ω x (ramp t (1 / ((n : ℝ) + 1))))
      (show spectralCDFFun σ ω x t < spectralCDFFun σ ω x t + δ / 2 by linarith)
    exact hex
  obtain ⟨n, hn⟩ := hlt
  let η : ℝ := δ / (2 * ((n : ℝ) + 1))
  have hη : 0 < η := by positivity
  refine ⟨η, hη, fun t' ht'_mem ht'_dist => ?_⟩
  have htt' : t ≤ t' := ht'_mem
  have ht'_lt : t' - t < η := by
    rw [Real.dist_eq, abs_of_nonneg (by linarith)] at ht'_dist
    exact ht'_dist
  have hle_low : spectralCDFFun σ ω x t ≤ spectralCDFFun σ ω x t' :=
    spectralCDFFun_mono σ ω x htt'
  have hle_up : spectralCDFFun σ ω x t' ≤
      spectralState σ ω x (ramp t (1 / ((n : ℝ) + 1))) + ((n : ℝ) + 1) * (t' - t) := by
    have h1 : spectralCDFFun σ ω x t' ≤ spectralState σ ω x (ramp t' (1 / ((n : ℝ) + 1))) :=
      ciInf_le (spectralState_ramp_bddBelow σ ω x t') n
    have h2 : spectralState σ ω x (ramp t' (1 / ((n : ℝ) + 1))) ≤
        spectralState σ ω x (fun s => ramp t (1 / ((n : ℝ) + 1)) s + ((n : ℝ) + 1) * (t' - t)) := by
      refine spectralState_mono σ ω x (continuous_ramp t' _).continuousOn
        ((continuous_ramp t _).add continuous_const).continuousOn fun s _ => ?_
      have hr := ramp_shift_le (s := s) (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1)) htt'
      simpa only [one_div, div_inv_eq_mul, mul_comm] using hr
    rw [spectralState_add σ ω x (continuous_ramp t _).continuousOn continuousOn_const,
      spectralState_const] at h2
    exact le_trans h1 h2
  have hterm : ((n : ℝ) + 1) * (t' - t) < δ / 2 := by
    calc ((n : ℝ) + 1) * (t' - t) < ((n : ℝ) + 1) * η :=
          mul_lt_mul_of_pos_left ht'_lt (by positivity)
      _ = δ / 2 := by dsimp only [η]; field_simp [(show (0 : ℝ) < (n : ℝ) + 1 by positivity).ne']
  rw [Real.dist_eq, abs_of_nonneg (by linarith)]
  linarith

/-- Exact Stieltjes cumulative distribution function of the local spectral measure at site `x`. -/
def spectralCDF (σ : ℝ) (ω : Config3D) (x : Site3D) : StieltjesFunction ℝ where
  toFun := spectralCDFFun σ ω x
  mono' := spectralCDFFun_mono σ ω x
  right_continuous' := spectralCDFFun_right_continuous σ ω x

/-- Exact Borel spectral probability measure `μ_{σ,ω,x}` constructed via Stieltjes CDF (no Riesz–Markov). -/
def spectralMeasure (σ : ℝ) (ω : Config3D) (x : Site3D) : Measure ℝ :=
  (spectralCDF σ ω x).measure

lemma spectralCDF_eq_zero_of_lt (σ : ℝ) (ω : Config3D) (x : Site3D) {t : ℝ}
    (ht : t < -(6 + |σ|)) : spectralCDF σ ω x t = 0 := by
  change spectralCDFFun σ ω x t = 0
  apply le_antisymm
  · obtain ⟨n, hn⟩ := exists_nat_one_div_lt (show 0 < -(6 + |σ|) - t by linarith)
    calc spectralCDFFun σ ω x t
        ≤ spectralState σ ω x (ramp t (1 / ((n : ℝ) + 1))) :=
          ciInf_le (spectralState_ramp_bddBelow σ ω x t) n
      _ = spectralState σ ω x (fun _ => 0) := by
          unfold spectralState
          have hcfc : cfc (ramp t (1 / ((n : ℝ) + 1))) (ham3D σ ω) =
              cfc (fun _ : ℝ => (0 : ℝ)) (ham3D σ ω) := by
            refine cfc_congr fun s hs => ?_
            have hs_ge : -(6 + |σ|) ≤ s := (spectrum_ham3D_subset σ ω hs).1
            exact ramp_eq_zero_of_le (by positivity) (by linarith)
          rw [hcfc]
      _ = 0 := spectralState_zero σ ω x
  · exact le_ciInf fun n => spectralState_ramp_nonneg σ ω x t _

lemma spectralCDF_eq_one_of_le (σ : ℝ) (ω : Config3D) (x : Site3D) {t : ℝ}
    (ht : 6 + |σ| ≤ t) : spectralCDF σ ω x t = 1 := by
  change spectralCDFFun σ ω x t = 1
  have hall : ∀ n : ℕ, spectralState σ ω x (ramp t (1 / ((n : ℝ) + 1))) = 1 := by
    intro n
    have heq : spectralState σ ω x (ramp t (1 / ((n : ℝ) + 1))) =
        spectralState σ ω x (fun _ => 1) := by
      unfold spectralState
      have hcfc : cfc (ramp t (1 / ((n : ℝ) + 1))) (ham3D σ ω) =
          cfc (fun _ : ℝ => (1 : ℝ)) (ham3D σ ω) := by
        refine cfc_congr fun s hs => ?_
        have hs_le : s ≤ 6 + |σ| := (spectrum_ham3D_subset σ ω hs).2
        exact ramp_eq_one_of_le (by positivity) (le_trans hs_le ht)
      rw [hcfc]
    rw [heq, spectralState_const]
  simp only [spectralCDFFun, hall, ciInf_const]

lemma tendsto_spectralCDF_atBot (σ : ℝ) (ω : Config3D) (x : Site3D) :
    Tendsto (spectralCDF σ ω x) atBot (𝓝 0) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Filter.Iio_mem_atBot (-(6 + |σ|))] with t ht
  exact (spectralCDF_eq_zero_of_lt σ ω x ht).symm

lemma tendsto_spectralCDF_atTop (σ : ℝ) (ω : Config3D) (x : Site3D) :
    Tendsto (spectralCDF σ ω x) atTop (𝓝 1) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Filter.Ici_mem_atTop (6 + |σ|)] with t ht
  exact (spectralCDF_eq_one_of_le σ ω x ht).symm

instance isProbabilityMeasure_spectralMeasure (σ : ℝ) (ω : Config3D) (x : Site3D) :
    IsProbabilityMeasure (spectralMeasure σ ω x) :=
  (spectralCDF σ ω x).isProbabilityMeasure
    (tendsto_spectralCDF_atBot σ ω x) (tendsto_spectralCDF_atTop σ ω x)

lemma spectralMeasure_Iio_eq_zero (σ : ℝ) (ω : Config3D) (x : Site3D) :
    spectralMeasure σ ω x (Set.Iio (-(6 + |σ|))) = 0 := by
  rw [spectralMeasure, (spectralCDF σ ω x).measure_Iio (tendsto_spectralCDF_atBot σ ω x)]
  have hll : Function.leftLim (spectralCDF σ ω x) (-(6 + |σ|)) = 0 := by
    refine tendsto_nhds_unique ((spectralCDF σ ω x).mono.tendsto_leftLim _) ?_
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : t < -(6 + |σ|))
    exact (spectralCDF_eq_zero_of_lt σ ω x ht).symm
  rw [hll]
  simp

lemma spectralMeasure_Ioi_eq_zero (σ : ℝ) (ω : Config3D) (x : Site3D) :
    spectralMeasure σ ω x (Set.Ioi (6 + |σ|)) = 0 := by
  rw [spectralMeasure, (spectralCDF σ ω x).measure_Ioi (tendsto_spectralCDF_atTop σ ω x),
    spectralCDF_eq_one_of_le σ ω x le_rfl]
  simp

/-- The spectral measure is supported inside `[-(6 + |σ|), 6 + |σ|]`. -/
lemma spectralMeasure_compl_Icc_eq_zero (σ : ℝ) (ω : Config3D) (x : Site3D) :
    spectralMeasure σ ω x (Set.Icc (-(6 + |σ|)) (6 + |σ|))ᶜ = 0 := by
  have hcov : (Set.Icc (-(6 + |σ|)) (6 + |σ|))ᶜ =
      Set.Iio (-(6 + |σ|)) ∪ Set.Ioi (6 + |σ|) := by
    ext t
    simp only [Set.mem_compl_iff, Set.mem_Icc, Set.mem_union, Set.mem_Iio, Set.mem_Ioi,
      not_and_or, not_le]
  rw [hcov]
  exact nonpos_iff_eq_zero.mp <| le_trans (measure_union_le _ _)
    (by rw [spectralMeasure_Iio_eq_zero, spectralMeasure_Ioi_eq_zero, add_zero])

/-- Exact functional calculus integral identity for every continuous real function `f : ℝ → ℝ`:
`∫ t, f t ∂(spectralMeasure σ ω x) = (⟪siteBasis x, cfc f (ham3D σ ω) (siteBasis x)⟫_ℂ).re`. -/
theorem integral_spectralMeasure_real (σ : ℝ) (ω : Config3D) (x : Site3D) {f : ℝ → ℝ}
    (hf : Continuous f) :
    ∫ t, f t ∂(spectralMeasure σ ω x) = spectralState σ ω x f := by
  let M : ℝ := 6 + |σ|
  have hM_nn : 0 ≤ M := by positivity
  let μ := spectralMeasure σ ω x
  have hμ_supp : μ (Set.Icc (-M) M)ᶜ = 0 := spectralMeasure_compl_Icc_eq_zero σ ω x
  suffices hε : ∀ δ : ℝ, 0 < δ → |∫ t, f t ∂μ - spectralState σ ω x f| ≤ 2 * δ by
    by_contra hne
    have hpos : 0 < |∫ t, f t ∂μ - spectralState σ ω x f| := abs_pos.mpr (sub_ne_zero.mpr hne)
    linarith [hε (|∫ t, f t ∂μ - spectralState σ ω x f| / 4) (by linarith)]
  intro δ hδ
  obtain ⟨η, hη, hη_prop⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hf.continuousOn :
      UniformContinuousOn f (Set.Icc (-(M + 2)) (M + 2))) δ hδ
  let Llen : ℝ := 2 * (M + 1)
  have hLlen : 0 < Llen := by dsimp only [Llen]; linarith
  obtain ⟨N0, hN0⟩ := exists_nat_gt (2 * Llen / min η 1)
  let N : ℕ := max N0 1
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_right N0 1)
  let h : ℝ := Llen / (N : ℝ)
  have hh_pos : 0 < h := div_pos hLlen hN_pos
  have h2h_lt : 2 * h < min η 1 := by
    have hN_gt : 2 * Llen / min η 1 < (N : ℝ) := lt_of_lt_of_le hN0 (by exact_mod_cast le_max_left N0 1)
    rw [div_lt_iff₀ (lt_min hη zero_lt_one)] at hN_gt
    dsimp only [h]; rw [show 2 * (Llen / (N : ℝ)) = (2 * Llen) / (N : ℝ) by ring, div_lt_iff₀ hN_pos]; linarith
  have h2h_lt_η : 2 * h < η := lt_of_lt_of_le h2h_lt (min_le_left _ _)
  have hh_le_half : h ≤ 1 / 2 := by linarith [lt_of_lt_of_le h2h_lt (min_le_right _ _)]
  let a : ℕ → ℝ := fun k => -(M + 1) + (k : ℝ) * h
  have ha0 : a 0 = -(M + 1) := by simp [a]
  have haN : a N = M + 1 := by dsimp only [a, h, Llen]; field_simp [hN_pos.ne']; ring
  have ha_step : ∀ k : ℕ, a (k + 1) = a k + h := fun k => by dsimp only [a]; push_cast; ring
  have ha_mono : ∀ k : ℕ, a k ≤ a (k + 1) := fun k => by rw [ha_step]; linarith
  have ha_in : ∀ k ≤ N, a k ∈ Set.Icc (-(M + 2)) (M + 2) := fun k hk => by
    have hNh : (N : ℝ) * h = 2 * (M + 1) := by dsimp only [h, Llen]; field_simp [hN_pos.ne']
    have h1 : (0 : ℝ) ≤ (k : ℝ) * h := mul_nonneg (Nat.cast_nonneg k) hh_pos.le
    have h2 : (k : ℝ) * h ≤ (N : ℝ) * h := mul_le_mul_of_nonneg_right (by exact_mod_cast hk) hh_pos.le
    exact ⟨by dsimp only [a]; linarith, by dsimp only [a]; linarith⟩
  let rSum : ℝ := ∑ k ∈ Finset.range N,
    f (a (k + 1)) * (spectralCDF σ ω x (a (k + 1)) - spectralCDF σ ω x (a k))
  -- Part 1: Compare spectralState f with Riemann sum rSum
  have hstate_diff : |spectralState σ ω x f - rSum| ≤ δ := by
    let approxState : ℕ → ℝ := fun m => ∑ k ∈ Finset.range N,
      f (a (k + 1)) * (spectralState σ ω x (ramp (a (k + 1)) (1 / ((m : ℝ) + 1))) -
        spectralState σ ω x (ramp (a k) (1 / ((m : ℝ) + 1))))
    have htend : Tendsto approxState atTop (𝓝 rSum) :=
      tendsto_finsetSum _ fun k _ => tendsto_const_nhds.mul
        ((tendsto_spectralState_ramp σ ω x (a (k + 1))).sub (tendsto_spectralState_ramp σ ω x (a k)))
    obtain ⟨m0, hm0⟩ := exists_nat_one_div_lt hh_pos
    refine le_of_tendsto (tendsto_const_nhds.sub htend).abs (Filter.eventually_atTop.mpr ⟨m0, fun m hm => ?_⟩)
    let ε : ℝ := 1 / ((m : ℝ) + 1)
    have hε_pos : 0 < ε := by positivity
    have hε_lt_h : ε < h := lt_of_le_of_lt
      (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hm 1)) hm0
    let g_m : ℝ → ℝ := fun s => ∑ k ∈ Finset.range N, f (a (k + 1)) * (ramp (a (k + 1)) ε s - ramp (a k) ε s)
    have hg_cont : Continuous g_m :=
      continuous_finsetSum _ fun k _ => continuous_const.mul ((continuous_ramp _ _).sub (continuous_ramp _ _))
    have hgm_state : spectralState σ ω x g_m = approxState m := by
      dsimp only [g_m, approxState]
      rw [spectralState_finset_sum (Finset.range N) σ ω x
        (fun k s => f (a (k + 1)) * (ramp (a (k + 1)) ε s - ramp (a k) ε s))
        (fun k _ => (continuous_const.mul ((continuous_ramp _ _).sub (continuous_ramp _ _))).continuousOn)]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [spectralState_smul σ ω x (f (a (k + 1))) (f := fun s => ramp (a (k + 1)) ε s - ramp (a k) ε s)
          ((continuous_ramp _ _).sub (continuous_ramp _ _)).continuousOn,
        spectralState_sub σ ω x (continuous_ramp _ _).continuousOn (continuous_ramp _ _).continuousOn]
    rw [← hgm_state, ← spectralState_sub σ ω x hf.continuousOn hg_cont.continuousOn]
    refine abs_spectralState_le σ ω x hδ.le fun s hs => ?_
    have hsIcc : s ∈ Set.Icc (-M) M := spectrum_ham3D_subset σ ω hs
    have hsum_one : ∑ k ∈ Finset.range N, (ramp (a (k + 1)) ε s - ramp (a k) ε s) = 1 := by
      rw [Finset.sum_range_sub (fun k => ramp (a k) ε s) N, haN, ha0,
        ramp_eq_one_of_le hε_pos (by linarith [hsIcc.2]),
        ramp_eq_zero_of_le hε_pos (by linarith [hsIcc.1])]; ring
    have hdiff_eq : f s - g_m s =
        ∑ k ∈ Finset.range N, (f s - f (a (k + 1))) * (ramp (a (k + 1)) ε s - ramp (a k) ε s) := by
      dsimp only [g_m]
      conv_lhs => rw [show f s = f s * ∑ k ∈ Finset.range N, (ramp (a (k + 1)) ε s - ramp (a k) ε s) by rw [hsum_one, mul_one]]
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun k _ => by ring
    rw [hdiff_eq]
    calc |∑ k ∈ Finset.range N, (f s - f (a (k + 1))) * (ramp (a (k + 1)) ε s - ramp (a k) ε s)|
        ≤ ∑ k ∈ Finset.range N, |(f s - f (a (k + 1))) * (ramp (a (k + 1)) ε s - ramp (a k) ε s)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ Finset.range N, δ * (ramp (a (k + 1)) ε s - ramp (a k) ε s) :=
          Finset.sum_le_sum fun k hk => by
            have hk_lt : k < N := Finset.mem_range.mp hk
            have hw_nn : 0 ≤ ramp (a (k + 1)) ε s - ramp (a k) ε s :=
              sub_nonneg.mpr (ramp_mono_left hε_pos (ha_mono k))
            rw [abs_mul, abs_of_nonneg hw_nn]
            by_cases hw0 : ramp (a (k + 1)) ε s - ramp (a k) ε s = 0
            · rw [hw0, mul_zero, mul_zero]
            · have hs_gt : a k < s := by
                by_contra hle; push Not at hle
                exact hw0 (by linarith [ramp_eq_one_of_le hε_pos hle,
                  ramp_eq_one_of_le hε_pos (le_trans hle (ha_mono k))])
              have hs_lt : s < a (k + 1) + ε := by
                by_contra hge; push Not at hge
                exact hw0 (by linarith [ramp_eq_zero_of_le (t := a (k + 1)) (s := s) hε_pos hge,
                  ramp_eq_zero_of_le (t := a k) (s := s) hε_pos (by linarith [ha_mono k])])
              have hdist : dist s (a (k + 1)) < η := by
                rw [Real.dist_eq, abs_lt]; constructor <;> linarith [ha_step k]
              have hf_close : |f s - f (a (k + 1))| < δ := by
                simpa only [Real.dist_eq] using hη_prop s ⟨by linarith [hsIcc.1], by linarith [hsIcc.2]⟩
                  (a (k + 1)) (ha_in (k + 1) hk_lt) hdist
              exact mul_le_mul_of_nonneg_right hf_close.le hw_nn
      _ = δ := by rw [← Finset.mul_sum, hsum_one, mul_one]
  -- Part 2: Compare ∫ f dμ with the same Riemann sum rSum
  have hint_diff : |∫ t, f t ∂μ - rSum| ≤ δ := by
    have hIcc_sub : Set.Icc (-M) M ⊆ Set.Ioc (a 0) (a N) := fun s hs => by
      rw [ha0, haN]; exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hres_eq : μ.restrict (Set.Ioc (a 0) (a N)) = μ :=
      Measure.restrict_eq_self_of_ae_mem (by
        rw [ae_iff]; exact nonpos_iff_eq_zero.mp (le_trans (measure_mono (Set.compl_subset_compl.mpr hIcc_sub)) (le_of_eq hμ_supp)))
    have hpart_union : ∀ n : ℕ, Set.Ioc (a 0) (a n) = ⋃ k ∈ Finset.range n, Set.Ioc (a k) (a (k + 1)) := by
      intro n; induction n with
      | zero => simp
      | succ n ih =>
        rw [Finset.range_add_one, Finset.set_biUnion_insert, Set.union_comm, ← ih]
        exact (Set.Ioc_union_Ioc_eq_Ioc (by dsimp only [a]; linarith [mul_nonneg (Nat.cast_nonneg n) hh_pos.le])
          (ha_mono n)).symm
    have hpair : Set.PairwiseDisjoint (Finset.range N : Set ℕ) (fun k => Set.Ioc (a k) (a (k + 1))) := by
      intro i _ j _ hij
      rw [Function.onFun, Set.disjoint_left]; intro s hsi hsj
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · have : ((i + 1 : ℕ) : ℝ) ≤ (j : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
        dsimp only [a] at hsi hsj; nlinarith [hsi.2, hsj.1]
      · have : ((j + 1 : ℕ) : ℝ) ≤ (i : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hgt
        dsimp only [a] at hsi hsj; nlinarith [hsj.2, hsi.1]
    have hint_sum : ∫ t, f t ∂μ = ∑ k ∈ Finset.range N, ∫ t in Set.Ioc (a k) (a (k + 1)), f t ∂μ := by
      conv_lhs => rw [← hres_eq]
      rw [hpart_union N]
      exact MeasureTheory.integral_biUnion_finset (Finset.range N) (fun _ _ => measurableSet_Ioc) hpair
        (fun _ _ => (hf.continuousOn.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self)
    have hrSum_eq : rSum = ∑ k ∈ Finset.range N, ∫ _ in Set.Ioc (a k) (a (k + 1)), f (a (k + 1)) ∂μ :=
      Finset.sum_congr rfl fun k _ => by
        rw [setIntegral_const, smul_eq_mul, mul_comm, Measure.real]
        congr 1; change _ = ((spectralCDF σ ω x).measure (Set.Ioc (a k) (a (k + 1)))).toReal
        rw [(spectralCDF σ ω x).measure_Ioc, ENNReal.toReal_ofReal (sub_nonneg.mpr ((spectralCDF σ ω x).mono (ha_mono k)))]
    rw [hint_sum, hrSum_eq, ← Finset.sum_sub_distrib]
    calc |∑ k ∈ Finset.range N, ((∫ t in Set.Ioc (a k) (a (k + 1)), f t ∂μ) -
            ∫ _ in Set.Ioc (a k) (a (k + 1)), f (a (k + 1)) ∂μ)|
        ≤ ∑ k ∈ Finset.range N, |(∫ t in Set.Ioc (a k) (a (k + 1)), f t ∂μ) -
            ∫ _ in Set.Ioc (a k) (a (k + 1)), f (a (k + 1)) ∂μ| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ Finset.range N, δ * (μ (Set.Ioc (a k) (a (k + 1)))).toReal :=
          Finset.sum_le_sum fun k hk => by
            have hk_lt : k < N := Finset.mem_range.mp hk
            have hint1 : IntegrableOn f (Set.Ioc (a k) (a (k + 1))) μ :=
              (hf.continuousOn.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
            have hint2 : IntegrableOn (fun _ => f (a (k + 1))) (Set.Ioc (a k) (a (k + 1))) μ :=
              integrableOn_const (measure_ne_top μ _)
            rw [← integral_sub hint1 hint2]
            calc |∫ t in Set.Ioc (a k) (a (k + 1)), (f t - f (a (k + 1))) ∂μ|
                ≤ ∫ t in Set.Ioc (a k) (a (k + 1)), |f t - f (a (k + 1))| ∂μ := by
                  simpa only [Real.norm_eq_abs] using
                    MeasureTheory.norm_integral_le_integral_norm (f := fun t => f t - f (a (k + 1)))
              _ ≤ ∫ _ in Set.Ioc (a k) (a (k + 1)), δ ∂μ :=
                  setIntegral_mono_on (hint1.sub hint2).abs (integrableOn_const (measure_ne_top μ _))
                    measurableSet_Ioc fun s hs => by
                      have hdist : dist s (a (k + 1)) < η := by
                        rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hs.1, hs.2, ha_step k]
                      have hsk : s ∈ Set.Icc (-(M + 2)) (M + 2) :=
                        ⟨by linarith [(ha_in k hk_lt.le).1, hs.1], by linarith [(ha_in (k + 1) hk_lt).2, hs.2]⟩
                      have hf_lt : |f s - f (a (k + 1))| < δ := by
                        simpa only [Real.dist_eq] using hη_prop s hsk (a (k + 1)) (ha_in (k + 1) hk_lt) hdist
                      exact hf_lt.le
              _ = δ * (μ (Set.Ioc (a k) (a (k + 1)))).toReal := by
                  rw [setIntegral_const, smul_eq_mul, mul_comm, Measure.real]
      _ = δ * (μ (Set.Ioc (a 0) (a N))).toReal := by
          rw [← Finset.mul_sum, hpart_union N, measure_biUnion_finset hpair (fun _ _ => measurableSet_Ioc),
            ENNReal.toReal_sum (fun _ _ => measure_ne_top μ _)]
      _ ≤ δ := by
          have hle1 : (μ (Set.Ioc (a 0) (a N))).toReal ≤ 1 :=
            ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using (measure_mono (Set.subset_univ _) : μ _ ≤ μ Set.univ).trans_eq measure_univ)
          nlinarith
  have htri := abs_sub (∫ t, f t ∂μ - rSum) (spectralState σ ω x f - rSum)
  rw [show (∫ t, f t ∂μ - rSum) - (spectralState σ ω x f - rSum) = ∫ t, f t ∂μ - spectralState σ ω x f by ring] at htri
  linarith

/-- Exact complex functional calculus integral identity for every continuous `g : ℝ → ℂ`:
`∫ t, g t ∂(spectralMeasure σ ω x) = ⟪siteBasis x, cfcC g (ham3D σ ω) (siteBasis x)⟫_ℂ`. -/
theorem integral_spectralMeasure_complex (σ : ℝ) (ω : Config3D) (x : Site3D) {g : ℝ → ℂ}
    (hg : Continuous g) :
    ∫ t, g t ∂(spectralMeasure σ ω x) =
      ⟪siteBasis x, cfcC g (ham3D σ ω) (siteBasis x)⟫_ℂ := by
  let μ := spectralMeasure σ ω x
  have hres_eq : μ.restrict (Set.Icc (-(6 + |σ|)) (6 + |σ|)) = μ :=
    Measure.restrict_eq_self_of_ae_mem (by rw [ae_iff]; exact spectralMeasure_compl_Icc_eq_zero σ ω x)
  have hg_int : Integrable g μ := by
    have h1 : IntegrableOn g (Set.Icc (-(6 + |σ|)) (6 + |σ|)) μ := hg.continuousOn.integrableOn_Icc
    unfold IntegrableOn at h1; rwa [hres_eq] at h1
  have hre : (∫ t, g t ∂μ).re = spectralState σ ω x (fun t => (g t).re) := by
    rw [← integral_spectralMeasure_real σ ω x (f := fun t => (g t).re) (Complex.continuous_re.comp hg)]
    exact (Complex.reCLM.integral_comp_comm hg_int).symm
  have him : (∫ t, g t ∂μ).im = spectralState σ ω x (fun t => (g t).im) := by
    rw [← integral_spectralMeasure_real σ ω x (f := fun t => (g t).im) (Complex.continuous_im.comp hg)]
    exact (Complex.imCLM.integral_comp_comm hg_int).symm
  have happ : cfcC g (ham3D σ ω) (siteBasis x) =
      cfc (fun t => (g t).re) (ham3D σ ω) (siteBasis x) + Complex.I • cfc (fun t => (g t).im) (ham3D σ ω) (siteBasis x) := rfl
  apply Complex.ext
  · rw [hre, happ, inner_add_right, inner_smul_right, Complex.add_re, Complex.mul_re,
      Complex.I_re, Complex.I_im, inner_cfc_im_eq_zero]; unfold spectralState; ring
  · rw [him, happ, inner_add_right, inner_smul_right, Complex.add_im, Complex.mul_im,
      Complex.I_re, Complex.I_im, inner_cfc_im_eq_zero]; unfold spectralState; ring

/-- **Exact Stieltjes / Poisson Identity:** for `0 < t`,
`Im ⟪e_x, resolvent3D σ ω (E + I * t) e_x⟫ = ∫ y, t / ((y - E)^2 + t^2) ∂(spectralMeasure σ ω x)`. -/
theorem im_resolvent3D_eq_poisson_integral (σ : ℝ) (ω : Config3D) (x : Site3D)
    (E : ℝ) {t : ℝ} (ht : 0 < t) :
    (⟪siteBasis x, resolvent3D σ ω ((E : ℂ) + Complex.I * (t : ℂ)) (siteBasis x)⟫_ℂ).im =
      ∫ y, t / ((y - E) ^ 2 + t ^ 2) ∂(spectralMeasure σ ω x) := by
  let z : ℂ := (E : ℂ) + Complex.I * (t : ℂ)
  have hzim : z.im = t := by simp [z]
  have hg_cont : Continuous (fun y : ℝ => ((y : ℂ) - z)⁻¹) :=
    (Complex.continuous_ofReal.sub continuous_const).inv₀ (complex_ofReal_sub_ne_zero (by rw [hzim]; exact ht.ne'))
  have hInt : Integrable (fun y : ℝ => ((y : ℂ) - z)⁻¹) (spectralMeasure σ ω x) :=
    Integrable.of_bound hg_cont.aestronglyMeasurable t⁻¹ (ae_of_all _ fun y => by
      rw [norm_inv]; refine inv_anti₀ ht ?_
      calc t = |((y : ℂ) - z).im| := by simp [hzim, abs_of_pos ht]
        _ ≤ ‖(y : ℂ) - z‖ := Complex.abs_im_le_norm _)
  change (⟪siteBasis x, cfcC (fun y : ℝ => ((y : ℂ) - z)⁻¹) (ham3D σ ω) (siteBasis x)⟫_ℂ).im = _
  rw [← integral_spectralMeasure_complex σ ω x hg_cont]
  change Complex.imCLM (∫ y, ((y : ℂ) - z)⁻¹ ∂(spectralMeasure σ ω x)) = _
  rw [← Complex.imCLM.integral_comp_comm hInt]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  change (((y : ℂ) - z)⁻¹).im = _
  rw [Complex.inv_im, Complex.normSq_apply, show ((y : ℂ) - z).re = y - E by simp [z],
    show ((y : ℂ) - z).im = -t by simp [z]]; ring

private lemma hilb3D_finset_sum_apply {ι : Type*} (s : Finset ι) (f : ι → Hilb3D) (y : Site3D) :
    ((∑ i ∈ s, f i : Hilb3D) : Site3D → ℂ) y = ∑ i ∈ s, (f i : Site3D → ℂ) y := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, lp.coeFn_add, Pi.add_apply, ih]

private lemma hilb3D_basis_sum_norm_sq {ι : Type*} (s : Finset ι) (f : ι → Site3D)
    (hf : Function.Injective f) (c : ι → ℂ) :
    ‖∑ i ∈ s, c i • siteBasis (f i)‖ ^ 2 = ∑ i ∈ s, ‖c i‖ ^ 2 := by
  classical
  have hinner : ⟪∑ i ∈ s, c i • siteBasis (f i), ∑ j ∈ s, c j • siteBasis (f j)⟫_ℂ =
      ∑ i ∈ s, ((‖c i‖ ^ 2 : ℝ) : ℂ) := by
    rw [sum_inner]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [inner_smul_left, inner_sum, Finset.sum_eq_single i]
    · rw [inner_smul_right, inner_self_eq_ofReal_norm_sq, norm_siteBasis]; simp [Complex.conj_mul']
    · intro j _ hji
      rw [inner_smul_right, inner_siteBasis_eq, siteBasis_apply,
        ite_eq_right (fun h => hji (hf h).symm), mul_zero]
    · intro hi'; exact absurd hi hi'
  have hre := congrArg Complex.re hinner
  rwa [inner_self_eq_ofReal_norm_sq, Complex.ofReal_re, ← Complex.ofReal_sum, Complex.ofReal_re] at hre

private lemma hilb3D_siteBasis_sum_norm_sq (s : Finset Site3D) (c : Site3D → ℂ) :
    ‖∑ y ∈ s, c y • siteBasis y‖ ^ 2 = ∑ y ∈ s, ‖c y‖ ^ 2 :=
  hilb3D_basis_sum_norm_sq s id Function.injective_id c

/-- **Spectral Lower Bound for Finitely Supported Vectors:**
if `ψ` is supported on `Q : Finset Site3D` and every site `x ∈ Q` has zero spectral mass in
`(E₀ - r, E₀ + r)`, then `r^2 * ‖ψ‖^2 ≤ ‖(ham3D σ ω - E₀ • 1) ψ‖^2`. -/
theorem norm_ham3D_sub_smul_sq_ge (σ : ℝ) (ω : Config3D) (Q : Finset Site3D)
    (ψ : Hilb3D) (hsupp : ∀ y : Site3D, y ∉ Q → ψ y = 0) (E₀ : ℝ) {r : ℝ} (hr : 0 < r)
    (hzero : ∀ x ∈ Q, spectralMeasure σ ω x (Set.Ioo (E₀ - r) (E₀ + r)) = 0) :
    r ^ 2 * ‖ψ‖ ^ 2 ≤ ‖(ham3D σ ω - (E₀ : ℂ) • 1) ψ‖ ^ 2 := by
  have hT := isSelfAdjoint_ham3D σ ω
  have hψ_sum : ψ = ∑ x ∈ Q, (ψ x) • siteBasis x := by
    ext y; rw [hilb3D_finset_sum_apply]
    simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, siteBasis_apply, mul_ite, mul_one, mul_zero]
    by_cases hy : y ∈ Q
    · rw [Finset.sum_eq_single y (fun _ _ h => by simp [Ne.symm h]) (fun h => absurd hy h)]; simp
    · rw [hsupp y hy]; exact (Finset.sum_eq_zero fun x hx => by simp [show y ≠ x from fun h => hy (h ▸ hx)]).symm
  suffices hsub : ∀ r' : ℝ, 0 < r' → r' < r →
      r' ^ 2 * ‖ψ‖ ^ 2 ≤ ‖(ham3D σ ω - (E₀ : ℂ) • 1) ψ‖ ^ 2 by
    by_contra hlt; push Not at hlt
    by_cases hψ0 : ‖ψ‖ = 0
    · rw [hψ0] at hlt; nlinarith [sq_nonneg ‖(ham3D σ ω - (E₀ : ℂ) • 1) ψ‖]
    have hψpos : 0 < ‖ψ‖ ^ 2 := sq_pos_of_ne_zero hψ0
    let s := Real.sqrt (‖(ham3D σ ω - (E₀ : ℂ) • 1) ψ‖ ^ 2 / ‖ψ‖ ^ 2)
    have hs_lt : s < r := by
      have : s ^ 2 < r ^ 2 := by rw [Real.sq_sqrt (by positivity)]; exact (div_lt_iff₀ hψpos).mpr hlt
      nlinarith [Real.sqrt_nonneg (‖(ham3D σ ω - (E₀ : ℂ) • 1) ψ‖ ^ 2 / ‖ψ‖ ^ 2)]
    let r' : ℝ := (s + r) / 2
    have hs_lt_r' : s < r' := by dsimp only [r']; linarith
    have hsq_lt : s ^ 2 < r' ^ 2 := by nlinarith [Real.sqrt_nonneg (‖(ham3D σ ω - (E₀ : ℂ) • 1) ψ‖ ^ 2 / ‖ψ‖ ^ 2)]
    rw [Real.sq_sqrt (by positivity), div_lt_iff₀ hψpos] at hsq_lt
    linarith [hsub r' (by dsimp only [r']; linarith [Real.sqrt_nonneg (‖(ham3D σ ω - (E₀ : ℂ) • 1) ψ‖ ^ 2 / ‖ψ‖ ^ 2)])
      (by dsimp only [r']; linarith)]
  intro r' hr' hr'lt
  let δ : ℝ := r - r'
  have hδ : 0 < δ := by dsimp only [δ]; linarith
  let φ : ℝ → ℝ := fun t => max 0 (min 1 (1 - (|t - E₀| - r') / δ))
  have hφ_cont : Continuous φ :=
    continuous_const.max (continuous_const.min
      (continuous_const.sub ((((continuous_id.sub continuous_const).abs).sub continuous_const).div_const δ)))
  have hφ_one : ∀ t, |t - E₀| ≤ r' → φ t = 1 := fun t ht => by
    dsimp only [φ]
    rw [min_eq_left (by linarith [div_nonpos_of_nonpos_of_nonneg (by linarith : |t - E₀| - r' ≤ 0) hδ.le]),
      max_eq_right zero_le_one]
  have hφ_zero : ∀ t, r ≤ |t - E₀| → φ t = 0 := fun t ht => by
    dsimp only [φ]
    have h1 : 1 - (|t - E₀| - r') / δ ≤ 0 := by
      have : 1 ≤ (|t - E₀| - r') / δ := (one_le_div hδ).mpr (by dsimp only [δ]; linarith)
      linarith
    rw [min_eq_right (le_trans h1 zero_le_one), max_eq_left h1]
  have hφ_basis : ∀ x ∈ Q, cfc φ (ham3D σ ω) (siteBasis x) = 0 := fun x hx => by
    have hsq : ‖cfc φ (ham3D σ ω) (siteBasis x)‖ ^ 2 = 0 := by
      have h1 : ‖cfc φ (ham3D σ ω) (siteBasis x)‖ ^ 2 = spectralState σ ω x (fun t => φ t * φ t) := by
        unfold spectralState
        rw [cfc_mul φ φ (ham3D σ ω) hφ_cont.continuousOn hφ_cont.continuousOn]
        have h2 : ⟪siteBasis x, (cfc φ (ham3D σ ω) * cfc φ (ham3D σ ω)) (siteBasis x)⟫_ℂ =
            ⟪cfc φ (ham3D σ ω) (siteBasis x), cfc φ (ham3D σ ω) (siteBasis x)⟫_ℂ := by
          change ⟪siteBasis x, cfc φ (ham3D σ ω) (cfc φ (ham3D σ ω) (siteBasis x))⟫_ℂ = _
          rw [← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint,
            (cfc_predicate φ (ham3D σ ω)).star_eq]
        rw [h2, inner_self_eq_ofReal_norm_sq, Complex.ofReal_re]
      rw [h1, ← integral_spectralMeasure_real σ ω x (f := fun t => φ t * φ t) (hφ_cont.mul hφ_cont)]
      refine integral_eq_zero_of_ae ?_
      have hae : ∀ᵐ t ∂(spectralMeasure σ ω x), t ∉ Set.Ioo (E₀ - r) (E₀ + r) := by
        rw [ae_iff]
        have heq : {a : ℝ | ¬a ∉ Set.Ioo (E₀ - r) (E₀ + r)} = Set.Ioo (E₀ - r) (E₀ + r) := by ext t; simp
        rw [heq]; exact hzero x hx
      filter_upwards [hae] with t ht
      have hge : r ≤ |t - E₀| := by
        by_contra hlt; push Not at hlt; rw [abs_lt] at hlt; exact ht ⟨by linarith, by linarith⟩
      simp [hφ_zero t hge]
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)
  have hφ_ψ : cfc φ (ham3D σ ω) ψ = 0 := by
    rw [hψ_sum, map_sum]; exact Finset.sum_eq_zero fun x hx => by rw [map_smul, hφ_basis x hx, smul_zero]
  have hone_sub : cfc (fun t => 1 - φ t) (ham3D σ ω) ψ = ψ := by
    rw [cfc_sub (fun _ => (1 : ℝ)) φ (ham3D σ ω) continuousOn_const hφ_cont.continuousOn,
      cfc_const (1 : ℝ) (ham3D σ ω) hT, map_one]
    change ψ - cfc φ (ham3D σ ω) ψ = ψ; rw [hφ_ψ, sub_zero]
  have hmono := inner_cfc_mono hT (f := fun t => r' ^ 2 * (1 - φ t) ^ 2) (g := fun t => (t - E₀) ^ 2)
    (continuous_const.mul ((continuous_const.sub hφ_cont).pow 2)).continuousOn
    ((continuous_id.sub continuous_const).pow 2).continuousOn
    (fun t _ => by
      by_cases hle : |t - E₀| ≤ r'
      · rw [hφ_one t hle]; simp [sq_nonneg]
      · push Not at hle
        have h1 : (1 - φ t) ^ 2 ≤ 1 := by
          have : 0 ≤ φ t := le_max_left _ _; have : φ t ≤ 1 := max_le zero_le_one (min_le_left _ _); nlinarith
        have h2 : r' ^ 2 ≤ (t - E₀) ^ 2 := by rw [← sq_abs (t - E₀)]; nlinarith
        nlinarith [sq_nonneg r']) ψ
  have hLHS : (⟪ψ, cfc (fun t => r' ^ 2 * (1 - φ t) ^ 2) (ham3D σ ω) ψ⟫_ℂ).re = r' ^ 2 * ‖ψ‖ ^ 2 := by
    have h1 : cfc (fun t => r' ^ 2 * (1 - φ t) ^ 2) (ham3D σ ω) =
        (r' ^ 2 : ℝ) • (cfc (fun t => 1 - φ t) (ham3D σ ω) * cfc (fun t => 1 - φ t) (ham3D σ ω)) := by
      rw [← cfc_mul (f := fun t => 1 - φ t) (g := fun t => 1 - φ t) (a := ham3D σ ω)
          (continuous_const.sub hφ_cont).continuousOn (continuous_const.sub hφ_cont).continuousOn,
        ← cfc_smul (r' ^ 2) (fun t => (1 - φ t) * (1 - φ t)) (ham3D σ ω)
          ((continuous_const.sub hφ_cont).mul (continuous_const.sub hφ_cont)).continuousOn]
      exact cfc_congr fun t _ => by simp [sq]
    rw [h1]
    have h2 : ((r' ^ 2 : ℝ) • (cfc (fun t => 1 - φ t) (ham3D σ ω) * cfc (fun t => 1 - φ t) (ham3D σ ω))) ψ =
        ((r' ^ 2 : ℝ) : ℂ) • ψ := by
      change (r' ^ 2 : ℝ) • (cfc (fun t => 1 - φ t) (ham3D σ ω) (cfc (fun t => 1 - φ t) (ham3D σ ω) ψ)) = _
      rw [hone_sub, hone_sub, hilb3D_real_smul]
    rw [h2, inner_smul_right, inner_self_eq_ofReal_norm_sq, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.ofReal_re]; ring
  have hRHS : (⟪ψ, cfc (fun t => (t - E₀) ^ 2) (ham3D σ ω) ψ⟫_ℂ).re = ‖(ham3D σ ω - (E₀ : ℂ) • 1) ψ‖ ^ 2 := by
    have hlin : cfc (fun t => t - E₀) (ham3D σ ω) = ham3D σ ω - (E₀ : ℂ) • 1 := by
      rw [cfc_sub (f := fun t : ℝ => t) (g := fun _ => E₀) (a := ham3D σ ω) continuousOn_id continuousOn_const,
        cfc_id' ℝ (ham3D σ ω) hT, cfc_const E₀ (ham3D σ ω) hT, Algebra.algebraMap_eq_smul_one]
      refine ContinuousLinearMap.ext fun v => ?_
      change ham3D σ ω v - E₀ • v = ham3D σ ω v - (E₀ : ℂ) • v; rw [hilb3D_real_smul]
    have hsq_cfc : cfc (fun t => (t - E₀) ^ 2) (ham3D σ ω) = (ham3D σ ω - (E₀ : ℂ) • 1) * (ham3D σ ω - (E₀ : ℂ) • 1) := by
      rw [← hlin, ← cfc_mul (f := fun t => t - E₀) (g := fun t => t - E₀) (a := ham3D σ ω)
        (continuous_id.sub continuous_const).continuousOn (continuous_id.sub continuous_const).continuousOn]
      exact cfc_congr fun t _ => sq (t - E₀)
    have hsa : IsSelfAdjoint (ham3D σ ω - (E₀ : ℂ) • 1) := hlin ▸ cfc_predicate _ _
    rw [hsq_cfc]
    have h2 : ⟪ψ, ((ham3D σ ω - (E₀ : ℂ) • 1) * (ham3D σ ω - (E₀ : ℂ) • 1)) ψ⟫_ℂ =
        ⟪(ham3D σ ω - (E₀ : ℂ) • 1) ψ, (ham3D σ ω - (E₀ : ℂ) • 1) ψ⟫_ℂ := by
      change ⟪ψ, (ham3D σ ω - (E₀ : ℂ) • 1) ((ham3D σ ω - (E₀ : ℂ) • 1) ψ)⟫_ℂ = _
      rw [← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint, hsa.star_eq]
    rw [h2, inner_self_eq_ofReal_norm_sq, Complex.ofReal_re]
  linarith

/-- Contrapositive of `norm_ham3D_sub_smul_sq_ge`: an approximate eigenfunction supported on `Q`
with residual `< r ‖ψ‖` forces strictly positive spectral mass in `(E₀ - r, E₀ + r)` at some `x ∈ Q`. -/
theorem spectralMeasure_Ioo_pos_of_approx_eigenvector (σ : ℝ) (ω : Config3D) (Q : Finset Site3D)
    (ψ : Hilb3D) (hsupp : ∀ y : Site3D, y ∉ Q → ψ y = 0) (E₀ : ℝ) {r : ℝ} (hr : 0 < r)
    (hres : ‖(ham3D σ ω - (E₀ : ℂ) • 1) ψ‖ < r * ‖ψ‖) :
    ∃ x ∈ Q, 0 < spectralMeasure σ ω x (Set.Ioo (E₀ - r) (E₀ + r)) := by
  by_contra hnone
  push Not at hnone
  have hzero : ∀ x ∈ Q, spectralMeasure σ ω x (Set.Ioo (E₀ - r) (E₀ + r)) = 0 :=
    fun x hx => nonpos_iff_eq_zero.mp (hnone x hx)
  have hge := norm_ham3D_sub_smul_sq_ge σ ω Q ψ hsupp E₀ hr hzero
  have hlt_sq : ‖(ham3D σ ω - (E₀ : ℂ) • 1) ψ‖ ^ 2 < (r * ‖ψ‖) ^ 2 :=
    pow_lt_pow_left₀ hres (norm_nonneg _) (by norm_num)
  nlinarith

/-!
## Section 3: Finite Periodic Torus `torusHam3D`, Combes–Thomas & Poisson–Vague Liminf Domination

-/

/-- Canonical projection `ℤ³ → (ℤ / Lℤ)³`. -/
def projTorus (L : ℕ) (x : Site3D) : Torus3D L :=
  fun i => (x i : ZMod L)

/-- Balanced 1D representative of `a ∈ ZMod L` in `[-⌊L/2⌋, ⌊(L-1)/2⌋]`. -/
def balRep1D (L : ℕ) (a : ZMod L) : ℤ :=
  if 2 * (a.val : ℤ) < (L : ℤ) then (a.val : ℤ) else (a.val : ℤ) - (L : ℤ)

/-- Balanced 3D representative embedding `Torus3D L → Site3D` centered around `0`. -/
def torusRep (L : ℕ) (u : Torus3D L) : Site3D :=
  fun i => balRep1D L (u i)

lemma projTorus_torusRep (L : ℕ) [NeZero L] (u : Torus3D L) :
    projTorus L (torusRep L u) = u := by
  funext i
  dsimp only [projTorus, torusRep, balRep1D]
  split_ifs
  · exact_mod_cast ZMod.natCast_zmod_val (u i)
  · push_cast
    rw [ZMod.natCast_zmod_val, ZMod.natCast_self, sub_zero]

lemma torusRep_injective (L : ℕ) [NeZero L] : Function.Injective (torusRep L) :=
  Function.LeftInverse.injective (projTorus_torusRep L)

private lemma balRep1D_intCast {L : ℕ} [NeZero L] {k : ℤ} (hk : 2 * k.natAbs < L) :
    balRep1D L (k : ZMod L) = k := by
  dsimp only [balRep1D]
  by_cases h0 : 0 ≤ k
  · have hkn : k = (k.toNat : ℤ) := (Int.toNat_of_nonneg h0).symm
    have hlt : k.toNat < L := by omega
    have hval : ((k : ZMod L).val) = k.toNat := by
      have hcast : (k : ZMod L) = (k.toNat : ZMod L) := by
        conv_lhs => rw [hkn]
        exact Int.cast_natCast k.toNat
      rw [hcast, ZMod.val_natCast_of_lt hlt]
    rw [hval, ← hkn, ite_eq_left (by omega)]
  · push Not at h0
    let m : ℕ := k.natAbs
    have hm_pos : 0 < m := Int.natAbs_pos.mpr h0.ne
    have hm_lt : 2 * m < L := hk
    have hsub : ((L - m : ℕ) : ℤ) = (L : ℤ) + k := by omega
    have hcast : (k : ZMod L) = ((L - m : ℕ) : ZMod L) := by
      calc (k : ZMod L) = (0 : ZMod L) + (k : ZMod L) := (zero_add _).symm
        _ = ((L : ℕ) : ZMod L) + (k : ZMod L) := by rw [ZMod.natCast_self]
        _ = (((L : ℤ) + k : ℤ) : ZMod L) := by rw [Int.cast_add, Int.cast_natCast]
        _ = (((L - m : ℕ) : ℤ) : ZMod L) := by rw [← hsub]
        _ = ((L - m : ℕ) : ZMod L) := Int.cast_natCast (L - m)
    have hval : ((k : ZMod L).val) = L - m := by
      rw [hcast, ZMod.val_natCast_of_lt (by omega)]
    rw [hval, ite_eq_right (by omega)]
    omega

lemma torusRep_projTorus {L : ℕ} [NeZero L] {x : Site3D} (hx : 2 * linfDist3D x 0 < L) :
    torusRep L (projTorus L x) = x := by
  have h0 : (x 0).natAbs ≤ linfDist3D x 0 := by unfold linfDist3D; simp
  have h1 : (x 1).natAbs ≤ linfDist3D x 0 := by
    unfold linfDist3D; simp only [Pi.zero_apply, sub_zero]; exact le_trans (le_max_left _ _) (le_max_right _ _)
  have h2 : (x 2).natAbs ≤ linfDist3D x 0 := by
    unfold linfDist3D; simp only [Pi.zero_apply, sub_zero]; exact le_trans (le_max_right _ _) (le_max_right _ _)
  funext i
  dsimp only [torusRep, projTorus]
  refine balRep1D_intCast ?_
  fin_cases i
  · change 2 * (x 0).natAbs < L; omega
  · change 2 * (x 1).natAbs < L; omega
  · change 2 * (x 2).natAbs < L; omega

lemma linfDist3D_symm (x y : Site3D) : linfDist3D x y = linfDist3D y x := by
  have h : ∀ a b : ℤ, (a - b).natAbs = (b - a).natAbs := fun a b => by
    rw [← Int.natAbs_neg (a - b), neg_sub]
  unfold linfDist3D
  rw [h (x 0) (y 0), h (x 1) (y 1), h (x 2) (y 2)]

lemma linfDist3D_triangle (x y z : Site3D) :
    linfDist3D x z ≤ linfDist3D x y + linfDist3D y z := by
  unfold linfDist3D
  have hcoord : ∀ i : Fin 3, (x i - z i).natAbs ≤ (x i - y i).natAbs + (y i - z i).natAbs := fun i => by
    have heq : x i - z i = (x i - y i) + (y i - z i) := by ring
    rw [heq]; exact Int.natAbs_add_le _ _
  have h0 := hcoord 0; have h1 := hcoord 1; have h2 := hcoord 2
  omega

lemma linfDist3D_sub_step_le (x : Site3D) (k : Fin 6) :
    linfDist3D (x - unitStep3D k) x ≤ 1 := by
  unfold linfDist3D
  fin_cases k <;> simp [unitStep3D]

/-- Nearest-neighbor step on the periodic torus `(ℤ / Lℤ)³`. -/
def torusStep (L : ℕ) (k : Fin 6) : Torus3D L :=
  projTorus L (unitStep3D k)

lemma torusStep_oppStep (L : ℕ) (k : Fin 6) :
    torusStep L (oppStep k) = -torusStep L k := by
  funext i
  simp [torusStep, projTorus, unitStep3D_oppStep]

/-- Periodic torus nearest-neighbor adjacency matrix. -/
def torusAdj3D (L : ℕ) : Matrix (Torus3D L) (Torus3D L) ℂ :=
  fun u v => ∑ k : Fin 6, if v = u - torusStep L k then (1 : ℂ) else 0

lemma torusAdj3D_isHermitian (L : ℕ) : (torusAdj3D L).IsHermitian := by
  ext u v
  rw [Matrix.conjTranspose_apply, torusAdj3D, torusAdj3D, star_sum]
  refine (Fintype.sum_equiv oppStep _ _ fun k => ?_).symm
  have hiff : (u = v - torusStep L (oppStep k)) ↔ (v = u - torusStep L k) := by
    rw [torusStep_oppStep, sub_neg_eq_add]
    exact ⟨fun h => by rw [h]; abel, fun h => by rw [h]; abel⟩
  by_cases h : v = u - torusStep L k
  · rw [ite_eq_left h, ite_eq_left (hiff.mpr h), star_one]
  · rw [ite_eq_right h, ite_eq_right (fun h' => h (hiff.mp h')), star_zero]

lemma torusAdj3D_mulVec (L : ℕ) [NeZero L] (φ : Torus3D L → ℂ) (u : Torus3D L) :
    (torusAdj3D L).mulVec φ u = ∑ k : Fin 6, φ (u - torusStep L k) := by
  simp only [Matrix.mulVec, dotProduct, torusAdj3D, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- Diagonal random potential restricted to the centered fundamental cube of `Torus3D L`. -/
def torusPot3D (L : ℕ) (ω : Config3D) : Matrix (Torus3D L) (Torus3D L) ℂ :=
  Matrix.diagonal (fun u => (signVal (ω (torusRep L u)) : ℂ))

lemma torusPot3D_isHermitian (L : ℕ) (ω : Config3D) : (torusPot3D L ω).IsHermitian := by
  ext u v
  by_cases huv : u = v
  · subst huv; simp [Matrix.conjTranspose_apply, torusPot3D]
  · simp [Matrix.conjTranspose_apply, torusPot3D, huv, Ne.symm huv]

/-- Periodic torus Hamiltonian `H_L = -Adj_L + σ diag(ω ∘ torusRep L)`. -/
def torusHam3D (L : ℕ) (σ : ℝ) (ω : Config3D) : Matrix (Torus3D L) (Torus3D L) ℂ :=
  -torusAdj3D L + (σ : ℂ) • torusPot3D L ω

lemma torusHam3D_isHermitian (L : ℕ) (σ : ℝ) (ω : Config3D) :
    (torusHam3D L σ ω).IsHermitian := by
  rw [torusHam3D, Matrix.IsHermitian, Matrix.conjTranspose_add, Matrix.conjTranspose_neg,
    Matrix.conjTranspose_smul, (torusAdj3D_isHermitian L).eq, (torusPot3D_isHermitian L ω).eq]
  simp

lemma torusHam3D_mulVec (L : ℕ) [NeZero L] (σ : ℝ) (ω : Config3D) (φ : Torus3D L → ℂ) (u : Torus3D L) :
    (torusHam3D L σ ω).mulVec φ u =
      -(∑ k : Fin 6, φ (u - torusStep L k)) + (σ : ℂ) * (signVal (ω (torusRep L u)) : ℂ) * φ u := by
  simp only [torusHam3D, Matrix.add_mulVec, Matrix.neg_mulVec, Matrix.smul_mulVec,
    Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, torusAdj3D_mulVec,
    torusPot3D, Matrix.mulVec_diagonal, mul_assoc]

/-- Finite-dimensional periodic torus resolvent `(H_L - z I)⁻¹`. -/
def torusRes3D (L : ℕ) [NeZero L] (σ : ℝ) (ω : Config3D) (z : ℂ) :
    Matrix (Torus3D L) (Torus3D L) ℂ :=
  (torusHam3D L σ ω - z • (1 : Matrix (Torus3D L) (Torus3D L) ℂ))⁻¹

/-- Imaginary-part quadratic identity for a Hermitian matrix shifted by `-z I`. -/
private lemma hermitian_sub_smul_im_quad {α : Type*} [Fintype α] [DecidableEq α]
    {M : Matrix α α ℂ} (hM : M.IsHermitian) (z : ℂ) (v : α → ℂ) :
    (∑ u : α, star (v u) * ((M - z • (1 : Matrix α α ℂ)).mulVec v u)).im =
      -z.im * ∑ u : α, ‖v u‖ ^ 2 := by
  have hreal : (∑ u : α, star (v u) * (M.mulVec v u)).im = 0 := by
    have hconj : star (∑ u : α, star (v u) * (M.mulVec v u)) =
        ∑ u : α, star (v u) * (M.mulVec v u) := by
      simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, star_sum, star_mul', star_star]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun w _ => ?_
      have hMw : star (M w u) = M u w := by
        simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hM.eq u) w
      rw [hMw]; ring
    exact Complex.conj_eq_iff_im.mp hconj
  have hsplit : ∑ u : α, star (v u) * ((M - z • (1 : Matrix α α ℂ)).mulVec v u) =
      (∑ u : α, star (v u) * (M.mulVec v u)) - z * ∑ u : α, ((‖v u‖ ^ 2 : ℝ) : ℂ) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun u _ => ?_
    simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul, mul_sub]
    congr 1
    have hsq : star (v u) * v u = ((‖v u‖ ^ 2 : ℝ) : ℂ) := by
      rw [RCLike.star_def, Complex.conj_mul']; simp
    calc star (v u) * (z * v u) = z * (star (v u) * v u) := by ring
      _ = z * ((‖v u‖ ^ 2 : ℝ) : ℂ) := by rw [hsq]
  rw [hsplit, Complex.sub_im, hreal, zero_sub, ← Complex.ofReal_sum, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im]
  ring

/-- `ℓ²` lower bound `|z.im|^2 ∑ ‖v‖^2 ≤ ∑ ‖(M - z I) v‖^2` for Hermitian `M`. -/
private lemma hermitian_sub_smul_l2_lower {α : Type*} [Fintype α] [DecidableEq α]
    {M : Matrix α α ℂ} (hM : M.IsHermitian) {z : ℂ} (v : α → ℂ) :
    z.im ^ 2 * (∑ u : α, ‖v u‖ ^ 2) ≤ ∑ u : α, ‖(M - z • (1 : Matrix α α ℂ)).mulVec v u‖ ^ 2 := by
  let w := (M - z • (1 : Matrix α α ℂ)).mulVec v
  have hsum_nn : 0 ≤ ∑ u : α, ‖v u‖ ^ 2 := Finset.sum_nonneg fun u _ => sq_nonneg ‖v u‖
  have h1 : |z.im| * (∑ u : α, ‖v u‖ ^ 2) ≤ ∑ u : α, ‖v u‖ * ‖w u‖ := by
    calc |z.im| * (∑ u : α, ‖v u‖ ^ 2)
        = |-z.im * ∑ u : α, ‖v u‖ ^ 2| := by
          rw [abs_mul, abs_neg, abs_of_nonneg hsum_nn]
      _ = |(∑ u : α, star (v u) * w u).im| := by rw [hermitian_sub_smul_im_quad hM z v]
      _ ≤ ‖∑ u : α, star (v u) * w u‖ := Complex.abs_im_le_norm _
      _ ≤ ∑ u : α, ‖star (v u) * w u‖ := norm_sum_le _ _
      _ = ∑ u : α, ‖v u‖ * ‖w u‖ := Finset.sum_congr rfl fun u _ => by rw [norm_mul, norm_star]
  have hcs : (∑ u : α, ‖v u‖ * ‖w u‖) ^ 2 ≤ (∑ u : α, ‖v u‖ ^ 2) * (∑ u : α, ‖w u‖ ^ 2) :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun u => ‖v u‖) (fun u => ‖w u‖)
  have hsq : z.im ^ 2 * (∑ u : α, ‖v u‖ ^ 2) ^ 2 ≤
      (∑ u : α, ‖v u‖ ^ 2) * (∑ u : α, ‖w u‖ ^ 2) := by
    have h1sq : (|z.im| * ∑ u : α, ‖v u‖ ^ 2) ^ 2 ≤ (∑ u : α, ‖v u‖ * ‖w u‖) ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg (abs_nonneg _) hsum_nn) h1 2
    have habs : (|z.im| * ∑ u : α, ‖v u‖ ^ 2) ^ 2 = z.im ^ 2 * (∑ u : α, ‖v u‖ ^ 2) ^ 2 := by
      rw [mul_pow, sq_abs]
    linarith
  by_cases hv0 : ∑ u : α, ‖v u‖ ^ 2 = 0
  · rw [hv0, mul_zero]; exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  · have hvpos : 0 < ∑ u : α, ‖v u‖ ^ 2 := lt_of_le_of_ne hsum_nn (Ne.symm hv0)
    nlinarith

lemma torusHam3D_sub_smul_isUnit_det (L : ℕ) [NeZero L] (σ : ℝ) (ω : Config3D)
    {z : ℂ} (hz : z.im ≠ 0) :
    IsUnit (torusHam3D L σ ω - z • (1 : Matrix (Torus3D L) (Torus3D L) ℂ)).det := by
  let A := torusHam3D L σ ω - z • (1 : Matrix (Torus3D L) (Torus3D L) ℂ)
  have hinj : Function.Injective (Matrix.mulVecLin A) := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    have hlow := hermitian_sub_smul_l2_lower (torusHam3D_isHermitian L σ ω) (z := z) v
    have h0 : ∑ u : Torus3D L, ‖A.mulVec v u‖ ^ 2 = 0 :=
      Finset.sum_eq_zero fun u _ => by change ‖Matrix.mulVecLin A v u‖ ^ 2 = 0; rw [hv]; simp
    rw [h0] at hlow
    have hsum0 : ∑ u : Torus3D L, ‖v u‖ ^ 2 = 0 :=
      le_antisymm (nonpos_of_mul_nonpos_right hlow (sq_pos_of_ne_zero hz))
        (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    funext u
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp
      ((Finset.sum_eq_zero_iff_of_nonneg fun w _ => sq_nonneg ‖v w‖).mp hsum0 u (Finset.mem_univ u)))
  let e : (Torus3D L → ℂ) ≃ₗ[ℂ] (Torus3D L → ℂ) :=
    LinearEquiv.ofBijective _ ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
  let B : Matrix (Torus3D L) (Torus3D L) ℂ := LinearMap.toMatrix' e.symm.toLinearMap
  have hBA : B * A = 1 := by
    ext u v
    have hmv : ∀ M : Matrix (Torus3D L) (Torus3D L) ℂ,
        M.mulVec (Pi.single v (1 : ℂ)) u = M u v := fun M => by
      simp [Matrix.mulVec, dotProduct, Pi.single_apply]
    have h1 : ((B * A).mulVec (Pi.single v (1 : ℂ))) u = (1 : Matrix _ _ ℂ).mulVec (Pi.single v 1) u := by
      rw [← Matrix.mulVec_mulVec]
      change (Matrix.toLin' B (Matrix.mulVecLin A (Pi.single v (1 : ℂ)))) u = _
      rw [Matrix.toLin'_toMatrix']
      change e.symm (e (Pi.single v (1 : ℂ))) u = _
      rw [e.symm_apply_apply, Matrix.one_mulVec]
    rw [hmv (B * A), hmv 1] at h1
    exact h1
  exact Matrix.isUnit_det_of_left_inverse hBA

lemma torusHam3D_sub_smul_mul_torusRes3D (L : ℕ) [NeZero L] (σ : ℝ) (ω : Config3D)
    {z : ℂ} (hz : 0 < z.im) :
    (torusHam3D L σ ω - z • (1 : Matrix (Torus3D L) (Torus3D L) ℂ)) * torusRes3D L σ ω z = 1 :=
  Matrix.mul_nonsing_inv _ (torusHam3D_sub_smul_isUnit_det L σ ω hz.ne')

lemma torusRes3D_mul_torusHam3D_sub_smul (L : ℕ) [NeZero L] (σ : ℝ) (ω : Config3D)
    {z : ℂ} (hz : 0 < z.im) :
    torusRes3D L σ ω z * (torusHam3D L σ ω - z • (1 : Matrix (Torus3D L) (Torus3D L) ℂ)) = 1 :=
  Matrix.nonsing_inv_mul _ (torusHam3D_sub_smul_isUnit_det L σ ω hz.ne')

lemma torusRes3D_col_l2_le (L : ℕ) [NeZero L] (σ : ℝ) (ω : Config3D)
    {z : ℂ} (hz : 0 < z.im) (u : Torus3D L) :
    ∑ v : Torus3D L, ‖torusRes3D L σ ω z v u‖ ^ 2 ≤ z.im⁻¹ ^ 2 := by
  let col : Torus3D L → ℂ := fun v => torusRes3D L σ ω z v u
  have hmul : (torusHam3D L σ ω - z • (1 : Matrix (Torus3D L) (Torus3D L) ℂ)).mulVec col =
      Pi.single u (1 : ℂ) := by
    funext w
    have h1 := congrFun (congrFun (torusHam3D_sub_smul_mul_torusRes3D L σ ω hz) w) u
    simpa only [Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.one_apply, Pi.single_apply,
      eq_comm] using h1
  have hlow := hermitian_sub_smul_l2_lower (torusHam3D_isHermitian L σ ω) (z := z) col
  rw [hmul] at hlow
  have hsum1 : ∑ w : Torus3D L, ‖(Pi.single u (1 : ℂ) : Torus3D L → ℂ) w‖ ^ 2 = 1 := by
    rw [Finset.sum_eq_single u]
    · simp
    · intro w _ hwu; simp [Pi.single_eq_of_ne hwu]
    · intro hu; exact absurd (Finset.mem_univ u) hu
  rw [hsum1] at hlow
  have hzsq : 0 < z.im ^ 2 := sq_pos_of_pos hz
  calc ∑ v : Torus3D L, ‖col v‖ ^ 2
      ≤ 1 / z.im ^ 2 := (le_div_iff₀ hzsq).mpr (by linarith)
    _ = z.im⁻¹ ^ 2 := by rw [one_div, inv_pow]

lemma torusRes3D_diag_im_nonneg (L : ℕ) [NeZero L] (σ : ℝ) (ω : Config3D)
    {z : ℂ} (hz : 0 < z.im) (u : Torus3D L) :
    0 ≤ (torusRes3D L σ ω z u u).im := by
  let col : Torus3D L → ℂ := fun v => torusRes3D L σ ω z v u
  have hmul : (torusHam3D L σ ω - z • (1 : Matrix (Torus3D L) (Torus3D L) ℂ)).mulVec col =
      Pi.single u (1 : ℂ) := by
    funext w
    have h1 := congrFun (congrFun (torusHam3D_sub_smul_mul_torusRes3D L σ ω hz) w) u
    simpa only [Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.one_apply, Pi.single_apply,
      eq_comm] using h1
  have hq := hermitian_sub_smul_im_quad (torusHam3D_isHermitian L σ ω) z col
  rw [hmul] at hq
  have hsum : ∑ w : Torus3D L, star (col w) * (Pi.single u (1 : ℂ) : Torus3D L → ℂ) w =
      star (col u) := by
    rw [Finset.sum_eq_single u]
    · simp
    · intro w _ hwu; simp [Pi.single_eq_of_ne hwu]
    · intro hu; exact absurd (Finset.mem_univ u) hu
  rw [hsum, RCLike.star_def, Complex.conj_im] at hq
  have hnn : 0 ≤ z.im * ∑ w : Torus3D L, ‖col w‖ ^ 2 :=
    mul_nonneg hz.le (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  linarith

/-- Elementary bound `|exp s - 1| ≤ 2 * |s|` for `|s| ≤ 1/2`. -/
private lemma abs_exp_sub_one_le_two_mul {s : ℝ} (hs : |s| ≤ 1 / 2) :
    |Real.exp s - 1| ≤ 2 * |s| := by
  have habs := abs_le.mp hs
  by_cases h0 : 0 ≤ s
  · rw [abs_of_nonneg h0, abs_of_nonneg (sub_nonneg.mpr (Real.one_le_exp h0))]
    have hneg : 1 - s ≤ Real.exp (-s) := by linarith [Real.add_one_le_exp (-s)]
    have h1s : (1 / 2 : ℝ) ≤ 1 - s := by linarith
    have hexp_le : Real.exp s ≤ (1 - s)⁻¹ := by
      rw [← inv_inv (Real.exp s), ← Real.exp_neg]
      exact inv_anti₀ (by linarith) hneg
    have hfrac : (1 - s)⁻¹ - 1 ≤ 2 * s := by
      rw [sub_le_iff_le_add, inv_le_iff_one_le_mul₀ (by linarith)]
      nlinarith
    linarith
  · push Not at h0
    rw [abs_of_neg h0, abs_of_nonpos (sub_nonpos.mpr (Real.exp_le_one_iff.mpr h0.le))]
    linarith [Real.add_one_le_exp s]

/-- **Combes–Thomas Exponential Tail Bound on `Hilb3D`:**
for `0 < t ≤ 1`, `N : ℕ`, and `z = E + I * t`, the exterior projection of `R(z)† e_x` outside
`linfDist3D y x < N` satisfies `‖P_{≥ N} R(z)† e_x‖ ≤ 2 t⁻¹ exp(-(t / 24) N)`. -/
theorem combes_thomas_tail (σ : ℝ) (ω : Config3D) (x : Site3D) (N : ℕ) (E : ℝ)
    {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) :
    let P_ext := diagOp3D (fun y => if N ≤ linfDist3D y x then (1 : ℂ) else 0) 1 zero_le_one
      (fun y => by split_ifs <;> simp)
    let z : ℂ := (E : ℂ) + Complex.I * (t : ℂ)
    ‖P_ext (star (resolvent3D σ ω z) (siteBasis x))‖ ≤ 2 * t⁻¹ * Real.exp (-(t / 24) * (N : ℝ)) := by
  intro P_ext z
  have hzim : z.im = t := by simp [z]
  let α : ℝ := t / 24
  have hα_pos : 0 < α := by dsimp only [α]; positivity
  have hα_half : α ≤ 1 / 2 := by dsimp only [α]; linarith
  let ρ : Site3D → ℝ := fun y => min (linfDist3D y x : ℝ) (N : ℝ)
  have hρ_x : ρ x = 0 := by
    have h0 : linfDist3D x x = 0 := by unfold linfDist3D; simp
    simp [ρ, h0]
  have hρ_lip : ∀ y (k : Fin 6), |ρ y - ρ (y - unitStep3D k)| ≤ 1 := fun y k => by
    have hstep : linfDist3D (y - unitStep3D k) y ≤ 1 := linfDist3D_sub_step_le y k
    have h1 : (linfDist3D y x : ℝ) ≤ (linfDist3D (y - unitStep3D k) x : ℝ) + 1 := by
      have ht := linfDist3D_triangle y (y - unitStep3D k) x
      rw [linfDist3D_symm y (y - unitStep3D k)] at ht; exact_mod_cast (by omega : linfDist3D y x ≤ _)
    have h2 : (linfDist3D (y - unitStep3D k) x : ℝ) ≤ (linfDist3D y x : ℝ) + 1 := by
      have ht := linfDist3D_triangle (y - unitStep3D k) y x; exact_mod_cast (by omega : linfDist3D _ x ≤ _)
    rw [abs_le]; dsimp only [ρ]
    constructor
    · by_cases hA : (linfDist3D y x : ℝ) ≤ (N : ℝ)
      · rw [min_eq_left hA]; linarith [min_le_left (linfDist3D (y - unitStep3D k) x : ℝ) (N : ℝ)]
      · push Not at hA; rw [min_eq_right hA.le]; linarith [min_le_right (linfDist3D (y - unitStep3D k) x : ℝ) (N : ℝ)]
    · by_cases hB : (linfDist3D (y - unitStep3D k) x : ℝ) ≤ (N : ℝ)
      · rw [min_eq_left hB]; linarith [min_le_left (linfDist3D y x : ℝ) (N : ℝ)]
      · push Not at hB; rw [min_eq_right hB.le]; linarith [min_le_right (linfDist3D y x : ℝ) (N : ℝ)]
  let Wp : Op3D := diagOp3D (fun y => (Real.exp (α * ρ y) : ℂ)) (Real.exp (α * (N : ℝ))) (Real.exp_pos _).le
    (fun y => by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (min_le_right _ _) hα_pos.le))
  let Wm : Op3D := diagOp3D (fun y => (Real.exp (-α * ρ y) : ℂ)) 1 zero_le_one (fun y => by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    have hnn : 0 ≤ ρ y := le_min (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    exact Real.exp_le_one_iff.mpr (by nlinarith))
  have hWmWp : Wm * Wp = 1 := by
    ext ψ y; change (Real.exp (-α * ρ y) : ℂ) * ((Real.exp (α * ρ y) : ℂ) * ψ y) = ψ y
    rw [← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add, show -α * ρ y + α * ρ y = 0 by ring,
      Real.exp_zero, Complex.ofReal_one, one_mul]
  let Hα : Op3D := Wp * ham3D σ ω * Wm
  have hdiff_norm : ‖Hα - ham3D σ ω‖ ≤ t / 2 := by
    let term : Fin 6 → Op3D := fun k =>
      diagOp3D (fun y => ((Real.exp (α * (ρ y - ρ (y - unitStep3D k))) - 1 : ℝ) : ℂ))
        (2 * α) (by positivity) (fun y => by
          rw [Complex.norm_real, Real.norm_eq_abs]
          have harg : |α * (ρ y - ρ (y - unitStep3D k))| ≤ α := by
            rw [abs_mul, abs_of_pos hα_pos]; nlinarith [hρ_lip y k]
          exact le_trans (abs_exp_sub_one_le_two_mul (le_trans harg hα_half)) (by linarith)) *
        shift3DCLM (unitStep3D k)
    have hdiff_eq : Hα - ham3D σ ω = -(∑ k : Fin 6, term k) := by
      ext ψ y
      have hL : ((Hα - ham3D σ ω) ψ) y = (Real.exp (α * ρ y) : ℂ) * (ham3D σ ω (Wm ψ) y) - ham3D σ ω ψ y := rfl
      have hR : ((-∑ k : Fin 6, term k) ψ) y =
          -(∑ k : Fin 6, ((Real.exp (α * (ρ y - ρ (y - unitStep3D k))) - 1 : ℝ) : ℂ) * ψ (y - unitStep3D k)) := by
        change -(((∑ k : Fin 6, term k) ψ) y) = _; rw [FunLike.coe_sum, Finset.sum_apply, hilb3D_finset_sum_apply]; rfl
      rw [hL, hR, ham3D_apply, ham3D_apply]; simp only [diagOp3D_apply, Wm, mul_add, mul_neg, Finset.mul_sum]
      have hpot : (Real.exp (α * ρ y) : ℂ) *
          ((σ : ℂ) * (signVal (ω y) : ℂ) * ((Real.exp (-α * ρ y) : ℂ) * ψ y)) =
          (σ : ℂ) * (signVal (ω y) : ℂ) * ψ y := by
        have hexp : (Real.exp (α * ρ y) : ℂ) * (Real.exp (-α * ρ y) : ℂ) = 1 := by
          rw [← Complex.ofReal_mul, ← Real.exp_add, show α * ρ y + -α * ρ y = 0 by ring, Real.exp_zero, Complex.ofReal_one]
        linear_combination ((σ : ℂ) * (signVal (ω y) : ℂ) * ψ y) * hexp
      rw [hpot]
      have hadj : (∑ k : Fin 6, (Real.exp (α * ρ y) : ℂ) *
            ((Real.exp (-α * ρ (y - unitStep3D k)) : ℂ) * ψ (y - unitStep3D k))) -
          (∑ k : Fin 6, ψ (y - unitStep3D k)) =
          ∑ k : Fin 6, ((Real.exp (α * (ρ y - ρ (y - unitStep3D k))) - 1 : ℝ) : ℂ) * ψ (y - unitStep3D k) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        have hexp : (Real.exp (α * ρ y) : ℂ) * (Real.exp (-α * ρ (y - unitStep3D k)) : ℂ) =
            (Real.exp (α * (ρ y - ρ (y - unitStep3D k))) : ℂ) := by
          rw [← Complex.ofReal_mul, ← Real.exp_add]; congr 2; ring
        rw [Complex.ofReal_sub, Complex.ofReal_one, ← hexp]; ring
      linear_combination -hadj
    rw [hdiff_eq, norm_neg]
    calc ‖∑ k : Fin 6, term k‖ ≤ ∑ k : Fin 6, ‖term k‖ := norm_sum_le _ _
      _ ≤ ∑ _k : Fin 6, (2 * α) := Finset.sum_le_sum fun k _ =>
          (norm_mul_le _ _).trans <| (mul_le_mul (norm_diagOp3D_le _ _ _ _)
            (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun ψ => by simp [shift3DCLM])
            (norm_nonneg _) (by positivity)).trans_eq (mul_one _)
      _ = t / 2 := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; dsimp only [α]; ring
  let Radj : Op3D := star (resolvent3D σ ω z)
  have hRadj_norm : ‖Radj‖ ≤ t⁻¹ := by
    dsimp only [Radj]; rw [ContinuousLinearMap.star_eq_adjoint, LinearIsometryEquiv.norm_map]
    have h := norm_resolvent3D_le σ ω (by rw [hzim]; exact ht0); rwa [hzim] at h
  have hRadj_mul : (ham3D σ ω - star z • 1) * Radj = 1 := by
    have h1 := congrArg star (resolvent3D_mul_ham3D_sub_smul σ ω (by rw [hzim]; exact ht0))
    rwa [star_mul, op3D_star_sub, op3D_star_smul, op3D_star_one, (isSelfAdjoint_ham3D σ ω).star_eq] at h1
  have hmul_Radj : Radj * (ham3D σ ω - star z • 1) = 1 := by
    have h1 := congrArg star (ham3D_sub_smul_mul_resolvent3D σ ω (by rw [hzim]; exact ht0))
    rwa [star_mul, op3D_star_sub, op3D_star_smul, op3D_star_one, (isSelfAdjoint_ham3D σ ω).star_eq] at h1
  let ξ : Hilb3D := Wp (Radj (siteBasis x))
  have hHα_ξ : (Hα - star z • 1) ξ = siteBasis x := by
    have h1 : (Hα - star z • 1) * Wp = Wp * (ham3D σ ω - star z • 1) := by
      dsimp only [Hα]
      have hcomm : (star z • (1 : Op3D)) * Wp = Wp * (star z • (1 : Op3D)) :=
        ContinuousLinearMap.ext fun ψ => by change star z • Wp ψ = Wp (star z • ψ); rw [map_smul]
      rw [sub_mul, mul_sub, mul_assoc, hWmWp, mul_one, hcomm]
    calc (Hα - star z • 1) ξ = (Wp * (ham3D σ ω - star z • 1)) (Radj (siteBasis x)) := by
          change ((Hα - star z • 1) * Wp) (Radj (siteBasis x)) = _; rw [h1]
      _ = Wp (siteBasis x) := by change Wp (((ham3D σ ω - star z • 1) * Radj) (siteBasis x)) = _; rw [hRadj_mul]; rfl
      _ = siteBasis x := by
          ext y; simp only [Wp, diagOp3D_apply, siteBasis_apply]; split_ifs with hy
          · subst hy; simp [hρ_x]
          · simp
  have hξ_eq : ξ = Radj (siteBasis x) - Radj ((Hα - ham3D σ ω) ξ) := by
    have hsub : (ham3D σ ω - star z • 1) ξ = siteBasis x - (Hα - ham3D σ ω) ξ := by
      rw [← hHα_ξ]; change ham3D σ ω ξ - star z • ξ = (Hα ξ - star z • ξ) - (Hα ξ - ham3D σ ω ξ); abel
    calc ξ = Radj ((ham3D σ ω - star z • 1) ξ) := by change ξ = (Radj * (ham3D σ ω - star z • 1)) ξ; rw [hmul_Radj]; rfl
      _ = Radj (siteBasis x) - Radj ((Hα - ham3D σ ω) ξ) := by rw [hsub, map_sub]
  have hξ_norm : ‖ξ‖ ≤ 2 * t⁻¹ := by
    have h1 : ‖ξ‖ ≤ t⁻¹ + (1 / 2) * ‖ξ‖ := by
      calc ‖ξ‖ = ‖Radj (siteBasis x) - Radj ((Hα - ham3D σ ω) ξ)‖ := by conv_lhs => rw [hξ_eq]
        _ ≤ ‖Radj‖ * ‖siteBasis x‖ + ‖Radj‖ * (‖Hα - ham3D σ ω‖ * ‖ξ‖) :=
            (norm_sub_le _ _).trans <| add_le_add (Radj.le_opNorm _)
              ((Radj.le_opNorm _).trans (mul_le_mul_of_nonneg_left ((Hα - ham3D σ ω).le_opNorm ξ) (norm_nonneg _)))
        _ ≤ t⁻¹ * 1 + t⁻¹ * ((t / 2) * ‖ξ‖) := by
            rw [norm_siteBasis]
            exact add_le_add (mul_le_mul_of_nonneg_right hRadj_norm zero_le_one)
              (mul_le_mul hRadj_norm (mul_le_mul_of_nonneg_right hdiff_norm (norm_nonneg _))
                (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (inv_nonneg.mpr ht0.le))
        _ = t⁻¹ + (1 / 2) * ‖ξ‖ := by field_simp [ht0.ne']
    linarith
  let Q : Op3D := diagOp3D (fun y => if N ≤ linfDist3D y x then (Real.exp (-α * (N : ℝ)) : ℂ) else 0)
    (Real.exp (-α * (N : ℝ))) (Real.exp_pos _).le (fun y => by
      split_ifs
      · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      · simp [(Real.exp_pos _).le])
  have hPext_eq : P_ext (Radj (siteBasis x)) = Q ξ := by
    ext y; simp only [P_ext, Q, ξ, Wp, diagOp3D_apply]
    split_ifs with hy
    · have hρy : ρ y = (N : ℝ) := min_eq_right (by exact_mod_cast hy)
      rw [hρy, one_mul, ← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add,
        show -α * (N : ℝ) + α * (N : ℝ) = 0 by ring, Real.exp_zero, Complex.ofReal_one, one_mul]
    · simp
  rw [hPext_eq]
  calc ‖Q ξ‖ ≤ ‖Q‖ * ‖ξ‖ := Q.le_opNorm ξ
    _ ≤ Real.exp (-α * (N : ℝ)) * (2 * t⁻¹) :=
        mul_le_mul (norm_diagOp3D_le _ _ _ _) hξ_norm (norm_nonneg _) (Real.exp_pos _).le
    _ = 2 * t⁻¹ * Real.exp (-(t / 24) * (N : ℝ)) := by dsimp only [α]; ring

/-- **Torus-to-Infinite-Volume Resolvent Comparison:**
for `0 < t ≤ 1`, `L ≥ 8`, and `linfDist3D x 0 ≤ L / 4`,
`‖⟪e_x, R(E + i t) e_x⟫ - R_L(E + i t)_{x, x}‖ ≤ 48 t⁻² exp(-(1/192) t L)`. -/
theorem norm_resolvent3D_sub_torusRes3D_le (L : ℕ) [NeZero L] (hL : 8 ≤ L)
    (σ : ℝ) (ω : Config3D) (E : ℝ) {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1)
    {x : Site3D} (hx : linfDist3D x 0 ≤ L / 4) :
    let z : ℂ := (E : ℂ) + Complex.I * (t : ℂ)
    ‖⟪siteBasis x, resolvent3D σ ω z (siteBasis x)⟫_ℂ -
      torusRes3D L σ ω z (projTorus L x) (projTorus L x)‖ ≤
      48 * t⁻¹ ^ 2 * Real.exp (-(1 / 192 : ℝ) * t * (L : ℝ)) := by
  intro z
  have hzim : z.im = t := by simp [z]
  have hzpos : 0 < z.im := by rw [hzim]; exact ht0
  let u : Torus3D L := projTorus L x
  let M_cut : ℕ := L / 8
  have hM_pos : 1 ≤ M_cut := by dsimp only [M_cut]; omega
  let N : ℕ := M_cut - 1
  -- Embed column u of torusRes3D into Hilb3D
  let vL : Hilb3D := ∑ v : Torus3D L, (torusRes3D L σ ω z v u) • siteBasis (torusRep L v)
  have hvL_apply_rep : ∀ v : Torus3D L, vL (torusRep L v) = torusRes3D L σ ω z v u := by
    intro v
    dsimp only [vL]
    rw [hilb3D_finset_sum_apply, Finset.sum_eq_single v]
    · simp [siteBasis_apply]
    · intro w _ hwv
      have hne : torusRep L v ≠ torusRep L w := fun h => hwv (torusRep_injective L h).symm
      simp [siteBasis_apply, hne]
    · intro hv; exact absurd (Finset.mem_univ v) hv
  have hvL_norm : ‖vL‖ ≤ t⁻¹ := by
    have hsq : ‖vL‖ ^ 2 = ∑ v : Torus3D L, ‖torusRes3D L σ ω z v u‖ ^ 2 :=
      hilb3D_basis_sum_norm_sq Finset.univ (torusRep L) (torusRep_injective L) _
    have hcol := torusRes3D_col_l2_le L σ ω hzpos u
    rw [hzim, ← hsq] at hcol
    nlinarith [norm_nonneg vL, inv_nonneg.mpr ht0.le]
  let PS : Op3D := diagOp3D (fun y => if linfDist3D y x < M_cut then (1 : ℂ) else 0) 1 zero_le_one
    (fun y => by split_ifs <;> simp)
  let Pext : Op3D := diagOp3D (fun y => if N ≤ linfDist3D y x then (1 : ℂ) else 0) 1 zero_le_one
    (fun y => by split_ifs <;> simp)
  have hPS_norm : ‖PS‖ ≤ 1 := norm_diagOp3D_le _ 1 zero_le_one _
  have hPext_sa : IsSelfAdjoint Pext := by
    let fR : Site3D → ℝ := fun y => if N ≤ linfDist3D y x then 1 else 0
    have h : ∀ y, |fR y| ≤ 1 := fun y => by dsimp only [fR]; split_ifs <;> simp
    have heq : Pext = diagOp3D (fun y => (fR y : ℂ)) 1 zero_le_one
        (fun y => by rw [Complex.norm_real, Real.norm_eq_abs]; exact h y) := by
      ext ψ y; simp only [Pext, fR, diagOp3D_apply]; split_ifs <;> simp
    rw [heq]; exact isSelfAdjoint_diagOp3D_real fR 1 zero_le_one h
  have hx_in_box : 2 * linfDist3D x 0 < L := by omega
  -- Key agreement on S: P_S ((H - z) vL) = siteBasis x
  have hPS_HvL : PS ((ham3D σ ω - z • 1) vL) = siteBasis x := by
    ext y
    simp only [PS, diagOp3D_apply, siteBasis_apply]
    by_cases hyS : linfDist3D y x < M_cut
    · rw [ite_eq_left hyS, one_mul]
      have hy_box : 2 * linfDist3D y 0 < L := by
        have ht := linfDist3D_triangle y x 0; omega
      have h1 : ((ham3D σ ω - z • 1) vL) y =
          ((torusHam3D L σ ω - z • 1).mulVec (fun v => torusRes3D L σ ω z v u)) (projTorus L y) := by
        change (ham3D σ ω vL) y - z * vL y = _
        rw [ham3D_apply, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
          Pi.sub_apply, Pi.smul_apply, smul_eq_mul, torusHam3D_mulVec,
          torusRep_projTorus hy_box, ← hvL_apply_rep (projTorus L y), torusRep_projTorus hy_box]
        congr 3
        refine Finset.sum_congr rfl fun k _ => ?_
        have hstep_box : 2 * linfDist3D (y - unitStep3D k) 0 < L := by
          have ht1 := linfDist3D_triangle (y - unitStep3D k) y 0
          have ht2 := linfDist3D_triangle y x 0
          have hs := linfDist3D_sub_step_le y k; omega
        have hproj : projTorus L (y - unitStep3D k) = projTorus L y - torusStep L k := by
          funext i; simp [projTorus, torusStep]
        rw [← hproj, ← hvL_apply_rep (projTorus L (y - unitStep3D k)), torusRep_projTorus hstep_box]
      rw [h1]
      have h2 := congrFun (congrFun (torusHam3D_sub_smul_mul_torusRes3D L σ ω hzpos) (projTorus L y)) u
      have hiff : projTorus L y = u ↔ y = x := by
        constructor
        · intro hEq; have h3 := congrArg (torusRep L) hEq
          rwa [torusRep_projTorus hy_box, torusRep_projTorus hx_in_box] at h3
        · intro hEq; subst hEq; rfl
      simpa only [Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.one_apply, hiff] using h2
    · rw [ite_eq_right hyS, zero_mul]
      have hne : y ≠ x := by
        intro hEq; subst hEq; apply hyS; unfold linfDist3D; simp; exact hM_pos
      rw [ite_eq_right hne]
  -- Commutator identity: (H - z) (P_S vL) - siteBasis x = -(adj3D P_S - P_S adj3D) vL
  let C : Op3D := adj3D * PS - PS * adj3D
  have hcomm_eq : (ham3D σ ω - z • 1) (PS vL) - siteBasis x = -(C vL) := by
    rw [← hPS_HvL]
    ext y
    have h1 : ((ham3D σ ω - z • 1) (PS vL) - PS ((ham3D σ ω - z • 1) vL)) y =
        ((ham3D σ ω (PS vL)) y - z * (PS vL) y) - (PS ((ham3D σ ω - z • 1) vL)) y := rfl
    have h2 : (-(C vL)) y = -((adj3D (PS vL)) y - (PS (adj3D vL)) y) := rfl
    have h3 : ((ham3D σ ω - z • 1) vL) y = (ham3D σ ω vL) y - z * vL y := rfl
    rw [h1, h2]
    simp only [PS, diagOp3D_apply, h3, ham3D_apply, adj3D_apply]
    ring
  -- Boundary support: Pext (C vL) = C vL
  have hPext_CvL : Pext (C vL) = C vL := by
    ext y
    simp only [Pext, diagOp3D_apply]
    split_ifs with hy
    · rw [one_mul]
    · rw [zero_mul]
      push Not at hy
      have hyS : linfDist3D y x < M_cut := by omega
      have hnbS : ∀ k : Fin 6, linfDist3D (y - unitStep3D k) x < M_cut := fun k => by
        have ht := linfDist3D_triangle (y - unitStep3D k) y x
        have hs := linfDist3D_sub_step_le y k
        omega
      change (0 : ℂ) = (adj3D (PS vL)) y - (PS (adj3D vL)) y
      simp only [adj3D_apply, PS, diagOp3D_apply, ite_eq_left hyS, one_mul]
      symm
      rw [sub_eq_zero]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [ite_eq_left (hnbS k), one_mul]
  -- Multiply by resolvent3D and pair with siteBasis x
  have hvec_diff : PS vL - resolvent3D σ ω z (siteBasis x) = -(resolvent3D σ ω z (C vL)) := by
    calc PS vL - resolvent3D σ ω z (siteBasis x)
        = (resolvent3D σ ω z * (ham3D σ ω - z • 1)) (PS vL) - resolvent3D σ ω z (siteBasis x) := by
          rw [resolvent3D_mul_ham3D_sub_smul σ ω hzpos]; rfl
      _ = resolvent3D σ ω z ((ham3D σ ω - z • 1) (PS vL) - siteBasis x) := by
          change resolvent3D σ ω z ((ham3D σ ω - z • 1) (PS vL)) -
            resolvent3D σ ω z (siteBasis x) = _
          rw [← map_sub]
      _ = resolvent3D σ ω z (-(C vL)) := by rw [hcomm_eq]
      _ = -(resolvent3D σ ω z (C vL)) := map_neg _ _
  have hPS_vL_x : (PS vL) x = torusRes3D L σ ω z u u := by
    have hxS : linfDist3D x x < M_cut := by unfold linfDist3D; simp; exact hM_pos
    simp only [PS, diagOp3D_apply, ite_eq_left hxS, one_mul]
    rw [← torusRep_projTorus hx_in_box, hvL_apply_rep]
  have hscalar_diff : ⟪siteBasis x, resolvent3D σ ω z (siteBasis x)⟫_ℂ - torusRes3D L σ ω z u u =
      ⟪Pext (star (resolvent3D σ ω z) (siteBasis x)), C vL⟫_ℂ := by
    have h1 : torusRes3D L σ ω z u u - ⟪siteBasis x, resolvent3D σ ω z (siteBasis x)⟫_ℂ =
        -⟪siteBasis x, resolvent3D σ ω z (C vL)⟫_ℂ := by
      have := congrArg (fun ψ => ⟪siteBasis x, ψ⟫_ℂ) hvec_diff
      rw [inner_sub_right, inner_neg_right, inner_siteBasis_eq, hPS_vL_x] at this
      exact this
    have h2 : ⟪siteBasis x, resolvent3D σ ω z (C vL)⟫_ℂ =
        ⟪Pext (star (resolvent3D σ ω z) (siteBasis x)), C vL⟫_ℂ := by
      conv_lhs => rw [← hPext_CvL]
      rw [← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint,
        ← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint,
        hPext_sa.star_eq]
    linear_combination -h1 + h2
  have hC_norm : ‖C‖ ≤ 12 := by
    calc ‖C‖ = ‖adj3D * PS - PS * adj3D‖ := rfl
      _ ≤ ‖adj3D * PS‖ + ‖PS * adj3D‖ := norm_sub_le _ _
      _ ≤ ‖adj3D‖ * ‖PS‖ + ‖PS‖ * ‖adj3D‖ := add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
      _ ≤ 6 * 1 + 1 * 6 := add_le_add
          (mul_le_mul norm_adj3D_le hPS_norm (norm_nonneg _) (by norm_num))
          (mul_le_mul hPS_norm norm_adj3D_le (norm_nonneg _) zero_le_one)
      _ = 12 := by norm_num
  have htail := combes_thomas_tail σ ω x N E ht0 ht1
  have h24 : ‖⟪siteBasis x, resolvent3D σ ω z (siteBasis x)⟫_ℂ - torusRes3D L σ ω z u u‖ ≤
      24 * t⁻¹ ^ 2 * Real.exp (-(t / 24) * (N : ℝ)) := by
    rw [hscalar_diff]
    calc ‖⟪Pext (star (resolvent3D σ ω z) (siteBasis x)), C vL⟫_ℂ‖
        ≤ ‖Pext (star (resolvent3D σ ω z) (siteBasis x))‖ * ‖C vL‖ := norm_inner_le_norm _ _
      _ ≤ (2 * t⁻¹ * Real.exp (-(t / 24) * (N : ℝ))) * (12 * t⁻¹) := by
          refine mul_le_mul htail ?_ (norm_nonneg _) (by positivity)
          calc ‖C vL‖ ≤ ‖C‖ * ‖vL‖ := C.le_opNorm vL
            _ ≤ 12 * t⁻¹ := mul_le_mul hC_norm hvL_norm (norm_nonneg _) (by norm_num)
      _ = 24 * t⁻¹ ^ 2 * Real.exp (-(t / 24) * (N : ℝ)) := by ring
  -- Compare exp(-(t/24) * N) ≤ 2 * exp(-(1/192) * t * L)
  have hN_ge : (L : ℝ) / 8 - 2 ≤ (N : ℝ) := by
    have h1 : L ≤ 8 * M_cut + 7 := by dsimp only [M_cut]; omega
    have h2 : M_cut = N + 1 := by dsimp only [N]; omega
    have h3 : (L : ℝ) ≤ 8 * ((N : ℝ) + 1) + 7 := by exact_mod_cast (h2 ▸ h1)
    linarith
  have hexp_12 : Real.exp (1 / 12 : ℝ) ≤ 2 := by
    have h1 : (11 / 12 : ℝ) ≤ Real.exp (-(1 / 12 : ℝ)) := by
      linarith [Real.add_one_le_exp (-(1 / 12 : ℝ))]
    have h2 : Real.exp (1 / 12 : ℝ) ≤ (11 / 12 : ℝ)⁻¹ := by
      rw [← inv_inv (Real.exp (1 / 12 : ℝ)), ← Real.exp_neg]
      exact inv_anti₀ (by norm_num) h1
    linarith [show (11 / 12 : ℝ)⁻¹ ≤ 2 by norm_num]
  have hexp_cmp : Real.exp (-(t / 24) * (N : ℝ)) ≤ 2 * Real.exp (-(1 / 192 : ℝ) * t * (L : ℝ)) := by
    calc Real.exp (-(t / 24) * (N : ℝ))
        ≤ Real.exp (-(t / 24) * ((L : ℝ) / 8 - 2)) :=
          Real.exp_le_exp.mpr (by nlinarith)
      _ = Real.exp (t / 12) * Real.exp (-(1 / 192 : ℝ) * t * (L : ℝ)) := by
          rw [← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp (1 / 12 : ℝ) * Real.exp (-(1 / 192 : ℝ) * t * (L : ℝ)) :=
          mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith)) (Real.exp_pos _).le
      _ ≤ 2 * Real.exp (-(1 / 192 : ℝ) * t * (L : ℝ)) :=
          mul_le_mul_of_nonneg_right hexp_12 (Real.exp_pos _).le
  calc ‖⟪siteBasis x, resolvent3D σ ω z (siteBasis x)⟫_ℂ - torusRes3D L σ ω z u u‖
      ≤ 24 * t⁻¹ ^ 2 * Real.exp (-(t / 24) * (N : ℝ)) := h24
    _ ≤ 24 * t⁻¹ ^ 2 * (2 * Real.exp (-(1 / 192 : ℝ) * t * (L : ℝ))) :=
        mul_le_mul_of_nonneg_left hexp_cmp (by positivity)
    _ = 48 * t⁻¹ ^ 2 * Real.exp (-(1 / 192 : ℝ) * t * (L : ℝ)) := by ring

/-- Exact Poisson kernel integral on `(y - δ, y + δ)`: `(2 / π) arctan (δ / t)`. -/
private lemma setLIntegral_poisson_Ioo (y : ℝ) {t δ : ℝ} (ht : 0 < t) (hδ : 0 < δ) :
    ∫⁻ E in Set.Ioo (y - δ) (y + δ),
      ENNReal.ofReal ((1 / Real.pi) * (t / ((y - E) ^ 2 + t ^ 2))) ∂volume =
      ENNReal.ofReal ((2 / Real.pi) * Real.arctan (δ / t)) := by
  let f : ℝ → ℝ := fun E => (1 / Real.pi) * (t / ((y - E) ^ 2 + t ^ 2))
  let F : ℝ → ℝ := fun E => (1 / Real.pi) * Real.arctan ((E - y) / t)
  have hf_nn : ∀ E, 0 ≤ f E := fun E => by dsimp only [f]; positivity
  have hf_cont : Continuous f :=
    continuous_const.mul (continuous_const.div
      (((continuous_const.sub continuous_id).pow 2).add continuous_const)
      (fun E => by positivity))
  have hderiv : ∀ E ∈ Set.uIcc (y - δ) (y + δ), HasDerivAt F (f E) E := by
    intro E _
    have h1 : HasDerivAt (fun E => (E - y) / t) (1 / t) E := by
      simpa using ((hasDerivAt_id E).sub_const y).div_const t
    have h2 : HasDerivAt (fun E => Real.arctan ((E - y) / t))
        (1 / (1 + ((E - y) / t) ^ 2) * (1 / t)) E :=
      (Real.hasDerivAt_arctan _).comp E h1
    have h3 : HasDerivAt F ((1 / Real.pi) * (1 / (1 + ((E - y) / t) ^ 2) * (1 / t))) E :=
      h2.const_mul (1 / Real.pi)
    have hEq : (1 / Real.pi) * (1 / (1 + ((E - y) / t) ^ 2) * (1 / t)) = f E := by
      dsimp only [f]
      have hd : (y - E) ^ 2 + t ^ 2 ≠ 0 := by positivity
      have hd2 : 1 + ((E - y) / t) ^ 2 ≠ 0 := by positivity
      field_simp [ht.ne', hd, hd2]
      ring
    rwa [hEq] at h3
  have hint_eq : ∫ E in Set.Ioo (y - δ) (y + δ), f E ∂volume =
      (2 / Real.pi) * Real.arctan (δ / t) := by
    rw [MeasureTheory.setIntegral_congr_set MeasureTheory.Ioo_ae_eq_Ioc,
      ← intervalIntegral.integral_of_le (by linarith : y - δ ≤ y + δ),
      intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hf_cont.intervalIntegrable _ _)]
    dsimp only [F]
    have h1 : (y + δ - y) / t = δ / t := by ring
    have h2 : (y - δ - y) / t = -(δ / t) := by ring
    rw [h1, h2, Real.arctan_neg]
    ring
  have hf_int : IntegrableOn f (Set.Ioo (y - δ) (y + δ)) volume :=
    (hf_cont.continuousOn.integrableOn_Icc).mono_set Set.Ioo_subset_Icc_self
  rw [← hint_eq, MeasureTheory.ofReal_integral_eq_lintegral_ofReal hf_int (ae_of_all _ hf_nn)]

private lemma ennreal_liminf_add_le_of_tendsto_zero {f g : ℕ → ℝ≥0∞}
    (hg : Tendsto g atTop (𝓝 0)) :
    Filter.liminf (fun m => f m + g m) atTop ≤ Filter.liminf f atTop := by
  by_contra hgt
  push Not at hgt
  obtain ⟨b, hLb, hbM⟩ := exists_between hgt
  have hL : Filter.liminf f atTop ≠ ⊤ := ne_top_of_lt hLb
  have hδpos : 0 < (b - Filter.liminf f atTop) / 2 :=
    ENNReal.div_pos (tsub_pos_of_lt hLb).ne' (by norm_num)
  have hfreq : ∃ᶠ m in atTop, f m < Filter.liminf f atTop + (b - Filter.liminf f atTop) / 2 :=
    Filter.frequently_lt_of_liminf_lt (by isBoundedDefault) (ENNReal.lt_add_right hL hδpos.ne')
  have hev : ∀ᶠ m in atTop, g m < (b - Filter.liminf f atTop) / 2 :=
    hg.eventually (Iio_mem_nhds hδpos)
  have hfreq2 : ∃ᶠ m in atTop, f m + g m ≤ b := by
    refine (hfreq.and_eventually hev).mono fun m ⟨hf, hgm⟩ => ?_
    calc f m + g m
        ≤ (Filter.liminf f atTop + (b - Filter.liminf f atTop) / 2) +
            (b - Filter.liminf f atTop) / 2 := add_le_add hf.le hgm.le
      _ = Filter.liminf f atTop +
            ((b - Filter.liminf f atTop) / 2 + (b - Filter.liminf f atTop) / 2) := add_assoc _ _ _
      _ = Filter.liminf f atTop + (b - Filter.liminf f atTop) := by rw [ENNReal.add_halves]
      _ = b := add_tsub_cancel_of_le hLb.le
  exact not_lt_of_ge (Filter.liminf_le_of_frequently_le hfreq2 (by isBoundedDefault)) hbM

/-- **Poisson–Vague Liminf Domination from Periodic Torus Resolvents:**
if `t m → 0⁺` and `t m⁻² exp(-(1/192) t m L m) → 0` with `8 ≤ L m`, then for every open `U ⊆ ℝ`,
`spectralMeasure σ ω x U ≤ liminf_m ∫⁻_{E ∈ U} π⁻¹ Im (torusRes3D (L m) σ ω (E + i t m))_{x,x}`. -/
theorem spectralMeasure_le_liminf_torus_poisson (σ : ℝ) (ω : Config3D) (x : Site3D)
    (L : ℕ → ℕ) [∀ m, NeZero (L m)] (hL : ∀ m, 8 ≤ L m)
    (t : ℕ → ℝ) (ht_pos : ∀ m, 0 < t m) (ht_zero : Tendsto t atTop (𝓝 0))
    (hvanish : Tendsto (fun m => (t m)⁻¹ ^ 2 * Real.exp (-(1 / 192 : ℝ) * t m * (L m : ℝ)))
      atTop (𝓝 0))
    {U : Set ℝ} (hU : IsOpen U) :
    spectralMeasure σ ω x U ≤
      Filter.liminf (fun m =>
        ∫⁻ E in U, ENNReal.ofReal ((1 / Real.pi) *
          (torusRes3D (L m) σ ω ((E : ℂ) + Complex.I * (t m : ℂ))
            (projTorus (L m) x) (projTorus (L m) x)).im) ∂volume) Filter.atTop := by
  let μ := spectralMeasure σ ω x
  let q : ℕ → ℝ → ℝ := fun m E =>
    (1 / Real.pi) * (torusRes3D (L m) σ ω ((E : ℂ) + Complex.I * (t m : ℂ))
      (projTorus (L m) x) (projTorus (L m) x)).im
  let Qlim : ℝ≥0∞ := Filter.liminf (fun m => ∫⁻ E in U, ENNReal.ofReal (q m E) ∂volume) Filter.atTop
  have hinfDist_pos : Uᶜ.Nonempty → ∀ y ∈ U, 0 < Metric.infDist y Uᶜ := by
    intro hUc y hy
    obtain ⟨r, hr0, hrU⟩ := Metric.isOpen_iff.mp hU y hy
    have hle : r ≤ Metric.infDist y Uᶜ :=
      (Metric.le_infDist hUc).mpr fun z hz => by
        by_contra hlt; push Not at hlt; exact hz (hrU (by rwa [Metric.mem_ball, dist_comm]))
    exact lt_of_lt_of_le hr0 hle
  -- Deduce L m → ∞ from hvanish and t m → 0⁺
  have hL_large : ∀ᶠ m in atTop, linfDist3D x 0 ≤ L m / 4 := by
    let B : ℝ := 4 * ((linfDist3D x 0 : ℝ) + 1)
    have ht_small : ∀ᶠ m in atTop, t m ≤ 1 / B ∧ t m ≤ 1 := by
      have h1 := (Metric.tendsto_atTop.mp ht_zero) (min (1 / B) 1) (lt_min (by positivity) zero_lt_one)
      filter_upwards [Filter.eventually_atTop.mpr h1] with m hm
      rw [Real.dist_eq, sub_zero, abs_of_pos (ht_pos m)] at hm
      exact ⟨(lt_of_lt_of_le hm (min_le_left _ _)).le, (lt_of_lt_of_le hm (min_le_right _ _)).le⟩
    have hv_small : ∀ᶠ m in atTop,
        (t m)⁻¹ ^ 2 * Real.exp (-(1 / 192 : ℝ) * t m * (L m : ℝ)) < Real.exp (-1 / 192) :=
      (Metric.tendsto_atTop.mp hvanish) (Real.exp (-1 / 192)) (Real.exp_pos _) |>
        fun ⟨N, hN⟩ => Filter.eventually_atTop.mpr ⟨N, fun m hm => by
          have h := hN m hm
          rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h
          exact h⟩
    filter_upwards [ht_small, hv_small] with m ⟨htB, ht1⟩ hvm
    by_contra hlt
    push Not at hlt
    have hLB : (L m : ℝ) ≤ B := by
      have hnat : L m < 4 * (linfDist3D x 0 + 1) := by omega
      dsimp only [B]; exact_mod_cast hnat.le
    have hprod : t m * (L m : ℝ) ≤ 1 := by
      calc t m * (L m : ℝ) ≤ (1 / B) * B :=
            mul_le_mul htB hLB (Nat.cast_nonneg _) (by positivity)
        _ = 1 := by field_simp [(show (0 : ℝ) < B by positivity).ne']
    have hinv_ge : 1 ≤ (t m)⁻¹ ^ 2 := by
      have h1 : 1 ≤ (t m)⁻¹ := one_le_inv₀ (ht_pos m) |>.mpr ht1
      nlinarith
    have hexp_ge : Real.exp (-1 / 192) ≤ Real.exp (-(1 / 192 : ℝ) * t m * (L m : ℝ)) :=
      Real.exp_le_exp.mpr (by linarith)
    nlinarith [Real.exp_pos (-1 / 192 : ℝ)]
  -- Key compact-subset bound: μ K ≤ Qlim for every compact K ⊆ U
  have hcompact : ∀ K : Set ℝ, IsCompact K → K ⊆ U → μ K ≤ Qlim := by
    intro K hK hKU
    by_cases hKne : K.Nonempty
    · obtain ⟨R, hRpos, hKR⟩ : ∃ R : ℝ, 0 < R ∧ K ⊆ Set.Icc (-R) R := by
        obtain ⟨R0, hR0⟩ := hK.isBounded.subset_closedBall (0 : ℝ)
        refine ⟨max R0 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun y hy => ?_⟩
        have hmem := hR0 hy; rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_le] at hmem
        exact ⟨by linarith [le_max_left R0 1], by linarith [le_max_left R0 1]⟩
      obtain ⟨δ, hδpos, hδsub⟩ : ∃ δ : ℝ, 0 < δ ∧ ∀ y ∈ K, Set.Ioo (y - δ) (y + δ) ⊆ U := by
        by_cases hUc : Uᶜ.Nonempty
        · obtain ⟨y0, hy0K, hy0min⟩ := hK.exists_isMinOn hKne (Metric.continuous_infDist_pt Uᶜ).continuousOn
          refine ⟨Metric.infDist y0 Uᶜ, hinfDist_pos hUc y0 (hKU hy0K), fun y hy E hE => ?_⟩
          by_contra hEU
          have hle := le_trans (hy0min hy) (Metric.infDist_le_dist_of_mem hEU)
          rw [Real.dist_eq] at hle
          have hEabs : |y - E| < Metric.infDist y0 Uᶜ :=
            abs_lt.mpr ⟨by linarith [hE.1, hE.2], by linarith [hE.1, hE.2]⟩
          linarith
        · rw [Set.not_nonempty_iff_eq_empty, Set.compl_empty_iff] at hUc
          exact ⟨1, zero_lt_one, fun _ _ _ _ => by rw [hUc]; trivial⟩
      let V : Set ℝ := U ∩ Set.Ioo (-(R + δ)) (R + δ)
      have hV_fin : volume V ≠ ⊤ := ne_top_of_le_ne_top
        (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top) (measure_mono Set.inter_subset_right)
      have hIoo_sub_V : ∀ y ∈ K, Set.Ioo (y - δ) (y + δ) ⊆ V := fun y hy E hE =>
        ⟨hδsub y hy hE, by linarith [(hKR hy).1, hE.1], by linarith [(hKR hy).2, hE.2]⟩
      let ε : ℕ → ℝ := fun m =>
        (48 / Real.pi) * (t m)⁻¹ ^ 2 * Real.exp (-(1 / 192 : ℝ) * t m * (L m : ℝ))
      have hstep : ∀ᶠ m in atTop,
          ENNReal.ofReal ((2 / Real.pi) * Real.arctan (δ / t m)) * μ K ≤
            (∫⁻ E in U, ENNReal.ofReal (q m E) ∂volume) + ENNReal.ofReal (ε m) * volume V := by
        have ht1_ev : ∀ᶠ m in atTop, t m ≤ 1 := by
          filter_upwards [Filter.eventually_atTop.mpr ((Metric.tendsto_atTop.mp ht_zero) 1 zero_lt_one)] with m hm
          rw [Real.dist_eq, sub_zero, abs_of_pos (ht_pos m)] at hm; exact hm.le
        filter_upwards [hL_large, ht1_ev] with m hLm htm1
        have htm_pos : 0 < t m := ht_pos m
        let p_m : ℝ → ℝ := fun E => (1 / Real.pi) * (⟪siteBasis x,
          resolvent3D σ ω ((E : ℂ) + Complex.I * (t m : ℂ)) (siteBasis x)⟫_ℂ).im
        have hpm_le : ∀ E : ℝ, ENNReal.ofReal (p_m E) ≤ ENNReal.ofReal (q m E) + ENNReal.ofReal (ε m) := fun E => by
          have him_diff := (Complex.sub_im _ _ ▸ Complex.abs_im_le_norm _).trans
            (norm_resolvent3D_sub_torusRes3D_le (L m) (hL m) σ ω E htm_pos htm1 hLm)
          have hq_nn : 0 ≤ q m E :=
            mul_nonneg (by positivity) (torusRes3D_diag_im_nonneg (L m) σ ω (by simp [htm_pos]) _)
          rw [← ENNReal.ofReal_add hq_nn (by dsimp only [ε]; positivity)]
          apply ENNReal.ofReal_le_ofReal
          have hmul := mul_le_mul_of_nonneg_left (abs_le.mp him_diff).2 (show (0 : ℝ) ≤ 1 / Real.pi by positivity)
          have hε_eq : 1 / Real.pi * (48 * (t m)⁻¹ ^ 2 * Real.exp (-(1 / 192 : ℝ) * t m * (L m : ℝ))) =
              ε m := by dsimp only [ε]; ring
          dsimp only [p_m, q]; linarith
        have hpm_eq : ∀ E : ℝ, ENNReal.ofReal (p_m E) =
            ∫⁻ y, ENNReal.ofReal ((1 / Real.pi) * (t m / ((y - E) ^ 2 + (t m) ^ 2))) ∂μ := fun E => by
          have hcont : Continuous (fun y : ℝ => (1 / Real.pi) * (t m / ((y - E) ^ 2 + (t m) ^ 2))) :=
            continuous_const.mul (continuous_const.div
              (((continuous_id.sub continuous_const).pow 2).add continuous_const) (fun y => by positivity))
          have hint : Integrable (fun y : ℝ => (1 / Real.pi) * (t m / ((y - E) ^ 2 + (t m) ^ 2))) μ :=
            Integrable.of_bound hcont.aestronglyMeasurable ((1 / Real.pi) * (t m)⁻¹) (ae_of_all _ fun y => by
              rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              rw [div_le_iff₀ (by positivity)]
              calc t m = (t m)⁻¹ * (t m) ^ 2 := by field_simp [htm_pos.ne']
                _ ≤ (t m)⁻¹ * ((y - E) ^ 2 + (t m) ^ 2) := mul_le_mul_of_nonneg_left (by nlinarith) (by positivity))
          rw [show p_m E = ∫ y, (1 / Real.pi) * (t m / ((y - E) ^ 2 + (t m) ^ 2)) ∂μ by
              dsimp only [p_m]; rw [im_resolvent3D_eq_poisson_integral σ ω x E htm_pos, ← integral_const_mul],
            MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun y => by positivity)]
        have hmeas_kern : Measurable (fun p : ℝ × ℝ =>
            ENNReal.ofReal ((1 / Real.pi) * (t m / ((p.2 - p.1) ^ 2 + (t m) ^ 2)))) :=
          ENNReal.measurable_ofReal.comp (continuous_const.mul (continuous_const.div
            (((continuous_snd.sub continuous_fst).pow 2).add continuous_const)
            (fun p => ne_of_gt (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos htm_pos))))).measurable
        have htonelli : ∫⁻ E in V, ENNReal.ofReal (p_m E) ∂volume =
            ∫⁻ y, (∫⁻ E in V, ENNReal.ofReal ((1 / Real.pi) * (t m / ((y - E) ^ 2 + (t m) ^ 2))) ∂volume) ∂μ := by
          simp_rw [hpm_eq]; exact lintegral_lintegral_swap hmeas_kern.aemeasurable
        calc ENNReal.ofReal ((2 / Real.pi) * Real.arctan (δ / t m)) * μ K
            = ∫⁻ _ in K, ENNReal.ofReal ((2 / Real.pi) * Real.arctan (δ / t m)) ∂μ := (setLIntegral_const _ _).symm
          _ ≤ ∫⁻ y in K, (∫⁻ E in V, ENNReal.ofReal ((1 / Real.pi) * (t m / ((y - E) ^ 2 + (t m) ^ 2))) ∂volume) ∂μ :=
              setLIntegral_mono_ae' hK.measurableSet (ae_of_all _ fun y hy => by
                rw [← setLIntegral_poisson_Ioo y htm_pos hδpos]; exact lintegral_mono_set (hIoo_sub_V y hy))
          _ ≤ ∫⁻ E in V, ENNReal.ofReal (p_m E) ∂volume := by rw [htonelli]; exact setLIntegral_le_lintegral K _
          _ ≤ ∫⁻ E in V, (ENNReal.ofReal (q m E) + ENNReal.ofReal (ε m)) ∂volume := lintegral_mono hpm_le
          _ = (∫⁻ E in V, ENNReal.ofReal (q m E) ∂volume) + ENNReal.ofReal (ε m) * volume V := by
              rw [lintegral_add_right _ measurable_const, setLIntegral_const]
          _ ≤ (∫⁻ E in U, ENNReal.ofReal (q m E) ∂volume) + ENNReal.ofReal (ε m) * volume V :=
              add_le_add (lintegral_mono_set Set.inter_subset_left) le_rfl
      have hLHS_tend : Tendsto (fun m => ENNReal.ofReal ((2 / Real.pi) * Real.arctan (δ / t m)) * μ K) atTop (𝓝 (μ K)) := by
        have hdiv_top : Tendsto (fun m => δ / t m) atTop atTop := by
          rw [Filter.tendsto_atTop]; intro M; let M' := max M 1
          obtain ⟨N0, hN0⟩ := (Metric.tendsto_atTop.mp ht_zero) (δ / M') (by positivity)
          rw [Filter.eventually_atTop]; refine ⟨N0, fun m hm => ?_⟩
          have htm := hN0 m hm; rw [Real.dist_eq, sub_zero, abs_of_pos (ht_pos m)] at htm
          exact le_trans (le_max_left M 1) ((le_div_iff₀ (ht_pos m)).mpr (by
            linarith [(lt_div_iff₀ (show (0 : ℝ) < M' by positivity)).mp htm]))
        have hcoef : Tendsto (fun m => (2 / Real.pi) * Real.arctan (δ / t m)) atTop (𝓝 1) := by
          have hmul := ((Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp hdiv_top).const_mul (2 / Real.pi)
          rwa [show (2 / Real.pi) * (Real.pi / 2) = 1 by field_simp [Real.pi_pos.ne']] at hmul
        have hofR : Tendsto (fun m => ENNReal.ofReal ((2 / Real.pi) * Real.arctan (δ / t m))) atTop (𝓝 1) := by
          simpa only [Function.comp_def, ENNReal.ofReal_one] using
            ENNReal.continuous_ofReal.continuousAt.tendsto.comp hcoef
        simpa only [one_mul] using ENNReal.Tendsto.mul_const hofR (Or.inr (measure_ne_top μ K))
      have hεV_tend : Tendsto (fun m => ENNReal.ofReal (ε m) * volume V) atTop (𝓝 0) := by
        have hε0 : Tendsto ε atTop (𝓝 0) := by
          simpa only [ε, mul_zero, mul_assoc] using hvanish.const_mul (48 / Real.pi)
        have hofR : Tendsto (fun m => ENNReal.ofReal (ε m)) atTop (𝓝 0) := by
          simpa only [Function.comp_def, ENNReal.ofReal_zero] using
            ENNReal.continuous_ofReal.continuousAt.tendsto.comp hε0
        simpa only [zero_mul] using ENNReal.Tendsto.mul_const hofR (Or.inr hV_fin)
      have hlim_le := Filter.liminf_le_liminf hstep (by isBoundedDefault) (by isBoundedDefault)
      rw [hLHS_tend.liminf_eq] at hlim_le
      exact le_trans hlim_le (ennreal_liminf_add_le_of_tendsto_zero hεV_tend)
    · rw [Set.not_nonempty_iff_eq_empty.mp hKne, measure_empty]; exact bot_le
  -- Exhaust open set U by increasing compact subsets K_n
  by_cases hUc : Uᶜ.Nonempty
  · let K : ℕ → Set ℝ := fun n =>
      Set.Icc (-((n : ℝ) + 1)) ((n : ℝ) + 1) ∩ {y : ℝ | 1 / ((n : ℝ) + 1) ≤ Metric.infDist y Uᶜ}
    have hK_compact : ∀ n, IsCompact (K n) := fun n =>
      isCompact_Icc.inter_right (isClosed_le continuous_const (Metric.continuous_infDist_pt Uᶜ))
    have hK_sub : ∀ n, K n ⊆ U := fun n y hy => by
      by_contra hnot
      have h0 : Metric.infDist y Uᶜ = 0 := Metric.infDist_zero_of_mem hnot
      have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      have h2 : 1 / ((n : ℝ) + 1) ≤ Metric.infDist y Uᶜ := hy.2
      rw [h0] at h2
      linarith
    have hK_mono : Monotone K := fun m n hmn y hy => by
      have hmnR : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast hmn
      refine ⟨⟨by linarith [hy.1.1], by linarith [hy.1.2]⟩, ?_⟩
      have hinv : 1 / ((n : ℝ) + 1) ≤ 1 / ((m : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by linarith)
      exact le_trans hinv hy.2
    have hK_union : (⋃ n : ℕ, K n) = U := by
      ext y
      simp only [Set.mem_iUnion]
      constructor
      · rintro ⟨n, hn⟩; exact hK_sub n hn
      · intro hy
        have hpos : 0 < Metric.infDist y Uᶜ := hinfDist_pos hUc y hy
        obtain ⟨n1, hn1⟩ := exists_nat_gt |y|
        obtain ⟨n2, hn2⟩ := exists_nat_one_div_lt hpos
        let n := max n1 n2
        refine ⟨n, ⟨?_, ?_⟩⟩
        · have hn1le : (n1 : ℝ) ≤ (n : ℝ) + 1 := by
            exact_mod_cast le_trans (le_max_left n1 n2) (Nat.le_succ n)
          have hyabs := abs_le.mp (le_trans hn1.le hn1le)
          exact ⟨by linarith [hyabs.1], by linarith [hyabs.2]⟩
        · have hinv : 1 / ((n : ℝ) + 1) ≤ 1 / ((n2 : ℝ) + 1) :=
            one_div_le_one_div_of_le (by positivity)
              (by exact_mod_cast Nat.add_le_add_right (le_max_right n1 n2) 1)
          exact le_trans hinv hn2.le
    conv_lhs => rw [← hK_union, hK_mono.measure_iUnion]
    exact iSup_le fun n => hcompact (K n) (hK_compact n) (hK_sub n)
  · rw [Set.not_nonempty_iff_eq_empty, Set.compl_empty_iff] at hUc
    have hK_union : (⋃ n : ℕ, Set.Icc (-((n : ℝ) + 1)) ((n : ℝ) + 1)) = Set.univ := by
      ext y; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
      obtain ⟨n, hn⟩ := exists_nat_gt |y|
      refine ⟨n, ?_⟩
      have := abs_le.mp (le_of_lt hn)
      exact ⟨by linarith, by linarith⟩
    have hmono : Monotone (fun n : ℕ => Set.Icc (-((n : ℝ) + 1)) ((n : ℝ) + 1)) := by
      intro m n hmn y hy
      have hmnR : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast hmn
      exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
    conv_lhs => rw [hUc, ← hK_union, hmono.measure_iUnion]
    exact iSup_le fun n => hcompact _ isCompact_Icc (by rw [hUc]; exact Set.subset_univ _)

/-- **Purely Absolutely Continuous Spectrum from Torus Stretched-Exp Orlicz Bound:**
Direct composition of `spectralMeasure_le_liminf_torus_poisson` with
`AndersonTools.Freedman.singularPart_eq_zero_of_stretched_exp_orlicz`. -/
theorem spectralMeasure_singularPart_eq_zero_of_torus_orlicz
    (σ : ℝ) (ω : Config3D) (x : Site3D)
    (L : ℕ → ℕ) [∀ m, NeZero (L m)] (hL : ∀ m, 8 ≤ L m)
    (t : ℕ → ℝ) (ht_pos : ∀ m, 0 < t m) (ht_zero : Tendsto t atTop (𝓝 0))
    (hvanish : Tendsto (fun m => (t m)⁻¹ ^ 2 * Real.exp (-(1 / 192 : ℝ) * t m * (L m : ℝ)))
      atTop (𝓝 0))
    {I : Set ℝ} (hI : IsOpen I) {c ζ M : ℝ} (hc : 0 < c) (hζ : 0 < ζ) (hM : 0 ≤ M)
    (horlicz : ∀ m : ℕ,
      let qm := fun E : ℝ => (1 / Real.pi) *
        (torusRes3D (L m) σ ω ((E : ℂ) + Complex.I * (t m : ℂ))
          (projTorus (L m) x) (projTorus (L m) x)).im
      ∫⁻ E in I, ENNReal.ofReal (qm E *
        AndersonTools.Freedman.stretchedExpLogWeight c ζ (qm E)) ∂volume ≤
          ENNReal.ofReal M) :
    AndersonTools.Freedman.IsPurelyACOn (spectralMeasure σ ω x) I ∧
      (spectralMeasure σ ω x).singularPart volume I = 0 := by
  let q : ℕ → ℝ → ℝ := fun m E =>
    (1 / Real.pi) * (torusRes3D (L m) σ ω ((E : ℂ) + Complex.I * (t m : ℂ))
      (projTorus (L m) x) (projTorus (L m) x)).im
  have hq_nn : ∀ m E, 0 ≤ q m E := fun m E =>
    mul_nonneg (by positivity) (torusRes3D_diag_im_nonneg (L m) σ ω (by simp [ht_pos m]) _)
  exact AndersonTools.Freedman.singularPart_eq_zero_of_stretched_exp_orlicz
    hI hc hζ hM hq_nn horlicz fun U hU _ =>
      spectralMeasure_le_liminf_torus_poisson σ ω x L hL t ht_pos ht_zero hvanish hU

/-!
## Section 4: Almost-Sure Full Spectrum on `(-6 + σ, 6 + σ)`
-/

/-- 1D symmetric integer interval `{-R, …, R}` of cardinality `2R + 1`. -/
private def interval3D (R : ℕ) : Finset ℤ :=
  (Finset.range (2 * R + 1)).image fun k : ℕ => (k : ℤ) - (R : ℤ)

private lemma mem_interval3D {R : ℕ} {a : ℤ} : a ∈ interval3D R ↔ a.natAbs ≤ R := by
  simp only [interval3D, Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨k, hk, rfl⟩; omega
  · intro ha
    refine ⟨(a + (R : ℤ)).toNat, by omega, by omega⟩

private lemma card_interval3D (R : ℕ) : (interval3D R).card = 2 * R + 1 := by
  rw [interval3D, Finset.card_image_of_injective _ (fun a b h => by omega), Finset.card_range]

/-- Finite 3D lattice cube `{y ∈ ℤ³ | linfDist3D y x₀ ≤ R}` of side `2R + 1`. -/
def cube3D (x₀ : Site3D) (R : ℕ) : Finset Site3D :=
  ((interval3D R ×ˢ interval3D R) ×ˢ interval3D R).image
    fun p => ![x₀ 0 + p.1.1, x₀ 1 + p.1.2, x₀ 2 + p.2]

lemma mem_cube3D {x₀ : Site3D} {R : ℕ} {y : Site3D} :
    y ∈ cube3D x₀ R ↔ linfDist3D y x₀ ≤ R := by
  simp only [cube3D, Finset.mem_image, Finset.mem_product, mem_interval3D]
  constructor
  · rintro ⟨⟨⟨a, b⟩, c⟩, ⟨⟨ha, hb⟩, hc⟩, rfl⟩
    unfold linfDist3D
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    have h0 : (x₀ 0 + a - x₀ 0).natAbs = a.natAbs := by congr 1; ring
    have h1 : (x₀ 1 + b - x₀ 1).natAbs = b.natAbs := by congr 1; ring
    have h2 : (x₀ 2 + c - x₀ 2).natAbs = c.natAbs := by congr 1; ring
    rw [h0, h1, h2]
    exact max_le ha (max_le hb hc)
  · intro hy
    unfold linfDist3D at hy
    have h0 : (y 0 - x₀ 0).natAbs ≤ R := le_trans (le_max_left _ _) hy
    have h1 : (y 1 - x₀ 1).natAbs ≤ R := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hy
    have h2 : (y 2 - x₀ 2).natAbs ≤ R := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hy
    refine ⟨⟨⟨y 0 - x₀ 0, y 1 - x₀ 1⟩, y 2 - x₀ 2⟩, ⟨⟨h0, h1⟩, h2⟩, ?_⟩
    funext i
    fin_cases i <;> simp

lemma card_cube3D (x₀ : Site3D) (R : ℕ) : (cube3D x₀ R).card = (2 * R + 1) ^ 3 := by
  have hinj : Function.Injective (fun p : (ℤ × ℤ) × ℤ => ![x₀ 0 + p.1.1, x₀ 1 + p.1.2, x₀ 2 + p.2]) := by
    intro p q h
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    have h2 := congrFun h 2
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h0 h1 h2
    exact Prod.ext (Prod.ext (by omega) (by omega)) (by omega)
  rw [cube3D, Finset.card_image_of_injective _ hinj, Finset.card_product, Finset.card_product,
    card_interval3D]
  ring

/-- Deterministic Weyl trial wave on an all-`true` cube `cube3D x₀ R`: forces positive local
spectral mass in `(E₀ - r, E₀ + r)` whenever `E₀ ∈ [-6 + σ, 6 + σ]` and `2232 < r^2 * R`. -/
lemma exists_site_spectralMeasure_Ioo_pos_of_allTrue_cube
    (σ : ℝ) (ω : Config3D) (x₀ : Site3D) {R : ℕ} (hR : 1 ≤ R)
    (hcube : ∀ y ∈ cube3D x₀ R, ω y = true)
    {E₀ r : ℝ} (hE_lo : -6 + σ ≤ E₀) (hE_hi : E₀ ≤ 6 + σ)
    (hr : 0 < r) (hRbig : (2232 : ℝ) < r ^ 2 * (R : ℝ)) :
    ∃ x ∈ cube3D x₀ R, 0 < spectralMeasure σ ω x (Set.Ioo (E₀ - r) (E₀ + r)) := by
  let θ : ℝ := Real.arccos ((σ - E₀) / 6)
  have hcos : Real.cos θ = (σ - E₀) / 6 := Real.cos_arccos (by linarith) (by linarith)
  let phase : Site3D → ℂ := fun y =>
    Complex.exp ((((θ * ((y 0 + y 1 + y 2 : ℤ) : ℝ)) : ℝ) : ℂ) * Complex.I)
  have hphase_norm : ∀ y : Site3D, ‖phase y‖ = 1 := fun y => Complex.norm_exp_ofReal_mul_I _
  have hphase_step : ∀ y : Site3D, ∑ k : Fin 6, phase (y - unitStep3D k) = ((σ - E₀ : ℝ) : ℂ) * phase y := fun y => by
    have hshift : ∀ (d : ℤ) (z : Site3D), z 0 + z 1 + z 2 = y 0 + y 1 + y 2 + d →
        phase z = Complex.exp ((((θ * (d : ℝ) : ℝ) : ℂ) * Complex.I)) * phase y := fun d z hz => by
      dsimp only [phase]; rw [← Complex.exp_add]; congr 1
      have hzR : ((z 0 + z 1 + z 2 : ℤ) : ℝ) = ((y 0 + y 1 + y 2 : ℤ) : ℝ) + (d : ℝ) := by exact_mod_cast hz
      rw [hzR]; push_cast; ring
    have h0 : phase (y - unitStep3D 0) = Complex.exp (-((θ : ℂ) * Complex.I)) * phase y := by
      simpa using hshift (-1) (y - unitStep3D 0) (by simp [unitStep3D]; ring)
    have h1 : phase (y - unitStep3D 1) = Complex.exp ((θ : ℂ) * Complex.I) * phase y := by
      simpa using hshift 1 (y - unitStep3D 1) (by simp [unitStep3D]; ring)
    have h2 : phase (y - unitStep3D 2) = Complex.exp (-((θ : ℂ) * Complex.I)) * phase y := by
      simpa using hshift (-1) (y - unitStep3D 2) (by simp [unitStep3D]; ring)
    have h3 : phase (y - unitStep3D 3) = Complex.exp ((θ : ℂ) * Complex.I) * phase y := by
      simpa using hshift 1 (y - unitStep3D 3) (by simp [unitStep3D]; ring)
    have h4 : phase (y - unitStep3D 4) = Complex.exp (-((θ : ℂ) * Complex.I)) * phase y := by
      simpa using hshift (-1) (y - unitStep3D 4) (by simp [unitStep3D]; ring)
    have h5 : phase (y - unitStep3D 5) = Complex.exp ((θ : ℂ) * Complex.I) * phase y := by
      simpa using hshift 1 (y - unitStep3D 5) (by simp [unitStep3D]; ring)
    rw [Fin.sum_univ_six, h0, h1, h2, h3, h4, h5]
    have hexp_cos : Complex.exp ((θ : ℂ) * Complex.I) + Complex.exp (-((θ : ℂ) * Complex.I)) =
        2 * ((Real.cos θ : ℝ) : ℂ) := by rw [Complex.ofReal_cos, Complex.cos]; ring
    rw [show ((σ - E₀ : ℝ) : ℂ) = 6 * ((Real.cos θ : ℝ) : ℂ) by rw [hcos]; push_cast; ring]
    calc Complex.exp (-((θ : ℂ) * Complex.I)) * phase y + Complex.exp ((θ : ℂ) * Complex.I) * phase y +
          Complex.exp (-((θ : ℂ) * Complex.I)) * phase y + Complex.exp ((θ : ℂ) * Complex.I) * phase y +
          Complex.exp (-((θ : ℂ) * Complex.I)) * phase y + Complex.exp ((θ : ℂ) * Complex.I) * phase y
        = 3 * (Complex.exp ((θ : ℂ) * Complex.I) + Complex.exp (-((θ : ℂ) * Complex.I))) * phase y := by ring
      _ = 3 * (2 * ((Real.cos θ : ℝ) : ℂ)) * phase y := by rw [hexp_cos]
      _ = 6 * ((Real.cos θ : ℝ) : ℂ) * phase y := by ring
  let ψ : Hilb3D := ∑ y ∈ cube3D x₀ R, phase y • siteBasis y
  have hψ_apply : ∀ y : Site3D, ψ y = if y ∈ cube3D x₀ R then phase y else 0 := fun y => by
    dsimp only [ψ]; rw [hilb3D_finset_sum_apply]
    by_cases hy : y ∈ cube3D x₀ R
    · rw [ite_eq_left hy, Finset.sum_eq_single y (fun _ _ h => by simp [siteBasis_apply, Ne.symm h])
        (fun h => absurd hy h)]; simp [siteBasis_apply]
    · rw [ite_eq_right hy]; exact Finset.sum_eq_zero fun w hw => by
        simp [siteBasis_apply, show y ≠ w from fun h => hy (h ▸ hw)]
  have hψ_supp : ∀ y : Site3D, y ∉ cube3D x₀ R → ψ y = 0 := fun y hy => by rw [hψ_apply, ite_eq_right hy]
  have hψ_norm_sq : ‖ψ‖ ^ 2 = ((2 * R + 1 : ℕ) : ℝ) ^ 3 := by
    dsimp only [ψ]
    rw [hilb3D_siteBasis_sum_norm_sq]
    simp only [hphase_norm, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one, card_cube3D, Nat.cast_pow]
  let φ : Hilb3D := (ham3D σ ω - (E₀ : ℂ) • 1) ψ
  let shell : Finset Site3D := cube3D x₀ (R + 1) \ cube3D x₀ (R - 1)
  have hφ_apply : ∀ y : Site3D, φ y =
      -(∑ k : Fin 6, ψ (y - unitStep3D k)) + ((σ : ℂ) * (signVal (ω y) : ℂ) - (E₀ : ℂ)) * ψ y := fun y => by
    change (ham3D σ ω ψ) y - (E₀ : ℂ) * ψ y = _; rw [ham3D_apply]; ring
  have hφ_supp : ∀ y : Site3D, y ∉ shell → φ y = 0 := fun y hy => by
    simp only [shell, Finset.mem_sdiff, mem_cube3D, not_and, not_le] at hy
    by_cases hy_big : linfDist3D y x₀ ≤ R + 1
    · have hy_in : linfDist3D y x₀ ≤ R - 1 := by have := hy hy_big; omega
      have hy_cube : y ∈ cube3D x₀ R := mem_cube3D.mpr (by omega)
      have hnb_cube : ∀ k : Fin 6, y - unitStep3D k ∈ cube3D x₀ R := fun k => mem_cube3D.mpr (by
        have := linfDist3D_triangle (y - unitStep3D k) y x₀; have := linfDist3D_sub_step_le y k; omega)
      rw [hφ_apply, hψ_apply y, ite_eq_left hy_cube, hcube y hy_cube,
        Finset.sum_congr rfl fun k _ => by rw [hψ_apply, ite_eq_left (hnb_cube k)], hphase_step y, signVal]
      simp only [↓reduceIte, Complex.ofReal_one, mul_one, Complex.ofReal_sub]; ring
    · push Not at hy_big
      have hnb_out : ∀ k : Fin 6, y - unitStep3D k ∉ cube3D x₀ R := fun k => by
        rw [mem_cube3D]; have := linfDist3D_triangle y (y - unitStep3D k) x₀
        have : linfDist3D y (y - unitStep3D k) ≤ 1 := by rw [linfDist3D_symm]; exact linfDist3D_sub_step_le y k
        omega
      rw [hφ_apply, hψ_apply y, ite_eq_right (by rw [mem_cube3D]; omega), mul_zero, add_zero, neg_eq_zero]
      exact Finset.sum_eq_zero fun k _ => by rw [hψ_apply, ite_eq_right (hnb_out k)]
  have hφ_pt : ∀ y : Site3D, ‖φ y‖ ≤ 12 := fun y => by
    rw [hφ_apply]
    have h1 : ‖-(∑ k : Fin 6, ψ (y - unitStep3D k))‖ ≤ 6 := by
      rw [norm_neg]
      calc ‖∑ k : Fin 6, ψ (y - unitStep3D k)‖ ≤ ∑ k : Fin 6, ‖ψ (y - unitStep3D k)‖ := norm_sum_le _ _
        _ ≤ ∑ _k : Fin 6, (1 : ℝ) := Finset.sum_le_sum fun k _ => by
            rw [hψ_apply]; split_ifs
            · exact (hphase_norm _).le
            · simp
        _ = 6 := by norm_num
    have h2 : ‖((σ : ℂ) * (signVal (ω y) : ℂ) - (E₀ : ℂ)) * ψ y‖ ≤ 6 := by
      rw [hψ_apply]; split_ifs with hy
      · rw [hcube y hy, signVal]
        simp only [↓reduceIte, Complex.ofReal_one, mul_one, norm_mul, hphase_norm, mul_one,
          ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
        exact abs_le.mpr ⟨by linarith, by linarith⟩
      · simp
    exact (norm_add_le _ _).trans (by linarith)
  have hφ_sum : φ = ∑ y ∈ shell, (φ y) • siteBasis y := by
    ext y; rw [hilb3D_finset_sum_apply]
    by_cases hy : y ∈ shell
    · rw [Finset.sum_eq_single y (fun _ _ h => by simp [siteBasis_apply, Ne.symm h]) (fun h => absurd hy h)]
      simp [siteBasis_apply]
    · rw [hφ_supp y hy]; exact (Finset.sum_eq_zero fun w hw => by
        simp [siteBasis_apply, show y ≠ w from fun h => hy (h ▸ hw)]).symm
  have hφ_norm_sq : ‖φ‖ ^ 2 ≤ (shell.card : ℝ) * 144 := by
    have hsq : ‖φ‖ ^ 2 = ∑ y ∈ shell, ‖φ y‖ ^ 2 := by
      conv_lhs => rw [hφ_sum]
      exact hilb3D_siteBasis_sum_norm_sq shell (fun y => φ y)
    rw [hsq]
    calc ∑ y ∈ shell, ‖φ y‖ ^ 2 ≤ ∑ _y ∈ shell, (144 : ℝ) := Finset.sum_le_sum fun y _ => by
          have := hφ_pt y; nlinarith [norm_nonneg (φ y)]
      _ = (shell.card : ℝ) * 144 := by simp
  have hshell_card : (shell.card : ℝ) ≤ 124 * (R : ℝ) ^ 2 := by
    have hsub : cube3D x₀ (R - 1) ⊆ cube3D x₀ (R + 1) := fun y hy => by rw [mem_cube3D] at hy ⊢; omega
    have hle_nat : shell.card ≤ 124 * R ^ 2 := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, card_cube3D, card_cube3D]
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hR
      rw [show 2 * (m + 1 - 1) + 1 = 2 * m + 1 by omega]
      have h3 : (2 * m + 1) ^ 3 + (48 * (m + 1) ^ 2 + 48 * (m + 1) + 28) = (2 * (m + 1 + 1) + 1) ^ 3 := by ring
      have h4 : (2 * (m + 1 + 1) + 1) ^ 3 - (2 * m + 1) ^ 3 = 48 * (m + 1) ^ 2 + 48 * (m + 1) + 28 := by omega
      rw [h4]
      have hsq : m + 1 ≤ (m + 1) ^ 2 := Nat.le_self_pow (by norm_num) (m + 1)
      have h1 : 1 ≤ (m + 1) ^ 2 := le_trans (Nat.succ_le_succ (Nat.zero_le m)) hsq
      omega
    exact_mod_cast hle_nat
  have hlt : ‖φ‖ < r * ‖ψ‖ := by
    have hR1 : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR
    have hψ_ge : 8 * (R : ℝ) ^ 3 ≤ ‖ψ‖ ^ 2 := by rw [hψ_norm_sq]; push_cast; nlinarith
    have hsq_lt : ‖φ‖ ^ 2 < (r * ‖ψ‖) ^ 2 := by
      calc ‖φ‖ ^ 2 ≤ (shell.card : ℝ) * 144 := hφ_norm_sq
        _ ≤ (124 * (R : ℝ) ^ 2) * 144 := mul_le_mul_of_nonneg_right hshell_card (by norm_num)
        _ = 2232 * (8 * (R : ℝ) ^ 2) := by ring
        _ < (r ^ 2 * (R : ℝ)) * (8 * (R : ℝ) ^ 2) := mul_lt_mul_of_pos_right hRbig (by positivity)
        _ = r ^ 2 * (8 * (R : ℝ) ^ 3) := by ring
        _ ≤ r ^ 2 * ‖ψ‖ ^ 2 := mul_le_mul_of_nonneg_left hψ_ge (sq_nonneg r)
        _ = (r * ‖ψ‖) ^ 2 := by ring
    nlinarith [norm_nonneg φ, norm_nonneg ψ, mul_nonneg hr.le (norm_nonneg ψ)]
  exact spectralMeasure_Ioo_pos_of_approx_eigenvector σ ω (cube3D x₀ R) ψ hψ_supp E₀ hr hlt

private lemma bernoulliHalf_singleton (b : Bool) : bernoulliHalf {b} = 1 / 2 := by
  cases b <;>
    simp [bernoulliHalf, Measure.dirac_apply' _ (MeasurableSet.singleton _)]

private lemma bernoulliMeasure3D_preimage_restrict_singleton (S : Finset Site3D) (g : S → Bool) :
    bernoulliMeasure3D (S.restrict ⁻¹' ({g} : Set (S → Bool))) = (1 / 2 : ℝ≥0∞) ^ S.card := by
  have hm_r : Measurable (S.restrict : Config3D → S → Bool) :=
    measurable_pi_iff.mpr fun i => measurable_pi_apply i.1
  rw [← Measure.map_apply hm_r (MeasurableSet.singleton g), bernoulliMeasure3D,
    Measure.infinitePi_map_restrict, ← Set.univ_pi_singleton, Measure.pi_pi]
  simp only [bernoulliHalf_singleton, Finset.prod_const, Finset.card_univ, Fintype.card_coe]

private lemma bernoulliMeasure3D_preimage_restrict_finset (S : Finset Site3D)
    (F : Finset (S → Bool)) :
    bernoulliMeasure3D (S.restrict ⁻¹' (F : Set (S → Bool))) =
      (F.card : ℝ≥0∞) * (1 / 2 : ℝ≥0∞) ^ S.card := by
  have hm_r : Measurable (S.restrict : Config3D → S → Bool) :=
    measurable_pi_iff.mpr fun i => measurable_pi_apply i.1
  have hEq : (S.restrict : Config3D → S → Bool) ⁻¹' (F : Set (S → Bool)) =
      ⋃ g ∈ F, (S.restrict : Config3D → S → Bool) ⁻¹' ({g} : Set (S → Bool)) := by
    ext ω; simp
  rw [hEq, measure_biUnion_finset]
  · simp only [bernoulliMeasure3D_preimage_restrict_singleton, Finset.sum_const, nsmul_eq_mul]
  · intro g1 _ g2 _ hne
    exact Disjoint.preimage _ (Set.disjoint_singleton.mpr hne)
  · intro g _
    exact (MeasurableSet.singleton g).preimage hm_r

/-- Center of the `n`-th disjoint cube of radius `R` along the first coordinate axis. -/
private def cubeCenter (R n : ℕ) : Site3D :=
  ![(n : ℤ) * (2 * (R : ℤ) + 1), 0, 0]

/-- Almost surely under `bernoulliMeasure3D`, there exists a lattice cube of radius `R` on which
every Bernoulli variable equals `true`. -/
lemma ae_exists_allTrue_cube (R : ℕ) :
    ∀ᵐ ω ∂bernoulliMeasure3D, ∃ n : ℕ, ∀ y ∈ cube3D (cubeCenter R n) R, ω y = true := by
  let Q : ℕ → Finset Site3D := fun n => cube3D (cubeCenter R n) R
  have hQ_disj : ∀ m n : ℕ, m ≠ n → Disjoint (Q m) (Q n) := by
    have hlt_disj : ∀ m n : ℕ, m < n → Disjoint (Q m) (Q n) := fun m n hlt => by
      rw [Finset.disjoint_left]; intro y hym hyn
      rw [mem_cube3D] at hym hyn
      have h0m : (y 0 - (m : ℤ) * (2 * (R : ℤ) + 1)).natAbs ≤ R := by
        simpa [cubeCenter] using le_trans (le_max_left _ _) hym
      have h0n : (y 0 - (n : ℤ) * (2 * (R : ℤ) + 1)).natAbs ≤ R := by
        simpa [cubeCenter] using le_trans (le_max_left _ _) hyn
      have hmn1 : ((m : ℤ) + 1) * (2 * (R : ℤ) + 1) ≤ (n : ℤ) * (2 * (R : ℤ) + 1) := by
        have : (m : ℤ) + 1 ≤ (n : ℤ) := by exact_mod_cast hlt
        nlinarith
      linarith [(by omega : y 0 - (m : ℤ) * (2 * (R : ℤ) + 1) ≤ (R : ℤ)),
        (by omega : -(R : ℤ) ≤ y 0 - (n : ℤ) * (2 * (R : ℤ) + 1))]
    intro m n hmn
    rcases lt_or_gt_of_ne hmn with h | h
    · exact hlt_disj m n h
    · exact (hlt_disj n m h).symm
  let K : ℕ := (2 * R + 1) ^ 3
  have hQ_card : ∀ n, (Q n).card = K := fun n => card_cube3D (cubeCenter R n) R
  let S : ℕ → Finset Site3D := fun N => (Finset.range N).biUnion Q
  have hS_disj : ∀ N, Disjoint (S N) (Q N) := fun N =>
    Finset.disjoint_left.mpr fun y hyS hyQ => by
      rcases Finset.mem_biUnion.mp hyS with ⟨n, hn, hyn⟩
      exact Finset.disjoint_left.mp (hQ_disj n N (ne_of_lt (Finset.mem_range.mp hn))) hyn hyQ
  have hS_succ : ∀ N, S (N + 1) = S N ∪ Q N := fun N => by
    simp only [S, Finset.range_add_one, Finset.biUnion_insert, Finset.union_comm]
  have hS_card : ∀ N, (S N).card = N * K := fun N => by
    induction N with
    | zero => simp [S]
    | succ N ih => rw [hS_succ, Finset.card_union_of_disjoint (hS_disj N), ih, hQ_card N]; ring
  let badFin : ∀ N : ℕ, Finset (S N → Bool) := fun N =>
    Finset.univ.filter fun g => ∀ n < N, ∃ y : S N, y.1 ∈ Q n ∧ g y = false
  have hbadFin_card : ∀ N, (badFin N).card = (2 ^ K - 1) ^ N := fun N => by
    induction N with
    | zero =>
      rw [show badFin 0 = Finset.univ by ext g; simp [badFin], Finset.card_univ, Fintype.card_fun, Fintype.card_coe]
      simp [S]
    | succ N ih =>
      have hsub_S : S N ⊆ S (N + 1) := by rw [hS_succ]; exact Finset.subset_union_left
      have hsub_Q : Q N ⊆ S (N + 1) := by rw [hS_succ]; exact Finset.subset_union_right
      let φ : (S (N + 1) → Bool) ≃ (S N → Bool) × (Q N → Bool) :=
        { toFun := fun g => (fun y => g ⟨y.1, hsub_S y.2⟩, fun y => g ⟨y.1, hsub_Q y.2⟩)
          invFun := fun p y => if hy : y.1 ∈ S N then p.1 ⟨y.1, hy⟩
            else p.2 ⟨y.1, (Finset.mem_union.mp (hS_succ N ▸ y.2)).resolve_left hy⟩
          left_inv := fun g => funext fun y => by by_cases hy : y.1 ∈ S N <;> simp [hy]
          right_inv := fun p => Prod.ext (funext fun y => by simp [y.2])
            (funext fun y => by simp [Finset.disjoint_right.mp (hS_disj N) y.2]) }
      let T : Finset ((S N → Bool) × (Q N → Bool)) := badFin N ×ˢ (Finset.univ.erase (fun _ : Q N => true))
      have hmem_iff : ∀ g : S (N + 1) → Bool, g ∈ badFin (N + 1) ↔ φ g ∈ T := fun g => by
        simp only [badFin, T, Finset.mem_filter, Finset.mem_univ, true_and, and_true, Finset.mem_product,
          Finset.mem_erase, ne_eq, φ, Equiv.coe_fn_mk]
        constructor
        · intro h
          refine ⟨fun n hn => ?_, fun hall => ?_⟩
          · obtain ⟨y, hyQ, hgf⟩ := h n (Nat.lt_succ_of_lt hn)
            exact ⟨⟨y.1, Finset.mem_biUnion.mpr ⟨n, Finset.mem_range.mpr hn, hyQ⟩⟩, hyQ, hgf⟩
          · obtain ⟨y, hyQ, hgf⟩ := h N (Nat.lt_succ_self N)
            have := congrFun hall ⟨y.1, hyQ⟩; simp [hgf] at this
        · rintro ⟨hprev, hne⟩ n hn
          rcases Nat.lt_succ_iff_lt_or_eq.mp hn with hlt | rfl
          · obtain ⟨y, hyQ, hgf⟩ := hprev n hlt; exact ⟨⟨y.1, hsub_S y.2⟩, hyQ, hgf⟩
          · by_contra hno; push Not at hno; apply hne; funext y
            cases hval : g ⟨y.1, hsub_Q y.2⟩
            · exact absurd hval (hno ⟨y.1, hsub_Q y.2⟩ y.2)
            · rfl
      rw [Finset.card_bij (fun g _ => φ g) (fun g hg => (hmem_iff g).mp hg) (fun _ _ _ _ h => φ.injective h)
          (fun p hp => ⟨φ.symm p, (hmem_iff _).mpr (by simpa using hp), φ.apply_symm_apply p⟩)]
      dsimp only [T]
      rw [Finset.card_product, ih, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
        Fintype.card_fun, Fintype.card_bool, Fintype.card_coe, hQ_card N, pow_succ]
  rw [ae_iff]
  let badAll : Set Config3D := {ω | ¬ ∃ n : ℕ, ∀ y ∈ Q n, ω y = true}
  change bernoulliMeasure3D badAll = 0
  have hle_N : ∀ N : ℕ, bernoulliMeasure3D badAll ≤
      ENNReal.ofReal ((((2 ^ K - 1 : ℕ) : ℝ) / ((2 ^ K : ℕ) : ℝ)) ^ N) := fun N => by
    have hsub : badAll ⊆ (S N).restrict ⁻¹' (badFin N : Set (S N → Bool)) := fun ω hω => by
      simp only [Set.mem_preimage, Finset.mem_coe, badFin, Finset.mem_filter, Finset.mem_univ, true_and]
      intro n hn
      have hnot : ¬ ∀ y ∈ Q n, ω y = true := fun hall => hω ⟨n, hall⟩
      push Not at hnot; obtain ⟨y, hyQ, hyne⟩ := hnot
      refine ⟨⟨y, Finset.mem_biUnion.mpr ⟨n, Finset.mem_range.mpr hn, hyQ⟩⟩, hyQ, ?_⟩
      change ω y = false; cases hval : ω y
      · rfl
      · exact absurd hval hyne
    calc bernoulliMeasure3D badAll
        ≤ bernoulliMeasure3D ((S N).restrict ⁻¹' (badFin N : Set (S N → Bool))) := measure_mono hsub
      _ = ((badFin N).card : ℝ≥0∞) * (1 / 2 : ℝ≥0∞) ^ (S N).card :=
          bernoulliMeasure3D_preimage_restrict_finset (S N) (badFin N)
      _ = (((2 ^ K - 1 : ℕ) : ℝ≥0∞) ^ N) * ((1 / 2 : ℝ≥0∞) ^ K) ^ N := by
          rw [hbadFin_card N, hS_card N, Nat.cast_pow, mul_comm N K, pow_mul]
      _ = ENNReal.ofReal ((((2 ^ K - 1 : ℕ) : ℝ) / ((2 ^ K : ℕ) : ℝ)) ^ N) := by
          rw [← mul_pow, ENNReal.ofReal_pow (by positivity)]; congr 1
          rw [ENNReal.ofReal_div_of_pos (by positivity : (0 : ℝ) < ((2 ^ K : ℕ) : ℝ)),
            ENNReal.ofReal_natCast, ENNReal.ofReal_natCast, one_div, ← ENNReal.inv_pow,
            ← div_eq_mul_inv, Nat.cast_pow, Nat.cast_ofNat]
  have hK_pos : 1 ≤ K := Nat.one_le_pow 3 (2 * R + 1) (by omega)
  have hratio_lt : ((2 ^ K - 1 : ℕ) : ℝ) / ((2 ^ K : ℕ) : ℝ) < 1 := by
    rw [div_lt_one (by positivity)]
    have h1 : 1 ≤ 2 ^ K := Nat.one_le_pow K 2 (by norm_num)
    exact_mod_cast (by omega : 2 ^ K - 1 < 2 ^ K)
  have htend_enn : Tendsto
      (fun N : ℕ => ENNReal.ofReal ((((2 ^ K - 1 : ℕ) : ℝ) / ((2 ^ K : ℕ) : ℝ)) ^ N)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, ENNReal.ofReal_zero] using
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hratio_lt)
  exact le_antisymm (ge_of_tendsto htend_enn (Eventually.of_forall hle_N)) bot_le

/-- **Almost-Sure Full Spectrum on `(-6 + σ, 6 + σ)`:**
almost surely under `bernoulliMeasure3D`, every nonempty open subinterval `(c, d) ⊆ (-6 + σ, 6 + σ)`
carries strictly positive spectral mass at some lattice site `x ∈ ℤ³`. -/
theorem ae_full_spectrum_open_interval (σ : ℝ) (hσ0 : 0 < σ) (hσ6 : σ < 6) :
    ∀ᵐ ω ∂bernoulliMeasure3D,
      ∀ c d : ℝ, -6 + σ ≤ c → c < d → d ≤ 6 + σ →
        ∃ x : Site3D, 0 < spectralMeasure σ ω x (Set.Ioo c d) := by
  have _ : 0 < σ ∧ σ < 6 := ⟨hσ0, hσ6⟩
  have hall : ∀ᵐ ω ∂bernoulliMeasure3D,
      ∀ R : ℕ, ∃ n : ℕ, ∀ y ∈ cube3D (cubeCenter R n) R, ω y = true :=
    ae_all_iff.mpr fun R => ae_exists_allTrue_cube R
  filter_upwards [hall] with ω hω
  intro c d hc hcd hd
  let E₀ : ℝ := (c + d) / 2
  let r : ℝ := (d - c) / 2
  have hr : 0 < r := by dsimp only [r]; linarith
  have hE_lo : -6 + σ ≤ E₀ := by dsimp only [E₀]; linarith
  have hE_hi : E₀ ≤ 6 + σ := by dsimp only [E₀]; linarith
  obtain ⟨R0, hR0⟩ := exists_nat_gt (2232 / r ^ 2)
  let R : ℕ := max R0 1
  have hR1 : 1 ≤ R := le_max_right R0 1
  have hRbig : (2232 : ℝ) < r ^ 2 * (R : ℝ) := by
    have hR_gt : 2232 / r ^ 2 < (R : ℝ) :=
      lt_of_lt_of_le hR0 (by exact_mod_cast le_max_left R0 1)
    have := (div_lt_iff₀ (sq_pos_of_pos hr)).mp hR_gt
    linarith
  obtain ⟨n, hn⟩ := hω R
  obtain ⟨x, _, hx_pos⟩ := exists_site_spectralMeasure_Ioo_pos_of_allTrue_cube
    σ ω (cubeCenter R n) hR1 hn hE_lo hE_hi hr hRbig
  have hIoo : Set.Ioo (E₀ - r) (E₀ + r) = Set.Ioo c d := by
    congr 1 <;> dsimp only [E₀, r] <;> ring
  rw [hIoo] at hx_pos
  exact ⟨x, hx_pos⟩

end

end Anderson3D.Operator
