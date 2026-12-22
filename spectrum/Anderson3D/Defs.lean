import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Data.ZMod.Basic
import Mathlib.Probability.ProductMeasure

/-!
# Anderson3D Shared Base Definitions (`Site3D`, `Config3D`, `bernoulliMeasure3D`, `Hilb3D`)

Canonical definitions for the formalization of
**3D Anderson–Bernoulli Purely Absolutely Continuous Spectrum**.

All other modules use these definitions.
-/

namespace Anderson3D

open MeasureTheory

/-- Three-dimensional cubic lattice `ℤ³`. -/
abbrev Site3D := Fin 3 → ℤ

/-- Periodic cubic torus `(ℤ / Lℤ)³`. -/
abbrev Torus3D (L : ℕ) := Fin 3 → ZMod L

/-- `ℓ¹` lattice distance on `ℤ³`. -/
def l1Dist3D (x y : Site3D) : ℕ :=
  ∑ i : Fin 3, Int.natAbs (x i - y i)

/-- `ℓ∞` lattice distance on `ℤ³`. -/
def linfDist3D (x y : Site3D) : ℕ :=
  max (Int.natAbs (x 0 - y 0)) (max (Int.natAbs (x 1 - y 1)) (Int.natAbs (x 2 - y 2)))

/-- Nearest-neighbor adjacency on `ℤ³` (6 neighbors per site). -/
def isAdj3D (x y : Site3D) : Prop :=
  l1Dist3D x y = 1

instance (x y : Site3D) : Decidable (isAdj3D x y) := by
  unfold isAdj3D; infer_instance

/-- Standard signed unit vectors `±e_i` on `ℤ³` (`Fin 6`). -/
def unitStep3D : Fin 6 → Site3D
  | 0 => ![1, 0, 0]
  | 1 => ![-1, 0, 0]
  | 2 => ![0, 1, 0]
  | 3 => ![0, -1, 0]
  | 4 => ![0, 0, 1]
  | 5 => ![0, 0, -1]

/-- Configuration space `Ω = {false, true}^{ℤ³}` of i.i.d. Bernoulli signs on `ℤ³`. -/
abbrev Config3D := Site3D → Bool

/-- Fair sign value `±1` associated with a Boolean site variable. -/
def signVal (b : Bool) : ℝ := if b then 1 else -1

/-- Equiprobable Bernoulli measure on `Bool`. -/
noncomputable def bernoulliHalf : Measure Bool :=
  (1 / 2 : ENNReal) • Measure.dirac true + (1 / 2 : ENNReal) • Measure.dirac false

instance : IsProbabilityMeasure bernoulliHalf where
  measure_univ := by
    simp only [bernoulliHalf, Measure.add_apply, Measure.smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, mul_one]
    exact ENNReal.add_halves 1

/-- Independent equiprobable product measure `ℙ` on `Ω = Bool^{ℤ³}`. -/
noncomputable def bernoulliMeasure3D : Measure Config3D :=
  Measure.infinitePi (fun _ : Site3D => bernoulliHalf)

instance : IsProbabilityMeasure bernoulliMeasure3D := by
  unfold bernoulliMeasure3D; infer_instance

/-- Complex Hilbert space `ℓ²(ℤ³)`. -/
noncomputable abbrev Hilb3D := lp (fun _ : Site3D => ℂ) 2

/-- Standard orthonormal basis vector `e_x ∈ ℓ²(ℤ³)`. -/
noncomputable def siteBasis (x : Site3D) : Hilb3D :=
  lp.single 2 x (1 : ℂ)

lemma siteBasis_apply (x y : Site3D) :
    (siteBasis x : Site3D → ℂ) y = if y = x then 1 else 0 := by
  simp only [siteBasis, lp.coeFn_single, Pi.single_apply]

lemma norm_siteBasis (x : Site3D) : ‖siteBasis x‖ = 1 := by
  rw [siteBasis, lp.norm_single (by norm_num : (0 : ENNReal) < 2), norm_one]

lemma inner_siteBasis_eq (x : Site3D) (ψ : Hilb3D) :
    @inner ℂ Hilb3D _ (siteBasis x) ψ = ψ x := by
  rw [siteBasis, lp.inner_single_left]
  simp only [RCLike.inner_apply, map_one, mul_one]

end Anderson3D
