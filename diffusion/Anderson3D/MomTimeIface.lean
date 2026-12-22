import Anderson3D.MomTimeFc

/-!
# Time transfer: shared definitions

For a Hermitian matrix `H` (`hH : H.IsHermitian`) and a real diagonal `X`:

* `res hH s E = (H - E - i s)⁻¹`, `fres hH F s E = F(H) (H - E - i s)⁻¹`, `fev hH F v = e^{-i v H} F(H)`;
* `hs2 X A = ‖[X, [X, A]]‖₂²`;
* `qf g E x`: the difference quotient `(F x - F E) / (x - E)` of `F x = ∫ g τ e^{i τ x} dτ`, written as an integral.
-/

set_option linter.unusedSectionVars false

namespace Anderson3D.MomTime

open Finset Matrix MeasureTheory AndersonTools.Traces Anderson3D.Msd Anderson3D.Damp
open scoped BigOperators ComplexOrder

noncomputable section

variable {n : Type*} [Fintype n] [DecidableEq n] {H : Matrix n n ℂ} (hH : H.IsHermitian)

/-- `(H - E - i s)⁻¹`. -/
def res (s E : ℝ) : Matrix n n ℂ := fn hH fun x => ((x : ℂ) - (E + s * Complex.I))⁻¹

/-- `F(H) (H - E - i s)⁻¹`. -/
def fres (F : ℝ → ℂ) (s E : ℝ) : Matrix n n ℂ := fn hH fun x => F x * ((x : ℂ) - (E + s * Complex.I))⁻¹

/-- `e^{-i v H} F(H)`. -/
def fev (F : ℝ → ℂ) (v : ℝ) : Matrix n n ℂ := fn hH fun x => Complex.exp (-(Complex.I * ((v * x : ℝ) : ℂ))) * F x

/-- `‖[X, [X, A]]‖₂²`. -/
def hs2 (X : n → ℝ) (A : Matrix n n ℂ) : ℝ := hsNormSq (cm X (cm X A))

/-- The difference quotient of `x ↦ ∫ g τ e^{i τ x} dτ` at `E`. -/
def qf (g : ℝ → ℂ) (E x : ℝ) : ℂ :=
  ∫ τ, g τ * (Complex.I * τ) * ∫ u in (0 : ℝ)..1, Complex.exp (Complex.I * ((τ * (E + u * (x - E)) : ℝ) : ℂ))

lemma hs2_eq (X : n → ℝ) (A : Matrix n n ℂ) : hs2 X A = ∑ a, ∑ b, (X a - X b) ^ 4 * ‖A a b‖ ^ 2 := by
  unfold hs2 hsNormSq cm
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, mul_pow, ← mul_assoc, sq_abs]
  ring

end

end Anderson3D.MomTime
