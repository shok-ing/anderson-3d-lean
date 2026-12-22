import Mathlib

/-!
# Time transfer: the class of smooth filters

`SRep F g`: the function `F` is the Fourier integral `F x = ∫ g τ e^{i τ x} dτ` of a function `g` with six moments.
Every smooth function with compact support has such a representation (`MomTimeFourier`). All the estimates of the time
transfer use only `g`.
-/

namespace Anderson3D.MomTime

open MeasureTheory

noncomputable section

/-- Fourier representation with six moments. -/
def SRep (F : ℝ → ℂ) (g : ℝ → ℂ) : Prop :=
  Integrable g ∧ Integrable (fun τ : ℝ => (1 + |τ|) ^ 6 * ‖g τ‖) ∧
    ∀ x : ℝ, F x = ∫ τ : ℝ, g τ * Complex.exp (Complex.I * ((τ * x : ℝ) : ℂ))

end

end Anderson3D.MomTime
