import Anderson3D.DiffuDampDef

/-!
# Removal of the damping: the limits that are needed

`DLim` lists what the response formulas give for the matrices `Q = ζ(E) A_lᵀ A_l - V`, where `V` is the final damping `W`
or its imaginary part `d`: `Ms l` is the limit of the torus average of `(A_l (Im g) A_lᵀ)_{xx}` and `w0` that of
`((Im g) W)_{xx}`. All statements are in first mean at fixed `l`.
-/

namespace Anderson3D.Diffu

open MeasureTheory Set Filter Topology ProbabilityTheory Anderson3D AndersonTools Anderson3D.Operator TrialUpdates
open Anderson3D.TraceBridge AndersonTools.Traces
open scoped BigOperators ComplexConjugate Matrix ENNReal

noncomputable section

namespace RunData

variable {σ u v : ℝ} (R : RunData σ u v)

/-- Scaled final Green matrix `T g`. -/
def Bb (n : ℕ) (ω : R.Ω) (E : ℝ) : Matrix (Torus3D (R.L n)) (Torus3D (R.L n)) ℂ := (R.T n : ℂ) • R.gf n ω E

/-- Final damping and its imaginary part, as matrices. -/
def Wd (n : ℕ) (ω : R.Ω) (E : ℝ) : Matrix (Torus3D (R.L n)) (Torus3D (R.L n)) ℂ := Matrix.diagonal (R.W n ω E)
/-- The imaginary part. -/
def dd (n : ℕ) (ω : R.Ω) (E : ℝ) : Matrix (Torus3D (R.L n)) (Torus3D (R.L n)) ℂ := Matrix.diagonal fun x => ((R.fin n ω E).d x : ℂ)

/-- Limits of the averages, and the two insertions. -/
structure DLim (c C : ℝ) (μ : ℝ → ℝ) (A : ℕ → R.MatF) (Ms : ℕ → ℝ → ℝ) (w0 : ℝ → ℂ) : Prop where
  Ms_meas : ∀ l, Measurable (Ms l)
  Ms_low : ∀ l E, μ E / C ≤ Ms l E
  Ms_mono : ∀ l E, Ms l E ≤ Ms (l + 1) E
  Ms_bdd : ∀ l, ∃ B, ∀ E, Ms l E ≤ B
  w0_meas : Measurable w0
  w0_bdd : ∃ B, ∀ E, ‖w0 E‖ ≤ B
  w0_im : ∀ E, (w0 E).im = μ E
  /-- insertion of `ζ A_lᵀ A_l - W` -/
  insW : ∀ (l : ℕ) (ζ : ℝ → ℂ), Measurable ζ → (∃ B, ∀ E, ‖ζ E‖ ≤ B) → R.Neg0 fun n ω E =>
    max (R.hsT n (R.Bb n ω E * (ζ E • ((A l n ω E)ᵀ * A l n ω E) - R.Wd n ω E) * R.Bb n ω E) -
      ‖ζ E * Ms l E - w0 E‖ ^ 2 / (c ^ 2 * μ E)) 0
  /-- insertion of `ζ A_lᵀ A_l - d` -/
  insd : ∀ (l : ℕ) (ζ : ℝ → ℂ), Measurable ζ → (∃ B, ∀ E, ‖ζ E‖ ≤ B) → R.Neg0 fun n ω E =>
    max (R.hsT n (R.Bb n ω E * (ζ E • ((A l n ω E)ᵀ * A l n ω E) - R.dd n ω E) * R.Bb n ω E) -
      ‖ζ E * Ms l E - μ E‖ ^ 2 / (c ^ 2 * μ E)) 0
  /-- lower bound for the insertion of `d` alone -/
  low : R.Neg0 fun n ω E => max (μ E / (2 * C ^ 2) - R.hsT n (R.Bb n ω E * R.dd n ω E * R.Bb n ω E)) 0

end RunData

end

end Anderson3D.Diffu
