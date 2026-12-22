import Anderson3D.DiffuDampSpec
import Anderson3D.DiffuCollDef

/-!
# Removal of the damping: common definitions

* `Hn`, `PD`, `YJ r`, `Cm z` : the torus operator, the projection on the final active set, the projection on the sites with
  good directed paths of length `r`, and `T (H - E - T z)⁻¹`.
* `hsT n X` : `‖X‖₂² / (T L³)`; `rkT ε n X` : `rk ε X / (T L³)`.
* `PathF` : reconstruction of the missing coordinates, `1_{J_r} = A_r + L_r (H - E)` with `A_r = A_r P` local.
* `Damped z` : on `{Im z ≥ γ}` the compression of `Cm z` to the active set is `T g` up to `hsT → 0` in first mean.
-/

namespace Anderson3D.Diffu

open MeasureTheory Set Filter Topology ProbabilityTheory Anderson3D AndersonTools Anderson3D.Operator TrialUpdates
open Anderson3D.TraceBridge AndersonTools.Traces
open scoped BigOperators ComplexConjugate Matrix ENNReal

noncomputable section

namespace RunData

variable {σ u v : ℝ} (R : RunData σ u v)

/-- Torus operator of run `n`. -/
def Hn (n : ℕ) (ω : R.Ω) : Matrix (Torus3D (R.L n)) (Torus3D (R.L n)) ℂ := torusHam3DOf (R.L n) σ (R.sgn n ω)

/-- Projection on the final active set. -/
def PD (n : ℕ) (ω : R.Ω) (E : ℝ) : Matrix (Torus3D (R.L n)) (Torus3D (R.L n)) ℂ := projMat (R.fin n ω E).D

/-- Projection on the sites with good directed paths of length `r`. -/
def YJ (r n : ℕ) (ω : R.Ω) (E : ℝ) : Matrix (Torus3D (R.L n)) (Torus3D (R.L n)) ℂ := projMat (torusGoodSet (R.L n) (R.fin n ω E).D r)

/-- `T (H - E - T z)⁻¹`. -/
def Cm (z : ℝ → ℂ) (n : ℕ) (ω : R.Ω) (E : ℝ) : Matrix (Torus3D (R.L n)) (Torus3D (R.L n)) ℂ :=
  (R.T n : ℂ) • torusRes3DOf (R.L n) σ (R.sgn n ω) (E + R.T n * z E)

/-- Normalized Hilbert-Schmidt norm, squared. -/
def hsT (n : ℕ) (X : Matrix (Torus3D (R.L n)) (Torus3D (R.L n)) ℂ) : ℝ := (R.T n * (R.L n : ℝ) ^ 3)⁻¹ * hsNormSq X

/-- Normalized rank. -/
def rkT (ε : ℝ) (n : ℕ) (X : Matrix (Torus3D (R.L n)) (Torus3D (R.L n)) ℂ) : ℝ := (R.T n * (R.L n : ℝ) ^ 3)⁻¹ * (Damp.rk ε X : ℝ)

/-- Reconstruction of the coordinates outside the active set along directed paths. -/
structure PathF (A Lm : ℕ → R.MatF) (K : ℕ → ℝ) : Prop where
  loc : ∀ r, R.LocMat (A r)
  act : ∀ r, R.ActC (A r)
  dec : ∀ r, ∀ᶠ n in atTop, ∀ z ∈ R.S n, R.YJ r n z.1 z.2 = A r n z.1 z.2 + Lm r n z.1 z.2 * (R.Hn n z.1 - (z.2 : ℂ) • 1)
  op : ∀ r, ∀ᶠ n in atTop, ∀ z ∈ R.S n, OpNormLe (A r n z.1 z.2) (K r) ∧ OpNormLe (A r n z.1 z.2)ᵀ (K r) ∧
    OpNormLe (Lm r n z.1 z.2) (K r) ∧ OpNormLe (Lm r n z.1 z.2)ᵀ (K r)
  re : ∀ r, ∀ᶠ n in atTop, ∀ z ∈ R.S n, ∀ x y, conj (A r n z.1 z.2 x y) = A r n z.1 z.2 x y
  /-- no rows outside the good set -/
  out : ∀ r, ∀ᶠ n in atTop, ∀ z ∈ R.S n, ∀ x, x ∉ torusGoodSet (R.L n) (R.fin n z.1 z.2).D r → ∀ y, A r n z.1 z.2 x y = 0
  /-- the rows do not depend on `r` -/
  mono : ∀ r r', r ≤ r' → ∀ᶠ n in atTop, ∀ z ∈ R.S n, ∀ x ∈ torusGoodSet (R.L n) (R.fin n z.1 z.2).D r, ∀ y,
    A r' n z.1 z.2 x y = A r n z.1 z.2 x y
  /-- active coordinates are kept -/
  on : ∀ r, ∀ᶠ n in atTop, ∀ z ∈ R.S n, ∀ x ∈ (R.fin n z.1 z.2).D, ∀ y, A r n z.1 z.2 x y = if y = x then 1 else 0

/-- **Removal of the damping** (28), in first mean on `{Im z ≥ γ}`. -/
def Damped (z : ℝ → ℂ) : Prop := ∀ γ > 0, R.Neg0 fun n ω E =>
  if γ ≤ (z E).im then R.hsT n (R.PD n ω E * R.Cm z n ω E * R.PD n ω E - (R.T n : ℂ) • R.gf n ω E) else 0

end RunData

end

end Anderson3D.Diffu
