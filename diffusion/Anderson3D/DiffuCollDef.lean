import Anderson3D.DiffuColl

set_option linter.unusedSectionVars false

/-!
# Diffusion, analytic part: local matrices

`LocMat V`: a random matrix of finite range whose entries at fixed displacements are local fields. `ActC V`: its columns
are carried by the final active set. `Im21`, `Im22` are the statements proved in `DiffuIns` for such matrices.
-/

namespace Anderson3D.Diffu

open MeasureTheory Set Filter Topology ProbabilityTheory Anderson3D AndersonTools Anderson3D.Operator TrialUpdates
open scoped BigOperators ComplexConjugate Matrix ENNReal

noncomputable section

/-- The matrix with entries `β w x` at `(x, x + w)`, `w ∈ F`. -/
def locMat {L : ℕ} (F : Finset Site3D) (β : Site3D → Torus3D L → ℂ) : Matrix (Torus3D L) (Torus3D L) ℂ :=
  fun x y => ∑ w ∈ F, if y = x + projTorus L w then β w x else 0

namespace RunData

variable {σ u v : ℝ}

/-- Families of matrices, one for each run, sample and energy. -/
abbrev MatF (R : RunData σ u v) := ∀ n, R.Ω → ℝ → Matrix (Torus3D (R.L n)) (Torus3D (R.L n)) ℂ

variable (R : RunData σ u v)

/-- Local matrices of finite range. -/
def LocMat (V : R.MatF) : Prop := ∃ (F : Finset Site3D) (β : Site3D → ∀ n, R.Ω → ℝ → Torus3D (R.L n) → ℂ), (∀ w ∈ F, R.Loc (β w)) ∧
  ∀ᶠ n in atTop, ∀ z ∈ R.S n, V n z.1 z.2 = locMat F fun w => β w n z.1 z.2

/-- The columns are carried by the final active set. -/
def ActC (V : R.MatF) : Prop := ∀ᶠ n in atTop, ∀ z ∈ R.S n, ∀ x y, y ∉ (R.fin n z.1 z.2).D → V n z.1 z.2 x y = 0

/-- Final Green matrix. -/
def gf (n : ℕ) (ω : R.Ω) (E : ℝ) : Matrix (Torus3D (R.L n)) (Torus3D (R.L n)) ℂ := (R.fin n ω E).g

/-- Its imaginary part. -/
def Gf (n : ℕ) (ω : R.Ω) (E : ℝ) : Matrix (Torus3D (R.L n)) (Torus3D (R.L n)) ℂ := Traces.matIm (R.fin n ω E).g

/-- Response (21): `T ∑_y ψ_y |(U g Vᵀ)_{xy}|² ≈ ψ_x (U G U*)_{xx} ⟨(V G V*)_{yy}⟩ / (μ + q·A q)`. -/
def Im21 (μ : ℝ → ℝ) (A : ℝ → Matrix (Fin 3) (Fin 3) ℝ) : Prop :=
  ∀ (q : Fin 3 → ℝ) (ψ : ∀ n, Torus3D (R.L n) → ℂ) (ep : ℕ → Site3D → ℂ), R.PhaseT q ψ ep → ∀ U V : R.MatF, R.LocMat U → R.ActC U → R.LocMat V → R.ActC V →
    R.Neg0 fun n ω E => nrm (R.L n) fun x =>
      (R.T n : ℂ) * ∑ y, ψ n y * ((‖(U n ω E * R.gf n ω E * (V n ω E)ᵀ) x y‖ ^ 2 : ℝ) : ℂ) -
        ψ n x * (U n ω E * R.Gf n ω E * (U n ω E)ᴴ) x x * cavg (R.L n) (fun y => (V n ω E * R.Gf n ω E * (V n ω E)ᴴ) y y) * (amp μ A q E : ℂ)

/-- Two insertions (22): `(T/L³) Tr(G Q G Q*) ≈ |⟨(G Q)_{xx}⟩|² / (2 μ)` for symmetric `Q`. -/
def Im22 (μ : ℝ → ℝ) : Prop :=
  ∀ Q : R.MatF, R.LocMat Q → R.ActC Q → (∀ᶠ n in atTop, ∀ z ∈ R.S n, (Q n z.1 z.2)ᵀ = Q n z.1 z.2) →
    R.Neg0 fun n ω E => |R.T n / (R.L n : ℝ) ^ 3 * (Matrix.trace (R.Gf n ω E * Q n ω E * R.Gf n ω E * (Q n ω E)ᴴ)).re -
      ‖cavg (R.L n) fun x => (R.Gf n ω E * Q n ω E) x x‖ ^ 2 / (2 * μ E)|

end RunData

end

end Anderson3D.Diffu
