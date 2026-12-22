import Anderson3D.DiffuTime
import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Diffusion, analytic part: Abel profiles with a matrix of diffusion constants

`WeakAbelMat σ a b D` is `WeakAbel σ a b` with a matrix `D E` in place of the scalar: the limit density is
`1 / (1 + ξ · D(E) ξ / 2)`. `weakAbelMat_smul_one`: for `D E = d E • 1` it is `WeakAbel σ a b d`.

`AbelAt σ Q v ξ f l` is the single limit along the filter `l`, for a general coefficient `Q E ξ`.
-/

namespace Anderson3D.Diffu

open MeasureTheory Set Filter Topology Anderson3D Anderson3D.Operator Anderson3D.VectorSpectral
open scoped ENNReal

noncomputable section

/-- `ξ · M ξ`. -/
def quad (M : Matrix (Fin 3) (Fin 3) ℝ) (ξ : Fin 3 → ℝ) : ℝ := dotProduct ξ (M.mulVec ξ)

/-- **Weak Abel profile** on the window `(a, b)` with the matrix `D E` of diffusion constants. -/
def WeakAbelMat (σ a b : ℝ) (D : ℝ → Matrix (Fin 3) (Fin 3) ℝ) : Prop :=
  ∀ v ∈ FinSupp, ∀ ξ : Fin 3 → ℝ, ∀ f : ℝ → ℝ, Continuous f → HasCompactSupport f → tsupport f ⊆ Ioo a b →
    Tendsto (fun η : ℝ => ∫⁻ ω, ‖(∫ E, (f E : ℂ) * ((η : ℂ) * resPhase σ ω v (√η • ξ) E η)) -
      ((Real.pi * ∫ E, f E / (1 + quad (D E) ξ / 2) ∂(vectorMeasure σ ω v) : ℝ) : ℂ)‖ₑ ∂bernoulliMeasure3D)
      (𝓝[>] 0) (𝓝 0)

/-- One Abel limit, along the filter `l`, with a general coefficient `Q E ξ`. -/
def AbelAt (σ : ℝ) (Q : ℝ → (Fin 3 → ℝ) → ℝ) (v : Hilb3D) (ξ : Fin 3 → ℝ) (f : ℝ → ℝ) (l : Filter ℝ) : Prop :=
  Tendsto (fun η : ℝ => ∫⁻ ω, ‖(∫ E, (f E : ℂ) * ((η : ℂ) * resPhase σ ω v (√η • ξ) E η)) -
    ((Real.pi * ∫ E, f E / (1 + Q E ξ / 2) ∂(vectorMeasure σ ω v) : ℝ) : ℂ)‖ₑ ∂bernoulliMeasure3D) l (𝓝 0)

lemma weakAbelMat_iff {σ a b : ℝ} {D : ℝ → Matrix (Fin 3) (Fin 3) ℝ} :
    WeakAbelMat σ a b D ↔ ∀ v ∈ FinSupp, ∀ ξ : Fin 3 → ℝ, ∀ f : ℝ → ℝ, Continuous f → HasCompactSupport f →
      tsupport f ⊆ Ioo a b → AbelAt σ (fun E ξ => quad (D E) ξ) v ξ f (𝓝[>] 0) := Iff.rfl

lemma weakAbel_iff {σ a b : ℝ} {d : ℝ → ℝ} :
    WeakAbel σ a b d ↔ ∀ v ∈ FinSupp, ∀ ξ : Fin 3 → ℝ, ∀ f : ℝ → ℝ, Continuous f → HasCompactSupport f →
      tsupport f ⊆ Ioo a b → AbelAt σ (fun E ξ => d E * nsq ξ) v ξ f (𝓝[>] 0) := Iff.rfl

lemma quad_eq (M : Matrix (Fin 3) (Fin 3) ℝ) (ξ : Fin 3 → ℝ) : quad M ξ = ∑ i, ∑ j, ξ i * (M i j * ξ j) := by
  simp only [quad, dotProduct, Matrix.mulVec, Finset.mul_sum]

lemma quad_smul_one (d : ℝ) (ξ : Fin 3 → ℝ) : quad (d • (1 : Matrix (Fin 3) (Fin 3) ℝ)) ξ = d * nsq ξ := by
  rw [quad, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul, nsq, dotProduct]
  simp only [sq]

/-- For a multiple of the identity it is the scalar statement. -/
theorem weakAbelMat_smul_one {σ a b : ℝ} {d : ℝ → ℝ} :
    WeakAbelMat σ a b (fun E => d E • (1 : Matrix (Fin 3) (Fin 3) ℝ)) ↔ WeakAbel σ a b d := by
  simp only [WeakAbelMat, WeakAbel, quad_smul_one]

lemma measurable_quad {D : ℝ → Matrix (Fin 3) (Fin 3) ℝ} (hm : ∀ i j, Measurable fun E => D E i j)
    (ξ : Fin 3 → ℝ) : Measurable fun E => quad (D E) ξ := by
  simp only [quad_eq]
  exact Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ =>
    ((hm i j).mul_const _).const_mul _

end

end Anderson3D.Diffu
