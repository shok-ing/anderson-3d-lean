import Anderson3D.MasterRepair3Final
import Anderson3D.ManuscriptForm

/-!
# The main theorem in the form of the spectral paper

The interval `(u, v)` is chosen before `σ₀` and `σ`, and lies in the spectrum.
-/

namespace Anderson3D.FullAssemblyRepaired3

open MeasureTheory
open Anderson3D Anderson3D.Operator

/-- **The main theorem in the form of the spectral paper**, from `anderson3d_pure_AC_final`. -/
theorem anderson3d_pure_AC_manuscript {a b : ℝ} (ha : -6 < a) (hab : a ≤ b) (hb : b < 6) :
    ∃ u v : ℝ, -6 < u ∧ u < a ∧ b < v ∧ v < 6 ∧ ∃ σ₀ : ℝ, 0 < σ₀ ∧ ∀ σ : ℝ, 0 < σ → σ < σ₀ →
      ∀ᵐ ω ∂bernoulliMeasure3D,
        Set.Ioo u v ⊆ spectrum ℝ (ham3D σ ω) ∧
        (∀ x : Site3D, ∀ N ⊆ Set.Ioo u v, volume N = 0 → spectralMeasure σ ω x N = 0) ∧
        (∀ c d : ℝ, u ≤ c → c < d → d ≤ v →
          ∃ x : Site3D, 0 < spectralMeasure σ ω x (Set.Ioo c d)) :=
  Anderson3D.ManuscriptForm.manuscript_form (fun _ _ ha hab hb => anderson3d_pure_AC_final ha hab hb) a b ha hab hb

end Anderson3D.FullAssemblyRepaired3
