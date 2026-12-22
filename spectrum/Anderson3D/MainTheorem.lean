import Anderson3D.MasterRepair3Manuscript
import Anderson3D.SpectralProjection

/-!
# The main theorem, with the statement of the spectral paper

`anderson_main` is Theorem 1.1 of the spectral paper for `J = [a, b]`. How to read it:

* `ham3D σ ω` is `(H f)(x) = -∑_{|h|₁ = 1} f(x + h) + σ X_x f(x)` on `ℓ²(ℤ³)` (`Operator.ham3D_apply`), and
  `bernoulliMeasure3D` is the law of independent fair signs.
* `vectorMeasure σ ω ψ` is the spectral measure `μ_ψ` of a vector: `∫ f dμ_ψ = Re ⟪ψ, f(H) ψ⟫` for every
  continuous `f` (`integral_vectorMeasure`), and this determines it (`vectorMeasure_unique`).
* `spectralProj σ ω hB` is `1_B(H)`: the orthogonal projection (`isStarProjection_spectralProj`) with
  `⟪ψ, 1_B(H) ψ⟫ = μ_ψ(B)` (`inner_spectralProj_self`), and this determines it (`spectralProj_unique`).
* `acSubspace σ ω` is `H_ac`: the vectors `ψ` with `μ_ψ ≪ volume` (`mem_acSubspace`).
* The condition on `u`, `v` is `[a, b] ⊂ I ⊂ closure I ⊂ (-6, 6)` for `I = (u, v)`
  (`ManuscriptForm.band_iff`).
-/

namespace Anderson3D

open MeasureTheory Set
open Anderson3D.Operator Anderson3D.VectorSpectral

/-- **Main theorem.** For every compact interval `[a, b] ⊂ (-6, 6)` there are a deterministic open interval
`I = (u, v)` with `[a, b] ⊂ I ⊂ closure I ⊂ (-6, 6)` and `σ₀ > 0` such that for each fixed `0 < σ < σ₀`,
almost surely: `I ⊆ spec H`; `1_I(H) ℓ²(ℤ³) ⊆ H_ac(H)`; and every nonempty open subinterval of `I` has a
nonzero spectral projection. -/
theorem anderson_main {a b : ℝ} (ha : -6 < a) (hab : a ≤ b) (hb : b < 6) :
    ∃ u v : ℝ, -6 < u ∧ u < a ∧ b < v ∧ v < 6 ∧ ∃ σ₀ : ℝ, 0 < σ₀ ∧ ∀ σ : ℝ, 0 < σ → σ < σ₀ →
      ∀ᵐ ω ∂bernoulliMeasure3D,
        Ioo u v ⊆ spectrum ℝ (ham3D σ ω) ∧
        range (spectralProj σ ω (measurableSet_Ioo (a := u) (b := v))) ⊆ (acSubspace σ ω : Set Hilb3D) ∧
        ∀ c d : ℝ, u ≤ c → c < d → d ≤ v →
          spectralProj σ ω (measurableSet_Ioo (a := c) (b := d)) ≠ 0 := by
  obtain ⟨u, v, h1, h2, h3, h4, σ₀, h5, h⟩ :=
    FullAssemblyRepaired3.anderson3d_pure_AC_manuscript ha hab hb
  refine ⟨u, v, h1, h2, h3, h4, σ₀, h5, fun σ g1 g2 => ?_⟩
  filter_upwards [h σ g1 g2] with ω hω
  refine ⟨hω.1, range_spectralProj_subset_ac σ ω measurableSet_Ioo hω.2.1, fun c d e1 e2 e3 => ?_⟩
  obtain ⟨x, hx⟩ := hω.2.2 c d e1 e2 e3
  exact spectralProj_ne_zero σ ω measurableSet_Ioo hx

end Anderson3D
