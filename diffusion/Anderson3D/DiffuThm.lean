import Anderson3D.DiffuCond
import Anderson3D.DiffuDamp

/-!
# Diffusion, analytic part: from good runs to diffusion

`diffusion_of_good`: the only hypothesis about the construction is `RunData.Good`. For small disorder, runs with the
properties `Good` on the window `(u, v)` give one deterministic measurable `d E > 0`, bounded for almost every energy of the
averaged spectral measure, such that the position at time `T` of every measurable random packet over the window, on the scale
`√T`, converges weakly, in probability, to the mixture of centred Gaussians with covariance `2 d(E) I`, weighted by the
spectral measure of the packet.

Runs with the properties `Good` exist by `goodRuns` in `PrefixStageMain`. `Good` has the final damping equation of the true operator as a field (`Endpoint.inverse`), so it is a
statement about a construction for `H` itself.
-/

namespace Anderson3D.Diffu

open MeasureTheory Set Filter Topology ProbabilityTheory
open Anderson3D Anderson3D.Corollary Anderson3D.Operator Anderson3D.VectorSpectral
open scoped ENNReal

namespace RunData

variable {σ u v : ℝ} {R : RunData σ u v}

/-- `Good` and absolute continuity on the window give diffusion. -/
theorem diffusion_good (hR : R.Good) (hac : ACw σ u v) :
    ∃ d : ℝ → ℝ, (∀ E, 0 < d E) ∧ Measurable d ∧ (∃ K : ℝ, ∀ᵐ E ∂(dosW σ u v), d E ≤ K) ∧
      ∀ ψ : Config3D → Hilb3D, AEStronglyMeasurable ψ bernoulliMeasure3D →
        (∀ᵐ ω ∂bernoulliMeasure3D, ψ ω ∈ range (spectralProj σ ω (measurableSet_Ioo (a := u) (b := v)))) →
        ∀ Φ : R3 → ℝ, Continuous Φ → (∃ B, ∀ x, |Φ x| ≤ B) → ∀ ε : ℝ, 0 < ε →
          Tendsto (fun T : ℝ => bernoulliMeasure3D {ω | ε ≤ |posInt σ ω (ψ ω) T Φ - limInt σ d ω (ψ ω) Φ|}) atTop (𝓝 0) :=
  diffusion hR hac (profileOf _)

end RunData

/-- **Diffusion for the Anderson operator with fair signs, from the existence of good runs.** -/
theorem diffusion_of_good {u v : ℝ} (hu : -6 < u) (huv : u ≤ v) (hv : v < 6) :
    ∃ σ₀ : ℝ, 0 < σ₀ ∧ ∀ σ : ℝ, 0 < σ → σ < σ₀ → (∃ R : RunData σ u v, R.Good) →
      ∃ d : ℝ → ℝ, (∀ E, 0 < d E) ∧ Measurable d ∧ (∃ K : ℝ, ∀ᵐ E ∂(dosW σ u v), d E ≤ K) ∧
        ∀ ψ : Config3D → Hilb3D, AEStronglyMeasurable ψ bernoulliMeasure3D →
          (∀ᵐ ω ∂bernoulliMeasure3D, ψ ω ∈ range (spectralProj σ ω (measurableSet_Ioo (a := u) (b := v)))) →
          ∀ Φ : R3 → ℝ, Continuous Φ → (∃ B, ∀ x, |Φ x| ≤ B) → ∀ ε : ℝ, 0 < ε →
            Tendsto (fun T : ℝ => bernoulliMeasure3D {ω | ε ≤ |posInt σ ω (ψ ω) T Φ - limInt σ d ω (ψ ω) Φ|}) atTop (𝓝 0) := by
  obtain ⟨σ₀, h0, h⟩ := acW_small hu huv hv
  exact ⟨σ₀, h0, fun σ h1 h2 ⟨_, hR⟩ => RunData.diffusion_good hR (h σ h1 h2)⟩

end Anderson3D.Diffu
