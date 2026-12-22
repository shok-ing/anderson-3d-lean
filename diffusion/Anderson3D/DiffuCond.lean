import Anderson3D.DiffuAsm
import Anderson3D.DiffuPacket
import Anderson3D.MainTheorem
import Anderson3D.CorollaryDos

/-!
# Diffusion, analytic part: from good runs with a profile to diffusion

* `acW_small`: for small disorder every spectral measure is absolutely continuous on a compact window inside the band; this is
  `anderson_main` in the form used here.
* `RunData.diffusion`: runs with all properties `Good` and with the torus profile `ProfileOf` give diffusion of every measurable
  random packet over the window, with one deterministic measurable `d E > 0`, bounded for almost every energy of the averaged
  spectral measure. `limInt σ d` is the mixture of centred Gaussians of covariance `2 d(E) I` over the spectral measure of
  the packet.

`ProfileOf` is proved in `DiffuDamp`, and runs with the properties `Good` exist by `goodRuns` in `PrefixStageMain`.
-/

namespace Anderson3D.Diffu

open MeasureTheory Set Filter Topology ProbabilityTheory
open Anderson3D Anderson3D.Corollary Anderson3D.Operator Anderson3D.VectorSpectral
open scoped ENNReal

lemma vm_window (σ : ℝ) (ω : Config3D) {A B : Set ℝ} (hA : MeasurableSet A) (hB : MeasurableSet B) (hAB : A ⊆ B)
    (w : Hilb3D) : vectorMeasure σ ω w A = vectorMeasure σ ω (spectralProj σ ω hB w) A := by
  have h1 : vectorMeasure σ ω (w - spectralProj σ ω hB w) A = 0 := measure_mono_null hAB (vm_rest ω hB w)
  have h2 := norm_spectralProj_sq σ ω hA (w - spectralProj σ ω hB w)
  rw [measureReal_def, h1, ENNReal.toReal_zero, sq_eq_zero_iff, norm_eq_zero, map_sub, sub_eq_zero] at h2
  have h3 := norm_spectralProj_sq σ ω hA w
  rw [h2, norm_spectralProj_sq σ ω hA, measureReal_def, measureReal_def] at h3
  exact ((ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).1 h3).symm

/-- Pure absolute continuity of the window, from `anderson_main`. -/
theorem acW_small {u v : ℝ} (hu : -6 < u) (huv : u ≤ v) (hv : v < 6) :
    ∃ σ₀ : ℝ, 0 < σ₀ ∧ ∀ σ : ℝ, 0 < σ → σ < σ₀ → ACw σ u v := by
  obtain ⟨u', v', h1, h2, h3, h4, σ₀, h5, h⟩ := anderson_main hu huv hv
  refine ⟨σ₀, h5, fun σ g1 g2 => ?_⟩
  filter_upwards [h σ g1 g2] with ω hω w
  have hac := (mem_acSubspace σ ω).1 (hω.2.1 (mem_range_self w))
  refine Measure.AbsolutelyContinuous.mk fun N hN h0 => ?_
  rw [Measure.restrict_apply hN, vm_window σ ω (hN.inter measurableSet_Ioo) (measurableSet_Ioo (a := u') (b := v'))
    (inter_subset_right.trans (Ioo_subset_Ioo h2.le h3.le))]
  exact measure_mono_null inter_subset_left (hac h0)

namespace RunData

variable {σ u v : ℝ} {R : RunData σ u v}

/-- **Conditional diffusion theorem.** -/
theorem diffusion (hR : R.Good) (hac : ACw σ u v) (hP : R.cut.ProfileOf) :
    ∃ d : ℝ → ℝ, (∀ E, 0 < d E) ∧ Measurable d ∧ (∃ K : ℝ, ∀ᵐ E ∂(dosW σ u v), d E ≤ K) ∧
      ∀ ψ : Config3D → Hilb3D, AEStronglyMeasurable ψ bernoulliMeasure3D →
        (∀ᵐ ω ∂bernoulliMeasure3D, ψ ω ∈ range (spectralProj σ ω (measurableSet_Ioo (a := u) (b := v)))) →
        ∀ Φ : R3 → ℝ, Continuous Φ → (∃ B, ∀ x, |Φ x| ≤ B) → ∀ ε : ℝ, 0 < ε →
          Tendsto (fun T : ℝ => bernoulliMeasure3D {ω | ε ≤ |posInt σ ω (ψ ω) T Φ - limInt σ d ω (ψ ω) Φ|}) atTop (𝓝 0) := by
  obtain ⟨d, h1, h2, h3, h4⟩ := weakAbel_scalar hR hac hP
  exact ⟨d, h1, h2, h3, fun ψ hψ hr Φ hΦ ⟨_, hB⟩ ε hε => packet_limit (fun E => (h1 E).le) h2 h4 hψ hr hΦ hB hε⟩

end RunData

end Anderson3D.Diffu
