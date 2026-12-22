import Anderson3D.DiffuIso

/-! Absolute continuity of the spectral measures on a window passes to the density of states measure `dosW`. The hypothesis is
`Diffu.ACw σ u v` (`DiffuProfMass.lean`), written out. -/

namespace Anderson3D.BdryRun

open MeasureTheory Set Anderson3D.Operator Anderson3D.VectorSpectral Anderson3D.Corollary Anderson3D.Diffu

/-- **The averaged spectral measure is absolutely continuous on the window**, if almost surely all spectral measures are. -/
theorem dosW_ac {σ u v : ℝ}
    (h : ∀ᵐ ω ∂bernoulliMeasure3D, ∀ w : Hilb3D, (vectorMeasure σ ω w).restrict (Ioo u v) ≪ volume) :
    dosW σ u v ≪ volume := by
  refine dosMeasure_restrict_ac measurableSet_Ioo ?_ 0
  filter_upwards [h] with ω hω x N hN h0
  have h1 := hω (siteBasis x) h0
  rwa [Measure.restrict_eq_self _ hN, vectorMeasure_siteBasis] at h1

/-- A property at Lebesgue-almost every energy of the window holds at `dosW`-almost every energy. -/
theorem ae_dosW {σ u v : ℝ} {p : ℝ → Prop}
    (h : ∀ᵐ ω ∂bernoulliMeasure3D, ∀ w : Hilb3D, (vectorMeasure σ ω w).restrict (Ioo u v) ≪ volume)
    (hp : ∀ᵐ E ∂(volume.restrict (Ioo u v)), p E) : ∀ᵐ E ∂(dosW σ u v), p E := by
  have h1 : ∀ᵐ E ∂(dosW σ u v), E ∈ Ioo u v → p E := (dosW_ac h).ae_le ((ae_restrict_iff' measurableSet_Ioo).1 hp)
  have h2 : ∀ᵐ E ∂(dosW σ u v), E ∈ Ioo u v := ae_restrict_mem measurableSet_Ioo
  filter_upwards [h1, h2] with E g1 g2 using g1 g2

end Anderson3D.BdryRun
