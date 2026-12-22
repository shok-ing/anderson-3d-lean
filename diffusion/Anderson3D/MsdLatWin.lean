import Anderson3D.MsdLat

/-!
# Smaller windows

A good run on `(u₀, v₀)` gives linear growth and the conductivity in `L¹(dE)` on every window `(u, v) ⊆ (u₀, v₀)`, with the moment
hypotheses on `(u, v)` only.

`growth_and_conductivity_sub` is **conditional** on `Moment4 σ u v` and, for the conductivity, on `LatticeFourth σ u v`.
-/

namespace Anderson3D.MsdLat

open MeasureTheory Set Filter Topology Anderson3D Anderson3D.Corollary Anderson3D.Operator Anderson3D.Diffu
open scoped ENNReal

noncomputable section

variable {σ u v u₀ v₀ : ℝ}

lemma acW_mono (hs : Ioo u v ⊆ Ioo u₀ v₀) (h : ACw σ u₀ v₀) : ACw σ u v :=
  h.mono fun _ hω w => (Measure.absolutelyContinuous_of_le (Measure.restrict_mono hs le_rfl)).trans (hω w)

lemma weakAbel_mono (hs : Ioo u v ⊆ Ioo u₀ v₀) {D : ℝ → ℝ} (h : WeakAbel σ u₀ v₀ D) : WeakAbel σ u v D :=
  fun w hw ξ f hf hc hfs => h w hw ξ f hf hc (hfs.trans hs)

lemma shiftOK_mono (hs : Ioo u v ⊆ Ioo u₀ v₀) {z : ℝ → ℂ} {Sg : ℝ → Matrix (Fin 3) (Fin 3) ℝ} {Cz : ℝ} (h : ShiftOK u₀ v₀ z Sg Cz) :
    ShiftOK u v z Sg Cz :=
  ⟨h.meas, h.bdd, h.im_nn, ae_restrict_of_ae_restrict_of_subset hs h.im_pos, h.Sg_meas, h.Sg_nn⟩

lemma ae_dosW_mono (hs : Ioo u v ⊆ Ioo u₀ v₀) {p : ℝ → Prop} (h : ∀ᵐ E ∂(dosW σ u₀ v₀), p E) : ∀ᵐ E ∂(dosW σ u v), p E :=
  ae_restrict_of_ae_restrict_of_subset hs h

/-- **Linear growth and conductivity in `L¹(dE)` on a smaller window**, with one coefficient. Conditional on the moment hypotheses. -/
theorem growth_and_conductivity_sub {R : RunData σ u₀ v₀} (hR : R.Good) (hac : ACw σ u₀ v₀) (h0 : 0 < σ) (h6 : σ < 6) (hu : -6 < u) (hv : v < 6)
    (hs : Ioo u v ⊆ Ioo u₀ v₀) (hM : Moment4 σ u v) :
    ∃ D : ℝ → ℝ, LinearGrowth σ u v D ∧ (LatticeFourth σ u v → ∀ (ℓ : Fin 3 → ℝ) (K : Set ℝ), IsCompact K → K ⊆ Ioo u v →
      Tendsto (fun η : ℝ => ∫⁻ E in K, ‖kubo σ ℓ E η - (((∑ i, ℓ i ^ 2) * (rhoW σ u v E * D E) : ℝ) : ℂ)‖ₑ) (𝓝[>] 0) (𝓝 0)) := by
  obtain ⟨D, z, Sg, Cz, a1, a2, ⟨B, a3⟩, a4, a5, a6, a7⟩ := RunData.exists_all hR hac
  exact ⟨D, linearGrowth_of_weakAbel h0 h6 hu hv a1 a2 ⟨B, ae_dosW_mono hs a3⟩ (weakAbel_mono hs a4) hM, fun h4 ℓ K hK hKW =>
    conductivity_L1_of_profile (acW_mono hs hac) (shiftOK_mono hs a5) (fun E => (a1 E).le) a2 (ae_dosW_mono hs a3) (ae_dosW_mono hs a6) h4 ℓ hK hKW
      fun ξ => a7 ξ K hK (hKW.trans hs)⟩

end

end Anderson3D.MsdLat
