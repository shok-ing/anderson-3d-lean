import Anderson3D.MsdFinalL1
import Anderson3D.DiffuDamp

/-!
# One diffusion constant for linear growth and for the conductivity in `L¹(dE)`

* `RunData.exists_all`: from a good run, one scalar `D` with the weak Abel limit and with the profile in `L¹` of sample and energy.
* `conductivity_L1`: the conductivity in `L¹(K, dE)`, `K` compact in the window, from a good run and `LatticeFourth`.
* `growth_and_conductivity_L1`: the same `D` in `LinearGrowth`.

`ρ = rhoW σ u v` is the density of the averaged spectral measure `dosW` with respect to Lebesgue measure (`dosW_density`).

Hypotheses, proved in other files: a run with `RunData.Good`; `Moment4` for the linear growth; `LatticeFourth` for the conductivity.
-/

namespace Anderson3D.Diffu

open MeasureTheory Set Filter Topology ProbabilityTheory Anderson3D AndersonTools Anderson3D.Operator
open scoped BigOperators ENNReal

noncomputable section

variable {σ u v : ℝ}

/-- `rhoW` is the density of `dosW`. -/
lemma dosW_density (hac : ACw σ u v) : dosW σ u v = volume.withDensity fun E => ENNReal.ofReal (rhoW σ u v E) := by
  have := dosW_fin (σ := σ) (u := u) (v := v)
  conv_lhs => rw [← Measure.withDensity_rnDeriv_eq _ _ (BdryRun.dosW_ac hac)]
  refine withDensity_congr_ae ?_
  filter_upwards [Measure.rnDeriv_lt_top (dosW σ u v) volume] with E hE
  rw [rhoW, ENNReal.ofReal_toReal hE.ne]

namespace RunData

variable {R : RunData σ u v}

/-- Shift, matrix and torus profile of a good run, with the properties of the matrix `(2 Im z) Sg`. -/
theorem profile_data (hR : R.Good) (hac : ACw σ u v) :
    ∃ (z : ℝ → ℂ) (Sg : ℝ → Matrix (Fin 3) (Fin 3) ℝ) (Cz : ℝ), R.cut.Basic ∧ R.cut.TorusProfile z Sg Cz ∧
      (∀ i j, Measurable fun E => ((2 * (z E).im) • Sg E) i j) ∧
      (∀ᵐ E ∂(dosW σ u v), ∀ ξ : Fin 3 → ℝ, ξ ≠ 0 → 0 < quad ((2 * (z E).im) • Sg E) ξ) ∧
      ∃ K : ℝ, ∀ E ξ, quad ((2 * (z E).im) • Sg E) ξ ≤ K * nsq ξ := by
  obtain ⟨c, C, θ, e, δ, pr, h1, h2, h3⟩ := ctx_of_good hR.cut
  obtain ⟨μ, A, H⟩ := exists_hom h1
  obtain ⟨z, Cz, hz⟩ := profileOf R.cut c C θ e δ pr μ A h1 h2 h3 H (cut_win (R := R))
  refine ⟨z, fun E => (μ E)⁻¹ • A E, Cz, h1.bs, hz, fun i j => ?_, ?_, ⟨2 * Cz * ((m0 c C)⁻¹ * (c * θ)⁻¹), fun E ξ => ?_⟩⟩
  · simp only [Matrix.smul_apply, smul_eq_mul]
    exact ((Complex.measurable_im.comp hz.shift.meas).const_mul 2).mul (H.μ_meas.inv.mul (H.A_meas i j))
  · refine BdryRun.ae_dosW hac ?_
    filter_upwards [hz.shift.im_pos, H.A_pos] with E a1 a2 ξ hξ
    have hμ : 0 < μ E := lt_of_lt_of_le h1.m0_pos (H.μ_mem E).1
    have h4 : 0 < ∑ j, ξ j ^ 2 := by
      obtain ⟨j, hj⟩ := Function.ne_iff.1 hξ
      exact Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨j, Finset.mem_univ j, by have : ξ j ≠ 0 := hj; positivity⟩
    have h5 : 0 < qf (A E) ξ := by
      have h6 := h4.trans_le (a2 ξ)
      have h7 : 0 ≤ 8 * θ * C := by have := h1.θ0; have := h1.C0; positivity
      exact pos_of_mul_pos_right h6 h7
    rw [quad_smulM, quad_smulM, quad_eq_qf]; positivity
  · have hm := h1.m0_pos
    have hct : 0 < c * θ := mul_pos h1.c0 h1.θ0
    have a1 : (z E).im ≤ Cz := (Complex.im_le_norm _).trans (hz.shift.bdd E)
    have a2 : (μ E)⁻¹ ≤ (m0 c C)⁻¹ := inv_anti₀ hm (H.μ_mem E).1
    have a3 : qf (A E) ξ ≤ (c * θ)⁻¹ * nsq ξ := by
      rw [inv_mul_eq_div, le_div_iff₀ hct, mul_comm]; exact (H.A_nn E ξ).2
    have a4 := (H.A_nn E ξ).1
    have a5 := hz.shift.im_nn E
    have a6 : 0 ≤ (μ E)⁻¹ := inv_nonneg.2 (hm.le.trans (H.μ_mem E).1)
    change quad ((2 * (z E).im) • (μ E)⁻¹ • A E) ξ ≤ _
    rw [quad_smulM, quad_smulM, quad_eq_qf]
    calc 2 * (z E).im * ((μ E)⁻¹ * qf (A E) ξ) ≤ 2 * Cz * ((m0 c C)⁻¹ * ((c * θ)⁻¹ * nsq ξ)) :=
          mul_le_mul (by linarith) (mul_le_mul a2 a3 a4 (inv_nonneg.2 hm.le)) (mul_nonneg a6 a4) (by linarith)
      _ = 2 * Cz * ((m0 c C)⁻¹ * (c * θ)⁻¹) * nsq ξ := by ring

/-- **One scalar for both limits.** -/
theorem exists_all (hR : R.Good) (hac : ACw σ u v) :
    ∃ (D : ℝ → ℝ) (z : ℝ → ℂ) (Sg : ℝ → Matrix (Fin 3) (Fin 3) ℝ) (Cz : ℝ), (∀ E, 0 < D E) ∧ Measurable D ∧
      (∃ K : ℝ, ∀ᵐ E ∂(dosW σ u v), D E ≤ K) ∧ WeakAbel σ u v D ∧ ShiftOK u v z Sg Cz ∧
      (∀ᵐ E ∂(dosW σ u v), ∀ ξ, quad ((2 * (z E).im) • Sg E) ξ = D E * nsq ξ) ∧
      ∀ (ξ : Fin 3 → ℝ) (K : Set ℝ), IsCompact K → K ⊆ Ioo u v →
        Tendsto (fun η : ℝ => ∫⁻ E in K, exc σ (siteBasis 0) z Sg ξ η E) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨z, Sg, Cz, hB, hz, h1, h2, ⟨K₀, h3⟩⟩ := profile_data hR hac
  obtain ⟨d, a1, a2, a3, a4⟩ := isotropy_pos h1 h2 (weakAbel_of_torus hB hz hac)
  refine ⟨d, z, Sg, Cz, a1, a2, ⟨K₀, a4.mono fun E hE => ?_⟩, a3, hz.shift, a4.mono fun E hE => hE.2, fun ξ K hK hKW => ?_⟩
  · have h5 := h3 E (Pi.single 0 1)
    have h6 : nsq (Pi.single 0 1 : Fin 3 → ℝ) = 1 := by simp [nsq, Pi.single_apply]
    rwa [hE.2, h6, mul_one, mul_one] at h5
  · have h7 := profile_L1 hB hz hac (Finsupp.single 0 1) ξ hK hKW (f := K.indicator fun _ => (1 : ℝ))
      (measurable_const.indicator hK.measurableSet) (M := 1)
      (fun x => by by_cases hx : x ∈ K <;> simp [hx]) (fun x hx => indicator_of_notMem hx _)
    rw [srcV_e0] at h7
    refine h7.congr fun η => ?_
    rw [← lintegral_indicator hK.measurableSet]
    refine lintegral_congr fun E => ?_
    by_cases hE : E ∈ K <;> simp [hE]

end RunData

/-- **Conductivity in `L¹(dE)` on compact parts of the window**, from a good run and the fourth moment of the lattice resolvent. -/
theorem conductivity_L1 {R : RunData σ u v} (hR : R.Good) (hac : ACw σ u v) (h4 : LatticeFourth σ u v) :
    ∃ D : ℝ → ℝ, (∀ E, 0 < D E) ∧ Measurable D ∧ (∃ K : ℝ, ∀ᵐ E ∂(dosW σ u v), D E ≤ K) ∧ WeakAbel σ u v D ∧
      ∀ (ℓ : Fin 3 → ℝ) (K : Set ℝ), IsCompact K → K ⊆ Ioo u v →
        Tendsto (fun η : ℝ => ∫⁻ E in K, ‖kubo σ ℓ E η - (((∑ i, ℓ i ^ 2) * (rhoW σ u v E * D E) : ℝ) : ℂ)‖ₑ) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨D, z, Sg, Cz, a1, a2, ⟨B, a3⟩, a4, a5, a6, a7⟩ := RunData.exists_all hR hac
  exact ⟨D, a1, a2, ⟨B, a3⟩, a4, fun ℓ K hK hKW =>
    conductivity_L1_of_profile hac a5 (fun E => (a1 E).le) a2 a3 a6 h4 ℓ hK hKW fun ξ => a7 ξ K hK hKW⟩

/-- **One coefficient for the linear growth and for the conductivity in `L¹(dE)`**, at small disorder. The second part has the
additional hypothesis `LatticeFourth`. -/
theorem growth_and_conductivity_L1 {u v : ℝ} (hu : -6 < u) (huv : u ≤ v) (hv : v < 6) :
    ∃ σ₀ : ℝ, 0 < σ₀ ∧ ∀ σ : ℝ, 0 < σ → σ < σ₀ → (∃ R : RunData σ u v, R.Good) → Moment4 σ u v → ∃ D : ℝ → ℝ, LinearGrowth σ u v D ∧
      (LatticeFourth σ u v → ∀ (ℓ : Fin 3 → ℝ) (K : Set ℝ), IsCompact K → K ⊆ Ioo u v →
        Tendsto (fun η : ℝ => ∫⁻ E in K, ‖kubo σ ℓ E η - (((∑ i, ℓ i ^ 2) * (rhoW σ u v E * D E) : ℝ) : ℂ)‖ₑ) (𝓝[>] 0) (𝓝 0)) := by
  obtain ⟨σ₀, h0, h⟩ := acW_small hu huv hv
  refine ⟨min σ₀ 6, lt_min h0 (by norm_num), fun σ h1 h2 ⟨_, hR⟩ hM => ?_⟩
  have hac := h σ h1 (h2.trans_le (min_le_left _ _))
  obtain ⟨D, z, Sg, Cz, a1, a2, ⟨B, a3⟩, a4, a5, a6, a7⟩ := RunData.exists_all hR hac
  exact ⟨D, linearGrowth_of_weakAbel h1 (h2.trans_le (min_le_right _ _)) hu hv a1 a2 ⟨B, a3⟩ a4 hM, fun h4 ℓ K hK hKW =>
    conductivity_L1_of_profile hac a5 (fun E => (a1 E).le) a2 a3 a6 h4 ℓ hK hKW fun ξ => a7 ξ K hK hKW⟩

end

end Anderson3D.Diffu
