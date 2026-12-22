import Anderson3D.ExactGrowth
import Anderson3D.DiffuFinalFin

/-!
# Diffusion, exact growth and conductivity with one coefficient

* **`exact_diffusion`**: for every window `-6 < u < v < 6` and every small fixed disorder there is one bounded measurable `D > 0` with
  the limit law for every packet (`DiffusesOn`), linear growth of the second moments with the exact slope for smooth packets, the
  conductivity in `L¹` of the energy (`GrowthAndConductivity`), and the lower bound for every packet with its examples. The averaged
  spectral measure has a density on the window.
* `finite_of_exact`: it contains `DiffusionFinite`.
* `rho_density`: `rhoW` is the density of the averaged spectral measure. `meas_kubo`: the regularized conductivity is a measurable
  function of the energy.

The smooth packets are the finite sums `∑ j, F j (H) (w j)` with smooth `F j` of compact support in the window and fixed vectors `w j` of
finite support. Convergence is in `L^q` of the signs for `1 ≤ q < 2`, not almost sure.
-/

namespace Anderson3D.Exact

open MeasureTheory Set Filter Topology ProbabilityTheory
open Anderson3D.Corollary Anderson3D.Operator Anderson3D.VectorSpectral Anderson3D.Diffu Anderson3D.MsdLat DiffuSketch
open scoped ENNReal NNReal InnerProductSpace

open Anderson3D.Stage0Discharge Anderson3D.Bdry

noncomputable section

attribute [local irreducible] vectorMeasure evol

variable {σ u v : ℝ} {D D' : ℝ → ℝ}

/-! ### Changing `D` on a null set -/

lemma ae_vm (he : ∀ᵐ E ∂(dosW σ u v), D E = D' E) : ∀ᵐ ω ∂bernoulliMeasure3D,
    ∀ ψ ∈ range (spectralProj σ ω (measurableSet_Ioo (a := u) (b := v))), ∀ᵐ E ∂(vectorMeasure σ ω ψ), D E = D' E := by
  filter_upwards [ae_vm_of_dos he] with ω h ψ hψ
  have h3 : ∀ᵐ E ∂(vectorMeasure σ ω ψ), E ∈ Ioo u v := ae_iff.2 (vectorMeasure_compl_of_range σ ω _ hψ)
  filter_upwards [h ψ, h3] with E g1 g2 using g1 g2

theorem lin_congr (h : LinearGrowth σ u v D) (hm : Measurable D') (hp : ∀ E, 0 < D' E) (he : ∀ᵐ E ∂(dosW σ u v), D E = D' E) :
    LinearGrowth σ u v D' := by
  have hI : ∀ (n : ℕ) (F : Fin n → ℝ → ℂ) (w : Fin n → Hilb3D), (∀ j, SmoothFilter u v (F j)) → ∀ᵐ ω ∂bernoulliMeasure3D,
      ∀ᵐ E ∂(vectorMeasure σ ω (pkt σ F w ω)), D E = D' E := fun n F w hF =>
    (ae_vm he).mono fun ω hω => hω _ (pkt_range hF ω)
  have hdos : ∀ F : ℝ → ℂ, SmoothFilter u v F → ∫ E, ‖F E‖ ^ 2 * D E ∂(dosMeasure σ 0) = ∫ E, ‖F E‖ ^ 2 * D' E ∂(dosMeasure σ 0) := by
    intro F hF
    rw [dosW, ae_restrict_iff' measurableSet_Ioo] at he
    refine integral_congr_ae ?_
    filter_upwards [he] with E hE
    by_cases h1 : E ∈ Ioo u v
    · simp only [hE h1]
    · have : F E = 0 := image_eq_zero_of_notMem_tsupport fun h => h1 (hF.supp h)
      simp only [this, norm_zero, zero_pow two_ne_zero, zero_mul]
  obtain ⟨K, hK⟩ := h.bdd
  refine ⟨hm, hp, ⟨K, ?_⟩, h.summable, fun n F w hF hw q h1 h2 i j => ?_, fun n F w hF => ?_, fun n F w hF hw i j ε hε => ?_,
    fun n F w hF hw Φ K a q hΦ ha hq haq hB => ?_, fun F hF ℓ => ?_, fun F hF hne ℓ hℓ => ?_⟩
  · filter_upwards [hK, he] with E h1 h2
    exact h2 ▸ h1
  · refine (h.second n F w hF hw q h1 h2 i j).congr fun T => lintegral_congr_ae ?_
    filter_upwards [hI n F w hF] with ω hω
    simp only [integral_congr_ae hω]
  · filter_upwards [hI n F w hF, h.slope n F w hF] with ω hω hs h0
    exact ⟨(hs h0).1.congr hω, integral_congr_ae hω ▸ (hs h0).2⟩
  · refine (h.normalized n F w hF hw i j ε hε).congr fun T => measure_congr ?_
    filter_upwards [hI n F w hF] with ω hω
    refine propext ?_
    simp only [integral_congr_ae hω]
  · refine (h.growth n F w hF hw Φ K a q hΦ ha hq haq hB).congr fun T => lintegral_congr_ae ?_
    filter_upwards [hI n F w hF] with ω hω
    have : ∫ E, ∫ y, Φ y ∂(Measure.pi fun _ : Fin 3 => gaussianReal 0 (2 * D E).toNNReal) ∂(vectorMeasure σ ω (pkt σ F w ω)) =
        ∫ E, ∫ y, Φ y ∂(Measure.pi fun _ : Fin 3 => gaussianReal 0 (2 * D' E).toNNReal) ∂(vectorMeasure σ ω (pkt σ F w ω)) :=
      integral_congr_ae (hω.mono fun E hE => by simp only [hE])
    simp only [this]
  · rw [← hdos F hF]; exact h.mean F hF ℓ
  · rw [← hdos F hF]; exact h.mean_pos F hF hne ℓ hℓ

lemma rho_congr (he : ∀ᵐ E ∂(dosW σ u v), D E = D' E) : ∀ᵐ E, rhoW σ u v E * D E = rhoW σ u v E * D' E := by
  have h1 := (Measure.withDensity_rnDeriv_le (dosW σ u v) volume).absolutelyContinuous.ae_le he
  have h2 := (ae_withDensity_iff (Measure.measurable_rnDeriv (dosW σ u v) volume)).1 h1
  filter_upwards [h2] with E hE
  by_cases h0 : (dosW σ u v).rnDeriv volume E = 0
  · simp only [rhoW, h0, ENNReal.toReal_zero, zero_mul]
  · rw [hE h0]

theorem gc_congr (h : GrowthAndConductivity σ u v D) (hm : Measurable D') (hp : ∀ E, 0 < D' E)
    (he : ∀ᵐ E ∂(dosW σ u v), D E = D' E) : GrowthAndConductivity σ u v D' := by
  refine ⟨lin_congr h.1 hm hp he, fun ℓ K hK hKW => (h.2 ℓ K hK hKW).congr fun η => ?_⟩
  refine lintegral_congr_ae (ae_restrict_of_ae ?_)
  filter_upwards [rho_congr he] with E hE
  simp only [hE]

/-! ### One theorem -/

/-- **One window, one threshold, one `D`**: the averaged spectral measure has a density; `D` is measurable, positive and bounded; the
limit law for every packet; exact growth for smooth packets, and conductivity; the lower bound for every packet, with examples. -/
def ExactDiffusion : Prop :=
  ∀ u v : ℝ, -6 < u → u < v → v < 6 → ∃ σ₀ : ℝ, 0 < σ₀ ∧ ∀ σ : ℝ, 0 < σ → σ < σ₀ → dosW σ u v ≪ volume ∧
    ∃ (D : ℝ → ℝ) (K : ℝ), Measurable D ∧ (∀ E, 0 < D E ∧ D E ≤ K) ∧ DiffusesOn σ u v D ∧ GrowthAndConductivity σ u v D ∧
      GrowsLinearly σ u v D ∧ FiniteExamples σ u v D

theorem exact_diffusion : ExactDiffusion := by
  intro u v hu huv hv
  obtain ⟨c, N, R, -, -, hG⟩ := MomRun.exists_groupInput hu huv.le hv
  obtain ⟨σ₁, h1, hF⟩ := MomRun.resolventFourth_of_theoremA R (MomRun.ThmA.theoremA_of_groupInput R hG)
  have hs := bandUV_spec hu huv.le hv
  obtain ⟨u₀, v₀, a1, a2, a3, a4, σ₂, h2, hR⟩ := goodRuns u v hu huv.le hv
  obtain ⟨σ₃, h3, hac⟩ := acW_small a1 (a2.le.trans (huv.le.trans a3.le)) a4
  obtain ⟨u₂, v₂, -, b2, b3, -, σ₄, h4, g⟩ := anderson_main hu huv.le hv
  refine ⟨min (min σ₁ σ₂) (min (min σ₃ σ₄) 6), by positivity, fun σ s0 s => ?_⟩
  have s1 : σ < σ₁ := s.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have s2 : σ < σ₂ := s.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have s3 : σ < σ₃ := s.trans_le ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
  have s4 : σ < σ₄ := s.trans_le ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
  have s6 : σ < 6 := s.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hF' := hF σ s0 s1 u v hs.2.1 huv.le hs.2.2.1
  obtain ⟨Q, hQ⟩ := hR σ s0 s2
  have hAC := hac σ s0 s3
  have sub : Ioo u v ⊆ Ioo u₀ v₀ := Ioo_subset_Ioo a2.le a3.le
  obtain ⟨D, z, Sg, Cz, d1, d2, ⟨B, d3⟩, d4, d5, d6, d7⟩ := RunData.exists_all hQ hAC
  have hB := ae_dosW_mono (σ := σ) sub d3
  have hW := weakAbel_mono sub d4
  have hGC : GrowthAndConductivity σ u v D :=
    ⟨linearGrowth_of_weakAbel s0 s6 hu hv d1 d2 ⟨B, hB⟩ hW (MomTime.moment4_of_resolventFourth hF'), fun ℓ K hK hKW =>
      conductivity_L1_of_profile (acW_mono sub hAC) (shiftOK_mono sub d5) (fun E => (d1 E).le) d2 hB (ae_dosW_mono sub d6)
        (latticeFourth_of_resolventFourth hF') ℓ hK hKW fun ξ => d7 ξ K hK (hKW.trans sub)⟩
  have hDO : DiffusesOn σ u v D := fun ψ hψ hr Φ hΦ hB ε hε => by
    obtain ⟨M, hM⟩ := hB
    simp only [inner_heat d1 hΦ]
    exact packet_limit (fun E => (d1 E).le) d2 hW hψ hr hΦ hM hε
  set D' : ℝ → ℝ := fun E => if D E ≤ B then D E else 1 with hD'
  have e1 : Measurable D' := Measurable.ite (measurableSet_le d2 measurable_const) d2 measurable_const
  have e2 : ∀ E, 0 < D' E ∧ D' E ≤ max B 1 := fun E => by
    by_cases hE : D E ≤ B
    · simp only [hD', ite_eq_left hE]; exact ⟨d1 E, hE.trans (le_max_left _ _)⟩
    · simp only [hD', ite_eq_right hE]; exact ⟨one_pos, le_max_right _ _⟩
  have e3 : ∀ᵐ E ∂(dosW σ u v), D E = D' E := hB.mono fun E hE => by simp only [hD', ite_eq_left hE]
  have e4 := hDO.congr e3
  have e5 := e4.lower e1 e2
  refine ⟨BdryRun.dosW_ac (acW_mono sub hAC), D', max B 1, e1, e2, e4, gc_congr hGC e1 (fun E => (e2 E).1) e3, e5,
    e5.finiteExamples fun c d k1 k2 k3 => ?_⟩
  filter_upwards [g σ s0 s4] with ω hω
  exact hω.2.2 c d (b2.le.trans k1) k2 (k3.trans b3.le)

/-- It contains `diffusion_finite`. -/
theorem finite_of_exact (h : ExactDiffusion) : DiffusionFinite := by
  intro a b ha hab hb
  obtain ⟨σ₀, h0, g⟩ := h ((a - 6) / 2) ((b + 6) / 2) (by linarith) (by linarith) (by linarith)
  refine ⟨(a - 6) / 2, (b + 6) / 2, by linarith, by linarith, by linarith, by linarith, σ₀, h0, fun σ s0 s1 => ?_⟩
  obtain ⟨-, D, K, h1, h2, h3, -, h5, h6⟩ := g σ s0 s1
  exact ⟨D, K, h1, h2, h3, h5, h6⟩

/-! ### Conductivity: the integrand is a measurable function of the energy, and `ρ` is the density -/

theorem meas_kubo (ℓ : Fin 3 → ℝ) {η : ℝ} (hη : 0 < η) : Measurable fun E => kubo σ ℓ E η := by
  have e : (fun E => kubo σ ℓ E η) = fun E => ((Real.pi⁻¹ * ∫ ω, curS σ ℓ η ω E ∂bernoulliMeasure3D : ℝ) : ℂ) :=
    funext fun E => kubo_eq ℓ E hη
  rw [e]
  have h := (cont_curS (σ := σ) ℓ hη).stronglyMeasurable.integral_prod_left' (μ := bernoulliMeasure3D)
  exact Complex.measurable_ofReal.comp (h.measurable.const_mul _)

theorem rho_density (h : dosW σ u v ≪ volume) : volume.withDensity (fun E => ENNReal.ofReal (rhoW σ u v E)) = dosW σ u v := by
  have : IsFiniteMeasure (dosW σ u v) := by unfold dosW; infer_instance
  conv_rhs => rw [← Measure.withDensity_rnDeriv_eq _ _ h]
  refine withDensity_congr_ae ?_
  filter_upwards [Measure.rnDeriv_lt_top (dosW σ u v) volume] with E hE
  exact ENNReal.ofReal_toReal hE.ne

end

end Anderson3D.Exact
