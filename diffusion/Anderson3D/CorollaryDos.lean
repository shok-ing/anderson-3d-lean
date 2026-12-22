import Anderson3D.MainTheorem
import Anderson3D.DiffuFilter

/-!
# First corollary: the density of states measure is absolutely continuous in the band

`dosMeasure σ x` is the averaged spectral measure at the site `x`: the mean of `spectralMeasure σ ω x` over the
independent fair signs `ω`. It is a probability measure (`isProbabilityMeasure_dosMeasure`), it does not depend on
the site (`dosMeasure_eq`), and for `f ≥ 0` continuous its integral is the mean of `⟪e_x, f(H) e_x⟫`
(`lintegral_dosMeasure`).

`anderson_main_dos` repeats the conclusions of `anderson_main` and adds, for the same interval and the same `σ`,
that this measure is absolutely continuous there and has mass on every open subinterval.

The corollary is elementary: a Borel null set in the interval has no mass for almost every `ω`, so it has no mass in
the mean. It says nothing about the regularity of the density beyond its existence.
-/

namespace Anderson3D.Corollary

open MeasureTheory Set Filter
open Anderson3D Anderson3D.Operator Anderson3D.VectorSpectral Anderson3D.Diffu
open scoped InnerProductSpace ENNReal

noncomputable section

lemma measurable_spectralMeasure (σ : ℝ) (x : Site3D) :
    Measurable fun ω : Config3D => spectralMeasure σ ω x := by
  have h := (measurable_vectorMeasure σ).comp
    (measurable_id.prodMk (measurable_const (a := siteBasis x)) : Measurable fun ω : Config3D => (ω, siteBasis x))
  have e : (fun ω : Config3D => spectralMeasure σ ω x) = fun ω => vectorMeasure σ ω (siteBasis x) :=
    funext fun ω => (vectorMeasure_siteBasis σ ω x).symm
  rw [e]; exact h

/-- **The density of states measure**, as the averaged spectral measure at the site `x`. -/
def dosMeasure (σ : ℝ) (x : Site3D) : Measure ℝ :=
  bernoulliMeasure3D.bind fun ω => spectralMeasure σ ω x

/-- Its value on a Borel set is the mean of the spectral measures. -/
theorem dosMeasure_apply (σ : ℝ) (x : Site3D) {B : Set ℝ} (hB : MeasurableSet B) :
    dosMeasure σ x B = ∫⁻ ω, spectralMeasure σ ω x B ∂bernoulliMeasure3D :=
  Measure.bind_apply hB (measurable_spectralMeasure σ x).aemeasurable

instance isProbabilityMeasure_dosMeasure (σ : ℝ) (x : Site3D) : IsProbabilityMeasure (dosMeasure σ x) :=
  ⟨by rw [dosMeasure_apply σ x MeasurableSet.univ]; simp⟩

/-- Its integrals are the means of `⟪e_x, f(H) e_x⟫`. -/
theorem lintegral_dosMeasure (σ : ℝ) (x : Site3D) {f : ℝ → ℝ} (hf : Continuous f) (h0 : ∀ t, 0 ≤ f t) :
    ∫⁻ t, ENNReal.ofReal (f t) ∂(dosMeasure σ x) =
      ∫⁻ ω, ENNReal.ofReal (⟪siteBasis x, cfc f (ham3D σ ω) (siteBasis x)⟫_ℂ).re ∂bernoulliMeasure3D := by
  rw [dosMeasure, Measure.lintegral_bind (measurable_spectralMeasure σ x).aemeasurable
    hf.measurable.ennreal_ofReal.aemeasurable]
  refine lintegral_congr fun ω => ?_
  rw [← integral_vectorMeasure σ ω _ hf, ← vectorMeasure_siteBasis]
  exact (ofReal_integral_eq_lintegral_ofReal ((memLp_cont σ ω hf _).integrable one_le_two)
    (Eventually.of_forall h0)).symm

/-- The spectral measures move with the potential. -/
lemma spectralMeasure_shift (σ : ℝ) (ω : Config3D) (v x : Site3D) :
    spectralMeasure σ (shiftC v ω) (x + v) = spectralMeasure σ ω x := by
  rw [← vectorMeasure_siteBasis σ ω x]
  have : IsFiniteMeasure (spectralMeasure σ (shiftC v ω) (x + v)) := by
    rw [← vectorMeasure_siteBasis]; infer_instance
  refine vectorMeasure_unique σ ω _ fun f hf => ?_
  rw [← vectorMeasure_siteBasis, integral_vectorMeasure σ _ _ hf, ← shiftV_site]
  have h : shiftV v (cfc f (ham3D σ ω) (siteBasis x)) = cfc f (ham3D σ (shiftC v ω)) (shiftV v (siteBasis x)) :=
    relab_cfc (hop_add v) ω hf _
  rw [← h, LinearIsometry.inner_map_map]

/-- **It does not depend on the site.** -/
theorem dosMeasure_eq (σ : ℝ) (x : Site3D) : dosMeasure σ x = dosMeasure σ 0 := by
  ext B hB
  rw [dosMeasure_apply σ x hB, dosMeasure_apply σ 0 hB]
  have h := (mp_shiftC x).lintegral_comp
    (f := fun ω => spectralMeasure σ ω x B) (Measure.measurable_measure.1 (measurable_spectralMeasure σ x) B hB)
  rw [← h]
  refine lintegral_congr fun ω => ?_
  have h1 := spectralMeasure_shift σ ω x 0
  rw [zero_add] at h1
  rw [h1]

/-- If almost surely no null subset of `I` has mass, the mean is absolutely continuous on `I`. -/
theorem dosMeasure_restrict_ac {σ : ℝ} {I : Set ℝ} (hI : MeasurableSet I)
    (h : ∀ᵐ ω ∂bernoulliMeasure3D, ∀ x : Site3D, ∀ N ⊆ I, volume N = 0 → spectralMeasure σ ω x N = 0)
    (x : Site3D) : (dosMeasure σ x).restrict I ≪ volume := by
  refine Measure.AbsolutelyContinuous.mk fun N hN h0 => ?_
  rw [Measure.restrict_apply hN, dosMeasure_apply σ x (hN.inter hI)]
  refine (lintegral_congr_ae ?_).trans lintegral_zero
  filter_upwards [h] with ω hω
  exact hω x _ inter_subset_right (measure_mono_null inter_subset_left h0)

/-- If almost surely some site has mass on `B`, the mean has mass on `B`. -/
theorem dosMeasure_pos {σ : ℝ} {B : Set ℝ} (hB : MeasurableSet B)
    (h : ∀ᵐ ω ∂bernoulliMeasure3D, ∃ x : Site3D, 0 < spectralMeasure σ ω x B) (x : Site3D) :
    0 < dosMeasure σ x B := by
  refine pos_iff_ne_zero.2 fun h0 => ?_
  have h1 : ∀ z : Site3D, ∀ᵐ ω ∂bernoulliMeasure3D, spectralMeasure σ ω z B = 0 := fun z => by
    have h2 : dosMeasure σ z B = 0 := by rw [dosMeasure_eq, ← dosMeasure_eq σ x]; exact h0
    rw [dosMeasure_apply σ z hB] at h2
    exact (lintegral_eq_zero_iff (Measure.measurable_measure.1 (measurable_spectralMeasure σ z) B hB)).1 h2
  obtain ⟨ω, h2, z, h3⟩ := ((ae_all_iff.2 h1).and h).exists
  exact h3.ne' (h2 z)

/-- **Main theorem with the density of states.** The interval, `σ₀` and the almost sure conclusions are those of
`anderson_main`. For the same `σ` the density of states measure, at every site, is absolutely continuous on
`I = (u, v)` and has positive mass on every nonempty open subinterval of `I`. No hypothesis is used. -/
theorem anderson_main_dos {a b : ℝ} (ha : -6 < a) (hab : a ≤ b) (hb : b < 6) :
    ∃ u v : ℝ, -6 < u ∧ u < a ∧ b < v ∧ v < 6 ∧ ∃ σ₀ : ℝ, 0 < σ₀ ∧ ∀ σ : ℝ, 0 < σ → σ < σ₀ →
      (∀ᵐ ω ∂bernoulliMeasure3D,
        Ioo u v ⊆ spectrum ℝ (ham3D σ ω) ∧
        range (spectralProj σ ω (measurableSet_Ioo (a := u) (b := v))) ⊆ (acSubspace σ ω : Set Hilb3D) ∧
        ∀ c d : ℝ, u ≤ c → c < d → d ≤ v →
          spectralProj σ ω (measurableSet_Ioo (a := c) (b := d)) ≠ 0) ∧
      ∀ x : Site3D, (dosMeasure σ x).restrict (Ioo u v) ≪ volume ∧
        ∀ c d : ℝ, u ≤ c → c < d → d ≤ v → 0 < dosMeasure σ x (Ioo c d) := by
  obtain ⟨u, v, h1, h2, h3, h4, σ₀, h5, h⟩ :=
    FullAssemblyRepaired3.anderson3d_pure_AC_manuscript ha hab hb
  refine ⟨u, v, h1, h2, h3, h4, σ₀, h5, fun σ g1 g2 => ⟨?_, fun x => ⟨?_, fun c d e1 e2 e3 => ?_⟩⟩⟩
  · filter_upwards [h σ g1 g2] with ω hω
    refine ⟨hω.1, range_spectralProj_subset_ac σ ω measurableSet_Ioo hω.2.1, fun c d e1 e2 e3 => ?_⟩
    obtain ⟨x, hx⟩ := hω.2.2 c d e1 e2 e3
    exact spectralProj_ne_zero σ ω measurableSet_Ioo hx
  · exact dosMeasure_restrict_ac measurableSet_Ioo ((h σ g1 g2).mono fun ω hω => hω.2.1) x
  · exact dosMeasure_pos measurableSet_Ioo ((h σ g1 g2).mono fun ω hω => hω.2.2 c d e1 e2 e3) x

/-- **The averaged spectral measure is absolutely continuous on `[a, b]`** for all small `σ`. -/
theorem dos_ac_on_band {a b : ℝ} (ha : -6 < a) (hab : a ≤ b) (hb : b < 6) :
    ∃ σ₀ : ℝ, 0 < σ₀ ∧ ∀ σ : ℝ, 0 < σ → σ < σ₀ → ∀ x : Site3D,
      (dosMeasure σ x).restrict (Icc a b) ≪ volume := by
  obtain ⟨u, v, -, h2, h3, -, σ₀, h5, h⟩ := anderson_main_dos ha hab hb
  refine ⟨σ₀, h5, fun σ g1 g2 x => ?_⟩
  have hs : Icc a b ⊆ Ioo u v := fun t ht => ⟨h2.trans_le ht.1, ht.2.trans_lt h3⟩
  exact (Measure.restrict_mono hs le_rfl).absolutelyContinuous.trans ((h σ g1 g2).2 x).1

end

end Anderson3D.Corollary
