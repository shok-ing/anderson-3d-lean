import Anderson3D.DiffuProfLim
import Anderson3D.BdryDosAc

/-!
# The averaged mass of a resolvent column converges in `L¹` of the energy

* `poisson_L1`: for integrable `g`, the Poisson integral at height `η` tends to `π g` in `L¹` on sets of finite measure.
* `mass_L1`: `η E ‖R(E + iη) e₀‖² → π ρ(E)` in `L¹(K, dE)` for compact `K` in the window, `ρ` the density of `dosW`.
-/

namespace Anderson3D.Diffu

open MeasureTheory Set Filter Topology Anderson3D Anderson3D.Corollary Anderson3D.Operator Anderson3D.VectorSpectral
open scoped ENNReal

noncomputable section

/-- Poisson integral. -/
def Pg (η : ℝ) (g : ℝ → ℝ) (E : ℝ) : ℝ := ∫ l, η / ((l - E) ^ 2 + η ^ 2) * g l

lemma enorm_ker {η : ℝ} (hη : 0 < η) (x y : ℝ) : ‖η / (x ^ 2 + η ^ 2) * y‖ₑ = pk η x * ‖y‖ₑ := by
  rw [enorm_mul, pk]; congr 1; exact Real.enorm_of_nonneg (by positivity)

lemma Pg_enorm_le {η : ℝ} (hη : 0 < η) (g : ℝ → ℝ) (E : ℝ) : ‖Pg η g E‖ₑ ≤ ∫⁻ l, pk η (l - E) * ‖g l‖ₑ := by
  refine (enorm_integral_le_lintegral_enorm _).trans (le_of_eq ?_)
  exact lintegral_congr fun l => enorm_ker hη _ _

lemma Pg_bdd {η : ℝ} (hη : 0 < η) {g : ℝ → ℝ} {M : ℝ} (hM : ∀ x, ‖g x‖ ≤ M) (E : ℝ) :
    ‖Pg η g E‖ₑ ≤ ENNReal.ofReal Real.pi * ENNReal.ofReal M := by
  refine (Pg_enorm_le hη g E).trans ?_
  calc _ ≤ ∫⁻ l, pk η (l - E) * ENNReal.ofReal M := lintegral_mono fun l => by
        refine mul_le_mul_right ?_ _
        rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (hM l)
    _ = _ := by rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top, lint_pk' hη]

lemma meas_ker {η : ℝ} (hη : 0 < η) : Continuous fun p : ℝ × ℝ => η / ((p.2 - p.1) ^ 2 + η ^ 2) :=
  continuous_const.div (by fun_prop) fun p => by positivity

lemma meas_Pg {η : ℝ} (hη : 0 < η) {g : ℝ → ℝ} (hg : Measurable g) : Measurable (Pg η g) := by
  have h : Measurable fun p : ℝ × ℝ => η / ((p.2 - p.1) ^ 2 + η ^ 2) * g p.2 := (meas_ker hη).measurable.mul (hg.comp measurable_snd)
  exact h.stronglyMeasurable.integral_prod_right'.measurable

lemma Pg_L1 {η : ℝ} (hη : 0 < η) {g : ℝ → ℝ} (hg : Measurable g) : ∫⁻ E, ‖Pg η g E‖ₑ ≤ ENNReal.ofReal Real.pi * ∫⁻ l, ‖g l‖ₑ := by
  refine (lintegral_mono fun E => Pg_enorm_le hη g E).trans (le_of_eq ?_)
  have hj : Measurable fun p : ℝ × ℝ => pk η (p.2 - p.1) * ‖g p.2‖ₑ := by
    have h := Measurable.comp (meas_pk hη) measurable_swap
    simp only [Function.comp_def] at h
    exact h.mul (hg.enorm.comp measurable_snd)
  rw [lintegral_lintegral_swap hj.aemeasurable, ← lintegral_const_mul _ hg.enorm]
  refine lintegral_congr fun l => ?_
  rw [lintegral_mul_const' _ _ enorm_ne_top, lint_pk hη]

lemma Pg_sub {η : ℝ} (hη : 0 < η) {g₁ g₂ : ℝ → ℝ} (h1 : Integrable g₁) (h2 : Integrable g₂) (E : ℝ) :
    Pg η (g₁ - g₂) E = Pg η g₁ E - Pg η g₂ E := by
  have i : ∀ {g : ℝ → ℝ}, Integrable g → Integrable fun l => η / ((l - E) ^ 2 + η ^ 2) * g l := fun {g} hg => by
    refine hg.bdd_mul (c := η⁻¹) (Continuous.aestronglyMeasurable ?_) (Eventually.of_forall fun l => ?_)
    · exact continuous_const.div (by fun_prop) fun p => by positivity
    · rw [Real.norm_of_nonneg (by positivity), div_le_iff₀ (by positivity), inv_mul_eq_div, le_div_iff₀ hη]
      nlinarith [sq_nonneg (l - E)]
  rw [Pg, Pg, Pg, ← integral_sub (i h1) (i h2)]
  exact integral_congr_ae (Eventually.of_forall fun l => by simp only [Pi.sub_apply]; ring)

/-- Pointwise convergence for test functions. -/
lemma Pg_point {g : ℝ → ℝ} (hg : Continuous g) (hc : HasCompactSupport g) (E : ℝ) :
    Tendsto (fun η => Pg η g E) (𝓝[>] 0) (𝓝 (Real.pi * g E)) := by
  have h := Bdry.poisson_test (μ := Measure.dirac E) hg hc
  rw [integral_dirac] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with η hη
  refine integral_congr_ae (Eventually.of_forall fun l => ?_)
  simp only [Bdry.cauchyT]
  rw [integral_dirac, Complex.inv_im, Complex.normSq_apply]
  simp
  ring

/-- **The Poisson kernel is an approximate identity in `L¹`.** -/
theorem poisson_L1 {g : ℝ → ℝ} (hg : Integrable g) (hm : Measurable g) {K : Set ℝ} (hK : volume K ≠ ∞) :
    Tendsto (fun η => ∫⁻ E in K, ‖Pg η g E - Real.pi * g E‖ₑ) (𝓝[>] 0) (𝓝 0) := by
  have hpi : ENNReal.ofReal Real.pi ≠ ∞ := ENNReal.ofReal_ne_top
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = ε / 2 / (2 * ENNReal.ofReal Real.pi) := ⟨_, rfl⟩
  have h2p : 2 * ENNReal.ofReal Real.pi ≠ ∞ := ENNReal.mul_ne_top ENNReal.ofNat_ne_top hpi
  have hδ0 : δ ≠ 0 := by rw [hδ]; exact (ENNReal.div_pos (ENNReal.half_pos hε.ne').ne' h2p).ne'
  obtain ⟨f, f1, f2, f3, f4⟩ := hg.exists_hasCompactSupport_lintegral_sub_le hδ0
  obtain ⟨M, hM⟩ := f1.exists_bound_of_continuous f3
  have hlim : Tendsto (fun η => ∫⁻ E in K, ‖Pg η f E - Real.pi * f E‖ₑ) (𝓝[>] 0) (𝓝 0) := by
    have h0 : Tendsto (fun η => ∫⁻ E in K, ‖Pg η f E - Real.pi * f E‖ₑ) (𝓝[>] 0) (𝓝 (∫⁻ _ in K, 0)) := by
      refine tendsto_lintegral_filter_of_dominated_convergence (fun _ => 2 * (ENNReal.ofReal Real.pi * ENNReal.ofReal M)) ?_ ?_ ?_ ?_
      · filter_upwards [self_mem_nhdsWithin] with η hη
        exact ((meas_Pg hη f3.measurable).sub (f3.measurable.const_mul _)).enorm
      · filter_upwards [self_mem_nhdsWithin] with η hη
        refine Eventually.of_forall fun E => (enorm_sub_le).trans ?_
        rw [two_mul]
        refine add_le_add (Pg_bdd hη hM E) ?_
        rw [enorm_mul, Real.enorm_of_nonneg Real.pi_pos.le]
        refine mul_le_mul_right ?_ _
        rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (hM E)
      · rw [setLIntegral_const]
        exact ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofNat_ne_top (ENNReal.mul_ne_top hpi ENNReal.ofReal_ne_top)) hK
      · refine Eventually.of_forall fun E => ?_
        have h1 := ((Pg_point f3 f1 E).sub_const (Real.pi * f E)).enorm
        rwa [sub_self, enorm_zero] at h1
    rwa [lintegral_zero] at h0
  filter_upwards [(ENNReal.tendsto_nhds_zero.1 hlim) (ε / 2) (ENNReal.half_pos hε.ne'), self_mem_nhdsWithin] with η h1 hη
  have hfm : Measurable (g - f) := hm.sub f3.measurable
  have e : ∀ E, ‖Pg η g E - Real.pi * g E‖ₑ ≤ (‖Pg η (g - f) E‖ₑ + ENNReal.ofReal Real.pi * ‖(g - f) E‖ₑ) + ‖Pg η f E - Real.pi * f E‖ₑ := fun E => by
    have e1 : Pg η g E - Real.pi * g E = (Pg η (g - f) E - Real.pi * (g - f) E) + (Pg η f E - Real.pi * f E) := by
      rw [Pg_sub hη hg f4, Pi.sub_apply]; ring
    rw [e1]
    refine (enorm_add_le _ _).trans (add_le_add_left ((enorm_sub_le).trans (le_of_eq ?_)) _)
    rw [enorm_mul, Real.enorm_of_nonneg Real.pi_pos.le]
  calc _ ≤ ∫⁻ E in K, ((‖Pg η (g - f) E‖ₑ + ENNReal.ofReal Real.pi * ‖(g - f) E‖ₑ) + ‖Pg η f E - Real.pi * f E‖ₑ) := lintegral_mono e
    _ = ((∫⁻ E in K, ‖Pg η (g - f) E‖ₑ) + ENNReal.ofReal Real.pi * ∫⁻ E in K, ‖(g - f) E‖ₑ) + ∫⁻ E in K, ‖Pg η f E - Real.pi * f E‖ₑ := by
        have m1 : Measurable fun E => ‖Pg η (g - f) E‖ₑ + ENNReal.ofReal Real.pi * ‖(g - f) E‖ₑ :=
          (meas_Pg hη hfm).enorm.add (hfm.enorm.const_mul _)
        rw [lintegral_add_left m1, lintegral_add_left (meas_Pg hη hfm).enorm,
          lintegral_const_mul _ hfm.enorm]
    _ ≤ (ENNReal.ofReal Real.pi * δ + ENNReal.ofReal Real.pi * δ) + ε / 2 := by
        refine add_le_add (add_le_add ?_ (mul_le_mul_right ((setLIntegral_le_lintegral _ _).trans f2) _)) h1
        exact (setLIntegral_le_lintegral _ _).trans ((Pg_L1 hη hfm).trans (mul_le_mul_right f2 _))
    _ ≤ ε / 2 + ε / 2 := by
        refine add_le_add ?_ le_rfl
        rw [← two_mul, ← mul_assoc, hδ]; exact ENNReal.mul_div_le
    _ = ε := ENNReal.add_halves ε

variable {σ u v : ℝ}

/-- Density of the averaged spectral measure on the window. -/
def rhoW (σ u v : ℝ) (E : ℝ) : ℝ := ((dosW σ u v).rnDeriv volume E).toReal

lemma dosW_fin : IsFiniteMeasure (dosW σ u v) := by unfold dosW; infer_instance

lemma meas_rhoW : Measurable (rhoW σ u v) := (Measure.measurable_rnDeriv _ _).ennreal_toReal

lemma rhoW_nonneg (E : ℝ) : 0 ≤ rhoW σ u v E := ENNReal.toReal_nonneg

lemma integrable_rhoW : Integrable (rhoW σ u v) := by
  have := dosW_fin (σ := σ) (u := u) (v := v)
  exact Measure.integrable_toReal_rnDeriv

lemma nuB_e0 : nuB σ (siteBasis 0) = dosMeasure σ 0 := by
  rw [nuB, dosMeasure]
  exact congrArg (Measure.bind bernoulliMeasure3D) (funext fun ω => vectorMeasure_siteBasis σ ω 0)

/-- The averaged mass is the Poisson integral of the density, up to `η / d²`. -/
lemma mb_split (hac : ACw σ u v) {d : ℝ} (hd : 0 < d) {η : ℝ} (hη : 0 < η) {E : ℝ} (hE : ∀ l, l ∉ Ioo u v → d ≤ |l - E|) :
    ‖(mb σ (siteBasis 0) η E).toReal - Pg η (rhoW σ u v) E‖ₑ ≤ ENNReal.ofReal (η / d ^ 2) := by
  have := dosW_fin (σ := σ) (u := u) (v := v)
  have hpm : Measurable fun l => pk η (l - E) := by
    have h := Measurable.comp (meas_pk hη) (measurable_id.prodMk (measurable_const (a := E)))
    simp only [Function.comp_def] at h
    exact h
  have h1 : mb σ (siteBasis 0) η E = (∫⁻ l, pk η (l - E) ∂(dosW σ u v)) + ∫⁻ l in (Ioo u v)ᶜ, pk η (l - E) ∂(dosMeasure σ 0) := by
    rw [mb_eq _ hη, nuB_e0, ← lintegral_add_compl _ (measurableSet_Ioo (a := u) (b := v))]; rfl
  have h2 : ∫⁻ l in (Ioo u v)ᶜ, pk η (l - E) ∂(dosMeasure σ 0) ≤ ENNReal.ofReal (η / d ^ 2) := by
    refine (setLIntegral_mono (g := fun _ => ENNReal.ofReal (η / d ^ 2)) measurable_const fun l hl => ?_).trans
      ((setLIntegral_const _ _).le.trans ?_)
    · refine ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_left hη.le (by positivity) ?_)
      have h3 : d ^ 2 ≤ (l - E) ^ 2 := by rw [← sq_abs (l - E)]; exact pow_le_pow_left₀ hd.le (hE l hl) 2
      nlinarith [sq_nonneg η]
    · exact mul_le_of_le_one_right zero_le prob_le_one
  have h3 : ∫⁻ l, pk η (l - E) ∂(dosW σ u v) = ∫⁻ l, (dosW σ u v).rnDeriv volume l * pk η (l - E) := by
    conv_lhs => rw [← Measure.withDensity_rnDeriv_eq _ _ (BdryRun.dosW_ac hac)]
    rw [lintegral_withDensity_eq_lintegral_mul _ (Measure.measurable_rnDeriv _ _) hpm]; rfl
  have hfin : ∫⁻ l, pk η (l - E) ∂(dosW σ u v) ≠ ∞ := by
    refine ((lintegral_mono fun l => ?_).trans_lt ((lintegral_const _).trans_lt (ENNReal.mul_lt_top (ENNReal.ofReal_lt_top (r := η⁻¹)) (measure_lt_top _ _)))).ne
    refine ENNReal.ofReal_le_ofReal ?_
    rw [div_le_iff₀ (by positivity), inv_mul_eq_div, le_div_iff₀ hη]; nlinarith [sq_nonneg (l - E)]
  have h4 : (∫⁻ l, pk η (l - E) ∂(dosW σ u v)).toReal = Pg η (rhoW σ u v) E := by
    have hmm : Measurable fun l => (dosW σ u v).rnDeriv volume l * pk η (l - E) := (Measure.measurable_rnDeriv _ _).mul hpm
    rw [h3, ← integral_toReal hmm.aemeasurable, Pg]
    · refine integral_congr_ae (Eventually.of_forall fun l => ?_)
      simp only [ENNReal.toReal_mul, rhoW, pk]
      rw [ENNReal.toReal_ofReal (by positivity), mul_comm]
    · filter_upwards [Measure.rnDeriv_lt_top (dosW σ u v) volume] with l hl
      exact ENNReal.mul_lt_top hl ENNReal.ofReal_lt_top
  have h5 := h2.trans_lt ENNReal.ofReal_lt_top
  rw [h1, ENNReal.toReal_add hfin h5.ne, h4, add_sub_cancel_left, Real.enorm_of_nonneg ENNReal.toReal_nonneg, ENNReal.ofReal_toReal h5.ne]
  exact h2

/-- **The averaged mass converges in `L¹`** on compact parts of the window. -/
theorem mass_L1 (hac : ACw σ u v) {K : Set ℝ} (hK : IsCompact K) (hKW : K ⊆ Ioo u v) :
    Tendsto (fun η => ∫⁻ E in K, ‖(mb σ (siteBasis 0) η E).toReal - Real.pi * rhoW σ u v E‖ₑ) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨d, hd, hdK⟩ := hK.exists_thickening_subset_open isOpen_Ioo hKW
  have hfar : ∀ E ∈ K, ∀ l, l ∉ Ioo u v → d ≤ |l - E| := fun E hE l hl => by
    by_contra h
    exact hl (hdK (Metric.mem_thickening_iff.2 ⟨E, hE, by rw [Real.dist_eq]; exact not_le.1 h⟩))
  have hv := hK.measure_lt_top (μ := volume)
  have h1 := poisson_L1 (integrable_rhoW (σ := σ) (u := u) (v := v)) meas_rhoW hv.ne
  have h2 : Tendsto (fun η : ℝ => ENNReal.ofReal (η / d ^ 2) * volume K) (𝓝[>] 0) (𝓝 0) := by
    have h3 : Tendsto (fun η : ℝ => η / d ^ 2) (𝓝[>] 0) (𝓝 0) := by
      have : Tendsto (fun η : ℝ => η / d ^ 2) (𝓝 0) (𝓝 (0 / d ^ 2)) := tendsto_id.div_const _
      rw [zero_div] at this
      exact this.mono_left nhdsWithin_le_nhds
    have h4 := ENNReal.Tendsto.mul_const (b := volume K) (ENNReal.tendsto_ofReal h3) (Or.inr hv.ne)
    rwa [ENNReal.ofReal_zero, zero_mul] at h4
  have h3 := h2.add h1
  rw [add_zero] at h3
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h3 (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [self_mem_nhdsWithin] with η hη
  rw [← setLIntegral_const, ← lintegral_add_left measurable_const]
  refine setLIntegral_mono' hK.measurableSet fun E hE => ?_
  have e : (mb σ (siteBasis 0) η E).toReal - Real.pi * rhoW σ u v E =
      ((mb σ (siteBasis 0) η E).toReal - Pg η (rhoW σ u v) E) + (Pg η (rhoW σ u v) E - Real.pi * rhoW σ u v E) := by ring
  rw [e]
  exact (enorm_add_le _ _).trans (add_le_add_left (mb_split hac hd hη (hfar E hE)) _)

end

end Anderson3D.Diffu
