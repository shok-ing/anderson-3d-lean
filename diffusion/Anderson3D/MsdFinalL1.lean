import Anderson3D.MsdFinalCond
import Anderson3D.MsdFinalPois

/-!
# Conductivity in `L¹` of the energy

* `profile_L1`: for a run with the torus profile, the profile of the resolvent column at `E + iη` converges in `L¹(P × |f| dE)`, for
  every bounded test weight `f` with compact support in the window. The absolute value is inside both integrals.
* `conductivity_L1_of_profile`: `kubo(E, η) → |ℓ|² ρ(E) D(E)` in `L¹(K, dE)` for every compact `K` in the window, as `η → 0`.

`conductivity_L1` (in `MsdFinalKubo`) is the statement for the regularized conductivity `π⁻¹ E ⟪e₀, v A v A e₀⟫`,
convergence in the norm of `L¹(dE)`, on a compact set `K` inside the open window on which the run is given. It is **conditional**:

* the hypotheses are a run with `RunData.Good` and `LatticeFourth`, the fourth moment of the resolvent on the lattice. They are proved
  in other files (`LatticeFourth` follows from `Msd.ResolventFourth`, see `MsdLat`).

`ρ` is the Radon-Nikodym density `rhoW` of the averaged spectral measure on the window, determined almost everywhere. There is no
statement for a prescribed energy and no uniform convergence. The limit for a single sample and a two-sided bound
for `ρ D` are not stated.
-/

namespace Anderson3D.Diffu

open MeasureTheory Set Filter Topology Anderson3D Anderson3D.Corollary Anderson3D.Operator Anderson3D.VectorSpectral
open scoped InnerProductSpace ENNReal

noncomputable section

attribute [local irreducible] vectorMeasure

variable {σ u v : ℝ} {z : ℝ → ℂ} {Sg : ℝ → Matrix (Fin 3) (Fin 3) ℝ} {Cz : ℝ}

/-- **The profile in `L¹` of sample and energy, from profiles along clocks.** -/
theorem profile_L1_of_clock (hac : ACw σ u v) (h : ShiftOK u v z Sg Cz) (φ : Hilb3D) {T : ℕ → ℝ} (hT : ∀ n, 0 < T n)
    (hr : ∀ ε > 0, ∀ᶠ s in 𝓝[>] (0 : ℝ), ∃ n, |T n / s - 1| ≤ ε) (hp : ClockProf σ u v φ T z Sg) (ξ : Fin 3 → ℝ)
    {K : Set ℝ} (hK : IsCompact K) (hKW : K ⊆ Ioo u v) {f : ℝ → ℝ} (hf : Measurable f) {M : ℝ} (hM : ∀ x, |f x| ≤ M)
    (hfK : ∀ x, x ∉ K → f x = 0) :
    Tendsto (fun η : ℝ => ∫⁻ E, ‖f E‖ₑ * exc σ φ z Sg ξ η E) (𝓝[>] 0) (𝓝 0) := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  have h3 : 0 < ε / 2 := ENNReal.half_pos hε.ne'
  obtain ⟨δ, hδ, hui⟩ := ui hac φ hK hKW (2 * M).toNNReal h3
  have h2M : ENNReal.ofReal (2 * M) + 1 ≠ ⊤ := ENNReal.add_ne_top.2 ⟨ENNReal.ofReal_ne_top, ENNReal.one_ne_top⟩
  obtain ⟨γ, hγ, hγv⟩ := small_im h hK hKW (ENNReal.div_pos hδ.ne' h2M)
  have hMe : ∀ x, ‖f x‖ₑ * 2 ≤ ENNReal.ofReal (2 * M) := fun x => by
    have a1 : ‖f x‖ₑ ≤ ENNReal.ofReal M := by rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (hM x)
    rw [mul_comm 2 M, ENNReal.ofReal_mul hM0]; simpa using mul_le_mul_left a1 2
  filter_upwards [align hac h φ hT hr hp ξ hK hKW hf hM0 hM hfK hγ h3, self_mem_nhdsWithin, Ioc_mem_nhdsGT one_pos] with η h1 hη hη1
  have hη0 : 0 < η := hη
  have hSm : MeasurableSet (Ioo u v ∩ {E | γ ≤ (z E).im}) :=
    measurableSet_Ioo.inter (measurableSet_le measurable_const (Complex.measurable_im.comp h.meas))
  rw [← lintegral_add_compl _ hSm, ← ENNReal.add_halves ε]
  refine add_le_add h1 ?_
  set D := K ∩ {E | (z E).im < γ} with hD
  have hDm : MeasurableSet D := hK.measurableSet.inter (measurableSet_lt (Complex.measurable_im.comp h.meas) measurable_const)
  have hu := (hui (D.indicator fun E => ‖f E‖ₑ * 2) ((hf.enorm.mul_const _).indicator hDm)
    (fun x => (indicator_le_self' (fun _ _ => zero_le) x).trans (hMe x))
    (fun x hx => indicator_of_notMem (fun hc => hx hc.1) _) (by
      rw [lintegral_indicator hDm]
      refine (setLIntegral_mono measurable_const fun E _ => (hMe E).trans (le_self_add (b := 1))).trans ?_
      rw [setLIntegral_const]
      exact (mul_le_mul_right hγv _).trans ENNReal.mul_div_le)).1 η hη0 hη1.2
  refine le_trans ?_ hu
  rw [← lintegral_indicator hSm.compl]
  refine lintegral_mono fun E => ?_
  by_cases hE : E ∈ K
  · by_cases hE2 : (z E).im < γ
    · rw [indicator_of_mem (show E ∈ D from ⟨hE, hE2⟩), mul_assoc]
      exact (indicator_le_self' (fun _ _ => zero_le) E).trans (mul_le_mul_right (exc_le h φ ξ hη0 E) _)
    · have hmem : E ∈ Ioo u v ∩ {E | γ ≤ (z E).im} := ⟨hKW hE, not_lt.1 hE2⟩
      rw [indicator_of_notMem (notMem_compl_iff.2 hmem)]; exact zero_le
  · refine (indicator_le_self' (fun _ _ => zero_le) E).trans ?_
    dsimp only
    rw [hfK E hE, enorm_zero, zero_mul]; exact zero_le

/-- **The profile in `L¹` of sample and energy, from the torus profile of a run.** `exc` is the mean over the samples of
`|η ⟪R w, U R w⟫ - q η ‖R w‖²|` with the plane wave `U` of frequency `√η ξ` and `q = (1 + Im z · Sg(ξ))⁻¹`. -/
theorem profile_L1 {R : RunData σ u v} (hB : R.Basic) (h : R.TorusProfile z Sg Cz) (hac : ACw σ u v) (w : Site3D →₀ ℂ) (ξ : Fin 3 → ℝ)
    {K : Set ℝ} (hK : IsCompact K) (hKW : K ⊆ Ioo u v) {f : ℝ → ℝ} (hf : Measurable f) {M : ℝ} (hM : ∀ x, |f x| ≤ M)
    (hfK : ∀ x, x ∉ K → f x = 0) : Tendsto (fun η : ℝ => ∫⁻ E, ‖f E‖ₑ * exc σ (srcV w) z Sg ξ η E) (𝓝[>] 0) (𝓝 0) :=
  profile_L1_of_clock hac h.shift (srcV w) (RunData.T_pos hB) hB.reach (clock_of_torus hB h w) ξ hK hKW hf hM hfK

lemma srcV_e0 : srcV (Finsupp.single 0 1) = siteBasis 0 := by
  simp [srcV]

/-- Restriction of a continuous function of sample and energy to one energy. -/
lemma slice {Y : Type*} [TopologicalSpace Y] {F : Config3D × ℝ → Y} (h : Continuous F) (E : ℝ) : Continuous fun ω => F (ω, E) := by
  fun_prop

/-- The mean of the normalized mass. -/
lemma int_msc {η : ℝ} (hη : 0 < η) (E : ℝ) : Integrable (fun ω => msc σ (siteBasis 0) η ω E) bernoulliMeasure3D ∧
    ∫ ω, msc σ (siteBasis 0) η ω E ∂bernoulliMeasure3D = (mb σ (siteBasis 0) η E).toReal := by
  have hc : Continuous fun ω => msc σ (siteBasis 0) η ω E := slice (cont_ms (σ := σ) (siteBasis 0) hη) E
  refine ⟨integrable_cont hc, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun ω => ms_nonneg _ hη ω E) hc.aestronglyMeasurable]
  rfl

/-- **Conductivity in `L¹(dE)`**, from the profile, the averaged mass and the fourth moment. -/
theorem conductivity_L1_of_profile (hac : ACw σ u v) (h : ShiftOK u v z Sg Cz) {D : ℝ → ℝ} (hD0 : ∀ E, 0 ≤ D E) (hD : Measurable D)
    {B : ℝ} (hb : ∀ᵐ E ∂(dosW σ u v), D E ≤ B) (hq : ∀ᵐ E ∂(dosW σ u v), ∀ ξ, quad ((2 * (z E).im) • Sg E) ξ = D E * nsq ξ)
    (h4 : LatticeFourth σ u v) (ℓ : Fin 3 → ℝ) {K : Set ℝ} (hK : IsCompact K) (hKW : K ⊆ Ioo u v)
    (hp : ∀ ξ, Tendsto (fun η : ℝ => ∫⁻ E in K, exc σ (siteBasis 0) z Sg ξ η E) (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun η : ℝ => ∫⁻ E in K, ‖kubo σ ℓ E η - (((∑ i, ℓ i ^ 2) * (rhoW σ u v E * D E) : ℝ) : ℂ)‖ₑ) (𝓝[>] 0) (𝓝 0) := by
  have := dosW_fin (σ := σ) (u := u) (v := v)
  obtain ⟨C, s₀, hs₀, hC⟩ := h4
  obtain ⟨L, hL⟩ : ∃ L, L = nsq ℓ := ⟨_, rfl⟩
  have hL0 : 0 ≤ L := hL ▸ nsq_nonneg ℓ
  change Tendsto (fun η : ℝ => ∫⁻ E in K, ‖kubo σ ℓ E η - ((nsq ℓ * (rhoW σ u v E * D E) : ℝ) : ℂ)‖ₑ) _ _
  rw [← hL]
  have hB0 : 0 ≤ |B| := abs_nonneg _
  have hpi := Real.pi_pos
  obtain ⟨r, hr⟩ : ∃ r : ℝ → ℝ, r = rhoW σ u v := ⟨_, rfl⟩
  have hrm : Measurable r := hr ▸ meas_rhoW
  have hr0 : ∀ E, 0 ≤ r E := fun E => hr ▸ rhoW_nonneg E
  rw [← hr]
  -- coefficient of the finite difference
  obtain ⟨g, hg⟩ : ∃ g : ℝ → ℝ → ℝ, ∀ h E, g h E = 2 * (h ^ 2)⁻¹ * (1 - qp z Sg (h • ℓ) E) := ⟨_, fun _ _ => rfl⟩
  have hgm : ∀ h, Measurable (g h) := fun h' => by
    rw [show g h' = _ from funext (hg h')]; exact (measurable_const.sub (h.qp_meas _)).const_mul _
  have hg0 : ∀ t, 0 < t → ∀ E, 0 ≤ g t E ∧ g t E ≤ 2 * (t ^ 2)⁻¹ := fun t ht E => by
    obtain ⟨a1, a2⟩ := h.qp_mem (t • ℓ) E
    rw [hg]
    have : 0 < 2 * (t ^ 2)⁻¹ := by positivity
    exact ⟨mul_nonneg this.le (by linarith), mul_le_of_le_one_right this.le (by linarith)⟩
  -- the pointwise estimate
  have key : ∀ t : ℝ, 0 < t → ∀ η : ℝ, 0 < η → ∀ E, ‖kubo σ ℓ E η - ((L * (r E * D E) : ℝ) : ℂ)‖ₑ ≤
      ENNReal.ofReal (t ^ 2 * (L ^ 2 + 1)) * (∫⁻ ω, res4 σ η ω E ∂bernoulliMeasure3D) + (ENNReal.ofReal (2 * (t ^ 2)⁻¹) * exc σ (siteBasis 0) z Sg (t • ℓ) η E +
        (ENNReal.ofReal (2 * (t ^ 2)⁻¹) * ‖(mb σ (siteBasis 0) η E).toReal - Real.pi * r E‖ₑ + ‖r E * (g t E - L * D E)‖ₑ)) := fun t ht η hη E => by
    have c1 : Continuous fun ω => curS σ ℓ η ω E := slice (cont_curS (σ := σ) ℓ hη) E
    have c2 : ∀ p, Continuous fun ω => ap σ (siteBasis 0) p η ω E := fun p => slice (cont_ap (σ := σ) (siteBasis 0) p hη) E
    have c3 : Continuous fun ω => fdiff σ ℓ t η ω E :=
      continuous_const.mul ((Complex.continuous_re.comp (c2 _)).sub (Complex.continuous_re.comp (c2 _)))
    obtain ⟨m1, m2⟩ := int_msc (σ := σ) hη E
    have e0 : ∀ ω, (ap σ (siteBasis 0) (√η • (0 : Fin 3 → ℝ)) η ω E).re = msc σ (siteBasis 0) η ω E := fun ω => by
      rw [smul_zero, ap, resPhase_zero, Complex.re_ofReal_mul, Complex.ofReal_re]; rfl
    have e1 : kubo σ ℓ E η - ((L * (r E * D E) : ℝ) : ℂ) = ((Real.pi⁻¹ * ((∫ ω, (curS σ ℓ η ω E - fdiff σ ℓ t η ω E) ∂bernoulliMeasure3D) +
        ((∫ ω, (fdiff σ ℓ t η ω E - g t E * msc σ (siteBasis 0) η ω E) ∂bernoulliMeasure3D) +
          (g t E * ((mb σ (siteBasis 0) η E).toReal - Real.pi * r E) + Real.pi * (r E * (g t E - L * D E))))) : ℝ) : ℂ) := by
      rw [kubo_eq ℓ E hη, integral_sub (integrable_cont c1) (integrable_cont c3), integral_sub (integrable_cont c3) (m1.const_mul _),
        integral_const_mul, m2, ← Complex.ofReal_sub]
      congr 1
      field_simp; ring
    have b1 : ‖∫ ω, (curS σ ℓ η ω E - fdiff σ ℓ t η ω E) ∂bernoulliMeasure3D‖ₑ ≤
        ENNReal.ofReal (t ^ 2 * (L ^ 2 + 1)) * ∫⁻ ω, res4 σ η ω E ∂bernoulliMeasure3D := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hL]
      exact (enorm_integral_le_lintegral_enorm _).trans (lintegral_mono fun ω => cur_fdiff ℓ ht hη ω E)
    have b2 : ‖∫ ω, (fdiff σ ℓ t η ω E - g t E * msc σ (siteBasis 0) η ω E) ∂bernoulliMeasure3D‖ₑ ≤
        ENNReal.ofReal (2 * (t ^ 2)⁻¹) * exc σ (siteBasis 0) z Sg (t • ℓ) η E := by
      rw [exc, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine (enorm_integral_le_lintegral_enorm _).trans (lintegral_mono fun ω => ?_)
      have e2 : fdiff σ ℓ t η ω E - g t E * msc σ (siteBasis 0) η ω E = -(2 * (t ^ 2)⁻¹ *
          (ap σ (siteBasis 0) (√η • (t • ℓ)) η ω E - ((qp z Sg (t • ℓ) E * msc σ (siteBasis 0) η ω E : ℝ) : ℂ)).re) := by
        rw [fdiff, e0, hg, Complex.sub_re, Complex.ofReal_re]; ring
      rw [e2, enorm_neg, enorm_mul, Real.enorm_of_nonneg (by positivity)]
      refine mul_le_mul_right ?_ _
      rw [← ofReal_norm, ← ofReal_norm, Real.norm_eq_abs]
      exact ENNReal.ofReal_le_ofReal (Complex.abs_re_le_norm _)
    have b3 : ‖g t E * ((mb σ (siteBasis 0) η E).toReal - Real.pi * r E)‖ₑ ≤
        ENNReal.ofReal (2 * (t ^ 2)⁻¹) * ‖(mb σ (siteBasis 0) η E).toReal - Real.pi * r E‖ₑ := by
      rw [enorm_mul, Real.enorm_of_nonneg (hg0 t ht E).1]
      exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (hg0 t ht E).2) _
    have hp1 : Real.pi⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [Real.pi_gt_three])
    have red : ∀ a b : ℝ, ‖((Real.pi⁻¹ * (a + Real.pi * b) : ℝ) : ℂ)‖ₑ ≤ ‖a‖ₑ + ‖b‖ₑ := fun a b => by
      have e3 : Real.pi⁻¹ * (a + Real.pi * b) = Real.pi⁻¹ * a + b := by field_simp
      rw [← ofReal_norm, Complex.norm_real, ofReal_norm, e3]
      refine (enorm_add_le _ _).trans (add_le_add_left ?_ _)
      rw [enorm_mul, Real.enorm_of_nonneg (by positivity)]
      exact mul_le_of_le_one_left zero_le (ENNReal.ofReal_le_one.2 hp1)
    rw [e1]
    have e4 : ∀ a b c d : ℝ, a + (b + (c + Real.pi * d)) = (a + (b + c)) + Real.pi * d := fun a b c d => by ring
    rw [e4]
    refine (red _ _).trans ?_
    refine (add_le_add_left ((enorm_add_le _ _).trans (add_le_add b1 ((enorm_add_le _ _).trans (add_le_add b2 b3)))) _).trans (le_of_eq ?_)
    simp only [add_assoc]
  -- the last term
  have last : ∀ t : ℝ, 0 < t → ∫⁻ E in K, ‖r E * (g t E - L * D E)‖ₑ ≤ ENNReal.ofReal (|B| ^ 2 * L ^ 2 * t ^ 2) := fun t ht => by
    have hgd : Measurable fun E => ‖g t E - L * D E‖ₑ := ((hgm t).sub (hD.const_mul _)).enorm
    have f1 : ∀ᵐ E ∂(dosW σ u v), ‖g t E - L * D E‖ₑ ≤ ENNReal.ofReal (|B| ^ 2 * L ^ 2 * t ^ 2) := by
      filter_upwards [hb, hq] with E k1 k2
      have k0 := hD0 E
      have k3 : D E ≤ |B| := k1.trans (le_abs_self _)
      have k4 : (z E).im * quad (Sg E) (t • ℓ) = D E * (t ^ 2 * L) / 2 := by
        have := k2 (t • ℓ)
        rw [quad_smulM, nsq_smul, ← hL] at this; linarith
      have k5 : 0 < 1 + D E * (t ^ 2 * L) / 2 := by positivity
      have k6 : g t E - L * D E = -(D E ^ 2 * L ^ 2 * t ^ 2 / 2 / (1 + D E * (t ^ 2 * L) / 2)) := by
        rw [hg, qp, k4]; field_simp; ring
      rw [k6, enorm_neg, Real.enorm_of_nonneg (by positivity)]
      refine ENNReal.ofReal_le_ofReal ((div_le_self (by positivity) (by have : 0 ≤ D E * (t ^ 2 * L) := by positivity
                                                                        linarith)).trans ?_)
      have k7 : D E ^ 2 * (L ^ 2 * t ^ 2) ≤ |B| ^ 2 * (L ^ 2 * t ^ 2) := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ k0 k3 2) (by positivity)
      have k8 : 0 ≤ D E ^ 2 * (L ^ 2 * t ^ 2) := by positivity
      nlinarith
    calc _ ≤ ∫⁻ E, ‖r E * (g t E - L * D E)‖ₑ := setLIntegral_le_lintegral _ _
      _ = ∫⁻ E, (dosW σ u v).rnDeriv volume E * ‖g t E - L * D E‖ₑ := by
          refine lintegral_congr_ae ?_
          filter_upwards [Measure.rnDeriv_lt_top (dosW σ u v) volume] with E hE
          rw [enorm_mul, Real.enorm_of_nonneg (hr0 E), hr, rhoW, ENNReal.ofReal_toReal hE.ne]
      _ = ∫⁻ E, ‖g t E - L * D E‖ₑ ∂(dosW σ u v) := by
          conv_rhs => rw [← Measure.withDensity_rnDeriv_eq _ _ (BdryRun.dosW_ac hac)]
          rw [lintegral_withDensity_eq_lintegral_mul _ (Measure.measurable_rnDeriv _ _) hgd]; rfl
      _ ≤ ∫⁻ _, ENNReal.ofReal (|B| ^ 2 * L ^ 2 * t ^ 2) ∂(dosW σ u v) := lintegral_mono_ae f1
      _ ≤ _ := by
          rw [lintegral_const]
          refine mul_le_of_le_one_right zero_le ?_
          rw [dosW, Measure.restrict_apply_univ]; exact prob_le_one
  -- conclusion
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  obtain ⟨A, hA⟩ : ∃ A, A = (L ^ 2 + 1) * |C| + |B| ^ 2 * L ^ 2 + 1 := ⟨_, rfl⟩
  have hA0 : 0 < A := by rw [hA]; positivity
  obtain ⟨t, ht, htε⟩ : ∃ t : ℝ, 0 < t ∧ ENNReal.ofReal (A * t ^ 2) ≤ ε / 2 := by
    obtain ⟨x, hx0, hx⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 (ENNReal.half_pos hε.ne')
    have hx0' : (0 : ℝ) < x := by exact_mod_cast hx0
    refine ⟨√(x / A), by positivity, ?_⟩
    rw [Real.sq_sqrt (by positivity), mul_div_cancel₀ _ hA0.ne', ENNReal.ofReal_coe_nnreal]; exact hx.le
  have hlim : Tendsto (fun η => ENNReal.ofReal (2 * (t ^ 2)⁻¹) * (∫⁻ E in K, exc σ (siteBasis 0) z Sg (t • ℓ) η E) +
      ENNReal.ofReal (2 * (t ^ 2)⁻¹) * ∫⁻ E in K, ‖(mb σ (siteBasis 0) η E).toReal - Real.pi * r E‖ₑ) (𝓝[>] 0) (𝓝 0) := by
    have a1 := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal (2 * (t ^ 2)⁻¹)) (hp (t • ℓ)) (Or.inr ENNReal.ofReal_ne_top)
    have a2 := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal (2 * (t ^ 2)⁻¹)) (mass_L1 hac hK hKW) (Or.inr ENNReal.ofReal_ne_top)
    rw [mul_zero] at a1 a2
    have a3 := a1.add a2
    rw [add_zero, ← hr] at a3; exact a3
  filter_upwards [(ENNReal.tendsto_nhds_zero.1 hlim) (ε / 2) (ENNReal.half_pos hε.ne'), self_mem_nhdsWithin, Ioc_mem_nhdsGT hs₀] with η q1 q2 q3
  have hη : 0 < η := q2
  have mE : Measurable fun E => ‖(mb σ (siteBasis 0) η E).toReal - Real.pi * r E‖ₑ :=
    ((meas_mb (siteBasis 0) hη).ennreal_toReal.sub (hrm.const_mul _)).enorm
  have mL : Measurable fun E => ‖r E * (g t E - L * D E)‖ₑ := (hrm.mul ((hgm t).sub (hD.const_mul _))).enorm
  have mX : Measurable fun E => exc σ (siteBasis 0) z Sg (t • ℓ) η E := by
    have hj : Measurable fun p : ℝ × Config3D => ‖ap σ (siteBasis 0) (√η • (t • ℓ)) η p.2 p.1 -
        ((qp z Sg (t • ℓ) p.1 * msc σ (siteBasis 0) η p.2 p.1 : ℝ) : ℂ)‖ₑ := by
      have sw : Continuous fun p : ℝ × Config3D => (p.2, p.1) := continuous_swap
      exact (((cont_ap (σ := σ) (siteBasis 0) _ hη).comp sw).measurable.sub (Complex.measurable_ofReal.comp
        (((h.qp_meas _).comp measurable_fst).mul ((cont_ms (σ := σ) (siteBasis 0) hη).comp sw).measurable))).enorm
    exact Measurable.lintegral_prod_right hj
  have m3 : Measurable fun E => ENNReal.ofReal (2 * (t ^ 2)⁻¹) * ‖(mb σ (siteBasis 0) η E).toReal - Real.pi * r E‖ₑ := mE.const_mul _
  have m2 : Measurable fun E => ENNReal.ofReal (2 * (t ^ 2)⁻¹) * exc σ (siteBasis 0) z Sg (t • ℓ) η E := mX.const_mul _
  calc _ ≤ ∫⁻ E in K, (ENNReal.ofReal (t ^ 2 * (L ^ 2 + 1)) * (∫⁻ ω, res4 σ η ω E ∂bernoulliMeasure3D) +
        (ENNReal.ofReal (2 * (t ^ 2)⁻¹) * exc σ (siteBasis 0) z Sg (t • ℓ) η E +
        (ENNReal.ofReal (2 * (t ^ 2)⁻¹) * ‖(mb σ (siteBasis 0) η E).toReal - Real.pi * r E‖ₑ + ‖r E * (g t E - L * D E)‖ₑ))) :=
        lintegral_mono (key t ht η hη)
    _ = ENNReal.ofReal (t ^ 2 * (L ^ 2 + 1)) * (∫⁻ E in K, ∫⁻ ω, res4 σ η ω E ∂bernoulliMeasure3D) +
        (ENNReal.ofReal (2 * (t ^ 2)⁻¹) * (∫⁻ E in K, exc σ (siteBasis 0) z Sg (t • ℓ) η E) +
        (ENNReal.ofReal (2 * (t ^ 2)⁻¹) * (∫⁻ E in K, ‖(mb σ (siteBasis 0) η E).toReal - Real.pi * r E‖ₑ) + ∫⁻ E in K, ‖r E * (g t E - L * D E)‖ₑ)) := by
        have m4 : Measurable fun E => ENNReal.ofReal (2 * (t ^ 2)⁻¹) * ‖(mb σ (siteBasis 0) η E).toReal - Real.pi * r E‖ₑ +
          ‖r E * (g t E - L * D E)‖ₑ := m3.add mL
        have m5 : Measurable fun E => ENNReal.ofReal (2 * (t ^ 2)⁻¹) * exc σ (siteBasis 0) z Sg (t • ℓ) η E +
          (ENNReal.ofReal (2 * (t ^ 2)⁻¹) * ‖(mb σ (siteBasis 0) η E).toReal - Real.pi * r E‖ₑ + ‖r E * (g t E - L * D E)‖ₑ) := m2.add m4
        rw [lintegral_add_right _ m5, lintegral_add_left m2, lintegral_add_left m3,
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ ≤ ENNReal.ofReal (t ^ 2 * (L ^ 2 + 1)) * ENNReal.ofReal |C| +
        (ENNReal.ofReal (2 * (t ^ 2)⁻¹) * (∫⁻ E in K, exc σ (siteBasis 0) z Sg (t • ℓ) η E) +
        (ENNReal.ofReal (2 * (t ^ 2)⁻¹) * (∫⁻ E in K, ‖(mb σ (siteBasis 0) η E).toReal - Real.pi * r E‖ₑ) + ENNReal.ofReal (|B| ^ 2 * L ^ 2 * t ^ 2))) := by
        refine add_le_add (mul_le_mul_right ?_ _) (add_le_add le_rfl (add_le_add le_rfl (last t ht)))
        exact (lintegral_mono_set hKW).trans ((hC η hη q3.2).trans (ENNReal.ofReal_le_ofReal (le_abs_self C)))
    _ = (ENNReal.ofReal (t ^ 2 * (L ^ 2 + 1)) * ENNReal.ofReal |C| + ENNReal.ofReal (|B| ^ 2 * L ^ 2 * t ^ 2)) +
        (ENNReal.ofReal (2 * (t ^ 2)⁻¹) * (∫⁻ E in K, exc σ (siteBasis 0) z Sg (t • ℓ) η E) +
        ENNReal.ofReal (2 * (t ^ 2)⁻¹) * (∫⁻ E in K, ‖(mb σ (siteBasis 0) η E).toReal - Real.pi * r E‖ₑ)) := by ring
    _ ≤ ε / 2 + ε / 2 := by
        refine add_le_add (le_trans ?_ htε) q1
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [hA]; nlinarith [sq_nonneg t]
    _ = ε := ENNReal.add_halves ε

end

end Anderson3D.Diffu
