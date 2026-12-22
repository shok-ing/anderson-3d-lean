import Anderson3D.DiffuProfAlign

/-!
# Diffusion, analytic part: the Abel profile on one piece of energies

`piece_pt`, `piece` : the estimate on a set of energies where the shift and the profile are nearly constant. The set
is translated by the real part of the shift.
-/

namespace Anderson3D.Diffu

open MeasureTheory Set Filter Topology Anderson3D Anderson3D.Operator Anderson3D.VectorSpectral ProbabilityTheory
open scoped InnerProductSpace ENNReal ComplexConjugate NNReal

noncomputable section

variable {σ u v : ℝ}

lemma quad_smul (M : Matrix (Fin 3) (Fin 3) ℝ) (c : ℝ) (ξ : Fin 3 → ℝ) : quad M (c • ξ) = c ^ 2 * quad M ξ := by
  simp only [quad_eq, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- The limit profile. -/
def qp (z : ℝ → ℂ) (Sg : ℝ → Matrix (Fin 3) (Fin 3) ℝ) (ξ : Fin 3 → ℝ) (E : ℝ) : ℝ := (1 + (z E).im * quad (Sg E) ξ)⁻¹

/-- Mean deviation from the profile at `E + iη`. -/
def exc (σ : ℝ) (φ : Hilb3D) (z : ℝ → ℂ) (Sg : ℝ → Matrix (Fin 3) (Fin 3) ℝ) (ξ : Fin 3 → ℝ) (η E : ℝ) : ℝ≥0∞ :=
  ∫⁻ ω, ‖ap σ φ (√η • ξ) η ω E - ((qp z Sg ξ E * msc σ φ η ω E : ℝ) : ℂ)‖ₑ ∂bernoulliMeasure3D

/-- The energy dependent data of the profile. -/
structure ShiftOK (u v : ℝ) (z : ℝ → ℂ) (Sg : ℝ → Matrix (Fin 3) (Fin 3) ℝ) (Cz : ℝ) : Prop where
  meas : Measurable z
  bdd : ∀ E, ‖z E‖ ≤ Cz
  im_nn : ∀ E, 0 ≤ (z E).im
  im_pos : ∀ᵐ E ∂(volume.restrict (Ioo u v)), 0 < (z E).im
  Sg_meas : ∀ i j, Measurable fun E => Sg E i j
  Sg_nn : ∀ E k, 0 ≤ quad (Sg E) k

variable {z : ℝ → ℂ} {Sg : ℝ → Matrix (Fin 3) (Fin 3) ℝ} {Cz : ℝ}

lemma ShiftOK.den (h : ShiftOK u v z Sg Cz) (ξ : Fin 3 → ℝ) (E : ℝ) : 1 ≤ 1 + (z E).im * quad (Sg E) ξ := by
  have := mul_nonneg (h.im_nn E) (h.Sg_nn E ξ); linarith

lemma ShiftOK.qp_mem (h : ShiftOK u v z Sg Cz) (ξ : Fin 3 → ℝ) (E : ℝ) : 0 ≤ qp z Sg ξ E ∧ qp z Sg ξ E ≤ 1 :=
  ⟨inv_nonneg.2 (zero_le_one.trans (h.den ξ E)), inv_le_one_of_one_le₀ (h.den ξ E)⟩

lemma ShiftOK.qp_meas (h : ShiftOK u v z Sg Cz) (ξ : Fin 3 → ℝ) : Measurable (qp z Sg ξ) :=
  (measurable_const.add ((Complex.measurable_im.comp h.meas).mul (measurable_quad h.Sg_meas ξ))).inv

lemma exc_le (h : ShiftOK u v z Sg Cz) (φ : Hilb3D) (ξ : Fin 3 → ℝ) {η : ℝ} (hη : 0 < η) (E : ℝ) :
    exc σ φ z Sg ξ η E ≤ 2 * mb σ φ η E := by
  rw [mb, ← lintegral_const_mul' _ _ ENNReal.ofNat_ne_top]
  refine lintegral_mono fun ω => ?_
  have e : ∀ x : ℝ, (2 : ℝ≥0∞) * ENNReal.ofReal x = ENNReal.ofReal (2 * x) := fun x => by rw [ENNReal.ofReal_mul zero_le_two]; simp
  rw [← ofReal_norm, e]
  refine ENNReal.ofReal_le_ofReal ((norm_sub_le _ _).trans ?_)
  have h1 := norm_ap_le (σ := σ) φ (√η • ξ) hη ω E
  have h2 := ms_nonneg (σ := σ) φ hη ω E
  obtain ⟨h3, h4⟩ := h.qp_mem ξ E
  rw [Complex.norm_real, Real.norm_of_nonneg (mul_nonneg h3 h2)]
  change _ ≤ 2 * msc σ φ η ω E
  nlinarith

/-- Constant of the estimate on a piece. -/
def Cp (γ : ℝ) : ℝ := 20 * (2 / γ + 1) + 6 / γ + 1

lemma Cp_nonneg {γ : ℝ} (hγ : 0 < γ) : 0 ≤ Cp γ := by unfold Cp; positivity

lemma piece_pt (h : ShiftOK u v z Sg Cz) (φ : Hilb3D) (ξ : Fin 3 → ℝ) {γ ε : ℝ} (hγ : 0 < γ) (hε0 : 0 ≤ ε) (hε : (2 / γ + 1) * ε ≤ 1 / 2)
    {z0 : ℂ} (hz0 : γ ≤ z0.im) {η t : ℝ} (hη : 0 < η) (ht : 0 < t) (htη : |t * z0.im - η| ≤ ε * η) (ω : Config3D) {E' : ℝ}
    (hE' : γ ≤ (z E').im) (h1 : ‖z E' - z0‖ ≤ ε) (h2 : |qp z Sg ξ E' - qp z Sg ξ (E' + t * z0.re)| ≤ ε) :
    ‖ap σ φ (√η • ξ) η ω (E' + t * z0.re) - ((qp z Sg ξ (E' + t * z0.re) * msc σ φ η ω (E' + t * z0.re) : ℝ) : ℂ)‖ ≤
      ‖dev σ φ t z Sg (√z0.im • ξ) (√(η / t) • ξ) ω E'‖ + Cp γ * ε * msc σ φ η ω (E' + t * z0.re) := by
  set E := E' + t * z0.re with hE
  have hε1 : ε ≤ 1 / 2 := by
    have : 0 ≤ 2 / γ * ε := by positivity
    linarith
  have ht2 : t ≤ 2 / γ * η := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hγ]
    have a1 := mul_le_mul_of_nonneg_left hz0 ht.le
    have a2 := (abs_le.1 htη).2
    nlinarith
  have hpar : ‖(((E' + t * (z E').re : ℝ) : ℂ) + ((t * (z E').im : ℝ) : ℂ) * Complex.I) - ((E : ℝ) + η * Complex.I)‖ ≤ (2 / γ + 1) * ε * η := by
    have e : (((E' + t * (z E').re : ℝ) : ℂ) + ((t * (z E').im : ℝ) : ℂ) * Complex.I) - ((E : ℝ) + η * Complex.I) =
        (t : ℂ) * (z E' - z0) + ((t * z0.im - η : ℝ) : ℂ) * Complex.I := by
      rw [hE]
      apply Complex.ext <;> simp <;> ring
    rw [e]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg ht.le, Real.norm_eq_abs]
    have a1 : t * ‖z E' - z0‖ ≤ 2 / γ * η * ε := mul_le_mul ht2 h1 (norm_nonneg _) (by positivity)
    linarith
  obtain ⟨ha, b1, b2⟩ := param_change (σ := σ) φ (√η • ξ) ω hη (by positivity) hε hpar
  have hm := ms_nonneg (σ := σ) φ hη ω E
  have hsm : √t • (√(η / t) • ξ) = √η • ξ := by
    rw [smul_smul, ← Real.sqrt_mul ht.le, mul_div_cancel₀ _ ht.ne']
  set s := quad (Sg E') ξ with hs
  have hs0 : 0 ≤ s := h.Sg_nn E' ξ
  have hz00 : 0 < z0.im := hγ.trans_le hz0
  have hk : quad (Sg E') (√z0.im • ξ) = z0.im * s := by rw [quad_smul, Real.sq_sqrt hz00.le]
  set a := t * (z E').im with haa
  set mA := msc σ φ a ω (E' + t * (z E').re) with hmA
  have hmA0 : 0 ≤ mA := ms_nonneg φ ha ω _
  have hmA6 : mA ≤ 6 * msc σ φ η ω E := by
    have := (abs_le.1 b2).2
    nlinarith
  have hq : |(1 + z0.im * s)⁻¹ - qp z Sg ξ E'| ≤ ε / γ := by
    have d1 : 0 < 1 + z0.im * s := by positivity
    have d2 : 0 < 1 + (z E').im * s := by have := hγ.trans_le hE'; positivity
    have e : (1 + z0.im * s)⁻¹ - qp z Sg ξ E' = ((z E').im - z0.im) * (s / ((1 + z0.im * s) * (1 + (z E').im * s))) := by
      rw [qp, ← hs, inv_sub_inv d1.ne' d2.ne', ← mul_div_assoc]; congr 1; ring
    have i1 : |(z E').im - z0.im| ≤ ε := by
      have := Complex.abs_im_le_norm (z E' - z0)
      rw [Complex.sub_im] at this
      exact this.trans h1
    have i2 : s / ((1 + z0.im * s) * (1 + (z E').im * s)) ≤ 1 / γ := by
      rw [div_le_div_iff₀ (mul_pos d1 d2) hγ, one_mul]
      have i3 : s * γ ≤ 1 + z0.im * s := by nlinarith
      have i4 : 1 ≤ 1 + (z E').im * s := by have := mul_nonneg (hγ.le.trans hE') hs0; linarith
      exact i3.trans (le_mul_of_one_le_right d1.le i4)
    rw [e, abs_mul, abs_of_nonneg (a := s / _) (by positivity), div_eq_mul_one_div ε γ]
    exact mul_le_mul i1 i2 (by positivity) hε0
  have hdec : ap σ φ (√η • ξ) η ω E - ((qp z Sg ξ E * msc σ φ η ω E : ℝ) : ℂ) =
      dev σ φ t z Sg (√z0.im • ξ) (√(η / t) • ξ) ω E' - (ap σ φ (√η • ξ) a ω (E' + t * (z E').re) - ap σ φ (√η • ξ) η ω E) +
        ((((1 + z0.im * s)⁻¹ - qp z Sg ξ E') * mA + qp z Sg ξ E' * (mA - msc σ φ η ω E) +
          (qp z Sg ξ E' - qp z Sg ξ E) * msc σ φ η ω E : ℝ) : ℂ) := by
    rw [dev, hsm, hk, ← haa, ← hmA]; push_cast; ring
  rw [hdec]
  refine (norm_add_le _ _).trans ?_
  have c1 : |((1 + z0.im * s)⁻¹ - qp z Sg ξ E') * mA + qp z Sg ξ E' * (mA - msc σ φ η ω E) +
      (qp z Sg ξ E' - qp z Sg ξ E) * msc σ φ η ω E| ≤ ε / γ * (6 * msc σ φ η ω E) + 10 * ((2 / γ + 1) * ε) * msc σ φ η ω E + ε * msc σ φ η ω E := by
    refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
    · rw [abs_mul, abs_of_nonneg hmA0]
      exact mul_le_mul hq hmA6 hmA0 (by positivity)
    · rw [abs_mul, abs_of_nonneg (h.qp_mem ξ E').1]
      exact (mul_le_of_le_one_left (abs_nonneg _) (h.qp_mem ξ E').2).trans b2
    · rw [abs_mul, abs_of_nonneg hm]
      exact mul_le_mul_of_nonneg_right h2 hm
  rw [Complex.norm_real, Real.norm_eq_abs]
  have c2 := norm_sub_le (dev σ φ t z Sg (√z0.im • ξ) (√(η / t) • ξ) ω E') (ap σ φ (√η • ξ) a ω (E' + t * (z E').re) - ap σ φ (√η • ξ) η ω E)
  have e : Cp γ * ε * msc σ φ η ω E = 10 * ((2 / γ + 1) * ε) * msc σ φ η ω E +
      (ε / γ * (6 * msc σ φ η ω E) + 10 * ((2 / γ + 1) * ε) * msc σ φ η ω E + ε * msc σ φ η ω E) := by rw [Cp]; ring
  rw [e]
  linarith

/-- **One piece.** -/
theorem piece (hac : ACw σ u v) (h : ShiftOK u v z Sg Cz) (φ : Hilb3D) {T : ℕ → ℝ} (hT : ∀ n, 0 < T n)
    (hr : ∀ ε > 0, ∀ᶠ s in 𝓝[>] (0 : ℝ), ∃ n, |T n / s - 1| ≤ ε) (hp : ClockProf σ u v φ T z Sg) (ξ : Fin 3 → ℝ)
    {K : Set ℝ} (hK : IsCompact K) (hKW : K ⊆ Ioo u v) {f : ℝ → ℝ} (hf : Measurable f) {M : ℝ} (hM0 : 0 ≤ M) (hM : ∀ x, |f x| ≤ M)
    (hfK : ∀ x, x ∉ K → f x = 0) {γ ε : ℝ} (hγ : 0 < γ) (hε0 : 0 < ε) (hε : (2 / γ + 1) * ε ≤ 1 / 2)
    {S : Set ℝ} (hS : MeasurableSet S) (hSW : S ⊆ Ioo u v ∩ {E | γ ≤ (z E).im})
    (hosc : ∀ E ∈ S, ∀ E' ∈ S, ‖z E - z E'‖ ≤ ε ∧ |qp z Sg ξ E - qp z Sg ξ E'| ≤ ε) {ε' : ℝ≥0∞} (hε' : 0 < ε') :
    ∀ᶠ η in 𝓝[>] (0 : ℝ), ∫⁻ E in S, ‖f E‖ₑ * exc σ φ z Sg ξ η E ≤
      ENNReal.ofReal (M * (Cp γ * ε)) * (∫⁻ E in S, mb σ φ η E) + ε' := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨E0, hE0⟩
  · refine Eventually.of_forall fun η => ?_
    rw [Measure.restrict_empty, lintegral_zero_measure]; exact zero_le
  have hb0 : γ ≤ (z E0).im := (hSW hE0).2
  have hb00 : 0 < (z E0).im := hγ.trans_le hb0
  have hCz : 0 ≤ Cz := (norm_nonneg _).trans (h.bdd 0)
  have hε2 : 0 < ε' / 2 := ENNReal.div_pos hε'.ne' ENNReal.ofNat_ne_top
  have hMe : ∀ x, ‖f x‖ₑ ≤ ENNReal.ofReal M := fun x => by
    rw [Real.enorm_eq_ofReal_abs]; exact ENNReal.ofReal_le_ofReal (hM x)
  have hM1 : ENNReal.ofReal M + 1 ≠ ⊤ := ENNReal.add_ne_top.2 ⟨ENNReal.ofReal_ne_top, ENNReal.one_ne_top⟩
  -- the clocks
  have hG := (ENNReal.tendsto_nhds_zero.1 (hp (√(z E0).im • ξ) γ hγ)) (ε' / 2 / (ENNReal.ofReal M + 1)) (ENNReal.div_pos hε2.ne' hM1)
  have hmesh := mesh hT hr hb00 ξ hG hε0
  -- the discarded part of the translation
  obtain ⟨δ, hδ, hui⟩ := ui hac φ hK hKW (2 * M).toNNReal hε2
  have hSf : volume S ≠ ⊤ := ((measure_mono (hSW.trans inter_subset_left)).trans_lt measure_Ioo_lt_top).ne
  have h2M : ENNReal.ofReal (2 * M) + 1 ≠ ⊤ := ENNReal.add_ne_top.2 ⟨ENNReal.ofReal_ne_top, ENNReal.one_ne_top⟩
  obtain ⟨r, hr0, hr1⟩ := Metric.eventually_nhds_iff.1 ((ENNReal.tendsto_nhds_zero.1 (shift_small hS hSf))
    (δ / (ENNReal.ofReal (2 * M) + 1)) (ENNReal.div_pos hδ.ne' h2M))
  filter_upwards [hmesh, self_mem_nhdsWithin, Ioc_mem_nhdsGT one_pos,
    Ioo_mem_nhdsGT (show (0 : ℝ) < r / (2 / γ * Cz + 1) by positivity)] with η hη1 hη hηo hηr
  have hη0 : 0 < η := hη
  obtain ⟨n, hn, hI⟩ := hη1
  set t := T n with ht
  have ht0 : 0 < t := hT n
  set τ := t * (z E0).re with hτ
  have hε1 : ε ≤ 1 / 2 := by
    have : 0 ≤ 2 / γ * ε := by positivity
    linarith
  have ht2 : t ≤ 2 / γ * η := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hγ]
    have a1 := mul_le_mul_of_nonneg_left hb0 ht0.le
    have a2 := (abs_le.1 hn).2
    nlinarith
  have hτr : |τ| < r := by
    rw [hτ, abs_mul, abs_of_pos ht0]
    have a1 : |(z E0).re| ≤ Cz := (Complex.abs_re_le_norm _).trans (h.bdd E0)
    have a2 : t * |(z E0).re| ≤ 2 / γ * η * Cz := mul_le_mul ht2 a1 (abs_nonneg _) (by positivity)
    have a3 := (lt_div_iff₀ (by positivity)).1 hηr.2
    nlinarith
  have hvol := hr1 (y := τ) (by rwa [Real.dist_eq, sub_zero])
  set B : Set ℝ := {E | E - τ ∈ S} with hB
  have hBm : MeasurableSet B := (measurable_id.sub_const τ) hS
  rw [← lintegral_inter_add_sdiff _ S hBm]
  -- part with both energies in the piece
  have hmbm := meas_mb (σ := σ) φ hη0
  have p1 : ∫⁻ E in S ∩ B, ‖f E‖ₑ * exc σ φ z Sg ξ η E ≤
      ENNReal.ofReal (M * (Cp γ * ε)) * (∫⁻ E in S, mb σ φ η E) + ε' / 2 := by
    rw [← lintegral_indicator (hS.inter hBm), ← lintegral_add_right_eq_self _ τ]
    have hpt : ∀ E', (S ∩ B).indicator (fun E => ‖f E‖ₑ * exc σ φ z Sg ξ η E) (E' + τ) ≤
        ENNReal.ofReal M * S.indicator (fun E' => ∫⁻ ω, ‖dev σ φ t z Sg (√(z E0).im • ξ) (√(η / t) • ξ) ω E'‖ₑ ∂bernoulliMeasure3D) E' +
          ENNReal.ofReal (M * (Cp γ * ε)) * S.indicator (mb σ φ η) (E' + τ) := fun E' => by
      by_cases hE : E' + τ ∈ S ∩ B
      · have hE1 : E' ∈ S := by have : E' + τ - τ ∈ S := hE.2; rwa [add_sub_cancel_right] at this
        rw [indicator_of_mem hE, indicator_of_mem hE1, indicator_of_mem hE.1, ENNReal.ofReal_mul hM0, mul_assoc, ← mul_add]
        refine mul_le_mul' (hMe _) ?_
        rw [mb, exc, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← lintegral_add_right]
        · refine lintegral_mono fun ω => ?_
          have hc := piece_pt (σ := σ) h φ ξ hγ hε0.le hε hb0 hη0 ht0 hn ω (hSW hE1).2 (hosc E' hE1 E0 hE0).1 (hosc E' hE1 _ hE.1).2
          change ‖_‖ₑ ≤ ‖_‖ₑ + _ * ENNReal.ofReal (msc σ φ η ω (E' + τ))
          rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (mul_nonneg (Cp_nonneg hγ) hε0.le), ← ENNReal.ofReal_add (norm_nonneg _)
            (mul_nonneg (mul_nonneg (Cp_nonneg hγ) hε0.le) (ms_nonneg φ hη0 ω _))]
          exact ENNReal.ofReal_le_ofReal hc
        · have h9 := Measurable.comp (cont_ms (σ := σ) φ hη0).measurable (measurable_id.prodMk (measurable_const (a := E' + τ)))
          simp only [Function.comp_def] at h9
          exact h9.ennreal_ofReal.const_mul _
      · rw [indicator_of_notMem hE]; exact zero_le
    refine (lintegral_mono hpt).trans ?_
    have hm3 : Measurable fun E' => ENNReal.ofReal (M * (Cp γ * ε)) * S.indicator (mb σ φ η) (E' + τ) :=
      ((hmbm.indicator hS).comp (measurable_add_const τ)).const_mul _
    rw [lintegral_add_right _ hm3, add_comm]
    refine add_le_add ?_ ?_
    · rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_right_eq_self (S.indicator (mb σ φ η)) τ, lintegral_indicator hS]
    · rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_indicator hS]
      refine (mul_le_mul' (le_self_add (b := 1)) ((lintegral_mono_set hSW).trans hI)).trans ENNReal.mul_div_le
  -- discarded part
  have p2 : ∫⁻ E in S \ B, ‖f E‖ₑ * exc σ φ z Sg ξ η E ≤ ε' / 2 := by
    have hDm := hS.diff hBm
    have hu := (hui ((S \ B).indicator fun E => ‖f E‖ₑ * 2) ((hf.enorm.mul_const _).indicator hDm) (fun x => ?_) (fun x hx => ?_) ?_).1 η hη0 hηo.2
    · refine le_trans ?_ hu
      rw [← lintegral_indicator hDm]
      refine lintegral_mono fun E => ?_
      by_cases hE : E ∈ S \ B
      · rw [indicator_of_mem hE, indicator_of_mem hE, mul_assoc]
        exact mul_le_mul_right (exc_le h φ ξ hη0 E) _
      · rw [indicator_of_notMem hE]; exact zero_le
    · have e : ((2 * M).toNNReal : ℝ≥0∞) = ENNReal.ofReal M * 2 := by
        change ENNReal.ofReal (2 * M) = _
        rw [mul_comm, ENNReal.ofReal_mul hM0]; simp
      rw [e]
      refine (indicator_le_self' (fun _ _ => zero_le) x).trans (mul_le_mul_left (hMe x) _)
    · by_cases hE : x ∈ S \ B
      · rw [indicator_of_mem hE, hfK x hx, enorm_zero, zero_mul]
      · rw [indicator_of_notMem hE]
    · rw [lintegral_indicator hDm]
      have : ∀ E ∈ S \ B, ‖f E‖ₑ * 2 ≤ ENNReal.ofReal (2 * M) + 1 := fun E _ => by
        refine le_trans ?_ le_self_add
        rw [mul_comm 2 M, ENNReal.ofReal_mul hM0]; simpa using mul_le_mul_left (hMe E) 2
      refine (setLIntegral_mono measurable_const this).trans ?_
      rw [setLIntegral_const]
      exact (mul_le_mul_right hvol _).trans ENNReal.mul_div_le
  calc _ ≤ (ENNReal.ofReal (M * (Cp γ * ε)) * (∫⁻ E in S, mb σ φ η E) + ε' / 2) + ε' / 2 := add_le_add p1 p2
    _ = _ := by rw [add_assoc, ENNReal.add_halves]

end

end Anderson3D.Diffu
