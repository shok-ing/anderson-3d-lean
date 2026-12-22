import Anderson3D.DiffuProfPiece

/-!
# Diffusion, analytic part: Abel profiles at every small damping

* `align` : the profile at `E + iη` for all small `η`, on `{Im z ≥ γ}`; finitely many pieces, by induction.
* `abel_of_clock` : profiles along clocks with an energy dependent shift and absolute continuity on the window give
  `AbelAt` along the full filter `𝓝[>] 0`, with the matrix `2 Im z(E) Sg(E)`.
-/

namespace Anderson3D.Diffu

open MeasureTheory Set Filter Topology Anderson3D Anderson3D.Operator Anderson3D.VectorSpectral ProbabilityTheory
open scoped InnerProductSpace ENNReal ComplexConjugate NNReal

noncomputable section

variable {σ u v : ℝ} {z : ℝ → ℂ} {Sg : ℝ → Matrix (Fin 3) (Fin 3) ℝ} {Cz : ℝ}

/-- Finitely many disjoint pieces. -/
lemma pieces {F m : ℝ → ℝ → ℝ≥0∞} {c : ℝ≥0∞} {ι : Type*} [DecidableEq ι] (A : ι → Set ℝ) (hA : ∀ i, MeasurableSet (A i))
    (H : ∀ i, ∀ B, MeasurableSet B → B ⊆ A i → ∀ ε' : ℝ≥0∞, 0 < ε' →
      ∀ᶠ η in 𝓝[>] (0 : ℝ), ∫⁻ E in B, F η E ≤ c * (∫⁻ E in B, m η E) + ε') (t : Finset ι) :
    ∀ ε' : ℝ≥0∞, 0 < ε' → ∀ᶠ η in 𝓝[>] (0 : ℝ), ∫⁻ E in ⋃ i ∈ t, A i, F η E ≤ c * (∫⁻ E in ⋃ i ∈ t, A i, m η E) + ε' := by
  induction t using Finset.induction_on with
  | empty =>
    intro ε' _
    refine Eventually.of_forall fun η => ?_
    simp
  | insert i t _ ih =>
    intro ε' hε'
    have hU : MeasurableSet (⋃ i ∈ t, A i) := Finset.measurableSet_biUnion _ fun j _ => hA j
    have h2 : 0 < ε' / 2 := ENNReal.div_pos hε'.ne' ENNReal.ofNat_ne_top
    have e : (⋃ j ∈ insert i t, A j) = (A i \ ⋃ j ∈ t, A j) ∪ ⋃ j ∈ t, A j := by
      rw [Finset.set_biUnion_insert, sdiff_union_self]
    filter_upwards [H i _ ((hA i).diff hU) sdiff_subset _ h2, ih _ h2] with η h3 h4
    rw [e, lintegral_union hU disjoint_sdiff_left, lintegral_union hU disjoint_sdiff_left]
    calc _ ≤ _ := add_le_add h3 h4
      _ = _ := by rw [mul_add, add_add_add_comm, ENNReal.add_halves]

/-- **Alignment**: the profile at `E + iη` where `Im z ≥ γ`. -/
theorem align (hac : ACw σ u v) (h : ShiftOK u v z Sg Cz) (φ : Hilb3D) {T : ℕ → ℝ} (hT : ∀ n, 0 < T n)
    (hr : ∀ ε > 0, ∀ᶠ s in 𝓝[>] (0 : ℝ), ∃ n, |T n / s - 1| ≤ ε) (hp : ClockProf σ u v φ T z Sg) (ξ : Fin 3 → ℝ)
    {K : Set ℝ} (hK : IsCompact K) (hKW : K ⊆ Ioo u v) {f : ℝ → ℝ} (hf : Measurable f) {M : ℝ} (hM0 : 0 ≤ M) (hM : ∀ x, |f x| ≤ M)
    (hfK : ∀ x, x ∉ K → f x = 0) {γ : ℝ} (hγ : 0 < γ) {ε' : ℝ≥0∞} (hε' : 0 < ε') :
    ∀ᶠ η in 𝓝[>] (0 : ℝ), ∫⁻ E in Ioo u v ∩ {E | γ ≤ (z E).im}, ‖f E‖ₑ * exc σ φ z Sg ξ η E ≤ ε' := by
  classical
  have h2 : 0 < ε' / 2 := ENNReal.div_pos hε'.ne' ENNReal.ofNat_ne_top
  set X : ℝ≥0∞ := ENNReal.ofReal Real.pi * ENNReal.ofReal (‖φ‖ ^ 2) with hX
  have hXt : X ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  -- choice of the oscillation
  have t1 : Tendsto (fun ε : ℝ => (2 / γ + 1) * ε) (𝓝[>] 0) (𝓝 0) := by
    have : Tendsto (fun ε : ℝ => (2 / γ + 1) * ε) (𝓝 0) (𝓝 ((2 / γ + 1) * 0)) := (continuous_const.mul continuous_id).tendsto 0
    rw [mul_zero] at this; exact this.mono_left nhdsWithin_le_nhds
  have t2 : Tendsto (fun ε : ℝ => ENNReal.ofReal (M * (Cp γ * ε)) * X) (𝓝[>] 0) (𝓝 0) := by
    have a1 : Tendsto (fun ε : ℝ => M * (Cp γ * ε)) (𝓝 0) (𝓝 (M * (Cp γ * 0))) :=
      (continuous_const.mul (continuous_const.mul continuous_id)).tendsto 0
    rw [mul_zero, mul_zero] at a1
    have a2 := ENNReal.Tendsto.mul_const (b := X) (ENNReal.tendsto_ofReal a1) (Or.inr hXt)
    rw [ENNReal.ofReal_zero, zero_mul] at a2
    exact a2.mono_left nhdsWithin_le_nhds
  obtain ⟨ε, hε1, hε2, hε0'⟩ := ((t1.eventually (ge_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num))).and
    ((t2.eventually (ge_mem_nhds h2)).and self_mem_nhdsWithin)).exists
  have hε0 : 0 < ε := hε0'
  -- the pieces
  set S0 := Ioo u v ∩ {E | γ ≤ (z E).im} with hS0
  have hS0m : MeasurableSet S0 := measurableSet_Ioo.inter (measurableSet_le measurable_const (Complex.measurable_im.comp h.meas))
  set G : ℝ → ℂ × ℝ := fun E => (z E, qp z Sg ξ E) with hG
  have hGm : Measurable G := h.meas.prodMk (h.qp_meas ξ)
  have hcp : IsCompact (Metric.closedBall (0 : ℂ) Cz ×ˢ Icc (0 : ℝ) 1) := (isCompact_closedBall _ _).prod isCompact_Icc
  obtain ⟨t, -, htf, htc⟩ := hcp.finite_cover_balls (show 0 < ε / 2 by positivity)
  set A : ℂ × ℝ → Set ℝ := fun y => S0 ∩ G ⁻¹' Metric.ball y (ε / 2)
  have hA : ∀ y, MeasurableSet (A y) := fun y => hS0m.inter (hGm measurableSet_ball)
  have hU : S0 = ⋃ y ∈ htf.toFinset, A y := by
    refine Subset.antisymm (fun E hE => ?_) (iUnion₂_subset fun y _ => inter_subset_left)
    have h3 : G E ∈ Metric.closedBall (0 : ℂ) Cz ×ˢ Icc (0 : ℝ) 1 := ⟨by simpa using h.bdd E, h.qp_mem ξ E⟩
    obtain ⟨y, hy, hy2⟩ := mem_iUnion₂.1 (htc h3)
    exact mem_iUnion₂.2 ⟨y, htf.mem_toFinset.2 hy, hE, hy2⟩
  have hP := pieces (F := fun η E => ‖f E‖ₑ * exc σ φ z Sg ξ η E) (m := fun η => mb σ φ η) (c := ENNReal.ofReal (M * (Cp γ * ε))) A hA
    (fun y B hB hBA ε'' hε'' => piece hac h φ hT hr hp ξ hK hKW hf hM0 hM hfK hγ hε0 hε1 hB (hBA.trans inter_subset_left)
      (fun E hE E' hE' => by
        have h4 : dist (G E) (G E') ≤ ε := by
          have := dist_triangle_right (G E) (G E') y
          have a1 := Metric.mem_ball.1 (hBA hE).2
          have a2 := Metric.mem_ball.1 (hBA hE').2
          linarith
        rw [Prod.dist_eq] at h4
        exact ⟨by rw [← dist_eq_norm]; exact (le_max_left _ _).trans h4, by rw [← Real.dist_eq]; exact (le_max_right _ _).trans h4⟩) hε'')
    htf.toFinset (ε' / 2) h2
  rw [← hU] at hP
  filter_upwards [hP, self_mem_nhdsWithin] with η h5 hη
  refine h5.trans (le_trans (add_le_add ?_ le_rfl) (ENNReal.add_halves ε').le)
  refine le_trans (mul_le_mul_right ?_ _) hε2
  rw [hX, ← lint_mb_univ (σ := σ) φ hη]
  exact setLIntegral_le_lintegral _ _

/-- The part of a compact set where `Im z` is small. -/
lemma small_im (h : ShiftOK u v z Sg Cz) {K : Set ℝ} (hK : IsCompact K) (hKW : K ⊆ Ioo u v) {δ : ℝ≥0∞} (hδ : 0 < δ) :
    ∃ γ > 0, volume (K ∩ {E | (z E).im < γ}) ≤ δ := by
  have hm : ∀ n : ℕ, MeasurableSet (K ∩ {E | (z E).im < 1 / ((n : ℝ) + 1)}) := fun n =>
    hK.measurableSet.inter (measurableSet_lt (Complex.measurable_im.comp h.meas) measurable_const)
  have h1 := tendsto_measure_iInter_atTop (μ := (volume : Measure ℝ)) (fun n => (hm n).nullMeasurableSet)
    (fun a b hab E (hE : E ∈ K ∩ {E | (z E).im < 1 / ((b : ℝ) + 1)}) => by
      have h5 : 1 / ((b : ℝ) + 1) ≤ 1 / ((a : ℝ) + 1) :=
        one_div_le_one_div_of_le (Nat.cast_add_one_pos a) (add_le_add (Nat.cast_le.2 hab) le_rfl)
      exact ⟨hE.1, lt_of_lt_of_le (show (z E).im < _ from hE.2) h5⟩) ⟨0, ((measure_mono inter_subset_left).trans_lt hK.measure_lt_top).ne⟩
  have h0 : volume (⋂ n : ℕ, K ∩ {E | (z E).im < 1 / ((n : ℝ) + 1)}) = 0 := by
    have h2 := ae_iff.1 ((ae_restrict_iff' measurableSet_Ioo).1 h.im_pos)
    refine measure_mono_null (fun E hE => ?_) h2
    rw [mem_iInter] at hE
    change ¬ (E ∈ Ioo u v → 0 < (z E).im)
    intro hc
    have h3 := hc (hKW (hE 0).1)
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt h3
    exact lt_asymm hn (hE n).2
  rw [h0] at h1
  obtain ⟨n, hn⟩ := (h1.eventually (ge_mem_nhds hδ)).exists
  exact ⟨1 / ((n : ℝ) + 1), by positivity, hn⟩

/-- **Abel limit** from profiles along clocks. -/
theorem abel_of_clock (hac : ACw σ u v) (h : ShiftOK u v z Sg Cz) (φ : Hilb3D) {T : ℕ → ℝ} (hT : ∀ n, 0 < T n)
    (hr : ∀ ε > 0, ∀ᶠ s in 𝓝[>] (0 : ℝ), ∃ n, |T n / s - 1| ≤ ε) (hp : ClockProf σ u v φ T z Sg) (ξ : Fin 3 → ℝ)
    {f : ℝ → ℝ} (hf : Continuous f) (hfc : HasCompactSupport f) (hfs : tsupport f ⊆ Ioo u v) :
    AbelAt σ (fun E ξ => quad ((2 * (z E).im) • Sg E) ξ) φ ξ f (𝓝[>] 0) := by
  obtain ⟨M, hM⟩ := hfc.exists_bound_of_continuous hf
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have hfK : ∀ x, x ∉ tsupport f → f x = 0 := fun x hx => image_eq_zero_of_notMem_tsupport hx
  set q := qp z Sg ξ with hq
  have hqm : Measurable q := h.qp_meas ξ
  have hqb : ∀ E, |f E * q E| ≤ M := fun E => by
    rw [abs_mul, abs_of_nonneg (h.qp_mem ξ E).1]
    exact (mul_le_of_le_one_right (abs_nonneg _) (h.qp_mem ξ E).2).trans (hM E)
  have hlim := mass_limit hac φ (K := tsupport f) hfc hfs (hf.measurable.mul hqm) hM0 hqb (fun x hx => by
    change f x * q x = 0; rw [hfK x hx, zero_mul])
  unfold AbelAt
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  have h3 : 0 < ε / 3 := ENNReal.div_pos hε.ne' (by norm_num)
  obtain ⟨δ, hδ, hui⟩ := ui hac φ (K := tsupport f) hfc hfs (2 * M).toNNReal h3
  have h2M : ENNReal.ofReal (2 * M) + 1 ≠ ⊤ := ENNReal.add_ne_top.2 ⟨ENNReal.ofReal_ne_top, ENNReal.one_ne_top⟩
  obtain ⟨γ, hγ, hγv⟩ := small_im h (K := tsupport f) hfc hfs (ENNReal.div_pos hδ.ne' h2M)
  have hMe : ∀ x, ‖f x‖ₑ * 2 ≤ ENNReal.ofReal (2 * M) := fun x => by
    have a1 : ‖f x‖ₑ ≤ ENNReal.ofReal M := by rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (hM x)
    rw [mul_comm 2 M, ENNReal.ofReal_mul hM0]; simpa using mul_le_mul_left a1 2
  filter_upwards [align hac h φ hT hr hp ξ (K := tsupport f) hfc hfs hf.measurable hM0 hM hfK hγ h3,
    (ENNReal.tendsto_nhds_zero.1 hlim) (ε / 3) h3, self_mem_nhdsWithin, Ioc_mem_nhdsGT one_pos] with η h1 h2 hη hη1
  have hη0 : 0 < η := hη
  -- the small set
  have h4 : ∫⁻ E, ‖f E‖ₑ * exc σ φ z Sg ξ η E ≤ ε / 3 + ε / 3 := by
    have hSm : MeasurableSet (Ioo u v ∩ {E | γ ≤ (z E).im}) :=
      measurableSet_Ioo.inter (measurableSet_le measurable_const (Complex.measurable_im.comp h.meas))
    rw [← lintegral_add_compl _ hSm]
    refine add_le_add h1 ?_
    set D := tsupport f ∩ {E | (z E).im < γ} with hD
    have hDm : MeasurableSet D := hfc.measurableSet.inter (measurableSet_lt (Complex.measurable_im.comp h.meas) measurable_const)
    have hu := (hui (D.indicator fun E => ‖f E‖ₑ * 2) ((hf.measurable.enorm.mul_const _).indicator hDm)
      (fun x => (indicator_le_self' (fun _ _ => zero_le) x).trans (hMe x))
      (fun x hx => indicator_of_notMem (fun hc => hx hc.1) _) (by
        rw [lintegral_indicator hDm]
        refine (setLIntegral_mono measurable_const fun E _ => (hMe E).trans (le_self_add (b := 1))).trans ?_
        rw [setLIntegral_const]
        exact (mul_le_mul_right hγv _).trans ENNReal.mul_div_le)).1 η hη0 hη1.2
    refine le_trans ?_ hu
    rw [← lintegral_indicator hSm.compl]
    refine lintegral_mono fun E => ?_
    by_cases hE : E ∈ tsupport f
    · by_cases hE2 : (z E).im < γ
      · rw [indicator_of_mem (show E ∈ D from ⟨hE, hE2⟩), mul_assoc]
        exact (indicator_le_self' (fun _ _ => zero_le) E).trans (mul_le_mul_right (exc_le h φ ξ hη0 E) _)
      · have hmem : E ∈ Ioo u v ∩ {E | γ ≤ (z E).im} := ⟨hfs hE, not_lt.1 hE2⟩
        rw [indicator_of_notMem (notMem_compl_iff.2 hmem)]; exact zero_le
    · refine (indicator_le_self' (fun _ _ => zero_le) E).trans ?_
      dsimp only
      rw [hfK E hE, enorm_zero, zero_mul]; exact zero_le
  -- decomposition for each sample
  have hje : Measurable fun p : Config3D × ℝ => (f p.2 : ℂ) * (ap σ φ (√η • ξ) η p.1 p.2 - ((q p.2 * msc σ φ η p.1 p.2 : ℝ) : ℂ)) :=
    (Complex.measurable_ofReal.comp (hf.measurable.comp measurable_snd)).mul ((cont_ap φ _ hη0).measurable.sub
      (Complex.measurable_ofReal.comp ((hqm.comp measurable_snd).mul (cont_ms φ hη0).measurable)))
  have hp2 : ∀ ω, ‖(∫ E, (f E : ℂ) * ((η : ℂ) * resPhase σ ω φ (√η • ξ) E η)) -
      ((Real.pi * ∫ E, f E / (1 + quad ((2 * (z E).im) • Sg E) ξ / 2) ∂(vectorMeasure σ ω φ) : ℝ) : ℂ)‖ₑ ≤
      ‖∫ E, (f E : ℂ) * (ap σ φ (√η • ξ) η ω E - ((q E * msc σ φ η ω E : ℝ) : ℂ))‖ₑ +
        ‖(∫ E, f E * q E * msc σ φ η ω E) - Real.pi * ∫ l, f l * q l ∂(vectorMeasure σ ω φ)‖ₑ := fun ω => by
    have e1 : ∀ E, f E / (1 + quad ((2 * (z E).im) • Sg E) ξ / 2) = f E * q E := fun E => by
      have : quad ((2 * (z E).im) • Sg E) ξ / 2 = (z E).im * quad (Sg E) ξ := by
        rw [quad, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, quad]; ring
      rw [this, div_eq_mul_inv]; rfl
    have i1 : Integrable fun E => (f E : ℂ) * ap σ φ (√η • ξ) η ω E :=
      ((integrable_resPhase (σ := σ) ω φ (√η • ξ) hη0).const_mul (η : ℂ)).bdd_mul (c := M)
        (Complex.continuous_ofReal.comp hf).aestronglyMeasurable (Eventually.of_forall fun E => by
          change ‖(f E : ℂ)‖ ≤ M; rw [Complex.norm_real]; exact hM E)
    have i2 : Integrable fun E => f E * q E * msc σ φ η ω E :=
      (integrable_ms φ hη0 ω).bdd_mul (hf.measurable.mul hqm).aestronglyMeasurable (Eventually.of_forall hqb)
    have e2 : ∫ E, (f E : ℂ) * (ap σ φ (√η • ξ) η ω E - ((q E * msc σ φ η ω E : ℝ) : ℂ)) =
        (∫ E, (f E : ℂ) * ap σ φ (√η • ξ) η ω E) - ((∫ E, f E * q E * msc σ φ η ω E : ℝ) : ℂ) := by
      have i3 : Integrable fun E => ((f E * q E * msc σ φ η ω E : ℝ) : ℂ) := i2.ofReal
      rw [← integral_complex_ofReal, ← integral_sub i1 i3]
      refine integral_congr_ae (Eventually.of_forall fun E => ?_)
      dsimp only
      push_cast; ring
    have e3 : (∫ E, (f E : ℂ) * ((η : ℂ) * resPhase σ ω φ (√η • ξ) E η)) -
        ((Real.pi * ∫ E, f E / (1 + quad ((2 * (z E).im) • Sg E) ξ / 2) ∂(vectorMeasure σ ω φ) : ℝ) : ℂ) =
        (∫ E, (f E : ℂ) * (ap σ φ (√η • ξ) η ω E - ((q E * msc σ φ η ω E : ℝ) : ℂ))) +
          (((∫ E, f E * q E * msc σ φ η ω E) - Real.pi * ∫ l, f l * q l ∂(vectorMeasure σ ω φ) : ℝ) : ℂ) := by
      rw [e2, integral_congr_ae (Eventually.of_forall e1)]
      change (∫ E, (f E : ℂ) * ap σ φ (√η • ξ) η ω E) - _ = _
      push_cast; ring
    rw [e3]
    refine (enorm_add_le _ _).trans (add_le_add le_rfl (le_of_eq ?_))
    rw [← ofReal_norm, ← ofReal_norm, Complex.norm_real]
  refine (lintegral_mono hp2).trans ?_
  have hm1 : Measurable fun ω => ‖∫ E, (f E : ℂ) * (ap σ φ (√η • ξ) η ω E - ((q E * msc σ φ η ω E : ℝ) : ℂ))‖ₑ :=
    hje.stronglyMeasurable.integral_prod_right'.measurable.enorm
  rw [lintegral_add_left hm1]
  have h5 : ∫⁻ ω, ‖∫ E, (f E : ℂ) * (ap σ φ (√η • ξ) η ω E - ((q E * msc σ φ η ω E : ℝ) : ℂ))‖ₑ ∂bernoulliMeasure3D ≤
      ∫⁻ E, ‖f E‖ₑ * exc σ φ z Sg ξ η E := by
    refine (lintegral_mono fun ω => enorm_integral_le_lintegral_enorm _).trans (le_of_eq ?_)
    rw [lintegral_lintegral_swap hje.enorm.aemeasurable]
    refine lintegral_congr fun E => ?_
    have e : ‖(f E : ℂ)‖ₑ = ‖f E‖ₑ := by rw [← ofReal_norm, ← ofReal_norm, Complex.norm_real]
    simp only [enorm_mul, e]
    rw [lintegral_const_mul' _ _ enorm_ne_top]; rfl
  calc _ ≤ (ε / 3 + ε / 3) + ε / 3 := add_le_add (h5.trans h4) h2
    _ = ε := ENNReal.add_thirds ε

end

end Anderson3D.Diffu
