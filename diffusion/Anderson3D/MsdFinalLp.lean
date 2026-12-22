import Anderson3D.MsdLimit

/-!
# Final theorem on linear growth, 1: convergence in `L^q`

`tendsto_lq`: random finite measures of bounded mass converge in mean against bounded continuous tests, and the mean
integral of a weight `W` stays bounded. Then for every continuous `G` with `|G|^p ≤ W`, and every `1 ≤ q < p`, the integrals of
`G` converge in `L^q` of the probability space.
-/

namespace Anderson3D.Diffu

open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped ENNReal NNReal

noncomputable section

lemma le_tail {s K p : ℝ} (hK : 0 < K) (hp : 1 ≤ p) (hs : K ≤ s) : s ≤ K ^ (1 - p) * s ^ p := by
  have hs0 : 0 < s := hK.trans_le hs
  have h1 : s = s ^ (1 - p) * s ^ p := by rw [← Real.rpow_add hs0]; norm_num
  conv_lhs => rw [h1]
  exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_nonpos hK hs (by linarith)) (Real.rpow_nonneg hs0.le _)

lemma interp {s K p q : ℝ} (hs : 0 ≤ s) (hK : 0 < K) (hq : 1 ≤ q) (hqp : q < p) :
    s ^ q ≤ K ^ (q - 1) * s + K ^ (q - p) * s ^ p := by
  have a1 : 0 ≤ K ^ (q - 1) * s := by positivity
  have a2 : 0 ≤ K ^ (q - p) * s ^ p := by positivity
  rcases hs.eq_or_lt with h0 | h0
  · rw [← h0, Real.zero_rpow (by linarith), Real.zero_rpow (by linarith)]; simp
  rcases le_total s K with h | h
  · have h1 : s ^ q = s ^ (q - 1) * s := by
      conv_rhs => rw [← Real.rpow_add_one h0.ne']
      congr 1; ring
    have h2 := mul_le_mul_of_nonneg_right (Real.rpow_le_rpow h0.le h (by linarith : 0 ≤ q - 1)) h0.le
    linarith
  · have h1 : s ^ q = s ^ (q - p) * s ^ p := by rw [← Real.rpow_add h0]; congr 1; ring
    have h2 := mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_nonpos hK h (by linarith : q - p ≤ 0)) (Real.rpow_nonneg h0.le p)
    linarith

variable {Ω X ι : Type*} [MeasurableSpace Ω] [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  {P : Measure Ω} {l : Filter ι} {G W : X → ℝ} {p : ℝ}

omit [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X] in
lemma abs_sub_clip_le' {R : ℝ} (hR : 0 < R) (hp : 1 ≤ p) (h : ∀ x, |G x| ^ p ≤ W x) (x : X) : |G x - clip R G x| ≤ R ^ (1 - p) * W x := by
  have hW : 0 ≤ W x := (Real.rpow_nonneg (abs_nonneg _) p).trans (h x)
  rcases le_total |G x| R with h1 | h1
  · have h2 := abs_le.1 h1
    have : clip R G x = G x := by unfold clip; rw [min_eq_right h2.2, max_eq_right h2.1]
    rw [this, sub_self, abs_zero]; positivity
  · have h2 : |G x - clip R G x| ≤ |G x| := by
      unfold clip
      rcases le_total 0 (G x) with h3 | h3
      · rw [abs_of_nonneg h3] at h1 ⊢
        rw [min_eq_left h1, max_eq_right (by linarith), abs_of_nonneg (by linarith)]; linarith
      · rw [abs_of_nonpos h3] at h1 ⊢
        rw [min_eq_right (by linarith), max_eq_left (by linarith), abs_of_nonpos (by linarith)]; linarith
    exact h2.trans ((le_tail hR hp h1).trans (mul_le_mul_of_nonneg_left (h x) (by positivity)))

omit [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X] in
lemma abs_le_split {R : ℝ} (hR : 0 < R) (hp : 1 ≤ p) (h : ∀ x, |G x| ^ p ≤ W x) (x : X) : |G x| ≤ R + R ^ (1 - p) * W x := by
  have hW : 0 ≤ W x := (Real.rpow_nonneg (abs_nonneg _) p).trans (h x)
  rcases le_total |G x| R with h1 | h1
  · have : 0 ≤ R ^ (1 - p) * W x := by positivity
    linarith
  · have := (le_tail hR hp h1).trans (mul_le_mul_of_nonneg_left (h x) (by positivity : 0 ≤ R ^ (1 - p)))
    linarith

lemma integrable_of_weight {μ : Measure X} (hG : Continuous G) [IsFiniteMeasure μ] (hp : 1 ≤ p) (h : ∀ x, |G x| ^ p ≤ W x)
    (hi : Integrable W μ) : Integrable G μ :=
  ((integrable_const (1 : ℝ)).add (hi.const_mul ((1 : ℝ) ^ (1 - p)))).mono' hG.measurable.aestronglyMeasurable
    (Eventually.of_forall fun x => abs_le_split one_pos hp h x)

/-- Jensen for a finite measure, in the form used here. -/
lemma int_pow_le {μ : Measure X} [IsFiniteMeasure μ] (hG : Continuous G) {M : ℝ} (hM : μ.real univ ≤ M) (hp : 1 ≤ p)
    (h : ∀ x, |G x| ^ p ≤ W x) (hi : Integrable W μ) : |∫ x, G x ∂μ| ^ p ≤ (M + 1) ^ p * (1 + ∫ x, W x ∂μ) := by
  have hW : ∀ x, 0 ≤ W x := fun x => (Real.rpow_nonneg (abs_nonneg _) p).trans (h x)
  have hp0 : 0 < p := by linarith
  obtain ⟨w, hw⟩ : ∃ w, w = ∫ x, W x ∂μ := ⟨_, rfl⟩
  have hw0 : 0 ≤ w := by rw [hw]; exact integral_nonneg hW
  have hM0 : 0 ≤ M := measureReal_nonneg.trans hM
  obtain ⟨K, hK⟩ : ∃ K, K = (1 + w) ^ (p⁻¹) := ⟨_, rfl⟩
  have hK0 : 0 < K := by rw [hK]; positivity
  have hKp : K ^ p = 1 + w := by rw [hK, ← Real.rpow_mul (by linarith), inv_mul_cancel₀ hp0.ne', Real.rpow_one]
  have h1 : |∫ x, G x ∂μ| ≤ K * (M + 1) := by
    calc _ ≤ ∫ x, |G x| ∂μ := abs_integral_le_integral_abs
      _ ≤ ∫ x, (K + K ^ (1 - p) * W x) ∂μ :=
          integral_mono (integrable_of_weight hG hp h hi).abs ((integrable_const K).add (hi.const_mul _)) (abs_le_split hK0 hp h)
      _ = μ.real univ * K + K ^ (1 - p) * w := by
          rw [integral_add (integrable_const K) (hi.const_mul _), integral_const, integral_const_mul, smul_eq_mul, hw]
      _ ≤ M * K + K := by
          refine add_le_add (mul_le_mul_of_nonneg_right hM hK0.le) ?_
          have h2 : K ^ (1 - p) * w ≤ K ^ (1 - p) * K ^ p := mul_le_mul_of_nonneg_left (by rw [hKp]; linarith) (by positivity)
          rwa [← Real.rpow_add hK0, sub_add_cancel, Real.rpow_one] at h2
      _ = _ := by ring
  rw [← hw]
  calc _ ≤ (K * (M + 1)) ^ p := Real.rpow_le_rpow (abs_nonneg _) h1 hp0.le
    _ = _ := by rw [Real.mul_rpow hK0.le (by linarith), hKp, mul_comm]

variable {κ : ι → Kernel Ω X} {κ₀ : Kernel Ω X} [∀ i ω, IsFiniteMeasure (κ i ω)] [∀ ω, IsFiniteMeasure (κ₀ ω)]

/-- The bound for the weight passes to the limit. -/
theorem weight_limit [l.NeBot] (hWc : Continuous W) (hW : ∀ x, 0 ≤ W x)
    (h : ∀ Φ : X → ℝ, Continuous Φ → ∀ B : ℝ, (∀ x, |Φ x| ≤ B) →
      Tendsto (fun i => ∫⁻ ω, ‖∫ x, Φ x ∂(κ i ω) - ∫ x, Φ x ∂(κ₀ ω)‖ₑ ∂P) l (𝓝 0))
    {C : ℝ≥0∞} (hC : ∀ᶠ i in l, ∫⁻ ω, ∫⁻ x, ENNReal.ofReal (W x) ∂(κ i ω) ∂P ≤ C) :
    ∫⁻ ω, ∫⁻ x, ENNReal.ofReal (W x) ∂(κ₀ ω) ∂P ≤ C := by
  have e : ∀ x, √(W x) ^ 2 = W x := fun x => Real.sq_sqrt (hW x)
  have := sq_bound_limit (P := P) (l := l) (κ := κ) (κ₀ := κ₀) (G := fun x => √(W x)) hWc.sqrt h (C := C) (by simpa only [e] using hC)
  simpa only [e] using this

omit [TopologicalSpace X] [OpensMeasurableSpace X] in
lemma integrable_weight {μ : Measure X} (hWm : Measurable W) (hW : ∀ x, 0 ≤ W x) (h : ∫⁻ x, ENNReal.ofReal (W x) ∂μ < ∞) :
    Integrable W μ :=
  ⟨hWm.aestronglyMeasurable, by rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall hW)]; exact h⟩

/-- **Convergence in `L^q`** of the integrals of a test dominated by the weight. -/
theorem tendsto_lq [IsFiniteMeasure P] [l.NeBot] (hG : Continuous G) (hWc : Continuous W) (hGW : ∀ x, |G x| ^ p ≤ W x) {q : ℝ} (hq : 1 ≤ q)
    (hqp : q < p) {M : ℝ} (hM : ∀ i ω, (κ i ω).real univ ≤ M) (hM0 : ∀ ω, (κ₀ ω).real univ ≤ M)
    (h : ∀ Φ : X → ℝ, Continuous Φ → ∀ B : ℝ, (∀ x, |Φ x| ≤ B) →
      Tendsto (fun i => ∫⁻ ω, ‖∫ x, Φ x ∂(κ i ω) - ∫ x, Φ x ∂(κ₀ ω)‖ₑ ∂P) l (𝓝 0))
    {C : ℝ≥0∞} (hCt : C ≠ ∞) (hC : ∀ᶠ i in l, ∫⁻ ω, ∫⁻ x, ENNReal.ofReal (W x) ∂(κ i ω) ∂P ≤ C) :
    Tendsto (fun i => ∫⁻ ω, ‖∫ x, G x ∂(κ i ω) - ∫ x, G x ∂(κ₀ ω)‖ₑ ^ q ∂P) l (𝓝 0) := by
  have hW : ∀ x, 0 ≤ W x := fun x => (Real.rpow_nonneg (abs_nonneg _) p).trans (hGW x)
  have hp : 1 < p := hq.trans_lt hqp
  have hC0 := weight_limit hWc hW h hC
  have hmeas : ∀ κ' : Kernel Ω X, Measurable fun ω => ∫⁻ x, ENNReal.ofReal (W x) ∂(κ' ω) := fun κ' =>
    hWc.measurable.ennreal_ofReal.lintegral_kernel
  have f2 := ae_lt_top (hmeas κ₀) (hC0.trans_lt hCt.lt_top).ne
  -- the error of the truncation
  have clipE : ∀ (μ : Measure X) [IsFiniteMeasure μ], ∫⁻ x, ENNReal.ofReal (W x) ∂μ < ∞ → ∀ R : ℝ, 0 < R →
      ‖∫ x, G x ∂μ - ∫ x, clip R G x ∂μ‖ₑ ≤ ENNReal.ofReal (R ^ (1 - p)) * ∫⁻ x, ENNReal.ofReal (W x) ∂μ := by
    intro μ _ hf R hR
    have hc : Integrable (clip R G) μ := Integrable.of_bound (cont_clip hG).measurable.aestronglyMeasurable R
      (Eventually.of_forall fun x => abs_clip_le hR.le G x)
    rw [← integral_sub (integrable_of_weight hG hp.le hGW (integrable_weight hWc.measurable hW hf)) hc]
    refine (enorm_integral_le_lintegral_enorm _).trans ?_
    rw [← lintegral_const_mul _ hWc.measurable.ennreal_ofReal]
    refine lintegral_mono fun x => ?_
    rw [← ENNReal.ofReal_mul (by positivity), ← ofReal_norm, Real.norm_eq_abs]
    exact ENNReal.ofReal_le_ofReal (abs_sub_clip_le' hR hp.le hGW x)
  -- convergence in mean
  have key : ∀ R : ℝ, 0 < R → ∀ᶠ i in l, ∫⁻ ω, ‖∫ x, G x ∂(κ i ω) - ∫ x, G x ∂(κ₀ ω)‖ₑ ∂P ≤
      ENNReal.ofReal (R ^ (1 - p)) * C + (∫⁻ ω, ‖∫ x, clip R G x ∂(κ i ω) - ∫ x, clip R G x ∂(κ₀ ω)‖ₑ ∂P +
        ENNReal.ofReal (R ^ (1 - p)) * C) := by
    intro R hR
    filter_upwards [hC] with i hi
    have f1 := ae_lt_top (hmeas (κ i)) (hi.trans_lt hCt.lt_top).ne
    calc _ ≤ ∫⁻ ω, (ENNReal.ofReal (R ^ (1 - p)) * ∫⁻ x, ENNReal.ofReal (W x) ∂(κ i ω) +
          (‖∫ x, clip R G x ∂(κ i ω) - ∫ x, clip R G x ∂(κ₀ ω)‖ₑ +
            ENNReal.ofReal (R ^ (1 - p)) * ∫⁻ x, ENNReal.ofReal (W x) ∂(κ₀ ω))) ∂P := by
          refine lintegral_mono_ae ?_
          filter_upwards [f1, f2] with ω h1 h2
          have e : ∫ x, G x ∂(κ i ω) - ∫ x, G x ∂(κ₀ ω) = (∫ x, G x ∂(κ i ω) - ∫ x, clip R G x ∂(κ i ω)) +
              ((∫ x, clip R G x ∂(κ i ω) - ∫ x, clip R G x ∂(κ₀ ω)) -
                (∫ x, G x ∂(κ₀ ω) - ∫ x, clip R G x ∂(κ₀ ω))) := by ring
          rw [e]
          refine (enorm_add_le _ _).trans (add_le_add (clipE _ h1 R hR) ?_)
          exact enorm_sub_le.trans (add_le_add le_rfl (clipE _ h2 R hR))
      _ ≤ _ := by
          rw [lintegral_add_left ((hmeas (κ i)).const_mul _), lintegral_add_right _ ((hmeas κ₀).const_mul _),
            lintegral_const_mul _ (hmeas _), lintegral_const_mul _ (hmeas _)]
          gcongr
  have small : ∀ r : ℝ, r < 0 → ∀ A : ℝ≥0∞, A ≠ ∞ → ∀ ε : ℝ≥0∞, 0 < ε → ∃ R : ℝ, 0 < R ∧ ENNReal.ofReal (R ^ r) * A ≤ ε := by
    intro r hr A hA ε hε
    have h1 : Tendsto (fun R : ℝ => R ^ r) atTop (𝓝 0) := by
      have := tendsto_rpow_neg_atTop (y := -r) (by linarith)
      simpa using this
    have h2 := ENNReal.tendsto_ofReal h1
    rw [ENNReal.ofReal_zero] at h2
    have h3 : Tendsto (fun R : ℝ => ENNReal.ofReal (R ^ r) * A) atTop (𝓝 0) := by
      simpa using ENNReal.Tendsto.mul_const h2 (Or.inr hA)
    obtain ⟨R, hR, hR0⟩ := ((ENNReal.tendsto_nhds_zero.1 h3 _ hε).and (eventually_gt_atTop 0)).exists
    exact ⟨R, hR0, hR⟩
  have mean : Tendsto (fun i => ∫⁻ ω, ‖∫ x, G x ∂(κ i ω) - ∫ x, G x ∂(κ₀ ω)‖ₑ ∂P) l (𝓝 0) := by
    rw [ENNReal.tendsto_nhds_zero]
    intro ε hε
    have hε3 : 0 < ε / 3 := ENNReal.div_pos hε.ne' (by norm_num)
    obtain ⟨R, hR0, hR⟩ := small (1 - p) (by linarith) C hCt _ hε3
    filter_upwards [key R hR0, ENNReal.tendsto_nhds_zero.1 (h _ (cont_clip hG) R (abs_clip_le hR0.le G)) _ hε3] with i h1 h2
    calc _ ≤ _ := h1
      _ ≤ ε / 3 + (ε / 3 + ε / 3) := by gcongr
      _ = ε := by rw [← add_assoc]; exact ENNReal.add_thirds ε
  -- the moment of order `p`
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = 2 ^ p * (M + 1) ^ p := ⟨_, rfl⟩
  obtain ⟨A, hA⟩ : ∃ A : ℝ≥0∞, A = ENNReal.ofReal c * (2 * P univ + (C + C)) := ⟨_, rfl⟩
  have hAt : A ≠ ∞ := by
    rw [hA]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top (by norm_num) (measure_ne_top _ _), ENNReal.add_ne_top.2 ⟨hCt, hCt⟩⟩)
  have fin : ∀ K : ℝ, 0 < K → ∀ᶠ i in l, ∫⁻ ω, ‖∫ x, G x ∂(κ i ω) - ∫ x, G x ∂(κ₀ ω)‖ₑ ^ q ∂P ≤
      ENNReal.ofReal (K ^ (q - 1)) * ∫⁻ ω, ‖∫ x, G x ∂(κ i ω) - ∫ x, G x ∂(κ₀ ω)‖ₑ ∂P + ENNReal.ofReal (K ^ (q - p)) * A := by
    intro K hK
    filter_upwards [hC] with i hi
    have f1 := ae_lt_top (hmeas (κ i)) (hi.trans_lt hCt.lt_top).ne
    have hm2 : Measurable fun ω => ENNReal.ofReal (K ^ (q - p)) * (ENNReal.ofReal c * (2 + (∫⁻ x, ENNReal.ofReal (W x) ∂(κ i ω) +
        ∫⁻ x, ENNReal.ofReal (W x) ∂(κ₀ ω)))) := (((hmeas _).add (hmeas _)).const_add _ |>.const_mul _).const_mul _
    calc _ ≤ ∫⁻ ω, (ENNReal.ofReal (K ^ (q - 1)) * ‖∫ x, G x ∂(κ i ω) - ∫ x, G x ∂(κ₀ ω)‖ₑ + ENNReal.ofReal (K ^ (q - p)) *
          (ENNReal.ofReal c * (2 + (∫⁻ x, ENNReal.ofReal (W x) ∂(κ i ω) + ∫⁻ x, ENNReal.ofReal (W x) ∂(κ₀ ω))))) ∂P := by
          refine lintegral_mono_ae ?_
          filter_upwards [f1, f2] with ω h1 h2
          have i1 := integrable_weight hWc.measurable hW h1
          have i2 := integrable_weight hWc.measurable hW h2
          have b1 := int_pow_le hG (hM i ω) hp.le hGW i1
          have b2 := int_pow_le hG (hM0 ω) hp.le hGW i2
          rw [← ofReal_integral_eq_lintegral_ofReal i1 (Eventually.of_forall hW), ← ofReal_integral_eq_lintegral_ofReal i2 (Eventually.of_forall hW)]
          have n1 : 0 ≤ ∫ x, W x ∂(κ i ω) := integral_nonneg hW
          have n2 : 0 ≤ ∫ x, W x ∂(κ₀ ω) := integral_nonneg hW
          have hMM : 0 ≤ M := measureReal_nonneg.trans (hM0 ω)
          generalize ∫ x, W x ∂(κ i ω) = w1 at *
          generalize ∫ x, W x ∂(κ₀ ω) = w2 at *
          generalize ∫ x, G x ∂(κ i ω) = s1 at *
          generalize ∫ x, G x ∂(κ₀ ω) = s2 at *
          have hc0 : 0 ≤ c := by rw [hc]; positivity
          have b3 : |s1 - s2| ^ p ≤ c * (2 + (w1 + w2)) := by
            have m1 : |s1 - s2| ≤ 2 * max |s1| |s2| := by
              have := abs_sub s1 s2; have := le_max_left |s1| |s2|; have := le_max_right |s1| |s2|; linarith
            have m2 : (max |s1| |s2|) ^ p ≤ |s1| ^ p + |s2| ^ p := by
              rcases max_cases |s1| |s2| with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h]
              · have := Real.rpow_nonneg (abs_nonneg s2) p; linarith
              · have := Real.rpow_nonneg (abs_nonneg s1) p; linarith
            calc _ ≤ (2 * max |s1| |s2|) ^ p := Real.rpow_le_rpow (abs_nonneg _) m1 (by linarith)
              _ = 2 ^ p * (max |s1| |s2|) ^ p := Real.mul_rpow (by norm_num) (le_max_of_le_left (abs_nonneg _))
              _ ≤ 2 ^ p * ((M + 1) ^ p * (1 + w1) + (M + 1) ^ p * (1 + w2)) := mul_le_mul_of_nonneg_left (m2.trans (add_le_add b1 b2)) (by positivity)
              _ = _ := by rw [hc]; ring
          have b4 := interp (abs_nonneg (s1 - s2)) hK hq hqp
          have b5 := b4.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left b3 (by positivity : 0 ≤ K ^ (q - p))))
          rw [← ofReal_norm, Real.norm_eq_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by linarith)]
          refine (ENNReal.ofReal_le_ofReal b5).trans (le_of_eq ?_)
          rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
            ENNReal.ofReal_mul hc0, ENNReal.ofReal_add (by norm_num) (by positivity), ENNReal.ofReal_add n1 n2, ENNReal.ofReal_ofNat]
      _ = ENNReal.ofReal (K ^ (q - 1)) * ∫⁻ ω, ‖∫ x, G x ∂(κ i ω) - ∫ x, G x ∂(κ₀ ω)‖ₑ ∂P + ENNReal.ofReal (K ^ (q - p)) *
          (ENNReal.ofReal c * (2 * P univ + (∫⁻ ω, ∫⁻ x, ENNReal.ofReal (W x) ∂(κ i ω) ∂P + ∫⁻ ω, ∫⁻ x, ENNReal.ofReal (W x) ∂(κ₀ ω) ∂P))) := by
          rw [lintegral_add_right _ hm2, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_left measurable_const, lintegral_const, lintegral_add_left (hmeas _)]
      _ ≤ _ := by rw [hA]; gcongr
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  have hε2 : 0 < ε / 2 := ENNReal.half_pos hε.ne'
  obtain ⟨K, hK0, hK⟩ := small (q - p) (by linarith) A hAt _ hε2
  have m2 : Tendsto (fun i => ENNReal.ofReal (K ^ (q - 1)) * ∫⁻ ω, ‖∫ x, G x ∂(κ i ω) - ∫ x, G x ∂(κ₀ ω)‖ₑ ∂P) l (𝓝 0) := by
    simpa using ENNReal.Tendsto.const_mul mean (Or.inr (ENNReal.ofReal_ne_top (r := K ^ (q - 1))))
  filter_upwards [fin K hK0, ENNReal.tendsto_nhds_zero.1 m2 _ hε2] with i h1 h2
  calc _ ≤ _ := h1
    _ ≤ ε / 2 + ε / 2 := add_le_add h2 hK
    _ = ε := ENNReal.add_halves ε

end

end Anderson3D.Diffu
