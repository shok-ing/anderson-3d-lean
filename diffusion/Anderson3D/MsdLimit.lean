import Anderson3D.DiffuPacket

/-!
# Second moments from the weak limit and a uniform fourth moment

`tendsto_of_sq_bound`: random finite measures converge in mean against bounded continuous tests. If the second moment
of a continuous test `G` stays bounded in mean, then they converge in mean against `G` as well.

`FourthMoment σ F v`: the mean fourth moment of the position of `exp(-iTH) F(H) v` is at most `C T²`. This is a
hypothesis here.

`msd_limit`: with `WeakAbel` and `FourthMoment`, the scaled second moment of the position converges in mean to
`6 ∫ D dμ`, where `μ` is the spectral measure of `F(H) v`.
-/

namespace Anderson3D.Diffu

open MeasureTheory Set Filter Topology Anderson3D Anderson3D.Operator Anderson3D.VectorSpectral ProbabilityTheory
open scoped InnerProductSpace ENNReal NNReal

noncomputable section

section Abstract

variable {Ω X ι : Type*} [MeasurableSpace Ω] [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  {P : Measure Ω} {l : Filter ι}

/-- Truncation at height `R`. -/
def clip (R : ℝ) (G : X → ℝ) (x : X) : ℝ := max (-R) (min R (G x))

omit [MeasurableSpace X] [OpensMeasurableSpace X] in
lemma cont_clip {R : ℝ} {G : X → ℝ} (hG : Continuous G) : Continuous (clip R G) := by unfold clip; fun_prop

omit [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X] in
lemma abs_clip_le {R : ℝ} (hR : 0 ≤ R) (G : X → ℝ) (x : X) : |clip R G x| ≤ R := by
  unfold clip
  exact abs_le.2 ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

omit [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X] in
lemma abs_sub_clip_le {R : ℝ} (hR : 0 < R) (G : X → ℝ) (x : X) : |G x - clip R G x| ≤ R⁻¹ * G x ^ 2 := by
  have key : R * |G x - clip R G x| ≤ G x ^ 2 := by
    unfold clip
    rcases le_total R (G x) with h | h
    · rw [min_eq_left h, max_eq_right (by linarith), abs_of_nonneg (by linarith)]; nlinarith
    · rw [min_eq_right h]
      rcases le_total (-R) (G x) with h' | h'
      · rw [max_eq_right h', sub_self, abs_zero, mul_zero]; positivity
      · rw [max_eq_left h', abs_of_nonpos (by linarith)]; nlinarith
  rw [← div_eq_inv_mul, le_div_iff₀ hR]; linarith

lemma meas_sq {G : X → ℝ} (hG : Continuous G) : Measurable fun x => ENNReal.ofReal (G x ^ 2) :=
  (hG.pow 2).measurable.ennreal_ofReal

lemma integrable_of_sq {μ : Measure X} [IsFiniteMeasure μ] {G : X → ℝ} (hG : Continuous G)
    (h : ∫⁻ x, ENNReal.ofReal (G x ^ 2) ∂μ < ∞) : Integrable G μ := by
  have h2 : Integrable (fun x => G x ^ 2) μ := by
    refine ⟨(hG.pow 2).measurable.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun x => sq_nonneg _)]; exact h
  refine ((integrable_const (1 : ℝ)).add h2).mono' hG.measurable.aestronglyMeasurable (Eventually.of_forall fun x => ?_)
  simp only [Pi.add_apply, Real.norm_eq_abs]
  nlinarith [sq_nonneg (|G x| - 1), sq_abs (G x), abs_nonneg (G x)]

lemma clip_err {μ : Measure X} [IsFiniteMeasure μ] {G : X → ℝ} (hG : Continuous G) {R : ℝ} (hR : 0 < R)
    (h : ∫⁻ x, ENNReal.ofReal (G x ^ 2) ∂μ < ∞) :
    ‖∫ x, G x ∂μ - ∫ x, clip R G x ∂μ‖ₑ ≤ ENNReal.ofReal R⁻¹ * ∫⁻ x, ENNReal.ofReal (G x ^ 2) ∂μ := by
  have hc : Integrable (clip R G) μ := Integrable.of_bound (cont_clip hG).measurable.aestronglyMeasurable R
    (Eventually.of_forall fun x => abs_clip_le hR.le G x)
  rw [← integral_sub (integrable_of_sq hG h) hc]
  refine (enorm_integral_le_lintegral_enorm _).trans ?_
  rw [← lintegral_const_mul _ (meas_sq hG)]
  refine lintegral_mono fun x => ?_
  rw [← ENNReal.ofReal_mul (by positivity), ← ofReal_norm, Real.norm_eq_abs]
  exact ENNReal.ofReal_le_ofReal (abs_sub_clip_le hR G x)

variable {κ : ι → Kernel Ω X} {κ₀ : Kernel Ω X} [∀ i ω, IsFiniteMeasure (κ i ω)] [∀ ω, IsFiniteMeasure (κ₀ ω)]

/-- The bound on the second moment of the test passes to the limit. -/
theorem sq_bound_limit [l.NeBot] {G : X → ℝ} (hG : Continuous G)
    (h : ∀ Φ : X → ℝ, Continuous Φ → ∀ B : ℝ, (∀ x, |Φ x| ≤ B) →
      Tendsto (fun i => ∫⁻ ω, ‖∫ x, Φ x ∂(κ i ω) - ∫ x, Φ x ∂(κ₀ ω)‖ₑ ∂P) l (𝓝 0))
    {C : ℝ≥0∞} (hC : ∀ᶠ i in l, ∫⁻ ω, ∫⁻ x, ENNReal.ofReal (G x ^ 2) ∂(κ i ω) ∂P ≤ C) :
    ∫⁻ ω, ∫⁻ x, ENNReal.ofReal (G x ^ 2) ∂(κ₀ ω) ∂P ≤ C := by
  have hm : ∀ n : ℕ, Continuous fun x => min (n : ℝ) (G x ^ 2) := fun n => by fun_prop
  have h0 : ∀ (n : ℕ) x, 0 ≤ min (n : ℝ) (G x ^ 2) := fun n x => le_min n.cast_nonneg (sq_nonneg _)
  have hb : ∀ (n : ℕ) x, |min (n : ℝ) (G x ^ 2)| ≤ n := fun n x => by
    rw [abs_of_nonneg (h0 n x)]; exact min_le_left _ _
  have hint : ∀ (n : ℕ) (μ : Measure X) [IsFiniteMeasure μ], ∫⁻ x, ENNReal.ofReal (min (n : ℝ) (G x ^ 2)) ∂μ =
      ENNReal.ofReal (∫ x, min (n : ℝ) (G x ^ 2) ∂μ) := fun n μ _ =>
    (ofReal_integral_eq_lintegral_ofReal (Integrable.of_bound (hm n).measurable.aestronglyMeasurable n
      (Eventually.of_forall (hb n))) (Eventually.of_forall (h0 n))).symm
  have step : ∀ n : ℕ, ∫⁻ ω, ∫⁻ x, ENNReal.ofReal (min (n : ℝ) (G x ^ 2)) ∂(κ₀ ω) ∂P ≤ C := by
    intro n
    have ht : Tendsto (fun i => C + ∫⁻ ω, ‖∫ x, min (n : ℝ) (G x ^ 2) ∂(κ i ω) -
        ∫ x, min (n : ℝ) (G x ^ 2) ∂(κ₀ ω)‖ₑ ∂P) l (𝓝 (C + 0)) := (h _ (hm n) n (hb n)).const_add C
    rw [add_zero] at ht
    refine ge_of_tendsto ht ?_
    filter_upwards [hC] with i hi
    calc _ ≤ ∫⁻ ω, (∫⁻ x, ENNReal.ofReal (min (n : ℝ) (G x ^ 2)) ∂(κ i ω) + ‖∫ x, min (n : ℝ) (G x ^ 2) ∂(κ i ω) -
          ∫ x, min (n : ℝ) (G x ^ 2) ∂(κ₀ ω)‖ₑ) ∂P := by
          refine lintegral_mono fun ω => ?_
          rw [hint, hint, ← ofReal_norm, ← ENNReal.ofReal_add (integral_nonneg (h0 n)) (norm_nonneg _)]
          refine ENNReal.ofReal_le_ofReal ?_
          rw [Real.norm_eq_abs]
          linarith [neg_abs_le (∫ x, min (n : ℝ) (G x ^ 2) ∂(κ i ω) - ∫ x, min (n : ℝ) (G x ^ 2) ∂(κ₀ ω)),
            neg_le_abs (∫ x, min (n : ℝ) (G x ^ 2) ∂(κ i ω) - ∫ x, min (n : ℝ) (G x ^ 2) ∂(κ₀ ω))]
      _ = ∫⁻ ω, ∫⁻ x, ENNReal.ofReal (min (n : ℝ) (G x ^ 2)) ∂(κ i ω) ∂P + _ :=
          lintegral_add_left (hm n).measurable.ennreal_ofReal.lintegral_kernel _
      _ ≤ _ := by
          gcongr
          refine le_trans (lintegral_mono fun ω => lintegral_mono fun x => ?_) hi
          exact ENNReal.ofReal_le_ofReal (min_le_right _ _)
  have hsup : ∀ x, ⨆ n : ℕ, ENNReal.ofReal (min (n : ℝ) (G x ^ 2)) = ENNReal.ofReal (G x ^ 2) := fun x => by
    refine le_antisymm (iSup_le fun n => ENNReal.ofReal_le_ofReal (min_le_right _ _)) ?_
    obtain ⟨n, hn⟩ := exists_nat_ge (G x ^ 2)
    exact le_iSup_of_le n (by rw [min_eq_right hn])
  have mono : ∀ x, Monotone fun n : ℕ => ENNReal.ofReal (min (n : ℝ) (G x ^ 2)) := fun x n m hnm =>
    ENNReal.ofReal_le_ofReal (min_le_min_right _ (by exact_mod_cast hnm))
  calc _ = ∫⁻ ω, ⨆ n : ℕ, ∫⁻ x, ENNReal.ofReal (min (n : ℝ) (G x ^ 2)) ∂(κ₀ ω) ∂P := by
        refine lintegral_congr fun ω => ?_
        rw [← lintegral_iSup (fun n => (hm n).measurable.ennreal_ofReal) fun n m hnm x => mono x hnm]
        exact lintegral_congr fun x => (hsup x).symm
    _ = ⨆ n : ℕ, ∫⁻ ω, ∫⁻ x, ENNReal.ofReal (min (n : ℝ) (G x ^ 2)) ∂(κ₀ ω) ∂P :=
        lintegral_iSup (fun n => (hm n).measurable.ennreal_ofReal.lintegral_kernel)
          fun n m hnm ω => lintegral_mono fun x => mono x hnm
    _ ≤ C := iSup_le step

/-- **Convergence of an unbounded test in mean**, from bounded tests and a bound on its second moment. -/
theorem tendsto_of_sq_bound [l.NeBot] {G : X → ℝ} (hG : Continuous G)
    (h : ∀ Φ : X → ℝ, Continuous Φ → ∀ B : ℝ, (∀ x, |Φ x| ≤ B) →
      Tendsto (fun i => ∫⁻ ω, ‖∫ x, Φ x ∂(κ i ω) - ∫ x, Φ x ∂(κ₀ ω)‖ₑ ∂P) l (𝓝 0))
    {C : ℝ≥0∞} (hCt : C ≠ ∞) (hC : ∀ᶠ i in l, ∫⁻ ω, ∫⁻ x, ENNReal.ofReal (G x ^ 2) ∂(κ i ω) ∂P ≤ C) :
    Tendsto (fun i => ∫⁻ ω, ‖∫ x, G x ∂(κ i ω) - ∫ x, G x ∂(κ₀ ω)‖ₑ ∂P) l (𝓝 0) := by
  have hC0 := sq_bound_limit hG h hC
  have hmeas : ∀ κ' : Kernel Ω X, Measurable fun ω => ∫⁻ x, ENNReal.ofReal (G x ^ 2) ∂(κ' ω) := fun κ' =>
    (meas_sq hG).lintegral_kernel
  have key : ∀ R : ℝ, 0 < R → ∀ᶠ i in l, ∫⁻ ω, ‖∫ x, G x ∂(κ i ω) - ∫ x, G x ∂(κ₀ ω)‖ₑ ∂P ≤
      ENNReal.ofReal R⁻¹ * C + (∫⁻ ω, ‖∫ x, clip R G x ∂(κ i ω) - ∫ x, clip R G x ∂(κ₀ ω)‖ₑ ∂P +
        ENNReal.ofReal R⁻¹ * C) := by
    intro R hR
    filter_upwards [hC] with i hi
    have f1 := ae_lt_top (hmeas (κ i)) (hi.trans_lt hCt.lt_top).ne
    have f2 := ae_lt_top (hmeas κ₀) (hC0.trans_lt hCt.lt_top).ne
    calc _ ≤ ∫⁻ ω, (ENNReal.ofReal R⁻¹ * ∫⁻ x, ENNReal.ofReal (G x ^ 2) ∂(κ i ω) +
          (‖∫ x, clip R G x ∂(κ i ω) - ∫ x, clip R G x ∂(κ₀ ω)‖ₑ +
            ENNReal.ofReal R⁻¹ * ∫⁻ x, ENNReal.ofReal (G x ^ 2) ∂(κ₀ ω))) ∂P := by
          refine lintegral_mono_ae ?_
          filter_upwards [f1, f2] with ω h1 h2
          have e : ∫ x, G x ∂(κ i ω) - ∫ x, G x ∂(κ₀ ω) = (∫ x, G x ∂(κ i ω) - ∫ x, clip R G x ∂(κ i ω)) +
              ((∫ x, clip R G x ∂(κ i ω) - ∫ x, clip R G x ∂(κ₀ ω)) -
                (∫ x, G x ∂(κ₀ ω) - ∫ x, clip R G x ∂(κ₀ ω))) := by ring
          rw [e]
          refine (enorm_add_le _ _).trans (add_le_add (clip_err hG hR h1) ?_)
          exact enorm_sub_le.trans (by gcongr; exact clip_err hG hR h2)
      _ ≤ _ := by
          rw [lintegral_add_left ((hmeas (κ i)).const_mul _), lintegral_add_right _ ((hmeas κ₀).const_mul _),
            lintegral_const_mul _ (hmeas _), lintegral_const_mul _ (hmeas _)]
          gcongr
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  have hlim : Tendsto (fun R : ℝ => ENNReal.ofReal R⁻¹ * C) atTop (𝓝 0) := by
    have h1 := ENNReal.tendsto_ofReal (tendsto_inv_atTop_zero (𝕜 := ℝ))
    rw [ENNReal.ofReal_zero] at h1
    simpa using ENNReal.Tendsto.mul_const h1 (Or.inr hCt)
  have hε3 : 0 < ε / 3 := ENNReal.div_pos hε.ne' (by norm_num)
  obtain ⟨R, hR, hR0⟩ := ((ENNReal.tendsto_nhds_zero.1 hlim _ hε3).and (eventually_gt_atTop 0)).exists
  filter_upwards [key R hR0, ENNReal.tendsto_nhds_zero.1
    (h _ (cont_clip hG) R (abs_clip_le hR0.le G)) _ hε3] with i h1 h2
  calc _ ≤ _ := h1
    _ ≤ ε / 3 + (ε / 3 + ε / 3) := by gcongr
    _ = ε := by rw [← add_assoc]; exact ENNReal.add_thirds ε

end Abstract

/-! ### The position of the packet -/

attribute [local irreducible] filt vectorMeasure evol timePhase

variable {σ : ℝ}

/-- `|x|²` on the lattice. -/
def siteSq (x : Site3D) : ℝ := ∑ i, (x i : ℝ) ^ 2

/-- **Uniform fourth moment** of the position of `exp(-iTH) F(H) v`, in mean. -/
def FourthMoment (σ : ℝ) (F : ℝ → ℝ) (v : Hilb3D) : Prop :=
  ∃ C : ℝ, ∀ᶠ T : ℝ in atTop, ∫⁻ ω, ∑' x, ENNReal.ofReal (‖evol σ ω T (filt σ F v ω) x‖ ^ 2 * siteSq x ^ 2)
    ∂bernoulliMeasure3D ≤ ENNReal.ofReal (C * T ^ 2)

lemma nsq_spos {T : ℝ} (hT : 0 < T) (x : Site3D) : nsq (spos T x) = T⁻¹ * siteSq x := by
  simp only [nsq, spos, siteSq, mul_pow, inv_pow, Real.sq_sqrt hT.le, Finset.mul_sum]

lemma cont_nsq : Continuous nsq := by unfold nsq; fun_prop

lemma lintegral_posK {φ : Config3D → Hilb3D} (hφ : Continuous φ) (T : ℝ) (ω : Config3D) {g : R3 → ℝ}
    (hg : Measurable g) : ∫⁻ x, ENNReal.ofReal (g x) ∂(posK σ hφ T ω) =
      ∑' x, ENNReal.ofReal (‖evol σ ω T (φ ω) x‖ ^ 2 * g (spos T x)) := by
  change ∫⁻ x, _ ∂(Measure.sum _) = _
  rw [lintegral_sum_measure]
  refine tsum_congr fun x => ?_
  rw [lintegral_smul_measure, lintegral_dirac' _ hg.ennreal_ofReal, smul_eq_mul, ENNReal.ofReal_mul (sq_nonneg _)]

lemma integral_posK' {φ : Config3D → Hilb3D} (hφ : Continuous φ) (T : ℝ) (ω : Config3D) {g : R3 → ℝ}
    (hi : Integrable g (posK σ hφ T ω)) :
    ∫ x, g x ∂(posK σ hφ T ω) = ∑' x, ‖evol σ ω T (φ ω) x‖ ^ 2 * g (spos T x) := by
  change Integrable g (Measure.sum _) at hi
  change ∫ x, g x ∂(Measure.sum _) = _
  rw [integral_sum_measure hi]
  refine tsum_congr fun x => ?_
  rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (sq_nonneg _), smul_eq_mul]

/-- **Tests of quadratic growth.** For continuous `G` with `|G| ≤ K (1 + |y|²)`: convergence in mean, and `G²` is
integrable for the limit. -/
theorem growth_limit {a b : ℝ} {D : ℝ → ℝ} (hD0 : ∀ E, 0 ≤ D E) (hD : Measurable D) (hW : WeakAbel σ a b D)
    {F : ℝ → ℝ} (hF : Filt F) (hs : tsupport F ⊆ Ioo a b) {v : Hilb3D} (hv : v ∈ FinSupp)
    (h4 : FourthMoment σ F v) {G : R3 → ℝ} (hG : Continuous G) {K : ℝ} (hK : ∀ y, |G y| ≤ K * (1 + nsq y)) :
    Tendsto (fun T : ℝ => ∫⁻ ω, ‖∑' x, ‖evol σ ω T (filt σ F v ω) x‖ ^ 2 * G (spos T x) -
        limInt σ D ω (filt σ F v ω) G‖ₑ ∂bernoulliMeasure3D) atTop (𝓝 0) ∧
      ∫⁻ ω, ∫⁻ y, ENNReal.ofReal (G y ^ 2) ∂(((vectorMeasure σ ω (filt σ F v ω)).prod gamma3).map
        fun p : ℝ × R3 => √(2 * D p.1) • p.2) ∂bernoulliMeasure3D < ∞ := by
  obtain ⟨C, hC0, hC⟩ := exists_filt_bound (σ := σ) hF v
  have hφ := continuous_filt (σ := σ) hF.cont v
  have fin1 : ∀ T ω, IsFiniteMeasure (posK σ hφ T ω) := fun T ω => ⟨by rw [posK_univ]; exact ENNReal.ofReal_lt_top⟩
  have fin2 : ∀ ω, IsFiniteMeasure (limK σ D _ hφ.measurable ω) := fun ω =>
    ⟨by rw [limK_univ hD hφ.measurable hC]; exact ENNReal.ofReal_lt_top⟩
  have h : ∀ Φ : R3 → ℝ, Continuous Φ → ∀ B : ℝ, (∀ x, |Φ x| ≤ B) →
      Tendsto (fun T => ∫⁻ ω, ‖∫ x, Φ x ∂(posK σ hφ T ω) - ∫ x, Φ x ∂(limK σ D _ hφ.measurable ω)‖ₑ
        ∂bernoulliMeasure3D) atTop (𝓝 0) := by
    intro Φ hΦ B hB
    refine (filt_limit hD0 hD hW hF hs hv hΦ hB).congr fun T => lintegral_congr fun ω => ?_
    rw [integral_posK hφ T ω hΦ hB, integral_limK hD hφ.measurable hC ω hΦ hB]
    rfl
  obtain ⟨C4, h4⟩ := h4
  have hsq : ∀ y, G y ^ 2 ≤ 2 * K ^ 2 + 2 * K ^ 2 * nsq y ^ 2 := fun y => by
    have h1 := pow_le_pow_left₀ (abs_nonneg _) (hK y) 2
    rw [sq_abs, mul_pow] at h1
    nlinarith [mul_nonneg (sq_nonneg K) (sq_nonneg (1 - nsq y))]
  have hb : ∀ᶠ T in atTop, ∫⁻ ω, ∫⁻ x, ENNReal.ofReal (G x ^ 2) ∂(posK σ hφ T ω) ∂bernoulliMeasure3D ≤
      ENNReal.ofReal (2 * K ^ 2 * C ^ 2) + ENNReal.ofReal (2 * K ^ 2) * ENNReal.ofReal C4 := by
    filter_upwards [h4, eventually_gt_atTop 0] with T h1 hT
    have hq : ∀ ω, ∫⁻ x, ENNReal.ofReal (G x ^ 2) ∂(posK σ hφ T ω) ≤ ENNReal.ofReal (2 * K ^ 2 * C ^ 2) +
        ENNReal.ofReal (2 * K ^ 2) * (ENNReal.ofReal (T ^ 2)⁻¹ *
          ∑' x, ENNReal.ofReal (‖evol σ ω T (filt σ F v ω) x‖ ^ 2 * siteSq x ^ 2)) := by
      intro ω
      calc _ ≤ ∫⁻ x, (ENNReal.ofReal (2 * K ^ 2) + ENNReal.ofReal (2 * K ^ 2) * ENNReal.ofReal (nsq x ^ 2))
            ∂(posK σ hφ T ω) := lintegral_mono fun x => by
              rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
              exact ENNReal.ofReal_le_ofReal (hsq x)
        _ = ENNReal.ofReal (2 * K ^ 2) * ENNReal.ofReal (‖filt σ F v ω‖ ^ 2) + ENNReal.ofReal (2 * K ^ 2) *
              ∑' x, ENNReal.ofReal (‖evol σ ω T (filt σ F v ω) x‖ ^ 2 * nsq (spos T x) ^ 2) := by
            rw [lintegral_add_left measurable_const, lintegral_const, posK_univ,
              lintegral_const_mul _ (meas_sq cont_nsq),
              lintegral_posK hφ T ω (g := fun x => nsq x ^ 2) (cont_nsq.pow 2).measurable]
        _ ≤ _ := by
            refine add_le_add ?_ ?_
            · rw [← ENNReal.ofReal_mul (by positivity)]
              exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
                (pow_le_pow_left₀ (norm_nonneg _) (hC ω) 2) (by positivity))
            · gcongr
              rw [← ENNReal.tsum_mul_left]
              refine ENNReal.tsum_le_tsum fun x => ?_
              rw [← ENNReal.ofReal_mul (by positivity), nsq_spos hT]
              refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
              rw [mul_pow, inv_pow]; ring
    calc _ ≤ _ := lintegral_mono hq
      _ ≤ ENNReal.ofReal (2 * K ^ 2 * C ^ 2) + ENNReal.ofReal (2 * K ^ 2) * (ENNReal.ofReal (T ^ 2)⁻¹ *
          ENNReal.ofReal (C4 * T ^ 2)) := by
          rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          gcongr
      _ = _ := by
          rw [← ENNReal.ofReal_mul (p := (T ^ 2)⁻¹) (by positivity)]
          congr 3
          have := hT.ne'; field_simp
  have hCt : ENNReal.ofReal (2 * K ^ 2 * C ^ 2) + ENNReal.ofReal (2 * K ^ 2) * ENNReal.ofReal C4 ≠ ∞ := by finiteness
  have r1 := tendsto_of_sq_bound hG h hCt hb
  have r2 := (sq_bound_limit hG h hb).trans_lt hCt.lt_top
  have f2 := ae_lt_top ((meas_sq hG).lintegral_kernel) r2.ne
  constructor
  · refine r1.congr' ?_
    filter_upwards [hb] with T h1
    have f1 := ae_lt_top ((meas_sq hG).lintegral_kernel) (h1.trans_lt hCt.lt_top).ne
    refine lintegral_congr_ae ?_
    filter_upwards [f1, f2] with ω g1 g2
    rw [integral_posK' hφ T ω (integrable_of_sq hG g1)]
    have hi := integrable_of_sq hG g2
    rw [limK_apply hD hφ.measurable hC] at hi ⊢
    have hi' : Integrable (fun p : ℝ × R3 => G (√(2 * D p.1) • p.2))
        ((vectorMeasure σ ω (filt σ F v ω)).prod gamma3) :=
      (integrable_map_measure hG.aestronglyMeasurable (meas_scale hD).aemeasurable).1 hi
    have e := integral_prod _ hi'
    rw [integral_map (meas_scale hD).aemeasurable hG.aestronglyMeasurable, e]
    rfl
  · refine lt_of_eq_of_lt (lintegral_congr fun ω => ?_) r2
    rw [limK_apply hD hφ.measurable hC]

lemma integral_nsq_gamma3 (c : ℝ) : ∫ z, nsq (c • z) ∂gamma3 = 3 * c ^ 2 := by
  have hp := fun i : Fin 3 => measurePreserving_eval (fun _ : Fin 3 => gaussianReal 0 1) i
  have hL : MemLp (fun x : ℝ => x) 2 (gaussianReal 0 1) := memLp_id_gaussianReal 2
  have h1 : ∀ i : Fin 3, Integrable (fun z : R3 => z i ^ 2) gamma3 := fun i =>
    (hp i).integrable_comp_of_integrable hL.integrable_sq
  have h0 : ∫ x : ℝ, x ^ 2 ∂(gaussianReal 0 1) = 1 := by
    have e := variance_of_integral_eq_zero (μ := gaussianReal 0 1) (X := fun x : ℝ => x) aemeasurable_id
      integral_id_gaussianReal
    have e2 : Var[fun x : ℝ => x; gaussianReal 0 1] = ((1 : ℝ≥0) : ℝ) := variance_fun_id_gaussianReal
    rw [e2] at e
    simpa using e.symm
  have h2 : ∀ i : Fin 3, ∫ z : R3, z i ^ 2 ∂gamma3 = 1 := fun i => by
    rw [← h0, ← (hp i).map_eq, integral_map (hp i).measurable.aemeasurable (by fun_prop)]
    rfl
  simp only [nsq_smul]
  rw [integral_const_mul]
  unfold nsq
  rw [integral_finsetSum _ fun i _ => h1 i]
  simp only [h2]
  simp; ring

/-- **The mean square displacement at fixed disorder.** Hypotheses: the weak Abel profile on `(a, b)` and the uniform
fourth moment. Then `T⁻¹ ∑ₓ |x|² |(e^{-iTH} F(H) v)(x)|²` converges to `6 ∫ D dμ` in mean over the potential, and the
limit is finite in mean. -/
theorem msd_limit {a b : ℝ} {D : ℝ → ℝ} (hD0 : ∀ E, 0 ≤ D E) (hD : Measurable D) (hW : WeakAbel σ a b D)
    {F : ℝ → ℝ} (hF : Filt F) (hs : tsupport F ⊆ Ioo a b) {v : Hilb3D} (hv : v ∈ FinSupp)
    (h4 : FourthMoment σ F v) :
    Tendsto (fun T : ℝ => ∫⁻ ω, ‖T⁻¹ * ∑' x, ‖evol σ ω T (filt σ F v ω) x‖ ^ 2 * siteSq x -
        6 * ∫ E, D E ∂(vectorMeasure σ ω (filt σ F v ω))‖ₑ ∂bernoulliMeasure3D) atTop (𝓝 0) := by
  have h := (growth_limit hD0 hD hW hF hs hv h4 cont_nsq (K := 1) fun y => by
    rw [abs_of_nonneg (nsq_nonneg y)]; linarith).1
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with T hT
  refine lintegral_congr fun ω => ?_
  congr 2
  · rw [← tsum_mul_left]
    refine tsum_congr fun x => ?_
    rw [nsq_spos hT]; ring
  · unfold limInt
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun E => ?_)
    simp only
    rw [integral_nsq_gamma3, Real.sq_sqrt (by have := hD0 E; positivity)]; ring

end

end Anderson3D.Diffu
