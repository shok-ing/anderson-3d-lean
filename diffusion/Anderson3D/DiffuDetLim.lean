import Anderson3D.DiffuMean

set_option linter.unusedSectionVars false

/-!
# Diffusion, analytic part: deterministic limits of functions of the energy

`det_le`: a bound in first mean for a function of the energy alone is a bound of its integral over the window.
`exists_det`: a quantity that is close in first mean to functions of the energy has a deterministic limit.
`kap_meas`: the frozen coefficient is a measurable function of the energy.
-/

namespace Anderson3D.Diffu

open MeasureTheory Set Filter Topology ProbabilityTheory Anderson3D AndersonTools Anderson3D.Operator TrialUpdates
open scoped BigOperators ENNReal

noncomputable section

namespace RunData

variable {σ u v : ℝ} {R : RunData σ u v}

lemma S_compl_lim (hB : R.Basic) : Tendsto (fun n => R.Q (R.S n)ᶜ) atTop (𝓝 0) := by
  have := hB.prob
  have := Q_fin hB
  have h1 : Tendsto (fun n => R.Q ({z | z.1 ∉ R.Bad n} \ R.S n)) atTop (𝓝 0) := by
    have h2 : Tendsto (fun n => ENNReal.ofReal (R.T n)) atTop (𝓝 0) := by
      have := ENNReal.tendsto_ofReal hB.T_lim; rwa [ENNReal.ofReal_zero] at this
    have h3 := ENNReal.Tendsto.mul hB.S_lim (Or.inr ENNReal.zero_ne_top) h2 (Or.inr ENNReal.zero_ne_top)
    rw [mul_zero] at h3
    refine h3.congr fun n => ?_
    exact ENNReal.div_mul_cancel (ENNReal.ofReal_pos.2 (hB.t_pos n _)).ne' ENNReal.ofReal_ne_top
  have h2 : Tendsto (fun n => R.P (R.Bad n) * ENNReal.ofReal R.ℓ) atTop (𝓝 0) := by
    have := ENNReal.Tendsto.mul_const (b := ENNReal.ofReal R.ℓ) hB.Bad_lim (Or.inr ENNReal.ofReal_ne_top)
    rwa [zero_mul] at this
  have h3 := h1.add h2
  rw [add_zero] at h3
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h3 (fun _ => zero_le) fun n => ?_
  have e : (R.S n)ᶜ ⊆ ({z | z.1 ∉ R.Bad n} \ R.S n) ∪ (R.Bad n ×ˢ univ) := fun z hz => by
    by_cases hb : z.1 ∈ R.Bad n
    · exact Or.inr ⟨hb, mem_univ _⟩
    · exact Or.inl ⟨hb, hz⟩
  refine (measure_mono e).trans ((measure_union_le _ _).trans (add_le_add le_rfl (le_of_eq ?_)))
  rw [Q, Measure.prod_prod]
  congr 1
  have := Q_univ hB
  rwa [Q, ← univ_prod_univ, Measure.prod_prod, measure_univ, one_mul] at this

/-- Integral over the window. -/
def win (_R : RunData σ u v) (g : ℝ → ℝ) : ℝ≥0∞ := ∫⁻ E in Ioo u v, ENNReal.ofReal (g E)

lemma win_eq (hB : R.Basic) {g : ℝ → ℝ} (hg : Measurable g) : R.win g = ∫⁻ z, ENNReal.ofReal (g z.2) ∂R.Q := by
  have := hB.prob
  have h1 : Measurable fun z : R.Ω × ℝ => ENNReal.ofReal (g z.2) := (hg.comp measurable_snd).ennreal_ofReal
  rw [Q, lintegral_prod _ h1.aemeasurable]
  simp [win]

/-- A bound in first mean gives a bound of the integral. -/
lemma det_le (hB : R.Basic) {g : ℝ → ℝ} (hg : Measurable g) {B a : ℝ} (hb : ∀ E, g E ≤ B)
    (h : ∃ᶠ n in atTop, R.MeanLe n (fun _ E => g E) a) : R.win g ≤ ENNReal.ofReal a := by
  have := Q_fin hB
  rw [win_eq hB hg]
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  have h1 : Tendsto (fun n => ENNReal.ofReal B * R.Q (R.S n)ᶜ) atTop (𝓝 0) := by
    have := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal B) (S_compl_lim hB) (Or.inr ENNReal.ofReal_ne_top)
    rwa [mul_zero] at this
  obtain ⟨n, ⟨F, a1, a2, a3, a4⟩, h3⟩ := (h.and_eventually (h1.eventually (ge_mem_nhds (ENNReal.coe_pos.2 hε)))).exists
  rw [← lintegral_add_compl _ (hB.S_meas n)]
  refine add_le_add ?_ ?_
  · refine le_trans ?_ ((setLIntegral_le_lintegral (R.S n) _).trans a4)
    exact setLIntegral_mono' (hB.S_meas n) fun z hz => ENNReal.ofReal_le_ofReal (a3 z hz)
  · refine le_trans ?_ h3
    rw [← setLIntegral_const]
    exact lintegral_mono fun z => ENNReal.ofReal_le_ofReal (hb _)

/-- The converse bound. -/
lemma meanLe_det (hB : R.Basic) (n : ℕ) {g : ℝ → ℝ} (hg : Measurable g) (h0 : ∀ E, 0 ≤ g E) {a : ℝ} (h : R.win g ≤ ENNReal.ofReal a) :
    R.MeanLe n (fun _ E => g E) a := ⟨fun z => g z.2, hg.comp measurable_snd, fun z => h0 _, fun _ _ => le_rfl, by rwa [← win_eq hB hg]⟩

/-- A function of the energy that is small in first mean vanishes almost everywhere on the window. -/
lemma ae_zero (hB : R.Basic) {g : ℝ → ℝ} (hg : Measurable g) (h0 : ∀ E, 0 ≤ g E) {B : ℝ} (hb : ∀ E, g E ≤ B)
    (h : R.Neg0 fun _ _ E => g E) : ∀ᵐ E ∂(volume.restrict (Ioo u v)), g E = 0 := by
  have h1 : R.win g = 0 := by
    refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_) zero_le
    rw [zero_add]
    have := det_le hB hg hb (h ε (by exact_mod_cast hε)).frequently
    rwa [ENNReal.ofReal_coe_nnreal] at this
  rw [win, lintegral_eq_zero_iff hg.ennreal_ofReal] at h1
  filter_upwards [h1] with E hE
  exact le_antisymm (ENNReal.ofReal_eq_zero.1 hE) (h0 E)

/-- **Statements about almost every energy from the ultrafilter picture.** -/
lemma ae_of_ultra (hB : R.Basic) {δ : ℕ → ℝ} (hP : R.Prefix δ) {A : Set ℝ} (hA : MeasurableSet A)
    (H : ∀ z : R.Ω × ℝ, z.2 ∈ Ioo u v → ∀ 𝒰 : Ultrafilter ℕ, (𝒰 : Filter ℕ) ≤ atTop → (∀ᶠ n in 𝒰, z ∈ R.S n) →
      EnvSeq (R.law z.2) 𝒰 R.L (fun n => R.X n z.1 z.2) → z.2 ∈ A) : ∀ᵐ E ∂(volume.restrict (Ioo u v)), E ∈ A := by
  classical
  have h1 := ae_zero hB (g := Aᶜ.indicator fun _ => 1) (measurable_const.indicator hA.compl) (fun E => indicator_nonneg (fun _ _ => zero_le_one) E)
    (B := 1) (fun E => indicator_le_self' (fun _ _ => zero_le_one) E) fun ε hε => by
      have := mean_of_ultra hB hP (h := fun _ z => Aᶜ.indicator (fun _ => (1 : ℝ)) z.2) (B := 1) (a := 0)
        (fun _ => (measurable_const.indicator hA.compl).comp measurable_snd) le_rfl
        (fun _ z _ => indicator_le_self' (fun _ _ => zero_le_one) z.2) (fun z hz 𝒰 h𝒰 hS hX => ?_) hε
      · simpa using this
      · refine Eventually.of_forall fun n => ?_
        rw [indicator_of_notMem (by simpa using H z hz 𝒰 h𝒰 hS hX)]
  filter_upwards [h1] with E hE
  by_contra hcon
  rw [indicator_of_mem (by simpa using hcon)] at hE
  exact one_ne_zero hE

lemma win_mono {f g : ℝ → ℝ} (h : ∀ E, f E ≤ g E) : R.win f ≤ R.win g := lintegral_mono fun E => ENNReal.ofReal_le_ofReal (h E)

lemma win_add {f g : ℝ → ℝ} (hf : Measurable f) (h0 : ∀ E, 0 ≤ f E) (h1 : ∀ E, 0 ≤ g E) : R.win (fun E => f E + g E) = R.win f + R.win g := by
  simp only [win, ENNReal.ofReal_add (h0 _) (h1 _)]
  exact lintegral_add_left hf.ennreal_ofReal _

/-- **Deterministic limits.** -/
theorem exists_det (hB : R.Basic) {y : ℕ → ℝ → ℝ} (hy : ∀ s, Measurable (y s)) {B : ℝ} (hb : ∀ s E, |y s E| ≤ B)
    {r : ℕ → R.Ω → ℝ → ℝ} (h : R.Van fun s n ω E => |r n ω E - y s E|) :
    ∃ Y : ℝ → ℝ, Measurable Y ∧ (∀ E, |Y E| ≤ B) ∧ R.Neg0 (fun n ω E => |r n ω E - Y E|) ∧
      ∀ ε > 0, ∀ᶠ s in atTop, R.win (fun E => |y s E - Y E|) ≤ ENNReal.ofReal ε := by
  set μ := volume.restrict (Ioo u v)
  have hBn : 0 ≤ B := (abs_nonneg _).trans (hb 0 0)
  have hint : ∀ s, Integrable (y s) μ := fun s => Integrable.of_bound (hy s).aestronglyMeasurable B (Eventually.of_forall (hb s))
  have hmd : ∀ s s', Measurable fun E => |y s E - y s' E| := fun s s' => ((hy s).sub (hy s')).abs
  have hclose : ∀ ε > 0, ∀ᶠ s in atTop, ∀ᶠ s' in atTop, R.win (fun E => |y s E - y s' E|) ≤ ENNReal.ofReal ε := fun ε hε => by
    filter_upwards [h (ε / 2) (by positivity)] with s hs
    filter_upwards [h (ε / 2) (by positivity)] with s' hs'
    refine det_le hB (hmd s s') (B := 2 * B) (fun E => (abs_sub _ _).trans (by linarith [hb s E, hb s' E])) (Eventually.frequently ?_)
    filter_upwards [hs, hs'] with n h1 h2
    refine (h1.add h2 (by positivity) (by positivity)).mono (fun z _ => ?_) (by linarith)
    have := abs_sub_le (y s z.2) (r n z.1 z.2) (y s' z.2)
    rw [abs_sub_comm (y s z.2) (r n z.1 z.2)] at this
    exact this
  have hed : ∀ s s', edist ((hint s).toL1 (y s)) ((hint s').toL1 (y s')) = R.win fun E => |y s E - y s' E| := fun s s' => by
    rw [Integrable.edist_toL1_toL1, win]
    refine lintegral_congr fun E => ?_
    rw [edist_dist, Real.dist_eq]
  have hcau : CauchySeq fun s => (hint s).toL1 (y s) := by
    refine EMetric.cauchySeq_iff'.2 fun ε hε => ?_
    obtain ⟨ε', h1, h2⟩ : ∃ ε' : ℝ, 0 < ε' ∧ ENNReal.ofReal ε' < ε := by
      obtain ⟨q, hq1, hq2⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hε
      exact ⟨q, by exact_mod_cast hq1, by rwa [ENNReal.ofReal_coe_nnreal]⟩
    obtain ⟨N0, hN0⟩ := (hclose (ε' / 2) (by positivity)).exists
    obtain ⟨N, hN⟩ := eventually_atTop.1 hN0
    refine ⟨N, fun n hn => ?_⟩
    refine lt_of_le_of_lt ((edist_triangle_left _ _ ((hint N0).toL1 (y N0))).trans ?_) h2
    rw [hed, hed]
    refine (add_le_add (hN n hn) (hN N le_rfl)).trans (le_of_eq ?_)
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring
  obtain ⟨f, hf⟩ := cauchySeq_tendsto_of_complete hcau
  have hfm : Measurable (f : ℝ → ℝ) := (Lp.stronglyMeasurable f).measurable
  set Y : ℝ → ℝ := fun E => max (-B) (min B (f E)) with hY
  have hYm : Measurable Y := measurable_const.max (measurable_const.min hfm)
  have hYb : ∀ E, |Y E| ≤ B := fun E => abs_le.2 ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  have hcl : ∀ s E, |y s E - Y E| ≤ |y s E - f E| := fun s E => by
    obtain ⟨h1, h2⟩ := abs_le.1 (hb s E)
    rw [hY]
    dsimp only
    rcases le_total B (f E) with h3 | h3
    · rw [min_eq_left h3, max_eq_right (by linarith), abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith
    · rw [min_eq_right h3]
      rcases le_total (-B) (f E) with h4 | h4
      · rw [max_eq_right h4]
      · rw [max_eq_left h4, abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith
  have hlim : ∀ ε > 0, ∀ᶠ s in atTop, R.win (fun E => |y s E - Y E|) ≤ ENNReal.ofReal ε := fun ε hε => by
    have h1 := (EMetric.tendsto_nhds.1 hf) (ENNReal.ofReal ε) (ENNReal.ofReal_pos.2 hε)
    filter_upwards [h1] with s hs
    refine le_trans ?_ hs.le
    refine (win_mono (hcl s)).trans (le_of_eq ?_)
    rw [Lp.edist_def, eLpNorm_one_eq_lintegral_enorm ((Lp.aestronglyMeasurable _).sub (Lp.aestronglyMeasurable _)), win]
    refine lintegral_congr_ae ?_
    filter_upwards [(hint s).coeFn_toL1] with E hE
    rw [Pi.sub_apply, hE, Real.enorm_eq_ofReal_abs]
  refine ⟨Y, hYm, hYb, fun ε hε => ?_, hlim⟩
  obtain ⟨s, h1, h2⟩ := ((h (ε / 2) (by positivity)).and (hlim (ε / 2) (by positivity))).exists
  filter_upwards [h1] with n h3
  refine (h3.add (meanLe_det hB n ((hy s).sub hYm).abs (fun _ => abs_nonneg _) h2) (by positivity) (by positivity)).mono (fun z _ => ?_) (by linarith)
  exact abs_sub_le _ _ _

end RunData

/-! ### Measurability of the frozen coefficient -/

section

variable {Env : Type*} [TopologicalSpace Env] [CompactSpace Env] [T2Space Env] [SecondCountableTopology Env] [MeasurableSpace Env] [BorelSpace Env]
  [AddAction Site3D Env] [ContinuousConstVAdd Site3D Env]

/-- Energy density of a corrector. -/
def QF (F : Finset Site3D) (c : Site3D → C(Env, ℝ)) (k : Fin 3 → ℝ) (φ : C(Env, ℂ)) : C(Env, ℝ) :=
  ∑ u ∈ F, nsqC (rmul (wt c u) (qC k φ u))

lemma int_QF {μ : Measure Env} [IsFiniteMeasure μ] (hμ : ErgodicLaw μ) (F : Finset Site3D) (c : Site3D → C(Env, ℝ)) (k : Fin 3 → ℝ) (φ : C(Env, ℂ)) :
    ∫ y, QF F c k φ y ∂μ = ‖Kv μ F c k + gF hμ F c (tL μ φ)‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  have h1 : ∀ u : F, ‖(Kv μ F c k + gF hμ F c (tL μ φ)) u‖ ^ 2 = ∫ y, nsqC (rmul (wt c u) (qC k φ u)) y ∂μ := fun u => by
    rw [field_apply, norm_tL_sq]; rfl
  simp only [h1]
  rw [Finset.sum_coe_sort F fun u => ∫ y, nsqC (rmul (wt c u) (qC k φ u)) y ∂μ, ← integral_finsetSum]
  · refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp only [QF, ContinuousMap.coe_sum, Finset.sum_apply]
  · intro u _
    exact (nsqC (rmul (wt c u) (qC k φ u))).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

lemma kap_eq_iInf {μ : Measure Env} [IsFiniteMeasure μ] (hμ : ErgodicLaw μ) (F : Finset Site3D) (c : Site3D → C(Env, ℝ)) (k : Fin 3 → ℝ) :
    kap hμ F c k = ⨅ i, ∫ y, QF F c k (TopologicalSpace.denseSeq C(Env, ℂ) i) y ∂μ := by
  have hge : ∀ φ, kap hμ F c k ≤ ∫ y, QF F c k φ y ∂μ := fun φ => by
    rw [int_QF hμ, field_norm_sq]; exact le_add_of_nonneg_right (sq_nonneg _)
  have hbd : BddBelow (range fun i => ∫ y, QF F c k (TopologicalSpace.denseSeq C(Env, ℂ) i) y ∂μ) := ⟨kap hμ F c k, by rintro _ ⟨i, rfl⟩; exact hge _⟩
  refine le_antisymm (le_ciInf fun i => hge _) (le_of_forall_pos_lt_add fun ε hε => ?_)
  obtain ⟨φ, hφ⟩ := exists_corrector hμ F c k (Real.sqrt_pos.2 hε)
  have h1 : ‖Kv μ F c k + gF hμ F c (tL μ φ)‖ ^ 2 < kap hμ F c k + ε := by
    rw [field_norm_sq]
    have := pow_lt_pow_left₀ hφ (norm_nonneg _) two_ne_zero
    rw [Real.sq_sqrt hε.le] at this
    exact add_lt_add_right this _
  have hcont : Continuous fun φ : C(Env, ℂ) => ‖Kv μ F c k + gF hμ F c (tL μ φ)‖ ^ 2 :=
    ((continuous_const.add ((gF hμ F c).continuous.comp (tL μ).continuous)).norm).pow 2
  obtain ⟨i, hi⟩ := (TopologicalSpace.denseRange_denseSeq C(Env, ℂ)).exists_mem_open (hcont.isOpen_preimage _ isOpen_Iio) ⟨φ, h1⟩
  refine lt_of_le_of_lt (ciInf_le hbd i) ?_
  rw [int_QF hμ]; exact hi

end

namespace RunData

variable {σ u v : ℝ} {R : RunData σ u v}

open Classical in
/-- Frozen coefficient as a function of the energy. -/
def kapE (R : RunData σ u v) (F : Finset Site3D) (c : Site3D → C(R.Env, ℝ)) (k : Fin 3 → ℝ) (E : ℝ) : ℝ :=
  if h : E ∈ Ioo u v ∧ IsMarkovKernel R.law ∧ ErgodicLaw (R.law E) then (have := h.2.1; kap h.2.2 F c k) else 0

lemma kapE_eq {δ : ℕ → ℝ} (hP : R.Prefix δ) [IsMarkovKernel R.law] {E : ℝ} (hE : E ∈ Ioo u v) (hμ : ErgodicLaw (R.law E)) (F : Finset Site3D)
    (c : Site3D → C(R.Env, ℝ)) (k : Fin 3 → ℝ) : R.kapE F c k E = kap hμ F c k := by
  rw [kapE, dite_eq_left ⟨hE, hP.markov, hP.ergodic E hE⟩]

lemma kapE_nonneg (F : Finset Site3D) (c : Site3D → C(R.Env, ℝ)) (k : Fin 3 → ℝ) (E : ℝ) : 0 ≤ R.kapE F c k E := by
  rw [kapE]; split_ifs
  · exact sq_nonneg _
  · exact le_rfl

lemma kapE_meas {δ : ℕ → ℝ} (hP : R.Prefix δ) (F : Finset Site3D) (c : Site3D → C(R.Env, ℝ)) (k : Fin 3 → ℝ) : Measurable (R.kapE F c k) := by
  classical
  have := hP.markov
  have h1 : R.kapE F c k = (Ioo u v).indicator fun E => ⨅ i, ∫ y, QF F c k (TopologicalSpace.denseSeq C(R.Env, ℂ) i) y ∂(R.law E) := by
    funext E
    by_cases hE : E ∈ Ioo u v
    · rw [indicator_of_mem hE, kapE_eq hP hE (hP.ergodic E hE), kap_eq_iInf]
    · rw [indicator_of_notMem hE, kapE, dite_eq_right (fun h => hE h.1)]
  rw [h1]
  refine Measurable.indicator (Measurable.iInf fun i => ?_) measurableSet_Ioo
  exact ((QF F c k _).continuous.measurable.stronglyMeasurable.integral_kernel).measurable

end RunData

end

end Anderson3D.Diffu
