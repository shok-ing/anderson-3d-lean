import Anderson3D.MsdFinalPkt
import Anderson3D.DiffuIso
import Anderson3D.CorollaryMass

/-!
# Final theorem on linear growth, 3: quadratic tests, means, positivity

* `limInt_bil`: the limit of the test `(ℓ·y)(m·y)` is `2 (ℓ·m) ∫ D dμ`.
* `growth_mean`: convergence of the means for tests with `|G y| ≤ K (1 + |y|)^a`, `a < 4`.
* `slope_pos`, `dos_slope_pos`: the limits are strictly positive, for one sample and in mean.
-/

namespace Anderson3D.Diffu

open MeasureTheory Set Filter Topology Anderson3D Anderson3D.Corollary Anderson3D.Operator Anderson3D.VectorSpectral ProbabilityTheory
open scoped InnerProductSpace ENNReal NNReal

noncomputable section

attribute [local irreducible] vectorMeasure evol

variable {σ : ℝ}

/-- `(ℓ·y)(m·y)`. -/
def bil (ℓ m : Fin 3 → ℝ) (y : R3) : ℝ := (∑ i, ℓ i * y i) * ∑ i, m i * y i

lemma cont_bil (ℓ m : Fin 3 → ℝ) : Continuous (bil ℓ m) := by unfold bil; fun_prop

lemma lin_le (ℓ y : Fin 3 → ℝ) : |∑ i, ℓ i * y i| ≤ √(nsq ℓ) * √(nsq y) := by
  rw [← Real.sqrt_mul (nsq_nonneg ℓ)]
  exact Real.abs_le_sqrt (Finset.sum_mul_sq_le_sq_mul_sq _ _ _)

lemma bil_le (ℓ m : Fin 3 → ℝ) (y : R3) : |bil ℓ m y| ≤ √(nsq ℓ) * √(nsq m) * (1 + √(nsq y)) ^ (2 : ℝ) := by
  rw [bil, abs_mul, Real.rpow_two]
  have h1 := mul_le_mul (lin_le ℓ y) (lin_le m y) (abs_nonneg _) (by positivity)
  refine h1.trans ?_
  have h2 : √(nsq y) * √(nsq y) ≤ (1 + √(nsq y)) ^ 2 := by nlinarith [Real.sqrt_nonneg (nsq y)]
  calc _ = √(nsq ℓ) * √(nsq m) * (√(nsq y) * √(nsq y)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h2 (by positivity)

/-- Covariance of the standard Gaussian law. -/
lemma gamma3_cov (i j : Fin 3) : Integrable (fun z : R3 => z i * z j) gamma3 ∧ ∫ z, z i * z j ∂gamma3 = if i = j then 1 else 0 := by
  have hp := fun i : Fin 3 => measurePreserving_eval (fun _ : Fin 3 => gaussianReal 0 1) i
  have hL : MemLp (fun x : ℝ => x) 2 (gaussianReal 0 1) := memLp_id_gaussianReal 2
  have hL2 : ∀ i : Fin 3, MemLp (fun z : R3 => z i) 2 gamma3 := fun i => hL.comp_measurePreserving (hp i)
  refine ⟨(hL2 i).integrable_mul (hL2 j), ?_⟩
  by_cases hij : i = j
  · rw [ite_eq_left hij, ← hij]
    have h0 : ∫ x : ℝ, x ^ 2 ∂(gaussianReal 0 1) = 1 := by
      have e := variance_of_integral_eq_zero (μ := gaussianReal 0 1) (X := fun x : ℝ => x) aemeasurable_id integral_id_gaussianReal
      have e2 : Var[fun x : ℝ => x; gaussianReal 0 1] = ((1 : ℝ≥0) : ℝ) := variance_fun_id_gaussianReal
      rw [e2] at e
      simpa using e.symm
    rw [← h0, ← (hp i).map_eq, integral_map (hp i).measurable.aemeasurable (by fun_prop)]
    exact integral_congr_ae (Eventually.of_forall fun z => (sq _).symm)
  · rw [ite_eq_right hij]
    have h1 := integral_fintype_prod_eq_prod (𝕜 := ℝ) (μ := fun _ : Fin 3 => gaussianReal 0 1)
      (fun (k : Fin 3) (t : ℝ) => if k = i ∨ k = j then t else 1)
    have h2 : ∀ z : Fin 3 → ℝ, (∏ k, if k = i ∨ k = j then z k else 1) = z i * z j := fun z => by
      revert hij
      fin_cases i <;> fin_cases j <;> simp [Fin.prod_univ_three] <;> ring
    simp only [h2] at h1
    rw [gamma3, h1]
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    simp only [true_or, ite_true]
    exact integral_id_gaussianReal

lemma integral_bil (ℓ m : Fin 3 → ℝ) (c : ℝ) : ∫ z, bil ℓ m (c • z) ∂gamma3 = c ^ 2 * ∑ i, ℓ i * m i := by
  have e : ∀ z : R3, bil ℓ m (c • z) = ∑ i, ∑ j, c ^ 2 * (ℓ i * m j) * (z i * z j) := fun z => by
    rw [bil, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp only [Pi.smul_apply, smul_eq_mul]; ring
  simp only [e]
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => (gamma3_cov i j).1.const_mul _, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun j _ => (gamma3_cov i j).1.const_mul _]
  simp only [integral_const_mul, (gamma3_cov _ _).2, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq]; simp

/-- **The limit for quadratic tests.** -/
lemma limInt_bil {D : ℝ → ℝ} (hD0 : ∀ E, 0 ≤ D E) (ω : Config3D) (ψ : Hilb3D) (ℓ m : Fin 3 → ℝ) :
    limInt σ D ω ψ (bil ℓ m) = 2 * (∑ i, ℓ i * m i) * ∫ E, D E ∂(vectorMeasure σ ω ψ) := by
  rw [limInt, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun E => ?_)
  simp only
  rw [integral_bil, Real.sq_sqrt (by have := hD0 E; positivity)]; ring

lemma posInt_bil {T : ℝ} (hT : 0 < T) (ω : Config3D) (ψ : Hilb3D) (ℓ m : Fin 3 → ℝ) :
    posInt σ ω ψ T (bil ℓ m) = T⁻¹ * ∑' x : Site3D, (∑ i, ℓ i * (x i : ℝ)) * (∑ i, m i * (x i : ℝ)) * ‖evol σ ω T ψ x‖ ^ 2 := by
  rw [posInt, ← tsum_mul_left]
  refine tsum_congr fun x => ?_
  have e : ∀ ℓ : Fin 3 → ℝ, ∑ i, ℓ i * spos T x i = (√T)⁻¹ * ∑ i, ℓ i * (x i : ℝ) := fun ℓ => by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
    rw [spos]; ring
  have h : (√T)⁻¹ * (√T)⁻¹ = T⁻¹ := by rw [← mul_inv, Real.mul_self_sqrt hT.le]
  rw [bil, e, e, ← h]; ring

/-! ### Means -/

/-- Mean integrals of a dominated test. -/
lemma integrable_mean {Ω X : Type*} [MeasurableSpace Ω] [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X] {P : Measure Ω}
    [IsFiniteMeasure P] {κ : Kernel Ω X} [∀ ω, IsFiniteMeasure (κ ω)] {G W : X → ℝ} {p M : ℝ}
    (hp : 1 ≤ p) (hGW : ∀ x, |G x| ^ p ≤ W x) (hM : ∀ ω, (κ ω).real univ ≤ M) (h : ∫⁻ ω, ∫⁻ x, ENNReal.ofReal (W x) ∂(κ ω) ∂P < ∞)
    (hm : AEStronglyMeasurable (fun ω => ∫ x, G x ∂(κ ω)) P) : Integrable (fun ω => ∫ x, G x ∂(κ ω)) P := by
  have hW : ∀ x, 0 ≤ W x := fun x => (Real.rpow_nonneg (abs_nonneg _) p).trans (hGW x)
  refine ⟨hm, ?_⟩
  have h1 : ∀ ω, ‖∫ x, G x ∂(κ ω)‖ₑ ≤ ENNReal.ofReal M + ∫⁻ x, ENNReal.ofReal (W x) ∂(κ ω) := fun ω => by
    refine (enorm_integral_le_lintegral_enorm _).trans ?_
    calc _ ≤ ∫⁻ x, (1 + ENNReal.ofReal (W x)) ∂(κ ω) := by
          refine lintegral_mono fun x => ?_
          rw [← ofReal_norm, Real.norm_eq_abs, ← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one (hW x)]
          refine ENNReal.ofReal_le_ofReal ?_
          have := abs_le_split one_pos hp hGW x
          rwa [Real.one_rpow, one_mul] at this
      _ = κ ω univ + _ := by rw [lintegral_add_left measurable_const, lintegral_const, one_mul]
      _ ≤ _ := by
          refine add_le_add ?_ le_rfl
          rw [← ofReal_measureReal]; exact ENNReal.ofReal_le_ofReal (hM ω)
  refine (lintegral_mono h1).trans_lt ?_
  rw [lintegral_add_left measurable_const, lintegral_const]
  exact ENNReal.add_lt_top.2 ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _), h⟩

section

variable {u v : ℝ} {φ : Config3D → Hilb3D} {D : ℝ → ℝ} {B : ℝ}

/-- Measurability of the limit, and integrability at large times. -/
theorem growth_int (hD0 : ∀ E, 0 ≤ D E) (hD : Measurable D) (hW : WeakAbel σ u v D) (hφ : Continuous φ) (hB0 : 0 ≤ B) (hB : ∀ ω, ‖φ ω‖ ≤ B)
    (hr : ∀ ω, φ ω ∈ range (spectralProj σ ω (measurableSet_Ioo (a := u) (b := v)))) (h4 : Mom4 σ φ) {G : R3 → ℝ} (hG : Continuous G)
    {K a : ℝ} (ha : 0 ≤ a) (ha4 : a < 4) (hK : ∀ y, |G y| ≤ K * (1 + √(nsq y)) ^ a) :
    AEStronglyMeasurable (fun ω => limInt σ D ω (φ ω) G) bernoulliMeasure3D ∧
      ∀ᶠ T : ℝ in atTop, Integrable (fun ω => posInt σ ω (φ ω) T G) bernoulliMeasure3D := by
  obtain ⟨p, c, hp, hc, hGW⟩ := growth_wgt ha le_rfl (by linarith) hK
  obtain ⟨C, hCt, hC⟩ := wgt_bound hφ hB h4 hc
  have fin1 : ∀ T ω, IsFiniteMeasure (posK σ hφ T ω) := fun T ω => ⟨by rw [posK_univ]; exact ENNReal.ofReal_lt_top⟩
  have fin2 : ∀ ω, IsFiniteMeasure (limK σ D φ hφ.measurable ω) := fun ω =>
    ⟨by rw [limK_univ hD hφ.measurable hB]; exact ENNReal.ofReal_lt_top⟩
  have m1 : ∀ T ω, (posK σ hφ T ω).real univ ≤ B ^ 2 := fun T ω => by
    rw [measureReal_def, posK_univ, ENNReal.toReal_ofReal (sq_nonneg _)]; exact pow_le_pow_left₀ (norm_nonneg _) (hB ω) 2
  have m2 : ∀ ω, (limK σ D φ hφ.measurable ω).real univ ≤ B ^ 2 := fun ω => by
    rw [measureReal_def, limK_univ hD hφ.measurable hB, ENNReal.toReal_ofReal (sq_nonneg _)]; exact pow_le_pow_left₀ (norm_nonneg _) (hB ω) 2
  have wm := (cont_wgt c).measurable
  have w2 := (weight_limit (cont_wgt c) (wgt_nonneg hc) (fun Φ hΦ K hK => bdd_mean hD0 hD hW hφ hB0 hB hr hΦ hK) hC).trans_lt hCt.lt_top
  have f2 := ae_lt_top (wm.ennreal_ofReal.lintegral_kernel) w2.ne
  constructor
  · refine (integrable_mean hp.le hGW m2 w2
      (hG.stronglyMeasurable.integral_kernel (κ := limK σ D φ hφ.measurable)).aestronglyMeasurable).aestronglyMeasurable.congr ?_
    filter_upwards [f2] with ω g2
    have hi := integrable_of_weight hG hp.le hGW (integrable_weight wm (wgt_nonneg hc) g2)
    rw [limK_apply hD hφ.measurable hB] at hi ⊢
    have hi' : Integrable (fun p : ℝ × R3 => G (√(2 * D p.1) • p.2)) ((vectorMeasure σ ω (φ ω)).prod gamma3) :=
      (integrable_map_measure hG.aestronglyMeasurable (meas_scale hD).aemeasurable).1 hi
    rw [integral_map (meas_scale hD).aemeasurable hG.aestronglyMeasurable, integral_prod _ hi']
    rfl
  · filter_upwards [hC] with T h3
    have w1 := h3.trans_lt hCt.lt_top
    refine (integrable_mean hp.le hGW (m1 T) w1
      (hG.stronglyMeasurable.integral_kernel (κ := posK σ hφ T)).aestronglyMeasurable).congr ?_
    filter_upwards [ae_lt_top (wm.ennreal_ofReal.lintegral_kernel) w1.ne] with ω g1
    exact integral_posK' hφ T ω (integrable_of_weight hG hp.le hGW (integrable_weight wm (wgt_nonneg hc) g1))

/-- **Convergence of the means.** -/
theorem growth_mean (hD0 : ∀ E, 0 ≤ D E) (hD : Measurable D) (hW : WeakAbel σ u v D) (hφ : Continuous φ) (hB0 : 0 ≤ B) (hB : ∀ ω, ‖φ ω‖ ≤ B)
    (hr : ∀ ω, φ ω ∈ range (spectralProj σ ω (measurableSet_Ioo (a := u) (b := v)))) (h4 : Mom4 σ φ) {G : R3 → ℝ} (hG : Continuous G)
    {K a : ℝ} (ha : 0 ≤ a) (ha4 : a < 4) (hK : ∀ y, |G y| ≤ K * (1 + √(nsq y)) ^ a) :
    Tendsto (fun T : ℝ => ∫ ω, posInt σ ω (φ ω) T G ∂bernoulliMeasure3D) atTop (𝓝 (∫ ω, limInt σ D ω (φ ω) G ∂bernoulliMeasure3D)) := by
  have h1 := growth_lq hD0 hD hW hφ hB0 hB hr h4 hG ha le_rfl (by linarith) hK
  simp only [ENNReal.rpow_one] at h1
  obtain ⟨h2, h3⟩ := growth_int hD0 hD hW hφ hB0 hB hr h4 hG ha ha4 hK
  exact tendsto_integral_of_L1 _ h2 h3 h1

/-- Division by a random mass, on the event that it is positive: convergence in probability. -/
theorem div_in_prob {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P] {X : ℝ → Ω → ℝ} {m : Ω → ℝ} (hm : Measurable m)
    (hX : ∀ᶠ T in atTop, AEStronglyMeasurable (X T) P) (h : Tendsto (fun T => ∫⁻ ω, ‖X T ω‖ₑ ∂P) atTop (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun T => P {ω | 0 < m ω ∧ ε ≤ |X T ω| / m ω}) atTop (𝓝 0) := by
  have h0 : Tendsto (fun n : ℕ => P {ω | 0 < m ω ∧ m ω ≤ 1 / ((n : ℝ) + 1)}) atTop (𝓝 0) := by
    have hem : (⋂ n : ℕ, {ω | 0 < m ω ∧ m ω ≤ 1 / ((n : ℝ) + 1)}) = ∅ := by
      ext ω
      simp only [mem_iInter, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_forall]
      by_cases hω : 0 < m ω
      · obtain ⟨n, hn⟩ := exists_nat_one_div_lt hω
        exact ⟨n, fun h => absurd h.2 (not_le.2 hn)⟩
      · exact ⟨0, fun h => hω h.1⟩
    have := tendsto_measure_iInter_atTop (μ := P) (s := fun n : ℕ => {ω | 0 < m ω ∧ m ω ≤ 1 / ((n : ℝ) + 1)})
      (fun n => ((measurableSet_lt measurable_const hm).inter (measurableSet_le hm measurable_const)).nullMeasurableSet)
      (fun i j hij ω hω => ⟨hω.1, hω.2.trans (one_div_le_one_div_of_le (by positivity) (by have : (i : ℝ) ≤ j := Nat.cast_le.2 hij; linarith))⟩)
      ⟨0, measure_ne_top _ _⟩
    rwa [hem, measure_empty] at this
  rw [ENNReal.tendsto_nhds_zero]
  intro δ hδ
  have hδ2 : 0 < δ / 2 := ENNReal.half_pos hδ.ne'
  obtain ⟨n, hn⟩ := (ENNReal.tendsto_nhds_zero.1 h0 _ hδ2).exists
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = ε * (1 / ((n : ℝ) + 1)) := ⟨_, rfl⟩
  have hr0 : 0 < r := by rw [hr]; positivity
  have h1 : Tendsto (fun T => (∫⁻ ω, ‖X T ω‖ₑ ∂P) / ENNReal.ofReal r) atTop (𝓝 0) := by
    have := ENNReal.Tendsto.div_const h (Or.inr (ENNReal.ofReal_pos.2 hr0).ne')
    rwa [ENNReal.zero_div] at this
  filter_upwards [hX, ENNReal.tendsto_nhds_zero.1 h1 _ hδ2] with T a1 a2
  calc _ ≤ P ({ω | 0 < m ω ∧ m ω ≤ 1 / ((n : ℝ) + 1)} ∪ {ω | ENNReal.ofReal r ≤ ‖X T ω‖ₑ}) := by
        refine measure_mono fun ω hω => ?_
        rcases le_total (m ω) (1 / ((n : ℝ) + 1)) with hc | hc
        · exact Or.inl ⟨hω.1, hc⟩
        · refine Or.inr ?_
          rw [mem_ofPred_eq, ← ofReal_norm, Real.norm_eq_abs, hr]
          refine ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_left hc hε.le).trans ?_)
          exact (le_div_iff₀ hω.1).1 hω.2
    _ ≤ _ := measure_union_le _ _
    _ ≤ δ / 2 + δ / 2 := add_le_add hn ((meas_ge_le_lintegral_div a1.enorm (ENNReal.ofReal_pos.2 hr0).ne' ENNReal.ofReal_ne_top).trans a2)
    _ = δ := ENNReal.add_halves δ

/-- For large times the second moment is a convergent sum, almost surely. -/
theorem summable_second (hφ : Continuous φ) (h4 : Mom4 σ φ) :
    ∀ᶠ T : ℝ in atTop, ∀ᵐ ω ∂bernoulliMeasure3D, Summable fun x => ‖evol σ ω T (φ ω) x‖ ^ 2 * siteSq x := by
  obtain ⟨C, h4⟩ := h4
  filter_upwards [h4] with T hT
  filter_upwards [ae_lt_top (meas_mom4 hφ T) (hT.trans_lt ENNReal.ofReal_lt_top).ne] with ω hω
  have h1 := ENNReal.summable_toReal hω.ne
  have h2 : ∀ x, (ENNReal.ofReal (‖evol σ ω T (φ ω) x‖ ^ 2 * siteSq x ^ 2)).toReal = ‖evol σ ω T (φ ω) x‖ ^ 2 * siteSq x ^ 2 := fun x =>
    ENNReal.toReal_ofReal (by positivity)
  simp only [h2] at h1
  refine Summable.of_nonneg_of_le (fun x => mul_nonneg (sq_nonneg _) (siteSq_nonneg x)) (fun x => ?_) ((summable_evol (σ := σ) ω (φ ω) T).add h1)
  have h3 : siteSq x ≤ 1 + siteSq x ^ 2 := by nlinarith [sq_nonneg (siteSq x - 1)]
  have := mul_le_mul_of_nonneg_left h3 (sq_nonneg ‖evol σ ω T (φ ω) x‖)
  linarith

/-! ### Positivity -/

/-- **Positive slope for one sample.** -/
theorem slope_pos (hD0 : ∀ E, 0 < D E) (hD : Measurable D) (hb : ∃ K : ℝ, ∀ᵐ E ∂(dosW σ u v), D E ≤ K) :
    ∀ᵐ ω ∂bernoulliMeasure3D, ∀ ψ ∈ range (spectralProj σ ω (measurableSet_Ioo (a := u) (b := v))), ψ ≠ 0 →
      Integrable D (vectorMeasure σ ω ψ) ∧ 0 < ∫ E, D E ∂(vectorMeasure σ ω ψ) := by
  obtain ⟨K, hK⟩ := hb
  filter_upwards [ae_vm_of_dos hK] with ω hω ψ hψ h0
  have h1 : ∀ᵐ E ∂(vectorMeasure σ ω ψ), E ∈ Ioo u v := by
    rw [ae_iff]; exact vectorMeasure_compl_of_range σ ω measurableSet_Ioo hψ
  have hi : Integrable D (vectorMeasure σ ω ψ) := by
    refine Integrable.of_bound hD.aestronglyMeasurable K ?_
    filter_upwards [hω ψ, h1] with E e1 e2
    rw [Real.norm_of_nonneg (hD0 E).le]; exact e1 e2
  refine ⟨hi, (integral_pos_iff_support_of_nonneg (fun E => (hD0 E).le) hi).2 ?_⟩
  rw [show Function.support D = univ from eq_univ_of_forall fun E => (hD0 E).ne', vectorMeasure_univ]
  exact ENNReal.ofReal_pos.2 (by have := norm_pos_iff.2 h0; positivity)

variable {F : ℝ → ℂ}

/-- The mean of `∫ D dμ` for `F(H) e₀`. -/
theorem mean_dos (hF : SmoothFilter u v F) (hD0 : ∀ E, 0 < D E) (hD : Measurable D) (hb : ∃ K : ℝ, ∀ᵐ E ∂(dosW σ u v), D E ≤ K) :
    ∫ ω, ∫ E, D E ∂(vectorMeasure σ ω (cfcC F (ham3D σ ω) (siteBasis 0))) ∂bernoulliMeasure3D = ∫ E, ‖F E‖ ^ 2 * D E ∂(dosMeasure σ 0) := by
  obtain ⟨K, hK⟩ := hb
  obtain ⟨M, hM⟩ := hF.cpt.exists_bound_of_continuous hF.smooth.continuous
  have hF0 : ∀ E, E ∉ Ioo u v → F E = 0 := fun E hE => image_eq_zero_of_notMem_tsupport fun h => hE (hF.supp h)
  obtain ⟨g, hg⟩ : ∃ g : ℝ → ℝ, ∀ E, g E = ‖F E‖ ^ 2 * min (D E) |K| := ⟨_, fun _ => rfl⟩
  have gm : Measurable g := by
    rw [funext hg]; exact (hF.smooth.continuous.norm.pow 2).measurable.mul (hD.min measurable_const)
  have gb : ∀ E, |g E| ≤ M ^ 2 * |K| := fun E => by
    have h1 : 0 ≤ min (D E) |K| := le_min (hD0 E).le (abs_nonneg _)
    rw [hg, abs_of_nonneg (by positivity)]
    exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (hM E) 2) (min_le_right _ _) h1 (sq_nonneg _)
  have e0 : ∀ E, (E ∈ Ioo u v → D E ≤ K) → g E = ‖F E‖ ^ 2 * D E := fun E h => by
    by_cases hE : E ∈ Ioo u v
    · rw [hg, min_eq_left ((h hE).trans (le_abs_self _))]
    · rw [hg, hF0 E hE]; simp
  have e1 : ∫ E, ‖F E‖ ^ 2 * D E ∂(dosMeasure σ 0) = ∫ E, g E ∂(dosMeasure σ 0) := by
    rw [dosW, ae_restrict_iff' measurableSet_Ioo] at hK
    exact integral_congr_ae (hK.mono fun E h => (e0 E h).symm)
  rw [e1, integral_dos gm gb]
  refine integral_congr_ae ?_
  filter_upwards [ae_vm_of_dos hK] with ω hω
  rw [vectorMeasure_filter ω (siteBasis 0) hF.smooth.continuous,
    integral_withDensity_eq_integral_toReal_smul (f := fun l => ENNReal.ofReal (‖F l‖ ^ 2))
      (hF.smooth.continuous.norm.pow 2).measurable.ennreal_ofReal
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) D]
  refine integral_congr_ae ((hω (siteBasis 0)).mono fun E h => ?_)
  simp only
  rw [ENNReal.toReal_ofReal (sq_nonneg _), smul_eq_mul, e0 E h]

/-- **Positive mean slope**: for every filter that is not zero. -/
theorem dos_slope_pos (h0 : 0 < σ) (h6 : σ < 6) (hu : -6 < u) (hv : v < 6) (hF : SmoothFilter u v F) (hne : F ≠ 0) (hD0 : ∀ E, 0 < D E)
    (hD : Measurable D) (hb : ∃ K : ℝ, ∀ᵐ E ∂(dosW σ u v), D E ≤ K) : 0 < ∫ E, ‖F E‖ ^ 2 * D E ∂(dosMeasure σ 0) := by
  obtain ⟨K, hK⟩ := hb
  obtain ⟨M, hM⟩ := hF.cpt.exists_bound_of_continuous hF.smooth.continuous
  have hF0 : ∀ E, E ∉ Ioo u v → F E = 0 := fun E hE => image_eq_zero_of_notMem_tsupport fun h => hE (hF.supp h)
  rw [dosW, ae_restrict_iff' measurableSet_Ioo] at hK
  have hnn : ∀ E, 0 ≤ ‖F E‖ ^ 2 * D E := fun E => mul_nonneg (sq_nonneg _) (hD0 E).le
  have hi : Integrable (fun E => ‖F E‖ ^ 2 * D E) (dosMeasure σ 0) := by
    refine Integrable.of_bound ((hF.smooth.continuous.norm.pow 2).measurable.mul hD).aestronglyMeasurable (M ^ 2 * |K|) (hK.mono fun E h => ?_)
    rw [Real.norm_of_nonneg (hnn E)]
    by_cases hE : E ∈ Ioo u v
    · exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (hM E) 2) ((h hE).trans (le_abs_self _)) (hD0 E).le (sq_nonneg _)
    · rw [hF0 E hE, norm_zero, zero_pow two_ne_zero, zero_mul]; positivity
  refine (integral_pos_iff_support_of_nonneg hnn hi).2 ?_
  obtain ⟨E, hE⟩ := Function.ne_iff.1 hne
  have hEw : E ∈ Ioo u v := by by_contra h; exact hE (hF0 E h)
  have ho : IsOpen ({t | F t ≠ 0} ∩ Ioo u v) := (isOpen_ne_fun hF.smooth.continuous continuous_const).inter isOpen_Ioo
  obtain ⟨r, hr, hrs⟩ := Metric.isOpen_iff.1 ho E ⟨hE, hEw⟩
  rw [Real.ball_eq_Ioo] at hrs
  have h1 : Ioo (E - r) (E + r) ⊆ Function.support fun E => ‖F E‖ ^ 2 * D E := fun t ht => by
    have := norm_pos_iff.2 (hrs ht).1; have := hD0 t
    exact (by positivity : (0 : ℝ) < ‖F t‖ ^ 2 * D t).ne'
  have h2 := (Ioo_subset_Ioo_iff (by linarith : E - r < E + r)).1 (hrs.trans inter_subset_right)
  refine (dosMeasure_pos measurableSet_Ioo ((ae_mass h0 h6).mono fun ω h => h (E - r) (E + r) ?_ ?_ ?_) 0).trans_le (measure_mono h1) <;> linarith [h2.1, h2.2]

end

end

end Anderson3D.Diffu
