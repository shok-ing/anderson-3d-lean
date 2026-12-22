import Anderson3D.VectorMeasure

/-!
# Spectral projections of `ham3D` and its absolutely continuous subspace

`H = ham3D σ ω`, `μ_ψ = vectorMeasure σ ω ψ`, `f(H) = cfc f H`.

* `spectralProj σ ω hB`: the operator `1_B(H)` for a Borel set `B ⊆ ℝ`. `1_B(H) ψ` is the limit of `f_n(H) ψ`
  for continuous `f_n → 1_B` in `L²(μ_ψ)`; see `enorm_spectralProj_sub`.
* `inner_spectralProj_self`: `⟪ψ, 1_B(H) ψ⟫ = μ_ψ(B)`; `spectralProj_unique`: this determines the operator.
* `isStarProjection_spectralProj`: it is an orthogonal projection.
* `acSubspace σ ω`: the vectors `ψ` with `μ_ψ ≪ volume`, a closed subspace (`isClosed_acSubspace`).
* `range_spectralProj_subset_ac`: `1_B(H) ℓ² ⊆ H_ac` if no site vector charges a null subset of `B`.
-/

namespace Anderson3D.VectorSpectral

open MeasureTheory Filter Topology Set
open Anderson3D Anderson3D.Operator
open scoped ENNReal NNReal InnerProductSpace

noncomputable section

variable (σ : ℝ) (ω : Config3D)

/-! ## 1. Continuous functions of `H` in `L²(μ_ψ)` -/

/-- Indicator function of `B`. -/
abbrev ind (B : Set ℝ) : ℝ → ℝ := B.indicator fun _ => 1

/-- `f(H) ψ`. -/
abbrev act (f : ℝ → ℝ) (ψ : Hilb3D) : Hilb3D := cfc f (ham3D σ ω) ψ

lemma act_sub {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) (ψ : Hilb3D) :
    act σ ω (fun t => f t - g t) ψ = act σ ω f ψ - act σ ω g ψ := by
  unfold act; rw [cfc_sub f g (ham3D σ ω) hf.continuousOn hg.continuousOn]; rfl

lemma inner_act_left (f : ℝ → ℝ) (φ ψ : Hilb3D) : ⟪act σ ω f φ, ψ⟫_ℂ = ⟪φ, act σ ω f ψ⟫_ℂ := by
  have h : IsSelfAdjoint (cfc f (ham3D σ ω)) := cfc_predicate f _
  unfold act
  rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint, h.star_eq]

/-- `‖f(H) ψ‖² = ∫ f² dμ_ψ`. -/
theorem norm_act_sq {f : ℝ → ℝ} (hf : Continuous f) (ψ : Hilb3D) :
    ‖act σ ω f ψ‖ ^ 2 = ∫ t, f t ^ 2 ∂(vectorMeasure σ ω ψ) := by
  rw [integral_vectorMeasure σ ω ψ (f := fun t => f t ^ 2) (hf.pow 2)]
  have h : cfc (fun t => f t ^ 2) (ham3D σ ω) ψ = act σ ω f (act σ ω f ψ) := by
    rw [show (fun t => f t ^ 2) = fun t => f t * f t from funext fun t => sq _,
      cfc_mul f f (ham3D σ ω) hf.continuousOn hf.continuousOn]; rfl
  rw [h, ← inner_act_left, inner_self_eq_norm_sq_to_K]
  norm_cast

lemma memLp_cont {f : ℝ → ℝ} (hf : Continuous f) (ψ : Hilb3D) : MemLp f 2 (vectorMeasure σ ω ψ) := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := -(6 + |σ|)) (b := 6 + |σ|)).exists_bound_of_continuousOn
    hf.continuousOn
  exact MemLp.of_bound hf.aestronglyMeasurable C
    ((measure_eq_zero_iff_ae_notMem.1 (vectorMeasure_compl_Icc_eq_zero σ ω ψ)).mono fun t ht =>
      hC t (not_not.1 ht))

lemma eLpNorm_two {μ : Measure ℝ} {f : ℝ → ℝ} (hf : MemLp f 2 μ) :
    eLpNorm f 2 μ = ENNReal.ofReal (Real.sqrt (∫ t, f t ^ 2 ∂μ)) := by
  rw [hf.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top]
  congr 1
  rw [Real.sqrt_eq_rpow]
  simp

/-- `‖f(H) ψ‖` is the `L²(μ_ψ)` norm of `f`. -/
lemma enorm_act {f : ℝ → ℝ} (hf : Continuous f) (ψ : Hilb3D) :
    ‖act σ ω f ψ‖ₑ = eLpNorm f 2 (vectorMeasure σ ω ψ) := by
  rw [eLpNorm_two (memLp_cont σ ω hf ψ), ← norm_act_sq σ ω hf, Real.sqrt_sq (norm_nonneg _),
    ofReal_norm]

lemma enorm_act_sub {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) (ψ : Hilb3D) :
    ‖act σ ω f ψ - act σ ω g ψ‖ₑ = eLpNorm (f - g) 2 (vectorMeasure σ ω ψ) := by
  rw [← act_sub σ ω hf hg]; exact enorm_act σ ω (hf.sub hg) ψ

lemma meas_ind {B : Set ℝ} (hB : MeasurableSet B) (μ : Measure ℝ) : AEStronglyMeasurable (ind B) μ :=
  (measurable_const.indicator hB).aestronglyMeasurable

/-- Continuous functions approximate `1_B` in `L²` of a finite measure. -/
lemma exists_approx {B : Set ℝ} (hB : MeasurableSet B) (μ : Measure ℝ) [IsFiniteMeasure μ] {ε : ℝ≥0∞}
    (hε : ε ≠ 0) : ∃ f : ℝ → ℝ, Continuous f ∧ eLpNorm (ind B - f) 2 μ ≤ ε := by
  have h : MemLp (ind B) 2 μ := MemLp.of_bound (meas_ind hB μ) 1 (Eventually.of_forall fun t => by
    by_cases ht : t ∈ B <;> simp [ind, ht])
  obtain ⟨g, h1, -⟩ := h.exists_boundedContinuous_eLpNorm_sub_le ENNReal.ofNat_ne_top hε
  exact ⟨g, g.continuous, h1⟩

/-! ## 2. The projection -/

/-- `y = 1_B(H) ψ`: its distance to `f(H) ψ` is the `L²(μ_ψ)` distance of `1_B` to `f`. -/
def IsProj (B : Set ℝ) (ψ y : Hilb3D) : Prop :=
  ∀ f : ℝ → ℝ, Continuous f → ‖y - act σ ω f ψ‖ₑ = eLpNorm (ind B - f) 2 (vectorMeasure σ ω ψ)

theorem exists_isProj {B : Set ℝ} (hB : MeasurableSet B) (ψ : Hilb3D) : ∃ y, IsProj σ ω B ψ y := by
  set μ := vectorMeasure σ ω ψ
  have he : ∀ n : ℕ, ((n : ℝ≥0∞) + 1)⁻¹ ≠ 0 := fun n => ENNReal.inv_ne_zero.2 (by finiteness)
  choose f hf h using fun n : ℕ => exists_approx hB μ (he n)
  have hlim : Tendsto (fun n : ℕ => ((n : ℝ≥0∞) + 1)⁻¹) atTop (𝓝 0) := by
    have := (ENNReal.tendsto_inv_nat_nhds_zero).comp (tendsto_add_atTop_nat 1)
    exact this.congr fun n => by simp
  have hm : ∀ n, AEStronglyMeasurable (ind B - f n) μ := fun n =>
    (meas_ind hB μ).sub (hf n).aestronglyMeasurable
  have hd : ∀ n k, ‖act σ ω (f n) ψ - act σ ω (f k) ψ‖ₑ ≤ ((n : ℝ≥0∞) + 1)⁻¹ + ((k : ℝ≥0∞) + 1)⁻¹ :=
    fun n k => by
      rw [enorm_act_sub σ ω (hf n) (hf k),
        show f n - f k = (ind B - f k) - (ind B - f n) by abel, add_comm]
      exact (eLpNorm_sub_le one_le_two).trans (add_le_add (h k) (h n))
  have hc : CauchySeq fun n => act σ ω (f n) ψ := by
    refine EMetric.cauchySeq_iff'.2 fun ε hε => ?_
    obtain ⟨N, hN⟩ := ((tendsto_order.1 hlim).2 (ε / 2) (ENNReal.half_pos hε.ne')).exists_forall_of_atTop
    refine ⟨N, fun n hn => ?_⟩
    rw [edist_eq_enorm_sub]
    exact (hd n N).trans_lt ((ENNReal.add_lt_add (hN n hn) (hN N le_rfl)).trans_eq (ENNReal.add_halves ε))
  obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨y, fun g hg => ?_⟩
  have hy0 : Tendsto (fun n => ‖y - act σ ω (f n) ψ‖ₑ + ((n : ℝ≥0∞) + 1)⁻¹) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n => ‖y - act σ ω (f n) ψ‖ₑ) atTop (𝓝 0) := by
      have h2 : Tendsto (fun n => y - act σ ω (f n) ψ) atTop (𝓝 (y - y)) := tendsto_const_nhds.sub hy
      simpa using h2.enorm
    simpa using h1.add hlim
  have hmg : AEStronglyMeasurable (ind B - g) μ := (meas_ind hB μ).sub hg.aestronglyMeasurable
  apply le_antisymm
  · have h2 : ∀ n, ‖y - act σ ω g ψ‖ₑ ≤
        (‖y - act σ ω (f n) ψ‖ₑ + ((n : ℝ≥0∞) + 1)⁻¹) + eLpNorm (ind B - g) 2 μ := fun n => by
      rw [show y - act σ ω g ψ = (y - act σ ω (f n) ψ) + (act σ ω (f n) ψ - act σ ω g ψ) by abel,
        add_assoc]
      refine (enorm_add_le _ _).trans (add_le_add le_rfl ?_)
      rw [enorm_act_sub σ ω (hf n) hg, show f n - g = (ind B - g) - (ind B - f n) by abel, add_comm]
      exact (eLpNorm_sub_le one_le_two).trans (add_le_add le_rfl (h n))
    simpa using ge_of_tendsto' (hy0.add_const _) h2
  · have h2 : ∀ n, eLpNorm (ind B - g) 2 μ ≤
        (‖y - act σ ω (f n) ψ‖ₑ + ((n : ℝ≥0∞) + 1)⁻¹) + ‖y - act σ ω g ψ‖ₑ := fun n => by
      have h3 : eLpNorm (f n - g) 2 μ ≤ ‖y - act σ ω (f n) ψ‖ₑ + ‖y - act σ ω g ψ‖ₑ := by
        rw [← enorm_act_sub σ ω (hf n) hg, show act σ ω (f n) ψ - act σ ω g ψ =
          (y - act σ ω g ψ) - (y - act σ ω (f n) ψ) by abel, add_comm]
        exact enorm_sub_le
      rw [show ind B - g = (ind B - f n) + (f n - g) by abel]
      refine (eLpNorm_add_le one_le_two).trans
        ((add_le_add (h n) h3).trans_eq ?_)
      ring
    simpa using ge_of_tendsto' (hy0.add_const _) h2

/-- `1_B(H) ψ`. -/
def projVec {B : Set ℝ} (hB : MeasurableSet B) (ψ : Hilb3D) : Hilb3D := (exists_isProj σ ω hB ψ).choose

lemma projVec_spec {B : Set ℝ} (hB : MeasurableSet B) (ψ : Hilb3D) : IsProj σ ω B ψ (projVec σ ω hB ψ) :=
  (exists_isProj σ ω hB ψ).choose_spec

/-- One continuous function serves three vectors. -/
lemma exists_three {B : Set ℝ} (hB : MeasurableSet B) (φ ψ χ : Hilb3D) {ε : ℝ} (hε : 0 < ε) :
    ∃ f : ℝ → ℝ, Continuous f ∧ ‖projVec σ ω hB φ - act σ ω f φ‖ ≤ ε ∧
      ‖projVec σ ω hB ψ - act σ ω f ψ‖ ≤ ε ∧ ‖projVec σ ω hB χ - act σ ω f χ‖ ≤ ε := by
  obtain ⟨f, hf, h⟩ := exists_approx hB
    (vectorMeasure σ ω φ + vectorMeasure σ ω ψ + vectorMeasure σ ω χ) (ENNReal.ofReal_pos.2 hε).ne'
  have key : ∀ ξ, vectorMeasure σ ω ξ ≤ vectorMeasure σ ω φ + vectorMeasure σ ω ψ + vectorMeasure σ ω χ →
      ‖projVec σ ω hB ξ - act σ ω f ξ‖ ≤ ε := fun ξ hξ => by
    have h1 := (projVec_spec σ ω hB ξ f hf).trans_le ((eLpNorm_mono_measure _ hξ).trans h)
    rwa [← ofReal_norm, ENNReal.ofReal_le_ofReal_iff hε.le] at h1
  exact ⟨f, hf, key φ ((Measure.le_add_right le_rfl).trans (Measure.le_add_right le_rfl)),
    key ψ ((Measure.le_add_left le_rfl).trans (Measure.le_add_right le_rfl)), key χ (Measure.le_add_left le_rfl)⟩

lemma eq_of_forall_le {F : Type*} [NormedAddCommGroup F] {x y : F} {C : ℝ} (hC : 0 ≤ C) (h : ∀ ε : ℝ, 0 < ε → ‖x - y‖ ≤ C * ε) : x = y := by
  refine sub_eq_zero.1 (norm_le_zero_iff.1 (le_of_forall_pos_le_add fun δ hδ => ?_))
  refine (h (δ / (C + 1)) (by positivity)).trans ?_
  rw [zero_add, mul_div_assoc', div_le_iff₀ (by linarith)]
  nlinarith

/-- `‖1_B(H) ψ‖² = μ_ψ(B)`. -/
lemma norm_projVec_sq {B : Set ℝ} (hB : MeasurableSet B) (ψ : Hilb3D) :
    ‖projVec σ ω hB ψ‖ ^ 2 = (vectorMeasure σ ω ψ).real B := by
  have h := projVec_spec σ ω hB ψ (fun _ => 0) continuous_const
  have h0 : act σ ω (fun _ => 0) ψ = 0 := by unfold act; rw [cfc_const_zero]; rfl
  have hi : MemLp (ind B) 2 (vectorMeasure σ ω ψ) := MemLp.of_bound (meas_ind hB _) 1
    (Eventually.of_forall fun t => by by_cases ht : t ∈ B <;> simp [ind, ht])
  rw [h0, sub_zero, show ind B - (fun _ => (0 : ℝ)) = ind B from sub_zero _, eLpNorm_two hi,
    ← ofReal_norm, ENNReal.ofReal_eq_ofReal_iff (norm_nonneg _) (Real.sqrt_nonneg _)] at h
  rw [h, Real.sq_sqrt (integral_nonneg fun t => sq_nonneg _)]
  rw [show (fun t => ind B t ^ 2) = ind B from funext fun t => by
    by_cases ht : t ∈ B <;> simp [ind, ht]]
  exact integral_indicator_one hB

/-- **The spectral projection `1_B(H)`** of a Borel set `B`, `H = ham3D σ ω`. -/
def spectralProj {B : Set ℝ} (hB : MeasurableSet B) : Op3D :=
  LinearMap.mkContinuous
    { toFun := projVec σ ω hB
      map_add' := fun φ ψ => eq_of_forall_le (C := 3) (by norm_num) fun ε hε => by
        obtain ⟨f, -, h1, h2, h3⟩ := exists_three σ ω hB (φ + ψ) φ ψ hε
        have h4 : act σ ω f (φ + ψ) = act σ ω f φ + act σ ω f ψ := map_add _ _ _
        rw [show projVec σ ω hB (φ + ψ) - (projVec σ ω hB φ + projVec σ ω hB ψ) =
          (projVec σ ω hB (φ + ψ) - act σ ω f (φ + ψ)) - (projVec σ ω hB φ - act σ ω f φ) -
            (projVec σ ω hB ψ - act σ ω f ψ) by rw [h4]; abel]
        refine (norm_sub_le _ _).trans ((add_le_add (norm_sub_le _ _) le_rfl).trans ?_)
        linarith
      map_smul' := fun c ψ => eq_of_forall_le (C := 1 + ‖c‖) (by positivity) fun ε hε => by
        obtain ⟨f, -, h1, h2, -⟩ := exists_three σ ω hB (c • ψ) ψ ψ hε
        have h4 : act σ ω f (c • ψ) = c • act σ ω f ψ := map_smul _ _ _
        rw [RingHom.id_apply, show projVec σ ω hB (c • ψ) - c • projVec σ ω hB ψ =
          (projVec σ ω hB (c • ψ) - act σ ω f (c • ψ)) - c • (projVec σ ω hB ψ - act σ ω f ψ) by
            rw [h4, smul_sub]; abel]
        refine (norm_sub_le _ _).trans ?_
        rw [norm_smul]
        nlinarith [mul_le_mul_of_nonneg_left h2 (norm_nonneg c)] }
    1 fun ψ => by
      rw [one_mul]
      refine le_of_sq_le_sq ?_ (norm_nonneg ψ)
      change ‖projVec σ ω hB ψ‖ ^ 2 ≤ _
      rw [norm_projVec_sq, measureReal_def]
      exact ENNReal.toReal_le_of_le_ofReal (sq_nonneg _)
        ((measure_mono (subset_univ _)).trans_eq (vectorMeasure_univ σ ω ψ))

/-! ## 3. Its properties -/

variable {B : Set ℝ} (hB : MeasurableSet B)

/-- **Relation to the continuous functional calculus**: `‖1_B(H) ψ - f(H) ψ‖ = ‖1_B - f‖` in `L²(μ_ψ)`,
for every continuous `f`. -/
theorem enorm_spectralProj_sub {f : ℝ → ℝ} (hf : Continuous f) (ψ : Hilb3D) :
    ‖spectralProj σ ω hB ψ - cfc f (ham3D σ ω) ψ‖ₑ = eLpNorm (ind B - f) 2 (vectorMeasure σ ω ψ) :=
  projVec_spec σ ω hB ψ f hf

/-- `‖1_B(H) ψ‖² = μ_ψ(B)`. -/
theorem norm_spectralProj_sq (ψ : Hilb3D) :
    ‖spectralProj σ ω hB ψ‖ ^ 2 = (vectorMeasure σ ω ψ).real B := norm_projVec_sq σ ω hB ψ

theorem inner_spectralProj_left (φ ψ : Hilb3D) :
    ⟪spectralProj σ ω hB φ, ψ⟫_ℂ = ⟪φ, spectralProj σ ω hB ψ⟫_ℂ := by
  refine eq_of_forall_le (C := ‖ψ‖ + ‖φ‖) (by positivity) fun ε hε => ?_
  obtain ⟨f, -, h1, h2, -⟩ := exists_three σ ω hB φ ψ ψ hε
  change ‖⟪projVec σ ω hB φ, ψ⟫_ℂ - ⟪φ, projVec σ ω hB ψ⟫_ℂ‖ ≤ _
  rw [show ⟪projVec σ ω hB φ, ψ⟫_ℂ - ⟪φ, projVec σ ω hB ψ⟫_ℂ =
    ⟪projVec σ ω hB φ - act σ ω f φ, ψ⟫_ℂ - ⟪φ, projVec σ ω hB ψ - act σ ω f ψ⟫_ℂ by
      rw [inner_sub_left, inner_sub_right, inner_act_left]; ring]
  refine (norm_sub_le _ _).trans ((add_le_add (norm_inner_le_norm _ _) (norm_inner_le_norm _ _)).trans ?_)
  nlinarith [mul_le_mul_of_nonneg_right h1 (norm_nonneg ψ), mul_le_mul_of_nonneg_left h2 (norm_nonneg φ)]

theorem isSelfAdjoint_spectralProj : IsSelfAdjoint (spectralProj σ ω hB) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  exact fun φ ψ => inner_spectralProj_left σ ω hB φ ψ

lemma norm_sub_spectralProj (ψ : Hilb3D) :
    ‖spectralProj σ ω hB ψ - ψ‖ = ‖spectralProj σ ω hB.compl ψ‖ := by
  have h1 := enorm_spectralProj_sub σ ω hB (f := fun _ => 1) continuous_const ψ
  have h2 := enorm_spectralProj_sub σ ω hB.compl (f := fun _ => 0) continuous_const ψ
  rw [cfc_const_one ℝ (ham3D σ ω) (isSelfAdjoint_ham3D σ ω)] at h1
  rw [cfc_const_zero] at h2
  have h3 : ind B - (fun _ => (1 : ℝ)) = -(ind Bᶜ - fun _ => (0 : ℝ)) := by
    funext t; by_cases ht : t ∈ B <;> simp [ind, ht]
  rw [h3, eLpNorm_neg, ← h2] at h1
  have h4 : ‖spectralProj σ ω hB ψ - ψ‖ₑ = ‖spectralProj σ ω hB.compl ψ‖ₑ := by
    simpa using h1
  rw [← toReal_enorm, h4, toReal_enorm]

/-- **`⟪ψ, 1_B(H) ψ⟫ = μ_ψ(B)`.** -/
theorem inner_spectralProj_self (ψ : Hilb3D) :
    ⟪ψ, spectralProj σ ω hB ψ⟫_ℂ = ((vectorMeasure σ ω ψ).real B : ℂ) := by
  have h1 := norm_sub_sq (𝕜 := ℂ) (spectralProj σ ω hB ψ) ψ
  rw [norm_sub_spectralProj, norm_spectralProj_sq, norm_spectralProj_sq, measureReal_compl hB,
    inner_spectralProj_left] at h1
  have h2 : (vectorMeasure σ ω ψ).real univ = ‖ψ‖ ^ 2 := by
    rw [measureReal_def, vectorMeasure_univ, ENNReal.toReal_ofReal (sq_nonneg _)]
  have h3 : (⟪ψ, spectralProj σ ω hB ψ⟫_ℂ).im = 0 :=
    inner_self_im_eq_zero_of_isSelfAdjoint (isSelfAdjoint_spectralProj σ ω hB) ψ
  apply Complex.ext
  · rw [Complex.ofReal_re]
    have h4 : RCLike.re ⟪ψ, spectralProj σ ω hB ψ⟫_ℂ = (⟪ψ, spectralProj σ ω hB ψ⟫_ℂ).re := rfl
    rw [h2, h4] at h1; linarith
  · rw [Complex.ofReal_im, h3]

/-- These numbers determine the operator. -/
theorem spectralProj_unique {T : Op3D}
    (h : ∀ ψ : Hilb3D, ⟪ψ, T ψ⟫_ℂ = ((vectorMeasure σ ω ψ).real B : ℂ)) : T = spectralProj σ ω hB := by
  have h1 : ((T - spectralProj σ ω hB : Op3D) : Hilb3D →ₗ[ℂ] Hilb3D) = 0 := by
    refine (inner_map_self_eq_zero _).1 fun ψ => ?_
    change ⟪T ψ - spectralProj σ ω hB ψ, ψ⟫_ℂ = 0
    rw [← inner_conj_symm, inner_sub_right, h, inner_spectralProj_self, sub_self, map_zero]
  refine ContinuousLinearMap.ext fun ψ => sub_eq_zero.1 ?_
  exact LinearMap.congr_fun h1 ψ

/-- `1_B(H)` is idempotent. -/
theorem spectralProj_mul_self : spectralProj σ ω hB * spectralProj σ ω hB = spectralProj σ ω hB :=
  spectralProj_unique σ ω hB fun ψ => by
    change ⟪ψ, spectralProj σ ω hB (spectralProj σ ω hB ψ)⟫_ℂ = _
    rw [← inner_spectralProj_left, inner_self_eq_norm_sq_to_K, ← norm_spectralProj_sq σ ω hB]
    push_cast; rfl

/-- **`1_B(H)` is an orthogonal projection.** -/
theorem isStarProjection_spectralProj : IsStarProjection (spectralProj σ ω hB) :=
  ⟨spectralProj_mul_self σ ω hB, isSelfAdjoint_spectralProj σ ω hB⟩

/-! ## 4. Absolutely continuous vectors -/

/-- `ψ` has no mass on `N` exactly if `1_N(H) ψ = 0`. -/
lemma vectorMeasure_eq_zero_iff {N : Set ℝ} (hN : MeasurableSet N) (ψ : Hilb3D) :
    vectorMeasure σ ω ψ N = 0 ↔ spectralProj σ ω hN ψ = 0 := by
  have h := norm_spectralProj_sq σ ω hN ψ
  rw [measureReal_def] at h
  constructor
  · intro h0
    rw [h0, ENNReal.toReal_zero] at h
    exact norm_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 h)
  · intro h0
    rw [h0, norm_zero, zero_pow two_ne_zero] at h
    exact ((ENNReal.toReal_eq_zero_iff _).1 h.symm).resolve_right (measure_ne_top _ _)

/-- `μ_ψ` is absolutely continuous exactly if `1_N(H) ψ = 0` for every Borel null set `N`. -/
lemma ac_iff (ψ : Hilb3D) : vectorMeasure σ ω ψ ≪ volume ↔
    ∀ (N : Set ℝ) (hN : MeasurableSet N), volume N = 0 → spectralProj σ ω hN ψ = 0 :=
  ⟨fun h _ hN h0 => (vectorMeasure_eq_zero_iff σ ω hN ψ).1 (h h0),
    fun h => Measure.AbsolutelyContinuous.mk fun N hN h0 =>
      (vectorMeasure_eq_zero_iff σ ω hN ψ).2 (h N hN h0)⟩

/-- **`H_ac(H)`**: the subspace of the vectors whose spectral measure is absolutely continuous with
respect to Lebesgue measure. -/
def acSubspace : Submodule ℂ Hilb3D where
  carrier := {ψ | vectorMeasure σ ω ψ ≪ volume}
  zero_mem' := (ac_iff σ ω 0).2 fun _ hN _ => map_zero (spectralProj σ ω hN)
  add_mem' := fun {φ ψ} hφ hψ => (ac_iff σ ω (φ + ψ)).2 fun N hN h0 => by
    rw [map_add, (ac_iff σ ω φ).1 hφ N hN h0, (ac_iff σ ω ψ).1 hψ N hN h0, add_zero]
  smul_mem' := fun c ψ hψ => (ac_iff σ ω (c • ψ)).2 fun N hN h0 => by
    rw [map_smul, (ac_iff σ ω ψ).1 hψ N hN h0, smul_zero]

theorem mem_acSubspace {ψ : Hilb3D} : ψ ∈ acSubspace σ ω ↔ vectorMeasure σ ω ψ ≪ volume := Iff.rfl

theorem isClosed_acSubspace : IsClosed (acSubspace σ ω : Set Hilb3D) := by
  have h : (acSubspace σ ω : Set Hilb3D) =
      ⋂ (N : Set ℝ) (hN : MeasurableSet N) (_ : volume N = 0), {ψ | spectralProj σ ω hN ψ = 0} := by
    ext ψ; simp only [mem_iInter]; exact ac_iff σ ω ψ
  rw [h]
  exact isClosed_iInter fun _ => isClosed_iInter fun hN => isClosed_iInter fun _ =>
    isClosed_eq (spectralProj σ ω hN).continuous continuous_const

/-- If no site vector has mass on `N`, no vector has. -/
theorem vectorMeasure_eq_zero {N : Set ℝ} (hN : MeasurableSet N)
    (h : ∀ x : Site3D, spectralMeasure σ ω x N = 0) (ψ : Hilb3D) : vectorMeasure σ ω ψ N = 0 := by
  have h1 : ∀ x : Site3D, spectralProj σ ω hN (siteBasis x) = 0 := fun x =>
    (vectorMeasure_eq_zero_iff σ ω hN _).1 (by rw [vectorMeasure_siteBasis]; exact h x)
  refine (vectorMeasure_eq_zero_iff σ ω hN ψ).2 ?_
  ext x
  rw [← inner_siteBasis_eq, ← inner_spectralProj_left, h1, inner_zero_left]; rfl

/-- A vector in the range of `1_B(H)` has no mass outside `B`. -/
theorem vectorMeasure_compl_of_range {ψ : Hilb3D} (h : ψ ∈ range (spectralProj σ ω hB)) :
    vectorMeasure σ ω ψ Bᶜ = 0 := by
  obtain ⟨φ, rfl⟩ := h
  set ψ := spectralProj σ ω hB φ
  have h1 : spectralProj σ ω hB ψ = ψ := congrArg (fun T : Op3D => T φ) (spectralProj_mul_self σ ω hB)
  have h2 := norm_sub_spectralProj σ ω hB ψ
  rw [h1, sub_self, norm_zero] at h2
  have h3 := norm_spectralProj_sq σ ω hB.compl ψ
  rw [← h2, zero_pow two_ne_zero, measureReal_def] at h3
  exact (ENNReal.toReal_eq_zero_iff _).1 h3.symm |>.resolve_right (measure_ne_top _ _)

/-- **`1_B(H) ℓ² ⊆ H_ac`** if the spectral measures of the site vectors do not charge null subsets
of `B`. -/
theorem range_spectralProj_subset_ac
    (h : ∀ x : Site3D, ∀ N ⊆ B, volume N = 0 → spectralMeasure σ ω x N = 0) :
    range (spectralProj σ ω hB) ⊆ (acSubspace σ ω : Set Hilb3D) := fun ψ hψ =>
  Measure.AbsolutelyContinuous.mk fun N hN h0 => by
    have h1 := vectorMeasure_eq_zero σ ω (hN.inter hB)
      (fun x => h x (N ∩ B) inter_subset_right (measure_mono_null inter_subset_left h0)) ψ
    refine measure_mono_null (t := (N ∩ B) ∪ Bᶜ) (fun t ht => ?_)
      (measure_union_null h1 (vectorMeasure_compl_of_range σ ω hB hψ))
    by_cases hb : t ∈ B
    · exact Or.inl ⟨ht, hb⟩
    · exact Or.inr hb

/-- The projection is not zero if a site vector has mass on `B`. -/
theorem spectralProj_ne_zero {x : Site3D} (h : 0 < spectralMeasure σ ω x B) :
    spectralProj σ ω hB ≠ 0 := fun h0 => by
  have h1 := norm_spectralProj_sq σ ω hB (siteBasis x)
  rw [h0, vectorMeasure_siteBasis, measureReal_def] at h1
  have h2 : (0 : ℝ) = (spectralMeasure σ ω x B).toReal := by simpa using h1
  exact h.ne' ((ENNReal.toReal_eq_zero_iff _).1 h2.symm |>.resolve_right (measure_ne_top _ _))

end

end Anderson3D.VectorSpectral
