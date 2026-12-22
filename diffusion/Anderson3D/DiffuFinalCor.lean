import Anderson3D.PrefixStageMain
import Anderson3D.DensPolar
import Anderson3D.MainTheorem

/-!
# Corollaries of the diffusion theorem

`DiffusionTheorem` is not changed. Each statement here follows from it, or from `GoodRuns`, from which it is itself derived.
With `diffusion_main` and `goodRuns` of `PrefixStageMain` there are no hypotheses left:

* `diffusion_withPackets : DiffusionWithPackets` and `diffusion_bounded : DiffusionBounded`.

The steps:

* `withPackets_of_diffusion : DiffusionTheorem → DiffusionWithPackets` : for the same window, disorder and `D`
  convergence of the mean absolute error for packets with `E ‖ψ‖² < ∞`, and measurable packets of norm one in every open
  subinterval, so that the statement is not empty.
* `bounded_of_runs : GoodRuns → DiffusionBounded` : the same with `0 < D E ≤ K` at every energy. The bound is dropped in
  `DiffusionTheorem`, so it is taken from the good runs. `K` may depend on `σ` and on the window.
* `diffusion_of_bounded : DiffusionBounded → DiffusionTheorem`.
* `coef_unique` : coefficients for two windows agree on the overlap, almost everywhere for the averaged spectral measure.

`D` has a meaning only up to null sets of the averaged spectral measure `dosW`. "At every energy" in `0 < D E ≤ K` is a choice of
the version on a null set, not a pointwise result.

## Not proved here, and not in `DiffusionTheorem`

These are further claims, not corollaries. This project does not prove them.

* a formula for `D`: `π ρ = m_∞` and `D = 2 H / (π ρ)`, with `ρ` the density of states;
* two-sided bounds `c σ⁻² ≤ ρ D ≤ C σ⁻²`, or any dependence of `K` on `σ`;
* a positive lower bound for `D`, uniform in the energy;
* `ρ > 0` at Lebesgue almost every energy. So "almost every energy" here never means Lebesgue measure;
* almost sure convergence, or one event for all packets; a rate of convergence;
* convergence of the second moments of the position, or any upper bound for them. A lower bound is proved in `DiffuFinalLow`.
-/

namespace DiffuSketch

open MeasureTheory Set Filter Topology ProbabilityTheory
open Anderson3D Anderson3D.Corollary Anderson3D.Operator Anderson3D.VectorSpectral Anderson3D.Diffu
open AndersonTools
open scoped ENNReal NNReal InnerProductSpace

noncomputable section

/-! ## 1. The statements -/

/-- `DiffusesOn` with convergence of the mean of the absolute error, for packets with `E ‖ψ‖² < ∞`. The error is integrable
at every time, so the integral is a true one. -/
def DiffusesL1 (σ u v : ℝ) (D : ℝ → ℝ) : Prop :=
  ∀ ψ : Config3D → Hilb3D, AEStronglyMeasurable ψ bernoulliMeasure3D →
    (∀ᵐ ω ∂bernoulliMeasure3D, ψ ω ∈ range (spectralProj σ ω (measurableSet_Ioo (a := u) (b := v)))) →
    Integrable (fun ω => ‖ψ ω‖ ^ 2) bernoulliMeasure3D →
    ∀ Φ : R3 → ℝ, Continuous Φ → (∃ B, ∀ y, |Φ y| ≤ B) →
      (∀ T : ℝ, Integrable (fun ω => (∑' x : Site3D, ‖evol σ ω T (ψ ω) x‖ ^ 2 * Φ (spos T x)) -
        ∫ E, (∫ y : R3, Φ y * heat (D E) y) ∂(vectorMeasure σ ω (ψ ω))) bernoulliMeasure3D) ∧
      Tendsto (fun T : ℝ => ∫ ω, |(∑' x : Site3D, ‖evol σ ω T (ψ ω) x‖ ^ 2 * Φ (spos T x)) -
        ∫ E, (∫ y : R3, Φ y * heat (D E) y) ∂(vectorMeasure σ ω (ψ ω))| ∂bernoulliMeasure3D) atTop (𝓝 0)

/-- In every open subinterval of `(u, v)` there is a measurable packet that has norm one in almost every sample. -/
def UnitPackets (σ u v : ℝ) : Prop :=
  ∀ c d : ℝ, u ≤ c → c < d → d ≤ v → ∃ ψ : Config3D → Hilb3D, Measurable ψ ∧
    (∀ ω, ψ ω ∈ range (spectralProj σ ω (measurableSet_Ioo (a := c) (b := d)))) ∧ (∀ ω, ‖ψ ω‖ ≤ 1) ∧
    ∀ᵐ ω ∂bernoulliMeasure3D, ‖ψ ω‖ = 1

/-- `DiffusionTheorem` with convergence in mean, and with packets of norm one for the same window and the same disorder. -/
def DiffusionWithPackets : Prop :=
  ∀ a b : ℝ, -6 < a → a ≤ b → b < 6 → ∃ u v : ℝ, -6 < u ∧ u < a ∧ b < v ∧ v < 6 ∧
    ∃ σ₀ : ℝ, 0 < σ₀ ∧ ∀ σ : ℝ, 0 < σ → σ < σ₀ →
      ∃ D : ℝ → ℝ, Measurable D ∧ (∀ E, 0 < D E) ∧ DiffusesOn σ u v D ∧ DiffusesL1 σ u v D ∧ UnitPackets σ u v

/-- The same with an upper bound `K` for `D`. The bound may depend on `σ` and on the window. -/
def DiffusionBounded : Prop :=
  ∀ a b : ℝ, -6 < a → a ≤ b → b < 6 → ∃ u v : ℝ, -6 < u ∧ u < a ∧ b < v ∧ v < 6 ∧
    ∃ σ₀ : ℝ, 0 < σ₀ ∧ ∀ σ : ℝ, 0 < σ → σ < σ₀ →
      ∃ (D : ℝ → ℝ) (K : ℝ), Measurable D ∧ (∀ E, 0 < D E ∧ D E ≤ K) ∧ DiffusesOn σ u v D ∧ DiffusesL1 σ u v D ∧
        UnitPackets σ u v

/-! ## 2. Both sides of the limit -/

attribute [local irreducible] vectorMeasure evol

variable {σ u v : ℝ} {D : ℝ → ℝ}

lemma inner_heat (hD0 : ∀ E, 0 < D E) {Φ : R3 → ℝ} (hΦ : Continuous Φ) (ω : Config3D) (ψ : Hilb3D) :
    ∫ E, (∫ y : R3, Φ y * heat (D E) y) ∂(vectorMeasure σ ω ψ) = limInt σ D ω ψ Φ := by
  rw [limInt_eq (fun E => (hD0 E).le) ω ψ hΦ]
  exact (integral_congr_ae (Eventually.of_forall fun E => gauss_heat (hD0 E) Φ)).symm

lemma posInt_le (ω : Config3D) (ψ : Hilb3D) (T : ℝ) {Φ : R3 → ℝ} {B : ℝ} (hB : ∀ x, |Φ x| ≤ B) :
    |posInt σ ω ψ T Φ| ≤ B * ‖ψ‖ ^ 2 := by
  have h := posInt_stab (σ := σ) ω ψ 0 T hB
  have h0 : posInt σ ω 0 T Φ = 0 := by simp [posInt]
  rw [h0, sub_zero, sub_zero, norm_zero, add_zero] at h
  exact h.trans_eq (by ring)

lemma limInt_le (ω : Config3D) (ψ : Hilb3D) {Φ : R3 → ℝ} {B : ℝ} (hB : ∀ x, |Φ x| ≤ B) :
    |limInt σ D ω ψ Φ| ≤ B * ‖ψ‖ ^ 2 := by
  have h := norm_integral_le_of_norm_le_const (μ := vectorMeasure σ ω ψ) (f := fun E => ∫ z, Φ (√(2 * D E) • z) ∂gamma3)
    (Eventually.of_forall fun E => limInt_inner_le hB E)
  rwa [real_univ] at h

lemma cont_posInt (T : ℝ) {Φ : R3 → ℝ} {B : ℝ} (hB : ∀ x, |Φ x| ≤ B) :
    Continuous fun p : Config3D × Hilb3D => posInt σ p.1 p.2 T Φ := by
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  have h1 : Continuous fun p : Config3D × Hilb3D => (T, p.1, p.2) := by fun_prop
  have h2 := Continuous.comp (continuous_evol_apply σ) h1
  simp only [Function.comp_def] at h2
  have h3 := h2.inner (𝕜 := ℂ) ((diagOp3D (fun x => (Φ (spos T x) : ℂ)) B hB0
    (fun x => by rw [Complex.norm_real]; exact hB _)).continuous.comp h2)
  refine (Complex.continuous_re.comp h3).congr fun p => ?_
  have h4 := congrArg Complex.re (posInt_eq (σ := σ) p.1 p.2 T hB0 hB)
  rw [Complex.ofReal_re] at h4
  exact h4.symm

lemma meas_vmInt2 {g : ℝ → ℝ} (hg : Measurable g) {B : ℝ} (hB : ∀ x, |g x| ≤ B) :
    Measurable fun p : Config3D × Hilb3D => ∫ E, g E ∂(vectorMeasure σ p.1 p.2) := by
  have h : ∀ {f : ℝ → ℝ}, Measurable f →
      Measurable fun p : Config3D × Hilb3D => (∫⁻ E, ENNReal.ofReal (f E) ∂(vectorMeasure σ p.1 p.2)).toReal := fun hf => by
    have h1 := (Measure.measurable_lintegral hf.ennreal_ofReal).comp (measurable_vectorMeasure σ)
    simp only [Function.comp_def] at h1
    exact h1.ennreal_toReal
  have e : (fun p : Config3D × Hilb3D => ∫ E, g E ∂(vectorMeasure σ p.1 p.2)) = fun p =>
      (∫⁻ E, ENNReal.ofReal (g E) ∂(vectorMeasure σ p.1 p.2)).toReal -
        (∫⁻ E, ENNReal.ofReal (-g E) ∂(vectorMeasure σ p.1 p.2)).toReal := funext fun p =>
    integral_eq_lintegral_pos_part_sub_lintegral_neg_part (Integrable.of_bound hg.aestronglyMeasurable B
      (Eventually.of_forall hB))
  rw [e]
  exact (h hg).sub (h hg.neg)

lemma aemeas_diff (hD : Measurable D) {ψ : Config3D → Hilb3D} (hψ : AEStronglyMeasurable ψ bernoulliMeasure3D)
    {Φ : R3 → ℝ} (hΦ : Continuous Φ) {B : ℝ} (hB : ∀ x, |Φ x| ≤ B) (T : ℝ) :
    AEStronglyMeasurable (fun ω => posInt σ ω (ψ ω) T Φ - limInt σ D ω (ψ ω) Φ) bernoulliMeasure3D := by
  have h0 : AEMeasurable (fun ω => (ω, ψ ω)) bernoulliMeasure3D := aemeasurable_id.prodMk hψ.aemeasurable
  have h1 := (cont_posInt (σ := σ) T hB).measurable.comp_aemeasurable h0
  have h2 := (meas_vmInt2 (σ := σ) (limInt_inner_meas hD hΦ) (limInt_inner_le hB)).comp_aemeasurable h0
  exact (h1.sub h2).aestronglyMeasurable

/-! ## 3. Convergence in mean -/

/-- **Convergence in probability gives convergence in mean** for packets with `E ‖ψ‖² < ∞`: the error is at most
`2 B ‖ψ‖²`. -/
theorem DiffusesOn.l1 (hD : Measurable D) (hD0 : ∀ E, 0 < D E) (h : DiffusesOn σ u v D) : DiffusesL1 σ u v D := by
  intro ψ hψ hr hi Φ hΦ hB
  obtain ⟨B, hB'⟩ := hB
  have hp := h ψ hψ hr Φ hΦ ⟨B, hB'⟩
  simp only [inner_heat hD0 hΦ] at hp ⊢
  set f : ℝ → Config3D → ℝ := fun T ω => posInt σ ω (ψ ω) T Φ - limInt σ D ω (ψ ω) Φ with hf
  change (∀ T, Integrable (f T) bernoulliMeasure3D) ∧ Tendsto (fun T => ∫ ω, |f T ω| ∂bernoulliMeasure3D) atTop (𝓝 0)
  change ∀ ε : ℝ, 0 < ε → Tendsto (fun T => bernoulliMeasure3D {ω | ε ≤ |f T ω|}) atTop (𝓝 0) at hp
  have hm : ∀ T, AEStronglyMeasurable (f T) bernoulliMeasure3D := aemeas_diff hD hψ hΦ hB'
  set g : Config3D → ℝ := fun ω => 2 * B * ‖ψ ω‖ ^ 2
  have hg : Integrable g bernoulliMeasure3D := hi.const_mul _
  have hfg : ∀ T ω, |f T ω| ≤ g ω := fun T ω => by
    refine (abs_sub _ _).trans ((add_le_add (posInt_le ω (ψ ω) T hB') (limInt_le ω (ψ ω) hB')).trans_eq ?_)
    ring
  have hfi : ∀ T, Integrable (f T) bernoulliMeasure3D := fun T => hg.mono' (hm T) (Eventually.of_forall (hfg T))
  refine ⟨hfi, tendsto_order.2 ⟨fun a ha => Eventually.of_forall fun T =>
    ha.trans_le (integral_nonneg fun ω => abs_nonneg _), fun a ha => ?_⟩⟩
  have h3 := hg.tendsto_setIntegral_nhds_zero (hp (a / 2) (by positivity))
  filter_upwards [h3.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < a / 2))] with T hT
  have hS : NullMeasurableSet {ω | a / 2 ≤ |f T ω|} bernoulliMeasure3D :=
    nullMeasurableSet_le aemeasurable_const (hm T).norm.aemeasurable
  calc ∫ ω, |f T ω| ∂bernoulliMeasure3D
      ≤ ∫ ω, (a / 2 + {ω | a / 2 ≤ |f T ω|}.indicator g ω) ∂bernoulliMeasure3D := by
        refine integral_mono (hfi T).abs ((integrable_const _).add (hg.indicator₀ hS)) fun ω => ?_
        by_cases hω : ω ∈ {ω | a / 2 ≤ |f T ω|}
        · simp only [indicator_of_mem hω]
          linarith [hfg T ω]
        · simp only [indicator_of_notMem hω, add_zero]
          exact (not_le.1 hω).le
    _ = a / 2 + ∫ ω in {ω | a / 2 ≤ |f T ω|}, g ω ∂bernoulliMeasure3D := by
        rw [integral_add (integrable_const _) (hg.indicator₀ hS), integral_const, probReal_univ, one_smul, integral_indicator₀ hS]
    _ < a := by linarith

/-! ## 4. Smaller windows, and changes of `D` on null sets -/

lemma range_mono {c d : ℝ} (h : Ioo c d ⊆ Ioo u v) {ω : Config3D} {ψ : Hilb3D}
    (hψ : ψ ∈ range (spectralProj σ ω (measurableSet_Ioo (a := c) (b := d)))) :
    ψ ∈ range (spectralProj σ ω (measurableSet_Ioo (a := u) (b := v))) := by
  have h1 := measure_mono_null (compl_subset_compl.2 h) (vectorMeasure_compl_of_range σ ω _ hψ)
  have h2 := norm_sub_spectralProj σ ω (measurableSet_Ioo (a := u) (b := v)) ψ
  rw [(vectorMeasure_eq_zero_iff σ ω measurableSet_Ioo.compl ψ).1 h1, norm_zero, norm_eq_zero, sub_eq_zero] at h2
  exact ⟨ψ, h2⟩

lemma DiffusesOn.mono {c d : ℝ} (h : DiffusesOn σ u v D) (hs : Ioo c d ⊆ Ioo u v) : DiffusesOn σ c d D :=
  fun ψ hψ hr => h ψ hψ (hr.mono fun _ => range_mono hs)

/-- `D` matters only up to null sets of the averaged spectral measure. -/
lemma DiffusesOn.congr {D' : ℝ → ℝ} (h : DiffusesOn σ u v D) (he : ∀ᵐ E ∂(dosW σ u v), D E = D' E) : DiffusesOn σ u v D' := by
  intro ψ hψ hr Φ hΦ hB ε hε
  refine (h ψ hψ hr Φ hΦ hB ε hε).congr fun T => measure_congr ?_
  filter_upwards [ae_vm_of_dos he, hr] with ω h1 h2
  have h3 : ∀ᵐ E ∂(vectorMeasure σ ω (ψ ω)), E ∈ Ioo u v := ae_iff.2 (vectorMeasure_compl_of_range σ ω _ h2)
  have h4 : ∫ E, (∫ y : R3, Φ y * heat (D E) y) ∂(vectorMeasure σ ω (ψ ω)) =
      ∫ E, (∫ y : R3, Φ y * heat (D' E) y) ∂(vectorMeasure σ ω (ψ ω)) := by
    refine integral_congr_ae ?_
    filter_upwards [h1 (ψ ω), h3] with E g1 g2
    simp only [g1 g2]
  exact propext (by rw [h4])

/-! ## 5. Packets of norm one -/

/-- **Packets exist**: where the spectral projection is almost surely not zero there is a measurable packet of norm one. -/
theorem exists_unit_packet {c d : ℝ}
    (h : ∀ᵐ ω ∂bernoulliMeasure3D, spectralProj σ ω (measurableSet_Ioo (a := c) (b := d)) ≠ 0) :
    ∃ ψ : Config3D → Hilb3D, Measurable ψ ∧
      (∀ ω, ψ ω ∈ range (spectralProj σ ω (measurableSet_Ioo (a := c) (b := d)))) ∧ (∀ ω, ‖ψ ω‖ ≤ 1) ∧
      ∀ᵐ ω ∂bernoulliMeasure3D, ‖ψ ω‖ = 1 := by
  classical
  obtain ⟨e, he⟩ := exists_surjective_nat Site3D
  set φ : ℕ → Config3D → Hilb3D := fun n ω => spectralProj σ ω (measurableSet_Ioo (a := c) (b := d)) (siteBasis (e n)) with hφ
  have hm : ∀ n, Measurable (φ n) := fun n => meas_proj c d _
  set g : ℕ → Config3D → Hilb3D := fun n ω => ((‖φ n ω‖⁻¹ : ℝ) : ℂ) • φ n ω with hg
  have hgm : ∀ n, Measurable (g n) := fun n => (Complex.measurable_ofReal.comp (hm n).norm.inv).smul (hm n)
  have hg1 : ∀ n ω, φ n ω ≠ 0 → ‖g n ω‖ = 1 := fun n ω h0 => by
    rw [hg, norm_smul, Complex.norm_real, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 h0)]
  have hg0 : ∀ n ω, φ n ω = 0 → g n ω = 0 := fun n ω h0 => by simp only [hg, h0, smul_zero]
  have hz : ∀ n, MeasurableSet {ω | φ n ω = 0} := fun n => (hm n) (measurableSet_singleton 0)
  set p : ℕ → Config3D → Prop := fun n ω => φ n ω ≠ 0 ∨ ∀ m, φ m ω = 0 with hp
  have hpm : ∀ n, MeasurableSet {ω | p n ω} := fun n => by
    have : {ω | p n ω} = {ω | φ n ω = 0}ᶜ ∪ ⋂ m, {ω | φ m ω = 0} := by ext ω; simp [hp]
    rw [this]
    exact (hz n).compl.union (MeasurableSet.iInter hz)
  have hex : ∀ ω, ∃ n, p n ω := fun ω => by
    by_cases h0 : ∀ m, φ m ω = 0
    · exact ⟨0, Or.inr h0⟩
    · push Not at h0
      exact h0.imp fun n hn => Or.inl hn
  refine ⟨fun ω => g (Nat.find (hex ω)) ω, Measurable.find hgm hpm hex, fun ω => ?_, fun ω => ?_, ?_⟩
  · exact ⟨((‖φ (Nat.find (hex ω)) ω‖⁻¹ : ℝ) : ℂ) • siteBasis (e (Nat.find (hex ω))), by rw [map_smul]⟩
  · by_cases h0 : φ (Nat.find (hex ω)) ω = 0
    · simp only [hg0 _ _ h0, norm_zero, zero_le_one]
    · exact (hg1 _ _ h0).le
  · filter_upwards [h] with ω hω
    refine hg1 _ _ ((Nat.find_spec (hex ω)).resolve_right fun h0 => hω (ContinuousLinearMap.ext fun ψ => ?_))
    have h4 := (hasSum_site ψ).mapL (spectralProj σ ω (measurableSet_Ioo (a := c) (b := d)))
    have h5 : ∀ x, spectralProj σ ω (measurableSet_Ioo (a := c) (b := d)) (siteBasis x) = 0 := fun x => by
      obtain ⟨n, rfl⟩ := he x
      exact h0 n
    simp only [map_smul, h5, smul_zero] at h4
    simpa using h4.unique hasSum_zero

/-! ## 6. `D` is determined almost everywhere -/

/-- The test `cos y₀` has the mean `exp(-D)`. -/
lemma cos_gauss {d : ℝ} (hd : 0 < d) : ∫ z : R3, Real.cos ((√(2 * d) • z) 0) ∂gamma3 = Real.exp (-d) := by
  set x : R3 := ![√(2 * d), 0, 0] with hx
  have h := congrArg Complex.re (fourier_gamma3 x)
  rw [Complex.ofReal_re, gW] at h
  have h1 : Integrable (fun ξ : R3 => ee ξ x) gamma3 :=
    Integrable.of_bound (Continuous.aestronglyMeasurable (by unfold ee; fun_prop)) 1 (Eventually.of_forall fun ξ => (norm_ee ξ x).le)
  have h2 : (∫ ξ, ee ξ x ∂gamma3).re = ∫ ξ, (ee ξ x).re ∂gamma3 := (integral_re h1).symm
  rw [h2] at h
  have h3 : ∀ ξ : R3, (ee ξ x).re = Real.cos ((√(2 * d) • ξ) 0) := fun ξ => by
    rw [ee, Complex.exp_ofReal_mul_I_re]
    simp [hx, Fin.sum_univ_three, mul_comm]
  simp only [h3] at h
  rw [h]
  congr 1
  have h4 : ∑ i, x i ^ 2 = √(2 * d) ^ 2 := by simp [hx, Fin.sum_univ_three, -Nat.ofNat_nonneg, -Real.sqrt_mul]
  rw [h4, Real.sq_sqrt (by positivity)]
  ring

/-- Limits in probability are unique. -/
lemma ae_eq_of_inProb {f : ℝ → Config3D → ℝ} {g₁ g₂ : Config3D → ℝ}
    (h1 : ∀ ε : ℝ, 0 < ε → Tendsto (fun T => bernoulliMeasure3D {ω | ε ≤ |f T ω - g₁ ω|}) atTop (𝓝 0))
    (h2 : ∀ ε : ℝ, 0 < ε → Tendsto (fun T => bernoulliMeasure3D {ω | ε ≤ |f T ω - g₂ ω|}) atTop (𝓝 0)) :
    ∀ᵐ ω ∂bernoulliMeasure3D, g₁ ω = g₂ ω := by
  have key : ∀ k : ℕ, ∀ᵐ ω ∂bernoulliMeasure3D, |g₁ ω - g₂ ω| < 1 / ((k : ℝ) + 1) := fun k => by
    set ε : ℝ := 1 / ((k : ℝ) + 1) with hε
    have hε0 : 0 < ε := by positivity
    have h3 := (h1 (ε / 2) (by positivity)).add (h2 (ε / 2) (by positivity))
    rw [add_zero] at h3
    rw [ae_iff]
    refine le_antisymm (ge_of_tendsto' h3 fun T => (measure_mono fun ω hω => ?_).trans (measure_union_le _ _)) zero_le
    have h4 : ε ≤ |g₁ ω - g₂ ω| := not_lt.1 hω
    by_contra hc
    rw [mem_union, not_or] at hc
    have h5 : |f T ω - g₁ ω| < ε / 2 := not_le.1 hc.1
    have h6 : |f T ω - g₂ ω| < ε / 2 := not_le.1 hc.2
    have h7 := abs_sub_le (g₁ ω) (f T ω) (g₂ ω)
    rw [abs_sub_comm (g₁ ω) (f T ω)] at h7
    linarith
  filter_upwards [ae_all_iff.2 key] with ω hω
  have h4 : |g₁ ω - g₂ ω| ≤ 0 := ge_of_tendsto' tendsto_one_div_add_atTop_nhds_zero_nat fun k => (hω k).le
  exact sub_eq_zero.1 (abs_nonpos_iff.1 h4)

/-- **`D` does not depend on the window**: two coefficients for two windows agree on the overlap, at almost every energy of
the averaged spectral measure. With one window: `D` is determined by the diffusion statement. -/
theorem coef_unique {u' v' : ℝ} {D' : ℝ → ℝ} (hD : Measurable D) (hD0 : ∀ E, 0 < D E) (hD' : Measurable D')
    (hD0' : ∀ E, 0 < D' E) (h : DiffusesOn σ u v D) (h' : DiffusesOn σ u' v' D') :
    ∀ᵐ E ∂(dosW σ (max u u') (min v v')), D E = D' E := by
  set c := max u u'
  set d := min v v'
  have hc : DiffusesOn σ c d D := h.mono (Ioo_subset_Ioo (le_max_left _ _) (min_le_left _ _))
  have hc' : DiffusesOn σ c d D' := h'.mono (Ioo_subset_Ioo (le_max_right _ _) (min_le_right _ _))
  have hme : ∀ {F : ℝ → ℝ}, Measurable F → Measurable fun E => ENNReal.ofReal (Real.exp (-F E)) := fun hF =>
    (Real.measurable_exp.comp hF.neg).ennreal_ofReal
  have hcos : Continuous fun y : R3 => Real.cos (y 0) := by fun_prop
  -- the two mixtures agree for the packets `1_I(H) e₀`
  have h1 : ∀ p q : ℝ, ∀ᵐ ω ∂bernoulliMeasure3D,
      ∫⁻ E in Ioo (max p c) (min q d), ENNReal.ofReal (Real.exp (-D E)) ∂(spectralMeasure σ ω 0) =
        ∫⁻ E in Ioo (max p c) (min q d), ENNReal.ofReal (Real.exp (-D' E)) ∂(spectralMeasure σ ω 0) := fun p q => by
    have hr : ∀ᵐ ω ∂bernoulliMeasure3D, spectralProj σ ω (measurableSet_Ioo (a := max p c) (b := min q d)) (siteBasis 0) ∈
        range (spectralProj σ ω (measurableSet_Ioo (a := c) (b := d))) := Eventually.of_forall fun ω =>
      range_mono (Ioo_subset_Ioo (le_max_right _ _) (min_le_right _ _)) (mem_range_self _)
    have hm := (meas_proj (σ := σ) (max p c) (min q d) (siteBasis 0)).aestronglyMeasurable (μ := bernoulliMeasure3D)
    have hB : ∃ B, ∀ y : R3, |Real.cos (y 0)| ≤ B := ⟨1, fun y => Real.abs_cos_le_one _⟩
    have g1 := hc _ hm hr _ hcos hB
    have g2 := hc' _ hm hr _ hcos hB
    simp only [inner_heat hD0 hcos] at g1
    simp only [inner_heat hD0' hcos] at g2
    filter_upwards [ae_eq_of_inProb g1 g2] with ω hω
    simp only [limInt, cos_gauss (hD0 _), cos_gauss (hD0' _), Dens.vectorMeasure_proj, vectorMeasure_siteBasis] at hω
    have hfin : IsFiniteMeasure (spectralMeasure σ ω 0) := by rw [← vectorMeasure_siteBasis]; infer_instance
    have hint : ∀ {F : ℝ → ℝ}, Measurable F → (∀ E, 0 < F E) →
        Integrable (fun E => Real.exp (-F E)) ((spectralMeasure σ ω 0).restrict (Ioo (max p c) (min q d))) := fun hF hF0 =>
      Integrable.of_bound (Real.measurable_exp.comp hF.neg).aestronglyMeasurable 1 (Eventually.of_forall fun E => by
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        exact Real.exp_le_one_iff.2 (by linarith [hF0 E]))
    rw [← ofReal_integral_eq_lintegral_ofReal (hint hD hD0) (Eventually.of_forall fun E => (Real.exp_pos _).le),
      ← ofReal_integral_eq_lintegral_ofReal (hint hD' hD0') (Eventually.of_forall fun E => (Real.exp_pos _).le), hω]
  -- so the averaged measure with these two densities is the same
  have h2 : ∀ {F : ℝ → ℝ}, Measurable F → ∀ p q : ℝ,
      (dosW σ c d).withDensity (fun E => ENNReal.ofReal (Real.exp (-F E))) (Ioo p q) =
        ∫⁻ ω, ∫⁻ E in Ioo (max p c) (min q d), ENNReal.ofReal (Real.exp (-F E)) ∂(spectralMeasure σ ω 0) ∂bernoulliMeasure3D :=
    fun {F} hF p q => by
    rw [withDensity_apply _ measurableSet_Ioo, dosW, Measure.restrict_restrict measurableSet_Ioo, Ioo_inter_Ioo,
      ← lintegral_indicator measurableSet_Ioo, dosMeasure,
      Measure.lintegral_bind (measurable_spectralMeasure σ 0).aemeasurable ((hme hF).indicator measurableSet_Ioo).aemeasurable]
    exact lintegral_congr fun ω => lintegral_indicator measurableSet_Ioo _
  have hle : ∀ {F : ℝ → ℝ}, (∀ E, 0 < F E) → ∫⁻ E, ENNReal.ofReal (Real.exp (-F E)) ∂(dosW σ c d) ≠ ∞ := fun hF => by
    have hfin : IsFiniteMeasure (dosW σ c d) := by unfold dosW; infer_instance
    refine ((lintegral_mono fun E => ?_).trans_lt (by rw [lintegral_one]; exact measure_lt_top (dosW σ c d) univ)).ne
    exact ENNReal.ofReal_le_one.2 (Real.exp_le_one_iff.2 (by linarith [hF E]))
  have h3 : (dosW σ c d).withDensity (fun E => ENNReal.ofReal (Real.exp (-D E))) =
      (dosW σ c d).withDensity (fun E => ENNReal.ofReal (Real.exp (-D' E))) := by
    have i1 := isFiniteMeasure_withDensity (hle hD0)
    refine Real.measure_ext_Ioo_rat fun p q => ?_
    rw [h2 hD, h2 hD']
    exact lintegral_congr_ae (h1 _ _)
  have h4 := (withDensity_eq_iff (hme hD).aemeasurable (hme hD').aemeasurable (hle hD0)).1 h3
  filter_upwards [h4] with E hE
  have h5 := (ENNReal.ofReal_eq_ofReal_iff (Real.exp_pos _).le (Real.exp_pos _).le).1 hE
  exact neg_injective (Real.exp_injective h5)

/-! ## 7. The corollaries -/

/-- **From the main theorem**: convergence in mean, and packets of norm one for the same window and disorder. -/
theorem withPackets_of_diffusion (h : DiffusionTheorem) : DiffusionWithPackets := by
  intro a b ha hab hb
  obtain ⟨u₁, v₁, a1, a2, a3, a4, σ₁, a5, h⟩ := h a b ha hab hb
  obtain ⟨u₂, v₂, b1, b2, b3, b4, σ₂, b5, g⟩ := anderson_main ha hab hb
  refine ⟨max u₁ u₂, min v₁ v₂, lt_max_of_lt_left a1, max_lt a2 b2, lt_min a3 b3, min_lt_of_left_lt a4,
    min σ₁ σ₂, lt_min a5 b5, fun σ h1 h2 => ?_⟩
  obtain ⟨D, d1, d2, d3⟩ := h σ h1 (h2.trans_le (min_le_left _ _))
  have d4 := d3.mono (Ioo_subset_Ioo (le_max_left u₁ u₂) (min_le_left v₁ v₂))
  refine ⟨D, d1, d2, d4, d4.l1 d1 d2, fun c d e1 e2 e3 => exists_unit_packet ?_⟩
  filter_upwards [g σ h1 (h2.trans_le (min_le_right _ _))] with ω hω
  exact hω.2.2 c d ((le_max_right _ _).trans e1) e2 (e3.trans (min_le_right _ _))

/-- **From the good runs**: the same with a bounded `D`. The bound of `diffusion_of_good` holds almost everywhere for the
averaged spectral measure; on the null set where it fails `D` is changed to `1`. -/
theorem bounded_of_runs (hR : GoodRuns) : DiffusionBounded := by
  intro a b ha hab hb
  obtain ⟨u₁, v₁, a1, a2, a3, a4, σ₁, a5, h⟩ := hR a b ha hab hb
  obtain ⟨σ₃, c1, h'⟩ := Anderson3D.Diffu.diffusion_of_good a1 (a2.le.trans (hab.trans a3.le)) a4
  obtain ⟨u₂, v₂, b1, b2, b3, b4, σ₂, b5, g⟩ := anderson_main ha hab hb
  refine ⟨max u₁ u₂, min v₁ v₂, lt_max_of_lt_left a1, max_lt a2 b2, lt_min a3 b3, min_lt_of_left_lt a4,
    min (min σ₁ σ₃) σ₂, lt_min (lt_min a5 c1) b5, fun σ h1 h2 => ?_⟩
  have h3 := h2.trans_le (min_le_left _ _)
  obtain ⟨D, d1, d2, ⟨K, hK⟩, d3⟩ := h' σ h1 (h3.trans_le (min_le_right _ _)) (h σ h1 (h3.trans_le (min_le_left _ _)))
  have d4 : DiffusesOn σ u₁ v₁ D := fun ψ hψ hr Φ hΦ hB ε hε => by
    simp only [inner_heat d1 hΦ]
    exact d3 ψ hψ hr Φ hΦ hB ε hε
  set D' : ℝ → ℝ := fun E => if D E ≤ K then D E else 1 with hD'
  have e1 : Measurable D' := Measurable.ite (measurableSet_le d2 measurable_const) d2 measurable_const
  have e2 : ∀ E, 0 < D' E ∧ D' E ≤ max K 1 := fun E => by
    by_cases hE : D E ≤ K
    · simp only [hD', ite_eq_left hE]; exact ⟨d1 E, hE.trans (le_max_left _ _)⟩
    · simp only [hD', ite_eq_right hE]; exact ⟨one_pos, le_max_right _ _⟩
  have e3 : DiffusesOn σ u₁ v₁ D' := d4.congr (hK.mono fun E hE => by simp only [hD', ite_eq_left hE])
  have e4 := e3.mono (Ioo_subset_Ioo (le_max_left u₁ u₂) (min_le_left v₁ v₂))
  refine ⟨D', max K 1, e1, e2, e4, e4.l1 e1 fun E => (e2 E).1, fun c d k1 k2 k3 => exists_unit_packet ?_⟩
  filter_upwards [g σ h1 (h2.trans_le (min_le_right _ _))] with ω hω
  exact hω.2.2 c d ((le_max_right _ _).trans k1) k2 (k3.trans (min_le_right _ _))

/-- The bounded form contains the main theorem. -/
theorem diffusion_of_bounded (h : DiffusionBounded) : DiffusionTheorem := by
  intro a b ha hab hb
  obtain ⟨u, v, h1, h2, h3, h4, σ₀, h5, h⟩ := h a b ha hab hb
  refine ⟨u, v, h1, h2, h3, h4, σ₀, h5, fun σ g1 g2 => ?_⟩
  obtain ⟨D, K, d1, d2, d3, -⟩ := h σ g1 g2
  exact ⟨D, d1, fun E => (d2 E).1, d3⟩

/-- **The final theorem with convergence in mean and packets of norm one**, without hypotheses. -/
theorem diffusion_withPackets : DiffusionWithPackets := withPackets_of_diffusion diffusion_main

/-- **The final theorem with a bounded diffusion constant**, convergence in mean and packets of norm one, without
hypotheses. -/
theorem diffusion_bounded : DiffusionBounded := bounded_of_runs goodRuns

end

end DiffuSketch
