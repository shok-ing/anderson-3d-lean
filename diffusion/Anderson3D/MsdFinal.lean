import Anderson3D.MsdFinalMean
import Anderson3D.DiffuThm
import Anderson3D.BdryDosAc

/-!
# Linear growth of the mean square displacement at fixed small disorder

`linear_growth`: for a window `(u, v)` inside the band `(-6, 6)` and all small `σ`, from two hypotheses,

* a run with all properties `RunData.Good` on the window, and
* `Moment4 σ u v`, the uniform fourth moment of the position of `exp(-iTH) F(H) e₀` for smooth filters in the window,

there is one deterministic measurable coefficient `D E > 0` with the properties `LinearGrowth`. The first is
proved in `PrefixStageMain`, the second in `MomTimeFinal` from the bound on the tori. `ExactDiffusion` puts them together.

The packet is `ψ_ω = ∑ j, F j (H_ω) (w j)`, a finite sum with smooth complex filters of compact support in the window and finitely
supported vectors. It is not normalized. Times are deterministic, `T → ∞`, at fixed `σ`. The coefficient of one sample is
`∫ D dμ` with the spectral measure `μ` of the packet in the same sample.

## Scope

Only the fourth moment is used. This gives:

* matrix of second moments: convergence in `L^q` for `1 ≤ q < 2`. The case `q = 1`, and so the mean, is included;
* tests with `|Φ y| ≤ K (1 + |y|)^a`: convergence in `L^q` for `a q < 4`;
* `D` is positive, and bounded above almost everywhere for the averaged spectral measure. There is no two-sided bound for the
  product of `D` with the density of states;
* the conductivity is not a part of this file.

There is no almost sure statement for all large times, no limit of processes, and no statement for a site without a filter.
-/

namespace Anderson3D.Diffu

open MeasureTheory Set Filter Topology Anderson3D Anderson3D.Corollary Anderson3D.Operator Anderson3D.VectorSpectral ProbabilityTheory
open scoped InnerProductSpace ENNReal NNReal

noncomputable section

attribute [local irreducible] vectorMeasure evol

/-- Matrix of second moments of the position at time `T`, about the origin: `M i j = ∑ₓ x_i x_j |(e^{-iTH} ψ)(x)|²`. -/
def secM (σ : ℝ) (ω : Config3D) (ψ : Hilb3D) (T : ℝ) (i j : Fin 3) : ℝ := ∑' x : Site3D, (x i : ℝ) * (x j : ℝ) * ‖evol σ ω T ψ x‖ ^ 2

/-- Second moment in the direction `ℓ`: `∑ₓ (ℓ·x)² |(e^{-iTH} ψ)(x)|²`. -/
def dirM (σ : ℝ) (ω : Config3D) (ψ : Hilb3D) (T : ℝ) (ℓ : Fin 3 → ℝ) : ℝ := ∑' x : Site3D, (∑ i, ℓ i * (x i : ℝ)) ^ 2 * ‖evol σ ω T ψ x‖ ^ 2

/-- **Linear growth on the window `(u, v)` with the coefficient `D`.** -/
structure LinearGrowth (σ u v : ℝ) (D : ℝ → ℝ) : Prop where
  meas : Measurable D
  pos : ∀ E, 0 < D E
  bdd : ∃ K : ℝ, ∀ᵐ E ∂(dosW σ u v), D E ≤ K
  /-- For large times the second moments are convergent sums. -/
  summable : ∀ (n : ℕ) (F : Fin n → ℝ → ℂ) (w : Fin n → Hilb3D), (∀ j, SmoothFilter u v (F j)) → (∀ j, w j ∈ FinSupp) →
    ∀ᶠ T : ℝ in atTop, ∀ᵐ ω ∂bernoulliMeasure3D, Summable fun x : Site3D => ‖evol σ ω T (pkt σ F w ω) x‖ ^ 2 * ∑ i, (x i : ℝ) ^ 2
  /-- `M(T)/T → 2 I ∫ D dμ` in `L^q`, `1 ≤ q < 2`. -/
  second : ∀ (n : ℕ) (F : Fin n → ℝ → ℂ) (w : Fin n → Hilb3D), (∀ j, SmoothFilter u v (F j)) → (∀ j, w j ∈ FinSupp) →
    ∀ q : ℝ, 1 ≤ q → q < 2 → ∀ i j : Fin 3, Tendsto (fun T : ℝ => ∫⁻ ω, ‖T⁻¹ * secM σ ω (pkt σ F w ω) T i j -
      (if i = j then 2 * ∫ E, D E ∂(vectorMeasure σ ω (pkt σ F w ω)) else 0)‖ₑ ^ q ∂bernoulliMeasure3D) atTop (𝓝 0)
  /-- The coefficient of one sample is finite and strictly positive if the packet is not zero in this sample. -/
  slope : ∀ (n : ℕ) (F : Fin n → ℝ → ℂ) (w : Fin n → Hilb3D), (∀ j, SmoothFilter u v (F j)) →
    ∀ᵐ ω ∂bernoulliMeasure3D, pkt σ F w ω ≠ 0 →
      Integrable D (vectorMeasure σ ω (pkt σ F w ω)) ∧ 0 < ∫ E, D E ∂(vectorMeasure σ ω (pkt σ F w ω))
  /-- The normalized packet, on the event that the packet is not zero: convergence in probability. -/
  normalized : ∀ (n : ℕ) (F : Fin n → ℝ → ℂ) (w : Fin n → Hilb3D), (∀ j, SmoothFilter u v (F j)) → (∀ j, w j ∈ FinSupp) →
    ∀ i j : Fin 3, ∀ ε : ℝ, 0 < ε → Tendsto (fun T : ℝ => bernoulliMeasure3D {ω | pkt σ F w ω ≠ 0 ∧
      ε ≤ |T⁻¹ * secM σ ω (pkt σ F w ω) T i j - (if i = j then 2 * ∫ E, D E ∂(vectorMeasure σ ω (pkt σ F w ω)) else 0)| /
        ‖pkt σ F w ω‖ ^ 2}) atTop (𝓝 0)
  /-- Tests of polynomial growth: the limit is the mixture of centred Gaussian laws of covariance `2 D(E) I`. -/
  growth : ∀ (n : ℕ) (F : Fin n → ℝ → ℂ) (w : Fin n → Hilb3D), (∀ j, SmoothFilter u v (F j)) → (∀ j, w j ∈ FinSupp) →
    ∀ (Φ : R3 → ℝ) (K a q : ℝ), Continuous Φ → 0 ≤ a → 1 ≤ q → a * q < 4 → (∀ y, |Φ y| ≤ K * (1 + √(∑ i, y i ^ 2)) ^ a) →
      Tendsto (fun T : ℝ => ∫⁻ ω, ‖(∑' x : Site3D, ‖evol σ ω T (pkt σ F w ω) x‖ ^ 2 * Φ (fun i => (√T)⁻¹ * (x i : ℝ))) -
        ∫ E, ∫ y, Φ y ∂(Measure.pi fun _ : Fin 3 => gaussianReal 0 (2 * D E).toNNReal) ∂(vectorMeasure σ ω (pkt σ F w ω))‖ₑ ^ q
          ∂bernoulliMeasure3D) atTop (𝓝 0)
  /-- The mean slope of `F(H) e₀` in the direction `ℓ`; `dosMeasure σ 0` is the averaged spectral measure. -/
  mean : ∀ F : ℝ → ℂ, SmoothFilter u v F → ∀ ℓ : Fin 3 → ℝ,
    Tendsto (fun T : ℝ => ∫ ω, T⁻¹ * dirM σ ω (cfcC F (ham3D σ ω) (siteBasis 0)) T ℓ ∂bernoulliMeasure3D) atTop
      (𝓝 (2 * (∑ i, ℓ i ^ 2) * ∫ E, ‖F E‖ ^ 2 * D E ∂(dosMeasure σ 0)))
  /-- **The mean slope is strictly positive** for `F ≠ 0`, `ℓ ≠ 0`. -/
  mean_pos : ∀ F : ℝ → ℂ, SmoothFilter u v F → F ≠ 0 → ∀ ℓ : Fin 3 → ℝ, ℓ ≠ 0 →
    0 < 2 * (∑ i, ℓ i ^ 2) * ∫ E, ‖F E‖ ^ 2 * D E ∂(dosMeasure σ 0)

lemma sum_single (i : Fin 3) (y : Fin 3 → ℝ) : ∑ k, (Pi.single i 1 : Fin 3 → ℝ) k * y k = y i := by
  rw [Finset.sum_eq_single i (fun k _ hk => by rw [Pi.single_eq_of_ne hk, zero_mul]) (fun h => absurd (Finset.mem_univ i) h),
    Pi.single_eq_same, one_mul]

/-- **Linear growth from the weak Abel limit and the fourth moment.** -/
theorem linearGrowth_of_weakAbel {σ u v : ℝ} {D : ℝ → ℝ} (h0 : 0 < σ) (h6 : σ < 6) (hu : -6 < u) (hv : v < 6) (hD0 : ∀ E, 0 < D E)
    (hD : Measurable D) (hb : ∃ K : ℝ, ∀ᵐ E ∂(dosW σ u v), D E ≤ K) (hW : WeakAbel σ u v D) (hM : Moment4 σ u v) : LinearGrowth σ u v D := by
  have hD1 : ∀ E, 0 ≤ D E := fun E => (hD0 E).le
  have eS : ∀ {T : ℝ}, 0 < T → ∀ ω ψ i j, posInt σ ω ψ T (bil (Pi.single i 1) (Pi.single j 1)) = T⁻¹ * secM σ ω ψ T i j := fun hT ω ψ i j => by
    rw [posInt_bil hT, secM]
    simp only [sum_single]
  have eL : ∀ ω ψ i j, limInt σ D ω ψ (bil (Pi.single i 1) (Pi.single j 1)) = if i = j then 2 * ∫ E, D E ∂(vectorMeasure σ ω ψ) else 0 := fun ω ψ i j => by
    rw [limInt_bil hD1, sum_single, Pi.single_apply]
    by_cases h : i = j
    · rw [ite_eq_left h, ite_eq_left h, mul_one]
    · rw [ite_eq_right h, ite_eq_right h, mul_zero, zero_mul]
  have sec : ∀ (n : ℕ) (F : Fin n → ℝ → ℂ) (w : Fin n → Hilb3D), (∀ j, SmoothFilter u v (F j)) → (∀ j, w j ∈ FinSupp) →
      ∀ q : ℝ, 1 ≤ q → q < 2 → ∀ i j : Fin 3, Tendsto (fun T : ℝ => ∫⁻ ω, ‖T⁻¹ * secM σ ω (pkt σ F w ω) T i j -
        (if i = j then 2 * ∫ E, D E ∂(vectorMeasure σ ω (pkt σ F w ω)) else 0)‖ₑ ^ q ∂bernoulliMeasure3D) atTop (𝓝 0) := by
    intro n F w hF hw q hq hq2 i j
    obtain ⟨B, hB0, hB⟩ := pkt_bdd (σ := σ) (w := w) hF
    have h := growth_lq hD1 hD hW (cont_pkt hF) hB0 hB (pkt_range hF) (pkt_mom4 hM hF hw) (cont_bil (Pi.single i 1) (Pi.single j 1))
      (by norm_num) hq (by linarith) (bil_le _ _)
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with T hT
    exact lintegral_congr fun ω => by rw [eS hT, eL]
  refine ⟨hD, hD0, hb, fun n F w hF hw => summable_second (cont_pkt hF) (pkt_mom4 hM hF hw), sec, fun n F w hF => ?_, fun n F w hF hw i j ε hε => ?_,
    fun n F w hF hw Φ K a q hΦ ha hq haq hK => ?_, fun F hF ℓ => ?_, fun F hF hne ℓ hℓ => ?_⟩
  · filter_upwards [slope_pos hD0 hD hb] with ω hω hne
    exact hω _ (pkt_range hF ω) hne
  · obtain ⟨B, hB0, hB⟩ := pkt_bdd (σ := σ) (w := w) hF
    obtain ⟨a1, a2⟩ := growth_int hD1 hD hW (cont_pkt hF) hB0 hB (pkt_range hF) (pkt_mom4 hM hF hw)
      (cont_bil (Pi.single i 1) (Pi.single j 1)) (by norm_num) (by norm_num) (bil_le _ _)
    have h1 := sec n F w hF hw 1 le_rfl one_lt_two i j
    simp only [ENNReal.rpow_one] at h1
    have h2 := div_in_prob (P := bernoulliMeasure3D) (m := fun ω => ‖pkt σ F w ω‖ ^ 2) ((cont_pkt hF).norm.pow 2).measurable ?_ h1 hε
    · refine h2.congr fun T => congrArg _ (Set.ext fun ω => and_congr_left fun _ => ?_)
      rw [sq_pos_iff, norm_ne_zero_iff]
    · filter_upwards [a2, eventually_gt_atTop 0] with T a3 hT
      refine (a3.aestronglyMeasurable.sub a1).congr (Eventually.of_forall fun ω => ?_)
      simp only [Pi.sub_apply, eS hT, eL]
  · obtain ⟨B, hB0, hB⟩ := pkt_bdd (σ := σ) (w := w) hF
    have h := growth_lq hD1 hD hW (cont_pkt hF) hB0 hB (pkt_range hF) (pkt_mom4 hM hF hw) hΦ ha hq haq hK
    refine h.congr fun T => lintegral_congr fun ω => ?_
    rw [limInt_eq hD1 ω _ hΦ]; rfl
  · have hF' : ∀ j : Fin 1, SmoothFilter u v ((fun _ => F) j) := fun _ => hF
    have hw' : ∀ j : Fin 1, (fun _ : Fin 1 => siteBasis 0) j ∈ FinSupp := fun _ => Submodule.subset_span ⟨0, rfl⟩
    have e : ∀ ω, pkt σ (fun _ : Fin 1 => F) (fun _ => siteBasis 0) ω = cfcC F (ham3D σ ω) (siteBasis 0) := fun ω => by
      rw [pkt, Fin.sum_univ_one]
    obtain ⟨B, hB0, hB⟩ := pkt_bdd (σ := σ) (w := fun _ : Fin 1 => siteBasis 0) hF'
    have h := growth_mean hD1 hD hW (cont_pkt hF') hB0 hB (pkt_range hF') (pkt_mom4 hM hF' hw') (cont_bil ℓ ℓ) (by norm_num) (by norm_num) (bil_le _ _)
    simp only [e, limInt_bil hD1] at h
    rw [integral_const_mul, mean_dos hF hD0 hD hb] at h
    have e2 : ∑ i, ℓ i * ℓ i = ∑ i, ℓ i ^ 2 := Finset.sum_congr rfl fun i _ => (sq _).symm
    rw [e2] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with T hT
    refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    simp only
    rw [posInt_bil hT, dirM]
    congr 1
    exact tsum_congr fun x => by rw [sq (∑ i, ℓ i * (x i : ℝ))]
  · obtain ⟨i, hi⟩ := Function.ne_iff.1 hℓ
    have h1 : 0 < ∑ i, ℓ i ^ 2 := Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨i, Finset.mem_univ i, by have : ℓ i ≠ 0 := hi; positivity⟩
    have h2 := dos_slope_pos h0 h6 hu hv hF hne hD0 hD hb
    positivity

/-- The averaged spectral measure has a density `ρ` on the window, and the mean slope is `2 |ℓ|² ∫ |F|² ρ D dE`. -/
theorem slope_density {σ u v : ℝ} (hac : ACw σ u v) {F : ℝ → ℂ} (hF : SmoothFilter u v F) (D : ℝ → ℝ) :
    ∫ E, ‖F E‖ ^ 2 * D E ∂(dosMeasure σ 0) = ∫ E, ((dosW σ u v).rnDeriv volume E).toReal * (‖F E‖ ^ 2 * D E) := by
  have h1 : dosW σ u v ≪ volume := BdryRun.dosW_ac hac
  have : IsFiniteMeasure (dosW σ u v) := by unfold dosW; infer_instance
  have h2 := integral_rnDeriv_smul (f := fun E => ‖F E‖ ^ 2 * D E) h1
  simp only [smul_eq_mul] at h2
  rw [h2, dosW]
  refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun E hE => ?_).symm
  rw [image_eq_zero_of_notMem_tsupport fun h => hE (hF.supp h), norm_zero, zero_pow two_ne_zero, zero_mul]

/-- **Linear growth of the mean square displacement at fixed small disorder, with strictly positive slope**, from a good run on the
window and the uniform fourth moment. -/
theorem linear_growth {u v : ℝ} (hu : -6 < u) (huv : u ≤ v) (hv : v < 6) :
    ∃ σ₀ : ℝ, 0 < σ₀ ∧ ∀ σ : ℝ, 0 < σ → σ < σ₀ → (∃ R : RunData σ u v, R.Good) → Moment4 σ u v → ∃ D : ℝ → ℝ, LinearGrowth σ u v D := by
  obtain ⟨σ₀, h0, h⟩ := acW_small hu huv hv
  refine ⟨min σ₀ 6, lt_min h0 (by norm_num), fun σ h1 h2 ⟨_, hR⟩ hM => ?_⟩
  obtain ⟨D, a1, a2, a3, a4⟩ := RunData.exists_scalar hR (h σ h1 (h2.trans_le (min_le_left _ _)))
  exact ⟨D, linearGrowth_of_weakAbel h1 (h2.trans_le (min_le_right _ _)) hu hv a1 a2 a3 a4 hM⟩

end

end Anderson3D.Diffu
