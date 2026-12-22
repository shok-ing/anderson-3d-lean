import Anderson3D.ExactDiffusion

/-!
# The mean square displacement

`mean_square_limit`: for a smooth packet `ψ` with the coefficient `D` of `LinearGrowth`, `∑ₓ |x|² |(e^{-iTH} ψ)(x)|² / T` converges to
`6 ∫ D dμ_ψ`, in mean and in probability with respect to the signs.
-/

namespace Anderson3D.Exact

open MeasureTheory Set Filter Topology ProbabilityTheory
open Anderson3D.Corollary Anderson3D.Operator Anderson3D.VectorSpectral Anderson3D.Diffu Anderson3D.MsdLat DiffuSketch
open scoped ENNReal NNReal InnerProductSpace

noncomputable section

attribute [local irreducible] vectorMeasure evol

variable {σ u v : ℝ} {D D' : ℝ → ℝ}

/-! ### The mean square displacement -/

/-- `∑ₓ |x|² |(e^{-iTH} ψ)(x)|²`. -/
def meanSquare (σ : ℝ) (ω : Config3D) (ψ : Hilb3D) (T : ℝ) : ℝ := ∑' x : Site3D, ‖evol σ ω T ψ x‖ ^ 2 * ∑ i, (x i : ℝ) ^ 2

lemma meas_amp {n : ℕ} {F : Fin n → ℝ → ℂ} {w : Fin n → Hilb3D} (hF : ∀ j, SmoothFilter u v (F j)) (T : ℝ) (x : Site3D) :
    Measurable fun ω => ‖evol σ ω T (pkt σ F w ω) x‖ ^ 2 := by
  have h1 : Continuous fun ω : Config3D => (T, ω, pkt σ F w ω) := continuous_const.prodMk (continuous_id.prodMk (cont_pkt hF))
  have h2 := Continuous.comp (continuous_evol_apply σ) h1
  simp only [Function.comp_def] at h2
  have h3 : Continuous fun ω => ⟪siteBasis x, evol σ ω T (pkt σ F w ω)⟫_ℂ := continuous_const.inner h2
  simp only [inner_siteBasis_eq] at h3
  exact (h3.norm.pow 2).measurable

lemma tsum_toReal_nn {f : Site3D → ℝ} (h : ∀ x, 0 ≤ f x) : ∑' x, f x = (∑' x, ENNReal.ofReal (f x)).toReal := by
  rw [ENNReal.tsum_toReal_eq fun _ => ENNReal.ofReal_ne_top]
  exact tsum_congr fun x => (ENNReal.toReal_ofReal (h x)).symm

lemma meas_secM {n : ℕ} {F : Fin n → ℝ → ℂ} {w : Fin n → Hilb3D} (hF : ∀ j, SmoothFilter u v (F j)) (T : ℝ) (i : Fin 3) :
    Measurable fun ω => secM σ ω (pkt σ F w ω) T i i := by
  have e : (fun ω => secM σ ω (pkt σ F w ω) T i i) = fun ω =>
      (∑' x : Site3D, ENNReal.ofReal ((x i : ℝ) * (x i : ℝ) * ‖evol σ ω T (pkt σ F w ω) x‖ ^ 2)).toReal := funext fun ω =>
    tsum_toReal_nn fun x => mul_nonneg (mul_self_nonneg _) (sq_nonneg _)
  rw [e]
  exact (Measurable.tsum fun x => ((meas_amp hF T x).const_mul _).ennreal_ofReal).ennreal_toReal

lemma meas_slope {K : ℝ} (hD : Measurable D) (hK : ∀ E, 0 < D E ∧ D E ≤ K) {n : ℕ} {F : Fin n → ℝ → ℂ} {w : Fin n → Hilb3D}
    (hF : ∀ j, SmoothFilter u v (F j)) : Measurable fun ω => ∫ E, D E ∂(vectorMeasure σ ω (pkt σ F w ω)) :=
  (meas_vmInt2 hD (B := K) fun E => by rw [abs_of_pos (hK E).1]; exact (hK E).2).comp
    (measurable_id.prodMk (cont_pkt hF).measurable)

/-- **The mean square displacement over `T` converges to `6 ∫ D dμ_ψ`**, in mean and in probability. All functions are measurable. -/
theorem mean_square_limit {K : ℝ} (h : LinearGrowth σ u v D) (hK : ∀ E, 0 < D E ∧ D E ≤ K) {n : ℕ} {F : Fin n → ℝ → ℂ} {w : Fin n → Hilb3D}
    (hF : ∀ j, SmoothFilter u v (F j)) (hw : ∀ j, w j ∈ FinSupp) :
    Tendsto (fun T : ℝ => ∫⁻ ω, ‖T⁻¹ * meanSquare σ ω (pkt σ F w ω) T - 6 * ∫ E, D E ∂(vectorMeasure σ ω (pkt σ F w ω))‖ₑ
      ∂bernoulliMeasure3D) atTop (𝓝 0) ∧
    ∀ ε : ℝ, 0 < ε → Tendsto (fun T : ℝ => bernoulliMeasure3D {ω |
      ε ≤ |T⁻¹ * meanSquare σ ω (pkt σ F w ω) T - 6 * ∫ E, D E ∂(vectorMeasure σ ω (pkt σ F w ω))|}) atTop (𝓝 0) := by
  set f : Fin 3 → ℝ → Config3D → ℝ := fun i T ω => T⁻¹ * secM σ ω (pkt σ F w ω) T i i - 2 * ∫ E, D E ∂(vectorMeasure σ ω (pkt σ F w ω))
    with hf
  have fm : ∀ i T, Measurable (f i T) := fun i T => ((meas_secM hF T i).const_mul _).sub ((meas_slope h.meas hK hF).const_mul _)
  have f0 : ∀ i, Tendsto (fun T => ∫⁻ ω, ‖f i T ω‖ₑ ∂bernoulliMeasure3D) atTop (𝓝 0) := fun i => by
    have := h.second n F w hF hw 1 le_rfl one_lt_two i i
    simpa only [ENNReal.rpow_one, ite_true] using this
  have fs : Tendsto (fun T => ∑ i, ∫⁻ ω, ‖f i T ω‖ₑ ∂bernoulliMeasure3D) atTop (𝓝 0) := by
    simpa using tendsto_finsetSum (Finset.univ : Finset (Fin 3)) fun i _ => f0 i
  have key : ∀ᶠ T : ℝ in atTop, ∀ᵐ ω ∂bernoulliMeasure3D,
      T⁻¹ * meanSquare σ ω (pkt σ F w ω) T - 6 * ∫ E, D E ∂(vectorMeasure σ ω (pkt σ F w ω)) = ∑ i, f i T ω := by
    filter_upwards [h.summable n F w hF hw] with T hT
    filter_upwards [hT] with ω hω
    have s : ∀ i ∈ (Finset.univ : Finset (Fin 3)), Summable fun x : Site3D => (x i : ℝ) * (x i : ℝ) * ‖evol σ ω T (pkt σ F w ω) x‖ ^ 2 :=
      fun i _ => Summable.of_nonneg_of_le (fun x => mul_nonneg (mul_self_nonneg _) (sq_nonneg _)) (fun x => by
        rw [mul_comm, ← sq]
        exact mul_le_mul_of_nonneg_left (Finset.single_le_sum (f := fun i => (x i : ℝ) ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i))
          (sq_nonneg _)) hω
    have e : meanSquare σ ω (pkt σ F w ω) T = ∑ i, secM σ ω (pkt σ F w ω) T i i := by
      simp only [secM]
      rw [← Summable.tsum_finsetSum s, meanSquare]
      refine tsum_congr fun x => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [e, hf]
    simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast; ring
  have L : Tendsto (fun T : ℝ => ∫⁻ ω, ‖∑ i, f i T ω‖ₑ ∂bernoulliMeasure3D) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds fs (fun _ => zero_le) fun T => ?_
    simp only
    rw [← lintegral_finsetSum _ fun i _ => (fm i T).enorm]
    exact lintegral_mono fun ω => enorm_sum_le _ _
  refine ⟨L.congr' ?_, fun ε hε => ?_⟩
  · filter_upwards [key] with T hT
    exact lintegral_congr_ae (hT.mono fun ω hω => by simp only [hω])
  · have h0 : ENNReal.ofReal ε ≠ 0 := (ENNReal.ofReal_pos.2 hε).ne'
    have L2 : Tendsto (fun T : ℝ => (∫⁻ ω, ‖∑ i, f i T ω‖ₑ ∂bernoulliMeasure3D) / ENNReal.ofReal ε) atTop (𝓝 0) := by
      have := ENNReal.Tendsto.div_const L (Or.inr h0)
      rwa [ENNReal.zero_div] at this
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds L2 (Eventually.of_forall fun _ => zero_le) ?_
    filter_upwards [key] with T hT
    refine (measure_mono_ae ?_).trans (meas_ge_le_lintegral_div
      (Finset.measurable_fun_sum _ fun i _ => fm i T).enorm.aemeasurable h0 ENNReal.ofReal_ne_top)
    filter_upwards [hT] with ω hω hE
    have hE' : ε ≤ |T⁻¹ * meanSquare σ ω (pkt σ F w ω) T - 6 * ∫ E, D E ∂(vectorMeasure σ ω (pkt σ F w ω))| := hE
    rw [hω] at hE'
    change ENNReal.ofReal ε ≤ ‖∑ i, f i T ω‖ₑ
    rw [← ofReal_norm, Real.norm_eq_abs]
    exact ENNReal.ofReal_le_ofReal hE'

end

end Anderson3D.Exact
