import Anderson3D.DiffuFinalCor
import Anderson3D.MsdLimit

/-!
# At least linear growth of the mean square displacement

From the diffusion theorem alone. For a packet `ψ` with energies in the window let `X_T = ∑ₓ |x|² |(e^{-iTH} ψ)(x)|²`
(`sqDisp`, a sum in `[0, ∞]`, so nothing is assumed about its finiteness). Then for every `δ > 0`

  `P (X_T / T < 6 ∫ D dμ_ψ - δ) → 0`,

and `6 ∫ D dμ_ψ` is finite, and strictly positive where `ψ ≠ 0`. Here `6 = 2 d` with `d = 3`: the variance is `2 D` in each
coordinate. The packet is not normalized: for `‖ψ‖ = 1` the sum is the mean of `|x|²` in the state `e^{-iTH} ψ`.

* `DiffusesOn.lower` : the statement for one coefficient `D ≤ K`;
* `diffusion_lower : DiffusionLower` : the final theorem, a bounded `D`, packets of norm one, and this lower bound, all for
  the same window, disorder and `D`, without hypotheses.

Proof: test the diffusion theorem with `min (|y|²) R`, first `T → ∞`, then `R → ∞`.

## Not proved here

* **The matching upper bound.** Nothing here excludes that `X_T / T` is much larger than `6 ∫ D dμ_ψ`, or infinite: weak
  convergence does not control the far tail. So this file does not prove `X_T / T → 6 ∫ D dμ_ψ`.
* No fourth moment is used, neither proved nor assumed. From `MsdLimit` only the second moment of the Gaussian law is taken.
* No almost sure statement for all large `T`, and no rate.
* The other items of the list in `DiffuFinalCor`. The lower bound here is the only addition to it.

Where `X_T = ∞` the lower bound is trivially true. The packets of `UnitPackets` are sharp spectral cut-offs of site vectors, and
their second moment is not shown to be finite. Packets of norm one with `X_T < ∞` at every time are in `DiffuFinalFin`.
-/

namespace DiffuSketch

open MeasureTheory Set Filter Topology ProbabilityTheory
open Anderson3D Anderson3D.Corollary Anderson3D.Operator Anderson3D.VectorSpectral Anderson3D.Diffu
open AndersonTools
open scoped ENNReal NNReal

noncomputable section

/-! ## 1. The statements -/

/-- `∑ₓ |x|² |(e^{-iTH} ψ)(x)|²` as a sum in `[0, ∞]`. -/
def sqDisp (σ : ℝ) (ω : Config3D) (ψ : Hilb3D) (T : ℝ) : ℝ≥0∞ :=
  ∑' x : Site3D, ENNReal.ofReal (‖evol σ ω T ψ x‖ ^ 2 * ∑ i, (x i : ℝ) ^ 2)

/-- **At least linear growth** for every packet with energies in `(u, v)`: the slope `6 ∫ D dμ_ψ` is finite, it is positive
where the packet is not zero, and `X_T / T` is not below it by `δ`, up to a probability that tends to zero. -/
def GrowsLinearly (σ u v : ℝ) (D : ℝ → ℝ) : Prop :=
  ∀ ψ : Config3D → Hilb3D, AEStronglyMeasurable ψ bernoulliMeasure3D →
    (∀ᵐ ω ∂bernoulliMeasure3D, ψ ω ∈ range (spectralProj σ ω (measurableSet_Ioo (a := u) (b := v)))) →
    (∀ ω, Integrable D (vectorMeasure σ ω (ψ ω)) ∧ (ψ ω ≠ 0 → 0 < 6 * ∫ E, D E ∂(vectorMeasure σ ω (ψ ω)))) ∧
    ∀ δ : ℝ, 0 < δ → Tendsto (fun T : ℝ => bernoulliMeasure3D {ω | sqDisp σ ω (ψ ω) T / ENNReal.ofReal T <
      ENNReal.ofReal (6 * (∫ E, D E ∂(vectorMeasure σ ω (ψ ω))) - δ)}) atTop (𝓝 0)

/-- The final theorem together with at least linear growth and packets of norm one. -/
def DiffusionLower : Prop :=
  ∀ a b : ℝ, -6 < a → a ≤ b → b < 6 → ∃ u v : ℝ, -6 < u ∧ u < a ∧ b < v ∧ v < 6 ∧
    ∃ σ₀ : ℝ, 0 < σ₀ ∧ ∀ σ : ℝ, 0 < σ → σ < σ₀ →
      ∃ (D : ℝ → ℝ) (K : ℝ), Measurable D ∧ (∀ E, 0 < D E ∧ D E ≤ K) ∧ DiffusesOn σ u v D ∧ UnitPackets σ u v ∧
        GrowsLinearly σ u v D

/-! ## 2. The tests `min (|y|²) R` -/

attribute [local irreducible] vectorMeasure evol

variable {σ u v : ℝ} {D : ℝ → ℝ}

/-- `min (|y|²) R`. -/
def cutSq (R : ℕ) (y : R3) : ℝ := min (nsq y) R

lemma cont_cutSq (R : ℕ) : Continuous (cutSq R) := by unfold cutSq nsq; fun_prop

lemma cutSq_nonneg (R : ℕ) (y : R3) : 0 ≤ cutSq R y := le_min (nsq_nonneg y) (Nat.cast_nonneg R)

lemma cutSq_abs (R : ℕ) (y : R3) : |cutSq R y| ≤ R := by
  rw [abs_of_nonneg (cutSq_nonneg R y)]; exact min_le_right _ _

lemma tendsto_cutSq (y : R3) : Tendsto (fun R => cutSq R y) atTop (𝓝 (nsq y)) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (nsq y)] with R hR
  exact (min_eq_left hR).symm

lemma integrable_nsq {c : ℝ} (hc : c ≠ 0) : Integrable (fun z : R3 => nsq (c • z)) gamma3 :=
  not_imp_comm.1 integral_undef (by rw [integral_nsq_gamma3]; positivity)

lemma tendsto_inner {d : ℝ} (hd : 0 < d) :
    Tendsto (fun R => ∫ z, cutSq R (√(2 * d) • z) ∂gamma3) atTop (𝓝 (6 * d)) := by
  have hc : √(2 * d) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
  have h := tendsto_integral_of_dominated_convergence (μ := gamma3) (F := fun R z => cutSq R (√(2 * d) • z))
    (f := fun z => nsq (√(2 * d) • z)) (fun z => nsq (√(2 * d) • z))
    (fun R => ((cont_cutSq R).comp (continuous_const_smul _)).aestronglyMeasurable) (integrable_nsq hc)
    (fun R => Eventually.of_forall fun z => by
      rw [Real.norm_eq_abs, abs_of_nonneg (cutSq_nonneg _ _)]; exact min_le_left _ _)
    (Eventually.of_forall fun z => tendsto_cutSq _)
  rw [integral_nsq_gamma3, Real.sq_sqrt (by positivity)] at h
  convert h using 2; ring

lemma inner_le {d : ℝ} (hd : 0 < d) (R : ℕ) : ∫ z, cutSq R (√(2 * d) • z) ∂gamma3 ≤ 6 * d := by
  have hc : √(2 * d) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
  have h := integral_mono (μ := gamma3) (f := fun z => cutSq R (√(2 * d) • z)) (g := fun z => nsq (√(2 * d) • z))
    (Integrable.of_bound ((cont_cutSq R).comp (continuous_const_smul _)).aestronglyMeasurable R
      (Eventually.of_forall fun z => cutSq_abs R _)) (integrable_nsq hc) fun z => min_le_left _ _
  rw [integral_nsq_gamma3, Real.sq_sqrt (by positivity)] at h
  exact h.trans_eq (by ring)

/-- The limits for the tests converge to `6 ∫ D dμ_ψ` in every sample. -/
lemma tendsto_limInt {K : ℝ} (hD : Measurable D) (hK : ∀ E, 0 < D E ∧ D E ≤ K) (ω : Config3D) (ψ : Hilb3D) :
    Tendsto (fun R => limInt σ D ω ψ (cutSq R)) atTop (𝓝 (6 * ∫ E, D E ∂(vectorMeasure σ ω ψ))) := by
  rw [← integral_const_mul]
  refine tendsto_integral_of_dominated_convergence (fun _ => 6 * K)
    (fun R => (limInt_inner_meas hD (cont_cutSq R)).aestronglyMeasurable) (integrable_const _)
    (fun R => Eventually.of_forall fun E => ?_) (Eventually.of_forall fun E => tendsto_inner (hK E).1)
  rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun z => cutSq_nonneg _ _)]
  exact (inner_le (hK E).1 R).trans (by linarith [(hK E).2])

/-- The tests are below the second moment. -/
lemma posInt_le_sqDisp (ω : Config3D) (ψ : Hilb3D) {T : ℝ} (hT : 0 < T) (R : ℕ) :
    ENNReal.ofReal (posInt σ ω ψ T (cutSq R)) ≤ sqDisp σ ω ψ T / ENNReal.ofReal T := by
  have h0 : ∀ x : Site3D, 0 ≤ ‖evol σ ω T ψ x‖ ^ 2 * cutSq R (spos T x) := fun x => mul_nonneg (sq_nonneg _) (cutSq_nonneg _ _)
  have hs : Summable fun x : Site3D => ‖evol σ ω T ψ x‖ ^ 2 * cutSq R (spos T x) :=
    Summable.of_nonneg_of_le h0 (fun x => mul_le_mul_of_nonneg_left (min_le_right _ _) (sq_nonneg _))
      ((summable_evol ω ψ T).mul_right (R : ℝ))
  rw [posInt, ENNReal.ofReal_tsum_of_nonneg h0 hs, sqDisp, div_eq_mul_inv, ← ENNReal.tsum_mul_right]
  refine ENNReal.tsum_le_tsum fun x => ?_
  rw [← ENNReal.ofReal_inv_of_pos hT, ← ENNReal.ofReal_mul (mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun i _ => sq_nonneg _)),
    mul_assoc]
  refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ((min_le_left _ _).trans_eq ?_) (sq_nonneg _))
  have h1 : (√T)⁻¹ ^ 2 = T⁻¹ := by rw [inv_pow, Real.sq_sqrt hT.le]
  simp only [nsq, spos, mul_pow, h1]
  rw [← Finset.mul_sum, mul_comm]

/-! ## 3. The lower bound -/

/-- **At least linear growth** from diffusion with a bounded coefficient. -/
theorem DiffusesOn.lower {K : ℝ} (hD : Measurable D) (hK : ∀ E, 0 < D E ∧ D E ≤ K) (h : DiffusesOn σ u v D) :
    GrowsLinearly σ u v D := by
  intro ψ hψ hr
  have hD0 : ∀ E, 0 < D E := fun E => (hK E).1
  have hDK : ∀ E, |D E| ≤ K := fun E => by rw [abs_of_pos (hD0 E)]; exact (hK E).2
  have hi : ∀ ω, Integrable D (vectorMeasure σ ω (ψ ω)) := fun ω =>
    Integrable.of_bound hD.aestronglyMeasurable K (Eventually.of_forall hDK)
  refine ⟨fun ω => ⟨hi ω, fun h0 => mul_pos (by norm_num) ?_⟩, fun δ hδ => ?_⟩
  · rw [integral_pos_iff_support_of_nonneg (fun E => (hD0 E).le) (hi ω),
      show Function.support D = univ from eq_univ_of_forall fun E => (hD0 E).ne', vectorMeasure_univ, ENNReal.ofReal_pos]
    exact pow_pos (norm_pos_iff.2 h0) 2
  have hp : ∀ R : ℕ, Tendsto (fun T : ℝ => bernoulliMeasure3D {ω | δ / 2 ≤
      |posInt σ ω (ψ ω) T (cutSq R) - limInt σ D ω (ψ ω) (cutSq R)|}) atTop (𝓝 0) := fun R => by
    have h1 := h ψ hψ hr (cutSq R) (cont_cutSq R) ⟨R, cutSq_abs R⟩ (δ / 2) (by positivity)
    simp only [inner_heat hD0 (cont_cutSq R)] at h1
    exact h1
  -- the second limit, in probability
  have hm : AEMeasurable (fun ω => (ω, ψ ω)) bernoulliMeasure3D := aemeasurable_id.prodMk hψ.aemeasurable
  have hq : Tendsto (fun R : ℕ => bernoulliMeasure3D {ω | δ / 2 ≤
      ‖limInt σ D ω (ψ ω) (cutSq R) - 6 * ∫ E, D E ∂(vectorMeasure σ ω (ψ ω))‖}) atTop (𝓝 0) := by
    refine tendstoInMeasure_iff_norm.1 (tendstoInMeasure_of_tendsto_ae (fun R => ?_)
      (Eventually.of_forall fun ω => tendsto_limInt hD hK ω (ψ ω))) (δ / 2) (by positivity)
    exact ((meas_vmInt2 (limInt_inner_meas hD (cont_cutSq R)) (limInt_inner_le (cutSq_abs R))).comp_aemeasurable hm).aestronglyMeasurable
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  have hε2 : 0 < ε / 2 := ENNReal.half_pos hε.ne'
  obtain ⟨R, hR⟩ := ((ENNReal.tendsto_nhds_zero.1 hq) (ε / 2) hε2).exists
  filter_upwards [(ENNReal.tendsto_nhds_zero.1 (hp R)) (ε / 2) hε2, eventually_gt_atTop 0] with T hT hT0
  refine (measure_mono fun ω hω => ?_).trans ((measure_union_le _ _).trans ((add_le_add hT hR).trans_eq (ENNReal.add_halves ε)))
  by_contra hc
  rw [mem_union, not_or] at hc
  have h1 : |posInt σ ω (ψ ω) T (cutSq R) - limInt σ D ω (ψ ω) (cutSq R)| < δ / 2 := not_le.1 hc.1
  have h2 : |limInt σ D ω (ψ ω) (cutSq R) - 6 * ∫ E, D E ∂(vectorMeasure σ ω (ψ ω))| < δ / 2 := not_le.1 hc.2
  refine absurd hω (not_lt.2 ((ENNReal.ofReal_le_ofReal ?_).trans (posInt_le_sqDisp ω (ψ ω) hT0 R)))
  linarith [(abs_lt.1 h1).1, (abs_lt.1 h2).1]

theorem lower_of_bounded (h : DiffusionBounded) : DiffusionLower := by
  intro a b ha hab hb
  obtain ⟨u, v, h1, h2, h3, h4, σ₀, h5, h⟩ := h a b ha hab hb
  refine ⟨u, v, h1, h2, h3, h4, σ₀, h5, fun σ g1 g2 => ?_⟩
  obtain ⟨D, K, d1, d2, d3, -, d4⟩ := h σ g1 g2
  exact ⟨D, K, d1, d2, d3, d4, d3.lower d1 d2⟩

/-- **The final theorem with at least linear growth**, without hypotheses. The matching upper bound is not claimed. -/
theorem diffusion_lower : DiffusionLower := lower_of_bounded diffusion_bounded

end

end DiffuSketch
