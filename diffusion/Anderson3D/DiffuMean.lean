import Anderson3D.DiffuResp
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.MeasureTheory.Order.Group.Lattice

set_option linter.unusedSectionVars false

/-!
# Diffusion, analytic part: first means on retained pairs

Calculus for `RunData.MeanLe`, and `mean_of_ultra`: a bound that holds, for every fixed (sample, energy), along every
ultrafilter on which the environments converge to the ergodic law, holds in first mean.
-/

namespace Anderson3D.Diffu

open MeasureTheory Set Filter Topology ProbabilityTheory Anderson3D AndersonTools Anderson3D.Operator TrialUpdates
open scoped BigOperators ENNReal

noncomputable section

namespace RunData

variable {σ u v : ℝ} {R : RunData σ u v}

/-- Length of the window. -/
def ℓ (_R : RunData σ u v) : ℝ := max (v - u) 0

lemma ℓ_nonneg : 0 ≤ R.ℓ := le_max_right _ _

lemma Q_univ (hB : R.Basic) : R.Q univ = ENNReal.ofReal R.ℓ := by
  have := hB.prob
  rw [Q, ← univ_prod_univ, Measure.prod_prod, measure_univ, one_mul, Measure.restrict_apply_univ, Real.volume_Ioo, ℓ]
  rcases le_total (v - u) 0 with h | h
  · rw [max_eq_right h, ENNReal.ofReal_of_nonpos h, ENNReal.ofReal_zero]
  · rw [max_eq_left h]

lemma Q_fin (hB : R.Basic) : IsFiniteMeasure R.Q := ⟨by rw [Q_univ hB]; exact ENNReal.ofReal_lt_top⟩

lemma MeanLe.mono {n : ℕ} {f g : R.Ω → ℝ → ℝ} {a b : ℝ} (h : R.MeanLe n f a) (hg : ∀ z ∈ R.S n, g z.1 z.2 ≤ f z.1 z.2) (hab : a ≤ b) :
    R.MeanLe n g b := by
  obtain ⟨F, h1, h2, h3, h4⟩ := h
  exact ⟨F, h1, h2, fun z hz => (hg z hz).trans (h3 z hz), h4.trans (ENNReal.ofReal_le_ofReal hab)⟩

lemma MeanLe.add {n : ℕ} {f g : R.Ω → ℝ → ℝ} {a b : ℝ} (hf : R.MeanLe n f a) (hg : R.MeanLe n g b) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    R.MeanLe n (fun ω E => f ω E + g ω E) (a + b) := by
  obtain ⟨F, h1, h2, h3, h4⟩ := hf
  obtain ⟨G, k1, k2, k3, k4⟩ := hg
  refine ⟨fun z => F z + G z, h1.add k1, fun z => add_nonneg (h2 z) (k2 z), fun z hz => add_le_add (h3 z hz) (k3 z hz), ?_⟩
  simp only [ENNReal.ofReal_add (h2 _) (k2 _)]
  rw [lintegral_add_left h1.ennreal_ofReal, ENNReal.ofReal_add ha hb]
  exact add_le_add h4 k4

lemma MeanLe.smul {n : ℕ} {f : R.Ω → ℝ → ℝ} {a c : ℝ} (hf : R.MeanLe n f a) (hc : 0 ≤ c) :
    R.MeanLe n (fun ω E => c * f ω E) (c * a) := by
  obtain ⟨F, h1, h2, h3, h4⟩ := hf
  refine ⟨fun z => c * F z, h1.const_mul c, fun z => mul_nonneg hc (h2 z), fun z hz => mul_le_mul_of_nonneg_left (h3 z hz) hc, ?_⟩
  simp only [ENNReal.ofReal_mul hc]
  rw [lintegral_const_mul _ h1.ennreal_ofReal]
  gcongr

lemma MeanLe.const (hB : R.Basic) (n : ℕ) {c : ℝ} (hc : 0 ≤ c) : R.MeanLe n (fun _ _ => c) (c * R.ℓ) := by
  refine ⟨fun _ => c, measurable_const, fun _ => hc, fun _ _ => le_rfl, ?_⟩
  rw [lintegral_const, Q_univ hB, ENNReal.ofReal_mul hc]

lemma meanLe_of_lintegral {n : ℕ} {f : R.Ω × ℝ → ℝ} (hf : Measurable f) (h0 : ∀ z, 0 ≤ f z) (hS : MeasurableSet (R.S n)) {c : ℝ}
    (h : ∫⁻ z in R.S n, ENNReal.ofReal (f z) ∂R.Q ≤ ENNReal.ofReal c) : R.MeanLe n (fun ω E => f (ω, E)) c := by
  refine ⟨(R.S n).indicator f, hf.indicator hS, fun z => indicator_nonneg (fun z _ => h0 z) z, fun z hz => by
    rw [indicator_of_mem hz], ?_⟩
  refine le_trans (le_of_eq ?_) h
  rw [← lintegral_indicator hS]
  refine lintegral_congr fun z => ?_
  by_cases hz : z ∈ R.S n
  · rw [indicator_of_mem hz, indicator_of_mem hz]
  · rw [indicator_of_notMem hz, indicator_of_notMem hz, ENNReal.ofReal_zero]

/-- Small in first mean as `n → ∞`. -/
def Neg0 (R : RunData σ u v) (f : ℕ → R.Ω → ℝ → ℝ) : Prop := ∀ ε > 0, ∀ᶠ n in atTop, R.MeanLe n (f n) ε

/-- Small in first mean as `n → ∞`, then `s → ∞`. -/
def Van (R : RunData σ u v) (f : ℕ → ℕ → R.Ω → ℝ → ℝ) : Prop := ∀ ε > 0, ∀ᶠ s in atTop, ∀ᶠ n in atTop, R.MeanLe n (f s n) ε

lemma Neg0.van {f : ℕ → R.Ω → ℝ → ℝ} (h : R.Neg0 f) : R.Van fun _ n => f n := fun ε hε => Eventually.of_forall fun _ => h ε hε

lemma Van.neg0 {f : ℕ → ℕ → R.Ω → ℝ → ℝ} (h : R.Van f) {g : ℕ → R.Ω → ℝ → ℝ}
    (hg : ∀ᶠ s in atTop, ∀ᶠ n in atTop, ∀ z ∈ R.S n, g n z.1 z.2 ≤ f s n z.1 z.2) : R.Neg0 g := fun ε hε => by
  obtain ⟨s, h1, h2⟩ := ((h ε hε).and hg).exists
  filter_upwards [h1, h2] with n h3 h4
  exact h3.mono h4 le_rfl

lemma Van.mono {f g : ℕ → ℕ → R.Ω → ℝ → ℝ} (h : R.Van f)
    (hg : ∀ᶠ s in atTop, ∀ᶠ n in atTop, ∀ z ∈ R.S n, g s n z.1 z.2 ≤ f s n z.1 z.2) : R.Van g := fun ε hε => by
  filter_upwards [h ε hε, hg] with s h1 h2
  filter_upwards [h1, h2] with n h3 h4
  exact h3.mono h4 le_rfl

lemma Van.add {f g : ℕ → ℕ → R.Ω → ℝ → ℝ} (hf : R.Van f) (hg : R.Van g) : R.Van fun s n ω E => f s n ω E + g s n ω E := fun ε hε => by
  filter_upwards [hf (ε / 2) (by positivity), hg (ε / 2) (by positivity)] with s h1 h2
  filter_upwards [h1, h2] with n h3 h4
  exact (h3.add h4 (by positivity) (by positivity)).mono (fun _ _ => le_rfl) (by linarith)

lemma Van.smul {f : ℕ → ℕ → R.Ω → ℝ → ℝ} (hf : R.Van f) {c : ℝ} (hc : 0 ≤ c) : R.Van fun s n ω E => c * f s n ω E := fun ε hε => by
  filter_upwards [hf (ε / (c + 1)) (by positivity)] with s h1
  filter_upwards [h1] with n h3
  refine (h3.smul hc).mono (fun _ _ => le_rfl) ?_
  rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith

lemma Van.sum {ι : Type*} (t : Finset ι) {f : ι → ℕ → ℕ → R.Ω → ℝ → ℝ} (hB : R.Basic) (hf : ∀ i ∈ t, R.Van (f i)) :
    R.Van fun s n ω E => ∑ i ∈ t, f i s n ω E := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    intro ε hε
    refine Eventually.of_forall fun s => Eventually.of_forall fun n => ?_
    exact (MeanLe.const hB n le_rfl).mono (fun _ _ => by simp) (by simpa using hε.le)
  | insert a t ha ih =>
    have := (hf a (Finset.mem_insert_self a t)).add (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))
    simpa only [Finset.sum_insert ha] using this

/-- A deterministic null sequence. -/
lemma Van.det (hB : R.Basic) {a : ℕ → ℝ} (ha : Tendsto a atTop (𝓝 0)) : R.Van fun s _ _ _ => a s := fun ε hε => by
  have := (ha.mul_const (R.ℓ + 1))
  rw [zero_mul] at this
  have h0 := (ha.abs.mul_const (R.ℓ + 1)); rw [abs_zero, zero_mul] at h0
  filter_upwards [h0.eventually (gt_mem_nhds hε)] with s hs
  refine Eventually.of_forall fun n => (MeanLe.const hB n (abs_nonneg (a s))).mono (fun _ _ => le_abs_self _) ?_
  have := R.ℓ_nonneg
  have := abs_nonneg (a s)
  nlinarith

lemma Neg0.det (hB : R.Basic) {a : ℕ → ℝ} (ha : Tendsto a atTop (𝓝 0)) : R.Neg0 fun n _ _ => a n := fun ε hε => by
  have h0 := (ha.abs.mul_const (R.ℓ + 1)); rw [abs_zero, zero_mul] at h0
  filter_upwards [h0.eventually (gt_mem_nhds hε)] with n hs
  refine (MeanLe.const hB n (abs_nonneg (a n))).mono (fun _ _ => le_abs_self _) ?_
  have := R.ℓ_nonneg
  have := abs_nonneg (a n)
  nlinarith

lemma Van.sqrt (hB : R.Basic) {f : ℕ → ℕ → R.Ω → ℝ → ℝ} (hf : R.Van f) : R.Van fun s n ω E => √(f s n ω E) := fun ε hε => by
  set c := ε / (2 * (R.ℓ + 1)) with hc
  have hℓ := R.ℓ_nonneg
  have hc0 : 0 < c := by positivity
  filter_upwards [hf (c * (ε / 2)) (by positivity)] with s h1
  filter_upwards [h1] with n h2
  obtain ⟨F, a1, a2, a3, a4⟩ := h2
  have h3 : R.MeanLe n (fun ω E => c + c⁻¹ * F (ω, E)) (c * R.ℓ + c⁻¹ * (c * (ε / 2))) :=
    (MeanLe.const hB n hc0.le).add ((show R.MeanLe n (fun ω E => F (ω, E)) _ from ⟨F, a1, a2, fun _ _ => le_rfl, a4⟩).smul (inv_nonneg.2 hc0.le))
      (by positivity) (by positivity)
  refine h3.mono (fun z hz => ?_) ?_
  · refine (Real.sqrt_le_sqrt (a3 z hz)).trans (Real.sqrt_le_iff.2 ⟨by have := a2 z; positivity, ?_⟩)
    have h4 : (0 : ℝ) ≤ c⁻¹ * F z := by have := a2 z; positivity
    have h5 : F z = c * (c⁻¹ * F z) := by field_simp
    change F z ≤ (c + c⁻¹ * F z) ^ 2
    nlinarith
  · have : c * R.ℓ ≤ ε / 2 := by
      rw [hc, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) two_pos]; nlinarith
    have : c⁻¹ * (c * (ε / 2)) = ε / 2 := by field_simp
    linarith

/-- Deviation of an empirical average from the limit law. -/
def dev (R : RunData σ u v) (n : ℕ) (G : C(R.Env, ℝ)) (z : R.Ω × ℝ) : ℝ :=
  |avg (R.L n) (fun x => G (R.X n z.1 z.2 x)) - ∫ y, G y ∂(R.law z.2)|

lemma dev_nonneg (n : ℕ) (G : C(R.Env, ℝ)) (z : R.Ω × ℝ) : 0 ≤ R.dev n G z := abs_nonneg _

lemma avg_meas {n : ℕ} {f : R.Ω × ℝ → Torus3D (R.L n) → ℝ} (h : ∀ x, Measurable fun z => f z x) : Measurable fun z => avg (R.L n) (f z) := by
  unfold avg; exact (Finset.measurable_sum _ fun x _ => h x).const_mul _

lemma law_meas [IsMarkovKernel R.law] {G : ℝ × R.Env → ℝ} (hG : Measurable G) : Measurable fun z : R.Ω × ℝ => ∫ y, G (z.2, y) ∂(R.law z.2) :=
  ((hG.stronglyMeasurable.integral_kernel_prod_right' (κ := R.law)).measurable).comp measurable_snd

lemma dev_meas (hB : R.Basic) [IsMarkovKernel R.law] (n : ℕ) (G : C(R.Env, ℝ)) : Measurable (R.dev n G) := by
  refine Measurable.abs (Measurable.sub (avg_meas fun x => G.continuous.measurable.comp (hB.X_meas n x)) ?_)
  exact law_meas (G := fun q => G q.2) (G.continuous.measurable.comp measurable_snd)

lemma dev_le [IsMarkovKernel R.law] (n : ℕ) (G : C(R.Env, ℝ)) (z : R.Ω × ℝ) : R.dev n G z ≤ 2 * ‖G‖ := by
  have h1 : |avg (R.L n) (fun x => G (R.X n z.1 z.2 x))| ≤ ‖G‖ := by
    refine abs_le.2 ⟨?_, avg_le_of fun x => (le_abs_self _).trans (G.norm_coe_le_norm _)⟩
    rw [← avg_const (L := R.L n) (-‖G‖)]
    exact avg_mono fun x => (abs_le.1 (G.norm_coe_le_norm _)).1
  have h2 : |∫ y, G y ∂(R.law z.2)| ≤ ‖G‖ := by
    have := norm_integral_le_of_norm_le_const (μ := R.law z.2) (Eventually.of_forall G.norm_coe_le_norm)
    simpa using this
  refine (abs_sub _ _).trans (by linarith)

/-- Convergence on a dense family gives convergence for all tests. -/
lemma dev_dense [IsMarkovKernel R.law] {z : R.Ω × ℝ} {l : Filter ℕ}
    (h : ∀ i, Tendsto (fun n => R.dev n (TopologicalSpace.denseSeq C(R.Env, ℝ) i) z) l (𝓝 0)) (G : C(R.Env, ℝ)) :
    Tendsto (fun n => R.dev n G z) l (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨i, hi⟩ := (TopologicalSpace.denseRange_denseSeq C(R.Env, ℝ)).exists_dist_lt G (show 0 < ε / 3 by positivity)
  filter_upwards [(h i).eventually (gt_mem_nhds (show 0 < ε / 3 by positivity))] with n hn
  have h1 : R.dev n G z ≤ R.dev n (TopologicalSpace.denseSeq C(R.Env, ℝ) i) z +
      R.dev n (G - TopologicalSpace.denseSeq C(R.Env, ℝ) i) z := by
    set H := TopologicalSpace.denseSeq C(R.Env, ℝ) i
    have e1 : avg (R.L n) (fun x => (G - H) (R.X n z.1 z.2 x)) = avg (R.L n) (fun x => G (R.X n z.1 z.2 x)) - avg (R.L n) fun x => H (R.X n z.1 z.2 x) := by
      simp only [avg, ContinuousMap.sub_apply, Finset.sum_sub_distrib, mul_sub]
    have e2 : ∫ y, (G - H) y ∂(R.law z.2) = ∫ y, G y ∂(R.law z.2) - ∫ y, H y ∂(R.law z.2) := by
      simp only [ContinuousMap.sub_apply]
      exact integral_sub (G.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
        (H.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    rw [dev, dev, dev, e1, e2]
    refine le_trans (le_of_eq ?_) (abs_add_le _ _)
    congr 1; ring
  have h2 := dev_le n (G - TopologicalSpace.denseSeq C(R.Env, ℝ) i) z
  rw [← dist_eq_norm] at h2
  rw [Real.dist_0_eq_abs, abs_of_nonneg (dev_nonneg _ _ _)]
  linarith

/-- Summary deviation. -/
def dv (R : RunData σ u v) (n : ℕ) (z : R.Ω × ℝ) : ℝ≥0∞ :=
  ∑' i, ENNReal.ofReal ((1 / 2) ^ i * (2 * ‖TopologicalSpace.denseSeq C(R.Env, ℝ) i‖ + 1)⁻¹ * R.dev n (TopologicalSpace.denseSeq C(R.Env, ℝ) i) z)

lemma dv_tendsto (hB : R.Basic) {δ : ℕ → ℝ} (hP : R.Prefix δ) : Tendsto (fun n => ∫⁻ z in R.S n, R.dv n z ∂R.Q) atTop (𝓝 0) := by
  have := hP.markov
  have := Q_fin hB
  have hw : ∀ i, 0 ≤ (1 / 2 : ℝ) ^ i * (2 * ‖TopologicalSpace.denseSeq C(R.Env, ℝ) i‖ + 1)⁻¹ := fun i => by positivity
  have e : ∀ n, ∫⁻ z in R.S n, R.dv n z ∂R.Q = ∑' i, ENNReal.ofReal ((1 / 2) ^ i * (2 * ‖TopologicalSpace.denseSeq C(R.Env, ℝ) i‖ + 1)⁻¹) *
      ∫⁻ z in R.S n, ENNReal.ofReal (R.dev n (TopologicalSpace.denseSeq C(R.Env, ℝ) i) z) ∂R.Q := fun n => by
    unfold dv
    rw [lintegral_tsum fun i => (((dev_meas hB n _).const_mul _).ennreal_ofReal).aemeasurable]
    refine tsum_congr fun i => ?_
    simp only [ENNReal.ofReal_mul (hw i)]
    exact lintegral_const_mul _ (dev_meas hB n _).ennreal_ofReal
  simp only [e]
  simp only [← lintegral_count]
  have hz : ∫⁻ _ : ℕ, (0 : ℝ≥0∞) ∂Measure.count = 0 := lintegral_zero
  rw [← hz]
  refine tendsto_lintegral_of_dominated_convergence (fun i => ENNReal.ofReal ((1 / 2) ^ i) * R.Q univ) (fun _ => measurable_from_top)
    (fun n => Eventually.of_forall fun i => ?_) ?_ (Eventually.of_forall fun i => ?_)
  · have h1 : ∫⁻ z in R.S n, ENNReal.ofReal (R.dev n (TopologicalSpace.denseSeq C(R.Env, ℝ) i) z) ∂R.Q ≤
        ENNReal.ofReal (2 * ‖TopologicalSpace.denseSeq C(R.Env, ℝ) i‖ + 1) * R.Q univ := by
      refine (setLIntegral_le_lintegral _ _).trans ?_
      rw [← lintegral_const]
      exact lintegral_mono fun z => ENNReal.ofReal_le_ofReal ((dev_le n _ z).trans (by linarith))
    refine (mul_le_mul_right h1 _).trans ?_
    rw [← mul_assoc, ← ENNReal.ofReal_mul (hw i)]
    refine le_of_eq ?_
    congr 2
    field_simp
  · rw [lintegral_count, ENNReal.tsum_mul_right]
    refine ENNReal.mul_ne_top ?_ (measure_ne_top _ _)
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun i => by positivity) summable_geometric_two]
    exact ENNReal.ofReal_ne_top
  · have := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal ((1 / 2) ^ i * (2 * ‖TopologicalSpace.denseSeq C(R.Env, ℝ) i‖ + 1)⁻¹))
      (hP.conv (TopologicalSpace.denseSeq C(R.Env, ℝ) i)) (Or.inr ENNReal.ofReal_ne_top)
    rwa [mul_zero] at this

/-- **From ultrafilters to first means.** -/
theorem mean_of_ultra (hB : R.Basic) {δ : ℕ → ℝ} (hP : R.Prefix δ) {h : ℕ → R.Ω × ℝ → ℝ} (hm : ∀ n, Measurable (h n))
    {B a : ℝ} (ha : 0 ≤ a) (hb : ∀ n, ∀ z ∈ R.S n, h n z ≤ B)
    (H : ∀ z : R.Ω × ℝ, z.2 ∈ Ioo u v → ∀ 𝒰 : Ultrafilter ℕ, (𝒰 : Filter ℕ) ≤ atTop → (∀ᶠ n in 𝒰, z ∈ R.S n) →
      EnvSeq (R.law z.2) 𝒰 R.L (fun n => R.X n z.1 z.2) → ∀ᶠ n in 𝒰, h n z ≤ a) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, R.MeanLe n (fun ω E => h n (ω, E)) (a * R.ℓ + ε) := by
  have := hP.markov
  have := hB.prob
  have := Q_fin hB
  set g : ℕ → R.Ω × ℝ → ℝ := fun n => (R.S n).indicator fun z => max (h n z - a) 0 with hg
  have hgm : ∀ n, Measurable (g n) := fun n => (((hm n).sub_const a).max measurable_const).indicator (hB.S_meas n)
  have hg0 : ∀ n z, 0 ≤ g n z := fun n z => indicator_nonneg (fun _ _ => le_max_right _ _) z
  -- it suffices that the integrals of `g` tend to zero
  suffices hsuff : Tendsto (fun n => ∫⁻ z, ENNReal.ofReal (g n z) ∂R.Q) atTop (𝓝 0) by
    filter_upwards [hsuff.eventually (ge_mem_nhds (ENNReal.ofReal_pos.2 hε))] with n hn
    have h1 : R.MeanLe n (fun ω E => g n (ω, E)) ε := ⟨g n, hgm n, hg0 n, fun _ _ => le_rfl, hn⟩
    refine ((MeanLe.const hB n ha).add h1 (mul_nonneg ha R.ℓ_nonneg) hε.le).mono (fun z hz => ?_) le_rfl
    change h n z ≤ a + (R.S n).indicator (fun z => max (h n z - a) 0) z
    rw [indicator_of_mem hz]
    have := le_max_left (h n z - a) 0
    linarith
  refine tendsto_of_subseq_tendsto fun ns hns => ?_
  -- a subsequence on which the deviations are summable
  have hd := (dv_tendsto hB hP).comp hns
  have hex : ∀ k : ℕ, ∃ j, k ≤ j ∧ ∫⁻ z in R.S (ns j), R.dv (ns j) z ∂R.Q ≤ ENNReal.ofReal ((1 / 2) ^ k) := fun k => by
    have := (hd.eventually (ge_mem_nhds (ENNReal.ofReal_pos.2 (show (0 : ℝ) < (1 / 2) ^ k by positivity)))).and (eventually_ge_atTop k)
    obtain ⟨j, h1, h2⟩ := this.exists
    exact ⟨j, h2, h1⟩
  choose ms hms1 hms2 using hex
  have hmst : Tendsto ms atTop atTop := tendsto_atTop_mono hms1 tendsto_id
  refine ⟨ms, ?_⟩
  set φ : ℕ → ℕ := fun k => ns (ms k) with hφ
  have hφt : Tendsto φ atTop atTop := hns.comp hmst
  have hdvm : ∀ n, Measurable (R.dv n) := fun n => Measurable.tsum fun i => ((dev_meas hB n _).const_mul _).ennreal_ofReal
  have hae : ∀ᵐ z ∂R.Q, Tendsto (fun k => (R.S (φ k)).indicator (R.dv (φ k)) z) atTop (𝓝 0) := by
    have h1 : ∫⁻ z, ∑' k, (R.S (φ k)).indicator (R.dv (φ k)) z ∂R.Q ≠ ∞ := by
      rw [lintegral_tsum fun k => ((hdvm _).indicator (hB.S_meas _)).aemeasurable]
      refine ne_top_of_le_ne_top (b := ∑' k : ℕ, ENNReal.ofReal ((1 / 2) ^ k)) ?_ (ENNReal.tsum_le_tsum fun k => ?_)
      · rw [← ENNReal.ofReal_tsum_of_nonneg (fun i => by positivity) summable_geometric_two]; exact ENNReal.ofReal_ne_top
      · rw [lintegral_indicator (hB.S_meas _)]; exact hms2 k
    filter_upwards [ae_lt_top (Measurable.tsum fun k => (hdvm _).indicator (hB.S_meas _)) h1] with z hz
    exact ENNReal.tendsto_atTop_zero_of_tsum_ne_top hz.ne
  have hwin : ∀ᵐ z ∂R.Q, z.2 ∈ Ioo u v := by
    have : R.Q {z | z.2 ∈ Ioo u v}ᶜ = 0 := by
      have e : {z : R.Ω × ℝ | z.2 ∈ Ioo u v}ᶜ = univ ×ˢ (Ioo u v)ᶜ := by ext z; simp
      rw [e, Q, Measure.prod_prod, Measure.restrict_apply measurableSet_Ioo.compl, compl_inter_self, measure_empty, mul_zero]
    exact this
  have hpt : ∀ᵐ z ∂R.Q, Tendsto (fun k => ENNReal.ofReal (g (φ k) z)) atTop (𝓝 0) := by
    filter_upwards [hae, hwin] with z hz hzw
    refine tendsto_order.2 ⟨fun _ h => absurd h not_lt_zero, fun η hη => ?_⟩
    by_contra hcon
    rw [Filter.not_eventually] at hcon
    set l : Filter ℕ := atTop ⊓ 𝓟 {k | ¬ ENNReal.ofReal (g (φ k) z) < η} with hl
    have hlne : l.NeBot := frequently_mem_iff_neBot.1 hcon
    let 𝒱 : Ultrafilter ℕ := Ultrafilter.of l
    have h𝒱 : (𝒱 : Filter ℕ) ≤ l := Ultrafilter.of_le l
    have h𝒱a : (𝒱 : Filter ℕ) ≤ atTop := h𝒱.trans inf_le_left
    have hbad : ∀ᶠ k in 𝒱, ¬ ENNReal.ofReal (g (φ k) z) < η := h𝒱 (mem_inf_of_right (mem_principal_self _))
    have hSk : ∀ᶠ k in 𝒱, z ∈ R.S (φ k) := hbad.mono fun k hk => by
      by_contra hzS
      refine hk ?_
      have : g (φ k) z = 0 := indicator_of_notMem hzS _
      rw [this, ENNReal.ofReal_zero]; exact hη
    have hdv : Tendsto (fun k => R.dv (φ k) z) 𝒱 (𝓝 0) := by
      refine (hz.mono_left h𝒱a).congr' (hSk.mono fun k hk => ?_)
      rw [indicator_of_mem hk]
    have hdev : ∀ i, Tendsto (fun k => R.dev (φ k) (TopologicalSpace.denseSeq C(R.Env, ℝ) i) z) 𝒱 (𝓝 0) := fun i => by
      set w := (1 / 2 : ℝ) ^ i * (2 * ‖TopologicalSpace.denseSeq C(R.Env, ℝ) i‖ + 1)⁻¹ with hw
      have hw0 : 0 < w := by positivity
      have h1 : Tendsto (fun k => ENNReal.ofReal (w * R.dev (φ k) (TopologicalSpace.denseSeq C(R.Env, ℝ) i) z)) 𝒱 (𝓝 0) :=
        tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hdv (fun _ => zero_le) fun k =>
          ENNReal.le_tsum (f := fun i => ENNReal.ofReal ((1 / 2) ^ i * (2 * ‖TopologicalSpace.denseSeq C(R.Env, ℝ) i‖ + 1)⁻¹ *
            R.dev (φ k) (TopologicalSpace.denseSeq C(R.Env, ℝ) i) z)) i
      have h2 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h1
      have h3 := h2.const_mul w⁻¹
      rw [ENNReal.toReal_zero, mul_zero] at h3
      refine h3.congr fun k => ?_
      rw [Function.comp_apply, ENNReal.toReal_ofReal (mul_nonneg hw0.le (dev_nonneg _ _ _)), inv_mul_cancel_left₀ hw0.ne']
    let 𝒰 : Ultrafilter ℕ := 𝒱.map φ
    have h𝒰 : (𝒰 : Filter ℕ) ≤ atTop := by
      rw [Ultrafilter.coe_map]; exact hφt.mono_left h𝒱a
    have hSU : ∀ᶠ n in 𝒰, z ∈ R.S n := by
      rw [Ultrafilter.coe_map, eventually_map]; exact hSk
    have hEnv : EnvSeq (R.law z.2) 𝒰 R.L (fun n => R.X n z.1 z.2) := by
      refine ⟨hP.ergodic z.2 hzw, fun n x w => hP.equivar n z.1 z.2 x w, fun G => ?_⟩
      have h1 : Tendsto (fun n => R.dev n G z) 𝒰 (𝓝 0) := by
        refine dev_dense (fun i => ?_) G
        rw [Ultrafilter.coe_map, tendsto_map'_iff]; exact hdev i
      exact tendsto_iff_norm_sub_tendsto_zero.2 h1
    have h2 := H z hzw 𝒰 h𝒰 hSU hEnv
    rw [Ultrafilter.coe_map, eventually_map] at h2
    obtain ⟨k, hk1, hk2⟩ := (h2.and hbad).exists
    refine hk2 ?_
    have : g (φ k) z = 0 := by
      by_cases hzS : z ∈ R.S (φ k)
      · change (R.S (φ k)).indicator (fun z => max (h (φ k) z - a) 0) z = 0
        rw [indicator_of_mem hzS, max_eq_right (by linarith)]
      · exact indicator_of_notMem hzS _
    rw [this, ENNReal.ofReal_zero]; exact hη
  have hfin := tendsto_lintegral_of_dominated_convergence (μ := R.Q) (F := fun k z => ENNReal.ofReal (g (φ k) z)) (f := fun _ => 0)
    (fun _ => ENNReal.ofReal |B|) (fun k => (hgm _).ennreal_ofReal) (fun k => Eventually.of_forall fun z => ENNReal.ofReal_le_ofReal ?_)
    (by rw [lintegral_const]; exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)) hpt
  · rwa [lintegral_zero] at hfin
  · by_cases hzS : z ∈ R.S (φ k)
    · change (R.S (φ k)).indicator (fun z => max (h (φ k) z - a) 0) z ≤ _
      rw [indicator_of_mem hzS]
      have := hb (φ k) z hzS
      exact max_le (by have := le_abs_self B; linarith) (abs_nonneg _)
    · refine le_trans (le_of_eq (indicator_of_notMem hzS _)) (abs_nonneg _)

end RunData

end

end Anderson3D.Diffu
