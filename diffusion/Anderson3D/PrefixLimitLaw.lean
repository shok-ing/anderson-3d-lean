import Anderson3D.PrefixErgodic
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
import Mathlib.Topology.Metrizable.Urysohn

set_option linter.unusedSectionVars false

/-!
# The limit law of the environment: existence, stationarity, ergodicity

`X n ω x` is the environment seen from the site `x` of the torus of side `L n`, with values in a compact space on
which `ℤ³` acts.  Hypotheses: the action is respected (`equivar`), and every continuous function of the environment
is a limit in mean of local fields along the run (`loc`).  So the local fields need not be functions of the
environment, and the approximation may fail on a set of (sample, root) of small measure (`approx_of_bad`);
`EnvRun.of_uniform` is the case of uniform approximation.

* `exists_limit_law`: there is one probability law `μ` on the space of environments such that the empirical
  laws over the torus converge to `μ` in mean for every continuous function; `μ` is invariant and ergodic under
  `ℤ³`.  The grids are fixed and not random: invariance comes from the average over the root, not from the law
  of the run.

No `sorry`, no custom axioms.
-/

namespace Anderson3D.PrefixTree

open MeasureTheory Set Filter Topology
open Anderson3D Anderson3D.Operator Anderson3D.Diffu
open scoped BoundedContinuousFunction

noncomputable section

variable {ι Ω : Type*} [MeasurableSpace Ω] {l : Filter ι} {P : Measure Ω} [IsProbabilityMeasure P] {L : ι → ℕ}
  [∀ n, NeZero (L n)]
  {Env : Type*} [TopologicalSpace Env] [CompactSpace Env] [T2Space Env] [SecondCountableTopology Env]
  [MeasurableSpace Env] [BorelSpace Env] [AddAction Site3D Env] [ContinuousConstVAdd Site3D Env]

/-- What the run gives: measurable environments, covariance, and local fields. -/
structure EnvRun (l : Filter ι) (P : Measure Ω) (L : ι → ℕ) [∀ n, NeZero (L n)]
    (X : ∀ n, Ω → Torus3D (L n) → Env) : Prop where
  meas : ∀ n x, Measurable fun ω => X n ω x
  equivar : ∀ n ω x (w : Site3D), X n ω (x + projTorus (L n) w) = w +ᵥ X n ω x
  loc : ∀ G : C(Env, ℝ), ∀ ε > 0, ∃ (f : ∀ n, Ω → Torus3D (L n) → ℝ) (M c : ℝ), LocalField l P L f M c ∧
    ∀ᶠ n in l, ∫ ω, avg (L n) (fun x => |G (X n ω x) - f n ω x|) ∂P ≤ ε

/-- A bound of a continuous function. -/
lemma exists_abs_le (G : C(Env, ℝ)) : ∃ K, ∀ y, |G y| ≤ K := by
  obtain ⟨K, hK⟩ := (isCompact_range G.continuous).isBounded.exists_norm_le
  exact ⟨K, fun y => hK _ ⟨y, rfl⟩⟩

lemma integrable_cont {μ : Measure Env} [IsFiniteMeasure μ] (G : C(Env, ℝ)) : Integrable G μ := by
  obtain ⟨K, hK⟩ := exists_abs_le G
  exact .of_bound G.continuous.measurable.aestronglyMeasurable K (ae_of_all _ hK)

/-- The law of the environment seen from a uniform root. -/
def rootLaw (P : Measure Ω) (L : ℕ) [NeZero L] (X : Ω → Torus3D L → Env) : Measure Env :=
  ENNReal.ofReal ((L : ℝ) ^ 3)⁻¹ • ∑ x, P.map fun ω => X ω x

lemma rootLaw_prob {L : ℕ} [NeZero L] {X : Ω → Torus3D L → Env} (hX : ∀ x, Measurable fun ω => X ω x) :
    IsProbabilityMeasure (rootLaw P L X) := by
  constructor
  have h1 : ∀ x, (P.map fun ω => X ω x) univ = 1 := fun x => by
    rw [Measure.map_apply (hX x) .univ, preimage_univ, measure_univ]
  rw [rootLaw, Measure.smul_apply, Measure.finsetSum_apply]
  simp only [h1]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, smul_eq_mul, ← ENNReal.ofReal_natCast, card_torus3,
    ← ENNReal.ofReal_mul (inv_vol_pos L).le, inv_mul_cancel₀ (inv_pos.mp (inv_vol_pos L)).ne', ENNReal.ofReal_one]

lemma integral_rootLaw {L : ℕ} [NeZero L] {X : Ω → Torus3D L → Env} (hX : ∀ x, Measurable fun ω => X ω x)
    (G : C(Env, ℝ)) : ∫ y, G y ∂(rootLaw P L X) = ∫ ω, avg L (fun x => G (X ω x)) ∂P := by
  have hp : ∀ x, IsProbabilityMeasure (P.map fun ω => X ω x) := fun x =>
    by
    constructor
    rw [Measure.map_apply (hX x) .univ, preimage_univ, measure_univ]
  obtain ⟨K, hK⟩ := exists_abs_le G
  rw [rootLaw, integral_smul_measure, integral_finsetSum_measure fun x _ => integrable_cont G,
    ENNReal.toReal_ofReal (inv_vol_pos L).le, smul_eq_mul]
  unfold avg
  rw [integral_const_mul, integral_finsetSum]
  · congr 1
    exact Finset.sum_congr rfl fun x _ =>
      integral_map (hX x).aemeasurable G.continuous.measurable.aestronglyMeasurable
  · exact fun x _ => .of_bound (G.continuous.measurable.comp (hX x)).aestronglyMeasurable K (ae_of_all _ fun ω => hK _)

section Main

variable {X : ∀ n, Ω → Torus3D (L n) → Env}

/-- Convergence in mean of the empirical laws to `μ`. -/
def EmpTo (l : Filter ι) (P : Measure Ω) (L : ι → ℕ) [∀ n, NeZero (L n)] (X : ∀ n, Ω → Torus3D (L n) → Env)
    (μ : Measure Env) : Prop :=
  ∀ G : C(Env, ℝ), Tendsto (fun n => ∫ ω, |avg (L n) (fun x => G (X n ω x)) - ∫ y, G y ∂μ| ∂P) l (𝓝 0)

lemma avg_abs_le {L : ℕ} [NeZero L] {f : Torus3D L → ℝ} {K : ℝ} (h : ∀ x, |f x| ≤ K) : |avg L f| ≤ K :=
  (abs_avg_le f).trans ((avg_le h).trans_eq (avg_const' K))

lemma measurable_avg {L : ℕ} [NeZero L] {f : Ω → Torus3D L → ℝ} (h : ∀ x, Measurable fun ω => f ω x) :
    Measurable fun ω => avg L (f ω) := (Finset.measurable_fun_sum _ fun x _ => h x).const_mul _

lemma integrable_avg {L : ℕ} [NeZero L] {f : Ω → Torus3D L → ℝ} (h : ∀ x, Measurable fun ω => f ω x) {K : ℝ}
    (hK : ∀ ω x, |f ω x| ≤ K) : Integrable (fun ω => avg L (f ω)) P :=
  .of_bound (measurable_avg h).aestronglyMeasurable K (ae_of_all _ fun ω => avg_abs_le (hK ω))

/-- **Approximation off a small set.**  If `|g - f| ≤ ε` off `bad` and `|g - f| ≤ K` on `bad`, the mean distance is at
most `ε + K · (share of bad pairs)`. -/
lemma approx_of_bad {L : ℕ} [NeZero L] {g f : Ω → Torus3D L → ℝ} (hg : ∀ x, Measurable fun ω => g ω x)
    (hf : ∀ x, Measurable fun ω => f ω x) {bad : Torus3D L → Set Ω} (hb : ∀ x, MeasurableSet (bad x)) {ε K : ℝ}
    (hε : 0 ≤ ε) (hK : ∀ ω x, |g ω x - f ω x| ≤ K) (h : ∀ x, ∀ ω ∉ bad x, |g ω x - f ω x| ≤ ε) :
    ∫ ω, avg L (fun x => |g ω x - f ω x|) ∂P ≤ ε + K * avg L fun x => P.real (bad x) := by
  have hK0 : ∀ ω x, |(|g ω x - f ω x|)| ≤ K := fun ω x => by rw [abs_abs]; exact hK ω x
  have hi : ∀ x, Integrable (fun ω => |g ω x - f ω x|) P := fun x =>
    .of_bound (measurable_norm.comp ((hg x).sub (hf x))).aestronglyMeasurable K (ae_of_all _ fun ω => hK0 ω x)
  have h1 : ∀ x, ∫ ω, |g ω x - f ω x| ∂P ≤ ε + K * P.real (bad x) := fun x => by
    have h2 : ∀ ω, |g ω x - f ω x| ≤ ε + (bad x).indicator (fun _ => K) ω := fun ω => by
      by_cases hω : ω ∈ bad x
      · rw [indicator_of_mem hω]; linarith [hK ω x]
      · rw [indicator_of_notMem hω, add_zero]; exact h x ω hω
    have h3 : Integrable ((bad x).indicator fun _ : Ω => K) P := (integrable_const K).indicator (hb x)
    refine (integral_mono (hi x) ((integrable_const ε).add h3) h2).trans_eq ?_
    rw [integral_add' (integrable_const ε) h3, integral_const, probReal_univ, one_smul, integral_indicator (hb x),
      setIntegral_const, smul_eq_mul, mul_comm]
  unfold avg
  rw [integral_const_mul, integral_finsetSum _ fun x _ => hi x]
  refine (avg_le (L := L) h1).trans_eq ?_
  rw [avg_add', avg_mul, avg_const']; rfl

/-- The case of uniform approximation by functions of the environment. -/
lemma EnvRun.of_uniform (meas : ∀ n x, Measurable fun ω => X n ω x)
    (equivar : ∀ n ω x (w : Site3D), X n ω (x + projTorus (L n) w) = w +ᵥ X n ω x)
    (loc : ∀ G : C(Env, ℝ), ∀ ε > 0, ∃ F : C(Env, ℝ), (∀ y, |G y - F y| ≤ ε) ∧
      ∃ M c, LocalField l P L (fun n ω x => F (X n ω x)) M c) : EnvRun l P L X where
  meas := meas
  equivar := equivar
  loc := fun G ε hε => by
    obtain ⟨F, hF, M, c, hc⟩ := loc G ε hε
    refine ⟨_, M, c, hc, Filter.Eventually.of_forall fun n => ?_⟩
    have h1 : ∀ ω, |avg (L n) (fun x => |G (X n ω x) - F (X n ω x)|)| ≤ ε := fun ω =>
      avg_abs_le fun x => by rw [abs_abs]; exact hF _
    refine (integral_mono_of_nonneg (ae_of_all _ fun ω => (abs_nonneg _).trans (abs_avg_le _)) (integrable_const ε)
      (ae_of_all _ fun ω => (le_abs_self _).trans (h1 ω))).trans_eq ?_
    rw [integral_const, probReal_univ, one_smul]

/-- The distance of the average of `G` from a number, through a local field. -/
lemma dev_le {L : ℕ} [NeZero L] {Y : Ω → Torus3D L → Env} (hY : ∀ x, Measurable fun ω => Y ω x) (G : C(Env, ℝ))
    {f : Ω → Torus3D L → ℝ} (hf : ∀ x, Measurable fun ω => f ω x) {M : ℝ} (hM : ∀ ω x, |f ω x| ≤ M) (c a : ℝ) :
    ∫ ω, |avg L (fun x => G (Y ω x)) - a| ∂P ≤
      ∫ ω, avg L (fun x => |G (Y ω x) - f ω x|) ∂P + ∫ ω, |avg L (f ω) - c| ∂P + |c - a| := by
  obtain ⟨K, hK⟩ := exists_abs_le G
  have hG : ∀ x, Measurable fun ω => G (Y ω x) := fun x => G.continuous.measurable.comp (hY x)
  have i1 : Integrable (fun ω => avg L fun x => G (Y ω x)) P := integrable_avg hG fun ω x => hK _
  have i2 : Integrable (fun ω => avg L (f ω)) P := integrable_avg hf hM
  have i3 : Integrable (fun ω => avg L fun x => |G (Y ω x) - f ω x|) P :=
    integrable_avg (fun x => measurable_norm.comp ((hG x).sub (hf x))) (K := K + M) fun ω x => by
      rw [abs_abs]; exact (abs_sub _ _).trans (add_le_add (hK _) (hM ω x))
  have h1 : ∀ ω, |avg L (fun x => G (Y ω x)) - a| ≤
      (avg L (fun x => |G (Y ω x) - f ω x|) + |avg L (f ω) - c|) + |c - a| := fun ω => by
    have h2 : |avg L (fun x => G (Y ω x)) - avg L (f ω)| ≤ avg L fun x => |G (Y ω x) - f ω x| := by
      rw [← avg_sub']; exact abs_avg_le _
    have h3 := abs_sub_le (avg L fun x => G (Y ω x)) (avg L (f ω)) a
    have h4 := abs_sub_le (avg L (f ω)) c a
    linarith
  have i4 : Integrable (fun ω => |avg L (f ω) - c|) P := (i2.sub (integrable_const c)).abs
  refine (integral_mono (i1.sub (integrable_const a)).abs ((i3.add i4).add (integrable_const _)) h1).trans_eq ?_
  rw [integral_add' (i3.add i4) (integrable_const _), integral_add' i3 i4, integral_const, probReal_univ, one_smul]

/-- **Existence.** -/
theorem EnvRun.exists_law (h : EnvRun l P L X) [NeBot l] (hL : Tendsto L l atTop) :
    ∃ μ : Measure Env, IsProbabilityMeasure μ ∧ EmpTo l P L X μ := by
  let ν : ι → ProbabilityMeasure Env := fun n => ⟨rootLaw P (L n) (X n), rootLaw_prob (h.meas n)⟩
  let U : Ultrafilter ι := Ultrafilter.of l
  obtain ⟨μ, -, hμ⟩ := isCompact_univ.ultrafilter_le_nhds (U.map ν) (by simp)
  have hμ' : Tendsto ν U (𝓝 μ) := hμ
  refine ⟨(μ : Measure Env), inferInstance, fun G => ?_⟩
  -- the constants of the local fields are close to the integral
  have key : ∀ (f : ∀ n, Ω → Torus3D (L n) → ℝ) (M c ε : ℝ), LocalField l P L f M c →
      (∀ᶠ n in l, ∫ ω, avg (L n) (fun x => |G (X n ω x) - f n ω x|) ∂P ≤ ε) →
      |c - ∫ y, G y ∂(μ : Measure Env)| ≤ ε := by
    intro f M c ε hf hε
    have h1 : Tendsto (fun n => ∫ y, G y ∂(ν n : Measure Env)) U (𝓝 (∫ y, G y ∂(μ : Measure Env))) :=
      (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hμ') (BoundedContinuousFunction.mkOfCompact G)
    have h2 : Tendsto (fun n => |c - ∫ y, G y ∂(ν n : Measure Env)|) U (𝓝 |c - ∫ y, G y ∂(μ : Measure Env)|) :=
      (h1.const_sub c).abs
    have h3 : Tendsto (fun n => ε + ∫ ω, |avg (L n) (f n ω) - c| ∂P) U (𝓝 (ε + 0)) :=
      ((hf.torus hL).const_add ε).mono_left (Ultrafilter.of_le l)
    rw [add_zero] at h3
    refine le_of_tendsto_of_tendsto h2 h3 ((hε.filter_mono (Ultrafilter.of_le l)).mono fun n hn => ?_)
    change |c - ∫ y, G y ∂(rootLaw P (L n) (X n))| ≤ _
    obtain ⟨K, hK⟩ := exists_abs_le G
    have hi : Integrable (fun ω => avg (L n) fun x => G (X n ω x)) P :=
      integrable_avg (fun x => G.continuous.measurable.comp (h.meas n x)) fun ω x => hK _
    have h4 : ∫ ω, avg (L n) (fun x => G (X n ω x)) ∂P - c = ∫ ω, (avg (L n) (fun x => G (X n ω x)) - c) ∂P := by
      rw [integral_sub hi (integrable_const c), integral_const, probReal_univ, one_smul]
    rw [integral_rootLaw (h.meas n), abs_sub_comm, h4]
    have h5 := dev_le (P := P) (h.meas n) G (hf.meas n) (hf.bdd n) c c
    rw [sub_self, abs_zero, add_zero] at h5
    exact abs_integral_le_integral_abs.trans (h5.trans (by linarith))
  refine tendsto_order.mpr ⟨fun b hb => Filter.Eventually.of_forall fun n =>
    hb.trans_le (integral_nonneg fun ω => abs_nonneg _), fun b hb => ?_⟩
  obtain ⟨f, M, c, hc, hf⟩ := h.loc G (b / 4) (by positivity)
  have hcG := key f M c _ hc hf
  filter_upwards [(hc.torus hL).eventually_lt_const (show (0 : ℝ) < b / 4 by positivity), hf] with n hn hfn
  have h1 := dev_le (P := P) (h.meas n) G (hc.meas n) (hc.bdd n) c (∫ y, G y ∂(μ : Measure Env))
  linarith

/-- The mean of a continuous function over the roots converges. -/
lemma EmpTo.mean (h : EnvRun l P L X) {μ : Measure Env} [IsProbabilityMeasure μ] (hμ : EmpTo l P L X μ)
    (G : C(Env, ℝ)) : Tendsto (fun n => ∫ ω, avg (L n) (fun x => G (X n ω x)) ∂P) l (𝓝 (∫ y, G y ∂μ)) := by
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero (fun n => dist_nonneg) (fun n => ?_) (hμ G)
  obtain ⟨K, hK⟩ := exists_abs_le G
  have hi : Integrable (fun ω => avg (L n) fun x => G (X n ω x)) P :=
    .of_bound (measurable_avg fun x => G.continuous.measurable.comp (h.meas n x)).aestronglyMeasurable K
      (ae_of_all _ fun ω => avg_abs_le fun x => hK _)
  rw [Real.dist_eq]
  have h3 : ∫ ω, avg (L n) (fun x => G (X n ω x)) ∂P - ∫ y, G y ∂μ =
      ∫ ω, (avg (L n) (fun x => G (X n ω x)) - ∫ y, G y ∂μ) ∂P := by
    rw [integral_sub hi (integrable_const _), integral_const, probReal_univ, one_smul]
  rw [h3]
  exact abs_integral_le_integral_abs

/-- **Stationarity.** -/
theorem EmpTo.stationary (h : EnvRun l P L X) [NeBot l] {μ : Measure Env} [IsProbabilityMeasure μ]
    (hμ : EmpTo l P L X μ) (u : Site3D) : MeasurePreserving (fun y : Env => u +ᵥ y) μ μ := by
  have : TopologicalSpace.MetrizableSpace Env := TopologicalSpace.metrizableSpace_of_t3_secondCountable Env
  have hu : Continuous fun y : Env => u +ᵥ y := continuous_const_vadd u
  refine ⟨hu.measurable, ?_⟩
  have hp : IsProbabilityMeasure (μ.map fun y : Env => u +ᵥ y) := by
    constructor
    rw [Measure.map_apply hu.measurable .univ, preimage_univ, measure_univ]
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun g => ?_
  rw [integral_map hu.measurable.aemeasurable g.continuous.measurable.aestronglyMeasurable]
  let G : C(Env, ℝ) := g.toContinuousMap
  have h1 := EmpTo.mean h hμ (G.comp ⟨fun y => u +ᵥ y, hu⟩)
  have h2 := EmpTo.mean h hμ G
  have h3 : ∀ n, ∫ ω, avg (L n) (fun x => (G.comp ⟨fun y => u +ᵥ y, hu⟩) (X n ω x)) ∂P =
      ∫ ω, avg (L n) (fun x => G (X n ω x)) ∂P := fun n => by
    congr 1
    funext ω
    rw [← avg_translate (fun x => G (X n ω x)) (projTorus (L n) u)]
    congr 1
    funext x
    rw [h.equivar]; rfl
  simp only [h3] at h1
  exact tendsto_nhds_unique h1 h2

/-- **Ergodicity.** -/
theorem EmpTo.ergodic (h : EnvRun l P L X) [NeBot l] (hL : Tendsto L l atTop) {μ : Measure Env}
    [IsProbabilityMeasure μ] (hμ : EmpTo l P L X μ) : ErgodicLaw μ := by
  have : TopologicalSpace.MetrizableSpace Env := TopologicalSpace.metrizableSpace_of_t3_secondCountable Env
  refine ⟨inferInstance, EmpTo.stationary h hμ, fun s hs hinv => ?_⟩
  classical
  set f : Env → ℝ := s.indicator fun _ => 1 with hf
  have hfi : Integrable f μ := (integrable_const (1 : ℝ)).indicator hs
  have hfinv : ∀ (u : Site3D) y, f (u +ᵥ y) = f y := fun u y => by
    have h1 : u +ᵥ y ∈ s ↔ y ∈ s := by
      constructor
      · intro hy; rw [← hinv u]; exact hy
      · intro hy; rw [← hinv u] at hy; exact hy
    rw [hf]
    by_cases hy : y ∈ s
    · rw [indicator_of_mem hy, indicator_of_mem (h1.mpr hy)]
    · rw [indicator_of_notMem hy, indicator_of_notMem fun h2 => hy (h1.mp h2)]
  -- `f` is close to constants
  have hconst : ∀ ε > 0, ∃ c : ℝ, ∫ y, |f y - c| ∂μ ≤ ε := by
    intro ε hε
    obtain ⟨g, hg, hgi⟩ := hfi.exists_boundedContinuous_integral_sub_le (ε := ε / 4) (by positivity)
    let F : C(Env, ℝ) := g.toContinuousMap
    obtain ⟨fl, M, c, hc, hfl⟩ := h.loc F (ε / 4) (by positivity)
    have hFi : Integrable F μ := integrable_cont F
    have h1 : ∫ y, |f y - F y| ∂μ ≤ ε / 2 := (show ∫ y, |f y - F y| ∂μ ≤ ε / 4 from hg).trans (by linarith)
    obtain ⟨q, hq, hev⟩ := hc.cube hL (show 0 < ε / 4 by positivity)
    -- the average of `F` over a cube of translations
    let A : C(Env, ℝ) := ⟨fun y => cavgR fun w : Cube q => F (cubeVec w +ᵥ y), by
      unfold cavgR
      exact continuous_const.mul (continuous_finsetSum _ fun w _ => F.continuous.comp (continuous_const_vadd _))⟩
    let B : C(Env, ℝ) := ⟨fun y => |A y - c|, (A.continuous.sub continuous_const).abs⟩
    have h4 : ∫ y, |A y - c| ∂μ ≤ ε / 2 := by
      refine le_of_tendsto (EmpTo.mean h hμ B) ((hev.and hfl).mono fun n hn => ?_)
      obtain ⟨K, hK⟩ := exists_abs_le F
      have hFm : ∀ x, Measurable fun ω => F (X n ω x) := fun x => F.continuous.measurable.comp (h.meas n x)
      have hM : ∀ ω x, |F (X n ω x) - fl n ω x| ≤ K + M := fun ω x =>
        (abs_sub _ _).trans (add_le_add (hK _) (hc.bdd n ω x))
      have i1 : Integrable (fun ω => avg (L n) fun x => |F (X n ω x) - fl n ω x|) P :=
        integrable_avg (fun x => measurable_norm.comp ((hFm x).sub (hc.meas n x))) (K := K + M) fun ω x => by
          rw [abs_abs]; exact hM ω x
      have hcm : ∀ x, Measurable fun ω => |cavgR (fun w : Cube q => fl n ω (x + projTorus (L n) (cubeVec w))) - c| :=
        fun x => measurable_norm.comp (((Finset.measurable_fun_sum _ fun w _ => hc.meas n _).const_mul _).sub_const c)
      have i2 : Integrable (fun ω => avg (L n) fun x =>
          |cavgR (fun w : Cube q => fl n ω (x + projTorus (L n) (cubeVec w))) - c|) P :=
        integrable_avg hcm (K := M + |c|) fun ω x => by
          rw [abs_abs]
          refine (abs_sub _ _).trans (add_le_add ((abs_cavgR_le _).trans ?_) le_rfl)
          exact (cavgR_le fun w => hc.bdd n ω _).trans_eq (cavgR_const hq M)
      have h2 : ∀ ω, avg (L n) (fun x => B (X n ω x)) ≤ avg (L n) (fun x => |F (X n ω x) - fl n ω x|) +
          avg (L n) fun x => |cavgR (fun w : Cube q => fl n ω (x + projTorus (L n) (cubeVec w))) - c| := fun ω => by
        rw [← avg_cavgR hq fun x => |F (X n ω x) - fl n ω x|, ← avg_add']
        refine avg_le fun x => ?_
        change |cavgR (fun w : Cube q => F (cubeVec w +ᵥ X n ω x)) - c| ≤ _
        simp only [← h.equivar]
        refine (abs_sub_le _ (cavgR fun w : Cube q => fl n ω (x + projTorus (L n) (cubeVec w))) _).trans
          (add_le_add ?_ le_rfl)
        rw [← cavgR_sub]
        exact abs_cavgR_le _
      have i3 : Integrable (fun ω => avg (L n) fun x => B (X n ω x)) P := by
        obtain ⟨K', hK'⟩ := exists_abs_le B
        exact integrable_avg (fun x => B.continuous.measurable.comp (h.meas n x)) fun ω x => hK' _
      refine (integral_mono i3 (i1.add i2) h2).trans ?_
      rw [integral_add' i1 i2]
      linarith [hn.1, hn.2]
    have h5 : ∫ y, |f y - A y| ∂μ ≤ ε / 2 := by
      have h6 : ∀ y, |f y - A y| ≤ cavgR fun w : Cube q => |f (cubeVec w +ᵥ y) - F (cubeVec w +ᵥ y)| := fun y => by
        refine le_trans (le_of_eq ?_) (abs_cavgR_le _)
        rw [cavgR_sub]
        simp only [hfinv]
        rw [cavgR_const hq]; rfl
      have h7 : ∀ w : Cube q, Integrable (fun y => |f (cubeVec w +ᵥ y) - F (cubeVec w +ᵥ y)|) μ := fun w =>
        (EmpTo.stationary h hμ (cubeVec w)).integrable_comp_of_integrable (hfi.sub hFi).abs
      have h8 : ∀ w : Cube q, ∫ y, |f (cubeVec w +ᵥ y) - F (cubeVec w +ᵥ y)| ∂μ = ∫ y, |f y - F y| ∂μ := fun w => by
        have h9 := EmpTo.stationary h hμ (cubeVec w)
        rw [← integral_map (f := fun y => |f y - F y|) h9.measurable.aemeasurable
          (h9.map_eq.symm ▸ (hfi.sub hFi).abs.aestronglyMeasurable), h9.map_eq]
      refine (integral_mono (hfi.sub (integrable_cont A)).abs
        ((integrable_finsetSum _ fun w _ => h7 w).const_mul _) h6).trans ?_
      rw [integral_const_mul, integral_finsetSum _ fun w _ => h7 w]
      simp only [h8]
      exact (cavgR_const hq _).trans_le h1
    refine ⟨c, ?_⟩
    have h10 : ∀ y, |f y - c| ≤ |f y - A y| + |A y - c| := fun y => abs_sub_le _ _ _
    refine (integral_mono (hfi.sub (integrable_const c)).abs ((hfi.sub (integrable_cont A)).abs.add
      ((integrable_cont A).sub (integrable_const c)).abs) h10).trans ?_
    have h13 : Integrable (fun y => |f y - A y|) μ := (hfi.sub (integrable_cont A)).abs
    have h14 : Integrable (fun y => |A y - c|) μ := ((integrable_cont A).sub (integrable_const c)).abs
    refine (integral_add h13 h14).trans_le ?_
    linarith
  -- so its values `0` and `1` cannot both have positive mass
  have hsum : ∀ c : ℝ, ∫ y, |f y - c| ∂μ = μ.real s * |1 - c| + μ.real sᶜ * |c| := by
    intro c
    have h13 : Integrable (fun y => |f y - c|) μ := (hfi.sub (integrable_const c)).abs
    rw [← integral_add_compl hs h13]
    congr 1
    · rw [setIntegral_congr_fun hs (g := fun _ => |1 - c|) fun y hy => by
        rw [hf, indicator_of_mem hy]]
      rw [setIntegral_const, smul_eq_mul]
    · rw [setIntegral_congr_fun hs.compl (g := fun _ => |c|) fun y hy => by
        rw [hf, indicator_of_notMem hy, zero_sub, abs_neg]]
      rw [setIntegral_const, smul_eq_mul]
  by_contra hne
  push Not at hne
  have ha : 0 < μ.real s := ENNReal.toReal_pos hne.1 (measure_ne_top _ _)
  have hb : 0 < μ.real sᶜ := ENNReal.toReal_pos hne.2 (measure_ne_top _ _)
  set m := min (μ.real s) (μ.real sᶜ) with hm
  have hm0 : 0 < m := lt_min ha hb
  obtain ⟨c, hc⟩ := hconst (m / 2) (by positivity)
  rw [hsum] at hc
  have h1 : m * |1 - c| ≤ μ.real s * |1 - c| := mul_le_mul_of_nonneg_right (min_le_left _ _) (abs_nonneg _)
  have h2 : m * |c| ≤ μ.real sᶜ * |c| := mul_le_mul_of_nonneg_right (min_le_right _ _) (abs_nonneg _)
  have h3 : 1 ≤ |1 - c| + |c| := by
    have := abs_add_le (1 - c) c
    rwa [sub_add_cancel, abs_one] at this
  nlinarith

/-- **The limit law of the environment.**  One law, convergence in mean of the empirical laws, stationarity and
ergodicity. -/
theorem exists_limit_law (h : EnvRun l P L X) [NeBot l] (hL : Tendsto L l atTop) :
    ∃ μ : Measure Env, EmpTo l P L X μ ∧ ErgodicLaw μ := by
  obtain ⟨μ, hp, hμ⟩ := h.exists_law hL
  exact ⟨μ, hμ, hμ.ergodic h hL⟩

/-- The limit law is unique. -/
theorem EmpTo.unique (h : EnvRun l P L X) [NeBot l] {μ μ' : Measure Env} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure μ'] (hμ : EmpTo l P L X μ) (hμ' : EmpTo l P L X μ') : μ = μ' := by
  have : TopologicalSpace.MetrizableSpace Env := TopologicalSpace.metrizableSpace_of_t3_secondCountable Env
  exact ext_of_forall_integral_eq_of_IsFiniteMeasure fun g =>
    tendsto_nhds_unique (EmpTo.mean h hμ g.toContinuousMap) (EmpTo.mean h hμ' g.toContinuousMap)

end Main

end

end Anderson3D.PrefixTree
