import Anderson3D.PrefixTree
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli

/-!
# Convergence of the law of the output

* `law_tendsto`: the inputs of all horizons live on one probability space.  If almost surely the input is
  eventually the limit input, and the output converges for every input, then the law of the output converges
  weakly.  Limit thresholds, tied or not, play no role here: they were handled by the choice of `κ`.
* `law_tendsto_of_mass`: the same from the convergence of the point masses, without a coupling and for every
  filter (Scheffé).  The limit masses must add up to one, i.e. no input mass escapes.
* `flips_eventually`: independent flips whose probabilities depend on the horizon, with a common summable
  bound: almost surely all flips of all times are eventually those of the limit.
* `prefix_law`: a countable family of tame outputs; one countable set of factors is excluded, and for every
  other factor the law of the output converges, for every coupled input.
* `tendsto_mean_of_classes`: means over the torus from the means of the residue classes;
* `avg_sq_le`, `tendsto_avg_sq`: averages over the torus of quantities with finite range converge in `L²`.

No `sorry`, no custom axioms.
-/

namespace Anderson3D.PrefixTree

open Filter Topology Set MeasureTheory
open scoped BoundedContinuousFunction

variable {X S α Ω : Type*} {l : Filter X} {C : Set ℝ}

/-! ## Coupled inputs -/

section Coupled

variable [TopologicalSpace α] [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- **Convergence of the law of the output**, coupled inputs from a countable set. -/
theorem law_tendsto [Countable S] [MeasurableSpace S] [DiscreteMeasurableSpace S] [l.IsCountablyGenerated]
    {I : X → Ω → S} {I₀ : Ω → S} (hI : ∀ x, Measurable (I x)) (hev : ∀ᵐ ω ∂μ, ∀ᶠ x in l, I x ω = I₀ ω)
    {out : X → S → α} {out₀ : S → α} (hout : ∀ s, Tendsto (fun x => out x s) l (𝓝 (out₀ s))) (G : α →ᵇ ℝ) :
    Tendsto (fun x => ∫ ω, G (out x (I x ω)) ∂μ) l (𝓝 (∫ ω, G (out₀ (I₀ ω)) ∂μ)) := by
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => ‖G‖) (Eventually.of_forall fun x => ?_)
    (Eventually.of_forall fun x => ae_of_all _ fun ω => G.norm_coe_le_norm _) (integrable_const _) ?_
  · have h1 : Measurable fun s => G (out x s) := .of_discrete
    exact (h1.comp (hI x)).aestronglyMeasurable
  · filter_upwards [hev] with ω hω
    refine ((G.continuous.tendsto _).comp (hout (I₀ ω))).congr' ?_
    filter_upwards [hω] with x hx
    simp only [Function.comp_apply, hx]

end Coupled

/-! ## Point masses -/

/-- **Convergence of the law from the convergence of the point masses.**  `w x` are the probabilities of the
inputs at `x`. -/
theorem law_tendsto_of_mass [TopologicalSpace α] {w : X → S → ℝ} {w₀ : S → ℝ} (hw : ∀ x s, 0 ≤ w x s)
    (hw1 : ∀ x, HasSum (w x) 1) (hw₀ : ∀ s, 0 ≤ w₀ s) (hw₀1 : HasSum w₀ 1)
    (hlim : ∀ s, Tendsto (fun x => w x s) l (𝓝 (w₀ s)))
    {out : X → S → α} {out₀ : S → α} (hout : ∀ s, Tendsto (fun x => out x s) l (𝓝 (out₀ s))) (G : α →ᵇ ℝ) :
    Tendsto (fun x => ∑' s, w x s * G (out x s)) l (𝓝 (∑' s, w₀ s * G (out₀ s))) := by
  -- outside a finite set `F` the contribution is at most `‖G‖` times the remaining mass
  have hsum : ∀ (v : S → ℝ) (o : S → α), (∀ s, 0 ≤ v s) → HasSum v 1 → ∀ F : Finset S,
      |∑' s, v s * G (o s) - ∑ s ∈ F, v s * G (o s)| ≤ ‖G‖ * (1 - ∑ s ∈ F, v s) := fun v o hv h1 F => by
    have hb : ∀ s, ‖v s * G (o s)‖ ≤ ‖G‖ * v s := fun s => by
      rw [norm_mul, Real.norm_of_nonneg (hv s), mul_comm]
      exact mul_le_mul_of_nonneg_right (G.norm_coe_le_norm _) (hv s)
    have hs : Summable fun s => v s * G (o s) := .of_norm_bounded (h1.summable.mul_left _) hb
    have h2 := hs.sum_add_tsum_subtype_compl F
    have h3 := h1.summable.sum_add_tsum_subtype_compl F
    rw [h1.tsum_eq] at h3
    have h4 : ∑' s, v s * G (o s) - ∑ s ∈ F, v s * G (o s) = ∑' s : {s // s ∉ F}, v s * G (o s) := by
      linarith
    rw [h4, show 1 - ∑ s ∈ F, v s = ∑' s : {s // s ∉ F}, v s by linarith, ← tsum_mul_left]
    have h5 : Summable fun s : {s // s ∉ F} => ‖G‖ * v s := (h1.summable.subtype _).mul_left ‖G‖
    exact tsum_of_norm_bounded h5.hasSum fun s => hb s
  rw [Metric.tendsto_nhds]
  intro ε hε
  set M := ‖G‖ + 1 with hM
  have hM0 : 0 < M := by positivity
  obtain ⟨F, hF⟩ : ∃ F : Finset S, 1 - ε / (4 * M) < ∑ s ∈ F, w₀ s :=
    (hw₀1.eventually_const_lt (by have : 0 < ε / (4 * M) := by positivity
                                  linarith)).exists
  have h1 : Tendsto (fun x => ∑ s ∈ F, w x s) l (𝓝 (∑ s ∈ F, w₀ s)) := tendsto_finsetSum _ fun s _ => hlim s
  have h2 : Tendsto (fun x => ∑ s ∈ F, w x s * G (out x s)) l (𝓝 (∑ s ∈ F, w₀ s * G (out₀ s))) :=
    tendsto_finsetSum _ fun s _ => (hlim s).mul ((G.continuous.tendsto _).comp (hout s))
  filter_upwards [h1.eventually_const_lt hF, (Metric.tendsto_nhds.1 h2) (ε / 4) (by positivity)] with x h3 h4
  rw [Real.dist_eq] at h4 ⊢
  have h5 := hsum (w x) (out x) (hw x) (hw1 x) F
  have h6 := hsum w₀ out₀ hw₀ hw₀1 F
  have hq : M * (ε / (4 * M)) = ε / 4 := by field_simp
  have h7 : ‖G‖ * (1 - ∑ s ∈ F, w x s) ≤ ε / 4 := by
    have h8 : ∑ s ∈ F, w x s ≤ 1 := sum_le_hasSum F (fun s _ => hw x s) (hw1 x)
    calc ‖G‖ * (1 - ∑ s ∈ F, w x s) ≤ M * (ε / (4 * M)) :=
          mul_le_mul (by rw [hM]; linarith) (by linarith) (by linarith) hM0.le
      _ = ε / 4 := hq
  have h8 : ‖G‖ * (1 - ∑ s ∈ F, w₀ s) ≤ ε / 4 := by
    have h9 : ∑ s ∈ F, w₀ s ≤ 1 := sum_le_hasSum F (fun s _ => hw₀ s) hw₀1
    calc ‖G‖ * (1 - ∑ s ∈ F, w₀ s) ≤ M * (ε / (4 * M)) :=
          mul_le_mul (by rw [hM]; linarith) (by linarith) (by linarith) hM0.le
      _ = ε / 4 := hq
  rw [abs_le] at h5 h6
  rw [abs_lt] at h4 ⊢
  constructor <;> linarith [h4.1, h4.2, h5.1, h5.2, h6.1, h6.2]

/-! ## Flips -/

/-- **Flips with changing probabilities.**  The flip `i` occurs if `U i < p x i`.  If the probabilities
converge and have a common summable bound, then almost surely, from some `x` on, all flips are those of the
limit.  Independence is not needed. -/
theorem flips_eventually {ι : Type*} [Countable ι] [MeasurableSpace Ω] {μ : Measure Ω} {U : ι → Ω → ℝ}
    (hU : ∀ i c, μ {ω | U i ω < c} ≤ ENNReal.ofReal c) (hU0 : ∀ i c, μ {ω | U i ω = c} = 0)
    {p : X → ι → ℝ} {p₀ b : ι → ℝ} (hp : ∀ i, Tendsto (fun x => p x i) l (𝓝 (p₀ i)))
    (hb0 : ∀ i, 0 ≤ b i) (hb : Summable b) (hpb : ∀ᶠ x in l, ∀ i, p x i ≤ b i) (hp₀b : ∀ i, p₀ i ≤ b i) :
    ∀ᵐ ω ∂μ, {i | U i ω < p₀ i}.Finite ∧ ∀ᶠ x in l, ∀ i, (U i ω < p x i ↔ U i ω < p₀ i) := by
  have h1 : ∀ᵐ ω ∂μ, {i | ω ∈ {ω | U i ω < b i}}.Finite := by
    refine ae_finite_setOfPred_mem (ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum fun i => hU i (b i)))
    rw [← ENNReal.ofReal_tsum_of_nonneg hb0 hb]
    exact ENNReal.ofReal_ne_top
  have h2 : ∀ᵐ ω ∂μ, ∀ i, U i ω ≠ p₀ i := ae_all_iff.2 fun i => by
    rw [ae_iff]; simpa using hU0 i (p₀ i)
  filter_upwards [h1, h2] with ω hfin hne
  refine ⟨hfin.subset fun i hi => lt_of_lt_of_le hi (hp₀b i), ?_⟩
  have h3 : ∀ᶠ x in l, ∀ i ∈ hfin.toFinset, (U i ω < p x i ↔ U i ω < p₀ i) :=
    (Finset.eventually_all _).2 fun i _ => by
      rcases lt_or_gt_of_ne (hne i) with h | h
      · filter_upwards [(hp i).eventually_const_lt h] with x hx
        exact ⟨fun _ => h, fun _ => hx⟩
      · filter_upwards [(hp i).eventually_lt_const h] with x hx
        exact ⟨fun h' => absurd h' (not_lt.2 hx.le), fun h' => absurd h' (not_lt.2 h.le)⟩
  filter_upwards [h3, hpb] with x h4 h5 i
  by_cases hi : U i ω < b i
  · exact h4 i (hfin.mem_toFinset.2 hi)
  · exact ⟨fun h => absurd (h.trans_le (h5 i)) hi, fun h => absurd (h.trans_le (hp₀b i)) hi⟩

/-! ## The limit law of the first stages -/

/-- **The law of the first stages converges.**  `out s κ x` is the record (window of records) for the input
pattern `s`, from a countable set of patterns, and every `out s` is tame.  Then there is one countable set of
factors such that for every other `κ` the outputs converge for every pattern, and their law converges for
every coupled input.  The limit is taken along the filter `l`, so it is the same for all sequences. -/
theorem prefix_law [TopologicalSpace α] [Countable S] [MeasurableSpace S] [DiscreteMeasurableSpace S]
    {l : ℝ → Filter X} [∀ κ, (l κ).IsCountablyGenerated] [MeasurableSpace Ω] {out : S → ℝ → X → α} (h : ∀ s, TameOn l C (out s)) :
    ∃ B : Set ℝ, B.Countable ∧ ∀ κ ∈ C, κ ∉ B → ∃ out₀ : S → α,
      (∀ s, Tendsto (out s κ) (l κ) (𝓝 (out₀ s))) ∧
      ∀ (μ : Measure Ω) [IsProbabilityMeasure μ] (I : X → Ω → S) (I₀ : Ω → S), (∀ x, Measurable (I x)) →
        (∀ᵐ ω ∂μ, ∀ᶠ x in l κ, I x ω = I₀ ω) → ∀ G : α →ᵇ ℝ,
        Tendsto (fun x => ∫ ω, G (out (I x ω) κ x) ∂μ) (l κ) (𝓝 (∫ ω, G (out₀ (I₀ ω)) ∂μ)) := by
  choose B D hB hD h using h
  refine ⟨⋃ s, B s, countable_iUnion hB, fun κ hκ hn => ?_⟩
  choose y _ hy using fun s => h s κ hκ fun h => hn (mem_iUnion.2 ⟨s, h⟩)
  exact ⟨y, hy, fun μ _ I I₀ hI hev G => law_tendsto (out := fun x s => out s κ x) hI hev hy G⟩

/-! ## Averages over the torus -/

section Average

variable [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {V : Type*} [Fintype V] [Nonempty V]

/-- **Averages of quantities with finite range.**  Quantities at unrelated sites are uncorrelated and every
site is related to at most `K` sites. -/
theorem avg_sq_le {f : V → Ω → ℝ} {M : ℝ} (hf : ∀ v, AEStronglyMeasurable (f v) μ) (hM : ∀ v ω, |f v ω| ≤ M)
    {rel : V → V → Prop} [DecidableRel rel] {K : ℕ} (hK : ∀ v, (Finset.univ.filter (rel v)).card ≤ K)
    (hind : ∀ v w, ¬ rel v w → ∫ ω, f v ω * f w ω ∂μ = (∫ ω, f v ω ∂μ) * ∫ ω, f w ω ∂μ) (a : ℝ) :
    ∫ ω, ((Fintype.card V : ℝ)⁻¹ * ∑ v, f v ω - a) ^ 2 ∂μ ≤
      4 * M ^ 2 * K / Fintype.card V + ((Fintype.card V : ℝ)⁻¹ * ∑ v, ∫ ω, f v ω ∂μ - a) ^ 2 := by
  have hN : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  have hint : ∀ v, Integrable (f v) μ := fun v =>
    .of_bound (hf v) M (ae_of_all _ fun ω => hM v ω)
  have hint2 : ∀ v w, Integrable (fun ω => f v ω * f w ω) μ := fun v w =>
    .of_bound ((hf v).mul (hf w)) (M * M) (ae_of_all _ fun ω => by
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (hM v ω) (hM w ω) (abs_nonneg _) ((abs_nonneg _).trans (hM v ω)))
  set m : V → ℝ := fun v => ∫ ω, f v ω ∂μ
  have hm : ∀ v, |m v| ≤ M := fun v => by
    refine (norm_integral_le_of_norm_le_const (μ := μ) (f := f v) (ae_of_all _ fun ω => hM v ω)).trans ?_
    simp
  -- covariances
  have hcov : ∀ v w, ∫ ω, (f v ω - m v) * (f w ω - m w) ∂μ = ∫ ω, f v ω * f w ω ∂μ - m v * m w :=
    fun v w => by
      have h1 : ∀ ω, (f v ω - m v) * (f w ω - m w) = f v ω * f w ω - m w * f v ω - m v * f w ω + m v * m w :=
        fun ω => by ring
      simp only [h1]
      have i1 : Integrable (fun ω => f v ω * f w ω - m w * f v ω) μ := (hint2 v w).sub ((hint v).const_mul _)
      have i2 : Integrable (fun ω => f v ω * f w ω - m w * f v ω - m v * f w ω) μ :=
        i1.sub ((hint w).const_mul _)
      rw [integral_add i2 (integrable_const _), integral_sub i1 ((hint w).const_mul _),
        integral_sub (hint2 v w) ((hint v).const_mul _), integral_const_mul, integral_const_mul]
      simp only [integral_const, probReal_univ, one_smul]
      change ∫ ω, f v ω * f w ω ∂μ - m w * m v - m v * m w + m v * m w = _
      ring
  have hcint : ∀ v w, Integrable (fun ω => (f v ω - m v) * (f w ω - m w)) μ := fun v w =>
    .of_bound (((hf v).sub aestronglyMeasurable_const).mul ((hf w).sub aestronglyMeasurable_const))
      ((2 * M) * (2 * M)) (ae_of_all _ fun ω => by
        rw [Real.norm_eq_abs, abs_mul]
        have h1 : ∀ v, |f v ω - m v| ≤ 2 * M := fun v => by
          have := abs_sub (f v ω) (m v); linarith [hM v ω, hm v]
        exact mul_le_mul (h1 v) (h1 w) (abs_nonneg _) ((abs_nonneg _).trans (h1 v)))
  have hsum : ∫ ω, (∑ v, (f v ω - m v)) ^ 2 ∂μ ≤ Fintype.card V * K * (4 * M ^ 2) := by
    have h1 : ∀ ω, (∑ v, (f v ω - m v)) ^ 2 = ∑ v, ∑ w, (f v ω - m v) * (f w ω - m w) := fun ω => by
      rw [sq, Finset.sum_mul_sum]
    simp only [h1]
    rw [integral_finsetSum _ fun v _ => integrable_finsetSum _ fun w _ => hcint v w]
    have h2 : ∀ v, ∫ ω, ∑ w, (f v ω - m v) * (f w ω - m w) ∂μ ≤ K * (4 * M ^ 2) := fun v => by
      rw [integral_finsetSum _ fun w _ => hcint v w]
      have h3 : ∀ w, ∫ ω, (f v ω - m v) * (f w ω - m w) ∂μ ≤ if rel v w then 4 * M ^ 2 else 0 := fun w => by
        split_ifs with hr
        · refine (le_abs_self _).trans ?_
          have h4 := norm_integral_le_of_norm_le_const (μ := μ)
            (f := fun ω => (f v ω - m v) * (f w ω - m w)) (C := (2 * M) * (2 * M)) (ae_of_all _ fun ω => by
              rw [Real.norm_eq_abs, abs_mul]
              have h1 : ∀ v, |f v ω - m v| ≤ 2 * M := fun v => by
                have := abs_sub (f v ω) (m v); linarith [hM v ω, hm v]
              exact mul_le_mul (h1 v) (h1 w) (abs_nonneg _) ((abs_nonneg _).trans (h1 v)))
          rw [Real.norm_eq_abs, probReal_univ, mul_one] at h4
          linarith
        · rw [hcov, hind v w hr, sub_self]
      refine (Finset.sum_le_sum fun w _ => h3 w).trans ?_
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hK v) (by positivity)
    refine (Finset.sum_le_sum fun v _ => h2 v).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, mul_assoc]
  -- mean and fluctuation
  set N : ℝ := (Fintype.card V : ℝ) with hNdef
  set c : ℝ := N⁻¹ * ∑ v, m v - a
  have hexp : ∀ ω, (N⁻¹ * ∑ v, f v ω - a) ^ 2 =
      N⁻¹ ^ 2 * (∑ v, (f v ω - m v)) ^ 2 + 2 * c * N⁻¹ * ∑ v, (f v ω - m v) + c ^ 2 := fun ω => by
    rw [Finset.sum_sub_distrib]; ring
  have hi1 : Integrable (fun ω => ∑ v, (f v ω - m v)) μ :=
    integrable_finsetSum _ fun v _ => (hint v).sub (integrable_const _)
  have hi2 : Integrable (fun ω => (∑ v, (f v ω - m v)) ^ 2) μ := by
    have h1 : ∀ ω, (∑ v, (f v ω - m v)) ^ 2 = ∑ v, ∑ w, (f v ω - m v) * (f w ω - m w) := fun ω => by
      rw [sq, Finset.sum_mul_sum]
    simp only [h1]
    exact integrable_finsetSum _ fun v _ => integrable_finsetSum _ fun w _ => hcint v w
  have hz : ∫ ω, ∑ v, (f v ω - m v) ∂μ = 0 := by
    have i4 : ∀ v ∈ Finset.univ, Integrable (fun ω => f v ω - m v) μ := fun v _ =>
      (hint v).sub (integrable_const _)
    rw [integral_finsetSum _ i4]
    refine Finset.sum_eq_zero fun v _ => ?_
    rw [integral_sub (hint v) (integrable_const _)]
    simp [m]
  simp only [hexp]
  have i3 : Integrable (fun ω => N⁻¹ ^ 2 * (∑ v, (f v ω - m v)) ^ 2 + 2 * c * N⁻¹ * ∑ v, (f v ω - m v)) μ :=
    (hi2.const_mul _).add (hi1.const_mul _)
  rw [integral_add i3 (integrable_const _),
    integral_add (hi2.const_mul _) (hi1.const_mul _), integral_const_mul, integral_const_mul, hz]
  simp only [mul_zero, add_zero, integral_const, probReal_univ, one_smul]
  gcongr
  calc N⁻¹ ^ 2 * ∫ ω, (∑ v, (f v ω - m v)) ^ 2 ∂μ ≤ N⁻¹ ^ 2 * (N * K * (4 * M ^ 2)) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = 4 * M ^ 2 * K / N := by field_simp

end Average

/-- **Means over the torus.**  Every site has a class (its residue modulo the grids) or none (near the seam).
The mean of a site depends on its class only.  If the frequencies of the classes converge, those without a class
have frequency tending to zero, and the means of the classes converge, then the mean over the torus converges. -/
theorem tendsto_mean_of_classes {O : Type*} [Fintype O] [DecidableEq O] {V : X → Type*} [∀ x, Fintype (V x)]
    [∀ x, Nonempty (V x)] {cl : ∀ x, V x → Option O} {mn : ∀ x, V x → ℝ} {M : ℝ} (hM : ∀ x v, |mn x v| ≤ M)
    {a : X → O → ℝ} {a₀ ρ : O → ℝ} (hcl : ∀ x v o, cl x v = some o → mn x v = a x o)
    (ha : ∀ o, Tendsto (fun x => a x o) l (𝓝 (a₀ o)))
    (hρ : ∀ o, Tendsto (fun x => (Fintype.card (V x) : ℝ)⁻¹ *
      (Finset.univ.filter fun v => cl x v = some o).card) l (𝓝 (ρ o)))
    (hseam : Tendsto (fun x => (Fintype.card (V x) : ℝ)⁻¹ *
      (Finset.univ.filter fun v => cl x v = none).card) l (𝓝 0)) :
    Tendsto (fun x => (Fintype.card (V x) : ℝ)⁻¹ * ∑ v, mn x v) l (𝓝 (∑ o, ρ o * a₀ o)) := by
  have hsplit : ∀ x, (Fintype.card (V x) : ℝ)⁻¹ * ∑ v, mn x v =
      (Fintype.card (V x) : ℝ)⁻¹ * ∑ v ∈ Finset.univ.filter (fun v => cl x v = none), mn x v +
        ∑ o, ((Fintype.card (V x) : ℝ)⁻¹ * (Finset.univ.filter fun v => cl x v = some o).card) * a x o := by
    intro x
    rw [← Finset.sum_fiberwise (s := Finset.univ) (g := cl x) (f := mn x), Fintype.sum_option, mul_add,
      Finset.mul_sum (s := Finset.univ) (f := fun o => ∑ v with cl x v = some o, mn x v)]
    congr 1
    refine Finset.sum_congr rfl fun o _ => ?_
    rw [Finset.sum_congr rfl fun v hv => hcl x v o (Finset.mem_filter.1 hv).2, Finset.sum_const, nsmul_eq_mul,
      mul_assoc]
  have h1 : Tendsto (fun x => (Fintype.card (V x) : ℝ)⁻¹ *
      ∑ v ∈ Finset.univ.filter (fun v => cl x v = none), mn x v) l (𝓝 0) := by
    refine squeeze_zero_norm (fun x => ?_) (by simpa using hseam.mul_const M)
    rw [norm_mul, Real.norm_of_nonneg (by positivity), mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ M fun v _ => hM x v).trans ?_)
    rw [nsmul_eq_mul]
  have h2 := h1.add (tendsto_finsetSum Finset.univ fun o _ => (hρ o).mul (ha o))
  rw [zero_add] at h2
  exact h2.congr fun x => (hsplit x).symm

/-- **Averages over growing tori converge in `L²`**, if their means converge.  `K` bounds the number of sites
within the range of dependence; it does not depend on the torus. -/
theorem tendsto_avg_sq {V : X → Type*} [∀ x, Fintype (V x)] [∀ x, Nonempty (V x)] {Ω : X → Type*}
    [∀ x, MeasurableSpace (Ω x)] {μ : ∀ x, Measure (Ω x)} [∀ x, IsProbabilityMeasure (μ x)]
    {f : ∀ x, V x → Ω x → ℝ} {M : ℝ} (hf : ∀ x v, AEStronglyMeasurable (f x v) (μ x))
    (hM : ∀ x v ω, |f x v ω| ≤ M) {rel : ∀ x, V x → V x → Prop} [∀ x, DecidableRel (rel x)] {K : ℕ}
    (hK : ∀ x v, (Finset.univ.filter (rel x v)).card ≤ K)
    (hind : ∀ x v w, ¬ rel x v w →
      ∫ ω, f x v ω * f x w ω ∂μ x = (∫ ω, f x v ω ∂μ x) * ∫ ω, f x w ω ∂μ x)
    (hcard : Tendsto (fun x => (Fintype.card (V x) : ℝ)) l atTop) {a : ℝ}
    (ha : Tendsto (fun x => (Fintype.card (V x) : ℝ)⁻¹ * ∑ v, ∫ ω, f x v ω ∂μ x) l (𝓝 a)) :
    Tendsto (fun x => ∫ ω, ((Fintype.card (V x) : ℝ)⁻¹ * ∑ v, f x v ω - a) ^ 2 ∂μ x) l (𝓝 0) := by
  have h1 : Tendsto (fun x => 4 * M ^ 2 * K / (Fintype.card (V x) : ℝ) +
      ((Fintype.card (V x) : ℝ)⁻¹ * ∑ v, ∫ ω, f x v ω ∂μ x - a) ^ 2) l (𝓝 0) := by
    simpa using (tendsto_const_nhds.div_atTop hcard).add ((ha.sub_const a).pow 2)
  exact squeeze_zero (fun x => integral_nonneg fun ω => sq_nonneg _)
    (fun x => avg_sq_le (hf x) (hM x) (hK x) (hind x) a) h1

end Anderson3D.PrefixTree
