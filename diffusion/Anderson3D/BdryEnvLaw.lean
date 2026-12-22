import Anderson3D.PrefixLimitLaw
import Anderson3D.DiffuIface

/-! A measurable family of limit laws from `EnvRun` at almost every energy. -/

namespace Anderson3D.BdryRun

open MeasureTheory Set Filter Topology ProbabilityTheory
open Anderson3D Anderson3D.Operator Anderson3D.Diffu Anderson3D.PrefixTree
open AndersonTools
open scoped ENNReal NNReal

noncomputable section

section Law

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {L : ℕ → ℕ} [∀ n, NeZero (L n)]
  {Env : Type*} [TopologicalSpace Env] [CompactSpace Env] [T2Space Env] [SecondCountableTopology Env]
  [MeasurableSpace Env] [BorelSpace Env] [AddAction Site3D Env] [ContinuousConstVAdd Site3D Env]
  {X : ∀ n, Ω → ℝ → Torus3D (L n) → Env}

/-- A family of probability laws is a measurable family if the integrals of continuous functions are measurable. -/
lemma measurable_of_integrals {μ : ℝ → Measure Env} [∀ E, IsProbabilityMeasure (μ E)]
    (h : ∀ G : C(Env, ℝ), Measurable fun E => ∫ y, G y ∂(μ E)) : Measurable μ := by
  have : TopologicalSpace.MetrizableSpace Env := TopologicalSpace.metrizableSpace_of_t3_secondCountable Env
  have hb : ‹MeasurableSpace Env› = MeasurableSpace.generateFrom {s | IsClosed s} := by
    rw [← borel_eq_generateFrom_isClosed]; exact BorelSpace.measurable_eq
  refine Measurable.measure_of_isPiSystem_of_isProbabilityMeasure hb isPiSystem_isClosed fun F hF => ?_
  have hF' : IsClosed F := hF
  have h1 : ∀ n, Measurable fun E => ∫⁻ y, (hF'.apprSeq n y : ℝ≥0∞) ∂(μ E) := fun n => by
    let G : C(Env, ℝ) := ⟨fun y => ((hF'.apprSeq n y : ℝ≥0) : ℝ), by fun_prop⟩
    have h2 : ∀ E, ∫⁻ y, (hF'.apprSeq n y : ℝ≥0∞) ∂(μ E) = ENNReal.ofReal (∫ y, G y ∂(μ E)) := fun E => by
      rw [ofReal_integral_eq_lintegral_ofReal (integrable_cont G) (Eventually.of_forall fun y => NNReal.coe_nonneg _)]
      exact lintegral_congr fun y => (ENNReal.ofReal_coe_nnreal).symm
    simp only [h2]
    exact (h G).ennreal_ofReal
  exact measurable_of_tendsto_metrizable h1 (tendsto_pi_nhds.2 fun E =>
    HasOuterApproxClosed.tendsto_lintegral_apprSeq hF' (μ E))

/-- **The law at every energy from almost every energy, as a kernel, with convergence in mean over the energy.**
This joins `EnvRun` (one energy) to `RunData.Prefix.ergodic`, `markov`, `conv`. -/
theorem exists_kernel (hX : ∀ n x, Measurable fun z : Ω × ℝ => X n z.1 z.2 x) (hL : Tendsto L atTop atTop)
    {u v : ℝ} (huv : u < v)
    (h : ∀ᵐ E ∂(volume.restrict (Ioo u v)), EnvRun atTop P L fun n ω x => X n ω E x) :
    ∃ law : Kernel ℝ Env, IsMarkovKernel law ∧ (∀ E, ErgodicLaw (law E)) ∧
      ∀ G : C(Env, ℝ), Tendsto (fun n => ∫⁻ z : Ω × ℝ, ENNReal.ofReal
        |avg (L n) (fun x => G (X n z.1 z.2 x)) - ∫ y, G y ∂(law z.2)| ∂(P.prod (volume.restrict (Ioo u v))))
        atTop (𝓝 0) := by
  classical
  set ν : Measure ℝ := volume.restrict (Ioo u v) with hν
  set N : Set ℝ := toMeasurable ν {E | ¬ EnvRun atTop P L fun n ω x => X n ω E x} with hNdef
  have hN : MeasurableSet N := measurableSet_toMeasurable _ _
  have hN0 : ν N = 0 := by rw [hNdef, measure_toMeasurable]; exact ae_iff.1 h
  have hgood : ∀ E, E ∉ N → EnvRun atTop P L fun n ω x => X n ω E x := fun E hE => by
    by_contra h1; exact hE (subset_toMeasurable _ _ h1)
  have hex : ∀ E, E ∉ N → ∃ μ : Measure Env, IsProbabilityMeasure μ ∧
      EmpTo atTop P L (fun n ω x => X n ω E x) μ := fun E hE => (hgood E hE).exists_law hL
  obtain ⟨E₀, hE₀⟩ : ∃ E₀, E₀ ∉ N := by
    by_contra h1
    push Not at h1
    have h2 : ν univ = 0 := measure_mono_null (fun E _ => h1 E) hN0
    rw [hν, Measure.restrict_apply_univ, Real.volume_Ioo, ENNReal.ofReal_eq_zero] at h2
    linarith
  choose μ hμ1 hμ2 using hex
  let lam : ℝ → Measure Env := fun E => if hE : E ∈ N then μ E₀ hE₀ else μ E hE
  have hin : ∀ E (hE : E ∉ N), lam E = μ E hE := fun E hE => dite_eq_right hE
  have hout : ∀ E, E ∈ N → lam E = μ E₀ hE₀ := fun E hE => dite_eq_left hE
  have hlp : ∀ E, IsProbabilityMeasure (lam E) := fun E => by
    by_cases hE : E ∈ N
    · rw [hout E hE]; exact hμ1 _ _
    · rw [hin E hE]; exact hμ1 _ _
  have herg : ∀ E, ErgodicLaw (lam E) := fun E => by
    have key : ∀ E' (hE' : E' ∉ N), ErgodicLaw (μ E' hE') := fun E' hE' =>
      have := hμ1 E' hE'
      EmpTo.ergodic (hgood E' hE') hL (hμ2 E' hE')
    by_cases hE : E ∈ N
    · rw [hout E hE]; exact key _ _
    · rw [hin E hE]; exact key _ _
  have hav : ∀ (G : C(Env, ℝ)) n, Measurable fun z : Ω × ℝ => avg (L n) (fun x => G (X n z.1 z.2 x)) := fun G n =>
    (Finset.measurable_fun_sum _ fun x _ => G.continuous.measurable.comp (hX n x)).const_mul _
  -- integrals of continuous functions depend measurably on the energy
  have hint : ∀ G : C(Env, ℝ), Measurable fun E => ∫ y, G y ∂(lam E) := fun G => by
    have h1 : ∀ n, Measurable fun E => N.indicator (fun _ => ∫ y, G y ∂(μ E₀ hE₀)) E +
        Nᶜ.indicator (fun E => ∫ ω, avg (L n) (fun x => G (X n ω E x)) ∂P) E := fun n => by
      refine (measurable_const.indicator hN).add (Measurable.indicator ?_ hN.compl)
      exact ((hav G n).stronglyMeasurable.integral_prod_left' (μ := P)).measurable
    refine measurable_of_tendsto_metrizable h1 (tendsto_pi_nhds.2 fun E => ?_)
    by_cases hE : E ∈ N
    · have e : E ∉ Nᶜ := fun h => h hE
      simp only [indicator_of_mem hE, indicator_of_notMem e, add_zero, hout E hE]
      exact tendsto_const_nhds
    · have e : E ∈ Nᶜ := hE
      simp only [indicator_of_notMem hE, indicator_of_mem e, zero_add, hin E hE]
      have := hμ1 E hE
      exact EmpTo.mean (hgood E hE) (hμ2 E hE) G
  let law : Kernel ℝ Env := ⟨lam, measurable_of_integrals hint⟩
  have hlaw : ∀ E, law E = lam E := fun _ => rfl
  refine ⟨law, ⟨hlp⟩, herg, fun G => ?_⟩
  obtain ⟨K, hK⟩ := exists_abs_le G
  have hKl : ∀ E, |∫ y, G y ∂(law E)| ≤ K := fun E => by
    have h1 := norm_integral_le_of_norm_le_const (μ := lam E) (C := K) (f := G) (Eventually.of_forall hK)
    rwa [probReal_univ, mul_one] at h1
  have hbd : ∀ n (ω : Ω) E, |avg (L n) (fun x => G (X n ω E x)) - ∫ y, G y ∂(law E)| ≤ K + K := fun n ω E =>
    (abs_sub _ _).trans (add_le_add (avg_abs_le fun x => hK _) (hKl E))
  have hm : ∀ n, Measurable fun z : Ω × ℝ => ENNReal.ofReal
      |avg (L n) (fun x => G (X n z.1 z.2 x)) - ∫ y, G y ∂(law z.2)| := fun n =>
    (continuous_abs.measurable.comp ((hav G n).sub ((hint G).comp measurable_snd))).ennreal_ofReal
  simp only [fun n => lintegral_prod_symm' (μ := P) (ν := ν) _ (hm n)]
  rw [show (0 : ℝ≥0∞) = ∫⁻ _E, 0 ∂ν by simp]
  refine tendsto_lintegral_of_dominated_convergence (fun _ => ENNReal.ofReal (K + K)) (fun n => ?_) (fun n => ?_) ?_ ?_
  · exact (hm n).lintegral_prod_left'
  · refine Eventually.of_forall fun E => ?_
    refine (lintegral_mono fun ω => ENNReal.ofReal_le_ofReal (hbd n ω E)).trans ?_
    rw [lintegral_const, measure_univ, mul_one]
  · rw [lintegral_const, hν, Measure.restrict_apply_univ, Real.volume_Ioo]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  · filter_upwards [compl_mem_ae_iff.2 hN0] with E hE
    have hE' : E ∉ N := hE
    have h1 := hμ2 E hE' G
    have h2 : ∀ n, ∫⁻ ω, ENNReal.ofReal |avg (L n) (fun x => G (X n ω E x)) - ∫ y, G y ∂(law E)| ∂P =
        ENNReal.ofReal (∫ ω, |avg (L n) (fun x => G (X n ω E x)) - ∫ y, G y ∂(μ E hE')| ∂P) := fun n => by
      rw [hlaw, hin E hE', ofReal_integral_eq_lintegral_ofReal ?_ (Eventually.of_forall fun _ => abs_nonneg _)]
      refine .of_bound ?_ (K + K) (Eventually.of_forall fun ω => ?_)
      · exact (continuous_abs.measurable.comp
          (((hav G n).comp (measurable_id.prodMk (measurable_const (a := E)))).sub_const _)).aestronglyMeasurable
      · have h3 := hbd n ω E
        rw [hlaw, hin E hE'] at h3
        rw [Real.norm_eq_abs, abs_abs]; exact h3
    simp only [h2]
    have h4 := (ENNReal.continuous_ofReal.tendsto 0).comp h1
    rw [ENNReal.ofReal_zero] at h4
    exact h4

end Law

end

end Anderson3D.BdryRun
