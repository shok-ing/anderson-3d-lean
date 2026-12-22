import Anderson3D.DiffuFilter

/-!
# Diffusion, analytic part: from Abel profiles to a deterministic time

`WeakAbel σ a b D` is the hypothesis: weakly in the energy and in first mean over the potential, the normalized Abel
profile converges to `π μ_v(dE) / (1 + D(E)|ξ|²/2)`.

`time_limit`: then `E |⟪exp(-iTH)φ, U_{ξ/√T} exp(-iTH)φ⟫ - ∫ exp(-D(E)|ξ|²) dμ_φ(E)| → 0` as `T → ∞`, for `φ = F(H)v`.

The removal of the time average (Laplace transform, subadditive commutator norm, short time window) follows
Goel, Section 4.
-/

namespace Anderson3D.Diffu

open MeasureTheory Set Filter Topology Anderson3D Anderson3D.Operator Anderson3D.VectorSpectral ProbabilityTheory
open scoped InnerProductSpace ENNReal ComplexConjugate NNReal

noncomputable section

variable {σ : ℝ}

/-- `|ξ|²`. -/
def nsq (ξ : Fin 3 → ℝ) : ℝ := ∑ i, ξ i ^ 2

lemma nsq_nonneg (ξ : Fin 3 → ℝ) : 0 ≤ nsq ξ := Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma nsq_smul (c : ℝ) (ξ : Fin 3 → ℝ) : nsq (c • ξ) = c ^ 2 * nsq ξ := by
  simp only [nsq, Pi.smul_apply, smul_eq_mul, mul_pow, Finset.mul_sum]

/-- Finitely supported vectors. -/
def FinSupp : Submodule ℂ Hilb3D := Submodule.span ℂ (range siteBasis)

/-- **Weak Abel profile** on the window `(a, b)` with diffusion function `D`. -/
def WeakAbel (σ a b : ℝ) (D : ℝ → ℝ) : Prop :=
  ∀ v ∈ FinSupp, ∀ ξ : Fin 3 → ℝ, ∀ f : ℝ → ℝ, Continuous f → HasCompactSupport f → tsupport f ⊆ Ioo a b →
    Tendsto (fun η : ℝ => ∫⁻ ω, ‖(∫ E, (f E : ℂ) * ((η : ℂ) * resPhase σ ω v (√η • ξ) E η)) -
      ((Real.pi * ∫ E, f E / (1 + D E * nsq ξ / 2) ∂(vectorMeasure σ ω v) : ℝ) : ℂ)‖ₑ ∂bernoulliMeasure3D)
      (𝓝[>] 0) (𝓝 0)

/-! ### Laplace weights to continuous weights -/

lemma weight_poly {w : ℝ → ℝ} (hw : Continuous w) (hc : HasCompactSupport w) {δ : ℝ} (hδ : 0 < δ) :
    ∃ P : Polynomial ℝ, ∀ u, 0 < u → |w u - Real.exp (-u) * P.eval (Real.exp (-u))| ≤ δ * Real.exp (-u) := by
  obtain ⟨R, hR⟩ := hc.isBounded.subset_closedBall 0
  have hz : ∀ u, R < u → w u = 0 := fun u hu => by
    by_contra h
    have := hR (subset_tsupport w (Function.mem_support.2 h))
    rw [mem_closedBall_zero_iff, Real.norm_eq_abs] at this
    linarith [le_abs_self u]
  set h : ℝ → ℝ := fun x => if x ≤ 0 then 0 else w (-Real.log x) / x with hh
  have hcont : Continuous h := by
    rw [continuous_iff_continuousAt]
    intro x
    rcases lt_or_ge 0 x with hx | hx
    · have h1 : ContinuousAt (fun x => w (-Real.log x) / x) x :=
        (hw.continuousAt.comp (Real.continuousAt_log hx.ne').neg).div continuousAt_id hx.ne'
      refine h1.congr ?_
      filter_upwards [lt_mem_nhds hx] with y hy
      rw [hh]; simp [not_le.2 hy]
    · refine continuousAt_const.congr (f := fun _ => (0 : ℝ)) ?_
      filter_upwards [gt_mem_nhds (hx.trans_lt (Real.exp_pos (-|R| - 1)))] with y hy
      simp only [hh]
      split_ifs with h0
      · rfl
      · push Not at h0
        have : Real.log y < -|R| - 1 := (Real.log_lt_iff_lt_exp h0).2 hy
        rw [hz _ (by linarith [le_abs_self R]), zero_div]
  obtain ⟨P, hP⟩ := exists_polynomial_near_of_continuousOn 0 1 h hcont.continuousOn δ hδ
  refine ⟨P, fun u hu => ?_⟩
  have he := Real.exp_pos (-u)
  have h1 := hP (Real.exp (-u)) ⟨he.le, Real.exp_le_one_iff.2 (by linarith)⟩
  have h2 : h (Real.exp (-u)) = w u / Real.exp (-u) := by
    simp only [hh, ite_eq_right (not_le.2 he), Real.log_exp, neg_neg]
  rw [h2] at h1
  have h3 : w u - Real.exp (-u) * P.eval (Real.exp (-u)) =
      -(Real.exp (-u) * (P.eval (Real.exp (-u)) - w u / Real.exp (-u))) := by field_simp; ring
  rw [h3, abs_neg, abs_mul, abs_of_pos he, mul_comm]
  exact mul_le_mul_of_nonneg_right h1.le he.le

/-- Convergence for the weights `exp(-(n+1)u)` implies convergence for continuous weights with compact support. -/
theorem weight_ext {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {ι : Type*} {l : Filter ι}
    {Y : ι → Ω → ℝ → ℂ} {C : ℝ} (hC : ∀ i ω u, ‖Y i ω u‖ ≤ C) (hm : ∀ i, Measurable (Function.uncurry (Y i)))
    (h : ∀ n : ℕ, Tendsto (fun i => ∫⁻ ω, ‖∫ u in Ioi (0 : ℝ), (Real.exp (-((n : ℝ) + 1) * u) : ℂ) * Y i ω u‖ₑ ∂P) l
      (𝓝 0)) {w : ℝ → ℝ} (hw : Continuous w) (hc : HasCompactSupport w) :
    Tendsto (fun i => ∫⁻ ω, ‖∫ u in Ioi (0 : ℝ), (w u : ℂ) * Y i ω u‖ₑ ∂P) l (𝓝 0) := by
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨i₀⟩⟩
  · exact Eventually.of_forall fun i => hι.elim i
  rcases isEmpty_or_nonempty Ω with hΩ | ⟨⟨ω₀⟩⟩
  · exact Eventually.of_forall fun i => by simp [lintegral_of_isEmpty]
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC i₀ ω₀ 0)
  obtain ⟨r, hr0, hr⟩ : ∃ r : ℝ, 0 < r ∧ ENNReal.ofReal r < ε := by
    rcases eq_or_ne ε ⊤ with rfl | hε'
    · exact ⟨1, one_pos, ENNReal.ofReal_lt_top⟩
    · refine ⟨ε.toReal / 2, by have := ENNReal.toReal_pos hε.ne' hε'; positivity, ?_⟩
      rw [ENNReal.ofReal_lt_iff_lt_toReal (by positivity) hε']
      have := ENNReal.toReal_pos hε.ne' hε'; linarith
  have hδ : 0 < r / (C + 1) := by positivity
  obtain ⟨Q, hQ⟩ := weight_poly hw hc hδ
  have he1 : ∀ n : ℕ, IntegrableOn (fun u : ℝ => Real.exp (-((n : ℝ) + 1) * u)) (Ioi 0) := fun n =>
    integrable_expneg (η := (n : ℝ) + 1) (by positivity)
  have hYm : ∀ i ω, Measurable (Y i ω) := fun i ω => (hm i).comp measurable_prodMk_left
  have hYi : ∀ i ω (n : ℕ), IntegrableOn (fun u : ℝ => (Real.exp (-((n : ℝ) + 1) * u) : ℂ) * Y i ω u) (Ioi 0) :=
    fun i ω n => ((he1 n).mul_const C).mono' (Measurable.aestronglyMeasurable (by have := hYm i ω; fun_prop))
      (Eventually.of_forall fun u => by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
        exact mul_le_mul_of_nonneg_left (hC i ω u) (Real.exp_pos _).le)
  have hexp : IntegrableOn (fun u : ℝ => Real.exp (-u)) (Ioi 0) := by simpa using he1 0
  have hexpI : ∫ u in Ioi (0 : ℝ), Real.exp (-u) = 1 := by
    have := integral_exp_neg_Ioi 0; simpa using this
  -- pointwise bound
  have key : ∀ i ω, ‖∫ u in Ioi (0 : ℝ), (w u : ℂ) * Y i ω u‖ ≤ r + ∑ n ∈ Finset.range (Q.natDegree + 1),
      |Q.coeff n| * ‖∫ u in Ioi (0 : ℝ), (Real.exp (-((n : ℝ) + 1) * u) : ℂ) * Y i ω u‖ := fun i ω => by
    have e1 : ∀ u : ℝ, ((Real.exp (-u) * Q.eval (Real.exp (-u)) : ℝ) : ℂ) * Y i ω u =
        ∑ n ∈ Finset.range (Q.natDegree + 1), (Q.coeff n : ℂ) * ((Real.exp (-((n : ℝ) + 1) * u) : ℂ) * Y i ω u) := by
      intro u
      rw [Polynomial.eval_eq_sum_range, Finset.mul_sum, Complex.ofReal_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun n _ => ?_
      have e0 : Real.exp (-((n : ℝ) + 1) * u) = Real.exp (-u) * Real.exp (-u) ^ n := by
        rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring
      rw [e0]; push_cast; ring
    have hpi : IntegrableOn (fun u : ℝ => ((Real.exp (-u) * Q.eval (Real.exp (-u)) : ℝ) : ℂ) * Y i ω u) (Ioi 0) := by
      simp only [e1]
      exact integrable_finsetSum _ fun n _ => (hYi i ω n).const_mul _
    have hdm : AEStronglyMeasurable (fun u : ℝ => ((w u - Real.exp (-u) * Q.eval (Real.exp (-u)) : ℝ) : ℂ) * Y i ω u)
        (volume.restrict (Ioi 0)) := by
      refine Measurable.aestronglyMeasurable (Measurable.mul ?_ (hYm i ω))
      have : Continuous fun u : ℝ => w u - Real.exp (-u) * Q.eval (Real.exp (-u)) := by
        have := Q.continuous; fun_prop
      exact (Complex.continuous_ofReal.comp this).measurable
    have hdb : ∀ᵐ u ∂(volume.restrict (Ioi (0 : ℝ))),
        ‖((w u - Real.exp (-u) * Q.eval (Real.exp (-u)) : ℝ) : ℂ) * Y i ω u‖ ≤ r * Real.exp (-u) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      calc _ ≤ (r / (C + 1) * Real.exp (-u)) * C :=
            mul_le_mul (hQ u hu) (hC i ω u) (norm_nonneg _) (by positivity)
        _ = r * Real.exp (-u) * (C / (C + 1)) := by ring
        _ ≤ r * Real.exp (-u) * 1 :=
            mul_le_mul_of_nonneg_left ((div_le_one (by positivity)).2 (by linarith)) (by positivity)
        _ = _ := mul_one _
    have hdi : IntegrableOn (fun u : ℝ => ((w u - Real.exp (-u) * Q.eval (Real.exp (-u)) : ℝ) : ℂ) * Y i ω u) (Ioi 0) :=
      (hexp.const_mul r).mono' hdm hdb
    have e2 : ∫ u in Ioi (0 : ℝ), (w u : ℂ) * Y i ω u =
        (∫ u in Ioi (0 : ℝ), ((w u - Real.exp (-u) * Q.eval (Real.exp (-u)) : ℝ) : ℂ) * Y i ω u) +
        ∑ n ∈ Finset.range (Q.natDegree + 1),
          (Q.coeff n : ℂ) * ∫ u in Ioi (0 : ℝ), (Real.exp (-((n : ℝ) + 1) * u) : ℂ) * Y i ω u := by
      have e3 : ∫ u in Ioi (0 : ℝ), ((Real.exp (-u) * Q.eval (Real.exp (-u)) : ℝ) : ℂ) * Y i ω u =
          ∑ n ∈ Finset.range (Q.natDegree + 1),
            (Q.coeff n : ℂ) * ∫ u in Ioi (0 : ℝ), (Real.exp (-((n : ℝ) + 1) * u) : ℂ) * Y i ω u := by
        simp only [e1]
        rw [integral_finsetSum _ fun n _ => (hYi i ω n).const_mul _]
        exact Finset.sum_congr rfl fun n _ => integral_const_mul _ _
      rw [← e3, ← integral_add hdi hpi]
      refine integral_congr_ae (Eventually.of_forall fun u => ?_)
      simp only; push_cast; ring
    rw [e2]
    refine (norm_add_le _ _).trans (add_le_add ?_ ((norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ => ?_)))
    · refine (norm_integral_le_of_norm_le (hexp.const_mul r) hdb).trans ?_
      rw [integral_const_mul, hexpI, mul_one]
    · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  -- integrate over the sample
  have hIm : ∀ i (n : ℕ), Measurable fun ω => ‖∫ u in Ioi (0 : ℝ), (Real.exp (-((n : ℝ) + 1) * u) : ℂ) * Y i ω u‖ₑ := by
    intro i n
    have h1 : Measurable (Function.uncurry fun ω (u : ℝ) => (Real.exp (-((n : ℝ) + 1) * u) : ℂ) * Y i ω u) := by
      have := hm i
      have h2 : Measurable fun p : Ω × ℝ => (Real.exp (-((n : ℝ) + 1) * p.2) : ℂ) := by fun_prop
      exact h2.mul this
    exact (h1.stronglyMeasurable.integral_prod_right (ν := volume.restrict (Ioi (0 : ℝ)))).measurable.enorm
  have hlim : Tendsto (fun i => ENNReal.ofReal r + ∑ n ∈ Finset.range (Q.natDegree + 1), ENNReal.ofReal |Q.coeff n| *
      ∫⁻ ω, ‖∫ u in Ioi (0 : ℝ), (Real.exp (-((n : ℝ) + 1) * u) : ℂ) * Y i ω u‖ₑ ∂P) l (𝓝 (ENNReal.ofReal r)) := by
    have : Tendsto (fun i => ENNReal.ofReal r + ∑ n ∈ Finset.range (Q.natDegree + 1), ENNReal.ofReal |Q.coeff n| *
      ∫⁻ ω, ‖∫ u in Ioi (0 : ℝ), (Real.exp (-((n : ℝ) + 1) * u) : ℂ) * Y i ω u‖ₑ ∂P) l
      (𝓝 (ENNReal.ofReal r + ∑ n ∈ Finset.range (Q.natDegree + 1), ENNReal.ofReal |Q.coeff n| * 0)) :=
      tendsto_const_nhds.add (tendsto_finsetSum _ fun n _ => ENNReal.Tendsto.const_mul (h n) (Or.inr ENNReal.ofReal_ne_top))
    simpa using this
  filter_upwards [hlim.eventually (gt_mem_nhds hr)] with i hi
  refine le_trans ?_ hi.le
  calc _ ≤ ∫⁻ ω, (ENNReal.ofReal r + ∑ n ∈ Finset.range (Q.natDegree + 1), ENNReal.ofReal |Q.coeff n| *
        ‖∫ u in Ioi (0 : ℝ), (Real.exp (-((n : ℝ) + 1) * u) : ℂ) * Y i ω u‖ₑ) ∂P := by
        refine lintegral_mono fun ω => ?_
        rw [← ofReal_norm]
        refine (ENNReal.ofReal_le_ofReal (key i ω)).trans ?_
        rw [ENNReal.ofReal_add hr0.le (Finset.sum_nonneg fun _ _ => by positivity),
          ENNReal.ofReal_sum_of_nonneg fun _ _ => by positivity]
        refine add_le_add le_rfl (Finset.sum_le_sum fun n _ => ?_)
        rw [ENNReal.ofReal_mul (abs_nonneg _), ofReal_norm]
    _ = _ := by
        rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
          lintegral_finsetSum _ fun n _ => (hIm i n).const_mul _]
        congr 1
        exact Finset.sum_congr rfl fun n _ => lintegral_const_mul _ (hIm i n)

/-! ### Phases at rescaled times and their proposed limits -/

/-- `F(H_ω) v`. -/
def filt (σ : ℝ) (F : ℝ → ℝ) (v : Hilb3D) (ω : Config3D) : Hilb3D := cfcC (fun t => (F t : ℂ)) (ham3D σ ω) v

/-- `Z_T(u)`. -/
def ZT (σ : ℝ) (φ : Config3D → Hilb3D) (ξ : Fin 3 → ℝ) (T : ℝ) (ω : Config3D) (u : ℝ) : ℂ :=
  timePhase σ ω (φ ω) ((√T)⁻¹ • ξ) (u * T)

/-- `Z_∞(u)`. -/
def Zinf (σ : ℝ) (D : ℝ → ℝ) (φ : Config3D → Hilb3D) (ξ : Fin 3 → ℝ) (ω : Config3D) (u : ℝ) : ℝ :=
  ∫ E, Real.exp (-(u * (D E * nsq ξ))) ∂(vectorMeasure σ ω (φ ω))

lemma continuous_filt {F : ℝ → ℝ} (hF : Continuous F) (v : Hilb3D) : Continuous (filt σ F v) :=
  continuous_cfcC_apply₀ σ (Complex.continuous_ofReal.comp hF) v

lemma cont_timePhase {φ : Config3D → Hilb3D} (hφ : Continuous φ) (p : Fin 3 → ℝ) :
    Continuous fun q : Config3D × ℝ => timePhase σ q.1 (φ q.1) p q.2 := by
  have h1 : Continuous fun q : Config3D × ℝ => evol σ q.1 q.2 (φ q.1) :=
    cont_op (A := fun z : ℝ × Config3D => evol σ z.2 z.1) (a := fun q : Config3D × ℝ => (q.2, q.1)) continuous_evol₂
      (continuous_snd.prodMk continuous_fst) (hφ.comp continuous_fst)
  exact h1.inner ((phase p).continuous.comp h1)

lemma norm_timePhase_le (ω : Config3D) (φ : Hilb3D) (p : Fin 3 → ℝ) (s : ℝ) : ‖timePhase σ ω φ p s‖ ≤ ‖φ‖ ^ 2 := by
  refine (norm_inner_le_norm _ _).trans ?_
  rw [norm_phase_apply, norm_evol_apply, sq]

lemma cont_ZT {φ : Config3D → Hilb3D} (hφ : Continuous φ) (ξ : Fin 3 → ℝ) (T : ℝ) :
    Continuous (Function.uncurry (ZT σ φ ξ T)) := by
  have h2 : Continuous fun q : Config3D × ℝ => (q.1, q.2 * T) := by fun_prop
  have h := Continuous.comp (cont_timePhase (σ := σ) hφ ((√T)⁻¹ • ξ)) h2
  simp only [Function.comp_def] at h
  exact h

/-- The spectral measure of `φ ω` as a kernel. -/
def specK (σ : ℝ) (φ : Config3D → Hilb3D) (hφ : Measurable φ) : Kernel Config3D ℝ where
  toFun ω := vectorMeasure σ ω (φ ω)
  measurable' := by
    have h2 : Measurable fun ω : Config3D => (ω, φ ω) := measurable_id.prodMk hφ
    have h := Measurable.comp (measurable_vectorMeasure σ) h2
    simp only [Function.comp_def] at h
    exact h

lemma sfinite_specK {φ : Config3D → Hilb3D} (hφ : Measurable φ) {C : ℝ} (hC : ∀ ω, ‖φ ω‖ ≤ C) :
    IsFiniteKernel (specK σ φ hφ) := by
  refine ⟨ENNReal.ofReal (C ^ 2), ENNReal.ofReal_lt_top, fun ω => ?_⟩
  change vectorMeasure σ ω (φ ω) univ ≤ _
  rw [vectorMeasure_univ]
  exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) (hC ω) 2)

lemma meas_specInt {φ : Config3D → Hilb3D} (hφ : Measurable φ) {C : ℝ} (hC : ∀ ω, ‖φ ω‖ ≤ C) {Y : Type*}
    [MeasurableSpace Y] {f : Y × ℝ → ℝ} (hf : Measurable f) :
    Measurable fun q : Config3D × Y => ∫ E, f (q.2, E) ∂(vectorMeasure σ q.1 (φ q.1)) := by
  have := sfinite_specK (σ := σ) hφ hC
  have h : Measurable fun z : (Config3D × Y) × ℝ => f (z.1.2, z.2) := by fun_prop
  exact (h.stronglyMeasurable.integral_kernel_prod_right (κ := (specK σ φ hφ).comap Prod.fst measurable_fst)
    (f := fun (q : Config3D × Y) E => f (q.2, E))).measurable

lemma meas_Zinf {D : ℝ → ℝ} (hD : Measurable D) {φ : Config3D → Hilb3D} (hφ : Measurable φ) {C : ℝ}
    (hC : ∀ ω, ‖φ ω‖ ≤ C) (ξ : Fin 3 → ℝ) : Measurable (Function.uncurry (Zinf σ D φ ξ)) :=
  meas_specInt hφ hC (f := fun z : ℝ × ℝ => Real.exp (-(z.1 * (D z.2 * nsq ξ)))) (by fun_prop)

lemma real_univ (ω : Config3D) (φ : Hilb3D) : (vectorMeasure σ ω φ).real univ = ‖φ‖ ^ 2 := by
  rw [measureReal_def, vectorMeasure_univ, ENNReal.toReal_ofReal (sq_nonneg _)]

section

variable {D : ℝ → ℝ} (hD0 : ∀ E, 0 ≤ D E) (hD : Measurable D)

include hD0

lemma exp_mem (ξ : Fin 3 → ℝ) {u : ℝ} (hu : 0 ≤ u) (E : ℝ) :
    0 ≤ Real.exp (-(u * (D E * nsq ξ))) ∧ Real.exp (-(u * (D E * nsq ξ))) ≤ 1 :=
  ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.2 (by
    have := mul_nonneg hu (mul_nonneg (hD0 E) (nsq_nonneg ξ)); linarith)⟩

include hD

lemma int_exp (ξ : Fin 3 → ℝ) {u : ℝ} (hu : 0 ≤ u) (ω : Config3D) (φ : Hilb3D) :
    Integrable (fun E => Real.exp (-(u * (D E * nsq ξ)))) (vectorMeasure σ ω φ) :=
  Integrable.of_bound (Measurable.aestronglyMeasurable (by fun_prop)) 1 (Eventually.of_forall fun E => by
    rw [Real.norm_of_nonneg (exp_mem hD0 ξ hu E).1]; exact (exp_mem hD0 ξ hu E).2)

omit hD in
lemma norm_Zinf_le (φ : Config3D → Hilb3D) (ξ : Fin 3 → ℝ) (ω : Config3D) {u : ℝ} (hu : 0 ≤ u) :
    ‖Zinf σ D φ ξ ω u‖ ≤ ‖φ ω‖ ^ 2 := by
  refine (norm_integral_le_of_norm_le (integrable_const (1 : ℝ)) (Eventually.of_forall fun E => ?_)).trans ?_
  · rw [Real.norm_of_nonneg (exp_mem hD0 ξ hu E).1]; exact (exp_mem hD0 ξ hu E).2
  · rw [integral_const, real_univ, smul_eq_mul, mul_one]

/-- Laplace transform of the limit. -/
lemma laplace_Zinf (ξ : Fin 3 → ℝ) {α : ℝ} (hα : 0 < α) (ω : Config3D) (φ : Config3D → Hilb3D) :
    ∫ u in Ioi (0 : ℝ), Real.exp (-α * u) * Zinf σ D φ ξ ω u =
      ∫ E, 1 / (α + D E * nsq ξ) ∂(vectorMeasure σ ω (φ ω)) := by
  unfold Zinf
  simp only [← integral_const_mul]
  rw [integral_integral_swap]
  · refine integral_congr_ae (Eventually.of_forall fun E => ?_)
    have h0 : 0 < α + D E * nsq ξ := by have := mul_nonneg (hD0 E) (nsq_nonneg ξ); linarith
    have e : ∀ u : ℝ, Real.exp (-α * u) * Real.exp (-(u * (D E * nsq ξ))) = Real.exp (-(α + D E * nsq ξ) * u) :=
      fun u => by rw [← Real.exp_add]; congr 1; ring
    simp only [e]
    rw [integral_exp_mul_Ioi (by linarith) 0]
    simp only [mul_zero, Real.exp_zero]; field_simp
  · have hd := (integrable_expneg hα).mul_prod (integrable_const (μ := vectorMeasure σ ω (φ ω)) (1 : ℝ))
    refine hd.mono' (Measurable.aestronglyMeasurable (by unfold Function.uncurry; fun_prop)) ?_
    have h0 : ∀ᵐ q : ℝ × ℝ ∂(volume.restrict (Ioi (0 : ℝ))).prod (vectorMeasure σ ω (φ ω)), 0 < q.1 := by
      have h1 : ∀ᵐ u ∂(volume.restrict (Ioi (0 : ℝ))), 0 < u := ae_restrict_mem measurableSet_Ioi
      exact Measure.quasiMeasurePreserving_fst.ae h1
    filter_upwards [h0] with q hq
    simp only [Function.uncurry]
    rw [Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (exp_mem hD0 ξ hq.le q.2).2 (Real.exp_pos _).le

end

lemma integral_filt {F : ℝ → ℝ} (hF : Continuous F) (v : Hilb3D) (ω : Config3D) (g : ℝ → ℝ) :
    ∫ t, g t ∂(vectorMeasure σ ω (filt σ F v ω)) = ∫ t, F t ^ 2 * g t ∂(vectorMeasure σ ω v) := by
  have h := vectorMeasure_filter (σ := σ) ω v (Complex.continuous_ofReal.comp hF)
  simp only [Function.comp_def] at h
  rw [filt, h, integral_withDensity_eq_integral_toReal_smul (by fun_prop)
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  simp only [smul_eq_mul]
  rw [ENNReal.toReal_ofReal (by positivity), Complex.norm_real, Real.norm_eq_abs, sq_abs]

/-- Laplace transform of the rescaled phase. -/
lemma laplace_ZT (φ : Config3D → Hilb3D) (ξ : Fin 3 → ℝ) {α T : ℝ} (hα : 0 < α) (hT : 0 < T) (ω : Config3D) :
    ∫ u in Ioi (0 : ℝ), (Real.exp (-α * u) : ℂ) * ZT σ φ ξ T ω u =
      ((α * Real.pi)⁻¹ : ℝ) * ((α / (2 * T) : ℝ) * ∫ E, resPhase σ ω (φ ω) ((√T)⁻¹ • ξ) E (α / (2 * T))) := by
  have hη : 0 < α / (2 * T) := by positivity
  rw [laplace_resolvent ω (φ ω) _ hη]
  have h := integral_comp_mul_right_Ioi (fun s : ℝ => (Real.exp (-(2 * (α / (2 * T))) * s) : ℂ) *
    timePhase σ ω (φ ω) ((√T)⁻¹ • ξ) s) 0 hT
  rw [zero_mul] at h
  have e : ∀ u : ℝ, (Real.exp (-(2 * (α / (2 * T))) * (u * T)) : ℂ) * timePhase σ ω (φ ω) ((√T)⁻¹ • ξ) (u * T) =
      (Real.exp (-α * u) : ℂ) * ZT σ φ ξ T ω u := fun u => by
    rw [ZT]; congr 3; field_simp
  simp only [e] at h
  rw [h, Complex.real_smul, ← mul_assoc, ← mul_assoc, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
  congr 2
  field_simp

/-- Convergence of the Laplace transforms. -/
lemma laplace_conv {a b : ℝ} {D : ℝ → ℝ} (hD0 : ∀ E, 0 ≤ D E) (hD : Measurable D) (hW : WeakAbel σ a b D)
    {F : ℝ → ℝ} (hF : Filt F) (hs : tsupport F ⊆ Ioo a b) {v : Hilb3D} (hv : v ∈ FinSupp) (ξ : Fin 3 → ℝ)
    {α : ℝ} (hα : 0 < α) :
    Tendsto (fun T : ℝ => ∫⁻ ω, ‖(∫ u in Ioi (0 : ℝ), (Real.exp (-α * u) : ℂ) * ZT σ (filt σ F v) ξ T ω u) -
      ((∫ u in Ioi (0 : ℝ), Real.exp (-α * u) * Zinf σ D (filt σ F v) ξ ω u : ℝ) : ℂ)‖ₑ ∂bernoulliMeasure3D)
      atTop (𝓝 0) := by
  obtain ⟨C, hC, hrep⟩ := filter_replace (σ := σ) hF
  have hF2 : Continuous fun E => F E ^ 2 := hF.cont.pow 2
  have hF2c : HasCompactSupport fun E => F E ^ 2 := hF.cpt.comp_left (g := fun x : ℝ => x ^ 2) (by simp)
  have hF2s : tsupport (fun E => F E ^ 2) ⊆ Ioo a b := by
    refine (closure_mono fun x hx => ?_).trans hs
    rw [Function.mem_support] at hx ⊢
    exact fun h => hx (by rw [h]; simp)
  have hw := hW v hv (√(2 / α) • ξ) _ hF2 hF2c hF2s
  have hη : Tendsto (fun T : ℝ => α / (2 * T)) atTop (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, (eventually_gt_atTop 0).mono fun T hT => mem_Ioi.2 (by positivity)⟩
    have : Tendsto (fun T : ℝ => 2 * T) atTop atTop := tendsto_id.const_mul_atTop two_pos
    exact this.const_div_atTop α
  have hw2 := hw.comp hη
  have hsq : Tendsto (fun T : ℝ => ENNReal.ofReal (C * ‖v‖ ^ 2 * √(α / (2 * T)))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun T : ℝ => C * ‖v‖ ^ 2 * √(α / (2 * T))) atTop (𝓝 (C * ‖v‖ ^ 2 * √0)) :=
      ((Real.continuous_sqrt.tendsto 0).comp (tendsto_nhdsWithin_iff.1 hη).1).const_mul _
    have := (ENNReal.continuous_ofReal.tendsto _).comp h1
    simpa [Function.comp_def] using this
  have hsum := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal ((α * Real.pi)⁻¹)) (hsq.add hw2) (Or.inr ENNReal.ofReal_ne_top)
  rw [add_zero, mul_zero] at hsum
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [eventually_gt_atTop 0] with T hT
  have hηT : 0 < α / (2 * T) := by positivity
  have hp : √(α / (2 * T)) • √(2 / α) • ξ = (√T)⁻¹ • ξ := by
    rw [smul_smul, ← Real.sqrt_mul hηT.le, ← Real.sqrt_inv]; congr 2; field_simp
  simp only [Function.comp_apply, hp]
  have hcst : ENNReal.ofReal (C * ‖v‖ ^ 2 * √(α / (2 * T))) =
      ∫⁻ _ω, ENNReal.ofReal (C * ‖v‖ ^ 2 * √(α / (2 * T))) ∂bernoulliMeasure3D := by simp
  rw [hcst, ← lintegral_add_left measurable_const,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun ω => ?_
  rw [← ofReal_norm (_ - _), ← ofReal_norm (_ - _), ← ENNReal.ofReal_add (by positivity) (norm_nonneg _),
    ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hB : ∫ u in Ioi (0 : ℝ), Real.exp (-α * u) * Zinf σ D (filt σ F v) ξ ω u =
      (α * Real.pi)⁻¹ * (Real.pi * ∫ E, F E ^ 2 / (1 + D E * nsq (√(2 / α) • ξ) / 2) ∂(vectorMeasure σ ω v)) := by
    rw [laplace_Zinf hD0 hD ξ hα ω, integral_filt hF.cont, ← integral_const_mul, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun E => ?_)
    simp only
    rw [nsq_smul, Real.sq_sqrt (by positivity)]
    have h0 : 0 ≤ D E * nsq ξ := mul_nonneg (hD0 E) (nsq_nonneg ξ)
    have h1 : α + D E * nsq ξ ≠ 0 := by positivity
    have h2 : 1 + D E * (2 / α * nsq ξ) / 2 ≠ 0 := by
      have : 0 ≤ D E * (2 / α * nsq ξ) / 2 := by
        rw [mul_left_comm]; positivity
      positivity
    have h3 : 1 + D E * (2 / α * nsq ξ) / 2 = (α + D E * nsq ξ) / α := by field_simp
    rw [h3]
    field_simp
  rw [laplace_ZT _ ξ hα hT, hB, Complex.ofReal_mul, ← mul_sub, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (by positivity)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine (norm_sub_le_norm_sub_add_norm_sub _
    (∫ E, ((F E ^ 2 : ℝ) : ℂ) * (((α / (2 * T) : ℝ) : ℂ) * resPhase σ ω v ((√T)⁻¹ • ξ) E (α / (2 * T)))) _).trans ?_
  exact add_le_add (hrep ω v _ _ hηT) le_rfl

/-! ### Regularity in time -/

lemma phase_site0 (p : Fin 3 → ℝ) : phase p (siteBasis 0) = siteBasis 0 := by
  ext x
  rw [phase_apply, siteBasis_apply]
  split_ifs with h
  · rw [h, pw]; simp [dotp]
  · rw [mul_zero]

/-- `‖[U_p, exp(-isH)]φ‖² ≤ 2(‖φ‖² - Re Z) + 2‖φ‖ ‖U_p φ - φ‖`. -/
lemma comm_sq_le (ω : Config3D) (F : ℝ → ℝ) (v : Hilb3D) (p : Fin 3 → ℝ) (s : ℝ) :
    ‖commF σ (fun t => (F t : ℂ)) p s ω v‖ ^ 2 ≤ 2 * (‖filt σ F v ω‖ ^ 2 - (timePhase σ ω (filt σ F v ω) p s).re) +
      2 * (‖filt σ F v ω‖ * ‖phase p (filt σ F v ω) - filt σ F v ω‖) := by
  set φ := filt σ F v ω with hφ
  have e1 : commF σ (fun t => (F t : ℂ)) p s ω v = phase p (evol σ ω s φ) - evol σ ω s (phase p φ) := rfl
  have e2 := norm_sub_sq (𝕜 := ℂ) (phase p (evol σ ω s φ)) (evol σ ω s (phase p φ))
  rw [norm_phase_apply, norm_evol_apply, norm_evol_apply, norm_phase_apply] at e2
  have e3 : ⟪phase p (evol σ ω s φ), evol σ ω s (phase p φ)⟫_ℂ =
      ⟪phase p (evol σ ω s φ), evol σ ω s φ⟫_ℂ + ⟪phase p (evol σ ω s φ), evol σ ω s (phase p φ - φ)⟫_ℂ := by
    rw [map_sub, inner_sub_right]; ring
  have e4 : (⟪phase p (evol σ ω s φ), evol σ ω s φ⟫_ℂ).re = (timePhase σ ω φ p s).re := by
    rw [timePhase, ← inner_conj_symm]; exact Complex.conj_re _
  have e5 : ‖⟪phase p (evol σ ω s φ), evol σ ω s (phase p φ - φ)⟫_ℂ‖ ≤ ‖φ‖ * ‖phase p φ - φ‖ := by
    refine (norm_inner_le_norm _ _).trans ?_
    rw [norm_phase_apply, norm_evol_apply, norm_evol_apply]
  have e6 := (abs_le.1 (Complex.abs_re_le_norm ⟪phase p (evol σ ω s φ), evol σ ω s (phase p φ - φ)⟫_ℂ)).1
  rw [e1, e2, e3, map_add]
  change ‖φ‖ ^ 2 - 2 * ((⟪phase p (evol σ ω s φ), evol σ ω s φ⟫_ℂ).re +
    (⟪phase p (evol σ ω s φ), evol σ ω s (phase p φ - φ)⟫_ℂ).re) + ‖φ‖ ^ 2 ≤ _
  rw [e4]; linarith

/-- `|Z(u+s) - Z(u)| ≤ ‖φ‖ ‖[U_p, exp(-isH)] F(H) exp(-iuH)v‖`. -/
lemma phase_step (ω : Config3D) {F : ℝ → ℝ} (hF : Continuous F) (v : Hilb3D) (p : Fin 3 → ℝ) (u s : ℝ) :
    ‖timePhase σ ω (filt σ F v ω) p (u + s) - timePhase σ ω (filt σ F v ω) p u‖ ≤
      ‖filt σ F v ω‖ * ‖commF σ (fun t => (F t : ℂ)) p s ω (evol σ ω u v)‖ := by
  set φ := filt σ F v ω with hφ
  have hF' : Continuous fun t => (F t : ℂ) := Complex.continuous_ofReal.comp hF
  have h0 : evol σ ω (u + s) φ = evol σ ω s (evol σ ω u φ) := by rw [add_comm, evol_add]; rfl
  have h1 : cfcC (fun t => (F t : ℂ)) (ham3D σ ω) (evol σ ω u v) = evol σ ω u φ :=
    congrArg (fun A : Op3D => A v) (cfcC_comm ω hF' (cont_ev u))
  have h2 : commF σ (fun t => (F t : ℂ)) p s ω (evol σ ω u v) =
      phase p (evol σ ω s (evol σ ω u φ)) - evol σ ω s (phase p (evol σ ω u φ)) := by
    rw [← h1]; rfl
  have h3 : ⟪evol σ ω s (evol σ ω u φ), evol σ ω s (phase p (evol σ ω u φ))⟫_ℂ =
      ⟪evol σ ω u φ, phase p (evol σ ω u φ)⟫_ℂ := by
    rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint, star_evol]
    have : evol σ ω (-s) (evol σ ω s (phase p (evol σ ω u φ))) = phase p (evol σ ω u φ) := by
      have h := evol_add (σ := σ) ω (-s) s
      rw [neg_add_cancel, evol_zero] at h
      exact (congrArg (fun A : Op3D => A (phase p (evol σ ω u φ))) h).symm
    rw [this]
  rw [timePhase, timePhase, h0, ← h3, ← inner_sub_right, ← h2]
  refine (norm_inner_le_norm _ _).trans ?_
  rw [norm_evol_apply, norm_evol_apply]

end

end Anderson3D.Diffu
