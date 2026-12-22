import Anderson3D.DiffuTime

/-!
# Diffusion, analytic part: removal of the time average

`time_limit`: for `φ = F(H)v`, `F` Lipschitz with compact support in `(a, b)`, `v` finitely supported, the weak Abel
profile gives `E |Z_T(1) - Z_∞(1)| → 0` as `T → ∞`. After Goel, Section 4.
-/

namespace Anderson3D.Diffu

open MeasureTheory Set Filter Topology Anderson3D Anderson3D.Operator Anderson3D.VectorSpectral ProbabilityTheory
open scoped InnerProductSpace ENNReal ComplexConjugate NNReal

noncomputable section

attribute [local irreducible] filt vectorMeasure evol timePhase

variable {σ : ℝ}

/-- Trapezoid: `1` on `[0, 2h]`, `0` beyond `3h`. -/
def trap (h r : ℝ) : ℝ := max 0 (min 1 (3 - |r| / h))

lemma trap_mem (h r : ℝ) : 0 ≤ trap h r ∧ trap h r ≤ 1 := ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
lemma cont_trap (h : ℝ) : Continuous (trap h) := by unfold trap; fun_prop
lemma trap_one {h r : ℝ} (hh : 0 < h) (h0 : 0 ≤ r) (h1 : r ≤ 2 * h) : trap h r = 1 := by
  have : r / h ≤ 2 := (div_le_iff₀ hh).2 h1
  rw [trap, abs_of_nonneg h0, min_eq_left (by linarith), max_eq_right zero_le_one]
lemma trap_zero {h r : ℝ} (hh : 0 < h) (h1 : 3 * h ≤ |r|) : trap h r = 0 := by
  have : 3 ≤ |r| / h := (le_div_iff₀ hh).2 h1
  rw [trap, max_eq_left ((min_le_right _ _).trans (by linarith))]
lemma trap_cpt {h : ℝ} (hh : 0 < h) : HasCompactSupport (trap h) := by
  refine HasCompactSupport.intro (isCompact_Icc (a := -(3 * h)) (b := 3 * h)) fun x hx => trap_zero hh ?_
  by_contra h1
  push Not at h1
  exact hx ⟨(abs_lt.1 h1).1.le, (abs_lt.1 h1).2.le⟩

/-- Tent on `[1, 1 + h]`. -/
def tent (h r : ℝ) : ℝ := max 0 (1 - |r - (1 + h / 2)| / (h / 2))

lemma cont_tent (h : ℝ) : Continuous (tent h) := by unfold tent; fun_prop
lemma tent_nonneg (h r : ℝ) : 0 ≤ tent h r := le_max_left _ _
lemma tent_zero {h r : ℝ} (hh : 0 < h) (h1 : r ∉ Icc 1 (1 + h)) : tent h r = 0 := by
  rw [tent, max_eq_left]
  rw [sub_nonpos, le_div_iff₀ (by linarith), one_mul]
  by_contra h2
  push Not at h2
  have := abs_lt.1 h2
  exact h1 ⟨by linarith [this.1], by linarith [this.2]⟩
lemma tent_cpt {h : ℝ} (hh : 0 < h) : HasCompactSupport (tent h) :=
  HasCompactSupport.intro (isCompact_Icc (a := 1) (b := 1 + h)) fun _ hx => tent_zero hh hx

lemma tent_int_pos {h : ℝ} (hh : 0 < h) : 0 < ∫ u in Ioi (0 : ℝ), tent h u := by
  have hi : Integrable (tent h) := (cont_tent h).integrable_of_hasCompactSupport (tent_cpt hh)
  have e : ∫ u in Ioi (0 : ℝ), tent h u = ∫ u, tent h u := by
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun u hu => tent_zero hh fun h2 => hu ?_
    exact mem_Ioi.2 (by linarith [h2.1])
  rw [e]
  refine (cont_tent h).integral_pos_of_hasCompactSupport_nonneg_nonzero (tent_cpt hh) (tent_nonneg h) (x := 1 + h / 2) ?_
  simp [tent]

section

variable {D : ℝ → ℝ} (hD0 : ∀ E, 0 ≤ D E) (hD : Measurable D) {F : ℝ → ℝ} (hF : Filt F) (v : Hilb3D) (ξ : Fin 3 → ℝ)

/-- `E ∫ (1 - exp(-h D|ξ|²)) dμ_φ`. -/
def loss (σ : ℝ) (D F : ℝ → ℝ) (v : Hilb3D) (ξ : Fin 3 → ℝ) (h : ℝ) : ℝ≥0∞ :=
  ∫⁻ ω, ENNReal.ofReal (∫ E, (1 - Real.exp (-(h * (D E * nsq ξ)))) ∂(vectorMeasure σ ω (filt σ F v ω)))
    ∂bernoulliMeasure3D

include hD0 hD hF

omit hD0 hD in
lemma exists_filt_bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ ω, ‖filt σ F v ω‖ ≤ C := by
  obtain ⟨M, h0, -, h⟩ := norm_filter_le (σ := σ) hF
  exact ⟨M * ‖v‖, by positivity, fun ω => by unfold filt; exact h ω v⟩

omit hF in
lemma loss_int_mem {h : ℝ} (hh : 0 ≤ h) (ω : Config3D) (φ : Hilb3D) :
    0 ≤ ∫ E, (1 - Real.exp (-(h * (D E * nsq ξ)))) ∂(vectorMeasure σ ω φ) ∧
      ∫ E, (1 - Real.exp (-(h * (D E * nsq ξ)))) ∂(vectorMeasure σ ω φ) ≤ ‖φ‖ ^ 2 := by
  constructor
  · exact integral_nonneg fun E => sub_nonneg.2 (exp_mem hD0 ξ hh E).2
  · have := integral_mono (μ := vectorMeasure σ ω φ) ((integrable_const 1).sub (int_exp hD0 hD ξ hh ω φ))
      (integrable_const (1 : ℝ)) fun E => sub_le_self 1 (exp_mem hD0 ξ hh E).1
    refine this.trans (le_of_eq ?_)
    rw [integral_const, real_univ, smul_eq_mul, mul_one]

omit hD0 in
lemma meas_loss (h : ℝ) : Measurable fun ω => ENNReal.ofReal
    (∫ E, (1 - Real.exp (-(h * (D E * nsq ξ)))) ∂(vectorMeasure σ ω (filt σ F v ω))) := by
  obtain ⟨C, hC0, hC⟩ := exists_filt_bound (σ := σ) hF v
  have hφ := (continuous_filt (σ := σ) hF.cont v).measurable
  refine Measurable.ennreal_ofReal ?_
  have h1 := meas_specInt (σ := σ) hφ hC (Y := Unit)
    (f := fun z : Unit × ℝ => 1 - Real.exp (-(h * (D z.2 * nsq ξ)))) (by fun_prop)
  have h2 : Measurable fun ω : Config3D => (ω, ()) := by fun_prop
  have h3 := Measurable.comp h1 h2
  simp only [Function.comp_def] at h3
  exact h3

lemma tendsto_loss : Tendsto (loss σ D F v ξ) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨C, hC0, hC⟩ := exists_filt_bound (σ := σ) hF v
  have hφ := (continuous_filt (σ := σ) hF.cont v).measurable
  have e0 : (0 : ℝ≥0∞) = ∫⁻ _ω, (0 : ℝ≥0∞) ∂bernoulliMeasure3D := by simp
  rw [e0]
  refine tendsto_lintegral_filter_of_dominated_convergence (fun _ => ENNReal.ofReal (C ^ 2))
    (Eventually.of_forall fun h => ?_) ?_ (by simp) (Eventually.of_forall fun ω => ?_)
  · exact meas_loss hD hF v ξ h
  · filter_upwards [self_mem_nhdsWithin] with h hh
    exact Eventually.of_forall fun ω => ENNReal.ofReal_le_ofReal
      ((loss_int_mem hD0 hD ξ (mem_Ioi.1 hh).le ω _).2.trans (pow_le_pow_left₀ (norm_nonneg _) (hC ω) 2))
  · have h1 : Tendsto (fun h : ℝ => ∫ E, (1 - Real.exp (-(h * (D E * nsq ξ)))) ∂(vectorMeasure σ ω (filt σ F v ω)))
        (𝓝[>] 0) (𝓝 (∫ _E, (0 : ℝ) ∂(vectorMeasure σ ω (filt σ F v ω)))) := by
      refine tendsto_integral_filter_of_dominated_convergence (fun _ => 1)
        (Eventually.of_forall fun h => Measurable.aestronglyMeasurable (by fun_prop)) ?_ (integrable_const _)
        (Eventually.of_forall fun E => ?_)
      · filter_upwards [self_mem_nhdsWithin] with h hh
        refine Eventually.of_forall fun E => ?_
        have := exp_mem hD0 ξ (mem_Ioi.1 hh).le E
        rw [Real.norm_of_nonneg (by linarith)]; linarith
      · have h2 : Continuous fun h : ℝ => 1 - Real.exp (-(h * (D E * nsq ξ))) := by fun_prop
        have h3 := (h2.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
        simpa using h3
    rw [integral_zero] at h1
    have := (ENNReal.continuous_ofReal.tendsto _).comp h1
    simpa [Function.comp_def] using this

/-- `Y_T = Z_T - Z_∞` tends to zero against continuous weights. -/
lemma weights_conv {a b : ℝ} (hW : WeakAbel σ a b D) (hs : tsupport F ⊆ Ioo a b) (hv : v ∈ FinSupp) {w : ℝ → ℝ}
    (hw : Continuous w) (hc : HasCompactSupport w) :
    Tendsto (fun T : ℝ => ∫⁻ ω, ‖∫ u in Ioi (0 : ℝ), (w u : ℂ) *
      (ZT σ (filt σ F v) ξ T ω u - (Zinf σ D (filt σ F v) ξ ω u : ℂ))‖ₑ ∂bernoulliMeasure3D) atTop (𝓝 0) := by
  obtain ⟨C, hC0, hC⟩ := exists_filt_bound (σ := σ) hF v
  have hφ := continuous_filt (σ := σ) hF.cont v
  -- truncate to `u ≥ 0` to have bounds everywhere
  set Y : ℝ → Config3D → ℝ → ℂ := fun T ω u =>
    ZT σ (filt σ F v) ξ T ω (max u 0) - (Zinf σ D (filt σ F v) ξ ω (max u 0) : ℂ) with hY
  have hYe : ∀ (g : ℝ → ℝ) T ω, ∫ u in Ioi (0 : ℝ), (g u : ℂ) * Y T ω u = ∫ u in Ioi (0 : ℝ), (g u : ℂ) *
      (ZT σ (filt σ F v) ξ T ω u - (Zinf σ D (filt σ F v) ξ ω u : ℂ)) := fun g T ω =>
    setIntegral_congr_fun measurableSet_Ioi fun u hu => by simp only [hY, max_eq_left (mem_Ioi.1 hu).le]
  have hZTm : ∀ T, Measurable (Function.uncurry (ZT σ (filt σ F v) ξ T)) := fun T => (cont_ZT hφ ξ T).measurable
  have hZm := meas_Zinf (σ := σ) hD hφ.measurable hC ξ
  have hp : ∀ ω : Config3D, Measurable fun u : ℝ => (ω, u) := fun ω => measurable_prodMk_left
  have hZT1 : ∀ T ω, Measurable fun u => ZT σ (filt σ F v) ξ T ω u := fun T ω => by
    have h1 := Measurable.comp (hZTm T) (hp ω)
    simp only [Function.comp_def, Function.uncurry] at h1
    exact h1
  have hZ1 : ∀ ω, Measurable fun u => Zinf σ D (filt σ F v) ξ ω u := fun ω => by
    have h1 := Measurable.comp hZm (hp ω)
    simp only [Function.comp_def, Function.uncurry] at h1
    exact h1
  have hYm : ∀ T, Measurable (Function.uncurry (Y T)) := fun T => by
    have hm : Measurable fun q : Config3D × ℝ => (q.1, max q.2 0) := by fun_prop
    have h1 := Measurable.comp (hZTm T) hm
    have h2 := Complex.measurable_ofReal.comp (Measurable.comp hZm hm)
    simp only [Function.comp_def, Function.uncurry] at h1 h2
    exact h1.sub h2
  have hYb : ∀ T ω u, ‖Y T ω u‖ ≤ C ^ 2 + C ^ 2 := fun T ω u => by
    have h1 : ‖filt σ F v ω‖ ^ 2 ≤ C ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hC ω) 2
    refine (norm_sub_le _ _).trans (add_le_add ((norm_timePhase_le _ _ _ _).trans h1) ?_)
    rw [Complex.norm_real]
    exact (norm_Zinf_le hD0 _ ξ ω (le_max_right _ _)).trans h1
  have h := weight_ext (P := bernoulliMeasure3D) (l := atTop) hYb hYm (fun n => ?_) hw hc
  · simpa only [hYe] using h
  · have h1 := laplace_conv hD0 hD hW hF hs hv ξ (α := (n : ℝ) + 1) (by positivity)
    refine h1.congr fun T => lintegral_congr fun ω => ?_
    rw [hYe]
    have hi := integrable_expneg (η := (n : ℝ) + 1) (by positivity)
    have hi1 : IntegrableOn (fun u : ℝ => (Real.exp (-((n : ℝ) + 1) * u) : ℂ) * ZT σ (filt σ F v) ξ T ω u) (Ioi 0) := by
      refine (hi.mul_const (‖filt σ F v ω‖ ^ 2)).mono' (Measurable.aestronglyMeasurable ?_)
        (Eventually.of_forall fun u => ?_)
      · exact Measurable.mul (by fun_prop) (hZT1 T ω)
      · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
        exact mul_le_mul_of_nonneg_left (norm_timePhase_le _ _ _ _) (Real.exp_pos _).le
    have hi2 : IntegrableOn (fun u : ℝ => ((Real.exp (-((n : ℝ) + 1) * u) * Zinf σ D (filt σ F v) ξ ω u : ℝ) : ℂ))
        (Ioi 0) := by
      refine Integrable.ofReal (𝕜 := ℂ) (f := fun u : ℝ => Real.exp (-((n : ℝ) + 1) * u) * Zinf σ D (filt σ F v) ξ ω u) ?_
      refine (hi.mul_const (‖filt σ F v ω‖ ^ 2)).mono' (Measurable.aestronglyMeasurable ?_) ?_
      · exact Measurable.mul (by fun_prop) (hZ1 ω)
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
        rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
        exact mul_le_mul_of_nonneg_left (norm_Zinf_le hD0 _ ξ ω (mem_Ioi.1 hu).le) (Real.exp_pos _).le
    rw [← integral_complex_ofReal, ← integral_sub hi1 hi2]
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun u => ?_)
    simp only; push_cast; ring

omit hD0 hD in
lemma cont_commT (T : ℝ) : Continuous fun q : ℝ × Config3D =>
    commF σ (fun t => (F t : ℂ)) ((√T)⁻¹ • ξ) (q.1 * T) q.2 v :=
  cont_op (A := fun z : ℝ × Config3D => commF σ (fun t => (F t : ℂ)) ((√T)⁻¹ • ξ) z.1 z.2)
    (a := fun q : ℝ × Config3D => (q.1 * T, q.2)) (continuous_commF hF.contC _) (by fun_prop) continuous_const

omit hD0 hD in
lemma meas_rho2 (T : ℝ) : Measurable fun r : ℝ => rho2 σ (fun t => (F t : ℂ)) ((√T)⁻¹ • ξ) (r * T) := by
  have h := (cont_commT (σ := σ) hF (siteBasis 0) ξ T).enorm.measurable.pow_const 2
  exact h.lintegral_prod_right' (ν := bernoulliMeasure3D)

omit hD0 hD in
/-- Window estimate from subadditivity. -/
lemma window {h s : ℝ} (hh : 0 < h) (hs : s ∈ Icc 0 h) (T : ℝ) :
    ENNReal.ofReal h * rho2 σ (fun t => (F t : ℂ)) ((√T)⁻¹ • ξ) (s * T) ≤
      4 * ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (trap h r) * rho2 σ (fun t => (F t : ℂ)) ((√T)⁻¹ • ξ) (r * T) := by
  set ρ : ℝ → ℝ≥0∞ := fun r => rho2 σ (fun t => (F t : ℂ)) ((√T)⁻¹ • ξ) (r * T) with hρ
  have hρm : Measurable ρ := meas_rho2 hF ξ T
  set G : ℝ → ℝ≥0∞ := (Ioi (0 : ℝ)).indicator fun r => ENNReal.ofReal (trap h r) * ρ r with hG
  have hGm : Measurable G := (((cont_trap h).measurable.ennreal_ofReal).mul hρm).indicator measurableSet_Ioi
  have hG1 : ∀ r, 0 < r → r ≤ 2 * h → G r = ρ r := fun r h0 h1 => by
    rw [hG, indicator_of_mem (mem_Ioi.2 h0), trap_one hh h0.le h1, ENNReal.ofReal_one, one_mul]
  have e1 : ENNReal.ofReal h * ρ s = ∫⁻ _r in Ioo h (2 * h), ρ s := by
    rw [setLIntegral_const, Real.volume_Ioo, mul_comm]; congr 2; ring
  have e2 : ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (trap h r) * ρ r = ∫⁻ r, G r :=
    (lintegral_indicator measurableSet_Ioi _).symm
  change ENNReal.ofReal h * ρ s ≤ 4 * ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (trap h r) * ρ r
  rw [e1, e2]
  calc _ ≤ ∫⁻ r in Ioo h (2 * h), (2 * G r + 2 * G (r - s)) := by
        refine setLIntegral_mono (by fun_prop) fun r hr => ?_
        rw [hG1 r (hh.trans hr.1) hr.2.le, hG1 (r - s) (by linarith [hr.1, hs.2]) (by linarith [hr.2, hs.1])]
        have := rho2_sub (σ := σ) hF.contC ((√T)⁻¹ • ξ) (s * T) (r * T)
        rwa [← sub_mul] at this
    _ ≤ ∫⁻ r, (2 * G r + 2 * G (r - s)) := setLIntegral_le_lintegral _ _
    _ = _ := by
        rw [lintegral_add_left (by fun_prop), lintegral_const_mul _ hGm, lintegral_const_mul _ (by fun_prop),
          lintegral_sub_right_eq_self G s, ← add_mul]
        norm_num

/-- For one sample, the averaged commutator is controlled by the loss, the frequency and `Y_T`. -/
lemma comm_avg {h : ℝ} (hh : 0 < h) (T : ℝ) {C : ℝ} (hC : ∀ ω, ‖filt σ F v ω‖ ≤ C) (ω : Config3D) :
    ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (trap h r) *
        ‖commF σ (fun t => (F t : ℂ)) ((√T)⁻¹ • ξ) (r * T) ω v‖ₑ ^ 2 ≤
      ENNReal.ofReal (6 * h) * ENNReal.ofReal
          (∫ E, (1 - Real.exp (-(3 * h * (D E * nsq ξ)))) ∂(vectorMeasure σ ω (filt σ F v ω))) +
        ENNReal.ofReal (6 * h * C) * ‖phase ((√T)⁻¹ • ξ) (filt σ F v ω) - filt σ F v ω‖ₑ +
        2 * ‖∫ u in Ioi (0 : ℝ), (trap h u : ℂ) *
          (ZT σ (filt σ F v) ξ T ω u - (Zinf σ D (filt σ F v) ξ ω u : ℂ))‖ₑ := by
  set φ := filt σ F v ω with hφd
  set p := (√T)⁻¹ • ξ with hp
  set Lω : ℝ := ∫ E, (1 - Real.exp (-(3 * h * (D E * nsq ξ)))) ∂(vectorMeasure σ ω φ) with hL
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC ω)
  have hL0 : 0 ≤ Lω := (loss_int_mem hD0 hD ξ (by positivity) ω φ).1
  have hφ := continuous_filt (σ := σ) hF.cont v
  have htr : Integrable (trap h) := (cont_trap h).integrable_of_hasCompactSupport (trap_cpt hh)
  have hcm : Continuous fun r : ℝ => commF σ (fun t => (F t : ℂ)) p (r * T) ω v := by
    have h1 : Continuous fun r : ℝ => (r, ω) := by fun_prop
    have h2 := Continuous.comp (cont_commT (σ := σ) hF v ξ T) h1
    simp only [Function.comp_def] at h2
    exact h2
  have hZT1 : Continuous fun u => ZT σ (filt σ F v) ξ T ω u := by
    have h1 : Continuous fun r : ℝ => (ω, r) := by fun_prop
    have h2 := Continuous.comp (cont_ZT (σ := σ) hφ ξ T) h1
    simp only [Function.comp_def, Function.uncurry] at h2
    exact h2
  have hZ1 : Measurable fun u => Zinf σ D (filt σ F v) ξ ω u := by
    have h1 : Measurable fun r : ℝ => (ω, r) := by fun_prop
    have h2 := Measurable.comp (meas_Zinf (σ := σ) hD hφ.measurable hC ξ) h1
    simp only [Function.comp_def, Function.uncurry] at h2
    exact h2
  -- integrability of the three pieces
  have hYi : IntegrableOn (fun u : ℝ => (trap h u : ℂ) *
      (ZT σ (filt σ F v) ξ T ω u - (Zinf σ D (filt σ F v) ξ ω u : ℂ))) (Ioi 0) := by
    refine (htr.integrableOn.mul_const (‖φ‖ ^ 2 + ‖φ‖ ^ 2)).mono' (Measurable.aestronglyMeasurable ?_) ?_
    · exact Measurable.mul (Complex.measurable_ofReal.comp (cont_trap h).measurable)
        (hZT1.measurable.sub (Complex.measurable_ofReal.comp hZ1))
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (trap_mem h u).1]
      refine mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add (norm_timePhase_le _ _ _ _) ?_))
        (trap_mem h u).1
      rw [Complex.norm_real]; exact norm_Zinf_le hD0 _ ξ ω (mem_Ioi.1 hu).le
  set d := ‖phase p φ - φ‖ with hd
  have hpt : ∀ r ∈ Ioi (0 : ℝ), trap h r * ‖commF σ (fun t => (F t : ℂ)) p (r * T) ω v‖ ^ 2 ≤
      trap h r * (2 * Lω + 2 * (C * d)) - 2 * ((trap h r : ℂ) *
        (ZT σ (filt σ F v) ξ T ω r - (Zinf σ D (filt σ F v) ξ ω r : ℂ))).re := fun r hr => by
    rcases le_or_gt (3 * h) r with h3 | h3
    · rw [trap_zero hh (h3.trans (le_abs_self r))]; simp
    · have h1 := comm_sq_le (σ := σ) ω F v p (r * T)
      have h2 : ‖φ‖ ^ 2 - Zinf σ D (filt σ F v) ξ ω r ≤ Lω := by
        rw [Zinf, hL, ← real_univ (σ := σ) ω φ]
        have e : (vectorMeasure σ ω φ).real univ = ∫ _E, (1 : ℝ) ∂(vectorMeasure σ ω φ) := by simp
        rw [e, ← integral_sub (integrable_const _) (int_exp hD0 hD ξ (mem_Ioi.1 hr).le ω φ)]
        refine integral_mono ((integrable_const _).sub (int_exp hD0 hD ξ (mem_Ioi.1 hr).le ω φ))
          ((integrable_const _).sub (int_exp hD0 hD ξ (by positivity) ω φ)) fun E => ?_
        refine sub_le_sub_left (Real.exp_le_exp.2 (neg_le_neg ?_)) 1
        exact mul_le_mul_of_nonneg_right h3.le (mul_nonneg (hD0 E) (nsq_nonneg ξ))
      have h4 : ((trap h r : ℂ) * (ZT σ (filt σ F v) ξ T ω r - (Zinf σ D (filt σ F v) ξ ω r : ℂ))).re =
          trap h r * ((timePhase σ ω φ p (r * T)).re - Zinf σ D (filt σ F v) ξ ω r) := by
        rw [Complex.re_ofReal_mul, Complex.sub_re, Complex.ofReal_re]; rfl
      have h5 : ‖φ‖ * d ≤ C * d := mul_le_mul_of_nonneg_right (hC ω) (norm_nonneg _)
      rw [h4]
      have := mul_le_mul_of_nonneg_left (h1.trans (b := _) (add_le_add_left (le_refl _) _)) (trap_mem h r).1
      nlinarith [(trap_mem h r).1, mul_le_mul_of_nonneg_left h2 (trap_mem h r).1,
        mul_le_mul_of_nonneg_left h5 (trap_mem h r).1]
  have hint : IntegrableOn (fun r => trap h r * ‖commF σ (fun t => (F t : ℂ)) p (r * T) ω v‖ ^ 2) (Ioi 0) := by
    refine Integrable.integrableOn (Continuous.integrable_of_hasCompactSupport ?_ ((trap_cpt hh).mul_right))
    exact (cont_trap h).mul (hcm.norm.pow 2)
  have hYr : IntegrableOn (fun r => ((trap h r : ℂ) *
        (ZT σ (filt σ F v) ξ T ω r - (Zinf σ D (filt σ F v) ξ ω r : ℂ))).re) (Ioi 0) := hYi.re
  have htri : ∫ r in Ioi (0 : ℝ), trap h r ≤ 3 * h := by
    calc _ ≤ ∫ r in Ioi (0 : ℝ), (Ioc 0 (3 * h)).indicator (fun _ => (1 : ℝ)) r := by
          refine setIntegral_mono_on htr.integrableOn ?_ measurableSet_Ioi fun r hr => ?_
          · exact ((integrable_indicator_iff measurableSet_Ioc).2 (integrableOn_const measure_Ioc_lt_top.ne)).integrableOn
          · rcases le_or_gt r (3 * h) with h3 | h3
            · rw [indicator_of_mem (mem_Ioc.2 ⟨hr, h3⟩)]; exact (trap_mem h r).2
            · rw [trap_zero hh (h3.le.trans (le_abs_self r))]; exact indicator_nonneg (fun _ _ => zero_le_one) _
      _ = 3 * h := by
          rw [setIntegral_indicator measurableSet_Ioc, inter_eq_right.2 fun r hr => hr.1, setIntegral_const]
          rw [measureReal_def, Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal (by positivity), smul_eq_mul, mul_one]
  clear_value Lω
  have hreal : ∫ r in Ioi (0 : ℝ), trap h r * ‖commF σ (fun t => (F t : ℂ)) p (r * T) ω v‖ ^ 2 ≤
      6 * h * Lω + 6 * h * C * d + 2 * ‖∫ u in Ioi (0 : ℝ), (trap h u : ℂ) *
          (ZT σ (filt σ F v) ξ T ω u - (Zinf σ D (filt σ F v) ξ ω u : ℂ))‖ := by
    refine (setIntegral_mono_on hint ((htr.integrableOn.mul_const _).sub (hYr.const_mul 2)) measurableSet_Ioi hpt).trans ?_
    change ∫ r in Ioi (0 : ℝ), (trap h r * (2 * Lω + 2 * (C * d)) - 2 * ((trap h r : ℂ) *
        (ZT σ (filt σ F v) ξ T ω r - (Zinf σ D (filt σ F v) ξ ω r : ℂ))).re) ≤ _
    have e1 : ∫ r in Ioi (0 : ℝ), (trap h r * (2 * Lω + 2 * (C * d)) - 2 * ((trap h r : ℂ) *
        (ZT σ (filt σ F v) ξ T ω r - (Zinf σ D (filt σ F v) ξ ω r : ℂ))).re) =
        (∫ r in Ioi (0 : ℝ), trap h r) * (2 * Lω + 2 * (C * d)) - 2 * (∫ r in Ioi (0 : ℝ), (trap h r : ℂ) *
          (ZT σ (filt σ F v) ξ T ω r - (Zinf σ D (filt σ F v) ξ ω r : ℂ))).re := by
      have e2 : (∫ r in Ioi (0 : ℝ), (trap h r : ℂ) *
          (ZT σ (filt σ F v) ξ T ω r - (Zinf σ D (filt σ F v) ξ ω r : ℂ))).re = ∫ r in Ioi (0 : ℝ), ((trap h r : ℂ) *
          (ZT σ (filt σ F v) ξ T ω r - (Zinf σ D (filt σ F v) ξ ω r : ℂ))).re := (integral_re hYi).symm
      rw [e2]
      refine (integral_sub (htr.integrableOn.mul_const _) (hYr.const_mul 2)).trans ?_
      rw [integral_mul_const, integral_const_mul]
    rw [e1]
    have h6 := (abs_le.1 (Complex.abs_re_le_norm (∫ r in Ioi (0 : ℝ), (trap h r : ℂ) *
          (ZT σ (filt σ F v) ξ T ω r - (Zinf σ D (filt σ F v) ξ ω r : ℂ))))).1
    have h7 : 0 ≤ 2 * Lω + 2 * (C * d) := by positivity
    nlinarith [mul_le_mul_of_nonneg_right htri h7]
  have e3 : ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (trap h r) *
        ‖commF σ (fun t => (F t : ℂ)) p (r * T) ω v‖ₑ ^ 2 =
      ENNReal.ofReal (∫ r in Ioi (0 : ℝ), trap h r * ‖commF σ (fun t => (F t : ℂ)) p (r * T) ω v‖ ^ 2) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun r => by
      have := (trap_mem h r).1; positivity)]
    refine lintegral_congr fun r => ?_
    rw [ENNReal.ofReal_mul (trap_mem h r).1, ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  rw [e3]
  refine (ENNReal.ofReal_le_ofReal hreal).trans (le_of_eq ?_)
  rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_mul (by positivity : 0 ≤ 6 * h), ENNReal.ofReal_mul (by positivity : 0 ≤ 6 * h * C),
    ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), hd, ofReal_norm, ofReal_norm]
  norm_num

omit hD0 hD in
lemma phase_small : Tendsto (fun T : ℝ => ∫⁻ ω, ‖phase ((√T)⁻¹ • ξ) (filt σ F v ω) - filt σ F v ω‖ₑ ∂bernoulliMeasure3D)
    atTop (𝓝 0) := by
  obtain ⟨C, hC0, hC⟩ := exists_filt_bound (σ := σ) hF v
  have hφ := continuous_filt (σ := σ) hF.cont v
  have hphase : Continuous fun q : (Fin 3 → ℝ) × Hilb3D => phase q.1 q.2 := by
    refine continuous_apply_of_sites (C := 1) (fun p => ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun ψ => by
      rw [norm_phase_apply, one_mul]) fun x => ?_
    have e : (fun p : Fin 3 → ℝ => phase p (siteBasis x)) = fun p => pw p x • siteBasis x := by
      funext p; ext y
      change pw p y * siteBasis x y = pw p x * siteBasis x y
      rw [siteBasis_apply]
      split_ifs with h
      · rw [h]
      · simp
    rw [e]
    have : Continuous fun p : Fin 3 → ℝ => pw p x := by unfold pw dotp; fun_prop
    exact this.smul continuous_const
  have e0 : (0 : ℝ≥0∞) = ∫⁻ _ω, (0 : ℝ≥0∞) ∂bernoulliMeasure3D := by simp
  rw [e0]
  refine tendsto_lintegral_filter_of_dominated_convergence (fun _ => ENNReal.ofReal (C + C))
    (Eventually.of_forall fun T => ?_) (Eventually.of_forall fun T => Eventually.of_forall fun ω => ?_) (by simp)
    (Eventually.of_forall fun ω => ?_)
  · exact (((phase _).continuous.comp hφ).sub hφ).enorm.measurable
  · rw [← ofReal_norm]
    refine ENNReal.ofReal_le_ofReal ((norm_sub_le _ _).trans ?_)
    rw [norm_phase_apply]; exact add_le_add (hC ω) (hC ω)
  · have hp0 : Tendsto (fun T : ℝ => (√T)⁻¹ • ξ) atTop (𝓝 0) := by
      have := (tendsto_inv_atTop_zero.comp Real.tendsto_sqrt_atTop).smul_const ξ
      simpa using this
    have h1 : Continuous fun p : Fin 3 → ℝ => ‖phase p (filt σ F v ω) - filt σ F v ω‖ₑ :=
      ((cont_op hphase continuous_id continuous_const).sub continuous_const).enorm
    have h2 := (h1.tendsto 0).comp hp0
    have h3 : phase 0 (filt σ F v ω) = filt σ F v ω := by
      ext x; rw [phase_apply]; simp [pw, dotp]
    simpa [Function.comp_def, h3] using h2

/-- Small commutators on short time windows. -/
lemma rho_small {a b : ℝ} (hW : WeakAbel σ a b D) (hs : tsupport F ⊆ Ioo a b) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ h₀ > 0, ∀ᶠ T : ℝ in atTop, ∀ s ∈ Icc 0 h₀,
      rho2 σ (fun t => (F t : ℂ)) ((√T)⁻¹ • ξ) (s * T) ≤ ε := by
  obtain ⟨C, hC0, hC⟩ := exists_filt_bound (σ := σ) hF (siteBasis 0)
  -- choice of the window
  have hl : Tendsto (fun h : ℝ => 24 * loss σ D F (siteBasis 0) ξ (3 * h)) (𝓝[>] 0) (𝓝 0) := by
    have h1 : Tendsto (fun h : ℝ => 3 * h) (𝓝[>] 0) (𝓝[>] 0) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, by filter_upwards [self_mem_nhdsWithin] with h hh; exact mem_Ioi.2 (by have := mem_Ioi.1 hh; linarith)⟩
      have : Continuous fun h : ℝ => 3 * h := by fun_prop
      simpa using (this.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    have := ENNReal.Tendsto.const_mul (a := 24) ((tendsto_loss (σ := σ) hD0 hD hF (siteBasis 0) ξ).comp h1)
      (Or.inr (by norm_num))
    simpa [Function.comp_def] using this
  obtain ⟨h, hh1, hh⟩ := ((hl.eventually (gt_mem_nhds hε)).and self_mem_nhdsWithin).exists
  replace hh : 0 < h := hh
  refine ⟨h, hh, ?_⟩
  have hw := weights_conv (σ := σ) hD0 hD hF (siteBasis 0) ξ hW hs (Submodule.subset_span (mem_range_self 0))
    (cont_trap h) (trap_cpt hh)
  have hph := phase_small (σ := σ) hF (siteBasis 0) ξ
  have hlim : Tendsto (fun T : ℝ => 24 * loss σ D F (siteBasis 0) ξ (3 * h) +
      (24 * ENNReal.ofReal C * (∫⁻ ω, ‖phase ((√T)⁻¹ • ξ) (filt σ F (siteBasis 0) ω) - filt σ F (siteBasis 0) ω‖ₑ
        ∂bernoulliMeasure3D) + (ENNReal.ofReal h)⁻¹ * 8 * ∫⁻ ω, ‖∫ u in Ioi (0 : ℝ), (trap h u : ℂ) *
          (ZT σ (filt σ F (siteBasis 0)) ξ T ω u - (Zinf σ D (filt σ F (siteBasis 0)) ξ ω u : ℂ))‖ₑ
          ∂bernoulliMeasure3D)) atTop (𝓝 (24 * loss σ D F (siteBasis 0) ξ (3 * h) + (24 * ENNReal.ofReal C * 0 +
            (ENNReal.ofReal h)⁻¹ * 8 * 0))) := by
    refine tendsto_const_nhds.add ((ENNReal.Tendsto.const_mul hph (Or.inr ?_)).add
      (ENNReal.Tendsto.const_mul hw (Or.inr ?_)))
    · exact ENNReal.mul_ne_top (by norm_num) ENNReal.ofReal_ne_top
    · exact ENNReal.mul_ne_top (ENNReal.inv_ne_top.2 (by simpa using hh)) (by norm_num)
  simp only [mul_zero, add_zero] at hlim
  filter_upwards [hlim.eventually (gt_mem_nhds hh1)] with T hT s hsm
  refine le_trans ?_ hT.le
  have hne : ENNReal.ofReal h ≠ 0 := by simpa using hh
  have h1 := window (σ := σ) hF ξ hh hsm T
  -- exchange of sample and time
  have h2 : ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (trap h r) *
        rho2 σ (fun t => (F t : ℂ)) ((√T)⁻¹ • ξ) (r * T) =
      ∫⁻ ω, (∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (trap h r) *
        ‖commF σ (fun t => (F t : ℂ)) ((√T)⁻¹ • ξ) (r * T) ω (siteBasis 0)‖ₑ ^ 2) ∂bernoulliMeasure3D := by
    have hm := (cont_commT (σ := σ) hF (siteBasis 0) ξ T).enorm.measurable.pow_const 2
    have hm2 : Measurable fun q : ℝ × Config3D => ENNReal.ofReal (trap h q.1) *
        ‖commF σ (fun t => (F t : ℂ)) ((√T)⁻¹ • ξ) (q.1 * T) q.2 (siteBasis 0)‖ₑ ^ 2 :=
      Measurable.mul (((cont_trap h).measurable.comp measurable_fst).ennreal_ofReal) hm
    rw [← lintegral_lintegral_swap hm2.aemeasurable]
    refine lintegral_congr fun r => ?_
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]; rfl
  have h3 := lintegral_mono (μ := bernoulliMeasure3D) (comm_avg (σ := σ) hD0 hD hF (siteBasis 0) ξ hh T hC)
  rw [← h2, lintegral_add_left ?_, lintegral_add_left ((meas_loss hD hF _ ξ _).const_mul _),
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_const_mul' _ _ (by norm_num)] at h3
  swap
  · refine ((meas_loss hD hF _ ξ _).const_mul _).add (Measurable.const_mul ?_ _)
    exact (((phase _).continuous.comp (continuous_filt (σ := σ) hF.cont _)).sub
      (continuous_filt (σ := σ) hF.cont _)).enorm.measurable
  have h4 := h1.trans (mul_le_mul_of_nonneg_left h3 zero_le)
  have h5 : rho2 σ (fun t => (F t : ℂ)) ((√T)⁻¹ • ξ) (s * T) = (ENNReal.ofReal h)⁻¹ *
      (ENNReal.ofReal h * rho2 σ (fun t => (F t : ℂ)) ((√T)⁻¹ • ξ) (s * T)) := by
    rw [← mul_assoc, ENNReal.inv_mul_cancel hne ENNReal.ofReal_ne_top, one_mul]
  rw [h5]
  refine (mul_le_mul_of_nonneg_left h4 zero_le).trans (le_of_eq ?_)
  have h6 : (ENNReal.ofReal h)⁻¹ * ENNReal.ofReal h = 1 := ENNReal.inv_mul_cancel hne ENNReal.ofReal_ne_top
  rw [ENNReal.ofReal_mul (by positivity : 0 ≤ 6 * h), ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 6),
    show ENNReal.ofReal 6 = 6 by norm_num, ← loss]
  calc _ = ((ENNReal.ofReal h)⁻¹ * ENNReal.ofReal h) * (24 * loss σ D F (siteBasis 0) ξ (3 * h)) +
        (((ENNReal.ofReal h)⁻¹ * ENNReal.ofReal h) * (24 * ENNReal.ofReal C * (∫⁻ ω, ‖phase ((√T)⁻¹ • ξ)
          (filt σ F (siteBasis 0) ω) - filt σ F (siteBasis 0) ω‖ₑ ∂bernoulliMeasure3D)) +
        (ENNReal.ofReal h)⁻¹ * 8 * ∫⁻ ω, ‖∫ u in Ioi (0 : ℝ), (trap h u : ℂ) *
          (ZT σ (filt σ F (siteBasis 0)) ξ T ω u - (Zinf σ D (filt σ F (siteBasis 0)) ξ ω u : ℂ))‖ₑ
          ∂bernoulliMeasure3D) := by ring
    _ = _ := by rw [h6, one_mul, one_mul]

omit hD0 hD in
/-- First-mean continuity in time. -/
lemma step_mean (hv : v ∈ FinSupp) : ∃ K : ℝ, 0 ≤ K ∧ ∀ (T u s : ℝ), ∀ δ > 0,
    ∫⁻ ω, ‖ZT σ (filt σ F v) ξ T ω (u + s) - ZT σ (filt σ F v) ξ T ω u‖ₑ ∂bernoulliMeasure3D ≤
      ENNReal.ofReal K * (ENNReal.ofReal δ + ENNReal.ofReal δ⁻¹ *
        rho2 σ (fun t => (F t : ℂ)) ((√T)⁻¹ • ξ) (s * T)) := by
  -- bound for the commutator applied to a finitely supported vector
  have key : ∃ K : ℝ, 0 ≤ K ∧ ∀ (T u s : ℝ), ∀ δ > 0,
      ∫⁻ ω, ‖commF σ (fun t => (F t : ℂ)) ((√T)⁻¹ • ξ) (s * T) ω (evol σ ω (u * T) v)‖ₑ ∂bernoulliMeasure3D ≤
      ENNReal.ofReal K * (ENNReal.ofReal δ + ENNReal.ofReal δ⁻¹ *
        rho2 σ (fun t => (F t : ℂ)) ((√T)⁻¹ • ξ) (s * T)) := by
    have hm : ∀ (T u s : ℝ) (w : Hilb3D), Measurable fun ω =>
        ‖commF σ (fun t => (F t : ℂ)) ((√T)⁻¹ • ξ) (s * T) ω (evol σ ω (u * T) w)‖ₑ := fun T u s w =>
      (meas_commF hF.contC _ _ (by
        have h1 : Continuous fun ω : Config3D => (u * T, ω, w) := by fun_prop
        have h2 := Continuous.comp (continuous_evol_apply σ) h1
        simp only [Function.comp_def] at h2
        exact h2)).enorm
    induction hv using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨x, rfl⟩ := hw
      refine ⟨1, zero_le_one, fun T u s δ hδ => ?_⟩
      rw [ENNReal.ofReal_one, one_mul, ← rho2_unitary hF.contC _ (s * T) (u * T) x,
        ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      have e : ENNReal.ofReal δ = ∫⁻ _ω, ENNReal.ofReal δ ∂bernoulliMeasure3D := by simp
      rw [e, ← lintegral_add_left measurable_const]
      refine lintegral_mono fun ω => ?_
      set z := commF σ (fun t => (F t : ℂ)) ((√T)⁻¹ • ξ) (s * T) ω (evol σ ω (u * T) (siteBasis x))
      have hz : ‖z‖ ≤ δ + δ⁻¹ * ‖z‖ ^ 2 := by
        have h1 : δ * δ⁻¹ = 1 := mul_inv_cancel₀ hδ.ne'
        have h2 : 0 < δ⁻¹ := inv_pos.2 hδ
        nlinarith [sq_nonneg (‖z‖ - δ), mul_nonneg h2.le (sq_nonneg (‖z‖ - δ)), norm_nonneg z]
      have h3 := ENNReal.ofReal_le_ofReal hz
      rwa [ENNReal.ofReal_add hδ.le (by positivity), ENNReal.ofReal_mul (by positivity),
        ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm] at h3
    | zero =>
      refine ⟨0, le_rfl, fun T u s δ hδ => ?_⟩
      simp
    | add w₁ w₂ _ _ h1 h2 =>
      obtain ⟨K₁, hK₁, h1⟩ := h1
      obtain ⟨K₂, hK₂, h2⟩ := h2
      refine ⟨K₁ + K₂, by positivity, fun T u s δ hδ => ?_⟩
      rw [ENNReal.ofReal_add hK₁ hK₂, add_mul]
      refine le_trans ?_ (add_le_add (h1 T u s δ hδ) (h2 T u s δ hδ))
      rw [← lintegral_add_left (hm T u s w₁)]
      refine lintegral_mono fun ω => ?_
      rw [map_add, map_add]; exact enorm_add_le _ _
    | smul c w _ h1 =>
      obtain ⟨K₁, hK₁, h1⟩ := h1
      refine ⟨‖c‖ * K₁, by positivity, fun T u s δ hδ => ?_⟩
      rw [ENNReal.ofReal_mul (norm_nonneg _), mul_assoc]
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (h1 T u s δ hδ) zero_le)
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_mono fun ω => ?_
      rw [map_smul, map_smul, enorm_smul, ofReal_norm]
  obtain ⟨C, hC0, hC⟩ := exists_filt_bound (σ := σ) hF v
  obtain ⟨K, hK, h⟩ := key
  refine ⟨C * K, by positivity, fun T u s δ hδ => ?_⟩
  rw [ENNReal.ofReal_mul hC0, mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (h T u s δ hδ) zero_le)
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun ω => ?_
  have h1 := phase_step (σ := σ) ω hF.cont v ((√T)⁻¹ • ξ) (u * T) (s * T)
  rw [← add_mul] at h1
  have h2 := h1.trans (mul_le_mul_of_nonneg_right (hC ω) (norm_nonneg _))
  have h3 := ENNReal.ofReal_le_ofReal h2
  rw [ENNReal.ofReal_mul hC0, ofReal_norm, ofReal_norm] at h3
  exact h3

/-- For one sample, `Z_T(1)` is close to `Z_∞(1)` up to increments, the tested difference and the loss. -/
lemma point_avg {h : ℝ} (hh : 0 < h) (T : ℝ) (ω : Config3D) :
    ENNReal.ofReal (∫ u in Ioi (0 : ℝ), tent h u) *
        ‖ZT σ (filt σ F v) ξ T ω 1 - (Zinf σ D (filt σ F v) ξ ω 1 : ℂ)‖ₑ ≤
      ((∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal (tent h u) *
          ‖ZT σ (filt σ F v) ξ T ω (1 + (u - 1)) - ZT σ (filt σ F v) ξ T ω 1‖ₑ) +
        ENNReal.ofReal (∫ u in Ioi (0 : ℝ), tent h u) * ENNReal.ofReal
          (∫ E, (1 - Real.exp (-(h * (D E * nsq ξ)))) ∂(vectorMeasure σ ω (filt σ F v ω)))) +
        ‖∫ u in Ioi (0 : ℝ), (tent h u : ℂ) *
          (ZT σ (filt σ F v) ξ T ω u - (Zinf σ D (filt σ F v) ξ ω u : ℂ))‖ₑ := by
  obtain ⟨C, hC0, hC⟩ := exists_filt_bound (σ := σ) hF v
  set φ := filt σ F v ω with hφd
  set Lω : ℝ := ∫ E, (1 - Real.exp (-(h * (D E * nsq ξ)))) ∂(vectorMeasure σ ω φ) with hL
  have hL0 : 0 ≤ Lω := (loss_int_mem hD0 hD ξ hh.le ω φ).1
  have hφ := continuous_filt (σ := σ) hF.cont v
  have htr : Integrable (tent h) := (cont_tent h).integrable_of_hasCompactSupport (tent_cpt hh)
  have hZT1 : Continuous fun u => ZT σ (filt σ F v) ξ T ω u := by
    have h1 : Continuous fun r : ℝ => (ω, r) := by fun_prop
    have h2 := Continuous.comp (cont_ZT (σ := σ) hφ ξ T) h1
    simp only [Function.comp_def, Function.uncurry] at h2
    exact h2
  have hZ1 : Measurable fun u => Zinf σ D (filt σ F v) ξ ω u := by
    have h1 : Measurable fun r : ℝ => (ω, r) := by fun_prop
    have h2 := Measurable.comp (meas_Zinf (σ := σ) hD hφ.measurable hC ξ) h1
    simp only [Function.comp_def, Function.uncurry] at h2
    exact h2
  have hZb : ∀ u, 0 ≤ u → |Zinf σ D (filt σ F v) ξ ω u| ≤ ‖φ‖ ^ 2 := fun u hu => norm_Zinf_le hD0 _ ξ ω hu
  have hdiff : ∀ u ∈ Icc 1 (1 + h), |Zinf σ D (filt σ F v) ξ ω u - Zinf σ D (filt σ F v) ξ ω 1| ≤ Lω := by
    intro u hu
    have hu0 : 0 ≤ u := by linarith [hu.1]
    rw [Zinf, Zinf, hL, ← integral_sub (int_exp hD0 hD ξ hu0 ω _) (int_exp hD0 hD ξ zero_le_one ω _)]
    refine norm_integral_le_of_norm_le (f := fun E => Real.exp (-(u * (D E * nsq ξ))) - Real.exp (-(1 * (D E * nsq ξ))))
      ((integrable_const (1 : ℝ)).sub (int_exp hD0 hD ξ hh.le ω φ)) (Eventually.of_forall fun E => ?_)
    set q := D E * nsq ξ with hq
    have hq0 : 0 ≤ q := mul_nonneg (hD0 E) (nsq_nonneg ξ)
    have e1 : Real.exp (-(u * q)) = Real.exp (-(1 * q)) * Real.exp (-((u - 1) * q)) := by
      rw [← Real.exp_add]; congr 1; ring
    have h1 : Real.exp (-(1 * q)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    have h2 : Real.exp (-(h * q)) ≤ Real.exp (-((u - 1) * q)) :=
      Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right (by linarith [hu.2]) hq0))
    have h3 : Real.exp (-((u - 1) * q)) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [hu.1])
    rw [e1, Real.norm_eq_abs, show Real.exp (-(1 * q)) * Real.exp (-((u - 1) * q)) - Real.exp (-(1 * q)) =
      -(Real.exp (-(1 * q)) * (1 - Real.exp (-((u - 1) * q)))) by ring, abs_neg,
      abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (by linarith))]
    calc _ ≤ 1 * (1 - Real.exp (-((u - 1) * q))) := mul_le_mul_of_nonneg_right h1 (by linarith)
      _ ≤ _ := by linarith
  -- three integrable pieces
  have hbase : ∀ {g : ℝ → ℂ} {B : ℝ}, Measurable g → (∀ u ∈ Icc 1 (1 + h), ‖g u‖ ≤ B) →
      IntegrableOn (fun u => (tent h u : ℂ) * g u) (Ioi 0) := fun {g B} hg hB => by
    refine Integrable.integrableOn ((htr.mul_const B).mono' (Measurable.aestronglyMeasurable ?_)
      (Eventually.of_forall fun u => ?_))
    · exact (Complex.measurable_ofReal.comp (cont_tent h).measurable).mul hg
    · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (tent_nonneg h u)]
      by_cases hu : u ∈ Icc 1 (1 + h)
      · exact mul_le_mul_of_nonneg_left (hB u hu) (tent_nonneg h u)
      · rw [tent_zero hh hu, zero_mul, zero_mul]
  have hZTb : ∀ u, ‖ZT σ (filt σ F v) ξ T ω u‖ ≤ ‖φ‖ ^ 2 := fun u => norm_timePhase_le _ _ _ _
  have i1 := hbase (g := fun u => ZT σ (filt σ F v) ξ T ω 1 - ZT σ (filt σ F v) ξ T ω u) (B := ‖φ‖ ^ 2 + ‖φ‖ ^ 2)
    (measurable_const.sub hZT1.measurable) fun u _ => (norm_sub_le _ _).trans (add_le_add (hZTb _) (hZTb _))
  have i2 := hbase (g := fun u => ZT σ (filt σ F v) ξ T ω u - (Zinf σ D (filt σ F v) ξ ω u : ℂ))
    (B := ‖φ‖ ^ 2 + ‖φ‖ ^ 2) (hZT1.measurable.sub (Complex.measurable_ofReal.comp hZ1)) fun u hu => by
      refine (norm_sub_le _ _).trans (add_le_add (hZTb _) ?_)
      rw [Complex.norm_real]; exact hZb u (by linarith [hu.1])
  have i3 := hbase (g := fun u => ((Zinf σ D (filt σ F v) ξ ω u - Zinf σ D (filt σ F v) ξ ω 1 : ℝ) : ℂ))
    (B := Lω) (Complex.measurable_ofReal.comp (hZ1.sub measurable_const)) fun u hu => by
      rw [Complex.norm_real]; exact hdiff u hu
  have e : ((∫ u in Ioi (0 : ℝ), tent h u : ℝ) : ℂ) *
      (ZT σ (filt σ F v) ξ T ω 1 - (Zinf σ D (filt σ F v) ξ ω 1 : ℂ)) =
      (∫ u in Ioi (0 : ℝ), (tent h u : ℂ) * (ZT σ (filt σ F v) ξ T ω 1 - ZT σ (filt σ F v) ξ T ω u)) +
      (∫ u in Ioi (0 : ℝ), (tent h u : ℂ) *
        ((Zinf σ D (filt σ F v) ξ ω u - Zinf σ D (filt σ F v) ξ ω 1 : ℝ) : ℂ)) +
      ∫ u in Ioi (0 : ℝ), (tent h u : ℂ) *
        (ZT σ (filt σ F v) ξ T ω u - (Zinf σ D (filt σ F v) ξ ω u : ℂ)) := by
    have e1 : (∫ u in Ioi (0 : ℝ), (tent h u : ℂ) * (ZT σ (filt σ F v) ξ T ω 1 - ZT σ (filt σ F v) ξ T ω u)) +
      (∫ u in Ioi (0 : ℝ), (tent h u : ℂ) *
        ((Zinf σ D (filt σ F v) ξ ω u - Zinf σ D (filt σ F v) ξ ω 1 : ℝ) : ℂ)) =
      ∫ u in Ioi (0 : ℝ), ((tent h u : ℂ) * (ZT σ (filt σ F v) ξ T ω 1 - ZT σ (filt σ F v) ξ T ω u) +
        (tent h u : ℂ) * ((Zinf σ D (filt σ F v) ξ ω u - Zinf σ D (filt σ F v) ξ ω 1 : ℝ) : ℂ)) :=
      (integral_add i1 i3).symm
    rw [e1, ← integral_complex_ofReal, ← integral_mul_const]
    refine Eq.trans ?_ (integral_add (i1.add i3) i2)
    refine integral_congr_ae (Eventually.of_forall fun u => ?_)
    simp only; push_cast; ring
  have hm0 : 0 ≤ ∫ u in Ioi (0 : ℝ), tent h u := (tent_int_pos hh).le
  have e2 : ENNReal.ofReal (∫ u in Ioi (0 : ℝ), tent h u) *
        ‖ZT σ (filt σ F v) ξ T ω 1 - (Zinf σ D (filt σ F v) ξ ω 1 : ℂ)‖ₑ =
      ‖((∫ u in Ioi (0 : ℝ), tent h u : ℝ) : ℂ) *
        (ZT σ (filt σ F v) ξ T ω 1 - (Zinf σ D (filt σ F v) ξ ω 1 : ℂ))‖ₑ := by
    rw [enorm_mul, ← ofReal_norm ((∫ u in Ioi (0 : ℝ), tent h u : ℝ) : ℂ), Complex.norm_real, Real.norm_of_nonneg hm0]
  have hte : ∀ u, ‖(tent h u : ℂ)‖ₑ = ENNReal.ofReal (tent h u) := fun u => by
    rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg (tent_nonneg h u)]
  rw [e2, e]
  refine (enorm_add_le _ _).trans (add_le_add ((enorm_add_le _ _).trans (add_le_add ?_ ?_)) le_rfl)
  · refine (enorm_integral_le_lintegral_enorm _).trans (le_of_eq (lintegral_congr fun u => ?_))
    rw [enorm_mul, hte, enorm_sub_rev, add_sub_cancel]
  · refine (enorm_integral_le_lintegral_enorm _).trans ?_
    have e4 : ENNReal.ofReal (∫ u in Ioi (0 : ℝ), tent h u) = ∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal (tent h u) :=
      ofReal_integral_eq_lintegral_ofReal htr.integrableOn (Eventually.of_forall (tent_nonneg h))
    rw [e4, ← lintegral_mul_const _ (cont_tent h).measurable.ennreal_ofReal]
    refine lintegral_mono fun u => ?_
    rw [enorm_mul, hte]
    by_cases hu : u ∈ Icc 1 (1 + h)
    · refine mul_le_mul_of_nonneg_left ?_ zero_le
      rw [← ofReal_norm, Complex.norm_real]; exact ENNReal.ofReal_le_ofReal (hdiff u hu)
    · rw [tent_zero hh hu]; simp

/-- **Convergence at a deterministic time**, for filtered finitely supported vectors and plane waves. -/
theorem time_limit {a b : ℝ} (hW : WeakAbel σ a b D) (hs : tsupport F ⊆ Ioo a b) (hv : v ∈ FinSupp) :
    Tendsto (fun T : ℝ => ∫⁻ ω, ‖ZT σ (filt σ F v) ξ T ω 1 - (Zinf σ D (filt σ F v) ξ ω 1 : ℂ)‖ₑ ∂bernoulliMeasure3D)
      atTop (𝓝 0) := by
  rw [ENNReal.tendsto_nhds_zero]
  intro ε₀ hε₀
  -- it suffices to reach `4e` for every real `e > 0`
  obtain ⟨e, he0, he⟩ : ∃ e : ℝ, 0 < e ∧ ENNReal.ofReal (4 * e) ≤ ε₀ := by
    rcases eq_or_ne ε₀ ⊤ with rfl | hε'
    · exact ⟨1, one_pos, le_top⟩
    · have h1 := ENNReal.toReal_pos hε₀.ne' hε'
      refine ⟨ε₀.toReal / 4, by positivity, ?_⟩
      rw [show 4 * (ε₀.toReal / 4) = ε₀.toReal by ring, ENNReal.ofReal_toReal hε']
  obtain ⟨K, hK, hstep⟩ := step_mean (σ := σ) hF v ξ hv
  set δ : ℝ := e / (K + 1) with hδd
  have hδ : 0 < δ := by positivity
  obtain ⟨h₀, hh₀, hrho⟩ := rho_small (σ := σ) hD0 hD hF ξ hW hs (ε := ENNReal.ofReal (δ * δ)) (by simpa using by positivity)
  have hl := (tendsto_loss (σ := σ) hD0 hD hF v ξ).eventually (gt_mem_nhds (ENNReal.ofReal_pos.2 he0))
  have hle : ∀ᶠ h : ℝ in 𝓝[>] 0, h ≤ h₀ :=
    mem_nhdsWithin_of_mem_nhds ((gt_mem_nhds hh₀).mono fun _ h => h.le)
  obtain ⟨h, ⟨hh1, hh2⟩, hh⟩ := ((hl.and hle).and self_mem_nhdsWithin).exists
  replace hh : 0 < h := hh
  set m : ℝ := ∫ u in Ioi (0 : ℝ), tent h u with hm
  have hm0 : 0 < m := tent_int_pos hh
  have hw := weights_conv (σ := σ) hD0 hD hF v ξ hW hs hv (cont_tent h) (tent_cpt hh)
  have hw2 := hw.eventually (gt_mem_nhds (ENNReal.ofReal_pos.2 (mul_pos hm0 he0)))
  filter_upwards [hrho, hw2] with T hT1 hT2
  refine le_trans ?_ he
  have hφ := continuous_filt (σ := σ) hF.cont v
  have htr : Integrable (tent h) := (cont_tent h).integrable_of_hasCompactSupport (tent_cpt hh)
  have e4 : ENNReal.ofReal m = ∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal (tent h u) :=
    ofReal_integral_eq_lintegral_ofReal htr.integrableOn (Eventually.of_forall (tent_nonneg h))
  have hZc : Continuous fun q : Config3D × ℝ => ZT σ (filt σ F v) ξ T q.1 (1 + (q.2 - 1)) - ZT σ (filt σ F v) ξ T q.1 1 := by
    have h1 : Continuous fun q : Config3D × ℝ => (q.1, 1 + (q.2 - 1)) := by fun_prop
    have h2 : Continuous fun q : Config3D × ℝ => (q.1, (1 : ℝ)) := by fun_prop
    have h3 := Continuous.comp (cont_ZT (σ := σ) hφ ξ T) h1
    have h4 := Continuous.comp (cont_ZT (σ := σ) hφ ξ T) h2
    simp only [Function.comp_def, Function.uncurry] at h3 h4
    exact h3.sub h4
  have hZm : Measurable fun q : Config3D × ℝ => ENNReal.ofReal (tent h q.2) *
      ‖ZT σ (filt σ F v) ξ T q.1 (1 + (q.2 - 1)) - ZT σ (filt σ F v) ξ T q.1 1‖ₑ :=
    Measurable.mul (((cont_tent h).measurable.comp measurable_snd).ennreal_ofReal) hZc.enorm.measurable
  have hA : Measurable fun ω => ∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal (tent h u) *
      ‖ZT σ (filt σ F v) ξ T ω (1 + (u - 1)) - ZT σ (filt σ F v) ξ T ω 1‖ₑ :=
    hZm.lintegral_prod_right' (ν := volume.restrict (Ioi (0 : ℝ)))
  have h1 := lintegral_mono (μ := bernoulliMeasure3D) (point_avg (σ := σ) hD0 hD hF v ξ hh T)
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_add_left ?_, lintegral_add_left hA,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_lintegral_swap hZm.aemeasurable] at h1
  swap
  · exact hA.add ((meas_loss hD hF v ξ h).const_mul _)
  -- the increments
  have h2 : ∫⁻ u in Ioi (0 : ℝ), (∫⁻ ω, ENNReal.ofReal (tent h u) *
      ‖ZT σ (filt σ F v) ξ T ω (1 + (u - 1)) - ZT σ (filt σ F v) ξ T ω 1‖ₑ ∂bernoulliMeasure3D) ≤
      ENNReal.ofReal m * ENNReal.ofReal (2 * e) := by
    rw [e4, ← lintegral_mul_const _ (cont_tent h).measurable.ennreal_ofReal]
    refine lintegral_mono fun u => ?_
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    by_cases hu : u ∈ Icc 1 (1 + h)
    · refine mul_le_mul_of_nonneg_left ((hstep T 1 (u - 1) δ hδ).trans ?_) zero_le
      have h3 := hT1 (u - 1) ⟨by linarith [hu.1], by linarith [hu.2]⟩
      calc _ ≤ ENNReal.ofReal K * (ENNReal.ofReal δ + ENNReal.ofReal δ⁻¹ * ENNReal.ofReal (δ * δ)) := by gcongr
        _ = ENNReal.ofReal (K * (δ + δ⁻¹ * (δ * δ))) := by
            rw [ENNReal.ofReal_mul hK, ENNReal.ofReal_add hδ.le (by positivity),
              ENNReal.ofReal_mul (inv_nonneg.2 hδ.le)]
        _ ≤ _ := by
            refine ENNReal.ofReal_le_ofReal ?_
            rw [← mul_assoc δ⁻¹, inv_mul_cancel₀ hδ.ne', one_mul]
            have : K * δ ≤ e := by
              rw [hδd, mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith
            linarith
    · rw [tent_zero hh hu]; simp
  have h5 : ENNReal.ofReal m * ∫⁻ ω, ‖ZT σ (filt σ F v) ξ T ω 1 - (Zinf σ D (filt σ F v) ξ ω 1 : ℂ)‖ₑ ∂bernoulliMeasure3D ≤
      ENNReal.ofReal m * ENNReal.ofReal (4 * e) := by
    refine h1.trans ((add_le_add (add_le_add h2 (mul_le_mul_of_nonneg_left hh1.le zero_le)) hT2.le).trans (le_of_eq ?_))
    rw [← ENNReal.ofReal_mul hm0.le, ← ENNReal.ofReal_mul hm0.le, ← ENNReal.ofReal_mul hm0.le,
      ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1; ring
  exact (ENNReal.mul_le_mul_iff_right (by simpa using hm0) ENNReal.ofReal_ne_top).1 h5

end

end

end Anderson3D.Diffu
