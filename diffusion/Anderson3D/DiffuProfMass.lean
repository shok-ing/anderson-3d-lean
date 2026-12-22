import Anderson3D.DiffuTime
import Anderson3D.BdryMeas

/-!
# Diffusion, analytic part: the averaged Poisson masses

`mb σ φ η E = 𝔼 η ‖R(E + iη)φ‖²`, the Poisson integral of the averaged spectral measure `nuB σ φ`.

* `ui`: if the spectral measures are absolutely continuous on the window, bounded functions on a compact part of the
  window with small Lebesgue integral have small integral against `mb σ φ η` and against `nuB σ φ`, uniformly in
  small `η`.
* `mass_limit`: `𝔼 |∫ h(E) η ‖R(E + iη)φ‖² dE - π ∫ h dμ_φ| → 0` for bounded measurable `h` on a compact part of the window.
-/

namespace Anderson3D.Diffu

open MeasureTheory Set Filter Topology Anderson3D Anderson3D.Operator Anderson3D.VectorSpectral ProbabilityTheory
open scoped InnerProductSpace ENNReal ComplexConjugate NNReal

noncomputable section

variable {σ : ℝ}

/-- Poisson kernel of mass `π`. -/
def pk (η x : ℝ) : ℝ≥0∞ := ENNReal.ofReal (η / (x ^ 2 + η ^ 2))

lemma meas_pk {η : ℝ} (hη : 0 < η) : Measurable fun p : ℝ × ℝ => pk η (p.1 - p.2) := by
  unfold pk
  exact (Continuous.div (by fun_prop) (by fun_prop) fun p => by positivity).measurable.ennreal_ofReal

lemma lint_pk {η : ℝ} (hη : 0 < η) (l : ℝ) : ∫⁻ E, pk η (l - E) = ENNReal.ofReal Real.pi := by
  have h0 := Bdry.poisson_subst (fun _ => 1) l hη
  simp only [one_mul] at h0
  rw [integral_univ_inv_one_add_sq] at h0
  have hi : Integrable fun E : ℝ => η / ((l - E) ^ 2 + η ^ 2) := by
    by_contra hc
    rw [integral_undef hc] at h0
    exact Real.pi_pos.ne h0
  unfold pk
  rw [← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun E => by positivity), h0]

lemma lint_pk' {η : ℝ} (hη : 0 < η) (E : ℝ) : ∫⁻ l, pk η (l - E) = ENNReal.ofReal Real.pi := by
  rw [← lint_pk hη E]
  refine lintegral_congr fun l => ?_
  unfold pk; congr 2; ring

/-- The normalized mass of a column is a Poisson integral. -/
lemma mass_lint (ω : Config3D) (φ : Hilb3D) (E : ℝ) {η : ℝ} (hη : 0 < η) :
    ENNReal.ofReal (η * ‖resolvent3D σ ω (E + η * Complex.I) φ‖ ^ 2) = ∫⁻ l, pk η (l - E) ∂(vectorMeasure σ ω φ) := by
  have hc : Continuous fun t : ℝ => ((t : ℂ) - (E + η * Complex.I))⁻¹ := Bdry.cont_inv (by simpa using hη)
  have h := congrArg (fun μ : Measure ℝ => μ univ) (vectorMeasure_filter (σ := σ) ω φ hc)
  rw [vectorMeasure_univ, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at h
  have e : cfcC (fun t : ℝ => ((t : ℂ) - (E + η * Complex.I))⁻¹) (ham3D σ ω) = resolvent3D σ ω (E + η * Complex.I) := rfl
  rw [e] at h
  rw [ENNReal.ofReal_mul hη.le, h, ← lintegral_const_mul _ (by fun_prop)]
  refine lintegral_congr fun l => ?_
  rw [← ENNReal.ofReal_mul hη.le, pk]
  congr 1
  rw [norm_inv, inv_pow, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp
  ring

/-- Averaged spectral measure of `φ`. -/
def nuB (σ : ℝ) (φ : Hilb3D) : Measure ℝ := bernoulliMeasure3D.bind fun ω => vectorMeasure σ ω φ

lemma meas_vm (φ : Hilb3D) : Measurable fun ω => vectorMeasure σ ω φ := by
  have h := Measurable.comp (measurable_vectorMeasure σ) (measurable_id.prodMk (measurable_const (a := φ)))
  simp only [Function.comp_def] at h
  exact h

lemma nuB_lint (φ : Hilb3D) {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ l, g l ∂(nuB σ φ) = ∫⁻ ω, ∫⁻ l, g l ∂(vectorMeasure σ ω φ) ∂bernoulliMeasure3D :=
  Measure.lintegral_bind (meas_vm φ).aemeasurable hg.aemeasurable

lemma nuB_univ (φ : Hilb3D) : nuB σ φ univ = ENNReal.ofReal (‖φ‖ ^ 2) := by
  rw [nuB, Measure.bind_apply MeasurableSet.univ (meas_vm φ).aemeasurable]
  simp only [vectorMeasure_univ]
  rw [lintegral_const, measure_univ, mul_one]

instance (φ : Hilb3D) : IsFiniteMeasure (nuB σ φ) := ⟨by rw [nuB_univ]; exact ENNReal.ofReal_lt_top⟩

/-- Averaged mass. -/
def mb (σ : ℝ) (φ : Hilb3D) (η E : ℝ) : ℝ≥0∞ :=
  ∫⁻ ω, ENNReal.ofReal (η * ‖resolvent3D σ ω (E + η * Complex.I) φ‖ ^ 2) ∂bernoulliMeasure3D

lemma mb_eq (φ : Hilb3D) {η : ℝ} (hη : 0 < η) (E : ℝ) : mb σ φ η E = ∫⁻ l, pk η (l - E) ∂(nuB σ φ) := by
  have h : Measurable fun l => pk η (l - E) := by
    have h := Measurable.comp (meas_pk hη) (measurable_id.prodMk (measurable_const (a := E)))
    simp only [Function.comp_def] at h
    exact h
  rw [nuB_lint φ h, mb]
  exact lintegral_congr fun ω => mass_lint ω φ E hη

lemma meas_mb (φ : Hilb3D) {η : ℝ} (hη : 0 < η) : Measurable (mb σ φ η) := by
  rw [funext (mb_eq φ hη)]
  exact Measurable.lintegral_prod_left (meas_pk hη)

/-- Integral of the averaged mass, exchanged. -/
lemma lint_mb (φ : Hilb3D) {η : ℝ} (hη : 0 < η) {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ E, g E * mb σ φ η E = ∫⁻ l, (∫⁻ E, g E * pk η (l - E)) ∂(nuB σ φ) := by
  simp only [mb_eq φ hη]
  have h : ∀ E, g E * ∫⁻ l, pk η (l - E) ∂(nuB σ φ) = ∫⁻ l, g E * pk η (l - E) ∂(nuB σ φ) := fun E => by
    rw [lintegral_const_mul]
    have h := Measurable.comp (meas_pk hη) (measurable_id.prodMk (measurable_const (a := E)))
    simp only [Function.comp_def] at h
    exact h
  simp only [h]
  refine lintegral_lintegral_swap (Measurable.aemeasurable ?_)
  refine (hg.comp measurable_fst).mul ?_
  have h := Measurable.comp (meas_pk hη) measurable_swap
  simp only [Function.comp_def] at h
  exact h

lemma lint_mb_univ (φ : Hilb3D) {η : ℝ} (hη : 0 < η) : ∫⁻ E, mb σ φ η E = ENNReal.ofReal Real.pi * ENNReal.ofReal (‖φ‖ ^ 2) := by
  have h := lint_mb (σ := σ) φ hη (g := fun _ => 1) measurable_const
  simp only [one_mul, lint_pk hη] at h
  rw [h, lintegral_const, nuB_univ]

/-- Absolute continuity on the window, for almost every sample. -/
def ACw (σ u v : ℝ) : Prop :=
  ∀ᵐ ω ∂bernoulliMeasure3D, ∀ w : Hilb3D, (vectorMeasure σ ω w).restrict (Ioo u v) ≪ volume

variable {u v : ℝ}

lemma nuB_ac (h : ACw σ u v) (φ : Hilb3D) : (nuB σ φ).restrict (Ioo u v) ≪ volume := by
  refine Measure.AbsolutelyContinuous.mk fun s hs h0 => ?_
  rw [Measure.restrict_apply hs, nuB, Measure.bind_apply (hs.inter measurableSet_Ioo) (meas_vm φ).aemeasurable]
  refine (lintegral_eq_zero_iff ((Measure.measurable_coe (hs.inter measurableSet_Ioo)).comp (meas_vm φ))).2 ?_
  filter_upwards [h] with ω hω
  have := hω φ h0
  rwa [Measure.restrict_apply hs] at this

/-- A finite measure with a density: up to `ε` it is at most `N` times Lebesgue measure, on bounded functions. -/
lemma ac_split {μ : Measure ℝ} [IsFiniteMeasure μ] (h : μ ≪ volume) (C : ℝ≥0) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ G : ℝ → ℝ≥0∞, Measurable G → (∀ x, G x ≤ C) → ∫⁻ x, G x ∂μ ≤ N * (∫⁻ x, G x) + ε := by
  set ρ := μ.rnDeriv volume
  have hρ : Measurable ρ := Measure.measurable_rnDeriv _ _
  have hμ : volume.withDensity ρ = μ := Measure.withDensity_rnDeriv_eq _ _ h
  have hm : ∀ n : ℕ, MeasurableSet {x | (n : ℝ≥0∞) < ρ x} := fun n => measurableSet_lt measurable_const hρ
  have h1 : Tendsto (fun n : ℕ => μ {x | (n : ℝ≥0∞) < ρ x}) atTop (𝓝 0) := by
    have h2 := tendsto_measure_iInter_atTop (μ := μ) (fun n => (hm n).nullMeasurableSet)
      (fun a b hab x (hx : (b : ℝ≥0∞) < ρ x) => show (a : ℝ≥0∞) < ρ x from lt_of_le_of_lt (Nat.cast_le.2 hab) hx) ⟨0, measure_ne_top _ _⟩
    have h3 : μ (⋂ n : ℕ, {x | (n : ℝ≥0∞) < ρ x}) = 0 := h (by
      refine measure_mono_null (fun x hx => ?_) (ae_iff.1 (Measure.rnDeriv_lt_top μ volume))
      rw [mem_iInter] at hx
      refine not_lt.2 (le_of_eq ?_)
      exact (ENNReal.eq_top_of_forall_nnreal_le fun r => by
        obtain ⟨n, hn⟩ := exists_nat_ge r
        exact le_trans (by exact_mod_cast hn) (hx n).le).symm)
    rwa [h3] at h2
  have h4 : Tendsto (fun n : ℕ => (C : ℝ≥0∞) * μ {x | (n : ℝ≥0∞) < ρ x}) atTop (𝓝 0) := by
    have := ENNReal.Tendsto.const_mul (a := (C : ℝ≥0∞)) h1 (Or.inr ENNReal.coe_ne_top)
    rwa [mul_zero] at this
  obtain ⟨N, hN⟩ := (h4.eventually (ge_mem_nhds hε)).exists
  refine ⟨N, fun G hG hC => ?_⟩
  rw [← lintegral_add_compl G (hm N), add_comm (∫⁻ x in _, G x ∂μ)]
  refine add_le_add ?_ ?_
  · rw [← hμ, setLIntegral_withDensity_eq_setLIntegral_mul _ hρ hG (hm N).compl, ← lintegral_const_mul _ hG]
    refine (setLIntegral_mono (hG.const_mul _) fun x hx => ?_).trans (setLIntegral_le_lintegral _ _)
    exact mul_le_mul_left (not_lt.1 (show ¬ (N : ℝ≥0∞) < ρ x from hx)) _
  · refine (setLIntegral_mono measurable_const fun x _ => hC x).trans ?_
    rwa [setLIntegral_const]

/-- **Uniform integrability of the averaged masses.** -/
theorem ui (h : ACw σ u v) (φ : Hilb3D) {K : Set ℝ} (hK : IsCompact K) (hKW : K ⊆ Ioo u v) (C : ℝ≥0) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ δ : ℝ≥0∞, 0 < δ ∧ (∀ g : ℝ → ℝ≥0∞, Measurable g → (∀ x, g x ≤ C) → (∀ x, x ∉ K → g x = 0) → ∫⁻ x, g x ≤ δ →
      (∀ η : ℝ, 0 < η → η ≤ 1 → ∫⁻ E, g E * mb σ φ η E ≤ ε) ∧ ∫⁻ l, g l ∂(nuB σ φ) ≤ ε) := by
  obtain ⟨d, hd, hdK⟩ := hK.exists_thickening_subset_open isOpen_Ioo hKW
  have hac := nuB_ac h φ
  have h3 : (0 : ℝ≥0∞) < ε / 2 := ENNReal.div_pos hε.ne' ENNReal.ofNat_ne_top
  obtain ⟨N, hN⟩ := ac_split hac (C * ENNReal.toNNReal (ENNReal.ofReal Real.pi) + C) h3
  set A : ℝ≥0∞ := N * ENNReal.ofReal Real.pi + N + ENNReal.ofReal (1 / d ^ 2) * ENNReal.ofReal (‖φ‖ ^ 2) + 1 with hA
  have hAt : A ≠ ⊤ := by
    rw [hA]
    exact ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) ENNReal.ofReal_ne_top,
      ENNReal.natCast_ne_top _⟩, ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top⟩, ENNReal.one_ne_top⟩
  have hA0 : A ≠ 0 := by rw [hA]; exact (lt_of_lt_of_le one_pos le_add_self).ne'
  refine ⟨ε / 2 / A, ENNReal.div_pos h3.ne' hAt, fun g hg hC hK0 hint => ?_⟩
  have hAi : A * ∫⁻ x, g x ≤ ε / 2 := (mul_le_mul_right hint _).trans ENNReal.mul_div_le
  have hCC : ((C * ENNReal.toNNReal (ENNReal.ofReal Real.pi) + C : ℝ≥0) : ℝ≥0∞) = C * ENNReal.ofReal Real.pi + C := by
    push_cast; rw [ENNReal.coe_toNNReal ENNReal.ofReal_ne_top]
  constructor
  · intro η hη hη1
    rw [lint_mb φ hη hg, ← lintegral_add_compl _ (measurableSet_Ioo (a := u) (b := v))]
    have hj : Measurable fun p : ℝ × ℝ => g p.2 * pk η (p.1 - p.2) := (hg.comp measurable_snd).mul (meas_pk hη)
    have hG : Measurable fun l => ∫⁻ E, g E * pk η (l - E) := Measurable.lintegral_prod_right hj
    have h5 := hN (fun l => ∫⁻ E, g E * pk η (l - E)) hG fun l => by
      rw [hCC]
      refine le_trans ?_ le_self_add
      rw [← lint_pk hη l, ← lintegral_const_mul]
      · exact lintegral_mono fun E => mul_le_mul_left (hC E) _
      · have h := Measurable.comp (meas_pk hη) ((measurable_const (a := l)).prodMk measurable_id)
        simp only [Function.comp_def] at h
        exact h
    have h6 : ∫⁻ l, ∫⁻ E, g E * pk η (l - E) = ENNReal.ofReal Real.pi * ∫⁻ E, g E := by
      rw [lintegral_lintegral_swap hj.aemeasurable, ← lintegral_const_mul _ hg]
      refine lintegral_congr fun E => ?_
      rw [lintegral_const_mul, lint_pk' hη, mul_comm]
      have h := Measurable.comp (meas_pk hη) (measurable_id.prodMk (measurable_const (a := E)))
      simp only [Function.comp_def] at h
      exact h
    have h7 : ∫⁻ l in (Ioo u v)ᶜ, (∫⁻ E, g E * pk η (l - E)) ∂(nuB σ φ) ≤
        ENNReal.ofReal (1 / d ^ 2) * ENNReal.ofReal (‖φ‖ ^ 2) * ∫⁻ E, g E := by
      have h8 : ∀ l ∈ (Ioo u v)ᶜ, ∫⁻ E, g E * pk η (l - E) ≤ ENNReal.ofReal (1 / d ^ 2) * ∫⁻ E, g E := fun l hl => by
        rw [← lintegral_const_mul _ hg]
        refine lintegral_mono fun E => ?_
        by_cases hE : E ∈ K
        · rw [mul_comm]
          refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
          have h9 : d ≤ |l - E| := by
            by_contra hc
            exact hl (hdK (Metric.mem_thickening_iff.2 ⟨E, hE, by rw [Real.dist_eq]; exact not_le.1 hc⟩))
          have h10 : d ^ 2 ≤ (l - E) ^ 2 := by rw [← sq_abs (l - E)]; exact pow_le_pow_left₀ hd.le h9 2
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith [sq_nonneg η, sq_nonneg d]
        · rw [hK0 E hE, zero_mul, mul_zero]
      refine (setLIntegral_mono measurable_const h8).trans ?_
      rw [setLIntegral_const]
      refine (mul_le_mul_right (measure_mono (subset_univ _)) _).trans (le_of_eq ?_)
      rw [nuB_univ]; ring
    rw [h6] at h5
    calc _ ≤ (N * (ENNReal.ofReal Real.pi * ∫⁻ E, g E) + ε / 2) + ENNReal.ofReal (1 / d ^ 2) * ENNReal.ofReal (‖φ‖ ^ 2) * ∫⁻ E, g E :=
          add_le_add h5 h7
      _ ≤ A * (∫⁻ E, g E) + ε / 2 := by
          rw [hA]
          simp only [add_mul]
          rw [add_right_comm, ← mul_assoc]
          refine add_le_add ?_ le_rfl
          refine le_trans ?_ le_self_add
          exact add_le_add le_self_add le_rfl
      _ ≤ ε := (add_le_add hAi le_rfl).trans (ENNReal.add_halves ε).le
  · have h5 := hN g hg fun x => by rw [hCC]; exact (hC x).trans le_add_self
    have h6 : ∫⁻ l, g l ∂(nuB σ φ) = ∫⁻ l in Ioo u v, g l ∂(nuB σ φ) := by
      rw [← lintegral_add_compl _ (measurableSet_Ioo (a := u) (b := v)), setLIntegral_congr_fun (g := fun _ => 0) measurableSet_Ioo.compl
        fun x hx => hK0 x fun hc => hx (hKW hc), lintegral_zero, add_zero]
    rw [h6]
    have h7 : (N : ℝ≥0∞) * ∫⁻ x, g x ≤ ε / 2 := by
      refine le_trans (mul_le_mul_left ?_ _) hAi
      rw [hA]
      exact le_trans (le_trans le_add_self le_self_add) le_self_add
    exact h5.trans ((add_le_add h7 le_rfl).trans (ENNReal.add_halves ε).le)

end

end Anderson3D.Diffu
