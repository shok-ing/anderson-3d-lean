import Anderson3D.MsdFinalDef
import Anderson3D.MsdFinalLp
import Anderson3D.DiffuIsoSym

/-!
# Final theorem on linear growth, 2: packets

`pkt σ F w ω = ∑ j, F j (H_ω) (w j)` with smooth complex filters `F j` of compact support in the window (`SmoothFilter`) and
finitely supported vectors `w j`. It is not normalized.

* `pkt_mom4`: `Moment4` gives the fourth moment for every such packet: real and imaginary part, translation, finite sums.
* `growth_lq`: for a continuous bounded family of vectors in the range of `1_(u,v)(H)` with a fourth moment, tests with
  `|G y| ≤ K (1 + |y|)^a` converge in `L^q` for `1 ≤ q`, `a q < 4`.
-/

namespace Anderson3D.Diffu

open MeasureTheory Set Filter Topology Anderson3D Anderson3D.Operator Anderson3D.VectorSpectral ProbabilityTheory
open scoped InnerProductSpace ENNReal NNReal

noncomputable section

attribute [local irreducible] vectorMeasure evol

variable {σ : ℝ}

/-! ### Fourth moments of families of vectors -/

/-- Fourth moment of the position at time `T`. -/
def mom4 (σ T : ℝ) (ω : Config3D) (ψ : Hilb3D) : ℝ≥0∞ := ∑' x, ENNReal.ofReal (‖evol σ ω T ψ x‖ ^ 2 * siteSq x ^ 2)

/-- Uniform fourth moment of `exp(-iTH) φ` in mean. -/
def Mom4 (σ : ℝ) (φ : Config3D → Hilb3D) : Prop :=
  ∃ C : ℝ, ∀ᶠ T : ℝ in atTop, ∫⁻ ω, mom4 σ T ω (φ ω) ∂bernoulliMeasure3D ≤ ENNReal.ofReal (C * T ^ 2)

lemma siteSq_nonneg (x : Site3D) : 0 ≤ siteSq x := Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma siteSq_add_sq (x y : Site3D) : siteSq (x + y) ^ 2 ≤ 8 * siteSq x ^ 2 + 8 * siteSq y ^ 2 := by
  have h1 : siteSq (x + y) ≤ 2 * siteSq x + 2 * siteSq y := by
    simp only [siteSq, Finset.mul_sum]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Pi.add_apply]; push_cast
    nlinarith [sq_nonneg ((x i : ℝ) - y i)]
  have h2 := pow_le_pow_left₀ (siteSq_nonneg _) h1 2
  nlinarith [sq_nonneg (siteSq x - siteSq y)]

lemma meas_mom4 {φ : Config3D → Hilb3D} (hφ : Continuous φ) (T : ℝ) : Measurable fun ω => mom4 σ T ω (φ ω) := by
  refine Measurable.tsum fun x => Measurable.ennreal_ofReal (Measurable.mul_const ?_ _)
  have h1 : Continuous fun ω : Config3D => (T, ω, φ ω) := by fun_prop
  have h2 := Continuous.comp (continuous_evol_apply σ) h1
  simp only [Function.comp_def] at h2
  exact ((measurable_coord x).comp h2.measurable).norm.pow_const 2

lemma mom4_add (T : ℝ) (ω : Config3D) (ψ φ : Hilb3D) : mom4 σ T ω (ψ + φ) ≤ 2 * mom4 σ T ω ψ + 2 * mom4 σ T ω φ := by
  rw [mom4, mom4, mom4, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_add]
  refine ENNReal.tsum_le_tsum fun x => ?_
  refine le_trans (ENNReal.ofReal_le_ofReal (q := 2 * (‖evol σ ω T ψ x‖ ^ 2 * siteSq x ^ 2) + 2 * (‖evol σ ω T φ x‖ ^ 2 * siteSq x ^ 2)) ?_)
    (le_of_eq (by rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (p := 2) (by norm_num),
      ENNReal.ofReal_mul (p := 2) (by norm_num), ENNReal.ofReal_ofNat]))
  have e : evol σ ω T (ψ + φ) x = evol σ ω T ψ x + evol σ ω T φ x := by rw [map_add]; rfl
  rw [e]
  have h1 := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (evol σ ω T ψ x) (evol σ ω T φ x)) 2
  have h2 : ‖evol σ ω T ψ x + evol σ ω T φ x‖ ^ 2 ≤ 2 * ‖evol σ ω T ψ x‖ ^ 2 + 2 * ‖evol σ ω T φ x‖ ^ 2 := by
    nlinarith [sq_nonneg (‖evol σ ω T ψ x‖ - ‖evol σ ω T φ x‖)]
  have := mul_le_mul_of_nonneg_right h2 (sq_nonneg (siteSq x))
  linarith

lemma mom4_smul (T : ℝ) (ω : Config3D) (c : ℂ) (ψ : Hilb3D) : mom4 σ T ω (c • ψ) = ENNReal.ofReal (‖c‖ ^ 2) * mom4 σ T ω ψ := by
  rw [mom4, mom4, ← ENNReal.tsum_mul_left]
  refine tsum_congr fun x => ?_
  have e : evol σ ω T (c • ψ) x = c * evol σ ω T ψ x := by rw [map_smul]; rfl
  rw [← ENNReal.ofReal_mul (by positivity), e, norm_mul, mul_pow, mul_assoc]

lemma Mom4.zero : Mom4 σ fun _ => 0 := ⟨0, Eventually.of_forall fun T => by
  have : ∀ ω, mom4 σ T ω 0 = 0 := fun ω => by
    have := mom4_smul (σ := σ) T ω 0 0
    rwa [zero_smul, norm_zero, zero_pow two_ne_zero, ENNReal.ofReal_zero, zero_mul] at this
  simp [this]⟩

lemma Mom4.add {φ χ : Config3D → Hilb3D} (hφ : Continuous φ) (h1 : Mom4 σ φ) (h2 : Mom4 σ χ) : Mom4 σ fun ω => φ ω + χ ω := by
  obtain ⟨C₁, h1⟩ := h1
  obtain ⟨C₂, h2⟩ := h2
  refine ⟨2 * |C₁| + 2 * |C₂|, ?_⟩
  filter_upwards [h1, h2] with T a1 a2
  calc _ ≤ ∫⁻ ω, (2 * mom4 σ T ω (φ ω) + 2 * mom4 σ T ω (χ ω)) ∂bernoulliMeasure3D := lintegral_mono fun ω => mom4_add T ω _ _
    _ = 2 * ∫⁻ ω, mom4 σ T ω (φ ω) ∂bernoulliMeasure3D + 2 * ∫⁻ ω, mom4 σ T ω (χ ω) ∂bernoulliMeasure3D := by
        rw [lintegral_add_left ((meas_mom4 hφ T).const_mul _), lintegral_const_mul' _ _ (by norm_num), lintegral_const_mul' _ _ (by norm_num)]
    _ ≤ ENNReal.ofReal 2 * ENNReal.ofReal (|C₁| * T ^ 2) + ENNReal.ofReal 2 * ENNReal.ofReal (|C₂| * T ^ 2) := by
        rw [ENNReal.ofReal_ofNat]
        exact add_le_add (mul_le_mul_right (a1.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_abs_self _) (sq_nonneg _)))) _)
          (mul_le_mul_right (a2.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_abs_self _) (sq_nonneg _)))) _)
    _ = _ := by
        rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1; ring

lemma Mom4.smul {φ : Config3D → Hilb3D} (h : Mom4 σ φ) (c : ℂ) : Mom4 σ fun ω => c • φ ω := by
  obtain ⟨C, h⟩ := h
  refine ⟨‖c‖ ^ 2 * C, h.mono fun T a => ?_⟩
  simp only [mom4_smul]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, mul_assoc, ENNReal.ofReal_mul (by positivity)]
  exact mul_le_mul_right a _

lemma Mom4.sum {n : Type*} (s : Finset n) {φ : n → Config3D → Hilb3D} (hφ : ∀ j, Continuous (φ j)) (h : ∀ j, Mom4 σ (φ j)) :
    Mom4 σ fun ω => ∑ j ∈ s, φ j ω := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Mom4.zero
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a).add (hφ a) ih

/-- Translation of the site. -/
lemma FourthMoment.shift {F : ℝ → ℝ} (hF : Filt F) (h : FourthMoment σ F (siteBasis 0)) (y : Site3D) : FourthMoment σ F (siteBasis y) := by
  obtain ⟨C, h⟩ := h
  obtain ⟨B, hB0, hB⟩ := exists_filt_bound (σ := σ) hF (siteBasis 0)
  refine ⟨8 * |C| + 8 * siteSq y ^ 2 * B ^ 2, ?_⟩
  filter_upwards [h, eventually_ge_atTop 1] with T a hT
  have key : ∀ ω, mom4 σ T (shiftC y ω) (filt σ F (siteBasis y) (shiftC y ω)) ≤
      8 * mom4 σ T ω (filt σ F (siteBasis 0) ω) + ENNReal.ofReal (8 * siteSq y ^ 2 * B ^ 2) := by
    intro ω
    have e1 : filt σ F (siteBasis y) (shiftC y ω) = relab (Equiv.addRight y) (filt σ F (siteBasis 0) ω) := by
      have e0 : siteBasis y = relab (Equiv.addRight y) (siteBasis 0) := by rw [relab_site]; exact congrArg siteBasis (zero_add y).symm
      unfold filt
      rw [e0, shiftC, relab_cfcC (hop_add y) ω hF.contC]
    obtain ⟨χ, hχ⟩ : ∃ χ, χ = evol σ ω T (filt σ F (siteBasis 0) ω) := ⟨_, rfl⟩
    have e2 : evol σ (shiftC y ω) T (filt σ F (siteBasis y) (shiftC y ω)) = relab (Equiv.addRight y) χ := by
      rw [e1, shiftC, ← relab_evol (hop_add y), hχ]
    have hn : ‖χ‖ ≤ B := by rw [hχ, norm_evol_apply]; exact hB ω
    rw [mom4, mom4, e2, ← hχ, ← (Equiv.addRight y).tsum_eq]
    calc _ ≤ ∑' x, (8 * ENNReal.ofReal (‖χ x‖ ^ 2 * siteSq x ^ 2) + ENNReal.ofReal (8 * siteSq y ^ 2) * ENNReal.ofReal (‖χ x‖ ^ 2)) := by
          refine ENNReal.tsum_le_tsum fun x => ?_
          rw [relab_apply, Equiv.symm_apply_apply, Equiv.coe_addRight, show (8 : ℝ≥0∞) = ENNReal.ofReal 8 by simp,
            ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          have := mul_le_mul_of_nonneg_left (siteSq_add_sq x y) (sq_nonneg ‖χ x‖)
          linarith
      _ ≤ _ := by
          rw [ENNReal.tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left,
            ← ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) (summable_norm_sq χ), ← norm_sq_eq_tsum]
          refine add_le_add le_rfl ?_
          rw [← ENNReal.ofReal_mul (by positivity)]
          exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hn 2) (by positivity))
  have hT2 : 1 ≤ T ^ 2 := one_le_pow₀ hT
  calc _ = ∫⁻ ω, mom4 σ T (shiftC y ω) (filt σ F (siteBasis y) (shiftC y ω)) ∂bernoulliMeasure3D :=
        (lintegral_relabC (Equiv.addRight y) fun ω => mom4 σ T ω (filt σ F (siteBasis y) ω)).symm
    _ ≤ _ := lintegral_mono key
    _ = 8 * ∫⁻ ω, mom4 σ T ω (filt σ F (siteBasis 0) ω) ∂bernoulliMeasure3D + ENNReal.ofReal (8 * siteSq y ^ 2 * B ^ 2) := by
        rw [lintegral_add_right _ measurable_const, lintegral_const_mul' _ _ (by norm_num), lintegral_const, measure_univ, mul_one]
    _ ≤ ENNReal.ofReal 8 * ENNReal.ofReal (|C| * T ^ 2) + ENNReal.ofReal (8 * siteSq y ^ 2 * B ^ 2 * T ^ 2) := by
        refine add_le_add ?_ (ENNReal.ofReal_le_ofReal (le_mul_of_one_le_right (by positivity) hT2))
        rw [ENNReal.ofReal_ofNat]
        exact mul_le_mul_right (a.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_abs_self _) (sq_nonneg _)))) _
    _ = _ := by
        rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1; ring

/-! ### Packets -/

/-- Smooth complex filter with compact support in the window. -/
structure SmoothFilter (u v : ℝ) (F : ℝ → ℂ) : Prop where
  smooth : ContDiff ℝ (⊤ : ℕ∞) F
  cpt : HasCompactSupport F
  supp : tsupport F ⊆ Ioo u v

/-- The packet `∑ j, F j (H) (w j)`. -/
def pkt (σ : ℝ) {n : ℕ} (F : Fin n → ℝ → ℂ) (w : Fin n → Hilb3D) (ω : Config3D) : Hilb3D := ∑ j, cfcC (F j) (ham3D σ ω) (w j)

lemma filt_of_smooth {F : ℝ → ℝ} (h : ContDiff ℝ (⊤ : ℕ∞) F) (hc : HasCompactSupport F) : Filt F :=
  ⟨h.lipschitzWith_of_hasCompactSupport hc (by simp), hc⟩

lemma filt_linear (F : ℝ → ℝ) (ω : Config3D) (a : ℂ) (v w : Hilb3D) :
    filt σ F (v + w) ω = filt σ F v ω + filt σ F w ω ∧ filt σ F (a • v) ω = a • filt σ F v ω :=
  ⟨map_add _ _ _, map_smul _ _ _⟩

lemma mom4_finSupp {F : ℝ → ℝ} (hF : Filt F) (h : FourthMoment σ F (siteBasis 0)) {v : Hilb3D} (hv : v ∈ FinSupp) : Mom4 σ (filt σ F v) := by
  induction hv using Submodule.span_induction with
  | mem x hx => obtain ⟨y, rfl⟩ := hx; exact h.shift hF y
  | zero =>
    have : filt σ F 0 = fun _ => 0 := funext fun ω => map_zero _
    rw [this]; exact Mom4.zero
  | add x y _ _ h1 h2 =>
    have : filt σ F (x + y) = fun ω => filt σ F x ω + filt σ F y ω := funext fun ω => (filt_linear F ω 0 x y).1
    rw [this]; exact h1.add (continuous_filt hF.cont x) h2
  | smul a x _ h1 =>
    have : filt σ F (a • x) = fun ω => a • filt σ F x ω := funext fun ω => (filt_linear F ω a x 0).2
    rw [this]; exact h1.smul a

variable {u v : ℝ} {F : ℝ → ℂ}

lemma SmoothFilter.re (h : SmoothFilter u v F) : ContDiff ℝ (⊤ : ℕ∞) (fun t => (F t).re) ∧ HasCompactSupport (fun t => (F t).re) ∧
    tsupport (fun t => (F t).re) ⊆ Ioo u v :=
  ⟨Complex.reCLM.contDiff.comp h.smooth, h.cpt.comp_left (g := Complex.re) rfl, (tsupport_comp_subset (g := Complex.re) rfl F).trans h.supp⟩

lemma SmoothFilter.im (h : SmoothFilter u v F) : ContDiff ℝ (⊤ : ℕ∞) (fun t => (F t).im) ∧ HasCompactSupport (fun t => (F t).im) ∧
    tsupport (fun t => (F t).im) ⊆ Ioo u v :=
  ⟨Complex.imCLM.contDiff.comp h.smooth, h.cpt.comp_left (g := Complex.im) rfl, (tsupport_comp_subset (g := Complex.im) rfl F).trans h.supp⟩

lemma cfcC_split (F : ℝ → ℂ) (w : Hilb3D) (ω : Config3D) :
    cfcC F (ham3D σ ω) w = filt σ (fun t => (F t).re) w ω + Complex.I • filt σ (fun t => (F t).im) w ω := by
  unfold filt
  rw [cfcC_ofReal, cfcC_ofReal]; rfl

variable {n : ℕ} {Fs : Fin n → ℝ → ℂ} {w : Fin n → Hilb3D}

lemma cont_pkt (hF : ∀ j, SmoothFilter u v (Fs j)) : Continuous (pkt σ Fs w) :=
  continuous_finsetSum _ fun j _ => continuous_cfcC_apply₀ σ (hF j).smooth.continuous (w j)

/-- **Fourth moment of a packet.** -/
theorem pkt_mom4 (h : Moment4 σ u v) (hF : ∀ j, SmoothFilter u v (Fs j)) (hw : ∀ j, w j ∈ FinSupp) : Mom4 σ (pkt σ Fs w) := by
  refine Mom4.sum _ (fun j => continuous_cfcC_apply₀ σ (hF j).smooth.continuous (w j)) fun j => ?_
  obtain ⟨a1, a2, a3⟩ := (hF j).re
  obtain ⟨b1, b2, b3⟩ := (hF j).im
  have e : (fun ω => cfcC (Fs j) (ham3D σ ω) (w j)) = fun ω => filt σ (fun t => (Fs j t).re) (w j) ω + Complex.I • filt σ (fun t => (Fs j t).im) (w j) ω :=
    funext fun ω => cfcC_split _ _ _
  rw [e]
  exact (mom4_finSupp (filt_of_smooth a1 a2) (h _ a1 a2 a3) (hw j)).add (continuous_filt a1.continuous _)
    ((mom4_finSupp (filt_of_smooth b1 b2) (h _ b1 b2 b3) (hw j)).smul _)

lemma pkt_bdd (hF : ∀ j, SmoothFilter u v (Fs j)) : ∃ C : ℝ, 0 ≤ C ∧ ∀ ω, ‖pkt σ Fs w ω‖ ≤ C := by
  have h1 : ∀ j, ∃ M : ℝ, 0 ≤ M ∧ ∀ t, ‖Fs j t‖ ≤ M := fun j => by
    obtain ⟨M, hM⟩ := (hF j).cpt.exists_bound_of_continuous (hF j).smooth.continuous
    exact ⟨M, (norm_nonneg _).trans (hM 0), hM⟩
  choose M hM0 hM using h1
  refine ⟨∑ j, M j * ‖w j‖, Finset.sum_nonneg fun j _ => mul_nonneg (hM0 j) (norm_nonneg _), fun ω => (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)⟩
  exact ContinuousLinearMap.le_of_opNorm_le _ (norm_cfcC_le (hF j).smooth.continuous.continuousOn (hM0 j) fun t _ => hM j t) _

lemma cfcC_range (hF : SmoothFilter u v F) (ω : Config3D) (w : Hilb3D) :
    cfcC F (ham3D σ ω) w ∈ range (spectralProj σ ω (measurableSet_Ioo (a := u) (b := v))) := by
  obtain ⟨ψ, hψ⟩ : ∃ ψ, ψ = cfcC F (ham3D σ ω) w := ⟨_, rfl⟩
  have h0 : vectorMeasure σ ω ψ (Ioo u v)ᶜ = 0 := by
    rw [hψ, vectorMeasure_filter ω w hF.smooth.continuous, withDensity_apply _ measurableSet_Ioo.compl]
    refine (setLIntegral_congr_fun measurableSet_Ioo.compl fun t ht => ?_).trans lintegral_zero
    have : F t = 0 := image_eq_zero_of_notMem_tsupport fun h => ht (hF.supp h)
    simp only [this, norm_zero, zero_pow two_ne_zero, ENNReal.ofReal_zero]
  have h2 := norm_sub_spectralProj σ ω (measurableSet_Ioo (a := u) (b := v)) ψ
  have h3 := norm_spectralProj_sq σ ω (measurableSet_Ioo (a := u) (b := v)).compl ψ
  rw [measureReal_def, h0, ENNReal.toReal_zero, sq_eq_zero_iff] at h3
  rw [h3, norm_eq_zero, sub_eq_zero] at h2
  exact ⟨ψ, h2.trans hψ⟩

lemma pkt_range (hF : ∀ j, SmoothFilter u v (Fs j)) (ω : Config3D) :
    pkt σ Fs w ω ∈ range (spectralProj σ ω (measurableSet_Ioo (a := u) (b := v))) := by
  choose p hp using fun j => cfcC_range (σ := σ) (hF j) ω (w j)
  exact ⟨∑ j, p j, by rw [map_sum, pkt]; exact Finset.sum_congr rfl fun j _ => hp j⟩

/-! ### Convergence -/

section

variable {φ : Config3D → Hilb3D} {D : ℝ → ℝ} {B : ℝ}

/-- Bounded continuous tests, in mean. -/
theorem bdd_mean (hD0 : ∀ E, 0 ≤ D E) (hD : Measurable D) (hW : WeakAbel σ u v D) (hφ : Continuous φ) (hB0 : 0 ≤ B) (hB : ∀ ω, ‖φ ω‖ ≤ B)
    (hr : ∀ ω, φ ω ∈ range (spectralProj σ ω (measurableSet_Ioo (a := u) (b := v)))) {Φ : R3 → ℝ} (hΦ : Continuous Φ) {K : ℝ} (hK : ∀ x, |Φ x| ≤ K) :
    Tendsto (fun T : ℝ => ∫⁻ ω, ‖∫ x, Φ x ∂(posK σ hφ T ω) - ∫ x, Φ x ∂(limK σ D φ hφ.measurable ω)‖ₑ ∂bernoulliMeasure3D) atTop (𝓝 0) := by
  have hK0 : 0 ≤ K := (abs_nonneg _).trans (hK 0)
  have e : ∀ T ω, ∫ x, Φ x ∂(posK σ hφ T ω) - ∫ x, Φ x ∂(limK σ D φ hφ.measurable ω) = posInt σ ω (φ ω) T Φ - limInt σ D ω (φ ω) Φ := fun T ω => by
    rw [integral_posK hφ T ω hΦ hK, integral_limK hD hφ.measurable hB ω hΦ hK]; rfl
  have hbd : ∀ T ω, |posInt σ ω (φ ω) T Φ - limInt σ D ω (φ ω) Φ| ≤ 2 * (K * B ^ 2) := by
    intro T ω
    have fin1 : IsFiniteMeasure (posK σ hφ T ω) := ⟨by rw [posK_univ]; exact ENNReal.ofReal_lt_top⟩
    have fin2 : IsFiniteMeasure (limK σ D φ hφ.measurable ω) := ⟨by rw [limK_univ hD hφ.measurable hB]; exact ENNReal.ofReal_lt_top⟩
    have hsq : ‖φ ω‖ ^ 2 ≤ B ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hB ω) 2
    have h1 := norm_integral_le_of_norm_le_const (μ := posK σ hφ T ω) (f := Φ) (Eventually.of_forall hK)
    have h2 := norm_integral_le_of_norm_le_const (μ := limK σ D φ hφ.measurable ω) (f := Φ) (Eventually.of_forall hK)
    rw [measureReal_def, posK_univ, ENNReal.toReal_ofReal (sq_nonneg _), Real.norm_eq_abs] at h1
    rw [measureReal_def, limK_univ hD hφ.measurable hB, ENNReal.toReal_ofReal (sq_nonneg _), Real.norm_eq_abs] at h2
    rw [← e]
    have h3 := mul_le_mul_of_nonneg_left hsq hK0
    have h4 := abs_sub (∫ x, Φ x ∂(posK σ hφ T ω)) (∫ x, Φ x ∂(limK σ D φ hφ.measurable ω))
    linarith
  simp only [e]
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  have hε2 : 0 < ε / 2 := ENNReal.half_pos hε.ne'
  obtain ⟨r, hr0, hrε⟩ : ∃ r : ℝ, 0 < r ∧ ENNReal.ofReal r ≤ ε / 2 := by
    rcases eq_or_ne (ε / 2) ∞ with h | h
    · exact ⟨1, one_pos, by rw [h]; exact le_top⟩
    · exact ⟨(ε / 2).toReal, ENNReal.toReal_pos hε2.ne' h, by rw [ENNReal.ofReal_toReal h]⟩
  have h1 := ENNReal.Tendsto.const_mul (packet_limit hD0 hD hW hφ.aestronglyMeasurable (Eventually.of_forall hr) hΦ hK hr0)
    (Or.inr (ENNReal.ofReal_ne_top (r := 2 * (K * B ^ 2))))
  rw [mul_zero] at h1
  filter_upwards [ENNReal.tendsto_nhds_zero.1 h1 _ hε2] with T hT
  have hm : MeasurableSet {ω | r ≤ |posInt σ ω (φ ω) T Φ - limInt σ D ω (φ ω) Φ|} :=
    measurableSet_le measurable_const (continuous_abs.measurable.comp (meas_diff hD hφ ⟨B, hB0, hB⟩ hΦ hK T))
  calc _ ≤ ∫⁻ ω, (ENNReal.ofReal r + {ω | r ≤ |posInt σ ω (φ ω) T Φ - limInt σ D ω (φ ω) Φ|}.indicator
          (fun _ => ENNReal.ofReal (2 * (K * B ^ 2))) ω) ∂bernoulliMeasure3D := by
        refine lintegral_mono fun ω => ?_
        rw [← ofReal_norm, Real.norm_eq_abs]
        by_cases hω : r ≤ |posInt σ ω (φ ω) T Φ - limInt σ D ω (φ ω) Φ|
        · rw [indicator_of_mem (by exact hω)]
          exact (ENNReal.ofReal_le_ofReal (hbd T ω)).trans le_add_self
        · rw [indicator_of_notMem (by exact hω), add_zero]
          exact ENNReal.ofReal_le_ofReal (not_le.1 hω).le
    _ = ENNReal.ofReal r + ENNReal.ofReal (2 * (K * B ^ 2)) * bernoulliMeasure3D {ω | r ≤ |posInt σ ω (φ ω) T Φ - limInt σ D ω (φ ω) Φ|} := by
        rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one, lintegral_indicator_const hm]
    _ ≤ ε / 2 + ε / 2 := add_le_add hrε hT
    _ = ε := ENNReal.add_halves ε

/-- The weight. -/
def wgt (c : ℝ) (y : R3) : ℝ := c * (1 + nsq y ^ 2)

lemma cont_wgt (c : ℝ) : Continuous (wgt c) := by unfold wgt; have := cont_nsq; fun_prop

lemma wgt_nonneg {c : ℝ} (hc : 0 ≤ c) (y : R3) : 0 ≤ wgt c y := by unfold wgt; positivity

/-- The mean integral of the weight is bounded, from the fourth moment. -/
lemma wgt_bound (hφ : Continuous φ) (hB : ∀ ω, ‖φ ω‖ ≤ B) (h4 : Mom4 σ φ) {c : ℝ} (hc : 0 ≤ c) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ᶠ T : ℝ in atTop, ∫⁻ ω, ∫⁻ y, ENNReal.ofReal (wgt c y) ∂(posK σ hφ T ω) ∂bernoulliMeasure3D ≤ C := by
  obtain ⟨C4, h4⟩ := h4
  refine ⟨ENNReal.ofReal c * (ENNReal.ofReal (B ^ 2) + ENNReal.ofReal C4), by finiteness, ?_⟩
  filter_upwards [h4, eventually_gt_atTop 0] with T h1 hT
  have hq : ∀ ω, ∫⁻ y, ENNReal.ofReal (wgt c y) ∂(posK σ hφ T ω) ≤ ENNReal.ofReal c * (ENNReal.ofReal (B ^ 2) +
      ENNReal.ofReal (T ^ 2)⁻¹ * mom4 σ T ω (φ ω)) := by
    intro ω
    calc _ = ∫⁻ y, ENNReal.ofReal c * (1 + ENNReal.ofReal (nsq y ^ 2)) ∂(posK σ hφ T ω) := lintegral_congr fun y => by
            rw [wgt, ENNReal.ofReal_mul hc, ENNReal.ofReal_add zero_le_one (sq_nonneg _), ENNReal.ofReal_one]
      _ = ENNReal.ofReal c * (ENNReal.ofReal (‖φ ω‖ ^ 2) + ∑' x, ENNReal.ofReal (‖evol σ ω T (φ ω) x‖ ^ 2 * nsq (spos T x) ^ 2)) := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_left measurable_const, lintegral_const, one_mul, posK_univ,
            lintegral_posK hφ T ω (g := fun x => nsq x ^ 2) (cont_nsq.pow 2).measurable]
      _ ≤ _ := by
          refine mul_le_mul_right (add_le_add (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) (hB ω) 2)) (le_of_eq ?_)) _
          rw [mom4, ← ENNReal.tsum_mul_left]
          refine tsum_congr fun x => ?_
          rw [← ENNReal.ofReal_mul (by positivity), nsq_spos hT]
          congr 1; rw [mul_pow, inv_pow]; ring
  calc _ ≤ _ := lintegral_mono hq
    _ = ENNReal.ofReal c * (ENNReal.ofReal (B ^ 2) + ENNReal.ofReal (T ^ 2)⁻¹ * ∫⁻ ω, mom4 σ T ω (φ ω) ∂bernoulliMeasure3D) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ ≤ ENNReal.ofReal c * (ENNReal.ofReal (B ^ 2) + ENNReal.ofReal (T ^ 2)⁻¹ * ENNReal.ofReal (C4 * T ^ 2)) := by gcongr
    _ = _ := by
        rw [← ENNReal.ofReal_mul (p := (T ^ 2)⁻¹) (by positivity)]
        congr 3
        have := hT.ne'; field_simp

/-- Polynomial growth against the weight. -/
lemma growth_wgt {G : R3 → ℝ} {K a q : ℝ} (ha : 0 ≤ a) (hq : 1 ≤ q) (haq : a * q < 4) (hK : ∀ y, |G y| ≤ K * (1 + √(nsq y)) ^ a) :
    ∃ p c : ℝ, q < p ∧ 0 ≤ c ∧ ∀ y, |G y| ^ p ≤ wgt c y := by
  have hK0 : 0 ≤ K := by
    have := (abs_nonneg _).trans (hK 0)
    exact nonneg_of_mul_nonneg_left this (by positivity)
  obtain ⟨p, hp, hp2⟩ : ∃ p : ℝ, q < p ∧ a * p ≤ 4 := by
    rcases ha.eq_or_lt with h | h
    · exact ⟨q + 1, by linarith, by rw [← h]; norm_num⟩
    · exact ⟨4 / a, by rwa [lt_div_iff₀ h, mul_comm], by rw [mul_div_cancel₀ _ h.ne']⟩
  refine ⟨p, K ^ p * 8, hp, by positivity, fun y => ?_⟩
  have hs : 0 ≤ √(nsq y) := Real.sqrt_nonneg _
  have h1 : (1 : ℝ) ≤ 1 + √(nsq y) := by linarith
  calc _ ≤ (K * (1 + √(nsq y)) ^ a) ^ p := Real.rpow_le_rpow (abs_nonneg _) (hK y) (by linarith)
    _ = K ^ p * (1 + √(nsq y)) ^ (a * p) := by rw [Real.mul_rpow hK0 (by positivity), ← Real.rpow_mul (by linarith)]
    _ ≤ K ^ p * (1 + √(nsq y)) ^ (4 : ℝ) := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le h1 hp2) (by positivity)
    _ ≤ K ^ p * (8 * (1 + nsq y ^ 2)) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have e : (1 + √(nsq y)) ^ (4 : ℝ) = (1 + √(nsq y)) ^ (4 : ℕ) := by rw [← Real.rpow_natCast]; norm_num
        have e2 : nsq y ^ 2 = √(nsq y) ^ 4 := by
          rw [show √(nsq y) ^ 4 = (√(nsq y) ^ 2) ^ 2 by ring, Real.sq_sqrt (nsq_nonneg y)]
        rw [e, e2]
        generalize √(nsq y) = s at *
        nlinarith [sq_nonneg (s - 1), sq_nonneg (s ^ 2 - 1), sq_nonneg (s ^ 2 - s), mul_nonneg hs hs]
    _ = _ := by rw [wgt]; ring

/-- **Tests of polynomial growth, in `L^q`.** -/
theorem growth_lq (hD0 : ∀ E, 0 ≤ D E) (hD : Measurable D) (hW : WeakAbel σ u v D) (hφ : Continuous φ) (hB0 : 0 ≤ B) (hB : ∀ ω, ‖φ ω‖ ≤ B)
    (hr : ∀ ω, φ ω ∈ range (spectralProj σ ω (measurableSet_Ioo (a := u) (b := v)))) (h4 : Mom4 σ φ) {G : R3 → ℝ} (hG : Continuous G)
    {K a q : ℝ} (ha : 0 ≤ a) (hq : 1 ≤ q) (haq : a * q < 4) (hK : ∀ y, |G y| ≤ K * (1 + √(nsq y)) ^ a) :
    Tendsto (fun T : ℝ => ∫⁻ ω, ‖posInt σ ω (φ ω) T G - limInt σ D ω (φ ω) G‖ₑ ^ q ∂bernoulliMeasure3D) atTop (𝓝 0) := by
  obtain ⟨p, c, hp, hc, hGW⟩ := growth_wgt ha hq haq hK
  obtain ⟨C, hCt, hC⟩ := wgt_bound hφ hB h4 hc
  have hp1 : 1 ≤ p := (hq.trans_lt hp).le
  have fin1 : ∀ T ω, IsFiniteMeasure (posK σ hφ T ω) := fun T ω => ⟨by rw [posK_univ]; exact ENNReal.ofReal_lt_top⟩
  have fin2 : ∀ ω, IsFiniteMeasure (limK σ D φ hφ.measurable ω) := fun ω =>
    ⟨by rw [limK_univ hD hφ.measurable hB]; exact ENNReal.ofReal_lt_top⟩
  have m1 : ∀ T ω, (posK σ hφ T ω).real univ ≤ B ^ 2 := fun T ω => by
    rw [measureReal_def, posK_univ, ENNReal.toReal_ofReal (sq_nonneg _)]; exact pow_le_pow_left₀ (norm_nonneg _) (hB ω) 2
  have m2 : ∀ ω, (limK σ D φ hφ.measurable ω).real univ ≤ B ^ 2 := fun ω => by
    rw [measureReal_def, limK_univ hD hφ.measurable hB, ENNReal.toReal_ofReal (sq_nonneg _)]; exact pow_le_pow_left₀ (norm_nonneg _) (hB ω) 2
  have h : ∀ Φ : R3 → ℝ, Continuous Φ → ∀ B : ℝ, (∀ x, |Φ x| ≤ B) → Tendsto (fun T => ∫⁻ ω, ‖∫ x, Φ x ∂(posK σ hφ T ω) -
      ∫ x, Φ x ∂(limK σ D φ hφ.measurable ω)‖ₑ ∂bernoulliMeasure3D) atTop (𝓝 0) := fun Φ hΦ K hK => bdd_mean hD0 hD hW hφ hB0 hB hr hΦ hK
  have r1 := tendsto_lq hG (cont_wgt c) hGW hq hp m1 m2 h hCt hC
  have r2 := (weight_limit (cont_wgt c) (wgt_nonneg hc) h hC).trans_lt hCt.lt_top
  have wm := (cont_wgt c).measurable
  have f2 := ae_lt_top (wm.ennreal_ofReal.lintegral_kernel) r2.ne
  refine r1.congr' ?_
  filter_upwards [hC] with T h1
  have f1 := ae_lt_top (wm.ennreal_ofReal.lintegral_kernel) (h1.trans_lt hCt.lt_top).ne
  refine lintegral_congr_ae ?_
  filter_upwards [f1, f2] with ω g1 g2
  rw [integral_posK' hφ T ω (integrable_of_weight hG hp1 hGW (integrable_weight wm (wgt_nonneg hc) g1))]
  have hi := integrable_of_weight hG hp1 hGW (integrable_weight wm (wgt_nonneg hc) g2)
  rw [limK_apply hD hφ.measurable hB] at hi ⊢
  have hi' : Integrable (fun p : ℝ × R3 => G (√(2 * D p.1) • p.2)) ((vectorMeasure σ ω (φ ω)).prod gamma3) :=
    (integrable_map_measure hG.aestronglyMeasurable (meas_scale hD).aemeasurable).1 hi
  have e := integral_prod _ hi'
  rw [integral_map (meas_scale hD).aemeasurable hG.aestronglyMeasurable, e]
  rfl

end

end

end Anderson3D.Diffu
