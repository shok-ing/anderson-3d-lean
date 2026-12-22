import Anderson3D.DiffuFinalLow
import Anderson3D.MomTimeTail
import Anderson3D.MomTimeFourier

/-!
# Packets with a finite second moment at every time

The lower bound of `DiffuFinalLow` is trivially true where the second moment is infinite. Here are packets for which it is
finite in every sample and at every time, so that the lower bound compares finite numbers.

* `sqDisp_filter_lt_top` : for `F` smooth with compact support and every site `y` the second moment of
  `e^{-iTH} F(H) e_y` is finite, for every sample, every real `T` and every `σ`.
* `filter_site_ne_zero` : `F(H) e₀` is not zero with positive probability, if `F = 1` on an interval where the spectral
  projection is almost surely not zero.
* `exists_smooth_packet` : in every open subinterval of the window a measurable packet that has norm one in almost every
  sample and a finite second moment at every time. It is `F(H) e_x / ‖F(H) e_x‖`, where `x` is the first site in a fixed
  enumeration with `F(H) e_x ≠ 0`; so `x` depends on the sample. In a null set of samples there may be no such `x`; there the
  packet is zero.
* `diffusion_finite : DiffusionFinite` : for such packets, with the second moment as a convergent real sum, the second moment
  divided by `T` is not below `6 ∫ D dμ_ψ - δ`, up to a probability that tends to zero, and `6 ∫ D dμ_ψ` is positive in almost
  every sample. No hypotheses.

## Not proved here

* Finite at each time does not mean bounded by a multiple of `T`: **the matching upper bound is not proved here**. The bound that
  the proof gives grows much faster than `T`, and it is not stated.
* From the files `MomTime*` only the decay of the entries of `F(H)` away from the diagonal is used. No bound of a fourth moment
  that is uniform in `T` is proved, assumed or used.
-/

namespace DiffuSketch

open MeasureTheory Set Filter Topology ProbabilityTheory
open Anderson3D Anderson3D.Corollary Anderson3D.Operator Anderson3D.VectorSpectral Anderson3D.Diffu Anderson3D.MomTime
open AndersonTools
open scoped ENNReal NNReal

noncomputable section

/-! ## 1. The statements -/

/-- The lower bound for finite numbers: in every open subinterval of `(u, v)` a measurable packet, of norm one in almost every
sample, whose second moment is a convergent real sum in every sample and at every time. -/
def FiniteExamples (σ u v : ℝ) (D : ℝ → ℝ) : Prop :=
  ∀ c d : ℝ, u ≤ c → c < d → d ≤ v → ∃ ψ : Config3D → Hilb3D, Measurable ψ ∧
    (∀ ω, ψ ω ∈ range (spectralProj σ ω (measurableSet_Ioo (a := c) (b := d)))) ∧ (∀ ω, ‖ψ ω‖ ≤ 1) ∧
    (∀ᵐ ω ∂bernoulliMeasure3D, ‖ψ ω‖ = 1) ∧
    (∀ ω, ∀ T : ℝ, Summable fun x : Site3D => ‖evol σ ω T (ψ ω) x‖ ^ 2 * ∑ i, (x i : ℝ) ^ 2) ∧
    (∀ᵐ ω ∂bernoulliMeasure3D, 0 < 6 * ∫ E, D E ∂(vectorMeasure σ ω (ψ ω))) ∧
    ∀ δ : ℝ, 0 < δ → Tendsto (fun T : ℝ => bernoulliMeasure3D {ω |
      (∑' x : Site3D, ‖evol σ ω T (ψ ω) x‖ ^ 2 * ∑ i, (x i : ℝ) ^ 2) / T <
        6 * (∫ E, D E ∂(vectorMeasure σ ω (ψ ω))) - δ}) atTop (𝓝 0)

/-- The final theorem, at least linear growth for every packet, and packets for which it compares finite numbers, all for the
same window, disorder and `D`. -/
def DiffusionFinite : Prop :=
  ∀ a b : ℝ, -6 < a → a ≤ b → b < 6 → ∃ u v : ℝ, -6 < u ∧ u < a ∧ b < v ∧ v < 6 ∧
    ∃ σ₀ : ℝ, 0 < σ₀ ∧ ∀ σ : ℝ, 0 < σ → σ < σ₀ →
      ∃ (D : ℝ → ℝ) (K : ℝ), Measurable D ∧ (∀ E, 0 < D E ∧ D E ≤ K) ∧ DiffusesOn σ u v D ∧ GrowsLinearly σ u v D ∧
        FiniteExamples σ u v D

/-! ## 2. Every time is time one for another filter -/

variable {σ : ℝ}

/-- A phase moves the Fourier representation. -/
lemma sRep_phase {F g : ℝ → ℂ} (h : SRep F g) (a : ℝ) :
    SRep (fun x => Complex.exp (-(Complex.I * (a : ℂ) * (x : ℂ))) * F x) fun τ => g (τ + a) := by
  obtain ⟨h1, h2, h3⟩ := h
  have h4 := h2.comp_add_right a
  refine ⟨h1.comp_add_right a, ?_, fun x => ?_⟩
  · refine (h4.const_mul ((1 + |a|) ^ 6)).mono' ?_ (Eventually.of_forall fun τ => ?_)
    · exact ((by fun_prop : Continuous fun τ : ℝ => (1 + |τ|) ^ 6).aestronglyMeasurable).mul
        (h1.comp_add_right a).aestronglyMeasurable.norm
    · rw [Real.norm_of_nonneg (by positivity), ← mul_assoc, ← mul_pow]
      refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) ?_ 6) (norm_nonneg _)
      have h5 : |τ| ≤ |τ + a| + |a| := by simpa using abs_sub (τ + a) a
      nlinarith [abs_nonneg a, abs_nonneg (τ + a), mul_nonneg (abs_nonneg a) (abs_nonneg (τ + a))]
  · change Complex.exp (-(Complex.I * (a : ℂ) * (x : ℂ))) * F x =
      ∫ τ : ℝ, g (τ + a) * Complex.exp (Complex.I * ((τ * x : ℝ) : ℂ))
    rw [h3 x, ← integral_add_right_eq_self (fun τ => g τ * Complex.exp (Complex.I * ((τ * x : ℝ) : ℂ))) a,
      ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun τ => ?_)
    simp only
    rw [mul_left_comm, ← Complex.exp_add]
    congr 2
    push_cast; ring

lemma evol_filter {F : ℝ → ℂ} (hF : Continuous F) (T : ℝ) (ω : Config3D) (w : Hilb3D) :
    evol σ ω T (cfcC F (ham3D σ ω) w) =
      cfcC (fT 1 fun x => Complex.exp (-(Complex.I * ((T - 1 : ℝ) : ℂ) * (x : ℂ))) * F x) (ham3D σ ω) w := by
  have h1 := cfcC_mul (T := ham3D σ ω) (cont_ev T).continuousOn hF.continuousOn
  have h2 : (fT 1 fun x => Complex.exp (-(Complex.I * ((T - 1 : ℝ) : ℂ) * (x : ℂ))) * F x) =
      fun l : ℝ => Complex.exp (-(Complex.I * (T : ℂ) * (l : ℂ))) * F l := funext fun l => by
    change Complex.exp (-(Complex.I * ((1 : ℝ) : ℂ) * (l : ℂ))) *
      (Complex.exp (-(Complex.I * ((T - 1 : ℝ) : ℂ) * (l : ℂ))) * F l) = _
    rw [← mul_assoc, ← Complex.exp_add]
    congr 2
    push_cast; ring
  rw [h2, h1]
  rfl

/-! ## 3. The second moment is finite -/

lemma l1_shift (z y : Site3D) : l1Dist3D (z + y) y = l1Dist3D z 0 := by
  simp [l1Dist3D]

lemma sq_shift (z y : Site3D) : ∑ i, ((z + y) i : ℝ) ^ 2 ≤ 2 * (l1Dist3D z 0 : ℝ) ^ 2 + 2 * ∑ i, (y i : ℝ) ^ 2 := by
  have h1 : ∑ i, ((z + y) i : ℝ) ^ 2 ≤ 2 * siteSq z + 2 * ∑ i, (y i : ℝ) ^ 2 := by
    rw [siteSq, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Pi.add_apply, Int.cast_add]
    nlinarith [sq_nonneg ((z i : ℝ) - y i)]
  linarith [siteSq_le z]

/-- Time one, filter with a Fourier representation. -/
lemma moment_one {G g : ℝ → ℂ} (hG : SRep G g) (hc : Continuous G) (ω : Config3D) (y : Site3D) :
    ∑' x : Site3D, ENNReal.ofReal (‖cfcC (fT 1 G) (ham3D σ ω) (siteBasis y) x‖ ^ 2 * ∑ i, (x i : ℝ) ^ 2) < ∞ := by
  set φ : Hilb3D := cfcC (fT 1 G) (ham3D σ ω) (siteBasis y)
  set Y : ℝ := ∑ i, (y i : ℝ) ^ 2
  have hY : 0 ≤ Y := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hs : Summable fun z : Site3D => ‖φ (z + y)‖ ^ 2 := (Equiv.addRight y).summable_iff.2 (summable_norm_sq φ)
  -- the part near the source, from the norm
  have h1 : ∑' z : Site3D, ENNReal.ofReal (2 * Y * ‖φ (z + y)‖ ^ 2) < ∞ := by
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun z => by positivity) (hs.mul_left _)]
    exact ENNReal.ofReal_lt_top
  -- the part with the distance, from the decay
  have h2 : ∑' z : Site3D, ENNReal.ofReal (2 * ((l1Dist3D z 0 : ℝ) ^ 2 * ‖φ (z + y)‖ ^ 2)) < ∞ := by
    refine (tsum_split _ 1).trans_lt (ENNReal.add_lt_top.2 ⟨ENNReal.sum_lt_top.2 fun _ _ => ENNReal.ofReal_lt_top, ?_⟩)
    have h3 : ∀ z : Site3D, (if 1 < l1Dist3D z 0 then ENNReal.ofReal (2 * ((l1Dist3D z 0 : ℝ) ^ 2 * ‖φ (z + y)‖ ^ 2)) else 0) ≤
        ENNReal.ofReal 2 * (if 1 < l1Dist3D z 0 then
          ENNReal.ofReal ((l1Dist3D z 0 : ℝ) ^ 4 * Ek g (6 + |σ|) 1 (l1Dist3D z 0) ^ 2) else 0) := fun z => by
      split_ifs with h
      · rw [← ENNReal.ofReal_mul (by norm_num)]
        have h4 : (1 : ℝ) ≤ l1Dist3D z 0 := by exact_mod_cast h.le
        have h5 := lat_far hG hc σ ω le_rfl (z + y) y (by rw [l1_shift]; omega)
        rw [l1_shift] at h5
        refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (mul_le_mul (pow_le_pow_right₀ h4 (by norm_num))
          (pow_le_pow_left₀ (norm_nonneg _) h5 2) (sq_nonneg _) (by positivity)) (by norm_num))
      · rw [mul_zero]
    refine (ENNReal.tsum_le_tsum h3).trans_lt ?_
    rw [ENNReal.tsum_mul_left]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      ((tail_le g (by positivity : (0 : ℝ) < 6 + |σ|) one_pos 1 le_rfl).trans_lt ENNReal.ofReal_lt_top)
  rw [← (Equiv.addRight y).tsum_eq]
  refine (ENNReal.tsum_le_tsum fun z => ?_).trans_lt ((ENNReal.tsum_add).trans_lt (ENNReal.add_lt_top.2 ⟨h2, h1⟩))
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_left (sq_shift z y) (sq_nonneg _)).trans_eq ?_)
  rw [Equiv.coe_addRight]
  ring

/-- **The second moment of `e^{-iTH} F(H) e_y` is finite**, for every sample and every real `T`. -/
theorem sqDisp_filter_lt_top {F : ℝ → ℝ} (hF : ContDiff ℝ (⊤ : ℕ∞) F) (hc : HasCompactSupport F) (ω : Config3D) (y : Site3D)
    (T : ℝ) : sqDisp σ ω (filt σ F (siteBasis y) ω) T < ∞ := by
  obtain ⟨g, hg⟩ := sRep_of_contDiff hF hc
  have h1 : Continuous fun x => (F x : ℂ) := Complex.continuous_ofReal.comp hF.continuous
  have h2 := moment_one (σ := σ) (sRep_phase hg (T - 1)) ((cont_ev (T - 1)).mul h1) ω y
  rw [sqDisp, filt, evol_filter h1]
  exact h2

lemma sqDisp_smul (ω : Config3D) (a : ℂ) (ψ : Hilb3D) (T : ℝ) :
    sqDisp σ ω (a • ψ) T = ENNReal.ofReal (‖a‖ ^ 2) * sqDisp σ ω ψ T := by
  rw [sqDisp, sqDisp, ← ENNReal.tsum_mul_left]
  refine tsum_congr fun x => ?_
  have h : evol σ ω T (a • ψ) x = a * evol σ ω T ψ x := by rw [map_smul]; rfl
  rw [← ENNReal.ofReal_mul (sq_nonneg _), h, norm_mul, mul_pow, mul_assoc]

/-! ## 4. These packets are not zero -/

/-- If `F = 1` on `(c, d)` and `F(H) ψ = 0`, then `ψ` has no energy in `(c, d)`. -/
lemma vm_of_filter_zero {F : ℝ → ℝ} (hF : Continuous F) {c d : ℝ} (h1 : ∀ E ∈ Ioo c d, F E = 1) {ω : Config3D} {ψ : Hilb3D}
    (h : filt σ F ψ ω = 0) : vectorMeasure σ ω ψ (Ioo c d) = 0 := by
  have h2 := vectorMeasure_filter (σ := σ) ω ψ (F := fun t => (F t : ℂ)) (Complex.continuous_ofReal.comp hF)
  have h3 : cfcC (fun t => (F t : ℂ)) (ham3D σ ω) ψ = 0 := h
  have h4 : vectorMeasure σ ω (0 : Hilb3D) (Ioo c d) = 0 :=
    measure_mono_null (subset_univ _) (by rw [vectorMeasure_univ, norm_zero, zero_pow two_ne_zero, ENNReal.ofReal_zero])
  rw [h3] at h2
  rw [h2, withDensity_apply _ measurableSet_Ioo] at h4
  rw [← h4, ← setLIntegral_one]
  refine setLIntegral_congr_fun measurableSet_Ioo fun E hE => ?_
  simp [h1 E hE]

/-- `F(H) ψ` lives on the interval that contains the support of `F`. -/
lemma filter_range {F : ℝ → ℝ} (hF : Continuous F) {c d : ℝ} (hs : tsupport F ⊆ Ioo c d) (ω : Config3D) (ψ : Hilb3D) :
    filt σ F ψ ω ∈ range (spectralProj σ ω (measurableSet_Ioo (a := c) (b := d))) := by
  have h0 : vectorMeasure σ ω (filt σ F ψ ω) (Ioo c d)ᶜ = 0 := by
    have h2 := vectorMeasure_filter (σ := σ) ω ψ (F := fun t => (F t : ℂ)) (Complex.continuous_ofReal.comp hF)
    change vectorMeasure σ ω (cfcC (fun t => (F t : ℂ)) (ham3D σ ω) ψ) _ = 0
    rw [h2, withDensity_apply _ measurableSet_Ioo.compl]
    refine (setLIntegral_congr_fun measurableSet_Ioo.compl fun t ht => ?_).trans lintegral_zero
    have : F t = 0 := image_eq_zero_of_notMem_tsupport fun h => ht (hs h)
    simp [this]
  have h2 := norm_sub_spectralProj σ ω (measurableSet_Ioo (a := c) (b := d)) (filt σ F ψ ω)
  rw [(vectorMeasure_eq_zero_iff σ ω measurableSet_Ioo.compl _).1 h0, norm_zero, norm_eq_zero, sub_eq_zero] at h2
  exact ⟨_, h2⟩

/-- `F(H) e₀` is not zero with positive probability. -/
theorem filter_site_ne_zero {F : ℝ → ℝ} (hF : Continuous F) {c d : ℝ} (h1 : ∀ E ∈ Ioo c d, F E = 1)
    (h : ∀ᵐ ω ∂bernoulliMeasure3D, spectralProj σ ω (measurableSet_Ioo (a := c) (b := d)) ≠ 0) :
    ¬ ∀ᵐ ω ∂bernoulliMeasure3D, filt σ F (siteBasis 0) ω = 0 := fun h0 => by
  have h2 : dosMeasure σ 0 (Ioo c d) = 0 := by
    rw [dosMeasure_apply σ 0 measurableSet_Ioo]
    refine (lintegral_congr_ae ?_).trans lintegral_zero
    filter_upwards [h0] with ω hω
    rw [← vectorMeasure_siteBasis]
    exact vm_of_filter_zero hF h1 hω
  obtain ⟨ω, h3, h4⟩ := ((vm_null_of_dos measurableSet_Ioo h2).and h).exists
  exact h4 (ContinuousLinearMap.ext fun ψ => (vectorMeasure_eq_zero_iff σ ω measurableSet_Ioo ψ).1 (h3 ψ))

/-- From countably many measurable vectors, one of which is not zero, a measurable choice of a normalized one. -/
lemma exists_unit_choice {φ : ℕ → Config3D → Hilb3D} (hm : ∀ n, Measurable (φ n))
    (h : ∀ᵐ ω ∂bernoulliMeasure3D, ∃ n, φ n ω ≠ 0) :
    ∃ ψ : Config3D → Hilb3D, Measurable ψ ∧ (∀ ω, ∃ (n : ℕ) (a : ℂ), ψ ω = a • φ n ω) ∧ (∀ ω, ‖ψ ω‖ ≤ 1) ∧
      ∀ᵐ ω ∂bernoulliMeasure3D, ‖ψ ω‖ = 1 := by
  classical
  set g : ℕ → Config3D → Hilb3D := fun n ω => ((‖φ n ω‖⁻¹ : ℝ) : ℂ) • φ n ω with hg
  have hgm : ∀ n, Measurable (g n) := fun n => (Complex.measurable_ofReal.comp (hm n).norm.inv).smul (hm n)
  have hg1 : ∀ n ω, φ n ω ≠ 0 → ‖g n ω‖ = 1 := fun n ω h0 => by
    rw [hg, norm_smul, Complex.norm_real, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 h0)]
  have hz : ∀ n, MeasurableSet {ω | φ n ω = 0} := fun n => (hm n) (measurableSet_singleton 0)
  set p : ℕ → Config3D → Prop := fun n ω => φ n ω ≠ 0 ∨ ∀ m, φ m ω = 0 with hp
  have hpm : ∀ n, MeasurableSet {ω | p n ω} := fun n => by
    have : {ω | p n ω} = {ω | φ n ω = 0}ᶜ ∪ ⋂ m, {ω | φ m ω = 0} := by ext ω; simp [hp]
    rw [this]
    exact (hz n).compl.union (MeasurableSet.iInter hz)
  have hex : ∀ ω, ∃ n, p n ω := fun ω => by
    by_cases h0 : ∀ m, φ m ω = 0
    · exact ⟨0, Or.inr h0⟩
    · push Not at h0
      exact h0.imp fun n hn => Or.inl hn
  refine ⟨fun ω => g (Nat.find (hex ω)) ω, Measurable.find hgm hpm hex, fun ω => ⟨_, _, rfl⟩, fun ω => ?_, ?_⟩
  · by_cases h0 : φ (Nat.find (hex ω)) ω = 0
    · simp only [hg, h0, smul_zero, norm_zero, zero_le_one]
    · exact (hg1 _ _ h0).le
  · filter_upwards [h] with ω ⟨n, hn⟩
    exact hg1 _ _ ((Nat.find_spec (hex ω)).resolve_right fun h0 => hn (h0 n))

/-- **Packets of norm one with a finite second moment at every time.** The hypothesis is that all open subintervals of
`(c, d)` carry energy almost surely. -/
theorem exists_smooth_packet {c d : ℝ} (hcd : c < d)
    (h : ∀ c' d' : ℝ, c ≤ c' → c' < d' → d' ≤ d →
      ∀ᵐ ω ∂bernoulliMeasure3D, spectralProj σ ω (measurableSet_Ioo (a := c') (b := d')) ≠ 0) :
    ∃ ψ : Config3D → Hilb3D, Measurable ψ ∧
      (∀ ω, ψ ω ∈ range (spectralProj σ ω (measurableSet_Ioo (a := c) (b := d)))) ∧ (∀ ω, ‖ψ ω‖ ≤ 1) ∧
      (∀ᵐ ω ∂bernoulliMeasure3D, ‖ψ ω‖ = 1) ∧ ∀ ω, ∀ T : ℝ, sqDisp σ ω (ψ ω) T < ∞ := by
  obtain ⟨c', a1, a2⟩ := exists_between hcd
  obtain ⟨d', a3, a4⟩ := exists_between a2
  obtain ⟨F, f1, f2, f3, f4, -⟩ := exists_cutoff (isCompact_Icc (a := c') (b := d')) (Icc_subset_Ioo a1 a4)
  obtain ⟨e, he⟩ := exists_surjective_nat Site3D
  have hn : ∀ᵐ ω ∂bernoulliMeasure3D, ∃ n, filt σ F (siteBasis (e n)) ω ≠ 0 := by
    filter_upwards [h c' d' a1.le a3 a4.le] with ω hω
    by_contra hc
    push Not at hc
    refine hω (ContinuousLinearMap.ext fun ψ => ?_)
    have h4 := (hasSum_site ψ).mapL (spectralProj σ ω (measurableSet_Ioo (a := c') (b := d')))
    have h5 : ∀ x, spectralProj σ ω (measurableSet_Ioo (a := c') (b := d')) (siteBasis x) = 0 := fun x => by
      obtain ⟨n, rfl⟩ := he x
      exact (vectorMeasure_eq_zero_iff σ ω measurableSet_Ioo _).1
        (vm_of_filter_zero f1.continuous (fun E hE => f4 E (Ioo_subset_Icc_self hE)) (hc n))
    simp only [map_smul, h5, smul_zero] at h4
    simpa using h4.unique hasSum_zero
  obtain ⟨ψ, g1, g2, g3, g4⟩ := exists_unit_choice (fun n => (continuous_filt f1.continuous (siteBasis (e n))).measurable) hn
  refine ⟨ψ, g1, fun ω => ?_, g3, g4, fun ω T => ?_⟩
  · obtain ⟨n, a, h1⟩ := g2 ω
    obtain ⟨w, hw⟩ := filter_range (σ := σ) f1.continuous f3 ω (siteBasis (e n))
    exact ⟨a • w, by rw [map_smul, hw, h1]⟩
  · obtain ⟨n, a, h1⟩ := g2 ω
    rw [h1, sqDisp_smul]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (sqDisp_filter_lt_top f1 f2 ω _ T)

/-! ## 5. The lower bound for finite numbers -/

/-- A finite `sqDisp` is a convergent real sum. -/
lemma sqDisp_real {ω : Config3D} {ψ : Hilb3D} {T : ℝ} (h : sqDisp σ ω ψ T < ∞) :
    Summable (fun x : Site3D => ‖evol σ ω T ψ x‖ ^ 2 * ∑ i, (x i : ℝ) ^ 2) ∧
      sqDisp σ ω ψ T = ENNReal.ofReal (∑' x : Site3D, ‖evol σ ω T ψ x‖ ^ 2 * ∑ i, (x i : ℝ) ^ 2) := by
  have h0 : ∀ x : Site3D, 0 ≤ ‖evol σ ω T ψ x‖ ^ 2 * ∑ i, (x i : ℝ) ^ 2 := fun x =>
    mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun i _ => sq_nonneg _)
  have h1 := ENNReal.summable_toReal h.ne
  simp only [ENNReal.toReal_ofReal (h0 _)] at h1
  exact ⟨h1, (ENNReal.ofReal_tsum_of_nonneg h0 h1).symm⟩

theorem GrowsLinearly.finiteExamples {u v : ℝ} {D : ℝ → ℝ} (hG : GrowsLinearly σ u v D)
    (h : ∀ c d : ℝ, u ≤ c → c < d → d ≤ v →
      ∀ᵐ ω ∂bernoulliMeasure3D, spectralProj σ ω (measurableSet_Ioo (a := c) (b := d)) ≠ 0) : FiniteExamples σ u v D := by
  intro c d h1 h2 h3
  obtain ⟨ψ, g1, g2, g3, g4, g5⟩ := exists_smooth_packet h2 fun c' d' e1 e2 e3 => h c' d' (h1.trans e1) e2 (e3.trans h3)
  obtain ⟨k1, k2⟩ := hG ψ g1.aestronglyMeasurable (Eventually.of_forall fun ω => range_mono (Ioo_subset_Ioo h1 h3) (g2 ω))
  refine ⟨ψ, g1, g2, g3, g4, fun ω T => (sqDisp_real (g5 ω T)).1, ?_, fun δ hδ => ?_⟩
  · filter_upwards [g4] with ω hω
    exact (k1 ω).2 (norm_ne_zero_iff.1 (by rw [hω]; exact one_ne_zero))
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (k2 δ hδ) (Eventually.of_forall fun _ => zero_le) ?_
    filter_upwards [eventually_gt_atTop 0] with T hT
    refine measure_mono fun ω hω => ?_
    have h4 : (∑' x : Site3D, ‖evol σ ω T (ψ ω) x‖ ^ 2 * ∑ i, (x i : ℝ) ^ 2) / T <
      6 * (∫ E, D E ∂(vectorMeasure σ ω (ψ ω))) - δ := hω
    have h5 : 0 ≤ (∑' x : Site3D, ‖evol σ ω T (ψ ω) x‖ ^ 2 * ∑ i, (x i : ℝ) ^ 2) / T :=
      div_nonneg (tsum_nonneg fun x => mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun i _ => sq_nonneg _)) hT.le
    change sqDisp σ ω (ψ ω) T / ENNReal.ofReal T < _
    rw [(sqDisp_real (g5 ω T)).2, ← ENNReal.ofReal_div_of_pos hT]
    exact (ENNReal.ofReal_lt_ofReal_iff (h5.trans_lt h4)).2 h4

/-- **At least linear growth, for finite numbers**, together with the final theorem, without hypotheses. The matching upper
bound is not claimed. -/
theorem diffusion_finite : DiffusionFinite := by
  intro a b ha hab hb
  obtain ⟨u₁, v₁, a1, a2, a3, a4, σ₁, a5, h⟩ := diffusion_bounded a b ha hab hb
  obtain ⟨u₂, v₂, b1, b2, b3, b4, σ₂, b5, g⟩ := anderson_main ha hab hb
  refine ⟨max u₁ u₂, min v₁ v₂, lt_max_of_lt_left a1, max_lt a2 b2, lt_min a3 b3, min_lt_of_left_lt a4,
    min σ₁ σ₂, lt_min a5 b5, fun σ h1 h2 => ?_⟩
  obtain ⟨D, K, d1, d2, d3, -⟩ := h σ h1 (h2.trans_le (min_le_left _ _))
  have d4 := d3.mono (Ioo_subset_Ioo (le_max_left u₁ u₂) (min_le_left v₁ v₂))
  have d5 := d4.lower d1 d2
  refine ⟨D, K, d1, d2, d4, d5, d5.finiteExamples fun c d e1 e2 e3 => ?_⟩
  filter_upwards [g σ h1 (h2.trans_le (min_le_right _ _))] with ω hω
  exact hω.2.2 c d ((le_max_right _ _).trans e1) e2 (e3.trans (min_le_right _ _))

end

end DiffuSketch
