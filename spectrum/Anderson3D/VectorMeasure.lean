import Anderson3D.OperatorSpectral
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed

/-!
# Spectral measures of vectors for `ham3D`

* `vectorMeasure σ ω ψ`: the spectral measure `μ_ψ` of `ψ ∈ ℓ²(ℤ³)` for `H = ham3D σ ω`, by the
  Stieltjes construction of `OperatorSpectral.lean` with `ψ` in place of a site vector.
* `integral_vectorMeasure`: `∫ f dμ_ψ = Re ⟪ψ, f(H) ψ⟫` for every continuous `f`; `f(H)` is `cfc`.
* `integral_inv_sub_vectorMeasure`: `∫ (t - z)⁻¹ dμ_ψ = ⟪ψ, (H - z)⁻¹ ψ⟫` for `Im z > 0`.
* `vectorMeasure_unique`: the first identity determines the measure; `vectorMeasure_univ`: its mass is `‖ψ‖²`.
* `vectorMeasure_siteBasis`: at a site vector it is `spectralMeasure σ ω x`.
-/

namespace Anderson3D.VectorSpectral

open MeasureTheory Filter Topology Set
open Anderson3D Anderson3D.Operator
open scoped ENNReal NNReal InnerProductSpace

noncomputable section

private lemma real_smul_eq (r : ℝ) (ψ : Hilb3D) : r • ψ = (r : ℂ) • ψ := by
  ext x
  change r • (ψ x) = (r : ℂ) * (ψ x)
  rw [Complex.real_smul]

private lemma inner_self_eq_ofReal_norm_sq (ψ : Hilb3D) : ⟪ψ, ψ⟫_ℂ = ((‖ψ‖ ^ 2 : ℝ) : ℂ) := by
  rw [inner_self_eq_norm_sq_to_K]; push_cast; rfl

/-! ## 1. The spectral measure of a vector -/

/-- `f ↦ Re ⟪ψ, f(H) ψ⟫`, with `f(H)` the continuous functional calculus of `H = ham3D σ ω`. -/
def vectorState (σ : ℝ) (ω : Config3D) (ψ : Hilb3D) (f : ℝ → ℝ) : ℝ :=
  (⟪ψ, cfc f (ham3D σ ω) ψ⟫_ℂ).re

lemma vectorState_mono (σ : ℝ) (ω : Config3D) (ψ : Hilb3D) {f g : ℝ → ℝ}
    (hf : ContinuousOn f (spectrum ℝ (ham3D σ ω)))
    (hg : ContinuousOn g (spectrum ℝ (ham3D σ ω)))
    (hle : ∀ t ∈ spectrum ℝ (ham3D σ ω), f t ≤ g t) :
    vectorState σ ω ψ f ≤ vectorState σ ω ψ g :=
  inner_cfc_mono (isSelfAdjoint_ham3D σ ω) hf hg hle ψ

lemma vectorState_const (σ : ℝ) (ω : Config3D) (ψ : Hilb3D) (c : ℝ) :
    vectorState σ ω ψ (fun _ => c) = c * ‖ψ‖ ^ 2 := by
  unfold vectorState
  rw [cfc_const c (ham3D σ ω) (isSelfAdjoint_ham3D σ ω), Algebra.algebraMap_eq_smul_one]
  have h1 : (c • (1 : Op3D)) ψ = (c : ℂ) • ψ := by
    change c • ψ = (c : ℂ) • ψ
    exact real_smul_eq c ψ
  rw [h1, inner_smul_right, inner_self_eq_ofReal_norm_sq, Complex.re_ofReal_mul, Complex.ofReal_re]

lemma vectorState_zero (σ : ℝ) (ω : Config3D) (ψ : Hilb3D) :
    vectorState σ ω ψ (fun _ => 0) = 0 := by
  rw [vectorState_const, zero_mul]

lemma vectorState_add (σ : ℝ) (ω : Config3D) (ψ : Hilb3D) {f g : ℝ → ℝ}
    (hf : ContinuousOn f (spectrum ℝ (ham3D σ ω)))
    (hg : ContinuousOn g (spectrum ℝ (ham3D σ ω))) :
    vectorState σ ω ψ (fun s => f s + g s) =
      vectorState σ ω ψ f + vectorState σ ω ψ g := by
  unfold vectorState
  rw [cfc_add (f := f) (g := g) (a := ham3D σ ω) hf hg]
  have h : (cfc f (ham3D σ ω) + cfc g (ham3D σ ω)) ψ =
      cfc f (ham3D σ ω) ψ + cfc g (ham3D σ ω) ψ := rfl
  rw [h, inner_add_right, Complex.add_re]

lemma vectorState_sub (σ : ℝ) (ω : Config3D) (ψ : Hilb3D) {f g : ℝ → ℝ}
    (hf : ContinuousOn f (spectrum ℝ (ham3D σ ω)))
    (hg : ContinuousOn g (spectrum ℝ (ham3D σ ω))) :
    vectorState σ ω ψ (fun s => f s - g s) =
      vectorState σ ω ψ f - vectorState σ ω ψ g := by
  unfold vectorState
  rw [cfc_sub f g (ham3D σ ω) hf hg]
  have h : (cfc f (ham3D σ ω) - cfc g (ham3D σ ω)) ψ =
      cfc f (ham3D σ ω) ψ - cfc g (ham3D σ ω) ψ := rfl
  rw [h, inner_sub_right, Complex.sub_re]

lemma vectorState_smul (σ : ℝ) (ω : Config3D) (ψ : Hilb3D) (c : ℝ) {f : ℝ → ℝ}
    (hf : ContinuousOn f (spectrum ℝ (ham3D σ ω))) :
    vectorState σ ω ψ (fun s => c * f s) = c * vectorState σ ω ψ f := by
  unfold vectorState
  have h : cfc (fun s => c * f s) (ham3D σ ω) = c • cfc f (ham3D σ ω) := by
    simpa only [smul_eq_mul] using cfc_smul c f (ham3D σ ω) hf
  rw [h]
  have h2 : (c • cfc f (ham3D σ ω)) ψ = (c : ℂ) • cfc f (ham3D σ ω) ψ := by
    change c • cfc f (ham3D σ ω) ψ = _
    exact real_smul_eq c _
  rw [h2, inner_smul_right, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
  ring

lemma vectorState_finset_sum {ι : Type*} (s : Finset ι) (σ : ℝ) (ω : Config3D) (ψ : Hilb3D)
    (f : ι → ℝ → ℝ) (hf : ∀ i ∈ s, ContinuousOn (f i) (spectrum ℝ (ham3D σ ω))) :
    vectorState σ ω ψ (fun t => ∑ i ∈ s, f i t) =
      ∑ i ∈ s, vectorState σ ω ψ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp [vectorState_zero]
  | insert a s ha ih =>
    have hfa : ContinuousOn (f a) (spectrum ℝ (ham3D σ ω)) :=
      hf a (Finset.mem_insert_self a s)
    have hfs : ContinuousOn (fun t => ∑ i ∈ s, f i t) (spectrum ℝ (ham3D σ ω)) :=
      continuousOn_finsetSum s fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have heq : (fun t => ∑ i ∈ insert a s, f i t) = (fun t => f a t + ∑ i ∈ s, f i t) := by
      ext t; exact Finset.sum_insert ha
    rw [heq, vectorState_add σ ω ψ hfa hfs, Finset.sum_insert ha,
      ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))]

lemma abs_vectorState_le (σ : ℝ) (ω : Config3D) (ψ : Hilb3D) {f : ℝ → ℝ}
    {C : ℝ} (hC : 0 ≤ C) (hbound : ∀ t ∈ spectrum ℝ (ham3D σ ω), |f t| ≤ C) :
    |vectorState σ ω ψ f| ≤ C * ‖ψ‖ ^ 2 := by
  unfold vectorState
  calc |(⟪ψ, cfc f (ham3D σ ω) ψ⟫_ℂ).re|
      ≤ ‖⟪ψ, cfc f (ham3D σ ω) ψ⟫_ℂ‖ := Complex.abs_re_le_norm _
    _ ≤ ‖ψ‖ * ‖cfc f (ham3D σ ω) ψ‖ := norm_inner_le_norm _ _
    _ ≤ ‖ψ‖ * (‖cfc f (ham3D σ ω)‖ * ‖ψ‖) :=
        mul_le_mul_of_nonneg_left ((cfc f (ham3D σ ω)).le_opNorm _) (norm_nonneg _)
    _ = ‖cfc f (ham3D σ ω)‖ * ‖ψ‖ ^ 2 := by ring
    _ ≤ C * ‖ψ‖ ^ 2 := mul_le_mul_of_nonneg_right (norm_cfc_op3D_le hC hbound) (sq_nonneg _)

/-- Distribution function `F(t) = inf_n Re ⟪ψ, r_n(H) ψ⟫`, with ramps `r_n ↓ 1_{(-∞, t]}`. -/
def vectorCDFFun (σ : ℝ) (ω : Config3D) (ψ : Hilb3D) (t : ℝ) : ℝ :=
  ⨅ n : ℕ, vectorState σ ω ψ (ramp t (1 / ((n : ℝ) + 1)))

private lemma vectorState_ramp_nonneg (σ : ℝ) (ω : Config3D) (ψ : Hilb3D) (t ε : ℝ) :
    0 ≤ vectorState σ ω ψ (ramp t ε) :=
  inner_cfc_nonneg (isSelfAdjoint_ham3D σ ω) (continuous_ramp t ε).continuousOn
    (fun s _ => ramp_nonneg t ε s) ψ

private lemma vectorState_ramp_antitone (σ : ℝ) (ω : Config3D) (ψ : Hilb3D) (t : ℝ) :
    Antitone (fun n : ℕ => vectorState σ ω ψ (ramp t (1 / ((n : ℝ) + 1)))) := by
  intro m n hmn
  refine vectorState_mono σ ω ψ (continuous_ramp t _).continuousOn
    (continuous_ramp t _).continuousOn fun s _ => ?_
  refine ramp_mono_eps (by positivity) ?_
  exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hmn 1)

private lemma vectorState_ramp_bddBelow (σ : ℝ) (ω : Config3D) (ψ : Hilb3D) (t : ℝ) :
    BddBelow (Set.range fun n : ℕ => vectorState σ ω ψ (ramp t (1 / ((n : ℝ) + 1)))) :=
  ⟨0, by rintro _ ⟨n, rfl⟩; exact vectorState_ramp_nonneg σ ω ψ t _⟩

lemma tendsto_vectorState_ramp (σ : ℝ) (ω : Config3D) (ψ : Hilb3D) (t : ℝ) :
    Tendsto (fun n : ℕ => vectorState σ ω ψ (ramp t (1 / ((n : ℝ) + 1))))
      atTop (𝓝 (vectorCDFFun σ ω ψ t)) :=
  tendsto_atTop_ciInf (vectorState_ramp_antitone σ ω ψ t) (vectorState_ramp_bddBelow σ ω ψ t)

private lemma vectorCDFFun_mono (σ : ℝ) (ω : Config3D) (ψ : Hilb3D) :
    Monotone (vectorCDFFun σ ω ψ) := by
  intro t₁ t₂ ht
  refine ciInf_mono (vectorState_ramp_bddBelow σ ω ψ t₁) fun n => ?_
  exact vectorState_mono σ ω ψ (continuous_ramp t₁ _).continuousOn
    (continuous_ramp t₂ _).continuousOn (fun s _ => ramp_mono_left (by positivity) ht)

private lemma vectorCDFFun_right_continuous (σ : ℝ) (ω : Config3D) (ψ : Hilb3D) (t : ℝ) :
    ContinuousWithinAt (vectorCDFFun σ ω ψ) (Set.Ici t) t := by
  rw [Metric.continuousWithinAt_iff]
  intro δ hδ
  have hlt : ∃ n : ℕ, vectorState σ ω ψ (ramp t (1 / ((n : ℝ) + 1))) <
      vectorCDFFun σ ω ψ t + δ / 2 := by
    have hex := exists_lt_of_ciInf_lt (f := fun n : ℕ => vectorState σ ω ψ (ramp t (1 / ((n : ℝ) + 1))))
      (show vectorCDFFun σ ω ψ t < vectorCDFFun σ ω ψ t + δ / 2 by linarith)
    exact hex
  obtain ⟨n, hn⟩ := hlt
  let η : ℝ := δ / (2 * (((n : ℝ) + 1) * (‖ψ‖ ^ 2 + 1)))
  have hη : 0 < η := by positivity
  refine ⟨η, hη, fun t' ht'_mem ht'_dist => ?_⟩
  have htt' : t ≤ t' := ht'_mem
  have ht'_lt : t' - t < η := by
    rw [Real.dist_eq, abs_of_nonneg (by linarith)] at ht'_dist
    exact ht'_dist
  have hle_low : vectorCDFFun σ ω ψ t ≤ vectorCDFFun σ ω ψ t' :=
    vectorCDFFun_mono σ ω ψ htt'
  have hle_up : vectorCDFFun σ ω ψ t' ≤
      vectorState σ ω ψ (ramp t (1 / ((n : ℝ) + 1))) + ((n : ℝ) + 1) * (t' - t) * ‖ψ‖ ^ 2 := by
    have h1 : vectorCDFFun σ ω ψ t' ≤ vectorState σ ω ψ (ramp t' (1 / ((n : ℝ) + 1))) :=
      ciInf_le (vectorState_ramp_bddBelow σ ω ψ t') n
    have h2 : vectorState σ ω ψ (ramp t' (1 / ((n : ℝ) + 1))) ≤
        vectorState σ ω ψ (fun s => ramp t (1 / ((n : ℝ) + 1)) s + ((n : ℝ) + 1) * (t' - t)) := by
      refine vectorState_mono σ ω ψ (continuous_ramp t' _).continuousOn
        ((continuous_ramp t _).add continuous_const).continuousOn fun s _ => ?_
      have hr := ramp_shift_le (s := s) (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1)) htt'
      simpa only [one_div, div_inv_eq_mul, mul_comm] using hr
    rw [vectorState_add σ ω ψ (continuous_ramp t _).continuousOn continuousOn_const,
      vectorState_const] at h2
    exact le_trans h1 h2
  have hterm : ((n : ℝ) + 1) * (t' - t) * ‖ψ‖ ^ 2 < δ / 2 := by
    have hm : 0 ≤ ‖ψ‖ ^ 2 := sq_nonneg _
    have h0 : 0 ≤ ((n : ℝ) + 1) * (t' - t) := mul_nonneg (by positivity) (by linarith)
    calc ((n : ℝ) + 1) * (t' - t) * ‖ψ‖ ^ 2 ≤ ((n : ℝ) + 1) * (t' - t) * (‖ψ‖ ^ 2 + 1) :=
          mul_le_mul_of_nonneg_left (by linarith) h0
      _ < ((n : ℝ) + 1) * η * (‖ψ‖ ^ 2 + 1) :=
          mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left ht'_lt (by positivity)) (by linarith)
      _ = δ / 2 := by
          dsimp only [η]
          field_simp [(show (0 : ℝ) < (n : ℝ) + 1 by positivity).ne', (show (0 : ℝ) < ‖ψ‖ ^ 2 + 1 by linarith).ne']
  rw [Real.dist_eq, abs_of_nonneg (by linarith)]
  linarith

/-- `F` as a Stieltjes function. -/
def vectorCDF (σ : ℝ) (ω : Config3D) (ψ : Hilb3D) : StieltjesFunction ℝ where
  toFun := vectorCDFFun σ ω ψ
  mono' := vectorCDFFun_mono σ ω ψ
  right_continuous' := vectorCDFFun_right_continuous σ ω ψ

/-- **The spectral measure of the vector `ψ`** for `H = ham3D σ ω`. -/
def vectorMeasure (σ : ℝ) (ω : Config3D) (ψ : Hilb3D) : Measure ℝ :=
  (vectorCDF σ ω ψ).measure

lemma vectorCDF_eq_zero_of_lt (σ : ℝ) (ω : Config3D) (ψ : Hilb3D) {t : ℝ}
    (ht : t < -(6 + |σ|)) : vectorCDF σ ω ψ t = 0 := by
  change vectorCDFFun σ ω ψ t = 0
  apply le_antisymm
  · obtain ⟨n, hn⟩ := exists_nat_one_div_lt (show 0 < -(6 + |σ|) - t by linarith)
    calc vectorCDFFun σ ω ψ t
        ≤ vectorState σ ω ψ (ramp t (1 / ((n : ℝ) + 1))) :=
          ciInf_le (vectorState_ramp_bddBelow σ ω ψ t) n
      _ = vectorState σ ω ψ (fun _ => 0) := by
          unfold vectorState
          have hcfc : cfc (ramp t (1 / ((n : ℝ) + 1))) (ham3D σ ω) =
              cfc (fun _ : ℝ => (0 : ℝ)) (ham3D σ ω) := by
            refine cfc_congr fun s hs => ?_
            have hs_ge : -(6 + |σ|) ≤ s := (spectrum_ham3D_subset σ ω hs).1
            exact ramp_eq_zero_of_le (by positivity) (by linarith)
          rw [hcfc]
      _ = 0 := vectorState_zero σ ω ψ
  · exact le_ciInf fun n => vectorState_ramp_nonneg σ ω ψ t _

lemma vectorCDF_eq_of_le (σ : ℝ) (ω : Config3D) (ψ : Hilb3D) {t : ℝ}
    (ht : 6 + |σ| ≤ t) : vectorCDF σ ω ψ t = ‖ψ‖ ^ 2 := by
  change vectorCDFFun σ ω ψ t = ‖ψ‖ ^ 2
  have hall : ∀ n : ℕ, vectorState σ ω ψ (ramp t (1 / ((n : ℝ) + 1))) = ‖ψ‖ ^ 2 := by
    intro n
    have heq : vectorState σ ω ψ (ramp t (1 / ((n : ℝ) + 1))) =
        vectorState σ ω ψ (fun _ => 1) := by
      unfold vectorState
      have hcfc : cfc (ramp t (1 / ((n : ℝ) + 1))) (ham3D σ ω) =
          cfc (fun _ : ℝ => (1 : ℝ)) (ham3D σ ω) := by
        refine cfc_congr fun s hs => ?_
        have hs_le : s ≤ 6 + |σ| := (spectrum_ham3D_subset σ ω hs).2
        exact ramp_eq_one_of_le (by positivity) (le_trans hs_le ht)
      rw [hcfc]
    rw [heq, vectorState_const, one_mul]
  simp only [vectorCDFFun, hall, ciInf_const]

lemma tendsto_vectorCDF_atBot (σ : ℝ) (ω : Config3D) (ψ : Hilb3D) :
    Tendsto (vectorCDF σ ω ψ) atBot (𝓝 0) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Filter.Iio_mem_atBot (-(6 + |σ|))] with t ht
  exact (vectorCDF_eq_zero_of_lt σ ω ψ ht).symm

lemma tendsto_vectorCDF_atTop (σ : ℝ) (ω : Config3D) (ψ : Hilb3D) :
    Tendsto (vectorCDF σ ω ψ) atTop (𝓝 (‖ψ‖ ^ 2)) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Filter.Ici_mem_atTop (6 + |σ|)] with t ht
  exact (vectorCDF_eq_of_le σ ω ψ ht).symm

instance isFiniteMeasure_vectorMeasure (σ : ℝ) (ω : Config3D) (ψ : Hilb3D) :
    IsFiniteMeasure (vectorMeasure σ ω ψ) :=
  (vectorCDF σ ω ψ).isFiniteMeasure
    (tendsto_vectorCDF_atBot σ ω ψ) (tendsto_vectorCDF_atTop σ ω ψ)

lemma vectorMeasure_Iio_eq_zero (σ : ℝ) (ω : Config3D) (ψ : Hilb3D) :
    vectorMeasure σ ω ψ (Set.Iio (-(6 + |σ|))) = 0 := by
  rw [vectorMeasure, (vectorCDF σ ω ψ).measure_Iio (tendsto_vectorCDF_atBot σ ω ψ)]
  have hll : Function.leftLim (vectorCDF σ ω ψ) (-(6 + |σ|)) = 0 := by
    refine tendsto_nhds_unique ((vectorCDF σ ω ψ).mono.tendsto_leftLim _) ?_
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : t < -(6 + |σ|))
    exact (vectorCDF_eq_zero_of_lt σ ω ψ ht).symm
  rw [hll]
  simp

lemma vectorMeasure_Ioi_eq_zero (σ : ℝ) (ω : Config3D) (ψ : Hilb3D) :
    vectorMeasure σ ω ψ (Set.Ioi (6 + |σ|)) = 0 := by
  rw [vectorMeasure, (vectorCDF σ ω ψ).measure_Ioi (tendsto_vectorCDF_atTop σ ω ψ),
    vectorCDF_eq_of_le σ ω ψ le_rfl]
  simp

/-- The measure is supported inside `[-(6 + |σ|), 6 + |σ|]`. -/
lemma vectorMeasure_compl_Icc_eq_zero (σ : ℝ) (ω : Config3D) (ψ : Hilb3D) :
    vectorMeasure σ ω ψ (Set.Icc (-(6 + |σ|)) (6 + |σ|))ᶜ = 0 := by
  have hcov : (Set.Icc (-(6 + |σ|)) (6 + |σ|))ᶜ =
      Set.Iio (-(6 + |σ|)) ∪ Set.Ioi (6 + |σ|) := by
    ext t
    simp only [Set.mem_compl_iff, Set.mem_Icc, Set.mem_union, Set.mem_Iio, Set.mem_Ioi,
      not_and_or, not_le]
  rw [hcov]
  exact nonpos_iff_eq_zero.mp <| le_trans (measure_union_le _ _)
    (by rw [vectorMeasure_Iio_eq_zero, vectorMeasure_Ioi_eq_zero, add_zero])

/-- Total mass `‖ψ‖²`. -/
theorem vectorMeasure_univ (σ : ℝ) (ω : Config3D) (ψ : Hilb3D) :
    vectorMeasure σ ω ψ univ = ENNReal.ofReal (‖ψ‖ ^ 2) := by
  rw [vectorMeasure, (vectorCDF σ ω ψ).measure_univ (tendsto_vectorCDF_atBot σ ω ψ)
    (tendsto_vectorCDF_atTop σ ω ψ), sub_zero]

/-- **`∫ f dμ_ψ = Re ⟪ψ, f(H) ψ⟫`** for every continuous `f`. -/
theorem integral_vectorMeasure (σ : ℝ) (ω : Config3D) (ψ : Hilb3D) {f : ℝ → ℝ}
    (hf : Continuous f) :
    ∫ t, f t ∂(vectorMeasure σ ω ψ) = (⟪ψ, cfc f (ham3D σ ω) ψ⟫_ℂ).re := by
  change _ = vectorState σ ω ψ f
  let M : ℝ := 6 + |σ|
  have hM_nn : 0 ≤ M := by positivity
  let μ := vectorMeasure σ ω ψ
  have hμ_supp : μ (Set.Icc (-M) M)ᶜ = 0 := vectorMeasure_compl_Icc_eq_zero σ ω ψ
  let m : ℝ := ‖ψ‖ ^ 2
  have hm : 0 ≤ m := sq_nonneg _
  suffices hε : ∀ δ : ℝ, 0 < δ → |∫ t, f t ∂μ - vectorState σ ω ψ f| ≤ 2 * δ * m by
    by_contra hne
    have hpos : 0 < |∫ t, f t ∂μ - vectorState σ ω ψ f| := abs_pos.mpr (sub_ne_zero.mpr hne)
    have h1 := hε (|∫ t, f t ∂μ - vectorState σ ω ψ f| / (4 * (m + 1))) (by positivity)
    have h2 : 2 * (|∫ t, f t ∂μ - vectorState σ ω ψ f| / (4 * (m + 1))) * m =
        |∫ t, f t ∂μ - vectorState σ ω ψ f| / 2 * (m / (m + 1)) := by field_simp; ring
    have h3 : m / (m + 1) ≤ 1 := (div_le_one (by linarith)).2 (by linarith)
    have h4 := mul_le_mul_of_nonneg_left h3 (half_pos hpos).le
    linarith
  intro δ hδ
  obtain ⟨η, hη, hη_prop⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hf.continuousOn :
      UniformContinuousOn f (Set.Icc (-(M + 2)) (M + 2))) δ hδ
  let Llen : ℝ := 2 * (M + 1)
  have hLlen : 0 < Llen := by dsimp only [Llen]; linarith
  obtain ⟨N0, hN0⟩ := exists_nat_gt (2 * Llen / min η 1)
  let N : ℕ := max N0 1
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_right N0 1)
  let h : ℝ := Llen / (N : ℝ)
  have hh_pos : 0 < h := div_pos hLlen hN_pos
  have h2h_lt : 2 * h < min η 1 := by
    have hN_gt : 2 * Llen / min η 1 < (N : ℝ) := lt_of_lt_of_le hN0 (by exact_mod_cast le_max_left N0 1)
    rw [div_lt_iff₀ (lt_min hη zero_lt_one)] at hN_gt
    dsimp only [h]; rw [show 2 * (Llen / (N : ℝ)) = (2 * Llen) / (N : ℝ) by ring, div_lt_iff₀ hN_pos]; linarith
  have h2h_lt_η : 2 * h < η := lt_of_lt_of_le h2h_lt (min_le_left _ _)
  have hh_le_half : h ≤ 1 / 2 := by linarith [lt_of_lt_of_le h2h_lt (min_le_right _ _)]
  let a : ℕ → ℝ := fun k => -(M + 1) + (k : ℝ) * h
  have ha0 : a 0 = -(M + 1) := by simp [a]
  have haN : a N = M + 1 := by dsimp only [a, h, Llen]; field_simp [hN_pos.ne']; ring
  have ha_step : ∀ k : ℕ, a (k + 1) = a k + h := fun k => by dsimp only [a]; push_cast; ring
  have ha_mono : ∀ k : ℕ, a k ≤ a (k + 1) := fun k => by rw [ha_step]; linarith
  have ha_in : ∀ k ≤ N, a k ∈ Set.Icc (-(M + 2)) (M + 2) := fun k hk => by
    have hNh : (N : ℝ) * h = 2 * (M + 1) := by dsimp only [h, Llen]; field_simp [hN_pos.ne']
    have h1 : (0 : ℝ) ≤ (k : ℝ) * h := mul_nonneg (Nat.cast_nonneg k) hh_pos.le
    have h2 : (k : ℝ) * h ≤ (N : ℝ) * h := mul_le_mul_of_nonneg_right (by exact_mod_cast hk) hh_pos.le
    exact ⟨by dsimp only [a]; linarith, by dsimp only [a]; linarith⟩
  let rSum : ℝ := ∑ k ∈ Finset.range N,
    f (a (k + 1)) * (vectorCDF σ ω ψ (a (k + 1)) - vectorCDF σ ω ψ (a k))
  -- Part 1: Compare vectorState f with Riemann sum rSum
  have hstate_diff : |vectorState σ ω ψ f - rSum| ≤ δ * m := by
    let approxState : ℕ → ℝ := fun m => ∑ k ∈ Finset.range N,
      f (a (k + 1)) * (vectorState σ ω ψ (ramp (a (k + 1)) (1 / ((m : ℝ) + 1))) -
        vectorState σ ω ψ (ramp (a k) (1 / ((m : ℝ) + 1))))
    have htend : Tendsto approxState atTop (𝓝 rSum) :=
      tendsto_finsetSum _ fun k _ => tendsto_const_nhds.mul
        ((tendsto_vectorState_ramp σ ω ψ (a (k + 1))).sub (tendsto_vectorState_ramp σ ω ψ (a k)))
    obtain ⟨m0, hm0⟩ := exists_nat_one_div_lt hh_pos
    refine le_of_tendsto (tendsto_const_nhds.sub htend).abs (Filter.eventually_atTop.mpr ⟨m0, fun m hm => ?_⟩)
    let ε : ℝ := 1 / ((m : ℝ) + 1)
    have hε_pos : 0 < ε := by positivity
    have hε_lt_h : ε < h := lt_of_le_of_lt
      (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hm 1)) hm0
    let g_m : ℝ → ℝ := fun s => ∑ k ∈ Finset.range N, f (a (k + 1)) * (ramp (a (k + 1)) ε s - ramp (a k) ε s)
    have hg_cont : Continuous g_m :=
      continuous_finsetSum _ fun k _ => continuous_const.mul ((continuous_ramp _ _).sub (continuous_ramp _ _))
    have hgm_state : vectorState σ ω ψ g_m = approxState m := by
      dsimp only [g_m, approxState]
      rw [vectorState_finset_sum (Finset.range N) σ ω ψ
        (fun k s => f (a (k + 1)) * (ramp (a (k + 1)) ε s - ramp (a k) ε s))
        (fun k _ => (continuous_const.mul ((continuous_ramp _ _).sub (continuous_ramp _ _))).continuousOn)]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [vectorState_smul σ ω ψ (f (a (k + 1))) (f := fun s => ramp (a (k + 1)) ε s - ramp (a k) ε s)
          ((continuous_ramp _ _).sub (continuous_ramp _ _)).continuousOn,
        vectorState_sub σ ω ψ (continuous_ramp _ _).continuousOn (continuous_ramp _ _).continuousOn]
    rw [← hgm_state, ← vectorState_sub σ ω ψ hf.continuousOn hg_cont.continuousOn]
    refine abs_vectorState_le σ ω ψ hδ.le fun s hs => ?_
    have hsIcc : s ∈ Set.Icc (-M) M := spectrum_ham3D_subset σ ω hs
    have hsum_one : ∑ k ∈ Finset.range N, (ramp (a (k + 1)) ε s - ramp (a k) ε s) = 1 := by
      rw [Finset.sum_range_sub (fun k => ramp (a k) ε s) N, haN, ha0,
        ramp_eq_one_of_le hε_pos (by linarith [hsIcc.2]),
        ramp_eq_zero_of_le hε_pos (by linarith [hsIcc.1])]; ring
    have hdiff_eq : f s - g_m s =
        ∑ k ∈ Finset.range N, (f s - f (a (k + 1))) * (ramp (a (k + 1)) ε s - ramp (a k) ε s) := by
      dsimp only [g_m]
      conv_lhs => rw [show f s = f s * ∑ k ∈ Finset.range N, (ramp (a (k + 1)) ε s - ramp (a k) ε s) by rw [hsum_one, mul_one]]
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun k _ => by ring
    rw [hdiff_eq]
    calc |∑ k ∈ Finset.range N, (f s - f (a (k + 1))) * (ramp (a (k + 1)) ε s - ramp (a k) ε s)|
        ≤ ∑ k ∈ Finset.range N, |(f s - f (a (k + 1))) * (ramp (a (k + 1)) ε s - ramp (a k) ε s)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ Finset.range N, δ * (ramp (a (k + 1)) ε s - ramp (a k) ε s) :=
          Finset.sum_le_sum fun k hk => by
            have hk_lt : k < N := Finset.mem_range.mp hk
            have hw_nn : 0 ≤ ramp (a (k + 1)) ε s - ramp (a k) ε s :=
              sub_nonneg.mpr (ramp_mono_left hε_pos (ha_mono k))
            rw [abs_mul, abs_of_nonneg hw_nn]
            by_cases hw0 : ramp (a (k + 1)) ε s - ramp (a k) ε s = 0
            · rw [hw0, mul_zero, mul_zero]
            · have hs_gt : a k < s := by
                by_contra hle; push Not at hle
                exact hw0 (by linarith [ramp_eq_one_of_le hε_pos hle,
                  ramp_eq_one_of_le hε_pos (le_trans hle (ha_mono k))])
              have hs_lt : s < a (k + 1) + ε := by
                by_contra hge; push Not at hge
                exact hw0 (by linarith [ramp_eq_zero_of_le (t := a (k + 1)) (s := s) hε_pos hge,
                  ramp_eq_zero_of_le (t := a k) (s := s) hε_pos (by linarith [ha_mono k])])
              have hdist : dist s (a (k + 1)) < η := by
                rw [Real.dist_eq, abs_lt]; constructor <;> linarith [ha_step k]
              have hf_close : |f s - f (a (k + 1))| < δ := by
                simpa only [Real.dist_eq] using hη_prop s ⟨by linarith [hsIcc.1], by linarith [hsIcc.2]⟩
                  (a (k + 1)) (ha_in (k + 1) hk_lt) hdist
              exact mul_le_mul_of_nonneg_right hf_close.le hw_nn
      _ = δ := by rw [← Finset.mul_sum, hsum_one, mul_one]
  -- Part 2: Compare ∫ f dμ with the same Riemann sum rSum
  have hint_diff : |∫ t, f t ∂μ - rSum| ≤ δ * m := by
    have hIcc_sub : Set.Icc (-M) M ⊆ Set.Ioc (a 0) (a N) := fun s hs => by
      rw [ha0, haN]; exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hres_eq : μ.restrict (Set.Ioc (a 0) (a N)) = μ :=
      Measure.restrict_eq_self_of_ae_mem (by
        rw [ae_iff]; exact nonpos_iff_eq_zero.mp (le_trans (measure_mono (Set.compl_subset_compl.mpr hIcc_sub)) (le_of_eq hμ_supp)))
    have hpart_union : ∀ n : ℕ, Set.Ioc (a 0) (a n) = ⋃ k ∈ Finset.range n, Set.Ioc (a k) (a (k + 1)) := by
      intro n; induction n with
      | zero => simp
      | succ n ih =>
        rw [Finset.range_add_one, Finset.set_biUnion_insert, Set.union_comm, ← ih]
        exact (Set.Ioc_union_Ioc_eq_Ioc (by dsimp only [a]; linarith [mul_nonneg (Nat.cast_nonneg n) hh_pos.le])
          (ha_mono n)).symm
    have hpair : Set.PairwiseDisjoint (Finset.range N : Set ℕ) (fun k => Set.Ioc (a k) (a (k + 1))) := by
      intro i _ j _ hij
      rw [Function.onFun, Set.disjoint_left]; intro s hsi hsj
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · have : ((i + 1 : ℕ) : ℝ) ≤ (j : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
        dsimp only [a] at hsi hsj; nlinarith [hsi.2, hsj.1]
      · have : ((j + 1 : ℕ) : ℝ) ≤ (i : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hgt
        dsimp only [a] at hsi hsj; nlinarith [hsj.2, hsi.1]
    have hint_sum : ∫ t, f t ∂μ = ∑ k ∈ Finset.range N, ∫ t in Set.Ioc (a k) (a (k + 1)), f t ∂μ := by
      conv_lhs => rw [← hres_eq]
      rw [hpart_union N]
      exact MeasureTheory.integral_biUnion_finset (Finset.range N) (fun _ _ => measurableSet_Ioc) hpair
        (fun _ _ => (hf.continuousOn.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self)
    have hrSum_eq : rSum = ∑ k ∈ Finset.range N, ∫ _ in Set.Ioc (a k) (a (k + 1)), f (a (k + 1)) ∂μ :=
      Finset.sum_congr rfl fun k _ => by
        rw [setIntegral_const, smul_eq_mul, mul_comm, Measure.real]
        congr 1; change _ = ((vectorCDF σ ω ψ).measure (Set.Ioc (a k) (a (k + 1)))).toReal
        rw [(vectorCDF σ ω ψ).measure_Ioc, ENNReal.toReal_ofReal (sub_nonneg.mpr ((vectorCDF σ ω ψ).mono (ha_mono k)))]
    rw [hint_sum, hrSum_eq, ← Finset.sum_sub_distrib]
    calc |∑ k ∈ Finset.range N, ((∫ t in Set.Ioc (a k) (a (k + 1)), f t ∂μ) -
            ∫ _ in Set.Ioc (a k) (a (k + 1)), f (a (k + 1)) ∂μ)|
        ≤ ∑ k ∈ Finset.range N, |(∫ t in Set.Ioc (a k) (a (k + 1)), f t ∂μ) -
            ∫ _ in Set.Ioc (a k) (a (k + 1)), f (a (k + 1)) ∂μ| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ Finset.range N, δ * (μ (Set.Ioc (a k) (a (k + 1)))).toReal :=
          Finset.sum_le_sum fun k hk => by
            have hk_lt : k < N := Finset.mem_range.mp hk
            have hint1 : IntegrableOn f (Set.Ioc (a k) (a (k + 1))) μ :=
              (hf.continuousOn.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
            have hint2 : IntegrableOn (fun _ => f (a (k + 1))) (Set.Ioc (a k) (a (k + 1))) μ :=
              integrableOn_const (measure_ne_top μ _)
            rw [← integral_sub hint1 hint2]
            calc |∫ t in Set.Ioc (a k) (a (k + 1)), (f t - f (a (k + 1))) ∂μ|
                ≤ ∫ t in Set.Ioc (a k) (a (k + 1)), |f t - f (a (k + 1))| ∂μ := by
                  simpa only [Real.norm_eq_abs] using
                    MeasureTheory.norm_integral_le_integral_norm (f := fun t => f t - f (a (k + 1)))
              _ ≤ ∫ _ in Set.Ioc (a k) (a (k + 1)), δ ∂μ :=
                  setIntegral_mono_on (hint1.sub hint2).abs (integrableOn_const (measure_ne_top μ _))
                    measurableSet_Ioc fun s hs => by
                      have hdist : dist s (a (k + 1)) < η := by
                        rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hs.1, hs.2, ha_step k]
                      have hsk : s ∈ Set.Icc (-(M + 2)) (M + 2) :=
                        ⟨by linarith [(ha_in k hk_lt.le).1, hs.1], by linarith [(ha_in (k + 1) hk_lt).2, hs.2]⟩
                      have hf_lt : |f s - f (a (k + 1))| < δ := by
                        simpa only [Real.dist_eq] using hη_prop s hsk (a (k + 1)) (ha_in (k + 1) hk_lt) hdist
                      exact hf_lt.le
              _ = δ * (μ (Set.Ioc (a k) (a (k + 1)))).toReal := by
                  rw [setIntegral_const, smul_eq_mul, mul_comm, Measure.real]
      _ = δ * (μ (Set.Ioc (a 0) (a N))).toReal := by
          rw [← Finset.mul_sum, hpart_union N, measure_biUnion_finset hpair (fun _ _ => measurableSet_Ioc),
            ENNReal.toReal_sum (fun _ _ => measure_ne_top μ _)]
      _ ≤ δ * m := mul_le_mul_of_nonneg_left (ENNReal.toReal_le_of_le_ofReal hm
          ((measure_mono (Set.subset_univ _)).trans_eq (vectorMeasure_univ σ ω ψ))) hδ.le
  have htri := abs_sub (∫ t, f t ∂μ - rSum) (vectorState σ ω ψ f - rSum)
  rw [show (∫ t, f t ∂μ - rSum) - (vectorState σ ω ψ f - rSum) = ∫ t, f t ∂μ - vectorState σ ω ψ f by ring] at htri
  linarith

/-- The same for continuous complex functions. -/
theorem integral_vectorMeasure_complex (σ : ℝ) (ω : Config3D) (ψ : Hilb3D) {g : ℝ → ℂ}
    (hg : Continuous g) : ∫ t, g t ∂(vectorMeasure σ ω ψ) = ⟪ψ, cfcC g (ham3D σ ω) ψ⟫_ℂ := by
  have hi : Integrable g (vectorMeasure σ ω ψ) := by
    obtain ⟨C, hC⟩ := (isCompact_Icc (a := -(6 + |σ|)) (b := 6 + |σ|)).exists_bound_of_continuousOn
      hg.continuousOn
    exact Integrable.of_bound hg.aestronglyMeasurable C
      ((measure_eq_zero_iff_ae_notMem.1 (vectorMeasure_compl_Icc_eq_zero σ ω ψ)).mono fun t ht =>
        hC t (not_not.1 ht))
  have hre : (∫ t, g t ∂(vectorMeasure σ ω ψ)).re =
      (⟪ψ, cfc (fun t => (g t).re) (ham3D σ ω) ψ⟫_ℂ).re := by
    rw [← integral_vectorMeasure σ ω ψ (f := fun t => (g t).re) (Complex.continuous_re.comp hg)]
    exact (Complex.reCLM.integral_comp_comm hi).symm
  have him : (∫ t, g t ∂(vectorMeasure σ ω ψ)).im =
      (⟪ψ, cfc (fun t => (g t).im) (ham3D σ ω) ψ⟫_ℂ).re := by
    rw [← integral_vectorMeasure σ ω ψ (f := fun t => (g t).im) (Complex.continuous_im.comp hg)]
    exact (Complex.imCLM.integral_comp_comm hi).symm
  have happ : cfcC g (ham3D σ ω) ψ = cfc (fun t => (g t).re) (ham3D σ ω) ψ +
      Complex.I • cfc (fun t => (g t).im) (ham3D σ ω) ψ := rfl
  apply Complex.ext
  · rw [hre, happ, inner_add_right, inner_smul_right, Complex.add_re, Complex.mul_re,
      Complex.I_re, Complex.I_im, inner_cfc_im_eq_zero]; ring
  · rw [him, happ, inner_add_right, inner_smul_right, Complex.add_im, Complex.mul_im,
      Complex.I_re, Complex.I_im, inner_cfc_im_eq_zero]; ring

/-- **`∫ (t - z)⁻¹ dμ_ψ(t) = ⟪ψ, (H - z)⁻¹ ψ⟫`** for `Im z > 0`; `resolvent3D σ ω z` is the two-sided
inverse of `H - z` by `ham3D_sub_smul_mul_resolvent3D` and `resolvent3D_mul_ham3D_sub_smul`. -/
theorem integral_inv_sub_vectorMeasure (σ : ℝ) (ω : Config3D) (ψ : Hilb3D) {z : ℂ} (hz : 0 < z.im) :
    ∫ t : ℝ, ((t : ℂ) - z)⁻¹ ∂(vectorMeasure σ ω ψ) = ⟪ψ, resolvent3D σ ω z ψ⟫_ℂ :=
  integral_vectorMeasure_complex σ ω ψ
    ((Complex.continuous_ofReal.sub continuous_const).inv₀ fun t h => by
      have h1 : -z.im = 0 := by simpa using congrArg Complex.im h
      linarith)

/-- The integrals of continuous functions determine the measure. -/
theorem vectorMeasure_unique (σ : ℝ) (ω : Config3D) (ψ : Hilb3D) {μ : Measure ℝ} [IsFiniteMeasure μ]
    (h : ∀ f : ℝ → ℝ, Continuous f → ∫ t, f t ∂μ = (⟪ψ, cfc f (ham3D σ ω) ψ⟫_ℂ).re) :
    μ = vectorMeasure σ ω ψ :=
  ext_of_forall_integral_eq_of_IsFiniteMeasure fun f => by
    rw [h f f.continuous, integral_vectorMeasure σ ω ψ f.continuous]

/-- **At a site vector it is the spectral measure `spectralMeasure σ ω x`** of the main theorem. -/
theorem vectorMeasure_siteBasis (σ : ℝ) (ω : Config3D) (x : Site3D) :
    vectorMeasure σ ω (siteBasis x) = spectralMeasure σ ω x :=
  (vectorMeasure_unique σ ω (siteBasis x) fun _ hf => integral_spectralMeasure_real σ ω x hf).symm

end

end Anderson3D.VectorSpectral
