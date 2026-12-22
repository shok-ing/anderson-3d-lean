import Anderson3D.MomTimeDef

/-!
# Smooth compactly supported functions have a Fourier representation of type `SRep`

* `sRep_of_contDiff`: a real `C^∞` function with compact support is the inverse Fourier
  transform `x ↦ ∫ g τ e^{iτx} dτ` of an integrable `g` with `(1 + |τ|)^6 ‖g τ‖` integrable.
* `exists_cutoff`: a smooth cutoff, equal to `1` on a compact `K ⊆ (c, d)`, with values in
  `[0, 1]` and topological support inside `(c, d)`.
-/

namespace Anderson3D.MomTime

open MeasureTheory
open scoped FourierTransform SchwartzMap ContDiff

noncomputable section

private lemma one_add_pow_six_le {a : ℝ} (ha : 0 ≤ a) : (1 + a) ^ 6 ≤ 2 ^ 6 * (1 + a ^ 6) := by
  rcases le_total a 1 with h | h
  · have h1 : (1 + a) ^ 6 ≤ 2 ^ 6 := pow_le_pow_left₀ (by positivity) (by linarith) 6
    have h2 : (0 : ℝ) ≤ a ^ 6 := pow_nonneg ha 6
    nlinarith
  · have h1 : (1 + a) ^ 6 ≤ (2 * a) ^ 6 := pow_le_pow_left₀ (by positivity) (by linarith) 6
    rw [mul_pow] at h1
    nlinarith

private lemma schwartz_weight (h : 𝓢(ℝ, ℂ)) :
    Integrable (fun v : ℝ => (1 + |v|) ^ 6 * ‖h v‖) := by
  have h0 := h.integrable_pow_mul volume 0
  have h6 := h.integrable_pow_mul volume 6
  have hc : Continuous fun v : ℝ => (1 + |v|) ^ 6 * ‖h v‖ := by
    have := h.continuous
    fun_prop
  refine ((h0.add h6).const_mul (2 ^ 6)).mono' hc.aestronglyMeasurable ?_
  refine Filter.Eventually.of_forall (fun v => ?_)
  have hn : 0 ≤ (1 + |v|) ^ 6 * ‖h v‖ := by positivity
  rw [Real.norm_of_nonneg hn]
  have hle := one_add_pow_six_le (abs_nonneg v)
  have hh : 0 ≤ ‖h v‖ := norm_nonneg _
  calc (1 + |v|) ^ 6 * ‖h v‖ ≤ 2 ^ 6 * (1 + |v| ^ 6) * ‖h v‖ :=
        mul_le_mul_of_nonneg_right hle hh
    _ = 2 ^ 6 * (‖v‖ ^ 0 * ‖h v‖ + ‖v‖ ^ 6 * ‖h v‖) := by
        rw [Real.norm_eq_abs]
        ring

theorem sRep_of_contDiff {F : ℝ → ℝ} (hF : ContDiff ℝ (⊤ : ℕ∞) F) (hc : HasCompactSupport F) :
    ∃ g : ℝ → ℂ, SRep (fun x => (F x : ℂ)) g := by
  have hFc : ContDiff ℝ ∞ (fun x => (F x : ℂ)) := Complex.ofRealCLM.contDiff.comp hF
  have hcc : HasCompactSupport (fun x => (F x : ℂ)) :=
    hc.comp_left (g := Complex.ofReal) Complex.ofReal_zero
  obtain ⟨S, hSx⟩ : ∃ S : 𝓢(ℝ, ℂ), ∀ x, S x = (F x : ℂ) :=
    ⟨hcc.toSchwartzMap hFc, fun _ => rfl⟩
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  have hpi1 : (1 : ℝ) ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
  refine ⟨fun τ => (2 * Real.pi)⁻¹ • (𝓕 S) (τ / (2 * Real.pi)), ?_, ?_, ?_⟩
  · exact ((𝓕 S).integrable.comp_div hpi.ne').smul (2 * Real.pi)⁻¹
  · have hcont : Continuous fun τ : ℝ =>
        (1 + |τ|) ^ 6 * ‖(2 * Real.pi)⁻¹ • (𝓕 S) (τ / (2 * Real.pi))‖ := by
      have := (𝓕 S).continuous
      fun_prop
    refine (((schwartz_weight (𝓕 S)).comp_div hpi.ne').const_mul
      ((2 * Real.pi) ^ 6 * (2 * Real.pi)⁻¹)).mono' hcont.aestronglyMeasurable ?_
    refine Filter.Eventually.of_forall (fun τ => ?_)
    have hn : 0 ≤ (1 + |τ|) ^ 6 * ‖(2 * Real.pi)⁻¹ • (𝓕 S) (τ / (2 * Real.pi))‖ := by
      positivity
    rw [Real.norm_of_nonneg hn, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hpi.le)]
    have habs : |τ / (2 * Real.pi)| = |τ| / (2 * Real.pi) := by
      rw [abs_div, abs_of_pos hpi]
    have hle : 1 + |τ| ≤ 2 * Real.pi * (1 + |τ / (2 * Real.pi)|) := by
      rw [habs, mul_add, mul_div_cancel₀ _ hpi.ne']
      linarith
    have hle6 : (1 + |τ|) ^ 6 ≤ (2 * Real.pi) ^ 6 * (1 + |τ / (2 * Real.pi)|) ^ 6 := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by positivity) hle 6
    have h0 : 0 ≤ (2 * Real.pi)⁻¹ * ‖(𝓕 S) (τ / (2 * Real.pi))‖ := by positivity
    calc (1 + |τ|) ^ 6 * ((2 * Real.pi)⁻¹ * ‖(𝓕 S) (τ / (2 * Real.pi))‖)
        ≤ (2 * Real.pi) ^ 6 * (1 + |τ / (2 * Real.pi)|) ^ 6 *
            ((2 * Real.pi)⁻¹ * ‖(𝓕 S) (τ / (2 * Real.pi))‖) :=
          mul_le_mul_of_nonneg_right hle6 h0
      _ = (2 * Real.pi) ^ 6 * (2 * Real.pi)⁻¹ *
            ((1 + |τ / (2 * Real.pi)|) ^ 6 * ‖(𝓕 S) (τ / (2 * Real.pi))‖) := by ring
  · intro x
    show (F x : ℂ) = _
    have hinv : (𝓕⁻ (𝓕 S : 𝓢(ℝ, ℂ)) : 𝓢(ℝ, ℂ)) = S :=
      FourierTransform.fourierInv_fourier_eq (E := 𝓢(ℝ, ℂ)) (F := 𝓢(ℝ, ℂ)) S
    have e1 : (F x : ℂ) = ∫ v : ℝ,
        Complex.exp (↑(-2 * Real.pi * v * -x) * Complex.I) • (𝓕 S) v := by
      rw [← hSx x]
      conv_lhs => rw [← hinv]
      rw [SchwartzMap.fourierInv_coe,
        Real.fourierInv_eq_fourier_neg, Real.fourier_real_eq_integral_exp_smul]
    let K : ℝ → ℂ := fun v =>
      (2 * Real.pi)⁻¹ • ((𝓕 S) v * Complex.exp (Complex.I * (((2 * Real.pi * v) * x : ℝ) : ℂ)))
    have hK : (fun τ : ℝ => (2 * Real.pi)⁻¹ • (𝓕 S) (τ / (2 * Real.pi)) *
        Complex.exp (Complex.I * ((τ * x : ℝ) : ℂ))) = fun τ => K (τ / (2 * Real.pi)) := by
      funext τ
      have e : 2 * Real.pi * (τ / (2 * Real.pi)) = τ := by field_simp
      simp only [K, e, smul_mul_assoc]
    rw [hK, Measure.integral_comp_div, integral_smul, abs_of_pos hpi, smul_smul,
      mul_inv_cancel₀ hpi.ne', one_smul, e1]
    congr 1
    funext v
    rw [smul_eq_mul, mul_comm]
    congr 2
    push_cast
    ring

theorem exists_cutoff {K : Set ℝ} {c d : ℝ} (hK : IsCompact K) (hKs : K ⊆ Set.Ioo c d) :
    ∃ G : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) G ∧ HasCompactSupport G ∧ tsupport G ⊆ Set.Ioo c d ∧
      (∀ x ∈ K, G x = 1) ∧ ∀ x, 0 ≤ G x ∧ G x ≤ 1 := by
  rcases K.eq_empty_or_nonempty with hE | hne
  · refine ⟨0, contDiff_zero_fun, HasCompactSupport.zero, by simp, by simp [hE], fun _ => by simp⟩
  · have ha : sInf K ∈ K := hK.sInf_mem hne
    have hb : sSup K ∈ K := hK.sSup_mem hne
    have hKab : ∀ x ∈ K, sInf K ≤ x ∧ x ≤ sSup K :=
      fun x hx => ⟨csInf_le hK.bddBelow hx, le_csSup hK.bddAbove hx⟩
    obtain ⟨hca, -⟩ := hKs ha
    obtain ⟨-, hbd⟩ := hKs hb
    have hab : sInf K ≤ sSup K := (hKab _ ha).2
    obtain ⟨ε, hε0, hεa, hεb⟩ :
        ∃ ε : ℝ, 0 < ε ∧ 3 * ε ≤ sInf K - c ∧ 3 * ε ≤ d - sSup K :=
      ⟨min (sInf K - c) (d - sSup K) / 3,
        div_pos (lt_min (by linarith) (by linarith)) (by norm_num),
        by linarith [min_le_left (sInf K - c) (d - sSup K)],
        by linarith [min_le_right (sInf K - c) (d - sSup K)]⟩
    let f : ContDiffBump ((sInf K + sSup K) / 2) :=
      { rIn := (sSup K - sInf K) / 2 + ε
        rOut := (sSup K - sInf K) / 2 + 2 * ε
        rIn_pos := by linarith
        rIn_lt_rOut := by linarith }
    have hrIn : f.rIn = (sSup K - sInf K) / 2 + ε := rfl
    have hrOut : f.rOut = (sSup K - sInf K) / 2 + 2 * ε := rfl
    refine ⟨(f : ℝ → ℝ), f.contDiff, f.hasCompactSupport, ?_, ?_,
      fun _ => ⟨f.nonneg, f.le_one⟩⟩
    · rw [f.tsupport_eq, Real.closedBall_eq_Icc, hrOut]
      intro y hy
      obtain ⟨h1, h2⟩ := hy
      exact ⟨by linarith, by linarith⟩
    · intro x hx
      apply f.one_of_mem_closedBall
      rw [Real.closedBall_eq_Icc, hrIn]
      obtain ⟨h1, h2⟩ := hKab x hx
      exact ⟨by linarith, by linarith⟩

end

end Anderson3D.MomTime
