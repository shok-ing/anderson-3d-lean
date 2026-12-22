import Anderson3D.CorollaryTransfer
import Anderson3D.ManuscriptForm

/-!
# The spectrum of `ham3D` up to its two ends

`ae_full_spectrum_open_interval` gives spectral mass in every open subinterval of `[-6 + σ, 6 + σ]`. The symmetry
`U H(ω) U = -H(flip ω)`, `U ψ(x) = (-1)^(x₁ + x₂ + x₃) ψ(x)`, gives it in `[-6 - σ, 6 - σ]`.

* `vectorMeasure_flip`: `μ_ψ` for `ω` is the image of `μ_{Uψ}` for the flipped signs under `t ↦ -t`.
* `ae_mass`: for `0 < σ < 6`, almost surely every open subinterval of `[-6 - σ, 6 + σ]` has mass.
* `ae_spectrum_eq`: hence almost surely the spectrum is `[-6 - σ, 6 + σ]`.
-/

namespace Anderson3D.Corollary

open MeasureTheory Set Filter
open Anderson3D Anderson3D.Operator Anderson3D.VectorSpectral Anderson3D.Diffu
open scoped InnerProductSpace ENNReal

noncomputable section

lemma norm_par (x : Site3D) : ‖(par x : ℂ)‖ ≤ 1 := by rw [Complex.norm_real, Real.norm_eq_abs, abs_par]

/-- `(U ψ)(x) = (-1)^(x₁ + x₂ + x₃) ψ(x)`. -/
def stag : Op3D := diagOp3D (fun x => (par x : ℂ)) 1 zero_le_one norm_par

lemma stag_apply (ψ : Hilb3D) (x : Site3D) : stag ψ x = (par x : ℂ) * ψ x := rfl

lemma stag_stag (ψ : Hilb3D) : stag (stag ψ) = ψ := by
  ext x
  rw [stag_apply, stag_apply, ← mul_assoc, ← Complex.ofReal_mul, par_mul_self, Complex.ofReal_one, one_mul]

lemma norm_stag (ψ : Hilb3D) : ‖stag ψ‖ = ‖ψ‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  rw [norm_sq_eq_tsum, norm_sq_eq_tsum]
  refine tsum_congr fun x => ?_
  rw [stag_apply, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_par, one_mul]

lemma inner_stag (φ ψ : Hilb3D) : ⟪stag φ, stag ψ⟫_ℂ = ⟪φ, ψ⟫_ℂ := by
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  refine tsum_congr fun x => ?_
  rw [stag_apply, stag_apply, RCLike.inner_apply, RCLike.inner_apply, map_mul, Complex.conj_ofReal]
  have h : (par x : ℂ) * (par x : ℂ) = 1 := by rw [← Complex.ofReal_mul, par_mul_self, Complex.ofReal_one]
  linear_combination (ψ x * (starRingEnd ℂ) (φ x)) * h

variable {σ : ℝ}

/-- **`U H(ω) = -H(flip ω) U`.** -/
lemma stag_ham (ω : Config3D) (ψ : Hilb3D) : stag (ham3D σ ω ψ) = (-ham3D σ (flipC ω)) (stag ψ) := by
  ext x
  change _ = -((ham3D σ (flipC ω)) (stag ψ) x)
  rw [stag_apply, ham3D_apply, ham3D_apply]
  simp only [stag_apply, par_step, flipC, signVal_not, Complex.ofReal_neg, neg_mul, Finset.sum_neg_distrib,
    ← Finset.mul_sum]
  ring

lemma stag_poly (ω : Config3D) (P : Polynomial ℝ) (ψ : Hilb3D) :
    stag (Polynomial.aeval (ham3D σ ω) P ψ) = Polynomial.aeval (-ham3D σ (flipC ω)) P (stag ψ) := by
  induction P using Polynomial.induction_on' generalizing ψ with
  | add P Q hP hQ =>
    rw [map_add, map_add]
    exact (map_add stag _ _).trans (congrArg₂ _ (hP ψ) (hQ ψ))
  | monomial n a =>
    have h : ∀ ψ, stag (((ham3D σ ω) ^ n) ψ) = ((-ham3D σ (flipC ω)) ^ n) (stag ψ) := by
      induction n with
      | zero => intro ψ; rfl
      | succ n ih =>
        intro ψ
        rw [pow_succ', pow_succ']
        exact (stag_ham ω _).trans (congrArg _ (ih ψ))
    rw [Polynomial.aeval_monomial, Polynomial.aeval_monomial, ← Algebra.smul_def, ← Algebra.smul_def]
    have h2 : ∀ (A : Op3D) (φ : Hilb3D), (a • A) φ = (a : ℂ) • A φ := fun A φ => by
      change a • A φ = _
      exact (Complex.coe_smul a _).symm
    rw [h2, h2, map_smul, h ψ]

/-- `U f(H(ω)) = f(-·)(H(flip ω)) U`. -/
lemma stag_cfc (ω : Config3D) {f : ℝ → ℝ} (hf : Continuous f) (ψ : Hilb3D) :
    stag (cfc f (ham3D σ ω) ψ) = cfc (fun t => f (-t)) (ham3D σ (flipC ω)) (stag ψ) := by
  refine eq_of_forall_le (C := 2 * ‖ψ‖) (by positivity) fun ε hε => ?_
  obtain ⟨P, hP⟩ := exists_polynomial_near_of_continuousOn (-(6 + |σ|)) (6 + |σ|) f hf.continuousOn _ hε
  have h1 := norm_cfc_sub_poly_le σ hf P hε.le hP ω ψ
  have h2 := norm_cfc_sub_poly_le σ (f := fun t => f (-t)) (hf.comp continuous_neg) (P.comp (-Polynomial.X)) hε.le
    (fun t ht => by
      rw [Polynomial.eval_comp, Polynomial.eval_neg, Polynomial.eval_X]
      exact hP (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩) (flipC ω) (stag ψ)
  rw [Polynomial.aeval_comp, map_neg, Polynomial.aeval_X, ← stag_poly ω P ψ, norm_stag] at h2
  rw [← norm_stag, map_sub] at h1
  calc _ ≤ _ := norm_sub_le_norm_sub_add_norm_sub _ (stag (Polynomial.aeval (ham3D σ ω) P ψ)) _
    _ ≤ ε * ‖ψ‖ + ε * ‖ψ‖ := add_le_add h1 (by rw [norm_sub_rev]; exact h2)
    _ = _ := by ring

/-- **The symmetry for spectral measures.** -/
theorem vectorMeasure_flip (ω : Config3D) (ψ : Hilb3D) :
    vectorMeasure σ ω ψ = (vectorMeasure σ (flipC ω) (stag ψ)).map fun t => -t := by
  refine (vectorMeasure_unique σ ω ψ fun f hf => ?_).symm
  rw [integral_map measurable_neg.aemeasurable hf.aestronglyMeasurable,
    integral_vectorMeasure σ _ _ (f := fun t => f (-t)) (hf.comp continuous_neg), ← stag_cfc ω hf, inner_stag]

/-- If `1_B(H) ≠ 0`, some site vector has mass on `B`. -/
lemma exists_site_of_mass {ω : Config3D} {B : Set ℝ} (hB : MeasurableSet B) {ψ : Hilb3D}
    (h : vectorMeasure σ ω ψ B ≠ 0) : ∃ x : Site3D, 0 < spectralMeasure σ ω x B := by
  by_contra hn
  push Not at hn
  exact h (vectorMeasure_eq_zero σ ω hB (fun x => nonpos_iff_eq_zero.1 (hn x)) ψ)

/-- **Almost surely every open subinterval of `[-6 - σ, 6 + σ]` has spectral mass**, for `0 < σ < 6`. -/
theorem ae_mass (h0 : 0 < σ) (h6 : σ < 6) : ∀ᵐ ω ∂bernoulliMeasure3D, ∀ c d : ℝ, -6 - σ ≤ c → c < d → d ≤ 6 + σ →
    ∃ x : Site3D, 0 < spectralMeasure σ ω x (Ioo c d) := by
  have h1 := ae_full_spectrum_open_interval σ h0 h6
  filter_upwards [h1, measurePreserving_flip.quasiMeasurePreserving.ae h1] with ω k1 k2 c d hc hcd hd
  have low : ∀ d' : ℝ, c < d' → d' ≤ 6 - σ → ∃ x : Site3D, 0 < spectralMeasure σ ω x (Ioo c d') := by
    intro d' e1 e2
    obtain ⟨x, hx⟩ := k2 (-d') (-c) (by linarith) (by linarith) (by linarith)
    refine exists_site_of_mass measurableSet_Ioo (ψ := stag (siteBasis x)) ?_
    rw [vectorMeasure_flip, stag_stag, vectorMeasure_siteBasis, Measure.map_apply measurable_neg measurableSet_Ioo]
    have e : (fun t : ℝ => -t) ⁻¹' Ioo c d' = Ioo (-d') (-c) := by
      ext t; simp only [mem_preimage, mem_Ioo]; constructor <;> rintro ⟨g1, g2⟩ <;> constructor <;> linarith
    rw [e]; exact hx.ne'
  by_cases hcs : c < 6 - σ
  · obtain ⟨x, hx⟩ := low (min d (6 - σ)) (lt_min hcd hcs) (min_le_right _ _)
    exact ⟨x, hx.trans_le (measure_mono (Ioo_subset_Ioo_right (min_le_left _ _)))⟩
  · exact k1 c d (by linarith) hcd hd

/-- **Almost surely `spec H = [-6 - σ, 6 + σ]`**, for `0 < σ < 6`. -/
theorem ae_spectrum_eq (h0 : 0 < σ) (h6 : σ < 6) :
    ∀ᵐ ω ∂bernoulliMeasure3D, spectrum ℝ (ham3D σ ω) = Icc (-6 - σ) (6 + σ) := by
  filter_upwards [ae_mass h0 h6] with ω hω
  refine Subset.antisymm ?_ ?_
  · have h := spectrum_ham3D_subset σ ω
    rw [abs_of_pos h0, neg_add'] at h
    exact h
  · rw [← closure_Ioo (by linarith : (-6 - σ) ≠ 6 + σ)]
    exact closure_minimal (fun E hE => ManuscriptForm.mem_spectrum_of_mass hE hω) (spectrum.isClosed _)

end

end Anderson3D.Corollary
