import Anderson3D.DiffuIsoDef
import Anderson3D.DiffuIsoSym
import Anderson3D.CorollaryDos
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

/-!
# Diffusion, analytic part: isotropy before the time limit

`isotropy`: if the Abel profile holds with a measurable matrix `D(E)` whose quadratic form is nonnegative, then for
almost every energy of the window, with respect to the density of states measure `dosMeasure σ 0`, the quadratic form
of `D(E)` is `d(E) |ξ|²`, and the Abel profile holds with the scalar `d = isoD D`.

Proof. The law of the potential is invariant under signed permutations `S` of the axes, and at the source `e_0` the
profile at the moved potential and the frequency `ξ` is the profile at the potential itself and the frequency `Sᵀξ`,
for every `η > 0`. Both have a limit in first mean, so the two limits agree almost surely, for each test function.
Taking the mean, `1/(1 + ξ·Dξ/2) = 1/(1 + Sᵀξ·D Sᵀξ/2)` almost everywhere for `dosMeasure σ 0`. Finitely many `S` and `ξ`
give the claim. `ae_vm_of_dos` carries null sets of `dosMeasure σ 0` over to the spectral measures of all vectors.

Nothing about the spectral type is used, and only the true operator occurs.
-/

namespace Anderson3D.Diffu

open MeasureTheory Set Filter Topology Anderson3D Anderson3D.Operator Anderson3D.VectorSpectral ProbabilityTheory
open Anderson3D.Corollary
open scoped InnerProductSpace ENNReal

noncomputable section

variable {σ a b : ℝ}

/-- The density of states measure on the window. -/
def dosW (σ a b : ℝ) : Measure ℝ := (dosMeasure σ 0).restrict (Ioo a b)

/-! ### Null sets of the averaged measure -/

/-- A Borel null set of the averaged measure has no mass for the spectral measure of any vector, almost surely. -/
theorem vm_null_of_dos {N : Set ℝ} (hN : MeasurableSet N) (h0 : dosMeasure σ 0 N = 0) :
    ∀ᵐ ω ∂bernoulliMeasure3D, ∀ ψ : Hilb3D, vectorMeasure σ ω ψ N = 0 := by
  have h1 : ∀ x : Site3D, ∀ᵐ ω ∂bernoulliMeasure3D, spectralMeasure σ ω x N = 0 := fun x => by
    have h2 : dosMeasure σ x N = 0 := by rw [dosMeasure_eq]; exact h0
    rw [dosMeasure_apply σ x hN] at h2
    exact (lintegral_eq_zero_iff (Measure.measurable_measure.1 (measurable_spectralMeasure σ x) N hN)).1 h2
  filter_upwards [ae_all_iff.2 h1] with ω hω ψ
  have h3 : ∀ x, spectralProj σ ω hN (siteBasis x) = 0 := fun x => by
    have h4 := norm_spectralProj_sq σ ω hN (siteBasis x)
    rw [vectorMeasure_siteBasis, measureReal_def, hω x, ENNReal.toReal_zero] at h4
    exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h4)
  have h5 : spectralProj σ ω hN ψ = 0 := by
    have h6 := (hasSum_site ψ).mapL (spectralProj σ ω hN)
    simp only [map_smul, h3, smul_zero] at h6
    exact h6.unique hasSum_zero
  have h7 := norm_spectralProj_sq σ ω hN ψ
  rw [h5, norm_zero, zero_pow two_ne_zero] at h7
  exact (measureReal_eq_zero_iff).1 h7.symm

/-- What holds almost everywhere in the window for the averaged measure holds there, almost surely, almost everywhere
for the spectral measure of every vector. -/
theorem ae_vm_of_dos {p : ℝ → Prop} (h : ∀ᵐ E ∂(dosW σ a b), p E) :
    ∀ᵐ ω ∂bernoulliMeasure3D, ∀ ψ : Hilb3D, ∀ᵐ E ∂(vectorMeasure σ ω ψ), E ∈ Ioo a b → p E := by
  rw [dosW, ae_restrict_iff' measurableSet_Ioo] at h
  obtain ⟨N, h1, h2, h3⟩ := exists_measurable_superset_of_null (ae_iff.1 h)
  filter_upwards [vm_null_of_dos h2 h3] with ω hω ψ
  exact ae_iff.2 (measure_mono_null h1 (hω ψ))

/-- Changing the coefficient on a null set of the averaged measure changes nothing. -/
theorem AbelAt.congr {Q₁ Q₂ : ℝ → (Fin 3 → ℝ) → ℝ} {v : Hilb3D} {ξ : Fin 3 → ℝ} {f : ℝ → ℝ} {l : Filter ℝ}
    (hs : tsupport f ⊆ Ioo a b) (h : ∀ᵐ E ∂(dosW σ a b), Q₁ E ξ = Q₂ E ξ) (hA : AbelAt σ Q₁ v ξ f l) :
    AbelAt σ Q₂ v ξ f l := by
  unfold AbelAt at hA ⊢
  refine Tendsto.congr (fun η => lintegral_congr_ae ?_) hA
  filter_upwards [ae_vm_of_dos h] with ω hω
  have e : ∫ E, f E / (1 + Q₁ E ξ / 2) ∂(vectorMeasure σ ω v) = ∫ E, f E / (1 + Q₂ E ξ / 2) ∂(vectorMeasure σ ω v) := by
    refine integral_congr_ae ?_
    filter_upwards [hω v] with E hE
    by_cases hi : E ∈ Ioo a b
    · simp only [hE hi]
    · have : f E = 0 := by
        by_contra h0
        exact hi (hs (subset_tsupport f h0))
      simp only [this, zero_div]
  simp only [e]

/-! ### Measurability and the mean -/

lemma meas_profile {f : ℝ → ℝ} (hf : Continuous f) (φ : Hilb3D) (p : Fin 3 → ℝ) {η : ℝ} (hη : 0 < η) :
    Measurable fun ω => ∫ E, (f E : ℂ) * ((η : ℂ) * resPhase σ ω φ p E η) := by
  have h1 : Continuous fun q : Config3D × ℝ => resolvent3D σ q.1 (q.2 + η * Complex.I) φ := by
    have h2 : Continuous fun q : Config3D × ℝ => (q.2, q.1, φ) := by fun_prop
    have h := Continuous.comp (cont_resolvent (σ := σ) hη) h2
    simp only [Function.comp_def] at h
    exact h
  have h3 : Continuous fun q : Config3D × ℝ => resPhase σ q.1 φ p q.2 η := h1.inner ((phase p).continuous.comp h1)
  have h4 : Continuous fun q : Config3D × ℝ => (f q.2 : ℂ) * ((η : ℂ) * resPhase σ q.1 φ p q.2 η) :=
    (Complex.continuous_ofReal.comp (hf.comp continuous_snd)).mul (continuous_const.mul h3)
  exact (h4.measurable.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable

lemma meas_vmInt {g : ℝ → ℝ} (hg : Measurable g) (φ : Hilb3D) :
    Measurable fun ω => ∫ E, g E ∂(vectorMeasure σ ω φ) := by
  have h := meas_specInt (σ := σ) (φ := fun _ => φ) measurable_const (C := ‖φ‖) (fun _ => le_rfl) (Y := Unit)
    (f := fun z => g z.2) (hg.comp measurable_snd)
  have h2 : Measurable fun ω : Config3D => (ω, ()) := measurable_id.prodMk measurable_const
  have h3 := Measurable.comp h h2
  simp only [Function.comp_def] at h3
  exact h3

/-- Integrals for the averaged measure are means. -/
lemma integral_dos {g : ℝ → ℝ} (hg : Measurable g) {C : ℝ} (hC : ∀ E, |g E| ≤ C) :
    ∫ E, g E ∂(dosMeasure σ 0) = ∫ ω, ∫ E, g E ∂(vectorMeasure σ ω (siteBasis 0)) ∂bernoulliMeasure3D := by
  have hk : dosMeasure σ 0 = (specK σ (fun _ => siteBasis 0) measurable_const ∘ₖ
      Kernel.const Unit bernoulliMeasure3D) () := by
    rw [Kernel.comp_apply, Kernel.const_apply, dosMeasure]
    refine congrArg (Measure.bind bernoulliMeasure3D) (funext fun ω => ?_)
    exact (vectorMeasure_siteBasis σ ω 0).symm
  have hi : Integrable g (dosMeasure σ 0) := Integrable.of_bound hg.aestronglyMeasurable C (Eventually.of_forall hC)
  rw [hk] at hi ⊢
  rw [Kernel.integral_comp hi, Kernel.const_apply]
  rfl

/-! ### The two limits agree -/

/-- For one test function the limits at `ξ` and at `Sᵀξ` agree almost surely. The limits may be taken along any
filter `l`. -/
theorem limits_agree {Q : ℝ → (Fin 3 → ℝ) → ℝ} (hQ : ∀ ξ, Measurable fun E => Q E ξ) {l : Filter ℝ} [l.NeBot]
    (hl : l ≤ 𝓝[>] 0) (π : Equiv.Perm (Fin 3)) (s : Fin 3 → ℤˣ) (ξ : Fin 3 → ℝ) {f : ℝ → ℝ} (hf : Continuous f)
    (h1 : AbelAt σ Q (siteBasis 0) ξ f l) (h2 : AbelAt σ Q (siteBasis 0) (spT π s ξ) f l) :
    ∀ᵐ ω ∂bernoulliMeasure3D, ∫ E, f E / (1 + Q E ξ / 2) ∂(vectorMeasure σ ω (siteBasis 0)) =
      ∫ E, f E / (1 + Q E (spT π s ξ) / 2) ∂(vectorMeasure σ ω (siteBasis 0)) := by
  set T := relabC (spE π s) with hT
  set A : ℝ → (Fin 3 → ℝ) → Config3D → ℂ := fun η ζ ω =>
    ∫ E, (f E : ℂ) * ((η : ℂ) * resPhase σ ω (siteBasis 0) (√η • ζ) E η) with hA
  set B : (Fin 3 → ℝ) → Config3D → ℂ := fun ζ ω =>
    ((Real.pi * ∫ E, f E / (1 + Q E ζ / 2) ∂(vectorMeasure σ ω (siteBasis 0)) : ℝ) : ℂ) with hB
  have hBm : ∀ ζ, Measurable (B ζ) := fun ζ =>
    Complex.measurable_ofReal.comp ((meas_vmInt (hf.measurable.div (((hQ ζ).div_const 2).const_add 1)) _).const_mul _)
  have hBT : ∀ ζ ω, B ζ (T ω) = B ζ ω := fun ζ ω => by
    have h := vectorMeasure_relab (σ := σ) (hop_spE π s) ω (siteBasis 0)
    rw [relab_spE_site0] at h
    simp only [hB, hT, h]
  have hAT : ∀ η, 0 < η → ∀ ω, A η ξ (T ω) = A η (spT π s ξ) ω := fun η hη ω => by
    have h : ∀ E, resPhase σ (T ω) (siteBasis 0) (√η • ξ) E η = resPhase σ ω (siteBasis 0) (√η • spT π s ξ) E η :=
      fun E => by
        have h3 := resPhase_spE (σ := σ) π s ω (siteBasis 0) (√η • ξ) E hη.ne'
        rwa [relab_spE_site0, spT_smul] at h3
    simp only [hA, h]
  have hle : ∀ᶠ η in l, ∫⁻ ω, ‖B ξ ω - B (spT π s ξ) ω‖ₑ ∂bernoulliMeasure3D ≤
      (∫⁻ ω, ‖A η ξ ω - B ξ ω‖ₑ ∂bernoulliMeasure3D) +
        ∫⁻ ω, ‖A η (spT π s ξ) ω - B (spT π s ξ) ω‖ₑ ∂bernoulliMeasure3D := by
    have hpos : ∀ᶠ η : ℝ in l, 0 < η := hl self_mem_nhdsWithin
    filter_upwards [hpos] with η hη
    rw [← lintegral_relabC (spE π s) fun ω => ‖A η ξ ω - B ξ ω‖ₑ]
    have e : ∀ ω, ‖A η ξ (relabC (spE π s) ω) - B ξ (relabC (spE π s) ω)‖ₑ = ‖A η (spT π s ξ) ω - B ξ ω‖ₑ := fun ω => by
      rw [← hT, hAT η hη, hBT]
    simp only [e]
    have hm1 : Measurable fun ω => ‖A η (spT π s ξ) ω - B ξ ω‖ₑ :=
      ((meas_profile hf (siteBasis 0) (√η • spT π s ξ) hη).sub (hBm ξ)).enorm
    rw [← lintegral_add_left hm1]
    refine lintegral_mono fun ω => ?_
    have h3 : B ξ ω - B (spT π s ξ) ω = -(A η (spT π s ξ) ω - B ξ ω) + (A η (spT π s ξ) ω - B (spT π s ξ) ω) := by ring
    rw [h3]
    exact (enorm_add_le _ _).trans (by rw [enorm_neg])
  have h3 : Tendsto (fun η => (∫⁻ ω, ‖A η ξ ω - B ξ ω‖ₑ ∂bernoulliMeasure3D) +
      ∫⁻ ω, ‖A η (spT π s ξ) ω - B (spT π s ξ) ω‖ₑ ∂bernoulliMeasure3D) l (𝓝 0) := by
    have := Tendsto.add h1 h2
    rwa [add_zero] at this
  have h4 : ∫⁻ ω, ‖B ξ ω - B (spT π s ξ) ω‖ₑ ∂bernoulliMeasure3D = 0 := le_antisymm (ge_of_tendsto h3 hle) zero_le
  have hm2 : Measurable fun ω => ‖B ξ ω - B (spT π s ξ) ω‖ₑ := ((hBm _).sub (hBm _)).enorm
  rw [lintegral_eq_zero_iff hm2] at h4
  filter_upwards [h4] with ω hω
  have h5 : B ξ ω = B (spT π s ξ) ω := sub_eq_zero.1 (enorm_eq_zero.1 hω)
  exact mul_left_cancel₀ Real.pi_ne_zero (Complex.ofReal_injective h5)

/-- **Invariance of the coefficient** under one signed permutation, almost everywhere for the averaged measure. -/
theorem coef_invariant {Q : ℝ → (Fin 3 → ℝ) → ℝ} (hQ : ∀ ξ, Measurable fun E => Q E ξ) (h0 : ∀ E ξ, 0 ≤ Q E ξ)
    {l : Filter ℝ} [l.NeBot] (hl : l ≤ 𝓝[>] 0)
    (hA : ∀ ξ : Fin 3 → ℝ, ∀ f : ℝ → ℝ, Continuous f → HasCompactSupport f → tsupport f ⊆ Ioo a b →
      AbelAt σ Q (siteBasis 0) ξ f l) (π : Equiv.Perm (Fin 3)) (s : Fin 3 → ℤˣ) (ξ : Fin 3 → ℝ) :
    ∀ᵐ E ∂(dosW σ a b), Q E ξ = Q E (spT π s ξ) := by
  have hpos : ∀ E ζ, 0 < 1 + Q E ζ / 2 := fun E ζ => by have := h0 E ζ; positivity
  have hm : ∀ ζ, Measurable fun E => (1 + Q E ζ / 2)⁻¹ := fun ζ => (((hQ ζ).div_const 2).const_add 1).inv
  have h1 : ∀ E ζ, |(1 + Q E ζ / 2)⁻¹| ≤ 1 := fun E ζ => by
    rw [abs_of_pos (inv_pos.2 (hpos E ζ))]
    exact inv_le_one_of_one_le₀ (by have := h0 E ζ; linarith)
  have hi : ∀ ζ, Integrable (fun E => (1 + Q E ζ / 2)⁻¹) (dosMeasure σ 0) := fun ζ =>
    Integrable.of_bound (hm ζ).aestronglyMeasurable 1 (Eventually.of_forall fun E => h1 E ζ)
  rw [dosW, ae_restrict_iff' measurableSet_Ioo]
  have key := isOpen_Ioo.ae_eq_zero_of_integral_contDiff_smul_eq_zero (U := Ioo a b) (μ := dosMeasure σ 0)
    (f := fun E => (1 + Q E ξ / 2)⁻¹ - (1 + Q E (spT π s ξ) / 2)⁻¹)
    (((hi _).sub (hi _)).locallyIntegrable.locallyIntegrableOn _) fun g hg hc hs => ?_
  · filter_upwards [key] with E hE hE2
    have h2 := inv_injective (sub_eq_zero.1 (hE hE2))
    linarith
  · obtain ⟨C, hC⟩ := hc.exists_bound_of_continuous hg.continuous
    have hd : ∀ ζ, Measurable fun E => g E / (1 + Q E ζ / 2) := fun ζ =>
      hg.continuous.measurable.div (((hQ ζ).div_const 2).const_add 1)
    have hdC : ∀ ζ E, |g E / (1 + Q E ζ / 2)| ≤ C := fun ζ E => by
      rw [div_eq_mul_inv, abs_mul]
      calc |g E| * |(1 + Q E ζ / 2)⁻¹| ≤ C * 1 :=
            mul_le_mul (hC E) (h1 E ζ) (abs_nonneg _) ((norm_nonneg _).trans (hC E))
        _ = C := mul_one C
    have hdi : ∀ ζ, Integrable (fun E => g E / (1 + Q E ζ / 2)) (dosMeasure σ 0) := fun ζ =>
      Integrable.of_bound (hd ζ).aestronglyMeasurable C (Eventually.of_forall (hdC ζ))
    have e : ∀ E, g E • ((1 + Q E ξ / 2)⁻¹ - (1 + Q E (spT π s ξ) / 2)⁻¹) =
        g E / (1 + Q E ξ / 2) - g E / (1 + Q E (spT π s ξ) / 2) := fun E => by
      simp only [smul_eq_mul, mul_sub, div_eq_mul_inv]
    simp only [e]
    rw [integral_sub (hdi _) (hdi _), integral_dos (hd _) (hdC _), integral_dos (hd _) (hdC _), sub_eq_zero]
    exact integral_congr_ae (limits_agree hQ hl π s ξ hg.continuous (hA ξ g hg.continuous hc hs)
      (hA _ g hg.continuous hc hs))

/-! ### Forms invariant under signed permutations -/

/-- Six instances of invariance make the form a multiple of `|ξ|²`. -/
lemma quad_scalar {M : Matrix (Fin 3) (Fin 3) ℝ}
    (h01 : quad M ![1, 1, 0] = quad M (spT 1 ![-1, 1, 1] ![1, 1, 0]))
    (h02 : quad M ![1, 0, 1] = quad M (spT 1 ![-1, 1, 1] ![1, 0, 1]))
    (h12 : quad M ![0, 1, 1] = quad M (spT 1 ![1, -1, 1] ![0, 1, 1]))
    (h1 : quad M ![1, 0, 0] = quad M (spT (Equiv.swap 0 1) 1 ![1, 0, 0]))
    (h2 : quad M ![1, 0, 0] = quad M (spT (Equiv.swap 0 2) 1 ![1, 0, 0])) :
    M 1 1 = M 0 0 ∧ M 2 2 = M 0 0 ∧ M 0 1 + M 1 0 = 0 ∧ M 0 2 + M 2 0 = 0 ∧ M 1 2 + M 2 1 = 0 := by
  have h1s : (1 : Equiv.Perm (Fin 3)).symm = 1 := rfl
  have e1 : spT 1 ![-1, 1, 1] ![1, 1, 0] = ![-1, 1, 0] := by funext j; fin_cases j <;> simp [spT, h1s]
  have e2 : spT 1 ![-1, 1, 1] ![1, 0, 1] = ![-1, 0, 1] := by funext j; fin_cases j <;> simp [spT, h1s]
  have e3 : spT 1 ![1, -1, 1] ![0, 1, 1] = ![0, -1, 1] := by funext j; fin_cases j <;> simp [spT, h1s]
  have e4 : spT (Equiv.swap 0 1) 1 ![1, 0, 0] = ![0, 1, 0] := by
    funext j; fin_cases j <;> simp [spT, Equiv.swap_apply_def]
  have e5 : spT (Equiv.swap 0 2) 1 ![1, 0, 0] = ![0, 0, 1] := by
    funext j; fin_cases j <;> simp [spT, Equiv.swap_apply_def]
  rw [e1] at h01; rw [e2] at h02; rw [e3] at h12; rw [e4] at h1; rw [e5] at h2
  simp only [quad_eq, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h01 h02 h12 h1 h2
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> linarith

lemma quad_of_entries {M : Matrix (Fin 3) (Fin 3) ℝ}
    (h : M 1 1 = M 0 0 ∧ M 2 2 = M 0 0 ∧ M 0 1 + M 1 0 = 0 ∧ M 0 2 + M 2 0 = 0 ∧ M 1 2 + M 2 1 = 0) (ξ : Fin 3 → ℝ) :
    quad M ξ = M 0 0 * nsq ξ := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  simp only [quad_eq, nsq, Fin.sum_univ_three]
  linear_combination ξ 1 ^ 2 * h1 + ξ 2 ^ 2 * h2 + ξ 0 * ξ 1 * h3 + ξ 0 * ξ 2 * h4 + ξ 1 * ξ 2 * h5

/-! ### The scalar -/

/-- The scalar diffusion function of the matrix function `D`. -/
def isoD (D : ℝ → Matrix (Fin 3) (Fin 3) ℝ) (E : ℝ) : ℝ := max 0 (D E 0 0)

variable {D : ℝ → Matrix (Fin 3) (Fin 3) ℝ}

lemma isoD_nonneg (D : ℝ → Matrix (Fin 3) (Fin 3) ℝ) (E : ℝ) : 0 ≤ isoD D E := le_max_left _ _

lemma measurable_isoD (hm : Measurable fun E => D E 0 0) : Measurable (isoD D) := measurable_const.max hm

lemma quad_e0 (M : Matrix (Fin 3) (Fin 3) ℝ) : quad M ![1, 0, 0] = M 0 0 := by
  simp [quad_eq, Fin.sum_univ_three]

/-- **Positivity passes to the scalar**, for any measure on the energies. -/
theorem isoD_pos {ν : Measure ℝ} (h : ∀ᵐ E ∂ν, ∀ ξ : Fin 3 → ℝ, ξ ≠ 0 → 0 < quad (D E) ξ) : ∀ᵐ E ∂ν, 0 < isoD D E := by
  filter_upwards [h] with E hE
  have h1 := hE ![1, 0, 0] fun h0 => by simpa using congrFun h0 0
  rw [quad_e0] at h1
  exact lt_max_of_lt_right h1

/-- **Isotropy of the matrix.** Only the source `e_0` is used, and the limits may be taken along any filter `l`. -/
theorem isotropy_form (hm : ∀ i j, Measurable fun E => D E i j) (hp : ∀ᵐ E ∂(dosW σ a b), ∀ ξ, 0 ≤ quad (D E) ξ)
    {l : Filter ℝ} [l.NeBot] (hl : l ≤ 𝓝[>] 0)
    (hA : ∀ ξ : Fin 3 → ℝ, ∀ f : ℝ → ℝ, Continuous f → HasCompactSupport f → tsupport f ⊆ Ioo a b →
      AbelAt σ (fun E ξ => quad (D E) ξ) (siteBasis 0) ξ f l) :
    ∀ᵐ E ∂(dosW σ a b), ∀ ξ, quad (D E) ξ = isoD D E * nsq ξ := by
  have h1 := coef_invariant (σ := σ) (a := a) (b := b) (Q := fun E ξ => max 0 (quad (D E) ξ))
    (fun ξ => measurable_const.max (measurable_quad hm ξ)) (fun _ _ => le_max_left _ _) hl
    fun ξ f hf hc hs => (hA ξ f hf hc hs).congr hs (hp.mono fun E hE => (max_eq_right (hE ξ)).symm)
  have h2 : ∀ π s ξ, ∀ᵐ E ∂(dosW σ a b), quad (D E) ξ = quad (D E) (spT π s ξ) := fun π s ξ => by
    filter_upwards [h1 π s ξ, hp] with E h3 h4
    simpa only [max_eq_right (h4 _)] using h3
  filter_upwards [h2 1 ![-1, 1, 1] ![1, 1, 0], h2 1 ![-1, 1, 1] ![1, 0, 1], h2 1 ![1, -1, 1] ![0, 1, 1],
    h2 (Equiv.swap 0 1) 1 ![1, 0, 0], h2 (Equiv.swap 0 2) 1 ![1, 0, 0], hp] with E g1 g2 g3 g4 g5 g6 ξ
  have h3 : isoD D E = D E 0 0 := max_eq_right (by have g7 := g6 ![1, 0, 0]; rwa [quad_e0] at g7)
  rw [h3]
  exact quad_of_entries (quad_scalar g1 g2 g3 g4 g5) ξ

/-- **Isotropy.** A matrix Abel profile is a scalar one. The conclusions on `isoD D` are the inputs of
`packet_limit`. -/
theorem isotropy (hm : ∀ i j, Measurable fun E => D E i j) (hp : ∀ᵐ E ∂(dosW σ a b), ∀ ξ, 0 ≤ quad (D E) ξ)
    (hW : WeakAbelMat σ a b D) :
    (∀ E, 0 ≤ isoD D E) ∧ Measurable (isoD D) ∧ WeakAbel σ a b (isoD D) ∧
      ∀ᵐ E ∂(dosW σ a b), ∀ ξ, quad (D E) ξ = isoD D E * nsq ξ := by
  have h := isotropy_form hm hp le_rfl fun ξ f hf hc hs =>
    weakAbelMat_iff.1 hW _ (Submodule.subset_span (mem_range_self 0)) ξ f hf hc hs
  exact ⟨isoD_nonneg D, measurable_isoD (hm 0 0), weakAbel_iff.2 fun v hv ξ f hf hc hs =>
    (weakAbelMat_iff.1 hW v hv ξ f hf hc hs).congr hs (h.mono fun E hE => hE ξ), h⟩

/-- For a symmetric matrix function: `D(E) = isoD D E • 1`. -/
theorem isotropy_matrix (hm : ∀ i j, Measurable fun E => D E i j) (hp : ∀ᵐ E ∂(dosW σ a b), ∀ ξ, 0 ≤ quad (D E) ξ)
    (hsym : ∀ᵐ E ∂(dosW σ a b), (D E).IsSymm) (hW : WeakAbelMat σ a b D) :
    ∀ᵐ E ∂(dosW σ a b), D E = isoD D E • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
  filter_upwards [(isotropy hm hp hW).2.2.2, hsym] with E h1 h2
  have h3 : ∀ i j, D E i j + D E j i = isoD D E * (if i = j then 2 else 0) := fun i j => by
    have g : ∀ ξ, ∑ i, ∑ j, ξ i * (D E i j * ξ j) = isoD D E * nsq ξ := fun ξ => by rw [← quad_eq]; exact h1 ξ
    have g0 := g ![1, 0, 0]
    have g1 := g ![0, 1, 0]
    have g2 := g ![0, 0, 1]
    have g3 := g ![1, 1, 0]
    have g4 := g ![1, 0, 1]
    have g5 := g ![0, 1, 1]
    simp [nsq, Fin.sum_univ_three] at g0 g1 g2 g3 g4 g5
    fin_cases i <;> fin_cases j <;> simp <;> linarith
  ext i j
  have h4 : D E j i = D E i j := h2.apply i j
  have h5 := h3 i j
  rw [h4] at h5
  rw [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  split_ifs at h5 ⊢ <;> linarith

/-- The value on a null set of the averaged measure can be chosen freely, for instance to make the scalar positive
everywhere. -/
theorem WeakAbel.congr {d₁ d₂ : ℝ → ℝ} (h : ∀ᵐ E ∂(dosW σ a b), d₁ E = d₂ E) (hW : WeakAbel σ a b d₁) :
    WeakAbel σ a b d₂ := weakAbel_iff.2 fun v hv ξ f hf hc hs =>
  AbelAt.congr (Q₁ := fun E ξ => d₁ E * nsq ξ) hs (h.mono fun E hE => by simp only [hE]) (weakAbel_iff.1 hW v hv ξ f hf hc hs)

/-- **Isotropy with a scalar positive everywhere**, if the form is positive definite almost everywhere for the averaged
measure: off that set the value is `1`. -/
theorem isotropy_pos (hm : ∀ i j, Measurable fun E => D E i j)
    (hp : ∀ᵐ E ∂(dosW σ a b), ∀ ξ : Fin 3 → ℝ, ξ ≠ 0 → 0 < quad (D E) ξ) (hW : WeakAbelMat σ a b D) :
    ∃ d : ℝ → ℝ, (∀ E, 0 < d E) ∧ Measurable d ∧ WeakAbel σ a b d ∧
      ∀ᵐ E ∂(dosW σ a b), d E = isoD D E ∧ ∀ ξ, quad (D E) ξ = d E * nsq ξ := by
  have hp0 : ∀ᵐ E ∂(dosW σ a b), ∀ ξ, 0 ≤ quad (D E) ξ := hp.mono fun E hE ξ => by
    by_cases h : ξ = 0
    · simp [h, quad]
    · exact (hE ξ h).le
  obtain ⟨-, h2, h3, h4⟩ := isotropy hm hp0 hW
  have h5 : ∀ᵐ E ∂(dosW σ a b), (if 0 < isoD D E then isoD D E else 1) = isoD D E := by
    filter_upwards [isoD_pos hp] with E hE
    rw [ite_eq_left hE]
  refine ⟨fun E => if 0 < isoD D E then isoD D E else 1, fun E => ?_,
    Measurable.ite (measurableSet_lt measurable_const h2) h2 measurable_const,
    WeakAbel.congr (h5.mono fun E hE => hE.symm) h3, ?_⟩
  · dsimp only
    split_ifs with h
    · exact h
    · exact one_pos
  · filter_upwards [h5, h4] with E g1 g2
    exact ⟨g1, fun ξ => by rw [g1]; exact g2 ξ⟩

end

end Anderson3D.Diffu
