import Anderson3D.MsdFinalTrace
import Anderson3D.MsdFinal
import Anderson3D.DiffuProfAlign

/-!
# Conductivity, tested with continuous functions of the energy

`kubo σ ℓ E η = π⁻¹ E ⟪e₀, v A v A e₀⟫` is the regularized conductivity at the energy `E` and the width `η > 0`, with the velocity
`v = i [H, ℓ·X]` and `A = Im R(E + iη)`. It is real and not negative (`kubo_eq`).

`conductivity_tested`: for every continuous `f` with compact support in the window,
`∫ f(E) kubo(E, η) dE → |ℓ|² ∫ f D dN` as `η → 0`, where `N` is the averaged spectral measure `dosMeasure σ 0`.

Here the energy is integrated against a fixed continuous function before the limit. Nothing is said for a single energy. Convergence in
`L¹(dE)` is in `MsdFinalL1`.

Hypotheses: the weak Abel limit, an upper bound for `D`, and `LatticeFourth`, the fourth moment of the resolvent on the lattice at
every small width. `LatticeFourth` is proved in `MsdLat` from the bound on the tori.
-/

namespace Anderson3D.Diffu

open MeasureTheory Set Filter Topology Anderson3D Anderson3D.Corollary Anderson3D.Operator Anderson3D.VectorSpectral
open scoped InnerProductSpace ENNReal

noncomputable section

attribute [local irreducible] vectorMeasure

variable {σ : ℝ}

/-- Scaled fourth moment of one column of the resolvent at `E + iη`. -/
def res4 (σ : ℝ) (η : ℝ) (ω : Config3D) (E : ℝ) : ℝ≥0∞ :=
  ∑' x : Site3D, ENNReal.ofReal (η * ‖resolvent3D σ ω (E + η * Complex.I) (siteBasis 0) x‖ ^ 2 * (η * siteSq x) ^ 2)

/-- **Hypothesis: fourth moment of the resolvent on the lattice**, for all small widths, integrated over the window. -/
def LatticeFourth (σ u v : ℝ) : Prop :=
  ∃ C s₀ : ℝ, 0 < s₀ ∧ ∀ s : ℝ, 0 < s → s ≤ s₀ → ∫⁻ E in Ioo u v, ∫⁻ ω, res4 σ s ω E ∂bernoulliMeasure3D ≤ ENNReal.ofReal C

/-- **Regularized conductivity** in the direction `ℓ`: `π⁻¹ E ⟪e₀, v A v A e₀⟫`. -/
def kubo (σ : ℝ) (ℓ : Fin 3 → ℝ) (E η : ℝ) : ℂ := (Real.pi : ℂ)⁻¹ *
  ∫ ω, ⟪siteBasis 0, vel ℓ (imRes σ ω (E + η * Complex.I) (vel ℓ (imRes σ ω (E + η * Complex.I) (siteBasis 0))))⟫_ℂ ∂bernoulliMeasure3D

/-- `η² ‖R v R e₀‖²`. -/
def curS (σ : ℝ) (ℓ : Fin 3 → ℝ) (η : ℝ) (ω : Config3D) (E : ℝ) : ℝ :=
  η ^ 2 * ‖resolvent3D σ ω (E + η * Complex.I) (vel ℓ (resolvent3D σ ω (E + η * Complex.I) (siteBasis 0)))‖ ^ 2

lemma im_pt (E η : ℝ) : ((E : ℂ) + η * Complex.I).im = η := by simp

theorem kubo_eq (ℓ : Fin 3 → ℝ) (E : ℝ) {η : ℝ} (hη : 0 < η) :
    kubo σ ℓ E η = ((Real.pi⁻¹ * ∫ ω, curS σ ℓ η ω E ∂bernoulliMeasure3D : ℝ) : ℂ) := by
  have h := kubo_mean (σ := σ) ℓ (z := E + η * Complex.I) (by rw [im_pt]; exact hη)
  rw [im_pt] at h
  rw [kubo, h]
  simp only [curS]
  rw [integral_const_mul]; push_cast; ring

lemma kubo_nonneg (ℓ : Fin 3 → ℝ) (E : ℝ) {η : ℝ} (hη : 0 < η) : 0 ≤ (kubo σ ℓ E η).re ∧ (kubo σ ℓ E η).im = 0 := by
  rw [kubo_eq ℓ E hη]
  refine ⟨?_, Complex.ofReal_im _⟩
  rw [Complex.ofReal_re]
  exact mul_nonneg (by positivity) (integral_nonneg fun ω => by change 0 ≤ curS σ ℓ η ω E; unfold curS; positivity)

/-- Finite difference of the profile in the wave number. -/
def fdiff (σ : ℝ) (ℓ : Fin 3 → ℝ) (h η : ℝ) (ω : Config3D) (E : ℝ) : ℝ :=
  2 * (h ^ 2)⁻¹ * ((ap σ (siteBasis 0) (√η • (0 : Fin 3 → ℝ)) η ω E).re - (ap σ (siteBasis 0) (√η • (h • ℓ)) η ω E).re)

lemma cos_quad (t : ℝ) : |t ^ 2 - 2 * (1 - Real.cos t)| ≤ t ^ 4 := by
  have h1 := Real.one_sub_sq_div_two_le_cos (x := t)
  have h2 := Real.cos_le_one t
  rcases le_total |t| 1 with h | h
  · have h3 := abs_le.1 (Real.cos_bound h)
    have h4 : |t| ^ 4 = t ^ 4 := by rw [show 4 = 2 * 2 by rfl, pow_mul, sq_abs, ← pow_mul]
    have h5 : 0 ≤ t ^ 4 := by positivity
    rw [h4] at h3
    rw [abs_le]; constructor <;> nlinarith [h3.1, h3.2]
  · have h3 : 1 ≤ t ^ 2 := by rw [← sq_abs]; exact one_le_pow₀ h
    rw [abs_le]; constructor <;> nlinarith [sq_nonneg t]

lemma ap_re (p : Fin 3 → ℝ) (η : ℝ) (ω : Config3D) (E : ℝ) :
    Summable (fun x : Site3D => η * (Real.cos (dotp p x) * ‖resolvent3D σ ω (E + η * Complex.I) (siteBasis 0) x‖ ^ 2)) ∧
    (ap σ (siteBasis 0) p η ω E).re = ∑' x : Site3D, η * (Real.cos (dotp p x) * ‖resolvent3D σ ω (E + η * Complex.I) (siteBasis 0) x‖ ^ 2) := by
  obtain ⟨ψ, hψ⟩ : ∃ ψ, ψ = resolvent3D σ ω (E + η * Complex.I) (siteBasis 0) := ⟨_, rfl⟩
  have e : ∀ x, (pw p x * ((‖ψ x‖ ^ 2 : ℝ) : ℂ)).re = Real.cos (dotp p x) * ‖ψ x‖ ^ 2 := fun x => by
    rw [Complex.re_mul_ofReal, pw, Complex.exp_ofReal_mul_I_re]
  have hs : Summable fun x => pw p x * ((‖ψ x‖ ^ 2 : ℝ) : ℂ) := by
    refine Summable.of_norm_bounded (summable_norm_sq ψ) fun x => ?_
    rw [norm_mul, norm_pw, one_mul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
  have hs2 : Summable fun x => Real.cos (dotp p x) * ‖ψ x‖ ^ 2 := by
    have := Complex.reCLM.summable hs
    simpa only [Complex.reCLM_apply, e] using this
  rw [← hψ]
  refine ⟨hs2.mul_left η, ?_⟩
  rw [ap, resPhase, ← hψ, inner_phase, Complex.re_ofReal_mul, Complex.re_tsum hs, tsum_mul_left]
  simp only [e]

/-- **The current form is the finite difference up to `h²` times the fourth moment**, at every energy and for every sample. -/
lemma cur_fdiff (ℓ : Fin 3 → ℝ) {h η : ℝ} (hh : 0 < h) (hη : 0 < η) (ω : Config3D) (E : ℝ) :
    ‖curS σ ℓ η ω E - fdiff σ ℓ h η ω E‖ₑ ≤ ENNReal.ofReal (h ^ 2 * (nsq ℓ ^ 2 + 1)) * res4 σ η ω E := by
  have hc : 0 < h ^ 2 * (nsq ℓ ^ 2 + 1) := by positivity
  by_cases hf : res4 σ η ω E = ∞
  · rw [hf, ENNReal.mul_top (ENNReal.ofReal_pos.2 hc).ne']; exact le_top
  obtain ⟨ψ, hψ⟩ : ∃ ψ, ψ = resolvent3D σ ω (E + η * Complex.I) (siteBasis 0) := ⟨_, rfl⟩
  have nn : ∀ x : Site3D, 0 ≤ η * ‖ψ x‖ ^ 2 * (η * siteSq x) ^ 2 := fun x => by positivity
  have s4 : Summable fun x : Site3D => η * ‖ψ x‖ ^ 2 * (η * siteSq x) ^ 2 := by
    have := ENNReal.summable_toReal hf
    simp only [← hψ, ENNReal.toReal_ofReal (nn _)] at this
    exact this
  have r4 : res4 σ η ω E = ENNReal.ofReal (∑' x : Site3D, η * ‖ψ x‖ ^ 2 * (η * siteSq x) ^ 2) := by
    rw [res4, ← hψ, ENNReal.ofReal_tsum_of_nonneg nn s4]
  have lxb : ∀ x : Site3D, lx ℓ x ^ 2 ≤ nsq ℓ * siteSq x := fun x => Finset.sum_mul_sq_le_sq_mul_sq _ _ _
  have s2 : Summable fun x : Site3D => lx ℓ x ^ 2 * ‖ψ x‖ ^ 2 := by
    refine Summable.of_nonneg_of_le (fun x => by positivity) (fun x => ?_)
      (((summable_norm_sq ψ).add (s4.mul_left (η ^ 3)⁻¹)).mul_left (nsq ℓ))
    have e1 : (η ^ 3)⁻¹ * (η * ‖ψ x‖ ^ 2 * (η * siteSq x) ^ 2) = ‖ψ x‖ ^ 2 * siteSq x ^ 2 := by field_simp
    have e2 : siteSq x ≤ 1 + siteSq x ^ 2 := by nlinarith [sq_nonneg (siteSq x - 1)]
    rw [e1]
    calc _ ≤ nsq ℓ * siteSq x * ‖ψ x‖ ^ 2 := mul_le_mul_of_nonneg_right (lxb x) (sq_nonneg _)
      _ ≤ nsq ℓ * (1 + siteSq x ^ 2) * ‖ψ x‖ ^ 2 := by have := nsq_nonneg ℓ; gcongr
      _ = _ := by ring
  have e1 : curS σ ℓ η ω E = ∑' x : Site3D, η ^ 2 * (lx ℓ x ^ 2 * ‖ψ x‖ ^ 2) := by
    rw [curS, ← hψ, tsum_mul_left]
    have := kubo_sample (σ := σ) ℓ ω (z := E + η * Complex.I) (by rw [im_pt]; exact hη) (by rw [← hψ]; exact s2)
    rw [← hψ] at this; rw [this]
  obtain ⟨a1, a2⟩ := ap_re (σ := σ) (√η • (0 : Fin 3 → ℝ)) η ω E
  obtain ⟨b1, b2⟩ := ap_re (σ := σ) (√η • (h • ℓ)) η ω E
  rw [← hψ] at a1 a2 b1 b2
  have e2 : fdiff σ ℓ h η ω E = ∑' x : Site3D, 2 * (h ^ 2)⁻¹ * (η * (Real.cos (dotp (√η • (0 : Fin 3 → ℝ)) x) * ‖ψ x‖ ^ 2) -
      η * (Real.cos (dotp (√η • (h • ℓ)) x) * ‖ψ x‖ ^ 2)) := by
    rw [fdiff, a2, b2, ← a1.tsum_sub b1, tsum_mul_left]
  have t0 : ∀ x, dotp (√η • (0 : Fin 3 → ℝ)) x = 0 := fun x => by simp [dotp]
  have t1 : ∀ x, dotp (√η • (h • ℓ)) x = √η * h * lx ℓ x := fun x => by rw [dotp_smul, dotp_smul, mul_assoc]; rfl
  have bd : ∀ x : Site3D, ‖η ^ 2 * (lx ℓ x ^ 2 * ‖ψ x‖ ^ 2) - 2 * (h ^ 2)⁻¹ * (η * (Real.cos (dotp (√η • (0 : Fin 3 → ℝ)) x) * ‖ψ x‖ ^ 2) -
      η * (Real.cos (dotp (√η • (h • ℓ)) x) * ‖ψ x‖ ^ 2))‖ ≤ h ^ 2 * (nsq ℓ ^ 2 + 1) * (η * ‖ψ x‖ ^ 2 * (η * siteSq x) ^ 2) := fun x => by
    obtain ⟨t, ht⟩ : ∃ t, t = √η * h * lx ℓ x := ⟨_, rfl⟩
    have ht2 : t ^ 2 = η * h ^ 2 * lx ℓ x ^ 2 := by rw [ht, mul_pow, mul_pow, Real.sq_sqrt hη.le]
    rw [t0, t1, ← ht, Real.cos_zero]
    have e3 : η ^ 2 * (lx ℓ x ^ 2 * ‖ψ x‖ ^ 2) - 2 * (h ^ 2)⁻¹ * (η * (1 * ‖ψ x‖ ^ 2) - η * (Real.cos t * ‖ψ x‖ ^ 2)) =
        (h ^ 2)⁻¹ * η * ‖ψ x‖ ^ 2 * (t ^ 2 - 2 * (1 - Real.cos t)) := by rw [ht2]; field_simp
    rw [e3, norm_mul, Real.norm_of_nonneg (by positivity), Real.norm_eq_abs]
    have h4 : t ^ 4 ≤ (η * h ^ 2) ^ 2 * (nsq ℓ * siteSq x) ^ 2 := by
      rw [show t ^ 4 = (t ^ 2) ^ 2 by ring, ht2, mul_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sq_nonneg _) (lxb x) 2) (by positivity)
    calc _ ≤ (h ^ 2)⁻¹ * η * ‖ψ x‖ ^ 2 * ((η * h ^ 2) ^ 2 * (nsq ℓ * siteSq x) ^ 2) :=
          mul_le_mul_of_nonneg_left ((cos_quad t).trans h4) (by positivity)
      _ = h ^ 2 * nsq ℓ ^ 2 * (η * ‖ψ x‖ ^ 2 * (η * siteSq x) ^ 2) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg h]) (nn x)
  rw [r4, ← ENNReal.ofReal_mul hc.le, ← ofReal_norm]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [e1, e2, ← (s2.mul_left (η ^ 2)).tsum_sub ((a1.sub b1).mul_left _), ← tsum_mul_left]
  exact tsum_of_norm_bounded (s4.mul_left _).hasSum bd

/-! ### Means and energies -/

lemma cont_curS (ℓ : Fin 3 → ℝ) {η : ℝ} (hη : 0 < η) : Continuous fun q : Config3D × ℝ => curS σ ℓ η q.1 q.2 := by
  have h1 := (vel ℓ).continuous.comp (cont_res2 (σ := σ) (siteBasis 0) hη)
  have h2 : Continuous fun q : Config3D × ℝ => (q.2, q.1, vel ℓ (resolvent3D σ q.1 (q.2 + η * Complex.I) (siteBasis 0))) :=
    continuous_snd.prodMk (continuous_fst.prodMk h1)
  have h3 := Continuous.comp (cont_resolvent (σ := σ) hη) h2
  simp only [Function.comp_def] at h3
  exact continuous_const.mul (h3.norm.pow 2)

/-- Products with a compactly supported function of the energy are integrable. -/
lemma integrable_two {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [SecondCountableTopology G] {f : ℝ → ℝ} (hf : Continuous f)
    (hfc : HasCompactSupport f) {g : Config3D × ℝ → G} (hg : Continuous g) :
    Integrable (fun q : Config3D × ℝ => f q.2 • g q) (bernoulliMeasure3D.prod volume) := by
  refine ((hf.comp continuous_snd).smul hg).integrable_of_hasCompactSupport ?_
  refine HasCompactSupport.intro (K := univ ×ˢ tsupport f) (isCompact_univ.prod hfc) fun q hq => ?_
  have : q.2 ∉ tsupport f := fun h => hq ⟨mem_univ _, h⟩
  change f q.2 • g q = 0
  rw [image_eq_zero_of_notMem_tsupport this, zero_smul]

/-- The mean profile, tested. -/
def prf (σ : ℝ) (f : ℝ → ℝ) (ζ : Fin 3 → ℝ) (η : ℝ) : ℂ :=
  ∫ ω, (∫ E, (f E : ℂ) * ((η : ℂ) * resPhase σ ω (siteBasis 0) (√η • ζ) E η)) ∂bernoulliMeasure3D

section

variable {u v : ℝ} {D : ℝ → ℝ} {f : ℝ → ℝ}

/-- Limit of the mean profile. -/
lemma prf_tendsto (hD0 : ∀ E, 0 ≤ D E) (hD : Measurable D) (hW : WeakAbel σ u v D) (hf : Continuous f) (hfc : HasCompactSupport f)
    (hfs : tsupport f ⊆ Ioo u v) (ζ : Fin 3 → ℝ) :
    Tendsto (prf σ f ζ) (𝓝[>] 0) (𝓝 ((Real.pi * ∫ E, f E / (1 + D E * nsq ζ / 2) ∂(dosMeasure σ 0) : ℝ) : ℂ)) := by
  obtain ⟨M, hM⟩ := hfc.exists_bound_of_continuous hf
  have hm : Measurable fun E => f E / (1 + D E * nsq ζ / 2) := hf.measurable.div (((hD.mul_const _).div_const 2).const_add 1)
  have hb : ∀ E, |f E / (1 + D E * nsq ζ / 2)| ≤ M := fun E => by
    have h1 : 1 ≤ 1 + D E * nsq ζ / 2 := by have := mul_nonneg (hD0 E) (nsq_nonneg ζ); linarith
    rw [abs_div, abs_of_pos (one_pos.trans_le h1)]
    exact (div_le_self (abs_nonneg _) h1).trans (hM E)
  have h := tendsto_integral_of_L1 _ (Complex.measurable_ofReal.comp ((meas_vmInt (σ := σ) hm (siteBasis 0)).const_mul Real.pi)).aestronglyMeasurable
    ?_ (hW (siteBasis 0) (Submodule.subset_span ⟨0, rfl⟩) ζ f hf hfc hfs)
  · simp only [Function.comp_def] at h
    rw [integral_complex_ofReal, integral_const_mul, ← integral_dos hm hb] at h
    exact h
  · filter_upwards [self_mem_nhdsWithin] with η hη
    have h1 := (integrable_two hf hfc (cont_ap (σ := σ) (siteBasis 0) (√η • ζ) hη)).integral_prod_left
    simp only [Complex.real_smul] at h1
    exact h1

lemma int_fdiff (hf : Continuous f) (hfc : HasCompactSupport f) (ℓ : Fin 3 → ℝ) (h : ℝ) {η : ℝ} (hη : 0 < η) :
    ∫ q, f q.2 • fdiff σ ℓ h η q.1 q.2 ∂(bernoulliMeasure3D.prod volume) = 2 * (h ^ 2)⁻¹ * ((prf σ f 0 η).re - (prf σ f (h • ℓ) η).re) := by
  have i : ∀ ζ, Integrable (fun q : Config3D × ℝ => f q.2 • ap σ (siteBasis 0) (√η • ζ) η q.1 q.2) (bernoulliMeasure3D.prod volume) := fun ζ =>
    integrable_two hf hfc (cont_ap (σ := σ) (siteBasis 0) (√η • ζ) hη)
  have e : ∀ ζ, (prf σ f ζ η).re = ∫ q, (f q.2 • ap σ (siteBasis 0) (√η • ζ) η q.1 q.2).re ∂(bernoulliMeasure3D.prod volume) := fun ζ => by
    have h1 := Complex.reCLM.integral_comp_comm (i ζ)
    simp only [Complex.reCLM_apply] at h1
    rw [h1, integral_prod _ (i ζ)]
    simp only [Complex.real_smul]; rfl
  have ir : ∀ ζ, Integrable (fun q : Config3D × ℝ => (f q.2 • ap σ (siteBasis 0) (√η • ζ) η q.1 q.2).re) (bernoulliMeasure3D.prod volume) := fun ζ =>
    Complex.reCLM.integrable_comp (i ζ)
  rw [e, e, ← integral_sub (ir _) (ir _), ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun q => ?_)
  simp only [fdiff, Complex.real_smul, Complex.re_ofReal_mul, smul_eq_mul]; ring

lemma int_kubo (hf : Continuous f) (hfc : HasCompactSupport f) (ℓ : Fin 3 → ℝ) {η : ℝ} (hη : 0 < η) :
    ∫ E, (f E : ℂ) * kubo σ ℓ E η = ((Real.pi⁻¹ * ∫ q, f q.2 • curS σ ℓ η q.1 q.2 ∂(bernoulliMeasure3D.prod volume) : ℝ) : ℂ) := by
  rw [integral_prod_symm _ (integrable_two hf hfc (cont_curS ℓ hη)), ← integral_const_mul, ← integral_complex_ofReal]
  refine integral_congr_ae (Eventually.of_forall fun E => ?_)
  simp only
  rw [kubo_eq ℓ E hη, integral_smul, smul_eq_mul]; push_cast; ring

/-- **Conductivity, tested with a continuous function of the energy.** Not the limit in `L¹(dE)`, see the header. -/
theorem conductivity_tested (hD0 : ∀ E, 0 ≤ D E) (hD : Measurable D) (hb : ∃ K : ℝ, ∀ᵐ E ∂(dosW σ u v), D E ≤ K) (hW : WeakAbel σ u v D)
    (h4 : LatticeFourth σ u v) (ℓ : Fin 3 → ℝ) (hf : Continuous f) (hfc : HasCompactSupport f) (hfs : tsupport f ⊆ Ioo u v) :
    Tendsto (fun η : ℝ => ∫ E, (f E : ℂ) * kubo σ ℓ E η) (𝓝[>] 0) (𝓝 (((∑ i, ℓ i ^ 2) * ∫ E, f E * D E ∂(dosMeasure σ 0) : ℝ) : ℂ)) := by
  obtain ⟨M, hM⟩ := hfc.exists_bound_of_continuous hf
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  obtain ⟨K, hK⟩ := hb
  obtain ⟨C, s₀, hs₀, hC⟩ := h4
  obtain ⟨L, hL⟩ : ∃ L, L = nsq ℓ := ⟨_, rfl⟩
  have hL0 : 0 ≤ L := hL ▸ nsq_nonneg ℓ
  change Tendsto _ _ (𝓝 ((nsq ℓ * _ : ℝ) : ℂ))
  rw [← hL]
  have hf0 : ∀ E, E ∉ Ioo u v → f E = 0 := fun E hE => image_eq_zero_of_notMem_tsupport fun h => hE (hfs h)
  -- the limit of the finite difference is close to the claimed limit
  obtain ⟨Λ, hΛ⟩ : ∃ Λ : ℝ → ℝ, ∀ h, Λ h = 2 * (h ^ 2)⁻¹ * (Real.pi * ∫ E, f E / (1 + D E * nsq (0 : Fin 3 → ℝ) / 2) ∂(dosMeasure σ 0) -
      Real.pi * ∫ E, f E / (1 + D E * nsq (h • ℓ) / 2) ∂(dosMeasure σ 0)) := ⟨_, fun _ => rfl⟩
  have hKD : ∀ᵐ E ∂(dosMeasure σ 0), ‖f E * D E‖ ≤ M * |K| := by
    rw [dosW, ae_restrict_iff' measurableSet_Ioo] at hK
    filter_upwards [hK] with E h
    by_cases hE : E ∈ Ioo u v
    · rw [norm_mul, Real.norm_of_nonneg (hD0 E)]
      exact mul_le_mul (hM E) ((h hE).trans (le_abs_self K)) (hD0 E) hM0
    · rw [hf0 E hE, zero_mul, norm_zero]; positivity
  have ifD : Integrable (fun E => f E * D E) (dosMeasure σ 0) := Integrable.of_bound (hf.measurable.mul hD).aestronglyMeasurable _ hKD
  have hlim : ∀ h : ℝ, 0 < h → |Λ h - Real.pi * (L * ∫ E, f E * D E ∂(dosMeasure σ 0))| ≤ Real.pi * (M * |K| * |K| * L ^ 2) * h ^ 2 := fun h hh => by
    have hi : ∀ ζ, Integrable (fun E => f E / (1 + D E * nsq ζ / 2)) (dosMeasure σ 0) := fun ζ => by
      refine Integrable.of_bound (hf.measurable.div (((hD.mul_const _).div_const 2).const_add 1)).aestronglyMeasurable M (Eventually.of_forall fun E => ?_)
      have h1 : 1 ≤ 1 + D E * nsq ζ / 2 := by have := mul_nonneg (hD0 E) (nsq_nonneg ζ); linarith
      rw [norm_div, Real.norm_of_nonneg (one_pos.trans_le h1).le]
      exact (div_le_self (norm_nonneg _) h1).trans (hM E)
    have e1 : Λ h - Real.pi * (L * ∫ E, f E * D E ∂(dosMeasure σ 0)) = Real.pi * ∫ E, (2 * (h ^ 2)⁻¹ * (f E / (1 + D E * nsq (0 : Fin 3 → ℝ) / 2) -
        f E / (1 + D E * nsq (h • ℓ) / 2)) - L * (f E * D E)) ∂(dosMeasure σ 0) := by
      have j1 : Integrable (fun E => 2 * (h ^ 2)⁻¹ * (f E / (1 + D E * nsq (0 : Fin 3 → ℝ) / 2) - f E / (1 + D E * nsq (h • ℓ) / 2)))
        (dosMeasure σ 0) := ((hi _).sub (hi _)).const_mul _
      rw [integral_sub j1 (ifD.const_mul _), integral_const_mul, integral_sub (hi _) (hi _), integral_const_mul, hΛ]
      ring
    rw [e1, abs_mul, abs_of_pos Real.pi_pos, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ Real.pi_pos.le
    have h2 : ∀ᵐ E ∂(dosMeasure σ 0), ‖2 * (h ^ 2)⁻¹ * (f E / (1 + D E * nsq (0 : Fin 3 → ℝ) / 2) - f E / (1 + D E * nsq (h • ℓ) / 2)) - L * (f E * D E)‖ ≤
        M * |K| * |K| * L ^ 2 * h ^ 2 := by
      rw [dosW, ae_restrict_iff' measurableSet_Ioo] at hK
      filter_upwards [hK] with E hE
      by_cases hE2 : E ∈ Ioo u v
      · have k1 : D E ≤ |K| := (hE hE2).trans (le_abs_self K)
        have k0 := hD0 E
        have n0 : nsq (0 : Fin 3 → ℝ) = 0 := by simp [nsq]
        have k2 : 0 < 1 + D E * (h ^ 2 * L) / 2 := by positivity
        have e2 : 2 * (h ^ 2)⁻¹ * (f E / (1 + D E * nsq (0 : Fin 3 → ℝ) / 2) - f E / (1 + D E * nsq (h • ℓ) / 2)) - L * (f E * D E) =
            f E * (-(D E * D E * L ^ 2 * h ^ 2 / 2) / (1 + D E * (h ^ 2 * L) / 2)) := by
          rw [n0, nsq_smul, ← hL]; field_simp; ring
        rw [e2, norm_mul]
        have k3 : ‖-(D E * D E * L ^ 2 * h ^ 2 / 2) / (1 + D E * (h ^ 2 * L) / 2)‖ ≤ |K| * |K| * L ^ 2 * h ^ 2 := by
          rw [norm_div, norm_neg, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg k2.le]
          refine (div_le_self (by positivity) (by have : 0 ≤ D E * (h ^ 2 * L) := by positivity
                                                  linarith)).trans ?_
          have k4 : D E * D E ≤ |K| * |K| := mul_le_mul k1 k1 k0 (abs_nonneg _)
          have k5 : D E * D E * (L ^ 2 * h ^ 2) ≤ |K| * |K| * (L ^ 2 * h ^ 2) := mul_le_mul_of_nonneg_right k4 (by positivity)
          have k6 : 0 ≤ D E * D E * (L ^ 2 * h ^ 2) := by positivity
          nlinarith
        calc _ ≤ M * (|K| * |K| * L ^ 2 * h ^ 2) := mul_le_mul (hM E) k3 (norm_nonneg _) hM0
          _ = _ := by ring
      · rw [hf0 E hE2]; simp only [zero_div, sub_self, mul_zero, zero_mul, norm_zero]; positivity
    have h3 := norm_integral_le_of_norm_le_const h2
    rwa [measureReal_def, measure_univ, ENNReal.toReal_one, mul_one, Real.norm_eq_abs] at h3
  -- the current form is close to the finite difference
  have hcur : ∀ h : ℝ, 0 < h → ∀ η : ℝ, 0 < η → η ≤ s₀ → |(∫ q, f q.2 • curS σ ℓ η q.1 q.2 ∂(bernoulliMeasure3D.prod volume)) -
      ∫ q, f q.2 • fdiff σ ℓ h η q.1 q.2 ∂(bernoulliMeasure3D.prod volume)| ≤ M * (L ^ 2 + 1) * |C| * h ^ 2 := fun h hh η hη hηs => by
    have cf : Continuous fun q : Config3D × ℝ => fdiff σ ℓ h η q.1 q.2 :=
      continuous_const.mul ((Complex.continuous_re.comp (cont_ap (σ := σ) _ _ hη)).sub (Complex.continuous_re.comp (cont_ap (σ := σ) _ _ hη)))
    have hd : Continuous fun q : Config3D × ℝ => curS σ ℓ η q.1 q.2 - fdiff σ ℓ h η q.1 q.2 := (cont_curS ℓ hη).sub cf
    rw [← integral_sub (integrable_two hf hfc (cont_curS ℓ hη)) (integrable_two hf hfc cf)]
    simp only [← smul_sub]
    rw [← Real.norm_eq_abs, ← ENNReal.ofReal_le_ofReal_iff (by positivity), ofReal_norm]
    refine (enorm_integral_le_lintegral_enorm _).trans ?_
    have hme : Measurable fun q : Config3D × ℝ => ‖f q.2 • (curS σ ℓ η q.1 q.2 - fdiff σ ℓ h η q.1 q.2)‖ₑ :=
      ((hf.comp continuous_snd).smul hd).enorm.measurable
    rw [lintegral_prod_symm' _ hme]
    have hfe : ∀ E, ‖f E‖ₑ ≤ ENNReal.ofReal M := fun E => by rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (hM E)
    calc _ ≤ ∫⁻ E in Ioo u v, ∫⁻ ω, ENNReal.ofReal M * (ENNReal.ofReal (h ^ 2 * (nsq ℓ ^ 2 + 1)) * res4 σ η ω E) ∂bernoulliMeasure3D := by
          rw [← lintegral_indicator measurableSet_Ioo]
          refine lintegral_mono fun E => ?_
          by_cases hE : E ∈ Ioo u v
          · rw [indicator_of_mem hE]
            refine lintegral_mono fun ω => ?_
            change ‖f E • (curS σ ℓ η ω E - fdiff σ ℓ h η ω E)‖ₑ ≤ _
            rw [smul_eq_mul, enorm_mul]
            exact mul_le_mul' (hfe E) (cur_fdiff ℓ hh hη ω E)
          · simp [hf0 E hE]
      _ = ENNReal.ofReal M * (ENNReal.ofReal (h ^ 2 * (nsq ℓ ^ 2 + 1)) * ∫⁻ E in Ioo u v, ∫⁻ ω, res4 σ η ω E ∂bernoulliMeasure3D) := by
          simp only [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      _ ≤ ENNReal.ofReal M * (ENNReal.ofReal (h ^ 2 * (nsq ℓ ^ 2 + 1)) * ENNReal.ofReal |C|) := by
          gcongr
          exact (hC η hη hηs).trans (ENNReal.ofReal_le_ofReal (le_abs_self C))
      _ = _ := by
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hM0, ← hL]; congr 1; ring
  -- conclusion
  suffices hX : Tendsto (fun η => ∫ q, f q.2 • curS σ ℓ η q.1 q.2 ∂(bernoulliMeasure3D.prod volume)) (𝓝[>] 0)
      (𝓝 (Real.pi * (L * ∫ E, f E * D E ∂(dosMeasure σ 0)))) by
    have h1 := (Complex.continuous_ofReal.tendsto _).comp (hX.const_mul Real.pi⁻¹)
    rw [← mul_assoc, inv_mul_cancel₀ Real.pi_ne_zero, one_mul] at h1
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with η hη
    exact (int_kubo hf hfc ℓ hη).symm
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨A, hA⟩ : ∃ A, A = M * (L ^ 2 + 1) * |C| + Real.pi * (M * |K| * |K| * L ^ 2) + 1 := ⟨_, rfl⟩
  have hA0 : 0 < A := by rw [hA]; positivity
  obtain ⟨h, hh⟩ : ∃ h, h = √(ε / (2 * A)) := ⟨_, rfl⟩
  have hh0 : 0 < h := by rw [hh]; positivity
  have hh2 : A * h ^ 2 = ε / 2 := by rw [hh, Real.sq_sqrt (by positivity)]; field_simp
  have p1 := (prf_tendsto hD0 hD hW hf hfc hfs 0)
  have p2 := (prf_tendsto hD0 hD hW hf hfc hfs (h • ℓ))
  have p3 := (((Complex.continuous_re.tendsto _).comp p1).sub ((Complex.continuous_re.tendsto _).comp p2)).const_mul (2 * (h ^ 2)⁻¹)
  simp only [Complex.ofReal_re, Function.comp_def, ← hΛ] at p3
  filter_upwards [(Metric.tendsto_nhds.1 p3) (ε / 2) (by positivity), self_mem_nhdsWithin, Ioc_mem_nhdsGT hs₀] with η q1 q2 q3
  have q4 := hcur h hh0 η q2 q3.2
  rw [int_fdiff hf hfc ℓ h q2] at q4
  have q5 := hlim h hh0
  rw [Real.dist_eq] at q1 ⊢
  have q6 : (M * (L ^ 2 + 1) * |C| + Real.pi * (M * |K| * |K| * L ^ 2)) * h ^ 2 ≤ ε / 2 := by
    rw [← hh2, hA]; nlinarith [sq_nonneg h]
  rw [abs_le] at q4 q5
  rw [abs_lt] at q1 ⊢
  constructor <;> linarith [q4.1, q4.2, q5.1, q5.2, q1.1, q1.2]

end

/-- **One coefficient for both statements**: linear growth, and the conductivity tested with continuous functions of the energy. The
second part has the additional hypothesis `LatticeFourth`. -/
theorem growth_and_tested_conductivity {u v : ℝ} (hu : -6 < u) (huv : u ≤ v) (hv : v < 6) :
    ∃ σ₀ : ℝ, 0 < σ₀ ∧ ∀ σ : ℝ, 0 < σ → σ < σ₀ → (∃ R : RunData σ u v, R.Good) → Moment4 σ u v → ∃ D : ℝ → ℝ, LinearGrowth σ u v D ∧
      (LatticeFourth σ u v → ∀ (ℓ : Fin 3 → ℝ) (f : ℝ → ℝ), Continuous f → HasCompactSupport f → tsupport f ⊆ Ioo u v →
        Tendsto (fun η : ℝ => ∫ E, (f E : ℂ) * kubo σ ℓ E η) (𝓝[>] 0)
          (𝓝 (((∑ i, ℓ i ^ 2) * ∫ E, f E * D E ∂(dosMeasure σ 0) : ℝ) : ℂ))) := by
  obtain ⟨σ₀, h0, h⟩ := acW_small hu huv hv
  refine ⟨min σ₀ 6, lt_min h0 (by norm_num), fun σ h1 h2 ⟨_, hR⟩ hM => ?_⟩
  obtain ⟨D, a1, a2, a3, a4⟩ := RunData.exists_scalar hR (h σ h1 (h2.trans_le (min_le_left _ _)))
  exact ⟨D, linearGrowth_of_weakAbel h1 (h2.trans_le (min_le_right _ _)) hu hv a1 a2 a3 a4 hM,
    fun h4 ℓ f hf hfc hfs => conductivity_tested (fun E => (a1 E).le) a2 a3 a4 h4 ℓ hf hfc hfs⟩

end

end Anderson3D.Diffu
