import Anderson3D.BdryMeas
import Anderson3D.DiffuOp

/-!
# Matrix entries of functions of `ham3D` as differences of two positive measures

`ham3D` is real symmetric, so its matrix entries between two sites are symmetric, and polarization needs only the
spectral measures of `e_x + e_y`, `e_x`, `e_y` :

* `polP σ ω x y = 1/2 μ_{e_x + e_y}`, `polN σ ω x y = 1/2 (μ_{e_x} + μ_{e_y})`, of total mass at most `4`;
* `inner_cfcC_proj` : `⟪e_x, g(H) 1_B(H) e_y⟫ = ∫_B g dP - ∫_B g dN` for `g` continuous and bounded, `B` measurable;
* `inner_resolvent_eq`, `inner_evol_proj_eq`, `exists_polar` : the resolvent and the unitary group.
-/

namespace Anderson3D.Dens

open scoped BigOperators ENNReal NNReal InnerProductSpace
open Set MeasureTheory Filter Topology
open Anderson3D Anderson3D.Operator Anderson3D.VectorSpectral

noncomputable section

variable (σ : ℝ) (ω : Config3D)

/-! ### Real vectors -/

/-- All coordinates are real. -/
def Rl (ψ : Hilb3D) : Prop := ∀ x, (ψ x).im = 0

lemma rl_site (x : Site3D) : Rl (siteBasis x) := fun y => by
  rw [siteBasis_apply]; split_ifs <;> simp

lemma Rl.add {φ ψ : Hilb3D} (h1 : Rl φ) (h2 : Rl ψ) : Rl (φ + ψ) := fun x => by
  change (φ x + ψ x).im = 0
  rw [Complex.add_im, h1 x, h2 x, add_zero]

lemma Rl.smul {ψ : Hilb3D} (h : Rl ψ) (c : ℝ) : Rl (c • ψ) := fun x => by
  change (c • ψ x).im = 0
  rw [Complex.smul_im, h x, smul_zero]

lemma rl_ham {ψ : Hilb3D} (h : Rl ψ) : Rl (ham3D σ ω ψ) := fun x => by
  rw [ham3D_apply]
  simp [Complex.add_im, Complex.neg_im, Complex.im_sum, h _]

lemma rl_poly (Q : Polynomial ℝ) {ψ : Hilb3D} (h : Rl ψ) : Rl (Polynomial.aeval (ham3D σ ω) Q ψ) := by
  induction Q using Polynomial.induction_on' with
  | add Q R hQ hR => rw [map_add]; exact hQ.add hR
  | monomial n a =>
    have h1 : Rl (((ham3D σ ω) ^ n) ψ) := by
      induction n with
      | zero => simpa using h
      | succ n ih => rw [pow_succ']; exact rl_ham σ ω ih
    rw [Polynomial.aeval_monomial, ← Algebra.smul_def]
    exact h1.smul a

lemma rl_closed {ψ : Hilb3D} (h : ∀ ε : ℝ, 0 < ε → ∃ φ, Rl φ ∧ ‖ψ - φ‖ ≤ ε) : Rl ψ := fun x => by
  refine abs_eq_zero.1 (le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) (abs_nonneg _))
  obtain ⟨φ, h1, h2⟩ := h ε hε
  have h3 : (ψ x).im = ((ψ - φ) x).im := by
    change (ψ x).im = (ψ x - φ x).im
    rw [Complex.sub_im, h1 x, sub_zero]
  rw [h3, zero_add]
  exact (Complex.abs_im_le_norm _).trans ((lp.norm_apply_le_norm two_ne_zero (ψ - φ) x).trans h2)

lemma rl_cfc {f : ℝ → ℝ} (hf : Continuous f) {ψ : Hilb3D} (h : Rl ψ) : Rl (cfc f (ham3D σ ω) ψ) :=
  rl_closed fun ε hε => by
    have hd : 0 < ε / (‖ψ‖ + 1) := by positivity
    obtain ⟨Q, hQ⟩ := exists_polynomial_near_of_continuousOn (-(6 + |σ|)) (6 + |σ|) f hf.continuousOn _ hd
    refine ⟨_, rl_poly σ ω Q h, (Diffu.norm_cfc_sub_poly_le σ hf Q hd.le hQ ω ψ).trans ?_⟩
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith [norm_nonneg ψ]

lemma rl_proj {B : Set ℝ} (hB : MeasurableSet B) {ψ : Hilb3D} (h : Rl ψ) : Rl (spectralProj σ ω hB ψ) :=
  rl_closed fun ε hε => by
    obtain ⟨f, hf, h1, -, -⟩ := exists_three σ ω hB ψ ψ ψ hε
    exact ⟨_, rl_cfc σ ω hf h, h1⟩

lemma Rl.inner_comm {φ ψ : Hilb3D} (h1 : Rl φ) (h2 : Rl ψ) : ⟪φ, ψ⟫_ℂ = ⟪ψ, φ⟫_ℂ := by
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  refine tsum_congr fun x => ?_
  rw [RCLike.inner_apply, RCLike.inner_apply, Complex.conj_eq_iff_im.2 (h1 x), Complex.conj_eq_iff_im.2 (h2 x),
    mul_comm]

/-! ### Symmetry -/

lemma sym_cfc (f : ℝ → ℝ) (hf : Continuous f) {φ ψ : Hilb3D} (h1 : Rl φ) (h2 : Rl ψ) :
    ⟪φ, cfc f (ham3D σ ω) ψ⟫_ℂ = ⟪ψ, cfc f (ham3D σ ω) φ⟫_ℂ :=
  (inner_act_left σ ω f φ ψ).symm.trans ((rl_cfc σ ω hf h1).inner_comm h2)

lemma sym_cfcC {g : ℝ → ℂ} (hg : Continuous g) {φ ψ : Hilb3D} (h1 : Rl φ) (h2 : Rl ψ) :
    ⟪φ, cfcC g (ham3D σ ω) ψ⟫_ℂ = ⟪ψ, cfcC g (ham3D σ ω) φ⟫_ℂ := by
  have e : ∀ χ, cfcC g (ham3D σ ω) χ = cfc (fun t => (g t).re) (ham3D σ ω) χ +
      Complex.I • cfc (fun t => (g t).im) (ham3D σ ω) χ := fun _ => rfl
  rw [e, e, inner_add_right, inner_add_right, inner_smul_right, inner_smul_right,
    sym_cfc σ ω (fun t => (g t).re) (Complex.continuous_re.comp hg) h1 h2,
    sym_cfc σ ω (fun t => (g t).im) (Complex.continuous_im.comp hg) h1 h2]

lemma proj_comm {g : ℝ → ℂ} (hg : Continuous g) {B : Set ℝ} (hB : MeasurableSet B) (ψ : Hilb3D) :
    spectralProj σ ω hB (cfcC g (ham3D σ ω) ψ) = cfcC g (ham3D σ ω) (spectralProj σ ω hB ψ) := by
  set A := cfcC g (ham3D σ ω)
  refine eq_of_forall_le (C := 1 + ‖A‖) (by positivity) fun ε hε => ?_
  obtain ⟨f, hf, h1, h2, -⟩ := exists_three σ ω hB (A ψ) ψ ψ hε
  change ‖spectralProj σ ω hB (A ψ) - cfc f (ham3D σ ω) (A ψ)‖ ≤ ε at h1
  change ‖spectralProj σ ω hB ψ - cfc f (ham3D σ ω) ψ‖ ≤ ε at h2
  have h3 : cfc f (ham3D σ ω) (A ψ) = A (cfc f (ham3D σ ω) ψ) := by
    have h := Diffu.cfcC_comm (σ := σ) ω (Complex.continuous_ofReal.comp hf) hg
    rw [show (Complex.ofReal ∘ f) = fun t => (f t : ℂ) from rfl, cfcC_ofReal] at h
    exact congrArg (fun T : Op3D => T ψ) h
  have h4 : spectralProj σ ω hB (A ψ) - A (spectralProj σ ω hB ψ) =
      (spectralProj σ ω hB (A ψ) - cfc f (ham3D σ ω) (A ψ)) -
        A (spectralProj σ ω hB ψ - cfc f (ham3D σ ω) ψ) := by
    rw [map_sub, h3]; abel
  rw [h4]
  refine (norm_sub_le _ _).trans ?_
  have h5 := (A.le_opNorm (spectralProj σ ω hB ψ - cfc f (ham3D σ ω) ψ)).trans
    (mul_le_mul_of_nonneg_left h2 (norm_nonneg A))
  linarith

lemma sym_cfcC_proj {g : ℝ → ℂ} (hg : Continuous g) {B : Set ℝ} (hB : MeasurableSet B) {φ ψ : Hilb3D}
    (h1 : Rl φ) (h2 : Rl ψ) :
    ⟪φ, cfcC g (ham3D σ ω) (spectralProj σ ω hB ψ)⟫_ℂ = ⟪ψ, cfcC g (ham3D σ ω) (spectralProj σ ω hB φ)⟫_ℂ := by
  rw [sym_cfcC σ ω hg h1 (rl_proj σ ω hB h2), inner_spectralProj_left, proj_comm σ ω hg hB]

/-! ### The diagonal entries -/

/-- The spectral measure of `1_B(H) ψ` is the restriction of the one of `ψ`. -/
theorem vectorMeasure_proj {B : Set ℝ} (hB : MeasurableSet B) (ψ : Hilb3D) :
    vectorMeasure σ ω (spectralProj σ ω hB ψ) = (vectorMeasure σ ω ψ).restrict B := by
  set ψ₁ := spectralProj σ ω hB ψ with hψ₁
  have h1 : vectorMeasure σ ω ψ₁ Bᶜ = 0 := vectorMeasure_compl_of_range σ ω hB (mem_range_self ψ)
  have h2 : vectorMeasure σ ω (ψ - ψ₁) B = 0 := by
    have h4 := norm_spectralProj_sq σ ω hB (ψ - ψ₁)
    have h5 : spectralProj σ ω hB ψ₁ = ψ₁ := congrArg (fun T : Op3D => T ψ) (spectralProj_mul_self σ ω hB)
    rw [map_sub, h5, ← hψ₁, sub_self, norm_zero, zero_pow two_ne_zero, measureReal_def] at h4
    exact ((ENNReal.toReal_eq_zero_iff _).1 h4.symm).resolve_right (measure_ne_top _ _)
  refine Measure.ext fun N hN => ?_
  rw [Measure.restrict_apply hN]
  have h3 : vectorMeasure σ ω ψ₁ N = vectorMeasure σ ω ψ₁ (N ∩ B) := by
    refine le_antisymm ?_ (measure_mono inter_subset_left)
    calc vectorMeasure σ ω ψ₁ N ≤ vectorMeasure σ ω ψ₁ ((N ∩ B) ∪ Bᶜ) := measure_mono fun t ht => by
          by_cases h : t ∈ B
          · exact Or.inl ⟨ht, h⟩
          · exact Or.inr h
      _ ≤ _ := (measure_union_le _ _).trans (by rw [h1, add_zero])
  have hNB := hN.inter hB
  have h4 : spectralProj σ ω hNB (ψ - ψ₁) = 0 :=
    (vectorMeasure_eq_zero_iff σ ω hNB _).1 (measure_mono_null inter_subset_right h2)
  rw [map_sub, sub_eq_zero] at h4
  rw [h3, ← measureReal_eq_measureReal_iff, ← norm_spectralProj_sq σ ω hNB, ← norm_spectralProj_sq σ ω hNB, h4]

/-- `⟪ψ, g(H) 1_B(H) ψ⟫ = ∫_B g dμ_ψ`. -/
theorem inner_cfcC_proj_self {g : ℝ → ℂ} (hg : Continuous g) {B : Set ℝ} (hB : MeasurableSet B) (ψ : Hilb3D) :
    ⟪ψ, cfcC g (ham3D σ ω) (spectralProj σ ω hB ψ)⟫_ℂ = ∫ l in B, g l ∂(vectorMeasure σ ω ψ) := by
  rw [← vectorMeasure_proj σ ω hB, integral_vectorMeasure_complex σ ω _ hg, inner_spectralProj_left,
    proj_comm σ ω hg hB]
  exact congrArg (fun χ => ⟪ψ, cfcC g (ham3D σ ω) χ⟫_ℂ)
    (congrArg (fun T : Op3D => T ψ) (spectralProj_mul_self σ ω hB)).symm

/-! ### Polarization -/

/-- The positive part: half the spectral measure of `e_x + e_y`. -/
def polP (x y : Site3D) : Measure ℝ := (2⁻¹ : ℝ≥0) • vectorMeasure σ ω (siteBasis x + siteBasis y)

/-- The negative part: half the sum of the two site measures. -/
def polN (x y : Site3D) : Measure ℝ :=
  (2⁻¹ : ℝ≥0) • (vectorMeasure σ ω (siteBasis x) + vectorMeasure σ ω (siteBasis y))

instance (x y : Site3D) : IsFiniteMeasure (polP σ ω x y) := by unfold polP; infer_instance

instance (x y : Site3D) : IsFiniteMeasure (polN σ ω x y) := by unfold polN; infer_instance

lemma vm_real_univ (ψ : Hilb3D) : (vectorMeasure σ ω ψ).real univ = ‖ψ‖ ^ 2 := by
  rw [measureReal_def, vectorMeasure_univ, ENNReal.toReal_ofReal (sq_nonneg _)]

lemma pol_mass (x y : Site3D) : (polP σ ω x y).real univ + (polN σ ω x y).real univ ≤ 4 := by
  have h1 : ‖siteBasis x + siteBasis y‖ ≤ 2 := (norm_add_le _ _).trans (by
    rw [norm_siteBasis, norm_siteBasis]; norm_num)
  have h2 : ‖siteBasis x + siteBasis y‖ ^ 2 ≤ 2 ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
  rw [polP, polN, measureReal_nnreal_smul_apply, measureReal_nnreal_smul_apply, measureReal_add_apply, vm_real_univ,
    vm_real_univ, vm_real_univ, norm_siteBasis, norm_siteBasis]
  push_cast
  linarith

/-- **Polarization**: the entries of `g(H) 1_B(H)`. -/
theorem inner_cfcC_proj {g : ℝ → ℂ} (hg : Continuous g) {C : ℝ} (hC : ∀ l, ‖g l‖ ≤ C) {B : Set ℝ}
    (hB : MeasurableSet B) (x y : Site3D) :
    ⟪siteBasis x, cfcC g (ham3D σ ω) (spectralProj σ ω hB (siteBasis y))⟫_ℂ =
      (∫ l in B, g l ∂(polP σ ω x y)) - ∫ l in B, g l ∂(polN σ ω x y) := by
  have hi : ∀ ψ, Integrable g ((vectorMeasure σ ω ψ).restrict B) := fun ψ =>
    Integrable.of_bound hg.aestronglyMeasurable C (ae_of_all _ hC)
  have h1 := inner_cfcC_proj_self σ ω hg hB (siteBasis x + siteBasis y)
  rw [map_add, map_add, inner_add_left, inner_add_right, inner_add_right, inner_cfcC_proj_self σ ω hg hB,
    inner_cfcC_proj_self σ ω hg hB, sym_cfcC_proj σ ω hg hB (rl_site y) (rl_site x)] at h1
  rw [polP, polN, Measure.restrict_smul, Measure.restrict_smul, Measure.restrict_add, integral_smul_nnreal_measure,
    integral_smul_nnreal_measure, integral_add_measure (hi _) (hi _), ← h1]
  simp only [NNReal.smul_def, Complex.real_smul]
  push_cast
  ring

/-- The entries of the resolvent. -/
theorem inner_resolvent_eq (x y : Site3D) {z : ℂ} (hz : 0 < z.im) :
    ⟪siteBasis x, resolvent3D σ ω z (siteBasis y)⟫_ℂ =
      Bdry.cauchyT (polP σ ω x y) z - Bdry.cauchyT (polN σ ω x y) z := by
  have hg : Continuous fun l : ℝ => ((l : ℂ) - z)⁻¹ :=
    (Complex.continuous_ofReal.sub continuous_const).inv₀ (Bdry.sub_im_ne hz)
  have hC : ∀ l : ℝ, ‖((l : ℂ) - z)⁻¹‖ ≤ z.im⁻¹ := fun l => by
    rw [norm_inv]
    refine inv_anti₀ hz ?_
    have h := Complex.abs_im_le_norm ((l : ℂ) - z)
    rwa [Complex.sub_im, Complex.ofReal_im, zero_sub, abs_neg, abs_of_pos hz] at h
  have h1 := inner_cfcC_proj σ ω hg hC MeasurableSet.univ x y
  have h2 : spectralProj σ ω MeasurableSet.univ (siteBasis y) = siteBasis y := by
    have h := norm_sub_spectralProj σ ω MeasurableSet.univ (siteBasis y)
    have h3 := norm_spectralProj_sq σ ω MeasurableSet.univ.compl (siteBasis y)
    have h4 : (vectorMeasure σ ω (siteBasis y)).real univᶜ = 0 := by rw [compl_univ, measureReal_empty]
    rw [h4] at h3
    rw [(pow_eq_zero_iff two_ne_zero).1 h3] at h
    exact sub_eq_zero.1 (norm_eq_zero.1 h)
  rw [h2, Measure.restrict_univ, Measure.restrict_univ] at h1
  exact h1

/-- The entries of the unitary group on a spectral window. -/
theorem inner_evol_proj_eq (x y : Site3D) {B : Set ℝ} (hB : MeasurableSet B) (s : ℝ) :
    ⟪siteBasis x, Diffu.evol σ ω s (spectralProj σ ω hB (siteBasis y))⟫_ℂ =
      (∫ l in B, Complex.exp (-(Complex.I * s * l)) ∂(polP σ ω x y)) -
        ∫ l in B, Complex.exp (-(Complex.I * s * l)) ∂(polN σ ω x y) :=
  inner_cfcC_proj σ ω (Diffu.cont_ev s) (fun l => (Diffu.norm_ev s l).le) hB x y

/-- **Resolvent entries and time evolution through the same two finite measures.** -/
theorem exists_polar (x y : Site3D) : ∃ μ ν : Measure ℝ, IsFiniteMeasure μ ∧ IsFiniteMeasure ν ∧
    μ.real univ + ν.real univ ≤ 4 ∧
    (∀ z : ℂ, 0 < z.im → ⟪siteBasis x, resolvent3D σ ω z (siteBasis y)⟫_ℂ =
      Bdry.cauchyT μ z - Bdry.cauchyT ν z) ∧
    ∀ a b s : ℝ, a < b →
      ⟪siteBasis x, Diffu.evol σ ω s (spectralProj σ ω (measurableSet_Ioo (a := a) (b := b)) (siteBasis y))⟫_ℂ =
        (∫ l in Ioo a b, Complex.exp (-(Complex.I * s * l)) ∂μ) -
          ∫ l in Ioo a b, Complex.exp (-(Complex.I * s * l)) ∂ν :=
  ⟨polP σ ω x y, polN σ ω x y, inferInstance, inferInstance, pol_mass σ ω x y,
    fun _ hz => inner_resolvent_eq σ ω x y hz, fun _ _ s _ => inner_evol_proj_eq σ ω x y measurableSet_Ioo s⟩

end

end Anderson3D.Dens
