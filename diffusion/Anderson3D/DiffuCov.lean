import Anderson3D.DiffuOp

/-!
# Diffusion, analytic part: covariant random operators

`Covar X`: absolute values of matrix entries are covariant under translations. `lintegral_col_eq_row` is the trace
property `E ‖X e_y‖² = E ‖X* e_x‖²`. `comm σ F p s ω = [U_p, exp(-i s H)] F(H)` and
`rho2 σ F p s = E ‖[U_p, exp(-i s H)] F(H) e_0‖²` with
* `rho2_unitary`: the value does not change if `e_0` is replaced by `exp(-i r H) e_x`,
* `rho2_sub`: `rho2 s ≤ 2 rho2 r + 2 rho2 (r - s)`.

The use of this subadditive function follows D. Goel, "Gaussian random waves and random-matrix energy levels survive fractal disorder in 3D+ Anderson models", Section 4.
-/

namespace Anderson3D.Diffu

open MeasureTheory Set Filter Topology Anderson3D Anderson3D.Operator Anderson3D.VectorSpectral
open scoped InnerProductSpace ENNReal

noncomputable section

instance : IsProbabilityMeasure bernoulliMeasure3D := by unfold bernoulliMeasure3D; infer_instance

instance : MeasurableSpace Hilb3D := borel _
instance : BorelSpace Hilb3D := ⟨rfl⟩

/-- Composition lemma for families of operators; stated abstractly to keep unification cheap. -/
lemma cont_op {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z] {A : Z → Op3D}
    (h : Continuous fun p : Z × Hilb3D => A p.1 p.2) {a : Y → Z} {f : Y → Hilb3D} (ha : Continuous a)
    (hf : Continuous f) : Continuous fun y => A (a y) (f y) := h.comp (ha.prodMk hf)

/-- Translation of the potential. -/
def shiftC (v : Site3D) : Config3D → Config3D := relabC (Equiv.addRight v)

/-- Translation of vectors. -/
def shiftV (v : Site3D) : Hilb3D →ₗᵢ[ℂ] Hilb3D := relab (Equiv.addRight v)

lemma shiftV_apply (v : Site3D) (ψ : Hilb3D) (x : Site3D) : shiftV v ψ (x + v) = ψ x := by
  change ψ ((Equiv.addRight v).symm (x + v)) = ψ x
  exact congrArg _ ((Equiv.addRight v).symm_apply_apply x)

lemma shiftV_site (v x : Site3D) : shiftV v (siteBasis x) = siteBasis (x + v) := relab_site _ _

lemma mp_shiftC (v : Site3D) : MeasurePreserving (shiftC v) bernoulliMeasure3D bernoulliMeasure3D :=
  measurePreserving_relabC _

/-- Covariance of absolute values of matrix entries. -/
def Covar (X : Config3D → Op3D) : Prop :=
  ∀ v ω x y, ‖X (shiftC v ω) (siteBasis (y + v)) (x + v)‖ = ‖X ω (siteBasis y) x‖

lemma enorm_sq_eq_tsum (ψ : Hilb3D) : ‖ψ‖ₑ ^ 2 = ∑' x, ‖ψ x‖ₑ ^ 2 := by
  have h : ∀ (a : ℝ), 0 ≤ a → ENNReal.ofReal a ^ 2 = ENNReal.ofReal (a ^ 2) := fun a ha =>
    (ENNReal.ofReal_pow ha 2).symm
  rw [← ofReal_norm, h _ (norm_nonneg _), norm_sq_eq_tsum,
    ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) (summable_norm_sq ψ)]
  exact tsum_congr fun x => by rw [← ofReal_norm, h _ (norm_nonneg _)]

lemma measurable_coord (x : Site3D) : Measurable fun ψ : Hilb3D => ψ x := by
  have : (fun ψ : Hilb3D => ψ x) = fun ψ => ⟪siteBasis x, ψ⟫_ℂ := funext fun ψ => (inner_siteBasis_eq x ψ).symm
  rw [this]; exact (continuous_const.inner continuous_id).measurable

/-- Trace property. -/
theorem lintegral_col_eq_row {X : Config3D → Op3D} (hX : Covar X)
    (hm : ∀ x y, Measurable fun ω => X ω (siteBasis y) x) (x y : Site3D) :
    ∫⁻ ω, ‖X ω (siteBasis y)‖ₑ ^ 2 ∂bernoulliMeasure3D =
      ∫⁻ ω, ‖(star (X ω)) (siteBasis x)‖ₑ ^ 2 ∂bernoulliMeasure3D := by
  have hs : ∀ ω w, ‖(star (X ω)) (siteBasis x) w‖ₑ = ‖X ω (siteBasis w) x‖ₑ := fun ω w => by
    rw [← inner_siteBasis_eq w, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right,
      ← inner_conj_symm, inner_siteBasis_eq, ← ofReal_norm, ← ofReal_norm, RCLike.norm_conj]
  simp only [enorm_sq_eq_tsum, hs]
  rw [lintegral_tsum fun z => ((hm z y).enorm.pow_const 2).aemeasurable,
    lintegral_tsum fun w => ((hm x w).enorm.pow_const 2).aemeasurable,
    ← (Equiv.subLeft (y + x)).tsum_eq fun w => ∫⁻ ω, ‖X ω (siteBasis w) x‖ₑ ^ 2 ∂bernoulliMeasure3D]
  refine tsum_congr fun z => ?_
  rw [← (mp_shiftC (x - z)).lintegral_comp ((hm x _).enorm.pow_const 2)]
  refine lintegral_congr fun ω => ?_
  have h := hX (x - z) ω z y
  rw [show z + (x - z) = x by abel, show y + (x - z) = (Equiv.subLeft (y + x)) z by
    simp only [Equiv.subLeft_apply]; abel] at h
  rw [← ofReal_norm, ← ofReal_norm, h]

variable {σ : ℝ}

/-- `[U_p, exp(-i s H)] F(H)`. -/
def commF (σ : ℝ) (F : ℝ → ℂ) (p : Fin 3 → ℝ) (s : ℝ) (ω : Config3D) : Op3D :=
  (phase p * evol σ ω s - evol σ ω s * phase p) * cfcC F (ham3D σ ω)

lemma shift_cfcC (v : Site3D) (ω : Config3D) {g : ℝ → ℂ} (hg : Continuous g) (ψ : Hilb3D) :
    shiftV v (cfcC g (ham3D σ ω) ψ) = cfcC g (ham3D σ (shiftC v ω)) (shiftV v ψ) :=
  relab_cfcC (hop_add v) ω hg ψ

lemma phase_shift (p : Fin 3 → ℝ) (v : Site3D) (ψ : Hilb3D) :
    phase p (shiftV v ψ) = pw p v • shiftV v (phase p ψ) := by
  ext x
  obtain ⟨y, rfl⟩ : ∃ y, x = y + v := ⟨x - v, by abel⟩
  change pw p (y + v) * shiftV v ψ (y + v) = pw p v * shiftV v (phase p ψ) (y + v)
  rw [shiftV_apply, shiftV_apply, phase_apply, pw_add]; ring

lemma commF_shift {F : ℝ → ℂ} (hF : Continuous F) (p : Fin 3 → ℝ) (s : ℝ) (v : Site3D) (ω : Config3D)
    (ψ : Hilb3D) : commF σ F p s (shiftC v ω) (shiftV v ψ) = pw p v • shiftV v (commF σ F p s ω ψ) := by
  have h1 : ∀ φ, evol σ (shiftC v ω) s (shiftV v φ) = shiftV v (evol σ ω s φ) := fun φ =>
    (shift_cfcC v ω (cont_ev s) φ).symm
  change phase p (evol σ (shiftC v ω) s (cfcC F (ham3D σ (shiftC v ω)) (shiftV v ψ))) -
      evol σ (shiftC v ω) s (phase p (cfcC F (ham3D σ (shiftC v ω)) (shiftV v ψ))) =
    pw p v • shiftV v (phase p (evol σ ω s (cfcC F (ham3D σ ω) ψ)) - evol σ ω s (phase p (cfcC F (ham3D σ ω) ψ)))
  rw [← shift_cfcC v ω hF, h1, phase_shift, phase_shift, map_smul, h1, map_sub, smul_sub]

/-- `[U_p, exp(-i s H)] F(H) g(H)` is covariant. -/
lemma covar_commF {F g : ℝ → ℂ} (hF : Continuous F) (hg : Continuous g) (p : Fin 3 → ℝ) (s : ℝ) :
    Covar fun ω => commF σ F p s ω * cfcC g (ham3D σ ω) := by
  intro v ω x y
  change ‖commF σ F p s (shiftC v ω) (cfcC g (ham3D σ (shiftC v ω)) (siteBasis (y + v))) (x + v)‖ = _
  rw [← shiftV_site, ← shift_cfcC v ω hg, commF_shift hF]
  change ‖pw p v * shiftV v (commF σ F p s ω (cfcC g (ham3D σ ω) (siteBasis y))) (x + v)‖ = _
  rw [shiftV_apply, norm_mul, norm_pw, one_mul]; rfl

lemma continuous_cfcC₂ {F : ℝ → ℂ} (hF : Continuous F) :
    Continuous fun p : Config3D × Hilb3D => cfcC F (ham3D σ p.1) p.2 := by
  have h1 : Continuous (Function.uncurry fun _ : Unit => F) := hF.comp continuous_snd
  have h2 : Continuous fun p : Config3D × Hilb3D => ((), p) := Continuous.prodMk_right ()
  have h := Continuous.comp (continuous_cfcC_apply σ h1) h2
  simp only [Function.comp_def] at h
  exact h

lemma continuous_evol₂ : Continuous fun p : (ℝ × Config3D) × Hilb3D => evol σ p.1.2 p.1.1 p.2 := by
  have h2 : Continuous fun p : (ℝ × Config3D) × Hilb3D => (p.1.1, p.1.2, p.2) := by fun_prop
  have h := Continuous.comp (continuous_evol_apply σ) h2
  simp only [Function.comp_def] at h
  exact h

lemma continuous_commF {F : ℝ → ℂ} (hF : Continuous F) (p : Fin 3 → ℝ) :
    Continuous fun q : (ℝ × Config3D) × Hilb3D => commF σ F p q.1.1 q.1.2 q.2 := by
  have h1 : Continuous fun q : (ℝ × Config3D) × Hilb3D => cfcC F (ham3D σ q.1.2) q.2 :=
    cont_op (A := fun ω => cfcC F (ham3D σ ω)) (continuous_cfcC₂ hF) (continuous_snd.comp continuous_fst) continuous_snd
  have h2 : Continuous fun q : (ℝ × Config3D) × Hilb3D => evol σ q.1.2 q.1.1 (cfcC F (ham3D σ q.1.2) q.2) :=
    cont_op (A := fun z : ℝ × Config3D => evol σ z.2 z.1) continuous_evol₂ continuous_fst h1
  have h3 : Continuous fun q : (ℝ × Config3D) × Hilb3D => evol σ q.1.2 q.1.1 (phase p (cfcC F (ham3D σ q.1.2) q.2)) :=
    cont_op (A := fun z : ℝ × Config3D => evol σ z.2 z.1) continuous_evol₂ continuous_fst ((phase p).continuous.comp h1)
  exact ((phase p).continuous.comp h2).sub h3

lemma meas_commF {F : ℝ → ℂ} (hF : Continuous F) (p : Fin 3 → ℝ) (s : ℝ) {f : Config3D → Hilb3D} (hf : Continuous f) :
    Measurable fun ω => commF σ F p s ω (f ω) :=
  (cont_op (A := fun z : ℝ × Config3D => commF σ F p z.1 z.2) (a := fun ω => (s, ω)) (continuous_commF hF p)
    (Continuous.prodMk continuous_const continuous_id) hf).measurable

/-- `E ‖[U_p, exp(-i s H)] F(H) e_0‖²`. -/
def rho2 (σ : ℝ) (F : ℝ → ℂ) (p : Fin 3 → ℝ) (s : ℝ) : ℝ≥0∞ :=
  ∫⁻ ω, ‖commF σ F p s ω (siteBasis 0)‖ₑ ^ 2 ∂bernoulliMeasure3D

lemma rho2_unitary {F : ℝ → ℂ} (hF : Continuous F) (p : Fin 3 → ℝ) (s r : ℝ) (x : Site3D) :
    ∫⁻ ω, ‖commF σ F p s ω (evol σ ω r (siteBasis x))‖ₑ ^ 2 ∂bernoulliMeasure3D = rho2 σ F p s := by
  have hm : ∀ (g : ℝ → ℂ), Continuous g → ∀ x y, Measurable fun ω =>
      (commF σ F p s ω * cfcC g (ham3D σ ω)) (siteBasis y) x := fun g hg x y =>
by
    have h := meas_commF (σ := σ) hF p s (continuous_cfcC_apply₀ σ hg (siteBasis y))
    have h2 := (measurable_coord x).comp h
    simp only [Function.comp_def] at h2
    exact h2
  have h1 := lintegral_col_eq_row (covar_commF hF (cont_ev r) p s) (hm _ (cont_ev r)) 0 x
  have h2 := lintegral_col_eq_row (covar_commF hF (continuous_const (y := (1 : ℂ))) p s)
    (hm _ continuous_const) 0 0
  have e : ∀ ω, cfcC (fun _ => (1 : ℂ)) (ham3D σ ω) = 1 := fun ω => by
    rw [cfcC_const 1 (isSelfAdjoint_ham3D σ ω), one_smul]
  have e2 : ∀ ω, cfcC (fun l : ℝ => Complex.exp (-(Complex.I * (r : ℂ) * (l : ℂ)))) (ham3D σ ω) = evol σ ω r :=
    fun ω => rfl
  simp only [e, mul_one] at h2
  simp only [e2, star_mul, star_evol, mul_apply_eq_comp] at h1
  rw [rho2, h2]
  refine h1.trans (lintegral_congr fun ω => ?_)
  rw [← ofReal_norm, norm_evol_apply, ofReal_norm]

lemma commF_evol {F : ℝ → ℂ} (hF : Continuous F) (p : Fin 3 → ℝ) (s r : ℝ) (ω : Config3D) :
    commF σ F p (s + r) ω = evol σ ω s * commF σ F p r ω + commF σ F p s ω * evol σ ω r := by
  have hc : cfcC F (ham3D σ ω) * evol σ ω r = evol σ ω r * cfcC F (ham3D σ ω) := cfcC_comm ω hF (cont_ev r)
  simp only [commF, evol_add]
  rw [mul_assoc (phase p * evol σ ω s - _) _ (evol σ ω r), hc]
  have e1 : ∀ a b c d f : Op3D, (a * (b * c) - b * c * a) * d = b * ((a * c - c * a) * d) + (a * b - b * a) * (c * d) := by
    intro a b c d f
    simp only [sub_mul, mul_sub, mul_assoc]; abel
  exact e1 _ _ _ _ 0

lemma commF_zero (F : ℝ → ℂ) (p : Fin 3 → ℝ) (ω : Config3D) : commF σ F p 0 ω = 0 := by
  rw [commF, evol_zero, mul_one, one_mul, sub_self, zero_mul]

lemma rho2_neg {F : ℝ → ℂ} (hF : Continuous F) (p : Fin 3 → ℝ) (s : ℝ) :
    rho2 σ F p (-s) = rho2 σ F p s := by
  rw [← rho2_unitary hF p s (-s) 0, rho2]
  refine lintegral_congr fun ω => ?_
  have h := commF_evol (σ := σ) hF p s (-s) ω
  rw [add_neg_cancel, commF_zero] at h
  have h2 : commF σ F p s ω (evol σ ω (-s) (siteBasis 0)) = -(evol σ ω s (commF σ F p (-s) ω (siteBasis 0))) :=
    eq_neg_of_add_eq_zero_right (congrArg (fun A : Op3D => A (siteBasis 0)) h).symm
  rw [h2, enorm_neg, ← ofReal_norm, ← ofReal_norm, norm_evol_apply]

lemma enorm_add_sq_le {E : Type*} [SeminormedAddCommGroup E] (a b : E) : ‖a + b‖ₑ ^ 2 ≤ 2 * ‖a‖ₑ ^ 2 + 2 * ‖b‖ₑ ^ 2 := by
  have h : ‖a + b‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := by
    nlinarith [norm_add_le a b, norm_nonneg a, norm_nonneg b, norm_nonneg (a + b), sq_nonneg (‖a‖ - ‖b‖)]
  have h2 := ENNReal.ofReal_le_ofReal h
  rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (by norm_num),
    ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_pow (norm_nonneg _), ENNReal.ofReal_pow (norm_nonneg _),
    ENNReal.ofReal_pow (norm_nonneg _)] at h2
  simpa [ofReal_norm] using h2

theorem rho2_sub {F : ℝ → ℂ} (hF : Continuous F) (p : Fin 3 → ℝ) (s r : ℝ) :
    rho2 σ F p s ≤ 2 * rho2 σ F p r + 2 * rho2 σ F p (r - s) := by
  have hm : ∀ {t : ℝ} {f : Config3D → Hilb3D}, Continuous f →
      Measurable fun ω => ‖commF σ F p t ω (f ω)‖ₑ ^ 2 := fun {t f} hf => (meas_commF hF p t hf).enorm.pow_const 2
  have hev : Continuous fun ω => evol σ ω r (siteBasis 0) := continuous_cfcC_apply₀ σ (cont_ev r) _
  rw [← neg_sub s r, rho2_neg hF, ← rho2_unitary hF p (s - r) r 0, rho2, rho2,
    ← lintegral_const_mul _ (hm continuous_const), ← lintegral_const_mul _ (hm hev),
    ← lintegral_add_left ((hm continuous_const).const_mul _)]
  refine lintegral_mono fun ω => ?_
  have h := congrArg (fun A : Op3D => A (siteBasis 0)) (commF_evol (σ := σ) hF p (s - r) r ω)
  rw [sub_add_cancel] at h
  have h2 : commF σ F p s ω (siteBasis 0) =
    evol σ ω (s - r) (commF σ F p r ω (siteBasis 0)) + commF σ F p (s - r) ω (evol σ ω r (siteBasis 0)) := h
  have h3 := enorm_add_sq_le (evol σ ω (s - r) (commF σ F p r ω (siteBasis 0)))
    (commF σ F p (s - r) ω (evol σ ω r (siteBasis 0)))
  rw [← h2, ← ofReal_norm (evol σ ω (s - r) _), norm_evol_apply, ofReal_norm] at h3
  exact h3

end

end Anderson3D.Diffu
