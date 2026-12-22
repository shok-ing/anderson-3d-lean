import Anderson3D.MomTimeIface

/-!
# Time transfer: operator norms of `F(H)` and of the difference quotient

For `F x = ∫ g τ e^{i τ x} dτ` (`SRep F g`) and a Hermitian `H`:

* `op0_fn`, `op1_fn`, `op2_fn`: `‖F(H)‖`, `‖[X, F(H)]‖`, `‖[X, [X, F(H)]]‖` through moments of `g`, given bounds on
  `[X, e^{i τ H}]` and `[X, [X, e^{i τ H}]]`;
* `qf_mul`: `(x - E) qf g E x = F x - F E`;
* `opq0`, `opq1`, `opq2`: the same three bounds for the difference quotient `qf g E` at `H`.
-/

set_option linter.unusedSectionVars false

namespace Anderson3D.MomTime

open Finset Matrix MeasureTheory AndersonTools.Traces Anderson3D.Msd Anderson3D.Damp
open scoped BigOperators ComplexOrder

noncomputable section

variable {n : Type*} [Fintype n] [DecidableEq n]

/-! ### General tools -/

/-- Operator norm of an entrywise integral over any measure, with almost-everywhere bounds. -/
lemma opNormLe_integral_ae {α : Type*} [MeasurableSpace α] {μ : Measure α} {A : Matrix n n ℂ}
    {B : α → Matrix n n ℂ} {g : α → ℂ} {β : α → ℝ}
    (hA : ∀ a b, A a b = ∫ t, g t * B t a b ∂μ) (hB : ∀ᵐ t ∂μ, OpNormLe (B t) (β t))
    (hg : AEStronglyMeasurable g μ) (hBm : ∀ a b, AEStronglyMeasurable (fun t => B t a b) μ)
    (hint : Integrable (fun t => ‖g t‖ * β t) μ) : OpNormLe A (∫ t, ‖g t‖ * β t ∂μ) := by
  refine opNormLe_of_inner (integral_nonneg_of_ae (hB.mono fun t ht => mul_nonneg (norm_nonneg _) ht.1))
    fun u w => ?_
  have hi : ∀ a b, Integrable (fun t => star (u a) * (g t * B t a b) * w b) μ := fun a b => by
    have h1 : Integrable (fun t => g t * B t a b) μ := by
      refine hint.mono' (hg.mul (hBm a b)) (hB.mono fun t ht => ?_)
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (entry_le ht a b) (norm_nonneg _)
    exact (h1.const_mul _).mul_const _
  have e1 : cInner u (A *ᵥ w) = ∫ t, g t * cInner u (B t *ᵥ w) ∂μ := by
    rw [cInner_mulVec_eq]
    simp only [hA]
    have e2 : ∀ t, g t * cInner u (B t *ᵥ w) = ∑ a, ∑ b, star (u a) * (g t * B t a b) * w b := fun t => by
      rw [cInner_mulVec_eq, Finset.mul_sum]
      refine sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum]
      exact sum_congr rfl fun b _ => by ring
    simp only [e2]
    rw [integral_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ => hi a b]
    refine sum_congr rfl fun a _ => ?_
    rw [integral_finsetSum _ fun b _ => hi a b]
    refine sum_congr rfl fun b _ => ?_
    rw [integral_mul_const, integral_const_mul]
  rw [e1]
  calc ‖∫ t, g t * cInner u (B t *ᵥ w) ∂μ‖ ≤ ∫ t, ‖g t‖ * β t * (vecNorm u * vecNorm w) ∂μ := by
        refine norm_integral_le_of_norm_le (hint.mul_const _) (hB.mono fun t ht => ?_)
        rw [norm_mul, mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
        refine (norm_cInner_le _ _).trans ?_
        calc vecNorm u * vecNorm (B t *ᵥ w) ≤ vecNorm u * (β t * vecNorm w) :=
              mul_le_mul_of_nonneg_left (ht.2 w) (vecNorm_nonneg u)
          _ = β t * (vecNorm u * vecNorm w) := by ring
    _ = (∫ t, ‖g t‖ * β t ∂μ) * vecNorm u * vecNorm w := by rw [integral_mul_const]; ring

/-- The commutator with `X` of an entrywise integral is the entrywise integral of the commutators. -/
lemma cm_entry {α : Type*} [MeasurableSpace α] {μ : Measure α} {A : Matrix n n ℂ} {g : α → ℂ}
    {B : α → Matrix n n ℂ} (hA : ∀ a b, A a b = ∫ t, g t * B t a b ∂μ) (X : n → ℝ) (a b : n) :
    cm X A a b = ∫ t, g t * cm X (B t) a b ∂μ := by
  show ((X a - X b : ℝ) : ℂ) * A a b = ∫ t, g t * (((X a - X b : ℝ) : ℂ) * B t a b) ∂μ
  rw [hA, ← integral_const_mul]
  exact integral_congr_ae (Filter.Eventually.of_forall fun t => by ring)

lemma cont_cm {B : ℝ → Matrix n n ℂ} (h : ∀ a b, Continuous fun t => B t a b) (X : n → ℝ) (a b : n) :
    Continuous fun t => cm X (B t) a b := by
  show Continuous fun t => ((X a - X b : ℝ) : ℂ) * B t a b
  exact continuous_const.mul (h a b)

lemma cm_smul (X : n → ℝ) (c : ℂ) (A : Matrix n n ℂ) : cm X (c • A) = c • cm X A := by
  funext a b
  simp only [cm, Matrix.smul_apply, smul_eq_mul]
  ring

lemma norm_I_mul_ofReal (τ : ℝ) : ‖Complex.I * (τ : ℂ)‖ = |τ| := by
  rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]

lemma int_congr_eq {f h : ℝ → ℝ} (e : ∀ τ, f τ = h τ) : ∫ τ, f τ = ∫ τ, h τ :=
  integral_congr_ae (Filter.Eventually.of_forall e)

variable {H : Matrix n n ℂ} (hH : H.IsHermitian)

/-- `fn_integral` over any measure. -/
lemma fn_integral_gen {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : ℝ → ℂ} {g : α → ℂ}
    {φ : α → ℝ → ℂ} (hf : ∀ k, f (hH.eigenvalues k) = ∫ t, g t * φ t (hH.eigenvalues k) ∂μ)
    (hi : ∀ k, Integrable (fun t => g t * φ t (hH.eigenvalues k)) μ) (a b : n) :
    fn hH f a b = ∫ t, g t * fn hH (φ t) a b ∂μ := by
  rw [fn_apply]
  simp only [fn_apply, Finset.mul_sum, hf]
  rw [integral_finsetSum _ fun k _ => ?_]
  · refine sum_congr rfl fun k _ => ?_
    rw [← integral_const_mul, ← integral_mul_const]
    congr 1
    funext t
    ring
  · have := ((hi k).const_mul (Um hH a k)).mul_const (star (Um hH b k))
    refine this.congr (Filter.Eventually.of_forall fun t => ?_)
    simp only
    ring

/-! ### Moments of `g` -/

variable {F g : ℝ → ℂ}

lemma mom_int (hF : SRep F g) {k : ℕ} (hk : k ≤ 6) : Integrable fun τ => |τ| ^ k * ‖g τ‖ := by
  refine hF.2.1.mono' ((continuous_abs.pow k).aestronglyMeasurable.mul hF.1.norm.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun τ => ?_)
  have h1 : |τ| ^ k ≤ (1 + |τ|) ^ 6 :=
    (pow_le_pow_left₀ (abs_nonneg τ) (by linarith) k).trans (pow_le_pow_right₀ (by linarith [abs_nonneg τ]) hk)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_right h1 (norm_nonneg _)

lemma int_of_eq (hF : SRep F g) {f : ℝ → ℝ} {k m : ℕ} (hk : k ≤ 6) (hm : m ≤ 6) (c d : ℝ)
    (h : ∀ τ, f τ = |τ| ^ k * ‖g τ‖ * c + |τ| ^ m * ‖g τ‖ * d) : Integrable f :=
  (((mom_int hF hk).mul_const c).add ((mom_int hF hm).mul_const d)).congr
    (Filter.Eventually.of_forall fun τ => (h τ).symm)

lemma int_exp (hF : SRep F g) (x : ℝ) : Integrable fun τ => g τ * Complex.exp (Complex.I * ((τ * x : ℝ) : ℂ)) :=
  hF.1.norm.mono' (hF.1.aestronglyMeasurable.mul
    (by fun_prop : Continuous fun τ : ℝ => Complex.exp (Complex.I * ((τ * x : ℝ) : ℂ))).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun τ => by rw [norm_mul, norm_exp_I_mul, mul_one])

lemma fn_eq (hF : SRep F g) (a b : n) : fn hH F a b = ∫ τ, g τ * ev hH τ a b :=
  fn_integral hH (φ := fun τ x => Complex.exp (Complex.I * ((τ * x : ℝ) : ℂ))) (fun _ => hF.2.2 _)
    (fun _ => int_exp hF _) a b

/-! ### `F(H)` -/

variable (X : n → ℝ) {c₁ c₂ : ℝ}

theorem op0_fn (hF : SRep F g) : OpNormLe (fn hH F) (∫ τ, ‖g τ‖) := by
  have h := opNormLe_integral_ae (μ := volume) (B := fun τ => ev hH τ) (β := fun _ => 1) (fn_eq hH hF)
    (Filter.Eventually.of_forall fun τ => opNormLe_ev hH τ) hF.1.aestronglyMeasurable
    (fun a b => (continuous_ev_entry hH a b).aestronglyMeasurable)
    (int_of_eq hF (k := 0) (m := 0) (by norm_num) (by norm_num) 1 0 fun τ => by ring)
  convert h using 1
  exact int_congr_eq fun τ => (mul_one _).symm

theorem op1_fn (hb1 : ∀ τ, OpNormLe (cm X (ev hH τ)) (|τ| * c₁)) (hF : SRep F g) :
    OpNormLe (cm X (fn hH F)) (c₁ * ∫ τ, |τ| * ‖g τ‖) := by
  have h := opNormLe_integral_ae (μ := volume) (B := fun τ => cm X (ev hH τ)) (β := fun τ => |τ| * c₁)
    (cm_entry (fn_eq hH hF) X) (Filter.Eventually.of_forall hb1) hF.1.aestronglyMeasurable
    (fun a b => (cont_cm (continuous_ev_entry hH) X a b).aestronglyMeasurable)
    (int_of_eq hF (k := 1) (m := 0) (by norm_num) (by norm_num) c₁ 0 fun τ => by ring)
  convert h using 1
  rw [← integral_const_mul]
  exact int_congr_eq fun τ => by ring

theorem op2_fn (hb2 : ∀ τ, OpNormLe (cm X (cm X (ev hH τ))) (τ ^ 2 * c₁ ^ 2 + |τ| * c₂)) (hF : SRep F g) :
    OpNormLe (cm X (cm X (fn hH F))) (∫ τ, (τ ^ 2 * c₁ ^ 2 + |τ| * c₂) * ‖g τ‖) := by
  have h := opNormLe_integral_ae (μ := volume) (B := fun τ => cm X (cm X (ev hH τ)))
    (β := fun τ => τ ^ 2 * c₁ ^ 2 + |τ| * c₂)
    (cm_entry (cm_entry (fn_eq hH hF) X) X) (Filter.Eventually.of_forall hb2) hF.1.aestronglyMeasurable
    (fun a b => (cont_cm (cont_cm (continuous_ev_entry hH) X) X a b).aestronglyMeasurable)
    (int_of_eq hF (k := 2) (m := 1) (by norm_num) (by norm_num) (c₁ ^ 2) c₂ fun τ => by
      rw [← sq_abs τ]; ring)
  convert h using 1
  exact int_congr_eq fun τ => by ring

/-! ### The difference quotient -/

lemma ftc_key (τ E x : ℝ) :
    ((x - E : ℝ) : ℂ) * ((Complex.I * τ) *
      ∫ u in (0 : ℝ)..1, Complex.exp (Complex.I * ((τ * (E + u * (x - E)) : ℝ) : ℂ))) =
      Complex.exp (Complex.I * ((τ * x : ℝ) : ℂ)) - Complex.exp (Complex.I * ((τ * E : ℝ) : ℂ)) := by
  rw [← mul_assoc, ← intervalIntegral.integral_const_mul]
  have hd : ∀ u ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt
      (fun u : ℝ => Complex.exp (Complex.I * ((τ * (E + u * (x - E)) : ℝ) : ℂ)))
      (((x - E : ℝ) : ℂ) * (Complex.I * τ) * Complex.exp (Complex.I * ((τ * (E + u * (x - E)) : ℝ) : ℂ))) u := by
    intro u _
    have h1 : HasDerivAt (fun u : ℝ => τ * (E + u * (x - E))) (τ * (x - E)) u := by
      have := (((hasDerivAt_id' u).mul_const (x - E)).const_add E).const_mul τ
      convert this using 1
      ring
    have h2 := (h1.ofReal_comp.const_mul Complex.I).cexp
    convert h2 using 1
    push_cast
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (Continuous.intervalIntegrable (by fun_prop) _ _)]
  rw [show τ * (E + 1 * (x - E)) = τ * x by ring, show τ * (E + 0 * (x - E)) = τ * E by ring]

theorem qf_mul (hF : SRep F g) (E x : ℝ) : ((x - E : ℝ) : ℂ) * qf g E x = F x - F E := by
  rw [qf, ← integral_const_mul, hF.2.2 x, hF.2.2 E, ← integral_sub (int_exp hF x) (int_exp hF E)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun τ => ?_)
  beta_reduce
  rw [← mul_sub, ← ftc_key τ E x]
  ring

/-- The inner integral of `qf`. -/
def srepK (E τ y : ℝ) : ℂ := ∫ u in (0 : ℝ)..1, Complex.exp (Complex.I * ((τ * (E + u * (y - E)) : ℝ) : ℂ))

/-- The inner integral of `qf`, at `H`. -/
def srepKm (E τ : ℝ) : Matrix n n ℂ := fn hH (srepK E τ)

lemma norm_srepK_le (E τ y : ℝ) : ‖srepK E τ y‖ ≤ 1 :=
  calc ‖srepK E τ y‖ ≤ 1 * |(1 : ℝ) - 0| :=
        intervalIntegral.norm_integral_le_of_norm_le_const fun _ _ => (norm_exp_I_mul _).le
    _ = 1 := by norm_num

lemma cont_srepK (E y : ℝ) : Continuous fun τ => srepK E τ y := by
  have h : Continuous fun p : ℝ × ℝ => Complex.exp (Complex.I * ((p.1 * (E + p.2 * (y - E)) : ℝ) : ℂ)) := by
    fun_prop
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun τ u => Complex.exp (Complex.I * ((τ * (E + u * (y - E)) : ℝ) : ℂ))) h 0 1

lemma srepKm_entry (E τ : ℝ) (a b : n) :
    srepKm hH E τ a b = ∫ u in Set.Ioc (0 : ℝ) 1,
      Complex.exp (Complex.I * ((τ * ((1 - u) * E) : ℝ) : ℂ)) * ev hH (τ * u) a b :=
  fn_integral_gen hH (μ := volume.restrict (Set.Ioc (0 : ℝ) 1))
    (g := fun u => Complex.exp (Complex.I * ((τ * ((1 - u) * E) : ℝ) : ℂ)))
    (φ := fun u x => Complex.exp (Complex.I * (((τ * u) * x : ℝ) : ℂ)))
    (fun k => by
      rw [srepK, intervalIntegral.integral_of_le zero_le_one]
      refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
      beta_reduce
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring)
    (fun _ => Continuous.integrableOn_Ioc (by fun_prop)) a b

lemma unit_int (τ E C : ℝ) : Integrable (fun u : ℝ => ‖Complex.exp (Complex.I * ((τ * ((1 - u) * E) : ℝ) : ℂ))‖ * C)
    (volume.restrict (Set.Ioc (0 : ℝ) 1)) :=
  Continuous.integrableOn_Ioc (by fun_prop)

lemma unit_val (τ E C : ℝ) :
    ∫ u in Set.Ioc (0 : ℝ) 1, ‖Complex.exp (Complex.I * ((τ * ((1 - u) * E) : ℝ) : ℂ))‖ * C = C := by
  simp only [norm_exp_I_mul, one_mul]
  simp

lemma unit_meas (τ E : ℝ) : AEStronglyMeasurable (fun u : ℝ => Complex.exp (Complex.I * ((τ * ((1 - u) * E) : ℝ) : ℂ)))
    (volume.restrict (Set.Ioc (0 : ℝ) 1)) :=
  (by fun_prop : Continuous fun u : ℝ => Complex.exp (Complex.I * ((τ * ((1 - u) * E) : ℝ) : ℂ))).aestronglyMeasurable

lemma cont_ev_scaled (τ : ℝ) (a b : n) : Continuous fun u => ev hH (τ * u) a b :=
  (continuous_ev_entry hH a b).comp (continuous_const.mul continuous_id)

lemma srepKm_op0 (E τ : ℝ) : OpNormLe (srepKm hH E τ) 1 := by
  have h := opNormLe_integral_ae (μ := volume.restrict (Set.Ioc (0 : ℝ) 1)) (B := fun u => ev hH (τ * u))
    (β := fun _ => 1) (srepKm_entry hH E τ) (Filter.Eventually.of_forall fun _ => opNormLe_ev hH _)
    (unit_meas τ E) (fun a b => (cont_ev_scaled hH τ a b).aestronglyMeasurable) (unit_int τ E 1)
  rwa [unit_val] at h

lemma c1_nonneg (hb1 : ∀ τ, OpNormLe (cm X (ev hH τ)) (|τ| * c₁)) : 0 ≤ c₁ := by
  have := (hb1 1).1
  simpa using this

lemma c2_nonneg (hb2 : ∀ τ, OpNormLe (cm X (cm X (ev hH τ))) (τ ^ 2 * c₁ ^ 2 + |τ| * c₂)) : 0 ≤ c₂ := by
  by_contra! hc
  have hpos : 0 < c₁ ^ 2 + 1 := by positivity
  have ht : 0 < -c₂ / (2 * (c₁ ^ 2 + 1)) := div_pos (by linarith) (by positivity)
  have h1 := (hb2 (-c₂ / (2 * (c₁ ^ 2 + 1)))).1
  rw [abs_of_pos ht] at h1
  have h2 : -c₂ / (2 * (c₁ ^ 2 + 1)) * (c₁ ^ 2 + 1) = -c₂ / 2 := by
    field_simp
  have h3 : -c₂ / (2 * (c₁ ^ 2 + 1)) * c₁ ^ 2 + c₂ < 0 := by nlinarith
  have h4 : -c₂ / (2 * (c₁ ^ 2 + 1)) * (-c₂ / (2 * (c₁ ^ 2 + 1)) * c₁ ^ 2 + c₂) < 0 := mul_neg_of_pos_of_neg ht h3
  nlinarith

lemma srepKm_op1 (hb1 : ∀ τ, OpNormLe (cm X (ev hH τ)) (|τ| * c₁)) (E τ : ℝ) :
    OpNormLe (cm X (srepKm hH E τ)) (|τ| * c₁) := by
  have hc := c1_nonneg hH X hb1
  have h := opNormLe_integral_ae (μ := volume.restrict (Set.Ioc (0 : ℝ) 1)) (B := fun u => cm X (ev hH (τ * u)))
    (β := fun _ => |τ| * c₁) (cm_entry (srepKm_entry hH E τ) X)
    (ae_restrict_of_forall_mem measurableSet_Ioc fun u hu => opNormLe_mono (hb1 (τ * u)) (by
      rw [abs_mul, abs_of_pos hu.1]
      exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (abs_nonneg τ) hu.2) hc))
    (unit_meas τ E) (fun a b => (cont_cm (cont_ev_scaled hH τ) X a b).aestronglyMeasurable) (unit_int τ E _)
  rwa [unit_val] at h

lemma srepKm_op2 (hb2 : ∀ τ, OpNormLe (cm X (cm X (ev hH τ))) (τ ^ 2 * c₁ ^ 2 + |τ| * c₂)) (E τ : ℝ) :
    OpNormLe (cm X (cm X (srepKm hH E τ))) (τ ^ 2 * c₁ ^ 2 + |τ| * c₂) := by
  have hc := c2_nonneg hH X hb2
  have h := opNormLe_integral_ae (μ := volume.restrict (Set.Ioc (0 : ℝ) 1))
    (B := fun u => cm X (cm X (ev hH (τ * u))))
    (β := fun _ => τ ^ 2 * c₁ ^ 2 + |τ| * c₂) (cm_entry (cm_entry (srepKm_entry hH E τ) X) X)
    (ae_restrict_of_forall_mem measurableSet_Ioc fun u hu => opNormLe_mono (hb2 (τ * u)) (by
      rw [abs_mul, abs_of_pos hu.1]
      have hu2 : u ^ 2 ≤ 1 := by nlinarith [hu.1, hu.2]
      have e : (τ * u) ^ 2 * c₁ ^ 2 + |τ| * u * c₂ = (τ ^ 2 * c₁ ^ 2) * u ^ 2 + (|τ| * c₂) * u := by ring
      rw [e]
      nlinarith [mul_le_mul_of_nonneg_left hu2 (by positivity : (0 : ℝ) ≤ τ ^ 2 * c₁ ^ 2),
        mul_le_mul_of_nonneg_left hu.2 (mul_nonneg (abs_nonneg τ) hc)]))
    (unit_meas τ E) (fun a b => (cont_cm (cont_cm (cont_ev_scaled hH τ) X) X a b).aestronglyMeasurable)
    (unit_int τ E _)
  rwa [unit_val] at h

lemma qf_fn_entry (hF : SRep F g) (E : ℝ) (a b : n) :
    fn hH (qf g E) a b = ∫ τ, g τ * fn hH (fun y => (Complex.I * τ) * srepK E τ y) a b := by
  refine fn_integral hH (φ := fun τ y => (Complex.I * τ) * srepK E τ y) (fun _ => ?_) (fun k => ?_) a b
  · simp only [qf, srepK, mul_assoc]
  · refine (mom_int hF (k := 1) (by norm_num)).mono' (hF.1.aestronglyMeasurable.mul
      ((continuous_const.mul Complex.continuous_ofReal).mul (cont_srepK E _)).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun τ => ?_)
    rw [norm_mul, norm_mul, norm_I_mul_ofReal, pow_one]
    calc ‖g τ‖ * (|τ| * ‖srepK E τ (hH.eigenvalues k)‖) ≤ ‖g τ‖ * (|τ| * 1) := by
          gcongr
          exact norm_srepK_le E τ _
      _ = |τ| * ‖g τ‖ := by ring

lemma cont_qB (E : ℝ) (a b : n) : Continuous fun τ : ℝ => fn hH (fun y => (Complex.I * τ) * srepK E τ y) a b :=
  continuous_fn_entry hH (φ := fun τ y => (Complex.I * τ) * srepK E τ y)
    (fun _ => (continuous_const.mul Complex.continuous_ofReal).mul (cont_srepK E _)) a b

lemma qB_eq (E τ : ℝ) : fn hH (fun y => (Complex.I * τ) * srepK E τ y) = (Complex.I * τ) • srepKm hH E τ :=
  fn_smul hH _ _

theorem opq0 (hF : SRep F g) (E : ℝ) : OpNormLe (fn hH (qf g E)) (∫ τ, |τ| * ‖g τ‖) := by
  have h := opNormLe_integral_ae (μ := volume) (B := fun τ : ℝ => fn hH (fun y => (Complex.I * τ) * srepK E τ y))
    (β := fun τ => |τ|) (qf_fn_entry hH hF E)
    (Filter.Eventually.of_forall fun τ => by
      rw [qB_eq]
      have := opNormLe_smul (Complex.I * τ) (srepKm_op0 hH E τ)
      rwa [norm_I_mul_ofReal, mul_one] at this)
    hF.1.aestronglyMeasurable (fun a b => (cont_qB hH E a b).aestronglyMeasurable)
    (int_of_eq hF (k := 1) (m := 0) (by norm_num) (by norm_num) 1 0 fun τ => by ring)
  convert h using 1
  exact int_congr_eq fun τ => by ring

theorem opq1 (hb1 : ∀ τ, OpNormLe (cm X (ev hH τ)) (|τ| * c₁)) (hF : SRep F g) (E : ℝ) :
    OpNormLe (cm X (fn hH (qf g E))) (c₁ * ∫ τ, τ ^ 2 * ‖g τ‖) := by
  have h := opNormLe_integral_ae (μ := volume)
    (B := fun τ : ℝ => cm X (fn hH (fun y => (Complex.I * τ) * srepK E τ y)))
    (β := fun τ => |τ| * (|τ| * c₁)) (cm_entry (qf_fn_entry hH hF E) X)
    (Filter.Eventually.of_forall fun τ => by
      rw [qB_eq, cm_smul]
      have := opNormLe_smul (Complex.I * τ) (srepKm_op1 hH X hb1 E τ)
      rwa [norm_I_mul_ofReal] at this)
    hF.1.aestronglyMeasurable (fun a b => (cont_cm (cont_qB hH E) X a b).aestronglyMeasurable)
    (int_of_eq hF (k := 2) (m := 0) (by norm_num) (by norm_num) c₁ 0 fun τ => by ring)
  convert h using 1
  rw [← integral_const_mul]
  exact int_congr_eq fun τ => by rw [← sq_abs τ]; ring

theorem opq2 (hb2 : ∀ τ, OpNormLe (cm X (cm X (ev hH τ))) (τ ^ 2 * c₁ ^ 2 + |τ| * c₂)) (hF : SRep F g) (E : ℝ) :
    OpNormLe (cm X (cm X (fn hH (qf g E)))) (∫ τ, (|τ| ^ 3 * c₁ ^ 2 + τ ^ 2 * c₂) * ‖g τ‖) := by
  have h := opNormLe_integral_ae (μ := volume)
    (B := fun τ : ℝ => cm X (cm X (fn hH (fun y => (Complex.I * τ) * srepK E τ y))))
    (β := fun τ => |τ| * (τ ^ 2 * c₁ ^ 2 + |τ| * c₂)) (cm_entry (cm_entry (qf_fn_entry hH hF E) X) X)
    (Filter.Eventually.of_forall fun τ => by
      rw [qB_eq, cm_smul, cm_smul]
      have := opNormLe_smul (Complex.I * τ) (srepKm_op2 hH X hb2 E τ)
      rwa [norm_I_mul_ofReal] at this)
    hF.1.aestronglyMeasurable (fun a b => (cont_cm (cont_cm (cont_qB hH E) X) X a b).aestronglyMeasurable)
    (int_of_eq hF (k := 3) (m := 2) (by norm_num) (by norm_num) (c₁ ^ 2) c₂ fun τ => by
      rw [← sq_abs τ]; ring)
  convert h using 1
  exact int_congr_eq fun τ => by rw [← sq_abs τ]; ring

end

end Anderson3D.MomTime
