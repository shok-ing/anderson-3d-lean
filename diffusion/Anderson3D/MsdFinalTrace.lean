import Anderson3D.DiffuIso

/-!
# Current-current form of the conductivity at positive width

For the velocity `vel ℓ = i [H, ℓ·X]`, a bounded hopping operator, and the imaginary part `imRes` of the resolvent at `E + iη`:

* `trace_comm`: the trace per volume `E ⟪e₀, B e₀⟫` is cyclic for translation covariant families;
* `kubo_mean`: `E ⟪e₀, v A v A e₀⟫ = η² E ‖R v R e₀‖²`, for every energy and every `η > 0`;
* `kubo_sample`: `∑ₓ (ℓ·x)² |(R e₀)(x)|² = ‖R v R e₀‖²` whenever the sum on the left converges.
-/

namespace Anderson3D.Diffu

open MeasureTheory Set Filter Topology Anderson3D Anderson3D.Operator Anderson3D.VectorSpectral
open scoped InnerProductSpace ENNReal ComplexConjugate

noncomputable section

variable {σ : ℝ}

/-! ### Cyclic trace per volume -/

/-- Translation covariance. -/
def Eqv (X : Config3D → Op3D) : Prop := ∀ v ω ψ, shiftV v (X ω ψ) = X (shiftC v ω) (shiftV v ψ)

/-- Joint continuity. -/
def Cts (X : Config3D → Op3D) : Prop := Continuous fun p : Config3D × Hilb3D => X p.1 p.2

lemma Eqv.mul {X Y : Config3D → Op3D} (hX : Eqv X) (hY : Eqv Y) : Eqv fun ω => X ω * Y ω := fun v ω ψ => by
  change shiftV v (X ω (Y ω ψ)) = X _ (Y _ _)
  rw [hX, hY]

lemma Eqv.add {X Y : Config3D → Op3D} (hX : Eqv X) (hY : Eqv Y) : Eqv fun ω => X ω + Y ω := fun v ω ψ => by
  change shiftV v (X ω ψ + Y ω ψ) = X _ _ + Y _ _
  rw [map_add, hX, hY]

lemma Eqv.smul {X : Config3D → Op3D} (hX : Eqv X) (c : ℂ) : Eqv fun ω => c • X ω := fun v ω ψ => by
  change shiftV v (c • X ω ψ) = c • X _ _
  rw [map_smul, hX]

lemma Cts.mul {X Y : Config3D → Op3D} (hX : Cts X) (hY : Cts Y) : Cts fun ω => X ω * Y ω :=
  cont_op (A := X) hX continuous_fst hY

lemma Cts.add {X Y : Config3D → Op3D} (hX : Cts X) (hY : Cts Y) : Cts fun ω => X ω + Y ω := Continuous.add hX hY

lemma Cts.smul {X : Config3D → Op3D} (hX : Cts X) (c : ℂ) : Cts fun ω => c • X ω := Continuous.const_smul hX c

lemma Cts.vec {X : Config3D → Op3D} (hX : Cts X) (ψ : Hilb3D) : Continuous fun ω => X ω ψ :=
  cont_op (A := X) hX continuous_id continuous_const

lemma Eqv.covar {X : Config3D → Op3D} (hX : Eqv X) : Covar X := fun v ω x y => by
  rw [← shiftV_site, ← hX, shiftV_apply]

lemma integrable_cont {E : Type*} [NormedAddCommGroup E] [SecondCountableTopologyEither Config3D E] {f : Config3D → E} (hf : Continuous f) :
    Integrable f bernoulliMeasure3D :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

/-- Column and row have the same mean square. -/
lemma mean_star {X X' : Config3D → Op3D} (h : ∀ ω, star (X ω) = X' ω) (hX : Eqv X) (cX : Cts X) (cX' : Cts X') :
    ∫ ω, ‖X ω (siteBasis 0)‖ ^ 2 ∂bernoulliMeasure3D = ∫ ω, ‖X' ω (siteBasis 0)‖ ^ 2 ∂bernoulliMeasure3D := by
  have h1 := lintegral_col_eq_row hX.covar (fun x y => (cont_coord (cX.vec _) x).measurable) 0 0
  simp only [h] at h1
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ => sq_nonneg _) ((cX.vec _).norm.pow 2).aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ => sq_nonneg _) ((cX'.vec _).norm.pow 2).aestronglyMeasurable]
  simp only [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  rw [h1]

lemma four_re (a b : Hilb3D) : ‖a + b‖ ^ 2 - ‖a - b‖ ^ 2 = 4 * (⟪a, b⟫_ℂ).re := by
  rw [@norm_add_sq ℂ, @norm_sub_sq ℂ]
  simp only [RCLike.re_to_complex]; ring

/-- **The trace per volume is cyclic.** -/
theorem trace_comm {K K' L L' : Config3D → Op3D} (hK : ∀ ω, star (K ω) = K' ω) (hL : ∀ ω, star (L ω) = L' ω)
    (eK' : Eqv K') (eL : Eqv L) (cK : Cts K) (cK' : Cts K') (cL : Cts L) (cL' : Cts L') :
    ∫ ω, ⟪siteBasis 0, K ω (L ω (siteBasis 0))⟫_ℂ ∂bernoulliMeasure3D = ∫ ω, ⟪siteBasis 0, L ω (K ω (siteBasis 0))⟫_ℂ ∂bernoulliMeasure3D := by
  have hK' : ∀ ω, star (K' ω) = K ω := fun ω => by rw [← hK, star_star]
  have hP : Continuous fun ω => ⟪siteBasis 0, K ω (L ω (siteBasis 0))⟫_ℂ := continuous_const.inner ((cK.mul cL).vec _)
  have hQ : Continuous fun ω => ⟪siteBasis 0, L ω (K ω (siteBasis 0))⟫_ℂ := continuous_const.inner ((cL.mul cK).vec _)
  have key : ∀ c : ℂ, ∫ ω, (c * ⟪siteBasis 0, K ω (L ω (siteBasis 0))⟫_ℂ).re ∂bernoulliMeasure3D =
      ∫ ω, (c * ⟪siteBasis 0, L ω (K ω (siteBasis 0))⟫_ℂ).re ∂bernoulliMeasure3D := fun c => by
    have m : ∀ d : ℂ, ∫ ω, ‖K' ω (siteBasis 0) + d • L ω (siteBasis 0)‖ ^ 2 ∂bernoulliMeasure3D =
        ∫ ω, ‖K ω (siteBasis 0) + conj d • L' ω (siteBasis 0)‖ ^ 2 ∂bernoulliMeasure3D := fun d =>
      mean_star (X := fun ω => K' ω + d • L ω) (X' := fun ω => K ω + conj d • L' ω)
        (fun ω => by rw [star_add (K' ω) (d • L ω), star_smul d (L ω), hK', hL]; rfl) (eK'.add (eL.smul d)) (cK'.add (cL.smul d)) (cK.add (cL'.smul _))
    have i1 : ∀ d : ℂ, Integrable (fun ω => ‖K' ω (siteBasis 0) + d • L ω (siteBasis 0)‖ ^ 2) bernoulliMeasure3D := fun d =>
      integrable_cont (((cK'.vec _).add ((cL.vec _).const_smul d)).norm.pow 2)
    have i2 : ∀ d : ℂ, Integrable (fun ω => ‖K ω (siteBasis 0) + d • L' ω (siteBasis 0)‖ ^ 2) bernoulliMeasure3D := fun d =>
      integrable_cont (((cK.vec _).add ((cL'.vec _).const_smul d)).norm.pow 2)
    have h1 : _ - _ = _ - _ := congrArg₂ (· - ·) (m c) (m (-c))
    rw [← integral_sub (i1 _) (i1 _), ← integral_sub (i2 _) (i2 _)] at h1
    simp only [map_neg, neg_smul, ← sub_eq_add_neg, four_re, inner_smul_right] at h1
    rw [integral_const_mul, integral_const_mul] at h1
    have h2 := mul_left_cancel₀ (by norm_num : (4 : ℝ) ≠ 0) h1
    have e1 : ∀ ω, ⟪K' ω (siteBasis 0), L ω (siteBasis 0)⟫_ℂ = ⟪siteBasis 0, K ω (L ω (siteBasis 0))⟫_ℂ := fun ω => by
      rw [← hK, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]
    have e2 : ∀ ω, (conj c * ⟪K ω (siteBasis 0), L' ω (siteBasis 0)⟫_ℂ).re = (c * ⟪siteBasis 0, L ω (K ω (siteBasis 0))⟫_ℂ).re := fun ω => by
      rw [← hL, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right, ← inner_conj_symm, ← map_mul, Complex.conj_re]
    simp only [e1, e2] at h2
    exact h2
  refine Complex.ext ?_ ?_
  · have h := key 1
    simp only [one_mul] at h
    have a := Complex.reCLM.integral_comp_comm (integrable_cont hP)
    have b := Complex.reCLM.integral_comp_comm (integrable_cont hQ)
    simp only [Complex.reCLM_apply] at a b
    rw [← a, ← b, h]
  · have h := key (-Complex.I)
    have e : ∀ z : ℂ, (-Complex.I * z).re = z.im := fun z => by simp
    simp only [e] at h
    have a := Complex.imCLM.integral_comp_comm (integrable_cont hP)
    have b := Complex.imCLM.integral_comp_comm (integrable_cont hQ)
    simp only [Complex.imCLM_apply] at a b
    rw [← a, ← b, h]

/-! ### Velocity -/

/-- `ℓ·x`. -/
def lx (ℓ : Fin 3 → ℝ) (x : Site3D) : ℝ := ∑ i, ℓ i * (x i : ℝ)

lemma lx_sub (ℓ : Fin 3 → ℝ) (x y : Site3D) : lx ℓ (x - y) = lx ℓ x - lx ℓ y := by
  simp only [lx, ← Finset.sum_sub_distrib, Pi.sub_apply, Int.cast_sub, mul_sub]

lemma lx_neg (ℓ : Fin 3 → ℝ) (x : Site3D) : lx ℓ (-x) = -lx ℓ x := by simp [lx]

/-- The velocity `i [H, ℓ·X]`. -/
def vel (ℓ : Fin 3 → ℝ) : Op3D := Complex.I • ∑ k : Fin 6, ((lx ℓ (unitStep3D k) : ℝ) : ℂ) • shift3DCLM (unitStep3D k)

lemma vel_apply (ℓ : Fin 3 → ℝ) (ψ : Hilb3D) (x : Site3D) :
    (vel ℓ ψ) x = Complex.I * ∑ k : Fin 6, ((lx ℓ (unitStep3D k) : ℝ) : ℂ) * ψ (x - unitStep3D k) := by
  rw [← inner_siteBasis_eq x (vel ℓ ψ), vel, smul_apply, sum_apply, inner_smul_right, inner_sum]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [smul_apply, inner_smul_right, inner_siteBasis_eq]; rfl

lemma star_vel (ℓ : Fin 3 → ℝ) : star (vel ℓ) = vel ℓ := by
  rw [vel, star_smul Complex.I (∑ k : Fin 6, ((lx ℓ (unitStep3D k) : ℝ) : ℂ) • shift3DCLM (unitStep3D k)),
    star_sum (R := Op3D) Finset.univ fun k : Fin 6 => ((lx ℓ (unitStep3D k) : ℝ) : ℂ) • shift3DCLM (unitStep3D k)]
  have h : ∑ k : Fin 6, star (((lx ℓ (unitStep3D k) : ℝ) : ℂ) • shift3DCLM (unitStep3D k)) =
      -∑ k : Fin 6, ((lx ℓ (unitStep3D k) : ℝ) : ℂ) • shift3DCLM (unitStep3D k) := by
    rw [← Finset.sum_neg_distrib]
    refine Fintype.sum_equiv oppStep _ _ fun k => ?_
    rw [star_smul ((lx ℓ (unitStep3D k) : ℝ) : ℂ) (shift3DCLM (unitStep3D k)), star_shift3DCLM, unitStep3D_oppStep, lx_neg, Complex.star_def, Complex.conj_ofReal, Complex.ofReal_neg]
    exact ((congrArg Neg.neg (neg_smul ((lx ℓ (unitStep3D k) : ℝ) : ℂ) (shift3DCLM (-unitStep3D k)))).trans (neg_neg _)).symm
  rw [h, Complex.star_def, Complex.conj_I]
  exact neg_smul_neg Complex.I (∑ k : Fin 6, ((lx ℓ (unitStep3D k) : ℝ) : ℂ) • shift3DCLM (unitStep3D k))

lemma eqv_vel (ℓ : Fin 3 → ℝ) : Eqv fun _ => vel ℓ := fun v ω ψ => by
  ext x
  obtain ⟨y, rfl⟩ : ∃ y, x = y + v := ⟨x - v, by abel⟩
  rw [shiftV_apply, vel_apply, vel_apply]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [show y + v - unitStep3D k = y - unitStep3D k + v by abel, shiftV_apply]

lemma cts_const (A : Op3D) : Cts fun _ => A := A.continuous.comp continuous_snd

/-- The velocity is the commutator of the Hamiltonian with the position, on vectors where this makes sense. -/
lemma ham_pos (ℓ : Fin 3 → ℝ) (ω : Config3D) {ψ χ : Hilb3D} (h : ∀ x, χ x = (lx ℓ x : ℂ) * ψ x) (x : Site3D) :
    (ham3D σ ω χ) x = (lx ℓ x : ℂ) * (ham3D σ ω ψ) x - Complex.I * (vel ℓ ψ) x := by
  rw [ham3D_apply, ham3D_apply, vel_apply, h x, ← mul_assoc Complex.I, Complex.I_mul_I]
  have e : ∑ k : Fin 6, χ (x - unitStep3D k) = (lx ℓ x : ℂ) * ∑ k : Fin 6, ψ (x - unitStep3D k) -
      ∑ k : Fin 6, ((lx ℓ (unitStep3D k) : ℝ) : ℂ) * ψ (x - unitStep3D k) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [h, lx_sub]; push_cast; ring
  rw [e]; ring

/-! ### Resolvent -/

/-- The energy `E + iη`. -/
def ze (E η : ℝ) : ℂ := E + η * Complex.I

lemma ze_im (E η : ℝ) : (ze E η).im = η := by simp [ze]

/-- Imaginary part of the resolvent, `(R - R*) / 2i`. -/
def imRes (σ : ℝ) (ω : Config3D) (z : ℂ) : Op3D := (2 * Complex.I)⁻¹ • (resolvent3D σ ω z - star (resolvent3D σ ω z))

/-- The resolvent identity in an abstract algebra. -/
lemma im_alg {A : Type*} [Ring A] [Algebra ℂ A] [StarRing A] [StarModule ℂ A] {R H : A} (z : ℂ) (hH : star H = H)
    (h1 : (H - z • 1) * R = 1) (h2 : R * (H - z • 1) = 1) :
    (2 * Complex.I)⁻¹ • (R - star R) = (z.im : ℂ) • (R * star R) ∧ (2 * Complex.I)⁻¹ • (R - star R) = (z.im : ℂ) • (star R * R) := by
  have hs : star (H - z • (1 : A)) = H - star z • 1 := by rw [star_sub, star_smul, star_one, hH]
  have h3 : star R * (H - star z • 1) = 1 := by rw [← hs, ← star_mul, h1, star_one]
  have h4 : (H - star z • 1) * star R = 1 := by rw [← hs, ← star_mul, h2, star_one]
  have hd : z - star z = 2 * Complex.I * z.im := by
    apply Complex.ext <;> simp; ring
  have e : (H - star z • (1 : A)) - (H - z • 1) = (2 * Complex.I * z.im) • 1 := by rw [← hd, sub_smul]; abel
  have hI : (2 * Complex.I : ℂ) ≠ 0 := by simp
  have a1 : R - star R = (2 * Complex.I * z.im) • (R * star R) := by
    calc R - star R = R * ((H - star z • 1) * star R) - R * (H - z • 1) * star R := by rw [h4, h2, mul_one, one_mul]
      _ = R * ((H - star z • 1) - (H - z • 1)) * star R := by noncomm_ring
      _ = _ := by rw [e, mul_smul_comm, mul_one, smul_mul_assoc]
  have a2 : R - star R = (2 * Complex.I * z.im) • (star R * R) := by
    calc R - star R = star R * (H - star z • 1) * R - star R * ((H - z • 1) * R) := by rw [h3, h1, mul_one, one_mul]
      _ = star R * ((H - star z • 1) - (H - z • 1)) * R := by noncomm_ring
      _ = _ := by rw [e, mul_smul_comm, mul_one, smul_mul_assoc]
  constructor
  · rw [a1, smul_smul, ← mul_assoc, inv_mul_cancel₀ hI, one_mul]
  · rw [a2, smul_smul, ← mul_assoc, inv_mul_cancel₀ hI, one_mul]

lemma imRes_eq (ω : Config3D) {z : ℂ} (hz : 0 < z.im) :
    imRes σ ω z = (z.im : ℂ) • (resolvent3D σ ω z * star (resolvent3D σ ω z)) ∧
    imRes σ ω z = (z.im : ℂ) • (star (resolvent3D σ ω z) * resolvent3D σ ω z) :=
  im_alg (A := Op3D) z (isSelfAdjoint_ham3D σ ω).star_eq (ham3D_sub_smul_mul_resolvent3D σ ω hz) (resolvent3D_mul_ham3D_sub_smul σ ω hz)

lemma cont_rsv {z : ℂ} (hz : z.im ≠ 0) : Continuous fun t : ℝ => ((t : ℂ) - z)⁻¹ :=
  (Complex.continuous_ofReal.sub continuous_const).inv₀ fun t h => hz (by have := congrArg Complex.im h; simpa using this)

lemma eqv_res {z : ℂ} (hz : z.im ≠ 0) : Eqv fun ω => resolvent3D σ ω z := fun v ω ψ => shift_cfcC v ω (cont_rsv hz) ψ

lemma cts_res {z : ℂ} (hz : z.im ≠ 0) : Cts fun ω => resolvent3D σ ω z := continuous_cfcC₂ (cont_rsv hz)

lemma eqv_star {z : ℂ} (hz : z.im ≠ 0) : Eqv fun ω => star (resolvent3D σ ω z) := by
  simp only [star_resolvent3D]; exact eqv_res (by simpa using hz)

lemma cts_star {z : ℂ} (hz : z.im ≠ 0) : Cts fun ω => star (resolvent3D σ ω z) := by
  simp only [star_resolvent3D]; exact cts_res (by simpa using hz)

/-- **Trace form and column form agree in mean**: `E ⟪e₀, v A v A e₀⟫ = η² E ‖R v R e₀‖²`. -/
theorem kubo_mean (ℓ : Fin 3 → ℝ) {z : ℂ} (hz : 0 < z.im) :
    ∫ ω, ⟪siteBasis 0, vel ℓ (imRes σ ω z (vel ℓ (imRes σ ω z (siteBasis 0))))⟫_ℂ ∂bernoulliMeasure3D =
      ((z.im ^ 2 * ∫ ω, ‖resolvent3D σ ω z (vel ℓ (resolvent3D σ ω z (siteBasis 0)))‖ ^ 2 ∂bernoulliMeasure3D : ℝ) : ℂ) := by
  have eR := eqv_res (σ := σ) hz.ne'
  have cR := cts_res (σ := σ) hz.ne'
  have eS := eqv_star (σ := σ) hz.ne'
  have cS := cts_star (σ := σ) hz.ne'
  have eA : ∀ ω, imRes σ ω z = (z.im : ℂ) • (star (resolvent3D σ ω z) * resolvent3D σ ω z) := fun ω => (imRes_eq ω hz).2
  have h := trace_comm (K := fun ω => star (resolvent3D σ ω z)) (K' := fun ω => resolvent3D σ ω z)
    (L := fun ω => (z.im : ℂ) • (vel ℓ * ((z.im : ℂ) • (star (resolvent3D σ ω z) * resolvent3D σ ω z)) * vel ℓ * resolvent3D σ ω z))
    (L' := fun ω => (z.im : ℂ) • (star (resolvent3D σ ω z) * (vel ℓ * (((z.im : ℂ) • (star (resolvent3D σ ω z) * resolvent3D σ ω z)) * vel ℓ))))
    (fun ω => star_star _) (fun ω => by
      simp only [star_smul, star_mul, star_star, star_vel, Complex.star_def, Complex.conj_ofReal]) eR
    ((((((eqv_vel ℓ).mul ((eS.mul eR).smul _)).mul (eqv_vel ℓ)).mul eR)).smul _) cS cR
    ((((((cts_const _).mul ((cS.mul cR).smul _)).mul (cts_const _)).mul cR)).smul _)
    ((cS.mul ((cts_const _).mul (((cS.mul cR).smul _).mul (cts_const _)))).smul _)
  have e1 : ∀ ω, ⟪siteBasis 0, vel ℓ (imRes σ ω z (vel ℓ (imRes σ ω z (siteBasis 0))))⟫_ℂ =
      ⟪siteBasis 0, ((z.im : ℂ) • (vel ℓ * ((z.im : ℂ) • (star (resolvent3D σ ω z) * resolvent3D σ ω z)) * vel ℓ * resolvent3D σ ω z))
        (star (resolvent3D σ ω z) (siteBasis 0))⟫_ℂ := fun ω => by
    rw [← eA ω]
    congr 1
    nth_rewrite 2 [(imRes_eq ω hz).1]
    simp only [smul_apply, mul_apply_eq_comp, map_smul]
  have e2 : ∀ ω, ⟪siteBasis 0, star (resolvent3D σ ω z)
      (((z.im : ℂ) • (vel ℓ * ((z.im : ℂ) • (star (resolvent3D σ ω z) * resolvent3D σ ω z)) * vel ℓ * resolvent3D σ ω z)) (siteBasis 0))⟫_ℂ =
      ((z.im ^ 2 * ‖resolvent3D σ ω z (vel ℓ (resolvent3D σ ω z (siteBasis 0)))‖ ^ 2 : ℝ) : ℂ) := fun ω => by
    simp only [smul_apply, mul_apply_eq_comp, map_smul]
    rw [inner_smul_right, inner_smul_right, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
    have hv : ∀ a b : Hilb3D, ⟪a, vel ℓ b⟫_ℂ = ⟪vel ℓ a, b⟫_ℂ := fun a b => by
      conv_lhs => rw [← star_vel ℓ, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
    rw [hv, ContinuousLinearMap.adjoint_inner_right, inner_self_eq_norm_sq_to_K]
    push_cast; simp only [Complex.coe_algebraMap]; ring
  simp only [e1]
  rw [← h]
  simp only [e2]
  rw [integral_complex_ofReal, integral_const_mul]

/-- **Column form and position form agree for one sample.** -/
theorem kubo_sample (ℓ : Fin 3 → ℝ) (ω : Config3D) {z : ℂ} (hz : 0 < z.im)
    (h : Summable fun x : Site3D => lx ℓ x ^ 2 * ‖resolvent3D σ ω z (siteBasis 0) x‖ ^ 2) :
    ∑' x : Site3D, lx ℓ x ^ 2 * ‖resolvent3D σ ω z (siteBasis 0) x‖ ^ 2 =
      ‖resolvent3D σ ω z (vel ℓ (resolvent3D σ ω z (siteBasis 0)))‖ ^ 2 := by
  obtain ⟨ψ, hψ⟩ : ∃ ψ, ψ = resolvent3D σ ω z (siteBasis 0) := ⟨_, rfl⟩
  rw [← hψ] at h ⊢
  have e : ∀ x, ‖(lx ℓ x : ℂ) * ψ x‖ ^ 2 = lx ℓ x ^ 2 * ‖ψ x‖ ^ 2 := fun x => by
    rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  obtain ⟨χ, hχ⟩ : ∃ χ : Hilb3D, ∀ x, χ x = (lx ℓ x : ℂ) * ψ x := by
    refine ⟨⟨fun x => (lx ℓ x : ℂ) * ψ x, ?_⟩, fun x => rfl⟩
    refine memℓp_gen ?_
    simp only [ENNReal.toReal_ofNat, Real.rpow_two, e]
    exact h
  have h1 : ham3D σ ω ψ - z • ψ = siteBasis 0 := by
    have := congrArg (fun A : Op3D => A (siteBasis 0)) (ham3D_sub_smul_mul_resolvent3D σ ω hz)
    rw [hψ]; exact this
  have h2 : ham3D σ ω χ - z • χ = -(Complex.I • vel ℓ ψ) := by
    ext x
    change (ham3D σ ω χ) x - z * χ x = -(Complex.I * (vel ℓ ψ) x)
    have h3 : (ham3D σ ω ψ) x - z * ψ x = siteBasis 0 x := by rw [← h1]; rfl
    have h4 : (lx ℓ x : ℂ) * siteBasis 0 x = 0 := by
      by_cases hx : x = 0
      · rw [hx]; simp [lx]
      · rw [siteBasis_apply]; simp [hx]
    rw [ham_pos ℓ ω hχ, hχ]
    linear_combination (lx ℓ x : ℂ) * h3 + h4
  have h5 : χ = -(Complex.I • resolvent3D σ ω z (vel ℓ ψ)) := by
    have := congrArg (fun A : Op3D => A χ) (resolvent3D_mul_ham3D_sub_smul σ ω hz)
    calc χ = resolvent3D σ ω z (ham3D σ ω χ - z • χ) := this.symm
      _ = _ := by rw [h2, map_neg, map_smul]
  have h6 : ‖χ‖ ^ 2 = ‖resolvent3D σ ω z (vel ℓ ψ)‖ ^ 2 := by rw [h5, norm_neg, norm_smul, Complex.norm_I, one_mul]
  rw [← h6, norm_sq_eq_tsum]
  exact tsum_congr fun x => by rw [hχ, e]

end

end Anderson3D.Diffu
