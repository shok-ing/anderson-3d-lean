import Anderson3D.DiffuVolErr
import Anderson3D.DiffuProfAlign
import Anderson3D.DiffuMeas

/-!
# Diffusion, analytic part: the deviation from the profile on one torus

`dT` : the deviation on the torus with source at the origin, with the shift `t z(E)`.
* `dT_shift` : the deviation for a source at `x` is `dT` for the signs moved to the origin.
* `dT_dev` : it is close to `dev`, the deviation on the lattice, for the same signs.
* `dT_crude`, `dev_crude` : bounds without any information on the run.
-/

namespace Anderson3D.Diffu

open MeasureTheory Set Filter Topology Anderson3D Anderson3D.Operator Anderson3D.VectorSpectral Anderson3D.TraceBridge
open scoped InnerProductSpace ENNReal ComplexConjugate Matrix BigOperators

noncomputable section

variable {σ : ℝ} {z : ℝ → ℂ} {Sg : ℝ → Matrix (Fin 3) (Fin 3) ℝ}

/-- Column of the torus resolvent with the shift `t z(E)`, source at `x`. -/
def colT (L : ℕ) [NeZero L] (σ : ℝ) (w : Site3D →₀ ℂ) (t : ℝ) (z : ℝ → ℂ) (η : Torus3D L → Bool) (E : ℝ) (x : Torus3D L) : Torus3D L → ℂ :=
  torusRes3DOf L σ η (E + t * z E) *ᵥ srcT L w x

/-- Deviation from the profile, source at the origin. -/
def dT (L : ℕ) [NeZero L] (σ : ℝ) (w : Site3D →₀ ℂ) (t : ℝ) (z : ℝ → ℂ) (Sg : ℝ → Matrix (Fin 3) (Fin 3) ℝ) (k : Fin 3 → ℝ)
    (θ : Torus3D L → ℂ) (η : Torus3D L → Bool) (E : ℝ) : ℂ :=
  ((t * (z E).im : ℝ) : ℂ) * ((∑ y, θ y * ((‖colT L σ w t z η E 0 y‖ ^ 2 : ℝ) : ℂ)) -
    (((1 + quad (Sg E) k)⁻¹ * ∑ y, ‖colT L σ w t z η E 0 y‖ ^ 2 : ℝ) : ℂ))

lemma zeta_eq (E t : ℝ) (c : ℂ) : (E : ℂ) + t * c = ((E + t * c.re : ℝ) : ℂ) + ((t * c.im : ℝ) : ℂ) * Complex.I := by
  apply Complex.ext <;> simp

section
variable (L : ℕ) [NeZero L] (w : Site3D →₀ ℂ)

lemma colT_shift {t : ℝ} (η : Torus3D L → Bool) {E : ℝ} (hz : 0 < t * (z E).im) (x y : Torus3D L) :
    colT L σ w t z η E x (y + x) = colT L σ w t z (shiftTorusConfig L x η) E 0 y := by
  have hz' : 0 < ((E : ℂ) + t * z E).im := by simpa using hz
  rw [colT, colT, mulVec_srcT, mulVec_srcT]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [torusRes3DOf_shiftTorusConfig L σ x η hz', zero_add, add_comm x]

/-- The source may be moved to the origin. -/
lemma dT_shift {t : ℝ} (k : Fin 3 → ℝ) (η : Torus3D L → Bool) {E : ℝ} (hz : 0 < t * (z E).im) (ψ θ : Torus3D L → ℂ) (x : Torus3D L)
    (hψ : ∀ y, conj (ψ x) * ψ (y + x) = θ y) :
    t * (z E).im * ‖(∑ y, conj (ψ x) * ψ y * ((‖colT L σ w t z η E x y‖ ^ 2 : ℝ) : ℂ)) -
      (((1 + quad (Sg E) k)⁻¹ * ∑ y, ‖colT L σ w t z η E x y‖ ^ 2 : ℝ) : ℂ)‖ =
      ‖dT L σ w t z Sg k θ (shiftTorusConfig L x η) E‖ := by
  rw [dT, norm_mul, Complex.norm_real, Real.norm_of_nonneg hz.le]
  congr 2
  rw [← Equiv.sum_comp (Equiv.addRight x), ← Equiv.sum_comp (Equiv.addRight x) fun y => ‖colT L σ w t z η E x y‖ ^ 2]
  simp only [Equiv.coe_addRight, colT_shift L w η hz, hψ]

omit [NeZero L] in
lemma volErr_anti {N : ℕ} {t t' κ : ℝ} (ht : 0 < t') (h : t' ≤ t) (hκ : 0 ≤ κ) : volErr w L N t κ ≤ volErr w L N t' κ := by
  have hw := w1_nonneg w
  have h1 : t⁻¹ ≤ t'⁻¹ := inv_anti₀ ht h
  have h0 : 0 < t := ht.trans_le h
  have h2 : Real.exp (-(t / 24) * ((N - wr w : ℕ) : ℝ)) ≤ Real.exp (-(t' / 24) * ((N - wr w : ℕ) : ℝ)) :=
    Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _))
  have h3 : entErr L t ≤ entErr L t' := by
    unfold entErr
    have : Real.exp (-(1 / 192 : ℝ) * t * L) ≤ Real.exp (-(1 / 192 : ℝ) * t' * L) :=
      Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _))
    gcongr
  have h4 := entErr_nonneg L t
  have h5 := entErr_nonneg L t'
  unfold volErr
  gcongr

omit [NeZero L] in
lemma volErr_mono {N : ℕ} {t κ κ' : ℝ} (h : κ ≤ κ') : volErr w L N t κ ≤ volErr w L N t κ' := by
  unfold volErr
  have := mul_le_mul_of_nonneg_right h (sq_nonneg (w1 w * t⁻¹))
  linarith

lemma resPhase_zero (ω : Config3D) (φ : Hilb3D) (E η : ℝ) :
    resPhase σ ω φ 0 E η = ((‖resolvent3D σ ω (E + η * Complex.I) φ‖ ^ 2 : ℝ) : ℂ) := by
  have h0 : ∀ x, pw 0 x = 1 := fun x => by simp [pw, dotp]
  rw [resPhase_eq, norm_sq_eq_tsum, Complex.ofReal_tsum]
  exact tsum_congr fun x => by rw [h0, one_mul]

/-- Grid plane waves against plane waves. -/
lemma gw_close {T : ℝ} (hT : 0 < T) (κ : Fin 3 → ℝ) {N : ℕ} {x : Site3D} (hx : linfDist3D x 0 ≤ N) :
    ‖RunData.gw L T κ (projTorus L x) - pw (√T • κ) x‖ ≤ 3 * Real.pi * N / L := by
  have hL : (0 : ℝ) < L := by exact_mod_cast NeZero.pos L
  have h1 : RunData.gw L T κ (projTorus L x) = pw (RunData.grid L T κ) x := RunData.pw_grid _ _ _ (projTorus_torusRep L _)
  have hsT := Real.sqrt_pos.2 hT
  have h2 : ∀ d, |RunData.grid L T κ d - √T * κ d| ≤ Real.pi / L := fun d => by
    have h3 := RunData.grid_dist L hT κ d
    have e : RunData.grid L T κ d - √T * κ d = √T * ((√T)⁻¹ * RunData.grid L T κ d - κ d) := by
      rw [mul_sub, ← mul_assoc, mul_inv_cancel₀ hsT.ne', one_mul]
    rw [e, abs_mul, abs_of_pos hsT]
    refine (mul_le_mul_of_nonneg_left h3 hsT.le).trans (le_of_eq ?_)
    field_simp
  have hxd : ∀ d, |(x d : ℝ)| ≤ N := fun d => by
    have h3 : (x d).natAbs ≤ linfDist3D x 0 := by
      unfold linfDist3D
      fin_cases d <;> simp
    have h4 : ((x d).natAbs : ℝ) ≤ N := by exact_mod_cast h3.trans hx
    rwa [Nat.cast_natAbs, Int.cast_abs] at h4
  have h5 : |dotp (RunData.grid L T κ) x - dotp (√T • κ) x| ≤ 3 * Real.pi * N / L := by
    simp only [dotp, Pi.smul_apply, smul_eq_mul]
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc _ ≤ ∑ _d : Fin 3, Real.pi / L * N := Finset.sum_le_sum fun d _ => by
          rw [← sub_mul, abs_mul]
          exact mul_le_mul (h2 d) (hxd d) (abs_nonneg _) (by positivity)
      _ = _ := by simp; ring
  rw [h1]
  refine le_trans ?_ h5
  unfold pw
  have e : Complex.exp ((dotp (RunData.grid L T κ) x : ℝ) * Complex.I) - Complex.exp ((dotp (√T • κ) x : ℝ) * Complex.I) =
      Complex.exp ((dotp (√T • κ) x : ℝ) * Complex.I) * (Complex.exp (Complex.I * ((dotp (RunData.grid L T κ) x - dotp (√T • κ) x : ℝ) : ℂ)) - 1) := by
    rw [mul_sub, mul_one, ← Complex.exp_add]
    congr 2; push_cast; ring
  rw [e, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  exact Real.norm_exp_I_mul_ofReal_sub_one_le.trans (le_of_eq (Real.norm_eq_abs _))

/-- **Torus against lattice** for the deviation. -/
lemma dT_dev (hSg : ∀ E k, 0 ≤ quad (Sg E) k) (hL : 8 ≤ L) {N : ℕ} (hN : wr w + N < L / 8) (hwN : wr w ≤ N) {T γ : ℝ} (hT : 0 < T) (hγ : 0 < γ)
    (k κ : Fin 3 → ℝ) (ω : Config3D) {E : ℝ} (h1 : γ ≤ (z E).im) (h2 : T * (z E).im ≤ 1) :
    ‖dT L σ w T z Sg k (RunData.gw L T κ) (restrictTorus L ω) E - dev σ (srcV w) T z Sg k κ ω E‖ ≤
      2 * volErr w L N (T * γ) (3 * Real.pi * N / L) := by
  set a := T * (z E).im with ha
  have ha0 : 0 < a := mul_pos hT (hγ.trans_le h1)
  have hκ : 0 ≤ 3 * Real.pi * N / L := by have := Real.pi_pos; positivity
  have hq : 0 ≤ (1 + quad (Sg E) k)⁻¹ ∧ (1 + quad (Sg E) k)⁻¹ ≤ 1 := by
    have := hSg E k
    exact ⟨by positivity, inv_le_one_of_one_le₀ (by linarith)⟩
  have e : ∀ y, colT L σ w T z (restrictTorus L ω) E 0 y =
      (torusRes3D L σ ω (((E + T * (z E).re : ℝ) : ℂ) + a * Complex.I) *ᵥ srcT L w 0) y := fun y => by
    rw [colT, zeta_eq]; rfl
  have v1 := vol_cmp (σ := σ) L ω (E + T * (z E).re) w hL ha0 h2 hN hwN (RunData.gw L T κ) (fun y => (norm_pw _ _).le) (√T • κ) hκ
    fun x hx => gw_close L hT κ hx
  have v2 := vol_cmp (σ := σ) L ω (E + T * (z E).re) w hL ha0 h2 hN hwN (fun _ => 1) (fun y => by simp) 0 le_rfl
    fun x hx => by simp [pw, dotp]
  have m1 := volErr_anti L w (N := N) (mul_pos hT hγ) (mul_le_mul_of_nonneg_left h1 hT.le) hκ
  have m2 := (volErr_mono L w (N := N) (t := a) hκ).trans m1
  simp only [← e, one_mul, resPhase_zero] at v1 v2
  have d : dT L σ w T z Sg k (RunData.gw L T κ) (restrictTorus L ω) E - dev σ (srcV w) T z Sg k κ ω E =
      (a : ℂ) * ((∑ y, RunData.gw L T κ y * ((‖colT L σ w T z (restrictTorus L ω) E 0 y‖ ^ 2 : ℝ) : ℂ)) -
          resPhase σ ω (srcV w) (√T • κ) (E + T * (z E).re) a) -
        (a : ℂ) * (((1 + quad (Sg E) k)⁻¹ : ℝ) : ℂ) * ((∑ y, ((‖colT L σ w T z (restrictTorus L ω) E 0 y‖ ^ 2 : ℝ) : ℂ)) -
          ((‖resolvent3D σ ω (((E + T * (z E).re : ℝ) : ℂ) + a * Complex.I) (srcV w)‖ ^ 2 : ℝ) : ℂ)) := by
    rw [dT, dev, ap, msc, ← ha]; push_cast; ring
  rw [d]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg ha0.le, Real.norm_of_nonneg hq.1]
  have p1 := (mul_le_of_le_one_left (norm_nonneg _) h2).trans (v1.trans m1)
  have p2 := (mul_le_of_le_one_left (norm_nonneg _) ((mul_le_mul h2 hq.2 hq.1 one_pos.le).trans (one_mul (1:ℝ)).le)).trans (v2.trans m2)
  linarith

lemma colT_sum_le {t : ℝ} (η : Torus3D L → Bool) {E : ℝ} (hz : 0 < t * (z E).im) :
    ∑ y, ‖colT L σ w t z η E 0 y‖ ^ 2 ≤ (w1 w * (t * (z E).im)⁻¹) ^ 2 := by
  have h := massT (σ := σ) L (extendTorus L η) (E + t * (z E).re) w hz
  have e : ∀ y, colT L σ w t z η E 0 y = (torusRes3D L σ (extendTorus L η) (((E + t * (z E).re : ℝ) : ℂ) + ((t * (z E).im : ℝ) : ℂ) * Complex.I) *ᵥ srcT L w 0) y := fun y => by
    rw [colT, zeta_eq, torusRes3D_eq_of_restrictTorus, restrictTorus_extendTorus]
  simp only [← e] at h
  have h2 : (∑ u ∈ w.support, conj (w u) * colT L σ w t z η E 0 (projTorus L u)).im ≤ w1 w * (w1 w * (t * (z E).im)⁻¹) := by
    refine (Complex.im_le_norm _).trans ((norm_sum_le _ _).trans ?_)
    nth_rw 1 [w1]
    rw [Finsupp.sum, Finset.sum_mul]
    refine Finset.sum_le_sum fun u _ => ?_
    rw [norm_mul, RCLike.norm_conj, e, mulVec_srcT]
    exact mul_le_mul_of_nonneg_left (sum_w_le w fun u' _ => torus_entry_le L _ _ hz _ _) (norm_nonneg _)
  rw [← h, ← le_div_iff₀' hz] at h2
  exact h2.trans (le_of_eq (by rw [div_eq_mul_inv]; ring))

/-- Bound on the torus without information. -/
lemma dT_crude (hSg : ∀ E k, 0 ≤ quad (Sg E) k) {T γ : ℝ} (hT : 0 < T) (hγ : 0 < γ) (k : Fin 3 → ℝ) {θ : Torus3D L → ℂ} (hθ : ∀ y, ‖θ y‖ ≤ 1)
    (η : Torus3D L → Bool) {E : ℝ} (h1 : γ ≤ (z E).im) : ‖dT L σ w T z Sg k θ η E‖ ≤ 2 * w1 w ^ 2 / γ * T⁻¹ := by
  set a := T * (z E).im with ha
  have ha0 : 0 < a := mul_pos hT (hγ.trans_le h1)
  have hq : 0 ≤ (1 + quad (Sg E) k)⁻¹ ∧ (1 + quad (Sg E) k)⁻¹ ≤ 1 := by
    have := hSg E k
    exact ⟨by positivity, inv_le_one_of_one_le₀ (by linarith)⟩
  have h := colT_sum_le (σ := σ) L w η ha0
  set X := ∑ y, ‖colT L σ w T z η E 0 y‖ ^ 2 with hX
  have hX0 : 0 ≤ X := Finset.sum_nonneg fun _ _ => by positivity
  have i1 : ‖∑ y, θ y * ((‖colT L σ w T z η E 0 y‖ ^ 2 : ℝ) : ℂ)‖ ≤ X := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun y _ => ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    exact mul_le_of_le_one_left (by positivity) (hθ y)
  have i2 : ‖(((1 + quad (Sg E) k)⁻¹ * X : ℝ) : ℂ)‖ ≤ X := by
    rw [Complex.norm_real, Real.norm_of_nonneg (mul_nonneg hq.1 hX0)]
    exact mul_le_of_le_one_left hX0 hq.2
  rw [dT, norm_mul, Complex.norm_real, ← ha, Real.norm_of_nonneg ha0.le]
  calc a * _ ≤ a * (2 * (w1 w * a⁻¹) ^ 2) := mul_le_mul_of_nonneg_left (((norm_sub_le _ _).trans (add_le_add i1 i2)).trans (by linarith)) ha0.le
    _ = 2 * w1 w ^ 2 * a⁻¹ := by field_simp
    _ ≤ 2 * w1 w ^ 2 * (T * γ)⁻¹ := by
        refine mul_le_mul_of_nonneg_left (inv_anti₀ (mul_pos hT hγ) (mul_le_mul_of_nonneg_left h1 hT.le)) (by positivity)
    _ = _ := by rw [mul_inv]; ring

end

/-- Bound on the lattice without information: the energy integral is bounded for every sample. -/
lemma dev_crude (hSg : ∀ E k, 0 ≤ quad (Sg E) k) {Cz : ℝ} (hCz : ∀ E, ‖z E‖ ≤ Cz) (φ : Hilb3D) {T γ : ℝ} (hT : 0 < T) (hγ : 0 < γ)
    (k κ : Fin 3 → ℝ) (ω : Config3D) {W : Set ℝ} (hW : ∀ E ∈ W, γ ≤ (z E).im) (hWm : MeasurableSet W) :
    ∫⁻ E in W, ‖dev σ φ T z Sg k κ ω E‖ₑ ≤ ENNReal.ofReal (2 * Cz * (1 + (Cz + 1) / γ) ^ 2 * (Real.pi * ‖φ‖ ^ 2)) := by
  have hCz0 : 0 ≤ Cz := (norm_nonneg _).trans (hCz 0)
  have hb : ∀ E ∈ W, ‖dev σ φ T z Sg k κ ω E‖ₑ ≤ ENNReal.ofReal (2 * Cz * (1 + (Cz + 1) / γ) ^ 2) * ENNReal.ofReal (msc σ φ T ω E) := fun E hE => by
    have h1 := hW E hE
    have hb0 : 0 < (z E).im := hγ.trans_le h1
    set a := T * (z E).im with ha
    have ha0 : 0 < a := mul_pos hT hb0
    have hq : 0 ≤ (1 + quad (Sg E) k)⁻¹ ∧ (1 + quad (Sg E) k)⁻¹ ≤ 1 := by
      have := hSg E k
      exact ⟨by positivity, inv_le_one_of_one_le₀ (by linarith)⟩
    have hm := ms_nonneg (σ := σ) φ ha0 ω (E + T * (z E).re)
    have h3 : ‖dev σ φ T z Sg k κ ω E‖ ≤ 2 * msc σ φ a ω (E + T * (z E).re) := by
      rw [dev, ← ha]
      refine (norm_sub_le _ _).trans ?_
      have i1 := norm_ap_le (σ := σ) φ (√T • κ) ha0 ω (E + T * (z E).re)
      rw [Complex.norm_real, Real.norm_of_nonneg (mul_nonneg hq.1 hm)]
      have i2 := mul_le_of_le_one_left hm hq.2
      linarith
    have hz1 : 0 < (((E + T * (z E).re : ℝ) : ℂ) + a * Complex.I).im := by simpa using ha0
    have hz2 : 0 < ((E : ℂ) + T * Complex.I).im := by simpa using hT
    have h4 := res_sub (σ := σ) ω φ hz1 hz2
    set r := ‖resolvent3D σ ω ((E : ℂ) + T * Complex.I) φ‖ with hr
    have h5 : ‖(((E + T * (z E).re : ℝ) : ℂ) + a * Complex.I) - ((E : ℂ) + T * Complex.I)‖ * (((E + T * (z E).re : ℝ) : ℂ) + a * Complex.I).im⁻¹ ≤ (Cz + 1) / γ := by
      have e1 : (((E + T * (z E).re : ℝ) : ℂ) + a * Complex.I) - ((E : ℂ) + T * Complex.I) = (T : ℂ) * (z E - Complex.I) := by
        rw [ha]; apply Complex.ext <;> simp; ring
      have e2 : (((E + T * (z E).re : ℝ) : ℂ) + a * Complex.I).im = a := by simp
      rw [e1, e2, norm_mul, Complex.norm_real, Real.norm_of_nonneg hT.le, ha, mul_inv]
      have i1 : ‖z E - Complex.I‖ ≤ Cz + 1 := (norm_sub_le _ _).trans (by rw [Complex.norm_I]; exact add_le_add (hCz E) le_rfl)
      calc T * ‖z E - Complex.I‖ * (T⁻¹ * (z E).im⁻¹) = ‖z E - Complex.I‖ * (z E).im⁻¹ := by field_simp
        _ ≤ (Cz + 1) * γ⁻¹ := mul_le_mul i1 (inv_anti₀ hγ h1) (by positivity) (by positivity)
        _ = _ := (div_eq_mul_inv _ _).symm
    have h6 : ‖resolvent3D σ ω (((E + T * (z E).re : ℝ) : ℂ) + a * Complex.I) φ‖ ≤ (1 + (Cz + 1) / γ) * r := by
      have i1 := norm_le_norm_add_norm_sub' (resolvent3D σ ω (((E + T * (z E).re : ℝ) : ℂ) + a * Complex.I) φ) (resolvent3D σ ω ((E : ℂ) + T * Complex.I) φ)
      have i2 := h4.trans (mul_le_mul_of_nonneg_right h5 (norm_nonneg _))
      linarith
    have h7 : msc σ φ a ω (E + T * (z E).re) ≤ Cz * (1 + (Cz + 1) / γ) ^ 2 * msc σ φ T ω E := by
      have i1 : a ≤ T * Cz := mul_le_mul_of_nonneg_left ((Complex.im_le_norm _).trans (hCz E)) hT.le
      have i2 := pow_le_pow_left₀ (norm_nonneg _) h6 2
      rw [msc, msc, ← hr]
      calc _ ≤ T * Cz * ((1 + (Cz + 1) / γ) * r) ^ 2 := mul_le_mul i1 i2 (by positivity) (by positivity)
        _ = _ := by ring
    rw [← ofReal_norm, ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal (h3.trans ?_)
    linarith
  refine (setLIntegral_mono' hWm hb).trans ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine (mul_le_mul_right (setLIntegral_le_lintegral _ _) _).trans (le_of_eq ?_)
  rw [lint_ms φ hT ω, ← ENNReal.ofReal_mul (by positivity)]

/-- Measurability in the energy. -/
lemma meas_dT (L : ℕ) [NeZero L] (w : Site3D →₀ ℂ) (T : ℝ) (hz : Measurable z) (hSg : ∀ i j, Measurable fun E => Sg E i j) (k : Fin 3 → ℝ)
    (θ : Torus3D L → ℂ) (η : Torus3D L → Bool) : Measurable (dT L σ w T z Sg k θ η) := by
  have h1 : AugSweep.MatMeas fun E : ℝ => torusRes3DOf L σ η (E + T * z E) := by
    unfold torusRes3DOf
    refine AugSweep.MatMeas.inv fun i j => ?_
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    exact measurable_const.sub ((Complex.measurable_ofReal.add (hz.const_mul _)).mul_const _)
  have h2 : ∀ y, Measurable fun E => colT L σ w T z η E 0 y := fun y => by
    simp only [colT, mulVec_srcT]
    exact Finset.measurable_sum _ fun u _ => (h1 _ _).const_mul _
  have h3 : ∀ y, Measurable fun E => ‖colT L σ w T z η E 0 y‖ ^ 2 := fun y => (h2 y).norm.pow_const 2
  unfold dT
  refine (Complex.measurable_ofReal.comp ((Complex.measurable_im.comp hz).const_mul T)).mul (Measurable.sub ?_ ?_)
  · exact Finset.measurable_sum _ fun y _ => (Complex.measurable_ofReal.comp (h3 y)).const_mul _
  · exact Complex.measurable_ofReal.comp ((measurable_const.add (measurable_quad hSg k)).inv.mul (Finset.measurable_sum _ fun y _ => h3 y))

end

end Anderson3D.Diffu
