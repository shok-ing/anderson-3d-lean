import Anderson3D.MomTimeCore
import Anderson3D.MomTimeTorusOp
import Anderson3D.MomTimeCov
import Anderson3D.MomAvgDef

/-!
# Time transfer on the torus

* `vol_bound`: for one configuration, `∑_{a,b} d(a,b)⁴ |(e^{-iTH} F(H))_{ab}|² ≤ K/(T t³) (∫_c^d B(E) dE + L³)`, where
  `B(E) = ∑_{x,l} t |R(E+it)_{xl}|² (1 + √t d(x,l))⁴` is the integrand of `Msd.torusFourth`.
* `col_bound`: the mean over the signs of one column is at most `K (C + 1)/(T t³)` if `torusFourth ≤ C`.
-/

set_option linter.unusedSectionVars false

namespace Anderson3D.MomTime

open Finset Matrix MeasureTheory AndersonTools.Traces Anderson3D.Msd Anderson3D.Damp
open Anderson3D.TraceBridge Anderson3D.Operator
open scoped BigOperators ComplexOrder ENNReal

noncomputable section

lemma fev_eq_fT {n : Type*} [Fintype n] [DecidableEq n] {H : Matrix n n ℂ} (hH : H.IsHermitian) (F : ℝ → ℂ)
    (T : ℝ) : fev hH F T = fn hH (fT T F) := by
  unfold fev fT
  congr 1; funext x
  simp only [Complex.ofReal_mul, mul_assoc]

lemma cont_res_entry {n : Type*} [Fintype n] [DecidableEq n] {H : Matrix n n ℂ} (hH : H.IsHermitian) {t : ℝ}
    (ht : 0 < t) (a b : n) : Continuous fun E : ℝ => res hH t E a b := by
  have e : (fun E : ℝ => res hH t E a b) = fun E : ℝ =>
      ∑ k, Um hH a k * (((hH.eigenvalues k : ℝ) : ℂ) - (E + t * Complex.I))⁻¹ * star (Um hH b k) := by
    funext E; rw [res, fn_apply]
  rw [e]
  refine continuous_finsetSum _ fun k _ => ?_
  exact (continuous_const.mul (Continuous.inv₀ (by fun_prop) fun E => den_ne ht E _)).mul continuous_const

variable {L : ℕ} [NeZero L]

/-- The integrand of `Msd.torusFourth`. -/
def Bint (L : ℕ) [NeZero L] (σ : ℝ) (η : Torus3D L → Bool) (t E : ℝ) : ℝ :=
  ∑ x, ∑ l, t * ‖TraceBridge.torusRes3DOf L σ η (E + Complex.I * t) x l‖ ^ 2 *
    (1 + Real.sqrt t * ResetGeom.torusL1Dist L x l) ^ 4

lemma Bint_nonneg (σ : ℝ) (η : Torus3D L → Bool) {t : ℝ} (ht : 0 < t) (E : ℝ) : 0 ≤ Bint L σ η t E := by
  unfold Bint
  exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => by positivity

lemma cont_Bint (σ : ℝ) (η : Torus3D L → Bool) {t : ℝ} (ht : 0 < t) : Continuous (Bint L σ η t) := by
  have e : Bint L σ η t = fun E => ∑ x, ∑ l, t * ‖res (Dens.torusHam_herm L σ η) t E x l‖ ^ 2 *
      (1 + Real.sqrt t * ResetGeom.torusL1Dist L x l) ^ 4 := by
    funext E; unfold Bint; rw [resOf_eq L σ η ht E]
  rw [e]
  refine continuous_finsetSum _ fun x _ => continuous_finsetSum _ fun l _ => ?_
  exact (continuous_const.mul ((cont_res_entry _ ht x l).norm.pow 2)).mul continuous_const

lemma torusFourth_eq (σ t c d : ℝ) : torusFourth L σ t c d =
    ((L : ℝ) ^ 3)⁻¹ * ∑ η, (torusProductSpace L).prob η * ∫ E in Set.Icc c d, Bint L σ η t E := rfl

/-- The integrated commutator of the resolvent through the integrand of `torusFourth`. -/
lemma W_le (σ : ℝ) (η : Torus3D L → Bool) (X : Torus3D L → ℝ) {t θ c d : ℝ} (ht : 0 < t)
    (hup : ∀ a b, (X a - X b) ^ 4 ≤ θ ^ 4 * (ResetGeom.torusL1Dist L a b : ℝ) ^ 4) :
    ∫⁻ E in Set.Icc c d, ENNReal.ofReal (hs2 X (res (Dens.torusHam_herm L σ η) t E)) ≤
      ENNReal.ofReal (θ ^ 4 / t ^ 3 * ∫ E in Set.Icc c d, Bint L σ η t E) := by
  have hpt : ∀ E, hs2 X (res (Dens.torusHam_herm L σ η) t E) ≤ θ ^ 4 / t ^ 3 * Bint L σ η t E := fun E => by
    rw [hs2_eq, Bint, mul_sum]
    refine sum_le_sum fun a _ => ?_
    rw [mul_sum]
    refine sum_le_sum fun b _ => ?_
    rw [resOf_eq L σ η ht E]
    set r := ‖res (Dens.torusHam_herm L σ η) t E a b‖ ^ 2 with hr
    set D := (ResetGeom.torusL1Dist L a b : ℝ) with hD
    have hr0 : 0 ≤ r := sq_nonneg _
    have hD0 : 0 ≤ D := Nat.cast_nonneg _
    have hst : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht.le
    have h1 : t ^ 2 * D ^ 4 ≤ (1 + Real.sqrt t * D) ^ 4 := by
      have e : t ^ 2 * D ^ 4 = (Real.sqrt t * D) ^ 4 := by
        have h4 : Real.sqrt t ^ 4 = t ^ 2 := by rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, hst]
        rw [mul_pow, h4]
      rw [e]
      exact pow_le_pow_left₀ (by positivity) (by linarith) 4
    have h2 : (X a - X b) ^ 4 * r ≤ θ ^ 4 * D ^ 4 * r := mul_le_mul_of_nonneg_right (hup a b) hr0
    have h3 : θ ^ 4 * D ^ 4 * r ≤ θ ^ 4 / t ^ 3 * (t * r * (1 + Real.sqrt t * D) ^ 4) := by
      have ht3 : 0 < t ^ 3 := by positivity
      rw [div_mul_eq_mul_div, le_div_iff₀ ht3]
      have : θ ^ 4 * D ^ 4 * r * t ^ 3 = θ ^ 4 * r * t * (t ^ 2 * D ^ 4) := by ring
      rw [this]
      have : θ ^ 4 * (t * r * (1 + Real.sqrt t * D) ^ 4) = θ ^ 4 * r * t * (1 + Real.sqrt t * D) ^ 4 := by ring
      rw [this]
      exact mul_le_mul_of_nonneg_left h1 (by positivity)
    exact h2.trans h3
  have hint : IntegrableOn (fun E => θ ^ 4 / t ^ 3 * Bint L σ η t E) (Set.Icc c d) :=
    ((continuous_const.mul (cont_Bint σ η ht)).integrableOn_Icc)
  calc ∫⁻ E in Set.Icc c d, ENNReal.ofReal (hs2 X (res (Dens.torusHam_herm L σ η) t E))
      ≤ ∫⁻ E in Set.Icc c d, ENNReal.ofReal (θ ^ 4 / t ^ 3 * Bint L σ η t E) :=
        lintegral_mono fun E => ENNReal.ofReal_le_ofReal (hpt E)
    _ = ENNReal.ofReal (∫ E in Set.Icc c d, θ ^ 4 / t ^ 3 * Bint L σ η t E) :=
        (ofReal_integral_eq_lintegral_ofReal hint
          (Filter.Eventually.of_forall fun E => mul_nonneg (by positivity) (Bint_nonneg σ η ht E))).symm
    _ = ENNReal.ofReal (θ ^ 4 / t ^ 3 * ∫ E in Set.Icc c d, Bint L σ η t E) := by rw [integral_const_mul]

/-- The spectral bound used on the torus. -/
def Mb (σ c d : ℝ) : ℝ := max (6 + |σ|) (max |c| |d|)

/-- The constant of the torus bound. -/
def Ktor (gF gG : ℝ → ℂ) (σ c d : ℝ) : ℝ := 81 * Real.pi ^ 4 / 4 * Kc gF gG 6 (Mb σ c d)

lemma θL_le_one (hL : 7 ≤ L) : θL L ≤ 1 := by
  have h7 : (7 : ℝ) ≤ L := by exact_mod_cast hL
  have hp := Real.pi_lt_d2
  unfold θL
  rw [div_le_one (by linarith)]
  linarith

variable {F G gF gG : ℝ → ℂ}

/-- One commutator direction. -/
lemma one_X (hL : 7 ≤ L) {σ c d T t : ℝ} (hF : SRep F gF) (hG : SRep G gG)
    (hFs : ∀ x, x ∉ Set.Ioo c d → F x = 0) (hGs : ∀ x, x ∉ Set.Ioo c d → G x = 0) (hGF : ∀ x, G x * F x = F x)
    (ht : 0 < t) (ht1 : t ≤ 1) (hT : 0 < T) (htT : t * T ≤ 1) (η : Torus3D L → Bool) (X : Torus3D L → ℝ)
    (h1 : OpNormLe (cm X (torusHam3DOf L σ η)) (6 * θL L))
    (h2 : OpNormLe (cm X (cm X (torusHam3DOf L σ η))) (6 * θL L ^ 2))
    (hup : ∀ a b, (X a - X b) ^ 4 ≤ θL L ^ 4 * (ResetGeom.torusL1Dist L a b : ℝ) ^ 4) :
    hs2 X (fn (Dens.torusHam_herm L σ η) (fT T F)) ≤
      Kc gF gG 6 (Mb σ c d) / T * (θL L ^ 4 / t ^ 3) * ((∫ E in Set.Icc c d, Bint L σ η t E) + (L : ℝ) ^ 3) := by
  set hH := Dens.torusHam_herm L σ η
  have hθ := θL_pos L
  have hM0 : 0 ≤ Mb σ c d := le_max_of_le_left (by positivity)
  have heig : ∀ k, |hH.eigenvalues k| ≤ Mb σ c d := fun k => (eigOf_le L σ η k).trans (le_max_left _ _)
  have hc : |c| ≤ Mb σ c d := (le_max_left _ _).trans (le_max_right _ _)
  have hd : |d| ≤ Mb σ c d := (le_max_right _ _).trans (le_max_right _ _)
  have hcore := core hH X (κ := 6) hF hG hθ (θL_le_one hL) ht ht1 hT htT hM0 heig hc hd hFs hGs hGF h1 h2
  have hW := W_le σ η X (c := c) (d := d) ht hup
  rw [fev_eq_fT, card_torus3D, Nat.cast_pow] at hcore
  have hK := Kc_nonneg gF gG 6 (Mb σ c d)
  have hBi : 0 ≤ ∫ E in Set.Icc c d, Bint L σ η t E :=
    setIntegral_nonneg measurableSet_Icc fun E _ => Bint_nonneg σ η ht E
  have h3 : ENNReal.ofReal (T * hs2 X (fn hH (fT T F))) ≤ ENNReal.ofReal (Kc gF gG 6 (Mb σ c d) *
      (θL L ^ 4 / t ^ 3 * (∫ E in Set.Icc c d, Bint L σ η t E) + θL L ^ 4 * ((L : ℝ) ^ 3) / t ^ 3)) := by
    refine hcore.trans ?_
    rw [ENNReal.ofReal_mul hK, ENNReal.ofReal_add (by positivity) (by positivity)]
    exact mul_le_mul' le_rfl (add_le_add hW le_rfl)
  rw [ENNReal.ofReal_le_ofReal_iff (by positivity)] at h3
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ hT]
  have e : Kc gF gG 6 (Mb σ c d) * (θL L ^ 4 / t ^ 3 * (∫ E in Set.Icc c d, Bint L σ η t E) +
      θL L ^ 4 * ((L : ℝ) ^ 3) / t ^ 3) = Kc gF gG 6 (Mb σ c d) * (θL L ^ 4 / t ^ 3) *
      ((∫ E in Set.Icc c d, Bint L σ η t E) + (L : ℝ) ^ 3) := by ring
  rw [e] at h3
  linarith

/-- **The torus bound for one configuration.** -/
theorem vol_bound (hL : 7 ≤ L) {σ c d T t : ℝ} (hF : SRep F gF) (hG : SRep G gG)
    (hFs : ∀ x, x ∉ Set.Ioo c d → F x = 0) (hGs : ∀ x, x ∉ Set.Ioo c d → G x = 0) (hGF : ∀ x, G x * F x = F x)
    (ht : 0 < t) (ht1 : t ≤ 1) (hT : 0 < T) (htT : t * T ≤ 1) (η : Torus3D L → Bool) :
    ∑ a, ∑ b, (ResetGeom.torusL1Dist L a b : ℝ) ^ 4 * ‖fn (Dens.torusHam_herm L σ η) (fT T F) a b‖ ^ 2 ≤
      Ktor gF gG σ c d / (T * t ^ 3) * ((∫ E in Set.Icc c d, Bint L σ η t E) + (L : ℝ) ^ 3) := by
  set A := fn (Dens.torusHam_herm L σ η) (fT T F)
  set θ := θL L with hθdef
  have hθ : 0 < θ := θL_pos L
  set B := Kc gF gG 6 (Mb σ c d) / T * (θ ^ 4 / t ^ 3) * ((∫ E in Set.Icc c d, Bint L σ η t E) + (L : ℝ) ^ 3)
    with hBdef
  have hc : ∀ j, hs2 (Xc L j) A ≤ B := fun j =>
    one_X hL hF hG hFs hGs hGF ht ht1 hT htT η _ (opXc1 L σ η j) (opXc2 L σ η j) (dist_upper_c L j)
  have hs : ∀ j, hs2 (Xs L j) A ≤ B := fun j =>
    one_X hL hF hG hFs hGs hGF ht ht1 hT htT η _ (opXs1 L σ η j) (opXs2 L σ η j) (dist_upper_s L j)
  have e : ∑ j, (hs2 (Xc L j) A + hs2 (Xs L j) A) =
      ∑ j, ∑ a, ∑ b, ((Xc L j a - Xc L j b) ^ 4 + (Xs L j a - Xs L j b) ^ 4) * ‖A a b‖ ^ 2 := by
    refine sum_congr rfl fun j _ => ?_
    rw [hs2_eq, hs2_eq, ← sum_add_distrib]
    refine sum_congr rfl fun a _ => ?_
    rw [← sum_add_distrib]
    exact sum_congr rfl fun b _ => by ring
  have swap3 : ∀ f : Fin 3 → Torus3D L → Torus3D L → ℝ, ∑ j, ∑ a, ∑ b, f j a b = ∑ a, ∑ b, ∑ j, f j a b :=
    fun f => by rw [sum_comm]; exact sum_congr rfl fun a _ => sum_comm
  have h1 : ∑ a, ∑ b, (ResetGeom.torusL1Dist L a b : ℝ) ^ 4 * ‖A a b‖ ^ 2 ≤
      27 * Real.pi ^ 4 / (8 * θ ^ 4) * ∑ j, (hs2 (Xc L j) A + hs2 (Xs L j) A) := by
    rw [e, swap3, mul_sum]
    refine sum_le_sum fun a _ => ?_
    rw [mul_sum]
    refine sum_le_sum fun b _ => ?_
    have hl := dist_lower L a b
    have hn : 0 ≤ ‖A a b‖ ^ 2 := sq_nonneg _
    calc (ResetGeom.torusL1Dist L a b : ℝ) ^ 4 * ‖A a b‖ ^ 2
        ≤ 27 * Real.pi ^ 4 / (8 * θ ^ 4) * (∑ j, ((Xc L j a - Xc L j b) ^ 4 + (Xs L j a - Xs L j b) ^ 4)) * ‖A a b‖ ^ 2 :=
          mul_le_mul_of_nonneg_right hl hn
      _ = _ := by rw [mul_assoc, sum_mul]
  have h2 : ∑ j, (hs2 (Xc L j) A + hs2 (Xs L j) A) ≤ 6 * B := by
    calc ∑ j, (hs2 (Xc L j) A + hs2 (Xs L j) A) ≤ ∑ _j : Fin 3, (B + B) :=
          sum_le_sum fun j _ => add_le_add (hc j) (hs j)
      _ = 6 * B := by simp; ring
  have hpos : 0 ≤ 27 * Real.pi ^ 4 / (8 * θ ^ 4) := by positivity
  refine h1.trans ((mul_le_mul_of_nonneg_left h2 hpos).trans (le_of_eq ?_))
  have hθ4 : θ ^ 4 ≠ 0 := by positivity
  have hT0 : T ≠ 0 := hT.ne'
  have ht0 : t ≠ 0 := ht.ne'
  rw [hBdef]
  unfold Ktor
  field_simp
  ring

/-- **Mean over the signs of one column.** -/
theorem col_bound (hL : 7 ≤ L) {σ c d T t C : ℝ} (hF : SRep F gF) (hG : SRep G gG)
    (hFs : ∀ x, x ∉ Set.Ioo c d → F x = 0) (hGs : ∀ x, x ∉ Set.Ioo c d → G x = 0) (hGF : ∀ x, G x * F x = F x)
    (ht : 0 < t) (ht1 : t ≤ 1) (hT : 1 ≤ T) (htT : t * T ≤ 1) (hB : torusFourth L σ t c d ≤ C)
    (b : Torus3D L) :
    ∑ η, (torusProductSpace L).prob η * ∑ a, (ResetGeom.torusL1Dist L a b : ℝ) ^ 4 *
        ‖fn (Dens.torusHam_herm L σ η) (fT T F) a b‖ ^ 2 ≤ Ktor gF gG σ c d / (T * t ^ 3) * (C + 1) := by
  have hT0 : 0 < T := by linarith
  rw [col_avg L σ hF hT b]
  have hL0 : (0 : ℝ) < L := by exact_mod_cast NeZero.pos L
  have hN : (0 : ℝ) < (L : ℝ) ^ 3 := by positivity
  have hK : 0 ≤ Ktor gF gG σ c d / (T * t ^ 3) := by
    unfold Ktor; have := Kc_nonneg gF gG 6 (Mb σ c d); positivity
  have h1 : ∑ η, (torusProductSpace L).prob η * ∑ a, ∑ b',
        (ResetGeom.torusL1Dist L a b' : ℝ) ^ 4 * ‖fn (Dens.torusHam_herm L σ η) (fT T F) a b'‖ ^ 2 ≤
      ∑ η, (torusProductSpace L).prob η * (Ktor gF gG σ c d / (T * t ^ 3) *
        ((∫ E in Set.Icc c d, Bint L σ η t E) + (L : ℝ) ^ 3)) :=
    sum_le_sum fun η _ => mul_le_mul_of_nonneg_left
      (vol_bound hL hF hG hFs hGs hGF ht ht1 hT0 htT η) ((torusProductSpace L).prob_nonneg η)
  have h2 : ∑ η, (torusProductSpace L).prob η * (Ktor gF gG σ c d / (T * t ^ 3) *
        ((∫ E in Set.Icc c d, Bint L σ η t E) + (L : ℝ) ^ 3)) =
      Ktor gF gG σ c d / (T * t ^ 3) * ((L : ℝ) ^ 3 * torusFourth L σ t c d + (L : ℝ) ^ 3) := by
    rw [torusFourth_eq, ← mul_assoc, mul_inv_cancel₀ hN.ne', one_mul]
    have hs1 : ∑ η, (torusProductSpace L).prob η = 1 := (torusProductSpace L).sum_prob_eq_one
    have e : ∀ η, (torusProductSpace L).prob η * (Ktor gF gG σ c d / (T * t ^ 3) *
        ((∫ E in Set.Icc c d, Bint L σ η t E) + (L : ℝ) ^ 3)) =
        Ktor gF gG σ c d / (T * t ^ 3) * ((torusProductSpace L).prob η * ∫ E in Set.Icc c d, Bint L σ η t E)
        + Ktor gF gG σ c d / (T * t ^ 3) * (L : ℝ) ^ 3 * (torusProductSpace L).prob η := fun η => by ring
    simp only [e, sum_add_distrib, ← mul_sum, hs1]
    ring
  rw [h2] at h1
  have h3 : ((L : ℝ) ^ 3)⁻¹ * (Ktor gF gG σ c d / (T * t ^ 3) * ((L : ℝ) ^ 3 * torusFourth L σ t c d + (L : ℝ) ^ 3))
      = Ktor gF gG σ c d / (T * t ^ 3) * (torusFourth L σ t c d + 1) := by
    field_simp
  calc ((L : ℝ) ^ 3)⁻¹ * ∑ η, (torusProductSpace L).prob η * ∑ a, ∑ b',
        (ResetGeom.torusL1Dist L a b' : ℝ) ^ 4 * ‖fn (Dens.torusHam_herm L σ η) (fT T F) a b'‖ ^ 2
      ≤ ((L : ℝ) ^ 3)⁻¹ * (Ktor gF gG σ c d / (T * t ^ 3) * ((L : ℝ) ^ 3 * torusFourth L σ t c d + (L : ℝ) ^ 3)) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = Ktor gF gG σ c d / (T * t ^ 3) * (torusFourth L σ t c d + 1) := h3
    _ ≤ Ktor gF gG σ c d / (T * t ^ 3) * (C + 1) := mul_le_mul_of_nonneg_left (by linarith) hK

end

end Anderson3D.MomTime
