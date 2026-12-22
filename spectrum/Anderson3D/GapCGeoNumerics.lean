import Anderson3D.GapCSeparation
import Anderson3D.HeatProcessExec

/-!
# Part C geometry: the BFS numerics `N1`–`N5` from smallness of `t_0`

Concrete radii at stage `j` (`t = t_j = H.clock j`):

* guard radius `g j = C_g t^{-u}`;
* component connection radius `Rc j = ⌊t^{-8}⌋` (`HeatExec.clearingRConn`);
* exploration radius `D j = ⌊e^{ν z_j}⌋ · Rc j`;
* heat-leaf radius `Rf j = t^{-(8+ν)}` and installation radius `R4 j = t^{-4}`.

With `geoCguard q C_g = (C_g + 1) / (1 - q^u)`, all five numerics hold as soon as
`t_0 ≤ geoClockNum q C_g = 1 / (2 (1 + geoCguard q C_g))`; the constants are `C_exp = 1`,
`C_guard = geoCguard q C_g`, `C_clr_rad = 1 + C_g`. They depend on `q` and `C_g` only.

`geoClockThresh` also contains the thresholds needed by `earlyTerminalMetric_concrete`, and
`clock_zero_le_of_sigma` turns smallness of `t_0` into smallness of `σ`.
-/

namespace Anderson3D.GapC

open scoped BigOperators
open Anderson3D Anderson3D.StageState Anderson3D.Multiscale AndersonTools

noncomputable section

variable {P : ScaleParams} {H : HorizonConfig P}

/-! ## 1. Constants depending on `q` only -/

/-- Accumulated guard constant `(C_g + 1) / (1 - q^u)`. -/
def geoCguard (q C_g : ℝ) : ℝ := (C_g + 1) / (1 - q ^ Freedman.uPar)

/-- Clock threshold for the BFS numerics. -/
def geoClockNum (q C_g : ℝ) : ℝ := 1 / (2 * (1 + geoCguard q C_g))

/-- Sum of the two class constants, as a function of `q`. -/
def geoClassK (q : ℝ) : ℝ :=
  2 / (1 - q ^ (3 * Freedman.uPar)) + 2 / (1 - q ^ (1 + Freedman.ehPar))

lemma geoClassK_eq (P : ScaleParams) : classConstOrd P + classConstClr P = geoClassK P.q := rfl

lemma one_sub_rpow_pos {q β : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hβ : 0 < β) : 0 < 1 - q ^ β :=
  sub_pos.mpr (Real.rpow_lt_one hq0.le hq1 hβ)

lemma three_u_pos : 0 < 3 * Freedman.uPar := by have := Freedman.uPar_pos; linarith
lemma one_eh_pos : 0 < 1 + Freedman.ehPar := by have := Freedman.ehPar_pos; linarith
lemma seven_eh_pos : 0 < 7 - Freedman.ehPar := by unfold Freedman.ehPar; norm_num

lemma geoClassK_pos {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) : 0 < geoClassK q := by
  have h1 := one_sub_rpow_pos hq0 hq1 three_u_pos
  have h2 := one_sub_rpow_pos hq0 hq1 one_eh_pos
  unfold geoClassK
  positivity

lemma one_le_geoCguard {q C_g : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hCg : 0 ≤ C_g) :
    1 ≤ geoCguard q C_g := by
  have h1 := one_sub_rpow_pos hq0 hq1 Freedman.uPar_pos
  have h2 : 0 ≤ q ^ Freedman.uPar := Real.rpow_nonneg hq0.le _
  unfold geoCguard
  rw [le_div_iff₀ h1]
  linarith

lemma geoClockNum_pos {q C_g : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hCg : 0 ≤ C_g) :
    0 < geoClockNum q C_g := by
  have := one_le_geoCguard hq0 hq1 hCg
  unfold geoClockNum
  positivity

lemma geoClockNum_le {q C_g : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hCg : 0 ≤ C_g) :
    geoClockNum q C_g ≤ 1 / 4 := by
  have := one_le_geoCguard hq0 hq1 hCg
  unfold geoClockNum
  exact one_div_le_one_div_of_le (by norm_num) (by linarith)

/-! ## 2. Clock comparisons -/

lemma clock_le_zero (H : HorizonConfig P) (j : ℕ) : H.clock j ≤ H.clock 0 := by
  have h := clock_rpow_le_zero H (one_pos) j
  rwa [Real.rpow_one, Real.rpow_one] at h

lemma clock_rpow_neg_mono (H : HorizonConfig P) {x y : ℝ} (hxy : x ≤ y) (j : ℕ) :
    (H.clock j) ^ (-x) ≤ (H.clock j) ^ (-y) :=
  Real.rpow_le_rpow_of_exponent_ge (H.clock_pos j) (H.clock_le_one j) (by linarith)

/-- A constant is absorbed by one power of the clock. -/
lemma const_mul_clock_rpow_neg_le (H : HorizonConfig P) {A x y : ℝ} (hA : 0 ≤ A)
    (hxy : x + 1 ≤ y) (hsmall : A * H.clock 0 ≤ 1) (j : ℕ) :
    A * (H.clock j) ^ (-x) ≤ (H.clock j) ^ (-y) := by
  have ht := H.clock_pos j
  have h1 : (H.clock j) ^ (-x) ≤ (H.clock j) ^ (-(y - 1)) := clock_rpow_neg_mono H (by linarith) j
  have h2 : (H.clock j) ^ (-(y - 1)) = H.clock j * (H.clock j) ^ (-y) := by
    rw [show -(y - 1) = 1 + -y by ring, Real.rpow_add ht, Real.rpow_one]
  have h3 : A * H.clock j ≤ 1 := (mul_le_mul_of_nonneg_left (clock_le_zero H j) hA).trans hsmall
  have h4 : 0 ≤ (H.clock j) ^ (-y) := Real.rpow_nonneg ht.le _
  calc A * (H.clock j) ^ (-x) ≤ A * (H.clock j * (H.clock j) ^ (-y)) :=
        mul_le_mul_of_nonneg_left (h1.trans h2.le) hA
    _ = (A * H.clock j) * (H.clock j) ^ (-y) := by ring
    _ ≤ 1 * (H.clock j) ^ (-y) := mul_le_mul_of_nonneg_right h3 h4
    _ = (H.clock j) ^ (-y) := one_mul _

/-! ## 3. Concrete radii -/

/-- Component connection radius at stage `j`. -/
def geoRc (H : HorizonConfig P) (j : ℕ) : ℕ := HeatExec.clearingRConn (H.clock j)

/-- Exploration radius `⌊e^{ν z_j}⌋ · Rc j`. -/
def geoD (H : HorizonConfig P) (j : ℕ) : ℝ :=
  (Nat.floor (Real.exp (Freedman.nuPar * H.zClock j)) : ℝ) * (geoRc H j : ℝ)

/-- Heat-leaf radius `t_j^{-(8+ν)}`. -/
def geoRf (H : HorizonConfig P) (j : ℕ) : ℝ := (H.clock j) ^ (-(8 + Freedman.nuPar))

/-- Installation radius `t_j^{-4}`. -/
def geoR4 (H : HorizonConfig P) (j : ℕ) : ℝ := (H.clock j) ^ (-(4 : ℝ))

/-- Guard radius `C_g t_j^{-u}` (the same expression as `GapA.guardRad`). -/
def geoGuard (H : HorizonConfig P) (C_g : ℝ) (j : ℕ) : ℝ := C_g * (H.clock j) ^ (-Freedman.uPar)

lemma geoGuard_nonneg (H : HorizonConfig P) {C_g : ℝ} (hCg : 0 ≤ C_g) (j : ℕ) :
    0 ≤ geoGuard H C_g j :=
  mul_nonneg hCg (Real.rpow_nonneg (H.clock_pos j).le _)

lemma geoRc_le (H : HorizonConfig P) (j : ℕ) : (geoRc H j : ℝ) ≤ (H.clock j) ^ (-(8 : ℝ)) :=
  Nat.floor_le (Real.rpow_nonneg (H.clock_pos j).le _)

lemma clock_nu_mul_eight (H : HorizonConfig P) (j : ℕ) :
    (H.clock j) ^ (-Freedman.nuPar) * (H.clock j) ^ (-(8 : ℝ)) = geoRf H j := by
  unfold geoRf
  rw [← Real.rpow_add (H.clock_pos j)]
  congr 1
  ring

lemma geoD_le (H : HorizonConfig P) (j : ℕ) : geoD H j ≤ geoRf H j := by
  have h1 : (Nat.floor (Real.exp (Freedman.nuPar * H.zClock j)) : ℝ) ≤
      (H.clock j) ^ (-Freedman.nuPar) := by
    rw [← exp_mul_zClock P H]
    exact Nat.floor_le (Real.exp_pos _).le
  rw [← clock_nu_mul_eight]
  exact mul_le_mul h1 (geoRc_le H j) (Nat.cast_nonneg _) (Real.rpow_nonneg (H.clock_pos j).le _)

/-! ## 4. The numerics -/

/-- `N1`. -/
theorem geoN1 (H : HorizonConfig P) {C_g : ℝ} (hCg : 0 ≤ C_g) (j : ℕ) :
    ∑ i ∈ Finset.Ioc 0 j, geoGuard H C_g i ≤
      geoCguard P.q C_g * Real.exp (Freedman.uPar * H.zClock j) := by
  have h1 := one_sub_rpow_pos P.hq0 P.hq_lt1 Freedman.uPar_pos
  refine (guard_sum_le P H hCg j).trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le)
  exact div_le_div_of_nonneg_right (by linarith) h1.le

/-- `N2`. -/
theorem geoN2 (H : HorizonConfig P) {C_g : ℝ} (hCg : 0 ≤ C_g)
    (hsmall : H.clock 0 ≤ geoClockNum P.q C_g) (j : ℕ) :
    geoD H j + ∑ i ∈ Finset.Ioc 0 j, geoGuard H C_g i ≤ (H.clock j) ^ (-Freedman.K0Par) / 2 := by
  have hG := one_le_geoCguard P.hq0 P.hq_lt1 hCg
  have h1 := geoN1 H hCg j
  rw [exp_mul_zClock P H] at h1
  have h2 : (H.clock j) ^ (-Freedman.uPar) ≤ geoRf H j :=
    clock_rpow_neg_mono H (by unfold Freedman.uPar Freedman.nuPar; norm_num) j
  have h3 : 2 * (1 + geoCguard P.q C_g) * H.clock 0 ≤ 1 := by
    have hpos : 0 < 2 * (1 + geoCguard P.q C_g) := by linarith
    have := (le_div_iff₀ hpos).mp hsmall
    linarith
  have h4 := const_mul_clock_rpow_neg_le H (x := 8 + Freedman.nuPar) (y := Freedman.K0Par)
    (by linarith) (by unfold Freedman.K0Par Freedman.nuPar; norm_num) h3 j
  have h5 : geoCguard P.q C_g * (H.clock j) ^ (-Freedman.uPar) ≤ geoCguard P.q C_g * geoRf H j :=
    mul_le_mul_of_nonneg_left h2 (by linarith)
  have h6 := geoD_le H j
  change 2 * (1 + geoCguard P.q C_g) * geoRf H j ≤ _ at h4
  linarith

/-- `N3` with `C_exp = 1`. -/
theorem geoN3 (H : HorizonConfig P) (j : ℕ) :
    geoD H j ≤ 1 * Real.exp ((8 + Freedman.nuPar) * H.zClock j) := by
  rw [exp_mul_zClock P H, one_mul]
  exact geoD_le H j

/-- `N4`. -/
theorem geoN4 (H : HorizonConfig P) {C_g : ℝ} (hCg : 0 ≤ C_g)
    (hsmall : H.clock 0 ≤ geoClockNum P.q C_g) (j : ℕ) :
    geoRf H j ≤ (H.clock j) ^ (-Freedman.K0Par) / 2 := by
  have h1 := hsmall.trans (geoClockNum_le P.hq0 P.hq_lt1 hCg)
  have h2 := const_mul_clock_rpow_neg_le H (A := 2) (x := 8 + Freedman.nuPar)
    (y := Freedman.K0Par) (by norm_num) (by unfold Freedman.K0Par Freedman.nuPar; norm_num)
    (by linarith) j
  change 2 * geoRf H j ≤ _ at h2
  linarith

/-- `N5` with `C_clr_rad = 1 + C_g`. -/
theorem geoN5 (H : HorizonConfig P) {C_g : ℝ} (hCg : 0 ≤ C_g) (j : ℕ) :
    geoR4 H j + geoGuard H C_g j ≤ (1 + C_g) * (H.clock j) ^ (-4 : ℝ) := by
  have h1 : (H.clock j) ^ (-Freedman.uPar) ≤ (H.clock j) ^ (-(4 : ℝ)) :=
    clock_rpow_neg_mono H (by unfold Freedman.uPar; norm_num) j
  have h2 := mul_le_mul_of_nonneg_left h1 hCg
  unfold geoR4 geoGuard
  linarith

/-! ## 5. One clock threshold for everything -/

/-- Metric threshold for one class: `t_0 ≤ A^{1/δ}` with
`A = min (c / (24 K C)) (c (1 - q^δ) / (48 C))`. -/
def geoClassA (q K C c δ : ℝ) : ℝ := min (c / (24 * K * C)) (c * (1 - q ^ δ) / (48 * C))

/-- **The clock threshold**: BFS numerics, and separation + slope of both terminal classes.
Depends only on `q`, the guard constant and the group constants. -/
def geoClockThresh (q C_g C_ord c_o C_clr c_c : ℝ) : ℝ :=
  min (geoClockNum q C_g)
    (min ((geoClassA q (geoClassK q) C_ord c_o (3 * Freedman.uPar)) ^ (1 / (3 * Freedman.uPar)))
      ((geoClassA q (geoClassK q) C_clr c_c (7 - Freedman.ehPar)) ^ (1 / (7 - Freedman.ehPar))))

lemma geoClassA_pos {q K C c δ : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hK : 0 < K) (hC : 1 ≤ C)
    (hc : 0 < c) (hδ : 0 < δ) : 0 < geoClassA q K C c δ := by
  have h1 := one_sub_rpow_pos hq0 hq1 hδ
  have h2 : 0 < C := by linarith
  exact lt_min (by positivity) (by positivity)

lemma geoClockThresh_pos {q C_g C_ord c_o C_clr c_c : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hCg : 0 ≤ C_g) (hCo : 1 ≤ C_ord) (hco : 0 < c_o) (hCc : 1 ≤ C_clr) (hcc : 0 < c_c) :
    0 < geoClockThresh q C_g C_ord c_o C_clr c_c := by
  have hK := geoClassK_pos hq0 hq1
  exact lt_min (geoClockNum_pos hq0 hq1 hCg)
    (lt_min (Real.rpow_pos_of_pos (geoClassA_pos hq0 hq1 hK hCo hco three_u_pos) _)
      (Real.rpow_pos_of_pos (geoClassA_pos hq0 hq1 hK hCc hcc seven_eh_pos) _))

lemma clock_rpow_le_of_le_rpow (H : HorizonConfig P) {A δ : ℝ} (hA : 0 < A) (hδ : 0 < δ)
    (h : H.clock 0 ≤ A ^ (1 / δ)) : (H.clock 0) ^ δ ≤ A := by
  have h1 := Real.rpow_le_rpow (H.clock_pos 0).le h hδ.le
  rwa [← Real.rpow_mul hA.le, one_div, inv_mul_cancel₀ hδ.ne', Real.rpow_one] at h1

lemma class_small (H : HorizonConfig P) {K C c δ : ℝ} (hK : 0 < K) (hC : 1 ≤ C) (hc : 0 < c)
    (hδ : 0 < δ) (h : H.clock 0 ≤ (geoClassA P.q K C c δ) ^ (1 / δ)) :
    (H.clock 0) ^ δ ≤ c / (24 * K * C) ∧
      (12 * C / c) * ((H.clock 0) ^ δ / (1 - P.q ^ δ)) ≤ 1 / 4 := by
  have h1 := clock_rpow_le_of_le_rpow H (geoClassA_pos P.hq0 P.hq_lt1 hK hC hc hδ) hδ h
  have hq := one_sub_rpow_pos P.hq0 P.hq_lt1 hδ
  have hC0 : 0 < C := by linarith
  refine ⟨h1.trans (min_le_left _ _), ?_⟩
  have h2 : (H.clock 0) ^ δ / (1 - P.q ^ δ) ≤ c / (48 * C) := by
    rw [div_le_iff₀ hq]
    calc (H.clock 0) ^ δ ≤ c * (1 - P.q ^ δ) / (48 * C) := h1.trans (min_le_right _ _)
      _ = c / (48 * C) * (1 - P.q ^ δ) := by ring
  calc (12 * C / c) * ((H.clock 0) ^ δ / (1 - P.q ^ δ)) ≤ (12 * C / c) * (c / (48 * C)) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = 1 / 4 := by field_simp; norm_num

/-- **Retained-terminal metric from the single clock threshold.** -/
theorem earlyTerminalMetric_of_thresh {S0 : Stage0StartData P H}
    {I : RepairedStageReplayInputs P H} {C_g C_ord C_clr c_o c_c : ℝ}
    (hCo : 1 ≤ C_ord) (hCc : 1 ≤ C_clr) (hco : 0 < c_o) (hcc : 0 < c_c)
    (hO : RunOrdInstallGroups P H S0 I (ceilM H (3 * Freedman.uPar) C_ord) (ordSep H c_o))
    (hC : RunClrInstallGroups P H S0 I (ceilM H (1 + Freedman.ehPar) C_clr) (clrSep H c_c))
    (hsmall : H.clock 0 ≤ geoClockThresh P.q C_g C_ord c_o C_clr c_c) :
    EarlyTerminalMetric P H S0 I (16 * geoClassK P.q * C_ord) (16 * geoClassK P.q * C_clr) := by
  have hK := geoClassK_pos P.hq0 P.hq_lt1
  obtain ⟨h1, h2⟩ := class_small H hK hCo hco three_u_pos
    (hsmall.trans ((min_le_right _ _).trans (min_le_left _ _)))
  obtain ⟨h3, h4⟩ := class_small H hK hCc hcc seven_eh_pos
    (hsmall.trans ((min_le_right _ _).trans (min_le_right _ _)))
  exact earlyTerminalMetric_concrete hCo hCc hco hcc hO hC h1 h3 (by linarith)

/-! ## 6. From `σ` to the clock -/

lemma clock_zero_eq_lam_sq (H : HorizonConfig P) : H.clock 0 = H.lam ^ 2 := by
  rw [H.lam_sq]
  exact Replay.clockM_zero P.σ P.q H.m

/-- `t_0 = λ_m² ≤ 4 σ²`, so `σ ≤ √τ / 2` gives `t_0 ≤ τ`, for every horizon. -/
lemma clock_zero_le_of_sigma (H : HorizonConfig P) {τ : ℝ} (hτ : 0 ≤ τ)
    (hσ : P.σ ≤ Real.sqrt τ / 2) : H.clock 0 ≤ τ := by
  rw [clock_zero_eq_lam_sq]
  have h1 : H.lam ≤ Real.sqrt τ := by linarith [H.lam_le_two_sigma]
  calc H.lam ^ 2 ≤ Real.sqrt τ ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
    _ = τ := Real.sq_sqrt hτ

end

end Anderson3D.GapC
