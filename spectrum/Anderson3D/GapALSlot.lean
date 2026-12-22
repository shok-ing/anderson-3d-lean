import Anderson3D.GapALPort
import Anderson3D.GapACondLVarBase

/-!
# Part A, channel `L` in the potential norm: one slot

Tile-level bounds for the weight `singleSlotLWeight` of one deleted bit port in the new Riesz basis.

* `broadN_edge_sum`: the new broad comparison bounds `∑ F_{ij} |f_i - f_j|²`.
* `rieszN_single_opNorm_le`: one-step operator norm.
* `tInv_dual_le_lin`: linear form of the dual norm bound.
* `rieszN_single_sq_le`, `sum_slotV_le`: variance of the single slots, per port and summed.
-/

namespace Anderson3D.GapAL

open scoped BigOperators Matrix ComplexOrder Matrix.Norms.L2Operator
open Anderson3D Anderson3D.StageState Anderson3D.OrdinaryTile
open AndersonTools

noncomputable section

variable {P : ScaleParams} {H : HorizonConfig P} {s l : ℕ}

/-- Upper bound of the port weights. -/
def cPm (P : ScaleParams) : ℝ := P.C_r / P.c_A
/-- Lower bound of the positive port weights. -/
def cPmin (P : ScaleParams) : ℝ := Real.sqrt (min P.q P.w) * (P.c_r / P.C_A)
/-- Row bound of the port matrix. -/
def cRow (P : ScaleParams) (C_pre : ℝ) : ℝ :=
  4 * (2 * P.C_A ^ 2 * (C_pre + P.C_r) / (P.q * P.c_r * P.c_A) + 2 * P.C_r ^ 2)
/-- Constant of the edge sum. -/
def cKB (P : ScaleParams) (C_pre : ℝ) : ℝ := 2 * C_pre / cPmin P ^ 2
/-- Operator norm constant of the port matrix. -/
def cT (P : ScaleParams) : ℝ := 2 * (P.C_A / (P.q * P.c_r) + P.C_r)

lemma cPm_pos (P : ScaleParams) : 0 < cPm P := div_pos (lt_of_lt_of_le P.hcr_pos P.hcr_le) P.hcA_pos

lemma cPmin_pos (P : ScaleParams) : 0 < cPmin P :=
  mul_pos (Real.sqrt_pos.mpr (lt_min P.hq0 P.hw_pos))
    (div_pos P.hcr_pos (lt_of_lt_of_le P.hcA_pos P.hcA_le))

lemma cRow_pos (P : ScaleParams) {C_pre : ℝ} (hC : 0 < C_pre) : 0 < cRow P C_pre := by
  have := P.hq0
  have := P.hcr_pos
  have := P.hcA_pos
  have := lt_of_lt_of_le P.hcA_pos P.hcA_le
  have := lt_of_lt_of_le P.hcr_pos P.hcr_le
  unfold cRow; positivity

lemma cKB_pos (P : ScaleParams) {C_pre : ℝ} (hC : 0 < C_pre) : 0 < cKB P C_pre := by
  have := cPmin_pos P
  unfold cKB; positivity

/-- The abstract port bounds hold at a prestate. -/
lemma portBd_of_pre {T : TileConfig P H s l} {A_pass C_pre : ℝ} {st : TileExecState P H T}
    (hpre : TilePrestateCondP P H T A_pass C_pre st) (ht1 : T.t ≤ 1) :
    PortBd (tilePortT T st) (tilePortP T st) (cPm P) (C_pre ^ 2 * T.t) (cRow P C_pre) := by
  have her := GapACond.tilePrestate_portT_entry_row_fourth hpre ht1
  have hb := fun p => GapACond.tilePrestate_portP_bounds hpre p
  exact {
    sym := fun a b => by
      simpa [Matrix.transpose_apply] using congrFun (congrFun (tilePortT_transpose hpre.hGsym) a) b
    P_nn := fun a => (hb a).2.2.1
    P_le := fun a => (hb a).2.2.2.1
    ent := her.1
    row := her.2.2.1
    Pm_nn := (cPm_pos P).le
    A_nn := mul_nonneg (sq_nonneg _) T.t_pos.le
    R_nn := (cRow_pos P (lt_of_lt_of_le one_pos hpre.hC_ge1)).le }

/-- **Edge sum from the new broad comparison.** -/
theorem broadN_edge_sum {T : TileConfig P H s l} {A_pass C_pre : ℝ} {st : TileExecState P H T}
    (hpre : TilePrestateCondP P H T A_pass C_pre st) (hbr : BroadN T C_pre st)
    (f : PortIdx T → ℂ) (v : Torus3D H.L → ℂ) :
    ∑ i : PortIdx T, ∑ j : PortIdx T, TrialUpdates.entryF (tilePortT T st) i j * ‖f i - f j‖ ^ 2 ≤
      cKB P C_pre * tEnergy T f v := by
  obtain ⟨hPmin_pos, _, hT_ge, _⟩ := GapACond.tilePrestate_portP_pos_of_T_ne hpre
  have hbroad := hbr f v
  unfold TrialUpdates.portDirichlet at hbroad
  have hle : cPmin P ^ 2 * ∑ i : PortIdx T, ∑ j : PortIdx T,
      TrialUpdates.entryF (tilePortT T st) i j * ‖f i - f j‖ ^ 2 ≤
      ∑ i : PortIdx T, ∑ j : PortIdx T, tilePortP T st i * tilePortP T st j *
        TrialUpdates.entryF (tilePortT T st) i j * ‖f i - f j‖ ^ 2 := by
    simp_rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    by_cases h0 : tilePortT T st i j = 0
    · simp [TrialUpdates.entryF, h0]
    · obtain ⟨hi, hj⟩ := hT_ge i j h0
      have hPP : cPmin P ^ 2 ≤ tilePortP T st i * tilePortP T st j := by
        rw [sq]; exact mul_le_mul hi hj hPmin_pos.le (le_trans hPmin_pos.le hi)
      have := mul_le_mul_of_nonneg_right hPP
        (mul_nonneg (sq_nonneg ‖tilePortT T st i j‖) (sq_nonneg ‖f i - f j‖))
      unfold TrialUpdates.entryF; linarith
  unfold cKB
  rw [div_mul_eq_mul_div, le_div_iff₀ (sq_pos_of_pos (cPmin_pos P))]; linarith

/-- Differences of `f` through a splitting. -/
lemma diff_sq_le_split (T : TileConfig P H s l) (f : PortIdx T → ℂ) (v : Torus3D H.L → ℂ)
    (a b : PortIdx T) :
    ‖f a - f b‖ ^ 2 ≤ 3 * (‖f a - v (portSite T a)‖ ^ 2 + ‖f b - v (portSite T b)‖ ^ 2 +
      16 * T.t * tEnergy T f v) := by
  have hE := splitEnergy_nonneg (portSite T) (tb_pos T) f v
  have hosc := (split_parts (portSite T) (tb_pos T) (le_refl (tEnergy T f v))).2.2
    (portSite T a) (portSite T b)
  have hbt : H.clock 0 * T.t ≤ T.t := by
    have := mul_le_mul_of_nonneg_right (H.clock_le_one 0) T.t_pos.le
    rwa [one_mul] at this
  have hosc' : ‖v (portSite T a) - v (portSite T b)‖ ^ 2 ≤ 16 * T.t * tEnergy T f v :=
    hosc.trans (mul_le_mul_of_nonneg_right (by linarith) hE)
  set x := ‖f a - v (portSite T a)‖
  set y := ‖f b - v (portSite T b)‖
  set z := ‖v (portSite T a) - v (portSite T b)‖
  have h1 : ‖f a - f b‖ ≤ x + y + z := by
    have h2 : f a - f b = (f a - v (portSite T a)) - (f b - v (portSite T b)) +
        (v (portSite T a) - v (portSite T b)) := by ring
    rw [h2]
    exact (norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
  have h3 := pow_le_pow_left₀ (norm_nonneg _) h1 2
  nlinarith [sq_nonneg (x - y), sq_nonneg (y - z), sq_nonneg (x - z)]

/-- `singleSlotLWeight` without the mass conditions. -/
lemma singleSlot_eq_slotW {T : TileConfig P H s l} {A_pass C_pre : ℝ} {st : TileExecState P H T}
    (hpre : TilePrestateCondP P H T A_pass C_pre st) (p : PortIdx T) (c : ℂ) (D_xx : ℝ) :
    singleSlotLWeight T st p c D_xx =
      slotW (tilePortT T st) (tilePortP T st) p c (‖c‖ ^ 2 - tilePortP T st p ^ 2 / D_xx) := by
  have hm : ∀ a, ¬ 0 < tilePortMass2 T st a → tilePortMass2 T st a = 0 := fun a ha =>
    le_antisymm (not_lt.mp ha) (GapACond.tilePrestate_portP_bounds hpre a).1
  funext a b
  unfold singleSlotLWeight slotW
  by_cases ha : 0 < tilePortMass2 T st a
  · by_cases hb : 0 < tilePortMass2 T st b
    · simp only [ha, hb, true_and, TrialUpdates.entryF]
    · rw [ite_eq_right fun h => hb h.2.1]
      have h0 : tilePortT T st p b = 0 := tilePortT_eq_zero_of_mass_zero (Or.inr (hm b hb))
      simp [h0]
  · rw [ite_eq_right fun h => ha h.1]
    have h0 : tilePortT T st a p = 0 := tilePortT_eq_zero_of_mass_zero (Or.inl (hm a ha))
    simp [h0]

lemma slotW_symm {D : ℕ} {T0 : Matrix (Fin D) (Fin D) ℂ} {P0 : Fin D → ℝ}
    (hsym : ∀ a b, T0 b a = T0 a b) (p : Fin D) (c : ℂ) (d : ℝ) (a b : Fin D) :
    slotW T0 P0 p c d b a = slotW T0 P0 p c d a b := by
  unfold slotW
  by_cases h : a ≠ p ∧ b ≠ p
  · rw [ite_eq_left h, ite_eq_left ⟨h.2, h.1⟩, hsym a b, hsym p b, hsym a p]
    have h1 : c * star (T0 a b) * T0 p b * T0 a p = c * star (T0 a b) * T0 a p * T0 p b := by ring
    rw [h1]; ring
  · rw [ite_eq_right h, ite_eq_right fun h' => h ⟨h'.2, h'.1⟩]

/-- Constant of the one-step bound. -/
def cStep (P : ScaleParams) (C_pre M_c : ℝ) : ℝ :=
  let KQ := 6 * C_pre ^ 2 * cRow P C_pre + 48 * cRow P C_pre ^ 2
  cPm P ^ 2 * (M_c * Real.sqrt (cKB P C_pre * KQ) + (M_c ^ 2 + 2) * KQ)

/-- **One-step operator norm of a single slot** in the new Riesz basis. -/
theorem rieszN_single_opNorm_le {T : TileConfig P H s l} {A_pass C_pre M_c : ℝ}
    {st : TileExecState P H T} (hpre : TilePrestateCondP P H T A_pass C_pre st)
    (hbr : BroadN T C_pre st) (ht1 : T.t ≤ 1) (hMc : 0 ≤ M_c) (p : PortIdx T) (c : ℂ) (D_xx : ℝ)
    (hc_bd : ‖c‖ ≤ M_c * T.t ^ (Freedman.aPar - 1 / 2))
    (hD_bd : |tilePortP T st p ^ 2 / D_xx| ≤ 2) :
    ‖rieszN T (singleSlotLWeight T st p c D_xx)‖ ≤ cStep P C_pre M_c * T.t ^ Freedman.sPar := by
  have ht_pos := T.t_pos
  have hC_pos : 0 < C_pre := lt_of_lt_of_le one_pos hpre.hC_ge1
  have hR := cRow_pos P hC_pos
  have hKB := cKB_pos P hC_pos
  have hPm := cPm_pos P
  have hbd := portBd_of_pre hpre ht1
  set T0 := tilePortT T st
  set P0 := tilePortP T st
  set d := ‖c‖ ^ 2 - P0 p ^ 2 / D_xx with hd
  let KQ := 6 * C_pre ^ 2 * cRow P C_pre + 48 * cRow P C_pre ^ 2
  have hKQ : 0 < KQ := by dsimp only [KQ]; positivity
  have hcst : 0 ≤ cStep P C_pre M_c := by unfold cStep; positivity
  rw [singleSlot_eq_slotW hpre]
  refine rieszN_opNorm_le_of_form T (slotW_symm hbd.sym p c d)
    (mul_nonneg hcst (Real.rpow_nonneg ht_pos.le _)) fun f v => ?_
  set E := tEnergy T f v
  have hE : 0 ≤ E := splitEnergy_nonneg (portSite T) (tb_pos T) f v
  have hα := (split_parts (portSite T) (tb_pos T) (le_refl (tEnergy T f v))).1
  have hB := broadN_edge_sum hpre hbr f v
  have hQ : ∑ a, ∑ b, ‖T0 a p‖ ^ 2 * ‖T0 p b‖ ^ 2 * ‖f a - f b‖ ^ 2 ≤ KQ * T.t * E := by
    refine (quad_sum_le hbd p f (fun a => f a - v (portSite T a)) (Ω := 16 * T.t * E)
      (diff_sq_le_split T f v) (by positivity)).trans ?_
    have := mul_le_mul_of_nonneg_left hα
      (by positivity : 0 ≤ 6 * (C_pre ^ 2 * T.t) * cRow P C_pre)
    dsimp only [KQ]; linarith
  have hTri : ∑ a, ∑ b, ‖T0 a b‖ * ‖T0 a p‖ * ‖T0 p b‖ * ‖f a - f b‖ ^ 2 ≤
      Real.sqrt (cKB P C_pre * KQ) * Real.sqrt T.t * E := by
    refine le_of_sq_le_sq ?_ (by positivity)
    refine (tri_sum_sq_le p f hB hQ).trans_eq ?_
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt ht_pos.le]; ring
  have hc_sqt : ‖c‖ * Real.sqrt T.t ≤ M_c * T.t ^ Freedman.sPar := by
    have hmul := mul_le_mul_of_nonneg_right hc_bd (Real.sqrt_nonneg T.t)
    have h1 : M_c * T.t ^ (Freedman.aPar - 1 / 2) * Real.sqrt T.t = M_c * T.t ^ Freedman.aPar := by
      rw [mul_assoc, Real.sqrt_eq_rpow, ← Real.rpow_add ht_pos]; congr 2; ring
    rw [h1] at hmul
    exact hmul.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge ht_pos ht1
      (by unfold Freedman.aPar Freedman.sPar; norm_num)) hMc)
  have hdt : |d| * T.t ≤ (M_c ^ 2 + 2) * T.t ^ Freedman.sPar := by
    have h1 : |d| ≤ ‖c‖ ^ 2 + 2 := (abs_sub _ _).trans (by
      rw [abs_of_nonneg (sq_nonneg _)]; linarith)
    have h2 : ‖c‖ ^ 2 * T.t ≤ (M_c * T.t ^ Freedman.aPar) ^ 2 := by
      have hmul := mul_le_mul_of_nonneg_right hc_bd (Real.sqrt_nonneg T.t)
      have h3 : M_c * T.t ^ (Freedman.aPar - 1 / 2) * Real.sqrt T.t = M_c * T.t ^ Freedman.aPar := by
        rw [mul_assoc, Real.sqrt_eq_rpow, ← Real.rpow_add ht_pos]; congr 2; ring
      rw [h3] at hmul
      have h4 := pow_le_pow_left₀ (by positivity) hmul 2
      rwa [mul_pow, Real.sq_sqrt ht_pos.le] at h4
    have h5 : (T.t ^ Freedman.aPar) ^ 2 ≤ T.t ^ Freedman.sPar := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul ht_pos.le]
      exact Real.rpow_le_rpow_of_exponent_ge ht_pos ht1
        (by unfold Freedman.aPar Freedman.sPar; norm_num)
    have h6 : T.t ≤ T.t ^ Freedman.sPar := by
      conv_lhs => rw [← Real.rpow_one T.t]
      exact Real.rpow_le_rpow_of_exponent_ge ht_pos ht1 (by unfold Freedman.sPar; norm_num)
    have h7 := mul_le_mul_of_nonneg_right h1 ht_pos.le
    have h8 := mul_le_mul_of_nonneg_left h5 (sq_nonneg M_c)
    rw [mul_pow] at h2
    linarith
  have hpt : ∀ a b, |slotW T0 P0 p c d a b * ‖f a - f b‖ ^ 2| ≤
      cPm P ^ 2 * (2 * ‖c‖ * (‖T0 a b‖ * ‖T0 a p‖ * ‖T0 p b‖ * ‖f a - f b‖ ^ 2) +
        |d| * (‖T0 a p‖ ^ 2 * ‖T0 p b‖ ^ 2 * ‖f a - f b‖ ^ 2)) := fun a b => by
    have hnn : 0 ≤ cPm P ^ 2 * (2 * ‖c‖ * (‖T0 a b‖ * ‖T0 a p‖ * ‖T0 p b‖ * ‖f a - f b‖ ^ 2) +
        |d| * (‖T0 a p‖ ^ 2 * ‖T0 p b‖ ^ 2 * ‖f a - f b‖ ^ 2)) := by positivity
    unfold slotW
    split_ifs
    · rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (hbd.P_nn a), abs_of_nonneg (hbd.P_nn b),
        abs_of_nonneg (sq_nonneg ‖f a - f b‖)]
      have h1 : |-2 * (c * star (T0 a b) * T0 a p * T0 p b).re + d * ‖T0 a p‖ ^ 2 * ‖T0 p b‖ ^ 2| ≤
          2 * (‖c‖ * ‖T0 a b‖ * ‖T0 a p‖ * ‖T0 p b‖) + |d| * ‖T0 a p‖ ^ 2 * ‖T0 p b‖ ^ 2 := by
        refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [abs_mul, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
          refine mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm _).trans_eq ?_) (by norm_num)
          rw [norm_mul, norm_mul, norm_mul, norm_star]
        · rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg ‖T0 a p‖), abs_of_nonneg (sq_nonneg ‖T0 p b‖)]
      have hPP : P0 a * P0 b ≤ cPm P ^ 2 := by
        rw [sq]; exact mul_le_mul (hbd.P_le a) (hbd.P_le b) (hbd.P_nn b) hPm.le
      have h2 := mul_le_mul_of_nonneg_right (mul_le_mul hPP h1 (abs_nonneg _) (sq_nonneg _))
        (sq_nonneg ‖f a - f b‖)
      exact h2.trans_eq (by ring)
    · rw [zero_mul, abs_zero]; exact hnn
  have hsum : |∑ a, ∑ b, slotW T0 P0 p c d a b * ‖f a - f b‖ ^ 2| ≤
      cPm P ^ 2 * (2 * ‖c‖ * (∑ a, ∑ b, ‖T0 a b‖ * ‖T0 a p‖ * ‖T0 p b‖ * ‖f a - f b‖ ^ 2) +
        |d| * ∑ a, ∑ b, ‖T0 a p‖ ^ 2 * ‖T0 p b‖ ^ 2 * ‖f a - f b‖ ^ 2) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum fun a _ => (Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun b _ => hpt a b)).trans_eq ?_
    simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  have e1 : ‖c‖ * (∑ a, ∑ b, ‖T0 a b‖ * ‖T0 a p‖ * ‖T0 p b‖ * ‖f a - f b‖ ^ 2) ≤
      M_c * Real.sqrt (cKB P C_pre * KQ) * T.t ^ Freedman.sPar * E := by
    have h1 := mul_le_mul_of_nonneg_left hTri (norm_nonneg c)
    have h2 := mul_le_mul_of_nonneg_right hc_sqt
      (by positivity : 0 ≤ Real.sqrt (cKB P C_pre * KQ) * E)
    linarith
  have e2 : |d| * (∑ a, ∑ b, ‖T0 a p‖ ^ 2 * ‖T0 p b‖ ^ 2 * ‖f a - f b‖ ^ 2) ≤
      (M_c ^ 2 + 2) * KQ * T.t ^ Freedman.sPar * E := by
    have h1 := mul_le_mul_of_nonneg_left hQ (abs_nonneg d)
    have h2 := mul_le_mul_of_nonneg_right hdt (by positivity : 0 ≤ KQ * E)
    linarith
  have e3 : 0 ≤ (M_c ^ 2 + 2) * KQ * T.t ^ Freedman.sPar * E := by positivity
  have e4 := mul_le_mul_of_nonneg_left (add_le_add e1 e2) (sq_nonneg (cPm P))
  have e5 := mul_nonneg (sq_nonneg (cPm P)) e3
  have e6 : cStep P C_pre M_c * T.t ^ Freedman.sPar * E =
      cPm P ^ 2 * (M_c * Real.sqrt (cKB P C_pre * KQ) * T.t ^ Freedman.sPar * E +
        (M_c ^ 2 + 2) * KQ * T.t ^ Freedman.sPar * E) := by
    unfold cStep; dsimp only [KQ]; ring
  rw [e6]
  have e7 : 0 ≤ cPm P ^ 2 * (|d| * ∑ a, ∑ b, ‖T0 a p‖ ^ 2 * ‖T0 p b‖ ^ 2 * ‖f a - f b‖ ^ 2) :=
    mul_nonneg (sq_nonneg _) (mul_nonneg (abs_nonneg _)
      (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity))
  linarith

/-- Weighted mean inequality behind the linear form of the dual bound. -/
lemma young_t {t x y : ℝ} (ht : 0 < t) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    t * x ^ (1 / 3 : ℝ) * y ^ (2 / 3 : ℝ) ≤ x + t ^ (3 / 2 : ℝ) * y := by
  have h1 := Real.geom_mean_le_arith_mean2_weighted (by norm_num : (0 : ℝ) ≤ 1 / 3)
    (by norm_num : (0 : ℝ) ≤ 2 / 3) hx (by positivity : 0 ≤ t ^ (3 / 2 : ℝ) * y) (by norm_num)
  have h2 : (t ^ (3 / 2 : ℝ) * y) ^ (2 / 3 : ℝ) = t * y ^ (2 / 3 : ℝ) := by
    rw [Real.mul_rpow (Real.rpow_nonneg ht.le _) hy, ← Real.rpow_mul ht.le]
    norm_num
  rw [h2] at h1
  have h3 : 0 ≤ t ^ (3 / 2 : ℝ) * y := by positivity
  linarith

/-- **Dual norm bound, linear form.** -/
theorem tInv_dual_le_lin (T : TileConfig P H s l) (g : PortIdx T → ℂ) (hg : ∑ a, g a = 0) :
    Traces.vecNormSq (tInv T *ᵥ g) ≤
      18 * (Traces.vecNormSq g + T.t ^ (3 / 2 : ℝ) * (TrialUpdates.vecL1Norm g) ^ 2) := by
  have h1 := tInv_dual_sq_le T g hg
  have hn := Traces.vecNorm_nonneg g
  have hl : 0 ≤ TrialUpdates.vecL1Norm g := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have h2 : (Traces.vecNorm g) ^ (2 / 3 : ℝ) = (Traces.vecNormSq g) ^ (1 / 3 : ℝ) := by
    rw [← Traces.vecNorm_sq, ← Real.rpow_natCast, ← Real.rpow_mul hn]; norm_num
  have h3 : (TrialUpdates.vecL1Norm g) ^ (4 / 3 : ℝ) =
      ((TrialUpdates.vecL1Norm g) ^ 2) ^ (2 / 3 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hl]; norm_num
  rw [h2, h3] at h1
  have h4 := young_t T.t_pos (Traces.vecNormSq_nonneg g) (sq_nonneg (TrialUpdates.vecL1Norm g))
  have h5 := mul_nonneg (Real.rpow_nonneg T.t_pos.le (3 / 2 : ℝ))
    (sq_nonneg (TrialUpdates.vecL1Norm g))
  linarith

/-- Linear part of the slot variance at the port `p`. -/
def slotV (T : TileConfig P H s l) (st : TileExecState P H T) (R : ℝ) (f : PortIdx T → ℂ)
    (p : PortIdx T) : ℝ :=
  (∑ a, ‖tilePortT T st a p‖ ^ 2 * linY (tilePortT T st) (tilePortP T st) f p a) +
    T.t ^ (3 / 2 : ℝ) * R * (∑ a, linY (tilePortT T st) (tilePortP T st) f p a) +
    T.t * edgeE (tilePortT T st) f p

lemma slotV_nonneg (T : TileConfig P H s l) (st : TileExecState P H T) {R : ℝ} (hR : 0 ≤ R)
    (f : PortIdx T → ℂ) (p : PortIdx T) : 0 ≤ slotV T st R f p := by
  have h1 : 0 ≤ ∑ a, ‖tilePortT T st a p‖ ^ 2 * linY (tilePortT T st) (tilePortP T st) f p a :=
    Finset.sum_nonneg fun _ _ => mul_nonneg (sq_nonneg _) (linY_nonneg _ _ _ _ _)
  have h2 : 0 ≤ ∑ a, linY (tilePortT T st) (tilePortP T st) f p a :=
    Finset.sum_nonneg fun _ _ => linY_nonneg _ _ _ _ _
  have h3 := edgeE_nonneg (tilePortT T st) f p
  have := T.t_pos
  unfold slotV; positivity

/-- Constant of the slot variance. -/
def cVar (P : ScaleParams) (C_pre : ℝ) : ℝ :=
  18 * (6 * cPm P ^ 2 + 24 * cPm P ^ 4 * C_pre ^ 2 * (C_pre ^ 2 + cRow P C_pre) +
    8 * cPm P ^ 4 * cRow P C_pre ^ 2 * (C_pre ^ 2 + cRow P C_pre))

/-- **Slot variance, pointwise in the port.** -/
theorem rieszN_single_sq_le {T : TileConfig P H s l} {A_pass C_pre : ℝ}
    {st : TileExecState P H T} (hpre : TilePrestateCondP P H T A_pass C_pre st) (ht1 : T.t ≤ 1)
    (p : PortIdx T) (c : ℂ) (D_xx : ℝ) (u : PortIdx T → ℂ) :
    let f := tInv T *ᵥ u
    Traces.vecNormSq (rieszN T (singleSlotLWeight T st p c D_xx) *ᵥ u) ≤
      cVar P C_pre * (‖c‖ ^ 2 * slotV T st (cRow P C_pre) f p +
        (‖c‖ ^ 2 - tilePortP T st p ^ 2 / D_xx) ^ 2 * (T.t * edgeE (tilePortT T st) f p)) := by
  intro f
  have ht_pos := T.t_pos
  have hC_pos : 0 < C_pre := lt_of_lt_of_le one_pos hpre.hC_ge1
  have hR := cRow_pos P hC_pos
  have hPm := cPm_pos P
  have hbd := portBd_of_pre hpre ht1
  rw [singleSlot_eq_slotW hpre]
  set d := ‖c‖ ^ 2 - tilePortP T st p ^ 2 / D_xx
  set T0 := tilePortT T st with hT0
  set P0 := tilePortP T st with hP0
  have hsymw := slotW_symm (P0 := P0) hbd.sym p c d
  have hg0 : ∑ a, slotG T0 P0 p c d f a = 0 := by
    have h := sum_lapC_mulVec hsymw f
    simp only [lapC_mulVec] at h
    exact h
  have hmv : rieszN T (slotW T0 P0 p c d) *ᵥ u = tInv T *ᵥ slotG T0 P0 p c d f := by
    have h2 : slotG T0 P0 p c d f = lapC (slotW T0 P0 p c d) *ᵥ f :=
      funext fun a => (lapC_mulVec _ f a).symm
    rw [h2, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, rieszN]
  rw [hmv]
  refine (tInv_dual_le_lin T _ hg0).trans ?_
  have h2 := slotG_two_le hbd p c d f
  have h1 := slotG_one_le hbd p c d f
  have hτ : T.t ^ (3 / 2 : ℝ) ≤ T.t := by
    conv_rhs => rw [← Real.rpow_one T.t]
    exact Real.rpow_le_rpow_of_exponent_ge ht_pos ht1 (by norm_num)
  have hτ0 : 0 ≤ T.t ^ (3 / 2 : ℝ) := Real.rpow_nonneg ht_pos.le _
  have he := edgeE_nonneg T0 f p
  have h1' := mul_le_mul_of_nonneg_left h1 hτ0
  set S2 := ∑ a, ‖T0 a p‖ ^ 2 * linY T0 P0 f p a with hS2
  set S1 := ∑ a, linY T0 P0 f p a with hS1
  have hS20 : 0 ≤ S2 := Finset.sum_nonneg fun _ _ => mul_nonneg (sq_nonneg _) (linY_nonneg _ _ _ _ _)
  have hS10 : 0 ≤ S1 := Finset.sum_nonneg fun _ _ => linY_nonneg _ _ _ _ _
  set R := cRow P C_pre
  set Pm := cPm P
  set e := edgeE T0 f p
  set τ := T.t ^ (3 / 2 : ℝ)
  have ht2 : T.t ^ 2 ≤ T.t := by nlinarith
  have hτt : τ * T.t ≤ T.t := by nlinarith
  -- the three kinds of terms
  have k1 : 24 * Pm ^ 4 * (C_pre ^ 2 * T.t) ^ 2 * ‖c‖ ^ 2 * e +
      τ * (24 * Pm ^ 4 * (C_pre ^ 2 * T.t) * R * ‖c‖ ^ 2 * e) ≤
      24 * Pm ^ 4 * C_pre ^ 2 * (C_pre ^ 2 + R) * (‖c‖ ^ 2 * (T.t * e)) := by
    have a1 := mul_le_mul_of_nonneg_left ht2 (by positivity : 0 ≤ 24 * Pm ^ 4 * C_pre ^ 4 * ‖c‖ ^ 2 * e)
    have a2 := mul_le_mul_of_nonneg_left hτt
      (by positivity : 0 ≤ 24 * Pm ^ 4 * C_pre ^ 2 * R * ‖c‖ ^ 2 * e)
    linarith
  have k2 : 8 * Pm ^ 4 * (C_pre ^ 2 * T.t) * R ^ 2 * d ^ 2 * e +
      τ * (8 * Pm ^ 4 * R ^ 3 * d ^ 2 * e) ≤
      8 * Pm ^ 4 * R ^ 2 * (C_pre ^ 2 + R) * (d ^ 2 * (T.t * e)) := by
    have a2 := mul_le_mul_of_nonneg_left hτ (by positivity : 0 ≤ 8 * Pm ^ 4 * R ^ 3 * d ^ 2 * e)
    linarith
  have k3 : 6 * Pm ^ 2 * ‖c‖ ^ 2 * S2 + τ * (6 * Pm ^ 2 * R * ‖c‖ ^ 2 * S1) =
      6 * Pm ^ 2 * (‖c‖ ^ 2 * (S2 + τ * R * S1)) := by ring
  have hV : slotV T st R f p = S2 + τ * R * S1 + T.t * e := rfl
  have hX : 0 ≤ ‖c‖ ^ 2 * (S2 + τ * R * S1) := by positivity
  have hY : 0 ≤ ‖c‖ ^ 2 * (T.t * e) := by positivity
  have hZ : 0 ≤ d ^ 2 * (T.t * e) := by positivity
  set c1 := 6 * Pm ^ 2
  set c2 := 24 * Pm ^ 4 * C_pre ^ 2 * (C_pre ^ 2 + R)
  set c3 := 8 * Pm ^ 4 * R ^ 2 * (C_pre ^ 2 + R)
  have hc1 : 0 ≤ c1 := by dsimp only [c1]; positivity
  have hc2 : 0 ≤ c2 := by dsimp only [c2]; positivity
  have hc3 : 0 ≤ c3 := by dsimp only [c3]; positivity
  have hcv : cVar P C_pre = 18 * (c1 + c2 + c3) := rfl
  rw [hcv, hV]
  have m1 := mul_nonneg hc2 hX
  have m2 := mul_nonneg hc3 hX
  have m3 := mul_nonneg hc1 hY
  have m4 := mul_nonneg hc3 hY
  have m5 := mul_nonneg hc1 hZ
  have m6 := mul_nonneg hc2 hZ
  linarith

/-- Constant of the summed slot variance. -/
def cVarS (P : ScaleParams) (C_pre C_8 : ℝ) : ℝ :=
  (2 * C_8 ^ 2 * cPm P ^ 2 + 2 * cT P ^ 2 * cPm P ^ 2 * cRow P C_pre + 1) * cKB P C_pre

/-- **Slot variance, summed over the ports.** -/
theorem sum_slotV_le {T : TileConfig P H s l} {A_pass C_pre C_8 : ℝ}
    {st : TileExecState P H T} (hpre : TilePrestateCondP P H T A_pass C_pre st)
    (hbr : BroadN T C_pre st) (ht1 : T.t ≤ 1)
    (hgram : ∀ p : PortIdx T,
      Traces.OpNormLe (Matrix.diagonal (fun i => tilePortT T st i p) * tilePortT T st)
        (C_8 * T.t ^ ((Freedman.deltaPar / 2 + Freedman.etaPar) / 2)) ∧
      Traces.OpNormLe (Matrix.diagonal (fun i => tilePortT T st i p) *
        (tilePortT T st).map (starRingEnd ℂ))
        (C_8 * T.t ^ ((Freedman.deltaPar / 2 + Freedman.etaPar) / 2)))
    (f : PortIdx T → ℂ) (v : Torus3D H.L → ℂ) :
    ∑ p, slotV T st (cRow P C_pre) f p ≤
      cVarS P C_pre C_8 * T.t ^ Freedman.sPar * tEnergy T f v := by
  have ht_pos := T.t_pos
  have hC_pos : 0 < C_pre := lt_of_lt_of_le one_pos hpre.hC_ge1
  have hR := cRow_pos P hC_pos
  have hKB := cKB_pos P hC_pos
  have hbd := portBd_of_pre hpre ht1
  have hB := broadN_edge_sum hpre hbr f v
  have hE : 0 ≤ tEnergy T f v := splitEnergy_nonneg (portSite T) (tb_pos T) f v
  have hop := (GapACond.tilePrestate_portT_opNormLe hpre ht1).2
  have h2 := sum_linY_weighted_le hbd f (fun a => (hgram a).1) (fun a => (hgram a).2) hB
  have h1 := sum_linY_le hbd f hop hB
  have h3 : ∑ p, edgeE (tilePortT T st) f p ≤ cKB P C_pre * tEnergy T f v := by
    rw [sum_edgeE_eq]; exact hB
  set E := tEnergy T f v
  set y := T.t ^ Freedman.sPar
  have hy : 0 < y := Real.rpow_pos_of_pos ht_pos _
  have hG : (C_8 * T.t ^ ((Freedman.deltaPar / 2 + Freedman.etaPar) / 2)) ^ 2 ≤ C_8 ^ 2 * y := by
    rw [mul_pow, ← Real.rpow_natCast (T.t ^ _) 2, ← Real.rpow_mul ht_pos.le]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge ht_pos ht1
      (by unfold Freedman.deltaPar Freedman.etaPar Freedman.sPar; norm_num)) (sq_nonneg _)
  have hτ : T.t ^ (3 / 2 : ℝ) * (cT P / Real.sqrt T.t) ^ 2 ≤ cT P ^ 2 * y := by
    rw [div_pow, Real.sq_sqrt ht_pos.le]
    have h4 : T.t ^ (3 / 2 : ℝ) = T.t ^ (1 / 2 : ℝ) * T.t := by
      conv_rhs => rhs; rw [← Real.rpow_one T.t]
      rw [← Real.rpow_add ht_pos]; norm_num
    have h5 : T.t ^ (1 / 2 : ℝ) ≤ y := Real.rpow_le_rpow_of_exponent_ge ht_pos ht1
      (by unfold Freedman.sPar; norm_num)
    calc T.t ^ (3 / 2 : ℝ) * (cT P ^ 2 / T.t) = cT P ^ 2 * T.t ^ (1 / 2 : ℝ) := by
          rw [h4]; field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left h5 (sq_nonneg _)
  have ht_y : T.t ≤ y := by
    conv_lhs => rw [← Real.rpow_one T.t]
    exact Real.rpow_le_rpow_of_exponent_ge ht_pos ht1 (by unfold Freedman.sPar; norm_num)
  have hBE : 0 ≤ cKB P C_pre * E := by positivity
  have hsum : ∑ p, slotV T st (cRow P C_pre) f p =
      (∑ p, ∑ a, ‖tilePortT T st a p‖ ^ 2 * linY (tilePortT T st) (tilePortP T st) f p a) +
      T.t ^ (3 / 2 : ℝ) * cRow P C_pre *
        (∑ p, ∑ a, linY (tilePortT T st) (tilePortP T st) f p a) +
      T.t * ∑ p, edgeE (tilePortT T st) f p := by
    unfold slotV
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  rw [hsum]
  have t1 := h2.trans (mul_le_mul_of_nonneg_right hG
    (by positivity : 0 ≤ 2 * cPm P ^ 2 * (cKB P C_pre * E)) |>.trans_eq' (by ring))
  have t2 := mul_le_mul_of_nonneg_left h1
    (by positivity : 0 ≤ T.t ^ (3 / 2 : ℝ) * cRow P C_pre)
  have t2' := mul_le_mul_of_nonneg_right hτ
    (by positivity : 0 ≤ 2 * cPm P ^ 2 * cRow P C_pre * (cKB P C_pre * E))
  have t3 := (mul_le_mul_of_nonneg_left h3 ht_pos.le).trans (mul_le_mul_of_nonneg_right ht_y hBE)
  have hfin : cVarS P C_pre C_8 * y * E = C_8 ^ 2 * y * (2 * cPm P ^ 2 * (cKB P C_pre * E)) +
      cT P ^ 2 * y * (2 * cPm P ^ 2 * cRow P C_pre * (cKB P C_pre * E)) +
      y * (cKB P C_pre * E) := by unfold cVarS; ring
  rw [hfin]
  have t2'' : T.t ^ (3 / 2 : ℝ) * cRow P C_pre *
      (2 * (cT P / Real.sqrt T.t) ^ 2 * cPm P ^ 2 * (cKB P C_pre * E)) =
      T.t ^ (3 / 2 : ℝ) * (cT P / Real.sqrt T.t) ^ 2 *
        (2 * cPm P ^ 2 * cRow P C_pre * (cKB P C_pre * E)) := by ring
  have t2t := t2.trans_eq t2''
  exact add_le_add (add_le_add t1 (t2t.trans t2')) t3

end

end Anderson3D.GapAL
