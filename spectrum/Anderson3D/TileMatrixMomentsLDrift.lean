/-
# Local Matrix Channel L Drift Bounds

Proves one-step operator-norm drift for Channel 6 (`recL`)
directly from `TilePrestateCond`.
-/
import Anderson3D.TileMatrixMomentsLBase

namespace Anderson3D.OrdinaryTile

open scoped BigOperators ENNReal NNReal Matrix ComplexOrder Matrix.Norms.L2Operator
open Filter MeasureTheory Set Topology
open Anderson3D
open Anderson3D.StageState
open AndersonTools

noncomputable section

section ChannelLDrift

variable {P : ScaleParams} {H : HorizonConfig P} {s l : ℕ}

/-! ### 3. Channel `L` Drift (`step_L_drift_ideal_le`, `step_L_drift_casc_lin_le`, `step_L_drift_casc_rem_le`, `step_L_drift_unstopped`) -/

/-- Idealized `L` drift operator norm bound via `idealized_L_linear_mean_form_le` and broad energy comparison. -/
private lemma step_L_drift_ideal_le {C_pre A_pass M1 M2 : ℝ}
    (hC_pre : 1 ≤ C_pre) (hM1 : 0 ≤ M1) (hM2 : 0 ≤ M2)
    {T : TileConfig P H s l} {st : TileExecState P H T}
    (hpre : TilePrestateCond P H T A_pass C_pre st) (ht1 : T.t ≤ 1)
    (m1 : PortIdx T → ℂ) (m2 : PortIdx T → ℝ)
    (hm1 : ∀ p, ‖m1 p‖ ≤ M1 * Real.sqrt T.t * T.t ^ Freedman.aStarPar)
    (hm2 : ∀ p, |m2 p| ≤ M2 * T.t ^ Freedman.aStarPar) :
    let T0 := tilePortT T st; let F0 := TrialUpdates.entryF T0; let P0 := tilePortP T st
    let P_max := P.C_r / P.c_A; let P_min := Real.sqrt (min P.q P.w) * (P.c_r / P.C_A)
    let C_row : ℝ := 4 * (2 * P.C_A ^ 2 * (C_pre + P.C_r) / (P.q * P.c_r * P.c_A) + 2 * P.C_r ^ 2)
    let C_T : ℝ := 2 * (P.C_A / (P.q * P.c_r) + P.C_r)
    let w_ideal : PortIdx T → PortIdx T → ℝ := fun a b =>
      ∑ p : PortIdx T, if 0 < tilePortMass2 T st a ∧ 0 < tilePortMass2 T st b ∧ a ≠ p ∧ b ≠ p then
        P0 a * P0 b * (-2 * (m1 p * star (T0 a b) * T0 a p * T0 p b).re + m2 p * F0 a p * F0 p b) else 0
    ‖rieszLMat T w_ideal‖ ≤
      (4 * P_max ^ 2 * C_T * M1 * C_pre / P_min ^ 2 + 32 * P_max ^ 2 * M1 * C_pre * C_row +
        4 * P_max ^ 2 * M2 * C_row * C_pre / P_min ^ 2) * T.t ^ Freedman.aStarPar := by
  intro T0 F0 P0 P_max P_min C_row C_T w_ideal
  have ht_pos := T.t_pos; have hsqt := Real.sqrt_pos.mpr ht_pos
  have hC_pos : 0 < C_pre := by linarith
  have hCA := lt_of_lt_of_le P.hcA_pos P.hcA_le; have hCr := lt_of_lt_of_le P.hcr_pos P.hcr_le
  have hPmax_pos : 0 < P_max := div_pos hCr P.hcA_pos
  have hPmin_pos : 0 < P_min := mul_pos (Real.sqrt_pos.mpr (lt_min P.hq0 P.hw_pos)) (div_pos P.hcr_pos hCA)
  have hCrow_pos : 0 < C_row := by have := P.hq0; have := P.hcr_pos; have := P.hcA_pos; positivity
  have hCT_pos : 0 < C_T := by have := P.hq0; have := P.hcr_pos; positivity
  have hTsym : ∀ a b, T0 b a = T0 a b := fun a b => by
    simpa [Matrix.transpose_apply] using congrFun (congrFun (tilePortT_transpose hpre.hGsym) a) b
  have hFsym : ∀ a b, F0 b a = F0 a b := fun a b => by unfold F0 TrialUpdates.entryF; rw [hTsym a b]
  have her := tilePrestate_portT_entry_row_fourth hpre ht1
  have hT_pt : ∀ a b, ‖T0 a b‖ ≤ C_pre * Real.sqrt T.t := fun a b => by
    rw [← Real.sqrt_sq (norm_nonneg (T0 a b))]
    exact (Real.sqrt_le_sqrt (her.1 a b)).trans_eq (by rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hC_pos.le])
  have hT_op := (tilePrestate_portT_opNormLe hpre ht1).2
  have hbroad := (tilePrestate_portP_pos_of_T_ne hpre).2.2.2
  have hw_sym : ∀ a b, w_ideal b a = w_ideal a b := fun a b => Finset.sum_congr rfl fun p _ => by
    by_cases hc : 0 < tilePortMass2 T st a ∧ 0 < tilePortMass2 T st b ∧ a ≠ p ∧ b ≠ p
    · have hc' : 0 < tilePortMass2 T st b ∧ 0 < tilePortMass2 T st a ∧ b ≠ p ∧ a ≠ p := ⟨hc.2.1, hc.1, hc.2.2.2, hc.2.2.1⟩
      rw [ite_eq_left hc', ite_eq_left hc, hFsym p b, hFsym a p, show m1 p * star (T0 b a) * T0 b p * T0 p a =
        m1 p * star (T0 a b) * T0 a p * T0 p b by rw [hTsym a b, hTsym p b, hTsym a p]; ring]; ring
    · have hc' : ¬(0 < tilePortMass2 T st b ∧ 0 < tilePortMass2 T st a ∧ b ≠ p ∧ a ≠ p) := fun h => hc ⟨h.2.1, h.1, h.2.2.2, h.2.2.1⟩
      rw [ite_eq_right hc', ite_eq_right hc]
  have hB_nn : 0 ≤ (4 * P_max ^ 2 * C_T * M1 * C_pre / P_min ^ 2 + 32 * P_max ^ 2 * M1 * C_pre * C_row +
      4 * P_max ^ 2 * M2 * C_row * C_pre / P_min ^ 2) * T.t ^ Freedman.aStarPar :=
    mul_nonneg (add_nonneg (add_nonneg
      (div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) hCT_pos.le) hM1) hC_pos.le) (sq_nonneg _))
      (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) hM1) hC_pos.le) hCrow_pos.le))
      (div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) hM2) hCrow_pos.le) hC_pos.le) (sq_nonneg _)))
      (Real.rpow_nonneg ht_pos.le _)
  refine riesz_opNormLe_of_real_graphLaplacian_quadForm T w_ideal (fun a b => (hw_sym a b).symm) hB_nn fun f => ?_
  let w_full : PortIdx T → PortIdx T → ℝ := fun a b =>
    P0 a * P0 b * (-2 * (star (T0 a b) * (T0 * Matrix.diagonal m1 * T0) a b).re)
  let w_miss : PortIdx T → PortIdx T → ℝ := fun a b =>
    ∑ p : PortIdx T, if a = p ∨ b = p then P0 a * P0 b * (2 * (m1 p * star (T0 a b) * T0 a p * T0 p b).re) else 0
  let w_q : PortIdx T → PortIdx T → ℝ := fun a b =>
    ∑ p : PortIdx T, if 0 < tilePortMass2 T st a ∧ 0 < tilePortMass2 T st b ∧ a ≠ p ∧ b ≠ p then
      P0 a * P0 b * (m2 p * F0 a p * F0 p b) else 0
  have hsplit : ∀ a b, w_ideal a b = w_full a b + w_miss a b + w_q a b := fun a b => by
    have hTMT : (T0 * Matrix.diagonal m1 * T0) a b = ∑ p, m1 p * T0 a p * T0 p b := by
      rw [Matrix.mul_apply]; refine Finset.sum_congr rfl fun p _ => ?_
      rw [Matrix.mul_diagonal]; ring
    dsimp only [w_ideal, w_full, w_miss, w_q]
    rw [hTMT, Finset.mul_sum, Complex.re_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    by_cases hm : 0 < tilePortMass2 T st a ∧ 0 < tilePortMass2 T st b
    · by_cases hp : a = p ∨ b = p
      · have hne : ¬(a ≠ p ∧ b ≠ p) := by tauto
        rw [ite_eq_right (fun h => hne h.2.2), ite_eq_left hp, ite_eq_right (fun h => hne h.2.2),
          show star (T0 a b) * (m1 p * T0 a p * T0 p b) = m1 p * star (T0 a b) * T0 a p * T0 p b by ring]; ring
      · push Not at hp
        rw [ite_eq_left ⟨hm.1, hm.2, hp.1, hp.2⟩, ite_eq_right (by tauto), ite_eq_left ⟨hm.1, hm.2, hp.1, hp.2⟩,
          show star (T0 a b) * (m1 p * T0 a p * T0 p b) = m1 p * star (T0 a b) * T0 a p * T0 p b by ring]; ring
    · have hTab : T0 a b = 0 := by
        by_cases ha0 : 0 < tilePortMass2 T st a
        · have hb0 : ¬ 0 < tilePortMass2 T st b := fun hb => hm ⟨ha0, hb⟩
          exact tilePortT_eq_zero_of_mass_zero (Or.inr (le_antisymm (not_lt.mp hb0) (tilePrestate_portP_bounds hpre b).1))
        · exact tilePortT_eq_zero_of_mass_zero (Or.inl (le_antisymm (not_lt.mp ha0) (tilePrestate_portP_bounds hpre a).1))
      have hne_m : ¬(0 < tilePortMass2 T st a ∧ 0 < tilePortMass2 T st b ∧ a ≠ p ∧ b ≠ p) := fun h => hm ⟨h.1, h.2.1⟩
      simp only [ite_eq_right hne_m, hTab, star_zero, mul_zero, zero_mul, Complex.zero_re, ite_self, add_zero]
  have hform_split : (1 / 2 : ℝ) * ∑ a, ∑ b, w_ideal a b * (f a - f b) ^ 2 =
      ((1 / 2 : ℝ) * ∑ a, ∑ b, w_full a b * (f a - f b) ^ 2) +
      ((1 / 2 : ℝ) * ∑ a, ∑ b, w_miss a b * (f a - f b) ^ 2) +
      ((1 / 2 : ℝ) * ∑ a, ∑ b, w_q a b * (f a - f b) ^ 2) := by
    have hsum : ∑ a, ∑ b, w_ideal a b * (f a - f b) ^ 2 =
        (∑ a, ∑ b, w_full a b * (f a - f b) ^ 2) + (∑ a, ∑ b, w_miss a b * (f a - f b) ^ 2) +
        (∑ a, ∑ b, w_q a b * (f a - f b) ^ 2) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun b _ => by rw [hsplit a b]; ring
    rw [hsum]; ring
  set Ef := (Traces.cInner (fun i => (f i : ℂ)) (localPortEnergyGram T.Q_0 (H.clock 0) T.t *ᵥ (fun i => (f i : ℂ)))).re
  -- Part 1: Full idealized linear form via `idealized_L_linear_mean_form_le`
  have h1_bd : |(1 / 2 : ℝ) * ∑ a, ∑ b, w_full a b * (f a - f b) ^ 2| ≤
      (4 * P_max ^ 2 * C_T * M1 * C_pre / P_min ^ 2 * T.t ^ Freedman.aStarPar) * Ef := by
    have hre : (1 / 2 : ℝ) * ∑ a, ∑ b, w_full a b * (f a - f b) ^ 2 =
        -(∑ a, ∑ b, ((P0 a * P0 b : ℝ) : ℂ) * star (T0 a b) * (T0 * Matrix.diagonal m1 * T0) a b * ((f a - f b : ℝ) : ℂ) ^ 2).re := by
      rw [Complex.re_sum, ← Finset.sum_neg_distrib, Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => ?_
      rw [Complex.re_sum, ← Finset.sum_neg_distrib, Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => ?_
      have hr : (((P0 a * P0 b : ℝ) : ℂ) * star (T0 a b) * (T0 * Matrix.diagonal m1 * T0) a b * ((f a - f b : ℝ) : ℂ) ^ 2).re =
          P0 a * P0 b * (f a - f b) ^ 2 * (star (T0 a b) * (T0 * Matrix.diagonal m1 * T0) a b).re := by
        rw [show ((P0 a * P0 b : ℝ) : ℂ) * star (T0 a b) * (T0 * Matrix.diagonal m1 * T0) a b * ((f a - f b : ℝ) : ℂ) ^ 2 =
          ((P0 a * P0 b * (f a - f b) ^ 2 : ℝ) : ℂ) * (star (T0 a b) * (T0 * Matrix.diagonal m1 * T0) a b) by push_cast; ring,
          Complex.re_ofReal_mul]
      dsimp only [w_full]; rw [hr]; ring
    rw [hre, abs_neg]
    have hid := TrialUpdates.idealized_L_linear_mean_form_le T0 P0 m1 f hPmax_pos.le
      (div_nonneg hCT_pos.le hsqt.le) (mul_nonneg (mul_nonneg hM1 hsqt.le) (Real.rpow_nonneg ht_pos.le _))
      (fun i => by rw [abs_of_nonneg (tilePrestate_portP_bounds hpre i).2.2.1]; exact (tilePrestate_portP_bounds hpre i).2.2.2.1)
      hT_op hm1
    have hhs : Traces.hsNormSq (TrialUpdates.matComm (Matrix.diagonal fun i => (f i : ℂ)) T0) ≤ (2 * C_pre / P_min ^ 2) * Ef := by
      have heq : Traces.hsNormSq (TrialUpdates.matComm (Matrix.diagonal fun i => (f i : ℂ)) T0) =
          ∑ i, ∑ j, F0 i j * ‖(f i : ℂ) - (f j : ℂ)‖ ^ 2 := by
        unfold Traces.hsNormSq; refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        rw [TrialUpdates.matComm_diag_apply, norm_mul, mul_pow]; unfold F0 TrialUpdates.entryF; ring
      rw [heq]; exact hbroad (fun i => (f i : ℂ))
    calc |(∑ a, ∑ b, ((P0 a * P0 b : ℝ) : ℂ) * star (T0 a b) * (T0 * Matrix.diagonal m1 * T0) a b * ((f a - f b : ℝ) : ℂ) ^ 2).re|
        ≤ ‖∑ a, ∑ b, ((P0 a * P0 b : ℝ) : ℂ) * star (T0 a b) * (T0 * Matrix.diagonal m1 * T0) a b * ((f a - f b : ℝ) : ℂ) ^ 2‖ := Complex.abs_re_le_norm _
      _ ≤ 2 * P_max ^ 2 * (C_T / Real.sqrt T.t) * (M1 * Real.sqrt T.t * T.t ^ Freedman.aStarPar) *
            Traces.hsNormSq (TrialUpdates.matComm (Matrix.diagonal fun i => (f i : ℂ)) T0) := hid
      _ ≤ 2 * P_max ^ 2 * (C_T / Real.sqrt T.t) * (M1 * Real.sqrt T.t * T.t ^ Freedman.aStarPar) * ((2 * C_pre / P_min ^ 2) * Ef) :=
          mul_le_mul_of_nonneg_left hhs (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (div_nonneg hCT_pos.le hsqt.le))
            (mul_nonneg (mul_nonneg hM1 hsqt.le) (Real.rpow_nonneg ht_pos.le _)))
      _ = _ := by field_simp [hsqt.ne']; ring
  -- Part 2: Missing `a = p ∨ b = p` terms via row sum
  have h2_bd : |(1 / 2 : ℝ) * ∑ a, ∑ b, w_miss a b * (f a - f b) ^ 2| ≤
      (32 * P_max ^ 2 * M1 * C_pre * C_row * T.t ^ Freedman.aStarPar) * Ef := by
    have hmsym : ∀ a b, w_miss b a = w_miss a b := fun a b => Finset.sum_congr rfl fun p _ => by
      by_cases hp : a = p ∨ b = p
      · have hp' : b = p ∨ a = p := hp.symm
        rw [ite_eq_left hp', ite_eq_left hp, show m1 p * star (T0 b a) * T0 b p * T0 p a =
          m1 p * star (T0 a b) * T0 a p * T0 p b by rw [hTsym a b, hTsym p b, hTsym a p]; ring]; ring
      · rw [ite_eq_right (fun h => hp h.symm), ite_eq_right hp]
    have hrow : ∀ a, ∑ b, |w_miss a b| ≤ 4 * P_max ^ 2 * M1 * C_pre * C_row * T.t ^ Freedman.aStarPar := fun a => by
      have hent : ∀ b, |w_miss a b| ≤ 4 * P_max ^ 2 * (M1 * C_pre * T.t * T.t ^ Freedman.aStarPar) * F0 a b := fun b => by
        have hsub : ∀ p, |if a = p ∨ b = p then P0 a * P0 b * (2 * (m1 p * star (T0 a b) * T0 a p * T0 p b).re) else 0| ≤
            (if p = a then 2 * P_max ^ 2 * (M1 * C_pre * T.t * T.t ^ Freedman.aStarPar) * F0 a b else 0) +
            (if p = b then 2 * P_max ^ 2 * (M1 * C_pre * T.t * T.t ^ Freedman.aStarPar) * F0 a b else 0) := fun p => by
          have hpt_bd : ∀ q, q = a ∨ q = b → |P0 a * P0 b * (2 * (m1 q * star (T0 a b) * T0 a q * T0 q b).re)| ≤
              2 * P_max ^ 2 * (M1 * C_pre * T.t * T.t ^ Freedman.aStarPar) * F0 a b := fun q hq => by
            rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (tilePrestate_portP_bounds hpre a).2.2.1,
              abs_of_nonneg (tilePrestate_portP_bounds hpre b).2.2.1, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
            have hPP := mul_le_mul (tilePrestate_portP_bounds hpre a).2.2.2.1 (tilePrestate_portP_bounds hpre b).2.2.2.1
              (tilePrestate_portP_bounds hpre b).2.2.1 hPmax_pos.le
            rw [← sq] at hPP
            have hre : |(m1 q * star (T0 a b) * T0 a q * T0 q b).re| ≤ (M1 * C_pre * T.t * T.t ^ Freedman.aStarPar) * F0 a b := by
              refine (Complex.abs_re_le_norm _).trans ?_; rw [norm_mul, norm_mul, norm_mul, norm_star]
              rcases hq with hqa | hqb
              · rw [hqa]
                have h1 := mul_le_mul (hm1 a) (hT_pt a a) (norm_nonneg _) (mul_nonneg (mul_nonneg hM1 hsqt.le) (Real.rpow_nonneg ht_pos.le _))
                have h2 : (M1 * Real.sqrt T.t * T.t ^ Freedman.aStarPar) * (C_pre * Real.sqrt T.t) = M1 * C_pre * T.t * T.t ^ Freedman.aStarPar := by
                  linear_combination M1 * C_pre * T.t ^ Freedman.aStarPar * Real.mul_self_sqrt ht_pos.le
                rw [h2] at h1
                calc ‖m1 a‖ * ‖T0 a b‖ * ‖T0 a a‖ * ‖T0 a b‖ = (‖m1 a‖ * ‖T0 a a‖) * F0 a b := by unfold F0 TrialUpdates.entryF; ring
                  _ ≤ _ := mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
              · rw [hqb]
                have h1 := mul_le_mul (hm1 b) (hT_pt b b) (norm_nonneg _) (mul_nonneg (mul_nonneg hM1 hsqt.le) (Real.rpow_nonneg ht_pos.le _))
                have h2 : (M1 * Real.sqrt T.t * T.t ^ Freedman.aStarPar) * (C_pre * Real.sqrt T.t) = M1 * C_pre * T.t * T.t ^ Freedman.aStarPar := by
                  linear_combination M1 * C_pre * T.t ^ Freedman.aStarPar * Real.mul_self_sqrt ht_pos.le
                rw [h2] at h1
                calc ‖m1 b‖ * ‖T0 a b‖ * ‖T0 a b‖ * ‖T0 b b‖ = (‖m1 b‖ * ‖T0 b b‖) * F0 a b := by unfold F0 TrialUpdates.entryF; ring
                  _ ≤ _ := mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
            exact (mul_le_mul hPP (mul_le_mul_of_nonneg_left hre (by norm_num : (0 : ℝ) ≤ 2))
              (mul_nonneg (by norm_num) (abs_nonneg _)) (sq_nonneg _)).trans_eq (by ring)
          have hnn : 0 ≤ 2 * P_max ^ 2 * (M1 * C_pre * T.t * T.t ^ Freedman.aStarPar) * F0 a b :=
            mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (mul_nonneg (mul_nonneg (mul_nonneg hM1 hC_pos.le) ht_pos.le) (Real.rpow_nonneg ht_pos.le _))) (sq_nonneg _)
          by_cases ha : p = a
          · rw [ite_eq_left (Or.inl ha.symm), ite_eq_left ha]
            exact (hpt_bd p (Or.inl ha)).trans (le_add_of_nonneg_right (by split_ifs <;> first | exact hnn | exact le_rfl))
          · by_cases hb : p = b
            · rw [ite_eq_left (Or.inr hb.symm), ite_eq_right ha, ite_eq_left hb, zero_add]
              exact hpt_bd p (Or.inr hb)
            · rw [ite_eq_right (fun h => h.elim (fun h1 => ha h1.symm) (fun h2 => hb h2.symm)), ite_eq_right ha, ite_eq_right hb, abs_zero, add_zero]
        refine ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p _ => hsub p)).trans_eq ?_
        rw [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']; simp; ring
      calc ∑ b, |w_miss a b|
          ≤ 4 * P_max ^ 2 * (M1 * C_pre * T.t * T.t ^ Freedman.aStarPar) * ∑ b, F0 a b := by
            rw [Finset.mul_sum]; exact Finset.sum_le_sum fun b _ => hent b
        _ ≤ 4 * P_max ^ 2 * (M1 * C_pre * T.t * T.t ^ Freedman.aStarPar) * C_row :=
            mul_le_mul_of_nonneg_left (her.2.2.1 a) (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (mul_nonneg (mul_nonneg (mul_nonneg hM1 hC_pos.le) ht_pos.le) (Real.rpow_nonneg ht_pos.le _)))
        _ ≤ 4 * P_max ^ 2 * (M1 * C_pre * 1 * T.t ^ Freedman.aStarPar) * C_row :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht1 (mul_nonneg hM1 hC_pos.le)) (Real.rpow_nonneg ht_pos.le _)) (mul_nonneg (by norm_num) (sq_nonneg _))) hCrow_pos.le
        _ = _ := by ring
    exact (graphLaplacian_quadForm_le_of_rowSum T w_miss hmsym
      (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) hM1) hC_pos.le) hCrow_pos.le) (Real.rpow_nonneg ht_pos.le _))
      hrow f).trans_eq (by ring)
  -- Part 3: Quadratic idealized form via `(f a - f b)^2 ≤ 2 (f a - f p)^2 + 2 (f b - f p)^2`
  have h3_bd : |(1 / 2 : ℝ) * ∑ a, ∑ b, w_q a b * (f a - f b) ^ 2| ≤
      (4 * P_max ^ 2 * M2 * C_row * C_pre / P_min ^ 2 * T.t ^ Freedman.aStarPar) * Ef := by
    have hent : ∀ a b, |w_q a b| ≤ (P_max ^ 2 * M2 * T.t ^ Freedman.aStarPar) * ∑ p, F0 a p * F0 p b := fun a b => by
      dsimp only [w_q]; rw [Finset.mul_sum]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p _ => ?_)
      split_ifs
      · rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_nonneg (tilePrestate_portP_bounds hpre a).2.2.1,
          abs_of_nonneg (tilePrestate_portP_bounds hpre b).2.2.1,
          abs_of_nonneg (show 0 ≤ F0 a p from sq_nonneg _), abs_of_nonneg (show 0 ≤ F0 p b from sq_nonneg _)]
        have hPP : P0 a * P0 b ≤ P_max ^ 2 := by
          have h := mul_le_mul (tilePrestate_portP_bounds hpre a).2.2.2.1 (tilePrestate_portP_bounds hpre b).2.2.2.1
            (tilePrestate_portP_bounds hpre b).2.2.1 hPmax_pos.le
          rwa [← sq] at h
        calc P0 a * P0 b * (|m2 p| * F0 a p * F0 p b)
            = (P0 a * P0 b * |m2 p|) * (F0 a p * F0 p b) := by ring
          _ ≤ (P_max ^ 2 * (M2 * T.t ^ Freedman.aStarPar)) * (F0 a p * F0 p b) :=
              mul_le_mul_of_nonneg_right (mul_le_mul hPP (hm2 p) (abs_nonneg _) (sq_nonneg _)) (mul_nonneg (sq_nonneg _) (sq_nonneg _))
          _ = P_max ^ 2 * M2 * T.t ^ Freedman.aStarPar * (F0 a p * F0 p b) := by ring
      · rw [abs_zero]; exact mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) hM2) (Real.rpow_nonneg ht_pos.le _)) (mul_nonneg (sq_nonneg _) (sq_nonneg _))
    have htri : |(1 / 2 : ℝ) * ∑ a, ∑ b, w_q a b * (f a - f b) ^ 2| ≤
        (1 / 2 : ℝ) * (P_max ^ 2 * M2 * T.t ^ Freedman.aStarPar) * ∑ p, ∑ a, ∑ b, F0 a p * F0 p b * (2 * (f a - f p) ^ 2 + 2 * (f b - f p) ^ 2) := by
      rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
      have h1 : |∑ a, ∑ b, w_q a b * (f a - f b) ^ 2| ≤
          (P_max ^ 2 * M2 * T.t ^ Freedman.aStarPar) * ∑ a, ∑ b, ∑ p, F0 a p * F0 p b * (2 * (f a - f p) ^ 2 + 2 * (f b - f p) ^ 2) := by
        rw [Finset.mul_sum]; refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => ?_)
        rw [Finset.mul_sum]; refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b _ => ?_)
        rw [abs_mul, abs_of_nonneg (sq_nonneg (f a - f b))]
        refine (mul_le_mul_of_nonneg_right (hent a b) (sq_nonneg _)).trans ?_
        rw [mul_assoc]; refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (mul_nonneg (sq_nonneg _) hM2) (Real.rpow_nonneg ht_pos.le _))
        rw [Finset.sum_mul]; refine Finset.sum_le_sum fun p _ => mul_le_mul_of_nonneg_left
          (by nlinarith [sq_nonneg ((f a - f p) + (f b - f p))]) (mul_nonneg (sq_nonneg _) (sq_nonneg _))
      refine h1.trans_eq ?_; congr 1
      calc ∑ a, ∑ b, ∑ p, F0 a p * F0 p b * (2 * (f a - f p) ^ 2 + 2 * (f b - f p) ^ 2)
          = ∑ a, ∑ p, ∑ b, F0 a p * F0 p b * (2 * (f a - f p) ^ 2 + 2 * (f b - f p) ^ 2) := Finset.sum_congr rfl fun a _ => Finset.sum_comm
        _ = ∑ p, ∑ a, ∑ b, F0 a p * F0 p b * (2 * (f a - f p) ^ 2 + 2 * (f b - f p) ^ 2) := Finset.sum_comm
    have hsum_bd : ∑ p, ∑ a, ∑ b, F0 a p * F0 p b * (2 * (f a - f p) ^ 2 + 2 * (f b - f p) ^ 2) ≤
        4 * C_row * ∑ a, ∑ p, F0 a p * ‖(f a : ℂ) - (f p : ℂ)‖ ^ 2 := by
      have h1 : ∑ p, ∑ a, ∑ b, F0 a p * F0 p b * (2 * (f a - f p) ^ 2 + 2 * (f b - f p) ^ 2) =
          2 * ∑ p, (∑ b, F0 p b) * (∑ a, F0 a p * (f a - f p) ^ 2) +
          2 * ∑ p, (∑ a, F0 a p) * (∑ b, F0 p b * (f b - f p) ^ 2) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun p _ => ?_
        have ha : ∑ a, ∑ b, F0 a p * F0 p b * (2 * (f a - f p) ^ 2) = 2 * (∑ b, F0 p b) * ∑ a, F0 a p * (f a - f p) ^ 2 := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => ?_
          rw [mul_assoc, Finset.sum_mul, Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ => by ring
        have hb : ∑ a, ∑ b, F0 a p * F0 p b * (2 * (f b - f p) ^ 2) = 2 * (∑ a, F0 a p) * ∑ b, F0 p b * (f b - f p) ^ 2 := by
          rw [Finset.sum_comm, Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => ?_
          rw [mul_assoc, Finset.sum_mul, Finset.mul_sum]; exact Finset.sum_congr rfl fun a _ => by ring
        simp_rw [mul_add, Finset.sum_add_distrib]; rw [ha, hb]; ring
      have hcol : ∀ p, ∑ a, F0 a p ≤ C_row := fun p =>
        (Finset.sum_congr rfl fun a _ => hFsym p a).trans_le (her.2.2.1 p)
      have hnorm : ∀ a p, (f a - f p) ^ 2 = ‖(f a : ℂ) - (f p : ℂ)‖ ^ 2 := fun a p => by
        rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      rw [h1]
      have hl : ∑ p, (∑ b, F0 p b) * (∑ a, F0 a p * (f a - f p) ^ 2) ≤ C_row * ∑ a, ∑ p, F0 a p * ‖(f a : ℂ) - (f p : ℂ)‖ ^ 2 := by
        calc _ ≤ ∑ p, C_row * ∑ a, F0 a p * (f a - f p) ^ 2 :=
              Finset.sum_le_sum fun p _ => mul_le_mul_of_nonneg_right (her.2.2.1 p) (Finset.sum_nonneg fun _ _ => mul_nonneg (sq_nonneg _) (sq_nonneg _))
          _ = C_row * ∑ a, ∑ p, F0 a p * ‖(f a : ℂ) - (f p : ℂ)‖ ^ 2 := by
              rw [← Finset.mul_sum, Finset.sum_comm]; congr 1; exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun p _ => by rw [hnorm]
      have hr : ∑ p, (∑ a, F0 a p) * (∑ b, F0 p b * (f b - f p) ^ 2) ≤ C_row * ∑ a, ∑ p, F0 a p * ‖(f a : ℂ) - (f p : ℂ)‖ ^ 2 := by
        have hsym_p : ∀ p, ∑ b, F0 p b * (f b - f p) ^ 2 = ∑ b, F0 b p * (f b - f p) ^ 2 := fun p =>
          Finset.sum_congr rfl fun b _ => by rw [hFsym b p]
        calc _ ≤ ∑ p, C_row * ∑ b, F0 b p * (f b - f p) ^ 2 :=
              Finset.sum_le_sum fun p _ => mul_le_mul (hcol p) (le_of_eq (hsym_p p))
                (Finset.sum_nonneg fun _ _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)) hCrow_pos.le
          _ = C_row * ∑ a, ∑ p, F0 a p * ‖(f a : ℂ) - (f p : ℂ)‖ ^ 2 := by
              rw [← Finset.mul_sum, Finset.sum_comm]; congr 1; exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun p _ => by rw [hnorm]
      linarith
    have hfin := hsum_bd.trans (mul_le_mul_of_nonneg_left (hbroad (fun i => (f i : ℂ))) (mul_nonneg (by norm_num) hCrow_pos.le))
    exact (htri.trans (mul_le_mul_of_nonneg_left hfin (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (sq_nonneg _) hM2) (Real.rpow_nonneg ht_pos.le _))))).trans_eq (by ring)
  rw [hform_split]
  exact ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)).trans (by linarith)

/-- Core quadratic-form bound for `w_M a b = P0 a * P0 b * (star(T0 a b) * (T0 * M * T0) a b).re` (`Mᵀ = M`):
uses diagonal + cross Cauchy–Schwarz with NO commutator! -/
private lemma rieszLMat_TMT_form_le {C_pre A_pass B_M : ℝ}
    (hC_pre : 1 ≤ C_pre) (hBM : 0 ≤ B_M)
    {T : TileConfig P H s l} {st : TileExecState P H T}
    (hpre : TilePrestateCond P H T A_pass C_pre st) (ht1 : T.t ≤ 1)
    (M : Matrix (PortIdx T) (PortIdx T) ℂ) (hMT : Mᵀ = M) (hM_op : Traces.OpNormLe M B_M) :
    let T0 := tilePortT T st; let P0 := tilePortP T st
    let P_max := P.C_r / P.c_A
    let C_row : ℝ := 4 * (2 * P.C_A ^ 2 * (C_pre + P.C_r) / (P.q * P.c_r * P.c_A) + 2 * P.C_r ^ 2)
    let C_T : ℝ := 2 * (P.C_A / (P.q * P.c_r) + P.C_r)
    ‖rieszLMat T (fun a b => P0 a * P0 b * (star (T0 a b) * (T0 * M * T0) a b).re)‖ ≤
      8 * P_max ^ 2 * C_row * (C_T / Real.sqrt T.t) * B_M := by
  intro T0 P0 P_max C_row C_T
  have ht_pos := T.t_pos; have hsqt := Real.sqrt_pos.mpr ht_pos
  have hCA := lt_of_lt_of_le P.hcA_pos P.hcA_le; have hCr := lt_of_lt_of_le P.hcr_pos P.hcr_le
  have hPmax_pos : 0 < P_max := div_pos hCr P.hcA_pos
  have hCrow_pos : 0 < C_row := by have := P.hq0; have := P.hcr_pos; have := P.hcA_pos; positivity
  have hCT_pos : 0 < C_T := by have := P.hq0; have := P.hcr_pos; positivity
  have hTsym : ∀ a b, T0 b a = T0 a b := fun a b => by
    simpa [Matrix.transpose_apply] using congrFun (congrFun (tilePortT_transpose hpre.hGsym) a) b
  have her := tilePrestate_portT_entry_row_fourth hpre ht1
  have hT_op := (tilePrestate_portT_opNormLe hpre ht1).2
  have hMT_op : Traces.OpNormLe (M * T0) (B_M * (C_T / Real.sqrt T.t)) := Traces.opNormLe_mul hM_op hT_op
  have hTMT_sym : ∀ a b, (T0 * M * T0) b a = (T0 * M * T0) a b := fun a b => by
    have htr : (T0 * M * T0)ᵀ = T0 * M * T0 := by
      rw [Matrix.transpose_mul, Matrix.transpose_mul, tilePortT_transpose hpre.hGsym, hMT, Matrix.mul_assoc]
    simpa [Matrix.transpose_apply] using congrFun (congrFun htr a) b
  let wM : PortIdx T → PortIdx T → ℝ := fun a b => P0 a * P0 b * (star (T0 a b) * (T0 * M * T0) a b).re
  have hwM_sym : ∀ a b, wM b a = wM a b := fun a b => by dsimp only [wM]; rw [hTsym a b, hTMT_sym a b]; ring
  have hrow_n : ∀ a, Traces.vecNorm (fun p => T0 a p) ≤ Real.sqrt C_row := fun a =>
    Real.sqrt_le_sqrt (her.2.2.1 a)
  have hdot_le : ∀ (a : PortIdx T) (y : PortIdx T → ℂ),
      ‖∑ b, (T0 * M * T0) a b * y b‖ ≤ Real.sqrt C_row * (B_M * (C_T / Real.sqrt T.t)) * Traces.vecNorm y := fun a y => by
    have heq : ∑ b, (T0 * M * T0) a b * y b = ∑ p, T0 a p * ((M * T0) *ᵥ y) p := by
      calc ∑ b, (T0 * M * T0) a b * y b
          = ∑ b, (∑ p, T0 a p * (M * T0) p b) * y b := Finset.sum_congr rfl fun b _ => by rw [Matrix.mul_assoc, Matrix.mul_apply]
        _ = ∑ b, ∑ p, T0 a p * ((M * T0) p b * y b) := Finset.sum_congr rfl fun b _ => by rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun p _ => by ring
        _ = ∑ p, ∑ b, T0 a p * ((M * T0) p b * y b) := Finset.sum_comm
        _ = ∑ p, T0 a p * ((M * T0) *ᵥ y) p := Finset.sum_congr rfl fun p _ => by rw [← Finset.mul_sum]; rfl
    rw [heq]
    have hcs : ‖∑ p, T0 a p * ((M * T0) *ᵥ y) p‖ ≤ Traces.vecNorm (fun p => T0 a p) * Traces.vecNorm ((M * T0) *ᵥ y) := by
      unfold Traces.vecNorm Traces.vecNormSq
      rw [← Real.sqrt_mul (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
      refine Real.le_sqrt_of_sq_le ?_
      have htri := pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le Finset.univ (fun p => T0 a p * ((M * T0) *ᵥ y) p)) 2
      have hl : ∑ p, ‖T0 a p * ((M * T0) *ᵥ y) p‖ = ∑ p, ‖T0 a p‖ * ‖((M * T0) *ᵥ y) p‖ := Finset.sum_congr rfl fun _ _ => norm_mul _ _
      rw [hl] at htri; exact htri.trans (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _)
    exact hcs.trans ((mul_le_mul (hrow_n a) (hMT_op.2 y) (Traces.vecNorm_nonneg _) (Real.sqrt_nonneg _)).trans_eq (by ring))
  refine riesz_opNormLe_of_real_graphLaplacian_quadForm T wM (fun a b => (hwM_sym a b).symm)
    (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) hCrow_pos.le) (div_nonneg hCT_pos.le hsqt.le)) hBM) fun f => ?_
  rw [graphLaplacian_quadForm_split wM hwM_sym f]
  have hfn : ∑ a : PortIdx T, f a ^ 2 = Traces.vecNormSq (fun i => (f i : ℂ)) := by
    unfold Traces.vecNormSq; exact Finset.sum_congr rfl fun i _ => by rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hdiag : |∑ a, f a ^ 2 * ∑ b, wM a b| ≤
      P_max ^ 2 * C_row * (C_T / Real.sqrt T.t) * B_M * Traces.vecNormSq (fun i => (f i : ℂ)) := by
    have hrow : ∀ a, |∑ b, wM a b| ≤ P_max ^ 2 * C_row * (C_T / Real.sqrt T.t) * B_M := fun a => by
      have heq : ∑ b, wM a b = P0 a * (∑ b, (T0 * M * T0) a b * ((P0 b : ℂ) * star (T0 a b))).re := by
        rw [Complex.re_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => ?_
        dsimp only [wM]
        rw [show (T0 * M * T0) a b * ((P0 b : ℂ) * star (T0 a b)) = (P0 b : ℂ) * (star (T0 a b) * (T0 * M * T0) a b) by ring,
          Complex.re_ofReal_mul]; ring
      rw [heq, abs_mul, abs_of_nonneg (tilePrestate_portP_bounds hpre a).2.2.1]
      have hy : Traces.vecNorm (fun b => (P0 b : ℂ) * star (T0 a b)) ≤ P_max * Real.sqrt C_row := by
        unfold Traces.vecNorm; rw [← Real.sqrt_sq hPmax_pos.le, ← Real.sqrt_mul (sq_nonneg _)]
        refine Real.sqrt_le_sqrt ?_; unfold Traces.vecNormSq
        calc ∑ b, ‖(P0 b : ℂ) * star (T0 a b)‖ ^ 2 ≤ ∑ b, P_max ^ 2 * TrialUpdates.entryF T0 a b := Finset.sum_le_sum fun b _ => by
              rw [norm_mul, norm_star, Complex.norm_of_nonneg (tilePrestate_portP_bounds hpre b).2.2.1, mul_pow]
              exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (tilePrestate_portP_bounds hpre b).2.2.1 (tilePrestate_portP_bounds hpre b).2.2.2.1 2) (sq_nonneg _)
          _ ≤ P_max ^ 2 * C_row := by rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left (her.2.2.1 a) (sq_nonneg _)
      have h1 := (Complex.abs_re_le_norm _).trans ((hdot_le a _).trans (mul_le_mul_of_nonneg_left hy
        (mul_nonneg (Real.sqrt_nonneg _) (mul_nonneg hBM (div_nonneg hCT_pos.le hsqt.le)))))
      have h2 := mul_le_mul (tilePrestate_portP_bounds hpre a).2.2.2.1 h1 (abs_nonneg _) hPmax_pos.le
      refine h2.trans_eq ?_
      linear_combination P_max ^ 2 * B_M * (C_T / Real.sqrt T.t) * Real.mul_self_sqrt hCrow_pos.le
    calc |∑ a, f a ^ 2 * ∑ b, wM a b|
        ≤ ∑ a, f a ^ 2 * |∑ b, wM a b| := (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => by rw [abs_mul, abs_of_nonneg (sq_nonneg _)])
      _ ≤ ∑ a, f a ^ 2 * (P_max ^ 2 * C_row * (C_T / Real.sqrt T.t) * B_M) := Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (hrow a) (sq_nonneg _)
      _ = _ := by rw [← Finset.sum_mul, hfn]; ring
  have hcross : |∑ a, ∑ b, wM a b * f a * f b| ≤
      P_max ^ 2 * C_row * (C_T / Real.sqrt T.t) * B_M * Traces.vecNormSq (fun i => (f i : ℂ)) := by
    have heq : ∑ a, ∑ b, wM a b * f a * f b =
        ∑ a, P0 a * f a * (∑ b, (T0 * M * T0) a b * (star (T0 a b) * ((P0 b * f b : ℝ) : ℂ))).re := by
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Complex.re_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => ?_
      dsimp only [wM]
      rw [show (T0 * M * T0) a b * (star (T0 a b) * ((P0 b * f b : ℝ) : ℂ)) =
        ((P0 b * f b : ℝ) : ℂ) * (star (T0 a b) * (T0 * M * T0) a b) by ring, Complex.re_ofReal_mul]; ring
    rw [heq]
    have htri : |∑ a, P0 a * f a * (∑ b, (T0 * M * T0) a b * (star (T0 a b) * ((P0 b * f b : ℝ) : ℂ))).re| ≤
        (Real.sqrt C_row * (B_M * (C_T / Real.sqrt T.t))) * ∑ a, (P_max * |f a|) * Traces.vecNorm (fun b => star (T0 a b) * ((P0 b * f b : ℝ) : ℂ)) := by
      rw [Finset.mul_sum]; refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => ?_)
      rw [abs_mul, abs_mul, abs_of_nonneg (tilePrestate_portP_bounds hpre a).2.2.1]
      have h1 := (Complex.abs_re_le_norm _).trans (hdot_le a (fun b => star (T0 a b) * ((P0 b * f b : ℝ) : ℂ)))
      have h2 := mul_le_mul (mul_le_mul_of_nonneg_right (tilePrestate_portP_bounds hpre a).2.2.2.1 (abs_nonneg (f a))) h1 (abs_nonneg _) (mul_nonneg hPmax_pos.le (abs_nonneg (f a)))
      exact h2.trans_eq (by ring)
    have hcs_a : ∑ a, (P_max * |f a|) * Traces.vecNorm (fun b => star (T0 a b) * ((P0 b * f b : ℝ) : ℂ)) ≤
        P_max ^ 2 * Real.sqrt C_row * Traces.vecNormSq (fun i => (f i : ℂ)) := by
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun a => P_max * |f a|) (fun a => Traces.vecNorm (fun b => star (T0 a b) * ((P0 b * f b : ℝ) : ℂ)))
      have hL : ∑ a, (P_max * |f a|) ^ 2 = P_max ^ 2 * Traces.vecNormSq (fun i => (f i : ℂ)) := by
        rw [← hfn, Finset.mul_sum]; exact Finset.sum_congr rfl fun a _ => by rw [mul_pow, sq_abs]
      have hR : ∑ a, Traces.vecNorm (fun b => star (T0 a b) * ((P0 b * f b : ℝ) : ℂ)) ^ 2 ≤ P_max ^ 2 * C_row * Traces.vecNormSq (fun i => (f i : ℂ)) := by
        have hsq_eq : ∑ a, Traces.vecNorm (fun b => star (T0 a b) * ((P0 b * f b : ℝ) : ℂ)) ^ 2 =
            ∑ b, (∑ a, TrialUpdates.entryF T0 b a) * (P0 b * f b) ^ 2 := by
          simp_rw [Traces.vecNorm_sq]; unfold Traces.vecNormSq; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun b _ => ?_; rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [norm_mul, norm_star, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
          unfold TrialUpdates.entryF; rw [hTsym b a]
        rw [hsq_eq, ← hfn, Finset.mul_sum]; refine Finset.sum_le_sum fun b _ => ?_
        have hP2 : (P0 b * f b) ^ 2 ≤ P_max ^ 2 * f b ^ 2 := by
          rw [mul_pow]; exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (tilePrestate_portP_bounds hpre b).2.2.1 (tilePrestate_portP_bounds hpre b).2.2.2.1 2) (sq_nonneg _)
        exact (mul_le_mul (her.2.2.1 b) hP2 (sq_nonneg _) hCrow_pos.le).trans_eq (by ring)
      have h1 : (∑ a, P_max * |f a| * Traces.vecNorm (fun b => star (T0 a b) * ((P0 b * f b : ℝ) : ℂ))) ^ 2 ≤
          (P_max ^ 2 * Traces.vecNormSq (fun i => (f i : ℂ))) * (P_max ^ 2 * C_row * Traces.vecNormSq (fun i => (f i : ℂ))) :=
        hcs.trans (by rw [hL]; exact mul_le_mul_of_nonneg_left hR (mul_nonneg (sq_nonneg _) (Traces.vecNormSq_nonneg _)))
      have h2 : (P_max ^ 2 * Traces.vecNormSq (fun i => (f i : ℂ))) * (P_max ^ 2 * C_row * Traces.vecNormSq (fun i => (f i : ℂ))) =
          (P_max ^ 2 * Real.sqrt C_row * Traces.vecNormSq (fun i => (f i : ℂ))) ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt hCrow_pos.le]; ring
      exact le_of_sq_le_sq (h1.trans_eq h2) (mul_nonneg (mul_nonneg (sq_nonneg _) (Real.sqrt_nonneg _)) (Traces.vecNormSq_nonneg _))
    refine (htri.trans (mul_le_mul_of_nonneg_left hcs_a (mul_nonneg (Real.sqrt_nonneg _) (mul_nonneg hBM (div_nonneg hCT_pos.le hsqt.le))))).trans_eq ?_
    linear_combination P_max ^ 2 * B_M * (C_T / Real.sqrt T.t) * Traces.vecNormSq (fun i => (f i : ℂ)) * Real.mul_self_sqrt hCrow_pos.le
  have hcoerc := (tile_local_energy_coercive T).1 (fun i => (f i : ℂ))
  have hm := mul_le_mul_of_nonneg_left hcoerc (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (sq_nonneg P_max)) hCrow_pos.le) (div_nonneg hCT_pos.le hsqt.le)) hBM)
  exact (abs_sub _ _).trans (by linarith)

/-- Late-cascade linear error `M_casc` bound for Channel `L`. -/
private lemma step_L_drift_casc_lin_le {B_cap : ℕ} {C_pre A_pass C_B C_casc C_cmax : ℝ}
    (hC_pre : 1 ≤ C_pre) (hCB : 1 ≤ C_B) (hCc : 0 < C_casc) (hCm : 0 < C_cmax)
    {T : TileConfig P H s l} (st0 : GlobalStageState H.L) (initSign : Torus3D H.L → Bool)
    (k : ℕ) (hk : k < T.numSlots) (ω : TileOmega P H T)
    (hnotstop : (runTilePrefix T st0 initSign A_pass k ω).stopped = false)
    (hpre : TilePrestateCond P H T A_pass C_pre (runTilePrefix T st0 initSign A_pass k ω))
    (hB_le : T.B_cap ≤ B_cap) (hCB_ge : (4 * (B_cap : ℝ) + 5) ^ 3 ≤ C_B)
    (ht1 : T.t ≤ 1) (hlate : T.isLate = true) (hs1 : 1 ≤ s) (ξ : Bool)
    (M_slot : Fin (T.numSlots - k) →
      ((c : {c // c ∈ stepRestCoords T st0 initSign A_pass k hk ω}) → TileVal H.L T.numSlots T.U_phys (H.m - s) c.1) →
      Matrix (PortIdx T) (PortIdx T) ℂ)
    (hM_sym : ∀ idx u, (M_slot idx u)ᵀ = M_slot idx u)
    (hM_supp : ∀ (idx : Fin (T.numSlots - k)) u p q, M_slot idx u p q ≠ 0 →
      let st := runTilePrefix T st0 initSign A_pass k ω
      let hrem : idx.val < st.remSlots.length := by rw [(runTilePrefix_remSlots_invariants T st0 initSign A_pass k ω).1 hnotstop hk.le]; exact idx.isLt
      let x := st.remSlots[idx.val]'hrem
      (st.curSt.site x).kind = .coupled ∧ omegaNextFlip T (stepOverride T st0 initSign A_pass k hk ω idx ξ u) x = true ∧
      ResetGeom.torusLinfDist H.L x (portSite T p) ≤ (T.B_cap + 1) * T.R0 ∧
      ResetGeom.torusLinfDist H.L x (portSite T q) ≤ (T.B_cap + 1) * T.R0)
    (hM_rc : ∀ (idx : Fin (T.numSlots - k)) u,
      let st := runTilePrefix T st0 initSign A_pass k ω
      let hrem : idx.val < st.remSlots.length := by rw [(runTilePrefix_remSlots_invariants T st0 initSign A_pass k ω).1 hnotstop hk.le]; exact idx.isLt
      let x := st.remSlots[idx.val]'hrem
      let ω' := stepOverride T st0 initSign A_pass k hk ω idx ξ u
      let isE2 := omegaNextFlip T ω' x = true ∧ (omegaFinalSign T st.savedSign ω' x = st.savedSign x ∨
        ∃ z ∈ st.curSt.activeSet, z ≠ x ∧ ResetGeom.torusLinfDist H.L x z ≤ (T.B_cap + 1) * T.R0 ∧
          omegaFinalSign T st.savedSign ω' z ≠ st.savedSign z)
      (¬ isE2 → TrialUpdates.RowSumLe (M_slot idx u) (4 * C_casc * C_B * T.t ^ (-3 * Freedman.uPar))) ∧
      TrialUpdates.RowSumLe (M_slot idx u) (2 * (C_casc + C_cmax) * C_B * T.t ^ (-3 * Freedman.uPar) * (H.lam / Real.sqrt T.t))) :
    let st := runTilePrefix T st0 initSign A_pass k ω
    let T0 := tilePortT T st; let P0 := tilePortP T st
    let Srest := stepRestCoords T st0 initSign A_pass k hk ω
    let P_max := P.C_r / P.c_A
    let C_row : ℝ := 4 * (2 * P.C_A ^ 2 * (C_pre + P.C_r) / (P.q * P.c_r * P.c_A) + 2 * P.C_r ^ 2)
    let C_T : ℝ := 2 * (P.C_A / (P.q * P.c_r) + P.C_r)
    let M_casc : Matrix (PortIdx T) (PortIdx T) ℂ :=
      ∑ idx : Fin (T.numSlots - k), ∑ u : (c : {c // c ∈ Srest}) → TileVal H.L T.numSlots T.U_phys (H.m - s) c.1,
        (∏ c, (tileP T).margin c.1 (u c)) • M_slot idx u
    ‖rieszLMat T (fun a b => P0 a * P0 b * (star (T0 a b) * (T0 * M_casc * T0) a b).re)‖ ≤
      8 * P_max ^ 2 * C_row * C_T * (8 * C_casc * C_B ^ 2 + 16 * (C_casc + C_cmax) * C_B ^ 3) * T.t ^ Freedman.aStarPar := by
  intro st T0 P0 Srest P_max C_row C_T M_casc
  classical
  have ht_pos := T.t_pos; have hsqt := Real.sqrt_pos.mpr ht_pos
  have hCA := lt_of_lt_of_le P.hcA_pos P.hcA_le; have hCr := lt_of_lt_of_le P.hcr_pos P.hcr_le
  have hPmax_pos : 0 < P_max := div_pos hCr P.hcA_pos
  have hCrow_pos : 0 < C_row := by have := P.hq0; have := P.hcr_pos; have := P.hcA_pos; positivity
  have hCT_pos : 0 < C_T := by have := P.hq0; have := P.hcr_pos; positivity
  have hlen := (runTilePrefix_remSlots_invariants T st0 initSign A_pass k ω).1 hnotstop hk.le
  have hnd := (runTilePrefix_remSlots_invariants T st0 initSign A_pass k ω).2
  have hlt_lam : T.t ^ Freedman.aPar < H.lam := of_decide_eq_true hlate
  have hlam_pos : 0 < H.lam := lt_trans (Real.rpow_pos_of_pos ht_pos _) hlt_lam
  have ht_lam := tile_isLate_t_div_lamSq hlate
  have hge1_u : (1 : ℝ) ≤ T.t ^ (-3 * Freedman.uPar) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos ht_pos ht1 (by unfold Freedman.uPar; norm_num)
  have hball_plus1 : ((2 * ((T.B_cap + 1) * T.R0) + 1) ^ 3 : ℝ) + 1 ≤ 2 * C_B * T.t ^ (-3 * Freedman.uPar) := by
    have hge1 : (1 : ℝ) ≤ T.t ^ (-Freedman.uPar) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos ht_pos ht1 (by unfold Freedman.uPar; norm_num)
    have hR0 : (T.R0 : ℝ) ≤ 2 * T.t ^ (-Freedman.uPar) := by have := Nat.ceil_lt_add_one (Real.rpow_nonneg ht_pos.le (-Freedman.uPar)); unfold TileConfig.R0; linarith
    have hB_r : (T.B_cap : ℝ) ≤ (B_cap : ℝ) := by exact_mod_cast hB_le
    have hlin : (2 * ((T.B_cap + 1) * T.R0) + 1 : ℝ) ≤ (4 * (B_cap : ℝ) + 5) * T.t ^ (-Freedman.uPar) := by nlinarith
    have hcb : (2 * ((T.B_cap + 1) * T.R0) + 1 : ℝ) ^ 3 ≤ C_B * T.t ^ (-3 * Freedman.uPar) := by
      calc _ ≤ ((4 * (B_cap : ℝ) + 5) * T.t ^ (-Freedman.uPar)) ^ 3 := pow_le_pow_left₀ (by positivity) hlin 3
        _ = (4 * (B_cap : ℝ) + 5) ^ 3 * T.t ^ (-3 * Freedman.uPar) := by
            rw [mul_pow, ← Real.rpow_natCast (T.t ^ _) 3, ← Real.rpow_mul ht_pos.le]; congr 2; push_cast; ring
        _ ≤ C_B * T.t ^ (-3 * Freedman.uPar) := mul_le_mul_of_nonneg_right hCB_ge (Real.rpow_nonneg ht_pos.le _)
    nlinarith
  have hhit_le : ∀ z : Torus3D H.L, ((Finset.univ.filter fun idx : Fin (T.numSlots - k) =>
      ResetGeom.torusLinfDist H.L (st.remSlots[idx.val]'(by rw [hlen]; exact idx.isLt)) z ≤ (T.B_cap + 1) * T.R0).card : ℝ) ≤
      C_B * T.t ^ (-3 * Freedman.uPar) := fun z =>
    (tile_cascade_ball_hit_count hnd hlen hB_le ht1 z).trans (mul_le_mul_of_nonneg_right hCB_ge (Real.rpow_nonneg ht_pos.le _))
  have hM_sym_all : M_cascᵀ = M_casc := by
    dsimp only [M_casc]; rw [Matrix.transpose_sum]; refine Finset.sum_congr rfl fun idx _ => ?_
    rw [Matrix.transpose_sum]; refine Finset.sum_congr rfl fun u _ => ?_
    rw [Matrix.transpose_smul, hM_sym idx u]
  have hslot_bd : ∀ (idx : Fin (T.numSlots - k)) (p : PortIdx T),
      ∑ u : (c : {c // c ∈ Srest}) → TileVal H.L T.numSlots T.U_phys (H.m - s) c.1,
        (∏ c, (tileP T).margin c.1 (u c)) * ∑ q, ‖M_slot idx u p q‖ ≤
        (8 * C_casc * C_B + 16 * (C_casc + C_cmax) * C_B ^ 2) * T.t ^ (1 - 2 * Freedman.aPar - 6 * Freedman.uPar) := fun idx p => by
    set x := st.remSlots[idx.val]'(by rw [hlen]; exact idx.isLt)
    by_cases hkc : (st.curSt.site x).kind = .coupled
    · have hx_rem : x ∈ st.remSlots := List.getElem_mem (by rw [hlen]; exact idx.isLt)
      have hx_act : x ∈ st.curSt.activeSet := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hkc]; decide⟩
      have hpr := (rest_prob_phys0_and_late_E2 T st0 initSign A_pass k hk ω hnotstop idx ξ hx_rem hx_act).2 hlate hs1
      have hE1 := rest_prob_E1_eq T st0 initSign A_pass k hk ω hnotstop idx ξ hx_rem hx_act
      let isE2 := fun u => omegaNextFlip T (stepOverride T st0 initSign A_pass k hk ω idx ξ u) x = true ∧
        (omegaFinalSign T st.savedSign (stepOverride T st0 initSign A_pass k hk ω idx ξ u) x = st.savedSign x ∨
          ∃ z ∈ st.curSt.activeSet, z ≠ x ∧ ResetGeom.torusLinfDist H.L x z ≤ (T.B_cap + 1) * T.R0 ∧
            omegaFinalSign T st.savedSign (stepOverride T st0 initSign A_pass k hk ω idx ξ u) z ≠ st.savedSign z)
      have hpt : ∀ u, (∏ c, (tileP T).margin c.1 (u c)) * ∑ q, ‖M_slot idx u p q‖ ≤
          (if omegaNextFlip T (stepOverride T st0 initSign A_pass k hk ω idx ξ u) x = true then ∏ c, (tileP T).margin c.1 (u c) else 0) *
            (4 * C_casc * C_B * T.t ^ (-3 * Freedman.uPar)) +
          (if isE2 u then ∏ c, (tileP T).margin c.1 (u c) else 0) *
            (2 * (C_casc + C_cmax) * C_B * T.t ^ (-3 * Freedman.uPar) * (H.lam / Real.sqrt T.t)) := fun u => by
        have hw_nn : 0 ≤ ∏ c, (tileP T).margin c.1 (u c) := Finset.prod_nonneg fun _ _ => (tileP T).margin_nonneg _ _
        by_cases hnf : omegaNextFlip T (stepOverride T st0 initSign A_pass k hk ω idx ξ u) x = true
        · by_cases he2 : isE2 u
          · rw [ite_eq_left hnf, ite_eq_left he2]
            have hnn : 0 ≤ (∏ c, (tileP T).margin c.1 (u c)) * (4 * C_casc * C_B * T.t ^ (-3 * Freedman.uPar)) :=
              mul_nonneg hw_nn (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hCc.le) (by linarith)) (Real.rpow_nonneg ht_pos.le _))
            linarith [mul_le_mul_of_nonneg_left ((hM_rc idx u).2 p) hw_nn]
          · rw [ite_eq_left hnf, ite_eq_right he2, zero_mul, add_zero]
            exact mul_le_mul_of_nonneg_left ((hM_rc idx u).1 he2 p) hw_nn
        · have h0 : ∑ q, ‖M_slot idx u p q‖ = 0 := Finset.sum_eq_zero fun q _ => by
            by_contra hne; exact hnf (hM_supp idx u p q (norm_ne_zero_iff.mp hne)).2.1
          rw [h0, mul_zero]; exact add_nonneg
            (mul_nonneg (by rw [ite_eq_right hnf]) (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hCc.le) (by linarith)) (Real.rpow_nonneg ht_pos.le _)))
            (mul_nonneg (by split_ifs <;> first | exact hw_nn | exact le_rfl) (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (by linarith)) (Real.rpow_nonneg ht_pos.le _)) (div_nonneg hlam_pos.le hsqt.le)))
      have h1 : Replay.flipProb P.q s * (4 * C_casc * C_B * T.t ^ (-3 * Freedman.uPar)) ≤
          8 * C_casc * C_B * T.t ^ (1 - 2 * Freedman.aPar - 6 * Freedman.uPar) := by
        have hp1 : Replay.flipProb P.q s ≤ 2 * T.t ^ (1 - 2 * Freedman.aPar) :=
          hpr.1.trans (by linarith [mul_le_mul_of_nonneg_left ht_lam.2 (by norm_num : (0 : ℝ) ≤ 2), show 2 * T.t / H.lam ^ 2 = 2 * (T.t / H.lam ^ 2) by ring])
        have he : T.t ^ (1 - 2 * Freedman.aPar) * T.t ^ (-3 * Freedman.uPar) ≤ T.t ^ (1 - 2 * Freedman.aPar - 6 * Freedman.uPar) := by
          rw [← Real.rpow_add ht_pos]; exact Real.rpow_le_rpow_of_exponent_ge ht_pos ht1 (by unfold Freedman.uPar; linarith)
        calc _ ≤ (2 * T.t ^ (1 - 2 * Freedman.aPar)) * (4 * C_casc * C_B * T.t ^ (-3 * Freedman.uPar)) :=
              mul_le_mul_of_nonneg_right hp1 (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hCc.le) (by linarith)) (Real.rpow_nonneg ht_pos.le _))
          _ = 8 * C_casc * C_B * (T.t ^ (1 - 2 * Freedman.aPar) * T.t ^ (-3 * Freedman.uPar)) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left he (mul_nonneg (mul_nonneg (by norm_num) hCc.le) (by linarith))
      have h2 : (∑ u, if isE2 u then ∏ c, (tileP T).margin c.1 (u c) else 0) *
          (2 * (C_casc + C_cmax) * C_B * T.t ^ (-3 * Freedman.uPar) * (H.lam / Real.sqrt T.t)) ≤
          16 * (C_casc + C_cmax) * C_B ^ 2 * T.t ^ (1 - 2 * Freedman.aPar - 6 * Freedman.uPar) := by
        have hp2 : (∑ u, if isE2 u then ∏ c, (tileP T).margin c.1 (u c) else 0) ≤ 8 * C_B * T.t ^ (-3 * Freedman.uPar) * (T.t / H.lam ^ 2) ^ 2 := by
          have h1 := hpr.2.1
          have h2 : (4 * ((((2 * ((T.B_cap + 1) * T.R0) + 1) ^ 3 : ℕ) : ℝ) + 1)) * (T.t / H.lam ^ 2) ^ 2 ≤
              8 * C_B * T.t ^ (-3 * Freedman.uPar) * (T.t / H.lam ^ 2) ^ 2 := by
            have hc : ((((2 * ((T.B_cap + 1) * T.R0) + 1) ^ 3 : ℕ) : ℝ) + 1) = ((2 * ((T.B_cap + 1) * T.R0) + 1 : ℝ) ^ 3 + 1) := by push_cast; ring
            rw [hc]; linarith [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hball_plus1 (by norm_num : (0 : ℝ) ≤ 4)) (sq_nonneg (T.t / H.lam ^ 2))]
          exact h1.trans h2
        have htl : (T.t / H.lam ^ 2) ^ 2 * (H.lam / Real.sqrt T.t) ≤ T.t ^ (1 - 2 * Freedman.aPar) := by
          have heq : (T.t / H.lam ^ 2) ^ 2 * (H.lam / Real.sqrt T.t) = (T.t / H.lam ^ 2) * (Real.sqrt T.t / H.lam) := by
            have hsq := Real.mul_self_sqrt ht_pos.le; field_simp [hlam_pos.ne', hsqt.ne']; linarith
          rw [heq]
          have hsq1 : Real.sqrt T.t / H.lam ≤ 1 := (div_le_one hlam_pos).mpr <| by
            rw [Real.sqrt_eq_rpow]
            exact (Real.rpow_le_rpow_of_exponent_ge ht_pos ht1 (by unfold Freedman.aPar; norm_num)).trans hlt_lam.le
          exact (mul_le_of_le_one_right (div_nonneg ht_pos.le (sq_nonneg _)) hsq1).trans ht_lam.2
        have hmu : T.t ^ (-3 * Freedman.uPar) * T.t ^ (-3 * Freedman.uPar) * T.t ^ (1 - 2 * Freedman.aPar) = T.t ^ (1 - 2 * Freedman.aPar - 6 * Freedman.uPar) := by
          rw [← Real.rpow_add ht_pos, ← Real.rpow_add ht_pos]; congr 1; ring
        calc _ ≤ (8 * C_B * T.t ^ (-3 * Freedman.uPar) * (T.t / H.lam ^ 2) ^ 2) * (2 * (C_casc + C_cmax) * C_B * T.t ^ (-3 * Freedman.uPar) * (H.lam / Real.sqrt T.t)) :=
              mul_le_mul_of_nonneg_right hp2 (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (by linarith)) (Real.rpow_nonneg ht_pos.le _)) (div_nonneg hlam_pos.le hsqt.le))
          _ = 16 * (C_casc + C_cmax) * C_B ^ 2 * (T.t ^ (-3 * Freedman.uPar) * T.t ^ (-3 * Freedman.uPar)) * ((T.t / H.lam ^ 2) ^ 2 * (H.lam / Real.sqrt T.t)) := by ring
          _ ≤ 16 * (C_casc + C_cmax) * C_B ^ 2 * (T.t ^ (-3 * Freedman.uPar) * T.t ^ (-3 * Freedman.uPar)) * T.t ^ (1 - 2 * Freedman.aPar) :=
              mul_le_mul_of_nonneg_left htl (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (sq_nonneg _)) (mul_nonneg (Real.rpow_nonneg ht_pos.le _) (Real.rpow_nonneg ht_pos.le _)))
          _ = _ := by rw [mul_assoc, hmu]
      calc _ ≤ (∑ u, if omegaNextFlip T (stepOverride T st0 initSign A_pass k hk ω idx ξ u) x = true then ∏ c, (tileP T).margin c.1 (u c) else 0) * (4 * C_casc * C_B * T.t ^ (-3 * Freedman.uPar)) +
            (∑ u, if isE2 u then ∏ c, (tileP T).margin c.1 (u c) else 0) * (2 * (C_casc + C_cmax) * C_B * T.t ^ (-3 * Freedman.uPar) * (H.lam / Real.sqrt T.t)) := by
            rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]; exact Finset.sum_le_sum fun u _ => hpt u
        _ ≤ _ := by rw [hE1]; linarith
    · have h0 : ∀ u, ∑ q, ‖M_slot idx u p q‖ = 0 := fun u => Finset.sum_eq_zero fun q _ => by
        by_contra hne; exact hkc (hM_supp idx u p q (norm_ne_zero_iff.mp hne)).1
      simp only [h0, mul_zero, Finset.sum_const_zero]
      exact mul_nonneg (add_nonneg (mul_nonneg (mul_nonneg (by norm_num) hCc.le) (by linarith))
        (mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (sq_nonneg _))) (Real.rpow_nonneg ht_pos.le _)
  set B_rc : ℝ := (8 * C_casc * C_B ^ 2 + 16 * (C_casc + C_cmax) * C_B ^ 3) * T.t ^ (1 - 2 * Freedman.aPar - 9 * Freedman.uPar)
  have hBrc_nn : 0 ≤ B_rc := mul_nonneg (add_nonneg (mul_nonneg (mul_nonneg (by norm_num) hCc.le) (sq_nonneg _))
    (mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (pow_nonneg (by linarith) 3))) (Real.rpow_nonneg ht_pos.le _)
  have hRow : TrialUpdates.RowSumLe M_casc B_rc := fun p => by
    let S_p := Finset.univ.filter fun idx : Fin (T.numSlots - k) =>
      ResetGeom.torusLinfDist H.L (st.remSlots[idx.val]'(by rw [hlen]; exact idx.isLt)) (portSite T p) ≤ (T.B_cap + 1) * T.R0
    have htri : ∑ q, ‖M_casc p q‖ ≤ ∑ idx ∈ S_p, ∑ u, (∏ c, (tileP T).margin c.1 (u c)) * ∑ q, ‖M_slot idx u p q‖ := by
      calc ∑ q, ‖M_casc p q‖
          ≤ ∑ q, ∑ idx, ∑ u, (∏ c, (tileP T).margin c.1 (u c)) * ‖M_slot idx u p q‖ := Finset.sum_le_sum fun q _ => by
            dsimp only [M_casc]; simp only [Matrix.sum_apply, Matrix.smul_apply]
            exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun idx _ => (norm_sum_le _ _).trans (Finset.sum_le_sum fun u _ => by
              rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Finset.prod_nonneg fun _ _ => (tileP T).margin_nonneg _ _)]))
        _ = ∑ idx, ∑ u, (∏ c, (tileP T).margin c.1 (u c)) * ∑ q, ‖M_slot idx u p q‖ := by
            rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun idx _ => ?_; rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun u _ => (Finset.mul_sum _ _ _).symm
        _ = ∑ idx ∈ S_p, ∑ u, (∏ c, (tileP T).margin c.1 (u c)) * ∑ q, ‖M_slot idx u p q‖ := by
            symm; refine Finset.sum_subset (Finset.subset_univ _) fun idx _ hnot => Finset.sum_eq_zero fun u _ => ?_
            have h0 : ∑ q, ‖M_slot idx u p q‖ = 0 := Finset.sum_eq_zero fun q _ => by
              by_contra hne; exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hM_supp idx u p q (norm_ne_zero_iff.mp hne)).2.2.1⟩)
            rw [h0, mul_zero]
    have hmul_u : T.t ^ (-3 * Freedman.uPar) * T.t ^ (1 - 2 * Freedman.aPar - 6 * Freedman.uPar) = T.t ^ (1 - 2 * Freedman.aPar - 9 * Freedman.uPar) := by
      rw [← Real.rpow_add ht_pos]; congr 1; ring
    calc ∑ q, ‖M_casc p q‖
        ≤ (S_p.card : ℝ) * ((8 * C_casc * C_B + 16 * (C_casc + C_cmax) * C_B ^ 2) * T.t ^ (1 - 2 * Freedman.aPar - 6 * Freedman.uPar)) :=
          htri.trans ((Finset.sum_le_sum fun idx _ => hslot_bd idx p).trans_eq (by simp [nsmul_eq_mul]))
      _ ≤ (C_B * T.t ^ (-3 * Freedman.uPar)) * ((8 * C_casc * C_B + 16 * (C_casc + C_cmax) * C_B ^ 2) * T.t ^ (1 - 2 * Freedman.aPar - 6 * Freedman.uPar)) :=
          mul_le_mul_of_nonneg_right (hhit_le (portSite T p)) (mul_nonneg (add_nonneg (mul_nonneg (mul_nonneg (by norm_num) hCc.le) (by linarith))
            (mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (sq_nonneg _))) (Real.rpow_nonneg ht_pos.le _))
      _ = B_rc := by dsimp only [B_rc]; rw [← hmul_u]; ring
  have hCol : TrialUpdates.ColSumLe M_casc B_rc := fun q => by
    have heq : ∑ p, ‖M_casc p q‖ = ∑ p, ‖M_casc q p‖ := Finset.sum_congr rfl fun p _ => by
      have : M_casc p q = M_casc q p := by simpa [Matrix.transpose_apply] using congrFun (congrFun hM_sym_all q) p
      rw [this]
    rw [heq]; exact hRow q
  have hM_op : Traces.OpNormLe M_casc B_rc := by
    simpa [Real.sqrt_mul_self hBrc_nn] using TrialUpdates.schur_test_opNormLe M_casc hBrc_nn hBrc_nn hRow hCol
  have hres := rieszLMat_TMT_form_le hC_pre hBrc_nn hpre ht1 M_casc hM_sym_all hM_op
  have hdiv : T.t ^ (1 - 2 * Freedman.aPar - 9 * Freedman.uPar) / Real.sqrt T.t ≤ T.t ^ Freedman.aStarPar := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_sub ht_pos]
    exact Real.rpow_le_rpow_of_exponent_ge ht_pos ht1 (by unfold Freedman.aPar Freedman.uPar Freedman.aStarPar Freedman.sPar; norm_num)
  refine hres.trans ?_
  have hrw : 8 * P_max ^ 2 * C_row * (C_T / Real.sqrt T.t) * B_rc =
      8 * P_max ^ 2 * C_row * C_T * (8 * C_casc * C_B ^ 2 + 16 * (C_casc + C_cmax) * C_B ^ 3) * (T.t ^ (1 - 2 * Freedman.aPar - 9 * Freedman.uPar) / Real.sqrt T.t) := by
    dsimp only [B_rc]; ring
  rw [hrw]
  exact mul_le_mul_of_nonneg_left hdiv (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) hCrow_pos.le) hCT_pos.le)
    (add_nonneg (mul_nonneg (mul_nonneg (by norm_num) hCc.le) (sq_nonneg _)) (mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (pow_nonneg (by linarith) 3))))

/-- Pure scalar algebra helper for `step_L_drift_casc_rem_le`. -/
private lemma step_L_drift_casc_rem_alg {P_max P_min C_pre C_B C_casc C_cmax C_row t lam pE1 pE2 : ℝ}
    (hC_pre : 1 ≤ C_pre) (hCB : 1 ≤ C_B) (hCc : 1 ≤ C_casc) (hCm : 1 ≤ C_cmax)
    (hCrow_pos : 0 < C_row) (ht_pos : 0 < t) (ht1 : t ≤ 1)
    (hlt_lam : t ^ Freedman.aPar < lam) (ht_lam : t / lam ^ 2 ≤ t ^ (1 - 2 * Freedman.aPar))
    (hpE1_nn : 0 ≤ pE1) (hpE1 : pE1 ≤ 2 * t / lam ^ 2)
    (hpE2 : pE2 ≤ 8 * C_B * t ^ (-3 * Freedman.uPar) * (t / lam ^ 2) ^ 2) :
    let K_base := (P_max ^ 2 + P_max ^ 4 / P_min ^ 2) * (C_casc + C_cmax) ^ 2 * C_pre ^ 2 * C_B ^ 4 * (C_row + 1)
    let A_hit := P_max ^ 2 * (4 * (C_casc + C_cmax) * C_pre * C_B ^ 2 * t ^ (-6 * Freedman.uPar) * C_row +
      (C_cmax ^ 2 + 2) * (lam ^ 2 / t) * C_pre ^ 2 * t * C_row)
    let B_e1 := P_max ^ 2 * (4 * (C_casc + C_cmax) * C_pre * C_B ^ 2 * t ^ (-6 * Freedman.uPar) +
      (C_cmax ^ 2 + 2) * (lam ^ 2 / t) * (2 * C_B * C_pre ^ 2 * t ^ (1 - 3 * Freedman.uPar)) +
      4 * (C_casc + C_cmax) ^ 2 * C_B ^ 3 * t ^ (-9 * Freedman.uPar) * (lam / Real.sqrt t) * C_row) +
      (2 * P_max ^ 2 + 8 * P_max ^ 4 / P_min ^ 2) * C_B * t ^ (-3 * Freedman.uPar) * C_row
    let B_e2 := P_max ^ 2 * (4 * (C_casc + C_cmax) ^ 2 * C_B ^ 3 * t ^ (-9 * Freedman.uPar) * (lam ^ 2 / t) * C_row)
    pE1 * A_hit ≤ 12 * K_base * t ^ (Freedman.aStarPar + 3 * Freedman.uPar) ∧
    pE1 * B_e1 + pE2 * B_e2 ≤ 68 * K_base * t ^ (Freedman.aStarPar + 3 * Freedman.uPar) := by
  intro K_base A_hit B_e1 B_e2
  have hsqt : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht_pos
  have hlam_pos : 0 < lam := lt_trans (Real.rpow_pos_of_pos ht_pos _) hlt_lam
  have hC_pos : 0 < C_pre := by linarith
  have hCB_pos : 0 < C_B := by linarith
  have hCc_pos : 0 < C_casc := by linarith
  have hCm_pos : 0 < C_cmax := by linarith
  have hK_nn : 0 ≤ P_max ^ 2 + P_max ^ 4 / P_min ^ 2 := by positivity
  have hK_ge1 : P_max ^ 2 ≤ P_max ^ 2 + P_max ^ 4 / P_min ^ 2 := le_add_of_nonneg_right (by positivity)
  have hM_ge : C_casc + C_cmax ≤ (C_casc + C_cmax) ^ 2 := by rw [sq]; exact le_mul_of_one_le_left (by linarith) (by linarith)
  have hC_ge : C_pre ≤ C_pre ^ 2 := by rw [sq]; exact le_mul_of_one_le_left hC_pos.le hC_pre
  have hCm2 : C_cmax ^ 2 + 2 ≤ 2 * (C_casc + C_cmax) ^ 2 := by
    have h1 : C_cmax ^ 2 ≤ (C_casc + C_cmax) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
    have h2 : (2 : ℝ) ≤ (C_casc + C_cmax) ^ 2 := by nlinarith only [hCc, hCm]
    linarith
  have hB14 : C_B ≤ C_B ^ 4 := (pow_one C_B).symm.trans_le (pow_le_pow_right₀ hCB (by norm_num : 1 ≤ 4))
  have hB24 : C_B ^ 2 ≤ C_B ^ 4 := pow_le_pow_right₀ hCB (by norm_num : 2 ≤ 4)
  have hB34 : C_B ^ 3 ≤ C_B ^ 4 := pow_le_pow_right₀ hCB (by norm_num : 3 ≤ 4)
  have hKb_nn : 0 ≤ K_base := by positivity
  have hBe2_nn : 0 ≤ B_e2 := by positivity
  have hpow_le : ∀ e : ℝ, Freedman.aStarPar + 3 * Freedman.uPar ≤ e → t ^ e ≤ t ^ (Freedman.aStarPar + 3 * Freedman.uPar) := fun e he =>
    Real.rpow_le_rpow_of_exponent_ge ht_pos ht1 he
  have hcanc : pE1 * (lam ^ 2 / t) ≤ 2 := by
    calc _ ≤ (2 * t / lam ^ 2) * (lam ^ 2 / t) := mul_le_mul_of_nonneg_right hpE1 (by positivity)
      _ = 2 := by field_simp [ht_pos.ne', hlam_pos.ne']
  have ht1a : (2 * t / lam ^ 2) * t ^ (-6 * Freedman.uPar) ≤ 2 * t ^ (Freedman.aStarPar + 3 * Freedman.uPar) := by
    have h1a : 2 * t / lam ^ 2 ≤ 2 * t ^ (1 - 2 * Freedman.aPar) := by linarith [mul_le_mul_of_nonneg_left ht_lam (by norm_num : (0 : ℝ) ≤ 2), show 2 * t / lam ^ 2 = 2 * (t / lam ^ 2) by ring]
    have h1b := mul_le_mul_of_nonneg_right h1a (Real.rpow_nonneg ht_pos.le (-6 * Freedman.uPar))
    rw [mul_assoc, ← Real.rpow_add ht_pos] at h1b
    exact h1b.trans (mul_le_mul_of_nonneg_left (hpow_le _ (by unfold Freedman.aPar Freedman.uPar Freedman.aStarPar Freedman.sPar; norm_num)) (by norm_num))
  constructor
  · have h1 : pE1 * (4 * (C_casc + C_cmax) * C_pre * C_B ^ 2 * t ^ (-6 * Freedman.uPar) * C_row) ≤
        8 * (C_casc + C_cmax) ^ 2 * C_pre ^ 2 * C_B ^ 4 * (C_row + 1) * t ^ (Freedman.aStarPar + 3 * Freedman.uPar) := by
      have hcoef : (C_casc + C_cmax) * C_pre * C_B ^ 2 * C_row ≤ (C_casc + C_cmax) ^ 2 * C_pre ^ 2 * C_B ^ 4 * (C_row + 1) := by gcongr; linarith
      calc pE1 * (4 * (C_casc + C_cmax) * C_pre * C_B ^ 2 * t ^ (-6 * Freedman.uPar) * C_row)
          ≤ (2 * t / lam ^ 2) * (4 * (C_casc + C_cmax) * C_pre * C_B ^ 2 * t ^ (-6 * Freedman.uPar) * C_row) := mul_le_mul_of_nonneg_right hpE1 (by positivity)
        _ = 4 * ((C_casc + C_cmax) * C_pre * C_B ^ 2 * C_row * ((2 * t / lam ^ 2) * t ^ (-6 * Freedman.uPar))) := by ring
        _ ≤ 4 * (((C_casc + C_cmax) ^ 2 * C_pre ^ 2 * C_B ^ 4 * (C_row + 1)) * (2 * t ^ (Freedman.aStarPar + 3 * Freedman.uPar))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul hcoef ht1a (by positivity) (by positivity)) (by norm_num)
        _ = _ := by ring
    have h2 : pE1 * ((C_cmax ^ 2 + 2) * (lam ^ 2 / t) * C_pre ^ 2 * t * C_row) ≤
        4 * (C_casc + C_cmax) ^ 2 * C_pre ^ 2 * C_B ^ 4 * (C_row + 1) * t ^ (Freedman.aStarPar + 3 * Freedman.uPar) := by
      have ht_le : t ≤ t ^ (Freedman.aStarPar + 3 * Freedman.uPar) := by
        conv_lhs => rw [← Real.rpow_one t]
        exact hpow_le 1 (by unfold Freedman.uPar Freedman.aStarPar Freedman.sPar; norm_num)
      have hB4_ge1 : (1 : ℝ) ≤ C_B ^ 4 := one_le_pow₀ hCB
      have hcoef : (C_cmax ^ 2 + 2) * C_pre ^ 2 * C_row ≤ 2 * (C_casc + C_cmax) ^ 2 * C_pre ^ 2 * C_B ^ 4 * (C_row + 1) := by
        have h1a : (C_cmax ^ 2 + 2) * C_pre ^ 2 * C_row ≤ (2 * (C_casc + C_cmax) ^ 2) * C_pre ^ 2 * (C_row + 1) := by gcongr; linarith
        have h1b := mul_le_mul_of_nonneg_left hB4_ge1 (by positivity : 0 ≤ 2 * (C_casc + C_cmax) ^ 2 * C_pre ^ 2 * (C_row + 1))
        linarith
      calc pE1 * ((C_cmax ^ 2 + 2) * (lam ^ 2 / t) * C_pre ^ 2 * t * C_row)
          = (pE1 * (lam ^ 2 / t)) * ((C_cmax ^ 2 + 2) * C_pre ^ 2 * C_row) * t := by ring
        _ ≤ (2 * (2 * (C_casc + C_cmax) ^ 2 * C_pre ^ 2 * C_B ^ 4 * (C_row + 1))) * t ^ (Freedman.aStarPar + 3 * Freedman.uPar) :=
            mul_le_mul (mul_le_mul hcanc hcoef (by positivity) (by norm_num)) ht_le ht_pos.le (by positivity)
        _ = _ := by ring
    calc pE1 * A_hit
        = P_max ^ 2 * (pE1 * (4 * (C_casc + C_cmax) * C_pre * C_B ^ 2 * t ^ (-6 * Freedman.uPar) * C_row) +
            pE1 * ((C_cmax ^ 2 + 2) * (lam ^ 2 / t) * C_pre ^ 2 * t * C_row)) := by dsimp only [A_hit]; ring
      _ ≤ (P_max ^ 2 + P_max ^ 4 / P_min ^ 2) * (12 * (C_casc + C_cmax) ^ 2 * C_pre ^ 2 * C_B ^ 4 * (C_row + 1) * t ^ (Freedman.aStarPar + 3 * Freedman.uPar)) :=
          mul_le_mul hK_ge1 (by linarith) (by positivity) hK_nn
      _ = _ := by dsimp only [K_base]; ring
  · have ht1b : t ^ (1 - 3 * Freedman.uPar) ≤ t ^ (Freedman.aStarPar + 3 * Freedman.uPar) :=
      hpow_le _ (by unfold Freedman.uPar Freedman.aStarPar Freedman.sPar; norm_num)
    have ht1c : (2 * t / lam ^ 2) * (t ^ (-9 * Freedman.uPar) * (lam / Real.sqrt t)) ≤ 2 * t ^ (Freedman.aStarPar + 3 * Freedman.uPar) := by
      have heq : (2 * t / lam ^ 2) * (t ^ (-9 * Freedman.uPar) * (lam / Real.sqrt t)) =
          2 * (Real.sqrt t / lam) * t ^ (-9 * Freedman.uPar) := by
        have hsq := Real.mul_self_sqrt ht_pos.le; field_simp [hlam_pos.ne', hsqt.ne']; linarith
      rw [heq]
      have hrl : Real.sqrt t / lam ≤ t ^ ((1 / 2 : ℝ) - Freedman.aPar) := by
        rw [Real.sqrt_eq_rpow]
        calc t ^ (1 / 2 : ℝ) / lam ≤ t ^ (1 / 2 : ℝ) / t ^ Freedman.aPar :=
              div_le_div_of_nonneg_left (Real.rpow_nonneg ht_pos.le _) (Real.rpow_pos_of_pos ht_pos _) hlt_lam.le
          _ = _ := (Real.rpow_sub ht_pos _ _).symm
      calc 2 * (Real.sqrt t / lam) * t ^ (-9 * Freedman.uPar)
          ≤ 2 * t ^ ((1 / 2 : ℝ) - Freedman.aPar) * t ^ (-9 * Freedman.uPar) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrl (by norm_num : (0 : ℝ) ≤ 2)) (Real.rpow_nonneg ht_pos.le (-9 * Freedman.uPar))
        _ = 2 * t ^ (((1 / 2 : ℝ) - Freedman.aPar) + (-9 * Freedman.uPar)) := by rw [mul_assoc, ← Real.rpow_add ht_pos]
        _ ≤ 2 * t ^ (Freedman.aStarPar + 3 * Freedman.uPar) :=
            mul_le_mul_of_nonneg_left (hpow_le _ (by unfold Freedman.aPar Freedman.uPar Freedman.aStarPar Freedman.sPar; norm_num)) (by norm_num)
    have ht1d : (2 * t / lam ^ 2) * t ^ (-3 * Freedman.uPar) ≤ 2 * t ^ (Freedman.aStarPar + 3 * Freedman.uPar) := by
      have h1a : 2 * t / lam ^ 2 ≤ 2 * t ^ (1 - 2 * Freedman.aPar) := by linarith [mul_le_mul_of_nonneg_left ht_lam (by norm_num : (0 : ℝ) ≤ 2), show 2 * t / lam ^ 2 = 2 * (t / lam ^ 2) by ring]
      have h1b := mul_le_mul_of_nonneg_right h1a (Real.rpow_nonneg ht_pos.le (-3 * Freedman.uPar))
      rw [mul_assoc, ← Real.rpow_add ht_pos] at h1b
      exact h1b.trans (mul_le_mul_of_nonneg_left (hpow_le _ (by unfold Freedman.aPar Freedman.uPar Freedman.aStarPar Freedman.sPar; norm_num)) (by norm_num))
    have hP28 : 2 * P_max ^ 2 + 8 * P_max ^ 4 / P_min ^ 2 ≤ 8 * (P_max ^ 2 + P_max ^ 4 / P_min ^ 2) := by
      linarith [sq_nonneg P_max, show 8 * (P_max ^ 2 + P_max ^ 4 / P_min ^ 2) = 8 * P_max ^ 2 + 8 * P_max ^ 4 / P_min ^ 2 by ring]
    have hCC4 : (4 : ℝ) ≤ (C_casc + C_cmax) ^ 2 := by nlinarith only [hCc, hCm]
    have hC1 : (1 : ℝ) ≤ C_pre ^ 2 := one_le_pow₀ hC_pre
    have hB1 : pE1 * B_e1 ≤ 36 * K_base * t ^ (Freedman.aStarPar + 3 * Freedman.uPar) := by
      have h1 : pE1 * (P_max ^ 2 * (4 * (C_casc + C_cmax) * C_pre * C_B ^ 2 * t ^ (-6 * Freedman.uPar))) ≤
          8 * K_base * t ^ (Freedman.aStarPar + 3 * Freedman.uPar) := by
        have hcoef : P_max ^ 2 * ((C_casc + C_cmax) * C_pre * C_B ^ 2) ≤ K_base := by
          dsimp only [K_base]; have hcr1 : (1 : ℝ) ≤ C_row + 1 := by linarith
          calc P_max ^ 2 * ((C_casc + C_cmax) * C_pre * C_B ^ 2)
              = P_max ^ 2 * (C_casc + C_cmax) * C_pre * C_B ^ 2 * 1 := by ring
            _ ≤ (P_max ^ 2 + P_max ^ 4 / P_min ^ 2) * (C_casc + C_cmax) ^ 2 * C_pre ^ 2 * C_B ^ 4 * (C_row + 1) := by gcongr
        calc pE1 * (P_max ^ 2 * (4 * (C_casc + C_cmax) * C_pre * C_B ^ 2 * t ^ (-6 * Freedman.uPar)))
            ≤ (2 * t / lam ^ 2) * (P_max ^ 2 * (4 * (C_casc + C_cmax) * C_pre * C_B ^ 2 * t ^ (-6 * Freedman.uPar))) := mul_le_mul_of_nonneg_right hpE1 (by positivity)
          _ = 4 * (P_max ^ 2 * ((C_casc + C_cmax) * C_pre * C_B ^ 2) * ((2 * t / lam ^ 2) * t ^ (-6 * Freedman.uPar))) := by ring
          _ ≤ 4 * (K_base * (2 * t ^ (Freedman.aStarPar + 3 * Freedman.uPar))) :=
              mul_le_mul_of_nonneg_left (mul_le_mul hcoef ht1a (by positivity) hKb_nn) (by norm_num)
          _ = _ := by ring
      have h2 : pE1 * (P_max ^ 2 * ((C_cmax ^ 2 + 2) * (lam ^ 2 / t) * (2 * C_B * C_pre ^ 2 * t ^ (1 - 3 * Freedman.uPar)))) ≤
          8 * K_base * t ^ (Freedman.aStarPar + 3 * Freedman.uPar) := by
        have hcoef : P_max ^ 2 * ((C_cmax ^ 2 + 2) * C_B * C_pre ^ 2) ≤ 2 * K_base := by
          dsimp only [K_base]; have hcr1 : (1 : ℝ) ≤ C_row + 1 := by linarith
          calc P_max ^ 2 * ((C_cmax ^ 2 + 2) * C_B * C_pre ^ 2)
              = P_max ^ 2 * (C_cmax ^ 2 + 2) * C_pre ^ 2 * C_B * 1 := by ring
            _ ≤ (P_max ^ 2 + P_max ^ 4 / P_min ^ 2) * (2 * (C_casc + C_cmax) ^ 2) * C_pre ^ 2 * C_B ^ 4 * (C_row + 1) := by gcongr
            _ = _ := by ring
        calc pE1 * (P_max ^ 2 * ((C_cmax ^ 2 + 2) * (lam ^ 2 / t) * (2 * C_B * C_pre ^ 2 * t ^ (1 - 3 * Freedman.uPar))))
            = 2 * ((pE1 * (lam ^ 2 / t)) * (P_max ^ 2 * ((C_cmax ^ 2 + 2) * C_B * C_pre ^ 2)) * t ^ (1 - 3 * Freedman.uPar)) := by ring
          _ ≤ 2 * ((2 * (2 * K_base)) * t ^ (Freedman.aStarPar + 3 * Freedman.uPar)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul (mul_le_mul hcanc hcoef (by positivity) (by norm_num)) ht1b (by positivity) (by positivity)) (by norm_num)
          _ = _ := by ring
      have h3 : pE1 * (P_max ^ 2 * (4 * (C_casc + C_cmax) ^ 2 * C_B ^ 3 * t ^ (-9 * Freedman.uPar) * (lam / Real.sqrt t) * C_row)) ≤
          8 * K_base * t ^ (Freedman.aStarPar + 3 * Freedman.uPar) := by
        have hcoef : P_max ^ 2 * ((C_casc + C_cmax) ^ 2 * C_B ^ 3 * C_row) ≤ K_base := by
          dsimp only [K_base]
          calc P_max ^ 2 * ((C_casc + C_cmax) ^ 2 * C_B ^ 3 * C_row)
              = P_max ^ 2 * (C_casc + C_cmax) ^ 2 * 1 * C_B ^ 3 * C_row := by ring
            _ ≤ (P_max ^ 2 + P_max ^ 4 / P_min ^ 2) * (C_casc + C_cmax) ^ 2 * C_pre ^ 2 * C_B ^ 4 * (C_row + 1) := by gcongr; linarith
        calc pE1 * (P_max ^ 2 * (4 * (C_casc + C_cmax) ^ 2 * C_B ^ 3 * t ^ (-9 * Freedman.uPar) * (lam / Real.sqrt t) * C_row))
            ≤ (2 * t / lam ^ 2) * (P_max ^ 2 * (4 * (C_casc + C_cmax) ^ 2 * C_B ^ 3 * t ^ (-9 * Freedman.uPar) * (lam / Real.sqrt t) * C_row)) := mul_le_mul_of_nonneg_right hpE1 (by positivity)
          _ = 4 * (P_max ^ 2 * ((C_casc + C_cmax) ^ 2 * C_B ^ 3 * C_row) * ((2 * t / lam ^ 2) * (t ^ (-9 * Freedman.uPar) * (lam / Real.sqrt t)))) := by ring
          _ ≤ 4 * (K_base * (2 * t ^ (Freedman.aStarPar + 3 * Freedman.uPar))) :=
              mul_le_mul_of_nonneg_left (mul_le_mul hcoef ht1c (by positivity) hKb_nn) (by norm_num)
          _ = _ := by ring
      have h4 : pE1 * ((2 * P_max ^ 2 + 8 * P_max ^ 4 / P_min ^ 2) * C_B * t ^ (-3 * Freedman.uPar) * C_row) ≤
          4 * K_base * t ^ (Freedman.aStarPar + 3 * Freedman.uPar) := by
        have hcoef : (2 * P_max ^ 2 + 8 * P_max ^ 4 / P_min ^ 2) * C_B * C_row ≤ 2 * K_base := by
          dsimp only [K_base]
          calc (2 * P_max ^ 2 + 8 * P_max ^ 4 / P_min ^ 2) * C_B * C_row
              ≤ (8 * (P_max ^ 2 + P_max ^ 4 / P_min ^ 2)) * C_B * C_row := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hP28 (by linarith)) hCrow_pos.le
            _ = 2 * ((P_max ^ 2 + P_max ^ 4 / P_min ^ 2) * 4 * 1 * C_B * C_row) := by ring
            _ ≤ 2 * ((P_max ^ 2 + P_max ^ 4 / P_min ^ 2) * (C_casc + C_cmax) ^ 2 * C_pre ^ 2 * C_B ^ 4 * (C_row + 1)) := by gcongr; linarith
        calc pE1 * ((2 * P_max ^ 2 + 8 * P_max ^ 4 / P_min ^ 2) * C_B * t ^ (-3 * Freedman.uPar) * C_row)
            ≤ (2 * t / lam ^ 2) * ((2 * P_max ^ 2 + 8 * P_max ^ 4 / P_min ^ 2) * C_B * t ^ (-3 * Freedman.uPar) * C_row) := mul_le_mul_of_nonneg_right hpE1 (by positivity)
          _ = (2 * P_max ^ 2 + 8 * P_max ^ 4 / P_min ^ 2) * C_B * C_row * ((2 * t / lam ^ 2) * t ^ (-3 * Freedman.uPar)) := by ring
          _ ≤ (2 * K_base) * (2 * t ^ (Freedman.aStarPar + 3 * Freedman.uPar)) := mul_le_mul hcoef ht1d (by positivity) (by positivity)
          _ = _ := by ring
      have hnn_k : 0 ≤ 8 * K_base * t ^ (Freedman.aStarPar + 3 * Freedman.uPar) := by positivity
      dsimp only [B_e1]; linarith [show pE1 * (P_max ^ 2 * (4 * (C_casc + C_cmax) * C_pre * C_B ^ 2 * t ^ (-6 * Freedman.uPar) +
        (C_cmax ^ 2 + 2) * (lam ^ 2 / t) * (2 * C_B * C_pre ^ 2 * t ^ (1 - 3 * Freedman.uPar)) +
        4 * (C_casc + C_cmax) ^ 2 * C_B ^ 3 * t ^ (-9 * Freedman.uPar) * (lam / Real.sqrt t) * C_row) +
        (2 * P_max ^ 2 + 8 * P_max ^ 4 / P_min ^ 2) * C_B * t ^ (-3 * Freedman.uPar) * C_row) =
        pE1 * (P_max ^ 2 * (4 * (C_casc + C_cmax) * C_pre * C_B ^ 2 * t ^ (-6 * Freedman.uPar))) +
        pE1 * (P_max ^ 2 * ((C_cmax ^ 2 + 2) * (lam ^ 2 / t) * (2 * C_B * C_pre ^ 2 * t ^ (1 - 3 * Freedman.uPar)))) +
        pE1 * (P_max ^ 2 * (4 * (C_casc + C_cmax) ^ 2 * C_B ^ 3 * t ^ (-9 * Freedman.uPar) * (lam / Real.sqrt t) * C_row)) +
        pE1 * ((2 * P_max ^ 2 + 8 * P_max ^ 4 / P_min ^ 2) * C_B * t ^ (-3 * Freedman.uPar) * C_row) by ring]
    have hB2 : pE2 * B_e2 ≤ 32 * K_base * t ^ (Freedman.aStarPar + 3 * Freedman.uPar) := by
      have htl2 : (t / lam ^ 2) ^ 2 * (lam ^ 2 / t) * (t ^ (-3 * Freedman.uPar) * t ^ (-9 * Freedman.uPar)) ≤ t ^ (Freedman.aStarPar + 3 * Freedman.uPar) := by
        have hc1 : (t / lam ^ 2) ^ 2 * (lam ^ 2 / t) = t / lam ^ 2 := by field_simp [ht_pos.ne', hlam_pos.ne']
        rw [hc1, ← Real.rpow_add ht_pos]
        exact (mul_le_mul_of_nonneg_right ht_lam (Real.rpow_nonneg ht_pos.le _)).trans (by rw [← Real.rpow_add ht_pos]; exact hpow_le _ (by unfold Freedman.aPar Freedman.uPar Freedman.aStarPar Freedman.sPar; norm_num))
      have hcoef : P_max ^ 2 * ((C_casc + C_cmax) ^ 2 * C_B ^ 4 * C_row) ≤ K_base := by
        dsimp only [K_base]
        calc P_max ^ 2 * ((C_casc + C_cmax) ^ 2 * C_B ^ 4 * C_row)
            = P_max ^ 2 * (C_casc + C_cmax) ^ 2 * 1 * C_B ^ 4 * C_row := by ring
          _ ≤ (P_max ^ 2 + P_max ^ 4 / P_min ^ 2) * (C_casc + C_cmax) ^ 2 * C_pre ^ 2 * C_B ^ 4 * (C_row + 1) := by gcongr; linarith
      calc pE2 * B_e2
          ≤ (8 * C_B * t ^ (-3 * Freedman.uPar) * (t / lam ^ 2) ^ 2) * B_e2 := mul_le_mul_of_nonneg_right hpE2 hBe2_nn
        _ = 32 * (P_max ^ 2 * ((C_casc + C_cmax) ^ 2 * C_B ^ 4 * C_row) * ((t / lam ^ 2) ^ 2 * (lam ^ 2 / t) * (t ^ (-3 * Freedman.uPar) * t ^ (-9 * Freedman.uPar)))) := by
            dsimp only [B_e2]; ring
        _ ≤ 32 * (K_base * t ^ (Freedman.aStarPar + 3 * Freedman.uPar)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul hcoef htl2 (by positivity) hKb_nn) (by norm_num)
        _ = _ := by ring
    linarith

/-- Late-cascade remainder edge-weight average operator norm bound for Channel `L`. -/
private lemma step_L_drift_casc_rem_le {B_cap : ℕ} {C_pre A_pass C_B C_casc C_cmax : ℝ}
    (hC_pre : 1 ≤ C_pre) (hCB : 1 ≤ C_B) (hCc : 1 ≤ C_casc) (hCm : 1 ≤ C_cmax)
    {T : TileConfig P H s l} (st0 : GlobalStageState H.L) (initSign : Torus3D H.L → Bool)
    (k : ℕ) (hk : k < T.numSlots) (ω : TileOmega P H T)
    (hnotstop : (runTilePrefix T st0 initSign A_pass k ω).stopped = false)
    (hpre : TilePrestateCond P H T A_pass C_pre (runTilePrefix T st0 initSign A_pass k ω))
    (hB_le : T.B_cap ≤ B_cap) (hCB_ge : (4 * (B_cap : ℝ) + 5) ^ 3 ≤ C_B)
    (ht1 : T.t ≤ 1) (_hlam1 : H.lam ≤ 1) (hlate : T.isLate = true) (hs1 : 1 ≤ s) (ξ : Bool)
    (wR : Fin (T.numSlots - k) →
      ((c : {c // c ∈ stepRestCoords T st0 initSign A_pass k hk ω}) → TileVal H.L T.numSlots T.U_phys (H.m - s) c.1) →
      PortIdx T → PortIdx T → ℝ)
    (hwR_sym : ∀ idx u a b, wR idx u b a = wR idx u a b)
    (hwR_supp : ∀ (idx : Fin (T.numSlots - k)) u,
      let st := runTilePrefix T st0 initSign A_pass k ω
      let hrem : idx.val < st.remSlots.length := by rw [(runTilePrefix_remSlots_invariants T st0 initSign A_pass k ω).1 hnotstop hk.le]; exact idx.isLt
      let x := st.remSlots[idx.val]'hrem
      ¬ ((st.curSt.site x).kind = .coupled ∧ omegaNextFlip T (stepOverride T st0 initSign A_pass k hk ω idx ξ u) x = true) →
      ∀ a b, wR idx u a b = 0)
    (hwR_e1 : ∀ (idx : Fin (T.numSlots - k)) u a,
      let st := runTilePrefix T st0 initSign A_pass k ω
      let hrem : idx.val < st.remSlots.length := by rw [(runTilePrefix_remSlots_invariants T st0 initSign A_pass k ω).1 hnotstop hk.le]; exact idx.isLt
      let x := st.remSlots[idx.val]'hrem
      let ω' := stepOverride T st0 initSign A_pass k hk ω idx ξ u
      let P_max := P.C_r / P.c_A; let P_min := Real.sqrt (min P.q P.w) * (P.c_r / P.C_A)
      let C_row : ℝ := 4 * (2 * P.C_A ^ 2 * (C_pre + P.C_r) / (P.q * P.c_r * P.c_A) + 2 * P.C_r ^ 2)
      let B_x := Finset.univ.filter fun p : PortIdx T => ResetGeom.torusLinfDist H.L x (portSite T p) ≤ (T.B_cap + 1) * T.R0
      let isE2 := omegaNextFlip T ω' x = true ∧ (omegaFinalSign T st.savedSign ω' x = st.savedSign x ∨
        ∃ z ∈ st.curSt.activeSet, z ≠ x ∧ ResetGeom.torusLinfDist H.L x z ≤ (T.B_cap + 1) * T.R0 ∧
          omegaFinalSign T st.savedSign ω' z ≠ st.savedSign z)
      (st.curSt.site x).kind = .coupled → omegaNextFlip T ω' x = true → ¬ isE2 →
      ∑ b, |wR idx u a b| ≤
        (if a ∈ B_x then P_max ^ 2 * (4 * (C_casc + C_cmax) * C_pre * C_B ^ 2 * T.t ^ (-6 * Freedman.uPar) * C_row +
          (C_cmax ^ 2 + 2) * (H.lam ^ 2 / T.t) * C_pre ^ 2 * T.t * C_row) else 0) +
        (P_max ^ 2 * (4 * (C_casc + C_cmax) * C_pre * C_B ^ 2 * T.t ^ (-6 * Freedman.uPar) +
          (C_cmax ^ 2 + 2) * (H.lam ^ 2 / T.t) * (2 * C_B * C_pre ^ 2 * T.t ^ (1 - 3 * Freedman.uPar)) +
          4 * (C_casc + C_cmax) ^ 2 * C_B ^ 3 * T.t ^ (-9 * Freedman.uPar) * (H.lam / Real.sqrt T.t) * C_row) +
          (2 * P_max ^ 2 + 8 * P_max ^ 4 / P_min ^ 2) * C_B * T.t ^ (-3 * Freedman.uPar) * C_row) *
          ∑ p ∈ B_x, TrialUpdates.entryF (tilePortT T st) a p)
    (hwR_e2 : ∀ (idx : Fin (T.numSlots - k)) u a,
      let st := runTilePrefix T st0 initSign A_pass k ω
      let hrem : idx.val < st.remSlots.length := by rw [(runTilePrefix_remSlots_invariants T st0 initSign A_pass k ω).1 hnotstop hk.le]; exact idx.isLt
      let x := st.remSlots[idx.val]'hrem
      let ω' := stepOverride T st0 initSign A_pass k hk ω idx ξ u
      let P_max := P.C_r / P.c_A; let P_min := Real.sqrt (min P.q P.w) * (P.c_r / P.C_A)
      let C_row : ℝ := 4 * (2 * P.C_A ^ 2 * (C_pre + P.C_r) / (P.q * P.c_r * P.c_A) + 2 * P.C_r ^ 2)
      let B_x := Finset.univ.filter fun p : PortIdx T => ResetGeom.torusLinfDist H.L x (portSite T p) ≤ (T.B_cap + 1) * T.R0
      (st.curSt.site x).kind = .coupled → omegaNextFlip T ω' x = true →
      ∑ b, |wR idx u a b| ≤
        (if a ∈ B_x then P_max ^ 2 * (4 * (C_casc + C_cmax) * C_pre * C_B ^ 2 * T.t ^ (-6 * Freedman.uPar) * C_row +
          (C_cmax ^ 2 + 2) * (H.lam ^ 2 / T.t) * C_pre ^ 2 * T.t * C_row) else 0) +
        (P_max ^ 2 * (4 * (C_casc + C_cmax) * C_pre * C_B ^ 2 * T.t ^ (-6 * Freedman.uPar) +
          (C_cmax ^ 2 + 2) * (H.lam ^ 2 / T.t) * (2 * C_B * C_pre ^ 2 * T.t ^ (1 - 3 * Freedman.uPar)) +
          4 * (C_casc + C_cmax) ^ 2 * C_B ^ 3 * T.t ^ (-9 * Freedman.uPar) * (H.lam ^ 2 / T.t) * C_row) +
          (2 * P_max ^ 2 + 8 * P_max ^ 4 / P_min ^ 2) * C_B * T.t ^ (-3 * Freedman.uPar) * C_row) *
          ∑ p ∈ B_x, TrialUpdates.entryF (tilePortT T st) a p) :
    let Srest := stepRestCoords T st0 initSign A_pass k hk ω
    let P_max := P.C_r / P.c_A; let P_min := Real.sqrt (min P.q P.w) * (P.c_r / P.C_A)
    let C_row : ℝ := 4 * (2 * P.C_A ^ 2 * (C_pre + P.C_r) / (P.q * P.c_r * P.c_A) + 2 * P.C_r ^ 2)
    let w_avg : PortIdx T → PortIdx T → ℝ := fun a b =>
      ∑ idx : Fin (T.numSlots - k), ∑ u : (c : {c // c ∈ Srest}) → TileVal H.L T.numSlots T.U_phys (H.m - s) c.1,
        (∏ c, (tileP T).margin c.1 (u c)) * wR idx u a b
    ‖rieszLMat T w_avg‖ ≤
      640 * (P_max ^ 2 + P_max ^ 4 / P_min ^ 2) * (C_casc + C_cmax) ^ 2 * C_pre ^ 2 * C_B ^ 5 * (C_row ^ 2 + C_row + 1) * T.t ^ Freedman.aStarPar := by
  intro Srest P_max P_min C_row w_avg
  classical
  have ht_pos := T.t_pos; have hsqt := Real.sqrt_pos.mpr ht_pos
  have hC_pos : 0 < C_pre := by linarith
  have hCA := lt_of_lt_of_le P.hcA_pos P.hcA_le; have hCr := lt_of_lt_of_le P.hcr_pos P.hcr_le
  have hPmax_pos : 0 < P_max := div_pos hCr P.hcA_pos
  have hPmin_pos : 0 < P_min := mul_pos (Real.sqrt_pos.mpr (lt_min P.hq0 P.hw_pos)) (div_pos P.hcr_pos hCA)
  have hCrow_pos : 0 < C_row := by have := P.hq0; have := P.hcr_pos; have := P.hcA_pos; positivity
  set st := runTilePrefix T st0 initSign A_pass k ω
  have hlen := (runTilePrefix_remSlots_invariants T st0 initSign A_pass k ω).1 hnotstop hk.le
  have hnd := (runTilePrefix_remSlots_invariants T st0 initSign A_pass k ω).2
  have hlt_lam : T.t ^ Freedman.aPar < H.lam := of_decide_eq_true hlate
  have hlam_pos : 0 < H.lam := lt_trans (Real.rpow_pos_of_pos ht_pos _) hlt_lam
  have ht_lam := tile_isLate_t_div_lamSq hlate
  have her := tilePrestate_portT_entry_row_fourth hpre ht1
  have hK_nn : 0 ≤ P_max ^ 2 + P_max ^ 4 / P_min ^ 2 := add_nonneg (sq_nonneg _) (div_nonneg (pow_nonneg hPmax_pos.le 4) (sq_nonneg _))
  have hball_plus1 : ((2 * ((T.B_cap + 1) * T.R0) + 1) ^ 3 : ℝ) + 1 ≤ 2 * C_B * T.t ^ (-3 * Freedman.uPar) := by
    have hge1 : (1 : ℝ) ≤ T.t ^ (-Freedman.uPar) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos ht_pos ht1 (by unfold Freedman.uPar; norm_num)
    have hR0 : (T.R0 : ℝ) ≤ 2 * T.t ^ (-Freedman.uPar) := by have := Nat.ceil_lt_add_one (Real.rpow_nonneg ht_pos.le (-Freedman.uPar)); unfold TileConfig.R0; linarith
    have hB_r : (T.B_cap : ℝ) ≤ (B_cap : ℝ) := by exact_mod_cast hB_le
    have hlin : (2 * ((T.B_cap + 1) * T.R0) + 1 : ℝ) ≤ (4 * (B_cap : ℝ) + 5) * T.t ^ (-Freedman.uPar) := by nlinarith
    have hcb : (2 * ((T.B_cap + 1) * T.R0) + 1 : ℝ) ^ 3 ≤ C_B * T.t ^ (-3 * Freedman.uPar) := by
      calc _ ≤ ((4 * (B_cap : ℝ) + 5) * T.t ^ (-Freedman.uPar)) ^ 3 := pow_le_pow_left₀ (by positivity) hlin 3
        _ = (4 * (B_cap : ℝ) + 5) ^ 3 * T.t ^ (-3 * Freedman.uPar) := by
            rw [mul_pow, ← Real.rpow_natCast (T.t ^ _) 3, ← Real.rpow_mul ht_pos.le]; congr 2; push_cast; ring
        _ ≤ C_B * T.t ^ (-3 * Freedman.uPar) := mul_le_mul_of_nonneg_right hCB_ge (Real.rpow_nonneg ht_pos.le _)
    have hge3 : (1 : ℝ) ≤ T.t ^ (-3 * Freedman.uPar) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos ht_pos ht1 (by unfold Freedman.uPar; norm_num)
    nlinarith
  have hhit_le : ∀ z : Torus3D H.L, ((Finset.univ.filter fun idx : Fin (T.numSlots - k) =>
      ResetGeom.torusLinfDist H.L (st.remSlots[idx.val]'(by rw [hlen]; exact idx.isLt)) z ≤ (T.B_cap + 1) * T.R0).card : ℝ) ≤
      C_B * T.t ^ (-3 * Freedman.uPar) := fun z =>
    (tile_cascade_ball_hit_count hnd hlen hB_le ht1 z).trans (mul_le_mul_of_nonneg_right hCB_ge (Real.rpow_nonneg ht_pos.le _))
  have hCB_nn : 0 ≤ C_B := by linarith
  have hCC_nn : 0 ≤ C_casc + C_cmax := by linarith
  have hCr1_nn : 0 ≤ C_row + 1 := by linarith
  have hwsym : ∀ a b, w_avg b a = w_avg a b := fun a b =>
    Finset.sum_congr rfl fun idx _ => Finset.sum_congr rfl fun u _ => by rw [hwR_sym idx u a b]
  have hslot_bd : ∀ (a : PortIdx T) (idx : Fin (T.numSlots - k)),
      let x := st.remSlots[idx.val]'(by rw [hlen]; exact idx.isLt)
      let hitA : ℝ := if ResetGeom.torusLinfDist H.L x (portSite T a) ≤ (T.B_cap + 1) * T.R0 then 1 else 0
      let Fball : ℝ := ∑ p ∈ Finset.univ.filter (fun p : PortIdx T => ResetGeom.torusLinfDist H.L x (portSite T p) ≤ (T.B_cap + 1) * T.R0), TrialUpdates.entryF (tilePortT T st) a p
      ∑ u : (c : {c // c ∈ Srest}) → TileVal H.L T.numSlots T.U_phys (H.m - s) c.1,
        (∏ c, (tileP T).margin c.1 (u c)) * ∑ b, |wR idx u a b| ≤
        (P_max ^ 2 + P_max ^ 4 / P_min ^ 2) * (C_casc + C_cmax) ^ 2 * C_pre ^ 2 * C_B ^ 4 * (C_row + 1) *
          T.t ^ (Freedman.aStarPar + 3 * Freedman.uPar) * (12 * hitA + 68 * Fball) := fun a idx => by
    intro x hitA Fball
    have hF_nn : 0 ≤ Fball := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hhit_nn : 0 ≤ hitA := by dsimp only [hitA]; split_ifs <;> norm_num
    by_cases hkc : (st.curSt.site x).kind = .coupled
    · have hx_rem : x ∈ st.remSlots := List.getElem_mem (by rw [hlen]; exact idx.isLt)
      have hx_act : x ∈ st.curSt.activeSet := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hkc]; decide⟩
      have hpr := (rest_prob_phys0_and_late_E2 T st0 initSign A_pass k hk ω hnotstop idx ξ hx_rem hx_act).2 hlate hs1
      have hE1 := rest_prob_E1_eq T st0 initSign A_pass k hk ω hnotstop idx ξ hx_rem hx_act
      let isE2 := fun u => omegaNextFlip T (stepOverride T st0 initSign A_pass k hk ω idx ξ u) x = true ∧
        (omegaFinalSign T st.savedSign (stepOverride T st0 initSign A_pass k hk ω idx ξ u) x = st.savedSign x ∨
          ∃ z ∈ st.curSt.activeSet, z ≠ x ∧ ResetGeom.torusLinfDist H.L x z ≤ (T.B_cap + 1) * T.R0 ∧
            omegaFinalSign T st.savedSign (stepOverride T st0 initSign A_pass k hk ω idx ξ u) z ≠ st.savedSign z)
      set A_hit := P_max ^ 2 * (4 * (C_casc + C_cmax) * C_pre * C_B ^ 2 * T.t ^ (-6 * Freedman.uPar) * C_row +
        (C_cmax ^ 2 + 2) * (H.lam ^ 2 / T.t) * C_pre ^ 2 * T.t * C_row)
      set B_e1 := P_max ^ 2 * (4 * (C_casc + C_cmax) * C_pre * C_B ^ 2 * T.t ^ (-6 * Freedman.uPar) +
        (C_cmax ^ 2 + 2) * (H.lam ^ 2 / T.t) * (2 * C_B * C_pre ^ 2 * T.t ^ (1 - 3 * Freedman.uPar)) +
        4 * (C_casc + C_cmax) ^ 2 * C_B ^ 3 * T.t ^ (-9 * Freedman.uPar) * (H.lam / Real.sqrt T.t) * C_row) +
        (2 * P_max ^ 2 + 8 * P_max ^ 4 / P_min ^ 2) * C_B * T.t ^ (-3 * Freedman.uPar) * C_row
      set B_e2 := P_max ^ 2 * (4 * (C_casc + C_cmax) ^ 2 * C_B ^ 3 * T.t ^ (-9 * Freedman.uPar) * (H.lam ^ 2 / T.t) * C_row)
      have hA_nn : 0 ≤ A_hit := mul_nonneg (sq_nonneg _) (add_nonneg
        (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hCC_nn) hC_pos.le) (sq_nonneg _)) (Real.rpow_nonneg ht_pos.le _)) hCrow_pos.le)
        (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (add_nonneg (sq_nonneg _) (by norm_num)) (div_nonneg (sq_nonneg _) ht_pos.le)) (sq_nonneg _)) ht_pos.le) hCrow_pos.le))
      have hBe1_nn : 0 ≤ B_e1 := add_nonneg (mul_nonneg (sq_nonneg _) (add_nonneg (add_nonneg
        (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hCC_nn) hC_pos.le) (sq_nonneg _)) (Real.rpow_nonneg ht_pos.le _))
        (mul_nonneg (mul_nonneg (add_nonneg (sq_nonneg _) (by norm_num)) (div_nonneg (sq_nonneg _) ht_pos.le))
          (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hCB_nn) (sq_nonneg _)) (Real.rpow_nonneg ht_pos.le _))))
        (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (pow_nonneg hCB_nn 3)) (Real.rpow_nonneg ht_pos.le _)) (div_nonneg hlam_pos.le hsqt.le)) hCrow_pos.le)))
        (mul_nonneg (mul_nonneg (mul_nonneg (add_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (div_nonneg (mul_nonneg (by norm_num) (pow_nonneg hPmax_pos.le 4)) (sq_nonneg _))) hCB_nn) (Real.rpow_nonneg ht_pos.le _)) hCrow_pos.le)
      have hBe2_nn : 0 ≤ B_e2 := mul_nonneg (sq_nonneg _) (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (pow_nonneg hCB_nn 3)) (Real.rpow_nonneg ht_pos.le _)) (div_nonneg (sq_nonneg _) ht_pos.le)) hCrow_pos.le)
      have hpt : ∀ u, (∏ c, (tileP T).margin c.1 (u c)) * ∑ b, |wR idx u a b| ≤
          (if omegaNextFlip T (stepOverride T st0 initSign A_pass k hk ω idx ξ u) x = true then ∏ c, (tileP T).margin c.1 (u c) else 0) * (A_hit * hitA + B_e1 * Fball) +
          (if isE2 u then ∏ c, (tileP T).margin c.1 (u c) else 0) * (B_e2 * Fball) := fun u => by
        have hw_nn : 0 ≤ ∏ c, (tileP T).margin c.1 (u c) := Finset.prod_nonneg fun _ _ => (tileP T).margin_nonneg _ _
        by_cases hnf : omegaNextFlip T (stepOverride T st0 initSign A_pass k hk ω idx ξ u) x = true
        · have hhit_eq : (if a ∈ Finset.univ.filter (fun p : PortIdx T => ResetGeom.torusLinfDist H.L x (portSite T p) ≤ (T.B_cap + 1) * T.R0) then A_hit else 0) = A_hit * hitA := by
            dsimp only [hitA]; by_cases ha : ResetGeom.torusLinfDist H.L x (portSite T a) ≤ (T.B_cap + 1) * T.R0 <;> simp [ha]
          by_cases he2 : isE2 u
          · rw [ite_eq_left hnf, ite_eq_left he2]
            have h2 := hwR_e2 idx u a hkc hnf
            have hle : ∑ b, |wR idx u a b| ≤ A_hit * hitA + (B_e1 + B_e2) * Fball := by
              rw [← hhit_eq]; refine h2.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right ?_ hF_nn))
              dsimp only [B_e1, B_e2]
              have hnn3 : 0 ≤ P_max ^ 2 * (4 * (C_casc + C_cmax) ^ 2 * C_B ^ 3 * T.t ^ (-9 * Freedman.uPar) * (H.lam / Real.sqrt T.t) * C_row) :=
                mul_nonneg (sq_nonneg _) (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (pow_nonneg hCB_nn 3)) (Real.rpow_nonneg ht_pos.le _)) (div_nonneg hlam_pos.le hsqt.le)) hCrow_pos.le)
              linarith
            have hmu := mul_le_mul_of_nonneg_left hle hw_nn
            linarith [show (∏ c, (tileP T).margin c.1 (u c)) * (A_hit * hitA + (B_e1 + B_e2) * Fball) =
              (∏ c, (tileP T).margin c.1 (u c)) * (A_hit * hitA + B_e1 * Fball) + (∏ c, (tileP T).margin c.1 (u c)) * (B_e2 * Fball) by ring]
          · rw [ite_eq_left hnf, ite_eq_right he2, zero_mul, add_zero]
            have h1 := hwR_e1 idx u a hkc hnf he2; rw [hhit_eq] at h1
            exact mul_le_mul_of_nonneg_left h1 hw_nn
        · have h0 : ∑ b, |wR idx u a b| = 0 := Finset.sum_eq_zero fun b _ => by rw [hwR_supp idx u (fun h => hnf h.2) a b, abs_zero]
          rw [h0, mul_zero]; exact add_nonneg
            (mul_nonneg (by rw [ite_eq_right hnf]) (add_nonneg (mul_nonneg hA_nn hhit_nn) (mul_nonneg hBe1_nn hF_nn)))
            (mul_nonneg (by split_ifs <;> first | exact hw_nn | exact le_rfl) (mul_nonneg hBe2_nn hF_nn))
      have hpE1 : Replay.flipProb P.q s ≤ 2 * T.t / H.lam ^ 2 := hpr.1
      have hpE1_nn : 0 ≤ Replay.flipProb P.q s := by
        rw [← hE1]; exact Finset.sum_nonneg fun u _ => by split_ifs; exact Finset.prod_nonneg fun _ _ => (tileP T).margin_nonneg _ _; exact le_rfl
      have hp2 : (∑ u, if isE2 u then ∏ c, (tileP T).margin c.1 (u c) else 0) ≤ 8 * C_B * T.t ^ (-3 * Freedman.uPar) * (T.t / H.lam ^ 2) ^ 2 :=
        hpr.2.1.trans (by push_cast; linarith [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hball_plus1 (by norm_num : (0 : ℝ) ≤ 4)) (sq_nonneg (T.t / H.lam ^ 2))])
      set K_base := (P_max ^ 2 + P_max ^ 4 / P_min ^ 2) * (C_casc + C_cmax) ^ 2 * C_pre ^ 2 * C_B ^ 4 * (C_row + 1)
      obtain ⟨hE1_A, hE12_B⟩ := step_L_drift_casc_rem_alg (P_max := P_max) (P_min := P_min)
        hC_pre hCB hCc hCm hCrow_pos ht_pos ht1 hlt_lam ht_lam.2 hpE1_nn hpE1 hp2
      calc _ ≤ Replay.flipProb P.q s * (A_hit * hitA + B_e1 * Fball) + (∑ u, if isE2 u then ∏ c, (tileP T).margin c.1 (u c) else 0) * (B_e2 * Fball) := by
            rw [← hE1, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
            exact Finset.sum_le_sum fun u _ => hpt u
        _ = (Replay.flipProb P.q s * A_hit) * hitA + (Replay.flipProb P.q s * B_e1 + (∑ u, if isE2 u then ∏ c, (tileP T).margin c.1 (u c) else 0) * B_e2) * Fball := by ring
        _ ≤ (12 * K_base * T.t ^ (Freedman.aStarPar + 3 * Freedman.uPar)) * hitA + (68 * K_base * T.t ^ (Freedman.aStarPar + 3 * Freedman.uPar)) * Fball :=
            add_le_add (mul_le_mul_of_nonneg_right hE1_A hhit_nn) (mul_le_mul_of_nonneg_right hE12_B hF_nn)
        _ = _ := by dsimp only [K_base]; ring
    · have h0 : ∀ u, ∑ b, |wR idx u a b| = 0 := fun u => Finset.sum_eq_zero fun b _ => by rw [hwR_supp idx u (fun h => hkc h.1) a b, abs_zero]
      simp only [h0, mul_zero, Finset.sum_const_zero]
      exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hK_nn (sq_nonneg _)) (sq_nonneg _)) (pow_nonneg hCB_nn 4)) hCr1_nn) (Real.rpow_nonneg ht_pos.le _))
        (add_nonneg (mul_nonneg (by norm_num) hhit_nn) (mul_nonneg (by norm_num) hF_nn))
  have hrow_avg : ∀ a, ∑ b, |w_avg a b| ≤
      80 * (P_max ^ 2 + P_max ^ 4 / P_min ^ 2) * (C_casc + C_cmax) ^ 2 * C_pre ^ 2 * C_B ^ 5 * (C_row ^ 2 + C_row + 1) * T.t ^ Freedman.aStarPar := fun a => by
    have htri : ∑ b, |w_avg a b| ≤ ∑ idx : Fin (T.numSlots - k), ∑ u, (∏ c, (tileP T).margin c.1 (u c)) * ∑ b, |wR idx u a b| := by
      calc ∑ b, |w_avg a b|
          ≤ ∑ b, ∑ idx, ∑ u, (∏ c, (tileP T).margin c.1 (u c)) * |wR idx u a b| := Finset.sum_le_sum fun b _ => by
            dsimp only [w_avg]
            exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun idx _ =>
              (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun u _ => by
                rw [abs_mul, abs_of_nonneg (Finset.prod_nonneg fun _ _ => (tileP T).margin_nonneg _ _)]))
        _ = _ := by rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun idx _ => ?_; rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun u _ => (Finset.mul_sum _ _ _).symm
    have hsum_hit : ∑ idx : Fin (T.numSlots - k), (if ResetGeom.torusLinfDist H.L (st.remSlots[idx.val]'(by rw [hlen]; exact idx.isLt)) (portSite T a) ≤ (T.B_cap + 1) * T.R0 then (1 : ℝ) else 0) ≤
        C_B * T.t ^ (-3 * Freedman.uPar) := by
      rw [Finset.sum_boole]; exact hhit_le (portSite T a)
    have hsum_F : ∑ idx : Fin (T.numSlots - k),
        ∑ p ∈ Finset.univ.filter (fun p : PortIdx T => ResetGeom.torusLinfDist H.L (st.remSlots[idx.val]'(by rw [hlen]; exact idx.isLt)) (portSite T p) ≤ (T.B_cap + 1) * T.R0),
          TrialUpdates.entryF (tilePortT T st) a p ≤ C_B * C_row * T.t ^ (-3 * Freedman.uPar) := by
      have hsw : ∑ idx : Fin (T.numSlots - k), ∑ p ∈ Finset.univ.filter (fun p : PortIdx T => ResetGeom.torusLinfDist H.L (st.remSlots[idx.val]'(by rw [hlen]; exact idx.isLt)) (portSite T p) ≤ (T.B_cap + 1) * T.R0),
            TrialUpdates.entryF (tilePortT T st) a p =
          ∑ p : PortIdx T, ((Finset.univ.filter fun idx : Fin (T.numSlots - k) => ResetGeom.torusLinfDist H.L (st.remSlots[idx.val]'(by rw [hlen]; exact idx.isLt)) (portSite T p) ≤ (T.B_cap + 1) * T.R0).card : ℝ) * TrialUpdates.entryF (tilePortT T st) a p := by
        simp_rw [Finset.sum_filter]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun p _ => ?_; rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      rw [hsw]
      calc _ ≤ ∑ p, (C_B * T.t ^ (-3 * Freedman.uPar)) * TrialUpdates.entryF (tilePortT T st) a p :=
            Finset.sum_le_sum fun p _ => mul_le_mul_of_nonneg_right (hhit_le (portSite T p)) (sq_nonneg _)
        _ = (C_B * T.t ^ (-3 * Freedman.uPar)) * ∑ p, TrialUpdates.entryF (tilePortT T st) a p := (Finset.mul_sum _ _ _).symm
        _ ≤ (C_B * T.t ^ (-3 * Freedman.uPar)) * C_row := mul_le_mul_of_nonneg_left (her.2.2.1 a) (mul_nonneg hCB_nn (Real.rpow_nonneg ht_pos.le _))
        _ = _ := by ring
    set K_base := (P_max ^ 2 + P_max ^ 4 / P_min ^ 2) * (C_casc + C_cmax) ^ 2 * C_pre ^ 2 * C_B ^ 4 * (C_row + 1)
    have hKb_nn : 0 ≤ K_base := mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hK_nn (sq_nonneg _)) (sq_nonneg _)) (pow_nonneg hCB_nn 4)) hCr1_nn
    have hcancel : T.t ^ (Freedman.aStarPar + 3 * Freedman.uPar) * T.t ^ (-3 * Freedman.uPar) = T.t ^ Freedman.aStarPar := by
      rw [← Real.rpow_add ht_pos]; congr 1; ring
    have hdir : (C_row + 1) * (12 + 68 * C_row) ≤ 80 * (C_row ^ 2 + C_row + 1) := by nlinarith
    calc ∑ b, |w_avg a b|
        ≤ K_base * T.t ^ (Freedman.aStarPar + 3 * Freedman.uPar) *
            (12 * ∑ idx : Fin (T.numSlots - k), (if ResetGeom.torusLinfDist H.L (st.remSlots[idx.val]'(by rw [hlen]; exact idx.isLt)) (portSite T a) ≤ (T.B_cap + 1) * T.R0 then (1 : ℝ) else 0) +
             68 * ∑ idx : Fin (T.numSlots - k), ∑ p ∈ Finset.univ.filter (fun p : PortIdx T => ResetGeom.torusLinfDist H.L (st.remSlots[idx.val]'(by rw [hlen]; exact idx.isLt)) (portSite T p) ≤ (T.B_cap + 1) * T.R0), TrialUpdates.entryF (tilePortT T st) a p) := by
          refine htri.trans ((Finset.sum_le_sum fun idx _ => hslot_bd a idx).trans_eq ?_)
          rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ ≤ K_base * T.t ^ (Freedman.aStarPar + 3 * Freedman.uPar) * (12 * (C_B * T.t ^ (-3 * Freedman.uPar)) + 68 * (C_B * C_row * T.t ^ (-3 * Freedman.uPar))) :=
          mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hsum_hit (by norm_num)) (mul_le_mul_of_nonneg_left hsum_F (by norm_num))) (mul_nonneg hKb_nn (Real.rpow_nonneg ht_pos.le _))
      _ = (P_max ^ 2 + P_max ^ 4 / P_min ^ 2) * (C_casc + C_cmax) ^ 2 * C_pre ^ 2 * C_B ^ 5 * ((C_row + 1) * (12 + 68 * C_row)) * T.t ^ Freedman.aStarPar := by
          dsimp only [K_base]; rw [← hcancel]; ring
      _ ≤ 80 * (P_max ^ 2 + P_max ^ 4 / P_min ^ 2) * (C_casc + C_cmax) ^ 2 * C_pre ^ 2 * C_B ^ 5 * (C_row ^ 2 + C_row + 1) * T.t ^ Freedman.aStarPar :=
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdir (mul_nonneg (mul_nonneg (mul_nonneg hK_nn (sq_nonneg _)) (sq_nonneg _)) (pow_nonneg hCB_nn 5))) (Real.rpow_nonneg ht_pos.le _)).trans_eq (by ring)
  exact (rieszLMat_opNormLe_of_rowSum T w_avg hwsym
    (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hK_nn) (sq_nonneg _)) (sq_nonneg _)) (pow_nonneg hCB_nn 5)) (add_nonneg (add_nonneg (sq_nonneg _) hCrow_pos.le) zero_le_one)) (Real.rpow_nonneg ht_pos.le _))
    hrow_avg).trans_eq (by ring)

/-- Pointwise quadratic difference row-sum helper for Channel `L` cascade drift remainder. -/
private lemma step_L_casc_err_quad_row {C_pre A_pass C_B C_casc C_cmax : ℝ}
    (hC_pre : 1 ≤ C_pre) (hCB : 1 ≤ C_B) (hCc : 1 ≤ C_casc) (hCm : 1 ≤ C_cmax)
    {T : TileConfig P H s l} {st : TileExecState P H T}
    (hpre : TilePrestateCond P H T A_pass C_pre st) (ht1 : T.t ≤ 1) (hlate : T.isLate = true)
    {x : Torus3D H.L} (hx_Q0 : x ∈ T.Q_0) {Z mk : Finset (Torus3D H.L)}
    {rep : Torus3D H.L → PortIdx T} {C_port : {z // z ∈ Z} → {z // z ∈ Z} → ℂ} {c_t : ℂ}
    (hxZ : x ∈ Z) (hZ_card : (Z.card : ℝ) ≤ C_B * T.t ^ (-3 * Freedman.uPar))
    (hrep_x : rep x = bitPortOf T x hx_Q0)
    (hC_any : ∀ z z' : {z // z ∈ Z}, ‖C_port z z'‖ ≤ C_casc * (H.lam / Real.sqrt T.t))
    (hC_unm : ∀ z z' : {z // z ∈ Z}, (z.1 ∉ mk ∨ z'.1 ∉ mk) → ‖C_port z z'‖ ≤ C_casc)
    {P_e1 : Prop} (hC_pert : P_e1 → mk = {x} ∧ ‖C_port ⟨x, hxZ⟩ ⟨x, hxZ⟩ - c_t‖ ≤ C_casc * (Z.card : ℝ))
    (hct : ‖c_t‖ ≤ C_cmax * (H.lam / Real.sqrt T.t))
    (a : PortIdx T) (Fa_B Q_bd : ℝ)
    (hFp_le : TrialUpdates.entryF (tilePortT T st) a (bitPortOf T x hx_Q0) ≤ Fa_B)
    (hrep_Fa : ∑ z : {z // z ∈ Z}, TrialUpdates.entryF (tilePortT T st) a (rep z.1) ≤ Fa_B)
    (hQcase :
      let C_row : ℝ := 4 * (2 * P.C_A ^ 2 * (C_pre + P.C_r) / (P.q * P.c_r * P.c_A) + 2 * P.C_r ^ 2)
      (P_e1 ∧ Q_bd = 4 * (C_casc + C_cmax) ^ 2 * C_B ^ 3 * T.t ^ (-9 * Freedman.uPar) * (H.lam / Real.sqrt T.t) * C_row) ∨
      (Q_bd = 4 * (C_casc + C_cmax) ^ 2 * C_B ^ 3 * T.t ^ (-9 * Freedman.uPar) * (H.lam ^ 2 / T.t) * C_row)) :
    let p_bit := bitPortOf T x hx_Q0; let T0 := tilePortT T st; let F0 := TrialUpdates.entryF T0
    let S_c : PortIdx T → PortIdx T → ℂ := fun u v =>
      ∑ z : {z // z ∈ Z}, ∑ z' : {z // z ∈ Z}, C_port z z' * T0 u (rep z.1) * T0 (rep z'.1) v
    ∑ b : PortIdx T, |‖S_c a b‖ ^ 2 - ‖c_t‖ ^ 2 * F0 a p_bit * F0 p_bit b| ≤ Q_bd * Fa_B := by
  intro p_bit T0 F0 S_c
  classical
  let C_row : ℝ := 4 * (2 * P.C_A ^ 2 * (C_pre + P.C_r) / (P.q * P.c_r * P.c_A) + 2 * P.C_r ^ 2)
  have ht_pos := T.t_pos
  have hCA := lt_of_lt_of_le P.hcA_pos P.hcA_le; have hCr := lt_of_lt_of_le P.hcr_pos P.hcr_le
  have hCrow_pos : 0 < C_row := by have := P.hq0; have := P.hcr_pos; have := P.hcA_pos; positivity
  have hlam_pos : 0 < H.lam := lt_trans (Real.rpow_pos_of_pos ht_pos _) (of_decide_eq_true hlate)
  have hFa_nn : 0 ≤ Fa_B := (sq_nonneg _).trans hFp_le
  have hge1_u : ∀ m : ℝ, 0 ≤ m → (1 : ℝ) ≤ T.t ^ (-m * Freedman.uPar) := fun m hm =>
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos ht_pos ht1 (by unfold Freedman.uPar; nlinarith)
  have her := tilePrestate_portT_entry_row_fourth hpre ht1
  have hS_expand : ∀ b : PortIdx T, (‖S_c a b‖ ^ 2 : ℂ) =
      ∑ z : {z // z ∈ Z}, ∑ z' : {z // z ∈ Z}, ∑ v : {z // z ∈ Z}, ∑ v' : {z // z ∈ Z},
        (C_port z z' * star (C_port v v')) * (T0 a (rep z.1) * star (T0 a (rep v.1))) * (T0 (rep z'.1) b * star (T0 (rep v'.1) b)) := fun b => by
    rw [← Complex.ofReal_pow, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, ← Complex.star_def]
    dsimp only [S_c]; simp only [star_sum, star_mul]
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun z _ => ?_
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun z' _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun v _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun v' _ => by ring
  have ham_sum : ∑ z : {z // z ∈ Z}, ∑ z' : {z // z ∈ Z}, ∑ v : {z // z ∈ Z}, ∑ v' : {z // z ∈ Z},
      ∑ b : PortIdx T, ‖(T0 a (rep z.1) * star (T0 a (rep v.1))) * (T0 (rep z'.1) b * star (T0 (rep v'.1) b))‖ ≤
      C_B ^ 3 * T.t ^ (-9 * Freedman.uPar) * C_row * Fa_B := by
    have hpt : ∀ z z' v v' : {z // z ∈ Z}, ∑ b, ‖(T0 a (rep z.1) * star (T0 a (rep v.1))) * (T0 (rep z'.1) b * star (T0 (rep v'.1) b))‖ ≤
        (1 / 2 : ℝ) * C_row * (F0 a (rep z.1) + F0 a (rep v.1)) := fun z z' v v' => by
      calc _ ≤ ∑ b, (1 / 4 : ℝ) * (F0 a (rep z.1) + F0 a (rep v.1)) * (F0 (rep z'.1) b + F0 (rep v'.1) b) := Finset.sum_le_sum fun b _ => by
            have h1 : ‖(T0 a (rep z.1) * star (T0 a (rep v.1))) * (T0 (rep z'.1) b * star (T0 (rep v'.1) b))‖ =
                ‖T0 a (rep z.1) * T0 (rep z'.1) b * T0 a (rep v.1) * T0 (rep v'.1) b‖ := by
              simp only [norm_mul, norm_star]; ring
            rw [h1]; exact TrialUpdates.filled_quad_amgm_majorant _ _ _ _
        _ = (1 / 4 : ℝ) * (F0 a (rep z.1) + F0 a (rep v.1)) * ((∑ b, F0 (rep z'.1) b) + ∑ b, F0 (rep v'.1) b) := by
            rw [← Finset.mul_sum, Finset.sum_add_distrib]
        _ ≤ (1 / 4 : ℝ) * (F0 a (rep z.1) + F0 a (rep v.1)) * (C_row + C_row) :=
            mul_le_mul_of_nonneg_left (add_le_add (her.2.2.1 _) (her.2.2.1 _)) (mul_nonneg (by norm_num) (add_nonneg (sq_nonneg _) (sq_nonneg _)))
        _ = _ := by ring
    have hZ3 : (Z.card : ℝ) ^ 3 ≤ C_B ^ 3 * T.t ^ (-9 * Freedman.uPar) := by
      calc _ ≤ (C_B * T.t ^ (-3 * Freedman.uPar)) ^ 3 := pow_le_pow_left₀ (Nat.cast_nonneg _) hZ_card 3
        _ = _ := by rw [mul_pow, ← Real.rpow_natCast (T.t ^ _) 3, ← Real.rpow_mul ht_pos.le]; congr 2; push_cast; ring
    have hinner : ∀ z : {z // z ∈ Z}, ∑ _z' : {z // z ∈ Z}, ∑ v : {z // z ∈ Z}, ∑ _v' : {z // z ∈ Z},
        (1 / 2 : ℝ) * C_row * (F0 a (rep z.1) + F0 a (rep v.1)) =
        (1 / 2 : ℝ) * C_row * ((Z.card : ℝ) ^ 3 * F0 a (rep z.1) + (Z.card : ℝ) ^ 2 * ∑ v : {z // z ∈ Z}, F0 a (rep v.1)) := fun z => by
      simp_rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul, mul_add,
        Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul, ← Finset.mul_sum]; ring
    calc _ ≤ ∑ z : {z // z ∈ Z}, ∑ _z' : {z // z ∈ Z}, ∑ v : {z // z ∈ Z}, ∑ _v' : {z // z ∈ Z},
          (1 / 2 : ℝ) * C_row * (F0 a (rep z.1) + F0 a (rep v.1)) :=
        Finset.sum_le_sum fun z _ => Finset.sum_le_sum fun z' _ => Finset.sum_le_sum fun v _ => Finset.sum_le_sum fun v' _ => hpt z z' v v'
      _ = (Z.card : ℝ) ^ 3 * C_row * ∑ z : {z // z ∈ Z}, F0 a (rep z.1) := by
          simp_rw [hinner, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]; ring
      _ ≤ (C_B ^ 3 * T.t ^ (-9 * Freedman.uPar)) * C_row * Fa_B :=
          mul_le_mul (mul_le_mul_of_nonneg_right hZ3 hCrow_pos.le) hrep_Fa (Finset.sum_nonneg fun _ _ => sq_nonneg _)
            (mul_nonneg (mul_nonneg (pow_nonneg (by linarith) 3) (Real.rpow_nonneg ht_pos.le _)) hCrow_pos.le)
      _ = _ := by ring
  have habs_eq : ∀ b, |‖S_c a b‖ ^ 2 - ‖c_t‖ ^ 2 * F0 a p_bit * F0 p_bit b| =
      ‖((‖S_c a b‖ ^ 2 : ℝ) : ℂ) - ((‖c_t‖ ^ 2 * F0 a p_bit * F0 p_bit b : ℝ) : ℂ)‖ := fun b => by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  simp_rw [habs_eq]
  rcases hQcase with ⟨hpe1, hQ1⟩ | hQ2
  · obtain ⟨hmk, hcp_e1⟩ := hC_pert hpe1; rw [hQ1]
    set x0 : {z // z ∈ Z} := ⟨x, hxZ⟩
    have hdiff_c : |‖C_port x0 x0‖ ^ 2 - ‖c_t‖ ^ 2| ≤ C_casc * (C_casc + C_cmax) * C_B * T.t ^ (-3 * Freedman.uPar) * (H.lam / Real.sqrt T.t) := by
      rw [show ‖C_port x0 x0‖ ^ 2 - ‖c_t‖ ^ 2 = (‖C_port x0 x0‖ - ‖c_t‖) * (‖C_port x0 x0‖ + ‖c_t‖) by ring, abs_mul]
      have h1 : |‖C_port x0 x0‖ - ‖c_t‖| ≤ C_casc * (C_B * T.t ^ (-3 * Freedman.uPar)) :=
        (abs_norm_sub_norm_le _ _).trans (hcp_e1.trans (mul_le_mul_of_nonneg_left hZ_card (by linarith)))
      have h2 : |‖C_port x0 x0‖ + ‖c_t‖| ≤ (C_casc + C_cmax) * (H.lam / Real.sqrt T.t) := by
        rw [abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]; linarith [hC_any x0 x0, hct]
      exact (mul_le_mul h1 h2 (abs_nonneg _) (mul_nonneg (by linarith) (mul_nonneg (by linarith) (Real.rpow_nonneg ht_pos.le _)))).trans_eq (by ring)
    have hoff_c : ∀ z z' v v' : {z // z ∈ Z}, ¬(z = x0 ∧ z' = x0 ∧ v = x0 ∧ v' = x0) →
        ‖C_port z z' * star (C_port v v')‖ ≤ C_casc ^ 2 * (H.lam / Real.sqrt T.t) := fun z z' v v' hne => by
      rw [norm_mul, norm_star]
      by_cases h1 : z = x0 ∧ z' = x0
      · have h2 : v.1 ∉ mk ∨ v'.1 ∉ mk := by rw [hmk, Finset.mem_singleton, Finset.mem_singleton]; by_contra h; push Not at h; exact hne ⟨h1.1, h1.2, Subtype.ext h.1, Subtype.ext h.2⟩
        exact (mul_le_mul (hC_any z z') (hC_unm v v' h2) (norm_nonneg _) (mul_nonneg (by linarith) (div_nonneg hlam_pos.le (Real.sqrt_nonneg _)))).trans_eq (by ring)
      · have h2 : z.1 ∉ mk ∨ z'.1 ∉ mk := by rw [hmk, Finset.mem_singleton, Finset.mem_singleton]; by_contra h; push Not at h; exact h1 ⟨Subtype.ext h.1, Subtype.ext h.2⟩
        exact (mul_le_mul (hC_unm z z' h2) (hC_any v v') (norm_nonneg _) (by linarith)).trans_eq (by ring)
    have hpt_b : ∀ b, ‖((‖S_c a b‖ ^ 2 : ℝ) : ℂ) - ((‖c_t‖ ^ 2 * F0 a p_bit * F0 p_bit b : ℝ) : ℂ)‖ ≤
        |‖C_port x0 x0‖ ^ 2 - ‖c_t‖ ^ 2| * F0 a p_bit * F0 p_bit b +
        (C_casc ^ 2 * (H.lam / Real.sqrt T.t)) * ∑ z : {z // z ∈ Z}, ∑ z' : {z // z ∈ Z}, ∑ v : {z // z ∈ Z}, ∑ v' : {z // z ∈ Z},
          ‖(T0 a (rep z.1) * star (T0 a (rep v.1))) * (T0 (rep z'.1) b * star (T0 (rep v'.1) b))‖ := fun b => by
      let g : (({z // z ∈ Z} × {z // z ∈ Z}) × ({z // z ∈ Z} × {z // z ∈ Z})) → ℂ := fun p =>
        (C_port p.1.1 p.1.2 * star (C_port p.2.1 p.2.2)) * (T0 a (rep p.1.1.1) * star (T0 a (rep p.2.1.1))) * (T0 (rep p.1.2.1) b * star (T0 (rep p.2.2.1) b))
      set p0 := ((x0, x0), (x0, x0))
      have hsum_eq : ((‖S_c a b‖ ^ 2 : ℝ) : ℂ) - ((‖c_t‖ ^ 2 * F0 a p_bit * F0 p_bit b : ℝ) : ℂ) =
          (((‖C_port x0 x0‖ ^ 2 - ‖c_t‖ ^ 2) * F0 a p_bit * F0 p_bit b : ℝ) : ℂ) + ∑ p ∈ Finset.univ.erase p0, g p := by
        have hflat : ∑ p : ({z // z ∈ Z} × {z // z ∈ Z}) × ({z // z ∈ Z} × {z // z ∈ Z}), g p = ((‖S_c a b‖ ^ 2 : ℝ) : ℂ) := by
          rw [Complex.ofReal_pow, hS_expand b]; simp only [g, Fintype.sum_prod_type]
        rw [← hflat, ← Finset.add_sum_erase Finset.univ g (Finset.mem_univ p0)]
        have hp0 : g p0 = ((‖C_port x0 x0‖ ^ 2 * F0 a p_bit * F0 p_bit b : ℝ) : ℂ) := by
          dsimp only [g, p0, x0, F0, TrialUpdates.entryF]; rw [hrep_x]
          simp only [Complex.ofReal_mul, Complex.ofReal_pow, Complex.star_def, Complex.mul_conj']
          ring
        rw [hp0]; push_cast; ring
      rw [hsum_eq]; refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_mul,
          abs_of_nonneg (show 0 ≤ F0 a p_bit from sq_nonneg _), abs_of_nonneg (show 0 ≤ F0 p_bit b from sq_nonneg _)]
      · refine (norm_sum_le _ _).trans ?_
        calc ∑ p ∈ Finset.univ.erase p0, ‖g p‖
            ≤ ∑ p ∈ Finset.univ.erase p0, (C_casc ^ 2 * (H.lam / Real.sqrt T.t)) * ‖(T0 a (rep p.1.1.1) * star (T0 a (rep p.2.1.1))) * (T0 (rep p.1.2.1) b * star (T0 (rep p.2.2.1) b))‖ :=
              Finset.sum_le_sum fun p hp => by
                have hne : ¬(p.1.1 = x0 ∧ p.1.2 = x0 ∧ p.2.1 = x0 ∧ p.2.2 = x0) := fun h =>
                  (Finset.mem_erase.mp hp).1 (Prod.ext (Prod.ext h.1 h.2.1) (Prod.ext h.2.2.1 h.2.2.2))
                dsimp only [g]; rw [mul_assoc (C_port p.1.1 p.1.2 * star (C_port p.2.1 p.2.2)), norm_mul]
                exact mul_le_mul_of_nonneg_right (hoff_c _ _ _ _ hne) (norm_nonneg _)
          _ ≤ ∑ p : ({z // z ∈ Z} × {z // z ∈ Z}) × ({z // z ∈ Z} × {z // z ∈ Z}),
                (C_casc ^ 2 * (H.lam / Real.sqrt T.t)) * ‖(T0 a (rep p.1.1.1) * star (T0 a (rep p.2.1.1))) * (T0 (rep p.1.2.1) b * star (T0 (rep p.2.2.1) b))‖ :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun _ _ _ => mul_nonneg (mul_nonneg (sq_nonneg _) (div_nonneg hlam_pos.le (Real.sqrt_nonneg _))) (norm_nonneg _)
          _ = _ := by simp only [Fintype.sum_prod_type, ← Finset.mul_sum]
    calc _ ≤ |‖C_port x0 x0‖ ^ 2 - ‖c_t‖ ^ 2| * F0 a p_bit * (∑ b, F0 p_bit b) +
          (C_casc ^ 2 * (H.lam / Real.sqrt T.t)) * ∑ z : {z // z ∈ Z}, ∑ z' : {z // z ∈ Z}, ∑ v : {z // z ∈ Z}, ∑ v' : {z // z ∈ Z},
            ∑ b, ‖(T0 a (rep z.1) * star (T0 a (rep v.1))) * (T0 (rep z'.1) b * star (T0 (rep v'.1) b))‖ := by
          refine (Finset.sum_le_sum fun b _ => hpt_b b).trans_eq ?_
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]; congr 1; congr 1
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun z _ => ?_; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun z' _ => ?_; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun v _ => ?_; rw [Finset.sum_comm]
      _ ≤ (C_casc * (C_casc + C_cmax) * C_B * T.t ^ (-3 * Freedman.uPar) * (H.lam / Real.sqrt T.t)) * Fa_B * C_row +
          (C_casc ^ 2 * (H.lam / Real.sqrt T.t)) * (C_B ^ 3 * T.t ^ (-9 * Freedman.uPar) * C_row * Fa_B) :=
          add_le_add (mul_le_mul (mul_le_mul hdiff_c hFp_le (sq_nonneg _) (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)) (Real.rpow_nonneg ht_pos.le _)) (div_nonneg hlam_pos.le (Real.sqrt_nonneg _))))
            (her.2.2.1 p_bit) (Finset.sum_nonneg fun _ _ => sq_nonneg _) (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)) (Real.rpow_nonneg ht_pos.le _)) (div_nonneg hlam_pos.le (Real.sqrt_nonneg _))) hFa_nn))
            (mul_le_mul_of_nonneg_left ham_sum (mul_nonneg (sq_nonneg _) (div_nonneg hlam_pos.le (Real.sqrt_nonneg _))))
      _ ≤ 4 * (C_casc + C_cmax) ^ 2 * C_B ^ 3 * T.t ^ (-9 * Freedman.uPar) * (H.lam / Real.sqrt T.t) * C_row * Fa_B := by
          have htu : T.t ^ (-3 * Freedman.uPar) ≤ T.t ^ (-9 * Freedman.uPar) := Real.rpow_le_rpow_of_exponent_ge ht_pos ht1 (by unfold Freedman.uPar; norm_num)
          have h1 : C_casc * (C_casc + C_cmax) * C_B * T.t ^ (-3 * Freedman.uPar) ≤ (C_casc + C_cmax) ^ 2 * C_B ^ 3 * T.t ^ (-9 * Freedman.uPar) := by
            have hB3 : C_B ≤ C_B ^ 3 := (pow_one C_B).symm.trans_le (pow_le_pow_right₀ hCB (by norm_num : 1 ≤ 3))
            have hcc : C_casc * (C_casc + C_cmax) ≤ (C_casc + C_cmax) ^ 2 := by rw [sq]; exact mul_le_mul_of_nonneg_right (by linarith) (by linarith)
            gcongr
          have h2 : C_casc ^ 2 ≤ (C_casc + C_cmax) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
          have ht1_le : (C_casc * (C_casc + C_cmax) * C_B * T.t ^ (-3 * Freedman.uPar) * (H.lam / Real.sqrt T.t)) * Fa_B * C_row ≤
              (C_casc + C_cmax) ^ 2 * C_B ^ 3 * T.t ^ (-9 * Freedman.uPar) * (H.lam / Real.sqrt T.t) * C_row * Fa_B := by
            calc _ = (C_casc * (C_casc + C_cmax) * C_B * T.t ^ (-3 * Freedman.uPar)) * ((H.lam / Real.sqrt T.t) * C_row * Fa_B) := by ring
              _ ≤ ((C_casc + C_cmax) ^ 2 * C_B ^ 3 * T.t ^ (-9 * Freedman.uPar)) * ((H.lam / Real.sqrt T.t) * C_row * Fa_B) :=
                  mul_le_mul_of_nonneg_right h1 (mul_nonneg (mul_nonneg (div_nonneg hlam_pos.le (Real.sqrt_nonneg _)) hCrow_pos.le) hFa_nn)
              _ = _ := by ring
          have ht2_le : (C_casc ^ 2 * (H.lam / Real.sqrt T.t)) * (C_B ^ 3 * T.t ^ (-9 * Freedman.uPar) * C_row * Fa_B) ≤
              (C_casc + C_cmax) ^ 2 * C_B ^ 3 * T.t ^ (-9 * Freedman.uPar) * (H.lam / Real.sqrt T.t) * C_row * Fa_B := by
            calc _ = C_casc ^ 2 * (C_B ^ 3 * T.t ^ (-9 * Freedman.uPar) * (H.lam / Real.sqrt T.t) * C_row * Fa_B) := by ring
              _ ≤ (C_casc + C_cmax) ^ 2 * (C_B ^ 3 * T.t ^ (-9 * Freedman.uPar) * (H.lam / Real.sqrt T.t) * C_row * Fa_B) :=
                  mul_le_mul_of_nonneg_right h2 (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg (by linarith) 3) (Real.rpow_nonneg ht_pos.le _)) (div_nonneg hlam_pos.le (Real.sqrt_nonneg _))) hCrow_pos.le) hFa_nn)
              _ = _ := by ring
          have hnn : 0 ≤ (C_casc + C_cmax) ^ 2 * C_B ^ 3 * T.t ^ (-9 * Freedman.uPar) * (H.lam / Real.sqrt T.t) * C_row * Fa_B :=
            mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) (pow_nonneg (by linarith) 3)) (Real.rpow_nonneg ht_pos.le _)) (div_nonneg hlam_pos.le (Real.sqrt_nonneg _))) hCrow_pos.le) hFa_nn
          linarith
  · rw [hQ2]
    have hpt_b : ∀ b, ‖((‖S_c a b‖ ^ 2 : ℝ) : ℂ) - ((‖c_t‖ ^ 2 * F0 a p_bit * F0 p_bit b : ℝ) : ℂ)‖ ≤
        (C_casc ^ 2 * (H.lam ^ 2 / T.t)) * (∑ z : {z // z ∈ Z}, ∑ z' : {z // z ∈ Z}, ∑ v : {z // z ∈ Z}, ∑ v' : {z // z ∈ Z},
          ‖(T0 a (rep z.1) * star (T0 a (rep v.1))) * (T0 (rep z'.1) b * star (T0 (rep v'.1) b))‖) +
        (C_cmax ^ 2 * (H.lam ^ 2 / T.t)) * F0 a p_bit * F0 p_bit b := fun b => by
      refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
      · rw [Complex.ofReal_pow, hS_expand b]
        refine ((norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => (norm_sum_le _ _).trans
          (Finset.sum_le_sum fun _ _ => (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => norm_sum_le _ _)))).trans ?_
        simp_rw [Finset.mul_sum]; refine Finset.sum_le_sum fun z _ => Finset.sum_le_sum fun z' _ =>
          Finset.sum_le_sum fun v _ => Finset.sum_le_sum fun v' _ => ?_
        rw [mul_assoc (C_port z z' * star (C_port v v')), norm_mul, norm_mul, norm_star]
        have hcc : ‖C_port z z'‖ * ‖C_port v v'‖ ≤ C_casc ^ 2 * (H.lam ^ 2 / T.t) := by
          calc _ ≤ (C_casc * (H.lam / Real.sqrt T.t)) * (C_casc * (H.lam / Real.sqrt T.t)) :=
                mul_le_mul (hC_any _ _) (hC_any _ _) (norm_nonneg _) (mul_nonneg (by linarith) (div_nonneg hlam_pos.le (Real.sqrt_nonneg _)))
            _ = _ := by rw [mul_mul_mul_comm, ← sq, div_mul_div_comm, ← sq, Real.mul_self_sqrt ht_pos.le]
        exact mul_le_mul_of_nonneg_right hcc (norm_nonneg _)
      · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _))]
        have hct2 : ‖c_t‖ ^ 2 ≤ C_cmax ^ 2 * (H.lam ^ 2 / T.t) := by
          calc _ ≤ (C_cmax * (H.lam / Real.sqrt T.t)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hct 2
            _ = _ := by rw [mul_pow, div_pow, Real.sq_sqrt ht_pos.le]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hct2 (sq_nonneg _)) (sq_nonneg _)
    calc _ ≤ (C_casc ^ 2 * (H.lam ^ 2 / T.t)) * (∑ z : {z // z ∈ Z}, ∑ z' : {z // z ∈ Z}, ∑ v : {z // z ∈ Z}, ∑ v' : {z // z ∈ Z},
            ∑ b, ‖(T0 a (rep z.1) * star (T0 a (rep v.1))) * (T0 (rep z'.1) b * star (T0 (rep v'.1) b))‖) +
          (C_cmax ^ 2 * (H.lam ^ 2 / T.t)) * F0 a p_bit * (∑ b, F0 p_bit b) := by
          refine (Finset.sum_le_sum fun b _ => hpt_b b).trans_eq ?_
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]; congr 1; congr 1
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun z _ => ?_; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun z' _ => ?_; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun v _ => ?_; rw [Finset.sum_comm]
      _ ≤ (C_casc ^ 2 * (H.lam ^ 2 / T.t)) * (C_B ^ 3 * T.t ^ (-9 * Freedman.uPar) * C_row * Fa_B) +
          (C_cmax ^ 2 * (H.lam ^ 2 / T.t)) * Fa_B * C_row :=
          add_le_add (mul_le_mul_of_nonneg_left ham_sum (mul_nonneg (sq_nonneg _) (div_nonneg (sq_nonneg _) ht_pos.le)))
            (mul_le_mul (mul_le_mul_of_nonneg_left hFp_le (mul_nonneg (sq_nonneg _) (div_nonneg (sq_nonneg _) ht_pos.le))) (her.2.2.1 p_bit)
              (Finset.sum_nonneg fun _ _ => sq_nonneg _) (mul_nonneg (mul_nonneg (sq_nonneg _) (div_nonneg (sq_nonneg _) ht_pos.le)) hFa_nn))
      _ ≤ 4 * (C_casc + C_cmax) ^ 2 * C_B ^ 3 * T.t ^ (-9 * Freedman.uPar) * (H.lam ^ 2 / T.t) * C_row * Fa_B := by
          have hge : 1 ≤ C_B ^ 3 * T.t ^ (-9 * Freedman.uPar) := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hCB) (hge1_u 9 (by norm_num))
          have h1 : C_casc ^ 2 + C_cmax ^ 2 ≤ (C_casc + C_cmax) ^ 2 := by nlinarith
          have ht2_le : (C_cmax ^ 2 * (H.lam ^ 2 / T.t)) * Fa_B * C_row ≤
              C_cmax ^ 2 * (C_B ^ 3 * T.t ^ (-9 * Freedman.uPar) * (H.lam ^ 2 / T.t) * C_row * Fa_B) := by
            calc _ = (C_cmax ^ 2 * (H.lam ^ 2 / T.t) * C_row * Fa_B) * 1 := by ring
              _ ≤ (C_cmax ^ 2 * (H.lam ^ 2 / T.t) * C_row * Fa_B) * (C_B ^ 3 * T.t ^ (-9 * Freedman.uPar)) :=
                  mul_le_mul_of_nonneg_left hge (mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) (div_nonneg (sq_nonneg _) ht_pos.le)) hCrow_pos.le) hFa_nn)
              _ = _ := by ring
          have hsum_le : (C_casc ^ 2 * (H.lam ^ 2 / T.t)) * (C_B ^ 3 * T.t ^ (-9 * Freedman.uPar) * C_row * Fa_B) +
              (C_cmax ^ 2 * (H.lam ^ 2 / T.t)) * Fa_B * C_row ≤
              (C_casc + C_cmax) ^ 2 * C_B ^ 3 * T.t ^ (-9 * Freedman.uPar) * (H.lam ^ 2 / T.t) * C_row * Fa_B := by
            calc _ ≤ (C_casc ^ 2 * (H.lam ^ 2 / T.t)) * (C_B ^ 3 * T.t ^ (-9 * Freedman.uPar) * C_row * Fa_B) +
                  C_cmax ^ 2 * (C_B ^ 3 * T.t ^ (-9 * Freedman.uPar) * (H.lam ^ 2 / T.t) * C_row * Fa_B) := add_le_add le_rfl ht2_le
              _ = (C_casc ^ 2 + C_cmax ^ 2) * (C_B ^ 3 * T.t ^ (-9 * Freedman.uPar) * (H.lam ^ 2 / T.t) * C_row * Fa_B) := by ring
              _ ≤ (C_casc + C_cmax) ^ 2 * (C_B ^ 3 * T.t ^ (-9 * Freedman.uPar) * (H.lam ^ 2 / T.t) * C_row * Fa_B) :=
                  mul_le_mul_of_nonneg_right h1 (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg (by linarith) 3) (Real.rpow_nonneg ht_pos.le _)) (div_nonneg (sq_nonneg _) ht_pos.le)) hCrow_pos.le) hFa_nn)
              _ = _ := by ring
          have hnn : 0 ≤ (C_casc + C_cmax) ^ 2 * C_B ^ 3 * T.t ^ (-9 * Freedman.uPar) * (H.lam ^ 2 / T.t) * C_row * Fa_B :=
            mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) (pow_nonneg (by linarith) 3)) (Real.rpow_nonneg ht_pos.le _)) (div_nonneg (sq_nonneg _) ht_pos.le)) hCrow_pos.le) hFa_nn
          linarith

/-- Auxiliary builder for the rank-`Z` linear matrix `M0` in `step_L_casc_err_M0_R0`. -/
private lemma step_L_casc_err_M0_props {C_pre A_pass C_B C_casc C_cmax : ℝ}
    (_hC_pre : 1 ≤ C_pre) (hCB : 1 ≤ C_B) (hCc : 1 ≤ C_casc) (hCm : 1 ≤ C_cmax)
    {T : TileConfig P H s l} {st : TileExecState P H T}
    (_hpre : TilePrestateCond P H T A_pass C_pre st) (ht1 : T.t ≤ 1) (hlate : T.isLate = true)
    {x : Torus3D H.L} (hx_Q0 : x ∈ T.Q_0) {Z mk : Finset (Torus3D H.L)} {V_Z : Finset (PortIdx T)}
    {rep : Torus3D H.L → PortIdx T} {C_port : {z // z ∈ Z} → {z // z ∈ Z} → ℂ} {c_t : ℂ}
    (hxZ : x ∈ Z) (hZ_ball : ∀ z ∈ Z, ResetGeom.torusLinfDist H.L x z ≤ (T.B_cap + 1) * T.R0)
    (hZ_card : (Z.card : ℝ) ≤ C_B * T.t ^ (-3 * Freedman.uPar))
    (hrep_x : rep x = bitPortOf T x hx_Q0) (hrep_VZ : ∀ z ∈ Z, portSite T (rep z) = z ∧ rep z ∈ V_Z)
    (hCsym : ∀ z z' : {z // z ∈ Z}, C_port z' z = C_port z z')
    (hC_any : ∀ z z' : {z // z ∈ Z}, ‖C_port z z'‖ ≤ C_casc * (H.lam / Real.sqrt T.t))
    (hC_unm : ∀ z z' : {z // z ∈ Z}, (z.1 ∉ mk ∨ z'.1 ∉ mk) → ‖C_port z z'‖ ≤ C_casc)
    {P_e1 : Prop} (hC_pert : P_e1 → mk = {x} ∧ ‖C_port ⟨x, hxZ⟩ ⟨x, hxZ⟩ - c_t‖ ≤ C_casc * (Z.card : ℝ))
    (hct : ‖c_t‖ ≤ C_cmax * (H.lam / Real.sqrt T.t)) :
    let p_bit := bitPortOf T x hx_Q0
    let T0 := tilePortT T st
    let S_c : PortIdx T → PortIdx T → ℂ := fun a b =>
      ∑ z : {z // z ∈ Z}, ∑ z' : {z // z ∈ Z}, C_port z z' * T0 a (rep z.1) * T0 (rep z'.1) b
    let M0 : Matrix (PortIdx T) (PortIdx T) ℂ := fun p q =>
      (-2 * ∑ z : {z // z ∈ Z}, ∑ z' : {z // z ∈ Z}, if rep z.1 = p ∧ rep z'.1 = q then C_port z z' else 0) +
      (if p = p_bit ∧ q = p_bit then 2 * c_t else 0)
    M0ᵀ = M0 ∧
    (∀ a b, (T0 * M0 * T0) a b = -2 * S_c a b + 2 * c_t * T0 a p_bit * T0 p_bit b) ∧
    (∀ p q, M0 p q ≠ 0 → ResetGeom.torusLinfDist H.L x (portSite T p) ≤ (T.B_cap + 1) * T.R0 ∧
      ResetGeom.torusLinfDist H.L x (portSite T q) ≤ (T.B_cap + 1) * T.R0) ∧
    (P_e1 → TrialUpdates.RowSumLe M0 (4 * C_casc * C_B * T.t ^ (-3 * Freedman.uPar))) ∧
    TrialUpdates.RowSumLe M0 (2 * (C_casc + C_cmax) * C_B * T.t ^ (-3 * Freedman.uPar) * (H.lam / Real.sqrt T.t)) := by
  intro p_bit T0 S_c M0
  classical
  have ht_pos := T.t_pos; have hsqt := Real.sqrt_pos.mpr ht_pos
  have hlt_lam : T.t ^ Freedman.aPar < H.lam := of_decide_eq_true hlate
  have hlam_pos : 0 < H.lam := lt_trans (Real.rpow_pos_of_pos ht_pos _) hlt_lam
  have hge1_u : ∀ m : ℝ, 0 ≤ m → (1 : ℝ) ≤ T.t ^ (-m * Freedman.uPar) := fun m hm =>
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos ht_pos ht1 (by unfold Freedman.uPar; nlinarith)
  have hp_site : portSite T p_bit = x := portSite_bitPortOf T x hx_Q0
  have hrep_inj : Function.Injective (fun z : {z // z ∈ Z} => rep z.1) := fun u v h =>
    Subtype.ext (by have hs := congrArg (portSite T) h; dsimp only at hs; rwa [(hrep_VZ u.1 u.2).1, (hrep_VZ v.1 v.2).1] at hs)
  have hM0_sym : M0ᵀ = M0 := by
    ext p q; rw [Matrix.transpose_apply]; dsimp only [M0]
    have h1 : ∑ z : {z // z ∈ Z}, ∑ z' : {z // z ∈ Z}, (if rep z.1 = q ∧ rep z'.1 = p then C_port z z' else 0) =
        ∑ z : {z // z ∈ Z}, ∑ z' : {z // z ∈ Z}, (if rep z.1 = p ∧ rep z'.1 = q then C_port z z' else 0) := by
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun z' _ => ?_
      rw [hCsym z z']; by_cases h : rep z.1 = p ∧ rep z'.1 = q
      · rw [ite_eq_left ⟨h.2, h.1⟩, ite_eq_left h]
      · rw [ite_eq_right (fun h' => h ⟨h'.2, h'.1⟩), ite_eq_right h]
    have h2 : (if q = p_bit ∧ p = p_bit then 2 * c_t else 0) = if p = p_bit ∧ q = p_bit then 2 * c_t else 0 := by
      by_cases h : p = p_bit ∧ q = p_bit
      · rw [ite_eq_left ⟨h.2, h.1⟩, ite_eq_left h]
      · rw [ite_eq_right (fun h' => h ⟨h'.2, h'.1⟩), ite_eq_right h]
    rw [h1, h2]
  have hsum_pair : ∀ (p1 q1 : PortIdx T) (v : ℂ),
      (∑ p : PortIdx T, ∑ q : PortIdx T, if p = p1 ∧ q = q1 then v else 0) = v := fun p1 q1 v => by
    calc ∑ p : PortIdx T, ∑ q : PortIdx T, (if p = p1 ∧ q = q1 then v else 0)
        = ∑ p : PortIdx T, (if p = p1 then ∑ q : PortIdx T, (if q = q1 then v else 0) else 0) :=
          Finset.sum_congr rfl fun p _ => by by_cases hp : p = p1 <;> simp [hp]
      _ = v := by simp [Finset.sum_ite_eq']
  have hTMT : ∀ a b, (T0 * M0 * T0) a b = -2 * S_c a b + 2 * c_t * T0 a p_bit * T0 p_bit b := fun a b => by
    have h1 : (T0 * M0 * T0) a b = ∑ p, ∑ q, M0 p q * T0 a p * T0 q b := by
      simp only [Matrix.mul_apply, Finset.sum_mul]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    rw [h1]; dsimp only [M0, S_c]
    simp_rw [add_mul, Finset.sum_add_distrib]
    congr 1
    · simp_rw [Finset.mul_sum, Finset.sum_mul]
      have hsw : ∀ (f : PortIdx T → PortIdx T → {z // z ∈ Z} → {z // z ∈ Z} → ℂ),
          ∑ p, ∑ q, ∑ z, ∑ z', f p q z z' = ∑ z, ∑ z', ∑ p, ∑ q, f p q z z' := fun f => by
        calc ∑ p, ∑ q, ∑ z, ∑ z', f p q z z'
            = ∑ p, ∑ z, ∑ q, ∑ z', f p q z z' := Finset.sum_congr rfl fun p _ => Finset.sum_comm
          _ = ∑ z, ∑ p, ∑ q, ∑ z', f p q z z' := Finset.sum_comm
          _ = ∑ z, ∑ p, ∑ z', ∑ q, f p q z z' := Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun p _ => Finset.sum_comm
          _ = ∑ z, ∑ z', ∑ p, ∑ q, f p q z z' := Finset.sum_congr rfl fun z _ => Finset.sum_comm
      rw [hsw]; refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun z' _ => ?_
      have hi : ∀ p q, (-2 * if rep z.1 = p ∧ rep z'.1 = q then C_port z z' else 0) * T0 a p * T0 q b =
          if p = rep z.1 ∧ q = rep z'.1 then -2 * (C_port z z' * T0 a (rep z.1) * T0 (rep z'.1) b) else 0 := fun p q => by
        by_cases h : p = rep z.1 ∧ q = rep z'.1
        · rw [ite_eq_left h, ite_eq_left ⟨h.1.symm, h.2.symm⟩, h.1, h.2]; ring
        · rw [ite_eq_right h, ite_eq_right (fun h' => h ⟨h'.1.symm, h'.2.symm⟩)]; ring
      simp_rw [hi]; exact hsum_pair (rep z.1) (rep z'.1) _
    · have hi : ∀ p q, (if p = p_bit ∧ q = p_bit then 2 * c_t else 0) * T0 a p * T0 q b =
          if p = p_bit ∧ q = p_bit then 2 * c_t * T0 a p_bit * T0 p_bit b else 0 := fun p q => by
        by_cases h : p = p_bit ∧ q = p_bit
        · rw [ite_eq_left h, ite_eq_left h, h.1, h.2]
        · rw [ite_eq_right h, ite_eq_right h]; ring
      simp_rw [hi]; exact hsum_pair p_bit p_bit _
  have hM0_supp : ∀ p q, M0 p q ≠ 0 → ResetGeom.torusLinfDist H.L x (portSite T p) ≤ (T.B_cap + 1) * T.R0 ∧
      ResetGeom.torusLinfDist H.L x (portSite T q) ≤ (T.B_cap + 1) * T.R0 := fun p q hne => by
    by_contra h; dsimp only [M0] at hne; apply hne
    have h1 : ∀ z z' : {z // z ∈ Z}, ¬(rep z.1 = p ∧ rep z'.1 = q) := fun z z' heq =>
      h ⟨by rw [← heq.1, (hrep_VZ z.1 z.2).1]; exact hZ_ball z.1 z.2, by rw [← heq.2, (hrep_VZ z'.1 z'.2).1]; exact hZ_ball z'.1 z'.2⟩
    have h2 : ¬(p = p_bit ∧ q = p_bit) := fun heq =>
      h ⟨by rw [heq.1, hp_site]; exact hZ_ball x hxZ, by rw [heq.2, hp_site]; exact hZ_ball x hxZ⟩
    simp [h1, h2]
  have hM0_rc_e1 : P_e1 → TrialUpdates.RowSumLe M0 (4 * C_casc * C_B * T.t ^ (-3 * Freedman.uPar)) := fun hpe1 p => by
    obtain ⟨hmk, hcp_e1⟩ := hC_pert hpe1
    set x0 : {z // z ∈ Z} := ⟨x, hxZ⟩
    by_cases hp : ∃ z : {z // z ∈ Z}, rep z.1 = p
    · obtain ⟨z, rfl⟩ := hp
      have hsum_eq : ∀ q, M0 (rep z.1) q = ∑ z' : {z // z ∈ Z}, if rep z'.1 = q then
          (if z = x0 ∧ z' = x0 then -2 * (C_port x0 x0 - c_t) else -2 * C_port z z') else 0 := fun q => by
        dsimp only [M0]
        have h1 : ∑ z1 : {z // z ∈ Z}, ∑ z' : {z // z ∈ Z}, (if rep z1.1 = rep z.1 ∧ rep z'.1 = q then C_port z1 z' else 0) =
            ∑ z' : {z // z ∈ Z}, if rep z'.1 = q then C_port z z' else 0 := by
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ z)]
          have hrest : ∑ z1 ∈ Finset.univ.erase z, ∑ z' : {z // z ∈ Z}, (if rep z1.1 = rep z.1 ∧ rep z'.1 = q then C_port z1 z' else 0) = 0 :=
            Finset.sum_eq_zero fun z1 hz1 => Finset.sum_eq_zero fun z' _ =>
              ite_eq_right fun h => (Finset.mem_erase.mp hz1).1 (hrep_inj h.1)
          rw [hrest, add_zero]; exact Finset.sum_congr rfl fun z' _ => by simp
        rw [h1, Finset.mul_sum]
        by_cases hzx : z = x0
        · subst hzx
          have hpx : rep x0.1 = p_bit := hrep_x
          rw [hpx]; rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ x0),
            ← Finset.add_sum_erase Finset.univ (fun z' : {z // z ∈ Z} => if rep z'.1 = q then (if x0 = x0 ∧ z' = x0 then -2 * (C_port x0 x0 - c_t) else -2 * C_port x0 z') else 0) (Finset.mem_univ x0)]
          have htail : ∑ z' ∈ Finset.univ.erase x0, -2 * (if rep z'.1 = q then C_port x0 z' else 0) =
              ∑ z' ∈ Finset.univ.erase x0, if rep z'.1 = q then (if x0 = x0 ∧ z' = x0 then -2 * (C_port x0 x0 - c_t) else -2 * C_port x0 z') else 0 :=
            Finset.sum_congr rfl fun z' hz' => by
              have hne : z' ≠ x0 := (Finset.mem_erase.mp hz').1
              by_cases hq : rep z'.1 = q <;> simp [hq, hne]
          rw [htail, hpx]; by_cases hq : p_bit = q
          · subst hq; simp; ring
          · simp [hq, Ne.symm hq]
        · have hne_p : rep z.1 ≠ p_bit := fun h => hzx (hrep_inj (h.trans hrep_x.symm))
          rw [ite_eq_right (fun h => hne_p h.1), add_zero]
          refine Finset.sum_congr rfl fun z' _ => by by_cases hq : rep z'.1 = q <;> simp [hq, hzx]
      have htri : ∑ q, ‖M0 (rep z.1) q‖ ≤ ∑ z' : {z // z ∈ Z}, ‖if z = x0 ∧ z' = x0 then -2 * (C_port x0 x0 - c_t) else -2 * C_port z z'‖ := by
        calc ∑ q, ‖M0 (rep z.1) q‖
            ≤ ∑ q, ∑ z' : {z // z ∈ Z}, if rep z'.1 = q then ‖if z = x0 ∧ z' = x0 then -2 * (C_port x0 x0 - c_t) else -2 * C_port z z'‖ else 0 :=
              Finset.sum_le_sum fun q _ => by rw [hsum_eq q]; exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun z' _ => by split_ifs <;> simp)
          _ = _ := by rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun z' _ => by simp
      have hpt : ∀ z' : {z // z ∈ Z}, ‖if z = x0 ∧ z' = x0 then -2 * (C_port x0 x0 - c_t) else -2 * C_port z z'‖ ≤
          (if z = x0 ∧ z' = x0 then 2 * C_casc * (Z.card : ℝ) else 2 * C_casc) := fun z' => by
        split_ifs with h
        · rw [norm_mul, norm_neg, show ‖(2 : ℂ)‖ = 2 by norm_num]; linarith
        · rw [norm_mul, norm_neg, show ‖(2 : ℂ)‖ = 2 by norm_num]
          have hor : z.1 ∉ mk ∨ z'.1 ∉ mk := by rw [hmk, Finset.mem_singleton, Finset.mem_singleton]; by_contra hn; push Not at hn; exact h ⟨Subtype.ext hn.1, Subtype.ext hn.2⟩
          linarith [hC_unm z z' hor]
      have hsum2 : ∑ z' : {z // z ∈ Z}, (if z = x0 ∧ z' = x0 then 2 * C_casc * (Z.card : ℝ) else 2 * C_casc) ≤ 4 * C_casc * (Z.card : ℝ) := by
        have hle : ∀ z' : {z // z ∈ Z}, (if z = x0 ∧ z' = x0 then 2 * C_casc * (Z.card : ℝ) else 2 * C_casc) ≤
            (if z' = x0 then 2 * C_casc * (Z.card : ℝ) else 0) + 2 * C_casc := fun z' => by
          by_cases h1 : z = x0 ∧ z' = x0
          · rw [ite_eq_left h1, ite_eq_left h1.2]; linarith
          · rw [ite_eq_right h1]; split_ifs <;> linarith [mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (by linarith : 0 ≤ C_casc)) (Nat.cast_nonneg (α := ℝ) Z.card)]
        refine (Finset.sum_le_sum fun z' _ => hle z').trans ?_
        rw [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
        simp; ring_nf; exact le_rfl
      calc ∑ q, ‖M0 (rep z.1) q‖ ≤ 4 * C_casc * (Z.card : ℝ) := (htri.trans (Finset.sum_le_sum fun z' _ => hpt z')).trans hsum2
        _ ≤ 4 * C_casc * (C_B * T.t ^ (-3 * Freedman.uPar)) := mul_le_mul_of_nonneg_left hZ_card (mul_nonneg (by norm_num) (by linarith))
        _ = _ := by ring
    · have h0 : ∀ q, M0 p q = 0 := fun q => by
        dsimp only [M0]
        have h1 : ∀ z : {z // z ∈ Z}, rep z.1 ≠ p := fun z h => hp ⟨z, h⟩
        have h2 : p ≠ p_bit := fun h => hp ⟨x0, hrep_x.trans h.symm⟩
        simp [h1, h2]
      simp only [h0, norm_zero, Finset.sum_const_zero]
      exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (by linarith)) (Real.rpow_nonneg ht_pos.le _)
  have hM0_rc_all : TrialUpdates.RowSumLe M0 (2 * (C_casc + C_cmax) * C_B * T.t ^ (-3 * Freedman.uPar) * (H.lam / Real.sqrt T.t)) := fun p => by
    have htri : ∑ q, ‖M0 p q‖ ≤
        2 * (∑ z : {z // z ∈ Z}, ∑ z' : {z // z ∈ Z}, if rep z.1 = p then ‖C_port z z'‖ else 0) +
        (if p = p_bit then 2 * ‖c_t‖ else 0) := by
      have h1 : ∀ q, ‖M0 p q‖ ≤
          2 * (∑ z : {z // z ∈ Z}, ∑ z' : {z // z ∈ Z}, if rep z.1 = p ∧ rep z'.1 = q then ‖C_port z z'‖ else 0) +
          (if p = p_bit ∧ q = p_bit then 2 * ‖c_t‖ else 0) := fun q => by
        dsimp only [M0]; refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [norm_mul, norm_neg, show ‖(2 : ℂ)‖ = 2 by norm_num]
          exact mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun z _ => (norm_sum_le _ _).trans (Finset.sum_le_sum fun z' _ => by split_ifs <;> simp))) (by norm_num)
        · split_ifs; rw [norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num]; simp
      refine (Finset.sum_le_sum fun q _ => h1 q).trans_eq ?_
      rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      congr 1
      · congr 1; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun z _ => ?_; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun z' _ => ?_
        by_cases hz : rep z.1 = p
        · simp [hz]
        · simp [hz]
      · by_cases hp : p = p_bit
        · simp [hp]
        · simp [hp]
    have h1 : 2 * (∑ z : {z // z ∈ Z}, ∑ z' : {z // z ∈ Z}, if rep z.1 = p then ‖C_port z z'‖ else 0) ≤
        2 * C_casc * C_B * T.t ^ (-3 * Freedman.uPar) * (H.lam / Real.sqrt T.t) := by
      by_cases hp : ∃ z : {z // z ∈ Z}, rep z.1 = p
      · obtain ⟨z, rfl⟩ := hp
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ z)]
        have hrest : ∑ z1 ∈ Finset.univ.erase z, ∑ z' : {z // z ∈ Z}, (if rep z1.1 = rep z.1 then ‖C_port z1 z'‖ else 0) = 0 :=
          Finset.sum_eq_zero fun z1 hz1 => Finset.sum_eq_zero fun z' _ => ite_eq_right fun h => (Finset.mem_erase.mp hz1).1 (hrep_inj h)
        rw [hrest, add_zero]; simp only [↓reduceIte]
        calc 2 * ∑ z' : {z // z ∈ Z}, ‖C_port z z'‖
            ≤ 2 * ((Z.card : ℝ) * (C_casc * (H.lam / Real.sqrt T.t))) :=
              mul_le_mul_of_nonneg_left ((Finset.sum_le_sum fun z' _ => hC_any z z').trans_eq (by simp [nsmul_eq_mul])) (by norm_num)
          _ ≤ 2 * ((C_B * T.t ^ (-3 * Freedman.uPar)) * (C_casc * (H.lam / Real.sqrt T.t))) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hZ_card (mul_nonneg (by linarith) (div_nonneg hlam_pos.le hsqt.le))) (by norm_num)
          _ = _ := by ring
      · have h0 : ∀ z : {z // z ∈ Z}, rep z.1 ≠ p := fun z h => hp ⟨z, h⟩
        simp [h0]; exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (by linarith)) (Real.rpow_nonneg ht_pos.le _)) (div_nonneg hlam_pos.le hsqt.le)
    have h2 : (if p = p_bit then 2 * ‖c_t‖ else 0) ≤ 2 * C_cmax * C_B * T.t ^ (-3 * Freedman.uPar) * (H.lam / Real.sqrt T.t) := by
      have hge : 1 ≤ C_B * T.t ^ (-3 * Freedman.uPar) := one_le_mul_of_one_le_of_one_le hCB (hge1_u 3 (by norm_num))
      split_ifs
      · have hm := mul_le_mul_of_nonneg_left hct (by norm_num : (0 : ℝ) ≤ 2)
        have hm2 := mul_le_mul_of_nonneg_left hge (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (by linarith : 0 ≤ C_cmax)) (div_nonneg hlam_pos.le hsqt.le))
        linarith
      · exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (by linarith)) (Real.rpow_nonneg ht_pos.le _)) (div_nonneg hlam_pos.le hsqt.le)
    linarith
  exact ⟨hM0_sym, hTMT, hM0_supp, hM0_rc_e1, hM0_rc_all⟩

/-- Row-sum bound on `wR` when `a ∈ V_Z` (extracted from `step_L_casc_err_M0_R0`). -/
private lemma step_L_casc_err_R0_inVZ {C_pre A_pass C_B C_casc C_cmax : ℝ}
    (hC_pre : 1 ≤ C_pre) (hCB : 1 ≤ C_B) (hCc : 1 ≤ C_casc) (hCm : 1 ≤ C_cmax)
    {T : TileConfig P H s l} {st : TileExecState P H T}
    (hpre : TilePrestateCond P H T A_pass C_pre st) (ht1 : T.t ≤ 1) (hlam1 : H.lam ≤ 1) (hlate : T.isLate = true)
    {x : Torus3D H.L} (hx_Q0 : x ∈ T.Q_0) {Z : Finset (Torus3D H.L)} {rep : Torus3D H.L → PortIdx T}
    {C_port : {z // z ∈ Z} → {z // z ∈ Z} → ℂ} {c_t : ℂ} {D_xx : ℝ}
    (hxZ : x ∈ Z) (hZ_ball : ∀ z ∈ Z, ResetGeom.torusLinfDist H.L x z ≤ (T.B_cap + 1) * T.R0)
    (hZ_card : (Z.card : ℝ) ≤ C_B * T.t ^ (-3 * Freedman.uPar))
    (hC_any : ∀ z z' : {z // z ∈ Z}, ‖C_port z z'‖ ≤ C_casc * (H.lam / Real.sqrt T.t))
    (hct : ‖c_t‖ ≤ C_cmax * (H.lam / Real.sqrt T.t)) (hD_bd : |tilePortP T st (bitPortOf T x hx_Q0) ^ 2 / D_xx| ≤ 2)
    (wR : PortIdx T → PortIdx T → ℝ) (a : PortIdx T)
    (hR_eq : ∀ b,
      let p_bit := bitPortOf T x hx_Q0; let T0 := tilePortT T st; let F0 := TrialUpdates.entryF T0; let P0 := tilePortP T st
      let S_c := fun u v => ∑ z : {z // z ∈ Z}, ∑ z' : {z // z ∈ Z}, C_port z z' * T0 u (rep z.1) * T0 (rep z'.1) v
      wR a b = P0 a * P0 b * (
        2 * (star (T0 a b) * S_c a b).re -
        (if a = p_bit ∨ b = p_bit then 2 * (c_t * star (T0 a b) * T0 a p_bit * T0 p_bit b).re else 0) -
        (if 0 < tilePortMass2 T st b ∧ a ≠ p_bit ∧ b ≠ p_bit then (‖c_t‖ ^ 2 - P0 p_bit ^ 2 / D_xx) * F0 a p_bit * F0 p_bit b else 0))) :
    let T0 := tilePortT T st; let F0 := TrialUpdates.entryF T0
    let P_max := P.C_r / P.c_A
    let C_row : ℝ := 4 * (2 * P.C_A ^ 2 * (C_pre + P.C_r) / (P.q * P.c_r * P.c_A) + 2 * P.C_r ^ 2)
    let B_x := Finset.univ.filter fun p : PortIdx T => ResetGeom.torusLinfDist H.L x (portSite T p) ≤ (T.B_cap + 1) * T.R0
    ∑ b, |wR a b| ≤
      P_max ^ 2 * (4 * (C_casc + C_cmax) * C_pre * C_B ^ 2 * T.t ^ (-6 * Freedman.uPar) * C_row +
        (C_cmax ^ 2 + 2) * (H.lam ^ 2 / T.t) * C_pre ^ 2 * T.t * C_row) +
      P_max ^ 2 * (4 * (C_casc + C_cmax) * C_pre * C_B ^ 2 * T.t ^ (-6 * Freedman.uPar)) * ∑ p ∈ B_x, F0 a p := by
  intro T0 F0 P_max C_row B_x
  classical
  set p_bit := bitPortOf T x hx_Q0; set P0 := tilePortP T st
  let S_c : PortIdx T → PortIdx T → ℂ := fun u v =>
    ∑ z : {z // z ∈ Z}, ∑ z' : {z // z ∈ Z}, C_port z z' * T0 u (rep z.1) * T0 (rep z'.1) v
  have ht_pos := T.t_pos; have hsqt := Real.sqrt_pos.mpr ht_pos; have hC_pos : 0 < C_pre := by linarith
  have hCr := lt_of_lt_of_le P.hcr_pos P.hcr_le; have hPmax_pos : 0 < P_max := div_pos hCr P.hcA_pos
  have hCrow_pos : 0 < C_row := by have := P.hq0; have := P.hcr_pos; have := P.hcA_pos; positivity
  have hlam_pos : 0 < H.lam := lt_trans (Real.rpow_pos_of_pos ht_pos _) (of_decide_eq_true hlate)
  have hlam_sq_ge_t : 1 ≤ H.lam ^ 2 / T.t := by
    rw [one_le_div ht_pos]; exact (Real.rpow_le_rpow_of_exponent_ge ht_pos ht1 (by unfold Freedman.aPar; norm_num) |>.trans_eq' (Real.rpow_one T.t)).trans (tile_isLate_t_div_lamSq hlate).1
  have hge1_u : ∀ m : ℝ, 0 ≤ m → (1 : ℝ) ≤ T.t ^ (-m * Freedman.uPar) := fun m hm =>
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos ht_pos ht1 (by unfold Freedman.uPar; nlinarith)
  have her := tilePrestate_portT_entry_row_fourth hpre ht1
  have hT_pt : ∀ u v, ‖T0 u v‖ ≤ C_pre * Real.sqrt T.t := fun u v => by
    rw [← Real.sqrt_sq (norm_nonneg (T0 u v))]
    exact (Real.sqrt_le_sqrt (her.1 u v)).trans_eq (by rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hC_pos.le])
  have hp_Bx : p_bit ∈ B_x := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [portSite_bitPortOf T x hx_Q0]; exact hZ_ball x hxZ⟩
  set Fa_B := ∑ p ∈ B_x, F0 a p
  have hFa_nn : 0 ≤ Fa_B := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hFp_le : F0 a p_bit ≤ Fa_B := Finset.single_le_sum (f := fun p => F0 a p) (fun _ _ => sq_nonneg _) hp_Bx
  have hcs_row : ∀ u : PortIdx T, ∑ b, ‖T0 a b‖ * ‖T0 u b‖ ≤ C_row := fun u => by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun b => ‖T0 a b‖) (fun b => ‖T0 u b‖)
    exact le_of_sq_le_sq (hcs.trans (by rw [sq]; exact mul_le_mul (her.2.2.1 a) (her.2.2.1 u) (Finset.sum_nonneg fun _ _ => sq_nonneg _) hCrow_pos.le)) hCrow_pos.le
  have hCT_le : ∀ z z' : {z // z ∈ Z}, ∀ u v : PortIdx T, ‖C_port z z'‖ * ‖T0 u v‖ ≤ C_casc * C_pre := fun z z' u v => by
    calc ‖C_port z z'‖ * ‖T0 u v‖ ≤ (C_casc * (H.lam / Real.sqrt T.t)) * (C_pre * Real.sqrt T.t) :=
          mul_le_mul (hC_any z z') (hT_pt u v) (norm_nonneg _) (mul_nonneg (by linarith) (div_nonneg hlam_pos.le hsqt.le))
      _ = C_casc * C_pre * H.lam := by field_simp [hsqt.ne']
      _ ≤ C_casc * C_pre := (mul_le_mul_of_nonneg_left hlam1 (mul_nonneg (by linarith) hC_pos.le)).trans_eq (mul_one _)
  have hct_T : ‖c_t‖ * ‖T0 p_bit p_bit‖ ≤ C_cmax * C_pre := by
    calc ‖c_t‖ * ‖T0 p_bit p_bit‖ ≤ (C_cmax * (H.lam / Real.sqrt T.t)) * (C_pre * Real.sqrt T.t) :=
          mul_le_mul hct (hT_pt _ _) (norm_nonneg _) (mul_nonneg (by linarith) (div_nonneg hlam_pos.le hsqt.le))
      _ = C_cmax * C_pre * H.lam := by field_simp [hsqt.ne']
      _ ≤ C_cmax * C_pre := (mul_le_mul_of_nonneg_left hlam1 (mul_nonneg (by linarith) hC_pos.le)).trans_eq (mul_one _)
  have hct2_D : |‖c_t‖ ^ 2 - P0 p_bit ^ 2 / D_xx| ≤ (C_cmax ^ 2 + 2) * (H.lam ^ 2 / T.t) := by
    have h1 : ‖c_t‖ ^ 2 ≤ C_cmax ^ 2 * (H.lam ^ 2 / T.t) :=
      (pow_le_pow_left₀ (norm_nonneg _) hct 2).trans_eq (by rw [mul_pow, div_pow, Real.sq_sqrt ht_pos.le])
    have h2 : |‖c_t‖ ^ 2 - P0 p_bit ^ 2 / D_xx| ≤ ‖c_t‖ ^ 2 + 2 := (abs_sub _ _).trans (by rw [abs_of_nonneg (sq_nonneg _)]; linarith)
    nlinarith
  have hPP_le : ∀ b, P0 a * P0 b ≤ P_max ^ 2 := fun b => by
    rw [sq]; exact mul_le_mul (tilePrestate_portP_bounds hpre a).2.2.2.1 (tilePrestate_portP_bounds hpre b).2.2.2.1
      (tilePrestate_portP_bounds hpre b).2.2.1 hPmax_pos.le
  have hPP_nn : ∀ b, 0 ≤ P0 a * P0 b := fun b => mul_nonneg (tilePrestate_portP_bounds hpre a).2.2.1 (tilePrestate_portP_bounds hpre b).2.2.1
  have hent : ∀ b, |wR a b| ≤ P_max ^ 2 * (
      (∑ z : {z // z ∈ Z}, ∑ z' : {z // z ∈ Z}, 2 * (C_casc * C_pre) * (‖T0 a b‖ * ‖T0 (rep z'.1) b‖)) +
      (if a = p_bit then 2 * (C_cmax * C_pre) * F0 a b else if b = p_bit then 2 * (C_cmax * C_pre) * F0 a p_bit else 0) +
      ((C_cmax ^ 2 + 2) * (H.lam ^ 2 / T.t) * (C_pre ^ 2 * T.t) * F0 p_bit b)) := fun b => by
    rw [hR_eq b, abs_mul, abs_of_nonneg (hPP_nn b)]
    refine mul_le_mul (hPP_le b) ((abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add ?_ ?_)) ?_)) (abs_nonneg _) (sq_nonneg _)
    · rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      have hre_sum : |(star (T0 a b) * S_c a b).re| ≤
          ∑ z : {z // z ∈ Z}, ∑ z' : {z // z ∈ Z}, ‖star (T0 a b) * (C_port z z' * T0 a (rep z.1) * T0 (rep z'.1) b)‖ := by
        refine (Complex.abs_re_le_norm _).trans ?_
        dsimp only [S_c]; rw [Finset.mul_sum]; refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun z _ => ?_)
        rw [Finset.mul_sum]; exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun z' _ => le_rfl)
      refine (mul_le_mul_of_nonneg_left hre_sum (by norm_num : (0 : ℝ) ≤ 2)).trans ?_
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun z _ => ?_; rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun z' _ => ?_; rw [norm_mul, norm_mul, norm_mul, norm_star]
      calc 2 * (‖T0 a b‖ * (‖C_port z z'‖ * ‖T0 a (rep z.1)‖ * ‖T0 (rep z'.1) b‖))
          = 2 * ((‖C_port z z'‖ * ‖T0 a (rep z.1)‖) * (‖T0 a b‖ * ‖T0 (rep z'.1) b‖)) := by ring
        _ ≤ 2 * ((C_casc * C_pre) * (‖T0 a b‖ * ‖T0 (rep z'.1) b‖)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hCT_le z z' a (rep z.1)) (mul_nonneg (norm_nonneg _) (norm_nonneg _))) (by norm_num)
        _ = _ := by ring
    · by_cases hap : a = p_bit
      · rw [hap, ite_eq_left (Or.inl rfl), ite_eq_left rfl, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
        have hre_bd : |(c_t * star (T0 p_bit b) * T0 p_bit p_bit * T0 p_bit b).re| ≤ (C_cmax * C_pre) * F0 p_bit b := by
          refine (Complex.abs_re_le_norm _).trans ?_; rw [norm_mul, norm_mul, norm_mul, norm_star]
          have h1 : ‖c_t‖ * ‖T0 p_bit b‖ * ‖T0 p_bit p_bit‖ * ‖T0 p_bit b‖ = (‖c_t‖ * ‖T0 p_bit p_bit‖) * F0 p_bit b := by unfold F0 TrialUpdates.entryF; ring
          rw [h1]; exact mul_le_mul_of_nonneg_right hct_T (sq_nonneg _)
        exact (mul_le_mul_of_nonneg_left hre_bd (by norm_num : (0 : ℝ) ≤ 2)).trans_eq (by ring)
      · by_cases hbp : b = p_bit
        · rw [hbp, ite_eq_left (Or.inr rfl), ite_eq_right hap, ite_eq_left rfl, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
          have hre_bd : |(c_t * star (T0 a p_bit) * T0 a p_bit * T0 p_bit p_bit).re| ≤ (C_cmax * C_pre) * F0 a p_bit := by
            refine (Complex.abs_re_le_norm _).trans ?_; rw [norm_mul, norm_mul, norm_mul, norm_star]
            have h1 : ‖c_t‖ * ‖T0 a p_bit‖ * ‖T0 a p_bit‖ * ‖T0 p_bit p_bit‖ = (‖c_t‖ * ‖T0 p_bit p_bit‖) * F0 a p_bit := by unfold F0 TrialUpdates.entryF; ring
            rw [h1]; exact mul_le_mul_of_nonneg_right hct_T (sq_nonneg _)
          exact (mul_le_mul_of_nonneg_left hre_bd (by norm_num : (0 : ℝ) ≤ 2)).trans_eq (by ring)
        · rw [ite_eq_right (by tauto), ite_eq_right hap, ite_eq_right hbp, abs_zero]
    · split_ifs
      · rw [abs_mul, abs_mul, abs_of_nonneg (show 0 ≤ F0 a p_bit from sq_nonneg _), abs_of_nonneg (show 0 ≤ F0 p_bit b from sq_nonneg _)]
        exact mul_le_mul_of_nonneg_right (mul_le_mul hct2_D (her.1 a p_bit) (show 0 ≤ F0 a p_bit from sq_nonneg _)
          (mul_nonneg (add_nonneg (sq_nonneg _) (by norm_num)) (div_nonneg (sq_nonneg _) ht_pos.le))) (show 0 ≤ F0 p_bit b from sq_nonneg _)
      · rw [abs_zero]; exact mul_nonneg (mul_nonneg (mul_nonneg (add_nonneg (sq_nonneg _) (by norm_num)) (div_nonneg (sq_nonneg _) ht_pos.le)) (mul_nonneg (sq_nonneg _) ht_pos.le)) (sq_nonneg _)
  have hs1 : ∑ b, ∑ z : {z // z ∈ Z}, ∑ z' : {z // z ∈ Z}, 2 * (C_casc * C_pre) * (‖T0 a b‖ * ‖T0 (rep z'.1) b‖) ≤
      2 * C_casc * C_pre * C_B ^ 2 * T.t ^ (-6 * Freedman.uPar) * C_row := by
    rw [Finset.sum_comm]; trans ∑ z : {z // z ∈ Z}, ∑ z' : {z // z ∈ Z}, 2 * (C_casc * C_pre) * ∑ b, ‖T0 a b‖ * ‖T0 (rep z'.1) b‖
    · refine le_of_eq (Finset.sum_congr rfl fun z _ => ?_); rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun z' _ => (Finset.mul_sum _ _ _).symm
    · calc _ ≤ (Z.card : ℝ) ^ 2 * (2 * (C_casc * C_pre) * C_row) :=
            (Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun z' _ => mul_le_mul_of_nonneg_left (hcs_row (rep z'.1)) (mul_nonneg (by norm_num) (mul_nonneg (by linarith) hC_pos.le))).trans_eq (by simp [nsmul_eq_mul, sq]; ring)
        _ ≤ (C_B * T.t ^ (-3 * Freedman.uPar)) ^ 2 * (2 * (C_casc * C_pre) * C_row) :=
            mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hZ_card 2) (mul_nonneg (mul_nonneg (by norm_num) (mul_nonneg (by linarith) hC_pos.le)) hCrow_pos.le)
        _ = _ := by rw [mul_pow, ← Real.rpow_natCast (T.t ^ _) 2, ← Real.rpow_mul ht_pos.le]; push_cast; rw [show (-3 * Freedman.uPar : ℝ) * 2 = -6 * Freedman.uPar by ring]; ring
  have hs2 : ∑ b, (if a = p_bit then 2 * (C_cmax * C_pre) * F0 a b else if b = p_bit then 2 * (C_cmax * C_pre) * F0 a p_bit else 0) ≤
      2 * C_cmax * C_pre * C_B ^ 2 * T.t ^ (-6 * Freedman.uPar) * C_row + 2 * C_cmax * C_pre * Fa_B := by
    by_cases hap : a = p_bit
    · simp only [hap, ↓reduceIte, ← Finset.mul_sum]
      have hge : 1 ≤ C_B ^ 2 * T.t ^ (-6 * Freedman.uPar) := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hCB) (hge1_u 6 (by norm_num))
      have h1 := mul_le_mul_of_nonneg_left (her.2.2.1 p_bit) (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (mul_nonneg (by linarith : 0 ≤ C_cmax) hC_pos.le))
      have h2 := mul_le_mul_of_nonneg_left hge (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (by linarith : 0 ≤ C_cmax)) hC_pos.le) hCrow_pos.le)
      have h3 : 0 ≤ 2 * C_cmax * C_pre * Fa_B := mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (by linarith)) hC_pos.le) hFa_nn
      linarith
    · simp only [hap, ↓reduceIte, Finset.sum_ite_eq', Finset.mem_univ]
      have h1 := mul_le_mul_of_nonneg_left hFp_le (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (mul_nonneg (by linarith : 0 ≤ C_cmax) hC_pos.le))
      have h2 : 0 ≤ 2 * C_cmax * C_pre * C_B ^ 2 * T.t ^ (-6 * Freedman.uPar) * C_row :=
        mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (by linarith)) hC_pos.le) (sq_nonneg _)) (Real.rpow_nonneg ht_pos.le _)) hCrow_pos.le
      linarith
  have hs3 : ∑ b, (C_cmax ^ 2 + 2) * (H.lam ^ 2 / T.t) * (C_pre ^ 2 * T.t) * F0 p_bit b ≤
      (C_cmax ^ 2 + 2) * (H.lam ^ 2 / T.t) * C_pre ^ 2 * T.t * C_row := by
    rw [← Finset.mul_sum]
    exact (mul_le_mul_of_nonneg_left (her.2.2.1 p_bit) (mul_nonneg (mul_nonneg (add_nonneg (sq_nonneg _) (by norm_num)) (div_nonneg (sq_nonneg _) ht_pos.le)) (mul_nonneg (sq_nonneg _) ht_pos.le))).trans_eq (by ring)
  have htot : ∑ b, |wR a b| ≤ P_max ^ 2 * (
      (2 * C_casc * C_pre * C_B ^ 2 * T.t ^ (-6 * Freedman.uPar) * C_row) +
      (2 * C_cmax * C_pre * C_B ^ 2 * T.t ^ (-6 * Freedman.uPar) * C_row + 2 * C_cmax * C_pre * Fa_B) +
      ((C_cmax ^ 2 + 2) * (H.lam ^ 2 / T.t) * C_pre ^ 2 * T.t * C_row)) := by
    refine (Finset.sum_le_sum fun b _ => hent b).trans ?_
    rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib]
    exact mul_le_mul_of_nonneg_left (add_le_add (add_le_add hs1 hs2) hs3) (sq_nonneg _)
  have hge2 : 2 * C_cmax * C_pre ≤ 4 * (C_casc + C_cmax) * C_pre * C_B ^ 2 * T.t ^ (-6 * Freedman.uPar) := by
    have h1 : 1 ≤ C_B ^ 2 * T.t ^ (-6 * Freedman.uPar) := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hCB) (hge1_u 6 (by norm_num))
    have h2 : 2 * C_cmax * C_pre ≤ 4 * (C_casc + C_cmax) * C_pre := mul_le_mul_of_nonneg_right (by linarith) hC_pos.le
    linarith [mul_le_mul_of_nonneg_left h1 (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) (by linarith : 0 ≤ C_casc + C_cmax)) hC_pos.le)]
  have h1' := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hge2 hFa_nn) (sq_nonneg P_max)
  have h2' : 0 ≤ P_max ^ 2 * (2 * (C_casc + C_cmax) * C_pre * C_B ^ 2 * T.t ^ (-6 * Freedman.uPar) * C_row) :=
    mul_nonneg (sq_nonneg _) (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (by linarith)) hC_pos.le) (sq_nonneg _)) (Real.rpow_nonneg ht_pos.le _)) hCrow_pos.le)
  linarith

/-- Row-sum bound on `wR` over `b ∈ V_Z` when `a ∉ V_Z` (extracted from `step_L_casc_err_M0_R0`). -/
private lemma step_L_casc_err_R0_notVZ_V {C_pre A_pass C_B C_casc C_cmax : ℝ}
    (hC_pre : 1 ≤ C_pre) (hCB : 1 ≤ C_B) (hCc : 1 ≤ C_casc) (hCm : 1 ≤ C_cmax)
    {T : TileConfig P H s l} {st : TileExecState P H T}
    (hpre : TilePrestateCond P H T A_pass C_pre st) (ht1 : T.t ≤ 1) (hlam1 : H.lam ≤ 1) (hlate : T.isLate = true)
    {x : Torus3D H.L} (hx_Q0 : x ∈ T.Q_0) {Z : Finset (Torus3D H.L)} {V_Z : Finset (PortIdx T)}
    {rep : Torus3D H.L → PortIdx T} {C_port : {z // z ∈ Z} → {z // z ∈ Z} → ℂ} {c_t : ℂ} {D_xx : ℝ}
    (hxZ : x ∈ Z) (hZ_ball : ∀ z ∈ Z, ResetGeom.torusLinfDist H.L x z ≤ (T.B_cap + 1) * T.R0)
    (hZ_card : (Z.card : ℝ) ≤ C_B * T.t ^ (-3 * Freedman.uPar))
    (hVZ_card : (V_Z.card : ℝ) ≤ 2 * C_B * T.t ^ (-3 * Freedman.uPar))
    (hVZ_iff : ∀ u : PortIdx T, u ∈ V_Z ↔ portSite T u ∈ Z ∧ 0 < tilePortMass2 T st u)
    (hrep_x : rep x = bitPortOf T x hx_Q0) (hrep_VZ : ∀ z ∈ Z, portSite T (rep z) = z ∧ rep z ∈ V_Z)
    (hC_any : ∀ z z' : {z // z ∈ Z}, ‖C_port z z'‖ ≤ C_casc * (H.lam / Real.sqrt T.t))
    (hct : ‖c_t‖ ≤ C_cmax * (H.lam / Real.sqrt T.t)) (hD_bd : |tilePortP T st (bitPortOf T x hx_Q0) ^ 2 / D_xx| ≤ 2)
    (wR : PortIdx T → PortIdx T → ℝ) (a : PortIdx T)
    (hR_eq : ∀ b ∈ V_Z,
      let p_bit := bitPortOf T x hx_Q0; let T0 := tilePortT T st; let F0 := TrialUpdates.entryF T0; let P0 := tilePortP T st
      let S_c := fun u v => ∑ z : {z // z ∈ Z}, ∑ z' : {z // z ∈ Z}, C_port z z' * T0 u (rep z.1) * T0 (rep z'.1) v
      wR a b = P0 a * P0 b * (
        2 * (star (T0 a b) * S_c a b).re -
        (if b = p_bit then 2 * (c_t * star (T0 a b) * T0 a p_bit * T0 p_bit b).re else 0) -
        (if 0 < tilePortMass2 T st b ∧ b ≠ p_bit then (‖c_t‖ ^ 2 - P0 p_bit ^ 2 / D_xx) * F0 a p_bit * F0 p_bit b else 0))) :
    let T0 := tilePortT T st; let F0 := TrialUpdates.entryF T0
    let P_max := P.C_r / P.c_A
    let B_x := Finset.univ.filter fun p : PortIdx T => ResetGeom.torusLinfDist H.L x (portSite T p) ≤ (T.B_cap + 1) * T.R0
    ∑ b ∈ V_Z, |wR a b| ≤
      P_max ^ 2 * (4 * (C_casc + C_cmax) * C_pre * C_B ^ 2 * T.t ^ (-6 * Freedman.uPar) +
        (C_cmax ^ 2 + 2) * (H.lam ^ 2 / T.t) * (2 * C_B * C_pre ^ 2 * T.t ^ (1 - 3 * Freedman.uPar))) * ∑ p ∈ B_x, F0 a p := by
  intro T0 F0 P_max B_x
  classical
  set p_bit := bitPortOf T x hx_Q0; set P0 := tilePortP T st
  let S_c : PortIdx T → PortIdx T → ℂ := fun u v =>
    ∑ z : {z // z ∈ Z}, ∑ z' : {z // z ∈ Z}, C_port z z' * T0 u (rep z.1) * T0 (rep z'.1) v
  have ht_pos := T.t_pos; have hsqt := Real.sqrt_pos.mpr ht_pos; have hC_pos : 0 < C_pre := by linarith
  have hCr := lt_of_lt_of_le P.hcr_pos P.hcr_le; have hPmax_pos : 0 < P_max := div_pos hCr P.hcA_pos
  have hlam_pos : 0 < H.lam := lt_trans (Real.rpow_pos_of_pos ht_pos _) (of_decide_eq_true hlate)
  have hlam_sq_ge_t : 1 ≤ H.lam ^ 2 / T.t := by
    rw [one_le_div ht_pos]; exact (Real.rpow_le_rpow_of_exponent_ge ht_pos ht1 (by unfold Freedman.aPar; norm_num) |>.trans_eq' (Real.rpow_one T.t)).trans (tile_isLate_t_div_lamSq hlate).1
  have hge1_u : ∀ m : ℝ, 0 ≤ m → (1 : ℝ) ≤ T.t ^ (-m * Freedman.uPar) := fun m hm =>
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos ht_pos ht1 (by unfold Freedman.uPar; nlinarith)
  have her := tilePrestate_portT_entry_row_fourth hpre ht1
  have hT_pt : ∀ u v, ‖T0 u v‖ ≤ C_pre * Real.sqrt T.t := fun u v => by
    rw [← Real.sqrt_sq (norm_nonneg (T0 u v))]
    exact (Real.sqrt_le_sqrt (her.1 u v)).trans_eq (by rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hC_pos.le])
  have hp_VZ : p_bit ∈ V_Z := by rw [← hrep_x]; exact (hrep_VZ x hxZ).2
  have hp_Bx : p_bit ∈ B_x := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [portSite_bitPortOf T x hx_Q0]; exact hZ_ball x hxZ⟩
  have hVZ_Bx : ∀ u ∈ V_Z, u ∈ B_x := fun u hu => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hZ_ball _ ((hVZ_iff u).mp hu).1⟩
  have hrep_inj : Function.Injective (fun z : {z // z ∈ Z} => rep z.1) := fun u v h =>
    Subtype.ext (by have hs := congrArg (portSite T) h; dsimp only at hs; rwa [(hrep_VZ u.1 u.2).1, (hrep_VZ v.1 v.2).1] at hs)
  have hrep_sum : ∑ z : {z // z ∈ Z}, F0 a (rep z.1) ≤ ∑ p ∈ B_x, F0 a p := by
    rw [← Finset.sum_image (g := fun z : {z // z ∈ Z} => rep z.1) (fun u _ v _ h => hrep_inj h)]
    exact Finset.sum_le_sum_of_subset_of_nonneg (fun p hp => by obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp hp; exact hVZ_Bx _ (hrep_VZ z.1 z.2).2) (fun _ _ _ => sq_nonneg _)
  set Fa_B := ∑ p ∈ B_x, F0 a p
  have hFa_nn : 0 ≤ Fa_B := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hFp_le : F0 a p_bit ≤ Fa_B := Finset.single_le_sum (f := fun p => F0 a p) (fun _ _ => sq_nonneg _) hp_Bx
  have hCT_le : ∀ z z' : {z // z ∈ Z}, ∀ u v : PortIdx T, ‖C_port z z'‖ * ‖T0 u v‖ ≤ C_casc * C_pre := fun z z' u v => by
    calc ‖C_port z z'‖ * ‖T0 u v‖ ≤ (C_casc * (H.lam / Real.sqrt T.t)) * (C_pre * Real.sqrt T.t) :=
          mul_le_mul (hC_any z z') (hT_pt u v) (norm_nonneg _) (mul_nonneg (by linarith) (div_nonneg hlam_pos.le hsqt.le))
      _ = C_casc * C_pre * H.lam := by field_simp [hsqt.ne']
      _ ≤ C_casc * C_pre := (mul_le_mul_of_nonneg_left hlam1 (mul_nonneg (by linarith) hC_pos.le)).trans_eq (mul_one _)
  have hct_T : ‖c_t‖ * ‖T0 p_bit p_bit‖ ≤ C_cmax * C_pre := by
    calc ‖c_t‖ * ‖T0 p_bit p_bit‖ ≤ (C_cmax * (H.lam / Real.sqrt T.t)) * (C_pre * Real.sqrt T.t) :=
          mul_le_mul hct (hT_pt _ _) (norm_nonneg _) (mul_nonneg (by linarith) (div_nonneg hlam_pos.le hsqt.le))
      _ = C_cmax * C_pre * H.lam := by field_simp [hsqt.ne']
      _ ≤ C_cmax * C_pre := (mul_le_mul_of_nonneg_left hlam1 (mul_nonneg (by linarith) hC_pos.le)).trans_eq (mul_one _)
  have hct2_D : |‖c_t‖ ^ 2 - P0 p_bit ^ 2 / D_xx| ≤ (C_cmax ^ 2 + 2) * (H.lam ^ 2 / T.t) := by
    have h1 : ‖c_t‖ ^ 2 ≤ C_cmax ^ 2 * (H.lam ^ 2 / T.t) :=
      (pow_le_pow_left₀ (norm_nonneg _) hct 2).trans_eq (by rw [mul_pow, div_pow, Real.sq_sqrt ht_pos.le])
    have h2 : |‖c_t‖ ^ 2 - P0 p_bit ^ 2 / D_xx| ≤ ‖c_t‖ ^ 2 + 2 := (abs_sub _ _).trans (by rw [abs_of_nonneg (sq_nonneg _)]; linarith)
    nlinarith
  have hPP_le : ∀ b, P0 a * P0 b ≤ P_max ^ 2 := fun b => by
    rw [sq]; exact mul_le_mul (tilePrestate_portP_bounds hpre a).2.2.2.1 (tilePrestate_portP_bounds hpre b).2.2.2.1
      (tilePrestate_portP_bounds hpre b).2.2.1 hPmax_pos.le
  have hPP_nn : ∀ b, 0 ≤ P0 a * P0 b := fun b => mul_nonneg (tilePrestate_portP_bounds hpre a).2.2.1 (tilePrestate_portP_bounds hpre b).2.2.1
  have hent : ∀ b ∈ V_Z, |wR a b| ≤ P_max ^ 2 * (
      (∑ z : {z // z ∈ Z}, ∑ z' : {z // z ∈ Z}, (C_casc * C_pre) * (F0 a b + F0 a (rep z.1))) +
      (if b = p_bit then 2 * (C_cmax * C_pre) * F0 a p_bit else 0) +
      ((C_cmax ^ 2 + 2) * (H.lam ^ 2 / T.t) * (C_pre ^ 2 * T.t) * F0 a p_bit)) := fun b hbV => by
    rw [hR_eq b hbV, abs_mul, abs_of_nonneg (hPP_nn b)]
    refine mul_le_mul (hPP_le b) ((abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add ?_ ?_)) ?_)) (abs_nonneg _) (sq_nonneg _)
    · rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      have hre_sum : |(star (T0 a b) * S_c a b).re| ≤
          ∑ z : {z // z ∈ Z}, ∑ z' : {z // z ∈ Z}, ‖star (T0 a b) * (C_port z z' * T0 a (rep z.1) * T0 (rep z'.1) b)‖ := by
        refine (Complex.abs_re_le_norm _).trans ?_
        dsimp only [S_c]; rw [Finset.mul_sum]; refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun z _ => ?_)
        rw [Finset.mul_sum]; exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun z' _ => le_rfl)
      refine (mul_le_mul_of_nonneg_left hre_sum (by norm_num : (0 : ℝ) ≤ 2)).trans ?_
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun z _ => ?_; rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun z' _ => ?_; rw [norm_mul, norm_mul, norm_mul, norm_star]
      have ham : 2 * (‖T0 a b‖ * ‖T0 a (rep z.1)‖) ≤ F0 a b + F0 a (rep z.1) := by unfold F0 TrialUpdates.entryF; nlinarith [sq_nonneg (‖T0 a b‖ - ‖T0 a (rep z.1)‖)]
      calc 2 * (‖T0 a b‖ * (‖C_port z z'‖ * ‖T0 a (rep z.1)‖ * ‖T0 (rep z'.1) b‖))
          = (‖C_port z z'‖ * ‖T0 (rep z'.1) b‖) * (2 * (‖T0 a b‖ * ‖T0 a (rep z.1)‖)) := by ring
        _ ≤ (C_casc * C_pre) * (F0 a b + F0 a (rep z.1)) :=
            mul_le_mul (hCT_le z z' (rep z'.1) b) ham (mul_nonneg (by norm_num) (mul_nonneg (norm_nonneg _) (norm_nonneg _))) (mul_nonneg (by linarith) hC_pos.le)
    · split_ifs with hbp
      · rw [hbp, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
        have hre_bd : |(c_t * star (T0 a p_bit) * T0 a p_bit * T0 p_bit p_bit).re| ≤ (C_cmax * C_pre) * F0 a p_bit := by
          refine (Complex.abs_re_le_norm _).trans ?_; rw [norm_mul, norm_mul, norm_mul, norm_star]
          have h1 : ‖c_t‖ * ‖T0 a p_bit‖ * ‖T0 a p_bit‖ * ‖T0 p_bit p_bit‖ = (‖c_t‖ * ‖T0 p_bit p_bit‖) * F0 a p_bit := by unfold F0 TrialUpdates.entryF; ring
          rw [h1]; exact mul_le_mul_of_nonneg_right hct_T (sq_nonneg _)
        exact (mul_le_mul_of_nonneg_left hre_bd (by norm_num : (0 : ℝ) ≤ 2)).trans_eq (by ring)
      · rw [abs_zero]
    · split_ifs
      · rw [abs_mul, abs_mul, abs_of_nonneg (show 0 ≤ F0 a p_bit from sq_nonneg _), abs_of_nonneg (show 0 ≤ F0 p_bit b from sq_nonneg _), mul_assoc]
        exact (mul_le_mul hct2_D (mul_le_mul_of_nonneg_left (show F0 p_bit b ≤ C_pre ^ 2 * T.t from her.1 p_bit b) (show 0 ≤ F0 a p_bit from sq_nonneg _))
          (mul_nonneg (show 0 ≤ F0 a p_bit from sq_nonneg _) (show 0 ≤ F0 p_bit b from sq_nonneg _))
          (mul_nonneg (add_nonneg (sq_nonneg _) (by norm_num)) (div_nonneg (sq_nonneg _) ht_pos.le))).trans_eq (by ring)
      · rw [abs_zero]; exact mul_nonneg (mul_nonneg (mul_nonneg (add_nonneg (sq_nonneg _) (by norm_num)) (div_nonneg (sq_nonneg _) ht_pos.le)) (mul_nonneg (sq_nonneg _) ht_pos.le)) (sq_nonneg _)
  have hZ2 : (Z.card : ℝ) ^ 2 ≤ C_B ^ 2 * T.t ^ (-6 * Freedman.uPar) := by
    calc _ ≤ (C_B * T.t ^ (-3 * Freedman.uPar)) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hZ_card 2
      _ = _ := by rw [mul_pow, ← Real.rpow_natCast (T.t ^ _) 2, ← Real.rpow_mul ht_pos.le]; congr 2; push_cast; ring
  have hVZ : (V_Z.card : ℝ) * (Z.card : ℝ) ≤ 2 * C_B ^ 2 * T.t ^ (-6 * Freedman.uPar) := by
    calc _ ≤ (2 * C_B * T.t ^ (-3 * Freedman.uPar)) * (C_B * T.t ^ (-3 * Freedman.uPar)) :=
          mul_le_mul hVZ_card hZ_card (Nat.cast_nonneg _) (mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (Real.rpow_nonneg ht_pos.le _))
      _ = 2 * C_B ^ 2 * (T.t ^ (-3 * Freedman.uPar) * T.t ^ (-3 * Freedman.uPar)) := by ring
      _ = _ := by rw [← Real.rpow_add ht_pos]; congr 2; ring
  have hs1 : ∑ b ∈ V_Z, ∑ z : {z // z ∈ Z}, ∑ z' : {z // z ∈ Z}, (C_casc * C_pre) * (F0 a b + F0 a (rep z.1)) ≤
      3 * C_casc * C_pre * C_B ^ 2 * T.t ^ (-6 * Freedman.uPar) * Fa_B := by
    have h1 : ∀ b : PortIdx T, ∑ z : {z // z ∈ Z}, ∑ z' : {z // z ∈ Z}, (C_casc * C_pre) * (F0 a b + F0 a (rep z.1)) =
        (C_casc * C_pre) * ((Z.card : ℝ) ^ 2 * F0 a b + (Z.card : ℝ) * ∑ z : {z // z ∈ Z}, F0 a (rep z.1)) := fun b => by
      simp_rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul, mul_add, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul, ← Finset.mul_sum]; ring
    have heq : ∑ b ∈ V_Z, ∑ z : {z // z ∈ Z}, ∑ z' : {z // z ∈ Z}, (C_casc * C_pre) * (F0 a b + F0 a (rep z.1)) =
        (C_casc * C_pre) * ((Z.card : ℝ) ^ 2 * ∑ b ∈ V_Z, F0 a b + (V_Z.card : ℝ) * (Z.card : ℝ) * ∑ z : {z // z ∈ Z}, F0 a (rep z.1)) := by
      simp_rw [h1, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]; ring
    rw [heq]
    have h1a : ∑ b ∈ V_Z, F0 a b ≤ Fa_B := Finset.sum_le_sum_of_subset_of_nonneg (fun b hb => hVZ_Bx b hb) (fun _ _ _ => sq_nonneg _)
    have hm1 := mul_le_mul hZ2 h1a (Finset.sum_nonneg fun _ _ => sq_nonneg _) (mul_nonneg (sq_nonneg _) (Real.rpow_nonneg ht_pos.le _))
    have hm2 := mul_le_mul hVZ hrep_sum (Finset.sum_nonneg fun _ _ => sq_nonneg _) (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (Real.rpow_nonneg ht_pos.le _))
    exact (mul_le_mul_of_nonneg_left (add_le_add hm1 hm2) (mul_nonneg (by linarith) hC_pos.le)).trans_eq (by ring)
  have hs2 : ∑ b ∈ V_Z, (if b = p_bit then 2 * (C_cmax * C_pre) * F0 a p_bit else 0) ≤
      2 * C_cmax * C_pre * C_B ^ 2 * T.t ^ (-6 * Freedman.uPar) * Fa_B := by
    rw [Finset.sum_ite_eq', ite_eq_left hp_VZ]
    have hge : 1 ≤ C_B ^ 2 * T.t ^ (-6 * Freedman.uPar) := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hCB) (hge1_u 6 (by norm_num))
    have hm := mul_le_mul_of_nonneg_left (mul_le_mul hge hFp_le (sq_nonneg _) (mul_nonneg (sq_nonneg _) (Real.rpow_nonneg ht_pos.le _)))
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (mul_nonneg (by linarith : 0 ≤ C_cmax) hC_pos.le))
    linarith
  have hs3 : ∑ _b ∈ V_Z, (C_cmax ^ 2 + 2) * (H.lam ^ 2 / T.t) * (C_pre ^ 2 * T.t) * F0 a p_bit ≤
      (C_cmax ^ 2 + 2) * (H.lam ^ 2 / T.t) * (2 * C_B * C_pre ^ 2 * T.t ^ (1 - 3 * Freedman.uPar)) * Fa_B := by
    rw [Finset.sum_const, nsmul_eq_mul]
    have hmul_t : T.t ^ (-3 * Freedman.uPar) * T.t = T.t ^ (1 - 3 * Freedman.uPar) := by
      conv_lhs => rhs; rw [← Real.rpow_one T.t]
      rw [← Real.rpow_add ht_pos]; congr 1; ring
    have hK_nn : 0 ≤ (C_cmax ^ 2 + 2) * (H.lam ^ 2 / T.t) * (C_pre ^ 2 * T.t) :=
      mul_nonneg (mul_nonneg (add_nonneg (sq_nonneg C_cmax) (by norm_num)) (div_nonneg (sq_nonneg H.lam) ht_pos.le)) (mul_nonneg (sq_nonneg C_pre) ht_pos.le)
    have h1 := mul_le_mul hVZ_card (mul_le_mul_of_nonneg_left hFp_le hK_nn)
      (mul_nonneg hK_nn (show 0 ≤ F0 a p_bit from sq_nonneg _))
      (mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (Real.rpow_nonneg ht_pos.le _))
    exact h1.trans_eq (by rw [← hmul_t]; ring)
  refine (Finset.sum_le_sum fun b hb => hent b hb).trans ?_
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib]
  refine (mul_le_mul_of_nonneg_left (add_le_add (add_le_add hs1 hs2) hs3) (sq_nonneg P_max)).trans ?_
  have hnn1 : 0 ≤ (C_casc + 2 * C_cmax) * C_pre * C_B ^ 2 * T.t ^ (-6 * Freedman.uPar) * Fa_B :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by linarith) hC_pos.le) (sq_nonneg _)) (Real.rpow_nonneg ht_pos.le _)) hFa_nn
  have hm := mul_le_mul_of_nonneg_left (by linarith :
    3 * C_casc * C_pre * C_B ^ 2 * T.t ^ (-6 * Freedman.uPar) * Fa_B +
    2 * C_cmax * C_pre * C_B ^ 2 * T.t ^ (-6 * Freedman.uPar) * Fa_B +
    (C_cmax ^ 2 + 2) * (H.lam ^ 2 / T.t) * (2 * C_B * C_pre ^ 2 * T.t ^ (1 - 3 * Freedman.uPar)) * Fa_B ≤
    (4 * (C_casc + C_cmax) * C_pre * C_B ^ 2 * T.t ^ (-6 * Freedman.uPar) +
      (C_cmax ^ 2 + 2) * (H.lam ^ 2 / T.t) * (2 * C_B * C_pre ^ 2 * T.t ^ (1 - 3 * Freedman.uPar))) * Fa_B) (sq_nonneg P_max)
  exact hm.trans_eq (by ring)

/-- Row-sum bound on `wR` over `b ∉ V_Z` when `a ∉ V_Z` (extracted from `step_L_casc_err_M0_R0`). -/
private lemma step_L_casc_err_R0_notVZ_S {C_pre A_pass C_B C_casc C_cmax : ℝ}
    (hC_pre : 1 ≤ C_pre) (hCB : 1 ≤ C_B) (hCc : 1 ≤ C_casc) (hCm : 1 ≤ C_cmax)
    {T : TileConfig P H s l} {st : TileExecState P H T}
    (hpre : TilePrestateCond P H T A_pass C_pre st) (ht1 : T.t ≤ 1) (hlate : T.isLate = true)
    {x : Torus3D H.L} (hx_Q0 : x ∈ T.Q_0) {Z mk : Finset (Torus3D H.L)} {V_Z : Finset (PortIdx T)}
    {rep : Torus3D H.L → PortIdx T} {C_port : {z // z ∈ Z} → {z // z ∈ Z} → ℂ} {c_t : ℂ} {D_xx : ℝ}
    (hxZ : x ∈ Z) (hZ_ball : ∀ z ∈ Z, ResetGeom.torusLinfDist H.L x z ≤ (T.B_cap + 1) * T.R0)
    (hZ_card : (Z.card : ℝ) ≤ C_B * T.t ^ (-3 * Freedman.uPar))
    (hVZ_card : (V_Z.card : ℝ) ≤ 2 * C_B * T.t ^ (-3 * Freedman.uPar))
    (hVZ_iff : ∀ u : PortIdx T, u ∈ V_Z ↔ portSite T u ∈ Z ∧ 0 < tilePortMass2 T st u)
    (hrep_x : rep x = bitPortOf T x hx_Q0) (hrep_VZ : ∀ z ∈ Z, portSite T (rep z) = z ∧ rep z ∈ V_Z)
    (hC_any : ∀ z z' : {z // z ∈ Z}, ‖C_port z z'‖ ≤ C_casc * (H.lam / Real.sqrt T.t))
    (hC_unm : ∀ z z' : {z // z ∈ Z}, (z.1 ∉ mk ∨ z'.1 ∉ mk) → ‖C_port z z'‖ ≤ C_casc)
    {P_e1 : Prop} (hC_pert : P_e1 → mk = {x} ∧ ‖C_port ⟨x, hxZ⟩ ⟨x, hxZ⟩ - c_t‖ ≤ C_casc * (Z.card : ℝ))
    (hD_inv_bd :
      let w0 : PortIdx T → PortIdx T → ℝ := fun a b => tilePortP T st a * tilePortP T st b * TrialUpdates.entryF (tilePortT T st) a b
      let MD : Matrix {v // v ∈ V_Z} {v // v ∈ V_Z} ℝ := fun u v => TrialUpdates.graphLaplacian w0 u.1 v.1
      let P_min := Real.sqrt (min P.q P.w) * (P.c_r / P.C_A)
      ∀ a b : {v // v ∈ V_Z}, |MD⁻¹ a b| ≤ 4 / P_min ^ 2)
    (hct : ‖c_t‖ ≤ C_cmax * (H.lam / Real.sqrt T.t)) (hD_bd : |tilePortP T st (bitPortOf T x hx_Q0) ^ 2 / D_xx| ≤ 2)
    (wR : PortIdx T → PortIdx T → ℝ) (a : PortIdx T) (Q_bd : ℝ)
    (hQcase :
      let C_row : ℝ := 4 * (2 * P.C_A ^ 2 * (C_pre + P.C_r) / (P.q * P.c_r * P.c_A) + 2 * P.C_r ^ 2)
      (P_e1 ∧ Q_bd = 4 * (C_casc + C_cmax) ^ 2 * C_B ^ 3 * T.t ^ (-9 * Freedman.uPar) * (H.lam / Real.sqrt T.t) * C_row) ∨
      (Q_bd = 4 * (C_casc + C_cmax) ^ 2 * C_B ^ 3 * T.t ^ (-9 * Freedman.uPar) * (H.lam ^ 2 / T.t) * C_row))
    (hR_surv : ∀ b, b ∉ V_Z →
      let p_bit := bitPortOf T x hx_Q0; let T0 := tilePortT T st; let F0 := TrialUpdates.entryF T0; let P0 := tilePortP T st
      let w0 := fun u v => P0 u * P0 v * F0 u v
      let MD : Matrix {v // v ∈ V_Z} {v // v ∈ V_Z} ℝ := fun u v => TrialUpdates.graphLaplacian w0 u.1 v.1
      let S_c := fun u v => ∑ z : {z // z ∈ Z}, ∑ z' : {z // z ∈ Z}, C_port z z' * T0 u (rep z.1) * T0 (rep z'.1) v
      wR a b = if 0 < tilePortMass2 T st b then
        P0 a * P0 b * (‖S_c a b‖ ^ 2 - ‖c_t‖ ^ 2 * F0 a p_bit * F0 p_bit b) +
        (P0 a * P0 b * (P0 p_bit ^ 2 / D_xx) * F0 a p_bit * F0 p_bit b -
          ∑ u : {v // v ∈ V_Z}, ∑ v : {v // v ∈ V_Z}, w0 a u.1 * MD⁻¹ u v * w0 v.1 b) else 0) :
    let T0 := tilePortT T st; let F0 := TrialUpdates.entryF T0
    let P_max := P.C_r / P.c_A; let P_min := Real.sqrt (min P.q P.w) * (P.c_r / P.C_A)
    let C_row : ℝ := 4 * (2 * P.C_A ^ 2 * (C_pre + P.C_r) / (P.q * P.c_r * P.c_A) + 2 * P.C_r ^ 2)
    let B_x := Finset.univ.filter fun p : PortIdx T => ResetGeom.torusLinfDist H.L x (portSite T p) ≤ (T.B_cap + 1) * T.R0
    ∑ b ∈ Finset.univ.filter (fun b => ¬ b ∈ V_Z), |wR a b| ≤
      (P_max ^ 2 * Q_bd + (2 * P_max ^ 2 + 8 * P_max ^ 4 / P_min ^ 2) * C_B * T.t ^ (-3 * Freedman.uPar) * C_row) * ∑ p ∈ B_x, F0 a p := by
  intro T0 F0 P_max P_min C_row B_x
  classical
  set p_bit := bitPortOf T x hx_Q0; set P0 := tilePortP T st
  let w0 : PortIdx T → PortIdx T → ℝ := fun u v => P0 u * P0 v * F0 u v
  let MD : Matrix {v // v ∈ V_Z} {v // v ∈ V_Z} ℝ := fun u v => TrialUpdates.graphLaplacian w0 u.1 v.1
  let S_c : PortIdx T → PortIdx T → ℂ := fun u v =>
    ∑ z : {z // z ∈ Z}, ∑ z' : {z // z ∈ Z}, C_port z z' * T0 u (rep z.1) * T0 (rep z'.1) v
  have ht_pos := T.t_pos
  have hCr := lt_of_lt_of_le P.hcr_pos P.hcr_le; have hPmax_pos : 0 < P_max := div_pos hCr P.hcA_pos
  have hCrow_pos : 0 < C_row := by have := P.hq0; have := P.hcr_pos; have := P.hcA_pos; positivity
  have hge1_u : (1 : ℝ) ≤ T.t ^ (-3 * Freedman.uPar) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos ht_pos ht1 (by unfold Freedman.uPar; norm_num)
  have her := tilePrestate_portT_entry_row_fourth hpre ht1
  have hp_Bx : p_bit ∈ B_x := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [portSite_bitPortOf T x hx_Q0]; exact hZ_ball x hxZ⟩
  have hVZ_Bx : ∀ u ∈ V_Z, u ∈ B_x := fun u hu => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hZ_ball _ ((hVZ_iff u).mp hu).1⟩
  have hrep_inj : Function.Injective (fun z : {z // z ∈ Z} => rep z.1) := fun u v h =>
    Subtype.ext (by have hs := congrArg (portSite T) h; dsimp only at hs; rwa [(hrep_VZ u.1 u.2).1, (hrep_VZ v.1 v.2).1] at hs)
  have hrep_sum : ∑ z : {z // z ∈ Z}, F0 a (rep z.1) ≤ ∑ p ∈ B_x, F0 a p := by
    rw [← Finset.sum_image (g := fun z : {z // z ∈ Z} => rep z.1) (fun u _ v _ h => hrep_inj h)]
    exact Finset.sum_le_sum_of_subset_of_nonneg (fun p hp => by obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp hp; exact hVZ_Bx _ (hrep_VZ z.1 z.2).2) (fun _ _ _ => sq_nonneg _)
  have hVZ_sum : ∑ u : {v // v ∈ V_Z}, F0 a u.1 ≤ ∑ p ∈ B_x, F0 a p := by
    rw [Finset.sum_coe_sort V_Z (fun p => F0 a p)]
    exact Finset.sum_le_sum_of_subset_of_nonneg (fun p hp => hVZ_Bx p hp) (fun _ _ _ => sq_nonneg _)
  set Fa_B := ∑ p ∈ B_x, F0 a p
  have hFa_nn : 0 ≤ Fa_B := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hFp_le : F0 a p_bit ≤ Fa_B := Finset.single_le_sum (f := fun p => F0 a p) (fun _ _ => sq_nonneg _) hp_Bx
  have hPP_le : ∀ u v, P0 u * P0 v ≤ P_max ^ 2 := fun u v => by
    rw [sq]; exact mul_le_mul (tilePrestate_portP_bounds hpre u).2.2.2.1 (tilePrestate_portP_bounds hpre v).2.2.2.1
      (tilePrestate_portP_bounds hpre v).2.2.1 hPmax_pos.le
  have hPP_nn : ∀ u v, 0 ≤ P0 u * P0 v := fun u v => mul_nonneg (tilePrestate_portP_bounds hpre u).2.2.1 (tilePrestate_portP_bounds hpre v).2.2.1
  have hsch_sum : ∑ b, |P0 a * P0 b * (P0 p_bit ^ 2 / D_xx) * F0 a p_bit * F0 p_bit b -
      ∑ u : {v // v ∈ V_Z}, ∑ v : {v // v ∈ V_Z}, w0 a u.1 * MD⁻¹ u v * w0 v.1 b| ≤
      (2 * P_max ^ 2 + 8 * P_max ^ 4 / P_min ^ 2) * C_B * T.t ^ (-3 * Freedman.uPar) * C_row * Fa_B := by
    have h1 : ∀ b, |P0 a * P0 b * (P0 p_bit ^ 2 / D_xx) * F0 a p_bit * F0 p_bit b -
        ∑ u : {v // v ∈ V_Z}, ∑ v : {v // v ∈ V_Z}, w0 a u.1 * MD⁻¹ u v * w0 v.1 b| ≤
        2 * P_max ^ 2 * F0 a p_bit * F0 p_bit b +
        ∑ u : {v // v ∈ V_Z}, ∑ v : {v // v ∈ V_Z}, (4 * P_max ^ 4 / P_min ^ 2) * F0 a u.1 * F0 v.1 b := fun b => by
      refine (abs_sub _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul, abs_mul, abs_mul, abs_mul,
          abs_of_nonneg (tilePrestate_portP_bounds hpre a).2.2.1, abs_of_nonneg (tilePrestate_portP_bounds hpre b).2.2.1,
          abs_of_nonneg (show 0 ≤ F0 a p_bit from sq_nonneg _), abs_of_nonneg (show 0 ≤ F0 p_bit b from sq_nonneg _)]
        exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul (hPP_le a b) hD_bd (abs_nonneg _) (sq_nonneg _)) (show 0 ≤ F0 a p_bit from sq_nonneg _)) (show 0 ≤ F0 p_bit b from sq_nonneg _)).trans_eq (by ring)
      · refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun u _ =>
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun v _ => ?_))
        dsimp only [w0]; rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_mul, abs_mul,
          abs_of_nonneg (tilePrestate_portP_bounds hpre a).2.2.1, abs_of_nonneg (tilePrestate_portP_bounds hpre u.1).2.2.1,
          abs_of_nonneg (show 0 ≤ F0 a u.1 from sq_nonneg _),
          abs_of_nonneg (tilePrestate_portP_bounds hpre v.1).2.2.1, abs_of_nonneg (tilePrestate_portP_bounds hpre b).2.2.1,
          abs_of_nonneg (show 0 ≤ F0 v.1 b from sq_nonneg _)]
        have hm1 := mul_le_mul (mul_le_mul_of_nonneg_right (hPP_le a u.1) (show 0 ≤ F0 a u.1 from sq_nonneg _)) (hD_inv_bd u v) (abs_nonneg _) (mul_nonneg (sq_nonneg _) (show 0 ≤ F0 a u.1 from sq_nonneg _))
        exact (mul_le_mul hm1 (mul_le_mul_of_nonneg_right (hPP_le v.1 b) (show 0 ≤ F0 v.1 b from sq_nonneg _)) (mul_nonneg (hPP_nn v.1 b) (show 0 ≤ F0 v.1 b from sq_nonneg _))
          (mul_nonneg (mul_nonneg (sq_nonneg _) (show 0 ≤ F0 a u.1 from sq_nonneg _)) (div_nonneg (by norm_num) (sq_nonneg _)))).trans_eq (by ring)
    have hFrow : ∀ u : PortIdx T, ∑ b, F0 u b ≤ C_row := her.2.2.1
    have hF_nn : ∀ u v : PortIdx T, 0 ≤ F0 u v := fun _ _ => sq_nonneg _
    set K4 : ℝ := 4 * P_max ^ 4 / P_min ^ 2
    have hK4_nn : 0 ≤ K4 := div_nonneg (mul_nonneg (by norm_num) (pow_nonneg hPmax_pos.le 4)) (sq_nonneg _)
    have hge : 1 ≤ C_B * T.t ^ (-3 * Freedman.uPar) := one_le_mul_of_one_le_of_one_le hCB hge1_u
    have hpart1 : 2 * P_max ^ 2 * F0 a p_bit * (∑ b, F0 p_bit b) ≤ 2 * P_max ^ 2 * (C_B * T.t ^ (-3 * Freedman.uPar)) * C_row * Fa_B := by
      have ha := mul_le_mul (mul_le_mul_of_nonneg_left hFp_le (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (sq_nonneg P_max))) (hFrow p_bit)
        (Finset.sum_nonneg fun b _ => hF_nn p_bit b) (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (sq_nonneg P_max)) hFa_nn)
      have hb := mul_le_mul_of_nonneg_left hge (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (sq_nonneg P_max)) hCrow_pos.le) hFa_nn)
      linarith
    have hpart2 : ∑ u : {v // v ∈ V_Z}, ∑ v : {v // v ∈ V_Z}, K4 * F0 a u.1 * ∑ b, F0 v.1 b ≤
        (2 * C_B * T.t ^ (-3 * Freedman.uPar)) * K4 * C_row * Fa_B := by
      have h2a : ∑ u : {v // v ∈ V_Z}, ∑ v : {v // v ∈ V_Z}, K4 * F0 a u.1 * ∑ b, F0 v.1 b ≤
          ∑ u : {v // v ∈ V_Z}, ∑ _v : {v // v ∈ V_Z}, K4 * F0 a u.1 * C_row :=
        Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (hFrow v.1) (mul_nonneg hK4_nn (hF_nn a u.1))
      have h2b : ∑ u : {v // v ∈ V_Z}, ∑ _v : {v // v ∈ V_Z}, K4 * F0 a u.1 * C_row =
          (V_Z.card : ℝ) * K4 * C_row * ∑ u : {v // v ∈ V_Z}, F0 a u.1 := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul, ← Finset.sum_mul, ← Finset.mul_sum]; ring
      rw [h2b] at h2a
      exact h2a.trans (mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hVZ_card hK4_nn) hCrow_pos.le)
        hVZ_sum (Finset.sum_nonneg fun u _ => hF_nn a u.1)
        (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (Real.rpow_nonneg ht_pos.le _)) hK4_nn) hCrow_pos.le))
    have hsum_top : ∑ b, |P0 a * P0 b * (P0 p_bit ^ 2 / D_xx) * F0 a p_bit * F0 p_bit b -
        ∑ u : {v // v ∈ V_Z}, ∑ v : {v // v ∈ V_Z}, w0 a u.1 * MD⁻¹ u v * w0 v.1 b| ≤
        2 * P_max ^ 2 * F0 a p_bit * (∑ b, F0 p_bit b) +
        ∑ u : {v // v ∈ V_Z}, ∑ v : {v // v ∈ V_Z}, K4 * F0 a u.1 * ∑ b, F0 v.1 b := by
      refine (Finset.sum_le_sum fun b _ => h1 b).trans_eq ?_
      rw [Finset.sum_add_distrib, ← Finset.mul_sum]; congr 1
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun u _ => ?_; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun v _ => (Finset.mul_sum _ _ _).symm
    linarith [show (2 * P_max ^ 2 + 8 * P_max ^ 4 / P_min ^ 2) * C_B * T.t ^ (-3 * Freedman.uPar) * C_row * Fa_B =
      2 * P_max ^ 2 * (C_B * T.t ^ (-3 * Freedman.uPar)) * C_row * Fa_B + (2 * C_B * T.t ^ (-3 * Freedman.uPar)) * K4 * C_row * Fa_B by dsimp only [K4]; ring]
  have hq_sum := step_L_casc_err_quad_row hC_pre hCB hCc hCm hpre ht1 hlate hx_Q0 hxZ hZ_card hrep_x hC_any hC_unm hC_pert hct a Fa_B Q_bd hFp_le hrep_sum hQcase
  calc ∑ b ∈ Finset.univ.filter (fun b => ¬ b ∈ V_Z), |wR a b|
      ≤ ∑ b, (P_max ^ 2 * |‖S_c a b‖ ^ 2 - ‖c_t‖ ^ 2 * F0 a p_bit * F0 p_bit b| +
        |P0 a * P0 b * (P0 p_bit ^ 2 / D_xx) * F0 a p_bit * F0 p_bit b -
          ∑ u : {v // v ∈ V_Z}, ∑ v : {v // v ∈ V_Z}, w0 a u.1 * MD⁻¹ u v * w0 v.1 b|) := by
        refine (Finset.sum_le_sum fun b hb => ?_).trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => add_nonneg (mul_nonneg (sq_nonneg _) (abs_nonneg _)) (abs_nonneg _))
        rw [hR_surv b (Finset.mem_filter.mp hb).2]; split_ifs
        · refine (abs_add_le _ _).trans (add_le_add ?_ le_rfl)
          rw [abs_mul, abs_of_nonneg (hPP_nn a b)]; exact mul_le_mul_of_nonneg_right (hPP_le a b) (abs_nonneg _)
        · rw [abs_zero]; exact add_nonneg (mul_nonneg (sq_nonneg _) (abs_nonneg _)) (abs_nonneg _)
    _ ≤ _ := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum]
        linarith [mul_le_mul_of_nonneg_left hq_sum (sq_nonneg P_max)]

/-- Pointwise non-aborted cascade `L` error split `(M0, wR)` (`w_casc - w_single = w_lin_M(M0) + wR`). -/
private lemma step_L_casc_err_M0_R0 {C_pre A_pass C_B C_casc C_cmax : ℝ}
    (hC_pre : 1 ≤ C_pre) (hCB : 1 ≤ C_B) (hCc : 1 ≤ C_casc) (hCm : 1 ≤ C_cmax)
    {T : TileConfig P H s l} {st preNext : TileExecState P H T}
    (hpre : TilePrestateCond P H T A_pass C_pre st) (ht1 : T.t ≤ 1) (hlam1 : H.lam ≤ 1) (hlate : T.isLate = true)
    {x : Torus3D H.L} (hx_Q0 : x ∈ T.Q_0) {Z mk : Finset (Torus3D H.L)} {V_Z : Finset (PortIdx T)}
    {rep : Torus3D H.L → PortIdx T} {C_port : {z // z ∈ Z} → {z // z ∈ Z} → ℂ} {c_t : ℂ} {D_xx : ℝ}
    (hxZ : x ∈ Z) (hZ_ball : ∀ z ∈ Z, ResetGeom.torusLinfDist H.L x z ≤ (T.B_cap + 1) * T.R0)
    (hZ_card : (Z.card : ℝ) ≤ C_B * T.t ^ (-3 * Freedman.uPar))
    (hVZ_card : (V_Z.card : ℝ) ≤ 2 * C_B * T.t ^ (-3 * Freedman.uPar))
    (hVZ_iff : ∀ u : PortIdx T, u ∈ V_Z ↔ portSite T u ∈ Z ∧ 0 < tilePortMass2 T st u)
    (hrep_x : rep x = bitPortOf T x hx_Q0) (hrep_VZ : ∀ z ∈ Z, portSite T (rep z) = z ∧ rep z ∈ V_Z)
    (hsurv_iff : ∀ u : PortIdx T, (0 < tilePortMass2 T preNext u ∧ u ∉ V_Z) ↔ (0 < tilePortMass2 T st u ∧ portSite T u ∈ st.curSt.activeSet \ Z))
    (hP_eq : ∀ u : PortIdx T, 0 < tilePortMass2 T preNext u → u ∉ V_Z → tilePortP T preNext u = tilePortP T st u)
    (hT_eq : ∀ a b : PortIdx T, 0 < tilePortMass2 T preNext a → 0 < tilePortMass2 T preNext b → a ∉ V_Z → b ∉ V_Z →
      tilePortT T preNext a b - tilePortT T st a b =
        -∑ z : {z // z ∈ Z}, ∑ z' : {z // z ∈ Z}, C_port z z' * tilePortT T st a (rep z.1) * tilePortT T st (rep z'.1) b)
    (hCsym : ∀ z z' : {z // z ∈ Z}, C_port z' z = C_port z z')
    (hC_any : ∀ z z' : {z // z ∈ Z}, ‖C_port z z'‖ ≤ C_casc * (H.lam / Real.sqrt T.t))
    (hC_unm : ∀ z z' : {z // z ∈ Z}, (z.1 ∉ mk ∨ z'.1 ∉ mk) → ‖C_port z z'‖ ≤ C_casc)
    {P_e1 : Prop} (hC_pert : P_e1 → mk = {x} ∧ ‖C_port ⟨x, hxZ⟩ ⟨x, hxZ⟩ - c_t‖ ≤ C_casc * (Z.card : ℝ))
    (hD_inv :
      let w0 : PortIdx T → PortIdx T → ℝ := fun a b => tilePortP T st a * tilePortP T st b * TrialUpdates.entryF (tilePortT T st) a b
      let MD : Matrix {v // v ∈ V_Z} {v // v ∈ V_Z} ℝ := fun u v => TrialUpdates.graphLaplacian w0 u.1 v.1
      let P_min := Real.sqrt (min P.q P.w) * (P.c_r / P.C_A)
      MD * MD⁻¹ = 1 ∧ ∀ a b : {v // v ∈ V_Z}, |MD⁻¹ a b| ≤ 4 / P_min ^ 2)
    (hct : ‖c_t‖ ≤ C_cmax * (H.lam / Real.sqrt T.t)) (hD_bd : |tilePortP T st (bitPortOf T x hx_Q0) ^ 2 / D_xx| ≤ 2) :
    let p_bit := bitPortOf T x hx_Q0
    let T0 := tilePortT T st; let F0 := TrialUpdates.entryF T0; let P0 := tilePortP T st
    let P_max := P.C_r / P.c_A; let P_min := Real.sqrt (min P.q P.w) * (P.c_r / P.C_A)
    let C_row : ℝ := 4 * (2 * P.C_A ^ 2 * (C_pre + P.C_r) / (P.q * P.c_r * P.c_A) + 2 * P.C_r ^ 2)
    let B_x := Finset.univ.filter fun p : PortIdx T => ResetGeom.torusLinfDist H.L x (portSite T p) ≤ (T.B_cap + 1) * T.R0
    ∃ (M0 : Matrix (PortIdx T) (PortIdx T) ℂ) (wR : PortIdx T → PortIdx T → ℝ),
      M0ᵀ = M0 ∧
      (∀ p q, M0 p q ≠ 0 → ResetGeom.torusLinfDist H.L x (portSite T p) ≤ (T.B_cap + 1) * T.R0 ∧
        ResetGeom.torusLinfDist H.L x (portSite T q) ≤ (T.B_cap + 1) * T.R0) ∧
      ((P_e1 → TrialUpdates.RowSumLe M0 (4 * C_casc * C_B * T.t ^ (-3 * Freedman.uPar))) ∧
        TrialUpdates.RowSumLe M0 (2 * (C_casc + C_cmax) * C_B * T.t ^ (-3 * Freedman.uPar) * (H.lam / Real.sqrt T.t))) ∧
      (∀ a b, wR b a = wR a b) ∧
      localLIncrement T st preNext V_Z - rieszLMat T (singleSlotLWeight T st p_bit c_t D_xx) =
        rieszLMat T (fun a b => P0 a * P0 b * (star (T0 a b) * (T0 * M0 * T0) a b).re) + rieszLMat T wR ∧
      ∀ a : PortIdx T,
        (P_e1 → ∑ b, |wR a b| ≤
          (if a ∈ B_x then P_max ^ 2 * (4 * (C_casc + C_cmax) * C_pre * C_B ^ 2 * T.t ^ (-6 * Freedman.uPar) * C_row +
            (C_cmax ^ 2 + 2) * (H.lam ^ 2 / T.t) * C_pre ^ 2 * T.t * C_row) else 0) +
          (P_max ^ 2 * (4 * (C_casc + C_cmax) * C_pre * C_B ^ 2 * T.t ^ (-6 * Freedman.uPar) +
            (C_cmax ^ 2 + 2) * (H.lam ^ 2 / T.t) * (2 * C_B * C_pre ^ 2 * T.t ^ (1 - 3 * Freedman.uPar)) +
            4 * (C_casc + C_cmax) ^ 2 * C_B ^ 3 * T.t ^ (-9 * Freedman.uPar) * (H.lam / Real.sqrt T.t) * C_row) +
            (2 * P_max ^ 2 + 8 * P_max ^ 4 / P_min ^ 2) * C_B * T.t ^ (-3 * Freedman.uPar) * C_row) * ∑ p ∈ B_x, F0 a p) ∧
        (∑ b, |wR a b| ≤
          (if a ∈ B_x then P_max ^ 2 * (4 * (C_casc + C_cmax) * C_pre * C_B ^ 2 * T.t ^ (-6 * Freedman.uPar) * C_row +
            (C_cmax ^ 2 + 2) * (H.lam ^ 2 / T.t) * C_pre ^ 2 * T.t * C_row) else 0) +
          (P_max ^ 2 * (4 * (C_casc + C_cmax) * C_pre * C_B ^ 2 * T.t ^ (-6 * Freedman.uPar) +
            (C_cmax ^ 2 + 2) * (H.lam ^ 2 / T.t) * (2 * C_B * C_pre ^ 2 * T.t ^ (1 - 3 * Freedman.uPar)) +
            4 * (C_casc + C_cmax) ^ 2 * C_B ^ 3 * T.t ^ (-9 * Freedman.uPar) * (H.lam ^ 2 / T.t) * C_row) +
            (2 * P_max ^ 2 + 8 * P_max ^ 4 / P_min ^ 2) * C_B * T.t ^ (-3 * Freedman.uPar) * C_row) * ∑ p ∈ B_x, F0 a p) := by
  intro p_bit T0 F0 P0 P_max P_min C_row B_x
  classical
  have ht_pos := T.t_pos; have hsqt := Real.sqrt_pos.mpr ht_pos; have hC_pos : 0 < C_pre := by linarith
  have hCr := lt_of_lt_of_le P.hcr_pos P.hcr_le; have hPmax_pos : 0 < P_max := div_pos hCr P.hcA_pos
  have hCrow_pos : 0 < C_row := by have := P.hq0; have := P.hcr_pos; have := P.hcA_pos; positivity
  have hlam_pos : 0 < H.lam := lt_trans (Real.rpow_pos_of_pos ht_pos _) (of_decide_eq_true hlate)
  have hTsym : ∀ u v, T0 v u = T0 u v := fun u v => by
    simpa [Matrix.transpose_apply] using congrFun (congrFun (tilePortT_transpose hpre.hGsym) u) v
  have hp_VZ : p_bit ∈ V_Z := by dsimp only [p_bit]; rw [← hrep_x]; exact (hrep_VZ x hxZ).2
  have hVZ_Bx : ∀ u ∈ V_Z, u ∈ B_x := fun u hu => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hZ_ball _ ((hVZ_iff u).mp hu).1⟩
  have hloc := localLIncrement_cascade_wDiff_eq hpre.hGsym hCsym hP_eq hT_eq hD_inv.1
  let w0 : PortIdx T → PortIdx T → ℝ := fun a b => P0 a * P0 b * F0 a b
  let MD : Matrix {v // v ∈ V_Z} {v // v ∈ V_Z} ℝ := fun u v => TrialUpdates.graphLaplacian w0 u.1 v.1
  let S_c : PortIdx T → PortIdx T → ℂ := fun a b =>
    ∑ z : {z // z ∈ Z}, ∑ z' : {z // z ∈ Z}, C_port z z' * T0 a (rep z.1) * T0 (rep z'.1) b
  let w_casc : PortIdx T → PortIdx T → ℝ := fun a b =>
    if 0 < tilePortMass2 T preNext a ∧ 0 < tilePortMass2 T preNext b ∧ a ∉ V_Z ∧ b ∉ V_Z then
      P0 a * P0 b * (-2 * (star (T0 a b) * S_c a b).re + ‖S_c a b‖ ^ 2) -
      ∑ u : {v // v ∈ V_Z}, ∑ v : {v // v ∈ V_Z}, w0 a u.1 * MD⁻¹ u v * w0 v.1 b
    else 0
  let M0 : Matrix (PortIdx T) (PortIdx T) ℂ := fun p q =>
    (-2 * ∑ z : {z // z ∈ Z}, ∑ z' : {z // z ∈ Z}, if rep z.1 = p ∧ rep z'.1 = q then C_port z z' else 0) +
    (if p = p_bit ∧ q = p_bit then 2 * c_t else 0)
  obtain ⟨hM0_sym, hTMT, hM0_supp, hM0_rc_e1, hM0_rc_all⟩ :=
    step_L_casc_err_M0_props hC_pre hCB hCc hCm hpre ht1 hlate hx_Q0 hxZ hZ_ball hZ_card hrep_x hrep_VZ hCsym hC_any hC_unm hC_pert hct
  let wR : PortIdx T → PortIdx T → ℝ := fun a b =>
    w_casc a b - singleSlotLWeight T st p_bit c_t D_xx a b - P0 a * P0 b * (star (T0 a b) * (T0 * M0 * T0) a b).re
  have hwR_sym : ∀ a b, wR b a = wR a b := fun a b => by
    have hTMT_sym : (T0 * M0 * T0) b a = (T0 * M0 * T0) a b := by
      have htr : (T0 * M0 * T0)ᵀ = T0 * M0 * T0 := by rw [Matrix.transpose_mul, Matrix.transpose_mul, tilePortT_transpose hpre.hGsym, hM0_sym, Matrix.mul_assoc]
      simpa [Matrix.transpose_apply] using congrFun (congrFun htr a) b
    have hwc_sym : w_casc b a = w_casc a b := hloc.2 a b
    dsimp only [wR]; rw [hwc_sym, singleSlotLWeight_symm hpre.hGsym p_bit c_t D_xx a b, hTsym a b, hTMT_sym]; ring
  have hL_split : localLIncrement T st preNext V_Z - rieszLMat T (singleSlotLWeight T st p_bit c_t D_xx) =
      rieszLMat T (fun a b => P0 a * P0 b * (star (T0 a b) * (T0 * M0 * T0) a b).re) + rieszLMat T wR := by
    rw [hloc.1, ← rieszLMat_sub, ← rieszLMat_add]; congr 1; ext a b; dsimp only [wR]; ring
  refine ⟨M0, wR, hM0_sym, hM0_supp, ⟨hM0_rc_e1, hM0_rc_all⟩, hwR_sym, hL_split, ?_⟩
  have hsurv_drop : ∀ u : PortIdx T, 0 < tilePortMass2 T st u → (0 < tilePortMass2 T preNext u ∧ u ∉ V_Z ↔ u ∉ V_Z) := fun u hu => by
    rw [hsurv_iff u]; constructor
    · rintro ⟨_, hS⟩ hV; exact (Finset.mem_sdiff.mp hS).2 ((hVZ_iff u).mp hV).1
    · intro hV; refine ⟨hu, Finset.mem_sdiff.mpr ⟨(tilePrestate_portP_bounds hpre u).2.2.2.2 hu |>.2, fun hZ => hV ((hVZ_iff u).mpr ⟨hZ, hu⟩)⟩⟩
  have hre_split : ∀ a b, (star (T0 a b) * (-2 * S_c a b + 2 * c_t * T0 a p_bit * T0 p_bit b)).re =
      -2 * (star (T0 a b) * S_c a b).re + 2 * (c_t * star (T0 a b) * T0 a p_bit * T0 p_bit b).re := fun a b => by
    have hre1 : (star (T0 a b) * (-2 * S_c a b)).re = -2 * (star (T0 a b) * S_c a b).re := by
      rw [show star (T0 a b) * (-2 * S_c a b) = ((-2 : ℝ) : ℂ) * (star (T0 a b) * S_c a b) by push_cast; ring, Complex.re_ofReal_mul]
    have hre2 : (star (T0 a b) * (2 * c_t * T0 a p_bit * T0 p_bit b)).re = 2 * (c_t * star (T0 a b) * T0 a p_bit * T0 p_bit b).re := by
      rw [show star (T0 a b) * (2 * c_t * T0 a p_bit * T0 p_bit b) = ((2 : ℝ) : ℂ) * (c_t * star (T0 a b) * T0 a p_bit * T0 p_bit b) by push_cast; ring, Complex.re_ofReal_mul]
    rw [mul_add, Complex.add_re, hre1, hre2]
  have hR_bound : ∀ (a : PortIdx T) (Q_bd : ℝ), (0 ≤ Q_bd) →
      (P_e1 ∧ Q_bd = 4 * (C_casc + C_cmax) ^ 2 * C_B ^ 3 * T.t ^ (-9 * Freedman.uPar) * (H.lam / Real.sqrt T.t) * C_row) ∨
      (Q_bd = 4 * (C_casc + C_cmax) ^ 2 * C_B ^ 3 * T.t ^ (-9 * Freedman.uPar) * (H.lam ^ 2 / T.t) * C_row) →
      ∑ b, |wR a b| ≤
        (if a ∈ B_x then P_max ^ 2 * (4 * (C_casc + C_cmax) * C_pre * C_B ^ 2 * T.t ^ (-6 * Freedman.uPar) * C_row +
          (C_cmax ^ 2 + 2) * (H.lam ^ 2 / T.t) * C_pre ^ 2 * T.t * C_row) else 0) +
        (P_max ^ 2 * (4 * (C_casc + C_cmax) * C_pre * C_B ^ 2 * T.t ^ (-6 * Freedman.uPar) +
          (C_cmax ^ 2 + 2) * (H.lam ^ 2 / T.t) * (2 * C_B * C_pre ^ 2 * T.t ^ (1 - 3 * Freedman.uPar)) + Q_bd) +
          (2 * P_max ^ 2 + 8 * P_max ^ 4 / P_min ^ 2) * C_B * T.t ^ (-3 * Freedman.uPar) * C_row) * ∑ p ∈ B_x, F0 a p := by
    intro a Q_bd hQnn hQcase
    set Fa_B := ∑ p ∈ B_x, F0 a p
    have hFa_nn : 0 ≤ Fa_B := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hif_nn : 0 ≤ if a ∈ B_x then P_max ^ 2 * (4 * (C_casc + C_cmax) * C_pre * C_B ^ 2 * T.t ^ (-6 * Freedman.uPar) * C_row +
        (C_cmax ^ 2 + 2) * (H.lam ^ 2 / T.t) * C_pre ^ 2 * T.t * C_row) else 0 := by
      split_ifs
      · exact mul_nonneg (sq_nonneg _) (add_nonneg
          (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (by linarith)) hC_pos.le) (sq_nonneg _)) (Real.rpow_nonneg ht_pos.le _)) hCrow_pos.le)
          (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (add_nonneg (sq_nonneg _) (by norm_num)) (div_nonneg (sq_nonneg _) ht_pos.le)) (sq_nonneg _)) ht_pos.le) hCrow_pos.le))
      · exact le_rfl
    by_cases ha0 : 0 < tilePortMass2 T st a
    · by_cases haV : a ∈ V_Z
      · rw [ite_eq_left (hVZ_Bx a haV)]
        have hR_eq : ∀ b, wR a b = P0 a * P0 b * (
            2 * (star (T0 a b) * S_c a b).re -
            (if a = p_bit ∨ b = p_bit then 2 * (c_t * star (T0 a b) * T0 a p_bit * T0 p_bit b).re else 0) -
            (if 0 < tilePortMass2 T st b ∧ a ≠ p_bit ∧ b ≠ p_bit then (‖c_t‖ ^ 2 - P0 p_bit ^ 2 / D_xx) * F0 a p_bit * F0 p_bit b else 0)) := fun b => by
          have hwc0 : w_casc a b = 0 := ite_eq_right fun h => h.2.2.1 haV
          dsimp only [wR, singleSlotLWeight]; rw [hwc0, hTMT a b, hre_split a b]
          by_cases hb0 : 0 < tilePortMass2 T st b
          · by_cases habp : a = p_bit ∨ b = p_bit
            · have hne : ¬(a ≠ p_bit ∧ b ≠ p_bit) := by tauto
              rw [ite_eq_right (fun h => hne h.2.2), ite_eq_left habp, ite_eq_right (fun h => hne h.2)]; ring
            · push Not at habp
              rw [ite_eq_left ⟨ha0, hb0, habp.1, habp.2⟩, ite_eq_right (by tauto), ite_eq_left ⟨hb0, habp.1, habp.2⟩]; ring
          · have hb_eq : tilePortMass2 T st b = 0 := le_antisymm (not_lt.mp hb0) (tilePrestate_portP_bounds hpre b).1
            have hTb : ∀ u, T0 u b = 0 := fun u => tilePortT_eq_zero_of_mass_zero (Or.inr hb_eq)
            simp [hb0, hTb]
        have hin := step_L_casc_err_R0_inVZ hC_pre hCB hCc hCm hpre ht1 hlam1 hlate hx_Q0 hxZ hZ_ball hZ_card hC_any hct hD_bd wR a hR_eq
        have hrest_nn : 0 ≤ (P_max ^ 2 * ((C_cmax ^ 2 + 2) * (H.lam ^ 2 / T.t) * (2 * C_B * C_pre ^ 2 * T.t ^ (1 - 3 * Freedman.uPar)) + Q_bd) +
            (2 * P_max ^ 2 + 8 * P_max ^ 4 / P_min ^ 2) * C_B * T.t ^ (-3 * Freedman.uPar) * C_row) * Fa_B :=
          mul_nonneg (add_nonneg (mul_nonneg (sq_nonneg _) (add_nonneg
            (mul_nonneg (mul_nonneg (add_nonneg (sq_nonneg _) (by norm_num)) (div_nonneg (sq_nonneg _) ht_pos.le))
              (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (sq_nonneg _)) (Real.rpow_nonneg ht_pos.le _))) hQnn))
            (mul_nonneg (mul_nonneg (mul_nonneg (add_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (div_nonneg (mul_nonneg (by norm_num) (pow_nonneg hPmax_pos.le 4)) (sq_nonneg _))) (by linarith)) (Real.rpow_nonneg ht_pos.le _)) hCrow_pos.le)) hFa_nn
        linarith
      · have hap : a ≠ p_bit := fun h => haV (h ▸ hp_VZ)
        have haS : 0 < tilePortMass2 T preNext a ∧ a ∉ V_Z := (hsurv_drop a ha0).mpr haV
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun b => b ∈ V_Z)]
        have hfilt_eq : Finset.univ.filter (fun b : PortIdx T => b ∈ V_Z) = V_Z := by ext b; simp
        rw [hfilt_eq]
        have hR_V : ∀ b ∈ V_Z, wR a b = P0 a * P0 b * (
            2 * (star (T0 a b) * S_c a b).re -
            (if b = p_bit then 2 * (c_t * star (T0 a b) * T0 a p_bit * T0 p_bit b).re else 0) -
            (if 0 < tilePortMass2 T st b ∧ b ≠ p_bit then (‖c_t‖ ^ 2 - P0 p_bit ^ 2 / D_xx) * F0 a p_bit * F0 p_bit b else 0)) := fun b hbV => by
          have hwc0 : w_casc a b = 0 := ite_eq_right fun h => h.2.2.2 hbV
          dsimp only [wR, singleSlotLWeight]; rw [hwc0, hTMT a b, hre_split a b]
          by_cases hb0 : 0 < tilePortMass2 T st b
          · by_cases hbp : b = p_bit
            · rw [hbp, ite_eq_right (fun h => h.2.2.2 rfl), ite_eq_left rfl, ite_eq_right (fun h => h.2 rfl)]; ring
            · rw [ite_eq_left ⟨ha0, hb0, hap, hbp⟩, ite_eq_right hbp, ite_eq_left ⟨hb0, hbp⟩]; ring
          · have hb_eq : tilePortMass2 T st b = 0 := le_antisymm (not_lt.mp hb0) (tilePrestate_portP_bounds hpre b).1
            have hTb : ∀ u, T0 u b = 0 := fun u => tilePortT_eq_zero_of_mass_zero (Or.inr hb_eq)
            simp [hb0, hTb]
        have hR_surv : ∀ b, b ∉ V_Z → wR a b = if 0 < tilePortMass2 T st b then
            P0 a * P0 b * (‖S_c a b‖ ^ 2 - ‖c_t‖ ^ 2 * F0 a p_bit * F0 p_bit b) +
            (P0 a * P0 b * (P0 p_bit ^ 2 / D_xx) * F0 a p_bit * F0 p_bit b -
              ∑ u : {v // v ∈ V_Z}, ∑ v : {v // v ∈ V_Z}, w0 a u.1 * MD⁻¹ u v * w0 v.1 b) else 0 := fun b hbV => by
          have hbp : b ≠ p_bit := fun h => hbV (h ▸ hp_VZ)
          dsimp only [wR, w_casc, singleSlotLWeight]; rw [hTMT a b, hre_split a b]
          by_cases hb0 : 0 < tilePortMass2 T st b
          · have hbS := (hsurv_drop b hb0).mpr hbV
            rw [ite_eq_left hb0, ite_eq_left ⟨haS.1, hbS.1, haV, hbV⟩, ite_eq_left ⟨ha0, hb0, hap, hbp⟩]; ring
          · have hbS : ¬(0 < tilePortMass2 T preNext b ∧ b ∉ V_Z) := fun h => hb0 ((hsurv_iff b).mp h).1
            have hb_eq : tilePortMass2 T st b = 0 := le_antisymm (not_lt.mp hb0) (tilePrestate_portP_bounds hpre b).1
            have hTb : ∀ u, T0 u b = 0 := fun u => tilePortT_eq_zero_of_mass_zero (Or.inr hb_eq)
            rw [ite_eq_right hb0, ite_eq_right (fun h => hbS ⟨h.2.1, h.2.2.2⟩), ite_eq_right (fun h => hb0 h.2.1)]
            simp [hTb]
        have hV_part := step_L_casc_err_R0_notVZ_V hC_pre hCB hCc hCm hpre ht1 hlam1 hlate hx_Q0 hxZ hZ_ball hZ_card hVZ_card hVZ_iff hrep_x hrep_VZ hC_any hct hD_bd wR a hR_V
        have hS_part := step_L_casc_err_R0_notVZ_S hC_pre hCB hCc hCm hpre ht1 hlate hx_Q0 hxZ hZ_ball hZ_card hVZ_card hVZ_iff hrep_x hrep_VZ hC_any hC_unm hC_pert hD_inv.2 hct hD_bd wR a Q_bd hQcase hR_surv
        linarith
    · have ha_eq : tilePortMass2 T st a = 0 := le_antisymm (not_lt.mp ha0) (tilePrestate_portP_bounds hpre a).1
      have hTa : ∀ u, T0 a u = 0 := fun u => tilePortT_eq_zero_of_mass_zero (Or.inl ha_eq)
      have hw0_a : ∀ b, wR a b = 0 := fun b => by
        dsimp only [wR, w_casc, singleSlotLWeight]
        have haS_n : ¬(0 < tilePortMass2 T preNext a ∧ a ∉ V_Z) := fun h => ha0 ((hsurv_iff a).mp h).1
        rw [ite_eq_right (fun h => haS_n ⟨h.1, h.2.2.1⟩), ite_eq_right (fun h => ha0 h.1), hTa b]; simp
      simp only [hw0_a, abs_zero, Finset.sum_const_zero]
      have hrest_nn : 0 ≤ (P_max ^ 2 * (4 * (C_casc + C_cmax) * C_pre * C_B ^ 2 * T.t ^ (-6 * Freedman.uPar) +
          (C_cmax ^ 2 + 2) * (H.lam ^ 2 / T.t) * (2 * C_B * C_pre ^ 2 * T.t ^ (1 - 3 * Freedman.uPar)) + Q_bd) +
          (2 * P_max ^ 2 + 8 * P_max ^ 4 / P_min ^ 2) * C_B * T.t ^ (-3 * Freedman.uPar) * C_row) * Fa_B :=
        mul_nonneg (add_nonneg (mul_nonneg (sq_nonneg _) (add_nonneg (add_nonneg
          (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (by linarith)) hC_pos.le) (sq_nonneg _)) (Real.rpow_nonneg ht_pos.le _))
          (mul_nonneg (mul_nonneg (add_nonneg (sq_nonneg _) (by norm_num)) (div_nonneg (sq_nonneg _) ht_pos.le))
            (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (sq_nonneg _)) (Real.rpow_nonneg ht_pos.le _)))) hQnn))
          (mul_nonneg (mul_nonneg (mul_nonneg (add_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (div_nonneg (mul_nonneg (by norm_num) (pow_nonneg hPmax_pos.le 4)) (sq_nonneg _))) (by linarith)) (Real.rpow_nonneg ht_pos.le _)) hCrow_pos.le)) hFa_nn
      exact add_nonneg hif_nn hrest_nn
  have hQ1_nn : 0 ≤ 4 * (C_casc + C_cmax) ^ 2 * C_B ^ 3 * T.t ^ (-9 * Freedman.uPar) * (H.lam / Real.sqrt T.t) * C_row :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (pow_nonneg (by linarith) 3)) (Real.rpow_nonneg ht_pos.le _)) (div_nonneg hlam_pos.le hsqt.le)) hCrow_pos.le
  have hQ2_nn : 0 ≤ 4 * (C_casc + C_cmax) ^ 2 * C_B ^ 3 * T.t ^ (-9 * Freedman.uPar) * (H.lam ^ 2 / T.t) * C_row :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (pow_nonneg (by linarith) 3)) (Real.rpow_nonneg ht_pos.le _)) (div_nonneg (sq_nonneg _) ht_pos.le)) hCrow_pos.le
  exact fun a => ⟨fun hpe1 => hR_bound a _ hQ1_nn (Or.inl ⟨hpe1, rfl⟩), hR_bound a _ hQ2_nn (Or.inr rfl)⟩

/-- Aborted-cascade branch helper for Channel `L` drift (`0 - singleSlotLWeight = w_lin_M(M0) + wR`). -/
private lemma step_L_drift_aborted_ok {C_pre A_pass C_B C_casc C_cmax : ℝ}
    (hC_pre : 1 ≤ C_pre) (hCB : 1 ≤ C_B) (hCc : 1 ≤ C_casc) (hCm : 1 ≤ C_cmax)
    {T : TileConfig P H s l} {st : TileExecState P H T}
    (hpre : TilePrestateCond P H T A_pass C_pre st) (ht1 : T.t ≤ 1) (hlam1 : H.lam ≤ 1) (hlate : T.isLate = true)
    {x : Torus3D H.L} (hx_Q0 : x ∈ T.Q_0) {c_t : ℂ} {D_xx : ℝ}
    (hct : ‖c_t‖ ≤ C_cmax * (H.lam / Real.sqrt T.t)) (hD_bd : |tilePortP T st (bitPortOf T x hx_Q0) ^ 2 / D_xx| ≤ 2) :
    let p_bit := bitPortOf T x hx_Q0
    let T0 := tilePortT T st; let F0 := TrialUpdates.entryF T0; let P0 := tilePortP T st
    let P_max := P.C_r / P.c_A; let P_min := Real.sqrt (min P.q P.w) * (P.c_r / P.C_A)
    let C_row : ℝ := 4 * (2 * P.C_A ^ 2 * (C_pre + P.C_r) / (P.q * P.c_r * P.c_A) + 2 * P.C_r ^ 2)
    let B_x := Finset.univ.filter fun p : PortIdx T => ResetGeom.torusLinfDist H.L x (portSite T p) ≤ (T.B_cap + 1) * T.R0
    ∃ (M0 : Matrix (PortIdx T) (PortIdx T) ℂ) (wR : PortIdx T → PortIdx T → ℝ),
      M0ᵀ = M0 ∧
      (∀ p q, M0 p q ≠ 0 → ResetGeom.torusLinfDist H.L x (portSite T p) ≤ (T.B_cap + 1) * T.R0 ∧
        ResetGeom.torusLinfDist H.L x (portSite T q) ≤ (T.B_cap + 1) * T.R0) ∧
      TrialUpdates.RowSumLe M0 (2 * (C_casc + C_cmax) * C_B * T.t ^ (-3 * Freedman.uPar) * (H.lam / Real.sqrt T.t)) ∧
      (∀ a b, wR b a = wR a b) ∧
      (0 - rieszLMat T (singleSlotLWeight T st p_bit c_t D_xx) =
        rieszLMat T (fun a b => P0 a * P0 b * (star (T0 a b) * (T0 * M0 * T0) a b).re) + rieszLMat T wR) ∧
      ∀ a : PortIdx T, ∑ b, |wR a b| ≤
        (if a ∈ B_x then P_max ^ 2 * (4 * (C_casc + C_cmax) * C_pre * C_B ^ 2 * T.t ^ (-6 * Freedman.uPar) * C_row +
          (C_cmax ^ 2 + 2) * (H.lam ^ 2 / T.t) * C_pre ^ 2 * T.t * C_row) else 0) +
        (P_max ^ 2 * (4 * (C_casc + C_cmax) * C_pre * C_B ^ 2 * T.t ^ (-6 * Freedman.uPar) +
          (C_cmax ^ 2 + 2) * (H.lam ^ 2 / T.t) * (2 * C_B * C_pre ^ 2 * T.t ^ (1 - 3 * Freedman.uPar)) +
          4 * (C_casc + C_cmax) ^ 2 * C_B ^ 3 * T.t ^ (-9 * Freedman.uPar) * (H.lam ^ 2 / T.t) * C_row) +
          (2 * P_max ^ 2 + 8 * P_max ^ 4 / P_min ^ 2) * C_B * T.t ^ (-3 * Freedman.uPar) * C_row) * ∑ p ∈ B_x, F0 a p := by
  intro p_bit T0 F0 P0 P_max P_min C_row B_x
  classical
  have ht_pos := T.t_pos; have hsqt := Real.sqrt_pos.mpr ht_pos
  have hC_pos : 0 < C_pre := by linarith
  have hCA := lt_of_lt_of_le P.hcA_pos P.hcA_le; have hCr := lt_of_lt_of_le P.hcr_pos P.hcr_le
  have hPmax_pos : 0 < P_max := div_pos hCr P.hcA_pos
  have hPmin_pos : 0 < P_min := mul_pos (Real.sqrt_pos.mpr (lt_min P.hq0 P.hw_pos)) (div_pos P.hcr_pos hCA)
  have hCrow_pos : 0 < C_row := by have := P.hq0; have := P.hcr_pos; have := P.hcA_pos; positivity
  have hlt_lam : T.t ^ Freedman.aPar < H.lam := of_decide_eq_true hlate
  have hlam_pos : 0 < H.lam := lt_trans (Real.rpow_pos_of_pos ht_pos _) hlt_lam
  have hlam_sq_ge_t : 1 ≤ H.lam ^ 2 / T.t := by
    rw [one_le_div ht_pos]; exact (Real.rpow_le_rpow_of_exponent_ge ht_pos ht1 (by unfold Freedman.aPar; norm_num) |>.trans_eq' (Real.rpow_one T.t)).trans (tile_isLate_t_div_lamSq hlate).1
  have hge1_u : ∀ m : ℝ, 0 ≤ m → (1 : ℝ) ≤ T.t ^ (-m * Freedman.uPar) := fun m hm =>
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos ht_pos ht1 (by unfold Freedman.uPar; nlinarith)
  have her := tilePrestate_portT_entry_row_fourth hpre ht1
  have hT_pt : ∀ u v, ‖T0 u v‖ ≤ C_pre * Real.sqrt T.t := fun u v => by
    rw [← Real.sqrt_sq (norm_nonneg (T0 u v))]
    exact (Real.sqrt_le_sqrt (her.1 u v)).trans_eq (by rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hC_pos.le])
  have hTsym : ∀ u v, T0 v u = T0 u v := fun u v => by
    simpa [Matrix.transpose_apply] using congrFun (congrFun (tilePortT_transpose hpre.hGsym) u) v
  have hp_site : portSite T p_bit = x := portSite_bitPortOf T x hx_Q0
  have hd0 : ResetGeom.torusLinfDist H.L x x = 0 := by unfold ResetGeom.torusLinfDist ResetGeom.zmodDist; simp
  have hp_Bx : p_bit ∈ B_x := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hp_site, hd0]; exact Nat.zero_le _⟩
  let M0 : Matrix (PortIdx T) (PortIdx T) ℂ := fun p q => if p = p_bit ∧ q = p_bit then 2 * c_t else 0
  have hM0_sym : M0ᵀ = M0 := by
    ext p q; rw [Matrix.transpose_apply]; dsimp only [M0]
    by_cases h : p = p_bit ∧ q = p_bit
    · rw [ite_eq_left ⟨h.2, h.1⟩, ite_eq_left h]
    · rw [ite_eq_right (fun h' => h ⟨h'.2, h'.1⟩), ite_eq_right h]
  have hTMT : ∀ a b, (T0 * M0 * T0) a b = 2 * c_t * T0 a p_bit * T0 p_bit b := fun a b => by
    have h1 : (T0 * M0 * T0) a b = ∑ p, ∑ q, M0 p q * T0 a p * T0 q b := by
      simp only [Matrix.mul_apply, Finset.sum_mul]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    rw [h1]; dsimp only [M0]
    have hsum_pair : ∀ (v : ℂ), (∑ p : PortIdx T, ∑ q : PortIdx T, if p = p_bit ∧ q = p_bit then v else 0) = v := fun v => by
      calc ∑ p : PortIdx T, ∑ q : PortIdx T, (if p = p_bit ∧ q = p_bit then v else 0)
          = ∑ p : PortIdx T, (if p = p_bit then ∑ q : PortIdx T, (if q = p_bit then v else 0) else 0) :=
            Finset.sum_congr rfl fun p _ => by by_cases hp : p = p_bit <;> simp [hp]
        _ = v := by simp [Finset.sum_ite_eq']
    have hi : ∀ p q, (if p = p_bit ∧ q = p_bit then 2 * c_t else 0) * T0 a p * T0 q b =
        if p = p_bit ∧ q = p_bit then 2 * c_t * T0 a p_bit * T0 p_bit b else 0 := fun p q => by
      by_cases h : p = p_bit ∧ q = p_bit
      · rw [ite_eq_left h, ite_eq_left h, h.1, h.2]
      · rw [ite_eq_right h, ite_eq_right h]; ring
    simp_rw [hi]; exact hsum_pair _
  let wR : PortIdx T → PortIdx T → ℝ := fun a b =>
    - singleSlotLWeight T st p_bit c_t D_xx a b - P0 a * P0 b * (star (T0 a b) * (T0 * M0 * T0) a b).re
  have hwR_sym : ∀ a b, wR b a = wR a b := fun a b => by
    dsimp only [wR]; rw [singleSlotLWeight_symm hpre.hGsym p_bit c_t D_xx a b, hTMT a b, hTMT b a, hTsym a b, hTsym p_bit b, hTsym a p_bit]; ring_nf
  have hsplit : 0 - rieszLMat T (singleSlotLWeight T st p_bit c_t D_xx) =
      rieszLMat T (fun a b => P0 a * P0 b * (star (T0 a b) * (T0 * M0 * T0) a b).re) + rieszLMat T wR := by
    rw [← rieszLMat_zero T, ← rieszLMat_sub, ← rieszLMat_add]; congr 1; ext a b; dsimp only [wR]; ring
  refine ⟨M0, wR, hM0_sym, fun p q hne => ?_, fun p => ?_, hwR_sym, hsplit, fun a => ?_⟩
  · dsimp only [M0] at hne; split_ifs at hne with h
    · rw [h.1, h.2, hp_site, hd0]; exact ⟨Nat.zero_le _, Nat.zero_le _⟩
    · exact absurd rfl hne
  · have hge : 1 ≤ C_B * T.t ^ (-3 * Freedman.uPar) := one_le_mul_of_one_le_of_one_le hCB (hge1_u 3 (by norm_num))
    dsimp only [M0]; by_cases hp : p = p_bit
    · simp only [hp, true_and, apply_ite norm, norm_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num]
      have hm1 := mul_le_mul_of_nonneg_left hct (by norm_num : (0 : ℝ) ≤ 2)
      have hm2 := mul_le_mul_of_nonneg_left hge (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (by linarith : 0 ≤ C_cmax)) (div_nonneg hlam_pos.le hsqt.le))
      have hm3 : 0 ≤ 2 * C_casc * C_B * T.t ^ (-3 * Freedman.uPar) * (H.lam / Real.sqrt T.t) :=
        mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (by linarith)) (Real.rpow_nonneg ht_pos.le _)) (div_nonneg hlam_pos.le hsqt.le)
      linarith
    · simp [hp]; exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (by linarith)) (Real.rpow_nonneg ht_pos.le _)) (div_nonneg hlam_pos.le hsqt.le)
  · set Fa_B := ∑ p ∈ B_x, F0 a p
    have hFa_nn : 0 ≤ Fa_B := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hFp_le : F0 a p_bit ≤ Fa_B := Finset.single_le_sum (f := fun p => F0 a p) (fun _ _ => sq_nonneg _) hp_Bx
    have hct_T : ‖c_t‖ * ‖T0 p_bit p_bit‖ ≤ C_cmax * C_pre := by
      calc _ ≤ (C_cmax * (H.lam / Real.sqrt T.t)) * (C_pre * Real.sqrt T.t) := mul_le_mul hct (hT_pt _ _) (norm_nonneg _) (mul_nonneg (by linarith) (div_nonneg hlam_pos.le hsqt.le))
        _ = C_cmax * C_pre * H.lam := by field_simp [hsqt.ne']
        _ ≤ _ := (mul_le_mul_of_nonneg_left hlam1 (mul_nonneg (by linarith) hC_pos.le)).trans_eq (mul_one _)
    have hct2_D : |‖c_t‖ ^ 2 - P0 p_bit ^ 2 / D_xx| ≤ (C_cmax ^ 2 + 2) * (H.lam ^ 2 / T.t) := by
      have h1 : ‖c_t‖ ^ 2 ≤ C_cmax ^ 2 * (H.lam ^ 2 / T.t) := (pow_le_pow_left₀ (norm_nonneg _) hct 2).trans_eq (by rw [mul_pow, div_pow, Real.sq_sqrt ht_pos.le])
      have h2 : |‖c_t‖ ^ 2 - P0 p_bit ^ 2 / D_xx| ≤ ‖c_t‖ ^ 2 + 2 := (abs_sub _ _).trans (by rw [abs_of_nonneg (sq_nonneg _)]; linarith)
      nlinarith
    have hPP_le : ∀ u v, P0 u * P0 v ≤ P_max ^ 2 := fun u v => by
      rw [sq]; exact mul_le_mul (tilePrestate_portP_bounds hpre u).2.2.2.1 (tilePrestate_portP_bounds hpre v).2.2.2.1 (tilePrestate_portP_bounds hpre v).2.2.1 hPmax_pos.le
    have hPP_nn : ∀ u v, 0 ≤ P0 u * P0 v := fun u v => mul_nonneg (tilePrestate_portP_bounds hpre u).2.2.1 (tilePrestate_portP_bounds hpre v).2.2.1
    have hent : ∀ b, |wR a b| ≤ P_max ^ 2 * (
        (if a = p_bit then 2 * (C_cmax * C_pre) * F0 p_bit b else if b = p_bit then 2 * (C_cmax * C_pre) * F0 a p_bit else 0) +
        (C_cmax ^ 2 + 2) * (H.lam ^ 2 / T.t) * F0 a p_bit * F0 p_bit b) := fun b => by
      dsimp only [wR, singleSlotLWeight]; rw [hTMT a b]
      have hre2 : (star (T0 a b) * (2 * c_t * T0 a p_bit * T0 p_bit b)).re = 2 * (c_t * star (T0 a b) * T0 a p_bit * T0 p_bit b).re := by
        rw [show star (T0 a b) * (2 * c_t * T0 a p_bit * T0 p_bit b) = ((2 : ℝ) : ℂ) * (c_t * star (T0 a b) * T0 a p_bit * T0 p_bit b) by push_cast; ring, Complex.re_ofReal_mul]
      rw [hre2]
      by_cases hm : 0 < tilePortMass2 T st a ∧ 0 < tilePortMass2 T st b
      · by_cases habp : a = p_bit ∨ b = p_bit
        · have hne : ¬(a ≠ p_bit ∧ b ≠ p_bit) := by tauto
          rw [ite_eq_right (fun h => hne h.2.2), neg_zero, zero_sub, abs_neg, abs_mul, abs_mul, abs_mul,
            abs_of_nonneg (tilePrestate_portP_bounds hpre a).2.2.1, abs_of_nonneg (tilePrestate_portP_bounds hpre b).2.2.1,
            abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
          have hq_nn : 0 ≤ (C_cmax ^ 2 + 2) * (H.lam ^ 2 / T.t) * F0 a p_bit * F0 p_bit b :=
            mul_nonneg (mul_nonneg (mul_nonneg (add_nonneg (sq_nonneg _) (by norm_num)) (div_nonneg (sq_nonneg _) ht_pos.le)) (sq_nonneg _)) (sq_nonneg _)
          refine mul_le_mul (hPP_le a b) ((le_add_of_nonneg_right hq_nn).trans' ?_) (mul_nonneg (by norm_num) (abs_nonneg _)) (sq_nonneg _)
          by_cases hap : a = p_bit
          · rw [hap, ite_eq_left rfl]
            have hre_bd : |(c_t * star (T0 p_bit b) * T0 p_bit p_bit * T0 p_bit b).re| ≤ (C_cmax * C_pre) * F0 p_bit b := by
              refine (Complex.abs_re_le_norm _).trans ?_; rw [norm_mul, norm_mul, norm_mul, norm_star]
              have h1 : ‖c_t‖ * ‖T0 p_bit b‖ * ‖T0 p_bit p_bit‖ * ‖T0 p_bit b‖ = (‖c_t‖ * ‖T0 p_bit p_bit‖) * F0 p_bit b := by unfold F0 TrialUpdates.entryF; ring
              rw [h1]; exact mul_le_mul_of_nonneg_right hct_T (sq_nonneg _)
            exact (mul_le_mul_of_nonneg_left hre_bd (by norm_num : (0 : ℝ) ≤ 2)).trans_eq (by ring)
          · have hbp : b = p_bit := habp.resolve_left hap
            rw [ite_eq_right hap, hbp, ite_eq_left rfl]
            have hre_bd : |(c_t * star (T0 a p_bit) * T0 a p_bit * T0 p_bit p_bit).re| ≤ (C_cmax * C_pre) * F0 a p_bit := by
              refine (Complex.abs_re_le_norm _).trans ?_; rw [norm_mul, norm_mul, norm_mul, norm_star]
              have h1 : ‖c_t‖ * ‖T0 a p_bit‖ * ‖T0 a p_bit‖ * ‖T0 p_bit p_bit‖ = (‖c_t‖ * ‖T0 p_bit p_bit‖) * F0 a p_bit := by unfold F0 TrialUpdates.entryF; ring
              rw [h1]; exact mul_le_mul_of_nonneg_right hct_T (sq_nonneg _)
            exact (mul_le_mul_of_nonneg_left hre_bd (by norm_num : (0 : ℝ) ≤ 2)).trans_eq (by ring)
        · push Not at habp
          rw [ite_eq_left ⟨hm.1, hm.2, habp.1, habp.2⟩, ite_eq_right habp.1, ite_eq_right habp.2, zero_add]
          have heq : -(P0 a * P0 b * (-2 * (c_t * star (T0 a b) * T0 a p_bit * T0 p_bit b).re +
              (‖c_t‖ ^ 2 - P0 p_bit ^ 2 / D_xx) * F0 a p_bit * F0 p_bit b)) -
              P0 a * P0 b * (2 * (c_t * star (T0 a b) * T0 a p_bit * T0 p_bit b).re) =
              -(P0 a * P0 b * ((‖c_t‖ ^ 2 - P0 p_bit ^ 2 / D_xx) * F0 a p_bit * F0 p_bit b)) := by ring
          rw [heq, abs_neg, abs_mul, abs_mul, abs_mul, abs_mul,
            abs_of_nonneg (tilePrestate_portP_bounds hpre a).2.2.1, abs_of_nonneg (tilePrestate_portP_bounds hpre b).2.2.1,
            abs_of_nonneg (show 0 ≤ F0 a p_bit from sq_nonneg _), abs_of_nonneg (show 0 ≤ F0 p_bit b from sq_nonneg _)]
          exact (mul_le_mul (hPP_le a b)
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hct2_D (show 0 ≤ F0 a p_bit from sq_nonneg _)) (show 0 ≤ F0 p_bit b from sq_nonneg _))
            (mul_nonneg (mul_nonneg (abs_nonneg _) (show 0 ≤ F0 a p_bit from sq_nonneg _)) (show 0 ≤ F0 p_bit b from sq_nonneg _))
            (sq_nonneg _)).trans_eq (by ring)
      · have hTab : T0 a b = 0 := by
          by_cases ha0 : 0 < tilePortMass2 T st a
          · exact tilePortT_eq_zero_of_mass_zero (Or.inr (le_antisymm (not_lt.mp fun hb => hm ⟨ha0, hb⟩) (tilePrestate_portP_bounds hpre b).1))
          · exact tilePortT_eq_zero_of_mass_zero (Or.inl (le_antisymm (not_lt.mp ha0) (tilePrestate_portP_bounds hpre a).1))
        rw [ite_eq_right (fun h => hm ⟨h.1, h.2.1⟩), hTab]; simp only [star_zero, mul_zero, zero_mul, Complex.zero_re, neg_zero, sub_self, abs_zero]
        exact mul_nonneg (sq_nonneg _) (add_nonneg (by split_ifs <;> first | exact mul_nonneg (mul_nonneg (by norm_num) (mul_nonneg (by linarith) hC_pos.le)) (sq_nonneg _) | exact le_rfl)
          (mul_nonneg (mul_nonneg (mul_nonneg (add_nonneg (sq_nonneg _) (by norm_num)) (div_nonneg (sq_nonneg _) ht_pos.le)) (sq_nonneg _)) (sq_nonneg _)))
    have hsum1 : ∑ b, (if a = p_bit then 2 * (C_cmax * C_pre) * F0 p_bit b else if b = p_bit then 2 * (C_cmax * C_pre) * F0 a p_bit else 0) ≤
        (if a ∈ B_x then 4 * (C_casc + C_cmax) * C_pre * C_B ^ 2 * T.t ^ (-6 * Freedman.uPar) * C_row else 0) +
        4 * (C_casc + C_cmax) * C_pre * C_B ^ 2 * T.t ^ (-6 * Freedman.uPar) * Fa_B := by
      have hge6 : 1 ≤ C_B ^ 2 * T.t ^ (-6 * Freedman.uPar) := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hCB) (hge1_u 6 (by norm_num))
      by_cases hap : a = p_bit
      · subst hap; rw [ite_eq_left hp_Bx]; simp only [↓reduceIte, ← Finset.mul_sum]
        have h1 := mul_le_mul_of_nonneg_left (her.2.2.1 p_bit) (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (mul_nonneg (by linarith : 0 ≤ C_cmax) hC_pos.le))
        have h2 := mul_le_mul_of_nonneg_left hge6 (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) (by linarith : 0 ≤ C_casc + C_cmax)) hC_pos.le) hCrow_pos.le)
        have h3 : 0 ≤ 4 * (C_casc + C_cmax) * C_pre * C_B ^ 2 * T.t ^ (-6 * Freedman.uPar) * Fa_B :=
          mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (by linarith)) hC_pos.le) (sq_nonneg _)) (Real.rpow_nonneg ht_pos.le _)) hFa_nn
        have h4 : 2 * (C_cmax * C_pre) * C_row ≤ 4 * (C_casc + C_cmax) * C_pre * C_row :=
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith : 2 * C_cmax ≤ 4 * (C_casc + C_cmax)) hC_pos.le) hCrow_pos.le).trans_eq' (by ring)
        linarith
      · simp only [hap, ↓reduceIte, Finset.sum_ite_eq', Finset.mem_univ]
        have h1 := mul_le_mul_of_nonneg_left hFp_le (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (mul_nonneg (by linarith : 0 ≤ C_cmax) hC_pos.le))
        have h2 := mul_le_mul_of_nonneg_left hge6 (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) (by linarith : 0 ≤ C_casc + C_cmax)) hC_pos.le) hFa_nn)
        have h3 : 0 ≤ if a ∈ B_x then 4 * (C_casc + C_cmax) * C_pre * C_B ^ 2 * T.t ^ (-6 * Freedman.uPar) * C_row else 0 := by
          split_ifs; exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (by linarith)) hC_pos.le) (sq_nonneg _)) (Real.rpow_nonneg ht_pos.le _)) hCrow_pos.le; exact le_rfl
        have h4 : 2 * (C_cmax * C_pre) * Fa_B ≤ 4 * (C_casc + C_cmax) * C_pre * Fa_B :=
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith : 2 * C_cmax ≤ 4 * (C_casc + C_cmax)) hC_pos.le) hFa_nn).trans_eq' (by ring)
        linarith
    have hsum2 : ∑ b, (C_cmax ^ 2 + 2) * (H.lam ^ 2 / T.t) * F0 a p_bit * F0 p_bit b ≤
        4 * (C_casc + C_cmax) ^ 2 * C_B ^ 3 * T.t ^ (-9 * Freedman.uPar) * (H.lam ^ 2 / T.t) * C_row * Fa_B := by
      rw [← Finset.mul_sum]
      have hge9 : 1 ≤ C_B ^ 3 * T.t ^ (-9 * Freedman.uPar) := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hCB) (hge1_u 9 (by norm_num))
      have hcc : C_cmax ^ 2 + 2 ≤ 4 * (C_casc + C_cmax) ^ 2 := by nlinarith
      have h1 := mul_le_mul (mul_le_mul_of_nonneg_left hFp_le (mul_nonneg (add_nonneg (sq_nonneg C_cmax) (by norm_num : (0 : ℝ) ≤ 2)) (div_nonneg (sq_nonneg H.lam) ht_pos.le)))
        (her.2.2.1 p_bit) (Finset.sum_nonneg fun _ _ => sq_nonneg _) (mul_nonneg (mul_nonneg (add_nonneg (sq_nonneg C_cmax) (by norm_num : (0 : ℝ) ≤ 2)) (div_nonneg (sq_nonneg H.lam) ht_pos.le)) hFa_nn)
      have h2 := mul_le_mul hcc hge9 zero_le_one (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) (sq_nonneg _))
      have h3 := mul_le_mul_of_nonneg_right h2 (mul_nonneg (mul_nonneg (div_nonneg (sq_nonneg H.lam) ht_pos.le) hCrow_pos.le) hFa_nn)
      calc _ ≤ (C_cmax ^ 2 + 2) * (H.lam ^ 2 / T.t) * Fa_B * C_row := h1
        _ = (C_cmax ^ 2 + 2) * 1 * ((H.lam ^ 2 / T.t) * C_row * Fa_B) := by ring
        _ ≤ 4 * (C_casc + C_cmax) ^ 2 * (C_B ^ 3 * T.t ^ (-9 * Freedman.uPar)) * ((H.lam ^ 2 / T.t) * C_row * Fa_B) := h3
        _ = _ := by ring
    refine (Finset.sum_le_sum fun b _ => hent b).trans ?_
    rw [← Finset.mul_sum, Finset.sum_add_distrib]
    refine (mul_le_mul_of_nonneg_left (add_le_add hsum1 hsum2) (sq_nonneg P_max)).trans ?_
    have hnn1 : 0 ≤ if a ∈ B_x then P_max ^ 2 * ((C_cmax ^ 2 + 2) * (H.lam ^ 2 / T.t) * C_pre ^ 2 * T.t * C_row) else 0 := by
      split_ifs; exact mul_nonneg (sq_nonneg _) (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (add_nonneg (sq_nonneg _) (by norm_num)) (div_nonneg (sq_nonneg _) ht_pos.le)) (sq_nonneg _)) ht_pos.le) hCrow_pos.le); exact le_rfl
    have hnn2 : 0 ≤ (P_max ^ 2 * ((C_cmax ^ 2 + 2) * (H.lam ^ 2 / T.t) * (2 * C_B * C_pre ^ 2 * T.t ^ (1 - 3 * Freedman.uPar))) +
        (2 * P_max ^ 2 + 8 * P_max ^ 4 / P_min ^ 2) * C_B * T.t ^ (-3 * Freedman.uPar) * C_row) * Fa_B :=
      mul_nonneg (add_nonneg (mul_nonneg (sq_nonneg _) (mul_nonneg (mul_nonneg (add_nonneg (sq_nonneg _) (by norm_num)) (div_nonneg (sq_nonneg _) ht_pos.le))
        (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (sq_nonneg _)) (Real.rpow_nonneg ht_pos.le _))))
        (mul_nonneg (mul_nonneg (mul_nonneg (add_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (div_nonneg (mul_nonneg (by norm_num) (pow_nonneg hPmax_pos.le 4)) (sq_nonneg _))) (by linarith)) (Real.rpow_nonneg ht_pos.le _)) hCrow_pos.le)) hFa_nn
    have hif_mul : P_max ^ 2 * (if a ∈ B_x then 4 * (C_casc + C_cmax) * C_pre * C_B ^ 2 * T.t ^ (-6 * Freedman.uPar) * C_row else 0) +
        (if a ∈ B_x then P_max ^ 2 * ((C_cmax ^ 2 + 2) * (H.lam ^ 2 / T.t) * C_pre ^ 2 * T.t * C_row) else 0) =
        if a ∈ B_x then P_max ^ 2 * (4 * (C_casc + C_cmax) * C_pre * C_B ^ 2 * T.t ^ (-6 * Freedman.uPar) * C_row +
          (C_cmax ^ 2 + 2) * (H.lam ^ 2 / T.t) * C_pre ^ 2 * T.t * C_row) else 0 := by
      by_cases h : a ∈ B_x <;> simp [h]; ring
    linarith

/-- Late-cascade error-sum bound for `step_L_drift_unstopped` (split out to keep heartbeat count low). -/
private lemma step_L_drift_unstopped_E {B_cap : ℕ} {C_pre A_pass C_ward C_c1 C_c2 C_cmax C_B0 C_casc0 C_B C_casc M_c : ℝ}
    (hC_pre : 1 ≤ C_pre)
    (hCB1 : 1 ≤ C_B) (hCB_ge0 : C_B0 ≤ C_B) (hCB_ge3 : (4 * (B_cap : ℝ) + 5) ^ 3 ≤ C_B)
    (hCc1' : 1 ≤ C_casc) (hCc_ge0 : C_casc0 ≤ C_casc) (hMc1 : 1 ≤ M_c) (hMc_ge : C_cmax ≤ M_c)
    {T : TileConfig P H s l} (st0 : GlobalStageState H.L) (initSign : Torus3D H.L → Bool)
    (hB_le : T.B_cap ≤ B_cap) (ht1 : T.t ≤ 1) (hlam1 : H.lam ≤ 1)
    (k : ℕ) (hk : k < T.numSlots) (ω0 : TileOmega P H T)
    (hns : (runTilePrefix T st0 initSign A_pass k ω0).stopped = false)
    (hpre : TilePrestateCond P H T A_pass C_pre (runTilePrefix T st0 initSign A_pass k ω0))
    (hcm_all : ∀ {x : Torus3D H.L}, let st := runTilePrefix T st0 initSign A_pass k ω0
      x ∈ st.remSlots → x ∈ st.curSt.activeSet → x ∈ T.Q_tile → ∀ (hx_Q0 : x ∈ T.Q_0),
      let p_bit := bitPortOf T x hx_Q0; let T0 := tilePortT T st; let K0 := TrialUpdates.entryK T0; let F0 := TrialUpdates.entryF T0; let P0 := tilePortP T st
      let P_min := Real.sqrt (min P.q P.w) * (P.c_r / P.C_A)
      let D_xx : ℝ := ∑ q ∈ Finset.univ.erase p_bit, P0 p_bit * P0 q * F0 p_bit q
      (1 - K0 p_bit p_bit ≠ 0) ∧ D_xx ≠ 0 ∧ |P0 p_bit ^ 2 / D_xx - 1| ≤ (2 * C_ward / P_min) * T.t ^ Freedman.aStarPar ∧ |P0 p_bit ^ 2 / D_xx| ≤ 2 ∧
      (((st.curSt.site x).kind = .auxiliary ∨ T.allAux = true) →
        let c_aux : Bool → ℂ := fun ξ => (auxSlotUpdate P T.t (st.curSt.site x) ξ (st.fullG x x)).2.2 / ((Real.sqrt (P.w * T.t) : ℝ) : ℂ)
        (∀ ξ : Bool, 1 / 2 ≤ ‖1 + (((Anderson3D.signVal ξ * Real.sqrt (P.w * T.t) : ℝ) : ℂ) +
          ((P.w * T.t : ℝ) : ℂ) * (st.curSt.site x).rExact / ((st.curSt.site x).ℓ : ℂ)) * tilePhysW T st x x‖) ∧
        ‖((2⁻¹ : ℝ) : ℂ) * (c_aux true + c_aux false)‖ ≤ C_c1 * Real.sqrt T.t * T.t ^ Freedman.aStarPar ∧
        |(2⁻¹ : ℝ) * (‖c_aux true‖ ^ 2 + ‖c_aux false‖ ^ 2) - 1| ≤ C_c2 * T.t ^ Freedman.aStarPar) ∧
      (((st.curSt.site x).kind = .coupled ∧ T.allAux = false) →
        let c_id : Bool → ℂ := fun fl =>
          (((coupledSlotUpdate P H s (st.curSt.site x) (st.savedSign x) fl).2.2.1 : ℂ) /
            (1 + ((coupledSlotUpdate P H s (st.curSt.site x) (st.savedSign x) fl).2.2.1 : ℂ) * tileDiagU T st x)) / ((Real.sqrt (P.w * T.t) : ℝ) : ℂ)
        (∀ fl : Bool,
          let upd := coupledSlotUpdate P H s (st.curSt.site x) (st.savedSign x) fl
          1 / 2 ≤ ‖1 - (upd.2.2.1 : ℂ) * (st.curSt.site x).rExact‖ ∧
          1 / 2 ≤ ‖1 + (upd.2.2.1 : ℂ) * tileDiagU T st x‖) ∧
        ‖c_id true‖ ≤ C_cmax * (H.lam / Real.sqrt T.t) ∧
        ‖∑ fl : Bool, (Replay.flipStepWeight P.q s fl : ℂ) * c_id fl‖ ≤ C_c1 * Real.sqrt T.t * T.t ^ Freedman.aStarPar ∧
        |(∑ fl : Bool, Replay.flipStepWeight P.q s fl * ‖c_id fl‖ ^ 2) - 1| ≤ C_c2 * T.t ^ Freedman.aStarPar))
    (hcp_all : T.isLate = true → 1 ≤ s → T.allAux = false →
      ∀ {x : Torus3D H.L} {ω' : TileOmega P H T},
      let st := runTilePrefix T st0 initSign A_pass k ω0
      x ∈ st.remSlots → x ∈ st.curSt.activeSet → (st.curSt.site x).kind = .coupled →
      x ∈ T.Q_tile → (hx_Q0 : x ∈ T.Q_0) →
      let elig := st.curSt.activeSet \ st.curSt.pendingSet
      let finSign := omegaFinalSign T st.savedSign ω'
      let cs := bfsCascade T.B_cap T.R0 elig st.savedSign finSign x
      let Z := cs.queried
      let dZ : Torus3D H.L → ℂ := fun z => if z ∈ Z then ((P.σ * Anderson3D.signVal (finSign z) : ℝ) : ℂ) - tilePhysDiag T st z else 0
      let siteNew : Torus3D H.L → SiteData := fun i =>
        if i ∈ Z then { (st.curSt.site i) with kind := .terminal, a := P.σ * Anderson3D.signVal (finSign i), clockIdx := H.m } else st.curSt.site i
      let V_Z : Finset (PortIdx T) := Finset.univ.filter fun p : PortIdx T => portSite T p ∈ Z ∧ 0 < tilePortMass2 T st p
      (∀ z ∈ cs.marked, ∀ i ∈ st.curSt.activeSet \ Z, T.R0 < ResetGeom.torusLinfDist H.L z i) →
      cs.aborted = false →
      ∀ (preNext : TileExecState P H T),
        preNext.curSt = { st.curSt with site := siteNew } →
        preNext.portMass = (fun i => if i ∈ Z then 0 else st.portMass i) →
        preNext.sqrtA = st.sqrtA →
        preNext.fullG = woodburyUpdateRes st.fullG Z dZ →
        (∀ i : Torus3D H.L, i ≠ x → (i ∈ preNext.remSlots ↔ i ∈ st.remSlots)) →
      ∃ (rep : Torus3D H.L → PortIdx T) (C_port : {z // z ∈ Z} → {z // z ∈ Z} → ℂ),
        (x ∈ Z ∧ (Z.card : ℝ) ≤ C_B0 * T.t ^ (-3 * Freedman.uPar) ∧ (V_Z.card : ℝ) ≤ 2 * C_B0 * T.t ^ (-3 * Freedman.uPar)) ∧
        (rep x = bitPortOf T x hx_Q0 ∧ ∀ z ∈ Z, portSite T (rep z) = z ∧ rep z ∈ V_Z) ∧
        ((∀ u : PortIdx T, (0 < tilePortMass2 T preNext u ∧ u ∉ V_Z) ↔ (0 < tilePortMass2 T st u ∧ portSite T u ∈ st.curSt.activeSet \ Z)) ∧
          (∀ u : PortIdx T, 0 < tilePortMass2 T preNext u → u ∉ V_Z → tilePortP T preNext u = tilePortP T st u) ∧
          (∀ a b : PortIdx T, 0 < tilePortMass2 T preNext a → 0 < tilePortMass2 T preNext b → a ∉ V_Z → b ∉ V_Z →
            tilePortT T preNext a b - tilePortT T st a b =
              -∑ z : {z // z ∈ Z}, ∑ z' : {z // z ∈ Z}, C_port z z' * tilePortT T st a (rep z.1) * tilePortT T st (rep z'.1) b) ∧
          (∀ z z' : {z // z ∈ Z}, C_port z' z = C_port z z')) ∧
        ((∀ z z' : {z // z ∈ Z}, ‖C_port z z'‖ ≤ C_casc0 * (H.lam / Real.sqrt T.t)) ∧
          (∀ z z' : {z // z ∈ Z}, (z.1 ∉ cs.marked ∨ z'.1 ∉ cs.marked) → ‖C_port z z'‖ ≤ C_casc0) ∧
          ((cs.marked = {x} ∧ finSign x = !(st.savedSign x) ∧ ∀ z ∈ Z, z ≠ x → finSign z = st.savedSign z) →
            ∀ (hxZ : x ∈ Z), ‖C_port ⟨x, hxZ⟩ ⟨x, hxZ⟩ - (((coupledSlotUpdate P H s (st.curSt.site x) (st.savedSign x) true).2.2.1 : ℂ) /
              (1 + ((coupledSlotUpdate P H s (st.curSt.site x) (st.savedSign x) true).2.2.1 : ℂ) * tileDiagU T st x)) / ((Real.sqrt (P.w * T.t) : ℝ) : ℂ)‖ ≤
              C_casc0 * (Z.card : ℝ))) ∧
        (let w0 : PortIdx T → PortIdx T → ℝ := fun a b => tilePortP T st a * tilePortP T st b * TrialUpdates.entryF (tilePortT T st) a b
         let MD : Matrix {v // v ∈ V_Z} {v // v ∈ V_Z} ℝ := fun u v => TrialUpdates.graphLaplacian w0 u.1 v.1
         let P_min := Real.sqrt (min P.q P.w) * (P.c_r / P.C_A)
         MD * MD⁻¹ = 1 ∧ ∀ a b : {v // v ∈ V_Z}, |MD⁻¹ a b| ≤ 4 / P_min ^ 2))
    (ξ : Bool) :
    let st := runTilePrefix T st0 initSign A_pass k ω0
    let hlen := (runTilePrefix_remSlots_invariants T st0 initSign A_pass k ω0).1 hns hk.le
    let hQ0_all : ∀ idx : Fin (T.numSlots - k), st.remSlots[idx.val]'(by rw [hlen]; exact idx.isLt) ∈ T.Q_0 := fun idx =>
      ((tile_step_increment_cases T st0 initSign A_pass k hk ω0).2 hns idx true (fun c => ω0 c.1)).1.2.2
    let pOf : Fin (T.numSlots - k) → PortIdx T := fun idx => bitPortOf T (st.remSlots[idx.val]'(by rw [hlen]; exact idx.isLt)) (hQ0_all idx)
    let T0 := tilePortT T st; let F0 := TrialUpdates.entryF T0; let P0 := tilePortP T st
    let D_of : PortIdx T → ℝ := fun p => ∑ q ∈ Finset.univ.erase p, P0 p * P0 q * F0 p q
    let P_max := P.C_r / P.c_A; let P_min := Real.sqrt (min P.q P.w) * (P.c_r / P.C_A)
    let C_row : ℝ := 4 * (2 * P.C_A ^ 2 * (C_pre + P.C_r) / (P.q * P.c_r * P.c_A) + 2 * P.C_r ^ 2)
    let C_T : ℝ := 2 * (P.C_A / (P.q * P.c_r) + P.C_r)
    let Δ := fun ω => (runTilePrefix T st0 initSign A_pass (k + 1) ω).recL - (runTilePrefix T st0 initSign A_pass k ω).recL
    let Srest := stepRestCoords T st0 initSign A_pass k hk ω0
    let E_slot : Fin (T.numSlots - k) →
        ((c : {c // c ∈ Srest}) → TileVal H.L T.numSlots T.U_phys (H.m - s) c.1) → Matrix (PortIdx T) (PortIdx T) ℂ :=
      fun idx u =>
        let x := st.remSlots[idx.val]'(by rw [hlen]; exact idx.isLt)
        if (st.curSt.site x).kind = .coupled ∧ T.allAux = false ∧ T.isLate = true ∧ 1 ≤ s ∧
            omegaNextFlip T (stepOverride T st0 initSign A_pass k hk ω0 idx ξ u) x = true then
          let c_t := (((coupledSlotUpdate P H s (st.curSt.site x) (st.savedSign x) true).2.2.1 : ℂ) /
            (1 + ((coupledSlotUpdate P H s (st.curSt.site x) (st.savedSign x) true).2.2.1 : ℂ) * tileDiagU T st x)) / ((Real.sqrt (P.w * T.t) : ℝ) : ℂ)
          Δ (stepOverride T st0 initSign A_pass k hk ω0 idx ξ u) - rieszLMat T (singleSlotLWeight T st (pOf idx) c_t (D_of (pOf idx)))
        else 0
    ‖∑ idx : Fin (T.numSlots - k), ∑ u, (∏ c, (tileP T).margin c.1 (u c)) • E_slot idx u‖ ≤
      (8 * P_max ^ 2 * C_row * C_T * (8 * C_casc * C_B ^ 2 + 16 * (C_casc + M_c) * C_B ^ 3) +
        640 * (P_max ^ 2 + P_max ^ 4 / P_min ^ 2) * (C_casc + M_c) ^ 2 * C_pre ^ 2 * C_B ^ 5 * (C_row ^ 2 + C_row + 1)) * T.t ^ Freedman.aStarPar := by
  intro st hlen hQ0_all pOf T0 F0 P0 D_of P_max P_min C_row C_T Δ Srest E_slot
  classical
  have ht_pos := T.t_pos
  have hCA := lt_of_lt_of_le P.hcA_pos P.hcA_le
  have hCr := lt_of_lt_of_le P.hcr_pos P.hcr_le; have hPmax_pos : 0 < P_max := div_pos hCr P.hcA_pos
  have hCrow_pos : 0 < C_row := by have := P.hq0; have := P.hcr_pos; have := P.hcA_pos; positivity
  have hCT_pos : 0 < C_T := by have := P.hq0; have := P.hcr_pos; positivity
  have htile_all : ∀ idx : Fin (T.numSlots - k), st.remSlots[idx.val]'(by rw [hlen]; exact idx.isLt) ∈ T.Q_tile := fun idx =>
    ((tile_step_increment_cases T st0 initSign A_pass k hk ω0).2 hns idx true (fun c => ω0 c.1)).1.2.1
  by_cases hlt_all : T.isLate = true ∧ 1 ≤ s ∧ T.allAux = false
  · obtain ⟨hlate, hs1, ha_f⟩ := hlt_all
    have hlam_pos : 0 < H.lam := lt_trans (Real.rpow_pos_of_pos ht_pos _) (of_decide_eq_true hlate)
    have hdata : ∀ (idx : Fin (T.numSlots - k)) u, ∃ (M0 : Matrix (PortIdx T) (PortIdx T) ℂ) (wR : PortIdx T → PortIdx T → ℝ),
        let x := st.remSlots[idx.val]'(by rw [hlen]; exact idx.isLt)
        let ω' := stepOverride T st0 initSign A_pass k hk ω0 idx ξ u
        let isE2 := omegaNextFlip T ω' x = true ∧ (omegaFinalSign T st.savedSign ω' x = st.savedSign x ∨
          ∃ z ∈ st.curSt.activeSet, z ≠ x ∧ ResetGeom.torusLinfDist H.L x z ≤ (T.B_cap + 1) * T.R0 ∧
            omegaFinalSign T st.savedSign ω' z ≠ st.savedSign z)
        let B_x := Finset.univ.filter fun p : PortIdx T => ResetGeom.torusLinfDist H.L x (portSite T p) ≤ (T.B_cap + 1) * T.R0
        M0ᵀ = M0 ∧
        (∀ p q, M0 p q ≠ 0 → (st.curSt.site x).kind = .coupled ∧ omegaNextFlip T ω' x = true ∧
          ResetGeom.torusLinfDist H.L x (portSite T p) ≤ (T.B_cap + 1) * T.R0 ∧
          ResetGeom.torusLinfDist H.L x (portSite T q) ≤ (T.B_cap + 1) * T.R0) ∧
        ((¬ isE2 → TrialUpdates.RowSumLe M0 (4 * C_casc * C_B * T.t ^ (-3 * Freedman.uPar))) ∧
          TrialUpdates.RowSumLe M0 (2 * (C_casc + M_c) * C_B * T.t ^ (-3 * Freedman.uPar) * (H.lam / Real.sqrt T.t))) ∧
        (∀ a b, wR b a = wR a b) ∧
        E_slot idx u = rieszLMat T (fun a b => P0 a * P0 b * (star (T0 a b) * (T0 * M0 * T0) a b).re) + rieszLMat T wR ∧
        (¬ ((st.curSt.site x).kind = .coupled ∧ omegaNextFlip T ω' x = true) → ∀ a b, wR a b = 0) ∧
        (∀ a, ((st.curSt.site x).kind = .coupled → omegaNextFlip T ω' x = true → ¬ isE2 →
          ∑ b, |wR a b| ≤
            (if a ∈ B_x then P_max ^ 2 * (4 * (C_casc + M_c) * C_pre * C_B ^ 2 * T.t ^ (-6 * Freedman.uPar) * C_row +
              (M_c ^ 2 + 2) * (H.lam ^ 2 / T.t) * C_pre ^ 2 * T.t * C_row) else 0) +
            (P_max ^ 2 * (4 * (C_casc + M_c) * C_pre * C_B ^ 2 * T.t ^ (-6 * Freedman.uPar) +
              (M_c ^ 2 + 2) * (H.lam ^ 2 / T.t) * (2 * C_B * C_pre ^ 2 * T.t ^ (1 - 3 * Freedman.uPar)) +
              4 * (C_casc + M_c) ^ 2 * C_B ^ 3 * T.t ^ (-9 * Freedman.uPar) * (H.lam / Real.sqrt T.t) * C_row) +
              (2 * P_max ^ 2 + 8 * P_max ^ 4 / P_min ^ 2) * C_B * T.t ^ (-3 * Freedman.uPar) * C_row) * ∑ p ∈ B_x, F0 a p) ∧
          ((st.curSt.site x).kind = .coupled → omegaNextFlip T ω' x = true →
          ∑ b, |wR a b| ≤
            (if a ∈ B_x then P_max ^ 2 * (4 * (C_casc + M_c) * C_pre * C_B ^ 2 * T.t ^ (-6 * Freedman.uPar) * C_row +
              (M_c ^ 2 + 2) * (H.lam ^ 2 / T.t) * C_pre ^ 2 * T.t * C_row) else 0) +
            (P_max ^ 2 * (4 * (C_casc + M_c) * C_pre * C_B ^ 2 * T.t ^ (-6 * Freedman.uPar) +
              (M_c ^ 2 + 2) * (H.lam ^ 2 / T.t) * (2 * C_B * C_pre ^ 2 * T.t ^ (1 - 3 * Freedman.uPar)) +
              4 * (C_casc + M_c) ^ 2 * C_B ^ 3 * T.t ^ (-9 * Freedman.uPar) * (H.lam ^ 2 / T.t) * C_row) +
              (2 * P_max ^ 2 + 8 * P_max ^ 4 / P_min ^ 2) * C_B * T.t ^ (-3 * Freedman.uPar) * C_row) * ∑ p ∈ B_x, F0 a p)) := by
      intro idx u
      set x := st.remSlots[idx.val]'(by rw [hlen]; exact idx.isLt)
      set ω' := stepOverride T st0 initSign A_pass k hk ω0 idx ξ u
      by_cases hc : (st.curSt.site x).kind = .coupled ∧ omegaNextFlip T ω' x = true
      · have hx_rem := List.getElem_mem (by rw [hlen]; exact idx.isLt)
        have hx_act : x ∈ st.curSt.activeSet := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hc.1]; decide⟩
        have hcm := hcm_all hx_rem hx_act (htile_all idx) (hQ0_all idx)
        have hct_bd := (hcm.2.2.2.2.2 ⟨hc.1, ha_f⟩).2.1.trans (mul_le_mul_of_nonneg_right hMc_ge (div_nonneg hlam_pos.le (Real.sqrt_nonneg _)))
        have hE_eq : E_slot idx u = Δ ω' - rieszLMat T (singleSlotLWeight T st (pOf idx)
            ((((coupledSlotUpdate P H s (st.curSt.site x) (st.savedSign x) true).2.2.1 : ℂ) /
              (1 + ((coupledSlotUpdate P H s (st.curSt.site x) (st.savedSign x) true).2.2.1 : ℂ) * tileDiagU T st x)) / ((Real.sqrt (P.w * T.t) : ℝ) : ℂ))
            (D_of (pOf idx))) := by dsimp only [E_slot]; exact ite_eq_left ⟨hc.1, ha_f, hlate, hs1, hc.2⟩
        have hrev_br := ((tile_step_increment_cases T st0 initSign A_pass k hk ω0).2 hns idx ξ u).2.2.2.2 hc.1 ha_f hlate hs1 hc.2
        have hpr2 := (rest_prob_phys0_and_late_E2 T st0 initSign A_pass k hk ω0 hns idx ξ hx_rem hx_act).2 hlate hs1
        set cs := bfsCascade T.B_cap T.R0 (st.curSt.activeSet \ st.curSt.pendingSet) st.savedSign (omegaFinalSign T st.savedSign ω') x
        cases hab : cs.aborted
        · obtain ⟨preN, h1, h2, h3, h4, h5, _, hLeq⟩ := hrev_br.2 hab
          have hdist := bfsCascade_marked_dist_survivor T st0 initSign A_pass k ω0 x hx_rem hc.1 _ hab
          obtain ⟨rep, C_port, ⟨hxZ, hZc, hVZc⟩, ⟨hrepx, hrepV⟩, ⟨hsurv, hPeq, hTeq, hCsym⟩, ⟨hCany, hCunm, hCpert⟩, hDinv⟩ :=
            hcp_all hlate hs1 ha_f hx_rem hx_act hc.1 (htile_all idx) (hQ0_all idx) hdist hab preN h1 h2 h3 h4 h5
          have hbi := bfsCascade_invariants T.B_cap T.R0 (le_trans (by norm_num) T.hB_ge) (st.curSt.activeSet \ st.curSt.pendingSet) st.savedSign (omegaFinalSign T st.savedSign ω') x
          have hpert' : ¬ (omegaNextFlip T ω' x = true ∧ (omegaFinalSign T st.savedSign ω' x = st.savedSign x ∨
              ∃ z ∈ st.curSt.activeSet, z ≠ x ∧ ResetGeom.torusLinfDist H.L x z ≤ (T.B_cap + 1) * T.R0 ∧
                omegaFinalSign T st.savedSign ω' z ≠ st.savedSign z)) →
              cs.marked = {x} ∧ ‖C_port ⟨x, hxZ⟩ ⟨x, hxZ⟩ - (((coupledSlotUpdate P H s (st.curSt.site x) (st.savedSign x) true).2.2.1 : ℂ) /
                (1 + ((coupledSlotUpdate P H s (st.curSt.site x) (st.savedSign x) true).2.2.1 : ℂ) * tileDiagU T st x)) / ((Real.sqrt (P.w * T.t) : ℝ) : ℂ)‖ ≤ C_casc * (cs.queried.card : ℝ) := fun hne2 =>
            let hne := hpr2.2.2 ω' hc.2 hne2
            ⟨hne.2.1, (hCpert ⟨hne.2.1, hne.2.2.1, hne.2.2.2⟩ hxZ).trans (mul_le_mul_of_nonneg_right hCc_ge0 (Nat.cast_nonneg _))⟩
          obtain ⟨M0, wR, hM0s, hM0supp, hM0rc, hwRs, hLsp, hRbd⟩ :=
            step_L_casc_err_M0_R0 hC_pre hCB1 hCc1' hMc1 hpre ht1 hlam1 hlate (hQ0_all idx) hxZ hbi.2.1
              (hZc.trans (mul_le_mul_of_nonneg_right hCB_ge0 (Real.rpow_nonneg ht_pos.le _)))
              (hVZc.trans (by nlinarith [Real.rpow_nonneg ht_pos.le (-3 * Freedman.uPar)]))
              (fun u => by simp) hrepx hrepV hsurv hPeq hTeq hCsym
              (fun z z' => (hCany z z').trans (mul_le_mul_of_nonneg_right hCc_ge0 (div_nonneg hlam_pos.le (Real.sqrt_nonneg _))))
              (fun z z' hor => (hCunm z z' hor).trans hCc_ge0) hpert' hDinv hct_bd hcm.2.2.2.1
          have hΔL : Δ ω' = localLIncrement T st preN (Finset.univ.filter fun p : PortIdx T => portSite T p ∈ cs.queried ∧ 0 < tilePortMass2 T st p) := hLeq
          exact ⟨M0, wR, hM0s, fun p q hne => ⟨hc.1, hc.2, (hM0supp p q hne).1, (hM0supp p q hne).2⟩, hM0rc, hwRs,
            by rw [hE_eq, hΔL]; exact hLsp, fun hn => absurd hc hn, fun a => ⟨fun _ _ hne2 => (hRbd a).1 hne2, fun _ _ => (hRbd a).2⟩⟩
        · have hL0 : Δ ω' = 0 := (hrev_br.1 hab).2
          have hisE2 : omegaNextFlip T ω' x = true ∧ (omegaFinalSign T st.savedSign ω' x = st.savedSign x ∨
              ∃ z ∈ st.curSt.activeSet, z ≠ x ∧ ResetGeom.torusLinfDist H.L x z ≤ (T.B_cap + 1) * T.R0 ∧
                omegaFinalSign T st.savedSign ω' z ≠ st.savedSign z) := by
            by_contra hne2; have := (hpr2.2.2 ω' hc.2 hne2).1; rw [hab] at this; exact Bool.noConfusion this
          obtain ⟨M0, wR, hM0s, hM0supp, hM0rc, hwRs, hLsp, hRbd⟩ :=
            step_L_drift_aborted_ok hC_pre hCB1 hCc1' hMc1 hpre ht1 hlam1 hlate (hQ0_all idx) hct_bd hcm.2.2.2.1
          exact ⟨M0, wR, hM0s, fun p q hne => ⟨hc.1, hc.2, (hM0supp p q hne).1, (hM0supp p q hne).2⟩,
            ⟨fun hne2 => absurd hisE2 hne2, hM0rc⟩, hwRs, by rw [hE_eq, hL0]; exact hLsp, fun hn => absurd hc hn,
            fun a => ⟨fun _ _ hne2 => absurd hisE2 hne2, fun _ _ => hRbd a⟩⟩
      · refine ⟨0, fun _ _ => 0, Matrix.transpose_zero, fun p q hne => by simp only [Matrix.zero_apply, ne_eq, not_true_eq_false] at hne,
          ⟨fun _ p => by simp only [Matrix.zero_apply, norm_zero, Finset.sum_const_zero]; exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (by linarith)) (Real.rpow_nonneg ht_pos.le _),
            fun p => by simp only [Matrix.zero_apply, norm_zero, Finset.sum_const_zero]; exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (by linarith)) (Real.rpow_nonneg ht_pos.le _)) (div_nonneg hlam_pos.le (Real.sqrt_nonneg _))⟩,
          fun _ _ => rfl, ?_, fun _ _ _ => rfl, fun a => ⟨fun h1 h2 => absurd ⟨h1, h2⟩ hc, fun h1 h2 => absurd ⟨h1, h2⟩ hc⟩⟩
        dsimp only [E_slot]; rw [ite_eq_right (fun h => hc ⟨h.1, h.2.2.2.2⟩)]
        simp [rieszLMat_zero]
    let M_slot := fun idx u => (hdata idx u).choose
    let wR_slot := fun idx u => (hdata idx u).choose_spec.choose
    have hM_lin := step_L_drift_casc_lin_le hC_pre hCB1 (by linarith) (by linarith) st0 initSign k hk ω0 hns hpre hB_le hCB_ge3 ht1 hlate hs1 ξ M_slot
      (fun idx u => (hdata idx u).choose_spec.choose_spec.1)
      (fun idx u p q hne => (hdata idx u).choose_spec.choose_spec.2.1 p q hne)
      (fun idx u => (hdata idx u).choose_spec.choose_spec.2.2.1)
    have hR_rem := step_L_drift_casc_rem_le hC_pre hCB1 hCc1' hMc1 st0 initSign k hk ω0 hns hpre hB_le hCB_ge3 ht1 hlam1 hlate hs1 ξ wR_slot
      (fun idx u => (hdata idx u).choose_spec.choose_spec.2.2.2.1)
      (fun idx u => (hdata idx u).choose_spec.choose_spec.2.2.2.2.2.1)
      (fun idx u a h1 h2 h3 => ((hdata idx u).choose_spec.choose_spec.2.2.2.2.2.2 a).1 h1 h2 h3)
      (fun idx u a h1 h2 => ((hdata idx u).choose_spec.choose_spec.2.2.2.2.2.2 a).2 h1 h2)
    have hsum_eq : ∑ idx : Fin (T.numSlots - k), ∑ u, (∏ c, (tileP T).margin c.1 (u c)) • E_slot idx u =
        rieszLMat T (fun a b => P0 a * P0 b * (star (T0 a b) * (T0 * (∑ idx, ∑ u, (∏ c, (tileP T).margin c.1 (u c)) • M_slot idx u) * T0) a b).re) +
        rieszLMat T (fun a b => ∑ idx, ∑ u, (∏ c, (tileP T).margin c.1 (u c)) * wR_slot idx u a b) := by
      have hlin_eq : rieszLMat T (fun a b => P0 a * P0 b * (star (T0 a b) * (T0 * (∑ idx, ∑ u, (∏ c, (tileP T).margin c.1 (u c)) • M_slot idx u) * T0) a b).re) =
          ∑ idx, ∑ u, (∏ c, (tileP T).margin c.1 (u c)) • rieszLMat T (fun a b => P0 a * P0 b * (star (T0 a b) * (T0 * M_slot idx u * T0) a b).re) := by
        simp_rw [← rieszLMat_smul, ← rieszLMat_sum]; congr 1; ext a b
        simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.sum_apply, Matrix.smul_apply, Complex.real_smul]
        simp_rw [Finset.mul_sum, Complex.re_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun idx _ => Finset.sum_congr rfl fun u _ => ?_
        rw [show star (T0 a b) * (((∏ c, (tileP T).margin c.1 (u c) : ℝ) : ℂ) * (T0 * M_slot idx u * T0) a b) =
          ((∏ c, (tileP T).margin c.1 (u c) : ℝ) : ℂ) * (star (T0 a b) * (T0 * M_slot idx u * T0) a b) by ring, Complex.re_ofReal_mul]; ring
      have hrem_eq : rieszLMat T (fun a b => ∑ idx, ∑ u, (∏ c, (tileP T).margin c.1 (u c)) * wR_slot idx u a b) =
          ∑ idx, ∑ u, (∏ c, (tileP T).margin c.1 (u c)) • rieszLMat T (wR_slot idx u) := by
        simp_rw [← rieszLMat_smul, ← rieszLMat_sum]
      rw [hlin_eq, hrem_eq, ← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun idx _ => ?_
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun u _ => ?_
      rw [← smul_add, (hdata idx u).choose_spec.choose_spec.2.2.2.2.1]
    rw [hsum_eq]; exact (norm_add_le _ _).trans (by linarith)
  · have hE0 : ∀ idx u, E_slot idx u = 0 := fun idx u => by dsimp only [E_slot]; exact ite_eq_right fun h => hlt_all ⟨h.2.2.1, h.2.2.2.1, h.2.1⟩
    simp only [hE0, smul_zero, Finset.sum_const_zero, norm_zero]
    exact mul_nonneg (add_nonneg
      (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) hCrow_pos.le) hCT_pos.le)
        (add_nonneg (mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (sq_nonneg _)) (mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (pow_nonneg (by linarith) 3))))
      (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (add_nonneg (sq_nonneg _) (div_nonneg (pow_nonneg hPmax_pos.le 4) (sq_nonneg _)))) (sq_nonneg _)) (sq_nonneg _)) (pow_nonneg (by linarith) 5)) (add_nonneg (add_nonneg (sq_nonneg _) hCrow_pos.le) zero_le_one)))
      (Real.rpow_nonneg ht_pos.le _)

/-- Unstopped one-step `L` drift sum operator norm bound (`step_L_drift_unstopped`). -/
lemma step_L_drift_unstopped {B_cap : ℕ} {C_pre A_pass C_ward C_c1 C_c2 C_cmax C_B0 C_casc0 C_B C_casc M_c : ℝ}
    (hC_pre : 1 ≤ C_pre) (hCw : 0 < C_ward) (hCc1 : 0 < C_c1) (hCc2 : 0 < C_c2)
    (hCB1 : 1 ≤ C_B) (hCB_ge0 : C_B0 ≤ C_B) (hCB_ge3 : (4 * (B_cap : ℝ) + 5) ^ 3 ≤ C_B)
    (hCc1' : 1 ≤ C_casc) (hCc_ge0 : C_casc0 ≤ C_casc) (hMc1 : 1 ≤ M_c) (hMc_ge : C_cmax ≤ M_c)
    {T : TileConfig P H s l} (st0 : GlobalStageState H.L) (initSign : Torus3D H.L → Bool)
    (hB_le : T.B_cap ≤ B_cap) (ht1 : T.t ≤ 1) (hlam1 : H.lam ≤ 1)
    (k : ℕ) (hk : k < T.numSlots) (ω0 : TileOmega P H T)
    (hns : (runTilePrefix T st0 initSign A_pass k ω0).stopped = false)
    (hpre : TilePrestateCond P H T A_pass C_pre (runTilePrefix T st0 initSign A_pass k ω0))
    (hcm_all : ∀ {x : Torus3D H.L}, let st := runTilePrefix T st0 initSign A_pass k ω0
      x ∈ st.remSlots → x ∈ st.curSt.activeSet → x ∈ T.Q_tile → ∀ (hx_Q0 : x ∈ T.Q_0),
      let p_bit := bitPortOf T x hx_Q0; let T0 := tilePortT T st; let K0 := TrialUpdates.entryK T0; let F0 := TrialUpdates.entryF T0; let P0 := tilePortP T st
      let P_min := Real.sqrt (min P.q P.w) * (P.c_r / P.C_A)
      let D_xx : ℝ := ∑ q ∈ Finset.univ.erase p_bit, P0 p_bit * P0 q * F0 p_bit q
      (1 - K0 p_bit p_bit ≠ 0) ∧ D_xx ≠ 0 ∧ |P0 p_bit ^ 2 / D_xx - 1| ≤ (2 * C_ward / P_min) * T.t ^ Freedman.aStarPar ∧ |P0 p_bit ^ 2 / D_xx| ≤ 2 ∧
      (((st.curSt.site x).kind = .auxiliary ∨ T.allAux = true) →
        let c_aux : Bool → ℂ := fun ξ => (auxSlotUpdate P T.t (st.curSt.site x) ξ (st.fullG x x)).2.2 / ((Real.sqrt (P.w * T.t) : ℝ) : ℂ)
        (∀ ξ : Bool, 1 / 2 ≤ ‖1 + (((Anderson3D.signVal ξ * Real.sqrt (P.w * T.t) : ℝ) : ℂ) +
          ((P.w * T.t : ℝ) : ℂ) * (st.curSt.site x).rExact / ((st.curSt.site x).ℓ : ℂ)) * tilePhysW T st x x‖) ∧
        ‖((2⁻¹ : ℝ) : ℂ) * (c_aux true + c_aux false)‖ ≤ C_c1 * Real.sqrt T.t * T.t ^ Freedman.aStarPar ∧
        |(2⁻¹ : ℝ) * (‖c_aux true‖ ^ 2 + ‖c_aux false‖ ^ 2) - 1| ≤ C_c2 * T.t ^ Freedman.aStarPar) ∧
      (((st.curSt.site x).kind = .coupled ∧ T.allAux = false) →
        let c_id : Bool → ℂ := fun fl =>
          (((coupledSlotUpdate P H s (st.curSt.site x) (st.savedSign x) fl).2.2.1 : ℂ) /
            (1 + ((coupledSlotUpdate P H s (st.curSt.site x) (st.savedSign x) fl).2.2.1 : ℂ) * tileDiagU T st x)) / ((Real.sqrt (P.w * T.t) : ℝ) : ℂ)
        (∀ fl : Bool,
          let upd := coupledSlotUpdate P H s (st.curSt.site x) (st.savedSign x) fl
          1 / 2 ≤ ‖1 - (upd.2.2.1 : ℂ) * (st.curSt.site x).rExact‖ ∧
          1 / 2 ≤ ‖1 + (upd.2.2.1 : ℂ) * tileDiagU T st x‖) ∧
        ‖c_id true‖ ≤ C_cmax * (H.lam / Real.sqrt T.t) ∧
        ‖∑ fl : Bool, (Replay.flipStepWeight P.q s fl : ℂ) * c_id fl‖ ≤ C_c1 * Real.sqrt T.t * T.t ^ Freedman.aStarPar ∧
        |(∑ fl : Bool, Replay.flipStepWeight P.q s fl * ‖c_id fl‖ ^ 2) - 1| ≤ C_c2 * T.t ^ Freedman.aStarPar))
    (hcp_all : T.isLate = true → 1 ≤ s → T.allAux = false →
      ∀ {x : Torus3D H.L} {ω' : TileOmega P H T},
      let st := runTilePrefix T st0 initSign A_pass k ω0
      x ∈ st.remSlots → x ∈ st.curSt.activeSet → (st.curSt.site x).kind = .coupled →
      x ∈ T.Q_tile → (hx_Q0 : x ∈ T.Q_0) →
      let elig := st.curSt.activeSet \ st.curSt.pendingSet
      let finSign := omegaFinalSign T st.savedSign ω'
      let cs := bfsCascade T.B_cap T.R0 elig st.savedSign finSign x
      let Z := cs.queried
      let dZ : Torus3D H.L → ℂ := fun z => if z ∈ Z then ((P.σ * Anderson3D.signVal (finSign z) : ℝ) : ℂ) - tilePhysDiag T st z else 0
      let siteNew : Torus3D H.L → SiteData := fun i =>
        if i ∈ Z then { (st.curSt.site i) with kind := .terminal, a := P.σ * Anderson3D.signVal (finSign i), clockIdx := H.m } else st.curSt.site i
      let V_Z : Finset (PortIdx T) := Finset.univ.filter fun p : PortIdx T => portSite T p ∈ Z ∧ 0 < tilePortMass2 T st p
      (∀ z ∈ cs.marked, ∀ i ∈ st.curSt.activeSet \ Z, T.R0 < ResetGeom.torusLinfDist H.L z i) →
      cs.aborted = false →
      ∀ (preNext : TileExecState P H T),
        preNext.curSt = { st.curSt with site := siteNew } →
        preNext.portMass = (fun i => if i ∈ Z then 0 else st.portMass i) →
        preNext.sqrtA = st.sqrtA →
        preNext.fullG = woodburyUpdateRes st.fullG Z dZ →
        (∀ i : Torus3D H.L, i ≠ x → (i ∈ preNext.remSlots ↔ i ∈ st.remSlots)) →
      ∃ (rep : Torus3D H.L → PortIdx T) (C_port : {z // z ∈ Z} → {z // z ∈ Z} → ℂ),
        (x ∈ Z ∧ (Z.card : ℝ) ≤ C_B0 * T.t ^ (-3 * Freedman.uPar) ∧ (V_Z.card : ℝ) ≤ 2 * C_B0 * T.t ^ (-3 * Freedman.uPar)) ∧
        (rep x = bitPortOf T x hx_Q0 ∧ ∀ z ∈ Z, portSite T (rep z) = z ∧ rep z ∈ V_Z) ∧
        ((∀ u : PortIdx T, (0 < tilePortMass2 T preNext u ∧ u ∉ V_Z) ↔ (0 < tilePortMass2 T st u ∧ portSite T u ∈ st.curSt.activeSet \ Z)) ∧
          (∀ u : PortIdx T, 0 < tilePortMass2 T preNext u → u ∉ V_Z → tilePortP T preNext u = tilePortP T st u) ∧
          (∀ a b : PortIdx T, 0 < tilePortMass2 T preNext a → 0 < tilePortMass2 T preNext b → a ∉ V_Z → b ∉ V_Z →
            tilePortT T preNext a b - tilePortT T st a b =
              -∑ z : {z // z ∈ Z}, ∑ z' : {z // z ∈ Z}, C_port z z' * tilePortT T st a (rep z.1) * tilePortT T st (rep z'.1) b) ∧
          (∀ z z' : {z // z ∈ Z}, C_port z' z = C_port z z')) ∧
        ((∀ z z' : {z // z ∈ Z}, ‖C_port z z'‖ ≤ C_casc0 * (H.lam / Real.sqrt T.t)) ∧
          (∀ z z' : {z // z ∈ Z}, (z.1 ∉ cs.marked ∨ z'.1 ∉ cs.marked) → ‖C_port z z'‖ ≤ C_casc0) ∧
          ((cs.marked = {x} ∧ finSign x = !(st.savedSign x) ∧ ∀ z ∈ Z, z ≠ x → finSign z = st.savedSign z) →
            ∀ (hxZ : x ∈ Z), ‖C_port ⟨x, hxZ⟩ ⟨x, hxZ⟩ - (((coupledSlotUpdate P H s (st.curSt.site x) (st.savedSign x) true).2.2.1 : ℂ) /
              (1 + ((coupledSlotUpdate P H s (st.curSt.site x) (st.savedSign x) true).2.2.1 : ℂ) * tileDiagU T st x)) / ((Real.sqrt (P.w * T.t) : ℝ) : ℂ)‖ ≤
              C_casc0 * (Z.card : ℝ))) ∧
        (let w0 : PortIdx T → PortIdx T → ℝ := fun a b => tilePortP T st a * tilePortP T st b * TrialUpdates.entryF (tilePortT T st) a b
         let MD : Matrix {v // v ∈ V_Z} {v // v ∈ V_Z} ℝ := fun u v => TrialUpdates.graphLaplacian w0 u.1 v.1
         let P_min := Real.sqrt (min P.q P.w) * (P.c_r / P.C_A)
         MD * MD⁻¹ = 1 ∧ ∀ a b : {v // v ∈ V_Z}, |MD⁻¹ a b| ≤ 4 / P_min ^ 2)) :
    let P_max := P.C_r / P.c_A; let P_min := Real.sqrt (min P.q P.w) * (P.c_r / P.C_A)
    let C_row : ℝ := 4 * (2 * P.C_A ^ 2 * (C_pre + P.C_r) / (P.q * P.c_r * P.c_A) + 2 * P.C_r ^ 2)
    let C_T : ℝ := 2 * (P.C_A / (P.q * P.c_r) + P.C_r)
    let M2L : ℝ := C_c2 + 2 * C_ward / P_min
    let C_mL : ℝ := (4 * P_max ^ 2 * C_T * C_c1 * C_pre / P_min ^ 2 + 32 * P_max ^ 2 * C_c1 * C_pre * C_row +
        4 * P_max ^ 2 * M2L * C_row * C_pre / P_min ^ 2) +
      8 * P_max ^ 2 * C_row * C_T * (8 * C_casc * C_B ^ 2 + 16 * (C_casc + M_c) * C_B ^ 3) +
      640 * (P_max ^ 2 + P_max ^ 4 / P_min ^ 2) * (C_casc + M_c) ^ 2 * C_pre ^ 2 * C_B ^ 5 * (C_row ^ 2 + C_row + 1)
    let Δ := fun ω => (runTilePrefix T st0 initSign A_pass (k + 1) ω).recL - (runTilePrefix T st0 initSign A_pass k ω).recL
    ‖∑ idx : Fin (T.numSlots - k), (2⁻¹ : ℝ) • ∑ ξ : Bool,
      ∑ u : (c : {c // c ∈ stepRestCoords T st0 initSign A_pass k hk ω0}) → TileVal H.L T.numSlots T.U_phys (H.m - s) c.1,
        (∏ c, (tileP T).margin c.1 (u c)) • Δ (stepOverride T st0 initSign A_pass k hk ω0 idx ξ u)‖ ≤
      C_mL * T.t ^ Freedman.aStarPar := by
  intro P_max P_min C_row C_T M2L C_mL Δ
  classical
  have ht_pos := T.t_pos
  have hCA := lt_of_lt_of_le P.hcA_pos P.hcA_le
  have hPmin_pos : 0 < P_min := mul_pos (Real.sqrt_pos.mpr (lt_min P.hq0 P.hw_pos)) (div_pos P.hcr_pos hCA)
  set st := runTilePrefix T st0 initSign A_pass k ω0
  have hlen := (runTilePrefix_remSlots_invariants T st0 initSign A_pass k ω0).1 hns hk.le
  have hnd := (runTilePrefix_remSlots_invariants T st0 initSign A_pass k ω0).2
  set Srest := stepRestCoords T st0 initSign A_pass k hk ω0
  have hQ0_all : ∀ idx : Fin (T.numSlots - k), st.remSlots[idx.val]'(by rw [hlen]; exact idx.isLt) ∈ T.Q_0 := fun idx =>
    ((tile_step_increment_cases T st0 initSign A_pass k hk ω0).2 hns idx true (fun c => ω0 c.1)).1.2.2
  have htile_all : ∀ idx : Fin (T.numSlots - k), st.remSlots[idx.val]'(by rw [hlen]; exact idx.isLt) ∈ T.Q_tile := fun idx =>
    ((tile_step_increment_cases T st0 initSign A_pass k hk ω0).2 hns idx true (fun c => ω0 c.1)).1.2.1
  let pOf : Fin (T.numSlots - k) → PortIdx T := fun idx => bitPortOf T (st.remSlots[idx.val]'(by rw [hlen]; exact idx.isLt)) (hQ0_all idx)
  have hpOf_inj : Function.Injective pOf := tile_rem_bitPort_inj hnd hlen hQ0_all
  set T0 := tilePortT T st; set F0 := TrialUpdates.entryF T0; set P0 := tilePortP T st
  let D_of : PortIdx T → ℝ := fun p => ∑ q ∈ Finset.univ.erase p, P0 p * P0 q * F0 p q
  let m1_slot : Fin (T.numSlots - k) → ℂ := fun idx =>
    let x := st.remSlots[idx.val]'(by rw [hlen]; exact idx.isLt)
    if (st.curSt.site x).kind = .terminal then 0
    else if (st.curSt.site x).kind = .auxiliary ∨ T.allAux = true then
      ((2⁻¹ : ℝ) : ℂ) * ((auxSlotUpdate P T.t (st.curSt.site x) true (st.fullG x x)).2.2 / ((Real.sqrt (P.w * T.t) : ℝ) : ℂ) +
        (auxSlotUpdate P T.t (st.curSt.site x) false (st.fullG x x)).2.2 / ((Real.sqrt (P.w * T.t) : ℝ) : ℂ))
    else ∑ fl : Bool, (Replay.flipStepWeight P.q s fl : ℂ) *
      ((((coupledSlotUpdate P H s (st.curSt.site x) (st.savedSign x) fl).2.2.1 : ℂ) /
        (1 + ((coupledSlotUpdate P H s (st.curSt.site x) (st.savedSign x) fl).2.2.1 : ℂ) * tileDiagU T st x)) / ((Real.sqrt (P.w * T.t) : ℝ) : ℂ))
  let m2_slot : Fin (T.numSlots - k) → ℝ := fun idx =>
    let x := st.remSlots[idx.val]'(by rw [hlen]; exact idx.isLt)
    if (st.curSt.site x).kind = .terminal then 0
    else if (st.curSt.site x).kind = .auxiliary ∨ T.allAux = true then
      (2⁻¹ : ℝ) * (‖(auxSlotUpdate P T.t (st.curSt.site x) true (st.fullG x x)).2.2 / ((Real.sqrt (P.w * T.t) : ℝ) : ℂ)‖ ^ 2 +
        ‖(auxSlotUpdate P T.t (st.curSt.site x) false (st.fullG x x)).2.2 / ((Real.sqrt (P.w * T.t) : ℝ) : ℂ)‖ ^ 2) - P0 (pOf idx) ^ 2 / D_of (pOf idx)
    else (∑ fl : Bool, Replay.flipStepWeight P.q s fl *
      ‖(((coupledSlotUpdate P H s (st.curSt.site x) (st.savedSign x) fl).2.2.1 : ℂ) /
        (1 + ((coupledSlotUpdate P H s (st.curSt.site x) (st.savedSign x) fl).2.2.1 : ℂ) * tileDiagU T st x)) / ((Real.sqrt (P.w * T.t) : ℝ) : ℂ)‖ ^ 2) -
      P0 (pOf idx) ^ 2 / D_of (pOf idx)
  let m1_p : PortIdx T → ℂ := fun p => if h : ∃ idx, pOf idx = p then m1_slot h.choose else 0
  let m2_p : PortIdx T → ℝ := fun p => if h : ∃ idx, pOf idx = p then m2_slot h.choose else 0
  have hm12_bd : (∀ p, ‖m1_p p‖ ≤ C_c1 * Real.sqrt T.t * T.t ^ Freedman.aStarPar) ∧ (∀ p, |m2_p p| ≤ M2L * T.t ^ Freedman.aStarPar) := by
    have hslot : ∀ idx : Fin (T.numSlots - k), ‖m1_slot idx‖ ≤ C_c1 * Real.sqrt T.t * T.t ^ Freedman.aStarPar ∧ |m2_slot idx| ≤ M2L * T.t ^ Freedman.aStarPar := fun idx => by
      set x := st.remSlots[idx.val]'(by rw [hlen]; exact idx.isLt)
      by_cases hkt : (st.curSt.site x).kind = .terminal
      · dsimp only [m1_slot, m2_slot]; rw [ite_eq_left hkt, ite_eq_left hkt, norm_zero, abs_zero]
        exact ⟨mul_nonneg (mul_nonneg hCc1.le (Real.sqrt_nonneg _)) (Real.rpow_nonneg ht_pos.le _),
          mul_nonneg (add_nonneg hCc2.le (div_nonneg (mul_nonneg (by norm_num) hCw.le) hPmin_pos.le)) (Real.rpow_nonneg ht_pos.le _)⟩
      · have hx_act : x ∈ st.curSt.activeSet := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hkt⟩
        have hcm := hcm_all (List.getElem_mem (by rw [hlen]; exact idx.isLt)) hx_act (htile_all idx) (hQ0_all idx)
        have hD_err : |P0 (pOf idx) ^ 2 / D_of (pOf idx) - 1| ≤ (2 * C_ward / P_min) * T.t ^ Freedman.aStarPar := hcm.2.2.1
        by_cases hka : (st.curSt.site x).kind = .auxiliary ∨ T.allAux = true
        · have haux := hcm.2.2.2.2.1 hka
          dsimp only [m1_slot, m2_slot]; rw [ite_eq_right hkt, ite_eq_left hka, ite_eq_right hkt, ite_eq_left hka]
          refine ⟨haux.2.1, ?_⟩
          set s2 : ℝ := (2⁻¹ : ℝ) * (‖(auxSlotUpdate P T.t (st.curSt.site x) true (st.fullG x x)).2.2 / ((Real.sqrt (P.w * T.t) : ℝ) : ℂ)‖ ^ 2 +
            ‖(auxSlotUpdate P T.t (st.curSt.site x) false (st.fullG x x)).2.2 / ((Real.sqrt (P.w * T.t) : ℝ) : ℂ)‖ ^ 2)
          have hs2_err : |s2 - 1| ≤ C_c2 * T.t ^ Freedman.aStarPar := haux.2.2
          rw [show s2 - P0 (pOf idx) ^ 2 / D_of (pOf idx) = (s2 - 1) - (P0 (pOf idx) ^ 2 / D_of (pOf idx) - 1) by ring]
          exact (abs_sub _ _).trans (by dsimp only [M2L]; linarith [hs2_err, hD_err])
        · have hkc : (st.curSt.site x).kind = .coupled := by cases hk_x : (st.curSt.site x).kind with | terminal => exact absurd hk_x hkt | auxiliary => exact absurd (Or.inl hk_x) hka | coupled => rfl
          have ha_f : T.allAux = false := Bool.eq_false_iff.mpr fun h => hka (Or.inr h)
          have hcoup := hcm.2.2.2.2.2 ⟨hkc, ha_f⟩
          dsimp only [m1_slot, m2_slot]; rw [ite_eq_right hkt, ite_eq_right hka, ite_eq_right hkt, ite_eq_right hka]
          refine ⟨hcoup.2.2.1, ?_⟩
          set s2 : ℝ := ∑ fl : Bool, Replay.flipStepWeight P.q s fl *
            ‖(((coupledSlotUpdate P H s (st.curSt.site x) (st.savedSign x) fl).2.2.1 : ℂ) /
              (1 + ((coupledSlotUpdate P H s (st.curSt.site x) (st.savedSign x) fl).2.2.1 : ℂ) * tileDiagU T st x)) / ((Real.sqrt (P.w * T.t) : ℝ) : ℂ)‖ ^ 2
          have hs2_err : |s2 - 1| ≤ C_c2 * T.t ^ Freedman.aStarPar := hcoup.2.2.2
          rw [show s2 - P0 (pOf idx) ^ 2 / D_of (pOf idx) = (s2 - 1) - (P0 (pOf idx) ^ 2 / D_of (pOf idx) - 1) by ring]
          exact (abs_sub _ _).trans (by dsimp only [M2L]; linarith [hs2_err, hD_err])
    exact ⟨fun p => by dsimp only [m1_p]; split_ifs with h; exact (hslot h.choose).1; rw [norm_zero]; exact mul_nonneg (mul_nonneg hCc1.le (Real.sqrt_nonneg _)) (Real.rpow_nonneg ht_pos.le _),
      fun p => by dsimp only [m2_p]; split_ifs with h; exact (hslot h.choose).2; rw [abs_zero]; exact mul_nonneg (add_nonneg hCc2.le (div_nonneg (mul_nonneg (by norm_num) hCw.le) hPmin_pos.le)) (Real.rpow_nonneg ht_pos.le _)⟩
  have hIdeal_op := step_L_drift_ideal_le hC_pre hCc1.le (add_nonneg hCc2.le (div_nonneg (mul_nonneg (by norm_num) hCw.le) hPmin_pos.le)) hpre ht1 m1_p m2_p hm12_bd.1 hm12_bd.2
  let w_ideal : PortIdx T → PortIdx T → ℝ := fun a b =>
    ∑ p : PortIdx T, if 0 < tilePortMass2 T st a ∧ 0 < tilePortMass2 T st b ∧ a ≠ p ∧ b ≠ p then
      P0 a * P0 b * (-2 * (m1_p p * star (T0 a b) * T0 a p * T0 p b).re + m2_p p * F0 a p * F0 p b) else 0
  let E_slot : Bool → Fin (T.numSlots - k) →
      ((c : {c // c ∈ Srest}) → TileVal H.L T.numSlots T.U_phys (H.m - s) c.1) → Matrix (PortIdx T) (PortIdx T) ℂ :=
    fun ξ idx u =>
      let x := st.remSlots[idx.val]'(by rw [hlen]; exact idx.isLt)
      if (st.curSt.site x).kind = .coupled ∧ T.allAux = false ∧ T.isLate = true ∧ 1 ≤ s ∧
          omegaNextFlip T (stepOverride T st0 initSign A_pass k hk ω0 idx ξ u) x = true then
        let c_t := (((coupledSlotUpdate P H s (st.curSt.site x) (st.savedSign x) true).2.2.1 : ℂ) /
          (1 + ((coupledSlotUpdate P H s (st.curSt.site x) (st.savedSign x) true).2.2.1 : ℂ) * tileDiagU T st x)) / ((Real.sqrt (P.w * T.t) : ℝ) : ℂ)
        Δ (stepOverride T st0 initSign A_pass k hk ω0 idx ξ u) - rieszLMat T (singleSlotLWeight T st (pOf idx) c_t (D_of (pOf idx)))
      else 0
  have hsplit_sum :
      ∑ idx : Fin (T.numSlots - k), (2⁻¹ : ℝ) • ∑ ξ : Bool, ∑ u, (∏ c, (tileP T).margin c.1 (u c)) • Δ (stepOverride T st0 initSign A_pass k hk ω0 idx ξ u) =
      rieszLMat T w_ideal + (2⁻¹ : ℝ) • ∑ ξ : Bool, ∑ idx : Fin (T.numSlots - k), ∑ u, (∏ c, (tileP T).margin c.1 (u c)) • E_slot ξ idx u := by
    have hIdeal_idx : rieszLMat T w_ideal = ∑ idx : Fin (T.numSlots - k), rieszLMat T (fun a b =>
        if 0 < tilePortMass2 T st a ∧ 0 < tilePortMass2 T st b ∧ a ≠ pOf idx ∧ b ≠ pOf idx then
          P0 a * P0 b * (-2 * (m1_slot idx * star (T0 a b) * T0 a (pOf idx) * T0 (pOf idx) b).re + m2_slot idx * F0 a (pOf idx) * F0 (pOf idx) b) else 0) := by
      rw [← rieszLMat_sum]; congr 1; ext a b; dsimp only [w_ideal]
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image pOf)) (fun p _ hnot => by
        have hne : ¬∃ idx, pOf idx = p := fun ⟨idx, h⟩ => hnot (Finset.mem_image.mpr ⟨idx, Finset.mem_univ _, h⟩)
        simp [m1_p, m2_p, hne])]
      rw [Finset.sum_image (fun i _ j _ h => hpOf_inj h)]
      refine Finset.sum_congr rfl fun idx _ => ?_
      have hex : ∃ i, pOf i = pOf idx := ⟨idx, rfl⟩
      have hch : hex.choose = idx := hpOf_inj hex.choose_spec
      simp only [m1_p, m2_p, dite_eq_left hex, hch]
    rw [hIdeal_idx, Finset.sum_comm (s := (Finset.univ : Finset Bool)), Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun idx _ => ?_
    set x := st.remSlots[idx.val]'(by rw [hlen]; exact idx.isLt)
    by_cases hkt : (st.curSt.site x).kind = .terminal
    · have hΔ0 : ∀ ξ u, Δ (stepOverride T st0 initSign A_pass k hk ω0 idx ξ u) = 0 := fun ξ u =>
        ((tile_step_increment_cases T st0 initSign A_pass k hk ω0).2 hns idx ξ u).2.1 hkt |>.2
      have hE0 : ∀ ξ u, E_slot ξ idx u = 0 := fun ξ u => by dsimp only [E_slot]; exact ite_eq_right fun h => by rw [hkt] at h; exact absurd h.1 (by decide)
      have hw0 : (fun a b => if 0 < tilePortMass2 T st a ∧ 0 < tilePortMass2 T st b ∧ a ≠ pOf idx ∧ b ≠ pOf idx then
          P0 a * P0 b * (-2 * (m1_slot idx * star (T0 a b) * T0 a (pOf idx) * T0 (pOf idx) b).re + m2_slot idx * F0 a (pOf idx) * F0 (pOf idx) b) else 0) = fun _ _ => 0 := by
        ext a b; dsimp only [m1_slot, m2_slot]; rw [ite_eq_left hkt, ite_eq_left hkt]; simp
      simp only [hΔ0, hE0, hw0, rieszLMat_zero, smul_zero, Finset.sum_const_zero, add_zero]
    · have hx_act : x ∈ st.curSt.activeSet := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hkt⟩
      have hcm := hcm_all (List.getElem_mem (by rw [hlen]; exact idx.isLt)) hx_act (htile_all idx) (hQ0_all idx)
      by_cases hka : (st.curSt.site x).kind = .auxiliary ∨ T.allAux = true
      · have hE0 : ∀ ξ u, E_slot ξ idx u = 0 := fun ξ u => by
          dsimp only [E_slot]; refine ite_eq_right fun h => ?_
          rcases hka with ha1 | ha2; rw [ha1] at h; exact absurd h.1 (by decide); rw [ha2] at h; exact absurd h.2.1 (by decide)
        have hΔ_s : ∀ ξ u, Δ (stepOverride T st0 initSign A_pass k hk ω0 idx ξ u) =
            rieszLMat T (singleSlotLWeight T st (pOf idx) ((auxSlotUpdate P T.t (st.curSt.site x) ξ (st.fullG x x)).2.2 / ((Real.sqrt (P.w * T.t) : ℝ) : ℂ)) (D_of (pOf idx))) := fun ξ u => by
          dsimp only [Δ]; rw [((tile_step_increment_cases T st0 initSign A_pass k hk ω0).2 hns idx ξ u).2.2.1 (hQ0_all idx) hkt hka |>.2]
          refine step_single_slot_L_riesz hpre hnd (List.getElem_mem (by rw [hlen]; exact idx.isLt)) hx_act (hQ0_all idx) hcm.1 hcm.2.1 ?_
          exact Or.inl ⟨hka, ξ, rfl, (hcm.2.2.2.2.1 hka).1 ξ, rfl, rfl, rfl, rfl, rfl⟩
        have hrc : ∀ (M : Matrix (PortIdx T) (PortIdx T) ℂ),
            ∑ u : (c : {c // c ∈ stepRestCoords T st0 initSign A_pass k hk ω0}) → TileVal H.L T.numSlots T.U_phys (H.m - s) c.1,
              (∏ c, (tileP T).margin c.1 (u c)) • M = M := fun M => by
          rw [← Finset.sum_smul, rest_prob_sum_one T st0 initSign A_pass k hk ω0, one_smul]
        simp only [hE0, smul_zero, Finset.sum_const_zero, add_zero, hΔ_s]
        have hsum_u : ∑ ξ : Bool, ∑ u : (c : {c // c ∈ stepRestCoords T st0 initSign A_pass k hk ω0}) → TileVal H.L T.numSlots T.U_phys (H.m - s) c.1,
            (∏ c, (tileP T).margin c.1 (u c)) • rieszLMat T (singleSlotLWeight T st (pOf idx)
              ((auxSlotUpdate P T.t (st.curSt.site x) ξ (st.fullG x x)).2.2 / ((Real.sqrt (P.w * T.t) : ℝ) : ℂ)) (D_of (pOf idx))) =
            ∑ ξ : Bool, rieszLMat T (singleSlotLWeight T st (pOf idx)
              ((auxSlotUpdate P T.t (st.curSt.site x) ξ (st.fullG x x)).2.2 / ((Real.sqrt (P.w * T.t) : ℝ) : ℂ)) (D_of (pOf idx))) :=
          Finset.sum_congr rfl fun ξ _ => hrc _
        rw [hsum_u, ← rieszLMat_sum, ← rieszLMat_smul]; congr 1; ext a b
        rw [Fintype.sum_bool]; dsimp only [singleSlotLWeight]
        by_cases hc : 0 < tilePortMass2 T st a ∧ 0 < tilePortMass2 T st b ∧ a ≠ pOf idx ∧ b ≠ pOf idx
        · rw [ite_eq_left hc, ite_eq_left hc, ite_eq_left hc]
          dsimp only [m1_slot, m2_slot]; rw [ite_eq_right hkt, ite_eq_left hka, ite_eq_right hkt, ite_eq_left hka]
          have hre : (((2⁻¹ : ℝ) : ℂ) * ((auxSlotUpdate P T.t (st.curSt.site x) true (st.fullG x x)).2.2 / ↑√(P.w * T.t) +
              (auxSlotUpdate P T.t (st.curSt.site x) false (st.fullG x x)).2.2 / ↑√(P.w * T.t)) * star (T0 a b) * T0 a (pOf idx) * T0 (pOf idx) b).re =
              (2⁻¹ : ℝ) * (((auxSlotUpdate P T.t (st.curSt.site x) true (st.fullG x x)).2.2 / ↑√(P.w * T.t) * star (T0 a b) * T0 a (pOf idx) * T0 (pOf idx) b).re +
              ((auxSlotUpdate P T.t (st.curSt.site x) false (st.fullG x x)).2.2 / ↑√(P.w * T.t) * star (T0 a b) * T0 a (pOf idx) * T0 (pOf idx) b).re) := by
            rw [show ((2⁻¹ : ℝ) : ℂ) * ((auxSlotUpdate P T.t (st.curSt.site x) true (st.fullG x x)).2.2 / ↑√(P.w * T.t) +
                (auxSlotUpdate P T.t (st.curSt.site x) false (st.fullG x x)).2.2 / ↑√(P.w * T.t)) * star (T0 a b) * T0 a (pOf idx) * T0 (pOf idx) b =
              ((2⁻¹ : ℝ) : ℂ) * ((auxSlotUpdate P T.t (st.curSt.site x) true (st.fullG x x)).2.2 / ↑√(P.w * T.t) * star (T0 a b) * T0 a (pOf idx) * T0 (pOf idx) b +
                (auxSlotUpdate P T.t (st.curSt.site x) false (st.fullG x x)).2.2 / ↑√(P.w * T.t) * star (T0 a b) * T0 a (pOf idx) * T0 (pOf idx) b) by ring,
              Complex.re_ofReal_mul, Complex.add_re]
          rw [hre]; ring
        · rw [ite_eq_right hc, ite_eq_right hc, ite_eq_right hc]; ring
      · have hkc : (st.curSt.site x).kind = .coupled := by cases hk_x : (st.curSt.site x).kind with | terminal => exact absurd hk_x hkt | auxiliary => exact absurd (Or.inl hk_x) hka | coupled => rfl
        have ha_f : T.allAux = false := Bool.eq_false_iff.mpr fun h => hka (Or.inr h)
        have hcmc := hcm.2.2.2.2.2 ⟨hkc, ha_f⟩
        let c_of : Bool → ℂ := fun b =>
          (((coupledSlotUpdate P H s (st.curSt.site x) (st.savedSign x) b).2.2.1 : ℂ) /
            (1 + ((coupledSlotUpdate P H s (st.curSt.site x) (st.savedSign x) b).2.2.1 : ℂ) * tileDiagU T st x)) / ((Real.sqrt (P.w * T.t) : ℝ) : ℂ)
        have hΔ_decomp : ∀ ξ u, Δ (stepOverride T st0 initSign A_pass k hk ω0 idx ξ u) =
            rieszLMat T (singleSlotLWeight T st (pOf idx) (c_of (omegaNextFlip T (stepOverride T st0 initSign A_pass k hk ω0 idx ξ u) x)) (D_of (pOf idx))) +
            E_slot ξ idx u := fun ξ u => by
          by_cases hrev : T.isLate = true ∧ 1 ≤ s ∧ omegaNextFlip T (stepOverride T st0 initSign A_pass k hk ω0 idx ξ u) x = true
          · dsimp only [E_slot]; rw [ite_eq_left ⟨hkc, ha_f, hrev.1, hrev.2.1, hrev.2.2⟩, hrev.2.2]; abel
          · dsimp only [E_slot]; rw [ite_eq_right (fun h => hrev ⟨h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩), add_zero]
            dsimp only [Δ]; rw [((tile_step_increment_cases T st0 initSign A_pass k hk ω0).2 hns idx ξ u).2.2.2.1 (hQ0_all idx) hkc ha_f hrev |>.2]
            set f_n := omegaNextFlip T (stepOverride T st0 initSign A_pass k hk ω0 idx ξ u) x
            refine step_single_slot_L_riesz hpre hnd (List.getElem_mem (by rw [hlen]; exact idx.isLt)) hx_act (hQ0_all idx) hcm.1 hcm.2.1 ?_
            exact Or.inr ⟨hkc, f_n, rfl, (hcmc.1 f_n).1, (hcmc.1 f_n).2, rfl, rfl, rfl, rfl, rfl⟩
        have hξ_eq : ∀ ξ : Bool, ∑ u, (∏ c, (tileP T).margin c.1 (u c)) • Δ (stepOverride T st0 initSign A_pass k hk ω0 idx ξ u) =
            rieszLMat T (fun a b => if 0 < tilePortMass2 T st a ∧ 0 < tilePortMass2 T st b ∧ a ≠ pOf idx ∧ b ≠ pOf idx then
              P0 a * P0 b * (-2 * (m1_slot idx * star (T0 a b) * T0 a (pOf idx) * T0 (pOf idx) b).re + m2_slot idx * F0 a (pOf idx) * F0 (pOf idx) b) else 0) +
            ∑ u, (∏ c, (tileP T).margin c.1 (u c)) • E_slot ξ idx u := fun ξ => by
          simp_rw [hΔ_decomp ξ, smul_add, Finset.sum_add_distrib]; congr 1
          rw [(rest_prob_phys0_and_late_E2 T st0 initSign A_pass k hk ω0 hns idx ξ (List.getElem_mem (by rw [hlen]; exact idx.isLt)) hx_act).1
            (fun fl => rieszLMat T (singleSlotLWeight T st (pOf idx) (c_of fl) (D_of (pOf idx))))]
          simp_rw [← rieszLMat_smul, ← rieszLMat_sum]; congr 1; ext a b
          dsimp only [singleSlotLWeight]
          by_cases hc : 0 < tilePortMass2 T st a ∧ 0 < tilePortMass2 T st b ∧ a ≠ pOf idx ∧ b ≠ pOf idx
          · simp only [ite_eq_left hc]
            dsimp only [m1_slot, m2_slot]; rw [ite_eq_right hkt, ite_eq_right hka, ite_eq_right hkt, ite_eq_right hka]
            have hsum1 : ∑ fl : Bool, Replay.flipStepWeight P.q s fl = 1 := by rw [Fintype.sum_bool]; simp [Replay.flipStepWeight]
            have hre : ((∑ fl : Bool, (Replay.flipStepWeight P.q s fl : ℂ) * c_of fl) * star (T0 a b) * T0 a (pOf idx) * T0 (pOf idx) b).re =
                ∑ fl : Bool, Replay.flipStepWeight P.q s fl * (c_of fl * star (T0 a b) * T0 a (pOf idx) * T0 (pOf idx) b).re := by
              rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_mul, Complex.re_sum]
              exact Finset.sum_congr rfl fun fl _ => by rw [mul_assoc, mul_assoc, mul_assoc, Complex.re_ofReal_mul]; ring_nf
            rw [hre]; simp only [Fintype.sum_bool] at hsum1 ⊢
            change Replay.flipStepWeight P.q s true * (P0 a * P0 b * (-2 * (c_of true * star (T0 a b) * T0 a (pOf idx) * T0 (pOf idx) b).re +
                (‖c_of true‖ ^ 2 - P0 (pOf idx) ^ 2 / D_of (pOf idx)) * F0 a (pOf idx) * F0 (pOf idx) b)) +
              Replay.flipStepWeight P.q s false * (P0 a * P0 b * (-2 * (c_of false * star (T0 a b) * T0 a (pOf idx) * T0 (pOf idx) b).re +
                (‖c_of false‖ ^ 2 - P0 (pOf idx) ^ 2 / D_of (pOf idx)) * F0 a (pOf idx) * F0 (pOf idx) b)) =
              P0 a * P0 b * (-2 * (Replay.flipStepWeight P.q s true * (c_of true * star (T0 a b) * T0 a (pOf idx) * T0 (pOf idx) b).re +
                Replay.flipStepWeight P.q s false * (c_of false * star (T0 a b) * T0 a (pOf idx) * T0 (pOf idx) b).re) +
                (Replay.flipStepWeight P.q s true * ‖c_of true‖ ^ 2 + Replay.flipStepWeight P.q s false * ‖c_of false‖ ^ 2 -
                  P0 (pOf idx) ^ 2 / D_of (pOf idx)) * F0 a (pOf idx) * F0 (pOf idx) b)
            linear_combination -P0 a * P0 b * (P0 (pOf idx) ^ 2 / D_of (pOf idx)) * F0 a (pOf idx) * F0 (pOf idx) b * hsum1
          · simp only [ite_eq_right hc, mul_zero, Finset.sum_const_zero]
        simp_rw [hξ_eq, Finset.sum_add_distrib, smul_add, Fintype.sum_bool, ← two_smul ℝ, smul_smul]; norm_num
  have hE_norm : ∀ ξ : Bool, ‖∑ idx : Fin (T.numSlots - k), ∑ u, (∏ c, (tileP T).margin c.1 (u c)) • E_slot ξ idx u‖ ≤
      (8 * P_max ^ 2 * C_row * C_T * (8 * C_casc * C_B ^ 2 + 16 * (C_casc + M_c) * C_B ^ 3) +
        640 * (P_max ^ 2 + P_max ^ 4 / P_min ^ 2) * (C_casc + M_c) ^ 2 * C_pre ^ 2 * C_B ^ 5 * (C_row ^ 2 + C_row + 1)) * T.t ^ Freedman.aStarPar := fun ξ =>
    step_L_drift_unstopped_E hC_pre hCB1 hCB_ge0 hCB_ge3 hCc1' hCc_ge0 hMc1 hMc_ge st0 initSign hB_le ht1 hlam1 k hk ω0 hns hpre hcm_all hcp_all ξ
  rw [hsplit_sum]
  have havg : ‖(2⁻¹ : ℝ) • ∑ ξ : Bool, ∑ idx : Fin (T.numSlots - k), ∑ u, (∏ c, (tileP T).margin c.1 (u c)) • E_slot ξ idx u‖ ≤
      (8 * P_max ^ 2 * C_row * C_T * (8 * C_casc * C_B ^ 2 + 16 * (C_casc + M_c) * C_B ^ 3) +
        640 * (P_max ^ 2 + P_max ^ 4 / P_min ^ 2) * (C_casc + M_c) ^ 2 * C_pre ^ 2 * C_B ^ 5 * (C_row ^ 2 + C_row + 1)) * T.t ^ Freedman.aStarPar := by
    rw [Fintype.sum_bool, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2⁻¹)]
    linarith [norm_add_le (∑ idx : Fin (T.numSlots - k), ∑ u, (∏ c, (tileP T).margin c.1 (u c)) • E_slot true idx u)
      (∑ idx : Fin (T.numSlots - k), ∑ u, (∏ c, (tileP T).margin c.1 (u c)) • E_slot false idx u), hE_norm true, hE_norm false]
  exact (norm_add_le _ _).trans (by dsimp only [C_mL]; linarith)

end ChannelLDrift

end
end Anderson3D.OrdinaryTile

