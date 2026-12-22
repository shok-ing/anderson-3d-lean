/-
# Local Matrix Channel `L` Variance Assembly & Combined Matrix Channels Bridge

Assembles one-step PSD conditional variance for Channel 6 (`recL`), proves the
complete `step_L_moments` contract, and combines `step_J_moments` (`TileMatrixMoments.lean`)
with `step_L_moments` into `tile_matrix_channels_of_prestate`.
-/
import Anderson3D.TileMatrixMomentsLVar

namespace Anderson3D.OrdinaryTile.GapAFix

open scoped BigOperators ENNReal NNReal Matrix ComplexOrder Matrix.Norms.L2Operator
open Filter MeasureTheory Set Topology
open Anderson3D
open Anderson3D.StageState
open AndersonTools

noncomputable section

section ChannelLVarianceAndBridge

variable {P : ScaleParams} {H : HorizonConfig P} {s l : ℕ}

/-! ### 4. Channel `L` Variance Assembly (`step_L_var_coupled_slot`, `step_L_var_unstopped`) -/

/-- Pure scalar algebra helper for combining `E_1` and `E_2` cascade variance bounds. -/
private lemma step_L_var_coupled_slot_alg {P_max P_min c_A C_pre C_8 C_cross C_B C_casc C_G C_row C_H t lam pE1 pE2 Sb_f Fp_f Ep_f : ℝ}
    (hcA : 0 < c_A) (hPmax : 0 < P_max) (hPmin : 0 < P_min)
    (hC_pre : 1 ≤ C_pre) (hC8 : 0 < C_8) (hCcr : 0 < C_cross) (hCB : 1 ≤ C_B) (hCc : 1 ≤ C_casc)
    (hCG : 0 < C_G) (hCrow : 0 < C_row) (hCH : 0 < C_H)
    (ht_pos : 0 < t) (ht1 : t ≤ 1) (hlam_pos : 0 < lam) (hlam1 : lam ≤ 1)
    (ht_lam : t / lam ^ 2 ≤ t ^ (1 - 2 * Freedman.aPar))
    (hpE1 : pE1 ≤ 2 * t / lam ^ 2) (hp1 : pE1 ≤ 1)
    (hpE2 : pE2 ≤ 8 * C_B * t ^ (-3 * Freedman.uPar) * (t / lam ^ 2) ^ 2)
    (hSb_nn : 0 ≤ Sb_f) (hFp_nn : 0 ≤ Fp_f) (hEp_nn : 0 ≤ Ep_f) :
    let K_e1_d : ℝ := 384 * P_max ^ 2 * C_casc ^ 2 * C_cross ^ 2 * (C_pre / c_A + 3 * C_B) ^ 2
    let K_e1_q : ℝ := 144 * P_max ^ 4 * C_casc ^ 4 * (C_row + 1) ^ 2 * (C_pre ^ 2 + C_H)
    let K_ball : ℝ := 192 * P_max ^ 4 * C_B ^ 3 * C_casc ^ 2 * C_8 ^ 2 +
      (384 * C_B ^ 3 + 1536 * C_B ^ 4) * P_max ^ 2 * C_casc ^ 2 * C_cross ^ 2 * (C_G + 3 * C_B) ^ 2 +
      (1296 * C_B ^ 7 + 1152 * C_B ^ 8) * P_max ^ 4 * C_casc ^ 4 * C_pre ^ 2 * C_row ^ 2 +
      6144 * (P_max ^ 8 / P_min ^ 4) * C_B ^ 3 * C_pre ^ 2 * C_row ^ 2
    let U_e1 : ℝ := (96 * P_max ^ 4 * C_B ^ 3 * C_casc ^ 2 * C_8 ^ 2 * (lam ^ 2 / t) * t ^ (Freedman.deltaPar / 2 + Freedman.etaPar - 9 * Freedman.uPar) +
      192 * P_max ^ 2 * C_B ^ 3 * C_casc ^ 2 * C_cross ^ 2 * (C_G + 3 * C_B) ^ 2 * t ^ (-9 * Freedman.uPar) +
      144 * P_max ^ 4 * C_casc ^ 4 * C_pre ^ 2 * C_row ^ 2 * C_B ^ 7 * t ^ (1 - 21 * Freedman.uPar) +
      576 * P_max ^ 4 * C_casc ^ 4 * C_pre ^ 2 * C_row ^ 2 * C_B ^ 7 * lam ^ 2 * t ^ (-12 * Freedman.uPar) +
      6144 * (P_max ^ 8 / P_min ^ 4) * C_B ^ 3 * C_pre ^ 2 * C_row ^ 2 * t ^ (1 - 9 * Freedman.uPar)) * Sb_f +
      192 * P_max ^ 2 * C_casc ^ 2 * C_cross ^ 2 * (C_pre / c_A + 3 * C_B) ^ 2 * (lam ^ 2 / t) * t ^ Freedman.sPar * Fp_f +
      72 * P_max ^ 4 * C_casc ^ 4 * (C_row + 1) ^ 2 * (C_pre ^ 2 + C_H) * (lam ^ 4 / t ^ 2) * t ^ (1 + Freedman.sPar) * Ep_f
    let U_e2 : ℝ := (192 * P_max ^ 2 * C_B ^ 3 * C_casc ^ 2 * C_cross ^ 2 * (C_G + 3 * C_B) ^ 2 * (lam ^ 2 / t) +
      144 * P_max ^ 4 * C_casc ^ 4 * C_pre ^ 2 * C_row ^ 2 * C_B ^ 7 * (lam ^ 4 / t)) * Sb_f
    pE1 * U_e1 + pE2 * U_e2 ≤
      K_e1_d * t ^ Freedman.sPar * Fp_f + K_e1_q * t ^ Freedman.sPar * Ep_f +
      K_ball * t ^ (Freedman.sPar + 3 * Freedman.uPar) * Sb_f := by
  intro K_e1_d K_e1_q K_ball U_e1 U_e2
  have hC_pos : 0 < C_pre := by linarith
  have hCB_pos : 0 < C_B := by linarith
  have hCc_pos : 0 < C_casc := by linarith
  have hUe2_nn : 0 ≤ U_e2 := by positivity
  have hcancel : pE1 * (lam ^ 2 / t) ≤ 2 := by
    calc _ ≤ (2 * t / lam ^ 2) * (lam ^ 2 / t) := mul_le_mul_of_nonneg_right hpE1 (by positivity)
      _ = 2 := by field_simp [ht_pos.ne', hlam_pos.ne']
  have hpow_b : ∀ e : ℝ, Freedman.sPar + 3 * Freedman.uPar ≤ e → t ^ e ≤ t ^ (Freedman.sPar + 3 * Freedman.uPar) := fun e he =>
    Real.rpow_le_rpow_of_exponent_ge ht_pos ht1 he
  have ha1 : pE1 * (96 * P_max ^ 4 * C_B ^ 3 * C_casc ^ 2 * C_8 ^ 2 * (lam ^ 2 / t) * t ^ (Freedman.deltaPar / 2 + Freedman.etaPar - 9 * Freedman.uPar)) ≤
      192 * P_max ^ 4 * C_B ^ 3 * C_casc ^ 2 * C_8 ^ 2 * t ^ (Freedman.sPar + 3 * Freedman.uPar) := by
    calc _ = 96 * P_max ^ 4 * C_B ^ 3 * C_casc ^ 2 * C_8 ^ 2 * ((pE1 * (lam ^ 2 / t)) * t ^ (Freedman.deltaPar / 2 + Freedman.etaPar - 9 * Freedman.uPar)) := by ring
      _ ≤ 96 * P_max ^ 4 * C_B ^ 3 * C_casc ^ 2 * C_8 ^ 2 * (2 * t ^ (Freedman.sPar + 3 * Freedman.uPar)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hcancel (hpow_b _ (by unfold Freedman.deltaPar Freedman.etaPar Freedman.uPar Freedman.sPar; norm_num)) (by positivity) (by norm_num)) (by positivity)
      _ = _ := by ring
  have ha2 : pE1 * (192 * P_max ^ 2 * C_B ^ 3 * C_casc ^ 2 * C_cross ^ 2 * (C_G + 3 * C_B) ^ 2 * t ^ (-9 * Freedman.uPar)) ≤
      384 * C_B ^ 3 * P_max ^ 2 * C_casc ^ 2 * C_cross ^ 2 * (C_G + 3 * C_B) ^ 2 * t ^ (Freedman.sPar + 3 * Freedman.uPar) := by
    have ht2 : pE1 * t ^ (-9 * Freedman.uPar) ≤ 2 * t ^ (Freedman.sPar + 3 * Freedman.uPar) := by
      calc _ ≤ (2 * t / lam ^ 2) * t ^ (-9 * Freedman.uPar) := mul_le_mul_of_nonneg_right hpE1 (by positivity)
        _ = 2 * ((t / lam ^ 2) * t ^ (-9 * Freedman.uPar)) := by ring
        _ ≤ 2 * (t ^ (1 - 2 * Freedman.aPar) * t ^ (-9 * Freedman.uPar)) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ht_lam (by positivity)) (by norm_num)
        _ = 2 * t ^ ((1 - 2 * Freedman.aPar) + (-9 * Freedman.uPar)) := by rw [← Real.rpow_add ht_pos]
        _ ≤ 2 * t ^ (Freedman.sPar + 3 * Freedman.uPar) := mul_le_mul_of_nonneg_left (hpow_b _ (by unfold Freedman.aPar Freedman.uPar Freedman.sPar; norm_num)) (by norm_num)
    exact (mul_le_mul_of_nonneg_left ht2 (by positivity : 0 ≤ 192 * P_max ^ 2 * C_B ^ 3 * C_casc ^ 2 * C_cross ^ 2 * (C_G + 3 * C_B) ^ 2)).trans_eq' (by ring) |>.trans_eq (by ring)
  have ha3 : pE1 * (144 * P_max ^ 4 * C_casc ^ 4 * C_pre ^ 2 * C_row ^ 2 * C_B ^ 7 * t ^ (1 - 21 * Freedman.uPar)) ≤
      144 * C_B ^ 7 * P_max ^ 4 * C_casc ^ 4 * C_pre ^ 2 * C_row ^ 2 * t ^ (Freedman.sPar + 3 * Freedman.uPar) := by
    have ht3 : pE1 * t ^ (1 - 21 * Freedman.uPar) ≤ t ^ (Freedman.sPar + 3 * Freedman.uPar) :=
      (mul_le_of_le_one_left (by positivity) hp1).trans (hpow_b _ (by unfold Freedman.uPar Freedman.sPar; norm_num))
    exact (mul_le_mul_of_nonneg_left ht3 (by positivity : 0 ≤ 144 * P_max ^ 4 * C_casc ^ 4 * C_pre ^ 2 * C_row ^ 2 * C_B ^ 7)).trans_eq' (by ring) |>.trans_eq (by ring)
  have ha4 : pE1 * (576 * P_max ^ 4 * C_casc ^ 4 * C_pre ^ 2 * C_row ^ 2 * C_B ^ 7 * lam ^ 2 * t ^ (-12 * Freedman.uPar)) ≤
      1152 * C_B ^ 7 * P_max ^ 4 * C_casc ^ 4 * C_pre ^ 2 * C_row ^ 2 * t ^ (Freedman.sPar + 3 * Freedman.uPar) := by
    have ht4 : pE1 * (lam ^ 2 * t ^ (-12 * Freedman.uPar)) ≤ 2 * t ^ (Freedman.sPar + 3 * Freedman.uPar) := by
      calc _ ≤ (2 * t / lam ^ 2) * (lam ^ 2 * t ^ (-12 * Freedman.uPar)) := mul_le_mul_of_nonneg_right hpE1 (by positivity)
        _ = 2 * (t * t ^ (-12 * Freedman.uPar)) := by field_simp [hlam_pos.ne']
        _ = 2 * t ^ (1 + (-12 * Freedman.uPar)) := by rw [Real.rpow_add ht_pos, Real.rpow_one]
        _ ≤ 2 * t ^ (Freedman.sPar + 3 * Freedman.uPar) := mul_le_mul_of_nonneg_left (hpow_b _ (by unfold Freedman.uPar Freedman.sPar; norm_num)) (by norm_num)
    exact (mul_le_mul_of_nonneg_left ht4 (by positivity : 0 ≤ 576 * P_max ^ 4 * C_casc ^ 4 * C_pre ^ 2 * C_row ^ 2 * C_B ^ 7)).trans_eq' (by ring) |>.trans_eq (by ring)
  have ha5 : pE1 * (6144 * (P_max ^ 8 / P_min ^ 4) * C_B ^ 3 * C_pre ^ 2 * C_row ^ 2 * t ^ (1 - 9 * Freedman.uPar)) ≤
      6144 * (P_max ^ 8 / P_min ^ 4) * C_B ^ 3 * C_pre ^ 2 * C_row ^ 2 * t ^ (Freedman.sPar + 3 * Freedman.uPar) := by
    have ht5 : pE1 * t ^ (1 - 9 * Freedman.uPar) ≤ t ^ (Freedman.sPar + 3 * Freedman.uPar) :=
      (mul_le_of_le_one_left (by positivity) hp1).trans (hpow_b _ (by unfold Freedman.uPar Freedman.sPar; norm_num))
    exact (mul_le_mul_of_nonneg_left ht5 (by positivity : 0 ≤ 6144 * (P_max ^ 8 / P_min ^ 4) * C_B ^ 3 * C_pre ^ 2 * C_row ^ 2)).trans_eq' (by ring) |>.trans_eq (by ring)
  have ha6 : pE1 * (192 * P_max ^ 2 * C_casc ^ 2 * C_cross ^ 2 * (C_pre / c_A + 3 * C_B) ^ 2 * (lam ^ 2 / t) * t ^ Freedman.sPar * Fp_f) ≤
      K_e1_d * t ^ Freedman.sPar * Fp_f := by
    dsimp only [K_e1_d]
    exact (mul_le_mul_of_nonneg_left hcancel (by positivity : 0 ≤ 192 * P_max ^ 2 * C_casc ^ 2 * C_cross ^ 2 * (C_pre / c_A + 3 * C_B) ^ 2 * t ^ Freedman.sPar * Fp_f)).trans_eq' (by ring) |>.trans_eq (by ring)
  have ha7 : pE1 * (72 * P_max ^ 4 * C_casc ^ 4 * (C_row + 1) ^ 2 * (C_pre ^ 2 + C_H) * (lam ^ 4 / t ^ 2) * t ^ (1 + Freedman.sPar) * Ep_f) ≤
      K_e1_q * t ^ Freedman.sPar * Ep_f := by
    have ht7 : pE1 * ((lam ^ 4 / t ^ 2) * t ^ (1 + Freedman.sPar)) ≤ 2 * t ^ Freedman.sPar := by
      have hpow1 : t ^ (1 + Freedman.sPar) = t * t ^ Freedman.sPar := by rw [Real.rpow_add ht_pos, Real.rpow_one]
      rw [hpow1]
      calc _ ≤ (2 * t / lam ^ 2) * ((lam ^ 4 / t ^ 2) * (t * t ^ Freedman.sPar)) := mul_le_mul_of_nonneg_right hpE1 (by positivity)
        _ = 2 * lam ^ 2 * t ^ Freedman.sPar := by field_simp [ht_pos.ne', hlam_pos.ne']
        _ ≤ 2 * 1 * t ^ Freedman.sPar := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by nlinarith only [hlam_pos, hlam1]) (by norm_num)) (by positivity)
        _ = _ := by ring
    dsimp only [K_e1_q]
    exact (mul_le_mul_of_nonneg_left ht7 (by positivity : 0 ≤ 72 * P_max ^ 4 * C_casc ^ 4 * (C_row + 1) ^ 2 * (C_pre ^ 2 + C_H) * Ep_f)).trans_eq' (by ring) |>.trans_eq (by ring)
  have hb1 : (8 * C_B * t ^ (-3 * Freedman.uPar) * (t / lam ^ 2) ^ 2) * (192 * P_max ^ 2 * C_B ^ 3 * C_casc ^ 2 * C_cross ^ 2 * (C_G + 3 * C_B) ^ 2 * (lam ^ 2 / t)) ≤
      1536 * C_B ^ 4 * P_max ^ 2 * C_casc ^ 2 * C_cross ^ 2 * (C_G + 3 * C_B) ^ 2 * t ^ (Freedman.sPar + 3 * Freedman.uPar) := by
    have ht8 : t ^ (-3 * Freedman.uPar) * (t / lam ^ 2) ^ 2 * (lam ^ 2 / t) ≤ t ^ (Freedman.sPar + 3 * Freedman.uPar) := by
      have heq : (t / lam ^ 2) ^ 2 * (lam ^ 2 / t) = t / lam ^ 2 := by field_simp [ht_pos.ne', hlam_pos.ne']
      rw [mul_assoc, heq]
      calc t ^ (-3 * Freedman.uPar) * (t / lam ^ 2) ≤ t ^ (-3 * Freedman.uPar) * t ^ (1 - 2 * Freedman.aPar) := mul_le_mul_of_nonneg_left ht_lam (by positivity)
        _ = t ^ (-3 * Freedman.uPar + (1 - 2 * Freedman.aPar)) := (Real.rpow_add ht_pos _ _).symm
        _ ≤ _ := hpow_b _ (by unfold Freedman.aPar Freedman.uPar Freedman.sPar; norm_num)
    exact (mul_le_mul_of_nonneg_left ht8 (by positivity : 0 ≤ 1536 * C_B ^ 4 * P_max ^ 2 * C_casc ^ 2 * C_cross ^ 2 * (C_G + 3 * C_B) ^ 2)).trans_eq' (by ring)
  have hb2 : (8 * C_B * t ^ (-3 * Freedman.uPar) * (t / lam ^ 2) ^ 2) * (144 * P_max ^ 4 * C_casc ^ 4 * C_pre ^ 2 * C_row ^ 2 * C_B ^ 7 * (lam ^ 4 / t)) ≤
      1152 * C_B ^ 8 * P_max ^ 4 * C_casc ^ 4 * C_pre ^ 2 * C_row ^ 2 * t ^ (Freedman.sPar + 3 * Freedman.uPar) := by
    have ht9 : t ^ (-3 * Freedman.uPar) * (t / lam ^ 2) ^ 2 * (lam ^ 4 / t) ≤ t ^ (Freedman.sPar + 3 * Freedman.uPar) := by
      have heq : (t / lam ^ 2) ^ 2 * (lam ^ 4 / t) = t := by field_simp [ht_pos.ne', hlam_pos.ne']
      rw [mul_assoc, heq]; conv_lhs => rhs; rw [← Real.rpow_one t]
      rw [← Real.rpow_add ht_pos]; exact hpow_b _ (by unfold Freedman.uPar Freedman.sPar; norm_num)
    exact (mul_le_mul_of_nonneg_left ht9 (by positivity : 0 ≤ 1152 * C_B ^ 8 * P_max ^ 4 * C_casc ^ 4 * C_pre ^ 2 * C_row ^ 2)).trans_eq' (by ring)
  have he2_m := mul_le_mul_of_nonneg_right hpE2 hUe2_nn
  dsimp only [U_e1, U_e2, K_ball] at he2_m ⊢
  have hSb_sum : pE1 * (96 * P_max ^ 4 * C_B ^ 3 * C_casc ^ 2 * C_8 ^ 2 * (lam ^ 2 / t) * t ^ (Freedman.deltaPar / 2 + Freedman.etaPar - 9 * Freedman.uPar) +
        192 * P_max ^ 2 * C_B ^ 3 * C_casc ^ 2 * C_cross ^ 2 * (C_G + 3 * C_B) ^ 2 * t ^ (-9 * Freedman.uPar) +
        144 * P_max ^ 4 * C_casc ^ 4 * C_pre ^ 2 * C_row ^ 2 * C_B ^ 7 * t ^ (1 - 21 * Freedman.uPar) +
        576 * P_max ^ 4 * C_casc ^ 4 * C_pre ^ 2 * C_row ^ 2 * C_B ^ 7 * lam ^ 2 * t ^ (-12 * Freedman.uPar) +
        6144 * (P_max ^ 8 / P_min ^ 4) * C_B ^ 3 * C_pre ^ 2 * C_row ^ 2 * t ^ (1 - 9 * Freedman.uPar)) +
      (8 * C_B * t ^ (-3 * Freedman.uPar) * (t / lam ^ 2) ^ 2) * (192 * P_max ^ 2 * C_B ^ 3 * C_casc ^ 2 * C_cross ^ 2 * (C_G + 3 * C_B) ^ 2 * (lam ^ 2 / t) +
        144 * P_max ^ 4 * C_casc ^ 4 * C_pre ^ 2 * C_row ^ 2 * C_B ^ 7 * (lam ^ 4 / t)) ≤
      (192 * P_max ^ 4 * C_B ^ 3 * C_casc ^ 2 * C_8 ^ 2 +
        (384 * C_B ^ 3 + 1536 * C_B ^ 4) * P_max ^ 2 * C_casc ^ 2 * C_cross ^ 2 * (C_G + 3 * C_B) ^ 2 +
        (1296 * C_B ^ 7 + 1152 * C_B ^ 8) * P_max ^ 4 * C_casc ^ 4 * C_pre ^ 2 * C_row ^ 2 +
        6144 * (P_max ^ 8 / P_min ^ 4) * C_B ^ 3 * C_pre ^ 2 * C_row ^ 2) * t ^ (Freedman.sPar + 3 * Freedman.uPar) := by
    simp only [mul_add]; linarith
  have hSb_mul := mul_le_mul_of_nonneg_right hSb_sum hSb_nn
  linarith [show pE1 * ((96 * P_max ^ 4 * C_B ^ 3 * C_casc ^ 2 * C_8 ^ 2 * (lam ^ 2 / t) * t ^ (Freedman.deltaPar / 2 + Freedman.etaPar - 9 * Freedman.uPar) +
        192 * P_max ^ 2 * C_B ^ 3 * C_casc ^ 2 * C_cross ^ 2 * (C_G + 3 * C_B) ^ 2 * t ^ (-9 * Freedman.uPar) +
        144 * P_max ^ 4 * C_casc ^ 4 * C_pre ^ 2 * C_row ^ 2 * C_B ^ 7 * t ^ (1 - 21 * Freedman.uPar) +
        576 * P_max ^ 4 * C_casc ^ 4 * C_pre ^ 2 * C_row ^ 2 * C_B ^ 7 * lam ^ 2 * t ^ (-12 * Freedman.uPar) +
        6144 * (P_max ^ 8 / P_min ^ 4) * C_B ^ 3 * C_pre ^ 2 * C_row ^ 2 * t ^ (1 - 9 * Freedman.uPar)) * Sb_f +
      192 * P_max ^ 2 * C_casc ^ 2 * C_cross ^ 2 * (C_pre / c_A + 3 * C_B) ^ 2 * (lam ^ 2 / t) * t ^ Freedman.sPar * Fp_f +
      72 * P_max ^ 4 * C_casc ^ 4 * (C_row + 1) ^ 2 * (C_pre ^ 2 + C_H) * (lam ^ 4 / t ^ 2) * t ^ (1 + Freedman.sPar) * Ep_f) =
    pE1 * (96 * P_max ^ 4 * C_B ^ 3 * C_casc ^ 2 * C_8 ^ 2 * (lam ^ 2 / t) * t ^ (Freedman.deltaPar / 2 + Freedman.etaPar - 9 * Freedman.uPar) +
        192 * P_max ^ 2 * C_B ^ 3 * C_casc ^ 2 * C_cross ^ 2 * (C_G + 3 * C_B) ^ 2 * t ^ (-9 * Freedman.uPar) +
        144 * P_max ^ 4 * C_casc ^ 4 * C_pre ^ 2 * C_row ^ 2 * C_B ^ 7 * t ^ (1 - 21 * Freedman.uPar) +
        576 * P_max ^ 4 * C_casc ^ 4 * C_pre ^ 2 * C_row ^ 2 * C_B ^ 7 * lam ^ 2 * t ^ (-12 * Freedman.uPar) +
        6144 * (P_max ^ 8 / P_min ^ 4) * C_B ^ 3 * C_pre ^ 2 * C_row ^ 2 * t ^ (1 - 9 * Freedman.uPar)) * Sb_f +
      pE1 * (192 * P_max ^ 2 * C_casc ^ 2 * C_cross ^ 2 * (C_pre / c_A + 3 * C_B) ^ 2 * (lam ^ 2 / t) * t ^ Freedman.sPar * Fp_f) +
      pE1 * (72 * P_max ^ 4 * C_casc ^ 4 * (C_row + 1) ^ 2 * (C_pre ^ 2 + C_H) * (lam ^ 4 / t ^ 2) * t ^ (1 + Freedman.sPar) * Ep_f) by ring]

/-- Non-late coupled branch helper for `step_L_var_coupled_slot`. -/
private lemma step_L_var_coupled_nonlate {C_pre A_pass C_c2 C_c4 : ℝ}
    (hCc2 : 0 < C_c2) (hCc4 : 0 < C_c4)
    {T : TileConfig P H s l} (st0 : GlobalStageState H.L) (initSign : Torus3D H.L → Bool)
    (ht1 : T.t ≤ 1) (k : ℕ) (hk : k < T.numSlots) (ω0 : TileOmega P H T)
    (hns : (runTilePrefix T st0 initSign A_pass k ω0).stopped = false)
    (hpre : TilePrestateCond P H T A_pass C_pre (runTilePrefix T st0 initSign A_pass k ω0))
    (idx : Fin (T.numSlots - k)) (ξ : Bool)
    (hx_Q0 : (runTilePrefix T st0 initSign A_pass k ω0).remSlots[idx.val]'(by rw [(runTilePrefix_remSlots_invariants T st0 initSign A_pass k ω0).1 hns hk.le]; exact idx.isLt) ∈ T.Q_0)
    (hkc : ((runTilePrefix T st0 initSign A_pass k ω0).curSt.site ((runTilePrefix T st0 initSign A_pass k ω0).remSlots[idx.val]'(by rw [(runTilePrefix_remSlots_invariants T st0 initSign A_pass k ω0).1 hns hk.le]; exact idx.isLt))).kind = .coupled)
    (ha_f : T.allAux = false) (hlate_s : ¬(T.isLate = true ∧ 1 ≤ s))
    (hcm_slot :
      let st := runTilePrefix T st0 initSign A_pass k ω0
      let x := st.remSlots[idx.val]'(by rw [(runTilePrefix_remSlots_invariants T st0 initSign A_pass k ω0).1 hns hk.le]; exact idx.isLt)
      let p_bit := bitPortOf T x hx_Q0; let T0 := tilePortT T st; let K0 := TrialUpdates.entryK T0; let F0 := TrialUpdates.entryF T0; let P0 := tilePortP T st
      let D_xx := ∑ q ∈ Finset.univ.erase p_bit, P0 p_bit * P0 q * F0 p_bit q
      let c_id : Bool → ℂ := fun fl =>
        (((coupledSlotUpdate P H s (st.curSt.site x) (st.savedSign x) fl).2.2.1 : ℂ) /
          (1 + ((coupledSlotUpdate P H s (st.curSt.site x) (st.savedSign x) fl).2.2.1 : ℂ) * tileDiagU T st x)) / ((Real.sqrt (P.w * T.t) : ℝ) : ℂ)
      (1 - K0 p_bit p_bit ≠ 0) ∧ D_xx ≠ 0 ∧ |P0 p_bit ^ 2 / D_xx| ≤ 2 ∧
      (∀ fl : Bool,
        let upd := coupledSlotUpdate P H s (st.curSt.site x) (st.savedSign x) fl
        1 / 2 ≤ ‖1 - (upd.2.2.1 : ℂ) * (st.curSt.site x).rExact‖ ∧
        1 / 2 ≤ ‖1 + (upd.2.2.1 : ℂ) * tileDiagU T st x‖) ∧
      ‖c_id false‖ ≤ 2 ∧
      (¬(T.isLate = true ∧ 1 ≤ s) → H.lam ^ 2 ≤ T.t ^ (2 * Freedman.aPar)) ∧
      |(∑ fl : Bool, Replay.flipStepWeight P.q s fl * ‖c_id fl‖ ^ 2) - 1| ≤ C_c2 * T.t ^ Freedman.aStarPar ∧
      (∑ fl : Bool, Replay.flipStepWeight P.q s fl * ‖c_id fl‖ ^ 4) ≤ C_c4 * H.lam ^ 2 / T.t)
    (b : PortIdx T → ℂ) {L_term Q_term : ℝ} (hL_nn : 0 ≤ L_term) (hQ_nn : 0 ≤ Q_term)
    (hsingle_vec :
      let st := runTilePrefix T st0 initSign A_pass k ω0
      let x := st.remSlots[idx.val]'(by rw [(runTilePrefix_remSlots_invariants T st0 initSign A_pass k ω0).1 hns hk.le]; exact idx.isLt)
      let p_bit := bitPortOf T x hx_Q0; let P0 := tilePortP T st; let F0 := TrialUpdates.entryF (tilePortT T st)
      let D_xx := ∑ q ∈ Finset.univ.erase p_bit, P0 p_bit * P0 q * F0 p_bit q
      ∀ c_val : ℂ, Traces.vecNormSq (rieszLMat T (singleSlotLWeight T st p_bit c_val D_xx) *ᵥ b) ≤
        64 * ‖c_val‖ ^ 2 * L_term + 16 * (‖c_val‖ ^ 2 - P0 p_bit ^ 2 / D_xx) ^ 2 * Q_term) :
    let W1 : ℝ := 64 * (1 + C_c2) + 256; let W2 : ℝ := 32 * (C_c4 + 20)
    let Δ := fun ω => (runTilePrefix T st0 initSign A_pass (k + 1) ω).recL - (runTilePrefix T st0 initSign A_pass k ω).recL
    ∑ u : (c : {c // c ∈ stepRestCoords T st0 initSign A_pass k hk ω0}) → TileVal H.L T.numSlots T.U_phys (H.m - s) c.1,
      (∏ c, (tileP T).margin c.1 (u c)) * Traces.vecNormSq (Δ (stepOverride T st0 initSign A_pass k hk ω0 idx ξ u) *ᵥ b) ≤
      W1 * L_term + (W2 * T.t ^ (2 * Freedman.aPar - 1)) * Q_term := by
  intro W1 W2 Δ
  have ht_pos := T.t_pos
  have hlen := (runTilePrefix_remSlots_invariants T st0 initSign A_pass k ω0).1 hns hk.le
  have hnd := (runTilePrefix_remSlots_invariants T st0 initSign A_pass k ω0).2
  set st := runTilePrefix T st0 initSign A_pass k ω0
  set x := st.remSlots[idx.val]'(by rw [hlen]; exact idx.isLt)
  set p_bit := bitPortOf T x hx_Q0; set P0 := tilePortP T st; set F0 := TrialUpdates.entryF (tilePortT T st)
  set D_xx := ∑ q ∈ Finset.univ.erase p_bit, P0 p_bit * P0 q * F0 p_bit q
  have hx_rem : x ∈ st.remSlots := List.getElem_mem (by rw [hlen]; exact idx.isLt)
  have hx_act : x ∈ st.curSt.activeSet := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hkc]; decide⟩
  have hge1_a : (1 : ℝ) ≤ T.t ^ (2 * Freedman.aPar - 1) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos ht_pos ht1 (by unfold Freedman.aPar; norm_num)
  let c_id : Bool → ℂ := fun fl =>
    (((coupledSlotUpdate P H s (st.curSt.site x) (st.savedSign x) fl).2.2.1 : ℂ) /
      (1 + ((coupledSlotUpdate P H s (st.curSt.site x) (st.savedSign x) fl).2.2.1 : ℂ) * tileDiagU T st x)) / ((Real.sqrt (P.w * T.t) : ℝ) : ℂ)
  have hΔ_s : ∀ u, Δ (stepOverride T st0 initSign A_pass k hk ω0 idx ξ u) =
      rieszLMat T (singleSlotLWeight T st p_bit (c_id (omegaNextFlip T (stepOverride T st0 initSign A_pass k hk ω0 idx ξ u) x)) D_xx) := fun u => by
    dsimp only [Δ]; rw [((tile_step_increment_cases T st0 initSign A_pass k hk ω0).2 hns idx ξ u).2.2.2.1 hx_Q0 hkc ha_f (fun h => hlate_s ⟨h.1, h.2.1⟩) |>.2]
    set fl := omegaNextFlip T (stepOverride T st0 initSign A_pass k hk ω0 idx ξ u) x
    refine step_single_slot_L_riesz hpre hnd hx_rem hx_act hx_Q0 hcm_slot.1 hcm_slot.2.1 ?_
    exact Or.inr ⟨hkc, fl, rfl, (hcm_slot.2.2.2.1 fl).1, (hcm_slot.2.2.2.1 fl).2, rfl, rfl, rfl, rfl, rfl⟩
  simp_rw [hΔ_s]
  have hmarg := (rest_prob_phys0_and_late_E2 T st0 initSign A_pass k hk ω0 hns idx ξ hx_rem hx_act).1
    (fun fl => Traces.vecNormSq (rieszLMat T (singleSlotLWeight T st p_bit (c_id fl) D_xx) *ᵥ b))
  simp only [smul_eq_mul] at hmarg; rw [hmarg]
  have hsum1 : ∑ fl : Bool, Replay.flipStepWeight P.q s fl = 1 := by rw [Fintype.sum_bool]; simp [Replay.flipStepWeight]
  have h2c : ∑ fl : Bool, Replay.flipStepWeight P.q s fl * ‖c_id fl‖ ^ 2 ≤ 1 + C_c2 := by
    have hta : T.t ^ Freedman.aStarPar ≤ 1 := Real.rpow_le_one ht_pos.le ht1 (by unfold Freedman.aStarPar Freedman.sPar; norm_num)
    have hmul := mul_le_mul_of_nonneg_left hta hCc2.le
    linarith [(abs_le.mp hcm_slot.2.2.2.2.2.2.1).2]
  have h4c : ∑ fl : Bool, Replay.flipStepWeight P.q s fl * ‖c_id fl‖ ^ 4 ≤ C_c4 * T.t ^ (2 * Freedman.aPar - 1) := by
    calc _ ≤ C_c4 * H.lam ^ 2 / T.t := hcm_slot.2.2.2.2.2.2.2
      _ ≤ C_c4 * T.t ^ (2 * Freedman.aPar) / T.t := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hcm_slot.2.2.2.2.2.1 hlate_s) hCc4.le) ht_pos.le
      _ = C_c4 * T.t ^ (2 * Freedman.aPar - 1) := by
          rw [mul_div_assoc]; congr 1; conv_lhs => rhs; rw [← Real.rpow_one T.t]
          exact (Real.rpow_sub ht_pos _ _).symm
  have hpt_fl : ∀ fl : Bool, Traces.vecNormSq (rieszLMat T (singleSlotLWeight T st p_bit (c_id fl) D_xx) *ᵥ b) ≤
      64 * ‖c_id fl‖ ^ 2 * L_term + 32 * (‖c_id fl‖ ^ 4 + 4) * Q_term := fun fl => by
    refine (hsingle_vec _).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right ?_ hQ_nn))
    have hD2 : (P0 p_bit ^ 2 / D_xx) ^ 2 ≤ 4 := by
      rw [← sq_abs]; exact (pow_le_pow_left₀ (abs_nonneg _) hcm_slot.2.2.1 2).trans_eq (by norm_num)
    have hsq : (‖c_id fl‖ ^ 2 - P0 p_bit ^ 2 / D_xx) ^ 2 ≤ 2 * (‖c_id fl‖ ^ 4 + 4) := by
      nlinarith only [sq_nonneg (‖c_id fl‖ ^ 2 + P0 p_bit ^ 2 / D_xx), hD2]
    linarith
  calc ∑ fl : Bool, Replay.flipStepWeight P.q s fl * Traces.vecNormSq (rieszLMat T (singleSlotLWeight T st p_bit (c_id fl) D_xx) *ᵥ b)
      ≤ ∑ fl : Bool, Replay.flipStepWeight P.q s fl * (64 * ‖c_id fl‖ ^ 2 * L_term + 32 * (‖c_id fl‖ ^ 4 + 4) * Q_term) :=
        Finset.sum_le_sum fun fl _ => mul_le_mul_of_nonneg_left (hpt_fl fl) (Replay.flipStepWeight_nonneg P.hq0 P.hq_lt1 s fl)
    _ = (64 * ∑ fl, Replay.flipStepWeight P.q s fl * ‖c_id fl‖ ^ 2) * L_term +
        (32 * (∑ fl, Replay.flipStepWeight P.q s fl * ‖c_id fl‖ ^ 4) + 128 * ∑ fl, Replay.flipStepWeight P.q s fl) * Q_term := by
        simp only [Fintype.sum_bool]; ring
    _ ≤ _ := by
        rw [hsum1, mul_one]
        have h1 : 64 * ∑ fl, Replay.flipStepWeight P.q s fl * ‖c_id fl‖ ^ 2 ≤ W1 := by dsimp only [W1]; linarith
        have h2 : 32 * (∑ fl, Replay.flipStepWeight P.q s fl * ‖c_id fl‖ ^ 4) + 128 ≤ W2 * T.t ^ (2 * Freedman.aPar - 1) := by
          dsimp only [W2]
          have h2a := mul_le_mul_of_nonneg_left h4c (by norm_num : (0 : ℝ) ≤ 32)
          have h2b := mul_le_mul_of_nonneg_left hge1_a (by norm_num : (0 : ℝ) ≤ 128)
          have h512 : (0 : ℝ) ≤ 512 * T.t ^ (2 * Freedman.aPar - 1) := mul_nonneg (by norm_num) (Real.rpow_nonneg ht_pos.le _)
          linarith [show 32 * (C_c4 + 20) * T.t ^ (2 * Freedman.aPar - 1) =
            32 * (C_c4 * T.t ^ (2 * Freedman.aPar - 1)) + 128 * T.t ^ (2 * Freedman.aPar - 1) + 512 * T.t ^ (2 * Freedman.aPar - 1) by ring]
        linarith [mul_le_mul_of_nonneg_right h1 hL_nn, mul_le_mul_of_nonneg_right h2 hQ_nn]

/-- Nonnegativity of the `E_1` cascade weight (plain real arithmetic). -/
private lemma step_L_var_Ue1_nonneg {P_max P_min c_A C_pre C_8 C_cross C_B C_casc C_G C_row C_H t lam Sb_f Fp_f Ep_f : ℝ}
    (hcA : 0 < c_A) (hPmax : 0 < P_max) (hPmin : 0 < P_min) (hC_pre : 0 < C_pre) (hC8 : 0 < C_8) (hCcr : 0 < C_cross)
    (hCB : 0 < C_B) (hCc : 0 < C_casc) (hCrow : 0 < C_row) (hCH : 0 < C_H) (ht_pos : 0 < t)
    (hSb_nn : 0 ≤ Sb_f) (hFp_nn : 0 ≤ Fp_f) (hEp_nn : 0 ≤ Ep_f) :
    0 ≤ (96 * P_max ^ 4 * C_B ^ 3 * C_casc ^ 2 * C_8 ^ 2 * (lam ^ 2 / t) * t ^ (Freedman.deltaPar / 2 + Freedman.etaPar - 9 * Freedman.uPar) +
      192 * P_max ^ 2 * C_B ^ 3 * C_casc ^ 2 * C_cross ^ 2 * (C_G + 3 * C_B) ^ 2 * t ^ (-9 * Freedman.uPar) +
      144 * P_max ^ 4 * C_casc ^ 4 * C_pre ^ 2 * C_row ^ 2 * C_B ^ 7 * t ^ (1 - 21 * Freedman.uPar) +
      576 * P_max ^ 4 * C_casc ^ 4 * C_pre ^ 2 * C_row ^ 2 * C_B ^ 7 * lam ^ 2 * t ^ (-12 * Freedman.uPar) +
      6144 * (P_max ^ 8 / P_min ^ 4) * C_B ^ 3 * C_pre ^ 2 * C_row ^ 2 * t ^ (1 - 9 * Freedman.uPar)) * Sb_f +
      192 * P_max ^ 2 * C_casc ^ 2 * C_cross ^ 2 * (C_pre / c_A + 3 * C_B) ^ 2 * (lam ^ 2 / t) * t ^ Freedman.sPar * Fp_f +
      72 * P_max ^ 4 * C_casc ^ 4 * (C_row + 1) ^ 2 * (C_pre ^ 2 + C_H) * (lam ^ 4 / t ^ 2) * t ^ (1 + Freedman.sPar) * Ep_f := by
  positivity

/-- Nonnegativity of the `E_2` cascade weight and of the `E_1` tail (plain real arithmetic). -/
private lemma step_L_var_Ue2_nonneg {P_max C_pre C_cross C_B C_casc C_G C_row t lam Sb_f : ℝ}
    (hPmax : 0 < P_max) (hC_pre : 0 < C_pre) (hCcr : 0 < C_cross)
    (hCB : 0 < C_B) (hCc : 0 < C_casc) (hCrow : 0 < C_row) (ht_pos : 0 < t) (hSb_nn : 0 ≤ Sb_f) :
    0 ≤ (192 * P_max ^ 2 * C_B ^ 3 * C_casc ^ 2 * C_cross ^ 2 * (C_G + 3 * C_B) ^ 2 * (lam ^ 2 / t) +
      144 * P_max ^ 4 * C_casc ^ 4 * C_pre ^ 2 * C_row ^ 2 * C_B ^ 7 * (lam ^ 4 / t)) * Sb_f := by
  positivity

private lemma step_L_var_E1tail_nonneg {P_max c_A C_pre C_cross C_B C_casc C_row C_H t lam Fp_f Ep_f : ℝ}
    (hcA : 0 < c_A) (hPmax : 0 < P_max) (hC_pre : 0 < C_pre) (hCcr : 0 < C_cross)
    (hCB : 0 < C_B) (hCc : 0 < C_casc) (hCrow : 0 < C_row) (hCH : 0 < C_H) (ht_pos : 0 < t)
    (hFp_nn : 0 ≤ Fp_f) (hEp_nn : 0 ≤ Ep_f) :
    0 ≤ 192 * P_max ^ 2 * C_casc ^ 2 * C_cross ^ 2 * (C_pre / c_A + 3 * C_B) ^ 2 * (lam ^ 2 / t) * t ^ Freedman.sPar * Fp_f +
      72 * P_max ^ 4 * C_casc ^ 4 * (C_row + 1) ^ 2 * (C_pre ^ 2 + C_H) * (lam ^ 4 / t ^ 2) * t ^ (1 + Freedman.sPar) * Ep_f := by
  positivity

/-- Squared norm of a sum of three vectors. -/
private lemma vecNormSq_add3_le {ι : Type*} [Fintype ι] (v1 v2 v3 : ι → ℂ) :
    Traces.vecNormSq (fun a => v1 a + v2 a + v3 a) ≤
      3 * (Traces.vecNormSq v1 + Traces.vecNormSq v2 + Traces.vecNormSq v3) := by
  have h3 : ∀ x1 x2 x3 : ℂ, ‖x1 + x2 + x3‖ ^ 2 ≤ 3 * (‖x1‖ ^ 2 + ‖x2‖ ^ 2 + ‖x3‖ ^ 2) := fun x1 x2 x3 => by
    have ht := norm_add_le (x1 + x2) x3 |>.trans (add_le_add (norm_add_le x1 x2) le_rfl)
    nlinarith only [pow_le_pow_left₀ (norm_nonneg _) ht 2, sq_nonneg (‖x1‖ - ‖x2‖), sq_nonneg (‖x2‖ - ‖x3‖), sq_nonneg (‖x1‖ - ‖x3‖)]
  unfold Traces.vecNormSq
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => h3 (v1 i) (v2 i) (v3 i)

/-- Splitting a Riesz-type weight into three pieces costs a factor `3` (and the Riesz bound a factor `4`). -/
private lemma riesz_split3_le {ι : Type*} [Fintype ι] (w w1 w2 w3 : ι → ι → ℝ) (f : ι → ℂ) {X B1 B2 B3 C : ℝ}
    (hX : X ≤ 4 * Traces.vecNormSq (fun a => ∑ j, (w a j : ℂ) * (f a - f j)))
    (hw : ∀ a j, w a j = w1 a j + w2 a j + w3 a j)
    (h1 : Traces.vecNormSq (fun a => ∑ j, (w1 a j : ℂ) * (f a - f j)) ≤ B1)
    (h2 : Traces.vecNormSq (fun a => ∑ j, (w2 a j : ℂ) * (f a - f j)) ≤ B2)
    (h3 : Traces.vecNormSq (fun a => ∑ j, (w3 a j : ℂ) * (f a - f j)) ≤ B3)
    (hC : 12 * (B1 + B2 + B3) ≤ C) : X ≤ C := by
  have hsplit : (fun a => ∑ j, (w a j : ℂ) * (f a - f j)) = fun a =>
      (∑ j, (w1 a j : ℂ) * (f a - f j)) + (∑ j, (w2 a j : ℂ) * (f a - f j)) + (∑ j, (w3 a j : ℂ) * (f a - f j)) := by
    funext a
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hw a j]; push_cast; ring
  have hle : Traces.vecNormSq (fun a => ∑ j, (w a j : ℂ) * (f a - f j)) ≤
      3 * (Traces.vecNormSq (fun a => ∑ j, (w1 a j : ℂ) * (f a - f j)) + Traces.vecNormSq (fun a => ∑ j, (w2 a j : ℂ) * (f a - f j)) +
        Traces.vecNormSq (fun a => ∑ j, (w3 a j : ℂ) * (f a - f j))) := by
    rw [hsplit]; exact vecNormSq_add3_le _ _ _
  linarith

set_option maxHeartbeats 2000000 in
/-- Coupled-slot variance helper for `step_L_var_unstopped`. -/
private lemma step_L_var_coupled_slot {B_cap : ℕ} {C_pre A_pass C_8 C_cross C_c2 C_c4 C_B0 C_casc0 C_B C_casc : ℝ}
    (hC_pre : 1 ≤ C_pre) (hC8 : 0 < C_8) (hCcr : 0 < C_cross) (hCc2 : 0 < C_c2) (hCc4 : 0 < C_c4)
    (hCB1 : 1 ≤ C_B) (hCB_ge0 : C_B0 ≤ C_B) (hCB_geB : (B_cap : ℝ) ≤ C_B) (hCB_ge3 : (4 * (B_cap : ℝ) + 5) ^ 3 ≤ C_B)
    (hCc1' : 1 ≤ C_casc) (hCc_ge0 : C_casc0 ≤ C_casc)
    {T : TileConfig P H s l} (st0 : GlobalStageState H.L) (initSign : Torus3D H.L → Bool)
    (hB_le : T.B_cap ≤ B_cap) (ht1 : T.t ≤ 1)
    (ht_q0 : T.t ≤ (1 / (12 * ((B_cap : ℝ) + 1))) ^ (1 / (5 - Freedman.uPar)))
    (hlam1 : H.lam ≤ 1) (k : ℕ) (hk : k < T.numSlots) (ω0 : TileOmega P H T)
    (hns : (runTilePrefix T st0 initSign A_pass k ω0).stopped = false)
    (hpre : TilePrestateCond P H T A_pass C_pre (runTilePrefix T st0 initSign A_pass k ω0))
    (hward_all : ∀ p : PortIdx T, 0 < tilePortMass2 T (runTilePrefix T st0 initSign A_pass k ω0) p →
      (∀ y : Torus3D H.L, y ∉ T.Q_0 → (1 / 2 : ℝ) * T.t ^ (-5 : ℝ) ≤ (ResetGeom.torusL1Dist H.L (portSite T p) y : ℝ)) →
      ∀ (u : PortIdx T) (V_del : Finset (PortIdx T)),
        ‖∑ q ∈ Finset.univ \ V_del, (tilePortP T (runTilePrefix T st0 initSign A_pass k ω0) q : ℂ) *
          star (tilePortT T (runTilePrefix T st0 initSign A_pass k ω0) u q) * tilePortT T (runTilePrefix T st0 initSign A_pass k ω0) p q‖ ≤
          C_cross * (‖(runTilePrefix T st0 initSign A_pass k ω0).fullG (portSite T u) (portSite T p)‖ + ((V_del.card : ℝ) + 1) * T.t))
    (hgram_star : ∀ p : PortIdx T, Traces.OpNormLe (Matrix.diagonal (fun i => tilePortT T (runTilePrefix T st0 initSign A_pass k ω0) i p) *
      (tilePortT T (runTilePrefix T st0 initSign A_pass k ω0)).map (starRingEnd ℂ))
      (C_8 * T.t ^ ((Freedman.deltaPar / 2 + Freedman.etaPar) / 2)))
    (idx : Fin (T.numSlots - k)) (ξ : Bool)
    (hx_Q0 : (runTilePrefix T st0 initSign A_pass k ω0).remSlots[idx.val]'(by rw [(runTilePrefix_remSlots_invariants T st0 initSign A_pass k ω0).1 hns hk.le]; exact idx.isLt) ∈ T.Q_0)
    (hkc : ((runTilePrefix T st0 initSign A_pass k ω0).curSt.site ((runTilePrefix T st0 initSign A_pass k ω0).remSlots[idx.val]'(by rw [(runTilePrefix_remSlots_invariants T st0 initSign A_pass k ω0).1 hns hk.le]; exact idx.isLt))).kind = .coupled)
    (ha_f : T.allAux = false)
    (hcm_slot :
      let st := runTilePrefix T st0 initSign A_pass k ω0
      let x := st.remSlots[idx.val]'(by rw [(runTilePrefix_remSlots_invariants T st0 initSign A_pass k ω0).1 hns hk.le]; exact idx.isLt)
      let p_bit := bitPortOf T x hx_Q0; let T0 := tilePortT T st; let K0 := TrialUpdates.entryK T0; let F0 := TrialUpdates.entryF T0; let P0 := tilePortP T st
      let D_xx := ∑ q ∈ Finset.univ.erase p_bit, P0 p_bit * P0 q * F0 p_bit q
      let c_id : Bool → ℂ := fun fl =>
        (((coupledSlotUpdate P H s (st.curSt.site x) (st.savedSign x) fl).2.2.1 : ℂ) /
          (1 + ((coupledSlotUpdate P H s (st.curSt.site x) (st.savedSign x) fl).2.2.1 : ℂ) * tileDiagU T st x)) / ((Real.sqrt (P.w * T.t) : ℝ) : ℂ)
      (1 - K0 p_bit p_bit ≠ 0) ∧ D_xx ≠ 0 ∧ |P0 p_bit ^ 2 / D_xx| ≤ 2 ∧
      (∀ fl : Bool,
        let upd := coupledSlotUpdate P H s (st.curSt.site x) (st.savedSign x) fl
        1 / 2 ≤ ‖1 - (upd.2.2.1 : ℂ) * (st.curSt.site x).rExact‖ ∧
        1 / 2 ≤ ‖1 + (upd.2.2.1 : ℂ) * tileDiagU T st x‖) ∧
      ‖c_id false‖ ≤ 2 ∧
      (¬(T.isLate = true ∧ 1 ≤ s) → H.lam ^ 2 ≤ T.t ^ (2 * Freedman.aPar)) ∧
      |(∑ fl : Bool, Replay.flipStepWeight P.q s fl * ‖c_id fl‖ ^ 2) - 1| ≤ C_c2 * T.t ^ Freedman.aStarPar ∧
      (∑ fl : Bool, Replay.flipStepWeight P.q s fl * ‖c_id fl‖ ^ 4) ≤ C_c4 * H.lam ^ 2 / T.t)
    (hcp_slot : T.isLate = true → 1 ≤ s →
      ∀ {ω' : TileOmega P H T},
      let st := runTilePrefix T st0 initSign A_pass k ω0
      let x := st.remSlots[idx.val]'(by rw [(runTilePrefix_remSlots_invariants T st0 initSign A_pass k ω0).1 hns hk.le]; exact idx.isLt)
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
        (cs.marked ⊆ Z ∧ cs.marked.card ≤ B_cap ∧ (Z.card : ℝ) ≤ C_B0 * T.t ^ (-3 * Freedman.uPar) ∧ (V_Z.card : ℝ) ≤ 2 * C_B0 * T.t ^ (-3 * Freedman.uPar)) ∧
        (rep x = bitPortOf T x hx_Q0 ∧ ∀ z ∈ Z, portSite T (rep z) = z ∧ rep z ∈ V_Z) ∧
        ((∀ u : PortIdx T, (0 < tilePortMass2 T preNext u ∧ u ∉ V_Z) ↔ (0 < tilePortMass2 T st u ∧ portSite T u ∈ st.curSt.activeSet \ Z)) ∧
          (∀ u : PortIdx T, 0 < tilePortMass2 T preNext u → u ∉ V_Z → tilePortP T preNext u = tilePortP T st u) ∧
          (∀ a b : PortIdx T, 0 < tilePortMass2 T preNext a → 0 < tilePortMass2 T preNext b → a ∉ V_Z → b ∉ V_Z →
            tilePortT T preNext a b - tilePortT T st a b =
              -∑ z : {z // z ∈ Z}, ∑ z' : {z // z ∈ Z}, C_port z z' * tilePortT T st a (rep z.1) * tilePortT T st (rep z'.1) b) ∧
          (∀ z z' : {z // z ∈ Z}, C_port z' z = C_port z z')) ∧
        ((∀ z z' : {z // z ∈ Z}, ‖C_port z z'‖ ≤ C_casc0 * (H.lam / Real.sqrt T.t)) ∧
          (∀ z z' : {z // z ∈ Z}, (z.1 ∉ cs.marked ∨ z'.1 ∉ cs.marked) → ‖C_port z z'‖ ≤ C_casc0)) ∧
        ((∀ u : PortIdx T, portSite T u ∈ st.curSt.activeSet \ Z → ∀ z ∈ cs.marked,
            ‖tilePortT T st u (rep z)‖ ≤ C_pre * Real.sqrt T.t * T.t ^ (Freedman.betaPar * Freedman.uPar)) ∧
          (let w0 : PortIdx T → PortIdx T → ℝ := fun a b => tilePortP T st a * tilePortP T st b * TrialUpdates.entryF (tilePortT T st) a b
           let MD : Matrix {v // v ∈ V_Z} {v // v ∈ V_Z} ℝ := fun u v => TrialUpdates.graphLaplacian w0 u.1 v.1
           let P_min := Real.sqrt (min P.q P.w) * (P.c_r / P.C_A)
           MD * MD⁻¹ = 1 ∧ ∀ a b : {v // v ∈ V_Z}, |MD⁻¹ a b| ≤ 4 / P_min ^ 2)))
    (b : PortIdx T → ℂ) {L_term Q_term : ℝ} (hL_nn : 0 ≤ L_term) (hQ_nn : 0 ≤ Q_term)
    (hsingle_vec :
      let st := runTilePrefix T st0 initSign A_pass k ω0
      let x := st.remSlots[idx.val]'(by rw [(runTilePrefix_remSlots_invariants T st0 initSign A_pass k ω0).1 hns hk.le]; exact idx.isLt)
      let p_bit := bitPortOf T x hx_Q0; let P0 := tilePortP T st; let F0 := TrialUpdates.entryF (tilePortT T st)
      let D_xx := ∑ q ∈ Finset.univ.erase p_bit, P0 p_bit * P0 q * F0 p_bit q
      ∀ c_val : ℂ, Traces.vecNormSq (rieszLMat T (singleSlotLWeight T st p_bit c_val D_xx) *ᵥ b) ≤
        64 * ‖c_val‖ ^ 2 * L_term + 16 * (‖c_val‖ ^ 2 - P0 p_bit ^ 2 / D_xx) ^ 2 * Q_term) :
    let st := runTilePrefix T st0 initSign A_pass k ω0
    let x := st.remSlots[idx.val]'(by rw [(runTilePrefix_remSlots_invariants T st0 initSign A_pass k ω0).1 hns hk.le]; exact idx.isLt)
    let p_bit := bitPortOf T x hx_Q0; let F0 := TrialUpdates.entryF (tilePortT T st)
    let M_inf := localPortEnergyGram T.Q_0 (H.clock 0) T.t
    let hM := (localPortEnergyGram_posDef_and_decomp T.Q_0 (H.clock_pos 0) T.t_pos).1
    let f := rieszInvSqrt M_inf hM *ᵥ b
    let P_max := P.C_r / P.c_A; let P_min := Real.sqrt (min P.q P.w) * (P.c_r / P.C_A); let C_G := (C_pre + P.C_r) / P.c_A
    let C_row : ℝ := 4 * (2 * P.C_A ^ 2 * (C_pre + P.C_r) / (P.q * P.c_r * P.c_A) + 2 * P.C_r ^ 2)
    let C_H : ℝ := 4 * (C_pre + C_pre ^ 4)
    let W1 : ℝ := 64 * (1 + C_c2) + 256; let W2 : ℝ := 32 * (C_c4 + 20)
    let K_e1_d : ℝ := 384 * P_max ^ 2 * C_casc ^ 2 * C_cross ^ 2 * (C_pre / P.c_A + 3 * C_B) ^ 2
    let K_e1_q : ℝ := 144 * P_max ^ 4 * C_casc ^ 4 * (C_row + 1) ^ 2 * (C_pre ^ 2 + C_H)
    let K_ball : ℝ := 192 * P_max ^ 4 * C_B ^ 3 * C_casc ^ 2 * C_8 ^ 2 +
      (384 * C_B ^ 3 + 1536 * C_B ^ 4) * P_max ^ 2 * C_casc ^ 2 * C_cross ^ 2 * (C_G + 3 * C_B) ^ 2 +
      (1296 * C_B ^ 7 + 1152 * C_B ^ 8) * P_max ^ 4 * C_casc ^ 4 * C_pre ^ 2 * C_row ^ 2 +
      6144 * (P_max ^ 8 / P_min ^ 4) * C_B ^ 3 * C_pre ^ 2 * C_row ^ 2
    let B_x := Finset.univ.filter fun p : PortIdx T => ResetGeom.torusLinfDist H.L x (portSite T p) ≤ (T.B_cap + 1) * T.R0
    let Δ := fun ω => (runTilePrefix T st0 initSign A_pass (k + 1) ω).recL - (runTilePrefix T st0 initSign A_pass k ω).recL
    ∑ u : (c : {c // c ∈ stepRestCoords T st0 initSign A_pass k hk ω0}) → TileVal H.L T.numSlots T.U_phys (H.m - s) c.1,
      (∏ c, (tileP T).margin c.1 (u c)) * Traces.vecNormSq (Δ (stepOverride T st0 initSign A_pass k hk ω0 idx ξ u) *ᵥ b) ≤
      (W1 * L_term + (W2 * T.t ^ (2 * Freedman.aPar - 1)) * Q_term) +
      K_e1_d * T.t ^ Freedman.sPar * (∑ a, F0 p_bit a * ‖f a‖ ^ 2) +
      K_e1_q * T.t ^ Freedman.sPar * TrialUpdates.localEdgeEnergy F0 f p_bit +
      K_ball * T.t ^ (Freedman.sPar + 3 * Freedman.uPar) * ∑ p ∈ B_x, ∑ j : PortIdx T, F0 p j * ‖f j‖ ^ 2 := by
  intro st x p_bit F0 M_inf hM f P_max P_min C_G C_row C_H W1 W2 K_e1_d K_e1_q K_ball B_x Δ
  classical
  have ht_pos := T.t_pos
  have hC_pos : 0 < C_pre := by linarith
  have hCB_pos : 0 < C_B := by linarith
  have hCc_pos : 0 < C_casc := by linarith
  have hCA := lt_of_lt_of_le P.hcA_pos P.hcA_le; have hCr := lt_of_lt_of_le P.hcr_pos P.hcr_le
  have hPmax_pos : 0 < P_max := div_pos hCr P.hcA_pos
  have hPmin_pos : 0 < P_min := mul_pos (Real.sqrt_pos.mpr (lt_min P.hq0 P.hw_pos)) (div_pos P.hcr_pos hCA)
  have hCG_pos : 0 < C_G := div_pos (by linarith) P.hcA_pos
  have hCrow_pos : 0 < C_row := by have := P.hq0; have := P.hcr_pos; have := P.hcA_pos; positivity
  have hCH_pos : 0 < C_H := by positivity
  have hlen := (runTilePrefix_remSlots_invariants T st0 initSign A_pass k ω0).1 hns hk.le
  have hnd := (runTilePrefix_remSlots_invariants T st0 initSign A_pass k ω0).2
  have hx_rem : x ∈ st.remSlots := List.getElem_mem (by rw [hlen]; exact idx.isLt)
  have hx_tile : x ∈ T.Q_tile := (runTilePrefix_slot_and_guard_invariants T st0 initSign A_pass k ω0).1 x hx_rem
  have hx_act : x ∈ st.curSt.activeSet := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hkc]; decide⟩
  have hge1_a : (1 : ℝ) ≤ T.t ^ (2 * Freedman.aPar - 1) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos ht_pos ht1 (by unfold Freedman.aPar; norm_num)
  set Sb_f := ∑ p ∈ B_x, ∑ j : PortIdx T, F0 p j * ‖f j‖ ^ 2
  set Fp_f := ∑ a, F0 p_bit a * ‖f a‖ ^ 2
  set Ep_f := TrialUpdates.localEdgeEnergy F0 f p_bit
  have hSb_nn : 0 ≤ Sb_f := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have hFp_nn : 0 ≤ Fp_f := Finset.sum_nonneg fun _ _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have hEp_nn : 0 ≤ Ep_f := Finset.sum_nonneg fun _ _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have hKe1d_nn : 0 ≤ K_e1_d := by have := P.hcA_pos; positivity
  have hKe1q_nn : 0 ≤ K_e1_q := by positivity
  have hKb_nn : 0 ≤ K_ball := by positivity
  by_cases hlate_s : T.isLate = true ∧ 1 ≤ s
  · have hlt_lam : T.t ^ Freedman.aPar < H.lam := of_decide_eq_true hlate_s.1
    have hlam_pos : 0 < H.lam := lt_trans (Real.rpow_pos_of_pos ht_pos _) hlt_lam
    have ht_lam := tile_isLate_t_div_lamSq hlate_s.1
    have hpr := (rest_prob_phys0_and_late_E2 T st0 initSign A_pass k hk ω0 hns idx ξ hx_rem hx_act).2 hlate_s.1 hlate_s.2
    have hE1 := rest_prob_E1_eq T st0 initSign A_pass k hk ω0 hns idx ξ hx_rem hx_act
    let isE2 := fun u => omegaNextFlip T (stepOverride T st0 initSign A_pass k hk ω0 idx ξ u) x = true ∧
      (omegaFinalSign T st.savedSign (stepOverride T st0 initSign A_pass k hk ω0 idx ξ u) x = st.savedSign x ∨
        ∃ z ∈ st.curSt.activeSet, z ≠ x ∧ ResetGeom.torusLinfDist H.L x z ≤ (T.B_cap + 1) * T.R0 ∧
          omegaFinalSign T st.savedSign (stepOverride T st0 initSign A_pass k hk ω0 idx ξ u) z ≠ st.savedSign z)
    set U_e1 : ℝ := (96 * P_max ^ 4 * C_B ^ 3 * C_casc ^ 2 * C_8 ^ 2 * (H.lam ^ 2 / T.t) * T.t ^ (Freedman.deltaPar / 2 + Freedman.etaPar - 9 * Freedman.uPar) +
      192 * P_max ^ 2 * C_B ^ 3 * C_casc ^ 2 * C_cross ^ 2 * (C_G + 3 * C_B) ^ 2 * T.t ^ (-9 * Freedman.uPar) +
      144 * P_max ^ 4 * C_casc ^ 4 * C_pre ^ 2 * C_row ^ 2 * C_B ^ 7 * T.t ^ (1 - 21 * Freedman.uPar) +
      576 * P_max ^ 4 * C_casc ^ 4 * C_pre ^ 2 * C_row ^ 2 * C_B ^ 7 * H.lam ^ 2 * T.t ^ (-12 * Freedman.uPar) +
      6144 * (P_max ^ 8 / P_min ^ 4) * C_B ^ 3 * C_pre ^ 2 * C_row ^ 2 * T.t ^ (1 - 9 * Freedman.uPar)) * Sb_f +
      192 * P_max ^ 2 * C_casc ^ 2 * C_cross ^ 2 * (C_pre / P.c_A + 3 * C_B) ^ 2 * (H.lam ^ 2 / T.t) * T.t ^ Freedman.sPar * Fp_f +
      72 * P_max ^ 4 * C_casc ^ 4 * (C_row + 1) ^ 2 * (C_pre ^ 2 + C_H) * (H.lam ^ 4 / T.t ^ 2) * T.t ^ (1 + Freedman.sPar) * Ep_f
    set U_e2 : ℝ := (192 * P_max ^ 2 * C_B ^ 3 * C_casc ^ 2 * C_cross ^ 2 * (C_G + 3 * C_B) ^ 2 * (H.lam ^ 2 / T.t) +
      144 * P_max ^ 4 * C_casc ^ 4 * C_pre ^ 2 * C_row ^ 2 * C_B ^ 7 * (H.lam ^ 4 / T.t)) * Sb_f
    have hUe1_nn : 0 ≤ U_e1 := step_L_var_Ue1_nonneg (P_max := P_max) (P_min := P_min) (c_A := P.c_A) (C_pre := C_pre) (C_8 := C_8)
      (C_cross := C_cross) (C_B := C_B) (C_casc := C_casc) (C_G := C_G) (C_row := C_row) (C_H := C_H) (t := T.t) (lam := H.lam)
      (Sb_f := Sb_f) (Fp_f := Fp_f) (Ep_f := Ep_f) P.hcA_pos hPmax_pos hPmin_pos hC_pos hC8 hCcr hCB_pos hCc_pos hCrow_pos hCH_pos ht_pos hSb_nn hFp_nn hEp_nn
    have hUe2_nn : 0 ≤ U_e2 := step_L_var_Ue2_nonneg (P_max := P_max) (C_pre := C_pre) (C_cross := C_cross) (C_B := C_B)
      (C_casc := C_casc) (C_G := C_G) (C_row := C_row) (t := T.t) (lam := H.lam) (Sb_f := Sb_f)
      hPmax_pos hC_pos hCcr hCB_pos hCc_pos hCrow_pos ht_pos hSb_nn
    have hpt_u : ∀ u, Traces.vecNormSq (Δ (stepOverride T st0 initSign A_pass k hk ω0 idx ξ u) *ᵥ b) ≤
        (W1 * L_term + (W2 * T.t ^ (2 * Freedman.aPar - 1)) * Q_term) +
        (if omegaNextFlip T (stepOverride T st0 initSign A_pass k hk ω0 idx ξ u) x = true then U_e1 else 0) +
        (if isE2 u then U_e2 else 0) := fun u => by
      set ω' := stepOverride T st0 initSign A_pass k hk ω0 idx ξ u
      have hW_nn : 0 ≤ W1 * L_term + (W2 * T.t ^ (2 * Freedman.aPar - 1)) * Q_term :=
        add_nonneg (mul_nonneg (by dsimp only [W1]; positivity) hL_nn) (mul_nonneg (mul_nonneg (by dsimp only [W2]; positivity) (Real.rpow_nonneg ht_pos.le _)) hQ_nn)
      by_cases hnf : omegaNextFlip T ω' x = true
      · rw [ite_eq_left hnf]
        have hrev_br := ((tile_step_increment_cases T st0 initSign A_pass k hk ω0).2 hns idx ξ u).2.2.2.2 hkc ha_f hlate_s.1 hlate_s.2 hnf
        set cs := bfsCascade T.B_cap T.R0 (st.curSt.activeSet \ st.curSt.pendingSet) st.savedSign (omegaFinalSign T st.savedSign ω') x
        cases hab : cs.aborted
        · obtain ⟨preN, h1, h2, h3, h4, h5, _, hLeq⟩ := hrev_br.2 hab
          dsimp only [Δ]; rw [hLeq]
          have hdist := bfsCascade_marked_dist_survivor T st0 initSign A_pass k ω0 x hx_rem hkc _ hab
          obtain ⟨rep, C_port, ⟨hmk_s, hmk_c, hZc, hVZc⟩, ⟨hrepx, hrepV⟩, ⟨hsurv, hPeq, hTeq, hCsym⟩, ⟨hCany, hCunm⟩, ⟨hmkT, hDinv⟩⟩ :=
            hcp_slot hlate_s.1 hlate_s.2 hdist hab preN h1 h2 h3 h4 h5
          have hbi := bfsCascade_invariants T.B_cap T.R0 (le_trans (by norm_num) T.hB_ge) (st.curSt.activeSet \ st.curSt.pendingSet) st.savedSign (omegaFinalSign T st.savedSign ω') x
          set V_Z := Finset.univ.filter fun p : PortIdx T => portSite T p ∈ cs.queried ∧ 0 < tilePortMass2 T st p
          set S := Finset.univ.filter fun u : PortIdx T => 0 < tilePortMass2 T preN u ∧ u ∉ V_Z
          have hloc := localLIncrement_cascade_wDiff_eq hpre.hGsym hCsym hPeq hTeq hDinv.1
          rw [hloc.1]
          have hrb := (rieszInvSqrt_vec_bounds T b).2.2
          have hward_Z : ∀ z ∈ cs.queried, ∀ u' : PortIdx T,
              ‖∑ q ∈ Finset.univ \ V_Z, (tilePortP T st q : ℂ) * star (tilePortT T st u' q) * tilePortT T st (rep z) q‖ ≤
                C_cross * (‖st.fullG (portSite T u') z‖ + ((V_Z.card : ℝ) + 1) * T.t) := fun z hz u' => by
            have hrz := hrepV z hz
            have hp_pos' : 0 < tilePortMass2 T st (rep z) := (Finset.mem_filter.mp hrz.2).2.2
            have hbuf_z : ∀ y : Torus3D H.L, y ∉ T.Q_0 → (1 / 2 : ℝ) * T.t ^ (-5 : ℝ) ≤ (ResetGeom.torusL1Dist H.L (portSite T (rep z)) y : ℝ) := fun y hy => by
              rw [hrz.1]; exact tile_ball_Q0_half_buffer hpre hB_le ht1 ht_q0 hx_tile (hbi.2.1 z hz) y hy
            simpa [hrz.1] using hward_all (rep z) hp_pos' hbuf_z u' V_Z
          have hlin := step_L_var_casc_pt_lin (V_Z := V_Z) (S := S) hC_pre hC8 hCcr hCB1 hCc1' hpre ht1 hlam_pos.le hx_Q0 hbi.2.1 hmk_s
            ((Nat.cast_le.mpr hmk_c).trans hCB_geB) (hZc.trans (mul_le_mul_of_nonneg_right hCB_ge0 (Real.rpow_nonneg ht_pos.le _)))
            (hVZc.trans (by nlinarith only [hCB_ge0, Real.rpow_nonneg ht_pos.le (-3 * Freedman.uPar)])) hrepx hrepV
            (fun u' => (Finset.mem_filter.trans (and_iff_right (Finset.mem_univ _))).trans (hsurv u'))
            (fun u' => Finset.mem_filter.trans (and_iff_right (Finset.mem_univ _)))
            (fun z z' => (hCany z z').trans (mul_le_mul_of_nonneg_right hCc_ge0 (by positivity)))
            (fun z z' hor => (hCunm z z' hor).trans hCc_ge0) hdist hward_Z (fun z _ => hgram_star (rep z)) f
          have hqd := step_L_var_casc_pt_quad (S := S) hC_pre hCB1 hCc1' hpre ht1 hlam_pos.le hx_Q0 hbi.2.1 hmk_s
            ((Nat.cast_le.mpr hmk_c).trans hCB_geB) (hZc.trans (mul_le_mul_of_nonneg_right hCB_ge0 (Real.rpow_nonneg ht_pos.le _)))
            hrepx (fun z hz => (hrepV z hz).1)
            (fun u' hu' => ((hsurv u').mp (Finset.mem_filter.mp hu').2).2)
            (fun z z' => (hCany z z').trans (mul_le_mul_of_nonneg_right hCc_ge0 (by positivity)))
            (fun z z' hor => (hCunm z z' hor).trans hCc_ge0) hmkT f
          have hsch := step_L_var_casc_pt_sch (V_Z := V_Z) (S := S) hC_pre hCB1 hpre ht1 hbi.2.1
            (hVZc.trans (by nlinarith only [hCB_ge0, Real.rpow_nonneg ht_pos.le (-3 * Freedman.uPar)]))
            (fun v hv => (Finset.mem_filter.mp hv).2.1) hDinv.2 f
          have hiff : ∀ a j : PortIdx T, (a ∈ S ∧ j ∈ S) ↔ (0 < tilePortMass2 T preN a ∧ 0 < tilePortMass2 T preN j ∧ a ∉ V_Z ∧ j ∉ V_Z) := fun a j => by
            have hS : ∀ v : PortIdx T, v ∈ S ↔ (0 < tilePortMass2 T preN v ∧ v ∉ V_Z) := fun v =>
              Finset.mem_filter.trans (and_iff_right (Finset.mem_univ _))
            rw [hS a, hS j]
            exact ⟨fun ⟨⟨h1, h2⟩, h3, h4⟩ => ⟨h1, h3, h2, h4⟩, fun ⟨h1, h3, h2, h4⟩ => ⟨⟨h1, h2⟩, h3, h4⟩⟩
          by_cases he2 : isE2 u
          · rw [ite_eq_left he2]
            have hnn_e1 : 0 ≤ 192 * P_max ^ 2 * C_casc ^ 2 * C_cross ^ 2 * (C_pre / P.c_A + 3 * C_B) ^ 2 * (H.lam ^ 2 / T.t) * T.t ^ Freedman.sPar * Fp_f +
                72 * P_max ^ 4 * C_casc ^ 4 * (C_row + 1) ^ 2 * (C_pre ^ 2 + C_H) * (H.lam ^ 4 / T.t ^ 2) * T.t ^ (1 + Freedman.sPar) * Ep_f :=
              step_L_var_E1tail_nonneg (P_max := P_max) (c_A := P.c_A) (C_pre := C_pre) (C_cross := C_cross) (C_B := C_B)
                (C_casc := C_casc) (C_row := C_row) (C_H := C_H) (t := T.t) (lam := H.lam) (Fp_f := Fp_f) (Ep_f := Ep_f)
                P.hcA_pos hPmax_pos hC_pos hCcr hCB_pos hCc_pos hCrow_pos hCH_pos ht_pos hFp_nn hEp_nn
            refine riesz_split3_le _ _ _ _ f (hrb _) ?_ hlin.2 hqd.2 hsch ?_
            · intro a j
              by_cases hc : a ∈ S ∧ j ∈ S
              · simp only [ite_eq_left hc, ite_eq_left ((hiff a j).mp hc)]; ring
              · simp only [ite_eq_right hc, ite_eq_right (fun h => hc ((hiff a j).mpr h)), add_zero]
            · dsimp only [U_e1, U_e2]; linarith
          · rw [ite_eq_right he2, add_zero]
            have hmk_eq : cs.marked = {x} := (hpr.2.2 ω' hnf he2).2.1
            refine riesz_split3_le _ _ _ _ f (hrb _) ?_ (hlin.1 hmk_eq) (hqd.1 hmk_eq) hsch ?_
            · intro a j
              by_cases hc : a ∈ S ∧ j ∈ S
              · simp only [ite_eq_left hc, ite_eq_left ((hiff a j).mp hc)]; ring
              · simp only [ite_eq_right hc, ite_eq_right (fun h => hc ((hiff a j).mpr h)), add_zero]
            · dsimp only [U_e1]; linarith
        · dsimp only [Δ]; rw [(hrev_br.1 hab).2, Matrix.zero_mulVec]
          simp only [Traces.vecNormSq, Pi.zero_apply, norm_zero, zero_pow two_ne_zero, Finset.sum_const_zero]
          exact add_nonneg (add_nonneg hW_nn hUe1_nn) (by split_ifs <;> [exact hUe2_nn; exact le_rfl])
      · rw [ite_eq_right hnf, add_zero, ite_eq_right (fun h : isE2 u => hnf h.1), add_zero]
        have hf0 : omegaNextFlip T ω' x = false := Bool.eq_false_iff.mpr hnf
        set D_xx := ∑ q ∈ Finset.univ.erase p_bit, tilePortP T st p_bit * tilePortP T st q * F0 p_bit q
        set c_f : ℂ := (((coupledSlotUpdate P H s (st.curSt.site x) (st.savedSign x) false).2.2.1 : ℂ) /
          (1 + ((coupledSlotUpdate P H s (st.curSt.site x) (st.savedSign x) false).2.2.1 : ℂ) * tileDiagU T st x)) / ((Real.sqrt (P.w * T.t) : ℝ) : ℂ)
        have hΔs : Δ ω' = rieszLMat T (singleSlotLWeight T st p_bit c_f D_xx) := by
          dsimp only [Δ]; rw [((tile_step_increment_cases T st0 initSign A_pass k hk ω0).2 hns idx ξ u).2.2.2.1 hx_Q0 hkc ha_f (fun h => hnf h.2.2) |>.2, hf0]
          refine step_single_slot_L_riesz hpre hnd hx_rem hx_act hx_Q0 hcm_slot.1 hcm_slot.2.1 ?_
          exact Or.inr ⟨hkc, false, rfl, (hcm_slot.2.2.2.1 false).1, (hcm_slot.2.2.2.1 false).2, rfl, rfl, rfl, rfl, rfl⟩
        rw [hΔs]; refine (hsingle_vec c_f).trans ?_
        have hcf : ‖c_f‖ ≤ 2 := hcm_slot.2.2.2.2.1
        have hc2 : 64 * ‖c_f‖ ^ 2 ≤ W1 := by
          have hsq : ‖c_f‖ ^ 2 ≤ 4 := (pow_le_pow_left₀ (norm_nonneg _) hcf 2).trans_eq (by norm_num)
          dsimp only [W1]; linarith
        have hc4 : 16 * (‖c_f‖ ^ 2 - tilePortP T st p_bit ^ 2 / D_xx) ^ 2 ≤ W2 * T.t ^ (2 * Freedman.aPar - 1) := by
          have hsq : ‖c_f‖ ^ 2 ≤ 4 := (pow_le_pow_left₀ (norm_nonneg _) hcf 2).trans_eq (by norm_num)
          have h1 : |‖c_f‖ ^ 2 - tilePortP T st p_bit ^ 2 / D_xx| ≤ 6 :=
            (abs_sub _ _).trans (by rw [abs_of_nonneg (sq_nonneg _)]; linarith [hcm_slot.2.2.1])
          have h2 : (‖c_f‖ ^ 2 - tilePortP T st p_bit ^ 2 / D_xx) ^ 2 ≤ 36 := by
            rw [← sq_abs]; exact (pow_le_pow_left₀ (abs_nonneg _) h1 2).trans_eq (by norm_num)
          have h3 : 16 * (‖c_f‖ ^ 2 - tilePortP T st p_bit ^ 2 / D_xx) ^ 2 ≤ W2 := by dsimp only [W2]; linarith
          exact h3.trans (le_mul_of_one_le_right (by dsimp only [W2]; positivity) hge1_a)
        exact add_le_add (mul_le_mul_of_nonneg_right hc2 hL_nn) (mul_le_mul_of_nonneg_right hc4 hQ_nn)
    have hpE1 : Replay.flipProb P.q s ≤ 2 * T.t / H.lam ^ 2 := hpr.1
    have hp1 : Replay.flipProb P.q s ≤ 1 := by
      rw [← hE1, ← rest_prob_sum_one T st0 initSign A_pass k hk ω0]
      exact Finset.sum_le_sum fun u _ => by split_ifs; exact le_rfl; exact Finset.prod_nonneg fun c _ => (tileP T).margin_nonneg c.1 (u c)
    have hball_plus1 : ((2 * ((T.B_cap + 1) * T.R0) + 1) ^ 3 : ℝ) + 1 ≤ 2 * C_B * T.t ^ (-3 * Freedman.uPar) := by
      have hge1 : (1 : ℝ) ≤ T.t ^ (-Freedman.uPar) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos ht_pos ht1 (by unfold Freedman.uPar; norm_num)
      have hR0 : (T.R0 : ℝ) ≤ 2 * T.t ^ (-Freedman.uPar) := by have := Nat.ceil_lt_add_one (Real.rpow_nonneg ht_pos.le (-Freedman.uPar)); unfold TileConfig.R0; linarith
      have hB_r : (T.B_cap : ℝ) ≤ (B_cap : ℝ) := by exact_mod_cast hB_le
      have hlin : (2 * ((T.B_cap + 1) * T.R0) + 1 : ℝ) ≤ (4 * (B_cap : ℝ) + 5) * T.t ^ (-Freedman.uPar) := by nlinarith only [hge1, hR0, hB_r]
      have hcb : (2 * ((T.B_cap + 1) * T.R0) + 1 : ℝ) ^ 3 ≤ C_B * T.t ^ (-3 * Freedman.uPar) := by
        calc _ ≤ ((4 * (B_cap : ℝ) + 5) * T.t ^ (-Freedman.uPar)) ^ 3 := pow_le_pow_left₀ (by positivity) hlin 3
          _ = (4 * (B_cap : ℝ) + 5) ^ 3 * T.t ^ (-3 * Freedman.uPar) := by
              rw [mul_pow, ← Real.rpow_natCast (T.t ^ _) 3, ← Real.rpow_mul ht_pos.le]; congr 2; push_cast; ring
          _ ≤ C_B * T.t ^ (-3 * Freedman.uPar) := mul_le_mul_of_nonneg_right hCB_ge3 (Real.rpow_nonneg ht_pos.le _)
      have hge3 : (1 : ℝ) ≤ T.t ^ (-3 * Freedman.uPar) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos ht_pos ht1 (by unfold Freedman.uPar; norm_num)
      nlinarith only [hcb, hge3, hCB1]
    have hpE2 : (∑ u, if isE2 u then ∏ c, (tileP T).margin c.1 (u c) else 0) ≤ 8 * C_B * T.t ^ (-3 * Freedman.uPar) * (T.t / H.lam ^ 2) ^ 2 :=
      hpr.2.1.trans (by push_cast; linarith [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hball_plus1 (by norm_num : (0 : ℝ) ≤ 4)) (sq_nonneg (T.t / H.lam ^ 2))])
    have hE12_le := step_L_var_coupled_slot_alg P.hcA_pos hPmax_pos hPmin_pos hC_pre hC8 hCcr hCB1 hCc1' hCG_pos hCrow_pos hCH_pos
      ht_pos ht1 hlam_pos hlam1 ht_lam.2 hpE1 hp1 hpE2 hSb_nn hFp_nn hEp_nn
    calc _ ≤ (∑ u : (c : {c // c ∈ stepRestCoords T st0 initSign A_pass k hk ω0}) → TileVal H.L T.numSlots T.U_phys (H.m - s) c.1,
            ∏ c, (tileP T).margin c.1 (u c)) * (W1 * L_term + (W2 * T.t ^ (2 * Freedman.aPar - 1)) * Q_term) +
          (∑ u : (c : {c // c ∈ stepRestCoords T st0 initSign A_pass k hk ω0}) → TileVal H.L T.numSlots T.U_phys (H.m - s) c.1,
            if omegaNextFlip T (stepOverride T st0 initSign A_pass k hk ω0 idx ξ u) x = true then ∏ c, (tileP T).margin c.1 (u c) else 0) * U_e1 +
          (∑ u : (c : {c // c ∈ stepRestCoords T st0 initSign A_pass k hk ω0}) → TileVal H.L T.numSlots T.U_phys (H.m - s) c.1,
            if isE2 u then ∏ c, (tileP T).margin c.1 (u c) else 0) * U_e2 := by
          rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
          refine Finset.sum_le_sum fun u _ => ?_
          have hw : 0 ≤ ∏ c, (tileP T).margin c.1 (u c) := Finset.prod_nonneg fun c _ => (tileP T).margin_nonneg c.1 (u c)
          have hmu := mul_le_mul_of_nonneg_left (hpt_u u) hw
          by_cases hnf : omegaNextFlip T (stepOverride T st0 initSign A_pass k hk ω0 idx ξ u) x = true <;> by_cases he2 : isE2 u <;>
            simp only [hnf, he2, Bool.false_eq_true, ↓reduceIte, zero_mul, add_zero] at hmu ⊢ <;> linarith
      _ = (W1 * L_term + (W2 * T.t ^ (2 * Freedman.aPar - 1)) * Q_term) +
          (Replay.flipProb P.q s * U_e1 + (∑ u, if isE2 u then ∏ c, (tileP T).margin c.1 (u c) else 0) * U_e2) := by
          rw [rest_prob_sum_one T st0 initSign A_pass k hk ω0, one_mul, hE1]; ring
      _ ≤ _ := by linarith
  · refine (step_L_var_coupled_nonlate hCc2 hCc4 st0 initSign ht1 k hk ω0 hns hpre idx ξ hx_Q0 hkc ha_f hlate_s hcm_slot b hL_nn hQ_nn hsingle_vec).trans ?_
    have hnn : 0 ≤ K_e1_d * T.t ^ Freedman.sPar * Fp_f + K_e1_q * T.t ^ Freedman.sPar * Ep_f + K_ball * T.t ^ (Freedman.sPar + 3 * Freedman.uPar) * Sb_f :=
      add_nonneg (add_nonneg (mul_nonneg (mul_nonneg hKe1d_nn (Real.rpow_nonneg ht_pos.le _)) hFp_nn)
        (mul_nonneg (mul_nonneg hKe1q_nn (Real.rpow_nonneg ht_pos.le _)) hEp_nn)) (mul_nonneg (mul_nonneg hKb_nn (Real.rpow_nonneg ht_pos.le _)) hSb_nn)
    linarith

/-- Unstopped one-step `L` variance quadratic-sum bound (`step_L_var_unstopped`). -/
private lemma step_L_var_unstopped {B_cap : ℕ} {C_pre A_pass C_8 C_cross C_c2 C_c4 C_B0 C_casc0 C_B C_casc : ℝ}
    (hC_pre : 1 ≤ C_pre) (hC8 : 0 < C_8) (hCcr : 0 < C_cross) (hCc2 : 0 < C_c2) (hCc4 : 0 < C_c4)
    (hCB1 : 1 ≤ C_B) (hCB_ge0 : C_B0 ≤ C_B) (hCB_geB : (B_cap : ℝ) ≤ C_B) (hCB_ge3 : (4 * (B_cap : ℝ) + 5) ^ 3 ≤ C_B)
    (hCc1' : 1 ≤ C_casc) (hCc_ge0 : C_casc0 ≤ C_casc)
    {T : TileConfig P H s l} (st0 : GlobalStageState H.L) (initSign : Torus3D H.L → Bool)
    (hB_le : T.B_cap ≤ B_cap) (ht1 : T.t ≤ 1)
    (ht_q0 : T.t ≤ (1 / (12 * ((B_cap : ℝ) + 1))) ^ (1 / (5 - Freedman.uPar)))
    (hlam1 : H.lam ≤ 1) (k : ℕ) (hk : k < T.numSlots) (ω0 : TileOmega P H T)
    (hns : (runTilePrefix T st0 initSign A_pass k ω0).stopped = false)
    (hpre : TilePrestateCond P H T A_pass C_pre (runTilePrefix T st0 initSign A_pass k ω0))
    (hward_all : ∀ p : PortIdx T, 0 < tilePortMass2 T (runTilePrefix T st0 initSign A_pass k ω0) p →
      (∀ y : Torus3D H.L, y ∉ T.Q_0 → (1 / 2 : ℝ) * T.t ^ (-5 : ℝ) ≤ (ResetGeom.torusL1Dist H.L (portSite T p) y : ℝ)) →
      ∀ (u : PortIdx T) (V_del : Finset (PortIdx T)),
        ‖∑ q ∈ Finset.univ \ V_del, (tilePortP T (runTilePrefix T st0 initSign A_pass k ω0) q : ℂ) *
          star (tilePortT T (runTilePrefix T st0 initSign A_pass k ω0) u q) * tilePortT T (runTilePrefix T st0 initSign A_pass k ω0) p q‖ ≤
          C_cross * (‖(runTilePrefix T st0 initSign A_pass k ω0).fullG (portSite T u) (portSite T p)‖ + ((V_del.card : ℝ) + 1) * T.t))
    (hgram_both : ∀ p : PortIdx T,
      Traces.OpNormLe (Matrix.diagonal (fun i => tilePortT T (runTilePrefix T st0 initSign A_pass k ω0) i p) * tilePortT T (runTilePrefix T st0 initSign A_pass k ω0))
        (C_8 * T.t ^ ((Freedman.deltaPar / 2 + Freedman.etaPar) / 2)) ∧
      Traces.OpNormLe (Matrix.diagonal (fun i => tilePortT T (runTilePrefix T st0 initSign A_pass k ω0) i p) *
        (tilePortT T (runTilePrefix T st0 initSign A_pass k ω0)).map (starRingEnd ℂ))
        (C_8 * T.t ^ ((Freedman.deltaPar / 2 + Freedman.etaPar) / 2)))
    (hcm_all : ∀ {x : Torus3D H.L}, let st := runTilePrefix T st0 initSign A_pass k ω0
      x ∈ st.remSlots → x ∈ st.curSt.activeSet → x ∈ T.Q_tile → ∀ (hx_Q0 : x ∈ T.Q_0),
      let p_bit := bitPortOf T x hx_Q0; let T0 := tilePortT T st; let K0 := TrialUpdates.entryK T0; let F0 := TrialUpdates.entryF T0; let P0 := tilePortP T st
      let D_xx := ∑ q ∈ Finset.univ.erase p_bit, P0 p_bit * P0 q * F0 p_bit q
      (1 - K0 p_bit p_bit ≠ 0) ∧ D_xx ≠ 0 ∧ |P0 p_bit ^ 2 / D_xx| ≤ 2 ∧
      (((st.curSt.site x).kind = .auxiliary ∨ T.allAux = true) →
        (∀ ξ : Bool, 1 / 2 ≤ ‖1 + (((Anderson3D.signVal ξ * Real.sqrt (P.w * T.t) : ℝ) : ℂ) +
          ((P.w * T.t : ℝ) : ℂ) * (st.curSt.site x).rExact / ((st.curSt.site x).ℓ : ℂ)) * tilePhysW T st x x‖) ∧
        |(2⁻¹ : ℝ) * (‖(auxSlotUpdate P T.t (st.curSt.site x) true (st.fullG x x)).2.2 / ((Real.sqrt (P.w * T.t) : ℝ) : ℂ)‖ ^ 2 +
          ‖(auxSlotUpdate P T.t (st.curSt.site x) false (st.fullG x x)).2.2 / ((Real.sqrt (P.w * T.t) : ℝ) : ℂ)‖ ^ 2) - 1| ≤
          C_c2 * T.t ^ Freedman.aStarPar ∧
        (2⁻¹ : ℝ) * (‖(auxSlotUpdate P T.t (st.curSt.site x) true (st.fullG x x)).2.2 / ((Real.sqrt (P.w * T.t) : ℝ) : ℂ)‖ ^ 4 +
          ‖(auxSlotUpdate P T.t (st.curSt.site x) false (st.fullG x x)).2.2 / ((Real.sqrt (P.w * T.t) : ℝ) : ℂ)‖ ^ 4) ≤ C_c4) ∧
      (((st.curSt.site x).kind = .coupled ∧ T.allAux = false) →
        let c_id : Bool → ℂ := fun fl =>
          (((coupledSlotUpdate P H s (st.curSt.site x) (st.savedSign x) fl).2.2.1 : ℂ) /
            (1 + ((coupledSlotUpdate P H s (st.curSt.site x) (st.savedSign x) fl).2.2.1 : ℂ) * tileDiagU T st x)) / ((Real.sqrt (P.w * T.t) : ℝ) : ℂ)
        (∀ fl : Bool,
          let upd := coupledSlotUpdate P H s (st.curSt.site x) (st.savedSign x) fl
          1 / 2 ≤ ‖1 - (upd.2.2.1 : ℂ) * (st.curSt.site x).rExact‖ ∧
          1 / 2 ≤ ‖1 + (upd.2.2.1 : ℂ) * tileDiagU T st x‖) ∧
        ‖c_id false‖ ≤ 2 ∧
        (¬(T.isLate = true ∧ 1 ≤ s) → H.lam ^ 2 ≤ T.t ^ (2 * Freedman.aPar)) ∧
        |(∑ fl : Bool, Replay.flipStepWeight P.q s fl * ‖c_id fl‖ ^ 2) - 1| ≤ C_c2 * T.t ^ Freedman.aStarPar ∧
        (∑ fl : Bool, Replay.flipStepWeight P.q s fl * ‖c_id fl‖ ^ 4) ≤ C_c4 * H.lam ^ 2 / T.t))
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
        (cs.marked ⊆ Z ∧ cs.marked.card ≤ B_cap ∧ (Z.card : ℝ) ≤ C_B0 * T.t ^ (-3 * Freedman.uPar) ∧ (V_Z.card : ℝ) ≤ 2 * C_B0 * T.t ^ (-3 * Freedman.uPar)) ∧
        (rep x = bitPortOf T x hx_Q0 ∧ ∀ z ∈ Z, portSite T (rep z) = z ∧ rep z ∈ V_Z) ∧
        ((∀ u : PortIdx T, (0 < tilePortMass2 T preNext u ∧ u ∉ V_Z) ↔ (0 < tilePortMass2 T st u ∧ portSite T u ∈ st.curSt.activeSet \ Z)) ∧
          (∀ u : PortIdx T, 0 < tilePortMass2 T preNext u → u ∉ V_Z → tilePortP T preNext u = tilePortP T st u) ∧
          (∀ a b : PortIdx T, 0 < tilePortMass2 T preNext a → 0 < tilePortMass2 T preNext b → a ∉ V_Z → b ∉ V_Z →
            tilePortT T preNext a b - tilePortT T st a b =
              -∑ z : {z // z ∈ Z}, ∑ z' : {z // z ∈ Z}, C_port z z' * tilePortT T st a (rep z.1) * tilePortT T st (rep z'.1) b) ∧
          (∀ z z' : {z // z ∈ Z}, C_port z' z = C_port z z')) ∧
        ((∀ z z' : {z // z ∈ Z}, ‖C_port z z'‖ ≤ C_casc0 * (H.lam / Real.sqrt T.t)) ∧
          (∀ z z' : {z // z ∈ Z}, (z.1 ∉ cs.marked ∨ z'.1 ∉ cs.marked) → ‖C_port z z'‖ ≤ C_casc0)) ∧
        ((∀ u : PortIdx T, portSite T u ∈ st.curSt.activeSet \ Z → ∀ z ∈ cs.marked,
            ‖tilePortT T st u (rep z)‖ ≤ C_pre * Real.sqrt T.t * T.t ^ (Freedman.betaPar * Freedman.uPar)) ∧
          (let w0 : PortIdx T → PortIdx T → ℝ := fun a b => tilePortP T st a * tilePortP T st b * TrialUpdates.entryF (tilePortT T st) a b
           let MD : Matrix {v // v ∈ V_Z} {v // v ∈ V_Z} ℝ := fun u v => TrialUpdates.graphLaplacian w0 u.1 v.1
           let P_min := Real.sqrt (min P.q P.w) * (P.c_r / P.C_A)
           MD * MD⁻¹ = 1 ∧ ∀ a b : {v // v ∈ V_Z}, |MD⁻¹ a b| ≤ 4 / P_min ^ 2)))
    (b : PortIdx T → ℂ) :
    let P_max := P.C_r / P.c_A; let P_min := Real.sqrt (min P.q P.w) * (P.c_r / P.C_A)
    let C_G := (C_pre + P.C_r) / P.c_A; let C_GF := 2 * C_pre ^ 2 * C_G ^ 2 + 2 * C_pre / P.c_A ^ 2
    let C_row : ℝ := 4 * (2 * P.C_A ^ 2 * (C_pre + P.C_r) / (P.q * P.c_r * P.c_A) + 2 * P.C_r ^ 2)
    let C_H : ℝ := 4 * (C_pre + C_pre ^ 4)
    let W1 : ℝ := 64 * (1 + C_c2) + 256; let W2 : ℝ := 32 * (C_c4 + 20)
    let K_e1_d : ℝ := 384 * P_max ^ 2 * C_casc ^ 2 * C_cross ^ 2 * (C_pre / P.c_A + 3 * C_B) ^ 2
    let K_e1_q : ℝ := 144 * P_max ^ 4 * C_casc ^ 4 * (C_row + 1) ^ 2 * (C_pre ^ 2 + C_H)
    let K_ball : ℝ := 192 * P_max ^ 4 * C_B ^ 3 * C_casc ^ 2 * C_8 ^ 2 +
      (384 * C_B ^ 3 + 1536 * C_B ^ 4) * P_max ^ 2 * C_casc ^ 2 * C_cross ^ 2 * (C_G + 3 * C_B) ^ 2 +
      (1296 * C_B ^ 7 + 1152 * C_B ^ 8) * P_max ^ 4 * C_casc ^ 4 * C_pre ^ 2 * C_row ^ 2 +
      6144 * (P_max ^ 8 / P_min ^ 4) * C_B ^ 3 * C_pre ^ 2 * C_row ^ 2
    let C_vL : ℝ := (8 * W1 * P_max ^ 2 * C_cross ^ 2 * (C_GF + 4 * C_row) +
      16 * W1 * P_max ^ 4 * (C_8 ^ 2 + C_pre ^ 4) * C_row +
      4 * W2 * P_max ^ 4 * (C_row + 1) ^ 2 * (C_pre ^ 2 + C_H) * C_pre / P_min ^ 2) +
      4 * K_e1_d * C_row + 2 * K_e1_q * C_pre / P_min ^ 2 + 4 * C_B * C_row * K_ball
    let Δ := fun ω => (runTilePrefix T st0 initSign A_pass (k + 1) ω).recL - (runTilePrefix T st0 initSign A_pass k ω).recL
    ∑ idx : Fin (T.numSlots - k), (2⁻¹ : ℝ) * ∑ ξ : Bool,
      ∑ u : (c : {c // c ∈ stepRestCoords T st0 initSign A_pass k hk ω0}) → TileVal H.L T.numSlots T.U_phys (H.m - s) c.1,
        (∏ c, (tileP T).margin c.1 (u c)) * Traces.vecNormSq (Δ (stepOverride T st0 initSign A_pass k hk ω0 idx ξ u) *ᵥ b) ≤
      C_vL * T.t ^ Freedman.sPar * Traces.vecNormSq b := by
  intro P_max P_min C_G C_GF C_row C_H W1 W2 K_e1_d K_e1_q K_ball C_vL Δ
  classical
  have ht_pos := T.t_pos
  have hC_pos : 0 < C_pre := by linarith
  have hCB_pos : 0 < C_B := by linarith
  have hCc_pos : 0 < C_casc := by linarith
  have hCA := lt_of_lt_of_le P.hcA_pos P.hcA_le; have hCr := lt_of_lt_of_le P.hcr_pos P.hcr_le
  have hPmax_pos : 0 < P_max := div_pos hCr P.hcA_pos
  have hPmin_pos : 0 < P_min := mul_pos (Real.sqrt_pos.mpr (lt_min P.hq0 P.hw_pos)) (div_pos P.hcr_pos hCA)
  have hCG_pos : 0 < C_G := div_pos (by linarith) P.hcA_pos
  have hCrow_pos : 0 < C_row := by have := P.hq0; have := P.hcr_pos; have := P.hcA_pos; positivity
  have hCH_pos : 0 < C_H := by positivity
  have hKe1d_nn : 0 ≤ K_e1_d := by have := P.hcA_pos; positivity
  have hKe1q_nn : 0 ≤ K_e1_q := by positivity
  have hKb_nn : 0 ≤ K_ball := by positivity
  set st := runTilePrefix T st0 initSign A_pass k ω0
  have hlen := (runTilePrefix_remSlots_invariants T st0 initSign A_pass k ω0).1 hns hk.le
  have hnd := (runTilePrefix_remSlots_invariants T st0 initSign A_pass k ω0).2
  have hQ0_all : ∀ idx : Fin (T.numSlots - k), st.remSlots[idx.val]'(by rw [hlen]; exact idx.isLt) ∈ T.Q_0 := fun idx =>
    hpre.hrem_sub_Q0 _ (List.getElem_mem (by rw [hlen]; exact idx.isLt))
  have htile_all : ∀ idx : Fin (T.numSlots - k), st.remSlots[idx.val]'(by rw [hlen]; exact idx.isLt) ∈ T.Q_tile := fun idx =>
    (runTilePrefix_slot_and_guard_invariants T st0 initSign A_pass k ω0).1 _ (List.getElem_mem (by rw [hlen]; exact idx.isLt))
  let pOf : Fin (T.numSlots - k) → PortIdx T := fun idx => bitPortOf T (st.remSlots[idx.val]'(by rw [hlen]; exact idx.isLt)) (hQ0_all idx)
  have hpOf_inj : Function.Injective pOf := tile_rem_bitPort_inj hnd hlen hQ0_all
  set M_inf := localPortEnergyGram T.Q_0 (H.clock 0) T.t
  have hM := (localPortEnergyGram_posDef_and_decomp T.Q_0 (H.clock_pos 0) T.t_pos).1
  set f := rieszInvSqrt M_inf hM *ᵥ b
  set T0 := tilePortT T st; set F0 := TrialUpdates.entryF T0; set P0 := tilePortP T st; set T0c := T0.map (starRingEnd ℂ)
  have her := tilePrestate_portT_entry_row_fourth hpre ht1
  have hTsym : ∀ a j, T0 j a = T0 a j := fun a j => by simpa [Matrix.transpose_apply] using congrFun (congrFun (tilePortT_transpose hpre.hGsym) a) j
  have hrb := rieszInvSqrt_vec_bounds T b
  have hge1_a : (1 : ℝ) ≤ T.t ^ (2 * Freedman.aPar - 1) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos ht_pos ht1 (by unfold Freedman.aPar; norm_num)
  let S_p : PortIdx T → Finset (PortIdx T) := fun p => Finset.univ.filter fun u => 0 < tilePortMass2 T st u ∧ u ≠ p
  let D_L : PortIdx T → ℝ := fun p => Traces.vecNormSq (fun a => if a ∈ S_p p then
    (P0 a : ℂ) * T0 a p * (∑ j ∈ Finset.univ \ {p}, (P0 j : ℂ) * star (T0 a j) * T0 p j) * f a else 0)
  let O1_L : PortIdx T → ℝ := fun p => Traces.vecNormSq (fun a => if a ∈ S_p p then
    (P0 a : ℂ) * (T0 a p * (T0 *ᵥ (fun j => (P0 j : ℂ) * star (T0 a j) * f j)) p -
      T0 a p * T0 p p * ((P0 p : ℂ) * star (T0 a p) * f p)) else 0)
  let O2_L : PortIdx T → ℝ := fun p => Traces.vecNormSq (fun a => if a ∈ S_p p then
    (P0 a : ℂ) * (T0c a p * (T0c *ᵥ (fun j => (P0 j : ℂ) * T0 a j * f j)) p -
      T0c a p * T0c p p * ((P0 p : ℂ) * T0 a p * f p)) else 0)
  let Q_L : PortIdx T → ℝ := fun p => Traces.vecNormSq (fun a => if a ∈ S_p p then
    ∑ j ∈ S_p p, ((P0 a * P0 j * F0 a p * F0 p j : ℝ) : ℂ) * (f a - f j) else 0)
  let actIdx : Finset (Fin (T.numSlots - k)) := Finset.univ.filter fun idx => (st.curSt.site (st.remSlots[idx.val]'(by rw [hlen]; exact idx.isLt))).kind ≠ .terminal
  have hslot_var : ∀ idx : Fin (T.numSlots - k),
      (2⁻¹ : ℝ) * ∑ ξ : Bool, ∑ u, (∏ c, (tileP T).margin c.1 (u c)) * Traces.vecNormSq (Δ (stepOverride T st0 initSign A_pass k hk ω0 idx ξ u) *ᵥ b) ≤
      (if idx ∈ actIdx then W1 * (D_L (pOf idx) + O1_L (pOf idx) + O2_L (pOf idx)) + (W2 * T.t ^ (2 * Freedman.aPar - 1)) * Q_L (pOf idx) else 0) +
      K_e1_d * T.t ^ Freedman.sPar * (∑ a, F0 (pOf idx) a * ‖f a‖ ^ 2) +
      K_e1_q * T.t ^ Freedman.sPar * TrialUpdates.localEdgeEnergy F0 f (pOf idx) +
      K_ball * T.t ^ (Freedman.sPar + 3 * Freedman.uPar) *
        ∑ p ∈ Finset.univ.filter (fun p : PortIdx T => ResetGeom.torusLinfDist H.L (st.remSlots[idx.val]'(by rw [hlen]; exact idx.isLt)) (portSite T p) ≤ (T.B_cap + 1) * T.R0),
          ∑ j : PortIdx T, F0 p j * ‖f j‖ ^ 2 := fun idx => by
    set x := st.remSlots[idx.val]'(by rw [hlen]; exact idx.isLt)
    have hrest_nn : 0 ≤ K_e1_d * T.t ^ Freedman.sPar * (∑ a, F0 (pOf idx) a * ‖f a‖ ^ 2) +
        K_e1_q * T.t ^ Freedman.sPar * TrialUpdates.localEdgeEnergy F0 f (pOf idx) +
        K_ball * T.t ^ (Freedman.sPar + 3 * Freedman.uPar) *
          ∑ p ∈ Finset.univ.filter (fun p : PortIdx T => ResetGeom.torusLinfDist H.L x (portSite T p) ≤ (T.B_cap + 1) * T.R0),
            ∑ j : PortIdx T, F0 p j * ‖f j‖ ^ 2 :=
      add_nonneg (add_nonneg
        (mul_nonneg (mul_nonneg hKe1d_nn (Real.rpow_nonneg ht_pos.le _)) (Finset.sum_nonneg fun _ _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)))
        (mul_nonneg (mul_nonneg hKe1q_nn (Real.rpow_nonneg ht_pos.le _)) (Finset.sum_nonneg fun _ _ => mul_nonneg (sq_nonneg _) (sq_nonneg _))))
        (mul_nonneg (mul_nonneg hKb_nn (Real.rpow_nonneg ht_pos.le _)) (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)))
    by_cases hkt : (st.curSt.site x).kind = .terminal
    · have hΔ0 : ∀ ξ u, Δ (stepOverride T st0 initSign A_pass k hk ω0 idx ξ u) = 0 := fun ξ u =>
        ((tile_step_increment_cases T st0 initSign A_pass k hk ω0).2 hns idx ξ u).2.1 hkt |>.2
      simp only [hΔ0, Matrix.zero_mulVec, Traces.vecNormSq, Pi.zero_apply, norm_zero, zero_pow two_ne_zero, Finset.sum_const_zero, mul_zero]
      have hna : idx ∉ actIdx := fun h => (Finset.mem_filter.mp h).2 hkt
      rw [ite_eq_right hna, zero_add]; linarith
    · have ha_mem : idx ∈ actIdx := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hkt⟩
      rw [ite_eq_left ha_mem]
      have hx_rem := List.getElem_mem (by rw [hlen]; exact idx.isLt)
      have hx_act : x ∈ st.curSt.activeSet := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hkt⟩
      have hcm := hcm_all hx_rem hx_act (htile_all idx) (hQ0_all idx)
      set D_xx := ∑ q ∈ Finset.univ.erase (pOf idx), P0 (pOf idx) * P0 q * F0 (pOf idx) q
      have hL_nn : 0 ≤ D_L (pOf idx) + O1_L (pOf idx) + O2_L (pOf idx) := add_nonneg (add_nonneg (Traces.vecNormSq_nonneg _) (Traces.vecNormSq_nonneg _)) (Traces.vecNormSq_nonneg _)
      have hQ_nn : 0 ≤ Q_L (pOf idx) := Traces.vecNormSq_nonneg _
      have hsingle_vec : ∀ c_val : ℂ, Traces.vecNormSq (rieszLMat T (singleSlotLWeight T st (pOf idx) c_val D_xx) *ᵥ b) ≤
          64 * ‖c_val‖ ^ 2 * (D_L (pOf idx) + O1_L (pOf idx) + O2_L (pOf idx)) + 16 * (‖c_val‖ ^ 2 - P0 (pOf idx) ^ 2 / D_xx) ^ 2 * Q_L (pOf idx) := fun c_val =>
        singleSlotLWeight_vecNormSq_le hpre (pOf idx) c_val D_xx b
      by_cases hka : (st.curSt.site x).kind = .auxiliary ∨ T.allAux = true
      · have haux := hcm.2.2.2.1 hka
        let c_a : Bool → ℂ := fun ξ => (auxSlotUpdate P T.t (st.curSt.site x) ξ (st.fullG x x)).2.2 / ((Real.sqrt (P.w * T.t) : ℝ) : ℂ)
        have hΔ_s : ∀ ξ u, Δ (stepOverride T st0 initSign A_pass k hk ω0 idx ξ u) = rieszLMat T (singleSlotLWeight T st (pOf idx) (c_a ξ) D_xx) := fun ξ u => by
          dsimp only [Δ]; rw [((tile_step_increment_cases T st0 initSign A_pass k hk ω0).2 hns idx ξ u).2.2.1 (hQ0_all idx) hkt hka |>.2]
          refine step_single_slot_L_riesz hpre hnd hx_rem hx_act (hQ0_all idx) hcm.1 hcm.2.1 ?_
          exact Or.inl ⟨hka, ξ, rfl, haux.1 ξ, rfl, rfl, rfl, rfl, rfl⟩
        have h2a : (2⁻¹ : ℝ) * (‖c_a true‖ ^ 2 + ‖c_a false‖ ^ 2) ≤ 1 + C_c2 := by
          have hta : T.t ^ Freedman.aStarPar ≤ 1 := Real.rpow_le_one ht_pos.le ht1 (by unfold Freedman.aStarPar Freedman.sPar; norm_num)
          nlinarith only [(abs_le.mp haux.2.1).2, mul_le_mul_of_nonneg_left hta hCc2.le]
        have h4a : ∀ ξ, (‖c_a ξ‖ ^ 2 - P0 (pOf idx) ^ 2 / D_xx) ^ 2 ≤ 2 * (‖c_a ξ‖ ^ 4 + 4) := fun ξ => by
          have hD2 : (P0 (pOf idx) ^ 2 / D_xx) ^ 2 ≤ 4 := by rw [← sq_abs]; exact (pow_le_pow_left₀ (abs_nonneg _) hcm.2.2.1 2).trans_eq (by norm_num)
          nlinarith only [sq_nonneg (‖c_a ξ‖ ^ 2 + P0 (pOf idx) ^ 2 / D_xx), hD2]
        have hξ_s : ∀ ξ : Bool, ∑ u : (c : {c // c ∈ stepRestCoords T st0 initSign A_pass k hk ω0}) → TileVal H.L T.numSlots T.U_phys (H.m - s) c.1,
            (∏ c, (tileP T).margin c.1 (u c)) * Traces.vecNormSq (Δ (stepOverride T st0 initSign A_pass k hk ω0 idx ξ u) *ᵥ b) =
            Traces.vecNormSq (rieszLMat T (singleSlotLWeight T st (pOf idx) (c_a ξ) D_xx) *ᵥ b) := fun ξ => by
          simp_rw [hΔ_s ξ, ← Finset.sum_mul, rest_prob_sum_one T st0 initSign A_pass k hk ω0, one_mul]
        calc _ = (2⁻¹ : ℝ) * ∑ ξ : Bool, Traces.vecNormSq (rieszLMat T (singleSlotLWeight T st (pOf idx) (c_a ξ) D_xx) *ᵥ b) := by
              rw [Finset.sum_congr rfl fun ξ _ => hξ_s ξ]
          _ ≤ (2⁻¹ : ℝ) * ∑ ξ : Bool, (64 * ‖c_a ξ‖ ^ 2 * (D_L (pOf idx) + O1_L (pOf idx) + O2_L (pOf idx)) + 32 * (‖c_a ξ‖ ^ 4 + 4) * Q_L (pOf idx)) :=
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ξ _ => (hsingle_vec _).trans
                (add_le_add le_rfl (mul_le_mul_of_nonneg_right (by linarith [h4a ξ]) hQ_nn))) (by norm_num)
          _ = (64 * ((2⁻¹ : ℝ) * (‖c_a true‖ ^ 2 + ‖c_a false‖ ^ 2))) * (D_L (pOf idx) + O1_L (pOf idx) + O2_L (pOf idx)) +
              (32 * ((2⁻¹ : ℝ) * (‖c_a true‖ ^ 4 + ‖c_a false‖ ^ 4) + 4)) * Q_L (pOf idx) := by rw [Fintype.sum_bool]; ring
          _ ≤ _ := by
              have h1 : 64 * ((2⁻¹ : ℝ) * (‖c_a true‖ ^ 2 + ‖c_a false‖ ^ 2)) ≤ W1 := by dsimp only [W1]; linarith
              have h2 : 32 * ((2⁻¹ : ℝ) * (‖c_a true‖ ^ 4 + ‖c_a false‖ ^ 4) + 4) ≤ W2 * T.t ^ (2 * Freedman.aPar - 1) := by
                have := haux.2.2; dsimp only [W2]
                have h2a : 32 * ((2⁻¹ : ℝ) * (‖c_a true‖ ^ 4 + ‖c_a false‖ ^ 4) + 4) ≤ 32 * (C_c4 + 20) := by linarith
                have h2b := mul_le_mul_of_nonneg_left hge1_a (by positivity : 0 ≤ 32 * (C_c4 + 20))
                linarith
              linarith [mul_le_mul_of_nonneg_right h1 hL_nn, mul_le_mul_of_nonneg_right h2 hQ_nn]
      · have hkc : (st.curSt.site x).kind = .coupled := by
          cases hk_x : (st.curSt.site x).kind with
          | terminal => exact absurd hk_x hkt
          | auxiliary => exact absurd (Or.inl hk_x) hka
          | coupled => rfl
        have ha_f : T.allAux = false := Bool.eq_false_iff.mpr fun h => hka (Or.inr h)
        have hcmc := hcm.2.2.2.2 ⟨hkc, ha_f⟩
        have hξ_var : ∀ ξ : Bool, ∑ u, (∏ c, (tileP T).margin c.1 (u c)) * Traces.vecNormSq (Δ (stepOverride T st0 initSign A_pass k hk ω0 idx ξ u) *ᵥ b) ≤
            (W1 * (D_L (pOf idx) + O1_L (pOf idx) + O2_L (pOf idx)) + (W2 * T.t ^ (2 * Freedman.aPar - 1)) * Q_L (pOf idx)) +
            K_e1_d * T.t ^ Freedman.sPar * (∑ a, F0 (pOf idx) a * ‖f a‖ ^ 2) +
            K_e1_q * T.t ^ Freedman.sPar * TrialUpdates.localEdgeEnergy F0 f (pOf idx) +
            K_ball * T.t ^ (Freedman.sPar + 3 * Freedman.uPar) *
              ∑ p ∈ Finset.univ.filter (fun p : PortIdx T => ResetGeom.torusLinfDist H.L x (portSite T p) ≤ (T.B_cap + 1) * T.R0),
                ∑ j : PortIdx T, F0 p j * ‖f j‖ ^ 2 := fun ξ =>
          step_L_var_coupled_slot hC_pre hC8 hCcr hCc2 hCc4 hCB1 hCB_ge0 hCB_geB hCB_ge3 hCc1' hCc_ge0 st0 initSign
            hB_le ht1 ht_q0 hlam1 k hk ω0 hns hpre hward_all (fun p => (hgram_both p).2) idx ξ (hQ0_all idx) hkc ha_f
            ⟨hcm.1, hcm.2.1, hcm.2.2.1, hcmc.1, hcmc.2.1, hcmc.2.2.1, hcmc.2.2.2.1, hcmc.2.2.2.2⟩
            (fun hlat hs1 {ω'} hd hab preN h1 h2 h3 h4 h5 => hcp_all hlat hs1 ha_f hx_rem hx_act hkc (htile_all idx) (hQ0_all idx) hd hab preN h1 h2 h3 h4 h5)
            b hL_nn hQ_nn hsingle_vec
        rw [Fintype.sum_bool]; linarith [hξ_var true, hξ_var false]
  have hsum_s : ∑ idx : Fin (T.numSlots - k), (if idx ∈ actIdx then W1 * (D_L (pOf idx) + O1_L (pOf idx) + O2_L (pOf idx)) + (W2 * T.t ^ (2 * Freedman.aPar - 1)) * Q_L (pOf idx) else 0) ≤
      (8 * W1 * P_max ^ 2 * C_cross ^ 2 * (C_GF + 4 * C_row) + 16 * W1 * P_max ^ 4 * (C_8 ^ 2 + C_pre ^ 4) * C_row +
        4 * W2 * P_max ^ 4 * (C_row + 1) ^ 2 * (C_pre ^ 2 + C_H) * C_pre / P_min ^ 2) * T.t ^ Freedman.sPar * Traces.vecNormSq b := by
    rw [← Finset.sum_filter]
    have hfilt_eq : Finset.univ.filter (fun idx : Fin (T.numSlots - k) => idx ∈ actIdx) = actIdx := by ext i; simp
    rw [hfilt_eq, ← Finset.sum_image (f := fun p => W1 * (D_L p + O1_L p + O2_L p) + (W2 * T.t ^ (2 * Freedman.aPar - 1)) * Q_L p) (fun i _ j _ h => hpOf_inj h)]
    refine step_L_var_single_le hC_pre hC8 hCcr (by dsimp only [W1]; positivity) (by dsimp only [W2]; positivity) hpre ht1 (fun p => (hgram_both p).1) (actIdx.image pOf) (fun p hp => ?_) b
    obtain ⟨idx, hidx, rfl⟩ := Finset.mem_image.mp hp
    set x := st.remSlots[idx.val]'(by rw [hlen]; exact idx.isLt)
    have hx_rem := List.getElem_mem (by rw [hlen]; exact idx.isLt)
    have hx_act : x ∈ st.curSt.activeSet := Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hidx).2⟩
    have hp_pos : 0 < tilePortMass2 T st (pOf idx) := by
      unfold pOf tilePortMass2; rw [portSite_bitPortOf, portIsBit_bitPortOf, ite_eq_right (not_not.mpr hx_act), ite_eq_left hx_rem, ite_eq_left rfl]; exact P.hw_pos
    have hbuf_p : ∀ y : Torus3D H.L, y ∉ T.Q_0 → (1 / 2 : ℝ) * T.t ^ (-5 : ℝ) ≤ (ResetGeom.torusL1Dist H.L (portSite T (pOf idx)) y : ℝ) := fun y hy => by
      dsimp only [pOf]; rw [portSite_bitPortOf]; linarith [hpre.hQ0_buffer x (htile_all idx) y hy, Real.rpow_nonneg ht_pos.le (-5 : ℝ)]
    refine ⟨hp_pos, fun u => (hward_all (pOf idx) hp_pos hbuf_p u {pOf idx}).trans_eq ?_⟩
    rw [Finset.card_singleton, Nat.cast_one]; ring
  have hsum_e1d : ∑ idx : Fin (T.numSlots - k), K_e1_d * T.t ^ Freedman.sPar * (∑ a, F0 (pOf idx) a * ‖f a‖ ^ 2) ≤
      4 * K_e1_d * C_row * T.t ^ Freedman.sPar * Traces.vecNormSq b := by
    rw [← Finset.mul_sum]
    have hsub : ∑ idx : Fin (T.numSlots - k), ∑ a, F0 (pOf idx) a * ‖f a‖ ^ 2 ≤ 4 * C_row * Traces.vecNormSq b := by
      calc _ = ∑ p ∈ Finset.univ.image pOf, ∑ a, F0 p a * ‖f a‖ ^ 2 := (Finset.sum_image (fun i _ j _ h => hpOf_inj h)).symm
        _ ≤ ∑ p : PortIdx T, ∑ a, F0 p a * ‖f a‖ ^ 2 := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => Finset.sum_nonneg fun _ _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)
        _ = ∑ a : PortIdx T, (∑ p, F0 a p) * ‖f a‖ ^ 2 := by
            rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun a _ => ?_
            rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun p _ => by simp [F0, TrialUpdates.entryF, hTsym p a]
        _ ≤ ∑ a, C_row * ‖f a‖ ^ 2 := Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_right (her.2.2.1 a) (sq_nonneg _)
        _ = C_row * Traces.vecNormSq f := (Finset.mul_sum _ _ _).symm
        _ ≤ 4 * C_row * Traces.vecNormSq b := (mul_le_mul_of_nonneg_left hrb.2.1 hCrow_pos.le).trans_eq (by ring)
    exact (mul_le_mul_of_nonneg_left hsub (mul_nonneg hKe1d_nn (Real.rpow_nonneg ht_pos.le _))).trans_eq (by ring)
  have hsum_e1q : ∑ idx : Fin (T.numSlots - k), K_e1_q * T.t ^ Freedman.sPar * TrialUpdates.localEdgeEnergy F0 f (pOf idx) ≤
      (2 * K_e1_q * C_pre / P_min ^ 2) * T.t ^ Freedman.sPar * Traces.vecNormSq b := by
    rw [← Finset.mul_sum]
    have hsub : ∑ idx : Fin (T.numSlots - k), TrialUpdates.localEdgeEnergy F0 f (pOf idx) ≤ (2 * C_pre / P_min ^ 2) * Traces.vecNormSq b := by
      calc _ = ∑ p ∈ Finset.univ.image pOf, TrialUpdates.localEdgeEnergy F0 f p := (Finset.sum_image (fun i _ j _ h => hpOf_inj h)).symm
        _ ≤ ∑ p : PortIdx T, TrialUpdates.localEdgeEnergy F0 f p := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => Finset.sum_nonneg fun _ _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)
        _ ≤ (2 * C_pre / P_min ^ 2) * Traces.vecNormSq b := by
            rw [← hrb.1]; unfold TrialUpdates.localEdgeEnergy; rw [Finset.sum_comm]; exact (tilePrestate_portP_pos_of_T_ne hpre).2.2.2 f
    exact (mul_le_mul_of_nonneg_left hsub (mul_nonneg hKe1q_nn (Real.rpow_nonneg ht_pos.le _))).trans_eq (by ring)
  have hsum_ball : ∑ idx : Fin (T.numSlots - k), K_ball * T.t ^ (Freedman.sPar + 3 * Freedman.uPar) *
      ∑ p ∈ Finset.univ.filter (fun p : PortIdx T => ResetGeom.torusLinfDist H.L (st.remSlots[idx.val]'(by rw [hlen]; exact idx.isLt)) (portSite T p) ≤ (T.B_cap + 1) * T.R0),
        ∑ j : PortIdx T, F0 p j * ‖f j‖ ^ 2 ≤ 4 * C_B * C_row * K_ball * T.t ^ Freedman.sPar * Traces.vecNormSq b := by
    rw [← Finset.mul_sum]
    have hhit : ∑ idx : Fin (T.numSlots - k), ∑ p ∈ Finset.univ.filter (fun p : PortIdx T => ResetGeom.torusLinfDist H.L (st.remSlots[idx.val]'(by rw [hlen]; exact idx.isLt)) (portSite T p) ≤ (T.B_cap + 1) * T.R0),
        ∑ j : PortIdx T, F0 p j * ‖f j‖ ^ 2 ≤ 4 * C_B * C_row * T.t ^ (-3 * Freedman.uPar) * Traces.vecNormSq b := by
      have hswap : ∑ idx : Fin (T.numSlots - k), ∑ p ∈ Finset.univ.filter (fun p : PortIdx T => ResetGeom.torusLinfDist H.L (st.remSlots[idx.val]'(by rw [hlen]; exact idx.isLt)) (portSite T p) ≤ (T.B_cap + 1) * T.R0),
          ∑ j : PortIdx T, F0 p j * ‖f j‖ ^ 2 =
        ∑ p : PortIdx T, ((Finset.univ.filter fun idx : Fin (T.numSlots - k) => ResetGeom.torusLinfDist H.L (st.remSlots[idx.val]'(by rw [hlen]; exact idx.isLt)) (portSite T p) ≤ (T.B_cap + 1) * T.R0).card : ℝ) *
          ∑ j : PortIdx T, F0 p j * ‖f j‖ ^ 2 := by
        simp_rw [Finset.sum_filter]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun p _ => ?_
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
      rw [hswap]
      calc _ ≤ ∑ p : PortIdx T, (C_B * T.t ^ (-3 * Freedman.uPar)) * ∑ j, F0 p j * ‖f j‖ ^ 2 :=
            Finset.sum_le_sum fun p _ => mul_le_mul_of_nonneg_right ((tile_cascade_ball_hit_count hnd hlen hB_le ht1 (portSite T p)).trans
              (mul_le_mul_of_nonneg_right hCB_ge3 (Real.rpow_nonneg ht_pos.le _))) (Finset.sum_nonneg fun _ _ => mul_nonneg (sq_nonneg _) (sq_nonneg _))
        _ = C_B * T.t ^ (-3 * Freedman.uPar) * ∑ j, (∑ p, F0 j p) * ‖f j‖ ^ 2 := by
            rw [← Finset.mul_sum, Finset.sum_comm]; congr 1; refine Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun p _ => by simp [F0, TrialUpdates.entryF, hTsym p j]
        _ ≤ C_B * T.t ^ (-3 * Freedman.uPar) * ∑ j, C_row * ‖f j‖ ^ 2 :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (her.2.2.1 j) (sq_nonneg _)) (by positivity)
        _ = C_B * C_row * T.t ^ (-3 * Freedman.uPar) * Traces.vecNormSq f := by rw [← Finset.mul_sum]; simp only [Traces.vecNormSq]; ring
        _ ≤ 4 * C_B * C_row * T.t ^ (-3 * Freedman.uPar) * Traces.vecNormSq b := (mul_le_mul_of_nonneg_left hrb.2.1 (by positivity)).trans_eq (by ring)
    have hcancel : T.t ^ (Freedman.sPar + 3 * Freedman.uPar) * T.t ^ (-3 * Freedman.uPar) = T.t ^ Freedman.sPar := by
      rw [← Real.rpow_add ht_pos]; congr 1; ring
    exact (mul_le_mul_of_nonneg_left hhit (mul_nonneg hKb_nn (Real.rpow_nonneg ht_pos.le _))).trans_eq (by
      calc K_ball * T.t ^ (Freedman.sPar + 3 * Freedman.uPar) * (4 * C_B * C_row * T.t ^ (-3 * Freedman.uPar) * Traces.vecNormSq b)
          = 4 * C_B * C_row * K_ball * (T.t ^ (Freedman.sPar + 3 * Freedman.uPar) * T.t ^ (-3 * Freedman.uPar)) * Traces.vecNormSq b := by ring
        _ = _ := by rw [hcancel])
  calc _ ≤ (∑ idx : Fin (T.numSlots - k), (if idx ∈ actIdx then W1 * (D_L (pOf idx) + O1_L (pOf idx) + O2_L (pOf idx)) + (W2 * T.t ^ (2 * Freedman.aPar - 1)) * Q_L (pOf idx) else 0)) +
          (∑ idx : Fin (T.numSlots - k), K_e1_d * T.t ^ Freedman.sPar * (∑ a, F0 (pOf idx) a * ‖f a‖ ^ 2)) +
          (∑ idx : Fin (T.numSlots - k), K_e1_q * T.t ^ Freedman.sPar * TrialUpdates.localEdgeEnergy F0 f (pOf idx)) +
          (∑ idx : Fin (T.numSlots - k), K_ball * T.t ^ (Freedman.sPar + 3 * Freedman.uPar) *
            ∑ p ∈ Finset.univ.filter (fun p : PortIdx T => ResetGeom.torusLinfDist H.L (st.remSlots[idx.val]'(by rw [hlen]; exact idx.isLt)) (portSite T p) ≤ (T.B_cap + 1) * T.R0),
              ∑ j : PortIdx T, F0 p j * ‖f j‖ ^ 2) := by
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        exact Finset.sum_le_sum fun idx _ => hslot_var idx
    _ ≤ _ := by dsimp only [C_vL]; linarith

/-! ### 5. Main Exported Theorems (`step_L_moments` and `tile_matrix_channels_of_prestate`) -/

/-- **Channel 6 One-Step Matrix Moments (`recL`)**:
proves the complete 4-part `TileChannelStepBounds.hL` contract (operator-norm drift, centered jump,
and both PSD conditional variance bounds) directly from `TilePrestateCond`. -/
theorem step_L_moments (P : ScaleParams) (B_cap : ℕ) (hB : 100 ≤ B_cap)
    (C_pre A_pass : ℝ) (hC_pre : 1 ≤ C_pre) (hA_pass : 1 ≤ A_pass) :
    ∃ (C_mL C_vL C_bL t_L lam_L : ℝ),
      0 < C_mL ∧ 0 < C_vL ∧ 0 < C_bL ∧ 0 < t_L ∧ t_L ≤ 1 / 2 ∧ 0 < lam_L ∧ lam_L ≤ 1 ∧
      ∀ {H : HorizonConfig P} {s l : ℕ} (T : TileConfig P H s l)
        (st0 : GlobalStageState H.L) (initSign : Torus3D H.L → Bool),
        T.B_cap ≤ B_cap → T.t ≤ t_L → H.lam ≤ lam_L →
        (∀ k < T.numSlots, ∀ ω : TileOmega P H T,
          (runTilePrefix T st0 initSign A_pass k ω).stopped = false →
          TilePrestateCond P H T A_pass C_pre (runTilePrefix T st0 initSign A_pass k ω)) →
        ∀ k < T.numSlots,
          let Δ := fun ω => (runTilePrefix T st0 initSign A_pass (k + 1) ω).recL -
            (runTilePrefix T st0 initSign A_pass k ω).recL
          let μ := finCondExp (tileP T) (prefixTranscript T st0 initSign A_pass k) Δ
          (∀ ω, ‖μ ω‖ ≤ C_mL * T.t ^ Freedman.aStarPar / ((T.numSlots - k : ℕ) : ℝ)) ∧
          (∀ ω, ‖Δ ω - μ ω‖ ≤ C_bL * T.t ^ Freedman.sPar) ∧
          (∀ ω, ((((C_vL * T.t ^ Freedman.sPar / ((T.numSlots - k : ℕ) : ℝ) : ℝ) : ℂ) •
              (1 : Matrix (PortIdx T) (PortIdx T) ℂ)) -
            finCondExp (tileP T) (prefixTranscript T st0 initSign A_pass k) (fun ω' => Δ ω' * (Δ ω')ᴴ) ω).PosSemidef) ∧
          (∀ ω, ((((C_vL * T.t ^ Freedman.sPar / ((T.numSlots - k : ℕ) : ℝ) : ℝ) : ℂ) •
              (1 : Matrix (PortIdx T) (PortIdx T) ℂ)) -
            finCondExp (tileP T) (prefixTranscript T st0 initSign A_pass k) (fun ω' => (Δ ω')ᴴ * Δ ω') ω).PosSemidef) := by
  classical
  obtain ⟨_, C_cross, t_ward, _, hCcr, ht_ward, _, hward_all⟩ := tilePrestate_port_ward_local P C_pre hC_pre
  obtain ⟨C_8, hC8, hgram_all⟩ := tilePrestate_portT_weighted_gram_opNormLe P C_pre hC_pre
  obtain ⟨C_ward, C_c1, C_c2, C_c4, C_cmax, t_c, lam_c, hCw, hCc1, hCc2, hCc4, _, htc, htc_half, hlc, hlc1, hcm_all⟩ :=
    tile_single_slot_c_moments P C_pre hC_pre
  obtain ⟨C_B0, C_casc0, t_casc, lam_casc, _, _, ht_casc, _, hlcasc, _, hcp_all⟩ :=
    tile_cascade_port_bounds P B_cap hB C_pre A_pass hC_pre hA_pass
  have hCA := lt_of_lt_of_le P.hcA_pos P.hcA_le; have hCr := lt_of_lt_of_le P.hcr_pos P.hcr_le
  let P_max := P.C_r / P.c_A; let P_min := Real.sqrt (min P.q P.w) * (P.c_r / P.C_A)
  let C_G := (C_pre + P.C_r) / P.c_A; let C_GF := 2 * C_pre ^ 2 * C_G ^ 2 + 2 * C_pre / P.c_A ^ 2
  let C_row : ℝ := 4 * (2 * P.C_A ^ 2 * (C_pre + P.C_r) / (P.q * P.c_r * P.c_A) + 2 * P.C_r ^ 2)
  let C_T : ℝ := 2 * (P.C_A / (P.q * P.c_r) + P.C_r)
  let C_H : ℝ := 4 * (C_pre + C_pre ^ 4)
  have hPmax_pos : 0 < P_max := div_pos hCr P.hcA_pos
  have hPmin_pos : 0 < P_min := mul_pos (Real.sqrt_pos.mpr (lt_min P.hq0 P.hw_pos)) (div_pos P.hcr_pos hCA)
  have hCG_pos : 0 < C_G := div_pos (by linarith) P.hcA_pos
  have hCrow_pos : 0 < C_row := by have := P.hq0; have := P.hcr_pos; have := P.hcA_pos; positivity
  have hCT_pos : 0 < C_T := by have := P.hq0; have := P.hcr_pos; positivity
  have hCH_pos : 0 < C_H := by positivity
  let C_B : ℝ := max C_B0 (max 1 (max (B_cap : ℝ) ((4 * (B_cap : ℝ) + 5) ^ 3)))
  let C_casc : ℝ := max C_casc0 1
  let M_c : ℝ := max C_cmax 2
  have hCB_ge0 : C_B0 ≤ C_B := le_max_left _ _
  have hCB1 : 1 ≤ C_B := (le_max_left _ _).trans (le_max_right _ _)
  have hCB_geB : (B_cap : ℝ) ≤ C_B := ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have hCB_ge3 : (4 * (B_cap : ℝ) + 5) ^ 3 ≤ C_B := ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have hCc_ge0 : C_casc0 ≤ C_casc := le_max_left _ _
  have hCc1' : 1 ≤ C_casc := le_max_right _ _
  have hMc_ge : C_cmax ≤ M_c := le_max_left _ _
  have hMc2 : 2 ≤ M_c := le_max_right _ _
  have hMc1 : 1 ≤ M_c := by linarith
  have hCB_pos : 0 < C_B := by linarith
  have hCc_pos : 0 < C_casc := by linarith
  have hMc_pos : 0 < M_c := by linarith
  let M2L : ℝ := C_c2 + 2 * C_ward / P_min
  let C_mL : ℝ := (4 * P_max ^ 2 * C_T * C_c1 * C_pre / P_min ^ 2 + 32 * P_max ^ 2 * C_c1 * C_pre * C_row +
      4 * P_max ^ 2 * M2L * C_row * C_pre / P_min ^ 2) +
    8 * P_max ^ 2 * C_row * C_T * (8 * C_casc * C_B ^ 2 + 16 * (C_casc + M_c) * C_B ^ 3) +
    640 * (P_max ^ 2 + P_max ^ 4 / P_min ^ 2) * (C_casc + M_c) ^ 2 * C_pre ^ 2 * C_B ^ 5 * (C_row ^ 2 + C_row + 1)
  let B_single : ℝ := 8 * P_max * M_c * C_pre * C_cross * (C_G + 2) + 8 * P_max ^ 2 * M_c * C_8 * C_pre + 8 * P_max ^ 2 * (M_c ^ 2 + 2) * C_pre ^ 2 * C_row
  let B_casc : ℝ := 16 * P_max * C_B ^ 2 * C_casc * C_pre * C_cross * (C_G + 3 * C_B) + 8 * P_max ^ 2 * C_B ^ 2 * C_casc * C_8 * C_pre +
    32 * P_max ^ 2 * C_B ^ 4 * C_casc ^ 2 * C_pre ^ 2 * C_row + 128 * C_B ^ 2 * P_max ^ 4 * C_pre ^ 2 * C_row / P_min ^ 2
  let C_bL : ℝ := 2 * max B_single B_casc
  let W1 : ℝ := 64 * (1 + C_c2) + 256; let W2 : ℝ := 32 * (C_c4 + 20)
  let K_e1_d : ℝ := 384 * P_max ^ 2 * C_casc ^ 2 * C_cross ^ 2 * (C_pre / P.c_A + 3 * C_B) ^ 2
  let K_e1_q : ℝ := 144 * P_max ^ 4 * C_casc ^ 4 * (C_row + 1) ^ 2 * (C_pre ^ 2 + C_H)
  let K_ball : ℝ := 192 * P_max ^ 4 * C_B ^ 3 * C_casc ^ 2 * C_8 ^ 2 +
    (384 * C_B ^ 3 + 1536 * C_B ^ 4) * P_max ^ 2 * C_casc ^ 2 * C_cross ^ 2 * (C_G + 3 * C_B) ^ 2 +
    (1296 * C_B ^ 7 + 1152 * C_B ^ 8) * P_max ^ 4 * C_casc ^ 4 * C_pre ^ 2 * C_row ^ 2 +
    6144 * (P_max ^ 8 / P_min ^ 4) * C_B ^ 3 * C_pre ^ 2 * C_row ^ 2
  let C_vL : ℝ := (8 * W1 * P_max ^ 2 * C_cross ^ 2 * (C_GF + 4 * C_row) +
    16 * W1 * P_max ^ 4 * (C_8 ^ 2 + C_pre ^ 4) * C_row +
    4 * W2 * P_max ^ 4 * (C_row + 1) ^ 2 * (C_pre ^ 2 + C_H) * C_pre / P_min ^ 2) +
    4 * K_e1_d * C_row + 2 * K_e1_q * C_pre / P_min ^ 2 + 4 * C_B * C_row * K_ball
  let t_q0 : ℝ := (1 / (12 * ((B_cap : ℝ) + 1))) ^ (1 / (5 - Freedman.uPar))
  let t_L : ℝ := min t_c (min t_casc (min t_ward t_q0))
  let lam_L : ℝ := min lam_c lam_casc
  have ht_q0_pos : 0 < t_q0 := Real.rpow_pos_of_pos (by positivity) _
  have hCmL_pos : 0 < C_mL := by positivity
  have hCvL_pos : 0 < C_vL := by have := P.hcA_pos; positivity
  have hCbL_pos : 0 < C_bL := by
    have h1 : 0 < B_single := by dsimp only [B_single]; positivity
    dsimp only [C_bL]; linarith [le_max_left B_single B_casc]
  refine ⟨C_mL, C_vL, C_bL, t_L, lam_L, hCmL_pos, hCvL_pos, hCbL_pos,
    lt_min htc (lt_min ht_casc (lt_min ht_ward ht_q0_pos)), (min_le_left _ _).trans htc_half,
    lt_min hlc hlcasc, (min_le_left _ _).trans hlc1, ?_⟩
  intro H s l T st0 initSign hB_le ht_le hlam_le hpre_all k hk Δ μ
  have ht_pos := T.t_pos
  have ht_c : T.t ≤ t_c := ht_le.trans (min_le_left _ _)
  have ht_cs : T.t ≤ t_casc := ht_le.trans ((min_le_right _ _).trans (min_le_left _ _))
  have ht_w : T.t ≤ t_ward := ht_le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have ht_q : T.t ≤ t_q0 := ht_le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have ht1 : T.t ≤ 1 := (ht_c.trans htc_half).trans (by norm_num)
  have hlam_c : H.lam ≤ lam_c := hlam_le.trans (min_le_left _ _)
  have hlam_cs : H.lam ≤ lam_casc := hlam_le.trans (min_le_right _ _)
  have hlam1 : H.lam ≤ 1 := hlam_c.trans hlc1
  have hzero_stop : ∀ ω, (runTilePrefix T st0 initSign A_pass k ω).stopped = true → Δ ω = 0 := fun ω hstop =>
    ((tile_step_increment_cases T st0 initSign A_pass k hk ω).1 hstop).2
  have hpt_herm : ∀ ω : TileOmega P H T, (Δ ω).IsHermitian ∧ ‖Δ ω‖ ≤ (C_bL / 2) * T.t ^ Freedman.sPar := fun ω => by
    have h1 := step_L_pt_herm_all hC_pre hC8 hCcr hCB1 hCB_ge0 hCB_geB hCc1' hCc_ge0 hMc1 hMc2 hMc_ge st0 initSign
      hB_le ht1 ht_q hlam1 hpre_all
      (fun hpr p hp hbuf u Vd => (hward_all hpr ht_w p hp hbuf).2 u Vd)
      (fun hpr p => (hgram_all hpr ht1 p).2)
      (fun {st} hpr {x} hxr hxa hxt hx0 =>
        let h := hcm_all hpr ht_c hlam_c hxr hxa hxt hx0
        ⟨h.1.2.1, h.2.1.2.1, h.2.1.2.2.2,
          fun ha ξ => ⟨(h.2.2.1 ha).1 ξ, (h.2.2.1 ha).2.1 ξ⟩,
          fun hc => ⟨(h.2.2.2 hc).1, (h.2.2.2 hc).2.1, fun hnl => ((h.2.2.2 hc).2.2.2.1 hnl).2⟩⟩)
      (fun {st} hpr hlat hs1 ha {x} {ω'} hxr hxa hxc hxt hx0 hd hab preN h1 h2 h3 h4 h5 =>
        let ⟨rep, Cp, hA, hB', hC, hD, hE⟩ := hcp_all hpr hB_le ht_cs hlam_cs hlat hs1 ha hxr hxa hxc hxt hx0 hd hab preN h1 h2 h3 h4 h5
        ⟨rep, Cp, ⟨hA.2.2.2.1, hA.2.2.2.2.1, hA.2.2.2.2.2.1, hA.2.2.2.2.2.2⟩, hB'.2,
          ⟨hC.1, fun u hu1 hu2 => (hC.2.1 u hu1 hu2).2, hC.2.2.1, hC.2.2.2.1, hC.2.2.2.2⟩,
          ⟨hD.1, hD.2.1⟩, ⟨hE.1, hE.2.2⟩⟩) k hk ω
    exact ⟨h1.1, h1.2.trans_eq (by dsimp only [C_bL, B_single, B_casc]; ring)⟩
  have hjump : ∀ ω, ‖Δ ω - μ ω‖ ≤ C_bL * T.t ^ Freedman.sPar := fun ω =>
    centered_jump_le_of_pt T st0 initSign A_pass k Δ (mul_nonneg hCbL_pos.le (Real.rpow_nonneg ht_pos.le _))
      (fun ω' => (hpt_herm ω').2.trans_eq (by ring)) ω
  have hdrift : ∀ ω, ‖μ ω‖ ≤ C_mL * T.t ^ Freedman.aStarPar / ((T.numSlots - k : ℕ) : ℝ) := fun ω => by
    have hce := tile_condExp_norm_le_of_sum T st0 initSign A_pass k hk Δ (fun _ => C_mL * T.t ^ Freedman.aStarPar)
      (fun _ => mul_nonneg hCmL_pos.le (Real.rpow_nonneg ht_pos.le _)) hzero_stop (fun ω0 hns =>
        step_L_drift_unstopped hC_pre hCw hCc1 hCc2 hCB1 hCB_ge0 hCB_ge3 hCc1' hCc_ge0 hMc1 hMc_ge st0 initSign
          hB_le ht1 hlam1 k hk ω0 hns (hpre_all k hk ω0 hns)
          (fun hxr hxa hxt hx0 =>
            let h := hcm_all (hpre_all k hk ω0 hns) ht_c hlam_c hxr hxa hxt hx0
            ⟨h.1.2.1, h.2.1.2.1, h.2.1.2.2.1, h.2.1.2.2.2,
              fun ha => ⟨(h.2.2.1 ha).1, (h.2.2.1 ha).2.2.1, (h.2.2.1 ha).2.2.2.2.1⟩,
              fun hc => ⟨(h.2.2.2 hc).1, (h.2.2.2 hc).2.2.1 true, (h.2.2.2 hc).2.2.2.2.1, (h.2.2.2 hc).2.2.2.2.2.2.1⟩⟩)
          (fun hlat hs1 ha {x} {ω'} hxr hxa hxc hxt hx0 hd hab preN h1 h2 h3 h4 h5 =>
            let ⟨rep, Cp, hA, hB', hC, hD, hE⟩ := hcp_all (hpre_all k hk ω0 hns) hB_le ht_cs hlam_cs hlat hs1 ha hxr hxa hxc hxt hx0 hd hab preN h1 h2 h3 h4 h5
            ⟨rep, Cp, ⟨hA.1, hA.2.2.2.2.2.1, hA.2.2.2.2.2.2⟩, hB',
              ⟨hC.1, fun u hu1 hu2 => (hC.2.1 u hu1 hu2).2, hC.2.2.1, hC.2.2.2.2⟩, hD, hE.2.2⟩)) ω
    refine hce.trans ?_; split_ifs
    · exact div_nonneg (mul_nonneg hCmL_pos.le (Real.rpow_nonneg ht_pos.le _)) (Nat.cast_nonneg _)
    · exact le_rfl
  have hvar_R : ∀ ω0, (runTilePrefix T st0 initSign A_pass k ω0).stopped = false → ∀ b : PortIdx T → ℂ,
      ∑ idx : Fin (T.numSlots - k), (2⁻¹ : ℝ) * ∑ ξ : Bool,
        ∑ u : (c : {c // c ∈ stepRestCoords T st0 initSign A_pass k hk ω0}) → TileVal H.L T.numSlots T.U_phys (H.m - s) c.1,
          (∏ c, (tileP T).margin c.1 (u c)) * Traces.vecNormSq (Δ (stepOverride T st0 initSign A_pass k hk ω0 idx ξ u) *ᵥ b) ≤
        C_vL * T.t ^ Freedman.sPar * Traces.vecNormSq b := fun ω0 hns b =>
    step_L_var_unstopped hC_pre hC8 hCcr hCc2 hCc4 hCB1 hCB_ge0 hCB_geB hCB_ge3 hCc1' hCc_ge0 st0 initSign
      hB_le ht1 ht_q hlam1 k hk ω0 hns (hpre_all k hk ω0 hns)
      (fun p hp hbuf u Vd => (hward_all (hpre_all k hk ω0 hns) ht_w p hp hbuf).2 u Vd)
      (fun p => hgram_all (hpre_all k hk ω0 hns) ht1 p)
      (fun hxr hxa hxt hx0 =>
        let h := hcm_all (hpre_all k hk ω0 hns) ht_c hlam_c hxr hxa hxt hx0
        ⟨h.1.2.1, h.2.1.2.1, h.2.1.2.2.2,
          fun ha => ⟨(h.2.2.1 ha).1, (h.2.2.1 ha).2.2.2.2.1, (h.2.2.1 ha).2.2.2.2.2⟩,
          fun hc => ⟨(h.2.2.2 hc).1, (h.2.2.2 hc).2.1, fun hnl => ((h.2.2.2 hc).2.2.2.1 hnl).1, (h.2.2.2 hc).2.2.2.2.2.2.1, (h.2.2.2 hc).2.2.2.2.2.2.2⟩⟩)
      (fun hlat hs1 ha {x} {ω'} hxr hxa hxc hxt hx0 hd hab preN h1 h2 h3 h4 h5 =>
        let ⟨rep, Cp, hA, hB', hC, hD, hE⟩ := hcp_all (hpre_all k hk ω0 hns) hB_le ht_cs hlam_cs hlat hs1 ha hxr hxa hxc hxt hx0 hd hab preN h1 h2 h3 h4 h5
        ⟨rep, Cp, ⟨hA.2.2.2.1, hA.2.2.2.2.1, hA.2.2.2.2.2.1, hA.2.2.2.2.2.2⟩, hB',
          ⟨hC.1, fun u hu1 hu2 => (hC.2.1 u hu1 hu2).2, hC.2.2.1, hC.2.2.2.2⟩,
          ⟨hD.1, hD.2.1⟩, ⟨hE.1, hE.2.2⟩⟩) b
  have hvar_L : ∀ ω0, (runTilePrefix T st0 initSign A_pass k ω0).stopped = false → ∀ b : PortIdx T → ℂ,
      ∑ idx : Fin (T.numSlots - k), (2⁻¹ : ℝ) * ∑ ξ : Bool,
        ∑ u : (c : {c // c ∈ stepRestCoords T st0 initSign A_pass k hk ω0}) → TileVal H.L T.numSlots T.U_phys (H.m - s) c.1,
          (∏ c, (tileP T).margin c.1 (u c)) * Traces.vecNormSq ((Δ (stepOverride T st0 initSign A_pass k hk ω0 idx ξ u))ᴴ *ᵥ b) ≤
        C_vL * T.t ^ Freedman.sPar * Traces.vecNormSq b := fun ω0 hns b => by
    have hrew : ∀ idx ξ u, Traces.vecNormSq ((Δ (stepOverride T st0 initSign A_pass k hk ω0 idx ξ u))ᴴ *ᵥ b) =
        Traces.vecNormSq (Δ (stepOverride T st0 initSign A_pass k hk ω0 idx ξ u) *ᵥ b) := fun idx ξ u => by
      rw [(hpt_herm _).1.eq]
    simp_rw [hrew]; exact hvar_R ω0 hns b
  have hpsd := fun ω => step_PSD_of_quad_sum T st0 initSign A_pass k hk Δ (mul_nonneg hCvL_pos.le (Real.rpow_nonneg ht_pos.le _)) hzero_stop hvar_L hvar_R ω
  exact ⟨hdrift, hjump, fun ω => (hpsd ω).1, fun ω => (hpsd ω).2⟩

/-- **Combined Matrix Channels Bridge (`hJ` & `hL` of `TileChannelStepBounds`)**:
packages `step_J_moments` and `step_L_moments` under unified thresholds `(t_star, lam_star)`
directly from `TilePrestateCond`. -/
theorem tile_matrix_channels_of_prestate (P : ScaleParams) (B_cap : ℕ) (hB : 100 ≤ B_cap)
    (C_pre A_pass C_tile : ℝ) (hC_pre : 1 ≤ C_pre) (hA_pass : 1 ≤ A_pass) (hC_tile : 1 ≤ C_tile) :
    ∃ (C_mJ C_vJ C_bJ C_mL C_vL C_bL t_star lam_star : ℝ),
      0 < C_mJ ∧ 0 < C_vJ ∧ 0 < C_bJ ∧ 0 < C_mL ∧ 0 < C_vL ∧ 0 < C_bL ∧
      0 < t_star ∧ t_star ≤ 1 / 2 ∧ 0 < lam_star ∧ lam_star ≤ 1 ∧
      ∀ {H : HorizonConfig P} {s l : ℕ} (T : TileConfig P H s l)
        (st0 : GlobalStageState H.L) (initSign : Torus3D H.L → Bool),
        T.B_cap ≤ B_cap → T.C_tile = C_tile → 1 ≤ T.numSlots →
        T.t ≤ t_star → H.lam ≤ lam_star →
        (∀ k < T.numSlots, ∀ ω : TileOmega P H T,
          (runTilePrefix T st0 initSign A_pass k ω).stopped = false →
          TilePrestateCond P H T A_pass C_pre (runTilePrefix T st0 initSign A_pass k ω)) →
        (∀ k < T.numSlots,
          let Δ := fun ω => (runTilePrefix T st0 initSign A_pass (k + 1) ω).recJ -
            (runTilePrefix T st0 initSign A_pass k ω).recJ
          let μ := finCondExp (tileP T) (prefixTranscript T st0 initSign A_pass k) Δ
          (∀ ω, ‖μ ω‖ ≤ C_mJ * T.t ^ Freedman.aStarPar / ((T.numSlots - k : ℕ) : ℝ)) ∧
          (∀ ω, ‖Δ ω - μ ω‖ ≤ C_bJ * T.t ^ Freedman.sPar) ∧
          (∀ ω, ((((C_vJ * T.t ^ Freedman.sPar / ((T.numSlots - k : ℕ) : ℝ) : ℝ) : ℂ) •
              (1 : Matrix (PortIdx T) (PortIdx T) ℂ)) -
            finCondExp (tileP T) (prefixTranscript T st0 initSign A_pass k) (fun ω' => Δ ω' * (Δ ω')ᴴ) ω).PosSemidef) ∧
          (∀ ω, ((((C_vJ * T.t ^ Freedman.sPar / ((T.numSlots - k : ℕ) : ℝ) : ℝ) : ℂ) •
              (1 : Matrix (PortIdx T) (PortIdx T) ℂ)) -
            finCondExp (tileP T) (prefixTranscript T st0 initSign A_pass k) (fun ω' => (Δ ω')ᴴ * Δ ω') ω).PosSemidef)) ∧
        (∀ k < T.numSlots,
          let Δ := fun ω => (runTilePrefix T st0 initSign A_pass (k + 1) ω).recL -
            (runTilePrefix T st0 initSign A_pass k ω).recL
          let μ := finCondExp (tileP T) (prefixTranscript T st0 initSign A_pass k) Δ
          (∀ ω, ‖μ ω‖ ≤ C_mL * T.t ^ Freedman.aStarPar / ((T.numSlots - k : ℕ) : ℝ)) ∧
          (∀ ω, ‖Δ ω - μ ω‖ ≤ C_bL * T.t ^ Freedman.sPar) ∧
          (∀ ω, ((((C_vL * T.t ^ Freedman.sPar / ((T.numSlots - k : ℕ) : ℝ) : ℝ) : ℂ) •
              (1 : Matrix (PortIdx T) (PortIdx T) ℂ)) -
            finCondExp (tileP T) (prefixTranscript T st0 initSign A_pass k) (fun ω' => Δ ω' * (Δ ω')ᴴ) ω).PosSemidef) ∧
          (∀ ω, ((((C_vL * T.t ^ Freedman.sPar / ((T.numSlots - k : ℕ) : ℝ) : ℝ) : ℂ) •
              (1 : Matrix (PortIdx T) (PortIdx T) ℂ)) -
            finCondExp (tileP T) (prefixTranscript T st0 initSign A_pass k) (fun ω' => (Δ ω')ᴴ * Δ ω') ω).PosSemidef)) := by
  let _ := hC_tile
  obtain ⟨C_mJ, C_vJ, C_bJ, t_J, lam_J, hCmJ, hCvJ, hCbJ, htJ, htJ_half, hlJ, hlJ1, hJ_all⟩ :=
    step_J_moments P B_cap hB C_pre A_pass hC_pre hA_pass
  obtain ⟨C_mL, C_vL, C_bL, t_L, lam_L, hCmL, hCvL, hCbL, htL, _, hlL, _, hL_all⟩ :=
    step_L_moments P B_cap hB C_pre A_pass hC_pre hA_pass
  refine ⟨C_mJ, C_vJ, C_bJ, C_mL, C_vL, C_bL, min t_J t_L, min lam_J lam_L,
    hCmJ, hCvJ, hCbJ, hCmL, hCvL, hCbL,
    lt_min htJ htL, (min_le_left _ _).trans htJ_half, lt_min hlJ hlL, (min_le_left _ _).trans hlJ1, ?_⟩
  intro H s l T st0 initSign hB_le _ _ ht_le hlam_le hpre_all
  exact ⟨hJ_all T st0 initSign hB_le (ht_le.trans (min_le_left _ _)) (hlam_le.trans (min_le_left _ _)) hpre_all,
    hL_all T st0 initSign hB_le (ht_le.trans (min_le_right _ _)) (hlam_le.trans (min_le_right _ _)) hpre_all⟩

end ChannelLVarianceAndBridge

end

end Anderson3D.OrdinaryTile.GapAFix
