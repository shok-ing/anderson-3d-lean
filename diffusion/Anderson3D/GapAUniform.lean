import Anderson3D.GapAUniformScalar
import Anderson3D.GapAUniformMatrix
import Anderson3D.GapACondTrial
import Anderson3D.GapATileFail

/-!
# Part A, uniform thresholds: the single-tile bound

`tile_numFail_prob_of_fld`: for the fed tile law and the mass-aware run (`GapACondLaw`), one pair
of thresholds serves every `P` with the field record `fld P₀`, every `FeedFam` instance (processed
sets and entering mass maps) and every tile.
-/

namespace Anderson3D.OrdinaryTile.GapACond

open scoped BigOperators ENNReal NNReal Matrix ComplexOrder
open Anderson3D
open Anderson3D.StageState
open Anderson3D.GapA
open Anderson3D.GapAUniform
open AndersonTools

noncomputable section

/-- **Uniform conditional single-tile bound.** The thresholds depend on `P` only through `fld P`
and do not depend on the processed sets or on the entering masses. -/
theorem tile_numFail_prob_of_fld (P₀ : ScaleParams) (B_cap : ℕ) (hB : 100 ≤ B_cap)
    (C_pre A_pass C_tile : ℝ) (hC_pre : 1 ≤ C_pre) (hA_pass : 1 ≤ A_pass) (hC_tile : 1 ≤ C_tile)
    (hGron : scalarCwS C_pre P₀.c_r P₀.C_r P₀.c_A P₀.C_A * (22 + Real.log C_tile) * P₀.w <
      P₀.d_col / 4) :
    ∃ t_star lam_star : ℝ, 0 < t_star ∧ t_star ≤ 1 / 2 ∧ 0 < lam_star ∧
      ∀ (P : ScaleParams), fld P = fld P₀ → ∀ [FeedFam]
        {H : HorizonConfig P} {s l : ℕ} (T : TileConfig P H s l)
        (st0 : GlobalStageState H.L) (initSign : Torus3D H.L → Bool),
        T.B_cap ≤ B_cap → T.C_tile = C_tile → 1 ≤ T.numSlots →
        T.t ≤ t_star → H.lam ≤ lam_star →
        (∀ k < T.numSlots, ∀ ω : TileOmega P H T,
          (runTilePrefix T st0 initSign A_pass k ω).stopped = false →
          TilePrestateCondP P H T A_pass C_pre (runTilePrefix T st0 initSign A_pass k ω)) →
        (∀ i ∈ T.Q_test, i ∈ (initTileExecState T st0 initSign).curSt.activeSet →
          TrialUpdates.weightedDefectS (tilePhysH T (initTileExecState T st0 initSign))
            (tileDiagU T (initTileExecState T st0 initSign)) i ≤ C_pre * T.M0) →
        (tileP T).eventProb (tileNumFailEvent T st0 initSign A_pass) ≤
          Real.exp (-((1 / 2 : ℝ) * T.t ^ (-(Freedman.kPar / 10)))) := by
  obtain ⟨s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, hsc⟩ :=
    tile_scalar_channels_u B_cap C_pre A_pass C_tile hC_pre hA_pass hC_tile
  obtain ⟨m0, m1, m2, m3, m4, m5, m6, m7, hmx⟩ :=
    tile_matrix_channels_u B_cap hB C_pre A_pass C_tile hC_pre hA_pass hC_tile
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
    hpos_sc, _, _⟩ := hsc P₀
  obtain ⟨_, _, _, _, _, _, _, _, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
    hCmJ, hCvJ, hCbJ, hCmL, hCvL, hCbL, ht_mx, _, hlam_mx, _, _⟩ := hmx P₀
  obtain ⟨hCmW, hCvW, hCbW, hCmU, hCvU, hCbU, hCmH, hCvH, hCbH, hCS0, hCerrS, hCvS, hCbS,
      hCmP, hCvP, hCbP, ht_sc, hlam_sc⟩ := hpos_sc
  have hCwS : 0 < scalarCwS C_pre P₀.c_r P₀.C_r P₀.c_A P₀.C_A :=
    scalarCwS_pos hC_pre P₀.hcr_pos P₀.hcr_le P₀.hcA_pos P₀.hcA_le
  have hA0 : 0 < A_pass := by linarith
  obtain ⟨t_m1, ht_m1, ht_m1_half, hm1⟩ :=
    single_tile_numerical_fail_prob_of_channel_bounds (C_tile := C_tile) (A_pass := A_pass)
      (w := P₀.w) (d_col := P₀.d_col) hC_tile hA0 P₀.hw_pos P₀.hd_col_pos
      (lt_of_lt_of_le P₀.hd_col_ub (min_le_left _ _))
      ⟨hCmW, hCvW, hCbW, hCmU, hCvU, hCbU, hCmH, hCvH, hCbH, hCS0, hCwS, hCerrS, hCvS, hCbS,
        hCmP, hCvP, hCbP, hCmJ, hCvJ, hCbJ, hCmL, hCvL, hCbL⟩ hGron
  refine ⟨min t_m1 (min (s16 (fld P₀)) (m6 (fld P₀))), min (s17 (fld P₀)) (m7 (fld P₀)),
    lt_min ht_m1 (lt_min ht_sc ht_mx), (min_le_left _ _).trans ht_m1_half,
    lt_min hlam_sc hlam_mx, ?_⟩
  intro P hP _ H s l T st0 initSign hBle hCt hN ht hlam hpre hSinit
  have hcr : P.c_r = P₀.c_r := congrArg Fld.c_r hP
  have hCr : P.C_r = P₀.C_r := congrArg Fld.C_r hP
  have hcA : P.c_A = P₀.c_A := congrArg Fld.c_A hP
  have hCA : P.C_A = P₀.C_A := congrArg Fld.C_A hP
  have hw : P.w = P₀.w := congrArg Fld.w hP
  have hd : P.d_col = P₀.d_col := congrArg Fld.d_col hP
  have hwS : scalarCwS C_pre P.c_r P.C_r P.c_A P.C_A =
      scalarCwS C_pre P₀.c_r P₀.C_r P₀.c_A P₀.C_A := by rw [hcr, hCr, hcA, hCA]
  obtain ⟨C_mW, C_vW, C_bW, C_mU, C_vU, C_bU, C_mH, C_vH, C_bH, C_S0, C_errS, C_vS, C_bS,
    C_mP, C_vP, C_bP, t_sc, lam_sc, hE, hp, _, hscP⟩ := hsc P
  obtain ⟨C_mJ, C_vJ, C_bJ, C_mL, C_vL, C_bL, t_mx, lam_mx, hE', hq1, hq2, hq3, hq4, hq5, hq6,
    _, _, _, _, hmxP⟩ := hmx P
  rw [hP] at hE hE'
  obtain ⟨e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, e16, e17⟩ := hE
  obtain ⟨f0, f1, f2, f3, f4, f5, f6, f7⟩ := hE'
  obtain ⟨p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14, p15, _, _⟩ := hp
  have ht1 : T.t ≤ t_m1 := ht.trans (min_le_left _ _)
  have ht2 : T.t ≤ t_sc := (ht.trans ((min_le_right _ _).trans (min_le_left _ _))).trans_eq e16.symm
  have ht3 : T.t ≤ t_mx := (ht.trans ((min_le_right _ _).trans (min_le_right _ _))).trans_eq f6.symm
  have hl2 : H.lam ≤ lam_sc := (hlam.trans (min_le_left _ _)).trans_eq e17.symm
  have hl3 : H.lam ≤ lam_mx := (hlam.trans (min_le_right _ _)).trans_eq f7.symm
  obtain ⟨hW, hU, hH, hS, hPass⟩ := hscP T st0 initSign hBle hCt ht2 hl2 hpre hSinit
  obtain ⟨hJ, hL⟩ := hmxP T st0 initSign hBle hCt hN ht3 hl3 hpre
  let hCh : TileChannelStepBounds P H T st0 initSign A_pass :=
    { C_mW := C_mW, C_vW := C_vW, C_bW := C_bW
      C_mU := C_mU, C_vU := C_vU, C_bU := C_bU
      C_mH := C_mH, C_vH := C_vH, C_bH := C_bH
      C_S0 := C_S0, C_wS := scalarCwS C_pre P.c_r P.C_r P.c_A P.C_A
      C_errS := C_errS, C_vS := C_vS, C_bS := C_bS
      C_mP := C_mP, C_vP := C_vP, C_bP := C_bP
      C_mJ := C_mJ, C_vJ := C_vJ, C_bJ := C_bJ
      C_mL := C_mL, C_vL := C_vL, C_bL := C_bL
      hPos := ⟨p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, by rw [hwS]; exact hCwS, p10, p11, p12,
        p13, p14, p15, hq1, hq2, hq3, hq4, hq5, hq6⟩
      hGronwall_w := by rw [hCt, hwS, hw, hd]; exact hGron
      hW := hW, hU := hU, hH := hH, hS := hS, hPass := hPass, hJ := hJ, hL := hL }
  exact hm1 T st0 initSign hCh hCt hw hd hN ht1 e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 hwS e10 e11 e12
    e13 e14 e15 f0 f1 f2 f3 f4 f5

end

end Anderson3D.OrdinaryTile.GapACond
