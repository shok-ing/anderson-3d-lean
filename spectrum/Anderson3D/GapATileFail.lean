import Anderson3D.OrdinaryTileTrial
import Anderson3D.TileScalarMoments2
import Anderson3D.GapATileMatrixFix

/-!
# Part A, section 1: end-to-end single-tile numerical failure bound from prestate conditions

Combines
* `OrdinaryTile.tile_scalar_channels_of_prestate` (channels `W`, `U`, `H`, `S`, passive),
* `OrdinaryTile.GapAFix.tile_matrix_channels_of_prestate` (channels `J`, `L`),

* `OrdinaryTile.single_tile_numerical_fail_prob_of_channel_bounds` (M1),

into one statement: if every unstopped prefix of the tile trial satisfies the shared prestate
condition `TilePrestateCond` (the "legal prestate through the step before the first crossing")
and the entering weighted defect on the test rows is at most
`C_pre t^r`, then the probability (under the tile's own seed law `tileP T`) of a numerical failure
of the tile trial is at most `exp(-(1/2) t^{-k/10})`.

The only parameter condition kept is the Gronwall condition on `w = 1 - q`
("then `w` small enough for the weighted scalar recurrence").
All thresholds depend only on `P` through `P.c_r, P.C_r, P.c_A, P.C_A, P.w, P.d_col`.
-/

namespace Anderson3D.GapA

open scoped BigOperators ENNReal NNReal Matrix ComplexOrder
open Anderson3D
open Anderson3D.StageState
open Anderson3D.OrdinaryTile
open AndersonTools

noncomputable section

/-- **End-to-end single-tile numerical failure bound.** -/
theorem tile_numFail_prob_of_prestate (P : ScaleParams) (B_cap : ℕ) (hB : 100 ≤ B_cap)
    (C_pre A_pass C_tile : ℝ) (hC_pre : 1 ≤ C_pre) (hA_pass : 1 ≤ A_pass) (hC_tile : 1 ≤ C_tile)
    (hGron : scalarCwS C_pre P.c_r P.C_r P.c_A P.C_A * (22 + Real.log C_tile) * P.w < P.d_col / 4) :
    ∃ t_star lam_star : ℝ, 0 < t_star ∧ t_star ≤ 1 / 2 ∧ 0 < lam_star ∧
      ∀ {H : HorizonConfig P} {s l : ℕ} (T : TileConfig P H s l)
        (st0 : GlobalStageState H.L) (initSign : Torus3D H.L → Bool),
        T.B_cap ≤ B_cap → T.C_tile = C_tile → 1 ≤ T.numSlots →
        T.t ≤ t_star → H.lam ≤ lam_star →
        (∀ k < T.numSlots, ∀ ω : TileOmega P H T,
          (runTilePrefix T st0 initSign A_pass k ω).stopped = false →
          TilePrestateCond P H T A_pass C_pre (runTilePrefix T st0 initSign A_pass k ω)) →
        (∀ i ∈ T.Q_test, i ∈ (initTileExecState T st0 initSign).curSt.activeSet →
          TrialUpdates.weightedDefectS (tilePhysH T (initTileExecState T st0 initSign))
            (tileDiagU T (initTileExecState T st0 initSign)) i ≤ C_pre * T.M0) →
        (tileP T).eventProb (tileNumFailEvent T st0 initSign A_pass) ≤
          Real.exp (-((1 / 2 : ℝ) * T.t ^ (-(Freedman.kPar / 10)))) := by
  obtain ⟨C_mW, C_vW, C_bW, C_mU, C_vU, C_bU, C_mH, C_vH, C_bH, C_S0, C_errS, C_vS, C_bS,
      C_mP, C_vP, C_bP, t_sc, lam_sc, hpos_sc, hS0_eq, hsc⟩ :=
    tile_scalar_channels_of_prestate P B_cap C_pre A_pass C_tile hC_pre hA_pass hC_tile
  obtain ⟨C_mJ, C_vJ, C_bJ, C_mL, C_vL, C_bL, t_mx, lam_mx, hCmJ, hCvJ, hCbJ, hCmL, hCvL, hCbL,
      ht_mx, _, hlam_mx, _, hmx⟩ :=
    GapAFix.tile_matrix_channels_of_prestate P B_cap hB C_pre A_pass C_tile hC_pre hA_pass hC_tile
  obtain ⟨hCmW, hCvW, hCbW, hCmU, hCvU, hCbU, hCmH, hCvH, hCbH, hCS0, hCerrS, hCvS, hCbS,
      hCmP, hCvP, hCbP, ht_sc, hlam_sc⟩ := hpos_sc
  have hcr := P.hcr_pos
  have hcA := P.hcA_pos
  have hCwS : 0 < scalarCwS C_pre P.c_r P.C_r P.c_A P.C_A :=
    scalarCwS_pos hC_pre hcr P.hcr_le hcA P.hcA_le
  have hA0 : 0 < A_pass := by linarith
  have hPos : 0 < C_mW ∧ 0 < C_vW ∧ 0 < C_bW ∧
      0 < C_mU ∧ 0 < C_vU ∧ 0 < C_bU ∧
      0 < C_mH ∧ 0 < C_vH ∧ 0 < C_bH ∧
      1 ≤ C_S0 ∧ 0 < scalarCwS C_pre P.c_r P.C_r P.c_A P.C_A ∧ 0 < C_errS ∧ 0 < C_vS ∧ 0 < C_bS ∧
      0 < C_mP ∧ 0 < C_vP ∧ 0 < C_bP ∧
      0 < C_mJ ∧ 0 < C_vJ ∧ 0 < C_bJ ∧
      0 < C_mL ∧ 0 < C_vL ∧ 0 < C_bL :=
    ⟨hCmW, hCvW, hCbW, hCmU, hCvU, hCbU, hCmH, hCvH, hCbH, hCS0, hCwS, hCerrS, hCvS, hCbS,
      hCmP, hCvP, hCbP, hCmJ, hCvJ, hCbJ, hCmL, hCvL, hCbL⟩
  obtain ⟨t_m1, ht_m1, ht_m1_half, hm1⟩ :=
    single_tile_numerical_fail_prob_of_channel_bounds (C_tile := C_tile) (A_pass := A_pass)
      (w := P.w) (d_col := P.d_col) hC_tile hA0 P.hw_pos P.hd_col_pos (lt_of_lt_of_le P.hd_col_ub (min_le_left _ _)) hPos hGron
  refine ⟨min t_m1 (min t_sc t_mx), min lam_sc lam_mx,
    lt_min ht_m1 (lt_min ht_sc ht_mx), (min_le_left _ _).trans ht_m1_half,
    lt_min hlam_sc hlam_mx, ?_⟩
  intro H s l T st0 initSign hBle hCt hN ht hlam hpre hSinit
  have ht1 : T.t ≤ t_m1 := ht.trans (min_le_left _ _)
  have ht2 : T.t ≤ t_sc := ht.trans ((min_le_right _ _).trans (min_le_left _ _))
  have ht3 : T.t ≤ t_mx := ht.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hl2 : H.lam ≤ lam_sc := hlam.trans (min_le_left _ _)
  have hl3 : H.lam ≤ lam_mx := hlam.trans (min_le_right _ _)
  obtain ⟨hW, hU, hH, hS, hPass⟩ := hsc T st0 initSign hBle hCt ht2 hl2 hpre hSinit
  obtain ⟨hJ, hL⟩ := hmx T st0 initSign hBle hCt hN ht3 hl3 hpre
  let hCh : TileChannelStepBounds P H T st0 initSign A_pass :=
    { C_mW := C_mW, C_vW := C_vW, C_bW := C_bW
      C_mU := C_mU, C_vU := C_vU, C_bU := C_bU
      C_mH := C_mH, C_vH := C_vH, C_bH := C_bH
      C_S0 := C_S0, C_wS := scalarCwS C_pre P.c_r P.C_r P.c_A P.C_A
      C_errS := C_errS, C_vS := C_vS, C_bS := C_bS
      C_mP := C_mP, C_vP := C_vP, C_bP := C_bP
      C_mJ := C_mJ, C_vJ := C_vJ, C_bJ := C_bJ
      C_mL := C_mL, C_vL := C_vL, C_bL := C_bL
      hPos := hPos
      hGronwall_w := by rw [hCt]; exact hGron
      hW := hW, hU := hU, hH := hH, hS := hS, hPass := hPass, hJ := hJ, hL := hL }
  exact hm1 T st0 initSign hCh hCt rfl rfl hN ht1 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

end

end Anderson3D.GapA
