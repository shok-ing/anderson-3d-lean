import Anderson3D.GapAPassUSmall
import Anderson3D.GapAPassScalar2
import Anderson3D.GapAUniformScalar

/-!
# Part A: `GapAUniformScalar` for the run over a passive set

The declarations of `GapAUniformScalar` that depend on the run, on the step or on the prestate condition, for the run
`runTilePrefixK` over the passive set `KP T` of `GapAPassLaw`. The proofs are the original ones; passive
entries are taken only at sites of `KP T`. Generated from `GapAUniformScalar`.
-/

namespace Anderson3D.OrdinaryTile.GapAPass

open scoped BigOperators ENNReal NNReal Matrix ComplexOrder Matrix.Norms.L2Operator

open Filter MeasureTheory Set Topology

open Anderson3D

open Anderson3D.StageState

open AndersonTools

open Anderson3D.GapAUniform

noncomputable section

theorem tile_scalar_channels_u
    (B_cap : ℕ) (C_pre A_pass C_tile : ℝ)
    (hC_ge1 : 1 ≤ C_pre) (hA_ge1 : 1 ≤ A_pass) (hCt_ge1 : 1 ≤ C_tile) :
    ∃ (g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 g10 g11 g12 g13 g14 g15 g16 g17 : Fld → ℝ), ∀ (P : ScaleParams), ∃ (C_mW C_vW C_bW C_mU C_vU C_bU C_mH C_vH C_bH C_S0 C_errS C_vS C_bS C_mP C_vP C_bP t_star lam_star : ℝ),
      (C_mW = g0 (fld P) ∧ C_vW = g1 (fld P) ∧ C_bW = g2 (fld P) ∧ C_mU = g3 (fld P) ∧ C_vU = g4 (fld P) ∧ C_bU = g5 (fld P) ∧ C_mH = g6 (fld P) ∧ C_vH = g7 (fld P) ∧ C_bH = g8 (fld P) ∧ C_S0 = g9 (fld P) ∧ C_errS = g10 (fld P) ∧ C_vS = g11 (fld P) ∧ C_bS = g12 (fld P) ∧ C_mP = g13 (fld P) ∧ C_vP = g14 (fld P) ∧ C_bP = g15 (fld P) ∧ t_star = g16 (fld P) ∧ lam_star = g17 (fld P)) ∧
      (0 < C_mW ∧ 0 < C_vW ∧ 0 < C_bW ∧
       0 < C_mU ∧ 0 < C_vU ∧ 0 < C_bU ∧
       0 < C_mH ∧ 0 < C_vH ∧ 0 < C_bH ∧
       1 ≤ C_S0 ∧ 0 < C_errS ∧ 0 < C_vS ∧ 0 < C_bS ∧
       0 < C_mP ∧ 0 < C_vP ∧ 0 < C_bP ∧
       0 < t_star ∧ 0 < lam_star) ∧
      C_S0 = C_pre ∧
      ∀ [PassFam] {H : HorizonConfig P} {s l : ℕ} (T : TileConfig P H s l)
        (st0 : GlobalStageState H.L) (initSign : Torus3D H.L → Bool),
        T.B_cap ≤ B_cap → T.C_tile = C_tile → T.t ≤ t_star → H.lam ≤ lam_star →
        (∀ k < T.numSlots, ∀ ω, (runTilePrefix T st0 initSign A_pass k ω).stopped = false →
          TilePrestateCondKI P H T (KP T) A_pass C_pre (runTilePrefix T st0 initSign A_pass k ω)) →
        (∀ i ∈ T.Q_test, i ∈ (initTileExecState T st0 initSign).curSt.activeSet →
          TrialUpdates.weightedDefectS (tilePhysH T (initTileExecState T st0 initSign))
            (tileDiagU T (initTileExecState T st0 initSign)) i ≤ C_pre * T.M0) →
        -- Channel 1A: Physical off-diagonal `W`
        (∀ i ∈ T.Q_test, ∀ j ∈ T.Q_test, ∀ k < T.numSlots,
          let Δ := fun ω => (runTilePrefix T st0 initSign A_pass (k + 1) ω).recW i j -
            (runTilePrefix T st0 initSign A_pass k ω).recW i j
          let μ := finCondExp (tileP T) (prefixTranscript T st0 initSign A_pass k) Δ
          (∀ ω, ‖μ ω‖ ≤ C_mW * T.t ^ (2 * Freedman.sPar) / ((T.numSlots - k : ℕ) : ℝ)) ∧
          (∀ ω, ‖Δ ω - μ ω‖ ≤ C_bW * T.t ^ (100 * Freedman.sPar)) ∧
          (∀ ω, finCondExp (tileP T) (prefixTranscript T st0 initSign A_pass k) (fun ω' => ‖Δ ω'‖ ^ 2) ω ≤
            C_vW * T.t ^ (3 * Freedman.sPar) / ((T.numSlots - k : ℕ) : ℝ))) ∧
        -- Channel 1B: Physical diagonal defect `U`
        (∀ i ∈ T.Q_test, ∀ k < T.numSlots,
          let Δ := fun ω => (runTilePrefix T st0 initSign A_pass (k + 1) ω).recU i -
            (runTilePrefix T st0 initSign A_pass k ω).recU i
          let μ := finCondExp (tileP T) (prefixTranscript T st0 initSign A_pass k) Δ
          (∀ ω, ‖μ ω‖ ≤ C_mU * T.t ^ (2 * Freedman.sPar) / ((T.numSlots - k : ℕ) : ℝ)) ∧
          (∀ ω, ‖Δ ω - μ ω‖ ≤ C_bU * T.t ^ (100 * Freedman.sPar)) ∧
          (∀ ω, finCondExp (tileP T) (prefixTranscript T st0 initSign A_pass k) (fun ω' => ‖Δ ω'‖ ^ 2) ω ≤
            C_vU * T.t ^ (3 * Freedman.sPar) / ((T.numSlots - k : ℕ) : ℝ))) ∧
        -- Channel 2: Fourth-moment sum `H_i`
        (∀ i ∈ T.Q_test, ∀ k < T.numSlots,
          let Δ := fun ω => (runTilePrefix T st0 initSign A_pass (k + 1) ω).recH i -
            (runTilePrefix T st0 initSign A_pass k ω).recH i
          let μ := finCondExp (tileP T) (prefixTranscript T st0 initSign A_pass k) Δ
          (∀ ω, |μ ω| ≤ C_mH * T.t ^ Freedman.kPar * T.Hscale / ((T.numSlots - k : ℕ) : ℝ)) ∧
          (∀ ω, |Δ ω - μ ω| ≤ C_bH * T.t ^ (100 * Freedman.sPar) * T.Hscale) ∧
          (∀ ω, finCondExp (tileP T) (prefixTranscript T st0 initSign A_pass k) (fun ω' => (Δ ω') ^ 2) ω ≤
            C_vH * T.t ^ Freedman.kPar * T.Hscale ^ 2 / ((T.numSlots - k : ℕ) : ℝ))) ∧
        -- Channel 3: Running weighted defect `S_i` with `w`-uniform `scalarCwS`
        (∀ i ∈ T.Q_test, ∀ k < T.numSlots,
          let Δ := fun ω => (runTilePrefix T st0 initSign A_pass (k + 1) ω).recS i -
            (runTilePrefix T st0 initSign A_pass k ω).recS i
          let μ := finCondExp (tileP T) (prefixTranscript T st0 initSign A_pass k) Δ
          (∀ ω, μ ω ≤ (scalarCwS C_pre P.c_r P.C_r P.c_A P.C_A * P.w * runningMaxS T st0 initSign A_pass C_S0 k ω +
            C_errS * T.t ^ Freedman.deltaPar) / ((T.numSlots - k : ℕ) : ℝ)) ∧
          (∀ ω, |Δ ω - μ ω| ≤ C_bS * T.t ^ (100 * Freedman.sPar) * T.Mcap) ∧
          (∀ ω, finCondExp (tileP T) (prefixTranscript T st0 initSign A_pass k) (fun ω' => (Δ ω' - μ ω') ^ 2) ω ≤
            C_vS * T.t ^ (200 * Freedman.sPar) * T.Mcap ^ 2 / ((T.numSlots - k : ℕ) : ℝ))) ∧
        -- Channel 4: Passive `K_0 × K_0` probes (far martingale + close-reversal omission)
        ((∀ i ∈ KP T, ∀ j ∈ KP T, ∀ k < T.numSlots,
          let Δu := fun ω => (runTilePrefix T st0 initSign A_pass (k + 1) ω).recPassUnwFar i j -
            (runTilePrefix T st0 initSign A_pass k ω).recPassUnwFar i j
          let μu := finCondExp (tileP T) (prefixTranscript T st0 initSign A_pass k) Δu
          let Δw := fun ω => (runTilePrefix T st0 initSign A_pass (k + 1) ω).recPassWtdFar i j -
            (runTilePrefix T st0 initSign A_pass k ω).recPassWtdFar i j
          let μw := finCondExp (tileP T) (prefixTranscript T st0 initSign A_pass k) Δw
          (∀ ω, ‖μu ω‖ ≤ C_mP * T.t ^ Freedman.aStarPar / ((T.numSlots - k : ℕ) : ℝ)) ∧
          (∀ ω, ‖Δu ω - μu ω‖ ≤ C_bP * T.t ^ (Freedman.betaPar / 1000)) ∧
          (∀ ω, finCondExp (tileP T) (prefixTranscript T st0 initSign A_pass k) (fun ω' => ‖Δu ω'‖ ^ 2) ω ≤
            C_vP * T.t ^ (Freedman.betaPar / 3) / ((T.numSlots - k : ℕ) : ℝ)) ∧
          (∀ ω, ‖μw ω‖ ≤ C_mP * T.t ^ Freedman.aStarPar / ((T.numSlots - k : ℕ) : ℝ)) ∧
          (∀ ω, ‖Δw ω - μw ω‖ ≤ C_bP * T.t ^ (Freedman.betaPar / 1000)) ∧
          (∀ ω, finCondExp (tileP T) (prefixTranscript T st0 initSign A_pass k) (fun ω' => ‖Δw ω'‖ ^ 2) ω ≤
            C_vP * T.t ^ (Freedman.betaPar / 3) / ((T.numSlots - k : ℕ) : ℝ))) ∧
         (∀ i ∈ KP T, ∀ j ∈ KP T, ∀ k ≤ T.numSlots, ∀ ω,
          ‖(runTilePrefix T st0 initSign A_pass k ω).recPassUnw i j -
            (runTilePrefix T st0 initSign A_pass k ω).recPassUnwFar i j‖ < A_pass / 8 ∧
          ‖(runTilePrefix T st0 initSign A_pass k ω).recPassWtd i j -
            (runTilePrefix T st0 initSign A_pass k ω).recPassWtdFar i j‖ < A_pass / 8)) := by
  obtain ⟨gs0_0, gs0_1, hu0⟩ := exists_tileStepSmallParams_u B_cap C_pre A_pass hC_ge1 hA_ge1
  let g0 : Fld → ℝ := fun xF =>
    constMeanW B_cap C_pre xF.c_r xF.C_r xF.c_A xF.C_A
  let g1 : Fld → ℝ := fun xF =>
    constVarW B_cap C_pre xF.C_r xF.c_A xF.C_A
  let g2 : Fld → ℝ := fun xF =>
    2 * constJumpW B_cap C_pre xF.C_r xF.c_A
  let g3 : Fld → ℝ := fun xF =>
    constMeanW B_cap C_pre xF.c_r xF.C_r xF.c_A xF.C_A
  let g4 : Fld → ℝ := fun xF =>
    constVarW B_cap C_pre xF.C_r xF.c_A xF.C_A
  let g5 : Fld → ℝ := fun xF =>
    2 * constJumpW B_cap C_pre xF.C_r xF.c_A
  let g6 : Fld → ℝ := fun xF =>
    constMeanH B_cap C_pre xF.c_r xF.C_r xF.c_A xF.C_A
  let g7 : Fld → ℝ := fun xF =>
    constVarH B_cap C_pre xF.c_r xF.C_r xF.c_A xF.C_A
  let g8 : Fld → ℝ := fun xF =>
    2 * constJumpH B_cap C_pre xF.C_r xF.c_A
  let g9 : Fld → ℝ := fun _ =>
    C_pre
  let g10 : Fld → ℝ := fun xF =>
    constErrS B_cap C_pre xF.c_r xF.C_r xF.c_A xF.C_A
  let g11 : Fld → ℝ := fun xF =>
    constVarS B_cap C_pre xF.c_r xF.C_r xF.c_A xF.C_A
  let g12 : Fld → ℝ := fun xF =>
    2 * constJumpS B_cap C_pre xF.c_r xF.C_r xF.c_A xF.C_A
  let g13 : Fld → ℝ := fun xF =>
    constMeanP B_cap C_pre A_pass C_tile xF.c_r xF.C_r xF.c_A xF.C_A
  let g14 : Fld → ℝ := fun xF =>
    constVarP B_cap C_pre A_pass C_tile xF.c_r xF.C_r xF.c_A xF.C_A
  let g15 : Fld → ℝ := fun xF =>
    2 * constJumpP C_pre A_pass xF.C_r xF.c_A xF.C_A
  let g16 : Fld → ℝ := fun xF =>
    let t_star : ℝ := gs0_0 xF
    t_star
  let g17 : Fld → ℝ := fun xF =>
    let lam_star : ℝ := gs0_1 xF
    lam_star
  refine ⟨g0, g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, g12, g13, g14, g15, g16, g17, fun P => ?_⟩
  have hcr := P.hcr_pos; have hcA := P.hcA_pos
  have hCr : 0 < P.C_r := lt_of_lt_of_le hcr P.hcr_le; have hCA : 0 < P.C_A := lt_of_lt_of_le hcA P.hcA_le
  obtain ⟨t_star, lam_star, hE0, ht_pos, hlam_pos, hth⟩ := hu0 P
  have hcw := constW_pos B_cap hC_ge1 hcr hCr hcA hCA
  have hch := constH_pos B_cap hC_ge1 hcr P.hcr_le hcA P.hcA_le
  have hcs := constS_pos B_cap hC_ge1 hcr P.hcr_le hcA P.hcA_le
  have hcp := constP_pos B_cap hC_ge1 hA_ge1 hCt_ge1 hcr P.hcr_le hcA P.hcA_le
  refine ⟨constMeanW B_cap C_pre P.c_r P.C_r P.c_A P.C_A, constVarW B_cap C_pre P.C_r P.c_A P.C_A,
    2 * constJumpW B_cap C_pre P.C_r P.c_A,
    constMeanW B_cap C_pre P.c_r P.C_r P.c_A P.C_A, constVarW B_cap C_pre P.C_r P.c_A P.C_A,
    2 * constJumpW B_cap C_pre P.C_r P.c_A,
    constMeanH B_cap C_pre P.c_r P.C_r P.c_A P.C_A, constVarH B_cap C_pre P.c_r P.C_r P.c_A P.C_A,
    2 * constJumpH B_cap C_pre P.C_r P.c_A,
    C_pre, constErrS B_cap C_pre P.c_r P.C_r P.c_A P.C_A, constVarS B_cap C_pre P.c_r P.C_r P.c_A P.C_A,
    2 * constJumpS B_cap C_pre P.c_r P.C_r P.c_A P.C_A,
    constMeanP B_cap C_pre A_pass C_tile P.c_r P.C_r P.c_A P.C_A,
    constVarP B_cap C_pre A_pass C_tile P.c_r P.C_r P.c_A P.C_A,
    2 * constJumpP C_pre A_pass P.C_r P.c_A P.C_A,
    t_star, lam_star,
    (by obtain ⟨rfl, rfl⟩ := hE0; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩),
    ⟨hcw.2.1, hcw.2.2, by linarith [hcw.1], hcw.2.1, hcw.2.2, by linarith [hcw.1],
     hch.2.2.1, hch.2.2.2, by linarith [hch.1], hC_ge1, hcs.2.2.2.1, hcs.2.2.2.2, by linarith [hcs.2.1],
     hcp.2.1, hcp.2.2, by linarith [hcp.1], ht_pos, hlam_pos⟩, rfl, ?_⟩
  intro _ H s l T st0 initSign hB hCt ht_le hlam_le hpre_all hS_init
  obtain ⟨hsm, hM_dev, hMl_le1, hR0_strip, hCpre_exp, hR0_alarm, hneum_pass, hclose_small, hfar_fn⟩ := hth T hB ht_le hlam_le
  have hfar_all : ∀ k < T.numSlots, ∀ ω, (runTilePrefix T st0 initSign A_pass k ω).stopped = false →
      let st := runTilePrefix T st0 initSign A_pass k ω
      ∀ i ∈ st.curSt.activeSet,
        ∑ x ∈ st.curSt.activeSet.filter (fun x => T.t ^ (-3 : ℝ) < (ResetGeom.torusLinfDist H.L i x : ℝ)),
          (torusSpatialWeight H.L i x) ^ 2 * ‖tilePhysH T st i x‖ ^ 2 ≤ P.C_A ^ 2 * T.t ^ 4 :=
    fun k hk ω hs => hfar_fn (hpre_all k hk ω hs)
  have hWU := step_W_U_moments st0 initSign hB hC_ge1 hpre_all hfar_all hsm
  have hH := step_H_moments st0 initSign hB hC_ge1 hpre_all hsm hM_dev
  have hS := step_S_moments st0 initSign hB hC_ge1 hpre_all hfar_all hS_init hsm hMl_le1 hR0_strip hCpre_exp
  have hP := step_passive_far_and_close_moments st0 initSign hB hCt hC_ge1 hA_ge1 hCt_ge1 hpre_all hfar_all hsm hR0_alarm hneum_pass hclose_small
  exact ⟨hWU.2.1, hWU.2.2, hH.2, hS.2, hP.2⟩

end

end Anderson3D.OrdinaryTile.GapAPass
