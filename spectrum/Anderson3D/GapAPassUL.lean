import Anderson3D.GapAPassUCasc
import Anderson3D.GapAPassLVar
import Anderson3D.GapAUniformL

/-!
# Part A: `GapAUniformL` for the run over a passive set

The declarations of `GapAUniformL` that depend on the run, on the step or on the prestate condition, for the run
`runTilePrefixK` over the passive set `KP T` of `GapAPassLaw`. The proofs are the original ones; passive
entries are taken only at sites of `KP T`. Generated from `GapAUniformL`.
-/

namespace Anderson3D.OrdinaryTile.GapAPass

open scoped BigOperators ENNReal NNReal Matrix ComplexOrder Matrix.Norms.L2Operator

open Filter MeasureTheory Set Topology

open Anderson3D

open Anderson3D.StageState

open AndersonTools

open Anderson3D.GapAUniform

open private step_L_var_unstopped from Anderson3D.GapAPassLVar

noncomputable section

set_option maxHeartbeats 800000 in
theorem step_L_moments_u (B_cap : ℕ) (hB : 100 ≤ B_cap)
    (C_pre A_pass : ℝ) (hC_pre : 1 ≤ C_pre) (hA_pass : 1 ≤ A_pass) :
    ∃ (g0 g1 g2 g3 g4 : Fld → ℝ), ∀ (P : ScaleParams), ∃ (C_mL C_vL C_bL t_L lam_L : ℝ),
      (C_mL = g0 (fld P) ∧ C_vL = g1 (fld P) ∧ C_bL = g2 (fld P) ∧ t_L = g3 (fld P) ∧ lam_L = g4 (fld P)) ∧
      0 < C_mL ∧ 0 < C_vL ∧ 0 < C_bL ∧ 0 < t_L ∧ t_L ≤ 1 / 2 ∧ 0 < lam_L ∧ lam_L ≤ 1 ∧
      ∀ [PassFam] {H : HorizonConfig P} {s l : ℕ} (T : TileConfig P H s l)
        (st0 : GlobalStageState H.L) (initSign : Torus3D H.L → Bool),
        T.B_cap ≤ B_cap → T.t ≤ t_L → H.lam ≤ lam_L →
        (∀ k < T.numSlots, ∀ ω : TileOmega P H T,
          (runTilePrefix T st0 initSign A_pass k ω).stopped = false →
          TilePrestateCondKI P H T (KP T) A_pass C_pre (runTilePrefix T st0 initSign A_pass k ω)) →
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
  obtain ⟨_, gs0_1, gs0_2, hu0⟩ := port_ward_local_u C_pre hC_pre
  obtain ⟨gs1_0, hu1⟩ := portT_weighted_gram_u C_pre hC_pre
  obtain ⟨gs2_0, gs2_1, gs2_2, gs2_3, gs2_4, gs2_5, gs2_6, hu2⟩ := single_slot_c_moments_u C_pre hC_pre
  obtain ⟨gs3_0, gs3_1, gs3_2, gs3_3, hu3⟩ := cascade_port_bounds_u B_cap hB C_pre A_pass hC_pre hA_pass
  let g0 : Fld → ℝ := fun xF =>
    let C_ward : ℝ := gs2_0 xF
    let C_c1 : ℝ := gs2_1 xF
    let C_c2 : ℝ := gs2_2 xF
    let C_cmax : ℝ := gs2_4 xF
    let C_B0 : ℝ := gs3_0 xF
    let C_casc0 : ℝ := gs3_1 xF
    let P_max : ℝ := xF.C_r / xF.c_A
    let P_min : ℝ := Real.sqrt (min xF.q xF.w) * (xF.c_r / xF.C_A)
    let C_row : ℝ := 4 * (2 * xF.C_A ^ 2 * (C_pre + xF.C_r) / (xF.q * xF.c_r * xF.c_A) + 2 * xF.C_r ^ 2)
    let C_T : ℝ := 2 * (xF.C_A / (xF.q * xF.c_r) + xF.C_r)
    let C_B : ℝ := max C_B0 (max 1 (max (B_cap : ℝ) ((4 * (B_cap : ℝ) + 5) ^ 3)))
    let C_casc : ℝ := max C_casc0 1
    let M_c : ℝ := max C_cmax 2
    let M2L : ℝ := C_c2 + 2 * C_ward / P_min
    let C_mL : ℝ := (4 * P_max ^ 2 * C_T * C_c1 * C_pre / P_min ^ 2 + 32 * P_max ^ 2 * C_c1 * C_pre * C_row + 4 * P_max ^ 2 * M2L * C_row * C_pre / P_min ^ 2) + 8 * P_max ^ 2 * C_row * C_T * (8 * C_casc * C_B ^ 2 + 16 * (C_casc + M_c) * C_B ^ 3) + 640 * (P_max ^ 2 + P_max ^ 4 / P_min ^ 2) * (C_casc + M_c) ^ 2 * C_pre ^ 2 * C_B ^ 5 * (C_row ^ 2 + C_row + 1)
    C_mL
  let g1 : Fld → ℝ := fun xF =>
    let C_cross : ℝ := gs0_1 xF
    let C_8 : ℝ := gs1_0 xF
    let C_c2 : ℝ := gs2_2 xF
    let C_c4 : ℝ := gs2_3 xF
    let C_B0 : ℝ := gs3_0 xF
    let C_casc0 : ℝ := gs3_1 xF
    let P_max : ℝ := xF.C_r / xF.c_A
    let P_min : ℝ := Real.sqrt (min xF.q xF.w) * (xF.c_r / xF.C_A)
    let C_G : ℝ := (C_pre + xF.C_r) / xF.c_A
    let C_GF : ℝ := 2 * C_pre ^ 2 * C_G ^ 2 + 2 * C_pre / xF.c_A ^ 2
    let C_row : ℝ := 4 * (2 * xF.C_A ^ 2 * (C_pre + xF.C_r) / (xF.q * xF.c_r * xF.c_A) + 2 * xF.C_r ^ 2)
    let C_H : ℝ := 4 * (C_pre + C_pre ^ 4)
    let C_B : ℝ := max C_B0 (max 1 (max (B_cap : ℝ) ((4 * (B_cap : ℝ) + 5) ^ 3)))
    let C_casc : ℝ := max C_casc0 1
    let W1 : ℝ := 64 * (1 + C_c2) + 256
    let W2 : ℝ := 32 * (C_c4 + 20)
    let K_e1_d : ℝ := 384 * P_max ^ 2 * C_casc ^ 2 * C_cross ^ 2 * (C_pre / xF.c_A + 3 * C_B) ^ 2
    let K_e1_q : ℝ := 144 * P_max ^ 4 * C_casc ^ 4 * (C_row + 1) ^ 2 * (C_pre ^ 2 + C_H)
    let K_ball : ℝ := 192 * P_max ^ 4 * C_B ^ 3 * C_casc ^ 2 * C_8 ^ 2 + (384 * C_B ^ 3 + 1536 * C_B ^ 4) * P_max ^ 2 * C_casc ^ 2 * C_cross ^ 2 * (C_G + 3 * C_B) ^ 2 + (1296 * C_B ^ 7 + 1152 * C_B ^ 8) * P_max ^ 4 * C_casc ^ 4 * C_pre ^ 2 * C_row ^ 2 + 6144 * (P_max ^ 8 / P_min ^ 4) * C_B ^ 3 * C_pre ^ 2 * C_row ^ 2
    let C_vL : ℝ := (8 * W1 * P_max ^ 2 * C_cross ^ 2 * (C_GF + 4 * C_row) + 16 * W1 * P_max ^ 4 * (C_8 ^ 2 + C_pre ^ 4) * C_row + 4 * W2 * P_max ^ 4 * (C_row + 1) ^ 2 * (C_pre ^ 2 + C_H) * C_pre / P_min ^ 2) + 4 * K_e1_d * C_row + 2 * K_e1_q * C_pre / P_min ^ 2 + 4 * C_B * C_row * K_ball
    C_vL
  let g2 : Fld → ℝ := fun xF =>
    let C_cross : ℝ := gs0_1 xF
    let C_8 : ℝ := gs1_0 xF
    let C_cmax : ℝ := gs2_4 xF
    let C_B0 : ℝ := gs3_0 xF
    let C_casc0 : ℝ := gs3_1 xF
    let P_max : ℝ := xF.C_r / xF.c_A
    let P_min : ℝ := Real.sqrt (min xF.q xF.w) * (xF.c_r / xF.C_A)
    let C_G : ℝ := (C_pre + xF.C_r) / xF.c_A
    let C_row : ℝ := 4 * (2 * xF.C_A ^ 2 * (C_pre + xF.C_r) / (xF.q * xF.c_r * xF.c_A) + 2 * xF.C_r ^ 2)
    let C_B : ℝ := max C_B0 (max 1 (max (B_cap : ℝ) ((4 * (B_cap : ℝ) + 5) ^ 3)))
    let C_casc : ℝ := max C_casc0 1
    let M_c : ℝ := max C_cmax 2
    let B_single : ℝ := 8 * P_max * M_c * C_pre * C_cross * (C_G + 2) + 8 * P_max ^ 2 * M_c * C_8 * C_pre + 8 * P_max ^ 2 * (M_c ^ 2 + 2) * C_pre ^ 2 * C_row
    let B_casc : ℝ := 16 * P_max * C_B ^ 2 * C_casc * C_pre * C_cross * (C_G + 3 * C_B) + 8 * P_max ^ 2 * C_B ^ 2 * C_casc * C_8 * C_pre + 32 * P_max ^ 2 * C_B ^ 4 * C_casc ^ 2 * C_pre ^ 2 * C_row + 128 * C_B ^ 2 * P_max ^ 4 * C_pre ^ 2 * C_row / P_min ^ 2
    let C_bL : ℝ := 2 * max B_single B_casc
    C_bL
  let g3 : Fld → ℝ := fun xF =>
    let t_ward : ℝ := gs0_2 xF
    let t_c : ℝ := gs2_5 xF
    let t_casc : ℝ := gs3_2 xF
    let t_q0 : ℝ := (1 / (12 * ((B_cap : ℝ) + 1))) ^ (1 / (5 - Freedman.uPar))
    let t_L : ℝ := min t_c (min t_casc (min t_ward t_q0))
    t_L
  let g4 : Fld → ℝ := fun xF =>
    let lam_c : ℝ := gs2_6 xF
    let lam_casc : ℝ := gs3_3 xF
    let lam_L : ℝ := min lam_c lam_casc
    lam_L
  refine ⟨g0, g1, g2, g3, g4, fun P => ?_⟩
  obtain ⟨_, C_cross, t_ward, hE0, _, hCcr, ht_ward, _, hward_all⟩ := hu0 P
  obtain ⟨C_8, hE1, hC8, hgram_all⟩ := hu1 P
  obtain ⟨C_ward, C_c1, C_c2, C_c4, C_cmax, t_c, lam_c, hE2, hCw, hCc1, hCc2, hCc4, _, htc, htc_half, hlc, hlc1, hcm_all⟩ := hu2 P
  obtain ⟨C_B0, C_casc0, t_casc, lam_casc, hE3, _, _, ht_casc, _, hlcasc, _, hcp_all⟩ := hu3 P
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
  refine ⟨C_mL, C_vL, C_bL, t_L, lam_L,
    (by obtain ⟨rfl, rfl, rfl⟩ := hE0; obtain rfl := hE1; obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hE2; obtain ⟨rfl, rfl, rfl, rfl⟩ := hE3; exact ⟨rfl, rfl, rfl, rfl, rfl⟩), hCmL_pos, hCvL_pos, hCbL_pos,
    lt_min htc (lt_min ht_casc (lt_min ht_ward ht_q0_pos)), (min_le_left _ _).trans htc_half,
    lt_min hlc hlcasc, (min_le_left _ _).trans hlc1, ?_⟩
  intro _ H s l T st0 initSign hB_le ht_le hlam_le hpre_all k hk Δ μ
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

end

end Anderson3D.OrdinaryTile.GapAPass
