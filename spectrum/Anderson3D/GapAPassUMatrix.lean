import Anderson3D.GapAPassUJ
import Anderson3D.GapAPassUL
import Anderson3D.GapAUniformMatrix

/-!
# Part A: `GapAUniformMatrix` for the run over a passive set

The declarations of `GapAUniformMatrix` that depend on the run, on the step or on the prestate condition, for the run
`runTilePrefixK` over the passive set `KP T` of `GapAPassLaw`. The proofs are the original ones; passive
entries are taken only at sites of `KP T`. Generated from `GapAUniformMatrix`.
-/

namespace Anderson3D.OrdinaryTile.GapAPass

open scoped BigOperators ENNReal NNReal Matrix ComplexOrder Matrix.Norms.L2Operator

open Filter MeasureTheory Set Topology

open Anderson3D

open Anderson3D.StageState

open AndersonTools

open Anderson3D.GapAUniform

noncomputable section

theorem tile_matrix_channels_u (B_cap : ℕ) (hB : 100 ≤ B_cap)
    (C_pre A_pass C_tile : ℝ) (hC_pre : 1 ≤ C_pre) (hA_pass : 1 ≤ A_pass) (hC_tile : 1 ≤ C_tile) :
    ∃ (g0 g1 g2 g3 g4 g5 g6 g7 : Fld → ℝ), ∀ (P : ScaleParams), ∃ (C_mJ C_vJ C_bJ C_mL C_vL C_bL t_star lam_star : ℝ),
      (C_mJ = g0 (fld P) ∧ C_vJ = g1 (fld P) ∧ C_bJ = g2 (fld P) ∧ C_mL = g3 (fld P) ∧ C_vL = g4 (fld P) ∧ C_bL = g5 (fld P) ∧ t_star = g6 (fld P) ∧ lam_star = g7 (fld P)) ∧
      0 < C_mJ ∧ 0 < C_vJ ∧ 0 < C_bJ ∧ 0 < C_mL ∧ 0 < C_vL ∧ 0 < C_bL ∧
      0 < t_star ∧ t_star ≤ 1 / 2 ∧ 0 < lam_star ∧ lam_star ≤ 1 ∧
      ∀ [PassFam] {H : HorizonConfig P} {s l : ℕ} (T : TileConfig P H s l)
        (st0 : GlobalStageState H.L) (initSign : Torus3D H.L → Bool),
        T.B_cap ≤ B_cap → T.C_tile = C_tile → 1 ≤ T.numSlots →
        T.t ≤ t_star → H.lam ≤ lam_star →
        (∀ k < T.numSlots, ∀ ω : TileOmega P H T,
          (runTilePrefix T st0 initSign A_pass k ω).stopped = false →
          TilePrestateCondKI P H T (KP T) A_pass C_pre (runTilePrefix T st0 initSign A_pass k ω)) →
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
  obtain ⟨gs0_0, gs0_1, gs0_2, gs0_3, gs0_4, hu0⟩ := step_J_moments_u B_cap hB C_pre A_pass hC_pre hA_pass
  obtain ⟨gs1_0, gs1_1, gs1_2, gs1_3, gs1_4, hu1⟩ := step_L_moments_u B_cap hB C_pre A_pass hC_pre hA_pass
  let g0 : Fld → ℝ := fun xF =>
    let C_mJ : ℝ := gs0_0 xF
    C_mJ
  let g1 : Fld → ℝ := fun xF =>
    let C_vJ : ℝ := gs0_1 xF
    C_vJ
  let g2 : Fld → ℝ := fun xF =>
    let C_bJ : ℝ := gs0_2 xF
    C_bJ
  let g3 : Fld → ℝ := fun xF =>
    let C_mL : ℝ := gs1_0 xF
    C_mL
  let g4 : Fld → ℝ := fun xF =>
    let C_vL : ℝ := gs1_1 xF
    C_vL
  let g5 : Fld → ℝ := fun xF =>
    let C_bL : ℝ := gs1_2 xF
    C_bL
  let g6 : Fld → ℝ := fun xF =>
    let t_J : ℝ := gs0_3 xF
    let t_L : ℝ := gs1_3 xF
    min t_J t_L
  let g7 : Fld → ℝ := fun xF =>
    let lam_J : ℝ := gs0_4 xF
    let lam_L : ℝ := gs1_4 xF
    min lam_J lam_L
  refine ⟨g0, g1, g2, g3, g4, g5, g6, g7, fun P => ?_⟩
  let _ := hC_tile
  obtain ⟨C_mJ, C_vJ, C_bJ, t_J, lam_J, hE0, hCmJ, hCvJ, hCbJ, htJ, htJ_half, hlJ, hlJ1, hJ_all⟩ := hu0 P
  obtain ⟨C_mL, C_vL, C_bL, t_L, lam_L, hE1, hCmL, hCvL, hCbL, htL, _, hlL, _, hL_all⟩ := hu1 P
  refine ⟨C_mJ, C_vJ, C_bJ, C_mL, C_vL, C_bL, min t_J t_L, min lam_J lam_L,
    (by obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hE0; obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hE1; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩),
    hCmJ, hCvJ, hCbJ, hCmL, hCvL, hCbL,
    lt_min htJ htL, (min_le_left _ _).trans htJ_half, lt_min hlJ hlL, (min_le_left _ _).trans hlJ1, ?_⟩
  intro _ H s l T st0 initSign hB_le _ _ ht_le hlam_le hpre_all
  exact ⟨hJ_all T st0 initSign hB_le (ht_le.trans (min_le_left _ _)) (hlam_le.trans (min_le_left _ _)) hpre_all,
    hL_all T st0 initSign hB_le (ht_le.trans (min_le_right _ _)) (hlam_le.trans (min_le_right _ _)) hpre_all⟩

end

end Anderson3D.OrdinaryTile.GapAPass
