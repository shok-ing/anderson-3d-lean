import Anderson3D.GapALTrialK
import Anderson3D.GapALCascUnifK

/-!
# Part A: the trial bound with the cascade bounds inserted

`trialFail_prob_of_fld` and `trialFail_cond_prob_of_fld` with `CascUnif` supplied by `cascUnif`. The
inputs that remain are the prestate condition `TilePrestateCondKS` at unstopped prefixes, the broad
comparison `BroadN` at good prefixes and the entry bound for the weighted defect.
-/

namespace Anderson3D.OrdinaryTile.GapAPass

open Anderson3D Anderson3D.StageState Anderson3D.GapAL Anderson3D.GapA Anderson3D.GapAUniform
open Anderson3D.OrdinaryTile.GapACond (HistOK)
open AndersonTools

noncomputable section

/-- **Uniform bound for the failure event of a trial** under a fed law. -/
theorem trialFailM_prob_of_fld (P₀ : ScaleParams) (B_cap : ℕ) (hB : 100 ≤ B_cap)
    (C_pre A_pass C_tile : ℝ) (hC_pre : 1 ≤ C_pre) (hA_pass : 1 ≤ A_pass) (hC_tile : 1 ≤ C_tile)
    (hGron : scalarCwS C_pre P₀.c_r P₀.C_r P₀.c_A P₀.C_A * (22 + Real.log C_tile) * P₀.w <
      P₀.d_col / 4) :
    ∃ t_star lam_star : ℝ, 0 < t_star ∧ t_star ≤ 1 / 2 ∧ 0 < lam_star ∧
      ∀ (P : ScaleParams), fld P = fld P₀ →
        ∀ [F : GapACond.FeedFam] {H : HorizonConfig P} {s l : ℕ} (T : TileConfig P H s l)
        (st0 : GlobalStageState H.L) (initSign : Torus3D H.L → Bool),
        T.B_cap ≤ B_cap → T.C_tile = C_tile → 1 ≤ T.numSlots →
        T.t ≤ t_star → H.lam ≤ lam_star →
        (∀ k < T.numSlots, ∀ ω : TileOmega P H T,
          (runTilePrefixK T (passSet T st0) st0 (F.mass T) initSign A_pass k ω).stopped = false →
          TilePrestateCondKS P H T (passSet T st0) A_pass C_pre
            (runTilePrefixK T (passSet T st0) st0 (F.mass T) initSign A_pass k ω)) →
        (∀ k < T.numSlots, ∀ ω : TileOmega P H T,
          prefixGood T (fun j => runTilePrefixK T (passSet T st0) st0 (F.mass T) initSign A_pass j ω) k →
          BroadN T C_pre (runTilePrefixK T (passSet T st0) st0 (F.mass T) initSign A_pass k ω)) →
        (∀ i ∈ T.Q_test, i ∈ (initTileExecStateM T st0 (F.mass T) initSign).curSt.activeSet →
          TrialUpdates.weightedDefectS (tilePhysH T (initTileExecStateM T st0 (F.mass T) initSign))
            (tileDiagU T (initTileExecStateM T st0 (F.mass T) initSign)) i ≤ C_pre * T.M0) →
        (tileP T).eventProb (GapLoc.trialFailM T st0 (F.mass T) initSign A_pass) ≤
          Real.exp (-((1 / 2 : ℝ) * T.t ^ (-(Freedman.kPar / 10)))) :=
  trialFail_prob_of_fld P₀ B_cap hB C_pre A_pass C_tile hC_pre hA_pass hC_tile hGron
    (cascUnif B_cap hB C_pre A_pass C_tile hC_pre hA_pass)

/-- **Conditional bound for the failure event of a trial** on the cylinder of an admissible history
`(R0, v)`, for the original tile law and entering masses `m`. -/
theorem trialFailM_cond_prob_of_fld (P₀ : ScaleParams) (B_cap : ℕ) (hB : 100 ≤ B_cap)
    (C_pre A_pass C_tile : ℝ) (hC_pre : 1 ≤ C_pre) (hA_pass : 1 ≤ A_pass) (hC_tile : 1 ≤ C_tile)
    (hGron : scalarCwS C_pre P₀.c_r P₀.C_r P₀.c_A P₀.C_A * (22 + Real.log C_tile) * P₀.w <
      P₀.d_col / 4) :
    ∃ t_star lam_star : ℝ, 0 < t_star ∧ t_star ≤ 1 / 2 ∧ 0 < lam_star ∧
      ∀ (P : ScaleParams), fld P = fld P₀ →
        ∀ {H : HorizonConfig P} {s l : ℕ} (T : TileConfig P H s l)
        (st0 : GlobalStageState H.L) (m : Torus3D H.L → ℝ) (initSign : Torus3D H.L → Bool)
        (R0 : Finset (TileCoord H.L T.numSlots T.U_phys (H.m - s))) (v : TileOmega P H T),
        HistOK T st0 R0 v →
        T.B_cap ≤ B_cap → T.C_tile = C_tile → 1 ≤ T.numSlots →
        T.t ≤ t_star → H.lam ≤ lam_star →
        (∀ k < T.numSlots, ∀ ω : TileOmega P H T,
          (runTilePrefixK T (passSet T st0) st0 m initSign A_pass k ω).stopped = false →
          TilePrestateCondKS P H T (passSet T st0) A_pass C_pre
            (runTilePrefixK T (passSet T st0) st0 m initSign A_pass k ω)) →
        (∀ k < T.numSlots, ∀ ω : TileOmega P H T,
          prefixGood T (fun j => runTilePrefixK T (passSet T st0) st0 m initSign A_pass j ω) k →
          BroadN T C_pre (runTilePrefixK T (passSet T st0) st0 m initSign A_pass k ω)) →
        (∀ i ∈ T.Q_test, i ∈ (initTileExecStateM T st0 m initSign).curSt.activeSet →
          TrialUpdates.weightedDefectS (tilePhysH T (initTileExecStateM T st0 m initSign))
            (tileDiagU T (initTileExecStateM T st0 m initSign)) i ≤ C_pre * T.M0) →
        (Anderson3D.OrdinaryTile.tileP T).eventProb
            (GapLoc.trialFailM T st0 m initSign A_pass ∩ Replay.FiniteProductSpace.cylinder R0 v) ≤
          Real.exp (-((1 / 2 : ℝ) * T.t ^ (-(Freedman.kPar / 10)))) *
            (Anderson3D.OrdinaryTile.tileP T).eventProb (Replay.FiniteProductSpace.cylinder R0 v) :=
  trialFail_cond_prob_of_fld P₀ B_cap hB C_pre A_pass C_tile hC_pre hA_pass hC_tile hGron
    (cascUnif B_cap hB C_pre A_pass C_tile hC_pre hA_pass)

end

end Anderson3D.OrdinaryTile.GapAPass
