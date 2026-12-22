import Anderson3D.GapACondRun
import Anderson3D.GapAPassUTile
import Anderson3D.GapAPassFail8

/-!
# Part A: the single-tile bound for the run over the sites active at entry

`tileNumFailEventK T (passSet T st0) st0 m` is the numerical failure event of the run whose passive
probes range over `passSet T st0 = T.K_0 ∩ st0.activeSet`. It is the first part of `trialFailK`.
The only hypothesis on the prefixes is `TilePrestateCondKS` at unstopped prefixes of this run.

* `tile_numFailK_prob_of_fld`, `tile_numFailK_prob8_of_fld`: under a fed law.
* `tile_numFailK_cond_prob_of_fld`: under `tileP`, on the cylinder of an admissible history.

The thresholds are chosen before the tile, the entering state and the passive set.
-/

namespace Anderson3D.OrdinaryTile.GapAPass

open scoped BigOperators
open Anderson3D
open Anderson3D.StageState
open Anderson3D.GapA
open Anderson3D.GapAUniform
open Anderson3D.OrdinaryTile.GapACond (HistOK histFeed feedOf_mass runDet_inter_cylinder_eq
  tileNumFailEventK_runDet)
open AndersonTools

noncomputable section

/-- A fed family together with the passive sets `T.K_0 ∩ K`. -/
@[reducible] def famOf (F : GapACond.FeedFam) {P : ScaleParams} {H : HorizonConfig P}
    (K : Finset (Torus3D H.L)) : PassFam :=
  { F with
    pass := fun {_ H' _ _} T' => T'.K_0 ∩ (if h : H'.L = H.L then h ▸ K else ∅)
    pass_sub := fun _ => Finset.inter_subset_left }

lemma famOf_pass (F : GapACond.FeedFam) {P : ScaleParams} {H : HorizonConfig P} {s l : ℕ}
    (T : TileConfig P H s l) {K : Finset (Torus3D H.L)} (hK : K ⊆ T.K_0) :
    (famOf F K).pass T = K :=
  (congrArg (T.K_0 ∩ ·) (dite_eq_left (c := H.L = H.L) rfl)).trans (Finset.inter_eq_right.mpr hK)

/-- **Single-tile bound under a fed law**, for the run over the sites active at entry. -/
theorem tile_numFailK_prob_of_fld (P₀ : ScaleParams) (B_cap : ℕ) (hB : 100 ≤ B_cap)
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
        (∀ i ∈ T.Q_test, i ∈ (initTileExecStateM T st0 (F.mass T) initSign).curSt.activeSet →
          TrialUpdates.weightedDefectS (tilePhysH T (initTileExecStateM T st0 (F.mass T) initSign))
            (tileDiagU T (initTileExecStateM T st0 (F.mass T) initSign)) i ≤ C_pre * T.M0) →
        (tileP T).eventProb
            (tileNumFailEventK T (passSet T st0) st0 (F.mass T) initSign A_pass) ≤
          Real.exp (-((1 / 2 : ℝ) * T.t ^ (-(Freedman.kPar / 10)))) := by
  obtain ⟨t_star, lam_star, ht0, ht1, hlam0, hmain⟩ :=
    tile_numFail_prob_of_fld P₀ B_cap hB C_pre A_pass C_tile hC_pre hA_pass hC_tile hGron
  refine ⟨t_star, lam_star, ht0, ht1, hlam0, ?_⟩
  intro P hP F H s l T st0 initSign hBle hCt hN ht hlam hpre hS
  have hK : (famOf F (passSet T st0)).pass T = passSet T st0 :=
    famOf_pass F T (passSet_sub_K0 T st0)
  have hrun : ∀ k ω, @runTilePrefix (famOf F (passSet T st0)) P H s l T st0 initSign A_pass k ω =
      runTilePrefixK T (passSet T st0) st0 (F.mass T) initSign A_pass k ω := fun k ω => by
    change runTilePrefixK T ((famOf F (passSet T st0)).pass T) st0 (F.mass T) initSign A_pass k ω = _
    rw [hK]
  have hev : @tileNumFailEvent (famOf F (passSet T st0)) P H s l T st0 initSign A_pass =
      tileNumFailEventK T (passSet T st0) st0 (F.mass T) initSign A_pass := by
    change tileNumFailEventK T ((famOf F (passSet T st0)).pass T) st0 (F.mass T) initSign A_pass = _
    rw [hK]
  have h := @hmain P hP (famOf F (passSet T st0)) H s l T st0 initSign hBle hCt hN ht hlam
    (fun k hk ω hns => by
      rw [hrun] at hns ⊢
      change TilePrestateCondKI P H T ((famOf F (passSet T st0)).pass T) A_pass C_pre _
      rw [hK]
      exact ⟨hpre k hk ω hns, runTilePrefixK_active_sub_passSet T st0 (F.mass T) initSign A_pass ω k⟩) hS
  rwa [hev] at h

/-- The same bound before the factor `8` is absorbed, so that the tail of the second record fits. -/
theorem tile_numFailK_prob8_of_fld (P₀ : ScaleParams) (B_cap : ℕ) (hB : 100 ≤ B_cap)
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
        (∀ i ∈ T.Q_test, i ∈ (initTileExecStateM T st0 (F.mass T) initSign).curSt.activeSet →
          TrialUpdates.weightedDefectS (tilePhysH T (initTileExecStateM T st0 (F.mass T) initSign))
            (tileDiagU T (initTileExecStateM T st0 (F.mass T) initSign)) i ≤ C_pre * T.M0) →
        (tileP T).eventProb
            (tileNumFailEventK T (passSet T st0) st0 (F.mass T) initSign A_pass) ≤
          8 * Real.exp (-(T.t ^ (-(Freedman.kPar / 10)))) := by
  obtain ⟨t_star, lam_star, ht0, ht1, hlam0, hmain⟩ :=
    tile_numFail_prob8_of_fld P₀ B_cap hB C_pre A_pass C_tile hC_pre hA_pass hC_tile hGron
  refine ⟨t_star, lam_star, ht0, ht1, hlam0, ?_⟩
  intro P hP F H s l T st0 initSign hBle hCt hN ht hlam hpre hS
  have hK : (famOf F (passSet T st0)).pass T = passSet T st0 :=
    famOf_pass F T (passSet_sub_K0 T st0)
  have hrun : ∀ k ω, @runTilePrefix (famOf F (passSet T st0)) P H s l T st0 initSign A_pass k ω =
      runTilePrefixK T (passSet T st0) st0 (F.mass T) initSign A_pass k ω := fun k ω => by
    change runTilePrefixK T ((famOf F (passSet T st0)).pass T) st0 (F.mass T) initSign A_pass k ω = _
    rw [hK]
  have hev : @tileNumFailEvent (famOf F (passSet T st0)) P H s l T st0 initSign A_pass =
      tileNumFailEventK T (passSet T st0) st0 (F.mass T) initSign A_pass := by
    change tileNumFailEventK T ((famOf F (passSet T st0)).pass T) st0 (F.mass T) initSign A_pass = _
    rw [hK]
  have h := @hmain P hP (famOf F (passSet T st0)) H s l T st0 initSign hBle hCt hN ht hlam
    (fun k hk ω hns => by
      rw [hrun] at hns ⊢
      change TilePrestateCondKI P H T ((famOf F (passSet T st0)).pass T) A_pass C_pre _
      rw [hK]
      exact ⟨hpre k hk ω hns, runTilePrefixK_active_sub_passSet T st0 (F.mass T) initSign A_pass ω k⟩) hS
  rwa [hev] at h

/-- **Conditional single-tile bound** for the original tile law, entering masses `m` and an admissible
history `(R0, v)`. -/
theorem tile_numFailK_cond_prob_of_fld (P₀ : ScaleParams) (B_cap : ℕ) (hB : 100 ≤ B_cap)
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
        (∀ i ∈ T.Q_test, i ∈ (initTileExecStateM T st0 m initSign).curSt.activeSet →
          TrialUpdates.weightedDefectS (tilePhysH T (initTileExecStateM T st0 m initSign))
            (tileDiagU T (initTileExecStateM T st0 m initSign)) i ≤ C_pre * T.M0) →
        (Anderson3D.OrdinaryTile.tileP T).eventProb
            (tileNumFailEventK T (passSet T st0) st0 m initSign A_pass ∩
              Replay.FiniteProductSpace.cylinder R0 v) ≤
          Real.exp (-((1 / 2 : ℝ) * T.t ^ (-(Freedman.kPar / 10)))) *
            (Anderson3D.OrdinaryTile.tileP T).eventProb (Replay.FiniteProductSpace.cylinder R0 v) := by
  obtain ⟨t_star, lam_star, ht0, ht1, hlam0, hmain⟩ :=
    tile_numFailK_prob_of_fld P₀ B_cap hB C_pre A_pass C_tile hC_pre hA_pass hC_tile hGron
  refine ⟨t_star, lam_star, ht0, ht1, hlam0, ?_⟩
  intro P hP H s l T st0 m initSign R0 v hist hBle hCt hN ht hlam hpre hS
  have hm : (histFeed T st0 R0 m).mass T = m := feedOf_mass T _ m
  have h := @hmain P hP (histFeed T st0 R0 m) H s l T st0 initSign hBle hCt hN ht hlam
    (by rw [hm]; exact hpre) (by rw [hm]; exact hS)
  rw [hm] at h
  rw [runDet_inter_cylinder_eq T (passSet_sub_K0 T st0) st0 R0 v hist m initSign A_pass
    (tileNumFailEventK_runDet T (passSet T st0) st0 m initSign A_pass)]
  exact mul_le_mul_of_nonneg_right h (Replay.FiniteProductSpace.eventProb_nonneg _ _)

end

end Anderson3D.OrdinaryTile.GapAPass
