import Anderson3D.GapALTrialFinal
import Anderson3D.GapAPassGUTile
import Anderson3D.GapAPassGFail8

/-!
# Part A: the trial bound with the prestate condition at good prefixes only

`GapAL.prefixGood` at `k` says that the run is unstopped at `k` and that the second record is `LNGood`
at every step up to `k`. The theorems bound `GapLoc.trialFailM` (numerical failure, or second record
above `1/20` of its scale). They need `TilePrestateCondKS` and `BroadN` at good prefixes only.

* `tile_numFailG_prob8_of_fld`, `tile_numFailG_prob8_of_good`: numerical failure of the run that also stops at the first prefix
  that is not good (`runTilePrefixG`).
* `trialFailM_prob_of_good`: under a fed law. `trialFailM_hist_prob_of_good`: the law of a history
  (the form of `GapCGlue`'s `TrialFailBound`).
* `trialFailM_cond_prob_of_good`: under `tileP` on the cylinder of an admissible history.
* `trialFailM_piece_prob_of_good`: in the full product space, for a history cylinder of the run.
-/

namespace Anderson3D.OrdinaryTile.GapAPass

open scoped BigOperators ENNReal NNReal Matrix ComplexOrder Matrix.Norms.L2Operator
open Filter MeasureTheory Set Topology
open Anderson3D Anderson3D.StageState Anderson3D.GapAL Anderson3D.GapA Anderson3D.GapAUniform
open Anderson3D.OrdinaryTile.GapACond (HistOK histFeed feedOf_mass trialFailM_inter_cylinder_le)
open AndersonTools

noncomputable section

private lemma evProb_union_leG {Coord : Type*} [Fintype Coord] [DecidableEq Coord]
    {Val : Coord → Type*} [∀ c, Fintype (Val c)] [∀ c, DecidableEq (Val c)]
    (Q : Replay.FiniteProductSpace Coord Val) (A B : Finset (∀ c, Val c)) :
    Q.eventProb (A ∪ B) ≤ Q.eventProb A + Q.eventProb B := by
  have h := Finset.sum_union_inter (s₁ := A) (s₂ := B) (f := Q.prob)
  have h0 : 0 ≤ ∑ ω ∈ A ∩ B, Q.prob ω := Finset.sum_nonneg fun ω _ => Q.prob_nonneg ω
  change ∑ ω ∈ A ∪ B, Q.prob ω ≤ ∑ ω ∈ A, Q.prob ω + ∑ ω ∈ B, Q.prob ω
  linarith

/-- `9 exp(-x) ≤ exp(-x/2)` for `x = t^(-k/10)` and small `t`. -/
private lemma absorb_nineG : ∃ t9 : ℝ, 0 < t9 ∧ ∀ t : ℝ, 0 < t → t ≤ t9 →
    8 * Real.exp (-(t ^ (-(Freedman.kPar / 10)))) + Real.exp (-(t ^ (-(Freedman.kPar / 10)))) ≤
      Real.exp (-((1 / 2 : ℝ) * t ^ (-(Freedman.kPar / 10)))) := by
  have hlog : 0 < 2 * Real.log 9 := mul_pos (by norm_num) (Real.log_pos (by norm_num))
  have hk : 0 < Freedman.kPar := by unfold Freedman.kPar Freedman.aStarPar Freedman.sPar; norm_num
  refine ⟨(2 * Real.log 9) ^ (-(10 / Freedman.kPar)), Real.rpow_pos_of_pos hlog _, fun t ht hle => ?_⟩
  have hpow : 2 * Real.log 9 ≤ t ^ (-(Freedman.kPar / 10)) := by
    have h1 := Real.rpow_le_rpow ht.le hle (by positivity : 0 ≤ Freedman.kPar / 10)
    rw [← Real.rpow_mul hlog.le,
      show -(10 / Freedman.kPar) * (Freedman.kPar / 10) = -1 by field_simp [hk.ne'],
      Real.rpow_neg_one] at h1
    rw [Real.rpow_neg ht.le]
    exact (le_inv_comm₀ (Real.rpow_pos_of_pos ht _) hlog).mp h1
  have h9 : (9 : ℝ) = Real.exp (Real.log 9) := (Real.exp_log (by norm_num)).symm
  rw [show ∀ x : ℝ, 8 * x + x = 9 * x by intro x; ring, h9, ← Real.exp_add]
  exact Real.exp_le_exp.mpr (by linarith)

/-- **Numerical failure of the run with the second-record stop** under a fed law: the statement of
`tile_numFailK_prob8_of_fld` for `runTilePrefixG`. -/
theorem tile_numFailG_prob8_of_fld (P₀ : ScaleParams) (B_cap : ℕ) (hB : 100 ≤ B_cap)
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
          (runTilePrefixG T (passSet T st0) st0 (F.mass T) initSign A_pass k ω).stopped = false →
          TilePrestateCondKS P H T (passSet T st0) A_pass C_pre
            (runTilePrefixG T (passSet T st0) st0 (F.mass T) initSign A_pass k ω)) →
        (∀ i ∈ T.Q_test, i ∈ (initTileExecStateM T st0 (F.mass T) initSign).curSt.activeSet →
          TrialUpdates.weightedDefectS (tilePhysH T (initTileExecStateM T st0 (F.mass T) initSign))
            (tileDiagU T (initTileExecStateM T st0 (F.mass T) initSign)) i ≤ C_pre * T.M0) →
        (tileP T).eventProb
            (tileNumFailEventG T (passSet T st0) st0 (F.mass T) initSign A_pass) ≤
          8 * Real.exp (-(T.t ^ (-(Freedman.kPar / 10)))) := by
  obtain ⟨t_star, lam_star, ht0, ht1, hlam0, hmain⟩ :=
    GapAPassG.tile_numFail_prob8_of_fld P₀ B_cap hB C_pre A_pass C_tile hC_pre hA_pass hC_tile hGron
  refine ⟨t_star, lam_star, ht0, ht1, hlam0, ?_⟩
  intro P hP F H s l T st0 initSign hBle hCt hN ht hlam hpre hS
  have hK : (famOf F (passSet T st0)).pass T = passSet T st0 :=
    famOf_pass F T (passSet_sub_K0 T st0)
  have hrun : ∀ k ω, @GapAPassG.runTilePrefix (famOf F (passSet T st0)) P H s l T st0 initSign A_pass k ω =
      runTilePrefixG T (passSet T st0) st0 (F.mass T) initSign A_pass k ω := fun k ω => by
    change runTilePrefixG T ((famOf F (passSet T st0)).pass T) st0 (F.mass T) initSign A_pass k ω = _
    rw [hK]
  have hev : @GapAPassG.tileNumFailEvent (famOf F (passSet T st0)) P H s l T st0 initSign A_pass =
      tileNumFailEventG T (passSet T st0) st0 (F.mass T) initSign A_pass := by
    change tileNumFailEventG T ((famOf F (passSet T st0)).pass T) st0 (F.mass T) initSign A_pass = _
    rw [hK]
  have h := @hmain P hP (famOf F (passSet T st0)) H s l T st0 initSign hBle hCt hN ht hlam
    (fun k hk ω hns => by
      rw [hrun] at hns ⊢
      change TilePrestateCondKI P H T ((famOf F (passSet T st0)).pass T) A_pass C_pre _
      rw [hK]
      refine ⟨hpre k hk ω hns, ?_⟩
      rw [(runTilePrefixG_unstopped T st0 (F.mass T) initSign A_pass ω k hns).1]
      exact runTilePrefixK_active_sub_passSet T st0 (F.mass T) initSign A_pass ω k) hS
  rwa [hev] at h

/-- The same bound, with the prestate condition at good prefixes of the run over `passSet T st0`. -/
theorem tile_numFailG_prob8_of_good (P₀ : ScaleParams) (B_cap : ℕ) (hB : 100 ≤ B_cap)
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
          prefixGood T (fun j => runTilePrefixK T (passSet T st0) st0 (F.mass T) initSign A_pass j ω) k →
          TilePrestateCondKS P H T (passSet T st0) A_pass C_pre
            (runTilePrefixK T (passSet T st0) st0 (F.mass T) initSign A_pass k ω)) →
        (∀ i ∈ T.Q_test, i ∈ (initTileExecStateM T st0 (F.mass T) initSign).curSt.activeSet →
          TrialUpdates.weightedDefectS (tilePhysH T (initTileExecStateM T st0 (F.mass T) initSign))
            (tileDiagU T (initTileExecStateM T st0 (F.mass T) initSign)) i ≤ C_pre * T.M0) →
        (tileP T).eventProb
            (tileNumFailEventG T (passSet T st0) st0 (F.mass T) initSign A_pass) ≤
          8 * Real.exp (-(T.t ^ (-(Freedman.kPar / 10)))) := by
  obtain ⟨t_star, lam_star, ht0, ht1, hlam0, hmain⟩ :=
    tile_numFailG_prob8_of_fld P₀ B_cap hB C_pre A_pass C_tile hC_pre hA_pass hC_tile hGron
  refine ⟨t_star, lam_star, ht0, ht1, hlam0, ?_⟩
  intro P hP F H s l T st0 initSign hBle hCt hN ht hlam hpre hS
  refine hmain P hP T st0 initSign hBle hCt hN ht hlam (fun k hk ω hns => ?_) hS
  obtain ⟨h1, h2⟩ := runTilePrefixG_unstopped T st0 (F.mass T) initSign A_pass ω k hns
  rw [h1]
  exact hpre k hk ω h2

/-- **Uniform bound for the failure event of a trial** under a fed law. -/
theorem trialFailM_prob_of_good (P₀ : ScaleParams) (B_cap : ℕ) (hB : 100 ≤ B_cap)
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
          prefixGood T (fun j => runTilePrefixK T (passSet T st0) st0 (F.mass T) initSign A_pass j ω) k →
          TilePrestateCondKS P H T (passSet T st0) A_pass C_pre
            (runTilePrefixK T (passSet T st0) st0 (F.mass T) initSign A_pass k ω)) →
        (∀ k < T.numSlots, ∀ ω : TileOmega P H T,
          prefixGood T (fun j => runTilePrefixK T (passSet T st0) st0 (F.mass T) initSign A_pass j ω) k →
          BroadN T C_pre (runTilePrefixK T (passSet T st0) st0 (F.mass T) initSign A_pass k ω)) →
        (∀ i ∈ T.Q_test, i ∈ (initTileExecStateM T st0 (F.mass T) initSign).curSt.activeSet →
          TrialUpdates.weightedDefectS (tilePhysH T (initTileExecStateM T st0 (F.mass T) initSign))
            (tileDiagU T (initTileExecStateM T st0 (F.mass T) initSign)) i ≤ C_pre * T.M0) →
        (tileP T).eventProb (GapLoc.trialFailM T st0 (F.mass T) initSign A_pass) ≤
          Real.exp (-((1 / 2 : ℝ) * T.t ^ (-(Freedman.kPar / 10)))) := by
  classical
  obtain ⟨t1, lam1, ht1, ht1h, hlam1, hnum⟩ :=
    tile_numFailG_prob8_of_good P₀ B_cap hB C_pre A_pass C_tile hC_pre hA_pass hC_tile hGron
  obtain ⟨t2, lam2, ht2, _, hlam2, htail⟩ :=
    lapN_tail_of_fld P₀ B_cap C_pre A_pass C_tile hC_pre hC_tile
      (cascUnif B_cap hB C_pre A_pass C_tile hC_pre hA_pass)
  obtain ⟨t9, ht9, h9⟩ := absorb_nineG
  refine ⟨min t1 (min t2 t9), min lam1 lam2, lt_min ht1 (lt_min ht2 ht9),
    (min_le_left _ _).trans ht1h, lt_min hlam1 hlam2, ?_⟩
  intro P hP F H s l T st0 initSign hBle hCt hN ht hlam hpre hbr hS
  let _ : MeasurableSpace (TileOmega P H T) := ⊤
  have hr := ht.trans (min_le_right _ _)
  have hK : (famOf F (passSet T st0)).pass T = passSet T st0 :=
    famOf_pass F T (passSet_sub_K0 T st0)
  have hrun : ∀ k ω, @runTilePrefix (famOf F (passSet T st0)) P H s l T st0 initSign A_pass k ω =
      runTilePrefixK T (passSet T st0) st0 (F.mass T) initSign A_pass k ω := fun k ω => by
    change runTilePrefixK T ((famOf F (passSet T st0)).pass T) st0 (F.mass T) initSign A_pass k ω = _
    rw [hK]
  have h1 := hnum P hP T st0 initSign hBle hCt hN (ht.trans (min_le_left _ _))
    (hlam.trans (min_le_left _ _)) hpre hS
  have h2 := @htail P hP (famOf F (passSet T st0)) H s l T st0 initSign hBle hCt hN
    (hr.trans (min_le_left _ _)) (hlam.trans (min_le_right _ _))
    (fun k hk ω hg => by
      unfold goodAt at hg
      simp only [hrun] at hg ⊢
      change TilePrestateCondKI P H T ((famOf F (passSet T st0)).pass T) A_pass C_pre _
      rw [hK]
      exact ⟨hpre k hk ω hg, runTilePrefixK_active_sub_passSet T st0 (F.mass T) initSign A_pass ω k⟩)
    (fun k hk ω hg => by
      unfold goodAt at hg
      simp only [hrun] at hg ⊢
      exact hbr k hk ω hg)
  simp only [hrun] at h2
  refine le_trans ?_ (h9 T.t T.t_pos (hr.trans (min_le_right _ _)))
  unfold GapLoc.trialFailM
  refine (Finset.sum_le_sum_of_subset_of_nonneg
    (trialFailK_subset T (passSet T st0) st0 (F.mass T) initSign A_pass)
    fun ω _ _ => (tileP T).prob_nonneg ω).trans ?_
  refine (evProb_union_leG (tileP T) _ _).trans (add_le_add h1 ?_)
  unfold lnFailK
  exact GapACond.tileP_eventProb_le_of_measure_le T _ (Real.exp_pos _).le h2

/-- **The bound under the law of a history**: the coordinates in `R0` are kept, the masses are `m`. -/
theorem trialFailM_hist_prob_of_good (P₀ : ScaleParams) (B_cap : ℕ) (hB : 100 ≤ B_cap)
    (C_pre A_pass C_tile : ℝ) (hC_pre : 1 ≤ C_pre) (hA_pass : 1 ≤ A_pass) (hC_tile : 1 ≤ C_tile)
    (hGron : scalarCwS C_pre P₀.c_r P₀.C_r P₀.c_A P₀.C_A * (22 + Real.log C_tile) * P₀.w <
      P₀.d_col / 4) :
    ∃ t_star lam_star : ℝ, 0 < t_star ∧ t_star ≤ 1 / 2 ∧ 0 < lam_star ∧
      ∀ (P : ScaleParams), fld P = fld P₀ →
        ∀ {H : HorizonConfig P} {s l : ℕ} (T : TileConfig P H s l)
        (st0 : GlobalStageState H.L) (m : Torus3D H.L → ℝ) (initSign : Torus3D H.L → Bool)
        (R0 : Finset (TileCoord H.L T.numSlots T.U_phys (H.m - s))),
        T.B_cap ≤ B_cap → T.C_tile = C_tile → 1 ≤ T.numSlots →
        T.t ≤ t_star → H.lam ≤ lam_star →
        (∀ k < T.numSlots, ∀ ω : TileOmega P H T,
          prefixGood T (fun j => runTilePrefixK T (passSet T st0) st0 m initSign A_pass j ω) k →
          TilePrestateCondKS P H T (passSet T st0) A_pass C_pre
            (runTilePrefixK T (passSet T st0) st0 m initSign A_pass k ω)) →
        (∀ k < T.numSlots, ∀ ω : TileOmega P H T,
          prefixGood T (fun j => runTilePrefixK T (passSet T st0) st0 m initSign A_pass j ω) k →
          BroadN T C_pre (runTilePrefixK T (passSet T st0) st0 m initSign A_pass k ω)) →
        (∀ i ∈ T.Q_test, i ∈ (initTileExecStateM T st0 m initSign).curSt.activeSet →
          TrialUpdates.weightedDefectS (tilePhysH T (initTileExecStateM T st0 m initSign))
            (tileDiagU T (initTileExecStateM T st0 m initSign)) i ≤ C_pre * T.M0) →
        (@tileP (histFeed T st0 R0 m) P H s l T).eventProb
            (GapLoc.trialFailM T st0 m initSign A_pass) ≤
          Real.exp (-((1 / 2 : ℝ) * T.t ^ (-(Freedman.kPar / 10)))) := by
  obtain ⟨t_star, lam_star, ht0, ht1, hlam0, hmain⟩ :=
    trialFailM_prob_of_good P₀ B_cap hB C_pre A_pass C_tile hC_pre hA_pass hC_tile hGron
  refine ⟨t_star, lam_star, ht0, ht1, hlam0, ?_⟩
  intro P hP H s l T st0 m initSign R0 hBle hCt hN ht hlam hpre hbr hS
  have hm : (histFeed T st0 R0 m).mass T = m := feedOf_mass T _ m
  have h := @hmain P hP (histFeed T st0 R0 m) H s l T st0 initSign hBle hCt hN ht hlam
    (by rw [hm]; exact hpre) (by rw [hm]; exact hbr) (by rw [hm]; exact hS)
  rwa [hm] at h

/-- **Conditional bound** on the cylinder of an admissible history `(R0, v)`, for the original tile
law and entering masses `m`. -/
theorem trialFailM_cond_prob_of_good (P₀ : ScaleParams) (B_cap : ℕ) (hB : 100 ≤ B_cap)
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
          prefixGood T (fun j => runTilePrefixK T (passSet T st0) st0 m initSign A_pass j ω) k →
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
            (Anderson3D.OrdinaryTile.tileP T).eventProb (Replay.FiniteProductSpace.cylinder R0 v) := by
  obtain ⟨t_star, lam_star, ht0, ht1, hlam0, hmain⟩ :=
    trialFailM_hist_prob_of_good P₀ B_cap hB C_pre A_pass C_tile hC_pre hA_pass hC_tile hGron
  refine ⟨t_star, lam_star, ht0, ht1, hlam0, ?_⟩
  intro P hP H s l T st0 m initSign R0 v hist hBle hCt hN ht hlam hpre hbr hS
  exact trialFailM_inter_cylinder_le T st0 R0 v hist m initSign A_pass
    (hmain P hP T st0 m initSign R0 hBle hCt hN ht hlam hpre hbr hS)

/-- **Full-space bound** on a history cylinder `C` that fixes the tile coordinates `R0` to `v` and
reads no other coordinate of the tile. -/
theorem trialFailM_piece_prob_of_good (P₀ : ScaleParams) (B_cap : ℕ) (hB : 100 ≤ B_cap)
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
          prefixGood T (fun j => runTilePrefixK T (passSet T st0) st0 m initSign A_pass j ω) k →
          TilePrestateCondKS P H T (passSet T st0) A_pass C_pre
            (runTilePrefixK T (passSet T st0) st0 m initSign A_pass k ω)) →
        (∀ k < T.numSlots, ∀ ω : TileOmega P H T,
          prefixGood T (fun j => runTilePrefixK T (passSet T st0) st0 m initSign A_pass j ω) k →
          BroadN T C_pre (runTilePrefixK T (passSet T st0) st0 m initSign A_pass k ω)) →
        (∀ i ∈ T.Q_test, i ∈ (initTileExecStateM T st0 m initSign).curSt.activeSet →
          TrialUpdates.weightedDefectS (tilePhysH T (initTileExecStateM T st0 m initSign))
            (tileDiagU T (initTileExecStateM T st0 m initSign)) i ≤ C_pre * T.M0) →
        ∀ {PrivCoord : Type} [Fintype PrivCoord] [DecidableEq PrivCoord]
          {PrivVal : PrivCoord → Type} [∀ c, Fintype (PrivVal c)] [∀ c, DecidableEq (PrivVal c)]
          {P_priv : Replay.FiniteProductSpace PrivCoord PrivVal}
          (E : GapAProb.TileFullEmbedding P H PrivCoord PrivVal P_priv T)
          (C : Finset (Multiscale.FullOmega H.L H.m PrivCoord PrivVal)),
          (∀ ω ∈ C, ∀ c ∈ R0, E.pull ω c = v c) →
          ResetGeom.dependsOnlyOn (Finset.univ \ E.freshReadCoords R0) C →
          (Multiscale.fullProductSpace H.L P.q P.hq0 P.hq_lt1 H.m PrivCoord PrivVal P_priv).eventProb
              (C.filter fun ω => E.pull ω ∈ GapLoc.trialFailM T st0 m initSign A_pass) ≤
            Real.exp (-((1 / 2 : ℝ) * T.t ^ (-(Freedman.kPar / 10)))) *
              (Multiscale.fullProductSpace H.L P.q P.hq0 P.hq_lt1 H.m PrivCoord PrivVal P_priv).eventProb C := by
  obtain ⟨t_star, lam_star, ht0, ht1, hlam0, hmain⟩ :=
    trialFailM_hist_prob_of_good P₀ B_cap hB C_pre A_pass C_tile hC_pre hA_pass hC_tile hGron
  refine ⟨t_star, lam_star, ht0, ht1, hlam0, ?_⟩
  intro P hP H s l T st0 m initSign R0 v hist hBle hCt hN ht hlam hpre hbr hS
    PrivCoord _ _ PrivVal _ _ P_priv E C hfix hfresh
  exact GapACond.trialFailM_piece_prob_le E R0 v C hfix hfresh st0 hist m initSign A_pass
    (hmain P hP T st0 m initSign R0 hBle hCt hN ht hlam hpre hbr hS)

end

end Anderson3D.OrdinaryTile.GapAPass
