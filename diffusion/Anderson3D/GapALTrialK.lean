import Anderson3D.GapALTailK
import Anderson3D.GapALCascDefK
import Anderson3D.GapAPassMain

/-!
# Part A: the trial bound including the second Laplacian record

`trialFail_prob_of_fld` bounds `GapLoc.trialFailM` (numerical failure, or second record above `1/20`
of its scale, for the run over the sites active at entry) under a fed law;
`trialFail_cond_prob_of_fld` is the bound under the original law on the cylinder of an admissible
history. Shape and order of the constants are those of `tile_numFailK_prob_of_fld` and
`tile_numFailK_cond_prob_of_fld`. The inputs are the prestate condition `TilePrestateCondKS` at
unstopped prefixes, the broad comparison `BroadN` at good prefixes and the cascade bounds `CascUnif`.
`lapN_tail_of_fld` is the bound for the second record alone.
-/

namespace Anderson3D.OrdinaryTile.GapAPass

open scoped BigOperators ENNReal NNReal Matrix ComplexOrder Matrix.Norms.L2Operator
open Filter MeasureTheory Set Topology
open Anderson3D Anderson3D.StageState Anderson3D.GapAL Anderson3D.GapA Anderson3D.GapAUniform
open Anderson3D.OrdinaryTile.GapACond (HistOK histFeed feedOf_mass trialFailM_inter_cylinder_le)
open AndersonTools

noncomputable section

/-! ### The constants depend on the field record only -/

lemma cPmin_fld {P P₀ : ScaleParams} (h : fld P = fld P₀) : cPmin P = cPmin P₀ := by
  have h1 : P.c_r = P₀.c_r := congrArg Fld.c_r h
  have h2 : P.C_A = P₀.C_A := congrArg Fld.C_A h
  have h3 : P.q = P₀.q := congrArg Fld.q h
  have h4 : P.w = P₀.w := congrArg Fld.w h
  unfold cPmin; rw [h1, h2, h3, h4]

lemma cPm_fld {P P₀ : ScaleParams} (h : fld P = fld P₀) : cPm P = cPm P₀ := by
  have h1 : P.C_r = P₀.C_r := congrArg Fld.C_r h
  have h2 : P.c_A = P₀.c_A := congrArg Fld.c_A h
  unfold cPm; rw [h1, h2]

lemma cT_fld {P P₀ : ScaleParams} (h : fld P = fld P₀) : cT P = cT P₀ := by
  have h1 : P.C_r = P₀.C_r := congrArg Fld.C_r h
  have h2 : P.c_r = P₀.c_r := congrArg Fld.c_r h
  have h3 : P.C_A = P₀.C_A := congrArg Fld.C_A h
  have h4 : P.q = P₀.q := congrArg Fld.q h
  unfold cT; rw [h1, h2, h3, h4]

lemma cRow_fld {P P₀ : ScaleParams} (h : fld P = fld P₀) (C_pre : ℝ) :
    cRow P C_pre = cRow P₀ C_pre := by
  have h1 : P.C_r = P₀.C_r := congrArg Fld.C_r h
  have h2 : P.c_r = P₀.c_r := congrArg Fld.c_r h
  have h3 : P.C_A = P₀.C_A := congrArg Fld.C_A h
  have h4 : P.q = P₀.q := congrArg Fld.q h
  have h5 : P.c_A = P₀.c_A := congrArg Fld.c_A h
  unfold cRow; rw [h1, h2, h3, h4, h5]

lemma cKB_fld {P P₀ : ScaleParams} (h : fld P = fld P₀) (C_pre : ℝ) : cKB P C_pre = cKB P₀ C_pre := by
  unfold cKB; rw [cPmin_fld h]

lemma cDriftN_fld {P P₀ : ScaleParams} (h : fld P = fld P₀) (C_pre a b c d : ℝ) :
    cDriftN P C_pre a b c d = cDriftN P₀ C_pre a b c d := by
  unfold cDriftN cDr; rw [cPmin_fld h, cPm_fld h, cT_fld h, cRow_fld h, cKB_fld h]

lemma cVarN_fld {P P₀ : ScaleParams} (h : fld P = fld P₀) (C_pre a b c d : ℝ) :
    cVarN P C_pre a b c d = cVarN P₀ C_pre a b c d := by
  unfold cVarN cVar cVarS; rw [cPm_fld h, cT_fld h, cRow_fld h, cKB_fld h]

lemma cStepN_fld {P P₀ : ScaleParams} (h : fld P = fld P₀) (C_pre a b : ℝ) :
    cStepN P C_pre a b = cStepN P₀ C_pre a b := by
  unfold cStepN cStep; rw [cPm_fld h, cRow_fld h, cKB_fld h]

lemma cDriftN_pos (P : ScaleParams) {C_pre a b c d : ℝ} (hC : 0 < C_pre) (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hd : 0 < d) : 0 < cDriftN P C_pre a b c d := by
  have := cPmin_pos P; have := cPm_pos P; have := cT_pos P; have := cRow_pos P hC
  have := cKB_pos P hC
  unfold cDriftN cDr; positivity

lemma cVarN_pos (P : ScaleParams) {C_pre a b c d : ℝ} (hC : 0 < C_pre) (hb : 0 < b)
    (hc : 0 < c) (hd : 0 < d) : 0 < cVarN P C_pre a b c d := by
  have := cPm_pos P; have := cT_pos P; have := cRow_pos P hC; have := cKB_pos P hC
  unfold cVarN cVar cVarS; positivity

lemma cStepN_pos (P : ScaleParams) {C_pre a b : ℝ} (hb : 0 < b) : 0 < cStepN P C_pre a b :=
  hb.trans_le (le_max_right _ _)

/-! ### The trial bound -/

lemma eventProb_union_le' {Coord : Type*} [Fintype Coord] [DecidableEq Coord]
    {Val : Coord → Type*} [∀ c, Fintype (Val c)] [∀ c, DecidableEq (Val c)]
    (Q : Replay.FiniteProductSpace Coord Val) (A B : Finset (∀ c, Val c)) :
    Q.eventProb (A ∪ B) ≤ Q.eventProb A + Q.eventProb B := by
  have h := Finset.sum_union_inter (s₁ := A) (s₂ := B) (f := Q.prob)
  have h0 : 0 ≤ ∑ ω ∈ A ∩ B, Q.prob ω := Finset.sum_nonneg fun ω _ => Q.prob_nonneg ω
  change ∑ ω ∈ A ∪ B, Q.prob ω ≤ ∑ ω ∈ A, Q.prob ω + ∑ ω ∈ B, Q.prob ω
  linarith

/-- `9 exp(-x) ≤ exp(-x/2)` for `x = t^(-k/10)` and small `t`. -/
lemma absorb_nine : ∃ t9 : ℝ, 0 < t9 ∧ ∀ t : ℝ, 0 < t → t ≤ t9 →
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

/-- **Tail of the second record at level `1/20`** under the fed law, for the run over `KP T`. -/
theorem lapN_tail_of_fld (P₀ : ScaleParams) (B_cap : ℕ) (C_pre A_pass C_tile : ℝ) (hC_pre : 1 ≤ C_pre)
    (hC_tile : 1 ≤ C_tile) (hcasc : CascUnif B_cap C_pre A_pass C_tile) :
    ∃ t_star lam_star : ℝ, 0 < t_star ∧ t_star ≤ 1 / 2 ∧ 0 < lam_star ∧
      ∀ (P : ScaleParams), fld P = fld P₀ → ∀ [PassFam]
        {H : HorizonConfig P} {s l : ℕ} (T : TileConfig P H s l)
        (st0 : GlobalStageState H.L) (initSign : Torus3D H.L → Bool),
        T.B_cap ≤ B_cap → T.C_tile = C_tile → 1 ≤ T.numSlots →
        T.t ≤ t_star → H.lam ≤ lam_star →
        (∀ k < T.numSlots, ∀ ω : TileOmega P H T, goodAt T st0 initSign A_pass k ω →
          TilePrestateCondKI P H T (KP T) A_pass C_pre (runTilePrefix T st0 initSign A_pass k ω)) →
        (∀ k < T.numSlots, ∀ ω : TileOmega P H T, goodAt T st0 initSign A_pass k ω →
          BroadN T C_pre (runTilePrefix T st0 initSign A_pass k ω)) →
        letI : MeasurableSpace (TileOmega P H T) := ⊤
        finProbMeasure (tileP T)
            {ω | ∃ k ≤ T.numSlots, (1 / 20 : ℝ) * T.t ^ (Freedman.aStarPar / 2) ≤
              ‖recLN T (runTilePrefix T st0 initSign A_pass k ω)‖} ≤
          ENNReal.ofReal (Real.exp (-(T.t ^ (-(Freedman.kPar / 10))))) := by
  have hC0 : 0 < C_pre := lt_of_lt_of_le one_pos hC_pre
  obtain ⟨c0, c1, c2, c3, c4, c5, c6, hslot⟩ := single_slot_c_moments_u C_pre hC_pre
  obtain ⟨g8, hgram⟩ := portT_weighted_gram_u C_pre hC_pre
  obtain ⟨gV, gD, gS, gt, gl, hcs⟩ := hcasc
  obtain ⟨_, _, _, _, _, _, _, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, hw0, h10, h20, h40, _, htc, _, hlc, _, _⟩ :=
    hslot P₀
  obtain ⟨hV0, hD0, hS0, hgt, hgl⟩ := (hcs P₀).1
  let K_d := cDriftN P₀ C_pre (c0 (fld P₀)) (c1 (fld P₀)) (c2 (fld P₀)) (gD (fld P₀))
  let K_v := cVarN P₀ C_pre (g8 (fld P₀)) (c2 (fld P₀)) (c3 (fld P₀)) (gV (fld P₀))
  let K_s := cStepN P₀ C_pre (c4 (fld P₀)) (gS (fld P₀))
  obtain ⟨t2, ht2, ht2h, htail⟩ := recLN_tail_of_stepBd (C_tile := C_tile) (K_d := K_d) (K_v := K_v)
    (K_s := K_s) hC_tile (cDriftN_pos P₀ hC0 hw0 h10 h20 hD0) (cVarN_pos P₀ hC0 h20 h40 hV0)
    (cStepN_pos P₀ hS0)
  refine ⟨min t2 (min (c5 (fld P₀)) (gt (fld P₀))), min (c6 (fld P₀)) (gl (fld P₀)),
    lt_min ht2 (lt_min htc hgt), (min_le_left _ _).trans ht2h, lt_min hlc hgl, ?_⟩
  intro P hP _ H s l T st0 initSign hBle hCt hN ht hlam hpre hbr
  let _ : MeasurableSpace (TileOmega P H T) := ⊤
  have hle2 : T.t ≤ t2 := ht.trans (min_le_left _ _)
  have hr3 := ht.trans (min_le_right _ _)
  have hlec : T.t ≤ c5 (fld P₀) := hr3.trans (min_le_left _ _)
  have hleg : T.t ≤ gt (fld P₀) := hr3.trans (min_le_right _ _)
  have hT1 : T.t ≤ 1 := (hle2.trans ht2h).trans (by norm_num)
  obtain ⟨C_ward, C_c1, C_c2, C_c4, C_cmax, t_c, lam_c, ⟨e0, e1, e2, e3, e4, e5, e6⟩,
    q0, q1, q2, q3, _, _, _, _, _, hsl⟩ := hslot P
  obtain ⟨C_8, e8, _, hgr⟩ := hgram P
  obtain ⟨_, hcP⟩ := hcs P
  rw [hP] at e0 e1 e2 e3 e4 e5 e6 e8 hcP
  have hstep : ∀ (k : ℕ) (hk : k < T.numSlots) (ω : TileOmega P H T),
      goodAt T st0 initSign A_pass k ω → StepBd T st0 initSign A_pass k hk ω K_d K_v K_s := by
    intro k hk ω hg
    have hns : (runTilePrefix T st0 initSign A_pass k ω).stopped = false := hg.1
    have hp := hpre k hk ω hg
    have hb := hbr k hk ω hg
    have hsc : SlotC T (runTilePrefix T st0 initSign A_pass k ω) C_pre C_ward C_c1 C_c2 C_c4 C_cmax :=
      fun h1 h2 h3 h4 => hsl hp (hlec.trans_eq e5.symm)
        ((hlam.trans (min_le_left _ _)).trans_eq e6.symm) h1 h2 h3 h4
    have hc := hcP T st0 initSign hBle hCt hN hleg (hlam.trans (min_le_right _ _)) k hk ω hns hp hb
    refine ⟨?_, ?_, ?_⟩
    · have h := dLN_drift_le T st0 initSign A_pass k hk ω hns q0 q1 q2 q3 hT1 hp hb hsc hc
      rwa [cDriftN_fld hP, e0, e1, e2] at h
    · have h := dLN_var_le T st0 initSign A_pass k hk ω hns q2 q3 hT1 hp hb hsc (hgr hp hT1) hc
      rwa [cVarN_fld hP, e8, e2, e3] at h
    · have h := dLN_step_le T st0 initSign A_pass k hk ω hns q3 hT1 hp hb hsc hc
      rwa [cStepN_fld hP, e4] at h
  exact htail T st0 initSign A_pass hCt hN hle2 hstep

/-- **Uniform bound for the whole failure event of a trial** under a fed law. -/
theorem trialFail_prob_of_fld (P₀ : ScaleParams) (B_cap : ℕ) (hB : 100 ≤ B_cap)
    (C_pre A_pass C_tile : ℝ) (hC_pre : 1 ≤ C_pre) (hA_pass : 1 ≤ A_pass) (hC_tile : 1 ≤ C_tile)
    (hGron : scalarCwS C_pre P₀.c_r P₀.C_r P₀.c_A P₀.C_A * (22 + Real.log C_tile) * P₀.w <
      P₀.d_col / 4) (hcasc : CascUnif B_cap C_pre A_pass C_tile) :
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
          Real.exp (-((1 / 2 : ℝ) * T.t ^ (-(Freedman.kPar / 10)))) := by
  classical
  obtain ⟨t1, lam1, ht1, ht1h, hlam1, hnum⟩ :=
    tile_numFailK_prob8_of_fld P₀ B_cap hB C_pre A_pass C_tile hC_pre hA_pass hC_tile hGron
  obtain ⟨t2, lam2, ht2, _, hlam2, htail⟩ :=
    lapN_tail_of_fld P₀ B_cap C_pre A_pass C_tile hC_pre hC_tile hcasc
  obtain ⟨t9, ht9, h9⟩ := absorb_nine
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
      have hns := hg.1
      dsimp only at hns
      rw [hrun] at hns ⊢
      change TilePrestateCondKI P H T ((famOf F (passSet T st0)).pass T) A_pass C_pre _
      rw [hK]
      exact ⟨hpre k hk ω hns, runTilePrefixK_active_sub_passSet T st0 (F.mass T) initSign A_pass ω k⟩)
    (fun k hk ω hg => by
      unfold goodAt at hg
      simp only [hrun] at hg ⊢
      exact hbr k hk ω hg)
  simp only [hrun] at h2
  refine le_trans ?_ (h9 T.t T.t_pos (hr.trans (min_le_right _ _)))
  unfold GapLoc.trialFailM trialFailK
  refine (eventProb_union_le' (tileP T) _ _).trans (add_le_add h1 ?_)
  exact GapACond.tileP_eventProb_le_of_measure_le T _ (Real.exp_pos _).le h2

/-- **Conditional bound for the whole failure event of a trial**, for the original tile law, entering
masses `m` and an admissible history `(R0, v)`. -/
theorem trialFail_cond_prob_of_fld (P₀ : ScaleParams) (B_cap : ℕ) (hB : 100 ≤ B_cap)
    (C_pre A_pass C_tile : ℝ) (hC_pre : 1 ≤ C_pre) (hA_pass : 1 ≤ A_pass) (hC_tile : 1 ≤ C_tile)
    (hGron : scalarCwS C_pre P₀.c_r P₀.C_r P₀.c_A P₀.C_A * (22 + Real.log C_tile) * P₀.w <
      P₀.d_col / 4) (hcasc : CascUnif B_cap C_pre A_pass C_tile) :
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
            (Anderson3D.OrdinaryTile.tileP T).eventProb (Replay.FiniteProductSpace.cylinder R0 v) := by
  obtain ⟨t_star, lam_star, ht0, ht1, hlam0, hmain⟩ :=
    trialFail_prob_of_fld P₀ B_cap hB C_pre A_pass C_tile hC_pre hA_pass hC_tile hGron hcasc
  refine ⟨t_star, lam_star, ht0, ht1, hlam0, ?_⟩
  intro P hP H s l T st0 m initSign R0 v hist hBle hCt hN ht hlam hpre hbr hS
  have hm : (histFeed T st0 R0 m).mass T = m := feedOf_mass T _ m
  have h := @hmain P hP (histFeed T st0 R0 m) H s l T st0 initSign hBle hCt hN ht hlam
    (by rw [hm]; exact hpre) (by rw [hm]; exact hbr) (by rw [hm]; exact hS)
  rw [hm] at h
  exact trialFailM_inter_cylinder_le T st0 R0 v hist m initSign A_pass h

end

end Anderson3D.OrdinaryTile.GapAPass
