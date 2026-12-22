import Anderson3D.GapALTrialFinal
import Anderson3D.GapAPassGRun

/-!
# Part A: the trial bound with all inputs at good prefixes only

`TrialIn`: the hypotheses on one trial. The prestate condition and the broad comparison are asked only
at good prefixes (`GapAL.prefixGood`) of the run over the sites active at entry, together, as
`GapAPre.prestateKS_prefix` gives them.

`NumFailGBound`: the numerical bound for the run `runTilePrefixG`, which also stops when the second
record is large. It is the only hypothesis on the numerical part.

* `trialFail_good_prob`: the bound for `GapLoc.trialFailM` under a fed law.
* `trialFail_good_lt_one`: under the original law `trialFailM` has probability below one (retries).
* `trialFail_good_cond_prob`: the bound on the cylinder of an admissible history.
-/

namespace Anderson3D.OrdinaryTile.GapAPass

open scoped BigOperators ENNReal NNReal Matrix ComplexOrder Matrix.Norms.L2Operator
open Filter MeasureTheory Set Topology
open Anderson3D Anderson3D.StageState Anderson3D.GapAL Anderson3D.GapA Anderson3D.GapAUniform
open Anderson3D.OrdinaryTile.GapACond (HistOK histFeed feedOf_mass trialFailM_inter_cylinder_le)
open AndersonTools

noncomputable section

/-- **Inputs of one trial** with entering state `st0`, masses `m` and signs `σ₀`. -/
structure TrialIn {P : ScaleParams} {H : HorizonConfig P} {s l : ℕ} (T : TileConfig P H s l)
    (st0 : GlobalStageState H.L) (m : Torus3D H.L → ℝ) (σ₀ : Torus3D H.L → Bool)
    (A_pass C_pre : ℝ) : Prop where
  /-- Prestate condition and broad comparison at good prefixes. -/
  pre : ∀ k < T.numSlots, ∀ ω : TileOmega P H T,
    prefixGood T (fun j => runTilePrefixK T (passSet T st0) st0 m σ₀ A_pass j ω) k →
      TilePrestateCondKS P H T (passSet T st0) A_pass C_pre
          (runTilePrefixK T (passSet T st0) st0 m σ₀ A_pass k ω) ∧
        BroadN T C_pre (runTilePrefixK T (passSet T st0) st0 m σ₀ A_pass k ω)
  /-- Weighted defect of the tested rows at entry. -/
  entry : ∀ i ∈ T.Q_test, i ∈ (initTileExecStateM T st0 m σ₀).curSt.activeSet →
    TrialUpdates.weightedDefectS (tilePhysH T (initTileExecStateM T st0 m σ₀))
      (tileDiagU T (initTileExecStateM T st0 m σ₀)) i ≤ C_pre * T.M0

/-- **The numerical bound for the run with the second-record stop**, uniformly in `σ`. -/
def NumFailGBound (P₀ : ScaleParams) (B_cap : ℕ) (C_pre A_pass C_tile : ℝ) : Prop :=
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
        8 * Real.exp (-(T.t ^ (-(Freedman.kPar / 10))))

/-- **Trial bound under a fed law**, all inputs at good prefixes. -/
theorem trialFail_good_prob (P₀ : ScaleParams) (B_cap : ℕ) (hB : 100 ≤ B_cap)
    (C_pre A_pass C_tile : ℝ) (hC_pre : 1 ≤ C_pre) (hA_pass : 1 ≤ A_pass) (hC_tile : 1 ≤ C_tile)
    (hnumG : NumFailGBound P₀ B_cap C_pre A_pass C_tile) :
    ∃ t_star lam_star : ℝ, 0 < t_star ∧ t_star ≤ 1 / 2 ∧ 0 < lam_star ∧
      ∀ (P : ScaleParams), fld P = fld P₀ →
        ∀ [F : GapACond.FeedFam] {H : HorizonConfig P} {s l : ℕ} (T : TileConfig P H s l)
        (st0 : GlobalStageState H.L) (initSign : Torus3D H.L → Bool),
        T.B_cap ≤ B_cap → T.C_tile = C_tile → 1 ≤ T.numSlots →
        T.t ≤ t_star → H.lam ≤ lam_star →
        TrialIn T st0 (F.mass T) initSign A_pass C_pre →
        (tileP T).eventProb (GapLoc.trialFailM T st0 (F.mass T) initSign A_pass) ≤
          Real.exp (-((1 / 2 : ℝ) * T.t ^ (-(Freedman.kPar / 10)))) := by
  classical
  obtain ⟨t1, lam1, ht1, ht1h, hlam1, hnum⟩ := hnumG
  obtain ⟨t2, lam2, ht2, _, hlam2, htail⟩ := lapN_tail_of_fld P₀ B_cap C_pre A_pass C_tile hC_pre
    hC_tile (cascUnif B_cap hB C_pre A_pass C_tile hC_pre hA_pass)
  obtain ⟨t9, ht9, h9⟩ := absorb_nine
  refine ⟨min t1 (min t2 t9), min lam1 lam2, lt_min ht1 (lt_min ht2 ht9),
    (min_le_left _ _).trans ht1h, lt_min hlam1 hlam2, ?_⟩
  intro P hP F H s l T st0 initSign hBle hCt hN ht hlam hin
  let _ : MeasurableSpace (TileOmega P H T) := ⊤
  have hr := ht.trans (min_le_right _ _)
  have hK : (famOf F (passSet T st0)).pass T = passSet T st0 :=
    famOf_pass F T (passSet_sub_K0 T st0)
  have hrun : ∀ k ω, @runTilePrefix (famOf F (passSet T st0)) P H s l T st0 initSign A_pass k ω =
      runTilePrefixK T (passSet T st0) st0 (F.mass T) initSign A_pass k ω := fun k ω => by
    change runTilePrefixK T ((famOf F (passSet T st0)).pass T) st0 (F.mass T) initSign A_pass k ω = _
    rw [hK]
  have h1 := hnum P hP T st0 initSign hBle hCt hN (ht.trans (min_le_left _ _))
    (hlam.trans (min_le_left _ _))
    (fun k hk ω hns => by
      obtain ⟨he, hg⟩ := runTilePrefixG_unstopped T st0 (F.mass T) initSign A_pass ω k hns
      rw [he]; exact (hin.pre k hk ω hg).1) hin.entry
  have h2 := @htail P hP (famOf F (passSet T st0)) H s l T st0 initSign hBle hCt hN
    (hr.trans (min_le_left _ _)) (hlam.trans (min_le_right _ _))
    (fun k hk ω hg => by
      unfold goodAt at hg
      simp only [hrun] at hg ⊢
      change TilePrestateCondKI P H T ((famOf F (passSet T st0)).pass T) A_pass C_pre _
      rw [hK]
      exact ⟨(hin.pre k hk ω hg).1,
        runTilePrefixK_active_sub_passSet T st0 (F.mass T) initSign A_pass ω k⟩)
    (fun k hk ω hg => by
      unfold goodAt at hg
      simp only [hrun] at hg ⊢
      exact (hin.pre k hk ω hg).2)
  simp only [hrun] at h2
  refine le_trans ?_ (h9 T.t T.t_pos (hr.trans (min_le_right _ _)))
  have hsub : GapLoc.trialFailM T st0 (F.mass T) initSign A_pass ⊆ _ :=
    trialFailK_subset T (passSet T st0) st0 (F.mass T) initSign A_pass
  refine ((tileP T).eventProb_mono hsub).trans ((eventProb_union_le' (tileP T) _ _).trans
    (add_le_add h1 ?_))
  unfold lnFailK
  exact GapACond.tileP_eventProb_le_of_measure_le T _ (Real.exp_pos _).le h2

/-- **Trial bound on the cylinder of an admissible history**, for the original tile law. -/
theorem trialFail_good_cond_prob (P₀ : ScaleParams) (B_cap : ℕ) (hB : 100 ≤ B_cap)
    (C_pre A_pass C_tile : ℝ) (hC_pre : 1 ≤ C_pre) (hA_pass : 1 ≤ A_pass) (hC_tile : 1 ≤ C_tile)
    (hnumG : NumFailGBound P₀ B_cap C_pre A_pass C_tile) :
    ∃ t_star lam_star : ℝ, 0 < t_star ∧ t_star ≤ 1 / 2 ∧ 0 < lam_star ∧
      ∀ (P : ScaleParams), fld P = fld P₀ →
        ∀ {H : HorizonConfig P} {s l : ℕ} (T : TileConfig P H s l)
        (st0 : GlobalStageState H.L) (m : Torus3D H.L → ℝ) (initSign : Torus3D H.L → Bool)
        (R0 : Finset (TileCoord H.L T.numSlots T.U_phys (H.m - s))) (v : TileOmega P H T),
        HistOK T st0 R0 v →
        T.B_cap ≤ B_cap → T.C_tile = C_tile → 1 ≤ T.numSlots →
        T.t ≤ t_star → H.lam ≤ lam_star → TrialIn T st0 m initSign A_pass C_pre →
        (Anderson3D.OrdinaryTile.tileP T).eventProb
            (GapLoc.trialFailM T st0 m initSign A_pass ∩ Replay.FiniteProductSpace.cylinder R0 v) ≤
          Real.exp (-((1 / 2 : ℝ) * T.t ^ (-(Freedman.kPar / 10)))) *
            (Anderson3D.OrdinaryTile.tileP T).eventProb (Replay.FiniteProductSpace.cylinder R0 v) := by
  obtain ⟨t_star, lam_star, ht0, ht1, hlam0, hmain⟩ :=
    trialFail_good_prob P₀ B_cap hB C_pre A_pass C_tile hC_pre hA_pass hC_tile hnumG
  refine ⟨t_star, lam_star, ht0, ht1, hlam0, ?_⟩
  intro P hP H s l T st0 m initSign R0 v hist hBle hCt hN ht hlam hin
  have hm : (histFeed T st0 R0 m).mass T = m := feedOf_mass T _ m
  have h := @hmain P hP (histFeed T st0 R0 m) H s l T st0 initSign hBle hCt hN ht hlam
    (by rw [hm]; exact hin)
  rw [hm] at h
  exact trialFailM_inter_cylinder_le T st0 R0 v hist m initSign A_pass h

/-- **A trial fails with probability below one** under the original tile law. -/
theorem trialFail_good_lt_one (P₀ : ScaleParams) (B_cap : ℕ) (hB : 100 ≤ B_cap)
    (C_pre A_pass C_tile : ℝ) (hC_pre : 1 ≤ C_pre) (hA_pass : 1 ≤ A_pass) (hC_tile : 1 ≤ C_tile)
    (hnumG : NumFailGBound P₀ B_cap C_pre A_pass C_tile) :
    ∃ t_star lam_star : ℝ, 0 < t_star ∧ t_star ≤ 1 / 2 ∧ 0 < lam_star ∧
      ∀ (P : ScaleParams), fld P = fld P₀ →
        ∀ {H : HorizonConfig P} {s l : ℕ} (T : TileConfig P H s l)
        (st0 : GlobalStageState H.L) (m : Torus3D H.L → ℝ) (initSign : Torus3D H.L → Bool),
        T.B_cap ≤ B_cap → T.C_tile = C_tile → 1 ≤ T.numSlots →
        T.t ≤ t_star → H.lam ≤ lam_star → TrialIn T st0 m initSign A_pass C_pre →
        (Anderson3D.OrdinaryTile.tileP T).eventProb (GapLoc.trialFailM T st0 m initSign A_pass) < 1 := by
  classical
  obtain ⟨t_star, lam_star, ht0, ht1, hlam0, hmain⟩ :=
    trialFail_good_cond_prob P₀ B_cap hB C_pre A_pass C_tile hC_pre hA_pass hC_tile hnumG
  refine ⟨t_star, lam_star, ht0, ht1, hlam0, ?_⟩
  intro P hP H s l T st0 m initSign hBle hCt hN ht hlam hin
  let Q := Anderson3D.OrdinaryTile.tileP T
  have hne : (Finset.univ : Finset (TileOmega P H T)).Nonempty := by
    by_contra h
    have h1 : ∑ ω : TileOmega P H T, Q.prob ω = 1 := Q.sum_prob_eq_one
    rw [Finset.not_nonempty_iff_eq_empty.mp h, Finset.sum_empty] at h1
    exact zero_ne_one h1
  obtain ⟨v, -⟩ := hne
  have hcyl : Replay.FiniteProductSpace.cylinder
      (∅ : Finset (TileCoord H.L T.numSlots T.U_phys (H.m - s))) v = Finset.univ := by
    ext ω; simp [Replay.FiniteProductSpace.cylinder]
  have h := hmain P hP T st0 m initSign ∅ v ⟨fun _ => Finset.notMem_empty _,
    fun _ _ hx => absurd hx (Finset.notMem_empty _)⟩ hBle hCt hN ht hlam hin
  rw [hcyl, Finset.inter_univ, show (Anderson3D.OrdinaryTile.tileP T).eventProb Finset.univ = 1 from
    Q.sum_prob_eq_one, mul_one] at h
  have hp := Real.rpow_pos_of_pos T.t_pos (-(Freedman.kPar / 10))
  exact h.trans_lt ((Real.exp_lt_exp.mpr (by linarith)).trans_eq Real.exp_zero)

end

end Anderson3D.OrdinaryTile.GapAPass
