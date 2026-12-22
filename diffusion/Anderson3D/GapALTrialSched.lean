import Anderson3D.GapALTrialEnd
import Anderson3D.GapCGlueData

/-!
# Part A: the trial bounds for the concrete schedule

* `trialFail_prob`, `trialFail_cond_prob`, `trialFail_lt_one`: the bounds of `GapALTrialGood` with the
  numerical part supplied by `numFailGBound`.
* `FirstTrials`, `RetryTrials`: `TrialIn` at the first trial of every tile of the exact run, and at the
  retry of every rejected tile. These are the only inputs.
* `sched_trial_bounds`: one threshold for `σ`, chosen before `σ`, the horizon, the private space and the
  schedule, below which `FirstTrials` gives `TrialFailBound` for `schedRunLoc`, in the form asked by
  `schedOrdData` and `schedFailData`, and `RetryTrials` gives the retry clause of `StoredIn` for
  `storedExec`.
* `sweepConst_ok`: `c_fail = 3/8`, `γ_fail = k/10` satisfy the conditions on the constants.
* `ordNumFail_ball_le`: the failure events of one stage, summed over all sites of a ball of radius
  `clock (s+1) ^ (-11)`, after the count of the replay cells.
-/

namespace Anderson3D.OrdinaryTile.GapAPass

open scoped BigOperators
open Anderson3D Anderson3D.StageState Anderson3D.Multiscale
open Anderson3D.GapA Anderson3D.GapA.Exec Anderson3D.GapA.Sched Anderson3D.GapLoc Anderson3D.GapCGlue
open Anderson3D.GapAUniform Anderson3D.FullAssemblyRepaired3 Anderson3D.Stage0Discharge
open Anderson3D.OrdinaryTile.GapACond (HistOK)
open AndersonTools

noncomputable section

/-! ## 1. One trial -/

/-- **Trial bound under a fed law.** -/
theorem trialFail_prob (P₀ : ScaleParams) (B_cap : ℕ) (hB : 100 ≤ B_cap)
    (C_pre A_pass C_tile : ℝ) (hC_pre : 1 ≤ C_pre) (hA_pass : 1 ≤ A_pass) (hC_tile : 1 ≤ C_tile)
    (hGron : scalarCwS C_pre P₀.c_r P₀.C_r P₀.c_A P₀.C_A * (22 + Real.log C_tile) * P₀.w <
      P₀.d_col / 4) :
    ∃ t_star lam_star : ℝ, 0 < t_star ∧ t_star ≤ 1 / 2 ∧ 0 < lam_star ∧
      ∀ (P : ScaleParams), fld P = fld P₀ →
        ∀ [F : GapACond.FeedFam] {H : HorizonConfig P} {s l : ℕ} (T : TileConfig P H s l)
        (st0 : GlobalStageState H.L) (initSign : Torus3D H.L → Bool),
        T.B_cap ≤ B_cap → T.C_tile = C_tile → 1 ≤ T.numSlots →
        T.t ≤ t_star → H.lam ≤ lam_star →
        TrialIn T st0 (F.mass T) initSign A_pass C_pre →
        (tileP T).eventProb (GapLoc.trialFailM T st0 (F.mass T) initSign A_pass) ≤
          Real.exp (-((1 / 2 : ℝ) * T.t ^ (-(Freedman.kPar / 10)))) :=
  trialFail_good_prob P₀ B_cap hB C_pre A_pass C_tile hC_pre hA_pass hC_tile
    (numFailGBound P₀ B_cap hB C_pre A_pass C_tile hC_pre hA_pass hC_tile hGron)

/-- **Trial bound on the cylinder of an admissible history**, for the original tile law. -/
theorem trialFail_cond_prob (P₀ : ScaleParams) (B_cap : ℕ) (hB : 100 ≤ B_cap)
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
        T.t ≤ t_star → H.lam ≤ lam_star → TrialIn T st0 m initSign A_pass C_pre →
        (Anderson3D.OrdinaryTile.tileP T).eventProb
            (GapLoc.trialFailM T st0 m initSign A_pass ∩ Replay.FiniteProductSpace.cylinder R0 v) ≤
          Real.exp (-((1 / 2 : ℝ) * T.t ^ (-(Freedman.kPar / 10)))) *
            (Anderson3D.OrdinaryTile.tileP T).eventProb (Replay.FiniteProductSpace.cylinder R0 v) :=
  trialFail_good_cond_prob P₀ B_cap hB C_pre A_pass C_tile hC_pre hA_pass hC_tile
    (numFailGBound P₀ B_cap hB C_pre A_pass C_tile hC_pre hA_pass hC_tile hGron)

/-- **A trial fails with probability below one** under the original tile law. -/
theorem trialFail_lt_one (P₀ : ScaleParams) (B_cap : ℕ) (hB : 100 ≤ B_cap)
    (C_pre A_pass C_tile : ℝ) (hC_pre : 1 ≤ C_pre) (hA_pass : 1 ≤ A_pass) (hC_tile : 1 ≤ C_tile)
    (hGron : scalarCwS C_pre P₀.c_r P₀.C_r P₀.c_A P₀.C_A * (22 + Real.log C_tile) * P₀.w <
      P₀.d_col / 4) :
    ∃ t_star lam_star : ℝ, 0 < t_star ∧ t_star ≤ 1 / 2 ∧ 0 < lam_star ∧
      ∀ (P : ScaleParams), fld P = fld P₀ →
        ∀ {H : HorizonConfig P} {s l : ℕ} (T : TileConfig P H s l)
        (st0 : GlobalStageState H.L) (m : Torus3D H.L → ℝ) (initSign : Torus3D H.L → Bool),
        T.B_cap ≤ B_cap → T.C_tile = C_tile → 1 ≤ T.numSlots →
        T.t ≤ t_star → H.lam ≤ lam_star → TrialIn T st0 m initSign A_pass C_pre →
        (Anderson3D.OrdinaryTile.tileP T).eventProb (GapLoc.trialFailM T st0 m initSign A_pass) < 1 :=
  trialFail_good_lt_one P₀ B_cap hB C_pre A_pass C_tile hC_pre hA_pass hC_tile
    (numFailGBound P₀ B_cap hB C_pre A_pass C_tile hC_pre hA_pass hC_tile hGron)

/-! ## 2. The inputs -/

section Sched

variable {P : ScaleParams} {H : HorizonConfig P}
  {PrivCoord : Type} [Fintype PrivCoord] [DecidableEq PrivCoord]
  {PrivVal : PrivCoord → Type} [∀ c, Fintype (PrivVal c)] [∀ c, DecidableEq (PrivVal c)]
  {P_priv : Replay.FiniteProductSpace PrivCoord PrivVal}
  {I : SchedInp P H} {pSite : PrivCoord → Torus3D H.L} {F : SeedFam P_priv I pSite} {A_pass : ℝ}

/-- **Input 1**: `TrialIn` at the first trial of every tile of the exact run, off `bad`. -/
def FirstTrials {signOf : GlobalStageState H.L → Torus3D H.L → Bool}
    (D : RunLoc fun s : Fin H.m => sched F A_pass signOf s) (e1 e2 : ResetFun H)
    (S0 : ℝ → GlobalStageState H.L) (bad : FullOmega H.L H.m PrivCoord PrivVal → Finset ℝ)
    (C_pre : ℝ) : Prop :=
  ∀ ω (s : Fin H.m), ∀ E ∈ Set.Ioo P.u P.v, E ∉ bad ω →
    ∀ j (hj : j < (sched F A_pass signOf s).order.length),
      let acc := runAcc F A_pass signOf D P.u P.v e1 e2 (S0 E) E s j ω
      TrialIn ((sched F A_pass signOf s).cfg (sched F A_pass signOf s).order[j]) acc.st acc.mass
        (signOf acc.st) A_pass C_pre

/-- **Input 2**: `TrialIn` at the retry of every tile rejected in stage `s` of the stored run, off
the new cuts. -/
def RetryTrials (RL : RunLoc fun s : Fin H.m => sched F A_pass stageSign s) (rad : Fin H.m → ℝ)
    (ω : FullOmega H.L H.m PrivCoord PrivVal) (s : Fin H.m) (st_in : ℝ → GlobalStageState H.L)
    (prevCuts : Finset ℝ) (C_pre : ℝ) : Prop :=
  let D := storedExec RL rad
  let sc := sched F A_pass stageSign s
  ∀ E ∈ Set.Ioo P.u P.v, E ∉ (execCutsM D ω s st_in prevCuts : Set ℝ) →
    ∀ j (hj : j < sc.order.length), (D.dec ω s st_in E sc.order[j]).accept = false →
      TrialIn (sc.retryCfg sc.order[j])
        (rollbackM sc (prefixAccM sc ω (D.dec ω s st_in E) (st_in E) j) sc.order[j])
        (prefixAccM sc ω (D.dec ω s st_in E) (st_in E) j).mass
        (sc.signOf (rollbackM sc (prefixAccM sc ω (D.dec ω s st_in E) (st_in E) j) sc.order[j]))
        A_pass C_pre

end Sched

/-! ## 3. The two results for the concrete schedule -/

/-- **The trial bounds for the concrete schedule.** -/
theorem sched_trial_bounds (P₀ : ScaleParams) (B : ℕ) (hB : 100 ≤ B) (C_pre A_pass : ℝ)
    (hC_pre : 1 ≤ C_pre) (hA_pass : 1 ≤ A_pass)
    (hGron : scalarCwS C_pre P₀.c_r P₀.C_r P₀.c_A P₀.C_A * (22 + Real.log (schedC B)) * P₀.w <
      P₀.d_col / 4) :
    ∃ σ_tr : ℝ, 0 < σ_tr ∧ ∀ (P : ScaleParams), fld P = fld P₀ → P.σ ≤ σ_tr →
      ∀ {H : HorizonConfig P} {PrivCoord : Type} [Fintype PrivCoord] [DecidableEq PrivCoord]
        {PrivVal : PrivCoord → Type} [∀ c, Fintype (PrivVal c)] [∀ c, DecidableEq (PrivVal c)]
        {P_priv : Replay.FiniteProductSpace PrivCoord PrivVal}
        {I : SchedInp P H} {pSite : PrivCoord → Torus3D H.L} (F : SeedFam P_priv I pSite), I.B = B →
      (∀ (K : SweepConsts) (B0 : ℕ) (Cc : ℝ) (T : StoredData I) (S0 : Stage0StartData P H)
          (e1 e2 : ResetFun H) (st0 : ℝ → GlobalStageState H.L)
          (bad : FullOmega H.L H.m PrivCoord PrivVal → Finset ℝ),
        K.c_fail ≤ P.q / 2 → K.γ_fail ≤ Freedman.kPar / 10 →
        FirstTrials (schedRunLoc F A_pass B0 Cc T S0) e1 e2 st0 bad C_pre →
        TrialFailBound (schedRunLoc F A_pass B0 Cc T S0) e1 e2 st0 bad
          fun s => Real.exp (-K.c_fail * (H.clock (s.val + 1)) ^ (-K.γ_fail))) ∧
      (∀ (RL : RunLoc fun s : Fin H.m => sched F A_pass stageSign s) (rad : Fin H.m → ℝ)
          (ω : FullOmega H.L H.m PrivCoord PrivVal) (s : Fin H.m) (st_in : ℝ → GlobalStageState H.L)
          (prevCuts : Finset ℝ), RetryTrials RL rad ω s st_in prevCuts C_pre →
        let D := storedExec RL rad
        let sc := sched F A_pass stageSign s
        ∀ E ∈ Set.Ioo P.u P.v, E ∉ (execCutsM D ω s st_in prevCuts : Set ℝ) →
          ∀ j (hj : j < sc.order.length), (D.dec ω s st_in E sc.order[j]).accept = false →
            (OrdinaryTile.tileP (sc.retryCfg sc.order[j])).eventProb
              (trialFailM (sc.retryCfg sc.order[j])
                (rollbackM sc (prefixAccM sc ω (D.dec ω s st_in E) (st_in E) j) sc.order[j])
                (prefixAccM sc ω (D.dec ω s st_in E) (st_in E) j).mass
                (sc.signOf (rollbackM sc (prefixAccM sc ω (D.dec ω s st_in E) (st_in E) j)
                  sc.order[j])) sc.A_pass) < 1) := by
  obtain ⟨t1, l1, ht1, -, hl1, h1⟩ := trialFailBound_sched P₀ B hB C_pre A_pass hC_pre hA_pass hGron
  obtain ⟨t2, l2, ht2, -, hl2, h2⟩ := retry_sched P₀ B hB C_pre A_pass hC_pre hA_pass hGron
  have hτ : 0 < min t1 t2 := lt_min ht1 ht2
  refine ⟨min (Real.sqrt (min t1 t2) / 2) (min l1 l2 / 2),
    lt_min (half_pos (Real.sqrt_pos.mpr hτ)) (half_pos (lt_min hl1 hl2)), ?_⟩
  intro P hP hσ H PrivCoord _ _ PrivVal _ _ P_priv I pSite F hIB
  have hcl : H.clock 0 ≤ min t1 t2 := GapC.clock_zero_le_of_sigma H hτ.le (hσ.trans (min_le_left _ _))
  have hlam : H.lam ≤ min l1 l2 := by
    have h3 := H.lam_le_two_sigma
    have h4 := hσ.trans (min_le_right _ _)
    linarith
  refine ⟨fun K B0 Cc T S0 e1 e2 st0 bad hc hγ hin => ?_, fun RL rad ω s st_in prevCuts hin => ?_⟩
  · exact h1 P hP (schedRunLoc F A_pass B0 Cc T S0) e1 e2 st0 bad hIB (hcl.trans (min_le_left _ _))
      (hlam.trans (min_le_left _ _)) hc hγ hin
  · exact h2 P hP RL ω s st_in _ hIB (hcl.trans (min_le_right _ _)) (hlam.trans (min_le_right _ _)) hin

/-! ## 4. The constants and the count -/

/-- `c_fail = 3/8` and `γ_fail = k/10` are admissible for every `P`, and `γ_fail` is positive. -/
theorem sweepConst_ok (P : ScaleParams) :
    (3 / 8 : ℝ) ≤ P.q / 2 ∧ 0 < Freedman.kPar / 10 := by
  refine ⟨by linarith [P.hq_lo], ?_⟩
  unfold Freedman.kPar Freedman.aStarPar Freedman.sPar; norm_num

/-- **The failure events of one stage over a ball of radius `clock (s+1) ^ (-11)`**, for any constants
`c_fail, γ_fail > 0`; the clock threshold depends on `q`, `Nc` and the sweep constants only. -/
theorem ordNumFail_ball_le (q : ℝ) (Nc : ℕ) (K : SweepConsts) :
    ∃ t₀ : ℝ, 0 < t₀ ∧ ∀ (P : ScaleParams) (H : HorizonConfig P), P.q = q → P.Nc = Nc →
      H.clock 0 ≤ t₀ → ∀ {PrivCoord : Type} [Fintype PrivCoord] [DecidableEq PrivCoord]
        {PrivVal : PrivCoord → Type} [∀ c, Fintype (PrivVal c)] [∀ c, DecidableEq (PrivVal c)]
        {P_priv : Replay.FiniteProductSpace PrivCoord PrivVal} {privSite : PrivCoord → Torus3D H.L}
        (G : SweepDagData P H P_priv privSite K) (s : Fin H.m) (x : Torus3D H.L),
        ∑ y ∈ Finset.univ.filter (fun y : Torus3D H.L =>
            (ResetGeom.torusL1Dist H.L x y : ℝ) ≤ (H.clock (s.val + 1)) ^ (-11 : ℝ)),
          (fullProductSpace H.L P.q P.hq0 P.hq_lt1 H.m PrivCoord PrivVal P_priv).eventProb
            (G.ordNumFail s y) ≤
          Real.exp (-(K.c_fail / 4) * (H.clock (s.val + 1)) ^ (-K.γ_fail)) := by
  have hc := K.hc_pos
  obtain ⟨t1, ht1, -, h1⟩ := poly_log_mul_exp_neg_rpow_le (C_pre := 27) (p_pow := 33)
    (c_e := K.c_fail / 2) (c_t := K.c_fail / 4) (γ := K.γ_fail) (by norm_num) (by norm_num)
    (by linarith) K.hγ_pos
  let Cq : ℝ := (1 + 1 / |Real.log q|) * ((K.C_heat_cut + 37) + ((Nc : ℝ) + 2) * (K.C_ord_cut + 37))
  refine ⟨min t1 (Real.exp (-(Cq / ((K.c_fail / 2) * (min 1 (K.γ_fail / 4)) ^ 4)))),
    lt_min ht1 (Real.exp_pos _), ?_⟩
  intro P H hq hNc hcl PrivCoord _ _ PrivVal _ _ P_priv privSite G s x
  subst hq hNc
  have hle := (GapC.clock_le_zero H (s.val + 1)).trans hcl
  have htp : 0 < H.clock (s.val + 1) := H.clock_pos _
  have ht1' : H.clock (s.val + 1) ≤ 1 := H.clock_le_one _
  have hone : ∀ y, (fullProductSpace H.L P.q P.hq0 P.hq_lt1 H.m PrivCoord PrivVal P_priv).eventProb
      (G.ordNumFail s y) ≤
      Real.exp (-(K.c_fail / 2) * H.clock (s.val + 1) ^ (-K.γ_fail)) := fun y => by
    obtain ⟨α, _, A, C, Fail, hcnt, hf, hcov⟩ := G.ordNumFail_cyl s y
    exact stageReplayDAG_simultaneous_numFail_bound P H _ G.dagBound G.hdagBound_pos K.hCord_nn
      K.hCheat_nn hc K.hγ_pos G.hdagBound_ord G.hdagBound_heat G.dagCuts G.hdag_step
      (.prelimReset s y) le_rfl A C Fail (G.ordNumFail s y) hcnt hf hcov (hle.trans (min_le_right _ _))
  have h1t := h1 _ htp (hle.trans (min_le_left _ _))
  generalize H.clock (s.val + 1) = t at *
  have hge : (1 : ℝ) ≤ t ^ (-11 : ℝ) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos htp ht1' (by norm_num)
  have hcard : ((Finset.univ.filter fun y : Torus3D H.L =>
      (ResetGeom.torusL1Dist H.L x y : ℝ) ≤ t ^ (-11 : ℝ)).card : ℝ) ≤ 27 * t ^ (-33 : ℝ) := by
    have hsub : (Finset.univ.filter fun y : Torus3D H.L =>
        (ResetGeom.torusL1Dist H.L x y : ℝ) ≤ t ^ (-11 : ℝ)) ⊆
        Finset.univ.filter fun y => ResetGeom.torusL1Dist H.L x y ≤ Nat.floor (t ^ (-11 : ℝ)) :=
      fun y hy => Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.le_floor (Finset.mem_filter.mp hy).2⟩
    have h2 : ((Finset.univ.filter fun y : Torus3D H.L =>
        (ResetGeom.torusL1Dist H.L x y : ℝ) ≤ t ^ (-11 : ℝ)).card : ℝ) ≤
        (2 * (Nat.floor (t ^ (-11 : ℝ)) : ℝ) + 1) ^ 3 := by
      exact_mod_cast (Finset.card_le_card hsub).trans (ResetGeom.card_torus_l1_ball_le x _)
    have h3 : (Nat.floor (t ^ (-11 : ℝ)) : ℝ) ≤ t ^ (-11 : ℝ) := Nat.floor_le (by positivity)
    refine h2.trans ((pow_le_pow_left₀ (by positivity)
      (by linarith : 2 * (Nat.floor (t ^ (-11 : ℝ)) : ℝ) + 1 ≤ 3 * t ^ (-11 : ℝ)) 3).trans_eq ?_)
    rw [mul_pow, ← Real.rpow_natCast (t ^ (-11 : ℝ)) 3, ← Real.rpow_mul htp.le]; norm_num
  have hz : 0 ≤ Replay.logClock t := Real.log_nonneg ((one_le_div htp).mpr ht1')
  have hE := Real.exp_pos (-(K.c_fail / 2) * t ^ (-K.γ_fail))
  refine (Finset.sum_le_sum fun y _ => hone y).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right hcard hE.le).trans (le_trans ?_ h1t)
  refine mul_le_mul_of_nonneg_right ?_ hE.le
  have h5 : 0 ≤ 27 * t ^ (-33 : ℝ) := by positivity
  nlinarith

end

end Anderson3D.OrdinaryTile.GapAPass
