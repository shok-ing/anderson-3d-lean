import Anderson3D.GapALTrialGood
import Anderson3D.GapCGlueOrd
import Anderson3D.GapAExec2StoredRun

/-!
# Part A: the trial bound in the forms used by the schedule and by the sweep contract

* `trialFailBound_of_inputs`: `GapCGlue.TrialFailBound` with the bound
  `exp(-c * clock (s+1) ^ (-γ))` of the sweep contract, from `TrialIn` at the first trial of every tile
  of the exact run.
* `retry_of_inputs`: the clause `retry` of `GapA.Exec.StoredIn`, from `TrialIn` at the retry of every
  rejected tile.

The thresholds are chosen before `P` (for a fixed field record), the horizon and the schedule.
-/

namespace Anderson3D.OrdinaryTile.GapAPass

open Anderson3D Anderson3D.StageState Anderson3D.Multiscale
open Anderson3D.GapA Anderson3D.GapA.Exec Anderson3D.GapA.Sched Anderson3D.GapLoc Anderson3D.GapCGlue
open Anderson3D.GapAUniform
open Anderson3D.OrdinaryTile.GapACond (histFeed feedOf_mass)
open AndersonTools

noncomputable section

/-- The tile bound at clock `t` is below the contract bound at clock `q t`. -/
lemma contract_exp_le {t q c γ : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) (hq : 0 < q) (hq1 : q ≤ 1)
    (hc : c ≤ q / 2) (hγ : γ ≤ Freedman.kPar / 10) :
    Real.exp (-((1 / 2 : ℝ) * t ^ (-(Freedman.kPar / 10)))) ≤ Real.exp (-c * (q * t) ^ (-γ)) := by
  have hk : Freedman.kPar / 10 ≤ 1 := by
    unfold Freedman.kPar Freedman.aStarPar Freedman.sPar; norm_num
  have h1 : t ^ (-γ) ≤ t ^ (-(Freedman.kPar / 10)) :=
    Real.rpow_le_rpow_of_exponent_ge ht ht1 (by linarith)
  have h2 : q ^ (-γ) ≤ q⁻¹ := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_ge hq hq1 (by linarith)
  have h3 : c * q ^ (-γ) ≤ 1 / 2 := by
    refine (mul_le_mul hc h2 (Real.rpow_nonneg hq.le _) (by positivity)).trans_eq ?_
    field_simp
  refine Real.exp_le_exp.mpr ?_
  rw [Real.mul_rpow hq.le ht.le]
  have h4 := mul_le_mul h3 h1 (Real.rpow_nonneg ht.le _) (by norm_num)
  linarith

/-- **`TrialFailBound` with the bound of the sweep contract.** -/
theorem trialFailBound_of_inputs (P₀ : ScaleParams) (B : ℕ) (hB : 100 ≤ B) (C_pre A_pass : ℝ)
    (hC_pre : 1 ≤ C_pre) (hA_pass : 1 ≤ A_pass)
    (hnumG : NumFailGBound P₀ B C_pre A_pass (schedC B)) :
    ∃ t_star lam_star : ℝ, 0 < t_star ∧ t_star ≤ 1 / 2 ∧ 0 < lam_star ∧
      ∀ (P : ScaleParams), fld P = fld P₀ → ∀ {H : HorizonConfig P}
        {PrivCoord : Type} [Fintype PrivCoord] [DecidableEq PrivCoord]
        {PrivVal : PrivCoord → Type} [∀ c, Fintype (PrivVal c)] [∀ c, DecidableEq (PrivVal c)]
        {P_priv : Replay.FiniteProductSpace PrivCoord PrivVal} {I : SchedInp P H}
        {pSite : PrivCoord → Torus3D H.L} {F : SeedFam P_priv I pSite}
        {signOf : GlobalStageState H.L → Torus3D H.L → Bool}
        (D : RunLoc fun s : Fin H.m => sched F A_pass signOf s) (e1 e2 : ResetFun H)
        (S0 : ℝ → GlobalStageState H.L) (bad : FullOmega H.L H.m PrivCoord PrivVal → Finset ℝ)
        {c γ : ℝ}, I.B = B → H.clock 0 ≤ t_star → H.lam ≤ lam_star →
        c ≤ P.q / 2 → γ ≤ Freedman.kPar / 10 →
        (∀ ω (s : Fin H.m), ∀ E ∈ Set.Ioo P.u P.v, E ∉ bad ω →
          ∀ j (hj : j < (sched F A_pass signOf s).order.length),
            let acc := runAcc F A_pass signOf D P.u P.v e1 e2 (S0 E) E s j ω
            TrialIn ((sched F A_pass signOf s).cfg (sched F A_pass signOf s).order[j]) acc.st acc.mass
              (signOf acc.st) A_pass C_pre) →
        TrialFailBound D e1 e2 S0 bad fun s => Real.exp (-c * (H.clock (s.val + 1)) ^ (-γ)) := by
  obtain ⟨t_star, lam_star, ht0, ht1, hlam0, hmain⟩ :=
    trialFail_good_prob P₀ B hB C_pre A_pass (schedC B) hC_pre hA_pass (one_le_schedC B) hnumG
  refine ⟨t_star, lam_star, ht0, ht1, hlam0, ?_⟩
  intro P hP H PrivCoord _ _ PrivVal _ _ P_priv I pSite F signOf D e1 e2 S0 bad c γ hIB hcl hlam hc hγ hin ω s E hE hb j hj
  subst hIB
  intro acc
  have hcon := sched_consts F A_pass signOf s (sched F A_pass signOf s).order[j]
  have hle : H.clock s.val ≤ t_star := (GapC.clock_le_zero H s).trans hcl
  let T := (sched F A_pass signOf s).cfg (sched F A_pass signOf s).order[j]
  let R0 := histR0 F A_pass signOf s (runRd F A_pass signOf D P.u P.v e1 e2 (S0 E) E s j ω)
    (sched F A_pass signOf s).order[j]
  have hm : (histFeed T acc.st R0 acc.mass).mass T = acc.mass := feedOf_mass T _ acc.mass
  have h := @hmain P hP (histFeed T acc.st R0 acc.mass) H _ _ T acc.st (signOf acc.st) hcon.1.le
    hcon.2.2.1 hcon.2.2.2.2.2.1 hle hlam (by rw [hm]; exact hin ω s E hE hb j hj)
  rw [hm] at h
  refine h.trans ?_
  change _ ≤ Real.exp (-c * (H.clock (s.val + 1)) ^ (-γ))
  rw [H.clock_succ s.val]
  exact contract_exp_le (H.clock_pos s.val) (hle.trans (ht1.trans (by norm_num)))
    P.hq0 P.hq_lt1.le hc hγ

/-- **The clause `retry` of `StoredIn`**, for any exceptional set of energies. -/
theorem retry_of_inputs (P₀ : ScaleParams) (B : ℕ) (hB : 100 ≤ B) (C_pre A_pass : ℝ)
    (hC_pre : 1 ≤ C_pre) (hA_pass : 1 ≤ A_pass)
    (hnumG : NumFailGBound P₀ B C_pre A_pass (schedC B)) :
    ∃ t_star lam_star : ℝ, 0 < t_star ∧ t_star ≤ 1 / 2 ∧ 0 < lam_star ∧
      ∀ (P : ScaleParams), fld P = fld P₀ → ∀ {H : HorizonConfig P}
        {PrivCoord : Type} [Fintype PrivCoord] [DecidableEq PrivCoord]
        {PrivVal : PrivCoord → Type} [∀ c, Fintype (PrivVal c)] [∀ c, DecidableEq (PrivVal c)]
        {P_priv : Replay.FiniteProductSpace PrivCoord PrivVal} {I : SchedInp P H}
        {pSite : PrivCoord → Torus3D H.L} {F : SeedFam P_priv I pSite}
        (RL : RunLoc fun s : Fin H.m => sched F A_pass stageSign s)
        (ω : FullOmega H.L H.m PrivCoord PrivVal) (s : Fin H.m) (st_in : ℝ → GlobalStageState H.L)
        (cuts : Set ℝ), I.B = B → H.clock 0 ≤ t_star → H.lam ≤ lam_star →
        (∀ E ∈ Set.Ioo P.u P.v, E ∉ cuts →
          let sc := sched F A_pass stageSign s
          let d := sweepDec (RL.sweep s) P.u P.v ω (runPair RL P.u P.v ω s.val) E
          ∀ j (hj : j < sc.order.length), (d sc.order[j]).accept = false →
            TrialIn (sc.retryCfg sc.order[j]) (rollbackM sc (prefixAccM sc ω d (st_in E) j) sc.order[j])
              (prefixAccM sc ω d (st_in E) j).mass
              (sc.signOf (rollbackM sc (prefixAccM sc ω d (st_in E) j) sc.order[j])) A_pass C_pre) →
        ∀ E ∈ Set.Ioo P.u P.v, E ∉ cuts →
          let sc := sched F A_pass stageSign s
          let d := sweepDec (RL.sweep s) P.u P.v ω (runPair RL P.u P.v ω s.val) E
          ∀ j (hj : j < sc.order.length), (d sc.order[j]).accept = false →
            (OrdinaryTile.tileP (sc.retryCfg sc.order[j])).eventProb
              (trialFailM (sc.retryCfg sc.order[j])
                (rollbackM sc (prefixAccM sc ω d (st_in E) j) sc.order[j])
                (prefixAccM sc ω d (st_in E) j).mass
                (sc.signOf (rollbackM sc (prefixAccM sc ω d (st_in E) j) sc.order[j])) sc.A_pass) < 1 := by
  obtain ⟨t_star, lam_star, ht0, ht1, hlam0, hmain⟩ :=
    trialFail_good_lt_one P₀ B hB C_pre A_pass (schedC B) hC_pre hA_pass (one_le_schedC B) hnumG
  refine ⟨t_star, lam_star, ht0, ht1, hlam0, ?_⟩
  intro P hP H PrivCoord _ _ PrivVal _ _ P_priv I pSite F RL ω s st_in cuts hIB hcl hlam hin E hE hn sc d j hj hacc
  subst hIB
  have hcon := sched_consts F A_pass stageSign s sc.order[j]
  exact hmain P hP (sc.retryCfg sc.order[j]) _ _ _ hcon.2.1.le hcon.2.2.2.1 hcon.2.2.2.2.2.2
    ((GapC.clock_le_zero H s).trans hcl) hlam (hin E hE hn j hj hacc)

end

end Anderson3D.OrdinaryTile.GapAPass
