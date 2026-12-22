import Anderson3D.GapALTrialSched
import Anderson3D.GapTransInd

/-!
# Part A: the retry bound at one position

`retryBound_at`: `GapTrans.RetryBound` at the position `j` of the concrete schedule, from `TrialIn` at the
retry of that position only.  The decisions and the entering state are arbitrary, so the theorem can be
used inside the induction `GapTrans.soundPrefixes_stored`, where `TrialIn` at `j` may be derived from
`SoundBefore j`. `retryBound_storedExec` is the case of the decisions of `storedExec`.

`firstTrial_at`: the bound of `GapCGlue.TrialFailBound` at one position of the exact run, from `TrialIn`
at the first trial of that position only.
-/

namespace Anderson3D.OrdinaryTile.GapAPass

open Anderson3D Anderson3D.StageState Anderson3D.Multiscale
open Anderson3D.GapA Anderson3D.GapA.Exec Anderson3D.GapA.Sched Anderson3D.GapLoc Anderson3D.GapCGlue
open Anderson3D.GapAUniform
open Anderson3D.OrdinaryTile.GapACond (histFeed feedOf_mass)
open AndersonTools

noncomputable section

/-- `TrialIn` at the retry of position `j`: the state after the prefix with the tile rolled back. -/
def TrialInRetry {P : ScaleParams} {H : HorizonConfig P} {Ω : Type} {s : ℕ}
    (sch : SweepSchedule P H Ω s) (ω : Ω) (d : ∀ k, TileDecision sch k) (st0 : GlobalStageState H.L)
    (j : ℕ) (hj : j < sch.order.length) (A_pass C_pre : ℝ) : Prop :=
  TrialIn (sch.retryCfg sch.order[j]) (rollbackM sch (prefixAccM sch ω d st0 j) sch.order[j])
    (prefixAccM sch ω d st0 j).mass (sch.signOf (rollbackM sch (prefixAccM sch ω d st0 j) sch.order[j]))
    A_pass C_pre

/-- **The retry bound at one position**, with the thresholds for the clock and for `λ`. -/
theorem retryBound_at (P₀ : ScaleParams) (B : ℕ) (hB : 100 ≤ B) (C_pre A_pass : ℝ)
    (hC_pre : 1 ≤ C_pre) (hA_pass : 1 ≤ A_pass)
    (hGron : scalarCwS C_pre P₀.c_r P₀.C_r P₀.c_A P₀.C_A * (22 + Real.log (schedC B)) * P₀.w <
      P₀.d_col / 4) :
    ∃ t_star lam_star : ℝ, 0 < t_star ∧ t_star ≤ 1 / 2 ∧ 0 < lam_star ∧
      ∀ (P : ScaleParams), fld P = fld P₀ → ∀ {H : HorizonConfig P}
        {PrivCoord : Type} [Fintype PrivCoord] [DecidableEq PrivCoord]
        {PrivVal : PrivCoord → Type} [∀ c, Fintype (PrivVal c)] [∀ c, DecidableEq (PrivVal c)]
        {P_priv : Replay.FiniteProductSpace PrivCoord PrivVal} {I : SchedInp P H}
        {pSite : PrivCoord → Torus3D H.L} {F : SeedFam P_priv I pSite}
        {signOf : GlobalStageState H.L → Torus3D H.L → Bool} (s : Fin H.m)
        (ω : FullOmega H.L H.m PrivCoord PrivVal) (d : ∀ k, TileDecision (sched F A_pass signOf s) k)
        (st0 : GlobalStageState H.L) (j : ℕ) (hj : j < (sched F A_pass signOf s).order.length),
        I.B = B → H.clock 0 ≤ t_star → H.lam ≤ lam_star →
        TrialInRetry (sched F A_pass signOf s) ω d st0 j hj A_pass C_pre →
        GapTrans.RetryBound (sched F A_pass signOf s) ω d st0 j hj := by
  obtain ⟨t_star, lam_star, ht0, ht1, hlam0, hmain⟩ :=
    trialFail_lt_one P₀ B hB C_pre A_pass (schedC B) hC_pre hA_pass (one_le_schedC B) hGron
  refine ⟨t_star, lam_star, ht0, ht1, hlam0, ?_⟩
  intro P hP H PrivCoord _ _ PrivVal _ _ P_priv I pSite F signOf s ω d st0 j hj hIB hcl hlam hin
  subst hIB
  have hcon := sched_consts F A_pass signOf s (sched F A_pass signOf s).order[j]
  exact hmain P hP ((sched F A_pass signOf s).retryCfg (sched F A_pass signOf s).order[j]) _ _ _
    hcon.2.1.le hcon.2.2.2.1 hcon.2.2.2.2.2.2 ((GapC.clock_le_zero H s).trans hcl) hlam hin

/-- `retryBound_at` for the decisions of `storedExec`. -/
theorem retryBound_storedExec {P : ScaleParams} {H : HorizonConfig P}
    {PrivCoord : Type} [Fintype PrivCoord] [DecidableEq PrivCoord]
    {PrivVal : PrivCoord → Type} [∀ c, Fintype (PrivVal c)] [∀ c, DecidableEq (PrivVal c)]
    {P_priv : Replay.FiniteProductSpace PrivCoord PrivVal} {I : SchedInp P H}
    {pSite : PrivCoord → Torus3D H.L} {F : SeedFam P_priv I pSite} {C_pre A_pass : ℝ}
    (hB : 100 ≤ I.B) (hC_pre : 1 ≤ C_pre) (hA_pass : 1 ≤ A_pass)
    (hGron : scalarCwS C_pre P.c_r P.C_r P.c_A P.C_A * (22 + Real.log (schedC I.B)) * P.w <
      P.d_col / 4)
    (hcl : H.clock 0 ≤ (retryBound_at P I.B hB C_pre A_pass hC_pre hA_pass hGron).choose)
    (hlam : H.lam ≤ (retryBound_at P I.B hB C_pre A_pass hC_pre hA_pass hGron).choose_spec.choose)
    (RL : RunLoc fun s : Fin H.m => sched F A_pass stageSign s) (rad : Fin H.m → ℝ)
    (ω : FullOmega H.L H.m PrivCoord PrivVal) (s : Fin H.m) (st_in : ℝ → GlobalStageState H.L) (E : ℝ)
    (j : ℕ) (hj : j < (sched F A_pass stageSign s).order.length)
    (hin : TrialInRetry (sched F A_pass stageSign s) ω ((storedExec RL rad).dec ω s st_in E) (st_in E)
      j hj A_pass C_pre) :
    GapTrans.RetryBound (sched F A_pass stageSign s) ω ((storedExec RL rad).dec ω s st_in E) (st_in E)
      j hj :=
  (retryBound_at P I.B hB C_pre A_pass hC_pre hA_pass hGron).choose_spec.choose_spec.2.2.2 P rfl s ω _ _
    j hj rfl hcl hlam hin

/-- **The bound of `TrialFailBound` at one position.** -/
theorem firstTrial_at (P₀ : ScaleParams) (B : ℕ) (hB : 100 ≤ B) (C_pre A_pass : ℝ)
    (hC_pre : 1 ≤ C_pre) (hA_pass : 1 ≤ A_pass)
    (hGron : scalarCwS C_pre P₀.c_r P₀.C_r P₀.c_A P₀.C_A * (22 + Real.log (schedC B)) * P₀.w <
      P₀.d_col / 4) :
    ∃ t_star lam_star : ℝ, 0 < t_star ∧ t_star ≤ 1 / 2 ∧ 0 < lam_star ∧
      ∀ (P : ScaleParams), fld P = fld P₀ → ∀ {H : HorizonConfig P}
        {PrivCoord : Type} [Fintype PrivCoord] [DecidableEq PrivCoord]
        {PrivVal : PrivCoord → Type} [∀ c, Fintype (PrivVal c)] [∀ c, DecidableEq (PrivVal c)]
        {P_priv : Replay.FiniteProductSpace PrivCoord PrivVal} {I : SchedInp P H}
        {pSite : PrivCoord → Torus3D H.L} {F : SeedFam P_priv I pSite}
        {signOf : GlobalStageState H.L → Torus3D H.L → Bool}
        (D : RunLoc fun s : Fin H.m => sched F A_pass signOf s) (e1 e2 : ResetFun H)
        (S0 : ℝ → GlobalStageState H.L) {c γ : ℝ} (ω : FullOmega H.L H.m PrivCoord PrivVal)
        (s : Fin H.m) (E : ℝ) (j : ℕ) (hj : j < (sched F A_pass signOf s).order.length),
        I.B = B → H.clock 0 ≤ t_star → H.lam ≤ lam_star → c ≤ P.q / 2 → γ ≤ Freedman.kPar / 10 →
        let acc := runAcc F A_pass signOf D P.u P.v e1 e2 (S0 E) E s j ω
        TrialIn ((sched F A_pass signOf s).cfg (sched F A_pass signOf s).order[j]) acc.st acc.mass
          (signOf acc.st) A_pass C_pre →
        (@tileP (histFeed ((sched F A_pass signOf s).cfg (sched F A_pass signOf s).order[j]) acc.st
            (histR0 F A_pass signOf s (runRd F A_pass signOf D P.u P.v e1 e2 (S0 E) E s j ω)
              (sched F A_pass signOf s).order[j]) acc.mass) P H _ _
            ((sched F A_pass signOf s).cfg (sched F A_pass signOf s).order[j])).eventProb
          (trialFailM ((sched F A_pass signOf s).cfg (sched F A_pass signOf s).order[j]) acc.st acc.mass
            (signOf acc.st) A_pass) ≤ Real.exp (-c * (H.clock (s.val + 1)) ^ (-γ)) := by
  obtain ⟨t_star, lam_star, ht0, ht1, hlam0, hmain⟩ :=
    trialFail_prob P₀ B hB C_pre A_pass (schedC B) hC_pre hA_pass (one_le_schedC B) hGron
  refine ⟨t_star, lam_star, ht0, ht1, hlam0, ?_⟩
  intro P hP H PrivCoord _ _ PrivVal _ _ P_priv I pSite F signOf D e1 e2 S0 c γ ω s E j hj hIB hcl hlam
    hc hγ acc hin
  subst hIB
  have hcon := sched_consts F A_pass signOf s (sched F A_pass signOf s).order[j]
  have hle : H.clock s.val ≤ t_star := (GapC.clock_le_zero H s).trans hcl
  let T := (sched F A_pass signOf s).cfg (sched F A_pass signOf s).order[j]
  let R0 := histR0 F A_pass signOf s (runRd F A_pass signOf D P.u P.v e1 e2 (S0 E) E s j ω)
    (sched F A_pass signOf s).order[j]
  have hm : (histFeed T acc.st R0 acc.mass).mass T = acc.mass := feedOf_mass T _ acc.mass
  have h := @hmain P hP (histFeed T acc.st R0 acc.mass) H _ _ T acc.st (signOf acc.st) hcon.1.le
    hcon.2.2.1 hcon.2.2.2.2.2.1 hle hlam (by rw [hm]; exact hin)
  rw [hm] at h
  refine h.trans ?_
  rw [H.clock_succ s.val]
  exact contract_exp_le (H.clock_pos s.val) (hle.trans (ht1.trans (by norm_num)))
    P.hq0 P.hq_lt1.le hc hγ

end

end Anderson3D.OrdinaryTile.GapAPass
