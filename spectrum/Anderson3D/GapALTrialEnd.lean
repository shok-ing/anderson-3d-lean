import Anderson3D.GapALTrialJoin
import Anderson3D.GapAPassGMain

/-!
# Part A: `TrialFailBound` and the retry clause from the inputs of the trials

`numFailGBound` supplies the numerical bound `NumFailGBound`. With it, `trialFailBound_sched` and
`retry_sched` are `trialFailBound_of_inputs` and `retry_of_inputs` without that hypothesis: apart from
the size conditions and the Gronwall condition on the constants, only `TrialIn` at the trials remains.
-/

namespace Anderson3D.OrdinaryTile.GapAPass

open Anderson3D Anderson3D.StageState Anderson3D.Multiscale
open Anderson3D.GapA Anderson3D.GapA.Exec Anderson3D.GapA.Sched Anderson3D.GapLoc Anderson3D.GapCGlue
open Anderson3D.GapAUniform
open AndersonTools

noncomputable section

/-- **The numerical bound for the run with the second-record stop.** -/
theorem numFailGBound (P₀ : ScaleParams) (B_cap : ℕ) (hB : 100 ≤ B_cap) (C_pre A_pass C_tile : ℝ)
    (hC_pre : 1 ≤ C_pre) (hA_pass : 1 ≤ A_pass) (hC_tile : 1 ≤ C_tile)
    (hGron : scalarCwS C_pre P₀.c_r P₀.C_r P₀.c_A P₀.C_A * (22 + Real.log C_tile) * P₀.w <
      P₀.d_col / 4) :
    NumFailGBound P₀ B_cap C_pre A_pass C_tile :=
  tile_numFailG_prob8_of_fld P₀ B_cap hB C_pre A_pass C_tile hC_pre hA_pass hC_tile hGron

/-- **`TrialFailBound` with the bound of the sweep contract**, from `TrialIn` at the first trials. -/
theorem trialFailBound_sched (P₀ : ScaleParams) (B : ℕ) (hB : 100 ≤ B) (C_pre A_pass : ℝ)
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
        (S0 : ℝ → GlobalStageState H.L) (bad : FullOmega H.L H.m PrivCoord PrivVal → Finset ℝ)
        {c γ : ℝ}, I.B = B → H.clock 0 ≤ t_star → H.lam ≤ lam_star →
        c ≤ P.q / 2 → γ ≤ Freedman.kPar / 10 →
        (∀ ω (s : Fin H.m), ∀ E ∈ Set.Ioo P.u P.v, E ∉ bad ω →
          ∀ j (hj : j < (sched F A_pass signOf s).order.length),
            let acc := runAcc F A_pass signOf D P.u P.v e1 e2 (S0 E) E s j ω
            TrialIn ((sched F A_pass signOf s).cfg (sched F A_pass signOf s).order[j]) acc.st acc.mass
              (signOf acc.st) A_pass C_pre) →
        TrialFailBound D e1 e2 S0 bad fun s => Real.exp (-c * (H.clock (s.val + 1)) ^ (-γ)) :=
  trialFailBound_of_inputs P₀ B hB C_pre A_pass hC_pre hA_pass
    (numFailGBound P₀ B hB C_pre A_pass _ hC_pre hA_pass (one_le_schedC B) hGron)

/-- **The clause `retry` of `StoredIn`**, from `TrialIn` at the retries. -/
theorem retry_sched (P₀ : ScaleParams) (B : ℕ) (hB : 100 ≤ B) (C_pre A_pass : ℝ)
    (hC_pre : 1 ≤ C_pre) (hA_pass : 1 ≤ A_pass)
    (hGron : scalarCwS C_pre P₀.c_r P₀.C_r P₀.c_A P₀.C_A * (22 + Real.log (schedC B)) * P₀.w <
      P₀.d_col / 4) :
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
                (sc.signOf (rollbackM sc (prefixAccM sc ω d (st_in E) j) sc.order[j])) sc.A_pass) < 1 :=
  retry_of_inputs P₀ B hB C_pre A_pass hC_pre hA_pass
    (numFailGBound P₀ B hB C_pre A_pass _ hC_pre hA_pass (one_le_schedC B) hGron)

end

end Anderson3D.OrdinaryTile.GapAPass
