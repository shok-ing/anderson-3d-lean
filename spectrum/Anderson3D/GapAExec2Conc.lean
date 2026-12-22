import Anderson3D.GapAExec2B2
import Anderson3D.GapAExec2Commit
import Anderson3D.GapCGlueWire

/-!
# Part A: the execution with the concrete schedule

* `schedExec`: `ExecDataM` with the schedules `sched F A_pass stageSign` and the reset radius `stdRad`;
  `schedOK_schedExec`: `SchedOK` for it, without hypotheses.
* `stageMap_of_inputs`: `StageMap` for the concrete execution from `σ` small, the rooms and `StageIn`.
* `runSweepSets_execB2`, `guard_execB2`, `rooted_execB2`: on the run, the pending sites of the sweep
  have their recorded reason (item `cover`) and the installed terminals are rooted, from the soundness
  of the decisions and the charge of numerical failures on the run only.
-/

namespace Anderson3D.GapA.Exec

open scoped BigOperators
open Anderson3D Anderson3D.StageState Anderson3D.OrdinaryTile Anderson3D.SweepReset
open Anderson3D.GapALegal Anderson3D.Buf0 Anderson3D.Multiscale Anderson3D.GapAReset2
open Anderson3D.GapCLegal Anderson3D.FullAssemblyRepaired3 Anderson3D.Stage0Discharge
open Anderson3D.GapA.Sched Anderson3D.GapCGlue Anderson3D.GapLoc
open Anderson3D.Multiscale.MasterRepair3 (FamPred FamRegular FamAuxPending FamCommit swOfF inputsOfF famRun)
open AndersonTools

noncomputable section

variable {P : ScaleParams} {H : HorizonConfig P} {PrivCoord : Type} [Fintype PrivCoord]
  [DecidableEq PrivCoord] {PrivVal : PrivCoord → Type} [∀ c, Fintype (PrivVal c)]
  [∀ c, DecidableEq (PrivVal c)] {P_priv : Replay.FiniteProductSpace PrivCoord PrivVal}
  {privSite : PrivCoord → Torus3D H.L} {I : SchedInp P H}

/-- The cascade range of a retry lies in the tested region of its tile. -/
theorem sched_casc (F : SeedFam P_priv I privSite) (A_pass : ℝ)
    (signOf : GlobalStageState H.L → Torus3D H.L → Bool) (s : Fin H.m) :
    RetryCascade (sched F A_pass signOf s) := fun k x hx z hz =>
  I.K0_sub_test s k true ((I.mem_K0_iff s k true z).2 ⟨x, hx, hz⟩)

/-- **The execution with the concrete schedule.** The decisions, the stored reset vector and the cuts
of the stored layer are parameters. -/
def schedExec (F : SeedFam P_priv I privSite) (A_pass K : ℝ)
    (dec : FullOmega H.L H.m PrivCoord PrivVal → (s : Fin H.m) → (ℝ → GlobalStageState H.L) → ℝ →
      ∀ k, TileDecision (sched F A_pass stageSign s) k)
    (stored : FullOmega H.L H.m PrivCoord PrivVal → Fin H.m → (ℝ → GlobalStageState H.L) → ℝ →
      Torus3D H.L → ℂ)
    (extraCuts : FullOmega H.L H.m PrivCoord PrivVal → Fin H.m → (ℝ → GlobalStageState H.L) →
      Finset ℝ) : ExecDataM P H PrivCoord PrivVal where
  sched := fun s => sched F A_pass stageSign s
  resetRad := fun s => stdRad H K s
  dec := dec
  stored := stored
  extraCuts := extraCuts

section Exec

variable (F : SeedFam P_priv I privSite) (A_pass K : ℝ)
  (dec : FullOmega H.L H.m PrivCoord PrivVal → (s : Fin H.m) → (ℝ → GlobalStageState H.L) → ℝ →
    ∀ k, TileDecision (sched F A_pass stageSign s) k)
  (stored : FullOmega H.L H.m PrivCoord PrivVal → Fin H.m → (ℝ → GlobalStageState H.L) → ℝ →
    Torus3D H.L → ℂ)
  (extraCuts : FullOmega H.L H.m PrivCoord PrivVal → Fin H.m → (ℝ → GlobalStageState H.L) → Finset ℝ)

/-- **`SchedOK` for the concrete schedule.** -/
theorem schedOK_schedExec (ω : FullOmega H.L H.m PrivCoord PrivVal) (s : Fin H.m) :
    SchedOK (schedExec F A_pass K dec stored extraCuts) ω s where
  valid := sched_valid F A_pass stageSign s
  casc := sched_casc F A_pass stageSign s
  rule := fun _ _ => rfl
  seed := seedReads_sched F A_pass stageSign s ω

omit [Fintype PrivCoord] [DecidableEq PrivCoord] [∀ c, Fintype (PrivVal c)]
  [∀ c, DecidableEq (PrivVal c)] in
/-- Trials of a stage are committed: sound decisions and possible retries. -/
theorem committed_of_sound {D : ExecDataM P H PrivCoord PrivVal}
    {ω : FullOmega H.L H.m PrivCoord PrivVal} {s : Fin H.m} (hO : SchedOK D ω s)
    {st_in : ℝ → GlobalStageState H.L} {E : ℝ}
    (hS : SoundPrefixes (D.sched s) ω (D.dec ω s st_in E) (st_in E))
    (hP : ∀ j (hj : j < (D.sched s).order.length),
      (D.dec ω s st_in E (D.sched s).order[j]).accept = false →
      (OrdinaryTile.tileP ((D.sched s).retryCfg (D.sched s).order[j])).eventProb
        (trialFailM ((D.sched s).retryCfg (D.sched s).order[j])
          (rollbackM (D.sched s) (prefixAccM (D.sched s) ω (D.dec ω s st_in E) (st_in E) j)
            (D.sched s).order[j])
          (prefixAccM (D.sched s) ω (D.dec ω s st_in E) (st_in E) j).mass
          ((D.sched s).signOf (rollbackM (D.sched s)
            (prefixAccM (D.sched s) ω (D.dec ω s st_in E) (st_in E) j) (D.sched s).order[j]))
          (D.sched s).A_pass) < 1) :
    TrialsCommitted (D.sched s) ω (D.dec ω s st_in E) (st_in E) :=
  trialsCommitted_of_sound _ hO.valid ω _ _ hS hP

end Exec

/-! ## `StageMap` -/

/-- **`StageMap` for an execution with regular schedules.**  The constants `C₀, K, C_b, C_D` depend on
the listed constants only. -/
theorem stageMap_of_inputs
    (c_r c_A M_G C_A M_aux C_r ρ C_met c_ell Λ₀ C_ρ₀ κ_sw κ_mid ρ_sw ρ_mid C₁ C₁' : ℝ)
    (hcr : 0 < c_r) (hcA : 0 < c_A) (hMG : 0 ≤ M_G) (hCA : 0 ≤ C_A) (hMa : 0 ≤ M_aux) (hCr : 0 ≤ C_r)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hcell : 0 < c_ell) (hΛ₀ : 0 ≤ Λ₀) (hCρ₀ : 0 ≤ C_ρ₀)
    (hκ0 : 0 ≤ κ_sw) (hκ : κ_sw < κ_mid) (hρm : ρ_sw < ρ_mid) (hC₁ : 0 ≤ C₁) (hC₁' : C₁ < C₁') :
    ∃ C₀ K C_b C_D : ℝ, 1 ≤ C₀ ∧ 0 < K ∧ 1 ≤ C_b ∧ 0 ≤ C_D ∧
      ∀ (P : ScaleParams) (H : HorizonConfig P), c_r ≤ P.c_r → c_A ≤ P.c_A → P.C_A ≤ C_A →
        P.M_aux ≤ M_aux → P.C_r ≤ C_r → P.ρ_shift ≤ ρ → P.C_met ≤ C_met → c_ell ≤ P.c_ell →
        κ_mid ≤ kappaMid P.q → ρ_mid ≤ rhoMid P →
        ∀ (I : Incl P) (π : Par) (C_ord c_o α Cθ : ℝ) (PrivCoord : Type) (PrivVal : PrivCoord → Type)
          (Qx Qmx : FamPred H PrivCoord PrivVal) (D : ExecDataM P H PrivCoord PrivVal),
          SigmaSmall P H π → (∀ s, AllRooms P H I π s (budget3 H α Cθ s)) → α ≤ rootExp →
          α ≤ 1 / 2 → C_b ≤ Cθ → 0 ≤ P.C_ell → 2 * P.C_ell ≤ Cθ * Real.sqrt P.q →
          (∀ ω s, SchedOK D ω s) → (∀ s : Fin H.m, D.resetRad s = stdRad H K s) →
          (∀ ω (s : Fin H.m) st_in prevCuts, bufC I π C_ord c_o (ExtraQ π Qx) s ω st_in prevCuts →
            StageIn D ω s st_in prevCuts I π (stdScales H C_ord c_o) M_G Λ₀ C_ρ₀ κ_sw ρ_sw C₁ C₀ C_D
              (budget3 H α Cθ s) ∧
            Qmx (s + 1) ω (execNextM D ω s st_in) (execCutsM D ω s st_in prevCuts)) →
          StageMap I π C_ord c_o C₁' Qx Qmx D := by
  obtain ⟨C₀, K, C_b, C_D, hC₀, hK, hCb, hCD, Hm⟩ := execM_bufMid c_r c_A M_G C_A M_aux C_r ρ
    C_met c_ell Λ₀ C_ρ₀ κ_sw κ_mid ρ_sw ρ_mid C₁ C₁' hcr hcA hMG hCA hMa hCr hρ0 hρ1 hcell hΛ₀ hCρ₀
    hκ0 hκ hρm hC₁ hC₁'
  refine ⟨C₀, K, C_b, C_D, hC₀, hK, hCb, hCD, ?_⟩
  intro P H g1 g2 g3 g4 g5 g6 g7 g9 hκm hρm' I π C_ord c_o α Cθ PrivCoord PrivVal Qx Qmx D hS hR hα hα2
    hCbθ hCe0 hCe hO hrad hin ω s st_in prevCuts hb
  obtain ⟨b1, b2, b3⟩ := budget_ok H hα hα2 (zero_le_one.trans hCb) hCbθ hCe hCe0 (hR s)
  obtain ⟨J, hQ⟩ := hin ω s st_in prevCuts hb
  exact Hm P H g1 g2 g3 g4 g5 g6 g7 g9 hκm hρm' I π C_ord c_o PrivCoord PrivVal Qx Qmx D ω s st_in
    prevCuts _ hS (hR s) b1 b2 b3 (hO ω s) (hrad s) J hb hQ

/-! ## The guard on the run -/

section Guard

variable {F : SeedFam P_priv I privSite} {A_pass K : ℝ}
  {dec : FullOmega H.L H.m PrivCoord PrivVal → (s : Fin H.m) → (ℝ → GlobalStageState H.L) → ℝ →
    ∀ k, TileDecision (sched F A_pass stageSign s) k}
  {stored : FullOmega H.L H.m PrivCoord PrivVal → Fin H.m → (ℝ → GlobalStageState H.L) → ℝ →
    Torus3D H.L → ℂ}
  {extraCuts : FullOmega H.L H.m PrivCoord PrivVal → Fin H.m → (ℝ → GlobalStageState H.L) → Finset ℝ}
  {Ic : Incl P} {π : Par} {C_ord c_o C₁ : ℝ} {Qx Qmx : FamPred H PrivCoord PrivVal}
  {KS : SweepConsts}
  (hD : ∀ ω (s : Fin H.m) st_in prevCuts, bufC Ic π C_ord c_o (ExtraQ π Qx) s ω st_in prevCuts →
    DataConst (schedExec F A_pass K dec stored extraCuts) ω s st_in prevCuts)
  (hmap : StageMap Ic π C_ord c_o C₁ Qx Qmx (schedExec F A_pass K dec stored extraCuts))
  (hC₁ : 0 < C₁) (hcl : H.clock 0 ≤ sharpClock P.q C₁)
  (hx : ∀ s : Fin H.m, ¬ s.val + 1 ≤ H.J_clear → ∀ ω st cuts, Qmx (s.val + 1) ω st cuts →
    Qx (s.val + 1) ω st cuts)
  (cellBound : FullOmega H.L H.m PrivCoord PrivVal → Fin H.m → ℕ)
  (G : SweepDagData P H P_priv privSite KS)

/-- The two-level sweep execution of the concrete schedule. -/
abbrev schedB2 : SweepExecutionB2 P H PrivCoord PrivVal P_priv privSite KS
    (bufC Ic π C_ord c_o (ExtraQ π Qx)) (bufMidC Ic π C_ord c_o (ExtraQm π C₁ Qmx)) :=
  execB2 (schedExec F A_pass K dec stored extraCuts)
    (schedOK_schedExec F A_pass K dec stored extraCuts) hD hmap hC₁ hcl hx cellBound G

variable
  (CM : FamCommit P H PrivCoord PrivVal (bufC Ic π C_ord c_o (ExtraQ π Qx))
    (bufMidC Ic π C_ord c_o (ExtraQm π C₁ Qmx)))
  (S0 : Stage0StartData P H)
  (hbuf0 : ∀ ω : FullOmega H.L H.m PrivCoord PrivVal,
    bufC Ic π C_ord c_o (ExtraQ π Qx) 0 ω (initStageState P H S0) S0.initCuts)
  (ht : HeatProcessExecContract P H PrivCoord PrivVal P_priv privSite
    (swOfF (schedB2 hD hmap hC₁ hcl hx cellBound G).toSweepProbData
      (schedB2 hD hmap hC₁ hcl hx cellBound G).toFamSweep CM S0 hbuf0))

/-- **On the run, the sweep output has the pending and terminal sets of the execution.** -/
theorem runSweepSets_execB2 :
    RunSweepSets (J := inputsOfF (schedB2 hD hmap hC₁ hcl hx cellBound G).toSweepProbData
      (schedB2 hD hmap hC₁ hcl hx cellBound G).toFamSweep CM S0 hbuf0 ht) S0
      fun ω s st E => sweepEndM (sched F A_pass stageSign s) ω (dec ω s st E) (st E) :=
  runSweepSets_ofF (schedB2 hD hmap hC₁ hcl hx cellBound G) CM S0 hbuf0 ht _ fun _ _ _ => rfl

/-- **`cover`: on the run every pending site of the sweep has its recorded reason.** -/
theorem guard_execB2
    (hsound : RunSound (J := inputsOfF (schedB2 hD hmap hC₁ hcl hx cellBound G).toSweepProbData
      (schedB2 hD hmap hC₁ hcl hx cellBound G).toFamSweep CM S0 hbuf0 ht) F A_pass stageSign dec S0)
    (hnum : RunNumFailCharged
      (J := inputsOfF (schedB2 hD hmap hC₁ hcl hx cellBound G).toSweepProbData
        (schedB2 hD hmap hC₁ hcl hx cellBound G).toFamSweep CM S0 hbuf0 ht) F A_pass stageSign dec S0)
    (hBR : Freedman.BPar ≤ I.B) (hCchi : 6 * ((I.B : ℝ) + 1) ≤ KS.C_chi)
    (hsmall : H.clock 0 ≤ birthClock P.q P.C_met I.B) :
    GapC.RunSweepBirthProvenance P H S0
      (inputsOfF (schedB2 hD hmap hC₁ hcl hx cellBound G).toSweepProbData
        (schedB2 hD hmap hC₁ hcl hx cellBound G).toFamSweep CM S0 hbuf0 ht)
      (GapC.geoGuard H (60 * (I.B : ℝ))) (GapC.geoRf H) (GapC.geoRc H) :=
  runSweepBirthProvenance_of_exec
    (J := inputsOfF (schedB2 hD hmap hC₁ hcl hx cellBound G).toSweepProbData
      (schedB2 hD hmap hC₁ hcl hx cellBound G).toFamSweep CM S0 hbuf0 ht) F A_pass stageSign dec
    (runSweepSets_execB2 hD hmap hC₁ hcl hx cellBound G CM S0 hbuf0 ht) hsound hnum hBR hCchi hsmall

/-- **The run is rooted.** -/
theorem rooted_execB2 (hsched : ∀ s : Fin H.m, H.clock s.val ≤ schedTstar I.B)
    (hsound : RunSound (J := inputsOfF (schedB2 hD hmap hC₁ hcl hx cellBound G).toSweepProbData
      (schedB2 hD hmap hC₁ hcl hx cellBound G).toFamSweep CM S0 hbuf0 ht) F A_pass stageSign dec S0) :
    GapC.Geo.RunRooted P H S0 (inputsOfF (schedB2 hD hmap hC₁ hcl hx cellBound G).toSweepProbData
      (schedB2 hD hmap hC₁ hcl hx cellBound G).toFamSweep CM S0 hbuf0 ht) I.B 4096 :=
  runRooted_of_exec (J := inputsOfF (schedB2 hD hmap hC₁ hcl hx cellBound G).toSweepProbData
      (schedB2 hD hmap hC₁ hcl hx cellBound G).toFamSweep CM S0 hbuf0 ht) F A_pass stageSign dec hsched
    (runSweepSets_execB2 hD hmap hC₁ hcl hx cellBound G CM S0 hbuf0 ht) hsound

end Guard

end

end Anderson3D.GapA.Exec
