import Anderson3D.GapASchedLink4
import Anderson3D.GapCCoreJoin
import Anderson3D.GapCGlueAssem

/-!
# Part A, link 5: the run of the stored execution and `commitRun`

The run is assembled from `storedB2` (sweep and first reset of the stored run `RL`) and
`GapCCore.commitRun` (commit and second reset of `RL`).  For it:

* `storedRun_follows`: `RunFollows`, without further input;
* `storedRun_state_eq`: off the final cuts the run is `exState`, and the energy is off the clearing cuts;
* `storedRun_exSound`: `ExSound` for the final cuts, from the soundness of the stored decisions for
  buffered entering families;
* `sched_start0`: `RecQ 0` for `schedRunLoc`, for every stage-zero datum.
-/

namespace Anderson3D.GapA.Sched

open Set
open Anderson3D Anderson3D.StageState Anderson3D.StageTrans Anderson3D.Multiscale Anderson3D.SweepReset
open Anderson3D.GapA.Exec Anderson3D.GapLoc Anderson3D.GapBIn Anderson3D.GapCGlue Anderson3D.GapC
open Anderson3D.GapCCore Anderson3D.GapCLegal Anderson3D.GapALegal Anderson3D.GapAReset2
open Anderson3D.FullAssemblyRepaired3 Anderson3D.Multiscale.MasterRepair3
open AndersonTools

noncomputable section

variable {P : ScaleParams} {H : HorizonConfig P} {PrivCoord : Type} [Fintype PrivCoord]
  [DecidableEq PrivCoord] {PrivVal : PrivCoord → Type} [∀ c, Fintype (PrivVal c)]
  [∀ c, DecidableEq (PrivVal c)] {P_priv : Replay.FiniteProductSpace PrivCoord PrivVal}
  {privSite : PrivCoord → Torus3D H.L} {I : SchedInp P H}

/-- **The initial clause for the concrete stored run**, for every stage-zero datum. -/
theorem sched_start0 (F : SeedFam P_priv I privSite) (A_pass : ℝ) (B0 : ℕ) (C : ℝ) (T : StoredData I)
    (S0 : Stage0StartData P H) (ω : FullOmega H.L H.m PrivCoord PrivVal) :
    RecQ (schedRunLoc F A_pass B0 C T S0) 0 ω (initStageState P H S0) S0.initCuts :=
  recQ_start F A_pass B0 C T S0 (famRegular_stage0 S0 ω)

variable {F : SeedFam P_priv I privSite} {A_pass K : ℝ}
  {RL : RunLoc fun s : Fin H.m => sched F A_pass stageSign s}
  {Ic : Buf0.Incl P} {π : Buf0.Par} {C_ord c_o C₁ : ℝ} {Qf Qfm : FamPred H PrivCoord PrivVal}
  {KS : SweepConsts} (hD : RunLocOK RL P.u P.v)
  (hmap : StageMap Ic π C_ord c_o C₁ (recAnd RL Qf) (recAndM RL Qfm) (storedExec RL (stdRad H K ·.val)))
  (hC₁ : 0 < C₁) (hclk : H.clock 0 ≤ sharpClock P.q C₁)
  (hx : ∀ s : Fin H.m, ¬ s.val + 1 ≤ H.J_clear → ∀ ω st cuts, Qfm (s.val + 1) ω st cuts →
    Qf (s.val + 1) ω st cuts)
  (cellBound : FullOmega H.L H.m PrivCoord PrivVal → Fin H.m → ℕ)
  (G : SweepDagData P H P_priv privSite KS)
  {P₀ : ScaleParams} {C K₂ α Cθ t₀ : ℝ} (hα : α ≤ rootExp) (hCθ : 0 ≤ Cθ)
  (hK : CoreConsts P₀ (cOut P C) C₁ K₂ Cθ t₀) (N : CoreNumA P₀ α Cθ t₀ H Ic π C_ord c_o) (hC : 0 ≤ C)
  (B0 : ℕ) (hS : SecondNear RL B0 C K₂ (bufMidC Ic π C_ord c_o (ExtraQm π C₁ (recAndM RL Qfm))))
  (hNx : ∀ ω s hclear pre hb, bufC Ic π C_ord c_o (ExtraQ π (recAnd RL Qf)) (s.val + 1) ω
    (GapC.commitOfData pre (commitStep3 N.num N.h4 N.rooms (commitRun hα hCθ hK N hC hD B0 hS)
      ω s hclear pre hb)).nextState
    (GapC.commitOfData pre (commitStep3 N.num N.h4 N.rooms (commitRun hα hCθ hK N hC hD B0 hS)
      ω s hclear pre hb)).stageCuts)
  (S0 : Stage0StartData P H)
  (hbuf0 : ∀ ω : FullOmega H.L H.m PrivCoord PrivVal,
    bufC Ic π C_ord c_o (ExtraQ π (recAnd RL Qf)) 0 ω (initStageState P H S0) S0.initCuts)
  (ht : HeatProcessExecContract P H PrivCoord PrivVal P_priv privSite
    (swOfF (storedB2 hD hmap hC₁ hclk hx cellBound G).toSweepProbData
      (storedB2 hD hmap hC₁ hclk hx cellBound G).toFamSweep
      (FamCommit.ofData _ _ (commitStep3 N.num N.h4 N.rooms (commitRun hα hCθ hK N hC hD B0 hS)) hNx)
      S0 hbuf0))

/-- **The assembled run follows the stored run.** -/
theorem storedRun_follows (hcl : ∀ s, RL.clear s = clearLoc P H PrivCoord PrivVal B0 C s) :
    RunFollows (runCommitDataOfF (storedB2 hD hmap hC₁ hclk hx cellBound G).toSweepProbData
      (storedB2 hD hmap hC₁ hclk hx cellBound G).toFamSweep
      (commitStep3 N.num N.h4 N.rooms (commitRun hα hCθ hK N hC hD B0 hS)) hNx S0 hbuf0 ht)
      RL (stdRad H K ·.val) (coreRad H K₂ ·.val) B0 C :=
  runFollows_of_commit (storedB2 hD hmap hC₁ hclk hx cellBound G) N.num N.h4 N.rooms _ hNx S0 hbuf0 ht
    (fun _ _ _ _ _ _ _ => rfl) hcl
    (fun ω s hc pre hb => (commitRun_fields hα hCθ hK N hC hD B0 hS ω s hc pre hb).1)
    (fun ω s hc pre hb => (commitRun_fields hα hCθ hK N hC hD B0 hS ω s hc pre hb).2.1)
    (fun ω s hc pre hb => (commitRun_fields hα hCθ hK N hC hD B0 hS ω s hc pre hb).2.2.1) _
    (fun ω s hc pre hb => (commitRun_fields hα hCθ hK N hC hD B0 hS ω s hc pre hb).2.2.2.1)
    fun ω s hc pre hb _ _ i => congrFun (congrFun
      (commitRun_fields hα hCθ hK N hC hD B0 hS ω s hc pre hb).2.2.2.2.1 _) i

/-- **The state of the run is `exState`** off its final cuts. -/
theorem storedRun_state_eq (hcl : ∀ s, RL.clear s = clearLoc P H PrivCoord PrivVal B0 C s)
    (ω : FullOmega H.L H.m PrivCoord PrivVal) (k : ℕ) (hk : k ≤ H.m) {E : ℝ} (hE : E ∈ Ioo P.u P.v)
    (hn : E ∉ repairedFinalCuts P H S0
      (inputsOfF (storedB2 hD hmap hC₁ hclk hx cellBound G).toSweepProbData
        (storedB2 hD hmap hC₁ hclk hx cellBound G).toFamSweep _ S0 hbuf0 ht) ω) :
    (repairedRun P H S0 (inputsOfF (storedB2 hD hmap hC₁ hclk hx cellBound G).toSweepProbData
        (storedB2 hD hmap hC₁ hclk hx cellBound G).toFamSweep _ S0 hbuf0 ht) ω k hk).state E =
        exState RL P.u P.v (resetRoot (stdRad H K ·.val)) (resetRoot (coreRad H K₂ ·.val))
          (initStageState P H S0 E) E ω k ∧
      ClearGood RL P.u P.v E k ω :=
  repairedRun_state_eq_final hD
    (storedRun_follows hD hmap hC₁ hclk hx cellBound G hα hCθ hK N hC B0 hS hNx S0 hbuf0 ht hcl)
    (fun E hE hn => (hbuf0 ω).2.rest.1.1 E hE hn) ω k hk hE hn

/-- **Soundness of the stored decisions on the exact run**: `ExSound` with the final cuts of the
assembled run, from the soundness for buffered entering families. -/
theorem storedRun_exSound (hcl : ∀ s, RL.clear s = clearLoc P H PrivCoord PrivVal B0 C s)
    (hs : ∀ ω (s : Fin H.m) st_in prevCuts,
      bufC Ic π C_ord c_o (ExtraQ π (recAnd RL Qf)) s ω st_in prevCuts →
      ∀ E ∈ Ioo P.u P.v,
        E ∉ (execCutsM (storedExec RL (stdRad H K ·.val)) ω s st_in prevCuts : Set ℝ) →
        SoundPrefixes (sched F A_pass stageSign s) ω
          (sweepDec (RL.sweep s) P.u P.v ω (runPair RL P.u P.v ω s.val) E) (st_in E)) :
    ExSound RL (resetRoot (stdRad H K ·.val)) (resetRoot (coreRad H K₂ ·.val)) (initStageState P H S0)
      (repairedFinalCuts P H S0
        (inputsOfF (storedB2 hD hmap hC₁ hclk hx cellBound G).toSweepProbData
          (storedB2 hD hmap hC₁ hclk hx cellBound G).toFamSweep _ S0 hbuf0 ht)) :=
  fun ω s _ hE hn => exSound_of_runSound hD
    (storedRun_follows hD hmap hC₁ hclk hx cellBound G hα hCθ hK N hC B0 hS hNx S0 hbuf0 ht hcl)
    (fun E hE hn => (hbuf0 ω).2.rest.1.1 E hE hn)
    (runSound_stored hD hmap hC₁ hclk hx cellBound G _ S0 hbuf0 ht hs) ω s hE hn

end

end Anderson3D.GapA.Sched
