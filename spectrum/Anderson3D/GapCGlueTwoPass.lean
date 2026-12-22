import Anderson3D.GapCGluePin
import Anderson3D.GapTransInd
import Anderson3D.GapALTrialSched

/-!
# Part C glue: the inputs of the first pass

The failure event of the final sweep data needs the trial inputs on the exact run.  They come from a
first pass, a run with any sweep data (for example with empty failure events).

* `FirstStep` : `TrialIn` of the first trial at position `j`, for the buffered entering families, given
  soundness before `j` (`SoundBefore`).
* `run_transport`, `storedRun_transport` : what holds along all buffered families holds for the assembled
  run and for the exact run, off the final cuts of the first pass.
* `firstTrials_storedRun` : `FirstTrials` off these cuts, from `FirstStep` and `SoundBefore`.
-/

namespace Anderson3D.GapCGlue

open Set
open Anderson3D Anderson3D.StageState Anderson3D.OrdinaryTile Anderson3D.Multiscale
open Anderson3D.StageTrans Anderson3D.SweepReset
open Anderson3D.GapA Anderson3D.GapA.Exec Anderson3D.GapA.Sched Anderson3D.GapLoc Anderson3D.GapTrans
open Anderson3D.OrdinaryTile.GapAPass (FirstTrials)
open Anderson3D.GapBIn Anderson3D.GapC Anderson3D.GapCCore Anderson3D.GapCLegal
open Anderson3D.GapALegal Anderson3D.GapAReset2
open Anderson3D.FullAssemblyRepaired3 Anderson3D.Multiscale.MasterRepair3
open AndersonTools

noncomputable section

/-! ## 1. The input at one position -/

section Rows

variable {P : ScaleParams} {H : HorizonConfig P} {PrivCoord : Type} [Fintype PrivCoord]
  [DecidableEq PrivCoord] {PrivVal : PrivCoord → Type} [∀ c, Fintype (PrivVal c)]
  [∀ c, DecidableEq (PrivVal c)] {P_priv : Replay.FiniteProductSpace PrivCoord PrivVal}
  {privSite : PrivCoord → Torus3D H.L} {I : SchedInp P H} {F : SeedFam P_priv I privSite} {A_pass : ℝ}

/-- **Input: `TrialIn` at the first trial** at position `j`, given soundness before `j`. -/
def FirstStep (RL : RunLoc fun s : Fin H.m => sched F A_pass stageSign s) (rad : Fin H.m → ℝ)
    (B : FamPred H PrivCoord PrivVal) (C_pre : ℝ) : Prop :=
  ∀ ω (s : Fin H.m) st_in prevCuts, B s ω st_in prevCuts → ∀ E ∈ Ioo P.u P.v,
    E ∉ (execCutsM (storedExec RL rad) ω s st_in prevCuts : Set ℝ) →
    let sc := sched F A_pass stageSign s
    let d := sweepDec (RL.sweep s) P.u P.v ω (runPair RL P.u P.v ω s.val) E
    ∀ j (hj : j < sc.order.length), SoundBefore sc ω d (st_in E) j →
      GapAPass.TrialIn (sc.cfg sc.order[j]) (prefixAccM sc ω d (st_in E) j).st
        (prefixAccM sc ω d (st_in E) j).mass (stageSign (prefixAccM sc ω d (st_in E) j).st) A_pass C_pre

end Rows

/-! ## 2. From the buffered families to the exact run -/

/-- The sweep cuts of a stage are among the final cuts. -/
lemma sweepOut_sub_final {P : ScaleParams} {H : HorizonConfig P} (S0 : Stage0StartData P H)
    (J : RepairedStageReplayInputs P H) (ω : FullOmega H.L H.m J.PrivCoord J.PrivVal) (k : ℕ)
    (hk : k + 1 ≤ H.m) : (runSweepOut P H S0 J ω k hk).stageCuts ⊆ repairedFinalCuts P H S0 J ω :=
  fun _ hm => final_cuts_sub (S0 := S0) (I := J) (k + 1) hk (runSweepOut_cuts_sub ω k hk hm)

/-- **Transport to the assembled run**, for any two-level sweep execution: what holds along all buffered
families, off the cuts of the sweep, holds for the states of the run, off its final cuts. -/
theorem run_transport {P : ScaleParams} {H : HorizonConfig P} {PrivCoord : Type} [Fintype PrivCoord]
    [DecidableEq PrivCoord] {PrivVal : PrivCoord → Type} [∀ c, Fintype (PrivVal c)]
    [∀ c, DecidableEq (PrivVal c)] {P_priv : Replay.FiniteProductSpace PrivCoord PrivVal}
    {privSite : PrivCoord → Torus3D H.L} {KS : SweepConsts} {Buf BufMid : FamPred H PrivCoord PrivVal}
    (X : SweepExecutionB2 P H PrivCoord PrivVal P_priv privSite KS Buf BufMid)
    (CM : FamCommit P H PrivCoord PrivVal Buf BufMid) (S0 : Stage0StartData P H)
    (hbuf0 : ∀ ω : FullOmega H.L H.m PrivCoord PrivVal, Buf 0 ω (initStageState P H S0) S0.initCuts)
    (ht : HeatProcessExecContract P H PrivCoord PrivVal P_priv privSite
      (swOfF X.toSweepProbData X.toFamSweep CM S0 hbuf0))
    {Φ : FullOmega H.L H.m PrivCoord PrivVal → Fin H.m → ℝ → GlobalStageState H.L → Prop}
    (h : ∀ ω (s : Fin H.m) st_in prevCuts hleg (hb : Buf s.val ω st_in prevCuts), ∀ E ∈ Ioo P.u P.v,
      E ∉ (X.sweepCuts ω s st_in prevCuts hleg hb : Set ℝ) → Φ ω s E (st_in E))
    (ω : FullOmega H.L H.m PrivCoord PrivVal) (s : Fin H.m) {E : ℝ} (hE : E ∈ Ioo P.u P.v)
    (hn : E ∉ repairedFinalCuts P H S0 (inputsOfF X.toSweepProbData X.toFamSweep CM S0 hbuf0 ht) ω) :
    Φ ω s E ((repairedRun P H S0 (inputsOfF X.toSweepProbData X.toFamSweep CM S0 hbuf0 ht) ω s.val
      s.isLt.le).state E) := by
  have h1 := mt (@sweepOut_sub_final P H S0 (inputsOfF X.toSweepProbData X.toFamSweep CM S0 hbuf0 ht)
    ω s.val s.isLt E) hn
  rw [Multiscale.MasterRepair3.runSweepOut_eq_famRun X.toSweepProbData X.toFamSweep CM S0 hbuf0 ht ω
    s.val s.isLt] at h1
  rw [Multiscale.MasterRepair3.repairedRun_eq_famRun X.toSweepProbData X.toFamSweep CM S0 hbuf0 ht ω
    s.val s.isLt.le]
  exact h ω s _ _ (famRun X.toFamSweep CM S0 hbuf0 ω s.val s.isLt.le).legal
    (famRun X.toFamSweep CM S0 hbuf0 ω s.val s.isLt.le).buf E hE h1

section Transport

variable {P : ScaleParams} {H : HorizonConfig P} {PrivCoord : Type} [Fintype PrivCoord]
  [DecidableEq PrivCoord] {PrivVal : PrivCoord → Type} [∀ c, Fintype (PrivVal c)]
  [∀ c, DecidableEq (PrivVal c)] {P_priv : Replay.FiniteProductSpace PrivCoord PrivVal}
  {privSite : PrivCoord → Torus3D H.L} {I : SchedInp P H}
  {F : SeedFam P_priv I privSite} {A_pass K : ℝ}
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

/-- **Transport to the exact run.**  A property of the entering state which holds along all buffered
families, off the cuts of the sweep, holds for `exState` off the final cuts of the assembled run. -/
theorem storedRun_transport (hcl : ∀ s, RL.clear s = clearLoc P H PrivCoord PrivVal B0 C s)
    {Φ : FullOmega H.L H.m PrivCoord PrivVal → Fin H.m → ℝ → GlobalStageState H.L → Prop}
    (h : ∀ ω (s : Fin H.m) st_in prevCuts,
      bufC Ic π C_ord c_o (ExtraQ π (recAnd RL Qf)) s ω st_in prevCuts → ∀ E ∈ Ioo P.u P.v,
        E ∉ (execCutsM (storedExec RL (stdRad H K ·.val)) ω s st_in prevCuts : Set ℝ) → Φ ω s E (st_in E))
    (ω : FullOmega H.L H.m PrivCoord PrivVal) (s : Fin H.m) {E : ℝ} (hE : E ∈ Ioo P.u P.v)
    (hn : E ∉ repairedFinalCuts P H S0
      (inputsOfF (storedB2 hD hmap hC₁ hclk hx cellBound G).toSweepProbData
        (storedB2 hD hmap hC₁ hclk hx cellBound G).toFamSweep _ S0 hbuf0 ht) ω) :
    Φ ω s E (exState RL P.u P.v (resetRoot (stdRad H K ·.val)) (resetRoot (coreRad H K₂ ·.val))
      (initStageState P H S0 E) E ω s.val) := by
  rw [← (storedRun_state_eq hD hmap hC₁ hclk hx cellBound G hα hCθ hK N hC B0 hS hNx S0 hbuf0 ht hcl
    ω s.val s.isLt.le hE hn).1]
  exact run_transport (storedB2 hD hmap hC₁ hclk hx cellBound G) _ S0 hbuf0 ht (Φ := Φ)
    (fun ω s st_in prevCuts _ hb => h ω s st_in prevCuts hb) ω s hE hn

/-- **`FirstTrials` for the exact run**, off the final cuts of the assembled run, from the inputs at one
position and soundness before every position. -/
theorem firstTrials_storedRun (hcl : ∀ s, RL.clear s = clearLoc P H PrivCoord PrivVal B0 C s) {C_pre : ℝ}
    (hsb : ∀ ω (s : Fin H.m) st_in prevCuts,
      bufC Ic π C_ord c_o (ExtraQ π (recAnd RL Qf)) s ω st_in prevCuts → ∀ E ∈ Ioo P.u P.v,
        E ∉ (execCutsM (storedExec RL (stdRad H K ·.val)) ω s st_in prevCuts : Set ℝ) →
        ∀ j, SoundBefore (sched F A_pass stageSign s) ω
          (sweepDec (RL.sweep s) P.u P.v ω (runPair RL P.u P.v ω s.val) E) (st_in E) j)
    (hin : FirstStep RL (stdRad H K ·.val) (bufC Ic π C_ord c_o (ExtraQ π (recAnd RL Qf))) C_pre) :
    FirstTrials RL (resetRoot (stdRad H K ·.val)) (resetRoot (coreRad H K₂ ·.val)) (initStageState P H S0)
      (repairedFinalCuts P H S0
        (inputsOfF (storedB2 hD hmap hC₁ hclk hx cellBound G).toSweepProbData
          (storedB2 hD hmap hC₁ hclk hx cellBound G).toFamSweep _ S0 hbuf0 ht)) C_pre :=
  fun ω s _ hE hn => storedRun_transport hD hmap hC₁ hclk hx cellBound G hα hCθ hK N hC B0 hS hNx S0
    hbuf0 ht hcl
    (Φ := fun ω s E st => ∀ j (hj : j < (sched F A_pass stageSign s).order.length),
      let acc := prefixAccM (sched F A_pass stageSign s) ω
        (sweepDec (RL.sweep s) P.u P.v ω (runPair RL P.u P.v ω s.val) E) st j
      GapAPass.TrialIn ((sched F A_pass stageSign s).cfg (sched F A_pass stageSign s).order[j]) acc.st
        acc.mass (stageSign acc.st) A_pass C_pre)
    (fun ω s st_in prevCuts hb E hE hn j hj =>
      hin ω s st_in prevCuts hb E hE hn j hj (hsb ω s st_in prevCuts hb E hE hn j)) ω s hE hn

end Transport

end

end Anderson3D.GapCGlue
