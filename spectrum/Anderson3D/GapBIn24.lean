import Anderson3D.GapBIn22
import Anderson3D.GapBIn23
import Anderson3D.GapASchedReads3

/-!
# Part B inputs, section 24: `PostSweepReplay` for the concrete schedule

* `recConst_runNode` : the clause `RecConst` of the commit family for the node cuts `runNode RL`.
* `runNode_sub_swNode` : `runNode RL` lies in the replay cuts, if the cuts after the first reset lie in
  the cuts of the preliminary resets.
* `postSweepReplay_sched` : `PostSweepReplay` along the run for `schedRunLoc`, below the clock `radT`, if
  the two stored resets read within `t_{s+1}^-10`.
* `concreteReplay` : the same for `corePre (coreOfConcrete …)`, for any commit family; this is the input
  `hrep` of `bandHeatInputs`, `bandHeatContract`, `bandClearingRule`.
-/

namespace Anderson3D.GapBIn

open Set
open Anderson3D
open Anderson3D.StageState
open Anderson3D.HeatExec
open Anderson3D.Stage0Discharge
open Anderson3D.Multiscale
open Anderson3D.Multiscale.MasterRepair3
open Anderson3D.GapB
open Anderson3D.GapLoc
open Anderson3D.GapCGlue
open Anderson3D.GapA.Exec
open Anderson3D.GapA.Sched
open Anderson3D.GapCCore (runNode)
open Anderson3D.FullAssemblyRepaired
open Anderson3D.FullAssemblyRepaired3
open AndersonTools

noncomputable section

section General

variable {P : ScaleParams} {H : HorizonConfig P}
  {PrivCoord : Type} [Fintype PrivCoord] [DecidableEq PrivCoord]
  {PrivVal : PrivCoord → Type} [∀ c, Fintype (PrivVal c)] [∀ c, DecidableEq (PrivVal c)]

omit [Fintype PrivCoord] [DecidableEq PrivCoord] [∀ c, Fintype (PrivVal c)]
  [∀ c, DecidableEq (PrivVal c)] in
/-- **`RecConst` for `runNode`** from the stored records in the mid-stage predicate. -/
theorem recConst_runNode
    {sch : (s : Fin H.m) → SweepSchedule P H (FullOmega H.L H.m PrivCoord PrivVal) s.val}
    {RL : RunLoc sch} (hD : RunLocOK RL P.u P.v) {Ic : Buf0.Incl P} {π : Buf0.Par} {C_ord c_o C₁ : ℝ}
    {Qfm : FamPred H PrivCoord PrivVal} {ω : FullOmega H.L H.m PrivCoord PrivVal} {s : Fin H.m}
    {pre : StageTransitionOutput P H (fullOmegaTrueSign ω) s.val}
    (h : bufMidC Ic π C_ord c_o (ExtraQm π C₁ (recAndM RL Qfm)) (s.val + 1) ω pre.nextState
      pre.stageCuts) : RecConst pre (runNode RL ω s) :=
  GapCCore.recConst_of_rec hD (h.2.rest.1 s rfl).1

/-- `runNode` lies in the replay cuts at the predecessors of the clearing anchor. -/
theorem runNode_sub_swNode {P_priv : Replay.FiniteProductSpace PrivCoord PrivVal}
    {privSite : PrivCoord → Torus3D H.L}
    (sw : SweepResetExecContract P H PrivCoord PrivVal P_priv privSite)
    {sch : (s : Fin H.m) → SweepSchedule P H (FullOmega H.L H.m PrivCoord PrivVal) s.val}
    {RL : RunLoc sch} {ω : FullOmega H.L H.m PrivCoord PrivVal} {s : Fin H.m}
    (h : ∀ x, midCuts RL ω s x ⊆ sw.dagCuts ω (.prelimReset s x)) (y : Torus3D H.L) :
    runNode RL ω s y ⊆ swNode sw ω s y := sub_swNode_of_prelim sw y fun x _ => h x

variable {P_priv : Replay.FiniteProductSpace PrivCoord PrivVal} {privSite : PrivCoord → Torus3D H.L}
  {I : SchedInp P H} {F : SeedFam P_priv I privSite} {A_pass : ℝ} {B0 : ℕ} {C : ℝ} {T : StoredData I}
  {S1 : Stage0StartData P H}
  {Ic : Buf0.Incl P} {π : Buf0.Par} {C_ord c_o C₁ : ℝ} {Qfm Buf : FamPred H PrivCoord PrivVal}
  (SW : FamSweep P H PrivCoord PrivVal Buf
    (bufMidC Ic π C_ord c_o (ExtraQm π C₁ (recAndM (schedRunLoc F A_pass B0 C T S1) Qfm))))
  (CM : FamCommit P H PrivCoord PrivVal Buf
    (bufMidC Ic π C_ord c_o (ExtraQm π C₁ (recAndM (schedRunLoc F A_pass B0 C T S1) Qfm))))
  (S0 : Stage0StartData P H)
  (hbuf0 : ∀ ω : FullOmega H.L H.m PrivCoord PrivVal, Buf 0 ω (initStageState P H S0) S0.initCuts)

/-- **`PostSweepReplay` along the run of the concrete schedule.** -/
theorem postSweepReplay_sched (hT : StoredDataOK T) (ht : H.clock 0 ≤ radT I.B P.Nc P.q)
    (h1 : ∀ s x, ∀ y ∈ (T.reset1 s).Nb x,
      (ResetGeom.torusL1Dist H.L x y : ℝ) ≤ H.clock (s.val + 1) ^ (-10 : ℝ))
    (h2 : ∀ s x, ∀ y ∈ (T.reset2 s).Nb x,
      (ResetGeom.torusL1Dist H.L x y : ℝ) ≤ H.clock (s.val + 1) ^ (-10 : ℝ)) :
    PostSweepReplay P H PrivCoord PrivVal privSite (famPre SW CM S0 hbuf0)
      (runNode (schedRunLoc F A_pass B0 C T S1)) :=
  postSweepReplay_fam SW CM S0 hbuf0 (schedRunLocOK F A_pass B0 C hT S1) (fun _ _ => rfl)
    (fun s k => I.K0_sub_test s k false)
    (fun _ s' hs S _ _ h => sched_seedDiff F A_pass stageSign s' S (Nat.succ_le_succ hs) h)
    (runGeom_sched F A_pass B0 C hT S1 (ht.trans (min_le_left _ _)) h1 h2) (hrad_sched H I.B ht)

end General

section Band

variable {a b : ℝ} (ha : -6 < a) (hab : a ≤ b) (hb : b < 6) (q : ℝ) (hq_lo : 3 / 4 < q)
  (hq_lt1 : q < 1) (Nc : ℕ) (hNc : 1 ≤ Nc) (σ_exec σ : ℝ) (hσ0 : 0 < σ)
  (hσ_lt : σ < min σ_exec (stage0SigmaThresh a b))
  (H : HorizonConfig (bandP ha hab hb q hq_lo hq_lt1 Nc hNc σ_exec σ hσ0 hσ_lt))
  (ht0 : H.clock 0 ≤ stage0TimeThresh (bandDelta (bandU a b) (bandV a b)))
  {α Cθ Kc C_ord c_o : ℝ} (hα : 0 < α) (hKc : 0 ≤ Kc)
  (hNum : GapCLegal.InstallNumerics _ H (GapCLegal.stdScales H C_ord c_o)) (h4 : H.clock 0 ≤ 1 / 4)
  (hR : ∀ s, Buf0.AllRooms _ H (incl3 ha hab hb q hq_lo hq_lt1 Nc hNc σ_exec σ hσ0 hσ_lt)
    (profile3 q hq_lo hq_lt1 hα) s (budget3 H α Cθ s))
  (hS : Buf0.CoreSmall (bandP ha hab hb q hq_lo hq_lt1 Nc hNc σ_exec σ hσ0 hσ_lt)
    (profile3 q hq_lo hq_lt1 hα) Kc)
  {PrivCoord : Type} [Fintype PrivCoord] [DecidableEq PrivCoord]
  {PrivVal : PrivCoord → Type} [∀ c, Fintype (PrivVal c)] [∀ c, DecidableEq (PrivVal c)]
  (P_priv : Replay.FiniteProductSpace PrivCoord PrivVal) (privSite : PrivCoord → Torus3D H.L)
  (K : GapA.SweepConsts) {Q Qfm : FamPred H PrivCoord PrivVal} {C₁ : ℝ}
  {I : SchedInp (bandP ha hab hb q hq_lo hq_lt1 Nc hNc σ_exec σ hσ0 hσ_lt) H}
  {F : SeedFam P_priv I privSite} {A_pass : ℝ} {B0 : ℕ} {C : ℝ} {T : StoredData I}
  {S1 : Stage0StartData (bandP ha hab hb q hq_lo hq_lt1 Nc hNc σ_exec σ hσ0 hσ_lt) H}
  (X : GapA.SweepExecutionB2 _ H PrivCoord PrivVal P_priv privSite K
    (bufC (incl3 ha hab hb q hq_lo hq_lt1 Nc hNc σ_exec σ hσ0 hσ_lt)
      (profile3 q hq_lo hq_lt1 hα) C_ord c_o Q)
    (bufMidC (incl3 ha hab hb q hq_lo hq_lt1 Nc hNc σ_exec σ hσ0 hσ_lt)
      (profile3 q hq_lo hq_lt1 hα) C_ord c_o (ExtraQm (profile3 q hq_lo hq_lt1 hα) C₁
        (recAndM (schedRunLoc F A_pass B0 C T S1) Qfm))))
  (hQ0 : ∀ ω : FullOmega H.L H.m PrivCoord PrivVal,
    Q 0 ω (initStageState _ H (bandS0 ha hab hb q hq_lo hq_lt1 Nc hNc σ_exec σ hσ0 hσ_lt H ht0))
      (bandS0 ha hab hb q hq_lo hq_lt1 Nc hNc σ_exec σ hσ0 hσ_lt H ht0).initCuts)
  (D : CommitFamily3 (incl3 ha hab hb q hq_lo hq_lt1 Nc hNc σ_exec σ hσ0 hσ_lt)
    (profile3 q hq_lo hq_lt1 hα) C_ord c_o (ExtraQm (profile3 q hq_lo hq_lt1 hα) C₁
      (recAndM (schedRunLoc F A_pass B0 C T S1) Qfm)) (budget3 H α Cθ))
  (hQc : ∀ ω s hclear pre hb', Q (s.val + 1) ω
    (GapC.commitOfData pre (commitStep3 hNum h4 hR D ω s hclear pre hb')).nextState
    (GapC.commitOfData pre (commitStep3 hNum h4 hR D ω s hclear pre hb')).stageCuts)

/-- **`PostSweepReplay` for the states of the concrete core.** -/
theorem concreteReplay (hT : StoredDataOK T) (ht : H.clock 0 ≤ radT I.B Nc q)
    (h1 : ∀ s x, ∀ y ∈ (T.reset1 s).Nb x,
      (ResetGeom.torusL1Dist H.L x y : ℝ) ≤ H.clock (s.val + 1) ^ (-10 : ℝ))
    (h2 : ∀ s x, ∀ y ∈ (T.reset2 s).Nb x,
      (ResetGeom.torusL1Dist H.L x y : ℝ) ≤ H.clock (s.val + 1) ^ (-10 : ℝ)) :
    PostSweepReplay _ H PrivCoord PrivVal privSite
      (corePre (coreOfConcrete ha hab hb q hq_lo hq_lt1 Nc hNc σ_exec σ hσ0 hσ_lt H ht0 hα hKc hNum h4 hR
        hS P_priv privSite K Q _ X hQ0 D hQc))
      (runNode (schedRunLoc F A_pass B0 C T S1)) :=
  postSweepReplay_sched _ _ _ _ hT ht h1 h2

end Band

end

end Anderson3D.GapBIn
