import Anderson3D.GapBIn17
import Anderson3D.MasterRepair3Wiring
import Anderson3D.FullAssemblyRepaired3
import Anderson3D.GapCGlueCore

/-!
# Part B inputs, section 18: the heat inputs over the assembled sweep

* `mkHeatTrialInputsOf` : `HeatTrialInputs` for node cuts contained in the cuts of the predecessors of the
  clearing anchor (`mkHeatTrialInputs` is the case of equality).
* `famPre` : the states after the first reset along the honest two-level run. It is defined before any
  heat contract; `runPre_eq_famPre` identifies it with `GapCGlue.runPre` for every heat contract, so
  there is no circle between the contexts and the heat contract.
* `coreHeatInputs`, `coreHeatContract`, `coreOtherFails` : the trial inputs over `C.sw` for a core
  `C : StageCoreB3`, their heat contract, and `GapCGlue.OtherFails` for the run with this contract.

The input is `PostSweepReplay` for `famPre`. It is proved in `postSweepReplay_sched` (module `GapBIn24`).
-/

namespace Anderson3D.GapBIn

open Set
open Anderson3D
open Anderson3D.StageState
open Anderson3D.HeatExec
open Anderson3D.ResetGeom
open Anderson3D.Multiscale
open Anderson3D.Multiscale.MasterRepair3
open Anderson3D.GapB
open Anderson3D.FullAssemblyRepaired3
open AndersonTools

noncomputable section

variable {P : ScaleParams} {H : HorizonConfig P}

section General

variable {PrivCoord : Type} [Fintype PrivCoord] [DecidableEq PrivCoord]
    {PrivVal : PrivCoord → Type} [∀ c, Fintype (PrivVal c)] [∀ c, DecidableEq (PrivVal c)]
    {P_priv : Replay.FiniteProductSpace PrivCoord PrivVal} {privSite : PrivCoord → Torus3D H.L}

/-- **`HeatTrialInputs` from the run's states**, for node cuts below those of the replay graph. -/
def mkHeatTrialInputsOf
    {pre : ∀ (ω : FullOmega H.L H.m PrivCoord PrivVal) (s : Fin H.m),
      StageTransitionOutput P H (fullOmegaTrueSign ω) s.val}
    {node : FullOmega H.L H.m PrivCoord PrivVal → Fin H.m → Torus3D H.L → Finset ℝ}
    (sw : SweepResetExecContract P H PrivCoord PrivVal P_priv privSite)
    (hrep : PostSweepReplay P H PrivCoord PrivVal privSite pre node)
    (hnode : ∀ ω (s : Fin H.m), s.val + 1 ≤ H.J_clear → ∀ y, node ω s y ⊆ swNode sw ω s y)
    (hok : ∀ s : Fin H.m, s.val + 1 ≤ H.J_clear → HeatEntryClockOK P (H.clock (s.val + 1))) (B0 : ℕ) :
    HeatTrialInputs P H PrivCoord PrivVal P_priv privSite sw (heatConstsOf P B0) where
  inputs := heatInputs pre node B0
  consts := fun s y ω ctx hctx => by
    obtain ⟨_, lo, hi, _, hmem⟩ := (mem_heatInputs pre node B0).mp hctx
    have hc := isLocalCtx_of_mem hmem
    exact ⟨hc.consts, hc.inp.t_eq, hc.inp.lam_eq, hc.inp.tf_eq⟩
  count := fun s y hJ ω => by
    classical
    unfold heatInputs
    rw [ite_eq_left hJ]
    refine (Finset.card_biUnion_le_card_mul _ _ 1 fun lo _ => localCtxs_card _ _ _ _ _ _ _).trans ?_
    rw [mul_one]
    exact (card_cellIdx_le P _).trans (Nat.succ_le_succ (Finset.card_le_card (hnode ω s hJ y)))
  past := fun s y ctx ω₁ ω₂ hag => by
    have hag' : ∀ c ∉ futureFlipCoords ctx.D.extCoords (s.val + 1), ω₁ c = ω₂ c := fun c hc =>
      hag c (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hc⟩)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h => heatInputs_past_aux hrep hok h hag',
      fun h => heatInputs_past_aux hrep hok h fun c hc => (hag' c hc).symm⟩
  rep := fun _ _ _ _ hctx _ hx => GapCGlue.heatInputs_rep hrep hok hctx hx
  local_occ := fun s y ctx ω₁ ω₂ hag => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨heatInputs_local_aux hrep hag, heatInputs_local_aux hrep fun c hc => (hag c hc).symm⟩
  local_ext := fun s y ω ctx hctx =>
    (heatInputs_ext hrep hok hctx).1.trans (recBall_sub_heatBall s y)

variable {Buf BufMid : FamPred H PrivCoord PrivVal}
    (SW : FamSweep P H PrivCoord PrivVal Buf BufMid) (CM : FamCommit P H PrivCoord PrivVal Buf BufMid)
    (S0 : Stage0StartData P H)
    (hbuf0 : ∀ ω : FullOmega H.L H.m PrivCoord PrivVal, Buf 0 ω (initStageState P H S0) S0.initCuts)

/-- **The states after the first reset along the honest two-level run.** -/
def famPre (ω : FullOmega H.L H.m PrivCoord PrivVal) (s : Fin H.m) :
    StageTransitionOutput P H (fullOmegaTrueSign ω) s.val :=
  SW.run ω s (famRun SW CM S0 hbuf0 ω s.val s.isLt.le).state (famRun SW CM S0 hbuf0 ω s.val s.isLt.le).cuts
    (famRun SW CM S0 hbuf0 ω s.val s.isLt.le).legal (famRun SW CM S0 hbuf0 ω s.val s.isLt.le).buf

/-- The family satisfies the mid-stage predicate. -/
lemma famPre_bufMid (ω : FullOmega H.L H.m PrivCoord PrivVal) (s : Fin H.m) :
    BufMid (s.val + 1) ω (famPre SW CM S0 hbuf0 ω s).nextState (famPre SW CM S0 hbuf0 ω s).stageCuts :=
  SW.buf_mid ω s _ _ _ _

/-- **For every heat contract, the sweeps of the assembled run are `famPre`.** -/
theorem runPre_eq_famPre (SP : MasterRepair2.SweepProbData P H PrivCoord PrivVal P_priv privSite)
    (ht : HeatProcessExecContract P H PrivCoord PrivVal P_priv privSite (swOfF SP SW CM S0 hbuf0)) :
    GapCGlue.runPre S0 (inputsOfF SP SW CM S0 hbuf0 ht) = famPre SW CM S0 hbuf0 := by
  funext ω s
  exact runSweepOut_eq_famRun SP SW CM S0 hbuf0 ht ω s.val s.isLt

end General

/-! ## The core of the assembly -/

section Core

variable {S0 : Stage0StartData P H} (C : StageCoreB3 P H S0)

/-- States after the first reset along the run of the core. -/
def corePre (ω : FullOmega H.L H.m C.PrivCoord C.PrivVal) (s : Fin H.m) :
    StageTransitionOutput P H (fullOmegaTrueSign ω) s.val :=
  famPre C.X.toFamSweep C.CM S0 C.hbuf0 ω s

theorem runPre_eq_corePre
    (ht : HeatProcessExecContract P H C.PrivCoord C.PrivVal C.P_priv C.privSite C.sw) :
    GapCGlue.runPre S0 (C.inputs ht) = corePre C :=
  runPre_eq_famPre C.X.toFamSweep C.CM S0 C.hbuf0 C.X.toSweepProbData ht

/-- The node cuts of the sweep contract are those of the replay graph of `C.X`: they do not depend on
the commit. -/
theorem swNode_core : swNode C.sw = GapCGlue.dagNode C.X.toSweepProbData.dagCuts := rfl

variable {node : FullOmega H.L H.m C.PrivCoord C.PrivVal → Fin H.m → Torus3D H.L → Finset ℝ}
    (hrep : PostSweepReplay P H C.PrivCoord C.PrivVal C.privSite (corePre C) node)
    (hnode : ∀ ω (s : Fin H.m), s.val + 1 ≤ H.J_clear → ∀ y, node ω s y ⊆ swNode C.sw ω s y)
    {B0 : ℕ} (hs : HeatRunSmall P H B0)

/-- **`HeatTrialInputs` over the assembled sweep**, from the states of the run. -/
def coreHeatInputs :
    HeatTrialInputs P H C.PrivCoord C.PrivVal C.P_priv C.privSite C.sw (heatConstsOf P B0) :=
  mkHeatTrialInputsOf C.sw hrep hnode hs.hok B0

/-- The heat contract over the assembled sweep. -/
def coreHeatContract {C_heat : ℝ} (hC : C.K.C_heat_cut ≤ C_heat) :
    HeatProcessExecContract P H C.PrivCoord C.PrivVal C.P_priv C.privSite C.sw :=
  heatContract C.sw (swOfF_dagProps C.X C.CM S0 C.hbuf0 hC) (coreHeatInputs C hrep hnode hs) hs.clock

include hrep in
/-- `PostSweepReplay` for the run with any heat contract. -/
theorem coreReplay_run (ht : HeatProcessExecContract P H C.PrivCoord C.PrivVal C.P_priv C.privSite C.sw) :
    PostSweepReplay P H (C.inputs ht).PrivCoord (C.inputs ht).PrivVal (C.inputs ht).privSite
      (GapCGlue.runPre S0 (C.inputs ht)) node := by
  rw [runPre_eq_corePre C ht]
  exact hrep

/-- **`OtherFails` for the run with this heat contract.** -/
theorem coreOtherFails {C_heat : ℝ} (hC : C.K.C_heat_cut ≤ C_heat) {C₅ : ℝ} (h5 : 1 / 5 ≤ C₅) :
    GapCGlue.OtherFails (GapCGlue.runPre S0 (C.inputs (coreHeatContract C hrep hnode hs hC))) node B0 C₅
      (coreHeatContract C hrep hnode hs hC).heatNumFail := by
  rw [runPre_eq_corePre C _]
  exact otherFails (coreHeatInputs C hrep hnode hs) rfl h5

/-- **The installation rule for the core**, for commit data which install and fail as the decisions
do. -/
def coreClearingRule {C_heat : ℝ} (hC : C.K.C_heat_cut ≤ C_heat) {C₅ : ℝ} (h5 : 1 / 5 ≤ C₅)
    (hBR : Freedman.BPar ≤ B0) (hχ : 10 ≤ C.K.C_chi)
    (hcuts : ∀ ω (k : ℕ) (hk : k + 1 ≤ H.m) hcl,
      GapCGlue.clrCuts (GapCGlue.runPre S0 (C.inputs (coreHeatContract C hrep hnode hs hC)) ω
        ⟨k, Nat.lt_of_succ_le hk⟩) (node ω ⟨k, Nat.lt_of_succ_le hk⟩) B0 ⊆
        ((C.R (coreHeatContract C hrep hnode hs hC)).D ω k hk hcl).stageCuts)
    (hV : ∀ ω (k : ℕ) (hk : k + 1 ≤ H.m) hcl,
      ((C.R (coreHeatContract C hrep hnode hs hC)).D ω k hk hcl).V_del =
        GapCGlue.clrV (GapCGlue.runPre S0 (C.inputs (coreHeatContract C hrep hnode hs hC)) ω
          ⟨k, Nat.lt_of_succ_le hk⟩) (node ω ⟨k, Nat.lt_of_succ_le hk⟩) B0 C₅
          ((C.R (coreHeatContract C hrep hnode hs hC)).D ω k hk hcl).stageCuts)
    (hF : ∀ ω (k : ℕ) (hk : k + 1 ≤ H.m) hcl,
      ((C.R (coreHeatContract C hrep hnode hs hC)).D ω k hk hcl).failPending =
        GapCGlue.clrF (GapCGlue.runPre S0 (C.inputs (coreHeatContract C hrep hnode hs hC)) ω
          ⟨k, Nat.lt_of_succ_le hk⟩) (node ω ⟨k, Nat.lt_of_succ_le hk⟩) B0 C₅
          ((C.R (coreHeatContract C hrep hnode hs hC)).D ω k hk hcl).stageCuts) :
    GapC.RunClearingRule (C.R (coreHeatContract C hrep hnode hs hC)) :=
  GapCGlue.runClearingRule_of_dec _ (coreReplay_run C hrep _) hs.hok (by linarith) hs.lam hs.clock hBR hχ
    hs.quarter (coreOtherFails C hrep hnode hs hC h5) hcuts hV hF

end Core

end

end Anderson3D.GapBIn
