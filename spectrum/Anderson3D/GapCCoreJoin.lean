import Anderson3D.GapCCoreAlpha
import Anderson3D.GapCCoreStored
import Anderson3D.GapASchedLink4

/-!
# Part C, commit core: the commit family of the stored run

`RL` is the stored run, with clearing data `clearLoc … B0 C`.  The mid-stage predicate carries its
records: `Qmx = recAndM RL Qfm`, and the boundary predicate `Qx = recAnd RL Qf`; `Qf`, `Qfm` are free.

* The node cuts of the clearing anchors are `runNode RL` (`GapCCoreStored`).
* `recConst_run` : `RecConst` for them.
* `SecondNear` : the precision of the stored vector of the second reset; the only input.
* `commitRun` : the commit family for the budget exponent `α`; `commitRun_fields` : its fields.
* `recQ_commitRun` : the clause `RecQ RL` after the commit.
* `extraQ_commitRun` : the input `hQc` of `coreOfConcrete`.
-/

namespace Anderson3D.GapCCore

open Set
open Anderson3D Anderson3D.StageState Anderson3D.StageTrans Anderson3D.SweepReset
open Anderson3D.HeatExec Anderson3D.Multiscale Anderson3D.Multiscale.MasterRepair3
open Anderson3D.GapBIn Anderson3D.GapCGlue Anderson3D.GapCLegal Anderson3D.GapALegal
open Anderson3D.GapCRow Anderson3D.GapAReset2 Anderson3D.FullAssemblyRepaired3
open Anderson3D.GapLoc Anderson3D.GapA.Exec Anderson3D.GapA.Sched
open AndersonTools

noncomputable section

variable {P : ScaleParams} {H : HorizonConfig P} {PrivCoord : Type} {PrivVal : PrivCoord → Type}
  {sch : (s : Fin H.m) → SweepSchedule P H (FullOmega H.L H.m PrivCoord PrivVal) s.val}

/-- The records of the sweep output, from the clause `RecQm RL`. -/
lemma hasRec_of_recQm {RL : RunLoc sch} {ω : FullOmega H.L H.m PrivCoord PrivVal} {s : Fin H.m}
    {st : ℝ → GlobalStageState H.L} {cuts : Finset ℝ} (h : RecQm RL (s.val + 1) ω st cuts) :
    ∀ E ∈ Ioo P.u P.v, E ∉ cuts →
      HasRec (st E) ((midPair RL P.u P.v ω s (runPair RL P.u P.v ω s.val)).2 E) :=
  fun E hE hc => (h s rfl).1 E hE (by exact_mod_cast hc)

/-- **`RecConst`** from the clause `RecQm RL`. -/
theorem recConst_run {RL : RunLoc sch} (hD : RunLocOK RL P.u P.v)
    {ω : FullOmega H.L H.m PrivCoord PrivVal} {s : Fin H.m}
    {pre : StageTransitionOutput P H (fullOmegaTrueSign ω) s.val}
    (h : RecQm RL (s.val + 1) ω pre.nextState pre.stageCuts) : RecConst pre (GapCCore.runNode RL ω s) :=
  GapCCore.recConst_of_rec hD (h s rfl).1

/-- The state after a reset, for two descriptions of the committed sets. -/
lemma updateActiveR_sets {st : GlobalStageState H.L} {σ : ℝ} {η : Torus3D H.L → Bool}
    {V V' F F' : Finset (Torus3D H.L)} (hV : V = V') (hF : F = F') (rE) (val : Torus3D H.L → ℂ) :
    ∃ rE' rS', updateActiveR (applySimultaneousCommit st σ η V F) rE (fun i => val i.1) =
      updateActiveR (applySimultaneousCommit st σ η V' F') rE' rS' ∧ ∀ i, rS' i = val i.1 := by
  subst hV hF
  exact ⟨rE, _, rfl, fun _ => rfl⟩

variable [Fintype PrivCoord] [DecidableEq PrivCoord] [∀ c, Fintype (PrivVal c)]
  [∀ c, DecidableEq (PrivVal c)] {I : Buf0.Incl P} {π : Buf0.Par}

/-- All cuts of the commit at stage `s + 1`. -/
abbrev allCuts (RL : RunLoc sch) (B0 : ℕ) (C : ℝ) (ω : FullOmega H.L H.m PrivCoord PrivVal)
    (s : Fin H.m) (pre : StageTransitionOutput P H (fullOmegaTrueSign ω) s.val) : Finset ℝ :=
  clrCuts pre (GapCCore.runNode RL ω s) B0 ∪
    extraCuts (GapCCore.runNode RL) B0 C (fun ω s _ => endCuts RL ω s) ω s pre

omit [Fintype PrivCoord] [DecidableEq PrivCoord] [∀ c, Fintype (PrivVal c)]
  [∀ c, DecidableEq (PrivVal c)] in
lemma endCuts_sub_allCuts (RL : RunLoc sch) (B0 : ℕ) (C : ℝ)
    (ω : FullOmega H.L H.m PrivCoord PrivVal) (s : Fin H.m)
    (pre : StageTransitionOutput P H (fullOmegaTrueSign ω) s.val) :
    endCuts RL ω s ⊆ allCuts RL B0 C ω s pre :=
  Finset.subset_union_right.trans Finset.subset_union_right

/-- **Precision of the stored second reset**: along every buffered sweep output, off the cuts of the
commit, the stored vector is within `t ^ 5000` of the exact root of the ball equation. -/
def SecondNear (RL : RunLoc sch) (B0 : ℕ) (C K : ℝ)
    (Bm : FamPred H PrivCoord PrivVal) : Prop :=
  ∀ ω (s : Fin H.m), s.val + 1 ≤ H.J_clear →
    ∀ pre : StageTransitionOutput P H (fullOmegaTrueSign ω) s.val,
    Bm (s.val + 1) ω pre.nextState pre.stageCuts →
    ∀ E ∈ Ioo P.u P.v, E ∉ (allCuts RL B0 C ω s pre : Set ℝ) →
      let V := clrV pre (GapCCore.runNode RL ω s) B0 C (allCuts RL B0 C ω s pre) E
      let F := clrF pre (GapCCore.runNode RL ω s) B0 C (allCuts RL B0 C ω s pre) E
      ∀ i : {x // x ∈ (cst P.σ (fullOmegaTrueSign ω) (pre.nextState E) V F).activeSet},
        ‖mid2Val RL P.u P.v ω s (runPair RL P.u P.v ω s.val) E i.1 -
          (((cst P.σ (fullOmegaTrueSign ω) (pre.nextState E) V F).site i.1).rExact +
            secondResetZ (P := P) (H := H) (coreRad H K s.val) (fullOmegaTrueSign ω) (pre.nextState E)
              V F i)‖ ≤ (pre.nextState E).t ^ (5000 : ℕ)

section Family

variable {P₀ : ScaleParams} {C C₁ K α Cθ t₀ C_ord c_o : ℝ} (hα : α ≤ rootExp) (hCθ : 0 ≤ Cθ)
  (hK : CoreConsts P₀ (cOut P C) C₁ K Cθ t₀) (N : CoreNumA P₀ α Cθ t₀ H I π C_ord c_o) (hC : 0 ≤ C)
  {RL : RunLoc sch} (hD : RunLocOK RL P.u P.v) {Qf Qfm : FamPred H PrivCoord PrivVal} (B0 : ℕ)
  (hS : SecondNear RL B0 C K (bufMidC I π C_ord c_o (ExtraQm π C₁ (recAndM RL Qfm))))

/-- **The commit family of the stored run.** -/
def commitRun : CommitFamily3 I π C_ord c_o (ExtraQm π C₁ (recAndM RL Qfm)) (budget3 H α Cθ) :=
  commitFamilyA hα hCθ hK N hC (GapCCore.runNode RL) B0 (fun ω s _ => endCuts RL ω s)
    (fun _ _ _ _ hb => recConst_run hD hb.2.rest.1)
    fun ω s hJ pre hb => storedReset_run hD ω s hJ pre _ _ (endCuts_sub_allCuts RL B0 C ω s pre)
      (coreRad H K s.val) (hS ω s hJ pre hb)

/-- **The fields of the commit family** used by `runFollows_of_commit` and the installation rule. -/
theorem commitRun_fields (ω : FullOmega H.L H.m PrivCoord PrivVal) (s : Fin H.m)
    (hc : s.val + 1 ≤ H.J_clear) (pre : StageTransitionOutput P H (fullOmegaTrueSign ω) s.val)
    (hb : bufMidC I π C_ord c_o (ExtraQm π C₁ (recAndM RL Qfm)) (s.val + 1) ω pre.nextState
      pre.stageCuts) :
    let Z := commitRun hα hCθ hK N hC hD B0 hS ω s hc pre hb
    clrCuts pre (GapCCore.runNode RL ω s) B0 ⊆ Z.cuts ∧ Z.V = clrV pre (GapCCore.runNode RL ω s) B0 C Z.cuts ∧
      Z.F = clrF pre (GapCCore.runNode RL ω s) B0 C Z.cuts ∧ Z.b = coreRad H K s.val ∧
      Z.rs = mid2Val RL P.u P.v ω s (runPair RL P.u P.v ω s.val) ∧ endCuts RL ω s ⊆ Z.cuts :=
  ⟨Finset.subset_union_left, rfl, rfl, rfl, rfl, endCuts_sub_allCuts RL B0 C ω s pre⟩

/-- **The records after the commit.** -/
theorem recQ_commitRun (hcl : ∀ s, RL.clear s = clearLoc P H PrivCoord PrivVal B0 C s)
    (ω : FullOmega H.L H.m PrivCoord PrivVal) (s : Fin H.m)
    (hc : s.val + 1 ≤ H.J_clear) (pre : StageTransitionOutput P H (fullOmegaTrueSign ω) s.val)
    (hb : bufMidC I π C_ord c_o (ExtraQm π C₁ (recAndM RL Qfm)) (s.val + 1) ω pre.nextState
      pre.stageCuts) :
    RecQ RL (s.val + 1) ω
      (GapC.commitOfData pre (commitStep3 N.num N.h4 N.rooms (commitRun hα hCθ hK N hC hD B0 hS)
        ω s hc pre hb)).nextState
      (GapC.commitOfData pre (commitStep3 N.num N.h4 N.rooms (commitRun hα hCθ hK N hC hD B0 hS)
        ω s hc pre hb)).stageCuts := by
  have hr : RecQm RL (s.val + 1) ω pre.nextState pre.stageCuts := hb.2.rest.1
  have hsub : clrCuts pre (GapCCore.runNode RL ω s) B0 ⊆ allCuts RL B0 C ω s pre := Finset.subset_union_left
  refine recQ_commit hD s hc hr (stageCuts_sub_clrCuts.trans hsub) (fun x => ?_) fun E hE hn => ?_
  · refine Finset.Subset.trans (fun e he => ?_) (endCuts_sub_allCuts RL B0 C ω s pre)
    refine Finset.mem_biUnion.mpr ⟨x, Finset.mem_univ x, ?_⟩
    rw [runPair_succ]
    exact he
  · have hn' : E ∉ allCuts RL B0 C ω s pre := by exact_mod_cast hn
    obtain ⟨h1, h2⟩ := clearVF_eq hD (hcl s) (runPair_const ω hD s.val) (hasRec_of_recQm hr) hE hsub hn'
    have hσ : (RL.clear s).σ = P.σ := by rw [hcl s]; rfl
    have hη : (RL.clear s).η ω = fullOmegaTrueSign ω := by rw [hcl s]; rfl
    rw [hσ, hη, GapC.commitOfData_nextState]
    exact updateActiveR_sets h1.symm h2.symm _
      (mid2Val RL P.u P.v ω s (runPair RL P.u P.v ω s.val) E)

/-- **The input `hQc` of `coreOfConcrete`**, given the free clause `Qf` after the commit. -/
theorem extraQ_commitRun (hcl : ∀ s, RL.clear s = clearLoc P H PrivCoord PrivVal B0 C s)
    (hf : ∀ ω (s : Fin H.m) hc pre hb, Qf (s.val + 1) ω
      (GapC.commitOfData pre (commitStep3 N.num N.h4 N.rooms (commitRun hα hCθ hK N hC hD B0 hS)
        ω s hc pre hb)).nextState
      (GapC.commitOfData pre (commitStep3 N.num N.h4 N.rooms (commitRun hα hCθ hK N hC hD B0 hS)
        ω s hc pre hb)).stageCuts)
    (ω : FullOmega H.L H.m PrivCoord PrivVal) (s : Fin H.m) (hc : s.val + 1 ≤ H.J_clear)
    (pre : StageTransitionOutput P H (fullOmegaTrueSign ω) s.val)
    (hb : bufMidC I π C_ord c_o (ExtraQm π C₁ (recAndM RL Qfm)) (s.val + 1) ω pre.nextState
      pre.stageCuts) :
    ExtraQ π (recAnd RL Qf) (s.val + 1) ω
      (GapC.commitOfData pre (commitStep3 N.num N.h4 N.rooms (commitRun hα hCθ hK N hC hD B0 hS)
        ω s hc pre hb)).nextState
      (GapC.commitOfData pre (commitStep3 N.num N.h4 N.rooms (commitRun hα hCθ hK N hC hD B0 hS)
        ω s hc pre hb)).stageCuts :=
  commitStep3_extra N.num N.h4 N.rooms (commitRun hα hCθ hK N hC hD B0 hS)
    (fun ω s hc pre hb => ⟨recQ_commitRun hα hCθ hK N hC hD B0 hS hcl ω s hc pre hb,
      hf ω s hc pre hb⟩) ω s hc pre hb

end Family

end

end Anderson3D.GapCCore
