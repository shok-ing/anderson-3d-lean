import Anderson3D.MasterRepair3Wiring
import Anderson3D.GapCGlueBirth

/-!
# Part C glue: the run of the assembly has the pending and terminal sets of the execution

If the post-sweep state of the two-level sweep `X` is, on the run, the end state of the mass-aware
sweep, then `RunSweepSets` holds for the assembled inputs.
-/

namespace Anderson3D.GapCGlue

open scoped BigOperators
open Anderson3D Anderson3D.StageState Anderson3D.Multiscale Anderson3D.Multiscale.MasterRepair3
open Anderson3D.GapA.Exec Anderson3D.GapA.Sched Anderson3D.GapC
open AndersonTools

noncomputable section

variable {P : ScaleParams} {H : HorizonConfig P}
  {PrivCoord : Type} [Fintype PrivCoord] [DecidableEq PrivCoord]
  {PrivVal : PrivCoord → Type} [∀ c, Fintype (PrivVal c)] [∀ c, DecidableEq (PrivVal c)]
  {P_priv : Replay.FiniteProductSpace PrivCoord PrivVal} {privSite : PrivCoord → Torus3D H.L}
  {K : GapA.SweepConsts} {Buf BufMid : FamPred H PrivCoord PrivVal}

/-- **`RunSweepSets` for the assembled inputs.** -/
theorem runSweepSets_ofF (X : GapA.SweepExecutionB2 P H PrivCoord PrivVal P_priv privSite K Buf BufMid)
    (CM : FamCommit P H PrivCoord PrivVal Buf BufMid) (S0 : Stage0StartData P H)
    (hbuf0 : ∀ ω : FullOmega H.L H.m PrivCoord PrivVal, Buf 0 ω (initStageState P H S0) S0.initCuts)
    (ht : HeatProcessExecContract P H PrivCoord PrivVal P_priv privSite
      (swOfF X.toSweepProbData X.toFamSweep CM S0 hbuf0))
    (out : FullOmega H.L H.m PrivCoord PrivVal → Fin H.m → (ℝ → GlobalStageState H.L) → ℝ →
      GlobalStageState H.L)
    (hX : ∀ (ω : FullOmega H.L H.m PrivCoord PrivVal) (s : Fin H.m) (E : ℝ),
      X.sweepState ω s (famRun X.toFamSweep CM S0 hbuf0 ω s.val s.isLt.le).state
        (famRun X.toFamSweep CM S0 hbuf0 ω s.val s.isLt.le).cuts
        (famRun X.toFamSweep CM S0 hbuf0 ω s.val s.isLt.le).legal
        (famRun X.toFamSweep CM S0 hbuf0 ω s.val s.isLt.le).buf E =
      out ω s (famRun X.toFamSweep CM S0 hbuf0 ω s.val s.isLt.le).state E) :
    RunSweepSets (J := inputsOfF X.toSweepProbData X.toFamSweep CM S0 hbuf0 ht) S0 out := by
  refine ⟨fun ω k hk E _ _ => ?_, fun ω k hk E _ _ => ?_⟩
  · rw [runSweepOut_eq_famRun X.toSweepProbData X.toFamSweep CM S0 hbuf0 ht ω k hk,
      repairedRun_eq_famRun X.toSweepProbData X.toFamSweep CM S0 hbuf0 ht ω k
        (Nat.le_of_succ_le hk), ← hX ω ⟨k, Nat.lt_of_succ_le hk⟩ E]
    ext x
    simp only [GlobalStageState.terminalSet, Finset.mem_filter, Finset.mem_univ, true_and]
    rfl
  · rw [runSweepOut_eq_famRun X.toSweepProbData X.toFamSweep CM S0 hbuf0 ht ω k hk,
      repairedRun_eq_famRun X.toSweepProbData X.toFamSweep CM S0 hbuf0 ht ω k
        (Nat.le_of_succ_le hk), ← hX ω ⟨k, Nat.lt_of_succ_le hk⟩ E]
    exact GapA.sweepTransitionB2_pendingSet X ω ⟨k, Nat.lt_of_succ_le hk⟩ _ _ _ _ E

end

end Anderson3D.GapCGlue
