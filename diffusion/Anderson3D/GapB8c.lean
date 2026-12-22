import Anderson3D.GapB8a
import Anderson3D.GapB8b

/-!
# Part B, section 8c: the P1/P2 disjuncts of `richStepNumFailCond` never hold off `concreteBranchFail`

Mid-step form of `richRun_P1_of_not_fail` / `richRun_P2_of_not_fail`, stated on the prospective
state `richStepMid` when the spatial stop does not trigger.

No `sorry`, no custom axioms.
-/

namespace Anderson3D.HeatExec

open Anderson3D.AdaptiveHeat
open AndersonTools

noncomputable section

section GapB8c

variable {L : ℕ} [NeZero L] (ctx : HeatExecCtx L)

/-- Off the fail event, `checkP1` and `checkP2` pass on the prospective mid-step state. -/
theorem richStepMid_checkP1P2_of_not_fail (a : HeatBranchAddr ctx.M_init ctx.M_child ctx.J_max)
    {ω : {x // x ∈ ctx.D.extCoords} → Bool} (hω : ω ∉ concreteBranchFail ctx a) {k : ℕ} (hk : k < ctx.N)
    (hact : (richRun ctx a k ω).status = .active) {c : {w // w ∈ ctx.D.extCoords}}
    (hc : (richRun ctx a k ω).nextPivot = some c)
    (hsp : (projBranchState ctx (richRun ctx a k ω)).spatialStopTriggered c (ω c) = false) :
    checkP1 ctx (richStepMid ctx (richRun ctx a k ω) c (ω c)).G_full = true ∧
      checkP2 ctx (richStepMid ctx (richRun ctx a k ω) c (ω c)) = true := by
  have key : checkP1 ctx (richStepMid ctx (richRun ctx a k ω) c (ω c)).G_full = false ∨
      checkP2 ctx (richStepMid ctx (richRun ctx a k ω) c (ω c)) = false → False := fun h => by
    have hcond : richStepNumFailCond ctx (richStepMid ctx (richRun ctx a k ω) c (ω c)) := by
      unfold richStepNumFailCond
      exact Or.inr (h.elim Or.inl fun h2 => Or.inr (Or.inl h2))
    have hrun : richRun ctx a (k + 1) ω =
        { richStepMid ctx (richRun ctx a k ω) c (ω c) with status := .numFail } := by
      rw [b8_run_succ ctx a ω hact hc]
      dsimp only [richStepWith]
      rw [ite_eq_right (by rw [hsp]; decide), ite_eq_left hcond]
    have hnd : (richRun ctx a (k + 1) ω).status ≠ .deadBranch := by rw [hrun]; exact fun h => HeatStopStatus.noConfusion h
    have hns : (richRun ctx a (k + 1) ω).status ≠ .spatialFail := by rw [hrun]; exact fun h => HeatStopStatus.noConfusion h
    have h1 := richRun_checkP1_of_not_fail ctx a hω hk hnd hns
    have h2 := richRun_checkP2_of_not_fail ctx a hω hk hnd hns
    rw [hrun] at h1 h2
    rcases h with h | h
    · exact Bool.noConfusion (h.symm.trans h1)
    · exact Bool.noConfusion (h.symm.trans h2)
  exact ⟨Bool.not_eq_false _ |>.mp fun h => key (Or.inl h), Bool.not_eq_false _ |>.mp fun h => key (Or.inr h)⟩

end GapB8c

end

end Anderson3D.HeatExec
