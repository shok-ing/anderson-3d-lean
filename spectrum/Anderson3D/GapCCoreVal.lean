import Anderson3D.GapCCoreEnv

/-!
# Part C, commit core: the stored vector of the second reset as a value of `ResetLoc`

* `mid2Val_eq` : at an energy off the cuts of the commit, the stored vector at `x` is the value
  `(RL.reset2 s).val x r e` for the records `r` after the clearing step at `E`, at an energy `e` of
  `(P.u, P.v)`; `E` and `e` lie in one cell of the cuts `(RL.reset2 s).sub x r _`, both off them.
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

/-- Records of the stored run after the clearing step of stage `s`. -/
abbrev clearRec (RL : RunLoc sch) (ω : FullOmega H.L H.m PrivCoord PrivVal) (s : Fin H.m) (E : ℝ) :
    Torus3D H.L → SRec := (clearPair RL P.u P.v ω s (runPair RL P.u P.v ω s.val)).2 E

/-- Input cell of the second reset at `x`. -/
abbrev clearCell (RL : RunLoc sch) (ω : FullOmega H.L H.m PrivCoord PrivVal) (s : Fin H.m) (E : ℝ)
    (x : Torus3D H.L) : Set ℝ :=
  cellOf (((RL.reset2 s).Nb x).biUnion (clearPair RL P.u P.v ω s (runPair RL P.u P.v ω s.val)).1) E

/-- The cuts of the second reset are among the node cuts at the end of the stage. -/
lemma resetCuts_sub_endCuts {RL : RunLoc sch} (ω : FullOmega H.L H.m PrivCoord PrivVal) (s : Fin H.m)
    (hJ : s.val + 1 ≤ H.J_clear) (x : Torus3D H.L) :
    ancCuts ((RL.reset2 s).layer (FullOmega H.L H.m PrivCoord PrivVal) id) ω
      (clearPair RL P.u P.v ω s (runPair RL P.u P.v ω s.val)).1
      (clearPair RL P.u P.v ω s (runPair RL P.u P.v ω s.val)).2 x ⊆ endCuts RL ω s := by
  intro c hc
  refine Finset.mem_biUnion.mpr ⟨x, Finset.mem_univ x, ?_⟩
  rw [runPair_succ, stagePair_clear ω s hJ]
  exact Finset.mem_biUnion.mpr ⟨x, Finset.mem_singleton_self x, hc⟩

/-- **The stored vector of the second reset as a value of `ResetLoc`.** -/
theorem mid2Val_eq {RL : RunLoc sch} (hD : RunLocOK RL P.u P.v)
    {ω : FullOmega H.L H.m PrivCoord PrivVal} {s : Fin H.m} (hJ : s.val + 1 ≤ H.J_clear) {E : ℝ}
    (hE : E ∈ Ioo P.u P.v) (hc : E ∉ endCuts RL ω s) (x : Torus3D H.L) :
    ∃ e ∈ Ioo P.u P.v,
      mid2Val RL P.u P.v ω s (runPair RL P.u P.v ω s.val) E x =
        (RL.reset2 s).val x (clearRec RL ω s E) e ∧
      Replay.sameCell ((RL.reset2 s).sub x (clearRec RL ω s E) (clearCell RL ω s E x)) E e ∧
      E ∉ (RL.reset2 s).sub x (clearRec RL ω s E) (clearCell RL ω s E x) ∧
      e ∉ (RL.reset2 s).sub x (clearRec RL ω s E) (clearCell RL ω s E x) := by
  have hC := clearPair_const ω hD s (runPair_const ω hD s.val)
  have hL := (hD.reset2 s).reads (FullOmega H.L H.m PrivCoord PrivVal) id
  have hcx := fun h => hc (resetCuts_sub_endCuts (RL := RL) ω s hJ x h)
  obtain ⟨h1, h2, h3⟩ := ancRep_spec
    (L := (RL.reset2 s).layer (FullOmega H.L H.m PrivCoord PrivVal) id) (ω := ω) (c := x) hE hcx
  obtain ⟨h4, h5⟩ := (sameCell_ancCuts hL hC x E _).mp h1
  exact ⟨_, h2, rfl, h5, notMem_sub_of_ancCuts hL hC hcx (sameCell_refl' _ E),
    notMem_sub_of_ancCuts hL hC h3 h4⟩

end

end Anderson3D.GapCCore
