import Anderson3D.GapBIn18

/-!
# Part B inputs, section 19: node cuts from the cuts of the preliminary resets

`sub_swNode_of_prelim` : if the cuts used at the sites of `recBall H s y` lie in the replay cuts of the
preliminary resets of these sites, their union lies in `swNode`. This is the hypothesis `hnode` of
`coreHeatInputs` for the node family of `GapLoc.postSweepReplay_of_run` with `W = recBall H`.
-/

namespace Anderson3D.GapBIn

open Set
open Anderson3D
open Anderson3D.StageState
open Anderson3D.ResetGeom
open Anderson3D.Multiscale
open Anderson3D.GapB
open AndersonTools

noncomputable section

variable {P : ScaleParams} {H : HorizonConfig P}
    {PrivCoord : Type} [Fintype PrivCoord] [DecidableEq PrivCoord]
    {PrivVal : PrivCoord → Type} [∀ c, Fintype (PrivVal c)] [∀ c, DecidableEq (PrivVal c)]
    {P_priv : Replay.FiniteProductSpace PrivCoord PrivVal} {privSite : PrivCoord → Torus3D H.L}

theorem sub_swNode_of_prelim (sw : SweepResetExecContract P H PrivCoord PrivVal P_priv privSite)
    {ω : FullOmega H.L H.m PrivCoord PrivVal} {s : Fin H.m} (y : Torus3D H.L)
    {cut : Torus3D H.L → Finset ℝ}
    (h : ∀ x ∈ recBall H s y, cut x ⊆ sw.dagCuts ω (.prelimReset s x)) :
    (recBall H s y).biUnion cut ⊆ swNode sw ω s y := fun c hc => by
  obtain ⟨x, hx, hcx⟩ := Finset.mem_biUnion.mp hc
  refine Finset.mem_biUnion.mpr ⟨.prelimReset s x,
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, h x hx hcx⟩
  · simp only [ReplayNode.layer]
  · change torusL1Dist H.L y x ≤ Nat.ceil (H.clock (s.val + 1) ^ (-10 : ℝ))
    exact Nat.cast_le.mp ((Finset.mem_filter.mp hx).2.trans (Nat.le_ceil _))

end

end Anderson3D.GapBIn
