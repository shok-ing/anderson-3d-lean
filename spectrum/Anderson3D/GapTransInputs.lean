import Anderson3D.GapTransEntry
import Anderson3D.GapAPreExact
import Anderson3D.GapASchedRow

/-!
# Transfer stored → exact, 17: the inputs of soundness

`trialInputs_of_start`: `GapA.Sched.TrialInputs` for a family predicate from the data at the start of each stage
(`StageStart`) and the fixed data of the trials (`TrialFix`).
-/

namespace Anderson3D.GapTrans

open Set
open Anderson3D Anderson3D.StageState Anderson3D.SweepReset Anderson3D.OrdinaryTile Anderson3D.GapA.Exec
open Anderson3D.GapLoc Anderson3D.OrdinaryTile.GapAPre Anderson3D.GapA.Sched
open Anderson3D.GapALegal hiding SiteOK
open Anderson3D.GapALegalForm Anderson3D.GapAJoin Anderson3D.Multiscale Anderson3D.GapA
open Anderson3D.Multiscale.MasterRepair3 (FamPred)
open AndersonTools

noncomputable section

variable {PrivCoord : Type} [Fintype PrivCoord] [DecidableEq PrivCoord]
  {PrivVal : PrivCoord → Type} [∀ c, Fintype (PrivVal c)] [∀ c, DecidableEq (PrivVal c)]
  {P : ScaleParams} {H : HorizonConfig P} {P_priv : Replay.FiniteProductSpace PrivCoord PrivVal}
  {I : SchedInp P H} {pSite : PrivCoord → Torus3D H.L} {F : SeedFam P_priv I pSite} {A_pass : ℝ}

/-- **The inputs of soundness** from the start of the stages and the fixed data of the trials. -/
theorem trialInputs_of_start (RL : RunLoc fun s : Fin H.m => sched F A_pass stageSign s) (Kr c' : ℝ)
    (B : FamPred H PrivCoord PrivVal) {CD R₀ Rv η : ℝ} {hC : 0 ≤ schedC I.B} {hCD : 0 ≤ CD} {hA0 : 0 ≤ A_pass}
    {hCsp : 0 ≤ P.C_sp} {ηs τ τ' hz : FullOmega H.L H.m PrivCoord PrivVal → Fin H.m → Torus3D H.L → Bool}
    {c₀ : Fin H.m → SiteConst} {e : Fin H.m → ℝ} {δ c ν ρ₀ N ρ r : Fin H.m → ℝ} {nB : Fin H.m → ℕ}
    (hst : ∀ ω (s : Fin H.m) st_in prevCuts, B s ω st_in prevCuts → ∀ E ∈ Ioo P.u P.v, E ∉ (prevCuts : Set ℝ) →
      StageStart F A_pass stageSign s ω (st_in E) CD R₀ Rv η hC hCD hA0 hCsp (ηs ω s) (τ ω s) (τ' ω s)
        (hz ω s) (c₀ s) (e s))
    (hX : ∀ s : Fin H.m, xAux P ≤ (H.clock s.val)⁻¹)
    (hF : ∀ (s : Fin H.m) (k : Fin (I.grid s).nT) (aux : Bool),
      TrialFix (I.cfg s k aux) (schedBox I s k) (H.clock s.val)⁻¹ (δ s) (4 * (H.clock s.val) ^ (5000 : ℕ)) η A_pass
        (P.C_A + 3) ((cRows P + 1) * (H.clock s.val) ^ Freedman.aStarPar) (ρ₀ s) (N s)
        (rowK (rowParOf P (schedC I.B) CD A_pass hC hCD hA0) (clkOf H s.val)) (c s) (ν s) (ρ s) (r s)
        ((H.clock s.val) ^ (6000 : ℕ)) (resetK c' (H.clock s.val)) (nB s)) :
    TrialInputs RL Kr c' B := by
  intro ω s st_in prevCuts hB E hE hn
  have hp : E ∉ (prevCuts : Set ℝ) := fun h => hn (by
    unfold execCutsM
    simp only [Finset.coe_union, Set.mem_union, Finset.mem_coe] at h ⊢
    tauto)
  have h := hst ω s st_in prevCuts hB E hE hp
  refine ⟨_, _, η, _, _, _, _, _, _, _, _, _, _, hF s, fun j hj hS => ?_⟩
  have hb := beforeIn_of_sound h hS
  exact ⟨entryFacts_main h.stage hb (hX s) hj, entryFacts_retry h.stage hb (hX s) hj⟩

end

end Anderson3D.GapTrans
