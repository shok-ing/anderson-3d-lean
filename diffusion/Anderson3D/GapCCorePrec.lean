import Anderson3D.GapCCoreVal
import Anderson3D.GapLocResetLoc

/-!
# Part C, commit core: precision of the stored second reset

* `ResetPrecision` : the precision of a stored reset at a state `S` with `U = 0`, from a state `st`
  with the same kinds, potentials and `ℓ`; a statement about one torus and one pair of states, for
  constants fixed before the clock.
* `secondNear_of_precision` : `SecondNear` for the stored run whose second reset is `resetLoc`.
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

/-- **Precision of a stored reset** for the constants `κ` (start), `Cr` (depth) and clocks `≤ t₁`. -/
def ResetPrecision (c_r A_min M_G M_A M_a M_r ρ C_met κ Cr t₁ : ℝ) : Prop :=
  ∀ (kf : Factor) (L : ℕ) [NeZero L], 3 ≤ L → ∀ S st : GlobalStageState L, 0 < S.t → S.t ≤ t₁ →
    (∀ i ∈ S.activeSet, 0 < (S.site i).ℓ) → IsUnit (termBlockReal S).det →
    ResetCoords S c_r A_min M_G M_A M_a M_r ρ →
    (∀ x y : Torus3D L, (ResetGeom.torusL1Dist L x y : ℝ) / 2 - C_met * S.t ^ (-(103 / 100 : ℝ)) ≤
      ResetGeom.collapsedDist L S.terminalSet x y) →
    4 * (Nat.ceil (2 * (C_met * S.t ^ (-(103 / 100 : ℝ)))) + 2) + 2 < L →
    (∀ i ∈ S.activeSet, S.siteU i = 0) → EnvEq S st →
    (∀ i ∈ S.activeSet, ‖(st.site i).rStored - (S.site i).rExact‖ ≤ κ / Real.log (2 / S.t)) →
    ∀ y ∈ S.activeSet, Replay.sameCell (resetCuts kf Cr c_r st y) S.E st.E →
      S.E ∉ resetCuts kf Cr c_r st y → st.E ∉ resetCuts kf Cr c_r st y →
      ‖storedReset (resetBall S.t) (resetDepth Cr S.t) st y - (S.site y).rExact‖ ≤ S.t ^ (5000 : ℕ)

variable {P : ScaleParams} {H : HorizonConfig P}
  {PrivCoord : Type} [Fintype PrivCoord] [DecidableEq PrivCoord]
  {PrivVal : PrivCoord → Type} [∀ c, Fintype (PrivVal c)] [∀ c, DecidableEq (PrivVal c)]
  {sch : (s : Fin H.m) → SweepSchedule P H (FullOmega H.L H.m PrivCoord PrivVal) s.val}
  {I : Buf0.Incl P} {π : Buf0.Par}

/-- **`SecondNear` from the precision of a stored reset.** `hstart` is the clock condition `coreEx`; `c'` is
the lower bound of the damping used by the stored reset. -/
theorem secondNear_of_precision {P₀ : ScaleParams} {C C₁ K α Cθ t₀ C_ord c_o κ Cr t₁ c' : ℝ}
    (hc0 : 0 < c') (hc' : c' ≤ P.c_r)
    (hα : α ≤ rootExp) (hCθ : 0 ≤ Cθ) (hK : CoreConsts P₀ (cOut P C) C₁ K Cθ t₀)
    (N : CoreNumA P₀ α Cθ t₀ H I π C_ord c_o) (hC : 0 ≤ C) {RL : RunLoc sch}
    (hD : RunLocOK RL P.u P.v) {Qfm : FamPred H PrivCoord PrivVal} (B0 : ℕ)
    (hcl : ∀ s, RL.clear s = clearLoc P H PrivCoord PrivVal B0 C s)
    (hrs : ∀ s : Fin H.m, RL.reset2 s = resetLoc H.L H.κ Cr c' (H.clock (s.val + 1)))
    (hP : ResetPrecision c' P.c_A (diagC P) P.C_A P.M_aux P.C_r P.ρ_shift P.C_met κ Cr t₁)
    (ht₁ : H.clock 0 ≤ t₁)
    (hstart : ∀ s, budget3 H α Cθ s + H.clock (s + 1) ^ (5000 : ℕ) ≤
      κ / Real.log (2 / H.clock (s + 1))) :
    SecondNear RL B0 C K (bufMidC I π C_ord c_o (ExtraQm π C₁ (recAndM RL Qfm))) := by
  refine secondNear_of_root hα hCθ hK N hC hD B0 fun ω s hJ pre hb E hE hc r₂ hroot i hi => ?_
  have hr : RecQm RL (s.val + 1) ω pre.nextState pre.stageCuts := hb.2.rest.1
  have hF : E ∉ pre.stageCuts := fun h =>
    hc (Finset.mem_union_left _ (stageCuts_sub_clrCuts h))
  obtain ⟨e1, e2⟩ := runNst_env hD hcl hr hE hc r₂ hroot
  obtain ⟨e, -, hval, hcell, hE1, he1⟩ := mid2Val_eq hD hJ hE
    (fun h => hc (endCuts_sub_allCuts RL B0 C ω s pre h)) i
  have hSE : (runNst RL B0 C K ω s pre E r₂).E = E := hb.1.2.energy E hE (by exact_mod_cast hF)
  have hSt := hroot.t_eq
  rw [hrs s] at hval hcell hE1 he1
  set S := runNst RL B0 C K ω s pre E r₂ with hS
  set r := clearRec RL ω s E with hrdef
  rw [hval, ← hSt]
  rw [← hSt] at hcell hE1 he1
  refine hP H.κ H.L (by have := H.hL_ge8; omega) S (recEnv S.t e r) (hSt ▸ H.clock_pos _)
    (hSt ▸ (GapC.clock_le_zero H _).trans ht₁) hroot.ell hroot.term
    { hroot.coords with hcr := hc0, hr_im := fun x hx => hc'.trans (hroot.coords.hr_im x hx) } hroot.met ?_ hroot.root
    ⟨rfl, fun x => (e1 x).1, fun x => (e1 x).2.1, fun x => (e1 x).2.2⟩
    (fun x hx => (e2 x hx).trans (by rw [hSt]; exact hstart s.val)) i hi ?_ ?_ he1
  · rw [hSt]; exact lattice_size (Nat.succ_le_of_lt s.isLt) (N.entry _)
  · rw [hSE]; exact hcell
  · rw [hSE]; exact hE1

end

end Anderson3D.GapCCore
