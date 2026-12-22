import Anderson3D.GapBIn21
import Anderson3D.GapCCoreStored
import Anderson3D.GapLocPost
import Anderson3D.GapCGlueLoc
import Anderson3D.GapAExec2StoredRun

/-!
# Part B inputs, section 22: `PostSweepReplay` along the run

The mid-stage predicate `bufMidC … (ExtraQm … (recAndM RL Qfm))` holds for `famPre` at every stage. It
contains the energy labels, the reports of all coupled sites, the clause that auxiliary sites are
pending, and the stored records. So the state hypotheses of `GapLoc.postSweepReplay_of_run` hold for
every two-level sweep and commit with this predicate, without a hypothesis on the decisions.

* `famPre_energy`, `famPre_rec`, `famPre_report`, `famPre_coupled` : these four facts.
* `postSweepReplay_fam` : `PostSweepReplay` for `famPre`, from the geometry `RunGeom` of the stored run,
  one inequality between radii, and the locality of the tile seeds in later flips (`hseed`).
-/

namespace Anderson3D.GapBIn

open Set
open Anderson3D
open Anderson3D.StageState
open Anderson3D.ResetGeom
open Anderson3D.HeatExec
open Anderson3D.Multiscale
open Anderson3D.Multiscale.MasterRepair3
open Anderson3D.GapB
open Anderson3D.GapLoc
open Anderson3D.GapCGlue
open Anderson3D.GapA.Exec
open Anderson3D.GapCCore (runNode)
open Anderson3D.FullAssemblyRepaired3
open AndersonTools

noncomputable section

variable {P : ScaleParams} {H : HorizonConfig P}
  {PrivCoord : Type} [Fintype PrivCoord] [DecidableEq PrivCoord]
  {PrivVal : PrivCoord → Type} [∀ c, Fintype (PrivVal c)] [∀ c, DecidableEq (PrivVal c)]

section Facts

variable {sch : (s : Fin H.m) → SweepSchedule P H (FullOmega H.L H.m PrivCoord PrivVal) s.val}
  {RL : RunLoc sch} {Ic : Buf0.Incl P} {π : Buf0.Par} {C_ord c_o C₁ : ℝ}
  {Qfm Buf : FamPred H PrivCoord PrivVal}
  (SW : FamSweep P H PrivCoord PrivVal Buf (bufMidC Ic π C_ord c_o (ExtraQm π C₁ (recAndM RL Qfm))))
  (CM : FamCommit P H PrivCoord PrivVal Buf (bufMidC Ic π C_ord c_o (ExtraQm π C₁ (recAndM RL Qfm))))
  (S0 : Stage0StartData P H)
  (hbuf0 : ∀ ω : FullOmega H.L H.m PrivCoord PrivVal, Buf 0 ω (initStageState P H S0) S0.initCuts)
  (ω : FullOmega H.L H.m PrivCoord PrivVal) (s : Fin H.m) {E : ℝ} (hE : E ∈ Ioo P.u P.v)
  (hF : E ∉ (famPre SW CM S0 hbuf0 ω s).stageCuts)

include hE hF

theorem famPre_energy : ((famPre SW CM S0 hbuf0 ω s).nextState E).E = E :=
  (famPre_bufMid SW CM S0 hbuf0 ω s).1.2.energy E hE hF

/-- The states carry the stored records of the run. -/
theorem famPre_rec : HasRec ((famPre SW CM S0 hbuf0 ω s).nextState E) (midRec RL ω s E) :=
  ((famPre_bufMid SW CM S0 hbuf0 ω s).2.rest.1 s rfl).1 E hE hF

/-- Every coupled site carries its report of stage `s + 1`. -/
theorem famPre_report (x : Torus3D H.L)
    (hx : (((famPre SW CM S0 hbuf0 ω s).nextState E).site x).kind = .coupled) :
    (((famPre SW CM S0 hbuf0 ω s).nextState E).site x).a =
      stageReportAt P.σ P.q H.m (fullOmegaTrueSign ω x) (fun i => ω (.inr (.inl (x, i)))) (s.val + 1) :=
  (famPre_bufMid SW CM S0 hbuf0 ω s).1.2.sign_cons E hE hF x hx

/-- An active site which is not pending is coupled. -/
theorem famPre_coupled (x : Torus3D H.L)
    (hx : x ∈ ((famPre SW CM S0 hbuf0 ω s).nextState E).activeSet)
    (hp : x ∉ ((famPre SW CM S0 hbuf0 ω s).nextState E).pendingSet) :
    (((famPre SW CM S0 hbuf0 ω s).nextState E).site x).kind = .coupled := by
  have hne := (Finset.mem_filter.mp hx).2
  cases h : (((famPre SW CM S0 hbuf0 ω s).nextState E).site x).kind with
  | coupled => rfl
  | terminal => exact absurd h hne
  | auxiliary =>
    exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne,
      (famPre_bufMid SW CM S0 hbuf0 ω s).2.aux E hE hF x h⟩) hp

end Facts

section Replay

variable {privSite : PrivCoord → Torus3D H.L}
  {sch : (s : Fin H.m) → SweepSchedule P H (FullOmega H.L H.m PrivCoord PrivVal) s.val}
  {RL : RunLoc sch} {Ic : Buf0.Incl P} {π : Buf0.Par} {C_ord c_o C₁ : ℝ}
  {Qfm Buf : FamPred H PrivCoord PrivVal}
  (SW : FamSweep P H PrivCoord PrivVal Buf (bufMidC Ic π C_ord c_o (ExtraQm π C₁ (recAndM RL Qfm))))
  (CM : FamCommit P H PrivCoord PrivVal Buf (bufMidC Ic π C_ord c_o (ExtraQm π C₁ (recAndM RL Qfm))))
  (S0 : Stage0StartData P H)
  (hbuf0 : ∀ ω : FullOmega H.L H.m PrivCoord PrivVal, Buf 0 ω (initStageState P H S0) S0.initCuts)

/-- **`PostSweepReplay` along the run.** -/
theorem postSweepReplay_fam (hD : RunLocOK RL P.u P.v)
    (hη : ∀ s ω, (RL.clear s).η ω = fullOmegaTrueSign ω)
    (hU : ∀ s k, ((sch s).cfg k).U_phys ⊆ ((sch s).cfg k).Q_test)
    (hseed : ∀ (s s' : Fin H.m), s'.val ≤ s.val → ∀ (S : Finset (Torus3D H.L))
      (ω ω' : FullOmega H.L H.m PrivCoord PrivVal),
      (∀ c ∉ futureFlipCoords S (s.val + 1), ω c = ω' c) → SeedDiff (sch s') S ω ω')
    {M : ℕ} {ρ : Fin H.m → LayerRad} (hG : RunGeom privSite RL M ρ)
    (hrad : ∀ s : Fin H.m, H.clock (s.val + 1) ^ (-10 : ℝ) + midRad M (ρ s) (runRad M ρ s.val) ≤
      H.clock (s.val + 1) ^ (-11 : ℝ)) :
    PostSweepReplay P H PrivCoord PrivVal privSite (famPre SW CM S0 hbuf0) (runNode RL) :=
  postSweepReplay_of_run hD hη hU hseed
    (midPair_loc hG hD) (fun _ _ => Finset.Subset.refl _)
    (fun s _ _ hx => suppBall_sub privSite (Finset.mem_filter.mp hx).2 (hrad s))
    (famPre SW CM S0 hbuf0)
    (fun ω s _ _ hE hF => famPre_energy SW CM S0 hbuf0 ω s hE hF)
    (fun ω s _ _ hE hF => famPre_rec SW CM S0 hbuf0 ω s hE hF)
    (fun ω s _ _ hE hF x hx _ => famPre_report SW CM S0 hbuf0 ω s hE hF x hx)
    (fun ω s _ _ hE hF x hx hp => famPre_coupled SW CM S0 hbuf0 ω s hE hF x hx hp)

end Replay

end

end Anderson3D.GapBIn
