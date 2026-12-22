import Anderson3D.FullAssemblyRepaired3
import Anderson3D.GapCGlueWire
import Anderson3D.GapCGeoWire

/-!
# The sweep's provenance inputs of the assembly from the concrete schedule

`StageProvenance3.guard` for a core whose post-sweep state is, on the run, the end state of the
scheduled mass-aware sweep (`C_g = 60 B`), and `provenance_of_schedule`: all of `StageProvenance3`
from the same facts and the clearing rule on the run.
-/

namespace Anderson3D.FullAssemblyRepaired3

open Anderson3D Anderson3D.StageState Anderson3D.Multiscale AndersonTools
open Anderson3D.Multiscale.MasterRepair3 (famRun)
open Anderson3D.GapA.Exec Anderson3D.GapA.Sched Anderson3D.GapCGlue

noncomputable section

variable {P : ScaleParams} {H : HorizonConfig P} {S0 : Stage0StartData P H}

/-- **`StageProvenance3.guard` from the schedule.** `hX`: the sweep of the core is the scheduled one on
the run; `hsound`, `hnum`: the decisions are sound and numerical failures are charged, on the run. -/
theorem StageCoreB3.guard_of_schedule (C : StageCoreB3 P H S0)
    (ht : HeatProcessExecContract P H C.PrivCoord C.PrivVal C.P_priv C.privSite C.sw)
    {I : SchedInp P H} (F : SeedFam C.P_priv I C.privSite) (A_pass : ℝ)
    (signOf : GlobalStageState H.L → Torus3D H.L → Bool)
    (dec : FullOmega H.L H.m C.PrivCoord C.PrivVal → (s : Fin H.m) → (ℝ → GlobalStageState H.L) →
      ℝ → ∀ k, TileDecision (runSched (J := C.inputs ht) F A_pass signOf s) k)
    (hX : ∀ (ω : FullOmega H.L H.m C.PrivCoord C.PrivVal) (s : Fin H.m) (E : ℝ),
      C.X.sweepState ω s (famRun C.X.toFamSweep C.CM S0 C.hbuf0 ω s.val s.isLt.le).state
        (famRun C.X.toFamSweep C.CM S0 C.hbuf0 ω s.val s.isLt.le).cuts
        (famRun C.X.toFamSweep C.CM S0 C.hbuf0 ω s.val s.isLt.le).legal
        (famRun C.X.toFamSweep C.CM S0 C.hbuf0 ω s.val s.isLt.le).buf E =
      sweepEndM (runSched (J := C.inputs ht) F A_pass signOf s) ω
        (dec ω s (famRun C.X.toFamSweep C.CM S0 C.hbuf0 ω s.val s.isLt.le).state E)
        ((famRun C.X.toFamSweep C.CM S0 C.hbuf0 ω s.val s.isLt.le).state E))
    (hsound : RunSound (J := C.inputs ht) F A_pass signOf dec S0)
    (hnum : RunNumFailCharged (J := C.inputs ht) F A_pass signOf dec S0)
    (hBR : Freedman.BPar ≤ I.B) (hCchi : 6 * ((I.B : ℝ) + 1) ≤ C.K.C_chi)
    (hsmall : H.clock 0 ≤ birthClock P.q P.C_met I.B) :
    GapC.RunSweepBirthProvenance P H S0 (C.inputs ht) (GapC.geoGuard H (60 * (I.B : ℝ)))
      (GapC.geoRf H) (GapC.geoRc H) :=
  runSweepBirthProvenance_of_exec (J := C.inputs ht) F A_pass signOf dec
    (runSweepSets_ofF C.X C.CM S0 C.hbuf0 ht
      (fun ω s st E => sweepEndM (runSched (J := C.inputs ht) F A_pass signOf s) ω (dec ω s st E) (st E)) hX)
    hsound hnum hBR hCchi hsmall

/-- **`StageProvenance3` from the schedule and the clearing rule.** The constants are `60 B`,
`swCord B 4096` and `swSep q`. -/
def StageCoreB3.provenance_of_schedule (C : StageCoreB3 P H S0)
    (ht : HeatProcessExecContract P H C.PrivCoord C.PrivVal C.P_priv C.privSite C.sw)
    {I : SchedInp P H} (F : SeedFam C.P_priv I C.privSite) (A_pass : ℝ)
    (signOf : GlobalStageState H.L → Torus3D H.L → Bool)
    (dec : FullOmega H.L H.m C.PrivCoord C.PrivVal → (s : Fin H.m) → (ℝ → GlobalStageState H.L) →
      ℝ → ∀ k, TileDecision (runSched (J := C.inputs ht) F A_pass signOf s) k)
    (hX : ∀ (ω : FullOmega H.L H.m C.PrivCoord C.PrivVal) (s : Fin H.m) (E : ℝ),
      C.X.sweepState ω s (famRun C.X.toFamSweep C.CM S0 C.hbuf0 ω s.val s.isLt.le).state
        (famRun C.X.toFamSweep C.CM S0 C.hbuf0 ω s.val s.isLt.le).cuts
        (famRun C.X.toFamSweep C.CM S0 C.hbuf0 ω s.val s.isLt.le).legal
        (famRun C.X.toFamSweep C.CM S0 C.hbuf0 ω s.val s.isLt.le).buf E =
      sweepEndM (runSched (J := C.inputs ht) F A_pass signOf s) ω
        (dec ω s (famRun C.X.toFamSweep C.CM S0 C.hbuf0 ω s.val s.isLt.le).state E)
        ((famRun C.X.toFamSweep C.CM S0 C.hbuf0 ω s.val s.isLt.le).state E))
    (hsound : RunSound (J := C.inputs ht) F A_pass signOf dec S0)
    (hnum : RunNumFailCharged (J := C.inputs ht) F A_pass signOf dec S0)
    (hBR : Freedman.BPar ≤ I.B) (hCchi : 6 * ((I.B : ℝ) + 1) ≤ C.K.C_chi)
    (hsmall : H.clock 0 ≤ birthClock P.q P.C_met I.B)
    (hCu : 6 * ((I.B : ℝ) + 1) ≤ C.K.C_u) (hsw : H.clock 0 ≤ GapC.Geo.swClock I.B 4096)
    (hsched : ∀ s : Fin H.m, H.clock s.val ≤ schedTstar I.B)
    (rule : GapC.RunClearingRule (C.R ht)) :
    StageProvenance3 P H S0 C ht (60 * (I.B : ℝ)) (GapC.Geo.swCord I.B 4096) (GapC.Geo.swSep P.q) :=
  have hset := runSweepSets_ofF C.X C.CM S0 C.hbuf0 ht
    (fun ω s st E => sweepEndM (runSched (J := C.inputs ht) F A_pass signOf s) ω (dec ω s st E) (st E))
    hX
  have hR := runRooted_of_exec (J := C.inputs ht) F A_pass signOf dec hsched hset hsound
  { rule := rule
    guard := C.guard_of_schedule ht F A_pass signOf dec hX hsound hnum hBR hCchi hsmall
    install := hR.installProvenance hCu
    ordGroups := hR.ordInstallGroups hsw }

end

end Anderson3D.FullAssemblyRepaired3
