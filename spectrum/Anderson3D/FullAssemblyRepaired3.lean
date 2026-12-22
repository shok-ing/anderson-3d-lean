import Anderson3D.MasterRepair3Master
import Anderson3D.MasterRepair3Wiring
import Anderson3D.FullAssemblyRepaired2
import Anderson3D.GapCGeoConcrete

/-!
# Full assembly (repaired, two levels, canonical stage-0 datum)

`Buf s → sweep → BufMid (s+1) → commit → Buf (s+1)`, with `Buf`, `BufMid` free predicates on the
whole energy family (`MasterRepair3.FamPred`).  Differences from `FullAssemblyRepaired2`:

* all inputs are asked only at the canonical stage-0 datum `bandS0` (`mkMultiscaleStartData`), and
  only for horizons with `ht0 : H.clock 0 ≤ stage0TimeThresh …` (the master theorem
  `MasterRepair.anderson3d_pure_AC_of_repaired_family_canon` uses no other datum);
* the provenance of the sweep's pending sites is asked only on the run (`StageProvenance3.guard`), in
  the birth form `GapC.RunSweepBirthProvenance`;
* the geometry can be given by four provenance facts on the run (`StageProvenance3`), through
  `GapC.RunGeometryContract.ofConcrete`; numerics, covering and separation are proved there.

Conclusions are verbatim those of `anderson3d_pure_AC_of_stage_replay_inputs`; see the two `example`s
at the end.
-/

namespace Anderson3D.FullAssemblyRepaired3

open scoped BigOperators
open MeasureTheory
open Anderson3D Anderson3D.StageState Anderson3D.Stage0Discharge Anderson3D.Operator
open Anderson3D.Multiscale AndersonTools
open Anderson3D.FullAssemblyRepaired (bandP)
open Anderson3D.Multiscale.MasterRepair3 (FamPred FamCommit)

noncomputable section

/-- The canonical stage-0 datum over `bandP`. -/
abbrev bandS0 {a b : ℝ} (ha : -6 < a) (hab : a ≤ b) (hb : b < 6) (q : ℝ) (hq_lo : 3 / 4 < q)
    (hq_lt1 : q < 1) (Nc : ℕ) (hNc : 1 ≤ Nc) (σ_exec σ : ℝ) (hσ0 : 0 < σ)
    (hσ_lt : σ < min σ_exec (stage0SigmaThresh a b))
    (H : HorizonConfig (bandP ha hab hb q hq_lo hq_lt1 Nc hNc σ_exec σ hσ0 hσ_lt))
    (ht0 : H.clock 0 ≤ stage0TimeThresh (bandDelta (bandU a b) (bandV a b))) :
    Stage0StartData (bandP ha hab hb q hq_lo hq_lt1 Nc hNc σ_exec σ hσ0 hσ_lt) H :=
  mkMultiscaleStartData ha hab hb q hq_lo hq_lt1 Nc hNc σ hσ0
    (lt_of_lt_of_le hσ_lt (min_le_right _ _)) H ht0

/-- **Part A + Part C per-horizon data (two levels).** -/
structure StageCoreB3 (P : ScaleParams) (H : HorizonConfig P) (S0 : Stage0StartData P H) where
  PrivCoord : Type
  instFin : Fintype PrivCoord
  instDec : DecidableEq PrivCoord
  PrivVal : PrivCoord → Type
  instFinVal : ∀ c, Fintype (PrivVal c)
  instDecVal : ∀ c, DecidableEq (PrivVal c)
  P_priv : Replay.FiniteProductSpace PrivCoord PrivVal
  privSite : PrivCoord → Torus3D H.L
  /-- Part A sweep constants. -/
  K : GapA.SweepConsts
  /-- Stage-boundary predicate (after the commit). -/
  Buf : FamPred H PrivCoord PrivVal
  /-- Mid-stage predicate (after the sweep and first reset, before the commit). -/
  BufMid : FamPred H PrivCoord PrivVal
  /-- Part A sweep + first reset, `Buf s → BufMid (s + 1)`. -/
  X : GapA.SweepExecutionB2 P H PrivCoord PrivVal P_priv privSite K Buf BufMid
  /-- The stage-0 family satisfies `Buf 0`. -/
  hbuf0 : ∀ ω : FullOmega H.L H.m PrivCoord PrivVal, Buf 0 ω (initStageState P H S0) S0.initCuts
  /-- Part C commit data, required only on `BufMid` sweep outputs. -/
  commit : ∀ (ω : FullOmega H.L H.m PrivCoord PrivVal) (s : Fin H.m), s.val + 1 ≤ H.J_clear →
    ∀ pre : StageTransitionOutput P H (fullOmegaTrueSign ω) s.val,
    BufMid (s.val + 1) ω pre.nextState pre.stageCuts →
      GapC.CommitStepData P H (fullOmegaTrueSign ω) s.val pre
  /-- The commit output satisfies `Buf (s + 1)`. -/
  commit_buf : ∀ ω s hclear pre hb,
    Buf (s.val + 1) ω (GapC.commitOfData pre (commit ω s hclear pre hb)).nextState
      (GapC.commitOfData pre (commit ω s hclear pre hb)).stageCuts

attribute [instance] StageCoreB3.instFin StageCoreB3.instDec StageCoreB3.instFinVal
  StageCoreB3.instDecVal

/-- The single-level core of `FullAssemblyRepaired2` is a special case (`BufMid = Buf`), so the new
per-horizon inputs are no stronger than the old ones. -/
def StageCoreB3.ofSingleLevel {P : ScaleParams} {H : HorizonConfig P} {S0 : Stage0StartData P H}
    (C : FullAssemblyRepaired2.StageCoreB P H S0) : StageCoreB3 P H S0 where
  PrivCoord := C.PrivCoord
  instFin := C.instFin
  instDec := C.instDec
  PrivVal := C.PrivVal
  instFinVal := C.instFinVal
  instDecVal := C.instDecVal
  P_priv := C.P_priv
  privSite := C.privSite
  K := C.K
  Buf := FamPred.ofPointwise (GapALegal.BufferedLegal P H C.Bf)
  BufMid := FamPred.ofPointwise (GapALegal.BufferedLegal P H C.Bf)
  X := C.X.toB2
  hbuf0 := fun ω => C.hbuf0 (fullOmegaTrueSign ω)
  commit := C.commit
  commit_buf := C.commit_buf

namespace StageCoreB3

variable {P : ScaleParams} {H : HorizonConfig P} {S0 : Stage0StartData P H} (C : StageCoreB3 P H S0)

/-- The honest commit. -/
def CM : FamCommit P H C.PrivCoord C.PrivVal C.Buf C.BufMid :=
  FamCommit.ofData _ _ C.commit C.commit_buf

/-- The sweep contract (honest on `Buf` inputs). -/
def sw : SweepResetExecContract P H C.PrivCoord C.PrivVal C.P_priv C.privSite :=
  MasterRepair3.swOfF C.X.toSweepProbData C.X.toFamSweep C.CM S0 C.hbuf0

/-- The repaired inputs for a heat contract over `C.sw`. -/
def inputs (ht : HeatProcessExecContract P H C.PrivCoord C.PrivVal C.P_priv C.privSite C.sw) :
    GapC.RepairedStageReplayInputs P H :=
  MasterRepair3.inputsOfF C.X.toSweepProbData C.X.toFamSweep C.CM S0 C.hbuf0 ht

/-- Part C's run-restricted commit data on the run. -/
def R (ht : HeatProcessExecContract P H C.PrivCoord C.PrivVal C.P_priv C.privSite C.sw) :
    GapC.RunCommitData P H S0 (C.inputs ht) :=
  MasterRepair3.runCommitDataOfF C.X.toSweepProbData C.X.toFamSweep C.commit C.commit_buf S0
    C.hbuf0 ht

/-- **Check: Part C's run on the assembled inputs IS the honest two-level run.** -/
theorem run_eq_famRun (ht : HeatProcessExecContract P H C.PrivCoord C.PrivVal C.P_priv C.privSite C.sw)
    (ω : FullOmega H.L H.m C.PrivCoord C.PrivVal) (k : ℕ) (hk : k ≤ H.m) :
    GapC.repairedRun P H S0 (C.inputs ht) ω k hk =
      (MasterRepair3.famRun C.X.toFamSweep C.CM S0 C.hbuf0 ω k hk).toStageExecAcc :=
  MasterRepair3.repairedRun_eq_famRun _ _ _ S0 C.hbuf0 ht ω k hk

/-- Birth provenance (P1) on the run, from the same statement for the sweep execution. -/
theorem birthProvenance
    (hG : MasterRepair3.RunBirthGuard C.X C.CM S0 C.hbuf0 (GapC.geoRf H) (GapC.geoRc H))
    (ht : HeatProcessExecContract P H C.PrivCoord C.PrivVal C.P_priv C.privSite C.sw) :
    GapC.RunSweepBirthProvenance P H S0 (C.inputs ht) (GapA.guardRad H C.K) (GapC.geoRf H)
      (GapC.geoRc H) :=
  MasterRepair3.runSweepBirthProvenance_ofF C.X C.CM S0 C.hbuf0 hG ht

end StageCoreB3

/-- **Named inputs, part 1 (buffered)**: Part A two-level sweep + Part C commit
(`core`), at the canonical stage-0 datum only, Part B heat-trial inputs over the resulting sweep contract, uniform constants. -/
structure AssemblyCoreInputs3 (a b : ℝ) (ha : -6 < a) (hab : a ≤ b) (hb : b < 6) where
  q : ℝ
  hq_lo : 3 / 4 < q
  hq_lt1 : q < 1
  Nc : ℕ
  hNc : 1 ≤ Nc
  B0 : ℕ
  σ_exec : ℝ
  hσ_exec_pos : 0 < σ_exec
  hσ_heat : σ_exec ≤ GapB.heatSigmaExec ha hab hb q hq_lo hq_lt1 Nc hNc B0
  C_ord_cut : ℝ
  C_heat_cut : ℝ
  c_fail : ℝ
  γ_fail : ℝ
  C_chi : ℝ
  C_u : ℝ
  hCord_nn : 0 ≤ C_ord_cut
  hCheat_nn : 0 ≤ C_heat_cut
  hcfail_pos : 0 < c_fail
  hγfail_pos : 0 < γ_fail
  hcfail_le_one : c_fail ≤ 1
  hγfail_le_heat : γ_fail ≤ HeatDynamics.heatFailExp
  hCchi_ge1 : 1 ≤ C_chi
  hCu_ge1 : 1 ≤ C_u
  core : ∀ (σ : ℝ) (hσ0 : 0 < σ) (hσ_lt : σ < min σ_exec (stage0SigmaThresh a b))
    (H : HorizonConfig (bandP ha hab hb q hq_lo hq_lt1 Nc hNc σ_exec σ hσ0 hσ_lt))
    (ht0 : H.clock 0 ≤ stage0TimeThresh (bandDelta (bandU a b) (bandV a b))),
    StageCoreB3 (bandP ha hab hb q hq_lo hq_lt1 Nc hNc σ_exec σ hσ0 hσ_lt) H
      (bandS0 ha hab hb q hq_lo hq_lt1 Nc hNc σ_exec σ hσ0 hσ_lt H ht0)
  /-- Part A uniform constants. -/
  core_consts : ∀ σ hσ0 hσ_lt H ht0,
    let K := (core σ hσ0 hσ_lt H ht0).K
    K.C_ord_cut ≤ C_ord_cut ∧ K.C_heat_cut ≤ C_heat_cut ∧ c_fail ≤ K.c_fail ∧ γ_fail ≤ K.γ_fail ∧
      K.C_chi ≤ C_chi ∧ K.C_u ≤ C_u
  /-- Part B: heat-trial input map over the assembled sweep contract. -/
  heat : ∀ (σ : ℝ) (hσ0 : 0 < σ) (hσ_lt : σ < min σ_exec (stage0SigmaThresh a b))
    (H : HorizonConfig (bandP ha hab hb q hq_lo hq_lt1 Nc hNc σ_exec σ hσ0 hσ_lt))
    (ht0 : H.clock 0 ≤ stage0TimeThresh (bandDelta (bandU a b) (bandV a b))),
    GapB.HeatTrialInputs (bandP ha hab hb q hq_lo hq_lt1 Nc hNc σ_exec σ hσ0 hσ_lt) H
      (core σ hσ0 hσ_lt H ht0).PrivCoord (core σ hσ0 hσ_lt H ht0).PrivVal
      (core σ hσ0 hσ_lt H ht0).P_priv (core σ hσ0 hσ_lt H ht0).privSite
      (core σ hσ0 hσ_lt H ht0).sw
      (GapB.heatConstsOf (bandP ha hab hb q hq_lo hq_lt1 Nc hNc σ_exec σ hσ0 hσ_lt) B0)

namespace AssemblyCoreInputs3

variable {a b : ℝ} {ha : -6 < a} {hab : a ≤ b} {hb : b < 6} (A : AssemblyCoreInputs3 a b ha hab hb)

lemma hsmall (σ : ℝ) (hσ0 : 0 < σ) (hσ_lt : σ < min A.σ_exec (stage0SigmaThresh a b))
    (H : HorizonConfig (bandP ha hab hb A.q A.hq_lo A.hq_lt1 A.Nc A.hNc A.σ_exec σ hσ0 hσ_lt)) :
    H.clock 0 ≤ (GapB.heatConstsOf
      (bandP ha hab hb A.q A.hq_lo A.hq_lt1 A.Nc A.hNc A.σ_exec σ hσ0 hσ_lt) A.B0).tStar :=
  (GapB.heat_small_of_sigma ha hab hb A.q A.hq_lo A.hq_lt1 A.Nc A.hNc A.B0 σ hσ0
    (lt_of_lt_of_le hσ_lt (min_le_right _ _))
    ((lt_of_lt_of_le hσ_lt (min_le_left _ _)).trans_le A.hσ_heat) H).2

/-- The canonical stage-0 datum of the band. -/
abbrev S0 (σ : ℝ) (hσ0 : 0 < σ) (hσ_lt : σ < min A.σ_exec (stage0SigmaThresh a b))
    (H : HorizonConfig (bandP ha hab hb A.q A.hq_lo A.hq_lt1 A.Nc A.hNc A.σ_exec σ hσ0 hσ_lt))
    (ht0 : H.clock 0 ≤ stage0TimeThresh (bandDelta (bandU a b) (bandV a b))) :
    Stage0StartData (bandP ha hab hb A.q A.hq_lo A.hq_lt1 A.Nc A.hNc A.σ_exec σ hσ0 hσ_lt) H :=
  bandS0 ha hab hb A.q A.hq_lo A.hq_lt1 A.Nc A.hNc A.σ_exec σ hσ0 hσ_lt H ht0

/-- Part B's heat contract over the buffered sweep contract. -/
def ht (σ : ℝ) (hσ0 : 0 < σ) (hσ_lt : σ < min A.σ_exec (stage0SigmaThresh a b))
    (H : HorizonConfig (bandP ha hab hb A.q A.hq_lo A.hq_lt1 A.Nc A.hNc A.σ_exec σ hσ0 hσ_lt))
    (ht0 : H.clock 0 ≤ stage0TimeThresh (bandDelta (bandU a b) (bandV a b))) :
    HeatProcessExecContract (bandP ha hab hb A.q A.hq_lo A.hq_lt1 A.Nc A.hNc A.σ_exec σ hσ0 hσ_lt) H
      (A.core σ hσ0 hσ_lt H ht0).PrivCoord (A.core σ hσ0 hσ_lt H ht0).PrivVal
      (A.core σ hσ0 hσ_lt H ht0).P_priv (A.core σ hσ0 hσ_lt H ht0).privSite
      (A.core σ hσ0 hσ_lt H ht0).sw :=
  GapB.heatContract (A.core σ hσ0 hσ_lt H ht0).sw
    (MasterRepair3.swOfF_dagProps (A.core σ hσ0 hσ_lt H ht0).X (A.core σ hσ0 hσ_lt H ht0).CM
      (A.S0 σ hσ0 hσ_lt H ht0)
      (A.core σ hσ0 hσ_lt H ht0).hbuf0 (A.core_consts σ hσ0 hσ_lt H ht0).2.1)
    (A.heat σ hσ0 hσ_lt H ht0) (A.hsmall σ hσ0 hσ_lt H)

/-- The assembled repaired inputs. -/
def inputs (σ : ℝ) (hσ0 : 0 < σ) (hσ_lt : σ < min A.σ_exec (stage0SigmaThresh a b))
    (H : HorizonConfig (bandP ha hab hb A.q A.hq_lo A.hq_lt1 A.Nc A.hNc A.σ_exec σ hσ0 hσ_lt))
    (ht0 : H.clock 0 ≤ stage0TimeThresh (bandDelta (bandU a b) (bandV a b))) :
    GapC.RepairedStageReplayInputs
      (bandP ha hab hb A.q A.hq_lo A.hq_lt1 A.Nc A.hNc A.σ_exec σ hσ0 hσ_lt) H :=
  (A.core σ hσ0 hσ_lt H ht0).inputs (A.ht σ hσ0 hσ_lt H ht0)

/-- **Check: on the assembled inputs, Part C's run is the honest two-level run** (fallback unused). -/
theorem assembled_run_eq_famRun (σ : ℝ) (hσ0 : 0 < σ) (hσ_lt : σ < min A.σ_exec (stage0SigmaThresh a b))
    (H : HorizonConfig (bandP ha hab hb A.q A.hq_lo A.hq_lt1 A.Nc A.hNc A.σ_exec σ hσ0 hσ_lt))
    (ht0 : H.clock 0 ≤ stage0TimeThresh (bandDelta (bandU a b) (bandV a b)))
    (ω : FullOmega H.L H.m (A.core σ hσ0 hσ_lt H ht0).PrivCoord (A.core σ hσ0 hσ_lt H ht0).PrivVal)
    (k : ℕ) (hk : k ≤ H.m) :
    GapC.repairedRun _ H (A.S0 σ hσ0 hσ_lt H ht0) (A.inputs σ hσ0 hσ_lt H ht0) ω k hk =
      (MasterRepair3.famRun (A.core σ hσ0 hσ_lt H ht0).X.toFamSweep (A.core σ hσ0 hσ_lt H ht0).CM
        (A.S0 σ hσ0 hσ_lt H ht0) (A.core σ hσ0 hσ_lt H ht0).hbuf0 ω k hk).toStageExecAcc :=
  (A.core σ hσ0 hσ_lt H ht0).run_eq_famRun _ ω k hk

end AssemblyCoreInputs3

/-- **Named inputs, part 2: Part C geometry** (a run-tied geometry contract per horizon) with
uniform constants. -/
structure AssemblyGeometry3 {a b : ℝ} {ha : -6 < a} {hab : a ≤ b} {hb : b < 6}
    (A : AssemblyCoreInputs3 a b ha hab hb) where
  C_exp : ℝ
  C_guard : ℝ
  C_clr_rad : ℝ
  c_ord_cut : ℝ
  c_clr_cut : ℝ
  hCexp_ge1 : 1 ≤ C_exp
  hCguard_ge1 : 1 ≤ C_guard
  hCclr_ge1 : 1 ≤ C_clr_rad
  hcord_pos : 0 < c_ord_cut
  hcclr_pos : 0 < c_clr_cut
  geometry : ∀ (σ : ℝ) (hσ0 : 0 < σ) (hσ_lt : σ < min A.σ_exec (stage0SigmaThresh a b))
    (H : HorizonConfig (bandP ha hab hb A.q A.hq_lo A.hq_lt1 A.Nc A.hNc A.σ_exec σ hσ0 hσ_lt))
    (ht0 : H.clock 0 ≤ stage0TimeThresh (bandDelta (bandU a b) (bandV a b))),
    GapC.RunGeometryContract (bandP ha hab hb A.q A.hq_lo A.hq_lt1 A.Nc A.hNc A.σ_exec σ hσ0 hσ_lt)
      H (A.S0 σ hσ0 hσ_lt H ht0) (A.inputs σ hσ0 hσ_lt H ht0)
  geometry_consts : ∀ σ hσ0 hσ_lt H ht0,
    let G := geometry σ hσ0 hσ_lt H ht0
    G.C_exp ≤ C_exp ∧ G.C_guard ≤ C_guard ∧ G.C_clr_rad ≤ C_clr_rad ∧
      G.c_ord_cut ≤ c_ord_cut ∧ G.c_clr_cut ≤ c_clr_cut

/-- The repaired uniform family assembled from the two-level named inputs. -/
def assembledFamily3 {a b : ℝ} {ha : -6 < a} {hab : a ≤ b} {hb : b < 6}
    (A : AssemblyCoreInputs3 a b ha hab hb) (Gm : AssemblyGeometry3 A) :
    MasterRepair.RepairedUniformFamilyCanon a b ha hab hb where
  q := A.q
  hq_lo := A.hq_lo
  hq_lt1 := A.hq_lt1
  Nc := A.Nc
  hNc := A.hNc
  σ_exec := A.σ_exec
  hσ_exec_pos := A.hσ_exec_pos
  C_ord_cut := A.C_ord_cut
  C_heat_cut := A.C_heat_cut
  c_fail := A.c_fail
  γ_fail := A.γ_fail
  C_chi := A.C_chi
  C_u := A.C_u
  C_exp := Gm.C_exp
  C_guard := Gm.C_guard
  C_clr_rad := Gm.C_clr_rad
  c_ord_cut := Gm.c_ord_cut
  c_clr_cut := Gm.c_clr_cut
  hCord_nn := A.hCord_nn
  hCheat_nn := A.hCheat_nn
  hcfail_pos := A.hcfail_pos
  hγfail_pos := A.hγfail_pos
  hCchi_ge1 := A.hCchi_ge1
  hCu_ge1 := A.hCu_ge1
  hCexp_ge1 := Gm.hCexp_ge1
  hCguard_ge1 := Gm.hCguard_ge1
  hCclr_ge1 := Gm.hCclr_ge1
  hcord_pos := Gm.hcord_pos
  hcclr_pos := Gm.hcclr_pos
  inputs := fun σ hσ0 hσ_lt H ht0 => A.inputs σ hσ0 hσ_lt H ht0
  geometry := fun σ hσ0 hσ_lt H ht0 => Gm.geometry σ hσ0 hσ_lt H ht0
  hconsts := fun σ hσ0 hσ_lt H ht0 => by
    obtain ⟨h1, _, h2, h3, h4, h5⟩ := A.core_consts σ hσ0 hσ_lt H ht0
    exact ⟨h1, le_rfl, h2, h3, A.hcfail_le_one, A.hγfail_le_heat, h4, h5⟩
  hgeom_consts := fun σ hσ0 hσ_lt H ht0 => Gm.geometry_consts σ hσ0 hσ_lt H ht0

/-- **3D Anderson–Bernoulli pure AC spectrum + full spectrum in the band**, from Part A's two-level
sweep, Part C's commit, Part B's heat inputs and a run-tied geometry family, all at the canonical
stage-0 datum. -/
theorem anderson3d_pure_AC_buffered3
    {a b : ℝ} (ha : -6 < a) (hab : a ≤ b) (hb : b < 6)
    (A : AssemblyCoreInputs3 a b ha hab hb) (Gm : AssemblyGeometry3 A) :
    ∃ σ₀ : ℝ, 0 < σ₀ ∧
      ∀ σ : ℝ, 0 < σ → σ < σ₀ →
        ∃ u v : ℝ, -6 < u ∧ u < a ∧ b < v ∧ v < 6 ∧
          ∀ᵐ ω ∂bernoulliMeasure3D,
            (∀ x : Site3D, (spectralMeasure σ ω x).singularPart volume (Set.Ioo u v) = 0) ∧
            (∀ c d : ℝ, u ≤ c → c < d → d ≤ v →
              ∃ x : Site3D, 0 < spectralMeasure σ ω x (Set.Ioo c d)) :=
  MasterRepair.anderson3d_pure_AC_of_repaired_family_canon ha hab hb (assembledFamily3 A Gm)

/-! ## Geometry from four provenance facts on the run (`RunGeometryContract.ofConcrete`) -/

/-- **Per-horizon provenance inputs**, all about the honest run only.  The numerics, the post-cutoff
covering and the metric separation are not inputs: they come from `GapCGeoConcrete`. -/
structure StageProvenance3 (P : ScaleParams) (H : HorizonConfig P) (S0 : Stage0StartData P H)
    (C : StageCoreB3 P H S0)
    (ht : HeatProcessExecContract P H C.PrivCoord C.PrivVal C.P_priv C.privSite C.sw)
    (C_g C_ord c_o : ℝ) where
  /-- The installation rule for the commit data on the run (Part C). -/
  rule : GapC.RunClearingRule (C.R ht)
  /-- (P1) Birth provenance of the run's sweep: a pending site is near an old pending site or a birth
  leaf (radius `C_g t^{-u}`), or has a birth leaf within `t^{-(8+ν)}` and lies in a pending component
  too large to be cleared (Part A; see `StageCoreB3.birthProvenance`). -/
  guard : GapC.RunSweepBirthProvenance P H S0 (C.inputs ht) (GapC.geoGuard H C_g) (GapC.geoRf H)
    (GapC.geoRc H)
  /-- (T1) Ordinary installation provenance of the run's own sweep (Part A). -/
  install : GapC.RunSweepInstallProvenance P H S0 (C.inputs ht)
  /-- Ordinary installation groups: sizes `⌈C_ord t^{-3u}⌉`, separations `c_o t^{-6u}` (Part A). -/
  ordGroups : GapC.RunOrdInstallGroups P H S0 (C.inputs ht)
    (GapC.ceilM H (3 * Freedman.uPar) C_ord) (GapC.ordSep H c_o)

/-- **Named inputs, part 2': provenance**, with the uniform constants and the `σ`-threshold. -/
structure AssemblyProvenance3 {a b : ℝ} {ha : -6 < a} {hab : a ≤ b} {hb : b < 6}
    (A : AssemblyCoreInputs3 a b ha hab hb) where
  C_g : ℝ
  C_ord : ℝ
  c_o : ℝ
  hCg_nn : 0 ≤ C_g
  hCord_ge1 : 1 ≤ C_ord
  hco_pos : 0 < c_o
  /-- `σ_exec` is below the geometry threshold (a function of `q, C_g, C_ord, c_o` only). -/
  hσ_geo : A.σ_exec ≤ GapC.geoSigma A.q C_g C_ord c_o
  prov : ∀ (σ : ℝ) (hσ0 : 0 < σ) (hσ_lt : σ < min A.σ_exec (stage0SigmaThresh a b))
    (H : HorizonConfig (bandP ha hab hb A.q A.hq_lo A.hq_lt1 A.Nc A.hNc A.σ_exec σ hσ0 hσ_lt))
    (ht0 : H.clock 0 ≤ stage0TimeThresh (bandDelta (bandU a b) (bandV a b))),
    StageProvenance3 _ H (A.S0 σ hσ0 hσ_lt H ht0) (A.core σ hσ0 hσ_lt H ht0)
      (A.ht σ hσ0 hσ_lt H ht0) C_g C_ord c_o

namespace AssemblyProvenance3

variable {a b : ℝ} {ha : -6 < a} {hab : a ≤ b} {hb : b < 6} {A : AssemblyCoreInputs3 a b ha hab hb}
  (Pv : AssemblyProvenance3 A)

/-- The inputs of `GapCGeoConcrete` on the assembled run. -/
def geoInputs (σ : ℝ) (hσ0 : 0 < σ) (hσ_lt : σ < min A.σ_exec (stage0SigmaThresh a b))
    (H : HorizonConfig (bandP ha hab hb A.q A.hq_lo A.hq_lt1 A.Nc A.hNc A.σ_exec σ hσ0 hσ_lt))
    (ht0 : H.clock 0 ≤ stage0TimeThresh (bandDelta (bandU a b) (bandV a b))) :
    GapC.RunGeoInputs _ H (A.S0 σ hσ0 hσ_lt H ht0) (A.inputs σ hσ0 hσ_lt H ht0)
      Pv.C_g Pv.C_ord Pv.c_o where
  commit := (A.core σ hσ0 hσ_lt H ht0).R (A.ht σ hσ0 hσ_lt H ht0)
  rule := (Pv.prov σ hσ0 hσ_lt H ht0).rule
  guard := (Pv.prov σ hσ0 hσ_lt H ht0).guard
  install := (Pv.prov σ hσ0 hσ_lt H ht0).install
  ordGroups := (Pv.prov σ hσ0 hσ_lt H ht0).ordGroups
  heat_late := fun s y hs => by
    change (A.heat σ hσ0 hσ_lt H ht0).heatNumFail s y = ∅
    refine Finset.eq_empty_of_forall_notMem fun ω h => ?_
    simp only [GapB.HeatTrialInputs.heatNumFail, Finset.mem_filter, Finset.mem_univ, true_and] at h
    exact absurd h.1 (Nat.not_le.mpr (Nat.lt_succ_of_le hs))

/-- The geometry family; its constants depend on `q, C_g, C_ord` only. -/
def geometry : AssemblyGeometry3 A where
  C_exp := 1
  C_guard := GapC.geoCguard A.q Pv.C_g
  C_clr_rad := 1 + Pv.C_g
  c_ord_cut := 16 * GapC.geoClassK A.q * Pv.C_ord
  c_clr_cut := 16 * GapC.geoClassK A.q * 2
  hCexp_ge1 := le_rfl
  hCguard_ge1 := GapC.one_le_geoCguard (by linarith [A.hq_lo]) A.hq_lt1 Pv.hCg_nn
  hCclr_ge1 := by linarith [Pv.hCg_nn]
  hcord_pos := by
    have h1 := GapC.geoClassK_pos (by linarith [A.hq_lo] : 0 < A.q) A.hq_lt1
    have h2 : 0 < Pv.C_ord := by linarith [Pv.hCord_ge1]
    positivity
  hcclr_pos := by
    have h1 := GapC.geoClassK_pos (by linarith [A.hq_lo] : 0 < A.q) A.hq_lt1
    positivity
  geometry := fun σ hσ0 hσ_lt H ht0 =>
    GapC.RunGeometryContract.ofConcrete Pv.hCg_nn Pv.hCord_ge1 Pv.hco_pos
      (Pv.geoInputs σ hσ0 hσ_lt H ht0)
      (GapC.clock_small_of_geoSigma H Pv.hCg_nn Pv.hCord_ge1 Pv.hco_pos
        ((lt_of_lt_of_le hσ_lt (min_le_left _ _)).le.trans Pv.hσ_geo))
  geometry_consts := fun _ _ _ _ _ => ⟨le_rfl, le_rfl, le_rfl, le_rfl, le_rfl⟩

end AssemblyProvenance3

/-- **Pure AC from the two-level core inputs and four provenance facts on the run.** -/
theorem anderson3d_pure_AC_buffered3_provenance
    {a b : ℝ} (ha : -6 < a) (hab : a ≤ b) (hb : b < 6)
    (A : AssemblyCoreInputs3 a b ha hab hb) (Pv : AssemblyProvenance3 A) :
    ∃ σ₀ : ℝ, 0 < σ₀ ∧
      ∀ σ : ℝ, 0 < σ → σ < σ₀ →
        ∃ u v : ℝ, -6 < u ∧ u < a ∧ b < v ∧ v < 6 ∧
          ∀ᵐ ω ∂bernoulliMeasure3D,
            (∀ x : Site3D, (spectralMeasure σ ω x).singularPart volume (Set.Ioo u v) = 0) ∧
            (∀ c d : ℝ, u ≤ c → c < d → d ≤ v →
              ∃ x : Site3D, 0 < spectralMeasure σ ω x (Set.Ioo c d)) :=
  anderson3d_pure_AC_buffered3 ha hab hb A Pv.geometry

/-! ## The conclusions are those of the original master theorem -/

example {a b : ℝ} (ha : -6 < a) (hab : a ≤ b) (hb : b < 6)
    (F : UniformStageReplayFamily a b ha hab hb)
    (A : AssemblyCoreInputs3 a b ha hab hb) (Gm : AssemblyGeometry3 A) :
    type_of% (anderson3d_pure_AC_of_stage_replay_inputs ha hab hb F) :=
  anderson3d_pure_AC_buffered3 ha hab hb A Gm

example {a b : ℝ} (ha : -6 < a) (hab : a ≤ b) (hb : b < 6)
    (F : UniformStageReplayFamily a b ha hab hb)
    (A : AssemblyCoreInputs3 a b ha hab hb) (Pv : AssemblyProvenance3 A) :
    type_of% (anderson3d_pure_AC_buffered3_provenance ha hab hb A Pv) :=
  anderson3d_pure_AC_of_stage_replay_inputs ha hab hb F

end

end Anderson3D.FullAssemblyRepaired3
