import Anderson3D.MasterRepair2Wiring
import Anderson3D.FullAssemblyRepaired
import Anderson3D.GapB3
import Anderson3D.GapCGeometry

/-!
# Full assembly (repaired, buffered): `anderson3d_pure_AC` from Part A's BUFFERED sweep

Like `FullAssemblyRepaired`, but the sweep and commit are only required on buffered inputs
(`Buf := GapALegal.BufferedLegal P H Bf`), which is all an honest sweep can deliver.  For each
`(σ, H, S0)` (`P = bandP … σ …`):

1. Part A (`StageCoreB`): privacy space, `K : GapA.SweepConsts`, stage buffers `Bf`,
   `X : GapA.SweepExecutionB … K (BufferedLegal P H Bf)`, and `hbuf0` (the stage-0 family of `S0`
   is buffered: a σ-smallness condition, named input);
2. Part C commit (`StageCoreB.commit`): `CommitStepData` on BUFFERED sweep outputs only, plus
   `commit_buf` (its output is buffered again), giving `MasterRepair2.BufferedCommit.ofData`;
3. contracts `sw := MasterRepair2.swOf …`, `cm := MasterRepair2.cmOf …`.  Their fallback branch (on
   non-buffered inputs) is never used on the run: `MasterRepair2.repairedRun_eq_bufRun`
   (restated here as `assembled_run_eq_bufRun`) — Part C's run IS the honest buffered run;
4. Part B heat inputs over `sw`, `ht := GapB.heatContract sw (swOf_dagProps …) heat hsmall`;
5. Part C geometry: either a `RunGeometryContract` family directly (`AssemblyGeometry2`, e.g. from
   `GapC.RunGeometryInputs` via `AssemblyGeometry2.ofInputs`), or from the run-restricted
   provenance (`StageProvenanceB`, `AssemblyGeometry2.ofProvenance`) using
   `RunGeometryContract.ofProvenanceFull_R`, where guard provenance P1 is DISCHARGED from Part A
   (`runSweepGuardProvenance_ofB`, radius `guardRad H K`) and the commit facts come from
   `GapC.RunCommitData` built from the commit data on the run (`runCommitDataOf`).
-/

namespace Anderson3D.FullAssemblyRepaired2

open scoped BigOperators
open MeasureTheory
open Anderson3D Anderson3D.StageState Anderson3D.Stage0Discharge Anderson3D.Operator
open Anderson3D.Multiscale AndersonTools
open Anderson3D.FullAssemblyRepaired (bandP)

noncomputable section

/-- **Part A + Part C per-horizon data (buffered).** -/
structure StageCoreB (P : ScaleParams) (H : HorizonConfig P) (S0 : Stage0StartData P H) where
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
  /-- Part A stage buffers. -/
  Bf : GapALegal.StageBuffers P H
  /-- Part A buffered sweep + first reset. -/
  X : GapA.SweepExecutionB P H PrivCoord PrivVal P_priv privSite K (GapALegal.BufferedLegal P H Bf)
  /-- The stage-0 family of `S0` is buffered (σ-smallness condition). -/
  hbuf0 : ∀ η : Torus3D H.L → Bool,
    MasterRepair2.BufIn P H (GapALegal.BufferedLegal P H Bf) 0 η (initStageState P H S0) S0.initCuts
  /-- Part C commit data, required only on buffered sweep outputs. -/
  commit : ∀ (ω : FullOmega H.L H.m PrivCoord PrivVal) (s : Fin H.m), s.val + 1 ≤ H.J_clear →
    ∀ pre : StageTransitionOutput P H (fullOmegaTrueSign ω) s.val,
    MasterRepair2.BufIn P H (GapALegal.BufferedLegal P H Bf) (s.val + 1) (fullOmegaTrueSign ω)
      pre.nextState pre.stageCuts →
      GapC.CommitStepData P H (fullOmegaTrueSign ω) s.val pre
  /-- The commit output is buffered again. -/
  commit_buf : ∀ ω s hclear pre hb,
    MasterRepair2.BufIn P H (GapALegal.BufferedLegal P H Bf) (s.val + 1) (fullOmegaTrueSign ω)
      (GapC.commitOfData pre (commit ω s hclear pre hb)).nextState
      (GapC.commitOfData pre (commit ω s hclear pre hb)).stageCuts

attribute [instance] StageCoreB.instFin StageCoreB.instDec StageCoreB.instFinVal
  StageCoreB.instDecVal

namespace StageCoreB

variable {P : ScaleParams} {H : HorizonConfig P} {S0 : Stage0StartData P H} (C : StageCoreB P H S0)

/-- The honest buffered commit. -/
def CM : MasterRepair2.BufferedCommit P H C.PrivCoord C.PrivVal (GapALegal.BufferedLegal P H C.Bf) :=
  MasterRepair2.BufferedCommit.ofData _ C.commit C.commit_buf

/-- The sweep contract (honest on buffered inputs). -/
def sw : SweepResetExecContract P H C.PrivCoord C.PrivVal C.P_priv C.privSite :=
  MasterRepair2.swOf C.X.toSweepProbData C.X.toBufferedSweep C.CM S0 C.hbuf0

/-- The repaired inputs for a heat contract over `C.sw`. -/
def inputs (ht : HeatProcessExecContract P H C.PrivCoord C.PrivVal C.P_priv C.privSite C.sw) :
    GapC.RepairedStageReplayInputs P H :=
  MasterRepair2.inputsOf C.X.toSweepProbData C.X.toBufferedSweep C.CM S0 C.hbuf0 ht

/-- Part C's run-restricted commit data on the run. -/
def R (ht : HeatProcessExecContract P H C.PrivCoord C.PrivVal C.P_priv C.privSite C.sw) :
    GapC.RunCommitData P H S0 (C.inputs ht) :=
  MasterRepair2.runCommitDataOf C.X.toSweepProbData C.X.toBufferedSweep C.commit C.commit_buf S0
    C.hbuf0 ht

/-- **Check: Part C's run on the assembled inputs IS the honest buffered run.** -/
theorem run_eq_bufRun (ht : HeatProcessExecContract P H C.PrivCoord C.PrivVal C.P_priv C.privSite C.sw)
    (ω : FullOmega H.L H.m C.PrivCoord C.PrivVal) (k : ℕ) (hk : k ≤ H.m) :
    GapC.repairedRun P H S0 (C.inputs ht) ω k hk =
      (MasterRepair2.bufRun C.X.toBufferedSweep C.CM S0 C.hbuf0 ω k hk).toStageExecAcc :=
  MasterRepair2.repairedRun_eq_bufRun _ _ _ S0 C.hbuf0 ht ω k hk

/-- Guard provenance (P1) on the run, discharged from Part A. -/
theorem guardProvenance (ht : HeatProcessExecContract P H C.PrivCoord C.PrivVal C.P_priv C.privSite C.sw) :
    GapC.RunSweepGuardProvenance P H S0 (C.inputs ht) (GapA.guardRad H C.K) :=
  MasterRepair2.runSweepGuardProvenance_ofB C.X C.CM S0 C.hbuf0 ht

end StageCoreB

/-- **Named inputs, part 1 (buffered)**: Part A buffered sweep + Part C buffered commit
(`core`), Part B heat-trial inputs over the resulting sweep contract, uniform constants. -/
structure AssemblyCoreInputs2 (a b : ℝ) (ha : -6 < a) (hab : a ≤ b) (hb : b < 6) where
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
    (S0 : Stage0StartData (bandP ha hab hb q hq_lo hq_lt1 Nc hNc σ_exec σ hσ0 hσ_lt) H),
    StageCoreB (bandP ha hab hb q hq_lo hq_lt1 Nc hNc σ_exec σ hσ0 hσ_lt) H S0
  /-- Part A uniform constants. -/
  core_consts : ∀ σ hσ0 hσ_lt H S0,
    let K := (core σ hσ0 hσ_lt H S0).K
    K.C_ord_cut ≤ C_ord_cut ∧ K.C_heat_cut ≤ C_heat_cut ∧ c_fail ≤ K.c_fail ∧ γ_fail ≤ K.γ_fail ∧
      K.C_chi ≤ C_chi ∧ K.C_u ≤ C_u
  /-- Part B: heat-trial input map over the assembled sweep contract. -/
  heat : ∀ (σ : ℝ) (hσ0 : 0 < σ) (hσ_lt : σ < min σ_exec (stage0SigmaThresh a b))
    (H : HorizonConfig (bandP ha hab hb q hq_lo hq_lt1 Nc hNc σ_exec σ hσ0 hσ_lt))
    (S0 : Stage0StartData (bandP ha hab hb q hq_lo hq_lt1 Nc hNc σ_exec σ hσ0 hσ_lt) H),
    GapB.HeatTrialInputs (bandP ha hab hb q hq_lo hq_lt1 Nc hNc σ_exec σ hσ0 hσ_lt) H
      (core σ hσ0 hσ_lt H S0).PrivCoord (core σ hσ0 hσ_lt H S0).PrivVal
      (core σ hσ0 hσ_lt H S0).P_priv (core σ hσ0 hσ_lt H S0).privSite
      (core σ hσ0 hσ_lt H S0).sw
      (GapB.heatConstsOf (bandP ha hab hb q hq_lo hq_lt1 Nc hNc σ_exec σ hσ0 hσ_lt) B0)

namespace AssemblyCoreInputs2

variable {a b : ℝ} {ha : -6 < a} {hab : a ≤ b} {hb : b < 6} (A : AssemblyCoreInputs2 a b ha hab hb)

lemma hsmall (σ : ℝ) (hσ0 : 0 < σ) (hσ_lt : σ < min A.σ_exec (stage0SigmaThresh a b))
    (H : HorizonConfig (bandP ha hab hb A.q A.hq_lo A.hq_lt1 A.Nc A.hNc A.σ_exec σ hσ0 hσ_lt)) :
    H.clock 0 ≤ (GapB.heatConstsOf
      (bandP ha hab hb A.q A.hq_lo A.hq_lt1 A.Nc A.hNc A.σ_exec σ hσ0 hσ_lt) A.B0).tStar :=
  (GapB.heat_small_of_sigma ha hab hb A.q A.hq_lo A.hq_lt1 A.Nc A.hNc A.B0 σ hσ0
    (lt_of_lt_of_le hσ_lt (min_le_right _ _))
    ((lt_of_lt_of_le hσ_lt (min_le_left _ _)).trans_le A.hσ_heat) H).2

/-- Part B's heat contract over the buffered sweep contract. -/
def ht (σ : ℝ) (hσ0 : 0 < σ) (hσ_lt : σ < min A.σ_exec (stage0SigmaThresh a b))
    (H : HorizonConfig (bandP ha hab hb A.q A.hq_lo A.hq_lt1 A.Nc A.hNc A.σ_exec σ hσ0 hσ_lt))
    (S0 : Stage0StartData (bandP ha hab hb A.q A.hq_lo A.hq_lt1 A.Nc A.hNc A.σ_exec σ hσ0 hσ_lt) H) :
    HeatProcessExecContract (bandP ha hab hb A.q A.hq_lo A.hq_lt1 A.Nc A.hNc A.σ_exec σ hσ0 hσ_lt) H
      (A.core σ hσ0 hσ_lt H S0).PrivCoord (A.core σ hσ0 hσ_lt H S0).PrivVal
      (A.core σ hσ0 hσ_lt H S0).P_priv (A.core σ hσ0 hσ_lt H S0).privSite
      (A.core σ hσ0 hσ_lt H S0).sw :=
  GapB.heatContract (A.core σ hσ0 hσ_lt H S0).sw
    (MasterRepair2.swOf_dagProps (A.core σ hσ0 hσ_lt H S0).X (A.core σ hσ0 hσ_lt H S0).CM S0
      (A.core σ hσ0 hσ_lt H S0).hbuf0 (A.core_consts σ hσ0 hσ_lt H S0).2.1)
    (A.heat σ hσ0 hσ_lt H S0) (A.hsmall σ hσ0 hσ_lt H)

/-- The assembled repaired inputs. -/
def inputs (σ : ℝ) (hσ0 : 0 < σ) (hσ_lt : σ < min A.σ_exec (stage0SigmaThresh a b))
    (H : HorizonConfig (bandP ha hab hb A.q A.hq_lo A.hq_lt1 A.Nc A.hNc A.σ_exec σ hσ0 hσ_lt))
    (S0 : Stage0StartData (bandP ha hab hb A.q A.hq_lo A.hq_lt1 A.Nc A.hNc A.σ_exec σ hσ0 hσ_lt) H) :
    GapC.RepairedStageReplayInputs
      (bandP ha hab hb A.q A.hq_lo A.hq_lt1 A.Nc A.hNc A.σ_exec σ hσ0 hσ_lt) H :=
  (A.core σ hσ0 hσ_lt H S0).inputs (A.ht σ hσ0 hσ_lt H S0)

/-- **Check: on the assembled inputs, Part C's run is the honest buffered run** (fallback unused). -/
theorem assembled_run_eq_bufRun (σ : ℝ) (hσ0 : 0 < σ)
    (hσ_lt : σ < min A.σ_exec (stage0SigmaThresh a b))
    (H : HorizonConfig (bandP ha hab hb A.q A.hq_lo A.hq_lt1 A.Nc A.hNc A.σ_exec σ hσ0 hσ_lt))
    (S0 : Stage0StartData (bandP ha hab hb A.q A.hq_lo A.hq_lt1 A.Nc A.hNc A.σ_exec σ hσ0 hσ_lt) H)
    (ω : FullOmega H.L H.m (A.core σ hσ0 hσ_lt H S0).PrivCoord (A.core σ hσ0 hσ_lt H S0).PrivVal)
    (k : ℕ) (hk : k ≤ H.m) :
    GapC.repairedRun _ H S0 (A.inputs σ hσ0 hσ_lt H S0) ω k hk =
      (MasterRepair2.bufRun (A.core σ hσ0 hσ_lt H S0).X.toBufferedSweep (A.core σ hσ0 hσ_lt H S0).CM
        S0 (A.core σ hσ0 hσ_lt H S0).hbuf0 ω k hk).toStageExecAcc :=
  (A.core σ hσ0 hσ_lt H S0).run_eq_bufRun _ ω k hk

end AssemblyCoreInputs2

/-- **Named inputs, part 2: Part C geometry** (a run-tied geometry contract per horizon) with
uniform constants. -/
structure AssemblyGeometry2 {a b : ℝ} {ha : -6 < a} {hab : a ≤ b} {hb : b < 6}
    (A : AssemblyCoreInputs2 a b ha hab hb) where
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
    (S0 : Stage0StartData (bandP ha hab hb A.q A.hq_lo A.hq_lt1 A.Nc A.hNc A.σ_exec σ hσ0 hσ_lt) H),
    GapC.RunGeometryContract (bandP ha hab hb A.q A.hq_lo A.hq_lt1 A.Nc A.hNc A.σ_exec σ hσ0 hσ_lt)
      H S0 (A.inputs σ hσ0 hσ_lt H S0)
  geometry_consts : ∀ σ hσ0 hσ_lt H S0,
    let G := geometry σ hσ0 hσ_lt H S0
    G.C_exp ≤ C_exp ∧ G.C_guard ≤ C_guard ∧ G.C_clr_rad ≤ C_clr_rad ∧
      G.c_ord_cut ≤ c_ord_cut ∧ G.c_clr_cut ≤ c_clr_cut

/-- The repaired uniform family assembled from the buffered named inputs. -/
def assembledFamily2 {a b : ℝ} {ha : -6 < a} {hab : a ≤ b} {hb : b < 6}
    (A : AssemblyCoreInputs2 a b ha hab hb) (Gm : AssemblyGeometry2 A) :
    MasterRepair.RepairedUniformFamilyS0 a b ha hab hb where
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
  inputs := fun σ hσ0 hσ_lt H S0 => A.inputs σ hσ0 hσ_lt H S0
  geometry := fun σ hσ0 hσ_lt H S0 => Gm.geometry σ hσ0 hσ_lt H S0
  hconsts := fun σ hσ0 hσ_lt H S0 => by
    obtain ⟨h1, _, h2, h3, h4, h5⟩ := A.core_consts σ hσ0 hσ_lt H S0
    exact ⟨h1, le_rfl, h2, h3, A.hcfail_le_one, A.hγfail_le_heat, h4, h5⟩
  hgeom_consts := fun σ hσ0 hσ_lt H S0 => Gm.geometry_consts σ hσ0 hσ_lt H S0

/-- **3D Anderson–Bernoulli pure AC spectrum + full spectrum in the band**, from Part A's BUFFERED
sweep, Part C's commit on buffered outputs, Part B's heat inputs and a run-tied geometry family. -/
theorem anderson3d_pure_AC_buffered
    {a b : ℝ} (ha : -6 < a) (hab : a ≤ b) (hb : b < 6)
    (A : AssemblyCoreInputs2 a b ha hab hb) (Gm : AssemblyGeometry2 A) :
    ∃ σ₀ : ℝ, 0 < σ₀ ∧
      ∀ σ : ℝ, 0 < σ → σ < σ₀ →
        ∃ u v : ℝ, -6 < u ∧ u < a ∧ b < v ∧ v < 6 ∧
          ∀ᵐ ω ∂bernoulliMeasure3D,
            (∀ x : Site3D, (spectralMeasure σ ω x).singularPart volume (Set.Ioo u v) = 0) ∧
            (∀ c d : ℝ, u ≤ c → c < d → d ≤ v →
              ∃ x : Site3D, 0 < spectralMeasure σ ω x (Set.Ioo c d)) :=
  MasterRepair.anderson3d_pure_AC_of_repaired_family_S0 ha hab hb (assembledFamily2 A Gm)

/-- Geometry family from Part C's `RunGeometryInputs` over the assembled inputs. -/
def AssemblyGeometry2.ofInputs {a b : ℝ} {ha : -6 < a} {hab : a ≤ b} {hb : b < 6}
    (A : AssemblyCoreInputs2 a b ha hab hb)
    (C_exp C_guard C_clr_rad c_ord_cut c_clr_cut : ℝ)
    (hCexp_ge1 : 1 ≤ C_exp) (hCguard_ge1 : 1 ≤ C_guard) (hCclr_ge1 : 1 ≤ C_clr_rad)
    (hcord_pos : 0 < c_ord_cut) (hcclr_pos : 0 < c_clr_cut)
    (G : ∀ (σ : ℝ) (hσ0 : 0 < σ) (hσ_lt : σ < min A.σ_exec (stage0SigmaThresh a b))
      (H : HorizonConfig (bandP ha hab hb A.q A.hq_lo A.hq_lt1 A.Nc A.hNc A.σ_exec σ hσ0 hσ_lt))
      (S0 : Stage0StartData (bandP ha hab hb A.q A.hq_lo A.hq_lt1 A.Nc A.hNc A.σ_exec σ hσ0 hσ_lt) H),
      GapC.RunGeometryInputs (bandP ha hab hb A.q A.hq_lo A.hq_lt1 A.Nc A.hNc A.σ_exec σ hσ0 hσ_lt)
        H S0 (A.inputs σ hσ0 hσ_lt H S0))
    (hG : ∀ σ hσ0 hσ_lt H S0,
      let g := G σ hσ0 hσ_lt H S0
      g.C_exp ≤ C_exp ∧ g.C_guard ≤ C_guard ∧ g.C_clr_rad ≤ C_clr_rad ∧
        g.c_ord_cut ≤ c_ord_cut ∧ g.c_clr_cut ≤ c_clr_cut) :
    AssemblyGeometry2 A where
  C_exp := C_exp
  C_guard := C_guard
  C_clr_rad := C_clr_rad
  c_ord_cut := c_ord_cut
  c_clr_cut := c_clr_cut
  hCexp_ge1 := hCexp_ge1
  hCguard_ge1 := hCguard_ge1
  hCclr_ge1 := hCclr_ge1
  hcord_pos := hcord_pos
  hcclr_pos := hcclr_pos
  geometry := fun σ hσ0 hσ_lt H S0 => GapC.RunGeometryContract.ofInputs (G σ hσ0 hσ_lt H S0)
  geometry_consts := hG

/-! ## Geometry from run-restricted provenance (`RunGeometryContract.ofProvenanceFull_R`) -/

/-- **Per-horizon provenance inputs** for Part C's run-restricted geometry assembly.  Guard
provenance (P1) is NOT an input: it is discharged from Part A (`StageCoreB.guardProvenance`).  The
commit provenance (P2) and installation rule (T2) come from the commit data on the run
(`StageCoreB.R`, a `GapC.RunCommitData`) via `componentSpec` / `installSpec`, from the per-group
facts `hF`, `hVspec`, `hInst` below. -/
structure StageProvenanceB (P : ScaleParams) (H : HorizonConfig P) (S0 : Stage0StartData P H)
    (C : StageCoreB P H S0)
    (ht : HeatProcessExecContract P H C.PrivCoord C.PrivVal C.P_priv C.privSite C.sw) where
  Rf : ℕ → ℝ
  Rc : ℕ → ℕ
  R4 : ℕ → ℝ
  hF : ∀ ω k hk hclear E, ((C.R ht).D ω k hk hclear).failPending E ⊆
    ((GapC.runSweepOut P H S0 (C.inputs ht) ω k hk).nextState E).pendingSet
  hVspec : ∀ ω k hk hclear E x, E ∈ Set.Ioo P.u P.v →
    E ∉ (((C.R ht).D ω k hk hclear).stageCuts : Set ℝ) →
    x ∈ ((GapC.runSweepOut P H S0 (C.inputs ht) ω k hk).nextState E).pendingSet →
    x ∉ ((C.R ht).D ω k hk hclear).V_del E →
    (∃ y, (ResetGeom.torusL1Dist H.L x y : ℝ) ≤ Rf (k + 1) ∧
      GapC.birthLeaf P H (C.inputs ht) ⟨k, Nat.lt_of_succ_le hk⟩ y ω) ∨
    Real.exp (Freedman.nuPar * H.zClock (k + 1)) <
      ((StageTrans.pendComp ((GapC.runSweepOut P H S0 (C.inputs ht) ω k hk).nextState E).pendingSet
        (Rc (k + 1)) x).card : ℝ)
  hInst : ∀ ω k hk hclear E v, E ∈ Set.Ioo P.u P.v →
    E ∉ (((C.R ht).D ω k hk hclear).stageCuts : Set ℝ) →
    v ∈ ((C.R ht).D ω k hk hclear).V_del E →
    v ∉ ((GapC.runSweepOut P H S0 (C.inputs ht) ω k hk).nextState E).terminalSet →
    ∃ y' ∈ ((GapC.runSweepOut P H S0 (C.inputs ht) ω k hk).nextState E).pendingSet,
      (ResetGeom.torusL1Dist H.L v y' : ℝ) ≤ R4 (k + 1)
  /-- (T1) Ordinary installation provenance of the run's own sweep (Part A). -/
  hT1 : GapC.RunSweepInstallProvenance P H S0 (C.inputs ht)
  C_exp : ℝ
  C_guard : ℝ
  C_clr_rad : ℝ
  c_ord_cut : ℝ
  c_clr_cut : ℝ
  hCexp_ge1 : 1 ≤ C_exp
  hCguard_ge1 : 1 ≤ C_guard
  hCclr_ge1 : 1 ≤ C_clr_rad
  hc_ord_pos : 0 < c_ord_cut
  hc_clr_pos : 0 < c_clr_cut
  hN1 : ∀ j, 1 ≤ j → j ≤ H.J_clear →
    ∑ i ∈ Finset.Ioc 0 j, GapA.guardRad H C.K i ≤ C_guard * Real.exp (Freedman.uPar * H.zClock j)
  hN2 : ∀ j, 1 ≤ j → j ≤ H.J_clear →
    (Nat.floor (Real.exp (Freedman.nuPar * H.zClock j)) : ℝ) * (Rc j : ℝ) +
      ∑ i ∈ Finset.Ioc 0 j, GapA.guardRad H C.K i ≤ (H.clock j) ^ (-Freedman.K0Par) / 2
  hN3 : ∀ j, 1 ≤ j → j ≤ H.J_clear →
    (Nat.floor (Real.exp (Freedman.nuPar * H.zClock j)) : ℝ) * (Rc j : ℝ) ≤
      C_exp * Real.exp ((8 + Freedman.nuPar) * H.zClock j)
  hN4 : ∀ j, 1 ≤ j → j ≤ H.J_clear → Rf j ≤ (H.clock j) ^ (-Freedman.K0Par) / 2
  hN5 : ∀ j, 1 ≤ j → j ≤ H.J_clear →
    R4 j + GapA.guardRad H C.K j ≤ C_clr_rad * (H.clock j) ^ (-4 : ℝ)
  postCutoffAbort : Fin H.m → Torus3D H.L → Finset (FullOmega H.L H.m C.PrivCoord C.PrivVal)
  hleaf_abort : ∀ (s : Fin H.m) (y : Torus3D H.L) (ω : FullOmega H.L H.m C.PrivCoord C.PrivVal),
    H.J_clear ≤ s.val → GapC.birthLeaf P H (C.inputs ht) s y ω → ω ∈ postCutoffAbort s y
  hcover : ∀ (s : Fin H.m) (y : Torus3D H.L), H.J_clear ≤ s.val →
    ∃ (α : Type) (_ : Fintype α) (A_all A_feas : Finset α)
      (Cy Fail : α → Finset (FullOmega H.L H.m C.PrivCoord C.PrivVal)),
      A_feas ⊆ A_all ∧
      (∀ ω, (A_all.filter fun a => ω ∈ Cy a).card ≤
        Replay.cellCount (((stageReplayDAG H.L P.Nc H.m (replayStepRadius P H)).preds
          (.prelimReset s y)).biUnion ((C.inputs ht).sw.dagCuts ω))) ∧
      (∀ a ∈ A_feas,
        (fullProductSpace H.L P.q P.hq0 P.hq_lt1 H.m C.PrivCoord C.PrivVal C.P_priv).eventProb
            (Fail a) ≤
          Real.exp (-(C.inputs ht).sw.c_tile_fail * (H.clock (s.val + 1)) ^ (-(C.inputs ht).sw.γ_tile_fail)) *
            (fullProductSpace H.L P.q P.hq0 P.hq_lt1 H.m C.PrivCoord C.PrivVal C.P_priv).eventProb
              (Cy a)) ∧
      postCutoffAbort s y ⊆ A_feas.biUnion Fail ∪
        (if (H.clock (s.val + 1)) ^ Freedman.aPar < H.lam then
          liftFlipEvent (spatialCountAlarmFlipEvent H.L H.m (s.val + 1)
            (Nat.ceil ((C.inputs ht).sw.C_chi * (H.clock (s.val + 1)) ^ (-Freedman.chiPar))) y)
        else ∅)
  hmet : GapC.EarlyTerminalMetric P H S0 (C.inputs ht) c_ord_cut c_clr_cut

/-- The run-tied geometry contract from the provenance inputs (`ofProvenanceFull_R`), with P1
from Part A and P2/T2 from the run's commit data. -/
def StageProvenanceB.geometry {P : ScaleParams} {H : HorizonConfig P} {S0 : Stage0StartData P H}
    {C : StageCoreB P H S0}
    {ht : HeatProcessExecContract P H C.PrivCoord C.PrivVal C.P_priv C.privSite C.sw}
    (Pv : StageProvenanceB P H S0 C ht) : GapC.RunGeometryContract P H S0 (C.inputs ht) :=
  GapC.RunGeometryContract.ofProvenanceFull_R P H S0 (C.inputs ht)
    (fun i => GapA.guardRad_nonneg H C.K i) (C.guardProvenance ht)
    ((C.R ht).componentSpec Pv.hF Pv.hVspec).toProvenance Pv.hT1 ((C.R ht).installSpec Pv.hInst)
    Pv.C_exp Pv.C_guard Pv.C_clr_rad Pv.c_ord_cut Pv.c_clr_cut
    Pv.hCexp_ge1 Pv.hCguard_ge1 Pv.hCclr_ge1 Pv.hc_ord_pos Pv.hc_clr_pos
    Pv.hN1 Pv.hN2 Pv.hN3 Pv.hN4 Pv.hN5 Pv.postCutoffAbort Pv.hleaf_abort Pv.hcover Pv.hmet

/-- Geometry family from the per-horizon provenance inputs. -/
def AssemblyGeometry2.ofProvenance {a b : ℝ} {ha : -6 < a} {hab : a ≤ b} {hb : b < 6}
    (A : AssemblyCoreInputs2 a b ha hab hb)
    (C_exp C_guard C_clr_rad c_ord_cut c_clr_cut : ℝ)
    (hCexp_ge1 : 1 ≤ C_exp) (hCguard_ge1 : 1 ≤ C_guard) (hCclr_ge1 : 1 ≤ C_clr_rad)
    (hcord_pos : 0 < c_ord_cut) (hcclr_pos : 0 < c_clr_cut)
    (Pv : ∀ (σ : ℝ) (hσ0 : 0 < σ) (hσ_lt : σ < min A.σ_exec (stage0SigmaThresh a b))
      (H : HorizonConfig (bandP ha hab hb A.q A.hq_lo A.hq_lt1 A.Nc A.hNc A.σ_exec σ hσ0 hσ_lt))
      (S0 : Stage0StartData (bandP ha hab hb A.q A.hq_lo A.hq_lt1 A.Nc A.hNc A.σ_exec σ hσ0 hσ_lt) H),
      StageProvenanceB _ H S0 (A.core σ hσ0 hσ_lt H S0) (A.ht σ hσ0 hσ_lt H S0))
    (hPv : ∀ σ hσ0 hσ_lt H S0,
      let p := Pv σ hσ0 hσ_lt H S0
      p.C_exp ≤ C_exp ∧ p.C_guard ≤ C_guard ∧ p.C_clr_rad ≤ C_clr_rad ∧
        p.c_ord_cut ≤ c_ord_cut ∧ p.c_clr_cut ≤ c_clr_cut) :
    AssemblyGeometry2 A where
  C_exp := C_exp
  C_guard := C_guard
  C_clr_rad := C_clr_rad
  c_ord_cut := c_ord_cut
  c_clr_cut := c_clr_cut
  hCexp_ge1 := hCexp_ge1
  hCguard_ge1 := hCguard_ge1
  hCclr_ge1 := hCclr_ge1
  hcord_pos := hcord_pos
  hcclr_pos := hcclr_pos
  geometry := fun σ hσ0 hσ_lt H S0 => (Pv σ hσ0 hσ_lt H S0).geometry
  geometry_consts := hPv

/-- **Pure AC from the buffered core inputs and run-restricted provenance** (guard provenance
discharged from Part A, commit provenance from the run's `RunCommitData`). -/
theorem anderson3d_pure_AC_buffered_provenance
    {a b : ℝ} (ha : -6 < a) (hab : a ≤ b) (hb : b < 6)
    (A : AssemblyCoreInputs2 a b ha hab hb)
    (C_exp C_guard C_clr_rad c_ord_cut c_clr_cut : ℝ)
    (hCexp_ge1 : 1 ≤ C_exp) (hCguard_ge1 : 1 ≤ C_guard) (hCclr_ge1 : 1 ≤ C_clr_rad)
    (hcord_pos : 0 < c_ord_cut) (hcclr_pos : 0 < c_clr_cut)
    (Pv : ∀ (σ : ℝ) (hσ0 : 0 < σ) (hσ_lt : σ < min A.σ_exec (stage0SigmaThresh a b))
      (H : HorizonConfig (bandP ha hab hb A.q A.hq_lo A.hq_lt1 A.Nc A.hNc A.σ_exec σ hσ0 hσ_lt))
      (S0 : Stage0StartData (bandP ha hab hb A.q A.hq_lo A.hq_lt1 A.Nc A.hNc A.σ_exec σ hσ0 hσ_lt) H),
      StageProvenanceB _ H S0 (A.core σ hσ0 hσ_lt H S0) (A.ht σ hσ0 hσ_lt H S0))
    (hPv : ∀ σ hσ0 hσ_lt H S0,
      let p := Pv σ hσ0 hσ_lt H S0
      p.C_exp ≤ C_exp ∧ p.C_guard ≤ C_guard ∧ p.C_clr_rad ≤ C_clr_rad ∧
        p.c_ord_cut ≤ c_ord_cut ∧ p.c_clr_cut ≤ c_clr_cut) :
    ∃ σ₀ : ℝ, 0 < σ₀ ∧
      ∀ σ : ℝ, 0 < σ → σ < σ₀ →
        ∃ u v : ℝ, -6 < u ∧ u < a ∧ b < v ∧ v < 6 ∧
          ∀ᵐ ω ∂bernoulliMeasure3D,
            (∀ x : Site3D, (spectralMeasure σ ω x).singularPart volume (Set.Ioo u v) = 0) ∧
            (∀ c d : ℝ, u ≤ c → c < d → d ≤ v →
              ∃ x : Site3D, 0 < spectralMeasure σ ω x (Set.Ioo c d)) :=
  anderson3d_pure_AC_buffered ha hab hb A
    (AssemblyGeometry2.ofProvenance A C_exp C_guard C_clr_rad c_ord_cut c_clr_cut hCexp_ge1
      hCguard_ge1 hCclr_ge1 hcord_pos hcclr_pos Pv hPv)

end

end Anderson3D.FullAssemblyRepaired2
