import Anderson3D.MasterRepairMaster
import Anderson3D.GapB3
import Anderson3D.GapCCommit
import Anderson3D.GapCGeometry

/-!
# Full assembly (repaired): `anderson3d_pure_AC` from the named Part A / Part B / Part C inputs

Assembles `MasterRepair.RepairedUniformFamilyS0` and applies
`MasterRepair.anderson3d_pure_AC_of_repaired_family_S0`.  Order of construction for each
`(σ, H, S0)` (`P = mkMultiscaleScaleParams … σ …`):

1. Part A: privacy space + `sw : SweepResetExecContract` + `GapB.SwDagProps sw C_heat_cut`
   (named input `AssemblyCoreInputs.sweep`);
2. Part C commit: a plain function `ω s hclear pre ↦ CommitStepData` (named input `commit`), turned
   into `cm := GapC.commitCoreOfData P H commit` (`runCommitReset = clearing_stage_transition`);
3. Part B heat inputs `GapB.HeatTrialInputs … sw (heatConstsOf P B0)` (named input `heat`; these are
   meant to be read off the run's post-first-reset states, which is why everything is indexed by
   `S0`), and `ht := GapB.heatContract sw hdag heat hsmall` with `hsmall` from
   `GapB.heat_small_of_sigma` (`σ_exec ≤ heatSigmaExec`);
4. `assembledInputs := ⟨…, sw, ht, cm⟩ : GapC.RepairedStageReplayInputs P H`;
5. Part C geometry `GapC.RunGeometryInputs P H S0 assembledInputs` (named input
   `AssemblyGeometryInputs.geometry`), turned into `GapC.RunGeometryContract.ofInputs`
   (`stagePendingEv := runPendingEv`, the run's own pending event).

The final theorem `anderson3d_pure_AC` has the conclusion of the original master theorem.
-/

namespace Anderson3D.FullAssemblyRepaired

open scoped BigOperators
open MeasureTheory
open Anderson3D Anderson3D.StageState Anderson3D.Stage0Discharge Anderson3D.Operator
open Anderson3D.Multiscale AndersonTools

noncomputable section

/-- **Part A per-horizon data**: private randomness, the sweep + first-reset contract, and the two
DAG cut-count properties Part B needs (`GapB.SwDagProps`). -/
structure GapASweepData (P : ScaleParams) (H : HorizonConfig P) (C_heat_cut : ℝ) where
  PrivCoord : Type
  instFin : Fintype PrivCoord
  instDec : DecidableEq PrivCoord
  PrivVal : PrivCoord → Type
  instFinVal : ∀ c, Fintype (PrivVal c)
  instDecVal : ∀ c, DecidableEq (PrivVal c)
  P_priv : Replay.FiniteProductSpace PrivCoord PrivVal
  privSite : PrivCoord → Torus3D H.L
  sw : SweepResetExecContract P H PrivCoord PrivVal P_priv privSite
  hdag : GapB.SwDagProps sw C_heat_cut

attribute [instance] GapASweepData.instFin GapASweepData.instDec GapASweepData.instFinVal
  GapASweepData.instDecVal

/-- Scale parameters of the band `(a, b)` at disorder `σ` (as in the uniform families). -/
abbrev bandP {a b : ℝ} (ha : -6 < a) (hab : a ≤ b) (hb : b < 6) (q : ℝ) (hq_lo : 3 / 4 < q)
    (hq_lt1 : q < 1) (Nc : ℕ) (hNc : 1 ≤ Nc) (σ_exec σ : ℝ) (hσ0 : 0 < σ)
    (hσ_lt : σ < min σ_exec (stage0SigmaThresh a b)) : ScaleParams :=
  mkMultiscaleScaleParams ha hab hb q hq_lo hq_lt1 Nc hNc σ hσ0
    (lt_of_lt_of_le hσ_lt (min_le_right _ _))

/-- **Named inputs, part 1 (Part A sweep, Part C commit function, Part B heat-trial inputs)**, with
uniform constants. -/
structure AssemblyCoreInputs (a b : ℝ) (ha : -6 < a) (hab : a ≤ b) (hb : b < 6) where
  q : ℝ
  hq_lo : 3 / 4 < q
  hq_lt1 : q < 1
  Nc : ℕ
  hNc : 1 ≤ Nc
  /-- Heat-tree cap used by Part B's heat constants. -/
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
  /-- Part A. -/
  sweep : ∀ (σ : ℝ) (hσ0 : 0 < σ) (hσ_lt : σ < min σ_exec (stage0SigmaThresh a b))
    (H : HorizonConfig (bandP ha hab hb q hq_lo hq_lt1 Nc hNc σ_exec σ hσ0 hσ_lt))
    (_S0 : Stage0StartData (bandP ha hab hb q hq_lo hq_lt1 Nc hNc σ_exec σ hσ0 hσ_lt) H),
    GapASweepData (bandP ha hab hb q hq_lo hq_lt1 Nc hNc σ_exec σ hσ0 hσ_lt) H C_heat_cut
  /-- Part A uniform constants. -/
  sweep_consts : ∀ σ hσ0 hσ_lt H S0,
    let A := sweep σ hσ0 hσ_lt H S0
    A.sw.C_ord_cut ≤ C_ord_cut ∧ c_fail ≤ A.sw.c_tile_fail ∧ γ_fail ≤ A.sw.γ_tile_fail ∧
      A.sw.C_chi ≤ C_chi ∧ A.sw.C_u ≤ C_u
  /-- Part C: the commit + second-reset procedure, as a plain function of the sweep output. -/
  commit : ∀ (σ : ℝ) (hσ0 : 0 < σ) (hσ_lt : σ < min σ_exec (stage0SigmaThresh a b))
    (H : HorizonConfig (bandP ha hab hb q hq_lo hq_lt1 Nc hNc σ_exec σ hσ0 hσ_lt))
    (S0 : Stage0StartData (bandP ha hab hb q hq_lo hq_lt1 Nc hNc σ_exec σ hσ0 hσ_lt) H)
    (ω : FullOmega H.L H.m (sweep σ hσ0 hσ_lt H S0).PrivCoord (sweep σ hσ0 hσ_lt H S0).PrivVal)
    (s : Fin H.m), s.val + 1 ≤ H.J_clear →
    ∀ pre : StageTransitionOutput (bandP ha hab hb q hq_lo hq_lt1 Nc hNc σ_exec σ hσ0 hσ_lt) H
      (fullOmegaTrueSign ω) s.val,
      GapC.CommitStepData (bandP ha hab hb q hq_lo hq_lt1 Nc hNc σ_exec σ hσ0 hσ_lt) H
        (fullOmegaTrueSign ω) s.val pre
  /-- Part B: heat-trial input map (from the run's post-first-reset states). -/
  heat : ∀ (σ : ℝ) (hσ0 : 0 < σ) (hσ_lt : σ < min σ_exec (stage0SigmaThresh a b))
    (H : HorizonConfig (bandP ha hab hb q hq_lo hq_lt1 Nc hNc σ_exec σ hσ0 hσ_lt))
    (S0 : Stage0StartData (bandP ha hab hb q hq_lo hq_lt1 Nc hNc σ_exec σ hσ0 hσ_lt) H),
    GapB.HeatTrialInputs (bandP ha hab hb q hq_lo hq_lt1 Nc hNc σ_exec σ hσ0 hσ_lt) H
      (sweep σ hσ0 hσ_lt H S0).PrivCoord (sweep σ hσ0 hσ_lt H S0).PrivVal
      (sweep σ hσ0 hσ_lt H S0).P_priv (sweep σ hσ0 hσ_lt H S0).privSite
      (sweep σ hσ0 hσ_lt H S0).sw
      (GapB.heatConstsOf (bandP ha hab hb q hq_lo hq_lt1 Nc hNc σ_exec σ hσ0 hσ_lt) B0)

namespace AssemblyCoreInputs

variable {a b : ℝ} {ha : -6 < a} {hab : a ≤ b} {hb : b < 6} (A : AssemblyCoreInputs a b ha hab hb)

/-- Small clock for Part B's heat contract, from `σ < σ_exec ≤ heatSigmaExec`. -/
lemma hsmall (σ : ℝ) (hσ0 : 0 < σ) (hσ_lt : σ < min A.σ_exec (stage0SigmaThresh a b))
    (H : HorizonConfig (bandP ha hab hb A.q A.hq_lo A.hq_lt1 A.Nc A.hNc A.σ_exec σ hσ0 hσ_lt)) :
    H.clock 0 ≤ (GapB.heatConstsOf
      (bandP ha hab hb A.q A.hq_lo A.hq_lt1 A.Nc A.hNc A.σ_exec σ hσ0 hσ_lt) A.B0).tStar :=
  (GapB.heat_small_of_sigma ha hab hb A.q A.hq_lo A.hq_lt1 A.Nc A.hNc A.B0 σ hσ0
    (lt_of_lt_of_le hσ_lt (min_le_right _ _))
    ((lt_of_lt_of_le hσ_lt (min_le_left _ _)).trans_le A.hσ_heat) H).2

/-- Part B's heat contract on Part A's sweep. -/
def ht (σ : ℝ) (hσ0 : 0 < σ) (hσ_lt : σ < min A.σ_exec (stage0SigmaThresh a b))
    (H : HorizonConfig (bandP ha hab hb A.q A.hq_lo A.hq_lt1 A.Nc A.hNc A.σ_exec σ hσ0 hσ_lt))
    (S0 : Stage0StartData (bandP ha hab hb A.q A.hq_lo A.hq_lt1 A.Nc A.hNc A.σ_exec σ hσ0 hσ_lt) H) :
    HeatProcessExecContract (bandP ha hab hb A.q A.hq_lo A.hq_lt1 A.Nc A.hNc A.σ_exec σ hσ0 hσ_lt) H
      (A.sweep σ hσ0 hσ_lt H S0).PrivCoord (A.sweep σ hσ0 hσ_lt H S0).PrivVal
      (A.sweep σ hσ0 hσ_lt H S0).P_priv (A.sweep σ hσ0 hσ_lt H S0).privSite
      (A.sweep σ hσ0 hσ_lt H S0).sw :=
  GapB.heatContract (A.sweep σ hσ0 hσ_lt H S0).sw (A.sweep σ hσ0 hσ_lt H S0).hdag
    (A.heat σ hσ0 hσ_lt H S0) (A.hsmall σ hσ0 hσ_lt H)

/-- The assembled repaired inputs (Part A sweep + Part B heat + Part C commit core). -/
def inputs (σ : ℝ) (hσ0 : 0 < σ) (hσ_lt : σ < min A.σ_exec (stage0SigmaThresh a b))
    (H : HorizonConfig (bandP ha hab hb A.q A.hq_lo A.hq_lt1 A.Nc A.hNc A.σ_exec σ hσ0 hσ_lt))
    (S0 : Stage0StartData (bandP ha hab hb A.q A.hq_lo A.hq_lt1 A.Nc A.hNc A.σ_exec σ hσ0 hσ_lt) H) :
    GapC.RepairedStageReplayInputs
      (bandP ha hab hb A.q A.hq_lo A.hq_lt1 A.Nc A.hNc A.σ_exec σ hσ0 hσ_lt) H where
  PrivCoord := (A.sweep σ hσ0 hσ_lt H S0).PrivCoord
  instFin := inferInstance
  instDec := inferInstance
  PrivVal := (A.sweep σ hσ0 hσ_lt H S0).PrivVal
  instFinVal := inferInstance
  instDecVal := inferInstance
  P_priv := (A.sweep σ hσ0 hσ_lt H S0).P_priv
  privSite := (A.sweep σ hσ0 hσ_lt H S0).privSite
  sw := (A.sweep σ hσ0 hσ_lt H S0).sw
  ht := A.ht σ hσ0 hσ_lt H S0
  cm := GapC.commitCoreOfData _ H (A.commit σ hσ0 hσ_lt H S0)

end AssemblyCoreInputs

/-- **Named inputs, part 2 (Part C geometry)** over the assembled inputs, with uniform constants. -/
structure AssemblyGeometryInputs {a b : ℝ} {ha : -6 < a} {hab : a ≤ b} {hb : b < 6}
    (A : AssemblyCoreInputs a b ha hab hb) where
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
    GapC.RunGeometryInputs (bandP ha hab hb A.q A.hq_lo A.hq_lt1 A.Nc A.hNc A.σ_exec σ hσ0 hσ_lt)
      H S0 (A.inputs σ hσ0 hσ_lt H S0)
  geometry_consts : ∀ σ hσ0 hσ_lt H S0,
    let G := geometry σ hσ0 hσ_lt H S0
    G.C_exp ≤ C_exp ∧ G.C_guard ≤ C_guard ∧ G.C_clr_rad ≤ C_clr_rad ∧
      G.c_ord_cut ≤ c_ord_cut ∧ G.c_clr_cut ≤ c_clr_cut

/-- The repaired uniform family assembled from the named inputs. -/
def assembledFamily {a b : ℝ} {ha : -6 < a} {hab : a ≤ b} {hb : b < 6}
    (A : AssemblyCoreInputs a b ha hab hb) (Gm : AssemblyGeometryInputs A) :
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
  geometry := fun σ hσ0 hσ_lt H S0 => GapC.RunGeometryContract.ofInputs (Gm.geometry σ hσ0 hσ_lt H S0)
  hconsts := fun σ hσ0 hσ_lt H S0 => by
    obtain ⟨h1, h2, h3, h4, h5⟩ := A.sweep_consts σ hσ0 hσ_lt H S0
    exact ⟨h1, le_rfl, h2, h3, A.hcfail_le_one, A.hγfail_le_heat, h4, h5⟩
  hgeom_consts := fun σ hσ0 hσ_lt H S0 => Gm.geometry_consts σ hσ0 hσ_lt H S0

/-- **3D Anderson–Bernoulli pure AC spectrum + full spectrum in the band**, from the named
Part A / Part B / Part C inputs (`AssemblyCoreInputs`, `AssemblyGeometryInputs`). -/
theorem anderson3d_pure_AC
    {a b : ℝ} (ha : -6 < a) (hab : a ≤ b) (hb : b < 6)
    (A : AssemblyCoreInputs a b ha hab hb) (Gm : AssemblyGeometryInputs A) :
    ∃ σ₀ : ℝ, 0 < σ₀ ∧
      ∀ σ : ℝ, 0 < σ → σ < σ₀ →
        ∃ u v : ℝ, -6 < u ∧ u < a ∧ b < v ∧ v < 6 ∧
          ∀ᵐ ω ∂bernoulliMeasure3D,
            (∀ x : Site3D, (spectralMeasure σ ω x).singularPart volume (Set.Ioo u v) = 0) ∧
            (∀ c d : ℝ, u ≤ c → c < d → d ≤ v →
              ∃ x : Site3D, 0 < spectralMeasure σ ω x (Set.Ioo c d)) :=
  MasterRepair.anderson3d_pure_AC_of_repaired_family_S0 ha hab hb (assembledFamily A Gm)

end

end Anderson3D.FullAssemblyRepaired
