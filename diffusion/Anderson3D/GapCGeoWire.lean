import Anderson3D.GapCGeoConcrete
import Anderson3D.GapCGeoSweep
import Anderson3D.GapAContract
import Anderson3D.GapB2

/-!
# Part C geometry: final wiring

* `heatNumFail_late`, `heatContract_late`: Part B's heat failure event is empty past `J_clear`,
  because it is defined at clearing stages only. This is `RunGeoInputs.heat_late`.
* `RunGeoInputs.ofRooted`: all inputs of `RunGeometryContract.ofConcrete` from a rooted run
  (`RunRooted`, Part A), the installation rule (`RunClearingRule`, commit) and the birth provenance.
* `exists_uniform_geometry_of_rooted`: `σ`-threshold and constants from `q, C_g, B, N` alone.
-/

namespace Anderson3D.GapC.Geo

open scoped BigOperators
open Anderson3D Anderson3D.StageState Anderson3D.Multiscale Anderson3D.GapC
open AndersonTools

noncomputable section

variable {P : ScaleParams} {H : HorizonConfig P}

/-! ## 1. No heat failure past the clearing cutoff -/

section Heat

variable {PrivCoord : Type} [Fintype PrivCoord] [DecidableEq PrivCoord]
  {PrivVal : PrivCoord → Type} [∀ c, Fintype (PrivVal c)] [∀ c, DecidableEq (PrivVal c)]
  {P_priv : Replay.FiniteProductSpace PrivCoord PrivVal} {privSite : PrivCoord → Torus3D H.L}
  {sw : SweepResetExecContract P H PrivCoord PrivVal P_priv privSite}

/-- There is no clearing stage after `J_clear`, hence no heat failure. -/
theorem heatNumFail_late {K : GapB.HeatConsts}
    (I : GapB.HeatTrialInputs P H PrivCoord PrivVal P_priv privSite sw K) (s : Fin H.m)
    (y : Torus3D H.L) (hs : H.J_clear ≤ s.val) : I.heatNumFail s y = ∅ := by
  classical
  unfold GapB.HeatTrialInputs.heatNumFail
  exact Finset.filter_eq_empty_iff.mpr fun ω _ h => absurd h.1 (by omega)

theorem heatContract_late {C_heat_cut : ℝ} (hsw : GapB.SwDagProps sw C_heat_cut) {K : GapB.HeatConsts}
    (I : GapB.HeatTrialInputs P H PrivCoord PrivVal P_priv privSite sw K)
    (hsmall : H.clock 0 ≤ K.tStar) (s : Fin H.m) (y : Torus3D H.L) (hs : H.J_clear ≤ s.val) :
    (GapB.heatContract sw hsw I hsmall).heatNumFail s y = ∅ :=
  heatNumFail_late I s y hs

end Heat

/-! ## 2. Inputs from a rooted run -/

/-- Part A's guard radius is the guard radius of the geometry. -/
lemma guardRad_eq_geoGuard (H : HorizonConfig P) (K : GapA.SweepConsts) :
    GapA.guardRad H K = geoGuard H K.C_g := rfl

variable {S0 : Stage0StartData P H} {I : RepairedStageReplayInputs P H}

/-- Separation constant of the ordinary groups. -/
def swSep (q : ℝ) : ℝ := q ^ (6 * Freedman.uPar)

lemma swSep_pos {q : ℝ} (hq0 : 0 < q) : 0 < swSep q := Real.rpow_pos_of_pos hq0 _

/-- **All geometry inputs from a rooted run and the installation rule.** -/
def RunGeoInputs.ofRooted {C_g : ℝ} {B N : ℕ} (commit : RunCommitData P H S0 I)
    (rule : RunClearingRule commit)
    (guard : RunSweepBirthProvenance P H S0 I (geoGuard H C_g) (geoRf H) (geoRc H))
    (hR : RunRooted P H S0 I B N) (hCu : 6 * ((B : ℝ) + 1) ≤ I.sw.C_u)
    (hsw : H.clock 0 ≤ swClock B N)
    (heat_late : ∀ (s : Fin H.m) (y : Torus3D H.L), H.J_clear ≤ s.val → I.ht.heatNumFail s y = ∅) :
    RunGeoInputs P H S0 I C_g (swCord B N) (swSep P.q) where
  commit := commit
  rule := rule
  guard := guard
  install := hR.installProvenance hCu
  ordGroups := hR.ordInstallGroups hsw
  heat_late := heat_late

/-! ## 3. Uniformity -/

/-- Clock threshold for a rooted run: a function of `q, C_g, B, N`. -/
def geoRunThresh (q C_g : ℝ) (B N : ℕ) : ℝ :=
  min (geoThresh q C_g (swCord B N) (swSep q)) (swClock B N)

lemma geoRunThresh_pos {q C_g : ℝ} {B N : ℕ} (hq0 : 0 < q) (hq1 : q < 1) (hCg : 0 ≤ C_g)
    (hB : 1 ≤ B) (hN : 1 ≤ N) : 0 < geoRunThresh q C_g B N :=
  lt_min (geoThresh_pos hq0 hq1 hCg (one_le_swCord hB hN) (swSep_pos hq0)) (swClock_pos B N)

/-- **Uniform run geometry.** Fix `q`, the guard constant `C_g`, the cascade cap `B` and the tile
overlap `N`. There are a threshold `σ_geo > 0` and five constants such that for every bundle with
this `q` and `σ ≤ σ_geo`, every horizon, stage-0 datum and inputs, the provenance facts of the run
(commit data with the installation rule, birth provenance, rooted sweeps, no late heat failure)
give the geometry contract with these constants. -/
theorem exists_uniform_geometry_of_rooted {q C_g : ℝ} {B N : ℕ} (hq0 : 0 < q) (hq1 : q < 1)
    (hCg : 0 ≤ C_g) (hB : 1 ≤ B) (hN : 1 ≤ N) :
    ∃ σ_geo C_exp C_guard C_clr_rad c_ord_cut c_clr_cut : ℝ,
      0 < σ_geo ∧ 1 ≤ C_exp ∧ 1 ≤ C_guard ∧ 1 ≤ C_clr_rad ∧ 0 < c_ord_cut ∧ 0 < c_clr_cut ∧
      ∀ (P : ScaleParams), P.q = q → P.σ ≤ σ_geo →
      ∀ (H : HorizonConfig P) (S0 : Stage0StartData P H) (I : RepairedStageReplayInputs P H)
        (commit : RunCommitData P H S0 I), RunClearingRule commit →
        RunSweepBirthProvenance P H S0 I (geoGuard H C_g) (geoRf H) (geoRc H) →
        RunRooted P H S0 I B N → 6 * ((B : ℝ) + 1) ≤ I.sw.C_u →
        (∀ (s : Fin H.m) (y : Torus3D H.L), H.J_clear ≤ s.val → I.ht.heatNumFail s y = ∅) →
        ∃ K : RunGeometryContract P H S0 I,
          K.C_exp = C_exp ∧ K.C_guard = C_guard ∧ K.C_clr_rad = C_clr_rad ∧
            K.c_ord_cut = c_ord_cut ∧ K.c_clr_cut = c_clr_cut := by
  have hK := geoClassK_pos hq0 hq1
  have hCo := one_le_swCord hB hN
  have hCo0 : 0 < swCord B N := by linarith
  have hthr := geoRunThresh_pos hq0 hq1 hCg hB hN
  refine ⟨Real.sqrt (geoRunThresh q C_g B N) / 2, 1, geoCguard q C_g, 1 + C_g,
    16 * geoClassK q * swCord B N, 16 * geoClassK q * 2, half_pos (Real.sqrt_pos.mpr hthr), le_rfl,
    one_le_geoCguard hq0 hq1 hCg, by linarith, by positivity, by positivity, ?_⟩
  rintro P rfl hσ H S0 I commit rule guard hR hCu hheat
  have hsmall := clock_zero_le_of_sigma H hthr.le hσ
  exact ⟨RunGeometryContract.ofConcrete hCg hCo (swSep_pos hq0)
    (RunGeoInputs.ofRooted commit rule guard hR hCu (hsmall.trans (min_le_right _ _)) hheat)
    (hsmall.trans (min_le_left _ _)), rfl, rfl, rfl, rfl, rfl⟩

end

end Anderson3D.GapC.Geo
