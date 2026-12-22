import Anderson3D.GapCGeoMass
import Anderson3D.GapCGeoWire
import Anderson3D.GapCLegalNextNum

/-!
# Part C geometry: `OrdInstall` from the execution

`GapCLegal.OrdInstall` (the per-energy sweep obligation of the metric clause) for rooted sweeps, at
the scales `stdScales H (swCord B N) (swSep q)`, and the `InstallNumerics` of the same scales from
one clock threshold.
-/

namespace Anderson3D.GapC.Geo

open scoped BigOperators
open Anderson3D Anderson3D.StageState Anderson3D.GapC Anderson3D.GapA.Exec
open AndersonTools

noncomputable section

variable {P : ScaleParams} {H : HorizonConfig P}

lemma swSep_le_one {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) : swSep q ≤ 1 :=
  Real.rpow_le_one hq0.le hq1.le (by have := Freedman.uPar_pos; linarith)

/-- **`OrdInstall` from rooted installation.** -/
theorem RootedInstall.ordInstall {s B N n : ℕ} {Q : Fin n → Finset (Torus3D H.L)}
    {ρk Bk rk : Fin n → ℕ} {F : Fin n → Torus3D H.L → Prop} (hT : TileGeom H s B N Q ρk Bk rk)
    (hsmall : H.clock 0 ≤ swClock B N) {T_in T_out : Finset (Torus3D H.L)}
    (hR : RootedInstall Q ρk Bk rk F T_in T_out) :
    GapCLegal.OrdInstall H.L (GapCLegal.stdScales H (swCord B N) (swSep P.q)) (s + 1)
      T_in T_out := by
  obtain ⟨G, h1, h2, h3⟩ := hR.groups hT hsmall
  exact ⟨G, ⟨h2, h3⟩, h1⟩

section Sweeps

variable {Ω : Type} {s : ℕ}

/-- Geometry of one schedule, as in `SchedTileGeom`. -/
theorem schedRooted_ordInstall (sch : SweepSchedule P H Ω s) (ω : Ω) {B N : ℕ}
    (hcap : ∀ k, (sch.cfg k).B_cap ≤ B)
    (hover : ∀ x : Torus3D H.L, ∃ A : Finset (Fin sch.nT), A.card ≤ N ∧
      ∀ k, (∃ y ∈ (sch.cfg k).Q_tile, ResetGeom.torusLinfDist H.L x y ≤ stRalarm H s) → k ∈ A)
    (hsmall : H.clock 0 ≤ swClock B N) {T_in T_out : Finset (Torus3D H.L)}
    (h : SchedRooted sch ω T_in T_out) :
    GapCLegal.OrdInstall H.L (GapCLegal.stdScales H (swCord B N) (swSep P.q)) (s + 1)
      T_in T_out :=
  RootedInstall.ordInstall (n := sch.nT) ⟨hcap,
    fun j => Nat.mul_le_mul_right _ (Nat.succ_le_succ (hcap j)), fun _ => le_rfl, hover⟩ hsmall h

/-- **`OrdInstall` for the mass-aware sweep.** -/
theorem ordInstall_sweepEndM (sch : SweepSchedule P H Ω s) (ω : Ω)
    (d : ∀ k, TileDecision sch k) (st0 : GlobalStageState H.L) (hnd : sch.order.Nodup)
    (hd : AlarmSound sch ω d st0) {B N : ℕ} (hcap : ∀ k, (sch.cfg k).B_cap ≤ B)
    (hover : ∀ x : Torus3D H.L, ∃ A : Finset (Fin sch.nT), A.card ≤ N ∧
      ∀ k, (∃ y ∈ (sch.cfg k).Q_tile, ResetGeom.torusLinfDist H.L x y ≤ stRalarm H s) → k ∈ A)
    (hsmall : H.clock 0 ≤ swClock B N) :
    GapCLegal.OrdInstall H.L (GapCLegal.stdScales H (swCord B N) (swSep P.q)) (s + 1)
      st0.terminalSet (sweepEndM sch ω d st0).terminalSet :=
  schedRooted_ordInstall sch ω hcap hover hsmall (rootedInstall_sweepEndM sch ω d st0 hnd hd)

end Sweeps

/-- Clock threshold for `InstallNumerics` and the ordinary groups together. -/
def ordThresh (q C_g C_met : ℝ) (B N : ℕ) : ℝ :=
  min (GapCLegal.installThresh q C_g (swCord B N) (swSep q) C_met) (swClock B N)

lemma ordThresh_pos {q C_g C_met : ℝ} {B N : ℕ} (hq0 : 0 < q) (hq1 : q < 1) (hCg : 0 ≤ C_g)
    (hCm : 0 < C_met) (hB : 1 ≤ B) (hN : 1 ≤ N) : 0 < ordThresh q C_g C_met B N :=
  lt_min (GapCLegal.installThresh_pos hq0 hq1 hCg (one_le_swCord hB hN) (swSep_pos hq0) hCm)
    (swClock_pos B N)

/-- `ordThresh` is at most the threshold of the geometry contract, so one clock condition serves
both. -/
lemma ordThresh_le_geoRunThresh (q C_g C_met : ℝ) (B N : ℕ) :
    ordThresh q C_g C_met B N ≤ geoRunThresh q C_g B N :=
  min_le_min (min_le_left _ _) le_rfl

/-- **`InstallNumerics` at the scales of the execution's groups.** -/
theorem installNumerics_sweep {C_g : ℝ} {B N : ℕ} (hB : 1 ≤ B) (hN : 1 ≤ N)
    (hsmall : H.clock 0 ≤ ordThresh P.q C_g P.C_met B N) :
    GapCLegal.InstallNumerics P H (GapCLegal.stdScales H (swCord B N) (swSep P.q)) :=
  GapCLegal.installNumerics_std (one_le_swCord hB hN) (swSep_pos P.hq0)
    (swSep_le_one P.hq0 P.hq_lt1) (hsmall.trans (min_le_left _ _))

end

end Anderson3D.GapC.Geo
