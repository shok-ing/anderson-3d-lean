import Anderson3D.GapASchedSweep
import Anderson3D.GapCGeoSweep
import Anderson3D.Buf0Budget

/-!
# Part A, concrete schedule 4: the schedules of a run

For replay inputs `J` with a seed family in their private space, `runSched` is the family of concrete
schedules of all stages.

* `runSched_valid`, `runSched_geom : SchedTileGeom _ I.B 4096`, `runSched_seed : SeedReadsFlips _`.
* `clock_le_schedTstar`: `4 σ² ≤ schedTstar B` puts every stage below the clock threshold.
-/

namespace Anderson3D.GapA.Sched

open Anderson3D Anderson3D.StageState Anderson3D.OrdinaryTile Anderson3D.Multiscale
open Anderson3D.GapAProb Anderson3D.GapA.Exec Anderson3D.GapC Anderson3D.GapC.Geo
open AndersonTools

noncomputable section

variable {P : ScaleParams} {H : HorizonConfig P}

/-- Smallness of `σ` alone puts every stage below the clock threshold. -/
lemma clock_le_schedTstar (H : HorizonConfig P) {B : ℕ} (hσ : 4 * P.σ ^ 2 ≤ schedTstar B) (s : ℕ) :
    H.clock s ≤ schedTstar B :=
  ((sched_clock_anti H (Nat.zero_le s)).trans (Buf0.clock_zero_le H)).trans hσ

section Run

variable {J : RepairedStageReplayInputs P H} {I : SchedInp P H}
  (F : SeedFam J.P_priv I J.privSite) (A_pass : ℝ)
  (signOf : GlobalStageState H.L → Torus3D H.L → Bool)

/-- **The concrete schedules of all stages.** -/
def runSched : RunSched P H J := fun s => sched F A_pass signOf s

theorem runSched_valid (s : Fin H.m) : SweepScheduleValid (runSched F A_pass signOf s) :=
  sched_valid F A_pass signOf s

lemma stRalarm_le (H : HorizonConfig P) (s : ℕ) : stRalarm H s ≤ 10 * buf5 H s := by
  refine Nat.ceil_le.2 ?_
  have h1 := clock_rpow_le H s (a := Freedman.chiPar) (c := 5) (by unfold Freedman.chiPar; norm_num)
  have h2 := le_buf5 H s
  push_cast
  linarith

/-- **Uniform geometry of the schedules** with `N = 4096`. -/
theorem runSched_geom (ht : ∀ s : Fin H.m, H.clock s.val ≤ schedTstar I.B) :
    SchedTileGeom (runSched F A_pass signOf) I.B 4096 where
  nodup := fun s => (runSched_valid F A_pass signOf s).order_nodup
  cap := fun _ _ => le_rfl
  overlap := fun s x => by
    refine ⟨Finset.univ.filter fun k => x ∈ I.nbhd s k (stRalarm H s.val), ?_, ?_⟩
    · have h1 := testR_side (ht s)
      have h2 := stRalarm_le H s.val
      have h3 : stRalarm H s.val ≤ testR H s.val I.B + side H s.val := by unfold testR at *; omega
      exact (I.nbhd_overlap (s := s) (ht s) h3 x).trans schedNc_eq.le
    · rintro k ⟨y, hy, hxy⟩
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, mem_enl.2 ⟨y, ?_, ?_⟩⟩
      · exact (I.cfg_Qtile s k false) ▸ hy
      · rw [torusLinfDist_symm]; exact hxy

/-- **The seeds of the schedules read true flips.** -/
theorem runSched_seed : SeedReadsFlips (runSched F A_pass signOf) :=
  fun ω s k x hs1 h => sched_seed_flips F A_pass signOf s ω k x hs1 h

end Run

end

end Anderson3D.GapA.Sched
