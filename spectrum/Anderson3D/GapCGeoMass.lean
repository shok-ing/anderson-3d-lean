import Anderson3D.GapATileMass
import Anderson3D.GapCGeoSweep

/-!
# Part C geometry: rooted installation for the mass-aware sweep

`GapATileMass.lean` changes the entering state of a tile (site clocks), ignores numerical stops and
takes the accept/retry choices as given decisions; the step function is still `stepTileExec`, so the
marks invariant carries over. The one condition on the decisions is `AlarmSound`: no tile is
accepted after a raised spatial alarm. Results: `rootedInstall_sweepEndM`, `runRooted_of_execM`.
-/

namespace Anderson3D.GapC.Geo

open scoped BigOperators
open Anderson3D Anderson3D.StageState Anderson3D.OrdinaryTile Anderson3D.GapA.Exec
open Anderson3D.Multiscale Anderson3D.GapC
open AndersonTools

noncomputable section

variable {P : ScaleParams} {H : HorizonConfig P}

section Tile

variable {s l : ℕ}

theorem tileMarkInv_free (T : TileConfig P H s l) (st0 : GlobalStageState H.L)
    (mass0 : Torus3D H.L → ℝ) (initSign : Torus3D H.L → Bool) (A_pass : ℝ) (k : ℕ)
    (ω : TileOmega P H T) :
    TileMarkInv T ω st0.site (runTileFreeM T st0 mass0 initSign A_pass k ω) := by
  induction k with
  | zero =>
    exact tileMarkInv_fresh T ω _ _ rfl rfl fun v h =>
      (preconvertStateM_kind_terminal T.t st0 mass0 (T.preconvSet st0) v).mp h
  | succ k ih =>
    have h := tileMarkInv_step T A_pass ω st0.site _ ih
    exact ⟨h.slots, h.alarm, h.roots⟩

/-- An all-auxiliary free run installs nothing. -/
theorem free_allAux (T : TileConfig P H s l) (hall : T.allAux = true)
    (st0 : GlobalStageState H.L) (mass0 : Torus3D H.L → ℝ) (initSign : Torus3D H.L → Bool)
    (A_pass : ℝ) (k : ℕ) (ω : TileOmega P H T) (v : Torus3D H.L)
    (hv : ((runTileFreeM T st0 mass0 initSign A_pass k ω).curSt.site v).kind = .terminal) :
    (st0.site v).kind = .terminal := by
  have hiter : ∀ k, KindPendOK T ω (preconvertStateM T.t st0 mass0 (T.preconvSet st0)).site
      (runTileFreeM T st0 mass0 initSign A_pass k ω).curSt.site := by
    intro k
    induction k with
    | zero => exact KindPendOK.refl _ _ _
    | succ k ih => exact ih.trans (kindPendOK_step T A_pass ω _)
  rcases (hiter k v).2.2 hv with h | h
  · exact (preconvertStateM_kind_terminal T.t st0 mass0 (T.preconvSet st0) v).mp h
  · exact absurd h (not_installWit_of_allAux T hall ω v)

end Tile

section Sweep

variable {Ω : Type} {s : ℕ} (sch : SweepSchedule P H Ω s) (ω : Ω)

/-- One step of the mass-aware sweep, if an accepted trial has no spatial alarm. -/
theorem stepRoots_tileStepM (acc : SweepAccM H.L sch.nT) (k : Fin sch.nT) (d : TileDecision sch k)
    (hd : d.accept = true → (mainEndM sch ω acc k).spatialAlarm = false) :
    StepRoots (fun k => (sch.cfg k).Q_tile) (fun k => (sch.cfg k).Ralarm)
      (fun k => (sch.cfg k).B_cap) (fun k => ((sch.cfg k).B_cap + 1) * (sch.cfg k).R0)
      (fun k => TileRoot (sch.cfg k) (sch.seed k ω)) k acc.st.terminalSet
      (tileStepM sch ω acc k d).st.terminalSet := by
  have hrb : ∀ v, v ∈ (rollbackM sch acc k).terminalSet → v ∈ acc.st.terminalSet := fun v hv => by
    have h := mem_terminalSet'.mp hv
    unfold rollbackM at h
    rw [markPending_kind] at h
    exact mem_terminalSet'.mpr h
  unfold tileStepM
  by_cases hf : d.accept = true
  · simp only [hf, ↓reduceIte]
    obtain ⟨X, hX, h⟩ := (tileMarkInv_free (sch.cfg k) acc.st acc.mass (sch.signOf acc.st)
      sch.A_pass (sch.cfg k).numSlots (sch.seed k ω)).sparse_roots (hd hf)
    exact ⟨X, hX, fun v hv hv0 =>
      (h v (mem_terminalSet'.mp hv)).resolve_left fun h' => hv0 (mem_terminalSet'.mpr h')⟩
  · simp only [hf, Bool.false_eq_true, ↓reduceIte]
    refine ⟨∅, sparseRoots_empty _ _ _ _, fun v hv hv0 => absurd ?_ hv0⟩
    cases hr : d.retry with
    | none =>
      rw [hr] at hv
      exact hrb v hv
    | some ω' =>
      rw [hr] at hv
      exact hrb v (mem_terminalSet'.mpr (free_allAux _ (sch.hretry_aux k) _ _ _ _ _ ω' v
        (mem_terminalSet'.mp hv)))

/-- **Decisions respect the count alarm**: no tile is accepted after a raised spatial alarm
(the alarm depends on signs only). -/
def AlarmSound (d : ∀ k, TileDecision sch k) (st0 : GlobalStageState H.L) : Prop :=
  ∀ j (hj : j < sch.order.length), (d sch.order[j]).accept = true →
    (mainEndM sch ω (prefixAccM sch ω d st0 j) sch.order[j]).spatialAlarm = false

/-- **Rooted installation for the mass-aware sweep.** -/
theorem rootedInstall_sweepEndM (d : ∀ k, TileDecision sch k) (st0 : GlobalStageState H.L)
    (hnd : sch.order.Nodup) (hd : AlarmSound sch ω d st0) :
    SchedRooted sch ω st0.terminalSet (sweepEndM sch ω d st0).terminalSet := by
  have h := rootedInstall_foldl' _ _ _ _ _ (fun acc k => tileStepM sch ω acc k (d k))
    (fun a => a.st.terminalSet) sch.order hnd (SweepAccM.init sch.nT st0)
    (fun j hj => stepRoots_tileStepM sch ω _ _ _ (hd j hj))
  have hterm : (sweepEndM sch ω d st0).terminalSet = (sweepRunM sch ω d st0).st.terminalSet := by
    ext v
    rw [mem_terminalSet', mem_terminalSet']
    change ((markPending _ _).site v).kind = _ ↔ _
    rw [markPending_kind]
  unfold SchedRooted
  rw [hterm]
  exact h

end Sweep

variable {S0 : Stage0StartData P H} {I : RepairedStageReplayInputs P H}

/-- **A run with the mass-aware sweep is rooted.** `dec` gives the decisions, which may depend on
the entering family and the energy. -/
theorem runRooted_of_execM {sched : RunSched P H I} {B N : ℕ} (hG : SchedTileGeom sched B N)
    (hseed : SeedReadsFlips sched)
    (dec : FullOmega H.L H.m I.PrivCoord I.PrivVal → (s : Fin H.m) → (ℝ → GlobalStageState H.L) →
      ℝ → ∀ k, TileDecision (sched s) k)
    (hrun : RunSweepTerminals S0 fun ω s st E => sweepEndM (sched s) ω (dec ω s st E) (st E))
    (hdec : ∀ (ω : FullOmega H.L H.m I.PrivCoord I.PrivVal) (k : ℕ) (hk : k + 1 ≤ H.m) (E : ℝ),
      E ∈ Set.Ioo P.u P.v → E ∉ ((runSweepOut P H S0 I ω k hk).stageCuts : Set ℝ) →
      AlarmSound (sched ⟨k, Nat.lt_of_succ_le hk⟩) ω
        (dec ω ⟨k, Nat.lt_of_succ_le hk⟩
          (repairedRun P H S0 I ω k (Nat.le_of_succ_le hk)).state E)
        ((repairedRun P H S0 I ω k (Nat.le_of_succ_le hk)).state E)) :
    RunRooted P H S0 I B N := by
  refine runRooted_of_sched hG hseed fun ω k hk E hE hnc => ?_
  rw [hrun ω k hk E hE hnc]
  exact rootedInstall_sweepEndM (sched ⟨k, Nat.lt_of_succ_le hk⟩) ω _ _ (hG.nodup _)
    (hdec ω k hk E hE hnc)

end

end Anderson3D.GapC.Geo
