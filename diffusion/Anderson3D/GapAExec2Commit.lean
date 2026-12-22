import Anderson3D.GapAExec2Outcome
import Anderson3D.GapLocIface
import Anderson3D.GapACondBridge
import Anderson3D.GapAPassTrial

/-!
# Part A: `TrialsCommitted` from the decisions

* `exists_aux_seed`: if the numerical failure probability of an all-auxiliary trial is below `1`,
  some auxiliary seed does not fail (the trial reads slot coordinates only).
* `trialsCommitted_of_sound`: `TileSound` at every position and that bound for the retries of
  rejected tiles give `TrialsCommitted`.
* `allAux_runK_seed`: the same reads for the run `runTilePrefixK` over the passive set `passSet`.
-/

namespace Anderson3D.GapA.Exec

open Anderson3D Anderson3D.StageState Anderson3D.OrdinaryTile Anderson3D.OrdinaryTile.GapACond
open Anderson3D.GapLoc
open AndersonTools

noncomputable section

variable {P : ScaleParams} {H : HorizonConfig P} {s l : ℕ}

/-- The regenerated run over the passive set of a family is `runTilePrefixK`. -/
lemma runTilePrefix_eq_K [F : GapAPass.PassFam] (T : TileConfig P H s l) (st0 : GlobalStageState H.L)
    (σ₀ : Torus3D H.L → Bool) (A_pass : ℝ) (k : ℕ) (ω : TileOmega P H T) :
    GapAPass.runTilePrefix T st0 σ₀ A_pass k ω =
      runTilePrefixK T (F.pass T) st0 (F.mass T) σ₀ A_pass k ω := by
  induction k with
  | zero => exact initTileExecState_eq T st0 σ₀
  | succ k ih => exact congrArg (stepTileExecK T (F.pass T) A_pass ω) ih

/-- A family with the passive set `T.K_0 ∩ A` and the entering masses `m` for the tile `T`. -/
@[instance_reducible] private def passOf (T : TileConfig P H s l) (A : Finset (Torus3D H.L)) (m : Torus3D H.L → ℝ) :
    GapAPass.PassFam where
  toFeedFam := feedOf T ∅ m
  pass := fun {_ H' _ _} T' => T'.K_0 ∩ if h : H'.L = H.L then h ▸ A else ∅
  pass_sub := fun _ => Finset.inter_subset_left

/-- The all-auxiliary run over a passive set `K_0 ∩ A` depends on the slot coordinates only. -/
lemma allAux_runK_seed (T : TileConfig P H s l) (hall : T.allAux = true) (A : Finset (Torus3D H.L))
    (st0 : GlobalStageState H.L) (m : Torus3D H.L → ℝ) (σ₀ : Torus3D H.L → Bool) (A_pass : ℝ) (k : ℕ)
    (ω : TileOmega P H T) :
    runTilePrefixK T (T.K_0 ∩ A) st0 m σ₀ A_pass k ω =
      runTilePrefixK T (T.K_0 ∩ A) st0 m σ₀ A_pass k
        (OrdinaryTile.auxSeedToTileOmega T fun j => ω (.slot j)) := by
  have h := @GapAPass.allAux_runTilePrefix_depends_only_on_seed (passOf T A m) P H s l T hall st0 σ₀
    A_pass k ω
  have hK : (passOf T A m).pass T = T.K_0 ∩ A :=
    congrArg (T.K_0 ∩ ·) (dite_eq_left (c := H.L = H.L) rfl)
  have hm : (passOf T A m).toFeedFam.mass T = m := feedOf_mass T ∅ m
  have hrun : ∀ ω', @GapAPass.runTilePrefix (passOf T A m) P H s l T st0 σ₀ A_pass k ω' =
      runTilePrefixK T (T.K_0 ∩ A) st0 m σ₀ A_pass k ω' := fun ω' =>
    (@runTilePrefix_eq_K P H s l (passOf T A m) T st0 σ₀ A_pass k ω').trans (by rw [hK, hm])
  rw [hrun, hrun] at h
  exact h

/-- **A good auxiliary seed exists** if the failure probability is below `1`. -/
theorem exists_aux_seed (T : TileConfig P H s l) (hall : T.allAux = true) (st0 : GlobalStageState H.L)
    (m : Torus3D H.L → ℝ) (σ₀ : Torus3D H.L → Bool) (A_pass : ℝ)
    (hP : (OrdinaryTile.tileP T).eventProb (trialFailM T st0 m σ₀ A_pass) < 1) :
    ∃ sd : AuxSeed T, auxOmega T sd ∉ trialFailM T st0 m σ₀ A_pass := by
  by_contra hno
  push Not at hno
  refine hP.ne ?_
  have huniv : trialFailM T st0 m σ₀ A_pass = Finset.univ := by
    refine Finset.eq_univ_iff_forall.2 fun ω => ?_
    have h := hno (toLex fun j => ω (.slot j))
    have hrun : ∀ k, runTilePrefixK T (passSet T st0) st0 m σ₀ A_pass k
        (auxOmega T (toLex fun j => ω (.slot j))) = runTilePrefixK T (passSet T st0) st0 m σ₀ A_pass k ω :=
      fun k => (allAux_runK_seed T hall st0.activeSet st0 m σ₀ A_pass k ω).symm
    simp only [trialFailM, trialFailK, tileNumFailEventK, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
      true_and, hrun] at h ⊢
    exact h
  rw [huniv]
  exact Replay.FiniteProductSpace.sum_prob_eq_one _

variable {Ω : Type}

/-- **`TrialsCommitted` from sound decisions.** -/
theorem trialsCommitted_of_sound (sch : SweepSchedule P H Ω s) (hV : SweepScheduleValid sch) (ω : Ω)
    (d : ∀ k, TileDecision sch k) (st0 : GlobalStageState H.L)
    (hS : ∀ j (hj : j < sch.order.length),
      TileSound sch ω (prefixAccM sch ω d st0 j) sch.order[j] (d sch.order[j]))
    (hP : ∀ j (hj : j < sch.order.length), (d sch.order[j]).accept = false →
      (OrdinaryTile.tileP (sch.retryCfg sch.order[j])).eventProb
        (trialFailM (sch.retryCfg sch.order[j])
          (rollbackM sch (prefixAccM sch ω d st0 j) sch.order[j]) (prefixAccM sch ω d st0 j).mass
          (sch.signOf (rollbackM sch (prefixAccM sch ω d st0 j) sch.order[j])) sch.A_pass) < 1) :
    TrialsCommitted sch ω d st0 where
  no_alarm := fun j hj ha => ((hS j hj).accept_outer ha).no_alarm
  retry := fun k ha hn => by
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem (hV.order_mem k)
    obtain ⟨sd, hsd⟩ := exists_aux_seed _ (sch.hretry_aux _) _ _ _ _ (hP j hj ha)
    exact hsd ((hS j hj).none_event ha hn sd)

end

end Anderson3D.GapA.Exec
