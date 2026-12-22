import Anderson3D.GapASchedReads5
import Anderson3D.GapAExec2Stored

/-!
# Part A, concrete schedule 13: the exact run at one energy and the executed run

* `resetRoot`: the exact values of a reset, `r + z` with `z` the root `firstResetZ` of the state.
* `execNextM_eq_exMid`: sweep and first reset of the execution `storedExec` are `exMid` with `resetRoot`.
* `exState_of_steps`: a family of states which follows the steps `exStage` is `exState`.
* `alarmGood_of_alarmFree`: the alarm clause from the soundness of the decisions.
-/

namespace Anderson3D.GapA.Sched

open Anderson3D Anderson3D.StageState Anderson3D.OrdinaryTile Anderson3D.Multiscale
open Anderson3D.GapA.Exec Anderson3D.GapLoc
open AndersonTools

noncomputable section

variable {P : ScaleParams} {H : HorizonConfig P}

/-- Exact values written by a reset of radius `rad s`. -/
def resetRoot (rad : Fin H.m → ℝ) : ResetFun H :=
  fun s st i => (st.site i.1).rExact + firstResetZ (rad s) st i

/-- **Sweep and first reset of the execution which follows the stored run.** -/
theorem execNextM_eq_exMid {PrivCoord : Type} {PrivVal : PrivCoord → Type}
    {sch : (s : Fin H.m) → SweepSchedule P H (FullOmega H.L H.m PrivCoord PrivVal) s.val}
    (D : RunLoc sch) (rad : Fin H.m → ℝ) (ω : FullOmega H.L H.m PrivCoord PrivVal) (s : Fin H.m)
    (st : ℝ → GlobalStageState H.L) (E : ℝ) :
    execNextM (storedExec D rad) ω s st E =
      exMid D P.u P.v (resetRoot rad) E ω s (runPair D P.u P.v ω s.val) (st E) := rfl

/-- **A run which follows the steps up to stage `k` is `exState` up to stage `k`.** -/
theorem exState_of_steps {Ω : Type} {sch : (s : Fin H.m) → SweepSchedule P H Ω s.val} (D : RunLoc sch)
    (u v : ℝ) (e1 e2 : ResetFun H) (S0 : GlobalStageState H.L) (E : ℝ) (ω : Ω)
    (st : (k : ℕ) → k ≤ H.m → GlobalStageState H.L) (h0 : st 0 (Nat.zero_le _) = S0) (k : ℕ) (hk : k ≤ H.m)
    (hstep : ∀ s : Fin H.m, s.val < k →
      st (s.val + 1) s.isLt = exStage D u v e1 e2 E ω s (runPair D u v ω s.val) (st s.val s.isLt.le)) :
    st k hk = exState D u v e1 e2 S0 E ω k := by
  induction k with
  | zero => exact h0
  | succ k ih =>
    have h1 := hstep ⟨k, hk⟩ (Nat.lt_succ_self k)
    have h2 := exState_succ D u v e1 e2 S0 E ω ⟨k, hk⟩
    dsimp only at h1 h2
    rw [h1, h2, ih (Nat.le_of_succ_le hk) fun s hs => hstep s (hs.trans (Nat.lt_succ_self k))]

/-- The alarm clause of `RunGood` from alarm-free decisions. -/
theorem alarmGood_of_alarmFree {PrivCoord : Type} [Fintype PrivCoord] [DecidableEq PrivCoord]
    {PrivVal : PrivCoord → Type} [∀ c, Fintype (PrivVal c)] [∀ c, DecidableEq (PrivVal c)]
    {P_priv : Replay.FiniteProductSpace PrivCoord PrivVal} {I : SchedInp P H}
    {pSite : PrivCoord → Torus3D H.L} {F : SeedFam P_priv I pSite} {A_pass : ℝ}
    {signOf : GlobalStageState H.L → Torus3D H.L → Bool}
    {D : RunLoc fun s : Fin H.m => sched F A_pass signOf s} {u v : ℝ} {e1 e2 : ResetFun H}
    {S0 : GlobalStageState H.L} {E : ℝ} (s : Fin H.m) (j : ℕ) (ω : FullOmega H.L H.m PrivCoord PrivVal)
    (h : ∀ i (hi : i < (sched F A_pass signOf s).order.length), i < j →
      AlarmFree (sched F A_pass signOf s) ω (runAcc F A_pass signOf D u v e1 e2 S0 E s i ω)
        (sched F A_pass signOf s).order[i]
        (sweepDec (D.sweep s) u v ω (runPair D u v ω s) E (sched F A_pass signOf s).order[i])) :
    AlarmGood F A_pass signOf D u v e1 e2 S0 E s j ω :=
  fun i hi hij ha => (h i hi hij).1 ha

end

end Anderson3D.GapA.Sched
