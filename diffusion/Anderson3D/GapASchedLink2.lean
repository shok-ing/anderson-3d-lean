import Anderson3D.GapASchedLink1
import Anderson3D.GapCGlueBirth
import Anderson3D.GapCTerminal

/-!
# Part A, link 2: the run of the assembly is the exact run at one energy

* `RunFollows`: the one-step equations of the run: sweep and first reset are those of `storedExec`, the
  commit data install `clrV` and fail `clrF` for the node cuts of the stored run, the second reset uses
  the root `firstResetZ` of the committed state and the stored vector `mid2Val`.
* `repairedRun_state_eq`: off the cuts of the run, `repairedRun` at stage `k` is `exState`, and the
  energy is off the clearing cuts of the stored run.
* `exSound_of_runSound`: soundness of the decisions on `exState` from `RunSound`.
-/

namespace Anderson3D.GapA.Sched

open Set
open Anderson3D Anderson3D.StageState Anderson3D.StageTrans Anderson3D.Multiscale Anderson3D.SweepReset
open Anderson3D.GapA.Exec Anderson3D.GapLoc Anderson3D.GapBIn Anderson3D.GapCGlue Anderson3D.GapC
open AndersonTools

noncomputable section

variable {P : ScaleParams} {H : HorizonConfig P} {S0 : Stage0StartData P H}
  {J : RepairedStageReplayInputs P H}
  {sch : (s : Fin H.m) → SweepSchedule P H (FullOmega H.L H.m J.PrivCoord J.PrivVal) s.val}

/-- Node cuts of the clearing anchors of stage `s + 1` of the stored run. -/
def runNode (D : RunLoc sch) (ω : FullOmega H.L H.m J.PrivCoord J.PrivVal) (s : Fin H.m) :
    Torus3D H.L → Finset ℝ :=
  nodeOf s (midPair D P.u P.v ω s (runPair D P.u P.v ω s.val)).1

/-- The sweep output of the run at a stage given as an element of `Fin H.m`. -/
abbrev outAt (S0 : Stage0StartData P H) (J : RepairedStageReplayInputs P H)
    (ω : FullOmega H.L H.m J.PrivCoord J.PrivVal) (s : Fin H.m) :
    StageTransitionOutput P H (fullOmegaTrueSign ω) s.val := runSweepOut P H S0 J ω s.val s.isLt

/-- **The one-step equations of the run.** -/
structure RunFollows (R : RunCommitData P H S0 J) (D : RunLoc sch) (rad b : Fin H.m → ℝ) (B0 : ℕ)
    (C0 : ℝ) : Prop where
  clear : ∀ s, D.clear s = clearLoc P H J.PrivCoord J.PrivVal B0 C0 s
  sweep : ∀ ω (s : Fin H.m) E, (outAt S0 J ω s).nextState E =
    execNextM (storedExec D rad) ω s (repairedRun P H S0 J ω s.val s.isLt.le).state E
  cuts : ∀ ω (s : Fin H.m) (hc : s.val + 1 ≤ H.J_clear),
    clrCuts (outAt S0 J ω s) (runNode D ω s) B0 ⊆ (R.D ω s.val s.isLt hc).stageCuts
  V : ∀ ω (s : Fin H.m) (hc : s.val + 1 ≤ H.J_clear), (R.D ω s.val s.isLt hc).V_del =
    clrV (outAt S0 J ω s) (runNode D ω s) B0 C0 (R.D ω s.val s.isLt hc).stageCuts
  F : ∀ ω (s : Fin H.m) (hc : s.val + 1 ≤ H.J_clear), (R.D ω s.val s.isLt hc).failPending =
    clrF (outAt S0 J ω s) (runNode D ω s) B0 C0 (R.D ω s.val s.isLt hc).stageCuts
  z : ∀ ω (s : Fin H.m) (hc : s.val + 1 ≤ H.J_clear), ∀ E ∈ Ioo P.u P.v,
    E ∉ (R.D ω s.val s.isLt hc).stageCuts → ∀ i,
      (R.D ω s.val s.isLt hc).z₂ E i = firstResetZ (P := P) (H := H) (b s) _ i
  rs : ∀ ω (s : Fin H.m) (hc : s.val + 1 ≤ H.J_clear), ∀ E ∈ Ioo P.u P.v,
    E ∉ (R.D ω s.val s.isLt hc).stageCuts → ∀ i, (R.D ω s.val s.isLt hc).rStored₂ E i =
      mid2Val D P.u P.v ω s (runPair D P.u P.v ω s.val) E i.1

/-- The reset after the commit, for two descriptions of the committed state. -/
lemma reset_congr {st st' : GlobalStageState H.L} (h : st = st') (s : Fin H.m) (b : Fin H.m → ℝ)
    (z rS : {i // i ∈ st.activeSet} → ℂ) (val : Torus3D H.L → ℂ)
    (hz : ∀ i, z i = firstResetZ (P := P) (H := H) (b s) st i) (hr : ∀ i, rS i = val i.1) :
    updateActiveR st (fun i => (st.site i.1).rExact + z i) rS =
      updateActiveR st' (resetRoot b s st') fun i => val i.1 := by
  subst h
  rw [show z = firstResetZ (P := P) (H := H) (b s) st from funext hz, show rS = _ from funext hr]
  rfl

variable {R : RunCommitData P H S0 J} {D : RunLoc sch} {rad b : Fin H.m → ℝ} {B0 : ℕ} {C0 : ℝ}

/-- **The run is the exact run at the energy `E`, off its cuts.**  The last clause: `E` is off the
clearing cuts of the stored run before stage `k`. -/
theorem repairedRun_state_eq (hD : RunLocOK D P.u P.v) (hR : RunFollows R D rad b B0 C0)
    (h0 : ∀ E ∈ Ioo P.u P.v, E ∉ S0.initCuts →
      HasRec (initStageState P H S0 E) (fun x => ⟨eraseExact (D.r0 E x), 1, false⟩))
    (ω : FullOmega H.L H.m J.PrivCoord J.PrivVal) (k : ℕ) (hk : k ≤ H.m) :
    ∀ E ∈ Ioo P.u P.v, E ∉ (repairedRun P H S0 J ω k hk).cuts →
      (repairedRun P H S0 J ω k hk).state E =
        exState D P.u P.v (resetRoot rad) (resetRoot b) (initStageState P H S0 E) E ω k ∧
      ClearGood D P.u P.v E k ω := by
  induction k with
  | zero => exact fun E _ _ => ⟨rfl, fun s' h => absurd h (Nat.not_lt_zero _)⟩
  | succ k ih =>
    set s : Fin H.m := ⟨k, hk⟩ with hs
    have ih := ih (Nat.le_of_succ_le hk)
    have hsub := run_cuts_sub_sweep (S0 := S0) (I := J) ω k hk
    have hini : S0.initCuts ⊆ (outAt S0 J ω s).stageCuts :=
      (run_cuts_mono (S0 := S0) (I := J) ω 0 (Nat.zero_le _) k (Nat.zero_le _) _).trans hsub
    -- after the sweep and the first reset
    have hmid : ∀ E ∈ Ioo P.u P.v, E ∉ (outAt S0 J ω s).stageCuts → (outAt S0 J ω s).nextState E =
        exMid D P.u P.v (resetRoot rad) E ω s (runPair D P.u P.v ω k)
          (exState D P.u P.v (resetRoot rad) (resetRoot b) (initStageState P H S0 E) E ω k) := by
      intro E hE hc
      rw [hR.sweep ω s E, execNextM_eq_exMid, (ih E hE fun h => hc (hsub h)).1]
    have hrec : ∀ E ∈ Ioo P.u P.v, E ∉ (outAt S0 J ω s).stageCuts →
        HasRec ((outAt S0 J ω s).nextState E) ((midPair D P.u P.v ω s (runPair D P.u P.v ω k)).2 E) := by
      intro E hE hc
      rw [hmid E hE hc]
      exact stored_mid (ω := ω) hD s _ E (runPair_clean ω k E) (exState_hasRec hD (h0 E hE fun h => hc (hini h)) ω k)
        (resetRoot rad s _) _ fun _ => rfl
    intro E hE hn
    have hsw : E ∉ (outAt S0 J ω s).stageCuts := fun h => hn (runSweepOut_cuts_sub ω k hk h)
    obtain ⟨_, i2⟩ := ih E hE fun h => hsw (hsub h)
    have q := exState_succ D P.u P.v (resetRoot rad) (resetRoot b) (initStageState P H S0 E) E ω s
    change exState D P.u P.v _ _ _ E ω (k + 1) = exStage D P.u P.v _ _ E ω s (runPair D P.u P.v ω k)
      (exState D P.u P.v _ _ _ E ω k) at q
    rw [q]
    change ((repairedStep P H J ω s (repairedRun P H S0 J ω k (Nat.le_of_succ_le hk))).nextState E) = _ ∧ _
    change E ∉ (repairedStep P H J ω s (repairedRun P H S0 J ω k (Nat.le_of_succ_le hk))).stageCuts at hn
    unfold repairedStep at hn ⊢
    by_cases hc : k + 1 ≤ H.J_clear
    · rw [dite_eq_left hc] at hn ⊢
      have hnc : E ∉ (R.D ω k hk hc).stageCuts := by rw [← R.cuts_eq ω k hk hc]; exact hn
      have hsubU := hR.cuts ω s hc
      have hp := runPair_const ω hD k
      obtain ⟨v1, v2⟩ := clearVF_eq hD (hR.clear s) hp hrec hE hsubU hnc
      have hV : (R.D ω k hk hc).V_del E = clearV D P.u P.v ω s (runPair D P.u P.v ω k) E :=
        (congrFun (hR.V ω s hc) E).trans v1.symm
      have hF : (R.D ω k hk hc).failPending E = clearF D P.u P.v ω s (runPair D P.u P.v ω k) E :=
        (congrFun (hR.F ω s hc) E).trans v2.symm
      have hσ : (D.clear s).σ = P.σ := by rw [hR.clear s]; rfl
      have hη : (D.clear s).η ω = fullOmegaTrueSign ω := by rw [hR.clear s]; rfl
      have hcom : applySimultaneousCommit ((outAt S0 J ω s).nextState E) P.σ (fullOmegaTrueSign ω)
          ((R.D ω k hk hc).V_del E) ((R.D ω k hk hc).failPending E) =
          exCommit D P.u P.v (resetRoot rad) E ω s (runPair D P.u P.v ω k)
            (exState D P.u P.v (resetRoot rad) (resetRoot b) (initStageState P H S0 E) E ω k) := by
        unfold exCommit
        rw [hV, hF, hσ, hη, hmid E hE hsw]
      refine ⟨?_, fun s' h hc' c => ?_⟩
      · refine (congrFun (R.next_eq ω k hk hc) E).trans ?_
        rw [commitOfData_nextState]
        refine (reset_congr hcom s b _ _ (mid2Val D P.u P.v ω s (runPair D P.u P.v ω k) E)
          (hR.z ω s hc E hE hnc) (hR.rs ω s hc E hE hnc)).trans ?_
        unfold exStage
        rw [ite_eq_left (show s.val + 1 ≤ H.J_clear from hc)]
      · rcases Nat.lt_succ_iff_lt_or_eq.1 h with h | h
        · exact i2 s' h hc' c
        · obtain rfl : s' = s := Fin.ext h
          exact clearCuts_off hD (hR.clear s) hp hrec hE (fun h => hnc (hsubU h)) c
    · rw [dite_eq_right hc] at hn ⊢
      refine ⟨?_, fun s' h hc' c => ?_⟩
      · unfold exStage
        rw [ite_eq_right (show ¬ s.val + 1 ≤ H.J_clear from hc)]
        exact hmid E hE hsw
      · rcases Nat.lt_succ_iff_lt_or_eq.1 h with h | h
        · exact i2 s' h hc' c
        · exact absurd (h ▸ hc') hc

/-- **The state entering every stage**, off the final cuts of the run. -/
theorem repairedRun_state_eq_final (hD : RunLocOK D P.u P.v) (hR : RunFollows R D rad b B0 C0)
    (h0 : ∀ E ∈ Ioo P.u P.v, E ∉ S0.initCuts →
      HasRec (initStageState P H S0 E) (fun x => ⟨eraseExact (D.r0 E x), 1, false⟩))
    (ω : FullOmega H.L H.m J.PrivCoord J.PrivVal) (k : ℕ) (hk : k ≤ H.m) {E : ℝ} (hE : E ∈ Ioo P.u P.v)
    (hn : E ∉ repairedFinalCuts P H S0 J ω) :
    (repairedRun P H S0 J ω k hk).state E =
        exState D P.u P.v (resetRoot rad) (resetRoot b) (initStageState P H S0 E) E ω k ∧
      ClearGood D P.u P.v E k ω :=
  repairedRun_state_eq hD hR h0 ω k hk E hE fun h => hn (final_cuts_sub (S0 := S0) (I := J) k hk h)

end

end Anderson3D.GapA.Sched
