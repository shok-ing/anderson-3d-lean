import Anderson3D.GapAExec2Sweep

/-!
# Part A: which flips can have been read at a site that is still eligible

`sweep_reads`: if a processed tile read the flip `(x, r)` of the full sample (through its first
trial, accepted or not) and `x` is still eligible (active, not pending) at a later position, then
`r = 0`, `x` is a slot of that tile, and in the late regime the flip was `false`.  This is the
execution half of `GapACond.HistOK`.  Inputs: the cascade range of a tile lies in its tested region,
and accepted trials raised no spatial alarm.  Decisions and sample are arbitrary.
-/

namespace Anderson3D.GapA.Exec

open Anderson3D Anderson3D.StageState Anderson3D.OrdinaryTile

noncomputable section

variable {P : ScaleParams} {H : HorizonConfig P} {Ω : Type} {s : ℕ}

/-- Not eligible: terminal or pending. -/
def Inel {L : ℕ} [NeZero L] (st : GlobalStageState L) (v : Torus3D L) : Prop :=
  (st.site v).kind = .terminal ∨ (st.site v).pending = true

lemma inel_iff {L : ℕ} [NeZero L] (st : GlobalStageState L) (v : Torus3D L) :
    Inel st v ↔ v ∉ st.activeSet \ st.pendingSet := by
  unfold Inel
  simp only [GlobalStageState.activeSet, GlobalStageState.pendingSet, Finset.mem_sdiff,
    Finset.mem_filter, Finset.mem_univ, true_and]
  cases h : (st.site v).pending <;> by_cases h' : (st.site v).kind = .terminal <;> simp [h']

lemma KindPendOK.inel {l : ℕ} {T : TileConfig P H s l} {ω' : TileOmega P H T}
    {old new : Torus3D H.L → SiteData} (h : KindPendOK T ω' old new) {v : Torus3D H.L}
    (hv : (old v).kind = .terminal ∨ (old v).pending = true) :
    (new v).kind = .terminal ∨ (new v).pending = true :=
  hv.imp (h v).2.1 fun hp => (h v).1.trans hp

variable (sch : SweepSchedule P H Ω s) (ω : Ω)

lemma inel_rollbackM (acc : SweepAccM H.L sch.nT) (k : Fin sch.nT) {v : Torus3D H.L}
    (hv : Inel acc.st v ∨ v ∈ (sch.cfg k).Q_test) : Inel (rollbackM sch acc k) v := by
  unfold Inel rollbackM markPending hardAddM
  dsimp only
  split_ifs with h
  · exact Or.inr rfl
  · rcases hv with hv | hv
    · exact hv
    · by_cases hk : (acc.st.site v).kind = .terminal
      · exact Or.inl hk
      · exact absurd ⟨Finset.mem_inter.mpr ⟨hv, by simpa [GlobalStageState.activeSet] using hk⟩, hk⟩ h

/-- Ineligible sites stay ineligible, whatever the decision. -/
lemma inel_tileStepM (acc : SweepAccM H.L sch.nT) (k : Fin sch.nT) (d : TileDecision sch k)
    {v : Torus3D H.L} (hv : Inel acc.st v) : Inel (tileStepM sch ω acc k d).st v := by
  rcases (tileStepM_cases sch ω acc k d).2.2.2 with ⟨_, hKP, _⟩ | ⟨_, _, _, _, ω', hKP⟩
  · exact hKP.inel hv
  · exact hKP.inel (inel_rollbackM sch acc k (Or.inl hv))

lemma inel_prefixAccM (d : ∀ k, TileDecision sch k) (st0 : GlobalStageState H.L) {i j : ℕ}
    (hij : i ≤ j) (hj : j ≤ sch.order.length) {v : Torus3D H.L}
    (hv : Inel (prefixAccM sch ω d st0 i).st v) : Inel (prefixAccM sch ω d st0 j).st v := by
  induction j, hij using Nat.le_induction with
  | base => exact hv
  | succ j hij ih =>
    rw [prefixAccM_succ sch ω d st0 j (by omega)]
    exact inel_tileStepM sch ω _ _ _ (ih (by omega))

/-- **Reads of a sweep prefix at a site that is still eligible.** -/
theorem sweep_reads (d : ∀ k, TileDecision sch k) (st0 : GlobalStageState H.L)
    (hU : ∀ k, (sch.cfg k).U_phys ⊆ (sch.cfg k).Q_test)
    (hal : ∀ j (hj : j < sch.order.length), (d sch.order[j]).accept = true →
      (mainEndM sch ω (prefixAccM sch ω d st0 j) sch.order[j]).spatialAlarm = false)
    {j : ℕ} (hj : j ≤ sch.order.length) (i : ℕ) (hi : i < sch.order.length) (hij : i < j)
    (x : {x // x ∈ (sch.cfg sch.order[i]).U_phys}) (r : Fin (H.m - s))
    (hr : TileCoord.phys x r ∈ (mainEndM sch ω (prefixAccM sch ω d st0 i) sch.order[i]).readCoords) :
    x.1 ∉ (prefixAccM sch ω d st0 j).st.activeSet \ (prefixAccM sch ω d st0 j).st.pendingSet ∨
      (r.val = 0 ∧ x.1 ∈ (sch.cfg sch.order[i]).Q_tile ∧
        ¬ LateRev (sch.cfg sch.order[i]) (sch.seed sch.order[i] ω) x.1) := by
  rw [← inel_iff]
  suffices h : Inel (prefixAccM sch ω d st0 (i + 1)).st x.1 ∨
      (r.val = 0 ∧ x.1 ∈ (sch.cfg sch.order[i]).Q_tile ∧
        ¬ LateRev (sch.cfg sch.order[i]) (sch.seed sch.order[i] ω) x.1) from
    h.imp_left (inel_prefixAccM sch ω d st0 (by omega) hj)
  rw [prefixAccM_succ sch ω d st0 i hi]
  cases ha : (d sch.order[i]).accept
  · left
    rcases (tileStepM_cases sch ω (prefixAccM sch ω d st0 i) sch.order[i] (d sch.order[i])).2.2.2 with
      ⟨h, _⟩ | ⟨_, _, _, _, ω', hKP⟩
    · rw [ha] at h; cases h
    · exact hKP.inel (inel_rollbackM sch _ _ (Or.inr (hU _ x.2)))
  · rw [tileStepM_accept sch ω _ _ _ ha]
    have hend := runTileFreeM_end (sch.cfg sch.order[i]) (prefixAccM sch ω d st0 i).st
      (prefixAccM sch ω d st0 i).mass (sch.signOf (prefixAccM sch ω d st0 i).st) sch.A_pass
      (sch.seed sch.order[i] ω) (hal i hi ha)
    rcases hend.reads_ok x r hr with h | ⟨h0, hs, _, _, hrev⟩
    · exact Or.inl (Or.inl h)
    · exact Or.inr ⟨h0, List.mem_toFinset.mpr hs, hrev⟩

end

end Anderson3D.GapA.Exec
