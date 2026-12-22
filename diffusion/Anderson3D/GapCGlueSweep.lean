import Anderson3D.GapAExec2
import Anderson3D.GapLocReport
import Anderson3D.GapCGlueAlarm

/-!
# Part C glue: the failed tiles of the mass-aware sweep

* `failed_region_pending`: after the sweep all active sites of the tested region of a failed tile
  are pending.
* `failed_leaf`: a failed tile has a numerical failure, or a count alarm event at a site of its
  tested region.
* `sweep_births`: every pending site after the sweep is near an old pending site, or near the tested
  region of a failed tile.
-/

namespace Anderson3D.GapCGlue

open scoped BigOperators
open Anderson3D Anderson3D.StageState Anderson3D.OrdinaryTile Anderson3D.Multiscale
open Anderson3D.GapA.Exec Anderson3D.GapLoc
open AndersonTools

noncomputable section

variable {P : ScaleParams} {H : HorizonConfig P}

/-! ## 1. Pending flags of a failed region -/

lemma markPending_keep {L : ℕ} [NeZero L] (st : GlobalStageState L) (S : Finset (Torus3D L))
    (v : Torus3D L) (h : (st.site v).pending = true) :
    ((markPending st S).site v).pending = true := by
  unfold markPending; dsimp only; split_ifs <;> [rfl; exact h]

lemma markPending_mem {L : ℕ} [NeZero L] (st : GlobalStageState L) (S : Finset (Torus3D L))
    (v : Torus3D L) (hv : v ∈ S) (hk : (st.site v).kind ≠ .terminal) :
    ((markPending st S).site v).pending = true := by
  unfold markPending; dsimp only; rw [ite_eq_left ⟨hv, hk⟩]

section Sweep

variable {Ω : Type} {s : ℕ} (sch : SweepSchedule P H Ω s) (ω : Ω)
  (d : ∀ k, TileDecision sch k) (st0 : GlobalStageState H.L)

/-- Every site of the tested region of a failed tile is terminal or pending. -/
def FailedPending (acc : SweepAccM H.L sch.nT) : Prop :=
  ∀ k ∈ acc.failed, ∀ v ∈ (sch.cfg k).Q_test,
    (acc.st.site v).kind = .terminal ∨ (acc.st.site v).pending = true

theorem failedPending_step (acc : SweepAccM H.L sch.nT) (h : FailedPending sch acc) (k : Fin sch.nT)
    (dk : TileDecision sch k) : FailedPending sch (tileStepM sch ω acc k dk) := by
  intro k' hk' v hv
  rcases (tileStepM_cases sch ω acc k dk).2.2.2 with
    ⟨_, hKP, _, _, hf⟩ | ⟨_, _, _, hf, ω', hKP⟩
  · rw [hf] at hk'
    exact (h k' hk' v hv).imp (hKP v).2.1 fun hp => (hKP v).1.trans hp
  · have hroll : ((rollbackM sch acc k).site v).kind = .terminal ∨
        ((rollbackM sch acc k).site v).pending = true := by
      by_cases ht : (acc.st.site v).kind = .terminal
      · exact Or.inl ((markPending_kind _ _ v).trans ht)
      · right
        rw [hf] at hk'
        rcases Finset.mem_insert.1 hk' with rfl | hk'
        · refine markPending_mem _ _ v (Finset.mem_inter.2 ⟨hv, ?_⟩) ht
          exact Finset.mem_filter.2 ⟨Finset.mem_univ _, ht⟩
        · exact markPending_keep _ _ v ((h k' hk' v hv).resolve_left ht)
    exact hroll.imp (hKP v).2.1 fun hp => (hKP v).1.trans hp

/-- **After the sweep, all active sites of the tested region of a failed tile are pending.** -/
theorem failed_region_pending {k : Fin sch.nT} (hk : k ∈ (sweepRunM sch ω d st0).failed)
    {v : Torus3D H.L} (hv : v ∈ (sch.cfg k).Q_test) (ha : v ∈ (sweepEndM sch ω d st0).activeSet) :
    v ∈ (sweepEndM sch ω d st0).pendingSet := by
  have hF : FailedPending sch (sweepRunM sch ω d st0) := by
    rw [← prefixAccM_length]
    exact prefixAccM_induction sch ω d st0 (fun _ acc => FailedPending sch acc)
      (fun _ h => absurd h (Finset.notMem_empty _))
      (fun _ _ h => failedPending_step sch ω _ h _ _) _ le_rfl
  have ha' : ((sweepEndM sch ω d st0).site v).kind ≠ .terminal := (Finset.mem_filter.1 ha).2
  refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ha', ?_⟩
  rw [sweepEndM_site_kind] at ha'
  exact markPending_keep _ _ v ((hF k hk v hv).resolve_left ha')

/-! ## 2. The reason of a failure -/

/-- Every decision is sound at its prefix. -/
def SoundPrefixes : Prop :=
  ∀ j (hj : j < sch.order.length),
    TileSound sch ω (prefixAccM sch ω d st0 j) sch.order[j] (d sch.order[j])

/-- An alarm of the stopped trial is an alarm of the trial without numerical stops. -/
theorem alarm_free_of_prefix {l : ℕ} (T : TileConfig P H s l) {K : Finset (Torus3D H.L)}
    (st1 : GlobalStageState H.L)
    (m : Torus3D H.L → ℝ) (σ₀ : Torus3D H.L → Bool) (A_pass : ℝ) (ω' : TileOmega P H T) (k : ℕ) :
    (runTilePrefixK T K st1 m σ₀ A_pass k ω').spatialAlarm = true →
      (runTileFreeM T st1 m σ₀ A_pass k ω').spatialAlarm = true := by
  suffices h : ((runTilePrefixK T K st1 m σ₀ A_pass k ω').stopped = false →
      ∀ j ≤ k, (runTilePrefixK T K st1 m σ₀ A_pass j ω').stopped = false) ∧
      ((runTilePrefixK T K st1 m σ₀ A_pass k ω').spatialAlarm = true →
        (runTileFreeM T st1 m σ₀ A_pass k ω').spatialAlarm = true) from h.2
  induction k with
  | zero => exact ⟨fun h j hj => by rw [Nat.le_zero.1 hj]; exact h, fun h => Bool.noConfusion h⟩
  | succ k ih =>
    have hP : runTilePrefixK T K st1 m σ₀ A_pass (k + 1) ω' =
        stepTileExecK T K A_pass ω' (runTilePrefixK T K st1 m σ₀ A_pass k ω') := rfl
    cases hs : (runTilePrefixK T K st1 m σ₀ A_pass k ω').stopped
    · have hns := ih.1 hs
      constructor
      · intro h j hj
        rcases Nat.le_succ_iff.1 hj with hj | rfl
        · exact hns j hj
        · exact h
      · intro h
        rw [runTileFreeM_eqK T st1 m σ₀ A_pass ω' (k + 1) fun j hj => hns j (Nat.lt_succ_iff.1 hj)]
        exact h
    · rw [hP, stepTileExecK_stopped_true T A_pass ω' _ hs]
      refine ⟨fun h => absurd (hs.symm.trans h) Bool.noConfusion, fun h => ?_⟩
      cases hc : (runTileFreeM T st1 m σ₀ A_pass (k + 1) ω').spatialAlarm
      · have h1 := alarm_mono_step T A_pass ω' (runTileFreeM T st1 m σ₀ A_pass k ω')
          (iterFree_stopped T A_pass ω' _ rfl k) hc
        exact absurd (h1.symm.trans (ih.2 h)) Bool.noConfusion
      · rfl

/-- An alarm of the trial without numerical stops has a witness. -/
theorem alarmWit_of_freeM {l : ℕ} (T : TileConfig P H s l) (st1 : GlobalStageState H.L)
    (m : Torus3D H.L → ℝ) (σ₀ : Torus3D H.L → Bool) (A_pass : ℝ) (k : ℕ) (ω' : TileOmega P H T)
    (h : (runTileFreeM T st1 m σ₀ A_pass k ω').spatialAlarm = true) : AlarmWit T ω' := by
  have hall : ∀ n, AlarmInv T ω' (runTileFreeM T st1 m σ₀ A_pass n ω') := by
    intro n
    induction n with
    | zero => exact ⟨fun _ hx => hx, fun _ hz => absurd hz (Finset.notMem_empty _),
        fun h => Bool.noConfusion h⟩
    | succ n ih =>
      obtain ⟨h1, h2, h3⟩ := alarmInv_step T A_pass ω' _ ih
      exact ⟨h1, h2, h3⟩
  exact (hall k).alarm h

/-- **Named input**: if tile `k` is rejected without a spatial alarm, by a numerical failure of its
first trial, this is charged to a site of its tested region. -/
def NumFailCharged (Num : Torus3D H.L → Prop) : Prop :=
  ∀ j (hj : j < sch.order.length), (d sch.order[j]).accept = false →
    (mainEndM sch ω (prefixAccM sch ω d st0 j) sch.order[j]).spatialAlarm = false →
    sch.seed sch.order[j] ω ∈ trialFailM (sch.cfg sch.order[j]) (prefixAccM sch ω d st0 j).st
      (prefixAccM sch ω d st0 j).mass (sch.signOf (prefixAccM sch ω d st0 j).st) sch.A_pass →
    ∃ c ∈ (sch.cfg sch.order[j]).Q_test, Num c

/-- **A failed tile has a leaf in its tested region.** -/
theorem failed_leaf (hT : SoundPrefixes sch ω d st0) {Num : Torus3D H.L → Prop}
    (hN : NumFailCharged sch ω d st0 Num) {f : Torus3D H.L × Fin (H.m - 1) → Bool}
    (hf : ∀ k, ReadsTrueFlips (sch.cfg k) (sch.seed k ω) f) {R : ℕ}
    (hR : ∀ k, 3 * alarmRad (sch.cfg k) ≤ R) (hB : ∀ k, Freedman.BPar ≤ (sch.cfg k).B_cap)
    {k : Fin sch.nT} (hk : k ∈ (sweepRunM sch ω d st0).failed) :
    ∃ c ∈ (sch.cfg k).Q_test, Num c ∨ ((H.clock (s + 1)) ^ Freedman.aPar < H.lam ∧
      f ∈ spatialCountAlarmFlipEvent H.L H.m (s + 1) R c) := by
  obtain ⟨hrej, j, hj, rfl⟩ := sweepRunM_failed sch ω d st0 k hk
  cases h : (mainEndM sch ω (prefixAccM sch ω d st0 j) sch.order[j]).spatialAlarm
  case true =>
    have hw := alarmWit_of_freeM _ _ _ _ _ _ _ h
    obtain ⟨c, hc, hev⟩ := hw.event (hf _) (hR _) (hB _)
    refine ⟨c, hc, Or.inr ⟨?_, hev⟩⟩
    have hl : H.lam > (H.clock s) ^ Freedman.aPar := by
      have h1 := hw.1
      unfold TileConfig.isLate TileConfig.t at h1
      exact of_decide_eq_true h1
    have hle : H.clock (s + 1) ≤ H.clock s := by
      rw [H.clock_succ]; exact mul_le_of_le_one_left (H.clock_pos s).le P.hq_lt1.le
    exact lt_of_le_of_lt (Real.rpow_le_rpow (H.clock_pos _).le hle
      (by unfold Freedman.aPar; norm_num)) hl
  case false =>
    have hf := ((hT j hj).reject_event hrej).resolve_left fun hp => by
      have h1 := alarm_free_of_prefix _ _ _ _ _ _ _ hp
      exact absurd (h.symm.trans h1) Bool.noConfusion
    obtain ⟨c, hc, hn⟩ := hN j hj hrej h hf
    exact ⟨c, hc, Or.inl hn⟩

/-! ## 3. Births -/

/-- **Provenance of the pending sites of the sweep.** -/
theorem sweep_births {y : Torus3D H.L} (hy : y ∈ (sweepEndM sch ω d st0).pendingSet) :
    (∃ y' ∈ st0.pendingSet, ResetGeom.torusL1Dist H.L y y' ≤ 3 * gRad sch) ∨
      ∃ k ∈ (sweepRunM sch ω d st0).failed, ∃ p ∈ (sch.cfg k).Q_test,
        ResetGeom.torusL1Dist H.L y p ≤ 3 * gRad sch := by
  have h0 : ResetGeom.torusL1Dist H.L y y ≤ 3 * gRad sch := by
    rw [ResetGeom.torusL1Dist_self]; exact Nat.zero_le _
  have hL1 : ∀ p, ResetGeom.torusLinfDist H.L y p ≤ gRad sch →
      ResetGeom.torusL1Dist H.L y p ≤ 3 * gRad sch := fun p hp =>
    (torusL1Dist_le_three_mul_linf H.L y p).trans (Nat.mul_le_mul_left 3 hp)
  rcases sweepEndM_pending_prov sch ω d st0 _ (le_gRad _) y hy with
    h | ⟨k, hk, hq⟩ | ⟨p, hp | ⟨k, hk, hq⟩, hd⟩
  · exact Or.inl ⟨y, h, h0⟩
  · exact Or.inr ⟨k, hk, y, hq, h0⟩
  · exact Or.inl ⟨p, hp, hL1 p hd⟩
  · exact Or.inr ⟨k, hk, p, hq, hL1 p hd⟩

/-! ## 4. No accepted tile after an alarm -/

/-- **`AlarmSound` from the soundness of the decisions.** -/
theorem alarmSound_of_sound (hT : SoundPrefixes sch ω d st0) (j : ℕ) (hj : j < sch.order.length)
    (ha : (d sch.order[j]).accept = true) :
    (mainEndM sch ω (prefixAccM sch ω d st0 j) sch.order[j]).spatialAlarm = false :=
  (alarmFree_of_sound (hT j hj)).1 ha

end Sweep

end

end Anderson3D.GapCGlue
