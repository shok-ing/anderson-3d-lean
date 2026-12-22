import Anderson3D.GapLocStep

/-!
# Replay locality: reports and kinds after the sweep (R4, R5)

For the decision-driven sweep `sweepEndM` with a valid schedule and alarm-free committed trials:

* `sweepEndM_coupled` (R5): an active site which is not pending is coupled;
* `sweepEndM_report` (R4): a coupled site which is not pending carries the report of stage `s + 1`.

`AlarmFree` follows from `TileSound` (`alarmFree_of_sound`).  Both facts pass through the reset, which
changes only `rExact` and `rStored` (`updateActiveR_coupled`, `updateActiveR_report`).
-/

namespace Anderson3D.GapLoc

open scoped BigOperators
open Anderson3D Anderson3D.StageState Anderson3D.OrdinaryTile Anderson3D.GapA.Exec
open AndersonTools

noncomputable section

variable {P : ScaleParams} {H : HorizonConfig P} {s : ℕ} {Ω : Type}

/-- The committed trial of tile `k` raises no spatial alarm. -/
def AlarmFree (sch : SweepSchedule P H Ω s) (ω : Ω) (acc : SweepAccM H.L sch.nT) (k : Fin sch.nT)
    (d : TileDecision sch k) : Prop :=
  (d.accept = true → (mainEndM sch ω acc k).spatialAlarm = false) ∧
    (d.accept = false → ∀ ω', d.retry = some ω' → (retryEndM sch acc k ω').spatialAlarm = false)

lemma alarmFree_of_sound {sch : SweepSchedule P H Ω s} {ω : Ω} {acc : SweepAccM H.L sch.nT}
    {k : Fin sch.nT} {d : TileDecision sch k} (h : TileSound sch ω acc k d) :
    AlarmFree sch ω acc k d :=
  ⟨fun ha => (h.accept_outer ha).no_alarm, fun ha ω' hω => (h.retry_outer ha ω' hω).no_alarm⟩

/-- End of a free run from the exact entering state, relative to the state before preconversion. -/
theorem freeEnd_spec {l : ℕ} (T : TileConfig P H s l) (st0 : GlobalStageState H.L)
    (mass0 : Torus3D H.L → ℝ) (σ₀ : Torus3D H.L → Bool) (A_pass : ℝ) (ω : TileOmega P H T)
    (hal : (runTileFreeM T st0 mass0 σ₀ A_pass T.numSlots ω).spatialAlarm = false) :
    let e := (runTileFreeM T st0 mass0 σ₀ A_pass T.numSlots ω).curSt.site
    (∀ v, (e v).pending = (st0.site v).pending) ∧
    (∀ v, (e v).kind = .auxiliary → (st0.site v).kind = .auxiliary ∨ v ∈ T.preconvSet st0) ∧
    (∀ v, (e v).kind = .coupled → (st0.site v).kind = .coupled) ∧
    (∀ v, v ∉ T.Q_tile → e v = st0.site v ∨ (e v).kind = .terminal) ∧
    (T.allAux = false → ∀ v ∈ T.Q_tile, (e v).kind = .coupled →
      (e v).a = Anderson3D.signVal (xor (σ₀ v) (omegaNextFlip T ω v)) *
        Replay.reportMag P.σ P.q H.m (s + 1)) := by
  intro e
  have I := slotInv_iterFree T A_pass ω (initTileExecStateM T st0 mass0 σ₀) rfl rfl rfl T.numSlots
    le_rfl hal
  have hf0 : ∀ v, (initTileExecStateM T st0 mass0 σ₀).curSt.site v =
      if v ∈ T.preconvSet st0 then preconvertSite (mass0 v * T.t) (st0.site v) else st0.site v :=
    fun v => rfl
  have hnil : ∀ v, v ∉ (iterFree T A_pass ω (initTileExecStateM T st0 mass0 σ₀) T.numSlots).remSlots := by
    have h := I.len; rw [Nat.sub_self] at h
    rw [List.length_eq_zero_iff.mp h]; exact fun v => List.not_mem_nil
  have hpk : ∀ (t : ℝ) (sd : SiteData), (preconvertSite t sd).kind = .coupled → False := by
    intro t sd h; unfold preconvertSite at h
    split_ifs at h with hc
    · exact hc h
  have hQ : ∀ v ∈ T.preconvSet st0, v ∈ T.Q_tile := by
    intro v h2
    unfold TileConfig.preconvSet at h2
    split_ifs at h2 <;> exact (Finset.mem_inter.mp h2).1
  refine ⟨fun v => ?_, fun v hv => ?_, fun v hv => ?_, fun v hv => ?_, fun hall v hv hc => ?_⟩
  · refine (I.pend v).trans ?_
    rw [hf0]; split_ifs
    · exact preconvertSite_pending _ _
    · rfl
  · by_cases hp : v ∈ T.preconvSet st0
    · exact Or.inr hp
    · refine Or.inl ?_
      rcases I.kind v with h | h
      · rw [hf0, ite_eq_right hp] at h; exact h.symm.trans hv
      · exact SiteKind.noConfusion (h.symm.trans hv)
  · rcases I.kind v with h | h
    · rw [hf0] at h
      split_ifs at h
      · exact (hpk _ _ (h.symm.trans hv)).elim
      · exact h.symm.trans hv
    · exact SiteKind.noConfusion (h.symm.trans hv)
  · rcases (I.keep v (Or.inl hv)).1 with h | h
    · rw [hf0, ite_eq_right fun hp => hv (hQ v hp)] at h; exact Or.inl h
    · exact Or.inr h
  · exact I.done hall v hv (hnil v) hc

/-- Kinds and reports along the sweep, after the tiles in `done`. -/
structure RepInv (sch : SweepSchedule P H Ω s) (st0 : GlobalStageState H.L) (rep : Torus3D H.L → ℝ)
    (done : List (Fin sch.nT)) (acc : SweepAccM H.L sch.nT) : Prop where
  aux : ∀ v, (acc.st.site v).kind = .auxiliary → (acc.st.site v).pending = true ∨ v ∈ acc.guards
  fresh : ∀ v, (∀ k ∈ done, v ∉ (sch.cfg k).Q_tile) → (acc.st.site v).kind = .coupled →
    (acc.st.site v).pending = false → acc.st.site v = st0.site v
  rep : ∀ k ∈ done, ∀ v ∈ (sch.cfg k).Q_tile, (acc.st.site v).kind = .coupled →
    (acc.st.site v).pending = false → (acc.st.site v).a = rep v

/-- Hypotheses on signs: the saved sign at `v` is read off the record of `v`, and together with the
next flip it gives the report `rep v` of stage `s + 1` at every entering coupled site. -/
structure SignOK (sch : SweepSchedule P H Ω s) (ω : Ω) (st0 : GlobalStageState H.L)
    (rep : Torus3D H.L → ℝ) : Prop where
  loc : ∀ (st st' : GlobalStageState H.L) v, st.site v = st'.site v → sch.signOf st v = sch.signOf st' v
  next : ∀ k, ∀ v ∈ (sch.cfg k).Q_tile, (st0.site v).kind = .coupled → (st0.site v).pending = false →
    Anderson3D.signVal (xor (sch.signOf st0 v) (omegaNextFlip (sch.cfg k) (sch.seed k ω) v)) *
      Replay.reportMag P.σ P.q H.m (s + 1) = rep v

theorem repInv_step {sch : SweepSchedule P H Ω s} (hV : SweepScheduleValid sch) {ω : Ω}
    {st0 : GlobalStageState H.L} {rep : Torus3D H.L → ℝ} (hS : SignOK sch ω st0 rep)
    {done : List (Fin sch.nT)} {acc : SweepAccM H.L sch.nT} (I : RepInv sch st0 rep done acc)
    {k : Fin sch.nT} (hk : k ∉ done) (d : TileDecision sch k) (hal : AlarmFree sch ω acc k d) :
    RepInv sch st0 rep (done ++ [k]) (tileStepM sch ω acc k d) := by
  have hdisj : ∀ k' ∈ done, ∀ v ∈ (sch.cfg k').Q_tile, v ∉ (sch.cfg k).Q_tile := fun k' hk' v hv hv' =>
    Finset.disjoint_left.mp (hV.slots_disj k' k fun h => hk (h ▸ hk')) hv hv'
  have hfr : ∀ v ∈ (sch.cfg k).Q_tile, ∀ k' ∈ done, v ∉ (sch.cfg k').Q_tile := fun v hv k' hk' hv' =>
    hdisj k' hk' v hv' hv
  cases hacc : d.accept with
  | true =>
    have hstep : tileStepM sch ω acc k d =
        ⟨⟨{ acc.st with site := (mainEndM sch ω acc k).curSt.site },
          acc.guards ∪ (sch.cfg k).preconvSet acc.st, acc.births, acc.failed, acc.retryFailed⟩,
          (mainEndM sch ω acc k).portMass⟩ := by
      unfold tileStepM; rw [hacc]; rfl
    rw [hstep]
    obtain ⟨hp, hau, hco, hkeep, hdone⟩ := freeEnd_spec (sch.cfg k) acc.st acc.mass (sch.signOf acc.st)
      sch.A_pass (sch.seed k ω) (hal.1 hacc)
    refine ⟨fun v hv => ?_, fun v hv hc hpe => ?_, fun k' hk' v hv hc hpe => ?_⟩
    · rcases hau v hv with h | h
      · rcases I.aux v h with h' | h'
        · exact Or.inl ((hp v).trans h')
        · exact Or.inr (Finset.mem_union_left _ h')
      · exact Or.inr (Finset.mem_union_right _ h)
    · have hvk : v ∉ (sch.cfg k).Q_tile := hv k (by simp)
      rcases hkeep v hvk with h | h
      · exact h.trans (I.fresh v (fun k' hk' => hv k' (by simp [hk'])) (hco v hc) ((hp v).symm.trans hpe))
      · exact SiteKind.noConfusion (h.symm.trans hc)
    · have hc0 := hco v hc
      have hp0 : (acc.st.site v).pending = false := (hp v).symm.trans hpe
      rcases List.mem_append.mp hk' with hk'' | hk''
      · rcases hkeep v (hdisj k' hk'' v hv) with h | h
        · exact (congrArg SiteData.a h).trans (I.rep k' hk'' v hv hc0 hp0)
        · exact SiteKind.noConfusion (h.symm.trans hc)
      · obtain rfl := List.mem_singleton.mp hk''
        have h0 := I.fresh v (hfr v hv) hc0 hp0
        refine (hdone (sch.hmain_ord _) v hv hc).trans ?_
        rw [hS.loc acc.st st0 v h0]
        exact hS.next _ v hv (by rw [← h0]; exact hc0) (by rw [← h0]; exact hp0)
  | false =>
    -- the rollback state
    have hrk : ∀ v, ((rollbackM sch acc k).site v).kind = (acc.st.site v).kind := fun v =>
      markPending_kind _ _ v
    have hrs : ∀ v, ((rollbackM sch acc k).site v).pending = false →
        (rollbackM sch acc k).site v = acc.st.site v := by
      intro v h
      unfold rollbackM markPending at h ⊢
      dsimp only at h ⊢
      split_ifs at h ⊢ with hc
      rfl
    have hrp : ∀ v, (acc.st.site v).pending = true → ((rollbackM sch acc k).site v).pending = true := by
      intro v h
      unfold rollbackM markPending
      dsimp only
      split_ifs
      · rfl
      · exact h
    have hrQ : ∀ v ∈ (sch.cfg k).Q_test, (acc.st.site v).kind ≠ .terminal →
        ((rollbackM sch acc k).site v).pending = true := by
      intro v hv hne
      have hm : v ∈ hardAddM sch acc k ∧ (acc.st.site v).kind ≠ .terminal :=
        ⟨Finset.mem_inter.mpr ⟨hv, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩⟩, hne⟩
      unfold rollbackM markPending
      dsimp only
      rw [ite_eq_left hm]
    have J : RepInv sch st0 rep (done ++ [k])
        ⟨⟨rollbackM sch acc k, acc.guards, acc.births ∪ hardAddM sch acc k,
          insert k acc.failed, insert k acc.retryFailed⟩, acc.mass⟩ := by
      refine ⟨fun v hv => ?_, fun v hv hc hpe => ?_, fun k' hk' v hv hc hpe => ?_⟩
      · exact (I.aux v ((hrk v).symm.trans hv)).imp (hrp v) id
      · have h0 := hrs v hpe
        exact h0.trans (I.fresh v (fun k' hk' => hv k' (by simp [hk'])) ((hrk v).symm.trans hc)
          (h0 ▸ hpe))
      · have h0 := hrs v hpe
        rcases List.mem_append.mp hk' with hk'' | hk''
        · exact (congrArg SiteData.a h0).trans (I.rep k' hk'' v hv ((hrk v).symm.trans hc) (h0 ▸ hpe))
        · obtain rfl := List.mem_singleton.mp hk''
          have h1 := hrQ v ((sch.cfg _).hslots_sub_test hv) (by
            rw [(hrk v).symm.trans hc]; exact SiteKind.noConfusion)
          exact Bool.noConfusion (hpe.symm.trans h1)
    cases hret : d.retry with
    | none =>
      have hstep : tileStepM sch ω acc k d =
          ⟨⟨rollbackM sch acc k, acc.guards, acc.births ∪ hardAddM sch acc k,
            insert k acc.failed, insert k acc.retryFailed⟩, acc.mass⟩ := by
        unfold tileStepM; rw [hacc, hret]; rfl
      rw [hstep]; exact J
    | some ω' =>
      have hstep : tileStepM sch ω acc k d =
          ⟨⟨{ rollbackM sch acc k with site := (retryEndM sch acc k ω').curSt.site }, acc.guards,
            acc.births ∪ hardAddM sch acc k, insert k acc.failed, acc.retryFailed⟩,
            (retryEndM sch acc k ω').portMass⟩ := by
        unfold tileStepM; rw [hacc, hret]; rfl
      rw [hstep]
      obtain ⟨hp, hau, hco, hkeep, _⟩ := freeEnd_spec (sch.retryCfg k) (rollbackM sch acc k) acc.mass
        (sch.signOf (rollbackM sch acc k)) sch.A_pass ω' (hal.2 hacc ω' hret)
      have hsame : ∀ v, ((retryEndM sch acc k ω').curSt.site v).kind = .coupled →
          ((retryEndM sch acc k ω').curSt.site v).pending = false →
          (retryEndM sch acc k ω').curSt.site v = (rollbackM sch acc k).site v := by
        intro v hc hpe
        have hc0 := hco v hc
        have hvQ : v ∉ (sch.retryCfg k).Q_tile := fun hv => by
          have h1 := hrQ v (hV.retry_sub_test k hv) (by
            rw [(hrk v).symm.trans hc0]; exact SiteKind.noConfusion)
          exact Bool.noConfusion ((hpe.symm.trans (hp v)).trans h1)
        rcases hkeep v hvQ with h | h
        · exact h
        · exact SiteKind.noConfusion (h.symm.trans hc)
      refine ⟨fun v hv => ?_, fun v hv hc hpe => ?_, fun k' hk' v hv hc hpe => ?_⟩
      · rcases hau v hv with h | h
        · exact (J.aux v h).imp (fun h' => (hp v).trans h') id
        · refine Or.inl ((hp v).trans ?_)
          have hvQ : v ∈ (sch.retryCfg k).Q_tile := by
            unfold TileConfig.preconvSet at h
            split_ifs at h <;> exact (Finset.mem_inter.mp h).1
          have hact := preconvSet_subset_active _ _ h
          exact hrQ v (hV.retry_sub_test k hvQ) (by rw [← hrk v]; exact (Finset.mem_filter.mp hact).2)
      · have h0 := hsame v hc hpe
        exact h0.trans (J.fresh v hv (hco v hc) ((hp v).symm.trans hpe))
      · have h0 := hsame v hc hpe
        exact (congrArg SiteData.a h0).trans (J.rep k' hk' v hv (hco v hc) ((hp v).symm.trans hpe))

/-- **Kinds and reports along the whole sweep.** -/
theorem repInv_sweepRunM {sch : SweepSchedule P H Ω s} (hV : SweepScheduleValid sch) {ω : Ω}
    {st0 : GlobalStageState H.L} {rep : Torus3D H.L → ℝ} (hS : SignOK sch ω st0 rep)
    (h0 : ∀ v, (st0.site v).kind = .auxiliary → (st0.site v).pending = true)
    (d : ∀ k, TileDecision sch k)
    (hal : ∀ j (hj : j < sch.order.length),
      AlarmFree sch ω (prefixAccM sch ω d st0 j) sch.order[j] (d sch.order[j])) :
    RepInv sch st0 rep sch.order (sweepRunM sch ω d st0) := by
  have h : ∀ j ≤ sch.order.length,
      RepInv sch st0 rep (sch.order.take j) (prefixAccM sch ω d st0 j) := by
    intro j
    induction j with
    | zero =>
      intro _
      rw [prefixAccM_zero, List.take_zero]
      exact ⟨fun v hv => Or.inl (h0 v hv), fun _ _ _ _ => rfl, fun k hk => absurd hk List.not_mem_nil⟩
    | succ j ih =>
      intro hj
      have hj' : j < sch.order.length := hj
      rw [prefixAccM_succ sch ω d st0 j hj', List.take_add_one, List.getElem?_eq_getElem hj',
        Option.toList_some]
      refine repInv_step hV hS (ih hj'.le) (fun hm => ?_) _ (hal j hj')
      obtain ⟨i, hi, hie⟩ := List.mem_take_iff_getElem.mp hm
      have := (List.Nodup.getElem_inj_iff hV.order_nodup).mp hie
      omega
  have h1 := h _ le_rfl
  rwa [List.take_length, prefixAccM_length] at h1

section End

variable {sch : SweepSchedule P H Ω s} (hV : SweepScheduleValid sch) {ω : Ω}
  {st0 : GlobalStageState H.L} {rep : Torus3D H.L → ℝ} (hS : SignOK sch ω st0 rep)
  (h0 : ∀ v, (st0.site v).kind = .auxiliary → (st0.site v).pending = true)
  (d : ∀ k, TileDecision sch k)
  (hal : ∀ j (hj : j < sch.order.length),
    AlarmFree sch ω (prefixAccM sch ω d st0 j) sch.order[j] (d sch.order[j]))

include hV hS h0 hal

/-- **(R5) after the sweep**: an active site which is not pending is coupled. -/
theorem sweepEndM_coupled (v : Torus3D H.L) (hv : v ∈ (sweepEndM sch ω d st0).activeSet)
    (hp : v ∉ (sweepEndM sch ω d st0).pendingSet) :
    ((sweepEndM sch ω d st0).site v).kind = .coupled := by
  have I := repInv_sweepRunM hV hS h0 d hal
  have hk : ((sweepEndM sch ω d st0).site v).kind = ((sweepRunM sch ω d st0).st.site v).kind :=
    markPending_kind _ _ v
  have hne := (Finset.mem_filter.mp hv).2
  cases hc : ((sweepEndM sch ω d st0).site v).kind with
  | coupled => rfl
  | terminal => exact absurd hc hne
  | auxiliary =>
    refine absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne, ?_⟩) hp
    have hka : ((sweepRunM sch ω d st0).st.site v).kind = .auxiliary := hk.symm.trans hc
    change ((markPending (sweepRunM sch ω d st0).st (sweepRunM sch ω d st0).guards).site v).pending = true
    unfold markPending
    dsimp only
    split_ifs with h
    · rfl
    · rcases I.aux v hka with h' | h'
      · exact h'
      · exact absurd ⟨h', by rw [hka]; exact SiteKind.noConfusion⟩ h

/-- **(R4) after the sweep**: a coupled site which is not pending carries `rep v`. -/
theorem sweepEndM_report (v : Torus3D H.L) (hc : ((sweepEndM sch ω d st0).site v).kind = .coupled)
    (hp : v ∉ (sweepEndM sch ω d st0).pendingSet) : ((sweepEndM sch ω d st0).site v).a = rep v := by
  have I := repInv_sweepRunM hV hS h0 d hal
  have hpf : ((sweepEndM sch ω d st0).site v).pending = false := by
    cases h : ((sweepEndM sch ω d st0).site v).pending
    · rfl
    · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        by rw [hc]; exact SiteKind.noConfusion, h⟩) hp
  have hsite : (sweepEndM sch ω d st0).site v = (sweepRunM sch ω d st0).st.site v := by
    change (markPending (sweepRunM sch ω d st0).st (sweepRunM sch ω d st0).guards).site v = _
    change ((markPending (sweepRunM sch ω d st0).st (sweepRunM sch ω d st0).guards).site v).pending =
      false at hpf
    unfold markPending at hpf ⊢
    dsimp only at hpf ⊢
    split_ifs at hpf ⊢ with h
    rfl
  obtain ⟨k, hk⟩ := hV.slots_cover v
  rw [hsite] at hc hpf ⊢
  exact I.rep k (hV.order_mem k) v hk hc hpf

end End

/-- (R5) passes through the reset. -/
theorem updateActiveR_coupled {L : ℕ} [NeZero L] (st : GlobalStageState L)
    (r rS : {i // i ∈ st.activeSet} → ℂ)
    (h : ∀ v ∈ st.activeSet, v ∉ st.pendingSet → (st.site v).kind = .coupled) :
    ∀ v ∈ (SweepReset.updateActiveR st r rS).activeSet,
      v ∉ (SweepReset.updateActiveR st r rS).pendingSet →
      ((SweepReset.updateActiveR st r rS).site v).kind = .coupled := h

/-- (R4) passes through the reset. -/
theorem updateActiveR_report {L : ℕ} [NeZero L] (st : GlobalStageState L)
    (r rS : {i // i ∈ st.activeSet} → ℂ) (rep : Torus3D L → ℝ)
    (h : ∀ v, (st.site v).kind = .coupled → v ∉ st.pendingSet → (st.site v).a = rep v) :
    ∀ v, ((SweepReset.updateActiveR st r rS).site v).kind = .coupled →
      v ∉ (SweepReset.updateActiveR st r rS).pendingSet →
      ((SweepReset.updateActiveR st r rS).site v).a = rep v := h

end

end Anderson3D.GapLoc
