import Anderson3D.GapAExec2
import Anderson3D.GapCCommit

/-!
# Part A, prestates: every auxiliary site is pending at a stage boundary

`AuxPending st`: every auxiliary site of `st` is pending. It is preserved by the mass-aware sweep
(`auxPending_sweepEndM`, for arbitrary decisions), by the first reset (`auxPending_execNextWith`)
and by the simultaneous commit (`auxPending_commit`). During a sweep from such a state, an
auxiliary site that is not pending is a recorded guard, i.e. it was converted by an accepted tile
of this sweep (`AuxGuarded`, `auxGuarded_prefixAccM`).
-/

namespace Anderson3D.GapA.Exec

open scoped BigOperators
open Anderson3D Anderson3D.StageState Anderson3D.OrdinaryTile Anderson3D.SweepReset
open AndersonTools

noncomputable section

variable {P : ScaleParams} {H : HorizonConfig P}

/-- Every auxiliary site is pending. -/
def AuxPending {L : ℕ} [NeZero L] (st : GlobalStageState L) : Prop :=
  ∀ i, (st.site i).kind = .auxiliary → (st.site i).pending = true

/-- Every auxiliary site is pending or a recorded guard. -/
def AuxGuarded {L : ℕ} [NeZero L] {nT : ℕ} (acc : SweepAcc L nT) : Prop :=
  ∀ i, (acc.st.site i).kind = .auxiliary → (acc.st.site i).pending = true ∨ i ∈ acc.guards

section Tile

variable {s l : ℕ}

/-- A tile step creates no auxiliary site. -/
theorem kind_aux_step (T : TileConfig P H s l) (A_pass : ℝ) (ω : TileOmega P H T)
    (st : TileExecState P H T) (v : Torus3D H.L)
    (h : ((stepTileExec T A_pass ω st).curSt.site v).kind = .auxiliary) :
    (st.curSt.site v).kind = .auxiliary := by
  revert h
  have hone : ∀ (x : Torus3D H.L) (sd : SiteData), sd.kind = (st.curSt.site x).kind →
      ((if v = x then sd else st.curSt.site v : SiteData).kind = .auxiliary →
        (st.curSt.site v).kind = .auxiliary) := by
    intro x sd hk h
    by_cases hv : v = x
    · subst hv; rw [ite_eq_left rfl] at h; exact hk ▸ h
    · rw [ite_eq_right hv] at h; exact h
  unfold stepTileExec
  by_cases hk : st.stepIdx < T.numSlots
  · simp only [hk, ↓reduceDIte]
    cases hstop : st.stopped
    · simp only [Bool.false_eq_true, ↓reduceIte]
      by_cases hrem : (omegaLehmer T ω ⟨st.stepIdx, hk⟩).val < st.remSlots.length
      · simp only [hrem, ↓reduceDIte]
        set x := st.remSlots[(omegaLehmer T ω ⟨st.stepIdx, hk⟩).val]'hrem with hx_def
        by_cases hterm : (st.curSt.site x).kind = .terminal
        · simp only [hterm, ↓reduceIte]; exact id
        · simp only [hterm, ↓reduceIte]
          by_cases haux : (st.curSt.site x).kind = .auxiliary ∨ T.allAux = true
          · simp only [haux, ↓reduceIte, advanceTileRecords_curSt']
            exact hone x _ rfl
          · simp only [haux, ↓reduceIte]
            by_cases hrev : T.isLate = true ∧ 1 ≤ s ∧ omegaNextFlip T ω x = true
            · simp only [hrev, and_self, ↓reduceIte]
              cases hab : (bfsCascade T.B_cap T.R0 (st.curSt.activeSet \ st.curSt.pendingSet) st.savedSign
                  (omegaFinalSign T st.savedSign ω) x).aborted
              · simp only [Bool.false_eq_true, ↓reduceIte, advanceTileRecords_curSt']
                by_cases hv : v ∈ (bfsCascade T.B_cap T.R0 (st.curSt.activeSet \ st.curSt.pendingSet)
                    st.savedSign (omegaFinalSign T st.savedSign ω) x).queried
                · simp only [hv, ↓reduceIte]; intro h; exact SiteKind.noConfusion h
                · simp only [hv, ↓reduceIte]; exact id
              · simp only [↓reduceIte]; exact id
            · simp only [hrev, ↓reduceIte, advanceTileRecords_curSt']
              exact hone x _ rfl
      · simp only [hrem, ↓reduceDIte]; exact id
    · simp only [↓reduceIte]; exact id
  · simp only [hk, ↓reduceDIte]; exact id

/-- An auxiliary site at the end of a free run was auxiliary at entry or converted by the tile. -/
theorem kind_aux_runTileFreeM (T : TileConfig P H s l) (st0 : GlobalStageState H.L)
    (mass0 : Torus3D H.L → ℝ) (σ₀ : Torus3D H.L → Bool) (A_pass : ℝ) (k : ℕ) (ω : TileOmega P H T)
    (v : Torus3D H.L)
    (h : ((runTileFreeM T st0 mass0 σ₀ A_pass k ω).curSt.site v).kind = .auxiliary) :
    (st0.site v).kind = .auxiliary ∨ v ∈ T.preconvSet st0 := by
  induction k with
  | zero =>
    by_cases hv : v ∈ T.preconvSet st0
    · exact Or.inr hv
    · left
      change (if v ∈ T.preconvSet st0 then preconvertSite (mass0 v * T.t) (st0.site v)
        else st0.site v : SiteData).kind = .auxiliary at h
      rwa [ite_eq_right hv] at h
  | succ k ih => exact ih (kind_aux_step T A_pass ω _ v h)

end Tile

section Sweep

variable {Ω : Type} {s : ℕ} (sch : SweepSchedule P H Ω s) (ω : Ω)

lemma markPending_of_mem {L : ℕ} [NeZero L] (st : GlobalStageState L) (S : Finset (Torus3D L))
    (v : Torus3D L) (hv : v ∈ S) (hk : (st.site v).kind ≠ .terminal) :
    ((markPending st S).site v).pending = true := by
  unfold markPending; dsimp only; rw [ite_eq_left ⟨hv, hk⟩]

lemma markPending_of_pending {L : ℕ} [NeZero L] (st : GlobalStageState L) (S : Finset (Torus3D L))
    (v : Torus3D L) (hp : (st.site v).pending = true) :
    ((markPending st S).site v).pending = true := by
  unfold markPending; dsimp only; split_ifs
  · rfl
  · exact hp

/-- **One tile step keeps every auxiliary site pending or guarded**, whatever the decision. -/
theorem auxGuarded_tileStepM (hval : SweepScheduleValid sch) (acc : SweepAccM H.L sch.nT)
    (hI : AuxGuarded acc.toSweepAcc) (k : Fin sch.nT) (d : TileDecision sch k) :
    AuxGuarded (tileStepM sch ω acc k d).toSweepAcc := by
  have hroll : ∀ i, ((rollbackM sch acc k).site i).kind = .auxiliary →
      ((rollbackM sch acc k).site i).pending = true ∨ i ∈ acc.guards := by
    intro i hi
    rw [rollbackM, markPending_kind] at hi
    exact (hI i hi).imp (markPending_of_pending _ _ _) id
  cases h : d.accept
  · cases hr : d.retry with
    | none => rw [tileStepM_none sch ω acc k d h hr]; exact hroll
    | some ω' =>
      rw [tileStepM_retry sch ω acc k d h ω' hr]
      intro i hi
      have hp := (kindPendOK_runTileFreeM (sch.retryCfg k) (rollbackM sch acc k) acc.mass
        (sch.signOf (rollbackM sch acc k)) sch.A_pass (sch.retryCfg k).numSlots ω' i).1
      change ((retryEndM sch acc k ω').curSt.site i).pending = true ∨ i ∈ acc.guards
      unfold retryEndM
      rw [hp]
      rcases kind_aux_runTileFreeM _ _ _ _ _ _ _ i hi with h1 | h1
      · exact hroll i h1
      · left
        have hact : i ∈ (rollbackM sch acc k).activeSet := preconvSet_subset_active _ _ h1
        have hQ : i ∈ (sch.retryCfg k).Q_tile := by
          unfold TileConfig.preconvSet at h1
          split_ifs at h1 <;> exact (Finset.mem_inter.mp h1).1
        have hk : (acc.st.site i).kind ≠ .terminal := by
          have := (Finset.mem_filter.mp hact).2
          rwa [rollbackM, markPending_kind] at this
        refine markPending_of_mem _ _ _ (Finset.mem_inter.mpr ⟨hval.retry_sub_test k hQ, ?_⟩) hk
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩
  · rw [tileStepM_accept sch ω acc k d h]
    intro i hi
    have hp := (kindPendOK_runTileFreeM (sch.cfg k) acc.st acc.mass (sch.signOf acc.st)
      sch.A_pass (sch.cfg k).numSlots (sch.seed k ω) i).1
    change ((mainEndM sch ω acc k).curSt.site i).pending = true ∨
      i ∈ acc.guards ∪ (sch.cfg k).preconvSet acc.st
    unfold mainEndM
    rw [hp]
    rcases kind_aux_runTileFreeM _ _ _ _ _ _ _ i hi with h1 | h1
    · exact (hI i h1).imp id (Finset.mem_union_left _)
    · exact Or.inr (Finset.mem_union_right _ h1)

/-- **At every tile entry of the sweep, a non-pending auxiliary site was converted in this
sweep**: it is one of the recorded guards. -/
theorem auxGuarded_prefixAccM (hval : SweepScheduleValid sch) (d : ∀ k, TileDecision sch k)
    (st0 : GlobalStageState H.L) (h0 : AuxPending st0) (j : ℕ) (hj : j ≤ sch.order.length) :
    AuxGuarded (prefixAccM sch ω d st0 j).toSweepAcc := by
  induction j with
  | zero => rw [prefixAccM_zero]; exact fun i hi => Or.inl (h0 i hi)
  | succ j ih =>
    rw [prefixAccM_succ sch ω d st0 j hj]
    exact auxGuarded_tileStepM sch ω hval _ (ih (Nat.le_of_succ_le hj)) _ _

/-- **The sweep preserves `AuxPending`**: the surviving guards are promoted at the sweep end. -/
theorem auxPending_sweepEndM (hval : SweepScheduleValid sch) (d : ∀ k, TileDecision sch k)
    (st0 : GlobalStageState H.L) (h0 : AuxPending st0) : AuxPending (sweepEndM sch ω d st0) := by
  have hrun := auxGuarded_prefixAccM sch ω hval d st0 h0 _ le_rfl
  rw [prefixAccM_length] at hrun
  intro i hi
  change ((markPending (sweepRunM sch ω d st0).st (sweepRunM sch ω d st0).guards).site i).kind
    = .auxiliary at hi
  change ((markPending (sweepRunM sch ω d st0).st (sweepRunM sch ω d st0).guards).site i).pending
    = true
  rw [markPending_kind] at hi
  rcases hrun i hi with h | h
  · exact markPending_of_pending _ _ _ h
  · exact markPending_of_mem _ _ _ h (by rw [hi]; decide)

end Sweep

/-! ## Reset and commit -/

/-- A reset changes only the active variables. -/
theorem auxPending_updateActiveR {L : ℕ} [NeZero L] (st : GlobalStageState L)
    (rNew rS : {i // i ∈ st.activeSet} → ℂ) (h : AuxPending st) :
    AuxPending (updateActiveR st rNew rS) := fun i hi => h i hi

/-- The simultaneous commit installs terminals and only adds pending flags at survivors. -/
theorem auxPending_commit {L : ℕ} [NeZero L] (st : GlobalStageState L) (σ : ℝ)
    (η : Torus3D L → Bool) (V F : Finset (Torus3D L)) (h : AuxPending st) :
    AuxPending (StageTrans.applySimultaneousCommit st σ η V F) := by
  intro i
  unfold StageTrans.applySimultaneousCommit
  dsimp only
  split_ifs
  · intro hi; exact absurd hi (by decide)
  · intro _; rfl
  · exact h i

section Exec

open Multiscale

variable {PrivCoord : Type} {PrivVal : PrivCoord → Type} (D : ExecDataM P H PrivCoord PrivVal)
  (ω : FullOmega H.L H.m PrivCoord PrivVal) (s : Fin H.m) (st_in : ℝ → GlobalStageState H.L)

/-- **Sweep and first reset preserve `AuxPending`** in the executed run. -/
theorem auxPending_execNextWith (hval : SweepScheduleValid (D.sched s))
    (rS : ℝ → Torus3D H.L → ℂ) (E : ℝ) (h : AuxPending (st_in E)) :
    AuxPending (execNextWith D ω s st_in rS E) :=
  auxPending_updateActiveR _ _ _ (auxPending_sweepEndM _ ω hval _ _ h)

end Exec

/-- A state with no auxiliary site (in particular the stage-0 start) satisfies `AuxPending`. -/
theorem auxPending_of_no_aux {L : ℕ} [NeZero L] (st : GlobalStageState L)
    (h : ∀ i, (st.site i).kind ≠ .auxiliary) : AuxPending st := fun i hi => absurd hi (h i)

end

end Anderson3D.GapA.Exec
