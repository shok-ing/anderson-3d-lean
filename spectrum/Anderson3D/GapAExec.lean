import Anderson3D.ReplayDAG
import Anderson3D.OrdinaryTileTrial

/-!
# Part A: the concrete `N_c`-colour ordinary sweep on `GlobalStageState` (execution layer)



The sweep at stage `s → s + 1` runs, tile by tile in a fixed (colour-major) order, the existing
single-tile algorithm `OrdinaryTile.buildOrdinaryTileOutcome` on the *current* global state:

* success: the tile's post-trial sites are installed and its provisional guards
  (`preconvSet`) are recorded;
* failure (spatial alarm or numerical failure): exact rollback (sites untouched), every surviving
  active site of `Q_test` is marked hard pending (failure enlargement), and the tile is retried on
  the rollback state with an all-auxiliary configuration and the lexicographically first
  successful auxiliary seed (`SweepCommit.firstAdmissibleAuxSeed`); if no seed exists or the retry
  fails, the rollback state is kept and the tile is recorded in `retryFailed`.

At the sweep end the surviving provisional guards are promoted to pending and the clock advances
to `t_{s+1}`; then the first reset updates `r` on the active set (`SweepReset.updateActiveR`).

Structural theorems: energy label/`t0` preservation, stage and clock increments, cut
monotonicity, and the pending / installation provenance in the raw shape required by Part C
(`SweepGuardProvenance`, `SweepPendingProvenance`, `SweepInstallProvenance`).
-/

namespace Anderson3D.GapA.Exec

open scoped BigOperators
open Anderson3D Anderson3D.StageState Anderson3D.OrdinaryTile Anderson3D.SweepReset
open AndersonTools

noncomputable section

variable {P : ScaleParams} {H : HorizonConfig P}

/-! ## 1. Single-tile structural facts on `runTilePrefix` -/

section TileFacts

variable {s l : ℕ}

/-- Installation witness at `v` for a tile run: the tile is late, ordinary (not all-auxiliary),
`s ≥ 1`, and some root `x` with a true next flip lies within `L∞`-distance `(B + 1) R_0` of `v`. -/
def InstallWit (T : TileConfig P H s l) (ω : TileOmega P H T) (v : Torus3D H.L) : Prop :=
  T.isLate = true ∧ 1 ≤ s ∧ T.allAux = false ∧
    ∃ x, omegaNextFlip T ω x = true ∧ ResetGeom.torusLinfDist H.L x v ≤ (T.B_cap + 1) * T.R0

/-- Site-map relation preserved by every tile step: pending flags are untouched, terminal sites
stay terminal, and a new terminal carries an installation witness. -/
def KindPendOK (T : TileConfig P H s l) (ω : TileOmega P H T)
    (old new : Torus3D H.L → SiteData) : Prop :=
  ∀ v, (new v).pending = (old v).pending ∧
    ((old v).kind = .terminal → (new v).kind = .terminal) ∧
    ((new v).kind = .terminal → (old v).kind = .terminal ∨ InstallWit T ω v)

lemma KindPendOK.refl (T : TileConfig P H s l) (ω : TileOmega P H T) (f : Torus3D H.L → SiteData) :
    KindPendOK T ω f f := fun _ => ⟨rfl, id, Or.inl⟩

lemma KindPendOK.trans {T : TileConfig P H s l} {ω : TileOmega P H T}
    {f g h : Torus3D H.L → SiteData} (h1 : KindPendOK T ω f g) (h2 : KindPendOK T ω g h) :
    KindPendOK T ω f h := fun v =>
  ⟨(h2 v).1.trans (h1 v).1, fun hf => (h2 v).2.1 ((h1 v).2.1 hf), fun hh =>
    ((h2 v).2.2 hh).elim (fun hg => (h1 v).2.2 hg) Or.inr⟩

lemma advanceTileRecords_curSt' (T : TileConfig P H s l) (A_pass : ℝ) (st preNext : TileExecState P H T)
    (V_del : Finset (PortIdx T)) (isFar : Torus3D H.L → Torus3D H.L → Bool) :
    (advanceTileRecords T A_pass st preNext V_del isFar).curSt = preNext.curSt := rfl

lemma preconvertSite_pending (t : ℝ) (sd : SiteData) : (preconvertSite t sd).pending = sd.pending := by
  unfold preconvertSite; split_ifs <;> rfl

lemma preconvertSite_kind_terminal_iff (t : ℝ) (sd : SiteData) :
    (preconvertSite t sd).kind = .terminal ↔ sd.kind = .terminal := by
  unfold preconvertSite; split_ifs with h
  · simp [h]
  · exact Iff.rfl

lemma kindPendOK_preconvert (T : TileConfig P H s l) (ω : TileOmega P H T)
    (st : GlobalStageState H.L) (S : Finset (Torus3D H.L)) :
    KindPendOK T ω st.site (preconvertState st S).site := by
  intro v
  have hsite : (preconvertState st S).site v =
      if v ∈ S then preconvertSite st.t (st.site v) else st.site v := rfl
  rw [hsite]
  by_cases hv : v ∈ S
  · simp only [hv, ↓reduceIte]
    exact ⟨preconvertSite_pending _ _, (preconvertSite_kind_terminal_iff _ _).2,
      fun h => Or.inl ((preconvertSite_kind_terminal_iff _ _).1 h)⟩
  · simp only [hv, ↓reduceIte]; exact ⟨trivial, id, Or.inl⟩

/-- Updating one site with data of the same kind and pending flag. -/
lemma kindPendOK_single (T : TileConfig P H s l) (ω : TileOmega P H T)
    (f : Torus3D H.L → SiteData) (x : Torus3D H.L) (sd : SiteData)
    (hp : sd.pending = (f x).pending) (hk : sd.kind = (f x).kind) :
    KindPendOK T ω f (fun i => if i = x then sd else f i) := by
  intro v
  by_cases hv : v = x
  · subst hv; simp only [↓reduceIte, hp, hk]; exact ⟨trivial, id, Or.inl⟩
  · simp only [hv, ↓reduceIte]; exact ⟨trivial, id, Or.inl⟩

/-- **One tile step preserves `KindPendOK`.** -/
theorem kindPendOK_step (T : TileConfig P H s l) (A_pass : ℝ) (ω : TileOmega P H T)
    (st : TileExecState P H T) :
    KindPendOK T ω st.curSt.site (stepTileExec T A_pass ω st).curSt.site := by
  unfold stepTileExec
  by_cases hk : st.stepIdx < T.numSlots
  · simp only [hk, ↓reduceDIte]
    cases hstop : st.stopped
    · simp only [Bool.false_eq_true, ↓reduceIte]
      by_cases hrem : (omegaLehmer T ω ⟨st.stepIdx, hk⟩).val < st.remSlots.length
      · simp only [hrem, ↓reduceDIte]
        set x := st.remSlots[(omegaLehmer T ω ⟨st.stepIdx, hk⟩).val]'hrem with hx_def
        by_cases hterm : (st.curSt.site x).kind = .terminal
        · simp only [hterm, ↓reduceIte]; exact KindPendOK.refl _ _ _
        · simp only [hterm, ↓reduceIte]
          by_cases haux : (st.curSt.site x).kind = .auxiliary ∨ T.allAux = true
          · simp only [haux, ↓reduceIte, advanceTileRecords_curSt']
            exact kindPendOK_single T ω _ x _ rfl rfl
          · simp only [haux, ↓reduceIte]
            by_cases hrev : T.isLate = true ∧ 1 ≤ s ∧ omegaNextFlip T ω x = true
            · simp only [hrev, and_self, ↓reduceIte]
              cases hab : (bfsCascade T.B_cap T.R0 (st.curSt.activeSet \ st.curSt.pendingSet) st.savedSign
                  (omegaFinalSign T st.savedSign ω) x).aborted
              · simp only [Bool.false_eq_true, ↓reduceIte, advanceTileRecords_curSt']
                intro v
                by_cases hv : v ∈ (bfsCascade T.B_cap T.R0 (st.curSt.activeSet \ st.curSt.pendingSet)
                    st.savedSign (omegaFinalSign T st.savedSign ω) x).queried
                · simp only [hv, ↓reduceIte]
                  refine ⟨by simp, by simp, fun _ => Or.inr ⟨hrev.1, hrev.2.1, ?_, x, hrev.2.2, ?_⟩⟩
                  · cases h : T.allAux
                    · rfl
                    · exact absurd (Or.inr h) haux
                  · exact (bfsCascade_invariants T.B_cap T.R0 (by have := T.hB_ge; omega) _ _ _ x).2.1 v hv
                · simp only [hv, ↓reduceIte]; exact ⟨trivial, id, Or.inl⟩
              · simp only [↓reduceIte]; exact KindPendOK.refl _ _ _
            · simp only [hrev, ↓reduceIte, advanceTileRecords_curSt']
              exact kindPendOK_single T ω _ x _ rfl rfl
      · simp only [hrem, ↓reduceDIte]; exact KindPendOK.refl _ _ _
    · simp only [↓reduceIte]; exact KindPendOK.refl _ _ _
  · simp only [hk, ↓reduceDIte]; exact KindPendOK.refl _ _ _

/-- **A whole tile prefix preserves `KindPendOK` relative to the entering state.** -/
theorem kindPendOK_runTilePrefix (T : TileConfig P H s l) (st0 : GlobalStageState H.L)
    (initSign : Torus3D H.L → Bool) (A_pass : ℝ) (k : ℕ) (ω : TileOmega P H T) :
    KindPendOK T ω st0.site (runTilePrefix T st0 initSign A_pass k ω).curSt.site := by
  induction k with
  | zero => exact kindPendOK_preconvert T ω st0 _
  | succ k ih => exact ih.trans (kindPendOK_step T A_pass ω _)

/-- Post-site relation of the packaged single-tile outcome. -/
theorem kindPendOK_outcome (T : TileConfig P H s l) (st0 : GlobalStageState H.L)
    (initSign : Torus3D H.L → Bool) (A_pass : ℝ) (ω : TileOmega P H T) :
    KindPendOK T ω st0.site (buildOrdinaryTileOutcome T st0 initSign A_pass ω).postSite := by
  unfold buildOrdinaryTileOutcome
  dsimp only
  split_ifs
  · exact KindPendOK.refl _ _ _
  · exact kindPendOK_runTilePrefix T st0 initSign A_pass _ ω

/-- An all-auxiliary tile never installs a terminal. -/
lemma not_installWit_of_allAux (T : TileConfig P H s l) (hall : T.allAux = true)
    (ω : TileOmega P H T) (v : Torus3D H.L) : ¬ InstallWit T ω v := by
  rintro ⟨_, _, h, _⟩; rw [hall] at h; exact Bool.noConfusion h

end TileFacts

/-! ## 2. Global sweep: schedule, tile step with rollback / enlargement / retry, guard promotion -/

section Sweep

/-- Set the pending flag on every surviving (non-terminal) site of `S` (failure enlargement /
promotion of surviving provisional guards). -/
def markPending {L : ℕ} [NeZero L] (st : GlobalStageState L) (S : Finset (Torus3D L)) :
    GlobalStageState L :=
  { st with site := fun i =>
      if i ∈ S ∧ (st.site i).kind ≠ .terminal then { st.site i with pending := true } else st.site i }

lemma markPending_kind {L : ℕ} [NeZero L] (st : GlobalStageState L) (S : Finset (Torus3D L))
    (v : Torus3D L) : ((markPending st S).site v).kind = (st.site v).kind := by
  unfold markPending; dsimp only; split_ifs <;> rfl

lemma markPending_pending {L : ℕ} [NeZero L] (st : GlobalStageState L) (S : Finset (Torus3D L))
    (v : Torus3D L) (h : ((markPending st S).site v).pending = true) :
    v ∈ S ∨ (st.site v).pending = true := by
  unfold markPending at h; dsimp only at h; split_ifs at h with h'
  · exact Or.inl h'.1
  · exact Or.inr h

lemma markPending_terminal {L : ℕ} [NeZero L] (st : GlobalStageState L) (S : Finset (Torus3D L))
    (v : Torus3D L) (h : (st.site v).kind = .terminal) : (markPending st S).site v = st.site v := by
  unfold markPending; dsimp only; split_ifs with h'
  · exact absurd h h'.2
  · rfl

/-- Stage-`s` sweep schedule: tiles (with colours), their ordinary and all-auxiliary retry
configurations, the processing order (colour-major; same-colour order arbitrary), the passive
threshold, the tile seeds read from the global sample `ω : Ω`, and the saved-sign rule. -/
structure SweepSchedule (P : ScaleParams) (H : HorizonConfig P) (Ω : Type) (s : ℕ) where
  nT : ℕ
  color : Fin nT → Fin P.Nc
  cfg : (k : Fin nT) → TileConfig P H s (color k).val
  retryCfg : (k : Fin nT) → TileConfig P H s (color k).val
  hmain_ord : ∀ k, (cfg k).allAux = false
  hretry_aux : ∀ k, (retryCfg k).allAux = true
  order : List (Fin nT)
  A_pass : ℝ
  seed : (k : Fin nT) → Ω → TileOmega P H (cfg k)
  signOf : GlobalStageState H.L → Torus3D H.L → Bool

/-- Sweep accumulator: current global state, recorded provisional guards, hard-pending births,
tiles whose first trial failed, and tiles whose all-auxiliary retry was unavailable or failed. -/
structure SweepAcc (L : ℕ) [NeZero L] (nT : ℕ) where
  st : GlobalStageState L
  guards : Finset (Torus3D L)
  births : Finset (Torus3D L)
  failed : Finset (Fin nT)
  retryFailed : Finset (Fin nT)

/-- Initial accumulator. -/
def SweepAcc.init {L : ℕ} [NeZero L] (nT : ℕ) (st : GlobalStageState L) : SweepAcc L nT :=
  ⟨st, ∅, ∅, ∅, ∅⟩

open Classical in
/-- Lexicographically first successful all-auxiliary seed on the rollback state
(`SweepCommit.firstAdmissibleAuxSeed`); `none` if none exists. -/
def retrySeed {s l : ℕ} (T : TileConfig P H s l) (st : GlobalStageState H.L)
    (initSign : Torus3D H.L → Bool) (A_pass : ℝ) : Option (TileOmega P H T) :=
  if hex : ∃ sd : Lex ((k : Fin T.numSlots) → Fin (2 * (T.numSlots - k.val))),
      auxSeedToTileOmega T (ofLex sd) ∉ tileNumFailEvent T st initSign A_pass then
    some (auxSeedToTileOmega T (ofLex (SweepCommit.firstAdmissibleAuxSeed _ hex)))
  else none

/-- One tile of the sweep, on the current global state. -/
def tileStep {Ω : Type} {s : ℕ} (sch : SweepSchedule P H Ω s) (ω : Ω)
    (acc : SweepAcc H.L sch.nT) (k : Fin sch.nT) : SweepAcc H.L sch.nT :=
  let out := buildOrdinaryTileOutcome (sch.cfg k) acc.st (sch.signOf acc.st) sch.A_pass (sch.seed k ω)
  if out.failed then
    let stRb := markPending acc.st out.hardPendingAdded
    let births' := acc.births ∪ out.hardPendingAdded
    match retrySeed (sch.retryCfg k) stRb (sch.signOf stRb) sch.A_pass with
    | some ω' =>
      let out' := buildOrdinaryTileOutcome (sch.retryCfg k) stRb (sch.signOf stRb) sch.A_pass ω'
      if out'.failed then ⟨stRb, acc.guards, births', insert k acc.failed, insert k acc.retryFailed⟩
      else ⟨{ stRb with site := out'.postSite }, acc.guards, births', insert k acc.failed, acc.retryFailed⟩
    | none => ⟨stRb, acc.guards, births', insert k acc.failed, insert k acc.retryFailed⟩
  else
    ⟨{ acc.st with site := out.postSite }, acc.guards ∪ out.provisionalGuards, acc.births,
      acc.failed, acc.retryFailed⟩

/-- Run all tiles of the schedule in order. -/
def sweepRun {Ω : Type} {s : ℕ} (sch : SweepSchedule P H Ω s) (ω : Ω) (st : GlobalStageState H.L) :
    SweepAcc H.L sch.nT :=
  sch.order.foldl (tileStep sch ω) (SweepAcc.init sch.nT st)

/-- **Post-sweep, pre-reset state**: promote surviving provisional guards to pending and advance
the clock to `t_{s+1}`. -/
def sweepEnd {Ω : Type} {s : ℕ} (sch : SweepSchedule P H Ω s) (ω : Ω) (st : GlobalStageState H.L) :
    GlobalStageState H.L :=
  { markPending (sweepRun sch ω st).st (sweepRun sch ω st).guards with
    stage := s + 1, t := H.clock (s + 1) }

/-! ### Structural facts -/

/-- Same energy label, `t0`, `t` and stage. -/
def SameMeta {L : ℕ} [NeZero L] (a b : GlobalStageState L) : Prop :=
  a.E = b.E ∧ a.t0 = b.t0 ∧ a.t = b.t ∧ a.stage = b.stage

lemma outcome_hard_sub {s l : ℕ} (T : TileConfig P H s l) (st0 : GlobalStageState H.L)
    (initSign : Torus3D H.L → Bool) (A_pass : ℝ) (ω : TileOmega P H T) :
    (buildOrdinaryTileOutcome T st0 initSign A_pass ω).hardPendingAdded ⊆ T.Q_test := by
  unfold buildOrdinaryTileOutcome; dsimp only; split_ifs
  · exact Finset.inter_subset_left
  · exact Finset.empty_subset _

lemma outcome_guards_sub {s l : ℕ} (T : TileConfig P H s l) (st0 : GlobalStageState H.L)
    (initSign : Torus3D H.L → Bool) (A_pass : ℝ) (ω : TileOmega P H T) :
    (buildOrdinaryTileOutcome T st0 initSign A_pass ω).provisionalGuards ⊆ T.preconvSet st0 := by
  unfold buildOrdinaryTileOutcome; dsimp only; split_ifs
  · exact Finset.empty_subset _
  · exact le_rfl

/-- Case analysis of one tile step. -/
theorem tileStep_cases {Ω : Type} {s : ℕ} (sch : SweepSchedule P H Ω s) (ω : Ω)
    (acc : SweepAcc H.L sch.nT) (k : Fin sch.nT) :
    let out := buildOrdinaryTileOutcome (sch.cfg k) acc.st (sch.signOf acc.st) sch.A_pass (sch.seed k ω)
    let res := tileStep sch ω acc k
    SameMeta res.st acc.st ∧ acc.births ⊆ res.births ∧ acc.failed ⊆ res.failed ∧
    ((out.failed = false ∧ res.st.site = out.postSite ∧
        res.guards = acc.guards ∪ out.provisionalGuards ∧ res.births = acc.births) ∨
     (out.failed = true ∧ res.guards = acc.guards ∧
        res.births = acc.births ∪ out.hardPendingAdded ∧ k ∈ res.failed ∧
        ∃ ω' : TileOmega P H (sch.retryCfg k),
          KindPendOK (sch.retryCfg k) ω' (markPending acc.st out.hardPendingAdded).site res.st.site)) := by
  intro out res
  have hres : res = tileStep sch ω acc k := rfl
  unfold tileStep at hres
  dsimp only at hres
  clear_value res
  by_cases hf : out.failed = true
  · simp only [out] at hf
    simp only [hf, ↓reduceIte] at hres
    cases hr : retrySeed (sch.retryCfg k) (markPending acc.st (buildOrdinaryTileOutcome (sch.cfg k) acc.st
        (sch.signOf acc.st) sch.A_pass (sch.seed k ω)).hardPendingAdded)
        (sch.signOf (markPending acc.st (buildOrdinaryTileOutcome (sch.cfg k) acc.st
        (sch.signOf acc.st) sch.A_pass (sch.seed k ω)).hardPendingAdded)) sch.A_pass with
    | none =>
      rw [hr] at hres; dsimp only at hres; subst hres
      refine ⟨⟨rfl, rfl, rfl, rfl⟩, Finset.subset_union_left, Finset.subset_insert _ _, Or.inr
        ⟨hf, rfl, rfl, Finset.mem_insert_self _ _, ?_⟩⟩
      exact ⟨auxSeedToTileOmega _ (fun j => ⟨0, by have := j.isLt; omega⟩), KindPendOK.refl _ _ _⟩
    | some ω' =>
      rw [hr] at hres; dsimp only at hres
      split_ifs at hres with hf'
      · subst hres
        exact ⟨⟨rfl, rfl, rfl, rfl⟩, Finset.subset_union_left, Finset.subset_insert _ _, Or.inr
          ⟨hf, rfl, rfl, Finset.mem_insert_self _ _, ω', KindPendOK.refl _ _ _⟩⟩
      · subst hres
        exact ⟨⟨rfl, rfl, rfl, rfl⟩, Finset.subset_union_left, Finset.subset_insert _ _, Or.inr
          ⟨hf, rfl, rfl, Finset.mem_insert_self _ _, ω', kindPendOK_outcome _ _ _ _ ω'⟩⟩
  · have hf0 : out.failed = false := by simpa using hf
    simp only [out] at hf0
    simp only [hf0, Bool.false_eq_true, ↓reduceIte] at hres
    subst hres
    exact ⟨⟨rfl, rfl, rfl, rfl⟩, le_rfl, le_rfl, Or.inl ⟨hf0, rfl, rfl, rfl⟩⟩

lemma linf_self (x : Torus3D H.L) : ResetGeom.torusLinfDist H.L x x = 0 := by
  simp [StageState.torusLinfDist_reset_eq_sweep, SweepCommit.torusLinfDist_self]

/-- Sweep invariant relative to the entering state `st0` (guard radius `R`). -/
structure AccInv {Ω : Type} {s : ℕ} (sch : SweepSchedule P H Ω s) (ω : Ω)
    (st0 : GlobalStageState H.L) (R : ℕ) (acc : SweepAcc H.L sch.nT) : Prop where
  same : SameMeta acc.st st0
  term_keep : ∀ v, (st0.site v).kind = .terminal → (acc.st.site v).kind = .terminal
  term_new : ∀ v, (acc.st.site v).kind = .terminal →
    (st0.site v).kind = .terminal ∨ ∃ k, InstallWit (sch.cfg k) (sch.seed k ω) v
  pend : ∀ v, (acc.st.site v).pending = true → (st0.site v).pending = true ∨ v ∈ acc.births
  births_sub : ∀ v ∈ acc.births, ∃ k ∈ acc.failed, v ∈ (sch.cfg k).Q_test
  guards : ∀ x ∈ acc.guards, ∃ p, (p ∈ st0.pendingSet ∨ p ∈ acc.births) ∧
    ResetGeom.torusLinfDist H.L x p ≤ R

lemma accInv_init {Ω : Type} {s : ℕ} (sch : SweepSchedule P H Ω s) (ω : Ω)
    (st0 : GlobalStageState H.L) (R : ℕ) : AccInv sch ω st0 R (SweepAcc.init sch.nT st0) where
  same := ⟨rfl, rfl, rfl, rfl⟩
  term_keep := fun _ h => h
  term_new := fun _ h => Or.inl h
  pend := fun _ h => Or.inl h
  births_sub := fun _ h => absurd h (Finset.notMem_empty _)
  guards := fun _ h => absurd h (Finset.notMem_empty _)

/-- A site pending at an intermediate state is pending at entry or a hard-pending birth. -/
lemma AccInv.mem_pendingSet {Ω : Type} {s : ℕ} {sch : SweepSchedule P H Ω s} {ω : Ω}
    {st0 : GlobalStageState H.L} {R : ℕ} {acc : SweepAcc H.L sch.nT}
    (hI : AccInv sch ω st0 R acc) {p : Torus3D H.L} (hp : p ∈ acc.st.pendingSet) :
    p ∈ st0.pendingSet ∨ p ∈ acc.births := by
  simp only [GlobalStageState.pendingSet, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
  rcases hI.pend p hp.2 with h | h
  · exact Or.inl ⟨fun ht => hp.1 (hI.term_keep p ht), h⟩
  · exact Or.inr h

/-- **One tile step preserves the sweep invariant.** -/
theorem accInv_tileStep {Ω : Type} {s : ℕ} (sch : SweepSchedule P H Ω s) (ω : Ω)
    (st0 : GlobalStageState H.L) (R : ℕ)
    (hR : ∀ k, 10 * (sch.cfg k).B_cap * (sch.cfg k).R0 ≤ R)
    (acc : SweepAcc H.L sch.nT) (hI : AccInv sch ω st0 R acc) (k : Fin sch.nT) :
    AccInv sch ω st0 R (tileStep sch ω acc k) := by
  obtain ⟨hmeta, hbirths, hfailed, hcase⟩ := tileStep_cases sch ω acc k
  set out := buildOrdinaryTileOutcome (sch.cfg k) acc.st (sch.signOf acc.st) sch.A_pass (sch.seed k ω)
    with hout
  set res := tileStep sch ω acc k with hres
  have hmeta' : SameMeta res.st st0 :=
    ⟨hmeta.1.trans hI.same.1, hmeta.2.1.trans hI.same.2.1, hmeta.2.2.1.trans hI.same.2.2.1,
      hmeta.2.2.2.trans hI.same.2.2.2⟩
  have hbsub : ∀ v ∈ acc.births, ∃ k' ∈ res.failed, v ∈ (sch.cfg k').Q_test := fun v hv => by
    obtain ⟨k', hk', hq⟩ := hI.births_sub v hv; exact ⟨k', hfailed hk', hq⟩
  have hgold : ∀ x ∈ acc.guards, ∃ p, (p ∈ st0.pendingSet ∨ p ∈ res.births) ∧
      ResetGeom.torusLinfDist H.L x p ≤ R := fun x hx => by
    obtain ⟨p, hp, hd⟩ := hI.guards x hx
    exact ⟨p, hp.imp_right (fun h => hbirths h), hd⟩
  rcases hcase with ⟨_hf, hsite, hguards, hbirth_eq⟩ | ⟨_hf, hguards, hbirth_eq, hkmem, ω', hKP⟩
  · have hKP : KindPendOK (sch.cfg k) (sch.seed k ω) acc.st.site res.st.site := by
      rw [hsite]; exact kindPendOK_outcome _ _ _ _ _
    refine ⟨hmeta', fun v hv => (hKP v).2.1 (hI.term_keep v hv), fun v hv => ?_, fun v hv => ?_,
      fun v hv => ?_, fun x hx => ?_⟩
    · rcases (hKP v).2.2 hv with h | h
      · exact hI.term_new v h
      · exact Or.inr ⟨k, h⟩
    · rw [(hKP v).1] at hv; rw [hbirth_eq]; exact hI.pend v hv
    · rw [hbirth_eq] at hv; exact hbsub v hv
    · rw [hguards] at hx
      rcases Finset.mem_union.mp hx with hx | hx
      · exact hgold x hx
      · have hx' := outcome_guards_sub _ _ _ _ _ hx
        unfold TileConfig.preconvSet at hx'
        rw [sch.hmain_ord k] at hx'
        simp only [Bool.false_eq_true, ↓reduceIte] at hx'
        rcases Finset.mem_union.mp (Finset.mem_inter.mp hx').2 with hp | hg
        · refine ⟨x, ?_, by rw [linf_self]; exact Nat.zero_le _⟩
          rw [hbirth_eq]; exact hI.mem_pendingSet hp
        · unfold TileConfig.guardSet at hg
          obtain ⟨p, hp, hd⟩ := (Finset.mem_filter.mp hg).2
          refine ⟨p, ?_, hd.trans (hR k)⟩
          rw [hbirth_eq]; exact hI.mem_pendingSet hp
  · refine ⟨hmeta', fun v hv => ?_, fun v hv => ?_, fun v hv => ?_, fun v hv => ?_, fun x hx => ?_⟩
    · exact (hKP v).2.1 (by rw [markPending_kind]; exact hI.term_keep v hv)
    · rcases (hKP v).2.2 hv with h | h
      · rw [markPending_kind] at h; exact hI.term_new v h
      · exact absurd h (not_installWit_of_allAux _ (sch.hretry_aux k) ω' v)
    · rw [(hKP v).1] at hv
      replace hv := markPending_pending _ _ v hv
      rw [hbirth_eq]
      rcases hv with h | h
      · exact Or.inr (Finset.mem_union_right _ h)
      · exact (hI.pend v h).imp_right (fun h' => Finset.mem_union_left _ h')
    · rw [hbirth_eq] at hv
      rcases Finset.mem_union.mp hv with h | h
      · exact hbsub v h
      · exact ⟨k, hkmem, outcome_hard_sub _ _ _ _ _ h⟩
    · rw [hguards] at hx; exact hgold x hx

/-- **The whole sweep preserves the invariant.** -/
theorem accInv_sweepRun {Ω : Type} {s : ℕ} (sch : SweepSchedule P H Ω s) (ω : Ω)
    (st0 : GlobalStageState H.L) (R : ℕ)
    (hR : ∀ k, 10 * (sch.cfg k).B_cap * (sch.cfg k).R0 ≤ R) :
    AccInv sch ω st0 R (sweepRun sch ω st0) := by
  unfold sweepRun
  suffices h : ∀ (l : List (Fin sch.nT)) (acc : SweepAcc H.L sch.nT), AccInv sch ω st0 R acc →
      AccInv sch ω st0 R (l.foldl (tileStep sch ω) acc) from h _ _ (accInv_init sch ω st0 R)
  intro l
  induction l with
  | nil => intro acc h; exact h
  | cons k l ih => intro acc h; exact ih _ (accInv_tileStep sch ω st0 R hR acc h k)

/-! ### Post-sweep state: structural theorems and provenance -/

/-- The failed-tile record grows only by the current tile, and only when its trial failed. -/
theorem tileStep_failed {Ω : Type} {s : ℕ} (sch : SweepSchedule P H Ω s) (ω : Ω)
    (acc : SweepAcc H.L sch.nT) (k k' : Fin sch.nT) (hk' : k' ∈ (tileStep sch ω acc k).failed) :
    k' ∈ acc.failed ∨ (k' = k ∧
      (buildOrdinaryTileOutcome (sch.cfg k) acc.st (sch.signOf acc.st) sch.A_pass (sch.seed k ω)).failed = true) := by
  unfold tileStep at hk'
  dsimp only at hk'
  by_cases hf : (buildOrdinaryTileOutcome (sch.cfg k) acc.st (sch.signOf acc.st) sch.A_pass (sch.seed k ω)).failed = true
  · simp only [hf, ↓reduceIte] at hk'
    have hins : k' ∈ insert k acc.failed := by
      split at hk'
      · split_ifs at hk' <;> exact hk'
      · exact hk'
    rcases Finset.mem_insert.mp hins with h | h
    · exact Or.inr ⟨h, hf⟩
    · exact Or.inl h
  · have hf0 : (buildOrdinaryTileOutcome (sch.cfg k) acc.st (sch.signOf acc.st) sch.A_pass (sch.seed k ω)).failed = false := by
      simpa using hf
    simp only [hf0, Bool.false_eq_true, ↓reduceIte] at hk'
    exact Or.inl hk'

/-- Accumulator before the `j`-th tile of the processing order. -/
def prefixAcc {Ω : Type} {s : ℕ} (sch : SweepSchedule P H Ω s) (ω : Ω) (st0 : GlobalStageState H.L)
    (j : ℕ) : SweepAcc H.L sch.nT :=
  (sch.order.take j).foldl (tileStep sch ω) (SweepAcc.init sch.nT st0)

lemma foldl_failed {Ω : Type} {s : ℕ} (sch : SweepSchedule P H Ω s) (ω : Ω) (k : Fin sch.nT) :
    ∀ (l : List (Fin sch.nT)) (acc : SweepAcc H.L sch.nT), k ∈ (l.foldl (tileStep sch ω) acc).failed →
      k ∈ acc.failed ∨ ∃ j, ∃ hj : j < l.length, l[j] = k ∧
        (buildOrdinaryTileOutcome (sch.cfg k) ((l.take j).foldl (tileStep sch ω) acc).st
          (sch.signOf ((l.take j).foldl (tileStep sch ω) acc).st) sch.A_pass (sch.seed k ω)).failed = true := by
  intro l
  induction l with
  | nil => intro acc h; exact Or.inl h
  | cons a l ih =>
    intro acc h
    rcases ih (tileStep sch ω acc a) h with h1 | ⟨j, hj, hjk, hjf⟩
    · rcases tileStep_failed sch ω acc a k h1 with h2 | ⟨rfl, h3⟩
      · exact Or.inl h2
      · exact Or.inr ⟨0, by simp, rfl, by simpa using h3⟩
    · exact Or.inr ⟨j + 1, by simp; omega, by simpa using hjk, by simpa using hjf⟩

/-- **A failed tile failed on its actual input state** (for the failure-event transfer). -/
theorem sweepRun_failed_spec {Ω : Type} {s : ℕ} (sch : SweepSchedule P H Ω s) (ω : Ω)
    (st0 : GlobalStageState H.L) (k : Fin sch.nT) (hk : k ∈ (sweepRun sch ω st0).failed) :
    ∃ j, ∃ hj : j < sch.order.length, sch.order[j] = k ∧
      (buildOrdinaryTileOutcome (sch.cfg k) (prefixAcc sch ω st0 j).st
        (sch.signOf (prefixAcc sch ω st0 j).st) sch.A_pass (sch.seed k ω)).failed = true := by
  rcases foldl_failed sch ω k sch.order _ hk with h | h
  · exact absurd h (Finset.notMem_empty _)
  · exact h

lemma tileStep_retryFailed_mono {Ω : Type} {s : ℕ} (sch : SweepSchedule P H Ω s) (ω : Ω)
    (acc : SweepAcc H.L sch.nT) (k : Fin sch.nT) :
    acc.retryFailed ⊆ (tileStep sch ω acc k).retryFailed := by
  unfold tileStep
  dsimp only
  split_ifs
  · split
    · split_ifs
      · exact Finset.subset_insert _ _
      · exact le_rfl
    · exact Finset.subset_insert _ _
  · exact le_rfl

/-- **Committed action of a tile.** Unless the tile is recorded in `retryFailed`, its committed
action is a successful trial: the first trial, or (after rollback and failure enlargement) the
all-auxiliary retry. -/
theorem tileStep_committed {Ω : Type} {s : ℕ} (sch : SweepSchedule P H Ω s) (ω : Ω)
    (acc : SweepAcc H.L sch.nT) (k : Fin sch.nT) (hk : k ∉ (tileStep sch ω acc k).retryFailed) :
    ((buildOrdinaryTileOutcome (sch.cfg k) acc.st (sch.signOf acc.st) sch.A_pass (sch.seed k ω)).failed = false ∧
      (tileStep sch ω acc k).st.site =
        (buildOrdinaryTileOutcome (sch.cfg k) acc.st (sch.signOf acc.st) sch.A_pass (sch.seed k ω)).postSite) ∨
    ((buildOrdinaryTileOutcome (sch.cfg k) acc.st (sch.signOf acc.st) sch.A_pass (sch.seed k ω)).failed = true ∧
      ∃ ω' : TileOmega P H (sch.retryCfg k),
        (buildOrdinaryTileOutcome (sch.retryCfg k) (markPending acc.st
          (buildOrdinaryTileOutcome (sch.cfg k) acc.st (sch.signOf acc.st) sch.A_pass (sch.seed k ω)).hardPendingAdded)
          (sch.signOf (markPending acc.st
          (buildOrdinaryTileOutcome (sch.cfg k) acc.st (sch.signOf acc.st) sch.A_pass (sch.seed k ω)).hardPendingAdded))
          sch.A_pass ω').failed = false ∧
        (tileStep sch ω acc k).st.site =
          (buildOrdinaryTileOutcome (sch.retryCfg k) (markPending acc.st
          (buildOrdinaryTileOutcome (sch.cfg k) acc.st (sch.signOf acc.st) sch.A_pass (sch.seed k ω)).hardPendingAdded)
          (sch.signOf (markPending acc.st
          (buildOrdinaryTileOutcome (sch.cfg k) acc.st (sch.signOf acc.st) sch.A_pass (sch.seed k ω)).hardPendingAdded))
          sch.A_pass ω').postSite) := by
  by_cases hf : (buildOrdinaryTileOutcome (sch.cfg k) acc.st (sch.signOf acc.st) sch.A_pass (sch.seed k ω)).failed = true
  · right
    refine ⟨hf, ?_⟩
    unfold tileStep at hk ⊢
    dsimp only at hk ⊢
    simp only [hf, ↓reduceIte] at hk ⊢
    split
    · rename_i ω' hω'
      rw [hω'] at hk
      dsimp only at hk
      refine ⟨ω', ?_⟩
      split_ifs at hk ⊢ with hf'
      · exact absurd (Finset.mem_insert_self _ _) hk
      · exact ⟨by simpa using hf', rfl⟩
    · rename_i hω'
      rw [hω'] at hk
      exact absurd (Finset.mem_insert_self _ _) hk
  · left
    have hf0 : (buildOrdinaryTileOutcome (sch.cfg k) acc.st (sch.signOf acc.st) sch.A_pass (sch.seed k ω)).failed = false := by
      simpa using hf
    refine ⟨hf0, ?_⟩
    unfold tileStep
    dsimp only
    simp only [hf0, Bool.false_eq_true, ↓reduceIte]

lemma prefixAcc_succ {Ω : Type} {s : ℕ} (sch : SweepSchedule P H Ω s) (ω : Ω)
    (st0 : GlobalStageState H.L) (j : ℕ) (hj : j < sch.order.length) :
    prefixAcc sch ω st0 (j + 1) = tileStep sch ω (prefixAcc sch ω st0 j) sch.order[j] := by
  unfold prefixAcc
  rw [List.take_add_one, List.foldl_append, List.getElem?_eq_getElem hj]
  rfl

lemma foldl_retryFailed_mono {Ω : Type} {s : ℕ} (sch : SweepSchedule P H Ω s) (ω : Ω) :
    ∀ (l : List (Fin sch.nT)) (acc : SweepAcc H.L sch.nT),
      acc.retryFailed ⊆ (l.foldl (tileStep sch ω) acc).retryFailed := by
  intro l
  induction l with
  | nil => intro acc; exact le_rfl
  | cons a l ih => intro acc; exact (tileStep_retryFailed_mono sch ω acc a).trans (ih _)

lemma prefixAcc_retryFailed_subset {Ω : Type} {s : ℕ} (sch : SweepSchedule P H Ω s) (ω : Ω)
    (st0 : GlobalStageState H.L) (j : ℕ) :
    (prefixAcc sch ω st0 j).retryFailed ⊆ (sweepRun sch ω st0).retryFailed := by
  unfold sweepRun prefixAcc
  conv_rhs => rw [← List.take_append_drop j sch.order, List.foldl_append]
  exact foldl_retryFailed_mono sch ω _ _

/-- **Every committed tile action is a success when `retryFailed` is empty.** -/
theorem sweepRun_committed_success {Ω : Type} {s : ℕ} (sch : SweepSchedule P H Ω s) (ω : Ω)
    (st0 : GlobalStageState H.L) (h0 : (sweepRun sch ω st0).retryFailed = ∅)
    (j : ℕ) (hj : j < sch.order.length) :
    sch.order[j] ∉ (tileStep sch ω (prefixAcc sch ω st0 j) sch.order[j]).retryFailed := by
  intro hmem
  have := prefixAcc_retryFailed_subset sch ω st0 (j + 1) (by rw [prefixAcc_succ sch ω st0 j hj]; exact hmem)
  rw [h0] at this
  exact Finset.notMem_empty _ this

/-- Uniform guard radius of a schedule: `max_k 10 B_k R_{0,k}`. -/
def gRad {Ω : Type} {s : ℕ} (sch : SweepSchedule P H Ω s) : ℕ :=
  Finset.univ.sup fun k => 10 * (sch.cfg k).B_cap * (sch.cfg k).R0

lemma le_gRad {Ω : Type} {s : ℕ} (sch : SweepSchedule P H Ω s) (k : Fin sch.nT) :
    10 * (sch.cfg k).B_cap * (sch.cfg k).R0 ≤ gRad sch :=
  Finset.le_sup (f := fun k => 10 * (sch.cfg k).B_cap * (sch.cfg k).R0) (Finset.mem_univ k)

section SweepEndFacts

variable {Ω : Type} {s : ℕ} (sch : SweepSchedule P H Ω s) (ω : Ω) (st0 : GlobalStageState H.L)

theorem sweepEnd_E : (sweepEnd sch ω st0).E = st0.E := (accInv_sweepRun sch ω st0 (gRad sch) (le_gRad sch)).same.1
theorem sweepEnd_t0 : (sweepEnd sch ω st0).t0 = st0.t0 := (accInv_sweepRun sch ω st0 (gRad sch) (le_gRad sch)).same.2.1
theorem sweepEnd_stage : (sweepEnd sch ω st0).stage = s + 1 := rfl
theorem sweepEnd_t : (sweepEnd sch ω st0).t = H.clock (s + 1) := rfl

lemma sweepEnd_site_kind (v : Torus3D H.L) :
    ((sweepEnd sch ω st0).site v).kind = ((sweepRun sch ω st0).st.site v).kind :=
  markPending_kind _ _ v

/-- Terminal sites persist through the sweep. -/
theorem terminalSet_subset_sweepEnd : st0.terminalSet ⊆ (sweepEnd sch ω st0).terminalSet := by
  intro v hv
  simp only [GlobalStageState.terminalSet, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
  rw [sweepEnd_site_kind]
  exact (accInv_sweepRun sch ω st0 (gRad sch) (le_gRad sch) |>.term_keep) v hv

/-- The active set can only shrink. -/
theorem activeSet_sweepEnd_subset : (sweepEnd sch ω st0).activeSet ⊆ st0.activeSet := by
  intro v hv
  simp only [GlobalStageState.activeSet, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
  intro h0; apply hv
  have := terminalSet_subset_sweepEnd sch ω st0
    (by simp only [GlobalStageState.terminalSet, Finset.mem_filter, Finset.mem_univ, true_and]; exact h0)
  simpa [GlobalStageState.terminalSet] using this

/-- **Installation provenance (raw).** A terminal of the post-sweep state that was not terminal
at entry was installed by a late ordinary cascade of some tile, rooted at a site with a true
next flip within `L∞`-distance `(B + 1) R_0`. -/
theorem sweepEnd_install_prov (v : Torus3D H.L) (hv : v ∈ (sweepEnd sch ω st0).terminalSet)
    (hv0 : v ∉ st0.terminalSet) : ∃ k, InstallWit (sch.cfg k) (sch.seed k ω) v := by
  simp only [GlobalStageState.terminalSet, Finset.mem_filter, Finset.mem_univ, true_and] at hv hv0
  rw [sweepEnd_site_kind] at hv
  rcases (accInv_sweepRun sch ω st0 (gRad sch) (le_gRad sch)).term_new v hv with h | h
  · exact absurd h hv0
  · exact h

/-- **Pending provenance (raw, `L∞` form).** With `R ≥ 10 B R_0` for every tile: a site pending
after the sweep was pending at entry, or lies in `Q_test` of a tile whose trial failed, or lies
within `R` of a site pending at entry or of a site of `Q_test` of a failed tile. -/
theorem sweepEnd_pending_prov (R : ℕ) (hR : ∀ k, 10 * (sch.cfg k).B_cap * (sch.cfg k).R0 ≤ R)
    (y : Torus3D H.L) (hy : y ∈ (sweepEnd sch ω st0).pendingSet) :
    y ∈ st0.pendingSet ∨
    (∃ k ∈ (sweepRun sch ω st0).failed, y ∈ (sch.cfg k).Q_test) ∨
    ∃ p, (p ∈ st0.pendingSet ∨ ∃ k ∈ (sweepRun sch ω st0).failed, p ∈ (sch.cfg k).Q_test) ∧
      ResetGeom.torusLinfDist H.L y p ≤ R := by
  have hI := accInv_sweepRun sch ω st0 R hR
  simp only [GlobalStageState.pendingSet, Finset.mem_filter, Finset.mem_univ, true_and] at hy
  obtain ⟨hk, hp⟩ := hy
  rw [sweepEnd_site_kind] at hk
  have hp' : y ∈ (sweepRun sch ω st0).guards ∨ ((sweepRun sch ω st0).st.site y).pending = true :=
    markPending_pending _ _ y hp
  rcases hp' with hg | hf
  · obtain ⟨p, hp0, hd⟩ := hI.guards y hg
    exact Or.inr (Or.inr ⟨p, hp0.imp_right (fun h => hI.births_sub p h), hd⟩)
  · rcases hI.mem_pendingSet (p := y) (by
        simp only [GlobalStageState.pendingSet, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨hk, hf⟩) with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl (hI.births_sub y h))

/-- **Fresh-pending provenance (raw).** If nothing was pending at entry, every post-sweep pending
site is within `L∞`-distance `R` of a site of `Q_test` of a tile whose trial failed. -/
theorem sweepEnd_pending_fresh (R : ℕ) (hR : ∀ k, 10 * (sch.cfg k).B_cap * (sch.cfg k).R0 ≤ R)
    (h0 : st0.pendingSet = ∅) (y : Torus3D H.L) (hy : y ∈ (sweepEnd sch ω st0).pendingSet) :
    ∃ k ∈ (sweepRun sch ω st0).failed, ∃ p ∈ (sch.cfg k).Q_test,
      ResetGeom.torusLinfDist H.L y p ≤ R := by
  rcases sweepEnd_pending_prov sch ω st0 R hR y hy with h | ⟨k, hk, hq⟩ | ⟨p, hp, hd⟩
  · rw [h0] at h; exact absurd h (Finset.notMem_empty _)
  · exact ⟨k, hk, y, hq, by rw [linf_self]; exact Nat.zero_le _⟩
  · rcases hp with h | ⟨k, hk, hq⟩
    · rw [h0] at h; exact absurd h (Finset.notMem_empty _)
    · exact ⟨k, hk, p, hq, hd⟩

end SweepEndFacts

/-- **Installation provenance in Part C's flip form (`SweepInstallProvenance`).** If the tile seeds
reveal true flips (`hseed`), a new post-sweep terminal at `v` forces `t_{s+1}^a < λ` and a stage-
`(s+1)` flip-tail event within `L¹`-distance `R_u` of `v`, for any `R_u ≥ 3 (B + 1) R_0`. -/
theorem sweepEnd_install_flip {s : ℕ} {PrivCoord : Type} {PrivVal : PrivCoord → Type}
    (sch : SweepSchedule P H (Multiscale.FullOmega H.L H.m PrivCoord PrivVal) s)
    (ω : Multiscale.FullOmega H.L H.m PrivCoord PrivVal) (st0 : GlobalStageState H.L)
    (hseed : ∀ k x, 1 ≤ s → omegaNextFlip (sch.cfg k) (sch.seed k ω) x = true →
      ∃ i : Fin (H.m - 1), s ≤ i.val + 1 ∧ Multiscale.fullOmegaFlips ω (x, i) = true)
    (R_u : ℕ) (hRu : ∀ k, 3 * ((sch.cfg k).B_cap + 1) * (sch.cfg k).R0 ≤ R_u)
    (v : Torus3D H.L) (hv : v ∈ (sweepEnd sch ω st0).terminalSet) (hv0 : v ∉ st0.terminalSet) :
    (H.clock (s + 1)) ^ Freedman.aPar < H.lam ∧
      Multiscale.fullOmegaFlips ω ∈ Multiscale.ordInstallFlipEvent H.L H.m (s + 1) R_u v := by
  obtain ⟨k, hlate, hs1, _, x, hflip, hd⟩ := sweepEnd_install_prov sch ω st0 v hv hv0
  refine ⟨?_, ?_⟩
  · have hl : H.lam > (H.clock s) ^ Freedman.aPar := by
      have := hlate; unfold TileConfig.isLate TileConfig.t at this; exact of_decide_eq_true this
    have ha : 0 ≤ Freedman.aPar := by unfold Freedman.aPar; norm_num
    have hle : H.clock (s + 1) ≤ H.clock s := by
      rw [H.clock_succ]
      exact mul_le_of_le_one_left (H.clock_pos s).le P.hq_lt1.le
    exact lt_of_le_of_lt (Real.rpow_le_rpow (H.clock_pos _).le hle ha) hl
  · obtain ⟨i, hi, hfi⟩ := hseed k x hs1 hflip
    unfold Multiscale.ordInstallFlipEvent
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, x, ?_, ?_⟩
    · calc ResetGeom.torusL1Dist H.L v x ≤ 3 * ResetGeom.torusLinfDist H.L v x :=
            Multiscale.torusL1Dist_le_three_mul_linf H.L v x
        _ = 3 * ResetGeom.torusLinfDist H.L x v := by rw [Multiscale.torusLinfDist_comm]
        _ ≤ 3 * (((sch.cfg k).B_cap + 1) * (sch.cfg k).R0) := Nat.mul_le_mul_left 3 hd
        _ ≤ R_u := by rw [← Nat.mul_assoc]; exact hRu k
    · unfold StageState.siteFlipTailEvent
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, i, by omega, hfi⟩

end Sweep

/-! ## 3. Stage-level execution on energy families: first reset, cuts, contract-shaped theorems -/

section Exec

open Multiscale

/-- Reset equation: a solution of `U(r + z) = 0` with `‖z‖ ≤ b`
(`SweepReset.stage_reset_exists_unique` gives existence and uniqueness under the
legality hypotheses); chosen by `Classical.epsilon`, so it is the solution whenever one exists. -/
def ResetSol (b : ℝ) (st : GlobalStageState H.L) (ht : 0 < st.t)
    (hℓ : ∀ i ∈ st.activeSet, 0 < (st.site i).ℓ) (hTT : IsUnit (termBlockReal st).det)
    (z : {i // i ∈ st.activeSet} → ℂ) : Prop :=
  ‖z‖ ≤ b ∧ (stageResetParams st ht hℓ hTT).siteU ((fun i => (st.site i.1).rExact) + z) = 0

open Classical in
/-- Concrete first-reset displacement (see `ResetSol`). -/
def firstResetZ (b : ℝ) (st : GlobalStageState H.L) : {i // i ∈ st.activeSet} → ℂ :=
  if h : 0 < st.t ∧ (∀ i ∈ st.activeSet, 0 < (st.site i).ℓ) ∧ IsUnit (termBlockReal st).det then
    Classical.epsilon (ResetSol b st h.1 h.2.1 h.2.2)
  else 0

theorem firstResetZ_spec (b : ℝ) (st : GlobalStageState H.L) (ht : 0 < st.t)
    (hℓ : ∀ i ∈ st.activeSet, 0 < (st.site i).ℓ) (hTT : IsUnit (termBlockReal st).det)
    (z : {i // i ∈ st.activeSet} → ℂ) (hz : ResetSol b st ht hℓ hTT z) :
    ResetSol b st ht hℓ hTT (firstResetZ b st) := by
  have hdef : firstResetZ b st = Classical.epsilon (ResetSol b st ht hℓ hTT) := by
    unfold firstResetZ
    split_ifs with h'
    · rfl
    · exact absurd ⟨ht, hℓ, hTT⟩ h'
  rw [hdef]
  exact Classical.epsilon_spec ⟨z, hz⟩

/-- Stage-indexed execution data: schedules, reset radius, and the energy cut sets added at the
stage (tile pre-query and reset-layer cuts, e.g. `ResetGeom.activeResolventCuts`). -/
structure ExecData (P : ScaleParams) (H : HorizonConfig P) (PrivCoord : Type)
    (PrivVal : PrivCoord → Type) where
  sched : (s : Fin H.m) → SweepSchedule P H (FullOmega H.L H.m PrivCoord PrivVal) s.val
  resetRad : ℝ
  extraCuts : FullOmega H.L H.m PrivCoord PrivVal → Fin H.m → (ℝ → GlobalStageState H.L) → Finset ℝ

variable {PrivCoord : Type} {PrivVal : PrivCoord → Type} (D : ExecData P H PrivCoord PrivVal)
  (ω : FullOmega H.L H.m PrivCoord PrivVal) (s : Fin H.m) (st_in : ℝ → GlobalStageState H.L)

/-- Post-sweep, pre-reset state family. -/
def execSweepState : ℝ → GlobalStageState H.L := fun E => sweepEnd (D.sched s) ω (st_in E)

/-- First-reset displacement family. -/
def execZ₁ (E : ℝ) : {i // i ∈ (execSweepState D ω s st_in E).activeSet} → ℂ :=
  firstResetZ D.resetRad (execSweepState D ω s st_in E)

/-- Stored post-reset solution (exact: zero stored error). -/
def execRStored₁ (E : ℝ) : {i // i ∈ (execSweepState D ω s st_in E).activeSet} → ℂ :=
  fun i => ((execSweepState D ω s st_in E).site i.1).rExact + execZ₁ D ω s st_in E i

/-- Stage cut set. -/
def execCuts (prevCuts : Finset ℝ) : Finset ℝ := prevCuts ∪ D.extraCuts ω s st_in

/-- Post-reset state family. -/
def execNext (E : ℝ) : GlobalStageState H.L :=
  updateActiveR (execSweepState D ω s st_in E)
    (fun i => ((execSweepState D ω s st_in E).site i.1).rExact + execZ₁ D ω s st_in E i)
    (execRStored₁ D ω s st_in E)

theorem execCuts_mono (prevCuts : Finset ℝ) : prevCuts ⊆ execCuts D ω s st_in prevCuts :=
  Finset.subset_union_left

theorem exec_evalE (prevCuts : Finset ℝ)
    (hE : ∀ E ∈ Set.Ioo P.u P.v, E ∉ (prevCuts : Set ℝ) → (st_in E).E = E) :
    ∀ E ∈ Set.Ioo P.u P.v, E ∉ (execCuts D ω s st_in prevCuts : Set ℝ) →
      (execSweepState D ω s st_in E).E = E := fun E hEuv hnc => by
  rw [execSweepState, sweepEnd_E]
  exact hE E hEuv (fun h => hnc (by simp only [execCuts, Finset.coe_union]; exact Or.inl h))

theorem exec_stage (E : ℝ) : (execSweepState D ω s st_in E).stage = s.val + 1 := rfl
theorem exec_t (E : ℝ) : (execSweepState D ω s st_in E).t = H.clock (s.val + 1) := rfl
theorem exec_t0 (E : ℝ) : (execSweepState D ω s st_in E).t0 = (st_in E).t0 := sweepEnd_t0 _ _ _
theorem execNext_stage (E : ℝ) : (execNext D ω s st_in E).stage = s.val + 1 := rfl
theorem execNext_E (E : ℝ) : (execNext D ω s st_in E).E = (st_in E).E := sweepEnd_E _ _ _

/-- The stored post-reset solution is exact (`hstored₁` of `prelimSweep_and_firstReset_legal`). -/
theorem execRStored₁_exact (E : ℝ) (i : {x // x ∈ (execSweepState D ω s st_in E).activeSet}) :
    ‖execRStored₁ D ω s st_in E i - (((execSweepState D ω s st_in E).site i.1).rExact +
      execZ₁ D ω s st_in E i)‖ ≤ (execSweepState D ω s st_in E).t ^ (5000 : ℕ) := by
  rw [show execRStored₁ D ω s st_in E i = ((execSweepState D ω s st_in E).site i.1).rExact +
    execZ₁ D ω s st_in E i from rfl, sub_self, norm_zero]
  exact pow_nonneg (H.clock_pos _).le _

/-- **Guard provenance (Part C `SweepGuardProvenance` / `SweepExecution.pending_guard`, raw `L¹`
form).** With `R = gRad` (`= max_k 10 B_k R_{0,k}`): a post-sweep pending site was pending at entry,
or is within `L¹`-distance `3R` of a site pending at entry or of `Q_test` of a failed tile. -/
theorem exec_pending_guard (E : ℝ) (y : Torus3D H.L)
    (hy : y ∈ (execSweepState D ω s st_in E).pendingSet) :
    (∃ y' ∈ (st_in E).pendingSet, ResetGeom.torusL1Dist H.L y y' ≤ 3 * gRad (D.sched s)) ∨
    (∃ k ∈ (sweepRun (D.sched s) ω (st_in E)).failed, ∃ p ∈ ((D.sched s).cfg k).Q_test,
      ResetGeom.torusL1Dist H.L y p ≤ 3 * gRad (D.sched s)) := by
  have hL1 : ∀ p, ResetGeom.torusLinfDist H.L y p ≤ gRad (D.sched s) →
      ResetGeom.torusL1Dist H.L y p ≤ 3 * gRad (D.sched s) := fun p hp =>
    (torusL1Dist_le_three_mul_linf H.L y p).trans (Nat.mul_le_mul_left 3 hp)
  rcases sweepEnd_pending_prov (D.sched s) ω (st_in E) _ (le_gRad _) y hy with
    h | ⟨k, hk, hq⟩ | ⟨p, hp, hd⟩
  · exact Or.inl ⟨y, h, by rw [ResetGeom.torusL1Dist_self]; exact Nat.zero_le _⟩
  · exact Or.inr ⟨k, hk, y, hq, by rw [ResetGeom.torusL1Dist_self]; exact Nat.zero_le _⟩
  · rcases hp with h | ⟨k, hk, hq⟩
    · exact Or.inl ⟨p, h, hL1 p hd⟩
    · exact Or.inr ⟨k, hk, p, hq, hL1 p hd⟩

/-- **Fresh-pending provenance (`pending_fresh`, raw `L¹` form).** -/
theorem exec_pending_fresh (E : ℝ) (h0 : (st_in E).pendingSet = ∅) (y : Torus3D H.L)
    (hy : y ∈ (execSweepState D ω s st_in E).pendingSet) :
    ∃ k ∈ (sweepRun (D.sched s) ω (st_in E)).failed, ∃ p ∈ ((D.sched s).cfg k).Q_test,
      ResetGeom.torusL1Dist H.L y p ≤ 3 * gRad (D.sched s) := by
  rcases exec_pending_guard D ω s st_in E y hy with ⟨y', hy', _⟩ | h
  · rw [h0] at hy'; exact absurd hy' (Finset.notMem_empty _)
  · exact h

/-- The first reset keeps the pending set. -/
theorem execNext_pendingSet (E : ℝ) :
    (execNext D ω s st_in E).pendingSet = (execSweepState D ω s st_in E).pendingSet := by
  ext x; simp only [GlobalStageState.pendingSet, Finset.mem_filter, Finset.mem_univ, true_and]; rfl

/-- The first reset keeps the terminal set. -/
theorem execNext_terminalSet (E : ℝ) :
    (execNext D ω s st_in E).terminalSet = (execSweepState D ω s st_in E).terminalSet := by
  ext x; simp only [GlobalStageState.terminalSet, Finset.mem_filter, Finset.mem_univ, true_and]; rfl

/-- **Installation provenance (`SweepInstallProvenance`) for the stage execution.** -/
theorem exec_install (hseed : ∀ k x, 1 ≤ s.val →
      omegaNextFlip ((D.sched s).cfg k) ((D.sched s).seed k ω) x = true →
      ∃ i : Fin (H.m - 1), s.val ≤ i.val + 1 ∧ fullOmegaFlips ω (x, i) = true)
    (R_u : ℕ) (hRu : ∀ k, 3 * (((D.sched s).cfg k).B_cap + 1) * ((D.sched s).cfg k).R0 ≤ R_u)
    (E : ℝ) (v : Torus3D H.L) (hv : v ∈ (execNext D ω s st_in E).terminalSet)
    (hv0 : v ∉ (st_in E).terminalSet) :
    (H.clock (s.val + 1)) ^ Freedman.aPar < H.lam ∧
      fullOmegaFlips ω ∈ ordInstallFlipEvent H.L H.m (s.val + 1) R_u v := by
  rw [execNext_terminalSet] at hv
  exact sweepEnd_install_flip (D.sched s) ω (st_in E) hseed R_u hRu v hv hv0

/-- Packaging into `StageTransitionOutput` (via `StageTrans.nonClearing_stage_transition`) once
legality of the post-reset state and cell-constancy of the active set are proved. -/
def execTransition (η : Torus3D H.L → Bool) (prevCuts : Finset ℝ) (cellBound : ℕ)
    (hlegal : ∀ E ∈ Set.Ioo P.u P.v, E ∉ (execCuts D ω s st_in prevCuts : Set ℝ) →
      let st_pre1 := updateActiveR (execSweepState D ω s st_in E)
        (fun i => ((execSweepState D ω s st_in E).site i.1).rExact + execZ₁ D ω s st_in E i)
        (execRStored₁ D ω s st_in E)
      st_pre1.stage = s.val + 1 ∧ LegalStageBoundary P H η st_pre1)
    (hconst : ∀ E₁ ∈ Set.Ioo P.u P.v, ∀ E₂ ∈ Set.Ioo P.u P.v,
      Replay.sameCell (execCuts D ω s st_in prevCuts) E₁ E₂ →
      (execSweepState D ω s st_in E₁).activeSet = (execSweepState D ω s st_in E₂).activeSet) :
    StageTransitionOutput P H η s.val :=
  StageTrans.nonClearing_stage_transition P H η s.val (execSweepState D ω s st_in)
    (execZ₁ D ω s st_in) (execRStored₁ D ω s st_in) (execCuts D ω s st_in prevCuts) cellBound
    hlegal hconst

end Exec

end

end Anderson3D.GapA.Exec
