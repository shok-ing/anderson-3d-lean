import Anderson3D.GapAExec
import Anderson3D.GapCExplore

/-!
# Part C geometry: sparse roots of the ordinary sweep's installations

`RootedInstall` is the per-energy provenance statement used by the geometry: every new terminal lies
within `L∞`-distance `r` of a **root**; roots are indexed by the tiles, lie in their tile, satisfy a
flip property, and at most `B` roots of a tile lie in any `R_alarm`-ball around one of them.

* `rootedInstall_foldl`: for *any* tile step function, from the one-step statement
  (`StepRoots`), needed only at the accumulators reached. This is independent of the concrete sweep.
* `rootedInstall_sweepEnd`: the statement for the concrete sweep `GapA.Exec.sweepEnd`. The count is
  the spatial alarm of a trial: an accepted tile ends with `spatialAlarm = false`, so
  `checkSpatialAlarm` is false on its marks (`TileMarkInv`). Rejected tiles are rolled back and
  all-auxiliary retries install nothing.
-/

namespace Anderson3D.GapC.Geo

open scoped BigOperators
open Anderson3D Anderson3D.StageState Anderson3D.OrdinaryTile Anderson3D.GapA.Exec
open AndersonTools

noncomputable section

variable {P : ScaleParams} {H : HorizonConfig P}

/-! ## 1. The root of a cascade is marked -/

lemma root_mem_marked {L : ℕ} [NeZero L] (B_cap R0 : ℕ) (eligible : Finset (Torus3D L))
    (savedSign finalSign : Torus3D L → Bool) (root : Torus3D L) :
    root ∈ (bfsCascade B_cap R0 eligible savedSign finalSign root).marked := by
  have hwave : ∀ cs : CascadeState L, root ∈ cs.marked →
      root ∈ (bfsCascadeWave B_cap R0 eligible savedSign finalSign cs).marked := by
    intro cs h
    unfold bfsCascadeWave
    dsimp only
    split_ifs
    · exact h
    · exact Finset.mem_union_left _ h
    · exact Finset.mem_union_left _ h
  have hall : ∀ n : ℕ, root ∈ (Nat.rec (⟨{root}, {root}, {root}, false⟩ : CascadeState L)
      (fun _ prev => bfsCascadeWave B_cap R0 eligible savedSign finalSign prev) n :
        CascadeState L).marked := by
    intro n
    induction n with
    | zero => exact Finset.mem_singleton_self root
    | succ n ih => exact hwave _ ih
  exact hall (B_cap + 1)

/-! ## 2. Tile invariant -/

section Tile

variable {s l : ℕ}

/-- `x` is an admissible cascade root of the tile: a slot whose next flip is true, late stage. -/
def TileRoot (T : TileConfig P H s l) (ω : TileOmega P H T) (x : Torus3D H.L) : Prop :=
  x ∈ T.slotList ∧ T.isLate = true ∧ 1 ≤ s ∧ omegaNextFlip T ω x = true

/-- Marks invariant of the tile execution, relative to the entering site map `f0`. -/
structure TileMarkInv (T : TileConfig P H s l) (ω : TileOmega P H T) (f0 : Torus3D H.L → SiteData)
    (st : TileExecState P H T) : Prop where
  slots : ∀ x ∈ st.remSlots, x ∈ T.slotList
  alarm : st.spatialAlarm = false → checkSpatialAlarm T st.marksSet = false
  roots : ∀ v, (st.curSt.site v).kind = .terminal → (f0 v).kind = .terminal ∨
    ∃ x ∈ st.marksSet, TileRoot T ω x ∧ ResetGeom.torusLinfDist H.L x v ≤ (T.B_cap + 1) * T.R0

lemma checkSpatialAlarm_empty (T : TileConfig P H s l) : checkSpatialAlarm T ∅ = false := by
  unfold checkSpatialAlarm
  simp

/-- Replacing one site by data of the same kind keeps the terminal witnesses. -/
lemma roots_single {T : TileConfig P H s l} {ω : TileOmega P H T} {f0 f : Torus3D H.L → SiteData}
    {M : Finset (Torus3D H.L)} (x : Torus3D H.L) (sd : SiteData) (hk : sd.kind = (f x).kind)
    (h : ∀ v, (f v).kind = .terminal → (f0 v).kind = .terminal ∨
      ∃ x ∈ M, TileRoot T ω x ∧ ResetGeom.torusLinfDist H.L x v ≤ (T.B_cap + 1) * T.R0) :
    ∀ v, ((fun i => if i = x then sd else f i) v).kind = .terminal → (f0 v).kind = .terminal ∨
      ∃ x ∈ M, TileRoot T ω x ∧ ResetGeom.torusLinfDist H.L x v ≤ (T.B_cap + 1) * T.R0 := by
  intro v hv
  by_cases hvx : v = x
  · subst hvx
    simp only [↓reduceIte, hk] at hv
    exact h v hv
  · simp only [hvx, ↓reduceIte] at hv
    exact h v hv

theorem tileMarkInv_step (T : TileConfig P H s l) (A_pass : ℝ) (ω : TileOmega P H T)
    (f0 : Torus3D H.L → SiteData) (st : TileExecState P H T) (hI : TileMarkInv T ω f0 st) :
    TileMarkInv T ω f0 (stepTileExec T A_pass ω st) := by
  obtain ⟨hsl, hal, hro⟩ := hI
  unfold stepTileExec
  by_cases hk : st.stepIdx < T.numSlots
  · simp only [hk, ↓reduceDIte]
    cases hstop : st.stopped
    · simp only [Bool.false_eq_true, ↓reduceIte]
      by_cases hrem : (omegaLehmer T ω ⟨st.stepIdx, hk⟩).val < st.remSlots.length
      · simp only [hrem, ↓reduceDIte]
        have hxs : st.remSlots[(omegaLehmer T ω ⟨st.stepIdx, hk⟩).val]'hrem ∈ T.slotList :=
          hsl _ (List.getElem_mem hrem)
        have hsl' : ∀ x ∈ st.remSlots.eraseIdx (omegaLehmer T ω ⟨st.stepIdx, hk⟩).val,
            x ∈ T.slotList := fun x hx => hsl x (List.mem_of_mem_eraseIdx hx)
        set x := st.remSlots[(omegaLehmer T ω ⟨st.stepIdx, hk⟩).val]'hrem with hx_def
        by_cases hterm : (st.curSt.site x).kind = .terminal
        · simp only [hterm, ↓reduceIte]
          exact ⟨hsl', hal, hro⟩
        · simp only [hterm, ↓reduceIte]
          by_cases haux : (st.curSt.site x).kind = .auxiliary ∨ T.allAux = true
          · simp only [haux, ↓reduceIte]
            exact ⟨hsl', hal, roots_single x _ rfl hro⟩
          · simp only [haux, ↓reduceIte]
            by_cases hrev : T.isLate = true ∧ 1 ≤ s ∧ omegaNextFlip T ω x = true
            · simp only [hrev, and_self, ↓reduceIte]
              cases hab : (bfsCascade T.B_cap T.R0 (st.curSt.activeSet \ st.curSt.pendingSet)
                  st.savedSign (omegaFinalSign T st.savedSign ω) x).aborted
              · simp only [Bool.false_eq_true, ↓reduceIte]
                refine ⟨hsl', fun h => h, fun v hv => ?_⟩
                change ((if v ∈ (bfsCascade T.B_cap T.R0
                    (st.curSt.activeSet \ st.curSt.pendingSet) st.savedSign
                    (omegaFinalSign T st.savedSign ω) x).queried then _ else _ : SiteData)).kind =
                  .terminal at hv
                by_cases hq : v ∈ (bfsCascade T.B_cap T.R0
                    (st.curSt.activeSet \ st.curSt.pendingSet) st.savedSign
                    (omegaFinalSign T st.savedSign ω) x).queried
                · refine Or.inr ⟨x, Finset.mem_union_right _ (root_mem_marked _ _ _ _ _ x),
                    ⟨hxs, hrev⟩, ?_⟩
                  exact (bfsCascade_invariants T.B_cap T.R0 (by have := T.hB_ge; omega) _ _ _ x).2.1
                    v hq
                · simp only [hq, ↓reduceIte] at hv
                  rcases hro v hv with h | ⟨y, hy, hys, hd⟩
                  · exact Or.inl h
                  · exact Or.inr ⟨y, Finset.mem_union_left _ hy, hys, hd⟩
              · simp only [↓reduceIte]
                exact ⟨hsl', fun h => absurd h (by simp), hro⟩
            · simp only [hrev, ↓reduceIte]
              exact ⟨hsl', hal, roots_single x _ rfl hro⟩
      · simp only [hrem, ↓reduceDIte]
        exact ⟨hsl, hal, hro⟩
    · simp only [↓reduceIte]
      exact ⟨hsl, hal, hro⟩
  · simp only [hk, ↓reduceDIte]
    exact ⟨hsl, hal, hro⟩

/-- The invariant holds along the execution from any entering state that satisfies it. -/
theorem tileMarkInv_iter (T : TileConfig P H s l) (A_pass : ℝ) (ω : TileOmega P H T)
    (f0 : Torus3D H.L → SiteData) (st : TileExecState P H T) (h0 : TileMarkInv T ω f0 st) (k : ℕ) :
    TileMarkInv T ω f0 (Nat.rec st (fun _ prev => stepTileExec T A_pass ω prev) k) := by
  induction k with
  | zero => exact h0
  | succ k ih => exact tileMarkInv_step T A_pass ω f0 _ ih

/-- The invariant for a fresh state: full slot list, no marks, terminals of `f0`. -/
lemma tileMarkInv_fresh (T : TileConfig P H s l) (ω : TileOmega P H T)
    (f0 : Torus3D H.L → SiteData) (st : TileExecState P H T) (h1 : st.remSlots = T.slotList)
    (h2 : st.marksSet = ∅) (h3 : ∀ v, (st.curSt.site v).kind = .terminal → (f0 v).kind = .terminal) :
    TileMarkInv T ω f0 st :=
  ⟨fun x hx => h1 ▸ hx, fun _ => by rw [h2]; exact checkSpatialAlarm_empty T,
    fun v hv => Or.inl (h3 v hv)⟩

theorem tileMarkInv_run (T : TileConfig P H s l) (st0 : GlobalStageState H.L)
    (initSign : Torus3D H.L → Bool) (A_pass : ℝ) (k : ℕ) (ω : TileOmega P H T) :
    TileMarkInv T ω st0.site (runTilePrefix T st0 initSign A_pass k ω) := by
  refine tileMarkInv_iter T A_pass ω st0.site _ (tileMarkInv_fresh T ω _ _ rfl rfl fun v h => ?_) k
  have hsite : (preconvertState st0 (T.preconvSet st0)).site v =
      if v ∈ T.preconvSet st0 then preconvertSite st0.t (st0.site v) else st0.site v := rfl
  change ((preconvertState st0 (T.preconvSet st0)).site v).kind = .terminal at h
  rw [hsite] at h
  split_ifs at h
  · exact (preconvertSite_kind_terminal_iff _ _).1 h
  · exact h

/-- `X` is a sparse root set for the tile region `Q`: `X ⊆ Q`, every root satisfies `F`, and at
most `B` roots lie in the `ρ`-ball of any one of them. -/
def SparseRoots {L : ℕ} [NeZero L] (Q : Finset (Torus3D L)) (ρ B : ℕ) (F : Torus3D L → Prop)
    (X : Finset (Torus3D L)) : Prop :=
  X ⊆ Q ∧ (∀ c ∈ X, F c) ∧
    ∀ c ∈ X, (X.filter fun z => ResetGeom.torusLinfDist L c z ≤ ρ).card ≤ B

lemma sparseRoots_empty {L : ℕ} [NeZero L] (Q : Finset (Torus3D L)) (ρ B : ℕ)
    (F : Torus3D L → Prop) : SparseRoots Q ρ B F ∅ :=
  ⟨Finset.empty_subset _, fun c hc => absurd hc (Finset.notMem_empty c),
    fun c hc => absurd hc (Finset.notMem_empty c)⟩

/-- **Sparse roots of an end state without spatial alarm.** -/
theorem TileMarkInv.sparse_roots {T : TileConfig P H s l} {ω : TileOmega P H T}
    {f0 : Torus3D H.L → SiteData} {stE : TileExecState P H T} (hI : TileMarkInv T ω f0 stE)
    (hsa : stE.spatialAlarm = false) :
    ∃ X, SparseRoots T.Q_tile T.Ralarm T.B_cap (TileRoot T ω) X ∧
      ∀ v, (stE.curSt.site v).kind = .terminal → (f0 v).kind = .terminal ∨
        ∃ x ∈ X, ResetGeom.torusLinfDist H.L x v ≤ (T.B_cap + 1) * T.R0 := by
  classical
  have hchk := hI.alarm hsa
  unfold checkSpatialAlarm at hchk
  have hchk' := of_decide_eq_false hchk
  push Not at hchk'
  refine ⟨stE.marksSet.filter (TileRoot T ω), ⟨fun x hx => ?_, fun x hx => ?_, fun c hc => ?_⟩,
    fun v hv => ?_⟩
  · exact List.mem_toFinset.mpr (Finset.mem_filter.mp hx).2.1
  · exact (Finset.mem_filter.mp hx).2
  · have hcQ : c ∈ T.Q_test :=
      T.hslots_sub_test (List.mem_toFinset.mpr (Finset.mem_filter.mp hc).2.1)
    exact (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.filter_subset _ _))).trans
      (hchk' c hcQ)
  · rcases hI.roots v hv with h | ⟨x, hx, hxs, hd⟩
    · exact Or.inl h
    · exact Or.inr ⟨x, Finset.mem_filter.mpr ⟨hx, hxs⟩, hd⟩

/-- **Sparse roots of an accepted tile.** -/
theorem outcome_sparse_roots (T : TileConfig P H s l) (st0 : GlobalStageState H.L)
    (initSign : Torus3D H.L → Bool) (A_pass : ℝ) (ω : TileOmega P H T)
    (hf : (buildOrdinaryTileOutcome T st0 initSign A_pass ω).failed = false) :
    ∃ X, SparseRoots T.Q_tile T.Ralarm T.B_cap (TileRoot T ω) X ∧
      ∀ v, ((buildOrdinaryTileOutcome T st0 initSign A_pass ω).postSite v).kind = .terminal →
        (st0.site v).kind = .terminal ∨
          ∃ x ∈ X, ResetGeom.torusLinfDist H.L x v ≤ (T.B_cap + 1) * T.R0 := by
  have hI := tileMarkInv_run T st0 initSign A_pass T.numSlots ω
  set stE := runTilePrefix T st0 initSign A_pass T.numSlots ω with hstE
  have hf' : (stE.spatialAlarm || decide (ω ∈ tileNumFailEvent T st0 initSign A_pass)) = false := hf
  have hpost : (buildOrdinaryTileOutcome T st0 initSign A_pass ω).postSite = stE.curSt.site := by
    unfold buildOrdinaryTileOutcome
    dsimp only
    rw [← hstE, hf']
    simp only [Bool.false_eq_true, ↓reduceIte]
  rw [hpost]
  exact hI.sparse_roots (Bool.or_eq_false_iff.mp hf').1

end Tile

/-! ## 3. Any fold of tile steps -/

section Fold

variable {L : ℕ} [NeZero L] {n : ℕ} (Q : Fin n → Finset (Torus3D L)) (ρ B r : Fin n → ℕ)
  (F : Fin n → Torus3D L → Prop)

/-- **Rooted installation**: the sites of `T_out \ T_in` lie within `r k` of sparse roots of the
tiles `k`. Per energy this is all the geometry uses about the sweep. -/
def RootedInstall (T_in T_out : Finset (Torus3D L)) : Prop :=
  ∃ X : Fin n → Finset (Torus3D L), (∀ k, SparseRoots (Q k) (ρ k) (B k) (F k) (X k)) ∧
    ∀ v ∈ T_out, v ∉ T_in → ∃ k, ∃ x ∈ X k, ResetGeom.torusLinfDist L x v ≤ r k

/-- One step of tile `k` installs only sites near sparse roots of that tile. -/
def StepRoots (k : Fin n) (T_in T_out : Finset (Torus3D L)) : Prop :=
  ∃ X, SparseRoots (Q k) (ρ k) (B k) (F k) X ∧
    ∀ v ∈ T_out, v ∉ T_in → ∃ x ∈ X, ResetGeom.torusLinfDist L x v ≤ r k

/-- **Rooted installation of a fold of arbitrary tile steps** over a duplicate-free order. `term`
reads the terminal set of the accumulator. The one-step statement is only needed at the
accumulators actually reached. -/
theorem rootedInstall_foldl' {α : Type*} (step : α → Fin n → α) (term : α → Finset (Torus3D L))
    (l : List (Fin n)) (hnd : l.Nodup) (a : α)
    (hstep : ∀ j (hj : j < l.length), StepRoots Q ρ B r F l[j] (term ((l.take j).foldl step a))
      (term (step ((l.take j).foldl step a) l[j]))) :
    RootedInstall Q ρ B r F (term a) (term (l.foldl step a)) := by
  classical
  suffices h : ∀ (l : List (Fin n)), l.Nodup → ∀ a : α,
      (∀ j (hj : j < l.length), StepRoots Q ρ B r F l[j] (term ((l.take j).foldl step a))
        (term (step ((l.take j).foldl step a) l[j]))) →
      ∃ X : Fin n → Finset (Torus3D L), (∀ k, SparseRoots (Q k) (ρ k) (B k) (F k) (X k)) ∧
        (∀ k, k ∉ l → X k = ∅) ∧
        ∀ v ∈ term (l.foldl step a), v ∉ term a →
          ∃ k, ∃ x ∈ X k, ResetGeom.torusLinfDist L x v ≤ r k by
    obtain ⟨X, h1, _, h3⟩ := h l hnd a hstep
    exact ⟨X, h1, h3⟩
  intro l
  induction l with
  | nil =>
    intro _ a _
    exact ⟨fun _ => ∅, fun k => sparseRoots_empty _ _ _ _, fun _ _ => rfl,
      fun v hv hv0 => absurd hv hv0⟩
  | cons b l ih =>
    intro hnd a hst
    obtain ⟨hbl, hnd'⟩ := List.nodup_cons.mp hnd
    obtain ⟨X, hX, hX0, hXv⟩ := ih hnd' (step a b)
      (fun j hj => hst (j + 1) (Nat.succ_lt_succ hj))
    obtain ⟨Y, hY, hYv⟩ := hst 0 (Nat.succ_pos _)
    refine ⟨Function.update X b Y, fun k => ?_, fun k hk => ?_, fun v hv hv0 => ?_⟩
    · by_cases h : k = b
      · subst h; rw [Function.update_self]; exact hY
      · rw [Function.update_of_ne h]; exact hX k
    · rw [List.mem_cons, not_or] at hk
      rw [Function.update_of_ne hk.1]
      exact hX0 k hk.2
    · by_cases hm : v ∈ term (step a b)
      · obtain ⟨x, hx, hd⟩ := hYv v hm hv0
        exact ⟨b, x, by rw [Function.update_self]; exact hx, hd⟩
      · obtain ⟨k, x, hx, hd⟩ := hXv v hv hm
        have hkb : k ≠ b := by
          rintro rfl
          rw [hX0 k hbl] at hx
          exact Finset.notMem_empty x hx
        exact ⟨k, x, by rw [Function.update_of_ne hkb]; exact hx, hd⟩

/-- `rootedInstall_foldl'` with the one-step statement at every accumulator. -/
theorem rootedInstall_foldl {α : Type*} (step : α → Fin n → α) (term : α → Finset (Torus3D L))
    (hstep : ∀ a k, StepRoots Q ρ B r F k (term a) (term (step a k)))
    (l : List (Fin n)) (hnd : l.Nodup) (a : α) :
    RootedInstall Q ρ B r F (term a) (term (l.foldl step a)) :=
  rootedInstall_foldl' Q ρ B r F step term l hnd a fun _ _ => hstep _ _

end Fold

/-! ## 4. The concrete sweep -/

section Sweep

variable {Ω : Type} {s : ℕ} (sch : SweepSchedule P H Ω s) (ω : Ω) (st0 : GlobalStageState H.L)

/-- Rooted installation with the tile data of a schedule. -/
def SchedRooted (T_in T_out : Finset (Torus3D H.L)) : Prop :=
  RootedInstall (fun k => (sch.cfg k).Q_tile) (fun k => (sch.cfg k).Ralarm)
    (fun k => (sch.cfg k).B_cap) (fun k => ((sch.cfg k).B_cap + 1) * (sch.cfg k).R0)
    (fun k => TileRoot (sch.cfg k) (sch.seed k ω)) T_in T_out

lemma mem_terminalSet' {L : ℕ} [NeZero L] {st : GlobalStageState L} {v : Torus3D L} :
    v ∈ st.terminalSet ↔ (st.site v).kind = .terminal := by
  simp only [GlobalStageState.terminalSet, Finset.mem_filter, Finset.mem_univ, true_and]

/-- One step of the concrete sweep. -/
theorem stepRoots_tileStep (acc : SweepAcc H.L sch.nT) (k : Fin sch.nT) :
    StepRoots (fun k => (sch.cfg k).Q_tile) (fun k => (sch.cfg k).Ralarm)
      (fun k => (sch.cfg k).B_cap) (fun k => ((sch.cfg k).B_cap + 1) * (sch.cfg k).R0)
      (fun k => TileRoot (sch.cfg k) (sch.seed k ω)) k acc.st.terminalSet
      (tileStep sch ω acc k).st.terminalSet := by
  rcases (tileStep_cases sch ω acc k).2.2.2 with ⟨hf, hsite, _⟩ | ⟨_, _, _, _, ω', hKP⟩
  · obtain ⟨X, hX, h⟩ := outcome_sparse_roots _ _ _ _ _ hf
    refine ⟨X, hX, fun v hv hv0 => (h v ?_).resolve_left (fun h' => hv0 (mem_terminalSet'.mpr h'))⟩
    have hv' := mem_terminalSet'.mp hv
    rwa [hsite] at hv'
  · refine ⟨∅, sparseRoots_empty _ _ _ _, fun v hv hv0 => absurd ?_ hv0⟩
    rcases (hKP v).2.2 (mem_terminalSet'.mp hv) with h | h
    · rw [markPending_kind] at h
      exact mem_terminalSet'.mpr h
    · exact absurd h (not_installWit_of_allAux _ (sch.hretry_aux k) ω' v)

/-- **Rooted installation for the concrete sweep.** -/
theorem rootedInstall_sweepEnd (hnd : sch.order.Nodup) :
    SchedRooted sch ω st0.terminalSet (sweepEnd sch ω st0).terminalSet := by
  have h := rootedInstall_foldl _ _ _ _ _ (tileStep sch ω) (fun a => a.st.terminalSet)
    (stepRoots_tileStep sch ω) sch.order hnd (SweepAcc.init sch.nT st0)
  have hterm : (sweepEnd sch ω st0).terminalSet = (sweepRun sch ω st0).st.terminalSet := by
    ext v
    rw [mem_terminalSet', mem_terminalSet', sweepEnd_site_kind]
  unfold SchedRooted
  rw [hterm]
  exact h

end Sweep

end

end Anderson3D.GapC.Geo
