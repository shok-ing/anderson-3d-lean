import Anderson3D.GapACondScalar
import Anderson3D.GapACondTrial

/-!
# Part A, conditional tile bound: what a tile run can read

A physical coordinate `(z, r)` read by the run belongs to a site `z` that is active and not pending
when the tile starts, and outside the late regime `z` is a slot of the tile
(`runTilePrefix_phys_read`). Hence the numerical failure event does not depend on the coordinates of
the other sites (`tileNumFailEvent_dependsOnlyOn`), whatever values the history gave them.
-/

namespace Anderson3D.OrdinaryTile.GapACond

open scoped BigOperators
open Anderson3D
open Anderson3D.StageState
open AndersonTools

noncomputable section

variable {P : ScaleParams} {H : HorizonConfig P} {s l : ℕ}

lemma advanceTileRecords_curSt (T : TileConfig P H s l) (A_pass : ℝ) (st preNext : TileExecState P H T)
    (V_del : Finset (PortIdx T)) (isFar : Torus3D H.L → Torus3D H.L → Bool) :
    (advanceTileRecords T A_pass st preNext V_del isFar).curSt = preNext.curSt := rfl

/-- A step does not change any pending flag. -/
lemma stepTileExec_pending (T : TileConfig P H s l) (A_pass : ℝ) (ω : TileOmega P H T)
    (st : TileExecState P H T) (i : Torus3D H.L) :
    ((stepTileExec T A_pass ω st).curSt.site i).pending = (st.curSt.site i).pending := by
  have hsub : ∀ (x : Torus3D H.L) (sd : SiteData), sd.pending = (st.curSt.site x).pending →
      (if i = x then sd else st.curSt.site i).pending = (st.curSt.site i).pending := by
    intro x sd hsd
    by_cases hi : i = x
    · rw [ite_eq_left hi, hsd, hi]
    · rw [ite_eq_right hi]
  unfold stepTileExec
  dsimp only
  by_cases hk : st.stepIdx < T.numSlots
  swap
  · rw [dite_eq_right hk]
  rw [dite_eq_left hk]
  by_cases hstop : st.stopped = true
  · rw [ite_eq_left hstop]
  rw [ite_eq_right hstop]
  by_cases hrem : (omegaLehmer T ω ⟨st.stepIdx, hk⟩).val < st.remSlots.length
  swap
  · rw [dite_eq_right hrem]
  rw [dite_eq_left hrem]
  set x := st.remSlots[(omegaLehmer T ω ⟨st.stepIdx, hk⟩).val]'hrem
  by_cases hterm : (st.curSt.site x).kind = .terminal
  · rw [ite_eq_left hterm]
  rw [ite_eq_right hterm]
  by_cases haux : (st.curSt.site x).kind = .auxiliary ∨ T.allAux = true
  · rw [ite_eq_left haux, advanceTileRecords_curSt]; exact hsub x _ rfl
  rw [ite_eq_right haux]
  by_cases hrev : T.isLate = true ∧ 1 ≤ s ∧ omegaNextFlip T ω x = true
  swap
  · rw [ite_eq_right hrev, advanceTileRecords_curSt]; exact hsub x _ rfl
  rw [ite_eq_left hrev]
  by_cases hab : (bfsCascade T.B_cap T.R0 (st.curSt.activeSet \ st.curSt.pendingSet) st.savedSign
      (omegaFinalSign T st.savedSign ω) x).aborted = true
  · rw [ite_eq_left hab]
  rw [ite_eq_right hab, advanceTileRecords_curSt]
  dsimp only
  split_ifs <;> rfl

/-- The physical coordinates read by one step. -/
lemma stepTileExec_phys_read (T : TileConfig P H s l) (A_pass : ℝ) (ω : TileOmega P H T)
    (st : TileExecState P H T) (z : {x // x ∈ T.U_phys}) (r : Fin (H.m - s))
    (h : TileCoord.phys z r ∈ (stepTileExec T A_pass ω st).readCoords) :
    TileCoord.phys z r ∈ st.readCoords ∨
      (z.1 ∈ st.remSlots ∧ (st.curSt.site z.1).kind = .coupled) ∨
      ((T.isLate = true ∧ 1 ≤ s) ∧ z.1 ∈ st.curSt.activeSet \ st.curSt.pendingSet) := by
  unfold stepTileExec at h
  dsimp only at h
  by_cases hk : st.stepIdx < T.numSlots
  swap
  · rw [dite_eq_right hk] at h; exact Or.inl h
  rw [dite_eq_left hk] at h
  by_cases hstop : st.stopped = true
  · rw [ite_eq_left hstop] at h; exact Or.inl h
  rw [ite_eq_right hstop] at h
  have hins : ∀ {c : TileCoord H.L T.numSlots T.U_phys (H.m - s)},
      TileCoord.phys z r = c → c ∈ insert (TileCoord.slot ⟨st.stepIdx, hk⟩) st.readCoords →
      TileCoord.phys z r ∈ st.readCoords := by
    rintro c rfl hc
    rcases Finset.mem_insert.mp hc with h' | h'
    · cases h'
    · exact h'
  by_cases hrem : (omegaLehmer T ω ⟨st.stepIdx, hk⟩).val < st.remSlots.length
  swap
  · rw [dite_eq_right hrem] at h; exact Or.inl (hins rfl h)
  rw [dite_eq_left hrem] at h
  set x := st.remSlots[(omegaLehmer T ω ⟨st.stepIdx, hk⟩).val]'hrem with hxdef
  have hx_mem : x ∈ st.remSlots := List.getElem_mem hrem
  by_cases hterm : (st.curSt.site x).kind = .terminal
  · rw [ite_eq_left hterm] at h; exact Or.inl (hins rfl h)
  rw [ite_eq_right hterm] at h
  by_cases haux : (st.curSt.site x).kind = .auxiliary ∨ T.allAux = true
  · rw [ite_eq_left haux, advanceTileRecords_readCoords] at h; exact Or.inl (hins rfl h)
  rw [ite_eq_right haux] at h
  have hcoup : (st.curSt.site x).kind = .coupled := by
    cases hkx : (st.curSt.site x).kind with
    | coupled => rfl
    | auxiliary => exact absurd (Or.inl hkx) haux
    | terminal => exact absurd hkx hterm
  have hread2 : TileCoord.phys z r ∈ (if hx : x ∈ T.U_phys then
        insert (TileCoord.phys ⟨x, hx⟩ ⟨0, Nat.sub_pos_of_lt T.hs_lt⟩)
          (insert (TileCoord.slot ⟨st.stepIdx, hk⟩) st.readCoords)
      else insert (TileCoord.slot ⟨st.stepIdx, hk⟩) st.readCoords) →
      TileCoord.phys z r ∈ st.readCoords ∨
        (z.1 ∈ st.remSlots ∧ (st.curSt.site z.1).kind = .coupled) := by
    intro h2
    by_cases hx : x ∈ T.U_phys
    · rw [dite_eq_left hx] at h2
      rcases Finset.mem_insert.mp h2 with h3 | h3
      · have hzx : z.1 = x := by injection h3 with h4; exact congrArg Subtype.val h4
        exact Or.inr ⟨hzx ▸ hx_mem, hzx ▸ hcoup⟩
      · exact Or.inl (hins rfl h3)
    · rw [dite_eq_right hx] at h2; exact Or.inl (hins rfl h2)
  by_cases hrev : T.isLate = true ∧ 1 ≤ s ∧ omegaNextFlip T ω x = true
  swap
  · rw [ite_eq_right hrev, advanceTileRecords_readCoords] at h
    exact (hread2 h).imp_right Or.inl
  rw [ite_eq_left hrev] at h
  have hread3 : TileCoord.phys z r ∈ (if hx : x ∈ T.U_phys then
        insert (TileCoord.phys ⟨x, hx⟩ ⟨0, Nat.sub_pos_of_lt T.hs_lt⟩)
          (insert (TileCoord.slot ⟨st.stepIdx, hk⟩) st.readCoords)
      else insert (TileCoord.slot ⟨st.stepIdx, hk⟩) st.readCoords) ∪
      (Finset.univ.filter fun c : TileCoord H.L T.numSlots T.U_phys (H.m - s) =>
        (match c with
          | .slot _ => false
          | .phys z _ => decide (z.1 ∈ (bfsCascade T.B_cap T.R0
              (st.curSt.activeSet \ st.curSt.pendingSet) st.savedSign
              (omegaFinalSign T st.savedSign ω) x).queried)) = true) := by
    by_cases hab : (bfsCascade T.B_cap T.R0 (st.curSt.activeSet \ st.curSt.pendingSet) st.savedSign
        (omegaFinalSign T st.savedSign ω) x).aborted = true
    · rw [ite_eq_left hab] at h; exact h
    · rw [ite_eq_right hab, advanceTileRecords_readCoords] at h; exact h
  rcases Finset.mem_union.mp hread3 with h2 | h2
  · exact (hread2 h2).imp_right Or.inl
  · have hq := of_decide_eq_true (Finset.mem_filter.mp h2).2
    rcases (bfsCascade_invariants T.B_cap T.R0 (le_trans (by norm_num) T.hB_ge) _ _ _ x).1 _ hq
      with h3 | h3
    · exact Or.inr (Or.inl ⟨h3 ▸ hx_mem, h3 ▸ hcoup⟩)
    · exact Or.inr (Or.inr ⟨⟨hrev.1, hrev.2.1⟩, h3⟩)

variable [FeedFam]

/-- Pending flags along the run are those of the entering stage state. -/
lemma runTilePrefix_pending (T : TileConfig P H s l) (st0 : GlobalStageState H.L)
    (initSign : Torus3D H.L → Bool) (A_pass : ℝ) (k : ℕ) (ω : TileOmega P H T) (i : Torus3D H.L) :
    ((runTilePrefix T st0 initSign A_pass k ω).curSt.site i).pending = (st0.site i).pending := by
  induction k with
  | zero =>
    change (if i ∈ T.preconvSet st0 then preconvertSite (FeedFam.mass T i * T.t) (st0.site i)
      else st0.site i).pending = _
    split_ifs
    · unfold preconvertSite; split_ifs <;> rfl
    · rfl
  | succ k ih => exact (stepTileExec_pending T A_pass ω _ i).trans ih

/-- **A physical coordinate read by the run belongs to a site that is active and not pending when
the tile starts; outside the late regime it is a slot of the tile.** -/
theorem runTilePrefix_phys_read (T : TileConfig P H s l) (st0 : GlobalStageState H.L)
    (initSign : Torus3D H.L → Bool) (A_pass : ℝ) (k : ℕ) (ω : TileOmega P H T)
    (z : {x // x ∈ T.U_phys}) (r : Fin (H.m - s))
    (h : TileCoord.phys z r ∈ (runTilePrefix T st0 initSign A_pass k ω).readCoords) :
    z.1 ∈ st0.activeSet \ st0.pendingSet ∧ (z.1 ∈ T.Q_tile ∨ (T.isLate = true ∧ 1 ≤ s)) := by
  induction k with
  | zero => simp [runTilePrefix, initTileExecState] at h
  | succ k ih =>
    set st := runTilePrefix T st0 initSign A_pass k ω with hst
    obtain ⟨hrem_sub, _, hact_sub, _, _⟩ :=
      runTilePrefix_structural_invariants T st0 initSign A_pass k ω
    have hact0 : ∀ i ∈ st.curSt.activeSet, i ∈ st0.activeSet := fun i hi => by
      have h1 := hact_sub hi
      change i ∈ (preconvertStateM T.t st0 (FeedFam.mass T) (T.preconvSet st0)).activeSet at h1
      rwa [preconvertStateM_activeSet] at h1
    have hpend : ∀ i ∈ st.curSt.activeSet, i ∈ st0.pendingSet → i ∈ st.curSt.pendingSet :=
      fun i hi hp => by
        simp only [GlobalStageState.pendingSet, GlobalStageState.activeSet, Finset.mem_filter,
          Finset.mem_univ, true_and] at hi hp ⊢
        exact ⟨hi, (runTilePrefix_pending T st0 initSign A_pass k ω i).trans hp.2⟩
    rcases stepTileExec_phys_read T A_pass ω st z r h with h1 | ⟨hzr, hzc⟩ | ⟨hlate, hz⟩
    · exact ih h1
    · have hzA : z.1 ∈ st.curSt.activeSet :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hzc]; decide⟩
      refine ⟨Finset.mem_sdiff.mpr ⟨hact0 _ hzA, fun hp => ?_⟩,
        Or.inl (List.mem_toFinset.mpr (hrem_sub _ hzr))⟩
      have hsep := runTilePrefix_coupled_guard_sep T st0 initSign A_pass k ω z.1 hzr hzc z.1
        (hpend _ hzA hp)
      rw [torusLinfDist_self] at hsep
      exact absurd hsep (Nat.not_lt_zero _)
    · obtain ⟨hzA, hzp⟩ := Finset.mem_sdiff.mp hz
      exact ⟨Finset.mem_sdiff.mpr ⟨hact0 _ hzA, fun hp => hzp (hpend _ hzA hp)⟩, Or.inr hlate⟩

/-- **The numerical failure event does not read coordinates of sites that are terminal or pending
at the start, nor, outside the late regime, of sites that are not slots of the tile.** -/
theorem tileNumFailEvent_dependsOnlyOn (T : TileConfig P H s l) (st0 : GlobalStageState H.L)
    (initSign : Torus3D H.L → Bool) (A_pass : ℝ)
    (B : Finset (TileCoord H.L T.numSlots T.U_phys (H.m - s)))
    (hslot : ∀ k, TileCoord.slot k ∉ B)
    (hB : ∀ (x : {x // x ∈ T.U_phys}) (r : Fin (H.m - s)), TileCoord.phys x r ∈ B →
      x.1 ∉ st0.activeSet \ st0.pendingSet ∨ (x.1 ∉ T.Q_tile ∧ ¬ (T.isLate = true ∧ 1 ≤ s))) :
    ResetGeom.dependsOnlyOn (Finset.univ \ B) (tileNumFailEvent T st0 initSign A_pass) := by
  intro ω₁ ω₂ hag
  have hrun : ∀ k, runTilePrefix T st0 initSign A_pass k ω₁ =
      runTilePrefix T st0 initSign A_pass k ω₂ := fun k =>
    (runTilePrefix_depends_on_readCoords T st0 initSign A_pass k ω₁ ω₂ fun c hc =>
      hag c (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hcB => by
        cases c with
        | slot j => exact hslot j hcB
        | phys x r =>
          obtain ⟨h1, h2⟩ := runTilePrefix_phys_read T st0 initSign A_pass k ω₁ x r hc
          rcases hB x r hcB with h3 | ⟨h3, h4⟩
          · exact h3 h1
          · exact h2.elim h3 h4⟩)).1
  simp only [tileNumFailEvent, Finset.mem_filter, Finset.mem_univ, true_and, hrun]

end

end Anderson3D.OrdinaryTile.GapACond
