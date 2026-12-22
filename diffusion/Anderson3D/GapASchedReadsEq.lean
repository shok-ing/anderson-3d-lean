import Anderson3D.GapLocSweep

/-!
# Part A, concrete schedule 8: the stored trial reads the coordinates of the exact trial

Two free runs of one tile whose stored data agree in the box (`GapLoc.DiscEq`) read the same tile
coordinates at every prefix (`readCoords_iterFree`).  Hence the stored trial, at any representative
energy, reads exactly what the exact first trial reads (`readCoords_locRun`).
-/

namespace Anderson3D.GapA.Sched

open Anderson3D Anderson3D.StageState Anderson3D.OrdinaryTile Anderson3D.GapA.Exec Anderson3D.GapLoc
open AndersonTools

noncomputable section

variable {P : ScaleParams} {H : HorizonConfig P} {s l : ℕ}

/-- Coordinates read after one step, from the position, the remaining slots, the kinds and the queried
set of the cascade at each slot. -/
def stepReads (T : TileConfig P H s l) (ω : TileOmega P H T) (i : ℕ) (stop : Bool)
    (rem : List (Torus3D H.L)) (rc : Finset (TileCoord H.L T.numSlots T.U_phys (H.m - s)))
    (kd : Torus3D H.L → SiteKind) (q : Torus3D H.L → Finset (Torus3D H.L)) :
    Finset (TileCoord H.L T.numSlots T.U_phys (H.m - s)) :=
  if hk : i < T.numSlots then
    if stop = true then rc else
      if hr : (omegaLehmer T ω ⟨i, hk⟩).val < rem.length then
        let x := rem[(omegaLehmer T ω ⟨i, hk⟩).val]'hr
        let read1 := insert (TileCoord.slot ⟨i, hk⟩) rc
        if kd x = .terminal then read1 else
          if kd x = .auxiliary ∨ T.allAux = true then read1 else
            let read2 := if hx : x ∈ T.U_phys then
              insert (TileCoord.phys ⟨x, hx⟩ ⟨0, Nat.sub_pos_of_lt T.hs_lt⟩) read1 else read1
            if T.isLate = true ∧ 1 ≤ s ∧ omegaNextFlip T ω x = true then
              read2 ∪ Finset.univ.filter fun c : TileCoord H.L T.numSlots T.U_phys (H.m - s) =>
                (match c with | .slot _ => false | .phys z _ => decide (z.1 ∈ q x)) = true
            else read2
      else insert (TileCoord.slot ⟨i, hk⟩) rc
  else rc

lemma stepReads_congr (T : TileConfig P H s l) (ω : TileOmega P H T) (i : ℕ) (stop : Bool)
    (rem : List (Torus3D H.L)) (rc : Finset (TileCoord H.L T.numSlots T.U_phys (H.m - s)))
    {kd kd' : Torus3D H.L → SiteKind} {q q' : Torus3D H.L → Finset (Torus3D H.L)}
    (hk : ∀ x ∈ rem, kd x = kd' x) (hq : ∀ x ∈ rem, q x = q' x) :
    stepReads T ω i stop rem rc kd q = stepReads T ω i stop rem rc kd' q' := by
  unfold stepReads
  by_cases h1 : i < T.numSlots
  swap
  · rw [dite_eq_right h1, dite_eq_right h1]
  rw [dite_eq_left h1, dite_eq_left h1]
  by_cases h3 : (omegaLehmer T ω ⟨i, h1⟩).val < rem.length
  swap
  · rw [dite_eq_right h3, dite_eq_right h3]
  rw [dite_eq_left h3, dite_eq_left h3]
  dsimp only
  rw [hk _ (List.getElem_mem h3), hq _ (List.getElem_mem h3)]

/-- `stepReads` is what a step reads. -/
theorem readCoords_step (T : TileConfig P H s l) (A_pass : ℝ) (ω : TileOmega P H T)
    (X : TileExecState P H T) :
    (stepTileExec T A_pass ω X).readCoords = stepReads T ω X.stepIdx X.stopped X.remSlots X.readCoords
      (fun x => (X.curSt.site x).kind) (fun x => (slotCascade T ω X x).queried) := by
  unfold stepTileExec stepReads
  dsimp only
  by_cases hk : X.stepIdx < T.numSlots
  swap
  · rw [dite_eq_right hk, dite_eq_right hk]
  rw [dite_eq_left hk, dite_eq_left hk]
  by_cases hstop : X.stopped = true
  · rw [ite_eq_left hstop, ite_eq_left hstop]
  rw [ite_eq_right hstop, ite_eq_right hstop]
  by_cases hrem : (omegaLehmer T ω ⟨X.stepIdx, hk⟩).val < X.remSlots.length
  swap
  · rw [dite_eq_right hrem, dite_eq_right hrem]
  rw [dite_eq_left hrem, dite_eq_left hrem]
  set x := X.remSlots[(omegaLehmer T ω ⟨X.stepIdx, hk⟩).val]'hrem
  by_cases hterm : (X.curSt.site x).kind = .terminal
  · rw [ite_eq_left hterm, ite_eq_left hterm]
  rw [ite_eq_right hterm, ite_eq_right hterm]
  by_cases haux : (X.curSt.site x).kind = .auxiliary ∨ T.allAux = true
  · rw [ite_eq_left haux, ite_eq_left haux, advanceTileRecords_readCoords]
  rw [ite_eq_right haux, ite_eq_right haux]
  by_cases hrev : T.isLate = true ∧ 1 ≤ s ∧ omegaNextFlip T ω x = true
  swap
  · rw [ite_eq_right hrev, ite_eq_right hrev, advanceTileRecords_readCoords]
  rw [ite_eq_left hrev, ite_eq_left hrev]
  by_cases hab : (bfsCascade T.B_cap T.R0 (X.curSt.activeSet \ X.curSt.pendingSet) X.savedSign
      (omegaFinalSign T X.savedSign ω) x).aborted = true
  · rw [ite_eq_left hab]; rfl
  · rw [ite_eq_right hab, advanceTileRecords_readCoords]; rfl

/-- **Runs with the same stored data in the box read the same coordinates.** -/
theorem readCoords_iterFree {T : TileConfig P H s l} {B : Finset (Torus3D H.L)} (hB : CascadeIn T B)
    (A_pass : ℝ) (ω : TileOmega P H T) {X Y : TileExecState P H T} (h : DiscEq T B X Y)
    (hrc : X.readCoords = Y.readCoords)
    (h0 : X.stepIdx = 0) (hst : X.stopped = X.spatialAlarm) (hrs : X.remSlots = T.slotList) (k : ℕ)
    (hk : k ≤ T.numSlots) :
    (iterFree T A_pass ω X k).readCoords = (iterFree T A_pass ω Y k).readCoords := by
  induction k with
  | zero => exact hrc
  | succ k ih =>
    have ih := ih (by omega)
    have D := discEq_iterFree hB A_pass ω h h0 hst hrs k (by omega)
    change (stepTileExec T A_pass ω (iterFree T A_pass ω X k)).readCoords =
      (stepTileExec T A_pass ω (iterFree T A_pass ω Y k)).readCoords
    rw [readCoords_step, readCoords_step, ← D.idx, ← D.rem, ← D.stop, ← ih]
    cases hal : (iterFree T A_pass ω X k).spatialAlarm
    · have S := slotInv_iterFree T A_pass ω X h0 hst hrs k (by omega) hal
      refine stepReads_congr T ω _ _ _ _ (fun x hx => ?_) fun x hx => ?_
      · exact (eraseExact_eq_iff.mp (D.site x (hB.tile (S.sub x hx)))).1
      · exact congrArg _ (D.cascade hB ω (S.sub x hx))
    · have hs := (iterFree_stopped T A_pass ω X hst k).trans hal
      unfold stepReads
      simp only [hs, ↓reduceIte]

/-- **The stored trial reads what the exact trial reads**, at every energy `e`. -/
theorem readCoords_locRun {T : TileConfig P H s l} {B : Finset (Torus3D H.L)} (hB : GuardIn T B)
    (A_pass : ℝ) (ω : TileOmega P H T) {st : GlobalStageState H.L} {m m' : Torus3D H.L → ℝ}
    {σ σ' : Torus3D H.L → Bool} {rec : Torus3D H.L → SiteData} (e : ℝ)
    (h : ∀ i ∈ B, eraseExact (st.site i) = eraseExact (rec i))
    (hm : ∀ i ∈ B, (st.site i).kind ≠ .terminal → m i = m' i) (hσ : ∀ i ∈ B, σ i = σ' i) :
    (runTileFreeM T st m σ A_pass T.numSlots ω).readCoords =
      (locRun T B e rec m' σ' A_pass T.numSlots ω).readCoords :=
  readCoords_iterFree hB.cascade A_pass ω (discEq_locInit hB e h hm hσ) rfl rfl rfl rfl
    T.numSlots le_rfl

/-- The same for the exact first trial of tile `k` and the stored records of the accumulator. -/
theorem readCoords_mainEndM {Ω : Type} {sch : SweepSchedule P H Ω s} {D : SweepLoc sch}
    (hD : SweepLocOK D) (k : Fin sch.nT) (ω : Ω) {acc : SweepAccM H.L sch.nT}
    {r : Torus3D H.L → SRec} (h : StoredEq sch acc r) (e : ℝ) :
    (mainEndM sch ω acc k).readCoords =
      (locRun (sch.cfg k) (D.B k) e (fun i => (r i).site) (fun i => (r i).mass)
        (fun i => D.sg (r i).site.a) sch.A_pass (sch.cfg k).numSlots (sch.seed k ω)).readCoords :=
  readCoords_locRun (hD.box k).main sch.A_pass (sch.seed k ω) e (fun i _ => h.site i)
    (fun i _ hk => h.mass i hk) fun i _ => by
      rw [hD.sign, (eraseExact_eq_iff.mp (h.site i)).2.1]

end

end Anderson3D.GapA.Sched
