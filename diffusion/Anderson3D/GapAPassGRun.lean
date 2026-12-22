import Anderson3D.GapAPassPre

/-!
# Part A: the run that also stops when the second Laplacian record is large

The stopping test bounds `recL` in the local Gram norm only. `GapAL.LNGood` bounds the second record
`recLN`, which controls the split energy. `runTilePrefixG` is `runTilePrefixK` with `¬ LNGood` added to
the stopping test. It is used in proofs only:

* `runTilePrefixG_unstopped`: an unstopped prefix is the prefix of `runTilePrefixK`, and it is good
  (`GapAL.prefixGood`).
* `runTilePrefixG_eq`: as long as all prefixes are `LNGood`, the two runs agree.
* `trialFailK_subset`: `trialFailK` lies in the numerical failure event of `runTilePrefixG` together
  with the event `lnFailK` that the second record of `runTilePrefixK` exceeds its inner level.
-/

namespace Anderson3D.OrdinaryTile

open scoped BigOperators ENNReal NNReal Matrix ComplexOrder Matrix.Norms.L2Operator
open Filter MeasureTheory Set Topology
open Anderson3D
open Anderson3D.StageState
open AndersonTools

noncomputable section

/-! ## 1. The step -/

open Classical in
/-- `checkStopThresholdsK` or a large second record. -/
def checkStopThresholdsG {P : ScaleParams} {H : HorizonConfig P} {s l : ℕ} (T : TileConfig P H s l)
    (K : Finset (Torus3D H.L)) (A_pass : ℝ) (st : TileExecState P H T) : Bool :=
  checkStopThresholdsK T K A_pass st || decide (¬ GapAL.LNGood T st)

/-- `advanceTileRecordsK` with the test `checkStopThresholdsG`. -/
def advanceTileRecordsG {P : ScaleParams} {H : HorizonConfig P} {s l : ℕ} (T : TileConfig P H s l)
    (K : Finset (Torus3D H.L)) (A_pass : ℝ) (st preNext : TileExecState P H T) (V_del : Finset (PortIdx T))
    (isFar : Torus3D H.L → Torus3D H.L → Bool) : TileExecState P H T :=
  let stNew := preNext.curSt
  let ΔW : Torus3D H.L → Torus3D H.L → ℂ := fun i j =>
    if i ∈ stNew.activeSet ∧ j ∈ stNew.activeSet then
      torusSpatialWeight H.L i j * (tilePhysW T preNext i j - tilePhysW T st i j)
    else 0
  let ΔU : Torus3D H.L → ℂ := fun i =>
    if i ∈ stNew.activeSet then tileDiagU T preNext i - tileDiagU T st i else 0
  let ΔH : Torus3D H.L → ℝ := fun i =>
    if i ∈ stNew.activeSet then
      TrialUpdates.rowFourthSumH (tilePhysH T preNext) i - TrialUpdates.rowFourthSumH (tilePhysH T st) i
    else 0
  let ΔS : Torus3D H.L → ℝ := fun i =>
    if i ∈ stNew.activeSet then
      TrialUpdates.weightedDefectS (tilePhysH T preNext) (tileDiagU T preNext) i -
        TrialUpdates.weightedDefectS (tilePhysH T st) (tileDiagU T st) i
    else 0
  let ΔJ := localJIncrement T st preNext V_del
  let ΔL := localLIncrement T st preNext V_del
  let ΔG : Torus3D H.L → Torus3D H.L → ℂ := fun i j => preNext.fullG i j - st.fullG i j
  let nextState : TileExecState P H T :=
    { preNext with
      recW := fun i j => st.recW i j + ΔW i j
      recU := fun i => st.recU i + ΔU i
      recH := fun i => st.recH i + ΔH i
      recS := fun i => st.recS i + ΔS i
      recJ := st.recJ + ΔJ
      recL := st.recL + ΔL
      recPassUnw := fun i j => st.recPassUnw i j + ΔG i j
      recPassWtd := fun i j => st.recPassWtd i j +
        if i ∈ st.curSt.activeSet ∨ j ∈ st.curSt.activeSet then
          torusSpatialWeight H.L i j * ΔG i j else 0
      recPassUnwFar := fun i j => st.recPassUnwFar i j + if isFar i j then ΔG i j else 0
      recPassWtdFar := fun i j => st.recPassWtdFar i j +
        if isFar i j ∧ (i ∈ st.curSt.activeSet ∨ j ∈ st.curSt.activeSet) then
          torusSpatialWeight H.L i j * ΔG i j else 0 }
  { nextState with stopped := checkStopThresholdsG T K A_pass nextState }

@[simp] lemma advanceTileRecordsG_stepIdx {P : ScaleParams} {H : HorizonConfig P} {s l : ℕ}
    (T : TileConfig P H s l) {K : Finset (Torus3D H.L)} (A_pass : ℝ) (st preNext : TileExecState P H T)
    (V_del : Finset (PortIdx T)) (isFar : Torus3D H.L → Torus3D H.L → Bool) :
    (advanceTileRecordsG T K A_pass st preNext V_del isFar).stepIdx = preNext.stepIdx := rfl

@[simp] lemma advanceTileRecordsG_remSlots {P : ScaleParams} {H : HorizonConfig P} {s l : ℕ}
    (T : TileConfig P H s l) {K : Finset (Torus3D H.L)} (A_pass : ℝ) (st preNext : TileExecState P H T)
    (V_del : Finset (PortIdx T)) (isFar : Torus3D H.L → Torus3D H.L → Bool) :
    (advanceTileRecordsG T K A_pass st preNext V_del isFar).remSlots = preNext.remSlots := rfl

@[simp] lemma advanceTileRecordsG_readCoords {P : ScaleParams} {H : HorizonConfig P} {s l : ℕ}
    (T : TileConfig P H s l) {K : Finset (Torus3D H.L)} (A_pass : ℝ) (st preNext : TileExecState P H T)
    (V_del : Finset (PortIdx T)) (isFar : Torus3D H.L → Torus3D H.L → Bool) :
    (advanceTileRecordsG T K A_pass st preNext V_del isFar).readCoords = preNext.readCoords := rfl

@[simp] lemma advanceTileRecordsG_marksSet {P : ScaleParams} {H : HorizonConfig P} {s l : ℕ}
    (T : TileConfig P H s l) {K : Finset (Torus3D H.L)} (A_pass : ℝ) (st preNext : TileExecState P H T)
    (V_del : Finset (PortIdx T)) (isFar : Torus3D H.L → Torus3D H.L → Bool) :
    (advanceTileRecordsG T K A_pass st preNext V_del isFar).marksSet = preNext.marksSet := rfl

@[simp] lemma advanceTileRecordsG_spatialAlarm {P : ScaleParams} {H : HorizonConfig P} {s l : ℕ}
    (T : TileConfig P H s l) {K : Finset (Torus3D H.L)} (A_pass : ℝ) (st preNext : TileExecState P H T)
    (V_del : Finset (PortIdx T)) (isFar : Torus3D H.L → Torus3D H.L → Bool) :
    (advanceTileRecordsG T K A_pass st preNext V_del isFar).spatialAlarm = preNext.spatialAlarm := rfl

/-- **One step of the run that also stops when the second record is large.** The body is that of `stepTileExecK`. -/
def stepTileExecG {P : ScaleParams} {H : HorizonConfig P} {s l : ℕ} (T : TileConfig P H s l)
    (K : Finset (Torus3D H.L)) (A_pass : ℝ) (ω : TileOmega P H T) (st : TileExecState P H T) : TileExecState P H T :=
  if hk : st.stepIdx < T.numSlots then
    if st.stopped then { st with stepIdx := st.stepIdx + 1 }
    else
      let kFin : Fin T.numSlots := ⟨st.stepIdx, hk⟩
      let c_k := omegaLehmer T ω kFin
      let ξ_k := omegaAuxBit T ω kFin
      let read1 := insert (TileCoord.slot kFin) st.readCoords
      if hrem : c_k.val < st.remSlots.length then
        let x := st.remSlots[c_k.val]'hrem
        let rem' := st.remSlots.eraseIdx c_k.val
        let sx := st.curSt.site x
        let bitPortX : Finset (PortIdx T) :=
          Finset.univ.filter fun p : PortIdx T => portSite T p = x ∧ portIsBit T p = true
        if sx.kind = .terminal then
          { st with stepIdx := st.stepIdx + 1, remSlots := rem', readCoords := read1 }
        else if sx.kind = .auxiliary ∨ T.allAux then
          let upd := auxSlotUpdate P T.t sx ξ_k (st.fullG x x)
          let sd' := upd.1; let δy := upd.2.1
          let dZ : Torus3D H.L → ℂ := fun z => if z = x then δy else 0
          let preNext : TileExecState P H T :=
            { st with
              stepIdx := st.stepIdx + 1, remSlots := rem',
              curSt := { st.curSt with site := fun i => if i = x then sd' else st.curSt.site i },
              portMass := fun i => if i = x then P.q else st.portMass i,
              editedSet := insert x st.editedSet,
              cumDiagShift := fun i => st.cumDiagShift i + dZ i,
              fullG := woodburyUpdateRes st.fullG {x} dZ, readCoords := read1 }
          advanceTileRecordsG T K A_pass st preNext bitPortX (fun _ _ => true)
        else
          let f_next := omegaNextFlip T ω x
          let read2 := if hx : x ∈ T.U_phys then
            insert (TileCoord.phys ⟨x, hx⟩ ⟨0, Nat.sub_pos_of_lt T.hs_lt⟩) read1 else read1
          if T.isLate ∧ 1 ≤ s ∧ f_next = true then
            let eligible := st.curSt.activeSet \ st.curSt.pendingSet
            let finSign := omegaFinalSign T st.savedSign ω
            let cs := bfsCascade T.B_cap T.R0 eligible st.savedSign finSign x
            let physReads : Finset (TileCoord H.L T.numSlots T.U_phys (H.m - s)) :=
              Finset.univ.filter fun c =>
                (match c with | .slot _ => false | .phys z _ => decide (z.1 ∈ cs.queried)) = true
            let read3 := read2 ∪ physReads
            if cs.aborted then
              { st with
                stepIdx := st.stepIdx + 1, remSlots := rem',
                spatialAlarm := true, stopped := true, readCoords := read3 }
            else
              let Z := cs.queried
              let dZ : Torus3D H.L → ℂ := fun z =>
                if z ∈ Z then
                  ((P.σ * Anderson3D.signVal (finSign z) : ℝ) : ℂ) - tilePhysDiag T st z
                else 0
              let marks' := st.marksSet ∪ cs.marked
              let siteNew : Torus3D H.L → SiteData := fun i =>
                if i ∈ Z then
                  { (st.curSt.site i) with
                    kind := .terminal, a := P.σ * Anderson3D.signVal (finSign i),
                    clockIdx := H.m }
                else st.curSt.site i
              let V_Z : Finset (PortIdx T) :=
                Finset.univ.filter fun p : PortIdx T => portSite T p ∈ Z ∧ 0 < tilePortMass2 T st p
              let preNext : TileExecState P H T :=
                { st with
                  stepIdx := st.stepIdx + 1, remSlots := rem',
                  curSt := { st.curSt with site := siteNew },
                  portMass := fun i => if i ∈ Z then 0 else st.portMass i,
                  editedSet := st.editedSet ∪ Z,
                  cumDiagShift := fun i => st.cumDiagShift i + dZ i,
                  fullG := woodburyUpdateRes st.fullG Z dZ,
                  marksSet := marks', spatialAlarm := checkSpatialAlarm T marks',
                  readCoords := read3 }
              let isFar : Torus3D H.L → Torus3D H.L → Bool := fun i j =>
                decide (T.Ralarm < 10 * ResetGeom.torusLinfDist H.L i x ∧
                  T.Ralarm < 10 * ResetGeom.torusLinfDist H.L j x)
              advanceTileRecordsG T K A_pass st preNext V_Z isFar
          else
            let upd := coupledSlotUpdate P H s sx (st.savedSign x) f_next
            let sd' := upd.1; let δy := upd.2.1; let Δ := upd.2.2.1; let s' := upd.2.2.2
            let dZ : Torus3D H.L → ℂ := fun z => if z = x then δy else 0
            let preNext : TileExecState P H T :=
              { st with
                stepIdx := st.stepIdx + 1, remSlots := rem',
                curSt := { st.curSt with site := fun i => if i = x then sd' else st.curSt.site i },
                portMass := fun i => if i = x then P.q else st.portMass i,
                sqrtA := fun i => if i = x then st.sqrtA x / (1 - (Δ : ℂ) * sx.rExact) else st.sqrtA i,
                savedSign := fun i => if i = x then s' else st.savedSign i,
                editedSet := insert x st.editedSet,
                cumDiagShift := fun i => st.cumDiagShift i + dZ i,
                fullG := woodburyUpdateRes st.fullG {x} dZ, readCoords := read2 }
            advanceTileRecordsG T K A_pass st preNext bitPortX (fun _ _ => true)
      else { st with stepIdx := st.stepIdx + 1, readCoords := read1 }
  else { st with stepIdx := st.stepIdx + 1 }

lemma stepTileExecG_stepIdx {P : ScaleParams} {H : HorizonConfig P} {s l : ℕ}
    (T : TileConfig P H s l) {K : Finset (Torus3D H.L)} (A_pass : ℝ) (ω : TileOmega P H T) (st : TileExecState P H T) :
    (stepTileExecG T K A_pass ω st).stepIdx = st.stepIdx + 1 := by
  unfold stepTileExecG
  by_cases hk : st.stepIdx < T.numSlots
  · simp only [hk, ↓reduceDIte]
    cases hstop : st.stopped
    · simp only [Bool.false_eq_true, ↓reduceIte]
      by_cases hrem : (omegaLehmer T ω ⟨st.stepIdx, hk⟩).val < st.remSlots.length
      · simp only [hrem, ↓reduceDIte]
        by_cases hterm : (st.curSt.site (st.remSlots[(omegaLehmer T ω ⟨st.stepIdx, hk⟩).val]'hrem)).kind = .terminal
        · simp only [hterm, ↓reduceIte]
        · simp only [hterm, ↓reduceIte]
          by_cases haux : (st.curSt.site (st.remSlots[(omegaLehmer T ω ⟨st.stepIdx, hk⟩).val]'hrem)).kind = .auxiliary ∨ T.allAux = true
          · simp only [haux, ↓reduceIte, advanceTileRecordsG_stepIdx]
          · simp only [haux, ↓reduceIte]
            by_cases hrev : T.isLate = true ∧ 1 ≤ s ∧ omegaNextFlip T ω (st.remSlots[(omegaLehmer T ω ⟨st.stepIdx, hk⟩).val]'hrem) = true
            · simp only [hrev, and_self, ↓reduceIte]
              cases hab : (bfsCascade T.B_cap T.R0 (st.curSt.activeSet \ st.curSt.pendingSet) st.savedSign
                  (omegaFinalSign T st.savedSign ω) (st.remSlots[(omegaLehmer T ω ⟨st.stepIdx, hk⟩).val]'hrem)).aborted <;>
                simp
            · simp only [hrev, ↓reduceIte, advanceTileRecordsG_stepIdx]
      · simp only [hrem, ↓reduceDIte]
    · simp only [↓reduceIte]
  · simp only [hk, ↓reduceDIte]

lemma stepTileExecG_stopped_true {P : ScaleParams} {H : HorizonConfig P} {s l : ℕ}
    (T : TileConfig P H s l) {K : Finset (Torus3D H.L)} (A_pass : ℝ) (ω : TileOmega P H T) (st : TileExecState P H T)
    (hstop : st.stopped = true) :
    stepTileExecG T K A_pass ω st = { st with stepIdx := st.stepIdx + 1 } := by
  unfold stepTileExecG
  by_cases hk : st.stepIdx < T.numSlots
  · simp [hk, hstop]
  · simp [hk]

lemma stepTileExecG_readCoords_subset {P : ScaleParams} {H : HorizonConfig P} {s l : ℕ}
    (T : TileConfig P H s l) {K : Finset (Torus3D H.L)} (A_pass : ℝ) (ω : TileOmega P H T) (st : TileExecState P H T) :
    st.readCoords ⊆ (stepTileExecG T K A_pass ω st).readCoords := by
  unfold stepTileExecG
  by_cases hk : st.stepIdx < T.numSlots
  · simp only [hk, ↓reduceDIte]
    cases hstop : st.stopped
    · simp only [Bool.false_eq_true, ↓reduceIte]
      by_cases hrem : (omegaLehmer T ω ⟨st.stepIdx, hk⟩).val < st.remSlots.length
      · simp only [hrem, ↓reduceDIte]
        by_cases hterm : (st.curSt.site (st.remSlots[(omegaLehmer T ω ⟨st.stepIdx, hk⟩).val]'hrem)).kind = .terminal
        · simp only [hterm, ↓reduceIte]; exact Finset.subset_insert _ _
        · simp only [hterm, ↓reduceIte]
          by_cases haux : (st.curSt.site (st.remSlots[(omegaLehmer T ω ⟨st.stepIdx, hk⟩).val]'hrem)).kind = .auxiliary ∨ T.allAux = true
          · simp only [haux, ↓reduceIte, advanceTileRecordsG_readCoords]; exact Finset.subset_insert _ _
          · simp only [haux, ↓reduceIte]
            have hsub2 : st.readCoords ⊆
                if hx : st.remSlots[(omegaLehmer T ω ⟨st.stepIdx, hk⟩).val]'hrem ∈ T.U_phys then
                  insert (TileCoord.phys ⟨_, hx⟩ ⟨0, Nat.sub_pos_of_lt T.hs_lt⟩)
                    (insert (TileCoord.slot ⟨st.stepIdx, hk⟩) st.readCoords)
                else insert (TileCoord.slot ⟨st.stepIdx, hk⟩) st.readCoords := by
              split_ifs
              · exact Finset.Subset.trans (Finset.subset_insert _ _) (Finset.subset_insert _ _)
              · exact Finset.subset_insert _ _
            by_cases hrev : T.isLate = true ∧ 1 ≤ s ∧ omegaNextFlip T ω (st.remSlots[(omegaLehmer T ω ⟨st.stepIdx, hk⟩).val]'hrem) = true
            · simp only [hrev, and_self, ↓reduceIte]
              cases hab : (bfsCascade T.B_cap T.R0 (st.curSt.activeSet \ st.curSt.pendingSet) st.savedSign
                  (omegaFinalSign T st.savedSign ω) (st.remSlots[(omegaLehmer T ω ⟨st.stepIdx, hk⟩).val]'hrem)).aborted
              · simp only [Bool.false_eq_true, ↓reduceIte, advanceTileRecordsG_readCoords]
                exact Finset.Subset.trans hsub2 Finset.subset_union_left
              · simp only [↓reduceIte]
                exact Finset.Subset.trans hsub2 Finset.subset_union_left
            · simp only [hrev, ↓reduceIte, advanceTileRecordsG_readCoords]; exact hsub2
      · simp only [hrem, ↓reduceDIte]; exact Finset.subset_insert _ _
    · simp only [↓reduceIte]; exact Finset.Subset.refl _
  · simp only [hk, ↓reduceDIte]; exact Finset.Subset.refl _

lemma stepTileExecG_slot_mem_readCoords {P : ScaleParams} {H : HorizonConfig P} {s l : ℕ}
    (T : TileConfig P H s l) {K : Finset (Torus3D H.L)} (A_pass : ℝ) (ω : TileOmega P H T) (st : TileExecState P H T)
    (hk : st.stepIdx < T.numSlots) (hstop : st.stopped = false) :
    TileCoord.slot ⟨st.stepIdx, hk⟩ ∈ (stepTileExecG T K A_pass ω st).readCoords := by
  unfold stepTileExecG
  simp only [hk, ↓reduceDIte, hstop, Bool.false_eq_true, ↓reduceIte]
  by_cases hrem : (omegaLehmer T ω ⟨st.stepIdx, hk⟩).val < st.remSlots.length
  · simp only [hrem, ↓reduceDIte]
    by_cases hterm : (st.curSt.site (st.remSlots[(omegaLehmer T ω ⟨st.stepIdx, hk⟩).val]'hrem)).kind = .terminal
    · simp only [hterm, ↓reduceIte]; exact Finset.mem_insert_self _ _
    · simp only [hterm, ↓reduceIte]
      by_cases haux : (st.curSt.site (st.remSlots[(omegaLehmer T ω ⟨st.stepIdx, hk⟩).val]'hrem)).kind = .auxiliary ∨ T.allAux = true
      · simp only [haux, ↓reduceIte, advanceTileRecordsG_readCoords]; exact Finset.mem_insert_self _ _
      · simp only [haux, ↓reduceIte]
        have hmem2 : TileCoord.slot ⟨st.stepIdx, hk⟩ ∈
            if hx : st.remSlots[(omegaLehmer T ω ⟨st.stepIdx, hk⟩).val]'hrem ∈ T.U_phys then
              insert (TileCoord.phys ⟨_, hx⟩ ⟨0, Nat.sub_pos_of_lt T.hs_lt⟩)
                (insert (TileCoord.slot ⟨st.stepIdx, hk⟩) st.readCoords)
            else insert (TileCoord.slot ⟨st.stepIdx, hk⟩) st.readCoords := by
          split_ifs
          · exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
          · exact Finset.mem_insert_self _ _
        by_cases hrev : T.isLate = true ∧ 1 ≤ s ∧ omegaNextFlip T ω (st.remSlots[(omegaLehmer T ω ⟨st.stepIdx, hk⟩).val]'hrem) = true
        · simp only [hrev, and_self, ↓reduceIte]
          cases hab : (bfsCascade T.B_cap T.R0 (st.curSt.activeSet \ st.curSt.pendingSet) st.savedSign
              (omegaFinalSign T st.savedSign ω) (st.remSlots[(omegaLehmer T ω ⟨st.stepIdx, hk⟩).val]'hrem)).aborted
          · simp only [Bool.false_eq_true, ↓reduceIte, advanceTileRecordsG_readCoords]; exact Finset.mem_union_left _ hmem2
          · simp only [↓reduceIte]; exact Finset.mem_union_left _ hmem2
        · simp only [hrev, ↓reduceIte, advanceTileRecordsG_readCoords]; exact hmem2
  · simp only [hrem, ↓reduceDIte]; exact Finset.mem_insert_self _ _

lemma stepTileExecG_nextFlip_mem_readCoords {P : ScaleParams} {H : HorizonConfig P} {s l : ℕ}
    (T : TileConfig P H s l) {K : Finset (Torus3D H.L)} (A_pass : ℝ) (ω : TileOmega P H T) (st : TileExecState P H T)
    (hk : st.stepIdx < T.numSlots) (hstop : st.stopped = false)
    (hrem : (omegaLehmer T ω ⟨st.stepIdx, hk⟩).val < st.remSlots.length)
    (hterm : (st.curSt.site (st.remSlots[(omegaLehmer T ω ⟨st.stepIdx, hk⟩).val]'hrem)).kind ≠ .terminal)
    (haux : ¬((st.curSt.site (st.remSlots[(omegaLehmer T ω ⟨st.stepIdx, hk⟩).val]'hrem)).kind = .auxiliary ∨ T.allAux = true))
    (hx : st.remSlots[(omegaLehmer T ω ⟨st.stepIdx, hk⟩).val]'hrem ∈ T.U_phys) :
    TileCoord.phys ⟨_, hx⟩ ⟨0, Nat.sub_pos_of_lt T.hs_lt⟩ ∈ (stepTileExecG T K A_pass ω st).readCoords := by
  unfold stepTileExecG
  simp only [hk, ↓reduceDIte, hstop, Bool.false_eq_true, ↓reduceIte, hrem, hterm, haux, hx]
  by_cases hrev : T.isLate = true ∧ 1 ≤ s ∧ omegaNextFlip T ω (st.remSlots[(omegaLehmer T ω ⟨st.stepIdx, hk⟩).val]'hrem) = true
  · simp only [hrev, and_self, ↓reduceIte]
    cases hab : (bfsCascade T.B_cap T.R0 (st.curSt.activeSet \ st.curSt.pendingSet) st.savedSign
        (omegaFinalSign T st.savedSign ω) (st.remSlots[(omegaLehmer T ω ⟨st.stepIdx, hk⟩).val]'hrem)).aborted
    · simp only [Bool.false_eq_true, ↓reduceIte, advanceTileRecordsG_readCoords]
      exact Finset.mem_union_left _ (Finset.mem_insert_self _ _)
    · simp only [↓reduceIte]; exact Finset.mem_union_left _ (Finset.mem_insert_self _ _)
  · simp only [hrev, ↓reduceIte, advanceTileRecordsG_readCoords]; exact Finset.mem_insert_self _ _

lemma stepTileExecG_cascade_mem_readCoords {P : ScaleParams} {H : HorizonConfig P} {s l : ℕ}
    (T : TileConfig P H s l) {K : Finset (Torus3D H.L)} (A_pass : ℝ) (ω : TileOmega P H T) (st : TileExecState P H T)
    (hk : st.stepIdx < T.numSlots) (hstop : st.stopped = false)
    (hrem : (omegaLehmer T ω ⟨st.stepIdx, hk⟩).val < st.remSlots.length)
    (hterm : (st.curSt.site (st.remSlots[(omegaLehmer T ω ⟨st.stepIdx, hk⟩).val]'hrem)).kind ≠ .terminal)
    (haux : ¬((st.curSt.site (st.remSlots[(omegaLehmer T ω ⟨st.stepIdx, hk⟩).val]'hrem)).kind = .auxiliary ∨ T.allAux = true))
    (hrev : T.isLate = true ∧ 1 ≤ s ∧ omegaNextFlip T ω (st.remSlots[(omegaLehmer T ω ⟨st.stepIdx, hk⟩).val]'hrem) = true)
    (z : Torus3D H.L) (hzu : z ∈ T.U_phys) (r : Fin (H.m - s))
    (hz : z ∈ (bfsCascade T.B_cap T.R0 (st.curSt.activeSet \ st.curSt.pendingSet) st.savedSign
        (omegaFinalSign T st.savedSign ω) (st.remSlots[(omegaLehmer T ω ⟨st.stepIdx, hk⟩).val]'hrem)).queried) :
    TileCoord.phys ⟨z, hzu⟩ r ∈ (stepTileExecG T K A_pass ω st).readCoords := by
  unfold stepTileExecG
  simp only [hk, ↓reduceDIte, hstop, Bool.false_eq_true, ↓reduceIte, hrem, hterm, haux, hrev, and_self]
  cases hab : (bfsCascade T.B_cap T.R0 (st.curSt.activeSet \ st.curSt.pendingSet) st.savedSign
      (omegaFinalSign T st.savedSign ω) (st.remSlots[(omegaLehmer T ω ⟨st.stepIdx, hk⟩).val]'hrem)).aborted
  · simp only [Bool.false_eq_true, ↓reduceIte, advanceTileRecordsG_readCoords]
    exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hz]⟩)
  · simp only [↓reduceIte]
    exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hz]⟩)

theorem stepTileExecG_stopped_increments_zero {P : ScaleParams} {H : HorizonConfig P} {s l : ℕ} (T : TileConfig P H s l) {K : Finset (Torus3D H.L)} (A_pass : ℝ) (ω : TileOmega P H T)
    (st : TileExecState P H T) (hstop : st.stopped = true) :
    let st' := stepTileExecG T K A_pass ω st
    st'.stopped = true ∧
    st'.recW = st.recW ∧ st'.recU = st.recU ∧ st'.recH = st.recH ∧ st'.recS = st.recS ∧
    st'.recJ = st.recJ ∧ st'.recL = st.recL ∧
    st'.recPassUnw = st.recPassUnw ∧ st'.recPassWtd = st.recPassWtd ∧
    st'.recPassUnwFar = st.recPassUnwFar ∧ st'.recPassWtdFar = st.recPassWtdFar := by
  intro st'
  have heq : st' = { st with stepIdx := st.stepIdx + 1 } := stepTileExecG_stopped_true T A_pass ω st hstop
  simp [heq, hstop]

lemma stepTileExecG_stopped_false_of_succ {P : ScaleParams} {H : HorizonConfig P} {s l : ℕ} (T : TileConfig P H s l) {K : Finset (Torus3D H.L)} (A_pass : ℝ) (ω : TileOmega P H T)
    (st : TileExecState P H T) (h : (stepTileExecG T K A_pass ω st).stopped = false) :
    st.stopped = false := by
  cases hs : st.stopped
  · rfl
  · have := (stepTileExecG_stopped_increments_zero T (K := K) A_pass ω st hs).1
    rw [h] at this; exact Bool.noConfusion this

lemma stepTileExecG_one_step_invariants {P : ScaleParams} {H : HorizonConfig P} {s l : ℕ} (T : TileConfig P H s l) {K : Finset (Torus3D H.L)} (A_pass : ℝ)
    (ω : TileOmega P H T) (st : TileExecState P H T)
    (hS_prev : st.stopped = false → ∀ i ∈ T.Q_test, st.recS i < T.t ^ (T.rExp - P.d_col / 2)) :
    let st' := stepTileExecG T K A_pass ω st
    (∀ y ∈ st'.remSlots, y ∈ st.remSlots) ∧
    st.marksSet ⊆ st'.marksSet ∧
    (∀ i, (st'.curSt.site i).kind = .coupled → (st.curSt.site i).kind = .coupled) ∧
    st'.curSt.activeSet ⊆ st.curSt.activeSet ∧
    st'.curSt.pendingSet ⊆ st.curSt.pendingSet ∧
    (st.spatialAlarm = checkSpatialAlarm T st.marksSet → st'.stopped = false →
      st'.spatialAlarm = checkSpatialAlarm T st'.marksSet) ∧
    (st'.stopped = false →
      (∀ i ∈ st'.curSt.activeSet,
        st'.recS i - st.recS i =
          TrialUpdates.weightedDefectS (tilePhysH T st') (tileDiagU T st') i -
            TrialUpdates.weightedDefectS (tilePhysH T st) (tileDiagU T st) i) ∧
      (∀ i ∈ T.Q_test, st'.recS i < T.t ^ (T.rExp - P.d_col / 2))) ∧
    (∀ (hk : st.stepIdx < T.numSlots) (_hrem : (omegaLehmer T ω ⟨st.stepIdx, hk⟩).val < st.remSlots.length),
      st.stopped = false → st'.remSlots = st.remSlots.eraseIdx (omegaLehmer T ω ⟨st.stepIdx, hk⟩).val) := by
  intro st'
  have hadv : ∀ (preNext : TileExecState P H T) (V_del : Finset (PortIdx T))
      (isFar : Torus3D H.L → Torus3D H.L → Bool),
      let r := advanceTileRecordsG T K A_pass st preNext V_del isFar
      r.stopped = false →
        (∀ i ∈ r.curSt.activeSet,
          r.recS i - st.recS i =
            TrialUpdates.weightedDefectS (tilePhysH T r) (tileDiagU T r) i -
              TrialUpdates.weightedDefectS (tilePhysH T st) (tileDiagU T st) i) ∧
        (∀ i ∈ T.Q_test, r.recS i < T.t ^ (T.rExp - P.d_col / 2)) := by
    intro preNext V_del isFar r hr
    refine ⟨fun i hi => by
      have hi' : i ∈ preNext.curSt.activeSet := hi
      change st.recS i + (if i ∈ preNext.curSt.activeSet then
        TrialUpdates.weightedDefectS (tilePhysH T preNext) (tileDiagU T preNext) i -
          TrialUpdates.weightedDefectS (tilePhysH T st) (tileDiagU T st) i else 0) - st.recS i = _
      rw [ite_eq_left hi']; change _ = TrialUpdates.weightedDefectS (tilePhysH T preNext) (tileDiagU T preNext) i -
        TrialUpdates.weightedDefectS (tilePhysH T st) (tileDiagU T st) i; ring, fun i hi => ?_⟩
    have hchk : checkStopThresholdsG T K A_pass _ = false := hr
    replace hchk := (Bool.or_eq_false_iff.mp hchk).1
    unfold checkStopThresholdsK at hchk
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not] at hchk
    have hS := hchk.1.1.1.2; push Not at hS; exact hS i hi
  dsimp only [st']; unfold stepTileExecG
  by_cases hk : st.stepIdx < T.numSlots
  · simp only [hk, ↓reduceDIte]
    cases hstop : st.stopped
    · simp only [Bool.false_eq_true, ↓reduceIte]
      by_cases hrem : (omegaLehmer T ω ⟨st.stepIdx, hk⟩).val < st.remSlots.length
      · simp only [hrem, ↓reduceDIte]
        set x₀ := st.remSlots[(omegaLehmer T ω ⟨st.stepIdx, hk⟩).val]'hrem
        have her : ∀ y ∈ st.remSlots.eraseIdx (omegaLehmer T ω ⟨st.stepIdx, hk⟩).val, y ∈ st.remSlots :=
          fun y hy => (List.eraseIdx_sublist _ _).subset hy
        by_cases hterm : (st.curSt.site x₀).kind = .terminal
        · simp only [x₀, hterm, ↓reduceIte]
          refine ⟨her, Finset.Subset.refl _, fun _ h => h, Finset.Subset.refl _, Finset.Subset.refl _,
            fun ha _ => ha, fun _ => ⟨fun i _ => ?_, hS_prev hstop⟩, by simp⟩
          change st.recS i - st.recS i =
            TrialUpdates.weightedDefectS (tilePhysH T st) (tileDiagU T st) i -
              TrialUpdates.weightedDefectS (tilePhysH T st) (tileDiagU T st) i
          ring
        · simp only [x₀, hterm, ↓reduceIte]
          by_cases haux : (st.curSt.site x₀).kind = .auxiliary ∨ T.allAux = true
          · simp only [x₀, haux, ↓reduceIte, advanceTileRecordsG_remSlots, advanceTileRecordsG_marksSet,
              advanceTileRecordsG_spatialAlarm]
            have hkp : ∀ i,
                (if i = x₀ then (auxSlotUpdate P T.t (st.curSt.site x₀) (omegaAuxBit T ω ⟨st.stepIdx, hk⟩) (st.fullG x₀ x₀)).1
                  else st.curSt.site i).kind = (st.curSt.site i).kind ∧
                (if i = x₀ then (auxSlotUpdate P T.t (st.curSt.site x₀) (omegaAuxBit T ω ⟨st.stepIdx, hk⟩) (st.fullG x₀ x₀)).1
                  else st.curSt.site i).pending = (st.curSt.site i).pending := fun i => by
              by_cases hi : i = x₀ <;> simp [hi, auxSlotUpdate]
            exact ⟨her, Finset.Subset.refl _, fun i hi => by simpa [advanceTileRecordsG, x₀, (hkp i).1] using hi,
              fun i hi => by simpa [advanceTileRecordsG, GlobalStageState.activeSet, x₀, (hkp i).1] using hi,
              fun i hi => by simpa [advanceTileRecordsG, GlobalStageState.pendingSet, x₀, (hkp i).1, (hkp i).2] using hi,
              fun ha _ => ha, hadv _ _ _, by simp⟩
          · simp only [x₀, haux, ↓reduceIte]
            by_cases hrev : T.isLate = true ∧ 1 ≤ s ∧ omegaNextFlip T ω x₀ = true
            · simp only [x₀, hrev, and_self, ↓reduceIte]
              set cs := bfsCascade T.B_cap T.R0 (st.curSt.activeSet \ st.curSt.pendingSet) st.savedSign
                (omegaFinalSign T st.savedSign ω) x₀
              cases hab : cs.aborted
              · simp only [cs, x₀, Bool.false_eq_true, ↓reduceIte, advanceTileRecordsG_remSlots,
                  advanceTileRecordsG_marksSet, advanceTileRecordsG_spatialAlarm]
                refine ⟨her, Finset.subset_union_left, fun i hi => ?_, fun i hi => ?_, fun i hi => ?_,
                  by simp, hadv _ _ _, by simp⟩
                · simp only [advanceTileRecordsG] at hi
                  by_cases hiq : i ∈ cs.queried
                  · simp [cs, x₀, hiq] at hi
                  · simpa [cs, x₀, hiq] using hi
                · rw [GlobalStageState.activeSet, Finset.mem_filter] at hi ⊢
                  refine ⟨Finset.mem_univ _, ?_⟩
                  have hne := hi.2; dsimp only [advanceTileRecordsG] at hne
                  by_cases hiq : i ∈ cs.queried
                  · simp [cs, x₀, hiq] at hne
                  · simpa [cs, x₀, hiq] using hne
                · rw [GlobalStageState.pendingSet, Finset.mem_filter] at hi ⊢
                  refine ⟨Finset.mem_univ _, ?_⟩
                  have hne := hi.2; dsimp only [advanceTileRecordsG] at hne
                  by_cases hiq : i ∈ cs.queried
                  · simp [cs, x₀, hiq] at hne
                  · simpa [cs, x₀, hiq] using hne
              · simp only [cs, x₀, ↓reduceIte]
                exact ⟨her, Finset.Subset.refl _, fun _ h => h, Finset.Subset.refl _, Finset.Subset.refl _,
                  fun _ h => Bool.noConfusion h, fun h => Bool.noConfusion h, by simp⟩
            · simp only [x₀, hrev, ↓reduceIte, advanceTileRecordsG_remSlots, advanceTileRecordsG_marksSet,
                advanceTileRecordsG_spatialAlarm]
              have hkp : ∀ i,
                  (if i = x₀ then (coupledSlotUpdate P H s (st.curSt.site x₀) (st.savedSign x₀) (omegaNextFlip T ω x₀)).1
                    else st.curSt.site i).kind = (st.curSt.site i).kind ∧
                  (if i = x₀ then (coupledSlotUpdate P H s (st.curSt.site x₀) (st.savedSign x₀) (omegaNextFlip T ω x₀)).1
                    else st.curSt.site i).pending = (st.curSt.site i).pending := fun i => by
                by_cases hi : i = x₀ <;> simp [hi, coupledSlotUpdate]
              exact ⟨her, Finset.Subset.refl _, fun i hi => by simpa [advanceTileRecordsG, x₀, (hkp i).1] using hi,
                fun i hi => by simpa [advanceTileRecordsG, GlobalStageState.activeSet, x₀, (hkp i).1] using hi,
                fun i hi => by simpa [advanceTileRecordsG, GlobalStageState.pendingSet, x₀, (hkp i).1, (hkp i).2] using hi,
                fun ha _ => ha, hadv _ _ _, by simp⟩
      · simp only [hrem, ↓reduceDIte]
        refine ⟨fun _ h => h, Finset.Subset.refl _, fun _ h => h, Finset.Subset.refl _, Finset.Subset.refl _,
          fun ha _ => ha, fun _ => ⟨fun i _ => ?_, hS_prev hstop⟩, by simp⟩
        change st.recS i - st.recS i =
          TrialUpdates.weightedDefectS (tilePhysH T st) (tileDiagU T st) i -
            TrialUpdates.weightedDefectS (tilePhysH T st) (tileDiagU T st) i
        ring
    · simp only [↓reduceIte]
      exact ⟨fun _ h => h, Finset.Subset.refl _, fun _ h => h, Finset.Subset.refl _, Finset.Subset.refl _,
        fun _ h => Bool.noConfusion h, fun h => Bool.noConfusion h, fun _ _ h => Bool.noConfusion h⟩
  · simp only [hk, ↓reduceDIte]
    refine ⟨fun _ h => h, Finset.Subset.refl _, fun _ h => h, Finset.Subset.refl _, Finset.Subset.refl _,
      fun ha _ => ha, fun hs => ⟨fun i _ => ?_, hS_prev hs⟩, by simp⟩
    change st.recS i - st.recS i =
      TrialUpdates.weightedDefectS (tilePhysH T st) (tileDiagU T st) i -
        TrialUpdates.weightedDefectS (tilePhysH T st) (tileDiagU T st) i
    ring

/-! ## 2. Comparison with the step over `K` -/

variable {P : ScaleParams} {H : HorizonConfig P} {s l : ℕ}

private lemma rel_dite {α : Type*} (Q : α → α → Prop) {c : Prop} [Decidable c] {x x' : c → α}
    {y y' : ¬c → α} (h1 : ∀ h, Q (x h) (x' h)) (h2 : ∀ h, Q (y h) (y' h)) :
    Q (dite c x y) (dite c x' y') := by
  by_cases h : c
  · rw [dite_eq_left h, dite_eq_left h]; exact h1 h
  · rw [dite_eq_right h, dite_eq_right h]; exact h2 h

private lemma rel_ite {α : Type*} (Q : α → α → Prop) {c : Prop} [Decidable c] {x x' y y' : α}
    (h1 : c → Q x x') (h2 : ¬c → Q y y') : Q (ite c x y) (ite c x' y') := by
  by_cases h : c
  · rw [ite_eq_left h, ite_eq_left h]; exact h1 h
  · rw [ite_eq_right h, ite_eq_right h]; exact h2 h

/-- The three outcomes of a step for the two stopping tests. -/
def StepPairG {T : TileConfig P H s l} (K : Finset (Torus3D H.L)) (A_pass : ℝ)
    (st a b : TileExecState P H T) : Prop :=
  (∃ i sl rc, a = { st with stepIdx := i, remSlots := sl, readCoords := rc } ∧ b = a) ∨
  (∃ i sl rc, a = { st with
    stepIdx := i, remSlots := sl, spatialAlarm := true, stopped := true, readCoords := rc } ∧ b = a) ∨
  ∃ pre V far, a = advanceTileRecordsG T K A_pass st pre V far ∧
    b = advanceTileRecordsK T K A_pass st pre V far

theorem stepTileExecG_pair (T : TileConfig P H s l) (K : Finset (Torus3D H.L)) (A_pass : ℝ)
    (ω : TileOmega P H T) (st : TileExecState P H T) :
    StepPairG K A_pass st (stepTileExecG T K A_pass ω st) (stepTileExecK T K A_pass ω st) := by
  unfold stepTileExecG stepTileExecK
  refine rel_dite _ (fun hk => ?_) (fun _ => Or.inl ⟨_, _, _, rfl, rfl⟩)
  refine rel_ite _ (fun _ => Or.inl ⟨_, _, _, rfl, rfl⟩) (fun _ => ?_)
  refine rel_dite _ (fun hrem => ?_) (fun _ => Or.inl ⟨_, _, _, rfl, rfl⟩)
  refine rel_ite _ (fun _ => Or.inl ⟨_, _, _, rfl, rfl⟩) (fun hterm => ?_)
  refine rel_ite _ (fun _ => Or.inr (Or.inr ⟨_, _, _, rfl, rfl⟩)) (fun _ => ?_)
  refine rel_ite _ (fun _ => ?_) (fun _ => Or.inr (Or.inr ⟨_, _, _, rfl, rfl⟩))
  exact rel_ite _ (fun _ => Or.inr (Or.inl ⟨_, _, _, rfl, rfl⟩))
    (fun _ => Or.inr (Or.inr ⟨_, _, _, rfl, rfl⟩))

open Classical in
/-- The two updates differ in the stop flag by the test of the second record. -/
lemma advanceTileRecordsG_eq (T : TileConfig P H s l) (K : Finset (Torus3D H.L)) (A_pass : ℝ)
    (st pre : TileExecState P H T) (V : Finset (PortIdx T)) (far : Torus3D H.L → Torus3D H.L → Bool) :
    advanceTileRecordsG T K A_pass st pre V far =
      { advanceTileRecordsK T K A_pass st pre V far with
        stopped := (advanceTileRecordsK T K A_pass st pre V far).stopped ||
          decide (¬ GapAL.LNGood T (advanceTileRecordsK T K A_pass st pre V far)) } := rfl

/-- An unstopped step from a good state is the step over `K`, and its result is good. -/
lemma stepTileExecG_unstopped (T : TileConfig P H s l) {K : Finset (Torus3D H.L)} (A_pass : ℝ)
    (ω : TileOmega P H T) (st : TileExecState P H T) (hg : GapAL.LNGood T st)
    (h : (stepTileExecG T K A_pass ω st).stopped = false) :
    stepTileExecG T K A_pass ω st = stepTileExecK T K A_pass ω st ∧
      GapAL.LNGood T (stepTileExecK T K A_pass ω st) := by
  classical
  rcases stepTileExecG_pair T K A_pass ω st with ⟨_, _, _, h1, h2⟩ | ⟨_, _, _, h1, _⟩ |
    ⟨pre, V, far, h1, h2⟩
  · refine ⟨h2.symm, ?_⟩
    rw [h2, h1]; exact hg
  · rw [h1] at h; exact Bool.noConfusion h
  · rw [h1, advanceTileRecordsG_eq] at h
    obtain ⟨h3, h4⟩ := Bool.or_eq_false_iff.mp h
    have h5 : GapAL.LNGood T (advanceTileRecordsK T K A_pass st pre V far) :=
      not_not.mp (of_decide_eq_false h4)
    rw [h2]
    refine ⟨?_, h5⟩
    rw [h1, advanceTileRecordsG_eq, h4, Bool.or_false]

/-- A step whose result over `K` is good is the step over `K`. -/
lemma stepTileExecG_eq_of_good (T : TileConfig P H s l) {K : Finset (Torus3D H.L)} (A_pass : ℝ)
    (ω : TileOmega P H T) (st : TileExecState P H T)
    (hg : GapAL.LNGood T (stepTileExecK T K A_pass ω st)) :
    stepTileExecG T K A_pass ω st = stepTileExecK T K A_pass ω st := by
  classical
  rcases stepTileExecG_pair T K A_pass ω st with ⟨_, _, _, _, h2⟩ | ⟨_, _, _, _, h2⟩ |
    ⟨pre, V, far, h1, h2⟩
  · exact h2.symm
  · exact h2.symm
  · rw [h2] at hg ⊢
    rw [h1, advanceTileRecordsG_eq, decide_eq_false (not_not.mpr hg), Bool.or_false]

/-! ## 3. The run -/

/-- The run over `K` that also stops when the second record is large. -/
def runTilePrefixG (T : TileConfig P H s l) (K : Finset (Torus3D H.L)) (st0 : GlobalStageState H.L)
    (mass0 : Torus3D H.L → ℝ) (initSign : Torus3D H.L → Bool) (A_pass : ℝ) (k : ℕ)
    (ω : TileOmega P H T) : TileExecState P H T :=
  Nat.rec (initTileExecStateM T st0 mass0 initSign)
    (fun _ prev => stepTileExecG T K A_pass ω prev) k

/-- The second record is `0` when the trial starts. -/
lemma lnGood_init (T : TileConfig P H s l) (st0 : GlobalStageState H.L) (mass0 : Torus3D H.L → ℝ)
    (σ₀ : Torus3D H.L → Bool) : GapAL.LNGood T (initTileExecStateM T st0 mass0 σ₀) := by
  have h : GapAL.recLN T (initTileExecStateM T st0 mass0 σ₀) = 0 :=
    (GapAL.convNL T).map_zero
  unfold GapAL.LNGood
  rw [h, norm_zero]
  exact mul_pos (by norm_num) (Real.rpow_pos_of_pos T.t_pos _)

section Run

variable (T : TileConfig P H s l) {K : Finset (Torus3D H.L)} (st0 : GlobalStageState H.L)
  (mass0 : Torus3D H.L → ℝ) (σ₀ : Torus3D H.L → Bool) (A_pass : ℝ) (ω : TileOmega P H T)

/-- **An unstopped prefix is a good prefix of the run over `K`.** -/
theorem runTilePrefixG_unstopped (k : ℕ)
    (h : (runTilePrefixG T K st0 mass0 σ₀ A_pass k ω).stopped = false) :
    runTilePrefixG T K st0 mass0 σ₀ A_pass k ω = runTilePrefixK T K st0 mass0 σ₀ A_pass k ω ∧
      GapAL.prefixGood T (fun j => runTilePrefixK T K st0 mass0 σ₀ A_pass j ω) k := by
  have key : runTilePrefixG T K st0 mass0 σ₀ A_pass k ω = runTilePrefixK T K st0 mass0 σ₀ A_pass k ω ∧
      ∀ j ≤ k, GapAL.LNGood T (runTilePrefixK T K st0 mass0 σ₀ A_pass j ω) := by
    induction k with
    | zero =>
      refine ⟨rfl, fun j hj => ?_⟩
      rw [Nat.le_zero.mp hj]; exact lnGood_init T st0 mass0 σ₀
    | succ k ih =>
      obtain ⟨h1, h2⟩ := ih (stepTileExecG_stopped_false_of_succ T A_pass ω _ h)
      change (stepTileExecG T K A_pass ω (runTilePrefixG T K st0 mass0 σ₀ A_pass k ω)).stopped = false at h
      rw [h1] at h
      obtain ⟨h3, h4⟩ := stepTileExecG_unstopped T A_pass ω _ (h2 k le_rfl) h
      refine ⟨?_, fun j hj => ?_⟩
      · change stepTileExecG T K A_pass ω (runTilePrefixG T K st0 mass0 σ₀ A_pass k ω) = _
        rw [h1]; exact h3
      · rcases Nat.lt_or_eq_of_le hj with hj | hj
        · exact h2 j (Nat.lt_succ_iff.mp hj)
        · rw [hj]; exact h4
  refine ⟨key.1, ?_, key.2⟩
  change (runTilePrefixK T K st0 mass0 σ₀ A_pass k ω).stopped = false
  rw [← key.1]; exact h

/-- As long as the second record is small, the two runs agree. -/
theorem runTilePrefixG_eq (k : ℕ)
    (h : ∀ j ≤ k, GapAL.LNGood T (runTilePrefixK T K st0 mass0 σ₀ A_pass j ω)) :
    runTilePrefixG T K st0 mass0 σ₀ A_pass k ω = runTilePrefixK T K st0 mass0 σ₀ A_pass k ω := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change stepTileExecG T K A_pass ω (runTilePrefixG T K st0 mass0 σ₀ A_pass k ω) = _
    rw [ih fun j hj => h j (by omega)]
    exact stepTileExecG_eq_of_good T A_pass ω _ (h (k + 1) le_rfl)

end Run

/-! ## 4. The failure events -/

/-- Numerical failure event of `runTilePrefixG`. -/
def tileNumFailEventG (T : TileConfig P H s l) (K : Finset (Torus3D H.L)) (st0 : GlobalStageState H.L) (mass0 : Torus3D H.L → ℝ)
    (initSign : Torus3D H.L → Bool) (A_pass : ℝ) : Finset (TileOmega P H T) :=
  let run := runTilePrefixG T K st0 mass0 initSign A_pass
  Finset.univ.filter fun ω =>
    (∃ i ∈ T.Q_test, ∃ j ∈ T.Q_test, ∃ k ≤ T.numSlots,
      (1 / 4 : ℝ) * T.t ^ Freedman.sPar ≤ ‖(run k ω).recW i j‖) ∨
    (∃ i ∈ T.Q_test, ∃ k ≤ T.numSlots,
      (1 / 4 : ℝ) * T.t ^ Freedman.sPar ≤ ‖(run k ω).recU i‖) ∨
    (∃ i ∈ T.Q_test, ∃ k ≤ T.numSlots,
      (1 / 4 : ℝ) * T.Hscale * T.t ^ (Freedman.kPar / 4) ≤ |(run k ω).recH i|) ∨
    (∃ i ∈ T.Q_test, ∃ k ≤ T.numSlots,
      T.t ^ (T.rExp - P.d_col / 2) ≤ (run k ω).recS i) ∨
    (∃ k ≤ T.numSlots, (1 / 4 : ℝ) * T.t ^ (Freedman.aStarPar / 2) ≤ ‖(run k ω).recJ‖) ∨
    (∃ k ≤ T.numSlots, (1 / 4 : ℝ) * T.t ^ (Freedman.aStarPar / 2) ≤ ‖(run k ω).recL‖) ∨
    (∃ i ∈ K, ∃ j ∈ K, ∃ k ≤ T.numSlots,
      (3 / 8 : ℝ) * A_pass ≤ ‖(run k ω).recPassUnw i j‖ ∨
      (3 / 8 : ℝ) * A_pass ≤ ‖(run k ω).recPassWtd i j‖)

open Classical in
/-- The second record of the run over `K` exceeds its inner level `1/20`: the second part of `trialFailK`. -/
def lnFailK (T : TileConfig P H s l) (K : Finset (Torus3D H.L)) (st0 : GlobalStageState H.L)
    (mass0 : Torus3D H.L → ℝ) (initSign : Torus3D H.L → Bool) (A_pass : ℝ) : Finset (TileOmega P H T) :=
  Finset.univ.filter fun ω => ∃ k ≤ T.numSlots, (1 / 20 : ℝ) * T.t ^ (Freedman.aStarPar / 2) ≤
    ‖GapAL.recLN T (runTilePrefixK T K st0 mass0 initSign A_pass k ω)‖

lemma trialFailK_eq (T : TileConfig P H s l) (K : Finset (Torus3D H.L)) (st0 : GlobalStageState H.L)
    (mass0 : Torus3D H.L → ℝ) (initSign : Torus3D H.L → Bool) (A_pass : ℝ) :
    trialFailK T K st0 mass0 initSign A_pass =
      tileNumFailEventK T K st0 mass0 initSign A_pass ∪ lnFailK T K st0 mass0 initSign A_pass := rfl

/-- **Outside the second-record event, a numerical failure is one of `runTilePrefixG`.** -/
theorem trialFailK_subset (T : TileConfig P H s l) (K : Finset (Torus3D H.L))
    (st0 : GlobalStageState H.L) (mass0 : Torus3D H.L → ℝ) (initSign : Torus3D H.L → Bool)
    (A_pass : ℝ) :
    trialFailK T K st0 mass0 initSign A_pass ⊆
      tileNumFailEventG T K st0 mass0 initSign A_pass ∪ lnFailK T K st0 mass0 initSign A_pass := by
  classical
  intro ω hω
  rw [trialFailK_eq, Finset.mem_union] at hω
  rw [Finset.mem_union]
  by_cases hL : ω ∈ lnFailK T K st0 mass0 initSign A_pass
  · exact Or.inr hL
  refine Or.inl ?_
  have h1 := hω.resolve_right hL
  have hgood : ∀ k ≤ T.numSlots,
      GapAL.LNGood T (runTilePrefixK T K st0 mass0 initSign A_pass k ω) := fun k hk => by
    by_contra hb
    refine hL (Finset.mem_filter.mpr ⟨Finset.mem_univ _, k, hk, ?_⟩)
    have h2 := not_lt.mp hb
    exact (mul_le_mul_of_nonneg_right (by norm_num) (Real.rpow_nonneg T.t_pos.le _)).trans h2
  have hrun : ∀ k ≤ T.numSlots, runTilePrefixG T K st0 mass0 initSign A_pass k ω =
      runTilePrefixK T K st0 mass0 initSign A_pass k ω := fun k hk =>
    runTilePrefixG_eq T st0 mass0 initSign A_pass ω k fun j hj => hgood j (hj.trans hk)
  unfold tileNumFailEventK at h1
  unfold tileNumFailEventG
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 ⊢
  rcases h1 with ⟨i, hi, j, hj, k, hk, h⟩ | ⟨i, hi, k, hk, h⟩ | ⟨i, hi, k, hk, h⟩ | ⟨i, hi, k, hk, h⟩ |
    ⟨k, hk, h⟩ | ⟨k, hk, h⟩ | ⟨i, hi, j, hj, k, hk, h⟩
  · exact Or.inl ⟨i, hi, j, hj, k, hk, by rw [hrun k hk]; exact h⟩
  · exact Or.inr (Or.inl ⟨i, hi, k, hk, by rw [hrun k hk]; exact h⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨i, hi, k, hk, by rw [hrun k hk]; exact h⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨i, hi, k, hk, by rw [hrun k hk]; exact h⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨k, hk, by rw [hrun k hk]; exact h⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨k, hk, by rw [hrun k hk]; exact h⟩)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      ⟨i, hi, j, hj, k, hk, by rw [hrun k hk]; exact h⟩)))))

end

end Anderson3D.OrdinaryTile
