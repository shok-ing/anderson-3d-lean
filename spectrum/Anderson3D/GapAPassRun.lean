import Anderson3D.GapATileMass
import Anderson3D.GapAPreCond
import Anderson3D.TileScalarMoments

/-!
# Part A: the tile trial with an explicit passive set

The trial tests the passive entries of the inverse on a set `K_0` of sites that are
active at trial entry. In `TileConfig` the set `T.K_0` is the whole cascade box, so it may contain
sites that were terminal before the trial. This file has the step, the run, the failure event and
the prestate condition with the passive clauses over an explicit set `K`; nothing else changes.

* `passSet T st0 = T.K_0 ∩ st0.activeSet`: the choice used in the proof.
* `K = T.K_0` gives the definitions of `TileTrialSetup`, `GapATileMass` and `GapAPreCond`
  (`runTilePrefixK_K0`, `tileNumFailEventK_K0`, `tilePrestateCondK_K0`).
* `runTilePrefixK_passive`: an unstopped prefix satisfies the passive bounds on `K`.
* `runTileFreeM_eqK`, `runTilePrefixK_eq_free`: an unstopped prefix is the run without numerical stops.
-/

namespace Anderson3D.OrdinaryTile

open scoped BigOperators ENNReal NNReal Matrix ComplexOrder Matrix.Norms.L2Operator
open Filter MeasureTheory Set Topology
open Anderson3D
open Anderson3D.StageState
open AndersonTools

noncomputable section

/-! ## 1. The step -/

/-- Stopping test with the passive clause over `K`; the other clauses are those of `checkStopThresholds`. -/
def checkStopThresholdsK {P : ScaleParams} {H : HorizonConfig P} {s l : ℕ} (T : TileConfig P H s l)
    (K : Finset (Torus3D H.L)) (A_pass : ℝ) (st : TileExecState P H T) : Bool :=
  st.spatialAlarm ||
  decide (∃ i ∈ T.Q_test, ∃ j ∈ T.Q_test,
    (1 / 4 : ℝ) * T.t ^ Freedman.sPar ≤ ‖st.recW i j‖) ||
  decide (∃ i ∈ T.Q_test, (1 / 4 : ℝ) * T.t ^ Freedman.sPar ≤ ‖st.recU i‖) ||
  decide (∃ i ∈ T.Q_test, (1 / 4 : ℝ) * T.Hscale * T.t ^ (Freedman.kPar / 4) ≤ |st.recH i|) ||
  decide (∃ i ∈ T.Q_test, T.t ^ (T.rExp - P.d_col / 2) ≤ st.recS i) ||
  decide ((1 / 4 : ℝ) * T.t ^ (Freedman.aStarPar / 2) ≤ ‖st.recJ‖) ||
  decide ((1 / 4 : ℝ) * T.t ^ (Freedman.aStarPar / 2) ≤ ‖st.recL‖) ||
  decide (∃ i ∈ K, ∃ j ∈ K, 2 * A_pass ≤ ‖st.fullG i j‖ ∨
    (i ∈ st.curSt.activeSet ∨ j ∈ st.curSt.activeSet) ∧
      2 * A_pass ≤ torusSpatialWeight H.L i j * ‖st.fullG i j‖)

/-- `advanceTileRecords` with the stopping test over `K`. -/
def advanceTileRecordsK {P : ScaleParams} {H : HorizonConfig P} {s l : ℕ} (T : TileConfig P H s l)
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
  { nextState with stopped := checkStopThresholdsK T K A_pass nextState }

@[simp] lemma advanceTileRecordsK_stepIdx {P : ScaleParams} {H : HorizonConfig P} {s l : ℕ}
    (T : TileConfig P H s l) {K : Finset (Torus3D H.L)} (A_pass : ℝ) (st preNext : TileExecState P H T)
    (V_del : Finset (PortIdx T)) (isFar : Torus3D H.L → Torus3D H.L → Bool) :
    (advanceTileRecordsK T K A_pass st preNext V_del isFar).stepIdx = preNext.stepIdx := rfl

@[simp] lemma advanceTileRecordsK_remSlots {P : ScaleParams} {H : HorizonConfig P} {s l : ℕ}
    (T : TileConfig P H s l) {K : Finset (Torus3D H.L)} (A_pass : ℝ) (st preNext : TileExecState P H T)
    (V_del : Finset (PortIdx T)) (isFar : Torus3D H.L → Torus3D H.L → Bool) :
    (advanceTileRecordsK T K A_pass st preNext V_del isFar).remSlots = preNext.remSlots := rfl

@[simp] lemma advanceTileRecordsK_readCoords {P : ScaleParams} {H : HorizonConfig P} {s l : ℕ}
    (T : TileConfig P H s l) {K : Finset (Torus3D H.L)} (A_pass : ℝ) (st preNext : TileExecState P H T)
    (V_del : Finset (PortIdx T)) (isFar : Torus3D H.L → Torus3D H.L → Bool) :
    (advanceTileRecordsK T K A_pass st preNext V_del isFar).readCoords = preNext.readCoords := rfl

@[simp] lemma advanceTileRecordsK_marksSet {P : ScaleParams} {H : HorizonConfig P} {s l : ℕ}
    (T : TileConfig P H s l) {K : Finset (Torus3D H.L)} (A_pass : ℝ) (st preNext : TileExecState P H T)
    (V_del : Finset (PortIdx T)) (isFar : Torus3D H.L → Torus3D H.L → Bool) :
    (advanceTileRecordsK T K A_pass st preNext V_del isFar).marksSet = preNext.marksSet := rfl

@[simp] lemma advanceTileRecordsK_spatialAlarm {P : ScaleParams} {H : HorizonConfig P} {s l : ℕ}
    (T : TileConfig P H s l) {K : Finset (Torus3D H.L)} (A_pass : ℝ) (st preNext : TileExecState P H T)
    (V_del : Finset (PortIdx T)) (isFar : Torus3D H.L → Torus3D H.L → Bool) :
    (advanceTileRecordsK T K A_pass st preNext V_del isFar).spatialAlarm = preNext.spatialAlarm := rfl

/-- **One step of the trial with the passive stopping clause over `K`.** The body is that of `stepTileExec`. -/
def stepTileExecK {P : ScaleParams} {H : HorizonConfig P} {s l : ℕ} (T : TileConfig P H s l)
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
          advanceTileRecordsK T K A_pass st preNext bitPortX (fun _ _ => true)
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
              advanceTileRecordsK T K A_pass st preNext V_Z isFar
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
            advanceTileRecordsK T K A_pass st preNext bitPortX (fun _ _ => true)
      else { st with stepIdx := st.stepIdx + 1, readCoords := read1 }
  else { st with stepIdx := st.stepIdx + 1 }

lemma stepTileExecK_stepIdx {P : ScaleParams} {H : HorizonConfig P} {s l : ℕ}
    (T : TileConfig P H s l) {K : Finset (Torus3D H.L)} (A_pass : ℝ) (ω : TileOmega P H T) (st : TileExecState P H T) :
    (stepTileExecK T K A_pass ω st).stepIdx = st.stepIdx + 1 := by
  unfold stepTileExecK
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
          · simp only [haux, ↓reduceIte, advanceTileRecordsK_stepIdx]
          · simp only [haux, ↓reduceIte]
            by_cases hrev : T.isLate = true ∧ 1 ≤ s ∧ omegaNextFlip T ω (st.remSlots[(omegaLehmer T ω ⟨st.stepIdx, hk⟩).val]'hrem) = true
            · simp only [hrev, and_self, ↓reduceIte]
              cases hab : (bfsCascade T.B_cap T.R0 (st.curSt.activeSet \ st.curSt.pendingSet) st.savedSign
                  (omegaFinalSign T st.savedSign ω) (st.remSlots[(omegaLehmer T ω ⟨st.stepIdx, hk⟩).val]'hrem)).aborted <;>
                simp
            · simp only [hrev, ↓reduceIte, advanceTileRecordsK_stepIdx]
      · simp only [hrem, ↓reduceDIte]
    · simp only [↓reduceIte]
  · simp only [hk, ↓reduceDIte]

lemma stepTileExecK_stopped_true {P : ScaleParams} {H : HorizonConfig P} {s l : ℕ}
    (T : TileConfig P H s l) {K : Finset (Torus3D H.L)} (A_pass : ℝ) (ω : TileOmega P H T) (st : TileExecState P H T)
    (hstop : st.stopped = true) :
    stepTileExecK T K A_pass ω st = { st with stepIdx := st.stepIdx + 1 } := by
  unfold stepTileExecK
  by_cases hk : st.stepIdx < T.numSlots
  · simp [hk, hstop]
  · simp [hk]

lemma stepTileExecK_readCoords_subset {P : ScaleParams} {H : HorizonConfig P} {s l : ℕ}
    (T : TileConfig P H s l) {K : Finset (Torus3D H.L)} (A_pass : ℝ) (ω : TileOmega P H T) (st : TileExecState P H T) :
    st.readCoords ⊆ (stepTileExecK T K A_pass ω st).readCoords := by
  unfold stepTileExecK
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
          · simp only [haux, ↓reduceIte, advanceTileRecordsK_readCoords]; exact Finset.subset_insert _ _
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
              · simp only [Bool.false_eq_true, ↓reduceIte, advanceTileRecordsK_readCoords]
                exact Finset.Subset.trans hsub2 Finset.subset_union_left
              · simp only [↓reduceIte]
                exact Finset.Subset.trans hsub2 Finset.subset_union_left
            · simp only [hrev, ↓reduceIte, advanceTileRecordsK_readCoords]; exact hsub2
      · simp only [hrem, ↓reduceDIte]; exact Finset.subset_insert _ _
    · simp only [↓reduceIte]; exact Finset.Subset.refl _
  · simp only [hk, ↓reduceDIte]; exact Finset.Subset.refl _

lemma stepTileExecK_slot_mem_readCoords {P : ScaleParams} {H : HorizonConfig P} {s l : ℕ}
    (T : TileConfig P H s l) {K : Finset (Torus3D H.L)} (A_pass : ℝ) (ω : TileOmega P H T) (st : TileExecState P H T)
    (hk : st.stepIdx < T.numSlots) (hstop : st.stopped = false) :
    TileCoord.slot ⟨st.stepIdx, hk⟩ ∈ (stepTileExecK T K A_pass ω st).readCoords := by
  unfold stepTileExecK
  simp only [hk, ↓reduceDIte, hstop, Bool.false_eq_true, ↓reduceIte]
  by_cases hrem : (omegaLehmer T ω ⟨st.stepIdx, hk⟩).val < st.remSlots.length
  · simp only [hrem, ↓reduceDIte]
    by_cases hterm : (st.curSt.site (st.remSlots[(omegaLehmer T ω ⟨st.stepIdx, hk⟩).val]'hrem)).kind = .terminal
    · simp only [hterm, ↓reduceIte]; exact Finset.mem_insert_self _ _
    · simp only [hterm, ↓reduceIte]
      by_cases haux : (st.curSt.site (st.remSlots[(omegaLehmer T ω ⟨st.stepIdx, hk⟩).val]'hrem)).kind = .auxiliary ∨ T.allAux = true
      · simp only [haux, ↓reduceIte, advanceTileRecordsK_readCoords]; exact Finset.mem_insert_self _ _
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
          · simp only [Bool.false_eq_true, ↓reduceIte, advanceTileRecordsK_readCoords]; exact Finset.mem_union_left _ hmem2
          · simp only [↓reduceIte]; exact Finset.mem_union_left _ hmem2
        · simp only [hrev, ↓reduceIte, advanceTileRecordsK_readCoords]; exact hmem2
  · simp only [hrem, ↓reduceDIte]; exact Finset.mem_insert_self _ _

lemma stepTileExecK_nextFlip_mem_readCoords {P : ScaleParams} {H : HorizonConfig P} {s l : ℕ}
    (T : TileConfig P H s l) {K : Finset (Torus3D H.L)} (A_pass : ℝ) (ω : TileOmega P H T) (st : TileExecState P H T)
    (hk : st.stepIdx < T.numSlots) (hstop : st.stopped = false)
    (hrem : (omegaLehmer T ω ⟨st.stepIdx, hk⟩).val < st.remSlots.length)
    (hterm : (st.curSt.site (st.remSlots[(omegaLehmer T ω ⟨st.stepIdx, hk⟩).val]'hrem)).kind ≠ .terminal)
    (haux : ¬((st.curSt.site (st.remSlots[(omegaLehmer T ω ⟨st.stepIdx, hk⟩).val]'hrem)).kind = .auxiliary ∨ T.allAux = true))
    (hx : st.remSlots[(omegaLehmer T ω ⟨st.stepIdx, hk⟩).val]'hrem ∈ T.U_phys) :
    TileCoord.phys ⟨_, hx⟩ ⟨0, Nat.sub_pos_of_lt T.hs_lt⟩ ∈ (stepTileExecK T K A_pass ω st).readCoords := by
  unfold stepTileExecK
  simp only [hk, ↓reduceDIte, hstop, Bool.false_eq_true, ↓reduceIte, hrem, hterm, haux, hx]
  by_cases hrev : T.isLate = true ∧ 1 ≤ s ∧ omegaNextFlip T ω (st.remSlots[(omegaLehmer T ω ⟨st.stepIdx, hk⟩).val]'hrem) = true
  · simp only [hrev, and_self, ↓reduceIte]
    cases hab : (bfsCascade T.B_cap T.R0 (st.curSt.activeSet \ st.curSt.pendingSet) st.savedSign
        (omegaFinalSign T st.savedSign ω) (st.remSlots[(omegaLehmer T ω ⟨st.stepIdx, hk⟩).val]'hrem)).aborted
    · simp only [Bool.false_eq_true, ↓reduceIte, advanceTileRecordsK_readCoords]
      exact Finset.mem_union_left _ (Finset.mem_insert_self _ _)
    · simp only [↓reduceIte]; exact Finset.mem_union_left _ (Finset.mem_insert_self _ _)
  · simp only [hrev, ↓reduceIte, advanceTileRecordsK_readCoords]; exact Finset.mem_insert_self _ _

lemma stepTileExecK_cascade_mem_readCoords {P : ScaleParams} {H : HorizonConfig P} {s l : ℕ}
    (T : TileConfig P H s l) {K : Finset (Torus3D H.L)} (A_pass : ℝ) (ω : TileOmega P H T) (st : TileExecState P H T)
    (hk : st.stepIdx < T.numSlots) (hstop : st.stopped = false)
    (hrem : (omegaLehmer T ω ⟨st.stepIdx, hk⟩).val < st.remSlots.length)
    (hterm : (st.curSt.site (st.remSlots[(omegaLehmer T ω ⟨st.stepIdx, hk⟩).val]'hrem)).kind ≠ .terminal)
    (haux : ¬((st.curSt.site (st.remSlots[(omegaLehmer T ω ⟨st.stepIdx, hk⟩).val]'hrem)).kind = .auxiliary ∨ T.allAux = true))
    (hrev : T.isLate = true ∧ 1 ≤ s ∧ omegaNextFlip T ω (st.remSlots[(omegaLehmer T ω ⟨st.stepIdx, hk⟩).val]'hrem) = true)
    (z : Torus3D H.L) (hzu : z ∈ T.U_phys) (r : Fin (H.m - s))
    (hz : z ∈ (bfsCascade T.B_cap T.R0 (st.curSt.activeSet \ st.curSt.pendingSet) st.savedSign
        (omegaFinalSign T st.savedSign ω) (st.remSlots[(omegaLehmer T ω ⟨st.stepIdx, hk⟩).val]'hrem)).queried) :
    TileCoord.phys ⟨z, hzu⟩ r ∈ (stepTileExecK T K A_pass ω st).readCoords := by
  unfold stepTileExecK
  simp only [hk, ↓reduceDIte, hstop, Bool.false_eq_true, ↓reduceIte, hrem, hterm, haux, hrev, and_self]
  cases hab : (bfsCascade T.B_cap T.R0 (st.curSt.activeSet \ st.curSt.pendingSet) st.savedSign
      (omegaFinalSign T st.savedSign ω) (st.remSlots[(omegaLehmer T ω ⟨st.stepIdx, hk⟩).val]'hrem)).aborted
  · simp only [Bool.false_eq_true, ↓reduceIte, advanceTileRecordsK_readCoords]
    exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hz]⟩)
  · simp only [↓reduceIte]
    exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hz]⟩)

theorem stepTileExecK_stopped_increments_zero {P : ScaleParams} {H : HorizonConfig P} {s l : ℕ} (T : TileConfig P H s l) {K : Finset (Torus3D H.L)} (A_pass : ℝ) (ω : TileOmega P H T)
    (st : TileExecState P H T) (hstop : st.stopped = true) :
    let st' := stepTileExecK T K A_pass ω st
    st'.stopped = true ∧
    st'.recW = st.recW ∧ st'.recU = st.recU ∧ st'.recH = st.recH ∧ st'.recS = st.recS ∧
    st'.recJ = st.recJ ∧ st'.recL = st.recL ∧
    st'.recPassUnw = st.recPassUnw ∧ st'.recPassWtd = st.recPassWtd ∧
    st'.recPassUnwFar = st.recPassUnwFar ∧ st'.recPassWtdFar = st.recPassWtdFar := by
  intro st'
  have heq : st' = { st with stepIdx := st.stepIdx + 1 } := stepTileExecK_stopped_true T A_pass ω st hstop
  simp [heq, hstop]

lemma stepTileExecK_stopped_false_of_succ {P : ScaleParams} {H : HorizonConfig P} {s l : ℕ} (T : TileConfig P H s l) {K : Finset (Torus3D H.L)} (A_pass : ℝ) (ω : TileOmega P H T)
    (st : TileExecState P H T) (h : (stepTileExecK T K A_pass ω st).stopped = false) :
    st.stopped = false := by
  cases hs : st.stopped
  · rfl
  · have := (stepTileExecK_stopped_increments_zero T (K := K) A_pass ω st hs).1
    rw [h] at this; exact Bool.noConfusion this

lemma stepTileExecK_one_step_invariants {P : ScaleParams} {H : HorizonConfig P} {s l : ℕ} (T : TileConfig P H s l) {K : Finset (Torus3D H.L)} (A_pass : ℝ)
    (ω : TileOmega P H T) (st : TileExecState P H T)
    (hS_prev : st.stopped = false → ∀ i ∈ T.Q_test, st.recS i < T.t ^ (T.rExp - P.d_col / 2)) :
    let st' := stepTileExecK T K A_pass ω st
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
      let r := advanceTileRecordsK T K A_pass st preNext V_del isFar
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
    have hchk : checkStopThresholdsK T K A_pass _ = false := hr
    unfold checkStopThresholdsK at hchk
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not] at hchk
    have hS := hchk.1.1.1.2; push Not at hS; exact hS i hi
  dsimp only [st']; unfold stepTileExecK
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
          · simp only [x₀, haux, ↓reduceIte, advanceTileRecordsK_remSlots, advanceTileRecordsK_marksSet,
              advanceTileRecordsK_spatialAlarm]
            have hkp : ∀ i,
                (if i = x₀ then (auxSlotUpdate P T.t (st.curSt.site x₀) (omegaAuxBit T ω ⟨st.stepIdx, hk⟩) (st.fullG x₀ x₀)).1
                  else st.curSt.site i).kind = (st.curSt.site i).kind ∧
                (if i = x₀ then (auxSlotUpdate P T.t (st.curSt.site x₀) (omegaAuxBit T ω ⟨st.stepIdx, hk⟩) (st.fullG x₀ x₀)).1
                  else st.curSt.site i).pending = (st.curSt.site i).pending := fun i => by
              by_cases hi : i = x₀ <;> simp [hi, auxSlotUpdate]
            exact ⟨her, Finset.Subset.refl _, fun i hi => by simpa [advanceTileRecordsK, x₀, (hkp i).1] using hi,
              fun i hi => by simpa [advanceTileRecordsK, GlobalStageState.activeSet, x₀, (hkp i).1] using hi,
              fun i hi => by simpa [advanceTileRecordsK, GlobalStageState.pendingSet, x₀, (hkp i).1, (hkp i).2] using hi,
              fun ha _ => ha, hadv _ _ _, by simp⟩
          · simp only [x₀, haux, ↓reduceIte]
            by_cases hrev : T.isLate = true ∧ 1 ≤ s ∧ omegaNextFlip T ω x₀ = true
            · simp only [x₀, hrev, and_self, ↓reduceIte]
              set cs := bfsCascade T.B_cap T.R0 (st.curSt.activeSet \ st.curSt.pendingSet) st.savedSign
                (omegaFinalSign T st.savedSign ω) x₀
              cases hab : cs.aborted
              · simp only [cs, x₀, Bool.false_eq_true, ↓reduceIte, advanceTileRecordsK_remSlots,
                  advanceTileRecordsK_marksSet, advanceTileRecordsK_spatialAlarm]
                refine ⟨her, Finset.subset_union_left, fun i hi => ?_, fun i hi => ?_, fun i hi => ?_,
                  by simp, hadv _ _ _, by simp⟩
                · simp only [advanceTileRecordsK] at hi
                  by_cases hiq : i ∈ cs.queried
                  · simp [cs, x₀, hiq] at hi
                  · simpa [cs, x₀, hiq] using hi
                · rw [GlobalStageState.activeSet, Finset.mem_filter] at hi ⊢
                  refine ⟨Finset.mem_univ _, ?_⟩
                  have hne := hi.2; dsimp only [advanceTileRecordsK] at hne
                  by_cases hiq : i ∈ cs.queried
                  · simp [cs, x₀, hiq] at hne
                  · simpa [cs, x₀, hiq] using hne
                · rw [GlobalStageState.pendingSet, Finset.mem_filter] at hi ⊢
                  refine ⟨Finset.mem_univ _, ?_⟩
                  have hne := hi.2; dsimp only [advanceTileRecordsK] at hne
                  by_cases hiq : i ∈ cs.queried
                  · simp [cs, x₀, hiq] at hne
                  · simpa [cs, x₀, hiq] using hne
              · simp only [cs, x₀, ↓reduceIte]
                exact ⟨her, Finset.Subset.refl _, fun _ h => h, Finset.Subset.refl _, Finset.Subset.refl _,
                  fun _ h => Bool.noConfusion h, fun h => Bool.noConfusion h, by simp⟩
            · simp only [x₀, hrev, ↓reduceIte, advanceTileRecordsK_remSlots, advanceTileRecordsK_marksSet,
                advanceTileRecordsK_spatialAlarm]
              have hkp : ∀ i,
                  (if i = x₀ then (coupledSlotUpdate P H s (st.curSt.site x₀) (st.savedSign x₀) (omegaNextFlip T ω x₀)).1
                    else st.curSt.site i).kind = (st.curSt.site i).kind ∧
                  (if i = x₀ then (coupledSlotUpdate P H s (st.curSt.site x₀) (st.savedSign x₀) (omegaNextFlip T ω x₀)).1
                    else st.curSt.site i).pending = (st.curSt.site i).pending := fun i => by
                by_cases hi : i = x₀ <;> simp [hi, coupledSlotUpdate]
              exact ⟨her, Finset.Subset.refl _, fun i hi => by simpa [advanceTileRecordsK, x₀, (hkp i).1] using hi,
                fun i hi => by simpa [advanceTileRecordsK, GlobalStageState.activeSet, x₀, (hkp i).1] using hi,
                fun i hi => by simpa [advanceTileRecordsK, GlobalStageState.pendingSet, x₀, (hkp i).1, (hkp i).2] using hi,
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

/-! ## 2. Comparison with the original step -/

variable {P : ScaleParams} {H : HorizonConfig P} {s l : ℕ}

/-- With `K = T.K_0` the step is the original one. -/
theorem stepTileExecK_K0 (T : TileConfig P H s l) (A_pass : ℝ) (ω : TileOmega P H T)
    (st : TileExecState P H T) : stepTileExecK T T.K_0 A_pass ω st = stepTileExec T A_pass ω st := rfl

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

/-- The three outcomes of a step, for the two stopping rules at once: bookkeeping only, an aborted
cascade, or the same numerical update followed by the test. -/
def StepPair {T : TileConfig P H s l} (K : Finset (Torus3D H.L)) (A_pass : ℝ)
    (st a b : TileExecState P H T) : Prop :=
  (∃ i sl rc, a = { st with stepIdx := i, remSlots := sl, readCoords := rc } ∧ b = a) ∨
  (∃ i sl rc, a = { st with
    stepIdx := i, remSlots := sl, spatialAlarm := true, stopped := true, readCoords := rc } ∧ b = a) ∨
  ∃ pre V far, a = advanceTileRecordsK T K A_pass st pre V far ∧
    b = advanceTileRecords T A_pass st pre V far ∧ pre.curSt.activeSet ⊆ st.curSt.activeSet

private lemma active_update {L : ℕ} [NeZero L] (st : GlobalStageState L) (c : Torus3D L → Prop)
    [DecidablePred c] (f : Torus3D L → SiteData)
    (h : ∀ i, c i → (f i).kind ≠ .terminal → (st.site i).kind ≠ .terminal) :
    ({ st with site := fun i => if c i then f i else st.site i } : GlobalStageState L).activeSet ⊆
      st.activeSet := by
  intro i
  simp only [GlobalStageState.activeSet, Finset.mem_filter, Finset.mem_univ, true_and]
  by_cases hi : c i
  · simp only [hi, ↓reduceIte]; exact h i hi
  · simp only [hi, ↓reduceIte]; exact id

/-- **The step over `K` and the original step, compared.** -/
theorem stepTileExecK_pair (T : TileConfig P H s l) (K : Finset (Torus3D H.L)) (A_pass : ℝ)
    (ω : TileOmega P H T) (st : TileExecState P H T) :
    StepPair K A_pass st (stepTileExecK T K A_pass ω st) (stepTileExec T A_pass ω st) := by
  unfold stepTileExecK stepTileExec
  refine rel_dite _ (fun hk => ?_) (fun _ => Or.inl ⟨_, _, _, rfl, rfl⟩)
  refine rel_ite _ (fun _ => Or.inl ⟨_, _, _, rfl, rfl⟩) (fun _ => ?_)
  refine rel_dite _ (fun hrem => ?_) (fun _ => Or.inl ⟨_, _, _, rfl, rfl⟩)
  refine rel_ite _ (fun _ => Or.inl ⟨_, _, _, rfl, rfl⟩) (fun hterm => ?_)
  refine rel_ite _ (fun _ => Or.inr (Or.inr ⟨_, _, _, rfl, rfl, ?_⟩)) (fun _ => ?_)
  · exact active_update st.curSt _ _ fun i hi _ => by subst hi; exact hterm
  refine rel_ite _ (fun _ => ?_) (fun _ => Or.inr (Or.inr ⟨_, _, _, rfl, rfl, ?_⟩))
  · refine rel_ite _ (fun _ => Or.inr (Or.inl ⟨_, _, _, rfl, rfl⟩))
      (fun _ => Or.inr (Or.inr ⟨_, _, _, rfl, rfl, ?_⟩))
    exact active_update st.curSt _ _ fun i _ h => absurd rfl h
  · exact active_update st.curSt _ _ fun i hi _ => by subst hi; exact hterm

/-- **The passive set only enters the stop flag.** -/
theorem clearStop_stepTileExecK (T : TileConfig P H s l) (K : Finset (Torus3D H.L)) (A_pass : ℝ)
    (ω : TileOmega P H T) (st : TileExecState P H T) :
    clearStop (stepTileExecK T K A_pass ω st) = clearStop (stepTileExec T A_pass ω st) := by
  rcases stepTileExecK_pair T K A_pass ω st with ⟨_, _, _, h1, h2⟩ | ⟨_, _, _, h1, h2⟩ |
    ⟨_, _, _, h1, h2, _⟩
  · rw [h2]
  · rw [h2]
  · rw [h1, h2]; rfl

/-- The step over `K` is the original step with another stop flag. -/
theorem stepTileExecK_eq (T : TileConfig P H s l) (K : Finset (Torus3D H.L)) (A_pass : ℝ)
    (ω : TileOmega P H T) (st : TileExecState P H T) :
    stepTileExecK T K A_pass ω st =
      { stepTileExec T A_pass ω st with stopped := (stepTileExecK T K A_pass ω st).stopped } := by
  rcases stepTileExecK_pair T K A_pass ω st with ⟨_, _, _, h1, h2⟩ | ⟨_, _, _, h1, h2⟩ |
    ⟨_, _, _, h1, h2, _⟩
  · rw [h2]
  · rw [h2]
  · rw [h1, h2]; rfl

/-- An unstopped step either passed the stopping test or changed only the bookkeeping. -/
theorem stepTileExecK_unstopped_cases (T : TileConfig P H s l) (K : Finset (Torus3D H.L)) (A_pass : ℝ)
    (ω : TileOmega P H T) (st : TileExecState P H T)
    (h : (stepTileExecK T K A_pass ω st).stopped = false) :
    checkStopThresholdsK T K A_pass (stepTileExecK T K A_pass ω st) = false ∨
      ∃ i sl rc, stepTileExecK T K A_pass ω st =
        { st with stepIdx := i, remSlots := sl, readCoords := rc } := by
  rcases stepTileExecK_pair T K A_pass ω st with ⟨i, sl, rc, h1, _⟩ | ⟨_, _, _, h1, _⟩ |
    ⟨_, _, _, h1, _, _⟩
  · exact Or.inr ⟨i, sl, rc, h1⟩
  · rw [h1] at h; exact Bool.noConfusion h
  · rw [h1] at h ⊢; exact Or.inl h

/-- A step only removes active sites. -/
lemma stepTileExecK_active_subset (T : TileConfig P H s l) (K : Finset (Torus3D H.L)) (A_pass : ℝ)
    (ω : TileOmega P H T) (st : TileExecState P H T) :
    (stepTileExecK T K A_pass ω st).curSt.activeSet ⊆ st.curSt.activeSet := by
  rcases stepTileExecK_pair T K A_pass ω st with ⟨_, _, _, h1, _⟩ | ⟨_, _, _, h1, _⟩ |
    ⟨_, _, _, h1, _, h3⟩
  · rw [h1]
  · rw [h1]
  · rw [h1]; exact h3

/-! ## 3. The run -/

/-- **The passive set of the proof**: the sites of the cascade box that are active at entry. -/
def passSet (T : TileConfig P H s l) (st0 : GlobalStageState H.L) : Finset (Torus3D H.L) :=
  T.K_0 ∩ st0.activeSet

lemma passSet_sub_K0 (T : TileConfig P H s l) (st0 : GlobalStageState H.L) :
    passSet T st0 ⊆ T.K_0 := Finset.inter_subset_left

/-- The passive set may be read off the entering state after the preconversion. -/
lemma passSet_eq_init (T : TileConfig P H s l) (st0 : GlobalStageState H.L) (mass0 : Torus3D H.L → ℝ)
    (initSign : Torus3D H.L → Bool) :
    passSet T st0 = T.K_0 ∩ (initTileExecStateM T st0 mass0 initSign).curSt.activeSet :=
  congrArg (T.K_0 ∩ ·) (preconvertStateM_activeSet T.t st0 mass0 (T.preconvSet st0)).symm

/-- **Run `k` steps of the mass-aware trial with the passive stopping clause over `K`.** -/
def runTilePrefixK (T : TileConfig P H s l) (K : Finset (Torus3D H.L)) (st0 : GlobalStageState H.L)
    (mass0 : Torus3D H.L → ℝ) (initSign : Torus3D H.L → Bool) (A_pass : ℝ) (k : ℕ)
    (ω : TileOmega P H T) : TileExecState P H T :=
  Nat.rec (initTileExecStateM T st0 mass0 initSign)
    (fun _ prev => stepTileExecK T K A_pass ω prev) k

/-- With `K = T.K_0` the run is the original one. -/
theorem runTilePrefixK_K0 (T : TileConfig P H s l) (st0 : GlobalStageState H.L)
    (mass0 : Torus3D H.L → ℝ) (initSign : Torus3D H.L → Bool) (A_pass : ℝ) (k : ℕ)
    (ω : TileOmega P H T) :
    runTilePrefixK T T.K_0 st0 mass0 initSign A_pass k ω =
      runTilePrefixM T st0 mass0 initSign A_pass k ω := rfl

section Run

variable (T : TileConfig P H s l) {K : Finset (Torus3D H.L)} (st0 : GlobalStageState H.L)
  (mass0 : Torus3D H.L → ℝ) (σ₀ : Torus3D H.L → Bool) (A_pass : ℝ) (ω : TileOmega P H T)

lemma runTilePrefixK_stepIdx (k : ℕ) :
    (runTilePrefixK T K st0 mass0 σ₀ A_pass k ω).stepIdx = k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change (stepTileExecK T K A_pass ω (runTilePrefixK T K st0 mass0 σ₀ A_pass k ω)).stepIdx = k + 1
    rw [stepTileExecK_stepIdx, ih]

/-- If the run is unstopped at `k`, it is unstopped at every earlier step. -/
lemma runTilePrefixK_unstopped_of_le {j k : ℕ} (hjk : j ≤ k)
    (h : (runTilePrefixK T K st0 mass0 σ₀ A_pass k ω).stopped = false) :
    (runTilePrefixK T K st0 mass0 σ₀ A_pass j ω).stopped = false := by
  induction hjk with
  | refl => exact h
  | step _ ih => exact ih (stepTileExecK_stopped_false_of_succ T A_pass ω _ h)

/-- A raised spatial alarm stops the step. -/
theorem alarm_stopped_stepK (st : TileExecState P H T) (h : st.spatialAlarm = true → st.stopped = true) :
    (stepTileExecK T K A_pass ω st).spatialAlarm = true →
      (stepTileExecK T K A_pass ω st).stopped = true := by
  intro ha
  by_contra hs
  rw [Bool.not_eq_true] at hs
  have hs0 := stepTileExecK_stopped_false_of_succ T A_pass ω st hs
  rcases stepTileExecK_unstopped_cases T K A_pass ω st hs with hc | ⟨i, sl, rc, he⟩
  · unfold checkStopThresholdsK at hc
    simp only [ha, Bool.true_or, Bool.true_eq_false] at hc
  · rw [he] at ha
    rw [h ha] at hs0; exact Bool.noConfusion hs0

theorem alarm_stoppedK (k : ℕ) :
    (runTilePrefixK T K st0 mass0 σ₀ A_pass k ω).spatialAlarm = true →
      (runTilePrefixK T K st0 mass0 σ₀ A_pass k ω).stopped = true := by
  induction k with
  | zero => intro h; exact Bool.noConfusion h
  | succ k ih => exact alarm_stopped_stepK T A_pass ω _ ih

/-- **Through the first stop, the free run is the run over `K`**, for every `K`. -/
theorem runTileFreeM_eqK (k : ℕ)
    (hns : ∀ j < k, (runTilePrefixK T K st0 mass0 σ₀ A_pass j ω).stopped = false) :
    runTileFreeM T st0 mass0 σ₀ A_pass k ω =
      clearStop (runTilePrefixK T K st0 mass0 σ₀ A_pass k ω) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have h1 := ih (fun j hj => hns j (by omega))
    have h2 := hns k (by omega)
    have h3 : (runTilePrefixK T K st0 mass0 σ₀ A_pass k ω).spatialAlarm = false := by
      cases h : (runTilePrefixK T K st0 mass0 σ₀ A_pass k ω).spatialAlarm
      · rfl
      · rw [alarm_stoppedK T st0 mass0 σ₀ A_pass ω k h] at h2; exact Bool.noConfusion h2
    have h4 := clearStop_eq (runTilePrefixK T K st0 mass0 σ₀ A_pass k ω) (h2.trans h3.symm)
    change clearStop (stepTileExec T A_pass ω (runTileFreeM T st0 mass0 σ₀ A_pass k ω)) =
      clearStop (stepTileExecK T K A_pass ω (runTilePrefixK T K st0 mass0 σ₀ A_pass k ω))
    rw [h1, h4, clearStop_stepTileExecK]

/-- **An unstopped prefix of the run over `K` is the free run.** An unstopped prefix has no spatial
alarm (`alarm_stoppedK`). -/
theorem runTilePrefixK_eq_free {k : ℕ}
    (hns : (runTilePrefixK T K st0 mass0 σ₀ A_pass k ω).stopped = false) :
    runTilePrefixK T K st0 mass0 σ₀ A_pass k ω = runTileFreeM T st0 mass0 σ₀ A_pass k ω := by
  rw [runTileFreeM_eqK T st0 mass0 σ₀ A_pass ω k fun j hj =>
    runTilePrefixK_unstopped_of_le T st0 mass0 σ₀ A_pass ω hj.le hns]
  refine (clearStop_eq _ (hns.trans ?_)).symm
  cases h : (runTilePrefixK T K st0 mass0 σ₀ A_pass k ω).spatialAlarm
  · rfl
  · rw [alarm_stoppedK T st0 mass0 σ₀ A_pass ω k h] at hns; exact Bool.noConfusion hns

/-- Active sites of a prefix were active at entry. -/
lemma runTilePrefixK_active_subset (k : ℕ) :
    (runTilePrefixK T K st0 mass0 σ₀ A_pass k ω).curSt.activeSet ⊆ st0.activeSet := by
  induction k with
  | zero => exact (preconvertStateM_activeSet T.t st0 mass0 (T.preconvSet st0)).subset
  | succ k ih => exact (stepTileExecK_active_subset T K A_pass ω _).trans ih

/-- The active sites of the cascade box at a prefix lie in the passive set `passSet`. -/
lemma runTilePrefixK_active_sub_passSet (k : ℕ) :
    T.K_0 ∩ (runTilePrefixK T K st0 mass0 σ₀ A_pass k ω).curSt.activeSet ⊆ passSet T st0 :=
  Finset.inter_subset_inter_left (runTilePrefixK_active_subset T st0 mass0 σ₀ A_pass ω k)

end Run

/-! ## 4. The passive clauses at an unstopped prefix -/

/-- The passive bounds on `K` at one state. -/
def PassiveOn {T : TileConfig P H s l} (K : Finset (Torus3D H.L)) (A_pass : ℝ)
    (st : TileExecState P H T) : Prop :=
  ∀ i ∈ K, ∀ j ∈ K, ‖st.fullG i j‖ ≤ 2 * A_pass ∧
    ((i ∈ st.curSt.activeSet ∨ j ∈ st.curSt.activeSet) →
      torusSpatialWeight H.L i j * ‖st.fullG i j‖ ≤ 2 * A_pass)

/-- A state that passes the stopping test over `K` has the passive bounds on `K`. -/
lemma passiveOn_of_check {T : TileConfig P H s l} {K : Finset (Torus3D H.L)} {A_pass : ℝ}
    {st : TileExecState P H T} (h : checkStopThresholdsK T K A_pass st = false) :
    PassiveOn K A_pass st := by
  unfold checkStopThresholdsK at h
  simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not] at h
  have h8 := h.2
  push Not at h8
  exact fun i hi j hj => ⟨(h8 i hi j hj).1.le, fun ha => ((h8 i hi j hj).2 ha).le⟩

/-- **Not stopped implies the passive clauses over `K`**, given them at entry. -/
theorem runTilePrefixK_passive (T : TileConfig P H s l) {K : Finset (Torus3D H.L)}
    (st0 : GlobalStageState H.L) (mass0 : Torus3D H.L → ℝ) (σ₀ : Torus3D H.L → Bool) (A_pass : ℝ)
    (ω : TileOmega P H T) (h0 : PassiveOn K A_pass (initTileExecStateM T st0 mass0 σ₀)) (k : ℕ)
    (hns : (runTilePrefixK T K st0 mass0 σ₀ A_pass k ω).stopped = false) :
    PassiveOn K A_pass (runTilePrefixK T K st0 mass0 σ₀ A_pass k ω) := by
  induction k with
  | zero => exact h0
  | succ k ih =>
    have hk := ih (stepTileExecK_stopped_false_of_succ T A_pass ω _ hns)
    change PassiveOn K A_pass (stepTileExecK T K A_pass ω (runTilePrefixK T K st0 mass0 σ₀ A_pass k ω))
    rcases stepTileExecK_unstopped_cases T K A_pass ω (runTilePrefixK T K st0 mass0 σ₀ A_pass k ω) hns
      with hc | ⟨i, sl, rc, he⟩
    · exact passiveOn_of_check hc
    · rw [he]; exact hk

/-! ## 5. The failure event -/

/-- **Numerical failure event with the passive clause over `K`**, for the run over `K`. -/
def tileNumFailEventK (T : TileConfig P H s l) (K : Finset (Torus3D H.L)) (st0 : GlobalStageState H.L) (mass0 : Torus3D H.L → ℝ)
    (initSign : Torus3D H.L → Bool) (A_pass : ℝ) : Finset (TileOmega P H T) :=
  let run := runTilePrefixK T K st0 mass0 initSign A_pass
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

/-- With `K = T.K_0` the event is the original one. -/
theorem tileNumFailEventK_K0 (T : TileConfig P H s l) (st0 : GlobalStageState H.L)
    (mass0 : Torus3D H.L → ℝ) (initSign : Torus3D H.L → Bool) (A_pass : ℝ) :
    tileNumFailEventK T T.K_0 st0 mass0 initSign A_pass =
      tileNumFailEventM T st0 mass0 initSign A_pass := by
  have h : runTilePrefixK T T.K_0 st0 mass0 initSign A_pass =
      runTilePrefixM T st0 mass0 initSign A_pass := rfl
  unfold tileNumFailEventK
  rw [h]
  rfl

/-! ## 6. The prestate condition -/

/-- **`TilePrestateCondP` with the passive clauses over `K`.** -/
structure TilePrestateCondK (P : ScaleParams) (H : HorizonConfig P) {s l : ℕ}
    (T : TileConfig P H s l) (K : Finset (Torus3D H.L)) (A_pass C_pre : ℝ) (st : TileExecState P H T) : Prop where
  hC_ge1 : 1 ≤ C_pre
  hA_ge1 : 1 ≤ A_pass
  hHG : tilePhysOp T st * st.fullG = 1
  hGsym : st.fullGᵀ = st.fullG
  hsqA : ∀ i ∈ st.curSt.activeSet, st.sqrtA i * st.sqrtA i = tileSiteA T st i
  hpm_rem : ∀ i ∈ st.remSlots, i ∈ st.curSt.activeSet → st.portMass i = 1
  hpm_act : ∀ i ∈ st.curSt.activeSet, P.q ≤ st.portMass i ∧ st.portMass i ≤ 1
  hpm_term : ∀ i, i ∉ st.curSt.activeSet → st.portMass i = 0
  hrem_sub_Q0 : ∀ i ∈ st.remSlots, i ∈ T.Q_0
  hallAux_kind : T.allAux = true → ∀ i ∈ st.remSlots, i ∈ st.curSt.activeSet → (st.curSt.site i).kind = .auxiliary
  hr_bounds : ∀ i ∈ st.curSt.activeSet, P.c_r ≤ (st.curSt.site i).rExact.im ∧ ‖(st.curSt.site i).rExact‖ ≤ P.C_r
  hA_bounds : ∀ i ∈ st.curSt.activeSet, P.c_A ≤ ‖tileSiteA T st i‖ ∧ ‖tileSiteA T st i‖ ≤ P.C_A
  hell_bounds : ∀ i ∈ st.curSt.activeSet, (st.curSt.site i).kind = .auxiliary →
    P.c_A ≤ (st.curSt.site i).ℓ ∧ (st.curSt.site i).ℓ ≤ P.C_A
  hcoup_cons : ∀ i ∈ st.curSt.activeSet, (st.curSt.site i).kind = .coupled →
    (st.curSt.site i).a ^ 2 + st.portMass i * T.t = Replay.lambdaSq P.σ P.q H.m ∧
    (st.curSt.site i).a = Replay.reportVal P.σ P.q H.m (st.curSt.site i).clockIdx (Anderson3D.signVal (st.savedSign i))
  hclock_rem : ∀ i ∈ st.remSlots, (st.curSt.site i).kind = .coupled → (st.curSt.site i).clockIdx = s
  hclock_act : ∀ i ∈ st.curSt.activeSet,
    (st.curSt.site i).clockIdx = s ∨ (st.curSt.site i).clockIdx = s + 1
  haux_saved : ∀ i ∈ st.curSt.activeSet, (st.curSt.site i).kind = .auxiliary →
    (st.curSt.site i).pending = false →
    |(st.curSt.site i).a - Replay.reportVal P.σ P.q H.m (st.curSt.site i).clockIdx (Anderson3D.signVal (st.savedSign i))| ≤
      C_pre * Real.sqrt T.t
  hK0_diam : ∀ i ∈ T.K_0, ∀ j ∈ T.K_0,
    (ResetGeom.torusLinfDist H.L i j : ℝ) ≤ T.C_tile * T.t ^ (-7 : ℝ)
  hactive_vol : (H.L : ℝ) ^ 3 / C_pre ≤ (st.curSt.activeSet.card : ℝ)
  hW_decay : ∀ i ∈ st.curSt.activeSet, ∀ j ∈ st.curSt.activeSet,
    torusSpatialWeight H.L i j * ‖tilePhysW T st i j‖ ≤ C_pre
  hU_cap : ∀ i ∈ st.curSt.activeSet, ‖tileDiagU T st i‖ ≤ C_pre * T.t ^ Freedman.aStarPar
  hH_cap : ∀ i ∈ st.curSt.activeSet, TrialUpdates.rowFourthSumH (tilePhysH T st) i ≤ C_pre * T.Hscale
  hS_test : ∀ i ∈ T.Q_test, i ∈ st.curSt.activeSet →
    TrialUpdates.weightedDefectS (tilePhysH T st) (tileDiagU T st) i ≤ T.Mcap
  hS_strip : ∀ i ∈ st.curSt.activeSet, i ∉ T.Q_test →
    (∃ x ∈ T.Q_test, (ResetGeom.torusLinfDist H.L i x : ℝ) ≤ T.t ^ (-3 : ℝ)) →
    TrialUpdates.weightedDefectS (tilePhysH T st) (tileDiagU T st) i ≤ C_pre * T.M0
  hG_pass_unw : ∀ i ∈ K, ∀ j ∈ K, ‖st.fullG i j‖ ≤ 2 * A_pass
  hG_pass_wtd : ∀ i ∈ K, ∀ j ∈ K, (i ∈ st.curSt.activeSet ∨ j ∈ st.curSt.activeSet) →
    torusSpatialWeight H.L i j * ‖st.fullG i j‖ ≤ 2 * A_pass
  hG_pass_im : ∀ i ∈ K, (st.fullG i i).im ≤ 2 * A_pass
  hG_exp : ∀ i ∈ st.curSt.activeSet, ∀ j ∈ st.curSt.activeSet,
    ‖st.fullG i j‖ ≤ (C_pre / T.t) *
      Real.exp (-(T.t / C_pre) * max 0 ((ResetGeom.torusL1Dist H.L i j : ℝ) / 2 - C_pre * T.t ^ (-1.03 : ℝ)))
  hQ0_buffer : ∀ x ∈ T.Q_tile, ∀ y : Torus3D H.L, y ∉ T.Q_0 → T.t ^ (-5 : ℝ) ≤ (ResetGeom.torusL1Dist H.L x y : ℝ)
  hBroad_local : ∀ f : PortIdx T → ℂ,
    (1 / 2 : ℝ) * ∑ u : PortIdx T, ∑ v : PortIdx T,
      tilePortP T st u * tilePortP T st v * TrialUpdates.entryF (tilePortT T st) u v * ‖f u - f v‖ ^ 2 ≤
      C_pre * (Traces.cInner f (localPortEnergyGram T.Q_0 (H.clock 0) T.t *ᵥ f)).re
  hSharp_full :
    let Ω := {i : Torus3D H.L // i ∈ st.curSt.activeSet}
    let b2 : Ω ⊕ Ω → ℝ := fun p => match p with
      | .inl i => if i.1 ∈ st.remSlots then P.w else 0
      | .inr i => if i.1 ∈ st.remSlots then P.q else st.portMass i.1
    let p_site : Ω → ℝ := fun i => TrialUpdates.pSite (st.curSt.site i.1).rExact (tileSiteA T st i.1)
    let P2 : Ω ⊕ Ω → ℝ := fun p => Real.sqrt (b2 p) * p_site (Sum.elim id id p)
    let F2 : Ω ⊕ Ω → Ω ⊕ Ω → ℝ := fun u v =>
      Real.sqrt (b2 u) * Real.sqrt (b2 v) * ‖tilePhysH T st (Sum.elim id id u).1 (Sum.elim id id v).1‖ ^ 2
    let A2 : Ω ⊕ Ω → Ω ⊕ Ω → ℝ := fun u v => P2 u * F2 u v * P2 v
    ∀ z : Ω ⊕ Ω → ℂ, ∑ a : Ω ⊕ Ω, z a = 0 →
      let z_push : Torus3D H.L → ℂ := fun x =>
        if hx : x ∈ st.curSt.activeSet then z (.inl ⟨x, hx⟩) + z (.inr ⟨x, hx⟩) else 0
      ∃ X_z : ℝ,
        (∀ f : Ω ⊕ Ω → ℝ,
          2 * (∑ a : Ω ⊕ Ω, (z a).re * f a) - Replay.dirichletForm A2 f ≤ X_z) ∧
        X_z ≤ (1 + C_pre * T.t ^ Freedman.kPar) *
            (∑ a : Ω ⊕ Ω, if P2 a = 0 then 0 else (P2 a)⁻¹ ^ 2 * ‖z a‖ ^ 2) +
          C_pre * T.t * TrialUpdates.torusInvLap H.L z_push
  hmarks_alarm : st.spatialAlarm = false

/-- The condition over a set implies the condition over a smaller one. -/
theorem TilePrestateCondK.mono {T : TileConfig P H s l} {K K' : Finset (Torus3D H.L)}
    {A_pass C_pre : ℝ} {st : TileExecState P H T} (h : TilePrestateCondK P H T K A_pass C_pre st)
    (hK : K' ⊆ K) : TilePrestateCondK P H T K' A_pass C_pre st where
  hC_ge1 := h.hC_ge1
  hA_ge1 := h.hA_ge1
  hHG := h.hHG
  hGsym := h.hGsym
  hsqA := h.hsqA
  hpm_rem := h.hpm_rem
  hpm_act := h.hpm_act
  hpm_term := h.hpm_term
  hrem_sub_Q0 := h.hrem_sub_Q0
  hallAux_kind := h.hallAux_kind
  hr_bounds := h.hr_bounds
  hA_bounds := h.hA_bounds
  hell_bounds := h.hell_bounds
  hcoup_cons := h.hcoup_cons
  hclock_rem := h.hclock_rem
  hclock_act := h.hclock_act
  haux_saved := h.haux_saved
  hK0_diam := h.hK0_diam
  hactive_vol := h.hactive_vol
  hW_decay := h.hW_decay
  hU_cap := h.hU_cap
  hH_cap := h.hH_cap
  hS_test := h.hS_test
  hS_strip := h.hS_strip
  hG_pass_unw := fun i hi j hj => h.hG_pass_unw i (hK hi) j (hK hj)
  hG_pass_wtd := fun i hi j hj => h.hG_pass_wtd i (hK hi) j (hK hj)
  hG_pass_im := fun i hi => h.hG_pass_im i (hK hi)
  hG_exp := h.hG_exp
  hQ0_buffer := h.hQ0_buffer
  hBroad_local := h.hBroad_local
  hSharp_full := h.hSharp_full
  hmarks_alarm := h.hmarks_alarm

theorem TilePrestateCondP.toK0 {T : TileConfig P H s l} {A_pass C_pre : ℝ} {st : TileExecState P H T}
    (h : TilePrestateCondP P H T A_pass C_pre st) : TilePrestateCondK P H T T.K_0 A_pass C_pre st where
  hC_ge1 := h.hC_ge1
  hA_ge1 := h.hA_ge1
  hHG := h.hHG
  hGsym := h.hGsym
  hsqA := h.hsqA
  hpm_rem := h.hpm_rem
  hpm_act := h.hpm_act
  hpm_term := h.hpm_term
  hrem_sub_Q0 := h.hrem_sub_Q0
  hallAux_kind := h.hallAux_kind
  hr_bounds := h.hr_bounds
  hA_bounds := h.hA_bounds
  hell_bounds := h.hell_bounds
  hcoup_cons := h.hcoup_cons
  hclock_rem := h.hclock_rem
  hclock_act := h.hclock_act
  haux_saved := h.haux_saved
  hK0_diam := h.hK0_diam
  hactive_vol := h.hactive_vol
  hW_decay := h.hW_decay
  hU_cap := h.hU_cap
  hH_cap := h.hH_cap
  hS_test := h.hS_test
  hS_strip := h.hS_strip
  hG_pass_unw := h.hG_pass_unw
  hG_pass_wtd := h.hG_pass_wtd
  hG_pass_im := h.hG_pass_im
  hG_exp := h.hG_exp
  hQ0_buffer := h.hQ0_buffer
  hBroad_local := h.hBroad_local
  hSharp_full := h.hSharp_full
  hmarks_alarm := h.hmarks_alarm

theorem TilePrestateCondK.toP {T : TileConfig P H s l} {A_pass C_pre : ℝ} {st : TileExecState P H T}
    (h : TilePrestateCondK P H T T.K_0 A_pass C_pre st) : TilePrestateCondP P H T A_pass C_pre st where
  hC_ge1 := h.hC_ge1
  hA_ge1 := h.hA_ge1
  hHG := h.hHG
  hGsym := h.hGsym
  hsqA := h.hsqA
  hpm_rem := h.hpm_rem
  hpm_act := h.hpm_act
  hpm_term := h.hpm_term
  hrem_sub_Q0 := h.hrem_sub_Q0
  hallAux_kind := h.hallAux_kind
  hr_bounds := h.hr_bounds
  hA_bounds := h.hA_bounds
  hell_bounds := h.hell_bounds
  hcoup_cons := h.hcoup_cons
  hclock_rem := h.hclock_rem
  hclock_act := h.hclock_act
  haux_saved := h.haux_saved
  hK0_diam := h.hK0_diam
  hactive_vol := h.hactive_vol
  hW_decay := h.hW_decay
  hU_cap := h.hU_cap
  hH_cap := h.hH_cap
  hS_test := h.hS_test
  hS_strip := h.hS_strip
  hG_pass_unw := h.hG_pass_unw
  hG_pass_wtd := h.hG_pass_wtd
  hG_pass_im := h.hG_pass_im
  hG_exp := h.hG_exp
  hQ0_buffer := h.hQ0_buffer
  hBroad_local := h.hBroad_local
  hSharp_full := h.hSharp_full
  hmarks_alarm := h.hmarks_alarm

/-- With `K = T.K_0` the condition is the original one. -/
theorem tilePrestateCondK_K0 {T : TileConfig P H s l} {A_pass C_pre : ℝ} {st : TileExecState P H T} :
    TilePrestateCondK P H T T.K_0 A_pass C_pre st ↔ TilePrestateCondP P H T A_pass C_pre st :=
  ⟨TilePrestateCondK.toP, TilePrestateCondP.toK0⟩

/-- **The original condition implies the corrected one.** -/
theorem TilePrestateCondP.toPassSet {T : TileConfig P H s l} {A_pass C_pre : ℝ}
    {st : TileExecState P H T} (h : TilePrestateCondP P H T A_pass C_pre st)
    (st0 : GlobalStageState H.L) : TilePrestateCondK P H T (passSet T st0) A_pass C_pre st :=
  h.toK0.mono (passSet_sub_K0 T st0)

end

end Anderson3D.OrdinaryTile
