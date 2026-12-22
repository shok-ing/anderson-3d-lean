import Anderson3D.GapTransWood

/-!
# Transfer stored → exact, 3: the elementary operations of a trial

One unstopped step of `stepTileExec` is one of `opSkip`, `opAux`, `opFlip`, `opCasc` (followed by the
record update), or an aborted cascade.  The chosen operation depends only on discrete data.
-/

namespace Anderson3D.GapTrans

open scoped BigOperators
open Anderson3D Anderson3D.StageState Anderson3D.OrdinaryTile Anderson3D.GapLoc
open AndersonTools

noncomputable section

variable {P : ScaleParams} {H : HorizonConfig P} {s l : ℕ}

abbrev Rds (T : TileConfig P H s l) := Finset (TileCoord H.L T.numSlots T.U_phys (H.m - s))

def opSkip (T : TileConfig P H s l) (st : TileExecState P H T) (c : ℕ) (rd : Rds T) : TileExecState P H T :=
  { st with stepIdx := st.stepIdx + 1, remSlots := st.remSlots.eraseIdx c, readCoords := rd }

/-- Physical increment at an auxiliary slot. -/
def dyAux (T : TileConfig P H s l) (st : TileExecState P H T) (x : Torus3D H.L) (ξ : Bool) : ℂ :=
  (auxSlotUpdate P T.t (st.curSt.site x) ξ (st.fullG x x)).2.1

def opAux (T : TileConfig P H s l) (st : TileExecState P H T) (c : ℕ) (x : Torus3D H.L) (ξ : Bool)
    (rd : Rds T) : TileExecState P H T :=
  { st with
    stepIdx := st.stepIdx + 1, remSlots := st.remSlots.eraseIdx c,
    curSt := { st.curSt with site := fun i => if i = x then
      (auxSlotUpdate P T.t (st.curSt.site x) ξ (st.fullG x x)).1 else st.curSt.site i },
    portMass := fun i => if i = x then P.q else st.portMass i,
    editedSet := insert x st.editedSet,
    cumDiagShift := fun i => st.cumDiagShift i + if i = x then dyAux T st x ξ else 0,
    fullG := woodburyUpdateRes st.fullG {x} fun z => if z = x then dyAux T st x ξ else 0,
    readCoords := rd }

/-- Report increment at a coupled slot. -/
def dlt (st0 : SiteData) (P : ScaleParams) (H : HorizonConfig P) (s : ℕ) (sg f : Bool) : ℝ :=
  Anderson3D.signVal (xor sg f) * Replay.reportMag P.σ P.q H.m (s + 1) - st0.a

/-- Physical increment at a coupled slot. -/
def dyFlip (T : TileConfig P H s l) (st : TileExecState P H T) (x : Torus3D H.L) (f : Bool) : ℂ :=
  (coupledSlotUpdate P H s (st.curSt.site x) (st.savedSign x) f).2.1

def opFlip (T : TileConfig P H s l) (st : TileExecState P H T) (c : ℕ) (x : Torus3D H.L) (f : Bool)
    (rd : Rds T) : TileExecState P H T :=
  { st with
    stepIdx := st.stepIdx + 1, remSlots := st.remSlots.eraseIdx c,
    curSt := { st.curSt with site := fun i => if i = x then
      (coupledSlotUpdate P H s (st.curSt.site x) (st.savedSign x) f).1 else st.curSt.site i },
    portMass := fun i => if i = x then P.q else st.portMass i,
    sqrtA := fun i => if i = x then st.sqrtA x /
      (1 - (dlt (st.curSt.site x) P H s (st.savedSign x) f : ℂ) * (st.curSt.site x).rExact) else st.sqrtA i,
    savedSign := fun i => if i = x then xor (st.savedSign x) f else st.savedSign i,
    editedSet := insert x st.editedSet,
    cumDiagShift := fun i => st.cumDiagShift i + if i = x then dyFlip T st x f else 0,
    fullG := woodburyUpdateRes st.fullG {x} fun z => if z = x then dyFlip T st x f else 0,
    readCoords := rd }

/-- Physical increments of a cascade. -/
def dyCasc (T : TileConfig P H s l) (st : TileExecState P H T) (Z : Finset (Torus3D H.L))
    (fin : Torus3D H.L → Bool) : Torus3D H.L → ℂ := fun z =>
  if z ∈ Z then ((P.σ * Anderson3D.signVal (fin z) : ℝ) : ℂ) - tilePhysDiag T st z else 0

def opCasc (T : TileConfig P H s l) (st : TileExecState P H T) (c : ℕ) (Z mk : Finset (Torus3D H.L))
    (fin : Torus3D H.L → Bool) (rd : Rds T) : TileExecState P H T :=
  { st with
    stepIdx := st.stepIdx + 1, remSlots := st.remSlots.eraseIdx c,
    curSt := { st.curSt with site := fun i => if i ∈ Z then
      { (st.curSt.site i) with
        kind := .terminal, a := P.σ * Anderson3D.signVal (fin i), clockIdx := H.m } else st.curSt.site i },
    portMass := fun i => if i ∈ Z then 0 else st.portMass i,
    editedSet := st.editedSet ∪ Z,
    cumDiagShift := fun i => st.cumDiagShift i + dyCasc T st Z fin i,
    fullG := woodburyUpdateRes st.fullG Z (dyCasc T st Z fin),
    marksSet := st.marksSet ∪ mk, spatialAlarm := checkSpatialAlarm T (st.marksSet ∪ mk),
    readCoords := rd }

/-- Bit port of a slot. -/
def bitP (T : TileConfig P H s l) (x : Torus3D H.L) : Finset (PortIdx T) :=
  Finset.univ.filter fun p : PortIdx T => portSite T p = x ∧ portIsBit T p = true

/-- Ports of a cascade. -/
def cascP (T : TileConfig P H s l) (st : TileExecState P H T) (Z : Finset (Torus3D H.L)) :
    Finset (PortIdx T) :=
  Finset.univ.filter fun p : PortIdx T => portSite T p ∈ Z ∧ 0 < tilePortMass2 T st p

section Steps
variable (T : TileConfig P H s l) (A : ℝ) (ω : TileOmega P H T) (st : TileExecState P H T)

lemma step_norem (hk : st.stepIdx < T.numSlots) (hs : st.stopped = false)
    (hr : ¬ (omegaLehmer T ω ⟨st.stepIdx, hk⟩).val < st.remSlots.length) :
    ∃ rd, stepTileExec T A ω st = opSkip T st (omegaLehmer T ω ⟨st.stepIdx, hk⟩).val rd := by
  refine ⟨(stepTileExec T A ω st).readCoords, ?_⟩
  unfold stepTileExec opSkip
  simp only [hk, ↓reduceDIte, hs, Bool.false_eq_true, ↓reduceIte, hr]
  rw [List.eraseIdx_of_length_le (not_lt.mp hr)]

variable (hk : st.stepIdx < T.numSlots) (hs : st.stopped = false)
  (hr : (omegaLehmer T ω ⟨st.stepIdx, hk⟩).val < st.remSlots.length)
include hs

lemma step_skip (h : (st.curSt.site (st.remSlots[(omegaLehmer T ω ⟨st.stepIdx, hk⟩).val]'hr)).kind = .terminal) :
    ∃ rd, stepTileExec T A ω st = opSkip T st (omegaLehmer T ω ⟨st.stepIdx, hk⟩).val rd := by
  refine ⟨(stepTileExec T A ω st).readCoords, ?_⟩
  unfold stepTileExec opSkip
  simp only [hk, ↓reduceDIte, hs, Bool.false_eq_true, ↓reduceIte, hr, h]

lemma step_aux (h : (st.curSt.site (st.remSlots[(omegaLehmer T ω ⟨st.stepIdx, hk⟩).val]'hr)).kind ≠ .terminal)
    (h' : (st.curSt.site (st.remSlots[(omegaLehmer T ω ⟨st.stepIdx, hk⟩).val]'hr)).kind = .auxiliary ∨
      T.allAux = true) :
    ∃ rd, stepTileExec T A ω st = advanceTileRecords T A st
      (opAux T st (omegaLehmer T ω ⟨st.stepIdx, hk⟩).val
        (st.remSlots[(omegaLehmer T ω ⟨st.stepIdx, hk⟩).val]'hr) (omegaAuxBit T ω ⟨st.stepIdx, hk⟩) rd)
      (bitP T (st.remSlots[(omegaLehmer T ω ⟨st.stepIdx, hk⟩).val]'hr)) fun _ _ => true := by
  refine ⟨(stepTileExec T A ω st).readCoords, ?_⟩
  unfold stepTileExec opAux
  simp only [hk, ↓reduceDIte, hs, Bool.false_eq_true, ↓reduceIte, hr, h, h']
  rfl

lemma step_flip (h : (st.curSt.site (st.remSlots[(omegaLehmer T ω ⟨st.stepIdx, hk⟩).val]'hr)).kind ≠ .terminal)
    (h' : ¬ ((st.curSt.site (st.remSlots[(omegaLehmer T ω ⟨st.stepIdx, hk⟩).val]'hr)).kind = .auxiliary ∨
      T.allAux = true))
    (hl : ¬ (T.isLate = true ∧ 1 ≤ s ∧
      omegaNextFlip T ω (st.remSlots[(omegaLehmer T ω ⟨st.stepIdx, hk⟩).val]'hr) = true)) :
    ∃ rd, stepTileExec T A ω st = advanceTileRecords T A st
      (opFlip T st (omegaLehmer T ω ⟨st.stepIdx, hk⟩).val
        (st.remSlots[(omegaLehmer T ω ⟨st.stepIdx, hk⟩).val]'hr)
        (omegaNextFlip T ω (st.remSlots[(omegaLehmer T ω ⟨st.stepIdx, hk⟩).val]'hr)) rd)
      (bitP T (st.remSlots[(omegaLehmer T ω ⟨st.stepIdx, hk⟩).val]'hr)) fun _ _ => true := by
  refine ⟨(stepTileExec T A ω st).readCoords, ?_⟩
  unfold stepTileExec opFlip
  simp only [hk, ↓reduceDIte, hs, Bool.false_eq_true, ↓reduceIte, hr, h, h', hl]
  rfl

lemma step_casc (h : (st.curSt.site (st.remSlots[(omegaLehmer T ω ⟨st.stepIdx, hk⟩).val]'hr)).kind ≠ .terminal)
    (h' : ¬ ((st.curSt.site (st.remSlots[(omegaLehmer T ω ⟨st.stepIdx, hk⟩).val]'hr)).kind = .auxiliary ∨
      T.allAux = true))
    (hl : T.isLate = true ∧ 1 ≤ s ∧
      omegaNextFlip T ω (st.remSlots[(omegaLehmer T ω ⟨st.stepIdx, hk⟩).val]'hr) = true)
    (hab : (slotCascade T ω st (st.remSlots[(omegaLehmer T ω ⟨st.stepIdx, hk⟩).val]'hr)).aborted = false) :
    ∃ rd, stepTileExec T A ω st = advanceTileRecords T A st
      (opCasc T st (omegaLehmer T ω ⟨st.stepIdx, hk⟩).val
        (slotCascade T ω st (st.remSlots[(omegaLehmer T ω ⟨st.stepIdx, hk⟩).val]'hr)).queried
        (slotCascade T ω st (st.remSlots[(omegaLehmer T ω ⟨st.stepIdx, hk⟩).val]'hr)).marked
        (omegaFinalSign T st.savedSign ω) rd)
      (cascP T st (slotCascade T ω st (st.remSlots[(omegaLehmer T ω ⟨st.stepIdx, hk⟩).val]'hr)).queried)
      fun i j => decide (T.Ralarm < 10 * ResetGeom.torusLinfDist H.L i
          (st.remSlots[(omegaLehmer T ω ⟨st.stepIdx, hk⟩).val]'hr) ∧
        T.Ralarm < 10 * ResetGeom.torusLinfDist H.L j
          (st.remSlots[(omegaLehmer T ω ⟨st.stepIdx, hk⟩).val]'hr)) := by
  refine ⟨(stepTileExec T A ω st).readCoords, ?_⟩
  unfold slotCascade at hab
  unfold stepTileExec opCasc
  simp only [hk, ↓reduceDIte, hs, Bool.false_eq_true, ↓reduceIte, hr, h, h', hl, and_self, hab]
  rfl

lemma step_abort (h : (st.curSt.site (st.remSlots[(omegaLehmer T ω ⟨st.stepIdx, hk⟩).val]'hr)).kind ≠ .terminal)
    (h' : ¬ ((st.curSt.site (st.remSlots[(omegaLehmer T ω ⟨st.stepIdx, hk⟩).val]'hr)).kind = .auxiliary ∨
      T.allAux = true))
    (hl : T.isLate = true ∧ 1 ≤ s ∧
      omegaNextFlip T ω (st.remSlots[(omegaLehmer T ω ⟨st.stepIdx, hk⟩).val]'hr) = true)
    (hab : (slotCascade T ω st (st.remSlots[(omegaLehmer T ω ⟨st.stepIdx, hk⟩).val]'hr)).aborted = true) :
    (stepTileExec T A ω st).spatialAlarm = true := by
  unfold slotCascade at hab
  unfold stepTileExec
  simp only [hk, ↓reduceDIte, hs, Bool.false_eq_true, ↓reduceIte, hr, h, h', hl, and_self, hab]

end Steps

/-! ## Congruence of the cascade -/

lemma bfs_congr {L : ℕ} [NeZero L] (Bc R0 : ℕ) (e e' : Finset (Torus3D L)) (sv sv' fs fs' : Torus3D L → Bool)
    (x : Torus3D L)
    (he : ∀ z, ResetGeom.torusLinfDist L x z ≤ (Bc + 1) * R0 → (z ∈ e ↔ z ∈ e'))
    (hs : ∀ z, ResetGeom.torusLinfDist L x z ≤ (Bc + 1) * R0 → z ∈ e → (sv z = sv' z ∧ fs z = fs' z)) :
    bfsCascade Bc R0 e sv fs x = bfsCascade Bc R0 e' sv' fs' x := by
  let ini : CascadeState L := { marked := {x}, frontier := {x}, queried := {x}, aborted := false }
  have key : ∀ n ≤ Bc + 1,
      (Nat.rec (motive := fun _ => CascadeState L) ini (fun _ prev => bfsCascadeWave Bc R0 e sv fs prev) n) =
      (Nat.rec (motive := fun _ => CascadeState L) ini (fun _ prev => bfsCascadeWave Bc R0 e' sv' fs' prev) n) ∧
      ∀ u ∈ (Nat.rec (motive := fun _ => CascadeState L) ini
        (fun _ prev => bfsCascadeWave Bc R0 e sv fs prev) n).frontier, ResetGeom.torusLinfDist L x u ≤ n * R0 := by
    intro n
    induction n with
    | zero =>
      intro _
      refine ⟨rfl, fun u hu => ?_⟩
      have : u = x := Finset.mem_singleton.mp hu
      rw [this, StageState.torusLinfDist_reset_eq_sweep, SweepCommit.torusLinfDist_self]; exact Nat.zero_le _
    | succ n ih =>
      intro hn
      obtain ⟨h1, h2⟩ := ih (by omega)
      dsimp only
      rw [← h1]
      generalize (Nat.rec (motive := fun _ => CascadeState L) ini
        (fun _ prev => bfsCascadeWave Bc R0 e sv fs prev) n) = cs at h2 ⊢
      have hd : ∀ z, (∃ u ∈ cs.frontier, ResetGeom.torusLinfDist L u z ≤ R0) →
          ResetGeom.torusLinfDist L x z ≤ (n + 1) * R0 := by
        rintro z ⟨u, hu, huz⟩
        have := by
          have h := SweepCommit.torusLinfDist_triangle x u z
          simpa only [← StageState.torusLinfDist_reset_eq_sweep] using h
        have h3 := h2 u hu
        calc _ ≤ _ := this
          _ ≤ n * R0 + R0 := by omega
          _ = (n + 1) * R0 := by ring
      have hd' : ∀ z, (∃ u ∈ cs.frontier, ResetGeom.torusLinfDist L u z ≤ R0) →
          ResetGeom.torusLinfDist L x z ≤ (Bc + 1) * R0 := fun z hz =>
        (hd z hz).trans (Nat.mul_le_mul_right _ hn)
      have hQ : (e.filter fun z => z ∉ cs.queried ∧ ∃ u ∈ cs.frontier, ResetGeom.torusLinfDist L u z ≤ R0) =
          e'.filter fun z => z ∉ cs.queried ∧ ∃ u ∈ cs.frontier, ResetGeom.torusLinfDist L u z ≤ R0 := by
        ext z
        simp only [Finset.mem_filter]
        constructor
        · rintro ⟨h, h'⟩; exact ⟨(he z (hd' z h'.2)).1 h, h'⟩
        · rintro ⟨h, h'⟩; exact ⟨(he z (hd' z h'.2)).2 h, h'⟩
      have hM : ((e.filter fun z => z ∉ cs.queried ∧ ∃ u ∈ cs.frontier, ResetGeom.torusLinfDist L u z ≤ R0).filter
            fun z => fs z ≠ sv z) =
          (e.filter fun z => z ∉ cs.queried ∧ ∃ u ∈ cs.frontier, ResetGeom.torusLinfDist L u z ≤ R0).filter
            fun z => fs' z ≠ sv' z := by
        refine Finset.filter_congr fun z hz => ?_
        obtain ⟨hz1, hz2⟩ := Finset.mem_filter.mp hz
        obtain ⟨g1, g2⟩ := hs z (hd' z hz2.2) hz1
        rw [g1, g2]
      refine ⟨?_, fun u hu => ?_⟩
      · unfold bfsCascadeWave
        dsimp only
        rw [← hQ, ← hM]
      · unfold bfsCascadeWave at hu
        dsimp only at hu
        split_ifs at hu with c1 c2
        · exact (h2 u hu).trans (Nat.mul_le_mul_right _ (Nat.le_succ n))
        · exact absurd hu (Finset.notMem_empty _)
        · exact hd u (Finset.mem_filter.mp (Finset.mem_filter.mp hu).1).2.2
  exact (key (Bc + 1) le_rfl).1

end

end Anderson3D.GapTrans
