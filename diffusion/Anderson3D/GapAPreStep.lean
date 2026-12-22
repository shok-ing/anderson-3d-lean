import Anderson3D.TileMatrixMoments

/-!
# Part A, prestates: the shape of one unstopped tile step

`stepTileExec` is unfolded once and for all. An unstopped step from an unstopped state is a skip,
an auxiliary slot, a coupled slot, or a completed cascade (`stepShape_of_unstopped`). The replies
(`ξ`, `f`, `fin`) are arbitrary Booleans: nothing says that they are the true signs of the
environment.
-/

namespace Anderson3D.OrdinaryTile.GapAPre

open scoped BigOperators Matrix ComplexOrder Matrix.Norms.L2Operator
open Anderson3D Anderson3D.StageState Anderson3D.OrdinaryTile
open AndersonTools

noncomputable section

variable {P : ScaleParams} {H : HorizonConfig P} {s l : ℕ} {T : TileConfig P H s l}

/-- Reads of the step (irrelevant for the numerical state). -/
abbrev Reads (T : TileConfig P H s l) := Finset (TileCoord H.L T.numSlots T.U_phys (H.m - s))

/-- State after an auxiliary slot, before the records are advanced. -/
def preAux (st : TileExecState P H T) (x : Torus3D H.L) (ξ : Bool) (rc : Reads T) :
    TileExecState P H T :=
  let upd := auxSlotUpdate P T.t (st.curSt.site x) ξ (st.fullG x x)
  let dZ : Torus3D H.L → ℂ := fun z => if z = x then upd.2.1 else 0
  { st with
    stepIdx := st.stepIdx + 1, remSlots := st.remSlots.erase x,
    curSt := { st.curSt with site := fun i => if i = x then upd.1 else st.curSt.site i },
    portMass := fun i => if i = x then P.q else st.portMass i,
    editedSet := insert x st.editedSet,
    cumDiagShift := fun i => st.cumDiagShift i + dZ i,
    fullG := woodburyUpdateRes st.fullG {x} dZ, readCoords := rc }

/-- State after a coupled slot, before the records are advanced. -/
def preCpl (st : TileExecState P H T) (x : Torus3D H.L) (f : Bool) (rc : Reads T) :
    TileExecState P H T :=
  let upd := coupledSlotUpdate P H s (st.curSt.site x) (st.savedSign x) f
  let dZ : Torus3D H.L → ℂ := fun z => if z = x then upd.2.1 else 0
  { st with
    stepIdx := st.stepIdx + 1, remSlots := st.remSlots.erase x,
    curSt := { st.curSt with site := fun i => if i = x then upd.1 else st.curSt.site i },
    portMass := fun i => if i = x then P.q else st.portMass i,
    sqrtA := fun i => if i = x then
      st.sqrtA x / (1 - (upd.2.2.1 : ℂ) * (st.curSt.site x).rExact) else st.sqrtA i,
    savedSign := fun i => if i = x then upd.2.2.2 else st.savedSign i,
    editedSet := insert x st.editedSet,
    cumDiagShift := fun i => st.cumDiagShift i + dZ i,
    fullG := woodburyUpdateRes st.fullG {x} dZ, readCoords := rc }

/-- The cascade explored from the root `x` with final signs `fin`. -/
def casc (st : TileExecState P H T) (x : Torus3D H.L) (fin : Torus3D H.L → Bool) :
    CascadeState H.L :=
  bfsCascade T.B_cap T.R0 (st.curSt.activeSet \ st.curSt.pendingSet) st.savedSign fin x

/-- Diagonal change of a cascade that installs `Z`. -/
def cascShift (st : TileExecState P H T) (Z : Finset (Torus3D H.L)) (fin : Torus3D H.L → Bool) :
    Torus3D H.L → ℂ := fun z =>
  if z ∈ Z then ((P.σ * Anderson3D.signVal (fin z) : ℝ) : ℂ) - tilePhysDiag T st z else 0

/-- Site data after the installation of `Z`. -/
def cascSite (st : TileExecState P H T) (Z : Finset (Torus3D H.L)) (fin : Torus3D H.L → Bool)
    (i : Torus3D H.L) : SiteData :=
  if i ∈ Z then
    { (st.curSt.site i) with
      kind := .terminal, a := P.σ * Anderson3D.signVal (fin i), clockIdx := H.m }
  else st.curSt.site i

/-- State after a completed cascade, before the records are advanced. -/
def preCasc (st : TileExecState P H T) (x : Torus3D H.L) (fin : Torus3D H.L → Bool)
    (rc : Reads T) : TileExecState P H T :=
  let cs := casc st x fin
  { st with
    stepIdx := st.stepIdx + 1, remSlots := st.remSlots.erase x,
    curSt := { st.curSt with site := cascSite st cs.queried fin },
    portMass := fun i => if i ∈ cs.queried then 0 else st.portMass i,
    editedSet := st.editedSet ∪ cs.queried,
    cumDiagShift := fun i => st.cumDiagShift i + cascShift st cs.queried fin i,
    fullG := woodburyUpdateRes st.fullG cs.queried (cascShift st cs.queried fin),
    marksSet := st.marksSet ∪ cs.marked,
    spatialAlarm := checkSpatialAlarm T (st.marksSet ∪ cs.marked), readCoords := rc }

/-- Bit port of `x`. -/
def bitPorts (T : TileConfig P H s l) (x : Torus3D H.L) : Finset (PortIdx T) :=
  Finset.univ.filter fun p : PortIdx T => portSite T p = x ∧ portIsBit T p = true

/-- Ports removed by a cascade that installs `Z`. -/
def cascPorts (st : TileExecState P H T) (Z : Finset (Torus3D H.L)) : Finset (PortIdx T) :=
  Finset.univ.filter fun p : PortIdx T => portSite T p ∈ Z ∧ 0 < tilePortMass2 T st p

/-- The possible forms of an unstopped step. -/
inductive StepShape (A_pass : ℝ) (st st' : TileExecState P H T) : Prop
  | skip (i : ℕ) (sl : List (Torus3D H.L)) (rc : Reads T)
      (hsl : sl.Sublist st.remSlots)
      (hact : ∀ y ∈ st.curSt.activeSet, y ∈ st.remSlots → y ∈ sl)
      (h : st' = { st with stepIdx := i, remSlots := sl, readCoords := rc })
  | aux (x : Torus3D H.L) (ξ : Bool) (rc : Reads T) (hx : x ∈ st.remSlots)
      (hk : (st.curSt.site x).kind ≠ .terminal)
      (ha : (st.curSt.site x).kind = .auxiliary ∨ T.allAux = true)
      (h : st' = advanceTileRecords T A_pass st (preAux st x ξ rc) (bitPorts T x) (fun _ _ => true))
  | cpl (x : Torus3D H.L) (f : Bool) (rc : Reads T) (hx : x ∈ st.remSlots)
      (hk : (st.curSt.site x).kind = .coupled) (ha : T.allAux = false)
      (h : st' = advanceTileRecords T A_pass st (preCpl st x f rc) (bitPorts T x) (fun _ _ => true))
  | casc (x : Torus3D H.L) (fin : Torus3D H.L → Bool) (rc : Reads T)
      (far : Torus3D H.L → Torus3D H.L → Bool) (hx : x ∈ st.remSlots)
      (hk : (st.curSt.site x).kind = .coupled) (ha : T.allAux = false) (hlate : T.isLate = true)
      (hab : (casc st x fin).aborted = false)
      (h : st' = advanceTileRecords T A_pass st (preCasc st x fin rc)
        (cascPorts st (casc st x fin).queried) far)

/-- **Every unstopped step has one of the four shapes**, for every sample `ω`. -/
theorem stepShape_of_unstopped (A_pass : ℝ) (ω : TileOmega P H T) (st : TileExecState P H T)
    (hnd : st.remSlots.Nodup) (hstop' : (stepTileExec T A_pass ω st).stopped = false) :
    StepShape A_pass st (stepTileExec T A_pass ω st) := by
  have hstop : st.stopped = false := stepTileExec_stopped_false_of_succ T A_pass ω st hstop'
  revert hstop'
  by_cases hk : st.stepIdx < T.numSlots
  · by_cases hrem : (omegaLehmer T ω ⟨st.stepIdx, hk⟩).val < st.remSlots.length
    · have herase := list_eraseIdx_eq_erase_of_nodup st.remSlots hnd _ hrem
      set x := st.remSlots[(omegaLehmer T ω ⟨st.stepIdx, hk⟩).val]'hrem with hx_def
      have hx : x ∈ st.remSlots := List.getElem_mem hrem
      by_cases hterm : (st.curSt.site x).kind = .terminal
      · intro _
        have he : stepTileExec T A_pass ω st = { st with
            stepIdx := st.stepIdx + 1, remSlots := st.remSlots.erase x
            readCoords := insert (TileCoord.slot ⟨st.stepIdx, hk⟩) st.readCoords } := by
          unfold stepTileExec
          simp only [hk, hstop, hrem, ↓reduceDIte, Bool.false_eq_true, ↓reduceIte, ← hx_def, hterm,
            herase]
        rw [he]
        refine .skip _ _ _ List.erase_sublist (fun y hy hyr => ?_) rfl
        exact (List.mem_erase_of_ne (fun h => (Finset.mem_filter.mp hy).2 (by rw [h]; exact hterm))).2 hyr
      · by_cases haux : (st.curSt.site x).kind = .auxiliary ∨ T.allAux = true
        · intro _
          refine .aux x (omegaAuxBit T ω ⟨st.stepIdx, hk⟩)
            (insert (TileCoord.slot ⟨st.stepIdx, hk⟩) st.readCoords) hx hterm haux ?_
          unfold stepTileExec
          simp only [hk, hstop, hrem, ↓reduceDIte, Bool.false_eq_true, ↓reduceIte, ← hx_def, hterm,
            haux, herase]
          rfl
        · have hc : (st.curSt.site x).kind = .coupled := by
            cases h : (st.curSt.site x).kind with
            | coupled => rfl
            | auxiliary => exact absurd (Or.inl h) haux
            | terminal => exact absurd h hterm
          have hall : T.allAux = false := by
            cases h : T.allAux with
            | false => rfl
            | true => exact absurd (Or.inr h) haux
          by_cases hrev : T.isLate = true ∧ 1 ≤ s ∧ omegaNextFlip T ω x = true
          · cases hab : (casc st x (omegaFinalSign T st.savedSign ω)).aborted with
            | true =>
              have hab' := hab
              unfold casc at hab'
              intro h
              unfold stepTileExec at h
              simp only [hk, hstop, hrem, ↓reduceDIte, Bool.false_eq_true, ↓reduceIte, ← hx_def,
                hterm, haux, hrev, and_self, hab'] at h
              exact Bool.noConfusion h
            | false =>
              intro _
              have hab' := hab
              unfold casc at hab'
              have he : ∃ rc far, stepTileExec T A_pass ω st = advanceTileRecords T A_pass st
                  (preCasc st x (omegaFinalSign T st.savedSign ω) rc)
                  (cascPorts st (casc st x (omegaFinalSign T st.savedSign ω)).queried) far := by
                refine ⟨?_, ?_, ?_⟩
                rotate_left 2
                · unfold stepTileExec
                  simp only [hk, hstop, hrem, ↓reduceDIte, Bool.false_eq_true, ↓reduceIte,
                    ← hx_def, hterm, haux, hrev, and_self, hab', herase]
                  rfl
              obtain ⟨rc, far, he⟩ := he
              exact .casc x _ rc far hx hc hall hrev.1 hab he
          · intro _
            have he : ∃ rc, stepTileExec T A_pass ω st = advanceTileRecords T A_pass st
                (preCpl st x (omegaNextFlip T ω x) rc) (bitPorts T x) (fun _ _ => true) := by
              refine ⟨?_, ?_⟩
              rotate_left
              · unfold stepTileExec
                simp only [hk, hstop, hrem, ↓reduceDIte, Bool.false_eq_true, ↓reduceIte, ← hx_def,
                  hterm, haux, hrev, herase]
                rfl
            obtain ⟨rc, he⟩ := he
            exact .cpl x _ rc hx hc hall he
    · intro _
      have he : stepTileExec T A_pass ω st = { st with
          stepIdx := st.stepIdx + 1, remSlots := st.remSlots
          readCoords := insert (TileCoord.slot ⟨st.stepIdx, hk⟩) st.readCoords } := by
        unfold stepTileExec
        simp only [hk, hstop, hrem, ↓reduceDIte, Bool.false_eq_true, ↓reduceIte]
      rw [he]
      exact .skip _ _ _ (List.Sublist.refl _) (fun _ _ h => h) rfl
  · intro _
    have he : stepTileExec T A_pass ω st = { st with
        stepIdx := st.stepIdx + 1, remSlots := st.remSlots, readCoords := st.readCoords } := by
      unfold stepTileExec
      simp only [hk, ↓reduceDIte]
    rw [he]
    exact .skip _ _ _ (List.Sublist.refl _) (fun _ _ h => h) rfl

end

end Anderson3D.OrdinaryTile.GapAPre
