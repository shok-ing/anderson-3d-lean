import Anderson3D.GapTransSite

/-!
# Transfer stored → exact, 5: the two runs make the same discrete choices

`EntD`: the entering records of the exact and the stored trial agree in the box `B`.  `RelD`: at every
alarm-free prefix the slot lists, edited sets, marks and discrete records agree, and coordinates and
cumulative edits are close with fixed powers of `X`.  `relD_step`: one step.
-/

namespace Anderson3D.GapTrans

open scoped BigOperators
open Anderson3D Anderson3D.StageState Anderson3D.OrdinaryTile Anderson3D.GapA.Exec Anderson3D.GapLoc
open AndersonTools

noncomputable section

variable {P : ScaleParams} {H : HorizonConfig P} {s l : ℕ}

/-- Coordinates of site `i` in the two states. -/
abbrev CrdAt (T : TileConfig P H s l) (X δ : ℝ) (e h : TileExecState P H T) (i : Torus3D H.L) : Prop :=
  Crd X δ ((e.curSt.site i).kind = .coupled) (e.curSt.site i).a (e.curSt.site i).ℓ (e.portMass i * T.t)
    (e.curSt.site i).rExact (h.curSt.site i).rExact (e.sqrtA i) (h.sqrtA i)

/-- Sites within cascade range of a slot. -/
def casR (T : TileConfig P H s l) : Finset (Torus3D H.L) :=
  Finset.univ.filter fun z => ∃ x ∈ T.slotList, ResetGeom.torusLinfDist H.L x z ≤ (T.B_cap + 1) * T.R0

lemma mem_casR {T : TileConfig P H s l} {z : Torus3D H.L} :
    z ∈ casR T ↔ ∃ x ∈ T.slotList, ResetGeom.torusLinfDist H.L x z ≤ (T.B_cap + 1) * T.R0 := by
  unfold casR; simp

lemma casR_K0 {T : TileConfig P H s l} {z : Torus3D H.L} (h : z ∈ casR T) : z ∈ T.K_0 := by
  obtain ⟨x, hx, hd⟩ := mem_casR.1 h
  exact (T.hU_cascade_closed x (List.mem_toFinset.mpr hx) z hd).2

lemma slot_casR {T : TileConfig P H s l} {x : Torus3D H.L} (hx : x ∈ T.slotList) : x ∈ casR T := by
  refine mem_casR.2 ⟨x, hx, ?_⟩
  rw [StageState.torusLinfDist_reset_eq_sweep, SweepCommit.torusLinfDist_self]; exact Nat.zero_le _

/-- **Entering discrete data.** -/
structure EntD (T : TileConfig P H s l) (X δ : ℝ) (B : Finset (Torus3D H.L)) (e h : TileExecState P H T) :
    Prop where
  hX : 2 ≤ X
  hδ : 0 ≤ δ
  hs : X ^ 4900 * δ ≤ 1
  idxE : e.stepIdx = 0
  idxH : h.stepIdx = 0
  remE : e.remSlots = T.slotList
  remH : h.remSlots = T.slotList
  edE : e.editedSet = ∅
  edH : h.editedSet = ∅
  cumE : ∀ i, e.cumDiagShift i = 0
  cumH : ∀ i, h.cumDiagShift i = 0
  mkE : e.marksSet = ∅
  mkH : h.marksSet = ∅
  alE : e.spatialAlarm = false
  alH : h.spatialAlarm = false
  stE : e.stopped = false
  stH : h.stopped = false
  /-- The stored records are void off the box. -/
  off : ∀ i, i ∉ B → (h.curSt.site i).kind = .terminal
  /-- Stored and exact discrete records agree in the box. -/
  kind : ∀ i ∈ B, (h.curSt.site i).kind = (e.curSt.site i).kind
  a : ∀ i ∈ B, (h.curSt.site i).a = (e.curSt.site i).a
  ell : ∀ i ∈ B, (h.curSt.site i).ℓ = (e.curSt.site i).ℓ
  pend : ∀ i ∈ B, (h.curSt.site i).pending = (e.curSt.site i).pending
  mass : ∀ i ∈ B, h.portMass i = e.portMass i
  sign : ∀ i ∈ B, h.savedSign i = e.savedSign i
  /-- Bounded, close coordinates at the active sites of the box. -/
  ini : ∀ i ∈ B, (e.curSt.site i).kind ≠ .terminal →
    SiteIni X δ ((e.curSt.site i).kind = .coupled) (e.curSt.site i).a (e.curSt.site i).ℓ
      (e.portMass i * T.t) (e.curSt.site i).rExact (h.curSt.site i).rExact (e.sqrtA i) (h.sqrtA i)
  /-- The box contains the cascade range of every slot. -/
  casc : ∀ x ∈ T.slotList, ∀ z, ResetGeom.torusLinfDist H.L x z ≤ (T.B_cap + 1) * T.R0 → z ∈ B
  /-- Slots enter at mass `1`. -/
  slotMass : ∀ x ∈ T.slotList, (e.curSt.site x).kind ≠ .terminal → e.portMass x = 1
  /-- Coupled slots carry a report of the current stage. -/
  slotClock : ∀ x ∈ T.slotList, (e.curSt.site x).kind = .coupled →
    (e.curSt.site x).a ^ 2 + T.t = Replay.lambdaSq P.σ P.q H.m
  /-- A flip which is not a late reversal moves the report by a small amount. -/
  flip : ∀ x ∈ T.slotList, (e.curSt.site x).kind = .coupled → ∀ f : Bool,
    ¬ (T.isLate = true ∧ 1 ≤ s ∧ f = true) →
    |dlt (e.curSt.site x) P H s (e.savedSign x) f| * ‖(e.curSt.site x).rExact‖ ≤ 1 / 2
  /-- All-auxiliary trials have no coupled slot. -/
  aux : T.allAux = true → ∀ x ∈ T.slotList, (e.curSt.site x).kind ≠ .coupled

/-- **Agreement of the two runs at a prefix.** -/
structure RelD (T : TileConfig P H s l) (X δ : ℝ) (B : Finset (Torus3D H.L)) (e0 h0 e h : TileExecState P H T) :
    Prop where
  idx : h.stepIdx = e.stepIdx
  rem : h.remSlots = e.remSlots
  len : e.remSlots.length + e.stepIdx = T.numSlots
  nod : e.remSlots.Nodup
  remS : ∀ v ∈ e.remSlots, v ∈ T.slotList
  ed : h.editedSet = e.editedSet
  mrk : h.marksSet = e.marksSet
  al : h.spatialAlarm = e.spatialAlarm
  stE : e.stopped = e.spatialAlarm
  stH : h.stopped = h.spatialAlarm
  eE : e.curSt.E = e0.curSt.E
  off : ∀ i, i ∉ B → (h.curSt.site i).kind = .terminal
  offE : ∀ i, i ∉ B → e.curSt.site i = e0.curSt.site i ∧ e.portMass i = e0.portMass i ∧ e.sqrtA i = e0.sqrtA i
  kind : ∀ i ∈ B, (h.curSt.site i).kind = (e.curSt.site i).kind
  a : ∀ i ∈ B, (h.curSt.site i).a = (e.curSt.site i).a
  ell : ∀ i ∈ B, (h.curSt.site i).ℓ = (e.curSt.site i).ℓ
  pend : ∀ i ∈ B, (h.curSt.site i).pending = (e.curSt.site i).pending
  mass : ∀ i ∈ B, h.portMass i = e.portMass i
  sign : ∀ i ∈ B, h.savedSign i = e.savedSign i
  kind0 : ∀ i, (e.curSt.site i).kind = (e0.curSt.site i).kind ∨ (e.curSt.site i).kind = .terminal
  fresh : ∀ i ∈ e.remSlots, (e.curSt.site i).kind ≠ .terminal →
    e.curSt.site i = e0.curSt.site i ∧ h.curSt.site i = h0.curSt.site i ∧ e.portMass i = e0.portMass i ∧
      e.sqrtA i = e0.sqrtA i ∧ h.sqrtA i = h0.sqrtA i ∧ e.savedSign i = e0.savedSign i ∧
      e.cumDiagShift i = 0 ∧ h.cumDiagShift i = 0
  crd : ∀ i ∈ B, (e.curSt.site i).kind ≠ .terminal → CrdAt T X δ e h i
  massP : ∀ i, (e.curSt.site i).kind ≠ .terminal → e.portMass i = e0.portMass i ∨ e.portMass i = P.q
  cumN : ∀ i, Nr X δ 26 (e.cumDiagShift i) (h.cumDiagShift i)
  cumL : ∀ i, (e.curSt.site i).kind ≠ .terminal → Nr X δ 24 (e.cumDiagShift i) (h.cumDiagShift i)
  cumS : ∀ i, i ∉ e.editedSet → e.cumDiagShift i = 0 ∧ h.cumDiagShift i = 0
  edS : ∀ i ∈ e.editedSet, i ∈ B ∧ (e0.curSt.site i).kind ≠ .terminal ∧ i ∈ casR T
  /-- Coordinates change by a factor at most `2` (imaginary part: `4`). -/
  sm : ∀ i ∈ B, (e.curSt.site i).kind ≠ .terminal → ‖e.sqrtA i‖ ≤ 2 * ‖e0.sqrtA i‖ ∧
    ‖(e.curSt.site i).rExact‖ ≤ 2 * ‖(e0.curSt.site i).rExact‖ ∧
    (e0.curSt.site i).rExact.im ≤ 4 * (e.curSt.site i).rExact.im
  diag : ∀ i, tilePhysDiag T e i = tilePhysDiag T e0 i + e.cumDiagShift i

variable {T : TileConfig P H s l} {X δ : ℝ} {B : Finset (Torus3D H.L)}

lemma physDiag_live {st : TileExecState P H T} {i : Torus3D H.L} (h : (st.curSt.site i).kind ≠ .terminal) :
    tilePhysDiag T st i = ((st.curSt.site i).a : ℂ) - ((st.portMass i * T.t : ℝ) : ℂ) * (st.curSt.site i).rExact := by
  unfold tilePhysDiag
  cases hk : (st.curSt.site i).kind
  · rfl
  · rfl
  · exact absurd hk h

lemma physDiag_term {st : TileExecState P H T} {i : Torus3D H.L} (h : (st.curSt.site i).kind = .terminal) :
    tilePhysDiag T st i = ((st.curSt.site i).a : ℂ) := by
  unfold tilePhysDiag; rw [h]

theorem EntD.rel {e h : TileExecState P H T} (E : EntD T X δ B e h) : RelD T X δ B e h e h where
  idx := by rw [E.idxE, E.idxH]
  rem := by rw [E.remE, E.remH]
  len := by rw [E.remE, E.idxE]; rfl
  nod := by rw [E.remE]; exact T.hslots_nodup
  remS := fun v hv => by rwa [E.remE] at hv
  ed := by rw [E.edE, E.edH]
  mrk := by rw [E.mkE, E.mkH]
  al := by rw [E.alE, E.alH]
  stE := by rw [E.stE, E.alE]
  stH := by rw [E.stH, E.alH]
  eE := rfl
  off := E.off
  offE := fun _ _ => ⟨rfl, rfl, rfl⟩
  kind := E.kind
  a := E.a
  ell := E.ell
  pend := E.pend
  mass := E.mass
  sign := E.sign
  kind0 := fun _ => Or.inl rfl
  fresh := fun i _ _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, E.cumE i, E.cumH i⟩
  crd := fun i hi hk => (E.ini i hi hk).crd E.hX E.hδ E.hs
  massP := fun _ _ => Or.inl rfl
  cumN := fun i => by rw [E.cumE, E.cumH]; exact Nr.zero E.hX E.hδ _
  cumL := fun i _ => by rw [E.cumE, E.cumH]; exact Nr.zero E.hX E.hδ _
  cumS := fun i _ => ⟨E.cumE i, E.cumH i⟩
  edS := fun i hi => by rw [E.edE] at hi; exact absurd hi (Finset.notMem_empty i)
  sm := fun i hi hk => by
    have h1 := (E.ini i hi hk).im
    have h2 : 0 < X⁻¹ := inv_pos.mpr (by linarith [E.hX])
    exact ⟨by linarith [norm_nonneg (e.sqrtA i)], by linarith [norm_nonneg (e.curSt.site i).rExact], by linarith⟩
  diag := fun i => by rw [E.cumE, add_zero]

end

end Anderson3D.GapTrans
