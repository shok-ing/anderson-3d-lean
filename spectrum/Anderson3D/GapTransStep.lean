import Anderson3D.GapTransDisc

/-!
# Transfer stored → exact, 6: one paired step

Skip and single-site edits keep the agreement `RelD` of the two runs.
-/

namespace Anderson3D.GapTrans

open scoped BigOperators
open Anderson3D Anderson3D.StageState Anderson3D.OrdinaryTile Anderson3D.GapA.Exec Anderson3D.GapLoc
open AndersonTools

noncomputable section

variable {P : ScaleParams} {H : HorizonConfig P} {s l : ℕ} {T : TileConfig P H s l} {X δ : ℝ}
  {B : Finset (Torus3D H.L)} {e0 h0 e h : TileExecState P H T}

/-- The record update does not touch the discrete data. -/
lemma RelD.adv {pe ph : TileExecState P H T} {A : ℝ} {Ve Vh : Finset (PortIdx T)}
    {fe fh : Torus3D H.L → Torus3D H.L → Bool} (R : RelD T X δ B e0 h0 (clearStop pe) (clearStop ph)) :
    RelD T X δ B e0 h0 (clearStop (advanceTileRecords T A e pe Ve fe))
      (clearStop (advanceTileRecords T A h ph Vh fh)) :=
  ⟨R.idx, R.rem, R.len, R.nod, R.remS, R.ed, R.mrk, R.al, rfl, rfl, R.eE, R.off, R.offE, R.kind, R.a, R.ell,
    R.pend, R.mass, R.sign, R.kind0, R.fresh, R.crd, R.massP, R.cumN, R.cumL, R.cumS, R.edS, R.sm, R.diag⟩

lemma EntD.slotB (E : EntD T X δ B e0 h0) {x : Torus3D H.L} (hx : x ∈ T.slotList) : x ∈ B := by
  refine E.casc x hx x ?_
  rw [StageState.torusLinfDist_reset_eq_sweep, SweepCommit.torusLinfDist_self]; exact Nat.zero_le _

lemma mem_erase_iff' {rem : List (Torus3D H.L)} {c : ℕ} (hnd : rem.Nodup) (hc : c < rem.length)
    (v : Torus3D H.L) : v ∈ rem.eraseIdx c ↔ v ≠ rem[c] ∧ v ∈ rem := by
  rw [← hnd.erase_getElem c hc, hnd.mem_erase_iff]

lemma physDiag_congr {st st' : TileExecState P H T} {i : Torus3D H.L} (h1 : st'.curSt.site i = st.curSt.site i)
    (h2 : st'.portMass i = st.portMass i) : tilePhysDiag T st' i = tilePhysDiag T st i := by
  unfold tilePhysDiag; rw [h1, h2]

section Ops
variable {c : ℕ} {x : Torus3D H.L} {rd rd' : Rds T}

/-- Skip. -/
theorem relD_skip (R : RelD T X δ B e0 h0 e h) (hc : c < e.remSlots.length) :
    RelD T X δ B e0 h0 (clearStop (opSkip T e c rd)) (clearStop (opSkip T h c rd')) where
  idx := congrArg (· + 1) R.idx
  rem := congrArg (·.eraseIdx c) R.rem
  len := by
    have := R.len
    change (e.remSlots.eraseIdx c).length + (e.stepIdx + 1) = _
    rw [List.length_eraseIdx_of_lt hc]; omega
  nod := R.nod.sublist (List.eraseIdx_sublist _ _)
  remS := fun v hv => R.remS v ((List.eraseIdx_sublist _ _).subset hv)
  ed := R.ed
  mrk := R.mrk
  al := R.al
  stE := rfl
  stH := rfl
  eE := R.eE
  off := R.off
  offE := R.offE
  kind := R.kind
  a := R.a
  ell := R.ell
  pend := R.pend
  mass := R.mass
  sign := R.sign
  kind0 := R.kind0
  fresh := fun i hi hk => R.fresh i ((List.eraseIdx_sublist _ _).subset hi) hk
  crd := R.crd
  massP := R.massP
  cumN := R.cumN
  cumL := R.cumL
  cumS := R.cumS
  edS := R.edS
  sm := R.sm
  diag := R.diag

/-- State after a single-site edit at `x`. -/
def sgl (e pe : TileExecState P H T) (c : ℕ) (x : Torus3D H.L) (se : SiteData) (qe : ℂ) (sg : Bool) (ye : ℂ) :
    TileExecState P H T :=
  { e with
    stepIdx := e.stepIdx + 1, remSlots := e.remSlots.eraseIdx c,
    curSt := { e.curSt with site := fun i => if i = x then se else e.curSt.site i },
    portMass := fun i => if i = x then P.q else e.portMass i,
    sqrtA := fun i => if i = x then qe else e.sqrtA i,
    savedSign := fun i => if i = x then sg else e.savedSign i,
    editedSet := insert x e.editedSet,
    cumDiagShift := fun i => e.cumDiagShift i + if i = x then ye else 0,
    fullG := pe.fullG, readCoords := pe.readCoords }

/-- Generic single-site edit at a slot `x`. -/
theorem relD_single (E : EntD T X δ B e0 h0) (R : RelD T X δ B e0 h0 e h) (hc : c < e.remSlots.length)
    (hx : e.remSlots[c] = x) (hk : (e.curSt.site x).kind ≠ .terminal)
    {se sh : SiteData} {qe qh : ℂ} {sg : Bool} {ye yh : ℂ} {pe ph : TileExecState P H T}
    (hpe : pe = sgl e pe c x se qe sg ye) (hph : ph = sgl h ph c x sh qh sg yh)
    (kk : se.kind = (e.curSt.site x).kind) (kk' : sh.kind = se.kind) (aa : sh.a = se.a) (ll : sh.ℓ = se.ℓ)
    (pp : sh.pending = se.pending)
    (hC : Crd X δ (se.kind = .coupled) se.a se.ℓ (P.q * T.t) se.rExact sh.rExact qe qh)
    (hy : Nr X δ 24 ye yh)
    (hsm : ‖qe‖ ≤ 2 * ‖e.sqrtA x‖ ∧ ‖se.rExact‖ ≤ 2 * ‖(e.curSt.site x).rExact‖ ∧
      (e.curSt.site x).rExact.im ≤ 4 * se.rExact.im)
    (hd : (se.a : ℂ) - ((P.q * T.t : ℝ) : ℂ) * se.rExact = tilePhysDiag T e0 x + ye) :
    RelD T X δ B e0 h0 (clearStop pe) (clearStop ph) := by
  have hxr : x ∈ e.remSlots := hx ▸ List.getElem_mem hc
  have hxs := R.remS x hxr
  have hxB := E.slotB hxs
  have hF := R.fresh x hxr hk
  have hmem : ∀ v, v ∈ e.remSlots.eraseIdx c ↔ v ≠ x ∧ v ∈ e.remSlots := fun v => by
    rw [mem_erase_iff' R.nod hc, hx]
  have hterm : (e0.curSt.site x).kind ≠ .terminal := by rw [← hF.1]; exact hk
  rw [hpe, hph]
  constructor
  case idx => exact congrArg (· + 1) R.idx
  case rem => exact congrArg (·.eraseIdx c) R.rem
  case len =>
    have := R.len
    change (e.remSlots.eraseIdx c).length + (e.stepIdx + 1) = _
    rw [List.length_eraseIdx_of_lt hc]; omega
  case nod => exact R.nod.sublist (List.eraseIdx_sublist _ _)
  case remS => exact fun v hv => R.remS v ((List.eraseIdx_sublist _ _).subset hv)
  case ed => exact congrArg (insert x) R.ed
  case mrk => exact R.mrk
  case al => exact R.al
  case stE => rfl
  case stH => rfl
  case eE => exact R.eE
  case off =>
    intro i hi
    change (if i = x then sh else h.curSt.site i).kind = _
    rw [ite_eq_right (fun h' : i = x => hi (h' ▸ hxB))]; exact R.off i hi
  case offE =>
    intro i hi
    have hne : i ≠ x := fun h' : i = x => hi (h' ▸ hxB)
    change (if i = x then se else e.curSt.site i) = _ ∧ (if i = x then P.q else e.portMass i) = _ ∧
      (if i = x then qe else e.sqrtA i) = _
    rw [ite_eq_right hne, ite_eq_right hne, ite_eq_right hne]; exact R.offE i hi
  case kind =>
    intro i hi
    change (if i = x then sh else h.curSt.site i).kind = (if i = x then se else e.curSt.site i).kind
    split_ifs
    · exact kk'
    · exact R.kind i hi
  case a =>
    intro i hi
    change (if i = x then sh else h.curSt.site i).a = (if i = x then se else e.curSt.site i).a
    split_ifs
    · exact aa
    · exact R.a i hi
  case ell =>
    intro i hi
    change (if i = x then sh else h.curSt.site i).ℓ = (if i = x then se else e.curSt.site i).ℓ
    split_ifs
    · exact ll
    · exact R.ell i hi
  case pend =>
    intro i hi
    change (if i = x then sh else h.curSt.site i).pending = (if i = x then se else e.curSt.site i).pending
    split_ifs
    · exact pp
    · exact R.pend i hi
  case mass =>
    intro i hi
    change (if i = x then P.q else h.portMass i) = (if i = x then P.q else e.portMass i)
    split_ifs
    · rfl
    · exact R.mass i hi
  case sign =>
    intro i hi
    change (if i = x then sg else h.savedSign i) = (if i = x then sg else e.savedSign i)
    split_ifs
    · rfl
    · exact R.sign i hi
  case kind0 =>
    intro i
    change (if i = x then se else e.curSt.site i).kind = _ ∨ (if i = x then se else e.curSt.site i).kind = _
    split_ifs with hi
    · rw [kk, hi]; exact R.kind0 x
    · exact R.kind0 i
  case fresh =>
    intro i hi hki
    obtain ⟨hne, hi'⟩ := (hmem i).1 hi
    have hki' : (if i = x then se else e.curSt.site i).kind ≠ .terminal := hki
    rw [ite_eq_right hne] at hki'
    have := R.fresh i hi' hki'
    change (if i = x then se else e.curSt.site i) = _ ∧ (if i = x then sh else h.curSt.site i) = _ ∧
      (if i = x then P.q else e.portMass i) = _ ∧ (if i = x then qe else e.sqrtA i) = _ ∧
      (if i = x then qh else h.sqrtA i) = _ ∧ (if i = x then sg else e.savedSign i) = _ ∧
      e.cumDiagShift i + (if i = x then ye else 0) = 0 ∧ h.cumDiagShift i + (if i = x then yh else 0) = 0
    simp only [hne, ↓reduceIte, add_zero]; exact this
  case crd =>
    intro i hi hki
    have hki' : (if i = x then se else e.curSt.site i).kind ≠ .terminal := hki
    change Crd X δ ((if i = x then se else e.curSt.site i).kind = .coupled)
      (if i = x then se else e.curSt.site i).a (if i = x then se else e.curSt.site i).ℓ
      ((if i = x then P.q else e.portMass i) * T.t) (if i = x then se else e.curSt.site i).rExact
      (if i = x then sh else h.curSt.site i).rExact (if i = x then qe else e.sqrtA i)
      (if i = x then qh else h.sqrtA i)
    by_cases hix : i = x
    · simp only [hix, ↓reduceIte]; exact hC
    · simp only [hix, ↓reduceIte] at hki' ⊢; exact R.crd i hi hki'
  case massP =>
    intro i hki
    have hki' : (if i = x then se else e.curSt.site i).kind ≠ .terminal := hki
    change (if i = x then P.q else e.portMass i) = _ ∨ (if i = x then P.q else e.portMass i) = _
    by_cases hix : i = x
    · exact Or.inr (ite_eq_left hix)
    · simp only [hix, ↓reduceIte] at hki' ⊢; exact R.massP i hki'
  case cumN =>
    intro i
    change Nr X δ 26 (e.cumDiagShift i + if i = x then ye else 0) (h.cumDiagShift i + if i = x then yh else 0)
    by_cases hix : i = x
    · subst hix
      simp only [↓reduceIte, hF.2.2.2.2.2.2.1, hF.2.2.2.2.2.2.2, zero_add]
      exact hy.mono E.hX E.hδ (by norm_num)
    · simp only [hix, ↓reduceIte, add_zero]; exact R.cumN i
  case cumL =>
    intro i hki
    have hki' : (if i = x then se else e.curSt.site i).kind ≠ .terminal := hki
    change Nr X δ 24 (e.cumDiagShift i + if i = x then ye else 0) (h.cumDiagShift i + if i = x then yh else 0)
    by_cases hix : i = x
    · subst hix
      simp only [↓reduceIte, hF.2.2.2.2.2.2.1, hF.2.2.2.2.2.2.2, zero_add]
      exact hy
    · simp only [hix, ↓reduceIte, add_zero] at hki' ⊢; exact R.cumL i hki'
  case cumS =>
    intro i hi
    have hi' : i ∉ insert x e.editedSet := hi
    rw [Finset.mem_insert, not_or] at hi'
    change e.cumDiagShift i + (if i = x then ye else 0) = 0 ∧ h.cumDiagShift i + (if i = x then yh else 0) = 0
    simp only [hi'.1, ↓reduceIte, add_zero]; exact R.cumS i hi'.2
  case edS =>
    intro i hi
    rcases Finset.mem_insert.mp (show i ∈ insert x e.editedSet from hi) with h' | h'
    · subst h'; exact ⟨hxB, hterm, slot_casR hxs⟩
    · exact R.edS i h'
  case sm =>
    intro i hi hki
    have hki' : (if i = x then se else e.curSt.site i).kind ≠ .terminal := hki
    change ‖(if i = x then qe else e.sqrtA i)‖ ≤ _ ∧ ‖(if i = x then se else e.curSt.site i).rExact‖ ≤ _ ∧
      _ ≤ 4 * (if i = x then se else e.curSt.site i).rExact.im
    by_cases hix : i = x
    · subst hix
      simp only [↓reduceIte]
      rw [← hF.1, ← hF.2.2.2.1]; exact hsm
    · simp only [hix, ↓reduceIte] at hki' ⊢; exact R.sm i hi hki'
  case diag =>
    intro i
    change _ = _ + (e.cumDiagShift i + if i = x then ye else 0)
    by_cases hix : i = x
    · subst hix
      rw [physDiag_live (by
        change (if i = i then se else e.curSt.site i).kind ≠ _
        rw [ite_eq_left rfl, kk]; exact hk)]
      change (((if i = i then se else e.curSt.site i).a : ℝ) : ℂ) -
        (((if i = i then P.q else e.portMass i) * T.t : ℝ) : ℂ) * (if i = i then se else e.curSt.site i).rExact = _
      simp only [↓reduceIte, hF.2.2.2.2.2.2.1, zero_add]; exact hd
    · simp only [hix, ↓reduceIte, add_zero]
      rw [← R.diag i]
      exact physDiag_congr (ite_eq_right hix) (ite_eq_right hix)

end Ops

end

end Anderson3D.GapTrans
