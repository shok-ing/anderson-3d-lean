import Anderson3D.GapTransPair

/-!
# Transfer stored → exact, 8: both runs, prefix by prefix

`StepP`: one common step.  `relD_step`, `relD_run`: along the runs the alarm agrees, and as long as it is
down the agreement `RelD` persists and every step is a common step.
-/

namespace Anderson3D.GapTrans

open scoped BigOperators
open Anderson3D Anderson3D.StageState Anderson3D.OrdinaryTile Anderson3D.GapA.Exec Anderson3D.GapLoc
open AndersonTools

noncomputable section

variable {P : ScaleParams} {H : HorizonConfig P} {s l : ℕ} {T : TileConfig P H s l} {X δ A : ℝ}
  {B : Finset (Torus3D H.L)} {e0 h0 e h : TileExecState P H T}

/-- **One common step** of the exact run `e → e'` and of the stored run `h → h'`. -/
inductive StepP (T : TileConfig P H s l) (A : ℝ) (e h e' h' : TileExecState P H T) : Prop
  | quiet (c : ℕ) (rd rd' : Rds T) (he : e' = clearStop (opSkip T e c rd)) (hh : h' = clearStop (opSkip T h c rd'))
  | edit (V : Finset (PortIdx T)) (f : Torus3D H.L → Torus3D H.L → Bool) (pe ph : TileExecState P H T)
      (Z : Finset (Torus3D H.L)) (dE dH : Torus3D H.L → ℂ)
      (he : e' = clearStop (advanceTileRecords T A e pe V f))
      (hh : h' = clearStop (advanceTileRecords T A h ph V f))
      (gE : pe.fullG = woodburyUpdateRes e.fullG Z dE) (gH : ph.fullG = woodburyUpdateRes h.fullG Z dH)
      (zE : ∀ z, z ∉ Z → dE z = 0) (zH : ∀ z, z ∉ Z → dH z = 0)
      (edE : pe.editedSet = e.editedSet ∪ Z) (edH : ph.editedSet = h.editedSet ∪ Z)
      (cE : pe.cumDiagShift = fun i => e.cumDiagShift i + dE i)
      (cH : ph.cumDiagShift = fun i => h.cumDiagShift i + dH i)
      (zA : ∀ z ∈ Z, (e.curSt.site z).kind ≠ .terminal ∧ z ∈ casR T)
      (vA : ∀ p ∈ V, portSite T p ∈ Z ∧ 0 < tilePortMass2 T e p)
      (zC : Z.card ≤ (2 * ((T.B_cap + 1) * T.R0) + 1) ^ 3)

/-- Choice of a step: position `c`, slot `x`, bit `ξ`. -/
lemma step_choice (st : TileExecState P H T) (hk : st.stepIdx < T.numSlots)
    (hl : st.remSlots.length + st.stepIdx = T.numSlots) (ω : TileOmega P H T) :
    (omegaLehmer T ω ⟨st.stepIdx, hk⟩).val < st.remSlots.length := by
  have h := (omegaLehmer T ω ⟨st.stepIdx, hk⟩).isLt
  dsimp only at h; omega

/-- The cascades of the two runs agree. -/
lemma casc_eq (E : EntD T X δ B e0 h0) (R : RelD T X δ B e0 h0 e h) (ω : TileOmega P H T) {x : Torus3D H.L}
    (hx : x ∈ T.slotList) : slotCascade T ω h x = slotCascade T ω e x := by
  unfold slotCascade
  refine bfs_congr _ _ _ _ _ _ _ _ x (fun z hz => ?_) (fun z hz _ => ?_)
  · have hzB := E.casc x hx z hz
    simp only [Finset.mem_sdiff, mem_act, mem_pend, R.kind z hzB, R.pend z hzB]
  · have hzB := E.casc x hx z hz
    refine ⟨R.sign z hzB, ?_⟩
    unfold omegaFinalSign; rw [R.sign z hzB]

/-- Queried sites of a cascade. -/
lemma casc_sites (E : EntD T X δ B e0 h0) (R : RelD T X δ B e0 h0 e h) (ω : TileOmega P H T) {x : Torus3D H.L}
    (hx : x ∈ T.slotList) (hk : (e.curSt.site x).kind ≠ .terminal) :
    ∀ z ∈ (slotCascade T ω e x).queried, z ∈ B ∧ (e.curSt.site z).kind ≠ .terminal ∧ z ∈ casR T ∧
      omegaFinalSign T h.savedSign ω z = omegaFinalSign T e.savedSign ω z := by
  intro z hz
  obtain ⟨h1, h2, _⟩ := bfsCascade_invariants T.B_cap T.R0 (by have := T.hB_ge; omega)
    (e.curSt.activeSet \ e.curSt.pendingSet) e.savedSign (omegaFinalSign T e.savedSign ω) x
  have hzB := E.casc x hx z (h2 z hz)
  refine ⟨hzB, ?_, mem_casR.2 ⟨x, hx, h2 z hz⟩, ?_⟩
  · rcases h1 z hz with h | h
    · rw [h]; exact hk
    · exact mem_act.1 (Finset.mem_sdiff.mp h).1
  · unfold omegaFinalSign; rw [R.sign z hzB]

section Forms
variable {c : ℕ} {x : Torus3D H.L} {rd rd' : Rds T}

lemma stepP_aux (ξ : Bool) (hzx : ∀ z ∈ ({x} : Finset (Torus3D H.L)), (e.curSt.site z).kind ≠ .terminal ∧ z ∈ casR T)
    (hmb : ∀ p ∈ bitP T x, portSite T p ∈ ({x} : Finset (Torus3D H.L)) ∧ 0 < tilePortMass2 T e p) :
    StepP T A e h (clearStop (advanceTileRecords T A e (opAux T e c x ξ rd) (bitP T x) fun _ _ => true))
      (clearStop (advanceTileRecords T A h (opAux T h c x ξ rd') (bitP T x) fun _ _ => true)) := by
  refine StepP.edit (bitP T x) (fun _ _ => true) (opAux T e c x ξ rd) (opAux T h c x ξ rd') {x}
    (fun z => if z = x then dyAux T e x ξ else 0) (fun z => if z = x then dyAux T h x ξ else 0) rfl rfl rfl rfl
    ?_ ?_ ?_ ?_ rfl rfl hzx hmb (by rw [Finset.card_singleton]; exact Nat.one_le_pow _ _ (Nat.succ_pos _))
  · exact fun z hz => ite_eq_right fun h' => hz (Finset.mem_singleton.mpr h')
  · exact fun z hz => ite_eq_right fun h' => hz (Finset.mem_singleton.mpr h')
  · rw [Finset.union_comm]; rfl
  · rw [Finset.union_comm]; rfl

lemma stepP_flip (f : Bool) (hzx : ∀ z ∈ ({x} : Finset (Torus3D H.L)), (e.curSt.site z).kind ≠ .terminal ∧ z ∈ casR T)
    (hmb : ∀ p ∈ bitP T x, portSite T p ∈ ({x} : Finset (Torus3D H.L)) ∧ 0 < tilePortMass2 T e p) :
    StepP T A e h (clearStop (advanceTileRecords T A e (opFlip T e c x f rd) (bitP T x) fun _ _ => true))
      (clearStop (advanceTileRecords T A h (opFlip T h c x f rd') (bitP T x) fun _ _ => true)) := by
  refine StepP.edit (bitP T x) (fun _ _ => true) (opFlip T e c x f rd) (opFlip T h c x f rd') {x}
    (fun z => if z = x then dyFlip T e x f else 0) (fun z => if z = x then dyFlip T h x f else 0) rfl rfl rfl rfl
    ?_ ?_ ?_ ?_ rfl rfl hzx hmb (by rw [Finset.card_singleton]; exact Nat.one_le_pow _ _ (Nat.succ_pos _))
  · exact fun z hz => ite_eq_right fun h' => hz (Finset.mem_singleton.mpr h')
  · exact fun z hz => ite_eq_right fun h' => hz (Finset.mem_singleton.mpr h')
  · rw [Finset.union_comm]; rfl
  · rw [Finset.union_comm]; rfl

lemma stepP_casc {Z mk : Finset (Torus3D H.L)} {fe fh : Torus3D H.L → Bool} (f : Torus3D H.L → Torus3D H.L → Bool)
    (hz : ∀ z ∈ Z, (e.curSt.site z).kind ≠ .terminal ∧ z ∈ casR T)
    (hC : Z.card ≤ (2 * ((T.B_cap + 1) * T.R0) + 1) ^ 3) :
    StepP T A e h (clearStop (advanceTileRecords T A e (opCasc T e c Z mk fe rd) (cascP T e Z) f))
      (clearStop (advanceTileRecords T A h (opCasc T h c Z mk fh rd') (cascP T e Z) f)) :=
  StepP.edit (cascP T e Z) f (opCasc T e c Z mk fe rd) (opCasc T h c Z mk fh rd') Z (dyCasc T e Z fe)
    (dyCasc T h Z fh) rfl rfl rfl rfl (fun _ hz => ite_eq_right hz) (fun _ hz => ite_eq_right hz) rfl rfl rfl rfl
    hz (fun _ hp => (Finset.mem_filter.mp hp).2) hC

end Forms

/-- **Paired step.** -/
theorem relD_step (E : EntD T X δ B e0 h0) (R : RelD T X δ B e0 h0 e h) (ω : TileOmega P H T)
    (hk : e.stepIdx < T.numSlots) (hal : e.spatialAlarm = false) :
    (clearStop (stepTileExec T A ω h)).spatialAlarm = (clearStop (stepTileExec T A ω e)).spatialAlarm ∧
      ((clearStop (stepTileExec T A ω e)).spatialAlarm = false →
        RelD T X δ B e0 h0 (clearStop (stepTileExec T A ω e)) (clearStop (stepTileExec T A ω h)) ∧
        StepP T A e h (clearStop (stepTileExec T A ω e)) (clearStop (stepTileExec T A ω h))) := by
  have hse : e.stopped = false := by rw [R.stE, hal]
  have hsh : h.stopped = false := by rw [R.stH, R.al, hal]
  have hkh : h.stepIdx < T.numSlots := by rw [R.idx]; exact hk
  have hc := step_choice e hk R.len ω
  have hch := step_choice h hkh (by rw [R.rem, R.idx]; exact R.len) ω
  have ec : (omegaLehmer T ω ⟨h.stepIdx, hkh⟩).val = (omegaLehmer T ω ⟨e.stepIdx, hk⟩).val := by
    have : ∀ n m (hn : n < T.numSlots) (hm : m < T.numSlots), n = m →
        (omegaLehmer T ω ⟨n, hn⟩).val = (omegaLehmer T ω ⟨m, hm⟩).val := by
      intro n m hn hm h'; subst h'; rfl
    exact this _ _ _ _ R.idx
  have eξ : omegaAuxBit T ω ⟨h.stepIdx, hkh⟩ = omegaAuxBit T ω ⟨e.stepIdx, hk⟩ := by
    have : ∀ n m (hn : n < T.numSlots) (hm : m < T.numSlots), n = m →
        omegaAuxBit T ω ⟨n, hn⟩ = omegaAuxBit T ω ⟨m, hm⟩ := by
      intro n m hn hm h'; subst h'; rfl
    exact this _ _ _ _ R.idx
  have ex : h.remSlots[(omegaLehmer T ω ⟨h.stepIdx, hkh⟩).val]'hch = e.remSlots[(omegaLehmer T ω ⟨e.stepIdx, hk⟩).val]'hc := by
    have : ∀ (l1 l2 : List (Torus3D H.L)) n m (hn : n < l1.length) (hm : m < l2.length), l1 = l2 → n = m →
        l1[n]'hn = l2[m]'hm := by
      intro l1 l2 n m hn hm h1 h2; subst h1; subst h2; rfl
    exact this _ _ _ _ _ _ R.rem ec
  have sk := step_skip T A ω e hk hse hc
  have skh := step_skip T A ω h hkh hsh hch
  have sa := step_aux T A ω e hk hse hc
  have sah := step_aux T A ω h hkh hsh hch
  have sf := step_flip T A ω e hk hse hc
  have sfh := step_flip T A ω h hkh hsh hch
  have sc := step_casc T A ω e hk hse hc
  have sch := step_casc T A ω h hkh hsh hch
  have sb := step_abort T A ω e hk hse hc
  have sbh := step_abort T A ω h hkh hsh hch
  rw [ex, ec] at skh sah sfh sch
  rw [ex] at sbh
  rw [eξ] at sah
  have hxe : e.remSlots[(omegaLehmer T ω ⟨e.stepIdx, hk⟩).val]'hc = e.remSlots[(omegaLehmer T ω ⟨e.stepIdx, hk⟩).val]'hc := rfl
  generalize (omegaLehmer T ω ⟨e.stepIdx, hk⟩).val = c at *
  generalize omegaAuxBit T ω ⟨e.stepIdx, hk⟩ = ξ at *
  generalize hx : e.remSlots[c]'hc = x at *
  have hxr : x ∈ e.remSlots := hx ▸ List.getElem_mem hc
  have hxs := R.remS x hxr
  have hxB := E.slotB hxs
  have hK0x := slot_casR hxs
  rw [R.kind x hxB] at skh sah sfh sch sbh
  by_cases ht : (e.curSt.site x).kind = .terminal
  · obtain ⟨rd, h1⟩ := sk ht
    obtain ⟨rd', h2⟩ := skh ht
    rw [h1, h2]
    exact ⟨R.al, fun _ => ⟨relD_skip R hc, .quiet c rd rd' rfl rfl⟩⟩
  have hmb : ∀ p ∈ bitP T x, portSite T p ∈ ({x} : Finset (Torus3D H.L)) ∧ 0 < tilePortMass2 T e p := by
    intro p hp
    obtain ⟨h1, h2⟩ := (Finset.mem_filter.mp hp).2
    refine ⟨Finset.mem_singleton.mpr h1, ?_⟩
    unfold tilePortMass2
    simp only [h1, mem_act, ht, hxr, h2, not_false_eq_true, not_true_eq_false, ↓reduceIte, ne_eq]
    exact P.hw_pos
  have hzx : ∀ z ∈ ({x} : Finset (Torus3D H.L)), (e.curSt.site z).kind ≠ .terminal ∧ z ∈ casR T := fun z hz => by
    rw [Finset.mem_singleton.mp hz]; exact ⟨ht, hK0x⟩
  by_cases ha : (e.curSt.site x).kind = .auxiliary ∨ T.allAux = true
  · obtain ⟨rd, h1⟩ := sa ht ha
    obtain ⟨rd', h2⟩ := sah ht ha
    rw [h1, h2]
    exact ⟨R.al, fun _ => ⟨(relD_aux E R hc hx ht ha ξ).adv, stepP_aux ξ hzx hmb⟩⟩
  have hcp : (e.curSt.site x).kind = .coupled := by
    cases h' : (e.curSt.site x).kind
    · rfl
    · exact absurd (Or.inl h') ha
    · exact absurd h' ht
  by_cases hl : T.isLate = true ∧ 1 ≤ s ∧ omegaNextFlip T ω x = true
  · have hce := casc_eq E R ω hxs
    have hcs := casc_sites E R ω hxs ht
    rw [hce] at sch sbh
    cases hab : (slotCascade T ω e x).aborted
    · obtain ⟨rd, h1⟩ := sc ht ha hl hab
      obtain ⟨rd', h2⟩ := sch ht ha hl hab
      have hV : cascP T h (slotCascade T ω e x).queried = cascP T e (slotCascade T ω e x).queried := by
        unfold cascP
        refine Finset.filter_congr fun p _ => ?_
        constructor
        · rintro ⟨g1, g2⟩; exact ⟨g1, by rwa [R.mass2 (hcs _ g1).1] at g2⟩
        · rintro ⟨g1, g2⟩; exact ⟨g1, by rwa [R.mass2 (hcs _ g1).1]⟩
      rw [hV] at h2
      rw [h1, h2]
      refine ⟨congrArg (fun m => checkSpatialAlarm T (m ∪ (slotCascade T ω e x).marked)) R.mrk, fun _ =>
        ⟨(relD_casc E R hc hcs).adv, stepP_casc _ (fun z hz => ⟨(hcs z hz).2.1, (hcs z hz).2.2.1⟩)
          (bfsCascade_invariants T.B_cap T.R0 (by have := T.hB_ge; omega) _ _ _ x).2.2.2.2⟩⟩
    · have h1 : (clearStop (stepTileExec T A ω e)).spatialAlarm = true := sb ht ha hl hab
      have h2 : (clearStop (stepTileExec T A ω h)).spatialAlarm = true := sbh ht ha hl hab
      rw [h1, h2]
      exact ⟨rfl, fun h => Bool.noConfusion h⟩
  · obtain ⟨rd, h1⟩ := sf ht ha hl
    obtain ⟨rd', h2⟩ := sfh ht ha hl
    rw [h1, h2]
    exact ⟨R.al, fun _ => ⟨(relD_flip E R hc hx hcp _ hl).adv, stepP_flip _ hzx hmb⟩⟩

/-- **Paired runs.** -/
theorem relD_run (E : EntD T X δ B e0 h0) (ω : TileOmega P H T) (k : ℕ) (hk : k ≤ T.numSlots) :
    (iterFree T A ω h0 k).spatialAlarm = (iterFree T A ω e0 k).spatialAlarm ∧
      ((iterFree T A ω e0 k).spatialAlarm = false →
        RelD T X δ B e0 h0 (iterFree T A ω e0 k) (iterFree T A ω h0 k)) := by
  induction k with
  | zero => exact ⟨E.rel.al, fun _ => E.rel⟩
  | succ k ih =>
    obtain ⟨i1, i2⟩ := ih (by omega)
    rw [iterFree_succ, iterFree_succ]
    cases hal : (iterFree T A ω e0 k).spatialAlarm
    · have R := i2 hal
      obtain ⟨g1, g2⟩ := relD_step (A := A) E R ω (by rw [iterFree_stepIdx T A ω e0 E.idxE]; omega) hal
      exact ⟨g1, fun h => (g2 h).1⟩
    · have up : ∀ st : TileExecState P H T, st.stopped = st.spatialAlarm → st.spatialAlarm = true →
          (clearStop (stepTileExec T A ω st)).spatialAlarm = true := by
        intro st h1 h2
        cases h3 : (clearStop (stepTileExec T A ω st)).spatialAlarm
        · rw [alarm_mono_step T A ω st h1 h3] at h2; exact Bool.noConfusion h2
        · rfl
      have h1 := up _ (iterFree_stopped T A ω e0 (by rw [E.stE, E.alE]) k) hal
      have h2 := up _ (iterFree_stopped T A ω h0 (by rw [E.stH, E.alH]) k) (i1.trans hal)
      rw [h1, h2]
      exact ⟨rfl, fun h => Bool.noConfusion h⟩

/-- The alarm is monotone along a free run. -/
lemma alarm_mono (ω : TileOmega P H T) {ini : TileExecState P H T} (hst : ini.stopped = ini.spatialAlarm) {j k : ℕ}
    (hjk : j ≤ k) (h : (iterFree T A ω ini k).spatialAlarm = false) : (iterFree T A ω ini j).spatialAlarm = false := by
  induction k with
  | zero => rwa [Nat.le_zero.mp hjk]
  | succ k ih =>
    rcases Nat.lt_or_ge j (k + 1) with h' | h'
    · exact ih (by omega) (alarm_mono_step T A ω _ (iterFree_stopped T A ω ini hst k) h)
    · rwa [show j = k + 1 by omega]

end

end Anderson3D.GapTrans
