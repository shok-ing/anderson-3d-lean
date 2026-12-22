import Anderson3D.GapLocIface

/-!
# Replay locality: the site records along a free tile run

`iterFree T A ω ini k` is the trial without numerical stops from an arbitrary entering state; the
exact run `runTileFreeM` and the stored run `locRun` are both of this form.

* `freeStep_cases`: what one step does to the slot list, the site records and the saved signs.
* `SlotInv`, `slotInv_iterFree`: along an alarm-free ordinary run every slot is processed once, and a
  processed coupled slot carries the report of the next stage.
-/

namespace Anderson3D.GapLoc

open scoped BigOperators
open Anderson3D Anderson3D.StageState Anderson3D.OrdinaryTile Anderson3D.GapA.Exec
open AndersonTools

noncomputable section

variable {P : ScaleParams} {H : HorizonConfig P} {s l : ℕ}

/-- `k` steps without numerical stops from the entering state `ini`. -/
def iterFree (T : TileConfig P H s l) (A_pass : ℝ) (ω : TileOmega P H T) (ini : TileExecState P H T)
    (k : ℕ) : TileExecState P H T :=
  Nat.rec ini (fun _ prev => clearStop (stepTileExec T A_pass ω prev)) k

lemma iterFree_succ (T : TileConfig P H s l) (A_pass : ℝ) (ω : TileOmega P H T)
    (ini : TileExecState P H T) (k : ℕ) :
    iterFree T A_pass ω ini (k + 1) = clearStop (stepTileExec T A_pass ω (iterFree T A_pass ω ini k)) :=
  rfl

lemma runTileFreeM_eq_iterFree (T : TileConfig P H s l) (st0 : GlobalStageState H.L)
    (mass0 : Torus3D H.L → ℝ) (σ₀ : Torus3D H.L → Bool) (A_pass : ℝ) (k : ℕ) (ω : TileOmega P H T) :
    runTileFreeM T st0 mass0 σ₀ A_pass k ω =
      iterFree T A_pass ω (initTileExecStateM T st0 mass0 σ₀) k := rfl

lemma locRun_eq_iterFree (T : TileConfig P H s l) (B : Finset (Torus3D H.L)) (E : ℝ)
    (rec : Torus3D H.L → SiteData) (mass : Torus3D H.L → ℝ) (sgn : Torus3D H.L → Bool)
    (A_pass : ℝ) (k : ℕ) (ω : TileOmega P H T) :
    locRun T B E rec mass sgn A_pass k ω = iterFree T A_pass ω (locInit T B E rec mass sgn) k := rfl

lemma iterFree_stepIdx (T : TileConfig P H s l) (A_pass : ℝ) (ω : TileOmega P H T)
    (ini : TileExecState P H T) (h0 : ini.stepIdx = 0) (k : ℕ) :
    (iterFree T A_pass ω ini k).stepIdx = k := by
  induction k with
  | zero => exact h0
  | succ k ih =>
    change (stepTileExec T A_pass ω (iterFree T A_pass ω ini k)).stepIdx = k + 1
    rw [stepTileExec_stepIdx, ih]

lemma iterFree_stopped (T : TileConfig P H s l) (A_pass : ℝ) (ω : TileOmega P H T)
    (ini : TileExecState P H T) (h0 : ini.stopped = ini.spatialAlarm) (k : ℕ) :
    (iterFree T A_pass ω ini k).stopped = (iterFree T A_pass ω ini k).spatialAlarm := by
  cases k with
  | zero => exact h0
  | succ k => rfl

/-- The cascade at a slot `x` of the running state `st`. -/
def slotCascade (T : TileConfig P H s l) (ω : TileOmega P H T) (st : TileExecState P H T)
    (x : Torus3D H.L) : CascadeState H.L :=
  bfsCascade T.B_cap T.R0 (st.curSt.activeSet \ st.curSt.pendingSet) st.savedSign
    (omegaFinalSign T st.savedSign ω) x

/-- Effect of one free step, with chosen slot `x` and auxiliary bit `ξ`, on the records, saved signs,
masses, marks and the alarm. -/
inductive SlotEffect (T : TileConfig P H s l) (ω : TileOmega P H T) (ξ : Bool)
    (st st' : TileExecState P H T) (x : Torus3D H.L) : Prop
  | skip (hk : (st.curSt.site x).kind = .terminal) (hsite : st'.curSt.site = st.curSt.site)
      (hsign : st'.savedSign = st.savedSign) (hal : st'.spatialAlarm = st.spatialAlarm)
      (hmass : st'.portMass = st.portMass) (hmark : st'.marksSet = st.marksSet)
  | aux (hk : (st.curSt.site x).kind ≠ .terminal)
      (ha : (st.curSt.site x).kind = .auxiliary ∨ T.allAux = true)
      (hsite : st'.curSt.site = fun i => if i = x then
        (auxSlotUpdate P T.t (st.curSt.site x) ξ (st.fullG x x)).1 else st.curSt.site i)
      (hsign : st'.savedSign = st.savedSign) (hal : st'.spatialAlarm = st.spatialAlarm)
      (hmass : st'.portMass = fun i => if i = x then P.q else st.portMass i)
      (hmark : st'.marksSet = st.marksSet)
  | flip (hk : (st.curSt.site x).kind = .coupled) (hall : T.allAux = false)
      (hlate : ¬ (T.isLate = true ∧ 1 ≤ s ∧ omegaNextFlip T ω x = true))
      (hsite : st'.curSt.site = fun i => if i = x then
        (coupledSlotUpdate P H s (st.curSt.site x) (st.savedSign x) (omegaNextFlip T ω x)).1
        else st.curSt.site i)
      (hsign : st'.savedSign = fun i => if i = x then
        xor (st.savedSign x) (omegaNextFlip T ω x) else st.savedSign i)
      (hal : st'.spatialAlarm = st.spatialAlarm)
      (hmass : st'.portMass = fun i => if i = x then P.q else st.portMass i)
      (hmark : st'.marksSet = st.marksSet)
  | cascade (hk : (st.curSt.site x).kind = .coupled) (hall : T.allAux = false)
      (hlate : T.isLate = true ∧ 1 ≤ s ∧ omegaNextFlip T ω x = true)
      (hab : (slotCascade T ω st x).aborted = false)
      (hsite : st'.curSt.site = fun i => if i ∈ (slotCascade T ω st x).queried then
        { (st.curSt.site i) with
          kind := .terminal
          a := P.σ * Anderson3D.signVal (omegaFinalSign T st.savedSign ω i)
          clockIdx := H.m } else st.curSt.site i)
      (hsign : st'.savedSign = st.savedSign)
      (hal : st'.spatialAlarm = checkSpatialAlarm T (st.marksSet ∪ (slotCascade T ω st x).marked))
      (hmass : st'.portMass = fun i => if i ∈ (slotCascade T ω st x).queried then 0 else st.portMass i)
      (hmark : st'.marksSet = st.marksSet ∪ (slotCascade T ω st x).marked)
  | abort (hk : (st.curSt.site x).kind = .coupled) (hall : T.allAux = false)
      (hlate : T.isLate = true ∧ 1 ≤ s ∧ omegaNextFlip T ω x = true)
      (hab : (slotCascade T ω st x).aborted = true)
      (hsite : st'.curSt.site = st.curSt.site) (hsign : st'.savedSign = st.savedSign)
      (hal : st'.spatialAlarm = true) (hmass : st'.portMass = st.portMass)
      (hmark : st'.marksSet = st.marksSet)

/-- **One free step** of a run which is not stopped and still has the expected number of slots. -/
theorem freeStep_cases (T : TileConfig P H s l) (A_pass : ℝ) (ω : TileOmega P H T)
    (st : TileExecState P H T) (hk : st.stepIdx < T.numSlots) (hstop : st.stopped = false)
    (hrem : (omegaLehmer T ω ⟨st.stepIdx, hk⟩).val < st.remSlots.length) :
    (clearStop (stepTileExec T A_pass ω st)).remSlots =
        st.remSlots.eraseIdx (omegaLehmer T ω ⟨st.stepIdx, hk⟩).val ∧
      SlotEffect T ω (omegaAuxBit T ω ⟨st.stepIdx, hk⟩) st (clearStop (stepTileExec T A_pass ω st))
        (st.remSlots[(omegaLehmer T ω ⟨st.stepIdx, hk⟩).val]'hrem) := by
  by_cases hterm : (st.curSt.site (st.remSlots[(omegaLehmer T ω ⟨st.stepIdx, hk⟩).val]'hrem)).kind = .terminal
  · constructor
    · unfold stepTileExec clearStop
      simp only [hk, ↓reduceDIte, hstop, Bool.false_eq_true, ↓reduceIte, hrem, hterm]
    · refine .skip hterm ?_ ?_ ?_ ?_ ?_ <;>
      · unfold stepTileExec clearStop
        simp only [hk, ↓reduceDIte, hstop, Bool.false_eq_true, ↓reduceIte, hrem, hterm]
  by_cases haux : (st.curSt.site (st.remSlots[(omegaLehmer T ω ⟨st.stepIdx, hk⟩).val]'hrem)).kind = .auxiliary ∨
      T.allAux = true
  · constructor
    · unfold stepTileExec clearStop
      simp only [hk, ↓reduceDIte, hstop, Bool.false_eq_true, ↓reduceIte, hrem, hterm, haux,
        advanceTileRecords_remSlots]
    · refine .aux hterm haux ?_ ?_ ?_ ?_ ?_ <;>
      · unfold stepTileExec clearStop
        simp only [hk, ↓reduceDIte, hstop, Bool.false_eq_true, ↓reduceIte, hrem, hterm, haux]
        rfl
  have hcoup : (st.curSt.site (st.remSlots[(omegaLehmer T ω ⟨st.stepIdx, hk⟩).val]'hrem)).kind = .coupled := by
    cases h : (st.curSt.site (st.remSlots[(omegaLehmer T ω ⟨st.stepIdx, hk⟩).val]'hrem)).kind
    · rfl
    · exact absurd (Or.inl h) haux
    · exact absurd h hterm
  have hall : T.allAux = false := by
    cases h : T.allAux
    · rfl
    · exact absurd (Or.inr h) haux
  by_cases hrev : T.isLate = true ∧ 1 ≤ s ∧
      omegaNextFlip T ω (st.remSlots[(omegaLehmer T ω ⟨st.stepIdx, hk⟩).val]'hrem) = true
  · cases hab : (bfsCascade T.B_cap T.R0 (st.curSt.activeSet \ st.curSt.pendingSet) st.savedSign
        (omegaFinalSign T st.savedSign ω) (st.remSlots[(omegaLehmer T ω ⟨st.stepIdx, hk⟩).val]'hrem)).aborted
    · constructor
      · unfold stepTileExec clearStop
        simp only [hk, ↓reduceDIte, hstop, Bool.false_eq_true, ↓reduceIte, hrem, hterm, haux,
          hrev, and_self, hab, advanceTileRecords_remSlots]
      · refine .cascade hcoup hall hrev hab ?_ ?_ ?_ ?_ ?_ <;>
        · unfold stepTileExec clearStop
          simp only [hk, ↓reduceDIte, hstop, Bool.false_eq_true, ↓reduceIte, hrem, hterm,
            haux, hrev, and_self, hab]
          rfl
    · constructor
      · unfold stepTileExec clearStop
        simp only [hk, ↓reduceDIte, hstop, Bool.false_eq_true, ↓reduceIte, hrem, hterm, haux,
          hrev, and_self, hab]
      · refine .abort hcoup hall hrev hab ?_ ?_ ?_ ?_ ?_ <;>
        · unfold stepTileExec clearStop
          simp only [hk, ↓reduceDIte, hstop, Bool.false_eq_true, ↓reduceIte, hrem, hterm,
            haux, hrev, and_self, hab]
  · constructor
    · unfold stepTileExec clearStop
      simp only [hk, ↓reduceDIte, hstop, Bool.false_eq_true, ↓reduceIte, hrem, hterm, haux,
        hrev, advanceTileRecords_remSlots]
    · refine .flip hcoup hall hrev ?_ ?_ ?_ ?_ ?_ <;>
      · unfold stepTileExec clearStop
        simp only [hk, ↓reduceDIte, hstop, Bool.false_eq_true, ↓reduceIte, hrem, hterm, haux,
          hrev]
        rfl

/-- The root of a cascade is queried. -/
lemma root_mem_queried {L : ℕ} [NeZero L] (B_cap R0 : ℕ) (elig : Finset (Torus3D L))
    (σ₀ fin : Torus3D L → Bool) (x : Torus3D L) :
    x ∈ (bfsCascade B_cap R0 elig σ₀ fin x).queried := by
  have hstep : ∀ cs : CascadeState L, x ∈ cs.queried →
      x ∈ (bfsCascadeWave B_cap R0 elig σ₀ fin cs).queried := by
    intro cs h
    unfold bfsCascadeWave
    split_ifs
    · exact h
    · dsimp only
      split_ifs <;> exact Finset.mem_union_left _ h
  have hit : ∀ n : ℕ, x ∈ (Nat.rec (motive := fun _ => CascadeState L)
      { marked := {x}, frontier := {x}, queried := {x}, aborted := false }
      (fun _ prev => bfsCascadeWave B_cap R0 elig σ₀ fin prev) n).queried := by
    intro n
    induction n with
    | zero => exact Finset.mem_singleton_self x
    | succ n ih => exact hstep _ ih
  exact hit (B_cap + 1)

/-! ## Slot invariant of an ordinary run -/

/-- Records of an alarm-free run relative to the entering records `f0` and saved signs `σ0`. -/
structure SlotInv (T : TileConfig P H s l) (ω : TileOmega P H T) (f0 : Torus3D H.L → SiteData)
    (σ0 : Torus3D H.L → Bool) (k : ℕ) (st : TileExecState P H T) : Prop where
  len : st.remSlots.length = T.numSlots - k
  nodup : st.remSlots.Nodup
  sub : ∀ v ∈ st.remSlots, v ∈ T.Q_tile
  pend : ∀ v, (st.curSt.site v).pending = (f0 v).pending
  kind : ∀ v, (st.curSt.site v).kind = (f0 v).kind ∨ (st.curSt.site v).kind = .terminal
  keep : ∀ v, v ∉ T.Q_tile ∨ v ∈ st.remSlots →
    (st.curSt.site v = f0 v ∨ (st.curSt.site v).kind = .terminal) ∧ st.savedSign v = σ0 v
  done : T.allAux = false → ∀ v ∈ T.Q_tile, v ∉ st.remSlots → (st.curSt.site v).kind = .coupled →
    (st.curSt.site v).a = Anderson3D.signVal (xor (σ0 v) (omegaNextFlip T ω v)) *
      Replay.reportMag P.σ P.q H.m (s + 1)

lemma alarm_mono_step (T : TileConfig P H s l) (A_pass : ℝ) (ω : TileOmega P H T)
    (st : TileExecState P H T) (h0 : st.stopped = st.spatialAlarm)
    (h : (clearStop (stepTileExec T A_pass ω st)).spatialAlarm = false) : st.spatialAlarm = false := by
  cases h1 : st.spatialAlarm
  · rfl
  · rw [h1] at h0
    have hE : (stepTileExec T A_pass ω st).spatialAlarm = true := by
      unfold stepTileExec
      simp only [h0, ↓reduceIte]
      split_ifs <;> exact h1
    exact absurd (show (stepTileExec T A_pass ω st).spatialAlarm = false from h) (by rw [hE]; decide)

/-- **Slot invariant along an alarm-free run.** -/
theorem slotInv_iterFree (T : TileConfig P H s l) (A_pass : ℝ) (ω : TileOmega P H T)
    (ini : TileExecState P H T) (h0 : ini.stepIdx = 0) (hst : ini.stopped = ini.spatialAlarm)
    (hrs : ini.remSlots = T.slotList) (k : ℕ) (hk : k ≤ T.numSlots)
    (hal : (iterFree T A_pass ω ini k).spatialAlarm = false) :
    SlotInv T ω ini.curSt.site ini.savedSign k (iterFree T A_pass ω ini k) := by
  induction k with
  | zero =>
    refine ⟨by change ini.remSlots.length = _; rw [hrs]; rfl,
      by change ini.remSlots.Nodup; rw [hrs]; exact T.hslots_nodup, fun v hv => ?_, fun _ => rfl,
      fun _ => Or.inl rfl, fun _ _ => ⟨Or.inl rfl, rfl⟩, fun _ v hv hn => ?_⟩
    · change v ∈ ini.remSlots at hv; rw [hrs] at hv; exact List.mem_toFinset.mpr hv
    · change v ∉ ini.remSlots at hn; rw [hrs] at hn; exact absurd (List.mem_toFinset.mp hv) hn
  | succ k ih =>
    rw [iterFree_succ] at hal ⊢
    have hs := iterFree_stopped T A_pass ω ini hst k
    have hidx := iterFree_stepIdx T A_pass ω ini h0 k
    generalize iterFree T A_pass ω ini k = st at *
    have hal0 := alarm_mono_step T A_pass ω st hs hal
    have I := ih (by omega) hal0
    have hkk : st.stepIdx < T.numSlots := by omega
    have hrem : (omegaLehmer T ω ⟨st.stepIdx, hkk⟩).val < st.remSlots.length := by
      have h := (omegaLehmer T ω ⟨st.stepIdx, hkk⟩).isLt
      rw [I.len]; dsimp only at h; omega
    obtain ⟨hR, hE⟩ := freeStep_cases T A_pass ω st hkk (by rw [hs, hal0]) hrem
    generalize clearStop (stepTileExec T A_pass ω st) = st' at *
    generalize (omegaLehmer T ω ⟨st.stepIdx, hkk⟩).val = c at *
    have hxmem : st.remSlots[c]'hrem ∈ st.remSlots := List.getElem_mem _
    have hmem : ∀ v, v ∈ st'.remSlots ↔ v ≠ st.remSlots[c]'hrem ∧ v ∈ st.remSlots := by
      intro v
      rw [hR, ← I.nodup.erase_getElem c hrem, I.nodup.mem_erase_iff]
    generalize st.remSlots[c]'hrem = x at *
    have hxQ : x ∈ T.Q_tile := I.sub x hxmem
    have hlen : st'.remSlots.length = T.numSlots - (k + 1) := by
      rw [hR, List.length_eraseIdx_of_lt hrem, I.len]; omega
    have hnd : st'.remSlots.Nodup := by rw [hR]; exact I.nodup.sublist (List.eraseIdx_sublist _ _)
    have hsub : ∀ v ∈ st'.remSlots, v ∈ T.Q_tile := fun v hv => I.sub v ((hmem v).1 hv).2
    have hkeep' : ∀ v, v ∉ T.Q_tile ∨ v ∈ st'.remSlots → v ≠ x ∧ (v ∉ T.Q_tile ∨ v ∈ st.remSlots) := by
      rintro v (hv | hv)
      · exact ⟨fun h => hv (h ▸ hxQ), Or.inl hv⟩
      · exact ⟨((hmem v).1 hv).1, Or.inr ((hmem v).1 hv).2⟩
    have hdone' : ∀ v, v ∉ st'.remSlots → v = x ∨ v ∉ st.remSlots := by
      intro v hv
      by_cases h : v = x
      · exact Or.inl h
      · exact Or.inr fun h' => hv ((hmem v).2 ⟨h, h'⟩)
    cases hE with
    | skip hT hsite hsign _ _ _ =>
      refine ⟨hlen, hnd, hsub, by rw [hsite]; exact I.pend, by rw [hsite]; exact I.kind,
        fun v hv => by rw [hsite, hsign]; exact I.keep v (hkeep' v hv).2, fun ha v hv hn hcp => ?_⟩
      rw [hsite] at hcp ⊢
      rcases hdone' v hn with h | h
      · rw [h, hT] at hcp; exact SiteKind.noConfusion hcp
      · exact I.done ha v hv h hcp
    | aux hnt ha hsite hsign _ _ _ =>
      refine ⟨hlen, hnd, hsub, fun v => ?_, fun v => ?_, fun v hv => ?_, fun hall v hv hn hcp => ?_⟩
      · rw [hsite]; dsimp only; split_ifs with h
        · rw [h]; exact I.pend x
        · exact I.pend v
      · rw [hsite]; dsimp only; split_ifs with h
        · rw [h]; exact I.kind x
        · exact I.kind v
      · rw [hsite, hsign]; dsimp only; rw [ite_eq_right (hkeep' v hv).1]
        exact I.keep v (hkeep' v hv).2
      · rw [hsite] at hcp ⊢; dsimp only at hcp ⊢
        rcases hdone' v hn with h | h
        · rw [ite_eq_left h] at hcp
          have h2 : (st.curSt.site x).kind = .coupled := hcp
          rcases ha with ha | ha
          · rw [h2] at ha; exact SiteKind.noConfusion ha
          · rw [hall] at ha; exact Bool.noConfusion ha
        · have hne : v ≠ x := fun h' => h (h' ▸ hxmem)
          rw [ite_eq_right hne] at hcp ⊢; exact I.done hall v hv h hcp
    | flip hcp0 hall0 _ hsite hsign _ _ _ =>
      refine ⟨hlen, hnd, hsub, fun v => ?_, fun v => ?_, fun v hv => ?_, fun hall v hv hn hcp => ?_⟩
      · rw [hsite]; dsimp only; split_ifs with h
        · rw [h]; exact I.pend x
        · exact I.pend v
      · rw [hsite]; dsimp only; split_ifs with h
        · rw [h]; exact I.kind x
        · exact I.kind v
      · rw [hsite, hsign]; dsimp only
        rw [ite_eq_right (hkeep' v hv).1, ite_eq_right (hkeep' v hv).1]
        exact I.keep v (hkeep' v hv).2
      · rw [hsite] at hcp ⊢; dsimp only at hcp ⊢
        rcases hdone' v hn with h | h
        · rw [ite_eq_left h]
          change Anderson3D.signVal (xor (st.savedSign x) (omegaNextFlip T ω x)) * _ = _
          rw [(I.keep x (Or.inr hxmem)).2, h]
        · have hne : v ≠ x := fun h' => h (h' ▸ hxmem)
          rw [ite_eq_right hne] at hcp ⊢; exact I.done hall v hv h hcp
    | cascade _ _ _ _ hsite hsign _ _ _ =>
      have hxq : x ∈ (slotCascade T ω st x).queried := root_mem_queried _ _ _ _ _ _
      refine ⟨hlen, hnd, hsub, fun v => ?_, fun v => ?_, fun v hv => ?_, fun hall v hv hn hcp => ?_⟩
      · rw [hsite]; dsimp only; split_ifs with h
        · exact I.pend v
        · exact I.pend v
      · rw [hsite]; dsimp only; split_ifs with h
        · exact Or.inr rfl
        · exact I.kind v
      · rw [hsite, hsign]; dsimp only
        refine ⟨?_, (I.keep v (hkeep' v hv).2).2⟩
        split_ifs with h
        · exact Or.inr rfl
        · exact (I.keep v (hkeep' v hv).2).1
      · rw [hsite] at hcp ⊢; dsimp only at hcp ⊢
        by_cases hq : v ∈ (slotCascade T ω st x).queried
        · rw [ite_eq_left hq] at hcp; exact SiteKind.noConfusion hcp
        · rw [ite_eq_right hq] at hcp ⊢
          rcases hdone' v hn with h | h
          · rw [h] at hq; exact absurd hxq hq
          · exact I.done hall v hv h hcp
    | abort _ _ _ _ _ _ ha _ _ =>
      rw [ha] at hal; exact Bool.noConfusion hal

end

end Anderson3D.GapLoc
