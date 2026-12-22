import Anderson3D.GapASchedReads3
import Anderson3D.GapLocRun

/-!
# Part A, concrete schedule 11: the state entering a sweep is constant on the cylinder of its reads

* `exMid`, `exStage`, `exState`: the exact run at one energy which follows the decisions of the stored
  run: sweep, reset, and at clearing stages commit and second reset.  The exact fixed points of the
  resets are arbitrary functions `e1`, `e2` of the state they are computed from.
* `stReads`: reads of that run: first trials of the sweeps and, at clearing stages, all coordinates of
  the true signs of the installed and failed sites.
* `clearLayer_unread_reads`: the clearing step reads no other sign.
* `entryConst_run`: `EntryConst` at the start of every stage, on the samples for which the energy is off
  the earlier clearing cuts.
-/

namespace Anderson3D.GapA.Sched

open Anderson3D Anderson3D.StageState Anderson3D.OrdinaryTile Anderson3D.Multiscale
open Anderson3D.GapAProb Anderson3D.GapA.Exec Anderson3D.GapLoc Anderson3D.SweepReset Anderson3D.StageTrans
open AndersonTools

noncomputable section

/-! ## 1. Cuts and signs -/

/-- An energy off the first cut set with the same cell for the second one is off the second one. -/
lemma notMem_of_cellOf {U U' : Finset ℝ} {E : ℝ} (hE : E ∉ U) (h : cellOf U E = cellOf U' E) :
    E ∉ U' := by
  classical
  intro hm
  obtain ⟨e, he, hcell⟩ : ∃ e, E < e ∧ Replay.sameCell U E e := by
    by_cases hne : (U.filter (E < ·)).Nonempty
    · obtain ⟨c0, hc0, hmin⟩ := Finset.exists_min_image _ id hne
      refine ⟨c0, (Finset.mem_filter.1 hc0).2, fun c hc => ⟨fun h1 => h1.trans (Finset.mem_filter.1 hc0).2,
        fun h1 => ?_⟩⟩
      by_contra h2
      rcases lt_or_eq_of_le (not_lt.1 h2) with h3 | h3
      · exact absurd (hmin c (Finset.mem_filter.2 ⟨hc, h3⟩)) (not_le.2 h1)
      · exact hE (h3 ▸ hc)
    · refine ⟨E + 1, lt_add_one E, fun c hc => ⟨fun h1 => h1.trans (lt_add_one E), fun _ => ?_⟩⟩
      by_contra h2
      rcases lt_or_eq_of_le (not_lt.1 h2) with h3 | h3
      · exact hne ⟨c, Finset.mem_filter.2 ⟨hc, h3⟩⟩
      · exact hE (h3 ▸ hc)
  have h1 : e ∈ cellOf U' E := h ▸ (show e ∈ cellOf U E from hcell)
  exact lt_irrefl E ((h1 E hm).2 he)

section Clear

variable {Ω X : Type} [DecidableEq X]

/-- **The clearing step reads the signs of the installed and failed sites only.** -/
theorem clearLayer_unread_reads {Q : ClearLoc Ω X} {u v : ℝ} (hQ : ClearLocOK Q u v) {ω ω' : Ω}
    {C : X → Finset ℝ} {r : ℝ → X → SRec} (hC : NodeConst C r) {E : ℝ} (hE : E ∈ Set.Ioo u v)
    (hcut : ∀ c, E ∉ ancCuts (clearLayer Q) ω C r c)
    (hη : ∀ c x, x ∈ (ancDec (clearLayer Q) u v ω C r E c).1 ∨ x ∈ (ancDec (clearLayer Q) u v ω C r E c).2 →
      Q.η ω x = Q.η ω' x) :
    Unread (clearLayer Q) u v ω ω' C r E := by
  have hL := clearLayer_reads hQ
  have key : ∀ c, let I := (Q.Nb c).biUnion C
      let e := ancRep (clearLayer Q) u v ω C r E c
      cellOf (Q.sub c ω (r E) (cellOf I E)) E = cellOf (Q.sub c ω' (r E) (cellOf I E)) E ∧
        Q.dec c ω (r E) (cellOf I E) e = Q.dec c ω' (r E) (cellOf I E) e := by
    intro c I e
    obtain ⟨h1, h2, h3⟩ := ancRep_spec (L := clearLayer Q) (ω := ω) (C := C) (r := r) (c := c) hE (hcut c)
    obtain ⟨h4, h5⟩ := (sameCell_ancCuts hL hC c E e).mp h1
    have hI : cellOf I E = cellOf I e := cellOf_eq_of_sameCell h4
    have h6 : e ∉ I := fun h => h3 (sub_ancCuts (L := clearLayer Q) ω C r c h)
    have h7 : e ∉ Q.sub c ω (r E) (cellOf I E) := notMem_sub_of_ancCuts hL hC h3 h4
    have h8 : ∀ x, x ∈ (Q.dec c ω (r E) (cellOf I E) e).1 ∨ x ∈ (Q.dec c ω (r E) (cellOf I E) e).2 →
        Q.η ω x = Q.η ω' x := fun x hx => hη c x hx
    rw [hI] at h7 h8 ⊢
    obtain ⟨h9, h10⟩ := hQ.unread c ω ω' (r E) I e h2 h6 h7 h8
    refine ⟨?_, h10⟩
    have h5' : Replay.sameCell (Q.sub c ω (r E) (cellOf I e)) E e := by rw [← hI]; exact h5
    have h11 : Replay.sameCell (Q.sub c ω' (r E) (cellOf I e)) e E := by
      have : E ∈ cellOf (Q.sub c ω (r E) (cellOf I e)) e := sameCell_symm' h5'
      rw [h9] at this; exact this
    rw [cellOf_eq_of_sameCell h5', h9, cellOf_eq_of_sameCell h11]
  refine ⟨fun c => (key c).1, fun c => (key c).2, fun x => ?_⟩
  change commitRec _ _ _ _ _ = commitRec _ _ _ _ _
  by_cases hx : ∃ c ∈ Q.nb' x, x ∈ (ancDec (clearLayer Q) u v ω C r E c).1
  · obtain ⟨c, _, hc⟩ := hx
    rw [hη c x (Or.inl hc)]
  · unfold commitRec
    rw [ite_eq_right hx, ite_eq_right hx]

omit [DecidableEq X] in
/-- Cuts of the anchors after a step which does not see the difference of the samples. -/
lemma ancCuts_off {Q : ClearLoc Ω X} {u v : ℝ} (hQ : ClearLocOK Q u v) {ω ω' : Ω}
    {C C' : X → Finset ℝ} {r r' : ℝ → X → SRec} {E : ℝ}
    (hcut : ∀ c, E ∉ ancCuts (clearLayer Q) ω C r c)
    (h : ∀ x, SameAt (stepCuts (clearLayer Q) ω C r) (stepCuts (clearLayer Q) ω' C' r')
      (stepRec (clearLayer Q) u v ω C r) (stepRec (clearLayer Q) u v ω' C' r') E x) (c : X) :
    E ∉ ancCuts (clearLayer Q) ω' C' r' c := by
  have h1 : E ∉ stepCuts (clearLayer Q) ω C r c := fun hm => by
    obtain ⟨c', _, hc'⟩ := Finset.mem_biUnion.1 hm
    exact hcut c' hc'
  exact fun hm => notMem_of_cellOf h1 (h c).1 (Finset.mem_biUnion.2 ⟨c, hQ.self' c, hm⟩)

end Clear

/-- The commit only sees the signs of the installed sites. -/
lemma commit_congr {L : ℕ} [NeZero L] (st : GlobalStageState L) (σ : ℝ) {η η' : Torus3D L → Bool}
    {V : Finset (Torus3D L)} (Fp : Finset (Torus3D L)) (h : ∀ x ∈ V, η x = η' x) :
    applySimultaneousCommit st σ η V Fp = applySimultaneousCommit st σ η' V Fp := by
  unfold applySimultaneousCommit
  congr 1
  funext x
  by_cases hx : x ∈ V
  · rw [ite_eq_left hx, ite_eq_left hx, h x hx]
  · rw [ite_eq_right hx, ite_eq_right hx]

/-! ## 2. The exact run at one energy -/

section Run

variable {P : ScaleParams} {H : HorizonConfig P} {Ω : Type}
  {sch : (s : Fin H.m) → SweepSchedule P H Ω s.val}

/-- Exact values written by the resets, as a function of the state they are computed from. -/
abbrev ResetFun (H : HorizonConfig P) : Type :=
  Fin H.m → (st : GlobalStageState H.L) → {i // i ∈ st.activeSet} → ℂ

variable (D : RunLoc sch) (u v : ℝ) (e1 e2 : ResetFun H) (S0 : GlobalStageState H.L) (E : ℝ)

/-- State after sweep and first reset. -/
def exMid (ω : Ω) (s : Fin H.m) (p : Pr H) (st : GlobalStageState H.L) : GlobalStageState H.L :=
  updateActiveR (sweepEndM (sch s) ω (sweepDec (D.sweep s) u v ω p E) st) (e1 s _)
    fun i => mid1Val D u v ω s p E i.1

/-- State after the commit. -/
def exCommit (ω : Ω) (s : Fin H.m) (p : Pr H) (st : GlobalStageState H.L) : GlobalStageState H.L :=
  applySimultaneousCommit (exMid D u v e1 E ω s p st) (D.clear s).σ ((D.clear s).η ω)
    (clearV D u v ω s p E) (clearF D u v ω s p E)

/-- State after the stage. -/
def exStage (ω : Ω) (s : Fin H.m) (p : Pr H) (st : GlobalStageState H.L) : GlobalStageState H.L :=
  if s.val + 1 ≤ H.J_clear then
    updateActiveR (exCommit D u v e1 E ω s p st) (e2 s _) fun i => mid2Val D u v ω s p E i.1
  else exMid D u v e1 E ω s p st

/-- **The exact run at the energy `E`** along the decisions of the stored run. -/
def exState (ω : Ω) : ℕ → GlobalStageState H.L
  | 0 => S0
  | s + 1 => if h : s < H.m then exStage D u v e1 e2 E ω ⟨s, h⟩ (runPair D u v ω s) (exState ω s)
      else exState ω s

lemma exState_succ (ω : Ω) (s : Fin H.m) : exState D u v e1 e2 S0 E ω (s.val + 1) =
    exStage D u v e1 e2 E ω s (runPair D u v ω s.val) (exState D u v e1 e2 S0 E ω s.val) :=
  dite_eq_left s.isLt

variable {D u v e1 e2 S0 E}

lemma exStage_hasRec (hD : RunLocOK D u v) (ω : Ω) (s : Fin H.m) (p : Pr H) (hp : Clean (H := H) (p.2 E))
    {st : GlobalStageState H.L} (h : HasRec st (p.2 E)) :
    HasRec (exStage D u v e1 e2 E ω s p st) ((stagePair D u v ω s p).2 E) := by
  have h1 : HasRec (exMid D u v e1 E ω s p st) ((midPair D u v ω s p).2 E) :=
    stored_mid (ω := ω) hD s p E hp h (e1 s _) _ fun _ => rfl
  by_cases hc : s.val + 1 ≤ H.J_clear
  · have e : exStage D u v e1 e2 E ω s p st = updateActiveR (exCommit D u v e1 E ω s p st) (e2 s _)
        fun i => mid2Val D u v ω s p E i.1 := ite_eq_left hc
    rw [e]
    exact stored_commit (ω := ω) hD s hc p E h1 (e2 s _) _ fun _ => rfl
  · have e : exStage D u v e1 e2 E ω s p st = exMid D u v e1 E ω s p st := ite_eq_right hc
    rw [e, stagePair_noclear ω s hc]
    exact h1

/-- The exact run carries the stored records. -/
theorem exState_hasRec (hD : RunLocOK D u v) (h0 : HasRec S0 (fun x => ⟨eraseExact (D.r0 E x), 1, false⟩))
    (ω : Ω) (s : ℕ) : HasRec (exState D u v e1 e2 S0 E ω s) ((runPair D u v ω s).2 E) := by
  induction s with
  | zero => exact h0
  | succ s ih =>
    by_cases hs : s < H.m
    · have q1 : exState D u v e1 e2 S0 E ω (s + 1) = _ := dite_eq_left hs
      have q2 : runPair D u v ω (s + 1) = _ := dite_eq_left hs
      rw [q1, q2]
      exact exStage_hasRec hD ω ⟨s, hs⟩ _ (runPair_clean ω s E) ih
    · have q1 : exState D u v e1 e2 S0 E ω (s + 1) = exState D u v e1 e2 S0 E ω s := dite_eq_right hs
      have q2 : runPair D u v ω (s + 1) = runPair D u v ω s := dite_eq_right hs
      rw [q1, q2]
      exact ih

/-- **`StoredEq` at the start of every sweep.** -/
theorem exState_storedEq (hD : RunLocOK D u v)
    (h0 : HasRec S0 (fun x => ⟨eraseExact (D.r0 E x), 1, false⟩)) (ω : Ω) (s : Fin H.m) :
    StoredEq (sch s) (SweepAccM.init (sch s).nT (exState D u v e1 e2 S0 E ω s.val))
      ((runPair D u v ω s.val).2 E) := by
  have hp := runPair_clean (D := D) (u := u) (v := v) ω s.val E
  exact ⟨exState_hasRec hD h0 ω s.val, fun i _ => (hp i).1.symm, fun i =>
    ⟨fun h' => Bool.noConfusion ((hp i).2.symm.trans h'), fun h' => absurd h' (Finset.notMem_empty i)⟩⟩

variable (D u v E) in
/-- `E` is off the clearing cuts of the clearing stages before stage `s`. -/
def ClearGood (s : ℕ) (ω : Ω) : Prop :=
  ∀ s' : Fin H.m, s'.val < s → s'.val + 1 ≤ H.J_clear → ∀ c, E ∉ ancCuts (clearLayer (D.clear s')) ω
    (midPair D u v ω s' (runPair D u v ω s'.val)).1 (midPair D u v ω s' (runPair D u v ω s'.val)).2 c

/-- The end of the sweep is a function of the last accumulator. -/
lemma sweepEndM_congr {s : Fin H.m} {ω ω' : Ω} {d d' : ∀ k, TileDecision (sch s) k}
    {st st' : GlobalStageState H.L}
    (h : prefixAccM (sch s) ω' d' st' (sch s).order.length = prefixAccM (sch s) ω d st (sch s).order.length) :
    sweepEndM (sch s) ω' d' st' = sweepEndM (sch s) ω d st := by
  rw [prefixAccM_length, prefixAccM_length] at h
  unfold sweepEndM
  rw [h]

/-- One reset: equal cells and records, and equal written values. -/
lemma reset_same {R : ResetLoc (Torus3D H.L)} (hR : ResetLocOK R) (f : SRec → SRec) {ω ω' : Ω}
    {q q' : Pr H} (hc : NodeConst q.1 q.2) (hc' : NodeConst q'.1 q'.2)
    (h : ∀ x, SameAt q.1 q'.1 q.2 q'.2 E x) :
    ancDec (R.layer Ω f) u v ω' q'.1 q'.2 E = ancDec (R.layer Ω f) u v ω q.1 q.2 E ∧
    ∀ x, SameAt (stepPair (R.layer Ω f) u v ω q).1 (stepPair (R.layer Ω f) u v ω' q').1
      (stepPair (R.layer Ω f) u v ω q).2 (stepPair (R.layer Ω f) u v ω' q').2 E x :=
  ⟨ancDec_sameAt (hR.reads Ω f) hc hc' h (R.unread f u v ω ω' _ _ E),
    sameAt_step (hR.reads Ω f) hc hc' h (R.unread f u v ω ω' _ _ E)⟩

/-- **Sweep and first reset.** -/
lemma exMid_same (hD : RunLocOK D u v) (s : Fin H.m) {ω ω' : Ω} {p p' : Pr H} {st st' : GlobalStageState H.L}
    (hc : NodeConst p.1 p.2) (hc' : NodeConst p'.1 p'.2)
    (hsw : ∀ x, SameAt (sweepPre (D.sweep s) u v ω p (sch s).order.length).1
      (sweepPre (D.sweep s) u v ω' p' (sch s).order.length).1
      (sweepPre (D.sweep s) u v ω p (sch s).order.length).2
      (sweepPre (D.sweep s) u v ω' p' (sch s).order.length).2 E x)
    (hend : sweepEndM (sch s) ω' (sweepDec (D.sweep s) u v ω' p' E) st' =
      sweepEndM (sch s) ω (sweepDec (D.sweep s) u v ω p E) st) :
    exMid D u v e1 E ω' s p' st' = exMid D u v e1 E ω s p st ∧
    ∀ x, SameAt (midPair D u v ω s p).1 (midPair D u v ω' s p').1 (midPair D u v ω s p).2
      (midPair D u v ω' s p').2 E x := by
  obtain ⟨h1, h2⟩ := reset_same (hD.reset1 s) promote (ω := ω) (ω' := ω')
    (sweepPre_const (hD.sweep s) u v ω hc _ le_rfl) (sweepPre_const (hD.sweep s) u v ω' hc' _ le_rfl) hsw
  refine ⟨?_, h2⟩
  have h3 : ∀ i, mid1Val D u v ω' s p' E i = mid1Val D u v ω s p E i := fun i => congrFun h1 i
  unfold exMid
  rw [hend]
  exact congrArg _ (funext fun i => h3 i.1)

/-- **Commit and second reset**, if the two samples have the same signs on the installed and failed
sites. -/
lemma exStage_same (hD : RunLocOK D u v) (hE : E ∈ Set.Ioo u v) (s : Fin H.m) (hs : s.val + 1 ≤ H.J_clear)
    {ω ω' : Ω} {p p' : Pr H} {st st' : GlobalStageState H.L}
    (hc : NodeConst p.1 p.2) (hc' : NodeConst p'.1 p'.2)
    (hst : exMid D u v e1 E ω' s p' st' = exMid D u v e1 E ω s p st)
    (hmid : ∀ x, SameAt (midPair D u v ω s p).1 (midPair D u v ω' s p').1 (midPair D u v ω s p).2
      (midPair D u v ω' s p').2 E x)
    (hcut : ∀ c, E ∉ ancCuts (clearLayer (D.clear s)) ω (midPair D u v ω s p).1 (midPair D u v ω s p).2 c)
    (hη : ∀ x ∈ clearV D u v ω s p E ∪ clearF D u v ω s p E, (D.clear s).η ω x = (D.clear s).η ω' x) :
    exStage D u v e1 e2 E ω' s p' st' = exStage D u v e1 e2 E ω s p st ∧
    (∀ x, SameAt (stagePair D u v ω s p).1 (stagePair D u v ω' s p').1 (stagePair D u v ω s p).2
      (stagePair D u v ω' s p').2 E x) ∧
    (∀ c, E ∉ ancCuts (clearLayer (D.clear s)) ω' (midPair D u v ω' s p').1 (midPair D u v ω' s p').2 c) ∧
    clearV D u v ω' s p' E = clearV D u v ω s p E ∧ clearF D u v ω' s p' E = clearF D u v ω s p E := by
  have hL := clearLayer_reads (hD.clear s)
  have m1 := midPair_const ω hD s hc
  have m2 := midPair_const ω' hD s hc'
  have hU := clearLayer_unread_reads (hD.clear s) (ω' := ω') m1 hE hcut fun c x hx =>
    hη x (by
      rcases hx with hx | hx
      · exact Finset.mem_union_left _ (Finset.mem_biUnion.2 ⟨c, Finset.mem_univ _, hx⟩)
      · exact Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨c, Finset.mem_univ _, hx⟩))
  have hdec := ancDec_sameAt hL m1 m2 hmid hU
  have hcl : ∀ x, SameAt (clearPair D u v ω s p).1 (clearPair D u v ω' s p').1
      (clearPair D u v ω s p).2 (clearPair D u v ω' s p').2 E x := sameAt_step hL m1 m2 hmid hU
  have hV : clearV D u v ω' s p' E = clearV D u v ω s p E := by unfold clearV; rw [hdec]
  have hF : clearF D u v ω' s p' E = clearF D u v ω s p E := by unfold clearF; rw [hdec]
  obtain ⟨h1, h2⟩ := reset_same (hD.reset2 s) id (ω := ω) (ω' := ω') (clearPair_const ω hD s hc)
    (clearPair_const ω' hD s hc') hcl
  have h3 : ∀ i, mid2Val D u v ω' s p' E i = mid2Val D u v ω s p E i := fun i => congrFun h1 i
  have hcom : exCommit D u v e1 E ω' s p' st' = exCommit D u v e1 E ω s p st := by
    unfold exCommit
    rw [hst, hV, hF]
    exact (commit_congr _ _ _ fun x hx => hη x (Finset.mem_union_left _ hx)).symm
  refine ⟨?_, ?_, ancCuts_off (hD.clear s) hcut hcl, hV, hF⟩
  · unfold exStage
    rw [ite_eq_left hs, ite_eq_left hs, hcom]
    exact congrArg _ (funext fun i => h3 i.1)
  · unfold stagePair
    rw [ite_eq_left hs, ite_eq_left hs]
    exact h2

end Run

/-! ## 3. The concrete schedules -/

section Conc

variable {P : ScaleParams} {H : HorizonConfig P}
  {PrivCoord : Type} [Fintype PrivCoord] [DecidableEq PrivCoord]
  {PrivVal : PrivCoord → Type} [∀ c, Fintype (PrivVal c)] [∀ c, DecidableEq (PrivVal c)]
  {P_priv : Replay.FiniteProductSpace PrivCoord PrivVal}
  {I : SchedInp P H} {pSite : PrivCoord → Torus3D H.L}
  (F : SeedFam P_priv I pSite) (A_pass : ℝ) (signOf : GlobalStageState H.L → Torus3D H.L → Bool)
  (D : RunLoc fun s : Fin H.m => sched F A_pass signOf s) (u v : ℝ) (e1 e2 : ResetFun H)
  (S0 : GlobalStageState H.L) (E : ℝ)

/-- **Coordinates read before stage `s`** by the exact run at the energy `E`. -/
def stReads (ω : FullOmega H.L H.m PrivCoord PrivVal) : ℕ → Finset (FullCoord H.L H.m PrivCoord)
  | 0 => ∅
  | s + 1 => if h : s < H.m then
      runHist F A_pass signOf ⟨s, h⟩ ω (sweepDec (D.sweep ⟨s, h⟩) u v ω (runPair D u v ω s) E)
          (exState D u v e1 e2 S0 E ω s) (stReads ω s) (sched F A_pass signOf ⟨s, h⟩).order.length ∪
        if s + 1 ≤ H.J_clear then trueSignReads (clearV D u v ω ⟨s, h⟩ (runPair D u v ω s) E ∪
          clearF D u v ω ⟨s, h⟩ (runPair D u v ω s) E) else ∅
      else stReads ω s

variable {F A_pass signOf D u v e1 e2 S0 E}

lemma histCyl_union {ω : FullOmega H.L H.m PrivCoord PrivVal}
    {A B : Finset (FullCoord H.L H.m PrivCoord)} {ω' : FullOmega H.L H.m PrivCoord PrivVal}
    (h : ω' ∈ histCyl ω (A ∪ B)) : ω' ∈ histCyl ω A ∧ ω' ∈ histCyl ω B :=
  ⟨histCyl_anti Finset.subset_union_left h, histCyl_anti Finset.subset_union_right h⟩

/-- **`EntryConst` at the start of every stage.**  `hη`: the clearing steps read the true signs. -/
theorem entryConst_run (hD : RunLocOK D u v) (hE : E ∈ Set.Ioo u v)
    (hη : ∀ s ω, (D.clear s).η ω = fullOmegaTrueSign ω)
    (h0 : HasRec S0 (fun x => ⟨eraseExact (D.r0 E x), 1, false⟩)) (s : ℕ) :
    EntryConst (ClearGood D u v E s) (fun ω => exState D u v e1 e2 S0 E ω s) (fun ω => runPair D u v ω s)
      (fun ω => stReads F A_pass signOf D u v e1 e2 S0 E ω s) E := by
  suffices h : ∀ ω, ClearGood D u v E s ω →
      ∀ ω' ∈ histCyl ω (stReads F A_pass signOf D u v e1 e2 S0 E ω s),
        ClearGood D u v E s ω' ∧ SameEntry (exState D u v e1 e2 S0 E ω s) (exState D u v e1 e2 S0 E ω' s)
          (runPair D u v ω s) (runPair D u v ω' s) E ∧
        stReads F A_pass signOf D u v e1 e2 S0 E ω' s = stReads F A_pass signOf D u v e1 e2 S0 E ω s from
    ⟨fun ω => runPair_const ω hD s, fun ω hg ω' hω => (h ω hg ω' hω).1,
      fun ω hg ω' hω => (h ω hg ω' hω).2.1, fun ω hg ω' hω => (h ω hg ω' hω).2.2⟩
  induction s with
  | zero => exact fun ω _ ω' _ => ⟨fun s' h => absurd h (Nat.not_lt_zero _), ⟨rfl, fun _ => ⟨rfl, rfl⟩⟩, rfl⟩
  | succ s ih =>
    intro ω hg ω' hω
    have hg0 : ClearGood D u v E s ω := fun s' h => hg s' (h.trans (Nat.lt_succ_self s))
    by_cases hs : s < H.m
    swap
    · have e1' : stReads F A_pass signOf D u v e1 e2 S0 E ω (s + 1) =
          stReads F A_pass signOf D u v e1 e2 S0 E ω s := dite_eq_right hs
      have e2' : stReads F A_pass signOf D u v e1 e2 S0 E ω' (s + 1) =
          stReads F A_pass signOf D u v e1 e2 S0 E ω' s := dite_eq_right hs
      have e3 : exState D u v e1 e2 S0 E ω (s + 1) = exState D u v e1 e2 S0 E ω s := dite_eq_right hs
      have e4 : exState D u v e1 e2 S0 E ω' (s + 1) = exState D u v e1 e2 S0 E ω' s := dite_eq_right hs
      have e5 : runPair D u v ω (s + 1) = runPair D u v ω s := dite_eq_right hs
      have e6 : runPair D u v ω' (s + 1) = runPair D u v ω' s := dite_eq_right hs
      rw [e1'] at hω ⊢
      rw [e2', e3, e4, e5, e6]
      obtain ⟨h1, h2⟩ := ih ω hg0 ω' hω
      exact ⟨fun s' h => h1 s' (by have := s'.isLt; omega), h2⟩
    -- the stage
    set t : Fin H.m := ⟨s, hs⟩ with ht
    have r1 : stReads F A_pass signOf D u v e1 e2 S0 E ω (s + 1) = _ := dite_eq_left hs
    have r2 : stReads F A_pass signOf D u v e1 e2 S0 E ω' (s + 1) = _ := dite_eq_left hs
    rw [r1] at hω
    obtain ⟨hω1, hω2⟩ := histCyl_union hω
    obtain ⟨g1, g2, g3⟩ := ih ω hg0 ω' (histCyl_anti (sub_runHist F A_pass signOf t ω _ _ _ _) hω1)
    have c1 := runPair_const ω hD s
    have c2 := runPair_const ω' hD s
    have hst := exState_storedEq (e1 := e1) (e2 := e2) hD h0 ω t
    have hpre := sched_prestate_const (hD.sweep t) u v c1 c2 g2 hst le_rfl hω1
    have hrh := runHist_const (hD.sweep t) u v c1 c2 g2 hst hω1
    have hend : sweepEndM (sched F A_pass signOf t) ω' (sweepDec (D.sweep t) u v ω' (runPair D u v ω' s) E)
        (exState D u v e1 e2 S0 E ω' s) =
        sweepEndM (sched F A_pass signOf t) ω (sweepDec (D.sweep t) u v ω (runPair D u v ω s) E)
        (exState D u v e1 e2 S0 E ω s) := by
      exact sweepEndM_congr hpre.2.1
    obtain ⟨k1, k2⟩ := exMid_same (e1 := e1) hD t c1 c2 hpre.1 hend
    have p1 := runPair_succ D u v ω t
    have p2 := runPair_succ D u v ω' t
    have q1 := exState_succ D u v e1 e2 S0 E ω t
    have q2 := exState_succ D u v e1 e2 S0 E ω' t
    change runPair D u v ω (s + 1) = stagePair D u v ω t (runPair D u v ω s) at p1
    change runPair D u v ω' (s + 1) = stagePair D u v ω' t (runPair D u v ω' s) at p2
    change exState D u v e1 e2 S0 E ω (s + 1) = exStage D u v e1 e2 E ω t (runPair D u v ω s) _ at q1
    change exState D u v e1 e2 S0 E ω' (s + 1) = exStage D u v e1 e2 E ω' t (runPair D u v ω' s) _ at q2
    rw [r1, r2, p1, p2, q1, q2, g3, hrh]
    by_cases hc : s + 1 ≤ H.J_clear
    · rw [ite_eq_left hc] at hω2
      have hsig : ∀ x ∈ clearV D u v ω t (runPair D u v ω s) E ∪ clearF D u v ω t (runPair D u v ω s) E,
          (D.clear t).η ω x = (D.clear t).η ω' x := fun x hx => by
        rw [hη, hη]
        exact (trueSign_of_reads (mem_histCyl.1 hω2) hx).symm
      obtain ⟨m1, m2, m3, m4, m5⟩ := exStage_same (e1 := e1) (e2 := e2) hD hE t hc c1 c2 k1 k2
        (hg t (Nat.lt_succ_self s) hc) hsig
      refine ⟨fun s' h hc' => ?_, ⟨m1, m2⟩, ?_⟩
      · rcases Nat.lt_succ_iff_lt_or_eq.1 h with h | h
        · exact g1 s' h hc'
        · have : s' = t := Fin.ext h
          rw [this]; exact m3
      · rw [ite_eq_left hc, ite_eq_left hc, m4, m5]
    · refine ⟨fun s' h hc' => ?_, ⟨?_, ?_⟩, ?_⟩
      · rcases Nat.lt_succ_iff_lt_or_eq.1 h with h | h
        · exact g1 s' h hc'
        · exact absurd (h ▸ hc') hc
      · unfold exStage
        rw [ite_eq_right hc, ite_eq_right hc]; exact k1
      · rw [stagePair_noclear ω t hc, stagePair_noclear ω' t hc]; exact k2
      · rw [ite_eq_right hc, ite_eq_right hc]

end Conc

end

end Anderson3D.GapA.Sched
