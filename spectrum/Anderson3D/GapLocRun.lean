import Anderson3D.GapLocUnread
import Anderson3D.StageTransition

/-!
# Replay locality: clearing, commit, second reset, and the stored run over all stages

* `clearLayer`: decisions at clearing anchors (`ClearLoc.dec`: installed set and failed set) and the
  commit as one layer step.
* `midPair`, `stagePair`, `runPair`: cuts and stored records after the first reset, after a stage, and
  at every stage boundary, defined by recursion from the sample alone.
* `runPair_const`, `midPair_const`: **(R1)**.
* `stored_mid`, `stored_commit`: one stage of the exact run keeps the stored records.
* `midPair_unread`: **(R3)** over all stages.
-/

namespace Anderson3D.GapLoc

open scoped BigOperators
open Anderson3D Anderson3D.StageState Anderson3D.OrdinaryTile Anderson3D.GapA.Exec
open Anderson3D.SweepReset Anderson3D.StageTrans
open AndersonTools

noncomputable section

/-! ## 1. Resets and clearing as data -/

/-- Data of a stored reset. -/
structure ResetLoc (X : Type) where
  Nb : X → Finset X
  sub : X → (X → SRec) → Set ℝ → Finset ℝ
  val : X → (X → SRec) → ℝ → ℂ

/-- A stored reset reads only its neighbourhoods. -/
structure ResetLocOK {X : Type} (R : ResetLoc X) : Prop where
  self : ∀ x, x ∈ R.Nb x
  sub : ∀ x r r', (∀ y ∈ R.Nb x, r y = r' y) → R.sub x r = R.sub x r'
  val : ∀ x r r', (∀ y ∈ R.Nb x, r y = r' y) → R.val x r = R.val x r'

/-- The layer step of a stored reset after the pointwise map `f`. -/
abbrev ResetLoc.layer {X : Type} (R : ResetLoc X) (Ω : Type) (f : SRec → SRec) : LayerStep Ω X SRec :=
  resetLayer f R.Nb R.sub R.val

theorem ResetLocOK.reads {X : Type} {R : ResetLoc X} (hR : ResetLocOK R) (Ω : Type) (f : SRec → SRec) :
    StepReads (R.layer Ω f) := resetLayer_reads f hR.self hR.sub hR.val

theorem ResetLoc.unread {X : Type} [DecidableEq X] (R : ResetLoc X) {Ω : Type} (f : SRec → SRec)
    (u v : ℝ) (ω ω' : Ω) (C : X → Finset ℝ) (r : ℝ → X → SRec) (E : ℝ) :
    Unread (R.layer Ω f) u v ω ω' C r E := ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl⟩

/-- Data of the clearing decisions: cuts, decision (installed set, failed set), the anchors which can
reach a site, the true signs and the size of a terminal potential. -/
structure ClearLoc (Ω X : Type) where
  Nb : X → Finset X
  sub : X → Ω → (X → SRec) → Set ℝ → Finset ℝ
  dec : X → Ω → (X → SRec) → Set ℝ → ℝ → Finset X × Finset X
  nb' : X → Finset X
  η : Ω → X → Bool
  σ : ℝ

/-- Validity of the clearing data on the energy interval `(u, v)`. -/
structure ClearLocOK {Ω X : Type} (Q : ClearLoc Ω X) (u v : ℝ) : Prop where
  self : ∀ x, x ∈ Q.Nb x
  self' : ∀ x, x ∈ Q.nb' x
  sub : ∀ c ω r r', (∀ y ∈ Q.Nb c, r y = r' y) → Q.sub c ω r = Q.sub c ω r'
  dec : ∀ c ω r r', (∀ y ∈ Q.Nb c, r y = r' y) → Q.dec c ω r = Q.dec c ω r'
  /-- A decision concerns only sites which see its anchor. -/
  range : ∀ c ω r K e x, x ∈ (Q.dec c ω r K e).1 ∨ x ∈ (Q.dec c ω r K e).2 → c ∈ Q.nb' x
  /-- Signs outside the installed and failed sets were not read. -/
  unread : ∀ c ω ω' r (I : Finset ℝ) e, e ∈ Set.Ioo u v → e ∉ I → e ∉ Q.sub c ω r (cellOf I e) →
    (∀ x, x ∈ (Q.dec c ω r (cellOf I e) e).1 ∨ x ∈ (Q.dec c ω r (cellOf I e) e).2 → Q.η ω x = Q.η ω' x) →
    cellOf (Q.sub c ω r (cellOf I e)) e = cellOf (Q.sub c ω' r (cellOf I e)) e ∧
      Q.dec c ω r (cellOf I e) e = Q.dec c ω' r (cellOf I e) e

open Classical in
/-- Record of a site after the commit. -/
def commitRec (σ : ℝ) (b : Bool) (inV inF : Prop) (q : SRec) : SRec :=
  if inV then { q with site := { q.site with
    kind := .terminal, a := σ * Anderson3D.signVal b, pending := false } }
  else if inF then { q with site := { q.site with pending := true } }
  else q

/-- Clearing decisions and commit as a layer step. -/
def clearLayer {Ω X : Type} (Q : ClearLoc Ω X) : LayerStep Ω X SRec where
  D := Finset X × Finset X
  nb := Q.Nb
  sub := Q.sub
  dec := Q.dec
  nb' := Q.nb'
  out x ω r d := commitRec Q.σ (Q.η ω x) (∃ c ∈ Q.nb' x, x ∈ (d c).1) (∃ c ∈ Q.nb' x, x ∈ (d c).2) (r x)

theorem clearLayer_reads {Ω X : Type} {Q : ClearLoc Ω X} {u v : ℝ} (hQ : ClearLocOK Q u v) :
    StepReads (clearLayer Q) where
  self := hQ.self
  sub := hQ.sub
  dec := hQ.dec
  out x ω r r' d d' h h' := by
    have h1 : ∀ y ∈ Q.nb' x, r y = r' y := h
    have h2 : ∀ y ∈ Q.nb' x, d y = d' y := h'
    have e1 : (∃ c ∈ Q.nb' x, x ∈ (d c).1) = ∃ c ∈ Q.nb' x, x ∈ (d' c).1 :=
      propext (exists_congr fun c => and_congr_right fun hc => by rw [h2 c hc])
    have e2 : (∃ c ∈ Q.nb' x, x ∈ (d c).2) = ∃ c ∈ Q.nb' x, x ∈ (d' c).2 :=
      propext (exists_congr fun c => and_congr_right fun hc => by rw [h2 c hc])
    change commitRec Q.σ (Q.η ω x) (∃ c ∈ Q.nb' x, x ∈ (d c).1) (∃ c ∈ Q.nb' x, x ∈ (d c).2) (r x) =
      commitRec Q.σ (Q.η ω x) (∃ c ∈ Q.nb' x, x ∈ (d' c).1) (∃ c ∈ Q.nb' x, x ∈ (d' c).2) (r' x)
    rw [e1, e2, h1 x (hQ.self' x)]

lemma commitRec_fresh {σ : ℝ} {b : Bool} {V F : Prop} {q : SRec} (h : Fresh (commitRec σ b V F q)) :
    ¬ V ∧ ¬ F ∧ Fresh q := by
  classical
  unfold commitRec at h
  by_cases hV : V
  · rw [ite_eq_left hV] at h; exact absurd rfl h.1
  · rw [ite_eq_right hV] at h
    by_cases hF : F
    · rw [ite_eq_left hF] at h; exact Bool.noConfusion h.2
    · rw [ite_eq_right hF] at h; exact ⟨hV, hF, h⟩

section Clear

variable {Ω X : Type} [DecidableEq X]

omit [DecidableEq X] in
/-- An energy off the anchor's cuts is off the cuts added in its input cell. -/
lemma notMem_sub_of_ancCuts {L : LayerStep Ω X SRec} (hL : StepReads L) {ω : Ω} {C : X → Finset ℝ}
    {r : ℝ → X → SRec} (hC : NodeConst C r) {c : X} {E e : ℝ} (he : e ∉ ancCuts L ω C r c)
    (hs : Replay.sameCell ((L.nb c).biUnion C) E e) :
    e ∉ L.sub c ω (r E) (cellOf ((L.nb c).biUnion C) E) := by
  classical
  intro hm
  refine he (Finset.mem_union_right _ ?_)
  obtain ⟨e0, he0, h0⟩ := exists_cutRep ((L.nb c).biUnion C) E
  refine Finset.mem_biUnion.mpr ⟨e0, he0, Finset.mem_filter.mpr ⟨?_, sameCell_trans' (sameCell_symm' h0) hs⟩⟩
  rw [← cellOf_eq_of_sameCell h0, ← hL.sub c ω (r E) (r e0) fun y hy =>
    hC y E e0 (sameCell_biUnion.mp h0 y hy)]
  exact hm

/-- **Clearing does not see the signs of sites which are active and not pending after it.** -/
theorem clearLayer_unread {Q : ClearLoc Ω X} {u v : ℝ} (hQ : ClearLocOK Q u v) {ω ω' : Ω}
    {S : Finset X} (hη : ∀ x, x ∉ S → Q.η ω x = Q.η ω' x) {C : X → Finset ℝ} {r : ℝ → X → SRec}
    (hC : NodeConst C r) {E : ℝ} (hE : E ∈ Set.Ioo u v) (hcut : ∀ c, E ∉ ancCuts (clearLayer Q) ω C r c)
    (hS : ∀ x ∈ S, Fresh (stepRec (clearLayer Q) u v ω C r E x)) :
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
        Q.η ω x = Q.η ω' x := by
      intro x hx
      refine hη x fun hxS => ?_
      have hf := commitRec_fresh (hS x hxS)
      rcases hx with hx | hx
      · exact hf.1 ⟨c, hQ.range _ _ _ _ _ _ (Or.inl hx), hx⟩
      · exact hf.2.1 ⟨c, hQ.range _ _ _ _ _ _ (Or.inr hx), hx⟩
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
  by_cases hx : x ∈ S
  · have hf := commitRec_fresh (hS x hx)
    unfold commitRec
    rw [ite_eq_right hf.1, ite_eq_right hf.1]
  · rw [hη x hx]

end Clear

/-! ## 2. The run -/

variable {P : ScaleParams} {H : HorizonConfig P} {Ω : Type}

/-- Cuts and records of all sites. -/
abbrev Pr (H : HorizonConfig P) : Type := (Torus3D H.L → Finset ℝ) × (ℝ → Torus3D H.L → SRec)

/-- **Data of the stored run.** -/
structure RunLoc (sch : (s : Fin H.m) → SweepSchedule P H Ω s.val) where
  sweep : ∀ s, SweepLoc (sch s)
  reset1 : Fin H.m → ResetLoc (Torus3D H.L)
  clear : Fin H.m → ClearLoc Ω (Torus3D H.L)
  reset2 : Fin H.m → ResetLoc (Torus3D H.L)
  /-- initial cuts -/
  C0 : Finset ℝ
  /-- initial records -/
  r0 : ℝ → Torus3D H.L → SiteData

/-- Validity of the data of the stored run. -/
structure RunLocOK {sch : (s : Fin H.m) → SweepSchedule P H Ω s.val} (D : RunLoc sch) (u v : ℝ) :
    Prop where
  valid : ∀ s, SweepScheduleValid (sch s)
  sweep : ∀ s, SweepLocOK (D.sweep s)
  reset1 : ∀ s, ResetLocOK (D.reset1 s)
  clear : ∀ s, ClearLocOK (D.clear s) u v
  reset2 : ∀ s, ResetLocOK (D.reset2 s)
  init : ∀ x E E', Replay.sameCell D.C0 E E' → eraseExact (D.r0 E x) = eraseExact (D.r0 E' x)

variable {sch : (s : Fin H.m) → SweepSchedule P H Ω s.val} (D : RunLoc sch) (u v : ℝ) (ω : Ω)

/-- After the sweep and the first reset. -/
def midPair (s : Fin H.m) (p : Pr H) : Pr H :=
  stepPair ((D.reset1 s).layer Ω promote) u v ω (sweepPre (D.sweep s) u v ω p (sch s).order.length)

/-- After the clearing step. -/
def clearPair (s : Fin H.m) (p : Pr H) : Pr H := stepPair (clearLayer (D.clear s)) u v ω (midPair D u v ω s p)

/-- After stage `s`. -/
def stagePair (s : Fin H.m) (p : Pr H) : Pr H :=
  if s.val + 1 ≤ H.J_clear then stepPair ((D.reset2 s).layer Ω id) u v ω (clearPair D u v ω s p)
  else midPair D u v ω s p

/-- **Cuts and stored records at the boundary of stage `s`.** -/
def runPair : ℕ → Pr H
  | 0 => (fun _ => D.C0, fun E x => ⟨eraseExact (D.r0 E x), 1, false⟩)
  | s + 1 => if h : s < H.m then stagePair D u v ω ⟨s, h⟩ (runPair s) else runPair s

lemma runPair_succ (s : Fin H.m) : runPair D u v ω (s.val + 1) = stagePair D u v ω s (runPair D u v ω s.val) :=
  dite_eq_left s.isLt

variable {D u v}

/-! ### Constancy -/

theorem midPair_const (hD : RunLocOK D u v) (s : Fin H.m) {p : Pr H} (h : NodeConst p.1 p.2) :
    NodeConst (midPair D u v ω s p).1 (midPair D u v ω s p).2 :=
  nodeConst_step ((hD.reset1 s).reads Ω promote) (sweepPre_const (hD.sweep s) u v ω h _ le_rfl)

theorem clearPair_const (hD : RunLocOK D u v) (s : Fin H.m) {p : Pr H} (h : NodeConst p.1 p.2) :
    NodeConst (clearPair D u v ω s p).1 (clearPair D u v ω s p).2 :=
  nodeConst_step (clearLayer_reads (hD.clear s)) (midPair_const ω hD s h)

theorem stagePair_const (hD : RunLocOK D u v) (s : Fin H.m) {p : Pr H} (h : NodeConst p.1 p.2) :
    NodeConst (stagePair D u v ω s p).1 (stagePair D u v ω s p).2 := by
  unfold stagePair
  split_ifs
  · exact nodeConst_step ((hD.reset2 s).reads Ω id) (clearPair_const ω hD s h)
  · exact midPair_const ω hD s h

/-- **(R1)** at every stage boundary. -/
theorem runPair_const (hD : RunLocOK D u v) (s : ℕ) :
    NodeConst (runPair D u v ω s).1 (runPair D u v ω s).2 := by
  induction s with
  | zero =>
    intro x E E' h
    change SRec.mk (eraseExact (D.r0 E x)) 1 false = SRec.mk (eraseExact (D.r0 E' x)) 1 false
    rw [hD.init x E E' h]
  | succ s ih =>
    unfold runPair
    split_ifs with h
    · exact stagePair_const ω hD ⟨s, h⟩ ih
    · exact ih

/-! ### Unread flips -/

/-- `ω`, `ω'` differ only in flips of the sites in `S` which no sweep up to stage `s` reads as next
flips. -/
structure RunDiff (D : RunLoc sch) (s : ℕ) (S : Finset (Torus3D H.L)) (ω ω' : Ω) : Prop where
  seed : ∀ s' : Fin H.m, s'.val ≤ s → SeedDiff (sch s') S ω ω'
  sign : ∀ s' : Fin H.m, s'.val < s → ∀ x, x ∉ S → (D.clear s').η ω x = (D.clear s').η ω' x

/-- `E` is off the cuts of all clearing anchors before stage `s`. -/
def ClearOff (D : RunLoc sch) (u v : ℝ) (ω : Ω) (s : ℕ) (E : ℝ) : Prop :=
  ∀ s' : Fin H.m, s'.val < s → ∀ c, E ∉ ancCuts (clearLayer (D.clear s')) ω
    (midPair D u v ω s' (runPair D u v ω s'.val)).1 (midPair D u v ω s' (runPair D u v ω s'.val)).2 c

lemma promote_fresh {q : SRec} (h : Fresh (promote q)) : Fresh q := by
  unfold Fresh promote at h
  by_cases hc : q.guard = true ∧ q.site.kind ≠ .terminal
  · rw [ite_eq_left hc] at h; exact Bool.noConfusion h.2
  · rw [ite_eq_right hc] at h; exact h

lemma putR_fresh {q : SRec} {z : ℂ} (h : Fresh (putR q z)) : Fresh q := by
  unfold putR at h
  split_ifs at h
  · exact h
  · exact h

theorem midPair_fresh_back (hD : RunLocOK D u v) (s : Fin H.m) (p : Pr H) {E : ℝ} {x : Torus3D H.L}
    (h : Fresh ((midPair D u v ω s p).2 E x)) :
    Fresh ((sweepPre (D.sweep s) u v ω p (sch s).order.length).2 E x) ∧ Fresh (p.2 E x) := by
  have h1 : Fresh ((sweepPre (D.sweep s) u v ω p (sch s).order.length).2 E x) :=
    promote_fresh (putR_fresh h)
  exact ⟨h1, sweepPre_fresh_back (hD.sweep s) u v ω p E (Nat.zero_le _) le_rfl h1⟩

theorem midPair_unread_step (hD : RunLocOK D u v) {ω ω' : Ω} (s : Fin H.m)
    (hU : ∀ k, ((sch s).cfg k).U_phys ⊆ ((sch s).cfg k).Q_test) {S : Finset (Torus3D H.L)}
    (hdiff : SeedDiff (sch s) S ω ω') {p p' : Pr H} (h0 : NodeConst p.1 p.2) (h0' : NodeConst p'.1 p'.2)
    {E : ℝ} (hini : ∀ x, SameAt p.1 p'.1 p.2 p'.2 E x)
    (hS : ∀ x ∈ S, Fresh ((midPair D u v ω s p).2 E x)) (x : Torus3D H.L) :
    SameAt (midPair D u v ω s p).1 (midPair D u v ω' s p').1 (midPair D u v ω s p).2
      (midPair D u v ω' s p').2 E x :=
  sameAt_step ((hD.reset1 s).reads Ω promote) (sweepPre_const (hD.sweep s) u v ω h0 _ le_rfl)
    (sweepPre_const (hD.sweep s) u v ω' h0' _ le_rfl)
    (sweepPre_unread_flips (hD.sweep s) u v hU hdiff h0 h0' hini _ le_rfl fun x hx =>
      (midPair_fresh_back ω hD s p (hS x hx)).1)
    ((D.reset1 s).unread promote u v ω ω' _ _ E) x

/-- **(R3) at every stage boundary.** -/
theorem runPair_unread (hD : RunLocOK D u v) {ω ω' : Ω}
    (hU : ∀ s k, ((sch s).cfg k).U_phys ⊆ ((sch s).cfg k).Q_test) {S : Finset (Torus3D H.L)} {E : ℝ}
    (hE : E ∈ Set.Ioo u v) (s : ℕ) (hs : s ≤ H.m)
    (hseed : ∀ s' : Fin H.m, s'.val < s → SeedDiff (sch s') S ω ω')
    (hsign : ∀ s' : Fin H.m, s'.val < s → ∀ x, x ∉ S → (D.clear s').η ω x = (D.clear s').η ω' x)
    (hcut : ClearOff D u v ω s E) (hS : ∀ x ∈ S, Fresh ((runPair D u v ω s).2 E x)) (x : Torus3D H.L) :
    SameAt (runPair D u v ω s).1 (runPair D u v ω' s).1 (runPair D u v ω s).2 (runPair D u v ω' s).2 E x := by
  induction s generalizing x with
  | zero => exact ⟨rfl, rfl⟩
  | succ s ih =>
    have h1 := runPair_succ D u v ω ⟨s, hs⟩
    have h2 := runPair_succ D u v ω' ⟨s, hs⟩
    dsimp only at h1 h2
    rw [h1] at hS ⊢
    rw [h2]
    have c1 := runPair_const ω hD s
    have c2 := runPair_const ω' hD s
    have ih' := ih (by omega) (fun s' h' => hseed s' (by omega)) (fun s' h' => hsign s' (by omega))
      fun s' h' => hcut s' (by omega)
    have hcl := hcut ⟨s, hs⟩ (Nat.lt_succ_self s)
    dsimp only at hcl
    clear h1 h2 hcut
    generalize runPair D u v ω s = p at *
    generalize runPair D u v ω' s = p' at *
    unfold stagePair at hS ⊢
    dsimp only at hS ⊢
    by_cases hc : s + 1 ≤ H.J_clear
    · simp only [ite_eq_left hc] at hS ⊢
      have hS2 : ∀ x ∈ S, Fresh ((clearPair D u v ω ⟨s, hs⟩ p).2 E x) := fun x hx => putR_fresh (hS x hx)
      have hS1 : ∀ x ∈ S, Fresh ((midPair D u v ω ⟨s, hs⟩ p).2 E x) := fun x hx =>
        (commitRec_fresh (hS2 x hx)).2.2
      have hini := ih' fun x hx => (midPair_fresh_back ω hD ⟨s, hs⟩ p (hS1 x hx)).2
      have I1 := midPair_unread_step hD ⟨s, hs⟩ (hU _) (hseed _ (Nat.lt_succ_self s)) c1 c2 hini hS1
      have I2 : ∀ x, SameAt (clearPair D u v ω ⟨s, hs⟩ p).1 (clearPair D u v ω' ⟨s, hs⟩ p').1
          (clearPair D u v ω ⟨s, hs⟩ p).2 (clearPair D u v ω' ⟨s, hs⟩ p').2 E x :=
        sameAt_step (clearLayer_reads (hD.clear _)) (midPair_const ω hD _ c1) (midPair_const ω' hD _ c2) I1
          (clearLayer_unread (hD.clear _) (hsign _ (Nat.lt_succ_self s)) (midPair_const ω hD _ c1) hE hcl hS2)
      exact sameAt_step ((hD.reset2 _).reads Ω id) (clearPair_const ω hD _ c1) (clearPair_const ω' hD _ c2)
        I2 ((D.reset2 _).unread id u v ω ω' _ _ E) x
    · simp only [ite_eq_right hc] at hS ⊢
      have hini := ih' fun x hx => (midPair_fresh_back ω hD ⟨s, hs⟩ p (hS x hx)).2
      exact midPair_unread_step hD ⟨s, hs⟩ (hU _) (hseed _ (Nat.lt_succ_self s)) c1 c2 hini hS x

/-- **(R3) after the first reset of stage `s`.** -/
theorem midPair_unread (hD : RunLocOK D u v) {ω ω' : Ω}
    (hU : ∀ s k, ((sch s).cfg k).U_phys ⊆ ((sch s).cfg k).Q_test) {S : Finset (Torus3D H.L)} {E : ℝ}
    (hE : E ∈ Set.Ioo u v) (s : Fin H.m) (hd : RunDiff D s.val S ω ω') (hcut : ClearOff D u v ω s.val E)
    (hS : ∀ x ∈ S, Fresh ((midPair D u v ω s (runPair D u v ω s.val)).2 E x)) (x : Torus3D H.L) :
    SameAt (midPair D u v ω s (runPair D u v ω s.val)).1 (midPair D u v ω' s (runPair D u v ω' s.val)).1
      (midPair D u v ω s (runPair D u v ω s.val)).2 (midPair D u v ω' s (runPair D u v ω' s.val)).2 E x :=
  midPair_unread_step hD s (hU s) (hd.seed s le_rfl) (runPair_const ω hD s.val) (runPair_const ω' hD s.val)
    (runPair_unread hD hU hE s.val s.isLt.le (fun s' h => hd.seed s' h.le) hd.sign hcut fun x hx =>
      (midPair_fresh_back ω hD s _ (hS x hx)).2) hS x

/-! ### The exact run -/

/-- Mass one and no guard flag. -/
def Clean (r : Torus3D H.L → SRec) : Prop := ∀ x, (r x).mass = 1 ∧ (r x).guard = false

lemma midPair_clean (s : Fin H.m) (p : Pr H) (E : ℝ) : Clean (H := H) ((midPair D u v ω s p).2 E) := by
  intro x
  change (putR (promote _) _).mass = 1 ∧ (putR (promote _) _).guard = false
  unfold putR
  split_ifs <;> exact ⟨rfl, rfl⟩

lemma stagePair_clean (s : Fin H.m) (p : Pr H) (E : ℝ) : Clean (H := H) ((stagePair D u v ω s p).2 E) := by
  unfold stagePair
  split_ifs
  · intro x
    have h := midPair_clean (D := D) (u := u) (v := v) ω s p E x
    have h1 : ((clearPair D u v ω s p).2 E x).mass = 1 ∧ ((clearPair D u v ω s p).2 E x).guard = false := by
      change (commitRec _ _ _ _ ((midPair D u v ω s p).2 E x)).mass = 1 ∧
        (commitRec _ _ _ _ ((midPair D u v ω s p).2 E x)).guard = false
      unfold commitRec
      split_ifs <;> exact h
    change (putR (id ((clearPair D u v ω s p).2 E x)) _).mass = 1 ∧
      (putR (id ((clearPair D u v ω s p).2 E x)) _).guard = false
    unfold putR
    split_ifs <;> exact h1
  · exact midPair_clean ω s p E

lemma runPair_clean (s : ℕ) (E : ℝ) : Clean (H := H) ((runPair D u v ω s).2 E) := by
  induction s with
  | zero => exact fun _ => ⟨rfl, rfl⟩
  | succ s ih =>
    unfold runPair
    split_ifs
    · exact stagePair_clean ω _ _ E
    · exact ih

/-- The exact state `st` has the stored records `r`. -/
def HasRec (st : GlobalStageState H.L) (r : Torus3D H.L → SRec) : Prop :=
  ∀ i, eraseExact (st.site i) = eraseExact (r i).site

/-- Stored values written by the first reset. -/
def mid1Val (D : RunLoc sch) (u v : ℝ) (ω : Ω) (s : Fin H.m) (p : Pr H) (E : ℝ) (i : Torus3D H.L) : ℂ :=
  let q := sweepPre (D.sweep s) u v ω p (sch s).order.length
  ancDec ((D.reset1 s).layer Ω promote) u v ω q.1 q.2 E i

/-- **Sweep and first reset of the exact run keep the stored records**: the sweep follows the decisions
`sweepDec`, and the stored vector of the reset is `mid1Val`. -/
theorem stored_mid (hD : RunLocOK D u v) (s : Fin H.m) (p : Pr H) (E : ℝ) (hp : Clean (H := H) (p.2 E))
    {st : GlobalStageState H.L} (h : HasRec st (p.2 E)) (rE rS : _ → ℂ)
    (hrS : ∀ i, rS i = mid1Val D u v ω s p E i.1) :
    HasRec (updateActiveR (sweepEndM (sch s) ω (sweepDec (D.sweep s) u v ω p E) st) rE rS)
      ((midPair D u v ω s p).2 E) := by
  have h0 : StoredEq (sch s) (SweepAccM.init (sch s).nT st) (p.2 E) :=
    ⟨h, fun i _ => (hp i).1.symm, fun i =>
      ⟨fun h' => Bool.noConfusion ((hp i).2.symm.trans h'), fun h' => absurd h' (Finset.notMem_empty i)⟩⟩
  have h1 := storedEq_prefix (hD.valid s).order_nodup (hD.sweep s) u v ω p E st h0 _ le_rfl
  have h2 := sweepEndM_stored ω _ st h1
  exact updateActiveR_stored _ rE rS h2 (mid1Val D u v ω s p E) hrS

/-- Installed and failed sets of the clearing step at the energy `E`. -/
def clearV (D : RunLoc sch) (u v : ℝ) (ω : Ω) (s : Fin H.m) (p : Pr H) (E : ℝ) : Finset (Torus3D H.L) :=
  Finset.univ.biUnion fun c => (ancDec (clearLayer (D.clear s)) u v ω (midPair D u v ω s p).1
    (midPair D u v ω s p).2 E c).1

def clearF (D : RunLoc sch) (u v : ℝ) (ω : Ω) (s : Fin H.m) (p : Pr H) (E : ℝ) : Finset (Torus3D H.L) :=
  Finset.univ.biUnion fun c => (ancDec (clearLayer (D.clear s)) u v ω (midPair D u v ω s p).1
    (midPair D u v ω s p).2 E c).2

/-- Stored values written by the second reset. -/
def mid2Val (D : RunLoc sch) (u v : ℝ) (ω : Ω) (s : Fin H.m) (p : Pr H) (E : ℝ) (i : Torus3D H.L) : ℂ :=
  ancDec ((D.reset2 s).layer Ω id) u v ω (clearPair D u v ω s p).1 (clearPair D u v ω s p).2 E i

/-- **Commit and second reset of the exact run keep the stored records.** -/
theorem stored_commit (hD : RunLocOK D u v) (s : Fin H.m) (hs : s.val + 1 ≤ H.J_clear) (p : Pr H) (E : ℝ)
    {st : GlobalStageState H.L} (h : HasRec st ((midPair D u v ω s p).2 E)) (rE rS : _ → ℂ)
    (hrS : ∀ i, rS i = mid2Val D u v ω s p E i.1) :
    HasRec (updateActiveR (applySimultaneousCommit st (D.clear s).σ ((D.clear s).η ω) (clearV D u v ω s p E)
      (clearF D u v ω s p E)) rE rS) ((stagePair D u v ω s p).2 E) := by
  classical
  have h1 : HasRec (applySimultaneousCommit st (D.clear s).σ ((D.clear s).η ω) (clearV D u v ω s p E)
      (clearF D u v ω s p E)) ((clearPair D u v ω s p).2 E) := by
    intro x
    set d := ancDec (clearLayer (D.clear s)) u v ω (midPair D u v ω s p).1 (midPair D u v ω s p).2 E with hd
    have hr : ∀ c, x ∈ (d c).1 ∨ x ∈ (d c).2 → c ∈ (D.clear s).nb' x := fun c hc =>
      (hD.clear s).range _ _ _ _ _ x hc
    have e1 : x ∈ clearV D u v ω s p E ↔ ∃ c ∈ (D.clear s).nb' x, x ∈ (d c).1 := by
      unfold clearV
      rw [Finset.mem_biUnion]
      exact ⟨fun ⟨c, _, hc⟩ => ⟨c, hr c (Or.inl hc), hc⟩, fun ⟨c, _, hc⟩ => ⟨c, Finset.mem_univ _, hc⟩⟩
    have e2 : x ∈ clearF D u v ω s p E ↔ ∃ c ∈ (D.clear s).nb' x, x ∈ (d c).2 := by
      unfold clearF
      rw [Finset.mem_biUnion]
      exact ⟨fun ⟨c, _, hc⟩ => ⟨c, hr c (Or.inr hc), hc⟩, fun ⟨c, _, hc⟩ => ⟨c, Finset.mem_univ _, hc⟩⟩
    obtain ⟨g1, g2, g3, g4, g5, g6⟩ := eraseExact_eq_iff.mp (h x)
    change _ = eraseExact (commitRec (D.clear s).σ ((D.clear s).η ω x) (∃ c ∈ (D.clear s).nb' x, x ∈ (d c).1)
      (∃ c ∈ (D.clear s).nb' x, x ∈ (d c).2) ((midPair D u v ω s p).2 E x)).site
    unfold commitRec applySimultaneousCommit
    dsimp only
    by_cases hV : x ∈ clearV D u v ω s p E
    · rw [ite_eq_left hV, ite_eq_left (e1.mp hV)]
      exact eraseExact_eq_iff.mpr ⟨rfl, rfl, g3, g4, rfl, g6⟩
    · rw [ite_eq_right hV, ite_eq_right fun h' => hV (e1.mpr h')]
      by_cases hF : x ∈ clearF D u v ω s p E
      · rw [ite_eq_left hF, ite_eq_left (e2.mp hF)]
        exact eraseExact_eq_iff.mpr ⟨g1, g2, g3, g4, rfl, g6⟩
      · rw [ite_eq_right hF, ite_eq_right fun h' => hF (e2.mpr h')]
        exact h x
  have h2 := updateActiveR_stored _ rE rS h1 (mid2Val D u v ω s p E) hrS
  unfold stagePair
  rw [ite_eq_left hs]
  exact h2

/-- At a stage without clearing the boundary records are those after the first reset. -/
lemma stagePair_noclear (s : Fin H.m) (hs : ¬ s.val + 1 ≤ H.J_clear) (p : Pr H) :
    stagePair D u v ω s p = midPair D u v ω s p := ite_eq_right hs

end

end Anderson3D.GapLoc
