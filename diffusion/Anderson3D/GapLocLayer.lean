import Anderson3D.MidRep
import Anderson3D.ReplayDAG

/-!
# Replay locality: layered runs with per-node cuts

For an arbitrary step function with explicit locality hypotheses.

A layer assigns to every site `x` a cut set `C ω x` and to every energy `E` a record `r ω E x`.  A
`LayerStep` computes the next layer in two moves.  An *anchor* `c` collects the cuts of its
neighbourhood `nb c`, adds inside every cell of them the cuts `sub c` computed from the records in
that cell, and takes a decision `dec c` at a representative energy of the refined cell.  A site `x`
then collects the cuts of the anchors in `nb' x` and writes its new record from the old records and
the decisions there.  The representative (`repOf`) is a function of the cell alone.

* `StepReads`, `StepSample`: which records and sample coordinates a step reads.
* `nodeConst_step`: records are constant on the cells of their own node.
* `nodeLoc_step`: cuts and records of a node depend only on the coordinates in its domain.
* `sameAt_step`: changing coordinates which were not read at the energy `E` keeps the cell of `E` and
  the records in it.
* `cellCount_stepCuts_le`: cut-count recurrence.
* `layerRun` and the corresponding statements for all layers.
-/

namespace Anderson3D.GapLoc

open scoped BigOperators
open AndersonTools

noncomputable section

/-! ## 1. Cells and representatives -/

/-- The cell of `E` for the cut set `S`. -/
def cellOf (S : Finset ℝ) (E : ℝ) : Set ℝ := {e | Replay.sameCell S E e}

lemma sameCell_refl' (S : Finset ℝ) (E : ℝ) : Replay.sameCell S E E := fun _ _ => Iff.rfl

lemma sameCell_symm' {S : Finset ℝ} {E e : ℝ} (h : Replay.sameCell S E e) : Replay.sameCell S e E :=
  fun c hc => (h c hc).symm

lemma sameCell_trans' {S : Finset ℝ} {E e f : ℝ} (h : Replay.sameCell S E e)
    (h' : Replay.sameCell S e f) : Replay.sameCell S E f := fun c hc => (h c hc).trans (h' c hc)

lemma sameCell_sub {S S' : Finset ℝ} (hS : S ⊆ S') {E e : ℝ} (h : Replay.sameCell S' E e) :
    Replay.sameCell S E e := fun c hc => h c (hS hc)

lemma cellOf_eq_of_sameCell {S : Finset ℝ} {E e : ℝ} (h : Replay.sameCell S E e) :
    cellOf S E = cellOf S e := by
  ext f; exact ⟨fun hf => sameCell_trans' (sameCell_symm' h) hf, fun hf => sameCell_trans' h hf⟩

lemma sameCell_biUnion {ι : Type*} {A : Finset ι} {C : ι → Finset ℝ} {E e : ℝ} :
    Replay.sameCell (A.biUnion C) E e ↔ ∀ i ∈ A, Replay.sameCell (C i) E e := by
  constructor
  · exact fun h i hi c hc => h c (Finset.mem_biUnion.mpr ⟨i, hi, hc⟩)
  · intro h c hc
    obtain ⟨i, hi, hc⟩ := Finset.mem_biUnion.mp hc
    exact h i hi c hc

lemma sameCell_union {S S' : Finset ℝ} {E e : ℝ} :
    Replay.sameCell (S ∪ S') E e ↔ Replay.sameCell S E e ∧ Replay.sameCell S' E e := by
  constructor
  · exact fun h => ⟨fun c hc => h c (Finset.mem_union_left _ hc),
      fun c hc => h c (Finset.mem_union_right _ hc)⟩
  · rintro ⟨h, h'⟩ c hc
    exact (Finset.mem_union.mp hc).elim (h c) (h' c)

/-- One point in every cell of `S`. -/
def cutReps (S : Finset ℝ) : Finset ℝ := insert (if h : S.Nonempty then S.max' h + 1 else 0) S

lemma cutReps_card_le (S : Finset ℝ) : (cutReps S).card ≤ S.card + 1 := Finset.card_insert_le _ _

lemma exists_cutRep (S : Finset ℝ) (E : ℝ) : ∃ e ∈ cutReps S, Replay.sameCell S E e := by
  by_cases h : (S.filter fun c => E ≤ c).Nonempty
  · refine ⟨(S.filter fun c => E ≤ c).min' h, Finset.mem_insert_of_mem ?_, fun c hc => ?_⟩
    · exact (Finset.mem_filter.mp (Finset.min'_mem _ h)).1
    · have hm := Finset.mem_filter.mp (Finset.min'_mem _ h)
      constructor
      · exact fun hcE => lt_of_lt_of_le hcE hm.2
      · intro hcm
        by_contra hn
        exact absurd (Finset.min'_le _ c (Finset.mem_filter.mpr ⟨hc, not_lt.mp hn⟩)) (not_le.mpr hcm)
  · have hall : ∀ c ∈ S, c < E := fun c hc => by
      by_contra hn; exact h ⟨c, Finset.mem_filter.mpr ⟨hc, not_lt.mp hn⟩⟩
    refine ⟨_, Finset.mem_insert_self _ _, fun c hc => ⟨fun _ => ?_, fun _ => hall c hc⟩⟩
    rw [dite_eq_left ⟨c, hc⟩]
    linarith [Finset.le_max' S c hc]

/-- Representative energy of a cell: a point of the cell in `(u, v)` which is not its right end. -/
def repOf (u v : ℝ) (K : Set ℝ) : ℝ :=
  MidRep.midRep u v K

lemma cellOf_ordConnected (S : Finset ℝ) (E : ℝ) : (cellOf S E).OrdConnected :=
  ⟨fun _ hx _ hy _ hz c hc => ⟨fun h => ((hx c hc).1 h).trans_le hz.1, fun h => (hy c hc).2 (h.trans_le hz.2)⟩⟩

lemma exists_gt_sameCell {S : Finset ℝ} {E : ℝ} (hE : E ∉ S) :
    ∃ e, E < e ∧ Replay.sameCell S E e := by
  by_cases h : (S.filter fun c => E < c).Nonempty
  · refine ⟨(S.filter fun c => E < c).min' h, (Finset.mem_filter.mp (Finset.min'_mem _ h)).2, ?_⟩
    intro c hc
    have hm := (Finset.mem_filter.mp (Finset.min'_mem _ h)).2
    refine ⟨fun hcE => hcE.trans hm, fun hcm => ?_⟩
    by_contra hn
    rcases (not_lt.mp hn).eq_or_lt with h' | h'
    · exact hE (h' ▸ hc)
    · exact absurd (Finset.min'_le _ c (Finset.mem_filter.mpr ⟨hc, h'⟩)) (not_le.mpr hcm)
  · refine ⟨E + 1, by linarith, fun c hc => ⟨fun h' => by linarith, fun _ => ?_⟩⟩
    by_contra hn
    rcases (not_lt.mp hn).eq_or_lt with h' | h'
    · exact hE (h' ▸ hc)
    · exact h ⟨c, Finset.mem_filter.mpr ⟨hc, h'⟩⟩

/-- For a non-cut energy in `(u, v)` the representative lies in the cell, in `(u, v)`, off the cuts. -/
theorem repOf_spec {u v : ℝ} {S : Finset ℝ} {E : ℝ} (hE : E ∈ Set.Ioo u v) (hS : E ∉ S) :
    Replay.sameCell S E (repOf u v (cellOf S E)) ∧ repOf u v (cellOf S E) ∈ Set.Ioo u v ∧
      repOf u v (cellOf S E) ∉ S := by
  have hex : ∃ e, e ∈ cellOf S E ∧ (∃ e' ∈ cellOf S E, e < e') ∧ e ∈ Set.Ioo u v := by
    obtain ⟨e, he, hs⟩ := exists_gt_sameCell hS
    exact ⟨E, sameCell_refl' S E, ⟨e, hs, he⟩, hE⟩
  have h := MidRep.midRep_spec (cellOf_ordConnected S E) hex
  refine ⟨h.1, h.2.2, fun hm => ?_⟩
  obtain ⟨e', he', hlt⟩ := h.2.1
  have h1 := (sameCell_trans' (sameCell_symm' h.1) he') _ hm
  exact lt_irrefl _ (h1.mpr hlt)

/-! ## 2. One layer -/

/-- One step of a layered run on the sites `X` with records `R` and sample space `Ω`. -/
structure LayerStep (Ω X R : Type) where
  /-- decisions taken at anchors -/
  D : Type
  /-- records read by an anchor -/
  nb : X → Finset X
  /-- cuts added by an anchor inside an input cell, from the records there and the cell -/
  sub : X → Ω → (X → R) → Set ℝ → Finset ℝ
  /-- decision of an anchor from the records, the input cell and the representative energy of the
  refined cell -/
  dec : X → Ω → (X → R) → Set ℝ → ℝ → D
  /-- anchors (and records) read by a site -/
  nb' : X → Finset X
  /-- new record of a site -/
  out : X → Ω → (X → R) → (X → D) → R

section Step

variable {Ω X R : Type} (L : LayerStep Ω X R) (u v : ℝ)

open Classical in
/-- Cuts of the anchor `c`. -/
def ancCuts (ω : Ω) (C : X → Finset ℝ) (r : ℝ → X → R) (c : X) : Finset ℝ :=
  (L.nb c).biUnion C ∪ (cutReps ((L.nb c).biUnion C)).biUnion fun e =>
    (L.sub c ω (r e) (cellOf ((L.nb c).biUnion C) e)).filter
      (Replay.sameCell ((L.nb c).biUnion C) e)

/-- Representative energy used by the anchor `c` at the energy `E`. -/
def ancRep (ω : Ω) (C : X → Finset ℝ) (r : ℝ → X → R) (E : ℝ) (c : X) : ℝ :=
  repOf u v (cellOf (ancCuts L ω C r c) E)

/-- Decision of the anchor `c` at the energy `E`. -/
def ancDec (ω : Ω) (C : X → Finset ℝ) (r : ℝ → X → R) (E : ℝ) (c : X) : L.D :=
  L.dec c ω (r E) (cellOf ((L.nb c).biUnion C) E) (ancRep L u v ω C r E c)

/-- Cuts of the next layer. -/
def stepCuts (ω : Ω) (C : X → Finset ℝ) (r : ℝ → X → R) (x : X) : Finset ℝ :=
  (L.nb' x).biUnion (ancCuts L ω C r)

/-- Records of the next layer. -/
def stepRec (ω : Ω) (C : X → Finset ℝ) (r : ℝ → X → R) (E : ℝ) (x : X) : R :=
  L.out x ω (r E) (ancDec L u v ω C r E)

/-- Records are constant on the cells of their node. -/
def NodeConst (C : X → Finset ℝ) (r : ℝ → X → R) : Prop :=
  ∀ x E E', Replay.sameCell (C x) E E' → r E x = r E' x

/-- The step reads only the records in the stated neighbourhoods (for a fixed sample). -/
structure StepReads : Prop where
  self : ∀ c, c ∈ L.nb c
  sub : ∀ c ω r r', (∀ y ∈ L.nb c, r y = r' y) → L.sub c ω r = L.sub c ω r'
  dec : ∀ c ω r r', (∀ y ∈ L.nb c, r y = r' y) → L.dec c ω r = L.dec c ω r'
  out : ∀ x ω r r' d d', (∀ y ∈ L.nb' x, r y = r' y) → (∀ y ∈ L.nb' x, d y = d' y) →
    L.out x ω r d = L.out x ω r' d'

variable {L u v}

/-- The cell of `E` for the anchor is cut out by the input cuts and the cuts added at `E`. -/
theorem sameCell_ancCuts (hL : StepReads L) {ω : Ω} {C : X → Finset ℝ} {r : ℝ → X → R}
    (hC : NodeConst C r) (c : X) (E e : ℝ) :
    Replay.sameCell (ancCuts L ω C r c) E e ↔
      Replay.sameCell ((L.nb c).biUnion C) E e ∧ 
        Replay.sameCell (L.sub c ω (r E) (cellOf ((L.nb c).biUnion C) E)) E e := by
  classical
  set I := (L.nb c).biUnion C with hI
  have hsubE : ∀ f, Replay.sameCell I E f → L.sub c ω (r f) (cellOf I f) =
      L.sub c ω (r E) (cellOf I E) := fun f hf => by
    rw [cellOf_eq_of_sameCell hf]
    exact congrFun (hL.sub c ω _ _ fun y hy => (hC y E f (sameCell_biUnion.mp hf y hy)).symm) _
  -- cells are intervals: a cut point which separates two points of a cell lies in the cell
  have hconv : ∀ {a b f : ℝ}, Replay.sameCell I E a → Replay.sameCell I E b → a ≤ f → f < b →
      Replay.sameCell I E f := by
    intro a b f ha hb haf hfb k hk
    exact ⟨fun h => lt_of_lt_of_le ((ha k hk).mp h) haf, fun h => (hb k hk).mpr (h.trans hfb)⟩
  unfold ancCuts
  rw [sameCell_union, ← hI, sameCell_biUnion (A := cutReps I)]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun k hk => ?_⟩
    obtain ⟨e0, he0, hs0⟩ := exists_cutRep I E
    have h3 := h2 e0 he0
    rw [hsubE e0 hs0] at h3
    by_cases hkc : Replay.sameCell I E k
    · exact h3 k (Finset.mem_filter.mpr ⟨hk, sameCell_trans' (sameCell_symm' hs0) hkc⟩)
    · constructor
      · intro hkE; by_contra hn
        exact hkc (hconv h1 (sameCell_refl' I E) (not_lt.mp hn) hkE)
      · intro hke; by_contra hn
        exact hkc (hconv (sameCell_refl' I E) h1 (not_lt.mp hn) hke)
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun e0 _ k hk => ?_⟩
    obtain ⟨hk, hkc⟩ := Finset.mem_filter.mp hk
    by_cases hs0 : Replay.sameCell I E e0
    · rw [hsubE e0 hs0] at hk; exact h2 k hk
    · have hkc' : ¬ Replay.sameCell I E k := fun h => hs0 (sameCell_trans' h (sameCell_symm' hkc))
      constructor
      · intro hkE; by_contra hn
        exact hkc' (hconv h1 (sameCell_refl' I E) (not_lt.mp hn) hkE)
      · intro hke; by_contra hn
        exact hkc' (hconv (sameCell_refl' I E) h1 (not_lt.mp hn) hke)

lemma sub_ancCuts (ω : Ω) (C : X → Finset ℝ) (r : ℝ → X → R) (c : X) :
    (L.nb c).biUnion C ⊆ ancCuts L ω C r c := Finset.subset_union_left

lemma input_sub_stepCuts (hL : StepReads L) (ω : Ω) (C : X → Finset ℝ) (r : ℝ → X → R) {x y : X}
    (hy : y ∈ L.nb' x) : C y ⊆ stepCuts L ω C r x := fun _ hk =>
  Finset.mem_biUnion.mpr ⟨y, hy, sub_ancCuts ω C r y (Finset.mem_biUnion.mpr ⟨y, hL.self y, hk⟩)⟩

/-- Decisions are constant on the cells of the anchor. -/
theorem ancDec_const (hL : StepReads L) {ω : Ω} {C : X → Finset ℝ} {r : ℝ → X → R}
    (hC : NodeConst C r) {c : X} {E E' : ℝ} (h : Replay.sameCell (ancCuts L ω C r c) E E') :
    ancDec L u v ω C r E c = ancDec L u v ω C r E' c := by
  unfold ancDec ancRep
  rw [cellOf_eq_of_sameCell h, cellOf_eq_of_sameCell (sameCell_sub (sub_ancCuts ω C r c) h), hL.dec c ω (r E) (r E') fun y hy =>
    hC y E E' (sameCell_biUnion.mp (sameCell_sub (sub_ancCuts ω C r c) h) y hy)]

/-- **(R1), one step.** -/
theorem nodeConst_step (hL : StepReads L) {ω : Ω} {C : X → Finset ℝ} {r : ℝ → X → R}
    (hC : NodeConst C r) : NodeConst (stepCuts L ω C r) (stepRec L u v ω C r) := by
  intro x E E' h
  refine hL.out x ω _ _ _ _ (fun y hy => hC y E E' (sameCell_sub (input_sub_stepCuts hL ω C r hy) h))
    fun y hy => ancDec_const hL hC (sameCell_biUnion.mp h y hy)

/-- The representative energy of a decision lies in the cell, in `(u, v)`, off the anchor's cuts. -/
theorem ancRep_spec {ω : Ω} {C : X → Finset ℝ} {r : ℝ → X → R} {c : X} {E : ℝ}
    (hE : E ∈ Set.Ioo u v) (hc : E ∉ ancCuts L ω C r c) :
    Replay.sameCell (ancCuts L ω C r c) E (ancRep L u v ω C r E c) ∧
      ancRep L u v ω C r E c ∈ Set.Ioo u v ∧ ancRep L u v ω C r E c ∉ ancCuts L ω C r c :=
  repOf_spec hE hc

/-! ### Unread coordinates -/

/-- The cell of `E` at the node of `x` and the record of `x` at `E` agree for two layers. -/
def SameAt (C C' : X → Finset ℝ) (r r' : ℝ → X → R) (E : ℝ) (x : X) : Prop :=
  cellOf (C x) E = cellOf (C' x) E ∧ r E x = r' E x

lemma cellOf_biUnion {ι : Type*} (A : Finset ι) (C : ι → Finset ℝ) (E : ℝ) :
    cellOf (A.biUnion C) E = {e | ∀ i ∈ A, e ∈ cellOf (C i) E} := by
  ext e; exact sameCell_biUnion

/-- What the step must satisfy at the energy `E` for two samples: with the records of `ω`, the cell of
`E` for the added cuts, the decisions taken and the records written are the same. -/
structure Unread (L : LayerStep Ω X R) (u v : ℝ) (ω ω' : Ω) (C : X → Finset ℝ) (r : ℝ → X → R)
    (E : ℝ) : Prop where
  sub : ∀ c, cellOf (L.sub c ω (r E) (cellOf ((L.nb c).biUnion C) E)) E =
    cellOf (L.sub c ω' (r E) (cellOf ((L.nb c).biUnion C) E)) E
  dec : ∀ c, L.dec c ω (r E) (cellOf ((L.nb c).biUnion C) E) (ancRep L u v ω C r E c) =
    L.dec c ω' (r E) (cellOf ((L.nb c).biUnion C) E) (ancRep L u v ω C r E c)
  out : ∀ x, L.out x ω (r E) (ancDec L u v ω C r E) = L.out x ω' (r E) (ancDec L u v ω C r E)

/-- **(R3), one step.**  The cell of `E` and the records at `E` agree after the step. -/
theorem sameAt_step (hL : StepReads L) {ω ω' : Ω} {C C' : X → Finset ℝ} {r r' : ℝ → X → R}
    (hC : NodeConst C r) (hC' : NodeConst C' r') {E : ℝ} (h : ∀ x, SameAt C C' r r' E x)
    (hU : Unread L u v ω ω' C r E) (x : X) :
    SameAt (stepCuts L ω C r) (stepCuts L ω' C' r') (stepRec L u v ω C r) (stepRec L u v ω' C' r')
      E x := by
  have hr : r E = r' E := funext fun y => (h y).2
  have hin : ∀ c, cellOf ((L.nb c).biUnion C) E = cellOf ((L.nb c).biUnion C') E := fun c => by
    rw [cellOf_biUnion, cellOf_biUnion]; ext e
    exact forall₂_congr fun i _ => by rw [(h i).1]
  have hanc : ∀ c, cellOf (ancCuts L ω C r c) E = cellOf (ancCuts L ω' C' r' c) E := fun c => by
    ext e
    change Replay.sameCell _ E e ↔ Replay.sameCell _ E e
    rw [sameCell_ancCuts hL hC, sameCell_ancCuts hL hC', ← hr, ← hin c]
    exact and_congr (Set.ext_iff.mp (hin c) e) (Set.ext_iff.mp (hU.sub c) e)
  have hrep : ∀ c, ancRep L u v ω' C' r' E c = ancRep L u v ω C r E c := fun c => by
    unfold ancRep; rw [hanc c]
  have hD : ancDec L u v ω' C' r' E = ancDec L u v ω C r E := funext fun c => by
    unfold ancDec; rw [hrep c, ← hr, ← hin c, hU.dec c]
  refine ⟨?_, ?_⟩
  · unfold stepCuts; rw [cellOf_biUnion, cellOf_biUnion]; ext e
    exact forall₂_congr fun c _ => by rw [hanc c]
  · unfold stepRec; rw [hD, ← hr, hU.out x]

/-! ### Cut count -/

/-- **Cut-count recurrence, one step**: `J` is any set containing the input cuts read by the anchors
of `x`. -/
theorem cellCount_stepCuts_le (ω : Ω) (C : X → Finset ℝ) (r : ℝ → X → R) (x : X) {M N : ℕ}
    (hM : ∀ c ∈ L.nb' x, ∀ r K, (L.sub c ω r K).card ≤ M) (hN : (L.nb' x).card ≤ N) {J : Finset ℝ}
    (hJ : ∀ c ∈ L.nb' x, ∀ y ∈ L.nb c, C y ⊆ J) :
    Replay.cellCount (stepCuts L ω C r x) ≤ (N * (M + 1) + 1) * Replay.cellCount J := by
  classical
  have hanc : ∀ c ∈ L.nb' x, (ancCuts L ω C r c).card ≤ (M + 1) * (J.card + 1) := by
    intro c hc
    set I := (L.nb c).biUnion C with hI
    have hIJ : I.card ≤ J.card := Finset.card_le_card (Finset.biUnion_subset.mpr (hJ c hc))
    have h1 : ((cutReps I).biUnion fun e => (L.sub c ω (r e) (cellOf I e)).filter
        (Replay.sameCell I e)).card ≤
        (I.card + 1) * M := by
      refine (Finset.card_biUnion_le_card_mul _ _ M fun e _ => ?_).trans
        (Nat.mul_le_mul_right _ (cutReps_card_le I))
      exact (Finset.card_filter_le _ _).trans (hM c hc (r e) _)
    have h2 : (ancCuts L ω C r c).card ≤ I.card + (I.card + 1) * M :=
      (Finset.card_union_le _ _).trans (Nat.add_le_add_left h1 _)
    calc (ancCuts L ω C r c).card ≤ I.card + (I.card + 1) * M := h2
      _ ≤ J.card + (J.card + 1) * M := by gcongr
      _ ≤ (M + 1) * (J.card + 1) := by nlinarith
  have h3 : (stepCuts L ω C r x).card ≤ N * ((M + 1) * (J.card + 1)) :=
    (Finset.card_biUnion_le_card_mul _ _ _ hanc).trans (Nat.mul_le_mul_right _ hN)
  unfold Replay.cellCount
  calc (stepCuts L ω C r x).card + 1 ≤ N * ((M + 1) * (J.card + 1)) + (J.card + 1) := by omega
    _ = (N * (M + 1) + 1) * (J.card + 1) := by ring

end Step

/-! ## 3. Locality in the sample -/

section Sample

variable {ι X R : Type} {V : ι → Type}

/-- The step reads only the coordinates in `Q c` (anchor `c`) and `Q' x` (site `x`). -/
structure StepSample (L : LayerStep ((i : ι) → V i) X R) (Q Q' : X → Finset ι) : Prop where
  sub : ∀ c ω ω' r, (∀ i ∈ Q c, ω i = ω' i) → L.sub c ω r = L.sub c ω' r
  dec : ∀ c ω ω' r, (∀ i ∈ Q c, ω i = ω' i) → L.dec c ω r = L.dec c ω' r
  out : ∀ x ω ω' r, (∀ i ∈ Q' x, ω i = ω' i) → L.out x ω r = L.out x ω' r

/-- Cuts and records of the node of `x` are functions of the coordinates in `Dom x`. -/
def NodeLoc (Dom : X → Finset ι) (C : ((i : ι) → V i) → X → Finset ℝ)
    (r : ((i : ι) → V i) → ℝ → X → R) : Prop :=
  ∀ x ω ω', (∀ i ∈ Dom x, ω i = ω' i) → C ω x = C ω' x ∧ ∀ E, r ω E x = r ω' E x

/-- **(R2), one step.** -/
theorem nodeLoc_step {L : LayerStep ((i : ι) → V i) X R} {u v : ℝ} (hL : StepReads L)
    {Q Q' : X → Finset ι} (hS : StepSample L Q Q') {Dom Dom' : X → Finset ι}
    {C : ((i : ι) → V i) → X → Finset ℝ} {r : ((i : ι) → V i) → ℝ → X → R} (h : NodeLoc Dom C r)
    (hD : ∀ x, ∀ c ∈ L.nb' x, ∀ y ∈ L.nb c, Dom y ⊆ Dom' x)
    (hQ : ∀ x, ∀ c ∈ L.nb' x, Q c ⊆ Dom' x) (hQ' : ∀ x, Q' x ⊆ Dom' x) :
    NodeLoc Dom' (fun ω => stepCuts L ω (C ω) (r ω)) (fun ω => stepRec L u v ω (C ω) (r ω)) := by
  classical
  intro x ω ω' hag
  have hin : ∀ c ∈ L.nb' x, ∀ y ∈ L.nb c, C ω y = C ω' y ∧ ∀ E, r ω E y = r ω' E y :=
    fun c hc y hy => h y ω ω' fun i hi => hag i (hD x c hc y hy hi)
  have hsub : ∀ c ∈ L.nb' x, ∀ E, L.sub c ω (r ω E) = L.sub c ω' (r ω' E) := fun c hc E =>
    (hS.sub c ω ω' _ fun i hi => hag i (hQ x c hc hi)).trans
      (hL.sub c ω' _ _ fun y hy => (hin c hc y hy).2 E)
  have hanc : ∀ c ∈ L.nb' x, ancCuts L ω (C ω) (r ω) c = ancCuts L ω' (C ω') (r ω') c := by
    intro c hc
    have hI : (L.nb c).biUnion (C ω) = (L.nb c).biUnion (C ω') :=
      Finset.biUnion_congr rfl fun y hy => (hin c hc y hy).1
    unfold ancCuts
    rw [hI]
    simp only [hsub c hc]
  have hdec : ∀ c ∈ L.nb' x, ∀ E,
      ancDec L u v ω (C ω) (r ω) E c = ancDec L u v ω' (C ω') (r ω') E c := by
    intro c hc E
    unfold ancDec ancRep
    rw [hanc c hc, Finset.biUnion_congr rfl fun y hy => (hin c hc y hy).1, hS.dec c ω ω' _ fun i hi => hag i (hQ x c hc hi),
      hL.dec c ω' (r ω E) (r ω' E) fun y hy => (hin c hc y hy).2 E]
  refine ⟨Finset.biUnion_congr rfl hanc, fun E => ?_⟩
  unfold stepRec
  dsimp only
  rw [hS.out x ω ω' _ fun i hi => hag i (hQ' x hi)]
  exact hL.out x ω' _ _ _ _ (fun y hy => (hin y hy y (hL.self y)).2 E) fun y hy => hdec y hy E

end Sample

/-! ## 4. Runs -/

section Run

variable {Ω X R : Type}

/-- Cuts and records of all layers. -/
def layerRun (u v : ℝ) (L : ℕ → LayerStep Ω X R) (C0 : Ω → X → Finset ℝ) (r0 : Ω → ℝ → X → R)
    (ω : Ω) : ℕ → (X → Finset ℝ) × (ℝ → X → R)
  | 0 => (C0 ω, r0 ω)
  | n + 1 =>
    let p := layerRun u v L C0 r0 ω n
    (stepCuts (L n) ω p.1 p.2, stepRec (L n) u v ω p.1 p.2)

variable {u v : ℝ} {L : ℕ → LayerStep Ω X R} {C0 : Ω → X → Finset ℝ} {r0 : Ω → ℝ → X → R}

/-- **(R1) for all layers.** -/
theorem layerRun_const (hL : ∀ n, StepReads (L n)) {ω : Ω} (h0 : NodeConst (C0 ω) (r0 ω)) (n : ℕ) :
    NodeConst (layerRun u v L C0 r0 ω n).1 (layerRun u v L C0 r0 ω n).2 := by
  induction n with
  | zero => exact h0
  | succ n ih => exact nodeConst_step (hL n) ih

/-- **(R3) for all layers.**  `Unread` is asked only along the run of `ω` at the energy `E`, at the
layers before `N`. -/
theorem layerRun_sameAt (hL : ∀ n, StepReads (L n)) {ω ω' : Ω} (h0 : NodeConst (C0 ω) (r0 ω))
    (h0' : NodeConst (C0 ω') (r0 ω')) {E : ℝ}
    (hinit : ∀ x, SameAt (C0 ω) (C0 ω') (r0 ω) (r0 ω') E x) (N : ℕ)
    (hU : ∀ n < N, Unread (L n) u v ω ω' (layerRun u v L C0 r0 ω n).1
      (layerRun u v L C0 r0 ω n).2 E) :
    ∀ n ≤ N, ∀ x, SameAt (layerRun u v L C0 r0 ω n).1 (layerRun u v L C0 r0 ω' n).1
      (layerRun u v L C0 r0 ω n).2 (layerRun u v L C0 r0 ω' n).2 E x := by
  intro n
  induction n with
  | zero => exact fun _ => hinit
  | succ n ih =>
    intro hn
    exact sameAt_step (hL n) (layerRun_const hL h0 n) (layerRun_const hL h0' n) (ih (by omega))
      (hU n hn)

end Run

/-- **(R2) for all layers.** -/
theorem layerRun_loc {ι X R : Type} {V : ι → Type} {u v : ℝ}
    {L : ℕ → LayerStep ((i : ι) → V i) X R} {C0 : ((i : ι) → V i) → X → Finset ℝ}
    {r0 : ((i : ι) → V i) → ℝ → X → R} (hL : ∀ n, StepReads (L n)) {Q Q' : ℕ → X → Finset ι}
    (hS : ∀ n, StepSample (L n) (Q n) (Q' n)) {Dom : ℕ → X → Finset ι} (h0 : NodeLoc (Dom 0) C0 r0)
    (hD : ∀ n x, ∀ c ∈ (L n).nb' x, ∀ y ∈ (L n).nb c, Dom n y ⊆ Dom (n + 1) x)
    (hQ : ∀ n x, ∀ c ∈ (L n).nb' x, Q n c ⊆ Dom (n + 1) x) (hQ' : ∀ n x, Q' n x ⊆ Dom (n + 1) x)
    (n : ℕ) :
    NodeLoc (Dom n) (fun ω => (layerRun u v L C0 r0 ω n).1) (fun ω => (layerRun u v L C0 r0 ω n).2) := by
  induction n with
  | zero => exact h0
  | succ n ih => exact nodeLoc_step (hL n) (hS n) ih (hD n) (hQ n) (hQ' n)

end

end Anderson3D.GapLoc
