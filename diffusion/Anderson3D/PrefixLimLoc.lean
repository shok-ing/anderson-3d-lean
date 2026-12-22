import Anderson3D.PrefixTreeAnalysis

/-!
# Case distinctions for whole records

`Loc Q` : the property `Q` of a set of factors may be checked on countably many pieces and up to countably many factors.
`StableOn`, `TameOn`, `Fix` and "for all factors but countably many" are of this form (`loc_stable`, `loc_tame`, `loc_fix`, `loc_ce`),
and so are finite conjunctions. `Loc.cases`, `Loc.casesF`, `Loc.ce` : in a proof of such a property every stable value may be taken as
constant, and every condition that holds for all factors but countably many may be assumed.

`Fix l C F` : `F` is eventually constant, with values in one countable set. For a countable type this is `StableOn`.
-/

namespace Anderson3D.PrefixLim

open Filter Topology Set Anderson3D.PrefixTree

variable {X : Type*} {l : ℝ → Filter X} {C : Set ℝ} {S α β : Type*}

/-- Properties which may be checked on countably many pieces. -/
structure Loc (Q : Set ℝ → Prop) : Prop where
  mono : ∀ {C C' : Set ℝ}, C' ⊆ C → Q C → Q C'
  union : ∀ (f : ℕ → Set ℝ), (∀ k, Q (f k)) → Q (⋃ k, f k)
  ctbl : ∀ {B : Set ℝ}, B.Countable → Q B

/-- True for all factors in `C` but countably many. -/
def CE (C : Set ℝ) (P : ℝ → Prop) : Prop := ∃ B : Set ℝ, B.Countable ∧ ∀ κ ∈ C, κ ∉ B → P κ

/-- Eventually constant, with values in one countable set. -/
def Fix (l : ℝ → Filter X) (C : Set ℝ) (F : ℝ → X → α) : Prop :=
  ∃ (B : Set ℝ) (D : Set α), B.Countable ∧ D.Countable ∧ ∀ κ ∈ C, κ ∉ B → ∃ y ∈ D, ∀ᶠ x in l κ, F κ x = y

lemma loc_ce (P : ℝ → Prop) : Loc fun C => CE C P where
  mono h := fun ⟨B, hB, h1⟩ => ⟨B, hB, fun κ hκ => h1 κ (h hκ)⟩
  union f h := by
    choose B hB h1 using h
    refine ⟨⋃ k, B k, countable_iUnion hB, fun κ hκ hn => ?_⟩
    obtain ⟨k, hk⟩ := mem_iUnion.1 hκ
    exact h1 k κ hk fun h => hn (mem_iUnion.2 ⟨k, h⟩)
  ctbl {B} hB := ⟨B, hB, fun κ hκ hn => absurd hκ hn⟩

lemma loc_stable (d : ℝ → X → S) : Loc fun C => StableOn l C d := loc_ce fun κ => ∃ s, ∀ᶠ x in l κ, d κ x = s

lemma loc_vals (P : ℝ → α → Prop) : Loc fun C => ∃ (B : Set ℝ) (D : Set α), B.Countable ∧ D.Countable ∧
    ∀ κ ∈ C, κ ∉ B → ∃ y ∈ D, P κ y where
  mono h := fun ⟨B, D, hB, hD, h1⟩ => ⟨B, D, hB, hD, fun κ hκ => h1 κ (h hκ)⟩
  union f h := by
    choose B D hB hD h1 using h
    refine ⟨⋃ k, B k, ⋃ k, D k, countable_iUnion hB, countable_iUnion hD, fun κ hκ hn => ?_⟩
    obtain ⟨k, hk⟩ := mem_iUnion.1 hκ
    obtain ⟨y, hy, h2⟩ := h1 k κ hk fun h => hn (mem_iUnion.2 ⟨k, h⟩)
    exact ⟨y, mem_iUnion.2 ⟨k, hy⟩, h2⟩
  ctbl {B} hB := ⟨B, ∅, hB, countable_empty, fun κ hκ hn => absurd hκ hn⟩

lemma loc_tame [TopologicalSpace α] (F : ℝ → X → α) : Loc fun C => TameOn l C F :=
  loc_vals fun κ y => Tendsto (F κ) (l κ) (𝓝 y)

lemma loc_fix (F : ℝ → X → α) : Loc fun C => Fix l C F := loc_vals fun κ y => ∀ᶠ x in l κ, F κ x = y

lemma Loc.and {Q Q' : Set ℝ → Prop} (h : Loc Q) (h' : Loc Q') : Loc fun C => Q C ∧ Q' C where
  mono hC := fun ⟨a, b⟩ => ⟨h.mono hC a, h'.mono hC b⟩
  union f hf := ⟨h.union f fun k => (hf k).1, h'.union f fun k => (hf k).2⟩
  ctbl hB := ⟨h.ctbl hB, h'.ctbl hB⟩

lemma Loc.iff {Q Q' : Set ℝ → Prop} (h : Loc Q) (hQ : ∀ C, Q C ↔ Q' C) : Loc Q' := by
  rwa [show Q' = Q from funext fun C => propext (hQ C).symm]

lemma loc_forall {ι : Type*} [Countable ι] {Q : ι → Set ℝ → Prop} (h : ∀ i, Loc (Q i)) : Loc fun C => ∀ i, Q i C where
  mono hC h1 i := (h i).mono hC (h1 i)
  union f hf i := (h i).union f fun k => hf k i
  ctbl hB i := (h i).ctbl hB

/-- Union over any countable family and a countable set. -/
lemma Loc.cover {Q : Set ℝ → Prop} (h : Loc Q) {ι : Type*} [Countable ι] (f : ι → Set ℝ) (hf : ∀ i, Q (f i)) {B : Set ℝ}
    (hB : B.Countable) (hC : C ⊆ B ∪ ⋃ i, f i) : Q C := by
  rcases isEmpty_or_nonempty ι with he | he
  · exact h.mono hC (h.ctbl (hB.union (countable_iUnion fun i => he.elim i)))
  obtain ⟨g, hg⟩ := exists_surjective_nat ι
  refine h.mono ?_ (h.union (fun k => Nat.casesOn k B fun m => f (g m)) fun k => by
    cases k with
    | zero => exact h.ctbl hB
    | succ m => exact hf _)
  intro κ hκ
  rcases hC hκ with h1 | h1
  · exact mem_iUnion.2 ⟨0, h1⟩
  · obtain ⟨i, hi⟩ := mem_iUnion.1 h1
    obtain ⟨m, rfl⟩ := hg i
    exact mem_iUnion.2 ⟨m + 1, hi⟩

/-- **A value from a countable set may be taken as constant.** -/
theorem Loc.casesF {Q : Set ℝ → Prop} (h : Loc Q) {F : ℝ → X → α} (hF : Fix l C F)
    (h1 : ∀ v C', C' ⊆ C → (∀ κ ∈ C', ∀ᶠ x in l κ, F κ x = v) → Q C') : Q C := by
  obtain ⟨B, D, hB, hD, h2⟩ := hF
  have := hD.to_subtype
  refine h.cover (fun v : D => {κ ∈ C | ∀ᶠ x in l κ, F κ x = v}) (fun v => h1 v _ (fun κ hκ => hκ.1) fun κ hκ => hκ.2) hB
    fun κ hκ => ?_
  by_cases hn : κ ∈ B
  · exact Or.inl hn
  · obtain ⟨y, hy, h3⟩ := h2 κ hκ hn
    exact Or.inr (mem_iUnion.2 ⟨⟨y, hy⟩, hκ, h3⟩)

lemma _root_.Anderson3D.PrefixTree.StableOn.fix [Countable S] {d : ℝ → X → S} (h : StableOn l C d) : Fix l C d :=
  let ⟨B, hB, h1⟩ := h
  ⟨B, univ, hB, countable_univ, fun κ hκ hn => let ⟨s, hs⟩ := h1 κ hκ hn; ⟨s, mem_univ _, hs⟩⟩

/-- **A stable value may be taken as constant.** -/
theorem Loc.cases {Q : Set ℝ → Prop} (h : Loc Q) [Countable S] {d : ℝ → X → S} (hd : StableOn l C d)
    (h1 : ∀ v C', C' ⊆ C → (∀ κ ∈ C', ∀ᶠ x in l κ, d κ x = v) → Q C') : Q C := h.casesF hd.fix h1

/-- **A condition that holds up to countably many factors may be assumed.** -/
theorem Loc.ce {Q : Set ℝ → Prop} (h : Loc Q) {P : ℝ → Prop} (hP : CE C P) (h1 : ∀ C' ⊆ C, (∀ κ ∈ C', P κ) → Q C') : Q C := by
  obtain ⟨B, hB, h2⟩ := hP
  refine h.cover (fun _ : Unit => {κ ∈ C | P κ}) (fun _ => h1 _ (fun κ hκ => hκ.1) fun κ hκ => hκ.2) hB fun κ hκ => ?_
  by_cases hn : κ ∈ B
  · exact Or.inl hn
  · exact Or.inr (mem_iUnion.2 ⟨(), hκ, h2 κ hκ hn⟩)

lemma CE.of_forall {P : ℝ → Prop} (h : ∀ κ ∈ C, P κ) : CE C P := ⟨∅, countable_empty, fun κ hκ _ => h κ hκ⟩

lemma CE.mono {P : ℝ → Prop} {C' : Set ℝ} (h : CE C P) (hC : C' ⊆ C) : CE C' P := (loc_ce P).mono hC h

lemma CE.imp {P P' : ℝ → Prop} (h : CE C P) (h1 : ∀ κ ∈ C, P κ → P' κ) : CE C P' :=
  let ⟨B, hB, h2⟩ := h; ⟨B, hB, fun κ hκ hn => h1 κ hκ (h2 κ hκ hn)⟩

/-! ## Rules for `Fix` -/

lemma Fix.mono {F : ℝ → X → α} {C' : Set ℝ} (h : Fix l C F) (hC : C' ⊆ C) : Fix l C' F := (loc_fix F).mono hC h

lemma Fix.congr {F F' : ℝ → X → α} (h : Fix l C F) (he : ∀ κ ∈ C, ∀ᶠ x in l κ, F κ x = F' κ x) : Fix l C F' :=
  let ⟨B, D, hB, hD, h1⟩ := h
  ⟨B, D, hB, hD, fun κ hκ hn => let ⟨y, hy, h2⟩ := h1 κ hκ hn; ⟨y, hy, by filter_upwards [h2, he κ hκ] with x a b; rw [← b, a]⟩⟩

lemma Fix.map {F : ℝ → X → α} (h : Fix l C F) (g : α → β) : Fix l C fun κ x => g (F κ x) :=
  let ⟨B, D, hB, hD, h1⟩ := h
  ⟨B, g '' D, hB, hD.image g, fun κ hκ hn => let ⟨y, hy, h2⟩ := h1 κ hκ hn
    ⟨g y, mem_image_of_mem g hy, h2.mono fun _ hx => congrArg g hx⟩⟩

lemma Fix.of_eq {F : ℝ → X → α} (v : α) (h : ∀ κ ∈ C, ∀ᶠ x in l κ, F κ x = v) : Fix l C F :=
  ⟨∅, {v}, countable_empty, countable_singleton v, fun κ hκ _ => ⟨v, rfl, h κ hκ⟩⟩

lemma Fix.prodMk {F : ℝ → X → α} {G : ℝ → X → β} (h : Fix l C F) (h' : Fix l C G) : Fix l C fun κ x => (F κ x, G κ x) :=
  (loc_fix _).casesF h fun v _ hC hv => (loc_fix _).casesF (h'.mono hC) fun w _ hC' hw =>
    .of_eq (v, w) fun κ hκ => by filter_upwards [hv κ (hC' hκ), hw κ hκ] with x a b; rw [a, b]

lemma Fix.stable {F : ℝ → X → α} (h : Fix l C F) : StableOn l C F :=
  let ⟨B, _, hB, _, h1⟩ := h; ⟨B, hB, fun κ hκ hn => let ⟨y, _, h2⟩ := h1 κ hκ hn; ⟨y, h2⟩⟩

lemma Fix.tame [TopologicalSpace α] {F : ℝ → X → α} (h : Fix l C F) : TameOn l C F :=
  let ⟨B, D, hB, hD, h1⟩ := h
  ⟨B, D, hB, hD, fun κ hκ hn => let ⟨y, hy, h2⟩ := h1 κ hκ hn
    ⟨y, hy, tendsto_const_nhds.congr' (h2.mono fun _ h => h.symm)⟩⟩

lemma stable_of_eq {d : ℝ → X → S} (v : S) (h : ∀ κ ∈ C, ∀ᶠ x in l κ, d κ x = v) : StableOn l C d :=
  ⟨∅, countable_empty, fun κ hκ _ => ⟨v, h κ hκ⟩⟩

/-- A table with infinitely many entries is stable if from some index on, uniformly near the limit, it is constant. -/
theorem stable_seq {f : ℕ → ℝ → X → S} (h : ∀ j, StableOn l C (f j))
    (hc : CE C fun κ => ∃ J, ∀ᶠ x in l κ, ∀ j ≥ J, f j κ x = f J κ x) : StableOn l C fun κ x j => f j κ x := by
  classical
  choose B hB h1 using h
  obtain ⟨B', hB', h2⟩ := hc
  refine ⟨B' ∪ ⋃ j, B j, hB'.union (countable_iUnion hB), fun κ hκ hn => ?_⟩
  obtain ⟨J, hJ⟩ := h2 κ hκ fun h => hn (Or.inl h)
  choose s hs using fun j => h1 j κ hκ fun h => hn (Or.inr (mem_iUnion.2 ⟨j, h⟩))
  refine ⟨fun j => if j < J then s j else s J, ?_⟩
  filter_upwards [hJ, hs J, (Set.finite_Iio J).eventually_all.2 fun j _ => hs j] with x a b c
  funext j
  by_cases hj : j < J
  · rw [ite_eq_left hj, c j hj]
  · rw [ite_eq_right hj, a j (not_lt.1 hj), b]

end Anderson3D.PrefixLim
