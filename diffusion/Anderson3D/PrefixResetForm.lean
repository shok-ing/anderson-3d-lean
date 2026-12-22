import Anderson3D.PrefixRuleSign
import Anderson3D.PrefixLimBox
import Anderson3D.PrefixRuleCuts

/-!
# The form of cuts and records along the limit

All exceptional sets of factors may depend on the number at which the records are read.

* `CellOn` : a discrete quantity is eventually constant, off countably many factors, with values in one countable set. (This is
  `StableOn` for a type which need not be countable.)
* `CutsOn` : the finite set of the cuts in `[-8, 8]` is eventually constant. This is the form for the cuts which a step adds.
* `RecOn` : the form of one stored record.
* `MeshCuts` : inside `[-8, 8]` the resolvent cuts which a step **adds** are points of the dyadic meshes, which form one countable
  set. (The cuts at the start of the run are dyadic in the band, not in `[-8, 8]`, so this is no invariant of all cuts of a site.)

No `sorry`, no custom axioms.
-/

namespace Anderson3D.PrefixLim

open Filter Topology Set
open Anderson3D Anderson3D.StageState Anderson3D.GapLoc Anderson3D.PrefixTree Anderson3D.OrdinaryTile

noncomputable section

variable {X S S' ι : Type*} {l : ℝ → Filter X} {C C' : Set ℝ}

/-! ## 1. Eventually constant values in a countable set -/

/-- Eventually constant, off countably many factors, with values in one countable set. -/
def CellOn (l : ℝ → Filter X) (C : Set ℝ) (K : ℝ → X → S) : Prop :=
  ∃ (B : Set ℝ) (D : Set S), B.Countable ∧ D.Countable ∧ ∀ κ ∈ C, κ ∉ B → ∃ s ∈ D, ∀ᶠ x in l κ, K κ x = s

theorem CellOn.stable {K : ℝ → X → S} (h : CellOn l C K) : StableOn l C K :=
  let ⟨B, _, hB, _, h⟩ := h
  ⟨B, hB, fun κ hκ hn => let ⟨s, _, hs⟩ := h κ hκ hn; ⟨s, hs⟩⟩

theorem cellOn_of_stable [Countable S] {K : ℝ → X → S} (h : StableOn l C K) : CellOn l C K :=
  let ⟨B, hB, h⟩ := h
  ⟨B, univ, hB, countable_univ, fun κ hκ hn => let ⟨s, hs⟩ := h κ hκ hn; ⟨s, mem_univ _, hs⟩⟩

theorem cellOn_const (s : S) : CellOn l C fun _ _ => s :=
  ⟨∅, {s}, countable_empty, countable_singleton s, fun _ _ _ => ⟨s, rfl, Eventually.of_forall fun _ => rfl⟩⟩

theorem CellOn.mono {K : ℝ → X → S} (h : CellOn l C K) (hC : C' ⊆ C) : CellOn l C' K :=
  let ⟨B, D, hB, hD, h⟩ := h; ⟨B, D, hB, hD, fun κ hκ => h κ (hC hκ)⟩

/-- A countable set of factors may be removed. -/
theorem CellOn.of_diff {K : ℝ → X → S} {B : Set ℝ} (hB : B.Countable) (h : CellOn l (C \ B) K) : CellOn l C K :=
  let ⟨B', D, hB', hD, h⟩ := h
  ⟨B ∪ B', D, hB.union hB', hD, fun κ hκ hn => h κ ⟨hκ, fun h => hn (Or.inl h)⟩ fun h => hn (Or.inr h)⟩

theorem CellOn.congr {K K' : ℝ → X → S} (h : CellOn l C K) (he : ∀ κ ∈ C, ∀ᶠ x in l κ, K κ x = K' κ x) : CellOn l C K' :=
  let ⟨B, D, hB, hD, h⟩ := h
  ⟨B, D, hB, hD, fun κ hκ hn => let ⟨s, hs, h1⟩ := h κ hκ hn
    ⟨s, hs, by filter_upwards [h1, he κ hκ] with x h1 h2; rw [← h2, h1]⟩⟩

theorem CellOn.map {K : ℝ → X → S} (h : CellOn l C K) (g : S → S') : CellOn l C fun κ x => g (K κ x) :=
  let ⟨B, D, hB, hD, h⟩ := h
  ⟨B, g '' D, hB, hD.image g, fun κ hκ hn => let ⟨s, hs, h1⟩ := h κ hκ hn
    ⟨g s, mem_image_of_mem g hs, h1.mono fun _ hx => congrArg g hx⟩⟩

theorem CellOn.prodMk {K : ℝ → X → S} {K' : ℝ → X → S'} (h : CellOn l C K) (h' : CellOn l C K') :
    CellOn l C fun κ x => (K κ x, K' κ x) :=
  let ⟨B, D, hB, hD, h⟩ := h; let ⟨B', D', hB', hD', h'⟩ := h'
  ⟨B ∪ B', D ×ˢ D', hB.union hB', hD.prod hD', fun κ hκ hn =>
    let ⟨s, hs, h1⟩ := h κ hκ fun h => hn (Or.inl h)
    let ⟨s', hs', h2⟩ := h' κ hκ fun h => hn (Or.inr h)
    ⟨(s, s'), ⟨hs, hs'⟩, by filter_upwards [h1, h2] with x h1 h2; rw [h1, h2]⟩⟩

theorem CellOn.pi [Finite ι] {T : ι → Type*} {K : ∀ i, ℝ → X → T i} (h : ∀ i, CellOn l C (K i)) :
    CellOn l C fun κ x i => K i κ x := by
  choose B D hB hD h using h
  refine ⟨⋃ i, B i, Set.pi univ D, countable_iUnion hB, countable_univ_pi hD, fun κ hκ hn => ?_⟩
  choose s hs h1 using fun i => h i κ hκ fun h => hn (mem_iUnion.2 ⟨i, h⟩)
  exact ⟨s, fun i _ => hs i, (eventually_all.2 h1).mono fun x hx => funext hx⟩

/-- **Case distinction**, with values in an uncountable type. -/
theorem CellOn.bind {K : ℝ → X → S} (h : CellOn l C K) {G : S → ℝ → X → S'}
    (hG : ∀ s, CellOn l {κ ∈ C | ∀ᶠ x in l κ, K κ x = s} (G s)) : CellOn l C fun κ x => G (K κ x) κ x := by
  obtain ⟨B, D, hB, hD, h⟩ := h
  choose B' D' hB' hD' h' using hG
  refine ⟨B ∪ ⋃ s ∈ D, B' s, ⋃ s ∈ D, D' s, hB.union (hD.biUnion fun s _ => hB' s), hD.biUnion fun s _ => hD' s,
    fun κ hκ hn => ?_⟩
  obtain ⟨s, hsD, hs⟩ := h κ hκ fun h => hn (Or.inl h)
  obtain ⟨y, hy, ht⟩ := h' s κ ⟨hκ, hs⟩ fun h => hn (Or.inr (mem_biUnion hsD h))
  exact ⟨y, mem_biUnion hsD hy, by filter_upwards [hs, ht] with x h1 h2; rw [h1, h2]⟩

/-! ## 2. The cuts in `[-8, 8]` -/

/-- **The finite set of the cuts in `[-8, 8]` is eventually constant**, off countably many factors, with countably many values. -/
def CutsOn (l : ℝ → Filter X) (C : Set ℝ) (A : ℝ → X → Finset ℝ) : Prop :=
  CellOn l C fun κ x => (A κ x).filter fun c => |c| ≤ 8

theorem CutsOn.mono {A : ℝ → X → Finset ℝ} (h : CutsOn l C A) (hC : C' ⊆ C) : CutsOn l C' A := CellOn.mono h hC

theorem CutsOn.congr {A A' : ℝ → X → Finset ℝ} (h : CutsOn l C A) (he : ∀ κ ∈ C, ∀ᶠ x in l κ, A κ x = A' κ x) :
    CutsOn l C A' := CellOn.congr h fun κ hκ => (he κ hκ).mono fun x hx => by rw [hx]

/-- The cuts in a band inside `[-8, 8]`. -/
theorem CutsOn.band {A : ℝ → X → Finset ℝ} (h : CutsOn l C A) {u v : ℝ} (hu : -8 ≤ u) (hv : v ≤ 8) :
    CellOn l C fun κ x => (A κ x).filter fun c => u < c ∧ c < v :=
  (CellOn.map h fun T : Finset ℝ => T.filter fun c => u < c ∧ c < v).congr fun κ _ => Eventually.of_forall fun x => by
    rw [Finset.filter_filter]
    refine Finset.filter_congr fun c _ => ⟨fun h => h.2, fun h => ⟨abs_le.2 ⟨?_, ?_⟩, h⟩⟩
    · linarith [h.1]
    · linarith [h.2]

theorem CutsOn.union {A A' : ℝ → X → Finset ℝ} (h : CutsOn l C A) (h' : CutsOn l C A') : CutsOn l C fun κ x => A κ x ∪ A' κ x :=
  ((CellOn.prodMk h h').map fun q : Finset ℝ × Finset ℝ => q.1 ∪ q.2).congr fun _ _ => Eventually.of_forall fun _ =>
    (Finset.filter_union _ _ _).symm

/-- A union over a window which is fixed in the chart. -/
theorem cutsOn_biUnion {Z : Type*} {Y : ℝ → X → Type*} [∀ κ x, DecidableEq (Y κ x)] {f : ∀ κ x, Z → Y κ x}
    {I : ∀ κ x, Finset (Y κ x)} {A : ∀ κ x, Y κ x → Finset ℝ} (N : Finset Z)
    (hI : ∀ κ ∈ C, ∀ᶠ x in l κ, I κ x = N.image (f κ x))
    (h : ∀ z ∈ N, CutsOn l C fun κ x => A κ x (f κ x z)) : CutsOn l C fun κ x => (I κ x).biUnion (A κ x) := by
  refine ((CellOn.pi (ι := {z // z ∈ N}) fun z => h z.1 z.2).map
    fun T : {z // z ∈ N} → Finset ℝ => Finset.univ.biUnion T).congr fun κ hκ => (hI κ hκ).mono fun x hx => ?_
  change _ = ((I κ x).biUnion (A κ x)).filter _
  rw [hx]
  ext e
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter, Finset.mem_image, Subtype.exists]
  constructor
  · rintro ⟨z, hz, h1, h2⟩; exact ⟨⟨_, ⟨z, hz, rfl⟩, h1⟩, h2⟩
  · rintro ⟨⟨_, ⟨z, hz, rfl⟩, h1⟩, h2⟩; exact ⟨z, hz, h1, h2⟩

/-! ## 3. Records -/

/-- A stored record along the limit: the kind, the flags and the sign of `a` off auxiliary sites are eventually constant, the reals converge.
Nothing is asked of `clockIdx`, which no decision reads, and of `rExact`, which is not a stored quantity. -/
structure RecOn (l : ℝ → Filter X) (C : Set ℝ) (r : ℝ → X → SRec) : Prop where
  kind : StableOn l C fun κ x => (r κ x).site.kind
  pending : StableOn l C fun κ x => (r κ x).site.pending
  guard : StableOn l C fun κ x => (r κ x).guard
  sign : StableOn l C fun κ x => PrefixRule.sgnR (r κ x).site
  a : TameOn l C fun κ x => (r κ x).site.a
  ell : TameOn l C fun κ x => (r κ x).site.ℓ
  rStored : TameOn l C fun κ x => (r κ x).site.rStored
  mass : TameOn l C fun κ x => (r κ x).mass

theorem RecOn.mono {r : ℝ → X → SRec} (h : RecOn l C r) (hC : C' ⊆ C) : RecOn l C' r :=
  ⟨h.kind.mono hC, h.pending.mono hC, h.guard.mono hC, h.sign.mono hC, h.a.mono hC, h.ell.mono hC,
    h.rStored.mono hC, h.mass.mono hC⟩

theorem RecOn.congr {r r' : ℝ → X → SRec} (h : RecOn l C r) (he : ∀ κ ∈ C, ∀ᶠ x in l κ, r κ x = r' κ x) : RecOn l C r' :=
  ⟨h.kind.congr fun κ hκ => (he κ hκ).mono fun _ e => by rw [e], h.pending.congr fun κ hκ => (he κ hκ).mono fun _ e => by rw [e],
    h.guard.congr fun κ hκ => (he κ hκ).mono fun _ e => by rw [e],
    h.sign.congr fun κ hκ => (he κ hκ).mono fun _ e => by rw [e],
    h.a.congr fun κ hκ => (he κ hκ).mono fun _ e => by rw [e], h.ell.congr fun κ hκ => (he κ hκ).mono fun _ e => by rw [e],
    h.rStored.congr fun κ hκ => (he κ hκ).mono fun _ e => by rw [e], h.mass.congr fun κ hκ => (he κ hκ).mono fun _ e => by rw [e]⟩

/-! ## 4. The cuts in `[-8, 8]` are mesh points -/

/-- All points of all dyadic meshes of `[-8, 8]`. -/
def meshSet : Set ℝ := ⋃ n : ℕ, range (GreedyCuts.mesh n)

lemma countable_meshSet : meshSet.Countable := countable_iUnion fun _ => countable_range _

/-- Inside `[-8, 8]` the cuts are mesh points. This holds for the resolvent cuts which a step adds, not for the cuts at the start. -/
def MeshCuts (A : Finset ℝ) : Prop := ∀ c ∈ A, |c| ≤ 8 → c ∈ meshSet

lemma meshCuts_empty : MeshCuts ∅ := fun c hc => absurd hc (Finset.notMem_empty c)

lemma MeshCuts.union {A A' : Finset ℝ} (h : MeshCuts A) (h' : MeshCuts A') : MeshCuts (A ∪ A') := fun c hc =>
  (Finset.mem_union.1 hc).elim (h c) (h' c)

lemma MeshCuts.biUnion {ι : Type*} {I : Finset ι} {A : ι → Finset ℝ} (h : ∀ i ∈ I, MeshCuts (A i)) : MeshCuts (I.biUnion A) :=
  fun c hc => let ⟨i, hi, hc⟩ := Finset.mem_biUnion.1 hc; h i hi c hc

open GreedyCuts in
lemma meshCuts_matCuts {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℂ) (T : Finset ι) (kf : Factor) (K : ℕ) (δ : ℝ) :
    MeshCuts (matCuts M T kf K δ) := by
  classical
  intro c hc h8
  unfold matCuts at hc
  split_ifs at hc with h1 h2
  · exact absurd hc (Finset.notMem_empty c)
  · rcases Finset.mem_union.1 hc with h | h
    · exact absurd (Finset.mem_filter.1 h).2 (not_lt.2 h8)
    · obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 h
      exact mem_iUnion.2 ⟨_, _, rfl⟩
  · rw [Finset.union_empty] at hc
    exact absurd (Finset.mem_filter.1 hc).2 (not_lt.2 h8)

end

end Anderson3D.PrefixLim
