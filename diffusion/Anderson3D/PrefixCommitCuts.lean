import Anderson3D.PrefixTreeCells
import Anderson3D.GapLocSweep

/-!
# Cut sets inside the band through one step of a layered run

`𝓔` is a countable set of energies which contains the ends of the band and the cuts and is closed under midpoints.
`CutsBand l C u v 𝓔 A` : the finite set `A κ x ∩ (u, v)` is eventually constant and contained in `𝓔`.

* `repOf_eq_mid` : the representative energy of a cell is the midpoint computed from the cuts in the band;
* `mem_ancCuts_iff` : the cuts of an anchor, without representatives;
* `bandF_ancCuts` : in the band they are a union over the midpoints of the finitely many input cells;
* `CutsBand.anc` : hence they are stable if the added cuts are, energy by energy, for the energies of `𝓔`;
* `StableIn` : stable with values in a given set, `StableIn.bind`, `StableIn.bindTame` : case distinction over a countable set;
* `CutsBand.rep` : the representative energy is stable, with values in `𝓔`.
-/

namespace Anderson3D.PrefixCommit

open Filter Topology Set Anderson3D.GapLoc Anderson3D.PrefixTree
open AndersonTools

noncomputable section

/-! ## 1. One run -/

/-- Cuts in the band. -/
def bandF (u v : ℝ) (S : Finset ℝ) : Finset ℝ := open Classical in S.filter (· ∈ Ioo u v)

lemma mem_bandF {u v c : ℝ} {S : Finset ℝ} : c ∈ bandF u v S ↔ c ∈ S ∧ c ∈ Ioo u v := by
  unfold bandF; rw [Finset.mem_filter]

lemma sameCell_band {u v : ℝ} {S : Finset ℝ} {E e : ℝ} (hE : E ∈ Ioo u v) (he : e ∈ Ioo u v) :
    Replay.sameCell (bandF u v S) E e ↔ Replay.sameCell S E e := by
  constructor
  · intro h c hc
    by_cases hb : c ∈ Ioo u v
    · exact h c (mem_bandF.2 ⟨hc, hb⟩)
    · rcases not_and_or.1 hb with h1 | h1
      · have := not_lt.1 h1
        exact ⟨fun _ => this.trans_lt he.1, fun _ => this.trans_lt hE.1⟩
      · have := not_lt.1 h1
        exact ⟨fun h2 => absurd (h2.trans hE.2) (not_lt.2 this), fun h2 => absurd (h2.trans he.2) (not_lt.2 this)⟩
  · exact fun h c hc => h c (mem_bandF.1 hc).1

section Mid

variable {u v E : ℝ} {F : Finset ℝ}

lemma le_cellLo : u ≤ cellLo u F E := Finset.le_max' _ _ (Finset.mem_insert_self _ _)

lemma cellHi_le : cellHi v F E ≤ v := Finset.min'_le _ _ (Finset.mem_insert_self _ _)

lemma cellLo_lt (hE : u < E) : cellLo u F E < E := by
  refine (Finset.max'_lt_iff _ _).2 fun c hc => ?_
  rcases Finset.mem_insert.1 hc with rfl | h
  · exact hE
  · exact (Finset.mem_filter.1 h).2

lemma le_cellHi (hE : E ≤ v) : E ≤ cellHi v F E := by
  refine (Finset.le_min'_iff _ _).2 fun c hc => ?_
  rcases Finset.mem_insert.1 hc with rfl | h
  · exact hE
  · exact (Finset.mem_filter.1 h).2

lemma le_cellLo_of {c : ℝ} (hc : c ∈ F) (h : c < E) : c ≤ cellLo u F E :=
  Finset.le_max' _ _ (Finset.mem_insert_of_mem (Finset.mem_filter.2 ⟨hc, h⟩))

lemma cellHi_le_of {c : ℝ} (hc : c ∈ F) (h : E ≤ c) : cellHi v F E ≤ c :=
  Finset.min'_le _ _ (Finset.mem_insert_of_mem (Finset.mem_filter.2 ⟨hc, h⟩))

/-- The midpoint lies in the band and in the cell and is not a cut; the energy may be a cut, or the right end of the band. -/
lemma mid_cell (hE : u < E) (hE' : E ≤ v) :
    mid u v F E ∈ Ioo u v ∧ mid u v F E ∉ F ∧ Replay.sameCell F E (mid u v F E) := by
  have h1 := le_cellLo (u := u) (F := F) (E := E)
  have h2 := cellHi_le (v := v) (F := F) (E := E)
  have h3 := cellLo_lt (F := F) hE
  have h4 := le_cellHi (F := F) hE'
  have h7 : cellLo u F E < mid u v F E := by unfold mid; linarith
  have h8 : mid u v F E < cellHi v F E := by unfold mid; linarith
  refine ⟨⟨by linarith, by linarith⟩, fun hc => ?_, fun c hc => ⟨fun h => (le_cellLo_of hc h).trans_lt h7, fun h => ?_⟩⟩
  · rcases lt_or_ge (mid u v F E) E with h | h
    · linarith [le_cellLo_of (u := u) hc h]
    · linarith [cellHi_le_of (v := v) hc h]
  · by_contra h'
    linarith [cellHi_le_of (v := v) hc (not_lt.1 h')]

/-- The midpoint is a function of the cell. -/
lemma mid_same {e : ℝ} (h : Replay.sameCell F E e) : mid u v F E = mid u v F e := by
  have h1 : F.filter (· < E) = F.filter (· < e) := Finset.filter_congr fun c hc => h c hc
  have h2 : F.filter (E ≤ ·) = F.filter (e ≤ ·) := Finset.filter_congr fun c hc => by
    simp only [← not_lt, h c hc]
  unfold mid cellLo cellHi
  simp only [h1, h2]

/-- Midpoints of all cells in the band. -/
def mids (u v : ℝ) (F : Finset ℝ) : Finset ℝ := (insert v F).image (mid u v F)

lemma mid_mem_mids (hE : E ∈ Ioo u v) : mid u v F E ∈ mids u v F := by
  refine Finset.mem_image.2 ⟨cellHi v F E, ?_, (mid_same fun c hc => ?_).symm⟩
  · rcases Finset.mem_insert.1 ((insert v (F.filter (E ≤ ·))).min'_mem (Finset.insert_nonempty _ _)) with h | h
    · unfold cellHi; rw [h]; exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (Finset.mem_filter.1 h).1
  · constructor
    · exact fun h => h.trans_le (le_cellHi hE.2.le)
    · intro h
      by_contra h'
      exact absurd h (not_lt.2 (cellHi_le_of hc (not_lt.1 h')))

lemma mids_spec (huv : u < v) (hF : ∀ c ∈ F, c ∈ Ioo u v) {m : ℝ} (hm : m ∈ mids u v F) :
    m ∈ Ioo u v ∧ mid u v F m = m := by
  obtain ⟨h, hh, rfl⟩ := Finset.mem_image.1 hm
  have h1 : u < h ∧ h ≤ v := by
    rcases Finset.mem_insert.1 hh with rfl | h2
    · exact ⟨huv, le_rfl⟩
    · exact ⟨(hF h h2).1, (hF h h2).2.le⟩
  have h3 := mid_cell (F := F) h1.1 h1.2
  exact ⟨h3.1, (mid_same h3.2.2).symm⟩

/-- **The representative energy is the midpoint for the cuts in the band.** -/
theorem repOf_eq_mid {S : Finset ℝ} (hE : E ∈ Ioo u v) : repOf u v (cellOf S E) = mid u v (bandF u v S) E := by
  rw [mid_congr hE (F := bandF u v S) (F' := S) fun c hc => by rw [mem_bandF]; exact and_iff_left hc]
  have h1 := le_cellLo (u := u) (F := S) (E := E)
  have h2 := cellHi_le (v := v) (F := S) (E := E)
  have h3 := cellLo_lt (F := S) hE.1
  have h4 := le_cellHi (F := S) hE.2.le
  have key : ∀ e, e ∈ cellOf S E ∩ Ioo u v ↔ cellLo u S E < e ∧ e ≤ cellHi v S E ∧ e < v := by
    intro e
    constructor
    · rintro ⟨h, h5⟩
      refine ⟨(Finset.max'_lt_iff _ _).2 fun c hc => ?_, (Finset.le_min'_iff _ _).2 fun c hc => ?_, h5.2⟩
      · rcases Finset.mem_insert.1 hc with rfl | hc
        · exact h5.1
        · exact (h c (Finset.mem_filter.1 hc).1).1 (Finset.mem_filter.1 hc).2
      · rcases Finset.mem_insert.1 hc with rfl | hc
        · exact h5.2.le
        · exact not_lt.1 fun h' => absurd ((h c (Finset.mem_filter.1 hc).1).2 h') (not_lt.2 (Finset.mem_filter.1 hc).2)
    · rintro ⟨h5, h6, h7⟩
      refine ⟨fun c hc => ⟨fun h => (le_cellLo_of hc h).trans_lt h5, fun h => ?_⟩, h1.trans_lt h5, h7⟩
      by_contra h'
      exact absurd (h.trans_le h6) (not_lt.2 (cellHi_le_of hc (not_lt.1 h')))
  unfold repOf MidRep.midRep mid
  rcases h2.lt_or_eq with h5 | h5
  · have h6 : cellOf S E ∩ Ioo u v = Ioc (cellLo u S E) (cellHi v S E) := by
      ext e; rw [key e]; exact ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, h.2.trans_lt h5⟩⟩
    rw [h6, csInf_Ioc (h3.trans_le h4), csSup_Ioc (h3.trans_le h4)]
  · have h6 : cellOf S E ∩ Ioo u v = Ioo (cellLo u S E) (cellHi v S E) := by
      ext e; rw [key e, h5]; exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, h.2.le, h.2⟩⟩
    rw [h6, csInf_Ioo (h3.trans_le h4), csSup_Ioo (h3.trans_le h4)]

end Mid

section Anc

variable {Ω V R : Type} [DecidableEq V] {L : LayerStep Ω V R} {ω : Ω} {S : V → Finset ℝ} {r : ℝ → V → R} {c : V}

omit [DecidableEq V] in
/-- **The cuts of an anchor**: the input cuts, and the points which are cuts for their own records. -/
theorem mem_ancCuts_iff (hL : StepReads L) (hC : NodeConst S r) (p : ℝ) :
    p ∈ ancCuts L ω S r c ↔ p ∈ (L.nb c).biUnion S ∨ p ∈ L.sub c ω (r p) (cellOf ((L.nb c).biUnion S) p) := by
  classical
  have hsub : ∀ e, Replay.sameCell ((L.nb c).biUnion S) e p → L.sub c ω (r e) (cellOf ((L.nb c).biUnion S) e) =
      L.sub c ω (r p) (cellOf ((L.nb c).biUnion S) p) := fun e he => by
    rw [cellOf_eq_of_sameCell he]
    exact congrFun (hL.sub c ω _ _ fun y hy => hC y e p (sameCell_biUnion.mp he y hy)) _
  unfold ancCuts
  rw [Finset.mem_union]
  refine or_congr_right ?_
  rw [Finset.mem_biUnion]
  constructor
  · rintro ⟨e, -, h⟩
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 h
    rwa [hsub e h2] at h1
  · intro h
    obtain ⟨e, he, h1⟩ := exists_cutRep ((L.nb c).biUnion S) p
    have h2 := sameCell_symm' h1
    exact ⟨e, he, Finset.mem_filter.2 ⟨by rwa [hsub e h2], h2⟩⟩

open Classical in
omit [DecidableEq V] in
/-- **The cuts of an anchor in the band**, computed at the midpoints of the input cells. -/
theorem bandF_ancCuts (hL : StepReads L) (hC : NodeConst S r) {u v : ℝ} :
    bandF u v (ancCuts L ω S r c) = bandF u v ((L.nb c).biUnion S) ∪
      (mids u v (bandF u v ((L.nb c).biUnion S))).biUnion fun m =>
        (bandF u v (L.sub c ω (r m) (cellOf ((L.nb c).biUnion S) m))).filter
          fun p => mid u v (bandF u v ((L.nb c).biUnion S)) p = m := by
  set I := (L.nb c).biUnion S with hI
  have hsub : ∀ p ∈ Ioo u v, L.sub c ω (r (mid u v (bandF u v I) p)) (cellOf I (mid u v (bandF u v I) p)) =
      L.sub c ω (r p) (cellOf I p) := fun p hp => by
    obtain ⟨h1, -, h2⟩ := mid_cell (F := bandF u v I) hp.1 hp.2.le
    have h3 := (sameCell_band hp h1).1 h2
    rw [← cellOf_eq_of_sameCell h3]
    exact (congrFun (hL.sub c ω _ _ fun y hy => hC y _ _ (sameCell_biUnion.mp h3 y hy)) _).symm
  ext p
  rw [mem_bandF, mem_ancCuts_iff hL hC, ← hI, Finset.mem_union, mem_bandF, or_and_right]
  refine or_congr_right ?_
  rw [Finset.mem_biUnion]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨_, mid_mem_mids h2, Finset.mem_filter.2 ⟨mem_bandF.2 ⟨?_, h2⟩, rfl⟩⟩
    rwa [hsub p h2]
  · rintro ⟨m, -, h⟩
    obtain ⟨h1, rfl⟩ := Finset.mem_filter.1 h
    obtain ⟨h2, h3⟩ := mem_bandF.1 h1
    exact ⟨by rwa [hsub p h3] at h2, h3⟩

omit [DecidableEq V] in
/-- The representative of the anchor. -/
lemma ancRep_eq_mid {u v E : ℝ} (hE : E ∈ Ioo u v) :
    ancRep L u v ω S r E c = mid u v (bandF u v (ancCuts L ω S r c)) E := repOf_eq_mid hE

end Anc

/-! ## 2. Families -/

section Family

variable {X : Type*} {l : ℝ → Filter X} {C C' : Set ℝ} {u v : ℝ} {𝓔 : Set ℝ}

/-- The countable set of energies. -/
structure Energies (u v : ℝ) (𝓔 : Set ℝ) : Prop where
  lt : u < v
  cnt : 𝓔.Countable
  left : u ∈ 𝓔
  right : v ∈ 𝓔
  half : ∀ a ∈ 𝓔, ∀ b ∈ 𝓔, (a + b) / 2 ∈ 𝓔

/-- The discrete value `d κ` is eventually constant with a value in `K`, for all `κ ∈ C` but countably many. -/
def StableIn {S : Type*} (l : ℝ → Filter X) (C : Set ℝ) (K : Set S) (d : ℝ → X → S) : Prop :=
  ∃ B : Set ℝ, B.Countable ∧ ∀ κ ∈ C, κ ∉ B → ∃ s ∈ K, ∀ᶠ x in l κ, d κ x = s

section StableIn

variable {S S' α : Type*} {K : Set S} {K' : Set S'} {d d' : ℝ → X → S}

lemma StableIn.mono (h : StableIn l C K d) (hC : C' ⊆ C) : StableIn l C' K d :=
  let ⟨B, hB, h⟩ := h; ⟨B, hB, fun κ hκ => h κ (hC hκ)⟩

lemma StableIn.stable (h : StableIn l C K d) : StableOn l C d :=
  let ⟨B, hB, h⟩ := h; ⟨B, hB, fun κ hκ hn => let ⟨s, _, hs⟩ := h κ hκ hn; ⟨s, hs⟩⟩

lemma StableIn.of [∀ κ, NeBot (l κ)] (h : StableOn l C d) (hd : ∀ κ ∈ C, ∀ᶠ x in l κ, d κ x ∈ K) : StableIn l C K d :=
  let ⟨B, hB, h⟩ := h
  ⟨B, hB, fun κ hκ hn => let ⟨s, hs⟩ := h κ hκ hn
    let ⟨_, h1, h2⟩ := (hs.and (hd κ hκ)).exists
    ⟨s, h1 ▸ h2, hs⟩⟩

lemma StableIn.congr (h : StableIn l C K d) (he : ∀ κ ∈ C, ∀ᶠ x in l κ, d κ x = d' κ x) : StableIn l C K d' :=
  let ⟨B, hB, h⟩ := h
  ⟨B, hB, fun κ hκ hn => let ⟨s, hs, h1⟩ := h κ hκ hn
    ⟨s, hs, by filter_upwards [h1, he κ hκ] with x h2 h3; rw [← h3, h2]⟩⟩

lemma StableIn.map (h : StableIn l C K d) {g : S → S'} (hg : MapsTo g K K') : StableIn l C K' fun κ x => g (d κ x) :=
  let ⟨B, hB, h⟩ := h
  ⟨B, hB, fun κ hκ hn => let ⟨s, hs, h1⟩ := h κ hκ hn; ⟨g s, hg hs, h1.mono fun _ hx => congrArg g hx⟩⟩

/-- A table over a fixed finite set. -/
lemma StableIn.pi {ι : Type*} [Finite ι] {d : ι → ℝ → X → S} (h : ∀ i, StableIn l C K (d i)) :
    StableIn l C {T : ι → S | ∀ i, T i ∈ K} fun κ x i => d i κ x := by
  choose B hB h using h
  refine ⟨⋃ i, B i, countable_iUnion hB, fun κ hκ hn => ?_⟩
  choose s hs h1 using fun i => h i κ hκ fun h => hn (mem_iUnion.2 ⟨i, h⟩)
  exact ⟨s, hs, (eventually_all.2 h1).mono fun x hx => funext hx⟩

/-- **Case distinction** over a countable set of values; the case `s` is needed only where it is taken. -/
lemma StableIn.bind (h : StableIn l C K d) (hK : K.Countable) {G : S → ℝ → X → S'}
    (hG : ∀ s ∈ K, StableIn l {κ ∈ C | ∀ᶠ x in l κ, d κ x = s} K' (G s)) : StableIn l C K' fun κ x => G (d κ x) κ x := by
  obtain ⟨B, hB, h⟩ := h
  choose! B' hB' hG using hG
  refine ⟨B ∪ ⋃ s ∈ K, B' s, hB.union (hK.biUnion hB'), fun κ hκ hn => ?_⟩
  obtain ⟨s, hsK, hs⟩ := h κ hκ fun h => hn (.inl h)
  obtain ⟨s', hs'K, hs'⟩ := hG s hsK κ ⟨hκ, hs⟩ fun h => hn (.inr (mem_iUnion₂.2 ⟨s, hsK, h⟩))
  exact ⟨s', hs'K, by filter_upwards [hs, hs'] with x h1 h2; rw [h1, h2]⟩

lemma StableIn.bindOn (h : StableIn l C K d) (hK : K.Countable) {G : S → ℝ → X → S'}
    (hG : ∀ s ∈ K, StableOn l {κ ∈ C | ∀ᶠ x in l κ, d κ x = s} (G s)) : StableOn l C fun κ x => G (d κ x) κ x :=
  (h.bind (K' := univ) hK fun s hs => let ⟨B, hB, h1⟩ := hG s hs
    ⟨B, hB, fun κ hκ hn => let ⟨s', hs'⟩ := h1 κ hκ hn; ⟨s', mem_univ _, hs'⟩⟩).stable

lemma StableIn.bindTame [TopologicalSpace α] (h : StableIn l C K d) (hK : K.Countable) {G : S → ℝ → X → α}
    (hG : ∀ s ∈ K, TameOn l {κ ∈ C | ∀ᶠ x in l κ, d κ x = s} (G s)) : TameOn l C fun κ x => G (d κ x) κ x := by
  obtain ⟨B, hB, h⟩ := h
  choose! B' D' hB' hD' hG using hG
  refine ⟨B ∪ ⋃ s ∈ K, B' s, ⋃ s ∈ K, D' s, hB.union (hK.biUnion hB'), hK.biUnion hD', fun κ hκ hn => ?_⟩
  obtain ⟨s, hsK, hs⟩ := h κ hκ fun h => hn (.inl h)
  obtain ⟨y, hy, hy'⟩ := hG s hsK κ ⟨hκ, hs⟩ fun h => hn (.inr (mem_iUnion₂.2 ⟨s, hsK, h⟩))
  exact ⟨y, mem_iUnion₂.2 ⟨s, hsK, hy⟩, hy'.congr' (hs.mono fun x hx => by change G s κ x = G (d κ x) κ x; rw [hx])⟩

end StableIn

/-- **The cuts in the band are stable**, and points of `𝓔`. -/
def CutsBand (l : ℝ → Filter X) (C : Set ℝ) (u v : ℝ) (𝓔 : Set ℝ) (A : ℝ → X → Finset ℝ) : Prop :=
  StableIn l C {F : Finset ℝ | (F : Set ℝ) ⊆ 𝓔} fun κ x => bandF u v (A κ x)

variable {A A' : ℝ → X → Finset ℝ}

lemma CutsBand.mono (h : CutsBand l C u v 𝓔 A) (hC : C' ⊆ C) : CutsBand l C' u v 𝓔 A := StableIn.mono h hC

lemma CutsBand.congr (h : CutsBand l C u v 𝓔 A) (he : ∀ κ ∈ C, ∀ᶠ x in l κ, A κ x = A' κ x) : CutsBand l C u v 𝓔 A' :=
  StableIn.congr h fun κ hκ => (he κ hκ).mono fun x hx => by rw [hx]

lemma bandF_biUnion {ι : Type*} (N : Finset ι) (f : ι → Finset ℝ) :
    bandF u v (N.biUnion f) = N.biUnion fun i => bandF u v (f i) := by
  classical
  ext c
  simp only [mem_bandF, Finset.mem_biUnion]
  constructor
  · rintro ⟨⟨i, hi, hc⟩, h⟩; exact ⟨i, hi, hc, h⟩
  · rintro ⟨i, hi, hc, h⟩; exact ⟨⟨i, hi, hc⟩, h⟩

/-- A union over a fixed finite set. -/
lemma CutsBand.biUnion {ι : Type*} (N : Finset ι) {A : ι → ℝ → X → Finset ℝ} (h : ∀ i ∈ N, CutsBand l C u v 𝓔 (A i)) :
    CutsBand l C u v 𝓔 fun κ x => N.biUnion fun i => A i κ x := by
  classical
  have h1 := StableIn.pi (d := fun (i : N) κ x => bandF u v (A i κ x)) fun i => h i i.2
  refine (h1.map (g := fun T : N → Finset ℝ => N.attach.biUnion T) fun T hT => ?_).congr
    fun κ _ => Eventually.of_forall fun x => ?_
  · intro a ha
    obtain ⟨i, -, ha⟩ := Finset.mem_biUnion.1 (Finset.mem_coe.1 ha)
    exact hT i ha
  · rw [bandF_biUnion]
    ext a; simp

/-- The input cuts of an anchor whose neighbourhood is the image of a fixed finite set of positions. -/
lemma CutsBand.window {Z : Type*} {V : ℝ → X → Type} [∀ κ x, DecidableEq (V κ x)] {N : Finset Z} {f : ∀ κ x, Z → V κ x}
    {nb : ∀ κ x, Finset (V κ x)} (hnb : ∀ κ ∈ C, ∀ᶠ x in l κ, nb κ x = N.image (f κ x)) {S : ∀ κ x, V κ x → Finset ℝ}
    (h : ∀ z ∈ N, CutsBand l C u v 𝓔 fun κ x => S κ x (f κ x z)) :
    CutsBand l C u v 𝓔 fun κ x => (nb κ x).biUnion (S κ x) :=
  (CutsBand.biUnion N h).congr fun κ hκ => (hnb κ hκ).mono fun x hx => by
    rw [hx]; ext a; simp

/-- The energies which are midpoints of their input cell. -/
def OwnMid (l : ℝ → Filter X) (C : Set ℝ) (u v : ℝ) (A : ℝ → X → Finset ℝ) (e : ℝ) : Set ℝ :=
  {κ ∈ C | ∀ᶠ x in l κ, mid u v (bandF u v (A κ x)) e = e}

lemma mids_mem (h𝓔 : Energies u v 𝓔) {F : Finset ℝ} (hF : (F : Set ℝ) ⊆ 𝓔) {m : ℝ} (hm : m ∈ mids u v F) : m ∈ 𝓔 := by
  obtain ⟨h, -, rfl⟩ := Finset.mem_image.1 hm
  exact mid_mem h𝓔.left h𝓔.right h𝓔.half hF h

section Step

variable [∀ κ, NeBot (l κ)] {Ω V : ℝ → X → Type} {R : Type} {L : ∀ κ x, LayerStep (Ω κ x) (V κ x) R} {ω : ∀ κ x, Ω κ x}
  {S : ∀ κ x, V κ x → Finset ℝ} {r : ∀ κ x, ℝ → V κ x → R} {c : ∀ κ x, V κ x}

/-- **The cuts of an anchor are stable** if the input cuts are, and if for each energy `e ∈ 𝓔` of the band the cuts added with the
records at `e` are; this is needed only where `e` is the midpoint of its input cell. -/
theorem CutsBand.anc (h𝓔 : Energies u v 𝓔)
    (hL : ∀ κ ∈ C, ∀ᶠ x in l κ, StepReads (L κ x) ∧ NodeConst (S κ x) (r κ x))
    (hI : CutsBand l C u v 𝓔 fun κ x => ((L κ x).nb (c κ x)).biUnion (S κ x))
    (hsub : ∀ e ∈ 𝓔, e ∈ Ioo u v → CutsBand l (OwnMid l C u v (fun κ x => ((L κ x).nb (c κ x)).biUnion (S κ x)) e) u v 𝓔
      fun κ x => (L κ x).sub (c κ x) (ω κ x) (r κ x e) (cellOf (((L κ x).nb (c κ x)).biUnion (S κ x)) e)) :
    CutsBand l C u v 𝓔 fun κ x => ancCuts (L κ x) (ω κ x) (S κ x) (r κ x) (c κ x) := by
  classical
  obtain ⟨I, hIe⟩ : ∃ I : ℝ → X → Finset ℝ, I = fun κ x => ((L κ x).nb (c κ x)).biUnion (S κ x) := ⟨_, rfl⟩
  have hIx : ∀ κ x, ((L κ x).nb (c κ x)).biUnion (S κ x) = I κ x := fun κ x => by rw [hIe]
  simp only [hIx] at hI hsub
  let U : ℝ → ℝ → X → Finset ℝ := fun e κ x => bandF u v ((L κ x).sub (c κ x) (ω κ x) (r κ x e) (cellOf (I κ x) e))
  have hform : ∀ κ ∈ C, ∀ᶠ x in l κ, bandF u v (I κ x) ∪ (mids u v (bandF u v (I κ x))).biUnion (fun m =>
      (U m κ x).filter fun p => mid u v (bandF u v (I κ x)) p = m) =
      bandF u v (ancCuts (L κ x) (ω κ x) (S κ x) (r κ x) (c κ x)) := fun κ hκ => (hL κ hκ).mono fun x hx => by
    rw [bandF_ancCuts hx.1 hx.2, hIx]
  refine StableIn.congr ?_ hform
  refine StableIn.bind hI (countable_finsets h𝓔.cnt) (G := fun F κ x => F ∪ (mids u v F).biUnion fun m =>
    (U m κ x).filter fun p => mid u v F p = m) fun F₀ hF₀ => ?_
  have h1 : StableIn l {κ ∈ C | ∀ᶠ x in l κ, bandF u v (I κ x) = F₀} {T : mids u v F₀ → Finset ℝ | ∀ m, (T m : Set ℝ) ⊆ 𝓔}
      fun κ x m => U m κ x := by
    refine StableIn.pi (K := {F : Finset ℝ | (F : Set ℝ) ⊆ 𝓔}) (d := fun (m : mids u v F₀) κ x => U m κ x) fun m => ?_
    rcases eq_empty_or_nonempty {κ ∈ C | ∀ᶠ x in l κ, bandF u v (I κ x) = F₀} with h | ⟨κ₀, h⟩
    · rw [h]; exact ⟨∅, countable_empty, fun κ hκ => absurd hκ (notMem_empty κ)⟩
    · obtain ⟨x₀, hx₀⟩ := h.2.exists
      obtain ⟨h2, h3⟩ := mids_spec h𝓔.lt (fun c hc => (mem_bandF.1 (hx₀.symm ▸ hc)).2) m.2
      exact (hsub m (mids_mem h𝓔 hF₀ m.2) h2).mono fun κ hκ => ⟨hκ.1, hκ.2.mono fun x hx => by rw [hx]; exact h3⟩
  refine (h1.map (g := fun T : mids u v F₀ → Finset ℝ => F₀ ∪ (mids u v F₀).attach.biUnion fun m =>
    (T m).filter fun p => mid u v F₀ p = m) fun T hT => ?_).congr fun κ _ => Eventually.of_forall fun x => ?_
  · intro a ha
    rcases Finset.mem_union.1 (Finset.mem_coe.1 ha) with ha | ha
    · exact hF₀ ha
    · obtain ⟨m, -, ha⟩ := Finset.mem_biUnion.1 ha
      exact hT m (Finset.mem_filter.1 ha).1
  · ext a; simp; tauto

omit [∀ κ, NeBot (l κ)] in
/-- **The representative energy is stable**: a point of `𝓔` in the band, its own midpoint, and not a cut. -/
theorem CutsBand.rep (h𝓔 : Energies u v 𝓔) {A : ℝ → X → Finset ℝ} (h : CutsBand l C u v 𝓔 A) {e : ℝ} (he : e ∈ Ioo u v) :
    StableIn l C (𝓔 ∩ Ioo u v) fun κ x => mid u v (bandF u v (A κ x)) e :=
  StableIn.map h (K' := 𝓔 ∩ Ioo u v) (g := fun F => mid u v F e) fun _ hF =>
    ⟨mid_mem h𝓔.left h𝓔.right h𝓔.half hF e, (mid_cell he.1 he.2.le).1⟩

end Step

end Family

end

end Anderson3D.PrefixCommit
