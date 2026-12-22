import Anderson3D.PrefixTree

/-!
# Cut sets, cells and representative energies

The stored run keeps at every site a finite set of energy cuts, and one record for each cell.  With dyadic cuts
and midpoints all these energies lie in one countable set `𝔻`.

* `StableOn.bind_of_mem`: a stable value in a countable set may be used in the next rule;
* `StableOn.biUnion`: cuts added at each point of a stable finite set;
* `TameOn.at_stable`: the record at a stable representative energy;
* `mid`, `mid_mem`, `mid_congr`: the midpoint of a cell inside the band; it depends on the cuts in the band only;
* `dyad`, `mid_mem_dyad`: the dyadic points of the band, which form such a set `𝔻`;
* `tame_layers`: if every layer has these forms, all cut sets are stable and all records are tame.

In applications `cut` means the cuts **inside the band `(u, v)`**: cuts outside need not be stable and are not
read by the records inside.

No `sorry`, no custom axioms.
-/

namespace Anderson3D.PrefixTree

open Filter Topology Set

variable {X : Type*} {l : ℝ → Filter X} {C : Set ℝ} {S S' α : Type*}

/-- `StableOn.bind` for a value in a countable part of a type which need not be countable. -/
theorem StableOn.bind_of_mem [∀ κ, NeBot (l κ)] {d : ℝ → X → S} (h : StableOn l C d) {K : Set S}
    (hK : K.Countable) (hd : ∀ κ ∈ C, ∀ᶠ x in l κ, d κ x ∈ K) {G : S → ℝ → X → S'}
    (hG : ∀ s ∈ K, StableOn l {κ ∈ C | ∀ᶠ x in l κ, d κ x = s} (G s)) :
    StableOn l C fun κ x => G (d κ x) κ x := by
  obtain ⟨B, hB, h⟩ := h
  choose! B' hB' hG using hG
  refine ⟨B ∪ ⋃ s ∈ K, B' s, hB.union (hK.biUnion hB'), fun κ hκ hn => ?_⟩
  obtain ⟨s, hs⟩ := h κ hκ fun h => hn (.inl h)
  have hsK : s ∈ K := by
    obtain ⟨x, h1, h2⟩ := (hs.and (hd κ hκ)).exists
    exact h1 ▸ h2
  obtain ⟨s', hs'⟩ := hG s hsK κ ⟨hκ, hs⟩ fun h => hn (.inr (mem_iUnion₂.2 ⟨s, hsK, h⟩))
  exact ⟨s', by filter_upwards [hs, hs'] with x h1 h2; rw [h1, h2]⟩

/-- A tame value at a stable argument from a countable set. -/
theorem TameOn.at_stable [∀ κ, NeBot (l κ)] [TopologicalSpace α] {d : ℝ → X → S} (h : StableOn l C d)
    {K : Set S} (hK : K.Countable) (hd : ∀ κ ∈ C, ∀ᶠ x in l κ, d κ x ∈ K) {G : S → ℝ → X → α}
    (hG : ∀ s ∈ K, TameOn l C (G s)) : TameOn l C fun κ x => G (d κ x) κ x := by
  obtain ⟨B, hB, h⟩ := h
  choose! B' D' hB' hD' hG using hG
  refine ⟨B ∪ ⋃ s ∈ K, B' s, ⋃ s ∈ K, D' s, hB.union (hK.biUnion hB'), hK.biUnion hD', fun κ hκ hn => ?_⟩
  obtain ⟨s, hs⟩ := h κ hκ fun h => hn (.inl h)
  have hsK : s ∈ K := by
    obtain ⟨x, h1, h2⟩ := (hs.and (hd κ hκ)).exists
    exact h1 ▸ h2
  obtain ⟨y, hy, hy'⟩ := hG s hsK κ hκ fun h => hn (.inr (mem_iUnion₂.2 ⟨s, hsK, h⟩))
  exact ⟨y, mem_iUnion₂.2 ⟨s, hsK, hy⟩, hy'.congr' (hs.mono fun x hx => by change G s κ x = G (d κ x) κ x; rw [hx])⟩

lemma countable_finsets {𝔻 : Set S} (h : 𝔻.Countable) : {F : Finset S | (F : Set S) ⊆ 𝔻}.Countable := by
  have h1 := Set.countable_ofPred_finite_subset h
  refine (h1.preimage Finset.coe_injective).mono fun F hF => ?_
  exact ⟨F.finite_toSet, hF⟩

/-- **Cuts added at each point of a stable finite set are stable.** -/
theorem StableOn.biUnion [∀ κ, NeBot (l κ)] [DecidableEq S'] {F : ℝ → X → Finset S} (h : StableOn l C F)
    {𝔻 : Set S} (h𝔻 : 𝔻.Countable) (hF : ∀ κ ∈ C, ∀ᶠ x in l κ, (F κ x : Set S) ⊆ 𝔻)
    {G : S → ℝ → X → Finset S'} (hG : ∀ s ∈ 𝔻, StableOn l C (G s)) :
    StableOn l C fun κ x => (F κ x).biUnion fun s => G s κ x := by
  refine h.bind_of_mem (countable_finsets h𝔻) hF (G := fun F₀ κ x => F₀.biUnion fun s => G s κ x)
    fun F₀ hF₀ => ?_
  have h1 : StableOn l C fun κ x => fun s : F₀ => G s κ x := StableOn.pi fun s => hG s (hF₀ s.2)
  refine ((h1.map fun T : F₀ → Finset S' => F₀.attach.biUnion T).mono fun _ hκ => hκ.1).congr
    fun κ _ => Eventually.of_forall fun x => ?_
  ext a
  simp

/-! ## Midpoints -/

/-- Lower end of the cell of `E` in the band `(u, v)`. -/
noncomputable def cellLo (u : ℝ) (F : Finset ℝ) (E : ℝ) : ℝ :=
  (insert u (F.filter (· < E))).max' (Finset.insert_nonempty _ _)

/-- Upper end of the cell of `E` in the band `(u, v)`. -/
noncomputable def cellHi (v : ℝ) (F : Finset ℝ) (E : ℝ) : ℝ :=
  (insert v (F.filter (E ≤ ·))).min' (Finset.insert_nonempty _ _)

/-- **Representative energy**: the midpoint of the cell of `E` in the band. -/
noncomputable def mid (u v : ℝ) (F : Finset ℝ) (E : ℝ) : ℝ := (cellLo u F E + cellHi v F E) / 2

/-- The representative lies in every set which contains the ends of the band and the cuts and is closed under
taking midpoints, for example the dyadic points of the band. -/
theorem mid_mem {u v : ℝ} {𝔻 : Set ℝ} (hu : u ∈ 𝔻) (hv : v ∈ 𝔻) (hm : ∀ a ∈ 𝔻, ∀ b ∈ 𝔻, (a + b) / 2 ∈ 𝔻)
    {F : Finset ℝ} (hF : (F : Set ℝ) ⊆ 𝔻) (E : ℝ) : mid u v F E ∈ 𝔻 := by
  refine hm _ ?_ _ ?_
  · rcases Finset.mem_insert.1 ((insert u (F.filter (· < E))).max'_mem (Finset.insert_nonempty _ _)) with h | h
    · unfold cellLo; rw [h]; exact hu
    · exact hF (Finset.mem_filter.1 h).1
  · rcases Finset.mem_insert.1 ((insert v (F.filter (E ≤ ·))).min'_mem (Finset.insert_nonempty _ _)) with h | h
    · unfold cellHi; rw [h]; exact hv
    · exact hF (Finset.mem_filter.1 h).1

/-- For an energy of the band which is not a cut, the midpoint lies in the band and in the same cell, and is not
a cut. -/
theorem mid_spec {u v E : ℝ} {F : Finset ℝ} (hE : E ∈ Ioo u v) (hn : E ∉ F) :
    mid u v F E ∈ Ioo u v ∧ mid u v F E ∉ F ∧ ∀ c ∈ F, (c < E ↔ c < mid u v F E) := by
  have h1 : u ≤ cellLo u F E := Finset.le_max' _ _ (Finset.mem_insert_self _ _)
  have h2 : cellHi v F E ≤ v := Finset.min'_le _ _ (Finset.mem_insert_self _ _)
  have h3 : cellLo u F E < E := by
    refine (Finset.max'_lt_iff _ _).2 fun c hc => ?_
    rcases Finset.mem_insert.1 hc with rfl | h
    · exact hE.1
    · exact (Finset.mem_filter.1 h).2
  have h4 : E < cellHi v F E := by
    refine (Finset.lt_min'_iff _ _).2 fun c hc => ?_
    rcases Finset.mem_insert.1 hc with rfl | h
    · exact hE.2
    · exact lt_of_le_of_ne (Finset.mem_filter.1 h).2 fun h' => hn (h' ▸ (Finset.mem_filter.1 h).1)
  have h5 : ∀ c ∈ F, c < E → c ≤ cellLo u F E := fun c hc h =>
    Finset.le_max' _ _ (Finset.mem_insert_of_mem (Finset.mem_filter.2 ⟨hc, h⟩))
  have h6 : ∀ c ∈ F, E ≤ c → cellHi v F E ≤ c := fun c hc h =>
    Finset.min'_le _ _ (Finset.mem_insert_of_mem (Finset.mem_filter.2 ⟨hc, h⟩))
  have h7 : cellLo u F E < mid u v F E := by unfold mid; linarith
  have h8 : mid u v F E < cellHi v F E := by unfold mid; linarith
  refine ⟨⟨by linarith, by linarith⟩, fun hc => ?_, fun c hc => ⟨fun h => (h5 c hc h).trans_lt h7, fun h => ?_⟩⟩
  · rcases lt_or_ge (mid u v F E) E with h | h
    · linarith [h5 _ hc h]
    · linarith [h6 _ hc h]
  · by_contra h'
    linarith [h6 c hc (not_lt.1 h')]

/-- Cuts outside the band do not change the representative of an energy in the band. -/
theorem mid_congr {u v E : ℝ} (hE : E ∈ Ioo u v) {F F' : Finset ℝ}
    (h : ∀ c ∈ Ioo u v, (c ∈ F ↔ c ∈ F')) : mid u v F E = mid u v F' E := by
  have key : ∀ F F' : Finset ℝ, (∀ c ∈ Ioo u v, (c ∈ F ↔ c ∈ F')) →
      cellLo u F E ≤ cellLo u F' E ∧ cellHi v F' E ≤ cellHi v F E := fun F F' h => by
    constructor
    · refine (Finset.max'_le_iff _ _).2 fun c hc => ?_
      rcases Finset.mem_insert.1 hc with rfl | hc
      · exact Finset.le_max' _ _ (Finset.mem_insert_self _ _)
      obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hc
      rcases le_or_gt c u with h3 | h3
      · exact h3.trans (Finset.le_max' _ _ (Finset.mem_insert_self _ _))
      · exact Finset.le_max' _ _ (Finset.mem_insert_of_mem
          (Finset.mem_filter.2 ⟨(h c ⟨h3, h2.trans hE.2⟩).1 h1, h2⟩))
    · refine (Finset.le_min'_iff _ _).2 fun c hc => ?_
      rcases Finset.mem_insert.1 hc with rfl | hc
      · exact Finset.min'_le _ _ (Finset.mem_insert_self _ _)
      obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hc
      rcases le_or_gt v c with h3 | h3
      · exact (Finset.min'_le _ _ (Finset.mem_insert_self _ _)).trans h3
      · exact Finset.min'_le _ _ (Finset.mem_insert_of_mem
          (Finset.mem_filter.2 ⟨(h c ⟨hE.1.trans_le h2, h3⟩).1 h1, h2⟩))
  obtain ⟨a, b⟩ := key F F' h
  obtain ⟨a', b'⟩ := key F' F fun c hc => (h c hc).symm
  unfold mid
  rw [le_antisymm a a', le_antisymm b' b]

/-- The dyadic points for the band `(u, v)`. -/
def dyad (u v : ℝ) : Set ℝ := range fun p : ℤ × ℕ => u + (v - u) * (p.1 / 2 ^ p.2)

lemma countable_dyad (u v : ℝ) : (dyad u v).Countable := countable_range _

lemma left_mem_dyad (u v : ℝ) : u ∈ dyad u v := ⟨(0, 0), by simp⟩

lemma right_mem_dyad (u v : ℝ) : v ∈ dyad u v := ⟨(1, 0), by simp⟩

lemma half_mem_dyad {u v a b : ℝ} (ha : a ∈ dyad u v) (hb : b ∈ dyad u v) : (a + b) / 2 ∈ dyad u v := by
  obtain ⟨⟨i, m⟩, rfl⟩ := ha
  obtain ⟨⟨j, n⟩, rfl⟩ := hb
  refine ⟨(i * 2 ^ n + j * 2 ^ m, m + n + 1), ?_⟩
  push_cast
  field_simp
  ring

/-- Midpoints of cells with dyadic cuts are dyadic; an energy which is not dyadic is never a cut. -/
theorem mid_mem_dyad {u v : ℝ} {F : Finset ℝ} (hF : (F : Set ℝ) ⊆ dyad u v) (E : ℝ) :
    mid u v F E ∈ dyad u v :=
  mid_mem (left_mem_dyad u v) (right_mem_dyad u v) (fun _ ha _ hb => half_mem_dyad ha hb) hF E

/-! ## The layers -/

/-- **A run in layers with cuts and records.**  In layer `n + 1`, at the position `z`:

* the cuts are those of the neighbours, `I`, and the cuts `sub n z e` added at one energy `e` of each cell
  (`reps I` is the list of these energies);
* the record for the energy `E` is `val n z E e`, computed at the representative `e = pt F E` for the new cuts.

If the rules turn tame records into stable cuts from `𝔻` and tame records, then all cuts are stable and all
records are tame, for all layers, positions and energies `E ∈ 𝔼`.  In applications `𝔼` is `𝔻` together with one
energy which is not in `𝔻`. -/
theorem tame_layers [∀ κ, NeBot (l κ)] {Z : Type*} {A : ℕ → Type*} [∀ n, TopologicalSpace (A n)] {𝔻 : Set ℝ}
    (h𝔻 : 𝔻.Countable) {reps : Finset ℝ → Finset ℝ} (hreps : ∀ F : Finset ℝ, (F : Set ℝ) ⊆ 𝔻 → (reps F : Set ℝ) ⊆ 𝔻)
    {𝔼 : Set ℝ} {pt : Finset ℝ → ℝ → ℝ}
    (hpt : ∀ F : Finset ℝ, (F : Set ℝ) ⊆ 𝔻 → ∀ E ∈ 𝔼, pt F E ∈ 𝔻) (N : ℕ → Z → Finset Z)
    {cut : ℕ → Z → ℝ → X → Finset ℝ} {rec : ∀ n, ℝ → Z → ℝ → X → A n}
    {sub : ℕ → Z → ℝ → ℝ → X → Finset ℝ} {val : ∀ n, Z → ℝ → ℝ → ℝ → X → A (n + 1)}
    (hc0 : ∀ z, StableOn l C (cut 0 z) ∧ ∀ κ ∈ C, ∀ᶠ x in l κ, (cut 0 z κ x : Set ℝ) ⊆ 𝔻)
    (hr0 : ∀ z, ∀ E ∈ 𝔼, TameOn l C (rec 0 E z))
    (hcut : ∀ n z, ∀ κ ∈ C, ∀ᶠ x in l κ, cut (n + 1) z κ x = ((N n z).biUnion fun w => cut n w κ x) ∪
      (reps ((N n z).biUnion fun w => cut n w κ x)).biUnion fun e => sub n z e κ x)
    (hrec : ∀ n z, ∀ E ∈ 𝔼, ∀ κ ∈ C, ∀ᶠ x in l κ,
      rec (n + 1) E z κ x = val n z E (pt (cut (n + 1) z κ x) E) κ x)
    (hsub : ∀ n z, (∀ w, ∀ E ∈ 𝔼, TameOn l C (rec n E w)) → ∀ e ∈ 𝔻,
      StableOn l C (sub n z e))
    (hsub𝔻 : ∀ n z, ∀ κ ∈ C, ∀ᶠ x in l κ, ∀ e ∈ 𝔻, (sub n z e κ x : Set ℝ) ⊆ 𝔻)
    (hval : ∀ n z, (∀ w, ∀ E ∈ 𝔼, TameOn l C (rec n E w)) → ∀ E ∈ 𝔼, ∀ e ∈ 𝔻, TameOn l C (val n z E e))
    (n : ℕ) : (∀ z, StableOn l C (cut n z) ∧ ∀ κ ∈ C, ∀ᶠ x in l κ, (cut n z κ x : Set ℝ) ⊆ 𝔻) ∧
      ∀ z, ∀ E ∈ 𝔼, TameOn l C (rec n E z) := by
  induction n with
  | zero => exact ⟨hc0, hr0⟩
  | succ n ih =>
    obtain ⟨ihc, ihr⟩ := ih
    have key : ∀ z, StableOn l C (cut (n + 1) z) ∧ ∀ κ ∈ C, ∀ᶠ x in l κ, (cut (n + 1) z κ x : Set ℝ) ⊆ 𝔻 := by
      intro z
      set I : ℝ → X → Finset ℝ := fun κ x => (N n z).biUnion fun w => cut n w κ x
      have hI : StableOn l C I := by
        have h1 : StableOn l C fun κ x => fun w : N n z => cut n w κ x := StableOn.pi fun w => (ihc w).1
        refine (h1.map fun T : N n z → Finset ℝ => (N n z).attach.biUnion T).congr
          fun κ _ => Eventually.of_forall fun x => ?_
        ext a
        simp [I]
      have hI𝔻 : ∀ κ ∈ C, ∀ᶠ x in l κ, (I κ x : Set ℝ) ⊆ 𝔻 := fun κ hκ => by
        have h1 : ∀ᶠ x in l κ, ∀ w ∈ N n z, (cut n w κ x : Set ℝ) ⊆ 𝔻 :=
          (Filter.eventually_all_finset (N n z)).2 fun w _ => (ihc w).2 κ hκ
        filter_upwards [h1] with x hx a ha
        obtain ⟨w, hw, ha⟩ := Finset.mem_biUnion.1 (Finset.mem_coe.1 ha)
        exact hx w hw ha
      have hsub' := hsub n z ihr
      have hR𝔻 : ∀ κ ∈ C, ∀ᶠ x in l κ, (reps (I κ x) : Set ℝ) ⊆ 𝔻 := fun κ hκ =>
        (hI𝔻 κ hκ).mono fun x hx => hreps _ hx
      have h2 : StableOn l C fun κ x => (reps (I κ x)).biUnion fun e => sub n z e κ x :=
        (hI.map reps).biUnion h𝔻 hR𝔻 hsub'
      refine ⟨((hI.prodMk h2).map fun p => p.1 ∪ p.2).congr fun κ hκ => (hcut n z κ hκ).mono fun x hx => hx.symm,
        ?_⟩
      intro κ hκ
      filter_upwards [hcut n z κ hκ, hI𝔻 κ hκ, hR𝔻 κ hκ, hsub𝔻 n z κ hκ] with x h3 h4 h5 h6 a ha
      rw [h3] at ha
      rcases Finset.mem_union.1 (Finset.mem_coe.1 ha) with ha | ha
      · exact h4 ha
      · obtain ⟨e, he, ha⟩ := Finset.mem_biUnion.1 ha
        exact h6 e (h5 he) ha
    refine ⟨key, fun z E hE => ?_⟩
    refine (TameOn.at_stable (G := fun e κ x => val n z E e κ x) ((key z).1.map fun F => pt F E) h𝔻
      (fun κ hκ => ((key z).2 κ hκ).mono fun x hx => hpt _ hx E hE) fun e he => hval n z ihr E hE e he).congr
        fun κ hκ => (hrec n z E hE κ hκ).mono fun x hx => hx.symm

end Anderson3D.PrefixTree
