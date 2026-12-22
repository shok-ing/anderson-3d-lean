import Anderson3D.PrefixGreenTile
import Anderson3D.PrefixLimTile

/-!
# The trimmed box in a chart

`trimBox B st` removes from the box `B` the sites whose class of distance zero leaves `B`, or touches the outside of `B`. The
distance is a graph distance on the whole torus, but a class can leave `B` only through an edge at a site of `B`. So the trimmed
box is a function of finitely many discrete data in a chart which covers `B` and its neighbours.

* `TrimIn` : this function, `mem_trimBox_chart` : it is `trimBox`. The chart need not be injective.
* `stableOn_trim` : hence membership in the trimmed box is eventually constant, if the box, the terminal sites in it and the adjacency
  in the chart are; `stableOn_trim_init` : the same for the entering state of a stored trial, hypothesis `hQ` of `tame_entryG`.
* `mem_pad_chart`, `stableOn_pad` : the same for `zeroClassPad`, the padding of the boxes of the clearing step.
* `stable_adj_red`, `cover_nbr` : the adjacency and the covering for the charts `z ↦ c + z`.
-/

namespace Anderson3D.PrefixZero

open Filter Topology Set
open Anderson3D Anderson3D.StageState Anderson3D.OrdinaryTile Anderson3D.ResetGeom Anderson3D.PrefixTree Anderson3D.GapLoc
open Anderson3D.PrefixGreen
open Anderson3D.StageTrans (zeroClassPad)
open AndersonTools

noncomputable section

variable {n : Type*}

/-- An edge of length zero. -/
def ZeroEdge (tm : n → Bool) (adj : n → n → Bool) (a b : n) : Prop := adj a b = true ∧ (tm a = true ∨ tm b = true)

/-- Membership in the trimmed box, from the box, its terminal sites and the adjacency. -/
def TrimIn (q : (n → Bool) × (n → Bool) × (n → n → Bool)) (i : n) : Prop :=
  q.1 i = true ∧ ∀ j, Relation.ReflTransGen (ZeroEdge q.2.1 q.2.2) i j → ∀ k, q.2.2 j k = true → q.1 k = true

section Chart

variable {L : ℕ} [NeZero L] {f : n → Torus3D L} {B : Finset (Torus3D L)} {st : GlobalStageState L}

/-- The discrete data in the chart. -/
def trimData (f : n → Torus3D L) (B : Finset (Torus3D L)) (st : GlobalStageState L) :
    (n → Bool) × (n → Bool) × (n → n → Bool) :=
  (fun i => decide (f i ∈ B), fun i => decide (f i ∈ B ∧ (st.site (f i)).kind = .terminal), fun i j => decide (torusAdj L (f i) (f j)))

lemma eq_of_dist_zero {x y : Torus3D L} (h : torusL1Dist L x y = 0) : x = y := by
  unfold torusL1Dist at h
  exact funext fun i => (zmodDist_eq_zero_iff _ _).1 (Finset.sum_eq_zero_iff.1 h i (Finset.mem_univ i))

lemma mem_term_iff {x : Torus3D L} : x ∈ st.terminalSet ∩ B ↔ x ∈ B ∧ (st.site x).kind = .terminal := by
  simp only [Finset.mem_inter, GlobalStageState.terminalSet, Finset.mem_filter, Finset.mem_univ, true_and]
  exact and_comm

/-- A chain of edges of length zero has length zero. -/
lemma dist_zero_of_edges (hL : 3 ≤ L) {T : Finset (Torus3D L)} {tm : n → Bool} {adj : n → n → Bool}
    (htm : ∀ i, tm i = true → f i ∈ T) (hadj : ∀ i j, adj i j = true → torusAdj L (f i) (f j)) {i j : n}
    (h : Relation.ReflTransGen (ZeroEdge tm adj) i j) : collapsedDist L T (f i) (f j) = 0 := by
  induction h with
  | refl => exact collapsedDist_self L _ _
  | @tail b c _ hbc ih =>
    obtain ⟨h1, h2⟩ := hbc
    have h3 := collapsedDist_eq_zero_of_adj_terminal T (hadj _ _ h1) (h2.imp (htm _) (htm _))
    exact le_antisymm ((collapsedDist_triangle hL _ (f i) (f b) (f c)).trans (by rw [ih, h3, add_zero]))
      (collapsedDist_nonneg L _ _ _)

lemma dist_zero_of_chain (hL : 3 ≤ L) {i j : n}
    (h : Relation.ReflTransGen (ZeroEdge (trimData f B st).2.1 (trimData f B st).2.2) i j) :
    collapsedDist L (st.terminalSet ∩ B) (f i) (f j) = 0 :=
  dist_zero_of_edges hL (fun _ h => mem_term_iff.2 (of_decide_eq_true h)) (fun _ _ h => of_decide_eq_true h) h

/-- A path of length zero from a good site stays in the chart. -/
lemma chain_of_path (hcov : ∀ z ∈ B, ∀ w, torusAdj L z w → ∃ k, f k = w) {i : n} (hi : TrimIn (trimData f B st) i) {w : Torus3D L} :
    ∀ (p : List (Torus3D L)) (j : n), f j ∈ B →
      Relation.ReflTransGen (ZeroEdge (trimData f B st).2.1 (trimData f B st).2.2) i j →
      IsTorusPathBetween L (f j) w p → collapsedLenNat (st.terminalSet ∩ B) p = 0 →
      ∃ k, f k = w ∧ f k ∈ B ∧ Relation.ReflTransGen (ZeroEdge (trimData f B st).2.1 (trimData f B st).2.2) i k := by
  intro p
  induction p with
  | nil => intro j _ _ hp; exact hp.1.elim
  | cons a p ih =>
    intro j hj hc hp h0
    obtain ⟨h1, h2, h3⟩ := hp
    have ha : a = f j := Option.some.inj h2
    subst ha
    cases p with
    | nil => exact ⟨j, Option.some.inj h3, hj, hc⟩
    | cons b r =>
      obtain ⟨h4, h5⟩ := h1
      simp only [collapsedLenNat, Nat.add_eq_zero_iff] at h0
      obtain ⟨h6, h7⟩ := h0
      have h8 : f j ∈ st.terminalSet ∩ B ∨ b ∈ st.terminalSet ∩ B := by
        by_contra h; rw [ite_eq_right h] at h6; exact one_ne_zero h6
      obtain ⟨k, rfl⟩ := hcov _ hj b h4
      have hk : f k ∈ B := of_decide_eq_true (hi.2 j hc k (decide_eq_true h4))
      refine ih k hk (hc.tail ⟨decide_eq_true h4, h8.imp (fun h => decide_eq_true (mem_term_iff.1 h))
        fun h => decide_eq_true (mem_term_iff.1 h)⟩) ⟨h5, rfl, ?_⟩ h7
      rw [← h3, List.getLast?_cons_cons]

/-- **The trimmed box in a chart** which covers the neighbours of the box. -/
theorem mem_trimBox_chart (hL : 3 ≤ L) (hcov : ∀ z ∈ B, ∀ w, torusAdj L z w → ∃ k, f k = w) (i : n) :
    f i ∈ trimBox B st ↔ TrimIn (trimData f B st) i := by
  rw [GapLoc.mem_trimBox]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨decide_eq_true h1, fun j hj k hk => decide_eq_true ?_⟩
    exact h2 (f j) (dist_zero_of_chain hL hj) (f k) (le_of_eq (of_decide_eq_true hk))
  · intro h
    have hi : f i ∈ B := of_decide_eq_true h.1
    refine ⟨hi, fun w hw v hv => ?_⟩
    obtain ⟨p, hp, hlen⟩ := exists_path_eq_collapsedDistNat hL (st.terminalSet ∩ B) (f i) w
    have h0 : collapsedLenNat (st.terminalSet ∩ B) p = 0 := by
      rw [hlen]; unfold collapsedDist at hw; exact_mod_cast hw
    obtain ⟨k, rfl, hk, hc⟩ := chain_of_path hcov h p i hi .refl hp h0
    rcases Nat.lt_or_ge (torusL1Dist L (f k) v) 1 with h1 | h1
    · have h2 : f k = v := eq_of_dist_zero (by omega)
      exact h2 ▸ hk
    · have h2 : torusAdj L (f k) v := le_antisymm hv h1
      obtain ⟨k', rfl⟩ := hcov _ hk v h2
      exact of_decide_eq_true (h.2 k hc k' (decide_eq_true h2))

/-! ### The zero classes of a set -/

/-- Membership in the union of the zero classes that meet a set, from the set, the terminal sites and the adjacency. -/
def PadIn (q : (n → Bool) × (n → Bool) × (n → n → Bool)) (i : n) : Prop :=
  ∃ j, q.1 j = true ∧ Relation.ReflTransGen (ZeroEdge q.2.1 q.2.2) i j

/-- **The padding by zero classes in a chart** which covers it. -/
theorem mem_pad_chart (hL : 3 ≤ L) {T S : Finset (Torus3D L)} (hcov : ∀ z ∈ zeroClassPad L T S, ∃ k, f k = z) (i : n) :
    f i ∈ zeroClassPad L T S ↔
      PadIn (fun i => decide (f i ∈ S), fun i => decide (f i ∈ T), fun i j => decide (torusAdj L (f i) (f j))) i := by
  classical
  have hmem : ∀ x, x ∈ zeroClassPad L T S ↔ ∃ y ∈ S, collapsedDist L T x y = 0 := fun x => by
    unfold zeroClassPad; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro h
    obtain ⟨y, hy, h0⟩ := (hmem _).1 h
    obtain ⟨p, hp, hlen⟩ := exists_path_eq_collapsedDistNat hL T (f i) y
    have h1 : collapsedLenNat T p = 0 := by rw [hlen]; unfold collapsedDist at h0; exact_mod_cast h0
    clear hlen h0 h
    induction p generalizing i with
    | nil => exact hp.1.elim
    | cons a p ih =>
      obtain ⟨g1, g2, g3⟩ := hp
      have ha : a = f i := Option.some.inj g2
      subst ha
      cases p with
      | nil => exact ⟨i, decide_eq_true ((Option.some.inj g3 : f i = y) ▸ hy), .refl⟩
      | cons b r =>
        obtain ⟨g4, g5⟩ := g1
        simp only [collapsedLenNat, Nat.add_eq_zero_iff] at h1
        obtain ⟨g6, g7⟩ := h1
        have g8 : f i ∈ T ∨ b ∈ T := by by_contra h; rw [ite_eq_right h] at g6; exact one_ne_zero g6
        have g9 : IsTorusPathBetween L b y (b :: r) := ⟨g5, rfl, by rw [← g3, List.getLast?_cons_cons]⟩
        have g10 : collapsedDist L T b y = 0 := by
          have := collapsedDistNat_le_of_path T g9
          rw [g7] at this
          unfold collapsedDist
          exact_mod_cast Nat.le_zero.1 this
        obtain ⟨k, rfl⟩ := hcov b ((hmem b).2 ⟨y, hy, g10⟩)
        obtain ⟨j, j1, j2⟩ := ih k g9 g7
        exact ⟨j, j1, j2.head ⟨decide_eq_true g4, g8.imp (fun h => decide_eq_true h) fun h => decide_eq_true h⟩⟩
  · rintro ⟨j, h1, h2⟩
    exact (hmem _).2 ⟨f j, of_decide_eq_true h1,
      dist_zero_of_edges hL (fun _ h => of_decide_eq_true h) (fun _ _ h => of_decide_eq_true h) h2⟩

end Chart

section Stable

variable {X : Type*} {l : ℝ → Filter X} {C : Set ℝ} {L : ℝ → X → ℕ} [∀ κ x, NeZero (L κ x)]
  {f : ∀ κ x, n → Torus3D (L κ x)} {B : ∀ κ x, Finset (Torus3D (L κ x))}

/-- Membership in the trimmed box is stable, for any family of states. -/
theorem stableOn_trimBox {st : ∀ κ x, GlobalStageState (L κ x)} (hL : ∀ κ ∈ C, Tendsto (L κ) (l κ) atTop)
    (hB : StableOn l C fun κ x (i : n) => decide (f κ x i ∈ B κ x))
    (ht : StableOn l C fun κ x (i : n) => decide (f κ x i ∈ B κ x ∧ ((st κ x).site (f κ x i)).kind = .terminal))
    (hadj : StableOn l C fun κ x (i j : n) => decide (torusAdj (L κ x) (f κ x i) (f κ x j)))
    (hcov : ∀ κ ∈ C, ∀ᶠ x in l κ, ∀ z ∈ B κ x, ∀ w, torusAdj (L κ x) z w → ∃ k, f κ x k = w) :
    StableOn l C fun κ x (i : n) => decide (f κ x i ∈ trimBox (B κ x) (st κ x)) := by
  classical
  have h1 : StableOn l C fun κ x => trimData (f κ x) (B κ x) (st κ x) := hB.prodMk (ht.prodMk hadj)
  refine (h1.map fun q (i : n) => decide (TrimIn q i)).congr fun κ hκ => ?_
  filter_upwards [(hL κ hκ).eventually_ge_atTop 3, hcov κ hκ] with x h2 h3
  funext i
  exact decide_eq_decide.2 (mem_trimBox_chart h2 h3 i).symm

/-- **The trimmed box of a stored state.** -/
theorem stableOn_trim {s : ℝ → X → ℕ} {t t0 E : ℝ → X → ℝ} {rec : ∀ κ x, Torus3D (L κ x) → SiteData}
    (hL : ∀ κ ∈ C, Tendsto (L κ) (l κ) atTop) (hB : StableOn l C fun κ x (i : n) => decide (f κ x i ∈ B κ x))
    (hk : StableOn l C fun κ x (i : n) => decide (f κ x i ∈ B κ x ∧ (rec κ x (f κ x i)).kind = .terminal))
    (hadj : StableOn l C fun κ x (i j : n) => decide (torusAdj (L κ x) (f κ x i) (f κ x j)))
    (hcov : ∀ κ ∈ C, ∀ᶠ x in l κ, ∀ z ∈ B κ x, ∀ w, torusAdj (L κ x) z w → ∃ k, f κ x k = w) :
    StableOn l C fun κ x (i : n) =>
      decide (f κ x i ∈ trimBox (B κ x) (locState (B κ x) (s κ x) (t κ x) (t0 κ x) (E κ x) (rec κ x))) := by
  refine stableOn_trimBox hL hB (hk.congr fun κ _ => Eventually.of_forall fun x => ?_) hadj hcov
  funext i
  refine decide_eq_decide.2 (and_congr_right fun hi => ?_)
  simp only [locState, ite_eq_left hi]

omit [∀ κ x, NeZero (L κ x)] in
/-- The hypothesis of `stableOn_trim` on the kinds, from the kinds at the points of the chart. -/
lemma stable_term_of_kind {rec : ∀ κ x, Torus3D (L κ x) → SiteData}
    (hB : StableOn l C fun κ x (i : n) => decide (f κ x i ∈ B κ x)) (hk : StableOn l C fun κ x (i : n) => (rec κ x (f κ x i)).kind) :
    StableOn l C fun κ x (i : n) => decide (f κ x i ∈ B κ x ∧ (rec κ x (f κ x i)).kind = .terminal) :=
  ((hB.prodMk hk).map fun q (i : n) => q.1 i && decide (q.2 i = .terminal)).congr fun κ _ => Eventually.of_forall fun x => by
    funext i; simp only [Bool.decide_and]

/-- **The padding by zero classes is stable**, if the chart covers it (by the metric condition the class of a site has bounded
diameter). -/
theorem stableOn_pad {T S : ∀ κ x, Finset (Torus3D (L κ x))} (hL : ∀ κ ∈ C, Tendsto (L κ) (l κ) atTop)
    (hS : StableOn l C fun κ x (i : n) => decide (f κ x i ∈ S κ x)) (hT : StableOn l C fun κ x (i : n) => decide (f κ x i ∈ T κ x))
    (hadj : StableOn l C fun κ x (i j : n) => decide (torusAdj (L κ x) (f κ x i) (f κ x j)))
    (hcov : ∀ κ ∈ C, ∀ᶠ x in l κ, ∀ z ∈ zeroClassPad (L κ x) (T κ x) (S κ x), ∃ k, f κ x k = z) :
    StableOn l C fun κ x (i : n) => decide (f κ x i ∈ zeroClassPad (L κ x) (T κ x) (S κ x)) := by
  classical
  refine ((hS.prodMk (hT.prodMk hadj)).map fun q (i : n) => decide (PadIn q i)).congr fun κ hκ => ?_
  filter_upwards [(hL κ hκ).eventually_ge_atTop 3, hcov κ hκ] with x h2 h3
  funext i
  exact decide_eq_decide.2 (mem_pad_chart h2 h3 i).symm

end Stable

section Init

variable {X : Type*} {l : ℝ → Filter X} {C : Set ℝ} {P : ℝ → X → ScaleParams} {H : ∀ κ x, HorizonConfig (P κ x)}
  {s m : ℝ → X → ℕ} {T : ∀ κ x, TileConfig (P κ x) (H κ x) (s κ x) (m κ x)} {B : ∀ κ x, Finset (Torus3D (H κ x).L)}
  {rec : ∀ κ x, Torus3D (H κ x).L → SiteData} {mass : ∀ κ x, Torus3D (H κ x).L → ℝ} {sgn : ∀ κ x, Torus3D (H κ x).L → Bool}
  {f : ∀ κ x, n → Torus3D (H κ x).L}

/-- The entering state of a stored trial has the terminal sites of the stored state. -/
lemma trimBox_locInit {P : ScaleParams} {H : HorizonConfig P} {s m : ℕ} (T : TileConfig P H s m) (B : Finset (Torus3D H.L)) (E : ℝ)
    (rec : Torus3D H.L → SiteData) (mass : Torus3D H.L → ℝ) (sgn : Torus3D H.L → Bool) :
    trimBox B (locInit T B E rec mass sgn).curSt = trimBox B (locState B s (H.clock s) (H.clock 0) E rec) :=
  GapTrans.trimBox_congr fun x _ => preconvertStateM_kind_terminal _ _ _ _ x

/-- **The trimmed box of a stored trial**: hypothesis `hQ` of `PrefixLim.tame_entryG`. -/
theorem stableOn_trim_init (hL : ∀ κ ∈ C, Tendsto (fun x => (H κ x).L) (l κ) atTop)
    (hB : StableOn l C fun κ x (i : n) => decide (f κ x i ∈ B κ x))
    (hk : StableOn l C fun κ x (i : n) => decide (f κ x i ∈ B κ x ∧ (rec κ x (f κ x i)).kind = .terminal))
    (hadj : StableOn l C fun κ x (i j : n) => decide (torusAdj (H κ x).L (f κ x i) (f κ x j)))
    (hcov : ∀ κ ∈ C, ∀ᶠ x in l κ, ∀ z ∈ B κ x, ∀ w, torusAdj (H κ x).L z w → ∃ k, f κ x k = w) :
    StableOn l C fun κ x (i : n) =>
      decide (f κ x i ∈ trimBox (B κ x) (locInit (T κ x) (B κ x) 0 (rec κ x) (mass κ x) (sgn κ x)).curSt) :=
  (stableOn_trim (L := fun κ x => (H κ x).L) (s := s) (t := fun κ x => (H κ x).clock (s κ x)) (t0 := fun κ x => (H κ x).clock 0)
    (E := fun _ _ => 0) hL hB hk hadj hcov).congr fun κ _ => Eventually.of_forall fun x => by
      simp only [trimBox_locInit]

end Init

section Red

variable {X : Type*} {l : ℝ → Filter X} {C : Set ℝ} {L : ℝ → X → ℕ} [∀ κ x, NeZero (L κ x)]

/-- **Adjacency in a chart of positions** is eventually that of the positions. -/
theorem stable_adj_red [Finite n] (hL : ∀ κ ∈ C, Tendsto (L κ) (l κ) atTop) (c : ∀ κ x, Torus3D (L κ x)) (p : n → Site3D) :
    StableOn l C fun κ x (i j : n) => decide (torusAdj (L κ x) (c κ x + red (L κ x) (p i)) (c κ x + red (L κ x) (p j))) := by
  refine ⟨∅, countable_empty, fun κ hκ _ => ⟨fun i j => decide (adjZ (p i) (p j)), ?_⟩⟩
  have h1 : ∀ i j, ∀ a, ∀ᶠ x in l κ, 2 * (p i a - p j a).natAbs ≤ L κ x := fun i j a => (hL κ hκ).eventually_ge_atTop _
  filter_upwards [eventually_all.2 fun i => eventually_all.2 fun j => eventually_all.2 (h1 i j)] with x hx
  funext i j
  refine decide_eq_decide.2 ?_
  unfold torusAdj torusL1Dist adjZ
  have h2 : ∀ a, zmodDist ((c κ x + red (L κ x) (p i)) a) ((c κ x + red (L κ x) (p j)) a) = (p i a - p j a).natAbs :=
    fun a => zmodDist_eq (c κ x a) (p i a) (p j a) (hx i j a)
  simp only [h2]

/-- **Covering of the neighbours**: if the positions `S` cover the box, then the positions at distance at most one from `S`
cover its neighbours. -/
theorem cover_nbr {L : ℕ} [NeZero L] (hL : 3 ≤ L) {c : Torus3D L} {B : Finset (Torus3D L)} {S : Set Site3D}
    (hS : ∀ z ∈ B, ∃ v ∈ S, c + red L v = z) {z : Torus3D L} (hz : z ∈ B) {w : Torus3D L} (h : torusAdj L z w) :
    ∃ v ∈ S, ∃ k : Fin 6, c + red L (v + unitStep3D k) = w := by
  obtain ⟨v, hv, rfl⟩ := hS z hz
  obtain ⟨k, rfl⟩ := (torusAdj_iff_exists_step hL _ _).1 h
  refine ⟨v, hv, k, ?_⟩
  funext i
  simp only [red, torusStep, Pi.add_apply]
  push_cast
  ring

end Red

end

end Anderson3D.PrefixZero
