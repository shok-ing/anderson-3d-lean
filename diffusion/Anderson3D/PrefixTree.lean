import Anderson3D.PrefixLemma

/-!
# Decision programs whose tests carry a common factor `κ`

A quantity of the run is a function `F κ x` of the factor `κ` and of the parameter `x`; in the application
`x` is the horizon (or `(h, q)`) and `l` the filter `h → 0, q → q*, L → ∞`.

The filter may depend on `κ`: `l κ` can be restricted to the horizons which are legal for the factor `κ`.

* `StableOn l C d`: for all `κ ∈ C` outside a countable set the discrete value `d κ x` is eventually constant.
* `TameOn l C F`: for all `κ ∈ C` outside a countable set `F κ x` converges, **and all limits lie in one
  countable set**.  The second half is what allows the same `κ` to be used again in every later test: a later
  test compares two numbers from countable sets, so it is tied for countably many `κ` only.  It fails as soon
  as `κ` enters a stored value, which is why the rules of the run use `κ` in answers only.

The rules below follow the steps of a program:

* values: `TameOn.of_tendsto`, `prodMk`, `pi`, `map`;
* tests: `stableOn_le`, `stableOn_ge` (thresholds `κ c` and `c / κ`; not both sides zero in the limit);
* case distinction: `StableOn.bind`, `TameOn.bind`, `TameOn.ite`; the branch has to be controlled only for
  those `κ` for which it is really taken;
* short-circuit conjunction `StableOn.allBelow`, first site with a property `StableOn.find?`, least index
  `StableOn.leastD`, rounded sizes `StableOn.ceil`;
* finitely many steps: `TameOn.iterate`, `tame_run`, and `tame_local_run` for tori that grow;
* one `κ` for countably many quantities: `exists_kappa`, and `exists_kappa_of_uncountable` if the factors are
  known only from an uncountable set `C` (as after a pigeonhole argument).  The excluded factors depend on the
  filters `l κ`, that is on the limit point, not on a sequence chosen later.

`Tree` is the syntactic version: a finite decision tree with tests `u ≤ κ v`, `κ v ≤ u`.  `Tree.tameOn` and
`Tree.continuousWithinAt_run` say that it is an instance.

No `sorry`, no custom axioms.
-/

namespace Anderson3D.PrefixTree

open Filter Topology Set

variable {X S S' α β γ ι : Type*} {l : ℝ → Filter X} {C C' : Set ℝ}

/-- The discrete value `d κ` is eventually constant, for all `κ ∈ C` but countably many. -/
def StableOn (l : ℝ → Filter X) (C : Set ℝ) (d : ℝ → X → S) : Prop :=
  ∃ B : Set ℝ, B.Countable ∧ ∀ κ ∈ C, κ ∉ B → ∃ s, ∀ᶠ x in l κ, d κ x = s

/-- `F κ` converges for all `κ ∈ C` but countably many, with limits in one countable set. -/
def TameOn [TopologicalSpace α] (l : ℝ → Filter X) (C : Set ℝ) (F : ℝ → X → α) : Prop :=
  ∃ (B : Set ℝ) (D : Set α), B.Countable ∧ D.Countable ∧
    ∀ κ ∈ C, κ ∉ B → ∃ y ∈ D, Tendsto (F κ) (l κ) (𝓝 y)

/-! ## Stable discrete values -/

theorem StableOn.mono {d : ℝ → X → S} (h : StableOn l C d) (hC : C' ⊆ C) : StableOn l C' d :=
  let ⟨B, hB, h⟩ := h; ⟨B, hB, fun κ hκ => h κ (hC hκ)⟩

/-- A countable set of factors may be removed. -/
theorem StableOn.of_diff {d : ℝ → X → S} {B : Set ℝ} (hB : B.Countable) (h : StableOn l (C \ B) d) :
    StableOn l C d :=
  let ⟨B', hB', h⟩ := h
  ⟨B ∪ B', hB.union hB', fun κ hκ hn => h κ ⟨hκ, fun h => hn (Or.inl h)⟩ fun h => hn (Or.inr h)⟩

theorem StableOn.congr {d d' : ℝ → X → S} (h : StableOn l C d) (he : ∀ κ ∈ C, ∀ᶠ x in l κ, d κ x = d' κ x) :
    StableOn l C d' :=
  let ⟨B, hB, h⟩ := h
  ⟨B, hB, fun κ hκ hn => let ⟨s, hs⟩ := h κ hκ hn
    ⟨s, by filter_upwards [hs, he κ hκ] with x h1 h2; rw [← h2, h1]⟩⟩

theorem stableOn_const (s : S) : StableOn l C fun _ _ => s :=
  ⟨∅, countable_empty, fun _ _ _ => ⟨s, Eventually.of_forall fun _ => rfl⟩⟩

/-- A value that does not depend on `κ` and is eventually constant. -/
theorem stableOn_of_eventually {d : X → S} {s : S} (h : ∀ κ ∈ C, ∀ᶠ x in l κ, d x = s) :
    StableOn l C fun _ => d := ⟨∅, countable_empty, fun κ hκ _ => ⟨s, h κ hκ⟩⟩

theorem StableOn.map {d : ℝ → X → S} (h : StableOn l C d) (g : S → S') : StableOn l C fun κ x => g (d κ x) :=
  let ⟨B, hB, h⟩ := h
  ⟨B, hB, fun κ hκ hn => let ⟨s, hs⟩ := h κ hκ hn; ⟨g s, hs.mono fun _ hx => congrArg g hx⟩⟩

theorem StableOn.prodMk {d : ℝ → X → S} {d' : ℝ → X → S'} (h : StableOn l C d) (h' : StableOn l C d') :
    StableOn l C fun κ x => (d κ x, d' κ x) :=
  let ⟨B, hB, h⟩ := h; let ⟨B', hB', h'⟩ := h'
  ⟨B ∪ B', hB.union hB', fun κ hκ hn =>
    let ⟨s, hs⟩ := h κ hκ fun h => hn (Or.inl h)
    let ⟨s', hs'⟩ := h' κ hκ fun h => hn (Or.inr h)
    ⟨(s, s'), by filter_upwards [hs, hs'] with x h1 h2; rw [h1, h2]⟩⟩

/-- A finite table of stable values is stable. -/
theorem StableOn.pi [Finite ι] {T : ι → Type*} {d : ∀ i, ℝ → X → T i} (h : ∀ i, StableOn l C (d i)) :
    StableOn l C fun κ x i => d i κ x := by
  choose B hB h using h
  refine ⟨⋃ i, B i, countable_iUnion hB, fun κ hκ hn => ?_⟩
  choose s hs using fun i => h i κ hκ fun h => hn (mem_iUnion.2 ⟨i, h⟩)
  refine ⟨s, ?_⟩
  filter_upwards [eventually_all.2 hs] with x hx
  exact funext hx

/-- **Case distinction**, discrete output.  The case `s` is needed only where it is taken. -/
theorem StableOn.bind [Countable S] {d : ℝ → X → S} (h : StableOn l C d) {G : S → ℝ → X → S'}
    (hG : ∀ s, StableOn l {κ ∈ C | ∀ᶠ x in l κ, d κ x = s} (G s)) : StableOn l C fun κ x => G (d κ x) κ x := by
  obtain ⟨B, hB, h⟩ := h
  choose B' hB' h' using hG
  refine ⟨B ∪ ⋃ s, B' s, hB.union (countable_iUnion hB'), fun κ hκ hn => ?_⟩
  obtain ⟨s, hs⟩ := h κ hκ fun h => hn (Or.inl h)
  obtain ⟨s', hs'⟩ := h' s κ ⟨hκ, hs⟩ fun h => hn (Or.inr (mem_iUnion.2 ⟨s, h⟩))
  exact ⟨s', by filter_upwards [hs, hs'] with x h1 h2; rw [h1, h2]⟩

/-! ## Convergent values -/

section Tame

variable [TopologicalSpace α] [TopologicalSpace β] [TopologicalSpace γ]

theorem TameOn.mono {F : ℝ → X → α} (h : TameOn l C F) (hC : C' ⊆ C) : TameOn l C' F :=
  let ⟨B, D, hB, hD, h⟩ := h; ⟨B, D, hB, hD, fun κ hκ => h κ (hC hκ)⟩

theorem TameOn.of_diff {F : ℝ → X → α} {B : Set ℝ} (hB : B.Countable) (h : TameOn l (C \ B) F) :
    TameOn l C F :=
  let ⟨B', D, hB', hD, h⟩ := h
  ⟨B ∪ B', D, hB.union hB', hD, fun κ hκ hn => h κ ⟨hκ, fun h => hn (Or.inl h)⟩ fun h => hn (Or.inr h)⟩

theorem TameOn.congr {F F' : ℝ → X → α} (h : TameOn l C F) (he : ∀ κ ∈ C, ∀ᶠ x in l κ, F κ x = F' κ x) :
    TameOn l C F' :=
  let ⟨B, D, hB, hD, h⟩ := h
  ⟨B, D, hB, hD, fun κ hκ hn => let ⟨y, hy, ht⟩ := h κ hκ hn; ⟨y, hy, ht.congr' (he κ hκ)⟩⟩

/-- Input of the run: a convergent quantity that does not depend on `κ`. -/
theorem TameOn.of_tendsto {f : X → α} {y : α} (h : ∀ κ ∈ C, Tendsto f (l κ) (𝓝 y)) :
    TameOn l C fun _ => f := ⟨∅, {y}, countable_empty, countable_singleton y, fun κ hκ _ => ⟨y, rfl, h κ hκ⟩⟩

theorem TameOn.const (y : α) : TameOn l C fun _ _ => y := .of_tendsto fun _ _ => tendsto_const_nhds

/-- A stable discrete value is tame, in every topology. -/
theorem StableOn.tame [Countable α] {d : ℝ → X → α} (h : StableOn l C d) : TameOn l C d :=
  let ⟨B, hB, h⟩ := h
  ⟨B, univ, hB, countable_univ, fun κ hκ hn => let ⟨s, hs⟩ := h κ hκ hn
    ⟨s, mem_univ _, tendsto_nhds_of_eventually_eq hs⟩⟩

theorem TameOn.prodMk {F : ℝ → X → α} {G : ℝ → X → β} (h : TameOn l C F) (h' : TameOn l C G) :
    TameOn l C fun κ x => (F κ x, G κ x) :=
  let ⟨B, D, hB, hD, h⟩ := h; let ⟨B', D', hB', hD', h'⟩ := h'
  ⟨B ∪ B', D ×ˢ D', hB.union hB', hD.prod hD', fun κ hκ hn =>
    let ⟨y, hy, ht⟩ := h κ hκ fun h => hn (Or.inl h)
    let ⟨y', hy', ht'⟩ := h' κ hκ fun h => hn (Or.inr h)
    ⟨(y, y'), ⟨hy, hy'⟩, ht.prodMk_nhds ht'⟩⟩

/-- The records in a finite window. -/
theorem TameOn.pi [Finite ι] {T : ι → Type*} [∀ i, TopologicalSpace (T i)] {F : ∀ i, ℝ → X → T i}
    (h : ∀ i, TameOn l C (F i)) : TameOn l C fun κ x i => F i κ x := by
  choose B D hB hD h using h
  refine ⟨⋃ i, B i, Set.pi univ D, countable_iUnion hB, countable_univ_pi hD, fun κ hκ hn => ?_⟩
  choose y hy ht using fun i => h i κ hκ fun h => hn (mem_iUnion.2 ⟨i, h⟩)
  exact ⟨y, fun i _ => hy i, tendsto_pi_nhds.2 ht⟩

/-- **A continuous operation.**  Continuity is needed only at values that really occur as limits; closed
conditions that hold along the run (legality, positive answers of tests) may be used to obtain it, see
`TameOn.map_of_closed`. -/
theorem TameOn.map {F : ℝ → X → α} (h : TameOn l C F) {g : α → β}
    (hg : ∀ κ ∈ C, ∀ y, Tendsto (F κ) (l κ) (𝓝 y) → ContinuousAt g y) : TameOn l C fun κ x => g (F κ x) :=
  let ⟨B, D, hB, hD, h⟩ := h
  ⟨B, g '' D, hB, hD.image g, fun κ hκ hn => let ⟨y, hy, ht⟩ := h κ hκ hn
    ⟨g y, mem_image_of_mem g hy, (hg κ hκ y ht).tendsto.comp ht⟩⟩

theorem TameOn.map_continuous {F : ℝ → X → α} (h : TameOn l C F) {g : α → β} (hg : Continuous g) :
    TameOn l C fun κ x => g (F κ x) := h.map fun _ _ _ _ => hg.continuousAt

theorem TameOn.map₂ {F : ℝ → X → α} {G : ℝ → X → β} (h : TameOn l C F) (h' : TameOn l C G) {g : α → β → γ}
    (hg : Continuous fun p : α × β => g p.1 p.2) : TameOn l C fun κ x => g (F κ x) (G κ x) :=
  (h.prodMk h').map_continuous hg

/-- Values which lie in a closed set `K` along the run lie in it in the limit, so continuity at the points
of `K` is enough. -/
theorem TameOn.map_of_closed [∀ κ, NeBot (l κ)] {F : ℝ → X → α} (h : TameOn l C F) {K : Set α} (hK : IsClosed K)
    (hF : ∀ κ ∈ C, ∀ᶠ x in l κ, F κ x ∈ K) {g : α → β} (hg : ∀ y ∈ K, ContinuousAt g y) :
    TameOn l C fun κ x => g (F κ x) :=
  h.map fun κ hκ y ht => hg y (hK.mem_of_tendsto ht (hF κ hκ))

/-- **Case distinction**, convergent output. -/
theorem TameOn.bind [Countable S] {d : ℝ → X → S} (h : StableOn l C d) {G : S → ℝ → X → α}
    (hG : ∀ s, TameOn l {κ ∈ C | ∀ᶠ x in l κ, d κ x = s} (G s)) : TameOn l C fun κ x => G (d κ x) κ x := by
  obtain ⟨B, hB, h⟩ := h
  choose B' D hB' hD h' using hG
  refine ⟨B ∪ ⋃ s, B' s, ⋃ s, D s, hB.union (countable_iUnion hB'), countable_iUnion hD, fun κ hκ hn => ?_⟩
  obtain ⟨s, hs⟩ := h κ hκ fun h => hn (Or.inl h)
  obtain ⟨y, hy, ht⟩ := h' s κ ⟨hκ, hs⟩ fun h => hn (Or.inr (mem_iUnion.2 ⟨s, h⟩))
  refine ⟨y, mem_iUnion.2 ⟨s, hy⟩, ht.congr' ?_⟩
  filter_upwards [hs] with x hx
  rw [hx]

theorem TameOn.ite {d : ℝ → X → Bool} (h : StableOn l C d) {F G : ℝ → X → α}
    (hF : TameOn l {κ ∈ C | ∀ᶠ x in l κ, d κ x = true} F)
    (hG : TameOn l {κ ∈ C | ∀ᶠ x in l κ, d κ x = false} G) :
    TameOn l C fun κ x => if d κ x = true then F κ x else G κ x := by
  refine (TameOn.bind (G := fun s κ x => if s = true then F κ x else G κ x) h fun s => ?_)
  cases s
  · simpa using hG
  · simpa using hF

/-- A bounded number of steps of an iteration. -/
theorem TameOn.iterate {Φ : ℝ → X → α → α} {F : ℝ → X → α} (hF : TameOn l C F)
    (hΦ : ∀ G : ℝ → X → α, TameOn l C G → TameOn l C fun κ x => Φ κ x (G κ x)) (n : ℕ) :
    TameOn l C fun κ x => (Φ κ x)^[n] (F κ x) := by
  induction n with
  | zero => exact hF
  | succ n ih => simpa only [Function.iterate_succ_apply'] using hΦ _ ih

end Tame

/-! ## Tests -/

/-- Two numbers from countable sets, not both zero, are tied for countably many factors only. -/
lemma countable_ties {D D' : Set ℝ} (hD : D.Countable) (hD' : D'.Countable) :
    {κ : ℝ | ∃ a ∈ D, ∃ b ∈ D', ¬ (a = 0 ∧ b = 0) ∧ a = κ * b}.Countable := by
  refine ((hD.prod hD').image fun p : ℝ × ℝ => p.1 / p.2).mono ?_
  rintro κ ⟨a, ha, b, hb, h0, hab⟩
  have hb0 : b ≠ 0 := fun h => h0 ⟨by rw [hab, h, mul_zero], h⟩
  exact ⟨(a, b), ⟨ha, hb⟩, by change a / b = κ; rw [hab, mul_div_cancel_right₀ _ hb0]⟩

section Tests

variable {u v : ℝ → X → ℝ}

private lemma test_aux (hu : TameOn l C u) (hv : TameOn l C v)
    (h0 : ∀ κ ∈ C, ¬ (Tendsto (u κ) (l κ) (𝓝 0) ∧ Tendsto (v κ) (l κ) (𝓝 0))) :
    ∃ B : Set ℝ, B.Countable ∧ ∀ κ ∈ C, κ ∉ B → ∃ a b, Tendsto (u κ) (l κ) (𝓝 a) ∧
      Tendsto (fun x => κ * v κ x) (l κ) (𝓝 b) ∧ a ≠ b := by
  obtain ⟨B, D, hB, hD, hu⟩ := hu
  obtain ⟨B', D', hB', hD', hv⟩ := hv
  refine ⟨B ∪ B' ∪ _, (hB.union hB').union (countable_ties hD hD'), fun κ hκ hn => ?_⟩
  obtain ⟨a, ha, h1⟩ := hu κ hκ fun h => hn (Or.inl (Or.inl h))
  obtain ⟨b, hb, h2⟩ := hv κ hκ fun h => hn (Or.inl (Or.inr h))
  refine ⟨a, κ * b, h1, h2.const_mul κ, fun h => hn (Or.inr ⟨a, ha, b, hb, ?_, h⟩)⟩
  rintro ⟨rfl, rfl⟩
  exact h0 κ hκ ⟨h1, h2⟩

/-- **Test `u ≤ κ v`** (threshold `c` replaced by `κ c`). -/
theorem stableOn_le (hu : TameOn l C u) (hv : TameOn l C v)
    (h0 : ∀ κ ∈ C, ¬ (Tendsto (u κ) (l κ) (𝓝 0) ∧ Tendsto (v κ) (l κ) (𝓝 0))) :
    StableOn l C fun κ x => decide (u κ x ≤ κ * v κ x) := by
  obtain ⟨B, hB, h⟩ := test_aux hu hv h0
  refine ⟨B, hB, fun κ hκ hn => ?_⟩
  obtain ⟨a, b, h1, h2, hab⟩ := h κ hκ hn
  refine ⟨decide (a ≤ b), ?_⟩
  filter_upwards [PrefixLemma.le_iff_eventually h1 h2 hab] with x hx
  exact decide_eq_decide.2 hx

/-- **Test `κ v ≤ u`** (threshold `c` replaced by `c / κ`: take `v = φ`, `u = c`). -/
theorem stableOn_ge (hu : TameOn l C u) (hv : TameOn l C v)
    (h0 : ∀ κ ∈ C, ¬ (Tendsto (u κ) (l κ) (𝓝 0) ∧ Tendsto (v κ) (l κ) (𝓝 0))) :
    StableOn l C fun κ x => decide (κ * v κ x ≤ u κ x) := by
  obtain ⟨B, hB, h⟩ := test_aux hu hv h0
  refine ⟨B, hB, fun κ hκ hn => ?_⟩
  obtain ⟨a, b, h1, h2, hab⟩ := h κ hκ hn
  refine ⟨decide (b ≤ a), ?_⟩
  filter_upwards [PrefixLemma.le_iff_eventually h2 h1 hab.symm] with x hx
  exact decide_eq_decide.2 hx

/-- The test in the form in which it is written in the run. -/
theorem stableOn_le_div (hu : TameOn l C u) (hv : TameOn l C v) (hC : C ⊆ Ioi 0)
    (h0 : ∀ κ ∈ C, ¬ (Tendsto (u κ) (l κ) (𝓝 0) ∧ Tendsto (v κ) (l κ) (𝓝 0))) :
    StableOn l C fun κ x => decide (v κ x ≤ u κ x / κ) :=
  (stableOn_ge hu hv h0).congr fun κ hκ => Eventually.of_forall fun x =>
    decide_eq_decide.2 (by rw [le_div_iff₀ (hC hκ), mul_comm])

/-- A comparison without factor whose two sides have different limits (clocks and rounded sizes). -/
theorem stableOn_of_ne (h : ∀ κ ∈ C, ∃ a b, Tendsto (u κ) (l κ) (𝓝 a) ∧ Tendsto (v κ) (l κ) (𝓝 b) ∧ a ≠ b) :
    StableOn l C fun κ x => decide (u κ x ≤ v κ x) :=
  ⟨∅, countable_empty, fun κ hκ _ => let ⟨a, b, h1, h2, hab⟩ := h κ hκ
    ⟨decide (a ≤ b), (PrefixLemma.le_iff_eventually h1 h2 hab).mono fun _ hx => decide_eq_decide.2 hx⟩⟩

/-- Rounded sizes; the limit must not be an integer. -/
theorem StableOn.ceil (hu : TameOn l C u) (hz : ∀ κ ∈ C, ∀ y, Tendsto (u κ) (l κ) (𝓝 y) → ∀ z : ℤ, y ≠ z) :
    StableOn l C fun κ x => ⌈u κ x⌉ :=
  let ⟨B, _, hB, _, h⟩ := hu
  ⟨B, hB, fun κ hκ hn => let ⟨y, _, ht⟩ := h κ hκ hn
    ⟨⌈y⌉, PrefixLemma.ceil_eventually ht (hz κ hκ y ht)⟩⟩

end Tests

/-! ## Several tests in a row -/

/-- **Short-circuit conjunction.**  The test number `k` has to be controlled only if the tests before it are
passed.  This is the acceptance rule of a trial: after a singular divisor nothing later is read. -/
theorem StableOn.allBelow {p : ℕ → ℝ → X → Bool} (n : ℕ)
    (h : ∀ k < n, StableOn l {κ ∈ C | ∀ᶠ x in l κ, ∀ j < k, p j κ x = true} (p k)) :
    StableOn l C fun κ x => decide (∀ k < n, p k κ x = true) := by
  induction n with
  | zero => exact (stableOn_const true).congr fun κ _ => Eventually.of_forall fun x => by simp
  | succ n ih =>
    refine (StableOn.bind (G := fun b κ x => b && p n κ x) (ih fun k hk => h k (hk.trans n.lt_succ_self))
      fun b => ?_).congr fun κ _ => Eventually.of_forall fun x => ?_
    · cases b
      · exact (stableOn_const false).congr fun κ _ => Eventually.of_forall fun x => by simp
      · refine ((h n n.lt_succ_self).mono fun κ hκ => ⟨hκ.1, ?_⟩).congr fun κ _ =>
          Eventually.of_forall fun x => by simp
        filter_upwards [hκ.2] with x hx
        exact of_decide_eq_true hx
    · rw [Bool.eq_iff_iff, Bool.and_eq_true, decide_eq_true_iff, decide_eq_true_iff]
      constructor
      · intro h1 k hk
        rcases Nat.lt_succ_iff_lt_or_eq.1 hk with h2 | rfl
        · exact h1.1 k h2
        · exact h1.2
      · exact fun h1 => ⟨fun k hk => h1 k (hk.trans n.lt_succ_self), h1 n n.lt_succ_self⟩

open Classical in
/-- **Finitely many tests at once**: all entries of all records of a step below their thresholds. -/
theorem StableOn.forall [Finite ι] {p : ι → ℝ → X → Bool} (h : ∀ i, StableOn l C (p i)) :
    StableOn l C fun κ x => decide (∀ i, p i κ x = true) := by
  exact ((StableOn.pi h).map fun T : ι → Bool => decide (∀ i, T i = true)).congr
    fun κ _ => Eventually.of_forall fun x => by simp

/-- **First site with a property**, in a fixed order. -/
theorem StableOn.find? {p : S → ℝ → X → Bool} (L : List S)
    (h : ∀ s ∈ L, StableOn l C (p s)) : StableOn l C fun κ x => L.find? fun s => p s κ x := by
  induction L with
  | nil => exact stableOn_const _
  | cons s L ih =>
    refine (StableOn.bind (G := fun b κ x => if b then some s else L.find? fun s => p s κ x)
      (h s List.mem_cons_self) fun b => ?_).congr fun κ _ => Eventually.of_forall fun x => ?_
    · cases b
      · exact ((ih fun s hs => h s (List.mem_cons_of_mem _ hs)).mono fun κ hκ => hκ.1).congr
          fun κ _ => Eventually.of_forall fun x => by simp
      · exact (stableOn_const (some s)).congr fun κ _ => Eventually.of_forall fun x => by simp
    · simp only [List.find?_cons]
      cases p s κ x <;> rfl

open Classical in
/-- Least index with a property; `0` if there is none. -/
noncomputable def leastD (p : ℕ → Bool) : ℕ := if h : ∃ n, p n = true then Nat.find h else 0

/-- **Least index with a property.**  In the limit some index must have it; no bound for the index. -/
theorem StableOn.leastD [∀ κ, NeBot (l κ)] {p : ℕ → ℝ → X → Bool} (h : ∀ n, StableOn l C (p n))
    (hex : ∀ κ ∈ C, ∃ n, ∀ᶠ x in l κ, p n κ x = true) :
    StableOn l C fun κ x => leastD fun n => p n κ x := by
  classical
  choose B hB h using h
  refine ⟨⋃ n, B n, countable_iUnion hB, fun κ hκ hn => ?_⟩
  choose s hs using fun n => h n κ hκ fun h => hn (mem_iUnion.2 ⟨n, h⟩)
  have h0 : ∃ n, s n = true := by
    obtain ⟨n, hn⟩ := hex κ hκ
    obtain ⟨x, hx, hx'⟩ := (hn.and (hs n)).exists
    exact ⟨n, hx' ▸ hx⟩
  obtain ⟨k, -, -, hk⟩ := PrefixLemma.find_eventually (fun x n => p n κ x = true) (fun n => s n = true) h0
    fun n => (hs n).mono fun x hx => by rw [hx]
  refine ⟨k, hk.mono fun x hx => ?_⟩
  have hex' : ∃ n, p n κ x = true := ⟨k, hx.1⟩
  refine (dite_eq_left hex').trans ?_
  exact (Nat.find_eq_iff hex').2 ⟨hx.1, fun j hj => hx.2 j hj⟩

/-! ## The layers of the run -/

/-- **All records of finitely many layers.**  `st i j z κ x` is the record at the position `z` (in a chart
around the root) after `j` layers, for the random input `i`.  If the records of a layer are tame whenever the
records of the layer before are, then all records are. -/
theorem tame_run [TopologicalSpace α] {I Z : Type*} {st : I → ℕ → Z → ℝ → X → α}
    (h0 : ∀ i z, TameOn l C (st i 0 z))
    (hs : ∀ i j, (∀ z, TameOn l C (st i j z)) → ∀ z, TameOn l C (st i (j + 1) z)) (i : I) (j : ℕ) (z : Z) :
    TameOn l C (st i j z) := by
  induction j generalizing z with
  | zero => exact h0 i z
  | succ j ih => exact hs i j ih z

/-- **The run on tori that grow.**  `V x` is the torus of the horizon `x`, `e i x` a chart around the root for
the random input `i`, and `st i j κ x` the state after `j` layers.  At the position `z` the layer `j` is a rule
`Φ i j z` which reads the finitely many positions `N j z` only.  The agreement `hloc` with the run is needed for
large tori only, for each `z` separately, so the position and the radius do not depend on the torus.  If the
rules map tame records to tame records along the run, every record of every layer is tame. -/
theorem tame_local_run [TopologicalSpace α] {I Z : Type*} {V : X → Type*} (e : I → ∀ x, Z → V x)
    {st : I → ℕ → ℝ → ∀ x, V x → α} (N : ℕ → Z → Finset Z) (Φ : I → ℕ → Z → ℝ → X → (Z → α) → α)
    (h0 : ∀ i z, TameOn l C fun κ x => st i 0 κ x (e i x z))
    (hloc : ∀ i j z, ∀ κ ∈ C, ∀ᶠ x in l κ,
      st i (j + 1) κ x (e i x z) = Φ i j z κ x fun w => st i j κ x (e i x w))
    (hΦ : ∀ i j z, (∀ w ∈ N j z, TameOn l C fun κ x => st i j κ x (e i x w)) →
      TameOn l C fun κ x => Φ i j z κ x fun w => st i j κ x (e i x w)) (i : I) (j : ℕ) (z : Z) :
    TameOn l C fun κ x => st i j κ x (e i x z) :=
  tame_run (st := fun i j z κ x => st i j κ x (e i x z)) h0
    (fun i j h z => (hΦ i j z fun w _ => h w).congr fun κ hκ =>
      (hloc i j z κ hκ).mono fun _ hx => hx.symm) i j z

/-- An interval minus a countable set is not empty. -/
lemma exists_mem_Ioo_notMem {a b : ℝ} (hab : a < b) {B : Set ℝ} (hB : B.Countable) :
    ∃ κ ∈ Ioo a b, κ ∉ B := by
  by_contra h
  push Not at h
  exact (Cardinal.Real.Ioo_countable_iff.not.2 (not_le.2 hab)) (hB.mono h)

/-- **One factor** for countably many quantities, in an uncountable set `C` without further structure. -/
theorem exists_kappa_of_uncountable {I : Type*} [Countable I] {T : I → Type*} [∀ i, TopologicalSpace (T i)]
    {F : ∀ i, ℝ → X → T i} (h : ∀ i, TameOn l C (F i)) (hC : ¬ C.Countable) :
    ∃ κ ∈ C, ∀ i, ∃ y, Tendsto (F i κ) (l κ) (𝓝 y) := by
  choose B D hB hD h using h
  obtain ⟨κ, hκ, hn⟩ : ∃ κ ∈ C, κ ∉ ⋃ i, B i := by
    by_contra hc
    push Not at hc
    exact hC ((countable_iUnion hB).mono hc)
  exact ⟨κ, hκ, fun i => let ⟨y, _, hy⟩ := h i κ hκ fun h => hn (mem_iUnion.2 ⟨i, h⟩); ⟨y, hy⟩⟩

/-- **One factor** for countably many quantities, in every interval contained in `C`. -/
theorem exists_kappa {I : Type*} [Countable I] {T : I → Type*} [∀ i, TopologicalSpace (T i)]
    {F : ∀ i, ℝ → X → T i} (h : ∀ i, TameOn l C (F i)) {a b : ℝ} (hab : a < b) (hC : Ioo a b ⊆ C) :
    ∃ κ ∈ Ioo a b, ∀ i, ∃ y, Tendsto (F i κ) (l κ) (𝓝 y) := by
  choose B D hB hD h using h
  obtain ⟨κ, hκ, hn⟩ := exists_mem_Ioo_notMem hab (countable_iUnion hB)
  exact ⟨κ, hκ, fun i => let ⟨y, _, hy⟩ := h i κ (hC hκ) fun h => hn (mem_iUnion.2 ⟨i, h⟩); ⟨y, hy⟩⟩

/-! ## Decision trees -/

/-- A finite decision tree on the parameter space `X`, with tests `u ≤ κ v` and `κ v ≤ u`. -/
inductive Tree (X α : Type*)
  | leaf (out : X → α)
  | le (u v : X → ℝ) (yes no : Tree X α)
  | ge (u v : X → ℝ) (yes no : Tree X α)

namespace Tree

variable {l : Filter X}

/-- Output of the tree. -/
noncomputable def run (κ : ℝ) (x : X) : Tree X α → α
  | leaf out => out x
  | le u v yes no => if decide (u x ≤ κ * v x) = true then yes.run κ x else no.run κ x
  | ge u v yes no => if decide (κ * v x ≤ u x) = true then yes.run κ x else no.run κ x

/-- The tested quantities converge along the branch that is followed in the limit, no test has both sides
zero in the limit, and the output of the final leaf converges.  Nothing is asked of other branches. -/
def Conv [TopologicalSpace α] (l : Filter X) (κ : ℝ) : Tree X α → Prop
  | leaf out => ∃ y, Tendsto out l (𝓝 y)
  | le u v yes no => ∃ a b, Tendsto u l (𝓝 a) ∧ Tendsto v l (𝓝 b) ∧ ¬ (a = 0 ∧ b = 0) ∧
      (a < κ * b → yes.Conv l κ) ∧ (κ * b < a → no.Conv l κ)
  | ge u v yes no => ∃ a b, Tendsto u l (𝓝 a) ∧ Tendsto v l (𝓝 b) ∧ ¬ (a = 0 ∧ b = 0) ∧
      (κ * b < a → yes.Conv l κ) ∧ (a < κ * b → no.Conv l κ)

private lemma node_aux [NeBot l] {u v : X → ℝ} {a b κ : ℝ} (hu : Tendsto u l (𝓝 a)) (hv : Tendsto v l (𝓝 b))
    (hne : a ≠ κ * b) {P Q : Prop} (hP : a < κ * b → P) (hQ : κ * b < a → Q) :
    ((∀ᶠ x in l, u x ≤ κ * v x) → P) ∧ ((∀ᶠ x in l, κ * v x ≤ u x) → Q) :=
  ⟨fun h => hP (lt_of_le_of_ne (le_of_tendsto_of_tendsto hu (hv.const_mul κ) h) hne),
    fun h => hQ (lt_of_le_of_ne (le_of_tendsto_of_tendsto (hv.const_mul κ) hu h) hne.symm)⟩

private lemma tame_input [TopologicalSpace α] {f : X → α} (h : ∀ κ ∈ C, ∃ y, Tendsto f l (𝓝 y)) :
    TameOn (fun _ => l) C fun _ => f := by
  rcases C.eq_empty_or_nonempty with rfl | ⟨κ, hκ⟩
  · exact ⟨∅, ∅, countable_empty, countable_empty, fun κ hκ => absurd hκ (notMem_empty κ)⟩
  · exact .of_tendsto fun _ _ => (h κ hκ).choose_spec

/-- Factors tied at a node with convergent sides. -/
private lemma node_ties [NeBot l] {u v : X → ℝ} (h : ∀ κ ∈ C, ∃ a b, Tendsto u l (𝓝 a) ∧ Tendsto v l (𝓝 b) ∧
    ¬ (a = 0 ∧ b = 0)) : {κ ∈ C | ∃ a b, Tendsto u l (𝓝 a) ∧ Tendsto v l (𝓝 b) ∧ a = κ * b}.Countable := by
  rcases C.eq_empty_or_nonempty with rfl | ⟨κ, hκ⟩
  · simp
  · obtain ⟨a, b, ha, hb, h0⟩ := h κ hκ
    refine (countable_ties (countable_singleton a) (countable_singleton b)).mono ?_
    rintro κ' ⟨-, a', b', ha', hb', hab⟩
    rw [tendsto_nhds_unique ha' ha, tendsto_nhds_unique hb' hb] at hab
    exact ⟨a, rfl, b, rfl, h0, hab⟩

/-- **A decision tree with convergent tests has a convergent output**, for all but countably many `κ`. -/
theorem tameOn [TopologicalSpace α] [NeBot l] (T : Tree X α) :
    ∀ C : Set ℝ, (∀ κ ∈ C, T.Conv l κ) → TameOn (fun _ => l) C fun κ x => T.run κ x := by
  induction T with
  | leaf out => exact fun C h => tame_input h
  | le u v yes no ihy ihn =>
    intro C h
    refine TameOn.of_diff (node_ties fun κ hκ => let ⟨a, b, h1, h2, h3, _⟩ := h κ hκ; ⟨a, b, h1, h2, h3⟩) ?_
    set C' := C \ {κ ∈ C | ∃ a b, Tendsto u l (𝓝 a) ∧ Tendsto v l (𝓝 b) ∧ a = κ * b}
    have hst : StableOn (fun _ => l) C' fun κ x => decide (u x ≤ κ * v x) :=
      stableOn_le (u := fun _ => u) (v := fun _ => v)
        (tame_input fun κ hκ => let ⟨a, _, h1, _⟩ := h κ hκ.1; ⟨a, h1⟩)
        (tame_input fun κ hκ => let ⟨_, b, _, h2, _⟩ := h κ hκ.1; ⟨b, h2⟩)
        fun κ hκ h0 => let ⟨a, b, h1, h2, h3, _⟩ := h κ hκ.1
          h3 ⟨tendsto_nhds_unique h1 h0.1, tendsto_nhds_unique h2 h0.2⟩
    refine TameOn.ite hst (ihy _ fun κ hκ => ?_) (ihn _ fun κ hκ => ?_)
    · obtain ⟨a, b, h1, h2, -, hy, hn⟩ := h κ hκ.1.1
      exact (node_aux h1 h2 (fun hab => hκ.1.2 ⟨hκ.1.1, a, b, h1, h2, hab⟩) hy hn).1
        (hκ.2.mono fun x hx => of_decide_eq_true hx)
    · obtain ⟨a, b, h1, h2, -, hy, hn⟩ := h κ hκ.1.1
      exact (node_aux h1 h2 (fun hab => hκ.1.2 ⟨hκ.1.1, a, b, h1, h2, hab⟩) hy hn).2
        (hκ.2.mono fun x hx => (not_le.1 (of_decide_eq_false hx)).le)
  | ge u v yes no ihy ihn =>
    intro C h
    refine TameOn.of_diff (node_ties fun κ hκ => let ⟨a, b, h1, h2, h3, _⟩ := h κ hκ; ⟨a, b, h1, h2, h3⟩) ?_
    set C' := C \ {κ ∈ C | ∃ a b, Tendsto u l (𝓝 a) ∧ Tendsto v l (𝓝 b) ∧ a = κ * b}
    have hst : StableOn (fun _ => l) C' fun κ x => decide (κ * v x ≤ u x) :=
      stableOn_ge (u := fun _ => u) (v := fun _ => v)
        (tame_input fun κ hκ => let ⟨a, _, h1, _⟩ := h κ hκ.1; ⟨a, h1⟩)
        (tame_input fun κ hκ => let ⟨_, b, _, h2, _⟩ := h κ hκ.1; ⟨b, h2⟩)
        fun κ hκ h0 => let ⟨a, b, h1, h2, h3, _⟩ := h κ hκ.1
          h3 ⟨tendsto_nhds_unique h1 h0.1, tendsto_nhds_unique h2 h0.2⟩
    refine TameOn.ite hst (ihy _ fun κ hκ => ?_) (ihn _ fun κ hκ => ?_)
    · obtain ⟨a, b, h1, h2, -, hy, hn⟩ := h κ hκ.1.1
      exact (node_aux h1 h2 (fun hab => hκ.1.2 ⟨hκ.1.1, a, b, h1, h2, hab⟩) hn hy).2
        (hκ.2.mono fun x hx => of_decide_eq_true hx)
    · obtain ⟨a, b, h1, h2, -, hy, hn⟩ := h κ hκ.1.1
      exact (node_aux h1 h2 (fun hab => hκ.1.2 ⟨hκ.1.1, a, b, h1, h2, hab⟩) hn hy).1
        (hκ.2.mono fun x hx => (not_le.1 (of_decide_eq_false hx)).le)

/-- All tested quantities and all outputs are continuous at `p` within `s`, and no test has both sides zero
at `p`.  In the application `p = (0, q*)` and `s = {h > 0}` or `{h ≥ 0}`. -/
def Cont [TopologicalSpace X] [TopologicalSpace α] (s : Set X) (p : X) : Tree X α → Prop
  | leaf out => ContinuousWithinAt out s p
  | le u v yes no => ContinuousWithinAt u s p ∧ ContinuousWithinAt v s p ∧
      ¬ (u p = 0 ∧ v p = 0) ∧ yes.Cont s p ∧ no.Cont s p
  | ge u v yes no => ContinuousWithinAt u s p ∧ ContinuousWithinAt v s p ∧
      ¬ (u p = 0 ∧ v p = 0) ∧ yes.Cont s p ∧ no.Cont s p

/-- Factors tied at `p` at some node. -/
def ties (p : X) : Tree X α → Set ℝ
  | leaf _ => ∅
  | le u v yes no => {κ | u p = κ * v p} ∪ yes.ties p ∪ no.ties p
  | ge u v yes no => {κ | u p = κ * v p} ∪ yes.ties p ∪ no.ties p

lemma countable_treeTies [TopologicalSpace X] [TopologicalSpace α] {s : Set X} {p : X} (T : Tree X α)
    (h : T.Cont s p) : (T.ties p).Countable := by
  have hn : ∀ u v : X → ℝ, ¬ (u p = 0 ∧ v p = 0) → {κ : ℝ | u p = κ * v p}.Countable := fun u v h0 =>
    (countable_ties (countable_singleton (u p)) (countable_singleton (v p))).mono (by
      intro κ hκ
      exact ⟨u p, rfl, v p, rfl, h0, hκ⟩)
  induction T with
  | leaf _ => exact countable_empty
  | le u v yes no ihy ihn => exact ((hn u v h.2.2.1).union (ihy h.2.2.2.1)).union (ihn h.2.2.2.2)
  | ge u v yes no ihy ihn => exact ((hn u v h.2.2.1).union (ihy h.2.2.2.1)).union (ihn h.2.2.2.2)

private lemma ite_tendsto [TopologicalSpace α] {c : X → Prop} [DecidablePred c] {f g : X → α} {p : X}
    (hc : ∀ᶠ x in l, (c x ↔ c p)) (hf : Tendsto f l (𝓝 (f p))) (hg : Tendsto g l (𝓝 (g p))) :
    Tendsto (fun x => if decide (c x) = true then f x else g x) l
      (𝓝 (if decide (c p) = true then f p else g p)) := by
  by_cases h : c p
  · rw [ite_eq_left (decide_eq_true h)]
    exact hf.congr' (hc.mono fun x hx => (ite_eq_left (decide_eq_true (hx.2 h))).symm)
  · rw [ite_eq_right (by simpa using h)]
    exact hg.congr' (hc.mono fun x hx => (ite_eq_right (by simpa using fun h' => h (hx.1 h'))).symm)

/-- **The output is continuous at the limit point** `p`, although the answers are discontinuous elsewhere,
and its limit is the output of the same program at `p`. -/
theorem continuousWithinAt_run [TopologicalSpace X] [TopologicalSpace α] {s : Set X} {p : X} {κ : ℝ}
    (T : Tree X α) (h : T.Cont s p) (hn : κ ∉ T.ties p) : ContinuousWithinAt (fun x => T.run κ x) s p := by
  induction T with
  | leaf _ => exact h
  | le u v yes no ihy ihn =>
    exact ite_tendsto (c := fun x => u x ≤ κ * v x)
      (PrefixLemma.le_iff_eventually h.1.tendsto (h.2.1.tendsto.const_mul κ) fun h => hn (Or.inl (Or.inl h)))
      (ihy h.2.2.2.1 fun h => hn (Or.inl (Or.inr h))) (ihn h.2.2.2.2 fun h => hn (Or.inr h))
  | ge u v yes no ihy ihn =>
    exact ite_tendsto (c := fun x => κ * v x ≤ u x)
      (PrefixLemma.le_iff_eventually (h.2.1.tendsto.const_mul κ) h.1.tendsto
        fun h => hn (Or.inl (Or.inl h.symm)))
      (ihy h.2.2.2.1 fun h => hn (Or.inl (Or.inr h))) (ihn h.2.2.2.2 fun h => hn (Or.inr h))

/-- One factor for countably many trees (all stages, input patterns, sites), at one limit point. -/
theorem exists_factor [TopologicalSpace X] [TopologicalSpace α] {I : Type*} [Countable I] {s : Set X} {p : X}
    (T : I → Tree X α) (h : ∀ i, (T i).Cont s p) {a b : ℝ} (hab : a < b) :
    ∃ κ ∈ Ioo a b, ∀ i, ContinuousWithinAt (fun x => (T i).run κ x) s p := by
  obtain ⟨κ, hκ, hn⟩ := exists_mem_Ioo_notMem hab (countable_iUnion fun i => countable_treeTies (T i) (h i))
  exact ⟨κ, hκ, fun i => continuousWithinAt_run _ (h i) fun h => hn (mem_iUnion.2 ⟨i, h⟩)⟩

end Tree

end Anderson3D.PrefixTree
