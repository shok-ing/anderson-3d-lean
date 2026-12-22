import Anderson3D.GapLocSweep

/-!
# Two runs which match on a region

`LayerStep` runs on two site sets (two tori, or one torus and a shifted copy), possibly with different
samples and different decision types.  A *matching* `S : X → X' → Prop` tells which sites correspond; it is
a relation, so that no inverse chart and no lift of `ZMod L` is needed, and it may leave out a seam.

* `StepMatch`: what one step must satisfy.  Decisions are compared by a relation `rd`, not by equality, so
  the numbering of ports, the list of slots or the seed of a retry may differ in the two runs.
* `StepMatch.pair`, `layerRun_match`: cuts and records agree on matched sites, for one step and all layers.
* `ChartStep`, `layerRun_two_tori`: the matching given by two charts; agreement on a ball of radius `R`
  gives agreement at the centre if `R` is at least the total read radius.
* `PatchFamily`: steps which change one patch each (the tiles of one colour).  `foldl_apply`: the result of
  running them one after the other is the simultaneous update; `foldl_perm`: the order is irrelevant;
  `foldl_match`: two such runs match, whatever the numbers and the orders of the patches.

No `sorry`, no custom axioms.
-/

namespace Anderson3D.PrefixTree

open Anderson3D.GapLoc

/-! ## 1. One step -/

section Step

variable {Ω Ω' X X' R R' : Type}

/-- Cuts and records agree on matched sites, for all energies. -/
def PairMatch (S : X → X' → Prop) (ρ : R → R' → Prop) (p : (X → Finset ℝ) × (ℝ → X → R))
    (p' : (X' → Finset ℝ) × (ℝ → X' → R')) : Prop :=
  ∀ x x', S x x' → p.1 x = p'.1 x' ∧ ∀ E, ρ (p.2 E x) (p'.2 E x')

/-- Every site of one set has a partner in the other. -/
def SetMatch (S : X → X' → Prop) (A : Finset X) (A' : Finset X') : Prop :=
  (∀ y ∈ A, ∃ y' ∈ A', S y y') ∧ ∀ y' ∈ A', ∃ y ∈ A, S y y'

/-- Records agree on matched sites. -/
def RecMatch (S : X → X' → Prop) (ρ : R → R' → Prop) (r : X → R) (r' : X' → R') : Prop :=
  ∀ y y', S y y' → ρ (r y) (r' y')

/-- **What one step must satisfy.**  `S`: input sites; `A`: anchors; `S₁`: output sites; `rd`: decisions. -/
structure StepMatch (L : LayerStep Ω X R) (L' : LayerStep Ω' X' R') (ω : Ω) (ω' : Ω') (ρ : R → R' → Prop)
    (S A S₁ : X → X' → Prop) (rd : X → X' → L.D → L'.D → Prop) : Prop where
  nb : ∀ c c', A c c' → SetMatch S (L.nb c) (L'.nb c')
  sub : ∀ c c', A c c' → ∀ r r', RecMatch S ρ r r' → ∀ K, L.sub c ω r K = L'.sub c' ω' r' K
  dec : ∀ c c', A c c' → ∀ r r', RecMatch S ρ r r' → ∀ K e, rd c c' (L.dec c ω r K e) (L'.dec c' ω' r' K e)
  nb' : ∀ x x', S₁ x x' → SetMatch A (L.nb' x) (L'.nb' x')
  out : ∀ x x', S₁ x x' → ∀ r r' d d', RecMatch S ρ r r' → (∀ c c', A c c' → rd c c' (d c) (d' c')) →
    ρ (L.out x ω r d) (L'.out x' ω' r' d')

lemma SetMatch.biUnion {S : X → X' → Prop} {A : Finset X} {A' : Finset X'} (h : SetMatch S A A')
    {f : X → Finset ℝ} {f' : X' → Finset ℝ} (hf : ∀ y y', S y y' → f y = f' y') :
    A.biUnion f = A'.biUnion f' := by
  ext k
  rw [Finset.mem_biUnion, Finset.mem_biUnion]
  constructor
  · rintro ⟨y, hy, hk⟩
    obtain ⟨y', hy', hs⟩ := h.1 y hy
    exact ⟨y', hy', hf y y' hs ▸ hk⟩
  · rintro ⟨y', hy', hk⟩
    obtain ⟨y, hy, hs⟩ := h.2 y' hy'
    exact ⟨y, hy, (hf y y' hs).symm ▸ hk⟩

variable {L : LayerStep Ω X R} {L' : LayerStep Ω' X' R'} {ω : Ω} {ω' : Ω'} {ρ : R → R' → Prop}
  {S A S₁ : X → X' → Prop} {rd : X → X' → L.D → L'.D → Prop} {C : X → Finset ℝ} {C' : X' → Finset ℝ}
  {r : ℝ → X → R} {r' : ℝ → X' → R'}

/-- The cuts of matched anchors are equal. -/
theorem StepMatch.ancCuts (h : StepMatch L L' ω ω' ρ S A S₁ rd) (hp : PairMatch S ρ (C, r) (C', r'))
    {c : X} {c' : X'} (hc : A c c') : GapLoc.ancCuts L ω C r c = GapLoc.ancCuts L' ω' C' r' c' := by
  have hI : (L.nb c).biUnion C = (L'.nb c').biUnion C' :=
    (h.nb c c' hc).biUnion fun y y' hy => (hp y y' hy).1
  have hs : ∀ e K, L.sub c ω (r e) K = L'.sub c' ω' (r' e) K := fun e K =>
    h.sub c c' hc _ _ (fun y y' hy => (hp y y' hy).2 e) K
  unfold GapLoc.ancCuts
  rw [hI]
  simp only [hs]

/-- The decisions of matched anchors are related. -/
theorem StepMatch.ancDec (h : StepMatch L L' ω ω' ρ S A S₁ rd) (hp : PairMatch S ρ (C, r) (C', r'))
    (u v E : ℝ) {c : X} {c' : X'} (hc : A c c') :
    rd c c' (GapLoc.ancDec L u v ω C r E c) (GapLoc.ancDec L' u v ω' C' r' E c') := by
  have hI : (L.nb c).biUnion C = (L'.nb c').biUnion C' :=
    (h.nb c c' hc).biUnion fun y y' hy => (hp y y' hy).1
  unfold GapLoc.ancDec GapLoc.ancRep
  rw [h.ancCuts hp hc, hI]
  exact h.dec c c' hc _ _ (fun y y' hy => (hp y y' hy).2 E) _ _

/-- **One step keeps the agreement**, on the output sites. -/
theorem StepMatch.pair (h : StepMatch L L' ω ω' ρ S A S₁ rd) (hp : PairMatch S ρ (C, r) (C', r'))
    (u v : ℝ) : PairMatch S₁ ρ (stepCuts L ω C r, stepRec L u v ω C r)
      (stepCuts L' ω' C' r', stepRec L' u v ω' C' r') := fun x x' hx =>
  ⟨(h.nb' x x' hx).biUnion fun _ _ hc => h.ancCuts hp hc, fun E =>
    h.out x x' hx _ _ _ _ (fun y y' hy => (hp y y' hy).2 E) fun _ _ hc => h.ancDec hp u v E hc⟩

/-- The same for `stepPair`, the form used by the stored run. -/
theorem StepMatch.stepPair [DecidableEq X] [DecidableEq X'] (h : StepMatch L L' ω ω' ρ S A S₁ rd)
    {p : (X → Finset ℝ) × (ℝ → X → R)} {p' : (X' → Finset ℝ) × (ℝ → X' → R')} (hp : PairMatch S ρ p p')
    (u v : ℝ) : PairMatch S₁ ρ (GapLoc.stepPair L u v ω p) (GapLoc.stepPair L' u v ω' p') :=
  h.pair (C := p.1) (r := p.2) (C' := p'.1) (r' := p'.2) hp u v

lemma PairMatch.mono {p : (X → Finset ℝ) × (ℝ → X → R)} {p' : (X' → Finset ℝ) × (ℝ → X' → R')}
    (hp : PairMatch S ρ p p') (h : ∀ x x', S₁ x x' → S x x') : PairMatch S₁ ρ p p' :=
  fun x x' hx => hp x x' (h x x' hx)

end Step

/-! ## 2. All layers -/

section Run

variable {Ω Ω' X X' R R' : Type} {L : ℕ → LayerStep Ω X R} {L' : ℕ → LayerStep Ω' X' R'} {ω : Ω} {ω' : Ω'}
  {ρ : R → R' → Prop}

/-- **Two layered runs match**: `S n` are the matched sites after `n` layers. -/
theorem layerRun_match (u v : ℝ) {C0 : Ω → X → Finset ℝ} {r0 : Ω → ℝ → X → R} {C0' : Ω' → X' → Finset ℝ}
    {r0' : Ω' → ℝ → X' → R'} {S A : ℕ → X → X' → Prop} {rd : ∀ n, X → X' → (L n).D → (L' n).D → Prop}
    (h0 : PairMatch (S 0) ρ (C0 ω, r0 ω) (C0' ω', r0' ω')) (N : ℕ)
    (h : ∀ n < N, StepMatch (L n) (L' n) ω ω' ρ (S n) (A n) (S (n + 1)) (rd n)) :
    ∀ n ≤ N, PairMatch (S n) ρ (layerRun u v L C0 r0 ω n) (layerRun u v L' C0' r0' ω' n) := by
  intro n
  induction n with
  | zero => exact fun _ => h0
  | succ n ih => exact fun hn => (h n hn).pair (ih (by omega)) u v

end Run

/-! ## 3. Charts and radii -/

section Chart

variable {Ω Ω' X X' R R' Z : Type}

/-- Matching given by two charts and a set of positions. -/
def chartRel (e : Z → X) (e' : Z → X') (V : Set Z) : X → X' → Prop :=
  fun x x' => ∃ z ∈ V, x = e z ∧ x' = e' z

/-- Positions at distance `≤ r` from `z₀`. -/
def zball (d : Z → Z → ℕ) (z₀ : Z) (r : ℕ) : Set Z := {z | d z₀ z ≤ r}

/-- **One layer in two charts, with read radius `a`.**  For every radius `r` with `r + a ≤ R`, the step is
matched from the ball of radius `r + a` to the ball of radius `r`.  This is the statement to prove for a
step; `R` keeps away from the seam. -/
def ChartStep (L : LayerStep Ω X R) (L' : LayerStep Ω' X' R') (ω : Ω) (ω' : Ω') (ρ : R → R' → Prop)
    (e : Z → X) (e' : Z → X') (d : Z → Z → ℕ) (z₀ : Z) (a N : ℕ) : Prop :=
  ∀ r, r + a ≤ N → ∃ (A : X → X' → Prop) (rd : X → X' → L.D → L'.D → Prop),
    StepMatch L L' ω ω' ρ (chartRel e e' (zball d z₀ (r + a))) A (chartRel e e' (zball d z₀ r)) rd

/-- **Two tori.**  If the inputs agree on the ball of radius `N` and every layer is a `ChartStep` there,
then after `n` layers cuts and records agree on the ball whose radius is `N` minus the radii read so far. -/
theorem layerRun_two_tori {L : ℕ → LayerStep Ω X R} {L' : ℕ → LayerStep Ω' X' R'} {ω : Ω} {ω' : Ω'}
    {ρ : R → R' → Prop} {e : Z → X} {e' : Z → X'} {d : Z → Z → ℕ} {z₀ : Z} {a : ℕ → ℕ} {N : ℕ} (u v : ℝ)
    {C0 : Ω → X → Finset ℝ} {r0 : Ω → ℝ → X → R} {C0' : Ω' → X' → Finset ℝ} {r0' : Ω' → ℝ → X' → R'}
    (h : ∀ n, ChartStep (L n) (L' n) ω ω' ρ e e' d z₀ (a n) N)
    (h0 : PairMatch (chartRel e e' (zball d z₀ N)) ρ (C0 ω, r0 ω) (C0' ω', r0' ω')) :
    ∀ n r, r + ∑ i ∈ Finset.range n, a i ≤ N → PairMatch (chartRel e e' (zball d z₀ r)) ρ
      (layerRun u v L C0 r0 ω n) (layerRun u v L' C0' r0' ω' n) := by
  intro n
  induction n with
  | zero =>
    intro r hr
    rw [Finset.sum_range_zero, Nat.add_zero] at hr
    refine h0.mono ?_
    rintro x x' ⟨z, hz, h1, h2⟩
    exact ⟨z, le_trans (show d z₀ z ≤ r from hz) hr, h1, h2⟩
  | succ n ih =>
    intro r hr
    rw [Finset.sum_range_succ] at hr
    obtain ⟨A, rd, hs⟩ := h n r (by omega)
    exact hs.pair (ih (r + a n) (by omega)) u v

/-- **At the centre.**  The ball must exceed the total read radius; nothing else is asked of `N`. -/
theorem layerRun_two_tori_center {L : ℕ → LayerStep Ω X R} {L' : ℕ → LayerStep Ω' X' R'} {ω : Ω} {ω' : Ω'}
    {ρ : R → R' → Prop} {e : Z → X} {e' : Z → X'} {d : Z → Z → ℕ} {z₀ : Z} (hd : d z₀ z₀ = 0) {a : ℕ → ℕ}
    {N : ℕ} (u v : ℝ) {C0 : Ω → X → Finset ℝ} {r0 : Ω → ℝ → X → R} {C0' : Ω' → X' → Finset ℝ}
    {r0' : Ω' → ℝ → X' → R'} (h : ∀ n, ChartStep (L n) (L' n) ω ω' ρ e e' d z₀ (a n) N)
    (h0 : PairMatch (chartRel e e' (zball d z₀ N)) ρ (C0 ω, r0 ω) (C0' ω', r0' ω')) {n : ℕ}
    (hN : ∑ i ∈ Finset.range n, a i ≤ N) :
    (layerRun u v L C0 r0 ω n).1 (e z₀) = (layerRun u v L' C0' r0' ω' n).1 (e' z₀) ∧
      ∀ E, ρ ((layerRun u v L C0 r0 ω n).2 E (e z₀)) ((layerRun u v L' C0' r0' ω' n).2 E (e' z₀)) :=
  layerRun_two_tori u v h h0 n 0 (by omega) _ _ ⟨z₀, le_of_eq hd, rfl, rfl⟩

end Chart

/-! ## 4. Steps which change one patch -/

section Patch

variable {K St X α : Type*}

/-- Steps `F k` on states: `F k` changes only the sites in `W k` and reads only the sites in `B k`.
`ev s x` is the value of the state `s` at `x`. -/
structure PatchFamily (ev : St → X → α) (F : K → St → St) (W B : K → Set X) : Prop where
  sub : ∀ k, W k ⊆ B k
  outside : ∀ k s x, x ∉ W k → ev (F k s) x = ev s x
  inside : ∀ k s s', (∀ y ∈ B k, ev s y = ev s' y) → ∀ x ∈ W k, ev (F k s) x = ev (F k s') x

variable {ev : St → X → α} {F : K → St → St} {W B : K → Set X}

/-- **One colour is one layer.**  With pairwise disjoint boxes, every patch sees the input state. -/
theorem PatchFamily.foldl_apply (h : PatchFamily ev F W B) : ∀ (ks : List K), ks.Nodup →
    (∀ j ∈ ks, ∀ k ∈ ks, j ≠ k → Disjoint (B j) (B k)) → ∀ s,
      (∀ k ∈ ks, ∀ x ∈ W k, ev (ks.foldl (fun t k => F k t) s) x = ev (F k s) x) ∧
      ∀ x, (∀ k ∈ ks, x ∉ W k) → ev (ks.foldl (fun t k => F k t) s) x = ev s x := by
  intro ks
  induction ks with
  | nil => exact fun _ _ s => ⟨fun k hk => absurd hk List.not_mem_nil, fun _ _ => rfl⟩
  | cons j ks ih =>
    intro hnd hdis s
    obtain ⟨hj, hnd'⟩ := List.nodup_cons.mp hnd
    obtain ⟨h1, h2⟩ := ih hnd' (fun a ha b hb => hdis a (List.mem_cons_of_mem _ ha) b
      (List.mem_cons_of_mem _ hb)) (F j s)
    have hB : ∀ k ∈ ks, Disjoint (B k) (B j) := fun k hk =>
      hdis k (List.mem_cons_of_mem _ hk) j List.mem_cons_self fun he => hj (he ▸ hk)
    refine ⟨fun k hk x hx => ?_, fun x hx => ?_⟩
    · rw [List.foldl_cons]
      rcases List.mem_cons.mp hk with rfl | hk
      · exact h2 x fun k' hk' hx' => Set.disjoint_left.mp (hB k' hk') (h.sub k' hx') (h.sub _ hx)
      · rw [h1 k hk x hx]
        exact h.inside k _ _ (fun y hy => h.outside j s y fun hy' =>
          Set.disjoint_left.mp (hB k hk) hy (h.sub j hy')) x hx
    · rw [List.foldl_cons, h2 x fun k hk => hx k (List.mem_cons_of_mem _ hk),
        h.outside j s x (hx j List.mem_cons_self)]

/-- **The order of the patches is irrelevant.** -/
theorem PatchFamily.foldl_perm (h : PatchFamily ev F W B) {ks ks' : List K} (hp : ks.Perm ks')
    (hnd : ks.Nodup) (hdis : ∀ j ∈ ks, ∀ k ∈ ks, j ≠ k → Disjoint (B j) (B k)) (s : St) (x : X) :
    ev (ks.foldl (fun t k => F k t) s) x = ev (ks'.foldl (fun t k => F k t) s) x := by
  obtain ⟨h1, h2⟩ := h.foldl_apply ks hnd hdis s
  obtain ⟨h1', h2'⟩ := h.foldl_apply ks' (hp.nodup_iff.mp hnd)
    (fun j hj k hk => hdis j (hp.mem_iff.mpr hj) k (hp.mem_iff.mpr hk)) s
  by_cases hx : ∃ k ∈ ks, x ∈ W k
  · obtain ⟨k, hk, hxk⟩ := hx
    rw [h1 k hk x hxk, h1' k (hp.mem_iff.mp hk) x hxk]
  · push Not at hx
    rw [h2 x hx, h2' x fun k hk => hx k (hp.mem_iff.mpr hk)]

variable {K' St' X' α' : Type*} {ev' : St' → X' → α'} {F' : K' → St' → St'} {W' B' : K' → Set X'}

/-- **Two families of patches match**, whatever their numbers and orders.  Every output site lies in matched
patches of both, or in none; matched patches give related values from related inputs. -/
theorem foldl_match (h : PatchFamily ev F W B) (h' : PatchFamily ev' F' W' B') {ks : List K} {ks' : List K'}
    (hnd : ks.Nodup) (hnd' : ks'.Nodup) (hdis : ∀ j ∈ ks, ∀ k ∈ ks, j ≠ k → Disjoint (B j) (B k))
    (hdis' : ∀ j ∈ ks', ∀ k ∈ ks', j ≠ k → Disjoint (B' j) (B' k)) {S S₁ : X → X' → Prop}
    {ρ : α → α' → Prop} {s : St} {s' : St'} (hs : ∀ x x', S x x' → ρ (ev s x) (ev' s' x'))
    (hcase : ∀ x x', S₁ x x' →
      (∃ k ∈ ks, ∃ k' ∈ ks', x ∈ W k ∧ x' ∈ W' k' ∧ ρ (ev (F k s) x) (ev' (F' k' s') x')) ∨
      ((∀ k ∈ ks, x ∉ W k) ∧ (∀ k' ∈ ks', x' ∉ W' k') ∧ S x x')) :
    ∀ x x', S₁ x x' →
      ρ (ev (ks.foldl (fun t k => F k t) s) x) (ev' (ks'.foldl (fun t k => F' k t) s') x') := by
  obtain ⟨h1, h2⟩ := h.foldl_apply ks hnd hdis s
  obtain ⟨h1', h2'⟩ := h'.foldl_apply ks' hnd' hdis' s'
  intro x x' hx
  rcases hcase x x' hx with ⟨k, hk, k', hk', hxk, hxk', hr⟩ | ⟨ha, ha', hS⟩
  · rw [h1 k hk x hxk, h1' k' hk' x' hxk']; exact hr
  · rw [h2 x ha, h2' x' ha']; exact hs x x' hS

end Patch

end Anderson3D.PrefixTree
