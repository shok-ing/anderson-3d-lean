import Anderson3D.ReplayDAG
import Anderson3D.OrdinaryTileTrial

/-!
# Part A, probability transfer: ordinary tile trial law → full product space

The single-tile numerical failure bound lives on the tile's own seed space `tileP T`
(`OrdinaryTile.single_tile_numerical_fail_prob_of_channel_bounds`). This file transfers it to the
full product space `Multiscale.fullProductSpace` (initial signs, flips, private seeds), conditionally
on any history cylinder `C` that does not read the tile's coordinates:

* Part 1 (generic): pulling back a sub-family of coordinates of a finite product space along an
  injective coordinate map with margin-preserving value equivalences has exactly the target law,
  and is independent of every event that does not read those coordinates (`pull_law`,
  `pull_cyl_law`).
* Part 2: the concrete embedding of `TileOmega P H T` into `FullOmega` (slot draws into private
  seed coordinates via a `TileSeedEmbedding`, unread flip suffix `(x, r)` into the full flip
  coordinate `(x, s - 1 + r)` for `s ≥ 1`, `toFull`; at `s = 0`, `(x, 0)` ↦ initial sign and
  `(x, r + 1)` ↦ flip `(x, r)`, `toFull0`), and the cylinder bound `TileFullEmbedding.cyl_fail_le`.
* Part 3: support lemmas for `ordNumFail_supp`.
* Part 4: the `ordNumFail_cyl` / `ordNumFail_supp` field shapes for a family of history cylinders
  (`ordTileFail_prob_le` for stage-`s+1` tiles with `c = 1/2`; `tileFailPiece_prob_le_next` for
  stage-`s` tiles with `c ≤ q^{k/10}/2`; `*_biUnion_dependsOnlyOn` for the support).

An input of these statements is the past-measurability hypothesis `hpast`, i.e. the history
cylinder does not read the tile's coordinates.
-/

namespace Anderson3D.GapAProb

open scoped BigOperators
open Anderson3D
open Anderson3D.StageState
open Anderson3D.OrdinaryTile
open Anderson3D.Multiscale
open AndersonTools

noncomputable section

set_option linter.unusedSectionVars false

/-! ## Part 1: generic coordinate pullback law -/

section Generic

variable {ιA : Type*} [Fintype ιA] [DecidableEq ιA] {VA : ιA → Type*}
  [∀ i, Fintype (VA i)] [∀ i, DecidableEq (VA i)]
  {ιB : Type*} [Fintype ιB] [DecidableEq ιB] {VB : ιB → Type*}
  [∀ j, Fintype (VB j)] [∀ j, DecidableEq (VB j)]

/-- Pull back the coordinates `e j` of `ω` through the value equivalences `dec j`. -/
def pullOmega (e : ιB → ιA) (dec : ∀ j, VA (e j) ≃ VB j) (ω : (i : ιA) → VA i) :
    (j : ιB) → VB j :=
  fun j => dec j (ω (e j))

/-- Events defined through `pullOmega` read only the image coordinates. -/
lemma pull_dependsOnlyOn (e : ιB → ιA) (dec : ∀ j, VA (e j) ≃ VB j)
    (F : Finset ((j : ιB) → VB j)) :
    ResetGeom.dependsOnlyOn (Finset.univ.image e)
      (Finset.univ.filter fun ω : (i : ιA) → VA i => pullOmega e dec ω ∈ F) := by
  intro ω₁ ω₂ h
  have heq : pullOmega e dec ω₁ = pullOmega e dec ω₂ := funext fun j => by
    simp only [pullOmega, h (e j) (Finset.mem_image_of_mem e (Finset.mem_univ j))]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, heq]

private lemma cast_dec_symm (e : ιB → ιA) (he : Function.Injective e)
    (dec : ∀ j, VA (e j) ≃ VB j) (b : (j : ιB) → VB j) (j j' : ιB) (hj : e j' = e j) :
    cast (congrArg VA hj) ((dec j').symm (b j')) = (dec j).symm (b j) := by
  obtain rfl := he hj
  rfl

/-- A full assignment agreeing with `(dec j).symm (b j)` on every image coordinate `e j`. -/
private def liftVals (e : ιB → ιA) (dec : ∀ j, VA (e j) ≃ VB j) (ω₀ : (i : ιA) → VA i)
    (b : (j : ιB) → VB j) : (i : ιA) → VA i :=
  fun i => if h : ∃ j, e j = i then cast (congrArg VA h.choose_spec) ((dec h.choose).symm (b h.choose))
    else ω₀ i

private lemma liftVals_apply (e : ιB → ιA) (he : Function.Injective e)
    (dec : ∀ j, VA (e j) ≃ VB j) (ω₀ : (i : ιA) → VA i) (b : (j : ιB) → VB j) (j : ιB) :
    liftVals e dec ω₀ b (e j) = (dec j).symm (b j) := by
  have h : ∃ j', e j' = e j := ⟨j, rfl⟩
  simp only [liftVals, dite_eq_left h]
  exact cast_dec_symm e he dec b j h.choose h.choose_spec

/-- **Exact pullback law**: if the value equivalences preserve margins, the law of
`pullOmega e dec` under `PA` is `PB`. -/
theorem pull_law (PA : Replay.FiniteProductSpace ιA VA) (PB : Replay.FiniteProductSpace ιB VB)
    (e : ιB → ιA) (he : Function.Injective e) (dec : ∀ j, VA (e j) ≃ VB j)
    (hmarg : ∀ j v, PA.margin (e j) v = PB.margin j (dec j v))
    (F : Finset ((j : ιB) → VB j)) :
    PA.eventProb (Finset.univ.filter fun ω => pullOmega e dec ω ∈ F) = PB.eventProb F := by
  classical
  have hne : ∀ i, Nonempty (VA i) := fun i => by
    by_contra hcon
    have hemp : IsEmpty (VA i) := not_nonempty_iff.mp hcon
    have h1 := PA.margin_sum_one i
    rw [Finset.univ_eq_empty, Finset.sum_empty] at h1
    exact zero_ne_one h1
  let ω₀ : (i : ιA) → VA i := fun i => Classical.choice (hne i)
  have hfib : PA.eventProb (Finset.univ.filter fun ω => pullOmega e dec ω ∈ F) =
      ∑ b ∈ F, PA.eventProb (Finset.univ.filter fun ω => pullOmega e dec ω = b) := by
    unfold Replay.FiniteProductSpace.eventProb
    rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ.filter fun ω => pullOmega e dec ω ∈ F)
      (t := F) (g := pullOmega e dec) (fun ω hω => (Finset.mem_filter.mp hω).2)]
    refine Finset.sum_congr rfl fun b hb => ?_
    congr 1
    ext ω
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h => h.2, fun h => ⟨h ▸ hb, h⟩⟩
  rw [hfib]
  refine Finset.sum_congr rfl fun b _ => ?_
  have hcyl : (Finset.univ.filter fun ω => pullOmega e dec ω = b) =
      Replay.FiniteProductSpace.cylinder (Finset.univ.image e) (liftVals e dec ω₀ b) := by
    ext ω
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Replay.FiniteProductSpace.cylinder,
      Finset.mem_image, forall_exists_index]
    constructor
    · rintro rfl i j rfl
      rw [liftVals_apply e he dec ω₀ _ j]
      simp [pullOmega]
    · intro h
      funext j
      have := h (e j) j rfl
      rw [liftVals_apply e he dec ω₀ b j] at this
      simp [pullOmega, this]
  rw [hcyl, Replay.FiniteProductSpace.eventProb_cylinder PA (Finset.univ.image e)
    (liftVals e dec ω₀ b), Finset.prod_image (fun x _ y _ h => he h)]
  unfold Replay.FiniteProductSpace.prob
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [liftVals_apply e he dec ω₀ b j, hmarg, Equiv.apply_symm_apply]

/-- **Conditional pullback law**: on any event `C` not reading the image coordinates, the
pulled-back coordinates are independent of `C` and have law `PB`. -/
theorem pull_cyl_law (PA : Replay.FiniteProductSpace ιA VA) (PB : Replay.FiniteProductSpace ιB VB)
    (e : ιB → ιA) (he : Function.Injective e) (dec : ∀ j, VA (e j) ≃ VB j)
    (hmarg : ∀ j v, PA.margin (e j) v = PB.margin j (dec j v))
    (C : Finset ((i : ιA) → VA i))
    (hC : ResetGeom.dependsOnlyOn (Finset.univ \ Finset.univ.image e) C)
    (F : Finset ((j : ιB) → VB j)) :
    PA.eventProb (C.filter fun ω => pullOmega e dec ω ∈ F) = PB.eventProb F * PA.eventProb C := by
  have hset : C.filter (fun ω => pullOmega e dec ω ∈ F) =
      C ∩ Finset.univ.filter (fun ω => pullOmega e dec ω ∈ F) := by
    ext ω; simp
  rw [hset, ResetGeom.eventProb_inter_disjoint_supp PA disjoint_sdiff_self_left C _ hC
    (pull_dependsOnlyOn e dec F), pull_law PA PB e he dec hmarg F, mul_comm]

/-! ### `dependsOnlyOn` bookkeeping -/

lemma dependsOnlyOn_mono {S S' : Finset ιA} (hSS : S ⊆ S') {E : Finset ((i : ιA) → VA i)}
    (hE : ResetGeom.dependsOnlyOn S E) : ResetGeom.dependsOnlyOn S' E :=
  fun ω₁ ω₂ h => hE ω₁ ω₂ fun i hi => h i (hSS hi)

/-- An event reading only `S`, with `S` disjoint from `R`, does not read `R`. -/
lemma dependsOnlyOn_compl_of_disjoint {S R : Finset ιA} (hdisj : Disjoint S R)
    {E : Finset ((i : ιA) → VA i)} (hE : ResetGeom.dependsOnlyOn S E) :
    ResetGeom.dependsOnlyOn (Finset.univ \ R) E :=
  dependsOnlyOn_mono (fun i hi => Finset.mem_sdiff.mpr ⟨Finset.mem_univ i,
    Finset.disjoint_left.mp hdisj hi⟩) hE

lemma dependsOnlyOn_inter {S : Finset ιA} {E₁ E₂ : Finset ((i : ιA) → VA i)}
    (h1 : ResetGeom.dependsOnlyOn S E₁) (h2 : ResetGeom.dependsOnlyOn S E₂) :
    ResetGeom.dependsOnlyOn S (E₁ ∩ E₂) := fun ω₁ ω₂ h => by
  simp only [Finset.mem_inter, h1 ω₁ ω₂ h, h2 ω₁ ω₂ h]

lemma dependsOnlyOn_union {S : Finset ιA} {E₁ E₂ : Finset ((i : ιA) → VA i)}
    (h1 : ResetGeom.dependsOnlyOn S E₁) (h2 : ResetGeom.dependsOnlyOn S E₂) :
    ResetGeom.dependsOnlyOn S (E₁ ∪ E₂) := fun ω₁ ω₂ h => by
  simp only [Finset.mem_union, h1 ω₁ ω₂ h, h2 ω₁ ω₂ h]

lemma dependsOnlyOn_biUnion {α : Type*} {S : Finset ιA} (A : Finset α)
    {E : α → Finset ((i : ιA) → VA i)} (hE : ∀ a ∈ A, ResetGeom.dependsOnlyOn S (E a)) :
    ResetGeom.dependsOnlyOn S (A.biUnion E) := fun ω₁ ω₂ h => by
  simp only [Finset.mem_biUnion]
  exact ⟨fun ⟨a, ha, h'⟩ => ⟨a, ha, (hE a ha ω₁ ω₂ h).mp h'⟩,
    fun ⟨a, ha, h'⟩ => ⟨a, ha, (hE a ha ω₁ ω₂ h).mpr h'⟩⟩

/-- Filtering an event reading `S` by a pulled-back predicate reading only coordinates in `S`. -/
lemma dependsOnlyOn_filter_pull (e : ιB → ιA) (dec : ∀ j, VA (e j) ≃ VB j)
    {S : Finset ιA} (hS : Finset.univ.image e ⊆ S) {C : Finset ((i : ιA) → VA i)}
    (hC : ResetGeom.dependsOnlyOn S C) (F : Finset ((j : ιB) → VB j)) :
    ResetGeom.dependsOnlyOn S (C.filter fun ω => pullOmega e dec ω ∈ F) := by
  have hset : C.filter (fun ω => pullOmega e dec ω ∈ F) =
      C ∩ Finset.univ.filter (fun ω => pullOmega e dec ω ∈ F) := by
    ext ω; simp
  rw [hset]
  exact dependsOnlyOn_inter hC (dependsOnlyOn_mono hS (pull_dependsOnlyOn e dec F))

end Generic

/-! ## Part 2: embedding the ordinary tile seed space into the full product space -/

section TileEmbedding

variable {P : ScaleParams} {H : HorizonConfig P}
  {PrivCoord : Type} [Fintype PrivCoord] [DecidableEq PrivCoord]
  {PrivVal : PrivCoord → Type} [∀ c, Fintype (PrivVal c)] [∀ c, DecidableEq (PrivVal c)]
  {P_priv : Replay.FiniteProductSpace PrivCoord PrivVal}

/-- Margin-preserving injective embedding of the coordinates of `tileP T` into the full
product space coordinates (abstract form). -/
structure TileFullEmbedding (P : ScaleParams) (H : HorizonConfig P)
    (PrivCoord : Type) [Fintype PrivCoord] [DecidableEq PrivCoord]
    (PrivVal : PrivCoord → Type) [∀ c, Fintype (PrivVal c)] [∀ c, DecidableEq (PrivVal c)]
    (P_priv : Replay.FiniteProductSpace PrivCoord PrivVal)
    {s l : ℕ} (T : TileConfig P H s l) where
  emb : TileCoord H.L T.numSlots T.U_phys (H.m - s) → FullCoord H.L H.m PrivCoord
  emb_inj : Function.Injective emb
  dec : ∀ c, FullVal H.L H.m PrivCoord PrivVal (emb c) ≃ TileVal H.L T.numSlots T.U_phys (H.m - s) c
  margin_eq : ∀ c v,
    (fullProductSpace H.L P.q P.hq0 P.hq_lt1 H.m PrivCoord PrivVal P_priv).margin (emb c) v =
      (tileP T).margin c (dec c v)

namespace TileFullEmbedding

variable {s l : ℕ} {T : TileConfig P H s l}

/-- The tile sample read off a full sample. -/
def pull (E : TileFullEmbedding P H PrivCoord PrivVal P_priv T) :
    FullOmega H.L H.m PrivCoord PrivVal → TileOmega P H T :=
  pullOmega E.emb E.dec

/-- Full coordinates read by the tile trial. -/
def readCoords (E : TileFullEmbedding P H PrivCoord PrivVal P_priv T) :
    Finset (FullCoord H.L H.m PrivCoord) :=
  Finset.univ.image E.emb

/-- **Tile law on the full space**: the pulled-back tile sample has law `tileP T`. -/
theorem law (E : TileFullEmbedding P H PrivCoord PrivVal P_priv T) (F : Finset (TileOmega P H T)) :
    (fullProductSpace H.L P.q P.hq0 P.hq_lt1 H.m PrivCoord PrivVal P_priv).eventProb
        (Finset.univ.filter fun ω => E.pull ω ∈ F) = (tileP T).eventProb F :=
  pull_law _ _ E.emb E.emb_inj E.dec E.margin_eq F

/-- **Conditional tile law**: for any (history) event `C` not reading the tile coordinates,
`P(C ∩ {pull ∈ F}) = tileP(F) · P(C)`. -/
theorem cyl_law (E : TileFullEmbedding P H PrivCoord PrivVal P_priv T)
    (C : Finset (FullOmega H.L H.m PrivCoord PrivVal))
    (hC : ResetGeom.dependsOnlyOn (Finset.univ \ E.readCoords) C) (F : Finset (TileOmega P H T)) :
    (fullProductSpace H.L P.q P.hq0 P.hq_lt1 H.m PrivCoord PrivVal P_priv).eventProb
        (C.filter fun ω => E.pull ω ∈ F) =
      (tileP T).eventProb F *
        (fullProductSpace H.L P.q P.hq0 P.hq_lt1 H.m PrivCoord PrivVal P_priv).eventProb C :=
  pull_cyl_law _ _ E.emb E.emb_inj E.dec E.margin_eq C hC F

/-- **Cylinder failure bound**. -/
theorem cyl_fail_le (E : TileFullEmbedding P H PrivCoord PrivVal P_priv T)
    (C : Finset (FullOmega H.L H.m PrivCoord PrivVal))
    (hC : ResetGeom.dependsOnlyOn (Finset.univ \ E.readCoords) C) (F : Finset (TileOmega P H T))
    {b : ℝ} (hF : (tileP T).eventProb F ≤ b) :
    (fullProductSpace H.L P.q P.hq0 P.hq_lt1 H.m PrivCoord PrivVal P_priv).eventProb
        (C.filter fun ω => E.pull ω ∈ F) ≤
      b * (fullProductSpace H.L P.q P.hq0 P.hq_lt1 H.m PrivCoord PrivVal P_priv).eventProb C := by
  rw [E.cyl_law C hC F]
  exact mul_le_mul_of_nonneg_right hF (Replay.FiniteProductSpace.eventProb_nonneg _ _)

/-- Same, with `C` reading only a coordinate set `S` disjoint from the tile reads. -/
theorem cyl_fail_le_of_disjoint (E : TileFullEmbedding P H PrivCoord PrivVal P_priv T)
    {S : Finset (FullCoord H.L H.m PrivCoord)} (hdisj : Disjoint S E.readCoords)
    (C : Finset (FullOmega H.L H.m PrivCoord PrivVal)) (hC : ResetGeom.dependsOnlyOn S C)
    (F : Finset (TileOmega P H T)) {b : ℝ} (hF : (tileP T).eventProb F ≤ b) :
    (fullProductSpace H.L P.q P.hq0 P.hq_lt1 H.m PrivCoord PrivVal P_priv).eventProb
        (C.filter fun ω => E.pull ω ∈ F) ≤
      b * (fullProductSpace H.L P.q P.hq0 P.hq_lt1 H.m PrivCoord PrivVal P_priv).eventProb C :=
  E.cyl_fail_le C (dependsOnlyOn_compl_of_disjoint hdisj hC) F hF

/-- Support of the filtered event. -/
lemma dependsOnlyOn_filter (E : TileFullEmbedding P H PrivCoord PrivVal P_priv T)
    {S : Finset (FullCoord H.L H.m PrivCoord)} (hS : E.readCoords ⊆ S)
    {C : Finset (FullOmega H.L H.m PrivCoord PrivVal)} (hC : ResetGeom.dependsOnlyOn S C)
    (F : Finset (TileOmega P H T)) :
    ResetGeom.dependsOnlyOn S (C.filter fun ω => E.pull ω ∈ F) :=
  dependsOnlyOn_filter_pull E.emb E.dec hS hC F

end TileFullEmbedding

/-- Private-seed data for one tile: the `N = T.numSlots` Lehmer+aux slot draws are read from
distinct private coordinates carrying the uniform law on `Fin (2 (N - k))`. -/
structure TileSeedEmbedding (P : ScaleParams) (H : HorizonConfig P)
    (PrivCoord : Type) [Fintype PrivCoord] [DecidableEq PrivCoord]
    (PrivVal : PrivCoord → Type) [∀ c, Fintype (PrivVal c)] [∀ c, DecidableEq (PrivVal c)]
    (P_priv : Replay.FiniteProductSpace PrivCoord PrivVal)
    {s l : ℕ} (T : TileConfig P H s l) where
  slotCoord : Fin T.numSlots → PrivCoord
  slotCoord_inj : Function.Injective slotCoord
  slotDec : ∀ k, PrivVal (slotCoord k) ≃ Fin (2 * (T.numSlots - k.val))
  slot_margin : ∀ k v, P_priv.margin (slotCoord k) v = ((2 * (T.numSlots - k.val) : ℕ) : ℝ)⁻¹

namespace TileSeedEmbedding

variable {s l : ℕ} {T : TileConfig P H s l}

lemma flipIdx_lt (hs1 : 1 ≤ s) (r : Fin (H.m - s)) : s - 1 + r.val < H.m - 1 := by
  have := r.isLt; omega

/-- Coordinate map for stages `s ≥ 1`: slot `k` ↦ private coordinate `slotCoord k`,
unread flip `(x, r)` ↦ full flip `(x, s - 1 + r)` (weight `flipStepWeight q (s + r)`). -/
def embFn (S : TileSeedEmbedding P H PrivCoord PrivVal P_priv T) (hs1 : 1 ≤ s) :
    TileCoord H.L T.numSlots T.U_phys (H.m - s) → FullCoord H.L H.m PrivCoord
  | .slot k => .inr (.inr (S.slotCoord k))
  | .phys x r => .inr (.inl (x.1, ⟨s - 1 + r.val, flipIdx_lt hs1 r⟩))

/-- Value equivalences for `embFn`. -/
def decFn (S : TileSeedEmbedding P H PrivCoord PrivVal P_priv T) (hs1 : 1 ≤ s) :
    ∀ c, FullVal H.L H.m PrivCoord PrivVal (S.embFn hs1 c) ≃
      TileVal H.L T.numSlots T.U_phys (H.m - s) c
  | .slot k => S.slotDec k
  | .phys _ _ => Equiv.refl Bool

lemma embFn_inj (S : TileSeedEmbedding P H PrivCoord PrivVal P_priv T) (hs1 : 1 ≤ s) :
    Function.Injective (S.embFn hs1) := by
  intro c₁ c₂ h
  cases c₁ with
  | slot k₁ =>
    cases c₂ with
    | slot k₂ =>
      simp only [embFn, Sum.inr.injEq] at h
      rw [S.slotCoord_inj h]
    | phys _ _ => simp [embFn] at h
  | phys x₁ r₁ =>
    cases c₂ with
    | slot _ => simp [embFn] at h
    | phys x₂ r₂ =>
      simp only [embFn, Sum.inr.injEq, Sum.inl.injEq, Prod.mk.injEq, Fin.mk.injEq] at h
      obtain ⟨hx, hr⟩ := h
      have hx' : x₁ = x₂ := Subtype.ext hx
      have hr' : r₁ = r₂ := Fin.ext (by omega)
      rw [hx', hr']

lemma margin_eq (S : TileSeedEmbedding P H PrivCoord PrivVal P_priv T) (hs1 : 1 ≤ s) :
    ∀ c v, (fullProductSpace H.L P.q P.hq0 P.hq_lt1 H.m PrivCoord PrivVal P_priv).margin
        (S.embFn hs1 c) v = (tileP T).margin c (S.decFn hs1 c v)
  | .slot k, v => by
    change P_priv.margin (S.slotCoord k) v = ((2 * (T.numSlots - k.val) : ℕ) : ℝ)⁻¹
    exact S.slot_margin k v
  | .phys x r, v => by
    change Replay.flipStepWeight P.q (s - 1 + r.val + 1) v = Replay.flipStepWeight P.q (s + r.val) v
    congr 1; omega

/-- The concrete full-space embedding of the tile seed space at a stage `s ≥ 1`. -/
def toFull (S : TileSeedEmbedding P H PrivCoord PrivVal P_priv T) (hs1 : 1 ≤ s) :
    TileFullEmbedding P H PrivCoord PrivVal P_priv T where
  emb := S.embFn hs1
  emb_inj := S.embFn_inj hs1
  dec := S.decFn hs1
  margin_eq := S.margin_eq hs1

lemma toFull_pull_slot (S : TileSeedEmbedding P H PrivCoord PrivVal P_priv T) (hs1 : 1 ≤ s)
    (ω : FullOmega H.L H.m PrivCoord PrivVal) (k : Fin T.numSlots) :
    (S.toFull hs1).pull ω (.slot k) = S.slotDec k (fullOmegaPriv ω (S.slotCoord k)) := rfl

lemma toFull_pull_phys (S : TileSeedEmbedding P H PrivCoord PrivVal P_priv T) (hs1 : 1 ≤ s)
    (ω : FullOmega H.L H.m PrivCoord PrivVal) (x : {x // x ∈ T.U_phys}) (r : Fin (H.m - s)) :
    (S.toFull hs1).pull ω (.phys x r) =
      fullOmegaFlips ω (x.1, ⟨s - 1 + r.val, flipIdx_lt hs1 r⟩) := rfl

/-- **Alignment**: any tile-seed read-off map with these coordinate formulas is `pull`. -/
theorem pull_eq_of_apply (S : TileSeedEmbedding P H PrivCoord PrivVal P_priv T) (hs1 : 1 ≤ s)
    (seed : FullOmega H.L H.m PrivCoord PrivVal → TileOmega P H T)
    (hslot : ∀ ω k, seed ω (.slot k) = S.slotDec k (fullOmegaPriv ω (S.slotCoord k)))
    (hphys : ∀ ω (x : {x // x ∈ T.U_phys}) (r : Fin (H.m - s)),
      seed ω (.phys x r) = fullOmegaFlips ω (x.1, ⟨s - 1 + r.val, flipIdx_lt hs1 r⟩)) :
    seed = (S.toFull hs1).pull := by
  funext ω c
  cases c with
  | slot k => exact hslot ω k
  | phys x r => exact hphys ω x r

lemma mem_readCoords (S : TileSeedEmbedding P H PrivCoord PrivVal P_priv T) (hs1 : 1 ≤ s)
    (c : FullCoord H.L H.m PrivCoord) :
    c ∈ (S.toFull hs1).readCoords ↔
      (∃ k, c = .inr (.inr (S.slotCoord k))) ∨
      (∃ x ∈ T.U_phys, ∃ i : Fin (H.m - 1), s ≤ i.val + 1 ∧ c = .inr (.inl (x, i))) := by
  simp only [TileFullEmbedding.readCoords, toFull, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨c', rfl⟩
    cases c' with
    | slot k => exact Or.inl ⟨k, rfl⟩
    | phys x r =>
      exact Or.inr ⟨x.1, x.2, ⟨s - 1 + r.val, flipIdx_lt hs1 r⟩, by simp only; omega, rfl⟩
  · rintro (⟨k, rfl⟩ | ⟨x, hx, i, hi, rfl⟩)
    · exact ⟨.slot k, rfl⟩
    · refine ⟨.phys ⟨x, hx⟩ ⟨i.val + 1 - s, by have := i.isLt; omega⟩, ?_⟩
      simp only [embFn, Sum.inr.injEq, Sum.inl.injEq, Prod.mk.injEq, true_and]
      exact Fin.ext (by simp only; omega)

/-- Initial signs are never read by the tile at stage `s ≥ 1`; nor are flips `(x, i)` with
`i + 1 < s` (before stage `s`), flips off `U_phys`, or private coordinates outside the range of
`slotCoord`. -/
lemma not_mem_readCoords_of (S : TileSeedEmbedding P H PrivCoord PrivVal P_priv T) (hs1 : 1 ≤ s)
    (c : FullCoord H.L H.m PrivCoord)
    (hc : (∃ x, c = .inl x) ∨
      (∃ x i, c = .inr (.inl (x, i)) ∧ (i.val + 1 < s ∨ x ∉ T.U_phys)) ∨
      (∃ p, c = .inr (.inr p) ∧ ∀ k, S.slotCoord k ≠ p)) :
    c ∉ (S.toFull hs1).readCoords := by
  rw [S.mem_readCoords hs1]
  rintro (⟨k, rfl⟩ | ⟨x, hx, i, hi, rfl⟩)
  · rcases hc with ⟨_, h⟩ | ⟨_, _, h, _⟩ | ⟨p, h, hp⟩
    · cases h
    · cases h
    · simp only [Sum.inr.injEq] at h; exact hp k h
  · rcases hc with ⟨_, h⟩ | ⟨x', i', h, h'⟩ | ⟨p, h, _⟩
    · cases h
    · simp only [Sum.inr.injEq, Sum.inl.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      rcases h' with h' | h'
      · omega
      · exact h' hx
    · cases h

end TileSeedEmbedding

namespace TileSeedEmbedding

variable {l : ℕ} {T : TileConfig P H 0 l}

lemma flipIdx0_lt {r : ℕ} (hr : r + 1 < H.m - 0) : r < H.m - 1 := by omega

/-- Coordinate map at stage `0`: unread flip `(x, 0)` (weight `flipStepWeight q 0`, fair) ↦ the
initial sign `.inl x`; `(x, r + 1)` ↦ full flip `(x, r)`; slots as for `s ≥ 1`. -/
def embFn0 (S : TileSeedEmbedding P H PrivCoord PrivVal P_priv T) :
    TileCoord H.L T.numSlots T.U_phys (H.m - 0) → FullCoord H.L H.m PrivCoord
  | .slot k => .inr (.inr (S.slotCoord k))
  | .phys x ⟨0, _⟩ => .inl x.1
  | .phys x ⟨r + 1, hr⟩ => .inr (.inl (x.1, ⟨r, flipIdx0_lt hr⟩))

def decFn0 (S : TileSeedEmbedding P H PrivCoord PrivVal P_priv T) :
    ∀ c, FullVal H.L H.m PrivCoord PrivVal (S.embFn0 c) ≃
      TileVal H.L T.numSlots T.U_phys (H.m - 0) c
  | .slot k => S.slotDec k
  | .phys _ ⟨0, _⟩ => Equiv.refl Bool
  | .phys _ ⟨_ + 1, _⟩ => Equiv.refl Bool

lemma embFn0_inj (S : TileSeedEmbedding P H PrivCoord PrivVal P_priv T) :
    Function.Injective S.embFn0 := by
  intro c₁ c₂ h
  rcases c₁ with k₁ | ⟨x₁, ⟨_ | r₁, hr₁⟩⟩ <;> rcases c₂ with k₂ | ⟨x₂, ⟨_ | r₂, hr₂⟩⟩ <;>
    simp only [embFn0, Sum.inr.injEq, Sum.inl.injEq, Prod.mk.injEq, Fin.mk.injEq, reduceCtorEq] at h
  · rw [S.slotCoord_inj h]
  · rw [Subtype.ext h]
  · obtain ⟨hx, hr⟩ := h
    subst hr; rw [Subtype.ext hx]

lemma margin_eq0 (S : TileSeedEmbedding P H PrivCoord PrivVal P_priv T) :
    ∀ c v, (fullProductSpace H.L P.q P.hq0 P.hq_lt1 H.m PrivCoord PrivVal P_priv).margin
        (S.embFn0 c) v = (tileP T).margin c (S.decFn0 c v)
  | .slot k, v => by
    change P_priv.margin (S.slotCoord k) v = ((2 * (T.numSlots - k.val) : ℕ) : ℝ)⁻¹
    exact S.slot_margin k v
  | .phys x ⟨0, _⟩, v => by
    change (1 / 2 : ℝ) = Replay.flipStepWeight P.q (0 + 0) v
    have h0 : Replay.flipProb P.q 0 = 1 / 2 := by
      simp [Replay.flipProb]
    cases v <;> simp only [Replay.flipStepWeight, Nat.add_zero, h0] <;> norm_num
  | .phys x ⟨r + 1, _⟩, v => by
    change Replay.flipStepWeight P.q (r + 1) v = Replay.flipStepWeight P.q (0 + (r + 1)) v
    rw [Nat.zero_add]

/-- The concrete full-space embedding of the tile seed space at stage `0`. -/
def toFull0 (S : TileSeedEmbedding P H PrivCoord PrivVal P_priv T) :
    TileFullEmbedding P H PrivCoord PrivVal P_priv T where
  emb := S.embFn0
  emb_inj := S.embFn0_inj
  dec := S.decFn0
  margin_eq := S.margin_eq0

lemma toFull0_pull_slot (S : TileSeedEmbedding P H PrivCoord PrivVal P_priv T)
    (ω : FullOmega H.L H.m PrivCoord PrivVal) (k : Fin T.numSlots) :
    S.toFull0.pull ω (.slot k) = S.slotDec k (fullOmegaPriv ω (S.slotCoord k)) := rfl

lemma toFull0_pull_phys_zero (S : TileSeedEmbedding P H PrivCoord PrivVal P_priv T)
    (ω : FullOmega H.L H.m PrivCoord PrivVal) (x : {x // x ∈ T.U_phys}) (h : 0 < H.m - 0) :
    S.toFull0.pull ω (.phys x ⟨0, h⟩) = ω (.inl x.1) := rfl

lemma toFull0_pull_phys_succ (S : TileSeedEmbedding P H PrivCoord PrivVal P_priv T)
    (ω : FullOmega H.L H.m PrivCoord PrivVal) (x : {x // x ∈ T.U_phys}) (r : ℕ)
    (h : r + 1 < H.m - 0) :
    S.toFull0.pull ω (.phys x ⟨r + 1, h⟩) = fullOmegaFlips ω (x.1, ⟨r, flipIdx0_lt h⟩) := rfl

end TileSeedEmbedding

/-- Alignment for an arbitrary embedding: a read-off map equal coordinatewise to
`E.dec c (ω (E.emb c))` is `E.pull`. -/
theorem TileFullEmbedding.pull_eq_of_apply {s l : ℕ} {T : TileConfig P H s l}
    (E : TileFullEmbedding P H PrivCoord PrivVal P_priv T)
    (seed : FullOmega H.L H.m PrivCoord PrivVal → TileOmega P H T)
    (h : ∀ ω c, seed ω c = E.dec c (ω (E.emb c))) : seed = E.pull :=
  funext fun ω => funext fun c => h ω c

end TileEmbedding

/-! ## Part 3: spatial support of the tile reads -/

section Support

variable {P : ScaleParams} {H : HorizonConfig P}
  {PrivCoord : Type} [Fintype PrivCoord] [DecidableEq PrivCoord]
  {PrivVal : PrivCoord → Type} [∀ c, Fintype (PrivVal c)] [∀ c, DecidableEq (PrivVal c)]
  {P_priv : Replay.FiniteProductSpace PrivCoord PrivVal}

/-- The tile reads lie in the spatial support of any site set `B ⊇ U_phys` containing the
sites of its private slot coordinates. -/
lemma readCoords_sub_fullSpatialSupport {s l : ℕ} {T : TileConfig P H s l}
    (S : TileSeedEmbedding P H PrivCoord PrivVal P_priv T)
    (hs1 : 1 ≤ s) (privSite : PrivCoord → Torus3D H.L) {B : Finset (Torus3D H.L)}
    (hU : T.U_phys ⊆ B) (hpriv : ∀ k, privSite (S.slotCoord k) ∈ B) :
    (S.toFull hs1).readCoords ⊆ fullSpatialSupport (m := H.m) privSite B := by
  intro c hc
  rw [S.mem_readCoords hs1] at hc
  unfold fullSpatialSupport
  simp only [Finset.mem_union, Finset.mem_image, Finset.mem_product, Finset.mem_filter,
    Finset.mem_univ, true_and, and_true]
  rcases hc with ⟨k, rfl⟩ | ⟨x, hx, i, _, rfl⟩
  · exact Or.inr ⟨S.slotCoord k, hpriv k, rfl⟩
  · exact Or.inl (Or.inr ⟨(x, i), hU hx, rfl⟩)

end Support

/-! ## Part 4: the `ordNumFail_supp` / `ordNumFail_cyl` field shapes

A family of history cylinders `C a` (`a ∈ A`), each carrying an ordinary tile `T a` at stage
`s + 1` (so `T.t = t_{s+1}` definitionally) with its seed embedding, entering state `st0 a`, and
sign vector `initSign a` (constants on `C a`). The failure piece of `a` is the tile numerical
failure of the pulled-back tile sample restricted to `C a`. -/

section FieldShapes

variable {P : ScaleParams} {H : HorizonConfig P}
  {PrivCoord : Type} [Fintype PrivCoord] [DecidableEq PrivCoord]
  {PrivVal : PrivCoord → Type} [∀ c, Fintype (PrivVal c)] [∀ c, DecidableEq (PrivVal c)]
  {P_priv : Replay.FiniteProductSpace PrivCoord PrivVal}

/-- Failure piece `Fail a = C a ∩ {pull ω ∈ tileNumFailEvent (T a) (st0 a) (initSign a) A_pass}`. -/
def ordTileFail (s : Fin H.m) {α : Type} (C : α → Finset (FullOmega H.L H.m PrivCoord PrivVal))
    (l : α → ℕ) (T : ∀ a, TileConfig P H (s.val + 1) (l a))
    (S : ∀ a, TileSeedEmbedding P H PrivCoord PrivVal P_priv (T a))
    (st0 : α → GlobalStageState H.L) (initSign : α → Torus3D H.L → Bool) (A_pass : ℝ) (a : α) :
    Finset (FullOmega H.L H.m PrivCoord PrivVal) :=
  (C a).filter fun ω =>
    ((S a).toFull (Nat.succ_pos s.val)).pull ω ∈ tileNumFailEvent (T a) (st0 a) (initSign a) A_pass

/-- **`ordNumFail_cyl` probability clause.** With `c = 1/2`, `γ = k/10` and the per-tile bound
of `GapA.tile_numFail_prob_of_prestate`, each piece satisfies
`P(Fail a) ≤ exp(-c t_{s+1}^{-γ}) P(C a)` as soon as `C a` does not read the tile coordinates. -/
theorem ordTileFail_prob_le (s : Fin H.m) {α : Type} (A : Finset α)
    (C : α → Finset (FullOmega H.L H.m PrivCoord PrivVal))
    (l : α → ℕ) (T : ∀ a, TileConfig P H (s.val + 1) (l a))
    (S : ∀ a, TileSeedEmbedding P H PrivCoord PrivVal P_priv (T a))
    (st0 : α → GlobalStageState H.L) (initSign : α → Torus3D H.L → Bool) (A_pass : ℝ)
    {c γ : ℝ} (hc : c = 1 / 2) (hγ : γ = Freedman.kPar / 10)
    (hpast : ∀ a ∈ A, ResetGeom.dependsOnlyOn
      (Finset.univ \ ((S a).toFull (Nat.succ_pos s.val)).readCoords) (C a))
    (htile : ∀ a ∈ A, (tileP (T a)).eventProb (tileNumFailEvent (T a) (st0 a) (initSign a) A_pass) ≤
      Real.exp (-((1 / 2 : ℝ) * (T a).t ^ (-(Freedman.kPar / 10))))) :
    ∀ a ∈ A, (fullProductSpace H.L P.q P.hq0 P.hq_lt1 H.m PrivCoord PrivVal P_priv).eventProb
        (ordTileFail s C l T S st0 initSign A_pass a) ≤
      Real.exp (-c * (H.clock (s.val + 1)) ^ (-γ)) *
        (fullProductSpace H.L P.q P.hq0 P.hq_lt1 H.m PrivCoord PrivVal P_priv).eventProb (C a) := by
  intro a ha
  have hexp : Real.exp (-c * (H.clock (s.val + 1)) ^ (-γ)) =
      Real.exp (-((1 / 2 : ℝ) * (T a).t ^ (-(Freedman.kPar / 10)))) := by
    rw [hc, hγ, neg_mul]; rfl
  rw [hexp]
  exact ((S a).toFull (Nat.succ_pos s.val)).cyl_fail_le (C a) (hpast a ha) _ (htile a ha)

/-- **`ordNumFail_supp` clause** for `ordNumFail s y := A.biUnion Fail`: if every cylinder and
every tile (physical set and private slot sites) lies in the ball `B`, the union is supported
in `fullSpatialSupport privSite B`. -/
theorem ordTileFail_biUnion_dependsOnlyOn (s : Fin H.m) {α : Type} (A : Finset α)
    (C : α → Finset (FullOmega H.L H.m PrivCoord PrivVal))
    (l : α → ℕ) (T : ∀ a, TileConfig P H (s.val + 1) (l a))
    (S : ∀ a, TileSeedEmbedding P H PrivCoord PrivVal P_priv (T a))
    (st0 : α → GlobalStageState H.L) (initSign : α → Torus3D H.L → Bool) (A_pass : ℝ)
    (privSite : PrivCoord → Torus3D H.L) {B : Finset (Torus3D H.L)}
    (hC : ∀ a ∈ A, ResetGeom.dependsOnlyOn (fullSpatialSupport (m := H.m) privSite B) (C a))
    (hU : ∀ a ∈ A, (T a).U_phys ⊆ B)
    (hpriv : ∀ a ∈ A, ∀ k, privSite ((S a).slotCoord k) ∈ B) :
    ResetGeom.dependsOnlyOn (fullSpatialSupport (m := H.m) privSite B)
      (A.biUnion (ordTileFail s C l T S st0 initSign A_pass)) :=
  dependsOnlyOn_biUnion A fun a ha =>
    ((S a).toFull (Nat.succ_pos s.val)).dependsOnlyOn_filter
      (readCoords_sub_fullSpatialSupport (S a) (Nat.succ_pos s.val) privSite (hU a ha) (hpriv a ha))
      (hC a ha) _

/-- Failure piece for an arbitrary tile stage `j` and arbitrary embeddings `E a`. -/
def tileFailPiece {α : Type} (C : α → Finset (FullOmega H.L H.m PrivCoord PrivVal)) {j : ℕ}
    (l : α → ℕ) (T : ∀ a, TileConfig P H j (l a))
    (E : ∀ a, TileFullEmbedding P H PrivCoord PrivVal P_priv (T a))
    (st0 : α → GlobalStageState H.L) (initSign : α → Torus3D H.L → Bool) (A_pass : ℝ) (a : α) :
    Finset (FullOmega H.L H.m PrivCoord PrivVal) :=
  (C a).filter fun ω => (E a).pull ω ∈ tileNumFailEvent (T a) (st0 a) (initSign a) A_pass

/-- General family form of the `ordNumFail_cyl` probability clause (any stage, any bound `b`). -/
theorem tileFailPiece_prob_le {α : Type} (A : Finset α)
    (C : α → Finset (FullOmega H.L H.m PrivCoord PrivVal)) {j : ℕ}
    (l : α → ℕ) (T : ∀ a, TileConfig P H j (l a))
    (E : ∀ a, TileFullEmbedding P H PrivCoord PrivVal P_priv (T a))
    (st0 : α → GlobalStageState H.L) (initSign : α → Torus3D H.L → Bool) (A_pass : ℝ) {b : ℝ}
    (hpast : ∀ a ∈ A, ResetGeom.dependsOnlyOn (Finset.univ \ (E a).readCoords) (C a))
    (htile : ∀ a ∈ A,
      (tileP (T a)).eventProb (tileNumFailEvent (T a) (st0 a) (initSign a) A_pass) ≤ b) :
    ∀ a ∈ A, (fullProductSpace H.L P.q P.hq0 P.hq_lt1 H.m PrivCoord PrivVal P_priv).eventProb
        (tileFailPiece C l T E st0 initSign A_pass a) ≤
      b * (fullProductSpace H.L P.q P.hq0 P.hq_lt1 H.m PrivCoord PrivVal P_priv).eventProb (C a) :=
  fun a ha => (E a).cyl_fail_le (C a) (hpast a ha) _ (htile a ha)

/-- General family form of the `ordNumFail_supp` clause. -/
theorem tileFailPiece_biUnion_dependsOnlyOn {α : Type} (A : Finset α)
    (C : α → Finset (FullOmega H.L H.m PrivCoord PrivVal)) {j : ℕ}
    (l : α → ℕ) (T : ∀ a, TileConfig P H j (l a))
    (E : ∀ a, TileFullEmbedding P H PrivCoord PrivVal P_priv (T a))
    (st0 : α → GlobalStageState H.L) (initSign : α → Torus3D H.L → Bool) (A_pass : ℝ)
    {Sp : Finset (FullCoord H.L H.m PrivCoord)}
    (hC : ∀ a ∈ A, ResetGeom.dependsOnlyOn Sp (C a)) (hR : ∀ a ∈ A, (E a).readCoords ⊆ Sp) :
    ResetGeom.dependsOnlyOn Sp (A.biUnion (tileFailPiece C l T E st0 initSign A_pass)) :=
  dependsOnlyOn_biUnion A fun a ha => (E a).dependsOnlyOn_filter (hR a ha) (hC a ha) _

/-- Stage-0 tile reads lie in the spatial support of `B ⊇ U_phys` (initial signs included). -/
lemma readCoords0_sub_fullSpatialSupport {l : ℕ} {T : TileConfig P H 0 l}
    (S : TileSeedEmbedding P H PrivCoord PrivVal P_priv T)
    (privSite : PrivCoord → Torus3D H.L) {B : Finset (Torus3D H.L)}
    (hU : T.U_phys ⊆ B) (hpriv : ∀ k, privSite (S.slotCoord k) ∈ B) :
    S.toFull0.readCoords ⊆ fullSpatialSupport (m := H.m) privSite B := by
  intro c hc
  simp only [TileFullEmbedding.readCoords, TileSeedEmbedding.toFull0, Finset.mem_image,
    Finset.mem_univ, true_and] at hc
  obtain ⟨c', rfl⟩ := hc
  unfold fullSpatialSupport
  simp only [Finset.mem_union, Finset.mem_image, Finset.mem_product, Finset.mem_filter,
    Finset.mem_univ, true_and, and_true]
  rcases c' with k | ⟨x, ⟨_ | r, hr⟩⟩
  · exact Or.inr ⟨S.slotCoord k, hpriv k, rfl⟩
  · exact Or.inl (Or.inl ⟨x.1, hU x.2, rfl⟩)
  · exact Or.inl (Or.inr ⟨(x.1, ⟨r, TileSeedEmbedding.flipIdx0_lt hr⟩), hU x.2, rfl⟩)

/-- **Clock shift**: a stage-`j` tile bound `exp(-(1/2) t_j^{-k/10})` is at most
`exp(-c t_{j+1}^{-γ})` for `γ = k/10` and any `c ≤ (1/2) q^γ` (since `t_{j+1} = q t_j`). -/
lemma tile_exp_le_next (H : HorizonConfig P) (j : ℕ) {c γ : ℝ} (hγ : γ = Freedman.kPar / 10)
    (hc : c ≤ (1 / 2) * P.q ^ γ) :
    Real.exp (-((1 / 2 : ℝ) * H.clock j ^ (-(Freedman.kPar / 10)))) ≤
      Real.exp (-c * H.clock (j + 1) ^ (-γ)) := by
  subst hγ
  apply Real.exp_le_exp.mpr
  have ht := H.clock_pos j
  have hq := P.hq0
  rw [H.clock_succ, Real.mul_rpow hq.le ht.le]
  have hqq : P.q ^ (Freedman.kPar / 10) * P.q ^ (-(Freedman.kPar / 10)) = 1 := by
    rw [← Real.rpow_add hq, add_neg_cancel, Real.rpow_zero]
  have hpos1 : 0 ≤ P.q ^ (-(Freedman.kPar / 10)) * H.clock j ^ (-(Freedman.kPar / 10)) :=
    mul_nonneg (Real.rpow_nonneg hq.le _) (Real.rpow_nonneg ht.le _)
  have key : c * (P.q ^ (-(Freedman.kPar / 10)) * H.clock j ^ (-(Freedman.kPar / 10))) ≤
      (1 / 2) * H.clock j ^ (-(Freedman.kPar / 10)) := by
    calc c * (P.q ^ (-(Freedman.kPar / 10)) * H.clock j ^ (-(Freedman.kPar / 10)))
        ≤ ((1 / 2) * P.q ^ (Freedman.kPar / 10)) *
            (P.q ^ (-(Freedman.kPar / 10)) * H.clock j ^ (-(Freedman.kPar / 10))) :=
          mul_le_mul_of_nonneg_right hc hpos1
      _ = (1 / 2) * H.clock j ^ (-(Freedman.kPar / 10)) := by
          rw [show (1 / 2) * P.q ^ (Freedman.kPar / 10) *
              (P.q ^ (-(Freedman.kPar / 10)) * H.clock j ^ (-(Freedman.kPar / 10))) =
              (1 / 2) * (P.q ^ (Freedman.kPar / 10) * P.q ^ (-(Freedman.kPar / 10))) *
                H.clock j ^ (-(Freedman.kPar / 10)) by ring, hqq, mul_one]
  linarith

/-- **`ordNumFail_cyl` probability clause for stage-`s` tiles** (the `SweepSchedule` convention,
tiles at the entering stage `s`): with `c ≤ (1/2) q^{k/10}`, `γ = k/10`,
`P(Fail a) ≤ exp(-c t_{s+1}^{-γ}) P(C a)`. -/
theorem tileFailPiece_prob_le_next (s : Fin H.m) {α : Type} (A : Finset α)
    (C : α → Finset (FullOmega H.L H.m PrivCoord PrivVal))
    (l : α → ℕ) (T : ∀ a, TileConfig P H s.val (l a))
    (E : ∀ a, TileFullEmbedding P H PrivCoord PrivVal P_priv (T a))
    (st0 : α → GlobalStageState H.L) (initSign : α → Torus3D H.L → Bool) (A_pass : ℝ)
    {c γ : ℝ} (hγ : γ = Freedman.kPar / 10) (hc : c ≤ (1 / 2) * P.q ^ γ)
    (hpast : ∀ a ∈ A, ResetGeom.dependsOnlyOn (Finset.univ \ (E a).readCoords) (C a))
    (htile : ∀ a ∈ A, (tileP (T a)).eventProb (tileNumFailEvent (T a) (st0 a) (initSign a) A_pass) ≤
      Real.exp (-((1 / 2 : ℝ) * (T a).t ^ (-(Freedman.kPar / 10))))) :
    ∀ a ∈ A, (fullProductSpace H.L P.q P.hq0 P.hq_lt1 H.m PrivCoord PrivVal P_priv).eventProb
        (tileFailPiece C l T E st0 initSign A_pass a) ≤
      Real.exp (-c * (H.clock (s.val + 1)) ^ (-γ)) *
        (fullProductSpace H.L P.q P.hq0 P.hq_lt1 H.m PrivCoord PrivVal P_priv).eventProb (C a) :=
  tileFailPiece_prob_le A C l T E st0 initSign A_pass hpast fun a ha =>
    (htile a ha).trans (tile_exp_le_next H s.val hγ hc)

end FieldShapes

end

end Anderson3D.GapAProb
