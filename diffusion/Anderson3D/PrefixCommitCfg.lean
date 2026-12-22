import Anderson3D.PrefixCommitShape
import Anderson3D.PrefixGreenShape
import Anderson3D.GapAExec2Loc

/-!
# The configuration of a tile for a family of horizons

The tile at the integer position `w` (all coordinates `≥ 0`), eventually along the family.

* `siteOrder_chart` : the order of the sites of a small set is the lexicographic order of the positions;
* `StageShape` : side, radii and cap are eventually constant, the side of the torus tends to infinity, the clock is small;
* `TileShape` : one tile. The slots are the image of the fixed list `slotsZ (tileZ b w)`; the sets `Q_tile`, `Q_test`, `Q_0`, `K_0`,
  `U_phys` and the box are images of fixed finite sets, for the first configuration and for the retry; on a fixed window the chart is
  injective, and distances and neighbours are those of the integer positions;
* `StageShape.tile` : the tile at `w` has this shape, eventually.
-/

namespace Anderson3D.PrefixCommit

open Filter Topology Set Anderson3D Anderson3D.StageState Anderson3D.OrdinaryTile Anderson3D.GapA.Sched Anderson3D.GapA.Exec
open Anderson3D.PrefixTree AndersonTools

noncomputable section

/-! ## 1. Order of the sites -/

/-- Lexicographic key of a position. -/
def keyZ (v : Fin 3 → ℤ) : ℤ ×ₗ (ℤ ×ₗ ℤ) := toLex (v 0, toLex (v 1, v 2))

/-- The positions of `A` in lexicographic order. -/
def slotsZ (A : Finset (Fin 3 → ℤ)) : List (Fin 3 → ℤ) := SiteOrd.sortBy keyZ A.toList

lemma mem_slotsZ {A : Finset (Fin 3 → ℤ)} {v : Fin 3 → ℤ} : v ∈ slotsZ A ↔ v ∈ A := by
  unfold slotsZ; rw [(SiteOrd.sortBy_perm _ _).mem_iff, Finset.mem_toList]

lemma slotsZ_nodup (A : Finset (Fin 3 → ℤ)) : (slotsZ A).Nodup := (SiteOrd.sortBy_perm _ _).nodup_iff.2 A.nodup_toList

lemma length_slotsZ (A : Finset (Fin 3 → ℤ)) : (slotsZ A).length = A.card := by
  unfold slotsZ; rw [(SiteOrd.sortBy_perm _ _).length_eq, Finset.length_toList]

lemma balRep_intCast {L : ℕ} [NeZero L] {k : ℤ} (hk : 2 * k.natAbs < L) : Operator.balRep1D L (k : ZMod L) = k := by
  have hL : (0 : ℤ) < L := by exact_mod_cast NeZero.pos L
  have h1 : (((k : ZMod L).val : ℕ) : ℤ) = k % L := ZMod.val_intCast k
  unfold Operator.balRep1D
  rw [h1]
  rcases le_or_gt 0 k with h | h
  · rw [Int.emod_eq_of_lt h (by omega), ite_eq_left (by omega)]
  · have h2 : k % (L : ℤ) = k + L := by
      rw [← Int.add_emod_right]; exact Int.emod_eq_of_lt (by omega) (by omega)
    rw [h2, ite_eq_right (by omega)]; omega

/-- Positions of `A` differ by less than `L / 9` in each coordinate. -/
def SmallZ (L : ℕ) (A : Finset (Fin 3 → ℤ)) : Prop := ∀ u ∈ A, ∀ v ∈ A, ∀ a, 9 * (u a - v a).natAbs < L

section Order

variable {L : ℕ} [NeZero L] (o : Torus3D L) {A : Finset (Fin 3 → ℤ)}

lemma chart_dist {u v : Fin 3 → ℤ} (h : ∀ a, 2 * (u a - v a).natAbs ≤ L) (a : Fin 3) :
    ResetGeom.zmodDist (coordChart o 0 u a) (coordChart o 0 v a) = (u a - v a).natAbs := by
  unfold coordChart
  simpa using PrefixGreen.zmodDist_eq (o a) (u a) (v a) (h a)

lemma chart_injOn (hA : SmallZ L A) : Set.InjOn (coordChart o 0) (A : Set (Fin 3 → ℤ)) := fun u hu v hv h => funext fun a => by
  have h1 := chart_dist o (fun a => by have := hA u hu v hv a; omega) a (u := u) (v := v)
  rw [h, ResetGeom.zmodDist_self] at h1
  omega

lemma chart_linf {u v : Fin 3 → ℤ} (h : ∀ a, 2 * (u a - v a).natAbs ≤ L) :
    ResetGeom.torusLinfDist L (coordChart o 0 u) (coordChart o 0 v) = dZ u v := by
  refine eq_of_forall_ge_iff fun r => ?_
  unfold ResetGeom.torusLinfDist
  rw [dZ_le, max_le_iff, max_le_iff, chart_dist o h, chart_dist o h, chart_dist o h, Fin.forall_fin_succ, Fin.forall_fin_two]
  rfl

lemma chart_adj {u v : Fin 3 → ℤ} (h : ∀ a, 2 * (u a - v a).natAbs ≤ L) :
    ResetGeom.torusAdj L (coordChart o 0 u) (coordChart o 0 v) ↔ ∑ a : Fin 3, (u a - v a).natAbs = 1 := by
  unfold ResetGeom.torusAdj ResetGeom.torusL1Dist
  simp only [chart_dist o h]

lemma keyZ_injective : Function.Injective keyZ := fun u v h => by
  have h1 := congrArg ofLex h
  simp only [keyZ, ofLex_toLex, Prod.mk.injEq] at h1
  have h2 := congrArg ofLex h1.2
  simp only [ofLex_toLex, Prod.mk.injEq] at h2
  funext i; fin_cases i
  · exact h1.1
  · exact h2.1
  · exact h2.2

lemma keyZ_le_sub (c u v : Fin 3 → ℤ) : keyZ (u - c) ≤ keyZ (v - c) ↔ keyZ u ≤ keyZ v := by
  unfold keyZ
  simp only [Prod.Lex.toLex_le_toLex, Pi.sub_apply]
  omega

lemma sortBy_mapOn {α β κ κ' : Type*} [LinearOrder κ] [LinearOrder κ'] (g : α → β) {f : α → κ} {f' : β → κ'} (l : List α)
    (h : ∀ x ∈ l, ∀ y ∈ l, f' (g x) ≤ f' (g y) ↔ f x ≤ f y) :
    SiteOrd.sortBy f' (l.map g) = (SiteOrd.sortBy f l).map g := by
  unfold SiteOrd.sortBy
  refine (List.map_mergeSort fun a ha b hb => ?_).symm
  exact decide_eq_decide.2 (h a ha b hb).symm

/-- **The order of the sites of a small set** is the lexicographic order of the positions. -/
theorem siteOrder_chart (hne : A.Nonempty) (hA : SmallZ L A) :
    SiteOrd.siteOrder (A.image (coordChart o 0)) = (slotsZ A).map (coordChart o 0) := by
  have hinj := chart_injOn o hA
  have hdiam : ∀ x ∈ A.image (coordChart o 0), ∀ y ∈ A.image (coordChart o 0), 3 * ResetGeom.torusL1Dist L x y < L := by
    intro x hx y hy
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hy
    have h1 := hA u hu v hv
    have h2 : ∀ a, 2 * (u a - v a).natAbs ≤ L := fun a => by have := h1 a; omega
    unfold ResetGeom.torusL1Dist
    simp only [chart_dist o h2, Fin.sum_univ_three]
    have := h1 0; have := h1 1; have := h1 2
    omega
  obtain ⟨a₀, ha₀, h0⟩ := Finset.mem_image.1 (StageTrans.unwrappedAnchor_spec _ (hne.image _) hdiam).1
  unfold SiteOrd.siteOrder slotsZ
  rw [← h0, ← sortBy_mapOn (coordChart o 0) (f := keyZ) (f' := SiteOrd.key (coordChart o 0 a₀)) A.toList ?_]
  · refine SiteOrd.sortBy_congr (SiteOrd.key_injective _) ?_
    refine (List.perm_ext_iff_of_nodup (Finset.nodup_toList _) ?_).2 fun x => ?_
    · exact (List.nodup_map_iff_inj_on A.nodup_toList).2 fun u hu v hv h =>
        hinj (Finset.mem_toList.1 hu) (Finset.mem_toList.1 hv) h
    · rw [Finset.mem_toList, Finset.mem_image, List.mem_map]
      exact exists_congr fun a => and_congr Finset.mem_toList.symm Iff.rfl
  · have hkey : ∀ u ∈ A, SiteOrd.key (coordChart o 0 a₀) (coordChart o 0 u) = keyZ (u - a₀) := fun u hu => by
      have h1 : ∀ a, Operator.torusRep L (coordChart o 0 u - coordChart o 0 a₀) a = u a - a₀ a := fun a => by
        have h2 : (coordChart o 0 u - coordChart o 0 a₀) a = ((u a - a₀ a : ℤ) : ZMod L) := by
          simp only [coordChart, Pi.sub_apply, Pi.zero_apply]; push_cast; ring
        unfold Operator.torusRep
        rw [h2]
        exact balRep_intCast (by have := hA u hu a₀ ha₀ a; omega)
      unfold SiteOrd.key keyZ
      simp only [h1, Pi.sub_apply]
    intro u hu v hv
    rw [hkey u (Finset.mem_toList.1 hu), hkey v (Finset.mem_toList.1 hv)]
    exact keyZ_le_sub _ _ _

end Order

/-! ## 2. One tile -/

section Family

variable {X : Type*} {l : ℝ → Filter X} {C C' : Set ℝ} {P : ℝ → X → ScaleParams} {H : ∀ κ x, HorizonConfig (P κ x)}

/-- Shape constants of a stage: side, cascade radius `R0`, test buffer, cascade cap, alarm radius, late flag. -/
structure ShapeConst where
  b : ℕ
  R0 : ℕ
  β : ℕ
  Bc : ℕ
  Ra : ℕ
  late : Bool

namespace ShapeConst

/-- Cascade radius. -/
def casc (c : ShapeConst) : ℕ := (c.Bc + 1) * c.R0

/-- Tested radius. -/
def test (c : ShapeConst) : ℕ := c.casc + c.β

/-- Radius of the box. -/
def box (c : ShapeConst) : ℕ := c.test + (10 * c.casc + 2 * c.b)

end ShapeConst

/-- **The shape of a stage is eventually constant.** -/
structure StageShape (l : ℝ → Filter X) (C : Set ℝ) (I : ∀ κ x, SchedInp (P κ x) (H κ x)) (s : ∀ κ x, Fin (H κ x).m) (c : ShapeConst) :
    Prop where
  hb : 1 ≤ c.b
  L_top : ∀ κ ∈ C, Tendsto (fun x => (H κ x).L) (l κ) atTop
  side : ∀ κ ∈ C, ∀ᶠ x in l κ, side (H κ x) (s κ x).val = c.b
  R0 : ∀ κ ∈ C, ∀ᶠ x in l κ, Nat.ceil ((H κ x).clock (s κ x).val ^ (-Freedman.uPar)) = c.R0
  buf : ∀ κ ∈ C, ∀ᶠ x in l κ, buf5 (H κ x) (s κ x).val = c.β
  cap : ∀ κ ∈ C, ∀ᶠ x in l κ, (I κ x).B = c.Bc
  alarm : ∀ κ ∈ C, ∀ᶠ x in l κ, Nat.ceil (10 * (H κ x).clock (s κ x).val ^ (-Freedman.chiPar)) = c.Ra
  late : ∀ κ ∈ C, ∀ᶠ x in l κ, decide ((H κ x).lam > (H κ x).clock (s κ x).val ^ Freedman.aPar) = c.late
  small : ∀ κ ∈ C, ∀ᶠ x in l κ, (H κ x).clock (s κ x).val ≤ schedTstar (I κ x).B

lemma StageShape.mono {I : ∀ κ x, SchedInp (P κ x) (H κ x)} {s : ∀ κ x, Fin (H κ x).m} {c : ShapeConst} (h : StageShape l C I s c)
    (hC : C' ⊆ C) : StageShape l C' I s c :=
  ⟨h.hb, fun κ hκ => h.L_top κ (hC hκ), fun κ hκ => h.side κ (hC hκ), fun κ hκ => h.R0 κ (hC hκ), fun κ hκ => h.buf κ (hC hκ),
    fun κ hκ => h.cap κ (hC hκ), fun κ hκ => h.alarm κ (hC hκ), fun κ hκ => h.late κ (hC hκ), fun κ hκ => h.small κ (hC hκ)⟩

/-- The chart of a stage. -/
abbrev chartOf {P : ScaleParams} {H : HorizonConfig P} (I : SchedInp P H) (s : Fin H.m) : (Fin 3 → ℤ) → Torus3D H.L := coordChart (I.o s.val) 0

/-- The tile at the position `w`. -/
def tileK {P : ScaleParams} {H : HorizonConfig P} (I : SchedInp P H) (s : Fin H.m) (w : Fin 3 → ℤ) : Fin (I.grid s).nT :=
  (I.grid s).tileOf (chartOf I s w)

/-- **Shape of one tile**, for one horizon. `W` is a finite window of positions. -/
structure TileShape {P : ScaleParams} {H : HorizonConfig P} (I : SchedInp P H) (s : Fin H.m) (c : ShapeConst) (w : Fin 3 → ℤ) (W : Finset (Fin 3 → ℤ))
    (aux : Bool) : Prop where
  slots : (I.cfg s (tileK I s w) aux).slotList = (slotsZ (tileZ c.b w)).map (chartOf I s)
  num : (I.cfg s (tileK I s w) aux).numSlots = (tileZ c.b w).card
  allAux : (I.cfg s (tileK I s w) aux).allAux = aux
  isLate : (I.cfg s (tileK I s w) aux).isLate = c.late
  cap : (I.cfg s (tileK I s w) aux).B_cap = c.Bc
  R0 : (I.cfg s (tileK I s w) aux).R0 = c.R0
  Ralarm : (I.cfg s (tileK I s w) aux).Ralarm = c.Ra
  tile : (I.cfg s (tileK I s w) aux).Q_tile = (tileZ c.b w).image (chartOf I s)
  test : (I.cfg s (tileK I s w) aux).Q_test = (enlZ (tileZ c.b w) c.test).image (chartOf I s)
  Q0 : (I.cfg s (tileK I s w) aux).Q_0 = (enlZ (tileZ c.b w) (c.test + c.b)).image (chartOf I s)
  K0 : (I.cfg s (tileK I s w) aux).K_0 = (enlZ (tileZ c.b w) c.casc).image (chartOf I s)
  phys : (I.cfg s (tileK I s w) aux).U_phys = (enlZ (tileZ c.b w) c.casc).image (chartOf I s)
  box : schedBox I s (tileK I s w) = (enlZ (tileZ c.b w) c.box).image (chartOf I s)
  colour : (I.grid s).colour (tileK I s w) = colZ c.b w
  near : ∀ u ∈ W, ∀ v ∈ W, ∀ a, 2 * (u a - v a).natAbs ≤ H.L
  inj : Set.InjOn (chartOf I s) (W : Set (Fin 3 → ℤ))
  dist : ∀ u ∈ W, ∀ v ∈ W, ResetGeom.torusLinfDist H.L (chartOf I s u) (chartOf I s v) = dZ u v
  adj : ∀ u ∈ W, ∀ v ∈ W, ResetGeom.torusAdj H.L (chartOf I s u) (chartOf I s v) ↔ ∑ a : Fin 3, (u a - v a).natAbs = 1

lemma smallZ_eventually {l : Filter X} {L : X → ℕ} (hL : Tendsto L l atTop) (A : Finset (Fin 3 → ℤ)) :
    ∀ᶠ x in l, SmallZ (L x) A :=
  (Filter.eventually_all_finset A).2 fun u _ => (Filter.eventually_all_finset A).2 fun v _ => Filter.eventually_all.2 fun a =>
    hL.eventually_gt_atTop (9 * (u a - v a).natAbs)

/-- **The tile at `w` has this shape, eventually.** -/
theorem StageShape.tile {I : ∀ κ x, SchedInp (P κ x) (H κ x)} {s : ∀ κ x, Fin (H κ x).m} {c : ShapeConst} (h : StageShape l C I s c)
    {w : Fin 3 → ℤ} (hw : ∀ a, 0 ≤ w a) (W : Finset (Fin 3 → ℤ)) {κ : ℝ} (hκ : κ ∈ C) :
    ∀ᶠ x in l κ, ∀ aux, TileShape (I κ x) (s κ x) c w W aux := by
  filter_upwards [regAx_eventually (h.L_top κ hκ) h.hb hw, smallZ_eventually (h.L_top κ hκ) W,
    smallZ_eventually (h.L_top κ hκ) (tileZ c.b w), h.side κ hκ, h.R0 κ hκ, h.buf κ hκ, h.cap κ hκ, h.alarm κ hκ, h.late κ hκ]
    with x hreg hW hA h1 h2 h3 h4 h5 h6 aux
  have hr : ∀ a, RegAx (H κ x).L ((I κ x).grid (s κ x)).b (w a) := fun a => by
    change RegAx _ (Anderson3D.GapA.Sched.side (H κ x) (s κ x).val) _; rw [h1]; exact hreg a
  have hen : ∀ r, enl (((I κ x).grid (s κ x)).tile (tileK (I κ x) (s κ x) w)) r = (enlZ (tileZ c.b w) r).image (chartOf (I κ x) (s κ x)) :=
    fun r => by
      have h7 := enl_tile_eq hr r
      change _ = (enlZ (tileZ (Anderson3D.GapA.Sched.side (H κ x) (s κ x).val) w) r).image _ at h7
      rw [h1] at h7
      exact h7
  have ht : ((I κ x).grid (s κ x)).tile (tileK (I κ x) (s κ x) w) = (tileZ c.b w).image (chartOf (I κ x) (s κ x)) := by
    ext y
    have h7 := mem_tile_iff hr y
    change _ ↔ ∃ u ∈ tileZ (Anderson3D.GapA.Sched.side (H κ x) (s κ x).val) w, _ at h7
    rw [h1] at h7
    refine h7.trans ?_
    rw [Finset.mem_image]
    exact exists_congr fun v => and_congr_right fun _ => eq_comm
  have hc : cascR (H κ x) (s κ x).val (I κ x).B = c.casc := by unfold cascR ShapeConst.casc; rw [h2, h4]
  have hte : testR (H κ x) (s κ x).val (I κ x).B = c.test := by unfold testR ShapeConst.test; rw [hc, h3]
  have hbo : boxR (H κ x) (s κ x).val (I κ x).B = c.box := by unfold boxR ShapeConst.box; rw [hte, hc, h1]
  have hne : (tileZ c.b w).Nonempty := ⟨w, self_mem_tileZ h.hb w⟩
  have hsl : ((I κ x).cfg (s κ x) (tileK (I κ x) (s κ x) w) aux).slotList =
      (slotsZ (tileZ c.b w)).map (chartOf (I κ x) (s κ x)) := by
    change SiteOrd.siteOrder _ = _
    rw [ht]; exact siteOrder_chart _ hne hA
  have hn : ∀ u ∈ W, ∀ v ∈ W, ∀ a, 2 * (u a - v a).natAbs ≤ (H κ x).L := fun u hu v hv a => by have := hW u hu v hv a; omega
  exact
    { slots := hsl
      num := by unfold TileConfig.numSlots; rw [hsl, List.length_map, length_slotsZ]
      allAux := rfl
      isLate := h6
      cap := h4
      R0 := h2
      Ralarm := h5
      tile := ((I κ x).cfg_Qtile _ _ _).trans ht
      test := by change enl _ _ = _; rw [hte]; exact hen _
      Q0 := by change enl _ _ = _; rw [hte, h1]; exact hen _
      K0 := by change enl _ _ = _; rw [hc]; exact hen _
      phys := by change enl _ _ = _; rw [hc]; exact hen _
      box := by change enl _ _ = _; rw [hbo]; exact hen _
      colour := by
        have h7 := colour_chart hr
        change _ = colZ (Anderson3D.GapA.Sched.side (H κ x) (s κ x).val) w at h7
        rw [h1] at h7
        exact h7
      near := hn
      inj := chart_injOn _ hW
      dist := fun u hu v hv => chart_linf _ (hn u hu v hv)
      adj := fun u hu v hv => chart_adj _ (hn u hu v hv) }

end Family

end

end Anderson3D.PrefixCommit
