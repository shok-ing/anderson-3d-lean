import Anderson3D.TileScalarMoments

/-!
# Part A, concrete schedule 1: the tile grid of the torus

The torus side `L` is an
arbitrary number `≥ b`, not a multiple of the tile side `b`: the last tile of each axis absorbs the
remainder, so tiles have side in `[b, 2b)`.

* `blk`, `axCol`: tile index and colour on one axis.  Sixteen colours per axis serve every `L`,
  wrap-around included.
* `Grid`: tile side and offset; `Grid.tileOf`, `Grid.tile`, `Grid.colour`.
* `Grid.sep`: sites of distinct tiles of one colour are at `L∞` distance `> 7 b`.
* `Grid.linf_lt_of_same`: a tile has `L∞` diameter `< 2 b`.
* `enl`: `L∞` neighbourhoods of a set, with cardinality, separation and overlap bounds.
-/

namespace Anderson3D.GapA.Sched

open Anderson3D Anderson3D.StageState Anderson3D.OrdinaryTile

noncomputable section

/-! ## 1. One axis -/

/-- Tile index of the coordinate `v` for tiles of side `b`; the last tile absorbs the remainder. -/
def blk (L b v : ℕ) : ℕ := min (v / b) (L / b - 1)

/-- Axis colour of tile `i` among `M`: residue mod `8`, with fresh colours on the last incomplete
period. -/
def axCol (M i : ℕ) : ℕ := if i < 8 * (M / 8) then i % 8 else 8 + i % 8

lemma axCol_lt (M i : ℕ) : axCol M i < 16 := by
  unfold axCol; split_ifs <;> omega

lemma blkCount_pos {L b : ℕ} (hb : 1 ≤ b) (hbL : b ≤ L) : 0 < L / b := Nat.div_pos hbL hb

lemma blk_lt {L b : ℕ} (hb : 1 ≤ b) (hbL : b ≤ L) (v : ℕ) : blk L b v < L / b := by
  have := blkCount_pos hb hbL
  unfold blk; omega

lemma blk_lower (L b v : ℕ) : blk L b v * b ≤ v :=
  (Nat.mul_le_mul_right b (min_le_left _ _)).trans (Nat.div_mul_le_self v b)

/-- A tile which is not the last one has side `b`. -/
lemma blk_upper {L b : ℕ} (hb : 1 ≤ b) {v : ℕ} (h : blk L b v + 1 < L / b) :
    v < blk L b v * b + b := by
  have h1 : blk L b v = v / b := by unfold blk at h ⊢; omega
  rw [h1]
  exact Nat.lt_div_mul_add (a := v) hb

/-- Every tile has side `< 2 b`. -/
lemma blk_upper_two {L b : ℕ} (hb : 1 ≤ b) (hbL : b ≤ L) {v : ℕ} (hv : v < L) :
    v < blk L b v * b + 2 * b := by
  by_cases h : blk L b v + 1 < L / b
  · have := blk_upper hb h; omega
  · have h0 := blk_lt hb hbL v
    have h1 : blk L b v + 1 = L / b := by omega
    have h2 : L < L / b * b + b := Nat.lt_div_mul_add hb
    rw [← h1, Nat.add_mul, Nat.one_mul] at h2
    omega

/-- Two tiles of one axis colour, in both directions around the circle. -/
lemma axCol_gap {M i j : ℕ} (hij : i < j) (hj : j < M) (h : axCol M i = axCol M j) :
    i + 8 ≤ j ∧ j + 8 ≤ M + i ∧ (j + 1 = M → 7 ≤ i) := by
  unfold axCol at h
  split_ifs at h <;> omega

lemma blk_sep {L b : ℕ} (hb : 1 ≤ b) (hbL : b ≤ L) {v v' : ℕ} (hv' : v' < L)
    (hij : blk L b v < blk L b v') (h : axCol (L / b) (blk L b v) = axCol (L / b) (blk L b v')) :
    v + 7 * b < v' ∧ v' + 7 * b < L + v := by
  have hj := blk_lt hb hbL v'
  obtain ⟨h1, h2, h3⟩ := axCol_gap hij hj h
  have hvl := blk_lower L b v
  have hvu := blk_upper (L := L) (v := v) hb (by omega)
  have hvl' := blk_lower L b v'
  have hML : L / b * b ≤ L := Nat.div_mul_le_self L b
  have m1 := Nat.mul_le_mul_right b h1
  have m2 := Nat.mul_le_mul_right b h2
  rw [Nat.add_mul] at m1
  rw [Nat.add_mul, Nat.add_mul] at m2
  refine ⟨by omega, ?_⟩
  by_cases hl : blk L b v' + 1 < L / b
  · have := blk_upper hb hl; omega
  · have m3 := Nat.mul_le_mul_right b (h3 (by omega))
    omega

section Axis

variable {L : ℕ} [NeZero L]

lemma zmodDist_of_val_le {a c : ZMod L} (h : a.val ≤ c.val) :
    ResetGeom.zmodDist a c = min (c.val - a.val) (L - (c.val - a.val)) := by
  rw [ResetGeom.zmodDist_comm, zmodDist_eq_zmodAbs_sub]
  unfold TrialUpdates.zmodAbs
  rw [ZMod.val_sub h]

lemma zmodDist_sub_right (a c o : ZMod L) :
    ResetGeom.zmodDist (a - o) (c - o) = ResetGeom.zmodDist a c := by
  unfold ResetGeom.zmodDist
  rw [sub_sub_sub_cancel_right, sub_sub_sub_cancel_right]

lemma zmodDist_gt_of_col {b : ℕ} (hb : 1 ≤ b) (hbL : b ≤ L) (a c : ZMod L)
    (hne : blk L b a.val ≠ blk L b c.val)
    (h : axCol (L / b) (blk L b a.val) = axCol (L / b) (blk L b c.val)) :
    7 * b < ResetGeom.zmodDist a c := by
  wlog hlt : blk L b a.val < blk L b c.val generalizing a c
  · rw [ResetGeom.zmodDist_comm]
    exact this c a hne.symm h.symm (by omega)
  obtain ⟨h1, h2⟩ := blk_sep hb hbL (ZMod.val_lt c) hlt h
  rw [zmodDist_of_val_le (by omega)]
  exact lt_min (by omega) (by omega)

lemma zmodDist_lt_of_blk {b : ℕ} (hb : 1 ≤ b) (hbL : b ≤ L) (a c : ZMod L)
    (h : blk L b a.val = blk L b c.val) : ResetGeom.zmodDist a c < 2 * b := by
  wlog hle : a.val ≤ c.val generalizing a c
  · rw [ResetGeom.zmodDist_comm]
    exact this c a h.symm (by omega)
  have h1 := blk_lower L b a.val
  have h2 := blk_upper_two hb hbL (ZMod.val_lt c)
  rw [← h] at h2
  rw [zmodDist_of_val_le hle]
  exact lt_of_le_of_lt (min_le_left _ _) (by omega)

end Axis

/-! ## 2. The grid -/

/-- Number of colours. -/
abbrev schedNc : ℕ := 16 ^ 3

lemma schedNc_eq : schedNc = 4096 := by norm_num [schedNc]

/-- A tiling of the torus: side `b ≤ L` and an offset. -/
structure Grid (L : ℕ) [NeZero L] where
  b : ℕ
  hb : 1 ≤ b
  hbL : b ≤ L
  o : Torus3D L

namespace Grid

variable {L : ℕ} [NeZero L] (G : Grid L)

/-- Tiles per axis. -/
abbrev M : ℕ := L / G.b

/-- Number of tiles. -/
abbrev nT : ℕ := G.M ^ 3

/-- Axis index of the tile of `x`. -/
def idx (x : Torus3D L) (a : Fin 3) : Fin G.M :=
  ⟨blk L G.b (x a - G.o a).val, blk_lt G.hb G.hbL _⟩

/-- Tile of `x`. -/
def tileOf (x : Torus3D L) : Fin G.nT := finFunctionFinEquiv (G.idx x)

/-- Sites of tile `k`. -/
def tile (k : Fin G.nT) : Finset (Torus3D L) := Finset.univ.filter fun x => G.tileOf x = k

/-- Colour of tile `k`. -/
def colour (k : Fin G.nT) : Fin schedNc :=
  finFunctionFinEquiv fun a => ⟨axCol G.M (finFunctionFinEquiv.symm k a).val, axCol_lt _ _⟩

lemma mem_tile {k : Fin G.nT} {x : Torus3D L} : x ∈ G.tile k ↔ G.tileOf x = k := by
  simp [tile]

lemma tileOf_eq_iff (x y : Torus3D L) : G.tileOf x = G.tileOf y ↔ ∀ a, G.idx x a = G.idx y a := by
  unfold tileOf
  rw [EmbeddingLike.apply_eq_iff_eq, funext_iff]

lemma colour_tileOf_eq {x y : Torus3D L} (h : G.colour (G.tileOf x) = G.colour (G.tileOf y))
    (a : Fin 3) : axCol G.M (G.idx x a).val = axCol G.M (G.idx y a).val := by
  unfold colour tileOf at h
  rw [EmbeddingLike.apply_eq_iff_eq] at h
  have := congrFun h a
  simpa [Equiv.symm_apply_apply] using this

lemma zmodDist_le_linf (x y : Torus3D L) (a : Fin 3) :
    ResetGeom.zmodDist (x a) (y a) ≤ ResetGeom.torusLinfDist L x y := by
  unfold ResetGeom.torusLinfDist
  fin_cases a
  · exact le_max_left _ _
  · exact (le_max_left _ _).trans (le_max_right _ _)
  · exact (le_max_right _ _).trans (le_max_right _ _)

/-- **Separation of the tiles of one colour**, for every torus side. -/
theorem sep {x y : Torus3D L} (hne : G.tileOf x ≠ G.tileOf y)
    (hc : G.colour (G.tileOf x) = G.colour (G.tileOf y)) :
    7 * G.b < ResetGeom.torusLinfDist L x y := by
  rw [Ne, tileOf_eq_iff, not_forall] at hne
  obtain ⟨a, ha⟩ := hne
  have h1 := G.colour_tileOf_eq hc a
  have h2 := zmodDist_gt_of_col G.hb G.hbL (x a - G.o a) (y a - G.o a)
    (fun h => ha (Fin.ext h)) h1
  rw [zmodDist_sub_right] at h2
  exact h2.trans_le (zmodDist_le_linf x y a)

/-- **Tile diameter.** -/
theorem linf_lt_of_same {x y : Torus3D L} (h : G.tileOf x = G.tileOf y) :
    ResetGeom.torusLinfDist L x y < 2 * G.b := by
  rw [tileOf_eq_iff] at h
  have key : ∀ a, ResetGeom.zmodDist (x a) (y a) < 2 * G.b := fun a => by
    rw [← zmodDist_sub_right (x a) (y a) (G.o a)]
    exact zmodDist_lt_of_blk G.hb G.hbL _ _ (congrArg Fin.val (h a))
  unfold ResetGeom.torusLinfDist
  exact max_lt (key 0) (max_lt (key 1) (key 2))

/-- No tile is empty. -/
theorem tile_nonempty (k : Fin G.nT) : (G.tile k).Nonempty := by
  let i : Fin 3 → Fin G.M := finFunctionFinEquiv.symm k
  refine ⟨fun a => G.o a + (((i a).val * G.b : ℕ) : ZMod L), ?_⟩
  rw [mem_tile]
  unfold tileOf
  rw [← Equiv.eq_symm_apply]
  funext a
  apply Fin.ext
  change blk L G.b (G.o a + (((i a).val * G.b : ℕ) : ZMod L) - G.o a).val = (i a).val
  have hi : (i a).val < L / G.b := (i a).isLt
  have hlt : (i a).val * G.b < L := by
    have h1 := Nat.mul_le_mul_right G.b (Nat.succ_le_of_lt hi)
    have h2 := Nat.div_mul_le_self L G.b
    have h3 := G.hb
    rw [Nat.succ_mul] at h1
    omega
  rw [add_sub_cancel_left, ZMod.val_natCast_of_lt hlt]
  unfold blk
  rw [Nat.mul_div_cancel _ G.hb]
  omega

end Grid

/-! ## 3. Neighbourhoods -/

section Enl

variable {L : ℕ} [NeZero L]

/-- Closed `L∞` neighbourhood of radius `r`. -/
def enl (S : Finset (Torus3D L)) (r : ℕ) : Finset (Torus3D L) :=
  Finset.univ.filter fun z => ∃ x ∈ S, ResetGeom.torusLinfDist L x z ≤ r

lemma mem_enl {S : Finset (Torus3D L)} {r : ℕ} {z : Torus3D L} :
    z ∈ enl S r ↔ ∃ x ∈ S, ResetGeom.torusLinfDist L x z ≤ r := by simp [enl]

lemma subset_enl (S : Finset (Torus3D L)) (r : ℕ) : S ⊆ enl S r := fun x hx =>
  mem_enl.2 ⟨x, hx, by rw [torusLinfDist_self]; exact Nat.zero_le _⟩

lemma enl_mono (S : Finset (Torus3D L)) {r r' : ℕ} (h : r ≤ r') : enl S r ⊆ enl S r' := fun z hz => by
  obtain ⟨x, hx, hd⟩ := mem_enl.1 hz
  exact mem_enl.2 ⟨x, hx, hd.trans h⟩

/-- Outside the larger neighbourhood one is far from the smaller one. -/
lemma lt_linf_of_notMem_enl {S : Finset (Torus3D L)} {r r' : ℕ} {y a : Torus3D L}
    (hy : y ∉ enl S (r + r')) (ha : a ∈ enl S r) : r' < ResetGeom.torusLinfDist L y a := by
  obtain ⟨x, hx, hd⟩ := mem_enl.1 ha
  by_contra hcon
  refine hy (mem_enl.2 ⟨x, hx, ?_⟩)
  have h1 := torusLinfDist_triangle L x a y
  rw [torusLinfDist_symm L a y] at h1
  omega

end Enl

namespace Grid

variable {L : ℕ} [NeZero L] (G : Grid L)

/-- A neighbourhood of a tile lies in the ball of radius `2 b + r` around each site of the tile. -/
lemma enl_sub_ball {k : Fin G.nT} {r : ℕ} {x z : Torus3D L} (hx : x ∈ G.tile k)
    (hz : z ∈ enl (G.tile k) r) : ResetGeom.torusLinfDist L x z ≤ 2 * G.b + r := by
  obtain ⟨y, hy, hd⟩ := mem_enl.1 hz
  have h1 := G.linf_lt_of_same ((G.mem_tile.1 hx).trans (G.mem_tile.1 hy).symm)
  have h2 := torusLinfDist_triangle L x y z
  omega

lemma enl_card_le (k : Fin G.nT) (r : ℕ) :
    (enl (G.tile k) r).card ≤ (2 * (2 * G.b + r) + 1) ^ 3 := by
  obtain ⟨x, hx⟩ := G.tile_nonempty k
  refine (Finset.card_le_card fun z hz => ?_).trans (card_torusLinfBall_le L x (2 * G.b + r))
  exact Finset.mem_filter.2 ⟨Finset.mem_univ _, G.enl_sub_ball hx hz⟩

lemma enl_diam {k : Fin G.nT} {r : ℕ} {z z' : Torus3D L} (hz : z ∈ enl (G.tile k) r)
    (hz' : z' ∈ enl (G.tile k) r) : ResetGeom.torusLinfDist L z z' ≤ 2 * G.b + 2 * r := by
  obtain ⟨y, hy, hd⟩ := mem_enl.1 hz
  have h1 := G.enl_sub_ball hy hz'
  have h2 := torusLinfDist_triangle L z y z'
  rw [torusLinfDist_symm L z y] at h2
  omega

/-- **Separation of the neighbourhoods of two tiles of one colour.** -/
theorem enl_sep {k k' : Fin G.nT} (hne : k ≠ k') (hc : G.colour k = G.colour k') {r r' : ℕ}
    {z z' : Torus3D L} (hz : z ∈ enl (G.tile k) r) (hz' : z' ∈ enl (G.tile k') r') :
    7 * G.b < ResetGeom.torusLinfDist L z z' + r + r' := by
  obtain ⟨x, hx, hd⟩ := mem_enl.1 hz
  obtain ⟨y, hy, hd'⟩ := mem_enl.1 hz'
  have ex := G.mem_tile.1 hx
  have ey := G.mem_tile.1 hy
  subst ex ey
  have h := G.sep hne hc
  have h1 := torusLinfDist_triangle L x z y
  have h2 := torusLinfDist_triangle L z z' y
  rw [torusLinfDist_symm L z' y] at h2
  omega

lemma enl_disjoint {k k' : Fin G.nT} (hne : k ≠ k') (hc : G.colour k = G.colour k') {r : ℕ}
    (hr : 2 * r ≤ 7 * G.b) : Disjoint (enl (G.tile k) r) (enl (G.tile k') r) := by
  refine Finset.disjoint_left.2 fun z hz hz' => ?_
  have := G.enl_sep hne hc hz hz'
  rw [torusLinfDist_self] at this
  omega

/-- **Bounded overlap**: at most `4096` tiles come within `r ≤ 7b/2` of a point. -/
theorem enl_overlap {r : ℕ} (hr : 2 * r ≤ 7 * G.b) (x : Torus3D L) :
    (Finset.univ.filter fun k => x ∈ enl (G.tile k) r).card ≤ schedNc := by
  classical
  have hinj : Set.InjOn G.colour
      ((Finset.univ.filter fun k => x ∈ enl (G.tile k) r : Finset _) : Set _) := by
    intro k hk k' hk' hc
    by_contra hne
    exact Finset.disjoint_left.1 (G.enl_disjoint hne hc hr)
      (Finset.mem_filter.1 (Finset.mem_coe.1 hk)).2 (Finset.mem_filter.1 (Finset.mem_coe.1 hk')).2
  calc _ = ((Finset.univ.filter fun k => x ∈ enl (G.tile k) r).image G.colour).card :=
        (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Finset.univ : Finset (Fin schedNc)).card := Finset.card_le_card (Finset.subset_univ _)
    _ = schedNc := by simp

end Grid

/-! ## 4. Colour-major order -/

/-- All indices, colour by colour. -/
def colourOrder {n c : ℕ} (col : Fin n → Fin c) : List (Fin n) :=
  (List.finRange c).flatMap fun a => (List.finRange n).filter fun k => col k = a

lemma mem_colourOrder {n c : ℕ} (col : Fin n → Fin c) (k : Fin n) : k ∈ colourOrder col := by
  simp [colourOrder]

lemma colourOrder_nodup {n c : ℕ} (col : Fin n → Fin c) : (colourOrder col).Nodup := by
  unfold colourOrder
  rw [List.nodup_flatMap]
  refine ⟨fun a _ => (List.nodup_finRange n).filter _, ?_⟩
  refine (List.nodup_finRange c).imp ?_
  intro a a' hne k hk hk'
  simp only [List.mem_filter, decide_eq_true_eq] at hk hk'
  exact hne (hk.2.symm.trans hk'.2)

/-- Colours never decrease along the order. -/
lemma colourOrder_sorted {n c : ℕ} (col : Fin n → Fin c) :
    (colourOrder col).Pairwise fun k k' => col k ≤ col k' := by
  unfold colourOrder
  rw [List.pairwise_flatMap]
  refine ⟨fun a _ => ?_, ?_⟩
  · refine List.Pairwise.imp_of_mem (R := fun _ _ => True) ?_ (List.pairwise_of_forall fun _ _ => trivial)
    intro k k' hk hk' _
    simp only [List.mem_filter, decide_eq_true_eq] at hk hk'
    rw [hk.2, hk'.2]
  · refine (List.pairwise_lt_finRange c).imp ?_
    intro a a' hlt k hk k' hk'
    simp only [List.mem_filter, decide_eq_true_eq] at hk hk'
    rw [hk.2, hk'.2]; exact hlt.le

end

end Anderson3D.GapA.Sched
