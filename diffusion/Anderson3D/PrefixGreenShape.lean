import Anderson3D.PrefixGreenPorts
import Anderson3D.GapASchedConfig

/-!
# Finitely many shapes of tiles

The tile `k` of a grid is a box: corner `corner G k`, sides `tw G k a`.  The side is `b`, and in the last
tile of an axis it is `b + L % b < 2 b`.  This holds for every tile, also for a box that crosses the origin
of the coordinates: positions are integers and are read modulo `L`.

* `enl_tile_eq`: the neighbourhood of radius `r` of a tile is the image of the integer box
  `cube (tw G k) r` under `v ↦ corner + v`; injective if `L ≥ side + 2 r` (`cube_injOn`).
* `tw_mem`: the sides take at most `b³` values, which do not depend on `L`; `tw_regular`: a tile that is not
  the last one on any axis has the shape `b × b × b`.
* `irr`, `card_irr_le`, `regular_of_notMem_irr`: all sites but at most `3 (2 b + 2 R) L²` see only regular
  tiles within distance `R`.
* `exists_chart`: a chart of the ports whose sites are `corner + p a`, with `p` from the shape only;
  `cfg_chart` for the tiles of the schedule.
* `eventually_shape_iff`: the split into the finitely many shapes.

No `sorry`, no custom axioms.
-/

namespace Anderson3D.PrefixGreen

open Filter Topology Set
open Anderson3D.OrdinaryTile Anderson3D.StageState Anderson3D.GapA.Sched

noncomputable section

/-! ## One axis -/

/-- Side of the tile `i` on one axis. -/
def wid (L b i : ℕ) : ℕ := if i + 1 < L / b then b else b + L % b

lemma wid_bounds {L b : ℕ} (hb : 1 ≤ b) (i : ℕ) : b ≤ wid L b i ∧ wid L b i < 2 * b := by
  have := Nat.mod_lt L (Nat.lt_of_lt_of_le Nat.zero_lt_one hb)
  unfold wid; split_ifs <;> omega

lemma wid_end {L b i : ℕ} (hi : i < L / b) : i * b + wid L b i ≤ L := by
  have h1 := Nat.div_add_mod' L b
  have h2 := Nat.mul_le_mul_right b (Nat.succ_le_of_lt hi)
  rw [Nat.succ_mul] at h2
  unfold wid
  split_ifs with h
  · omega
  · have h3 : L / b = i + 1 := by omega
    rw [h3, Nat.add_mul, Nat.one_mul] at h1
    omega

lemma blk_eq_iff {L b i v : ℕ} (hb : 1 ≤ b) (hi : i < L / b) (hv : v < L) :
    blk L b v = i ↔ i * b ≤ v ∧ v < i * b + wid L b i := by
  have h1 := Nat.div_add_mod' L b
  have h2 := Nat.div_mul_le_self v b
  have h3 : v < v / b * b + b := Nat.lt_div_mul_add hb
  unfold blk wid
  split_ifs with h
  · constructor
    · intro h4
      have h5 : v / b = i := by omega
      rw [h5] at h2 h3; exact ⟨h2, h3⟩
    · rintro ⟨h4, h5⟩
      have h6 : v / b = i := Nat.div_eq_of_lt_le h4 (by rw [Nat.add_mul, Nat.one_mul]; exact h5)
      omega
  · have h7 : L / b = i + 1 := by omega
    rw [h7, Nat.add_mul, Nat.one_mul] at h1
    constructor
    · intro h4
      have h5 : i ≤ v / b := by omega
      exact ⟨(Nat.mul_le_mul_right b h5).trans h2, by omega⟩
    · rintro ⟨h4, -⟩
      have h6 : i ≤ v / b := (Nat.le_div_iff_mul_le hb).2 h4
      omega

section Dist

variable {L : ℕ} [NeZero L]

omit [NeZero L] in
lemma val_sub_le (c : ZMod L) (m n : ℤ) (h : 0 ≤ m - n) :
    ((c + (m : ZMod L)) - (c + (n : ZMod L))).val = (m - n).toNat % L := by
  have h1 : (c + (m : ZMod L)) - (c + (n : ZMod L)) = (((m - n).toNat : ℕ) : ZMod L) := by
    have h2 : (((m - n).toNat : ℕ) : ZMod L) = ((((m - n).toNat : ℕ) : ℤ) : ZMod L) := by push_cast; rfl
    rw [h2, Int.toNat_of_nonneg h]; push_cast; ring
  rw [h1, ZMod.val_natCast]

lemma zmodDist_le (c : ZMod L) (m n : ℤ) :
    ResetGeom.zmodDist (c + (m : ZMod L)) (c + (n : ZMod L)) ≤ (m - n).natAbs := by
  unfold ResetGeom.zmodDist
  rcases le_total 0 (m - n) with h | h
  · refine (min_le_left _ _).trans ?_
    rw [val_sub_le c m n h]
    exact (Nat.mod_le _ _).trans (by omega)
  · refine (min_le_right _ _).trans ?_
    rw [val_sub_le c n m (by omega)]
    exact (Nat.mod_le _ _).trans (by omega)

lemma zmodDist_eq (c : ZMod L) (m n : ℤ) (h : 2 * (m - n).natAbs ≤ L) :
    ResetGeom.zmodDist (c + (m : ZMod L)) (c + (n : ZMod L)) = (m - n).natAbs := by
  have key : ∀ m n : ℤ, 0 ≤ m - n → 2 * (m - n).natAbs ≤ L →
      ResetGeom.zmodDist (c + (m : ZMod L)) (c + (n : ZMod L)) = (m - n).natAbs := fun m n h0 h => by
    have hL := NeZero.pos L
    have h1 := val_sub_le c m n h0
    rw [Nat.mod_eq_of_lt (by omega)] at h1
    unfold ResetGeom.zmodDist
    rw [h1]
    have h2 : (c + (n : ZMod L)) - (c + (m : ZMod L)) = -((c + (m : ZMod L)) - (c + (n : ZMod L))) := by ring
    rw [h2, ZMod.neg_val]
    split_ifs with h3
    · rw [h3, ZMod.val_zero] at h1; omega
    · rw [h1]; omega
  rcases le_total 0 (m - n) with h0 | h0
  · exact key m n h0 h
  · rw [ResetGeom.zmodDist_comm, key n m (by omega) (by omega)]; omega

lemma exists_int_of_dist {x z : ZMod L} {r : ℕ} (h : ResetGeom.zmodDist x z ≤ r) :
    ∃ d : ℤ, d.natAbs ≤ r ∧ z = x + (d : ZMod L) := by
  unfold ResetGeom.zmodDist at h
  rcases le_total (x - z).val (z - x).val with h1 | h1
  · rw [min_eq_left h1] at h
    refine ⟨-((x - z).val : ℤ), by omega, ?_⟩
    push_cast; rw [ZMod.natCast_zmod_val]; ring
  · rw [min_eq_right h1] at h
    refine ⟨((z - x).val : ℤ), by omega, ?_⟩
    push_cast; rw [ZMod.natCast_zmod_val]; ring

end Dist

/-! ## Tiles are boxes -/

/-- Integer box with sides `w`, enlarged by `r`. -/
def cube (w : Fin 3 → ℕ) (r : ℕ) : Finset Site3D :=
  Fintype.piFinset fun a => Finset.Ico (-(r : ℤ)) ((w a : ℤ) + r)

lemma mem_cube {w : Fin 3 → ℕ} {r : ℕ} {v : Site3D} :
    v ∈ cube w r ↔ ∀ a, -(r : ℤ) ≤ v a ∧ v a < (w a : ℤ) + r := by
  unfold cube; rw [Fintype.mem_piFinset]; simp only [Finset.mem_Ico]

section Grid

variable {L : ℕ} [NeZero L] (G : Grid L) (k : Fin G.nT)

/-- Index of the tile `k` on the axis `a`. -/
def tix (a : Fin 3) : ℕ := ((finFunctionFinEquiv.symm k : Fin 3 → Fin G.M) a).val

lemma tix_lt (a : Fin 3) : tix G k a < L / G.b := ((finFunctionFinEquiv.symm k : Fin 3 → Fin G.M) a).isLt

/-- Sides of the tile. -/
def tw (a : Fin 3) : ℕ := wid L G.b (tix G k a)

/-- First corner of the tile. -/
def corner : Torus3D L := fun a => G.o a + ((tix G k a * G.b : ℕ) : ZMod L)

lemma tw_bounds (a : Fin 3) : G.b ≤ tw G k a ∧ tw G k a < 2 * G.b := wid_bounds G.hb _

/-- **Finitely many shapes**, not depending on `L`. -/
theorem tw_mem : tw G k ∈ Fintype.piFinset fun _ : Fin 3 => Finset.Ico G.b (2 * G.b) := by
  rw [Fintype.mem_piFinset]
  exact fun a => Finset.mem_Ico.2 (tw_bounds G k a)

/-- Tile which is not the last one on any axis. -/
def Regular : Prop := ∀ a, tix G k a + 1 < L / G.b

/-- **One shape away from the seam.** -/
theorem tw_regular (h : Regular G k) : tw G k = fun _ => G.b := by
  funext a; exact ite_eq_left (h a)

lemma mem_tile_iff (x : Torus3D L) : x ∈ G.tile k ↔
    ∀ a, tix G k a * G.b ≤ (x a - G.o a).val ∧ (x a - G.o a).val < tix G k a * G.b + tw G k a := by
  rw [Grid.mem_tile]
  unfold Grid.tileOf
  rw [← Equiv.eq_symm_apply, funext_iff]
  refine forall_congr' fun a => ?_
  rw [Fin.ext_iff]
  exact blk_eq_iff G.hb (tix_lt G k a) (ZMod.val_lt _)

/-- **The neighbourhood of a tile is a box**, for every `r` and `L`. -/
theorem enl_tile_eq (r : ℕ) :
    enl (G.tile k) r = (cube (tw G k) r).image fun v => corner G k + red L v := by
  ext z
  rw [mem_enl, Finset.mem_image]
  constructor
  · rintro ⟨x, hx, hd⟩
    have hx' := (mem_tile_iff G k x).1 hx
    choose d hd1 hd2 using fun a => exists_int_of_dist ((Grid.zmodDist_le_linf x z a).trans hd)
    refine ⟨fun a => ((x a - G.o a).val : ℤ) - (tix G k a * G.b : ℕ) + d a, mem_cube.2 fun a => ?_, ?_⟩
    · have h1 := hx' a
      have h2 := hd1 a
      omega
    · funext a
      change corner G k a + red L _ a = z a
      rw [hd2 a]
      unfold corner red
      push_cast
      rw [ZMod.natCast_zmod_val]; ring
  · rintro ⟨v, hv, rfl⟩
    have hv' := mem_cube.1 hv
    let u : Fin 3 → ℤ := fun a => max 0 (min (v a) (tw G k a - 1))
    have hu : ∀ a, 0 ≤ u a ∧ u a < tw G k a ∧ (u a - v a).natAbs ≤ r := fun a => by
      have h1 := hv' a
      have h2 := (tw_bounds G k a).1
      have h3 := G.hb
      change 0 ≤ max 0 (min (v a) (tw G k a - 1)) ∧ max 0 (min (v a) (tw G k a - 1)) < tw G k a ∧
        (max 0 (min (v a) (tw G k a - 1)) - v a).natAbs ≤ r
      omega
    refine ⟨corner G k + red L u, (mem_tile_iff G k _).2 fun a => ?_, ?_⟩
    · obtain ⟨h1, h2, -⟩ := hu a
      have h3 : (corner G k + red L u) a - G.o a = ((tix G k a * G.b + (u a).toNat : ℕ) : ZMod L) := by
        change corner G k a + ((u a : ℤ) : ZMod L) - G.o a = _
        have h4 : ((u a : ℤ) : ZMod L) = (((u a).toNat : ℕ) : ZMod L) := by
          conv_lhs => rw [← Int.toNat_of_nonneg h1]
          push_cast; rfl
        rw [h4]; unfold corner; push_cast; ring
      have h5 : tix G k a * G.b + tw G k a ≤ L := wid_end (tix_lt G k a)
      rw [h3, ZMod.val_natCast_of_lt (by omega)]
      omega
    · have h : ∀ a, ResetGeom.zmodDist ((corner G k + red L u) a) ((corner G k + red L v) a) ≤ r := fun a =>
        (zmodDist_le (corner G k a) (u a) (v a)).trans (hu a).2.2
      unfold ResetGeom.torusLinfDist
      exact max_le (h 0) (max_le (h 1) (h 2))

omit [NeZero L] in
/-- Two points of a box which is not longer than the torus are different sites. -/
theorem cube_injOn {w : Fin 3 → ℕ} {r : ℕ} (c : Torus3D L) (h : ∀ a, w a + 2 * r ≤ L) :
    Set.InjOn (fun v => c + red L v) (cube w r : Set Site3D) := by
  intro v hv v' hv' he
  have h1 := mem_cube.1 (Finset.mem_coe.1 hv)
  have h2 := mem_cube.1 (Finset.mem_coe.1 hv')
  funext a
  have h3 : ((v a : ℤ) : ZMod L) = ((v' a : ℤ) : ZMod L) := add_left_cancel (congrFun he a)
  have h4 := (ZMod.intCast_eq_intCast_iff_dvd_sub (v a) (v' a) L).1 h3
  have h5 : (v' a - v a).natAbs < L := by have := h1 a; have := h2 a; have := h a; omega
  have h6 := Int.eq_zero_of_abs_lt_dvd h4 (by rw [Int.abs_eq_natAbs]; exact_mod_cast h5)
  omega

/-! ## The seam -/

/-- Sites within `R` of the last tile of some axis. -/
def irr (R : ℕ) : Finset (Torus3D L) :=
  Finset.univ.filter fun x => ∃ a, (x a - G.o a).val < R ∨ (L / G.b - 1) * G.b ≤ (x a - G.o a).val + R

/-- **Few irregular sites**: at most `3 (2 b + 2 R) L²`. -/
theorem card_irr_le (R : ℕ) : (irr G R).card ≤ 3 * ((2 * G.b + 2 * R) * L ^ 2) := by
  let S : Fin 3 → Finset (ZMod L) := fun a =>
    Finset.univ.filter fun y => (y - G.o a).val < R ∨ (L / G.b - 1) * G.b ≤ (y - G.o a).val + R
  have hS : ∀ a, (S a).card ≤ 2 * G.b + 2 * R := fun a => by
    have h1 : (S a).card ≤ (Finset.range R ∪ Finset.Ico ((L / G.b - 1) * G.b - R) L).card := by
      refine Finset.card_le_card_of_injOn (fun y => (y - G.o a).val) (fun y hy => ?_) fun y _ y' _ h => ?_
      · have h2 : (y - G.o a).val < R ∨ (L / G.b - 1) * G.b ≤ (y - G.o a).val + R :=
          (Finset.mem_filter.1 (Finset.mem_coe.1 hy)).2
        have h3 := ZMod.val_lt (y - G.o a)
        change (y - G.o a).val ∈ _
        rw [Finset.mem_coe, Finset.mem_union, Finset.mem_range, Finset.mem_Ico]
        omega
      · exact sub_left_injective (ZMod.val_injective L h)
    refine h1.trans ((Finset.card_union_le _ _).trans ?_)
    rw [Finset.card_range, Nat.card_Ico]
    have h4 := Nat.div_add_mod' L G.b
    have h5 := Nat.mod_lt L (Nat.lt_of_lt_of_le Nat.zero_lt_one G.hb)
    have h6 := blkCount_pos G.hb G.hbL
    obtain ⟨M, hM⟩ : ∃ M, L / G.b = M + 1 := ⟨L / G.b - 1, by omega⟩
    rw [hM, Nat.add_mul, Nat.one_mul] at h4
    rw [hM, Nat.add_sub_cancel]
    omega
  have h1 : irr G R ⊆ Finset.univ.biUnion fun a : Fin 3 =>
      Fintype.piFinset fun a' => if a' = a then S a else Finset.univ := fun x hx => by
    obtain ⟨a, ha⟩ := (Finset.mem_filter.1 hx).2
    refine Finset.mem_biUnion.2 ⟨a, Finset.mem_univ _, Fintype.mem_piFinset.2 fun a' => ?_⟩
    by_cases h : a' = a
    · subst h; rw [ite_eq_left rfl]; exact Finset.mem_filter.2 ⟨Finset.mem_univ _, ha⟩
    · rw [ite_eq_right h]; exact Finset.mem_univ _
  refine (Finset.card_le_card h1).trans (Finset.card_biUnion_le.trans ?_)
  have h2 : ∀ a : Fin 3, (Fintype.piFinset fun a' => if a' = a then S a else Finset.univ).card ≤
      (2 * G.b + 2 * R) * L ^ 2 := fun a => by
    rw [Fintype.card_piFinset]
    have h3 : ∀ a', (if a' = a then S a else Finset.univ : Finset (ZMod L)).card =
        if a' = a then (S a).card else L := fun a' => by
      split_ifs
      · rfl
      · rw [Finset.card_univ, ZMod.card]
    simp only [h3]
    have h4 := Nat.mul_le_mul_right (L ^ 2) (hS a)
    fin_cases a <;> simp [Fin.prod_univ_three] at h4 ⊢ <;> nlinarith
  refine (Finset.sum_le_sum fun a _ => h2 a).trans ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]

/-- **Away from `irr G R` all tiles within distance `R` are regular.** -/
theorem regular_of_notMem_irr {R : ℕ} {x y : Torus3D L} (hx : x ∉ irr G R)
    (hd : ResetGeom.torusLinfDist L x y ≤ R) (hy : y ∈ G.tile k) : Regular G k := by
  by_contra hcon
  unfold Regular at hcon
  push Not at hcon
  obtain ⟨a, ha⟩ := hcon
  have hx' : ∀ a, ¬((x a - G.o a).val < R ∨ (L / G.b - 1) * G.b ≤ (x a - G.o a).val + R) := fun a h =>
    hx (Finset.mem_filter.2 ⟨Finset.mem_univ _, a, h⟩)
  have h0 := hx' a
  push Not at h0
  have h1 := ((mem_tile_iff G k y).1 hy a).1
  have h2 : tix G k a = L / G.b - 1 := by have := tix_lt G k a; omega
  rw [h2] at h1
  obtain ⟨d, hd1, hd2⟩ := exists_int_of_dist ((Grid.zmodDist_le_linf x y a).trans hd)
  have h3 := ZMod.val_lt (x a - G.o a)
  have h4 : y a - G.o a = ((((x a - G.o a).val : ℤ) + d : ℤ) : ZMod L) := by
    rw [hd2]; push_cast; rw [ZMod.natCast_zmod_val]; ring
  have h5 : 0 ≤ ((x a - G.o a).val : ℤ) + d := by omega
  have h6 : (y a - G.o a).val ≤ (((x a - G.o a).val : ℤ) + d).toNat := by
    have h7 : y a - G.o a = (((((x a - G.o a).val : ℤ) + d).toNat : ℕ) : ZMod L) := by
      rw [h4]; conv_lhs => rw [← Int.toNat_of_nonneg h5]
      push_cast; rfl
    rw [h7, ZMod.val_natCast]; exact Nat.mod_le _ _
  omega

end Grid

/-! ## Charts of the ports -/

/-- Ports of a shape: position and kind. -/
abbrev ShapePort (B : Finset Site3D) : Type := {v // v ∈ B} × Bool

section Chart

variable {P : ScaleParams} {H : HorizonConfig P} {s l : ℕ} (T : TileConfig P H s l)

/-- **Chart of the ports of a tile** whose set `Q_0` is the image of `B` under `v ↦ c + v`. -/
theorem exists_chart {B : Finset Site3D} {c : Torus3D H.L} (hQ : T.Q_0 = B.image fun v => c + red H.L v)
    (hinj : Set.InjOn (fun v => c + red H.L v) (B : Set Site3D)) :
    ∃ e : ShapePort B ≃ PortIdx T, (∀ a, portSite T (e a) = c + red H.L a.1.1) ∧
      ∀ a, portIsBit T (e a) = a.2 := by
  have hmem : ∀ v : {v // v ∈ B}, c + red H.L v.1 ∈ T.Q_0 := fun v => by
    rw [hQ]; exact Finset.mem_image_of_mem _ v.2
  let f : ShapePort B → PortIdx T := fun a =>
    if a.2 then bitPortOf T _ (hmem a.1) else resPortOf T _ (hmem a.1)
  have h1 : ∀ a, portSite T (f a) = c + red H.L a.1.1 := fun a => by
    rcases a with ⟨v, β⟩
    cases β
    · exact portSite_resPortOf T _ (hmem v)
    · exact portSite_bitPortOf T _ (hmem v)
  have h2 : ∀ a, portIsBit T (f a) = a.2 := fun a => by
    rcases a with ⟨v, β⟩
    cases β
    · exact portIsBit_resPortOf T _ (hmem v)
    · exact portIsBit_bitPortOf T _ (hmem v)
  refine ⟨Equiv.ofBijective f ⟨fun a a' h => ?_, fun p => ?_⟩, h1, h2⟩
  · have h3 := h1 a
    rw [h, h1 a'] at h3
    have h4 := h2 a
    rw [h, h2 a'] at h4
    exact Prod.ext (Subtype.ext (hinj a.1.2 a'.1.2 h3.symm)) h4.symm
  · have h3 := portSite_mem_Q0 T p
    rw [hQ] at h3
    obtain ⟨v, hv, h4⟩ := Finset.mem_image.1 h3
    exact ⟨(⟨v, hv⟩, portIsBit T p), portIdx_eq_of_site_bit T ((h1 _).trans h4) (h2 _)⟩

/-- Radius of `Q_0` around the tile. -/
def radQ (H : HorizonConfig P) (s B : ℕ) : ℕ := testR H s B + side H s

/-- **The ports of every tile of the schedule**, once `L ≥ 2 b + 2 ρ`.  The positions depend on the sides of
the tile and on `ρ` only. -/
theorem cfg_chart (I : SchedInp P H) (s : Fin H.m) (k : Fin (I.grid s).nT) (aux : Bool)
    (hL : 2 * side H s + 2 * radQ H s I.B ≤ H.L) :
    ∃ e : ShapePort (cube (tw (I.grid s) k) (radQ H s I.B)) ≃ PortIdx (I.cfg s k aux),
      (∀ a, portSite (I.cfg s k aux) (e a) = corner (I.grid s) k + red H.L a.1.1) ∧
        ∀ a, portIsBit (I.cfg s k aux) (e a) = a.2 := by
  refine exists_chart (I.cfg s k aux) (enl_tile_eq (I.grid s) k (radQ H s I.B)) (cube_injOn _ fun a => ?_)
  have h : tw (I.grid s) k a < 2 * side H s := (tw_bounds (I.grid s) k a).2
  omega

end Chart

/-! ## The split -/

/-- **Finite split.**  A statement about all large horizons holds if it holds for every shape separately. -/
theorem eventually_shape_iff {X S : Type*} {l : Filter X} {d : X → S} {F : Finset S} (hd : ∀ᶠ x in l, d x ∈ F)
    {p : X → Prop} : (∀ᶠ x in l, p x) ↔ ∀ w ∈ F, ∀ᶠ x in l, d x = w → p x := by
  constructor
  · exact fun h w _ => h.mono fun x hx _ => hx
  · intro h
    have h1 : ∀ᶠ x in l, ∀ w ∈ F, d x = w → p x := (Filter.eventually_all_finset F).2 h
    exact (h1.and hd).mono fun x hx => hx.1 _ hx.2 rfl

end

end Anderson3D.PrefixGreen
