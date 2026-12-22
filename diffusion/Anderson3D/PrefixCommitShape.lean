import Anderson3D.PrefixCouplingRun

/-!
# The tiles near a root, in integer positions

The site at the position `z` is `coordChart o 0 z = o + z`. Away from the seam the tiling is a tiling of integer positions which does
not depend on the torus: the tile of `w` is the cube `tileZ b w`, its neighbourhoods are `enlZ (tileZ b w) r`, its colour is `colZ b w`.

* `enl_tile_eq` : the neighbourhood of the tile at `w` is the image of `enlZ (tileZ b w) r`;
* `mem_enl_tile_iff` : the tiles whose neighbourhood contains a position are those of the positions within the radius;
* `colour_chart` : the colour of the tile at `w`.
-/

namespace Anderson3D.PrefixCommit

open Anderson3D Anderson3D.StageState Anderson3D.OrdinaryTile Anderson3D.GapA.Sched Anderson3D.PrefixTree

noncomputable section

/-- The tile of the position `w` for the side `b`. -/
def tileZ (b : ℕ) (w : Fin 3 → ℤ) : Finset (Fin 3 → ℤ) :=
  Fintype.piFinset fun a => Finset.Ico (b * (w a / b)) (b * (w a / b) + b)

/-- Positions within `r` of the set `A`. -/
def enlZ (A : Finset (Fin 3 → ℤ)) (r : ℕ) : Finset (Fin 3 → ℤ) :=
  A.biUnion fun u => Fintype.piFinset fun a => Finset.Icc (u a - r) (u a + r)

/-- Colour of the tile of the position `w`. -/
def colZ (b : ℕ) (w : Fin 3 → ℤ) : Fin schedNc :=
  finFunctionFinEquiv fun a => ⟨(w a / b % 8).toNat, by omega⟩

lemma mem_tileZ {b : ℕ} (hb : 1 ≤ b) {w u : Fin 3 → ℤ} : u ∈ tileZ b w ↔ ∀ a, u a / (b : ℤ) = w a / b := by
  have hb' : (0 : ℤ) < b := by exact_mod_cast hb
  unfold tileZ
  rw [Fintype.mem_piFinset]
  refine forall_congr' fun a => ?_
  have h3 := Int.emod_add_mul_ediv (u a) b
  have h5 := Int.emod_nonneg (u a) hb'.ne'
  have h7 := Int.emod_lt_of_pos (u a) hb'
  rw [Finset.mem_Ico]
  constructor
  · rintro ⟨h1, h2⟩
    have e1 : u a / (b : ℤ) < w a / b + 1 := by
      refine lt_of_mul_lt_mul_left (a := (b : ℤ)) ?_ hb'.le
      rw [mul_add, mul_one]; linarith
    have e2 : w a / (b : ℤ) < u a / b + 1 := by
      refine lt_of_mul_lt_mul_left (a := (b : ℤ)) ?_ hb'.le
      rw [mul_add, mul_one]; linarith
    omega
  · intro h
    rw [← h]; constructor <;> linarith

lemma self_mem_tileZ {b : ℕ} (hb : 1 ≤ b) (w : Fin 3 → ℤ) : w ∈ tileZ b w := (mem_tileZ hb).2 fun _ => rfl

lemma mem_enlZ {A : Finset (Fin 3 → ℤ)} {r : ℕ} {v : Fin 3 → ℤ} : v ∈ enlZ A r ↔ ∃ u ∈ A, dZ u v ≤ r := by
  unfold enlZ
  rw [Finset.mem_biUnion]
  refine exists_congr fun u => and_congr_right fun _ => ?_
  rw [Fintype.mem_piFinset, dZ_le]
  refine forall_congr' fun a => ?_
  rw [Finset.mem_Icc]; omega

lemma dZ_comm (z w : Fin 3 → ℤ) : dZ z w = dZ w z := by
  unfold dZ; exact Finset.sup_congr rfl fun a _ => by omega

/-- A neighbourhood of the tile of `w` lies within `b + r` of `w`. -/
lemma dZ_of_mem_enlZ {b : ℕ} (hb : 1 ≤ b) {w v : Fin 3 → ℤ} {r : ℕ} (hv : v ∈ enlZ (tileZ b w) r) : dZ w v ≤ b + r := by
  obtain ⟨u, hu, huv⟩ := mem_enlZ.1 hv
  refine dZ_triangle (dZ_le_of_quot (t := 0) hb fun a => ?_) huv
  simpa using (mem_tileZ hb).1 hu a

section Chart

variable {L : ℕ} [NeZero L] {G : Grid L}

/-- The sites of the tile at `w`. -/
lemma mem_tile_iff {w : Fin 3 → ℤ} (h : ∀ a, RegAx L G.b (w a)) (x : Torus3D L) :
    x ∈ G.tile (G.tileOf (coordChart G.o 0 w)) ↔ ∃ u ∈ tileZ G.b w, x = coordChart G.o 0 u := by
  have h' : ∀ a, RegAx L G.b (w a + (0 : Fin 3 → ℤ) a) := fun a => by simpa using h a
  have hb' : (0 : ℤ) < G.b := by exact_mod_cast G.hb
  rw [mem_tile_chart h' x]
  constructor
  · rintro ⟨u, hx, -, hq⟩
    exact ⟨u, (mem_tileZ G.hb).2 fun a => by simpa using hq a, hx⟩
  · rintro ⟨u, hu, hx⟩
    have hq := (mem_tileZ G.hb).1 hu
    refine ⟨u, hx, fun a => ?_, fun a => by simpa using hq a⟩
    obtain ⟨h1, h2⟩ := h a
    have h3 := Int.emod_add_mul_ediv (u a) G.b
    have h4 := Int.emod_add_mul_ediv (w a) G.b
    have h5 := Int.emod_nonneg (u a) hb'.ne'
    have h6 := Int.emod_nonneg (w a) hb'.ne'
    have h7 := Int.emod_lt_of_pos (u a) hb'
    have h8 := mul_nonneg hb'.le (Int.ediv_nonneg h1 hb'.le)
    rw [hq a] at h3
    have h9 : ((8 * (L / G.b / 8) * G.b : ℕ) : ℤ) ≤ L := by
      exact_mod_cast (Nat.mul_le_mul_right G.b (Nat.mul_div_le (L / G.b) 8)).trans (Nat.div_mul_le_self L G.b)
    simp only [Pi.zero_apply, add_zero]
    constructor <;> linarith

/-- **Neighbourhoods of the tile at `w`.** -/
theorem mem_enl_tile {w : Fin 3 → ℤ} (h : ∀ a, RegAx L G.b (w a)) (r : ℕ) (x : Torus3D L) :
    x ∈ enl (G.tile (G.tileOf (coordChart G.o 0 w))) r ↔ ∃ v ∈ enlZ (tileZ G.b w) r, x = coordChart G.o 0 v := by
  rw [mem_enl]
  constructor
  · rintro ⟨y, hy, hd⟩
    obtain ⟨u, hu, rfl⟩ := (mem_tile_iff h y).1 hy
    obtain ⟨v, hv, rfl⟩ := (linf_chart_iff G.o 0 u r x).1 hd
    exact ⟨v, mem_enlZ.2 ⟨u, hu, hv⟩, rfl⟩
  · rintro ⟨v, hv, rfl⟩
    obtain ⟨u, hu, huv⟩ := mem_enlZ.1 hv
    exact ⟨_, (mem_tile_iff h _).2 ⟨u, hu, rfl⟩, (linf_chart_iff G.o 0 u r _).2 ⟨v, huv, rfl⟩⟩

theorem enl_tile_eq {w : Fin 3 → ℤ} (h : ∀ a, RegAx L G.b (w a)) (r : ℕ) :
    enl (G.tile (G.tileOf (coordChart G.o 0 w))) r = (enlZ (tileZ G.b w) r).image (coordChart G.o 0) := by
  ext x
  rw [mem_enl_tile h, Finset.mem_image]
  exact exists_congr fun v => and_congr_right fun _ => eq_comm

/-- **The tiles whose neighbourhood contains the position `z`.** -/
theorem mem_enl_tile_iff (z : Fin 3 → ℤ) (r : ℕ) (k : Fin G.nT) :
    coordChart G.o 0 z ∈ enl (G.tile k) r ↔ ∃ w, dZ z w ≤ r ∧ k = G.tileOf (coordChart G.o 0 w) := by
  rw [mem_enl]
  constructor
  · rintro ⟨x, hx, hd⟩
    rw [torusLinfDist_symm] at hd
    obtain ⟨w, hw, rfl⟩ := (linf_chart_iff G.o 0 z r x).1 hd
    exact ⟨w, hw, (G.mem_tile.1 hx).symm⟩
  · rintro ⟨w, hw, rfl⟩
    refine ⟨_, G.mem_tile.2 rfl, ?_⟩
    rw [torusLinfDist_symm]
    exact (linf_chart_iff G.o 0 z r _).2 ⟨w, hw, rfl⟩

/-- **The colour of the tile at `w`.** -/
theorem colour_chart {w : Fin 3 → ℤ} (h : ∀ a, RegAx L G.b (w a)) :
    G.colour (G.tileOf (coordChart G.o 0 w)) = colZ G.b w := by
  unfold Grid.colour Grid.tileOf colZ
  refine congrArg _ (funext fun a => Fin.ext ?_)
  simp only [Equiv.symm_apply_apply]
  change axCol (L / G.b) (blk L G.b (G.o a + ((w a + 0 : ℤ) : ZMod L) - G.o a).val) = (w a / (G.b : ℤ) % 8).toNat
  rw [add_zero, val_coord (h a).1 (h a).lt, (h a).col G.hb]
  obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (h a).1
  rw [hm, Int.toNat_natCast]
  norm_cast

end Chart

/-- Positions with all coordinates `≥ 0` are regular on large tori. -/
lemma regAx_eventually {X : Type*} {l : Filter X} {L : X → ℕ} (hL : Filter.Tendsto L l Filter.atTop) {b : ℕ} (hb : 1 ≤ b)
    {w : Fin 3 → ℤ} (hw : ∀ a, 0 ≤ w a) : ∀ᶠ x in l, ∀ a, RegAx (L x) b (w a) := by
  refine Filter.eventually_all.2 fun a => ?_
  filter_upwards [hL.eventually_ge_atTop ((w a).toNat + 9 * b)] with x hx
  exact regAx_of_lt hb (hw a) (by have := hw a; omega)

end

end Anderson3D.PrefixCommit
