import Anderson3D.PrefixChartRun
import Anderson3D.GapAExec2Loc

/-!
# The tile grid in two charts, and the seam

Which rule of the run gives shift covariance: a tile is `(x - o) / b` on each axis, its colour is that
number mod `8`, and colours are run in increasing order.  So a shift by a multiple of `8 b` maps tiles to
tiles and keeps the colour.  The order of the tiles *inside* a colour (`List.finRange`, a numbering of the
whole torus) is not covariant; it does not matter (`sweep_perm_colour`).

The seam: `b` need not divide `L`.  The last tile of an axis absorbs the remainder, and the last incomplete
group of eight tiles has its own colours `8, …, 15`.  Coordinates in `[0, 8 b ⌊⌊L/b⌋/8⌋ - b)` do not see
this (`RegAx`), all but at most `9 b` of the `L` coordinates (`regAx_of_lt`).

* `tile_enl_match`: neighbourhoods of matched tiles match, for two tori or for a shift.
* `colour_eq`: matched tiles have the same colour.
* `tilingChart_sched`: the hypothesis `TilingChart` of the sweep for the concrete schedule, from the
  statement about single tiles alone (`tsub` and `tileRes`).

No `sorry`, no custom axioms.
-/

namespace Anderson3D.PrefixTree

open Anderson3D Anderson3D.StageState Anderson3D.OrdinaryTile Anderson3D.SweepReset Anderson3D.GapA.Exec
  Anderson3D.GapLoc Anderson3D.GapA.Sched Anderson3D.Multiscale Anderson3D.GapCGlue AndersonTools

/-! ## 1. One axis -/

/-- Coordinates which see neither the last tile nor the extra colours. -/
def RegAx (L b : ℕ) (n : ℤ) : Prop := 0 ≤ n ∧ n + b < ((8 * (L / b / 8) * b : ℕ) : ℤ)

/-- **The seam is at most `9 b` wide.** -/
lemma regAx_of_lt {L b : ℕ} (hb : 1 ≤ b) {n : ℤ} (h0 : 0 ≤ n) (h : n + 9 * b ≤ L) : RegAx L b n := by
  refine ⟨h0, ?_⟩
  have h1 : L / b / 8 = L / (b * 8) := Nat.div_div_eq_div_mul L b 8
  have h2 : L < L / (b * 8) * (b * 8) + b * 8 := Nat.lt_div_mul_add (by omega)
  have h3 : 8 * (L / b / 8) * b = L / (b * 8) * (b * 8) := by rw [h1]; ring
  rw [h3]
  have h4 : (L : ℤ) < ((L / (b * 8) * (b * 8) : ℕ) : ℤ) + b * 8 := by exact_mod_cast h2
  linarith

lemma RegAx.lt {L b : ℕ} {n : ℤ} (h : RegAx L b n) : n < L := by
  have h1 : 8 * (L / b / 8) * b ≤ L :=
    (Nat.mul_le_mul_right b (Nat.mul_div_le (L / b) 8)).trans (Nat.div_mul_le_self L b)
  have h2 : ((8 * (L / b / 8) * b : ℕ) : ℤ) ≤ L := by exact_mod_cast h1
  have h3 := h.2
  have h4 : (0 : ℤ) ≤ b := Nat.cast_nonneg b
  linarith

/-- In the regular zone the tile number is the quotient, and it is not one of the last tiles. -/
lemma RegAx.quot {L b : ℕ} (hb : 1 ≤ b) {n : ℤ} (h : RegAx L b n) :
    n.toNat / b + 1 < 8 * (L / b / 8) := by
  obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le h.1
  have h1 : m + b < 8 * (L / b / 8) * b := by exact_mod_cast h.2
  rw [Int.toNat_natCast]
  have h2 : (m + b) / b = m / b + 1 := Nat.add_div_right m hb
  rw [← h2]
  exact Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])

lemma RegAx.blk {L b : ℕ} (hb : 1 ≤ b) {n : ℤ} (h : RegAx L b n) : blk L b n.toNat = n.toNat / b := by
  have h1 := h.quot hb
  have h2 := Nat.mul_div_le (L / b) 8
  unfold GapA.Sched.blk; omega

lemma RegAx.col {L b : ℕ} (hb : 1 ≤ b) {n : ℤ} (h : RegAx L b n) :
    axCol (L / b) (GapA.Sched.blk L b n.toNat) = n.toNat / b % 8 := by
  have h1 := h.quot hb
  rw [h.blk hb]
  unfold axCol
  rw [ite_eq_left (by omega)]

section Axis

variable {L : ℕ} [NeZero L]

omit [NeZero L] in
lemma val_coord {n : ℤ} (h0 : 0 ≤ n) (hL : n < L) (o : ZMod L) : (o + (n : ZMod L) - o).val = n.toNat := by
  obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le h0
  rw [add_sub_cancel_left, Int.toNat_natCast, Int.cast_natCast, ZMod.val_natCast_of_lt (by exact_mod_cast hL)]

/-- A site within `r` of a chart point is a chart point within `r`. -/
lemma exists_lift (y : ZMod L) (r : ℕ) {x : ZMod L} (h : ResetGeom.zmodDist y x ≤ r) :
    ∃ k : ℤ, k.natAbs ≤ r ∧ x = y + (k : ZMod L) := by
  unfold ResetGeom.zmodDist at h
  rcases min_le_iff.mp h with h | h
  · refine ⟨-((y - x).val : ℤ), by rwa [Int.natAbs_neg, Int.natAbs_natCast], ?_⟩
    rw [Int.cast_neg, Int.cast_natCast, ZMod.natCast_zmod_val]; ring
  · refine ⟨((x - y).val : ℤ), by rwa [Int.natAbs_natCast], ?_⟩
    rw [Int.cast_natCast, ZMod.natCast_zmod_val]; ring

lemma zmodDist_coord_le (y : ZMod L) (k : ℤ) : ResetGeom.zmodDist y (y + (k : ZMod L)) ≤ k.natAbs := by
  unfold ResetGeom.zmodDist
  rcases Int.natAbs_eq k with h | h
  · refine (min_le_right _ _).trans ?_
    have h1 : y + (k : ZMod L) - y = ((k.natAbs : ℕ) : ZMod L) := by
      rw [add_sub_cancel_left]; nth_rewrite 1 [h]; exact Int.cast_natCast _
    rw [h1, ZMod.val_natCast]; exact Nat.mod_le _ _
  · refine (min_le_left _ _).trans ?_
    have h1 : y - (y + (k : ZMod L)) = ((k.natAbs : ℕ) : ZMod L) := by
      rw [sub_add_cancel_left]; nth_rewrite 1 [h]; rw [Int.cast_neg, neg_neg]; exact Int.cast_natCast _
    rw [h1, ZMod.val_natCast]; exact Nat.mod_le _ _

/-- The tile of a regular coordinate consists of the coordinates with the same quotient. -/
lemma blk_eq_iff {b : ℕ} (hb : 1 ≤ b) {n : ℤ} (h : RegAx L b n) (o x : ZMod L) :
    blk L b (x - o).val = blk L b n.toNat ↔ ∃ m : ℤ, 0 ≤ m ∧ m < L ∧ x = o + (m : ZMod L) ∧ m / b = n / b := by
  have hq := h.quot hb
  have hM := Nat.mul_div_le (L / b) 8
  rw [h.blk hb]
  obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le h.1
  rw [Int.toNat_natCast] at hq ⊢
  constructor
  · intro hx
    refine ⟨((x - o).val : ℤ), by positivity, by exact_mod_cast ZMod.val_lt (x - o), ?_, ?_⟩
    · rw [Int.cast_natCast, ZMod.natCast_zmod_val]; ring
    · have h1 : (x - o).val / b = k / b := by unfold GapA.Sched.blk at hx; omega
      exact_mod_cast h1
  · rintro ⟨m, h0, hL, rfl, he⟩
    rw [val_coord h0 hL]
    obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le h0
    rw [Int.toNat_natCast]
    have h1 : m / b = k / b := by exact_mod_cast he
    unfold GapA.Sched.blk; omega

end Axis

/-! ## 2. Two grids with one side -/

/-- `L∞` distance of positions. -/
def dZ (z w : Fin 3 → ℤ) : ℕ := Finset.univ.sup fun a => (z a - w a).natAbs

lemma dZ_le {z w : Fin 3 → ℤ} {r : ℕ} : dZ z w ≤ r ↔ ∀ a, (z a - w a).natAbs ≤ r := by
  unfold dZ; rw [Finset.sup_le_iff]; exact ⟨fun h a => h a (Finset.mem_univ a), fun h a _ => h a⟩

lemma dZ_self (z : Fin 3 → ℤ) : dZ z z = 0 := Nat.le_zero.mp (dZ_le.mpr fun a => by simp)

lemma dZ_triangle {z w v : Fin 3 → ℤ} {r s : ℕ} (h : dZ z w ≤ r) (h' : dZ w v ≤ s) : dZ z v ≤ r + s := by
  rw [dZ_le] at h h' ⊢
  intro a; have := h a; have := h' a; omega

/-- Chart of a torus: position `z` is the site `o + (z + t)`. -/
def coordChart {L : ℕ} (o : Torus3D L) (t z : Fin 3 → ℤ) : Torus3D L := fun a => o a + ((z a + t a : ℤ) : ZMod L)

section Two

variable {L L' : ℕ} [NeZero L] [NeZero L']

/-- Positions around `z` in the chart and sites around the image. -/
lemma linf_chart_iff (o : Torus3D L) (t z : Fin 3 → ℤ) (r : ℕ) (x : Torus3D L) :
    ResetGeom.torusLinfDist L (coordChart o t z) x ≤ r ↔ ∃ w, dZ z w ≤ r ∧ x = coordChart o t w := by
  have hax : ResetGeom.torusLinfDist L (coordChart o t z) x ≤ r ↔
      ∀ a, ResetGeom.zmodDist (coordChart o t z a) (x a) ≤ r := by
    refine ⟨fun h a => (GapA.Sched.Grid.zmodDist_le_linf _ _ a).trans h, fun h => ?_⟩
    unfold ResetGeom.torusLinfDist
    exact max_le (h 0) (max_le (h 1) (h 2))
  rw [hax]
  constructor
  · intro h
    choose k hk hx using fun a => exists_lift _ r (h a)
    refine ⟨fun a => z a + k a, dZ_le.mpr fun a => by have := hk a; omega, funext fun a => ?_⟩
    rw [hx a]; unfold coordChart; push_cast; ring
  · rintro ⟨w, hw, rfl⟩ a
    have h1 : coordChart o t w a = coordChart o t z a + ((w a - z a : ℤ) : ZMod L) := by
      unfold coordChart; push_cast; ring
    rw [h1]
    refine (zmodDist_coord_le _ _).trans ?_
    have := dZ_le.mp hw a
    omega

/-- The tile of a regular position. -/
lemma mem_tile_chart {G : Grid L} {t w : Fin 3 → ℤ} (h : ∀ a, RegAx L G.b (w a + t a)) (x : Torus3D L) :
    x ∈ G.tile (G.tileOf (coordChart G.o t w)) ↔
      ∃ u : Fin 3 → ℤ, x = coordChart G.o t u ∧ (∀ a, 0 ≤ u a + t a ∧ u a + t a < L) ∧
        ∀ a, (u a + t a) / (G.b : ℤ) = (w a + t a) / G.b := by
  rw [G.mem_tile, G.tileOf_eq_iff]
  have hw : ∀ a, (G.idx (coordChart G.o t w) a).val = blk L G.b (w a + t a).toNat := fun a => by
    change blk L G.b (G.o a + ((w a + t a : ℤ) : ZMod L) - G.o a).val = _
    rw [val_coord (h a).1 (h a).lt]
  have hax : (∀ a, G.idx x a = G.idx (coordChart G.o t w) a) ↔
      ∀ a, blk L G.b (x a - G.o a).val = blk L G.b (w a + t a).toNat :=
    forall_congr' fun a => by rw [Fin.ext_iff, hw a]; rfl
  rw [hax]
  constructor
  · intro hx
    choose m h0 hL hm he using fun a => (blk_eq_iff G.hb (h a) (G.o a) (x a)).mp (hx a)
    refine ⟨fun a => m a - t a, funext fun a => ?_, fun a => ?_, fun a => ?_⟩
    · rw [hm a]; unfold coordChart; dsimp only; rw [sub_add_cancel]
    · dsimp only; rw [sub_add_cancel]; exact ⟨h0 a, hL a⟩
    · dsimp only; rw [sub_add_cancel]; exact he a
  · rintro ⟨u, rfl, h0, he⟩ a
    exact (blk_eq_iff G.hb (h a) (G.o a) _).mpr ⟨u a + t a, (h0 a).1, (h0 a).2, rfl, he a⟩

/-- Same quotient: distance less than the side. -/
lemma dZ_le_of_quot {b : ℕ} (hb : 1 ≤ b) {t u w : Fin 3 → ℤ}
    (h : ∀ a, (u a + t a) / (b : ℤ) = (w a + t a) / b) : dZ w u ≤ b := by
  rw [dZ_le]; intro a
  have hb' : (0 : ℤ) < b := by exact_mod_cast hb
  have h1 := Int.emod_add_mul_ediv (u a + t a) b
  have h2 := Int.emod_add_mul_ediv (w a + t a) b
  have h3 := Int.emod_nonneg (u a + t a) hb'.ne'
  have h4 := Int.emod_nonneg (w a + t a) hb'.ne'
  have h5 := Int.emod_lt_of_pos (u a + t a) hb'
  have h6 := Int.emod_lt_of_pos (w a + t a) hb'
  rw [h a] at h1
  omega

/-- The quotients of two charts whose shifts differ by a multiple of `b`. -/
lemma quot_shift {b : ℕ} {t t' : ℤ} (h : (b : ℤ) ∣ t' - t) (u : ℤ) :
    (u + t') / (b : ℤ) = (u + t) / b + (t' - t) / b := by
  rw [show u + t' = (u + t) + (t' - t) by ring, Int.add_ediv_of_dvd_right h]

/-- One half of `tile_enl_match`. -/
lemma enl_chart_sub {G : Grid L} {G' : Grid L'} (hbb : G'.b = G.b) {t t' w : Fin 3 → ℤ}
    (hd : ∀ a, (G.b : ℤ) ∣ t' a - t a) (h : ∀ a, RegAx L G.b (w a + t a))
    (h' : ∀ a, RegAx L' G.b (w a + t' a)) (r : ℕ) {y : Torus3D L}
    (hy : y ∈ enl (G.tile (G.tileOf (coordChart G.o t w))) r) :
    ∃ v, dZ w v ≤ G.b + r ∧ y = coordChart G.o t v ∧
      coordChart G'.o t' v ∈ enl (G'.tile (G'.tileOf (coordChart G'.o t' w))) r := by
  obtain ⟨x, hx, hxy⟩ := mem_enl.mp hy
  obtain ⟨u, rfl, -, hu⟩ := (mem_tile_chart h x).mp hx
  obtain ⟨v, hv, rfl⟩ := (linf_chart_iff G.o t u r y).mp hxy
  have hu' : ∀ a, (u a + t' a) / (G.b : ℤ) = (w a + t' a) / G.b := fun a => by
    rw [quot_shift (hd a), quot_shift (hd a), hu a]
  refine ⟨v, dZ_triangle (dZ_le_of_quot G.hb hu) hv, rfl, mem_enl.mpr
    ⟨coordChart G'.o t' u, ?_, (linf_chart_iff G'.o t' u r _).mpr ⟨v, hv, rfl⟩⟩⟩
  refine (mem_tile_chart (by rw [hbb]; exact h') _).mpr ⟨u, rfl, fun a => ?_, by rw [hbb]; exact hu'⟩
  have hb' : (0 : ℤ) < G.b := by exact_mod_cast G.hb
  obtain ⟨h1, h2⟩ := h' a
  have h3 := Int.emod_add_mul_ediv (u a + t' a) G.b
  have h4 := Int.emod_add_mul_ediv (w a + t' a) G.b
  have h5 := Int.emod_nonneg (u a + t' a) hb'.ne'
  have h6 := Int.emod_nonneg (w a + t' a) hb'.ne'
  have h7 := Int.emod_lt_of_pos (u a + t' a) hb'
  have h8 := Int.ediv_nonneg h1 hb'.le
  rw [hu' a] at h3
  have h9 : ((8 * (L' / G.b / 8) * G.b : ℕ) : ℤ) ≤ L' := by
    exact_mod_cast (Nat.mul_le_mul_right G.b (Nat.mul_div_le (L' / G.b) 8)).trans (Nat.div_mul_le_self L' G.b)
  have h10 := mul_nonneg hb'.le h8
  constructor <;> linarith

/-- **Neighbourhoods of matched tiles match.**  Two tori, or one torus and a shift by a multiple of `b`. -/
theorem tile_enl_match {G : Grid L} {G' : Grid L'} (hbb : G'.b = G.b) {t t' w : Fin 3 → ℤ}
    (hd : ∀ a, (G.b : ℤ) ∣ t' a - t a) (h : ∀ a, RegAx L G.b (w a + t a))
    (h' : ∀ a, RegAx L' G.b (w a + t' a)) (r : ℕ) :
    SetMatch (chartRel (coordChart G.o t) (coordChart G'.o t') (zball dZ w (G.b + r)))
      (enl (G.tile (G.tileOf (coordChart G.o t w))) r)
      (enl (G'.tile (G'.tileOf (coordChart G'.o t' w))) r) := by
  constructor
  · intro y hy
    obtain ⟨v, hv, rfl, hm⟩ := enl_chart_sub hbb hd h h' r hy
    exact ⟨_, hm, v, hv, rfl, rfl⟩
  · intro y hy
    obtain ⟨v, hv, rfl, hm⟩ := enl_chart_sub (G := G') (G' := G) hbb.symm (t := t') (t' := t) (w := w)
      (fun a => by rw [hbb, ← neg_sub, dvd_neg]; exact hd a) (by rw [hbb]; exact h') (by rw [hbb]; exact h) r hy
    exact ⟨_, hm, v, by rw [hbb] at hv; exact hv, rfl, rfl⟩

/-- **Matched tiles have one colour**, if the shifts differ by a multiple of `8 b`. -/
theorem colour_eq {G : Grid L} {G' : Grid L'} (hbb : G'.b = G.b) {t t' w : Fin 3 → ℤ}
    (hd : ∀ a, ((8 * G.b : ℕ) : ℤ) ∣ t' a - t a) (h : ∀ a, RegAx L G.b (w a + t a))
    (h' : ∀ a, RegAx L' G.b (w a + t' a)) :
    G'.colour (G'.tileOf (coordChart G'.o t' w)) = G.colour (G.tileOf (coordChart G.o t w)) := by
  unfold Grid.colour Grid.tileOf
  refine congrArg _ (funext fun a => Fin.ext ?_)
  simp only [Equiv.symm_apply_apply]
  change axCol (L' / G'.b) (blk L' G'.b (G'.o a + ((w a + t' a : ℤ) : ZMod L') - G'.o a).val) =
    axCol (L / G.b) (blk L G.b (G.o a + ((w a + t a : ℤ) : ZMod L) - G.o a).val)
  rw [val_coord (h a).1 (h a).lt, val_coord (h' a).1 (h' a).lt, hbb, (h a).col G.hb, (h' a).col G.hb]
  obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (h a).1
  obtain ⟨m', hm'⟩ := Int.eq_ofNat_of_zero_le (h' a).1
  have hb' : (0 : ℤ) < G.b := by exact_mod_cast G.hb
  obtain ⟨k, hk⟩ := hd a
  have h1 := quot_shift ((Dvd.intro_left (8 : ℤ) (by push_cast; ring)).trans (hd a)) (w a)
  have h2 : (t' a - t a) / (G.b : ℤ) = 8 * k := by
    rw [hk, show ((8 * G.b : ℕ) : ℤ) * k = G.b * (8 * k) by push_cast; ring, Int.mul_ediv_cancel_left _ hb'.ne']
  rw [h2, hm, hm'] at h1
  rw [hm, hm', Int.toNat_natCast, Int.toNat_natCast]
  have h3 : ((m' / G.b : ℕ) : ℤ) = ((m / G.b : ℕ) : ℤ) + 8 * k := by push_cast; exact h1
  omega

end Two

/-! ## 3. The concrete schedule -/

lemma testR_le_boxR {P : ScaleParams} (H : HorizonConfig P) (s B : ℕ) : testR H s B ≤ boxR H s B := by
  unfold boxR; omega

section Sched

variable {P : ScaleParams} {H H' : HorizonConfig P} {PC PC' : Type} [Fintype PC]
  [DecidableEq PC] [Fintype PC'] [DecidableEq PC'] {PV : PC → Type} [∀ c, Fintype (PV c)]
  [∀ c, DecidableEq (PV c)] {PV' : PC' → Type} [∀ c, Fintype (PV' c)] [∀ c, DecidableEq (PV' c)]
  {Pp : Replay.FiniteProductSpace PC PV} {Pp' : Replay.FiniteProductSpace PC' PV'}
  {pS : PC → Torus3D H.L} {pS' : PC' → Torus3D H'.L} {I : SchedInp P H} {I' : SchedInp P H'}

/-- **`TilingChart` for the concrete schedule.**  Hypotheses: equal sides and radii at the stage, chart shifts
which differ by multiples of `8 b`, a window without seam, and for each matched pair of tiles the statement
about this pair alone: equal cuts and equal written records (`hrule`). -/
theorem tilingChart_sched (F : SeedFam Pp I pS) (F' : SeedFam Pp' I' pS') (A A' : ℝ) (s : Fin H.m)
    (s' : Fin H'.m) {tsub : Fin (I.grid s).nT → (Torus3D H.L → SRec) → Set ℝ → Finset ℝ}
    {tsub' : Fin (I'.grid s').nT → (Torus3D H'.L → SRec) → Set ℝ → Finset ℝ}
    {ω : FullOmega H.L H.m PC PV} {ω' : FullOmega H'.L H'.m PC' PV'}
    (hside : side H' s'.val = side H s.val) (htest : testR H' s'.val I'.B = testR H s.val I.B)
    (hbox : boxR H' s'.val I'.B = boxR H s.val I.B) {t t' z₀ : Fin 3 → ℤ} {N : ℕ}
    (hd : ∀ a, ((8 * side H s.val : ℕ) : ℤ) ∣ t' a - t a)
    (hreg : ∀ w, dZ z₀ w ≤ N → ∀ a, RegAx H.L (side H s.val) (w a + t a) ∧ RegAx H'.L (side H s.val) (w a + t' a))
    (hrule : ∀ w M, dZ z₀ w + (side H s.val + boxR H s.val I.B) ≤ M → M ≤ N →
      let S := chartRel (coordChart (I.o s.val) t) (coordChart (I'.o s'.val) t') (zball dZ z₀ M)
      let k := (I.grid s).tileOf (coordChart (I.o s.val) t w)
      let k' := (I'.grid s').tileOf (coordChart (I'.o s'.val) t' w)
      ∀ r r', RecMatch S Eq r r' → tsub k r = tsub' k' r' ∧
        ∀ e x x', S x x' → x ∈ (I.cfg s k false).Q_test → x' ∈ (I'.cfg s' k' false).Q_test →
          (tileRes (schedLoc F A s tsub) k ω r e).2 x = (tileRes (schedLoc F' A' s' tsub') k' ω' r' e).2 x')
    : TilingChart (schedLoc F A s tsub) (schedLoc F' A' s' tsub') ω ω' (I.color s) (I'.color s')
      (coordChart (I.o s.val) t) (coordChart (I'.o s'.val) t') dZ z₀ N
      (testR H s.val I.B + (side H s.val + boxR H s.val I.B)) := by
  intro r hr z hz
  have hd1 : ∀ a, (((I.grid s).b : ℕ) : ℤ) ∣ t' a - t a := fun a =>
    (Dvd.intro_left (8 : ℤ) (by push_cast; rfl)).trans (hd a)
  have hTR := testR_le_boxR H s.val I.B
  constructor
  · intro k hk
    obtain ⟨x, hx, hxz⟩ := mem_enl.mp hk
    rw [torusLinfDist_symm] at hxz
    obtain ⟨w, hw, rfl⟩ := (linf_chart_iff (I.o s.val) t z _ x).mp hxz
    have hzw := dZ_triangle hz hw
    have hR := hreg w (hzw.trans (by omega))
    obtain rfl := ((I.grid s).mem_tile).mp hx
    refine ⟨(I'.grid s').tileOf (coordChart (I'.o s'.val) t' w), congrArg (Fin.castLE _) (colour_eq (G := I.grid s)
      (G' := I'.grid s') hside hd (fun a => (hR a).1) fun a => (hR a).2), ?_, ?_⟩
    · obtain ⟨v, hv, h1, h2⟩ := enl_chart_sub (G := I.grid s) (G' := I'.grid s') hside hd1 (fun a => (hR a).1)
        (fun a => (hR a).2) (testR H s.val I.B) hk
      refine mem_enl.mpr ⟨coordChart (I'.o s'.val) t' w, (I'.grid s').mem_tile.mpr rfl, ?_⟩
      rw [htest]
      exact (linf_chart_iff (I'.o s'.val) t' w _ _).mpr ⟨z, by rw [dZ_le] at hw ⊢; intro a; have := hw a; omega, rfl⟩
    · have hM := hrule w (r + (testR H s.val I.B + (side H s.val + boxR H s.val I.B))) (by omega) hr
      refine ⟨?_, fun q q' hq => (hM q q' hq).1, fun q q' hq => (hM q q' hq).2⟩
      have h1 := tile_enl_match (G := I.grid s) (G' := I'.grid s') hside hd1 (fun a => (hR a).1)
        (fun a => (hR a).2) (boxR H s.val I.B)
      have h2 : ∀ x x', chartRel (coordChart (I.o s.val) t) (coordChart (I'.o s'.val) t')
          (zball dZ w ((I.grid s).b + boxR H s.val I.B)) x x' →
          chartRel (coordChart (I.o s.val) t) (coordChart (I'.o s'.val) t')
            (zball dZ z₀ (r + (testR H s.val I.B + (side H s.val + boxR H s.val I.B)))) x x' := by
        rintro x x' ⟨v, hv, e1, e2⟩
        exact ⟨v, (dZ_triangle hzw hv).trans (le_of_eq (Nat.add_assoc _ _ _)), e1, e2⟩
      change SetMatch _ (enl _ (boxR H s.val I.B)) (enl _ (boxR H' s'.val I'.B))
      rw [hbox]
      exact ⟨fun y hy => (h1.1 y hy).imp fun y' h => ⟨h.1, h2 _ _ h.2⟩,
        fun y' hy' => (h1.2 y' hy').imp fun y h => ⟨h.1, h2 _ _ h.2⟩⟩
  · intro k' hk'
    obtain ⟨x, hx, hxz⟩ := mem_enl.mp hk'
    rw [torusLinfDist_symm, htest] at hxz
    obtain ⟨w, hw, rfl⟩ := (linf_chart_iff (I'.o s'.val) t' z _ x).mp hxz
    have hR := hreg w ((dZ_triangle hz hw).trans (by omega))
    obtain rfl := ((I'.grid s').mem_tile).mp hx
    refine ⟨(I.grid s).tileOf (coordChart (I.o s.val) t w), congrArg (Fin.castLE _) (colour_eq (G := I.grid s)
      (G' := I'.grid s') hside hd (fun a => (hR a).1) fun a => (hR a).2).symm, ?_⟩
    refine mem_enl.mpr ⟨coordChart (I.o s.val) t w, (I.grid s).mem_tile.mpr rfl, ?_⟩
    exact (linf_chart_iff (I.o s.val) t w _ _).mpr ⟨z, by rw [dZ_le] at hw ⊢; intro a; have := hw a; omega, rfl⟩

end Sched

end Anderson3D.PrefixTree
