import Anderson3D.GapASchedGrid
import Anderson3D.SiteOrder

/-!
# Part A, concrete schedule 2: the tile configurations of a stage

At stage `s < m` with clock `t = t_s`: tile side `b = ⌈t^-6⌉`, cascade radius `(B+1) R_0`, tested
radius `ρ = (B+1) R_0 + ⌈t^-5⌉`.

* `K_0 = U_phys`: `L∞` neighbourhood of the tile of radius `(B+1) R_0` (every possible edit).
* `Q_test`: radius `ρ`.  `Q_0`: radius `ρ + b`.  `Q_1`: radius `3 (ρ + b)`.
* `C_tile = (4 B + 21)^3`.

`cfg` is defined at every clock `t ≤ 1`.  Facts about one tile:
`notMem_Qtest_linf` / `notMem_Qtest_l1` (a site outside `Q_test` is at distance `≥ t^-5` from the
cascade range), `notMem_Q0_linf` (a site outside `Q_0` is at distance `≥ t^-6` from the tested rows),
`Q0_buffer` and `K0_diam` (the fields `hQ0_buffer`, `hK0_diam` of `TilePrestateCond`).
Below the clock `schedTstar B = 1 / (100 (B + 2))` the neighbourhoods of distinct tiles of one colour
are separated (`Q1_sep`, `U_disjoint`), and every site is in at most `4096` tested regions.
-/

namespace Anderson3D.GapA.Sched

open Anderson3D Anderson3D.StageState Anderson3D.OrdinaryTile
open AndersonTools

noncomputable section

variable {P : ScaleParams}

/-! ## 1. Scales -/

lemma sched_clock_anti (H : HorizonConfig P) {i j : ℕ} (hij : i ≤ j) : H.clock j ≤ H.clock i := by
  unfold HorizonConfig.clock Replay.clockM
  exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one P.hq0.le P.hq_lt1.le hij)
    (Replay.lambdaSq_nonneg P.hq0 P.hq_lt1 H.hm_pos)

/-- Tile side `⌈t_s^-6⌉`. -/
def side (H : HorizonConfig P) (s : ℕ) : ℕ := Nat.ceil ((H.clock s) ^ (-6 : ℝ))

/-- Test buffer `⌈t_s^-5⌉`. -/
def buf5 (H : HorizonConfig P) (s : ℕ) : ℕ := Nat.ceil ((H.clock s) ^ (-5 : ℝ))

/-- Cascade radius `(B + 1) ⌈t_s^-u⌉`. -/
def cascR (H : HorizonConfig P) (s B : ℕ) : ℕ :=
  (B + 1) * Nat.ceil ((H.clock s) ^ (-Freedman.uPar))

/-- Tested radius. -/
def testR (H : HorizonConfig P) (s B : ℕ) : ℕ := cascR H s B + buf5 H s

lemma one_le_clock_rpow (H : HorizonConfig P) (s : ℕ) {a : ℝ} (ha : 0 ≤ a) :
    1 ≤ (H.clock s) ^ (-a) :=
  Real.one_le_rpow_of_pos_of_le_one_of_nonpos (H.clock_pos s) (H.clock_le_one s) (by linarith)

lemma clock_rpow_le (H : HorizonConfig P) (s : ℕ) {a c : ℝ} (h : a ≤ c) :
    (H.clock s) ^ (-a) ≤ (H.clock s) ^ (-c) :=
  Real.rpow_le_rpow_of_exponent_ge (H.clock_pos s) (H.clock_le_one s) (by linarith)

lemma ceil_rpow_le (H : HorizonConfig P) (s : ℕ) {a : ℝ} (ha : 0 ≤ a) :
    (Nat.ceil ((H.clock s) ^ (-a)) : ℝ) ≤ 2 * (H.clock s) ^ (-a) := by
  have h1 := one_le_clock_rpow H s ha
  have h2 := Nat.ceil_lt_add_one (zero_le_one.trans h1)
  linarith

lemma side_pos (H : HorizonConfig P) (s : ℕ) : 1 ≤ side H s :=
  Nat.one_le_iff_ne_zero.2 (Nat.ceil_pos.2 (Real.rpow_pos_of_pos (H.clock_pos s) _)).ne'

/-- The torus holds at least one tile at every stage. -/
lemma side_le_L (H : HorizonConfig P) {s : ℕ} (hs : s ≤ H.m) : side H s ≤ H.L := by
  refine Nat.ceil_le.2 (le_trans ?_ H.hL_ge_tm20)
  refine (clock_rpow_le H s (show (6 : ℝ) ≤ 20 by norm_num)).trans ?_
  exact Real.rpow_le_rpow_of_nonpos (H.clock_pos _) (sched_clock_anti H hs) (by norm_num)

lemma side_le (H : HorizonConfig P) (s : ℕ) : (side H s : ℝ) ≤ 2 * (H.clock s) ^ (-6 : ℝ) :=
  ceil_rpow_le H s (by norm_num)

lemma le_side (H : HorizonConfig P) (s : ℕ) : (H.clock s) ^ (-6 : ℝ) ≤ side H s := Nat.le_ceil _

lemma le_buf5 (H : HorizonConfig P) (s : ℕ) : (H.clock s) ^ (-5 : ℝ) ≤ buf5 H s := Nat.le_ceil _

lemma uPar_bounds : 0 ≤ Freedman.uPar ∧ Freedman.uPar ≤ 5 := by
  unfold Freedman.uPar; constructor <;> norm_num

/-- `(B + 1) R_0 + ⌈t^-5⌉ ≤ 2 (B + 2) t^-5`. -/
lemma testR_le (H : HorizonConfig P) (s B : ℕ) :
    (testR H s B : ℝ) ≤ 2 * ((B : ℝ) + 2) * (H.clock s) ^ (-5 : ℝ) := by
  have h1 := (ceil_rpow_le H s uPar_bounds.1).trans
    (mul_le_mul_of_nonneg_left (clock_rpow_le H s uPar_bounds.2) (by norm_num))
  have h2 : (buf5 H s : ℝ) ≤ 2 * (H.clock s) ^ (-5 : ℝ) := ceil_rpow_le H s (by norm_num)
  have h3 := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ (B : ℝ) + 1 by positivity)
  unfold testR cascR
  push_cast
  linarith

/-- Tile constant; it depends on the cascade cap only. -/
def schedC (B : ℕ) : ℝ := (4 * (B : ℝ) + 21) ^ 3

lemma one_le_schedC (B : ℕ) : 1 ≤ schedC B := by
  unfold schedC
  exact one_le_pow₀ (by linarith [(Nat.cast_nonneg B : (0 : ℝ) ≤ B)])

lemma diam_real_le (H : HorizonConfig P) (s B : ℕ) {r : ℕ} (hr : r ≤ testR H s B + side H s) :
    ((2 * (2 * side H s + r) + 1 : ℕ) : ℝ) ≤ (4 * (B : ℝ) + 21) * (H.clock s) ^ (-6 : ℝ) := by
  have hX := one_le_clock_rpow H s (show (0 : ℝ) ≤ 6 by norm_num)
  have h1 := side_le H s
  have h2 := (testR_le H s B).trans (mul_le_mul_of_nonneg_left
    (clock_rpow_le H s (show (5 : ℝ) ≤ 6 by norm_num)) (by positivity))
  have h3 : (r : ℝ) ≤ testR H s B + side H s := by exact_mod_cast hr
  push_cast
  nlinarith

lemma cube_le (H : HorizonConfig P) (s B : ℕ) {r n : ℕ} (hr : r ≤ testR H s B + side H s)
    (hn : n ≤ (2 * (2 * side H s + r) + 1) ^ 3) {e : ℝ} (he : 18 ≤ e) :
    (n : ℝ) ≤ schedC B * (H.clock s) ^ (-e) := by
  have h1 : (n : ℝ) ≤ ((2 * (2 * side H s + r) + 1 : ℕ) : ℝ) ^ 3 := by exact_mod_cast hn
  have h2 := pow_le_pow_left₀ (Nat.cast_nonneg _) (diam_real_le H s B hr) 3
  have h3 : ((H.clock s) ^ (-6 : ℝ)) ^ 3 = (H.clock s) ^ (-18 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (H.clock_pos s).le]; norm_num
  rw [mul_pow, h3] at h2
  exact (h1.trans h2).trans
    (mul_le_mul_of_nonneg_left (clock_rpow_le H s he) (zero_le_one.trans (one_le_schedC B)))

/-! ## 2. Configurations -/

/-- Data of the concrete schedule: enough colours, the cascade cap `B`, and a tiling offset per
stage. -/
structure SchedInp (P : ScaleParams) (H : HorizonConfig P) where
  hNc : schedNc ≤ P.Nc
  B : ℕ
  hB : 100 ≤ B
  o : ℕ → Torus3D H.L

namespace SchedInp

variable {H : HorizonConfig P} (I : SchedInp P H)

/-- Tile grid of stage `s`. -/
def grid (s : Fin H.m) : Grid H.L where
  b := side H s.val
  hb := side_pos H s.val
  hbL := side_le_L H s.isLt.le
  o := I.o s.val

/-- Colour of tile `k` as a colour of `P`. -/
def color (s : Fin H.m) (k : Fin (I.grid s).nT) : Fin P.Nc := Fin.castLE I.hNc ((I.grid s).colour k)

lemma colour_eq_of_color {s : Fin H.m} {k k' : Fin (I.grid s).nT} (h : I.color s k = I.color s k') :
    (I.grid s).colour k = (I.grid s).colour k' := Fin.castLE_injective I.hNc h

/-- Neighbourhood of tile `k`. -/
def nbhd (s : Fin H.m) (k : Fin (I.grid s).nT) (r : ℕ) : Finset (Torus3D H.L) :=
  enl ((I.grid s).tile k) r

/-- **Configuration of tile `k`**: ordinary (`aux = false`) or all-auxiliary retry (`aux = true`). -/
def cfg (s : Fin H.m) (k : Fin (I.grid s).nT) (aux : Bool) :
    TileConfig P H s.val (I.color s k).val where
  hs_lt := s.isLt
  hl_lt := (I.color s k).isLt
  B_cap := I.B
  hB_ge := I.hB
  slotList := (SiteOrd.siteOrder ((I.grid s).tile k))
  hslots_nodup := SiteOrd.siteOrder_nodup _
  Q_test := I.nbhd s k (testR H s.val I.B)
  Q_0 := I.nbhd s k (testR H s.val I.B + side H s.val)
  Q_1 := I.nbhd s k (3 * (testR H s.val I.B + side H s.val))
  K_0 := I.nbhd s k (cascR H s.val I.B)
  U_phys := I.nbhd s k (cascR H s.val I.B)
  allAux := aux
  C_tile := schedC I.B
  hC_tile_ge1 := one_le_schedC I.B
  hslots_sub_test := by rw [SiteOrd.siteOrder_toFinset]; exact subset_enl _ _
  htest_sub_Q0 := enl_mono _ (Nat.le_add_right _ _)
  hQ0_sub_Q1 := enl_mono _ (by omega)
  hslots_sub_K0 := by rw [SiteOrd.siteOrder_toFinset]; exact subset_enl _ _
  hK0_sub_U := Finset.Subset.refl _
  hslots_card := by
    rw [SiteOrd.length_siteOrder]
    exact cube_le H s.val I.B (r := 0) (Nat.zero_le _)
      ((Finset.card_le_card (subset_enl _ 0)).trans ((I.grid s).enl_card_le k 0)) (by norm_num)
  hQtest_card := cube_le H s.val I.B (Nat.le_add_right _ _) ((I.grid s).enl_card_le k _) (by norm_num)
  hQ0_card := cube_le H s.val I.B le_rfl ((I.grid s).enl_card_le k _) (by norm_num)
  hK0_card := cube_le H s.val I.B (by unfold testR; omega) ((I.grid s).enl_card_le k _) (by norm_num)
  hU_cascade_closed := by
    intro x hx z hz
    rw [SiteOrd.siteOrder_toFinset] at hx
    exact ⟨mem_enl.2 ⟨x, hx, hz⟩, mem_enl.2 ⟨x, hx, hz⟩⟩

variable (s : Fin H.m) (k : Fin (I.grid s).nT) (aux : Bool)

lemma cfg_Qtile : (I.cfg s k aux).Q_tile = (I.grid s).tile k := SiteOrd.siteOrder_toFinset _

lemma cfg_casc : ((I.cfg s k aux).B_cap + 1) * (I.cfg s k aux).R0 = cascR H s.val I.B := rfl

lemma one_le_numSlots : 1 ≤ (I.cfg s k aux).numSlots := by
  change 1 ≤ (SiteOrd.siteOrder ((I.grid s).tile k)).length
  rw [SiteOrd.length_siteOrder]
  exact Finset.card_pos.2 ((I.grid s).tile_nonempty k)

/-- `K_0 = U_phys` is exactly the cascade range of the slots, so it contains every possible edit. -/
theorem mem_K0_iff (z : Torus3D H.L) : z ∈ (I.cfg s k aux).K_0 ↔
    ∃ x ∈ (I.cfg s k aux).Q_tile, ResetGeom.torusLinfDist H.L x z ≤
      ((I.cfg s k aux).B_cap + 1) * (I.cfg s k aux).R0 := by
  rw [cfg_Qtile, cfg_casc]; exact mem_enl

lemma U_eq_K0 : (I.cfg s k aux).U_phys = (I.cfg s k aux).K_0 := rfl

lemma K0_sub_test : (I.cfg s k aux).K_0 ⊆ (I.cfg s k aux).Q_test :=
  enl_mono _ (Nat.le_add_right _ _)

lemma l1_ge_linf (x y : Torus3D H.L) : ResetGeom.torusLinfDist H.L x y ≤ ResetGeom.torusL1Dist H.L x y :=
  torusLinfDist_le_torusL1Dist H.L x y

/-- **Buffer of the tested region**, as an integer bound: a site
outside `Q_test` is at `L∞` distance `> ⌈t^-5⌉` from the cascade range. -/
theorem notMem_Qtest_nat {y z : Torus3D H.L} (hy : y ∉ (I.cfg s k aux).Q_test)
    (hz : z ∈ (I.cfg s k aux).K_0) : buf5 H s.val < ResetGeom.torusLinfDist H.L y z :=
  lt_linf_of_notMem_enl hy hz

/-- **Buffer of the tested region**: `t^-5 ≤ |y - z|_∞` for `y ∉ Q_test` and `z` within
`(B_cap + 1) R_0` of a slot. -/
theorem notMem_Qtest_linf {y x z : Torus3D H.L} (hy : y ∉ (I.cfg s k aux).Q_test)
    (hx : x ∈ (I.cfg s k aux).Q_tile)
    (hz : ResetGeom.torusLinfDist H.L x z ≤ ((I.cfg s k aux).B_cap + 1) * (I.cfg s k aux).R0) :
    (I.cfg s k aux).t ^ (-5 : ℝ) ≤ (ResetGeom.torusLinfDist H.L y z : ℝ) :=
  (le_buf5 H s.val).trans (by
    exact_mod_cast (I.notMem_Qtest_nat s k aux hy ((I.mem_K0_iff s k aux z).2 ⟨x, hx, hz⟩)).le)

/-- The same buffer in `L¹` distance. -/
theorem notMem_Qtest_l1 {y x z : Torus3D H.L} (hy : y ∉ (I.cfg s k aux).Q_test)
    (hx : x ∈ (I.cfg s k aux).Q_tile)
    (hz : ResetGeom.torusLinfDist H.L x z ≤ ((I.cfg s k aux).B_cap + 1) * (I.cfg s k aux).R0) :
    (I.cfg s k aux).t ^ (-5 : ℝ) ≤ (ResetGeom.torusL1Dist H.L y z : ℝ) :=
  (I.notMem_Qtest_linf s k aux hy hx hz).trans (by exact_mod_cast l1_ge_linf y z)

/-- **Buffer of `Q_0` around the tested rows**: `t^-6 ≤ |y - z|_∞` for `y ∉ Q_0`, `z ∈ Q_test`. -/
theorem notMem_Q0_linf {y z : Torus3D H.L} (hy : y ∉ (I.cfg s k aux).Q_0)
    (hz : z ∈ (I.cfg s k aux).Q_test) :
    (I.cfg s k aux).t ^ (-6 : ℝ) ≤ (ResetGeom.torusLinfDist H.L y z : ℝ) :=
  (le_side H s.val).trans (by exact_mod_cast (lt_linf_of_notMem_enl hy hz).le)

/-- Field `hQ0_buffer` of `TilePrestateCond`. -/
theorem Q0_buffer : ∀ x ∈ (I.cfg s k aux).Q_tile, ∀ y : Torus3D H.L, y ∉ (I.cfg s k aux).Q_0 →
    (I.cfg s k aux).t ^ (-5 : ℝ) ≤ (ResetGeom.torusL1Dist H.L x y : ℝ) := by
  intro x hx y hy
  have h1 := I.notMem_Qtest_l1 s k aux (fun h => hy ((I.cfg s k aux).htest_sub_Q0 h)) hx
    (z := x) (by rw [torusLinfDist_self]; exact Nat.zero_le _)
  rwa [ResetGeom.torusL1Dist_comm] at h1

/-- Field `hK0_diam` of `TilePrestateCond`. -/
theorem K0_diam : ∀ i ∈ (I.cfg s k aux).K_0, ∀ j ∈ (I.cfg s k aux).K_0,
    (ResetGeom.torusLinfDist H.L i j : ℝ) ≤ (I.cfg s k aux).C_tile * (I.cfg s k aux).t ^ (-7 : ℝ) := by
  intro i hi j hj
  have h1 : ResetGeom.torusLinfDist H.L i j ≤ 2 * side H s.val + 2 * cascR H s.val I.B :=
    (I.grid s).enl_diam hi hj
  have h2 := diam_real_le H s.val I.B (r := cascR H s.val I.B) (by unfold testR; omega)
  have h3 : (ResetGeom.torusLinfDist H.L i j : ℝ) ≤
      ((2 * (2 * side H s.val + cascR H s.val I.B) + 1 : ℕ) : ℝ) := by
    exact_mod_cast h1.trans (by omega)
  have hB : (0 : ℝ) ≤ I.B := Nat.cast_nonneg _
  have h4 : 4 * (I.B : ℝ) + 21 ≤ schedC I.B := by
    unfold schedC
    exact le_self_pow₀ (by linarith) (by norm_num)
  have h5 := clock_rpow_le H s.val (show (6 : ℝ) ≤ 7 by norm_num)
  have h6 := Real.rpow_nonneg (H.clock_pos s.val).le (-6 : ℝ)
  exact (h3.trans h2).trans (mul_le_mul h4 h5 h6 (zero_le_one.trans (one_le_schedC I.B)))

/-- Everything a tile configuration refers to lies in one ball of radius `(12 B + 40) t^-6` around
any slot. -/
theorem Q1_sub_ball {x z : Torus3D H.L} (hx : x ∈ (I.cfg s k aux).Q_tile)
    (hz : z ∈ (I.cfg s k aux).Q_1) :
    (ResetGeom.torusLinfDist H.L x z : ℝ) ≤ (12 * (I.B : ℝ) + 40) * (I.cfg s k aux).t ^ (-6 : ℝ) := by
  rw [cfg_Qtile] at hx
  have h1 : ResetGeom.torusLinfDist H.L x z ≤
      2 * side H s.val + 3 * (testR H s.val I.B + side H s.val) := (I.grid s).enl_sub_ball hx hz
  have h2 : (ResetGeom.torusLinfDist H.L x z : ℝ) ≤
      2 * side H s.val + 3 * (testR H s.val I.B + side H s.val) := by exact_mod_cast h1
  have h3 := side_le H s.val
  have h4 := (testR_le H s.val I.B).trans (mul_le_mul_of_nonneg_left
    (clock_rpow_le H s.val (show (5 : ℝ) ≤ 6 by norm_num)) (by positivity))
  have h5 := Real.rpow_nonneg (H.clock_pos s.val).le (-6 : ℝ)
  have hB : (0 : ℝ) ≤ I.B := Nat.cast_nonneg _
  change _ ≤ _ * (H.clock s.val) ^ (-6 : ℝ)
  nlinarith

end SchedInp

/-! ## 3. Separation below an absolute clock -/

/-- Clock threshold of the separation statements; it depends on the cascade cap only. -/
def schedTstar (B : ℕ) : ℝ := 1 / (100 * ((B : ℝ) + 2))

lemma schedTstar_pos (B : ℕ) : 0 < schedTstar B := by unfold schedTstar; positivity

lemma testR_side {H : HorizonConfig P} {s B : ℕ} (ht : H.clock s ≤ schedTstar B) :
    50 * testR H s B ≤ side H s := by
  have h1 := testR_le H s B
  have ht0 := H.clock_pos s
  have h2 : (H.clock s) ^ (-5 : ℝ) = H.clock s * (H.clock s) ^ (-6 : ℝ) := by
    rw [← Real.rpow_one_add' ht0.le (by norm_num)]; norm_num
  have h3 := le_side H s
  have h6 := Real.rpow_nonneg ht0.le (-6 : ℝ)
  have h4 : 100 * ((B : ℝ) + 2) * H.clock s ≤ 1 := by
    unfold schedTstar at ht
    rw [le_div_iff₀ (by positivity)] at ht
    linarith
  have h5 := mul_le_mul_of_nonneg_right h4 h6
  have : (50 * testR H s B : ℝ) ≤ side H s := by
    rw [h2] at h1
    nlinarith
  exact_mod_cast this

namespace SchedInp

variable {H : HorizonConfig P} (I : SchedInp P H) {s : Fin H.m}

/-- **Same-colour separation of the enlarged boxes**: the cubes `Q_1` of two tiles of one colour are
at `L∞` distance `≥ 40 t^-5`. -/
theorem Q1_sep (ht : H.clock s.val ≤ schedTstar I.B) {k k' : Fin (I.grid s).nT} (hne : k ≠ k')
    (hc : I.color s k = I.color s k') {aux aux' : Bool} {z z' : Torus3D H.L}
    (hz : z ∈ (I.cfg s k aux).Q_1) (hz' : z' ∈ (I.cfg s k' aux').Q_1) :
    40 * (H.clock s.val) ^ (-5 : ℝ) ≤ (ResetGeom.torusLinfDist H.L z z' : ℝ) := by
  have h1 : 7 * side H s.val < ResetGeom.torusLinfDist H.L z z' +
      3 * (testR H s.val I.B + side H s.val) + 3 * (testR H s.val I.B + side H s.val) :=
    (I.grid s).enl_sep hne (I.colour_eq_of_color hc) hz hz'
  have h2 := testR_side ht
  have h3 : 40 * buf5 H s.val ≤ ResetGeom.torusLinfDist H.L z z' := by unfold testR at *; omega
  have h4 : (40 * buf5 H s.val : ℝ) ≤ ResetGeom.torusLinfDist H.L z z' := by exact_mod_cast h3
  linarith [le_buf5 H s.val]

/-- The physical coordinates of two tiles of one colour are disjoint. -/
theorem U_disjoint (ht : H.clock s.val ≤ schedTstar I.B) {k k' : Fin (I.grid s).nT} (hne : k ≠ k')
    (hc : I.color s k = I.color s k') (aux aux' : Bool) :
    Disjoint (I.cfg s k aux).U_phys (I.cfg s k' aux').U_phys := by
  have h2 := testR_side ht
  refine (I.grid s).enl_disjoint hne (I.colour_eq_of_color hc) (r := cascR H s.val I.B) ?_
  change _ ≤ 7 * side H s.val
  unfold testR at h2; omega

/-- The tested regions of two tiles of one colour are disjoint. -/
theorem test_disjoint (ht : H.clock s.val ≤ schedTstar I.B) {k k' : Fin (I.grid s).nT}
    (hne : k ≠ k') (hc : I.color s k = I.color s k') (aux aux' : Bool) :
    Disjoint (I.cfg s k aux).Q_test (I.cfg s k' aux').Q_test := by
  have h2 := testR_side ht
  refine (I.grid s).enl_disjoint hne (I.colour_eq_of_color hc) (r := testR H s.val I.B) ?_
  change _ ≤ 7 * side H s.val
  omega

/-- **Bounded overlap of the neighbourhoods** up to the radius of `Q_0`. -/
theorem nbhd_overlap (ht : H.clock s.val ≤ schedTstar I.B) {r : ℕ}
    (hr : r ≤ testR H s.val I.B + side H s.val) (x : Torus3D H.L) :
    (Finset.univ.filter fun k => x ∈ I.nbhd s k r).card ≤ schedNc := by
  have h2 := testR_side ht
  refine (I.grid s).enl_overlap ?_ x
  change _ ≤ 7 * side H s.val
  omega

end SchedInp

end

end Anderson3D.GapA.Sched
