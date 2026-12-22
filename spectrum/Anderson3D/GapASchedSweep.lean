import Anderson3D.GapASchedConfig
import Anderson3D.GapATileMass
import Anderson3D.GapAProb

/-!
# Part A, concrete schedule 3: the sweep schedule and its seeds

* `SeedFam`: for every tile an embedding of its slot draws into private coordinates
  (`GapAProb.TileSeedEmbedding`) with sites in the tile, distinct tiles using distinct coordinates.
* `privFam`: a concrete private product space `PrivIx`, `PrivVal`, `privSpace` with such a family.
* `fullEmb`: the tile sample as coordinates of the full sample, at every stage.
* `sched`: **the schedule**, and `sched_valid : SweepScheduleValid`.
* `sched_seed_law`, `sched_seed_cyl_law`: law of a tile seed, also given an event not reading it;
  `readCoords_disjoint`: seeds of distinct tiles of one colour read disjoint coordinates.
* `sched_seed_flips`: the seeds read true flips.
* `sched_order_overlap`, `sched_order_sep`, `sched_order_disjoint`: the shapes of `RowSweep.overlap`,
  `RowSweep.sep`, and disjoint tested regions within a colour.
-/

namespace Anderson3D.GapA.Sched

open Anderson3D Anderson3D.StageState Anderson3D.OrdinaryTile Anderson3D.Multiscale
open Anderson3D.GapAProb Anderson3D.GapA.Exec
open AndersonTools

noncomputable section

variable {P : ScaleParams} {H : HorizonConfig P}

/-! ## 1. Tile samples inside the full sample -/

section Seeds

variable {PrivCoord : Type} [Fintype PrivCoord] [DecidableEq PrivCoord]
  {PrivVal : PrivCoord → Type} [∀ c, Fintype (PrivVal c)] [∀ c, DecidableEq (PrivVal c)]
  {P_priv : Replay.FiniteProductSpace PrivCoord PrivVal}

/-- The tile sample inside the full sample: `toFull0` at stage `0`, `toFull` later. -/
def fullEmb : {s l : ℕ} → {T : TileConfig P H s l} →
    TileSeedEmbedding P H PrivCoord PrivVal P_priv T → TileFullEmbedding P H PrivCoord PrivVal P_priv T
  | 0, _, _, S => S.toFull0
  | s + 1, _, _, S => S.toFull (Nat.succ_pos s)

lemma fullEmb_readCoords_sub {s l : ℕ} {T : TileConfig P H s l}
    (S : TileSeedEmbedding P H PrivCoord PrivVal P_priv T) (privSite : PrivCoord → Torus3D H.L)
    {B : Finset (Torus3D H.L)} (hU : T.U_phys ⊆ B) (hpriv : ∀ j, privSite (S.slotCoord j) ∈ B) :
    (fullEmb S).readCoords ⊆ fullSpatialSupport (m := H.m) privSite B := by
  cases s with
  | zero => exact readCoords0_sub_fullSpatialSupport S privSite hU hpriv
  | succ s => exact readCoords_sub_fullSpatialSupport S (Nat.succ_pos s) privSite hU hpriv

lemma nextFlip_of_mem {s l : ℕ} {T : TileConfig P H s l} {ω : TileOmega P H T} {x : Torus3D H.L}
    (hx : x ∈ T.U_phys) :
    omegaNextFlip T ω x = ω (.phys ⟨x, hx⟩ ⟨0, Nat.sub_pos_of_lt T.hs_lt⟩) :=
  dite_eq_left hx

lemma nextFlip_of_notMem {s l : ℕ} {T : TileConfig P H s l} {ω : TileOmega P H T} {x : Torus3D H.L}
    (hx : x ∉ T.U_phys) : omegaNextFlip T ω x = false :=
  dite_eq_right hx

/-- The next-step flip of a tile sample is a true flip of the full sample from stage `s` on. -/
lemma fullEmb_nextFlip {s l : ℕ} {T : TileConfig P H s l}
    (S : TileSeedEmbedding P H PrivCoord PrivVal P_priv T) (ω : FullOmega H.L H.m PrivCoord PrivVal)
    (x : Torus3D H.L) (hs1 : 1 ≤ s) (h : omegaNextFlip T ((fullEmb S).pull ω) x = true) :
    ∃ i : Fin (H.m - 1), s ≤ i.val + 1 ∧ fullOmegaFlips ω (x, i) = true := by
  cases s with
  | zero => omega
  | succ s =>
    by_cases hx : x ∈ T.U_phys
    · rw [nextFlip_of_mem hx] at h
      exact ⟨⟨s + 1 - 1 + 0, TileSeedEmbedding.flipIdx_lt (Nat.succ_pos s)
        ⟨0, Nat.sub_pos_of_lt T.hs_lt⟩⟩, by simp only; omega, h⟩
    · rw [nextFlip_of_notMem hx] at h
      exact absurd h Bool.false_ne_true

variable (P_priv) in
/-- Private seed coordinates for all tiles of all stages. -/
structure SeedFam (I : SchedInp P H) (privSite : PrivCoord → Torus3D H.L) where
  S : ∀ (s : Fin H.m) (k : Fin (I.grid s).nT),
    TileSeedEmbedding P H PrivCoord PrivVal P_priv (I.cfg s k false)
  site : ∀ s k j, privSite ((S s k).slotCoord j) ∈ (I.cfg s k false).Q_tile
  inj : ∀ s k j s' k' j', (S s k).slotCoord j = (S s' k').slotCoord j' →
    s = s' ∧ HEq k k'

end Seeds

/-! ## 2. A concrete private space -/

section Priv

variable (I : SchedInp P H)

/-- Slot `j` of tile `k` of stage `s`. -/
abbrev PrivIx : Type :=
  Σ s : Fin H.m, Σ k : Fin (I.grid s).nT, Fin (I.cfg s k false).numSlots

/-- Values of the draw of a slot. -/
abbrev PrivV (c : PrivIx I) : Type := Fin (2 * ((I.cfg c.1 c.2.1 false).numSlots - c.2.2.val))

/-- The site of a slot. -/
def privSite (c : PrivIx I) : Torus3D H.L := (I.cfg c.1 c.2.1 false).slotList[c.2.2.val]'c.2.2.isLt

/-- Independent uniform draws. -/
def privSpace : Replay.FiniteProductSpace (PrivIx I) (PrivV I) where
  margin := fun c _ => ((2 * ((I.cfg c.1 c.2.1 false).numSlots - c.2.2.val) : ℕ) : ℝ)⁻¹
  margin_nonneg := fun _ _ => by positivity
  margin_sum_one := fun c => (allAuxSeedSpace (I.cfg c.1 c.2.1 false).numSlots).margin_sum_one c.2.2

/-- The seed family of the concrete private space. -/
def privFam : SeedFam (privSpace I) I (privSite I) where
  S := fun s k =>
    { slotCoord := fun j => ⟨s, k, j⟩
      slotCoord_inj := fun j j' h => by simpa using h
      slotDec := fun _ => Equiv.refl _
      slot_margin := fun _ _ => rfl }
  site := fun s k j => List.mem_toFinset.2 (List.getElem_mem _)
  inj := fun s k j s' k' j' h => by
    obtain ⟨rfl, h2⟩ := Sigma.mk.inj_iff.1 h
    obtain ⟨rfl, _⟩ := Sigma.mk.inj_iff.1 (eq_of_heq h2)
    exact ⟨rfl, HEq.rfl⟩

end Priv

/-! ## 3. The schedule -/

lemma tile_disjoint (I : SchedInp P H) (s : Fin H.m) {k k' : Fin (I.grid s).nT} (hne : k ≠ k') :
    Disjoint (I.cfg s k false).Q_tile (I.cfg s k' false).Q_tile := by
  rw [I.cfg_Qtile, I.cfg_Qtile]
  refine Finset.disjoint_left.2 fun x hx hx' => hne ?_
  exact ((I.grid s).mem_tile.1 hx).symm.trans ((I.grid s).mem_tile.1 hx')

lemma mem_own_tile (I : SchedInp P H) (s : Fin H.m) (x : Torus3D H.L) :
    x ∈ (I.cfg s ((I.grid s).tileOf x) false).Q_tile := by
  rw [I.cfg_Qtile]; exact (I.grid s).mem_tile.2 rfl

/-- Counting along a list without repetitions. -/
lemma card_along_le {n : ℕ} {X : Type*} [DecidableEq X] {o : List (Fin n)} (hnd : o.Nodup) (Q : Fin n → Finset X)
    (i : X) : ((Finset.range o.length).filter fun j =>
      i ∈ (if h : j < o.length then Q o[j] else ∅)).card ≤
        (Finset.univ.filter fun k => i ∈ Q k).card := by
  refine Finset.card_le_card_of_surjOn (fun k => o.idxOf k) ?_
  intro j hj
  obtain ⟨hj1, hj2⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hj)
  have hlt := Finset.mem_range.1 hj1
  rw [dite_eq_left hlt] at hj2
  exact ⟨o[j], Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, hj2⟩),
    hnd.idxOf_getElem j hlt⟩

section Schedule

variable {PrivCoord : Type} [Fintype PrivCoord] [DecidableEq PrivCoord]
  {PrivVal : PrivCoord → Type} [∀ c, Fintype (PrivVal c)] [∀ c, DecidableEq (PrivVal c)]
  {P_priv : Replay.FiniteProductSpace PrivCoord PrivVal}
  {I : SchedInp P H} {pSite : PrivCoord → Torus3D H.L}
  (F : SeedFam P_priv I pSite) (A_pass : ℝ) (signOf : GlobalStageState H.L → Torus3D H.L → Bool)

/-- **The concrete sweep schedule of stage `s`.** -/
def sched (s : Fin H.m) : SweepSchedule P H (FullOmega H.L H.m PrivCoord PrivVal) s.val where
  nT := (I.grid s).nT
  color := I.color s
  cfg := fun k => I.cfg s k false
  retryCfg := fun k => I.cfg s k true
  hmain_ord := fun _ => rfl
  hretry_aux := fun _ => rfl
  order := colourOrder (I.color s)
  A_pass := A_pass
  seed := fun k => (fullEmb (F.S s k)).pull
  signOf := signOf

variable (s : Fin H.m)

/-- **The schedule is valid**, at every clock. -/
theorem sched_valid : SweepScheduleValid (sched F A_pass signOf s) where
  order_nodup := colourOrder_nodup _
  order_mem := mem_colourOrder _
  slots_disj := fun _ _ hne => tile_disjoint I s hne
  slots_cover := fun x => ⟨(I.grid s).tileOf x, mem_own_tile I s x⟩
  retry_slots := fun _ => rfl
  cascade_test := fun k x hx z hz =>
    I.K0_sub_test s k false ((I.mem_K0_iff s k false z).2 ⟨x, hx, hz⟩)

/-- Colours are processed one after the other. -/
theorem sched_order_colour :
    (sched F A_pass signOf s).order.Pairwise fun k k' =>
      (sched F A_pass signOf s).color k ≤ (sched F A_pass signOf s).color k' :=
  colourOrder_sorted _

/-- **Absolute constants**: the cascade cap, the tile constant and the number of used colours do not
depend on `q`, `σ`, the horizon or the stage. -/
theorem sched_consts (k : Fin (sched F A_pass signOf s).nT) :
    ((sched F A_pass signOf s).cfg k).B_cap = I.B ∧
    ((sched F A_pass signOf s).retryCfg k).B_cap = I.B ∧
    ((sched F A_pass signOf s).cfg k).C_tile = schedC I.B ∧
    ((sched F A_pass signOf s).retryCfg k).C_tile = schedC I.B ∧
    ((sched F A_pass signOf s).color k).val < 4096 ∧
    1 ≤ ((sched F A_pass signOf s).cfg k).numSlots ∧
    1 ≤ ((sched F A_pass signOf s).retryCfg k).numSlots :=
  ⟨rfl, rfl, rfl, rfl, by rw [← schedNc_eq]; exact ((I.grid s).colour k).isLt,
    I.one_le_numSlots s k false, I.one_le_numSlots s k true⟩

/-! ### Seeds -/

/-- **Law of a tile seed.** -/
theorem sched_seed_law (k : Fin (sched F A_pass signOf s).nT)
    (E : Finset (TileOmega P H ((sched F A_pass signOf s).cfg k))) :
    (fullProductSpace H.L P.q P.hq0 P.hq_lt1 H.m PrivCoord PrivVal P_priv).eventProb
        (Finset.univ.filter fun ω => (sched F A_pass signOf s).seed k ω ∈ E) = (tileP _).eventProb E :=
  (fullEmb (F.S s k)).law E

/-- Law of a tile seed on an event which does not read its coordinates. -/
theorem sched_seed_cyl_law (k : Fin (sched F A_pass signOf s).nT)
    (C : Finset (FullOmega H.L H.m PrivCoord PrivVal))
    (hC : ResetGeom.dependsOnlyOn (Finset.univ \ (fullEmb (F.S s k)).readCoords) C)
    (E : Finset (TileOmega P H ((sched F A_pass signOf s).cfg k))) :
    (fullProductSpace H.L P.q P.hq0 P.hq_lt1 H.m PrivCoord PrivVal P_priv).eventProb
        (C.filter fun ω => (sched F A_pass signOf s).seed k ω ∈ E) =
      (tileP _).eventProb E *
        (fullProductSpace H.L P.q P.hq0 P.hq_lt1 H.m PrivCoord PrivVal P_priv).eventProb C :=
  (fullEmb (F.S s k)).cyl_law C hC E

include F in
/-- A tile seed reads only coordinates attached to the cascade range of the tile. -/
theorem readCoords_sub (k : Fin (I.grid s).nT) : (fullEmb (F.S s k)).readCoords ⊆
    fullSpatialSupport (m := H.m) pSite (I.cfg s k false).U_phys :=
  fullEmb_readCoords_sub (F.S s k) pSite (Finset.Subset.refl _) fun j =>
    (I.cfg s k false).hslots_sub_K0 (F.site s k j)

/-- **Seeds of distinct tiles of one colour read disjoint coordinates** of the full sample. -/
theorem readCoords_disjoint (ht : H.clock s.val ≤ schedTstar I.B) {k k' : Fin (I.grid s).nT}
    (hne : k ≠ k') (hc : I.color s k = I.color s k') :
    Disjoint (fullEmb (F.S s k)).readCoords (fullEmb (F.S s k')).readCoords :=
  (disjoint_fullSpatialSupport pSite (I.U_disjoint ht hne hc false false)).mono
    (readCoords_sub F s k) (readCoords_sub F s k')

/-- **The seeds read true flips.** -/
theorem sched_seed_flips (ω : FullOmega H.L H.m PrivCoord PrivVal)
    (k : Fin (sched F A_pass signOf s).nT) (x : Torus3D H.L) (hs1 : 1 ≤ s.val)
    (h : omegaNextFlip ((sched F A_pass signOf s).cfg k) ((sched F A_pass signOf s).seed k ω) x = true) :
    ∃ i : Fin (H.m - 1), s.val ≤ i.val + 1 ∧ fullOmegaFlips ω (x, i) = true :=
  fullEmb_nextFlip (F.S s k) ω x hs1 h

/-! ### Geometry along the processing order -/

variable (I) in
/-- Tested region of the `j`-th processed tile; `aux j` selects the main or the retry
configuration of that position. -/
def ordTest (aux : ℕ → Bool) (j : ℕ) : Finset (Torus3D H.L) :=
  if h : j < (colourOrder (I.color s)).length then
    (I.cfg s (colourOrder (I.color s))[j] (aux j)).Q_test else ∅

variable (I) in
/-- Cascade range (all possible edits) of the `j`-th processed tile. -/
def ordEdit (aux : ℕ → Bool) (j : ℕ) : Finset (Torus3D H.L) :=
  if h : j < (colourOrder (I.color s)).length then
    (I.cfg s (colourOrder (I.color s))[j] (aux j)).K_0 else ∅

/-- The processing order of the schedule is the list used in `ordTest`, `ordEdit`. -/
lemma sched_order : (sched F A_pass signOf s).order = colourOrder (I.color s) := rfl

variable (I) in
/-- **`RowSweep.overlap`** with `M_ov = 4096`, for any choice of main or retry per position. -/
theorem sched_order_overlap (ht : H.clock s.val ≤ schedTstar I.B) (aux : ℕ → Bool)
    (i : Torus3D H.L) :
    ((Finset.range (colourOrder (I.color s)).length).filter fun j =>
      i ∈ ordTest I s aux j).card ≤ 4096 := by
  rw [← schedNc_eq]
  exact (card_along_le (colourOrder_nodup (I.color s)) (fun k => (I.cfg s k false).Q_test) i).trans
    (I.nbhd_overlap (s := s) ht (Nat.le_add_right _ _) i)

variable (I) in
/-- **`RowSweep.sep`** with `R = ⌈t^-5⌉`, for edits in the cascade range. -/
theorem sched_order_sep (aux : ℕ → Bool) : ∀ j < (colourOrder (I.color s)).length, ∀ i,
    i ∉ ordTest I s aux j → ∀ a ∈ ordEdit I s aux j,
      Nat.ceil ((H.clock s.val) ^ (-5 : ℝ)) ≤ ResetGeom.torusL1Dist H.L i a := by
  intro j hj i hi a ha
  rw [ordTest, dite_eq_left hj] at hi
  rw [ordEdit, dite_eq_left hj] at ha
  exact (I.notMem_Qtest_nat s _ (aux j) hi ha).le.trans (torusLinfDist_le_torusL1Dist H.L i a)

variable (I) in
/-- Tested regions at two different positions of one colour are disjoint. -/
theorem sched_order_disjoint (ht : H.clock s.val ≤ schedTstar I.B) (aux : ℕ → Bool) {j j' : ℕ}
    (hj : j < (colourOrder (I.color s)).length) (hj' : j' < (colourOrder (I.color s)).length)
    (hne : j ≠ j')
    (hc : I.color s (colourOrder (I.color s))[j] = I.color s (colourOrder (I.color s))[j']) :
    Disjoint (ordTest I s aux j) (ordTest I s aux j') := by
  rw [ordTest, ordTest, dite_eq_left hj, dite_eq_left hj']
  exact I.test_disjoint ht
    (fun h => hne ((List.Nodup.getElem_inj_iff (colourOrder_nodup (I.color s))).1 h)) hc _ _

end Schedule

end

end Anderson3D.GapA.Sched
