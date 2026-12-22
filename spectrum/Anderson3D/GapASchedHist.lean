import Anderson3D.GapASchedSweep
import Anderson3D.GapAExec2
import Anderson3D.GapAExec2Tile
import Anderson3D.GapACondBridge
import Anderson3D.GapAExec2Hist

/-!
# Part A, concrete schedule 6: what a tile shares with the history of the sweep

The conditional tile law (`GapACond.tile_fail_piece_prob_le`) needs, for the history before a tile:
the tile coordinates `R0` already read, their values `v`, `HistOK`, and that the history cylinder
fixes `R0` to `v` and reads no other coordinate of the tile.

* `physCoord`, `fullEmb_phys`, `sched_seed_phys`: two tiles sharing a physical coordinate read the same
  coordinate of the full sample, with the same value.
* `slot_not_shared`: slot coordinates are never shared.
* `runHist`: coordinates of the full sample read by the first trials before position `j`, together with
  the reads `E0` of earlier stages; `histR0`: the tile coordinates among them; `histCyl`: the cylinder.
* `hist_fix`, `hist_fresh`: hypotheses `hfix`, `hfresh`.
* `histOK_run`: `HistOK` on the actual run, from `EntryReadsOK` at the start of the sweep (reads of
  earlier stages) and the absence of spatial alarms in accepted first trials.
* `sched_fail_piece_le`: the conditional tile law applied to the schedule.
-/

namespace Anderson3D.GapA.Sched

open Anderson3D Anderson3D.StageState Anderson3D.OrdinaryTile Anderson3D.Multiscale
open Anderson3D.GapAProb Anderson3D.GapA.Exec Anderson3D.OrdinaryTile.GapACond
open AndersonTools

noncomputable section

variable {P : ScaleParams} {H : HorizonConfig P}

/-! ## 1. Shared coordinates -/

section Shared

variable {PrivCoord : Type} [Fintype PrivCoord] [DecidableEq PrivCoord]
  {PrivVal : PrivCoord → Type} [∀ c, Fintype (PrivVal c)] [∀ c, DecidableEq (PrivVal c)]
  {P_priv : Replay.FiniteProductSpace PrivCoord PrivVal}

/-- Full coordinate of the `r`-th unread flip of site `x` at stage `s`; it does not depend on the tile. -/
def physCoord (H : HorizonConfig P) (PrivCoord : Type) :
    (s : ℕ) → Torus3D H.L → Fin (H.m - s) → FullCoord H.L H.m PrivCoord
  | 0, x, ⟨0, _⟩ => .inl x
  | 0, x, ⟨r + 1, hr⟩ => .inr (.inl (x, ⟨r, TileSeedEmbedding.flipIdx0_lt hr⟩))
  | s + 1, x, r => .inr (.inl (x, ⟨s + 1 - 1 + r.val, TileSeedEmbedding.flipIdx_lt (Nat.succ_pos s) r⟩))

lemma fullEmb_phys {s l : ℕ} {T : TileConfig P H s l}
    (S : TileSeedEmbedding P H PrivCoord PrivVal P_priv T) (x : {x // x ∈ T.U_phys})
    (r : Fin (H.m - s)) : (fullEmb S).emb (.phys x r) = physCoord H PrivCoord s x.1 r := by
  cases s with
  | zero => rcases r with ⟨_ | r, hr⟩ <;> rfl
  | succ s => rfl

lemma fullEmb_slot {s l : ℕ} {T : TileConfig P H s l}
    (S : TileSeedEmbedding P H PrivCoord PrivVal P_priv T) (k : Fin T.numSlots) :
    (fullEmb S).emb (.slot k) = .inr (.inr (S.slotCoord k)) := by
  cases s <;> rfl

omit [Fintype PrivCoord] [DecidableEq PrivCoord] in
lemma physCoord_ne_priv (s : ℕ) (x : Torus3D H.L) (r : Fin (H.m - s)) (c : PrivCoord) :
    physCoord H PrivCoord s x r ≠ .inr (.inr c) := by
  cases s with
  | zero => rcases r with ⟨_ | r, hr⟩ <;> exact fun h => by simp [physCoord] at h
  | succ s => exact fun h => by simp [physCoord] at h

omit [Fintype PrivCoord] [DecidableEq PrivCoord] in
lemma physCoord_inj (s : ℕ) {x x' : Torus3D H.L} {r r' : Fin (H.m - s)}
    (h : physCoord H PrivCoord s x r = physCoord H PrivCoord s x' r') : x = x' ∧ r = r' := by
  cases s with
  | zero =>
    rcases r with ⟨_ | r, hr⟩ <;> rcases r' with ⟨_ | r', hr'⟩ <;> simp [physCoord] at h
    · exact ⟨h, rfl⟩
    · exact ⟨h.1, Fin.ext (by simp only; omega)⟩
  | succ s =>
    simp only [physCoord, Sum.inr.injEq, Sum.inl.injEq, Prod.mk.injEq, Fin.mk.injEq] at h
    exact ⟨h.1, Fin.ext (by omega)⟩

/-- **Two tiles read the same value at a shared physical coordinate.** -/
lemma fullEmb_pull_phys {s l l' : ℕ} {T : TileConfig P H s l} {T' : TileConfig P H s l'}
    (S : TileSeedEmbedding P H PrivCoord PrivVal P_priv T)
    (S' : TileSeedEmbedding P H PrivCoord PrivVal P_priv T')
    (ω : FullOmega H.L H.m PrivCoord PrivVal) {x : Torus3D H.L} (hx : x ∈ T.U_phys)
    (hx' : x ∈ T'.U_phys) (r : Fin (H.m - s)) :
    (fullEmb S).pull ω (.phys ⟨x, hx⟩ r) = (fullEmb S').pull ω (.phys ⟨x, hx'⟩ r) := by
  cases s with
  | zero => rcases r with ⟨_ | r, hr⟩ <;> rfl
  | succ s => rfl

end Shared

/-! ## 2. The history before a tile -/

section Hist

variable {PrivCoord : Type} [Fintype PrivCoord] [DecidableEq PrivCoord]
  {PrivVal : PrivCoord → Type} [∀ c, Fintype (PrivVal c)] [∀ c, DecidableEq (PrivVal c)]
  {P_priv : Replay.FiniteProductSpace PrivCoord PrivVal}
  {I : SchedInp P H} {pSite : PrivCoord → Torus3D H.L}
  (F : SeedFam P_priv I pSite) (A_pass : ℝ) (signOf : GlobalStageState H.L → Torus3D H.L → Bool)
  (s : Fin H.m) (ω : FullOmega H.L H.m PrivCoord PrivVal)
  (d : ∀ k, TileDecision (sched F A_pass signOf s) k) (st0 : GlobalStageState H.L)

/-- The embedding of tile `k` of the schedule. -/
def tileEmb (k : Fin (sched F A_pass signOf s).nT) :
    TileFullEmbedding P H PrivCoord PrivVal P_priv ((sched F A_pass signOf s).cfg k) :=
  fullEmb (F.S s k)

lemma sched_seed_eq (k : Fin (sched F A_pass signOf s).nT) :
    (sched F A_pass signOf s).seed k = (tileEmb F A_pass signOf s k).pull := rfl

/-- **Slot coordinates of a tile are read by no other tile.** -/
theorem slot_not_shared {k k' : Fin (sched F A_pass signOf s).nT} (hne : k ≠ k')
    (j : Fin ((sched F A_pass signOf s).cfg k).numSlots)
    (c : TileCoord H.L ((sched F A_pass signOf s).cfg k').numSlots
      ((sched F A_pass signOf s).cfg k').U_phys (H.m - s.val)) :
    (tileEmb F A_pass signOf s k').emb c ≠ (tileEmb F A_pass signOf s k).emb (.slot j) := by
  intro h
  have h0 := fullEmb_slot (F.S s k) j
  cases c with
  | slot j' =>
    have h1 := (fullEmb_slot (F.S s k') j').symm.trans (h.trans h0)
    simp only [Sum.inr.injEq] at h1
    exact hne (eq_of_heq (F.inj s k' j' s k j h1).2).symm
  | phys x r =>
    exact physCoord_ne_priv s.val x.1 r _ ((fullEmb_phys (F.S s k') x r).symm.trans (h.trans h0))

/-- **A shared next flip which did not reverse the earlier tile `k'` late is `false`** for tile `k`. -/
theorem shared_flip_false {k k' : Fin (sched F A_pass signOf s).nT} {x : Torus3D H.L}
    (hx : x ∈ ((sched F A_pass signOf s).cfg k).U_phys)
    (hx' : x ∈ ((sched F A_pass signOf s).cfg k').U_phys) (r : Fin (H.m - s.val)) (h0 : r.val = 0)
    (hl : ((sched F A_pass signOf s).cfg k).isLate = true) (hs1 : 1 ≤ s.val)
    (hnr : ¬ LateRev ((sched F A_pass signOf s).cfg k') ((sched F A_pass signOf s).seed k' ω) x) :
    (sched F A_pass signOf s).seed k ω (.phys ⟨x, hx⟩ r) = false := by
  have hr0 : r = ⟨0, Nat.sub_pos_of_lt s.isLt⟩ := Fin.ext h0
  have h1 : (sched F A_pass signOf s).seed k ω (.phys ⟨x, hx⟩ r) =
      (sched F A_pass signOf s).seed k' ω (.phys ⟨x, hx'⟩ r) :=
    fullEmb_pull_phys (F.S s k) (F.S s k') ω hx hx' r
  rw [h1]
  by_contra hf
  refine hnr ⟨hl, hs1, ?_⟩
  rw [nextFlip_of_mem hx', ← hr0]
  exact Bool.eq_true_of_not_eq_false hf

/-- Full coordinates read before position `j`: the reads `E0` of earlier stages and the reads of the
first trials (accepted or rejected) at the positions `i < j`. -/
def runHist (E0 : Finset (FullCoord H.L H.m PrivCoord)) (j : ℕ) :
    Finset (FullCoord H.L H.m PrivCoord) :=
  E0 ∪ (Finset.range j).biUnion fun i =>
    if h : i < (sched F A_pass signOf s).order.length then
      (mainEndM (sched F A_pass signOf s) ω (prefixAccM (sched F A_pass signOf s) ω d st0 i)
        (sched F A_pass signOf s).order[i]).readCoords.image
          (tileEmb F A_pass signOf s (sched F A_pass signOf s).order[i]).emb
    else ∅

/-- Coordinates of tile `k` lying in a set of full coordinates. -/
def histR0 (Hs : Finset (FullCoord H.L H.m PrivCoord)) (k : Fin (sched F A_pass signOf s).nT) :
    Finset (TileCoord H.L ((sched F A_pass signOf s).cfg k).numSlots
      ((sched F A_pass signOf s).cfg k).U_phys (H.m - s.val)) :=
  Finset.univ.filter fun c => (tileEmb F A_pass signOf s k).emb c ∈ Hs

/-- Samples agreeing with `ω` on `Hs`. -/
def histCyl (Hs : Finset (FullCoord H.L H.m PrivCoord)) :
    Finset (FullOmega H.L H.m PrivCoord PrivVal) :=
  Replay.FiniteProductSpace.cylinder Hs ω

/-- **Hypothesis `hfix`.** -/
theorem hist_fix (Hs : Finset (FullCoord H.L H.m PrivCoord)) (k : Fin (sched F A_pass signOf s).nT) :
    ∀ ω' ∈ histCyl ω Hs, ∀ c ∈ histR0 F A_pass signOf s Hs k,
      (tileEmb F A_pass signOf s k).pull ω' c = (sched F A_pass signOf s).seed k ω c := by
  intro ω' hω' c hc
  simp only [histCyl, Replay.FiniteProductSpace.cylinder, Finset.mem_filter, Finset.mem_univ,
    true_and] at hω'
  have h1 : ω' ((tileEmb F A_pass signOf s k).emb c) = ω ((tileEmb F A_pass signOf s k).emb c) :=
    hω' _ (Finset.mem_filter.1 hc).2
  rw [sched_seed_eq]
  change (tileEmb F A_pass signOf s k).dec c _ = (tileEmb F A_pass signOf s k).dec c _
  rw [h1]

/-- **Hypothesis `hfresh`.** -/
theorem hist_fresh (Hs : Finset (FullCoord H.L H.m PrivCoord))
    (k : Fin (sched F A_pass signOf s).nT) :
    ResetGeom.dependsOnlyOn (Finset.univ \
      (tileEmb F A_pass signOf s k).freshReadCoords (histR0 F A_pass signOf s Hs k))
      (histCyl ω Hs) := by
  intro ω₁ ω₂ h
  have h' : ∀ c ∈ Hs, ω₁ c = ω₂ c := fun c hc => h c (Finset.mem_sdiff.2 ⟨Finset.mem_univ _, by
    intro hf
    obtain ⟨c', _, rfl⟩ := Finset.mem_image.1 hf
    exact c'.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, hc⟩)⟩)
  simp only [histCyl, Replay.FiniteProductSpace.cylinder, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun h1 c hc => (h' c hc).symm.trans (h1 c hc), fun h1 c hc => (h' c hc).trans (h1 c hc)⟩

/-- **Input: reads of earlier stages.** No slot draw of the stage was read; a flip of the stage
that was read belongs to a site which is terminal or pending when tile position `j` starts. -/
structure EntryReadsOK (E0 : Finset (FullCoord H.L H.m PrivCoord)) (st : GlobalStageState H.L) :
    Prop where
  slot : ∀ k j, (Sum.inr (Sum.inr ((F.S s k).slotCoord j)) : FullCoord H.L H.m PrivCoord) ∉ E0
  phys : ∀ x r, physCoord H PrivCoord s.val x r ∈ E0 → x ∉ st.activeSet \ st.pendingSet

variable {F A_pass signOf s} in
/-- The entry condition is only needed at the start of the sweep. -/
theorem EntryReadsOK.at_prefix {E0 : Finset (FullCoord H.L H.m PrivCoord)} (h : EntryReadsOK F s E0 st0)
    {j : ℕ} (hj : j ≤ (sched F A_pass signOf s).order.length) :
    EntryReadsOK F s E0 (prefixAccM (sched F A_pass signOf s) ω d st0 j).st :=
  ⟨h.slot, fun x r hx => (inel_iff _ _).1 (inel_prefixAccM (sched F A_pass signOf s) ω d st0
    (Nat.zero_le j) hj ((inel_iff st0 x).2 (h.phys x r hx)))⟩

/-- **Execution of the sweep prefix** (`sweep_reads`). A flip read by a first trial before position `j`
belongs to a site which is terminal or pending when position `j` starts, or is the next flip of a
slot of the earlier tile which was not reversed late. -/
def PrefixReadsOK {Ω : Type} {s : ℕ} (sch : SweepSchedule P H Ω s) (ω : Ω)
    (d : ∀ k, TileDecision sch k) (st0 : GlobalStageState H.L) (j : ℕ) : Prop :=
  ∀ i (hi : i < sch.order.length), i < j →
    ∀ (x : {x // x ∈ (sch.cfg sch.order[i]).U_phys}) (r : Fin (H.m - s)),
      TileCoord.phys x r ∈ (mainEndM sch ω (prefixAccM sch ω d st0 i) sch.order[i]).readCoords →
      x.1 ∉ (prefixAccM sch ω d st0 j).st.activeSet \ (prefixAccM sch ω d st0 j).st.pendingSet ∨
      (r.val = 0 ∧ x.1 ∈ (sch.cfg sch.order[i]).Q_tile ∧
        ¬ LateRev (sch.cfg sch.order[i]) (sch.seed sch.order[i] ω) x.1)

/-- **`HistOK` for the tile at position `j`** of the concrete schedule. -/
theorem histOK_sched (E0 : Finset (FullCoord H.L H.m PrivCoord)) (j : ℕ)
    (hj : j < (sched F A_pass signOf s).order.length)
    (hE : EntryReadsOK F s E0 (prefixAccM (sched F A_pass signOf s) ω d st0 j).st)
    (hR : PrefixReadsOK (sched F A_pass signOf s) ω d st0 j) :
    HistOK ((sched F A_pass signOf s).cfg (sched F A_pass signOf s).order[j])
      (prefixAccM (sched F A_pass signOf s) ω d st0 j).st
      (histR0 F A_pass signOf s (runHist F A_pass signOf s ω d st0 E0 j)
        (sched F A_pass signOf s).order[j])
      ((sched F A_pass signOf s).seed (sched F A_pass signOf s).order[j] ω) := by
  have hV := sched_valid F A_pass signOf s
  have hne : ∀ i (hi : i < (sched F A_pass signOf s).order.length), i < j →
      (sched F A_pass signOf s).order[j] ≠ (sched F A_pass signOf s).order[i] := fun i hi hij h =>
    absurd ((hV.order_nodup.getElem_inj_iff (hi := hj) (hj := hi)).1 h) (by omega)
  constructor
  · intro k hk
    rcases Finset.mem_union.1 (Finset.mem_filter.1 hk).2 with h | h
    · exact hE.slot _ k ((fullEmb_slot (F.S s (sched F A_pass signOf s).order[j]) k) ▸ h)
    · obtain ⟨i, hij, h⟩ := Finset.mem_biUnion.1 h
      split_ifs at h with hi
      · obtain ⟨c, _, hc⟩ := Finset.mem_image.1 h
        exact slot_not_shared F A_pass signOf s (hne i hi (Finset.mem_range.1 hij)) k c hc
      · exact absurd h (Finset.notMem_empty _)
  · intro x r hxr
    have hem := fullEmb_phys (F.S s (sched F A_pass signOf s).order[j]) x r
    rcases Finset.mem_union.1 (Finset.mem_filter.1 hxr).2 with h | h
    · exact Or.inl (hE.phys x.1 r (hem ▸ h))
    · obtain ⟨i, hij, h⟩ := Finset.mem_biUnion.1 h
      have hij := Finset.mem_range.1 hij
      split_ifs at h with hi
      swap
      · exact absurd h (Finset.notMem_empty _)
      obtain ⟨c, hcr, hc⟩ := Finset.mem_image.1 h
      cases c with
      | slot k =>
        exact absurd ((fullEmb_slot (F.S s (sched F A_pass signOf s).order[i]) k).symm.trans
          (hc.trans hem)).symm (physCoord_ne_priv _ _ _ _)
      | phys y r' =>
        obtain ⟨hyx, rfl⟩ := physCoord_inj s.val
          ((fullEmb_phys (F.S s (sched F A_pass signOf s).order[i]) y r').symm.trans (hc.trans hem))
        obtain ⟨y, hy⟩ := y
        obtain ⟨x, hx⟩ := x
        dsimp only at hyx
        subst hyx
        refine (hR i hi hij ⟨y, hy⟩ r' hcr).imp_right fun ⟨h0, hslot, hnr⟩ => ?_
        refine ⟨fun hQ => Finset.disjoint_left.1 (hV.slots_disj _ _ (hne i hi hij)) hQ hslot,
          fun hl hs1 => ⟨h0, ?_⟩⟩
        exact shared_flip_false F A_pass signOf s ω hx hy r' h0 hl hs1 hnr

/-- **`HistOK` on the actual run**: inputs are the entry condition at the start of the sweep and that
accepted first trials raised no spatial alarm. -/
theorem histOK_run (E0 : Finset (FullCoord H.L H.m PrivCoord)) (hE : EntryReadsOK F s E0 st0)
    (hal : ∀ j (hj : j < (sched F A_pass signOf s).order.length),
      (d (sched F A_pass signOf s).order[j]).accept = true →
      (mainEndM (sched F A_pass signOf s) ω (prefixAccM (sched F A_pass signOf s) ω d st0 j)
        (sched F A_pass signOf s).order[j]).spatialAlarm = false)
    (j : ℕ) (hj : j < (sched F A_pass signOf s).order.length) :
    HistOK ((sched F A_pass signOf s).cfg (sched F A_pass signOf s).order[j])
      (prefixAccM (sched F A_pass signOf s) ω d st0 j).st
      (histR0 F A_pass signOf s (runHist F A_pass signOf s ω d st0 E0 j)
        (sched F A_pass signOf s).order[j])
      ((sched F A_pass signOf s).seed (sched F A_pass signOf s).order[j] ω) :=
  histOK_sched F A_pass signOf s ω d st0 E0 j hj (hE.at_prefix ω d st0 hj.le)
    fun i hi hij x r hr => sweep_reads (sched F A_pass signOf s) ω d st0
      (fun k => I.K0_sub_test s k false) hal hj.le i hi hij x r hr

/-- **The conditional tile law applied to the schedule**: a bound `b` for the numerical failure of the
tile under its fed law gives the conditional bound given the history cylinder of the run. -/
theorem sched_fail_piece_le (E0 : Finset (FullCoord H.L H.m PrivCoord)) (j : ℕ)
    (hj : j < (sched F A_pass signOf s).order.length)
    (hE : EntryReadsOK F s E0 st0)
    (hal : ∀ j (hj : j < (sched F A_pass signOf s).order.length),
      (d (sched F A_pass signOf s).order[j]).accept = true →
      (mainEndM (sched F A_pass signOf s) ω (prefixAccM (sched F A_pass signOf s) ω d st0 j)
        (sched F A_pass signOf s).order[j]).spatialAlarm = false)
    (initSign : Torus3D H.L → Bool) {b : ℝ}
    (hpos : 0 < (Anderson3D.OrdinaryTile.tileP _).eventProb (Replay.FiniteProductSpace.cylinder
      (histR0 F A_pass signOf s (runHist F A_pass signOf s ω d st0 E0 j)
        (sched F A_pass signOf s).order[j])
      ((sched F A_pass signOf s).seed (sched F A_pass signOf s).order[j] ω)))
    (hb : (@tileP (histFeed ((sched F A_pass signOf s).cfg (sched F A_pass signOf s).order[j])
          (prefixAccM (sched F A_pass signOf s) ω d st0 j).st
          (histR0 F A_pass signOf s (runHist F A_pass signOf s ω d st0 E0 j)
            (sched F A_pass signOf s).order[j])
          (prefixAccM (sched F A_pass signOf s) ω d st0 j).mass) P H _ _
          ((sched F A_pass signOf s).cfg (sched F A_pass signOf s).order[j])).eventProb
        (@tileNumFailEvent (histFeed ((sched F A_pass signOf s).cfg (sched F A_pass signOf s).order[j])
          (prefixAccM (sched F A_pass signOf s) ω d st0 j).st
          (histR0 F A_pass signOf s (runHist F A_pass signOf s ω d st0 E0 j)
            (sched F A_pass signOf s).order[j])
          (prefixAccM (sched F A_pass signOf s) ω d st0 j).mass) P H _ _
          ((sched F A_pass signOf s).cfg (sched F A_pass signOf s).order[j])
          (prefixAccM (sched F A_pass signOf s) ω d st0 j).st initSign A_pass) ≤ b) :
    (fullProductSpace H.L P.q P.hq0 P.hq_lt1 H.m PrivCoord PrivVal P_priv).eventProb
        ((histCyl ω (runHist F A_pass signOf s ω d st0 E0 j)).filter fun ω' =>
          (sched F A_pass signOf s).seed (sched F A_pass signOf s).order[j] ω' ∈
            tileNumFailEventM ((sched F A_pass signOf s).cfg (sched F A_pass signOf s).order[j])
              (prefixAccM (sched F A_pass signOf s) ω d st0 j).st
              (prefixAccM (sched F A_pass signOf s) ω d st0 j).mass initSign A_pass) ≤
      b * (fullProductSpace H.L P.q P.hq0 P.hq_lt1 H.m PrivCoord PrivVal P_priv).eventProb
        (histCyl ω (runHist F A_pass signOf s ω d st0 E0 j)) :=
  tile_fail_piece_prob_le (tileEmb F A_pass signOf s (sched F A_pass signOf s).order[j]) _ _ _
    (hist_fix F A_pass signOf s ω _ _) (hist_fresh F A_pass signOf s ω _ _) _ _ initSign A_pass hpos
    (tileNumFail_inter_cylinder_le _ _ _ _ (histOK_run F A_pass signOf s ω d st0 E0 hE hal j hj)
      _ initSign A_pass hb)

end Hist

end

end Anderson3D.GapA.Sched
