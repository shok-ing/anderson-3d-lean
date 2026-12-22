import Anderson3D.GapASchedHist
import Anderson3D.GapASchedReadsEq
import Anderson3D.GapLocUnread

/-!
# Part A, concrete schedule 9: the prestate of a tile is constant on the history cylinder

The decisions `sweepDec` are made by the stored layer, so they depend on the sample.

* `ancDec_sameAt`: one layer step takes the same decisions for two samples (from `Unread`).
* `sweep_agree`: if `ω'` agrees with `ω` on what the first trials along `ω` read before position `j`,
  then the exact accumulator before position `j`, the decisions at the earlier positions, the cells at
  `E` and the stored records at `E` are the same for `ω` and `ω'`.
* `sched_prestate_const`, `runHist_const`, `histCyl_const`: for the concrete schedule, on the history
  cylinder; so the cylinders of a fixed position are the atoms of a partition.
-/

namespace Anderson3D.GapA.Sched

open Anderson3D Anderson3D.StageState Anderson3D.OrdinaryTile Anderson3D.Multiscale
open Anderson3D.GapAProb Anderson3D.GapA.Exec Anderson3D.OrdinaryTile.GapACond Anderson3D.GapLoc
open AndersonTools

noncomputable section

/-! ## 1. One layer step -/

/-- **Same decisions for two samples**, if the first sample's step does not see the difference. -/
theorem ancDec_sameAt {Ω X R : Type} {L : LayerStep Ω X R} {u v : ℝ} (hL : StepReads L) {ω ω' : Ω}
    {C C' : X → Finset ℝ} {r r' : ℝ → X → R} (hC : NodeConst C r) (hC' : NodeConst C' r') {E : ℝ}
    (h : ∀ x, SameAt C C' r r' E x) (hU : Unread L u v ω ω' C r E) :
    ancDec L u v ω' C' r' E = ancDec L u v ω C r E := by
  have hr : r E = r' E := funext fun y => (h y).2
  have hin : ∀ c, cellOf ((L.nb c).biUnion C) E = cellOf ((L.nb c).biUnion C') E := fun c => by
    rw [cellOf_biUnion, cellOf_biUnion]; ext e
    exact forall₂_congr fun i _ => by rw [(h i).1]
  have hanc : ∀ c, cellOf (ancCuts L ω C r c) E = cellOf (ancCuts L ω' C' r' c) E := fun c => by
    ext e
    change Replay.sameCell _ E e ↔ Replay.sameCell _ E e
    rw [sameCell_ancCuts hL hC, sameCell_ancCuts hL hC', ← hr, ← hin c]
    exact and_congr (Set.ext_iff.mp (hin c) e) (Set.ext_iff.mp (hU.sub c) e)
  have hrep : ∀ c, ancRep L u v ω' C' r' E c = ancRep L u v ω C r E c := fun c => by
    unfold ancRep; rw [hanc c]
  funext c
  unfold ancDec; rw [hrep c, ← hr, ← hin c, hU.dec c]

/-! ## 2. The sweep -/

section Sweep

variable {P : ScaleParams} {H : HorizonConfig P} {Ω : Type} {s : ℕ} {sch : SweepSchedule P H Ω s}

/-- The decision of the stored sweep is the decision of the layer step. -/
lemma sweepDec_eq (D : SweepLoc sch) (u v : ℝ) (ω : Ω)
    (p0 : (Torus3D H.L → Finset ℝ) × (ℝ → Torus3D H.L → SRec)) (E : ℝ) (k : Fin sch.nT) :
    sweepDec D u v ω p0 E k =
      (ancDec (tileLayer D k) u v ω (sweepPre D u v ω p0 (sch.order.idxOf k)).1
        (sweepPre D u v ω p0 (sch.order.idxOf k)).2 E (D.anc k)).1 := by
  have h : ancDec (tileLayer D k) u v ω (sweepPre D u v ω p0 (sch.order.idxOf k)).1
      (sweepPre D u v ω p0 (sch.order.idxOf k)).2 E (D.anc k) =
      tileRes D k ω ((sweepPre D u v ω p0 (sch.order.idxOf k)).2 E) (sweepRep D u v ω p0 E k) :=
    ite_eq_left (c := D.anc k = D.anc k) rfl
  rw [h]; rfl

/-- The two samples agree on what the first trial of tile `k` from `acc` reads along `ω`. -/
def ReadAgree (sch : SweepSchedule P H Ω s) (ω ω' : Ω) (acc : SweepAccM H.L sch.nT) (k : Fin sch.nT) :
    Prop :=
  ∀ c : TileCoord H.L (sch.cfg k).numSlots (sch.cfg k).U_phys (H.m - s),
    c ∈ (mainEndM sch ω acc k).readCoords → sch.seed k ω c = sch.seed k ω' c

/-- The exact first trial is determined by the coordinates it reads. -/
lemma mainEndM_congr {ω ω' : Ω} (acc : SweepAccM H.L sch.nT) (k : Fin sch.nT)
    (h : ReadAgree sch ω ω' acc k) :
    mainEndM sch ω' acc k = mainEndM sch ω acc k :=
  (iterFree_congr (sch.cfg k) sch.A_pass
    (initTileExecStateM (sch.cfg k) acc.st acc.mass (sch.signOf acc.st)) h _ le_rfl).symm

lemma tileStepM_congr {ω ω' : Ω} (acc : SweepAccM H.L sch.nT) (k : Fin sch.nT)
    (d : TileDecision sch k) (h : ReadAgree sch ω ω' acc k) :
    tileStepM sch ω' acc k d = tileStepM sch ω acc k d := by
  unfold tileStepM
  rw [mainEndM_congr acc k h]

/-- `Unread` for the step of tile `k` from what the exact trial reads. -/
lemma unread_of_agree {D : SweepLoc sch} (hD : SweepLocOK D) (u v : ℝ) {ω ω' : Ω} (k : Fin sch.nT)
    {acc : SweepAccM H.L sch.nT} (C : Torus3D H.L → Finset ℝ) (r : ℝ → Torus3D H.L → SRec) (E : ℝ)
    (hst : StoredEq sch acc (r E)) (h : ReadAgree sch ω ω' acc k) :
    Unread (tileLayer D k) u v ω ω' C r E := by
  refine tileLayer_unread D k u v C r E fun c hc => h c ?_
  rw [readCoords_mainEndM hD k ω hst (ancRep (tileLayer D k) u v ω C r E (D.anc k))]
  exact hc

lemma sweepPre_zero (D : SweepLoc sch) (u v : ℝ) (ω : Ω)
    (p0 : (Torus3D H.L → Finset ℝ) × (ℝ → Torus3D H.L → SRec)) : sweepPre D u v ω p0 0 = p0 := by
  unfold sweepPre; rw [List.take_zero, List.foldl_nil]

/-- One position of the sweep, for a tile `k` at position `j`. -/
lemma sweep_agree_step {D : SweepLoc sch} (hD : SweepLocOK D) (u v : ℝ) {ω ω' : Ω}
    {p0 p0' : (Torus3D H.L → Finset ℝ) × (ℝ → Torus3D H.L → SRec)} {E : ℝ} {j : ℕ} {k : Fin sch.nT}
    (hidx : sch.order.idxOf k = j) {acc : SweepAccM H.L sch.nT}
    (hc : NodeConst (sweepPre D u v ω p0 j).1 (sweepPre D u v ω p0 j).2)
    (hc' : NodeConst (sweepPre D u v ω' p0' j).1 (sweepPre D u v ω' p0' j).2)
    (hS : ∀ x, SameAt (sweepPre D u v ω p0 j).1 (sweepPre D u v ω' p0' j).1 (sweepPre D u v ω p0 j).2
      (sweepPre D u v ω' p0' j).2 E x)
    (hst : StoredEq sch acc ((sweepPre D u v ω p0 j).2 E)) (h : ReadAgree sch ω ω' acc k) :
    sweepDec D u v ω' p0' E k = sweepDec D u v ω p0 E k ∧
    ∀ x, SameAt (stepPair (tileLayer D k) u v ω (sweepPre D u v ω p0 j)).1
      (stepPair (tileLayer D k) u v ω' (sweepPre D u v ω' p0' j)).1
      (stepPair (tileLayer D k) u v ω (sweepPre D u v ω p0 j)).2
      (stepPair (tileLayer D k) u v ω' (sweepPre D u v ω' p0' j)).2 E x := by
  have hU := unread_of_agree hD u v k (sweepPre D u v ω p0 j).1 (sweepPre D u v ω p0 j).2 E hst h
  refine ⟨?_, sameAt_step (tileLayer_reads hD _) hc hc' hS hU⟩
  rw [sweepDec_eq, sweepDec_eq, hidx, ancDec_sameAt (tileLayer_reads hD _) hc hc' hS hU]

/-- **The sweep prefix is determined by what its first trials read**, with the decisions of the stored
layer.  `st0`, `p0` and `p0'` are the entering state at `E` and the entering stored data. -/
theorem sweep_agree (hnd : sch.order.Nodup) {D : SweepLoc sch} (hD : SweepLocOK D) (u v : ℝ) {ω ω' : Ω}
    {p0 p0' : (Torus3D H.L → Finset ℝ) × (ℝ → Torus3D H.L → SRec)}
    (h0 : NodeConst p0.1 p0.2) (h0' : NodeConst p0'.1 p0'.2) {E : ℝ}
    (hini : ∀ x, SameAt p0.1 p0'.1 p0.2 p0'.2 E x) (st0 : GlobalStageState H.L)
    (hst : StoredEq sch (SweepAccM.init sch.nT st0) (p0.2 E)) (j : ℕ) (hj : j ≤ sch.order.length)
    (hag : ∀ i (hi : i < sch.order.length), i < j →
      ReadAgree sch ω ω' (prefixAccM sch ω (sweepDec D u v ω p0 E) st0 i) sch.order[i]) :
    (∀ x, SameAt (sweepPre D u v ω p0 j).1 (sweepPre D u v ω' p0' j).1 (sweepPre D u v ω p0 j).2
      (sweepPre D u v ω' p0' j).2 E x) ∧
    prefixAccM sch ω' (sweepDec D u v ω' p0' E) st0 j =
      prefixAccM sch ω (sweepDec D u v ω p0 E) st0 j ∧
    ∀ i (hi : i < sch.order.length), i < j →
      sweepDec D u v ω' p0' E sch.order[i] = sweepDec D u v ω p0 E sch.order[i] := by
  induction j with
  | zero =>
    refine ⟨?_, ?_, fun i _ hi => absurd hi (Nat.not_lt_zero i)⟩
    · rw [sweepPre_zero, sweepPre_zero]; exact hini
    · rw [prefixAccM_zero, prefixAccM_zero]
  | succ j ih =>
    obtain ⟨hS, hA, hd⟩ := ih (by omega) fun i hi hij => hag i hi (by omega)
    have hidx : sch.order.idxOf sch.order[j] = j := hnd.idxOf_getElem j hj
    have hc := sweepPre_const hD u v ω h0 j (by omega)
    have hc' := sweepPre_const hD u v ω' h0' j (by omega)
    have hR := hag j hj (Nat.lt_succ_self j)
    have hE := storedEq_prefix hnd hD u v ω p0 E st0 hst j (by omega)
    obtain ⟨hdj, hS'⟩ := sweep_agree_step hD u v hidx hc hc' hS hE hR
    refine ⟨fun x => ?_, ?_, fun i hi hij => ?_⟩
    · rw [sweepPre_succ D u v ω p0 j hj, sweepPre_succ D u v ω' p0' j hj]
      exact hS' x
    · rw [prefixAccM_succ sch ω' _ st0 j hj, prefixAccM_succ sch ω _ st0 j hj, hA, hdj]
      exact tileStepM_congr _ _ _ hR
    · rcases Nat.lt_succ_iff_lt_or_eq.1 hij with h | rfl
      · exact hd i hi h
      · exact hdj

end Sweep

/-! ## 3. The concrete schedule -/

section Hist

variable {P : ScaleParams} {H : HorizonConfig P}
  {PrivCoord : Type} [Fintype PrivCoord] [DecidableEq PrivCoord]
  {PrivVal : PrivCoord → Type} [∀ c, Fintype (PrivVal c)] [∀ c, DecidableEq (PrivVal c)]
  {P_priv : Replay.FiniteProductSpace PrivCoord PrivVal}
  {I : SchedInp P H} {pSite : PrivCoord → Torus3D H.L}
  (F : SeedFam P_priv I pSite) (A_pass : ℝ) (signOf : GlobalStageState H.L → Torus3D H.L → Bool)
  (s : Fin H.m)

lemma mem_histCyl {ω ω' : FullOmega H.L H.m PrivCoord PrivVal}
    {Hs : Finset (FullCoord H.L H.m PrivCoord)} : ω' ∈ histCyl ω Hs ↔ ∀ c ∈ Hs, ω' c = ω c := by
  simp only [histCyl, Replay.FiniteProductSpace.cylinder, Finset.mem_filter, Finset.mem_univ, true_and]

lemma histCyl_anti {ω : FullOmega H.L H.m PrivCoord PrivVal}
    {Hs Hs' : Finset (FullCoord H.L H.m PrivCoord)} (h : Hs ⊆ Hs') : histCyl ω Hs' ⊆ histCyl ω Hs :=
  fun _ hω => mem_histCyl.2 fun c hc => mem_histCyl.1 hω c (h hc)

lemma sub_runHist (ω : FullOmega H.L H.m PrivCoord PrivVal)
    (d : ∀ k, TileDecision (sched F A_pass signOf s) k) (st0 : GlobalStageState H.L)
    (E0 : Finset (FullCoord H.L H.m PrivCoord)) (j : ℕ) : E0 ⊆ runHist F A_pass signOf s ω d st0 E0 j :=
  Finset.subset_union_left

/-- The seed of a tile agrees at coordinates lying in the history. -/
lemma seed_agree {ω ω' : FullOmega H.L H.m PrivCoord PrivVal}
    (k : Fin (sched F A_pass signOf s).nT)
    (c : TileCoord H.L ((sched F A_pass signOf s).cfg k).numSlots
      ((sched F A_pass signOf s).cfg k).U_phys (H.m - s.val))
    (h : ω' ((tileEmb F A_pass signOf s k).emb c) = ω ((tileEmb F A_pass signOf s k).emb c)) :
    (sched F A_pass signOf s).seed k ω c = (sched F A_pass signOf s).seed k ω' c := by
  rw [sched_seed_eq]
  change (tileEmb F A_pass signOf s k).dec c _ = (tileEmb F A_pass signOf s k).dec c _
  rw [h]

variable {F A_pass signOf s}

/-- Samples of the history cylinder agree on what the first trials before position `j` read. -/
lemma histCyl_agree {ω ω' : FullOmega H.L H.m PrivCoord PrivVal}
    {d : ∀ k, TileDecision (sched F A_pass signOf s) k} {st0 : GlobalStageState H.L}
    {E0 : Finset (FullCoord H.L H.m PrivCoord)} {j : ℕ}
    (hω : ω' ∈ histCyl ω (runHist F A_pass signOf s ω d st0 E0 j)) :
    ∀ i (hi : i < (sched F A_pass signOf s).order.length), i < j →
      ReadAgree (sched F A_pass signOf s) ω ω' (prefixAccM (sched F A_pass signOf s) ω d st0 i)
        (sched F A_pass signOf s).order[i] := by
  intro i hi hij c hc
  refine seed_agree F A_pass signOf s _ c (mem_histCyl.1 hω _ (Finset.mem_union_right _ ?_))
  refine Finset.mem_biUnion.2 ⟨i, Finset.mem_range.2 hij, ?_⟩
  rw [dite_eq_left hi]
  exact Finset.mem_image_of_mem _ hc

/-- Two samples enter the sweep with the same state at `E` and the same stored data at `E`. -/
structure SameEntry (st st' : GlobalStageState H.L)
    (p p' : (Torus3D H.L → Finset ℝ) × (ℝ → Torus3D H.L → SRec)) (E : ℝ) : Prop where
  st : st' = st
  loc : ∀ x, SameAt p.1 p'.1 p.2 p'.2 E x

variable {D : SweepLoc (sched F A_pass signOf s)} (hD : SweepLocOK D) (u v : ℝ)
  {ω ω' : FullOmega H.L H.m PrivCoord PrivVal}
  {p0 p0' : (Torus3D H.L → Finset ℝ) × (ℝ → Torus3D H.L → SRec)}
  (h0 : NodeConst p0.1 p0.2) (h0' : NodeConst p0'.1 p0'.2) {E : ℝ}
  {st0 st0' : GlobalStageState H.L} (hini : SameEntry st0 st0' p0 p0' E)
  (hst : StoredEq (sched F A_pass signOf s) (SweepAccM.init _ st0) (p0.2 E))
  {E0 : Finset (FullCoord H.L H.m PrivCoord)} {j : ℕ}
  (hj : j ≤ (sched F A_pass signOf s).order.length)
  (hω : ω' ∈ histCyl ω (runHist F A_pass signOf s ω (sweepDec D u v ω p0 E) st0 E0 j))

include hD h0 h0' hini hst hω

include hj in
/-- **The state before the tile at position `j` and the earlier decisions are constant on the history
cylinder**, and so are the cells and records of the stored layer at `E`. -/
theorem sched_prestate_const :
    (∀ x, SameAt (sweepPre D u v ω p0 j).1 (sweepPre D u v ω' p0' j).1 (sweepPre D u v ω p0 j).2
      (sweepPre D u v ω' p0' j).2 E x) ∧
    prefixAccM (sched F A_pass signOf s) ω' (sweepDec D u v ω' p0' E) st0' j =
      prefixAccM (sched F A_pass signOf s) ω (sweepDec D u v ω p0 E) st0 j ∧
    ∀ i (hi : i < (sched F A_pass signOf s).order.length), i < j →
      sweepDec D u v ω' p0' E (sched F A_pass signOf s).order[i] =
        sweepDec D u v ω p0 E (sched F A_pass signOf s).order[i] := by
  rw [hini.st]
  exact sweep_agree (sched_valid F A_pass signOf s).order_nodup hD u v h0 h0' hini.loc st0 hst j hj
    (histCyl_agree hω)

/-- **The history is constant on its cylinder.** -/
theorem runHist_const :
    runHist F A_pass signOf s ω' (sweepDec D u v ω' p0' E) st0' E0 j =
      runHist F A_pass signOf s ω (sweepDec D u v ω p0 E) st0 E0 j := by
  unfold runHist
  refine congrArg (E0 ∪ ·) (Finset.biUnion_congr rfl fun i hij => ?_)
  have hij := Finset.mem_range.1 hij
  by_cases hi : i < (sched F A_pass signOf s).order.length
  swap
  · rw [dite_eq_right hi, dite_eq_right hi]
  rw [dite_eq_left hi, dite_eq_left hi]
  have hsub : ω' ∈ histCyl ω (runHist F A_pass signOf s ω (sweepDec D u v ω p0 E) st0 E0 i) := by
    refine histCyl_anti ?_ hω
    exact Finset.union_subset_union_right (Finset.biUnion_subset_biUnion_of_subset_left _
      (Finset.range_subset_range.2 hij.le))
  rw [(sched_prestate_const hD u v h0 h0' hini hst hi.le hsub).2.1,
    mainEndM_congr _ _ (histCyl_agree hω i hi hij)]

/-- **The history cylinders of a position are the atoms of a partition**: a member of a cylinder has
the same cylinder. -/
theorem histCyl_const :
    histCyl ω' (runHist F A_pass signOf s ω' (sweepDec D u v ω' p0' E) st0' E0 j) =
      histCyl ω (runHist F A_pass signOf s ω (sweepDec D u v ω p0 E) st0 E0 j) := by
  rw [runHist_const hD u v h0 h0' hini hst hω]
  ext η
  rw [mem_histCyl, mem_histCyl]
  exact forall₂_congr fun c hc => by rw [mem_histCyl.1 hω c hc]

end Hist

end

end Anderson3D.GapA.Sched
