import Anderson3D.GapAExec2StoredRun
import Anderson3D.GapCGlueNum

/-!
# Part A: the replay cuts of the stored run

`dagCutsOf D`: the node cuts of the stored run on the replay graph: after every colour of the sweep, after
the first reset, at the clearing anchors and after the commit.  The anchors which write at a site lie in
a ball of the full step radius, so the second reset is not taken at the node `secondReset` but together
with the first colour of the next stage, which has room.

* `sweep_colour_count`: **one colour multiplies the number of cells by at most `M + 1`**: the box of a
  tile does not meet the tested regions of the other tiles of its colour, so every tile of the colour
  reads the cuts from before the colour.
* `dagCuts_step`: the recurrence `hdag_step` of `SweepDagData` from the numbers of cuts added per anchor
  (`CutBd`) and the ranges of the layers (`DagGeom`).
* `runTileCuts_sub_dag`: the cuts of the anchor of a tile are among the cuts of the predecessors of the
  first reset.
-/

namespace Anderson3D.GapA.Exec

open scoped BigOperators
open Anderson3D Anderson3D.StageState Anderson3D.OrdinaryTile Anderson3D.SweepReset
open Anderson3D.Multiscale Anderson3D.GapLoc Anderson3D.GapCGlue Anderson3D.GapA.Sched
open AndersonTools

noncomputable section

variable {P : ScaleParams} {H : HorizonConfig P}

/-! ## 1. Cut count of one anchor -/

lemma cellCount_ancCuts_le {Ω X R : Type} [DecidableEq X] (L : LayerStep Ω X R) (ω : Ω)
    (C : X → Finset ℝ) (r : ℝ → X → R) (c : X) {M : ℕ} (hM : ∀ r K, (L.sub c ω r K).card ≤ M)
    {J : Finset ℝ} (hJ : ∀ y ∈ L.nb c, C y ⊆ J) :
    Replay.cellCount (ancCuts L ω C r c) ≤ (M + 1) * Replay.cellCount J := by
  classical
  set I := (L.nb c).biUnion C with hI
  have hIJ : I.card ≤ J.card := Finset.card_le_card (Finset.biUnion_subset.mpr hJ)
  have h1 : ((cutReps I).biUnion fun e => (L.sub c ω (r e) (cellOf I e)).filter
      (Replay.sameCell I e)).card ≤ (I.card + 1) * M := by
    refine (Finset.card_biUnion_le_card_mul _ _ M fun e _ => ?_).trans
      (Nat.mul_le_mul_right _ (cutReps_card_le I))
    exact (Finset.card_filter_le _ _).trans (hM (r e) _)
  have h2 : (ancCuts L ω C r c).card ≤ I.card + (I.card + 1) * M :=
    (Finset.card_union_le _ _).trans (Nat.add_le_add_left h1 _)
  unfold Replay.cellCount
  calc (ancCuts L ω C r c).card + 1 ≤ I.card + (I.card + 1) * M + 1 := Nat.succ_le_succ h2
    _ = (M + 1) * (I.card + 1) := by ring
    _ ≤ (M + 1) * (J.card + 1) := Nat.mul_le_mul_left _ (Nat.succ_le_succ hIJ)

/-- Cells of the common refinement of the cuts of at most `N` anchors. -/
lemma cellCount_biUnion_ancCuts_le {Ω X R : Type} [DecidableEq X] (L : LayerStep Ω X R) (ω : Ω)
    (C : X → Finset ℝ) (r : ℝ → X → R) (Y : Finset X) {M N : ℕ} (hN : Y.card ≤ N)
    (hM : ∀ c r K, (L.sub c ω r K).card ≤ M) {J : Finset ℝ} (hJ : ∀ c ∈ Y, ∀ y ∈ L.nb c, C y ⊆ J) :
    Replay.cellCount (Y.biUnion (ancCuts L ω C r)) ≤ (N * (M + 1) + 1) * Replay.cellCount J := by
  have h1 : (Y.biUnion (ancCuts L ω C r)).card ≤ N * ((M + 1) * (J.card + 1)) := by
    refine (Finset.card_biUnion_le_card_mul _ _ ((M + 1) * (J.card + 1)) fun c hc => ?_).trans
      (Nat.mul_le_mul_right _ hN)
    exact (Nat.le_succ _).trans (cellCount_ancCuts_le L ω C r c (hM c) (hJ c hc))
  unfold Replay.cellCount
  calc (Y.biUnion (ancCuts L ω C r)).card + 1 ≤ N * ((M + 1) * (J.card + 1)) + (J.card + 1) := by omega
    _ = (N * (M + 1) + 1) * (J.card + 1) := by ring

/-! ## 2. One colour -/

section Colour

variable {Ω : Type} {s : ℕ} {sc : SweepSchedule P H Ω s} {D : SweepLoc sc}

/-- Position of the first tile whose colour is at least `n`. -/
def colPos (sc : SweepSchedule P H Ω s) (n : ℕ) : ℕ :=
  sc.order.findIdx fun k => decide (n ≤ (sc.color k).val)

lemma colPos_le (n : ℕ) : colPos sc n ≤ sc.order.length := List.findIdx_le_length

lemma color_lt_of_lt {n i : ℕ} (h : i < colPos sc n) :
    (sc.color (sc.order[i]'(h.trans_le (colPos_le n)))).val < n := by
  have h1 := List.not_of_lt_findIdx h
  simpa using h1

lemma le_color_of_le (hs : sc.order.Pairwise fun k k' => sc.color k ≤ sc.color k') {n i : ℕ}
    (hi : i < sc.order.length) (h : colPos sc n ≤ i) : n ≤ (sc.color sc.order[i]).val := by
  have h0 : colPos sc n < sc.order.length := h.trans_lt hi
  have h1 : n ≤ (sc.color (sc.order[colPos sc n]'h0)).val := by
    have h1 := List.findIdx_getElem (w := h0)
    exact of_decide_eq_true h1
  rcases h.eq_or_lt with h2 | h2
  · simpa only [← h2] using h1
  · exact h1.trans (List.pairwise_iff_getElem.1 hs _ i h0 hi h2)

lemma colPos_zero : colPos sc 0 = 0 := by
  by_contra h
  exact absurd (color_lt_of_lt (Nat.pos_of_ne_zero h)) (Nat.not_lt_zero _)

lemma colPos_top : colPos sc P.Nc = sc.order.length := by
  refine le_antisymm (colPos_le _) (not_lt.1 fun h => ?_)
  have h1 : P.Nc ≤ (sc.color (sc.order[colPos sc P.Nc]'h)).val := by
    have h1 := List.findIdx_getElem (w := h)
    exact of_decide_eq_true h1
  exact absurd (sc.color _).isLt (not_lt.2 h1)

/-- A tile does not change the cuts outside its tested region. -/
lemma tileLayer_cuts_off {k : Fin sc.nT} (hanc : D.anc k ∈ (sc.cfg k).Q_test) (ω : Ω) (C : Torus3D H.L → Finset ℝ)
    (r : ℝ → Torus3D H.L → SRec) {x : Torus3D H.L} (hx : x ∉ (sc.cfg k).Q_test) :
    stepCuts (tileLayer D k) ω C r x = C x := by
  classical
  have hne : x ≠ D.anc k := fun h => hx (h ▸ hanc)
  have h1 : (tileLayer D k).nb' x = {x} := ite_eq_right hx
  have h2 : (tileLayer D k).nb x = {x} := ite_eq_right hne
  have h3 : ∀ r K, (tileLayer D k).sub x ω r K = ∅ := fun _ _ => ite_eq_right hne
  unfold stepCuts ancCuts
  rw [h1, Finset.singleton_biUnion, h2, Finset.singleton_biUnion]
  simp [h3]

/-- In its tested region a tile writes the cuts of its anchor. -/
lemma tileLayer_cuts_on {k : Fin sc.nT} (ω : Ω) (C : Torus3D H.L → Finset ℝ)
    (r : ℝ → Torus3D H.L → SRec) {x : Torus3D H.L} (hx : x ∈ (sc.cfg k).Q_test) :
    stepCuts (tileLayer D k) ω C r x = ancCuts (tileLayer D k) ω C r (D.anc k) := by
  have h1 : (tileLayer D k).nb' x = {D.anc k} := ite_eq_left hx
  unfold stepCuts
  rw [h1, Finset.singleton_biUnion]

/-- **One colour multiplies the number of cells by at most `M + 1`.** -/
theorem sweep_colour_count (hD : SweepLocOK D) (hanc : ∀ k, D.anc k ∈ (sc.cfg k).Q_test) (hnd : sc.order.Nodup)
    (hs : sc.order.Pairwise fun k k' => sc.color k ≤ sc.color k')
    (hsep : ∀ k k', k ≠ k' → sc.color k = sc.color k' → Disjoint (D.B k) (sc.cfg k').Q_test)
    {M : ℕ} (hM : ∀ k r K, (D.tsub k r K).card ≤ M) (u v : ℝ) (ω : Ω)
    (p : (Torus3D H.L → Finset ℝ) × (ℝ → Torus3D H.L → SRec)) (n : ℕ) (x : Torus3D H.L)
    {J : Finset ℝ} (hx : (sweepPre D u v ω p (colPos sc n)).1 x ⊆ J)
    (hJ : ∀ k, x ∈ D.B k → ∀ y ∈ D.B k, (sweepPre D u v ω p (colPos sc n)).1 y ⊆ J) :
    Replay.cellCount ((sweepPre D u v ω p (colPos sc (n + 1))).1 x) ≤ (M + 1) * Replay.cellCount J := by
  set j0 := colPos sc n with hj0
  have hcol : ∀ i (hi : i < sc.order.length), j0 ≤ i → i < colPos sc (n + 1) →
      (sc.color sc.order[i]).val = n := fun i hi h1 h2 =>
    le_antisymm (Nat.lt_succ_iff.1 (color_lt_of_lt h2)) (le_color_of_le hs hi h1)
  have key : ∀ j, j0 ≤ j → j ≤ colPos sc (n + 1) →
      (∀ y, (∀ i (hi : i < sc.order.length), j0 ≤ i → i < j → y ∉ (sc.cfg sc.order[i]).Q_test) →
        (sweepPre D u v ω p j).1 y = (sweepPre D u v ω p j0).1 y) ∧
      Replay.cellCount ((sweepPre D u v ω p j).1 x) ≤ (M + 1) * Replay.cellCount J := by
    intro j hj
    induction j, hj using Nat.le_induction with
    | base =>
      refine fun _ => ⟨fun _ _ => rfl, ?_⟩
      have h1 : Replay.cellCount ((sweepPre D u v ω p j0).1 x) ≤ Replay.cellCount J :=
        Nat.succ_le_succ (Finset.card_le_card hx)
      exact h1.trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos M))
    | succ j hj ih =>
      intro hj1
      have hjl : j < sc.order.length := lt_of_lt_of_le hj1 (colPos_le _)
      obtain ⟨ih1, ih2⟩ := ih (Nat.le_of_succ_le hj1)
      have hstep : ∀ y, (sweepPre D u v ω p (j + 1)).1 y = stepCuts (tileLayer D sc.order[j]) ω
          (sweepPre D u v ω p j).1 (sweepPre D u v ω p j).2 y := fun y => by
        rw [sweepPre_succ D u v ω p j hjl]; rfl
      refine ⟨fun y hy => ?_, ?_⟩
      · rw [hstep, tileLayer_cuts_off (hanc _) ω _ _ (hy j hjl hj (Nat.lt_succ_self j))]
        exact ih1 y fun i hi h1 h2 => hy i hi h1 (h2.trans (Nat.lt_succ_self j))
      · rw [hstep]
        by_cases hxk : x ∈ (sc.cfg sc.order[j]).Q_test
        · rw [tileLayer_cuts_on ω _ _ hxk]
          refine cellCount_ancCuts_le _ ω _ _ _ (fun r K => ?_) fun y hy => ?_
          · change (if D.anc sc.order[j] = D.anc sc.order[j] then D.tsub sc.order[j] r K else ∅).card ≤ M
            rw [ite_eq_left rfl]; exact hM _ _ _
          · have hyB : y ∈ D.B sc.order[j] := by
              change y ∈ if D.anc sc.order[j] = D.anc sc.order[j] then D.B sc.order[j] else _ at hy
              rwa [ite_eq_left rfl] at hy
            rw [ih1 y fun i hi h1 h2 => ?_]
            · exact hJ _ ((hD.box _).test hxk) y hyB
            · refine Finset.disjoint_left.1 (hsep _ _ (fun h => ?_) (Fin.ext ?_)) hyB
              · exact absurd ((List.Nodup.getElem_inj_iff hnd).1 h) (by omega)
              · rw [hcol j hjl hj hj1, hcol i hi h1 (h2.trans hj1)]
        · rw [tileLayer_cuts_off (hanc _) ω _ _ hxk]; exact ih2
  have hmono : j0 ≤ colPos sc (n + 1) := by
    by_contra h
    push Not at h
    have h1 := h.trans_le (colPos_le (sc := sc) n)
    have h2 := le_color_of_le hs h1 (le_refl (colPos sc (n + 1)))
    exact absurd (color_lt_of_lt h) (by omega)
  exact (key _ hmono le_rfl).2

end Colour

/-! ## 3. The replay graph -/

section Dag

variable {Ω : Type} {sch : (s : Fin H.m) → SweepSchedule P H Ω s.val}

/-- **Node cuts of the stored run on the replay graph.** -/
def dagCutsOf (D : RunLoc sch) (ω : Ω) : ReplayNode H.L P.Nc H.m → Finset ℝ
  | .init _ => D.C0
  | .tileColor s l x =>
    (sweepPre (D.sweep s) P.u P.v ω (runPair D P.u P.v ω s.val) (colPos (sch s) (l.val + 1))).1 x
  | .prelimReset s x => (midPair D P.u P.v ω s (runPair D P.u P.v ω s.val)).1 x
  | .clearingAnchor s x =>
    if s.val + 1 ≤ H.J_clear then
      ancCuts (clearLayer (D.clear s)) ω (midPair D P.u P.v ω s (runPair D P.u P.v ω s.val)).1
        (midPair D P.u P.v ω s (runPair D P.u P.v ω s.val)).2 x
    else (midPair D P.u P.v ω s (runPair D P.u P.v ω s.val)).1 x
  | .secondReset s x =>
    if s.val + 1 ≤ H.J_clear then (clearPair D P.u P.v ω s (runPair D P.u P.v ω s.val)).1 x
    else (midPair D P.u P.v ω s (runPair D P.u P.v ω s.val)).1 x

/-- **Ranges of the layers**: every layer of stage `s + 1` reads within `t_{s+1}^-10`; `ρ` bounds the
diameter of the boxes and `N` the number of sites within `ρ`. -/
structure DagGeom (D : RunLoc sch) (ρ : Fin H.m → ℝ) (N : Fin H.m → ℕ) : Prop where
  anc : ∀ s k, (D.sweep s).anc k ∈ ((sch s).cfg k).Q_test
  order : ∀ s, (sch s).order.Pairwise fun k k' => (sch s).color k ≤ (sch s).color k'
  sep : ∀ s k k', k ≠ k' → (sch s).color k = (sch s).color k' →
    Disjoint ((D.sweep s).B k) ((sch s).cfg k').Q_test
  box : ∀ s k, ∀ x ∈ (D.sweep s).B k, ∀ y ∈ (D.sweep s).B k,
    (ResetGeom.torusL1Dist H.L x y : ℝ) ≤ ρ s
  nn : ∀ s, 0 ≤ ρ s
  le : ∀ s, ρ s ≤ (H.clock (s.val + 1)) ^ (-10 : ℝ)
  count : ∀ s x, (Finset.univ.filter fun y : Torus3D H.L =>
    (ResetGeom.torusL1Dist H.L x y : ℝ) ≤ ρ s).card ≤ N s
  r1 : ∀ s x, ∀ y ∈ (D.reset1 s).Nb x,
    (ResetGeom.torusL1Dist H.L x y : ℝ) ≤ (H.clock (s.val + 1)) ^ (-10 : ℝ)
  cl : ∀ s x, ∀ y ∈ (D.clear s).Nb x,
    (ResetGeom.torusL1Dist H.L x y : ℝ) ≤ (H.clock (s.val + 1)) ^ (-10 : ℝ)
  cl' : ∀ s x, ∀ y ∈ (D.clear s).nb' x,
    (ResetGeom.torusL1Dist H.L x y : ℝ) ≤ (H.clock (s.val + 1)) ^ (-10 : ℝ)
  /-- The second reset of the stage before `s` is taken together with the first colour of `s`. -/
  r2 : ∀ s s' : Fin H.m, s'.val + 1 = s.val → ∀ x, ∀ y ∈ (D.reset2 s').Nb x,
    ρ s + (ResetGeom.torusL1Dist H.L x y : ℝ) ≤ (H.clock (s.val + 1)) ^ (-10 : ℝ)

/-- **Numbers of cuts added per anchor** in an input cell, layer by layer. -/
structure CutBd (D : RunLoc sch) (Mt M1 Mc : Fin H.m → ℕ) (M2 : ℕ → ℕ) : Prop where
  tile : ∀ s k r K, ((D.sweep s).tsub k r K).card ≤ Mt s
  r1 : ∀ s x r K, ((D.reset1 s).sub x r K).card ≤ M1 s
  cl : ∀ s x ω r K, ((D.clear s).sub x ω r K).card ≤ Mc s
  r2 : ∀ s x r K, ((D.reset2 s).sub x r K).card ≤ M2 (s.val + 1)

/-- Bound of the recurrence at a node. -/
def dagBoundOf (N0 : ℕ) (N Mt M1 Mc : Fin H.m → ℕ) (M2 : ℕ → ℕ) : ReplayNode H.L P.Nc H.m → ℕ
  | .init _ => N0 + 1
  | .tileColor s _ _ => (Mt s + 1) * (N s * (M2 s.val + 1) + 1)
  | .prelimReset s _ => M1 s + 1
  | .clearingAnchor s _ => Mc s + 1
  | .secondReset _ _ => 1

variable {D : RunLoc sch} {ω : Ω}

/-- The node of the first reset carries exactly the cuts after the first reset. -/
lemma midCuts_sub_dag (s : Fin H.m) (x : Torus3D H.L) :
    (midPair D P.u P.v ω s (runPair D P.u P.v ω s.val)).1 x ⊆ dagCutsOf D ω (.prelimReset s x) :=
  Finset.Subset.refl _

lemma dag_pred_sub {v w : ReplayNode H.L P.Nc H.m} (hl : w.layer + 1 = v.layer)
    (hd : (ResetGeom.torusL1Dist H.L v.site w.site : ℝ) ≤ (H.clock v.stageIdx) ^ (-10 : ℝ)) :
    dagCutsOf D ω w ⊆
      ((stageReplayDAG H.L P.Nc H.m (replayStepRadius P H)).preds v).biUnion (dagCutsOf D ω) := by
  refine Finset.subset_biUnion_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hl, ?_⟩)
  exact Nat.cast_le.mp (hd.trans (Nat.le_ceil _))

lemma dist_self_le (H : HorizonConfig P) (x : Torus3D H.L) (n : ℕ) :
    (ResetGeom.torusL1Dist H.L x x : ℝ) ≤ (H.clock n) ^ (-10 : ℝ) := by
  rw [ResetGeom.torusL1Dist_self, Nat.cast_zero]; exact Real.rpow_nonneg (H.clock_pos _).le _

/-- The cuts before a colour other than the first are those of the layer before. -/
lemma dag_colour (s : Fin H.m) {n : ℕ} (hn : n + 1 < P.Nc) (x y : Torus3D H.L)
    (hy : (ResetGeom.torusL1Dist H.L x y : ℝ) ≤ (H.clock (s.val + 1)) ^ (-10 : ℝ)) :
    (sweepPre (D.sweep s) P.u P.v ω (runPair D P.u P.v ω s.val) (colPos (sch s) (n + 1))).1 y ⊆
      ((stageReplayDAG H.L P.Nc H.m (replayStepRadius P H)).preds (.tileColor s ⟨n + 1, hn⟩ x)).biUnion
        (dagCutsOf D ω) :=
  dag_pred_sub (D := D) (ω := ω) (v := .tileColor s ⟨n + 1, hn⟩ x)
    (w := .tileColor s ⟨n, Nat.lt_of_succ_lt hn⟩ y) (by simp only [ReplayNode.layer]; ring) hy

/-- **The cuts at the start of a stage near a site**, counted against the layer before the sweep. -/
lemma dag_start {ρ : Fin H.m → ℝ} {N : Fin H.m → ℕ} (hG : DagGeom D ρ N) {Mt M1 Mc : Fin H.m → ℕ}
    {M2 : ℕ → ℕ} (hM : CutBd D Mt M1 Mc M2) (s : Fin H.m) (h0 : 0 < P.Nc) (x : Torus3D H.L) :
    Replay.cellCount ((Finset.univ.filter fun y : Torus3D H.L =>
        (ResetGeom.torusL1Dist H.L x y : ℝ) ≤ ρ s).biUnion (runPair D P.u P.v ω s.val).1) ≤
      (N s * (M2 s.val + 1) + 1) * Replay.cellCount
        (((stageReplayDAG H.L P.Nc H.m (replayStepRadius P H)).preds (.tileColor s ⟨0, h0⟩ x)).biUnion
          (dagCutsOf D ω)) := by
  set J := ((stageReplayDAG H.L P.Nc H.m (replayStepRadius P H)).preds
    (.tileColor s ⟨0, h0⟩ x)).biUnion (dagCutsOf D ω) with hJ
  set Y := Finset.univ.filter fun y : Torus3D H.L => (ResetGeom.torusL1Dist H.L x y : ℝ) ≤ ρ s with hY
  have hself : ∀ {A : Finset ℝ} {n : ℕ}, A ⊆ J → Replay.cellCount A ≤ (n + 1) * Replay.cellCount J :=
    fun h => (Nat.succ_le_succ (Finset.card_le_card h)).trans
      (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
  have hYle : ∀ y ∈ Y, (ResetGeom.torusL1Dist H.L x y : ℝ) ≤ (H.clock (s.val + 1)) ^ (-10 : ℝ) :=
    fun y hy => (Finset.mem_filter.mp hy).2.trans (hG.le s)
  rcases Nat.eq_zero_or_pos s.val with hs0 | hs0
  · refine hself (Finset.biUnion_subset.mpr fun y hy => ?_)
    have h := dag_pred_sub (D := D) (ω := ω) (v := .tileColor s ⟨0, h0⟩ x) (w := .init y)
      (by simp [ReplayNode.layer, hs0]) (hYle y hy)
    have e : (runPair D P.u P.v ω s.val).1 y = D.C0 := by rw [hs0]; rfl
    rw [e]; exact h
  · set s' : Fin H.m := ⟨s.val - 1, by omega⟩ with hs'
    have hss : s'.val + 1 = s.val := Nat.sub_add_cancel hs0
    have hrun : runPair D P.u P.v ω s.val = stagePair D P.u P.v ω s' (runPair D P.u P.v ω s'.val) := by
      rw [← hss]; exact runPair_succ D P.u P.v ω s'
    have hpred : ∀ y, (ResetGeom.torusL1Dist H.L x y : ℝ) ≤ (H.clock (s.val + 1)) ^ (-10 : ℝ) →
        dagCutsOf D ω (.secondReset s' y) ⊆ J := fun y hy =>
      dag_pred_sub (D := D) (ω := ω) (v := .tileColor s ⟨0, h0⟩ x) (w := .secondReset s' y)
        (by simp only [ReplayNode.layer]; rw [← hss]; ring) hy
    by_cases hc : s'.val + 1 ≤ H.J_clear
    · have e : (runPair D P.u P.v ω s.val).1 = ancCuts ((D.reset2 s').layer Ω id) ω
          (clearPair D P.u P.v ω s' (runPair D P.u P.v ω s'.val)).1
          (clearPair D P.u P.v ω s' (runPair D P.u P.v ω s'.val)).2 := by
        rw [hrun, show stagePair D P.u P.v ω s' (runPair D P.u P.v ω s'.val) = _ from ite_eq_left hc]
        exact funext fun y => Finset.singleton_biUnion
      rw [e]
      refine cellCount_biUnion_ancCuts_le _ ω _ _ Y (hG.count s x)
        (fun c r K => by rw [← hss]; exact hM.r2 s' c _ K) fun c hcY y hy => ?_
      have h1 := hG.r2 s s' hss c y hy
      have h2 : (ResetGeom.torusL1Dist H.L x y : ℝ) ≤ ResetGeom.torusL1Dist H.L x c +
          ResetGeom.torusL1Dist H.L c y := by exact_mod_cast ResetGeom.torusL1Dist_triangle H.L x c y
      have h3 := (Finset.mem_filter.mp hcY).2
      have h := hpred y (by linarith)
      rwa [show dagCutsOf D ω (.secondReset s' y) = _ from ite_eq_left hc] at h
    · refine hself (Finset.biUnion_subset.mpr fun y hy => ?_)
      have h := hpred y (hYle y hy)
      rw [show dagCutsOf D ω (.secondReset s' y) = _ from ite_eq_right hc] at h
      rw [hrun, show stagePair D P.u P.v ω s' (runPair D P.u P.v ω s'.val) = _ from ite_eq_right hc]
      exact h

/-- The cuts at the end of the sweep are among the cuts of the predecessors of the first reset. -/
lemma sweep_sub_dag (s : Fin H.m) (x y : Torus3D H.L)
    (hy : (ResetGeom.torusL1Dist H.L x y : ℝ) ≤ (H.clock (s.val + 1)) ^ (-10 : ℝ)) :
    (sweepPre (D.sweep s) P.u P.v ω (runPair D P.u P.v ω s.val) (sch s).order.length).1 y ⊆
      ((stageReplayDAG H.L P.Nc H.m (replayStepRadius P H)).preds (.prelimReset s x)).biUnion
        (dagCutsOf D ω) := by
  have hNc := P.hNc_pos
  have h := dag_pred_sub (D := D) (ω := ω) (v := .prelimReset s x)
    (w := .tileColor s ⟨P.Nc - 1, by omega⟩ y) (by simp only [ReplayNode.layer]; omega) hy
  have e : dagCutsOf D ω (.tileColor s ⟨P.Nc - 1, by omega⟩ y) =
      (sweepPre (D.sweep s) P.u P.v ω (runPair D P.u P.v ω s.val) (sch s).order.length).1 y := by
    change (sweepPre _ _ _ _ _ (colPos (sch s) (P.Nc - 1 + 1))).1 y = _
    rw [Nat.sub_add_cancel (by omega), colPos_top]
  rwa [e] at h

/-- The cuts of the anchor of a tile are among its cuts at the end of the sweep. -/
lemma tileCuts_sub_sweep (hD : RunLocOK D P.u P.v) (s : Fin H.m) (p : Pr H) (k : Fin (sch s).nT) :
    tileCuts (D.sweep s) P.u P.v ω p k ⊆
      (sweepPre (D.sweep s) P.u P.v ω p (sch s).order.length).1 ((D.sweep s).anc k) := by
  have hj : (sch s).order.idxOf k < (sch s).order.length :=
    List.idxOf_lt_length_iff.2 ((hD.valid s).order_mem k)
  refine Finset.Subset.trans ?_ (sweepPre_cuts_mono (hD.sweep s) P.u P.v ω p hj le_rfl _)
  rw [sweepPre_succ (D.sweep s) P.u P.v ω p _ hj, List.getElem_idxOf hj]
  exact ancCuts_sub_step k ω _ _

/-- **The recurrence of the cut counts.** -/
theorem dagCuts_step (hD : RunLocOK D P.u P.v) {ρ : Fin H.m → ℝ} {N : Fin H.m → ℕ}
    (hG : DagGeom D ρ N) {Mt M1 Mc : Fin H.m → ℕ} {M2 : ℕ → ℕ} (hM : CutBd D Mt M1 Mc M2) (v : ReplayNode H.L P.Nc H.m) :
    Replay.cellCount (dagCutsOf D ω v) ≤ dagBoundOf D.C0.card N Mt M1 Mc M2 v * Replay.cellCount
      (((stageReplayDAG H.L P.Nc H.m (replayStepRadius P H)).preds v).biUnion (dagCutsOf D ω)) := by
  set J := ((stageReplayDAG H.L P.Nc H.m (replayStepRadius P H)).preds v).biUnion (dagCutsOf D ω)
    with hJ
  have hself : ∀ {A : Finset ℝ} {n : ℕ}, A ⊆ J → Replay.cellCount A ≤ (n + 1) * Replay.cellCount J :=
    fun h => (Nat.succ_le_succ (Finset.card_le_card h)).trans
      (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
  cases v with
  | init x => exact Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  | tileColor s l x =>
    have hcount := fun (n : ℕ) (J' : Finset ℝ) => sweep_colour_count (J := J') (hD.sweep s) (hG.anc s)
      (hD.valid s).order_nodup (hG.order s) (hG.sep s) (hM.tile s) P.u P.v ω
      (runPair D P.u P.v ω s.val) n x
    obtain ⟨n, hn⟩ := l
    cases n with
    | zero =>
      have e : sweepPre (D.sweep s) P.u P.v ω (runPair D P.u P.v ω s.val) (colPos (sch s) 0) =
          runPair D P.u P.v ω s.val := by rw [colPos_zero]; rfl
      have hY : ∀ y, (ResetGeom.torusL1Dist H.L x y : ℝ) ≤ ρ s → (runPair D P.u P.v ω s.val).1 y ⊆
          (Finset.univ.filter fun y : Torus3D H.L => (ResetGeom.torusL1Dist H.L x y : ℝ) ≤
            ρ s).biUnion (runPair D P.u P.v ω s.val).1 := fun y hy =>
        Finset.subset_biUnion_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy⟩)
      have h1 := hcount 0 ((Finset.univ.filter fun y : Torus3D H.L =>
          (ResetGeom.torusL1Dist H.L x y : ℝ) ≤ ρ s).biUnion (runPair D P.u P.v ω s.val).1) (by
          rw [e]; exact hY x (by rw [ResetGeom.torusL1Dist_self, Nat.cast_zero]; exact hG.nn s))
        fun k hx y hy => by rw [e]; exact hY y (hG.box s k x hx y hy)
      refine h1.trans ((Nat.mul_le_mul_left _ (dag_start hG hM s hn x)).trans (le_of_eq ?_))
      exact (mul_assoc _ _ _).symm
    | succ n =>
      have h1 := hcount (n + 1) J (dag_colour s hn x x (dist_self_le H x _))
        fun k hx y hy => dag_colour s hn x y ((hG.box s k x hx y hy).trans (hG.le s))
      exact h1.trans (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)))
  | prelimReset s x =>
    have e : dagCutsOf D ω (.prelimReset s x) = ancCuts ((D.reset1 s).layer Ω promote) ω
        (sweepPre (D.sweep s) P.u P.v ω (runPair D P.u P.v ω s.val) (sch s).order.length).1
        (sweepPre (D.sweep s) P.u P.v ω (runPair D P.u P.v ω s.val) (sch s).order.length).2 x :=
      Finset.singleton_biUnion
    rw [e]
    exact cellCount_ancCuts_le _ ω _ _ x (fun r K => hM.r1 s x _ K)
      fun y hy => sweep_sub_dag s x y (hG.r1 s x y hy)
  | clearingAnchor s x =>
    have hsub : ∀ y, (ResetGeom.torusL1Dist H.L x y : ℝ) ≤ (H.clock (s.val + 1)) ^ (-10 : ℝ) →
        (midPair D P.u P.v ω s (runPair D P.u P.v ω s.val)).1 y ⊆ J := fun y hy =>
      dag_pred_sub (D := D) (ω := ω) (v := .clearingAnchor s x) (w := .prelimReset s y)
        (by simp only [ReplayNode.layer]) hy
    by_cases hs : s.val + 1 ≤ H.J_clear
    · rw [show dagCutsOf D ω (.clearingAnchor s x) = _ from ite_eq_left hs]
      exact cellCount_ancCuts_le _ ω _ _ x (fun r K => hM.cl s x ω r K)
        fun y hy => hsub y (hG.cl s x y hy)
    · rw [show dagCutsOf D ω (.clearingAnchor s x) = _ from ite_eq_right hs]
      exact hself (hsub x (dist_self_le H x _))
  | secondReset s x =>
    have hpred : ∀ c, (ResetGeom.torusL1Dist H.L x c : ℝ) ≤ (H.clock (s.val + 1)) ^ (-10 : ℝ) →
        dagCutsOf D ω (.clearingAnchor s c) ⊆ J := fun c hc =>
      dag_pred_sub (D := D) (ω := ω) (v := .secondReset s x) (w := .clearingAnchor s c)
        (by simp only [ReplayNode.layer]) hc
    by_cases hs : s.val + 1 ≤ H.J_clear
    · rw [show dagCutsOf D ω (.secondReset s x) = _ from ite_eq_left hs]
      refine hself (n := 0) (Finset.biUnion_subset.mpr fun c hc => ?_)
      have h := hpred c (hG.cl' s x c hc)
      rwa [show dagCutsOf D ω (.clearingAnchor s c) = _ from ite_eq_left hs] at h
    · have h := hpred x (dist_self_le H x _)
      rw [show dagCutsOf D ω (.clearingAnchor s x) = _ from ite_eq_right hs] at h
      rw [show dagCutsOf D ω (.secondReset s x) = _ from ite_eq_right hs]
      exact hself (n := 0) h

end Dag

end

end Anderson3D.GapA.Exec
