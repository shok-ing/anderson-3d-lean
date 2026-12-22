import Anderson3D.PrefixCommitCuts
import Anderson3D.PrefixChartRun

/-!
# The stored sweep, colour by colour

`colPre D u v ω p c` is the state (cuts, records) before the tiles of the colours `≥ c`. The boxes of one colour are disjoint, so every
tile of the colour reads this state.

* `sweepPre_length` : after all colours it is the state after the sweep;
* `colStep_in`, `colStep_out` : cuts and records after one colour, at a site of a tested region and at the other sites;
* `sweepPre_box`, `sweepRep_eq`, `sweepDec_eq` : what a tile really reads in the run is the state before its colour. This transports
  facts which are known for the run itself (entry data of a trial) to `colPre`.
-/

namespace Anderson3D.PrefixCommit

open Anderson3D Anderson3D.StageState Anderson3D.OrdinaryTile Anderson3D.GapA.Exec Anderson3D.GapA.Sched Anderson3D.GapLoc
open Anderson3D.PrefixTree Set
open AndersonTools

noncomputable section

lemma ancCuts_congr {Ω V R : Type} {L : LayerStep Ω V R} (hL : StepReads L) {ω : Ω} {S S' : V → Finset ℝ} {r r' : ℝ → V → R}
    {c : V} (h : ∀ y ∈ L.nb c, S y = S' y ∧ ∀ E, r E y = r' E y) : ancCuts L ω S r c = ancCuts L ω S' r' c := by
  classical
  have h1 : (L.nb c).biUnion S = (L.nb c).biUnion S' := Finset.biUnion_congr rfl fun y hy => (h y hy).1
  unfold ancCuts
  rw [h1]
  refine congrArg _ (Finset.biUnion_congr rfl fun e _ => ?_)
  rw [hL.sub c ω (r e) (r' e) fun y hy => (h y hy).2 e]

variable {P : ScaleParams} {H : HorizonConfig P} {Ω : Type} {s : ℕ} {sch : SweepSchedule P H Ω s} (D : SweepLoc sch) (u v : ℝ)
  (ω : Ω) {nc : ℕ} (col : Fin sch.nT → Fin nc)

/-- The tiles of one colour. -/
def colStep (a : Fin nc) (p : Pr H) : Pr H :=
  ((List.finRange sch.nT).filter fun k => col k = a).foldl (fun p k => stepPair (tileLayer D k) u v ω p) p

/-- State before the colour `c`. -/
def colPre (p : Pr H) (c : ℕ) : Pr H := ((List.finRange nc).take c).foldl (fun p a => colStep D u v ω col a p) p

lemma colPre_zero (p : Pr H) : colPre D u v ω col p 0 = p := rfl

lemma colPre_succ (p : Pr H) {c : ℕ} (hc : c < nc) :
    colPre D u v ω col p (c + 1) = colStep D u v ω col ⟨c, hc⟩ (colPre D u v ω col p c) := by
  unfold colPre
  rw [List.take_add_one, List.foldl_append, List.getElem?_eq_getElem (by simpa using hc)]
  simp

lemma foldl_colours (p : Pr H) (as : List (Fin nc)) :
    (as.flatMap fun a => (List.finRange sch.nT).filter fun k => col k = a).foldl
      (fun p k => stepPair (tileLayer D k) u v ω p) p = as.foldl (fun p a => colStep D u v ω col a p) p := by
  rw [List.foldl_flatMap]; rfl

theorem sweepPre_length (ho : sch.order = colourOrder col) (p : Pr H) :
    sweepPre D u v ω p sch.order.length = colPre D u v ω col p nc := by
  unfold sweepPre colPre
  rw [List.take_length, List.take_of_length_le (by simp), ho]
  exact foldl_colours D u v ω col p _

variable {D col}

/-- Boxes of one colour are disjoint, and anchors lie in the tested region. -/
structure ColourOK (D : SweepLoc sch) (col : Fin sch.nT → Fin nc) : Prop where
  loc : SweepLocOK D
  anc : ∀ k, D.anc k ∈ (sch.cfg k).Q_test
  order : sch.order = colourOrder col
  disj : ∀ j k, j ≠ k → col j = col k → Disjoint (D.B j) (D.B k)

lemma mem_colour {a : Fin nc} {k : Fin sch.nT} : k ∈ (List.finRange sch.nT).filter (fun k => col k = a) ↔ col k = a := by
  simp

lemma ColourOK.foldl (hD : ColourOK D col) (ks : List (Fin sch.nT)) (hnd : ks.Nodup) {a : Fin nc} (hks : ∀ k ∈ ks, col k = a)
    (p : Pr H) :
    (∀ k ∈ ks, ∀ x ∈ (sch.cfg k).Q_test, pairEv (ks.foldl (fun p k => stepPair (tileLayer D k) u v ω p) p) x =
      pairEv (stepPair (tileLayer D k) u v ω p) x) ∧
    ∀ x, (∀ k ∈ ks, x ∉ (sch.cfg k).Q_test) → pairEv (ks.foldl (fun p k => stepPair (tileLayer D k) u v ω p) p) x = pairEv p x :=
  (tilePatch hD.loc hD.anc u v ω).foldl_apply ks hnd (fun j hj k hk hjk => Set.disjoint_left.mpr fun _ hx hx' =>
    Finset.disjoint_left.mp (hD.disj j k hjk ((hks j hj).trans (hks k hk).symm)) hx hx') p

/-- **After one colour, in a tested region.** -/
theorem colStep_in (hD : ColourOK D col) (p : Pr H) (k : Fin sch.nT) {x : Torus3D H.L} (hx : x ∈ (sch.cfg k).Q_test) :
    pairEv (colStep D u v ω col (col k) p) x = pairEv (stepPair (tileLayer D k) u v ω p) x :=
  (hD.foldl u v ω _ ((List.nodup_finRange _).filter _) (fun _ hk => mem_colour.1 hk) p).1 k (mem_colour.2 rfl) x hx

/-- **After one colour, outside the tested regions.** -/
theorem colStep_out (hD : ColourOK D col) (p : Pr H) {a : Fin nc} {x : Torus3D H.L}
    (hx : ∀ k, col k = a → x ∉ (sch.cfg k).Q_test) : pairEv (colStep D u v ω col a p) x = pairEv p x :=
  (hD.foldl u v ω _ ((List.nodup_finRange _).filter _) (fun _ hk => mem_colour.1 hk) p).2 x fun k hk => hx k (mem_colour.1 hk)

/-- **Constancy on cells.** -/
theorem colPre_const (hD : SweepLocOK D) {p : Pr H} (h0 : NodeConst p.1 p.2) (c : ℕ) :
    NodeConst (colPre D u v ω col p c).1 (colPre D u v ω col p c).2 := by
  have h1 : ∀ (ks : List (Fin sch.nT)) (p : Pr H), NodeConst p.1 p.2 →
      NodeConst (ks.foldl (fun p k => stepPair (tileLayer D k) u v ω p) p).1
        (ks.foldl (fun p k => stepPair (tileLayer D k) u v ω p) p).2 := by
    intro ks
    induction ks with
    | nil => exact fun _ h => h
    | cons k ks ih => exact fun p h => ih _ (nodeConst_step (tileLayer_reads hD k) h)
  unfold colPre
  rw [← foldl_colours]
  exact h1 _ p h0

/-- **The box of a tile in the run** is the box in the state before its colour. -/
theorem sweepPre_box (hD : ColourOK D col) (p : Pr H) (k : Fin sch.nT) {y : Torus3D H.L} (hy : y ∈ D.B k) :
    pairEv (sweepPre D u v ω p (sch.order.idxOf k)) y = pairEv (colPre D u v ω col p (col k).val) y := by
  have hk : k ∈ (List.finRange sch.nT).filter (fun j => col j = col k) := mem_colour.2 rfl
  obtain ⟨l1, l2, hl⟩ := List.append_of_mem hk
  have hnd : ((List.finRange sch.nT).filter fun j => col j = col k).Nodup := (List.nodup_finRange _).filter _
  have hkl : k ∉ l1 := fun h => by
    rw [hl, List.nodup_append] at hnd
    exact hnd.2.2 k h k List.mem_cons_self rfl
  have hl1 : ∀ j ∈ l1, col j = col k := fun j hj => mem_colour.1 (hl ▸ List.mem_append_left _ hj)
  obtain ⟨as, has⟩ : ∃ as, as = (List.finRange nc).take (col k).val := ⟨_, rfl⟩
  have hsplit : List.finRange nc = as ++ col k :: (List.finRange nc).drop ((col k).val + 1) := by
    have h1 := List.take_append_drop (col k).val (List.finRange nc)
    rw [List.drop_eq_getElem_cons (by simp)] at h1
    rw [has]
    simpa using h1.symm
  have hka : k ∉ as.flatMap fun a => (List.finRange sch.nT).filter fun j => col j = a := fun h => by
    obtain ⟨a, ha, h1⟩ := List.mem_flatMap.1 h
    have h2 : col k = a := mem_colour.1 h1
    have h3 := List.nodup_finRange nc
    rw [hsplit, List.nodup_append] at h3
    exact h3.2.2 a ha (col k) List.mem_cons_self h2.symm
  have hord : sch.order = (as.flatMap fun a => (List.finRange sch.nT).filter fun j => col j = a) ++ l1 ++
      k :: (l2 ++ ((List.finRange nc).drop ((col k).val + 1)).flatMap fun a =>
        (List.finRange sch.nT).filter fun j => col j = a) := by
    rw [hD.order]
    unfold colourOrder
    nth_rewrite 1 [hsplit]
    rw [List.flatMap_append, List.flatMap_cons, hl]
    simp only [List.append_assoc, List.cons_append]
  have hidx : sch.order.take (sch.order.idxOf k) =
      (as.flatMap fun a => (List.finRange sch.nT).filter fun j => col j = a) ++ l1 := by
    rw [hord, List.idxOf_append_of_notMem (by rw [List.mem_append]; exact not_or.2 ⟨hka, hkl⟩), List.idxOf_cons_self, Nat.add_zero,
      List.take_left]
  unfold sweepPre
  rw [hidx, List.foldl_append, foldl_colours, has]
  refine (hD.foldl u v ω l1 (hl ▸ hnd).of_append_left (a := col k) hl1 _).2 y fun j hj hyj => ?_
  have hjk : j ≠ k := fun h => hkl (h ▸ hj)
  exact Finset.disjoint_left.1 (hD.disj j k hjk (hl1 j hj)) ((hD.loc.box j).test hyj) hy

lemma nb_anc (D : SweepLoc sch) (k : Fin sch.nT) : (tileLayer D k).nb (D.anc k) = D.B k := ite_eq_left (c := D.anc k = D.anc k) rfl

lemma sub_anc (D : SweepLoc sch) (k : Fin sch.nT) (ω : Ω) (r : Torus3D H.L → SRec) (K : Set ℝ) :
    (tileLayer D k).sub (D.anc k) ω r K = D.tsub k r K := ite_eq_left (c := D.anc k = D.anc k) rfl

theorem sweepRep_eq (hD : ColourOK D col) (p : Pr H) (E : ℝ) (k : Fin sch.nT) :
    sweepRep D u v ω p E k = ancRep (tileLayer D k) u v ω (colPre D u v ω col p (col k).val).1
      (colPre D u v ω col p (col k).val).2 E (D.anc k) := by
  unfold sweepRep ancRep
  rw [ancCuts_congr (tileLayer_reads hD.loc k) fun y hy => ?_]
  rw [nb_anc] at hy
  have h := sweepPre_box u v ω hD p k hy
  exact ⟨congrArg Prod.fst h, fun E => congrFun (congrArg Prod.snd h) E⟩

theorem sweepDec_eq (hD : ColourOK D col) (p : Pr H) (E : ℝ) (k : Fin sch.nT) :
    sweepDec D u v ω p E k = tileDec sch D.sg k (D.B k) (sweepRep D u v ω p E k) ((colPre D u v ω col p (col k).val).2 E) ω :=
  tileDec_congr sch D.sg k (D.B k) _ (fun _ hy => congrFun (congrArg Prod.snd (sweepPre_box u v ω hD p k hy)) E) ω

/-- **Cuts and records written by a tile.** -/
theorem stepPair_tile (hD : SweepLocOK D) (p : Pr H) (k : Fin sch.nT) {x : Torus3D H.L} (hx : x ∈ (sch.cfg k).Q_test) (E : ℝ) :
    (stepPair (tileLayer D k) u v ω p).1 x = ancCuts (tileLayer D k) ω p.1 p.2 (D.anc k) ∧
    (stepPair (tileLayer D k) u v ω p).2 E x =
      tileOut sch D.sg k (D.B k) (ancRep (tileLayer D k) u v ω p.1 p.2 E (D.anc k)) (p.2 E) ω
        (tileDec sch D.sg k (D.B k) (ancRep (tileLayer D k) u v ω p.1 p.2 E (D.anc k)) (p.2 E) ω) x := by
  constructor
  · have h : (tileLayer D k).nb' x = {D.anc k} := ite_eq_left hx
    change ((tileLayer D k).nb' x).biUnion _ = _
    rw [h, Finset.singleton_biUnion]
  · refine (stepRec_tileLayer hD k u v ω p.1 p.2 E x).trans ?_
    unfold tileNext
    rw [ite_eq_left hx]

end

end Anderson3D.PrefixCommit
