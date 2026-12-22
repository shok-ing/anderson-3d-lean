import Anderson3D.GapASchedReads5
import Anderson3D.GapCGlueSweep

/-!
# Part C glue: the numerical failure event of an ordinary sweep, its support and its cylinder bound

`ordFail … s y`: `y` is the charge site of its tile, and at some energy of the interval, off the cuts
of the anchor of the tile, the *stored* decision rejects the first trial while the stored first trial
has no spatial alarm.  The event is stated with the stored layer (`GapLocRun`), so it depends only on
the stored data in the box of the tile and on the seed of the tile (`ordFail_supp`), and finitely many
energies suffice (`ordFail_cyl`).

* `rejected_const`: the stored rejection is constant on the cells of the anchor.
* `posFail_of_rejected`: for sound decisions a stored rejection without alarm is a numerical failure
  (`posFail`) of the first trial in the exact run at that energy.
* `card_cells_le`: at most one pair (cell, history cylinder) per cell of the anchor contains a sample.
* `ordFail_cyl`: the cylinder clause of the sweep contract, from `runFail_cyl_le`.  The numerical bound
  of the trials is the hypothesis `TrialFailBound`.
-/

namespace Anderson3D.GapCGlue

open Anderson3D Anderson3D.StageState Anderson3D.OrdinaryTile Anderson3D.Multiscale
open Anderson3D.GapAProb Anderson3D.GapA.Exec Anderson3D.GapA.Sched Anderson3D.GapLoc
open Anderson3D.OrdinaryTile.GapACond
open AndersonTools

noncomputable section

/-! ## 1. Cells and padding -/

/-- A cell which contains a point off its cuts contains a point of the interval off any finite set. -/
lemma exists_cell_off {S : Finset ℝ} {u v E : ℝ} (hE : E ∈ Set.Ioo u v) (hS : E ∉ S) (U : Finset ℝ) :
    ∃ e ∈ cellOf S E, e ∈ Set.Ioo u v ∧ e ∉ U := by
  obtain ⟨e', h1, h2⟩ := exists_gt_sameCell hS
  obtain ⟨f, hf, hfU⟩ := (Set.Ioo_infinite (lt_min h1 hE.2)).exists_notMem_finset U
  refine ⟨f, fun c hc => ⟨fun h => h.trans hf.1, fun h => ?_⟩, ⟨hE.1.trans hf.1,
    hf.2.trans_le (min_le_right _ _)⟩, hfU⟩
  exact (h2 c hc).2 (h.trans (hf.2.trans_le (min_le_left _ _)))

/-- An energy of the cell `K` in `(u, v)` off `U`: a function of `K` alone. -/
def cellPt (u v : ℝ) (U : Finset ℝ) (K : Set ℝ) : ℝ :=
  Classical.epsilon fun e => e ∈ K ∧ e ∈ Set.Ioo u v ∧ e ∉ U

lemma cellPt_spec {S : Finset ℝ} {u v E : ℝ} (hE : E ∈ Set.Ioo u v) (hS : E ∉ S) (U : Finset ℝ) :
    cellPt u v U (cellOf S E) ∈ cellOf S E ∧ cellPt u v U (cellOf S E) ∈ Set.Ioo u v ∧
      cellPt u v U (cellOf S E) ∉ U := by
  obtain ⟨e, h1, h2, h3⟩ := exists_cell_off hE hS U
  exact Classical.epsilon_spec (p := fun e => e ∈ cellOf S E ∧ e ∈ Set.Ioo u v ∧ e ∉ U) ⟨e, h1, h2, h3⟩

/-- **Padding**: a cover by cylinders with at most `N ω` cylinders at `ω` becomes one with exactly
`N ω`, by adding singletons with empty failure. -/
theorem cover_pad {Ω β : Type} [Fintype Ω] [DecidableEq Ω] (T : Finset β) (C₀ F₀ : β → Finset Ω)
    (N : Ω → ℕ) (hN : ∀ ω, (T.filter fun a => ω ∈ C₀ a).card ≤ N ω) (μ : Finset Ω → ℝ) {b : ℝ}
    (hb : 0 ≤ b) (hμ : ∀ A, 0 ≤ μ A) (h0 : μ ∅ = 0) (hT : ∀ a ∈ T, μ (F₀ a) ≤ b * μ (C₀ a))
    {S : Finset Ω} (hS : ∀ ω ∈ S, ∃ a ∈ T, ω ∈ F₀ a) :
    ∃ (α : Type) (_ : Fintype α) (A : Finset α) (C Fl : α → Finset Ω),
      (∀ ω, (A.filter fun a => ω ∈ C a).card = N ω) ∧ (∀ a ∈ A, μ (Fl a) ≤ b * μ (C a)) ∧
      S ⊆ A.biUnion Fl := by
  classical
  let n : Ω → ℕ := fun ω => N ω - (T.filter fun a => ω ∈ C₀ a).card
  let C : {a // a ∈ T} ⊕ (Σ ω : Ω, Fin (n ω)) → Finset Ω := Sum.elim (fun a => C₀ a.1) fun p => {p.1}
  let Fl : {a // a ∈ T} ⊕ (Σ ω : Ω, Fin (n ω)) → Finset Ω := Sum.elim (fun a => F₀ a.1) fun _ => ∅
  refine ⟨{a // a ∈ T} ⊕ (Σ ω : Ω, Fin (n ω)), inferInstance, Finset.univ, C, Fl, fun ω => ?_,
    fun a _ => ?_, fun ω hω => ?_⟩
  · have h1 : (Finset.univ.filter fun a : {a // a ∈ T} => ω ∈ C₀ a.1).card =
        (T.filter fun a => ω ∈ C₀ a).card := by
      rw [← Finset.card_map (Function.Embedding.subtype (· ∈ T))]
      congr 1
      ext a
      simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
        Function.Embedding.coe_subtype, Subtype.exists, exists_and_left, exists_prop]
      exact ⟨fun ⟨x, h, h', e⟩ => e ▸ ⟨h', h⟩, fun ⟨h, h'⟩ => ⟨a, h', h, rfl⟩⟩
    have h2 : (Finset.univ.filter fun p : (Σ ω : Ω, Fin (n ω)) => ω ∈ ({p.1} : Finset Ω)).card = n ω := by
      rw [← Fintype.card_fin (n ω), ← Finset.card_univ,
        ← Finset.card_map (Function.Embedding.sigmaMk (β := fun ω => Fin (n ω)) ω)]
      congr 1
      ext ⟨ω', i⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Finset.mem_map,
        Function.Embedding.sigmaMk_apply]
      constructor
      · rintro rfl; exact ⟨i, rfl⟩
      · rintro ⟨x, hx⟩; exact congrArg Sigma.fst hx
    have h3 : (Finset.univ.filter fun a => ω ∈ C a) =
        (Finset.univ.filter fun a : {a // a ∈ T} => ω ∈ C₀ a.1).disjSum
          (Finset.univ.filter fun p : (Σ ω : Ω, Fin (n ω)) => ω ∈ ({p.1} : Finset Ω)) := by
      ext a
      cases a <;> simp [C]
    rw [h3, Finset.card_disjSum, h1, h2]
    exact Nat.add_sub_cancel' (hN ω)
  · rcases a with a | p
    · exact hT a.1 a.2
    · exact h0.le.trans (mul_nonneg hb (hμ _))
  · obtain ⟨a, ha, h⟩ := hS ω hω
    exact Finset.mem_biUnion.2 ⟨Sum.inl ⟨a, ha⟩, Finset.mem_univ _, h⟩

/-! ## 2. Stored rejection of a tile -/

section Stored

variable {P : ScaleParams} {H : HorizonConfig P} {Ω : Type} {s : ℕ} {sch : SweepSchedule P H Ω s}
  (D : SweepLoc sch) (u v : ℝ) (ω : Ω)
  (p : (Torus3D H.L → Finset ℝ) × (ℝ → Torus3D H.L → SRec))

/-- Cuts and records before tile `k`. -/
def tilePre (k : Fin sch.nT) : (Torus3D H.L → Finset ℝ) × (ℝ → Torus3D H.L → SRec) :=
  sweepPre D u v ω p (sch.order.idxOf k)

/-- Cuts of the anchor of tile `k`. -/
def tileCuts (k : Fin sch.nT) : Finset ℝ :=
  ancCuts (tileLayer D k) ω (tilePre D u v ω p k).1 (tilePre D u v ω p k).2 (D.anc k)

/-- The stored first trial of tile `k` at the energy `E`. -/
def storedTrial (E : ℝ) (k : Fin sch.nT) : TileExecState P H (sch.cfg k) :=
  locRun (sch.cfg k) (D.B k) (sweepRep D u v ω p E k) (fun i => ((tilePre D u v ω p k).2 E i).site)
    (fun i => ((tilePre D u v ω p k).2 E i).mass) (fun i => D.sg ((tilePre D u v ω p k).2 E i).site.a)
    sch.A_pass (sch.cfg k).numSlots (sch.seed k ω)

/-- The stored first trial of tile `k` is rejected and has no spatial alarm. -/
def Rejected (E : ℝ) (k : Fin sch.nT) : Prop :=
  (sweepDec D u v ω p E k).accept = false ∧ (storedTrial D u v ω p E k).spatialAlarm = false

variable {D u v ω p}

lemma nb_anc (k : Fin sch.nT) : (tileLayer D k).nb (D.anc k) = D.B k :=
  ite_eq_left (c := D.anc k = D.anc k) rfl

/-- Rejection reads the seed of the tile, the representative energy and the records of the box. -/
lemma rejected_congr {ω' : Ω} {p' : (Torus3D H.L → Finset ℝ) × (ℝ → Torus3D H.L → SRec)} {E E' : ℝ}
    {k : Fin sch.nT} (hs : sch.seed k ω = sch.seed k ω')
    (he : sweepRep D u v ω p E k = sweepRep D u v ω' p' E' k)
    (hr : ∀ i ∈ D.B k, (tilePre D u v ω p k).2 E i = (tilePre D u v ω' p' k).2 E' i) :
    Rejected D u v ω p E k ↔ Rejected D u v ω' p' E' k := by
  have h1 : sweepDec D u v ω p E k = sweepDec D u v ω' p' E' k := by
    unfold sweepDec
    rw [he]
    refine (tileDec_congr sch D.sg k (D.B k) _ hr ω).trans ?_
    unfold tileDec
    rw [hs]
    rfl
  have h2 : storedTrial D u v ω p E k = storedTrial D u v ω' p' E' k := by
    unfold storedTrial
    rw [he, hs]
    exact locRun_congr _ _ _ (fun i hi => by rw [hr i hi]) (fun i hi => by rw [hr i hi])
      (fun i hi => by rw [hr i hi]) _ _ _
  unfold Rejected
  rw [h1, h2]

/-- **The stored rejection is constant on the cells of the anchor.** -/
theorem rejected_const (hV : SweepScheduleValid sch) (hD : SweepLocOK D) (h0 : NodeConst p.1 p.2)
    {E E' : ℝ} {k : Fin sch.nT} (h : Replay.sameCell (tileCuts D u v ω p k) E E') :
    Rejected D u v ω p E k ↔ Rejected D u v ω p E' k := by
  have hj : sch.order.idxOf k < sch.order.length := List.idxOf_lt_length_iff.2 (hV.order_mem k)
  refine rejected_congr rfl ?_ fun i hi => ?_
  · exact congrArg (repOf u v) (cellOf_eq_of_sameCell h)
  · exact sweepPre_const hD u v ω h0 _ hj.le i E E'
      (sameCell_biUnion.1 (sameCell_sub (sub_ancCuts ω _ _ _) h) i (by rw [nb_anc]; exact hi))

/-- The stored and the exact first trial have the same spatial alarm. -/
theorem alarm_stored (hD : SweepLocOK D) {E : ℝ} {k : Fin sch.nT} {acc : SweepAccM H.L sch.nT}
    (h : StoredEq sch acc ((tilePre D u v ω p k).2 E)) :
    (mainEndM sch ω acc k).spatialAlarm = (storedTrial D u v ω p E k).spatialAlarm :=
  (discEq_iterFree (hD.box k).main.cascade sch.A_pass (sch.seed k ω)
    (discEq_locInit (hD.box k).main (sweepRep D u v ω p E k) (fun i _ => h.site i)
      (fun i _ hk => h.mass i hk) fun i _ => by
        rw [hD.sign, (eraseExact_eq_iff.mp (h.site i)).2.1])
    rfl rfl rfl (sch.cfg k).numSlots le_rfl).alarm

/-- **A stored rejection without alarm is a numerical failure** of the exact first trial. -/
theorem trialFail_of_rejected (hV : SweepScheduleValid sch) (hD : SweepLocOK D) {E : ℝ}
    {st : GlobalStageState H.L} (hst : StoredEq sch (SweepAccM.init sch.nT st) (p.2 E))
    (hS : SoundPrefixes sch ω (sweepDec D u v ω p E) st) {j : ℕ} (hj : j < sch.order.length)
    (h : Rejected D u v ω p E sch.order[j]) :
    sch.seed sch.order[j] ω ∈ trialFailM (sch.cfg sch.order[j])
      (prefixAccM sch ω (sweepDec D u v ω p E) st j).st (prefixAccM sch ω (sweepDec D u v ω p E) st j).mass
      (sch.signOf (prefixAccM sch ω (sweepDec D u v ω p E) st j).st) sch.A_pass := by
  have hidx : sch.order.idxOf sch.order[j] = j := hV.order_nodup.idxOf_getElem j hj
  refine ((hS j hj).reject_event h.1).resolve_left fun hp => ?_
  have h1 := alarm_free_of_prefix _ _ _ _ _ _ _ hp
  have h2 : StoredEq sch (prefixAccM sch ω (sweepDec D u v ω p E) st j)
      ((tilePre D u v ω p sch.order[j]).2 E) := by
    unfold tilePre
    rw [hidx]
    exact storedEq_prefix hV.order_nodup hD u v ω p E st hst j hj.le
  have h3 := (alarm_stored hD h2).trans h.2
  exact absurd (h1.symm.trans h3) Bool.noConfusion

/-- Same input cells and records give the same cell of the anchor of a tile: its cuts do not read the
sample. -/
lemma ancCuts_cell (hD : SweepLocOK D) (k : Fin sch.nT) {ω' : Ω} {C C' : Torus3D H.L → Finset ℝ}
    {r r' : ℝ → Torus3D H.L → SRec} (hC : NodeConst C r) (hC' : NodeConst C' r') {E : ℝ}
    (h : ∀ x, SameAt C C' r r' E x) (c : Torus3D H.L) :
    cellOf (ancCuts (tileLayer D k) ω C r c) E = cellOf (ancCuts (tileLayer D k) ω' C' r' c) E := by
  have hr : r E = r' E := funext fun y => (h y).2
  have hin : cellOf (((tileLayer D k).nb c).biUnion C) E =
      cellOf (((tileLayer D k).nb c).biUnion C') E := by
    rw [cellOf_biUnion, cellOf_biUnion]; ext e
    exact forall₂_congr fun i _ => by rw [(h i).1]
  ext e
  change Replay.sameCell _ E e ↔ Replay.sameCell _ E e
  rw [sameCell_ancCuts (tileLayer_reads hD k) hC, sameCell_ancCuts (tileLayer_reads hD k) hC', ← hr,
    ← hin]
  exact and_congr (Set.ext_iff.mp hin e) Iff.rfl

end Stored

/-! ## 3. The event on the run -/

section Run

variable {P : ScaleParams} {H : HorizonConfig P}
  {PrivCoord : Type} [Fintype PrivCoord] [DecidableEq PrivCoord]
  {PrivVal : PrivCoord → Type} [∀ c, Fintype (PrivVal c)] [∀ c, DecidableEq (PrivVal c)]
  {P_priv : Replay.FiniteProductSpace PrivCoord PrivVal}
  {I : SchedInp P H} {pSite : PrivCoord → Torus3D H.L}
  {F : SeedFam P_priv I pSite} {A_pass : ℝ} {signOf : GlobalStageState H.L → Torus3D H.L → Bool}
  (D : RunLoc fun s : Fin H.m => sched F A_pass signOf s)

/-- The site to which failures of tile `k` are charged. -/
def chargeSite (I : SchedInp P H) (s : Fin H.m) (k : Fin (I.grid s).nT) : Torus3D H.L :=
  SiteOrd.firstSite ((I.grid s).tile k)

lemma chargeSite_mem (I : SchedInp P H) (s : Fin H.m) (k : Fin (I.grid s).nT) :
    chargeSite I s k ∈ (I.grid s).tile k := SiteOrd.firstSite_mem ((I.grid s).tile_nonempty k)

lemma tileOf_chargeSite (I : SchedInp P H) (s : Fin H.m) (k : Fin (I.grid s).nT) :
    (I.grid s).tileOf (chargeSite I s k) = k := (I.grid s).mem_tile.1 (chargeSite_mem I s k)

lemma chargeSite_mem_Qtest (I : SchedInp P H) (s : Fin H.m) (k : Fin (I.grid s).nT) (aux : Bool) :
    chargeSite I s k ∈ (I.cfg s k aux).Q_test := subset_enl _ _ (chargeSite_mem I s k)

/-- Cuts of the anchor of tile `k` of stage `s` on the stored run. -/
def runTileCuts (ω : FullOmega H.L H.m PrivCoord PrivVal) (s : Fin H.m) (k : Fin (I.grid s).nT) :
    Finset ℝ := tileCuts (D.sweep s) P.u P.v ω (runPair D P.u P.v ω s.val) k

/-- Tile `k` of stage `s` is rejected without alarm on the stored run at the energy `E`. -/
def RunRejected (ω : FullOmega H.L H.m PrivCoord PrivVal) (s : Fin H.m) (E : ℝ)
    (k : Fin (I.grid s).nT) : Prop := Rejected (D.sweep s) P.u P.v ω (runPair D P.u P.v ω s.val) E k

open Classical in
/-- **The numerical failure event of the sweep of stage `s + 1` at the site `y`.** -/
def ordFail (s : Fin H.m) (y : Torus3D H.L) : Finset (FullOmega H.L H.m PrivCoord PrivVal) :=
  Finset.univ.filter fun ω => y = chargeSite I s ((I.grid s).tileOf y) ∧
    ∃ E ∈ Set.Ioo P.u P.v, E ∉ runTileCuts D ω s ((I.grid s).tileOf y) ∧
      RunRejected D ω s E ((I.grid s).tileOf y)

variable (e1 e2 : ResetFun H) (S0 : ℝ → GlobalStageState H.L)
  (bad : FullOmega H.L H.m PrivCoord PrivVal → Finset ℝ)

/-- The exact run at the energy `E` along the stored decisions, at the start of stage `s + 1`. -/
abbrev exAt (E : ℝ) (s : Fin H.m) (ω : FullOmega H.L H.m PrivCoord PrivVal) : GlobalStageState H.L :=
  exState D P.u P.v e1 e2 (S0 E) E ω s.val

/-- Its reads before stage `s + 1`. -/
abbrev rdAt (E : ℝ) (s : Fin H.m) (ω : FullOmega H.L H.m PrivCoord PrivVal) :
    Finset (FullCoord H.L H.m PrivCoord) :=
  stReads F A_pass signOf D P.u P.v e1 e2 (S0 E) E ω s.val

/-- History cylinder of the sample before tile `k` of stage `s`, at the energy `E`. -/
def tileAtom (s : Fin H.m) (k : Fin (I.grid s).nT) (E : ℝ) (ω : FullOmega H.L H.m PrivCoord PrivVal) :
    Finset (FullOmega H.L H.m PrivCoord PrivVal) :=
  ownAtom F A_pass signOf s (D.sweep s) P.u P.v (exAt D e1 e2 S0 E s)
    (fun ω => runPair D P.u P.v ω s.val) (rdAt D e1 e2 S0 E s) E
    ((sched F A_pass signOf s).order.idxOf k) ω

/-- Failure of the first trial of tile `k` on the exact run at the energy `E`. -/
def tileFail (s : Fin H.m) (k : Fin (I.grid s).nT) (E : ℝ) :
    Finset (FullOmega H.L H.m PrivCoord PrivVal) :=
  posFail F A_pass signOf s (D.sweep s) P.u P.v (exAt D e1 e2 S0 E s)
    (fun ω => runPair D P.u P.v ω s.val) E ((sched F A_pass signOf s).order.idxOf k) k

/-- **Named input**: the stored decisions are sound on the exact run, off the cuts `bad`. -/
def ExSound : Prop :=
  ∀ ω (s : Fin H.m), ∀ E ∈ Set.Ioo P.u P.v, E ∉ bad ω →
    SoundPrefixes (sched F A_pass signOf s) ω
      (sweepDec (D.sweep s) P.u P.v ω (runPair D P.u P.v ω s.val) E) (exAt D e1 e2 S0 E s ω)

/-- **Named input, the numerical bound**: under the law which keeps the coordinates already read, the
first trial of every tile fails with probability at most `b s`. -/
def TrialFailBound (b : Fin H.m → ℝ) : Prop :=
  ∀ ω (s : Fin H.m), ∀ E ∈ Set.Ioo P.u P.v, E ∉ bad ω →
    ∀ j (hj : j < (sched F A_pass signOf s).order.length),
      let acc := runAcc F A_pass signOf D P.u P.v e1 e2 (S0 E) E s j ω
      (@tileP (histFeed ((sched F A_pass signOf s).cfg (sched F A_pass signOf s).order[j]) acc.st
          (histR0 F A_pass signOf s (runRd F A_pass signOf D P.u P.v e1 e2 (S0 E) E s j ω)
            (sched F A_pass signOf s).order[j]) acc.mass) P H _ _
          ((sched F A_pass signOf s).cfg (sched F A_pass signOf s).order[j])).eventProb
        (trialFailM ((sched F A_pass signOf s).cfg (sched F A_pass signOf s).order[j]) acc.st acc.mass
          (signOf acc.st) A_pass) ≤ b s

/-- All clearing cuts of all samples, and the cuts `bad` of all samples: a finite set. -/
def offSet : Finset ℝ :=
  Finset.univ.biUnion fun ω : FullOmega H.L H.m PrivCoord PrivVal => bad ω ∪
    Finset.univ.biUnion fun s : Fin H.m => Finset.univ.biUnion fun c =>
      ancCuts (clearLayer (D.clear s)) ω (midPair D P.u P.v ω s (runPair D P.u P.v ω s.val)).1
        (midPair D P.u P.v ω s (runPair D P.u P.v ω s.val)).2 c

variable {D e1 e2 S0 bad}

lemma off_bad {E : ℝ} (h : E ∉ offSet D bad) (ω : FullOmega H.L H.m PrivCoord PrivVal) : E ∉ bad ω :=
  fun hb => h (Finset.mem_biUnion.2 ⟨ω, Finset.mem_univ _, Finset.mem_union_left _ hb⟩)

lemma off_good {E : ℝ} (h : E ∉ offSet D bad) (s : ℕ) (ω : FullOmega H.L H.m PrivCoord PrivVal) :
    ClearGood D P.u P.v E s ω := fun s' _ _ c hc =>
  h (Finset.mem_biUnion.2 ⟨ω, Finset.mem_univ _, Finset.mem_union_right _
    (Finset.mem_biUnion.2 ⟨s', Finset.mem_univ _, Finset.mem_biUnion.2 ⟨c, Finset.mem_univ _, hc⟩⟩)⟩)

variable (hD : RunLocOK D P.u P.v) (hη : ∀ s ω, (D.clear s).η ω = fullOmegaTrueSign ω)
  (h0 : ∀ ω, ∀ E ∈ Set.Ioo P.u P.v, E ∉ bad ω →
    HasRec (S0 E) (fun x => ⟨eraseExact (D.r0 E x), 1, false⟩))

lemma idx_lt (s : Fin H.m) (k : Fin (I.grid s).nT) :
    (sched F A_pass signOf s).order.idxOf k < (sched F A_pass signOf s).order.length :=
  List.idxOf_lt_length_iff.2 ((sched_valid F A_pass signOf s).order_mem k)

include hD hη h0

/-- On a history cylinder the cell of the energy and the cylinder do not change. -/
theorem tileAtom_const {s : Fin H.m} {k : Fin (I.grid s).nT} {E : ℝ} (hE : E ∈ Set.Ioo P.u P.v)
    (hoff : E ∉ offSet D bad) {ω ω' : FullOmega H.L H.m PrivCoord PrivVal}
    (hω : ω' ∈ tileAtom D e1 e2 S0 s k E ω) :
    cellOf (runTileCuts D ω' s k) E = cellOf (runTileCuts D ω s k) E ∧
      tileAtom D e1 e2 S0 s k E ω' = tileAtom D e1 e2 S0 s k E ω := by
  have hent := entryConst_run (e1 := e1) (e2 := e2) hD hE hη (h0 ω E hE (off_bad hoff ω)) s.val
  have h0E := h0 ω E hE (off_bad hoff ω)
  have hst := fun ω => exState_storedEq (e1 := e1) (e2 := e2) hD h0E ω s
  have hg := off_good hoff s.val ω
  refine ⟨?_, ownAtom_const P.u P.v (hD.sweep s) hent hst hg hω⟩
  have h1 := (sched_prestate_const (hD.sweep s) P.u P.v (hent.node ω) (hent.node ω')
    (hent.same ω hg ω' (histCyl_anti (sub_runHist F A_pass signOf s ω _ _ _ _) hω)) (hst ω)
    (idx_lt s k).le hω).1
  exact (ancCuts_cell (hD.sweep s) k
    (sweepPre_const (hD.sweep s) P.u P.v ω (hent.node ω) _ (idx_lt s k).le)
    (sweepPre_const (hD.sweep s) P.u P.v ω' (hent.node ω') _ (idx_lt s k).le) h1 _).symm

/-- **The conditional bound on one history cylinder.** -/
theorem tileFail_le (hsnd : ExSound D e1 e2 S0 bad)
    {b : Fin H.m → ℝ} (hb : TrialFailBound D e1 e2 S0 bad b) {s : Fin H.m} (k : Fin (I.grid s).nT)
    {E : ℝ} (hE : E ∈ Set.Ioo P.u P.v) (hoff : E ∉ offSet D bad)
    (ω : FullOmega H.L H.m PrivCoord PrivVal) :
    (fullProductSpace H.L P.q P.hq0 P.hq_lt1 H.m PrivCoord PrivVal P_priv).eventProb
        (tileAtom D e1 e2 S0 s k E ω ∩ tileFail D e1 e2 S0 s k E) ≤
      b s * (fullProductSpace H.L P.q P.hq0 P.hq_lt1 H.m PrivCoord PrivVal P_priv).eventProb
        (tileAtom D e1 e2 S0 s k E ω) := by
  have ha : ∀ (s' : Fin H.m) (n : ℕ), AlarmGood F A_pass signOf D P.u P.v e1 e2 (S0 E) E s' n ω :=
    fun s' _ i hi _ ha => ((hsnd ω s' E hE (off_bad hoff ω) i hi).accept_outer ha).no_alarm
  have h := runFail_cyl_le hD hE hη (h0 ω E hE (off_bad hoff ω)) s _ (idx_lt s k) ω
    ⟨off_good hoff s.val ω, fun s' _ => ha s' _, ha s _⟩ (hb ω s E hE (off_bad hoff ω) _ (idx_lt s k))
  have hk : (sched F A_pass signOf s).order[(sched F A_pass signOf s).order.idxOf k]'(idx_lt s k) = k :=
    List.getElem_idxOf (idx_lt s k)
  rw [hk] at h
  exact h

omit hη in
/-- A stored rejection is a failure of the exact run. -/
theorem tileFail_of_rejected (hsnd : ExSound D e1 e2 S0 bad) {s : Fin H.m} {k : Fin (I.grid s).nT}
    {E : ℝ} (hE : E ∈ Set.Ioo P.u P.v) (hoff : E ∉ offSet D bad)
    {ω : FullOmega H.L H.m PrivCoord PrivVal} (h : RunRejected D ω s E k) :
    ω ∈ tileFail D e1 e2 S0 s k E := by
  refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
  have hj := idx_lt (F := F) (A_pass := A_pass) (signOf := signOf) s k
  have hk : (sched F A_pass signOf s).order[(sched F A_pass signOf s).order.idxOf k] = k :=
    List.getElem_idxOf hj
  have h1 := trialFail_of_rejected (sched_valid F A_pass signOf s) (hD.sweep s)
    (exState_storedEq (e1 := e1) (e2 := e2) hD (h0 ω E hE (off_bad hoff ω)) ω s) (hsnd ω s E hE (off_bad hoff ω)) hj
    (by rw [hk]; exact h)
  rw [hk] at h1
  exact h1

/-- **Cylinder clause of the sweep contract for `ordFail`.**  `N ω` is any number at least the number
of cells of the anchor of the tile of `y`. -/
theorem ordFail_cyl (hsnd : ExSound D e1 e2 S0 bad)
    {b : Fin H.m → ℝ} (hb : TrialFailBound D e1 e2 S0 bad b) (s : Fin H.m) (hb0 : 0 ≤ b s)
    (y : Torus3D H.L) (N : FullOmega H.L H.m PrivCoord PrivVal → ℕ)
    (hN : ∀ ω, Replay.cellCount (runTileCuts D ω s ((I.grid s).tileOf y)) ≤ N ω) :
    ∃ (α : Type) (_ : Fintype α) (A : Finset α)
      (C Fail : α → Finset (FullOmega H.L H.m PrivCoord PrivVal)),
      (∀ ω, (A.filter fun a => ω ∈ C a).card = N ω) ∧
      (∀ a ∈ A, (fullProductSpace H.L P.q P.hq0 P.hq_lt1 H.m PrivCoord PrivVal P_priv).eventProb (Fail a) ≤
        b s * (fullProductSpace H.L P.q P.hq0 P.hq_lt1 H.m PrivCoord PrivVal P_priv).eventProb (C a)) ∧
      ordFail D s y ⊆ A.biUnion Fail := by
  classical
  set k := (I.grid s).tileOf y with hk
  let U := offSet D bad
  let pt : Set ℝ → ℝ := cellPt P.u P.v U
  let S := fun ω => runTileCuts D ω s k
  let idx : FullOmega H.L H.m PrivCoord PrivVal → ℝ → Set ℝ × Finset (FullOmega H.L H.m PrivCoord PrivVal) :=
    fun ω e => (cellOf (S ω) e, tileAtom D e1 e2 S0 s k (pt (cellOf (S ω) e)) ω)
  let T : Finset (Set ℝ × Finset (FullOmega H.L H.m PrivCoord PrivVal)) :=
    Finset.univ.biUnion fun ω =>
      ((cutReps (S ω)).filter fun e => ∃ E ∈ Set.Ioo P.u P.v, E ∉ S ω ∧ Replay.sameCell (S ω) E e).image
        (idx ω)
  have hT : ∀ a ∈ T, ∃ ω E, E ∈ Set.Ioo P.u P.v ∧ E ∉ S ω ∧ a = idx ω E := by
    intro a ha
    obtain ⟨ω, _, ha⟩ := Finset.mem_biUnion.1 ha
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 ha
    obtain ⟨_, E, hE, hES, hs⟩ := Finset.mem_filter.1 he
    refine ⟨ω, E, hE, hES, ?_⟩
    change (_, _) = (_, _)
    rw [cellOf_eq_of_sameCell hs]
  refine cover_pad T (fun a => a.2) (fun a => a.2 ∩ tileFail D e1 e2 S0 s k (pt a.1)) N
    (fun ω => ?_) _ hb0 (fun A => Replay.FiniteProductSpace.eventProb_nonneg _ A)
    (by simp [Replay.FiniteProductSpace.eventProb]) (fun a ha => ?_) fun ω hω => ?_
  · -- one pair per cell
    refine le_trans ?_ (hN ω)
    refine (Finset.card_le_card (t := (cutReps (S ω)).image (idx ω)) fun a ha => ?_).trans
      (Finset.card_image_le.trans (cutReps_card_le _))
    obtain ⟨haT, haω⟩ := Finset.mem_filter.1 ha
    obtain ⟨ω₀, E, hE, hES, rfl⟩ := hT a haT
    obtain ⟨q1, q2, q3⟩ := cellPt_spec hE hES U
    obtain ⟨c1, c2⟩ := tileAtom_const hD hη h0 q2 q3 haω
    obtain ⟨e, he, hs⟩ := exists_cutRep (S ω) (pt (cellOf (S ω₀) E))
    have h1 : cellOf (S ω) e = cellOf (S ω₀) E :=
      ((cellOf_eq_of_sameCell hs).symm.trans c1).trans (cellOf_eq_of_sameCell q1).symm
    refine Finset.mem_image.2 ⟨e, he, ?_⟩
    change (_, _) = (_, _)
    rw [h1]
    exact Prod.ext rfl c2
  · obtain ⟨ω₀, E, hE, hES, rfl⟩ := hT a ha
    obtain ⟨_, q2, q3⟩ := cellPt_spec hE hES U
    exact tileFail_le hD hη h0 hsnd hb k q2 q3 ω₀
  · obtain ⟨_, E, hE, hES, hr⟩ := (Finset.mem_filter.1 hω).2
    obtain ⟨q1, q2, q3⟩ := cellPt_spec hE hES U
    obtain ⟨e, he, hs⟩ := exists_cutRep (S ω) E
    refine ⟨idx ω e, Finset.mem_biUnion.2 ⟨ω, Finset.mem_univ _, Finset.mem_image_of_mem _
      (Finset.mem_filter.2 ⟨he, E, hE, hES, hs⟩)⟩, ?_⟩
    have h1 : cellOf (S ω) e = cellOf (S ω) E := (cellOf_eq_of_sameCell hs).symm
    change ω ∈ tileAtom D e1 e2 S0 s k (pt (cellOf (S ω) e)) ω ∩
      tileFail D e1 e2 S0 s k (pt (cellOf (S ω) e))
    rw [h1]
    exact Finset.mem_inter.2 ⟨self_mem_histCyl ω _, tileFail_of_rejected hD h0 hsnd q2 q3
      ((rejected_const (sched_valid F A_pass signOf s) (hD.sweep s) (runPair_const ω hD s.val) q1).1 hr)⟩

end Run

end

end Anderson3D.GapCGlue
