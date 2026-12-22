import Anderson3D.GapLocTile

/-!
# Replay locality: the stored sweep and the first reset

* `tileLayer`: tile `k` as a `LayerStep`.  Its anchor `anc k` collects the cuts of the box `B k`, adds
  the cuts `tsub k` and takes the decision `locDecision` at the representative energy.
* `sweepPre`: cuts and stored records before the `j`-th tile; `sweepDec`: the decisions.
* `storedEq_prefix`: the exact sweep `prefixAccM` with the decisions `sweepDec` has the records of
  `sweepPre` at every energy and every prefix.
* `resetLayer`: guard promotion and a stored reset; `updateActiveR_stored`: the exact state after
  `sweepEndM` and `updateActiveR` has its records.
-/

namespace Anderson3D.GapLoc

open scoped BigOperators
open Anderson3D Anderson3D.StageState Anderson3D.OrdinaryTile Anderson3D.GapA.Exec
open Anderson3D.SweepReset
open AndersonTools

noncomputable section

/-- Placeholder stored record. -/
def voidRec : SRec := ⟨voidSite, 0, false⟩

/-- One step on a pair (cuts, records). -/
def stepPair {Ω X R : Type} [DecidableEq X] (L : LayerStep Ω X R) (u v : ℝ) (ω : Ω)
    (p : (X → Finset ℝ) × (ℝ → X → R)) : (X → Finset ℝ) × (ℝ → X → R) :=
  (stepCuts L ω p.1 p.2, stepRec L u v ω p.1 p.2)

variable {P : ScaleParams} {H : HorizonConfig P} {Ω : Type} {s : ℕ}

/-! ## 1. Data of the stored sweep -/

/-- Sign rule, boxes, anchors and cuts of the stored sweep. -/
structure SweepLoc (sch : SweepSchedule P H Ω s) where
  /-- saved sign as a function of the stored field `a` -/
  sg : ℝ → Bool
  /-- box of a tile -/
  B : Fin sch.nT → Finset (Torus3D H.L)
  /-- anchor of a tile -/
  anc : Fin sch.nT → Torus3D H.L
  /-- cuts added by a tile inside a cell of its box data -/
  tsub : Fin sch.nT → (Torus3D H.L → SRec) → Set ℝ → Finset ℝ

/-- Validity of the data of the stored sweep. -/
structure SweepLocOK {sch : SweepSchedule P H Ω s} (D : SweepLoc sch) : Prop where
  sign : ∀ st v, sch.signOf st v = D.sg (st.site v).a
  box : ∀ k, BoxOK sch k (D.B k)
  anc : ∀ k, D.anc k ∈ D.B k
  tsub : ∀ k r r', (∀ y ∈ D.B k, r y = r' y) → D.tsub k r = D.tsub k r'

/-- Decision and new records of tile `k` at the energy `e`. -/
def tileRes {sch : SweepSchedule P H Ω s} (D : SweepLoc sch) (k : Fin sch.nT) (ω : Ω)
    (r : Torus3D H.L → SRec) (e : ℝ) : TileDecision sch k × (Torus3D H.L → SRec) :=
  (tileDec sch D.sg k (D.B k) e r ω, fun i =>
    if i ∈ D.B k then tileOut sch D.sg k (D.B k) e r ω (tileDec sch D.sg k (D.B k) e r ω) i
    else voidRec)

/-- Tile `k` as a layer step. -/
def tileLayer {sch : SweepSchedule P H Ω s} (D : SweepLoc sch) (k : Fin sch.nT) :
    LayerStep Ω (Torus3D H.L) SRec where
  D := TileDecision sch k × (Torus3D H.L → SRec)
  nb c := if c = D.anc k then D.B k else {c}
  sub c _ r K := if c = D.anc k then D.tsub k r K else ∅
  dec c ω r _ e :=
    if c = D.anc k then tileRes D k ω r e else (⟨false, none⟩, fun _ => voidRec)
  nb' x := if x ∈ (sch.cfg k).Q_test then {D.anc k} else {x}
  out x _ r d := if x ∈ (sch.cfg k).Q_test then (d (D.anc k)).2 x else r x

/-! ## 2. The step reads only the box -/

lemma locRun_congr {l : ℕ} (T : TileConfig P H s l) (B : Finset (Torus3D H.L)) (E : ℝ)
    {rec rec' : Torus3D H.L → SiteData} {m m' : Torus3D H.L → ℝ} {σ σ' : Torus3D H.L → Bool}
    (h : ∀ i ∈ B, rec i = rec' i) (hm : ∀ i ∈ B, m i = m' i) (hσ : ∀ i ∈ B, σ i = σ' i)
    (A_pass : ℝ) (n : ℕ) (ω : TileOmega P H T) :
    locRun T B E rec m σ A_pass n ω = locRun T B E rec' m' σ' A_pass n ω := by
  rw [locRun_eq_iterFree, locRun_eq_iterFree, locInit_congr T B E h hm hσ]

lemma rejectRec_congr {Q B : Finset (Torus3D H.L)} {rec rec' : Torus3D H.L → SiteData}
    (h : ∀ i ∈ B, rec i = rec' i) : ∀ i ∈ B, rejectRec Q rec i = rejectRec Q rec' i := fun i hi => by
  unfold rejectRec; rw [h i hi]

open Classical in
/-- The first admissible retry seed for a family of tests. -/
def pickSeed {l : ℕ} (T : TileConfig P H s l) (q : AuxSeed T → Prop) : Option (TileOmega P H T) :=
  if hex : ∃ sd, q sd then some (auxOmega _ (SweepCommit.firstAdmissibleAuxSeed q hex)) else none

lemma tileDec_eq (sch : SweepSchedule P H Ω s) (sg : ℝ → Bool) (k : Fin sch.nT)
    (B : Finset (Torus3D H.L)) (e : ℝ) (r : Torus3D H.L → SRec) (ω : Ω) :
    tileDec sch sg k B e r ω =
      ⟨open Classical in decide (MidBound (sch.cfg k) sch.A_pass fun n => locRun (sch.cfg k) B e
          (fun i => (r i).site) (fun i => (r i).mass) (fun i => sg (r i).site.a) sch.A_pass n
          (sch.seed k ω)),
        pickSeed (sch.retryCfg k) fun sd => MidBound (sch.retryCfg k) sch.A_pass fun n =>
          locRun (sch.retryCfg k) B e (rejectRec (sch.cfg k).Q_test fun i => (r i).site)
            (fun i => (r i).mass) (fun i => sg (r i).site.a) sch.A_pass n (auxOmega _ sd)⟩ := rfl

lemma tileDec_congr (sch : SweepSchedule P H Ω s) (sg : ℝ → Bool) (k : Fin sch.nT)
    (B : Finset (Torus3D H.L)) (e : ℝ) {r r' : Torus3D H.L → SRec} (h : ∀ i ∈ B, r i = r' i) (ω : Ω) :
    tileDec sch sg k B e r ω = tileDec sch sg k B e r' ω := by
  have h1 : ∀ i ∈ B, (r i).site = (r' i).site := fun i hi => by rw [h i hi]
  have h2 : ∀ i ∈ B, (r i).mass = (r' i).mass := fun i hi => by rw [h i hi]
  have h3 : ∀ i ∈ B, sg (r i).site.a = sg (r' i).site.a := fun i hi => by rw [h i hi]
  have e1 : (fun n => locRun (sch.cfg k) B e (fun i => (r i).site) (fun i => (r i).mass)
      (fun i => sg (r i).site.a) sch.A_pass n (sch.seed k ω)) = fun n => locRun (sch.cfg k) B e
      (fun i => (r' i).site) (fun i => (r' i).mass) (fun i => sg (r' i).site.a) sch.A_pass n
      (sch.seed k ω) := funext fun n => locRun_congr _ B e h1 h2 h3 _ n _
  have e3 : (fun sd : AuxSeed (sch.retryCfg k) => MidBound (sch.retryCfg k) sch.A_pass fun n =>
      locRun (sch.retryCfg k) B e (rejectRec (sch.cfg k).Q_test fun i => (r i).site)
        (fun i => (r i).mass) (fun i => sg (r i).site.a) sch.A_pass n (auxOmega _ sd)) =
      fun sd => MidBound (sch.retryCfg k) sch.A_pass fun n =>
        locRun (sch.retryCfg k) B e (rejectRec (sch.cfg k).Q_test fun i => (r' i).site)
        (fun i => (r' i).mass) (fun i => sg (r' i).site.a) sch.A_pass n (auxOmega _ sd) :=
    funext fun sd => congrArg _
      (funext fun n => locRun_congr _ B e (rejectRec_congr h1) h2 h3 _ n _)
  rw [tileDec_eq, tileDec_eq, e1, e3]

lemma tileOut_congr (sch : SweepSchedule P H Ω s) (sg : ℝ → Bool) (k : Fin sch.nT)
    {B : Finset (Torus3D H.L)} (e : ℝ) {r r' : Torus3D H.L → SRec} (h : ∀ i ∈ B, r i = r' i) (ω : Ω)
    (d : TileDecision sch k) {i : Torus3D H.L} (hi : i ∈ B) :
    tileOut sch sg k B e r ω d i = tileOut sch sg k B e r' ω d i := by
  have h1 : ∀ i ∈ B, (r i).site = (r' i).site := fun i hi => by rw [h i hi]
  have h2 : ∀ i ∈ B, (r i).mass = (r' i).mass := fun i hi => by rw [h i hi]
  have h3 : ∀ i ∈ B, sg (r i).site.a = sg (r' i).site.a := fun i hi => by rw [h i hi]
  have h4 : locState B s (H.clock s) (H.clock 0) e (fun i => (r i).site) =
      locState B s (H.clock s) (H.clock 0) e fun i => (r' i).site := by
    unfold locState; congr 1; funext j; split_ifs with hj
    · exact congrArg (fun d : SiteData => { d with rExact := d.rStored }) (h1 j hj)
    · rfl
  unfold tileOut
  cases d.accept
  · cases d.retry with
    | none => simp only [Bool.false_eq_true, ↓reduceIte]; rw [rejectRec_congr h1 i hi, h i hi]
    | some ω' =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [locRun_congr _ B e (rejectRec_congr h1) h2 h3, h i hi]
  · simp only [↓reduceIte]
    rw [locRun_congr _ B e h1 h2 h3, h4, h i hi]

lemma tileRes_congr {sch : SweepSchedule P H Ω s} (D : SweepLoc sch) (k : Fin sch.nT) (ω : Ω)
    {r r' : Torus3D H.L → SRec} (h : ∀ i ∈ D.B k, r i = r' i) (e : ℝ) :
    tileRes D k ω r e = tileRes D k ω r' e := by
  unfold tileRes
  rw [tileDec_congr sch D.sg k (D.B k) e h ω]
  refine Prod.ext rfl (funext fun i => ?_)
  dsimp only
  split_ifs with hi
  · exact tileOut_congr sch D.sg k e h ω _ hi
  · rfl

theorem tileLayer_reads {sch : SweepSchedule P H Ω s} {D : SweepLoc sch} (hD : SweepLocOK D)
    (k : Fin sch.nT) : StepReads (tileLayer D k) where
  self c := by
    change c ∈ if c = D.anc k then D.B k else {c}
    split_ifs with h
    · rw [h]; exact hD.anc k
    · exact Finset.mem_singleton_self c
  sub c ω r r' h := by
    change (∀ y ∈ if c = D.anc k then D.B k else {c}, r y = r' y) at h
    funext K
    change (if c = D.anc k then D.tsub k r K else ∅) = if c = D.anc k then D.tsub k r' K else ∅
    split_ifs with hc
    · rw [ite_eq_left hc] at h; rw [hD.tsub k r r' h]
    · rfl
  dec c ω r r' h := by
    change (∀ y ∈ if c = D.anc k then D.B k else {c}, r y = r' y) at h
    funext K e
    change (if c = D.anc k then tileRes D k ω r e else (⟨false, none⟩, fun _ => voidRec)) =
      if c = D.anc k then tileRes D k ω r' e else (⟨false, none⟩, fun _ => voidRec)
    split_ifs with hc
    · rw [ite_eq_left hc] at h; exact tileRes_congr D k ω h e
    · rfl
  out x ω r r' d d' h h' := by
    have h1 : ∀ y ∈ (if x ∈ (sch.cfg k).Q_test then {D.anc k} else {x} : Finset (Torus3D H.L)),
        r y = r' y := h
    have h2 : ∀ y ∈ (if x ∈ (sch.cfg k).Q_test then {D.anc k} else {x} : Finset (Torus3D H.L)),
        d y = d' y := h'
    change (if x ∈ (sch.cfg k).Q_test then (d (D.anc k)).2 x else r x) =
      if x ∈ (sch.cfg k).Q_test then (d' (D.anc k)).2 x else r' x
    split_ifs with hx
    · rw [ite_eq_left hx] at h2; rw [h2 (D.anc k) (Finset.mem_singleton_self _)]
    · rw [ite_eq_right hx] at h1; exact h1 _ (Finset.mem_singleton_self _)

/-! ## 3. The stored sweep -/

/-- Cuts and stored records before the `j`-th tile of the processing order. -/
def sweepPre {sch : SweepSchedule P H Ω s} (D : SweepLoc sch) (u v : ℝ) (ω : Ω)
    (p0 : (Torus3D H.L → Finset ℝ) × (ℝ → Torus3D H.L → SRec)) (j : ℕ) :
    (Torus3D H.L → Finset ℝ) × (ℝ → Torus3D H.L → SRec) :=
  (sch.order.take j).foldl (fun p k => stepPair (tileLayer D k) u v ω p) p0

lemma sweepPre_succ {sch : SweepSchedule P H Ω s} (D : SweepLoc sch) (u v : ℝ) (ω : Ω)
    (p0 : (Torus3D H.L → Finset ℝ) × (ℝ → Torus3D H.L → SRec)) (j : ℕ) (hj : j < sch.order.length) :
    sweepPre D u v ω p0 (j + 1) = stepPair (tileLayer D sch.order[j]) u v ω (sweepPre D u v ω p0 j) := by
  unfold sweepPre
  rw [List.take_add_one, List.foldl_append, List.getElem?_eq_getElem hj]
  rfl

/-- Representative energy used by tile `k` at the energy `E`. -/
def sweepRep {sch : SweepSchedule P H Ω s} (D : SweepLoc sch) (u v : ℝ) (ω : Ω)
    (p0 : (Torus3D H.L → Finset ℝ) × (ℝ → Torus3D H.L → SRec)) (E : ℝ) (k : Fin sch.nT) : ℝ :=
  ancRep (tileLayer D k) u v ω (sweepPre D u v ω p0 (sch.order.idxOf k)).1
    (sweepPre D u v ω p0 (sch.order.idxOf k)).2 E (D.anc k)

/-- **Decisions of the stored sweep** at the energy `E`. -/
def sweepDec {sch : SweepSchedule P H Ω s} (D : SweepLoc sch) (u v : ℝ) (ω : Ω)
    (p0 : (Torus3D H.L → Finset ℝ) × (ℝ → Torus3D H.L → SRec)) (E : ℝ) (k : Fin sch.nT) :
    TileDecision sch k :=
  tileDec sch D.sg k (D.B k) (sweepRep D u v ω p0 E k)
    ((sweepPre D u v ω p0 (sch.order.idxOf k)).2 E) ω

lemma stepRec_tileLayer {sch : SweepSchedule P H Ω s} {D : SweepLoc sch} (hD : SweepLocOK D)
    (k : Fin sch.nT) (u v : ℝ) (ω : Ω) (C : Torus3D H.L → Finset ℝ) (r : ℝ → Torus3D H.L → SRec)
    (E : ℝ) (i : Torus3D H.L) :
    let e := ancRep (tileLayer D k) u v ω C r E (D.anc k)
    stepRec (tileLayer D k) u v ω C r E i =
      tileNext sch D.sg k (D.B k) e (r E) ω (tileDec sch D.sg k (D.B k) e (r E) ω) i := by
  intro e
  have hdec : ancDec (tileLayer D k) u v ω C r E (D.anc k) =
      tileRes D k ω (r E) e :=
    ite_eq_left (c := D.anc k = D.anc k) rfl
  change (if i ∈ (sch.cfg k).Q_test then (ancDec (tileLayer D k) u v ω C r E (D.anc k)).2 i else r E i) = _
  unfold tileNext
  split_ifs with hi
  · rw [hdec]; exact ite_eq_left ((hD.box k).test hi)
  · rfl

/-- **The exact sweep has the stored records**, at every energy and every prefix. -/
theorem storedEq_prefix {sch : SweepSchedule P H Ω s} (hnd : sch.order.Nodup) {D : SweepLoc sch}
    (hD : SweepLocOK D) (u v : ℝ) (ω : Ω)
    (p0 : (Torus3D H.L → Finset ℝ) × (ℝ → Torus3D H.L → SRec)) (E : ℝ) (st0 : GlobalStageState H.L)
    (h0 : StoredEq sch (SweepAccM.init sch.nT st0) (p0.2 E)) (j : ℕ) (hj : j ≤ sch.order.length) :
    StoredEq sch (prefixAccM sch ω (sweepDec D u v ω p0 E) st0 j) ((sweepPre D u v ω p0 j).2 E) := by
  induction j with
  | zero => exact h0
  | succ j ih =>
    have hidx : sch.order.idxOf sch.order[j] = j := hnd.idxOf_getElem j hj
    rw [prefixAccM_succ sch ω _ st0 j hj, sweepPre_succ D u v ω p0 j hj]
    have h1 := storedEq_tileStep hD.sign (hD.box sch.order[j]) (sweepRep D u v ω p0 E sch.order[j]) ω
      (ih (by omega)) (sweepDec D u v ω p0 E sch.order[j])
    have h2 : (stepPair (tileLayer D sch.order[j]) u v ω (sweepPre D u v ω p0 j)).2 E = _ :=
      funext fun i => stepRec_tileLayer hD sch.order[j] u v ω (sweepPre D u v ω p0 j).1
        (sweepPre D u v ω p0 j).2 E i
    rw [h2]
    unfold sweepDec sweepRep at h1 ⊢
    rw [hidx] at h1 ⊢
    exact h1

/-- **(R1) for the sweep.** -/
theorem sweepPre_const {sch : SweepSchedule P H Ω s} {D : SweepLoc sch} (hD : SweepLocOK D) (u v : ℝ)
    (ω : Ω) {p0 : (Torus3D H.L → Finset ℝ) × (ℝ → Torus3D H.L → SRec)} (h0 : NodeConst p0.1 p0.2)
    (j : ℕ) (hj : j ≤ sch.order.length) :
    NodeConst (sweepPre D u v ω p0 j).1 (sweepPre D u v ω p0 j).2 := by
  induction j with
  | zero => exact h0
  | succ j ih =>
    rw [sweepPre_succ D u v ω p0 j hj]
    exact nodeConst_step (tileLayer_reads hD _) (ih (by omega))

/-! ## 4. Guard promotion and a stored reset -/

/-- Record at the end of the sweep: guards become pending, masses and guard flags are reset. -/
def promote (q : SRec) : SRec :=
  ⟨if q.guard = true ∧ q.site.kind ≠ .terminal then { q.site with pending := true } else q.site, 1, false⟩

theorem sweepEndM_stored {sch : SweepSchedule P H Ω s} (ω : Ω) (d : ∀ k, TileDecision sch k)
    (st0 : GlobalStageState H.L) {r : Torus3D H.L → SRec}
    (h : StoredEq sch (prefixAccM sch ω d st0 sch.order.length) r) (i : Torus3D H.L) :
    eraseExact ((sweepEndM sch ω d st0).site i) = eraseExact (promote (r i)).site := by
  rw [prefixAccM_length] at h
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := eraseExact_eq_iff.mp (h.site i)
  unfold sweepEndM markPending promote
  dsimp only
  have hiff : (i ∈ (sweepRunM sch ω d st0).guards ∧ ((sweepRunM sch ω d st0).st.site i).kind ≠ .terminal) ↔
      ((r i).guard = true ∧ (r i).site.kind ≠ .terminal) := by rw [h.guard i, h1]
  by_cases hc : (r i).guard = true ∧ (r i).site.kind ≠ .terminal
  · rw [ite_eq_left (hiff.mpr hc), ite_eq_left hc]
    exact eraseExact_eq_iff.mpr ⟨h1, h2, h3, h4, rfl, h6⟩
  · rw [ite_eq_right fun h' => hc (hiff.mp h'), ite_eq_right hc]; exact h.site i

/-- New stored value of an active site. -/
def putR (q : SRec) (z : ℂ) : SRec :=
  if q.site.kind = .terminal then q else { q with site := { q.site with rStored := z } }

/-- **A stored reset as a layer step.**  `f` is applied to the records first (guard promotion for the
first reset); the anchor of `x` is `x` itself, `Nb x` contains the range of the iteration, `rsub` are
the cuts and `rval x` the value computed from the records in `Nb x` at the representative energy. -/
def resetLayer {X : Type} (f : SRec → SRec) (Nb : X → Finset X)
    (rsub : X → (X → SRec) → Set ℝ → Finset ℝ) (rval : X → (X → SRec) → ℝ → ℂ) :
    LayerStep Ω X SRec where
  D := ℂ
  nb := Nb
  sub x _ r K := rsub x (fun y => f (r y)) K
  dec x _ r _ e := rval x (fun y => f (r y)) e
  nb' x := {x}
  out x _ r d := putR (f (r x)) (d x)

theorem resetLayer_reads {X : Type} (f : SRec → SRec) {Nb : X → Finset X}
    {rsub : X → (X → SRec) → Set ℝ → Finset ℝ} {rval : X → (X → SRec) → ℝ → ℂ}
    (hself : ∀ x, x ∈ Nb x) (hsub : ∀ x r r', (∀ y ∈ Nb x, r y = r' y) → rsub x r = rsub x r')
    (hval : ∀ x r r', (∀ y ∈ Nb x, r y = r' y) → rval x r = rval x r') :
    StepReads (resetLayer (Ω := Ω) f Nb rsub rval) where
  self := hself
  sub x ω r r' h := hsub x _ _ fun y hy => congrArg f (h y hy)
  dec x ω r r' h := by
    funext K e
    exact congrFun (hval x _ _ fun y hy => congrArg f (h y hy)) e
  out x ω r r' d d' h h' := by
    change putR (f (r x)) (d x) = putR (f (r' x)) (d' x)
    rw [h x (Finset.mem_singleton_self x), h' x (Finset.mem_singleton_self x)]

/-- **An exact state with the records `r` keeps them through `updateActiveR`**, if its stored vector is
`z` on the active set. -/
theorem updateActiveR_stored (st : GlobalStageState H.L) (rE rS : {i // i ∈ st.activeSet} → ℂ)
    {r : Torus3D H.L → SRec} (h : ∀ i, eraseExact (st.site i) = eraseExact (r i).site)
    (z : Torus3D H.L → ℂ) (hz : ∀ i, rS i = z i.1) (i : Torus3D H.L) :
    eraseExact ((updateActiveR st rE rS).site i) = eraseExact (putR (r i) (z i)).site := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := eraseExact_eq_iff.mp (h i)
  unfold updateActiveR putR
  dsimp only
  by_cases hk : (r i).site.kind = .terminal
  · have hn : i ∉ st.activeSet := fun h' => (Finset.mem_filter.mp h').2 (h1.trans hk)
    rw [ite_eq_left hk]
    exact eraseExact_eq_iff.mpr ⟨h1, h2, h3, (dite_eq_right hn).trans h4, h5, h6⟩
  · have ha : i ∈ st.activeSet := Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h' => hk (h1.symm.trans h')⟩
    rw [ite_eq_right hk]
    exact eraseExact_eq_iff.mpr ⟨h1, h2, h3, (dite_eq_left ha).trans (hz ⟨i, ha⟩), h5, h6⟩

end

end Anderson3D.GapLoc
