import Anderson3D.GapAExec2Conc
import Anderson3D.GapLocRun
import Anderson3D.GapALegalSweep

/-!
# Part A: the execution which follows the stored run

`storedExec RL rad`: decisions `sweepDec` of the stored sweep started from the stored boundary data
`runPair` of the sample, stored reset vector `mid1Val`, and as new cuts all node cuts after the first
reset (`midCutsAll`) and the terminal poles of the stored records in every cell of these (`endPoles`).
None of these reads the entering family.  The poles are cuts of the family only, not of a node.

* `dataConst_storedExec`: `DataConst`, from `RunLocOK` alone.
* `RecQ`, `RecQm`: family clauses "the exact state carries the stored records and the node cuts are
  among the cuts", at a stage boundary and after the first reset; `recQm_next`: the execution maps the
  first to the second; `termBlock_storedExec`: off the new cuts the terminal block at the sweep end is
  invertible; `recQ_of_noclear`: at a stage without clearing the second is the next first.
-/

namespace Anderson3D.GapA.Exec

open scoped BigOperators
open Anderson3D Anderson3D.StageState Anderson3D.OrdinaryTile Anderson3D.SweepReset
open Anderson3D.Multiscale Anderson3D.GapLoc
open Anderson3D.Multiscale.MasterRepair3 (FamPred)
open AndersonTools

noncomputable section

variable {P : ScaleParams} {H : HorizonConfig P} {PrivCoord : Type} {PrivVal : PrivCoord → Type}
  {sch : (s : Fin H.m) → SweepSchedule P H (FullOmega H.L H.m PrivCoord PrivVal) s.val}

/-! ## 1. Node cuts only grow -/

section Mono

variable {Ω : Type} {s : ℕ} {sc : SweepSchedule P H Ω s} {D : SweepLoc sc}

lemma tileLayer_cuts_mono (hD : SweepLocOK D) (k : Fin sc.nT) (ω : Ω) (C : Torus3D H.L → Finset ℝ)
    (r : ℝ → Torus3D H.L → SRec) (x : Torus3D H.L) : C x ⊆ stepCuts (tileLayer D k) ω C r x := by
  by_cases hx : x ∈ (sc.cfg k).Q_test
  · have h1 : D.anc k ∈ (tileLayer D k).nb' x := by
      change D.anc k ∈ if x ∈ (sc.cfg k).Q_test then {D.anc k} else ({x} : Finset _)
      rw [ite_eq_left hx]; exact Finset.mem_singleton_self _
    have h2 : x ∈ (tileLayer D k).nb (D.anc k) := by
      change x ∈ if D.anc k = D.anc k then D.B k else {D.anc k}
      rw [ite_eq_left rfl]; exact (hD.box k).test hx
    exact fun c hc => Finset.mem_biUnion.mpr ⟨_, h1, sub_ancCuts ω C r _ (Finset.mem_biUnion.mpr ⟨x, h2, hc⟩)⟩
  · refine input_sub_stepCuts (tileLayer_reads hD k) ω C r ?_
    change x ∈ if x ∈ (sc.cfg k).Q_test then {D.anc k} else ({x} : Finset _)
    rw [ite_eq_right hx]; exact Finset.mem_singleton_self _

/-- The cuts of the anchor of tile `k` are among the cuts of that site after the tile. -/
lemma ancCuts_sub_step (k : Fin sc.nT) (ω : Ω) (C : Torus3D H.L → Finset ℝ)
    (r : ℝ → Torus3D H.L → SRec) :
    ancCuts (tileLayer D k) ω C r (D.anc k) ⊆ stepCuts (tileLayer D k) ω C r (D.anc k) := fun c hc => by
  refine Finset.mem_biUnion.mpr ⟨D.anc k, ?_, hc⟩
  change D.anc k ∈ if D.anc k ∈ (sc.cfg k).Q_test then {D.anc k} else ({D.anc k} : Finset _)
  split_ifs <;> exact Finset.mem_singleton_self _

lemma sweepPre_cuts_mono (hD : SweepLocOK D) (u v : ℝ) (ω : Ω)
    (p0 : (Torus3D H.L → Finset ℝ) × (ℝ → Torus3D H.L → SRec)) {i j : ℕ} (hij : i ≤ j)
    (hj : j ≤ sc.order.length) (x : Torus3D H.L) :
    (sweepPre D u v ω p0 i).1 x ⊆ (sweepPre D u v ω p0 j).1 x := by
  induction j, hij using Nat.le_induction with
  | base => exact Finset.Subset.refl _
  | succ j _ ih =>
    refine (ih (by omega)).trans ?_
    rw [sweepPre_succ D u v ω p0 j hj]
    exact tileLayer_cuts_mono hD _ ω _ _ x

/-- **Decisions of the stored sweep are constant on the cells of the final node cuts.** -/
theorem sweepDec_const (hV : SweepScheduleValid sc) (hD : SweepLocOK D) (u v : ℝ) (ω : Ω)
    {p0 : (Torus3D H.L → Finset ℝ) × (ℝ → Torus3D H.L → SRec)} (h0 : NodeConst p0.1 p0.2) {E E' : ℝ}
    (hs : ∀ x, Replay.sameCell ((sweepPre D u v ω p0 sc.order.length).1 x) E E') :
    sweepDec D u v ω p0 E = sweepDec D u v ω p0 E' := by
  funext k
  have hj : sc.order.idxOf k < sc.order.length := List.idxOf_lt_length_iff.2 (hV.order_mem k)
  have hC := sweepPre_const hD u v ω h0 _ hj.le
  have hsub : ancCuts (tileLayer D k) ω (sweepPre D u v ω p0 (sc.order.idxOf k)).1
      (sweepPre D u v ω p0 (sc.order.idxOf k)).2 (D.anc k) ⊆
      (sweepPre D u v ω p0 sc.order.length).1 (D.anc k) := by
    refine Finset.Subset.trans ?_ (sweepPre_cuts_mono hD u v ω p0 hj le_rfl (D.anc k))
    rw [sweepPre_succ D u v ω p0 _ hj, List.getElem_idxOf hj]
    exact ancCuts_sub_step k ω _ _
  have hc := sameCell_sub hsub (hs (D.anc k))
  have h1 : sweepRep D u v ω p0 E k = sweepRep D u v ω p0 E' k := by
    unfold sweepRep ancRep; rw [cellOf_eq_of_sameCell hc]
  have hI := sameCell_biUnion.mp (sameCell_sub (sub_ancCuts (L := tileLayer D k) ω _ _ (D.anc k)) hc)
  unfold sweepDec
  rw [h1]
  refine tileDec_congr sc D.sg k (D.B k) _ (fun i hi => hC i E E' (hI i ?_)) ω
  change i ∈ if D.anc k = D.anc k then D.B k else {D.anc k}
  rw [ite_eq_left rfl]; exact hi

end Mono

/-! ## 2. The execution -/

/-- All node cuts of stage `s` after the first reset. -/
def midCutsAll (RL : RunLoc sch) (ω : FullOmega H.L H.m PrivCoord PrivVal) (s : Fin H.m) : Finset ℝ :=
  Finset.univ.biUnion (midPair RL P.u P.v ω s (runPair RL P.u P.v ω s.val)).1

/-- Energies at which the block of `T` with the potential `a` is singular. -/
def blockPoles {L : ℕ} [NeZero L] (T : Finset (Torus3D L)) (a : Torus3D L → ℝ) : Finset ℝ :=
  (ResetGeom.polyRe (ResetGeom.energyPolyMat
    (Matrix.of fun i j : {x // x ∈ T} =>
      ((torusNegAdjReal L i.1 j.1 + if i = j then a i.1 else 0 : ℝ) : ℂ))).det).roots.toFinset

/-- Terminal poles of a family of records. -/
def recPoles (r : Torus3D H.L → SRec) : Finset ℝ :=
  blockPoles (Finset.univ.filter fun x => (r x).site.kind = .terminal) fun x => (r x).site.a

/-- Terminal poles of the stored records of stage `s`, one representative per cell of `midCutsAll`. -/
def endPoles (RL : RunLoc sch) (ω : FullOmega H.L H.m PrivCoord PrivVal) (s : Fin H.m) : Finset ℝ :=
  (cutReps (midCutsAll RL ω s)).biUnion fun e =>
    recPoles ((midPair RL P.u P.v ω s (runPair RL P.u P.v ω s.val)).2 e)

/-- **The execution which follows the stored run `RL`.** -/
def storedExec (RL : RunLoc sch) (rad : Fin H.m → ℝ) : ExecDataM P H PrivCoord PrivVal where
  sched := sch
  resetRad := rad
  dec := fun ω s _ E => sweepDec (RL.sweep s) P.u P.v ω (runPair RL P.u P.v ω s.val) E
  stored := fun ω s _ E => mid1Val RL P.u P.v ω s (runPair RL P.u P.v ω s.val) E
  extraCuts := fun ω s _ => midCutsAll RL ω s ∪ endPoles RL ω s

variable {RL : RunLoc sch} {rad : Fin H.m → ℝ}

lemma sweep_cuts_sub_mid (hD : RunLocOK RL P.u P.v) (ω : FullOmega H.L H.m PrivCoord PrivVal)
    (s : Fin H.m) (p : Pr H) (x : Torus3D H.L) :
    (sweepPre (RL.sweep s) P.u P.v ω p (sch s).order.length).1 x ⊆ (midPair RL P.u P.v ω s p).1 x :=
  input_sub_stepCuts ((hD.reset1 s).reads _ promote) ω _ _ (Finset.mem_singleton_self x)

/-- **`DataConst` for the stored run**, for every entering family. -/
theorem dataConst_storedExec (hD : RunLocOK RL P.u P.v) (ω : FullOmega H.L H.m PrivCoord PrivVal)
    (s : Fin H.m) (st_in : ℝ → GlobalStageState H.L) (prevCuts : Finset ℝ) :
    DataConst (storedExec RL rad) ω s st_in prevCuts := by
  have hp := runPair_const ω hD s.val
  have hcell : ∀ {E₁ E₂ : ℝ}, Replay.sameCell (execCutsM (storedExec RL rad) ω s st_in prevCuts) E₁ E₂ →
      ∀ x, Replay.sameCell ((midPair RL P.u P.v ω s (runPair RL P.u P.v ω s.val)).1 x) E₁ E₂ :=
    fun h x => sameCell_biUnion.mp (sameCell_sub
      (Finset.subset_union_left.trans Finset.subset_union_right) h) x (Finset.mem_univ x)
  refine ⟨fun E₁ _ E₂ _ h => ?_, fun E₁ _ E₂ _ h x => ?_⟩
  · exact sweepDec_const (hD.valid s) (hD.sweep s) P.u P.v ω hp fun x =>
      sameCell_sub (sweep_cuts_sub_mid hD ω s _ x) (hcell h x)
  · refine ancDec_const ((hD.reset1 s).reads _ promote) (sweepPre_const (hD.sweep s) P.u P.v ω hp _ le_rfl)
      (sameCell_sub (fun c hc => ?_) (hcell h x))
    exact Finset.mem_biUnion.mpr ⟨x, Finset.mem_singleton_self x, hc⟩

/-! ## 3. The records along the run -/

/-- At the boundary of stage `k` the family carries the stored records, and the node cuts are cuts. -/
def RecQ (RL : RunLoc sch) : FamPred H PrivCoord PrivVal := fun k ω st cuts =>
  (∀ E ∈ Set.Ioo P.u P.v, E ∉ (cuts : Set ℝ) → HasRec (st E) ((runPair RL P.u P.v ω k).2 E)) ∧
    ∀ x, (runPair RL P.u P.v ω k).1 x ⊆ cuts

/-- The same after the first reset of the stage ending at `k`. -/
def RecQm (RL : RunLoc sch) : FamPred H PrivCoord PrivVal := fun k ω st cuts =>
  ∀ s : Fin H.m, s.val + 1 = k →
    (∀ E ∈ Set.Ioo P.u P.v, E ∉ (cuts : Set ℝ) →
      HasRec (st E) ((midPair RL P.u P.v ω s (runPair RL P.u P.v ω s.val)).2 E)) ∧
    ∀ x, (midPair RL P.u P.v ω s (runPair RL P.u P.v ω s.val)).1 x ⊆ cuts

/-- **One stage of the execution carries the records.** -/
theorem recQm_next (hD : RunLocOK RL P.u P.v) {ω : FullOmega H.L H.m PrivCoord PrivVal} {s : Fin H.m}
    {st_in : ℝ → GlobalStageState H.L} {prevCuts : Finset ℝ} (h : RecQ RL s.val ω st_in prevCuts) :
    RecQm RL (s.val + 1) ω (execNextM (storedExec RL rad) ω s st_in)
      (execCutsM (storedExec RL rad) ω s st_in prevCuts) := by
  intro s' hs'
  obtain rfl : s' = s := Fin.ext (by omega)
  refine ⟨fun E hE hn => ?_, fun x c hc => ?_⟩
  · exact stored_mid ω hD s' _ E (runPair_clean ω s'.val E) (h.1 E hE (mem_execCuts_of_prev hn))
      (fun i => ((execSweepStateM (storedExec RL rad) ω s' st_in E).site i.1).rExact +
        execZM (storedExec RL rad) ω s' st_in E i)
      (fun i => (storedExec RL rad).stored ω s' st_in E i.1) fun _ => rfl
  · exact Finset.mem_union_right _ (Finset.mem_union_left _
      (Finset.mem_biUnion.mpr ⟨x, Finset.mem_univ x, hc⟩))

/-- Terminal poles of a state are those of its records. -/
lemma termPoles_eq_recPoles {st : GlobalStageState H.L} {r : Torus3D H.L → SRec} (h : HasRec st r) :
    GapALegal.termPoles st = recPoles r := by
  have h1 : ∀ x, (st.site x).kind = (r x).site.kind ∧ (st.site x).a = (r x).site.a := fun x => by
    have hx : eraseExact (st.site x) = eraseExact (r x).site := h x
    exact ⟨(eraseExact_eq_iff.mp hx).1, (eraseExact_eq_iff.mp hx).2.1⟩
  have hT : st.terminalSet = Finset.univ.filter fun x => (r x).site.kind = .terminal :=
    Finset.filter_congr fun x _ => by rw [(h1 x).1]
  change blockPoles st.terminalSet (fun x => (st.site x).a) = _
  rw [hT, funext fun x => (h1 x).2]
  rfl

/-- **Off the new cuts the energy is not a terminal pole of the state at the sweep end.** -/
theorem termPoles_storedExec (hD : RunLocOK RL P.u P.v) {ω : FullOmega H.L H.m PrivCoord PrivVal}
    {s : Fin H.m} {st_in : ℝ → GlobalStageState H.L} {prevCuts : Finset ℝ}
    (h : RecQ RL s.val ω st_in prevCuts) {E : ℝ} (hE : E ∈ Set.Ioo P.u P.v)
    (hn : E ∉ (execCutsM (storedExec RL rad) ω s st_in prevCuts : Set ℝ)) :
    E ∉ GapALegal.termPoles (execSweepStateM (storedExec RL rad) ω s st_in E) := by
  intro hp
  have h1 : HasRec (execNextM (storedExec RL rad) ω s st_in E) _ :=
    (recQm_next hD h s rfl).1 E hE hn
  have h2 : GapALegal.termPoles (execSweepStateM (storedExec RL rad) ω s st_in E) =
      GapALegal.termPoles (execNextM (storedExec RL rad) ω s st_in E) := by
    have hk : ∀ x, ((execNextM (storedExec RL rad) ω s st_in E).site x).kind =
          ((execSweepStateM (storedExec RL rad) ω s st_in E).site x).kind ∧
        ((execNextM (storedExec RL rad) ω s st_in E).site x).a =
          ((execSweepStateM (storedExec RL rad) ω s st_in E).site x).a := fun x => by
      unfold execNextM execNextWith updateActiveR
      exact ⟨rfl, rfl⟩
    have hT : (execSweepStateM (storedExec RL rad) ω s st_in E).terminalSet =
        (execNextM (storedExec RL rad) ω s st_in E).terminalSet :=
      Finset.filter_congr fun x _ => by rw [(hk x).1]
    change blockPoles _ (fun x => ((execSweepStateM (storedExec RL rad) ω s st_in E).site x).a) =
      blockPoles _ (fun x => ((execNextM (storedExec RL rad) ω s st_in E).site x).a)
    rw [hT, funext fun x => (hk x).2]
  rw [h2, termPoles_eq_recPoles h1] at hp
  obtain ⟨e, he, hs⟩ := exists_cutRep (midCutsAll RL ω s) E
  have hr : (midPair RL P.u P.v ω s (runPair RL P.u P.v ω s.val)).2 E =
      (midPair RL P.u P.v ω s (runPair RL P.u P.v ω s.val)).2 e := funext fun x =>
    midPair_const ω hD s (runPair_const ω hD s.val) x E e
      (sameCell_biUnion.mp hs x (Finset.mem_univ x))
  rw [hr] at hp
  exact hn (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨e, he, hp⟩)))

/-- **Off the new cuts the terminal block at the sweep end is invertible.** -/
theorem termBlock_storedExec (hD : RunLocOK RL P.u P.v) {ω : FullOmega H.L H.m PrivCoord PrivVal}
    {s : Fin H.m} {st_in : ℝ → GlobalStageState H.L} {prevCuts : Finset ℝ}
    (h : RecQ RL s.val ω st_in prevCuts) {E : ℝ} (hE : E ∈ Set.Ioo P.u P.v) (hev : (st_in E).E = E)
    (hn : E ∉ (execCutsM (storedExec RL rad) ω s st_in prevCuts : Set ℝ)) :
    IsUnit (termBlockReal (execSweepStateM (storedExec RL rad) ω s st_in E)).det := by
  refine (GapALegal.termBlock_isUnit_off_poles _).2 ?_
  have h1 : (execSweepStateM (storedExec RL rad) ω s st_in E).E = E := (sweepEndM_E _ _ _ _).trans hev
  rw [h1]
  exact termPoles_storedExec hD h hE hn

/-- **Without clearing the records after the first reset are those of the next boundary.** -/
theorem recQ_of_noclear (s : Fin H.m) (hs : ¬ s.val + 1 ≤ H.J_clear)
    (ω : FullOmega H.L H.m PrivCoord PrivVal) (st : ℝ → GlobalStageState H.L) (cuts : Finset ℝ)
    (h : RecQm RL (s.val + 1) ω st cuts) : RecQ RL (s.val + 1) ω st cuts := by
  have h1 : runPair RL P.u P.v ω (s.val + 1) = midPair RL P.u P.v ω s (runPair RL P.u P.v ω s.val) :=
    (runPair_succ RL P.u P.v ω s).trans (stagePair_noclear ω s hs _)
  unfold RecQ
  rw [h1]
  exact h s rfl

/-- **The records of the initial state.** -/
theorem recQ_zero {ω : FullOmega H.L H.m PrivCoord PrivVal} {st : ℝ → GlobalStageState H.L}
    {cuts : Finset ℝ} (hC : RL.C0 ⊆ cuts) (hr : ∀ E x, RL.r0 E x = (st E).site x) :
    RecQ RL 0 ω st cuts :=
  ⟨fun E _ _ x => by
    change eraseExact ((st E).site x) = eraseExact (eraseExact (RL.r0 E x))
    rw [hr, eraseExact_idem], fun _ => hC⟩

end

end Anderson3D.GapA.Exec
