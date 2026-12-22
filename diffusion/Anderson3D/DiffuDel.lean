import Anderson3D.AugRunRows
import Anderson3D.AugRunStoredRun
import Anderson3D.PrefixGreenPorts
import Anderson3D.GapAJoinBlock

/-!
# The deleted blocks which the stored tests read

The records of a stored trial contain the inverses of two deleted blocks. `PrefixGreen.stepDel` names the deleted ports
of a step (the bit port of the drawn site, or the ports of a cascade), `PrefixGreen.selP` is the set.

* `delP_stepDel` : this set is admissible (`DelP`), at any state whose remaining slots are slots of the tile.
* `StoredEntry.stepBlk` : hence along a stored trial whose tests hold up to the prefix `n`, the deleted blocks of the
  step `n` are invertible with inverses at most `4` and `X^63` (`StBlk`).
* `TrialBlk` : this property of one stored trial, for all samples and all thresholds up to `16/15`, `8/15`, `8/15`.
* `decision_reads` : the decision of a tile at the energy `E` is made from the records at `E` and the trial at the
  representative energy `ancRep` of the cell of the anchor. `DecBlk` is `TrialBlk` for exactly these trials.
* `DecBlk.first`, `DecBlk.retry` : the bounds for an accepted first trial and an accepted retry.
* `DecBlk.of_sameCell` : `DecBlk` depends on the cell of the anchor only.
* **`all_decBlk`** : along the finished run of a horizon, `DecBlk` holds at EVERY energy of the band, at every sample,
  stage and tile. `FinStored` gives it off the cuts; every cell which meets the band has such energies.

The thresholds are variables here; no value of the acceptance test is used.
-/

namespace Anderson3D.AugSweep

open scoped BigOperators Topology
open Set MeasureTheory Filter
open Anderson3D Anderson3D.StageState Anderson3D.OrdinaryTile Anderson3D.Multiscale Anderson3D.SweepReset
open Anderson3D.GapA.Exec Anderson3D.GapA.Sched Anderson3D.GapLoc Anderson3D.GapCGlue Anderson3D.GapTrans
open Anderson3D.GapALegal Anderson3D.GapCRow Anderson3D.GapAReset2 Anderson3D.OrdinaryTile.GapAPre
open Anderson3D.Multiscale.MasterRepair3 Anderson3D.FullAssemblyRepaired3 Anderson3D.Buf0 Anderson3D.Stage0Discharge
open Anderson3D.Dens Anderson3D.Bdry
open AndersonTools

noncomputable section

section Trial

variable {P : ScaleParams} {H : HorizonConfig P} {s l : ℕ} {T : TileConfig P H s l} {X A cT cS cP Er : ℝ}
  {B : Finset (Torus3D H.L)} {rec : Torus3D H.L → SiteData} {m' : Torus3D H.L → ℝ} {σ' : Torus3D H.L → Bool}

/-- **The deleted ports of a step are admissible.** -/
theorem delP_stepDel {st : TileExecState P H T} (hrem : ∀ i ∈ st.remSlots, i ∈ T.slotList) {ω : TileOmega P H T}
    {D : Torus3D H.L → Bool → Bool} (h : PrefixGreen.stepDel T ω st = some D) : DelP T st (PrefixGreen.selP T D) := by
  unfold PrefixGreen.stepDel at h
  dsimp only at h
  split_ifs at h with h1 h2 h3 h4 h5 h6 h7
  · obtain rfl := Option.some.inj h
    rw [PrefixGreen.selP_slot]
    exact GapAJoin.delP_bit hrem (List.getElem_mem h3) h4
  · obtain rfl := Option.some.inj h
    rw [PrefixGreen.selP_casc]
    exact GapAJoin.delP_casc hrem (List.getElem_mem h3) h4 _
  · obtain rfl := Option.some.inj h
    rw [PrefixGreen.selP_slot]
    exact GapAJoin.delP_bit hrem (List.getElem_mem h3) h4

/-- Remaining slots of the stored trial, without alarm. -/
lemma locRun_rem {ω : TileOmega P H T} {n : ℕ} (hn : n ≤ T.numSlots)
    (hal : (locRun T B Er rec m' σ' A n ω).spatialAlarm = false) :
    ∀ i ∈ (locRun T B Er rec m' σ' A n ω).remSlots, i ∈ T.slotList := fun i hi => by
  rw [locRun_eq_iterFree] at hal hi
  exact List.mem_toFinset.1 ((slotInv_iterFree T A ω _ rfl rfl rfl n hn hal).sub i hi)

/-- **The blocks deleted in the step `n` of the stored trial**, if its tests hold up to `n`. -/
theorem StoredEntry.stepBlk (I : StoredEntry T X A B Er rec m' σ') (h1 : cT ≤ 16 / 15) (h2 : cS ≤ 8 / 15)
    (h3 : cP ≤ 8 / 15) (ω : TileOmega P H T) {n : ℕ} (hn : n < T.numSlots)
    (hp : PassTo T X A cT cS cP (locInit T B Er rec m' σ') (fun n => locRun T B Er rec m' σ' A n ω) n)
    {D : Torus3D H.L → Bool → Bool} (hD : PrefixGreen.stepDel T ω (locRun T B Er rec m' σ' A n ω) = some D) :
    StBlk T X (locRun T B Er rec m' σ' A n ω) (PrefixGreen.selP T D) :=
  I.blk h1 h2 h3 ω hn hp (delP_stepDel (locRun_rem hn.le hp.no_alarm) hD)

variable (T X A B Er rec m' σ') in
/-- All blocks deleted along a stored trial are under control as long as its tests hold. -/
def TrialBlk : Prop :=
  ∀ cT cS cP : ℝ, cT ≤ 16 / 15 → cS ≤ 8 / 15 → cP ≤ 8 / 15 → ∀ (ω : TileOmega P H T) (n : ℕ), n < T.numSlots →
    PassTo T X A cT cS cP (locInit T B Er rec m' σ') (fun n => locRun T B Er rec m' σ' A n ω) n →
    ∀ D, PrefixGreen.stepDel T ω (locRun T B Er rec m' σ' A n ω) = some D →
      StBlk T X (locRun T B Er rec m' σ' A n ω) (PrefixGreen.selP T D)

lemma StoredEntry.trialBlk (I : StoredEntry T X A B Er rec m' σ') : TrialBlk T X A Er B rec m' σ' :=
  fun _ _ _ h1 h2 h3 ω _ hn hp _ hD => I.stepBlk h1 h2 h3 ω hn hp hD

/-- For an accepted trial, with any thresholds in the range, all deleted blocks are under control. -/
theorem TrialBlk.of_trialBound (h : TrialBlk T X A Er B rec m' σ') (hX : X = T.t⁻¹) (h1 : cT ≤ 16 / 15)
    (h2 : cS ≤ 8 / 15) (h3 : cP ≤ 8 / 15) {cD : ℝ} (h4 : cD ≤ 1) {ω : TileOmega P H T}
    (hb : TrialBound T A cT cS cP cD fun n => locRun T B Er rec m' σ' A n ω) {n : ℕ} (hn : n < T.numSlots)
    {D : Torus3D H.L → Bool → Bool} (hD : PrefixGreen.stepDel T ω (locRun T B Er rec m' σ' A n ω) = some D) :
    StBlk T X (locRun T B Er rec m' σ' A n ω) (PrefixGreen.selP T D) :=
  h cT cS cP h1 h2 h3 ω n hn (passTo_of_trialBound hX h4 hb hn.le) D hD

/-- `TrialBlk` reads the entering records on the box only. -/
lemma TrialBlk.congr {r₂ : Torus3D H.L → SiteData} {m₂ : Torus3D H.L → ℝ} {σ₂ : Torus3D H.L → Bool}
    (h : TrialBlk T X A Er B rec m' σ') (h1 : ∀ i ∈ B, rec i = r₂ i) (h2 : ∀ i ∈ B, m' i = m₂ i)
    (h3 : ∀ i ∈ B, σ' i = σ₂ i) : TrialBlk T X A Er B r₂ m₂ σ₂ := by
  have e1 := locInit_congr T B Er h1 h2 h3
  have e2 : ∀ n ω, locRun T B Er rec m' σ' A n ω = locRun T B Er r₂ m₂ σ₂ A n ω := fun n ω =>
    locRun_congr T B Er h1 h2 h3 A n ω
  unfold TrialBlk at h ⊢
  simp only [e1, e2] at h
  exact h

end Trial

section Decision

variable {P : ScaleParams} {H : HorizonConfig P} {Ω : Type} {s : ℕ} {sch : SweepSchedule P H Ω s}

/-- **What the decision of the tile `k` reads**: the records at `E`, and the trials at the representative energy. -/
theorem decision_reads (D : SweepLoc sch) (k : Fin sch.nT) (u v : ℝ) (ω : Ω) (C : Torus3D H.L → Finset ℝ)
    (r : ℝ → Torus3D H.L → SRec) (E : ℝ) :
    (ancDec (tileLayer D k) u v ω C r E (D.anc k)).1 =
      tileDec sch D.sg k (D.B k) (ancRep (tileLayer D k) u v ω C r E (D.anc k)) (r E) ω := by
  unfold ancDec
  change (if D.anc k = D.anc k then tileRes D k ω (r E) _ else (⟨false, none⟩, fun _ => voidRec)).1 = _
  rw [ite_eq_left rfl]
  rfl

/-- `TrialBlk` for the first trial and for the retries which the decision of the tile `k` at the energy `E` reads. -/
def DecBlk (D : SweepLoc sch) (X u v : ℝ) (ω : Ω) (p0 : (Torus3D H.L → Finset ℝ) × (ℝ → Torus3D H.L → SRec)) (E : ℝ)
    (k : Fin sch.nT) : Prop :=
  let pre := sweepPre D u v ω p0 (sch.order.idxOf k)
  let e := ancRep (tileLayer D k) u v ω pre.1 pre.2 E (D.anc k)
  TrialBlk (sch.cfg k) X sch.A_pass e (D.B k) (fun i => (pre.2 E i).site) (fun i => (pre.2 E i).mass)
      (fun i => D.sg (pre.2 E i).site.a) ∧
    TrialBlk (sch.retryCfg k) X sch.A_pass e (D.B k) (rejectRec (sch.cfg k).Q_test fun i => (pre.2 E i).site)
      (fun i => (pre.2 E i).mass) (fun i => D.sg (pre.2 E i).site.a)

theorem SweepEntries.decBlk {D : SweepLoc sch} {X u v : ℝ} {ω : Ω}
    {p0 : (Torus3D H.L → Finset ℝ) × (ℝ → Torus3D H.L → SRec)} {E : ℝ}
    (h : SweepEntries (D := D) (u := u) (v := v) (ω := ω) (p0 := p0) (En := E) (X := X)) {k : Fin sch.nT}
    (hk : k ∈ sch.order) : DecBlk D X u v ω p0 E k := by
  have hj := List.idxOf_lt_length_of_mem hk
  have h1 := h _ hj
  dsimp only at h1
  rw [List.getElem_idxOf hj] at h1
  exact ⟨h1.1.trialBlk, h1.2.trialBlk⟩

/-- **`DecBlk` is a property of the cell of the anchor.** -/
theorem DecBlk.of_sameCell {D : SweepLoc sch} (hD : SweepLocOK D) {X u v : ℝ} {ω : Ω}
    {p0 : (Torus3D H.L → Finset ℝ) × (ℝ → Torus3D H.L → SRec)} (h0 : NodeConst p0.1 p0.2) {E E' : ℝ} {k : Fin sch.nT}
    (h : DecBlk D X u v ω p0 E' k)
    (hs : Replay.sameCell (ancCuts (tileLayer D k) ω (sweepPre D u v ω p0 (sch.order.idxOf k)).1
      (sweepPre D u v ω p0 (sch.order.idxOf k)).2 (D.anc k)) E' E) : DecBlk D X u v ω p0 E k := by
  have hC := sweepPre_const hD u v ω h0 (sch.order.idxOf k) List.idxOf_le_length
  unfold DecBlk at h ⊢
  generalize sweepPre D u v ω p0 (sch.order.idxOf k) = pre at *
  dsimp only at h ⊢
  have hr : ∀ i ∈ D.B k, pre.2 E' i = pre.2 E i := fun i hi => by
    refine hC i E' E (sameCell_biUnion.mp (sameCell_sub (sub_ancCuts ω pre.1 pre.2 (D.anc k)) hs) i ?_)
    change i ∈ if D.anc k = D.anc k then D.B k else {D.anc k}
    rw [ite_eq_left rfl]; exact hi
  have he : ancRep (tileLayer D k) u v ω pre.1 pre.2 E' (D.anc k) = ancRep (tileLayer D k) u v ω pre.1 pre.2 E (D.anc k) := by
    unfold ancRep; rw [cellOf_eq_of_sameCell hs]
  rw [he] at h
  have a1 : ∀ i ∈ D.B k, (pre.2 E' i).site = (pre.2 E i).site := fun i hi => by rw [hr i hi]
  have a2 : ∀ i ∈ D.B k, (pre.2 E' i).mass = (pre.2 E i).mass := fun i hi => by rw [hr i hi]
  have a3 : ∀ i ∈ D.B k, D.sg (pre.2 E' i).site.a = D.sg (pre.2 E i).site.a := fun i hi => by rw [hr i hi]
  exact ⟨h.1.congr a1 a2 a3, h.2.congr (rejectRec_congr a1) a2 a3⟩

/-- The blocks of an accepted first trial, for thresholds in the range. -/
theorem DecBlk.first {D : SweepLoc sch} {u v : ℝ} {ω : Ω} {p0 : (Torus3D H.L → Finset ℝ) × (ℝ → Torus3D H.L → SRec)}
    {E : ℝ} {k : Fin sch.nT} (h : DecBlk D (H.clock s)⁻¹ u v ω p0 E k) {cT cS cP cD : ℝ} (h1 : cT ≤ 16 / 15)
    (h2 : cS ≤ 8 / 15) (h3 : cP ≤ 8 / 15) (h4 : cD ≤ 1) :
    let pre := sweepPre D u v ω p0 (sch.order.idxOf k)
    let run := fun n => locRun (sch.cfg k) (D.B k) (ancRep (tileLayer D k) u v ω pre.1 pre.2 E (D.anc k))
      (fun i => (pre.2 E i).site) (fun i => (pre.2 E i).mass) (fun i => D.sg (pre.2 E i).site.a) sch.A_pass n
      (sch.seed k ω)
    TrialBound (sch.cfg k) sch.A_pass cT cS cP cD run → ∀ n < (sch.cfg k).numSlots, ∀ Del,
      PrefixGreen.stepDel (sch.cfg k) (sch.seed k ω) (run n) = some Del →
        StBlk (sch.cfg k) (H.clock s)⁻¹ (run n) (PrefixGreen.selP (sch.cfg k) Del) :=
  fun hb _ hn _ hDel => h.1.of_trialBound rfl h1 h2 h3 h4 hb hn hDel

/-- The blocks of an accepted retry with the seed `sd`. -/
theorem DecBlk.retry {D : SweepLoc sch} {u v : ℝ} {ω : Ω} {p0 : (Torus3D H.L → Finset ℝ) × (ℝ → Torus3D H.L → SRec)}
    {E : ℝ} {k : Fin sch.nT} (h : DecBlk D (H.clock s)⁻¹ u v ω p0 E k) {cT cS cP cD : ℝ} (h1 : cT ≤ 16 / 15)
    (h2 : cS ≤ 8 / 15) (h3 : cP ≤ 8 / 15) (h4 : cD ≤ 1) (sd : AuxSeed (sch.retryCfg k)) :
    let pre := sweepPre D u v ω p0 (sch.order.idxOf k)
    let run := fun n => locRun (sch.retryCfg k) (D.B k) (ancRep (tileLayer D k) u v ω pre.1 pre.2 E (D.anc k))
      (rejectRec (sch.cfg k).Q_test fun i => (pre.2 E i).site) (fun i => (pre.2 E i).mass)
      (fun i => D.sg (pre.2 E i).site.a) sch.A_pass n (auxOmega _ sd)
    TrialBound (sch.retryCfg k) sch.A_pass cT cS cP cD run → ∀ n < (sch.retryCfg k).numSlots, ∀ Del,
      PrefixGreen.stepDel (sch.retryCfg k) (auxOmega _ sd) (run n) = some Del →
        StBlk (sch.retryCfg k) (H.clock s)⁻¹ (run n) (PrefixGreen.selP (sch.retryCfg k) Del) :=
  fun hb _ hn _ hDel => h.2.of_trialBound rfl h1 h2 h3 h4 hb hn hDel

end Decision

/-- Just below an energy `E` of the band there is an energy of the same cell of `S` which avoids a finite set `F`. -/
lemma exists_sameCell_off {u v E : ℝ} (hE : E ∈ Ioo u v) (S F : Finset ℝ) :
    ∃ e ∈ Ioo u v, e ∉ F ∧ Replay.sameCell S e E := by
  have h1 : ∀ᶠ e in 𝓝[<] E, e ∈ Ioo u v := nhdsWithin_le_nhds (Ioo_mem_nhds hE.1 hE.2)
  have h2 : ∀ᶠ e in 𝓝[<] E, ∀ c ∈ S ∪ F, c < E → c < e := by
    refine (Finset.eventually_all _).2 fun c _ => ?_
    by_cases hc : c < E
    · filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hc)] with e h _ using h
    · exact Eventually.of_forall fun _ h => absurd h hc
  obtain ⟨e, e1, e2, e3⟩ := (h1.and (h2.and self_mem_nhdsWithin)).exists
  have e4 : e < E := e3
  exact ⟨e, e1, fun h => lt_irrefl _ (e2 e (Finset.mem_union_right _ h) e4),
    fun c hc => ⟨fun h => h.trans e4, e2 c (Finset.mem_union_left _ hc)⟩⟩

section Run

variable {a b : ℝ} {ha : -6 < a} {hab : a ≤ b} {hb : b < 6}

/-- **Every energy of the band**, at every sample, stage and tile of a horizon, along the finished run. The cuts are no
exception: an energy shares its cell with energies just below it which are off all cuts. -/
theorem all_decBlk {c : Consts4 ha hab hb} (hF : FinStored c) {z : Hz c.k} (h : RowsAt c z)
    (G : SweepDagData z.P z.H (privSpace z.I) (privSite z.I) c.k.KS) {E : ℝ} (hE : E ∈ Ioo z.P.u z.P.v) (ω : z.Om) (n : ℕ)
    (hn : n + 1 ≤ z.H.m) :
    let Rn := RL3 z (stdT c.k c.D z)
    ∀ k : Fin (sched (privFam z.I) (aPass3 c.k.Cin) stageSign ⟨n, hn⟩).nT,
      DecBlk (Rn.sweep ⟨n, hn⟩) (z.H.clock n)⁻¹ z.P.u z.P.v ω (runPair Rn z.P.u z.P.v ω n) E k := by
  intro Rn k
  have hD : RunLocOK Rn z.P.u z.P.v := schedRunLocOK _ _ _ _ (c.loc z).ok z.S0
  obtain ⟨e, e1, e2, e3⟩ := exists_sameCell_off hE
    (ancCuts (tileLayer (Rn.sweep ⟨n, hn⟩) k) ω
      (sweepPre (Rn.sweep ⟨n, hn⟩) z.P.u z.P.v ω (runPair Rn z.P.u z.P.v ω n) (List.idxOf k _)).1
      (sweepPre (Rn.sweep ⟨n, hn⟩) z.P.u z.P.v ω (runPair Rn z.P.u z.P.v ω n) (List.idxOf k _)).2
      ((Rn.sweep ⟨n, hn⟩).anc k)) (runOf h G ω (n + 1) hn).cuts
  exact (SweepEntries.decBlk (hF z _ _ _ _ _ _ G ω n hn e e1 e2) ((hD.valid ⟨n, hn⟩).order_mem k)).of_sameCell (hD.sweep ⟨n, hn⟩)
    (runPair_const ω hD n) e3

end Run

end

end Anderson3D.AugSweep
