import Anderson3D.PrefixCommitColour
import Anderson3D.AugRunStoredBlk

/-!
# Entering data of the trials at a midpoint

The finished run gives `StoredEntry` for all tiles at every energy which is no cut of the whole torus. In the limit an energy `e` of a
countable set is used, which may be a cut of a far tile. A tile reads its box only: if `e` is the midpoint of its cell for the cuts of the
tile, then there is an energy in the same cell which is no cut at all, and it has the same representative and the same records in the box.

* `storedEntry_congr` : `StoredEntry` reads the records in the box only;
* `exists_offCuts` : the energy in the same cell;
* `entries_rep` : `StoredEntry` at the representative of any energy of the band;
* `entries_mid` : `StoredEntry` at `e` for the first trial and for the retry, with the records of the state before the colour.
-/

namespace Anderson3D.PrefixCommit

open Set Anderson3D Anderson3D.StageState Anderson3D.OrdinaryTile Anderson3D.GapA.Exec Anderson3D.GapA.Sched Anderson3D.GapLoc
open Anderson3D.PrefixTree Anderson3D.AugSweep
open AndersonTools

noncomputable section

variable {P : ScaleParams} {H : HorizonConfig P}

theorem storedEntry_congr {s l : ℕ} {T : TileConfig P H s l} {X A : ℝ} {B : Finset (Torus3D H.L)} {Er : ℝ}
    {rec rec' : Torus3D H.L → SiteData} {m m' : Torus3D H.L → ℝ} {σ σ' : Torus3D H.L → Bool} (h : ∀ i ∈ B, rec i = rec' i)
    (hm : ∀ i ∈ B, m i = m' i) (hσ : ∀ i ∈ B, σ i = σ' i) (hE : StoredEntry T X A B Er rec m σ) :
    StoredEntry T X A B Er rec' m' σ' := by
  obtain ⟨η, C1, u0, ρ, N, K, st, m₀, σ₀, I1, I2⟩ := hE
  refine ⟨η, C1, u0, ρ, N, K, st, m₀, σ₀, ⟨I1.guard, I1.coord, I1.aux, ?_, I1.lag, I1.cap, I1.met⟩, I2⟩
  obtain ⟨δ, R, h1, h2, h3, h4⟩ := I1.near
  refine ⟨δ, R, h1, h2, ⟨fun i hi => (h3.site i hi).trans (congrArg eraseExact (h i hi)), fun i hi hk => (h3.mass i hi hk).trans (hm i hi),
    fun i hi => (h3.sign i hi).trans (hσ i hi), h3.near⟩, ?_⟩
  rwa [← locInit_congr T B Er h hm hσ]

lemma exists_offCuts {u v e : ℝ} {S : Finset ℝ} (he : e ∈ Ioo u v) (hmid : mid u v (bandF u v S) e = e) (S' : Finset ℝ) :
    ∃ E ∈ Ioo u v, E ∉ S' ∧ Replay.sameCell S e E := by
  have h1 := cellLo_lt (F := bandF u v S) he.1
  have h3 := cellHi_le (v := v) (F := bandF u v S) (E := e)
  have h4 : e < cellHi v (bandF u v S) e := by unfold mid at hmid; linarith
  obtain ⟨E, hE, hn⟩ := ((Ioo_infinite h4).sdiff S'.finite_toSet).nonempty
  have hb : E ∈ Ioo u v := ⟨he.1.trans hE.1, hE.2.trans_le h3⟩
  refine ⟨E, hb, hn, (sameCell_band he hb).1 fun c hc => ⟨fun h => h.trans hE.1, fun h => ?_⟩⟩
  by_contra h'
  exact absurd (h.trans hE.2) (not_lt.2 (cellHi_le_of hc (not_lt.1 h')))

/-- **Entering data at the representative** of any energy `e` of the band, with the records at `e`. -/
theorem entries_rep {Ω : Type} {s : ℕ} {sch : SweepSchedule P H Ω s} {D : SweepLoc sch} {nc : ℕ} {col : Fin sch.nT → Fin nc}
    (hD : ColourOK D col) {u v X : ℝ} {ω : Ω} {p : Pr H} (hp : NodeConst p.1 p.2) {S : Finset ℝ}
    (hE : ∀ E ∈ Ioo u v, E ∉ S → SweepEntries (X := X) (ω := ω) (D := D) (u := u) (v := v) (En := E) (p0 := p)) (k : Fin sch.nT)
    {e : ℝ} (he : e ∈ Ioo u v) :
    let q := colPre D u v ω col p (col k).val
    let m := mid u v (bandF u v (ancCuts (tileLayer D k) ω q.1 q.2 (D.anc k))) e
    let r := q.2 e
    StoredEntry (sch.cfg k) X sch.A_pass (D.B k) m (fun i => (r i).site) (fun i => (r i).mass) (fun i => D.sg (r i).site.a) ∧
      StoredEntry (sch.retryCfg k) X sch.A_pass (D.B k) m (rejectRec (sch.cfg k).Q_test fun i => (r i).site) (fun i => (r i).mass)
        (fun i => D.sg (r i).site.a) := by
  intro q m r
  obtain ⟨hm1, -, hm2⟩ := mid_cell (F := bandF u v (ancCuts (tileLayer D k) ω q.1 q.2 (D.anc k))) he.1 he.2.le
  obtain ⟨E, hE1, hE2, hc'⟩ := exists_offCuts hm1 (mid_same hm2).symm S
  have hc := sameCell_trans' ((sameCell_band he hm1).1 hm2) hc'
  have hmem : k ∈ sch.order := by rw [hD.order]; exact mem_colourOrder _ k
  have hrep : sweepRep D u v ω p E k = m := by
    rw [sweepRep_eq u v ω hD, ancRep_eq_mid hE1]
    exact (mid_same ((sameCell_band he hE1).2 hc)).symm
  have hq : ∀ i ∈ D.B k, (sweepPre D u v ω p (sch.order.idxOf k)).2 E i = r i := fun i hi => by
    refine (congrFun (congrArg Prod.snd (sweepPre_box u v ω hD p k hi)) E).trans ?_
    have h1 := ((sameCell_ancCuts (tileLayer_reads hD.loc k) (colPre_const u v ω hD.loc hp _) (D.anc k) e E).1 hc).1
    rw [nb_anc] at h1
    exact (colPre_const u v ω hD.loc hp _ i e E (sameCell_biUnion.1 h1 i hi)).symm
  have h1 := hE E hE1 hE2 (sch.order.idxOf k) (List.idxOf_lt_length_iff.2 hmem)
  rw [List.getElem_idxOf (List.idxOf_lt_length_iff.2 hmem), hrep] at h1
  have e1 : ∀ i ∈ D.B k, ((sweepPre D u v ω p (sch.order.idxOf k)).2 E i).site = (r i).site := fun i hi => by rw [hq i hi]
  have e2 : ∀ i ∈ D.B k, ((sweepPre D u v ω p (sch.order.idxOf k)).2 E i).mass = (r i).mass := fun i hi => by rw [hq i hi]
  have e3 : ∀ i ∈ D.B k, D.sg ((sweepPre D u v ω p (sch.order.idxOf k)).2 E i).site.a = D.sg (r i).site.a := fun i hi => by
    rw [hq i hi]
  exact ⟨storedEntry_congr e1 e2 e3 h1.1, storedEntry_congr (rejectRec_congr e1) e2 e3 h1.2⟩

/-- **Entering data at a midpoint.** -/
theorem entries_mid {Ω : Type} {s : ℕ} {sch : SweepSchedule P H Ω s} {D : SweepLoc sch} {nc : ℕ} {col : Fin sch.nT → Fin nc}
    (hD : ColourOK D col) {u v X : ℝ} {ω : Ω} {p : Pr H} (hp : NodeConst p.1 p.2) {S : Finset ℝ}
    (hE : ∀ E ∈ Ioo u v, E ∉ S → SweepEntries (X := X) (ω := ω) (D := D) (u := u) (v := v) (En := E) (p0 := p)) (k : Fin sch.nT)
    {e : ℝ} (he : e ∈ Ioo u v)
    (hmid : mid u v (bandF u v (ancCuts (tileLayer D k) ω (colPre D u v ω col p (col k).val).1
      (colPre D u v ω col p (col k).val).2 (D.anc k))) e = e) :
    let r := (colPre D u v ω col p (col k).val).2 e
    StoredEntry (sch.cfg k) X sch.A_pass (D.B k) e (fun i => (r i).site) (fun i => (r i).mass) (fun i => D.sg (r i).site.a) ∧
      StoredEntry (sch.retryCfg k) X sch.A_pass (D.B k) e (rejectRec (sch.cfg k).Q_test fun i => (r i).site) (fun i => (r i).mass)
        (fun i => D.sg (r i).site.a) := by
  have h := entries_rep hD hp hE k he
  dsimp only at h
  rwa [hmid] at h

end

end Anderson3D.PrefixCommit
