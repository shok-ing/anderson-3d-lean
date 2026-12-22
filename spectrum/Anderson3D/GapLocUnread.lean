import Anderson3D.GapLocRead
import Anderson3D.GapLocSweep

/-!
# Replay locality: unread coordinates in the stored sweep

* `tileLayer_unread`: a tile step is the same for two samples which agree on the coordinates read by the
  stored first trial at the representative energy.
* `tileLayer_unread_flips`: this holds if the samples differ only in later flips (not the next one) of
  sites which are active and not pending after the step: read sites end terminal, and a rejected
  tile makes every surviving site of its tested region pending.
* `sweepPre_unread_flips`: **(R3)** for the sweep.
-/

namespace Anderson3D.GapLoc

open scoped BigOperators
open Anderson3D Anderson3D.StageState Anderson3D.OrdinaryTile Anderson3D.GapA.Exec
open AndersonTools

noncomputable section

variable {P : ScaleParams} {H : HorizonConfig P}

section Trial

variable {s l : ℕ}

lemma TrialBound.congr {T : TileConfig P H s l} {A_pass cT cS cP cD : ℝ}
    {run run' : ℕ → TileExecState P H T} (h : TrialBound T A_pass cT cS cP cD run)
    (he : ∀ k ≤ T.numSlots, run k = run' k) : TrialBound T A_pass cT cS cP cD run' where
  no_alarm := by rw [← he _ le_rfl]; exact h.no_alarm
  records k hk := by rw [← he k hk, ← he 0 (Nat.zero_le _)]; exact h.records k hk
  div_unit k hk := by rw [← he k hk, ← he 0 (Nat.zero_le _)]; exact h.div_unit k hk
  div_le k hk := by rw [← he k hk, ← he 0 (Nat.zero_le _)]; exact h.div_le k hk
  lapN k hk := by rw [← he k hk]; exact h.lapN k hk

/-- Pending flags are kept and terminal sites stay terminal along a free run. -/
lemma iterFree_pend (T : TileConfig P H s l) (A_pass : ℝ) (ω : TileOmega P H T)
    (ini : TileExecState P H T) (k : ℕ) (v : Torus3D H.L) :
    ((iterFree T A_pass ω ini k).curSt.site v).pending = (ini.curSt.site v).pending ∧
      ((ini.curSt.site v).kind = .terminal → ((iterFree T A_pass ω ini k).curSt.site v).kind = .terminal) := by
  induction k with
  | zero => exact ⟨rfl, id⟩
  | succ k ih =>
    have h := kindPendOK_step T A_pass ω (iterFree T A_pass ω ini k) v
    exact ⟨h.1.trans ih.1, fun h' => h.2.1 (ih.2 h')⟩

/-- Pending flag and terminal sites at the end of the stored trial. -/
lemma locRun_pend (T : TileConfig P H s l) {B : Finset (Torus3D H.L)} (E : ℝ)
    (rec : Torus3D H.L → SiteData) (m : Torus3D H.L → ℝ) (σ : Torus3D H.L → Bool) (A_pass : ℝ) (k : ℕ)
    (ω : TileOmega P H T) {v : Torus3D H.L} (hv : v ∈ B) :
    ((locRun T B E rec m σ A_pass k ω).curSt.site v).pending = (rec v).pending ∧
      ((rec v).kind = .terminal → ((locRun T B E rec m σ A_pass k ω).curSt.site v).kind = .terminal) := by
  have h := iterFree_pend T A_pass ω (locInit T B E rec m σ) k v
  have h0 : (locState B s (H.clock s) (H.clock 0) E rec).site v = { rec v with rExact := (rec v).rStored } :=
    ite_eq_left hv
  have h1 := kindPendOK_preconvertM T ω T.t (locState B s (H.clock s) (H.clock 0) E rec)
    (fun i => if i ∈ B then m i else 0) (T.preconvSet (locState B s (H.clock s) (H.clock 0) E rec)) v
  rw [h0] at h1
  exact ⟨h.1.trans h1.1, fun h' => h.2 (h1.2.1 h')⟩

end Trial

variable {Ω : Type} {s : ℕ} {sch : SweepSchedule P H Ω s}

/-- The stored first trial of tile `k`. -/
def firstRun (D : SweepLoc sch) (k : Fin sch.nT) (r : Torus3D H.L → SRec) (e : ℝ) (ω : Ω) (n : ℕ) :
    TileExecState P H (sch.cfg k) :=
  locRun (sch.cfg k) (D.B k) e (fun i => (r i).site) (fun i => (r i).mass)
    (fun i => D.sg (r i).site.a) sch.A_pass n (sch.seed k ω)

lemma tileDec_accept_iff (D : SweepLoc sch) (k : Fin sch.nT) (r : Torus3D H.L → SRec) (e : ℝ) (ω : Ω) :
    (tileDec sch D.sg k (D.B k) e r ω).accept = true ↔
      MidBound (sch.cfg k) sch.A_pass (firstRun D k r e ω) := by
  classical
  exact decide_eq_true_iff

/-- Decision and records of a tile are determined by what the stored first trial reads. -/
theorem tileRes_unread (D : SweepLoc sch) (k : Fin sch.nT) (r : Torus3D H.L → SRec) (e : ℝ) {ω ω' : Ω}
    (h : ∀ c ∈ (firstRun D k r e ω (sch.cfg k).numSlots).readCoords, sch.seed k ω c = sch.seed k ω' c) :
    tileRes D k ω r e = tileRes D k ω' r e := by
  have hrun : ∀ n ≤ (sch.cfg k).numSlots, firstRun D k r e ω n = firstRun D k r e ω' n :=
    iterFree_congr (sch.cfg k) sch.A_pass (locInit (sch.cfg k) (D.B k) e (fun i => (r i).site)
      (fun i => (r i).mass) fun i => D.sg (r i).site.a) h
  have hd : tileDec sch D.sg k (D.B k) e r ω = tileDec sch D.sg k (D.B k) e r ω' := by
    have h1 : (tileDec sch D.sg k (D.B k) e r ω).accept = (tileDec sch D.sg k (D.B k) e r ω').accept := by
      rw [Bool.eq_iff_iff, tileDec_accept_iff, tileDec_accept_iff]
      exact ⟨fun h' => h'.congr hrun, fun h' => h'.congr fun n hn => (hrun n hn).symm⟩
    have h2 : (tileDec sch D.sg k (D.B k) e r ω).retry = (tileDec sch D.sg k (D.B k) e r ω').retry := rfl
    have h3 : ∀ a b : TileDecision sch k, a.accept = b.accept → a.retry = b.retry → a = b := by
      rintro ⟨a1, a2⟩ ⟨b1, b2⟩ rfl rfl; rfl
    exact h3 _ _ h1 h2
  have ho : ∀ i, tileOut sch D.sg k (D.B k) e r ω (tileDec sch D.sg k (D.B k) e r ω') i =
      tileOut sch D.sg k (D.B k) e r ω' (tileDec sch D.sg k (D.B k) e r ω') i := fun i => by
    have h3 : locRun (sch.cfg k) (D.B k) e (fun i => (r i).site) (fun i => (r i).mass)
        (fun i => D.sg (r i).site.a) sch.A_pass (sch.cfg k).numSlots (sch.seed k ω) = _ :=
      hrun _ le_rfl
    unfold tileOut
    rw [h3]
    rfl
  unfold tileRes
  rw [hd]
  refine Prod.ext rfl (funext fun i => ?_)
  dsimp only
  rw [ho i]

/-- **A tile step is determined by the coordinates which its stored first trial reads.** -/
theorem tileLayer_unread (D : SweepLoc sch) (k : Fin sch.nT) (u v : ℝ) {ω ω' : Ω}
    (C : Torus3D H.L → Finset ℝ) (r : ℝ → Torus3D H.L → SRec) (E : ℝ)
    (h : ∀ c ∈ (firstRun D k (r E) (ancRep (tileLayer D k) u v ω C r E (D.anc k)) ω
      (sch.cfg k).numSlots).readCoords, sch.seed k ω c = sch.seed k ω' c) :
    Unread (tileLayer D k) u v ω ω' C r E where
  sub _ := rfl
  dec c := by
    by_cases hc : c = D.anc k
    · subst hc
      change (if D.anc k = D.anc k then tileRes D k ω (r E) _ else _) =
        if D.anc k = D.anc k then tileRes D k ω' (r E) _ else _
      rw [ite_eq_left rfl, ite_eq_left rfl]
      exact tileRes_unread D k (r E) _ h
    · exact (ite_eq_right hc).trans (ite_eq_right hc).symm
  out _ := rfl

/-- The seeds of `ω`, `ω'` differ only in later flips (not the next one) of sites in `S`. -/
def SeedDiff (sch : SweepSchedule P H Ω s) (S : Finset (Torus3D H.L)) (ω ω' : Ω) : Prop :=
  ∀ k c, sch.seed k ω c ≠ sch.seed k ω' c → ∃ (z : {z // z ∈ (sch.cfg k).U_phys}) (r : Fin (H.m - s)),
    c = .phys z r ∧ z.1 ∈ S ∧ r.val ≠ 0

/-- The site is active and not pending. -/
def Fresh (q : SRec) : Prop := q.site.kind ≠ .terminal ∧ q.site.pending = false

lemma not_fresh_of_reject {Q : Finset (Torus3D H.L)} {rec : Torus3D H.L → SiteData} {x : Torus3D H.L}
    (hx : x ∈ Q) {q : SiteData} (h1 : q.pending = (rejectRec Q rec x).pending)
    (h2 : (rejectRec Q rec x).kind = .terminal → q.kind = .terminal) (h3 : q.kind ≠ .terminal)
    (h4 : q.pending = false) : False := by
  unfold rejectRec at h1 h2
  by_cases hk : (rec x).kind = .terminal
  · rw [ite_eq_right fun h' => h'.2 hk] at h2
    exact h3 (h2 hk)
  · rw [ite_eq_left ⟨hx, hk⟩] at h1
    exact Bool.noConfusion (h4.symm.trans h1)

/-- A fresh site of the tested region is there only after an accepted trial, in which it stayed
active and was fresh before. -/
theorem tileOut_fresh (D : SweepLoc sch) (k : Fin sch.nT) (r : Torus3D H.L → SRec) (e : ℝ) (ω : Ω)
    {x : Torus3D H.L} (hx : x ∈ (sch.cfg k).Q_test) (hxB : x ∈ D.B k)
    (h : Fresh (tileOut sch D.sg k (D.B k) e r ω (tileDec sch D.sg k (D.B k) e r ω) x)) :
    MidBound (sch.cfg k) sch.A_pass (firstRun D k r e ω) ∧
      ((firstRun D k r e ω (sch.cfg k).numSlots).curSt.site x).kind ≠ .terminal ∧ Fresh (r x) := by
  unfold tileOut at h
  cases hacc : (tileDec sch D.sg k (D.B k) e r ω).accept with
  | true =>
    rw [ite_eq_left hacc] at h
    have hp := locRun_pend (sch.cfg k) e (fun i => (r i).site) (fun i => (r i).mass)
      (fun i => D.sg (r i).site.a) sch.A_pass (sch.cfg k).numSlots (sch.seed k ω) hxB
    exact ⟨(tileDec_accept_iff D k r e ω).mp hacc, h.1, fun h' => h.1 (hp.2 h'), hp.1.symm.trans h.2⟩
  | false =>
    rw [ite_eq_right (by rw [hacc]; decide)] at h
    cases hr : (tileDec sch D.sg k (D.B k) e r ω).retry with
    | none => rw [hr] at h; exact (not_fresh_of_reject hx rfl id h.1 h.2).elim
    | some ω₂ =>
      rw [hr] at h
      have hp := locRun_pend (sch.retryCfg k) e (rejectRec (sch.cfg k).Q_test fun i => (r i).site)
        (fun i => (r i).mass) (fun i => D.sg (r i).site.a) sch.A_pass (sch.retryCfg k).numSlots ω₂ hxB
      exact (not_fresh_of_reject hx hp.1 hp.2 h.1 h.2).elim

/-- **A tile step does not see later flips of sites which are active and not pending after it.** -/
theorem tileLayer_unread_flips {D : SweepLoc sch} (hD : SweepLocOK D) (k : Fin sch.nT) (u v : ℝ)
    (hU : (sch.cfg k).U_phys ⊆ (sch.cfg k).Q_test) {S : Finset (Torus3D H.L)} {ω ω' : Ω}
    (hdiff : SeedDiff sch S ω ω') (C : Torus3D H.L → Finset ℝ) (r : ℝ → Torus3D H.L → SRec) (E : ℝ)
    (hS : ∀ x ∈ S, Fresh (stepRec (tileLayer D k) u v ω C r E x)) :
    Unread (tileLayer D k) u v ω ω' C r E := by
  refine tileLayer_unread D k u v C r E fun c hc => ?_
  by_contra hne
  obtain ⟨z, q, rfl, hzS, hq⟩ := hdiff k c hne
  have hzQ := hU z.2
  have hf := hS z.1 hzS
  rw [stepRec_tileLayer hD k u v ω C r E z.1] at hf
  unfold tileNext at hf
  rw [ite_eq_left hzQ] at hf
  obtain ⟨hmid, hk, _⟩ := tileOut_fresh D k (r E) _ ω hzQ ((hD.box k).test hzQ) hf
  exact hk (iterFree_read_terminal (sch.cfg k) sch.A_pass (sch.seed k ω) _ rfl rfl rfl rfl
    (sch.cfg k).numSlots le_rfl hmid.no_alarm z q hq hc)

/-- A site which is active and not pending after a tile step was so before it. -/
theorem fresh_back {D : SweepLoc sch} (hD : SweepLocOK D) (k : Fin sch.nT) (u v : ℝ) (ω : Ω)
    (C : Torus3D H.L → Finset ℝ) (r : ℝ → Torus3D H.L → SRec) (E : ℝ) {x : Torus3D H.L}
    (h : Fresh (stepRec (tileLayer D k) u v ω C r E x)) : Fresh (r E x) := by
  rw [stepRec_tileLayer hD k u v ω C r E x] at h
  unfold tileNext at h
  by_cases hx : x ∈ (sch.cfg k).Q_test
  · rw [ite_eq_left hx] at h
    exact (tileOut_fresh D k (r E) _ ω hx ((hD.box k).test hx) h).2.2
  · rw [ite_eq_right hx] at h; exact h

theorem sweepPre_fresh_back {D : SweepLoc sch} (hD : SweepLocOK D) (u v : ℝ) (ω : Ω)
    (p0 : (Torus3D H.L → Finset ℝ) × (ℝ → Torus3D H.L → SRec)) (E : ℝ) {x : Torus3D H.L} {i j : ℕ}
    (hij : i ≤ j) (hj : j ≤ sch.order.length) (h : Fresh ((sweepPre D u v ω p0 j).2 E x)) :
    Fresh ((sweepPre D u v ω p0 i).2 E x) := by
  induction hij with
  | refl => exact h
  | @step n _ ih =>
    rw [sweepPre_succ D u v ω p0 n hj] at h
    exact ih (by omega) (fresh_back hD _ u v ω _ _ E h)

/-- **(R3) for the sweep.**  If the sites of `S` are active and not pending after `j` tiles at the
energy `E` along `ω`, a sample which differs only in their later flips has the same cells at `E` and
the same records at `E`. -/
theorem sweepPre_unread_flips {D : SweepLoc sch} (hD : SweepLocOK D) (u v : ℝ)
    (hU : ∀ k, (sch.cfg k).U_phys ⊆ (sch.cfg k).Q_test) {S : Finset (Torus3D H.L)} {ω ω' : Ω}
    (hdiff : SeedDiff sch S ω ω') {p0 p0' : (Torus3D H.L → Finset ℝ) × (ℝ → Torus3D H.L → SRec)}
    (h0 : NodeConst p0.1 p0.2) (h0' : NodeConst p0'.1 p0'.2) {E : ℝ}
    (hini : ∀ x, SameAt p0.1 p0'.1 p0.2 p0'.2 E x) (j : ℕ) (hj : j ≤ sch.order.length)
    (hS : ∀ x ∈ S, Fresh ((sweepPre D u v ω p0 j).2 E x)) (x : Torus3D H.L) :
    SameAt (sweepPre D u v ω p0 j).1 (sweepPre D u v ω' p0' j).1 (sweepPre D u v ω p0 j).2
      (sweepPre D u v ω' p0' j).2 E x := by
  induction j generalizing x with
  | zero => exact hini x
  | succ j ih =>
    have hS' : ∀ x ∈ S, Fresh ((sweepPre D u v ω p0 j).2 E x) := fun x hx =>
      sweepPre_fresh_back hD u v ω p0 E (Nat.le_succ j) hj (hS x hx)
    have I := ih (by omega) hS'
    rw [sweepPre_succ D u v ω p0 j hj] at hS ⊢
    rw [sweepPre_succ D u v ω' p0' j hj]
    exact sameAt_step (tileLayer_reads hD _) (sweepPre_const hD u v ω h0 j (by omega))
      (sweepPre_const hD u v ω' h0' j (by omega)) I
      (tileLayer_unread_flips hD _ u v (hU _) hdiff _ _ E hS) x

end

end Anderson3D.GapLoc
