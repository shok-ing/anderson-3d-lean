import Anderson3D.GapLocDisc
import Anderson3D.GapLocLayer
import Anderson3D.GapAExec2

/-!
# Replay locality: one tile of the stored run and of the exact sweep

A stored site record `SRec` is a site record without its exact value, a mass and a guard flag.
`tileOut` processes one tile on the stored records of the box `B`; its decision is `locDecision` at
the representative energy.  `storedEq_tileStep`: if the exact accumulator `acc` has the stored
records `r` at every site, then after `tileStepM` with this decision it has the records
`tileNext r`.  `tileLayer` is the corresponding `LayerStep`.
-/

namespace Anderson3D.GapLoc

open scoped BigOperators
open Anderson3D Anderson3D.StageState Anderson3D.OrdinaryTile Anderson3D.GapA.Exec
open AndersonTools

noncomputable section

/-! ## 1. Entering states -/

section Init

variable {P : ScaleParams} {H : HorizonConfig P} {s l : ℕ}

lemma eraseExact_preconvert (t : ℝ) {d e : SiteData} (h : eraseExact d = eraseExact e) :
    eraseExact (preconvertSite t d) = eraseExact (preconvertSite t e) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := eraseExact_eq_iff.mp h
  unfold preconvertSite
  by_cases hc : d.kind = .coupled
  · rw [ite_eq_left hc, ite_eq_left (h1.symm.trans hc)]
    refine eraseExact_eq_iff.mpr ⟨rfl, ?_, ?_, ?_, h5, h6⟩ <;> · dsimp only; rw [h2, h4]
  · rw [ite_eq_right hc, ite_eq_right fun h' => hc (h1.trans h')]; exact h

/-- The box contains the guard range of every slot. -/
def GuardIn (T : TileConfig P H s l) (B : Finset (Torus3D H.L)) : Prop :=
  ∀ x ∈ T.Q_tile, ∀ z, ResetGeom.torusLinfDist H.L x z ≤ 10 * T.B_cap * T.R0 → z ∈ B

lemma GuardIn.cascade {T : TileConfig P H s l} {B : Finset (Torus3D H.L)} (h : GuardIn T B) :
    CascadeIn T B := fun x hx z hz => h x hx z (hz.trans (Nat.mul_le_mul_right _ (by
      have := T.hB_ge; omega)))

lemma mem_active_congr {st st' : GlobalStageState H.L} {i : Torus3D H.L}
    (h : eraseExact (st.site i) = eraseExact (st'.site i)) : i ∈ st.activeSet ↔ i ∈ st'.activeSet := by
  simp only [GlobalStageState.activeSet, Finset.mem_filter, Finset.mem_univ, true_and,
    (eraseExact_eq_iff.mp h).1]

lemma mem_pending_congr {st st' : GlobalStageState H.L} {i : Torus3D H.L}
    (h : eraseExact (st.site i) = eraseExact (st'.site i)) :
    i ∈ st.pendingSet ↔ i ∈ st'.pendingSet := by
  obtain ⟨h1, _, _, _, h5, _⟩ := eraseExact_eq_iff.mp h
  simp only [GlobalStageState.pendingSet, Finset.mem_filter, Finset.mem_univ, true_and, h1, h5]

/-- The preconverted set is a function of the stored records in the box. -/
lemma preconvSet_congr {T : TileConfig P H s l} {B : Finset (Torus3D H.L)} (hB : GuardIn T B)
    {st st' : GlobalStageState H.L}
    (h : ∀ i ∈ B, eraseExact (st.site i) = eraseExact (st'.site i)) :
    T.preconvSet st = T.preconvSet st' := by
  have key : ∀ {u u' : GlobalStageState H.L}, (∀ i ∈ B, eraseExact (u.site i) = eraseExact (u'.site i)) →
      T.preconvSet u ⊆ T.preconvSet u' := by
    intro u u' h
    unfold TileConfig.preconvSet
    split_ifs
    · intro x hx
      obtain ⟨hq, ha⟩ := Finset.mem_inter.mp hx
      exact Finset.mem_inter.mpr ⟨hq, (mem_active_congr (h x (hB.cascade.tile hq))).mp ha⟩
    · intro x hx
      obtain ⟨hq, ha⟩ := Finset.mem_inter.mp hx
      refine Finset.mem_inter.mpr ⟨hq, ?_⟩
      have hxB := hB.cascade.tile hq
      rcases Finset.mem_union.mp ha with hp | hg
      · exact Finset.mem_union_left _ ((mem_pending_congr (h x hxB)).mp hp)
      · obtain ⟨hact, p, hp, hd⟩ := Finset.mem_filter.mp hg
        exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨(mem_active_congr (h x hxB)).mp hact, p,
          (mem_pending_congr (h p (hB x hq p hd))).mp hp, hd⟩)
  exact Finset.Subset.antisymm (key h) (key fun i hi => (h i hi).symm)

/-- **Entering states with the same stored data in the box.** -/
theorem discEq_init {T : TileConfig P H s l} {B : Finset (Torus3D H.L)} (hB : GuardIn T B)
    {st st' : GlobalStageState H.L} {m m' : Torus3D H.L → ℝ} {σ σ' : Torus3D H.L → Bool}
    (h : ∀ i ∈ B, eraseExact (st.site i) = eraseExact (st'.site i))
    (hm : ∀ i ∈ B, (st.site i).kind ≠ .terminal → m i = m' i) (hσ : ∀ i ∈ B, σ i = σ' i) :
    DiscEq T B (initTileExecStateM T st m σ) (initTileExecStateM T st' m' σ') := by
  have hS := preconvSet_congr hB h
  have hsub : ∀ i ∈ T.preconvSet st', (st.site i).kind ≠ .terminal := by
    intro i hi
    rw [← hS] at hi
    unfold TileConfig.preconvSet at hi
    have hact : i ∈ st.activeSet := by
      split_ifs at hi
      · exact (Finset.mem_inter.mp hi).2
      · rcases Finset.mem_union.mp (Finset.mem_inter.mp hi).2 with hp | hg
        · simp only [GlobalStageState.pendingSet, GlobalStageState.activeSet, Finset.mem_filter,
            Finset.mem_univ, true_and] at hp ⊢
          exact hp.1
        · exact (Finset.mem_filter.mp hg).1
    exact (Finset.mem_filter.mp hact).2
  have hsite : ∀ i ∈ B, eraseExact ((preconvertStateM T.t st m (T.preconvSet st)).site i) =
      eraseExact ((preconvertStateM T.t st' m' (T.preconvSet st')).site i) := by
    intro i hi
    unfold preconvertStateM
    dsimp only
    rw [hS]
    split_ifs with hc
    · rw [hm i hi (hsub i hc)]; exact eraseExact_preconvert _ (h i hi)
    · exact h i hi
  refine ⟨rfl, rfl, rfl, rfl, rfl, hsite, hσ, fun i hi => ?_⟩
  change (if i ∈ (preconvertStateM T.t st m (T.preconvSet st)).activeSet then m i else 0) =
    if i ∈ (preconvertStateM T.t st' m' (T.preconvSet st')).activeSet then m' i else 0
  have hiff := mem_active_congr (hsite i hi)
  by_cases ha : i ∈ (preconvertStateM T.t st m (T.preconvSet st)).activeSet
  · rw [ite_eq_left ha, ite_eq_left (hiff.mp ha)]
    refine hm i hi fun hk => (Finset.mem_filter.mp ha).2 ?_
    change (if i ∈ T.preconvSet st then preconvertSite (m i * T.t) (st.site i) else st.site i).kind = _
    split_ifs
    · exact (preconvertSite_kind_terminal_iff _ _).2 hk
    · exact hk
  · rw [ite_eq_right ha, ite_eq_right fun h' => ha (hiff.mpr h')]

/-- The stored trial starts from the stored data of the exact trial. -/
theorem discEq_locInit {T : TileConfig P H s l} {B : Finset (Torus3D H.L)} (hB : GuardIn T B)
    {st : GlobalStageState H.L} {m m' : Torus3D H.L → ℝ} {σ σ' : Torus3D H.L → Bool}
    {rec : Torus3D H.L → SiteData} (E : ℝ) (h : ∀ i ∈ B, eraseExact (st.site i) = eraseExact (rec i))
    (hm : ∀ i ∈ B, (st.site i).kind ≠ .terminal → m i = m' i) (hσ : ∀ i ∈ B, σ i = σ' i) :
    DiscEq T B (initTileExecStateM T st m σ) (locInit T B E rec m' σ') := by
  have h1 : DiscEq T B (initTileExecStateM T st m σ)
      (initTileExecStateM T (locState B s (H.clock s) (H.clock 0) E rec)
        (fun i => if i ∈ B then m' i else 0) (fun i => if i ∈ B then σ' i else false)) := by
    refine discEq_init hB (fun i hi => ?_) (fun i hi hk => ?_) fun i hi => ?_
    · unfold locState; dsimp only; rw [ite_eq_left hi]; exact h i hi
    · rw [ite_eq_left hi]; exact hm i hi hk
    · rw [ite_eq_left hi]; exact hσ i hi
  exact ⟨h1.idx, h1.rem, h1.stop, h1.alarm, h1.marks, h1.site, h1.sign, h1.mass⟩

/-- The stored trial reads only the box. -/
lemma locInit_congr (T : TileConfig P H s l) (B : Finset (Torus3D H.L)) (E : ℝ)
    {rec rec' : Torus3D H.L → SiteData} {m m' : Torus3D H.L → ℝ} {σ σ' : Torus3D H.L → Bool}
    (h : ∀ i ∈ B, rec i = rec' i) (hm : ∀ i ∈ B, m i = m' i) (hσ : ∀ i ∈ B, σ i = σ' i) :
    locInit T B E rec m σ = locInit T B E rec' m' σ' := by
  have h1 : locState B s (H.clock s) (H.clock 0) E rec = locState B s (H.clock s) (H.clock 0) E rec' := by
    unfold locState; congr 1; funext i; split_ifs with hi
    · rw [h i hi]
    · rfl
  have h2 : (fun i => if i ∈ B then m i else 0) = fun i => if i ∈ B then m' i else 0 := by
    funext i; split_ifs with hi
    · exact hm i hi
    · rfl
  have h3 : (fun i => if i ∈ B then σ i else false) = fun i => if i ∈ B then σ' i else false := by
    funext i; split_ifs with hi
    · exact hσ i hi
    · rfl
  unfold locInit
  rw [h1, h2, h3]

/-- **Sites outside the cascade range of the slots keep their record and their mass.** -/
theorem iterFree_off (T : TileConfig P H s l) (A_pass : ℝ) (ω : TileOmega P H T)
    (ini : TileExecState P H T) (h0 : ini.stepIdx = 0) (hst : ini.stopped = ini.spatialAlarm)
    (hrs : ini.remSlots = T.slotList) {i : Torus3D H.L}
    (hi : ∀ x ∈ T.Q_tile, ¬ ResetGeom.torusLinfDist H.L x i ≤ (T.B_cap + 1) * T.R0) (k : ℕ)
    (hk : k ≤ T.numSlots) :
    (iterFree T A_pass ω ini k).curSt.site i = ini.curSt.site i ∧
      (iterFree T A_pass ω ini k).portMass i = ini.portMass i := by
  induction k with
  | zero => exact ⟨rfl, rfl⟩
  | succ k ih =>
    obtain ⟨I1, I2⟩ := ih (by omega)
    have hidx := iterFree_stepIdx T A_pass ω ini h0 k
    have hs := iterFree_stopped T A_pass ω ini hst k
    rw [iterFree_succ, ← I1, ← I2]
    cases hal : (iterFree T A_pass ω ini k).spatialAlarm
    · have S := slotInv_iterFree T A_pass ω ini h0 hst hrs k (by omega) hal
      have hkk : (iterFree T A_pass ω ini k).stepIdx < T.numSlots := by omega
      have hrem : (omegaLehmer T ω ⟨(iterFree T A_pass ω ini k).stepIdx, hkk⟩).val <
          (iterFree T A_pass ω ini k).remSlots.length := by
        have h' := (omegaLehmer T ω ⟨(iterFree T A_pass ω ini k).stepIdx, hkk⟩).isLt
        rw [S.len]; dsimp only at h'; omega
      have hxQ := S.sub _ (List.getElem_mem hrem)
      have hE := (freeStep_cases T A_pass ω _ hkk (hs.trans hal) hrem).2
      generalize (iterFree T A_pass ω ini k).remSlots[
        (omegaLehmer T ω ⟨(iterFree T A_pass ω ini k).stepIdx, hkk⟩).val]'hrem = x at *
      have hne : i ≠ x := by
        rintro rfl; exact hi i hxQ (by rw [linf_self]; exact Nat.zero_le _)
      have hnq : i ∉ (slotCascade T ω (iterFree T A_pass ω ini k) x).queried := fun hq =>
        hi x hxQ ((bfsCascade_invariants T.B_cap T.R0 (by have := T.hB_ge; omega) _ _ _ x).2.1 i hq)
      cases hE with
      | skip _ hsite _ _ hmass _ => rw [hsite, hmass]; exact ⟨rfl, rfl⟩
      | aux _ _ hsite _ _ hmass _ =>
        rw [hsite, hmass]; exact ⟨ite_eq_right hne, ite_eq_right hne⟩
      | flip _ _ _ hsite _ _ hmass _ =>
        rw [hsite, hmass]; exact ⟨ite_eq_right hne, ite_eq_right hne⟩
      | cascade _ _ _ _ hsite _ _ hmass _ =>
        rw [hsite, hmass]; exact ⟨ite_eq_right hnq, ite_eq_right hnq⟩
      | abort _ _ _ _ hsite _ _ hmass _ => rw [hsite, hmass]; exact ⟨rfl, rfl⟩
    · rw [stepTileExec_stopped_true T A_pass ω _ (hs.trans hal)]
      exact ⟨rfl, rfl⟩

end Init

/-! ## 2. One tile -/

/-- Stored record of a site inside a sweep. -/
structure SRec where
  site : SiteData
  mass : ℝ
  guard : Bool

section Tile

variable {P : ScaleParams} {H : HorizonConfig P} {Ω : Type} {s : ℕ}

/-- Decision for tile `k` from the stored records `r` in the box `B` at the energy `e`; the saved
signs are read off the stored fields `a` by `sg`. -/
def tileDec (sch : SweepSchedule P H Ω s) (sg : ℝ → Bool) (k : Fin sch.nT) (B : Finset (Torus3D H.L))
    (e : ℝ) (r : Torus3D H.L → SRec) (ω : Ω) : TileDecision sch k :=
  locDecision sch k B e (fun i => (r i).site) (fun i => (r i).mass) (fun i => sg (r i).site.a)
    (sch.seed k ω)

/-- Records written by tile `k` under the decision `d`. -/
def tileOut (sch : SweepSchedule P H Ω s) (sg : ℝ → Bool) (k : Fin sch.nT) (B : Finset (Torus3D H.L))
    (e : ℝ) (r : Torus3D H.L → SRec) (ω : Ω) (d : TileDecision sch k) (i : Torus3D H.L) : SRec :=
  if d.accept then
    let fin := locRun (sch.cfg k) B e (fun i => (r i).site) (fun i => (r i).mass)
      (fun i => sg (r i).site.a) sch.A_pass (sch.cfg k).numSlots (sch.seed k ω)
    ⟨eraseExact (fin.curSt.site i), fin.portMass i, (r i).guard || decide (i ∈ (sch.cfg k).preconvSet
      (locState B s (H.clock s) (H.clock 0) e fun i => (r i).site))⟩
  else
    match d.retry with
    | some ω' =>
      let fin := locRun (sch.retryCfg k) B e (rejectRec (sch.cfg k).Q_test fun i => (r i).site)
        (fun i => (r i).mass) (fun i => sg (r i).site.a) sch.A_pass (sch.retryCfg k).numSlots ω'
      ⟨eraseExact (fin.curSt.site i), fin.portMass i, (r i).guard⟩
    | none => ⟨eraseExact (rejectRec (sch.cfg k).Q_test (fun i => (r i).site) i), (r i).mass, (r i).guard⟩

/-- Records after tile `k`: only `Q_test` changes. -/
def tileNext (sch : SweepSchedule P H Ω s) (sg : ℝ → Bool) (k : Fin sch.nT) (B : Finset (Torus3D H.L))
    (e : ℝ) (r : Torus3D H.L → SRec) (ω : Ω) (d : TileDecision sch k) (i : Torus3D H.L) : SRec :=
  if i ∈ (sch.cfg k).Q_test then tileOut sch sg k B e r ω d i else r i

/-- The exact accumulator has the stored records `r`.  Masses are compared on active sites. -/
structure StoredEq (sch : SweepSchedule P H Ω s) (acc : SweepAccM H.L sch.nT)
    (r : Torus3D H.L → SRec) : Prop where
  site : ∀ i, eraseExact (acc.st.site i) = eraseExact (r i).site
  mass : ∀ i, (acc.st.site i).kind ≠ .terminal → acc.mass i = (r i).mass
  guard : ∀ i, (r i).guard = true ↔ i ∈ acc.guards

/-- What the box of tile `k` must contain. -/
structure BoxOK (sch : SweepSchedule P H Ω s) (k : Fin sch.nT) (B : Finset (Torus3D H.L)) : Prop where
  main : GuardIn (sch.cfg k) B
  retry : GuardIn (sch.retryCfg k) B
  test : (sch.cfg k).Q_test ⊆ B
  casc : ∀ x ∈ (sch.cfg k).Q_tile, ∀ z : Torus3D H.L,
    ResetGeom.torusLinfDist H.L x z ≤ ((sch.cfg k).B_cap + 1) * (sch.cfg k).R0 → z ∈ (sch.cfg k).Q_test
  casc' : ∀ x ∈ (sch.retryCfg k).Q_tile, ∀ z : Torus3D H.L,
    ResetGeom.torusLinfDist H.L x z ≤ ((sch.retryCfg k).B_cap + 1) * (sch.retryCfg k).R0 →
      z ∈ (sch.cfg k).Q_test

/-- Final stored records of an exact trial and of the stored trial. -/
theorem trial_end {l : ℕ} {T : TileConfig P H s l} {B Q : Finset (Torus3D H.L)} (hB : GuardIn T B)
    (hQ : Q ⊆ B) (hcasc : ∀ x ∈ T.Q_tile, ∀ z : Torus3D H.L,
      ResetGeom.torusLinfDist H.L x z ≤ (T.B_cap + 1) * T.R0 → z ∈ Q) (A_pass : ℝ) (ω : TileOmega P H T)
    {st : GlobalStageState H.L} {m m' : Torus3D H.L → ℝ} {σ σ' : Torus3D H.L → Bool}
    {rec : Torus3D H.L → SiteData} (e : ℝ) (h : ∀ i, eraseExact (st.site i) = eraseExact (rec i))
    (hm : ∀ i, (st.site i).kind ≠ .terminal → m i = m' i) (hσ : ∀ i, σ i = σ' i) (i : Torus3D H.L) :
    let X := runTileFreeM T st m σ A_pass T.numSlots ω
    let Y := locRun T B e rec m' σ' A_pass T.numSlots ω
    (i ∈ Q → eraseExact (X.curSt.site i) = eraseExact (Y.curSt.site i) ∧ X.portMass i = Y.portMass i) ∧
    (i ∉ Q → X.curSt.site i = st.site i ∧ ((st.site i).kind ≠ .terminal → X.portMass i = m i)) := by
  intro X Y
  have hini := discEq_locInit (T := T) (σ := σ) (σ' := σ') (m := m) (m' := m') hB e
    (fun i _ => h i) (fun i _ => hm i) fun i _ => hσ i
  have hD := discEq_iterFree hB.cascade A_pass ω hini rfl rfl rfl T.numSlots le_rfl
  refine ⟨fun hi => ⟨hD.site i (hQ hi), hD.mass i (hQ hi)⟩, fun hi => ?_⟩
  have hoff := iterFree_off T A_pass ω (initTileExecStateM T st m σ) rfl rfl rfl (i := i)
    (fun x hx hd => hi (hcasc x hx i hd)) T.numSlots le_rfl
  have hnp : i ∉ T.preconvSet st := fun hp => by
    have hq : i ∈ T.Q_tile := by
      unfold TileConfig.preconvSet at hp
      split_ifs at hp <;> exact (Finset.mem_inter.mp hp).1
    exact hi (hcasc i hq i (by rw [linf_self]; exact Nat.zero_le _))
  have hs : (initTileExecStateM T st m σ).curSt.site i = st.site i := ite_eq_right hnp
  refine ⟨hoff.1.trans hs, fun hk => hoff.2.trans ?_⟩
  change (if i ∈ (initTileExecStateM T st m σ).curSt.activeSet then m i else 0) = m i
  refine ite_eq_left (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩)
  rw [hs]; exact hk

lemma eraseExact_idem (d : SiteData) : eraseExact (eraseExact d) = eraseExact d := rfl

lemma eraseExact_reject {Q : Finset (Torus3D H.L)} {st : GlobalStageState H.L}
    {rec : Torus3D H.L → SiteData} (h : ∀ i, eraseExact (st.site i) = eraseExact (rec i))
    (i : Torus3D H.L) :
    eraseExact ((markPending st (Q ∩ st.activeSet)).site i) = eraseExact (rejectRec Q rec i) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := eraseExact_eq_iff.mp (h i)
  unfold markPending rejectRec
  dsimp only
  have hiff : (i ∈ Q ∩ st.activeSet ∧ (st.site i).kind ≠ .terminal) ↔
      (i ∈ Q ∧ (rec i).kind ≠ .terminal) := by
    rw [← h1]
    simp only [Finset.mem_inter, GlobalStageState.activeSet, Finset.mem_filter, Finset.mem_univ,
      true_and]
    tauto
  by_cases hc : i ∈ Q ∧ (rec i).kind ≠ .terminal
  · rw [ite_eq_left (hiff.mpr hc), ite_eq_left hc]
    exact eraseExact_eq_iff.mpr ⟨h1, h2, h3, h4, rfl, h6⟩
  · rw [ite_eq_right fun h' => hc (hiff.mp h'), ite_eq_right hc]; exact h i

/-- **One tile: the exact sweep has the stored records of the stored run**, for every decision. -/
theorem storedEq_tileStep {sch : SweepSchedule P H Ω s} {sg : ℝ → Bool}
    (hsg : ∀ st v, sch.signOf st v = sg (st.site v).a) {k : Fin sch.nT} {B : Finset (Torus3D H.L)}
    (hB : BoxOK sch k B) (e : ℝ) (ω : Ω) {acc : SweepAccM H.L sch.nT} {r : Torus3D H.L → SRec}
    (h : StoredEq sch acc r) (d : TileDecision sch k) :
    StoredEq sch (tileStepM sch ω acc k d) (tileNext sch sg k B e r ω d) := by
  have hσ : ∀ i, sch.signOf acc.st i = sg (r i).site.a := fun i => by
    rw [hsg, (eraseExact_eq_iff.mp (h.site i)).2.1]
  have hrej := eraseExact_reject (Q := (sch.cfg k).Q_test) h.site
  have hkrej : ∀ i, ((rollbackM sch acc k).site i).kind = (acc.st.site i).kind := markPending_kind _ _
  cases hacc : d.accept with
  | true =>
    have key := trial_end hB.main hB.test hB.casc sch.A_pass (sch.seed k ω) e h.site h.mass hσ
    rw [tileStepM_accept sch ω acc k d hacc]
    have hout : ∀ i, i ∈ (sch.cfg k).Q_test → tileNext sch sg k B e r ω d i = _ := fun i hi =>
      (ite_eq_left hi).trans (ite_eq_left hacc)
    have hoff : ∀ i, i ∉ (sch.cfg k).Q_test → tileNext sch sg k B e r ω d i = r i := fun i hi =>
      ite_eq_right hi
    refine ⟨fun i => ?_, fun i hk => ?_, fun i => ?_⟩
    · by_cases hi : i ∈ (sch.cfg k).Q_test
      · rw [hout i hi]; exact ((key i).1 hi).1
      · rw [hoff i hi]; exact (congrArg eraseExact ((key i).2 hi).1).trans (h.site i)
    · by_cases hi : i ∈ (sch.cfg k).Q_test
      · rw [hout i hi]; exact ((key i).1 hi).2
      · rw [hoff i hi]
        have hk' : (acc.st.site i).kind ≠ .terminal := by
          have := congrArg SiteData.kind ((key i).2 hi).1
          exact fun h' => hk (this.trans h')
        exact (((key i).2 hi).2 hk').trans (h.mass i hk')
    · have hS : (sch.cfg k).preconvSet (locState B s (H.clock s) (H.clock 0) e fun i => (r i).site) =
          (sch.cfg k).preconvSet acc.st := preconvSet_congr hB.main fun i hi => by
        unfold locState; dsimp only; rw [ite_eq_left hi]; exact (h.site i).symm
      by_cases hi : i ∈ (sch.cfg k).Q_test
      · rw [hout i hi, hS]
        simp only [Bool.or_eq_true, decide_eq_true_eq, Finset.mem_union, h.guard i]
      · rw [hoff i hi, h.guard i]
        refine ⟨fun h' => Finset.mem_union_left _ h', fun h' => (Finset.mem_union.mp h').resolve_right
          fun hp => hi ?_⟩
        have hq : i ∈ (sch.cfg k).Q_tile := by
          unfold TileConfig.preconvSet at hp
          split_ifs at hp <;> exact (Finset.mem_inter.mp hp).1
        exact (sch.cfg k).hslots_sub_test hq
  | false =>
    cases hr : d.retry with
    | none =>
      rw [tileStepM_none sch ω acc k d hacc hr]
      have hout : ∀ i, i ∈ (sch.cfg k).Q_test → tileNext sch sg k B e r ω d i =
          ⟨eraseExact (rejectRec (sch.cfg k).Q_test (fun i => (r i).site) i), (r i).mass, (r i).guard⟩ :=
        fun i hi => by unfold tileNext tileOut; rw [ite_eq_left hi, hacc, hr]; rfl
      have hoff : ∀ i, i ∉ (sch.cfg k).Q_test → tileNext sch sg k B e r ω d i = r i := fun i hi =>
        ite_eq_right hi
      refine ⟨fun i => ?_, fun i hk => ?_, fun i => ?_⟩
      · by_cases hi : i ∈ (sch.cfg k).Q_test
        · rw [hout i hi]; exact hrej i
        · rw [hoff i hi]
          refine (hrej i).trans (congrArg eraseExact ?_)
          exact ite_eq_right fun h' => hi h'.1
      · have hk' : (acc.st.site i).kind ≠ .terminal := (hkrej i) ▸ hk
        by_cases hi : i ∈ (sch.cfg k).Q_test
        · rw [hout i hi]; exact h.mass i hk'
        · rw [hoff i hi]; exact h.mass i hk'
      · by_cases hi : i ∈ (sch.cfg k).Q_test
        · rw [hout i hi]; exact h.guard i
        · rw [hoff i hi]; exact h.guard i
    | some ω' =>
      have hσ' : ∀ i, sch.signOf (rollbackM sch acc k) i = sg (r i).site.a := fun i => by
        rw [← hσ i, hsg, hsg]
        congr 1
        unfold rollbackM markPending; dsimp only; split_ifs <;> rfl
      have key := trial_end hB.retry hB.test hB.casc' sch.A_pass ω' e hrej
        (fun i hk => h.mass i (by rw [← hkrej i]; exact hk)) hσ'
      rw [tileStepM_retry sch ω acc k d hacc ω' hr]
      have hout : ∀ i, i ∈ (sch.cfg k).Q_test → tileNext sch sg k B e r ω d i =
          let fin := locRun (sch.retryCfg k) B e (rejectRec (sch.cfg k).Q_test fun i => (r i).site)
            (fun i => (r i).mass) (fun i => sg (r i).site.a) sch.A_pass (sch.retryCfg k).numSlots ω'
          ⟨eraseExact (fin.curSt.site i), fin.portMass i, (r i).guard⟩ :=
        fun i hi => by unfold tileNext tileOut; rw [ite_eq_left hi, hacc, hr]; rfl
      have hoff : ∀ i, i ∉ (sch.cfg k).Q_test → tileNext sch sg k B e r ω d i = r i := fun i hi =>
        ite_eq_right hi
      refine ⟨fun i => ?_, fun i hk => ?_, fun i => ?_⟩
      · by_cases hi : i ∈ (sch.cfg k).Q_test
        · rw [hout i hi]; exact ((key i).1 hi).1
        · rw [hoff i hi]
          refine (congrArg eraseExact ((key i).2 hi).1).trans ((hrej i).trans (congrArg eraseExact ?_))
          exact ite_eq_right fun h' => hi h'.1
      · by_cases hi : i ∈ (sch.cfg k).Q_test
        · rw [hout i hi]; exact ((key i).1 hi).2
        · rw [hoff i hi]
          have hk' : ((rollbackM sch acc k).site i).kind ≠ .terminal := by
            have := congrArg SiteData.kind ((key i).2 hi).1
            exact fun h' => hk (this.trans h')
          exact (((key i).2 hi).2 hk').trans (h.mass i (by rw [← hkrej i]; exact hk'))
      · by_cases hi : i ∈ (sch.cfg k).Q_test
        · rw [hout i hi]; exact h.guard i
        · rw [hoff i hi]; exact h.guard i

/-- Stored records of the initial accumulator. -/
lemma storedEq_init (sch : SweepSchedule P H Ω s) (st : GlobalStageState H.L) :
    StoredEq sch (SweepAccM.init sch.nT st) fun i => ⟨eraseExact (st.site i), 1, false⟩ :=
  ⟨fun _ => rfl, fun _ _ => rfl, fun i => ⟨fun h => Bool.noConfusion h, fun h => absurd h (Finset.notMem_empty i)⟩⟩

end Tile

end

end Anderson3D.GapLoc
