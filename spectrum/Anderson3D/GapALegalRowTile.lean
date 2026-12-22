import Anderson3D.GapALegalRowConv
import Anderson3D.GapLocIface

/-!
# Part A, O3: the records of the exact tile run are exact differences

* `ofAcc t st mass`: the mixed-mass state of the sweep accumulator; `ofExec T st`: of a tile state.
* `ExecOK`: the stored inverse and square roots of a tile state are consistent (part of
  `TilePrestateCondP`); then the tile quantities are those of `ofExec T st`.
* `Tracked T ini st`: the cumulative records of `st` are the differences of the quantities at `st`
  and at `ini`, at survivors; the state has changed only on `editedSet ⊆ K_0`.
  `tracked_runTileFreeM`: true along the free run for every sample.
-/

namespace Anderson3D.GapALegal

open Anderson3D Anderson3D.StageState Anderson3D.SweepReset Anderson3D.OrdinaryTile
open AndersonTools

noncomputable section

/-- Mixed-mass state of a global state with port masses (masses of terminal sites are dropped). -/
def ofAcc {L : ℕ} [NeZero L] (t : ℝ) (st : GlobalStageState L) (mass : Torus3D L → ℝ) :
    MassState L :=
  ⟨st.E, t, st.site, fun i => if i ∈ st.activeSet then mass i else 0⟩

variable {P : ScaleParams} {H : HorizonConfig P} {s l : ℕ} {T : TileConfig P H s l}

/-- Mixed-mass state of a tile execution state. -/
def ofExec (T : TileConfig P H s l) (st : TileExecState P H T) : MassState H.L :=
  ofAcc T.t st.curSt st.portMass

lemma ofAcc_act {L : ℕ} [NeZero L] (t : ℝ) (st : GlobalStageState L) (mass : Torus3D L → ℝ) :
    (ofAcc t st mass).act = st.activeSet := by
  ext i; simp [ofAcc, MassState.act, GlobalStageState.activeSet]

lemma ofExec_diag (st : TileExecState P H T) : (ofExec T st).diag = tilePhysDiag T st := by
  funext i
  unfold MassState.diag tilePhysDiag ofExec ofAcc
  dsimp only
  cases hk : (st.curSt.site i).kind <;>
    simp [GlobalStageState.activeSet, hk]

lemma ofExec_op (st : TileExecState P H T) : (ofExec T st).op = tilePhysOp T st := by
  unfold MassState.op tilePhysOp; rw [ofExec_diag]; rfl

/-- The stored inverse is the inverse. -/
lemma ofExec_res {st : TileExecState P H T} (h : tilePhysOp T st * st.fullG = 1) :
    (ofExec T st).res = st.fullG := by
  unfold MassState.res; rw [ofExec_op]; exact Matrix.inv_eq_right_inv h

lemma ofExec_A {st : TileExecState P H T} {i : Torus3D H.L} (hi : i ∈ st.curSt.activeSet) :
    (ofExec T st).A i = tileSiteA T st i := by
  unfold MassState.A tileSiteA ofExec ofAcc; simp only [hi, ↓reduceIte]

lemma ofExec_U {st : TileExecState P H T} (h : tilePhysOp T st * st.fullG = 1) {i : Torus3D H.L}
    (hi : i ∈ st.curSt.activeSet) : (ofExec T st).U i = tileDiagU T st i := by
  unfold MassState.U tileDiagU
  rw [ofExec_res h]
  unfold ofExec ofAcc; simp only [hi, ↓reduceIte]

/-- Consistency of a tile state: inverse and square roots. -/
structure ExecOK (T : TileConfig P H s l) (st : TileExecState P H T) : Prop where
  hHG : tilePhysOp T st * st.fullG = 1
  hsqA : ∀ i ∈ st.curSt.activeSet, st.sqrtA i * st.sqrtA i = tileSiteA T st i

namespace ExecOK

variable {st : TileExecState P H T} (h : ExecOK T st)
include h

lemma sqrt_norm {i : Torus3D H.L} (hi : i ∈ st.curSt.activeSet) :
    Real.sqrt ‖(ofExec T st).A i‖ = ‖st.sqrtA i‖ := by
  rw [ofExec_A hi, ← h.hsqA i hi, norm_mul, Real.sqrt_mul_self (norm_nonneg _)]

lemma W_eq {i j : Torus3D H.L} (hi : i ∈ st.curSt.activeSet) (hj : j ∈ st.curSt.activeSet)
    (hij : i ≠ j) : (ofExec T st).W i j = ‖tilePhysW T st i j‖ := by
  unfold MassState.W tilePhysW TrialUpdates.physW
  rw [h.sqrt_norm hi, h.sqrt_norm hj, ofExec_res h.hHG]
  simp [hij]

lemma offDiagF_eq {i j : Torus3D H.L} (hi : i ∈ st.curSt.activeSet) :
    TrialUpdates.offDiagF (tilePhysH T st) i j =
      if j ∈ st.curSt.activeSet then
        (if j = i then 0 else T.t * (ofExec T st).W i j ^ 2) else 0 := by
  unfold TrialUpdates.offDiagF tilePhysH
  by_cases hj : j ∈ st.curSt.activeSet
  · by_cases hij : i = j
    · simp [hij]
    · rw [ite_eq_right hij, ite_eq_left ⟨hi, hj⟩, ite_eq_left hj, ite_eq_right (Ne.symm hij),
        h.W_eq hi hj hij, norm_mul, mul_pow, Complex.norm_real,
        Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt T.t_pos.le]
  · simp [hj]

lemma H4_eq {i : Torus3D H.L} (hi : i ∈ st.curSt.activeSet) :
    TrialUpdates.rowFourthSumH (tilePhysH T st) i = (ofExec T st).H4 i := by
  unfold TrialUpdates.rowFourthSumH MassState.H4
  rw [ofExec, ofAcc_act, ← Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun j => j ∈ st.curSt.activeSet)]
  rw [Finset.sum_eq_zero (s := Finset.univ.filter fun j => ¬ j ∈ st.curSt.activeSet)
    (fun j hj => by rw [h.offDiagF_eq hi, ite_eq_right (Finset.mem_filter.1 hj).2]; simp), add_zero]
  refine Finset.sum_congr (by ext j; simp) fun j hj => ?_
  rw [h.offDiagF_eq hi, ite_eq_left hj]
  split_ifs
  · simp
  · rfl

lemma S2_eq {i : Torus3D H.L} (hi : i ∈ st.curSt.activeSet) :
    TrialUpdates.weightedDefectS (tilePhysH T st) (tileDiagU T st) i = (ofExec T st).S2 i := by
  unfold TrialUpdates.weightedDefectS MassState.S2
  rw [ofExec, ofAcc_act, ← Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun j => j ∈ st.curSt.activeSet)]
  rw [Finset.sum_eq_zero (s := Finset.univ.filter fun j => ¬ j ∈ st.curSt.activeSet)
    (fun j hj => by rw [h.offDiagF_eq hi, ite_eq_right (Finset.mem_filter.1 hj).2]; simp), add_zero]
  refine Finset.sum_congr (by ext j; simp) fun j hj => ?_
  rw [h.offDiagF_eq hi, ite_eq_left hj, ← ofExec_U h.hHG hj]
  split_ifs
  · simp
  · rfl

end ExecOK

/-! ### Telescoping of the records -/

/-- Records of `st` measured from `ini`, and what has not changed. -/
structure Tracked (T : TileConfig P H s l) (ini st : TileExecState P H T) : Prop where
  E_eq : st.curSt.E = ini.curSt.E
  act : st.curSt.activeSet ⊆ ini.curSt.activeSet
  rem : ∀ x ∈ st.remSlots, x ∈ T.slotList
  off : ∀ i, i ∉ st.editedSet → st.curSt.site i = ini.curSt.site i ∧
    st.portMass i = ini.portMass i
  edit_act : st.editedSet ⊆ ini.curSt.activeSet
  edit_K0 : st.editedSet ⊆ T.K_0
  W : ∀ i ∈ st.curSt.activeSet, ∀ j ∈ st.curSt.activeSet,
    st.recW i j = torusSpatialWeight H.L i j * (tilePhysW T st i j - tilePhysW T ini i j)
  U : ∀ i ∈ st.curSt.activeSet, st.recU i = tileDiagU T st i - tileDiagU T ini i
  H4 : ∀ i ∈ st.curSt.activeSet, st.recH i = TrialUpdates.rowFourthSumH (tilePhysH T st) i -
    TrialUpdates.rowFourthSumH (tilePhysH T ini) i
  S : ∀ i ∈ st.curSt.activeSet, st.recS i =
    TrialUpdates.weightedDefectS (tilePhysH T st) (tileDiagU T st) i -
      TrialUpdates.weightedDefectS (tilePhysH T ini) (tileDiagU T ini) i
  G : ∀ i j, st.recPassUnw i j = st.fullG i j - ini.fullG i j

/-- One recorded step from `st` to `pre`: only sites of `Z` change. -/
theorem Tracked.advance {ini st pre : TileExecState P H T} (h : Tracked T ini st) (A_pass : ℝ)
    (V : Finset (PortIdx T)) (far : Torus3D H.L → Torus3D H.L → Bool) (Z : Finset (Torus3D H.L))
    (hE : pre.curSt.E = st.curSt.E) (hact : pre.curSt.activeSet ⊆ st.curSt.activeSet)
    (hrem : ∀ x ∈ pre.remSlots, x ∈ st.remSlots)
    (hed : pre.editedSet = st.editedSet ∪ Z) (hZa : Z ⊆ st.curSt.activeSet) (hZK : Z ⊆ T.K_0)
    (hoff : ∀ i, i ∉ Z → pre.curSt.site i = st.curSt.site i ∧ pre.portMass i = st.portMass i) :
    Tracked T ini (advanceTileRecords T A_pass st pre V far) where
  E_eq := hE.trans h.E_eq
  act := hact.trans h.act
  rem := fun x hx => h.rem x (hrem x hx)
  off := fun i hi => by
    have hi' : i ∉ pre.editedSet := hi
    rw [hed, Finset.mem_union, not_or] at hi'
    obtain ⟨h1, h2⟩ := hoff i hi'.2
    obtain ⟨h3, h4⟩ := h.off i hi'.1
    exact ⟨h1.trans h3, h2.trans h4⟩
  edit_act := by
    change pre.editedSet ⊆ _
    rw [hed]; exact Finset.union_subset h.edit_act (hZa.trans h.act)
  edit_K0 := by
    change pre.editedSet ⊆ _
    rw [hed]; exact Finset.union_subset h.edit_K0 hZK
  W := fun i hi j hj => by
    have hi' : i ∈ pre.curSt.activeSet := hi
    have hj' : j ∈ pre.curSt.activeSet := hj
    change st.recW i j + (if i ∈ pre.curSt.activeSet ∧ j ∈ pre.curSt.activeSet then
      (torusSpatialWeight H.L i j : ℂ) * (tilePhysW T pre i j - tilePhysW T st i j) else 0) =
      torusSpatialWeight H.L i j * (tilePhysW T pre i j - tilePhysW T ini i j)
    rw [ite_eq_left ⟨hi', hj'⟩, h.W i (hact hi') j (hact hj')]; ring
  U := fun i hi => by
    have hi' : i ∈ pre.curSt.activeSet := hi
    change st.recU i + (if i ∈ pre.curSt.activeSet then tileDiagU T pre i - tileDiagU T st i
      else 0) = tileDiagU T pre i - tileDiagU T ini i
    rw [ite_eq_left hi', h.U i (hact hi')]; ring
  H4 := fun i hi => by
    have hi' : i ∈ pre.curSt.activeSet := hi
    change st.recH i + (if i ∈ pre.curSt.activeSet then
      TrialUpdates.rowFourthSumH (tilePhysH T pre) i - TrialUpdates.rowFourthSumH (tilePhysH T st) i
      else 0) = TrialUpdates.rowFourthSumH (tilePhysH T pre) i -
        TrialUpdates.rowFourthSumH (tilePhysH T ini) i
    rw [ite_eq_left hi', h.H4 i (hact hi')]; ring
  S := fun i hi => by
    have hi' : i ∈ pre.curSt.activeSet := hi
    change st.recS i + (if i ∈ pre.curSt.activeSet then
      TrialUpdates.weightedDefectS (tilePhysH T pre) (tileDiagU T pre) i -
        TrialUpdates.weightedDefectS (tilePhysH T st) (tileDiagU T st) i else 0) =
      TrialUpdates.weightedDefectS (tilePhysH T pre) (tileDiagU T pre) i -
        TrialUpdates.weightedDefectS (tilePhysH T ini) (tileDiagU T ini) i
    rw [ite_eq_left hi', h.S i (hact hi')]; ring
  G := fun i j => by
    change st.recPassUnw i j + (pre.fullG i j - st.fullG i j) = pre.fullG i j - ini.fullG i j
    rw [h.G i j]; ring

/-- Steps that only move the counters. -/
theorem Tracked.skip {ini st : TileExecState P H T} (h : Tracked T ini st) (n : ℕ)
    (sl : List (Torus3D H.L)) (hsl : ∀ x ∈ sl, x ∈ st.remSlots) (al sp : Bool)
    (rc : Finset (TileCoord H.L T.numSlots T.U_phys (H.m - s))) :
    Tracked T ini { st with
      stepIdx := n, remSlots := sl, spatialAlarm := al, stopped := sp, readCoords := rc } :=
  ⟨h.E_eq, h.act, fun x hx => h.rem x (hsl x hx), h.off, h.edit_act, h.edit_K0, h.W, h.U, h.H4,
    h.S, h.G⟩

lemma Tracked.clearStop {ini st : TileExecState P H T} (h : Tracked T ini st) :
    Tracked T ini (OrdinaryTile.clearStop st) :=
  h.skip st.stepIdx st.remSlots (fun _ hx => hx) st.spatialAlarm st.spatialAlarm st.readCoords

lemma slot_mem_K0 {x : Torus3D H.L} (hx : x ∈ T.slotList) : x ∈ T.K_0 :=
  T.hslots_sub_K0 (List.mem_toFinset.2 hx)

lemma active_update {st : GlobalStageState H.L} {x : Torus3D H.L} {sd : SiteData}
    (hx : (st.site x).kind ≠ .terminal) :
    ({ st with site := fun i => if i = x then sd else st.site i } : GlobalStageState H.L).activeSet ⊆
      st.activeSet := by
  intro i hi
  simp only [GlobalStageState.activeSet, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
  by_cases h : i = x
  · rw [h]; exact hx
  · simpa [h] using hi

/-- **Every step of the exact algorithm keeps the records exact.** -/
theorem Tracked.step {ini st : TileExecState P H T} (h : Tracked T ini st) (A_pass : ℝ)
    (ω : TileOmega P H T) : Tracked T ini (stepTileExec T A_pass ω st) := by
  unfold stepTileExec
  by_cases hk : st.stepIdx < T.numSlots
  swap
  · simp only [hk, ↓reduceDIte]
    exact h.skip _ st.remSlots (fun _ hx => hx) st.spatialAlarm st.stopped st.readCoords
  simp only [hk, ↓reduceDIte]
  by_cases hstop : st.stopped = true
  · simp only [hstop, ↓reduceIte]
    exact h.skip _ st.remSlots (fun _ hx => hx) st.spatialAlarm _ st.readCoords
  simp only [hstop, Bool.false_eq_true, ↓reduceIte]
  by_cases hrem : (omegaLehmer T ω ⟨st.stepIdx, hk⟩).val < st.remSlots.length
  swap
  · simp only [hrem, ↓reduceDIte]
    exact h.skip _ st.remSlots (fun _ hx => hx) st.spatialAlarm _ _
  simp only [hrem, ↓reduceDIte]
  set x := st.remSlots[(omegaLehmer T ω ⟨st.stepIdx, hk⟩).val]'hrem with hxdef
  have hx : x ∈ st.remSlots := List.getElem_mem hrem
  have hxK : x ∈ T.K_0 := slot_mem_K0 (h.rem x hx)
  have hsub : ∀ y ∈ st.remSlots.eraseIdx (omegaLehmer T ω ⟨st.stepIdx, hk⟩).val,
      y ∈ st.remSlots := fun y hy => List.mem_of_mem_eraseIdx hy
  by_cases hterm : (st.curSt.site x).kind = .terminal
  · simp only [hterm, ↓reduceIte]
    exact h.skip _ _ hsub st.spatialAlarm _ _
  simp only [hterm, ↓reduceIte]
  have hxa : x ∈ st.curSt.activeSet := by simp [GlobalStageState.activeSet, hterm]
  have hone : ∀ (pre : TileExecState P H T) (V : Finset (PortIdx T))
      (far : Torus3D H.L → Torus3D H.L → Bool) (sd : SiteData) (m : ℝ),
      pre.curSt = { st.curSt with site := fun i => if i = x then sd else st.curSt.site i } →
      pre.portMass = (fun i => if i = x then m else st.portMass i) →
      pre.remSlots = st.remSlots.eraseIdx (omegaLehmer T ω ⟨st.stepIdx, hk⟩).val →
      pre.editedSet = insert x st.editedSet →
      Tracked T ini (advanceTileRecords T A_pass st pre V far) := by
    intro pre V far sd m h1 h2 h3 h4
    refine h.advance A_pass V far {x} (by rw [h1]) (by rw [h1]; exact active_update hterm)
      (by rw [h3]; exact hsub) (by rw [h4]; ext i; simp [or_comm])
      (Finset.singleton_subset_iff.2 hxa) (Finset.singleton_subset_iff.2 hxK) (fun i hi => ?_)
    have hi' : i ≠ x := by simpa using hi
    rw [h1, h2]; simp [hi']
  have hB : 1 ≤ T.B_cap := by have := T.hB_ge; omega
  set fin := omegaFinalSign T st.savedSign ω with hfin
  set cs := bfsCascade T.B_cap T.R0 (st.curSt.activeSet \ st.curSt.pendingSet) st.savedSign fin x
    with hcs
  have hinv := bfsCascade_invariants T.B_cap T.R0 hB (st.curSt.activeSet \ st.curSt.pendingSet)
    st.savedSign fin x
  have hcasc : ∀ (pre : TileExecState P H T) (V : Finset (PortIdx T))
      (far : Torus3D H.L → Torus3D H.L → Bool),
      (∀ i, pre.curSt.site i = if i ∈ cs.queried then
        ({ (st.curSt.site i) with
          kind := .terminal, a := P.σ * Anderson3D.signVal (fin i), clockIdx := H.m } : SiteData)
        else st.curSt.site i) → pre.curSt.E = st.curSt.E →
      pre.portMass = (fun i => if i ∈ cs.queried then 0 else st.portMass i) →
      pre.remSlots = st.remSlots.eraseIdx (omegaLehmer T ω ⟨st.stepIdx, hk⟩).val →
      pre.editedSet = st.editedSet ∪ cs.queried →
      Tracked T ini (advanceTileRecords T A_pass st pre V far) := by
    intro pre V far h1 h0 h2 h3 h4
    refine h.advance A_pass V far cs.queried h0 ?_ (by rw [h3]; exact hsub) h4 ?_ ?_ ?_
    · intro i hi
      simp only [GlobalStageState.activeSet, Finset.mem_filter, Finset.mem_univ, true_and, h1] at hi ⊢
      split_ifs at hi with hc
      · exact absurd rfl hi
      · exact hi
    · intro z hz
      rcases hinv.1 z hz with h1 | h1
      · rw [h1]; exact hxa
      · exact (Finset.mem_sdiff.1 h1).1
    · intro z hz
      exact (T.hU_cascade_closed x (List.mem_toFinset.2 (h.rem x hx)) z (hinv.2.1 z hz)).2
    · intro i hi
      rw [h1, h2]; simp only [hi, ↓reduceIte, and_self]
  split_ifs
  all_goals first
    | exact hone _ _ _ _ _ rfl rfl rfl rfl
    | exact h.skip _ _ hsub true true _
    | exact hcasc _ _ _ (fun _ => rfl) rfl rfl rfl rfl

/-- **The records of the free run are exact**, for every sample and at every prefix. -/
theorem tracked_runTileFreeM (T : TileConfig P H s l) (st0 : GlobalStageState H.L)
    (mass0 : Torus3D H.L → ℝ) (σ₀ : Torus3D H.L → Bool) (A_pass : ℝ) (k : ℕ)
    (ω : TileOmega P H T) :
    Tracked T (initTileExecStateM T st0 mass0 σ₀) (runTileFreeM T st0 mass0 σ₀ A_pass k ω) := by
  induction k with
  | zero =>
    change Tracked T (initTileExecStateM T st0 mass0 σ₀) (initTileExecStateM T st0 mass0 σ₀)
    exact ⟨rfl, Finset.Subset.refl _, fun x hx => hx, fun i _ => ⟨rfl, rfl⟩,
      Finset.empty_subset _, Finset.empty_subset _,
      fun i _ j _ => by rw [sub_self, mul_zero]; rfl, fun i _ => by rw [sub_self]; rfl,
      fun i _ => by rw [sub_self]; rfl, fun i _ => by rw [sub_self]; rfl,
      fun i j => by rw [sub_self]; rfl⟩
  | succ k ih => exact (ih.step A_pass ω).clearStop

/-- Sites whose record or mass a trial touches: preconverted and edited ones. -/
theorem preconv_union_edit_sub_K0 (T : TileConfig P H s l) (st0 : GlobalStageState H.L)
    (mass0 : Torus3D H.L → ℝ) (σ₀ : Torus3D H.L → Bool) (A_pass : ℝ) (k : ℕ)
    (ω : TileOmega P H T) :
    T.preconvSet st0 ∪ (runTileFreeM T st0 mass0 σ₀ A_pass k ω).editedSet ⊆ T.K_0 := by
  refine Finset.union_subset (fun i hi => T.hslots_sub_K0 ?_)
    (tracked_runTileFreeM T st0 mass0 σ₀ A_pass k ω).edit_K0
  unfold TileConfig.preconvSet at hi
  split_ifs at hi <;> exact (Finset.mem_inter.1 hi).1

end

end Anderson3D.GapALegal
