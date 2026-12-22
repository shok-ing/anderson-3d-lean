import Anderson3D.PrefixRuleSym
import Anderson3D.PrefixGreenPorts

/-!
# One step of the stored trial for two translated tiles

Two tiles of the same torus, with `Q'_0 = Q_0 + d` and so on, and with translated data and equal seeds: every step
of the stored trial gives translated data.

* `CfgM d T T'`: the tile `T'` is the translate of `T`; its slot list is the translated list, in the same order.
* `SeedM`: equal seeds by position in the slot list; equal flips at translated sites.
* `StM`: translated states of the trial.  The port records are not part of it (`PrefixRuleTest`).
* `step_shift`: `StM` is kept by a step of the stored trial.

The order of the slots is part of the hypothesis `CfgM.slots`: this is where a definite rule for the order is
needed.  No other rule enters here.

No `sorry`, no custom axioms.
-/

namespace Anderson3D.PrefixRule

open Anderson3D Anderson3D.Operator Anderson3D.StageState Anderson3D.OrdinaryTile
open scoped BigOperators Matrix

noncomputable section

variable {P : ScaleParams} {H : HorizonConfig P} {s l l' : ℕ}

/-! ## Tiles, seeds, states -/

/-- The tile `T'` is the translate of `T`. -/
structure CfgM (d : Torus3D H.L) (T : TileConfig P H s l) (T' : TileConfig P H s l') : Prop where
  col : l' = l
  slots : T'.slotList = T.slotList.map (· + d)
  test : Sh d T.Q_test T'.Q_test
  q0 : Sh d T.Q_0 T'.Q_0
  k0 : Sh d T.K_0 T'.K_0
  phys : Sh d T.U_phys T'.U_phys
  cap : T'.B_cap = T.B_cap
  aux : T'.allAux = T.allAux

/-- Value of a seed at a position. -/
def seedAt {T : TileConfig P H s l} (ω : TileOmega P H T) (k : Fin T.numSlots) : Fin (2 * (T.numSlots - k.val)) :=
  ω (.slot k)

/-- Value of a flip. -/
def flipAt {T : TileConfig P H s l} (ω : TileOmega P H T) (x : {x // x ∈ T.U_phys}) (r : Fin (H.m - s)) : Bool :=
  ω (.phys x r)

/-- Equal samples of translated tiles. -/
structure SeedM (d : Torus3D H.L) {T : TileConfig P H s l} {T' : TileConfig P H s l'} (ω : TileOmega P H T)
    (ω' : TileOmega P H T') : Prop where
  slot : ∀ (k : Fin T.numSlots) (k' : Fin T'.numSlots), k'.val = k.val → (seedAt ω' k').val = (seedAt ω k).val
  phys : ∀ x (hx : x ∈ T.U_phys) (hx' : x + d ∈ T'.U_phys) r, flipAt ω' ⟨x + d, hx'⟩ r = flipAt ω ⟨x, hx⟩ r

variable {d : Torus3D H.L} {T : TileConfig P H s l} {T' : TileConfig P H s l'}

lemma CfgM.num (h : CfgM d T T') : T'.numSlots = T.numSlots := by
  unfold TileConfig.numSlots; rw [h.slots, List.length_map]

lemma CfgM.tile (h : CfgM d T T') : Sh d T.Q_tile T'.Q_tile := fun x => by
  unfold TileConfig.Q_tile
  rw [List.mem_toFinset, List.mem_toFinset, h.slots, List.mem_map]
  exact ⟨fun ⟨z, hz, hzy⟩ => add_right_cancel (show z + d = x + d from hzy) ▸ hz, fun hx => ⟨x, hx, rfl⟩⟩

section Seeds

variable {ω : TileOmega P H T} {ω' : TileOmega P H T'}

lemma lehmer_shift (hω : SeedM d ω ω') {k : Fin T.numSlots} {k' : Fin T'.numSlots} (hk : k'.val = k.val) :
    (omegaLehmer T' ω' k').val = (omegaLehmer T ω k).val := congrArg (· / 2) (hω.slot k k' hk)

lemma auxBit_shift (hω : SeedM d ω ω') {k : Fin T.numSlots} {k' : Fin T'.numSlots} (hk : k'.val = k.val) :
    omegaAuxBit T' ω' k' = omegaAuxBit T ω k :=
  congrArg (fun n : ℕ => decide (n % 2 = 1)) (hω.slot k k' hk)

lemma nextFlip_of_mem (ω : TileOmega P H T) {x : Torus3D H.L} (hx : x ∈ T.U_phys) :
    omegaNextFlip T ω x = flipAt ω ⟨x, hx⟩ ⟨0, Nat.sub_pos_of_lt T.hs_lt⟩ := by
  unfold omegaNextFlip; exact dite_eq_left hx

lemma nextFlip_of_not_mem (ω : TileOmega P H T) {x : Torus3D H.L} (hx : x ∉ T.U_phys) :
    omegaNextFlip T ω x = false := by
  unfold omegaNextFlip; exact dite_eq_right hx

lemma finalSign_of_mem (ω : TileOmega P H T) (σ : Torus3D H.L → Bool) {x : Torus3D H.L} (hx : x ∈ T.U_phys) :
    omegaFinalSign T σ ω x = xor (σ x) (horizonFlipXor fun r => flipAt ω ⟨x, hx⟩ r) := by
  unfold omegaFinalSign; exact dite_eq_left hx

lemma finalSign_of_not_mem (ω : TileOmega P H T) (σ : Torus3D H.L → Bool) {x : Torus3D H.L} (hx : x ∉ T.U_phys) :
    omegaFinalSign T σ ω x = σ x := by
  unfold omegaFinalSign; exact dite_eq_right hx

lemma nextFlip_shift (hT : CfgM d T T') (hω : SeedM d ω ω') : ShF d (omegaNextFlip T ω) (omegaNextFlip T' ω') :=
  fun x => by
    by_cases hx : x ∈ T.U_phys
    · rw [nextFlip_of_mem ω hx, nextFlip_of_mem ω' ((hT.phys x).2 hx)]; exact hω.phys x hx _ _
    · rw [nextFlip_of_not_mem ω hx, nextFlip_of_not_mem ω' (mt (hT.phys x).1 hx)]

lemma finalSign_shift (hT : CfgM d T T') (hω : SeedM d ω ω') {σ σ' : Torus3D H.L → Bool} (hσ : ShF d σ σ') :
    ShF d (omegaFinalSign T σ ω) (omegaFinalSign T' σ' ω') := fun x => by
  by_cases hx : x ∈ T.U_phys
  · rw [finalSign_of_mem ω σ hx, finalSign_of_mem ω' σ' ((hT.phys x).2 hx), hσ x]
    exact congrArg (fun f => xor (σ x) (horizonFlipXor f)) (funext fun r => hω.phys x hx _ r)
  · rw [finalSign_of_not_mem ω σ hx, finalSign_of_not_mem ω' σ' (mt (hT.phys x).1 hx)]; exact hσ x

end Seeds

/-- Translated states of a trial, without the port records. -/
structure StM (d : Torus3D H.L) (st : TileExecState P H T) (st' : TileExecState P H T') : Prop where
  idx : st'.stepIdx = st.stepIdx
  rem : st'.remSlots = st.remSlots.map (· + d)
  E : st'.curSt.E = st.curSt.E
  site : ShF d st.curSt.site st'.curSt.site
  mass : ShF d st.portMass st'.portMass
  sqrtA : ShF d st.sqrtA st'.sqrtA
  sgn : ShF d st.savedSign st'.savedSign
  edited : Sh d st.editedSet st'.editedSet
  shift : ShF d st.cumDiagShift st'.cumDiagShift
  G : ShM d st.fullG st'.fullG
  marks : Sh d st.marksSet st'.marksSet
  alarm : st'.spatialAlarm = st.spatialAlarm
  stop : st'.stopped = st.stopped
  W : ShM d st.recW st'.recW
  U : ShF d st.recU st'.recU
  H4 : ShF d st.recH st'.recH
  S : ShF d st.recS st'.recS
  pU : ShM d st.recPassUnw st'.recPassUnw
  pW : ShM d st.recPassWtd st'.recPassWtd

variable {st pre : TileExecState P H T} {st' pre' : TileExecState P H T'}

lemma active_shift {g g' : GlobalStageState H.L} (h : ShF d g.site g'.site) : Sh d g.activeSet g'.activeSet :=
  (sh_univ d).filter fun x => by rw [h x]

lemma terminal_shift {g g' : GlobalStageState H.L} (h : ShF d g.site g'.site) : Sh d g.terminalSet g'.terminalSet :=
  (sh_univ d).filter fun x => by rw [h x]

lemma pending_shift {g g' : GlobalStageState H.L} (h : ShF d g.site g'.site) : Sh d g.pendingSet g'.pendingSet :=
  (sh_univ d).filter fun x => by rw [h x]

/-! ## Quantities of a state -/

lemma siteA_shift (h : StM d st st') : ShF d (tileSiteA T st) (tileSiteA T' st') := fun x => by
  unfold tileSiteA; rw [h.site x, h.mass x]; rfl

lemma diag_shift (h : StM d st st') : ShF d (tilePhysDiag T st) (tilePhysDiag T' st') := fun x => by
  unfold tilePhysDiag; rw [h.site x, h.mass x]; rfl

lemma diagU_shift (h : StM d st st') : ShF d (tileDiagU T st) (tileDiagU T' st') := fun x => by
  unfold tileDiagU; rw [h.site x, h.mass x, h.G x x]; rfl

lemma physW_shift (h : StM d st st') : ShM d (tilePhysW T st) (tilePhysW T' st') := fun x y => by
  unfold tilePhysW TrialUpdates.physW
  simp only [h.site x, h.sqrtA x, h.sqrtA y, h.G x y, add_left_inj]

lemma physH_shift (h : StM d st st') : ShM d (tilePhysH T st) (tilePhysH T' st') := fun x y => by
  unfold tilePhysH
  rw [physW_shift h x y]
  exact if_congr (and_congr (active_shift h.site x) (active_shift h.site y)) rfl rfl

lemma offDiag_shift {h h' : Matrix (Torus3D H.L) (Torus3D H.L) ℂ} (hh : ShM d h h') :
    ShM d (TrialUpdates.offDiagF h) (TrialUpdates.offDiagF h') := fun x y => by
  unfold TrialUpdates.offDiagF
  rw [hh x y]; simp only [add_left_inj]

lemma fourth_shift {h h' : Matrix (Torus3D H.L) (Torus3D H.L) ℂ} (hh : ShM d h h') :
    ShF d (TrialUpdates.rowFourthSumH h) (TrialUpdates.rowFourthSumH h') := fun x => by
  unfold TrialUpdates.rowFourthSumH
  rw [← sum_shift d]
  exact Finset.sum_congr rfl fun y _ => by rw [offDiag_shift hh x y]

lemma defect_shift {h h' : Matrix (Torus3D H.L) (Torus3D H.L) ℂ} (hh : ShM d h h') {U U' : Torus3D H.L → ℂ}
    (hU : ShF d U U') : ShF d (TrialUpdates.weightedDefectS h U) (TrialUpdates.weightedDefectS h' U') := fun x => by
  unfold TrialUpdates.weightedDefectS
  rw [← sum_shift d]
  exact Finset.sum_congr rfl fun y _ => by rw [offDiag_shift hh x y, hU y]

lemma alarm_shift (hT : CfgM d T T') {M M' : Finset (Torus3D H.L)} (hM : Sh d M M') :
    checkSpatialAlarm T' M' = checkSpatialAlarm T M := by
  unfold checkSpatialAlarm
  refine decide_eq_decide.2 (hT.test.exists_iff fun x => ?_)
  rw [hT.cap, (hM.filter (p := fun z => ResetGeom.torusLinfDist H.L x z ≤ T.Ralarm)
    (p' := fun z => ResetGeom.torusLinfDist H.L (x + d) z ≤ T'.Ralarm) fun z => by rw [linf_shift]; rfl).card]

lemma isLate_shift : T'.isLate = T.isLate := rfl

/-- Records after a step. -/
lemma advance_shift (A : ℝ) (h : StM d st st') (hp : StM d pre pre') (V : Finset (PortIdx T))
    (V' : Finset (PortIdx T')) (f f' : Torus3D H.L → Torus3D H.L → Bool) :
    StM d (OrdinaryTile.clearStop (advanceTileRecords T A st pre V f))
      (OrdinaryTile.clearStop (advanceTileRecords T' A st' pre' V' f')) where
  idx := hp.idx
  rem := hp.rem
  E := hp.E
  site := hp.site
  mass := hp.mass
  sqrtA := hp.sqrtA
  sgn := hp.sgn
  edited := hp.edited
  shift := hp.shift
  G := hp.G
  marks := hp.marks
  alarm := hp.alarm
  stop := hp.alarm
  W x y := by
    change st'.recW (x + d) (y + d) + (if x + d ∈ pre'.curSt.activeSet ∧ y + d ∈ pre'.curSt.activeSet then
      torusSpatialWeight H.L (x + d) (y + d) * (tilePhysW T' pre' (x + d) (y + d) - tilePhysW T' st' (x + d) (y + d))
      else 0) = _
    rw [h.W x y, weight_shift, physW_shift hp x y, physW_shift h x y]
    exact congrArg (st.recW x y + ·) (if_congr (and_congr (active_shift hp.site x) (active_shift hp.site y)) rfl rfl)
  U x := by
    change st'.recU (x + d) + (if x + d ∈ pre'.curSt.activeSet then
      tileDiagU T' pre' (x + d) - tileDiagU T' st' (x + d) else 0) = _
    rw [h.U x, diagU_shift hp x, diagU_shift h x]
    exact congrArg (st.recU x + ·) (if_congr (active_shift hp.site x) rfl rfl)
  H4 x := by
    change st'.recH (x + d) + (if x + d ∈ pre'.curSt.activeSet then
      TrialUpdates.rowFourthSumH (tilePhysH T' pre') (x + d) - TrialUpdates.rowFourthSumH (tilePhysH T' st') (x + d)
      else 0) = _
    rw [h.H4 x, fourth_shift (physH_shift hp) x, fourth_shift (physH_shift h) x]
    exact congrArg (st.recH x + ·) (if_congr (active_shift hp.site x) rfl rfl)
  S x := by
    change st'.recS (x + d) + (if x + d ∈ pre'.curSt.activeSet then
      TrialUpdates.weightedDefectS (tilePhysH T' pre') (tileDiagU T' pre') (x + d) -
        TrialUpdates.weightedDefectS (tilePhysH T' st') (tileDiagU T' st') (x + d) else 0) = _
    rw [h.S x, defect_shift (physH_shift hp) (diagU_shift hp) x, defect_shift (physH_shift h) (diagU_shift h) x]
    exact congrArg (st.recS x + ·) (if_congr (active_shift hp.site x) rfl rfl)
  pU x y := by
    change st'.recPassUnw (x + d) (y + d) + (pre'.fullG (x + d) (y + d) - st'.fullG (x + d) (y + d)) = _
    rw [h.pU x y, hp.G x y, h.G x y]; rfl
  pW x y := by
    change st'.recPassWtd (x + d) (y + d) + (if x + d ∈ st'.curSt.activeSet ∨ y + d ∈ st'.curSt.activeSet then
      torusSpatialWeight H.L (x + d) (y + d) * (pre'.fullG (x + d) (y + d) - st'.fullG (x + d) (y + d)) else 0) = _
    rw [h.pW x y, weight_shift, hp.G x y, h.G x y]
    exact congrArg (st.recPassWtd x y + ·)
      (if_congr (or_congr (active_shift h.site x) (active_shift h.site y)) rfl rfl)

/-! ## The step -/

lemma ShF.ite {E : Type*} {f f' g g' : Torus3D H.L → E} (hf : ShF d f f') (hg : ShF d g g') {S S' : Finset (Torus3D H.L)}
    (hS : Sh d S S') : ShF d (fun i => if i ∈ S then f i else g i) (fun i => if i ∈ S' then f' i else g' i) :=
  fun x => by dsimp only; rw [hf x, hg x]; exact if_congr (hS x) rfl rfl

lemma ShF.upd {E : Type*} {g g' : Torus3D H.L → E} (hg : ShF d g g') (x : Torus3D H.L) (v : E) :
    ShF d (fun i => if i = x then v else g i) (fun i => if i = x + d then v else g' i) :=
  fun y => by dsimp only; rw [hg y]; exact if_congr (add_left_inj d) rfl rfl

lemma ShF.add {f f' g g' : Torus3D H.L → ℂ} (hf : ShF d f f') (hg : ShF d g g') :
    ShF d (fun i => f i + g i) (fun i => f' i + g' i) := fun x => by dsimp only; rw [hf x, hg x]

set_option maxHeartbeats 1000000 in
/-- **One step of the stored trial** keeps translated states translated. -/
theorem step_shift (A : ℝ) {ω : TileOmega P H T} {ω' : TileOmega P H T'} (hT : CfgM d T T') (hω : SeedM d ω ω')
    (h : StM d st st') :
    StM d (OrdinaryTile.clearStop (stepTileExec T A ω st)) (OrdinaryTile.clearStop (stepTileExec T' A ω' st')) := by
  have hn := hT.num
  unfold stepTileExec
  by_cases hk : st.stepIdx < T.numSlots
  swap
  · have hk' : ¬ st'.stepIdx < T'.numSlots := by rw [h.idx, hn]; exact hk
    rw [dite_eq_right hk, dite_eq_right hk']
    exact { h with idx := congrArg (· + 1) h.idx, stop := h.alarm }
  have hk' : st'.stepIdx < T'.numSlots := by rw [h.idx, hn]; exact hk
  rw [dite_eq_left hk, dite_eq_left hk']
  by_cases h1 : st.stopped = true
  · have h1' : st'.stopped = true := by rw [h.stop]; exact h1
    rw [ite_eq_left h1, ite_eq_left h1']
    exact { h with idx := congrArg (· + 1) h.idx, stop := h.alarm }
  have h1' : ¬ st'.stopped = true := by rw [h.stop]; exact h1
  rw [ite_eq_right h1, ite_eq_right h1']
  dsimp only
  have hc : (omegaLehmer T' ω' ⟨st'.stepIdx, hk'⟩).val = (omegaLehmer T ω ⟨st.stepIdx, hk⟩).val :=
    lehmer_shift hω h.idx
  have hξ : omegaAuxBit T' ω' ⟨st'.stepIdx, hk'⟩ = omegaAuxBit T ω ⟨st.stepIdx, hk⟩ := auxBit_shift hω h.idx
  have hlen : st'.remSlots.length = st.remSlots.length := by rw [h.rem, List.length_map]
  by_cases h2 : (omegaLehmer T ω ⟨st.stepIdx, hk⟩).val < st.remSlots.length
  swap
  · have h2' : ¬ (omegaLehmer T' ω' ⟨st'.stepIdx, hk'⟩).val < st'.remSlots.length := by rw [hc, hlen]; exact h2
    rw [dite_eq_right h2, dite_eq_right h2']
    exact { h with idx := congrArg (· + 1) h.idx, stop := h.alarm }
  have h2' : (omegaLehmer T' ω' ⟨st'.stepIdx, hk'⟩).val < st'.remSlots.length := by rw [hc, hlen]; exact h2
  rw [dite_eq_left h2, dite_eq_left h2']
  have hrem : st'.remSlots.eraseIdx (omegaLehmer T' ω' ⟨st'.stepIdx, hk'⟩).val =
      (st.remSlots.eraseIdx (omegaLehmer T ω ⟨st.stepIdx, hk⟩).val).map (· + d) := by
    rw [hc, h.rem, List.eraseIdx_map]
  have hx : st'.remSlots[(omegaLehmer T' ω' ⟨st'.stepIdx, hk'⟩).val]'h2' =
      st.remSlots[(omegaLehmer T ω ⟨st.stepIdx, hk⟩).val]'h2 + d := by
    simp only [hc, h.rem, List.getElem_map]
  generalize st'.remSlots[(omegaLehmer T' ω' ⟨st'.stepIdx, hk'⟩).val]'h2' = x' at hx ⊢
  generalize st.remSlots[(omegaLehmer T ω ⟨st.stepIdx, hk⟩).val]'h2 = x at hx ⊢
  subst hx
  by_cases h3 : (st.curSt.site x).kind = .terminal
  · have h3' : (st'.curSt.site (x + d)).kind = .terminal := by rw [h.site]; exact h3
    rw [ite_eq_left h3, ite_eq_left h3']
    exact { h with idx := congrArg (· + 1) h.idx, rem := hrem, stop := h.alarm }
  have h3' : ¬ (st'.curSt.site (x + d)).kind = .terminal := by rw [h.site]; exact h3
  rw [ite_eq_right h3, ite_eq_right h3']
  by_cases h4 : (st.curSt.site x).kind = .auxiliary ∨ T.allAux = true
  · have h4' : (st'.curSt.site (x + d)).kind = .auxiliary ∨ T'.allAux = true := by rw [h.site, hT.aux]; exact h4
    rw [ite_eq_left h4, ite_eq_left h4']
    have hup : auxSlotUpdate P T'.t (st'.curSt.site (x + d)) (omegaAuxBit T' ω' ⟨st'.stepIdx, hk'⟩)
        (st'.fullG (x + d) (x + d)) =
        auxSlotUpdate P T.t (st.curSt.site x) (omegaAuxBit T ω ⟨st.stepIdx, hk⟩) (st.fullG x x) := by
      rw [h.site, h.G, hξ]; rfl
    rw [hup]
    generalize auxSlotUpdate P T.t (st.curSt.site x) (omegaAuxBit T ω ⟨st.stepIdx, hk⟩) (st.fullG x x) = u
    have hz : ShF d (fun z => if z = x then u.2.1 else 0) (fun z => if z = x + d then u.2.1 else 0) :=
      ShF.upd (g := fun _ => (0 : ℂ)) (g' := fun _ => (0 : ℂ)) (fun _ => rfl) x _
    have hG := woodbury_shift h.G (sh_single d x) hz
    refine advance_shift A h ?_ _ _ _ _
    exact
      { h with
        idx := congrArg (· + 1) h.idx, rem := hrem, site := h.site.upd x _, mass := h.mass.upd x _
        edited := h.edited.insert x, shift := h.shift.add hz, G := hG }
  have h4' : ¬ ((st'.curSt.site (x + d)).kind = .auxiliary ∨ T'.allAux = true) := by rw [h.site, hT.aux]; exact h4
  rw [ite_eq_right h4, ite_eq_right h4']
  have hflip := nextFlip_shift hT hω x
  by_cases h5 : T.isLate = true ∧ 1 ≤ s ∧ omegaNextFlip T ω x = true
  · have h5' : T'.isLate = true ∧ 1 ≤ s ∧ omegaNextFlip T' ω' (x + d) = true := by rw [hflip]; exact h5
    rw [ite_eq_left h5, ite_eq_left h5']
    have hfin := finalSign_shift hT hω h.sgn
    have hcs : Casc d (bfsCascade T.B_cap T.R0 (st.curSt.activeSet \ st.curSt.pendingSet) st.savedSign
        (omegaFinalSign T st.savedSign ω) x) (bfsCascade T'.B_cap T'.R0
        (st'.curSt.activeSet \ st'.curSt.pendingSet) st'.savedSign (omegaFinalSign T' st'.savedSign ω') (x + d)) := by
      rw [hT.cap]
      exact cascade_shift T.B_cap T.R0 ((active_shift h.site).sdiff (pending_shift h.site)) h.sgn (fun y _ => hfin y) x
    generalize bfsCascade T.B_cap T.R0 (st.curSt.activeSet \ st.curSt.pendingSet) st.savedSign
      (omegaFinalSign T st.savedSign ω) x = c at hcs ⊢
    generalize bfsCascade T'.B_cap T'.R0 (st'.curSt.activeSet \ st'.curSt.pendingSet) st'.savedSign
      (omegaFinalSign T' st'.savedSign ω') (x + d) = c' at hcs ⊢
    by_cases h6 : c.aborted = true
    · have h6' : c'.aborted = true := by rw [hcs.aborted]; exact h6
      rw [ite_eq_left h6, ite_eq_left h6']
      exact { h with idx := congrArg (· + 1) h.idx, rem := hrem, alarm := rfl, stop := rfl }
    · have h6' : ¬ c'.aborted = true := by rw [hcs.aborted]; exact h6
      rw [ite_eq_right h6, ite_eq_right h6']
      have hZ := hcs.queried
      have hz : ShF d (fun z => if z ∈ c.queried then
          ((P.σ * Anderson3D.signVal (omegaFinalSign T st.savedSign ω z) : ℝ) : ℂ) - tilePhysDiag T st z else 0)
          (fun z => if z ∈ c'.queried then
          ((P.σ * Anderson3D.signVal (omegaFinalSign T' st'.savedSign ω' z) : ℝ) : ℂ) - tilePhysDiag T' st' z else 0) :=
        ShF.ite (g := fun _ => (0 : ℂ)) (g' := fun _ => (0 : ℂ)) (fun y => by rw [hfin y, diag_shift h y])
          (fun _ => rfl) hZ
      have hm := h.marks.union hcs.marked
      have hG := woodbury_shift h.G hZ hz
      refine advance_shift A h ?_ _ _ _ _
      exact
        { h with
          idx := congrArg (· + 1) h.idx, rem := hrem
          site := ShF.ite (fun y => by rw [h.site y, hfin y]) h.site hZ
          mass := ShF.ite (f := fun _ => (0 : ℝ)) (f' := fun _ => (0 : ℝ)) (fun _ => rfl) h.mass hZ
          edited := h.edited.union hZ, shift := h.shift.add hz, G := hG
          marks := hm, alarm := alarm_shift hT hm }
  · have h5' : ¬ (T'.isLate = true ∧ 1 ≤ s ∧ omegaNextFlip T' ω' (x + d) = true) := by rw [hflip]; exact h5
    rw [ite_eq_right h5, ite_eq_right h5']
    have hup : coupledSlotUpdate P H s (st'.curSt.site (x + d)) (st'.savedSign (x + d)) (omegaNextFlip T' ω' (x + d)) =
        coupledSlotUpdate P H s (st.curSt.site x) (st.savedSign x) (omegaNextFlip T ω x) := by
      rw [h.site, h.sgn, hflip]
    rw [hup]
    generalize coupledSlotUpdate P H s (st.curSt.site x) (st.savedSign x) (omegaNextFlip T ω x) = u
    have hz : ShF d (fun z => if z = x then u.2.1 else 0) (fun z => if z = x + d then u.2.1 else 0) :=
      ShF.upd (g := fun _ => (0 : ℂ)) (g' := fun _ => (0 : ℂ)) (fun _ => rfl) x _
    have hG := woodbury_shift h.G (sh_single d x) hz
    refine advance_shift A h ?_ _ _ _ _
    exact
      { h with
        idx := congrArg (· + 1) h.idx, rem := hrem, site := h.site.upd x _, mass := h.mass.upd x _
        sqrtA := by rw [h.sqrtA x, h.site x]; exact h.sqrtA.upd x _
        sgn := h.sgn.upd x _
        edited := h.edited.insert x, shift := h.shift.add hz, G := hG }

end

end Anderson3D.PrefixRule
