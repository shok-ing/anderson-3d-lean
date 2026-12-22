import Anderson3D.GapALegalFormSite
import Anderson3D.GapALegalFormRun
import Anderson3D.GapAPreCore

/-!
# Part A, O1/O2: lifting the records of a tile to the global ports

* `slotInv_run`: masses of the slots at every prefix of a trial.
* `StepData`, `shape_data`: a step of a trial does nothing, or it deletes ports over a set `Z ⊆ K_0`.
* `liftM`: the map from the ports of the tile to the global ports; `lift_rec`: the global deletion
  record restricted to `Q_0` is the lift of `localJIncrement`.
-/

namespace Anderson3D.GapALegalForm

open Anderson3D Anderson3D.StageState Anderson3D.SweepReset Anderson3D.OrdinaryTile
open Anderson3D.GapALegal Anderson3D.GapA.Exec
open Anderson3D.OrdinaryTile.GapAPre (StepShape preAux preCpl preCasc casc cascSite bitPorts cascPorts)
open AndersonTools TrialUpdates
open scoped Matrix

noncomputable section

variable {P : ScaleParams} {H : HorizonConfig P} {s l : ℕ} {T : TileConfig P H s l}

lemma mem_actSet {st : GlobalStageState H.L} {x : Torus3D H.L} :
    x ∈ st.activeSet ↔ (st.site x).kind ≠ .terminal := by simp [GlobalStageState.activeSet]

/-- Masses of the slots at every prefix of a trial. -/
theorem slotInv_run {st0 : GlobalStageState H.L} {mass0 : Torus3D H.L → ℝ}
    {σ₀ : Torus3D H.L → Bool} {A_pass : ℝ} {ω : TileOmega P H T}
    (hsl : ∀ v ∈ T.slotList, v ∈ st0.activeSet → mass0 v = 1)
    (htwo : ∀ v ∈ st0.activeSet, mass0 v = 1 ∨ mass0 v = P.q) {k : ℕ} (hk : k ≤ T.numSlots)
    (hal : (runTileFreeM T st0 mass0 σ₀ A_pass k ω).spatialAlarm = false) :
    SlotInv T mass0 (runTileFreeM T st0 mass0 σ₀ A_pass k ω) := by
  have hI := (runTileFreeM_inv T st0 mass0 σ₀ A_pass ω k hk hal).1
  set st := runTileFreeM T st0 mass0 σ₀ A_pass k ω with hst
  have key : ∀ x ∈ st.curSt.activeSet, x ∈ st0.activeSet ∧
      ((st.portMass x = mass0 x ∧ (x ∈ T.slotList → x ∈ st.remSlots)) ∨
        (st.portMass x = P.q ∧ x ∈ T.slotList ∧ x ∉ st.remSlots)) := by
    intro x hx
    have hnt := mem_actSet.1 hx
    have hS := hI.site x
    have hT := preSiteM_terminal T st0 mass0 x
    revert hS hnt hT
    generalize st.curSt.site x = cur
    generalize st.portMass x = pm
    intro hnt hS hT
    cases hS with
    | keep h =>
      have h0 : x ∈ st0.activeSet := mem_actSet.2 fun h' => hnt (hT.2 h')
      refine ⟨h0, Or.inl ⟨by unfold preMass; rw [ite_eq_left h0], fun hs => (h hs).resolve_right hnt⟩⟩
    | coup hs hr hk' hrev =>
      exact ⟨mem_actSet.2 (fun h' => by rw [hT.2 h'] at hk'; cases hk'), Or.inr ⟨rfl, hs, hr⟩⟩
    | aux hs hr hk' ξ =>
      exact ⟨mem_actSet.2 (fun h' => by rw [hT.2 h'] at hk'; cases hk'), Or.inr ⟨rfl, hs, hr⟩⟩
    | term y hy hrev hd hk' hp sd h1 h2 h3 => exact absurd h1 hnt
  refine ⟨fun x hs hx => ?_, fun x hs hx => ?_, fun x hs hx => ?_⟩
  · obtain ⟨h0, h1 | h1⟩ := key x hx
    · exact Or.inl ⟨h1.2 hs, h1.1.trans (hsl x hs h0)⟩
    · exact Or.inr ⟨h1.2.2, h1.1⟩
  · obtain ⟨h0, h1 | h1⟩ := key x hx
    · exact ⟨fun hr => hs (hI.rem_sub x hr), h1.1⟩
    · exact absurd h1.2.1 hs
  · exact htwo x (key x hx).1

/-! ### One step -/

/-- Data of a step that deletes the ports `V` and changes the sites `Z` only. -/
structure StepData (st pre : TileExecState P H T) (V : Finset (PortIdx T)) (Z : Finset (Torus3D H.L)) :
    Prop where
  mass : ∀ a, tilePortMass2 T pre a = if a ∈ V then 0 else tilePortMass2 T st a
  Z_act : Z ⊆ st.curSt.activeSet
  Z_K0 : Z ⊆ T.K_0
  off : ∀ i, i ∉ Z → pre.curSt.site i = st.curSt.site i ∧ pre.portMass i = st.portMass i
  E_eq : pre.curSt.E = st.curSt.E
  root : ∃ x ∈ Z, st.portMass x = 1 ∧ (x ∈ pre.curSt.activeSet → pre.portMass x = P.q)

lemma StepData.act {st pre : TileExecState P H T} {V : Finset (PortIdx T)} {Z : Finset (Torus3D H.L)}
    (h : StepData st pre V Z) : pre.curSt.activeSet ⊆ st.curSt.activeSet := fun i hi => by
  by_cases hz : i ∈ Z
  · exact h.Z_act hz
  · rw [mem_actSet] at hi ⊢; rwa [← (h.off i hz).1]

lemma casc_K0 (st : TileExecState P H T) {x : Torus3D H.L} (hx : x ∈ T.slotList)
    (fin : Torus3D H.L → Bool) : (casc st x fin).queried ⊆ T.K_0 := by
  intro z hz
  have hd := (bfsCascade_invariants T.B_cap T.R0 (by have := T.hB_ge; omega) _ _ _ x).2.1 z hz
  exact (T.hU_cascade_closed x (List.mem_toFinset.mpr hx) z hd).2

/-- What a step without alarm does. -/
theorem shape_data {A_pass : ℝ} {e : Torus3D H.L → ℝ} {st st' : TileExecState P H T}
    (hsh : StepShape A_pass st st') (hI : SlotInv T e st) (hsl : ∀ x ∈ st.remSlots, x ∈ T.slotList)
    (hnd : st.remSlots.Nodup) :
    (st'.curSt = st.curSt ∧ st'.portMass = st.portMass ∧ st'.recJ = st.recJ ∧ st'.recL = st.recL) ∨
      ∃ pre V far Z, st' = advanceTileRecords T A_pass st pre V far ∧ StepData st pre V Z := by
  have hone : ∀ (pre : TileExecState P H T) (x : Torus3D H.L) (sd : SiteData), x ∈ st.remSlots →
      x ∈ st.curSt.activeSet → sd.kind ≠ .terminal →
      pre.curSt = { st.curSt with site := fun i => if i = x then sd else st.curSt.site i } →
      pre.portMass = (fun i => if i = x then P.q else st.portMass i) →
      pre.remSlots = st.remSlots.erase x → StepData st pre (bitPorts T x) {x} := by
    intro pre x sd hx hxa hsd h1 h2 h3
    have hsite : ∀ i, pre.curSt.site i = if i = x then sd else st.curSt.site i := fun i => by rw [h1]
    have hact : ∀ i, i ∈ pre.curSt.activeSet ↔ i ∈ st.curSt.activeSet := fun i => by
      rw [mem_actSet, mem_actSet, hsite]
      by_cases hi : i = x
      · rw [ite_eq_left hi, hi]; exact ⟨fun _ => mem_actSet.1 hxa, fun _ => hsd⟩
      · rw [ite_eq_right hi]
    refine ⟨fun a => ?_, Finset.singleton_subset_iff.2 hxa,
      Finset.singleton_subset_iff.2 (slot_mem_K0 (hsl x hx)), fun i hi => ?_, by rw [h1],
      ⟨x, Finset.mem_singleton_self x, hI.rem_one hxa hx, fun _ => by rw [h2]; simp⟩⟩
    · unfold tilePortMass2 bitPorts
      dsimp only
      simp only [hact, h2, h3, Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hax : portSite T a = x
      · have h4 : x ∉ st.remSlots.erase x := hnd.not_mem_erase
        cases hb : portIsBit T a <;> simp [hax, hxa, hx, h4]
      · simp [hax, List.mem_erase_of_ne hax]
    · have hi' : i ≠ x := by simpa using hi
      rw [hsite, h2]; simp [hi']
  cases hsh with
  | skip i sl rc hsl' hact h => subst h; exact Or.inl ⟨rfl, rfl, rfl, rfl⟩
  | aux x ξ rc hx hk ha h =>
    refine Or.inr ⟨_, _, _, {x}, h, hone _ x _ hx (mem_actSet.2 hk) ?_ rfl rfl rfl⟩
    exact hk
  | cpl x f rc hx hk ha h =>
    refine Or.inr ⟨_, _, _, {x}, h, hone _ x _ hx (mem_actSet.2 (by rw [hk]; decide)) ?_ rfl rfl rfl⟩
    change (st.curSt.site x).kind ≠ _
    rw [hk]; decide
  | casc x fin rc far hx hk ha hlate hab h =>
    have hxa : x ∈ st.curSt.activeSet := mem_actSet.2 (by rw [hk]; decide)
    have hZa := GapAPre.casc_sub_active st x fin hxa
    have hxZ : x ∈ (casc st x fin).queried := bfsCascade_root _ _ _ _ _ _
    have hact : ∀ i, i ∈ (preCasc st x fin rc).curSt.activeSet ↔
        i ∈ st.curSt.activeSet ∧ i ∉ (casc st x fin).queried := fun i => by
      rw [mem_actSet, mem_actSet]
      change (cascSite st (casc st x fin).queried fin i).kind ≠ .terminal ↔ _
      unfold cascSite
      split_ifs with hz
      · simp [hz]
      · simp [hz]
    refine Or.inr ⟨_, _, far, (casc st x fin).queried, h, fun a => ?_, hZa,
      casc_K0 st (hsl x hx) fin, fun i hi => ?_, rfl,
      ⟨x, hxZ, hI.rem_one hxa hx, fun h' => absurd hxZ ((hact x).1 h').2⟩⟩
    · have hrem : (preCasc st x fin rc).remSlots = st.remSlots.erase x := rfl
      have hpm : ∀ i, (preCasc st x fin rc).portMass i =
          if i ∈ (casc st x fin).queried then 0 else st.portMass i := fun i => rfl
      by_cases hz : portSite T a ∈ (casc st x fin).queried
      · have h1 : tilePortMass2 T (preCasc st x fin rc) a = 0 := by
          unfold tilePortMass2; dsimp only
          rw [ite_eq_left (fun h' => ((hact _).1 h').2 hz)]
        rw [h1]
        split_ifs with hV
        · rfl
        · by_contra hne
          exact hV (Finset.mem_filter.2 ⟨Finset.mem_univ _, hz,
            lt_of_le_of_ne (hI.mass2_nn a) hne⟩)
      · have hV : a ∉ cascPorts st (casc st x fin).queried := fun h' => hz (Finset.mem_filter.1 h').2.1
        have hax : portSite T a ≠ x := fun h' => hz (h' ▸ hxZ)
        rw [ite_eq_right hV]
        unfold tilePortMass2
        simp only [hact, hz, not_false_eq_true, and_true, hrem, hpm, List.mem_erase_of_ne hax, ↓reduceIte]
    · change cascSite st _ fin i = _ ∧ (if i ∈ (casc st x fin).queried then 0 else st.portMass i) = _
      unfold cascSite
      rw [ite_eq_right hi, ite_eq_right hi]; exact ⟨rfl, rfl⟩

/-! ### Global ports and tile ports -/

section Lift

variable {A₀ : Finset (Torus3D H.L)}

/-- Bit port or reserve port. -/
def isBitP : {i // i ∈ A₀} ⊕ {i // i ∈ A₀} → Prop := Sum.elim (fun _ => True) (fun _ => False)

open scoped Classical in
/-- Tile port of a global port over `Q_0`: a slot has two ports, any other site only the main one. -/
def liftPort (T : TileConfig P H s l) (p : {i // i ∈ A₀} ⊕ {i // i ∈ A₀}) (h : portSiteOf p ∈ T.Q_0) :
    PortIdx T :=
  if portSiteOf p ∈ T.slotList ∧ isBitP p then bitPortOf T _ h else resPortOf T _ h

open scoped Classical in
/-- Weight of a global port in its tile port (`e`: mass before the tile). -/
def liftGam (T : TileConfig P H s l) (e : Torus3D H.L → ℝ) (p : {i // i ∈ A₀} ⊕ {i // i ∈ A₀}) : ℂ :=
  if portSiteOf p ∈ T.slotList then 1
  else if e (portSiteOf p) = 1 then rootMu P.w P.q p else if isBitP p then 0 else 1

lemma portSite_liftPort (p : {i // i ∈ A₀} ⊕ {i // i ∈ A₀}) (h : portSiteOf p ∈ T.Q_0) :
    portSite T (liftPort T p h) = portSiteOf p := by
  unfold liftPort; split_ifs
  · exact portSite_bitPortOf T _ h
  · exact portSite_resPortOf T _ h

lemma liftGam_le (e : Torus3D H.L → ℝ) (p : {i // i ∈ A₀} ⊕ {i // i ∈ A₀}) :
    ‖liftGam T e p‖ ≤ 1 := by
  unfold liftGam
  split_ifs
  · simp
  · unfold rootMu
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    refine Real.sqrt_le_one.2 ?_
    rcases p with p | p
    · change P.w ≤ 1; linarith [P.hwq, P.hq0]
    · exact P.hq_lt1.le
  · simp
  · simp

/-- **Alive global ports are the ports of the tile of positive weight.** -/
theorem alive_lift {e : Torus3D H.L → ℝ} {st : TileExecState P H T} (h : SlotInv T e st)
    (p : {i // i ∈ A₀} ⊕ {i // i ∈ A₀}) (hQ : portSiteOf p ∈ T.Q_0) :
    (p ∈ portAlive A₀ (ofExec T st) → 0 < tilePortMass2 T st (liftPort T p hQ) ∧
      rootMu P.w P.q p = liftGam T e p * tileRoot T st (liftPort T p hQ)) ∧
    (p ∉ portAlive A₀ (ofExec T st) → liftGam T e p = 0 ∨
      ¬ 0 < tilePortMass2 T st (liftPort T p hQ)) := by
  have hact : (ofExec T st).act = st.curSt.activeSet := ofAcc_act _ _ _
  have hq1 : P.q ≠ 1 := P.hq_lt1.ne
  have hq := P.hq0
  have hw := P.hw_pos
  have hz : ∀ a, portSite T a = portSiteOf p → portSiteOf p ∉ st.curSt.activeSet →
      tilePortMass2 T st a = 0 := fun a ha hn => by
    unfold tilePortMass2; dsimp only; rw [ha, ite_eq_left hn]
  by_cases hx : portSiteOf p ∈ st.curSt.activeSet
  swap
  · refine ⟨fun h' => absurd (hact ▸ alive_act h') hx, fun _ => Or.inr ?_⟩
    rw [hz _ (portSite_liftPort p hQ) hx]; exact lt_irrefl _
  have hm : (ofExec T st).mass (portSiteOf p) = st.portMass (portSiteOf p) := by
    rw [exec_mass, ite_eq_left hx]
  have hres : tilePortMass2 T st (resPortOf T _ hQ) =
      if portSiteOf p ∈ st.remSlots then P.q else st.portMass (portSiteOf p) := by
    unfold tilePortMass2; dsimp only
    rw [portSite_resPortOf, portIsBit_resPortOf]; simp [hx]
  have hbit : tilePortMass2 T st (bitPortOf T _ hQ) =
      if portSiteOf p ∈ st.remSlots then P.w else 0 := by
    unfold tilePortMass2; dsimp only
    rw [portSite_bitPortOf, portIsBit_bitPortOf]; simp [hx]
  rcases p with i | i
  · -- bit port
    have hal : Sum.inl i ∈ portAlive A₀ (ofExec T st) ↔ st.portMass i.1 = 1 := by
      rw [mem_portAlive]
      change i.1 ∈ (ofExec T st).act ∧ _ ↔ _
      rw [hact, show (ofExec T st).mass i.1 = st.portMass i.1 from hm]
      exact ⟨fun h => h.2, fun h => ⟨hx, h⟩⟩
    have hB : isBitP (Sum.inl i : {i // i ∈ A₀} ⊕ {i // i ∈ A₀}) := trivial
    rw [hal]
    by_cases hs : portSiteOf (Sum.inl i) ∈ T.slotList
    · have e1 : liftPort T (Sum.inl i) hQ = bitPortOf T _ hQ := ite_eq_left ⟨hs, hB⟩
      have e2 : liftGam T e (Sum.inl i) = 1 := ite_eq_left hs
      rw [e1, e2, hbit, one_mul]
      unfold tileRoot
      rw [hbit]
      rcases h.slot _ hs hx with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [ite_eq_left h1]
        exact ⟨fun _ => ⟨hw, rfl⟩, fun h3 => absurd h2 h3⟩
      · rw [ite_eq_right h1]
        exact ⟨fun h3 => absurd (h2.symm.trans h3) hq1, fun _ => Or.inr (lt_irrefl _)⟩
    · have e1 : liftPort T (Sum.inl i) hQ = resPortOf T _ hQ := ite_eq_right fun h' => hs h'.1
      obtain ⟨h1, h2⟩ := h.other _ hs hx
      have h2' : st.portMass i.1 = e i.1 := h2
      rw [e1, hres, ite_eq_right h1, h2, h2']
      unfold tileRoot liftGam
      rw [hres, ite_eq_right h1, h2, ite_eq_right hs]
      by_cases he : e i.1 = 1
      · have he' : e (portSiteOf (Sum.inl i : {i // i ∈ A₀} ⊕ {i // i ∈ A₀})) = 1 := he
        rw [he', ite_eq_left rfl]
        exact ⟨fun _ => ⟨one_pos, by simp⟩, fun h3 => absurd he h3⟩
      · have he' : ¬ e (portSiteOf (Sum.inl i : {i // i ∈ A₀} ⊕ {i // i ∈ A₀})) = 1 := he
        rw [ite_eq_right he', ite_eq_left hB]
        exact ⟨fun h3 => absurd h3 he, fun _ => Or.inl rfl⟩
  · have hal : Sum.inr i ∈ portAlive A₀ (ofExec T st) := by
      rw [mem_portAlive]
      change i.1 ∈ (ofExec T st).act
      rw [hact]; exact hx
    have hB : ¬ isBitP (Sum.inr i : {i // i ∈ A₀} ⊕ {i // i ∈ A₀}) := fun h => h
    refine ⟨fun _ => ?_, fun h' => absurd hal h'⟩
    have e1 : liftPort T (Sum.inr i) hQ = resPortOf T _ hQ := ite_eq_right fun h' => hB h'.2
    by_cases hs : portSiteOf (Sum.inr i) ∈ T.slotList
    · have e2 : liftGam T e (Sum.inr i) = 1 := ite_eq_left hs
      rw [e1, e2, one_mul]
      unfold tileRoot
      rw [hres]
      rcases h.slot _ hs hx with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [ite_eq_left h1]; exact ⟨hq, rfl⟩
      · rw [ite_eq_right h1, h2]; exact ⟨hq, rfl⟩
    · obtain ⟨h1, h2⟩ := h.other _ hs hx
      rw [e1]
      unfold tileRoot liftGam
      rw [hres, ite_eq_right h1, h2, ite_eq_right hs]
      rcases h.two _ hs hx with he | he
      · rw [he, ite_eq_left rfl]; exact ⟨one_pos, by simp⟩
      · rw [he, ite_eq_right hq1, ite_eq_right hB, one_mul]; exact ⟨hq, rfl⟩

open scoped Classical in
/-- Matrix of the lift. -/
def liftM (A₀ : Finset (Torus3D H.L)) (T : TileConfig P H s l) (e : Torus3D H.L → ℝ) :
    Matrix ({i // i ∈ A₀} ⊕ {i // i ∈ A₀}) (PortIdx T) ℂ :=
  Matrix.of fun p a => if h : portSiteOf p ∈ T.Q_0 then (if a = liftPort T p h then liftGam T e p else 0) else 0

lemma liftM_mul (e : Torus3D H.L → ℝ) (J : Matrix (PortIdx T) (PortIdx T) ℂ)
    {p p' : {i // i ∈ A₀} ⊕ {i // i ∈ A₀}} (h : portSiteOf p ∈ T.Q_0) (h' : portSiteOf p' ∈ T.Q_0) :
    (liftM A₀ T e * J * (liftM A₀ T e)ᵀ) p p' =
      liftGam T e p * liftGam T e p' * J (liftPort T p h) (liftPort T p' h') := by
  rw [Matrix.mul_apply]
  simp only [liftM, Matrix.transpose_apply, Matrix.of_apply, h', ↓reduceDIte, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [Matrix.mul_apply]
  simp only [Matrix.of_apply, h, ↓reduceDIte, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte]
  ring

lemma liftM_mul_zero (e : Torus3D H.L → ℝ) (J : Matrix (PortIdx T) (PortIdx T) ℂ)
    {p p' : {i // i ∈ A₀} ⊕ {i // i ∈ A₀}} (h : ¬ (portSiteOf p ∈ T.Q_0 ∧ portSiteOf p' ∈ T.Q_0)) :
    (liftM A₀ T e * J * (liftM A₀ T e)ᵀ) p p' = 0 := by
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun a _ => ?_
  by_cases h1 : portSiteOf p ∈ T.Q_0
  · have h2 : ¬ portSiteOf p' ∈ T.Q_0 := fun h3 => h ⟨h1, h3⟩
    simp [liftM, h2]
  · rw [Matrix.mul_apply]
    simp [liftM, h1]

/-- The lift costs a factor `2` in the operator norm. -/
theorem liftM_opNorm (e : Torus3D H.L → ℝ) {J : Matrix (PortIdx T) (PortIdx T) ℂ} {c : ℝ}
    (hJ : Traces.OpNormLe J c) :
    Traces.OpNormLe (liftM A₀ T e * J * (liftM A₀ T e)ᵀ) (2 * c) := by
  have hent : ∀ p a, ‖liftM A₀ T e p a‖ ≤ if portSiteOf p = portSite T a then 1 else 0 := fun p a => by
    unfold liftM
    rw [Matrix.of_apply]
    by_cases h : portSiteOf p ∈ T.Q_0
    · rw [dite_eq_left h]
      by_cases ha : a = liftPort T p h
      · rw [ite_eq_left ha, ite_eq_left (by rw [ha, portSite_liftPort])]; exact liftGam_le e p
      · rw [ite_eq_right ha, norm_zero]; split_ifs <;> norm_num
    · rw [dite_eq_right h, norm_zero]; split_ifs <;> norm_num
  have h1 : Traces.OpNormLe (liftM A₀ T e) (Real.sqrt (1 * 2)) := by
    refine ResetGeom.opNormLe_of_row_col_sum _ zero_le_one zero_le_two (fun p => ?_) fun a => ?_
    · unfold liftM
      simp only [Matrix.of_apply]
      by_cases h : portSiteOf p ∈ T.Q_0
      · simp only [h, ↓reduceDIte]
        rw [Finset.sum_eq_single (liftPort T p h) (fun a _ ha => by simp [ha]) (by simp)]
        rw [ite_eq_left rfl]; exact liftGam_le e p
      · simp [h]
    · refine (Finset.sum_le_sum fun p _ => hent p a).trans ?_
      rw [Fintype.sum_sum_type]
      have hs : ∑ i : {i // i ∈ A₀}, (if i.1 = portSite T a then (1 : ℝ) else 0) ≤ 1 := by
        rw [Finset.sum_coe_sort A₀ (fun i => if i = portSite T a then (1 : ℝ) else 0),
          Finset.sum_ite_eq']
        split_ifs <;> norm_num
      have h2 : (1 : ℝ) + 1 = 2 := by norm_num
      rw [← h2]
      exact add_le_add hs hs
  have h2 := Traces.opNormLe_mul (Traces.opNormLe_mul h1 hJ) (HeatScores.opNormLe_transpose h1)
  refine Traces.opNormLe_mono h2 (le_of_eq ?_)
  have := Real.mul_self_sqrt (show (0 : ℝ) ≤ 1 * 2 by norm_num)
  linear_combination c * this

/-- **The global deletion record over `Q_0` is the lift of `localJIncrement`.** -/
theorem lift_rec {e : Torus3D H.L → ℝ} {st pre : TileExecState P H T} {V : Finset (PortIdx T)}
    {Z : Finset (Torus3D H.L)} (hZ : StepData st pre V Z) (hKQ : T.K_0 ⊆ T.Q_0)
    (h : ExecOK T st) (h' : ExecOK T pre) (hI : SlotInv T e st) (hI' : SlotInv T e pre)
    (hA : st.curSt.activeSet ⊆ A₀) {p p' : {i // i ∈ A₀} ⊕ {i // i ∈ A₀}}
    (hS : portAlive A₀ (ofExec T pre) ⊆ portAlive A₀ (ofExec T st))
    (hp : portSiteOf p ∈ T.Q_0) (hp' : portSiteOf p' ∈ T.Q_0) :
    recordJ (portAlive A₀ (ofExec T pre)) (portAlive A₀ (ofExec T st) \ portAlive A₀ (ofExec T pre))
        (portK A₀ P.w P.q (ofExec T st)) (portK A₀ P.w P.q (ofExec T pre)) p p' =
      (liftM A₀ T e * localJIncrement T st pre V * (liftM A₀ T e)ᵀ) p p' := by
  have hact : (ofExec T st).act = st.curSt.activeSet := ofAcc_act _ _ _
  have hact' : (ofExec T pre).act = pre.curSt.activeSet := ofAcc_act _ _ _
  rw [liftM_mul e _ hp hp']
  by_cases hal : p ∈ portAlive A₀ (ofExec T pre) ∧ p' ∈ portAlive A₀ (ofExec T pre)
  · obtain ⟨h1, h2⟩ := (alive_lift hI' p hp).1 hal.1
    obtain ⟨h1', h2'⟩ := (alive_lift hI' p' hp').1 hal.2
    have hroot : ∀ a, 0 < tilePortMass2 T pre a → tileRoot T pre a = tileRoot T st a := fun a ha => by
      unfold tileRoot
      rw [hZ.mass] at ha ⊢
      split_ifs at ha ⊢ with hc
      · exact absurd ha (lt_irrefl _)
      · rfl
    rw [global_rec P.hw_pos.le P.hq0.le P.hwq P.hq_lt1.ne hI.twoMass hI'.twoMass (hact ▸ hA)
      (hact' ▸ hZ.act.trans hA) hS hal.1 hal.2,
      local_rec h h' hI hI' hZ.mass (fun x hx => ?_) h1 h1', portSite_liftPort, portSite_liftPort,
      h2, h2', hroot _ h1, hroot _ h1']
    · ring
    · have hxZ : x ∉ Z := fun hc => hx (hKQ (hZ.Z_K0 hc))
      obtain ⟨g1, g2⟩ := hZ.off x hxZ
      exact ofAcc_mass_of_eq (by rw [g1]) g2
  · have hL : recordJ (portAlive A₀ (ofExec T pre))
        (portAlive A₀ (ofExec T st) \ portAlive A₀ (ofExec T pre)) (portK A₀ P.w P.q (ofExec T st))
        (portK A₀ P.w P.q (ofExec T pre)) p p' = 0 := by
      unfold recordJ; rw [ite_eq_right hal]
    rw [hL]
    have hz : ∀ a b, ¬ 0 < tilePortMass2 T pre a ∨ ¬ 0 < tilePortMass2 T pre b →
        localJIncrement T st pre V a b = 0 := fun a b hab => by
      unfold localJIncrement
      refine ite_eq_right fun hc => ?_
      rcases hab with h3 | h3
      · exact h3 hc.1
      · exact h3 hc.2.1
    by_cases h1 : p ∈ portAlive A₀ (ofExec T pre)
    · rcases (alive_lift hI' p' hp').2 fun h2 => hal ⟨h1, h2⟩ with h3 | h3
      · rw [h3]; ring
      · rw [hz _ _ (Or.inr h3), mul_zero]
    · rcases (alive_lift hI' p hp).2 h1 with h3 | h3
      · rw [h3]; ring
      · rw [hz _ _ (Or.inl h3), mul_zero]

end Lift

end

end Anderson3D.GapALegalForm
