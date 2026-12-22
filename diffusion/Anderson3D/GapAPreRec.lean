import Anderson3D.GapAPreStruct
import Anderson3D.GapALegalRowStep

/-!
# Part A, prestates: tile states as mass states, telescoped records, stop caps

* `msOf st`: the tile state as a `MassState`; its diagonal, inverse, `A`, `U`, `|W|`, fourth sum and
  weighted defect are the tile quantities (`msOf_*`).
* `RecTel b st`: at sites active in `st` the records are the net changes from the state `b`.
* `StopCaps st`: the bounds tested by the stopping rule on the records.
-/

namespace Anderson3D.OrdinaryTile.GapAPre

open scoped BigOperators Matrix ComplexOrder Matrix.Norms.L2Operator
open Anderson3D Anderson3D.StageState Anderson3D.OrdinaryTile Anderson3D.GapA.Exec
open Anderson3D.GapALegal
open AndersonTools

noncomputable section

variable {P : ScaleParams} {H : HorizonConfig P} {s l : ℕ} {T : TileConfig P H s l}

/-! ## The mass state of a tile state -/

/-- The tile state as a state with one mass per site. -/
def msOf (st : TileExecState P H T) : MassState H.L :=
  ⟨st.curSt.E, T.t, st.curSt.site, st.portMass⟩

lemma msOf_act (st : TileExecState P H T) : (msOf st).act = st.curSt.activeSet := rfl

lemma msOf_diag (st : TileExecState P H T) : (msOf st).diag = tilePhysDiag T st := rfl

lemma msOf_op (st : TileExecState P H T) : (msOf st).op = tilePhysOp T st := rfl

lemma msOf_A (st : TileExecState P H T) (i : Torus3D H.L) : (msOf st).A i = tileSiteA T st i := rfl

lemma msOf_isUnit {st : TileExecState P H T} (h : MatCore st) : IsUnit (msOf st).op.det := by
  have := congrArg Matrix.det h.inv
  rw [Matrix.det_mul, Matrix.det_one] at this
  exact IsUnit.of_mul_eq_one _ this

lemma msOf_res {st : TileExecState P H T} (h : MatCore st) : (msOf st).res = st.fullG :=
  Matrix.inv_eq_right_inv h.inv

lemma msOf_U {st : TileExecState P H T} (h : MatCore st) (i : Torus3D H.L) :
    (msOf st).U i = tileDiagU T st i := by
  unfold MassState.U tileDiagU; rw [msOf_res h]; rfl

/-- `‖√A‖² = ‖A‖` on the active set. -/
lemma norm_sqrtA {st : TileExecState P H T} (h : MatCore st) {i : Torus3D H.L}
    (hi : i ∈ st.curSt.activeSet) : ‖st.sqrtA i‖ = Real.sqrt ‖tileSiteA T st i‖ := by
  rw [← h.sqA i hi, norm_mul, Real.sqrt_mul_self (norm_nonneg _)]

lemma msOf_W {st : TileExecState P H T} (h : MatCore st) {i j : Torus3D H.L}
    (hi : i ∈ st.curSt.activeSet) (hj : j ∈ st.curSt.activeSet) (hij : i ≠ j) :
    (msOf st).W i j = ‖tilePhysW T st i j‖ := by
  have hW : tilePhysW T st i j = st.sqrtA i * st.fullG i j * st.sqrtA j := by
    unfold tilePhysW TrialUpdates.physW
    rw [ite_eq_right (fun h' => hij h'.1), sub_zero]
  unfold MassState.W
  rw [hW, norm_mul, norm_mul, norm_sqrtA h hi, norm_sqrtA h hj, msOf_res h, msOf_A, msOf_A]

/-- Off-diagonal port weight between active sites. -/
lemma offDiagF_physH {st : TileExecState P H T} (h : MatCore st) {i j : Torus3D H.L}
    (hi : i ∈ st.curSt.activeSet) (hj : j ∈ st.curSt.activeSet) (hij : i ≠ j) :
    TrialUpdates.offDiagF (tilePhysH T st) i j = T.t * (msOf st).W i j ^ 2 := by
  unfold TrialUpdates.offDiagF tilePhysH
  rw [ite_eq_right hij, ite_eq_left ⟨hi, hj⟩, norm_mul, mul_pow, msOf_W h hi hj hij,
    Complex.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt T.t_pos.le]

lemma offDiagF_physH_inactive {st : TileExecState P H T} {i j : Torus3D H.L}
    (hj : j ∉ st.curSt.activeSet) : TrialUpdates.offDiagF (tilePhysH T st) i j = 0 := by
  unfold TrialUpdates.offDiagF tilePhysH
  rw [ite_eq_right (fun h' : i ∈ _ ∧ j ∈ _ => hj h'.2)]
  simp

lemma msOf_H4 {st : TileExecState P H T} (h : MatCore st) {i : Torus3D H.L}
    (hi : i ∈ st.curSt.activeSet) :
    (msOf st).H4 i = TrialUpdates.rowFourthSumH (tilePhysH T st) i := by
  unfold MassState.H4 TrialUpdates.rowFourthSumH
  rw [msOf_act]
  refine Finset.sum_subset_zero_on_sdiff (Finset.subset_univ _) (fun j hj => ?_) (fun j hj => ?_)
  · rw [offDiagF_physH_inactive (Finset.mem_sdiff.mp hj).2]; simp
  · by_cases hij : j = i
    · subst hij; simp [TrialUpdates.offDiagF]
    · rw [ite_eq_right hij, offDiagF_physH h hi hj (Ne.symm hij)]; rfl

lemma msOf_S2 {st : TileExecState P H T} (h : MatCore st) {i : Torus3D H.L}
    (hi : i ∈ st.curSt.activeSet) :
    (msOf st).S2 i = TrialUpdates.weightedDefectS (tilePhysH T st) (tileDiagU T st) i := by
  unfold MassState.S2 TrialUpdates.weightedDefectS
  rw [msOf_act]
  refine Finset.sum_subset_zero_on_sdiff (Finset.subset_univ _) (fun j hj => ?_) (fun j hj => ?_)
  · rw [offDiagF_physH_inactive (Finset.mem_sdiff.mp hj).2, zero_mul]
  · by_cases hij : j = i
    · subst hij; simp [TrialUpdates.offDiagF]
    · rw [ite_eq_right hij, offDiagF_physH h hi hj (Ne.symm hij), msOf_U h]; rfl

/-! ## Telescoped records -/

/-- **The records are the net changes from `b`** at the sites still active in `st`. -/
structure RecTel (b st : TileExecState P H T) : Prop where
  act : st.curSt.activeSet ⊆ b.curSt.activeSet
  U : ∀ i ∈ st.curSt.activeSet, st.recU i = tileDiagU T st i - tileDiagU T b i
  H4 : ∀ i ∈ st.curSt.activeSet, st.recH i =
    TrialUpdates.rowFourthSumH (tilePhysH T st) i - TrialUpdates.rowFourthSumH (tilePhysH T b) i
  S2 : ∀ i ∈ st.curSt.activeSet, st.recS i =
    TrialUpdates.weightedDefectS (tilePhysH T st) (tileDiagU T st) i -
      TrialUpdates.weightedDefectS (tilePhysH T b) (tileDiagU T b) i
  W : ∀ i ∈ st.curSt.activeSet, ∀ j ∈ st.curSt.activeSet,
    st.recW i j = torusSpatialWeight H.L i j * (tilePhysW T st i j - tilePhysW T b i j)

lemma recTel_advance {A_pass : ℝ} {b st preN : TileExecState P H T} (h : RecTel b st)
    (hact : preN.curSt.activeSet ⊆ st.curSt.activeSet) (V : Finset (PortIdx T))
    (far : Torus3D H.L → Torus3D H.L → Bool) :
    RecTel b (advanceTileRecords T A_pass st preN V far) := by
  refine ⟨hact.trans h.act, fun i hi => ?_, fun i hi => ?_, fun i hi => ?_, fun i hi j hj => ?_⟩
  · replace hi : i ∈ preN.curSt.activeSet := hi
    change st.recU i + (if i ∈ preN.curSt.activeSet then
      tileDiagU T preN i - tileDiagU T st i else 0) = tileDiagU T preN i - tileDiagU T b i
    rw [ite_eq_left hi, h.U i (hact hi)]; ring
  · replace hi : i ∈ preN.curSt.activeSet := hi
    change st.recH i + (if i ∈ preN.curSt.activeSet then
      TrialUpdates.rowFourthSumH (tilePhysH T preN) i -
        TrialUpdates.rowFourthSumH (tilePhysH T st) i else 0) =
      TrialUpdates.rowFourthSumH (tilePhysH T preN) i - TrialUpdates.rowFourthSumH (tilePhysH T b) i
    rw [ite_eq_left hi, h.H4 i (hact hi)]; ring
  · replace hi : i ∈ preN.curSt.activeSet := hi
    change st.recS i + (if i ∈ preN.curSt.activeSet then
      TrialUpdates.weightedDefectS (tilePhysH T preN) (tileDiagU T preN) i -
        TrialUpdates.weightedDefectS (tilePhysH T st) (tileDiagU T st) i else 0) =
      TrialUpdates.weightedDefectS (tilePhysH T preN) (tileDiagU T preN) i -
        TrialUpdates.weightedDefectS (tilePhysH T b) (tileDiagU T b) i
    rw [ite_eq_left hi, h.S2 i (hact hi)]; ring
  · replace hi : i ∈ preN.curSt.activeSet := hi
    replace hj : j ∈ preN.curSt.activeSet := hj
    change st.recW i j + (if i ∈ preN.curSt.activeSet ∧ j ∈ preN.curSt.activeSet then
      ((torusSpatialWeight H.L i j : ℝ) : ℂ) * (tilePhysW T preN i j - tilePhysW T st i j) else 0) =
      ((torusSpatialWeight H.L i j : ℝ) : ℂ) * (tilePhysW T preN i j - tilePhysW T b i j)
    rw [ite_eq_left ⟨hi, hj⟩, h.W i (hact hi) j (hact hj)]; ring

/-- Bounds tested by the stopping rule on the records. -/
structure StopCaps (st : TileExecState P H T) : Prop where
  W : ∀ i ∈ T.Q_test, ∀ j ∈ T.Q_test, ‖st.recW i j‖ ≤ (1 / 4 : ℝ) * T.t ^ Freedman.sPar
  U : ∀ i ∈ T.Q_test, ‖st.recU i‖ ≤ (1 / 4 : ℝ) * T.t ^ Freedman.sPar
  H4 : ∀ i ∈ T.Q_test, |st.recH i| ≤ (1 / 4 : ℝ) * T.Hscale * T.t ^ (Freedman.kPar / 4)
  S2 : ∀ i ∈ T.Q_test, st.recS i ≤ T.t ^ (T.rExp - P.d_col / 2)
  J : ‖st.recJ‖ ≤ (1 / 4 : ℝ) * T.t ^ (Freedman.aStarPar / 2)
  L : ‖st.recL‖ ≤ (1 / 4 : ℝ) * T.t ^ (Freedman.aStarPar / 2)

lemma stopCaps_advance {A_pass : ℝ} {st preN : TileExecState P H T} {V : Finset (PortIdx T)}
    {far : Torus3D H.L → Torus3D H.L → Bool}
    (hs : (advanceTileRecords T A_pass st preN V far).stopped = false) :
    StopCaps (advanceTileRecords T A_pass st preN V far) := by
  unfold advanceTileRecords checkStopThresholds at hs
  simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not] at hs
  obtain ⟨⟨⟨⟨⟨⟨⟨_, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, _⟩ := hs
  push Not at h1 h2 h3 h4 h5 h6
  exact ⟨fun i hi j hj => (h1 i hi j hj).le, fun i hi => (h2 i hi).le, fun i hi => (h3 i hi).le,
    fun i hi => (h4 i hi).le, h5.le, h6.le⟩

/-- An unstopped step only removes active sites. -/
lemma act_step {A_pass : ℝ} {st st' : TileExecState P H T} (hsh : StepShape A_pass st st') :
    st'.curSt.activeSet ⊆ st.curSt.activeSet := by
  intro i hi
  have hi' : (st'.curSt.site i).kind ≠ .terminal := (Finset.mem_filter.mp hi).2
  refine mem_active_of_ne ?_
  cases hsh with
  | skip n sl rc hsl hact h => subst h; exact hi'
  | aux x ξ rc hx hk ha h =>
    subst h
    exact (active_single st x (auxSlotUpdate P T.t (st.curSt.site x) ξ (st.fullG x x)).1 rfl i) ▸ hi'
  | cpl x f rc hx hk ha h =>
    subst h
    exact (active_single st x
      (coupledSlotUpdate P H s (st.curSt.site x) (st.savedSign x) f).1 rfl i) ▸ hi'
  | casc x fin rc far hx hk ha hlate hab h =>
    subst h
    change (cascSite st (casc st x fin).queried fin i).kind ≠ .terminal at hi'
    unfold cascSite at hi'
    split_ifs at hi' with hz
    · exact absurd rfl hi'
    · exact hi'

/-- **One unstopped step keeps the telescoped records and the stop caps.** -/
theorem rec_step {A_pass : ℝ} {b st st' : TileExecState P H T} (hsh : StepShape A_pass st st')
    (hstop : st'.stopped = false) (h : RecTel b st) (hc : StopCaps st) :
    RecTel b st' ∧ StopCaps st' := by
  have hact := act_step hsh
  cases hsh with
  | skip i sl rc hsl hact' h' =>
    subst h'; exact ⟨⟨h.act, h.U, h.H4, h.S2, h.W⟩, ⟨hc.W, hc.U, hc.H4, hc.S2, hc.J, hc.L⟩⟩
  | aux x ξ rc hx hk ha h' => subst h'; exact ⟨recTel_advance h hact _ _, stopCaps_advance hstop⟩
  | cpl x f rc hx hk ha h' => subst h'; exact ⟨recTel_advance h hact _ _, stopCaps_advance hstop⟩
  | casc x fin rc far hx hk ha hlate hab h' =>
    subst h'; exact ⟨recTel_advance h hact _ _, stopCaps_advance hstop⟩

/-- Records and caps at tile entry. -/
lemma rec_init (T : TileConfig P H s l) (st0 : GlobalStageState H.L) (mass0 : Torus3D H.L → ℝ)
    (σ₀ : Torus3D H.L → Bool) :
    RecTel (initTileExecStateM T st0 mass0 σ₀) (initTileExecStateM T st0 mass0 σ₀) ∧
      StopCaps (initTileExecStateM T st0 mass0 σ₀) := by
  have ht := T.t_pos
  have hH : 0 ≤ T.Hscale := Real.rpow_nonneg ht.le _
  refine ⟨⟨subset_rfl, fun i _ => ?_, fun i _ => ?_, fun i _ => ?_, fun i _ j _ => ?_⟩,
    ⟨fun i _ j _ => ?_, fun i _ => ?_, fun i _ => ?_, fun i _ => ?_, ?_, ?_⟩⟩
  · rw [sub_self]; rfl
  · rw [sub_self]; rfl
  · rw [sub_self]; rfl
  · rw [sub_self, mul_zero]; rfl
  · change ‖(0 : ℂ)‖ ≤ _; rw [norm_zero]; positivity
  · change ‖(0 : ℂ)‖ ≤ _; rw [norm_zero]; positivity
  · change |(0 : ℝ)| ≤ _; rw [abs_zero]; positivity
  · change (0 : ℝ) ≤ _; positivity
  · change ‖(0 : Matrix (PortIdx T) (PortIdx T) ℂ)‖ ≤ _; rw [norm_zero]; positivity
  · change ‖(0 : Matrix (PortIdx T) (PortIdx T) ℂ)‖ ≤ _; rw [norm_zero]; positivity

/-- **Records at every unstopped prefix.** -/
theorem rec_prefix {A_pass : ℝ} (T : TileConfig P H s l) (st0 : GlobalStageState H.L)
    (mass0 : Torus3D H.L → ℝ) (σ₀ : Torus3D H.L → Bool) (ω : TileOmega P H T) (k : ℕ)
    (hnd : ∀ j ≤ k, (runTilePrefixM T st0 mass0 σ₀ A_pass j ω).remSlots.Nodup)
    (hstop : (runTilePrefixM T st0 mass0 σ₀ A_pass k ω).stopped = false) :
    RecTel (initTileExecStateM T st0 mass0 σ₀) (runTilePrefixM T st0 mass0 σ₀ A_pass k ω) ∧
      StopCaps (runTilePrefixM T st0 mass0 σ₀ A_pass k ω) := by
  induction k with
  | zero => exact rec_init T st0 mass0 σ₀
  | succ k ih =>
    have hs := stepTileExec_stopped_false_of_succ T A_pass ω
      (runTilePrefixM T st0 mass0 σ₀ A_pass k ω) hstop
    obtain ⟨h1, h2⟩ := ih (fun j hj => hnd j (by omega)) hs
    exact rec_step (stepShape_of_unstopped A_pass ω _ (hnd k (by omega)) hstop) hstop h1 h2

end

end Anderson3D.OrdinaryTile.GapAPre
