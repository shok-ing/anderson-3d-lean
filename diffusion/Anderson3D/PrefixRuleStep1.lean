import Anderson3D.PrefixRuleEntry
import Anderson3D.PrefixLimDel

/-!
# Stored trials at one horizon: normalisations, running inverse, records

* `act_low` : at a prefix without alarm the normalisation of every active site is at least `X ^ (-4)` in norm, `ℓ ≥ 1/X`;
* `mass_low` : and its mass is at least `q`;
* `fullG_div` : the running inverse is one update of the entering one, if the cumulative divisors are good. The records are not used;
* `siteRun_eq` : `siteRun` is the run with its port records erased;
* `StepF`, `step_f` : the records which are indexed by sites grow by differences of functions of the state, for every kind of step.
-/

namespace Anderson3D.PrefixRule

open Anderson3D Anderson3D.StageState Anderson3D.OrdinaryTile Anderson3D.GapLoc Anderson3D.GapTrans Anderson3D.AugSweep
open Anderson3D.PrefixGreen
open AndersonTools

noncomputable section

variable {P : ScaleParams} {H : HorizonConfig P} {s l : ℕ} {T : TileConfig P H s l}
variable {B : Finset (Torus3D H.L)} {E : ℝ} {rec : Torus3D H.L → SiteData} {mass : Torus3D H.L → ℝ} {sgn : Torus3D H.L → Bool}

/-- An earlier prefix has no alarm. -/
lemma alarm_before {A : ℝ} (ω : TileOmega P H T) {j n : ℕ} (hj : j ≤ n)
    (h : (locRun T B E rec mass sgn A n ω).spatialAlarm = false) : (locRun T B E rec mass sgn A j ω).spatialAlarm = false := by
  rw [locRun_eq_iterFree] at h ⊢
  exact alarm_mono ω rfl hj h

/-- **Active sites at a prefix without alarm.** -/
theorem act_low {X A : ℝ} (ω : TileOmega P H T) (I : StoredEntry T X A B E rec mass sgn) {n : ℕ} (hn : n ≤ T.numSlots)
    (hal : (locRun T B E rec mass sgn A n ω).spatialAlarm = false) {z : Torus3D H.L}
    (hk : ((locRun T B E rec mass sgn A n ω).curSt.site z).kind ≠ .terminal) :
    (X ^ 4)⁻¹ ≤ ‖tileSiteA T (locRun T B E rec mass sgn A n ω) z‖ ∧
      (((locRun T B E rec mass sgn A n ω).curSt.site z).kind ≠ .coupled → X⁻¹ ≤ ((locRun T B E rec mass sgn A n ω).curSt.site z).ℓ) := by
  obtain ⟨η, C1, u0, ρ', N, K, st, m, σ, I1, I2⟩ := I
  obtain ⟨δ, R, E', -, -⟩ := I1.core I2 ω
  obtain ⟨a1, a2⟩ := relD_run (A := A) E'.D ω n hn
  have hal' : (iterFree T A ω (initTileExecStateM T st m σ) n).spatialAlarm = false := by
    rw [← a1, ← locRun_eq_iterFree]; exact hal
  have D := a2 hal'
  rw [← locRun_eq_iterFree] at D
  have hB : z ∈ B := by by_contra h; exact hk (D.off _ h)
  have hkk := D.kind z hB
  have hcr := D.crd z hB (by rw [← hkk]; exact hk)
  have hX := E'.D.hX
  constructor
  · have h1 : tileSiteA T (locRun T B E rec mass sgn A n ω) z = (locRun T B E rec mass sgn A n ω).sqrtA z *
        (locRun T B E rec mass sgn A n ω).sqrtA z := by
      rw [hcr.sqH]
      unfold tileSiteA sA
      rw [D.a z hB, D.ell z hB, D.mass z hB, hkk]
    rw [h1, norm_mul]
    have h2 := hcr.qlH
    have h3 : 0 < (X ^ 2)⁻¹ := inv_pos.2 (by positivity)
    calc (X ^ 4)⁻¹ = (X ^ 2)⁻¹ * (X ^ 2)⁻¹ := by rw [← mul_inv]; ring_nf
      _ ≤ _ := mul_le_mul h2 h2 h3.le (norm_nonneg _)
  · intro h
    rw [D.ell z hB]
    exact hcr.lB (by rw [← hkk]; exact h)

/-- **Masses of active sites** are at least `q`. -/
theorem mass_low {X A : ℝ} (ω : TileOmega P H T) (I : StoredEntry T X A B E rec mass sgn) {n : ℕ} (hn : n ≤ T.numSlots)
    (hal : (locRun T B E rec mass sgn A n ω).spatialAlarm = false) {z : Torus3D H.L}
    (hk : ((locRun T B E rec mass sgn A n ω).curSt.site z).kind ≠ .terminal) :
    z ∈ B ∧ P.q ≤ (locRun T B E rec mass sgn A n ω).portMass z := by
  obtain ⟨η, C1, u0, ρ', N, K, st, m, σ, I1, I2⟩ := I
  obtain ⟨δ, R, E', -, -⟩ := I1.core I2 ω
  obtain ⟨C0, hc⟩ := I1.coord
  obtain ⟨a1, a2⟩ := relD_run (A := A) E'.D ω n hn
  have hal' : (iterFree T A ω (initTileExecStateM T st m σ) n).spatialAlarm = false := by
    rw [← a1, ← locRun_eq_iterFree]; exact hal
  have D := a2 hal'
  rw [← locRun_eq_iterFree] at D
  have hB : z ∈ B := by by_contra h; exact hk (D.off _ h)
  have hke : ((iterFree T A ω (initTileExecStateM T st m σ) n).curSt.site z).kind ≠ .terminal := by rw [← D.kind z hB]; exact hk
  refine ⟨hB, ?_⟩
  rw [D.mass z hB]
  rcases D.massP z hke with h | h
  · rw [h]
    have hk0 : ((initTileExecStateM T st m σ : TileExecState P H T).curSt.site z).kind ≠ .terminal := by
      rcases D.kind0 z with h' | h'
      · rwa [← h']
      · exact absurd h' hke
    have h1 := (OrdinaryTile.GapAPre.isEntry_init T st m σ)
    rw [h1.mass z]
    exact (hc.site z (by rw [← h1.site z]; exact hk0)).mass_lo
  · rw [h]

/-- **The running inverse is one update of the entering one**; only the divisor tests are used. -/
theorem fullG_div {X A : ℝ} (ω : TileOmega P H T) (I : StoredEntry T X A B E rec mass sgn) {n : ℕ} (hn : n ≤ T.numSlots)
    (hal : (locRun T B E rec mass sgn A n ω).spatialAlarm = false)
    (hd : ∀ j ≤ n, DivOK T (X ^ 100) (locInit T B E rec mass sgn) (locRun T B E rec mass sgn A j ω)) :
    (locRun T B E rec mass sgn A n ω).fullG = woodburyUpdateRes (locInit T B E rec mass sgn).fullG
      (locRun T B E rec mass sgn A n ω).editedSet (locRun T B E rec mass sgn A n ω).cumDiagShift := by
  obtain ⟨η, C1, u0, ρ', N, K, st, m, σ, I1, I2⟩ := I
  obtain ⟨δ, R, E', -, -⟩ := I1.core I2 ω
  have hal' : (iterFree T A ω (initTileExecStateM T st m σ) n).spatialAlarm = false := by
    rw [← (relD_run (A := A) E'.D ω n hn).1, ← locRun_eq_iterFree]; exact hal
  simp only [locRun_eq_iterFree] at hd ⊢
  exact (full_eq E'.D ω hn hal' fun j hj => ⟨(green_near E'.D E'.G ω (hj.trans hn)
    (alarm_mono ω (by rw [E'.D.stE, E'.D.alE]) hj hal') (Or.inr fun i hi => hd i (hi.trans hj))).1.1, (hd j hj).1⟩).2

/-- `siteRun` is the stored run with its port records erased. -/
theorem siteRun_eq (A : ℝ) (ω : TileOmega P H T) (n : ℕ) :
    siteRun T B E rec mass sgn A ω n = forget (locRun T B E rec mass sgn A n ω) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change forget (clearStop (stepTileExec T A ω (siteRun T B E rec mass sgn A ω n))) =
      forget (clearStop (stepTileExec T A ω (locRun T B E rec mass sgn A n ω)))
    rw [ih]
    exact (step_forget A ω _).symm

/-! ## Growth of the records -/

/-- Growth of the records which are indexed by sites, in terms of the two states only. -/
structure StepF (T : TileConfig P H s l) (st st' : TileExecState P H T) : Prop where
  W : ∀ i j, st'.recW i j = st.recW i j + if i ∈ st'.curSt.activeSet ∧ j ∈ st'.curSt.activeSet then
    torusSpatialWeight H.L i j * (tilePhysW T st' i j - tilePhysW T st i j) else 0
  U : ∀ i, st'.recU i = st.recU i + if i ∈ st'.curSt.activeSet then tileDiagU T st' i - tileDiagU T st i else 0
  Hs : ∀ i, st'.recH i = st.recH i + if i ∈ st'.curSt.activeSet then
    TrialUpdates.rowFourthSumH (tilePhysH T st') i - TrialUpdates.rowFourthSumH (tilePhysH T st) i else 0
  S : ∀ i, st'.recS i = st.recS i + if i ∈ st'.curSt.activeSet then
    TrialUpdates.weightedDefectS (tilePhysH T st') (tileDiagU T st') i -
      TrialUpdates.weightedDefectS (tilePhysH T st) (tileDiagU T st) i else 0
  PU : ∀ i j, st'.recPassUnw i j = st.recPassUnw i j + (st'.fullG i j - st.fullG i j)
  PW : ∀ i j, st'.recPassWtd i j = st.recPassWtd i j + if i ∈ st.curSt.activeSet ∨ j ∈ st.curSt.activeSet then
    torusSpatialWeight H.L i j * (st'.fullG i j - st.fullG i j) else 0

lemma stepF_adv (A : ℝ) (st pre : TileExecState P H T) (V : Finset (PortIdx T)) (f : Torus3D H.L → Torus3D H.L → Bool) :
    StepF T st (clearStop (advanceTileRecords T A st pre V f)) :=
  ⟨fun _ _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩

/-- A step which changes no field that the records read. -/
lemma stepF_same {st : TileExecState P H T} (i : ℕ) (r : List (Torus3D H.L)) (a a' : Bool)
    (rc : Finset (TileCoord H.L T.numSlots T.U_phys (H.m - s))) :
    StepF T st (clearStop { st with stepIdx := i, remSlots := r, spatialAlarm := a, stopped := a', readCoords := rc }) := by
  have h1 : tilePhysW T (clearStop { st with stepIdx := i, remSlots := r, spatialAlarm := a, stopped := a', readCoords := rc }) =
    tilePhysW T st := rfl
  have h2 : tileDiagU T (clearStop { st with stepIdx := i, remSlots := r, spatialAlarm := a, stopped := a', readCoords := rc }) =
    tileDiagU T st := rfl
  have h3 : tilePhysH T (clearStop { st with stepIdx := i, remSlots := r, spatialAlarm := a, stopped := a', readCoords := rc }) =
    tilePhysH T st := rfl
  refine ⟨fun i j => ?_, fun i => ?_, fun i => ?_, fun i => ?_, fun i j => ?_, fun i j => ?_⟩
  · rw [h1, sub_self, mul_zero, ite_self, add_zero]; rfl
  · rw [h2, sub_self, ite_self, add_zero]; rfl
  · rw [h3, sub_self, ite_self, add_zero]; rfl
  · rw [h2, h3, sub_self, ite_self, add_zero]; rfl
  · change st.recPassUnw i j = st.recPassUnw i j + (st.fullG i j - st.fullG i j)
    rw [sub_self, add_zero]
  · change st.recPassWtd i j = st.recPassWtd i j + if _ then _ * (st.fullG i j - st.fullG i j) else 0
    rw [sub_self, mul_zero, ite_self, add_zero]

/-- **Every step has this form.** -/
theorem step_f (A : ℝ) (ω : TileOmega P H T) (st : TileExecState P H T) :
    StepF T st (clearStop (stepTileExec T A ω st)) := by
  unfold stepTileExec
  by_cases hk : st.stepIdx < T.numSlots
  swap
  · rw [dite_eq_right hk]; exact stepF_same (st := st) _ _ st.spatialAlarm st.stopped _
  rw [dite_eq_left hk]
  by_cases h1 : st.stopped = true
  · rw [ite_eq_left h1]; exact stepF_same (st := st) _ _ st.spatialAlarm st.stopped _
  rw [ite_eq_right h1]
  dsimp only
  by_cases h2 : (omegaLehmer T ω ⟨st.stepIdx, hk⟩).val < st.remSlots.length
  swap
  · rw [dite_eq_right h2]; exact stepF_same (st := st) _ _ st.spatialAlarm st.stopped _
  rw [dite_eq_left h2]
  set x := st.remSlots[(omegaLehmer T ω ⟨st.stepIdx, hk⟩).val]'h2
  by_cases h3 : (st.curSt.site x).kind = .terminal
  · rw [ite_eq_left h3]; exact stepF_same (st := st) _ _ st.spatialAlarm st.stopped _
  rw [ite_eq_right h3]
  by_cases h4 : (st.curSt.site x).kind = .auxiliary ∨ T.allAux = true
  · rw [ite_eq_left h4]; exact stepF_adv A st _ _ _
  rw [ite_eq_right h4]
  by_cases h5 : T.isLate = true ∧ 1 ≤ s ∧ omegaNextFlip T ω x = true
  · rw [ite_eq_left h5]
    by_cases h6 : (bfsCascade T.B_cap T.R0 (st.curSt.activeSet \ st.curSt.pendingSet) st.savedSign
        (omegaFinalSign T st.savedSign ω) x).aborted = true
    · rw [ite_eq_left h6]; exact stepF_same (st := st) _ _ true true _
    · rw [ite_eq_right h6]; exact stepF_adv A st _ _ _
  · rw [ite_eq_right h5]; exact stepF_adv A st _ _ _

lemma locRun_f (A : ℝ) (ω : TileOmega P H T) (n : ℕ) :
    StepF T (locRun T B E rec mass sgn A n ω) (locRun T B E rec mass sgn A (n + 1) ω) := step_f A ω _

end

end Anderson3D.PrefixRule
