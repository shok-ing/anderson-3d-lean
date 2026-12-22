import Anderson3D.GapTransDec
import Anderson3D.GapAPassPre

/-!
# Transfer stored → exact, 14: from the stopped run to the run without numerical stops

`inBound_of_not_fail`: if the stopped run over `K = K_0 ∩ (active at entry)` ends without a spatial alarm
and the sample is outside the numerical failure event over `K`, the run never stops, and the run without
numerical stops satisfies the inner bounds at every prefix.
-/

namespace Anderson3D.GapTrans

open scoped BigOperators Matrix Matrix.Norms.L2Operator
open Anderson3D Anderson3D.StageState Anderson3D.OrdinaryTile Anderson3D.GapA.Exec Anderson3D.GapLoc
open AndersonTools

noncomputable section

variable {P : ScaleParams} {H : HorizonConfig P} {s l : ℕ} {T : TileConfig P H s l} {X δ A : ℝ}
  {B R : Finset (Torus3D H.L)} {e0 h0 e h : TileExecState P H T}

/-- The weighted passive record is the weighted change of the inverse, at pairs with an active site. -/
lemma pass_telW (E : Ent T X δ B R e0 h0) (ω : TileOmega P H T) {k : ℕ} (hk : k ≤ T.numSlots)
    (hal : (iterFree T A ω e0 k).spatialAlarm = false) (i j : Torus3D H.L)
    (ha : i ∈ (iterFree T A ω e0 k).curSt.activeSet ∨ j ∈ (iterFree T A ω e0 k).curSt.activeSet) :
    (iterFree T A ω e0 k).recPassWtd i j =
      ((torusSpatialWeight H.L i j : ℝ) : ℂ) * ((iterFree T A ω e0 k).fullG i j - e0.fullG i j) := by
  induction k with
  | zero =>
    have h1 : (iterFree T A ω e0 0).recPassWtd i j = 0 := E.ze.passW i j
    have h2 : (iterFree T A ω e0 0).fullG i j = e0.fullG i j := rfl
    rw [h1, h2, sub_self, mul_zero]
  | succ k ih =>
    have ha' := ha.imp (fun h => iter_act_sub ω e0 k h) fun h => iter_act_sub ω e0 k h
    have i1 := ih (by omega) (alarm_mono (A := A) ω (by rw [E.D.stE, E.D.alE]) (Nat.le_succ k) hal) ha'
    cases step_at (A := A) E.D ω hk hal with
    | quiet c rd rd' he hh => rw [he]; exact i1
    | edit V f pe ph Z dE dH he hh gE gH zE zH edE edH cE cH zA vA zC =>
      have h1 : (iterFree T A ω e0 (k + 1)).recPassWtd i j = (iterFree T A ω e0 k).recPassWtd i j +
          (if i ∈ (iterFree T A ω e0 k).curSt.activeSet ∨ j ∈ (iterFree T A ω e0 k).curSt.activeSet then
            ((torusSpatialWeight H.L i j : ℝ) : ℂ) *
              ((iterFree T A ω e0 (k + 1)).fullG i j - (iterFree T A ω e0 k).fullG i j) else 0) := by rw [he]; rfl
      rw [h1, ite_eq_left ha', i1]; ring

/-- Entering passive caps on `K`. -/
def CapK (A : ℝ) (K : Finset (Torus3D H.L)) (st : TileExecState P H T) : Prop :=
  ∀ i ∈ K, ∀ j ∈ K, ‖st.fullG i j‖ ≤ 3 / 2 * A ∧ torusSpatialWeight H.L i j * ‖st.fullG i j‖ ≤ 3 / 2 * A

lemma weight_nonneg (i j : Torus3D H.L) : 0 ≤ torusSpatialWeight H.L i j := by
  unfold torusSpatialWeight TrialConc.spatialWeight; positivity

section Link
variable {st0 : GlobalStageState H.L} {m : Torus3D H.L → ℝ} {σ : Torus3D H.L → Bool}
  {K : Finset (Torus3D H.L)}

/-- A raised alarm stays. -/
lemma alarm_monoK (ω : TileOmega P H T) {j k : ℕ} (hjk : j ≤ k)
    (h : (runTilePrefixK T K st0 m σ A k ω).spatialAlarm = false) :
    (runTilePrefixK T K st0 m σ A j ω).spatialAlarm = false := by
  induction hjk with
  | refl => exact h
  | @step k _ ih =>
    refine ih ?_
    by_contra hc
    rw [Bool.not_eq_false] at hc
    have hs := alarm_stoppedK T st0 m σ A ω k hc
    have h1 : (runTilePrefixK T K st0 m σ A (k + 1) ω).spatialAlarm = true := by
      change (stepTileExecK T K A ω (runTilePrefixK T K st0 m σ A k ω)).spatialAlarm = true
      rw [stepTileExecK_stopped_true T A ω _ hs]; exact hc
    rw [h1] at h; exact Bool.noConfusion h

/-- Bounds of the stopped run outside the failure event. -/
lemma bounds_of_not_fail {ω : TileOmega P H T} (hω : ω ∉ trialFailK T K st0 m σ A) {k : ℕ} (hk : k ≤ T.numSlots) :
    (∀ i ∈ T.Q_test, ∀ j ∈ T.Q_test, ‖(runTilePrefixK T K st0 m σ A k ω).recW i j‖ < 1 / 4 * T.t ^ Freedman.sPar) ∧
    (∀ i ∈ T.Q_test, ‖(runTilePrefixK T K st0 m σ A k ω).recU i‖ < 1 / 4 * T.t ^ Freedman.sPar) ∧
    (∀ i ∈ T.Q_test, |(runTilePrefixK T K st0 m σ A k ω).recH i| < 1 / 4 * T.Hscale * T.t ^ (Freedman.kPar / 4)) ∧
    (∀ i ∈ T.Q_test, (runTilePrefixK T K st0 m σ A k ω).recS i < T.t ^ (T.rExp - P.d_col / 2)) ∧
    ‖(runTilePrefixK T K st0 m σ A k ω).recJ‖ < 1 / 4 * T.t ^ (Freedman.aStarPar / 2) ∧
    ‖(runTilePrefixK T K st0 m σ A k ω).recL‖ < 1 / 4 * T.t ^ (Freedman.aStarPar / 2) ∧
    (∀ i ∈ K, ∀ j ∈ K, ‖(runTilePrefixK T K st0 m σ A k ω).recPassUnw i j‖ < 3 / 8 * A ∧
      ‖(runTilePrefixK T K st0 m σ A k ω).recPassWtd i j‖ < 3 / 8 * A) ∧
    ‖GapAL.recLN T (runTilePrefixK T K st0 m σ A k ω)‖ < 1 / 20 * T.t ^ (Freedman.aStarPar / 2) := by
  unfold trialFailK tileNumFailEventK at hω
  simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hω
  push Not at hω
  obtain ⟨⟨h1, h2, h3, h4, h5, h6, h7⟩, h8⟩ := hω
  exact ⟨fun i hi j hj => h1 i hi j hj k hk, fun i hi => h2 i hi k hk, fun i hi => h3 i hi k hk,
    fun i hi => h4 i hi k hk, h5 k hk, h6 k hk, fun i hi j hj => h7 i hi j hj k hk, h8 k hk⟩

/-- **The stopped run does not stop outside the alarm and the failure event.** -/
theorem unstopped_of_not_fail (E : Ent T X δ B R (initTileExecStateM T st0 m σ) h0) (hA : 0 < A)
    (hcap : CapK A K (initTileExecStateM T st0 m σ)) {ω : TileOmega P H T}
    (hal : (runTilePrefixK T K st0 m σ A T.numSlots ω).spatialAlarm = false)
    (hω : ω ∉ trialFailK T K st0 m σ A) {k : ℕ} (hk : k ≤ T.numSlots) :
    (runTilePrefixK T K st0 m σ A k ω).stopped = false := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hs := ih (by omega)
    have halk := alarm_monoK ω hk hal
    have hfree : iterFree T A ω (initTileExecStateM T st0 m σ) (k + 1) =
        clearStop (runTilePrefixK T K st0 m σ A (k + 1) ω) := runTileFreeM_eqK T st0 m σ A ω (k + 1) fun j hj =>
      runTilePrefixK_unstopped_of_le T st0 m σ A ω (Nat.lt_succ_iff.mp hj) hs
    have half : (iterFree T A ω (initTileExecStateM T st0 m σ) (k + 1)).spatialAlarm = false := by rw [hfree]; exact halk
    obtain ⟨b1, b2, b3, b4, b5, b6, b7, _⟩ := bounds_of_not_fail hω hk
    have hchk : checkStopThresholdsK T K A (runTilePrefixK T K st0 m σ A (k + 1) ω) = false := by
      unfold checkStopThresholdsK
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]
      refine ⟨⟨⟨⟨⟨⟨⟨halk, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
      · push Not; exact b1
      · push Not; exact b2
      · push Not; exact b3
      · push Not; exact b4
      · exact not_le.mpr b5
      · exact not_le.mpr b6
      · rintro ⟨i, hi, j, hj, hc⟩
        obtain ⟨c1, c2⟩ := hcap i hi j hj
        obtain ⟨p1, p2⟩ := b7 i hi j hj
        have t1 := pass_tel (A := A) E ω hk half i j
        have t2 := pass_telW (A := A) E ω hk half i j
        rw [hfree] at t1 t2
        rcases hc with hc | ⟨ha, hc⟩
        · have h1 : ‖(runTilePrefixK T K st0 m σ A (k + 1) ω).fullG i j‖ ≤ _ := t1 ▸ norm_add_le _ _
          have h2 : ‖(clearStop (runTilePrefixK T K st0 m σ A (k + 1) ω)).recPassUnw i j‖ < 3 / 8 * A := p1
          linarith
        · have h2 : ‖(clearStop (runTilePrefixK T K st0 m σ A (k + 1) ω)).recPassWtd i j‖ < 3 / 8 * A := p2
          have hw := weight_nonneg (H := H) i j
          rw [t2 ha, norm_mul, Complex.norm_real, Real.norm_of_nonneg hw] at h2
          have h3 : ‖(runTilePrefixK T K st0 m σ A (k + 1) ω).fullG i j‖ ≤
              ‖(clearStop (runTilePrefixK T K st0 m σ A (k + 1) ω)).fullG i j - (initTileExecStateM T st0 m σ).fullG i j‖ +
                ‖(initTileExecStateM T st0 m σ).fullG i j‖ := by
            have := norm_add_le ((clearStop (runTilePrefixK T K st0 m σ A (k + 1) ω)).fullG i j -
              (initTileExecStateM T st0 m σ).fullG i j) ((initTileExecStateM T st0 m σ).fullG i j)
            rwa [sub_add_cancel] at this
          have h4 := mul_le_mul_of_nonneg_left h3 hw
          rw [mul_add] at h4
          linarith
    have hdef : runTilePrefixK T K st0 m σ A (k + 1) ω = stepTileExecK T K A ω (runTilePrefixK T K st0 m σ A k ω) := rfl
    rcases stepTileExecK_pair T K A ω (runTilePrefixK T K st0 m σ A k ω) with ⟨_, _, _, h1, _⟩ | ⟨_, _, _, h1, _⟩ |
      ⟨_, _, _, h1, _, _⟩
    · rw [hdef, h1]; exact hs
    · rw [hdef, h1] at halk; exact Bool.noConfusion halk
    · rw [hdef, h1] at hchk ⊢; exact hchk

/-- **Inner bounds of the run without numerical stops.** -/
theorem inBound_of_not_fail (E : Ent T X δ B R (initTileExecStateM T st0 m σ) h0) (hA : 0 < A)
    (hcap : CapK A K (initTileExecStateM T st0 m σ)) {ω : TileOmega P H T}
    (hal : (runTilePrefixK T K st0 m σ A T.numSlots ω).spatialAlarm = false)
    (hω : ω ∉ trialFailK T K st0 m σ A) :
    (iterFree T A ω (initTileExecStateM T st0 m σ) T.numSlots).spatialAlarm = false ∧
      ∀ k ≤ T.numSlots, InBound T A K (iterFree T A ω (initTileExecStateM T st0 m σ) k) := by
  have key : ∀ k ≤ T.numSlots, runTilePrefixK T K st0 m σ A k ω = iterFree T A ω (initTileExecStateM T st0 m σ) k :=
    fun k hk => runTilePrefixK_eq_free T st0 m σ A ω (unstopped_of_not_fail E hA hcap hal hω hk)
  refine ⟨by rw [← key _ le_rfl]; exact hal, fun k hk => ?_⟩
  rw [← key k hk]
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8⟩ := bounds_of_not_fail hω hk
  exact ⟨fun i hi j hj => (b1 i hi j hj).le, fun i hi => (b2 i hi).le, fun i hi => (b3 i hi).le,
    fun i hi => (b4 i hi).le, b5.le, b6.le, fun i hi j hj => (b7 i hi j hj).1.le,
    fun i hi j hj => (b7 i hi j hj).2.le, b8.le⟩

/-- **(5) for the stopped run over `K_0 ∩ (active at entry)`.** -/
theorem reject_stopped (E : Ent T X δ B R (initTileExecStateM T st0 m σ) h0) (g : GapC T X A)
    (hcap : CapK A (passSet T st0) (initTileExecStateM T st0 m σ)) {ω : TileOmega P H T}
    (hB : BlkHyp T X A (initTileExecStateM T st0 m σ) ω)
    (hinv : ∀ k ≤ T.numSlots, (iterFree T A ω (initTileExecStateM T st0 m σ) k).spatialAlarm = false →
      IsUnit (tilePhysOp T (iterFree T A ω (initTileExecStateM T st0 m σ) k)).det)
    (hm : ¬ MidBound T A fun n => iterFree T A ω h0 n) :
    (runTilePrefixK T (passSet T st0) st0 m σ A T.numSlots ω).spatialAlarm = true ∨
      ω ∈ trialFailK T (passSet T st0) st0 m σ A := by
  by_contra hc
  push Not at hc
  obtain ⟨c1, c2⟩ := hc
  replace c1 := Bool.eq_false_iff.mpr c1
  have hA : 0 < A := by linarith [g.A1]
  obtain ⟨d1, d2⟩ := inBound_of_not_fail E hA hcap c1 c2
  rw [passSet_eq_init T st0 m σ] at d2
  exact hm (reject_free E g ω hB d1 d2 fun k hk => hinv k hk (al_le E d1 hk))

end Link

end

end Anderson3D.GapTrans
