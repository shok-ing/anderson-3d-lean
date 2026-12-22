import Anderson3D.TileStepMoments

/-!
# Anderson3D Ordinary Tile Scalar & Passive Channel Step Moments

Concrete proof of the 4 scalar & passive channels (`hW`, `hU`, `hH`, `hS`,
`hPass`) of `TileChannelStepBounds` directly from `TilePrestateCond` on `runTilePrefix` /
`stepTileExec` / `tileP`.

- **Section 1**: Execution invariants, exact Ward identity, operator/Gram norms,
  `H.L`-independent exponential-tail sums, and finite conditional expectation utilities.
- **Section 2**: Single-slot `γ`/`c` moments (`tile_single_slot_gamma_and_c_moments`) and
  late-reversal BFS cascade coefficient/product moments (`tile_cascade_error_moments`).
- **Section 3**: Filled row increments and Channels 1A/1B (`step_W_U_moments`).
- **Section 4**: Physical cubic return and Channel 2 (`step_H_moments`).
- **Section 5**: `w`-uniform weighted defect (`scalarCwS`) and Channel 3 (`step_S_moments`).
- **Section 6**: Passive `K_0 × K_0` far martingale + close-reversal omission (`step_passive_far_and_close_moments`).
- **Section 7**: Master export theorem (`tile_scalar_channels_of_prestate`).
-/

namespace Anderson3D.OrdinaryTile

open scoped BigOperators ENNReal NNReal Matrix ComplexOrder Matrix.Norms.L2Operator
open Filter MeasureTheory Set Topology
open Anderson3D
open Anderson3D.StageState
open AndersonTools

noncomputable section

/-!
================================================================================
## Section 1: Execution Invariants, Ward, Operator/Gram Bounds & Exp-Tail Sums
================================================================================
-/

section ExecutionInvariantsAndAnalyticBounds

variable {P : ScaleParams} {H : HorizonConfig P} {s l : ℕ}

/-! ### 1A. Elementary Torus Distance & Spatial-Weight Helpers -/

lemma torusLinfDist_symm (L : ℕ) [NeZero L] (a b : Torus3D L) :
    ResetGeom.torusLinfDist L a b = ResetGeom.torusLinfDist L b a := by
  simp only [StageState.torusLinfDist_reset_eq_sweep]
  exact SweepCommit.torusLinfDist_symm L a b

lemma torusLinfDist_triangle (L : ℕ) [NeZero L] (a b c : Torus3D L) :
    ResetGeom.torusLinfDist L a c ≤
      ResetGeom.torusLinfDist L a b + ResetGeom.torusLinfDist L b c := by
  simp only [StageState.torusLinfDist_reset_eq_sweep]
  exact SweepCommit.torusLinfDist_triangle a b c

lemma torusLinfDist_self (L : ℕ) [NeZero L] (a : Torus3D L) :
    ResetGeom.torusLinfDist L a a = 0 := by
  simp only [StageState.torusLinfDist_reset_eq_sweep]
  exact SweepCommit.torusLinfDist_self L a

lemma torusLinfDist_le_torusL1Dist (L : ℕ) [NeZero L] (a b : Torus3D L) :
    ResetGeom.torusLinfDist L a b ≤ ResetGeom.torusL1Dist L a b := by
  unfold ResetGeom.torusLinfDist ResetGeom.torusL1Dist; rw [Fin.sum_univ_three]; omega

lemma torusL1Dist_le_three_mul_torusLinfDist (L : ℕ) [NeZero L] (a b : Torus3D L) :
    ResetGeom.torusL1Dist L a b ≤ 3 * ResetGeom.torusLinfDist L a b := by
  unfold ResetGeom.torusLinfDist ResetGeom.torusL1Dist; rw [Fin.sum_univ_three]; omega

lemma torusL1Dist_le_three_L (L : ℕ) [NeZero L] (a b : Torus3D L) :
    ResetGeom.torusL1Dist L a b ≤ 3 * L := by
  unfold ResetGeom.torusL1Dist; rw [Fin.sum_univ_three]
  have h1 : ∀ u v : ZMod L, ResetGeom.zmodDist u v ≤ L := fun u v =>
    le_trans (min_le_left _ _) (ZMod.val_lt _).le
  have := h1 (a 0) (b 0); have := h1 (a 1) (b 1); have := h1 (a 2) (b 2); omega

lemma torusLinfDist_add_right (L : ℕ) [NeZero L] (x δ : Torus3D L) :
    ResetGeom.torusLinfDist L x (x + δ) = TrialUpdates.torusLinfNorm δ := by
  rw [torusLinfDist_symm, StageState.torusLinfDist_eq_linfNorm_sub]; simp

lemma torusSpatialWeight_ge1 (L : ℕ) [NeZero L] (a b : Torus3D L) :
    1 ≤ torusSpatialWeight L a b :=
  Real.one_le_rpow (by linarith [Nat.cast_nonneg (α := ℝ) (ResetGeom.torusLinfDist L a b)])
    Freedman.betaPar_pos.le

lemma torusSpatialWeight_pos (L : ℕ) [NeZero L] (a b : Torus3D L) :
    0 < torusSpatialWeight L a b :=
  lt_of_lt_of_le zero_lt_one (torusSpatialWeight_ge1 L a b)

lemma torusSpatialWeight_self (L : ℕ) [NeZero L] (a : Torus3D L) :
    torusSpatialWeight L a a = 1 :=
  TrialConc.spatialWeight_self (fun u => by exact_mod_cast torusLinfDist_self L u) a

lemma torusSpatialWeight_symm (L : ℕ) [NeZero L] (a b : Torus3D L) :
    torusSpatialWeight L a b = torusSpatialWeight L b a := by
  unfold torusSpatialWeight TrialConc.spatialWeight; dsimp only; rw [torusLinfDist_symm]

lemma torusSpatialWeight_submul (L : ℕ) [NeZero L] (a b c : Torus3D L) :
    torusSpatialWeight L a c ≤ torusSpatialWeight L a b * torusSpatialWeight L b c :=
  TrialConc.spatialWeight_submul Freedman.betaPar_pos.le (fun _ _ => Nat.cast_nonneg _)
    (fun u v w => by exact_mod_cast torusLinfDist_triangle L u v w) a b c

lemma torusSpatialWeight_two_step_le (L : ℕ) [NeZero L] (i x j : Torus3D L) :
    torusSpatialWeight L i j ≤
      2 ^ Freedman.betaPar * (torusSpatialWeight L i x + torusSpatialWeight L x j) := by
  have hβ : 0 ≤ Freedman.betaPar := Freedman.betaPar_pos.le
  have htri : (ResetGeom.torusLinfDist L i j : ℝ) ≤
      (ResetGeom.torusLinfDist L i x : ℝ) + (ResetGeom.torusLinfDist L x j : ℝ) := by
    exact_mod_cast torusLinfDist_triangle L i x j
  set a : ℝ := 1 + (ResetGeom.torusLinfDist L i x : ℝ)
  set b : ℝ := 1 + (ResetGeom.torusLinfDist L x j : ℝ)
  have hstep : 1 + (ResetGeom.torusLinfDist L i j : ℝ) ≤ 2 * max a b := by
    have := le_max_left a b; have := le_max_right a b; linarith
  have hm_nn : 0 ≤ max a b := le_trans (by positivity) (le_max_left a b)
  have hrpow_max : (max a b) ^ Freedman.betaPar ≤ torusSpatialWeight L i x + torusSpatialWeight L x j := by
    unfold torusSpatialWeight TrialConc.spatialWeight
    rcases le_total a b with hle | hle
    · rw [max_eq_right hle]; linarith [Real.rpow_nonneg (show 0 ≤ a by positivity) Freedman.betaPar]
    · rw [max_eq_left hle]; linarith [Real.rpow_nonneg (show 0 ≤ b by positivity) Freedman.betaPar]
  calc torusSpatialWeight L i j
      ≤ (2 * max a b) ^ Freedman.betaPar := Real.rpow_le_rpow (by positivity) hstep hβ
    _ = 2 ^ Freedman.betaPar * (max a b) ^ Freedman.betaPar := Real.mul_rpow (by norm_num) hm_nn
    _ ≤ 2 ^ Freedman.betaPar * (torusSpatialWeight L i x + torusSpatialWeight L x j) :=
        mul_le_mul_of_nonneg_left hrpow_max (Real.rpow_nonneg (by norm_num) _)

lemma torusSpatialWeight_three_step_le (L : ℕ) [NeZero L] (i z z' j : Torus3D L) :
    torusSpatialWeight L i j ≤
      3 ^ Freedman.betaPar * max (torusSpatialWeight L i z)
        (max (torusSpatialWeight L z z') (torusSpatialWeight L z' j)) :=
  TrialConc.spatialWeight_three_step_le Freedman.betaPar_pos.le (fun _ _ => Nat.cast_nonneg _)
    (fun u v w => by exact_mod_cast torusLinfDist_triangle L u v w) i z z' j

/-! ### 1B. Concrete `runTilePrefix` Structural Invariants & Close-Reversal Count -/

/-- Unified single-step structural invariants of `stepTileExec` (single branch split). -/
lemma stepTileExec_one_step_invariants (T : TileConfig P H s l) (A_pass : ℝ)
    (ω : TileOmega P H T) (st : TileExecState P H T)
    (hS_prev : st.stopped = false → ∀ i ∈ T.Q_test, st.recS i < T.t ^ (T.rExp - P.d_col / 2)) :
    let st' := stepTileExec T A_pass ω st
    (∀ y ∈ st'.remSlots, y ∈ st.remSlots) ∧
    st.marksSet ⊆ st'.marksSet ∧
    (∀ i, (st'.curSt.site i).kind = .coupled → (st.curSt.site i).kind = .coupled) ∧
    st'.curSt.activeSet ⊆ st.curSt.activeSet ∧
    st'.curSt.pendingSet ⊆ st.curSt.pendingSet ∧
    (st.spatialAlarm = checkSpatialAlarm T st.marksSet → st'.stopped = false →
      st'.spatialAlarm = checkSpatialAlarm T st'.marksSet) ∧
    (st'.stopped = false →
      (∀ i ∈ st'.curSt.activeSet,
        st'.recS i - st.recS i =
          TrialUpdates.weightedDefectS (tilePhysH T st') (tileDiagU T st') i -
            TrialUpdates.weightedDefectS (tilePhysH T st) (tileDiagU T st) i) ∧
      (∀ i ∈ T.Q_test, st'.recS i < T.t ^ (T.rExp - P.d_col / 2))) ∧
    (∀ (hk : st.stepIdx < T.numSlots) (_hrem : (omegaLehmer T ω ⟨st.stepIdx, hk⟩).val < st.remSlots.length),
      st.stopped = false → st'.remSlots = st.remSlots.eraseIdx (omegaLehmer T ω ⟨st.stepIdx, hk⟩).val) := by
  intro st'
  have hadv : ∀ (preNext : TileExecState P H T) (V_del : Finset (PortIdx T))
      (isFar : Torus3D H.L → Torus3D H.L → Bool),
      let r := advanceTileRecords T A_pass st preNext V_del isFar
      r.stopped = false →
        (∀ i ∈ r.curSt.activeSet,
          r.recS i - st.recS i =
            TrialUpdates.weightedDefectS (tilePhysH T r) (tileDiagU T r) i -
              TrialUpdates.weightedDefectS (tilePhysH T st) (tileDiagU T st) i) ∧
        (∀ i ∈ T.Q_test, r.recS i < T.t ^ (T.rExp - P.d_col / 2)) := by
    intro preNext V_del isFar r hr
    refine ⟨fun i hi => by
      have hi' : i ∈ preNext.curSt.activeSet := hi
      change st.recS i + (if i ∈ preNext.curSt.activeSet then
        TrialUpdates.weightedDefectS (tilePhysH T preNext) (tileDiagU T preNext) i -
          TrialUpdates.weightedDefectS (tilePhysH T st) (tileDiagU T st) i else 0) - st.recS i = _
      rw [ite_eq_left hi']; change _ = TrialUpdates.weightedDefectS (tilePhysH T preNext) (tileDiagU T preNext) i -
        TrialUpdates.weightedDefectS (tilePhysH T st) (tileDiagU T st) i; ring, fun i hi => ?_⟩
    have hchk : checkStopThresholds T A_pass _ = false := hr
    unfold checkStopThresholds at hchk
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not] at hchk
    have hS := hchk.1.1.1.2; push Not at hS; exact hS i hi
  dsimp only [st']; unfold stepTileExec
  by_cases hk : st.stepIdx < T.numSlots
  · simp only [hk, ↓reduceDIte]
    cases hstop : st.stopped
    · simp only [Bool.false_eq_true, ↓reduceIte]
      by_cases hrem : (omegaLehmer T ω ⟨st.stepIdx, hk⟩).val < st.remSlots.length
      · simp only [hrem, ↓reduceDIte]
        set x₀ := st.remSlots[(omegaLehmer T ω ⟨st.stepIdx, hk⟩).val]'hrem
        have her : ∀ y ∈ st.remSlots.eraseIdx (omegaLehmer T ω ⟨st.stepIdx, hk⟩).val, y ∈ st.remSlots :=
          fun y hy => (List.eraseIdx_sublist _ _).subset hy
        by_cases hterm : (st.curSt.site x₀).kind = .terminal
        · simp only [x₀, hterm, ↓reduceIte]
          refine ⟨her, Finset.Subset.refl _, fun _ h => h, Finset.Subset.refl _, Finset.Subset.refl _,
            fun ha _ => ha, fun _ => ⟨fun i _ => ?_, hS_prev hstop⟩, by simp⟩
          change st.recS i - st.recS i =
            TrialUpdates.weightedDefectS (tilePhysH T st) (tileDiagU T st) i -
              TrialUpdates.weightedDefectS (tilePhysH T st) (tileDiagU T st) i
          ring
        · simp only [x₀, hterm, ↓reduceIte]
          by_cases haux : (st.curSt.site x₀).kind = .auxiliary ∨ T.allAux = true
          · simp only [x₀, haux, ↓reduceIte, advanceTileRecords_remSlots, advanceTileRecords_marksSet,
              advanceTileRecords_spatialAlarm]
            have hkp : ∀ i,
                (if i = x₀ then (auxSlotUpdate P T.t (st.curSt.site x₀) (omegaAuxBit T ω ⟨st.stepIdx, hk⟩) (st.fullG x₀ x₀)).1
                  else st.curSt.site i).kind = (st.curSt.site i).kind ∧
                (if i = x₀ then (auxSlotUpdate P T.t (st.curSt.site x₀) (omegaAuxBit T ω ⟨st.stepIdx, hk⟩) (st.fullG x₀ x₀)).1
                  else st.curSt.site i).pending = (st.curSt.site i).pending := fun i => by
              by_cases hi : i = x₀ <;> simp [hi, auxSlotUpdate]
            exact ⟨her, Finset.Subset.refl _, fun i hi => by simpa [advanceTileRecords, x₀, (hkp i).1] using hi,
              fun i hi => by simpa [advanceTileRecords, GlobalStageState.activeSet, x₀, (hkp i).1] using hi,
              fun i hi => by simpa [advanceTileRecords, GlobalStageState.pendingSet, x₀, (hkp i).1, (hkp i).2] using hi,
              fun ha _ => ha, hadv _ _ _, by simp⟩
          · simp only [x₀, haux, ↓reduceIte]
            by_cases hrev : T.isLate = true ∧ 1 ≤ s ∧ omegaNextFlip T ω x₀ = true
            · simp only [x₀, hrev, and_self, ↓reduceIte]
              set cs := bfsCascade T.B_cap T.R0 (st.curSt.activeSet \ st.curSt.pendingSet) st.savedSign
                (omegaFinalSign T st.savedSign ω) x₀
              cases hab : cs.aborted
              · simp only [cs, x₀, Bool.false_eq_true, ↓reduceIte, advanceTileRecords_remSlots,
                  advanceTileRecords_marksSet, advanceTileRecords_spatialAlarm]
                refine ⟨her, Finset.subset_union_left, fun i hi => ?_, fun i hi => ?_, fun i hi => ?_,
                  by simp, hadv _ _ _, by simp⟩
                · simp only [advanceTileRecords] at hi
                  by_cases hiq : i ∈ cs.queried
                  · simp [cs, x₀, hiq] at hi
                  · simpa [cs, x₀, hiq] using hi
                · rw [GlobalStageState.activeSet, Finset.mem_filter] at hi ⊢
                  refine ⟨Finset.mem_univ _, ?_⟩
                  have hne := hi.2; dsimp only [advanceTileRecords] at hne
                  by_cases hiq : i ∈ cs.queried
                  · simp [cs, x₀, hiq] at hne
                  · simpa [cs, x₀, hiq] using hne
                · rw [GlobalStageState.pendingSet, Finset.mem_filter] at hi ⊢
                  refine ⟨Finset.mem_univ _, ?_⟩
                  have hne := hi.2; dsimp only [advanceTileRecords] at hne
                  by_cases hiq : i ∈ cs.queried
                  · simp [cs, x₀, hiq] at hne
                  · simpa [cs, x₀, hiq] using hne
              · simp only [cs, x₀, ↓reduceIte]
                exact ⟨her, Finset.Subset.refl _, fun _ h => h, Finset.Subset.refl _, Finset.Subset.refl _,
                  fun _ h => Bool.noConfusion h, fun h => Bool.noConfusion h, by simp⟩
            · simp only [x₀, hrev, ↓reduceIte, advanceTileRecords_remSlots, advanceTileRecords_marksSet,
                advanceTileRecords_spatialAlarm]
              have hkp : ∀ i,
                  (if i = x₀ then (coupledSlotUpdate P H s (st.curSt.site x₀) (st.savedSign x₀) (omegaNextFlip T ω x₀)).1
                    else st.curSt.site i).kind = (st.curSt.site i).kind ∧
                  (if i = x₀ then (coupledSlotUpdate P H s (st.curSt.site x₀) (st.savedSign x₀) (omegaNextFlip T ω x₀)).1
                    else st.curSt.site i).pending = (st.curSt.site i).pending := fun i => by
                by_cases hi : i = x₀ <;> simp [hi, coupledSlotUpdate]
              exact ⟨her, Finset.Subset.refl _, fun i hi => by simpa [advanceTileRecords, x₀, (hkp i).1] using hi,
                fun i hi => by simpa [advanceTileRecords, GlobalStageState.activeSet, x₀, (hkp i).1] using hi,
                fun i hi => by simpa [advanceTileRecords, GlobalStageState.pendingSet, x₀, (hkp i).1, (hkp i).2] using hi,
                fun ha _ => ha, hadv _ _ _, by simp⟩
      · simp only [hrem, ↓reduceDIte]
        refine ⟨fun _ h => h, Finset.Subset.refl _, fun _ h => h, Finset.Subset.refl _, Finset.Subset.refl _,
          fun ha _ => ha, fun _ => ⟨fun i _ => ?_, hS_prev hstop⟩, by simp⟩
        change st.recS i - st.recS i =
          TrialUpdates.weightedDefectS (tilePhysH T st) (tileDiagU T st) i -
            TrialUpdates.weightedDefectS (tilePhysH T st) (tileDiagU T st) i
        ring
    · simp only [↓reduceIte]
      exact ⟨fun _ h => h, Finset.Subset.refl _, fun _ h => h, Finset.Subset.refl _, Finset.Subset.refl _,
        fun _ h => Bool.noConfusion h, fun h => Bool.noConfusion h, fun _ _ h => Bool.noConfusion h⟩
  · simp only [hk, ↓reduceDIte]
    refine ⟨fun _ h => h, Finset.Subset.refl _, fun _ h => h, Finset.Subset.refl _, Finset.Subset.refl _,
      fun ha _ => ha, fun hs => ⟨fun i _ => ?_, hS_prev hs⟩, by simp⟩
    change st.recS i - st.recS i =
      TrialUpdates.weightedDefectS (tilePhysH T st) (tileDiagU T st) i -
        TrialUpdates.weightedDefectS (tilePhysH T st) (tileDiagU T st) i
    ring

/-- Exact structural invariants preserved at EVERY prefix `k` of `runTilePrefix`. -/
theorem runTilePrefix_structural_invariants (T : TileConfig P H s l)
    (st0 : GlobalStageState H.L) (initSign : Torus3D H.L → Bool) (A_pass : ℝ)
    (k : ℕ) (ω : TileOmega P H T) :
    let st := runTilePrefix T st0 initSign A_pass k ω
    let stInit := initTileExecState T st0 initSign
    (∀ x ∈ st.remSlots, x ∈ T.slotList) ∧
    (∀ i, (st.curSt.site i).kind = .coupled → (stInit.curSt.site i).kind = .coupled) ∧
    st.curSt.activeSet ⊆ stInit.curSt.activeSet ∧
    st.curSt.pendingSet ⊆ stInit.curSt.pendingSet ∧
    (st.stopped = false →
      st.spatialAlarm = checkSpatialAlarm T st.marksSet ∧
      (∀ i ∈ st.curSt.activeSet,
        TrialUpdates.weightedDefectS (tilePhysH T st) (tileDiagU T st) i =
          TrialUpdates.weightedDefectS (tilePhysH T stInit) (tileDiagU T stInit) i + st.recS i) ∧
      (∀ i ∈ T.Q_test, st.recS i < T.t ^ (T.rExp - P.d_col / 2))) := by
  induction k with
  | zero =>
    refine ⟨fun _ h => h, fun _ h => h, Finset.Subset.refl _, Finset.Subset.refl _, fun _ =>
      ⟨by simp [runTilePrefix, initTileExecState, checkSpatialAlarm],
       fun _ _ => by simp [runTilePrefix, initTileExecState],
       fun _ _ => by simp [runTilePrefix, initTileExecState]; exact Real.rpow_pos_of_pos T.t_pos _⟩⟩
  | succ k ih =>
    rcases ih with ⟨hrem, hcoup, hact, hpend, hunstop⟩
    have hstep := stepTileExec_one_step_invariants T A_pass ω (runTilePrefix T st0 initSign A_pass k ω)
      (fun hs => (hunstop hs).2.2)
    refine ⟨fun x hx => hrem x (hstep.1 x hx),
      fun i hi => hcoup i (hstep.2.2.1 i hi),
      Finset.Subset.trans hstep.2.2.2.1 hact,
      Finset.Subset.trans hstep.2.2.2.2.1 hpend, fun hns => ?_⟩
    have hprev := stepTileExec_stopped_false_of_succ T A_pass ω _ hns
    obtain ⟨halarm, htele, hScap⟩ := hunstop hprev
    obtain ⟨hdiff, hScap'⟩ := hstep.2.2.2.2.2.2.1 hns
    refine ⟨hstep.2.2.2.2.2.1 halarm hns, fun i hi => ?_, hScap'⟩
    have hi_prev := hstep.2.2.2.1 hi
    have hd := hdiff i hi
    change (runTilePrefix T st0 initSign A_pass (k + 1) ω).recS i -
        (runTilePrefix T st0 initSign A_pass k ω).recS i =
      TrialUpdates.weightedDefectS (tilePhysH T (runTilePrefix T st0 initSign A_pass (k + 1) ω))
          (tileDiagU T (runTilePrefix T st0 initSign A_pass (k + 1) ω)) i -
        TrialUpdates.weightedDefectS (tilePhysH T (runTilePrefix T st0 initSign A_pass k ω))
          (tileDiagU T (runTilePrefix T st0 initSign A_pass k ω)) i at hd
    linarith [htele i hi_prev, hd]

/-- Unconditional pending-guard separation invariant along `runTilePrefix`:
every coupled site `x ∈ st.remSlots` stays at `L∞`-distance `> 10 * T.B_cap * T.R0` from
every `p ∈ st.curSt.pendingSet`. -/
theorem runTilePrefix_coupled_guard_sep (T : TileConfig P H s l)
    (st0 : GlobalStageState H.L) (initSign : Torus3D H.L → Bool) (A_pass : ℝ)
    (k : ℕ) (ω : TileOmega P H T) :
    let st := runTilePrefix T st0 initSign A_pass k ω
    ∀ x ∈ st.remSlots, (st.curSt.site x).kind = .coupled →
      ∀ p ∈ st.curSt.pendingSet, 10 * T.B_cap * T.R0 < ResetGeom.torusLinfDist H.L x p := by
  intro st x hx_rem hx_coup p hp_pend
  obtain ⟨hrem_sub, hcoup_mono, _, hpend_sub, _⟩ :=
    runTilePrefix_structural_invariants T st0 initSign A_pass k ω
  have hx_tile : x ∈ T.Q_tile := List.mem_toFinset.mpr (hrem_sub x hx_rem)
  have hx_coup0 : ((initTileExecState T st0 initSign).curSt.site x).kind = .coupled := hcoup_mono x hx_coup
  have hp_pend0 : p ∈ (initTileExecState T st0 initSign).curSt.pendingSet := hpend_sub hp_pend
  have hp_st0 : p ∈ st0.pendingSet := by
    rw [GlobalStageState.pendingSet, Finset.mem_filter] at hp_pend0 ⊢
    refine ⟨Finset.mem_univ _, ?_⟩
    rcases hp_pend0 with ⟨_, hp1, hp2⟩
    simp only [initTileExecState, preconvertState] at hp1 hp2
    by_cases hpc : p ∈ T.preconvSet st0
    · simp only [hpc, ↓reduceIte] at hp1 hp2
      cases hk0 : (st0.site p).kind <;> simp_all [preconvertSite]
    · simp only [hpc, ↓reduceIte] at hp1 hp2; exact ⟨hp1, hp2⟩
  have hx_not_pre : x ∉ T.preconvSet st0 := by
    intro hmem
    simp only [initTileExecState, preconvertState, hmem, ↓reduceIte, preconvertSite] at hx_coup0
    cases hk0 : (st0.site x).kind <;> simp [hk0] at hx_coup0
  have hx_act0 : x ∈ st0.activeSet := by
    simp only [initTileExecState, preconvertState, hx_not_pre, ↓reduceIte] at hx_coup0
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hx_coup0]; decide⟩
  by_contra hle; push Not at hle
  apply hx_not_pre; unfold TileConfig.preconvSet
  cases hall : T.allAux
  · simp only [Bool.false_eq_true, ↓reduceIte, Finset.mem_inter, Finset.mem_union]
    exact ⟨hx_tile, Or.inr (Finset.mem_filter.mpr ⟨hx_act0, p, hp_st0, hle⟩)⟩
  · exact Finset.mem_inter.mpr ⟨hx_tile, hx_act0⟩

/-- Predicate identifying a non-aborted late-reversal cascade step at index `r` whose root `x`
is close to `(i, j)` (`isFar i j = false`). -/
def isCloseCascadeStep (T : TileConfig P H s l)
    (st0 : GlobalStageState H.L) (initSign : Torus3D H.L → Bool) (A_pass : ℝ)
    (ω : TileOmega P H T) (i j : Torus3D H.L) (r : ℕ) : Prop :=
  let st := runTilePrefix T st0 initSign A_pass r ω
  ∃ (hk : st.stepIdx < T.numSlots) (hrem : (omegaLehmer T ω ⟨st.stepIdx, hk⟩).val < st.remSlots.length),
    let x := st.remSlots[(omegaLehmer T ω ⟨st.stepIdx, hk⟩).val]'hrem
    st.stopped = false ∧ (st.curSt.site x).kind ≠ .terminal ∧
    ¬((st.curSt.site x).kind = .auxiliary ∨ T.allAux = true) ∧
    T.isLate = true ∧ 1 ≤ s ∧ omegaNextFlip T ω x = true ∧
    (bfsCascade T.B_cap T.R0 (st.curSt.activeSet \ st.curSt.pendingSet) st.savedSign
      (omegaFinalSign T st.savedSign ω) x).aborted = false ∧
    (10 * ResetGeom.torusLinfDist H.L i x ≤ T.Ralarm ∨
      10 * ResetGeom.torusLinfDist H.L j x ≤ T.Ralarm)

/-- **Deterministic Close-Reversal Count Bound**:
for ANY pair `(i, j)` and ANY `k ≤ T.numSlots`, there are at most `2 * (T.B_cap + 1)` unstopped
non-aborted late-reversal cascade steps `r < k` whose root `x` lies within `R_alarm / 10` of
`i` or `j`. -/
theorem runTilePrefix_close_reversal_count_le (T : TileConfig P H s l)
    (st0 : GlobalStageState H.L) (initSign : Torus3D H.L → Bool) (A_pass : ℝ)
    (k : ℕ) (ω : TileOmega P H T) (i j : Torus3D H.L)
    (hPre_alarm : ∀ r < T.numSlots, (runTilePrefix T st0 initSign A_pass r ω).stopped = false →
      (runTilePrefix T st0 initSign A_pass r ω).spatialAlarm = false) :
    letI := Classical.decPred (isCloseCascadeStep T st0 initSign A_pass ω i j)
    ((Finset.range k).filter (isCloseCascadeStep T st0 initSign A_pass ω i j)).card ≤
      2 * (T.B_cap + 1) := by
  classical
  have hmarks_mono : ∀ k₁ k₂, k₁ ≤ k₂ →
      (runTilePrefix T st0 initSign A_pass k₁ ω).marksSet ⊆
        (runTilePrefix T st0 initSign A_pass k₂ ω).marksSet := fun k₁ k₂ hle => by
    induction hle with
    | refl => exact Finset.Subset.refl _
    | step _ ih =>
      exact Finset.Subset.trans ih (stepTileExec_one_step_invariants T A_pass ω _
        (fun hs => ((runTilePrefix_structural_invariants T st0 initSign A_pass _ ω).2.2.2.2 hs).2.2)).2.1
  have hrem_mono : ∀ k₁ k₂, k₁ ≤ k₂ → ∀ y ∈ (runTilePrefix T st0 initSign A_pass k₂ ω).remSlots,
      y ∈ (runTilePrefix T st0 initSign A_pass k₁ ω).remSlots := fun k₁ k₂ hle => by
    induction hle with
    | refl => exact fun _ h => h
    | step _ ih =>
      exact fun y hy => ih y ((stepTileExec_one_step_invariants T A_pass ω _
        (fun hs => ((runTilePrefix_structural_invariants T st0 initSign A_pass _ ω).2.2.2.2 hs).2.2)).1 y hy)
  have hsingle : ∀ a : Torus3D H.L,
      ((Finset.range k).filter fun r =>
        let st := runTilePrefix T st0 initSign A_pass r ω
        ∃ (hk : st.stepIdx < T.numSlots) (hrem : (omegaLehmer T ω ⟨st.stepIdx, hk⟩).val < st.remSlots.length),
          let x := st.remSlots[(omegaLehmer T ω ⟨st.stepIdx, hk⟩).val]'hrem
          st.stopped = false ∧ (st.curSt.site x).kind ≠ .terminal ∧
          ¬((st.curSt.site x).kind = .auxiliary ∨ T.allAux = true) ∧
          T.isLate = true ∧ 1 ≤ s ∧ omegaNextFlip T ω x = true ∧
          (bfsCascade T.B_cap T.R0 (st.curSt.activeSet \ st.curSt.pendingSet) st.savedSign
            (omegaFinalSign T st.savedSign ω) x).aborted = false ∧
          10 * ResetGeom.torusLinfDist H.L a x ≤ T.Ralarm).card ≤ T.B_cap + 1 := by
    intro a
    set S := (Finset.range k).filter fun r =>
      let st := runTilePrefix T st0 initSign A_pass r ω
      ∃ (hk : st.stepIdx < T.numSlots) (hrem : (omegaLehmer T ω ⟨st.stepIdx, hk⟩).val < st.remSlots.length),
        let x := st.remSlots[(omegaLehmer T ω ⟨st.stepIdx, hk⟩).val]'hrem
        st.stopped = false ∧ (st.curSt.site x).kind ≠ .terminal ∧
        ¬((st.curSt.site x).kind = .auxiliary ∨ T.allAux = true) ∧
        T.isLate = true ∧ 1 ≤ s ∧ omegaNextFlip T ω x = true ∧
        (bfsCascade T.B_cap T.R0 (st.curSt.activeSet \ st.curSt.pendingSet) st.savedSign
          (omegaFinalSign T st.savedSign ω) x).aborted = false ∧
        10 * ResetGeom.torusLinfDist H.L a x ≤ T.Ralarm
    by_cases hne : S.Nonempty
    · obtain ⟨r_max, hr_max_mem, hr_max_ge⟩ := Finset.exists_max_image S id hne
      set S_prev := S.erase r_max
      rw [(Finset.card_erase_add_one hr_max_mem).symm]; refine Nat.add_le_add_right ?_ 1
      obtain ⟨hk_m, hrem_m, hstop_m, _, _, _, _, _, _, _⟩ := (Finset.mem_filter.mp hr_max_mem).2
      set st_m := runTilePrefix T st0 initSign A_pass r_max ω
      have hr_m_lt : r_max < T.numSlots := by have := runTilePrefix_stepIdx T st0 initSign A_pass r_max ω; omega
      have halarm_m : st_m.spatialAlarm = false := hPre_alarm r_max hr_m_lt hstop_m
      have hroot_of : ∀ r ∈ S, ∃ x : Torus3D H.L,
          x ∈ (runTilePrefix T st0 initSign A_pass r ω).remSlots ∧
          x ∉ (runTilePrefix T st0 initSign A_pass (r + 1) ω).remSlots ∧
          x ∈ (runTilePrefix T st0 initSign A_pass (r + 1) ω).marksSet ∧
          10 * ResetGeom.torusLinfDist H.L a x ≤ T.Ralarm ∧ x ∈ T.Q_test := fun r hr => by
        obtain ⟨hk_r, hrem_r, hstop_r, hnt_r, hnaux_r, hlate_r, hs_r, hnf_r, hab_r, hdist_r⟩ := (Finset.mem_filter.mp hr).2
        set st_r := runTilePrefix T st0 initSign A_pass r ω
        set x_r := st_r.remSlots[(omegaLehmer T ω ⟨st_r.stepIdx, hk_r⟩).val]'hrem_r
        have hx_not_next : x_r ∉ (runTilePrefix T st0 initSign A_pass (r + 1) ω).remSlots := by
          have her := (stepTileExec_one_step_invariants T A_pass ω st_r
            (fun hs => ((runTilePrefix_structural_invariants T st0 initSign A_pass r ω).2.2.2.2 hs).2.2)).2.2.2.2.2.2.2 hk_r hrem_r hstop_r
          change x_r ∉ (stepTileExec T A_pass ω st_r).remSlots; rw [her]
          intro hmem; rcases List.getElem_of_mem hmem with ⟨u, hu, hget⟩
          rw [List.getElem_eraseIdx] at hget
          have hnd := (runTilePrefix_remSlots_invariants T st0 initSign A_pass r ω).2
          by_cases hlt : u < (omegaLehmer T ω ⟨st_r.stepIdx, hk_r⟩).val
          · simp only [dite_eq_left hlt] at hget; have := (List.Nodup.getElem_inj_iff hnd).mp hget; omega
          · simp only [dite_eq_right hlt] at hget; have := (List.Nodup.getElem_inj_iff hnd).mp hget; omega
        have hx_in_cs : x_r ∈ (bfsCascade T.B_cap T.R0 (st_r.curSt.activeSet \ st_r.curSt.pendingSet)
            st_r.savedSign (omegaFinalSign T st_r.savedSign ω) x_r).marked := by
          let stepW := bfsCascadeWave T.B_cap T.R0 (st_r.curSt.activeSet \ st_r.curSt.pendingSet)
            st_r.savedSign (omegaFinalSign T st_r.savedSign ω)
          let seq : ℕ → CascadeState H.L :=
            Nat.rec { marked := {x_r}, frontier := {x_r}, queried := {x_r}, aborted := false } (fun _ prev => stepW prev)
          have hbase : ∀ n, x_r ∈ (seq n).marked := fun n => by
            induction n with
            | zero => simp [seq]
            | succ n ihn => change x_r ∈ (stepW (seq n)).marked; unfold stepW bfsCascadeWave; dsimp only; split_ifs <;> simp [ihn]
          exact hbase (T.B_cap + 1)
        have hx_marks : x_r ∈ (runTilePrefix T st0 initSign A_pass (r + 1) ω).marksSet := by
          change x_r ∈ (stepTileExec T A_pass ω st_r).marksSet
          unfold stepTileExec
          simp only [hk_r, ↓reduceDIte, hstop_r, Bool.false_eq_true, ↓reduceIte]
          rw [dite_eq_left hrem_r]
          have h1 : (st_r.curSt.site (st_r.remSlots[(omegaLehmer T ω ⟨st_r.stepIdx, hk_r⟩).val]'hrem_r)).kind ≠ .terminal := hnt_r
          have h2 : ¬((st_r.curSt.site (st_r.remSlots[(omegaLehmer T ω ⟨st_r.stepIdx, hk_r⟩).val]'hrem_r)).kind = .auxiliary ∨ T.allAux = true) := hnaux_r
          have h3 : T.isLate = true ∧ 1 ≤ s ∧ omegaNextFlip T ω (st_r.remSlots[(omegaLehmer T ω ⟨st_r.stepIdx, hk_r⟩).val]'hrem_r) = true := ⟨hlate_r, hs_r, hnf_r⟩
          have h4 : (bfsCascade T.B_cap T.R0 (st_r.curSt.activeSet \ st_r.curSt.pendingSet) st_r.savedSign
              (omegaFinalSign T st_r.savedSign ω) (st_r.remSlots[(omegaLehmer T ω ⟨st_r.stepIdx, hk_r⟩).val]'hrem_r)).aborted = false := hab_r
          rw [ite_eq_right h1, ite_eq_right h2, ite_eq_left h3, ite_eq_right (by simp [h4]), advanceTileRecords_marksSet]
          exact Finset.mem_union_right _ hx_in_cs
        exact ⟨x_r, List.getElem_mem hrem_r, hx_not_next, hx_marks, hdist_r,
          T.hslots_sub_test (List.mem_toFinset.mpr
            ((runTilePrefix_structural_invariants T st0 initSign A_pass r ω).1 x_r (List.getElem_mem hrem_r)))⟩
      obtain ⟨c, _, _, _, hc_dist, hc_Qtest⟩ := hroot_of r_max hr_max_mem
      choose rootFun hrootSpec using fun r (hr : r ∈ S_prev) => hroot_of r (Finset.mem_of_mem_erase hr)
      have hinj : Set.InjOn (fun r : {r // r ∈ S_prev} => rootFun r.1 r.2) Set.univ := by
        intro r₁ _ r₂ _ heq; by_contra hne_r
        have heq' : rootFun r₁.1 r₁.2 = rootFun r₂.1 r₂.2 := heq
        rcases lt_or_gt_of_ne (fun h => hne_r (Subtype.ext h)) with hlt | hgt
        · have h1 := (hrootSpec r₁.1 r₁.2).2.1; rw [heq'] at h1
          exact h1 (hrem_mono (r₁.1 + 1) r₂.1 hlt _ (hrootSpec r₂.1 r₂.2).1)
        · have h1 := (hrootSpec r₂.1 r₂.2).2.1; rw [← heq'] at h1
          exact h1 (hrem_mono (r₂.1 + 1) r₁.1 hgt _ (hrootSpec r₁.1 r₁.2).1)
      have hmaps : (Finset.univ.image fun r : {r // r ∈ S_prev} => rootFun r.1 r.2) ⊆
          st_m.marksSet.filter (fun z => ResetGeom.torusLinfDist H.L c z ≤ T.Ralarm) := by
        intro z hz; rcases Finset.mem_image.mp hz with ⟨⟨r, hr⟩, _, rfl⟩
        have hr_lt : r < r_max := lt_of_le_of_ne (hr_max_ge r (Finset.mem_of_mem_erase hr)) (Finset.mem_erase.mp hr).1
        have hspec := hrootSpec r hr
        have htri := torusLinfDist_triangle H.L c a (rootFun r hr)
        have hsym := torusLinfDist_symm H.L a c
        exact Finset.mem_filter.mpr ⟨hmarks_mono (r + 1) r_max hr_lt hspec.2.2.1,
          by dsimp only; have h1 := hspec.2.2.2.1; have h2 := hc_dist; omega⟩
      have hcard_ball : (st_m.marksSet.filter fun z => ResetGeom.torusLinfDist H.L c z ≤ T.Ralarm).card ≤ T.B_cap := by
        have hchk : checkSpatialAlarm T st_m.marksSet = false :=
          ((runTilePrefix_structural_invariants T st0 initSign A_pass r_max ω).2.2.2.2 hstop_m).1.symm.trans halarm_m
        unfold checkSpatialAlarm at hchk; simp only [decide_eq_false_iff_not] at hchk; push Not at hchk
        exact hchk c hc_Qtest
      calc S_prev.card = (Finset.univ.image fun r : {r // r ∈ S_prev} => rootFun r.1 r.2).card := by
            rw [Finset.card_image_of_injOn (fun a _ b _ h => hinj (Set.mem_univ a) (Set.mem_univ b) h),
              Finset.card_univ, Fintype.card_coe]
        _ ≤ (st_m.marksSet.filter fun z => ResetGeom.torusLinfDist H.L c z ≤ T.Ralarm).card := Finset.card_le_card hmaps
        _ ≤ T.B_cap := hcard_ball
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne]; simp
  have hsub : (Finset.range k).filter (isCloseCascadeStep T st0 initSign A_pass ω i j) ⊆
      ((Finset.range k).filter fun r =>
        let st := runTilePrefix T st0 initSign A_pass r ω
        ∃ (hk : st.stepIdx < T.numSlots) (hrem : (omegaLehmer T ω ⟨st.stepIdx, hk⟩).val < st.remSlots.length),
          let x := st.remSlots[(omegaLehmer T ω ⟨st.stepIdx, hk⟩).val]'hrem
          st.stopped = false ∧ (st.curSt.site x).kind ≠ .terminal ∧
          ¬((st.curSt.site x).kind = .auxiliary ∨ T.allAux = true) ∧
          T.isLate = true ∧ 1 ≤ s ∧ omegaNextFlip T ω x = true ∧
          (bfsCascade T.B_cap T.R0 (st.curSt.activeSet \ st.curSt.pendingSet) st.savedSign
            (omegaFinalSign T st.savedSign ω) x).aborted = false ∧
          10 * ResetGeom.torusLinfDist H.L i x ≤ T.Ralarm) ∪
      ((Finset.range k).filter fun r =>
        let st := runTilePrefix T st0 initSign A_pass r ω
        ∃ (hk : st.stepIdx < T.numSlots) (hrem : (omegaLehmer T ω ⟨st.stepIdx, hk⟩).val < st.remSlots.length),
          let x := st.remSlots[(omegaLehmer T ω ⟨st.stepIdx, hk⟩).val]'hrem
          st.stopped = false ∧ (st.curSt.site x).kind ≠ .terminal ∧
          ¬((st.curSt.site x).kind = .auxiliary ∨ T.allAux = true) ∧
          T.isLate = true ∧ 1 ≤ s ∧ omegaNextFlip T ω x = true ∧
          (bfsCascade T.B_cap T.R0 (st.curSt.activeSet \ st.curSt.pendingSet) st.savedSign
            (omegaFinalSign T st.savedSign ω) x).aborted = false ∧
          10 * ResetGeom.torusLinfDist H.L j x ≤ T.Ralarm) := by
    intro r hr
    rcases Finset.mem_filter.mp hr with ⟨hr_k, hk, hrem, h1, h2, h3, h4, h5, h6, h7, h8 | h8⟩
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hr_k, hk, hrem, h1, h2, h3, h4, h5, h6, h7, h8⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hr_k, hk, hrem, h1, h2, h3, h4, h5, h6, h7, h8⟩)
  calc ((Finset.range k).filter (isCloseCascadeStep T st0 initSign A_pass ω i j)).card
      ≤ _ := Finset.card_le_card hsub
    _ ≤ _ + _ := Finset.card_union_le _ _
    _ ≤ (T.B_cap + 1) + (T.B_cap + 1) := Nat.add_le_add (hsingle i) (hsingle j)
    _ = 2 * (T.B_cap + 1) := by ring

/-! ### 1C. Exact Ward Identity, Operator Norm & Weighted Gram Norm (8) -/

private lemma diag_ofReal_isHermitian {ι : Type*} [Fintype ι] [DecidableEq ι] (a : ι → ℝ) :
    (Matrix.diagonal fun x : ι => (a x : ℂ)).IsHermitian := by
  change (Matrix.diagonal fun x : ι => (a x : ℂ))ᴴ = _
  ext u v; simp only [Matrix.conjTranspose_apply, Matrix.diagonal_apply]
  by_cases huv : u = v <;> simp [huv, Ne.symm]

/-- Exact entrywise Ward identity on `st.curSt.activeSet` derived directly from `TilePrestateCond`. -/
theorem tilePrestate_ward_entry_eq {A_pass C_pre : ℝ} {T : TileConfig P H s l} {st : TileExecState P H T}
    (hpre : TilePrestateCond P H T A_pass C_pre st) (i j : Torus3D H.L) :
    ((st.fullG i j).im : ℂ) =
      ∑ x ∈ st.curSt.activeSet,
        ((st.portMass x * T.t * (st.curSt.site x).rExact.im : ℝ) : ℂ) * st.fullG i x * star (st.fullG j x) ∧
    (st.fullG i i).im =
      ∑ x ∈ st.curSt.activeSet, (st.portMass x * T.t * (st.curSt.site x).rExact.im) * ‖st.fullG i x‖ ^ 2 := by
  let H₀ : Matrix (Torus3D H.L) (Torus3D H.L) ℂ :=
    -Operator.torusAdj3D H.L + Matrix.diagonal (fun x => ((st.curSt.site x).a : ℂ))
  let d : Torus3D H.L → ℂ := fun x =>
    if x ∈ st.curSt.activeSet then ((st.portMass x * T.t : ℝ) : ℂ) * (st.curSt.site x).rExact else 0
  have hH₀_herm : H₀.IsHermitian :=
    (Operator.torusAdj3D_isHermitian H.L).neg.add (diag_ofReal_isHermitian fun x => (st.curSt.site x).a)
  have hop : tilePhysOp T st = H₀ - (st.curSt.E : ℂ) • 1 - Matrix.diagonal d := by
    ext u v
    simp only [tilePhysOp, H₀, d, tilePhysDiag, Matrix.sub_apply, Matrix.add_apply, Matrix.neg_apply,
      Matrix.diagonal_apply, Matrix.smul_apply, smul_eq_mul]
    by_cases huv : u = v
    · subst huv; simp only [ite_true]
      cases hk : (st.curSt.site u).kind <;>
        simp [GlobalStageState.activeSet, hk] <;> ring
    · simp [huv]
  have hHG' : (H₀ - (st.curSt.E : ℂ) • 1 - Matrix.diagonal d) * st.fullG = 1 := hop ▸ hpre.hHG
  have hGH' : st.fullG * (H₀ - (st.curSt.E : ℂ) • 1 - Matrix.diagonal d) = 1 := by
    rw [← Matrix.inv_eq_right_inv hHG']
    exact Matrix.nonsing_inv_mul _ (Matrix.isUnit_det_of_right_inverse hHG')
  have hcross : ((st.fullG i j).im : ℂ) =
      ∑ x ∈ st.curSt.activeSet,
        ((st.portMass x * T.t * (st.curSt.site x).rExact.im : ℝ) : ℂ) * st.fullG i x * star (st.fullG j x) := by
    rw [(TrialUpdates.ward_complex_symm_entry_eq hH₀_herm st.curSt.E hpre.hGsym hHG' hGH' i j).2,
      ← Finset.sum_subset (Finset.subset_univ st.curSt.activeSet)]
    · exact Finset.sum_congr rfl fun x hx => by simp [d, hx]
    · intro x _ hx; simp [d, hx]
  refine ⟨hcross, ?_⟩
  have h1 := congrArg Complex.re (TrialUpdates.ward_complex_symm_entry_eq hH₀_herm st.curSt.E hpre.hGsym hHG' hGH' i i).2
  have hre : (∑ x : Torus3D H.L, ((d x).im : ℂ) * st.fullG i x * star (st.fullG i x)).re =
      ∑ x ∈ st.curSt.activeSet, (st.portMass x * T.t * (st.curSt.site x).rExact.im) * ‖st.fullG i x‖ ^ 2 := by
    rw [← Finset.sum_subset (Finset.subset_univ st.curSt.activeSet) (fun x _ hx => by simp [d, hx]), Complex.re_sum]
    refine Finset.sum_congr rfl fun x hx => ?_
    simp only [d, hx, ↓reduceIte, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
    rw [mul_assoc, Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]
  rwa [Complex.ofReal_re, hre] at h1

/-- Pointwise bound on `‖st.fullG i j‖` for active `i, j ∈ st.curSt.activeSet` (`w`-independent). -/
lemma tilePrestate_active_G_decay {A_pass C_pre : ℝ} {T : TileConfig P H s l} {st : TileExecState P H T}
    (hpre : TilePrestateCond P H T A_pass C_pre st) {i j : Torus3D H.L}
    (hi : i ∈ st.curSt.activeSet) (hj : j ∈ st.curSt.activeSet) :
    torusSpatialWeight H.L i j * ‖st.fullG i j‖ ≤ (C_pre + P.C_r) / P.c_A := by
  have hcA := P.hcA_pos
  have hprod_A : P.c_A ≤ ‖st.sqrtA i‖ * ‖st.sqrtA j‖ := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, show ‖st.sqrtA i‖ ^ 2 = ‖tileSiteA T st i‖ by rw [← hpre.hsqA i hi, norm_mul, sq],
      show ‖st.sqrtA j‖ ^ 2 = ‖tileSiteA T st j‖ by rw [← hpre.hsqA j hj, norm_mul, sq], sq]
    exact mul_le_mul (hpre.hA_bounds i hi).1 (hpre.hA_bounds j hj).1 hcA.le (by positivity)
  have hW_bd : torusSpatialWeight H.L i j * ‖st.sqrtA i * st.fullG i j * st.sqrtA j‖ ≤ C_pre + P.C_r := by
    rw [show st.sqrtA i * st.fullG i j * st.sqrtA j =
      tilePhysW T st i j + if i = j ∧ decide ((st.curSt.site i).kind = .coupled) = true then (st.curSt.site i).rExact else 0 by
      unfold tilePhysW TrialUpdates.physW; ring]
    have h2 : torusSpatialWeight H.L i j *
        ‖if i = j ∧ decide ((st.curSt.site i).kind = .coupled) = true then (st.curSt.site i).rExact else 0‖ ≤ P.C_r := by
      split_ifs with hc
      · rw [hc.1, torusSpatialWeight_self, one_mul]; exact (hpre.hr_bounds j hj).2
      · rw [norm_zero, mul_zero]; exact le_trans P.hcr_pos.le P.hcr_le
    linarith [mul_le_mul_of_nonneg_left
      (norm_add_le (tilePhysW T st i j)
        (if i = j ∧ decide ((st.curSt.site i).kind = .coupled) = true then (st.curSt.site i).rExact else 0))
      (torusSpatialWeight_pos H.L i j).le,
      hpre.hW_decay i hi j hj]
  rw [le_div_iff₀ hcA]
  calc torusSpatialWeight H.L i j * ‖st.fullG i j‖ * P.c_A
      ≤ torusSpatialWeight H.L i j * (‖st.sqrtA i‖ * ‖st.sqrtA j‖ * ‖st.fullG i j‖) := by
        have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hprod_A (norm_nonneg (st.fullG i j)))
          (torusSpatialWeight_pos H.L i j).le
        linarith
    _ = torusSpatialWeight H.L i j * ‖st.sqrtA i * st.fullG i j * st.sqrtA j‖ := by
        rw [norm_mul, norm_mul]; ring
    _ ≤ C_pre + P.C_r := hW_bd

/-- `w`-independent column-`ℓ²`, operator-norm, and weighted Gram (8) constants depending ONLY on
`(C_pre, c_r, C_r, c_A, C_A)`. -/
def physColConst (C_pre c_r C_r c_A C_A : ℝ) : ℝ :=
  Real.sqrt (4 * C_A ^ 2 * (C_pre + C_r) / (3 * c_r * c_A) + C_pre ^ 2)

def physOpConst (C_pre c_r C_r C_A : ℝ) : ℝ :=
  4 * C_A / (3 * c_r) + C_r + C_pre

def physGramConst (C_pre c_r C_r c_A C_A : ℝ) : ℝ :=
  let C_col := physColConst C_pre c_r C_r c_A C_A
  let C_T := 4 * Real.sqrt C_r / (3 * c_r)
  let C_H := C_A ^ 2 * (C_pre + C_pre ^ 4)
  let C_W := (C_pre + C_r) / c_A
  let C_Agram := Real.sqrt (C_W ^ 2 * ((C_A * C_col ^ 2) * 27 * (C_A * C_pre ^ 2) + C_H ^ 2))
  (C_T + Real.sqrt C_Agram) * Real.sqrt (4 * C_A / (3 * c_r)) + C_pre * C_r

lemma physColConst_pos {C_pre c_r C_r c_A C_A : ℝ}
    (hC : 1 ≤ C_pre) (hcr : 0 < c_r) (hCr : c_r ≤ C_r) (hcA : 0 < c_A) (hCA : c_A ≤ C_A) :
    0 < physColConst C_pre c_r C_r c_A C_A := by
  have hC0 : 0 < C_pre := by linarith
  have hCr0 : 0 < C_r := by linarith
  have hCA0 : 0 < C_A := by linarith
  unfold physColConst; exact Real.sqrt_pos.mpr (by positivity)

lemma physOpConst_pos {C_pre c_r C_r C_A : ℝ}
    (hC : 1 ≤ C_pre) (hcr : 0 < c_r) (hCr : c_r ≤ C_r) (hcA : 0 < C_A) :
    0 < physOpConst C_pre c_r C_r C_A := by
  have hC0 : 0 < C_pre := by linarith
  have hCr0 : 0 < C_r := by linarith
  unfold physOpConst; positivity

lemma physGramConst_pos {C_pre c_r C_r c_A C_A : ℝ}
    (hC : 1 ≤ C_pre) (hcr : 0 < c_r) (hCr : c_r ≤ C_r) (hcA : 0 < c_A) (hCA : c_A ≤ C_A) :
    0 < physGramConst C_pre c_r C_r c_A C_A := by
  have hC0 : 0 < C_pre := by linarith
  have hCr0 : 0 < C_r := by linarith
  have hCA0 : 0 < C_A := by linarith
  unfold physGramConst; dsimp only; positivity

/-- **Master `w`-Independent Physical `h` Analytic Bounds**:
directly from `TilePrestateCond` (using ONLY `3/4 < P.q`), proves symmetry, pointwise,
row/column `ℓ²`, operator norm `‖h‖ ≤ C_op / √t`, and weighted Gram (8) `‖diag(h_i) h‖ ≤ C_8 t^{(δ/2+η)/2}`. -/
theorem tilePrestate_physH_analytic_bounds {A_pass C_pre : ℝ} {T : TileConfig P H s l} {st : TileExecState P H T}
    (hpre : TilePrestateCond P H T A_pass C_pre st) :
    let h := tilePhysH T st
    let C_col := physColConst C_pre P.c_r P.C_r P.c_A P.C_A
    let C_op := physOpConst C_pre P.c_r P.C_r P.C_A
    let C_8 := physGramConst C_pre P.c_r P.C_r P.c_A P.C_A
    hᵀ = h ∧
    (∀ i j, ‖h i j‖ ≤ C_pre * Real.sqrt T.t) ∧
    (∀ i, ∑ j : Torus3D H.L, ‖h i j‖ ^ 2 ≤ C_col ^ 2) ∧
    Traces.OpNormLe h (C_op / Real.sqrt T.t) ∧
    (∀ i, Traces.OpNormLe (Matrix.diagonal (fun j => h i j) * h)
      (C_8 * T.t ^ ((Freedman.deltaPar / 2 + Freedman.etaPar) / 2))) := by
  intro h C_col C_op C_8
  have ht0 := T.t_pos; have ht1 := T.t_le_one
  have hC0 : 0 < C_pre := lt_of_lt_of_le zero_lt_one hpre.hC_ge1
  have hcr := P.hcr_pos; have hcA := P.hcA_pos
  have hCr : 0 < P.C_r := lt_of_lt_of_le hcr P.hcr_le
  have hCA : 0 < P.C_A := lt_of_lt_of_le hcA P.hcA_le
  have hq34 : (3 / 4 : ℝ) < P.q := P.hq_lo
  -- 1. Symmetry & pointwise
  have hsym : hᵀ = h := by
    ext i j; simp only [Matrix.transpose_apply, h, tilePhysH, tilePhysW, TrialUpdates.physW]
    by_cases hij : j ∈ st.curSt.activeSet ∧ i ∈ st.curSt.activeSet
    · have hji : i ∈ st.curSt.activeSet ∧ j ∈ st.curSt.activeSet := ⟨hij.2, hij.1⟩
      rw [ite_eq_left hij, ite_eq_left hji, show st.fullG j i = st.fullG i j from congrFun (congrFun hpre.hGsym i) j]
      by_cases heq : i = j
      · subst heq; rfl
      · simp only [heq, Ne.symm heq, false_and, ↓reduceIte, sub_zero]; ring
    · have hji : ¬(i ∈ st.curSt.activeSet ∧ j ∈ st.curSt.activeSet) := fun ⟨a, b⟩ => hij ⟨b, a⟩
      simp [hij, hji]
  have hpt : ∀ i j, ‖h i j‖ ≤ C_pre * Real.sqrt T.t := fun i j => by
    dsimp only [h, tilePhysH]; split_ifs with hij
    · rw [norm_mul, Complex.norm_of_nonneg (Real.sqrt_nonneg _)]
      have hW1 : ‖tilePhysW T st i j‖ ≤ C_pre :=
        le_trans (by simpa using mul_le_mul_of_nonneg_right (torusSpatialWeight_ge1 H.L i j) (norm_nonneg _))
          (hpre.hW_decay i hij.1 j hij.2)
      nlinarith [Real.sqrt_nonneg T.t]
    · rw [norm_zero]; positivity
  -- 2. Row/column ℓ² via Ward
  have hrow_l2 : ∀ i, ∑ j : Torus3D H.L, ‖h i j‖ ^ 2 ≤ C_col ^ 2 := fun i => by
    rw [show C_col ^ 2 = 4 * P.C_A ^ 2 * (C_pre + P.C_r) / (3 * P.c_r * P.c_A) + C_pre ^ 2 from Real.sq_sqrt (by positivity)]
    by_cases hi : i ∈ st.curSt.activeSet
    · have hGii_im : (st.fullG i i).im ≤ (C_pre + P.C_r) / P.c_A := by
        have h1 := tilePrestate_active_G_decay hpre hi hi
        rw [torusSpatialWeight_self, one_mul] at h1
        exact le_trans (le_abs_self _) (le_trans (Complex.abs_im_le_norm _) h1)
      have hoff : ∑ j ∈ st.curSt.activeSet.erase i, ‖h i j‖ ^ 2 ≤
          4 * P.C_A ^ 2 * (C_pre + P.C_r) / (3 * P.c_r * P.c_A) := by
        have hterm : ∀ j ∈ st.curSt.activeSet.erase i,
            ‖h i j‖ ^ 2 ≤ (4 * P.C_A ^ 2 / (3 * P.c_r)) *
              ((st.portMass j * T.t * (st.curSt.site j).rExact.im) * ‖st.fullG i j‖ ^ 2) := fun j hj => by
          have hjA := Finset.mem_of_mem_erase hj; have hji : i ≠ j := Ne.symm (Finset.mem_erase.mp hj).1
          have hnorm : ‖h i j‖ ^ 2 = T.t * ‖tileSiteA T st i‖ * ‖tileSiteA T st j‖ * ‖st.fullG i j‖ ^ 2 := by
            simp only [h, tilePhysH, hi, hjA, and_self, ↓reduceIte, tilePhysW, TrialUpdates.physW,
              hji, false_and, sub_zero, norm_mul, Complex.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt ht0.le]
            rw [← show ‖st.sqrtA i‖ ^ 2 = ‖tileSiteA T st i‖ by rw [← hpre.hsqA i hi, norm_mul, sq],
              ← show ‖st.sqrtA j‖ ^ 2 = ‖tileSiteA T st j‖ by rw [← hpre.hsqA j hjA, norm_mul, sq]]; ring
          rw [hnorm]
          have h1 : ‖tileSiteA T st i‖ * ‖tileSiteA T st j‖ ≤ P.C_A ^ 2 := by
            rw [sq]; exact mul_le_mul (hpre.hA_bounds i hi).2 (hpre.hA_bounds j hjA).2 (norm_nonneg _) hCA.le
          have hpm_j : (3 / 4 : ℝ) ≤ st.portMass j := le_trans hq34.le (hpre.hpm_act j hjA).1
          have h2 : (3 / 4 : ℝ) * P.c_r ≤ st.portMass j * (st.curSt.site j).rExact.im :=
            mul_le_mul hpm_j (hpre.hr_bounds j hjA).1 hcr.le (by linarith)
          have h3 : (1 : ℝ) ≤ (4 / (3 * P.c_r)) * (st.portMass j * (st.curSt.site j).rExact.im) := by
            have := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 4 / (3 * P.c_r) by positivity)
            exact le_trans (by field_simp [hcr.ne']; rfl) this
          calc T.t * ‖tileSiteA T st i‖ * ‖tileSiteA T st j‖ * ‖st.fullG i j‖ ^ 2
              = (‖tileSiteA T st i‖ * ‖tileSiteA T st j‖) * (T.t * ‖st.fullG i j‖ ^ 2) := by ring
            _ ≤ P.C_A ^ 2 * (T.t * ‖st.fullG i j‖ ^ 2) := mul_le_mul_of_nonneg_right h1 (by positivity)
            _ ≤ ((4 / (3 * P.c_r)) * (st.portMass j * (st.curSt.site j).rExact.im)) * (P.C_A ^ 2 * (T.t * ‖st.fullG i j‖ ^ 2)) :=
                le_mul_of_one_le_left (by positivity) h3
            _ = _ := by ring
        calc ∑ j ∈ st.curSt.activeSet.erase i, ‖h i j‖ ^ 2
            ≤ (4 * P.C_A ^ 2 / (3 * P.c_r)) * ∑ j ∈ st.curSt.activeSet.erase i,
                (st.portMass j * T.t * (st.curSt.site j).rExact.im) * ‖st.fullG i j‖ ^ 2 := by
              rw [Finset.mul_sum]; exact Finset.sum_le_sum hterm
          _ ≤ (4 * P.C_A ^ 2 / (3 * P.c_r)) * (st.fullG i i).im := by
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              rw [(tilePrestate_ward_entry_eq hpre i i).2]
              exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset i _) fun x hx _ =>
                mul_nonneg (mul_nonneg (mul_nonneg (le_trans P.hq0.le (hpre.hpm_act x hx).1) ht0.le)
                  (le_trans hcr.le (hpre.hr_bounds x hx).1)) (sq_nonneg _)
          _ ≤ (4 * P.C_A ^ 2 / (3 * P.c_r)) * ((C_pre + P.C_r) / P.c_A) :=
              mul_le_mul_of_nonneg_left hGii_im (by positivity)
          _ = 4 * P.C_A ^ 2 * (C_pre + P.C_r) / (3 * P.c_r * P.c_A) := by ring
      have hsum_act : ∑ j : Torus3D H.L, ‖h i j‖ ^ 2 = ‖h i i‖ ^ 2 + ∑ j ∈ st.curSt.activeSet.erase i, ‖h i j‖ ^ 2 := by
        rw [← Finset.sum_subset (Finset.subset_univ st.curSt.activeSet) (fun j _ hj => by simp [h, tilePhysH, hj])]
        exact (Finset.add_sum_erase st.curSt.activeSet (fun j => ‖h i j‖ ^ 2) hi).symm
      have hdiag : ‖h i i‖ ^ 2 ≤ C_pre ^ 2 := by
        have h1 := pow_le_pow_left₀ (norm_nonneg _) (hpt i i) 2
        rw [mul_pow, Real.sq_sqrt ht0.le] at h1; nlinarith [sq_nonneg C_pre]
      rw [hsum_act]; linarith
    · rw [Finset.sum_eq_zero fun j _ => by simp [h, tilePhysH, hi]]; positivity
  -- 3. Active resolvent operator norm `‖G_{AA}‖ ≤ 4 / (3 c_r t)`
  let G_AA : Matrix (Torus3D H.L) (Torus3D H.L) ℂ :=
    fun a b => if a ∈ st.curSt.activeSet ∧ b ∈ st.curSt.activeSet then st.fullG a b else 0
  have hG_AA_op : Traces.OpNormLe G_AA (4 / (3 * P.c_r * T.t)) := by
    refine ⟨by positivity, fun u => ?_⟩
    let uA : Torus3D H.L → ℂ := fun b => if b ∈ st.curSt.activeSet then u b else 0
    let v : Torus3D H.L → ℂ := st.fullG *ᵥ uA
    have hmul_eq : G_AA *ᵥ u = fun a => if a ∈ st.curSt.activeSet then v a else 0 := by
      funext a; simp only [Matrix.mulVec, dotProduct, G_AA, v, uA]
      by_cases ha : a ∈ st.curSt.activeSet
      · simp only [ha, true_and, ↓reduceIte]
        exact Finset.sum_congr rfl fun b _ => by by_cases hb : b ∈ st.curSt.activeSet <;> simp [hb]
      · simp [ha]
    have hHv : tilePhysOp T st *ᵥ v = uA := by dsimp only [v]; rw [Matrix.mulVec_mulVec, hpre.hHG, Matrix.one_mulVec]
    let H₀ : Matrix (Torus3D H.L) (Torus3D H.L) ℂ :=
      -Operator.torusAdj3D H.L + Matrix.diagonal (fun x => ((st.curSt.site x).a : ℂ)) - (st.curSt.E : ℂ) • 1
    have hH₀_herm : H₀.IsHermitian := by
      have hE : ((st.curSt.E : ℂ) • (1 : Matrix (Torus3D H.L) (Torus3D H.L) ℂ)).IsHermitian := by
        change ((st.curSt.E : ℂ) • (1 : Matrix (Torus3D H.L) (Torus3D H.L) ℂ))ᴴ = _
        rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_one, Complex.star_def, Complex.conj_ofReal]
      exact ((Operator.torusAdj3D_isHermitian H.L).neg.add (diag_ofReal_isHermitian _)).sub hE
    let d : Torus3D H.L → ℂ := fun x =>
      if x ∈ st.curSt.activeSet then ((st.portMass x * T.t : ℝ) : ℂ) * (st.curSt.site x).rExact else 0
    have hop_eq : tilePhysOp T st = H₀ - Matrix.diagonal d := by
      ext a b
      simp only [tilePhysOp, H₀, d, tilePhysDiag, Matrix.sub_apply, Matrix.add_apply, Matrix.neg_apply,
        Matrix.diagonal_apply, Matrix.smul_apply, smul_eq_mul]
      by_cases hab : a = b
      · subst hab; simp only [ite_true]
        cases hk : (st.curSt.site a).kind <;> simp [GlobalStageState.activeSet, hk] <;> ring
      · simp [hab]
    have hH₀_im : (Traces.cInner v (H₀ *ᵥ v)).im = 0 := by
      apply Complex.conj_eq_iff_im.mp
      unfold Traces.cInner; simp only [Matrix.mulVec, dotProduct, map_sum, map_mul,
        Complex.star_def, RingHomCompTriple.comp_apply, RingHom.id_apply, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      have hba : (starRingEnd ℂ) (H₀ b a) = H₀ a b := by
        simpa [Matrix.conjTranspose_apply, Complex.star_def] using congrFun (congrFun hH₀_herm.eq a) b
      rw [hba]; ring
    have him_eq : -(Traces.cInner v uA).im =
        ∑ a ∈ st.curSt.activeSet, (st.portMass a * T.t * (st.curSt.site a).rExact.im) * ‖v a‖ ^ 2 := by
      have h1 : Traces.cInner v uA = Traces.cInner v (H₀ *ᵥ v) - Traces.cInner v (Matrix.diagonal d *ᵥ v) := by
        rw [← hHv, hop_eq, Matrix.sub_mulVec]; unfold Traces.cInner
        simp_rw [Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
      rw [h1, Complex.sub_im, hH₀_im, zero_sub, neg_neg]
      unfold Traces.cInner
      rw [Complex.im_sum, ← Finset.sum_subset (Finset.subset_univ st.curSt.activeSet) (fun a _ ha => by simp [Matrix.mulVec_diagonal, d, ha])]
      refine Finset.sum_congr rfl fun a ha => ?_
      simp only [Matrix.mulVec_diagonal, d, ha, ↓reduceIte]
      have hvv : star (v a) * (((st.portMass a * T.t : ℝ) : ℂ) * (st.curSt.site a).rExact * v a) =
          ((st.portMass a * T.t : ℝ) : ℂ) * (st.curSt.site a).rExact * ((‖v a‖ ^ 2 : ℝ) : ℂ) := by
        have h2 : star (v a) * v a = ((‖v a‖ ^ 2 : ℝ) : ℂ) := by rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
        linear_combination ((st.portMass a * T.t : ℝ) : ℂ) * (st.curSt.site a).rExact * h2
      rw [hvv]; simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_mul, add_zero]; ring
    have hlb : (3 * P.c_r * T.t / 4) * Traces.vecNormSq (G_AA *ᵥ u) ≤ -(Traces.cInner v uA).im := by
      rw [him_eq, hmul_eq]; unfold Traces.vecNormSq
      rw [← Finset.sum_subset (Finset.subset_univ st.curSt.activeSet) (fun a _ ha => by simp [ha]), Finset.mul_sum]
      refine Finset.sum_le_sum fun a ha => by
        simp only [ha, ↓reduceIte]
        refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
        have hpm_a : (3 / 4 : ℝ) ≤ st.portMass a := le_trans hq34.le (hpre.hpm_act a ha).1
        have := mul_le_mul_of_nonneg_right
          (mul_le_mul hpm_a (hpre.hr_bounds a ha).1 hcr.le (by linarith)) ht0.le
        linarith
    have hub : -(Traces.cInner v uA).im ≤ Traces.vecNorm (G_AA *ᵥ u) * Traces.vecNorm u := by
      have hvu_eq : Traces.cInner v uA = Traces.cInner (G_AA *ᵥ u) uA := by
        unfold Traces.cInner; refine Finset.sum_congr rfl fun a _ => ?_
        rw [hmul_eq]; dsimp only [uA]; by_cases ha : a ∈ st.curSt.activeSet <;> simp [ha]
      have huA_le : Traces.vecNorm uA ≤ Traces.vecNorm u :=
        Real.sqrt_le_sqrt (Finset.sum_le_sum fun a _ => by dsimp only [uA]; split_ifs <;> simp)
      calc -(Traces.cInner v uA).im ≤ |-(Traces.cInner v uA).im| := le_abs_self _
        _ = |(Traces.cInner (G_AA *ᵥ u) uA).im| := by rw [abs_neg, hvu_eq]
        _ ≤ ‖Traces.cInner (G_AA *ᵥ u) uA‖ := Complex.abs_im_le_norm _
        _ ≤ Traces.vecNorm (G_AA *ᵥ u) * Traces.vecNorm uA := Traces.norm_cInner_le _ _
        _ ≤ Traces.vecNorm (G_AA *ᵥ u) * Traces.vecNorm u :=
            mul_le_mul_of_nonneg_left huA_le (Traces.vecNorm_nonneg _)
    by_cases hv0 : Traces.vecNorm (G_AA *ᵥ u) = 0
    · rw [hv0]; exact mul_nonneg (by positivity) (Traces.vecNorm_nonneg u)
    · have hv_pos : 0 < Traces.vecNorm (G_AA *ᵥ u) := lt_of_le_of_ne (Traces.vecNorm_nonneg _) (Ne.symm hv0)
      have hmul_le : (3 * P.c_r * T.t / 4) * (Traces.vecNorm (G_AA *ᵥ u) * Traces.vecNorm (G_AA *ᵥ u)) ≤
          Traces.vecNorm (G_AA *ᵥ u) * Traces.vecNorm u := by rw [← sq, Traces.vecNorm_sq]; exact le_trans hlb hub
      have hcancel : (3 * P.c_r * T.t / 4) * Traces.vecNorm (G_AA *ᵥ u) ≤ Traces.vecNorm u :=
        le_of_mul_le_mul_right (by linarith) hv_pos
      exact ((le_div_iff₀' (show 0 < 3 * P.c_r * T.t / 4 by positivity)).mpr hcancel).trans_eq (by ring)
  -- Deduce `OpNormLe h (C_op / √t)`
  let D_sqA : Matrix (Torus3D H.L) (Torus3D H.L) ℂ :=
    Matrix.diagonal fun a => if a ∈ st.curSt.activeSet then st.sqrtA a else 0
  let D_r : Matrix (Torus3D H.L) (Torus3D H.L) ℂ :=
    Matrix.diagonal fun a => if a ∈ st.curSt.activeSet ∧ decide ((st.curSt.site a).kind = .coupled) = true then
      (Real.sqrt T.t : ℂ) * (st.curSt.site a).rExact else 0
  have hh_decomp : h = ((Real.sqrt T.t : ℂ) • (D_sqA * G_AA * D_sqA)) - D_r := by
    ext a b
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    rw [show (D_sqA * G_AA * D_sqA) a b =
        (if a ∈ st.curSt.activeSet then st.sqrtA a else 0) * G_AA a b *
          (if b ∈ st.curSt.activeSet then st.sqrtA b else 0) by
      dsimp only [D_sqA]; rw [Matrix.mul_diagonal, Matrix.diagonal_mul]]
    dsimp only [h, tilePhysH, tilePhysW, TrialUpdates.physW, D_r, G_AA]
    rw [Matrix.diagonal_apply]
    by_cases ha : a ∈ st.curSt.activeSet <;> by_cases hb : b ∈ st.curSt.activeSet
    · simp only [ha, hb, and_self, ↓reduceIte]
      by_cases heq : a = b
      · subst heq; simp only [↓reduceIte, true_and]; split_ifs <;> ring
      · simp [heq]
    · have hne : a ≠ b := fun he => hb (he ▸ ha)
      simp [ha, hb, hne]
    · have hne : a ≠ b := fun he => ha (he.symm ▸ hb)
      simp [ha, hb, hne]
    · by_cases heq : a = b <;> simp [ha, hb, heq]
  have hD_sqA_op : Traces.OpNormLe D_sqA (Real.sqrt P.C_A) :=
    Traces.opNormLe_diagonal _ (Real.sqrt_nonneg _) fun a => by
      split_ifs with ha
      · rw [← Real.sqrt_sq (norm_nonneg _), show ‖st.sqrtA a‖ ^ 2 = ‖tileSiteA T st a‖ by rw [← hpre.hsqA a ha, norm_mul, sq]]
        exact Real.sqrt_le_sqrt (hpre.hA_bounds a ha).2
      · simp [Real.sqrt_nonneg]
  have hD_r_op : Traces.OpNormLe D_r (P.C_r * Real.sqrt T.t) :=
    Traces.opNormLe_diagonal _ (by positivity) fun a => by
      split_ifs with ha
      · rw [norm_mul, Complex.norm_of_nonneg (Real.sqrt_nonneg _), mul_comm]
        exact mul_le_mul_of_nonneg_right (hpre.hr_bounds a ha.1).2 (Real.sqrt_nonneg _)
      · rw [norm_zero]; positivity
  have hh_op : Traces.OpNormLe h (C_op / Real.sqrt T.t) := by
    rw [hh_decomp]
    have hmain_op : Traces.OpNormLe ((Real.sqrt T.t : ℂ) • (D_sqA * G_AA * D_sqA))
        ((4 * P.C_A / (3 * P.c_r)) / Real.sqrt T.t) := by
      refine Traces.opNormLe_mono (Traces.opNormLe_smul (Real.sqrt T.t : ℂ)
        (Traces.opNormLe_mul (Traces.opNormLe_mul hD_sqA_op hG_AA_op) hD_sqA_op)) (le_of_eq ?_)
      rw [Complex.norm_of_nonneg (Real.sqrt_nonneg _)]
      have hrt_ne : Real.sqrt T.t ≠ 0 := (Real.sqrt_pos.mpr ht0).ne'
      calc Real.sqrt T.t * (Real.sqrt P.C_A * (4 / (3 * P.c_r * T.t)) * Real.sqrt P.C_A)
          = (Real.sqrt P.C_A * Real.sqrt P.C_A) * (4 * Real.sqrt T.t / (3 * P.c_r * (Real.sqrt T.t * Real.sqrt T.t))) := by
              rw [Real.mul_self_sqrt ht0.le]; ring
        _ = 4 * P.C_A / (3 * P.c_r) / Real.sqrt T.t := by
              rw [Real.mul_self_sqrt hCA.le]; field_simp [hrt_ne, hcr.ne']
    refine Traces.opNormLe_mono (Traces.opNormLe_sub hmain_op hD_r_op) ?_
    have h1 : P.C_r * Real.sqrt T.t ≤ P.C_r / Real.sqrt T.t := by
      rw [le_div_iff₀ (Real.sqrt_pos.mpr ht0), mul_assoc, Real.mul_self_sqrt ht0.le]; nlinarith
    have h2 : (4 * P.C_A / (3 * P.c_r)) / Real.sqrt T.t + P.C_r / Real.sqrt T.t ≤ C_op / Real.sqrt T.t := by
      rw [← add_div]; exact div_le_div_of_nonneg_right (by dsimp only [C_op, physOpConst]; linarith) (Real.sqrt_nonneg _)
    linarith
  -- 4. Weighted Gram (8) via `M_wtd = √t G_AA diag(√(portMass * Im r))`
  let D_w : Matrix (Torus3D H.L) (Torus3D H.L) ℂ :=
    Matrix.diagonal fun b => if b ∈ st.curSt.activeSet then
      ((Real.sqrt (st.portMass b * (st.curSt.site b).rExact.im) : ℝ) : ℂ) else 0
  let M_wtd : Matrix (Torus3D H.L) (Torus3D H.L) ℂ := (Real.sqrt T.t : ℂ) • (G_AA * D_w)
  have hMwtd_op : Traces.OpNormLe M_wtd ((4 * Real.sqrt P.C_r / (3 * P.c_r)) / Real.sqrt T.t) := by
    have hDw_op : Traces.OpNormLe D_w (Real.sqrt P.C_r) :=
      Traces.opNormLe_diagonal _ (Real.sqrt_nonneg _) fun b => by
        split_ifs with hb
        · rw [Complex.norm_of_nonneg (Real.sqrt_nonneg _)]
          refine Real.sqrt_le_sqrt ?_
          have hrim := le_trans (le_abs_self _) (le_trans (Complex.abs_im_le_norm _) (hpre.hr_bounds b hb).2)
          nlinarith [(hpre.hpm_act b hb).2, le_trans hcr.le (hpre.hr_bounds b hb).1]
        · simp [Real.sqrt_nonneg]
    refine Traces.opNormLe_mono (Traces.opNormLe_smul (Real.sqrt T.t : ℂ) (Traces.opNormLe_mul hG_AA_op hDw_op)) (le_of_eq ?_)
    rw [Complex.norm_of_nonneg (Real.sqrt_nonneg _)]
    have hrt_ne : Real.sqrt T.t ≠ 0 := (Real.sqrt_pos.mpr ht0).ne'
    calc Real.sqrt T.t * (4 / (3 * P.c_r * T.t) * Real.sqrt P.C_r)
        = Real.sqrt T.t * (4 / (3 * P.c_r * (Real.sqrt T.t * Real.sqrt T.t)) * Real.sqrt P.C_r) := by
            rw [Real.mul_self_sqrt ht0.le]
      _ = 4 * Real.sqrt P.C_r / (3 * P.c_r) / Real.sqrt T.t := by field_simp [hrt_ne, hcr.ne']
  have hMwtd_gram : ∀ a b : Torus3D H.L,
      ‖(M_wtd * M_wtdᴴ) a b‖ ≤ ((C_pre + P.C_r) / P.c_A) * (1 + (ResetGeom.torusLinfDist H.L a b : ℝ)) ^ (-Freedman.betaPar) := by
    intro a b
    have hM_ent : ∀ u x : Torus3D H.L, M_wtd u x =
        if u ∈ st.curSt.activeSet ∧ x ∈ st.curSt.activeSet then
          (Real.sqrt T.t : ℂ) * st.fullG u x * ((Real.sqrt (st.portMass x * (st.curSt.site x).rExact.im) : ℝ) : ℂ)
        else 0 := fun u x => by
      have h1 : (G_AA * D_w) u x = G_AA u x * (if x ∈ st.curSt.activeSet then
          ((Real.sqrt (st.portMass x * (st.curSt.site x).rExact.im) : ℝ) : ℂ) else 0) := by
        dsimp only [D_w]; exact Matrix.mul_diagonal _ G_AA u x
      change (Real.sqrt T.t : ℂ) * (G_AA * D_w) u x = _; rw [h1]; dsimp only [G_AA]
      by_cases hu : u ∈ st.curSt.activeSet <;> by_cases hx : x ∈ st.curSt.activeSet <;> simp [hu, hx, mul_assoc]
    by_cases hab : a ∈ st.curSt.activeSet ∧ b ∈ st.curSt.activeSet
    · have hgram_eq : (M_wtd * M_wtdᴴ) a b = ((st.fullG a b).im : ℂ) := by
        rw [(tilePrestate_ward_entry_eq hpre a b).1, Matrix.mul_apply,
          ← Finset.sum_subset (Finset.subset_univ st.curSt.activeSet)
            (fun x _ hx => by simp [Matrix.conjTranspose_apply, hM_ent, hx])]
        refine Finset.sum_congr rfl fun x hx => ?_
        simp only [Matrix.conjTranspose_apply, hM_ent, hab.1, hab.2, hx, and_self, ↓reduceIte,
          star_mul, Complex.star_def, Complex.conj_ofReal]
        have hsqt : ((Real.sqrt T.t : ℝ) : ℂ) * ((Real.sqrt T.t : ℝ) : ℂ) = (T.t : ℂ) := by
          exact_mod_cast Real.mul_self_sqrt ht0.le
        have hpm_nn : 0 ≤ st.portMass x * (st.curSt.site x).rExact.im :=
          mul_nonneg (le_trans P.hq0.le (hpre.hpm_act x hx).1) (le_trans hcr.le (hpre.hr_bounds x hx).1)
        have hsqp : ((Real.sqrt (st.portMass x * (st.curSt.site x).rExact.im) : ℝ) : ℂ) *
            ((Real.sqrt (st.portMass x * (st.curSt.site x).rExact.im) : ℝ) : ℂ) =
            ((st.portMass x * (st.curSt.site x).rExact.im : ℝ) : ℂ) := by
          exact_mod_cast Real.mul_self_sqrt hpm_nn
        calc (Real.sqrt T.t : ℂ) * st.fullG a x * (Real.sqrt (st.portMass x * (st.curSt.site x).rExact.im) : ℂ) *
              ((Real.sqrt (st.portMass x * (st.curSt.site x).rExact.im) : ℂ) *
                ((starRingEnd ℂ) (st.fullG b x) * (Real.sqrt T.t : ℂ)))
            = ((Real.sqrt T.t : ℂ) * (Real.sqrt T.t : ℂ)) *
                (((Real.sqrt (st.portMass x * (st.curSt.site x).rExact.im) : ℂ) *
                  (Real.sqrt (st.portMass x * (st.curSt.site x).rExact.im) : ℂ)) *
                st.fullG a x * (starRingEnd ℂ) (st.fullG b x)) := by ring
          _ = _ := by rw [hsqt, hsqp]; push_cast; ring
      rw [hgram_eq, Complex.norm_real, Real.norm_eq_abs]
      have hpos_w : 0 < 1 + (ResetGeom.torusLinfDist H.L a b : ℝ) := by positivity
      rw [Real.rpow_neg hpos_w.le, ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos hpos_w _), mul_comm]
      exact le_trans (mul_le_mul_of_nonneg_left (Complex.abs_im_le_norm _) (torusSpatialWeight_pos H.L a b).le)
        (tilePrestate_active_G_decay hpre hab.1 hab.2)
    · rw [Matrix.mul_apply, Finset.sum_eq_zero (fun x _ => by
        by_cases ha : a ∈ st.curSt.activeSet
        · have hb : b ∉ st.curSt.activeSet := fun h => hab ⟨ha, h⟩
          simp [Matrix.conjTranspose_apply, hM_ent, hb]
        · simp [hM_ent, ha]), norm_zero]
      positivity
  let D_R : Matrix (Torus3D H.L) (Torus3D H.L) ℂ :=
    Matrix.diagonal fun b => if b ∈ st.curSt.activeSet then
      st.sqrtA b / ((Real.sqrt (st.portMass b * (st.curSt.site b).rExact.im) : ℝ) : ℂ) else 0
  have hDR_op : Traces.OpNormLe D_R (Real.sqrt (4 * P.C_A / (3 * P.c_r))) :=
    Traces.opNormLe_diagonal _ (Real.sqrt_nonneg _) fun b => by
      split_ifs with hb
      · rw [norm_div, Complex.norm_of_nonneg (Real.sqrt_nonneg _)]
        have hpm_b : (3 / 4 : ℝ) ≤ st.portMass b := le_trans hq34.le (hpre.hpm_act b hb).1
        have hden_ge : 3 * P.c_r / 4 ≤ st.portMass b * (st.curSt.site b).rExact.im := by
          have := mul_le_mul hpm_b (hpre.hr_bounds b hb).1 hcr.le (by linarith); linarith
        have hnum_le : ‖st.sqrtA b‖ ≤ Real.sqrt P.C_A := by
          rw [← Real.sqrt_sq (norm_nonneg _), show ‖st.sqrtA b‖ ^ 2 = ‖tileSiteA T st b‖ by rw [← hpre.hsqA b hb, norm_mul, sq]]
          exact Real.sqrt_le_sqrt (hpre.hA_bounds b hb).2
        calc ‖st.sqrtA b‖ / Real.sqrt (st.portMass b * (st.curSt.site b).rExact.im)
            ≤ Real.sqrt P.C_A / Real.sqrt (3 * P.c_r / 4) :=
              div_le_div₀ (Real.sqrt_nonneg _) hnum_le (Real.sqrt_pos.mpr (by positivity)) (Real.sqrt_le_sqrt hden_ge)
          _ = Real.sqrt (4 * P.C_A / (3 * P.c_r)) := by rw [← Real.sqrt_div hCA.le]; congr 1; ring
      · rw [norm_zero]; exact Real.sqrt_nonneg _
  have hball_vol : ∀ a : Torus3D H.L,
      ((Finset.univ.filter (fun b : Torus3D H.L => (ResetGeom.torusLinfDist H.L a b : ℝ) ≤ T.t ^ (-(1 / 10 : ℝ)))).card : ℝ) ≤
        27 * T.t ^ (-(3 / 10 : ℝ)) := fun a => by
    let R := Nat.floor (T.t ^ (-(1 / 10 : ℝ)))
    have hR_ge1 : (1 : ℝ) ≤ T.t ^ (-(1 / 10 : ℝ)) := by
      rw [Real.rpow_neg ht0.le, one_le_inv₀ (Real.rpow_pos_of_pos ht0 _)]
      exact Real.rpow_le_one ht0.le ht1 (by norm_num)
    have hcard : ((Finset.univ.filter (fun b : Torus3D H.L => (ResetGeom.torusLinfDist H.L a b : ℝ) ≤ T.t ^ (-(1 / 10 : ℝ)))).card : ℝ) ≤
        ((2 * R + 1 : ℕ) : ℝ) ^ 3 := by
      exact_mod_cast le_trans (Finset.card_le_card fun b hb =>
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.le_floor (Finset.mem_filter.mp hb).2⟩) (card_torusLinfBall_le H.L a R)
    have h2R1 : ((2 * R + 1 : ℕ) : ℝ) ≤ 3 * T.t ^ (-(1 / 10 : ℝ)) := by
      push_cast; linarith [Nat.floor_le (show 0 ≤ T.t ^ (-(1 / 10 : ℝ)) by positivity)]
    have hcube : (3 * T.t ^ (-(1 / 10 : ℝ))) ^ 3 = 27 * T.t ^ (-(3 / 10 : ℝ)) := by
      rw [mul_pow, ← Real.rpow_natCast (T.t ^ (-(1 / 10 : ℝ))) 3, ← Real.rpow_mul ht0.le]; norm_num
    exact le_trans hcard (le_trans (pow_le_pow_left₀ (by positivity) h2R1 3) (le_of_eq hcube))
  refine ⟨hsym, hpt, hrow_l2, hh_op, fun i => ?_⟩
  let w_i : Torus3D H.L → ℂ := fun a => h i a * (if a ∈ st.curSt.activeSet then st.sqrtA a else 0)
  have hdiag_split : Matrix.diagonal (fun a => h i a) * h =
      (Matrix.diagonal w_i * M_wtd) * D_R - Matrix.diagonal (fun a => h i a) * D_r := by
    conv_lhs => rhs; rw [hh_decomp]
    rw [Matrix.mul_sub]; congr 1; ext a b
    have hL : (Matrix.diagonal (fun a => h i a) * ((Real.sqrt T.t : ℂ) • (D_sqA * G_AA * D_sqA))) a b =
        h i a * ((Real.sqrt T.t : ℂ) * ((if a ∈ st.curSt.activeSet then st.sqrtA a else 0) * G_AA a b *
          (if b ∈ st.curSt.activeSet then st.sqrtA b else 0))) := by
      rw [Matrix.diagonal_mul, Matrix.smul_apply, smul_eq_mul]; congr 2
      dsimp only [D_sqA]; rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
    have hR : ((Matrix.diagonal w_i * M_wtd) * D_R) a b =
        w_i a * ((Real.sqrt T.t : ℂ) * (G_AA a b * (if b ∈ st.curSt.activeSet then
          ((Real.sqrt (st.portMass b * (st.curSt.site b).rExact.im) : ℝ) : ℂ) else 0))) *
        (if b ∈ st.curSt.activeSet then
          st.sqrtA b / ((Real.sqrt (st.portMass b * (st.curSt.site b).rExact.im) : ℝ) : ℂ) else 0) := by
      rw [show ((Matrix.diagonal w_i * M_wtd) * D_R) a b = (Matrix.diagonal w_i * M_wtd) a b *
          (if b ∈ st.curSt.activeSet then
            st.sqrtA b / ((Real.sqrt (st.portMass b * (st.curSt.site b).rExact.im) : ℝ) : ℂ) else 0) by
        dsimp only [D_R]; exact Matrix.mul_diagonal _ _ a b]
      rw [Matrix.diagonal_mul]; congr 1
      change w_i a * ((Real.sqrt T.t : ℂ) * (G_AA * D_w) a b) = _
      congr 2; dsimp only [D_w]; exact Matrix.mul_diagonal _ G_AA a b
    rw [hL, hR]; dsimp only [w_i, G_AA]
    by_cases ha : a ∈ st.curSt.activeSet <;> by_cases hb : b ∈ st.curSt.activeSet
    · simp only [ha, hb, and_self, ↓reduceIte]
      have hne_b : ((Real.sqrt (st.portMass b * (st.curSt.site b).rExact.im) : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr
          (mul_pos (lt_of_lt_of_le P.hq0 (hpre.hpm_act b hb).1) (lt_of_lt_of_le hcr (hpre.hr_bounds b hb).1))).ne'
      field_simp [hne_b]
    · simp [ha, hb]
    · simp [ha, hb]
    · simp [ha, hb]
  have hw_pt_le : ∀ a, ‖w_i a‖ ^ 2 ≤ P.C_A * ‖h i a‖ ^ 2 := fun a => by
    dsimp only [w_i]; split_ifs with ha
    · rw [norm_mul, mul_pow, show ‖st.sqrtA a‖ ^ 2 = ‖tileSiteA T st a‖ by rw [← hpre.hsqA a ha, norm_mul, sq], mul_comm]
      exact mul_le_mul_of_nonneg_right (hpre.hA_bounds a ha).2 (sq_nonneg _)
    · simp; positivity
  have hw_4 : ∑ a : Torus3D H.L, ‖w_i a‖ ^ 4 ≤ P.C_A ^ 2 * (C_pre + C_pre ^ 4) * T.t ^ (1 + Freedman.deltaPar) := by
    have hsum_h4 : ∑ a : Torus3D H.L, ‖h i a‖ ^ 4 ≤ (C_pre + C_pre ^ 4) * T.t ^ (1 + Freedman.deltaPar) := by
      by_cases hi : i ∈ st.curSt.activeSet
      · have hH := hpre.hH_cap i hi; unfold TileConfig.Hscale at hH
        have hsplit : ∑ a : Torus3D H.L, ‖h i a‖ ^ 4 = ‖h i i‖ ^ 4 + TrialUpdates.rowFourthSumH (tilePhysH T st) i := by
          unfold TrialUpdates.rowFourthSumH TrialUpdates.offDiagF
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i),
            ← Finset.add_sum_erase Finset.univ (fun j => (if i = j then (0 : ℝ) else ‖h i j‖ ^ 2) ^ 2) (Finset.mem_univ i)]
          simp only [ite_true, zero_pow two_ne_zero, zero_add]
          congr 1; exact Finset.sum_congr rfl fun j hj => by rw [ite_eq_right (Ne.symm (Finset.mem_erase.mp hj).1)]; ring
        have hdiag4 : ‖h i i‖ ^ 4 ≤ C_pre ^ 4 * T.t ^ (1 + Freedman.deltaPar) := by
          have h1 := pow_le_pow_left₀ (norm_nonneg _) (hpt i i) 4
          rw [mul_pow, show Real.sqrt T.t ^ 4 = T.t ^ 2 by rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, Real.sq_sqrt ht0.le]] at h1
          have ht2 : T.t ^ 2 ≤ T.t ^ (1 + Freedman.deltaPar) := by
            rw [← Real.rpow_natCast T.t 2]
            exact Real.rpow_le_rpow_of_exponent_ge ht0 ht1 (by unfold Freedman.deltaPar; norm_num)
          exact le_trans h1 (mul_le_mul_of_nonneg_left ht2 (by positivity))
        rw [hsplit]; linarith
      · rw [Finset.sum_eq_zero fun a _ => by simp [h, tilePhysH, hi]]; positivity
    calc ∑ a : Torus3D H.L, ‖w_i a‖ ^ 4
        ≤ P.C_A ^ 2 * ∑ a : Torus3D H.L, ‖h i a‖ ^ 4 := by
          rw [Finset.mul_sum]; refine Finset.sum_le_sum fun a _ => ?_
          have := pow_le_pow_left₀ (sq_nonneg _) (hw_pt_le a) 2
          rw [mul_pow] at this; linarith [show (‖w_i a‖ ^ 2) ^ 2 = ‖w_i a‖ ^ 4 by ring,
            show (‖h i a‖ ^ 2) ^ 2 = ‖h i a‖ ^ 4 by ring]
      _ ≤ P.C_A ^ 2 * ((C_pre + C_pre ^ 4) * T.t ^ (1 + Freedman.deltaPar)) := mul_le_mul_of_nonneg_left hsum_h4 (sq_nonneg _)
      _ = _ := by ring
  have hw_2 : ∑ a : Torus3D H.L, ‖w_i a‖ ^ 2 ≤ P.C_A * C_col ^ 2 :=
    (Finset.sum_le_sum fun a _ => hw_pt_le a).trans (by rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left (hrow_l2 i) hCA.le)
  have hw_max : ∀ a : Torus3D H.L, ‖w_i a‖ ^ 2 ≤ P.C_A * C_pre ^ 2 * T.t := fun a => by
    have h1 := pow_le_pow_left₀ (norm_nonneg _) (hpt i a) 2
    rw [mul_pow, Real.sq_sqrt ht0.le] at h1; exact le_trans (hw_pt_le a) (by nlinarith)
  have hwg := TrialUpdates.weighted_gram_diag_opNormLe M_wtd w_i
    (fun a b => (ResetGeom.torusLinfDist H.L a b : ℝ)) ht0 ht1 Freedman.betaPar_pos.le
    TrialUpdates.trial_gram_exponent_margins.1.le TrialUpdates.trial_gram_exponent_margins.2.le
    (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num)
    hMwtd_op hw_4 hw_2 hw_max (fun _ _ => Nat.cast_nonneg _) hMwtd_gram hball_vol
  have hdiag_r : Traces.OpNormLe (Matrix.diagonal (fun a => h i a) * D_r)
      (C_pre * P.C_r * T.t ^ ((Freedman.deltaPar / 2 + Freedman.etaPar) / 2)) := by
    refine Traces.opNormLe_mono (Traces.opNormLe_mul
      (Traces.opNormLe_diagonal (fun a => h i a) (by positivity) (fun a => hpt i a)) hD_r_op) ?_
    rw [show C_pre * Real.sqrt T.t * (P.C_r * Real.sqrt T.t) = C_pre * P.C_r * T.t by
      linear_combination C_pre * P.C_r * Real.mul_self_sqrt ht0.le]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    conv_lhs => rw [← Real.rpow_one T.t]
    exact Real.rpow_le_rpow_of_exponent_ge ht0 ht1 (by unfold Freedman.deltaPar Freedman.etaPar; norm_num)
  rw [hdiag_split]
  refine Traces.opNormLe_mono (Traces.opNormLe_sub (Traces.opNormLe_mul hwg hDR_op) hdiag_r) ?_
  dsimp only [C_8, physGramConst, C_col]; linarith

/-! ### 1D. `H.L`-Independent Exponential-Tail Sum Bound -/

/-- Elementary telescoping bound `∑_{R=1}^N 1 / R^2 ≤ 2`. -/
lemma sum_inv_sq_Icc_le_two (N : ℕ) :
    ∑ R ∈ Finset.Icc 1 N, (1 : ℝ) / ((R : ℝ) ^ 2) ≤ 2 := by
  have hstrong : ∀ n : ℕ, ∑ R ∈ Finset.Icc 1 n, (1 : ℝ) / ((R : ℝ) ^ 2) ≤ 2 - (if n = 0 then 2 else 1 / (n : ℝ)) := by
    intro n; induction n with
    | zero => simp
    | succ k ih =>
      rcases eq_or_ne k 0 with rfl | hk0
      · simp; norm_num
      · have hs : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hs, Finset.sum_insert (by simp)]
        simp only [hk0, Nat.succ_ne_zero, ↓reduceIte] at ih ⊢
        have hk1 : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk0)
        have hk2 : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
        have hstep : (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ^ 2 ≤ 1 / (k : ℝ) - 1 / ((k + 1 : ℕ) : ℝ) := by
          rw [div_sub_div _ _ hk1.ne' hk2.ne', div_le_div_iff₀ (sq_pos_of_pos hk2) (mul_pos hk1 hk2)]
          push_cast; nlinarith
        linarith
  have hnn : (0 : ℝ) ≤ if N = 0 then 2 else 1 / (N : ℝ) := by split_ifs <;> positivity
  linarith [hstrong N]

/-- Elementary polynomial-vs-exponential domination: `x^5 / 120 ≤ exp(x)` for `x ≥ 0`. -/
lemma pow_five_div_120_le_exp {x : ℝ} (hx : 0 ≤ x) :
    x ^ 5 / 120 ≤ Real.exp x := by
  have hsingle := Finset.single_le_sum (f := fun i : ℕ => x ^ i / (i.factorial : ℝ))
    (fun i _ => div_nonneg (pow_nonneg hx i) (Nat.cast_nonneg _)) (show 5 ∈ Finset.range 6 by decide)
  rw [show ((Nat.factorial 5 : ℕ) : ℝ) = 120 by norm_num [Nat.factorial]] at hsingle
  exact le_trans hsingle (Real.sum_le_exp_of_nonneg hx 6)

/-- **`H.L`-Independent Exponential-Tail Sum Bound (Weighted & Unweighted)**:
for any `C_pre ≥ 1`, there exists `t_exp > 0` (independent of `H.L`, `P.w`, `P.q`) such that for
all `T.t ≤ t_exp`, any `st` satisfying `TilePrestateCond`, and any active `i`:
`∑_{x ∈ activeSet, dist_∞(i, x) > t^{-3}} (torusSpatialWeight i x)^2 * ‖h i x‖^2 ≤ P.C_A^2 * T.t^4`
(and hence the unweighted sum is also `≤ P.C_A^2 * T.t^4`). -/
theorem tilePrestate_exp_tail_h_sum_le {C_pre : ℝ} (hC : 1 ≤ C_pre) :
    ∃ t_exp : ℝ, 0 < t_exp ∧ t_exp ≤ 1 / 2 ∧
      ∀ {P : ScaleParams} {H : HorizonConfig P} {s l : ℕ}
        {T : TileConfig P H s l} {A_pass : ℝ} {st : TileExecState P H T},
        T.t ≤ t_exp → TilePrestateCond P H T A_pass C_pre st →
        ∀ i ∈ st.curSt.activeSet,
          (∑ x ∈ st.curSt.activeSet.filter (fun x => T.t ^ (-3 : ℝ) < (ResetGeom.torusLinfDist H.L i x : ℝ)),
            (torusSpatialWeight H.L i x) ^ 2 * ‖tilePhysH T st i x‖ ^ 2 ≤ P.C_A ^ 2 * T.t ^ 4) ∧
          (∑ x ∈ st.curSt.activeSet.filter (fun x => T.t ^ (-3 : ℝ) < (ResetGeom.torusLinfDist H.L i x : ℝ)),
            ‖tilePhysH T st i x‖ ^ 2 ≤ P.C_A ^ 2 * T.t ^ 4) := by
  have hC0 : 0 < C_pre := by linarith
  let t1 : ℝ := (4 * C_pre) ^ (-(1 : ℝ))
  let K_sh : ℝ := C_pre ^ 2 * 54 * 2 * 720 * (4 * C_pre) ^ 6
  let K_fin : ℝ := 120 * (8 * C_pre) ^ 6 * K_sh
  have hKf_pos : 0 < K_fin := by positivity
  let t2 : ℝ := K_fin ^ (-(1 : ℝ))
  refine ⟨min (min t1 t2) (1 / 2), lt_min (lt_min (Real.rpow_pos_of_pos (by positivity) _)
    (Real.rpow_pos_of_pos hKf_pos _)) (by norm_num), min_le_right _ _, ?_⟩
  intro P H s l T A_pass st ht_le hpre i hi
  have ht0 := T.t_pos
  have ht1 : T.t ≤ 1 := le_trans (le_trans ht_le (min_le_right _ _)) (by norm_num)
  have h4C : 4 * C_pre * T.t ≤ 1 := by
    have h1 := mul_le_mul_of_nonneg_left (le_trans ht_le (le_trans (min_le_left _ _) (min_le_left _ _))) (show 0 ≤ 4 * C_pre by positivity)
    dsimp only [t1] at h1; rw [Real.rpow_neg_one, mul_inv_cancel₀ (by positivity)] at h1; exact h1
  have h4C_197 : C_pre * T.t ^ (-1.03 : ℝ) ≤ (1 / 4 : ℝ) * T.t ^ (-3 : ℝ) := by
    have hpow : T.t ^ (1.97 : ℝ) ≤ T.t := by
      conv_rhs => rw [← Real.rpow_one T.t]
      exact Real.rpow_le_rpow_of_exponent_ge ht0 ht1 (by norm_num)
    have hmul := mul_le_mul_of_nonneg_right (show 4 * C_pre * T.t ^ (1.97 : ℝ) ≤ 1 by nlinarith)
      (Real.rpow_nonneg ht0.le (-3 : ℝ))
    have hadd : T.t ^ (1.97 : ℝ) * T.t ^ (-3 : ℝ) = T.t ^ (-1.03 : ℝ) := by
      rw [← Real.rpow_add ht0]; congr 1; norm_num
    linarith [show 4 * C_pre * T.t ^ (1.97 : ℝ) * T.t ^ (-3 : ℝ) = 4 * C_pre * T.t ^ (-1.03 : ℝ) by rw [mul_assoc, hadd]]
  set S_far := st.curSt.activeSet.filter fun x => T.t ^ (-3 : ℝ) < (ResetGeom.torusLinfDist H.L i x : ℝ)
  let α : ℝ := T.t / (2 * C_pre)
  have hpt_far : ∀ x ∈ S_far,
      (torusSpatialWeight H.L i x) ^ 2 * ‖tilePhysH T st i x‖ ^ 2 ≤
        P.C_A ^ 2 * (C_pre ^ 2 / T.t) * (2 * (ResetGeom.torusL1Dist H.L i x : ℝ) * Real.exp (-α * (ResetGeom.torusL1Dist H.L i x : ℝ))) := by
    intro x hx; obtain ⟨hxA, hx_gt⟩ := Finset.mem_filter.mp hx
    have hxi : i ≠ x := fun h => by
      subst h; rw [torusLinfDist_self, Nat.cast_zero] at hx_gt; linarith [Real.rpow_nonneg ht0.le (-3 : ℝ)]
    have hd1_ge : T.t ^ (-3 : ℝ) < (ResetGeom.torusL1Dist H.L i x : ℝ) :=
      lt_of_lt_of_le hx_gt (by exact_mod_cast torusLinfDist_le_torusL1Dist H.L i x)
    have hd1_ge1 : (1 : ℝ) ≤ (ResetGeom.torusL1Dist H.L i x : ℝ) :=
      le_trans (Real.one_le_rpow_of_pos_of_le_one_of_nonpos ht0 ht1 (by norm_num)) hd1_ge.le
    have hw2_le : (torusSpatialWeight H.L i x) ^ 2 ≤ 2 * (ResetGeom.torusL1Dist H.L i x : ℝ) := by
      unfold torusSpatialWeight TrialConc.spatialWeight
      have h1d : (1 : ℝ) ≤ 1 + (ResetGeom.torusLinfDist H.L i x : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) (ResetGeom.torusLinfDist H.L i x)]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
      have hle1 : (1 + (ResetGeom.torusLinfDist H.L i x : ℝ)) ^ (Freedman.betaPar * (2 : ℕ)) ≤
          (1 + (ResetGeom.torusLinfDist H.L i x : ℝ)) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le h1d (by unfold Freedman.betaPar; norm_num)
      rw [Real.rpow_one] at hle1
      have hinf1 : (ResetGeom.torusLinfDist H.L i x : ℝ) ≤ (ResetGeom.torusL1Dist H.L i x : ℝ) := by
        exact_mod_cast torusLinfDist_le_torusL1Dist H.L i x
      linarith
    have hG_bd : ‖st.fullG i x‖ ≤ (C_pre / T.t) * Real.exp (-(T.t / (4 * C_pre)) * (ResetGeom.torusL1Dist H.L i x : ℝ)) := by
      refine le_trans (hpre.hG_exp i hi x hxA) (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity))
      have h1 := mul_le_mul_of_nonneg_left (le_trans (show (ResetGeom.torusL1Dist H.L i x : ℝ) / 4 ≤
        (ResetGeom.torusL1Dist H.L i x : ℝ) / 2 - C_pre * T.t ^ (-1.03 : ℝ) by linarith) (le_max_right 0 _))
        (show 0 ≤ T.t / C_pre by positivity)
      have h2 : T.t / C_pre * ((ResetGeom.torusL1Dist H.L i x : ℝ) / 4) =
          T.t / (4 * C_pre) * (ResetGeom.torusL1Dist H.L i x : ℝ) := by ring
      linarith
    have hh_eq : ‖tilePhysH T st i x‖ ^ 2 = T.t * ‖tileSiteA T st i‖ * ‖tileSiteA T st x‖ * ‖st.fullG i x‖ ^ 2 := by
      simp only [tilePhysH, hi, hxA, and_self, ↓reduceIte, tilePhysW, TrialUpdates.physW, hxi, false_and,
        sub_zero, norm_mul, Complex.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt ht0.le]
      rw [← show ‖st.sqrtA i‖ ^ 2 = ‖tileSiteA T st i‖ by rw [← hpre.hsqA i hi, norm_mul, sq],
        ← show ‖st.sqrtA x‖ ^ 2 = ‖tileSiteA T st x‖ by rw [← hpre.hsqA x hxA, norm_mul, sq]]; ring
    have hh_bd : ‖tilePhysH T st i x‖ ^ 2 ≤ P.C_A ^ 2 * (C_pre ^ 2 / T.t) * Real.exp (-α * (ResetGeom.torusL1Dist H.L i x : ℝ)) := by
      rw [hh_eq]
      have hA2 : ‖tileSiteA T st i‖ * ‖tileSiteA T st x‖ ≤ P.C_A ^ 2 := by
        rw [sq]; exact mul_le_mul (hpre.hA_bounds i hi).2 (hpre.hA_bounds x hxA).2 (norm_nonneg _) (le_trans P.hcA_pos.le P.hcA_le)
      have hG2 : ‖st.fullG i x‖ ^ 2 ≤ (C_pre ^ 2 / T.t ^ 2) * Real.exp (-α * (ResetGeom.torusL1Dist H.L i x : ℝ)) := by
        have hsq := pow_le_pow_left₀ (norm_nonneg _) hG_bd 2
        rw [mul_pow, div_pow, ← Real.exp_nat_mul] at hsq
        refine hsq.trans_eq ?_; dsimp only [α]; congr 2; push_cast; ring
      have hmul := mul_le_mul (mul_le_mul_of_nonneg_left hA2 ht0.le) hG2 (sq_nonneg _) (by positivity)
      exact (show T.t * ‖tileSiteA T st i‖ * ‖tileSiteA T st x‖ * ‖st.fullG i x‖ ^ 2 ≤ _ by linarith).trans
        (hmul.trans_eq (by field_simp [ht0.ne']))
    exact (mul_le_mul hw2_le hh_bd (sq_nonneg _) (by positivity)).trans_eq (by ring)
  have hmaps : ∀ x ∈ S_far, ResetGeom.torusL1Dist H.L i x ∈ Finset.Icc 1 (3 * H.L) := fun x hx => by
    have hpos : (0 : ℝ) < (ResetGeom.torusL1Dist H.L i x : ℝ) :=
      lt_of_le_of_lt (Real.rpow_nonneg ht0.le _) (lt_of_lt_of_le (Finset.mem_filter.mp hx).2
        (by exact_mod_cast torusLinfDist_le_torusL1Dist H.L i x))
    exact Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero (by exact_mod_cast hpos.ne'), torusL1Dist_le_three_L H.L i x⟩
  have hpow6 : ∀ y : ℝ, 0 ≤ y → y ^ 6 / 720 ≤ Real.exp y := fun y hy => by
    have hsingle := Finset.single_le_sum (f := fun j : ℕ => y ^ j / (j.factorial : ℝ))
      (fun j _ => div_nonneg (pow_nonneg hy j) (Nat.cast_nonneg _)) (show 6 ∈ Finset.range 7 by decide)
    rw [show ((Nat.factorial 6 : ℕ) : ℝ) = 720 by norm_num [Nat.factorial]] at hsingle
    exact le_trans hsingle (Real.sum_le_exp_of_nonneg hy 7)
  have hshell : ∀ R ∈ Finset.Icc 1 (3 * H.L),
      ∑ x ∈ S_far.filter (fun x => ResetGeom.torusL1Dist H.L i x = R),
        2 * (ResetGeom.torusL1Dist H.L i x : ℝ) * Real.exp (-α * (ResetGeom.torusL1Dist H.L i x : ℝ)) ≤
      (54 * 720 * (4 * C_pre) ^ 6 / T.t ^ 6) * Real.exp (-(T.t ^ (-2 : ℝ) / (4 * C_pre))) * (1 / ((R : ℝ) ^ 2)) := by
    intro R hR
    by_cases hne : (S_far.filter (fun x => ResetGeom.torusL1Dist H.L i x = R)).Nonempty
    · obtain ⟨x₀, hx₀⟩ := hne
      have hR_gt : T.t ^ (-3 : ℝ) < (R : ℝ) := by
        rw [← (Finset.mem_filter.mp hx₀).2]
        exact lt_of_lt_of_le (Finset.mem_filter.mp (Finset.mem_filter.mp hx₀).1).2
          (by exact_mod_cast torusLinfDist_le_torusL1Dist H.L i x₀)
      have hR1 : 1 ≤ R := (Finset.mem_Icc.mp hR).1
      have hRpos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast hR1
      have hcard_le : ((S_far.filter (fun x => ResetGeom.torusL1Dist H.L i x = R)).card : ℝ) ≤ 27 * (R : ℝ) ^ 3 := by
        have hsub : S_far.filter (fun x => ResetGeom.torusL1Dist H.L i x = R) ⊆
            Finset.univ.filter (fun x : Torus3D H.L => ResetGeom.torusLinfDist H.L i x ≤ R) := fun x hx =>
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2 ▸ torusLinfDist_le_torusL1Dist H.L i x⟩
        have hc := le_trans (Finset.card_le_card hsub) (card_torusLinfBall_le H.L i R)
        have hc2 : (2 * R + 1) ^ 3 ≤ 27 * R ^ 3 := (Nat.pow_le_pow_left (by omega : 2 * R + 1 ≤ 3 * R) 3).trans_eq (by ring)
        exact_mod_cast le_trans hc hc2
      have hexp1 : Real.exp (-(α * (R : ℝ) / 2)) ≤ Real.exp (-(T.t ^ (-2 : ℝ) / (4 * C_pre))) := by
        apply Real.exp_le_exp.mpr
        have ht_mul : T.t * T.t ^ (-3 : ℝ) = T.t ^ (-2 : ℝ) := by
          conv_lhs => lhs; rw [← Real.rpow_one T.t]
          rw [← Real.rpow_add ht0]; congr 1; norm_num
        have h1 : T.t ^ (-2 : ℝ) / (4 * C_pre) ≤ α * (R : ℝ) / 2 := by
          dsimp only [α]; rw [show T.t / (2 * C_pre) * (R : ℝ) / 2 = (T.t * (R : ℝ)) / (4 * C_pre) by ring]
          exact div_le_div_of_nonneg_right (by rw [← ht_mul]; exact mul_le_mul_of_nonneg_left hR_gt.le ht0.le) (by positivity)
        linarith
      have hexp2 : (R : ℝ) ^ 4 * Real.exp (-(α * (R : ℝ) / 2)) ≤ (720 * (4 * C_pre) ^ 6 / T.t ^ 6) * (1 / (R : ℝ) ^ 2) := by
        have hinv : Real.exp (-(α * (R : ℝ) / 2)) ≤ 720 / (α * (R : ℝ) / 2) ^ 6 := by
          rw [Real.exp_neg, ← one_div]
          exact (one_div_le_one_div_of_le (by positivity) (hpow6 _ (by positivity))).trans_eq (by ring)
        exact (mul_le_mul_of_nonneg_left hinv (by positivity)).trans_eq (by dsimp only [α]; field_simp [ht0.ne', hC0.ne', hRpos.ne']; ring)
      calc ∑ x ∈ S_far.filter (fun x => ResetGeom.torusL1Dist H.L i x = R),
            2 * (ResetGeom.torusL1Dist H.L i x : ℝ) * Real.exp (-α * (ResetGeom.torusL1Dist H.L i x : ℝ))
          = ((S_far.filter (fun x => ResetGeom.torusL1Dist H.L i x = R)).card : ℝ) *
              (2 * (R : ℝ) * (Real.exp (-(α * (R : ℝ) / 2)) * Real.exp (-(α * (R : ℝ) / 2)))) := by
            rw [Finset.sum_congr rfl fun x hx => by rw [(Finset.mem_filter.mp hx).2], Finset.sum_const, nsmul_eq_mul, ← Real.exp_add]
            congr 3; ring
        _ ≤ 54 * ((R : ℝ) ^ 4 * Real.exp (-(α * (R : ℝ) / 2))) * Real.exp (-(α * (R : ℝ) / 2)) := by
            have := mul_le_mul_of_nonneg_right hcard_le (by positivity : 0 ≤ 2 * (R : ℝ) * (Real.exp (-(α * (R : ℝ) / 2)) * Real.exp (-(α * (R : ℝ) / 2))))
            linarith
        _ ≤ 54 * ((720 * (4 * C_pre) ^ 6 / T.t ^ 6) * (1 / (R : ℝ) ^ 2)) * Real.exp (-(T.t ^ (-2 : ℝ) / (4 * C_pre))) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hexp2 (by norm_num)) hexp1 (Real.exp_pos _).le (by positivity)
        _ = _ := by ring
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]; positivity
  have hsum_exp : ∑ x ∈ S_far, 2 * (ResetGeom.torusL1Dist H.L i x : ℝ) * Real.exp (-α * (ResetGeom.torusL1Dist H.L i x : ℝ)) ≤
      (54 * 2 * 720 * (4 * C_pre) ^ 6 / T.t ^ 6) * Real.exp (-(T.t ^ (-2 : ℝ) / (4 * C_pre))) := by
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    calc _ ≤ (54 * 720 * (4 * C_pre) ^ 6 / T.t ^ 6) * Real.exp (-(T.t ^ (-2 : ℝ) / (4 * C_pre))) *
              ∑ R ∈ Finset.Icc 1 (3 * H.L), (1 : ℝ) / (R : ℝ) ^ 2 := by
            rw [Finset.mul_sum]; exact Finset.sum_le_sum hshell
      _ ≤ (54 * 720 * (4 * C_pre) ^ 6 / T.t ^ 6) * Real.exp (-(T.t ^ (-2 : ℝ) / (4 * C_pre))) * 2 :=
            mul_le_mul_of_nonneg_left (sum_inv_sq_Icc_le_two (3 * H.L)) (by positivity)
      _ = _ := by ring
  have habs : (C_pre ^ 2 / T.t) * ((54 * 2 * 720 * (4 * C_pre) ^ 6 / T.t ^ 6) *
      Real.exp (-(T.t ^ (-2 : ℝ) / (4 * C_pre)))) ≤ T.t ^ 4 := by
    let y : ℝ := T.t ^ (-2 : ℝ) / (8 * C_pre)
    have hy0 : 0 < y := by positivity
    have hexp_ge : y ^ 6 / 120 ≤ Real.exp (2 * y) := by
      rw [show 2 * y = y + y by ring, Real.exp_add, show y ^ 6 / 120 = (y ^ 5 / 120) * y by ring]
      exact mul_le_mul (pow_five_div_120_le_exp hy0.le) (by linarith [Real.add_one_le_exp y]) hy0.le (Real.exp_pos _).le
    have hexp_le : Real.exp (-(T.t ^ (-2 : ℝ) / (4 * C_pre))) ≤ 120 * (8 * C_pre) ^ 6 * T.t ^ 12 := by
      rw [show T.t ^ (-2 : ℝ) / (4 * C_pre) = 2 * y by dsimp only [y]; ring, Real.exp_neg, ← one_div]
      refine (one_div_le_one_div_of_le (by positivity) hexp_ge).trans_eq ?_
      have ht2 : T.t ^ (-2 : ℝ) = (T.t ^ 2)⁻¹ := by
        rw [Real.rpow_neg ht0.le, show T.t ^ (2 : ℝ) = T.t ^ 2 by exact_mod_cast Real.rpow_natCast T.t 2]
      dsimp only [y]; rw [ht2]; field_simp [ht0.ne', hC0.ne']
    have hK_t : K_fin * T.t ≤ 1 := by
      have h1 := mul_le_mul_of_nonneg_left (le_trans ht_le (le_trans (min_le_left _ _) (min_le_right _ _))) hKf_pos.le
      dsimp only [t2] at h1; rw [Real.rpow_neg_one, mul_inv_cancel₀ hKf_pos.ne'] at h1; exact h1
    calc (C_pre ^ 2 / T.t) * ((54 * 2 * 720 * (4 * C_pre) ^ 6 / T.t ^ 6) * Real.exp (-(T.t ^ (-2 : ℝ) / (4 * C_pre))))
        ≤ (C_pre ^ 2 / T.t) * ((54 * 2 * 720 * (4 * C_pre) ^ 6 / T.t ^ 6) * (120 * (8 * C_pre) ^ 6 * T.t ^ 12)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexp_le (by positivity)) (by positivity)
      _ = (K_fin * T.t) * T.t ^ 4 := by dsimp only [K_fin, K_sh]; field_simp [ht0.ne']
      _ ≤ T.t ^ 4 := by simpa using mul_le_mul_of_nonneg_right hK_t (by positivity)
  have hwtd : ∑ x ∈ S_far, (torusSpatialWeight H.L i x) ^ 2 * ‖tilePhysH T st i x‖ ^ 2 ≤ P.C_A ^ 2 * T.t ^ 4 :=
    calc ∑ x ∈ S_far, (torusSpatialWeight H.L i x) ^ 2 * ‖tilePhysH T st i x‖ ^ 2
        ≤ P.C_A ^ 2 * ((C_pre ^ 2 / T.t) * ∑ x ∈ S_far, 2 * (ResetGeom.torusL1Dist H.L i x : ℝ) *
            Real.exp (-α * (ResetGeom.torusL1Dist H.L i x : ℝ))) := by
          rw [← mul_assoc, Finset.mul_sum]; exact Finset.sum_le_sum hpt_far
      _ ≤ P.C_A ^ 2 * T.t ^ 4 :=
          mul_le_mul_of_nonneg_left (le_trans (mul_le_mul_of_nonneg_left hsum_exp (by positivity)) habs) (sq_nonneg _)
  refine ⟨hwtd, le_trans (Finset.sum_le_sum fun x _ => ?_) hwtd⟩
  have hw1 : (1 : ℝ) ≤ (torusSpatialWeight H.L i x) ^ 2 := one_le_pow₀ (torusSpatialWeight_ge1 H.L i x)
  simpa using mul_le_mul_of_nonneg_right hw1 (sq_nonneg ‖tilePhysH T st i x‖)

/-! ### 1E. Finite Conditional Expectation Utility Lemmas -/

/-- Conditional variance of a real random variable is bounded by its conditional second moment. -/
lemma finCondExp_centered_sq_le_sq {Coord : Type*} [Fintype Coord] [DecidableEq Coord]
    {Val : Coord → Type*} [∀ c, Fintype (Val c)] {H : Type*} [DecidableEq H]
    (P : Replay.FiniteProductSpace Coord Val) (π : ((c : Coord) → Val c) → H)
    (Δ : ((c : Coord) → Val c) → ℝ) (ω : (c : Coord) → Val c) :
    let μ := finCondExp P π Δ
    finCondExp P π (fun ω' => (Δ ω' - μ ω') ^ 2) ω ≤ finCondExp P π (fun ω' => (Δ ω') ^ 2) ω := by
  intro μ; unfold finCondExp; dsimp only
  set fib := Finset.univ.filter (fun ω' => π ω' = π ω); set Z := ∑ ω' ∈ fib, P.prob ω'
  by_cases hZ : Z = 0
  · simp [hZ]
  · simp only [hZ, ↓reduceIte, smul_eq_mul]
    have hZ_pos : 0 < Z := lt_of_le_of_ne (Finset.sum_nonneg fun _ _ => P.prob_nonneg _) (Ne.symm hZ)
    have hμ_const : ∀ ω' ∈ fib, μ ω' = μ ω := fun ω' hω' => by
      unfold μ finCondExp; dsimp only; simp_rw [(Finset.mem_filter.mp hω').2]
    have hsum_Δ : ∑ ω' ∈ fib, P.prob ω' * Δ ω' = Z * μ ω := by
      have hμ_val : μ ω = Z⁻¹ * ∑ ω' ∈ fib, P.prob ω' * Δ ω' := by
        unfold μ finCondExp; dsimp only; simp [hZ, smul_eq_mul, Z, fib]
      rw [hμ_val, ← mul_assoc, mul_inv_cancel₀ hZ, one_mul]
    have hexp : ∑ ω' ∈ fib, P.prob ω' * (Δ ω' - μ ω') ^ 2 =
        (∑ ω' ∈ fib, P.prob ω' * (Δ ω') ^ 2) - 2 * μ ω * (Z * μ ω) + (μ ω) ^ 2 * Z := by
      rw [← hsum_Δ]
      calc ∑ ω' ∈ fib, P.prob ω' * (Δ ω' - μ ω') ^ 2
          = ∑ ω' ∈ fib, (P.prob ω' * (Δ ω') ^ 2 - 2 * μ ω * (P.prob ω' * Δ ω') + (μ ω) ^ 2 * P.prob ω') :=
            Finset.sum_congr rfl fun ω' hω' => by rw [hμ_const ω' hω']; ring
        _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    rw [hexp]
    exact mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (μ ω)]) (inv_nonneg.mpr hZ_pos.le)

/-- Pointwise bound on `finCondExp` norm: `‖Δ‖ ≤ B → ‖𝔼[Δ|π]‖ ≤ B ∧ ‖Δ - 𝔼[Δ|π]‖ ≤ 2 B`. -/
lemma finCondExp_norm_le_of_pointwise {Coord : Type*} [Fintype Coord] [DecidableEq Coord]
    {Val : Coord → Type*} [∀ c, Fintype (Val c)] {H : Type*} [DecidableEq H]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (P : Replay.FiniteProductSpace Coord Val) (π : ((c : Coord) → Val c) → H)
    (Δ : ((c : Coord) → Val c) → E) {B : ℝ} (hB : 0 ≤ B)
    (hpt : ∀ ω', ‖Δ ω'‖ ≤ B) (ω : (c : Coord) → Val c) :
    ‖finCondExp P π Δ ω‖ ≤ B ∧ ‖Δ ω - finCondExp P π Δ ω‖ ≤ 2 * B := by
  have h1 : ‖finCondExp P π Δ ω‖ ≤ B := by
    unfold finCondExp; dsimp only
    set fib := Finset.univ.filter (fun ω' => π ω' = π ω); set Z := ∑ ω' ∈ fib, P.prob ω'
    by_cases hZ : Z = 0
    · simp [hZ, hB]
    · simp only [hZ, ↓reduceIte]
      have hZ_pos : 0 < Z := lt_of_le_of_ne (Finset.sum_nonneg fun _ _ => P.prob_nonneg _) (Ne.symm hZ)
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hZ_pos.le)]
      calc Z⁻¹ * ‖∑ ω' ∈ fib, P.prob ω' • Δ ω'‖
          ≤ Z⁻¹ * ∑ ω' ∈ fib, P.prob ω' * B := mul_le_mul_of_nonneg_left
              ((norm_sum_le _ _).trans (Finset.sum_le_sum fun ω' _ => by
                rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (P.prob_nonneg ω')]
                exact mul_le_mul_of_nonneg_left (hpt ω') (P.prob_nonneg ω'))) (inv_nonneg.mpr hZ_pos.le)
        _ = B := by rw [← Finset.sum_mul, ← mul_assoc, inv_mul_cancel₀ hZ, one_mul]
  exact ⟨h1, le_trans (norm_sub_le _ _) (by linarith [hpt ω])⟩

/-- Single-step expectation marginalization on a product space over `Srest`. -/
theorem sum_restCoords_marginal {Coord : Type*} [Fintype Coord] [DecidableEq Coord]
    {Val : Coord → Type*} [∀ c, Fintype (Val c)]
    {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (P : Replay.FiniteProductSpace Coord Val) (Srest A : Finset Coord) (hA : A ⊆ Srest)
    (f : ((c : {c // c ∈ Srest}) → Val c.1) → E)
    (g : ((c : {c // c ∈ A}) → Val c.1) → E)
    (heq : ∀ u, f u = g (fun c => u ⟨c.1, hA c.2⟩)) :
    ∑ u : (c : {c // c ∈ Srest}) → Val c.1, (∏ c : {c // c ∈ Srest}, P.margin c.1 (u c)) • f u =
      ∑ v : (c : {c // c ∈ A}) → Val c.1, (∏ c : {c // c ∈ A}, P.margin c.1 (v c)) • g v := by
  let B := Srest \ A
  let e : ((c : {c // c ∈ A}) → Val c.1) × ((c : {c // c ∈ B}) → Val c.1) ≃
      ((c : {c // c ∈ Srest}) → Val c.1) :=
    { toFun := fun p c => if hc : c.1 ∈ A then p.1 ⟨c.1, hc⟩ else p.2 ⟨c.1, Finset.mem_sdiff.mpr ⟨c.2, hc⟩⟩
      invFun := fun u => (fun c => u ⟨c.1, hA c.2⟩, fun c => u ⟨c.1, (Finset.mem_sdiff.mp c.2).1⟩)
      left_inv := fun ⟨v, w⟩ => Prod.ext (funext fun ⟨c, hc⟩ => by simp [hc])
        (funext fun ⟨c, hc⟩ => by have hna := (Finset.mem_sdiff.mp hc).2; simp [hna])
      right_inv := fun u => funext fun ⟨c, hc⟩ => by by_cases hca : c ∈ A <;> simp [hca] }
  rw [← Fintype.sum_equiv e _ _ (fun _ => rfl), Fintype.sum_prod_type]
  let eIdx : {c // c ∈ A} ⊕ {c // c ∈ B} ≃ {c // c ∈ Srest} :=
    { toFun := Sum.elim (fun c => ⟨c.1, hA c.2⟩) (fun c => ⟨c.1, (Finset.mem_sdiff.mp c.2).1⟩)
      invFun := fun c => if hc : c.1 ∈ A then .inl ⟨c.1, hc⟩ else .inr ⟨c.1, Finset.mem_sdiff.mpr ⟨c.2, hc⟩⟩
      left_inv := fun s => by cases s with | inl c => simp [c.2] | inr c => simp [(Finset.mem_sdiff.mp c.2).2]
      right_inv := fun c => by by_cases hca : c.1 ∈ A <;> simp [hca] }
  have hprod : ∀ v w, ∏ c : {c // c ∈ Srest}, P.margin c.1 (e (v, w) c) =
      (∏ c : {c // c ∈ A}, P.margin c.1 (v c)) * (∏ c : {c // c ∈ B}, P.margin c.1 (w c)) := fun v w => by
    rw [← Fintype.prod_equiv eIdx _ _ (fun _ => rfl), Fintype.prod_sum_type]
    exact congrArg₂ (· * ·) (Finset.prod_congr rfl fun c _ => by simp [eIdx, e, c.2])
      (Finset.prod_congr rfl fun c _ => by simp [eIdx, e, (Finset.mem_sdiff.mp c.2).2])
  have hB_one : ∑ w : (c : {c // c ∈ B}) → Val c.1, ∏ c : {c // c ∈ B}, P.margin c.1 (w c) = 1 := by
    rw [← Fintype.prod_sum]; exact Finset.prod_eq_one fun c _ => P.margin_sum_one c.1
  refine Finset.sum_congr rfl fun v _ => ?_
  have hf_eq : ∀ w, f (e (v, w)) = g v := fun w => by rw [heq]; congr 1; funext ⟨c, hc⟩; simp [e, hc]
  simp_rw [hf_eq, hprod, ← Finset.sum_smul, ← Finset.mul_sum, hB_one, mul_one]

/-- Specialization of `sum_restCoords_marginal` to a single coordinate `c₀ ∈ Srest`. -/
lemma sum_restCoords_single {Coord : Type*} [Fintype Coord] [DecidableEq Coord]
    {Val : Coord → Type*} [∀ c, Fintype (Val c)]
    {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (P : Replay.FiniteProductSpace Coord Val) (Srest : Finset Coord) {c₀ : Coord} (hc₀ : c₀ ∈ Srest)
    (f : ((c : {c // c ∈ Srest}) → Val c.1) → E) (g : Val c₀ → E)
    (heq : ∀ u, f u = g (u ⟨c₀, hc₀⟩)) :
    ∑ u : (c : {c // c ∈ Srest}) → Val c.1, (∏ c : {c // c ∈ Srest}, P.margin c.1 (u c)) • f u =
      ∑ b : Val c₀, P.margin c₀ b • g b := by
  rw [sum_restCoords_marginal P Srest {c₀} (Finset.singleton_subset_iff.mpr hc₀) f
    (fun v => g (v ⟨c₀, Finset.mem_singleton_self c₀⟩)) heq]
  let e1 : Val c₀ ≃ ((c : {c // c ∈ ({c₀} : Finset Coord)}) → Val c.1) :=
    { toFun := fun b c => (Finset.mem_singleton.mp c.2).symm ▸ b
      invFun := fun v => v ⟨c₀, Finset.mem_singleton_self c₀⟩
      left_inv := fun _ => rfl
      right_inv := fun v => funext fun ⟨c, hc⟩ => by obtain rfl := Finset.mem_singleton.mp hc; rfl }
  rw [← Fintype.sum_equiv e1 _ _ (fun _ => rfl)]
  refine Finset.sum_congr rfl fun b _ => ?_
  have huniv : (Finset.univ : Finset {c // c ∈ ({c₀} : Finset Coord)}) = {⟨c₀, Finset.mem_singleton_self c₀⟩} := by
    ext ⟨c, hc⟩; simp only [Finset.mem_univ, Finset.mem_singleton, Subtype.mk.injEq, true_iff]
    exact Finset.mem_singleton.mp hc
  rw [huniv, Finset.prod_singleton]; rfl

/-- Specialization of `sum_restCoords_marginal` to a constant function `f u = val`. -/
lemma sum_restCoords_const {Coord : Type*} [Fintype Coord] [DecidableEq Coord]
    {Val : Coord → Type*} [∀ c, Fintype (Val c)]
    {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (P : Replay.FiniteProductSpace Coord Val) (Srest : Finset Coord) (val : E) :
    ∑ u : (c : {c // c ∈ Srest}) → Val c.1, (∏ c : {c // c ∈ Srest}, P.margin c.1 (u c)) • val = val := by
  rw [← Finset.sum_smul, ← Fintype.prod_sum, Finset.prod_eq_one (fun c _ => P.margin_sum_one c.1), one_smul]

end ExecutionInvariantsAndAnalyticBounds

/-!
================================================================================
## Section 2: Single-Slot `γ`/`c` Moments & Late-Reversal BFS Cascade Moments
================================================================================
-/

section SingleSlotAndCascadeMoments

variable {P : ScaleParams} {H : HorizonConfig P} {s l : ℕ}

/-! ### 2A. Elementary Report-Magnitude & Single-Slot `γ`/`c` Moment Bounds -/

lemma sqrt_sub_sqrt_le_sqrt_sub {a b : ℝ} (hb : 0 ≤ b) (hba : b ≤ a) :
    Real.sqrt a - Real.sqrt b ≤ Real.sqrt (a - b) := by
  have h1 : 0 ≤ Real.sqrt a - Real.sqrt b := sub_nonneg.mpr (Real.sqrt_le_sqrt hba)
  refine le_of_sq_le_sq ?_ (Real.sqrt_nonneg _)
  rw [Real.sq_sqrt (sub_nonneg.mpr hba)]
  nlinarith [Real.sq_sqrt (le_trans hb hba), Real.sq_sqrt hb,
    mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hba) (Real.sqrt_nonneg b)]

lemma reportMag_le_lam (H : HorizonConfig P) (k : ℕ) :
    Replay.reportMag P.σ P.q H.m k ≤ H.lam := by
  unfold Replay.reportMag HorizonConfig.lam
  apply Real.sqrt_le_sqrt
  have hq : 1 - P.q ^ k ≤ 1 := by linarith [pow_nonneg P.hq0.le k]
  nlinarith [Replay.lambdaSq_nonneg (σ := P.σ) P.hq0 P.hq_lt1 H.hm_pos]

lemma sigma_le_lam (H : HorizonConfig P) : P.σ ≤ H.lam := by
  unfold HorizonConfig.lam
  conv_lhs => rw [← Real.sqrt_sq P.hσ0.le]
  exact Real.sqrt_le_sqrt (Replay.lambdaSq_ge_sq (σ := P.σ) P.hq0 P.hq_lt1 H.hm_pos)

lemma lam_le_one (H : HorizonConfig P) : H.lam ≤ 1 := by
  unfold HorizonConfig.lam
  rw [← Real.sqrt_one]
  exact Real.sqrt_le_sqrt (by simpa [Replay.clockM_zero] using H.ht0_le1)

lemma reportMag_terminal_diff_le (T : TileConfig P H s l) {k : ℕ} (hk : k = s ∨ k = s + 1) :
    |P.σ - Replay.reportMag P.σ P.q H.m k| ≤ Real.sqrt T.t := by
  have hkm : k ≤ H.m := by have := T.hs_lt; omega
  have hsk : s ≤ k := by omega
  have hlam_nn := Replay.lambdaSq_nonneg (σ := P.σ) P.hq0 P.hq_lt1 H.hm_pos
  have hqm_le_qk : P.q ^ H.m ≤ P.q ^ k := pow_le_pow_of_le_one P.hq0.le P.hq_lt1.le hkm
  have hqk_le_qs : P.q ^ k ≤ P.q ^ s := pow_le_pow_of_le_one P.hq0.le P.hq_lt1.le hsk
  have hmag_sq : (Replay.reportMag P.σ P.q H.m k) ^ 2 = Replay.lambdaSq P.σ P.q H.m * (1 - P.q ^ k) :=
    Replay.reportMag_sq P.hq0 P.hq_lt1 H.hm_pos k
  have hsig_sq : P.σ ^ 2 = Replay.lambdaSq P.σ P.q H.m * (1 - P.q ^ H.m) := by
    unfold Replay.lambdaSq; field_simp [(Replay.one_sub_pow_pos P.hq0 P.hq_lt1 H.hm_pos).ne']
  have hle : Replay.reportMag P.σ P.q H.m k ≤ P.σ := by
    conv_rhs => rw [← Real.sqrt_sq P.hσ0.le]
    conv_lhs => rw [← Real.sqrt_sq (Replay.reportMag_nonneg P.σ P.q H.m k)]
    exact Real.sqrt_le_sqrt (by rw [hmag_sq, hsig_sq]; nlinarith)
  rw [abs_of_nonneg (sub_nonneg.mpr hle)]
  have hdiff_le : P.σ ^ 2 - (Replay.reportMag P.σ P.q H.m k) ^ 2 ≤ T.t := by
    rw [hsig_sq, hmag_sq]; unfold TileConfig.t HorizonConfig.clock Replay.clockM
    nlinarith [pow_nonneg P.hq0.le H.m]
  calc P.σ - Replay.reportMag P.σ P.q H.m k
      = Real.sqrt (P.σ ^ 2) - Real.sqrt ((Replay.reportMag P.σ P.q H.m k) ^ 2) := by
          rw [Real.sqrt_sq P.hσ0.le, Real.sqrt_sq (Replay.reportMag_nonneg _ _ _ _)]
    _ ≤ Real.sqrt (P.σ ^ 2 - (Replay.reportMag P.σ P.q H.m k) ^ 2) :=
          sqrt_sub_sqrt_le_sqrt_sub (sq_nonneg _) (by rw [hmag_sq, hsig_sq]; nlinarith)
    _ ≤ Real.sqrt T.t := Real.sqrt_le_sqrt hdiff_le

lemma s_eq_zero_not_isLate (T : TileConfig P H s l) (hs0 : s = 0) : T.isLate = false := by
  subst hs0; unfold TileConfig.isLate; simp only [decide_eq_false_iff_not, not_lt]
  have hlam : H.lam = Real.sqrt T.t := by
    unfold HorizonConfig.lam TileConfig.t HorizonConfig.clock; rw [Replay.clockM_zero]
  rw [hlam, Real.sqrt_eq_rpow]
  exact Real.rpow_le_rpow_of_exponent_ge T.t_pos T.t_le_one (by unfold Freedman.aPar; norm_num)

lemma signVal_xor_eq (s0 b : Bool) :
    Anderson3D.signVal (xor s0 b) = if b then -Anderson3D.signVal s0 else Anderson3D.signVal s0 := by
  cases s0 <;> cases b <;> simp [Anderson3D.signVal]

lemma signVal_sq_eq_one (b : Bool) : (Anderson3D.signVal b) ^ 2 = 1 := by
  cases b <;> simp [Anderson3D.signVal]

/-- Sharp bounds on the coupled single-slot step `Δ b`:
1. Always `|Δ b| ≤ 2 * H.lam ≤ 2`.
2. Whenever `¬(T.isLate = true ∧ 1 ≤ s ∧ b = true)` and `T.t ^ (1 - 2 * aPar) ≤ 1/2`,
   `|Δ b| ≤ 2 * T.t ^ Freedman.aPar`. -/
lemma coupled_delta_bounds (T : TileConfig P H s l) (curSign : Bool) (b : Bool)
    (ht_small : T.t ^ (1 - 2 * Freedman.aPar) ≤ 1 / 2) :
    let s0 := Anderson3D.signVal curSign
    let Δ := Replay.reportVal P.σ P.q H.m (s + 1) (if b then -s0 else s0) - Replay.reportVal P.σ P.q H.m s s0
    |Δ| ≤ 2 * H.lam ∧
    (¬(T.isLate = true ∧ 1 ≤ s ∧ b = true) → |Δ| ≤ 2 * T.t ^ Freedman.aPar) := by
  intro s0 Δ
  have hs0_abs : |s0| = 1 := by cases curSign <;> simp [s0, Anderson3D.signVal]
  have hsb_abs : |(if b then -s0 else s0)| = 1 := by cases b <;> simp [hs0_abs]
  have h1 : |Δ| ≤ 2 * H.lam := by
    have ha1 : |Replay.reportVal P.σ P.q H.m (s + 1) (if b then -s0 else s0)| ≤ H.lam := by
      unfold Replay.reportVal; rw [abs_mul, hsb_abs, one_mul, abs_of_nonneg (Replay.reportMag_nonneg _ _ _ _)]
      exact reportMag_le_lam H (s + 1)
    have ha0 : |Replay.reportVal P.σ P.q H.m s s0| ≤ H.lam := by
      unfold Replay.reportVal; rw [abs_mul, hs0_abs, one_mul, abs_of_nonneg (Replay.reportMag_nonneg _ _ _ _)]
      exact reportMag_le_lam H s
    linarith [abs_sub (Replay.reportVal P.σ P.q H.m (s + 1) (if b then -s0 else s0)) (Replay.reportVal P.σ P.q H.m s s0)]
  refine ⟨h1, fun hnot => ?_⟩
  by_cases hlate : T.isLate = true
  · have hs1 : 1 ≤ s := by
      by_contra h0; push Not at h0
      have := s_eq_zero_not_isLate T (by omega); rw [hlate] at this; exact Bool.noConfusion this
    have hb : b = false := by cases b with | false => rfl | true => exact absurd ⟨hlate, hs1, rfl⟩ hnot
    subst hb
    have hlam_gt : T.t ^ Freedman.aPar < H.lam := of_decide_eq_true hlate
    have ht0 := T.t_pos; have ht1 := T.t_le_one
    have hΔ_eq : |Δ| = Replay.reportMag P.σ P.q H.m (s + 1) - Replay.reportMag P.σ P.q H.m s := by
      have hsub : Δ = s0 * (Replay.reportMag P.σ P.q H.m (s + 1) - Replay.reportMag P.σ P.q H.m s) := by
        dsimp only [Δ, Replay.reportVal]; simp only [Bool.false_eq_true, ↓reduceIte]; ring
      rw [hsub, abs_mul, hs0_abs, one_mul, abs_of_nonneg]
      apply sub_nonneg.mpr; unfold Replay.reportMag; apply Real.sqrt_le_sqrt
      have := Replay.one_sub_pow_lt_succ P.hq0 P.hq_lt1 s
      nlinarith [Replay.lambdaSq_nonneg (σ := P.σ) P.hq0 P.hq_lt1 H.hm_pos]
    have hsq_diff : (Replay.reportMag P.σ P.q H.m (s + 1)) ^ 2 - (Replay.reportMag P.σ P.q H.m s) ^ 2 = P.w * T.t := by
      rw [Replay.reportMag_sq P.hq0 P.hq_lt1 H.hm_pos (s + 1), Replay.reportMag_sq P.hq0 P.hq_lt1 H.hm_pos s, pow_succ]
      unfold ScaleParams.w TileConfig.t HorizonConfig.clock Replay.clockM; ring
    have hmag_ge : H.lam / Real.sqrt 2 ≤ Replay.reportMag P.σ P.q H.m (s + 1) := by
      have hlam2_gt : T.t ^ (2 * Freedman.aPar) < H.lam ^ 2 := by
        have := pow_lt_pow_left₀ hlam_gt (Real.rpow_nonneg ht0.le _) (by norm_num : 2 ≠ 0)
        rwa [← Real.rpow_natCast (T.t ^ Freedman.aPar) 2, ← Real.rpow_mul ht0.le,
          show Freedman.aPar * (2 : ℕ) = 2 * Freedman.aPar by push_cast; ring] at this
      have ht_le_half : T.t ≤ H.lam ^ 2 / 2 := by
        have h1 : T.t = T.t ^ (2 * Freedman.aPar) * T.t ^ (1 - 2 * Freedman.aPar) := by
          rw [← Real.rpow_add ht0, show 2 * Freedman.aPar + (1 - 2 * Freedman.aPar) = 1 by ring, Real.rpow_one]
        nlinarith [Real.rpow_pos_of_pos ht0 (1 - 2 * Freedman.aPar)]
      have hsq_ge : H.lam ^ 2 / 2 ≤ (Replay.reportMag P.σ P.q H.m (s + 1)) ^ 2 := by
        rw [Replay.reportMag_sq P.hq0 P.hq_lt1 H.hm_pos (s + 1), ← H.lam_sq]
        have hqt : H.lam ^ 2 * P.q ^ (s + 1) ≤ T.t := by
          rw [H.lam_sq]; unfold TileConfig.t HorizonConfig.clock Replay.clockM
          exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one P.hq0.le P.hq_lt1.le (Nat.le_succ s))
            (Replay.lambdaSq_nonneg (σ := P.σ) P.hq0 P.hq_lt1 H.hm_pos)
        linarith
      refine le_of_sq_le_sq ?_ (Replay.reportMag_nonneg _ _ _ _)
      rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; exact hsq_ge
    have hlam_pos : 0 < H.lam := lt_trans (Real.rpow_pos_of_pos ht0 _) hlam_gt
    have hsq2_pos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)
    have hden_pos : 0 < Replay.reportMag P.σ P.q H.m (s + 1) + Replay.reportMag P.σ P.q H.m s :=
      lt_of_lt_of_le (div_pos hlam_pos hsq2_pos)
        (by linarith [Replay.reportMag_nonneg P.σ P.q H.m s])
    have hdiv : |Δ| = P.w * T.t / (Replay.reportMag P.σ P.q H.m (s + 1) + Replay.reportMag P.σ P.q H.m s) := by
      rw [hΔ_eq, eq_div_iff hden_pos.ne']; linarith [hsq_diff]
    have hle1 : |Δ| ≤ Real.sqrt 2 * T.t ^ (1 - Freedman.aPar) := by
      rw [hdiv]
      calc P.w * T.t / (Replay.reportMag P.σ P.q H.m (s + 1) + Replay.reportMag P.σ P.q H.m s)
          ≤ T.t / (H.lam / Real.sqrt 2) :=
            div_le_div₀ ht0.le (by nlinarith [P.hw_lt_quarter]) (div_pos hlam_pos hsq2_pos)
              (by linarith [Replay.reportMag_nonneg P.σ P.q H.m s])
        _ = Real.sqrt 2 * (T.t / H.lam) := by rw [div_div_eq_mul_div, mul_comm, mul_div_assoc]
        _ ≤ Real.sqrt 2 * (T.t / T.t ^ Freedman.aPar) :=
            mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left ht0.le (Real.rpow_pos_of_pos ht0 _) hlam_gt.le) (Real.sqrt_nonneg _)
        _ = Real.sqrt 2 * T.t ^ (1 - Freedman.aPar) := by
            rw [Real.rpow_sub ht0, Real.rpow_one]
    have hr2 : Real.sqrt 2 ≤ 2 := by rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]; exact Real.sqrt_le_sqrt (by norm_num)
    have hpow := Real.rpow_le_rpow_of_exponent_ge ht0 ht1 (by unfold Freedman.aPar; norm_num : Freedman.aPar ≤ 1 - Freedman.aPar)
    exact le_trans hle1 (mul_le_mul hr2 hpow (Real.rpow_nonneg ht0.le _) (by norm_num))
  · have hlam_le : H.lam ≤ T.t ^ Freedman.aPar := by
      unfold TileConfig.isLate at hlate; simp only [decide_eq_true_eq, not_lt] at hlate; exact hlate
    linarith

/-- Unified idealized single-slot coefficient `γ` at active remaining slot `x` (auxiliary or coupled). -/
def slotGamma (T : TileConfig P H s l) (st : TileExecState P H T) (x : Torus3D H.L) (ξ f_next : Bool) : ℂ :=
  if (st.curSt.site x).kind = .auxiliary ∨ T.allAux = true then
    (auxSlotUpdate P T.t (st.curSt.site x) ξ (st.fullG x x)).2.2
  else
    let Δ := (coupledSlotUpdate P H s (st.curSt.site x) (st.savedSign x) f_next).2.2.1
    (Δ : ℂ) / (1 + (Δ : ℂ) * tileDiagU T st x)

/-- Normalized single-slot port coefficient `c = γ / √(w t)`. -/
def slotC (T : TileConfig P H s l) (st : TileExecState P H T) (x : Torus3D H.L) (ξ f_next : Bool) : ℂ :=
  slotGamma T st x ξ f_next / ((Real.sqrt (P.w * T.t) : ℝ) : ℂ)

/-- `w`-independent single-slot `γ`-moment constants depending ONLY on `(C_pre, C_r, c_A)`. -/
def slotGammaMeanConst (C_pre C_r c_A : ℝ) : ℝ :=
  max 2 (1 + (C_r / c_A) ^ 2 * C_pre + 2 * (1 + C_r / c_A) ^ 3 * C_pre ^ 2)

def slotGammaSecConst (C_pre C_r c_A : ℝ) : ℝ :=
  max 24 ((C_r / c_A) ^ 2 + 12 * (1 + C_r / c_A) ^ 3 * C_pre)

def slotGammaFourthConst (C_r c_A : ℝ) : ℝ :=
  max 64 (16 * (1 + C_r / c_A) ^ 4)

def slotGammaMaxConst (C_r c_A : ℝ) : ℝ :=
  max 4 (2 * (1 + C_r / c_A))

private lemma tile_slot_gamma_aux_moments {A_pass C_pre : ℝ} {T : TileConfig P H s l} {st : TileExecState P H T}
    (hpre : TilePrestateCond P H T A_pass C_pre st)
    (ht_aux : (1 + P.C_r / P.c_A) * C_pre * Real.sqrt T.t ≤ 1 / 2)
    {x : Torus3D H.L} (hx_rem : x ∈ st.remSlots) (hx_act : x ∈ st.curSt.activeSet)
    (haux : (st.curSt.site x).kind = .auxiliary ∨ T.allAux = true) :
    let C₁ := slotGammaMeanConst C_pre P.C_r P.c_A
    let C₂ := slotGammaSecConst C_pre P.C_r P.c_A
    let C₄ := slotGammaFourthConst P.C_r P.c_A
    let C_m := slotGammaMaxConst P.C_r P.c_A
    let γ := slotGamma T st x
    let avg : (Bool → Bool → ℂ) → ℂ := fun g =>
      ((1 / 2 : ℝ) : ℂ) * ∑ ξ : Bool, ∑ f : Bool, ((Replay.flipStepWeight P.q s f : ℝ) : ℂ) * g ξ f
    let avgR : (Bool → Bool → ℝ) → ℝ := fun g =>
      (1 / 2 : ℝ) * ∑ ξ : Bool, ∑ f : Bool, Replay.flipStepWeight P.q s f * g ξ f
    (∀ ξ : Bool, 1 + (((Anderson3D.signVal ξ * Real.sqrt (P.w * T.t) : ℝ) : ℂ) +
        ((P.w * T.t : ℝ) : ℂ) * (st.curSt.site x).rExact / ((st.curSt.site x).ℓ : ℂ)) *
        tilePhysW T st x x ≠ 0) ∧
    ‖avg γ‖ ≤ C₁ * (P.w * T.t) * (‖tileDiagU T st x‖ + Real.sqrt T.t) ∧
    ‖avg (fun ξ f => (γ ξ f) ^ 2) - ((P.w * T.t : ℝ) : ℂ)‖ ≤ C₂ * (P.w * T.t) * (‖tileDiagU T st x‖ + Real.sqrt T.t) ∧
    |avgR (fun ξ f => ‖γ ξ f‖ ^ 2) - P.w * T.t| ≤ C₂ * (P.w * T.t) * (‖tileDiagU T st x‖ + Real.sqrt T.t) ∧
    avgR (fun ξ f => ‖γ ξ f‖ ^ 4) ≤ C₄ * (P.w * T.t) * H.lam ^ 2 ∧
    (∀ ξ f, ‖γ ξ f‖ ≤ C_m * H.lam) ∧
    (∀ ξ f, ‖γ ξ f‖ ≤ C_m * T.t ^ Freedman.aPar) := by
  intro C₁ C₂ C₄ C_m γ avg avgR
  have ht0 := T.t_pos; have ht1 := T.t_le_one
  have hw0 := P.hw_pos; have hw1 : P.w ≤ 1 := by linarith [P.hw_lt_quarter]
  have hcA := P.hcA_pos; have hCr : 0 < P.C_r := lt_of_lt_of_le P.hcr_pos P.hcr_le
  have hC0 : 0 < C_pre := lt_of_lt_of_le zero_lt_one hpre.hC_ge1
  have hlam_nn : 0 ≤ H.lam := Real.sqrt_nonneg _
  have ht_lam : T.t ≤ H.lam ^ 2 := by
    rw [H.lam_sq]; unfold TileConfig.t HorizonConfig.clock Replay.clockM
    have := pow_le_one₀ P.hq0.le P.hq_lt1.le (n := s)
    nlinarith [Replay.lambdaSq_nonneg (σ := P.σ) P.hq0 P.hq_lt1 H.hm_pos]
  have hwt_pos : 0 < P.w * T.t := mul_pos hw0 ht0
  have hfl_sum : ∑ f : Bool, Replay.flipStepWeight P.q s f = 1 := Replay.flipStepWeight_sum P.q s
  have hfl_sumC : ∑ f : Bool, ((Replay.flipStepWeight P.q s f : ℝ) : ℂ) = 1 := by exact_mod_cast hfl_sum
  have hkind_aux : (st.curSt.site x).kind = .auxiliary := haux.elim id (fun ha => hpre.hallAux_kind ha x hx_rem hx_act)
  have hnot_coup : (st.curSt.site x).kind ≠ .coupled := by rw [hkind_aux]; decide
  have hell_lo : P.c_A ≤ (st.curSt.site x).ℓ := (hpre.hell_bounds x hx_act hkind_aux).1
  have hell_pos : 0 < (st.curSt.site x).ℓ := lt_of_lt_of_le hcA hell_lo
  have hAx_eq : st.sqrtA x * st.sqrtA x = ((st.curSt.site x).ℓ : ℂ) := by simpa [tileSiteA, hnot_coup] using hpre.hsqA x hx_act
  have hWxx_eq : tilePhysW T st x x = ((st.curSt.site x).ℓ : ℂ) * st.fullG x x := by
    unfold tilePhysW TrialUpdates.physW; simp only [hnot_coup, decide_false, Bool.false_eq_true, and_false, ↓reduceIte, sub_zero]
    rw [mul_right_comm, hAx_eq]
  have hUx_eq : tileDiagU T st x = tilePhysW T st x x - (st.curSt.site x).rExact / ((st.curSt.site x).ℓ : ℂ) := by
    simp [tileDiagU, hnot_coup, Replay.U_aux, hWxx_eq]
  have hCW : ‖tilePhysW T st x x‖ ≤ C_pre := by
    have := hpre.hW_decay x hx_act x hx_act; rwa [torusSpatialWeight_self, one_mul] at this
  have hCr_div : ‖(st.curSt.site x).rExact / ((st.curSt.site x).ℓ : ℂ)‖ ≤ P.C_r / P.c_A := by
    rw [norm_div, Complex.norm_of_nonneg hell_pos.le]
    exact div_le_div₀ hCr.le (hpre.hr_bounds x hx_act).2 hcA hell_lo
  have hv_le : ∀ ξ : Bool, ‖(((Anderson3D.signVal ξ * Real.sqrt (P.w * T.t) : ℝ) : ℂ) +
      ((P.w * T.t : ℝ) : ℂ) * ((st.curSt.site x).rExact / ((st.curSt.site x).ℓ : ℂ)))‖ ≤
      (1 + P.C_r / P.c_A) * Real.sqrt (P.w * T.t) := fun ξ => by
    have hs1 : ‖((Anderson3D.signVal ξ * Real.sqrt (P.w * T.t) : ℝ) : ℂ)‖ = Real.sqrt (P.w * T.t) := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
      cases ξ <;> simp [Anderson3D.signVal]
    have hsq_le1 : Real.sqrt (P.w * T.t) ≤ 1 := (Real.sqrt_le_sqrt (by nlinarith)).trans_eq Real.sqrt_one
    have hwt_sq : P.w * T.t ≤ Real.sqrt (P.w * T.t) := by
      calc P.w * T.t = Real.sqrt (P.w * T.t) * Real.sqrt (P.w * T.t) := (Real.mul_self_sqrt hwt_pos.le).symm
        _ ≤ 1 * Real.sqrt (P.w * T.t) := mul_le_mul_of_nonneg_right hsq_le1 (Real.sqrt_nonneg _)
        _ = Real.sqrt (P.w * T.t) := one_mul _
    have hs2 : ‖((P.w * T.t : ℝ) : ℂ) * ((st.curSt.site x).rExact / ((st.curSt.site x).ℓ : ℂ))‖ ≤
        (P.C_r / P.c_A) * Real.sqrt (P.w * T.t) := by
      rw [norm_mul, Complex.norm_of_nonneg hwt_pos.le]
      have := mul_le_mul hwt_sq hCr_div (norm_nonneg _) (Real.sqrt_nonneg _); linarith
    linarith [norm_add_le (((Anderson3D.signVal ξ * Real.sqrt (P.w * T.t) : ℝ) : ℂ))
      (((P.w * T.t : ℝ) : ℂ) * ((st.curSt.site x).rExact / ((st.curSt.site x).ℓ : ℂ)))]
  have hprod_half : ∀ ξ : Bool, ‖((((Anderson3D.signVal ξ * Real.sqrt (P.w * T.t) : ℝ) : ℂ) +
      ((P.w * T.t : ℝ) : ℂ) * (st.curSt.site x).rExact / ((st.curSt.site x).ℓ : ℂ)) * tilePhysW T st x x)‖ ≤ 1 / 2 := fun ξ => by
    rw [mul_div_assoc, norm_mul]
    have hsq_t : Real.sqrt (P.w * T.t) ≤ Real.sqrt T.t := Real.sqrt_le_sqrt (by nlinarith)
    calc _ ≤ ((1 + P.C_r / P.c_A) * Real.sqrt (P.w * T.t)) * C_pre := mul_le_mul (hv_le ξ) hCW (norm_nonneg _) (by positivity)
      _ ≤ (1 + P.C_r / P.c_A) * C_pre * Real.sqrt T.t := by nlinarith [show 0 ≤ (1 + P.C_r / P.c_A) * C_pre by positivity]
      _ ≤ 1 / 2 := ht_aux
  have hden_half : ∀ ξ : Bool, (1 / 2 : ℝ) ≤ ‖1 + (((Anderson3D.signVal ξ * Real.sqrt (P.w * T.t) : ℝ) : ℂ) +
      ((P.w * T.t : ℝ) : ℂ) * (st.curSt.site x).rExact / ((st.curSt.site x).ℓ : ℂ)) * tilePhysW T st x x‖ := fun ξ => by
    set z := (((Anderson3D.signVal ξ * Real.sqrt (P.w * T.t) : ℝ) : ℂ) +
      ((P.w * T.t : ℝ) : ℂ) * (st.curSt.site x).rExact / ((st.curSt.site x).ℓ : ℂ)) * tilePhysW T st x x
    have htri := norm_add_le (1 + z) (-z)
    rw [add_neg_cancel_right, norm_one, norm_neg] at htri; linarith [hprod_half ξ]
  obtain ⟨hm1, hm2, hm3, hm4⟩ := TrialUpdates.aux_gamma_moments (tilePhysW T st x x) (st.curSt.site x).rExact
    (ell := (st.curSt.site x).ℓ) (w := P.w) (t := T.t) (lam := H.lam)
    (C_r := P.C_r / P.c_A) (C_W := C_pre) (c₀ := 1 / 2)
    hw0 hw1 ht0 ht1 ht_lam hlam_nn hCr_div (by positivity) hCW hC0.le (by norm_num)
    (fun b => by simpa only [Anderson3D.signVal, mul_div_assoc] using hden_half b)
    (fun b => by simpa only [Anderson3D.signVal, mul_div_assoc] using (hprod_half b).trans (by norm_num))
  let gAux : Bool → ℂ := fun ξ =>
    let v : ℂ := (((if ξ then (1 : ℝ) else -1) * Real.sqrt (P.w * T.t) : ℝ) : ℂ) +
      ((P.w * T.t : ℝ) : ℂ) * ((st.curSt.site x).rExact / ((st.curSt.site x).ℓ : ℂ))
    v / (1 + v * tilePhysW T st x x)
  have hγ_eq : ∀ ξ f, γ ξ f = gAux ξ := fun ξ f => by
    simp only [γ, slotGamma, haux, ↓reduceIte, auxSlotUpdate, Anderson3D.signVal, hWxx_eq, mul_div_assoc, gAux]
  have havg_col : ∀ g : Bool → ℂ, avg (fun ξ _ => g ξ) = (1 / 2 : ℂ) * (g true + g false) := fun g => by
    dsimp only [avg]; simp_rw [← Finset.sum_mul, hfl_sumC, one_mul]; rw [Fintype.sum_bool]; push_cast; ring
  have havgR_col : ∀ g : Bool → ℝ, avgR (fun ξ _ => g ξ) = (1 / 2 : ℝ) * (g true + g false) := fun g => by
    dsimp only [avgR]; simp_rw [← Finset.sum_mul, hfl_sum, one_mul]; rw [Fintype.sum_bool]
  have hC1_ge : 1 + (P.C_r / P.c_A) ^ 2 * C_pre + 2 * (1 + P.C_r / P.c_A) ^ 3 * C_pre ^ 2 ≤ C₁ := le_max_right _ _
  have hC2_ge : (P.C_r / P.c_A) ^ 2 + 12 * (1 + P.C_r / P.c_A) ^ 3 * C_pre ≤ C₂ := le_max_right _ _
  have hC2_nn : 0 ≤ C₂ := le_trans (by norm_num) (le_max_left _ _)
  have hC4_ge : 16 * (1 + P.C_r / P.c_A) ^ 4 ≤ C₄ := le_max_right _ _
  have h1 : ‖avg γ‖ ≤ C₁ * (P.w * T.t) * (‖tileDiagU T st x‖ + Real.sqrt T.t) := by
    have heq : avg γ = (1 / 2 : ℂ) * (gAux true + gAux false) := by
      rw [← havg_col gAux]; dsimp only [avg]; congr 1
      refine Finset.sum_congr rfl fun ξ _ => Finset.sum_congr rfl fun f _ => by rw [hγ_eq ξ f]
    rw [heq]; rw [← hUx_eq] at hm1
    have hge1 : (1 : ℝ) ≤ C₁ := le_trans (by norm_num) (le_max_left _ _)
    have hcoef : (P.C_r / P.c_A) ^ 2 * C_pre + (1 + P.C_r / P.c_A) ^ 3 * C_pre ^ 2 / (1 / 2 : ℝ) ≤ C₁ := by
      rw [show (1 + P.C_r / P.c_A) ^ 3 * C_pre ^ 2 / (1 / 2 : ℝ) = 2 * (1 + P.C_r / P.c_A) ^ 3 * C_pre ^ 2 by ring]; linarith
    have hle_inner : ‖tileDiagU T st x‖ + ((P.C_r / P.c_A) ^ 2 * C_pre + (1 + P.C_r / P.c_A) ^ 3 * C_pre ^ 2 / (1 / 2 : ℝ)) * Real.sqrt T.t ≤
        C₁ * (‖tileDiagU T st x‖ + Real.sqrt T.t) := by nlinarith [norm_nonneg (tileDiagU T st x), Real.sqrt_nonneg T.t]
    exact le_trans hm1 (by
      rw [show C₁ * (P.w * T.t) * (‖tileDiagU T st x‖ + Real.sqrt T.t) = P.w * T.t * (C₁ * (‖tileDiagU T st x‖ + Real.sqrt T.t)) by ring]
      exact mul_le_mul_of_nonneg_left hle_inner hwt_pos.le)
  have h2_rhs : P.w * T.t * ((P.C_r / P.c_A) ^ 2 + 3 * (1 + P.C_r / P.c_A) ^ 3 * C_pre / (1 / 2 : ℝ) ^ 2) * Real.sqrt T.t ≤
      C₂ * (P.w * T.t) * (‖tileDiagU T st x‖ + Real.sqrt T.t) := by
    have hcoef : (P.C_r / P.c_A) ^ 2 + 3 * (1 + P.C_r / P.c_A) ^ 3 * C_pre / (1 / 2 : ℝ) ^ 2 ≤ C₂ := by
      rw [show 3 * (1 + P.C_r / P.c_A) ^ 3 * C_pre / (1 / 2 : ℝ) ^ 2 = 12 * (1 + P.C_r / P.c_A) ^ 3 * C_pre by ring]; exact hC2_ge
    calc P.w * T.t * ((P.C_r / P.c_A) ^ 2 + 3 * (1 + P.C_r / P.c_A) ^ 3 * C_pre / (1 / 2 : ℝ) ^ 2) * Real.sqrt T.t
        ≤ P.w * T.t * C₂ * Real.sqrt T.t :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcoef hwt_pos.le) (Real.sqrt_nonneg _)
      _ ≤ C₂ * (P.w * T.t) * (‖tileDiagU T st x‖ + Real.sqrt T.t) := by
          rw [mul_comm (P.w * T.t) C₂]
          exact mul_le_mul_of_nonneg_left (by linarith [norm_nonneg (tileDiagU T st x)]) (mul_nonneg hC2_nn hwt_pos.le)
  have h2 : ‖avg (fun ξ f => (γ ξ f) ^ 2) - ((P.w * T.t : ℝ) : ℂ)‖ ≤ C₂ * (P.w * T.t) * (‖tileDiagU T st x‖ + Real.sqrt T.t) := by
    have heq : avg (fun ξ f => (γ ξ f) ^ 2) = (1 / 2 : ℂ) * ((gAux true) ^ 2 + (gAux false) ^ 2) := by
      rw [← havg_col (fun ξ => (gAux ξ) ^ 2)]; dsimp only [avg]; congr 1
      refine Finset.sum_congr rfl fun ξ _ => Finset.sum_congr rfl fun f _ => by rw [hγ_eq ξ f]
    rw [heq]; exact le_trans hm2 h2_rhs
  have h3 : |avgR (fun ξ f => ‖γ ξ f‖ ^ 2) - P.w * T.t| ≤ C₂ * (P.w * T.t) * (‖tileDiagU T st x‖ + Real.sqrt T.t) := by
    have heq : avgR (fun ξ f => ‖γ ξ f‖ ^ 2) = (1 / 2 : ℝ) * (‖gAux true‖ ^ 2 + ‖gAux false‖ ^ 2) := by
      rw [← havgR_col (fun ξ => ‖gAux ξ‖ ^ 2)]; dsimp only [avgR]; congr 1
      refine Finset.sum_congr rfl fun ξ _ => Finset.sum_congr rfl fun f _ => by rw [hγ_eq ξ f]
    rw [heq]; exact le_trans hm3 h2_rhs
  have h4 : avgR (fun ξ f => ‖γ ξ f‖ ^ 4) ≤ C₄ * (P.w * T.t) * H.lam ^ 2 := by
    have heq : avgR (fun ξ f => ‖γ ξ f‖ ^ 4) = (1 / 2 : ℝ) * (‖gAux true‖ ^ 4 + ‖gAux false‖ ^ 4) := by
      rw [← havgR_col (fun ξ => ‖gAux ξ‖ ^ 4)]; dsimp only [avgR]; congr 1
      refine Finset.sum_congr rfl fun ξ _ => Finset.sum_congr rfl fun f _ => by rw [hγ_eq ξ f]
    rw [heq]
    have h4' : (1 / 2 : ℝ) * (‖gAux true‖ ^ 4 + ‖gAux false‖ ^ 4) ≤ (1 + P.C_r / P.c_A) ^ 4 / (1 / 2 : ℝ) ^ 4 * (P.w * T.t) * H.lam ^ 2 :=
      hm4 4 (by norm_num)
    have hcoef : (1 + P.C_r / P.c_A) ^ 4 / (1 / 2 : ℝ) ^ 4 ≤ C₄ := by
      rw [show (1 + P.C_r / P.c_A) ^ 4 / (1 / 2 : ℝ) ^ 4 = 16 * (1 + P.C_r / P.c_A) ^ 4 by ring]; exact hC4_ge
    exact le_trans h4' (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcoef hwt_pos.le) (sq_nonneg H.lam))
  have hpt_aux : ∀ ξ f, ‖γ ξ f‖ ≤ C_m * Real.sqrt T.t := fun ξ f => by
    rw [hγ_eq ξ f, norm_div]
    have hnum : ‖(((if ξ then (1 : ℝ) else -1) * Real.sqrt (P.w * T.t) : ℝ) : ℂ) +
        ((P.w * T.t : ℝ) : ℂ) * ((st.curSt.site x).rExact / ((st.curSt.site x).ℓ : ℂ))‖ ≤
        (1 + P.C_r / P.c_A) * Real.sqrt T.t :=
      (hv_le ξ).trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by nlinarith)) (by positivity))
    have hden := hden_half ξ; rw [mul_div_assoc] at hden
    calc _ ≤ ((1 + P.C_r / P.c_A) * Real.sqrt T.t) / (1 / 2 : ℝ) :=
          div_le_div₀ (by positivity) hnum (by norm_num) (by simpa only [Anderson3D.signVal] using hden)
      _ = 2 * (1 + P.C_r / P.c_A) * Real.sqrt T.t := by ring
      _ ≤ C_m * Real.sqrt T.t := mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.sqrt_nonneg _)
  have hrt_lam : Real.sqrt T.t ≤ H.lam := (Real.sqrt_le_sqrt ht_lam).trans_eq (Real.sqrt_sq hlam_nn)
  have hrt_a : Real.sqrt T.t ≤ T.t ^ Freedman.aPar := by
    rw [Real.sqrt_eq_rpow]; exact Real.rpow_le_rpow_of_exponent_ge ht0 ht1 (by unfold Freedman.aPar; norm_num)
  exact ⟨fun ξ => norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) (hden_half ξ)), h1, h2, h3, h4,
    fun ξ f => (hpt_aux ξ f).trans (mul_le_mul_of_nonneg_left hrt_lam (le_trans (by norm_num) (le_max_left _ _))),
    fun ξ f => (hpt_aux ξ f).trans (mul_le_mul_of_nonneg_left hrt_a (le_trans (by norm_num) (le_max_left _ _)))⟩

private lemma tile_slot_gamma_coupled_moments {A_pass C_pre : ℝ} {T : TileConfig P H s l} {st : TileExecState P H T}
    (hpre : TilePrestateCond P H T A_pass C_pre st)
    (ht_small : T.t ^ (1 - 2 * Freedman.aPar) ≤ 1 / 2)
    (ht_U : 2 * C_pre * T.t ^ Freedman.aStarPar ≤ 1 / 2)
    (hlam_r : 2 * P.C_r * H.lam ≤ 1 / 2)
    {x : Torus3D H.L} (hx_rem : x ∈ st.remSlots) (hx_act : x ∈ st.curSt.activeSet)
    (haux : ¬((st.curSt.site x).kind = .auxiliary ∨ T.allAux = true)) :
    let C₁ := slotGammaMeanConst C_pre P.C_r P.c_A
    let C₂ := slotGammaSecConst C_pre P.C_r P.c_A
    let C₄ := slotGammaFourthConst P.C_r P.c_A
    let C_m := slotGammaMaxConst P.C_r P.c_A
    let γ := slotGamma T st x
    let avg : (Bool → Bool → ℂ) → ℂ := fun g =>
      ((1 / 2 : ℝ) : ℂ) * ∑ ξ : Bool, ∑ f : Bool, ((Replay.flipStepWeight P.q s f : ℝ) : ℂ) * g ξ f
    let avgR : (Bool → Bool → ℝ) → ℝ := fun g =>
      (1 / 2 : ℝ) * ∑ ξ : Bool, ∑ f : Bool, Replay.flipStepWeight P.q s f * g ξ f
    (∀ f : Bool, 1 - ((coupledSlotUpdate P H s (st.curSt.site x) (st.savedSign x) f).2.2.1 : ℂ) * (st.curSt.site x).rExact ≠ 0 ∧
      1 + ((coupledSlotUpdate P H s (st.curSt.site x) (st.savedSign x) f).2.2.1 : ℂ) * tileDiagU T st x ≠ 0) ∧
    ‖avg γ‖ ≤ C₁ * (P.w * T.t) * (‖tileDiagU T st x‖ + Real.sqrt T.t) ∧
    ‖avg (fun ξ f => (γ ξ f) ^ 2) - ((P.w * T.t : ℝ) : ℂ)‖ ≤ C₂ * (P.w * T.t) * (‖tileDiagU T st x‖ + Real.sqrt T.t) ∧
    |avgR (fun ξ f => ‖γ ξ f‖ ^ 2) - P.w * T.t| ≤ C₂ * (P.w * T.t) * (‖tileDiagU T st x‖ + Real.sqrt T.t) ∧
    avgR (fun ξ f => ‖γ ξ f‖ ^ 4) ≤ C₄ * (P.w * T.t) * H.lam ^ 2 ∧
    (∀ ξ f, ‖γ ξ f‖ ≤ C_m * H.lam) ∧
    (∀ ξ f, ¬(T.isLate = true ∧ 1 ≤ s ∧ f = true) → ‖γ ξ f‖ ≤ C_m * T.t ^ Freedman.aPar) := by
  intro C₁ C₂ C₄ C_m γ avg avgR
  have hwt_pos : 0 < P.w * T.t := mul_pos P.hw_pos T.t_pos
  have hlam_nn : 0 ≤ H.lam := Real.sqrt_nonneg _
  have hkind_coup : (st.curSt.site x).kind = .coupled := by
    have hnt : (st.curSt.site x).kind ≠ .terminal := (Finset.mem_filter.mp hx_act).2
    cases hk : (st.curSt.site x).kind with
    | coupled => rfl
    | auxiliary => exact absurd (Or.inl hk) haux
    | terminal => exact absurd hk hnt
  have hclk : (st.curSt.site x).clockIdx = s := hpre.hclock_rem x hx_rem hkind_coup
  have ha_eq : (st.curSt.site x).a = Replay.reportVal P.σ P.q H.m s (Anderson3D.signVal (st.savedSign x)) := by
    have := (hpre.hcoup_cons x hx_act hkind_coup).2; rwa [hclk] at this
  have hΔ_eq : ∀ f : Bool, (coupledSlotUpdate P H s (st.curSt.site x) (st.savedSign x) f).2.2.1 =
      Replay.reportVal P.σ P.q H.m (s + 1) (if f then -Anderson3D.signVal (st.savedSign x) else Anderson3D.signVal (st.savedSign x)) -
        Replay.reportVal P.σ P.q H.m s (Anderson3D.signVal (st.savedSign x)) := fun f => by
    dsimp only [coupledSlotUpdate]; rw [signVal_xor_eq, ha_eq]; rfl
  have hprod_U : ∀ f : Bool, ‖((coupledSlotUpdate P H s (st.curSt.site x) (st.savedSign x) f).2.2.1 : ℂ) * tileDiagU T st x‖ ≤ 1 / 2 := fun f => by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, hΔ_eq f]
    have hΔ2 : |Replay.reportVal P.σ P.q H.m (s + 1) (if f then -Anderson3D.signVal (st.savedSign x) else Anderson3D.signVal (st.savedSign x)) -
        Replay.reportVal P.σ P.q H.m s (Anderson3D.signVal (st.savedSign x))| ≤ 2 :=
      (coupled_delta_bounds T (st.savedSign x) f ht_small).1.trans (by linarith [lam_le_one H])
    calc _ ≤ 2 * (C_pre * T.t ^ Freedman.aStarPar) := mul_le_mul hΔ2 (hpre.hU_cap x hx_act) (norm_nonneg _) (by norm_num)
      _ ≤ 1 / 2 := by linarith
  have hden_U : ∀ f : Bool, (1 / 2 : ℝ) ≤ ‖1 + ((coupledSlotUpdate P H s (st.curSt.site x) (st.savedSign x) f).2.2.1 : ℂ) * tileDiagU T st x‖ := fun f => by
    set z := ((coupledSlotUpdate P H s (st.curSt.site x) (st.savedSign x) f).2.2.1 : ℂ) * tileDiagU T st x
    have htri := norm_add_le (1 + z) (-z)
    rw [add_neg_cancel_right, norm_one, norm_neg] at htri; linarith [hprod_U f]
  have hden_r : ∀ f : Bool, (1 / 2 : ℝ) ≤ ‖1 - ((coupledSlotUpdate P H s (st.curSt.site x) (st.savedSign x) f).2.2.1 : ℂ) * (st.curSt.site x).rExact‖ := fun f => by
    have hpr : ‖((coupledSlotUpdate P H s (st.curSt.site x) (st.savedSign x) f).2.2.1 : ℂ) * (st.curSt.site x).rExact‖ ≤ 1 / 2 := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, hΔ_eq f]
      exact (mul_le_mul (coupled_delta_bounds T (st.savedSign x) f ht_small).1 (hpre.hr_bounds x hx_act).2 (norm_nonneg _) (by positivity)).trans (by linarith)
    set z := ((coupledSlotUpdate P H s (st.curSt.site x) (st.savedSign x) f).2.2.1 : ℂ) * (st.curSt.site x).rExact
    have htri := norm_add_le (1 - z) z
    rw [sub_add_cancel, norm_one] at htri; linarith
  obtain ⟨hm1, hm2, hm3, hm4⟩ := TrialUpdates.coupled_replay_clock_gamma_moments (σ := P.σ) (q := P.q)
    (s_sign := Anderson3D.signVal (st.savedSign x)) (c₀ := 1 / 2) (m := H.m) (n := s)
    P.hσ0 P.hq0 P.hq_lt1 H.hm_pos (signVal_sq_eq_one _) (lam_le_one H) (tileDiagU T st x) (by norm_num)
    (fun b => by rw [← hΔ_eq b]; exact hden_U b) (fun b => by rw [← hΔ_eq b]; exact (hprod_U b).trans (by norm_num))
  let gCoup : Bool → ℂ := fun f =>
    ((Replay.reportVal P.σ P.q H.m (s + 1) (if f then -Anderson3D.signVal (st.savedSign x) else Anderson3D.signVal (st.savedSign x)) -
      Replay.reportVal P.σ P.q H.m s (Anderson3D.signVal (st.savedSign x)) : ℝ) : ℂ) /
    (1 + ((Replay.reportVal P.σ P.q H.m (s + 1) (if f then -Anderson3D.signVal (st.savedSign x) else Anderson3D.signVal (st.savedSign x)) -
      Replay.reportVal P.σ P.q H.m s (Anderson3D.signVal (st.savedSign x)) : ℝ) : ℂ) * tileDiagU T st x)
  have hγ_eq : ∀ ξ f, γ ξ f = gCoup f := fun ξ f => by
    simp only [γ, slotGamma, haux, ↓reduceIte, hΔ_eq f, gCoup]
  have havg_col : ∀ g : Bool → ℂ, avg (fun _ f => g f) = ∑ f : Bool, ((Replay.flipStepWeight P.q s f : ℝ) : ℂ) * g f := fun g => by
    dsimp only [avg]; rw [Fintype.sum_bool]; push_cast; ring
  have havgR_col : ∀ g : Bool → ℝ, avgR (fun _ f => g f) = ∑ f : Bool, Replay.flipStepWeight P.q s f * g f := fun g => by
    dsimp only [avgR]; rw [Fintype.sum_bool]; ring
  have hwt_eq : (1 - P.q) * Replay.clockM P.σ P.q H.m s = P.w * T.t := rfl
  have hC1_ge : (2 : ℝ) ≤ C₁ := le_max_left _ _
  have hC2_ge : (24 : ℝ) ≤ C₂ := le_max_left _ _
  have hC4_ge : (64 : ℝ) ≤ C₄ := le_max_left _ _
  have h1 : ‖avg γ‖ ≤ C₁ * (P.w * T.t) * (‖tileDiagU T st x‖ + Real.sqrt T.t) := by
    have heq : avg γ = ∑ f : Bool, ((Replay.flipStepWeight P.q s f : ℝ) : ℂ) * gCoup f := by
      rw [← havg_col gCoup]; dsimp only [avg]; congr 1
      refine Finset.sum_congr rfl fun ξ _ => Finset.sum_congr rfl fun f _ => by rw [hγ_eq ξ f]
    rw [heq]; rw [hwt_eq] at hm1
    have h1' : (1 : ℝ) / (1 / 2) * (P.w * T.t) * ‖tileDiagU T st x‖ ≤ C₁ * (P.w * T.t) * (‖tileDiagU T st x‖ + Real.sqrt T.t) := by
      rw [show (1 : ℝ) / (1 / 2) * (P.w * T.t) * ‖tileDiagU T st x‖ = 2 * (P.w * T.t) * ‖tileDiagU T st x‖ by ring]
      exact mul_le_mul (mul_le_mul_of_nonneg_right hC1_ge hwt_pos.le) (by linarith [Real.sqrt_nonneg T.t]) (norm_nonneg _)
        (mul_nonneg (by linarith) hwt_pos.le)
    exact le_trans hm1 h1'
  have h2_rhs : (6 : ℝ) / (1 / 2) ^ 2 * (P.w * T.t) * ‖tileDiagU T st x‖ ≤ C₂ * (P.w * T.t) * (‖tileDiagU T st x‖ + Real.sqrt T.t) := by
    rw [show (6 : ℝ) / (1 / 2) ^ 2 * (P.w * T.t) * ‖tileDiagU T st x‖ = 24 * (P.w * T.t) * ‖tileDiagU T st x‖ by ring]
    exact mul_le_mul (mul_le_mul_of_nonneg_right hC2_ge hwt_pos.le) (by linarith [Real.sqrt_nonneg T.t]) (norm_nonneg _)
      (mul_nonneg (by linarith) hwt_pos.le)
  have h2 : ‖avg (fun ξ f => (γ ξ f) ^ 2) - ((P.w * T.t : ℝ) : ℂ)‖ ≤ C₂ * (P.w * T.t) * (‖tileDiagU T st x‖ + Real.sqrt T.t) := by
    have heq : avg (fun ξ f => (γ ξ f) ^ 2) = ∑ f : Bool, ((Replay.flipStepWeight P.q s f : ℝ) : ℂ) * (gCoup f) ^ 2 := by
      rw [← havg_col (fun f => (gCoup f) ^ 2)]; dsimp only [avg]; congr 1
      refine Finset.sum_congr rfl fun ξ _ => Finset.sum_congr rfl fun f _ => by rw [hγ_eq ξ f]
    rw [heq]; rw [hwt_eq] at hm2; exact le_trans hm2 h2_rhs
  have h3 : |avgR (fun ξ f => ‖γ ξ f‖ ^ 2) - P.w * T.t| ≤ C₂ * (P.w * T.t) * (‖tileDiagU T st x‖ + Real.sqrt T.t) := by
    have heq : avgR (fun ξ f => ‖γ ξ f‖ ^ 2) = ∑ f : Bool, Replay.flipStepWeight P.q s f * ‖gCoup f‖ ^ 2 := by
      rw [← havgR_col (fun f => ‖gCoup f‖ ^ 2)]; dsimp only [avgR]; congr 1
      refine Finset.sum_congr rfl fun ξ _ => Finset.sum_congr rfl fun f _ => by rw [hγ_eq ξ f]
    rw [heq]; rw [hwt_eq] at hm3; exact le_trans hm3 h2_rhs
  have h4 : avgR (fun ξ f => ‖γ ξ f‖ ^ 4) ≤ C₄ * (P.w * T.t) * H.lam ^ 2 := by
    have heq : avgR (fun ξ f => ‖γ ξ f‖ ^ 4) = ∑ f : Bool, Replay.flipStepWeight P.q s f * ‖gCoup f‖ ^ 4 := by
      rw [← havgR_col (fun f => ‖gCoup f‖ ^ 4)]; dsimp only [avgR]; congr 1
      refine Finset.sum_congr rfl fun ξ _ => Finset.sum_congr rfl fun f _ => by rw [hγ_eq ξ f]
    rw [heq]
    have h4' : ∑ f : Bool, Replay.flipStepWeight P.q s f * ‖gCoup f‖ ^ 4 ≤
        (2 : ℝ) ^ (4 - 2) / (1 / 2 : ℝ) ^ 4 * (P.w * T.t) * H.lam ^ (4 - 2) := hm4 4 (by norm_num)
    have hcoef : (64 : ℝ) * (P.w * T.t) * H.lam ^ 2 ≤ C₄ * (P.w * T.t) * H.lam ^ 2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC4_ge hwt_pos.le) (sq_nonneg H.lam)
    rw [show (2 : ℝ) ^ (4 - 2) / (1 / 2 : ℝ) ^ 4 * (P.w * T.t) * H.lam ^ (4 - 2) = 64 * (P.w * T.t) * H.lam ^ 2 by norm_num] at h4'
    exact le_trans h4' hcoef
  have hpt_le : ∀ ξ f {B : ℝ}, |Replay.reportVal P.σ P.q H.m (s + 1) (if f then -Anderson3D.signVal (st.savedSign x) else Anderson3D.signVal (st.savedSign x)) -
      Replay.reportVal P.σ P.q H.m s (Anderson3D.signVal (st.savedSign x))| ≤ 2 * B → ‖γ ξ f‖ ≤ C_m * B := fun ξ f B hB => by
    rw [hγ_eq ξ f, norm_div, Complex.norm_real, Real.norm_eq_abs]
    have hden := hden_U f; rw [hΔ_eq f] at hden
    have hB_nn : 0 ≤ B := by
      have h0 := abs_nonneg (Replay.reportVal P.σ P.q H.m (s + 1) (if f then -Anderson3D.signVal (st.savedSign x) else Anderson3D.signVal (st.savedSign x)) -
        Replay.reportVal P.σ P.q H.m s (Anderson3D.signVal (st.savedSign x)))
      linarith
    calc _ ≤ (2 * B) / (1 / 2 : ℝ) := div_le_div₀ (by linarith) hB (by norm_num) hden
      _ = 4 * B := by ring
      _ ≤ C_m * B := mul_le_mul_of_nonneg_right (le_max_left _ _) hB_nn
  exact ⟨fun f => ⟨norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) (hden_r f)),
      norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) (hden_U f))⟩,
    h1, h2, h3, h4,
    fun ξ f => hpt_le ξ f (coupled_delta_bounds T (st.savedSign x) f ht_small).1,
    fun ξ f hnot => hpt_le ξ f ((coupled_delta_bounds T (st.savedSign x) f ht_small).2 hnot)⟩

/-- **Single-Slot `γ` and `c` Moment Bounds**:
wires `TrialUpdates.coupled_replay_clock_gamma_moments`, `TrialUpdates.aux_gamma_moments`, and
`TrialUpdates.normalized_c_moments` onto ANY active remaining slot `x ∈ st.remSlots` with
strictly `w`-independent constants! -/
theorem tile_single_slot_gamma_and_c_moments {A_pass C_pre : ℝ} {T : TileConfig P H s l} {st : TileExecState P H T}
    (hpre : TilePrestateCond P H T A_pass C_pre st)
    (ht_small : T.t ^ (1 - 2 * Freedman.aPar) ≤ 1 / 2)
    (ht_U : 2 * C_pre * T.t ^ Freedman.aStarPar ≤ 1 / 2)
    (ht_aux : (1 + P.C_r / P.c_A) * C_pre * Real.sqrt T.t ≤ 1 / 2)
    (ht_sec : slotGammaSecConst C_pre P.C_r P.c_A * (C_pre * T.t ^ Freedman.aStarPar + Real.sqrt T.t) ≤ 1)
    (hlam_r : 2 * P.C_r * H.lam ≤ 1 / 2)
    {x : Torus3D H.L} (hx_rem : x ∈ st.remSlots) (hx_act : x ∈ st.curSt.activeSet) :
    let C₁ := slotGammaMeanConst C_pre P.C_r P.c_A
    let C₂ := slotGammaSecConst C_pre P.C_r P.c_A
    let C₄ := slotGammaFourthConst P.C_r P.c_A
    let C_m := slotGammaMaxConst P.C_r P.c_A
    let γ := slotGamma T st x
    let c := slotC T st x
    let avg : (Bool → Bool → ℂ) → ℂ := fun g =>
      ((1 / 2 : ℝ) : ℂ) * ∑ ξ : Bool, ∑ f : Bool, ((Replay.flipStepWeight P.q s f : ℝ) : ℂ) * g ξ f
    let avgR : (Bool → Bool → ℝ) → ℝ := fun g =>
      (1 / 2 : ℝ) * ∑ ξ : Bool, ∑ f : Bool, Replay.flipStepWeight P.q s f * g ξ f
    -- 1. Non-vanishing denominators for exact single-slot algebraic closures
    (∀ ξ : Bool, (st.curSt.site x).kind = .auxiliary ∨ T.allAux = true →
      1 + (((Anderson3D.signVal ξ * Real.sqrt (P.w * T.t) : ℝ) : ℂ) +
        ((P.w * T.t : ℝ) : ℂ) * (st.curSt.site x).rExact / ((st.curSt.site x).ℓ : ℂ)) *
        tilePhysW T st x x ≠ 0) ∧
    (∀ f : Bool, ¬((st.curSt.site x).kind = .auxiliary ∨ T.allAux = true) →
      1 - ((coupledSlotUpdate P H s (st.curSt.site x) (st.savedSign x) f).2.2.1 : ℂ) * (st.curSt.site x).rExact ≠ 0 ∧
      1 + ((coupledSlotUpdate P H s (st.curSt.site x) (st.savedSign x) f).2.2.1 : ℂ) * tileDiagU T st x ≠ 0) ∧
    -- 2. `γ` moments (mean, complex 2nd, real 2nd, 4th)
    ‖avg γ‖ ≤ C₁ * (P.w * T.t) * (‖tileDiagU T st x‖ + Real.sqrt T.t) ∧
    ‖avg (fun ξ f => (γ ξ f) ^ 2) - ((P.w * T.t : ℝ) : ℂ)‖ ≤ C₂ * (P.w * T.t) * (‖tileDiagU T st x‖ + Real.sqrt T.t) ∧
    |avgR (fun ξ f => ‖γ ξ f‖ ^ 2) - P.w * T.t| ≤ C₂ * (P.w * T.t) * (‖tileDiagU T st x‖ + Real.sqrt T.t) ∧
    avgR (fun ξ f => ‖γ ξ f‖ ^ 2) ≤ 2 * P.w * T.t ∧
    avgR (fun ξ f => ‖γ ξ f‖ ^ 4) ≤ C₄ * (P.w * T.t) * H.lam ^ 2 ∧
    -- 3. Normalized `c` moments
    ‖avg c‖ ≤ C₁ * Real.sqrt (P.w * T.t) * (‖tileDiagU T st x‖ + Real.sqrt T.t) ∧
    ‖avg (fun ξ f => (c ξ f) ^ 2) - 1‖ ≤ C₂ * (‖tileDiagU T st x‖ + Real.sqrt T.t) ∧
    |avgR (fun ξ f => ‖c ξ f‖ ^ 2) - 1| ≤ C₂ * (‖tileDiagU T st x‖ + Real.sqrt T.t) ∧
    avgR (fun ξ f => ‖c ξ f‖ ^ 4) ≤ C₄ * H.lam ^ 2 / (P.w * T.t) ∧
    -- 4. Pointwise bounds on `γ`
    (∀ ξ f, ‖γ ξ f‖ ≤ C_m * H.lam) ∧
    (∀ ξ f, ¬(¬((st.curSt.site x).kind = .auxiliary ∨ T.allAux = true) ∧ T.isLate = true ∧ 1 ≤ s ∧ f = true) →
      ‖γ ξ f‖ ≤ C_m * T.t ^ Freedman.aPar) := by
  intro C₁ C₂ C₄ C_m γ c avg avgR
  have hwt_pos : 0 < P.w * T.t := mul_pos P.hw_pos T.t_pos
  have hc_of_γ :
      ‖avg γ‖ ≤ C₁ * (P.w * T.t) * (‖tileDiagU T st x‖ + Real.sqrt T.t) →
      ‖avg (fun ξ f => (γ ξ f) ^ 2) - ((P.w * T.t : ℝ) : ℂ)‖ ≤ C₂ * (P.w * T.t) * (‖tileDiagU T st x‖ + Real.sqrt T.t) →
      |avgR (fun ξ f => ‖γ ξ f‖ ^ 2) - P.w * T.t| ≤ C₂ * (P.w * T.t) * (‖tileDiagU T st x‖ + Real.sqrt T.t) →
      avgR (fun ξ f => ‖γ ξ f‖ ^ 4) ≤ C₄ * (P.w * T.t) * H.lam ^ 2 →
      avgR (fun ξ f => ‖γ ξ f‖ ^ 2) ≤ 2 * P.w * T.t ∧
      ‖avg c‖ ≤ C₁ * Real.sqrt (P.w * T.t) * (‖tileDiagU T st x‖ + Real.sqrt T.t) ∧
      ‖avg (fun ξ f => (c ξ f) ^ 2) - 1‖ ≤ C₂ * (‖tileDiagU T st x‖ + Real.sqrt T.t) ∧
      |avgR (fun ξ f => ‖c ξ f‖ ^ 2) - 1| ≤ C₂ * (‖tileDiagU T st x‖ + Real.sqrt T.t) ∧
      avgR (fun ξ f => ‖c ξ f‖ ^ 4) ≤ C₄ * H.lam ^ 2 / (P.w * T.t) := fun h1 h2 h3 h4 => by
    have h2b : avgR (fun ξ f => ‖γ ξ f‖ ^ 2) ≤ 2 * P.w * T.t := by
      have hU := hpre.hU_cap x hx_act
      have herr : C₂ * (‖tileDiagU T st x‖ + Real.sqrt T.t) ≤ 1 :=
        le_trans (mul_le_mul_of_nonneg_left (by linarith) (le_trans (by norm_num) (le_max_left _ _))) ht_sec
      have habs := (abs_le.mp h3).2; nlinarith [hwt_pos]
    let probP : Bool × Bool → ℝ := fun p => (1 / 2 : ℝ) * Replay.flipStepWeight P.q s p.2
    have havg_eq : ∀ g : Bool → Bool → ℂ, avg g = ∑ p : Bool × Bool, (probP p : ℂ) * g p.1 p.2 := fun g => by
      dsimp only [avg, probP]; rw [Fintype.sum_prod_type, Finset.mul_sum]
      refine Finset.sum_congr rfl fun ξ _ => ?_; rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun f _ => by push_cast; ring
    have havgR_eq : ∀ g : Bool → Bool → ℝ, avgR g = ∑ p : Bool × Bool, probP p * g p.1 p.2 := fun g => by
      dsimp only [avgR, probP]; rw [Fintype.sum_prod_type, Finset.mul_sum]
      refine Finset.sum_congr rfl fun ξ _ => ?_; rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun f _ => by ring
    rw [havg_eq] at h1 h2; rw [havgR_eq] at h3 h4
    have hnc := TrialUpdates.normalized_c_moments (Finset.univ : Finset (Bool × Bool)) probP (fun p => γ p.1 p.2)
      P.hw_pos T.t_pos h1 h2 h3 h4
    refine ⟨h2b, ?_, ?_, ?_, ?_⟩
    · rw [havg_eq]; exact hnc.1
    · rw [havg_eq]; exact hnc.2.1
    · rw [havgR_eq]; exact hnc.2.2.1
    · rw [havgR_eq]; exact hnc.2.2.2
  by_cases haux : (st.curSt.site x).kind = .auxiliary ∨ T.allAux = true
  · obtain ⟨hden, h1, h2, h3, h4, hpl, hpa⟩ := tile_slot_gamma_aux_moments hpre ht_aux hx_rem hx_act haux
    obtain ⟨h2b, hc1, hc2, hc3, hc4⟩ := hc_of_γ h1 h2 h3 h4
    exact ⟨fun ξ _ => hden ξ, fun _ hna => absurd haux hna, h1, h2, h3, h2b, h4, hc1, hc2, hc3, hc4, hpl, fun ξ f _ => hpa ξ f⟩
  · obtain ⟨hden, h1, h2, h3, h4, hpl, hpa⟩ := tile_slot_gamma_coupled_moments hpre ht_small ht_U hlam_r hx_rem hx_act haux
    obtain ⟨h2b, hc1, hc2, hc3, hc4⟩ := hc_of_γ h1 h2 h3 h4
    exact ⟨fun _ ha => absurd ha haux, fun f _ => hden f, h1, h2, h3, h2b, h4, hc1, hc2, hc3, hc4, hpl,
      fun ξ f hnot => hpa ξ f fun h => hnot ⟨haux, h⟩⟩

/-! ### 2B. Late-Reversal BFS Cascade Geometry, Bad-Event Probabilities & Perturbation Moments -/

/-- Extended deterministic invariants of `bfsCascade`: root membership, unmarked sign preservation,
marked sign flip, survivor buffer around all marked sites, and abort witness outside root. -/
theorem bfsCascade_extra_invariants {L : ℕ} [NeZero L] (B_cap R0 : ℕ) (hB : 1 ≤ B_cap)
    (eligible : Finset (Torus3D L)) (savedSign finalSign : Torus3D L → Bool) (root : Torus3D L) :
    let cs := bfsCascade B_cap R0 eligible savedSign finalSign root
    root ∈ cs.marked ∧ root ∈ cs.queried ∧
    (∀ z ∈ cs.queried, z ∉ cs.marked → finalSign z = savedSign z) ∧
    (∀ z ∈ cs.marked, z = root ∨ (z ∈ eligible ∧ finalSign z ≠ savedSign z)) ∧
    (cs.aborted = false → ∀ z ∈ eligible, (∃ u ∈ cs.marked, ResetGeom.torusLinfDist L u z ≤ R0) → z ∈ cs.queried) ∧
    (cs.aborted = true → ∃ z ∈ eligible, z ≠ root ∧ ResetGeom.torusLinfDist L root z ≤ (B_cap + 1) * R0 ∧
      finalSign z ≠ savedSign z) := by
  let step := bfsCascadeWave B_cap R0 eligible savedSign finalSign
  let iter : ℕ → CascadeState L := fun k =>
    Nat.rec { marked := {root}, frontier := {root}, queried := {root}, aborted := false }
      (fun _ prev => step prev) k
  have hinv : ∀ k : ℕ,
      root ∈ (iter k).marked ∧
      (iter k).marked ⊆ (iter k).queried ∧
      (∀ z ∈ (iter k).queried, z ∉ (iter k).marked → finalSign z = savedSign z) ∧
      (∀ z ∈ (iter k).marked, z = root ∨ (z ∈ eligible ∧ finalSign z ≠ savedSign z)) ∧
      ((iter k).aborted = false → ∀ z ∈ eligible,
        (∃ u ∈ (iter k).marked \ (iter k).frontier, ResetGeom.torusLinfDist L u z ≤ R0) → z ∈ (iter k).queried) ∧
      ((iter k).aborted = true → B_cap < (iter k).marked.card) := by
    intro k; induction k with
    | zero =>
      dsimp only [iter]
      refine ⟨Finset.mem_singleton_self root, Finset.Subset.refl _,
        fun z hz hnm => absurd hz hnm, fun z hz => Or.inl (Finset.mem_singleton.mp hz),
        fun _ _ _ ⟨u, hu, _⟩ => by simp at hu, fun hab => by cases hab⟩
    | succ k ih =>
      rcases ih with ⟨hrm, hmq, hunm, hmk, hbuf, hab_card⟩
      have hnext : iter (k + 1) = bfsCascadeWave B_cap R0 eligible savedSign finalSign (iter k) := rfl
      rw [hnext]; unfold bfsCascadeWave
      by_cases hhalt : (iter k).aborted ∨ (iter k).frontier = ∅
      · rw [ite_eq_left hhalt]; exact ⟨hrm, hmq, hunm, hmk, hbuf, hab_card⟩
      · rw [ite_eq_right hhalt]
        set newQ := eligible.filter fun z =>
          z ∉ (iter k).queried ∧ ∃ u ∈ (iter k).frontier, ResetGeom.torusLinfDist L u z ≤ R0
        set newMarks := newQ.filter fun z => finalSign z ≠ savedSign z
        set marked' := (iter k).marked ∪ newMarks
        set queried' := (iter k).queried ∪ newQ
        have hrm' : root ∈ marked' := Finset.mem_union_left _ hrm
        have hmq' : marked' ⊆ queried' := fun z hz =>
          (Finset.mem_union.mp hz).elim (fun h => Finset.mem_union_left _ (hmq h))
            (fun h => Finset.mem_union_right _ (Finset.mem_filter.mp h).1)
        have hunm' : ∀ z ∈ queried', z ∉ marked' → finalSign z = savedSign z := fun z hz hnm => by
          have hnm1 : z ∉ (iter k).marked := fun h => hnm (Finset.mem_union_left _ h)
          have hnm2 : z ∉ newMarks := fun h => hnm (Finset.mem_union_right _ h)
          rcases Finset.mem_union.mp hz with hz1 | hz2
          · exact hunm z hz1 hnm1
          · by_contra hne; exact hnm2 (Finset.mem_filter.mpr ⟨hz2, hne⟩)
        have hmk' : ∀ z ∈ marked', z = root ∨ (z ∈ eligible ∧ finalSign z ≠ savedSign z) := fun z hz => by
          rcases Finset.mem_union.mp hz with hz1 | hz2
          · exact hmk z hz1
          · rcases Finset.mem_filter.mp hz2 with ⟨hzq, hne⟩
            exact Or.inr ⟨(Finset.mem_filter.mp hzq).1, hne⟩
        by_cases hbig : B_cap < marked'.card
        · rw [ite_eq_left hbig]
          exact ⟨hrm', hmq', hunm', hmk', (fun hab => by cases hab), fun _ => hbig⟩
        · rw [ite_eq_right hbig]
          refine ⟨hrm', hmq', hunm', hmk', fun _ z hz ⟨u, hu, hdu⟩ => ?_, (fun hab => by cases hab)⟩
          have hu_m : u ∈ (iter k).marked := by
            rcases Finset.mem_sdiff.mp hu with ⟨hum, hunf⟩
            exact (Finset.mem_union.mp hum).resolve_right hunf
          by_cases huf : u ∈ (iter k).frontier
          · by_cases hzq : z ∈ (iter k).queried
            · exact Finset.mem_union_left _ hzq
            · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hz, hzq, u, huf, hdu⟩)
          · push Not at hhalt
            have habk : (iter k).aborted = false := Bool.eq_false_iff.mpr hhalt.1
            exact Finset.mem_union_left _ (hbuf habk z hz ⟨u, Finset.mem_sdiff.mpr ⟨hu_m, huf⟩, hdu⟩)
  rcases hinv (B_cap + 1) with ⟨hrm, hmq, hunm, hmk, hbuf, hab_card⟩
  have hbase := bfsCascade_invariants B_cap R0 hB eligible savedSign finalSign root
  refine ⟨hrm, hmq hrm, hunm, hmk, fun hab z hz ⟨u, hu, hdu⟩ => ?_, fun hab => ?_⟩
  · have hf0 : (iter (B_cap + 1)).frontier = ∅ := (hbase.2.2.2.1 hab).2
    exact hbuf hab z hz ⟨u, Finset.mem_sdiff.mpr ⟨hu, by rw [hf0]; simp⟩, hdu⟩
  · have hlt : 1 < (bfsCascade B_cap R0 eligible savedSign finalSign root).marked.card := lt_of_le_of_lt hB (hab_card hab)
    obtain ⟨z, hzm, hzne⟩ := Finset.exists_mem_ne hlt root
    obtain ⟨hzel, hfl⟩ := (hmk z hzm).resolve_left hzne
    exact ⟨z, hzel, hzne, hbase.2.1 z (hmq hzm), hfl⟩

lemma horizonFlipXor_succ {k : ℕ} (f : Fin (k + 1) → Bool) :
    horizonFlipXor f = xor (f 0) (horizonFlipXor fun r : Fin k => f r.succ) := by
  unfold horizonFlipXor; rw [List.finRange_succ, List.foldr_cons, List.foldr_map]

lemma horizonFlipXor_peel {k : ℕ} (hk : 1 ≤ k) (f : Fin k → Bool) :
    horizonFlipXor f = xor (f ⟨0, hk⟩) (horizonFlipXor fun r : Fin (k - 1) => f ⟨1 + r.val, by omega⟩) := by
  cases k with
  | zero => omega
  | succ n =>
    rw [horizonFlipXor_succ f]; congr 1
    exact congrArg horizonFlipXor (funext fun r => congrArg f (Fin.ext (by dsimp; omega)))

/-- Marginalization over an injective family of `n` unread physical coordinates inside `Srest`. -/
private lemma sum_restCoords_phys_fin {T : TileConfig P H s l}
    (Srest : Finset (TileCoord H.L T.numSlots T.U_phys (H.m - s))) {n : ℕ}
    (u_site : Fin n → {x // x ∈ T.U_phys}) (r_idx : Fin n → Fin (H.m - s))
    (hinj : Function.Injective fun i : Fin n => TileCoord.phys (L := H.L) (N := T.numSlots) (u_site i) (r_idx i))
    (hmem : ∀ i : Fin n, TileCoord.phys (L := H.L) (N := T.numSlots) (u_site i) (r_idx i) ∈ Srest)
    (F : (Fin n → Bool) → ℝ) :
    ∑ u : (c : {c // c ∈ Srest}) → TileVal H.L T.numSlots T.U_phys (H.m - s) c.1,
        (∏ c : {c // c ∈ Srest}, (tileP T).margin c.1 (u c)) *
          F (fun i => u ⟨TileCoord.phys (u_site i) (r_idx i), hmem i⟩) =
      ∑ v : Fin n → Bool,
        (∏ i : Fin n, Replay.flipStepWeight P.q (s + (r_idx i).val) (v i)) * F v := by
  let g : Fin n → TileCoord H.L T.numSlots T.U_phys (H.m - s) := fun i => TileCoord.phys (u_site i) (r_idx i)
  let A : Finset (TileCoord H.L T.numSlots T.U_phys (H.m - s)) := Finset.univ.image g
  have hA : A ⊆ Srest := fun c hc => by rcases Finset.mem_image.mp hc with ⟨i, _, rfl⟩; exact hmem i
  have hmarg := sum_restCoords_marginal (tileP T) Srest A hA
    (fun u => F (fun i => u ⟨g i, hmem i⟩))
    (fun v => F (fun i => v ⟨g i, Finset.mem_image_of_mem g (Finset.mem_univ i)⟩)) (fun _ => rfl)
  simp only [smul_eq_mul] at hmarg; rw [hmarg]
  let he_idx : Fin n ≃ {c // c ∈ A} :=
    { toFun := fun i => ⟨g i, Finset.mem_image_of_mem g (Finset.mem_univ i)⟩
      invFun := fun c => Classical.choose (Finset.mem_image.mp c.2)
      left_inv := fun i => hinj (Classical.choose_spec (Finset.mem_image.mp (Finset.mem_image_of_mem g (Finset.mem_univ i)))).2
      right_inv := fun c => Subtype.ext (Classical.choose_spec (Finset.mem_image.mp c.2)).2 }
  have hval : ∀ c : {c // c ∈ A}, TileVal H.L T.numSlots T.U_phys (H.m - s) c.1 = Bool := fun c => by
    rcases Finset.mem_image.mp c.2 with ⟨i, _, hi⟩; rw [← hi]; rfl
  let e_fun : (Fin n → Bool) ≃ ((c : {c // c ∈ A}) → TileVal H.L T.numSlots T.U_phys (H.m - s) c.1) :=
    { toFun := fun v c => cast (hval c).symm (v (he_idx.symm c))
      invFun := fun w i => w (he_idx i)
      left_inv := fun v => funext fun i => by
        change cast (hval (he_idx i)).symm (v (he_idx.symm (he_idx i))) = v i
        rw [he_idx.symm_apply_apply i]; rfl
      right_inv := fun w => funext fun c => by
        obtain ⟨i, rfl⟩ := he_idx.surjective c
        change cast (hval (he_idx i)).symm (w (he_idx (he_idx.symm (he_idx i)))) = w (he_idx i)
        rw [he_idx.symm_apply_apply i]; rfl }
  rw [← Fintype.sum_equiv e_fun _ _ (fun _ => rfl)]
  refine Finset.sum_congr rfl fun v _ => ?_
  have hev : ∀ i : Fin n, e_fun v (he_idx i) = v i := fun i => by
    change cast (hval (he_idx i)).symm (v (he_idx.symm (he_idx i))) = v i
    rw [he_idx.symm_apply_apply i]; rfl
  congr 1
  · rw [← Fintype.prod_equiv he_idx _ _ (fun _ => rfl)]
    exact Finset.prod_congr rfl fun i _ => by rw [hev i]; rfl
  · exact congrArg F (funext hev)

/-- **Joint Reversal & Horizon-XOR Probability Bound on `stepRestCoords`**:
for `c₀ = (x, 0) ∈ Srest` and an independent tail `(z, j0..m-s-1)` in `Srest` disjoint from `c₀`,
`Pr(u c₀ = true ∧ horizonFlipXor tail = true) ≤ 4 * T.t ^ (2 - 4 * aPar)`. -/
private lemma restCoords_flip_and_xor_prob_le {T : TileConfig P H s l}
    (hlate : T.isLate = true) (hs1 : 1 ≤ s)
    (Srest : Finset (TileCoord H.L T.numSlots T.U_phys (H.m - s)))
    {x z : {a // a ∈ T.U_phys}} {j0 : ℕ} (hj0_le : j0 ≤ H.m - s)
    (hc0 : TileCoord.phys (L := H.L) (N := T.numSlots) x ⟨0, Nat.sub_pos_of_lt T.hs_lt⟩ ∈ Srest)
    (htail_mem : ∀ r : Fin (H.m - s - j0),
      TileCoord.phys (L := H.L) (N := T.numSlots) z ⟨j0 + r.val, by omega⟩ ∈ Srest)
    (hdisj : ∀ r : Fin (H.m - s - j0),
      TileCoord.phys (L := H.L) (N := T.numSlots) z ⟨j0 + r.val, by omega⟩ ≠
        TileCoord.phys (L := H.L) (N := T.numSlots) x ⟨0, Nat.sub_pos_of_lt T.hs_lt⟩) :
    let wt := fun u : (c : {c // c ∈ Srest}) → TileVal H.L T.numSlots T.U_phys (H.m - s) c.1 =>
      ∏ c : {c // c ∈ Srest}, (tileP T).margin c.1 (u c)
    ∑ u ∈ Finset.univ.filter (fun u =>
        u ⟨TileCoord.phys x ⟨0, Nat.sub_pos_of_lt T.hs_lt⟩, hc0⟩ = true ∧
        horizonFlipXor (fun r : Fin (H.m - s - j0) =>
          u ⟨TileCoord.phys z ⟨j0 + r.val, by omega⟩, htail_mem r⟩) = true), wt u ≤
      4 * T.t ^ (2 - 4 * Freedman.aPar) := by
  intro wt
  set k' := H.m - s - j0
  let u_site : Fin (k' + 1) → {a // a ∈ T.U_phys} := Fin.cases x (fun _ => z)
  let r_idx : Fin (k' + 1) → Fin (H.m - s) := Fin.cases ⟨0, Nat.sub_pos_of_lt T.hs_lt⟩ (fun r => ⟨j0 + r.val, by omega⟩)
  have hinj : Function.Injective fun i : Fin (k' + 1) => TileCoord.phys (L := H.L) (N := T.numSlots) (u_site i) (r_idx i) := by
    intro a b
    refine Fin.cases ?_ (fun a' => ?_) a
    · refine Fin.cases (fun _ => rfl) (fun b' h => absurd h.symm (hdisj b')) b
    · refine Fin.cases (fun h => absurd h (hdisj a')) (fun b' h => ?_) b
      have hval := congrArg Fin.val (TileCoord.phys.inj h).2; dsimp only [r_idx, Fin.cases_succ] at hval
      exact congrArg Fin.succ (Fin.ext (by omega))
  have hmem : ∀ i : Fin (k' + 1), TileCoord.phys (L := H.L) (N := T.numSlots) (u_site i) (r_idx i) ∈ Srest :=
    Fin.cases hc0 htail_mem
  let F : (Fin (k' + 1) → Bool) → ℝ := fun v => if v 0 = true ∧ horizonFlipXor (fun r => v r.succ) = true then 1 else 0
  have hrew : ∑ u ∈ Finset.univ.filter (fun u =>
        u ⟨TileCoord.phys x ⟨0, Nat.sub_pos_of_lt T.hs_lt⟩, hc0⟩ = true ∧
        horizonFlipXor (fun r : Fin k' => u ⟨TileCoord.phys z ⟨j0 + r.val, by omega⟩, htail_mem r⟩) = true), wt u =
      ∑ u : (c : {c // c ∈ Srest}) → TileVal H.L T.numSlots T.U_phys (H.m - s) c.1,
        wt u * F (fun i => u ⟨TileCoord.phys (u_site i) (r_idx i), hmem i⟩) := by
    rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun u _ => ?_
    let b0 : Bool := u ⟨TileCoord.phys x ⟨0, Nat.sub_pos_of_lt T.hs_lt⟩, hc0⟩
    let b1 : Bool := horizonFlipXor (fun r : Fin k' => u ⟨TileCoord.phys z ⟨j0 + r.val, by omega⟩, htail_mem r⟩)
    change (if b0 = true ∧ b1 = true then wt u else 0) = wt u * (if b0 = true ∧ b1 = true then 1 else 0)
    cases b0 <;> cases b1 <;> simp
  rw [hrew, sum_restCoords_phys_fin Srest u_site r_idx hinj hmem F]
  let e_sp : Bool × (Fin k' → Bool) ≃ (Fin (k' + 1) → Bool) :=
    { toFun := fun p => Fin.cons p.1 p.2
      invFun := fun v => (v 0, fun r => v r.succ)
      left_inv := fun ⟨b, t⟩ => Prod.ext rfl (funext fun r => rfl)
      right_inv := fun v => funext (Fin.cases rfl fun _ => rfl) }
  rw [← Fintype.sum_equiv e_sp _ _ (fun _ => rfl), Fintype.sum_prod_type]
  have hprod : ∀ b (t : Fin k' → Bool),
      (∏ i : Fin (k' + 1), Replay.flipStepWeight P.q (s + (r_idx i).val) (e_sp (b, t) i)) =
        Replay.flipStepWeight P.q s b * ∏ r : Fin k', Replay.flipStepWeight P.q (s + j0 + r.val) (t r) := fun b t => by
    rw [Fin.prod_univ_succ]; dsimp only [e_sp, r_idx, Equiv.coe_fn_mk]
    simp only [Fin.cons_zero, Fin.cons_succ, Fin.cases_zero, Fin.cases_succ, add_zero, add_assoc]
  simp_rw [hprod]
  have hF_sp : ∀ b (t : Fin k' → Bool), F (e_sp (b, t)) = if b = true ∧ horizonFlipXor t = true then 1 else 0 := fun _ _ => rfl
  simp_rw [hF_sp]
  rw [Fintype.sum_bool]
  have hfalse : ∑ t : Fin k' → Bool, (Replay.flipStepWeight P.q s false *
      ∏ r : Fin k', Replay.flipStepWeight P.q (s + j0 + r.val) (t r)) *
      (if false = true ∧ horizonFlipXor t = true then (1 : ℝ) else 0) = 0 :=
    Finset.sum_eq_zero fun _ _ => by simp
  rw [hfalse, add_zero]
  have htrue : ∑ t : Fin k' → Bool, (Replay.flipStepWeight P.q s true *
      ∏ r : Fin k', Replay.flipStepWeight P.q (s + j0 + r.val) (t r)) *
      (if true = true ∧ horizonFlipXor t = true then (1 : ℝ) else 0) =
      Replay.flipProb P.q s * ((1 - Real.sqrt ((1 - P.q ^ (s + j0)) / (1 - P.q ^ H.m))) / 2) := by
    let P_f : Replay.FiniteProductSpace (Fin k') (fun _ => Bool) :=
      { margin := fun r b => Replay.flipStepWeight P.q (s + j0 + r.val) b
        margin_nonneg := fun r b => Replay.flipStepWeight_nonneg P.hq0 P.hq_lt1 (s + j0 + r.val) b
        margin_sum_one := fun r => Replay.flipStepWeight_sum P.q (s + j0 + r.val) }
    have hhor := horizonFlipXor_prob_eq P.hq0 P.hq_lt1 (s + j0) k' (Or.inl (by omega))
    have hsum_eq : s + j0 + k' = H.m := by have := T.hs_lt; omega
    rw [hsum_eq] at hhor
    calc ∑ t : Fin k' → Bool, (Replay.flipStepWeight P.q s true *
            ∏ r : Fin k', Replay.flipStepWeight P.q (s + j0 + r.val) (t r)) *
            (if true = true ∧ horizonFlipXor t = true then (1 : ℝ) else 0)
        = Replay.flipProb P.q s * ∑ t ∈ Finset.univ.filter (fun t => horizonFlipXor t = true), P_f.prob t := by
          rw [Finset.sum_filter, Finset.mul_sum]; refine Finset.sum_congr rfl fun t _ => ?_
          change (Replay.flipProb P.q s * P_f.prob t) * (if true = true ∧ horizonFlipXor t = true then 1 else 0) = _
          by_cases ht : horizonFlipXor t = true <;> simp [ht]
      _ = Replay.flipProb P.q s * ((1 - Real.sqrt ((1 - P.q ^ (s + j0)) / (1 - P.q ^ H.m))) / 2) := by
          rw [← hhor]; rfl
  rw [htrue]
  have hpr := cascade_reversal_and_second_mark_probs hs1 T.hs_lt (of_decide_eq_true hlate) H.hqm_le
  have hmono : (1 - Real.sqrt ((1 - P.q ^ (s + j0)) / (1 - P.q ^ H.m))) / 2 ≤
      (1 - Real.sqrt ((1 - P.q ^ s) / (1 - P.q ^ H.m))) / 2 := by
    have hq_le : P.q ^ (s + j0) ≤ P.q ^ s := pow_le_pow_of_le_one P.hq0.le P.hq_lt1.le (Nat.le_add_right s j0)
    have hden : 0 < 1 - P.q ^ H.m := Replay.one_sub_pow_pos P.hq0 P.hq_lt1 H.hm_pos
    have hrat : (1 - P.q ^ s) / (1 - P.q ^ H.m) ≤ (1 - P.q ^ (s + j0)) / (1 - P.q ^ H.m) :=
      div_le_div_of_nonneg_right (by linarith) hden.le
    linarith [Real.sqrt_le_sqrt hrat]
  have hfl_nn : 0 ≤ Replay.flipProb P.q s := Replay.flipStepWeight_nonneg P.hq0 P.hq_lt1 s true
  have h2_nn : 0 ≤ (1 - Real.sqrt ((1 - P.q ^ (s + j0)) / (1 - P.q ^ H.m))) / 2 :=
    (TrialUpdates.reversal_prob_to_horizon_le P.hq0 P.hq_lt1 (by have := T.hs_lt; omega) H.hm_pos).1
  calc Replay.flipProb P.q s * ((1 - Real.sqrt ((1 - P.q ^ (s + j0)) / (1 - P.q ^ H.m))) / 2)
      ≤ (2 * T.t ^ (1 - 2 * Freedman.aPar)) * (2 * T.t ^ (1 - 2 * Freedman.aPar)) :=
        mul_le_mul hpr.1 (hmono.trans hpr.2) h2_nn (mul_nonneg (by norm_num) (Real.rpow_nonneg T.t_pos.le _))
    _ = 4 * T.t ^ (2 - 4 * Freedman.aPar) := by
        rw [show (2 * T.t ^ (1 - 2 * Freedman.aPar)) * (2 * T.t ^ (1 - 2 * Freedman.aPar)) =
          4 * (T.t ^ (1 - 2 * Freedman.aPar) * T.t ^ (1 - 2 * Freedman.aPar)) by ring, ← Real.rpow_add T.t_pos]
        congr 2; ring

private lemma sum_union_biUnion_le {α β : Type*} [DecidableEq α] [DecidableEq β]
    (A : Finset α) (I : Finset β) (B : β → Finset α) (w : α → ℝ) (hw : ∀ a, 0 ≤ w a) :
    ∑ a ∈ A ∪ I.biUnion B, w a ≤ (∑ a ∈ A, w a) + ∑ b ∈ I, ∑ a ∈ B b, w a := by
  have hun : ∑ a ∈ A ∪ I.biUnion B, w a ≤ (∑ a ∈ A, w a) + ∑ a ∈ I.biUnion B, w a := by
    have h1 := Finset.sum_union_inter (s₁ := A) (s₂ := I.biUnion B) (f := w)
    have h2 : 0 ≤ ∑ a ∈ A ∩ I.biUnion B, w a := Finset.sum_nonneg fun a _ => hw a
    linarith
  have hbi : ∑ a ∈ I.biUnion B, w a ≤ ∑ b ∈ I, ∑ a ∈ B b, w a := by
    calc ∑ a ∈ I.biUnion B, w a
        ≤ ∑ a ∈ I.biUnion B, ∑ b ∈ I, (if a ∈ B b then w a else 0) :=
          Finset.sum_le_sum fun a ha => by
            rcases Finset.mem_biUnion.mp ha with ⟨b0, hb0, hab0⟩
            exact le_trans (by simp [hab0]) (Finset.single_le_sum (f := fun b => if a ∈ B b then w a else 0)
              (fun b _ => by split_ifs; exact hw a; exact le_rfl) hb0)
      _ = ∑ b ∈ I, ∑ a ∈ I.biUnion B, (if a ∈ B b then w a else 0) := Finset.sum_comm
      _ = ∑ b ∈ I, ∑ a ∈ B b, w a := Finset.sum_congr rfl fun b hb => by
          rw [← Finset.sum_filter]; refine Finset.sum_congr (by
            ext a; simp only [Finset.mem_filter, Finset.mem_biUnion]
            exact ⟨fun h => h.2, fun h => ⟨⟨b, hb, h⟩, h⟩⟩) fun _ _ => rfl
  linarith

/-- **Cascade Bad-Event (`E₁`, `E₂`) Probability & Structure Theorem on `stepRestCoords`**:
bounds `Pr(E₁) ≤ 2 t^{1 - 2a}` and `Pr(E₂) ≤ 4 m_ball t^{2 - 4a}`, and proves that on `E₁ \ E₂`
the cascade does not abort, has `marked = {x}`, flips `x`, and keeps all `z ∈ Z \ {x}` unflipped. -/
theorem tile_cascade_bad_event_probs
    (T : TileConfig P H s l) (st0 : GlobalStageState H.L) (initSign : Torus3D H.L → Bool) (A_pass : ℝ)
    {k : ℕ} (hk : k < T.numSlots) (ω : TileOmega P H T)
    (hnotstop : (runTilePrefix T st0 initSign A_pass k ω).stopped = false)
    (hlate : T.isLate = true) (hs1 : 1 ≤ s)
    {x : Torus3D H.L} (hx_rem : x ∈ (runTilePrefix T st0 initSign A_pass k ω).remSlots)
    (hx_coup : ((runTilePrefix T st0 initSign A_pass k ω).curSt.site x).kind = .coupled)
    (idx : Fin (T.numSlots - k)) (ξ : Bool) :
    let st := runTilePrefix T st0 initSign A_pass k ω
    let Srest := stepRestCoords T st0 initSign A_pass k hk ω
    let wt := fun u : (c : {c // c ∈ Srest}) → TileVal H.L T.numSlots T.U_phys (H.m - s) c.1 =>
      ∏ c : {c // c ∈ Srest}, (tileP T).margin c.1 (u c)
    let ω' := fun u => stepOverride T st0 initSign A_pass k hk ω idx ξ u
    let eligible := st.curSt.activeSet \ st.curSt.pendingSet
    let BallX := eligible.filter fun z => z ≠ x ∧ ResetGeom.torusLinfDist H.L x z ≤ (T.B_cap + 1) * T.R0
    let E₁ := Finset.univ.filter fun u => omegaNextFlip T (ω' u) x = true
    let E_ret := Finset.univ.filter fun u => omegaNextFlip T (ω' u) x = true ∧
      omegaFinalSign T st.savedSign (ω' u) x = st.savedSign x
    let E_oth := fun z => Finset.univ.filter fun u => omegaNextFlip T (ω' u) x = true ∧
      omegaFinalSign T st.savedSign (ω' u) z ≠ st.savedSign z
    let E₂ := E_ret ∪ BallX.biUnion E_oth
    let m_ball : ℕ := (2 * ((T.B_cap + 1) * T.R0) + 1) ^ 3
    (∑ u ∈ E₁, wt u ≤ 2 * T.t ^ (1 - 2 * Freedman.aPar)) ∧
    (∑ u ∈ E₂, wt u ≤ 4 * (m_ball : ℝ) * T.t ^ (2 - 4 * Freedman.aPar)) ∧
    (∀ u ∈ E₁, u ∉ E₂ →
      let finSign := omegaFinalSign T st.savedSign (ω' u)
      let cs := bfsCascade T.B_cap T.R0 eligible st.savedSign finSign x
      cs.aborted = false ∧ cs.marked = {x} ∧ finSign x = xor (st.savedSign x) true ∧
      ∀ z ∈ cs.queried, z ≠ x → finSign z = st.savedSign z) ∧
    (∀ u ∈ E₁, (bfsCascade T.B_cap T.R0 eligible st.savedSign (omegaFinalSign T st.savedSign (ω' u)) x).aborted = true → u ∈ E₂) := by
  intro st Srest wt ω' eligible BallX E₁ E_ret E_oth E₂ m_ball
  have hstr := runTilePrefix_structural_invariants T st0 initSign A_pass k ω
  have hx_tile : x ∈ T.Q_tile := List.mem_toFinset.mpr (hstr.1 x hx_rem)
  have hxU : x ∈ T.U_phys := T.hK0_sub_U (T.hslots_sub_K0 hx_tile)
  have hphys_inv := tile_readCoords_phys_invariant T st0 initSign A_pass k ω hk.le hnotstop
  have hx_nt : (st.curSt.site x).kind ≠ .terminal := by rw [hx_coup]; decide
  have hx_unr : ∀ r : Fin (H.m - s), TileCoord.phys (L := H.L) (N := T.numSlots) ⟨x, hxU⟩ r ∈ Srest := fun r => by
    refine Finset.mem_erase.mpr ⟨by simp, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hphys_inv.1 x hx_rem hx_nt hxU r⟩⟩
  have hω'_phys : ∀ (u : (c : {c // c ∈ Srest}) → TileVal H.L T.numSlots T.U_phys (H.m - s) c.1)
      (z : {a // a ∈ T.U_phys}) (r : Fin (H.m - s)) (hc : TileCoord.phys (L := H.L) (N := T.numSlots) z r ∈ Srest),
      ω' u (.phys z r) = u ⟨.phys z r, hc⟩ := fun u z r hc => by
    dsimp only [ω', stepOverride]; rw [dite_eq_right (by simp), dite_eq_left hc]
  have hE1_bd : ∑ u ∈ E₁, wt u ≤ 2 * T.t ^ (1 - 2 * Freedman.aPar) := by
    have hc0 : TileCoord.phys (L := H.L) (N := T.numSlots) ⟨x, hxU⟩ ⟨0, Nat.sub_pos_of_lt T.hs_lt⟩ ∈ Srest :=
      hx_unr ⟨0, Nat.sub_pos_of_lt T.hs_lt⟩
    let indTrue : Bool → ℝ := fun b => if b = true then 1 else 0
    have hrew : ∑ u ∈ E₁, wt u = ∑ u : (c : {c // c ∈ Srest}) → TileVal H.L T.numSlots T.U_phys (H.m - s) c.1,
        wt u * indTrue (u ⟨TileCoord.phys ⟨x, hxU⟩ ⟨0, Nat.sub_pos_of_lt T.hs_lt⟩, hc0⟩) := by
      rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun u _ => ?_
      have hnf : omegaNextFlip T (ω' u) x = u ⟨TileCoord.phys ⟨x, hxU⟩ ⟨0, Nat.sub_pos_of_lt T.hs_lt⟩, hc0⟩ := by
        simp only [omegaNextFlip, hxU, ↓reduceDIte]; exact hω'_phys u ⟨x, hxU⟩ _ hc0
      rw [hnf]; dsimp only [indTrue]; cases (u ⟨TileCoord.phys ⟨x, hxU⟩ ⟨0, Nat.sub_pos_of_lt T.hs_lt⟩, hc0⟩ : Bool) <;> simp
    rw [hrew]
    have hsing := sum_restCoords_single (tileP T) Srest hc0
      (fun u => indTrue (u ⟨TileCoord.phys ⟨x, hxU⟩ ⟨0, Nat.sub_pos_of_lt T.hs_lt⟩, hc0⟩))
      indTrue (fun _ => rfl)
    simp only [smul_eq_mul] at hsing; rw [hsing]
    change ∑ b : Bool, (tileP T).margin (TileCoord.phys ⟨x, hxU⟩ ⟨0, Nat.sub_pos_of_lt T.hs_lt⟩) b * indTrue b ≤ _
    rw [Fintype.sum_bool]
    have hm_t : (tileP T).margin (TileCoord.phys ⟨x, hxU⟩ ⟨0, Nat.sub_pos_of_lt T.hs_lt⟩) true = Replay.flipProb P.q s := by
      simp [tileP, tileProbSpace, Replay.flipStepWeight]
    simp only [indTrue, ite_true, Bool.false_eq_true, ite_false, mul_one, mul_zero, add_zero, hm_t]
    exact (cascade_reversal_and_second_mark_probs hs1 T.hs_lt (of_decide_eq_true hlate) H.hqm_le).1
  have hEret_bd : ∑ u ∈ E_ret, wt u ≤ 4 * T.t ^ (2 - 4 * Freedman.aPar) := by
    have h1le : 1 ≤ H.m - s := Nat.sub_pos_of_lt T.hs_lt
    have hfilt : E_ret = Finset.univ.filter (fun u =>
        u ⟨TileCoord.phys ⟨x, hxU⟩ ⟨0, h1le⟩, hx_unr ⟨0, h1le⟩⟩ = true ∧
        horizonFlipXor (fun r : Fin (H.m - s - 1) =>
          u ⟨TileCoord.phys ⟨x, hxU⟩ ⟨1 + r.val, by omega⟩, hx_unr ⟨1 + r.val, by omega⟩⟩) = true) := by
      ext u; simp only [E_ret, Finset.mem_filter, Finset.mem_univ, true_and]
      have hnf : omegaNextFlip T (ω' u) x = u ⟨TileCoord.phys ⟨x, hxU⟩ ⟨0, h1le⟩, hx_unr ⟨0, h1le⟩⟩ := by
        simp only [omegaNextFlip, hxU, ↓reduceDIte]; exact hω'_phys u ⟨x, hxU⟩ _ _
      rw [hnf]; refine and_congr_right fun htrue => ?_
      have hfin : omegaFinalSign T st.savedSign (ω' u) x =
          xor (st.savedSign x) (xor true (horizonFlipXor fun r : Fin (H.m - s - 1) =>
            u ⟨TileCoord.phys ⟨x, hxU⟩ ⟨1 + r.val, by omega⟩, hx_unr ⟨1 + r.val, by omega⟩⟩)) := by
        simp only [omegaFinalSign, hxU, ↓reduceDIte]; congr 1
        rw [horizonFlipXor_peel h1le (fun r => ω' u (.phys ⟨x, hxU⟩ r)),
          hω'_phys u ⟨x, hxU⟩ ⟨0, h1le⟩ (hx_unr ⟨0, h1le⟩), htrue]
        congr 1; exact congrArg horizonFlipXor (funext fun r => hω'_phys u ⟨x, hxU⟩ _ _)
      rw [hfin]
      cases st.savedSign x <;> cases horizonFlipXor (fun r : Fin (H.m - s - 1) =>
        u ⟨TileCoord.phys ⟨x, hxU⟩ ⟨1 + r.val, by omega⟩, hx_unr ⟨1 + r.val, by omega⟩⟩) <;> simp
    rw [hfilt]
    exact restCoords_flip_and_xor_prob_le hlate hs1 Srest h1le (hx_unr ⟨0, h1le⟩)
      (fun r => hx_unr ⟨1 + r.val, by omega⟩) (fun r h => by have hv := congrArg Fin.val (TileCoord.phys.inj h).2; dsimp at hv; omega)
  have hEoth_bd : ∀ z ∈ BallX, ∑ u ∈ E_oth z, wt u ≤ 4 * T.t ^ (2 - 4 * Freedman.aPar) := fun z hz => by
    rcases Finset.mem_filter.mp hz with ⟨hzel, hzne, hdz⟩
    have hz_act : z ∈ st.curSt.activeSet := (Finset.mem_sdiff.mp hzel).1
    have hzU : z ∈ T.U_phys := (T.hU_cascade_closed x hx_tile z hdz).1
    have h1le : 1 ≤ H.m - s := Nat.sub_pos_of_lt T.hs_lt
    have hz_unr_pos : ∀ r : Fin (H.m - s), 0 < r.val → TileCoord.phys (L := H.L) (N := T.numSlots) ⟨z, hzU⟩ r ∈ Srest := fun r hr =>
      Finset.mem_erase.mpr ⟨by simp, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (hphys_inv.2 z hz_act hzU).1 r hr⟩⟩
    have hdisj_any : ∀ r : Fin (H.m - s), TileCoord.phys (L := H.L) (N := T.numSlots) ⟨z, hzU⟩ r ≠
        TileCoord.phys (L := H.L) (N := T.numSlots) ⟨x, hxU⟩ ⟨0, h1le⟩ := fun r h =>
      hzne (congrArg Subtype.val (TileCoord.phys.inj h).1)
    by_cases hz0 : TileCoord.phys (L := H.L) (N := T.numSlots) ⟨z, hzU⟩ ⟨0, h1le⟩ ∈ st.readCoords
    · have hz0_val : ω (.phys ⟨z, hzU⟩ ⟨0, h1le⟩) = false := (hphys_inv.2 z hz_act hzU).2 hz0 hlate hs1
      have hz0_nS : TileCoord.phys (L := H.L) (N := T.numSlots) ⟨z, hzU⟩ ⟨0, h1le⟩ ∉ Srest := fun h =>
        (Finset.mem_sdiff.mp (Finset.mem_of_mem_erase h)).2 hz0
      have h1r_lt : ∀ r : Fin (H.m - s - 1), 1 + r.val < H.m - s := fun r => by have := r.isLt; omega
      have h1r_pos : ∀ r : Fin (H.m - s - 1), 0 < (⟨1 + r.val, h1r_lt r⟩ : Fin (H.m - s)).val := fun r => Nat.add_pos_left Nat.one_pos r.val
      have hfilt : E_oth z = Finset.univ.filter (fun u =>
          u ⟨TileCoord.phys ⟨x, hxU⟩ ⟨0, h1le⟩, hx_unr ⟨0, h1le⟩⟩ = true ∧
          horizonFlipXor (fun r : Fin (H.m - s - 1) =>
            u ⟨TileCoord.phys ⟨z, hzU⟩ ⟨1 + r.val, h1r_lt r⟩, hz_unr_pos ⟨1 + r.val, h1r_lt r⟩ (h1r_pos r)⟩) = true) := by
        ext u; simp only [E_oth, Finset.mem_filter, Finset.mem_univ, true_and]
        have hnf : omegaNextFlip T (ω' u) x = u ⟨TileCoord.phys ⟨x, hxU⟩ ⟨0, h1le⟩, hx_unr ⟨0, h1le⟩⟩ := by
          simp only [omegaNextFlip, hxU, ↓reduceDIte]; exact hω'_phys u ⟨x, hxU⟩ _ _
        rw [hnf]; refine and_congr_right fun _ => ?_
        have hfin : omegaFinalSign T st.savedSign (ω' u) z =
            xor (st.savedSign z) (horizonFlipXor fun r : Fin (H.m - s - 1) =>
              u ⟨TileCoord.phys ⟨z, hzU⟩ ⟨1 + r.val, h1r_lt r⟩, hz_unr_pos ⟨1 + r.val, h1r_lt r⟩ (h1r_pos r)⟩) := by
          simp only [omegaFinalSign, hzU, ↓reduceDIte]; congr 1
          rw [horizonFlipXor_peel h1le (fun r => ω' u (.phys ⟨z, hzU⟩ r))]
          have hf0 : ω' u (.phys ⟨z, hzU⟩ ⟨0, h1le⟩) = false := by
            dsimp only [ω', stepOverride]; rw [dite_eq_right (by simp), dite_eq_right hz0_nS]; exact hz0_val
          rw [hf0, Bool.false_xor]
          exact congrArg horizonFlipXor (funext fun r => hω'_phys u ⟨z, hzU⟩ ⟨1 + r.val, h1r_lt r⟩ (hz_unr_pos _ (h1r_pos r)))
        rw [hfin]; cases st.savedSign z <;> cases horizonFlipXor (fun r : Fin (H.m - s - 1) =>
          u ⟨TileCoord.phys ⟨z, hzU⟩ ⟨1 + r.val, h1r_lt r⟩, hz_unr_pos ⟨1 + r.val, h1r_lt r⟩ (h1r_pos r)⟩) <;> simp
      rw [hfilt]
      exact restCoords_flip_and_xor_prob_le hlate hs1 Srest h1le (hx_unr ⟨0, h1le⟩)
        (fun r => hz_unr_pos ⟨1 + r.val, h1r_lt r⟩ (h1r_pos r)) (fun r => hdisj_any _)
    · have hz_all : ∀ r : Fin (H.m - s), TileCoord.phys (L := H.L) (N := T.numSlots) ⟨z, hzU⟩ r ∈ Srest := fun r => by
        by_cases hr0 : r.val = 0
        · have heq : r = ⟨0, h1le⟩ := Fin.ext hr0; rw [heq]
          exact Finset.mem_erase.mpr ⟨by simp, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hz0⟩⟩
        · exact hz_unr_pos r (Nat.pos_of_ne_zero hr0)
      have hfilt : E_oth z = Finset.univ.filter (fun u =>
          u ⟨TileCoord.phys ⟨x, hxU⟩ ⟨0, h1le⟩, hx_unr ⟨0, h1le⟩⟩ = true ∧
          horizonFlipXor (fun r : Fin (H.m - s - 0) =>
            u ⟨TileCoord.phys ⟨z, hzU⟩ ⟨0 + r.val, by omega⟩, hz_all ⟨0 + r.val, by omega⟩⟩) = true) := by
        ext u; simp only [E_oth, Finset.mem_filter, Finset.mem_univ, true_and]
        have hnf : omegaNextFlip T (ω' u) x = u ⟨TileCoord.phys ⟨x, hxU⟩ ⟨0, h1le⟩, hx_unr ⟨0, h1le⟩⟩ := by
          simp only [omegaNextFlip, hxU, ↓reduceDIte]; exact hω'_phys u ⟨x, hxU⟩ _ _
        rw [hnf]; refine and_congr_right fun _ => ?_
        have hfin : omegaFinalSign T st.savedSign (ω' u) z =
            xor (st.savedSign z) (horizonFlipXor fun r : Fin (H.m - s - 0) =>
              u ⟨TileCoord.phys ⟨z, hzU⟩ ⟨0 + r.val, by omega⟩, hz_all ⟨0 + r.val, by omega⟩⟩) := by
          simp only [omegaFinalSign, hzU, ↓reduceDIte]; congr 1
          exact congrArg horizonFlipXor (funext fun r => by
            rw [hω'_phys u ⟨z, hzU⟩ r (hz_all r)]; congr 1; ext; simp)
        rw [hfin]; cases st.savedSign z <;> cases horizonFlipXor (fun r : Fin (H.m - s - 0) =>
          u ⟨TileCoord.phys ⟨z, hzU⟩ ⟨0 + r.val, by omega⟩, hz_all ⟨0 + r.val, by omega⟩⟩) <;> simp
      rw [hfilt]
      exact restCoords_flip_and_xor_prob_le hlate hs1 Srest (Nat.zero_le _) (hx_unr ⟨0, h1le⟩)
        (fun r => hz_all ⟨0 + r.val, by omega⟩) (fun r => hdisj_any _)
  have hwt_nn : ∀ u, 0 ≤ wt u := fun u => Finset.prod_nonneg fun c _ => (tileP T).margin_nonneg c.1 (u c)
  have hBall_card : BallX.card + 1 ≤ m_ball := by
    let FullBall := Finset.univ.filter fun z : Torus3D H.L => ResetGeom.torusLinfDist H.L x z ≤ (T.B_cap + 1) * T.R0
    have hsub : insert x BallX ⊆ FullBall := by
      intro z hz; rcases Finset.mem_insert.mp hz with rfl | hzb
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [torusLinfDist_self]; exact Nat.zero_le _⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hzb).2.2⟩
    have hx_nB : x ∉ BallX := fun h => (Finset.mem_filter.mp h).2.1 rfl
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem hx_nB] at hcard
    exact hcard.trans (card_torusLinfBall_le H.L x ((T.B_cap + 1) * T.R0))
  have hE2_bd : ∑ u ∈ E₂, wt u ≤ 4 * (m_ball : ℝ) * T.t ^ (2 - 4 * Freedman.aPar) := by
    have hun := sum_union_biUnion_le E_ret BallX E_oth wt hwt_nn
    have hoth_sum : ∑ z ∈ BallX, ∑ u ∈ E_oth z, wt u ≤ (BallX.card : ℝ) * (4 * T.t ^ (2 - 4 * Freedman.aPar)) :=
      (Finset.sum_le_sum hEoth_bd).trans (by simp)
    have h1 : (∑ u ∈ E_ret, wt u) + ∑ z ∈ BallX, ∑ u ∈ E_oth z, wt u ≤
        ((BallX.card + 1 : ℕ) : ℝ) * (4 * T.t ^ (2 - 4 * Freedman.aPar)) := by push_cast; linarith
    calc ∑ u ∈ E₂, wt u ≤ ((BallX.card + 1 : ℕ) : ℝ) * (4 * T.t ^ (2 - 4 * Freedman.aPar)) := hun.trans h1
      _ ≤ (m_ball : ℝ) * (4 * T.t ^ (2 - 4 * Freedman.aPar)) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hBall_card) (mul_nonneg (by norm_num) (Real.rpow_nonneg T.t_pos.le _))
      _ = 4 * (m_ball : ℝ) * T.t ^ (2 - 4 * Freedman.aPar) := by ring
  have hB1 : 1 ≤ T.B_cap := by have := T.hB_ge; omega
  have hab_in : ∀ u ∈ E₁, (bfsCascade T.B_cap T.R0 eligible st.savedSign (omegaFinalSign T st.savedSign (ω' u)) x).aborted = true → u ∈ E₂ := by
    intro u huE1 hab
    have hex := (bfsCascade_extra_invariants T.B_cap T.R0 hB1 eligible st.savedSign (omegaFinalSign T st.savedSign (ω' u)) x).2.2.2.2.2 hab
    rcases hex with ⟨z, hzel, hzne, hdz, hfl⟩
    have hzB : z ∈ BallX := Finset.mem_filter.mpr ⟨hzel, hzne, hdz⟩
    exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨z, hzB, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp huE1).2, hfl⟩⟩)
  refine ⟨hE1_bd, hE2_bd, fun u huE1 hu_nE2 => ?_, hab_in⟩
  intro finSign cs
  have hab : cs.aborted = false := by
    cases h : cs.aborted with
    | false => rfl
    | true => exact absurd (hab_in u huE1 h) hu_nE2
  have hextra := bfsCascade_extra_invariants T.B_cap T.R0 hB1 eligible st.savedSign finSign x
  have hbase := bfsCascade_invariants T.B_cap T.R0 hB1 eligible st.savedSign finSign x
  have hmk_eq : cs.marked = {x} := by
    ext z; simp only [Finset.mem_singleton]; constructor
    · intro hzm
      rcases hextra.2.2.2.1 z hzm with rfl | ⟨hzel, hfl⟩
      · rfl
      · by_contra hzne
        have hzB : z ∈ BallX := Finset.mem_filter.mpr ⟨hzel, hzne, hbase.2.1 z (hbase.2.2.1 hzm)⟩
        exact hu_nE2 (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨z, hzB,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp huE1).2, hfl⟩⟩))
    · rintro rfl; exact hextra.1
  have hfin_x : finSign x = xor (st.savedSign x) true := by
    have hne : finSign x ≠ st.savedSign x := fun heq =>
      hu_nE2 (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp huE1).2, heq⟩))
    cases h1 : finSign x <;> cases h2 : st.savedSign x <;> simp_all
  refine ⟨hab, hmk_eq, hfin_x, fun z hzq hzne => hextra.2.2.1 z hzq (by rw [hmk_eq]; simp [hzne])⟩

/-- Displacement ball of radius `(B_cap + 1) * R0` centered at `0` on `Torus3D H.L`. -/
def cascadeDispBall (T : TileConfig P H s l) : Finset (Torus3D H.L) :=
  Finset.univ.filter fun δ : Torus3D H.L => ResetGeom.torusLinfDist H.L 0 δ ≤ (T.B_cap + 1) * T.R0

lemma card_cascadeDispBall_le (T : TileConfig P H s l) :
    (cascadeDispBall T).card ≤ (2 * ((T.B_cap + 1) * T.R0) + 1) ^ 3 :=
  card_torusLinfBall_le H.L 0 ((T.B_cap + 1) * T.R0)

lemma m_ball_rpow_le (T : TileConfig P H s l) :
    (((2 * ((T.B_cap + 1) * T.R0) + 1) ^ 3 : ℕ) : ℝ) ≤
      (5 * ((T.B_cap + 1) : ℝ)) ^ 3 * T.t ^ (-(3 * Freedman.uPar)) := by
  have ht0 := T.t_pos; have ht1 := T.t_le_one
  have hu_ge1 : (1 : ℝ) ≤ T.t ^ (-Freedman.uPar) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos ht0 ht1 (by unfold Freedman.uPar; norm_num)
  have hR0_le : (T.R0 : ℝ) ≤ 2 * T.t ^ (-Freedman.uPar) := by
    have := Nat.ceil_lt_add_one (Real.rpow_nonneg ht0.le (-Freedman.uPar))
    unfold TileConfig.R0; linarith
  have hB1 : (1 : ℝ) ≤ (T.B_cap + 1 : ℝ) := by exact_mod_cast Nat.succ_pos T.B_cap
  have hlin : (2 * ((T.B_cap + 1) * T.R0) + 1 : ℝ) ≤ (5 * ((T.B_cap + 1) : ℝ)) * T.t ^ (-Freedman.uPar) := by
    have hmul : (2 : ℝ) * ((T.B_cap + 1) : ℝ) * (T.R0 : ℝ) ≤ 4 * ((T.B_cap + 1) : ℝ) * T.t ^ (-Freedman.uPar) := by nlinarith
    nlinarith
  have hpow : ((2 * ((T.B_cap + 1) * T.R0) + 1 : ℝ)) ^ 3 ≤ ((5 * ((T.B_cap + 1) : ℝ)) * T.t ^ (-Freedman.uPar)) ^ 3 :=
    pow_le_pow_left₀ (by positivity) hlin 3
  have hrpow : (T.t ^ (-Freedman.uPar)) ^ 3 = T.t ^ (-(3 * Freedman.uPar)) := by
    rw [← Real.rpow_natCast (T.t ^ (-Freedman.uPar)) 3, ← Real.rpow_mul ht0.le]; congr 1; push_cast; ring
  push_cast; rw [mul_pow, hrpow] at hpow; exact hpow

/-- Displacement-indexed physical cascade / single-slot coefficient `C_disp δ δ'` at slot `x`
(equals `0` if aborted or outside `Z × Z`, equals `γ / √t` at `(0, 0)` on non-cascade steps). -/
def stepDispC (T : TileConfig P H s l) (st : TileExecState P H T) (x : Torus3D H.L)
    (ξ : Bool) (ω' : TileOmega P H T) (δ δ' : Torus3D H.L) : ℂ :=
  if (st.curSt.site x).kind = .terminal then 0
  else if (st.curSt.site x).kind = .auxiliary ∨ T.allAux = true then
    if δ = 0 ∧ δ' = 0 then slotGamma T st x ξ false / (Real.sqrt T.t : ℂ) else 0
  else
    let f_next := omegaNextFlip T ω' x
    if T.isLate = true ∧ 1 ≤ s ∧ f_next = true then
      let finSign := omegaFinalSign T st.savedSign ω'
      let cs := bfsCascade T.B_cap T.R0 (st.curSt.activeSet \ st.curSt.pendingSet) st.savedSign finSign x
      if cs.aborted then 0
      else if h1 : x + δ ∈ cs.queried then
        if h2 : x + δ' ∈ cs.queried then
          let Z := cs.queried
          let dZ : Torus3D H.L → ℂ := fun z =>
            if z ∈ Z then ((P.σ * Anderson3D.signVal (finSign z) : ℝ) : ℂ) - tilePhysDiag T st z else 0
          let G_ZZ := TrialUpdates.blockSub st.fullG Z
          let D_Z : Matrix {z // z ∈ Z} {z // z ∈ Z} ℂ := Matrix.diagonal fun z => dZ z.1
          let B_Z : Matrix {z // z ∈ Z} {z // z ∈ Z} ℂ := D_Z * (1 + G_ZZ * D_Z)⁻¹
          B_Z ⟨x + δ, h1⟩ ⟨x + δ', h2⟩ / ((Real.sqrt T.t : ℂ) * st.sqrtA (x + δ) * st.sqrtA (x + δ'))
        else 0
      else 0
    else if δ = 0 ∧ δ' = 0 then slotGamma T st x ξ f_next / (Real.sqrt T.t : ℂ) else 0

/-- Idealized single-slot displacement coefficient `C_ideal δ δ'` (`= γ / √t` at `(0, 0)` only). -/
def stepIdealC (T : TileConfig P H s l) (st : TileExecState P H T) (x : Torus3D H.L)
    (ξ : Bool) (ω' : TileOmega P H T) (δ δ' : Torus3D H.L) : ℂ :=
  if (st.curSt.site x).kind = .terminal then 0
  else if δ = 0 ∧ δ' = 0 then slotGamma T st x ξ (omegaNextFlip T ω' x) / (Real.sqrt T.t : ℂ)
  else 0

/-- `E₁ \ E₂` single-mark cascade Woodbury perturbation bound (`C_phys` vs idealized `γ_ord / √t`). -/
private lemma tile_cascade_E1_perturb_bound {A_pass C_pre : ℝ} {T : TileConfig P H s l} {st : TileExecState P H T}
    (hpre : TilePrestateCond P H T A_pass C_pre st)
    (ht_small : T.t ^ (1 - 2 * Freedman.aPar) ≤ 1 / 2)
    (ht_U : 2 * C_pre * T.t ^ Freedman.aStarPar ≤ 1 / 2)
    (hlam_r : 2 * P.C_r * H.lam ≤ 1 / 2)
    (hneum_ord : ((C_pre + P.C_r) / P.c_A) * (4 * P.C_A * H.lam) ≤ 1 / 2)
    {x : Torus3D H.L} (hx_rem : x ∈ st.remSlots) (hx_act : x ∈ st.curSt.activeSet)
    (hx_coup : (st.curSt.site x).kind = .coupled) (finSign : Torus3D H.L → Bool)
    (_hab : (bfsCascade T.B_cap T.R0 (st.curSt.activeSet \ st.curSt.pendingSet) st.savedSign finSign x).aborted = false)
    (hmk_eq : (bfsCascade T.B_cap T.R0 (st.curSt.activeSet \ st.curSt.pendingSet) st.savedSign finSign x).marked = {x})
    (hfinx : finSign x = xor (st.savedSign x) true)
    (hZ_sub : (bfsCascade T.B_cap T.R0 (st.curSt.activeSet \ st.curSt.pendingSet) st.savedSign finSign x).queried ⊆ st.curSt.activeSet)
    (hd_unm : ∀ z ∈ (bfsCascade T.B_cap T.R0 (st.curSt.activeSet \ st.curSt.pendingSet) st.savedSign finSign x).queried,
      finSign z = st.savedSign z →
      ‖((P.σ * Anderson3D.signVal (finSign z) : ℝ) : ℂ) - tilePhysDiag T st z‖ ≤ (C_pre + 1 + P.C_r) * Real.sqrt T.t)
    (hsm : ((C_pre + P.C_r) / P.c_A) * ∑ z : {z // z ∈ (bfsCascade T.B_cap T.R0 (st.curSt.activeSet \ st.curSt.pendingSet) st.savedSign finSign x).queried},
      ‖((P.σ * Anderson3D.signVal (finSign z.1) : ℝ) : ℂ) - tilePhysDiag T st z.1‖ ≤ 1 / 2) :
    let cs := bfsCascade T.B_cap T.R0 (st.curSt.activeSet \ st.curSt.pendingSet) st.savedSign finSign x
    let Z := cs.queried
    let dZ : Torus3D H.L → ℂ := fun z =>
      if z ∈ Z then ((P.σ * Anderson3D.signVal (finSign z) : ℝ) : ℂ) - tilePhysDiag T st z else 0
    let G_ZZ := TrialUpdates.blockSub st.fullG Z
    let B_Z : Matrix {z // z ∈ Z} {z // z ∈ Z} ℂ := Matrix.diagonal (fun z => dZ z.1) * (1 + G_ZZ * Matrix.diagonal (fun z => dZ z.1))⁻¹
    let C_phys : {z // z ∈ Z} → {z // z ∈ Z} → ℂ := fun z z' =>
      B_Z z z' / ((Real.sqrt T.t : ℂ) * st.sqrtA z.1 * st.sqrtA z'.1)
    let γ_ord := ((coupledSlotUpdate P H s (st.curSt.site x) (st.savedSign x) true).2.2.1 : ℂ) /
      (1 + ((coupledSlotUpdate P H s (st.curSt.site x) (st.savedSign x) true).2.2.1 : ℂ) * tileDiagU T st x)
    ∀ z z' : {z // z ∈ Z},
      ‖C_phys z z' - (if z.1 = x ∧ z'.1 = x then γ_ord / (Real.sqrt T.t : ℂ) else 0)‖ ≤
        (4 * (C_pre + 1 + 2 * P.C_r) / P.c_A) * (((2 * ((T.B_cap + 1) * T.R0) + 1) ^ 3 : ℕ) : ℝ) := by
  intro cs Z dZ G_ZZ B_Z C_phys γ_ord z z'
  have ht0 := T.t_pos; have ht1 := T.t_le_one; have hcA := P.hcA_pos
  have hCA : 0 < P.C_A := lt_of_lt_of_le hcA P.hcA_le
  have hCr : 0 < P.C_r := lt_of_lt_of_le P.hcr_pos P.hcr_le
  have hC0 : 0 < C_pre := lt_of_lt_of_le zero_lt_one hpre.hC_ge1
  have hlam_nn : 0 ≤ H.lam := Real.sqrt_nonneg _
  have hB1 : 1 ≤ T.B_cap := by have := T.hB_ge; omega
  have hbase := bfsCascade_invariants T.B_cap T.R0 hB1 (st.curSt.activeSet \ st.curSt.pendingSet) st.savedSign finSign x
  have hextra := bfsCascade_extra_invariants T.B_cap T.R0 hB1 (st.curSt.activeSet \ st.curSt.pendingSet) st.savedSign finSign x
  have hxZ : x ∈ Z := hextra.2.1
  have ht_le_sq : T.t ≤ Real.sqrt T.t := by
    have h1 : Real.sqrt T.t ≤ 1 := (Real.sqrt_le_sqrt ht1).trans_eq Real.sqrt_one
    nlinarith [Real.mul_self_sqrt ht0.le, Real.sqrt_nonneg T.t]
  have hG_bd : ∀ a b : {z // z ∈ Z}, ‖G_ZZ a b‖ ≤ (C_pre + P.C_r) / P.c_A := fun a b => by
    change ‖st.fullG a.1 b.1‖ ≤ _
    have h1 := tilePrestate_active_G_decay hpre (hZ_sub a.2) (hZ_sub b.2)
    exact le_trans (by simpa using mul_le_mul_of_nonneg_right (torusSpatialWeight_ge1 H.L a.1 b.1) (norm_nonneg (st.fullG a.1 b.1))) h1
  have hsqA_lo : ∀ a ∈ Z, P.c_A ≤ ‖st.sqrtA a‖ ^ 2 := fun a ha => by
    have h := hpre.hsqA a (hZ_sub ha)
    have hn : ‖st.sqrtA a‖ ^ 2 = ‖tileSiteA T st a‖ := by rw [← h, norm_mul, sq]
    rw [hn]; exact (hpre.hA_bounds a (hZ_sub ha)).1
  have hsqA_prod : ∀ a b : {z // z ∈ Z}, P.c_A ≤ ‖st.sqrtA a.1 * st.sqrtA b.1‖ := fun a b => by
    rw [norm_mul]
    have h1 := Real.sqrt_le_sqrt (hsqA_lo a.1 a.2); have h2 := Real.sqrt_le_sqrt (hsqA_lo b.1 b.2)
    rw [Real.sqrt_sq (norm_nonneg _)] at h1 h2
    calc P.c_A = Real.sqrt P.c_A * Real.sqrt P.c_A := (Real.mul_self_sqrt hcA.le).symm
      _ ≤ ‖st.sqrtA a.1‖ * ‖st.sqrtA b.1‖ := mul_le_mul h1 h2 (Real.sqrt_nonneg _) (norm_nonneg _)
  set upd := coupledSlotUpdate P H s (st.curSt.site x) (st.savedSign x) true
  set δy_ord := upd.2.1; set Δ := upd.2.2.1
  have hclk : (st.curSt.site x).clockIdx = s := hpre.hclock_rem x hx_rem hx_coup
  have ha_eq : (st.curSt.site x).a = Replay.reportVal P.σ P.q H.m s (Anderson3D.signVal (st.savedSign x)) := by
    have := (hpre.hcoup_cons x hx_act hx_coup).2; rwa [hclk] at this
  have hΔ_bd : |Δ| ≤ 2 * H.lam := by
    have hΔeq : Δ = Replay.reportVal P.σ P.q H.m (s + 1) (if true then -Anderson3D.signVal (st.savedSign x) else Anderson3D.signVal (st.savedSign x)) -
        Replay.reportVal P.σ P.q H.m s (Anderson3D.signVal (st.savedSign x)) := by
      dsimp only [Δ, upd, coupledSlotUpdate]; rw [signVal_xor_eq, ha_eq]; rfl
    rw [hΔeq]; exact (coupled_delta_bounds T (st.savedSign x) true ht_small).1
  have hden_r : (1 / 2 : ℝ) ≤ ‖1 - (Δ : ℂ) * (st.curSt.site x).rExact‖ := by
    have hpr : ‖(Δ : ℂ) * (st.curSt.site x).rExact‖ ≤ 1 / 2 := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact (mul_le_mul hΔ_bd (hpre.hr_bounds x hx_act).2 (norm_nonneg _) (by positivity)).trans (by linarith)
    have htri := norm_add_le (1 - (Δ : ℂ) * (st.curSt.site x).rExact) ((Δ : ℂ) * (st.curSt.site x).rExact)
    rw [sub_add_cancel, norm_one] at htri; linarith
  have h1r_ne : 1 - (Δ : ℂ) * (st.curSt.site x).rExact ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) hden_r)
  have hden_U : (1 / 2 : ℝ) ≤ ‖1 + (Δ : ℂ) * tileDiagU T st x‖ := by
    have hpr : ‖(Δ : ℂ) * tileDiagU T st x‖ ≤ 1 / 2 := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have h2 : |Δ| ≤ 2 := hΔ_bd.trans (by linarith [lam_le_one H])
      exact (mul_le_mul h2 (hpre.hU_cap x hx_act) (norm_nonneg _) (by norm_num)).trans (by linarith)
    have htri := norm_add_le (1 + (Δ : ℂ) * tileDiagU T st x) (-((Δ : ℂ) * tileDiagU T st x))
    rw [add_neg_cancel_right, norm_one, norm_neg] at htri; linarith
  have hU_ne : 1 + (Δ : ℂ) * tileDiagU T st x ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) hden_U)
  have hδy_le : ‖δy_ord‖ ≤ 4 * P.C_A * H.lam := by
    dsimp only [δy_ord, upd, coupledSlotUpdate]
    rw [norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have hAx : ‖Replay.A_coupled (st.curSt.site x).a T.t (st.curSt.site x).rExact‖ ≤ P.C_A := by
      have := (hpre.hA_bounds x hx_act).2; rwa [tileSiteA, ite_eq_left hx_coup, hpre.hpm_rem x hx_rem hx_act, one_mul] at this
    calc _ ≤ (P.C_A * (2 * H.lam)) / (1 / 2 : ℝ) :=
          div_le_div₀ (by positivity) (mul_le_mul hAx hΔ_bd (abs_nonneg _) hCA.le) (by norm_num) hden_r
      _ = 4 * P.C_A * H.lam := by ring
  let d0 : {a // a ∈ Z} → ℂ := fun a => if a.1 = x then δy_ord else 0
  have hd0_sm : ((C_pre + P.C_r) / P.c_A) * ∑ a : {a // a ∈ Z}, ‖d0 a‖ ≤ 1 / 2 := by
    have hsum0 : ∑ a : {a // a ∈ Z}, ‖d0 a‖ = ‖δy_ord‖ := by
      rw [Finset.sum_eq_single ⟨x, hxZ⟩]
      · simp [d0]
      · intro a _ ha; simp [d0, show a.1 ≠ x from fun h => ha (Subtype.ext h)]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hsum0]; exact (mul_le_mul_of_nonneg_left hδy_le (by positivity)).trans hneum_ord
  have hsm' : ((C_pre + P.C_r) / P.c_A) * ∑ a : {a // a ∈ Z}, ‖dZ a.1‖ ≤ 1 / 2 := by
    convert hsm using 2; exact Finset.sum_congr rfl fun a _ => by simp [dZ, a.2]
  have hpert := (TrialUpdates.cascade_BZ_entry_and_perturb_bounds G_ZZ (fun a => dZ a.1) d0
    (by positivity : 0 ≤ (C_pre + P.C_r) / P.c_A) hG_bd (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1) hsm' hd0_sm).2.2.2 z z'
  have hpm_x := hpre.hpm_rem x hx_rem hx_act
  have ha_cons : (st.curSt.site x).a ^ 2 + T.t = H.lam ^ 2 := by
    rw [H.lam_sq]; have := (hpre.hcoup_cons x hx_act hx_coup).1; rwa [hpm_x, one_mul] at this
  have ha'_cons : ((st.curSt.site x).a + Δ) ^ 2 + P.q * T.t = H.lam ^ 2 := by
    rw [H.lam_sq, show (st.curSt.site x).a + Δ = Anderson3D.signVal (xor (st.savedSign x) true) * Replay.reportMag P.σ P.q H.m (s + 1) by
      dsimp only [Δ, upd, coupledSlotUpdate]; ring]
    have hclk' : P.q * T.t = Replay.clockM P.σ P.q H.m (s + 1) := by unfold TileConfig.t HorizonConfig.clock Replay.clockM; rw [pow_succ]; ring
    rw [hclk']; exact Replay.reportVal_sq_add_clockM P.hq0 P.hq_lt1 H.hm_pos (s + 1) (signVal_sq_eq_one _)
  have hsc := TrialUpdates.coupled_slot_scalar_identities (st.curSt.site x).a T.t P.w P.q H.lam Δ
    (st.curSt.site x).rExact (st.fullG x x) P.hwq ha_cons ha'_cons h1r_ne
  have hU_eq : tileDiagU T st x = Replay.U_coupled (st.curSt.site x).a T.t (st.curSt.site x).rExact (st.fullG x x) := by
    simp [tileDiagU, hx_coup, hpm_x]
  have hB0_eq : (Matrix.diagonal d0 * (1 + G_ZZ * Matrix.diagonal d0)⁻¹) z z' =
      if z.1 = x ∧ z'.1 = x then st.sqrtA x * st.sqrtA x * γ_ord else 0 := by
    have hden_g : 1 + δy_ord * st.fullG x x ≠ 0 := by
      have h4 := hsc.2.2.2.1; rw [hsc.2.2.1] at h4
      change 1 + (Replay.A_coupled (st.curSt.site x).a T.t (st.curSt.site x).rExact * (Δ : ℂ) / (1 - (Δ : ℂ) * (st.curSt.site x).rExact)) * st.fullG x x ≠ 0
      rw [h4]; exact div_ne_zero (by rwa [← hU_eq]) h1r_ne
    have hrat : δy_ord / (1 + δy_ord * st.fullG x x) = st.sqrtA x * st.sqrtA x * γ_ord := by
      have hAx : st.sqrtA x * st.sqrtA x = Replay.A_coupled (st.curSt.site x).a T.t (st.curSt.site x).rExact := by
        simpa [tileSiteA, hx_coup, hpm_x] using hpre.hsqA x hx_act
      have h5 := hsc.2.2.2.2 (by rwa [← hU_eq]); rw [hsc.2.2.1, ← hU_eq] at h5
      rw [hAx]; exact h5
    let xZ : {a // a ∈ Z} := ⟨x, hxZ⟩
    let Minv : Matrix {a // a ∈ Z} {a // a ∈ Z} ℂ :=
      Matrix.of fun a b => (if a = b then 1 else 0) - if b = xZ then G_ZZ a xZ * δy_ord / (1 + δy_ord * st.fullG x x) else 0
    have hR : (1 + G_ZZ * Matrix.diagonal d0) * Minv = 1 := by
      ext a b; rw [Matrix.mul_apply, Matrix.one_apply]
      have hterm : ∀ c : {a // a ∈ Z}, (1 + G_ZZ * Matrix.diagonal d0) a c =
          (if a = c then 1 else 0) + if c = xZ then G_ZZ a xZ * δy_ord else 0 := fun c => by
        simp only [Matrix.add_apply, Matrix.one_apply, Matrix.mul_diagonal, d0]
        by_cases hc : c = xZ
        · subst hc; simp [xZ]
        · simp [hc, show c.1 ≠ x from fun h => hc (Subtype.ext h)]
      simp only [hterm, add_mul, Finset.sum_add_distrib, ite_mul, one_mul, zero_mul,
        Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.sum_ite_eq', Minv, Matrix.of_apply]
      by_cases hbx : b = xZ
      · subst hbx; simp only [ite_true]; have hGxx : G_ZZ xZ xZ = st.fullG x x := rfl
        rw [hGxx]; by_cases hax : a = xZ <;> simp [hax] <;> field_simp [hden_g] <;> ring
      · simp [hbx, Ne.symm hbx]
    rw [Matrix.inv_eq_right_inv hR, Matrix.diagonal_mul]; simp only [d0, Minv, Matrix.of_apply]
    by_cases hz : z.1 = x
    · have hzx : z = xZ := Subtype.ext hz
      by_cases hz' : z'.1 = x
      · have hz'x : z' = xZ := Subtype.ext hz'
        rw [hzx, hz'x]; simp only [xZ, ite_true, and_self]
        have hGxx : G_ZZ xZ xZ = st.fullG x x := rfl
        rw [hGxx, ← hrat]; field_simp [hden_g]; ring
      · have hz'ne : z' ≠ xZ := fun h => hz' (congrArg Subtype.val h)
        simp [hz', hzx, hz'ne, Ne.symm hz'ne]
    · simp [hz]
  have hdx_diff : ‖dZ x - δy_ord‖ ≤ (1 + 2 * P.C_r) * Real.sqrt T.t := by
    have hdiagx : tilePhysDiag T st x = ((st.curSt.site x).a : ℂ) - (T.t : ℂ) * (st.curSt.site x).rExact := by
      simp [tilePhysDiag, hx_coup, hpm_x]
    have hsub : dZ x - δy_ord = (((P.σ - Replay.reportMag P.σ P.q H.m (s + 1)) * Anderson3D.signVal (xor (st.savedSign x) true) : ℝ) : ℂ) +
        ((P.q * T.t : ℝ) : ℂ) * ((st.curSt.site x).rExact / (1 - (Δ : ℂ) * (st.curSt.site x).rExact)) := by
      have ha_add : (st.curSt.site x).a + Δ = Anderson3D.signVal (xor (st.savedSign x) true) * Replay.reportMag P.σ P.q H.m (s + 1) := by
        dsimp only [Δ, upd, coupledSlotUpdate]; ring
      have hδy_eq : δy_ord = (((st.curSt.site x).a + Δ : ℝ) : ℂ) - ((P.q * T.t : ℝ) : ℂ) *
          ((st.curSt.site x).rExact / (1 - (Δ : ℂ) * (st.curSt.site x).rExact)) -
          (((st.curSt.site x).a : ℂ) - (T.t : ℂ) * (st.curSt.site x).rExact) := hsc.2.2.1.symm
      have hdzx : dZ x = ((P.σ * Anderson3D.signVal (xor (st.savedSign x) true) : ℝ) : ℂ) - tilePhysDiag T st x := by
        dsimp only [dZ]; rw [ite_eq_left hxZ, hfinx]
      rw [hdzx, hdiagx, hδy_eq, ha_add]; push_cast; ring
    rw [hsub]
    have h1 : ‖(((P.σ - Replay.reportMag P.σ P.q H.m (s + 1)) * Anderson3D.signVal (xor (st.savedSign x) true) : ℝ) : ℂ)‖ ≤ Real.sqrt T.t := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_mul]
      have : |Anderson3D.signVal (xor (st.savedSign x) true)| = 1 := by cases xor (st.savedSign x) true <;> simp [Anderson3D.signVal]
      rw [this, mul_one]; exact reportMag_terminal_diff_le T (Or.inr rfl)
    have h2 : ‖((P.q * T.t : ℝ) : ℂ) * ((st.curSt.site x).rExact / (1 - (Δ : ℂ) * (st.curSt.site x).rExact))‖ ≤ 2 * P.C_r * Real.sqrt T.t := by
      rw [norm_mul, norm_div, Complex.norm_of_nonneg (mul_nonneg P.hq0.le ht0.le)]
      have hqt : P.q * T.t ≤ Real.sqrt T.t := by nlinarith [P.hq_lt1]
      have hr' : ‖(st.curSt.site x).rExact‖ / ‖1 - (Δ : ℂ) * (st.curSt.site x).rExact‖ ≤ 2 * P.C_r := by
        calc _ ≤ P.C_r / (1 / 2 : ℝ) := div_le_div₀ hCr.le (hpre.hr_bounds x hx_act).2 (by norm_num) hden_r
          _ = 2 * P.C_r := by ring
      exact (mul_le_mul hqt hr' (div_nonneg (norm_nonneg _) (norm_nonneg _)) (Real.sqrt_nonneg _)).trans (by ring_nf; rfl)
    linarith [norm_add_le (((P.σ - Replay.reportMag P.σ P.q H.m (s + 1)) * Anderson3D.signVal (xor (st.savedSign x) true) : ℝ) : ℂ)
      (((P.q * T.t : ℝ) : ℂ) * ((st.curSt.site x).rExact / (1 - (Δ : ℂ) * (st.curSt.site x).rExact)))]
  have hsum_diff : ∑ a : {a // a ∈ Z}, ‖dZ a.1 - d0 a‖ ≤
      (((2 * ((T.B_cap + 1) * T.R0) + 1) ^ 3 : ℕ) : ℝ) * (C_pre + 1 + 2 * P.C_r) * Real.sqrt T.t := by
    calc ∑ a : {a // a ∈ Z}, ‖dZ a.1 - d0 a‖
        ≤ ∑ _a : {a // a ∈ Z}, (C_pre + 1 + 2 * P.C_r) * Real.sqrt T.t := Finset.sum_le_sum fun a _ => by
          by_cases hax : a.1 = x
          · rw [show d0 a = δy_ord by simp [d0, hax], hax]; linarith [hdx_diff, show 0 ≤ C_pre * Real.sqrt T.t by positivity]
          · simp only [d0, hax, ↓reduceIte, sub_zero, dZ, a.2]
            have hnm : a.1 ∉ cs.marked := by rw [hmk_eq]; simp [hax]
            linarith [hd_unm a.1 a.2 (hextra.2.2.1 a.1 a.2 hnm), show 0 ≤ P.C_r * Real.sqrt T.t by positivity]
      _ = (Z.card : ℝ) * ((C_pre + 1 + 2 * P.C_r) * Real.sqrt T.t) := by simp
      _ ≤ (((2 * ((T.B_cap + 1) * T.R0) + 1) ^ 3 : ℕ) : ℝ) * ((C_pre + 1 + 2 * P.C_r) * Real.sqrt T.t) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hbase.2.2.2.2) (by positivity)
      _ = _ := by ring
  have hB_diff : ‖B_Z z z' - (if z.1 = x ∧ z'.1 = x then st.sqrtA x * st.sqrtA x * γ_ord else 0)‖ ≤
      4 * (((2 * ((T.B_cap + 1) * T.R0) + 1) ^ 3 : ℕ) : ℝ) * (C_pre + 1 + 2 * P.C_r) * Real.sqrt T.t := by
    rw [← hB0_eq]
    calc _ ≤ (1 - (1 / 2 : ℝ))⁻¹ ^ 2 * ∑ a : {a // a ∈ Z}, ‖dZ a.1 - d0 a‖ := hpert
      _ = 4 * ∑ a : {a // a ∈ Z}, ‖dZ a.1 - d0 a‖ := by norm_num
      _ ≤ 4 * ((((2 * ((T.B_cap + 1) * T.R0) + 1) ^ 3 : ℕ) : ℝ) * (C_pre + 1 + 2 * P.C_r) * Real.sqrt T.t) :=
          mul_le_mul_of_nonneg_left hsum_diff (by norm_num)
      _ = _ := by ring
  have hsq_ne : ∀ a ∈ Z, st.sqrtA a ≠ 0 := fun a ha h0 => by
    have := hsqA_lo a ha; rw [h0, norm_zero, zero_pow two_ne_zero] at this; linarith
  have hC_sub : C_phys z z' - (if z.1 = x ∧ z'.1 = x then γ_ord / (Real.sqrt T.t : ℂ) else 0) =
      (B_Z z z' - (if z.1 = x ∧ z'.1 = x then st.sqrtA x * st.sqrtA x * γ_ord else 0)) /
        ((Real.sqrt T.t : ℂ) * st.sqrtA z.1 * st.sqrtA z'.1) := by
    dsimp only [C_phys]; by_cases hxx : z.1 = x ∧ z'.1 = x
    · rcases hxx with ⟨h1, h2⟩; simp only [h1, h2, and_self, ↓reduceIte]
      have hne1 := hsq_ne x hxZ; have hne2 : (Real.sqrt T.t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr ht0).ne'
      field_simp [hne1, hne2]
    · simp [hxx]
  rw [hC_sub, norm_div, show ((Real.sqrt T.t : ℂ) * st.sqrtA z.1 * st.sqrtA z'.1) =
    (Real.sqrt T.t : ℂ) * (st.sqrtA z.1 * st.sqrtA z'.1) by ring, norm_mul,
    Complex.norm_of_nonneg (Real.sqrt_nonneg T.t)]
  have hden : Real.sqrt T.t * P.c_A ≤ Real.sqrt T.t * ‖st.sqrtA z.1 * st.sqrtA z'.1‖ :=
    mul_le_mul_of_nonneg_left (hsqA_prod z z') (Real.sqrt_nonneg T.t)
  calc _ ≤ (4 * (((2 * ((T.B_cap + 1) * T.R0) + 1) ^ 3 : ℕ) : ℝ) * (C_pre + 1 + 2 * P.C_r) * Real.sqrt T.t) /
          (Real.sqrt T.t * P.c_A) := div_le_div₀ (by positivity) hB_diff (mul_pos (Real.sqrt_pos.mpr ht0) hcA) hden
    _ = (4 * (C_pre + 1 + 2 * P.C_r) / P.c_A) * (((2 * ((T.B_cap + 1) * T.R0) + 1) ^ 3 : ℕ) : ℝ) := by
        field_simp [(Real.sqrt_pos.mpr ht0).ne', hcA.ne']

/-- Deterministic cascade shift (`dZ`), Woodbury block (`B_Z`, `C_phys`), survivor distance gain,
and `E₁ \ E₂` perturbation bounds. -/
theorem tile_cascade_det_bounds {A_pass C_pre : ℝ} {T : TileConfig P H s l} {st : TileExecState P H T}
    (hpre : TilePrestateCond P H T A_pass C_pre st)
    (ht_small : T.t ^ (1 - 2 * Freedman.aPar) ≤ 1 / 2)
    (ht_U : 2 * C_pre * T.t ^ Freedman.aStarPar ≤ 1 / 2)
    (hlam_r : 2 * P.C_r * H.lam ≤ 1 / 2)
    (hneum_casc : ((C_pre + P.C_r) / P.c_A) * ((T.B_cap : ℝ) * (2 * H.lam + (C_pre + P.C_r) * Real.sqrt T.t) +
      (((2 * ((T.B_cap + 1) * T.R0) + 1) ^ 3 : ℕ) : ℝ) * (C_pre + 1 + P.C_r) * Real.sqrt T.t) ≤ 1 / 2)
    (hneum_ord : ((C_pre + P.C_r) / P.c_A) * (4 * P.C_A * H.lam) ≤ 1 / 2)
    {x : Torus3D H.L} (hx_rem : x ∈ st.remSlots) (hx_act : x ∈ st.curSt.activeSet)
    (hx_coup : (st.curSt.site x).kind = .coupled)
    (finSign : Torus3D H.L → Bool) :
    let cs := bfsCascade T.B_cap T.R0 (st.curSt.activeSet \ st.curSt.pendingSet) st.savedSign finSign x
    let Z := cs.queried
    let dZ : Torus3D H.L → ℂ := fun z =>
      if z ∈ Z then ((P.σ * Anderson3D.signVal (finSign z) : ℝ) : ℂ) - tilePhysDiag T st z else 0
    let G_ZZ := TrialUpdates.blockSub st.fullG Z
    let D_Z : Matrix {z // z ∈ Z} {z // z ∈ Z} ℂ := Matrix.diagonal fun z => dZ z.1
    let B_Z : Matrix {z // z ∈ Z} {z // z ∈ Z} ℂ := D_Z * (1 + G_ZZ * D_Z)⁻¹
    let C_phys : {z // z ∈ Z} → {z // z ∈ Z} → ℂ := fun z z' =>
      B_Z z z' / ((Real.sqrt T.t : ℂ) * st.sqrtA z.1 * st.sqrtA z'.1)
    let C_d : ℝ := 2 + C_pre + P.C_r
    let C_Bmax : ℝ := C_d + 2 * ((C_pre + P.C_r) / P.c_A) * C_d ^ 2
    let C_Bunm : ℝ := (C_pre + 1 + P.C_r) * (1 + 2 * ((C_pre + P.C_r) / P.c_A) * C_d)
    Z ⊆ st.curSt.activeSet ∧
    (∀ z ∈ Z, ‖dZ z‖ ≤ 2 * H.lam + (C_pre + P.C_r) * Real.sqrt T.t) ∧
    (∀ z ∈ Z, finSign z = st.savedSign z → ‖dZ z‖ ≤ (C_pre + 1 + P.C_r) * Real.sqrt T.t) ∧
    (cs.aborted = false →
      (∑ z : {z // z ∈ Z}, ‖dZ z.1‖ ≤ (T.B_cap : ℝ) * (2 * H.lam + (C_pre + P.C_r) * Real.sqrt T.t) +
        (((2 * ((T.B_cap + 1) * T.R0) + 1) ^ 3 : ℕ) : ℝ) * (C_pre + 1 + P.C_r) * Real.sqrt T.t) ∧
      (((C_pre + P.C_r) / P.c_A) * ∑ z : {z // z ∈ Z}, ‖dZ z.1‖ ≤ 1 / 2) ∧
      (∀ z z' : {z // z ∈ Z}, ‖B_Z z z'‖ ≤ C_Bmax ∧ ‖C_phys z z'‖ ≤ (C_Bmax / P.c_A) * T.t ^ (-(1 / 2 : ℝ))) ∧
      (∀ z z' : {z // z ∈ Z}, (z.1 ∉ cs.marked ∨ z'.1 ∉ cs.marked) → ‖B_Z z z'‖ ≤ C_Bunm * Real.sqrt T.t) ∧
      ((cs.marked = {x} ∧ finSign x = xor (st.savedSign x) true) →
        let γ_ord := ((coupledSlotUpdate P H s (st.curSt.site x) (st.savedSign x) true).2.2.1 : ℂ) /
          (1 + ((coupledSlotUpdate P H s (st.curSt.site x) (st.savedSign x) true).2.2.1 : ℂ) * tileDiagU T st x)
        ∀ z z' : {z // z ∈ Z},
          ‖C_phys z z' - (if z.1 = x ∧ z'.1 = x then γ_ord / (Real.sqrt T.t : ℂ) else 0)‖ ≤
            (4 * (C_pre + 1 + 2 * P.C_r) / P.c_A) * (((2 * ((T.B_cap + 1) * T.R0) + 1) ^ 3 : ℕ) : ℝ))) ∧
    ((cs.aborted = false ∧ ∀ p ∈ st.curSt.pendingSet, 10 * T.B_cap * T.R0 < ResetGeom.torusLinfDist H.L x p) →
      ∀ i ∈ st.curSt.activeSet \ Z, ∀ z ∈ cs.marked, T.R0 < ResetGeom.torusLinfDist H.L i z) := by
  intro cs Z dZ G_ZZ D_Z B_Z C_phys C_d C_Bmax C_Bunm
  have ht0 := T.t_pos; have ht1 := T.t_le_one
  have hcA := P.hcA_pos; have hCr : 0 < P.C_r := lt_of_lt_of_le P.hcr_pos P.hcr_le
  have hC0 : 0 < C_pre := lt_of_lt_of_le zero_lt_one hpre.hC_ge1
  have hlam_nn : 0 ≤ H.lam := Real.sqrt_nonneg _
  have hB1 : 1 ≤ T.B_cap := by have := T.hB_ge; omega
  have hbase := bfsCascade_invariants T.B_cap T.R0 hB1 (st.curSt.activeSet \ st.curSt.pendingSet) st.savedSign finSign x
  have hextra := bfsCascade_extra_invariants T.B_cap T.R0 hB1 (st.curSt.activeSet \ st.curSt.pendingSet) st.savedSign finSign x
  have hZ_sub : Z ⊆ st.curSt.activeSet := fun z hz =>
    (hbase.1 z hz).elim (fun h => h ▸ hx_act) (fun h => (Finset.mem_sdiff.mp h).1)
  have ht_le_sq : T.t ≤ Real.sqrt T.t := by
    have h1 : Real.sqrt T.t ≤ 1 := (Real.sqrt_le_sqrt ht1).trans_eq Real.sqrt_one
    nlinarith [Real.mul_self_sqrt ht0.le, Real.sqrt_nonneg T.t]
  have hd_decomp : ∀ z ∈ Z, ‖dZ z‖ ≤ |P.σ * Anderson3D.signVal (finSign z) - (st.curSt.site z).a| + P.C_r * Real.sqrt T.t := fun z hz => by
    have hz_act := hZ_sub hz
    have hnt : (st.curSt.site z).kind ≠ .terminal := (Finset.mem_filter.mp hz_act).2
    have hdiag : tilePhysDiag T st z = ((st.curSt.site z).a : ℂ) - ((st.portMass z * T.t : ℝ) : ℂ) * (st.curSt.site z).rExact := by
      unfold tilePhysDiag; cases hk : (st.curSt.site z).kind with
      | terminal => exact absurd hk hnt | coupled => rfl | auxiliary => rfl
    have heq : dZ z = ((P.σ * Anderson3D.signVal (finSign z) - (st.curSt.site z).a : ℝ) : ℂ) +
        ((st.portMass z * T.t : ℝ) : ℂ) * (st.curSt.site z).rExact := by
      simp only [dZ, hz, ↓reduceIte, hdiag]; push_cast; ring
    rw [heq]
    have h2 : ‖((st.portMass z * T.t : ℝ) : ℂ) * (st.curSt.site z).rExact‖ ≤ P.C_r * Real.sqrt T.t := by
      rw [norm_mul, Complex.norm_of_nonneg (mul_nonneg (le_trans P.hq0.le (hpre.hpm_act z hz_act).1) ht0.le)]
      have hpm1 : st.portMass z * T.t ≤ Real.sqrt T.t := by nlinarith [(hpre.hpm_act z hz_act).2]
      exact (mul_le_mul hpm1 (hpre.hr_bounds z hz_act).2 (norm_nonneg _) (Real.sqrt_nonneg _)).trans (by ring_nf; rfl)
    calc ‖_ + _‖ ≤ ‖((P.σ * Anderson3D.signVal (finSign z) - (st.curSt.site z).a : ℝ) : ℂ)‖ +
            ‖((st.portMass z * T.t : ℝ) : ℂ) * (st.curSt.site z).rExact‖ := norm_add_le _ _
      _ ≤ |P.σ * Anderson3D.signVal (finSign z) - (st.curSt.site z).a| + P.C_r * Real.sqrt T.t := by
            rw [Complex.norm_real, Real.norm_eq_abs]; linarith
  have ha_saved : ∀ z ∈ Z, |(st.curSt.site z).a - Replay.reportVal P.σ P.q H.m (st.curSt.site z).clockIdx (Anderson3D.signVal (st.savedSign z))| ≤
      C_pre * Real.sqrt T.t := fun z hz => by
    have hz_act := hZ_sub hz
    cases hk : (st.curSt.site z).kind with
    | terminal => exact absurd hk (Finset.mem_filter.mp hz_act).2
    | coupled => rw [(hpre.hcoup_cons z hz_act hk).2, sub_self, abs_zero]; positivity
    | auxiliary => exact hpre.haux_saved z hz_act hk
  have hd_gen : ∀ z ∈ Z, ‖dZ z‖ ≤ 2 * H.lam + (C_pre + P.C_r) * Real.sqrt T.t := fun z hz => by
    have hs1 : |P.σ * Anderson3D.signVal (finSign z)| ≤ H.lam := by
      rw [abs_mul, abs_of_pos P.hσ0]; have : |Anderson3D.signVal (finSign z)| = 1 := by cases finSign z <;> simp [Anderson3D.signVal]
      rw [this, mul_one]; exact sigma_le_lam H
    have hs2 : |Replay.reportVal P.σ P.q H.m (st.curSt.site z).clockIdx (Anderson3D.signVal (st.savedSign z))| ≤ H.lam := by
      unfold Replay.reportVal; rw [abs_mul, abs_of_nonneg (Replay.reportMag_nonneg _ _ _ _)]
      have : |Anderson3D.signVal (st.savedSign z)| = 1 := by cases st.savedSign z <;> simp [Anderson3D.signVal]
      rw [this, one_mul]; exact reportMag_le_lam H _
    have htri : |P.σ * Anderson3D.signVal (finSign z) - (st.curSt.site z).a| ≤
        |P.σ * Anderson3D.signVal (finSign z)| + |Replay.reportVal P.σ P.q H.m (st.curSt.site z).clockIdx (Anderson3D.signVal (st.savedSign z))| +
        |(st.curSt.site z).a - Replay.reportVal P.σ P.q H.m (st.curSt.site z).clockIdx (Anderson3D.signVal (st.savedSign z))| := by
      have := abs_sub_le (P.σ * Anderson3D.signVal (finSign z)) (Replay.reportVal P.σ P.q H.m (st.curSt.site z).clockIdx (Anderson3D.signVal (st.savedSign z))) (st.curSt.site z).a
      rw [abs_sub_comm (Replay.reportVal _ _ _ _ _)] at this
      linarith [abs_sub (P.σ * Anderson3D.signVal (finSign z)) (Replay.reportVal P.σ P.q H.m (st.curSt.site z).clockIdx (Anderson3D.signVal (st.savedSign z)))]
    linarith [hd_decomp z hz, ha_saved z hz]
  have hd_unm : ∀ z ∈ Z, finSign z = st.savedSign z → ‖dZ z‖ ≤ (C_pre + 1 + P.C_r) * Real.sqrt T.t := fun z hz heq => by
    have hmag : |P.σ * Anderson3D.signVal (finSign z) - Replay.reportVal P.σ P.q H.m (st.curSt.site z).clockIdx (Anderson3D.signVal (st.savedSign z))| ≤ Real.sqrt T.t := by
      rw [heq]; unfold Replay.reportVal
      rw [show P.σ * Anderson3D.signVal (st.savedSign z) - Anderson3D.signVal (st.savedSign z) * Replay.reportMag P.σ P.q H.m (st.curSt.site z).clockIdx =
        Anderson3D.signVal (st.savedSign z) * (P.σ - Replay.reportMag P.σ P.q H.m (st.curSt.site z).clockIdx) by ring, abs_mul]
      have : |Anderson3D.signVal (st.savedSign z)| = 1 := by cases st.savedSign z <;> simp [Anderson3D.signVal]
      rw [this, one_mul]; exact reportMag_terminal_diff_le T (hpre.hclock_act z (hZ_sub hz))
    have htri := abs_sub_le (P.σ * Anderson3D.signVal (finSign z))
      (Replay.reportVal P.σ P.q H.m (st.curSt.site z).clockIdx (Anderson3D.signVal (st.savedSign z))) (st.curSt.site z).a
    rw [abs_sub_comm (Replay.reportVal _ _ _ _ _)] at htri
    linarith [hd_decomp z hz, ha_saved z hz]
  have hd_Cd : ∀ z ∈ Z, ‖dZ z‖ ≤ C_d := fun z hz => by
    have hlam1 := lam_le_one H; have hsq1 : Real.sqrt T.t ≤ 1 := (Real.sqrt_le_sqrt ht1).trans_eq Real.sqrt_one
    have := hd_gen z hz; dsimp only [C_d]; nlinarith
  have hG_bd : ∀ a b : {z // z ∈ Z}, ‖G_ZZ a b‖ ≤ (C_pre + P.C_r) / P.c_A := fun a b => by
    change ‖st.fullG a.1 b.1‖ ≤ _
    have h1 := tilePrestate_active_G_decay hpre (hZ_sub a.2) (hZ_sub b.2)
    exact le_trans (by simpa using mul_le_mul_of_nonneg_right (torusSpatialWeight_ge1 H.L a.1 b.1) (norm_nonneg (st.fullG a.1 b.1))) h1
  have hsqA_lo : ∀ z ∈ Z, P.c_A ≤ ‖st.sqrtA z‖ ^ 2 := fun z hz => by
    have h := hpre.hsqA z (hZ_sub hz)
    have hn : ‖st.sqrtA z‖ ^ 2 = ‖tileSiteA T st z‖ := by rw [← h, norm_mul, sq]
    rw [hn]; exact (hpre.hA_bounds z (hZ_sub hz)).1
  have hsqA_prod : ∀ z z' : {z // z ∈ Z}, P.c_A ≤ ‖st.sqrtA z.1 * st.sqrtA z'.1‖ := fun z z' => by
    rw [norm_mul]
    have h1 := Real.sqrt_le_sqrt (hsqA_lo z.1 z.2); have h2 := Real.sqrt_le_sqrt (hsqA_lo z'.1 z'.2)
    rw [Real.sqrt_sq (norm_nonneg _)] at h1 h2
    calc P.c_A = Real.sqrt P.c_A * Real.sqrt P.c_A := (Real.mul_self_sqrt hcA.le).symm
      _ ≤ ‖st.sqrtA z.1‖ * ‖st.sqrtA z'.1‖ := mul_le_mul h1 h2 (Real.sqrt_nonneg _) (norm_nonneg _)
  refine ⟨hZ_sub, hd_gen, hd_unm, fun hab => ?_, fun ⟨hab, hguard⟩ i hi z hz => ?_⟩
  · have hsum_le : ∑ z : {z // z ∈ Z}, ‖dZ z.1‖ ≤ (T.B_cap : ℝ) * (2 * H.lam + (C_pre + P.C_r) * Real.sqrt T.t) +
        (((2 * ((T.B_cap + 1) * T.R0) + 1) ^ 3 : ℕ) : ℝ) * (C_pre + 1 + P.C_r) * Real.sqrt T.t := by
      have hrew : ∑ z : {z // z ∈ Z}, ‖dZ z.1‖ = ∑ z ∈ Z, ‖dZ z‖ := Finset.sum_coe_sort Z (fun z => ‖dZ z‖)
      rw [hrew, ← Finset.sum_filter_add_sum_filter_not Z (fun z => z ∈ cs.marked)]
      have h1 : ∑ z ∈ Z.filter (fun z => z ∈ cs.marked), ‖dZ z‖ ≤ (T.B_cap : ℝ) * (2 * H.lam + (C_pre + P.C_r) * Real.sqrt T.t) := by
        calc _ ≤ ∑ _z ∈ Z.filter (fun z => z ∈ cs.marked), (2 * H.lam + (C_pre + P.C_r) * Real.sqrt T.t) :=
              Finset.sum_le_sum fun z hz => hd_gen z (Finset.mem_filter.mp hz).1
          _ = ((Z.filter (fun z => z ∈ cs.marked)).card : ℝ) * (2 * H.lam + (C_pre + P.C_r) * Real.sqrt T.t) := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (T.B_cap : ℝ) * (2 * H.lam + (C_pre + P.C_r) * Real.sqrt T.t) := by
              refine mul_le_mul_of_nonneg_right ?_ (by positivity)
              have hsub : Z.filter (fun z => z ∈ cs.marked) ⊆ cs.marked := fun _ h => (Finset.mem_filter.mp h).2
              exact_mod_cast (Finset.card_le_card hsub).trans (hbase.2.2.2.1 hab).1
      have h2 : ∑ z ∈ Z.filter (fun z => z ∉ cs.marked), ‖dZ z‖ ≤
          (((2 * ((T.B_cap + 1) * T.R0) + 1) ^ 3 : ℕ) : ℝ) * (C_pre + 1 + P.C_r) * Real.sqrt T.t := by
        calc _ ≤ ∑ _z ∈ Z.filter (fun z => z ∉ cs.marked), (C_pre + 1 + P.C_r) * Real.sqrt T.t :=
              Finset.sum_le_sum fun z hz => hd_unm z (Finset.mem_filter.mp hz).1
                (hextra.2.2.1 z (Finset.mem_filter.mp hz).1 (Finset.mem_filter.mp hz).2)
          _ = ((Z.filter (fun z => z ∉ cs.marked)).card : ℝ) * ((C_pre + 1 + P.C_r) * Real.sqrt T.t) := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (((2 * ((T.B_cap + 1) * T.R0) + 1) ^ 3 : ℕ) : ℝ) * ((C_pre + 1 + P.C_r) * Real.sqrt T.t) :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast (Finset.card_le_card (Finset.filter_subset _ Z)).trans hbase.2.2.2.2) (by positivity)
          _ = _ := by ring
      linarith
    have hsm : ((C_pre + P.C_r) / P.c_A) * ∑ z : {z // z ∈ Z}, ‖dZ z.1‖ ≤ 1 / 2 :=
      (mul_le_mul_of_nonneg_left hsum_le (by positivity)).trans hneum_casc
    have hBZ0 := TrialUpdates.cascade_BZ_entry_and_perturb_bounds G_ZZ (fun z => dZ z.1) (fun _ => 0)
      (by positivity : 0 ≤ (C_pre + P.C_r) / P.c_A) hG_bd (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1) hsm (by simp)
    have hBZ_entry : ∀ z z' : {z // z ∈ Z}, ‖B_Z z z'‖ ≤ (if z = z' then ‖dZ z.1‖ else 0) + 2 * ((C_pre + P.C_r) / P.c_A) * ‖dZ z.1‖ * ‖dZ z'.1‖ := fun z z' => by
      have h := hBZ0.2.2.1 z z'
      rw [Matrix.sub_apply, show ((C_pre + P.C_r) / P.c_A) / (1 - (1 / 2 : ℝ)) = 2 * ((C_pre + P.C_r) / P.c_A) by ring] at h
      have htri := norm_add_le (B_Z z z' - Matrix.diagonal (fun a : {a // a ∈ Z} => dZ a.1) z z') (Matrix.diagonal (fun a : {a // a ∈ Z} => dZ a.1) z z')
      rw [sub_add_cancel] at htri
      have hd : ‖Matrix.diagonal (fun a : {a // a ∈ Z} => dZ a.1) z z'‖ = if z = z' then ‖dZ z.1‖ else 0 := by
        by_cases he : z = z' <;> simp [he]
      linarith
    refine ⟨hsum_le, hsm, fun z z' => ?_, fun z z' hunm => ?_, fun ⟨hmk_eq, hfinx⟩ => ?_⟩
    · have hB_le : ‖B_Z z z'‖ ≤ C_Bmax := by
        have h1 : (if z = z' then ‖dZ z.1‖ else 0) ≤ C_d := by split_ifs; exact hd_Cd z.1 z.2; positivity
        have h2 : ‖dZ z.1‖ * ‖dZ z'.1‖ ≤ C_d ^ 2 := by rw [sq]; exact mul_le_mul (hd_Cd z.1 z.2) (hd_Cd z'.1 z'.2) (norm_nonneg _) (by positivity)
        have := hBZ_entry z z'; dsimp only [C_Bmax]; nlinarith [show 0 ≤ 2 * ((C_pre + P.C_r) / P.c_A) by positivity]
      refine ⟨hB_le, ?_⟩
      change ‖B_Z z z' / ((Real.sqrt T.t : ℂ) * st.sqrtA z.1 * st.sqrtA z'.1)‖ ≤ _
      rw [norm_div, mul_assoc, norm_mul, Complex.norm_of_nonneg (Real.sqrt_nonneg T.t)]
      have hden : Real.sqrt T.t * P.c_A ≤ Real.sqrt T.t * ‖st.sqrtA z.1 * st.sqrtA z'.1‖ :=
        mul_le_mul_of_nonneg_left (hsqA_prod z z') (Real.sqrt_nonneg T.t)
      calc ‖B_Z z z'‖ / (Real.sqrt T.t * ‖st.sqrtA z.1 * st.sqrtA z'.1‖)
          ≤ C_Bmax / (Real.sqrt T.t * P.c_A) := div_le_div₀ (by positivity) hB_le (mul_pos (Real.sqrt_pos.mpr ht0) hcA) hden
        _ = (C_Bmax / P.c_A) * T.t ^ (-(1 / 2 : ℝ)) := by
            rw [Real.sqrt_eq_rpow, Real.rpow_neg ht0.le]; field_simp [(Real.rpow_pos_of_pos ht0 _).ne', hcA.ne']
    · have h1 := hBZ_entry z z'
      rcases hunm with hz_nm | hz'_nm
      · have hdz : ‖dZ z.1‖ ≤ (C_pre + 1 + P.C_r) * Real.sqrt T.t := hd_unm z.1 z.2 (hextra.2.2.1 z.1 z.2 hz_nm)
        have hif : (if z = z' then ‖dZ z.1‖ else 0) ≤ (C_pre + 1 + P.C_r) * Real.sqrt T.t := by split_ifs; exact hdz; positivity
        have hmul : ‖dZ z.1‖ * ‖dZ z'.1‖ ≤ ((C_pre + 1 + P.C_r) * Real.sqrt T.t) * C_d :=
          mul_le_mul hdz (hd_Cd z'.1 z'.2) (norm_nonneg _) (by positivity)
        dsimp only [C_Bunm]; nlinarith [show 0 ≤ 2 * ((C_pre + P.C_r) / P.c_A) by positivity]
      · have hdz' : ‖dZ z'.1‖ ≤ (C_pre + 1 + P.C_r) * Real.sqrt T.t := hd_unm z'.1 z'.2 (hextra.2.2.1 z'.1 z'.2 hz'_nm)
        have hif : (if z = z' then ‖dZ z.1‖ else 0) ≤ (C_pre + 1 + P.C_r) * Real.sqrt T.t := by
          split_ifs with he; · rw [he]; exact hdz'
          · positivity
        have hmul : ‖dZ z.1‖ * ‖dZ z'.1‖ ≤ C_d * ((C_pre + 1 + P.C_r) * Real.sqrt T.t) :=
          mul_le_mul (hd_Cd z.1 z.2) hdz' (norm_nonneg _) (by positivity)
        dsimp only [C_Bunm]; nlinarith [show 0 ≤ 2 * ((C_pre + P.C_r) / P.c_A) by positivity]
    · exact tile_cascade_E1_perturb_bound hpre ht_small ht_U hlam_r hneum_ord hx_rem hx_act hx_coup finSign hab hmk_eq hfinx hZ_sub
        (fun a ha heq => by have h1 := hd_unm a ha heq; dsimp only [dZ, Z] at h1; rw [ite_eq_left ha] at h1; exact h1)
        (by convert hsm using 2; exact Finset.sum_congr rfl fun a _ => by dsimp only [dZ, Z]; rw [ite_eq_left a.2])
  · rcases Finset.mem_sdiff.mp hi with ⟨hiA, hiZ⟩
    by_contra hle; push Not at hle
    by_cases hip : i ∈ st.curSt.pendingSet
    · have hgp := hguard i hip
      have hxz : ResetGeom.torusLinfDist H.L x z ≤ (T.B_cap + 1) * T.R0 := hbase.2.1 z (hbase.2.2.1 hz)
      have htri : ResetGeom.torusLinfDist H.L x i ≤ ResetGeom.torusLinfDist H.L x z + ResetGeom.torusLinfDist H.L z i :=
        torusLinfDist_triangle H.L x z i
      have hsym : ResetGeom.torusLinfDist H.L z i = ResetGeom.torusLinfDist H.L i z := torusLinfDist_symm H.L z i
      have hB := T.hB_ge; have hR := T.R0_pos; nlinarith
    · exact hiZ (hextra.2.2.2.2.1 hab i (Finset.mem_sdiff.mpr ⟨hiA, hip⟩) ⟨z, hz, by rw [torusLinfDist_symm]; exact hle⟩)

/-- **Master Cascade Coefficient & Product Moment Theorem**:
wires `tile_cascade_bad_event_probs`, `tile_cascade_det_bounds`, and `TrialUpdates.cascade_coeff_and_product_moments`
onto `stepDispC` vs `stepIdealC` over `stepRestCoords` for EVERY active remaining slot `x`. -/
theorem tile_cascade_error_moments {A_pass C_pre : ℝ} {T : TileConfig P H s l}
    (st0 : GlobalStageState H.L) (initSign : Torus3D H.L → Bool)
    {k : ℕ} (hk : k < T.numSlots) (ω : TileOmega P H T)
    (hnotstop : (runTilePrefix T st0 initSign A_pass k ω).stopped = false)
    (hpre : TilePrestateCond P H T A_pass C_pre (runTilePrefix T st0 initSign A_pass k ω))
    (ht_small : T.t ^ (1 - 2 * Freedman.aPar) ≤ 1 / 2)
    (ht_U : 2 * C_pre * T.t ^ Freedman.aStarPar ≤ 1 / 2)
    (ht_aux : (1 + P.C_r / P.c_A) * C_pre * Real.sqrt T.t ≤ 1 / 2)
    (ht_sec : slotGammaSecConst C_pre P.C_r P.c_A * (C_pre * T.t ^ Freedman.aStarPar + Real.sqrt T.t) ≤ 1)
    (hlam_r : 2 * P.C_r * H.lam ≤ 1 / 2)
    (hneum_casc : ((C_pre + P.C_r) / P.c_A) * ((T.B_cap : ℝ) * (2 * H.lam + (C_pre + P.C_r) * Real.sqrt T.t) +
      (((2 * ((T.B_cap + 1) * T.R0) + 1) ^ 3 : ℕ) : ℝ) * (C_pre + 1 + P.C_r) * Real.sqrt T.t) ≤ 1 / 2)
    (hneum_ord : ((C_pre + P.C_r) / P.c_A) * (4 * P.C_A * H.lam) ≤ 1 / 2)
    {x : Torus3D H.L} (hx_rem : x ∈ (runTilePrefix T st0 initSign A_pass k ω).remSlots)
    (hx_act : x ∈ (runTilePrefix T st0 initSign A_pass k ω).curSt.activeSet)
    (idx : Fin (T.numSlots - k)) (ξ : Bool) :
    let st := runTilePrefix T st0 initSign A_pass k ω
    let Srest := stepRestCoords T st0 initSign A_pass k hk ω
    let wt := fun u : (c : {c // c ∈ Srest}) → TileVal H.L T.numSlots T.U_phys (H.m - s) c.1 =>
      ∏ c : {c // c ∈ Srest}, (tileP T).margin c.1 (u c)
    let ω' := fun u => stepOverride T st0 initSign A_pass k hk ω idx ξ u
    let C_d : ℝ := 2 + C_pre + P.C_r
    let C₀ : ℝ := max ((C_d + 2 * ((C_pre + P.C_r) / P.c_A) * C_d ^ 2) / P.c_A) (slotGammaMaxConst P.C_r P.c_A)
    let C₁ : ℝ := 4 * (C_pre + 1 + 2 * P.C_r) / P.c_A
    let K : ℝ := 4 * (C₁ + C₁ ^ 2 + 2 * C₀ + 4 * C₀ ^ 2)
    let m_ball : ℝ := (((2 * ((T.B_cap + 1) * T.R0) + 1) ^ 3 : ℕ) : ℝ)
    ∀ δ₁ δ₂ δ₃ δ₄ : Torus3D H.L,
      (∑ u, wt u * ‖stepDispC T st x ξ (ω' u) δ₁ δ₂ - stepIdealC T st x ξ (ω' u) δ₁ δ₂‖ ≤
        K * m_ball ^ 6 * T.t ^ (1 - 4 * Freedman.aPar)) ∧
      (∑ u, wt u * ‖stepDispC T st x ξ (ω' u) δ₁ δ₂ - stepIdealC T st x ξ (ω' u) δ₁ δ₂‖ ^ 2 ≤
        K * m_ball ^ 6 * T.t ^ (1 - 4 * Freedman.aPar)) ∧
      (∑ u, wt u * ‖stepDispC T st x ξ (ω' u) δ₁ δ₂ * stepDispC T st x ξ (ω' u) δ₃ δ₄ -
          stepIdealC T st x ξ (ω' u) δ₁ δ₂ * stepIdealC T st x ξ (ω' u) δ₃ δ₄‖ ≤
        (2 * C₀ * K) * m_ball ^ 6 * T.t ^ ((1 / 2 : ℝ) - 4 * Freedman.aPar)) ∧
      (∑ u, wt u * ‖stepDispC T st x ξ (ω' u) δ₁ δ₂ * stepDispC T st x ξ (ω' u) δ₃ δ₄ -
          stepIdealC T st x ξ (ω' u) δ₁ δ₂ * stepIdealC T st x ξ (ω' u) δ₃ δ₄‖ ^ 2 ≤
        (4 * C₀ ^ 2 * K) * m_ball ^ 6 * T.t ^ (-(4 * Freedman.aPar))) := by
  intro st Srest wt ω' C_d C₀ C₁ K m_ball δ₁ δ₂ δ₃ δ₄
  have ht0 := T.t_pos; have ht1 := T.t_le_one; have hcA := P.hcA_pos
  have hCr : 0 < P.C_r := lt_of_lt_of_le P.hcr_pos P.hcr_le
  have hC0_pos : 0 < C_pre := lt_of_lt_of_le zero_lt_one hpre.hC_ge1
  have hC0_nn : 0 ≤ C₀ := le_trans (by positivity) (le_max_left _ _)
  have hC1_nn : 0 ≤ C₁ := by positivity
  have hK_nn : 0 ≤ K := by positivity
  have hm_ge1 : (1 : ℝ) ≤ m_ball := by
    dsimp only [m_ball]; exact_mod_cast Nat.one_le_pow 3 _ (Nat.succ_pos _)
  have hx_nt : (st.curSt.site x).kind ≠ .terminal := (Finset.mem_filter.mp hx_act).2
  by_cases hcase : ¬((st.curSt.site x).kind = .auxiliary ∨ T.allAux = true) ∧ T.isLate = true ∧ 1 ≤ s
  · rcases hcase with ⟨hnaux, hlate, hs1⟩
    have hx_coup : (st.curSt.site x).kind = .coupled := by
      cases hk : (st.curSt.site x).kind with
      | coupled => rfl | auxiliary => exact absurd (Or.inl hk) hnaux | terminal => exact absurd hk hx_nt
    have hprobs := tile_cascade_bad_event_probs T st0 initSign A_pass hk ω hnotstop hlate hs1 hx_rem hx_coup idx ξ
    rcases hprobs with ⟨hE1_p, hE2_p, hE12_good, _⟩
    set eligible := st.curSt.activeSet \ st.curSt.pendingSet
    set BallX := eligible.filter fun z => z ≠ x ∧ ResetGeom.torusLinfDist H.L x z ≤ (T.B_cap + 1) * T.R0
    set E₁ := Finset.univ.filter fun u => omegaNextFlip T (ω' u) x = true
    set E_ret := Finset.univ.filter fun u => omegaNextFlip T (ω' u) x = true ∧ omegaFinalSign T st.savedSign (ω' u) x = st.savedSign x
    set E_oth := fun z => Finset.univ.filter fun u => omegaNextFlip T (ω' u) x = true ∧ omegaFinalSign T st.savedSign (ω' u) z ≠ st.savedSign z
    set E₂ := E_ret ∪ BallX.biUnion E_oth
    set E₁' := E₁ \ E₂
    have hwt_nn : ∀ u, 0 ≤ wt u := fun u => Finset.prod_nonneg fun c _ => (tileP T).margin_nonneg c.1 (u c)
    have hE1'_p : ∑ u ∈ E₁', wt u ≤ 4 * T.t ^ (1 - 2 * Freedman.aPar) :=
      (Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset fun u _ _ => hwt_nn u).trans
        (hE1_p.trans (by linarith [Real.rpow_pos_of_pos ht0 (1 - 2 * Freedman.aPar)]))
    have hslot := tile_single_slot_gamma_and_c_moments hpre ht_small ht_U ht_aux ht_sec hlam_r hx_rem hx_act
    have hpt_ideal : ∀ u a b, ‖stepIdealC T st x ξ (ω' u) a b‖ ≤ C₀ * T.t ^ (-(1 / 2 : ℝ)) := fun u a b => by
      unfold stepIdealC; simp only [hx_nt, ↓reduceIte]
      split_ifs with h0
      · rw [norm_div, Complex.norm_of_nonneg (Real.sqrt_nonneg T.t), Real.sqrt_eq_rpow, div_eq_mul_inv, ← Real.rpow_neg ht0.le]
        have hγ := (hslot.2.2.2.2.2.2.2.2.2.2.2.1 ξ (omegaNextFlip T (ω' u) x)).trans
          (mul_le_mul_of_nonneg_left (lam_le_one H) (le_trans (by norm_num) (le_max_left _ _)))
        rw [mul_one] at hγ
        exact mul_le_mul_of_nonneg_right (hγ.trans (le_max_right _ _)) (Real.rpow_nonneg ht0.le _)
      · rw [norm_zero]; positivity
    have hpt_disp : ∀ u a b, ‖stepDispC T st x ξ (ω' u) a b‖ ≤ C₀ * T.t ^ (-(1 / 2 : ℝ)) := fun u a b => by
      by_cases hnf : omegaNextFlip T (ω' u) x = true
      · unfold stepDispC; simp only [hx_nt, hnaux, hlate, hs1, hnf, and_self, ↓reduceIte]
        have hdet := tile_cascade_det_bounds hpre ht_small ht_U hlam_r hneum_casc hneum_ord hx_rem hx_act hx_coup
          (omegaFinalSign T st.savedSign (ω' u))
        split_ifs with hab h1 h2
        · rw [norm_zero]; positivity
        · exact ((hdet.2.2.2.1 (Bool.eq_false_iff.mpr hab)).2.2.1 ⟨x + a, h1⟩ ⟨x + b, h2⟩).2.trans
            (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg ht0.le _))
        · rw [norm_zero]; positivity
        · rw [norm_zero]; positivity
      · have heq : stepDispC T st x ξ (ω' u) a b = stepIdealC T st x ξ (ω' u) a b := by
          unfold stepDispC stepIdealC; simp [hx_nt, hnaux, hnf]
        rw [heq]; exact hpt_ideal u a b
    have hsupp : ∀ a b u, u ∉ E₁' → u ∉ E₂ → stepDispC T st x ξ (ω' u) a b = stepIdealC T st x ξ (ω' u) a b := fun a b u h1 h2 => by
      have hnf : omegaNextFlip T (ω' u) x ≠ true := fun ht => h1 (Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩, h2⟩)
      unfold stepDispC stepIdealC; simp [hx_nt, hnaux, hnf]
    have hE1'_diff : ∀ a b u, u ∈ E₁' → ‖stepDispC T st x ξ (ω' u) a b - stepIdealC T st x ξ (ω' u) a b‖ ≤ C₁ * m_ball ^ 2 := fun a b u hu => by
      rcases Finset.mem_sdiff.mp hu with ⟨huE1, hu_nE2⟩
      have hnf : omegaNextFlip T (ω' u) x = true := (Finset.mem_filter.mp huE1).2
      rcases hE12_good u huE1 hu_nE2 with ⟨hab, hmk, hfinx, _⟩
      have hdet := (tile_cascade_det_bounds hpre ht_small ht_U hlam_r hneum_casc hneum_ord hx_rem hx_act hx_coup
        (omegaFinalSign T st.savedSign (ω' u))).2.2.2.1 hab
      have hpert := hdet.2.2.2.2 ⟨hmk, hfinx⟩
      have hm_le_sq : m_ball ≤ m_ball ^ 2 := by nlinarith
      by_cases h1 : x + a ∈ (bfsCascade T.B_cap T.R0 (st.curSt.activeSet \ st.curSt.pendingSet) st.savedSign (omegaFinalSign T st.savedSign (ω' u)) x).queried
      · by_cases h2 : x + b ∈ (bfsCascade T.B_cap T.R0 (st.curSt.activeSet \ st.curSt.pendingSet) st.savedSign (omegaFinalSign T st.savedSign (ω' u)) x).queried
        · have heq1 : stepDispC T st x ξ (ω' u) a b - stepIdealC T st x ξ (ω' u) a b =
              (let Z := (bfsCascade T.B_cap T.R0 (st.curSt.activeSet \ st.curSt.pendingSet) st.savedSign (omegaFinalSign T st.savedSign (ω' u)) x).queried
               let dZ : Torus3D H.L → ℂ := fun z => if z ∈ Z then ((P.σ * Anderson3D.signVal (omegaFinalSign T st.savedSign (ω' u) z) : ℝ) : ℂ) - tilePhysDiag T st z else 0
               let B_Z := Matrix.diagonal (fun z : {z // z ∈ Z} => dZ z.1) * (1 + TrialUpdates.blockSub st.fullG Z * Matrix.diagonal (fun z : {z // z ∈ Z} => dZ z.1))⁻¹
               B_Z ⟨x + a, h1⟩ ⟨x + b, h2⟩ / ((Real.sqrt T.t : ℂ) * st.sqrtA (x + a) * st.sqrtA (x + b))) -
              (if x + a = x ∧ x + b = x then
                (((coupledSlotUpdate P H s (st.curSt.site x) (st.savedSign x) true).2.2.1 : ℂ) /
                  (1 + ((coupledSlotUpdate P H s (st.curSt.site x) (st.savedSign x) true).2.2.1 : ℂ) * tileDiagU T st x)) / (Real.sqrt T.t : ℂ) else 0) := by
            have hab' : (bfsCascade T.B_cap T.R0 (st.curSt.activeSet \ st.curSt.pendingSet) st.savedSign (omegaFinalSign T st.savedSign (ω' u)) x).aborted = false := hab
            unfold stepDispC stepIdealC slotGamma
            simp only [hx_nt, hnaux, hlate, hs1, hnf, and_self, hab', Bool.false_eq_true, ↓reduceIte, h1, h2, ↓reduceDIte, add_eq_left]
          rw [heq1]
          exact (hpert ⟨x + a, h1⟩ ⟨x + b, h2⟩).trans (mul_le_mul_of_nonneg_left hm_le_sq hC1_nn)
        · have hne : ¬(a = 0 ∧ b = 0) := fun ⟨_, hb0⟩ => by
            subst hb0; rw [add_zero] at h2
            exact h2 (bfsCascade_extra_invariants T.B_cap T.R0 (by have := T.hB_ge; omega) (st.curSt.activeSet \ st.curSt.pendingSet) st.savedSign _ x).2.1
          have hab' : (bfsCascade T.B_cap T.R0 (st.curSt.activeSet \ st.curSt.pendingSet) st.savedSign (omegaFinalSign T st.savedSign (ω' u)) x).aborted = false := hab
          have heq0 : stepDispC T st x ξ (ω' u) a b = 0 ∧ stepIdealC T st x ξ (ω' u) a b = 0 :=
            ⟨by unfold stepDispC; simp [hx_nt, hnaux, hlate, hs1, hnf, hab', h1, h2],
             by unfold stepIdealC; simp [hx_nt, hne]⟩
          rw [heq0.1, heq0.2, sub_self, norm_zero]; positivity
      · have hne : ¬(a = 0 ∧ b = 0) := fun ⟨ha0, _⟩ => by
          subst ha0; rw [add_zero] at h1
          exact h1 (bfsCascade_extra_invariants T.B_cap T.R0 (by have := T.hB_ge; omega) (st.curSt.activeSet \ st.curSt.pendingSet) st.savedSign _ x).2.1
        have hab' : (bfsCascade T.B_cap T.R0 (st.curSt.activeSet \ st.curSt.pendingSet) st.savedSign (omegaFinalSign T st.savedSign (ω' u)) x).aborted = false := hab
        have heq0 : stepDispC T st x ξ (ω' u) a b = 0 ∧ stepIdealC T st x ξ (ω' u) a b = 0 :=
          ⟨by unfold stepDispC; simp [hx_nt, hnaux, hlate, hs1, hnf, hab', h1],
           by unfold stepIdealC; simp [hx_nt, hne]⟩
        rw [heq0.1, heq0.2, sub_self, norm_zero]; positivity
    exact TrialUpdates.cascade_coeff_and_product_moments Finset.univ E₁' E₂ Finset.univ wt
      (fun u => stepDispC T st x ξ (ω' u) δ₁ δ₂) (fun u => stepDispC T st x ξ (ω' u) δ₃ δ₄)
      (fun u => stepIdealC T st x ξ (ω' u) δ₁ δ₂) (fun u => stepIdealC T st x ξ (ω' u) δ₃ δ₄)
      ht0 ht1 hm_ge1 (by unfold Freedman.aPar; norm_num) hC0_nn hC1_nn (by norm_num)
      (fun u _ => hwt_nn u) (Finset.subset_univ _) (Finset.subset_univ _) (Finset.subset_univ _)
      (fun u _ => hsupp δ₁ δ₂ u) (fun u _ => hsupp δ₃ δ₄ u) hE1'_p hE2_p
      (fun u hu => hE1'_diff δ₁ δ₂ u hu) (fun u hu => hE1'_diff δ₃ δ₄ u hu)
      (fun u _ => hpt_disp u δ₁ δ₂) (fun u _ => hpt_disp u δ₃ δ₄)
      (fun u _ => hpt_ideal u δ₁ δ₂) (fun u _ => hpt_ideal u δ₃ δ₄)
  · have heq : ∀ u a b, stepDispC T st x ξ (ω' u) a b = stepIdealC T st x ξ (ω' u) a b := fun u a b => by
      unfold stepDispC stepIdealC; simp only [hx_nt, ↓reduceIte]
      by_cases haux : (st.curSt.site x).kind = .auxiliary ∨ T.allAux = true
      · simp only [haux, ↓reduceIte]; split_ifs
        · congr 1; simp [slotGamma, haux]
        · rfl
      · have hnot : ¬(T.isLate = true ∧ 1 ≤ s ∧ omegaNextFlip T (ω' u) x = true) := fun h => hcase ⟨haux, h.1, h.2.1⟩
        simp [haux, hnot]
    simp_rw [heq, sub_self, norm_zero, zero_pow two_ne_zero, mul_zero, Finset.sum_const_zero]
    exact ⟨by positivity, by positivity, by positivity, by positivity⟩

end SingleSlotAndCascadeMoments

/-!
================================================================================
## Section 3: Shared Step Decomposition & `W`/`U` Channel One-Step Moments
================================================================================
-/

section StepDecompositionAndWU

variable {P : ScaleParams} {H : HorizonConfig P} {s l : ℕ}

/-- Compact bundle of the small-parameter thresholds reused across all 5 channels. -/
structure TileStepSmallParams (P : ScaleParams) (H : HorizonConfig P) {s l : ℕ}
    (T : TileConfig P H s l) (C_pre : ℝ) : Prop where
  ht_half : T.t ≤ 1 / 2
  ht_small : T.t ^ (1 - 2 * Freedman.aPar) ≤ 1 / 2
  ht_U : 2 * C_pre * T.t ^ Freedman.aStarPar ≤ 1 / 2
  ht_aux : (1 + P.C_r / P.c_A) * C_pre * Real.sqrt T.t ≤ 1 / 2
  ht_sec : slotGammaSecConst C_pre P.C_r P.c_A * (C_pre * T.t ^ Freedman.aStarPar + Real.sqrt T.t) ≤ 1
  hlam_r : 2 * P.C_r * H.lam ≤ 1 / 2
  hneum_casc : ((C_pre + P.C_r) / P.c_A) * ((T.B_cap : ℝ) * (2 * H.lam + (C_pre + P.C_r) * Real.sqrt T.t) +
    (((2 * ((T.B_cap + 1) * T.R0) + 1) ^ 3 : ℕ) : ℝ) * (C_pre + 1 + P.C_r) * Real.sqrt T.t) ≤ 1 / 2
  hneum_ord : ((C_pre + P.C_r) / P.c_A) * (4 * P.C_A * H.lam) ≤ 1 / 2

lemma tileConfig_rExp_bounds (T : TileConfig P H s l) :
    Freedman.deltaPar / 2 + Freedman.etaPar / 8 ≤ T.rExp - P.d_col ∧
    T.rExp ≤ Freedman.deltaPar / 2 + Freedman.etaPar / 4 ∧
    T.M0 ≤ T.Mcap ∧
    T.Mcap ≤ 4 * T.t ^ (Freedman.deltaPar / 2 + Freedman.etaPar / 8) ∧
    T.Mcap ≤ 4 * T.t ^ (Freedman.deltaPar / 2) := by
  have ht0 := T.t_pos; have ht1 := T.t_le_one
  have hNc_pos : (0 : ℝ) < (P.Nc : ℝ) := by exact_mod_cast P.hNc_pos
  have hl1 : ((l + 1 : ℕ) : ℝ) ≤ (P.Nc : ℝ) := by exact_mod_cast T.hl_lt
  have hd_lt : P.d_col < Freedman.etaPar / (100 * (P.Nc : ℝ)) := lt_of_lt_of_le P.hd_col_ub (min_le_right _ _)
  have hmul : ((l + 1 : ℕ) : ℝ) * P.d_col < Freedman.etaPar / 100 := by
    calc ((l + 1 : ℕ) : ℝ) * P.d_col ≤ (P.Nc : ℝ) * P.d_col := mul_le_mul_of_nonneg_right hl1 P.hd_col_pos.le
      _ < (P.Nc : ℝ) * (Freedman.etaPar / (100 * (P.Nc : ℝ))) := mul_lt_mul_of_pos_left hd_lt hNc_pos
      _ = Freedman.etaPar / 100 := by field_simp [hNc_pos.ne']
  have hlo : Freedman.deltaPar / 2 + Freedman.etaPar / 8 ≤ T.rExp - P.d_col := by
    unfold TileConfig.rExp StageState.colorDefectExp; push_cast at hmul
    have heta : (0 : ℝ) < Freedman.etaPar := by unfold Freedman.etaPar; norm_num
    linarith
  have hhi : T.rExp ≤ Freedman.deltaPar / 2 + Freedman.etaPar / 4 := by
    unfold TileConfig.rExp StageState.colorDefectExp
    have : 0 ≤ (l : ℝ) * P.d_col := mul_nonneg (Nat.cast_nonneg _) P.hd_col_pos.le; linarith
  have hM0 : T.M0 ≤ T.Mcap := by
    unfold TileConfig.M0 TileConfig.Mcap
    have h1 := Real.rpow_le_rpow_of_exponent_ge ht0 ht1 (show T.rExp - P.d_col ≤ T.rExp by linarith [P.hd_col_pos])
    linarith [Real.rpow_pos_of_pos ht0 (T.rExp - P.d_col)]
  have hMc1 : T.Mcap ≤ 4 * T.t ^ (Freedman.deltaPar / 2 + Freedman.etaPar / 8) :=
    mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge ht0 ht1 hlo) (by norm_num)
  have hMc2 : T.Mcap ≤ 4 * T.t ^ (Freedman.deltaPar / 2) :=
    hMc1.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge ht0 ht1 (by unfold Freedman.etaPar; norm_num)) (by norm_num))
  exact ⟨hlo, hhi, hM0, hMc1, hMc2⟩

lemma rowFourthSumH_eq_erase {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (h : Matrix Ω Ω ℂ) (i : Ω) :
    TrialUpdates.rowFourthSumH h i = ∑ j ∈ Finset.univ.erase i, ‖h i j‖ ^ 4 := by
  unfold TrialUpdates.rowFourthSumH TrialUpdates.offDiagF
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i), ite_eq_left rfl, zero_pow two_ne_zero, zero_add]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [ite_eq_right (Ne.symm (Finset.mem_erase.mp hj).1)]; ring

lemma weightedDefectS_eq_erase {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (h : Matrix Ω Ω ℂ) (U : Ω → ℂ) (i : Ω) :
    TrialUpdates.weightedDefectS h U i = ∑ j ∈ Finset.univ.erase i, ‖h i j * U j‖ ^ 2 := by
  unfold TrialUpdates.weightedDefectS TrialUpdates.offDiagF
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i), ite_eq_left rfl, zero_mul, zero_add]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [ite_eq_right (Ne.symm (Finset.mem_erase.mp hj).1), norm_mul, mul_pow]

/-- Global spatially weighted `ℓ²`, `ℓ⁴`, and `S`-weighted sums of `tilePhysH` (valid for ALL `i`). -/
theorem tilePrestate_wtd_h_moments {A_pass C_pre : ℝ} {T : TileConfig P H s l} {st : TileExecState P H T}
    (hpre : TilePrestateCond P H T A_pass C_pre st)
    (hfar : ∀ i ∈ st.curSt.activeSet,
      ∑ x ∈ st.curSt.activeSet.filter (fun x => T.t ^ (-3 : ℝ) < (ResetGeom.torusLinfDist H.L i x : ℝ)),
        (torusSpatialWeight H.L i x) ^ 2 * ‖tilePhysH T st i x‖ ^ 2 ≤ P.C_A ^ 2 * T.t ^ 4)
    {i : Torus3D H.L} (hi : i ∈ st.curSt.activeSet) :
    let C_col := physColConst C_pre P.c_r P.C_r P.c_A P.C_A
    (∑ a : Torus3D H.L, (torusSpatialWeight H.L i a) ^ 2 * ‖tilePhysH T st i a‖ ^ 2 ≤
      (4 * C_col ^ 2 + P.C_A ^ 2) * T.t ^ (-(6 * Freedman.betaPar))) ∧
    (∑ a : Torus3D H.L, (torusSpatialWeight H.L i a) ^ 4 * ‖tilePhysH T st i a‖ ^ 4 ≤
      (16 * (C_pre + C_pre ^ 4) + P.C_A ^ 4) * T.t ^ (1 + Freedman.deltaPar - 12 * Freedman.betaPar)) ∧
    (i ∈ T.Q_test →
      ∑ a : Torus3D H.L, (torusSpatialWeight H.L i a) ^ 2 * ‖tilePhysH T st i a‖ ^ 2 * (‖tileDiagU T st a‖ ^ 2 + T.t) ≤
        (4 * (4 + C_pre ^ 4 + C_col ^ 2) + P.C_A ^ 2 * (C_pre ^ 2 + 1)) * T.t ^ (Freedman.deltaPar / 2 - 6 * Freedman.betaPar)) := by
  intro C_col
  have ht0 := T.t_pos; have ht1 := T.t_le_one; have hC0 : 0 < C_pre := lt_of_lt_of_le zero_lt_one hpre.hC_ge1
  have hCA : 0 < P.C_A := lt_of_lt_of_le P.hcA_pos P.hcA_le
  have han := tilePrestate_physH_analytic_bounds hpre
  have hbeta_nn : (0 : ℝ) ≤ Freedman.betaPar := by unfold Freedman.betaPar; norm_num
  have hnear_w2 : ∀ a : Torus3D H.L, (ResetGeom.torusLinfDist H.L i a : ℝ) ≤ T.t ^ (-3 : ℝ) →
      (torusSpatialWeight H.L i a) ^ 2 ≤ 4 * T.t ^ (-(6 * Freedman.betaPar)) := fun a hle => by
    have ht3_ge1 : (1 : ℝ) ≤ T.t ^ (-3 : ℝ) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos ht0 ht1 (by norm_num)
    have hw : torusSpatialWeight H.L i a ≤ 2 * T.t ^ (-(3 * Freedman.betaPar)) := by
      unfold torusSpatialWeight TrialConc.spatialWeight
      calc (1 + (ResetGeom.torusLinfDist H.L i a : ℝ)) ^ Freedman.betaPar
          ≤ (2 * T.t ^ (-3 : ℝ)) ^ Freedman.betaPar := Real.rpow_le_rpow (by positivity) (by linarith) hbeta_nn
        _ = 2 ^ Freedman.betaPar * (T.t ^ (-3 : ℝ)) ^ Freedman.betaPar := Real.mul_rpow (by norm_num) (Real.rpow_nonneg ht0.le _)
        _ ≤ 2 * T.t ^ (-(3 * Freedman.betaPar)) := by
            rw [← Real.rpow_mul ht0.le, show (-3 : ℝ) * Freedman.betaPar = -(3 * Freedman.betaPar) by ring]
            have h2b : (2 : ℝ) ^ Freedman.betaPar ≤ 2 := by
              conv_rhs => rw [← Real.rpow_one (2 : ℝ)]
              exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by unfold Freedman.betaPar; norm_num)
            exact mul_le_mul_of_nonneg_right h2b (Real.rpow_nonneg ht0.le _)
    have hsq := pow_le_pow_left₀ (torusSpatialWeight_pos H.L i a).le hw 2
    rw [mul_pow, ← Real.rpow_natCast (T.t ^ (-(3 * Freedman.betaPar))) 2, ← Real.rpow_mul ht0.le] at hsq
    refine hsq.trans_eq ?_; norm_num; congr 2; ring
  have hact_sum : ∀ (f : Torus3D H.L → ℝ), (∀ a, a ∉ st.curSt.activeSet → f a = 0) →
      ∑ a : Torus3D H.L, f a = ∑ a ∈ st.curSt.activeSet, f a := fun f hf =>
    (Finset.sum_subset (Finset.subset_univ _) fun a _ ha => hf a ha).symm
  have hzero_na : ∀ a, a ∉ st.curSt.activeSet → tilePhysH T st i a = 0 := fun a ha => by simp [tilePhysH, ha]
  set S_near := st.curSt.activeSet.filter fun a => (ResetGeom.torusLinfDist H.L i a : ℝ) ≤ T.t ^ (-3 : ℝ)
  set S_far := st.curSt.activeSet.filter fun a => T.t ^ (-3 : ℝ) < (ResetGeom.torusLinfDist H.L i a : ℝ)
  have hsplit : ∀ g : Torus3D H.L → ℝ, ∑ a ∈ st.curSt.activeSet, g a = (∑ a ∈ S_near, g a) + ∑ a ∈ S_far, g a := fun g => by
    rw [← Finset.sum_filter_add_sum_filter_not st.curSt.activeSet (fun a => (ResetGeom.torusLinfDist H.L i a : ℝ) ≤ T.t ^ (-3 : ℝ))]
    congr 1; exact Finset.sum_congr (by ext a; simp [S_far, not_le]) fun _ _ => rfl
  have hfar_i := hfar i hi
  have h4_le_w2 : T.t ^ (4 : ℝ) ≤ T.t ^ (-(6 * Freedman.betaPar)) :=
    Real.rpow_le_rpow_of_exponent_ge ht0 ht1 (by unfold Freedman.betaPar; norm_num)
  have h1 : ∑ a : Torus3D H.L, (torusSpatialWeight H.L i a) ^ 2 * ‖tilePhysH T st i a‖ ^ 2 ≤
      (4 * C_col ^ 2 + P.C_A ^ 2) * T.t ^ (-(6 * Freedman.betaPar)) := by
    rw [hact_sum _ (fun a ha => by simp [hzero_na a ha]), hsplit]
    have hnear : ∑ a ∈ S_near, (torusSpatialWeight H.L i a) ^ 2 * ‖tilePhysH T st i a‖ ^ 2 ≤
        4 * C_col ^ 2 * T.t ^ (-(6 * Freedman.betaPar)) := by
      calc ∑ a ∈ S_near, (torusSpatialWeight H.L i a) ^ 2 * ‖tilePhysH T st i a‖ ^ 2
          ≤ ∑ a ∈ S_near, (4 * T.t ^ (-(6 * Freedman.betaPar))) * ‖tilePhysH T st i a‖ ^ 2 :=
            Finset.sum_le_sum fun a ha => mul_le_mul_of_nonneg_right (hnear_w2 a (Finset.mem_filter.mp ha).2) (sq_nonneg _)
        _ = 4 * T.t ^ (-(6 * Freedman.betaPar)) * ∑ a ∈ S_near, ‖tilePhysH T st i a‖ ^ 2 := (Finset.mul_sum _ _ _).symm
        _ ≤ 4 * T.t ^ (-(6 * Freedman.betaPar)) * C_col ^ 2 := mul_le_mul_of_nonneg_left
            ((Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _).trans (han.2.2.1 i)) (by positivity)
        _ = 4 * C_col ^ 2 * T.t ^ (-(6 * Freedman.betaPar)) := by ring
    have hfar' : P.C_A ^ 2 * T.t ^ 4 ≤ P.C_A ^ 2 * T.t ^ (-(6 * Freedman.betaPar)) := by
      have : T.t ^ 4 = T.t ^ (4 : ℝ) := by exact_mod_cast (Real.rpow_natCast T.t 4).symm
      rw [this]; exact mul_le_mul_of_nonneg_left h4_le_w2 (sq_nonneg _)
    linarith
  have h2 : ∑ a : Torus3D H.L, (torusSpatialWeight H.L i a) ^ 4 * ‖tilePhysH T st i a‖ ^ 4 ≤
      (16 * (C_pre + C_pre ^ 4) + P.C_A ^ 4) * T.t ^ (1 + Freedman.deltaPar - 12 * Freedman.betaPar) := by
    rw [hact_sum _ (fun a ha => by simp [hzero_na a ha]), hsplit]
    have hH_all : ∑ a : Torus3D H.L, ‖tilePhysH T st i a‖ ^ 4 ≤ (C_pre + C_pre ^ 4) * T.t ^ (1 + Freedman.deltaPar) := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
      have hdiag : ‖tilePhysH T st i i‖ ^ 4 ≤ C_pre ^ 4 * T.t ^ (1 + Freedman.deltaPar) := by
        have hp := pow_le_pow_left₀ (norm_nonneg _) (han.2.1 i i) 4
        rw [mul_pow, show (Real.sqrt T.t) ^ 4 = T.t ^ (2 : ℝ) by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul ht0.le]; congr 1; norm_num] at hp
        exact hp.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge ht0 ht1 (by unfold Freedman.deltaPar; norm_num)) (by positivity))
      have hoff : ∑ a ∈ Finset.univ.erase i, ‖tilePhysH T st i a‖ ^ 4 ≤ C_pre * T.t ^ (1 + Freedman.deltaPar) := by
        rw [← rowFourthSumH_eq_erase]; exact hpre.hH_cap i hi
      linarith
    have hnear : ∑ a ∈ S_near, (torusSpatialWeight H.L i a) ^ 4 * ‖tilePhysH T st i a‖ ^ 4 ≤
        16 * (C_pre + C_pre ^ 4) * T.t ^ (1 + Freedman.deltaPar - 12 * Freedman.betaPar) := by
      have hw4 : ∀ a ∈ S_near, (torusSpatialWeight H.L i a) ^ 4 ≤ 16 * T.t ^ (-(12 * Freedman.betaPar)) := fun a ha => by
        have hsq := pow_le_pow_left₀ (sq_nonneg _) (hnear_w2 a (Finset.mem_filter.mp ha).2) 2
        rw [show ((torusSpatialWeight H.L i a) ^ 2) ^ 2 = (torusSpatialWeight H.L i a) ^ 4 by ring,
          mul_pow, ← Real.rpow_natCast (T.t ^ (-(6 * Freedman.betaPar))) 2, ← Real.rpow_mul ht0.le] at hsq
        refine hsq.trans_eq ?_; norm_num; congr 2; ring
      calc ∑ a ∈ S_near, (torusSpatialWeight H.L i a) ^ 4 * ‖tilePhysH T st i a‖ ^ 4
          ≤ (16 * T.t ^ (-(12 * Freedman.betaPar))) * ∑ a ∈ S_near, ‖tilePhysH T st i a‖ ^ 4 := by
            rw [Finset.mul_sum]; exact Finset.sum_le_sum fun a ha => mul_le_mul_of_nonneg_right (hw4 a ha) (by positivity)
        _ ≤ (16 * T.t ^ (-(12 * Freedman.betaPar))) * ((C_pre + C_pre ^ 4) * T.t ^ (1 + Freedman.deltaPar)) :=
            mul_le_mul_of_nonneg_left ((Finset.sum_le_univ_sum_of_nonneg fun _ => by positivity).trans hH_all) (by positivity)
        _ = 16 * (C_pre + C_pre ^ 4) * T.t ^ (1 + Freedman.deltaPar - 12 * Freedman.betaPar) := by
            rw [show 16 * T.t ^ (-(12 * Freedman.betaPar)) * ((C_pre + C_pre ^ 4) * T.t ^ (1 + Freedman.deltaPar)) =
              16 * (C_pre + C_pre ^ 4) * (T.t ^ (-(12 * Freedman.betaPar)) * T.t ^ (1 + Freedman.deltaPar)) by ring,
              ← Real.rpow_add ht0]; congr 2; ring
    have hfar4 : ∑ a ∈ S_far, (torusSpatialWeight H.L i a) ^ 4 * ‖tilePhysH T st i a‖ ^ 4 ≤
        P.C_A ^ 4 * T.t ^ (1 + Freedman.deltaPar - 12 * Freedman.betaPar) := by
      have hsq_le : ∑ a ∈ S_far, ((torusSpatialWeight H.L i a) ^ 2 * ‖tilePhysH T st i a‖ ^ 2) ^ 2 ≤
          (∑ a ∈ S_far, (torusSpatialWeight H.L i a) ^ 2 * ‖tilePhysH T st i a‖ ^ 2) ^ 2 :=
        Finset.sum_sq_le_sq_sum_of_nonneg fun a _ => by positivity
      have hlhs : ∑ a ∈ S_far, (torusSpatialWeight H.L i a) ^ 4 * ‖tilePhysH T st i a‖ ^ 4 =
          ∑ a ∈ S_far, ((torusSpatialWeight H.L i a) ^ 2 * ‖tilePhysH T st i a‖ ^ 2) ^ 2 :=
        Finset.sum_congr rfl fun _ _ => by ring
      rw [hlhs]
      have hp := hsq_le.trans (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => by positivity) hfar_i 2)
      rw [mul_pow, show (P.C_A ^ 2) ^ 2 = P.C_A ^ 4 by ring, show (T.t ^ 4) ^ 2 = T.t ^ (8 : ℝ) by
        rw [show (T.t ^ 4) ^ 2 = T.t ^ 8 by ring]; exact_mod_cast (Real.rpow_natCast T.t 8).symm] at hp
      exact hp.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge ht0 ht1 (by unfold Freedman.deltaPar Freedman.betaPar; norm_num)) (by positivity))
    linarith
  refine ⟨h1, h2, fun hi_test => ?_⟩
  rw [hact_sum _ (fun a ha => by simp [hzero_na a ha]), hsplit]
  have hS_all : ∑ a ∈ st.curSt.activeSet, ‖tilePhysH T st i a‖ ^ 2 * (‖tileDiagU T st a‖ ^ 2 + T.t) ≤
      (4 + C_pre ^ 4 + C_col ^ 2) * T.t ^ (Freedman.deltaPar / 2) := by
    have hUsum : ∑ a ∈ st.curSt.activeSet, ‖tilePhysH T st i a‖ ^ 2 * ‖tileDiagU T st a‖ ^ 2 ≤
        (4 + C_pre ^ 4) * T.t ^ (Freedman.deltaPar / 2) := by
      have h1' : ∑ a ∈ st.curSt.activeSet, ‖tilePhysH T st i a‖ ^ 2 * ‖tileDiagU T st a‖ ^ 2 ≤
          ∑ a : Torus3D H.L, ‖tilePhysH T st i a‖ ^ 2 * ‖tileDiagU T st a‖ ^ 2 :=
        Finset.sum_le_univ_sum_of_nonneg fun _ => by positivity
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)] at h1'
      have hoff : ∑ a ∈ Finset.univ.erase i, ‖tilePhysH T st i a‖ ^ 2 * ‖tileDiagU T st a‖ ^ 2 ≤ 4 * T.t ^ (Freedman.deltaPar / 2) := by
        have hS := (hpre.hS_test i hi_test hi).trans (tileConfig_rExp_bounds T).2.2.2.2
        rw [weightedDefectS_eq_erase] at hS
        exact (le_of_eq (Finset.sum_congr rfl fun _ _ => by rw [norm_mul, mul_pow])).trans hS
      have hdiag : ‖tilePhysH T st i i‖ ^ 2 * ‖tileDiagU T st i‖ ^ 2 ≤ C_pre ^ 4 * T.t ^ (Freedman.deltaPar / 2) := by
        have hhi := pow_le_pow_left₀ (norm_nonneg _) (han.2.1 i i) 2
        rw [mul_pow, Real.sq_sqrt ht0.le] at hhi
        have hUi := (hpre.hU_cap i hi).trans (mul_le_mul_of_nonneg_left
          (Real.rpow_le_one ht0.le ht1 (by unfold Freedman.aStarPar Freedman.sPar; norm_num)) hC0.le)
        rw [mul_one] at hUi
        have hUi2 := pow_le_pow_left₀ (norm_nonneg _) hUi 2
        have ht_le := Real.rpow_le_rpow_of_exponent_ge ht0 ht1 (show Freedman.deltaPar / 2 ≤ 1 by unfold Freedman.deltaPar; norm_num)
        rw [Real.rpow_one] at ht_le
        calc ‖tilePhysH T st i i‖ ^ 2 * ‖tileDiagU T st i‖ ^ 2 ≤ (C_pre ^ 2 * T.t) * C_pre ^ 2 :=
              mul_le_mul hhi hUi2 (sq_nonneg _) (by positivity)
          _ = C_pre ^ 4 * T.t := by ring
          _ ≤ C_pre ^ 4 * T.t ^ (Freedman.deltaPar / 2) := mul_le_mul_of_nonneg_left ht_le (by positivity)
      linarith
    have htsum : ∑ a ∈ st.curSt.activeSet, ‖tilePhysH T st i a‖ ^ 2 * T.t ≤ C_col ^ 2 * T.t ^ (Freedman.deltaPar / 2) := by
      rw [← Finset.sum_mul]
      have ht_le := Real.rpow_le_rpow_of_exponent_ge ht0 ht1 (show Freedman.deltaPar / 2 ≤ 1 by unfold Freedman.deltaPar; norm_num)
      rw [Real.rpow_one] at ht_le
      exact mul_le_mul ((Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _).trans (han.2.2.1 i)) ht_le ht0.le (sq_nonneg _)
    calc ∑ a ∈ st.curSt.activeSet, ‖tilePhysH T st i a‖ ^ 2 * (‖tileDiagU T st a‖ ^ 2 + T.t)
        = (∑ a ∈ st.curSt.activeSet, ‖tilePhysH T st i a‖ ^ 2 * ‖tileDiagU T st a‖ ^ 2) +
          ∑ a ∈ st.curSt.activeSet, ‖tilePhysH T st i a‖ ^ 2 * T.t := by
          rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring
      _ ≤ (4 + C_pre ^ 4 + C_col ^ 2) * T.t ^ (Freedman.deltaPar / 2) := by linarith
  have hnear : ∑ a ∈ S_near, (torusSpatialWeight H.L i a) ^ 2 * ‖tilePhysH T st i a‖ ^ 2 * (‖tileDiagU T st a‖ ^ 2 + T.t) ≤
      4 * (4 + C_pre ^ 4 + C_col ^ 2) * T.t ^ (Freedman.deltaPar / 2 - 6 * Freedman.betaPar) := by
    calc ∑ a ∈ S_near, (torusSpatialWeight H.L i a) ^ 2 * ‖tilePhysH T st i a‖ ^ 2 * (‖tileDiagU T st a‖ ^ 2 + T.t)
        ≤ (4 * T.t ^ (-(6 * Freedman.betaPar))) * ∑ a ∈ S_near, ‖tilePhysH T st i a‖ ^ 2 * (‖tileDiagU T st a‖ ^ 2 + T.t) := by
          rw [Finset.mul_sum]; refine Finset.sum_le_sum fun a ha => ?_
          have := mul_le_mul_of_nonneg_right (hnear_w2 a (Finset.mem_filter.mp ha).2) (by positivity : 0 ≤ ‖tilePhysH T st i a‖ ^ 2 * (‖tileDiagU T st a‖ ^ 2 + T.t))
          linarith
      _ ≤ (4 * T.t ^ (-(6 * Freedman.betaPar))) * ((4 + C_pre ^ 4 + C_col ^ 2) * T.t ^ (Freedman.deltaPar / 2)) :=
          mul_le_mul_of_nonneg_left ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by positivity).trans hS_all) (by positivity)
      _ = 4 * (4 + C_pre ^ 4 + C_col ^ 2) * T.t ^ (Freedman.deltaPar / 2 - 6 * Freedman.betaPar) := by
          rw [show 4 * T.t ^ (-(6 * Freedman.betaPar)) * ((4 + C_pre ^ 4 + C_col ^ 2) * T.t ^ (Freedman.deltaPar / 2)) =
            4 * (4 + C_pre ^ 4 + C_col ^ 2) * (T.t ^ (-(6 * Freedman.betaPar)) * T.t ^ (Freedman.deltaPar / 2)) by ring,
            ← Real.rpow_add ht0]; congr 2; ring
  have hfarS : ∑ a ∈ S_far, (torusSpatialWeight H.L i a) ^ 2 * ‖tilePhysH T st i a‖ ^ 2 * (‖tileDiagU T st a‖ ^ 2 + T.t) ≤
      P.C_A ^ 2 * (C_pre ^ 2 + 1) * T.t ^ (Freedman.deltaPar / 2 - 6 * Freedman.betaPar) := by
    calc ∑ a ∈ S_far, (torusSpatialWeight H.L i a) ^ 2 * ‖tilePhysH T st i a‖ ^ 2 * (‖tileDiagU T st a‖ ^ 2 + T.t)
        ≤ (C_pre ^ 2 + 1) * ∑ a ∈ S_far, (torusSpatialWeight H.L i a) ^ 2 * ‖tilePhysH T st i a‖ ^ 2 := by
          rw [Finset.mul_sum]; refine Finset.sum_le_sum fun a ha => ?_
          have hUa := (hpre.hU_cap a (Finset.mem_filter.mp ha).1).trans (mul_le_mul_of_nonneg_left
            (Real.rpow_le_one ht0.le ht1 (by unfold Freedman.aStarPar Freedman.sPar; norm_num)) hC0.le)
          rw [mul_one] at hUa
          have hUa2 := pow_le_pow_left₀ (norm_nonneg _) hUa 2
          have h1 := mul_le_mul_of_nonneg_left (show ‖tileDiagU T st a‖ ^ 2 + T.t ≤ C_pre ^ 2 + 1 by linarith)
            (mul_nonneg (sq_nonneg (torusSpatialWeight H.L i a)) (sq_nonneg ‖tilePhysH T st i a‖))
          linarith
      _ ≤ (C_pre ^ 2 + 1) * (P.C_A ^ 2 * T.t ^ 4) := mul_le_mul_of_nonneg_left hfar_i (by positivity)
      _ ≤ P.C_A ^ 2 * (C_pre ^ 2 + 1) * T.t ^ (Freedman.deltaPar / 2 - 6 * Freedman.betaPar) := by
          have ht4 : T.t ^ 4 ≤ T.t ^ (Freedman.deltaPar / 2 - 6 * Freedman.betaPar) := by
            rw [show T.t ^ 4 = T.t ^ (4 : ℝ) by exact_mod_cast (Real.rpow_natCast T.t 4).symm]
            exact Real.rpow_le_rpow_of_exponent_ge ht0 ht1 (by unfold Freedman.deltaPar Freedman.betaPar; norm_num)
          have hm := mul_le_mul_of_nonneg_left ht4 (by positivity : 0 ≤ P.C_A ^ 2 * (C_pre ^ 2 + 1))
          linarith
  linarith

lemma runTilePrefix_stepOverride_eq (T : TileConfig P H s l) (st0 : GlobalStageState H.L)
    (initSign : Torus3D H.L → Bool) (A_pass : ℝ) {k : ℕ} (hk : k < T.numSlots) (ω : TileOmega P H T)
    (idx : Fin (T.numSlots - k)) (ξ : Bool)
    (u : (c : {c // c ∈ stepRestCoords T st0 initSign A_pass k hk ω}) → TileVal H.L T.numSlots T.U_phys (H.m - s) c.1) :
    let ω' := stepOverride T st0 initSign A_pass k hk ω idx ξ u
    runTilePrefix T st0 initSign A_pass k ω' = runTilePrefix T st0 initSign A_pass k ω ∧
    omegaLehmer T ω' ⟨k, hk⟩ = idx ∧ omegaAuxBit T ω' ⟨k, hk⟩ = ξ ∧
    runTilePrefix T st0 initSign A_pass (k + 1) ω' = stepTileExec T A_pass ω' (runTilePrefix T st0 initSign A_pass k ω) := by
  intro ω'
  have hslot_nr : TileCoord.slot (L := H.L) (U_phys := T.U_phys) (remStages := H.m - s) ⟨k, hk⟩ ∉
      (runTilePrefix T st0 initSign A_pass k ω).readCoords :=
    slot_not_mem_readCoords_before T st0 initSign A_pass k ω ⟨k, hk⟩ le_rfl
  have hagree : ∀ c ∈ (runTilePrefix T st0 initSign A_pass k ω).readCoords, ω c = ω' c := fun c hc => by
    dsimp only [ω', stepOverride]
    have hne : c ≠ TileCoord.slot ⟨k, hk⟩ := fun h => hslot_nr (h ▸ hc)
    have hnr : c ∉ stepRestCoords T st0 initSign A_pass k hk ω := fun h =>
      (Finset.mem_sdiff.mp (Finset.mem_of_mem_erase h)).2 hc
    rw [dite_eq_right hne, dite_eq_right hnr]
  have hpref : runTilePrefix T st0 initSign A_pass k ω' = runTilePrefix T st0 initSign A_pass k ω :=
    (runTilePrefix_depends_on_readCoords T st0 initSign A_pass k ω ω' hagree).1.symm
  have hslot_val : ω' (.slot ⟨k, hk⟩) = (lehmerDecodeEquiv ⟨k, hk⟩).symm (idx, ξ) := by
    simp only [ω', stepOverride, ↓reduceDIte]; rfl
  have hleh : omegaLehmer T ω' ⟨k, hk⟩ = idx := by
    unfold omegaLehmer; rw [hslot_val]
    exact congrArg Prod.fst ((lehmerDecodeEquiv ⟨k, hk⟩).apply_symm_apply (idx, ξ))
  have haux : omegaAuxBit T ω' ⟨k, hk⟩ = ξ := by
    unfold omegaAuxBit; rw [hslot_val]
    exact congrArg Prod.snd ((lehmerDecodeEquiv ⟨k, hk⟩).apply_symm_apply (idx, ξ))
  exact ⟨hpref, hleh, haux, by change stepTileExec T A_pass ω' (runTilePrefix T st0 initSign A_pass k ω') = _; rw [hpref]⟩

lemma stepOverride_self (T : TileConfig P H s l) (st0 : GlobalStageState H.L)
    (initSign : Torus3D H.L → Bool) (A_pass : ℝ) {k : ℕ} (hk : k < T.numSlots) (ω : TileOmega P H T) :
    stepOverride T st0 initSign A_pass k hk ω (omegaLehmer T ω ⟨k, hk⟩) (omegaAuxBit T ω ⟨k, hk⟩) (fun c => ω c.1) = ω := by
  funext c; unfold stepOverride; split_ifs with h1 h2
  · subst h1; exact (lehmerDecodeEquiv ⟨k, hk⟩).symm_apply_apply (ω (.slot ⟨k, hk⟩))
  · rfl
  · rfl

lemma sum_remSlots_idx_eq {E : Type*} [AddCommMonoid E] {L : ℕ} [NeZero L]
    (rs : List (Torus3D L)) {m : ℕ} (hnd : rs.Nodup) (hlen : rs.length = m) (f : Torus3D L → E) :
    ∑ idx : Fin m, f (rs[idx.val]'(by omega)) = ∑ x ∈ rs.toFinset, f x := by
  refine Finset.sum_bij (fun idx _ => rs[idx.val]'(by omega))
    (fun idx _ => List.mem_toFinset.mpr (List.getElem_mem _))
    (fun a _ b _ h => Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp h))
    (fun x hx => ?_) (fun _ _ => rfl)
  rcases List.getElem_of_mem (List.mem_toFinset.mp hx) with ⟨i, hi, rfl⟩
  exact ⟨⟨i, by omega⟩, Finset.mem_univ _, rfl⟩

lemma sum_torus_add_right {E : Type*} [AddCommMonoid E] {L : ℕ} [NeZero L]
    (δ : Torus3D L) (f : Torus3D L → E) :
    ∑ x : Torus3D L, f (x + δ) = ∑ y : Torus3D L, f y :=
  Fintype.sum_equiv (Equiv.addRight δ) _ _ (fun _ => rfl)

/-- Cascade deletion set `Z_del` for one step at slot `x` (`∅` outside non-aborted late cascades). -/
def stepZdel (T : TileConfig P H s l) (st : TileExecState P H T) (x : Torus3D H.L) (ω' : TileOmega P H T) :
    Finset (Torus3D H.L) :=
  if (st.curSt.site x).kind = .terminal ∨ (st.curSt.site x).kind = .auxiliary ∨ T.allAux = true then ∅
  else if T.isLate = true ∧ 1 ≤ s ∧ omegaNextFlip T ω' x = true then
    let cs := bfsCascade T.B_cap T.R0 (st.curSt.activeSet \ st.curSt.pendingSet) st.savedSign (omegaFinalSign T st.savedSign ω') x
    if cs.aborted then ∅ else cs.queried
  else ∅

/-- Passive far-step predicate matching `stepTileExec`. -/
def stepIsFar (T : TileConfig P H s l) (st : TileExecState P H T) (x : Torus3D H.L) (ω' : TileOmega P H T)
    (i j : Torus3D H.L) : Bool :=
  if (st.curSt.site x).kind = .terminal ∨ (st.curSt.site x).kind = .auxiliary ∨ T.allAux = true then true
  else if T.isLate = true ∧ 1 ≤ s ∧ omegaNextFlip T ω' x = true then
    decide (T.Ralarm < 10 * ResetGeom.torusLinfDist H.L i x ∧ T.Ralarm < 10 * ResetGeom.torusLinfDist H.L j x)
  else true

/-- Filled physical `h` increment `-∑_{δ,δ'} stepDispC δ δ' * h i (x+δ) * h (x+δ') j`. -/
def stepFillH (T : TileConfig P H s l) (st : TileExecState P H T) (x : Torus3D H.L)
    (ξ : Bool) (ω' : TileOmega P H T) (i j : Torus3D H.L) : ℂ :=
  -∑ δ ∈ cascadeDispBall T, ∑ δ' ∈ cascadeDispBall T,
    stepDispC T st x ξ ω' δ δ' * tilePhysH T st i (x + δ) * tilePhysH T st (x + δ') j

/-- Filled physical diagonal defect increment `stepFillH i i / √t`. -/
def stepFillU (T : TileConfig P H s l) (st : TileExecState P H T) (x : Torus3D H.L)
    (ξ : Bool) (ω' : TileOmega P H T) (i : Torus3D H.L) : ℂ :=
  stepFillH T st x ξ ω' i i / (Real.sqrt T.t : ℂ)

/-- Filled passive resolvent increment `-∑_{δ,δ'} (√t √A_{x+δ} √A_{x+δ'} stepDispC δ δ') G i (x+δ) G (x+δ') j`. -/
def stepFillG (T : TileConfig P H s l) (st : TileExecState P H T) (x : Torus3D H.L)
    (ξ : Bool) (ω' : TileOmega P H T) (i j : Torus3D H.L) : ℂ :=
  -∑ δ ∈ cascadeDispBall T, ∑ δ' ∈ cascadeDispBall T,
    ((Real.sqrt T.t : ℂ) * st.sqrtA (x + δ) * st.sqrtA (x + δ') * stepDispC T st x ξ ω' δ δ') *
      st.fullG i (x + δ) * st.fullG (x + δ') j

lemma zero_mem_cascadeDispBall (T : TileConfig P H s l) : (0 : Torus3D H.L) ∈ cascadeDispBall T :=
  Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [torusLinfDist_self]; exact Nat.zero_le _⟩

/-- Non-cascade single-slot `slotGamma` bound `≤ slotGammaMaxConst * T.t ^ aPar`. -/
lemma slotGamma_noncascade_norm_le {A_pass C_pre : ℝ} {T : TileConfig P H s l} {st : TileExecState P H T}
    (hpre : TilePrestateCond P H T A_pass C_pre st) (hsm : TileStepSmallParams P H T C_pre)
    {x : Torus3D H.L} (hx_rem : x ∈ st.remSlots) (hx_act : x ∈ st.curSt.activeSet)
    (ξ f_next : Bool)
    (hnc : ¬(¬((st.curSt.site x).kind = .auxiliary ∨ T.allAux = true) ∧ T.isLate = true ∧ 1 ≤ s ∧ f_next = true)) :
    ‖slotGamma T st x ξ f_next‖ ≤ slotGammaMaxConst P.C_r P.c_A * T.t ^ Freedman.aPar := by
  have ht0 := T.t_pos; have ht1 := T.t_le_one
  have hcA := P.hcA_pos; have hCr : 0 < P.C_r := lt_of_lt_of_le P.hcr_pos P.hcr_le
  have hslot := tile_single_slot_gamma_and_c_moments hpre hsm.ht_small hsm.ht_U hsm.ht_aux hsm.ht_sec hsm.hlam_r hx_rem hx_act
  by_cases haux : (st.curSt.site x).kind = .auxiliary ∨ T.allAux = true
  · exact (tile_slot_gamma_aux_moments hpre hsm.ht_aux hx_rem hx_act haux).2.2.2.2.2.2 ξ f_next
  · by_cases hlate : T.isLate = true
    · have hs1 : 1 ≤ s := by
        by_contra h0; have hs0 : s = 0 := by omega
        exact Bool.noConfusion (hlate.symm.trans (s_eq_zero_not_isLate T hs0))
      have hf : f_next = false := Bool.eq_false_iff.mpr fun h => hnc ⟨haux, hlate, hs1, h⟩
      subst hf
      have hx_coup : (st.curSt.site x).kind = .coupled := by
        cases hk : (st.curSt.site x).kind with
        | coupled => rfl | auxiliary => exact absurd (Or.inl hk) haux
        | terminal => exact absurd hk (Finset.mem_filter.mp hx_act).2
      have hclk : (st.curSt.site x).clockIdx = s := hpre.hclock_rem x hx_rem hx_coup
      have ha_eq : (st.curSt.site x).a = Replay.reportVal P.σ P.q H.m s (Anderson3D.signVal (st.savedSign x)) := by
        have := (hpre.hcoup_cons x hx_act hx_coup).2; rwa [hclk] at this
      set Δ := (coupledSlotUpdate P H s (st.curSt.site x) (st.savedSign x) false).2.2.1
      have hΔ_eq : Δ = Replay.reportVal P.σ P.q H.m (s + 1) (if false then -Anderson3D.signVal (st.savedSign x) else Anderson3D.signVal (st.savedSign x)) -
          Replay.reportVal P.σ P.q H.m s (Anderson3D.signVal (st.savedSign x)) := by
        dsimp only [Δ, coupledSlotUpdate]; rw [signVal_xor_eq, ha_eq]; rfl
      have hΔ_bd := coupled_delta_bounds T (st.savedSign x) false hsm.ht_small
      have hΔ_le : |Δ| ≤ 2 * T.t ^ Freedman.aPar := by rw [hΔ_eq]; exact hΔ_bd.2 (by simp)
      have hden : (1 / 2 : ℝ) ≤ ‖1 + (Δ : ℂ) * tileDiagU T st x‖ := by
        have h2 : |Δ| ≤ 2 := by rw [hΔ_eq]; exact hΔ_bd.1.trans (by linarith [lam_le_one H])
        have hpr : ‖(Δ : ℂ) * tileDiagU T st x‖ ≤ 1 / 2 := by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          exact (mul_le_mul h2 (hpre.hU_cap x hx_act) (norm_nonneg _) (by norm_num)).trans (by linarith [hsm.ht_U])
        have htri := norm_add_le (1 + (Δ : ℂ) * tileDiagU T st x) (-((Δ : ℂ) * tileDiagU T st x))
        rw [add_neg_cancel_right, norm_one, norm_neg] at htri; linarith
      have hγ_le : ‖slotGamma T st x ξ false‖ ≤ 4 * T.t ^ Freedman.aPar := by
        unfold slotGamma; rw [ite_eq_right haux, norm_div, Complex.norm_real, Real.norm_eq_abs]
        exact (div_le_div₀ (by positivity) hΔ_le (by norm_num) hden).trans_eq (by ring)
      exact hγ_le.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg ht0.le _))
    · have hlam_le : H.lam ≤ T.t ^ Freedman.aPar := le_of_not_gt (of_decide_eq_false (Bool.eq_false_iff.mpr hlate))
      exact (hslot.2.2.2.2.2.2.2.2.2.2.2.1 ξ f_next).trans
        (mul_le_mul_of_nonneg_left hlam_le (le_trans (by norm_num) (le_max_left _ _)))

/-- Non-aborted cascade branch of `stepTileExec_step_decomp` (factored for fast elaboration). -/
private lemma stepTileExec_cascade_decomp {A_pass C_pre : ℝ} {T : TileConfig P H s l}
    {st : TileExecState P H T} (hnotstop : st.stopped = false)
    (hpre : TilePrestateCond P H T A_pass C_pre st) (hsm : TileStepSmallParams P H T C_pre)
    (ω' : TileOmega P H T) (hk_st : st.stepIdx < T.numSlots)
    (hrem_lt : (omegaLehmer T ω' ⟨st.stepIdx, hk_st⟩).val < st.remSlots.length)
    (ξ : Bool) (haux_val : omegaAuxBit T ω' ⟨st.stepIdx, hk_st⟩ = ξ)
    {x : Torus3D H.L} (hx_get : st.remSlots[(omegaLehmer T ω' ⟨st.stepIdx, hk_st⟩).val]'hrem_lt = x)
    (hx_rem : x ∈ st.remSlots) (hx_act : x ∈ st.curSt.activeSet)
    (hterm : (st.curSt.site x).kind ≠ .terminal)
    (haux : ¬((st.curSt.site x).kind = .auxiliary ∨ T.allAux = true))
    (hx_coup : (st.curSt.site x).kind = .coupled)
    (hrev : T.isLate = true ∧ 1 ≤ s ∧ omegaNextFlip T ω' x = true)
    (hab : (bfsCascade T.B_cap T.R0 (st.curSt.activeSet \ st.curSt.pendingSet) st.savedSign (omegaFinalSign T st.savedSign ω') x).aborted = false) :
    let st' := stepTileExec T A_pass ω' st
    let Z := stepZdel T st x ω'
    st'.curSt.activeSet = st.curSt.activeSet \ Z ∧
    Z ⊆ st.curSt.activeSet ∧
    (∀ z ∈ Z, ResetGeom.torusLinfDist H.L x z ≤ (T.B_cap + 1) * T.R0) ∧
    (∀ i j, st'.recW i j - st.recW i j =
      if i ∈ st'.curSt.activeSet ∧ j ∈ st'.curSt.activeSet then
        torusSpatialWeight H.L i j * (stepFillH T st x ξ ω' i j / (Real.sqrt T.t : ℂ)) else 0) ∧
    (∀ i, st'.recU i - st.recU i = if i ∈ st'.curSt.activeSet then stepFillU T st x ξ ω' i else 0) ∧
    (∀ i, st'.recH i - st.recH i = if i ∈ st'.curSt.activeSet then
      (∑ j ∈ Finset.univ.erase i, (‖tilePhysH T st i j + stepFillH T st x ξ ω' i j‖ ^ 4 - ‖tilePhysH T st i j‖ ^ 4)) -
        ∑ j ∈ Z, ‖tilePhysH T st i j + stepFillH T st x ξ ω' i j‖ ^ 4 else 0) ∧
    (∀ i, st'.recS i - st.recS i = if i ∈ st'.curSt.activeSet then
      (∑ j ∈ Finset.univ.erase i, (‖(tilePhysH T st i j + stepFillH T st x ξ ω' i j) *
          (tileDiagU T st j + stepFillU T st x ξ ω' j)‖ ^ 2 - ‖tilePhysH T st i j * tileDiagU T st j‖ ^ 2)) -
        ∑ j ∈ Z, ‖(tilePhysH T st i j + stepFillH T st x ξ ω' i j) * (tileDiagU T st j + stepFillU T st x ξ ω' j)‖ ^ 2 else 0) ∧
    (∀ i j, st'.fullG i j - st.fullG i j = stepFillG T st x ξ ω' i j) ∧
    (∀ i j, st'.recPassUnwFar i j - st.recPassUnwFar i j = if stepIsFar T st x ω' i j then stepFillG T st x ξ ω' i j else 0) ∧
    (∀ i j, st'.recPassWtdFar i j - st.recPassWtdFar i j =
      if stepIsFar T st x ω' i j ∧ (i ∈ st.curSt.activeSet ∨ j ∈ st.curSt.activeSet) then
        torusSpatialWeight H.L i j * stepFillG T st x ξ ω' i j else 0) := by
  intro st' Z
  have _ := haux_val
  have ht0 := T.t_pos; have hsqt_ne : (Real.sqrt T.t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr ht0).ne'
  have hC0 : 0 < C_pre := lt_of_lt_of_le zero_lt_one hpre.hC_ge1
  have hCr : 0 < P.C_r := lt_of_lt_of_le P.hcr_pos P.hcr_le; have hcA := P.hcA_pos
  set finSign := omegaFinalSign T st.savedSign ω'
  set cs := bfsCascade T.B_cap T.R0 (st.curSt.activeSet \ st.curSt.pendingSet) st.savedSign finSign x
  have hZ_eq : Z = cs.queried := by simp [Z, stepZdel, hterm, haux, hrev, cs, finSign, hab]
  have hfar_eq : ∀ i j, stepIsFar T st x ω' i j =
      decide (T.Ralarm < 10 * ResetGeom.torusLinfDist H.L i x ∧ T.Ralarm < 10 * ResetGeom.torusLinfDist H.L j x) := fun _ _ => by
    simp [stepIsFar, hterm, haux, hrev]
  have hdet := tile_cascade_det_bounds hpre hsm.ht_small hsm.ht_U hsm.hlam_r hsm.hneum_casc hsm.hneum_ord hx_rem hx_act hx_coup finSign
  have hdet_na := hdet.2.2.2.1 hab
  have hZ_sub : cs.queried ⊆ st.curSt.activeSet := hdet.1
  have hsqA_ne : ∀ z ∈ cs.queried, st.sqrtA z ≠ 0 := fun z hz h0 => by
    have := (hpre.hA_bounds z (hZ_sub hz)).1; rw [← hpre.hsqA z (hZ_sub hz), h0, mul_zero, norm_zero] at this; linarith [P.hcA_pos]
  have hpm_nn : ∀ i, 0 ≤ st.portMass i := fun i => by
    by_cases hi : i ∈ st.curSt.activeSet
    · exact le_trans P.hq0.le (hpre.hpm_act i hi).1
    · rw [hpre.hpm_term i hi]
  have hsm_d : ((C_pre + P.C_r) / P.c_A) * ∑ z : {z // z ∈ cs.queried},
      ‖((P.σ * Anderson3D.signVal (finSign z.1) : ℝ) : ℂ) - tilePhysDiag T st z.1‖ ≤ 1 / 2 := by
    convert hdet_na.2.1 using 2; exact Finset.sum_congr rfl fun z _ => by simp
  have hG_Z : ∀ a ∈ cs.queried, ∀ b ∈ cs.queried, ‖st.fullG a b‖ ≤ (C_pre + P.C_r) / P.c_A := fun a ha b hb =>
    le_trans (by simpa using mul_le_mul_of_nonneg_right (torusSpatialWeight_ge1 H.L a b) (norm_nonneg _))
      (tilePrestate_active_G_decay hpre (hZ_sub ha) (hZ_sub hb))
  have hex := tile_cascade_step_exact st cs.queried finSign (by positivity : 0 ≤ (C_pre + P.C_r) / P.c_A)
    (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1) hpre.hHG hG_Z hsqA_ne hZ_sub hpm_nn hsm_d
  set dZ : Torus3D H.L → ℂ := fun z => if z ∈ cs.queried then ((P.σ * Anderson3D.signVal (finSign z) : ℝ) : ℂ) - tilePhysDiag T st z else 0
  set G_ZZ := TrialUpdates.blockSub st.fullG cs.queried
  set D_Z : Matrix {z // z ∈ cs.queried} {z // z ∈ cs.queried} ℂ := Matrix.diagonal fun z => dZ z.1
  set B_Z : Matrix {z // z ∈ cs.queried} {z // z ∈ cs.queried} ℂ := D_Z * (1 + G_ZZ * D_Z)⁻¹
  set C_phys : {z // z ∈ cs.queried} → {z // z ∈ cs.queried} → ℂ := fun z z' => B_Z z z' / ((Real.sqrt T.t : ℂ) * st.sqrtA z.1 * st.sqrtA z'.1)
  have hbase := bfsCascade_invariants T.B_cap T.R0 (by have := T.hB_ge; omega) (st.curSt.activeSet \ st.curSt.pendingSet) st.savedSign finSign x
  have hsum_bij : ∀ (F : Torus3D H.L → Torus3D H.L → ℂ),
      ∑ δ ∈ cascadeDispBall T, ∑ δ' ∈ cascadeDispBall T,
        (if h1 : x + δ ∈ cs.queried then if h2 : x + δ' ∈ cs.queried then
          B_Z ⟨x + δ, h1⟩ ⟨x + δ', h2⟩ * F (x + δ) (x + δ') else 0 else 0) =
      ∑ z : {z // z ∈ cs.queried}, ∑ z' : {z // z ∈ cs.queried}, B_Z z z' * F z.1 z'.1 := fun F => by
    have h1d : ∀ (g : Torus3D H.L → ℂ),
        ∑ δ ∈ cascadeDispBall T, (if x + δ ∈ cs.queried then g (x + δ) else 0) =
        ∑ z : {z // z ∈ cs.queried}, g z.1 := fun g => by
      rw [← Finset.sum_filter, Finset.sum_coe_sort cs.queried g]
      refine Finset.sum_bij (fun δ _ => x + δ)
        (fun δ hδ => (Finset.mem_filter.mp hδ).2) (fun a _ b _ h => add_left_cancel h)
        (fun z hz => ⟨z - x, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          have hd0 : ResetGeom.torusLinfDist H.L 0 (z - x) = ResetGeom.torusLinfDist H.L x z := by
            rw [show z - x = 0 + (z - x) by simp, torusLinfDist_add_right, ← torusLinfDist_add_right H.L x (z - x), add_sub_cancel]
          rw [hd0]; exact hbase.2.1 z hz⟩, by rw [add_sub_cancel]; exact hz⟩, add_sub_cancel _ _⟩)
        (fun _ _ => rfl)
    have hinner : ∀ δ ∈ cascadeDispBall T,
        ∑ δ' ∈ cascadeDispBall T, (if h1 : x + δ ∈ cs.queried then if h2 : x + δ' ∈ cs.queried then
          B_Z ⟨x + δ, h1⟩ ⟨x + δ', h2⟩ * F (x + δ) (x + δ') else 0 else 0) =
        if h1 : x + δ ∈ cs.queried then ∑ z' : {z // z ∈ cs.queried}, B_Z ⟨x + δ, h1⟩ z' * F (x + δ) z'.1 else 0 := fun δ _ => by
      by_cases h1 : x + δ ∈ cs.queried
      · simp only [h1, ↓reduceDIte]
        have h2d := h1d (fun w => if h2 : w ∈ cs.queried then B_Z ⟨x + δ, h1⟩ ⟨w, h2⟩ * F (x + δ) w else 0)
        have hlhs : ∑ δ' ∈ cascadeDispBall T, (if h2 : x + δ' ∈ cs.queried then B_Z ⟨x + δ, h1⟩ ⟨x + δ', h2⟩ * F (x + δ) (x + δ') else 0) =
            ∑ δ' ∈ cascadeDispBall T, (if x + δ' ∈ cs.queried then if h2 : x + δ' ∈ cs.queried then B_Z ⟨x + δ, h1⟩ ⟨x + δ', h2⟩ * F (x + δ) (x + δ') else 0 else 0) :=
          Finset.sum_congr rfl fun δ' _ => by by_cases h2 : x + δ' ∈ cs.queried <;> simp [h2]
        rw [hlhs, h2d]; exact Finset.sum_congr rfl fun z' _ => by simp [z'.2]
      · simp [h1]
    rw [Finset.sum_congr rfl hinner]
    have h1o := h1d (fun w => if h1 : w ∈ cs.queried then ∑ z' : {z // z ∈ cs.queried}, B_Z ⟨w, h1⟩ z' * F w z'.1 else 0)
    have hlhs : ∑ δ ∈ cascadeDispBall T, (if h1 : x + δ ∈ cs.queried then ∑ z' : {z // z ∈ cs.queried}, B_Z ⟨x + δ, h1⟩ z' * F (x + δ) z'.1 else 0) =
        ∑ δ ∈ cascadeDispBall T, (if x + δ ∈ cs.queried then if h1 : x + δ ∈ cs.queried then ∑ z' : {z // z ∈ cs.queried}, B_Z ⟨x + δ, h1⟩ z' * F (x + δ) z'.1 else 0 else 0) :=
      Finset.sum_congr rfl fun δ _ => by by_cases h1 : x + δ ∈ cs.queried <;> simp [h1]
    rw [hlhs, h1o]; exact Finset.sum_congr rfl fun z _ => by simp [z.2]
  have hdisp_eq : ∀ δ δ', stepDispC T st x ξ ω' δ δ' =
      if h1 : x + δ ∈ cs.queried then if h2 : x + δ' ∈ cs.queried then C_phys ⟨x + δ, h1⟩ ⟨x + δ', h2⟩ else 0 else 0 := fun δ δ' => by
    unfold stepDispC; simp only [hterm, haux, hrev, and_self, ↓reduceIte]
    change (if cs.aborted = true then 0 else _) = _
    rw [hab]; simp only [Bool.false_eq_true, ↓reduceIte]; rfl
  have hfillH_eq : ∀ i j, stepFillH T st x ξ ω' i j =
      -∑ z : {z // z ∈ cs.queried}, ∑ z' : {z // z ∈ cs.queried}, C_phys z z' * tilePhysH T st i z.1 * tilePhysH T st z'.1 j := fun i j => by
    unfold stepFillH; congr 1
    have hrew : ∀ δ ∈ cascadeDispBall T, ∀ δ' ∈ cascadeDispBall T,
        stepDispC T st x ξ ω' δ δ' * tilePhysH T st i (x + δ) * tilePhysH T st (x + δ') j =
        if h1 : x + δ ∈ cs.queried then if h2 : x + δ' ∈ cs.queried then
          B_Z ⟨x + δ, h1⟩ ⟨x + δ', h2⟩ *
            (tilePhysH T st i (x + δ) * tilePhysH T st (x + δ') j / ((Real.sqrt T.t : ℂ) * st.sqrtA (x + δ) * st.sqrtA (x + δ')))
        else 0 else 0 := fun δ _ δ' _ => by
      rw [hdisp_eq]; by_cases h1 : x + δ ∈ cs.queried
      · simp only [h1, ↓reduceDIte]; by_cases h2 : x + δ' ∈ cs.queried
        · simp only [h2, ↓reduceDIte]; dsimp only [C_phys]; ring
        · simp [h2]
      · simp [h1]
    rw [Finset.sum_congr rfl fun δ hδ => Finset.sum_congr rfl fun δ' hδ' => hrew δ hδ δ' hδ',
      hsum_bij (fun a b => tilePhysH T st i a * tilePhysH T st b j / ((Real.sqrt T.t : ℂ) * st.sqrtA a * st.sqrtA b))]
    exact Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun z' _ => by dsimp only [C_phys]; ring
  have hfillG_eq : ∀ i j, stepFillG T st x ξ ω' i j =
      -∑ z : {z // z ∈ cs.queried}, ∑ z' : {z // z ∈ cs.queried}, st.fullG i z.1 * B_Z z z' * st.fullG z'.1 j := fun i j => by
    unfold stepFillG; congr 1
    have hrew : ∀ δ ∈ cascadeDispBall T, ∀ δ' ∈ cascadeDispBall T,
        ((Real.sqrt T.t : ℂ) * st.sqrtA (x + δ) * st.sqrtA (x + δ') * stepDispC T st x ξ ω' δ δ') *
          st.fullG i (x + δ) * st.fullG (x + δ') j =
        if h1 : x + δ ∈ cs.queried then if h2 : x + δ' ∈ cs.queried then
          B_Z ⟨x + δ, h1⟩ ⟨x + δ', h2⟩ * (st.fullG i (x + δ) * st.fullG (x + δ') j) else 0 else 0 := fun δ _ δ' _ => by
      rw [hdisp_eq]; by_cases h1 : x + δ ∈ cs.queried
      · simp only [h1, ↓reduceDIte]; by_cases h2 : x + δ' ∈ cs.queried
        · simp only [h2, ↓reduceDIte]; dsimp only [C_phys]
          have hne1 := hsqA_ne _ h1; have hne2 := hsqA_ne _ h2; field_simp [hsqt_ne, hne1, hne2]
        · simp [h2]
      · simp [h1]
    rw [Finset.sum_congr rfl fun δ hδ => Finset.sum_congr rfl fun δ' hδ' => hrew δ hδ δ' hδ',
      hsum_bij (fun a b => st.fullG i a * st.fullG b j)]
    exact Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun z' _ => by ring
  let siteNew : Torus3D H.L → SiteData := fun i =>
    if i ∈ cs.queried then { (st.curSt.site i) with kind := .terminal, a := P.σ * Anderson3D.signVal (finSign i), clockIdx := H.m }
    else st.curSt.site i
  let preNext : TileExecState P H T :=
    { st with
      stepIdx := st.stepIdx + 1
      remSlots := st.remSlots.eraseIdx (omegaLehmer T ω' ⟨st.stepIdx, hk_st⟩).val
      curSt := { st.curSt with site := siteNew }
      portMass := fun i => if i ∈ cs.queried then 0 else st.portMass i
      editedSet := st.editedSet ∪ cs.queried
      cumDiagShift := fun i => st.cumDiagShift i + dZ i
      fullG := woodburyUpdateRes st.fullG cs.queried dZ
      marksSet := st.marksSet ∪ cs.marked
      spatialAlarm := checkSpatialAlarm T (st.marksSet ∪ cs.marked)
      readCoords := (if hx : x ∈ T.U_phys then insert (TileCoord.phys ⟨x, hx⟩ ⟨0, Nat.sub_pos_of_lt T.hs_lt⟩)
        (insert (TileCoord.slot ⟨st.stepIdx, hk_st⟩) st.readCoords) else insert (TileCoord.slot ⟨st.stepIdx, hk_st⟩) st.readCoords) ∪
        Finset.univ.filter fun c => (match c with | .slot _ => false | .phys z _ => decide (z.1 ∈ cs.queried)) = true }
  have hadv : st' = advanceTileRecords T A_pass st preNext
      (Finset.univ.filter fun p : PortIdx T => portSite T p ∈ cs.queried ∧ 0 < tilePortMass2 T st p)
      (fun i j => decide (T.Ralarm < 10 * ResetGeom.torusLinfDist H.L i x ∧ T.Ralarm < 10 * ResetGeom.torusLinfDist H.L j x)) := by
    dsimp only [st']; unfold stepTileExec
    simp only [hk_st, ↓reduceDIte, hnotstop, Bool.false_eq_true, ↓reduceIte, hrem_lt, hx_get, hterm, haux, hrev, and_self, cs, finSign, hab]; rfl
  have hact_eq : preNext.curSt.activeSet = st.curSt.activeSet \ cs.queried := hex.2.2.1
  have hH_surv : ∀ i ∈ st.curSt.activeSet \ cs.queried, ∀ j ∈ st.curSt.activeSet \ cs.queried,
      tilePhysH T preNext i j = tilePhysH T st i j + stepFillH T st x ξ ω' i j := fun i hi j hj => by
    have hhex : tilePhysH T preNext i j - tilePhysH T st i j =
        -∑ z : {z // z ∈ cs.queried}, ∑ z' : {z // z ∈ cs.queried}, C_phys z z' * tilePhysH T st i z.1 * tilePhysH T st z'.1 j :=
      hex.2.2.2.1 i hi j hj
    rw [hfillH_eq i j]; linear_combination hhex
  have hW_surv : ∀ i ∈ st.curSt.activeSet \ cs.queried, ∀ j ∈ st.curSt.activeSet \ cs.queried,
      tilePhysW T preNext i j - tilePhysW T st i j = stepFillH T st x ξ ω' i j / (Real.sqrt T.t : ℂ) := fun i hi j hj => by
    have h1 := hH_surv i hi j hj
    have hA1 : i ∈ st.curSt.activeSet := (Finset.mem_sdiff.mp hi).1
    have hA2 : j ∈ st.curSt.activeSet := (Finset.mem_sdiff.mp hj).1
    simp only [tilePhysH, hact_eq, hi, hj, hA1, hA2, and_self, ↓reduceIte] at h1
    rw [eq_div_iff hsqt_ne]; linear_combination h1
  have hU_surv : ∀ i ∈ st.curSt.activeSet \ cs.queried,
      tileDiagU T preNext i - tileDiagU T st i = stepFillU T st x ξ ω' i := fun i hi => by
    have hiA := (Finset.mem_sdiff.mp hi).1; have hiZ := (Finset.mem_sdiff.mp hi).2
    have hW := hW_surv i hi i hi
    have hsame : tileDiagU T preNext i - tileDiagU T st i = tilePhysW T preNext i i - tilePhysW T st i i := by
      have hAi := hpre.hsqA i hiA
      have hsite : preNext.curSt.site i = st.curSt.site i := by simp [preNext, siteNew, hiZ]
      have hpm : preNext.portMass i = st.portMass i := by simp [preNext, hiZ]
      have hsq : preNext.sqrtA i = st.sqrtA i := rfl
      simp only [tileDiagU, tilePhysW, TrialUpdates.physW, hsite, hpm, hsq]
      by_cases hc : (st.curSt.site i).kind = .coupled
      · simp only [tileSiteA, hc, ↓reduceIte] at hAi
        simp only [hc, ↓reduceIte, decide_true, and_self, Replay.U_coupled, ← hAi]; ring
      · simp only [tileSiteA, hc, ↓reduceIte] at hAi
        simp only [hc, ↓reduceIte, decide_false, Bool.false_eq_true, and_false, sub_zero, Replay.U_aux]
        rw [mul_right_comm (st.sqrtA i) (preNext.fullG i i), mul_right_comm (st.sqrtA i) (st.fullG i i), hAi]; ring
    rw [hsame, hW]; rfl
  have hG_eq : ∀ i j, preNext.fullG i j - st.fullG i j = stepFillG T st x ξ ω' i j := fun i j => by
    rw [hfillG_eq i j]
    change (st.fullG i j - ∑ a : {z // z ∈ cs.queried}, ∑ b : {z // z ∈ cs.queried},
      st.fullG i a.1 * B_Z a b * st.fullG b.1 j) - st.fullG i j = _
    ring
  rw [hadv, hZ_eq]
  refine ⟨hact_eq, hZ_sub, fun z hz => hbase.2.1 z hz, fun i j => ?_, fun i => ?_, fun i => ?_, fun i => ?_,
    hG_eq, fun i j => ?_, fun i j => ?_⟩
  · simp only [advanceTileRecords, hact_eq, add_sub_cancel_left]; split_ifs with hij
    · rw [hW_surv i hij.1 j hij.2]
    · rfl
  · simp only [advanceTileRecords, hact_eq, add_sub_cancel_left]; split_ifs with hi
    · exact hU_surv i hi
    · rfl
  · simp only [advanceTileRecords, hact_eq, add_sub_cancel_left]; split_ifs with hi
    · have hiZ : i ∉ cs.queried := (Finset.mem_sdiff.mp hi).2
      rw [rowFourthSumH_eq_erase, rowFourthSumH_eq_erase, ← Finset.sum_sub_distrib]
      have hpt : ∀ j ∈ Finset.univ.erase i,
          ‖tilePhysH T preNext i j‖ ^ 4 - ‖tilePhysH T st i j‖ ^ 4 =
            (‖tilePhysH T st i j + stepFillH T st x ξ ω' i j‖ ^ 4 - ‖tilePhysH T st i j‖ ^ 4) -
              if j ∈ cs.queried then ‖tilePhysH T st i j + stepFillH T st x ξ ω' i j‖ ^ 4 else 0 := fun j _ => by
        by_cases hjZ : j ∈ cs.queried
        · simp only [hjZ, ↓reduceIte, tilePhysH, hact_eq, Finset.mem_sdiff, not_true_eq_false, and_false, norm_zero, zero_pow (by norm_num : 4 ≠ 0)]; ring
        · simp only [hjZ, ↓reduceIte, sub_zero]
          by_cases hjA : j ∈ st.curSt.activeSet
          · rw [hH_surv i hi j (Finset.mem_sdiff.mpr ⟨hjA, hjZ⟩)]
          · have h0 : tilePhysH T preNext i j = 0 := by simp [tilePhysH, hact_eq, hjA]
            have h1 : tilePhysH T st i j = 0 := by simp [tilePhysH, hjA]
            have h2 : stepFillH T st x ξ ω' i j = 0 := by
              rw [hfillH_eq i j]; exact neg_eq_zero.mpr (Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [tilePhysH, hjA])
            simp [h0, h1, h2]
      rw [Finset.sum_congr rfl hpt, Finset.sum_sub_distrib]
      congr 1; rw [← Finset.sum_filter]
      exact Finset.sum_congr (by ext j; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true]; exact ⟨fun h => h.2, fun h => ⟨fun hji => hiZ (hji ▸ h), h⟩⟩) fun _ _ => rfl
    · rfl
  · simp only [advanceTileRecords, hact_eq, add_sub_cancel_left]; split_ifs with hi
    · have hiZ : i ∉ cs.queried := (Finset.mem_sdiff.mp hi).2
      rw [weightedDefectS_eq_erase, weightedDefectS_eq_erase, ← Finset.sum_sub_distrib]
      have hpt : ∀ j ∈ Finset.univ.erase i,
          ‖tilePhysH T preNext i j * tileDiagU T preNext j‖ ^ 2 - ‖tilePhysH T st i j * tileDiagU T st j‖ ^ 2 =
            (‖(tilePhysH T st i j + stepFillH T st x ξ ω' i j) * (tileDiagU T st j + stepFillU T st x ξ ω' j)‖ ^ 2 -
              ‖tilePhysH T st i j * tileDiagU T st j‖ ^ 2) -
            if j ∈ cs.queried then ‖(tilePhysH T st i j + stepFillH T st x ξ ω' i j) * (tileDiagU T st j + stepFillU T st x ξ ω' j)‖ ^ 2 else 0 := fun j _ => by
        by_cases hjZ : j ∈ cs.queried
        · simp only [hjZ, ↓reduceIte, tilePhysH, hact_eq, Finset.mem_sdiff, not_true_eq_false, and_false, zero_mul, norm_zero, zero_pow two_ne_zero]; ring
        · simp only [hjZ, ↓reduceIte, sub_zero]
          by_cases hjA : j ∈ st.curSt.activeSet
          · rw [hH_surv i hi j (Finset.mem_sdiff.mpr ⟨hjA, hjZ⟩),
              show tileDiagU T preNext j = tileDiagU T st j + stepFillU T st x ξ ω' j by linear_combination hU_surv j (Finset.mem_sdiff.mpr ⟨hjA, hjZ⟩)]
          · have h0 : tilePhysH T preNext i j = 0 := by simp [tilePhysH, hact_eq, hjA]
            have h1 : tilePhysH T st i j = 0 := by simp [tilePhysH, hjA]
            have h2 : stepFillH T st x ξ ω' i j = 0 := by
              rw [hfillH_eq i j]; exact neg_eq_zero.mpr (Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [tilePhysH, hjA])
            simp [h0, h1, h2]
      rw [Finset.sum_congr rfl hpt, Finset.sum_sub_distrib]
      congr 1; rw [← Finset.sum_filter]
      exact Finset.sum_congr (by ext j; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true]; exact ⟨fun h => h.2, fun h => ⟨fun hji => hiZ (hji ▸ h), h⟩⟩) fun _ _ => rfl
    · rfl
  · simp only [advanceTileRecords, add_sub_cancel_left, hfar_eq]; split_ifs <;> simp [hG_eq i j]
  · simp only [advanceTileRecords, add_sub_cancel_left, hfar_eq]; split_ifs <;> simp [hG_eq i j]

/-- **Exact Unified One-Step Decomposition of `stepTileExec`** across all 4 branches (terminal,
auxiliary, coupled non-cascade, and late-reversal cascade), discharging all 7 scalar & passive
increment formulas in terms of `stepFillH`, `stepFillU`, `stepFillG`, `stepZdel`, and `stepIsFar`. -/
theorem stepTileExec_step_decomp {A_pass C_pre : ℝ} {T : TileConfig P H s l}
    (st0 : GlobalStageState H.L) (initSign : Torus3D H.L → Bool)
    {k : ℕ} (hk : k < T.numSlots) (ω : TileOmega P H T)
    (hnotstop : (runTilePrefix T st0 initSign A_pass k ω).stopped = false)
    (hpre : TilePrestateCond P H T A_pass C_pre (runTilePrefix T st0 initSign A_pass k ω))
    (hsm : TileStepSmallParams P H T C_pre)
    (idx : Fin (T.numSlots - k)) (ξ : Bool)
    (u : (c : {c // c ∈ stepRestCoords T st0 initSign A_pass k hk ω}) → TileVal H.L T.numSlots T.U_phys (H.m - s) c.1) :
    let st := runTilePrefix T st0 initSign A_pass k ω
    let ω' := stepOverride T st0 initSign A_pass k hk ω idx ξ u
    let st' := runTilePrefix T st0 initSign A_pass (k + 1) ω'
    let hlen := (runTilePrefix_remSlots_invariants T st0 initSign A_pass k ω).1 hnotstop hk.le
    let x := st.remSlots[idx.val]'(by rw [hlen]; exact idx.isLt)
    let Z := stepZdel T st x ω'
    st'.curSt.activeSet = st.curSt.activeSet \ Z ∧
    Z ⊆ st.curSt.activeSet ∧
    (∀ z ∈ Z, ResetGeom.torusLinfDist H.L x z ≤ (T.B_cap + 1) * T.R0) ∧
    (∀ i j, st'.recW i j - st.recW i j =
      if i ∈ st'.curSt.activeSet ∧ j ∈ st'.curSt.activeSet then
        torusSpatialWeight H.L i j * (stepFillH T st x ξ ω' i j / (Real.sqrt T.t : ℂ)) else 0) ∧
    (∀ i, st'.recU i - st.recU i = if i ∈ st'.curSt.activeSet then stepFillU T st x ξ ω' i else 0) ∧
    (∀ i, st'.recH i - st.recH i = if i ∈ st'.curSt.activeSet then
      (∑ j ∈ Finset.univ.erase i, (‖tilePhysH T st i j + stepFillH T st x ξ ω' i j‖ ^ 4 - ‖tilePhysH T st i j‖ ^ 4)) -
        ∑ j ∈ Z, ‖tilePhysH T st i j + stepFillH T st x ξ ω' i j‖ ^ 4 else 0) ∧
    (∀ i, st'.recS i - st.recS i = if i ∈ st'.curSt.activeSet then
      (∑ j ∈ Finset.univ.erase i, (‖(tilePhysH T st i j + stepFillH T st x ξ ω' i j) *
          (tileDiagU T st j + stepFillU T st x ξ ω' j)‖ ^ 2 - ‖tilePhysH T st i j * tileDiagU T st j‖ ^ 2)) -
        ∑ j ∈ Z, ‖(tilePhysH T st i j + stepFillH T st x ξ ω' i j) * (tileDiagU T st j + stepFillU T st x ξ ω' j)‖ ^ 2 else 0) ∧
    (∀ i j, st'.fullG i j - st.fullG i j = stepFillG T st x ξ ω' i j) ∧
    (∀ i j, st'.recPassUnwFar i j - st.recPassUnwFar i j = if stepIsFar T st x ω' i j then stepFillG T st x ξ ω' i j else 0) ∧
    (∀ i j, st'.recPassWtdFar i j - st.recPassWtdFar i j =
      if stepIsFar T st x ω' i j ∧ (i ∈ st.curSt.activeSet ∨ j ∈ st.curSt.activeSet) then
        torusSpatialWeight H.L i j * stepFillG T st x ξ ω' i j else 0) := by
  intro st ω' st' hlen x Z
  have hst_stop : st.stopped = false := hnotstop
  have hpre_st : TilePrestateCond P H T A_pass C_pre st := hpre
  have hC0 : 0 < C_pre := lt_of_lt_of_le zero_lt_one hpre_st.hC_ge1
  have hCr : 0 < P.C_r := lt_of_lt_of_le P.hcr_pos P.hcr_le
  have hcA := P.hcA_pos; have hlam_nn : 0 ≤ H.lam := Real.sqrt_nonneg _
  have ht0 := T.t_pos; have hsqt_ne : (Real.sqrt T.t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr ht0).ne'
  have hov := runTilePrefix_stepOverride_eq T st0 initSign A_pass hk ω idx ξ u
  have hstep_idx : st.stepIdx = k := runTilePrefix_stepIdx T st0 initSign A_pass k ω
  have hnd : st.remSlots.Nodup := (runTilePrefix_remSlots_invariants T st0 initSign A_pass k ω).2
  have hx_rem : x ∈ st.remSlots := List.getElem_mem _
  have hst'_eq : st' = stepTileExec T A_pass ω' st := hov.2.2.2
  have hk_st : st.stepIdx < T.numSlots := by omega
  have hleh_val : (omegaLehmer T ω' ⟨st.stepIdx, hk_st⟩).val = idx.val := by
    have : (⟨st.stepIdx, hk_st⟩ : Fin T.numSlots) = ⟨k, hk⟩ := Fin.ext hstep_idx
    rw [this, hov.2.1]
  have haux_val : omegaAuxBit T ω' ⟨st.stepIdx, hk_st⟩ = ξ := by
    have : (⟨st.stepIdx, hk_st⟩ : Fin T.numSlots) = ⟨k, hk⟩ := Fin.ext hstep_idx
    rw [this, hov.2.2.1]
  have hrem_lt : (omegaLehmer T ω' ⟨st.stepIdx, hk_st⟩).val < st.remSlots.length := by rw [hleh_val, hlen]; exact idx.isLt
  have hx_get : st.remSlots[(omegaLehmer T ω' ⟨st.stepIdx, hk_st⟩).val]'hrem_lt = x := by simp only [x, hleh_val]
  have hsingle_fill : ∀ (γ : ℂ), (∀ δ δ', stepDispC T st x ξ ω' δ δ' = if δ = 0 ∧ δ' = 0 then γ / (Real.sqrt T.t : ℂ) else 0) →
      (∀ i j, stepFillH T st x ξ ω' i j = -(γ / (Real.sqrt T.t : ℂ)) * tilePhysH T st i x * tilePhysH T st x j) ∧
      (∀ i j, i ∈ st.curSt.activeSet → j ∈ st.curSt.activeSet → x ∈ st.curSt.activeSet →
        stepFillH T st x ξ ω' i j / (Real.sqrt T.t : ℂ) = -γ * (tilePhysW T st i x * tilePhysW T st x j)) ∧
      (∀ i, i ∈ st.curSt.activeSet → x ∈ st.curSt.activeSet →
        stepFillU T st x ξ ω' i = -γ * (tilePhysW T st i x) ^ 2) ∧
      (∀ i j, stepFillG T st x ξ ω' i j = -(st.sqrtA x * st.sqrtA x * γ) * (st.fullG i x * st.fullG x j)) := by
    intro γ hC
    have h0 := zero_mem_cascadeDispBall T
    have hH : ∀ i j, stepFillH T st x ξ ω' i j = -(γ / (Real.sqrt T.t : ℂ)) * tilePhysH T st i x * tilePhysH T st x j := fun i j => by
      unfold stepFillH; rw [Finset.sum_eq_single (0 : Torus3D H.L)]
      · rw [Finset.sum_eq_single (0 : Torus3D H.L)]
        · simp [hC]
        · intro δ' _ hne; simp [hC, hne]
        · intro h; exact absurd h0 h
      · intro δ _ hne; exact Finset.sum_eq_zero fun δ' _ => by simp [hC, hne]
      · intro h; exact absurd h0 h
    have hW : ∀ i j, i ∈ st.curSt.activeSet → j ∈ st.curSt.activeSet → x ∈ st.curSt.activeSet →
        stepFillH T st x ξ ω' i j / (Real.sqrt T.t : ℂ) = -γ * (tilePhysW T st i x * tilePhysW T st x j) := fun i j hi hj hxA => by
      rw [hH i j]; simp only [tilePhysH, hi, hj, hxA, and_self, ↓reduceIte]; field_simp [hsqt_ne]
    have hU : ∀ i, i ∈ st.curSt.activeSet → x ∈ st.curSt.activeSet →
        stepFillU T st x ξ ω' i = -γ * (tilePhysW T st i x) ^ 2 := fun i hi hxA => by
      unfold stepFillU; rw [hW i i hi hi hxA]
      have hsym : tilePhysW T st x i = tilePhysW T st i x := by
        have h1 := (tilePrestate_physH_analytic_bounds hpre).1
        have h2 : tilePhysH T st x i = tilePhysH T st i x := congrFun (congrFun h1 i) x
        simp only [tilePhysH, hi, hxA, and_self, ↓reduceIte] at h2
        exact mul_left_cancel₀ hsqt_ne h2
      rw [hsym, sq]
    have hG : ∀ i j, stepFillG T st x ξ ω' i j = -(st.sqrtA x * st.sqrtA x * γ) * (st.fullG i x * st.fullG x j) := fun i j => by
      unfold stepFillG; rw [Finset.sum_eq_single (0 : Torus3D H.L)]
      · rw [Finset.sum_eq_single (0 : Torus3D H.L)]
        · simp only [hC, and_self, ↓reduceIte, add_zero]; field_simp [hsqt_ne]
        · intro δ' _ hne; simp [hC, hne]
        · intro h; exact absurd h0 h
      · intro δ _ hne; exact Finset.sum_eq_zero fun δ' _ => by simp [hC, hne]
      · intro h; exact absurd h0 h
    exact ⟨hH, hW, hU, hG⟩
  have hclose_single : ∀ (preNext : TileExecState P H T) (V_del : Finset (PortIdx T)),
      st' = advanceTileRecords T A_pass st preNext V_del (fun _ _ => true) →
      Z = ∅ → (∀ i j, stepIsFar T st x ω' i j = true) →
      preNext.curSt.activeSet = st.curSt.activeSet →
      (∀ i j, i ∈ st.curSt.activeSet → j ∈ st.curSt.activeSet →
        tilePhysW T preNext i j - tilePhysW T st i j = stepFillH T st x ξ ω' i j / (Real.sqrt T.t : ℂ)) →
      (∀ i j, tilePhysH T preNext i j = tilePhysH T st i j + stepFillH T st x ξ ω' i j) →
      (∀ i ∈ st.curSt.activeSet, tileDiagU T preNext i = tileDiagU T st i + stepFillU T st x ξ ω' i) →
      (∀ i j, preNext.fullG i j - st.fullG i j = stepFillG T st x ξ ω' i j) →
      (st'.curSt.activeSet = st.curSt.activeSet \ Z ∧ Z ⊆ st.curSt.activeSet ∧
      (∀ z ∈ Z, ResetGeom.torusLinfDist H.L x z ≤ (T.B_cap + 1) * T.R0) ∧
      (∀ i j, st'.recW i j - st.recW i j = if i ∈ st'.curSt.activeSet ∧ j ∈ st'.curSt.activeSet then
        torusSpatialWeight H.L i j * (stepFillH T st x ξ ω' i j / (Real.sqrt T.t : ℂ)) else 0) ∧
      (∀ i, st'.recU i - st.recU i = if i ∈ st'.curSt.activeSet then stepFillU T st x ξ ω' i else 0) ∧
      (∀ i, st'.recH i - st.recH i = if i ∈ st'.curSt.activeSet then
        (∑ j ∈ Finset.univ.erase i, (‖tilePhysH T st i j + stepFillH T st x ξ ω' i j‖ ^ 4 - ‖tilePhysH T st i j‖ ^ 4)) -
          ∑ j ∈ Z, ‖tilePhysH T st i j + stepFillH T st x ξ ω' i j‖ ^ 4 else 0) ∧
      (∀ i, st'.recS i - st.recS i = if i ∈ st'.curSt.activeSet then
        (∑ j ∈ Finset.univ.erase i, (‖(tilePhysH T st i j + stepFillH T st x ξ ω' i j) *
            (tileDiagU T st j + stepFillU T st x ξ ω' j)‖ ^ 2 - ‖tilePhysH T st i j * tileDiagU T st j‖ ^ 2)) -
          ∑ j ∈ Z, ‖(tilePhysH T st i j + stepFillH T st x ξ ω' i j) * (tileDiagU T st j + stepFillU T st x ξ ω' j)‖ ^ 2 else 0) ∧
      (∀ i j, st'.fullG i j - st.fullG i j = stepFillG T st x ξ ω' i j) ∧
      (∀ i j, st'.recPassUnwFar i j - st.recPassUnwFar i j = if stepIsFar T st x ω' i j then stepFillG T st x ξ ω' i j else 0) ∧
      (∀ i j, st'.recPassWtdFar i j - st.recPassWtdFar i j =
        if stepIsFar T st x ω' i j ∧ (i ∈ st.curSt.activeSet ∨ j ∈ st.curSt.activeSet) then
          torusSpatialWeight H.L i j * stepFillG T st x ξ ω' i j else 0)) := by
    intro preNext V_del hadv hZ0 hfar_t hact hW hH hU hG
    rw [hadv, hZ0]
    have hact' : (advanceTileRecords T A_pass st preNext V_del fun _ _ => true).curSt.activeSet = st.curSt.activeSet := hact
    refine ⟨by rw [hact', Finset.sdiff_empty], Finset.empty_subset _, fun _ h => absurd h (Finset.notMem_empty _),
      fun i j => ?_, fun i => ?_, fun i => ?_, fun i => ?_, fun i j => hG i j, fun i j => ?_, fun i j => ?_⟩
    · simp only [advanceTileRecords, hact, add_sub_cancel_left]; split_ifs with hij
      · rw [hW i j hij.1 hij.2]
      · rfl
    · simp only [advanceTileRecords, hact, add_sub_cancel_left]; split_ifs with hi
      · rw [hU i hi]; ring
      · rfl
    · simp only [advanceTileRecords, hact, add_sub_cancel_left, Finset.sum_empty, sub_zero]
      split_ifs with hi
      · rw [rowFourthSumH_eq_erase, rowFourthSumH_eq_erase, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun j _ => by rw [hH i j]
      · rfl
    · simp only [advanceTileRecords, hact, add_sub_cancel_left, Finset.sum_empty, sub_zero]
      split_ifs with hi
      · rw [weightedDefectS_eq_erase, weightedDefectS_eq_erase, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases hj : j ∈ st.curSt.activeSet
        · rw [hH i j, hU j hj]
        · have h0 : tilePhysH T preNext i j = 0 := by simp [tilePhysH, hact, hj]
          have h1 : tilePhysH T st i j = 0 := by simp [tilePhysH, hj]
          have h2 : stepFillH T st x ξ ω' i j = 0 := by have := hH i j; rw [h0, h1] at this; linear_combination -this
          simp [h0, h1, h2]
      · rfl
    · simp only [advanceTileRecords, add_sub_cancel_left, hfar_t, ↓reduceIte]; exact hG i j
    · simp only [advanceTileRecords, add_sub_cancel_left, hfar_t, true_and]; split_ifs <;> simp [hG i j]
  by_cases hterm : (st.curSt.site x).kind = .terminal
  · have hZ0 : Z = ∅ := by simp [Z, stepZdel, hterm]
    have hst_t : st' =
        { st with
          stepIdx := st.stepIdx + 1
          remSlots := st.remSlots.eraseIdx (omegaLehmer T ω' ⟨st.stepIdx, hk_st⟩).val
          readCoords := insert (TileCoord.slot ⟨st.stepIdx, hk_st⟩) st.readCoords } := by
      rw [hst'_eq]; unfold stepTileExec
      simp only [hk_st, ↓reduceDIte, hst_stop, Bool.false_eq_true, ↓reduceIte, hrem_lt, hx_get, hterm]
    have hC0' : ∀ δ δ', stepDispC T st x ξ ω' δ δ' = 0 := fun _ _ => by simp [stepDispC, hterm]
    have hH0 : ∀ i j, stepFillH T st x ξ ω' i j = 0 := fun _ _ => by simp [stepFillH, hC0']
    have hU0 : ∀ i, stepFillU T st x ξ ω' i = 0 := fun _ => by simp [stepFillU, hH0]
    have hG0 : ∀ i j, stepFillG T st x ξ ω' i j = 0 := fun _ _ => by simp [stepFillG, hC0']
    rw [hst_t, hZ0]; simp [hH0, hU0, hG0]
  · have hx_act : x ∈ st.curSt.activeSet := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hterm⟩
    by_cases haux : (st.curSt.site x).kind = .auxiliary ∨ T.allAux = true
    · have haux_k : (st.curSt.site x).kind = .auxiliary := haux.elim id (fun h => hpre_st.hallAux_kind h x hx_rem hx_act)
      have hZ0 : Z = ∅ := by simp [Z, stepZdel, haux]
      have hfar_t : ∀ i j, stepIsFar T st x ω' i j = true := fun _ _ => by simp [stepIsFar, haux]
      have hell_pos : 0 < (st.curSt.site x).ℓ := lt_of_lt_of_le P.hcA_pos (hpre_st.hell_bounds x hx_act haux_k).1
      have hden : 1 + (((Anderson3D.signVal ξ * Real.sqrt (P.w * T.t) : ℝ) : ℂ) +
          ((P.w * T.t : ℝ) : ℂ) * (st.curSt.site x).rExact / ((st.curSt.site x).ℓ : ℂ)) * tilePhysW T st x x ≠ 0 := by
        set v : ℂ := ((Anderson3D.signVal ξ * Real.sqrt (P.w * T.t) : ℝ) : ℂ) + ((P.w * T.t : ℝ) : ℂ) * (st.curSt.site x).rExact / ((st.curSt.site x).ℓ : ℂ)
        have hWxx : ‖tilePhysW T st x x‖ ≤ C_pre := by
          have := hpre_st.hW_decay x hx_act x hx_act; rwa [torusSpatialWeight_self, one_mul] at this
        have hv : ‖v‖ ≤ (1 + P.C_r / P.c_A) * Real.sqrt T.t := by
          have hwt : P.w * T.t ≤ Real.sqrt T.t := by
            have h1 : Real.sqrt T.t ≤ 1 := (Real.sqrt_le_sqrt T.t_le_one).trans_eq Real.sqrt_one
            nlinarith [P.hw_lt_quarter, Real.mul_self_sqrt ht0.le, Real.sqrt_nonneg T.t]
          have h1 : ‖((Anderson3D.signVal ξ * Real.sqrt (P.w * T.t) : ℝ) : ℂ)‖ ≤ Real.sqrt T.t := by
            rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
            have : |Anderson3D.signVal ξ| = 1 := by cases ξ <;> simp [Anderson3D.signVal]
            rw [this, one_mul]; exact Real.sqrt_le_sqrt (by nlinarith [P.hw_lt_quarter])
          have h2 : ‖((P.w * T.t : ℝ) : ℂ) * (st.curSt.site x).rExact / ((st.curSt.site x).ℓ : ℂ)‖ ≤ (P.C_r / P.c_A) * Real.sqrt T.t := by
            rw [norm_div, norm_mul, Complex.norm_of_nonneg (mul_nonneg P.hw_pos.le ht0.le), Complex.norm_of_nonneg hell_pos.le]
            calc P.w * T.t * ‖(st.curSt.site x).rExact‖ / (st.curSt.site x).ℓ
                ≤ Real.sqrt T.t * P.C_r / P.c_A := div_le_div₀ (by positivity)
                  (mul_le_mul hwt (hpre_st.hr_bounds x hx_act).2 (norm_nonneg _) (Real.sqrt_nonneg _)) P.hcA_pos (hpre_st.hell_bounds x hx_act haux_k).1
              _ = _ := by ring
          exact (norm_add_le _ _).trans (by linarith)
        have hpr : ‖v * tilePhysW T st x x‖ ≤ 1 / 2 := by
          rw [norm_mul]; exact (mul_le_mul hv hWxx (norm_nonneg _) (by positivity)).trans (by linarith [hsm.ht_aux])
        have htri := norm_add_le (1 + v * tilePhysW T st x x) (-(v * tilePhysW T st x x))
        rw [add_neg_cancel_right, norm_one, norm_neg] at htri; exact norm_pos_iff.mp (by linarith)
      have hex := tile_aux_step_exact T st x hx_rem hnd hx_act haux_k (hpre_st.hpm_rem x hx_rem hx_act) hell_pos hpre_st.hHG hpre_st.hGsym hpre_st.hsqA ξ hden
      set upd := auxSlotUpdate P T.t (st.curSt.site x) ξ (st.fullG x x)
      set γ := upd.2.2
      have hC_eq : ∀ δ δ', stepDispC T st x ξ ω' δ δ' = if δ = 0 ∧ δ' = 0 then γ / (Real.sqrt T.t : ℂ) else 0 := fun δ δ' => by
        unfold stepDispC slotGamma; simp [hterm, haux, γ, upd]
      have hsf := hsingle_fill γ hC_eq
      let preNext : TileExecState P H T :=
        { st with
          stepIdx := st.stepIdx + 1
          remSlots := st.remSlots.eraseIdx (omegaLehmer T ω' ⟨st.stepIdx, hk_st⟩).val
          curSt := { st.curSt with site := fun i => if i = x then upd.1 else st.curSt.site i }
          portMass := fun i => if i = x then P.q else st.portMass i
          editedSet := insert x st.editedSet
          cumDiagShift := fun i => st.cumDiagShift i + (if i = x then upd.2.1 else 0)
          fullG := woodburyUpdateRes st.fullG {x} (fun z => if z = x then upd.2.1 else 0)
          readCoords := insert (TileCoord.slot ⟨st.stepIdx, hk_st⟩) st.readCoords }
      have hadv : st' = advanceTileRecords T A_pass st preNext
          (Finset.univ.filter fun p : PortIdx T => portSite T p = x ∧ portIsBit T p = true) (fun _ _ => true) := by
        rw [hst'_eq]; unfold stepTileExec
        simp only [hk_st, ↓reduceDIte, hst_stop, Bool.false_eq_true, ↓reduceIte, hrem_lt, hx_get, hterm, haux, haux_val]; rfl
      have hact_eq : preNext.curSt.activeSet = st.curSt.activeSet := by
        ext i; simp only [GlobalStageState.activeSet, Finset.mem_filter, Finset.mem_univ, true_and, preNext]
        by_cases hi : i = x
        · subst hi; simp [upd, auxSlotUpdate, haux_k]
        · simp [hi]
      have hW_eq : ∀ i j, tilePhysW T preNext i j = tilePhysW T st i j - γ * (tilePhysW T st i x * tilePhysW T st x j) := hex.2.2.1
      have hU_eq : ∀ i ∈ st.curSt.activeSet, tileDiagU T preNext i = tileDiagU T st i + stepFillU T st x ξ ω' i := fun i hi => by
        have h1 : tileDiagU T preNext i - tileDiagU T st i = -γ * tilePhysW T st i x ^ 2 := hex.2.2.2.1 i (hact_eq.symm ▸ hi)
        rw [hsf.2.2.1 i hi hx_act]; linear_combination h1
      have hH_eq : ∀ i j, tilePhysH T preNext i j = tilePhysH T st i j + stepFillH T st x ξ ω' i j := fun i j => by
        by_cases hij : i ∈ st.curSt.activeSet ∧ j ∈ st.curSt.activeSet
        · simp only [tilePhysH, hact_eq, hij, and_self, ↓reduceIte, hW_eq]
          have := hsf.2.1 i j hij.1 hij.2 hx_act; rw [div_eq_iff hsqt_ne] at this; linear_combination -this
        · have h0 : tilePhysH T preNext i j = 0 := by simp [tilePhysH, hact_eq, hij]
          have h1 : tilePhysH T st i j = 0 := by simp [tilePhysH, hij]
          have h2 : stepFillH T st x ξ ω' i j = 0 := by
            rw [hsf.1 i j]; rcases not_and_or.mp hij with h | h <;> simp [tilePhysH, h]
          simp [h0, h1, h2]
      have hG_eq : ∀ i j, preNext.fullG i j - st.fullG i j = stepFillG T st x ξ ω' i j := fun i j => by
        have hAx : st.sqrtA x * st.sqrtA x = ((st.curSt.site x).ℓ : ℂ) := by
          simpa [tileSiteA, show (st.curSt.site x).kind ≠ .coupled by rw [haux_k]; decide] using hpre_st.hsqA x hx_act
        have hWxx : tilePhysW T st x x = ((st.curSt.site x).ℓ : ℂ) * st.fullG x x := by
          unfold tilePhysW TrialUpdates.physW
          simp only [show (st.curSt.site x).kind ≠ .coupled by rw [haux_k]; decide, decide_false, Bool.false_eq_true, and_false, ↓reduceIte, sub_zero]
          rw [mul_right_comm, hAx]
        have hden_xi : 1 + upd.2.1 * st.fullG x x ≠ 0 := by
          have : 1 + upd.2.1 * st.fullG x x = 1 + (((Anderson3D.signVal ξ * Real.sqrt (P.w * T.t) : ℝ) : ℂ) +
              ((P.w * T.t : ℝ) : ℂ) * (st.curSt.site x).rExact / ((st.curSt.site x).ℓ : ℂ)) * tilePhysW T st x x := by
            rw [hWxx]; dsimp only [upd, auxSlotUpdate]; ring
          rwa [this]
        have hrat : upd.2.1 / (1 + upd.2.1 * st.fullG x x) = st.sqrtA x * st.sqrtA x * γ := by
          rw [hAx]; dsimp only [γ, upd, auxSlotUpdate]; ring
        change woodburyUpdateRes st.fullG {x} (fun z => if z = x then upd.2.1 else 0) i j - st.fullG i j = _
        rw [woodburyUpdateRes_singleton st.fullG x upd.2.1 hden_xi, Matrix.of_apply, hrat, hsf.2.2.2 i j]; ring
      exact hclose_single preNext _ hadv hZ0 hfar_t hact_eq
        (fun i j hi hj => by rw [hW_eq, hsf.2.1 i j hi hj hx_act]; ring) hH_eq hU_eq hG_eq
    · have hx_coup : (st.curSt.site x).kind = .coupled := by
        cases hk : (st.curSt.site x).kind with
        | coupled => rfl | auxiliary => exact absurd (Or.inl hk) haux | terminal => exact absurd hk hterm
      by_cases hrev : T.isLate = true ∧ 1 ≤ s ∧ omegaNextFlip T ω' x = true
      · set finSign := omegaFinalSign T st.savedSign ω'
        set cs := bfsCascade T.B_cap T.R0 (st.curSt.activeSet \ st.curSt.pendingSet) st.savedSign finSign x
        cases hab : cs.aborted
        · rw [hst'_eq]
          exact stepTileExec_cascade_decomp hst_stop hpre_st hsm ω' hk_st hrem_lt ξ haux_val hx_get hx_rem hx_act hterm haux hx_coup hrev hab
        · have hZ0 : Z = ∅ := by simp [Z, stepZdel, hterm, haux, hrev, cs, finSign, hab]
          have hst_ab : st' =
              { st with
                stepIdx := st.stepIdx + 1
                remSlots := st.remSlots.eraseIdx (omegaLehmer T ω' ⟨st.stepIdx, hk_st⟩).val
                spatialAlarm := true
                stopped := true
                readCoords := (if hx : x ∈ T.U_phys then insert (TileCoord.phys ⟨x, hx⟩ ⟨0, Nat.sub_pos_of_lt T.hs_lt⟩)
                  (insert (TileCoord.slot ⟨st.stepIdx, hk_st⟩) st.readCoords) else insert (TileCoord.slot ⟨st.stepIdx, hk_st⟩) st.readCoords) ∪
                  Finset.univ.filter fun c => (match c with | .slot _ => false | .phys z _ => decide (z.1 ∈ cs.queried)) = true } := by
            rw [hst'_eq]; unfold stepTileExec
            simp only [hk_st, ↓reduceDIte, hst_stop, Bool.false_eq_true, ↓reduceIte, hrem_lt, hx_get, hterm, haux, hrev, and_self]
            change (if cs.aborted = true then _ else _) = _; rw [hab]; simp only [↓reduceIte]; rfl
          have hC0' : ∀ δ δ', stepDispC T st x ξ ω' δ δ' = 0 := fun _ _ => by simp [stepDispC, hterm, haux, hrev, cs, finSign, hab]
          have hH0 : ∀ i j, stepFillH T st x ξ ω' i j = 0 := fun _ _ => by simp [stepFillH, hC0']
          have hU0 : ∀ i, stepFillU T st x ξ ω' i = 0 := fun _ => by simp [stepFillU, hH0]
          have hG0 : ∀ i j, stepFillG T st x ξ ω' i j = 0 := fun _ _ => by simp [stepFillG, hC0']
          rw [hst_ab, hZ0]; simp [hH0, hU0, hG0]
      · have hZ0 : Z = ∅ := by simp [Z, stepZdel, hterm, haux, hrev]
        have hfar_t : ∀ i j, stepIsFar T st x ω' i j = true := fun _ _ => by simp [stepIsFar, hterm, haux, hrev]
        set f_next := omegaNextFlip T ω' x
        set upd := coupledSlotUpdate P H s (st.curSt.site x) (st.savedSign x) f_next
        set Δ := upd.2.2.1; set γ : ℂ := (Δ : ℂ) / (1 + (Δ : ℂ) * tileDiagU T st x)
        have hclk : (st.curSt.site x).clockIdx = s := hpre_st.hclock_rem x hx_rem hx_coup
        have ha_eq : (st.curSt.site x).a = Replay.reportVal P.σ P.q H.m s (Anderson3D.signVal (st.savedSign x)) := by
          have := (hpre_st.hcoup_cons x hx_act hx_coup).2; rwa [hclk] at this
        have hΔ_bd : |Δ| ≤ 2 * H.lam := by
          have hΔeq : Δ = Replay.reportVal P.σ P.q H.m (s + 1) (if f_next then -Anderson3D.signVal (st.savedSign x) else Anderson3D.signVal (st.savedSign x)) -
              Replay.reportVal P.σ P.q H.m s (Anderson3D.signVal (st.savedSign x)) := by
            dsimp only [Δ, upd, coupledSlotUpdate]; rw [signVal_xor_eq, ha_eq]; rfl
          rw [hΔeq]; exact (coupled_delta_bounds T (st.savedSign x) f_next hsm.ht_small).1
        have h1_ne : 1 - (Δ : ℂ) * (st.curSt.site x).rExact ≠ 0 := by
          have hpr : ‖(Δ : ℂ) * (st.curSt.site x).rExact‖ ≤ 1 / 2 := by
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
            exact (mul_le_mul hΔ_bd (hpre_st.hr_bounds x hx_act).2 (norm_nonneg _) (by positivity)).trans (by linarith [hsm.hlam_r])
          have htri := norm_add_le (1 - (Δ : ℂ) * (st.curSt.site x).rExact) ((Δ : ℂ) * (st.curSt.site x).rExact)
          rw [sub_add_cancel, norm_one] at htri; exact norm_pos_iff.mp (by linarith)
        have hU_ne : 1 + (Δ : ℂ) * tileDiagU T st x ≠ 0 := by
          have h2 : |Δ| ≤ 2 := hΔ_bd.trans (by linarith [lam_le_one H])
          have hpr : ‖(Δ : ℂ) * tileDiagU T st x‖ ≤ 1 / 2 := by
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
            exact (mul_le_mul h2 (hpre_st.hU_cap x hx_act) (norm_nonneg _) (by norm_num)).trans (by linarith [hsm.ht_U])
          have htri := norm_add_le (1 + (Δ : ℂ) * tileDiagU T st x) (-((Δ : ℂ) * tileDiagU T st x))
          rw [add_neg_cancel_right, norm_one, norm_neg] at htri; exact norm_pos_iff.mp (by linarith)
        have hpm_x := hpre_st.hpm_rem x hx_rem hx_act
        have hcons : (st.curSt.site x).a ^ 2 + T.t = Replay.lambdaSq P.σ P.q H.m := by
          have := (hpre_st.hcoup_cons x hx_act hx_coup).1; rwa [hpm_x, one_mul] at this
        have hex := tile_coupled_step_exact T st x hx_rem hnd hx_act hx_coup hpm_x hcons hpre_st.hHG hpre_st.hGsym hpre_st.hsqA f_next h1_ne hU_ne
        have hC_eq : ∀ δ δ', stepDispC T st x ξ ω' δ δ' = if δ = 0 ∧ δ' = 0 then γ / (Real.sqrt T.t : ℂ) else 0 := fun δ δ' => by
          unfold stepDispC slotGamma; simp [hterm, haux, hrev, γ, Δ, upd, f_next]
        have hsf := hsingle_fill γ hC_eq
        let preNext : TileExecState P H T :=
          { st with
            stepIdx := st.stepIdx + 1
            remSlots := st.remSlots.eraseIdx (omegaLehmer T ω' ⟨st.stepIdx, hk_st⟩).val
            curSt := { st.curSt with site := fun i => if i = x then upd.1 else st.curSt.site i }
            portMass := fun i => if i = x then P.q else st.portMass i
            sqrtA := fun i => if i = x then st.sqrtA x / (1 - (Δ : ℂ) * (st.curSt.site x).rExact) else st.sqrtA i
            savedSign := fun i => if i = x then upd.2.2.2 else st.savedSign i
            editedSet := insert x st.editedSet
            cumDiagShift := fun i => st.cumDiagShift i + (if i = x then upd.2.1 else 0)
            fullG := woodburyUpdateRes st.fullG {x} (fun z => if z = x then upd.2.1 else 0)
            readCoords := if hx : x ∈ T.U_phys then insert (TileCoord.phys ⟨x, hx⟩ ⟨0, Nat.sub_pos_of_lt T.hs_lt⟩)
              (insert (TileCoord.slot ⟨st.stepIdx, hk_st⟩) st.readCoords) else insert (TileCoord.slot ⟨st.stepIdx, hk_st⟩) st.readCoords }
        have hadv : st' = advanceTileRecords T A_pass st preNext
            (Finset.univ.filter fun p : PortIdx T => portSite T p = x ∧ portIsBit T p = true) (fun _ _ => true) := by
          rw [hst'_eq]; unfold stepTileExec
          simp only [hk_st, ↓reduceDIte, hst_stop, Bool.false_eq_true, ↓reduceIte, hrem_lt, hx_get, hterm, haux]
          rw [ite_eq_right hrev]; rfl
        have hact_eq : preNext.curSt.activeSet = st.curSt.activeSet := by
          ext i; simp only [GlobalStageState.activeSet, Finset.mem_filter, Finset.mem_univ, true_and, preNext]
          by_cases hi : i = x
          · subst hi; simp [upd, coupledSlotUpdate, hx_coup]
          · simp [hi]
        have hW_eq : ∀ i j, tilePhysW T preNext i j = tilePhysW T st i j - γ * (tilePhysW T st i x * tilePhysW T st x j) := hex.2.2.1
        have hU_eq : ∀ i ∈ st.curSt.activeSet, tileDiagU T preNext i = tileDiagU T st i + stepFillU T st x ξ ω' i := fun i hi => by
          have h1 : tileDiagU T preNext i - tileDiagU T st i = -γ * tilePhysW T st i x ^ 2 := hex.2.2.2.1 i (hact_eq.symm ▸ hi)
          rw [hsf.2.2.1 i hi hx_act]; linear_combination h1
        have hH_eq : ∀ i j, tilePhysH T preNext i j = tilePhysH T st i j + stepFillH T st x ξ ω' i j := fun i j => by
          by_cases hij : i ∈ st.curSt.activeSet ∧ j ∈ st.curSt.activeSet
          · simp only [tilePhysH, hact_eq, hij, and_self, ↓reduceIte, hW_eq]
            have := hsf.2.1 i j hij.1 hij.2 hx_act; rw [div_eq_iff hsqt_ne] at this; linear_combination -this
          · have h0 : tilePhysH T preNext i j = 0 := by simp [tilePhysH, hact_eq, hij]
            have h1 : tilePhysH T st i j = 0 := by simp [tilePhysH, hij]
            have h2 : stepFillH T st x ξ ω' i j = 0 := by
              rw [hsf.1 i j]; rcases not_and_or.mp hij with h | h <;> simp [tilePhysH, h]
            simp [h0, h1, h2]
        have hG_eq : ∀ i j, preNext.fullG i j - st.fullG i j = stepFillG T st x ξ ω' i j := fun i j => by
          have ha'_cons : ((st.curSt.site x).a + Δ) ^ 2 + P.q * T.t = H.lam ^ 2 := by
            rw [H.lam_sq, show (st.curSt.site x).a + Δ = Anderson3D.signVal (xor (st.savedSign x) f_next) * Replay.reportMag P.σ P.q H.m (s + 1) by
              dsimp only [Δ, upd, coupledSlotUpdate]; ring]
            have hclk' : P.q * T.t = Replay.clockM P.σ P.q H.m (s + 1) := by unfold TileConfig.t HorizonConfig.clock Replay.clockM; rw [pow_succ]; ring
            rw [hclk']; exact Replay.reportVal_sq_add_clockM P.hq0 P.hq_lt1 H.hm_pos (s + 1) (signVal_sq_eq_one _)
          have hsc := TrialUpdates.coupled_slot_scalar_identities (st.curSt.site x).a T.t P.w P.q H.lam Δ
            (st.curSt.site x).rExact (st.fullG x x) P.hwq (by rw [H.lam_sq]; exact hcons) ha'_cons h1_ne
          have hU_x : tileDiagU T st x = Replay.U_coupled (st.curSt.site x).a T.t (st.curSt.site x).rExact (st.fullG x x) := by
            simp [tileDiagU, hx_coup, hpm_x]
          have hden_xi : 1 + upd.2.1 * st.fullG x x ≠ 0 := by
            have h4 := hsc.2.2.2.1; rw [hsc.2.2.1] at h4
            change 1 + (Replay.A_coupled (st.curSt.site x).a T.t (st.curSt.site x).rExact * (Δ : ℂ) / (1 - (Δ : ℂ) * (st.curSt.site x).rExact)) * st.fullG x x ≠ 0
            rw [h4]; exact div_ne_zero (by rwa [← hU_x]) h1_ne
          have hrat : upd.2.1 / (1 + upd.2.1 * st.fullG x x) = st.sqrtA x * st.sqrtA x * γ := by
            have hAx : st.sqrtA x * st.sqrtA x = Replay.A_coupled (st.curSt.site x).a T.t (st.curSt.site x).rExact := by
              simpa [tileSiteA, hx_coup, hpm_x] using hpre_st.hsqA x hx_act
            have h5 := hsc.2.2.2.2 (by rwa [← hU_x]); rw [hsc.2.2.1, ← hU_x] at h5; rw [hAx]; exact h5
          change woodburyUpdateRes st.fullG {x} (fun z => if z = x then upd.2.1 else 0) i j - st.fullG i j = _
          rw [woodburyUpdateRes_singleton st.fullG x upd.2.1 hden_xi, Matrix.of_apply, hrat, hsf.2.2.2 i j]; ring
        exact hclose_single preNext _ hadv hZ0 hfar_t hact_eq
          (fun i j hi hj => by rw [hW_eq, hsf.2.1 i j hi hj hx_act]; ring) hH_eq hU_eq hG_eq

/-! ### 3B. Idealized Single-Slot Marginalization, Cascade Gain & `W`/`U` Channel Moments -/

lemma avg_over_aux_and_rest_of_nextFlip {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (T : TileConfig P H s l) (st0 : GlobalStageState H.L) (initSign : Torus3D H.L → Bool) (A_pass : ℝ)
    {k : ℕ} (hk : k < T.numSlots) (ω : TileOmega P H T)
    (hnotstop : (runTilePrefix T st0 initSign A_pass k ω).stopped = false)
    {x : Torus3D H.L} (hx_rem : x ∈ (runTilePrefix T st0 initSign A_pass k ω).remSlots)
    (hx_act : x ∈ (runTilePrefix T st0 initSign A_pass k ω).curSt.activeSet)
    (idx : Fin (T.numSlots - k)) (Φ : Bool → Bool → E) :
    let Srest := stepRestCoords T st0 initSign A_pass k hk ω
    let wt := fun u : (c : {c // c ∈ Srest}) → TileVal H.L T.numSlots T.U_phys (H.m - s) c.1 =>
      ∏ c : {c // c ∈ Srest}, (tileP T).margin c.1 (u c)
    ((2 : ℝ)⁻¹) • ∑ ξ : Bool, ∑ u, wt u • Φ ξ (omegaNextFlip T (stepOverride T st0 initSign A_pass k hk ω idx ξ u) x) =
      ((1 / 2 : ℝ)) • ∑ ξ : Bool, ∑ f : Bool, Replay.flipStepWeight P.q s f • Φ ξ f := by
  intro Srest wt
  have hx_tile : x ∈ T.Q_tile := List.mem_toFinset.mpr ((runTilePrefix_structural_invariants T st0 initSign A_pass k ω).1 x hx_rem)
  have hxU : x ∈ T.U_phys := T.hK0_sub_U (T.hslots_sub_K0 hx_tile)
  have hx_nt : ((runTilePrefix T st0 initSign A_pass k ω).curSt.site x).kind ≠ .terminal := (Finset.mem_filter.mp hx_act).2
  have hc0 : TileCoord.phys (L := H.L) (N := T.numSlots) ⟨x, hxU⟩ ⟨0, Nat.sub_pos_of_lt T.hs_lt⟩ ∈ Srest :=
    Finset.mem_erase.mpr ⟨by simp, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,
      (tile_readCoords_phys_invariant T st0 initSign A_pass k ω hk.le hnotstop).1 x hx_rem hx_nt hxU ⟨0, Nat.sub_pos_of_lt T.hs_lt⟩⟩⟩
  rw [show ((2 : ℝ)⁻¹) = (1 / 2 : ℝ) by norm_num]; congr 1
  refine Finset.sum_congr rfl fun ξ _ => ?_
  have hsing := sum_restCoords_single (tileP T) Srest hc0
    (fun u => Φ ξ (omegaNextFlip T (stepOverride T st0 initSign A_pass k hk ω idx ξ u) x)) (Φ ξ)
    (fun u => by
      congr 1; simp only [omegaNextFlip, hxU, ↓reduceDIte, stepOverride]
      rw [dite_eq_right (by simp), dite_eq_left hc0])
  rw [hsing]; change ∑ f : Bool, (tileP T).margin (TileCoord.phys ⟨x, hxU⟩ ⟨0, Nat.sub_pos_of_lt T.hs_lt⟩) f • Φ ξ f = _
  exact Finset.sum_congr rfl fun f _ => by simp [tileP, tileProbSpace]

lemma prob_stepZdel_nonempty_le
    (T : TileConfig P H s l) (st0 : GlobalStageState H.L) (initSign : Torus3D H.L → Bool) (A_pass : ℝ)
    {k : ℕ} (hk : k < T.numSlots) (ω : TileOmega P H T)
    (hnotstop : (runTilePrefix T st0 initSign A_pass k ω).stopped = false)
    {x : Torus3D H.L} (hx_rem : x ∈ (runTilePrefix T st0 initSign A_pass k ω).remSlots)
    (hx_act : x ∈ (runTilePrefix T st0 initSign A_pass k ω).curSt.activeSet)
    (idx : Fin (T.numSlots - k)) (ξ : Bool) :
    let st := runTilePrefix T st0 initSign A_pass k ω
    let Srest := stepRestCoords T st0 initSign A_pass k hk ω
    let wt := fun u : (c : {c // c ∈ Srest}) → TileVal H.L T.numSlots T.U_phys (H.m - s) c.1 =>
      ∏ c : {c // c ∈ Srest}, (tileP T).margin c.1 (u c)
    ∑ u ∈ Finset.univ.filter (fun u => (stepZdel T st x (stepOverride T st0 initSign A_pass k hk ω idx ξ u)).Nonempty), wt u ≤
      2 * T.t ^ (1 - 2 * Freedman.aPar) := by
  intro st Srest wt
  have hx_nt : (st.curSt.site x).kind ≠ .terminal := (Finset.mem_filter.mp hx_act).2
  by_cases hcase : ¬((st.curSt.site x).kind = .auxiliary ∨ T.allAux = true) ∧ T.isLate = true ∧ 1 ≤ s
  · rcases hcase with ⟨hnaux, hlate, hs1⟩
    have hx_coup : (st.curSt.site x).kind = .coupled := by
      cases hk' : (st.curSt.site x).kind with | coupled => rfl | auxiliary => exact absurd (Or.inl hk') hnaux | terminal => exact absurd hk' hx_nt
    have hE1 := (tile_cascade_bad_event_probs T st0 initSign A_pass hk ω hnotstop hlate hs1 hx_rem hx_coup idx ξ).1
    refine (Finset.sum_le_sum_of_subset_of_nonneg (fun u hu => ?_)
      (fun u _ _ => Finset.prod_nonneg fun c _ => (tileP T).margin_nonneg c.1 (u c))).trans hE1
    have hne := (Finset.mem_filter.mp hu).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    by_contra hnf; simp [stepZdel, hx_nt, hnaux, hnf] at hne
  · have hemp : Finset.univ.filter (fun u => (stepZdel T st x (stepOverride T st0 initSign A_pass k hk ω idx ξ u)).Nonempty) = ∅ := by
      rw [Finset.filter_eq_empty_iff]; intro u _
      have h0 : stepZdel T st x (stepOverride T st0 initSign A_pass k hk ω idx ξ u) = ∅ := by
        unfold stepZdel; by_cases ha : (st.curSt.site x).kind = .auxiliary ∨ T.allAux = true
        · simp [ha]
        · have hnot : ¬(T.isLate = true ∧ 1 ≤ s ∧ omegaNextFlip T (stepOverride T st0 initSign A_pass k hk ω idx ξ u) x = true) :=
            fun h => hcase ⟨ha, h.1, h.2.1⟩
          simp [hx_nt, ha, hnot]
      simp [h0]
    rw [hemp, Finset.sum_empty]; exact mul_nonneg (by norm_num) (Real.rpow_nonneg T.t_pos.le _)

lemma sum_cascadeDispBall_of_subset {E : Type*} [AddCommMonoid E] {T : TileConfig P H s l}
    {x : Torus3D H.L} {Z : Finset (Torus3D H.L)}
    (hZ : ∀ z ∈ Z, ResetGeom.torusLinfDist H.L x z ≤ (T.B_cap + 1) * T.R0) (f : Torus3D H.L → E) :
    ∑ δ ∈ cascadeDispBall T, (if x + δ ∈ Z then f (x + δ) else 0) = ∑ z ∈ Z, f z := by
  rw [← Finset.sum_filter]
  refine Finset.sum_bij (fun δ _ => x + δ) (fun δ hδ => (Finset.mem_filter.mp hδ).2)
    (fun a _ b _ h => add_left_cancel h) (fun z hz => ⟨z - x, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      have : ResetGeom.torusLinfDist H.L 0 (z - x) = ResetGeom.torusLinfDist H.L x z := by
        rw [show z - x = 0 + (z - x) by simp, torusLinfDist_add_right, ← torusLinfDist_add_right H.L x (z - x), add_sub_cancel]
      rw [this]; exact hZ z hz⟩, by rw [add_sub_cancel]; exact hz⟩, add_sub_cancel _ _⟩) (fun _ _ => rfl)

lemma sum_cascadeDispBall_prod_of_subset {E : Type*} [AddCommMonoid E] {T : TileConfig P H s l}
    {x : Torus3D H.L} {Z : Finset (Torus3D H.L)}
    (hZ : ∀ z ∈ Z, ResetGeom.torusLinfDist H.L x z ≤ (T.B_cap + 1) * T.R0) (f : Torus3D H.L → Torus3D H.L → E) :
    ∑ δ ∈ cascadeDispBall T, ∑ δ' ∈ cascadeDispBall T, (if x + δ ∈ Z ∧ x + δ' ∈ Z then f (x + δ) (x + δ') else 0) =
      ∑ z ∈ Z, ∑ z' ∈ Z, f z z' := by
  have h1 : ∀ δ ∈ cascadeDispBall T, ∑ δ' ∈ cascadeDispBall T, (if x + δ ∈ Z ∧ x + δ' ∈ Z then f (x + δ) (x + δ') else 0) =
      if x + δ ∈ Z then ∑ z' ∈ Z, f (x + δ) z' else 0 := fun δ _ => by
    by_cases h : x + δ ∈ Z
    · simp only [h, true_and, ↓reduceIte]; exact sum_cascadeDispBall_of_subset hZ (fun z' => f (x + δ) z')
    · simp [h]
  rw [Finset.sum_congr rfl h1]; exact sum_cascadeDispBall_of_subset hZ (fun z => ∑ z' ∈ Z, f z z')

lemma torusSpatialWeight_R0_bounds (T : TileConfig P H s l) :
    T.t ^ (-(Freedman.betaPar * Freedman.uPar)) ≤ (1 + (T.R0 : ℝ)) ^ Freedman.betaPar ∧
    (1 + (T.R0 : ℝ)) ^ Freedman.betaPar ≤ 3 * T.t ^ (-(Freedman.betaPar * Freedman.uPar)) ∧
    (∀ x z z' : Torus3D H.L,
      ResetGeom.torusLinfDist H.L x z ≤ (T.B_cap + 1) * T.R0 →
      ResetGeom.torusLinfDist H.L x z' ≤ (T.B_cap + 1) * T.R0 →
      torusSpatialWeight H.L z z' ≤ (2 * ((T.B_cap + 1) : ℝ)) * (1 + (T.R0 : ℝ)) ^ Freedman.betaPar) := by
  have ht0 := T.t_pos; have ht1 := T.t_le_one
  have hβ0 : (0 : ℝ) ≤ Freedman.betaPar := by unfold Freedman.betaPar; norm_num
  have hβ1 : Freedman.betaPar ≤ 1 := by unfold Freedman.betaPar; norm_num
  have hu_ge1 : (1 : ℝ) ≤ T.t ^ (-Freedman.uPar) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos ht0 ht1 (by unfold Freedman.uPar; norm_num)
  have hR0_ge : T.t ^ (-Freedman.uPar) ≤ (T.R0 : ℝ) := Nat.le_ceil _
  have hR0_le : (T.R0 : ℝ) ≤ 2 * T.t ^ (-Freedman.uPar) := by
    have := Nat.ceil_lt_add_one (Real.rpow_nonneg ht0.le (-Freedman.uPar)); unfold TileConfig.R0; linarith
  have hlo : T.t ^ (-(Freedman.betaPar * Freedman.uPar)) ≤ (1 + (T.R0 : ℝ)) ^ Freedman.betaPar := by
    rw [show -(Freedman.betaPar * Freedman.uPar) = (-Freedman.uPar) * Freedman.betaPar by ring, Real.rpow_mul ht0.le]
    exact Real.rpow_le_rpow (Real.rpow_nonneg ht0.le _) (by linarith) hβ0
  have hhi : (1 + (T.R0 : ℝ)) ^ Freedman.betaPar ≤ 3 * T.t ^ (-(Freedman.betaPar * Freedman.uPar)) := by
    have h3 : (3 : ℝ) ^ Freedman.betaPar ≤ 3 := by
      conv_rhs => rw [← Real.rpow_one (3 : ℝ)]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hβ1
    calc (1 + (T.R0 : ℝ)) ^ Freedman.betaPar ≤ (3 * T.t ^ (-Freedman.uPar)) ^ Freedman.betaPar :=
          Real.rpow_le_rpow (by positivity) (by linarith) hβ0
      _ = 3 ^ Freedman.betaPar * (T.t ^ (-Freedman.uPar)) ^ Freedman.betaPar := Real.mul_rpow (by norm_num) (Real.rpow_nonneg ht0.le _)
      _ ≤ 3 * T.t ^ (-(Freedman.betaPar * Freedman.uPar)) := by
          rw [← Real.rpow_mul ht0.le, show (-Freedman.uPar) * Freedman.betaPar = -(Freedman.betaPar * Freedman.uPar) by ring]
          exact mul_le_mul_of_nonneg_right h3 (Real.rpow_nonneg ht0.le _)
  refine ⟨hlo, hhi, fun x z z' hz hz' => ?_⟩
  have hdist : ResetGeom.torusLinfDist H.L z z' ≤ 2 * (T.B_cap + 1) * T.R0 := by
    have h1 := torusLinfDist_triangle H.L z x z'; rw [torusLinfDist_symm H.L z x] at h1
    have h2 : (T.B_cap + 1) * T.R0 + (T.B_cap + 1) * T.R0 = 2 * (T.B_cap + 1) * T.R0 := by ring
    omega
  have hB1 : (1 : ℝ) ≤ 2 * ((T.B_cap + 1) : ℝ) := by have : (0 : ℝ) ≤ (T.B_cap : ℝ) := Nat.cast_nonneg _; linarith
  have h2b : (2 * ((T.B_cap + 1) : ℝ)) ^ Freedman.betaPar ≤ 2 * ((T.B_cap + 1) : ℝ) := by
    conv_rhs => rw [← Real.rpow_one (2 * ((T.B_cap + 1) : ℝ))]
    exact Real.rpow_le_rpow_of_exponent_le hB1 hβ1
  have hlin : 1 + (ResetGeom.torusLinfDist H.L z z' : ℝ) ≤ (2 * ((T.B_cap + 1) : ℝ)) * (1 + (T.R0 : ℝ)) := by
    have hdistR : (ResetGeom.torusLinfDist H.L z z' : ℝ) ≤ 2 * ((T.B_cap + 1) : ℝ) * (T.R0 : ℝ) := by exact_mod_cast hdist
    nlinarith
  unfold torusSpatialWeight TrialConc.spatialWeight
  calc (1 + (ResetGeom.torusLinfDist H.L z z' : ℝ)) ^ Freedman.betaPar
      ≤ ((2 * ((T.B_cap + 1) : ℝ)) * (1 + (T.R0 : ℝ))) ^ Freedman.betaPar := Real.rpow_le_rpow (by positivity) hlin hβ0
    _ = (2 * ((T.B_cap + 1) : ℝ)) ^ Freedman.betaPar * (1 + (T.R0 : ℝ)) ^ Freedman.betaPar := Real.mul_rpow (by positivity) (by positivity)
    _ ≤ (2 * ((T.B_cap + 1) : ℝ)) * (1 + (T.R0 : ℝ)) ^ Freedman.betaPar := mul_le_mul_of_nonneg_right h2b (by positivity)

/-- Unified `R0`-gain bound for `stepDispC` weighted by `‖h i (x + δ)‖` across ALL 4 step branches
(reused directly by `H` and `S` deterministic jump proofs). -/
theorem stepFillH_row_gain_le {A_pass C_pre : ℝ} {T : TileConfig P H s l} {st : TileExecState P H T}
    (hpre : TilePrestateCond P H T A_pass C_pre st) (hsm : TileStepSmallParams P H T C_pre)
    {x : Torus3D H.L} (hx_rem : x ∈ st.remSlots) (hx_act : x ∈ st.curSt.activeSet)
    (hguard : ∀ p ∈ st.curSt.pendingSet, 10 * T.B_cap * T.R0 < ResetGeom.torusLinfDist H.L x p)
    (ξ : Bool) (ω' : TileOmega P H T)
    {i : Torus3D H.L} (hi : i ∈ st.curSt.activeSet \ stepZdel T st x ω') :
    let C_d : ℝ := 2 + C_pre + P.C_r
    let C_Bmax : ℝ := C_d + 2 * ((C_pre + P.C_r) / P.c_A) * C_d ^ 2
    let C_Bunm : ℝ := (C_pre + 1 + P.C_r) * (1 + 2 * ((C_pre + P.C_r) / P.c_A) * C_d)
    ∑ δ ∈ cascadeDispBall T, ∑ δ' ∈ cascadeDispBall T,
      ‖stepDispC T st x ξ ω' δ δ'‖ * ‖tilePhysH T st i (x + δ)‖ ≤
        ((T.B_cap : ℝ) ^ 2 * (C_Bmax * C_pre / P.c_A) +
          (5 * ((T.B_cap + 1) : ℝ)) ^ 6 * (C_Bunm * C_pre / P.c_A) +
          slotGammaMaxConst P.C_r P.c_A * C_pre) * T.t ^ (Freedman.betaPar * Freedman.uPar) := by
  intro C_d C_Bmax C_Bunm
  have ht0 := T.t_pos; have ht1 := T.t_le_one; have hcA := P.hcA_pos
  have hC0 : 0 < C_pre := lt_of_lt_of_le zero_lt_one hpre.hC_ge1
  have hCr : 0 < P.C_r := lt_of_lt_of_le P.hcr_pos P.hcr_le
  have hgm_nn : 0 ≤ slotGammaMaxConst P.C_r P.c_A := le_trans (by norm_num) (le_max_left _ _)
  have hβ0 : (0 : ℝ) ≤ Freedman.betaPar := by unfold Freedman.betaPar; norm_num
  have hiA : i ∈ st.curSt.activeSet := (Finset.mem_sdiff.mp hi).1
  have hx_nt : (st.curSt.site x).kind ≠ .terminal := (Finset.mem_filter.mp hx_act).2
  have han := tilePrestate_physH_analytic_bounds hpre
  by_cases hcase : ¬((st.curSt.site x).kind = .auxiliary ∨ T.allAux = true) ∧ T.isLate = true ∧ 1 ≤ s ∧ omegaNextFlip T ω' x = true
  · rcases hcase with ⟨hnaux, hlate, hs1, hnf⟩
    have hx_coup : (st.curSt.site x).kind = .coupled := by
      cases hk' : (st.curSt.site x).kind with | coupled => rfl | auxiliary => exact absurd (Or.inl hk') hnaux | terminal => exact absurd hk' hx_nt
    set finSign := omegaFinalSign T st.savedSign ω'
    set cs := bfsCascade T.B_cap T.R0 (st.curSt.activeSet \ st.curSt.pendingSet) st.savedSign finSign x
    cases hab : cs.aborted
    · have hZ_eq : stepZdel T st x ω' = cs.queried := by unfold stepZdel; simp [hx_nt, hnaux, hlate, hs1, hnf, cs, finSign, hab]
      have hdet := tile_cascade_det_bounds hpre hsm.ht_small hsm.ht_U hsm.hlam_r hsm.hneum_casc hsm.hneum_ord hx_rem hx_act hx_coup finSign
      have hdet_na := hdet.2.2.2.1 hab
      have hbase := bfsCascade_invariants T.B_cap T.R0 (by have := T.hB_ge; omega) (st.curSt.activeSet \ st.curSt.pendingSet) st.savedSign finSign x
      set dZ : Torus3D H.L → ℂ := fun z => if z ∈ cs.queried then ((P.σ * Anderson3D.signVal (finSign z) : ℝ) : ℂ) - tilePhysDiag T st z else 0
      set B_Z : Matrix {z // z ∈ cs.queried} {z // z ∈ cs.queried} ℂ :=
        Matrix.diagonal (fun z => dZ z.1) * (1 + TrialUpdates.blockSub st.fullG cs.queried * Matrix.diagonal (fun z => dZ z.1))⁻¹
      set C_phys : {z // z ∈ cs.queried} → {z // z ∈ cs.queried} → ℂ := fun z z' =>
        B_Z z z' / ((Real.sqrt T.t : ℂ) * st.sqrtA z.1 * st.sqrtA z'.1)
      have hdisp_eq : ∀ δ δ', stepDispC T st x ξ ω' δ δ' =
          if h1 : x + δ ∈ cs.queried then if h2 : x + δ' ∈ cs.queried then C_phys ⟨x + δ, h1⟩ ⟨x + δ', h2⟩ else 0 else 0 := fun δ δ' => by
        unfold stepDispC; simp only [hx_nt, hnaux, hlate, hs1, hnf, and_self, ↓reduceIte]
        change (if cs.aborted = true then 0 else _) = _; rw [hab]; simp only [Bool.false_eq_true, ↓reduceIte]; rfl
      have hsqA_prod : ∀ z z' : {z // z ∈ cs.queried}, P.c_A ≤ ‖st.sqrtA z.1 * st.sqrtA z'.1‖ := fun z z' => by
        have hlo : ∀ a ∈ cs.queried, P.c_A ≤ ‖st.sqrtA a‖ ^ 2 := fun a ha => by
          have := (hpre.hA_bounds a (hdet.1 ha)).1; rwa [← hpre.hsqA a (hdet.1 ha), norm_mul, ← sq] at this
        have h1 := Real.sqrt_le_sqrt (hlo z.1 z.2); have h2 := Real.sqrt_le_sqrt (hlo z'.1 z'.2)
        rw [Real.sqrt_sq (norm_nonneg _)] at h1 h2; rw [norm_mul]
        calc P.c_A = Real.sqrt P.c_A * Real.sqrt P.c_A := (Real.mul_self_sqrt hcA.le).symm
          _ ≤ ‖st.sqrtA z.1‖ * ‖st.sqrtA z'.1‖ := mul_le_mul h1 h2 (Real.sqrt_nonneg _) (norm_nonneg _)
      let g : Torus3D H.L → Torus3D H.L → ℝ := fun z z' =>
        if h1 : z ∈ cs.queried then if h2 : z' ∈ cs.queried then ‖C_phys ⟨z, h1⟩ ⟨z', h2⟩‖ * ‖tilePhysH T st i z‖ else 0 else 0
      have hbij : ∑ δ ∈ cascadeDispBall T, ∑ δ' ∈ cascadeDispBall T, ‖stepDispC T st x ξ ω' δ δ'‖ * ‖tilePhysH T st i (x + δ)‖ =
          ∑ z ∈ cs.queried, ∑ z' ∈ cs.queried, g z z' := by
        rw [← sum_cascadeDispBall_prod_of_subset hbase.2.1 g]
        refine Finset.sum_congr rfl fun δ _ => Finset.sum_congr rfl fun δ' _ => ?_
        rw [hdisp_eq]; by_cases h1 : x + δ ∈ cs.queried <;> by_cases h2 : x + δ' ∈ cs.queried
        · rw [dite_eq_left h1, dite_eq_left h2, ite_eq_left ⟨h1, h2⟩]; simp [g, h1, h2]
        · rw [dite_eq_left h1, dite_eq_right h2, ite_eq_right (fun h => h2 h.2)]; simp
        · rw [dite_eq_right h1, ite_eq_right (fun h => h1 h.1)]; simp
        · rw [dite_eq_right h1, ite_eq_right (fun h => h1 h.1)]; simp
      rw [hbij]
      have hterm : ∀ z ∈ cs.queried, ∀ z' ∈ cs.queried, g z z' ≤
          (if z ∈ cs.marked ∧ z' ∈ cs.marked then (C_Bmax * C_pre / P.c_A) * T.t ^ (Freedman.betaPar * Freedman.uPar) else 0) +
          (C_Bunm * C_pre / P.c_A) * Real.sqrt T.t := fun z hz z' hz' => by
        simp only [g, hz, hz', ↓reduceDIte]
        by_cases hm : z ∈ cs.marked ∧ z' ∈ cs.marked
        · rw [ite_eq_left hm]
          have hC := (hdet_na.2.2.1 ⟨z, hz⟩ ⟨z', hz'⟩).2
          have hdist := hdet.2.2.2.2 ⟨hab, hguard⟩ i (hZ_eq ▸ hi) z hm.1
          have hw_ge : T.t ^ (-(Freedman.betaPar * Freedman.uPar)) ≤ torusSpatialWeight H.L i z :=
            (torusSpatialWeight_R0_bounds T).1.trans (Real.rpow_le_rpow (by positivity)
              (by have : (T.R0 : ℝ) ≤ (ResetGeom.torusLinfDist H.L i z : ℝ) := by exact_mod_cast hdist.le
                  linarith) hβ0)
          have hW_iz : ‖tilePhysW T st i z‖ ≤ C_pre * T.t ^ (Freedman.betaPar * Freedman.uPar) := by
            have h2 := (mul_le_mul_of_nonneg_right hw_ge (norm_nonneg (tilePhysW T st i z))).trans (hpre.hW_decay i hiA z (hdet.1 hz))
            calc ‖tilePhysW T st i z‖ = T.t ^ (Freedman.betaPar * Freedman.uPar) * (T.t ^ (-(Freedman.betaPar * Freedman.uPar)) * ‖tilePhysW T st i z‖) := by
                  rw [← mul_assoc, ← Real.rpow_add ht0, add_neg_cancel, Real.rpow_zero, one_mul]
              _ ≤ T.t ^ (Freedman.betaPar * Freedman.uPar) * C_pre := mul_le_mul_of_nonneg_left h2 (Real.rpow_nonneg ht0.le _)
              _ = C_pre * T.t ^ (Freedman.betaPar * Freedman.uPar) := mul_comm _ _
          have hh_iz : ‖tilePhysH T st i z‖ ≤ C_pre * Real.sqrt T.t * T.t ^ (Freedman.betaPar * Freedman.uPar) := by
            simp only [tilePhysH, hiA, hdet.1 hz, and_self, ↓reduceIte, norm_mul, Complex.norm_of_nonneg (Real.sqrt_nonneg T.t)]
            have := mul_le_mul_of_nonneg_left hW_iz (Real.sqrt_nonneg T.t); linarith
          have hprod : ‖C_phys ⟨z, hz⟩ ⟨z', hz'⟩‖ * ‖tilePhysH T st i z‖ ≤ (C_Bmax * C_pre / P.c_A) * T.t ^ (Freedman.betaPar * Freedman.uPar) := by
            calc _ ≤ ((C_Bmax / P.c_A) * T.t ^ (-(1 / 2 : ℝ))) * (C_pre * Real.sqrt T.t * T.t ^ (Freedman.betaPar * Freedman.uPar)) :=
                  mul_le_mul hC hh_iz (norm_nonneg _) (by positivity)
              _ = (C_Bmax * C_pre / P.c_A) * (T.t ^ (-(1 / 2 : ℝ)) * Real.sqrt T.t) * T.t ^ (Freedman.betaPar * Freedman.uPar) := by ring
              _ = (C_Bmax * C_pre / P.c_A) * T.t ^ (Freedman.betaPar * Freedman.uPar) := by
                  rw [Real.sqrt_eq_rpow, ← Real.rpow_add ht0, show -(1 / 2 : ℝ) + 1 / 2 = 0 by norm_num, Real.rpow_zero, mul_one]
          exact le_add_of_le_of_nonneg hprod (by positivity)
        · simp only [hm, ↓reduceIte, zero_add]
          have hB := hdet_na.2.2.2.1 ⟨z, hz⟩ ⟨z', hz'⟩ (not_and_or.mp hm)
          have hC : ‖C_phys ⟨z, hz⟩ ⟨z', hz'⟩‖ ≤ C_Bunm / P.c_A := by
            change ‖B_Z ⟨z, hz⟩ ⟨z', hz'⟩ / ((Real.sqrt T.t : ℂ) * st.sqrtA z * st.sqrtA z')‖ ≤ _
            rw [norm_div, mul_assoc, norm_mul, Complex.norm_of_nonneg (Real.sqrt_nonneg T.t)]
            calc _ ≤ (C_Bunm * Real.sqrt T.t) / (Real.sqrt T.t * P.c_A) :=
                  div_le_div₀ (by positivity) hB (mul_pos (Real.sqrt_pos.mpr ht0) hcA) (mul_le_mul_of_nonneg_left (hsqA_prod ⟨z, hz⟩ ⟨z', hz'⟩) (Real.sqrt_nonneg T.t))
              _ = C_Bunm / P.c_A := by field_simp [(Real.sqrt_pos.mpr ht0).ne', hcA.ne']
          exact (mul_le_mul hC (han.2.1 i z) (norm_nonneg _) (by positivity)).trans (by ring_nf; rfl)
      have hsum := Finset.sum_le_sum fun z hz => Finset.sum_le_sum fun z' hz' => hterm z hz z' hz'
      simp_rw [Finset.sum_add_distrib] at hsum
      have hmk_c : ((cs.queried.filter (· ∈ cs.marked)).card : ℝ) ≤ (T.B_cap : ℝ) := by
        exact_mod_cast (Finset.card_le_card (fun a ha => (Finset.mem_filter.mp ha).2)).trans (hbase.2.2.2.1 hab).1
      have hmk_sum : ∑ z ∈ cs.queried, ∑ z' ∈ cs.queried, (if z ∈ cs.marked ∧ z' ∈ cs.marked then (C_Bmax * C_pre / P.c_A) * T.t ^ (Freedman.betaPar * Freedman.uPar) else 0) ≤
          (T.B_cap : ℝ) ^ 2 * (C_Bmax * C_pre / P.c_A) * T.t ^ (Freedman.betaPar * Freedman.uPar) := by
        calc _ ≤ ∑ z ∈ cs.queried, (if z ∈ cs.marked then (T.B_cap : ℝ) * ((C_Bmax * C_pre / P.c_A) * T.t ^ (Freedman.betaPar * Freedman.uPar)) else 0) :=
              Finset.sum_le_sum fun z _ => by
                by_cases hzm : z ∈ cs.marked
                · simp only [hzm, true_and, ↓reduceIte]; rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]; exact mul_le_mul_of_nonneg_right hmk_c (by positivity)
                · simp [hzm]
          _ = ((cs.queried.filter (· ∈ cs.marked)).card : ℝ) * ((T.B_cap : ℝ) * ((C_Bmax * C_pre / P.c_A) * T.t ^ (Freedman.betaPar * Freedman.uPar))) := by
              rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
          _ ≤ (T.B_cap : ℝ) * ((T.B_cap : ℝ) * ((C_Bmax * C_pre / P.c_A) * T.t ^ (Freedman.betaPar * Freedman.uPar))) := mul_le_mul_of_nonneg_right hmk_c (by positivity)
          _ = _ := by ring
      have hunm_sum : ∑ _z ∈ cs.queried, ∑ _z' ∈ cs.queried, (C_Bunm * C_pre / P.c_A) * Real.sqrt T.t ≤
          (5 * ((T.B_cap + 1) : ℝ)) ^ 6 * (C_Bunm * C_pre / P.c_A) * T.t ^ (Freedman.betaPar * Freedman.uPar) := by
        simp only [Finset.sum_const, nsmul_eq_mul]
        have hsq := pow_le_pow_left₀ (Nat.cast_nonneg _) ((by exact_mod_cast hbase.2.2.2.2 : (cs.queried.card : ℝ) ≤ _).trans (m_ball_rpow_le T)) 2
        rw [mul_pow, ← pow_mul, ← Real.rpow_natCast (T.t ^ (-(3 * Freedman.uPar))) 2, ← Real.rpow_mul ht0.le] at hsq
        have hpow : T.t ^ (-(6 * Freedman.uPar)) * Real.sqrt T.t ≤ T.t ^ (Freedman.betaPar * Freedman.uPar) := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_add ht0]; exact Real.rpow_le_rpow_of_exponent_ge ht0 ht1 (by unfold Freedman.betaPar Freedman.uPar; norm_num)
        calc (cs.queried.card : ℝ) * ((cs.queried.card : ℝ) * ((C_Bunm * C_pre / P.c_A) * Real.sqrt T.t))
            = (cs.queried.card : ℝ) ^ 2 * ((C_Bunm * C_pre / P.c_A) * Real.sqrt T.t) := by ring
          _ ≤ ((5 * ((T.B_cap + 1) : ℝ)) ^ 6 * T.t ^ (-(6 * Freedman.uPar))) * ((C_Bunm * C_pre / P.c_A) * Real.sqrt T.t) :=
              mul_le_mul_of_nonneg_right (by convert hsq using 3; push_cast; ring) (by positivity)
          _ = (5 * ((T.B_cap + 1) : ℝ)) ^ 6 * (C_Bunm * C_pre / P.c_A) * (T.t ^ (-(6 * Freedman.uPar)) * Real.sqrt T.t) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left hpow (by positivity)
      have : 0 ≤ slotGammaMaxConst P.C_r P.c_A * C_pre * T.t ^ (Freedman.betaPar * Freedman.uPar) := by positivity
      linarith
    · have h0 : ∀ δ δ', stepDispC T st x ξ ω' δ δ' = 0 := fun δ δ' => by
        unfold stepDispC; simp only [hx_nt, hnaux, hlate, hs1, hnf, and_self, ↓reduceIte]
        change (if cs.aborted = true then 0 else _) = _; rw [hab]; simp
      simp_rw [h0, norm_zero, zero_mul, Finset.sum_const_zero]; positivity
  · have h0 := zero_mem_cascadeDispBall T
    have hCeq : ∀ δ δ', stepDispC T st x ξ ω' δ δ' =
        if δ = 0 ∧ δ' = 0 then slotGamma T st x ξ (omegaNextFlip T ω' x) / (Real.sqrt T.t : ℂ) else 0 := fun δ δ' => by
      unfold stepDispC slotGamma; by_cases ha : (st.curSt.site x).kind = .auxiliary ∨ T.allAux = true
      · simp [hx_nt, ha]
      · have hnr : ¬(T.isLate = true ∧ 1 ≤ s ∧ omegaNextFlip T ω' x = true) := fun h => hcase ⟨ha, h⟩
        simp [hx_nt, ha, hnr]
    rw [Finset.sum_eq_single (0 : Torus3D H.L) (fun δ _ hne => Finset.sum_eq_zero fun δ' _ => by simp [hCeq, hne]) (fun h => absurd h0 h),
      Finset.sum_eq_single (0 : Torus3D H.L) (fun δ' _ hne => by simp [hCeq, hne]) (fun h => absurd h0 h)]
    simp only [hCeq, and_self, ↓reduceIte, add_zero, norm_div, Complex.norm_of_nonneg (Real.sqrt_nonneg T.t)]
    have hγ := slotGamma_noncascade_norm_le hpre hsm hx_rem hx_act ξ (omegaNextFlip T ω' x) hcase
    have hpow := Real.rpow_le_rpow_of_exponent_ge ht0 ht1 (by unfold Freedman.betaPar Freedman.uPar Freedman.aPar; norm_num : Freedman.betaPar * Freedman.uPar ≤ Freedman.aPar)
    have h1 : ‖slotGamma T st x ξ (omegaNextFlip T ω' x)‖ / Real.sqrt T.t * ‖tilePhysH T st i x‖ ≤
        slotGammaMaxConst P.C_r P.c_A * C_pre * T.t ^ (Freedman.betaPar * Freedman.uPar) := by
      calc _ ≤ (slotGammaMaxConst P.C_r P.c_A * T.t ^ Freedman.aPar) / Real.sqrt T.t * (C_pre * Real.sqrt T.t) :=
            mul_le_mul (div_le_div_of_nonneg_right hγ (Real.sqrt_nonneg T.t)) (han.2.1 i x) (norm_nonneg _) (by positivity)
        _ = slotGammaMaxConst P.C_r P.c_A * C_pre * T.t ^ Freedman.aPar := by field_simp [(Real.sqrt_pos.mpr ht0).ne']
        _ ≤ _ := mul_le_mul_of_nonneg_left hpow (by positivity)
    have : 0 ≤ ((T.B_cap : ℝ) ^ 2 * (C_Bmax * C_pre / P.c_A) + (5 * ((T.B_cap + 1) : ℝ)) ^ 6 * (C_Bunm * C_pre / P.c_A)) *
        T.t ^ (Freedman.betaPar * Freedman.uPar) := by positivity
    linarith

/-- Explicit positive `W`/`U` channel jump, mean, and variance constants (independent of `P.w, P.q, H.L`). -/
def constJumpW (B_cap : ℕ) (C_pre C_r c_A : ℝ) : ℝ :=
  let C_d := 2 + C_pre + C_r
  let C_Bmax := C_d + 2 * ((C_pre + C_r) / c_A) * C_d ^ 2
  let C_Bunm := (C_pre + 1 + C_r) * (1 + 2 * ((C_pre + C_r) / c_A) * C_d)
  6 * ((B_cap + 1 : ℕ) : ℝ) ^ 3 * (C_Bmax / c_A) * C_pre ^ 2 +
    6 * ((B_cap + 1 : ℕ) : ℝ) * (5 * ((B_cap + 1 : ℕ) : ℝ)) ^ 6 * (C_Bunm / c_A) * C_pre ^ 2 +
    slotGammaMaxConst C_r c_A * C_pre ^ 2

def constMeanW (B_cap : ℕ) (C_pre c_r C_r c_A C_A : ℝ) : ℝ :=
  let C_col := physColConst C_pre c_r C_r c_A C_A
  let C_2 := 4 * C_col ^ 2 + C_A ^ 2
  let C_S := 4 * (4 + C_pre ^ 4 + C_col ^ 2) + C_A ^ 2 * (C_pre ^ 2 + 1)
  let C_d := 2 + C_pre + C_r
  let C₀ := max ((C_d + 2 * ((C_pre + C_r) / c_A) * C_d ^ 2) / c_A) (slotGammaMaxConst C_r c_A)
  let C₁c := 4 * (C_pre + 1 + 2 * C_r) / c_A
  let K := 4 * (C₁c + C₁c ^ 2 + 2 * C₀ + 4 * C₀ ^ 2)
  let B1 : ℝ := ((B_cap + 1 : ℕ) : ℝ)
  Real.sqrt 2 * slotGammaMeanConst C_pre C_r c_A * Real.sqrt (C_S * C_2) +
    4 * slotGammaMaxConst C_r c_A * C_pre ^ 2 * (5 * B1) ^ 3 +
    6 * B1 * K * (5 * B1) ^ 24 * C_2

def constVarW (B_cap : ℕ) (C_pre C_r c_A C_A : ℝ) : ℝ :=
  let C_4 := 16 * (C_pre + C_pre ^ 4) + C_A ^ 4
  let C_d := 2 + C_pre + C_r
  let C₀ := max ((C_d + 2 * ((C_pre + C_r) / c_A) * C_d ^ 2) / c_A) (slotGammaMaxConst C_r c_A)
  let C₁c := 4 * (C_pre + 1 + 2 * C_r) / c_A
  let K := 4 * (C₁c + C₁c ^ 2 + 2 * C₀ + 4 * C₀ ^ 2)
  let B1 : ℝ := ((B_cap + 1 : ℕ) : ℝ)
  4 * C_4 + 72 * B1 ^ 2 * K * (5 * B1) ^ 30 * C_4

lemma constW_pos (B_cap : ℕ) {C_pre c_r C_r c_A C_A : ℝ} (hC : 1 ≤ C_pre) (_hcr : 0 < c_r) (hCr : 0 < C_r) (hcA : 0 < c_A) (hCA : 0 < C_A) :
    0 < constJumpW B_cap C_pre C_r c_A ∧ 0 < constMeanW B_cap C_pre c_r C_r c_A C_A ∧ 0 < constVarW B_cap C_pre C_r c_A C_A := by
  have hgm : 0 < slotGammaMaxConst C_r c_A := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hg1 : 0 < slotGammaMeanConst C_pre C_r c_A := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hB : (0 : ℝ) < ((B_cap + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos B_cap
  have hC0 : 0 < C_pre := by linarith
  refine ⟨by unfold constJumpW; dsimp only; positivity, by unfold constMeanW; dsimp only; positivity, by unfold constVarW; dsimp only; positivity⟩

private lemma step_W_cascade_jump_le {A_pass C_pre : ℝ} {B_cap : ℕ} {T : TileConfig P H s l} {st : TileExecState P H T}
    (hpre : TilePrestateCond P H T A_pass C_pre st) (hsm : TileStepSmallParams P H T C_pre) (hB : T.B_cap ≤ B_cap)
    {x i j : Torus3D H.L} (hx_rem : x ∈ st.remSlots) (hx_act : x ∈ st.curSt.activeSet)
    (hx_nt : (st.curSt.site x).kind ≠ .terminal) (hnaux : ¬((st.curSt.site x).kind = .auxiliary ∨ T.allAux = true))
    (hx_coup : (st.curSt.site x).kind = .coupled) (hguard : ∀ p ∈ st.curSt.pendingSet, 10 * T.B_cap * T.R0 < ResetGeom.torusLinfDist H.L x p)
    (ξ : Bool) (ω : TileOmega P H T) (hrev : T.isLate = true ∧ 1 ≤ s ∧ omegaNextFlip T ω x = true)
    (hi' : i ∈ st.curSt.activeSet \ stepZdel T st x ω) (hj' : j ∈ st.curSt.activeSet \ stepZdel T st x ω) :
    torusSpatialWeight H.L i j * ‖stepFillH T st x ξ ω i j / (Real.sqrt T.t : ℂ)‖ ≤
      constJumpW B_cap C_pre P.C_r P.c_A * T.t ^ (100 * Freedman.sPar) := by
  have ht0 := T.t_pos; have ht1 := T.t_le_one; have hcA := P.hcA_pos
  have hC0 : 0 < C_pre := lt_of_lt_of_le zero_lt_one hpre.hC_ge1
  have hCr : 0 < P.C_r := lt_of_lt_of_le P.hcr_pos P.hcr_le
  have hCA : 0 < P.C_A := lt_of_lt_of_le hcA P.hcA_le
  have hgm_nn : 0 ≤ slotGammaMaxConst P.C_r P.c_A := le_trans (by norm_num) (le_max_left _ _)
  have hβ0 : (0 : ℝ) ≤ Freedman.betaPar := by unfold Freedman.betaPar; norm_num
  have hB_cast : ((T.B_cap + 1 : ℕ) : ℝ) ≤ ((B_cap + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ hB
  have hiA : i ∈ st.curSt.activeSet := (Finset.mem_sdiff.mp hi').1
  have hjA : j ∈ st.curSt.activeSet := (Finset.mem_sdiff.mp hj').1
  set finSign := omegaFinalSign T st.savedSign ω
  set cs := bfsCascade T.B_cap T.R0 (st.curSt.activeSet \ st.curSt.pendingSet) st.savedSign finSign x
  cases hab : cs.aborted
  · have hZ_eq : stepZdel T st x ω = cs.queried := by unfold stepZdel; simp [hx_nt, hnaux, hrev, cs, finSign, hab]
    have hdet := tile_cascade_det_bounds hpre hsm.ht_small hsm.ht_U hsm.hlam_r hsm.hneum_casc hsm.hneum_ord hx_rem hx_act hx_coup finSign
    have hdet_na := hdet.2.2.2.1 hab
    have hbase := bfsCascade_invariants T.B_cap T.R0 (by have := T.hB_ge; omega) (st.curSt.activeSet \ st.curSt.pendingSet) st.savedSign finSign x
    set dZ : Torus3D H.L → ℂ := fun z => if z ∈ cs.queried then ((P.σ * Anderson3D.signVal (finSign z) : ℝ) : ℂ) - tilePhysDiag T st z else 0
    set B_Z : Matrix {z // z ∈ cs.queried} {z // z ∈ cs.queried} ℂ :=
      Matrix.diagonal (fun z => dZ z.1) * (1 + TrialUpdates.blockSub st.fullG cs.queried * Matrix.diagonal (fun z => dZ z.1))⁻¹
    set C_d : ℝ := 2 + C_pre + P.C_r
    set C_Bmax : ℝ := C_d + 2 * ((C_pre + P.C_r) / P.c_A) * C_d ^ 2
    set C_Bunm : ℝ := (C_pre + 1 + P.C_r) * (1 + 2 * ((C_pre + P.C_r) / P.c_A) * C_d)
    have hsqA_prod : ∀ z z' : {z // z ∈ cs.queried}, P.c_A ≤ ‖st.sqrtA z.1 * st.sqrtA z'.1‖ := fun z z' => by
      have hlo : ∀ a ∈ cs.queried, P.c_A ≤ ‖st.sqrtA a‖ ^ 2 := fun a ha => by
        have := (hpre.hA_bounds a (hdet.1 ha)).1; rwa [← hpre.hsqA a (hdet.1 ha), norm_mul, ← sq] at this
      have h1 := Real.sqrt_le_sqrt (hlo z.1 z.2); have h2 := Real.sqrt_le_sqrt (hlo z'.1 z'.2)
      rw [Real.sqrt_sq (norm_nonneg _)] at h1 h2; rw [norm_mul]
      calc P.c_A = Real.sqrt P.c_A * Real.sqrt P.c_A := (Real.mul_self_sqrt hcA.le).symm
        _ ≤ ‖st.sqrtA z.1‖ * ‖st.sqrtA z'.1‖ := mul_le_mul h1 h2 (Real.sqrt_nonneg _) (norm_nonneg _)
    have hdisp_eq : ∀ δ δ', stepDispC T st x ξ ω δ δ' =
        if h1 : x + δ ∈ cs.queried then if h2 : x + δ' ∈ cs.queried then
          B_Z ⟨x + δ, h1⟩ ⟨x + δ', h2⟩ / ((Real.sqrt T.t : ℂ) * st.sqrtA (x + δ) * st.sqrtA (x + δ')) else 0 else 0 := fun δ δ' => by
      unfold stepDispC; simp only [hx_nt, hnaux, hrev, and_self, ↓reduceIte]
      change (if cs.aborted = true then 0 else _) = _; rw [hab]; simp only [Bool.false_eq_true, ↓reduceIte]; rfl
    let g : Torus3D H.L → Torus3D H.L → ℝ := fun z z' =>
      if h1 : z ∈ cs.queried then if h2 : z' ∈ cs.queried then
        torusSpatialWeight H.L i j * (‖B_Z ⟨z, h1⟩ ⟨z', h2⟩‖ / P.c_A) * ‖tilePhysW T st i z‖ * ‖tilePhysW T st z' j‖ else 0 else 0
    have hsum_le : torusSpatialWeight H.L i j * ‖stepFillH T st x ξ ω i j / (Real.sqrt T.t : ℂ)‖ ≤
        ∑ z ∈ cs.queried, ∑ z' ∈ cs.queried, g z z' := by
      rw [← sum_cascadeDispBall_prod_of_subset hbase.2.1 g]
      unfold stepFillH; rw [neg_div, norm_neg, Finset.sum_div]; simp_rw [Finset.sum_div]
      refine (mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => norm_sum_le _ _)) (torusSpatialWeight_pos H.L i j).le).trans ?_
      simp_rw [Finset.mul_sum]; refine Finset.sum_le_sum fun δ _ => Finset.sum_le_sum fun δ' _ => ?_
      rw [hdisp_eq]; by_cases h1 : x + δ ∈ cs.queried
      · by_cases h2 : x + δ' ∈ cs.queried
        · rw [dite_eq_left h1, dite_eq_left h2, ite_eq_left ⟨h1, h2⟩]
          simp only [g, h1, h2, ↓reduceDIte, tilePhysH, hiA, hjA, hdet.1 h1, hdet.1 h2, and_self, ↓reduceIte]
          have hsqt_ne : (Real.sqrt T.t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr ht0).ne'
          have hsimp : B_Z ⟨x + δ, h1⟩ ⟨x + δ', h2⟩ / ((Real.sqrt T.t : ℂ) * st.sqrtA (x + δ) * st.sqrtA (x + δ')) *
              ((Real.sqrt T.t : ℂ) * tilePhysW T st i (x + δ)) * ((Real.sqrt T.t : ℂ) * tilePhysW T st (x + δ') j) / (Real.sqrt T.t : ℂ) =
              (B_Z ⟨x + δ, h1⟩ ⟨x + δ', h2⟩ / (st.sqrtA (x + δ) * st.sqrtA (x + δ'))) * tilePhysW T st i (x + δ) * tilePhysW T st (x + δ') j := by
            field_simp [hsqt_ne]
          rw [hsimp, norm_mul, norm_mul, norm_div]
          have hdiv := div_le_div_of_nonneg_left (norm_nonneg (B_Z ⟨x + δ, h1⟩ ⟨x + δ', h2⟩)) hcA (hsqA_prod ⟨x + δ, h1⟩ ⟨x + δ', h2⟩)
          have h1' := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hdiv
            (norm_nonneg (tilePhysW T st i (x + δ)))) (norm_nonneg (tilePhysW T st (x + δ') j))) (torusSpatialWeight_pos H.L i j).le
          exact h1'.trans_eq (by ring)
        · rw [dite_eq_left h1, dite_eq_right h2, ite_eq_right (fun h => h2 h.2)]; simp
      · rw [dite_eq_right h1, ite_eq_right (fun h => h1 h.1)]; simp
    have hR0 := torusSpatialWeight_R0_bounds T
    have h3b : (3 : ℝ) ^ Freedman.betaPar ≤ 3 := by
      conv_rhs => rw [← Real.rpow_one (3 : ℝ)]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by unfold Freedman.betaPar; norm_num)
    have hterm : ∀ z ∈ cs.queried, ∀ z' ∈ cs.queried, g z z' ≤
        (if z ∈ cs.marked ∧ z' ∈ cs.marked then
          6 * ((T.B_cap + 1 : ℕ) : ℝ) * (C_Bmax / P.c_A) * C_pre ^ 2 * T.t ^ (100 * Freedman.sPar) else 0) +
        6 * ((T.B_cap + 1 : ℕ) : ℝ) * (C_Bunm / P.c_A) * C_pre ^ 2 * T.t ^ (1 / 2 - Freedman.betaPar * Freedman.uPar) := fun z hz z' hz' => by
      simp only [g, hz, hz', ↓reduceDIte]
      have hw_zz' := hR0.2.2 x z z' (hbase.2.1 z hz) (hbase.2.1 z' hz')
      have hwiz := hpre.hW_decay i hiA z (hdet.1 hz); have hwz'j := hpre.hW_decay z' (hdet.1 hz') j hjA
      by_cases hm : z ∈ cs.marked ∧ z' ∈ cs.marked
      · rw [ite_eq_left hm]
        have hdi := hdet.2.2.2.2 ⟨hab, hguard⟩ i (hZ_eq ▸ hi') z hm.1
        have hdj : T.R0 < ResetGeom.torusLinfDist H.L z' j := by rw [torusLinfDist_symm]; exact hdet.2.2.2.2 ⟨hab, hguard⟩ j (hZ_eq ▸ hj') z' hm.2
        have hR_pos : (0 : ℝ) < (1 + (T.R0 : ℝ)) ^ Freedman.betaPar := by positivity
        have hWiz_le : ‖tilePhysW T st i z‖ ≤ C_pre / (1 + (T.R0 : ℝ)) ^ Freedman.betaPar :=
          (le_div_iff₀' hR_pos).mpr ((mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (by positivity)
            (by have : (T.R0 : ℝ) ≤ (ResetGeom.torusLinfDist H.L i z : ℝ) := by exact_mod_cast hdi.le
                linarith) hβ0) (norm_nonneg _)).trans hwiz)
        have hWz'j_le : ‖tilePhysW T st z' j‖ ≤ C_pre / (1 + (T.R0 : ℝ)) ^ Freedman.betaPar :=
          (le_div_iff₀' hR_pos).mpr ((mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (by positivity)
            (by have : (T.R0 : ℝ) ≤ (ResetGeom.torusLinfDist H.L z' j : ℝ) := by exact_mod_cast hdj.le
                linarith) hβ0) (norm_nonneg _)).trans hwz'j)
        have hB1 : (1 : ℝ) ≤ 2 * ((T.B_cap + 1) : ℝ) := by have : (0 : ℝ) ≤ (T.B_cap : ℝ) := Nat.cast_nonneg _; linarith
        have hmax : max (torusSpatialWeight H.L i z) (max (torusSpatialWeight H.L z z') (torusSpatialWeight H.L z' j)) *
            (‖tilePhysW T st i z‖ * ‖tilePhysW T st z' j‖) ≤ (2 * ((T.B_cap + 1) : ℝ)) * C_pre ^ 2 / (1 + (T.R0 : ℝ)) ^ Freedman.betaPar := by
          rcases le_total (torusSpatialWeight H.L i z) (max (torusSpatialWeight H.L z z') (torusSpatialWeight H.L z' j)) with h1 | h1
          · rw [max_eq_right h1]; rcases le_total (torusSpatialWeight H.L z z') (torusSpatialWeight H.L z' j) with h2 | h2
            · rw [max_eq_right h2]
              have := mul_le_mul hWiz_le hwz'j (mul_nonneg (torusSpatialWeight_pos H.L z' j).le (norm_nonneg _)) (by positivity)
              have h1' : torusSpatialWeight H.L z' j * (‖tilePhysW T st i z‖ * ‖tilePhysW T st z' j‖) ≤ C_pre ^ 2 / (1 + (T.R0 : ℝ)) ^ Freedman.betaPar := by
                linarith [show C_pre / (1 + (T.R0 : ℝ)) ^ Freedman.betaPar * C_pre = C_pre ^ 2 / (1 + (T.R0 : ℝ)) ^ Freedman.betaPar by ring]
              have hB2 := mul_le_mul_of_nonneg_right hB1 (show 0 ≤ C_pre ^ 2 / (1 + (T.R0 : ℝ)) ^ Freedman.betaPar by positivity)
              rw [one_mul, ← mul_div_assoc] at hB2; exact h1'.trans hB2
            · rw [max_eq_left h2]
              exact (mul_le_mul hw_zz' (mul_le_mul hWiz_le hWz'j_le (norm_nonneg _) (by positivity)) (by positivity) (by positivity)).trans_eq (by field_simp [hR_pos.ne'])
          · rw [max_eq_left h1]
            have := mul_le_mul hwiz hWz'j_le (norm_nonneg _) (by positivity)
            have h1' : torusSpatialWeight H.L i z * (‖tilePhysW T st i z‖ * ‖tilePhysW T st z' j‖) ≤ C_pre ^ 2 / (1 + (T.R0 : ℝ)) ^ Freedman.betaPar := by
              linarith [show C_pre * (C_pre / (1 + (T.R0 : ℝ)) ^ Freedman.betaPar) = C_pre ^ 2 / (1 + (T.R0 : ℝ)) ^ Freedman.betaPar by ring]
            have hB2 := mul_le_mul_of_nonneg_right hB1 (show 0 ≤ C_pre ^ 2 / (1 + (T.R0 : ℝ)) ^ Freedman.betaPar by positivity)
            rw [one_mul, ← mul_div_assoc] at hB2; exact h1'.trans hB2
        have hdiv_t : ((2 * ((T.B_cap + 1) : ℝ)) * C_pre ^ 2) / (1 + (T.R0 : ℝ)) ^ Freedman.betaPar ≤
            (2 * ((T.B_cap + 1) : ℝ)) * C_pre ^ 2 * T.t ^ (100 * Freedman.sPar) := by
          have h1 := div_le_div_of_nonneg_left (by positivity : 0 ≤ (2 * ((T.B_cap + 1) : ℝ)) * C_pre ^ 2) (Real.rpow_pos_of_pos ht0 _) hR0.1
          have h2 : ((2 * ((T.B_cap + 1) : ℝ)) * C_pre ^ 2) / T.t ^ (-(Freedman.betaPar * Freedman.uPar)) =
              ((2 * ((T.B_cap + 1) : ℝ)) * C_pre ^ 2) * T.t ^ (Freedman.betaPar * Freedman.uPar) := by
            rw [div_eq_mul_inv, ← Real.rpow_neg ht0.le, neg_neg]
          rw [h2] at h1
          exact h1.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge ht0 ht1 (by unfold Freedman.betaPar Freedman.uPar Freedman.sPar; norm_num)) (by positivity))
        have hwWW : torusSpatialWeight H.L i j * (‖tilePhysW T st i z‖ * ‖tilePhysW T st z' j‖) ≤
            6 * ((T.B_cap + 1 : ℕ) : ℝ) * C_pre ^ 2 * T.t ^ (100 * Freedman.sPar) := by
          have h1 := mul_le_mul_of_nonneg_right (torusSpatialWeight_three_step_le H.L i z z' j) (mul_nonneg (norm_nonneg (tilePhysW T st i z)) (norm_nonneg (tilePhysW T st z' j)))
          have h2 := mul_le_mul h3b (hmax.trans hdiv_t)
            (mul_nonneg (le_trans (torusSpatialWeight_pos H.L i z).le (le_max_left _ _)) (mul_nonneg (norm_nonneg _) (norm_nonneg _))) (by norm_num)
          push_cast; linarith
        have hmain := mul_le_mul (div_le_div_of_nonneg_right (hdet_na.2.2.1 ⟨z, hz⟩ ⟨z', hz'⟩).1 hcA.le) hwWW
          (mul_nonneg (torusSpatialWeight_pos H.L i j).le (mul_nonneg (norm_nonneg _) (norm_nonneg _))) (by positivity)
        have hnn : 0 ≤ 6 * ((T.B_cap + 1 : ℕ) : ℝ) * (C_Bunm / P.c_A) * C_pre ^ 2 * T.t ^ (1 / 2 - Freedman.betaPar * Freedman.uPar) := by positivity
        have hrew : torusSpatialWeight H.L i j * (‖B_Z ⟨z, hz⟩ ⟨z', hz'⟩‖ / P.c_A) * ‖tilePhysW T st i z‖ * ‖tilePhysW T st z' j‖ =
            (‖B_Z ⟨z, hz⟩ ⟨z', hz'⟩‖ / P.c_A) * (torusSpatialWeight H.L i j * (‖tilePhysW T st i z‖ * ‖tilePhysW T st z' j‖)) := by ring
        rw [hrew]; exact le_add_of_le_of_nonneg (hmain.trans_eq (by ring)) hnn
      · simp only [hm, ↓reduceIte, zero_add]
        have hB := hdet_na.2.2.2.1 ⟨z, hz⟩ ⟨z', hz'⟩ (not_and_or.mp hm)
        have hsub := (torusSpatialWeight_submul H.L i z' j).trans (mul_le_mul_of_nonneg_right (torusSpatialWeight_submul H.L i z z') (torusSpatialWeight_pos H.L z' j).le)
        have hwzz : torusSpatialWeight H.L z z' ≤ 6 * ((T.B_cap + 1 : ℕ) : ℝ) * T.t ^ (-(Freedman.betaPar * Freedman.uPar)) := by
          have := hw_zz'.trans (mul_le_mul_of_nonneg_left hR0.2.1 (by positivity)); push_cast; linarith
        have hwWW : torusSpatialWeight H.L i j * ‖tilePhysW T st i z‖ * ‖tilePhysW T st z' j‖ ≤
            6 * ((T.B_cap + 1 : ℕ) : ℝ) * C_pre ^ 2 * T.t ^ (-(Freedman.betaPar * Freedman.uPar)) := by
          have h1 := mul_le_mul_of_nonneg_right hsub (mul_nonneg (norm_nonneg (tilePhysW T st i z)) (norm_nonneg (tilePhysW T st z' j)))
          have h2 := mul_le_mul hwzz (mul_le_mul hwiz hwz'j (mul_nonneg (torusSpatialWeight_pos H.L z' j).le (norm_nonneg _)) (by positivity))
            (mul_nonneg (mul_nonneg (torusSpatialWeight_pos H.L i z).le (norm_nonneg _)) (mul_nonneg (torusSpatialWeight_pos H.L z' j).le (norm_nonneg _))) (by positivity)
          linarith
        have hmain := mul_le_mul ((div_le_div_of_nonneg_right hB hcA.le).trans (by ring_nf; rfl)) hwWW
          (mul_nonneg (mul_nonneg (torusSpatialWeight_pos H.L i j).le (norm_nonneg _)) (norm_nonneg _)) (by positivity)
        have hrt : Real.sqrt T.t * T.t ^ (-(Freedman.betaPar * Freedman.uPar)) = T.t ^ (1 / 2 - Freedman.betaPar * Freedman.uPar) := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_add ht0, ← sub_eq_add_neg]
        have hrew : torusSpatialWeight H.L i j * (‖B_Z ⟨z, hz⟩ ⟨z', hz'⟩‖ / P.c_A) * ‖tilePhysW T st i z‖ * ‖tilePhysW T st z' j‖ =
            (‖B_Z ⟨z, hz⟩ ⟨z', hz'⟩‖ / P.c_A) * (torusSpatialWeight H.L i j * ‖tilePhysW T st i z‖ * ‖tilePhysW T st z' j‖) := by ring
        rw [hrew]; exact hmain.trans_eq (by rw [← hrt]; ring)
    refine hsum_le.trans ((Finset.sum_le_sum fun z hz => Finset.sum_le_sum fun z' hz' => hterm z hz z' hz').trans ?_)
    simp_rw [Finset.sum_add_distrib]
    have hcard_m : ((cs.queried.filter (· ∈ cs.marked)).card : ℝ) ≤ ((B_cap + 1 : ℕ) : ℝ) := by
      exact_mod_cast ((Finset.card_le_card (fun a ha => (Finset.mem_filter.mp ha).2)).trans (hbase.2.2.2.1 hab).1).trans (hB.trans (Nat.le_succ _))
    have hmk_sum : ∑ z ∈ cs.queried, ∑ z' ∈ cs.queried, (if z ∈ cs.marked ∧ z' ∈ cs.marked then
        6 * ((T.B_cap + 1 : ℕ) : ℝ) * (C_Bmax / P.c_A) * C_pre ^ 2 * T.t ^ (100 * Freedman.sPar) else 0) ≤
        6 * ((B_cap + 1 : ℕ) : ℝ) ^ 3 * (C_Bmax / P.c_A) * C_pre ^ 2 * T.t ^ (100 * Freedman.sPar) := by
      calc _ ≤ ∑ z ∈ cs.queried, if z ∈ cs.marked then ((B_cap + 1 : ℕ) : ℝ) * (6 * ((B_cap + 1 : ℕ) : ℝ) * (C_Bmax / P.c_A) * C_pre ^ 2 * T.t ^ (100 * Freedman.sPar)) else 0 :=
            Finset.sum_le_sum fun z _ => by
              by_cases hzm : z ∈ cs.marked
              · simp only [hzm, true_and, ↓reduceIte]; rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]; exact mul_le_mul hcard_m (by gcongr) (by positivity) (by positivity)
              · simp [hzm]
        _ = ((cs.queried.filter (· ∈ cs.marked)).card : ℝ) * (((B_cap + 1 : ℕ) : ℝ) * (6 * ((B_cap + 1 : ℕ) : ℝ) * (C_Bmax / P.c_A) * C_pre ^ 2 * T.t ^ (100 * Freedman.sPar))) := by
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        _ ≤ ((B_cap + 1 : ℕ) : ℝ) * (((B_cap + 1 : ℕ) : ℝ) * (6 * ((B_cap + 1 : ℕ) : ℝ) * (C_Bmax / P.c_A) * C_pre ^ 2 * T.t ^ (100 * Freedman.sPar))) := mul_le_mul_of_nonneg_right hcard_m (by positivity)
        _ = _ := by ring
    have hunm_sum : ∑ _z ∈ cs.queried, ∑ _z' ∈ cs.queried,
        6 * ((T.B_cap + 1 : ℕ) : ℝ) * (C_Bunm / P.c_A) * C_pre ^ 2 * T.t ^ (1 / 2 - Freedman.betaPar * Freedman.uPar) ≤
        6 * ((B_cap + 1 : ℕ) : ℝ) * (5 * ((B_cap + 1 : ℕ) : ℝ)) ^ 6 * (C_Bunm / P.c_A) * C_pre ^ 2 * T.t ^ (100 * Freedman.sPar) := by
      simp only [Finset.sum_const, nsmul_eq_mul]
      have hcard : (cs.queried.card : ℝ) ≤ (5 * ((B_cap + 1 : ℕ) : ℝ)) ^ 3 * T.t ^ (-(3 * Freedman.uPar)) :=
        ((by exact_mod_cast hbase.2.2.2.2 : (cs.queried.card : ℝ) ≤ _).trans (m_ball_rpow_le T)).trans
          (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (by push_cast at hB_cast ⊢; linarith) 3) (Real.rpow_nonneg ht0.le _))
      have hsq := pow_le_pow_left₀ (Nat.cast_nonneg _) hcard 2
      rw [mul_pow, ← pow_mul, ← Real.rpow_natCast (T.t ^ (-(3 * Freedman.uPar))) 2, ← Real.rpow_mul ht0.le] at hsq
      have hpow : T.t ^ (-(6 * Freedman.uPar)) * T.t ^ (1 / 2 - Freedman.betaPar * Freedman.uPar) ≤ T.t ^ (100 * Freedman.sPar) := by
        rw [← Real.rpow_add ht0]; exact Real.rpow_le_rpow_of_exponent_ge ht0 ht1 (by unfold Freedman.uPar Freedman.betaPar Freedman.sPar; norm_num)
      calc (cs.queried.card : ℝ) * ((cs.queried.card : ℝ) * (6 * ((T.B_cap + 1 : ℕ) : ℝ) * (C_Bunm / P.c_A) * C_pre ^ 2 * T.t ^ (1 / 2 - Freedman.betaPar * Freedman.uPar)))
          = (cs.queried.card : ℝ) ^ 2 * (6 * ((T.B_cap + 1 : ℕ) : ℝ) * (C_Bunm / P.c_A) * C_pre ^ 2 * T.t ^ (1 / 2 - Freedman.betaPar * Freedman.uPar)) := by ring
        _ ≤ ((5 * ((B_cap + 1 : ℕ) : ℝ)) ^ 6 * T.t ^ (-(6 * Freedman.uPar))) *
              (6 * ((B_cap + 1 : ℕ) : ℝ) * (C_Bunm / P.c_A) * C_pre ^ 2 * T.t ^ (1 / 2 - Freedman.betaPar * Freedman.uPar)) :=
            mul_le_mul (by convert hsq using 3; push_cast; ring) (by gcongr) (by positivity) (by positivity)
        _ = 6 * ((B_cap + 1 : ℕ) : ℝ) * (5 * ((B_cap + 1 : ℕ) : ℝ)) ^ 6 * (C_Bunm / P.c_A) * C_pre ^ 2 *
              (T.t ^ (-(6 * Freedman.uPar)) * T.t ^ (1 / 2 - Freedman.betaPar * Freedman.uPar)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hpow (by positivity)
    unfold constJumpW; dsimp only; have : 0 ≤ slotGammaMaxConst P.C_r P.c_A * C_pre ^ 2 * T.t ^ (100 * Freedman.sPar) := by positivity
    linarith
  · have h0 : stepFillH T st x ξ ω i j = 0 := by
      unfold stepFillH; exact neg_eq_zero.mpr (Finset.sum_eq_zero fun δ _ => Finset.sum_eq_zero fun δ' _ => by
        have hc : stepDispC T st x ξ ω δ δ' = 0 := by
          unfold stepDispC; simp only [hx_nt, hnaux, hrev, and_self, ↓reduceIte]
          change (if cs.aborted = true then 0 else _) = _; rw [hab]; simp
        simp [hc])
    rw [h0, zero_div, norm_zero, mul_zero]; exact mul_nonneg (constW_pos B_cap hpre.hC_ge1 P.hcr_pos hCr hcA hCA).1.le (Real.rpow_nonneg ht0.le _)

/-- Deterministic one-step jump bound for `recW` across all `ω` and all pairs `(i, j)`. -/
theorem step_W_pointwise_jump_le {A_pass C_pre : ℝ} {B_cap : ℕ} {T : TileConfig P H s l}
    (st0 : GlobalStageState H.L) (initSign : Torus3D H.L → Bool)
    {k : ℕ} (hk : k < T.numSlots) (hB : T.B_cap ≤ B_cap) (hC_ge1 : 1 ≤ C_pre)
    (hpre_all : ∀ ω, (runTilePrefix T st0 initSign A_pass k ω).stopped = false →
      TilePrestateCond P H T A_pass C_pre (runTilePrefix T st0 initSign A_pass k ω))
    (hsm : TileStepSmallParams P H T C_pre) (i j : Torus3D H.L) (ω : TileOmega P H T) :
    ‖(runTilePrefix T st0 initSign A_pass (k + 1) ω).recW i j -
      (runTilePrefix T st0 initSign A_pass k ω).recW i j‖ ≤
        constJumpW B_cap C_pre P.C_r P.c_A * T.t ^ (100 * Freedman.sPar) := by
  have ht0 := T.t_pos; have ht1 := T.t_le_one; have hcA := P.hcA_pos
  have hCr : 0 < P.C_r := lt_of_lt_of_le P.hcr_pos P.hcr_le
  have hCA : 0 < P.C_A := lt_of_lt_of_le hcA P.hcA_le
  have hC0 : 0 < C_pre := by linarith
  have hJW_nn : 0 ≤ constJumpW B_cap C_pre P.C_r P.c_A * T.t ^ (100 * Freedman.sPar) :=
    mul_nonneg (constW_pos B_cap hC_ge1 P.hcr_pos hCr hcA hCA).1.le (Real.rpow_nonneg ht0.le _)
  cases hstop : (runTilePrefix T st0 initSign A_pass k ω).stopped
  · have hpre := hpre_all ω hstop
    set st := runTilePrefix T st0 initSign A_pass k ω
    let idx := omegaLehmer T ω ⟨k, hk⟩; let ξ := omegaAuxBit T ω ⟨k, hk⟩
    let u : (c : {c // c ∈ stepRestCoords T st0 initSign A_pass k hk ω}) → TileVal H.L T.numSlots T.U_phys (H.m - s) c.1 := fun c => ω c.1
    have hself : stepOverride T st0 initSign A_pass k hk ω idx ξ u = ω := stepOverride_self T st0 initSign A_pass hk ω
    have hdec := stepTileExec_step_decomp st0 initSign hk ω hstop hpre hsm idx ξ u
    simp only [hself] at hdec
    set hlen := (runTilePrefix_remSlots_invariants T st0 initSign A_pass k ω).1 hstop hk.le
    set x := st.remSlots[idx.val]'(by rw [hlen]; exact idx.isLt)
    have hx_rem : x ∈ st.remSlots := List.getElem_mem _
    have hW_eq : (runTilePrefix T st0 initSign A_pass (k + 1) ω).recW i j - st.recW i j =
        if i ∈ (runTilePrefix T st0 initSign A_pass (k + 1) ω).curSt.activeSet ∧
          j ∈ (runTilePrefix T st0 initSign A_pass (k + 1) ω).curSt.activeSet then
          (torusSpatialWeight H.L i j : ℂ) * (stepFillH T st x ξ ω i j / (Real.sqrt T.t : ℂ)) else 0 := hdec.2.2.2.1 i j
    rw [hW_eq]; split_ifs with hij
    · rcases hij with ⟨hi', hj'⟩; rw [hdec.1] at hi' hj'
      have hiA : i ∈ st.curSt.activeSet := (Finset.mem_sdiff.mp hi').1
      have hjA : j ∈ st.curSt.activeSet := (Finset.mem_sdiff.mp hj').1
      rw [norm_mul, Complex.norm_of_nonneg (torusSpatialWeight_pos H.L i j).le]
      by_cases hx_act : x ∈ st.curSt.activeSet
      · have hx_nt : (st.curSt.site x).kind ≠ .terminal := (Finset.mem_filter.mp hx_act).2
        by_cases hcase : ¬((st.curSt.site x).kind = .auxiliary ∨ T.allAux = true) ∧ T.isLate = true ∧ 1 ≤ s ∧ omegaNextFlip T ω x = true
        · rcases hcase with ⟨hnaux, hlate, hs1, hnf⟩
          have hx_coup : (st.curSt.site x).kind = .coupled := by
            cases hk' : (st.curSt.site x).kind with | coupled => rfl | auxiliary => exact absurd (Or.inl hk') hnaux | terminal => exact absurd hk' hx_nt
          exact step_W_cascade_jump_le hpre hsm hB hx_rem hx_act hx_nt hnaux hx_coup
            (runTilePrefix_coupled_guard_sep T st0 initSign A_pass k ω x hx_rem hx_coup) ξ ω ⟨hlate, hs1, hnf⟩ hi' hj'
        · have h0 := zero_mem_cascadeDispBall T
          have hCeq : ∀ δ δ', stepDispC T st x ξ ω δ δ' =
              if δ = 0 ∧ δ' = 0 then slotGamma T st x ξ (omegaNextFlip T ω x) / (Real.sqrt T.t : ℂ) else 0 := fun δ δ' => by
            unfold stepDispC slotGamma; by_cases ha : (st.curSt.site x).kind = .auxiliary ∨ T.allAux = true
            · simp [hx_nt, ha]
            · have hnr : ¬(T.isLate = true ∧ 1 ≤ s ∧ omegaNextFlip T ω x = true) := fun h => hcase ⟨ha, h⟩
              simp [hx_nt, ha, hnr]
          have hfill_eq : stepFillH T st x ξ ω i j / (Real.sqrt T.t : ℂ) =
              -slotGamma T st x ξ (omegaNextFlip T ω x) * (tilePhysW T st i x * tilePhysW T st x j) := by
            unfold stepFillH
            rw [Finset.sum_eq_single (0 : Torus3D H.L) (fun δ _ hne => Finset.sum_eq_zero fun δ' _ => by simp [hCeq, hne]) (fun h => absurd h0 h),
              Finset.sum_eq_single (0 : Torus3D H.L) (fun δ' _ hne => by simp [hCeq, hne]) (fun h => absurd h0 h)]
            simp only [hCeq, and_self, ↓reduceIte, add_zero, tilePhysH, hiA, hjA, hx_act]
            have hsqt_ne : (Real.sqrt T.t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr ht0).ne'
            field_simp [hsqt_ne]
          rw [hfill_eq, norm_mul, norm_mul, norm_neg]
          have hwWW : torusSpatialWeight H.L i j * (‖tilePhysW T st i x‖ * ‖tilePhysW T st x j‖) ≤ C_pre ^ 2 := by
            have h1 := mul_le_mul_of_nonneg_right (torusSpatialWeight_submul H.L i x j) (mul_nonneg (norm_nonneg (tilePhysW T st i x)) (norm_nonneg (tilePhysW T st x j)))
            have h2 := mul_le_mul (hpre.hW_decay i hiA x hx_act) (hpre.hW_decay x hx_act j hjA)
              (mul_nonneg (torusSpatialWeight_pos H.L x j).le (norm_nonneg _)) (by positivity); linarith
          have hgm_nn : 0 ≤ slotGammaMaxConst P.C_r P.c_A := le_trans (by norm_num) (le_max_left _ _)
          have hγ := (slotGamma_noncascade_norm_le hpre hsm hx_rem hx_act ξ (omegaNextFlip T ω x) hcase).trans
            (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge ht0 ht1
              (show 100 * Freedman.sPar ≤ Freedman.aPar by unfold Freedman.sPar Freedman.aPar; norm_num)) hgm_nn)
          have hmain := mul_le_mul hγ hwWW (mul_nonneg (torusSpatialWeight_pos H.L i j).le (mul_nonneg (norm_nonneg _) (norm_nonneg _))) (by positivity)
          unfold constJumpW; dsimp only
          have hrest : 0 ≤ (6 * ((B_cap + 1 : ℕ) : ℝ) ^ 3 * ((2 + C_pre + P.C_r + 2 * ((C_pre + P.C_r) / P.c_A) * (2 + C_pre + P.C_r) ^ 2) / P.c_A) * C_pre ^ 2 +
              6 * ((B_cap + 1 : ℕ) : ℝ) * (5 * ((B_cap + 1 : ℕ) : ℝ)) ^ 6 * (((C_pre + 1 + P.C_r) * (1 + 2 * ((C_pre + P.C_r) / P.c_A) * (2 + C_pre + P.C_r))) / P.c_A) * C_pre ^ 2) *
              T.t ^ (100 * Freedman.sPar) := by positivity
          linarith
      · have ht : (st.curSt.site x).kind = .terminal := by by_contra h; exact hx_act (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
        have h0 : stepFillH T st x ξ ω i j = 0 := by unfold stepFillH; simp [stepDispC, ht]
        rw [h0, zero_div, norm_zero, mul_zero]; exact hJW_nn
    · rw [norm_zero]; exact hJW_nn
  · have h0 := (stepTileExec_stopped_increments_zero T A_pass ω _ hstop).2.1
    change ‖(stepTileExec T A_pass ω (runTilePrefix T st0 initSign A_pass k ω)).recW i j - _‖ ≤ _
    rw [h0, sub_self, norm_zero]; exact hJW_nn

private lemma step_W_fill_diff_norm_le {A_pass C_pre : ℝ} {B_cap : ℕ} {T : TileConfig P H s l} {st : TileExecState P H T}
    (hpre : TilePrestateCond P H T A_pass C_pre st) (hB : T.B_cap ≤ B_cap)
    (i j x : Torus3D H.L) (ξ : Bool) (ω' : TileOmega P H T) :
    ‖(torusSpatialWeight H.L i j : ℂ) * (stepFillH T st x ξ ω' i j / (Real.sqrt T.t : ℂ)) -
        (-(torusSpatialWeight H.L i j : ℂ) * (stepIdealC T st x ξ ω' 0 0 / (Real.sqrt T.t : ℂ)) *
          tilePhysH T st i x * tilePhysH T st x j)‖ ≤
      (6 * ((B_cap + 1 : ℕ) : ℝ) * T.t ^ (-(1 / 2 : ℝ) - Freedman.betaPar * Freedman.uPar)) *
        ∑ δ ∈ cascadeDispBall T, ∑ δ' ∈ cascadeDispBall T,
          ‖stepDispC T st x ξ ω' δ δ' - stepIdealC T st x ξ ω' δ δ'‖ *
            (torusSpatialWeight H.L i (x + δ) * ‖tilePhysH T st i (x + δ)‖) *
            (torusSpatialWeight H.L j (x + δ') * ‖tilePhysH T st j (x + δ')‖) := by
  have ht0 := T.t_pos; have hR0 := torusSpatialWeight_R0_bounds T
  have hB_cast : ((T.B_cap + 1 : ℕ) : ℝ) ≤ ((B_cap + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ hB
  have hsym_h : ∀ a b, ‖tilePhysH T st a b‖ = ‖tilePhysH T st b a‖ := fun a b => by
    have := congrFun (congrFun (tilePrestate_physH_analytic_bounds hpre).1 b) a; rw [Matrix.transpose_apply] at this; rw [this]
  have h0 := zero_mem_cascadeDispBall T
  have hsub_eq : (torusSpatialWeight H.L i j : ℂ) * (stepFillH T st x ξ ω' i j / (Real.sqrt T.t : ℂ)) -
      (-(torusSpatialWeight H.L i j : ℂ) * (stepIdealC T st x ξ ω' 0 0 / (Real.sqrt T.t : ℂ)) * tilePhysH T st i x * tilePhysH T st x j) =
      -((torusSpatialWeight H.L i j : ℂ) / (Real.sqrt T.t : ℂ)) *
        ∑ δ ∈ cascadeDispBall T, ∑ δ' ∈ cascadeDispBall T,
          (stepDispC T st x ξ ω' δ δ' - stepIdealC T st x ξ ω' δ δ') * tilePhysH T st i (x + δ) * tilePhysH T st (x + δ') j := by
    have hid_sum : ∑ δ ∈ cascadeDispBall T, ∑ δ' ∈ cascadeDispBall T,
        stepIdealC T st x ξ ω' δ δ' * tilePhysH T st i (x + δ) * tilePhysH T st (x + δ') j =
        stepIdealC T st x ξ ω' 0 0 * tilePhysH T st i x * tilePhysH T st x j := by
      rw [Finset.sum_eq_single (0 : Torus3D H.L) (fun δ _ hne => Finset.sum_eq_zero fun δ' _ => by simp [stepIdealC, hne]) (fun h => absurd h0 h),
        Finset.sum_eq_single (0 : Torus3D H.L) (fun δ' _ hne => by simp [stepIdealC, hne]) (fun h => absurd h0 h), add_zero]
    simp_rw [sub_mul, Finset.sum_sub_distrib]; rw [hid_sum]; unfold stepFillH; ring
  rw [hsub_eq, norm_mul, norm_neg, norm_div, Complex.norm_of_nonneg (torusSpatialWeight_pos H.L i j).le, Complex.norm_of_nonneg (Real.sqrt_nonneg T.t)]
  refine (mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => norm_sum_le _ _))
    (div_nonneg (torusSpatialWeight_pos H.L i j).le (Real.sqrt_nonneg T.t))).trans ?_
  simp_rw [Finset.mul_sum]; refine Finset.sum_le_sum fun δ hδ => Finset.sum_le_sum fun δ' hδ' => ?_
  have hd1 : ResetGeom.torusLinfDist H.L x (x + δ) ≤ (T.B_cap + 1) * T.R0 := by
    rw [torusLinfDist_add_right, ← torusLinfDist_add_right H.L 0 δ, zero_add]; exact (Finset.mem_filter.mp hδ).2
  have hd2 : ResetGeom.torusLinfDist H.L x (x + δ') ≤ (T.B_cap + 1) * T.R0 := by
    rw [torusLinfDist_add_right, ← torusLinfDist_add_right H.L 0 δ', zero_add]; exact (Finset.mem_filter.mp hδ').2
  have hw3 : torusSpatialWeight H.L i j ≤ (6 * ((B_cap + 1 : ℕ) : ℝ) * T.t ^ (-(Freedman.betaPar * Freedman.uPar))) *
      torusSpatialWeight H.L i (x + δ) * torusSpatialWeight H.L j (x + δ') := by
    have hsub1 := (torusSpatialWeight_submul H.L i (x + δ') j).trans
      (mul_le_mul_of_nonneg_right (torusSpatialWeight_submul H.L i (x + δ) (x + δ')) (torusSpatialWeight_pos H.L (x + δ') j).le)
    have hwdd : torusSpatialWeight H.L (x + δ) (x + δ') ≤ 6 * ((B_cap + 1 : ℕ) : ℝ) * T.t ^ (-(Freedman.betaPar * Freedman.uPar)) := by
      have := (hR0.2.2 x (x + δ) (x + δ') hd1 hd2).trans (mul_le_mul_of_nonneg_left hR0.2.1 (by positivity))
      push_cast at hB_cast ⊢; nlinarith [Real.rpow_pos_of_pos ht0 (-(Freedman.betaPar * Freedman.uPar))]
    rw [torusSpatialWeight_symm H.L j (x + δ')]
    have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hwdd (torusSpatialWeight_pos H.L i (x + δ)).le) (torusSpatialWeight_pos H.L (x + δ') j).le
    linarith
  rw [norm_mul, norm_mul, hsym_h (x + δ') j]
  have hpow_eq : T.t ^ (-(Freedman.betaPar * Freedman.uPar)) / Real.sqrt T.t = T.t ^ (-(1 / 2 : ℝ) - Freedman.betaPar * Freedman.uPar) := by
    rw [Real.sqrt_eq_rpow, div_eq_mul_inv, ← Real.rpow_neg ht0.le, ← Real.rpow_add ht0]; congr 1; ring
  refine (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hw3 (Real.sqrt_nonneg T.t)) (by positivity)).trans_eq ?_
  rw [← hpow_eq]; ring

private lemma step_W_mean_slot_le {A_pass C_pre : ℝ} {B_cap : ℕ} {T : TileConfig P H s l}
    (st0 : GlobalStageState H.L) (initSign : Torus3D H.L → Bool)
    {k : ℕ} (hk : k < T.numSlots) (hB : T.B_cap ≤ B_cap)
    {i j : Torus3D H.L} (ω : TileOmega P H T)
    (hstop : (runTilePrefix T st0 initSign A_pass k ω).stopped = false)
    (hpre : TilePrestateCond P H T A_pass C_pre (runTilePrefix T st0 initSign A_pass k ω))
    (hsm : TileStepSmallParams P H T C_pre)
    (hiA : i ∈ (runTilePrefix T st0 initSign A_pass k ω).curSt.activeSet)
    (hjA : j ∈ (runTilePrefix T st0 initSign A_pass k ω).curSt.activeSet)
    (idx : Fin (T.numSlots - k)) :
    let st := runTilePrefix T st0 initSign A_pass k ω
    let hlen := (runTilePrefix_remSlots_invariants T st0 initSign A_pass k ω).1 hstop hk.le
    let x := st.remSlots[idx.val]'(by rw [hlen]; exact idx.isLt)
    let C_d := 2 + C_pre + P.C_r
    let C₀ := max ((C_d + 2 * ((C_pre + P.C_r) / P.c_A) * C_d ^ 2) / P.c_A) (slotGammaMaxConst P.C_r P.c_A)
    let C₁c := 4 * (C_pre + 1 + 2 * P.C_r) / P.c_A
    let K := 4 * (C₁c + C₁c ^ 2 + 2 * C₀ + 4 * C₀ ^ 2)
    let m_ball : ℝ := (((2 * ((T.B_cap + 1) * T.R0) + 1) ^ 3 : ℕ) : ℝ)
    let Δ := fun ω' => (runTilePrefix T st0 initSign A_pass (k + 1) ω').recW i j - (runTilePrefix T st0 initSign A_pass k ω').recW i j
    ‖(2⁻¹ : ℝ) • ∑ ξ : Bool,
      ∑ u : (c : {c // c ∈ stepRestCoords T st0 initSign A_pass k hk ω}) → TileVal H.L T.numSlots T.U_phys (H.m - s) c.1,
        (∏ c, (tileP T).margin c.1 (u c)) • Δ (stepOverride T st0 initSign A_pass k hk ω idx ξ u)‖ ≤
      (Real.sqrt 2 * slotGammaMeanConst C_pre P.C_r P.c_A) *
        (torusSpatialWeight H.L i x * ‖tilePhysH T st i x‖ * Real.sqrt (‖tileDiagU T st x‖ ^ 2 + T.t)) *
        (torusSpatialWeight H.L j x * ‖tilePhysH T st j x‖) +
      (if ResetGeom.torusLinfDist H.L i x ≤ (T.B_cap + 1) * T.R0 ∨ ResetGeom.torusLinfDist H.L j x ≤ (T.B_cap + 1) * T.R0 then
        2 * slotGammaMaxConst P.C_r P.c_A * C_pre ^ 2 * T.t ^ (1 - 2 * Freedman.aPar) else 0) +
      (6 * ((B_cap + 1 : ℕ) : ℝ) * K * m_ball ^ 6 * T.t ^ (1 / 2 - 4 * Freedman.aPar - Freedman.betaPar * Freedman.uPar)) *
        ∑ δ ∈ cascadeDispBall T, ∑ δ' ∈ cascadeDispBall T,
          (torusSpatialWeight H.L i (x + δ) * ‖tilePhysH T st i (x + δ)‖) *
          (torusSpatialWeight H.L j (x + δ') * ‖tilePhysH T st j (x + δ')‖) := by
  intro st hlen x C_d C₀ C₁c K m_ball Δ
  have ht0 := T.t_pos; have hcA := P.hcA_pos
  have hCr : 0 < P.C_r := lt_of_lt_of_le P.hcr_pos P.hcr_le
  have hC0 : 0 < C_pre := lt_of_lt_of_le zero_lt_one hpre.hC_ge1
  have hgm_nn : 0 ≤ slotGammaMaxConst P.C_r P.c_A := le_trans (by norm_num) (le_max_left _ _)
  have hg1_nn : 0 ≤ slotGammaMeanConst C_pre P.C_r P.c_A := le_trans (by norm_num) (le_max_left _ _)
  have hC0_nn : 0 ≤ C₀ := le_trans (by positivity) (le_max_left _ _)
  have hx_rem : x ∈ st.remSlots := List.getElem_mem _
  set Srest := stepRestCoords T st0 initSign A_pass k hk ω
  set wt := fun u : (c : {c // c ∈ Srest}) → TileVal H.L T.numSlots T.U_phys (H.m - s) c.1 => ∏ c, (tileP T).margin c.1 (u c)
  have hwt_nn : ∀ u, 0 ≤ wt u := fun u => Finset.prod_nonneg fun c _ => (tileP T).margin_nonneg c.1 (u c)
  have hsym_h : ∀ a b, ‖tilePhysH T st a b‖ = ‖tilePhysH T st b a‖ := fun a b => by
    have := congrFun (congrFun (tilePrestate_physH_analytic_bounds hpre).1 b) a; rw [Matrix.transpose_apply] at this; rw [this]
  by_cases hx_act : x ∈ st.curSt.activeSet
  · have hx_nt : (st.curSt.site x).kind ≠ .terminal := (Finset.mem_filter.mp hx_act).2
    let ω' := fun ξ u => stepOverride T st0 initSign A_pass k hk ω idx ξ u
    let Δid : Bool → _ → ℂ := fun ξ u =>
      -(torusSpatialWeight H.L i j : ℂ) * (stepIdealC T st x ξ (ω' ξ u) 0 0 / (Real.sqrt T.t : ℂ)) * tilePhysH T st i x * tilePhysH T st x j
    have hsplit : (2⁻¹ : ℝ) • ∑ ξ : Bool, ∑ u, wt u • Δ (ω' ξ u) =
        ((2⁻¹ : ℝ) • ∑ ξ : Bool, ∑ u, wt u • Δid ξ u) + ((2⁻¹ : ℝ) • ∑ ξ : Bool, ∑ u, wt u • (Δ (ω' ξ u) - Δid ξ u)) := by
      rw [← smul_add, ← Finset.sum_add_distrib]; congr 1; refine Finset.sum_congr rfl fun ξ _ => ?_
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun u _ => by rw [← smul_add, add_sub_cancel]
    rw [hsplit]
    have hT1 : ‖(2⁻¹ : ℝ) • ∑ ξ : Bool, ∑ u, wt u • Δid ξ u‖ ≤
        (Real.sqrt 2 * slotGammaMeanConst C_pre P.C_r P.c_A) *
          (torusSpatialWeight H.L i x * ‖tilePhysH T st i x‖ * Real.sqrt (‖tileDiagU T st x‖ ^ 2 + T.t)) *
          (torusSpatialWeight H.L j x * ‖tilePhysH T st j x‖) := by
      have heq_id : ∀ ξ u, Δid ξ u = -(torusSpatialWeight H.L i j : ℂ) *
          ((slotGamma T st x ξ (omegaNextFlip T (ω' ξ u) x) / (Real.sqrt T.t : ℂ)) / (Real.sqrt T.t : ℂ)) *
          tilePhysH T st i x * tilePhysH T st x j := fun ξ u => by dsimp only [Δid]; unfold stepIdealC; simp [hx_nt]
      simp_rw [heq_id]
      have havg := avg_over_aux_and_rest_of_nextFlip T st0 initSign A_pass hk ω hstop hx_rem hx_act idx
        (fun ξ f => -(torusSpatialWeight H.L i j : ℂ) * ((slotGamma T st x ξ f / (Real.sqrt T.t : ℂ)) / (Real.sqrt T.t : ℂ)) *
          tilePhysH T st i x * tilePhysH T st x j)
      dsimp only [ω'] at *; rw [havg]
      have hfac : ((1 / 2 : ℝ) : ℝ) • ∑ ξ : Bool, ∑ f : Bool, Replay.flipStepWeight P.q s f •
          (-(torusSpatialWeight H.L i j : ℂ) * ((slotGamma T st x ξ f / (Real.sqrt T.t : ℂ)) / (Real.sqrt T.t : ℂ)) *
            tilePhysH T st i x * tilePhysH T st x j) =
          (-(torusSpatialWeight H.L i j : ℂ) * tilePhysH T st i x * tilePhysH T st x j / (T.t : ℂ)) *
          (((1 / 2 : ℝ) : ℂ) * ∑ ξ : Bool, ∑ f : Bool, ((Replay.flipStepWeight P.q s f : ℝ) : ℂ) * slotGamma T st x ξ f) := by
        have hsqt : (Real.sqrt T.t : ℂ) * (Real.sqrt T.t : ℂ) = (T.t : ℂ) := by rw [← Complex.ofReal_mul, Real.mul_self_sqrt ht0.le]
        simp_rw [Complex.real_smul, Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
        rw [div_div, hsqt]; ring
      rw [hfac, norm_mul, norm_div, norm_mul, norm_mul, norm_neg,
        Complex.norm_of_nonneg (torusSpatialWeight_pos H.L i j).le, Complex.norm_of_nonneg ht0.le]
      have hslot := (tile_single_slot_gamma_and_c_moments hpre hsm.ht_small hsm.ht_U hsm.ht_aux hsm.ht_sec hsm.hlam_r hx_rem hx_act).2.2.1
      have hU_sq2 : ‖tileDiagU T st x‖ + Real.sqrt T.t ≤ Real.sqrt 2 * Real.sqrt (‖tileDiagU T st x‖ ^ 2 + T.t) := by
        refine le_of_sq_le_sq ?_ (by positivity)
        rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sq_sqrt (by positivity)]
        nlinarith [sq_nonneg (‖tileDiagU T st x‖ - Real.sqrt T.t), Real.sq_sqrt ht0.le]
      have h1 : torusSpatialWeight H.L i j * ‖tilePhysH T st i x‖ * ‖tilePhysH T st x j‖ / T.t ≤
          (torusSpatialWeight H.L i x * ‖tilePhysH T st i x‖) * (torusSpatialWeight H.L j x * ‖tilePhysH T st j x‖) / T.t := by
        rw [hsym_h x j, torusSpatialWeight_symm H.L j x]
        have := mul_le_mul_of_nonneg_right (torusSpatialWeight_submul H.L i x j) (mul_nonneg (norm_nonneg (tilePhysH T st i x)) (norm_nonneg (tilePhysH T st j x)))
        exact div_le_div_of_nonneg_right (by linarith) ht0.le
      have h2 : ‖((1 / 2 : ℝ) : ℂ) * ∑ ξ : Bool, ∑ f : Bool, ((Replay.flipStepWeight P.q s f : ℝ) : ℂ) * slotGamma T st x ξ f‖ ≤
          slotGammaMeanConst C_pre P.C_r P.c_A * T.t * (Real.sqrt 2 * Real.sqrt (‖tileDiagU T st x‖ ^ 2 + T.t)) :=
        hslot.trans (mul_le_mul (mul_le_mul_of_nonneg_left (by nlinarith [P.hw_lt_quarter] : P.w * T.t ≤ T.t) hg1_nn) hU_sq2 (by positivity) (by positivity))
      exact (mul_le_mul h1 h2 (norm_nonneg _)
        (div_nonneg (mul_nonneg (mul_nonneg (torusSpatialWeight_pos H.L i x).le (norm_nonneg _))
          (mul_nonneg (torusSpatialWeight_pos H.L j x).le (norm_nonneg _))) ht0.le)).trans_eq (by field_simp [ht0.ne'])
    have hT2 : ‖(2⁻¹ : ℝ) • ∑ ξ : Bool, ∑ u, wt u • (Δ (ω' ξ u) - Δid ξ u)‖ ≤
        (if ResetGeom.torusLinfDist H.L i x ≤ (T.B_cap + 1) * T.R0 ∨ ResetGeom.torusLinfDist H.L j x ≤ (T.B_cap + 1) * T.R0 then
          2 * slotGammaMaxConst P.C_r P.c_A * C_pre ^ 2 * T.t ^ (1 - 2 * Freedman.aPar) else 0) +
        (6 * ((B_cap + 1 : ℕ) : ℝ) * K * m_ball ^ 6 * T.t ^ (1 / 2 - 4 * Freedman.aPar - Freedman.betaPar * Freedman.uPar)) *
          ∑ δ ∈ cascadeDispBall T, ∑ δ' ∈ cascadeDispBall T,
            (torusSpatialWeight H.L i (x + δ) * ‖tilePhysH T st i (x + δ)‖) *
            (torusSpatialWeight H.L j (x + δ') * ‖tilePhysH T st j (x + δ')‖) := by
      have hper_xi : ∀ ξ : Bool, ‖∑ u, wt u • (Δ (ω' ξ u) - Δid ξ u)‖ ≤
          (if ResetGeom.torusLinfDist H.L i x ≤ (T.B_cap + 1) * T.R0 ∨ ResetGeom.torusLinfDist H.L j x ≤ (T.B_cap + 1) * T.R0 then
            2 * slotGammaMaxConst P.C_r P.c_A * C_pre ^ 2 * T.t ^ (1 - 2 * Freedman.aPar) else 0) +
          (6 * ((B_cap + 1 : ℕ) : ℝ) * K * m_ball ^ 6 * T.t ^ (1 / 2 - 4 * Freedman.aPar - Freedman.betaPar * Freedman.uPar)) *
            ∑ δ ∈ cascadeDispBall T, ∑ δ' ∈ cascadeDispBall T,
              (torusSpatialWeight H.L i (x + δ) * ‖tilePhysH T st i (x + δ)‖) *
              (torusSpatialWeight H.L j (x + δ') * ‖tilePhysH T st j (x + δ')‖) := fun ξ => by
        have hpt_u : ∀ u, ‖Δ (ω' ξ u) - Δid ξ u‖ ≤
            (if (stepZdel T st x (ω' ξ u)).Nonempty ∧
                (ResetGeom.torusLinfDist H.L i x ≤ (T.B_cap + 1) * T.R0 ∨ ResetGeom.torusLinfDist H.L j x ≤ (T.B_cap + 1) * T.R0) then
              slotGammaMaxConst P.C_r P.c_A * C_pre ^ 2 else 0) +
            (6 * ((B_cap + 1 : ℕ) : ℝ) * T.t ^ (-(1 / 2 : ℝ) - Freedman.betaPar * Freedman.uPar)) *
              ∑ δ ∈ cascadeDispBall T, ∑ δ' ∈ cascadeDispBall T,
                ‖stepDispC T st x ξ (ω' ξ u) δ δ' - stepIdealC T st x ξ (ω' ξ u) δ δ'‖ *
                  (torusSpatialWeight H.L i (x + δ) * ‖tilePhysH T st i (x + δ)‖) *
                  (torusSpatialWeight H.L j (x + δ') * ‖tilePhysH T st j (x + δ')‖) := fun u => by
          have hdec := stepTileExec_step_decomp st0 initSign hk ω hstop hpre hsm idx ξ u
          have hpref := (runTilePrefix_stepOverride_eq T st0 initSign A_pass hk ω idx ξ u).1
          have hΔeq : Δ (ω' ξ u) = if i ∈ st.curSt.activeSet \ stepZdel T st x (ω' ξ u) ∧ j ∈ st.curSt.activeSet \ stepZdel T st x (ω' ξ u) then
              (torusSpatialWeight H.L i j : ℂ) * (stepFillH T st x ξ (ω' ξ u) i j / (Real.sqrt T.t : ℂ)) else 0 := by
            have h1 := hdec.2.2.2.1 i j; rw [hdec.1] at h1; dsimp only [Δ, ω']; rwa [hpref]
          rw [hΔeq]; by_cases hsurv : i ∈ st.curSt.activeSet \ stepZdel T st x (ω' ξ u) ∧ j ∈ st.curSt.activeSet \ stepZdel T st x (ω' ξ u)
          · rw [ite_eq_left hsurv]
            have h1 := step_W_fill_diff_norm_le hpre hB i j x ξ (ω' ξ u)
            have hnn : 0 ≤ (if (stepZdel T st x (ω' ξ u)).Nonempty ∧
                (ResetGeom.torusLinfDist H.L i x ≤ (T.B_cap + 1) * T.R0 ∨ ResetGeom.torusLinfDist H.L j x ≤ (T.B_cap + 1) * T.R0) then
                slotGammaMaxConst P.C_r P.c_A * C_pre ^ 2 else 0) := by split_ifs <;> positivity
            linarith
          · rw [ite_eq_right hsurv, zero_sub, norm_neg]
            have hZ_ij : i ∈ stepZdel T st x (ω' ξ u) ∨ j ∈ stepZdel T st x (ω' ξ u) := by
              rcases not_and_or.mp hsurv with h1 | h2
              · left; by_contra hni; exact h1 (Finset.mem_sdiff.mpr ⟨hiA, hni⟩)
              · right; by_contra hnj; exact h2 (Finset.mem_sdiff.mpr ⟨hjA, hnj⟩)
            have hcond : (stepZdel T st x (ω' ξ u)).Nonempty ∧
                (ResetGeom.torusLinfDist H.L i x ≤ (T.B_cap + 1) * T.R0 ∨ ResetGeom.torusLinfDist H.L j x ≤ (T.B_cap + 1) * T.R0) := by
              rcases hZ_ij with hiZ | hjZ
              · exact ⟨⟨i, hiZ⟩, Or.inl (by rw [torusLinfDist_symm]; exact hdec.2.2.1 i hiZ)⟩
              · exact ⟨⟨j, hjZ⟩, Or.inr (by rw [torusLinfDist_symm]; exact hdec.2.2.1 j hjZ)⟩
            rw [ite_eq_left hcond]
            have hΔid_le : ‖Δid ξ u‖ ≤ slotGammaMaxConst P.C_r P.c_A * C_pre ^ 2 := by
              have hγ := ((tile_single_slot_gamma_and_c_moments hpre hsm.ht_small hsm.ht_U hsm.ht_aux hsm.ht_sec hsm.hlam_r hx_rem hx_act).2.2.2.2.2.2.2.2.2.2.2.1 ξ (omegaNextFlip T (ω' ξ u) x)).trans
                (by simpa using mul_le_mul_of_nonneg_left (lam_le_one H) hgm_nn)
              have heq : Δid ξ u = -(torusSpatialWeight H.L i j : ℂ) * slotGamma T st x ξ (omegaNextFlip T (ω' ξ u) x) * (tilePhysW T st i x * tilePhysW T st x j) := by
                have hiA' : i ∈ st.curSt.activeSet := hiA; have hjA' : j ∈ st.curSt.activeSet := hjA
                dsimp only [Δid]; unfold stepIdealC; simp only [hx_nt, ↓reduceIte, tilePhysH, hiA', hjA', hx_act, and_self]
                have hsqt_ne : (Real.sqrt T.t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr ht0).ne'
                field_simp [hsqt_ne]
              rw [heq, norm_mul, norm_mul, norm_mul, norm_neg, Complex.norm_of_nonneg (torusSpatialWeight_pos H.L i j).le]
              have hwWW : torusSpatialWeight H.L i j * (‖tilePhysW T st i x‖ * ‖tilePhysW T st x j‖) ≤ C_pre ^ 2 := by
                have h1 := mul_le_mul_of_nonneg_right (torusSpatialWeight_submul H.L i x j) (mul_nonneg (norm_nonneg (tilePhysW T st i x)) (norm_nonneg (tilePhysW T st x j)))
                have h2 := mul_le_mul (hpre.hW_decay i hiA x hx_act) (hpre.hW_decay x hx_act j hjA)
                  (mul_nonneg (torusSpatialWeight_pos H.L x j).le (norm_nonneg _)) (by positivity); linarith
              have := mul_le_mul hγ hwWW (mul_nonneg (torusSpatialWeight_pos H.L i j).le (mul_nonneg (norm_nonneg _) (norm_nonneg _))) hgm_nn; linarith
            have hnn2 : 0 ≤ (6 * ((B_cap + 1 : ℕ) : ℝ) * T.t ^ (-(1 / 2 : ℝ) - Freedman.betaPar * Freedman.uPar)) *
                ∑ δ ∈ cascadeDispBall T, ∑ δ' ∈ cascadeDispBall T,
                  ‖stepDispC T st x ξ (ω' ξ u) δ δ' - stepIdealC T st x ξ (ω' ξ u) δ δ'‖ *
                    (torusSpatialWeight H.L i (x + δ) * ‖tilePhysH T st i (x + δ)‖) * (torusSpatialWeight H.L j (x + δ') * ‖tilePhysH T st j (x + δ')‖) :=
              mul_nonneg (by positivity) (Finset.sum_nonneg fun δ _ => Finset.sum_nonneg fun δ' _ =>
                mul_nonneg (mul_nonneg (norm_nonneg _) (mul_nonneg (torusSpatialWeight_pos H.L i (x + δ)).le (norm_nonneg _)))
                  (mul_nonneg (torusSpatialWeight_pos H.L j (x + δ')).le (norm_nonneg _)))
            linarith
        have htri : ‖∑ u, wt u • (Δ (ω' ξ u) - Δid ξ u)‖ ≤
            ∑ u, wt u * ((if (stepZdel T st x (ω' ξ u)).Nonempty ∧
                (ResetGeom.torusLinfDist H.L i x ≤ (T.B_cap + 1) * T.R0 ∨ ResetGeom.torusLinfDist H.L j x ≤ (T.B_cap + 1) * T.R0) then
              slotGammaMaxConst P.C_r P.c_A * C_pre ^ 2 else 0) +
            (6 * ((B_cap + 1 : ℕ) : ℝ) * T.t ^ (-(1 / 2 : ℝ) - Freedman.betaPar * Freedman.uPar)) *
              ∑ δ ∈ cascadeDispBall T, ∑ δ' ∈ cascadeDispBall T,
                ‖stepDispC T st x ξ (ω' ξ u) δ δ' - stepIdealC T st x ξ (ω' ξ u) δ δ'‖ *
                  (torusSpatialWeight H.L i (x + δ) * ‖tilePhysH T st i (x + δ)‖) *
                  (torusSpatialWeight H.L j (x + δ') * ‖tilePhysH T st j (x + δ')‖)) :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun u _ => by
            rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hwt_nn u)]
            exact mul_le_mul_of_nonneg_left (hpt_u u) (hwt_nn u))
        simp_rw [mul_add, Finset.sum_add_distrib] at htri
        have hA_le : ∑ u, wt u * (if (stepZdel T st x (ω' ξ u)).Nonempty ∧
              (ResetGeom.torusLinfDist H.L i x ≤ (T.B_cap + 1) * T.R0 ∨ ResetGeom.torusLinfDist H.L j x ≤ (T.B_cap + 1) * T.R0) then
              slotGammaMaxConst P.C_r P.c_A * C_pre ^ 2 else 0) ≤
            if ResetGeom.torusLinfDist H.L i x ≤ (T.B_cap + 1) * T.R0 ∨ ResetGeom.torusLinfDist H.L j x ≤ (T.B_cap + 1) * T.R0 then
              2 * slotGammaMaxConst P.C_r P.c_A * C_pre ^ 2 * T.t ^ (1 - 2 * Freedman.aPar) else 0 := by
          split_ifs with hnear
          · simp only [hnear, and_true, mul_ite, mul_zero]; rw [← Finset.sum_filter, ← Finset.sum_mul]
            have := mul_le_mul_of_nonneg_right (prob_stepZdel_nonempty_le T st0 initSign A_pass hk ω hstop hx_rem hx_act idx ξ) (by positivity : 0 ≤ slotGammaMaxConst P.C_r P.c_A * C_pre ^ 2); linarith
          · simp only [hnear, and_false, ↓reduceIte, mul_zero, Finset.sum_const_zero]; exact le_rfl
        have hB_le : ∑ u, wt u * ((6 * ((B_cap + 1 : ℕ) : ℝ) * T.t ^ (-(1 / 2 : ℝ) - Freedman.betaPar * Freedman.uPar)) *
              ∑ δ ∈ cascadeDispBall T, ∑ δ' ∈ cascadeDispBall T,
                ‖stepDispC T st x ξ (ω' ξ u) δ δ' - stepIdealC T st x ξ (ω' ξ u) δ δ'‖ *
                  (torusSpatialWeight H.L i (x + δ) * ‖tilePhysH T st i (x + δ)‖) * (torusSpatialWeight H.L j (x + δ') * ‖tilePhysH T st j (x + δ')‖)) ≤
            (6 * ((B_cap + 1 : ℕ) : ℝ) * K * m_ball ^ 6 * T.t ^ (1 / 2 - 4 * Freedman.aPar - Freedman.betaPar * Freedman.uPar)) *
              ∑ δ ∈ cascadeDispBall T, ∑ δ' ∈ cascadeDispBall T,
                (torusSpatialWeight H.L i (x + δ) * ‖tilePhysH T st i (x + δ)‖) * (torusSpatialWeight H.L j (x + δ') * ‖tilePhysH T st j (x + δ')‖) := by
          have hreord : ∑ u, wt u * ((6 * ((B_cap + 1 : ℕ) : ℝ) * T.t ^ (-(1 / 2 : ℝ) - Freedman.betaPar * Freedman.uPar)) *
                ∑ δ ∈ cascadeDispBall T, ∑ δ' ∈ cascadeDispBall T,
                  ‖stepDispC T st x ξ (ω' ξ u) δ δ' - stepIdealC T st x ξ (ω' ξ u) δ δ'‖ *
                    (torusSpatialWeight H.L i (x + δ) * ‖tilePhysH T st i (x + δ)‖) * (torusSpatialWeight H.L j (x + δ') * ‖tilePhysH T st j (x + δ')‖)) =
              (6 * ((B_cap + 1 : ℕ) : ℝ) * T.t ^ (-(1 / 2 : ℝ) - Freedman.betaPar * Freedman.uPar)) *
                ∑ δ ∈ cascadeDispBall T, ∑ δ' ∈ cascadeDispBall T,
                  (∑ u, wt u * ‖stepDispC T st x ξ (ω' ξ u) δ δ' - stepIdealC T st x ξ (ω' ξ u) δ δ'‖) *
                    ((torusSpatialWeight H.L i (x + δ) * ‖tilePhysH T st i (x + δ)‖) * (torusSpatialWeight H.L j (x + δ') * ‖tilePhysH T st j (x + δ')‖)) := by
            simp_rw [← mul_assoc, Finset.mul_sum]; rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun δ _ => ?_; rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun δ' _ => ?_; simp_rw [Finset.sum_mul, Finset.mul_sum]
            exact Finset.sum_congr rfl fun u _ => by ring
          rw [hreord]
          have hcm := tile_cascade_error_moments st0 initSign hk ω hstop hpre hsm.ht_small hsm.ht_U hsm.ht_aux hsm.ht_sec hsm.hlam_r hsm.hneum_casc hsm.hneum_ord hx_rem hx_act idx ξ
          have hpow_comb : T.t ^ (-(1 / 2 : ℝ) - Freedman.betaPar * Freedman.uPar) * T.t ^ (1 - 4 * Freedman.aPar) =
              T.t ^ (1 / 2 - 4 * Freedman.aPar - Freedman.betaPar * Freedman.uPar) := by rw [← Real.rpow_add ht0]; congr 1; ring
          have hsum_err : ∑ δ ∈ cascadeDispBall T, ∑ δ' ∈ cascadeDispBall T,
                (∑ u, wt u * ‖stepDispC T st x ξ (ω' ξ u) δ δ' - stepIdealC T st x ξ (ω' ξ u) δ δ'‖) *
                  ((torusSpatialWeight H.L i (x + δ) * ‖tilePhysH T st i (x + δ)‖) * (torusSpatialWeight H.L j (x + δ') * ‖tilePhysH T st j (x + δ')‖)) ≤
              (K * m_ball ^ 6 * T.t ^ (1 - 4 * Freedman.aPar)) *
                ∑ δ ∈ cascadeDispBall T, ∑ δ' ∈ cascadeDispBall T,
                  (torusSpatialWeight H.L i (x + δ) * ‖tilePhysH T st i (x + δ)‖) * (torusSpatialWeight H.L j (x + δ') * ‖tilePhysH T st j (x + δ')‖) := by
            simp_rw [Finset.mul_sum]; exact Finset.sum_le_sum fun δ _ => Finset.sum_le_sum fun δ' _ =>
              mul_le_mul_of_nonneg_right (hcm δ δ' δ δ').1
                (mul_nonneg (mul_nonneg (torusSpatialWeight_pos H.L i (x + δ)).le (norm_nonneg _))
                  (mul_nonneg (torusSpatialWeight_pos H.L j (x + δ')).le (norm_nonneg _)))
          exact (mul_le_mul_of_nonneg_left hsum_err (by positivity)).trans_eq (by rw [← hpow_comb]; ring)
        linarith
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2⁻¹)]
      have htri := (norm_sum_le Finset.univ _).trans (Finset.sum_le_sum fun ξ (_ : ξ ∈ Finset.univ) => hper_xi ξ)
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_bool, nsmul_eq_mul] at htri
      rw [Nat.cast_ofNat] at htri; have := mul_le_mul_of_nonneg_left htri (by norm_num : (0 : ℝ) ≤ 2⁻¹); linarith
    exact (norm_add_le _ _).trans (by linarith [hT1, hT2])
  · have ht : (st.curSt.site x).kind = .terminal := by by_contra h; exact hx_act (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    have h0 : ∀ ξ u, Δ (stepOverride T st0 initSign A_pass k hk ω idx ξ u) = 0 := fun ξ u => by
      have hdec := stepTileExec_step_decomp st0 initSign hk ω hstop hpre hsm idx ξ u
      have hpref := (runTilePrefix_stepOverride_eq T st0 initSign A_pass hk ω idx ξ u).1
      have hfill0 : stepFillH T st x ξ (stepOverride T st0 initSign A_pass k hk ω idx ξ u) i j = 0 := by unfold stepFillH; simp [stepDispC, ht]
      dsimp only [Δ]; rw [hpref, hdec.2.2.2.1 i j, hfill0]; simp
    simp_rw [h0, smul_zero, Finset.sum_const_zero, smul_zero, norm_zero]
    exact add_nonneg (add_nonneg (mul_nonneg (mul_nonneg (by positivity)
        (mul_nonneg (mul_nonneg (torusSpatialWeight_pos H.L i x).le (norm_nonneg _)) (Real.sqrt_nonneg _)))
        (mul_nonneg (torusSpatialWeight_pos H.L j x).le (norm_nonneg _))) (by split_ifs <;> positivity))
      (mul_nonneg (by positivity) (Finset.sum_nonneg fun δ _ => Finset.sum_nonneg fun δ' _ =>
        mul_nonneg (mul_nonneg (torusSpatialWeight_pos H.L i (x + δ)).le (norm_nonneg _))
          (mul_nonneg (torusSpatialWeight_pos H.L j (x + δ')).le (norm_nonneg _))))

private lemma step_W_mean_sum_le {A_pass C_pre : ℝ} {B_cap : ℕ} {T : TileConfig P H s l}
    (st0 : GlobalStageState H.L) (initSign : Torus3D H.L → Bool)
    {k : ℕ} (hk : k < T.numSlots) (hB : T.B_cap ≤ B_cap) (hC_ge1 : 1 ≤ C_pre)
    {i j : Torus3D H.L} (hi : i ∈ T.Q_test) (ω : TileOmega P H T)
    (hstop : (runTilePrefix T st0 initSign A_pass k ω).stopped = false)
    (hpre : TilePrestateCond P H T A_pass C_pre (runTilePrefix T st0 initSign A_pass k ω))
    (hfar : let st := runTilePrefix T st0 initSign A_pass k ω
      ∀ a ∈ st.curSt.activeSet, ∑ x ∈ st.curSt.activeSet.filter (fun x => T.t ^ (-3 : ℝ) < (ResetGeom.torusLinfDist H.L a x : ℝ)),
        (torusSpatialWeight H.L a x) ^ 2 * ‖tilePhysH T st a x‖ ^ 2 ≤ P.C_A ^ 2 * T.t ^ 4)
    (hsm : TileStepSmallParams P H T C_pre) :
    let Δ := fun ω' => (runTilePrefix T st0 initSign A_pass (k + 1) ω').recW i j - (runTilePrefix T st0 initSign A_pass k ω').recW i j
    ‖∑ idx : Fin (T.numSlots - k), (2⁻¹ : ℝ) • ∑ ξ : Bool,
      ∑ u : (c : {c // c ∈ stepRestCoords T st0 initSign A_pass k hk ω}) → TileVal H.L T.numSlots T.U_phys (H.m - s) c.1,
        (∏ c, (tileP T).margin c.1 (u c)) • Δ (stepOverride T st0 initSign A_pass k hk ω idx ξ u)‖ ≤
      constMeanW B_cap C_pre P.c_r P.C_r P.c_A P.C_A * T.t ^ (2 * Freedman.sPar) := by
  intro Δ
  have ht0 := T.t_pos; have ht1 := T.t_le_one; have hcA := P.hcA_pos
  have hCA : 0 < P.C_A := lt_of_lt_of_le hcA P.hcA_le
  have hCr : 0 < P.C_r := lt_of_lt_of_le P.hcr_pos P.hcr_le
  have hC0 : 0 < C_pre := by linarith
  have hgm_nn : 0 ≤ slotGammaMaxConst P.C_r P.c_A := le_trans (by norm_num) (le_max_left _ _)
  have hg1_nn : 0 ≤ slotGammaMeanConst C_pre P.C_r P.c_A := le_trans (by norm_num) (le_max_left _ _)
  have hB_cast : ((T.B_cap + 1 : ℕ) : ℝ) ≤ ((B_cap + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ hB
  set st := runTilePrefix T st0 initSign A_pass k ω
  have hinv := runTilePrefix_remSlots_invariants T st0 initSign A_pass k ω
  have hlen : st.remSlots.length = T.numSlots - k := hinv.1 hstop hk.le
  have hnd : st.remSlots.Nodup := hinv.2
  by_cases hijA : i ∈ st.curSt.activeSet ∧ j ∈ st.curSt.activeSet
  · rcases hijA with ⟨hiA, hjA⟩
    have hwi := tilePrestate_wtd_h_moments hpre hfar hiA
    have hwj := tilePrestate_wtd_h_moments hpre hfar hjA
    set C_col := physColConst C_pre P.c_r P.C_r P.c_A P.C_A
    set C_2 := 4 * C_col ^ 2 + P.C_A ^ 2
    set C_S := 4 * (4 + C_pre ^ 4 + C_col ^ 2) + P.C_A ^ 2 * (C_pre ^ 2 + 1)
    set C_d := 2 + C_pre + P.C_r
    set C₀ := max ((C_d + 2 * ((C_pre + P.C_r) / P.c_A) * C_d ^ 2) / P.c_A) (slotGammaMaxConst P.C_r P.c_A)
    set C₁c := 4 * (C_pre + 1 + 2 * P.C_r) / P.c_A
    set K := 4 * (C₁c + C₁c ^ 2 + 2 * C₀ + 4 * C₀ ^ 2)
    set m_ball : ℝ := (((2 * ((T.B_cap + 1) * T.R0) + 1) ^ 3 : ℕ) : ℝ)
    have hC0_nn : 0 ≤ C₀ := le_trans (by positivity) (le_max_left _ _)
    have hm_ball_B : m_ball ≤ (5 * ((B_cap + 1 : ℕ) : ℝ)) ^ 3 * T.t ^ (-(3 * Freedman.uPar)) :=
      (m_ball_rpow_le T).trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (by push_cast at hB_cast ⊢; linarith) 3) (Real.rpow_nonneg ht0.le _))
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun idx _ => step_W_mean_slot_le st0 initSign hk hB ω hstop hpre hsm hiA hjA idx).trans ?_)
    have hrem_rew := sum_remSlots_idx_eq st.remSlots hnd hlen (fun x =>
      (Real.sqrt 2 * slotGammaMeanConst C_pre P.C_r P.c_A) *
        (torusSpatialWeight H.L i x * ‖tilePhysH T st i x‖ * Real.sqrt (‖tileDiagU T st x‖ ^ 2 + T.t)) *
        (torusSpatialWeight H.L j x * ‖tilePhysH T st j x‖) +
      (if ResetGeom.torusLinfDist H.L i x ≤ (T.B_cap + 1) * T.R0 ∨ ResetGeom.torusLinfDist H.L j x ≤ (T.B_cap + 1) * T.R0 then
        2 * slotGammaMaxConst P.C_r P.c_A * C_pre ^ 2 * T.t ^ (1 - 2 * Freedman.aPar) else 0) +
      (6 * ((B_cap + 1 : ℕ) : ℝ) * K * m_ball ^ 6 * T.t ^ (1 / 2 - 4 * Freedman.aPar - Freedman.betaPar * Freedman.uPar)) *
        ∑ δ ∈ cascadeDispBall T, ∑ δ' ∈ cascadeDispBall T,
          (torusSpatialWeight H.L i (x + δ) * ‖tilePhysH T st i (x + δ)‖) *
          (torusSpatialWeight H.L j (x + δ') * ‖tilePhysH T st j (x + δ')‖))
    rw [hrem_rew]
    refine (Finset.sum_le_univ_sum_of_nonneg fun x => add_nonneg (add_nonneg (mul_nonneg (mul_nonneg (by positivity)
        (mul_nonneg (mul_nonneg (torusSpatialWeight_pos H.L i x).le (norm_nonneg _)) (Real.sqrt_nonneg _)))
        (mul_nonneg (torusSpatialWeight_pos H.L j x).le (norm_nonneg _))) (by split_ifs <;> positivity))
      (mul_nonneg (by positivity) (Finset.sum_nonneg fun δ _ => Finset.sum_nonneg fun δ' _ =>
        mul_nonneg (mul_nonneg (torusSpatialWeight_pos H.L i (x + δ)).le (norm_nonneg _))
          (mul_nonneg (torusSpatialWeight_pos H.L j (x + δ')).le (norm_nonneg _))))).trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hB1_bd : ∑ x : Torus3D H.L, (Real.sqrt 2 * slotGammaMeanConst C_pre P.C_r P.c_A) *
          (torusSpatialWeight H.L i x * ‖tilePhysH T st i x‖ * Real.sqrt (‖tileDiagU T st x‖ ^ 2 + T.t)) *
          (torusSpatialWeight H.L j x * ‖tilePhysH T st j x‖) ≤
        (Real.sqrt 2 * slotGammaMeanConst C_pre P.C_r P.c_A * Real.sqrt (C_S * C_2)) * T.t ^ (2 * Freedman.sPar) := by
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Torus3D H.L))
        (fun x => torusSpatialWeight H.L i x * ‖tilePhysH T st i x‖ * Real.sqrt (‖tileDiagU T st x‖ ^ 2 + T.t))
        (fun x => torusSpatialWeight H.L j x * ‖tilePhysH T st j x‖)
      have hsq1 : ∑ x : Torus3D H.L, (torusSpatialWeight H.L i x * ‖tilePhysH T st i x‖ * Real.sqrt (‖tileDiagU T st x‖ ^ 2 + T.t)) ^ 2 ≤
          C_S * T.t ^ (Freedman.deltaPar / 2 - 6 * Freedman.betaPar) := by
        convert hwi.2.2 hi using 1; exact Finset.sum_congr rfl fun x _ => by rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
      have hsq2 : ∑ x : Torus3D H.L, (torusSpatialWeight H.L j x * ‖tilePhysH T st j x‖) ^ 2 ≤ C_2 * T.t ^ (-(6 * Freedman.betaPar)) := by simpa [mul_pow] using hwj.1
      have hsum_le : ∑ x : Torus3D H.L,
          (torusSpatialWeight H.L i x * ‖tilePhysH T st i x‖ * Real.sqrt (‖tileDiagU T st x‖ ^ 2 + T.t)) *
          (torusSpatialWeight H.L j x * ‖tilePhysH T st j x‖) ≤ Real.sqrt (C_S * C_2) * T.t ^ (2 * Freedman.sPar) := by
        refine le_of_sq_le_sq ?_ (by positivity)
        calc _ ≤ (C_S * T.t ^ (Freedman.deltaPar / 2 - 6 * Freedman.betaPar)) * (C_2 * T.t ^ (-(6 * Freedman.betaPar))) :=
              hcs.trans (mul_le_mul hsq1 hsq2 (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity))
          _ = (C_S * C_2) * T.t ^ (Freedman.deltaPar / 2 - 12 * Freedman.betaPar) := by
              rw [show C_S * T.t ^ (Freedman.deltaPar / 2 - 6 * Freedman.betaPar) * (C_2 * T.t ^ (-(6 * Freedman.betaPar))) =
                (C_S * C_2) * (T.t ^ (Freedman.deltaPar / 2 - 6 * Freedman.betaPar) * T.t ^ (-(6 * Freedman.betaPar))) by ring, ← Real.rpow_add ht0]; congr 2; ring
          _ ≤ (C_S * C_2) * T.t ^ (4 * Freedman.sPar) := mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_exponent_ge ht0 ht1 (by unfold Freedman.deltaPar Freedman.betaPar Freedman.sPar; norm_num)) (by positivity)
          _ = (Real.sqrt (C_S * C_2) * T.t ^ (2 * Freedman.sPar)) ^ 2 := by
              rw [mul_pow, Real.sq_sqrt (by positivity), ← Real.rpow_natCast (T.t ^ (2 * Freedman.sPar)) 2, ← Real.rpow_mul ht0.le]; congr 2; push_cast; ring
      calc ∑ x : Torus3D H.L, (Real.sqrt 2 * slotGammaMeanConst C_pre P.C_r P.c_A) *
              (torusSpatialWeight H.L i x * ‖tilePhysH T st i x‖ * Real.sqrt (‖tileDiagU T st x‖ ^ 2 + T.t)) *
              (torusSpatialWeight H.L j x * ‖tilePhysH T st j x‖)
          = (Real.sqrt 2 * slotGammaMeanConst C_pre P.C_r P.c_A) *
              ∑ x : Torus3D H.L, (torusSpatialWeight H.L i x * ‖tilePhysH T st i x‖ * Real.sqrt (‖tileDiagU T st x‖ ^ 2 + T.t)) *
                (torusSpatialWeight H.L j x * ‖tilePhysH T st j x‖) := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
        _ ≤ _ := (mul_le_mul_of_nonneg_left hsum_le (by positivity)).trans_eq (by ring)
    have hB2_bd : ∑ x : Torus3D H.L, (if ResetGeom.torusLinfDist H.L i x ≤ (T.B_cap + 1) * T.R0 ∨ ResetGeom.torusLinfDist H.L j x ≤ (T.B_cap + 1) * T.R0 then
          2 * slotGammaMaxConst P.C_r P.c_A * C_pre ^ 2 * T.t ^ (1 - 2 * Freedman.aPar) else 0) ≤
        4 * slotGammaMaxConst P.C_r P.c_A * C_pre ^ 2 * (5 * ((B_cap + 1 : ℕ) : ℝ)) ^ 3 * T.t ^ (2 * Freedman.sPar) := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      have hcard : ((Finset.univ.filter fun x : Torus3D H.L =>
          ResetGeom.torusLinfDist H.L i x ≤ (T.B_cap + 1) * T.R0 ∨ ResetGeom.torusLinfDist H.L j x ≤ (T.B_cap + 1) * T.R0).card : ℝ) ≤ 2 * m_ball := by
        have hsub : (Finset.univ.filter fun x : Torus3D H.L =>
            ResetGeom.torusLinfDist H.L i x ≤ (T.B_cap + 1) * T.R0 ∨ ResetGeom.torusLinfDist H.L j x ≤ (T.B_cap + 1) * T.R0) ⊆
            (Finset.univ.filter fun x => ResetGeom.torusLinfDist H.L i x ≤ (T.B_cap + 1) * T.R0) ∪
            (Finset.univ.filter fun x => ResetGeom.torusLinfDist H.L j x ≤ (T.B_cap + 1) * T.R0) := fun x hx => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at hx ⊢; exact hx
        have hc := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
        have hc1 := card_torusLinfBall_le H.L i ((T.B_cap + 1) * T.R0)
        have hc2 := card_torusLinfBall_le H.L j ((T.B_cap + 1) * T.R0)
        have : (Finset.univ.filter fun x : Torus3D H.L =>
            ResetGeom.torusLinfDist H.L i x ≤ (T.B_cap + 1) * T.R0 ∨ ResetGeom.torusLinfDist H.L j x ≤ (T.B_cap + 1) * T.R0).card ≤
            2 * (2 * ((T.B_cap + 1) * T.R0) + 1) ^ 3 := by omega
        dsimp only [m_ball]; exact_mod_cast this
      have hpow : T.t ^ (-(3 * Freedman.uPar)) * T.t ^ (1 - 2 * Freedman.aPar) ≤ T.t ^ (2 * Freedman.sPar) := by
        rw [← Real.rpow_add ht0]; exact Real.rpow_le_rpow_of_exponent_ge ht0 ht1 (by unfold Freedman.uPar Freedman.aPar Freedman.sPar; norm_num)
      calc _ ≤ (2 * ((5 * ((B_cap + 1 : ℕ) : ℝ)) ^ 3 * T.t ^ (-(3 * Freedman.uPar)))) *
            (2 * slotGammaMaxConst P.C_r P.c_A * C_pre ^ 2 * T.t ^ (1 - 2 * Freedman.aPar)) :=
            mul_le_mul_of_nonneg_right (hcard.trans (mul_le_mul_of_nonneg_left hm_ball_B (by norm_num))) (by positivity)
        _ = 4 * slotGammaMaxConst P.C_r P.c_A * C_pre ^ 2 * (5 * ((B_cap + 1 : ℕ) : ℝ)) ^ 3 *
            (T.t ^ (-(3 * Freedman.uPar)) * T.t ^ (1 - 2 * Freedman.aPar)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hpow (by positivity)
    have hB3_bd : (6 * ((B_cap + 1 : ℕ) : ℝ) * K * m_ball ^ 6 * T.t ^ (1 / 2 - 4 * Freedman.aPar - Freedman.betaPar * Freedman.uPar)) *
          ∑ x : Torus3D H.L, ∑ δ ∈ cascadeDispBall T, ∑ δ' ∈ cascadeDispBall T,
            (torusSpatialWeight H.L i (x + δ) * ‖tilePhysH T st i (x + δ)‖) * (torusSpatialWeight H.L j (x + δ') * ‖tilePhysH T st j (x + δ')‖) ≤
        6 * ((B_cap + 1 : ℕ) : ℝ) * K * (5 * ((B_cap + 1 : ℕ) : ℝ)) ^ 24 * C_2 * T.t ^ (2 * Freedman.sPar) := by
      have hpair : ∀ δ δ' : Torus3D H.L, ∑ x : Torus3D H.L,
          (torusSpatialWeight H.L i (x + δ) * ‖tilePhysH T st i (x + δ)‖) * (torusSpatialWeight H.L j (x + δ') * ‖tilePhysH T st j (x + δ')‖) ≤
          C_2 * T.t ^ (-(6 * Freedman.betaPar)) := fun δ δ' => by
        have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Torus3D H.L))
          (fun x => torusSpatialWeight H.L i (x + δ) * ‖tilePhysH T st i (x + δ)‖) (fun x => torusSpatialWeight H.L j (x + δ') * ‖tilePhysH T st j (x + δ')‖)
        have hs1 : ∑ x : Torus3D H.L, (torusSpatialWeight H.L i (x + δ) * ‖tilePhysH T st i (x + δ)‖) ^ 2 ≤ C_2 * T.t ^ (-(6 * Freedman.betaPar)) := by
          rw [sum_torus_add_right δ (fun y => (torusSpatialWeight H.L i y * ‖tilePhysH T st i y‖) ^ 2)]; simpa [mul_pow] using hwi.1
        have hs2 : ∑ x : Torus3D H.L, (torusSpatialWeight H.L j (x + δ') * ‖tilePhysH T st j (x + δ')‖) ^ 2 ≤ C_2 * T.t ^ (-(6 * Freedman.betaPar)) := by
          rw [sum_torus_add_right δ' (fun y => (torusSpatialWeight H.L j y * ‖tilePhysH T st j y‖) ^ 2)]; simpa [mul_pow] using hwj.1
        refine le_of_sq_le_sq ?_ (by positivity)
        rw [sq (C_2 * T.t ^ (-(6 * Freedman.betaPar)))]
        exact hcs.trans (mul_le_mul hs1 hs2 (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity))
      have hswap : ∑ x : Torus3D H.L, ∑ δ ∈ cascadeDispBall T, ∑ δ' ∈ cascadeDispBall T,
            (torusSpatialWeight H.L i (x + δ) * ‖tilePhysH T st i (x + δ)‖) * (torusSpatialWeight H.L j (x + δ') * ‖tilePhysH T st j (x + δ')‖) ≤
          m_ball ^ 2 * (C_2 * T.t ^ (-(6 * Freedman.betaPar))) := by
        have hcb : ((cascadeDispBall T).card : ℝ) ≤ m_ball := by dsimp only [m_ball]; exact_mod_cast card_cascadeDispBall_le T
        rw [Finset.sum_comm]
        calc _ ≤ ∑ _δ ∈ cascadeDispBall T, (m_ball * (C_2 * T.t ^ (-(6 * Freedman.betaPar)))) := Finset.sum_le_sum fun δ _ => by
              rw [Finset.sum_comm]; exact (Finset.sum_le_sum fun δ' _ => hpair δ δ').trans (by
                rw [Finset.sum_const, nsmul_eq_mul]; exact mul_le_mul_of_nonneg_right hcb (by positivity))
          _ = ((cascadeDispBall T).card : ℝ) * (m_ball * (C_2 * T.t ^ (-(6 * Freedman.betaPar)))) := by simp
          _ ≤ m_ball * (m_ball * (C_2 * T.t ^ (-(6 * Freedman.betaPar)))) := mul_le_mul_of_nonneg_right hcb (by positivity)
          _ = _ := by ring
      have hm8 : m_ball ^ 8 ≤ (5 * ((B_cap + 1 : ℕ) : ℝ)) ^ 24 * T.t ^ (-(24 * Freedman.uPar)) := by
        have h := pow_le_pow_left₀ (by positivity) hm_ball_B 8
        rw [mul_pow, ← pow_mul, ← Real.rpow_natCast (T.t ^ (-(3 * Freedman.uPar))) 8, ← Real.rpow_mul ht0.le] at h; convert h using 3; push_cast; ring
      have hpow : T.t ^ (-(24 * Freedman.uPar)) * T.t ^ (1 / 2 - 4 * Freedman.aPar - Freedman.betaPar * Freedman.uPar) * T.t ^ (-(6 * Freedman.betaPar)) ≤ T.t ^ (2 * Freedman.sPar) := by
        rw [← Real.rpow_add ht0, ← Real.rpow_add ht0]; exact Real.rpow_le_rpow_of_exponent_ge ht0 ht1 (by unfold Freedman.uPar Freedman.aPar Freedman.betaPar Freedman.sPar; norm_num)
      calc _ ≤ (6 * ((B_cap + 1 : ℕ) : ℝ) * K * m_ball ^ 6 * T.t ^ (1 / 2 - 4 * Freedman.aPar - Freedman.betaPar * Freedman.uPar)) *
            (m_ball ^ 2 * (C_2 * T.t ^ (-(6 * Freedman.betaPar)))) := mul_le_mul_of_nonneg_left hswap (by positivity)
        _ = 6 * ((B_cap + 1 : ℕ) : ℝ) * K * C_2 * m_ball ^ 8 *
            (T.t ^ (1 / 2 - 4 * Freedman.aPar - Freedman.betaPar * Freedman.uPar) * T.t ^ (-(6 * Freedman.betaPar))) := by ring
        _ ≤ 6 * ((B_cap + 1 : ℕ) : ℝ) * K * C_2 * ((5 * ((B_cap + 1 : ℕ) : ℝ)) ^ 24 * T.t ^ (-(24 * Freedman.uPar))) *
            (T.t ^ (1 / 2 - 4 * Freedman.aPar - Freedman.betaPar * Freedman.uPar) * T.t ^ (-(6 * Freedman.betaPar))) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm8 (by positivity)) (by positivity)
        _ = 6 * ((B_cap + 1 : ℕ) : ℝ) * K * (5 * ((B_cap + 1 : ℕ) : ℝ)) ^ 24 * C_2 *
            (T.t ^ (-(24 * Freedman.uPar)) * T.t ^ (1 / 2 - 4 * Freedman.aPar - Freedman.betaPar * Freedman.uPar) * T.t ^ (-(6 * Freedman.betaPar))) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hpow (by positivity)
    unfold constMeanW; dsimp only
    change _ ≤ (Real.sqrt 2 * slotGammaMeanConst C_pre P.C_r P.c_A * Real.sqrt (C_S * C_2) +
      4 * slotGammaMaxConst P.C_r P.c_A * C_pre ^ 2 * (5 * ((B_cap + 1 : ℕ) : ℝ)) ^ 3 +
      6 * ((B_cap + 1 : ℕ) : ℝ) * K * (5 * ((B_cap + 1 : ℕ) : ℝ)) ^ 24 * C_2) * T.t ^ (2 * Freedman.sPar)
    linarith
  · have h0 : ∀ idx ξ u, Δ (stepOverride T st0 initSign A_pass k hk ω idx ξ u) = 0 := fun idx ξ u => by
      have hdec := stepTileExec_step_decomp st0 initSign hk ω hstop hpre hsm idx ξ u
      have hpref := (runTilePrefix_stepOverride_eq T st0 initSign A_pass hk ω idx ξ u).1
      dsimp only [Δ]; rw [hpref, hdec.2.2.2.1 i j, hdec.1]
      have hna : ¬(i ∈ st.curSt.activeSet \ stepZdel T st (st.remSlots[idx.val]'(by rw [hlen]; exact idx.isLt)) (stepOverride T st0 initSign A_pass k hk ω idx ξ u) ∧
          j ∈ st.curSt.activeSet \ stepZdel T st (st.remSlots[idx.val]'(by rw [hlen]; exact idx.isLt)) (stepOverride T st0 initSign A_pass k hk ω idx ξ u)) := fun h =>
        hijA ⟨(Finset.mem_sdiff.mp h.1).1, (Finset.mem_sdiff.mp h.2).1⟩
      rw [ite_eq_right hna]
    simp_rw [h0, smul_zero, Finset.sum_const_zero, smul_zero, Finset.sum_const_zero, norm_zero]
    exact mul_nonneg (constW_pos B_cap hC_ge1 P.hcr_pos hCr hcA hCA).2.1.le (Real.rpow_nonneg ht0.le _)

private lemma step_W_var_slot_le {A_pass C_pre : ℝ} {B_cap : ℕ} {T : TileConfig P H s l}
    (st0 : GlobalStageState H.L) (initSign : Torus3D H.L → Bool)
    {k : ℕ} (hk : k < T.numSlots) (hB : T.B_cap ≤ B_cap)
    (i j : Torus3D H.L) (ω : TileOmega P H T)
    (hstop : (runTilePrefix T st0 initSign A_pass k ω).stopped = false)
    (hpre : TilePrestateCond P H T A_pass C_pre (runTilePrefix T st0 initSign A_pass k ω))
    (hsm : TileStepSmallParams P H T C_pre)
    (idx : Fin (T.numSlots - k)) :
    let st := runTilePrefix T st0 initSign A_pass k ω
    let hlen := (runTilePrefix_remSlots_invariants T st0 initSign A_pass k ω).1 hstop hk.le
    let x := st.remSlots[idx.val]'(by rw [hlen]; exact idx.isLt)
    let C_d := 2 + C_pre + P.C_r
    let C₀ := max ((C_d + 2 * ((C_pre + P.C_r) / P.c_A) * C_d ^ 2) / P.c_A) (slotGammaMaxConst P.C_r P.c_A)
    let C₁c := 4 * (C_pre + 1 + 2 * P.C_r) / P.c_A
    let K := 4 * (C₁c + C₁c ^ 2 + 2 * C₀ + 4 * C₀ ^ 2)
    let m_ball : ℝ := (((2 * ((T.B_cap + 1) * T.R0) + 1) ^ 3 : ℕ) : ℝ)
    let Δ := fun ω' => (runTilePrefix T st0 initSign A_pass (k + 1) ω').recW i j - (runTilePrefix T st0 initSign A_pass k ω').recW i j
    (2⁻¹ : ℝ) • ∑ ξ : Bool,
      ∑ u : (c : {c // c ∈ stepRestCoords T st0 initSign A_pass k hk ω}) → TileVal H.L T.numSlots T.U_phys (H.m - s) c.1,
        (∏ c, (tileP T).margin c.1 (u c)) • ‖Δ (stepOverride T st0 initSign A_pass k hk ω idx ξ u)‖ ^ 2 ≤
      (4 / T.t) * (torusSpatialWeight H.L i x ^ 2 * ‖tilePhysH T st i x‖ ^ 2) * (torusSpatialWeight H.L j x ^ 2 * ‖tilePhysH T st j x‖ ^ 2) +
      (72 * ((B_cap + 1 : ℕ) : ℝ) ^ 2 * K * m_ball ^ 8 * T.t ^ (-(4 * Freedman.aPar) - 2 * Freedman.betaPar * Freedman.uPar)) *
        ∑ δ ∈ cascadeDispBall T, ∑ δ' ∈ cascadeDispBall T,
          (torusSpatialWeight H.L i (x + δ) ^ 2 * ‖tilePhysH T st i (x + δ)‖ ^ 2) *
          (torusSpatialWeight H.L j (x + δ') ^ 2 * ‖tilePhysH T st j (x + δ')‖ ^ 2) := by
  intro st hlen x C_d C₀ C₁c K m_ball Δ
  have ht0 := T.t_pos; have hcA := P.hcA_pos
  have hCr : 0 < P.C_r := lt_of_lt_of_le P.hcr_pos P.hcr_le
  have hC0 : 0 < C_pre := lt_of_lt_of_le zero_lt_one hpre.hC_ge1
  have hC0_nn : 0 ≤ C₀ := le_trans (by positivity) (le_max_left _ _)
  have hx_rem : x ∈ st.remSlots := List.getElem_mem _
  set Srest := stepRestCoords T st0 initSign A_pass k hk ω
  set wt := fun u : (c : {c // c ∈ Srest}) → TileVal H.L T.numSlots T.U_phys (H.m - s) c.1 => ∏ c, (tileP T).margin c.1 (u c)
  have hwt_nn : ∀ u, 0 ≤ wt u := fun u => Finset.prod_nonneg fun c _ => (tileP T).margin_nonneg c.1 (u c)
  have hsym_h : ∀ a b, ‖tilePhysH T st a b‖ = ‖tilePhysH T st b a‖ := fun a b => by
    have := congrFun (congrFun (tilePrestate_physH_analytic_bounds hpre).1 b) a; rw [Matrix.transpose_apply] at this; rw [this]
  by_cases hx_act : x ∈ st.curSt.activeSet
  · have hx_nt : (st.curSt.site x).kind ≠ .terminal := (Finset.mem_filter.mp hx_act).2
    let ω' := fun ξ u => stepOverride T st0 initSign A_pass k hk ω idx ξ u
    have hpt_sq : ∀ ξ u, ‖Δ (ω' ξ u)‖ ^ 2 ≤
        2 * (‖slotGamma T st x ξ (omegaNextFlip T (ω' ξ u) x)‖ ^ 2 / T.t ^ 2) *
          (torusSpatialWeight H.L i x ^ 2 * ‖tilePhysH T st i x‖ ^ 2) * (torusSpatialWeight H.L j x ^ 2 * ‖tilePhysH T st j x‖ ^ 2) +
        (72 * ((B_cap + 1 : ℕ) : ℝ) ^ 2 * m_ball ^ 2 * T.t ^ (-(1 : ℝ) - 2 * Freedman.betaPar * Freedman.uPar)) *
          ∑ δ ∈ cascadeDispBall T, ∑ δ' ∈ cascadeDispBall T,
            ‖stepDispC T st x ξ (ω' ξ u) δ δ' - stepIdealC T st x ξ (ω' ξ u) δ δ'‖ ^ 2 *
              (torusSpatialWeight H.L i (x + δ) ^ 2 * ‖tilePhysH T st i (x + δ)‖ ^ 2) *
              (torusSpatialWeight H.L j (x + δ') ^ 2 * ‖tilePhysH T st j (x + δ')‖ ^ 2) := fun ξ u => by
      have hdec := stepTileExec_step_decomp st0 initSign hk ω hstop hpre hsm idx ξ u
      have hpref := (runTilePrefix_stepOverride_eq T st0 initSign A_pass hk ω idx ξ u).1
      have hΔle : ‖Δ (ω' ξ u)‖ ≤ torusSpatialWeight H.L i j * ‖stepFillH T st x ξ (ω' ξ u) i j / (Real.sqrt T.t : ℂ)‖ := by
        dsimp only [Δ, ω']; rw [hpref, hdec.2.2.2.1 i j]; split_ifs
        · rw [norm_mul, Complex.norm_of_nonneg (torusSpatialWeight_pos H.L i j).le]
        · rw [norm_zero]; exact mul_nonneg (torusSpatialWeight_pos H.L i j).le (norm_nonneg _)
      let A0 : ℂ := -(torusSpatialWeight H.L i j : ℂ) * (stepIdealC T st x ξ (ω' ξ u) 0 0 / (Real.sqrt T.t : ℂ)) * tilePhysH T st i x * tilePhysH T st x j
      let B0 : ℂ := (torusSpatialWeight H.L i j : ℂ) * (stepFillH T st x ξ (ω' ξ u) i j / (Real.sqrt T.t : ℂ)) - A0
      have h2 := (TrialConc.norm_add_sq_and_pow_four_le A0 B0).1
      rw [add_sub_cancel, norm_mul, Complex.norm_of_nonneg (torusSpatialWeight_pos H.L i j).le] at h2
      have hΔ2 : ‖Δ (ω' ξ u)‖ ^ 2 ≤ 2 * ‖A0‖ ^ 2 + 2 * ‖B0‖ ^ 2 := (pow_le_pow_left₀ (norm_nonneg _) hΔle 2).trans h2
      have hA0_le : ‖A0‖ ^ 2 ≤ (‖slotGamma T st x ξ (omegaNextFlip T (ω' ξ u) x)‖ ^ 2 / T.t ^ 2) *
          (torusSpatialWeight H.L i x ^ 2 * ‖tilePhysH T st i x‖ ^ 2) * (torusSpatialWeight H.L j x ^ 2 * ‖tilePhysH T st j x‖ ^ 2) := by
        have hAeq : ‖A0‖ = torusSpatialWeight H.L i j * (‖slotGamma T st x ξ (omegaNextFlip T (ω' ξ u) x)‖ / T.t) * ‖tilePhysH T st i x‖ * ‖tilePhysH T st x j‖ := by
          dsimp only [A0]; unfold stepIdealC; simp only [hx_nt, and_self, ↓reduceIte]
          rw [norm_mul, norm_mul, norm_mul, norm_neg, norm_div, norm_div, Complex.norm_of_nonneg (torusSpatialWeight_pos H.L i j).le,
            Complex.norm_of_nonneg (Real.sqrt_nonneg T.t), div_div, Real.mul_self_sqrt ht0.le]
        rw [hAeq, hsym_h x j]
        have hsub := torusSpatialWeight_submul H.L i x j; rw [torusSpatialWeight_symm H.L x j] at hsub
        have hsq := pow_le_pow_left₀ (torusSpatialWeight_pos H.L i j).le hsub 2
        rw [mul_pow, mul_pow, mul_pow, div_pow]
        have := mul_le_mul_of_nonneg_right hsq (by positivity : 0 ≤ (‖slotGamma T st x ξ (omegaNextFlip T (ω' ξ u) x)‖ ^ 2 / T.t ^ 2) * ‖tilePhysH T st i x‖ ^ 2 * ‖tilePhysH T st j x‖ ^ 2)
        linarith
      have hB0_le : ‖B0‖ ^ 2 ≤ (36 * ((B_cap + 1 : ℕ) : ℝ) ^ 2 * m_ball ^ 2 * T.t ^ (-(1 : ℝ) - 2 * Freedman.betaPar * Freedman.uPar)) *
          ∑ δ ∈ cascadeDispBall T, ∑ δ' ∈ cascadeDispBall T,
            ‖stepDispC T st x ξ (ω' ξ u) δ δ' - stepIdealC T st x ξ (ω' ξ u) δ δ'‖ ^ 2 *
              (torusSpatialWeight H.L i (x + δ) ^ 2 * ‖tilePhysH T st i (x + δ)‖ ^ 2) *
              (torusSpatialWeight H.L j (x + δ') ^ 2 * ‖tilePhysH T st j (x + δ')‖ ^ 2) := by
        have hB_norm := step_W_fill_diff_norm_le hpre hB i j x ξ (ω' ξ u)
        have hcs_b := Finset.sum_mul_sq_le_sq_mul_sq ((cascadeDispBall T) ×ˢ (cascadeDispBall T))
          (fun _ => (1 : ℝ)) (fun p => ‖stepDispC T st x ξ (ω' ξ u) p.1 p.2 - stepIdealC T st x ξ (ω' ξ u) p.1 p.2‖ *
            (torusSpatialWeight H.L i (x + p.1) * ‖tilePhysH T st i (x + p.1)‖) * (torusSpatialWeight H.L j (x + p.2) * ‖tilePhysH T st j (x + p.2)‖))
        simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs_b
        rw [Finset.card_product, Finset.sum_product, Finset.sum_product] at hcs_b
        have hc2 : (((cascadeDispBall T).card * (cascadeDispBall T).card : ℕ) : ℝ) ≤ m_ball ^ 2 := by
          push_cast; rw [sq]; have hc : ((cascadeDispBall T).card : ℝ) ≤ m_ball := by dsimp only [m_ball]; exact_mod_cast card_cascadeDispBall_le T
          exact mul_le_mul hc hc (Nat.cast_nonneg _) (by positivity)
        have hcs2 : (∑ δ ∈ cascadeDispBall T, ∑ δ' ∈ cascadeDispBall T,
              ‖stepDispC T st x ξ (ω' ξ u) δ δ' - stepIdealC T st x ξ (ω' ξ u) δ δ'‖ *
                (torusSpatialWeight H.L i (x + δ) * ‖tilePhysH T st i (x + δ)‖) *
                (torusSpatialWeight H.L j (x + δ') * ‖tilePhysH T st j (x + δ')‖)) ^ 2 ≤
            m_ball ^ 2 * ∑ δ ∈ cascadeDispBall T, ∑ δ' ∈ cascadeDispBall T,
              ‖stepDispC T st x ξ (ω' ξ u) δ δ' - stepIdealC T st x ξ (ω' ξ u) δ δ'‖ ^ 2 *
                (torusSpatialWeight H.L i (x + δ) ^ 2 * ‖tilePhysH T st i (x + δ)‖ ^ 2) *
                (torusSpatialWeight H.L j (x + δ') ^ 2 * ‖tilePhysH T st j (x + δ')‖ ^ 2) :=
          hcs_b.trans (mul_le_mul hc2 (le_of_eq (Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring))
            (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity))
        have hsq := ((pow_le_pow_left₀ (norm_nonneg _) hB_norm 2).trans_eq (mul_pow _ _ 2)).trans (mul_le_mul_of_nonneg_left hcs2 (sq_nonneg _))
        have htp : (T.t ^ (-(1 / 2 : ℝ) - Freedman.betaPar * Freedman.uPar)) ^ 2 = T.t ^ (-(1 : ℝ) - 2 * Freedman.betaPar * Freedman.uPar) := by
          rw [← Real.rpow_natCast (T.t ^ _) 2, ← Real.rpow_mul ht0.le]; congr 1; push_cast; ring
        exact hsq.trans_eq (by rw [mul_pow, mul_pow, htp]; ring)
      linarith
    have havg_le : (2⁻¹ : ℝ) • ∑ ξ : Bool, ∑ u, wt u • ‖Δ (ω' ξ u)‖ ^ 2 ≤
        ((2⁻¹ : ℝ) • ∑ ξ : Bool, ∑ u, wt u • (2 * (‖slotGamma T st x ξ (omegaNextFlip T (ω' ξ u) x)‖ ^ 2 / T.t ^ 2) *
          (torusSpatialWeight H.L i x ^ 2 * ‖tilePhysH T st i x‖ ^ 2) * (torusSpatialWeight H.L j x ^ 2 * ‖tilePhysH T st j x‖ ^ 2))) +
        ((2⁻¹ : ℝ) • ∑ ξ : Bool, ∑ u, wt u • ((72 * ((B_cap + 1 : ℕ) : ℝ) ^ 2 * m_ball ^ 2 * T.t ^ (-(1 : ℝ) - 2 * Freedman.betaPar * Freedman.uPar)) *
          ∑ δ ∈ cascadeDispBall T, ∑ δ' ∈ cascadeDispBall T,
            ‖stepDispC T st x ξ (ω' ξ u) δ δ' - stepIdealC T st x ξ (ω' ξ u) δ δ'‖ ^ 2 *
              (torusSpatialWeight H.L i (x + δ) ^ 2 * ‖tilePhysH T st i (x + δ)‖ ^ 2) *
              (torusSpatialWeight H.L j (x + δ') ^ 2 * ‖tilePhysH T st j (x + δ')‖ ^ 2))) := by
      rw [← smul_add, ← Finset.sum_add_distrib]
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ξ _ => ?_) (by norm_num)
      rw [← Finset.sum_add_distrib]; exact Finset.sum_le_sum fun u _ => by simp only [smul_eq_mul, ← mul_add]; exact mul_le_mul_of_nonneg_left (hpt_sq ξ u) (hwt_nn u)
    have hV1 : (2⁻¹ : ℝ) • ∑ ξ : Bool, ∑ u, wt u • (2 * (‖slotGamma T st x ξ (omegaNextFlip T (ω' ξ u) x)‖ ^ 2 / T.t ^ 2) *
          (torusSpatialWeight H.L i x ^ 2 * ‖tilePhysH T st i x‖ ^ 2) * (torusSpatialWeight H.L j x ^ 2 * ‖tilePhysH T st j x‖ ^ 2)) ≤
        (4 / T.t) * (torusSpatialWeight H.L i x ^ 2 * ‖tilePhysH T st i x‖ ^ 2) * (torusSpatialWeight H.L j x ^ 2 * ‖tilePhysH T st j x‖ ^ 2) := by
      have havg := avg_over_aux_and_rest_of_nextFlip T st0 initSign A_pass hk ω hstop hx_rem hx_act idx
        (fun ξ f => 2 * (‖slotGamma T st x ξ f‖ ^ 2 / T.t ^ 2) *
          (torusSpatialWeight H.L i x ^ 2 * ‖tilePhysH T st i x‖ ^ 2) * (torusSpatialWeight H.L j x ^ 2 * ‖tilePhysH T st j x‖ ^ 2))
      dsimp only [ω'] at *; rw [havg]
      have hfac : (1 / 2 : ℝ) • ∑ ξ : Bool, ∑ f : Bool, Replay.flipStepWeight P.q s f •
          (2 * (‖slotGamma T st x ξ f‖ ^ 2 / T.t ^ 2) * (torusSpatialWeight H.L i x ^ 2 * ‖tilePhysH T st i x‖ ^ 2) *
            (torusSpatialWeight H.L j x ^ 2 * ‖tilePhysH T st j x‖ ^ 2)) =
          (2 / T.t ^ 2) * ((1 / 2 : ℝ) * ∑ ξ : Bool, ∑ f : Bool, Replay.flipStepWeight P.q s f * ‖slotGamma T st x ξ f‖ ^ 2) *
            (torusSpatialWeight H.L i x ^ 2 * ‖tilePhysH T st i x‖ ^ 2) * (torusSpatialWeight H.L j x ^ 2 * ‖tilePhysH T st j x‖ ^ 2) := by
        simp only [smul_eq_mul, Finset.mul_sum, Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
      rw [hfac]
      have hslot2 := (tile_single_slot_gamma_and_c_moments hpre hsm.ht_small hsm.ht_U hsm.ht_aux hsm.ht_sec hsm.hlam_r hx_rem hx_act).2.2.2.2.2.1
      have hcoef : (2 / T.t ^ 2) * ((1 / 2 : ℝ) * ∑ ξ : Bool, ∑ f : Bool, Replay.flipStepWeight P.q s f * ‖slotGamma T st x ξ f‖ ^ 2) ≤ 4 / T.t :=
        (mul_le_mul_of_nonneg_left (hslot2.trans (by nlinarith [P.hw_lt_quarter] : 2 * P.w * T.t ≤ 2 * T.t)) (by positivity)).trans_eq (by field_simp [ht0.ne']; ring)
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcoef (by positivity)) (by positivity)
    have hV2 : (2⁻¹ : ℝ) • ∑ ξ : Bool, ∑ u, wt u • ((72 * ((B_cap + 1 : ℕ) : ℝ) ^ 2 * m_ball ^ 2 * T.t ^ (-(1 : ℝ) - 2 * Freedman.betaPar * Freedman.uPar)) *
          ∑ δ ∈ cascadeDispBall T, ∑ δ' ∈ cascadeDispBall T,
            ‖stepDispC T st x ξ (ω' ξ u) δ δ' - stepIdealC T st x ξ (ω' ξ u) δ δ'‖ ^ 2 *
              (torusSpatialWeight H.L i (x + δ) ^ 2 * ‖tilePhysH T st i (x + δ)‖ ^ 2) *
              (torusSpatialWeight H.L j (x + δ') ^ 2 * ‖tilePhysH T st j (x + δ')‖ ^ 2)) ≤
        (72 * ((B_cap + 1 : ℕ) : ℝ) ^ 2 * K * m_ball ^ 8 * T.t ^ (-(4 * Freedman.aPar) - 2 * Freedman.betaPar * Freedman.uPar)) *
          ∑ δ ∈ cascadeDispBall T, ∑ δ' ∈ cascadeDispBall T,
            (torusSpatialWeight H.L i (x + δ) ^ 2 * ‖tilePhysH T st i (x + δ)‖ ^ 2) *
            (torusSpatialWeight H.L j (x + δ') ^ 2 * ‖tilePhysH T st j (x + δ')‖ ^ 2) := by
      have hper : ∀ ξ : Bool, ∑ u, wt u • ((72 * ((B_cap + 1 : ℕ) : ℝ) ^ 2 * m_ball ^ 2 * T.t ^ (-(1 : ℝ) - 2 * Freedman.betaPar * Freedman.uPar)) *
            ∑ δ ∈ cascadeDispBall T, ∑ δ' ∈ cascadeDispBall T,
              ‖stepDispC T st x ξ (ω' ξ u) δ δ' - stepIdealC T st x ξ (ω' ξ u) δ δ'‖ ^ 2 *
                (torusSpatialWeight H.L i (x + δ) ^ 2 * ‖tilePhysH T st i (x + δ)‖ ^ 2) *
                (torusSpatialWeight H.L j (x + δ') ^ 2 * ‖tilePhysH T st j (x + δ')‖ ^ 2)) ≤
          (72 * ((B_cap + 1 : ℕ) : ℝ) ^ 2 * K * m_ball ^ 8 * T.t ^ (-(4 * Freedman.aPar) - 2 * Freedman.betaPar * Freedman.uPar)) *
            ∑ δ ∈ cascadeDispBall T, ∑ δ' ∈ cascadeDispBall T,
              (torusSpatialWeight H.L i (x + δ) ^ 2 * ‖tilePhysH T st i (x + δ)‖ ^ 2) *
              (torusSpatialWeight H.L j (x + δ') ^ 2 * ‖tilePhysH T st j (x + δ')‖ ^ 2) := fun ξ => by
        have hreord : ∑ u, wt u • ((72 * ((B_cap + 1 : ℕ) : ℝ) ^ 2 * m_ball ^ 2 * T.t ^ (-(1 : ℝ) - 2 * Freedman.betaPar * Freedman.uPar)) *
              ∑ δ ∈ cascadeDispBall T, ∑ δ' ∈ cascadeDispBall T,
                ‖stepDispC T st x ξ (ω' ξ u) δ δ' - stepIdealC T st x ξ (ω' ξ u) δ δ'‖ ^ 2 *
                  (torusSpatialWeight H.L i (x + δ) ^ 2 * ‖tilePhysH T st i (x + δ)‖ ^ 2) *
                  (torusSpatialWeight H.L j (x + δ') ^ 2 * ‖tilePhysH T st j (x + δ')‖ ^ 2)) =
            (72 * ((B_cap + 1 : ℕ) : ℝ) ^ 2 * m_ball ^ 2 * T.t ^ (-(1 : ℝ) - 2 * Freedman.betaPar * Freedman.uPar)) *
              ∑ δ ∈ cascadeDispBall T, ∑ δ' ∈ cascadeDispBall T,
                (∑ u, wt u * ‖stepDispC T st x ξ (ω' ξ u) δ δ' - stepIdealC T st x ξ (ω' ξ u) δ δ'‖ ^ 2) *
                  ((torusSpatialWeight H.L i (x + δ) ^ 2 * ‖tilePhysH T st i (x + δ)‖ ^ 2) *
                   (torusSpatialWeight H.L j (x + δ') ^ 2 * ‖tilePhysH T st j (x + δ')‖ ^ 2)) := by
          simp_rw [smul_eq_mul, ← mul_assoc, Finset.mul_sum]; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun δ _ => ?_; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun δ' _ => ?_; simp_rw [Finset.sum_mul, Finset.mul_sum]
          exact Finset.sum_congr rfl fun u _ => by ring
        rw [hreord]
        have hcm := tile_cascade_error_moments st0 initSign hk ω hstop hpre hsm.ht_small hsm.ht_U hsm.ht_aux hsm.ht_sec hsm.hlam_r hsm.hneum_casc hsm.hneum_ord hx_rem hx_act idx ξ
        have hpow_comb : T.t ^ (-(1 : ℝ) - 2 * Freedman.betaPar * Freedman.uPar) * T.t ^ (1 - 4 * Freedman.aPar) =
            T.t ^ (-(4 * Freedman.aPar) - 2 * Freedman.betaPar * Freedman.uPar) := by rw [← Real.rpow_add ht0]; congr 1; ring
        have hsum_err : ∑ δ ∈ cascadeDispBall T, ∑ δ' ∈ cascadeDispBall T,
              (∑ u, wt u * ‖stepDispC T st x ξ (ω' ξ u) δ δ' - stepIdealC T st x ξ (ω' ξ u) δ δ'‖ ^ 2) *
                ((torusSpatialWeight H.L i (x + δ) ^ 2 * ‖tilePhysH T st i (x + δ)‖ ^ 2) *
                 (torusSpatialWeight H.L j (x + δ') ^ 2 * ‖tilePhysH T st j (x + δ')‖ ^ 2)) ≤
            (K * m_ball ^ 6 * T.t ^ (1 - 4 * Freedman.aPar)) *
              ∑ δ ∈ cascadeDispBall T, ∑ δ' ∈ cascadeDispBall T,
                (torusSpatialWeight H.L i (x + δ) ^ 2 * ‖tilePhysH T st i (x + δ)‖ ^ 2) *
                (torusSpatialWeight H.L j (x + δ') ^ 2 * ‖tilePhysH T st j (x + δ')‖ ^ 2) := by
          simp_rw [Finset.mul_sum]; exact Finset.sum_le_sum fun δ _ => Finset.sum_le_sum fun δ' _ => mul_le_mul_of_nonneg_right (hcm δ δ' δ δ').2.1 (by positivity)
        exact (mul_le_mul_of_nonneg_left hsum_err (by positivity)).trans_eq (by rw [← hpow_comb]; ring)
      have hs := Finset.sum_le_sum fun ξ (_ : ξ ∈ Finset.univ) => hper ξ
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_bool, nsmul_eq_mul] at hs
      simp only [smul_eq_mul] at hs ⊢; rw [Nat.cast_ofNat] at hs
      have := mul_le_mul_of_nonneg_left hs (by norm_num : (0 : ℝ) ≤ 2⁻¹); linarith
    simp only [smul_eq_mul] at havg_le hV1 hV2 ⊢; linarith
  · have ht : (st.curSt.site x).kind = .terminal := by by_contra h; exact hx_act (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    have h0 : ∀ ξ u, Δ (stepOverride T st0 initSign A_pass k hk ω idx ξ u) = 0 := fun ξ u => by
      have hdec := stepTileExec_step_decomp st0 initSign hk ω hstop hpre hsm idx ξ u
      have hpref := (runTilePrefix_stepOverride_eq T st0 initSign A_pass hk ω idx ξ u).1
      have hfill0 : stepFillH T st x ξ (stepOverride T st0 initSign A_pass k hk ω idx ξ u) i j = 0 := by unfold stepFillH; simp [stepDispC, ht]
      dsimp only [Δ]; rw [hpref, hdec.2.2.2.1 i j, hfill0]; simp
    simp_rw [h0, norm_zero, zero_pow two_ne_zero, smul_zero, Finset.sum_const_zero, smul_zero]
    exact add_nonneg (by positivity) (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity))

private lemma step_W_var_sum_le {A_pass C_pre : ℝ} {B_cap : ℕ} {T : TileConfig P H s l}
    (st0 : GlobalStageState H.L) (initSign : Torus3D H.L → Bool)
    {k : ℕ} (hk : k < T.numSlots) (hB : T.B_cap ≤ B_cap) (hC_ge1 : 1 ≤ C_pre)
    (i j : Torus3D H.L) (ω : TileOmega P H T)
    (hstop : (runTilePrefix T st0 initSign A_pass k ω).stopped = false)
    (hpre : TilePrestateCond P H T A_pass C_pre (runTilePrefix T st0 initSign A_pass k ω))
    (hfar : let st := runTilePrefix T st0 initSign A_pass k ω
      ∀ a ∈ st.curSt.activeSet, ∑ x ∈ st.curSt.activeSet.filter (fun x => T.t ^ (-3 : ℝ) < (ResetGeom.torusLinfDist H.L a x : ℝ)),
        (torusSpatialWeight H.L a x) ^ 2 * ‖tilePhysH T st a x‖ ^ 2 ≤ P.C_A ^ 2 * T.t ^ 4)
    (hsm : TileStepSmallParams P H T C_pre) :
    let Δ := fun ω' => (runTilePrefix T st0 initSign A_pass (k + 1) ω').recW i j - (runTilePrefix T st0 initSign A_pass k ω').recW i j
    ‖∑ idx : Fin (T.numSlots - k), (2⁻¹ : ℝ) • ∑ ξ : Bool,
      ∑ u : (c : {c // c ∈ stepRestCoords T st0 initSign A_pass k hk ω}) → TileVal H.L T.numSlots T.U_phys (H.m - s) c.1,
        (∏ c, (tileP T).margin c.1 (u c)) • ‖Δ (stepOverride T st0 initSign A_pass k hk ω idx ξ u)‖ ^ 2‖ ≤
      constVarW B_cap C_pre P.C_r P.c_A P.C_A * T.t ^ (3 * Freedman.sPar) := by
  intro Δ
  have ht0 := T.t_pos; have ht1 := T.t_le_one; have hcA := P.hcA_pos
  have hCA : 0 < P.C_A := lt_of_lt_of_le hcA P.hcA_le
  have hCr : 0 < P.C_r := lt_of_lt_of_le P.hcr_pos P.hcr_le
  have hC0 : 0 < C_pre := by linarith
  have hB_cast : ((T.B_cap + 1 : ℕ) : ℝ) ≤ ((B_cap + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ hB
  set st := runTilePrefix T st0 initSign A_pass k ω
  have hinv := runTilePrefix_remSlots_invariants T st0 initSign A_pass k ω
  have hlen : st.remSlots.length = T.numSlots - k := hinv.1 hstop hk.le
  have hnd : st.remSlots.Nodup := hinv.2
  set Srest := stepRestCoords T st0 initSign A_pass k hk ω
  set wt := fun u : (c : {c // c ∈ Srest}) → TileVal H.L T.numSlots T.U_phys (H.m - s) c.1 => ∏ c, (tileP T).margin c.1 (u c)
  have hwt_nn : ∀ u, 0 ≤ wt u := fun u => Finset.prod_nonneg fun c _ => (tileP T).margin_nonneg c.1 (u c)
  rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => smul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun u _ => smul_nonneg (hwt_nn u) (sq_nonneg _)))]
  by_cases hijA : i ∈ st.curSt.activeSet ∧ j ∈ st.curSt.activeSet
  · rcases hijA with ⟨hiA, hjA⟩
    have hwi := tilePrestate_wtd_h_moments hpre hfar hiA
    have hwj := tilePrestate_wtd_h_moments hpre hfar hjA
    set C_4 := 16 * (C_pre + C_pre ^ 4) + P.C_A ^ 4
    set C_d := 2 + C_pre + P.C_r
    set C₀ := max ((C_d + 2 * ((C_pre + P.C_r) / P.c_A) * C_d ^ 2) / P.c_A) (slotGammaMaxConst P.C_r P.c_A)
    set C₁c := 4 * (C_pre + 1 + 2 * P.C_r) / P.c_A
    set K := 4 * (C₁c + C₁c ^ 2 + 2 * C₀ + 4 * C₀ ^ 2)
    set m_ball : ℝ := (((2 * ((T.B_cap + 1) * T.R0) + 1) ^ 3 : ℕ) : ℝ)
    have hC0_nn : 0 ≤ C₀ := le_trans (by positivity) (le_max_left _ _)
    have hm_ball_B : m_ball ≤ (5 * ((B_cap + 1 : ℕ) : ℝ)) ^ 3 * T.t ^ (-(3 * Freedman.uPar)) :=
      (m_ball_rpow_le T).trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (by push_cast at hB_cast ⊢; linarith) 3) (Real.rpow_nonneg ht0.le _))
    refine (Finset.sum_le_sum fun idx _ => step_W_var_slot_le st0 initSign hk hB i j ω hstop hpre hsm idx).trans ?_
    have hrem_rew := sum_remSlots_idx_eq st.remSlots hnd hlen (fun x =>
      (4 / T.t) * (torusSpatialWeight H.L i x ^ 2 * ‖tilePhysH T st i x‖ ^ 2) * (torusSpatialWeight H.L j x ^ 2 * ‖tilePhysH T st j x‖ ^ 2) +
      (72 * ((B_cap + 1 : ℕ) : ℝ) ^ 2 * K * m_ball ^ 8 * T.t ^ (-(4 * Freedman.aPar) - 2 * Freedman.betaPar * Freedman.uPar)) *
        ∑ δ ∈ cascadeDispBall T, ∑ δ' ∈ cascadeDispBall T,
          (torusSpatialWeight H.L i (x + δ) ^ 2 * ‖tilePhysH T st i (x + δ)‖ ^ 2) *
          (torusSpatialWeight H.L j (x + δ') ^ 2 * ‖tilePhysH T st j (x + δ')‖ ^ 2))
    rw [hrem_rew]
    refine (Finset.sum_le_univ_sum_of_nonneg fun x => add_nonneg (by positivity)
      (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity))).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    have hpull1 : ∑ x : Torus3D H.L, (4 / T.t) * (torusSpatialWeight H.L i x ^ 2 * ‖tilePhysH T st i x‖ ^ 2) *
          (torusSpatialWeight H.L j x ^ 2 * ‖tilePhysH T st j x‖ ^ 2) =
        (4 / T.t) * ∑ x : Torus3D H.L, (torusSpatialWeight H.L i x ^ 2 * ‖tilePhysH T st i x‖ ^ 2) *
          (torusSpatialWeight H.L j x ^ 2 * ‖tilePhysH T st j x‖ ^ 2) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
    rw [hpull1]
    have hcs4 : ∀ δ δ' : Torus3D H.L, ∑ x : Torus3D H.L,
        (torusSpatialWeight H.L i (x + δ) ^ 2 * ‖tilePhysH T st i (x + δ)‖ ^ 2) *
        (torusSpatialWeight H.L j (x + δ') ^ 2 * ‖tilePhysH T st j (x + δ')‖ ^ 2) ≤
        C_4 * T.t ^ (1 + Freedman.deltaPar - 12 * Freedman.betaPar) := fun δ δ' => by
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Torus3D H.L))
        (fun x => torusSpatialWeight H.L i (x + δ) ^ 2 * ‖tilePhysH T st i (x + δ)‖ ^ 2)
        (fun x => torusSpatialWeight H.L j (x + δ') ^ 2 * ‖tilePhysH T st j (x + δ')‖ ^ 2)
      have hs1 : ∑ x : Torus3D H.L, (torusSpatialWeight H.L i (x + δ) ^ 2 * ‖tilePhysH T st i (x + δ)‖ ^ 2) ^ 2 ≤
          C_4 * T.t ^ (1 + Freedman.deltaPar - 12 * Freedman.betaPar) := by
        rw [sum_torus_add_right δ (fun y => (torusSpatialWeight H.L i y ^ 2 * ‖tilePhysH T st i y‖ ^ 2) ^ 2)]
        convert hwi.2.1 using 1; exact Finset.sum_congr rfl fun _ _ => by ring
      have hs2 : ∑ x : Torus3D H.L, (torusSpatialWeight H.L j (x + δ') ^ 2 * ‖tilePhysH T st j (x + δ')‖ ^ 2) ^ 2 ≤
          C_4 * T.t ^ (1 + Freedman.deltaPar - 12 * Freedman.betaPar) := by
        rw [sum_torus_add_right δ' (fun y => (torusSpatialWeight H.L j y ^ 2 * ‖tilePhysH T st j y‖ ^ 2) ^ 2)]
        convert hwj.2.1 using 1; exact Finset.sum_congr rfl fun _ _ => by ring
      refine le_of_sq_le_sq ?_ (by positivity)
      rw [sq (C_4 * T.t ^ (1 + Freedman.deltaPar - 12 * Freedman.betaPar))]
      exact hcs.trans (mul_le_mul hs1 hs2 (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity))
    have hV1_tot : (4 / T.t) * ∑ x : Torus3D H.L, (torusSpatialWeight H.L i x ^ 2 * ‖tilePhysH T st i x‖ ^ 2) *
          (torusSpatialWeight H.L j x ^ 2 * ‖tilePhysH T st j x‖ ^ 2) ≤ 4 * C_4 * T.t ^ (3 * Freedman.sPar) := by
      have h0 := hcs4 0 0; simp only [add_zero] at h0
      have hpow : T.t ^ (1 + Freedman.deltaPar - 12 * Freedman.betaPar) / T.t ≤ T.t ^ (3 * Freedman.sPar) := by
        rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add ht0]
        exact Real.rpow_le_rpow_of_exponent_ge ht0 ht1 (by unfold Freedman.deltaPar Freedman.betaPar Freedman.sPar; norm_num)
      calc _ ≤ (4 / T.t) * (C_4 * T.t ^ (1 + Freedman.deltaPar - 12 * Freedman.betaPar)) := mul_le_mul_of_nonneg_left h0 (by positivity)
        _ = 4 * C_4 * (T.t ^ (1 + Freedman.deltaPar - 12 * Freedman.betaPar) / T.t) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hpow (by positivity)
    have hV2_tot : (72 * ((B_cap + 1 : ℕ) : ℝ) ^ 2 * K * m_ball ^ 8 * T.t ^ (-(4 * Freedman.aPar) - 2 * Freedman.betaPar * Freedman.uPar)) *
          ∑ x : Torus3D H.L, ∑ δ ∈ cascadeDispBall T, ∑ δ' ∈ cascadeDispBall T,
            (torusSpatialWeight H.L i (x + δ) ^ 2 * ‖tilePhysH T st i (x + δ)‖ ^ 2) *
            (torusSpatialWeight H.L j (x + δ') ^ 2 * ‖tilePhysH T st j (x + δ')‖ ^ 2) ≤
        72 * ((B_cap + 1 : ℕ) : ℝ) ^ 2 * K * (5 * ((B_cap + 1 : ℕ) : ℝ)) ^ 30 * C_4 * T.t ^ (3 * Freedman.sPar) := by
      have hswap : ∑ x : Torus3D H.L, ∑ δ ∈ cascadeDispBall T, ∑ δ' ∈ cascadeDispBall T,
            (torusSpatialWeight H.L i (x + δ) ^ 2 * ‖tilePhysH T st i (x + δ)‖ ^ 2) *
            (torusSpatialWeight H.L j (x + δ') ^ 2 * ‖tilePhysH T st j (x + δ')‖ ^ 2) ≤
          m_ball ^ 2 * (C_4 * T.t ^ (1 + Freedman.deltaPar - 12 * Freedman.betaPar)) := by
        have hcb : ((cascadeDispBall T).card : ℝ) ≤ m_ball := by dsimp only [m_ball]; exact_mod_cast card_cascadeDispBall_le T
        rw [Finset.sum_comm]
        calc _ ≤ ∑ _δ ∈ cascadeDispBall T, (m_ball * (C_4 * T.t ^ (1 + Freedman.deltaPar - 12 * Freedman.betaPar))) :=
              Finset.sum_le_sum fun δ _ => by
                rw [Finset.sum_comm]; exact (Finset.sum_le_sum fun δ' _ => hcs4 δ δ').trans (by
                  rw [Finset.sum_const, nsmul_eq_mul]; exact mul_le_mul_of_nonneg_right hcb (by positivity))
          _ = ((cascadeDispBall T).card : ℝ) * (m_ball * (C_4 * T.t ^ (1 + Freedman.deltaPar - 12 * Freedman.betaPar))) := by simp
          _ ≤ m_ball * (m_ball * (C_4 * T.t ^ (1 + Freedman.deltaPar - 12 * Freedman.betaPar))) := mul_le_mul_of_nonneg_right hcb (by positivity)
          _ = _ := by ring
      have hm10 : m_ball ^ 10 ≤ (5 * ((B_cap + 1 : ℕ) : ℝ)) ^ 30 * T.t ^ (-(30 * Freedman.uPar)) := by
        have h := pow_le_pow_left₀ (by positivity) hm_ball_B 10
        rw [mul_pow, ← pow_mul, ← Real.rpow_natCast (T.t ^ (-(3 * Freedman.uPar))) 10, ← Real.rpow_mul ht0.le] at h; convert h using 3; push_cast; ring
      have hpow : T.t ^ (-(30 * Freedman.uPar)) * T.t ^ (-(4 * Freedman.aPar) - 2 * Freedman.betaPar * Freedman.uPar) *
          T.t ^ (1 + Freedman.deltaPar - 12 * Freedman.betaPar) ≤ T.t ^ (3 * Freedman.sPar) := by
        rw [← Real.rpow_add ht0, ← Real.rpow_add ht0]
        exact Real.rpow_le_rpow_of_exponent_ge ht0 ht1 (by unfold Freedman.uPar Freedman.aPar Freedman.betaPar Freedman.deltaPar Freedman.sPar; norm_num)
      calc _ ≤ (72 * ((B_cap + 1 : ℕ) : ℝ) ^ 2 * K * m_ball ^ 8 * T.t ^ (-(4 * Freedman.aPar) - 2 * Freedman.betaPar * Freedman.uPar)) *
            (m_ball ^ 2 * (C_4 * T.t ^ (1 + Freedman.deltaPar - 12 * Freedman.betaPar))) := mul_le_mul_of_nonneg_left hswap (by positivity)
        _ = 72 * ((B_cap + 1 : ℕ) : ℝ) ^ 2 * K * C_4 * m_ball ^ 10 *
            (T.t ^ (-(4 * Freedman.aPar) - 2 * Freedman.betaPar * Freedman.uPar) * T.t ^ (1 + Freedman.deltaPar - 12 * Freedman.betaPar)) := by ring
        _ ≤ 72 * ((B_cap + 1 : ℕ) : ℝ) ^ 2 * K * C_4 * ((5 * ((B_cap + 1 : ℕ) : ℝ)) ^ 30 * T.t ^ (-(30 * Freedman.uPar))) *
            (T.t ^ (-(4 * Freedman.aPar) - 2 * Freedman.betaPar * Freedman.uPar) * T.t ^ (1 + Freedman.deltaPar - 12 * Freedman.betaPar)) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm10 (by positivity)) (by positivity)
        _ = 72 * ((B_cap + 1 : ℕ) : ℝ) ^ 2 * K * (5 * ((B_cap + 1 : ℕ) : ℝ)) ^ 30 * C_4 *
            (T.t ^ (-(30 * Freedman.uPar)) * T.t ^ (-(4 * Freedman.aPar) - 2 * Freedman.betaPar * Freedman.uPar) * T.t ^ (1 + Freedman.deltaPar - 12 * Freedman.betaPar)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hpow (by positivity)
    unfold constVarW; dsimp only
    change _ ≤ (4 * C_4 + 72 * ((B_cap + 1 : ℕ) : ℝ) ^ 2 * K * (5 * ((B_cap + 1 : ℕ) : ℝ)) ^ 30 * C_4) * T.t ^ (3 * Freedman.sPar)
    linarith
  · have h0 : ∀ idx ξ u, Δ (stepOverride T st0 initSign A_pass k hk ω idx ξ u) = 0 := fun idx ξ u => by
      have hdec := stepTileExec_step_decomp st0 initSign hk ω hstop hpre hsm idx ξ u
      have hpref := (runTilePrefix_stepOverride_eq T st0 initSign A_pass hk ω idx ξ u).1
      dsimp only [Δ]; rw [hpref, hdec.2.2.2.1 i j, hdec.1]
      have hna : ¬(i ∈ st.curSt.activeSet \ stepZdel T st (st.remSlots[idx.val]'(by rw [hlen]; exact idx.isLt)) (stepOverride T st0 initSign A_pass k hk ω idx ξ u) ∧
          j ∈ st.curSt.activeSet \ stepZdel T st (st.remSlots[idx.val]'(by rw [hlen]; exact idx.isLt)) (stepOverride T st0 initSign A_pass k hk ω idx ξ u)) := fun h =>
        hijA ⟨(Finset.mem_sdiff.mp h.1).1, (Finset.mem_sdiff.mp h.2).1⟩
      rw [ite_eq_right hna]
    simp_rw [h0, norm_zero, zero_pow two_ne_zero, smul_zero, Finset.sum_const_zero, smul_zero, Finset.sum_const_zero]
    exact mul_nonneg (constW_pos B_cap hC_ge1 P.hcr_pos hCr hcA hCA).2.2.le (Real.rpow_nonneg ht0.le _)

/-- **Channels 1A & 1B (`W` and `U`) One-Step Conditional Moment & Jump Theorem**:
discharges BOTH `TileChannelStepBounds.hW` AND `TileChannelStepBounds.hU` directly from
`TilePrestateCond` (noting `ΔU i = ΔW i i` identically for every `ω`!). -/
theorem step_W_U_moments {A_pass C_pre : ℝ} {B_cap : ℕ} {T : TileConfig P H s l}
    (st0 : GlobalStageState H.L) (initSign : Torus3D H.L → Bool)
    (hB : T.B_cap ≤ B_cap) (hC_ge1 : 1 ≤ C_pre)
    (hpre_all : ∀ k < T.numSlots, ∀ ω, (runTilePrefix T st0 initSign A_pass k ω).stopped = false →
      TilePrestateCond P H T A_pass C_pre (runTilePrefix T st0 initSign A_pass k ω))
    (hfar_all : ∀ k < T.numSlots, ∀ ω, (runTilePrefix T st0 initSign A_pass k ω).stopped = false →
      let st := runTilePrefix T st0 initSign A_pass k ω
      ∀ i ∈ st.curSt.activeSet,
        ∑ x ∈ st.curSt.activeSet.filter (fun x => T.t ^ (-3 : ℝ) < (ResetGeom.torusLinfDist H.L i x : ℝ)),
          (torusSpatialWeight H.L i x) ^ 2 * ‖tilePhysH T st i x‖ ^ 2 ≤ P.C_A ^ 2 * T.t ^ 4)
    (hsm : TileStepSmallParams P H T C_pre) :
    let C_mW := constMeanW B_cap C_pre P.c_r P.C_r P.c_A P.C_A
    let C_vW := constVarW B_cap C_pre P.C_r P.c_A P.C_A
    let C_bW := 2 * constJumpW B_cap C_pre P.C_r P.c_A
    (0 < C_mW ∧ 0 < C_vW ∧ 0 < C_bW) ∧
    (∀ i ∈ T.Q_test, ∀ j ∈ T.Q_test, ∀ k < T.numSlots,
      let Δ := fun ω => (runTilePrefix T st0 initSign A_pass (k + 1) ω).recW i j -
        (runTilePrefix T st0 initSign A_pass k ω).recW i j
      let μ := finCondExp (tileP T) (prefixTranscript T st0 initSign A_pass k) Δ
      (∀ ω, ‖μ ω‖ ≤ C_mW * T.t ^ (2 * Freedman.sPar) / ((T.numSlots - k : ℕ) : ℝ)) ∧
      (∀ ω, ‖Δ ω - μ ω‖ ≤ C_bW * T.t ^ (100 * Freedman.sPar)) ∧
      (∀ ω, finCondExp (tileP T) (prefixTranscript T st0 initSign A_pass k) (fun ω' => ‖Δ ω'‖ ^ 2) ω ≤
        C_vW * T.t ^ (3 * Freedman.sPar) / ((T.numSlots - k : ℕ) : ℝ))) ∧
    (∀ i ∈ T.Q_test, ∀ k < T.numSlots,
      let Δ := fun ω => (runTilePrefix T st0 initSign A_pass (k + 1) ω).recU i -
        (runTilePrefix T st0 initSign A_pass k ω).recU i
      let μ := finCondExp (tileP T) (prefixTranscript T st0 initSign A_pass k) Δ
      (∀ ω, ‖μ ω‖ ≤ C_mW * T.t ^ (2 * Freedman.sPar) / ((T.numSlots - k : ℕ) : ℝ)) ∧
      (∀ ω, ‖Δ ω - μ ω‖ ≤ C_bW * T.t ^ (100 * Freedman.sPar)) ∧
      (∀ ω, finCondExp (tileP T) (prefixTranscript T st0 initSign A_pass k) (fun ω' => ‖Δ ω'‖ ^ 2) ω ≤
        C_vW * T.t ^ (3 * Freedman.sPar) / ((T.numSlots - k : ℕ) : ℝ))) := by
  intro C_mW C_vW C_bW
  have ht0 := T.t_pos; have hCr : 0 < P.C_r := lt_of_lt_of_le P.hcr_pos P.hcr_le
  have hCA : 0 < P.C_A := lt_of_lt_of_le P.hcA_pos P.hcA_le
  have hcw := constW_pos B_cap hC_ge1 P.hcr_pos hCr P.hcA_pos hCA
  have hpos : 0 < C_mW ∧ 0 < C_vW ∧ 0 < C_bW := ⟨hcw.2.1, hcw.2.2, by dsimp only [C_bW]; linarith [hcw.1]⟩
  have hW : ∀ i ∈ T.Q_test, ∀ j ∈ T.Q_test, ∀ k < T.numSlots,
      let Δ := fun ω => (runTilePrefix T st0 initSign A_pass (k + 1) ω).recW i j -
        (runTilePrefix T st0 initSign A_pass k ω).recW i j
      let μ := finCondExp (tileP T) (prefixTranscript T st0 initSign A_pass k) Δ
      (∀ ω, ‖μ ω‖ ≤ C_mW * T.t ^ (2 * Freedman.sPar) / ((T.numSlots - k : ℕ) : ℝ)) ∧
      (∀ ω, ‖Δ ω - μ ω‖ ≤ C_bW * T.t ^ (100 * Freedman.sPar)) ∧
      (∀ ω, finCondExp (tileP T) (prefixTranscript T st0 initSign A_pass k) (fun ω' => ‖Δ ω'‖ ^ 2) ω ≤
        C_vW * T.t ^ (3 * Freedman.sPar) / ((T.numSlots - k : ℕ) : ℝ)) := by
    intro i hi j _ k hk Δ μ
    have hzero_stop : ∀ ω, (runTilePrefix T st0 initSign A_pass k ω).stopped = true → Δ ω = 0 := fun ω hs => by
      change (stepTileExec T A_pass ω (runTilePrefix T st0 initSign A_pass k ω)).recW i j - _ = 0
      rw [(stepTileExec_stopped_increments_zero T A_pass ω _ hs).2.1, sub_self]
    refine ⟨fun ω => (tile_condExp_norm_le_of_sum T st0 initSign A_pass k hk Δ (fun _ => C_mW * T.t ^ (2 * Freedman.sPar))
        (fun _ => mul_nonneg hpos.1.le (Real.rpow_nonneg ht0.le _)) hzero_stop
        (fun ω' hs => step_W_mean_sum_le st0 initSign hk hB hC_ge1 hi ω' hs (hpre_all k hk ω' hs) (hfar_all k hk ω' hs) hsm) ω).trans (by
          split_ifs
          · exact div_nonneg (mul_nonneg hpos.1.le (Real.rpow_nonneg ht0.le _)) (Nat.cast_nonneg _)
          · exact le_rfl),
      fun ω => by
        have h1 := (finCondExp_norm_le_of_pointwise (tileP T) (prefixTranscript T st0 initSign A_pass k) Δ
          (mul_nonneg hcw.1.le (Real.rpow_nonneg ht0.le _)) (step_W_pointwise_jump_le st0 initSign hk hB hC_ge1 (hpre_all k hk) hsm i j) ω).2
        dsimp only [C_bW]; linarith,
      fun ω => by
        have hv : ‖finCondExp (tileP T) (prefixTranscript T st0 initSign A_pass k) (fun ω' => ‖Δ ω'‖ ^ 2) ω‖ ≤
            C_vW * T.t ^ (3 * Freedman.sPar) / ((T.numSlots - k : ℕ) : ℝ) :=
          (tile_condExp_norm_le_of_sum T st0 initSign A_pass k hk (fun ω' => ‖Δ ω'‖ ^ 2)
            (fun _ => C_vW * T.t ^ (3 * Freedman.sPar)) (fun _ => mul_nonneg hpos.2.1.le (Real.rpow_nonneg ht0.le _))
            (fun ω' hs => by rw [hzero_stop ω' hs, norm_zero, zero_pow two_ne_zero])
            (fun ω' hs => step_W_var_sum_le st0 initSign hk hB hC_ge1 i j ω' hs (hpre_all k hk ω' hs) (hfar_all k hk ω' hs) hsm) ω).trans (by
              split_ifs
              · exact div_nonneg (mul_nonneg hpos.2.1.le (Real.rpow_nonneg ht0.le _)) (Nat.cast_nonneg _)
              · exact le_rfl)
        exact (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hv)⟩
  refine ⟨hpos, hW, fun i hi k hk => ?_⟩
  have hU_eq_W : (fun ω => (runTilePrefix T st0 initSign A_pass (k + 1) ω).recU i - (runTilePrefix T st0 initSign A_pass k ω).recU i) =
      (fun ω => (runTilePrefix T st0 initSign A_pass (k + 1) ω).recW i i - (runTilePrefix T st0 initSign A_pass k ω).recW i i) := by
    funext ω; cases hstop : (runTilePrefix T st0 initSign A_pass k ω).stopped
    · have hself := stepOverride_self T st0 initSign A_pass hk ω
      have hdec := stepTileExec_step_decomp st0 initSign hk ω hstop (hpre_all k hk ω hstop) hsm
        (omegaLehmer T ω ⟨k, hk⟩) (omegaAuxBit T ω ⟨k, hk⟩) (fun c => ω c.1)
      simp only [hself] at hdec
      rw [hdec.2.2.2.2.1 i, hdec.2.2.2.1 i i, torusSpatialWeight_self]; simp [stepFillU]
    · have h0 := stepTileExec_stopped_increments_zero T A_pass ω (runTilePrefix T st0 initSign A_pass k ω) hstop
      change (stepTileExec T A_pass ω (runTilePrefix T st0 initSign A_pass k ω)).recU i -
          (runTilePrefix T st0 initSign A_pass k ω).recU i =
        (stepTileExec T A_pass ω (runTilePrefix T st0 initSign A_pass k ω)).recW i i -
          (runTilePrefix T st0 initSign A_pass k ω).recW i i
      rw [h0.2.1, h0.2.2.1, sub_self, sub_self]
  have hU_pt : ∀ ω, (runTilePrefix T st0 initSign A_pass (k + 1) ω).recU i - (runTilePrefix T st0 initSign A_pass k ω).recU i =
      (runTilePrefix T st0 initSign A_pass (k + 1) ω).recW i i - (runTilePrefix T st0 initSign A_pass k ω).recW i i :=
    fun ω => congrFun hU_eq_W ω
  dsimp only; rw [hU_eq_W]; simp_rw [hU_pt]; exact hW i hi i hi k hk

end StepDecompositionAndWU

/-!
================================================================================
## Section 4: Physical Cubic Return & `H_i` Fourth-Moment Channel
================================================================================
-/

section CubicReturnAndHChannel

variable {P : ScaleParams} {H : HorizonConfig P} {s l : ℕ}

/-- Explicit `w`-independent row-mass deviation constant for the 2-port sharp comparison form. -/
def rowMassDevConst (C_pre c_r C_r c_A C_A : ℝ) : ℝ :=
  (C_A / c_r) * (C_pre + C_pre ^ 2 * C_r / c_A + C_A * C_r * ((C_pre + C_r) / c_A) ^ 2 + C_r ^ 3 / c_A)

lemma rowMassDevConst_pos {C_pre c_r C_r c_A C_A : ℝ}
    (hC : 1 ≤ C_pre) (hcr : 0 < c_r) (hCr : 0 < C_r) (hcA : 0 < c_A) (hCA : 0 < C_A) :
    0 < rowMassDevConst C_pre c_r C_r c_A C_A := by
  have hC0 : 0 < C_pre := by linarith
  unfold rowMassDevConst; positivity

/-- Explicit `w`-independent physical cubic-return constant. -/
def cubicReturnConst (C_pre c_r C_r c_A C_A : ℝ) : ℝ :=
  let C_col := physColConst C_pre c_r C_r c_A C_A
  let C_M := rowMassDevConst C_pre c_r C_r c_A C_A
  let C_eps := C_pre + C_M + C_pre * C_M
  let C_diag := 2 * (C_pre + C_pre ^ 4)
  let C_lat := 4 * C_pre * (8 * (C_r / c_A) ^ 2 * (C_pre + C_pre ^ 4)) ^ ((1 : ℝ) / 3) *
    (4 * (C_r / c_A) * C_col ^ 2) ^ ((4 : ℝ) / 3)
  let C_fb := (2 * (C_r / c_A) * C_col ^ 2) ^ 2 / ((3 / 8 : ℝ) * (c_r / C_A) ^ 2 / C_pre)
  (64 / 27 : ℝ) * (C_eps * C_diag + C_lat + C_fb) + 3 * C_pre ^ 3 + C_pre ^ 6

lemma cubicReturnConst_pos {C_pre c_r C_r c_A C_A : ℝ}
    (hC : 1 ≤ C_pre) (hcr : 0 < c_r) (hCr : c_r ≤ C_r) (hcA : 0 < c_A) (hCA : c_A ≤ C_A) :
    0 < cubicReturnConst C_pre c_r C_r c_A C_A := by
  have hC0 : 0 < C_pre := by linarith
  have hCr0 : 0 < C_r := lt_of_lt_of_le hcr hCr
  have hCA0 : 0 < C_A := lt_of_lt_of_le hcA hCA
  have hcol := physColConst_pos hC hcr hCr hcA hCA
  have hM := rowMassDevConst_pos hC hcr hCr0 hcA hCA0
  unfold cubicReturnConst; dsimp only; positivity

/-- Helper: active-site 4th-moment row sum bound `∑_j ‖h i j‖^4 ≤ (C_pre + C_pre^4) * T.Hscale`. -/
lemma tilePrestate_row_l4_le {A_pass C_pre : ℝ} {T : TileConfig P H s l} {st : TileExecState P H T}
    (hpre : TilePrestateCond P H T A_pass C_pre st) (i : Torus3D H.L) :
    ∑ j : Torus3D H.L, ‖tilePhysH T st i j‖ ^ 4 ≤ (C_pre + C_pre ^ 4) * T.Hscale := by
  have ht0 := T.t_pos; have ht1 := T.t_le_one
  have hC0 : 0 < C_pre := lt_of_lt_of_le zero_lt_one hpre.hC_ge1
  have han := tilePrestate_physH_analytic_bounds hpre
  by_cases hi : i ∈ st.curSt.activeSet
  · rw [← Finset.add_sum_erase Finset.univ (fun j => ‖tilePhysH T st i j‖ ^ 4) (Finset.mem_univ i),
      ← rowFourthSumH_eq_erase]
    have hd : ‖tilePhysH T st i i‖ ^ 4 ≤ C_pre ^ 4 * T.Hscale := by
      have h1 := pow_le_pow_left₀ (norm_nonneg _) (han.2.1 i i) 4
      rw [mul_pow, show (Real.sqrt T.t) ^ 4 = T.t ^ 2 by rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, Real.sq_sqrt ht0.le]] at h1
      have h2 : T.t ^ 2 ≤ T.Hscale := by
        unfold TileConfig.Hscale; rw [← Real.rpow_natCast T.t 2]
        exact Real.rpow_le_rpow_of_exponent_ge ht0 ht1 (by unfold Freedman.deltaPar; norm_num)
      exact h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
    linarith [hpre.hH_cap i hi]
  · have h0 : ∀ j, tilePhysH T st i j = 0 := fun j => by simp [tilePhysH, hi]
    simp_rw [h0, norm_zero, zero_pow (by norm_num : 4 ≠ 0), Finset.sum_const_zero]
    unfold TileConfig.Hscale; positivity

/-- Row-mass accuracy `|M a - (P2 a)^2| ≤ rowMassDevConst * t^{a_*} * (P2 a)^2` for the 2-port
sharp comparison form in `hpre.hSharp_full`. -/
private lemma tilePrestate_port2_rowMass_bounds {A_pass C_pre : ℝ} {T : TileConfig P H s l} {st : TileExecState P H T}
    (hpre : TilePrestateCond P H T A_pass C_pre st) :
    let Ω := {i : Torus3D H.L // i ∈ st.curSt.activeSet}
    let b2 : Ω ⊕ Ω → ℝ := fun p => match p with
      | .inl i => if i.1 ∈ st.remSlots then P.w else 0
      | .inr i => if i.1 ∈ st.remSlots then P.q else st.portMass i.1
    let p_site : Ω → ℝ := fun i => TrialUpdates.pSite (st.curSt.site i.1).rExact (tileSiteA T st i.1)
    let P2 : Ω ⊕ Ω → ℝ := fun p => Real.sqrt (b2 p) * p_site (Sum.elim id id p)
    let F2 : Ω ⊕ Ω → Ω ⊕ Ω → ℝ := fun u v =>
      Real.sqrt (b2 u) * Real.sqrt (b2 v) * ‖tilePhysH T st (Sum.elim id id u).1 (Sum.elim id id v).1‖ ^ 2
    let A2 : Ω ⊕ Ω → Ω ⊕ Ω → ℝ := fun u v => P2 u * F2 u v * P2 v
    (∀ p, 0 ≤ b2 p ∧ b2 p ≤ 1) ∧
    (∀ j : Ω, b2 (.inl j) + b2 (.inr j) = st.portMass j.1) ∧
    (∀ j : Ω, P.c_r / P.C_A ≤ p_site j ∧ p_site j ≤ P.C_r / P.c_A) ∧
    (∀ a, |Replay.rowMass A2 a - (P2 a) ^ 2| ≤
      rowMassDevConst C_pre P.c_r P.C_r P.c_A P.C_A * T.t ^ Freedman.aStarPar * (P2 a) ^ 2) := by
  intro Ω b2 p_site P2 F2 A2
  have ht0 := T.t_pos; have ht1 := T.t_le_one; have hcr := P.hcr_pos; have hcA := P.hcA_pos
  have hCr : 0 < P.C_r := lt_of_lt_of_le hcr P.hcr_le; have hCA : 0 < P.C_A := lt_of_lt_of_le hcA P.hcA_le
  have hC0 : 0 < C_pre := lt_of_lt_of_le zero_lt_one hpre.hC_ge1
  have han := tilePrestate_physH_analytic_bounds hpre
  have hb_bd : ∀ p, 0 ≤ b2 p ∧ b2 p ≤ 1 := fun p => by
    cases p with
    | inl j => dsimp only [b2]; split_ifs <;> [exact ⟨P.hw_pos.le, by linarith [P.hw_lt_quarter]⟩; exact ⟨le_rfl, zero_le_one⟩]
    | inr j => dsimp only [b2]; split_ifs <;> [exact ⟨P.hq0.le, P.hq_lt1.le⟩; exact ⟨P.hq0.le.trans (hpre.hpm_act j.1 j.2).1, (hpre.hpm_act j.1 j.2).2⟩]
  have hb_sum : ∀ j : Ω, b2 (.inl j) + b2 (.inr j) = st.portMass j.1 := fun j => by
    dsimp only [b2]; split_ifs with hr
    · rw [P.hwq, hpre.hpm_rem j.1 hr j.2]
    · ring
  have hp_bd : ∀ j : Ω, P.c_r / P.C_A ≤ p_site j ∧ p_site j ≤ P.C_r / P.c_A := fun j => by
    dsimp only [p_site, TrialUpdates.pSite]
    have hr := hpre.hr_bounds j.1 j.2; have hA := hpre.hA_bounds j.1 j.2
    have hrim_le : (st.curSt.site j.1).rExact.im ≤ P.C_r := (le_abs_self _).trans ((Complex.abs_im_le_norm _).trans hr.2)
    exact ⟨div_le_div₀ (hcr.le.trans hr.1) hr.1 (hcA.trans_le hA.1) hA.2, div_le_div₀ hCr.le hrim_le hcA hA.1⟩
  have hM_dev : ∀ a, |Replay.rowMass A2 a - (P2 a) ^ 2| ≤
      rowMassDevConst C_pre P.c_r P.C_r P.c_A P.C_A * T.t ^ Freedman.aStarPar * (P2 a) ^ 2 := fun a => by
    let xΩ : Ω := Sum.elim id id a
    set x := xΩ.1
    have hx : x ∈ st.curSt.activeSet := xΩ.2
    have hSx_eq : Replay.rowMass A2 a = P2 a * Real.sqrt (b2 a) *
        ∑ j : Ω, st.portMass j.1 * p_site j * ‖tilePhysH T st x j.1‖ ^ 2 := by
      have hterm : ∀ b : Ω ⊕ Ω, A2 a b =
          (P2 a * Real.sqrt (b2 a)) * (b2 b * p_site (Sum.elim id id b) * ‖tilePhysH T st x (Sum.elim id id b).1‖ ^ 2) := fun b => by
        change P2 a * (Real.sqrt (b2 a) * Real.sqrt (b2 b) * ‖tilePhysH T st x (Sum.elim id id b).1‖ ^ 2) * P2 b = _
        have hsq := Real.mul_self_sqrt (hb_bd b).1
        have hPb : P2 b = Real.sqrt (b2 b) * p_site (Sum.elim id id b) := rfl
        rw [hPb]
        linear_combination P2 a * Real.sqrt (b2 a) * p_site (Sum.elim id id b) * ‖tilePhysH T st x (Sum.elim id id b).1‖ ^ 2 * hsq
      unfold Replay.rowMass; simp_rw [hterm, ← Finset.mul_sum]; rw [Fintype.sum_sum_type]; congr 1
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by simp only [Sum.elim_inl, Sum.elim_inr, id]; rw [← hb_sum j]; ring
    have hward_x : ‖tileSiteA T st x‖ * (st.fullG x x).im =
        ∑ j : Ω, ‖tileSiteA T st x‖ * (st.portMass j.1 * T.t * (st.curSt.site j.1).rExact.im * ‖st.fullG x j.1‖ ^ 2) := by
      rw [(tilePrestate_ward_entry_eq hpre x x).2, Finset.mul_sum]
      exact (Finset.sum_coe_sort st.curSt.activeSet (fun y => ‖tileSiteA T st x‖ * (st.portMass y * T.t * (st.curSt.site y).rExact.im * ‖st.fullG x y‖ ^ 2))).symm
    have hoff_eq : ∀ j : Ω, j ≠ xΩ →
        st.portMass j.1 * p_site j * ‖tilePhysH T st x j.1‖ ^ 2 =
        ‖tileSiteA T st x‖ * (st.portMass j.1 * T.t * (st.curSt.site j.1).rExact.im * ‖st.fullG x j.1‖ ^ 2) := fun j hjne => by
      have hxj : x ≠ j.1 := fun h => hjne (Subtype.ext h.symm)
      have hnorm : ‖tilePhysH T st x j.1‖ ^ 2 = T.t * ‖tileSiteA T st x‖ * ‖tileSiteA T st j.1‖ * ‖st.fullG x j.1‖ ^ 2 := by
        simp only [tilePhysH, hx, j.2, and_self, ↓reduceIte, tilePhysW, TrialUpdates.physW,
          hxj, false_and, sub_zero, norm_mul, Complex.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt ht0.le]
        rw [← show ‖st.sqrtA x‖ ^ 2 = ‖tileSiteA T st x‖ by rw [← hpre.hsqA x hx, norm_mul, sq],
          ← show ‖st.sqrtA j.1‖ ^ 2 = ‖tileSiteA T st j.1‖ by rw [← hpre.hsqA j.1 j.2, norm_mul, sq]]; ring
      have hAj_ne : ‖tileSiteA T st j.1‖ ≠ 0 := (hcA.trans_le (hpre.hA_bounds j.1 j.2).1).ne'
      dsimp only [p_site, TrialUpdates.pSite]; rw [hnorm]; field_simp [hAj_ne]
    have hdiff1 : |(∑ j : Ω, st.portMass j.1 * p_site j * ‖tilePhysH T st x j.1‖ ^ 2) - ‖tileSiteA T st x‖ * (st.fullG x x).im| ≤
        (C_pre ^ 2 * P.C_r / P.c_A + P.C_A * P.C_r * ((C_pre + P.C_r) / P.c_A) ^ 2) * T.t := by
      rw [hward_x, ← Finset.sum_sub_distrib, Finset.sum_eq_single xΩ]
      · have hu_nn : 0 ≤ st.portMass x * p_site xΩ * ‖tilePhysH T st x x‖ ^ 2 :=
          mul_nonneg (mul_nonneg (P.hq0.le.trans (hpre.hpm_act x hx).1) ((div_pos hcr hCA).le.trans (hp_bd xΩ).1)) (sq_nonneg _)
        have hv_nn : 0 ≤ ‖tileSiteA T st x‖ * (st.portMass x * T.t * (st.curSt.site x).rExact.im * ‖st.fullG x x‖ ^ 2) :=
          mul_nonneg (norm_nonneg _) (mul_nonneg (mul_nonneg (mul_nonneg (P.hq0.le.trans (hpre.hpm_act x hx).1) ht0.le)
            (hcr.le.trans (hpre.hr_bounds x hx).1)) (sq_nonneg _))
        have hu_le : st.portMass x * p_site xΩ * ‖tilePhysH T st x x‖ ^ 2 ≤ (C_pre ^ 2 * P.C_r / P.c_A) * T.t := by
          have h1 := pow_le_pow_left₀ (norm_nonneg _) (han.2.1 x x) 2; rw [mul_pow, Real.sq_sqrt ht0.le] at h1
          have h2 := mul_le_mul (hpre.hpm_act x hx).2 (hp_bd xΩ).2 ((div_pos hcr hCA).le.trans (hp_bd xΩ).1) zero_le_one
          exact (mul_le_mul h2 h1 (sq_nonneg _) (by positivity)).trans_eq (by ring)
        have hv_le : ‖tileSiteA T st x‖ * (st.portMass x * T.t * (st.curSt.site x).rExact.im * ‖st.fullG x x‖ ^ 2) ≤
            (P.C_A * P.C_r * ((C_pre + P.C_r) / P.c_A) ^ 2) * T.t := by
          have hG := tilePrestate_active_G_decay hpre hx hx; rw [torusSpatialWeight_self, one_mul] at hG
          have hG2 := pow_le_pow_left₀ (norm_nonneg _) hG 2
          have hrim : (st.curSt.site x).rExact.im ≤ P.C_r := (le_abs_self _).trans ((Complex.abs_im_le_norm _).trans (hpre.hr_bounds x hx).2)
          have hinner_nn : 0 ≤ st.portMass x * T.t * (st.curSt.site x).rExact.im * ‖st.fullG x x‖ ^ 2 :=
            mul_nonneg (mul_nonneg (mul_nonneg (P.hq0.le.trans (hpre.hpm_act x hx).1) ht0.le) (hcr.le.trans (hpre.hr_bounds x hx).1)) (sq_nonneg _)
          have h1 := mul_le_mul (hpre.hA_bounds x hx).2
            (mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_right (hpre.hpm_act x hx).2 ht0.le) hrim (hcr.le.trans (hpre.hr_bounds x hx).1) (by positivity)) hG2 (sq_nonneg _) (by positivity))
            hinner_nn hCA.le
          linarith
        exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
      · intro j _ hjne; rw [hoff_eq j hjne, sub_self]
      · intro hxmem; exact absurd (Finset.mem_univ xΩ) hxmem
    have hdiff2 : |‖tileSiteA T st x‖ * (st.fullG x x).im - p_site xΩ| ≤ C_pre * T.t ^ Freedman.aStarPar + (P.C_r ^ 3 / P.c_A) * T.t := by
      have hnt : (st.curSt.site x).kind ≠ .terminal := (Finset.mem_filter.mp hx).2
      cases hk : (st.curSt.site x).kind with
      | terminal => exact absurd hk hnt
      | coupled =>
        have hAne : Replay.A_coupled (st.curSt.site x).a (st.portMass x * T.t) (st.curSt.site x).rExact ≠ 0 := by
          have h1 := (hpre.hA_bounds x hx).1; simp only [tileSiteA, hk, ↓reduceIte] at h1; exact norm_pos_iff.mp (hcA.trans_le h1)
        have hnc := TrialUpdates.norm_A_im_G_sub_p_le_coupled (st.curSt.site x).a (st.portMass x * T.t) (st.curSt.site x).rExact (st.fullG x x) hAne
        have hAe : tileSiteA T st x = Replay.A_coupled (st.curSt.site x).a (st.portMass x * T.t) (st.curSt.site x).rExact := by simp [tileSiteA, hk]
        have hUe : tileDiagU T st x = Replay.U_coupled (st.curSt.site x).a (st.portMass x * T.t) (st.curSt.site x).rExact (st.fullG x x) := by simp [tileDiagU, hk]
        dsimp only [p_site]; rw [hAe]; rw [← hUe] at hnc
        have hpm_nn : 0 ≤ st.portMass x * T.t := mul_nonneg (P.hq0.le.trans (hpre.hpm_act x hx).1) ht0.le
        have hpm_le : |st.portMass x * T.t| ≤ T.t := by rw [abs_of_nonneg hpm_nn]; nlinarith [(hpre.hpm_act x hx).2]
        have hr2 : ‖(st.curSt.site x).rExact‖ ^ 2 ≤ P.C_r ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hpre.hr_bounds x hx).2 2
        have hp_abs : |TrialUpdates.pSite (st.curSt.site x).rExact (Replay.A_coupled (st.curSt.site x).a (st.portMass x * T.t) (st.curSt.site x).rExact)| ≤ P.C_r / P.c_A := by
          rw [← hAe, abs_of_nonneg ((div_pos hcr hCA).le.trans (hp_bd xΩ).1)]; exact (hp_bd xΩ).2
        have hterm2 := mul_le_mul (mul_le_mul hpm_le hr2 (sq_nonneg _) ht0.le) hp_abs (abs_nonneg _) (by positivity)
        have hU := hpre.hU_cap x hx; linarith [show T.t * P.C_r ^ 2 * (P.C_r / P.c_A) = (P.C_r ^ 3 / P.c_A) * T.t by ring]
      | auxiliary =>
        have hell : 0 < (st.curSt.site x).ℓ := hcA.trans_le (hpre.hell_bounds x hx hk).1
        have hna := TrialUpdates.norm_A_im_G_sub_p_le_aux hell (st.curSt.site x).rExact (st.fullG x x)
        have hAe : tileSiteA T st x = ((st.curSt.site x).ℓ : ℂ) := by simp [tileSiteA, hk]
        have hUe : tileDiagU T st x = Replay.U_aux (st.curSt.site x).ℓ (st.curSt.site x).rExact (st.fullG x x) := by simp [tileDiagU, hk]
        dsimp only [p_site]; rw [hAe, Complex.norm_of_nonneg hell.le]; rw [← hUe] at hna
        have hU := hpre.hU_cap x hx; linarith [show 0 ≤ (P.C_r ^ 3 / P.c_A) * T.t by positivity]
    have ht_le_a : T.t ≤ T.t ^ Freedman.aStarPar := by
      conv_lhs => rw [← Real.rpow_one T.t]
      exact Real.rpow_le_rpow_of_exponent_ge ht0 ht1 (by unfold Freedman.aStarPar Freedman.sPar; norm_num)
    have hdiff_tot : |(∑ j : Ω, st.portMass j.1 * p_site j * ‖tilePhysH T st x j.1‖ ^ 2) - p_site xΩ| ≤
        (C_pre + C_pre ^ 2 * P.C_r / P.c_A + P.C_A * P.C_r * ((C_pre + P.C_r) / P.c_A) ^ 2 + P.C_r ^ 3 / P.c_A) * T.t ^ Freedman.aStarPar := by
      have htri := abs_sub_le (∑ j : Ω, st.portMass j.1 * p_site j * ‖tilePhysH T st x j.1‖ ^ 2) (‖tileSiteA T st x‖ * (st.fullG x x).im) (p_site xΩ)
      have hmul := mul_le_mul_of_nonneg_left ht_le_a (by positivity : 0 ≤ C_pre ^ 2 * P.C_r / P.c_A + P.C_A * P.C_r * ((C_pre + P.C_r) / P.c_A) ^ 2 + P.C_r ^ 3 / P.c_A)
      linarith [show (C_pre + C_pre ^ 2 * P.C_r / P.c_A + P.C_A * P.C_r * ((C_pre + P.C_r) / P.c_A) ^ 2 + P.C_r ^ 3 / P.c_A) * T.t ^ Freedman.aStarPar =
        C_pre * T.t ^ Freedman.aStarPar + (C_pre ^ 2 * P.C_r / P.c_A + P.C_A * P.C_r * ((C_pre + P.C_r) / P.c_A) ^ 2 + P.C_r ^ 3 / P.c_A) * T.t ^ Freedman.aStarPar by ring]
    have hP2_eq : (P2 a) ^ 2 = P2 a * Real.sqrt (b2 a) * p_site xΩ := by dsimp only [P2, xΩ]; ring
    have hP2_nn : 0 ≤ P2 a * Real.sqrt (b2 a) := mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) ((div_pos hcr hCA).le.trans (hp_bd xΩ).1)) (Real.sqrt_nonneg _)
    have hinv_p : P2 a * Real.sqrt (b2 a) ≤ (P.C_A / P.c_r) * (P2 a) ^ 2 := by
      rw [hP2_eq, show (P.C_A / P.c_r) * (P2 a * Real.sqrt (b2 a) * p_site xΩ) = (P2 a * Real.sqrt (b2 a)) * ((P.C_A / P.c_r) * p_site xΩ) by ring]
      have h1 : 1 ≤ (P.C_A / P.c_r) * p_site xΩ := by
        have := mul_le_mul_of_nonneg_left (hp_bd xΩ).1 (by positivity : 0 ≤ P.C_A / P.c_r)
        rwa [show P.C_A / P.c_r * (P.c_r / P.C_A) = 1 by field_simp [hcr.ne', hCA.ne']] at this
      nlinarith
    conv_lhs => rw [hSx_eq, hP2_eq, ← mul_sub, abs_mul, abs_of_nonneg hP2_nn]
    calc P2 a * Real.sqrt (b2 a) * |(∑ j : Ω, st.portMass j.1 * p_site j * ‖tilePhysH T st x j.1‖ ^ 2) - p_site xΩ|
        ≤ ((P.C_A / P.c_r) * (P2 a) ^ 2) *
            ((C_pre + C_pre ^ 2 * P.C_r / P.c_A + P.C_A * P.C_r * ((C_pre + P.C_r) / P.c_A) ^ 2 + P.C_r ^ 3 / P.c_A) * T.t ^ Freedman.aStarPar) :=
          mul_le_mul hinv_p hdiff_tot (abs_nonneg _) (by positivity)
      _ = rowMassDevConst C_pre P.c_r P.C_r P.c_A P.C_A * T.t ^ Freedman.aStarPar * (P2 a) ^ 2 := by unfold rowMassDevConst; ring
  exact ⟨hb_bd, hb_sum, hp_bd, hM_dev⟩

/-- Helper for `tilePrestate_cubic_return`: bounds `diagForm M f`, `E_lat` (via Sobolev), and `Mtot * fbar^2`. -/
private lemma tilePrestate_cubic_return_sobolev {A_pass C_pre : ℝ} {T : TileConfig P H s l} {st : TileExecState P H T}
    (hpre : TilePrestateCond P H T A_pass C_pre st)
    (hM_dev : rowMassDevConst C_pre P.c_r P.C_r P.c_A P.C_A * T.t ^ Freedman.aStarPar ≤ 1 / 2)
    {i : Torus3D H.L} (hi : i ∈ st.curSt.activeSet) :
    let Ω := {x : Torus3D H.L // x ∈ st.curSt.activeSet}
    let b2 : Ω ⊕ Ω → ℝ := fun p => match p with
      | .inl x => if x.1 ∈ st.remSlots then P.w else 0
      | .inr x => if x.1 ∈ st.remSlots then P.q else st.portMass x.1
    let p_site : Ω → ℝ := fun x => TrialUpdates.pSite (st.curSt.site x.1).rExact (tileSiteA T st x.1)
    let P2 : Ω ⊕ Ω → ℝ := fun p => Real.sqrt (b2 p) * p_site (Sum.elim id id p)
    let F2 : Ω ⊕ Ω → Ω ⊕ Ω → ℝ := fun u v =>
      Real.sqrt (b2 u) * Real.sqrt (b2 v) * ‖tilePhysH T st (Sum.elim id id u).1 (Sum.elim id id v).1‖ ^ 2
    let A2 : Ω ⊕ Ω → Ω ⊕ Ω → ℝ := fun u v => P2 u * F2 u v * P2 v
    let M : Ω ⊕ Ω → ℝ := Replay.rowMass A2
    let f : Ω ⊕ Ω → ℝ := fun a => if P2 a = 0 then 0 else F2 (.inr ⟨i, hi⟩) a / P2 a
    let Mtot := ∑ a : Ω ⊕ Ω, M a
    let fbar := (∑ a : Ω ⊕ Ω, M a * f a) / Mtot
    let z : Ω ⊕ Ω → ℂ := fun a => ((M a * (f a - fbar) : ℝ) : ℂ)
    let z_push : Torus3D H.L → ℂ := fun x => if hx : x ∈ st.curSt.activeSet then z (.inl ⟨x, hx⟩) + z (.inr ⟨x, hx⟩) else 0
    let C_col := physColConst C_pre P.c_r P.C_r P.c_A P.C_A
    0 < Mtot ∧
    Replay.diagForm M f ≤ 2 * (C_pre + C_pre ^ 4) * T.Hscale ∧
    C_pre * T.t * TrialUpdates.torusInvLap H.L z_push ≤
      (4 * C_pre * (8 * (P.C_r / P.c_A) ^ 2 * (C_pre + C_pre ^ 4)) ^ ((1 : ℝ) / 3) *
        (4 * (P.C_r / P.c_A) * C_col ^ 2) ^ ((4 : ℝ) / 3)) * T.t ^ Freedman.kPar * T.Hscale ∧
    Mtot * fbar ^ 2 ≤ ((2 * (P.C_r / P.c_A) * C_col ^ 2) ^ 2 / ((3 / 8 : ℝ) * (P.c_r / P.C_A) ^ 2 / C_pre)) *
      T.t ^ Freedman.kPar * T.Hscale := by
  intro Ω b2 p_site P2 F2 A2 M f Mtot fbar z z_push C_col
  have ht0 := T.t_pos; have ht1 := T.t_le_one; have hcr := P.hcr_pos; have hcA := P.hcA_pos
  have hCr : 0 < P.C_r := lt_of_lt_of_le hcr P.hcr_le; have hCA : 0 < P.C_A := lt_of_lt_of_le hcA P.hcA_le
  have hC0 : 0 < C_pre := lt_of_lt_of_le zero_lt_one hpre.hC_ge1
  have hH_nn : 0 ≤ T.Hscale := by unfold TileConfig.Hscale; positivity
  have han := tilePrestate_physH_analytic_bounds hpre
  obtain ⟨hb_bd, hb_sum, hp_bd, hM_err⟩ := tilePrestate_port2_rowMass_bounds hpre
  have hM_lo : ∀ a, (1 / 2 : ℝ) * (P2 a) ^ 2 ≤ M a := fun a => by
    have h1 := (abs_le.mp (hM_err a)).1; have h2 := mul_le_mul_of_nonneg_right hM_dev (sq_nonneg (P2 a)); linarith
  have hM_le2 : ∀ a, M a ≤ 2 * (P2 a) ^ 2 := fun a => by
    have h1 := (abs_le.mp (hM_err a)).2; have h2 := mul_le_mul_of_nonneg_right hM_dev (sq_nonneg (P2 a)); linarith [sq_nonneg (P2 a)]
  have hM_nn : ∀ a, 0 ≤ M a := fun a => (by positivity : 0 ≤ (1 / 2 : ℝ) * (P2 a) ^ 2).trans (hM_lo a)
  have hb_inr_ge : ∀ x : Ω, (3 / 4 : ℝ) ≤ b2 (.inr x) := fun x => by
    dsimp only [b2]; split_ifs
    · exact P.hq_lo.le
    · exact P.hq_lo.le.trans (hpre.hpm_act x.1 x.2).1
  have hMtot_lo : ((3 / 8 : ℝ) * (P.c_r / P.C_A) ^ 2 / C_pre) * T.t ^ (-60 : ℝ) ≤ Mtot := by
    have hcm_le : H.clock H.m ≤ T.t := by
      unfold TileConfig.t HorizonConfig.clock Replay.clockM
      exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one P.hq0.le P.hq_lt1.le T.hs_lt.le) (Replay.lambdaSq_nonneg P.hq0 P.hq_lt1 H.hm_pos)
    have hL_ge : T.t ^ (-20 : ℝ) ≤ (H.L : ℝ) :=
      (Real.rpow_le_rpow_of_nonpos (H.clock_pos H.m) hcm_le (by norm_num)).trans H.hL_ge_tm20
    have hL3 : T.t ^ (-60 : ℝ) ≤ (H.L : ℝ) ^ 3 := by
      have h := pow_le_pow_left₀ (Real.rpow_nonneg ht0.le _) hL_ge 3
      rwa [← Real.rpow_natCast (T.t ^ (-20 : ℝ)) 3, ← Real.rpow_mul ht0.le, show (-20 : ℝ) * (3 : ℕ) = -60 by norm_num] at h
    have hsum_inr : ∑ x : Ω, (3 / 8 : ℝ) * (P.c_r / P.C_A) ^ 2 ≤ Mtot := by
      dsimp only [Mtot]; rw [Fintype.sum_sum_type]
      have h1 : 0 ≤ ∑ x : Ω, M (.inl x) := Finset.sum_nonneg fun x _ => hM_nn (.inl x)
      have h2 : ∑ x : Ω, (3 / 8 : ℝ) * (P.c_r / P.C_A) ^ 2 ≤ ∑ x : Ω, M (.inr x) := Finset.sum_le_sum fun x _ => by
        have hP2 : (3 / 4 : ℝ) * (P.c_r / P.C_A) ^ 2 ≤ (P2 (.inr x)) ^ 2 := by
          dsimp only [P2]; rw [mul_pow, Real.sq_sqrt (hb_bd (.inr x)).1]
          exact mul_le_mul (hb_inr_ge x) (pow_le_pow_left₀ (div_pos hcr hCA).le (hp_bd x).1 2) (by positivity) (hb_bd (.inr x)).1
        linarith [hM_lo (.inr x)]
      linarith
    have hcard : (Fintype.card Ω : ℝ) = (st.curSt.activeSet.card : ℝ) := by simp [Ω]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard] at hsum_inr
    have hvol : T.t ^ (-60 : ℝ) / C_pre ≤ (st.curSt.activeSet.card : ℝ) := (div_le_div_of_nonneg_right hL3 hC0.le).trans hpre.hactive_vol
    have := mul_le_mul_of_nonneg_right hvol (by positivity : 0 ≤ (3 / 8 : ℝ) * (P.c_r / P.C_A) ^ 2)
    linarith [show T.t ^ (-60 : ℝ) / C_pre * ((3 / 8 : ℝ) * (P.c_r / P.C_A) ^ 2) = ((3 / 8 : ℝ) * (P.c_r / P.C_A) ^ 2 / C_pre) * T.t ^ (-60 : ℝ) by ring]
  have hMtot_pos : 0 < Mtot := lt_of_lt_of_le (mul_pos (div_pos (mul_pos (by norm_num) (pow_pos (div_pos hcr hCA) 2)) hC0) (Real.rpow_pos_of_pos ht0 _)) hMtot_lo
  have hf_nn : ∀ a, 0 ≤ f a := fun a => by
    dsimp only [f]; split_ifs
    · exact le_rfl
    · exact div_nonneg (by dsimp only [F2]; positivity) (mul_nonneg (Real.sqrt_nonneg _) ((div_pos hcr hCA).le.trans (hp_bd _).1))
  have hMf_sum_le : ∑ a : Ω ⊕ Ω, M a * f a ≤ 2 * (P.C_r / P.c_A) * C_col ^ 2 := by
    have hpt : ∀ a, M a * f a ≤ 2 * (P.C_r / P.c_A) * (b2 a * ‖tilePhysH T st i (Sum.elim id id a).1‖ ^ 2) := fun a => by
      dsimp only [f]; split_ifs with h0
      · rw [mul_zero]; exact mul_nonneg (by positivity) (mul_nonneg (hb_bd a).1 (sq_nonneg _))
      · have hP2_pos : 0 < P2 a := lt_of_le_of_ne (mul_nonneg (Real.sqrt_nonneg _) ((div_pos hcr hCA).le.trans (hp_bd _).1)) (Ne.symm h0)
        have h1 : M a * (F2 (.inr ⟨i, hi⟩) a / P2 a) ≤ 2 * P2 a * F2 (.inr ⟨i, hi⟩) a :=
          (mul_le_mul_of_nonneg_right (hM_le2 a) (div_nonneg (by dsimp only [F2]; positivity) hP2_pos.le)).trans_eq (by field_simp [h0])
        have h2 : P2 a * F2 (.inr ⟨i, hi⟩) a ≤ (P.C_r / P.c_A) * (b2 a * ‖tilePhysH T st i (Sum.elim id id a).1‖ ^ 2) := by
          simp only [P2, F2, Sum.elim_inr, id]
          have hsq := Real.mul_self_sqrt (hb_bd a).1
          have hbi : Real.sqrt (b2 (.inr ⟨i, hi⟩)) ≤ 1 := (Real.sqrt_le_sqrt (hb_bd (.inr ⟨i, hi⟩)).2).trans_eq Real.sqrt_one
          have hmul : Real.sqrt (b2 a) * p_site (Sum.elim id id a) * (Real.sqrt (b2 (.inr ⟨i, hi⟩)) * Real.sqrt (b2 a) * ‖tilePhysH T st i (Sum.elim id id a).1‖ ^ 2) =
              Real.sqrt (b2 (.inr ⟨i, hi⟩)) * p_site (Sum.elim id id a) * (b2 a * ‖tilePhysH T st i (Sum.elim id id a).1‖ ^ 2) := by
            linear_combination p_site (Sum.elim id id a) * Real.sqrt (b2 (.inr ⟨i, hi⟩)) * ‖tilePhysH T st i (Sum.elim id id a).1‖ ^ 2 * hsq
          rw [hmul]; refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (hb_bd a).1 (sq_nonneg _))
          have hp_nn : 0 ≤ p_site (Sum.elim id id a) := (div_pos hcr hCA).le.trans (hp_bd _).1
          nlinarith [(hp_bd (Sum.elim id id a)).2, Real.sqrt_nonneg (b2 (.inr ⟨i, hi⟩))]
        linarith
    calc ∑ a : Ω ⊕ Ω, M a * f a
        ≤ ∑ a : Ω ⊕ Ω, 2 * (P.C_r / P.c_A) * (b2 a * ‖tilePhysH T st i (Sum.elim id id a).1‖ ^ 2) := Finset.sum_le_sum fun a _ => hpt a
      _ = 2 * (P.C_r / P.c_A) * ∑ x : Ω, st.portMass x.1 * ‖tilePhysH T st i x.1‖ ^ 2 := by
          rw [← Finset.mul_sum, Fintype.sum_sum_type, ← Finset.sum_add_distrib]
          congr 1; exact Finset.sum_congr rfl fun x _ => by simp only [Sum.elim_inl, Sum.elim_inr, id]; rw [← hb_sum x]; ring
      _ ≤ 2 * (P.C_r / P.c_A) * ∑ x : Ω, ‖tilePhysH T st i x.1‖ ^ 2 := mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun x _ => by nlinarith [(hpre.hpm_act x.1 x.2).2, sq_nonneg ‖tilePhysH T st i x.1‖]) (by positivity)
      _ ≤ 2 * (P.C_r / P.c_A) * C_col ^ 2 := mul_le_mul_of_nonneg_left
          ((Finset.sum_coe_sort st.curSt.activeSet (fun y => ‖tilePhysH T st i y‖ ^ 2)).le.trans ((Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _).trans (han.2.2.1 i))) (by positivity)
  have hdiag_le : Replay.diagForm M f ≤ 2 * (C_pre + C_pre ^ 4) * T.Hscale := by
    have hpt : ∀ a, M a * (f a) ^ 2 ≤ 2 * (b2 a * ‖tilePhysH T st i (Sum.elim id id a).1‖ ^ 4) := fun a => by
      dsimp only [f]; split_ifs with h0
      · rw [zero_pow two_ne_zero, mul_zero]; exact mul_nonneg (by norm_num) (mul_nonneg (hb_bd a).1 (by positivity))
      · have h1 : M a * (F2 (.inr ⟨i, hi⟩) a / P2 a) ^ 2 ≤ 2 * (F2 (.inr ⟨i, hi⟩) a) ^ 2 :=
          (mul_le_mul_of_nonneg_right (hM_le2 a) (sq_nonneg _)).trans_eq (by rw [div_pow]; field_simp [h0])
        have h2 : (F2 (.inr ⟨i, hi⟩) a) ^ 2 ≤ b2 a * ‖tilePhysH T st i (Sum.elim id id a).1‖ ^ 4 := by
          simp only [F2, Sum.elim_inr, id]
          rw [mul_pow, mul_pow, Real.sq_sqrt (hb_bd (.inr ⟨i, hi⟩)).1, Real.sq_sqrt (hb_bd a).1,
            show (‖tilePhysH T st i (Sum.elim id id a).1‖ ^ 2) ^ 2 = ‖tilePhysH T st i (Sum.elim id id a).1‖ ^ 4 by ring]
          nlinarith [(hb_bd (.inr ⟨i, hi⟩)).2, mul_nonneg (hb_bd a).1 (pow_nonneg (norm_nonneg (tilePhysH T st i (Sum.elim id id a).1)) 4)]
        linarith
    calc Replay.diagForm M f
        ≤ ∑ a : Ω ⊕ Ω, 2 * (b2 a * ‖tilePhysH T st i (Sum.elim id id a).1‖ ^ 4) := Finset.sum_le_sum fun a _ => hpt a
      _ = 2 * ∑ x : Ω, st.portMass x.1 * ‖tilePhysH T st i x.1‖ ^ 4 := by
          rw [← Finset.mul_sum, Fintype.sum_sum_type, ← Finset.sum_add_distrib]
          congr 1; exact Finset.sum_congr rfl fun x _ => by simp only [Sum.elim_inl, Sum.elim_inr, id]; rw [← hb_sum x]; ring
      _ ≤ 2 * ∑ x : Ω, ‖tilePhysH T st i x.1‖ ^ 4 := mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun x _ => by nlinarith [(hpre.hpm_act x.1 x.2).2, pow_nonneg (norm_nonneg (tilePhysH T st i x.1)) 4]) (by norm_num)
      _ ≤ 2 * ((C_pre + C_pre ^ 4) * T.Hscale) := mul_le_mul_of_nonneg_left
          ((Finset.sum_coe_sort st.curSt.activeSet (fun y => ‖tilePhysH T st i y‖ ^ 4)).le.trans ((Finset.sum_le_univ_sum_of_nonneg fun _ => by positivity).trans (tilePrestate_row_l4_le hpre i))) (by norm_num)
      _ = _ := by ring
  have hElat_le : C_pre * T.t * TrialUpdates.torusInvLap H.L z_push ≤
      (4 * C_pre * (8 * (P.C_r / P.c_A) ^ 2 * (C_pre + C_pre ^ 4)) ^ ((1 : ℝ) / 3) *
        (4 * (P.C_r / P.c_A) * C_col ^ 2) ^ ((4 : ℝ) / 3)) * T.t ^ Freedman.kPar * T.Hscale := by
    have hl1 : TrialUpdates.vecL1Norm z_push ≤ 4 * (P.C_r / P.c_A) * C_col ^ 2 := by
      unfold TrialUpdates.vecL1Norm
      calc ∑ x : Torus3D H.L, ‖z_push x‖
          = ∑ x ∈ st.curSt.activeSet, ‖z_push x‖ := (Finset.sum_subset (Finset.subset_univ _) fun x _ hx => by simp [z_push, hx]).symm
        _ ≤ ∑ x : Ω, (‖z (.inl x)‖ + ‖z (.inr x)‖) := by
            rw [← Finset.sum_coe_sort st.curSt.activeSet (fun x => ‖z_push x‖)]
            exact Finset.sum_le_sum fun x _ => by simp only [z_push, x.2, ↓reduceDIte]; exact norm_add_le _ _
        _ = ∑ a : Ω ⊕ Ω, |M a * (f a - fbar)| := by
            rw [Fintype.sum_sum_type, ← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun x _ => by dsimp only [z]; rw [Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
        _ ≤ ∑ a : Ω ⊕ Ω, (M a * f a + M a * fbar) := Finset.sum_le_sum fun a _ => by
            have hfbar_nn : 0 ≤ fbar := div_nonneg (Finset.sum_nonneg fun b _ => mul_nonneg (hM_nn b) (hf_nn b)) hMtot_pos.le
            rw [abs_mul, abs_of_nonneg (hM_nn a)]
            exact (mul_le_mul_of_nonneg_left ((abs_sub _ _).trans_eq (by rw [abs_of_nonneg (hf_nn a), abs_of_nonneg hfbar_nn])) (hM_nn a)).trans_eq (mul_add _ _ _)
        _ = 2 * ∑ a : Ω ⊕ Ω, M a * f a := by
            rw [Finset.sum_add_distrib, ← Finset.sum_mul]
            have hmf : Mtot * fbar = ∑ a : Ω ⊕ Ω, M a * f a := mul_div_cancel₀ _ hMtot_pos.ne'
            change (∑ a : Ω ⊕ Ω, M a * f a) + Mtot * fbar = _; rw [hmf]; ring
        _ ≤ 4 * (P.C_r / P.c_A) * C_col ^ 2 := by linarith
    have hl2sq : Traces.vecNormSq z_push ≤ (8 * (P.C_r / P.c_A) ^ 2 * (C_pre + C_pre ^ 4)) * T.Hscale := by
      have hM_max : ∀ a, M a ≤ 2 * (P.C_r / P.c_A) ^ 2 := fun a => (hM_le2 a).trans (by
        dsimp only [P2]; rw [mul_pow, Real.sq_sqrt (hb_bd a).1]
        have h1 : b2 a * p_site (Sum.elim id id a) ^ 2 ≤ 1 * (P.C_r / P.c_A) ^ 2 :=
          mul_le_mul (hb_bd a).2 (pow_le_pow_left₀ ((div_pos hcr hCA).le.trans (hp_bd _).1) (hp_bd _).2 2) (sq_nonneg _) zero_le_one
        linarith)
      have hcent_le : Replay.diagForm M (fun a => f a - fbar) ≤ Replay.diagForm M f := by
        unfold Replay.diagForm
        have hexp : ∑ a : Ω ⊕ Ω, M a * (f a - fbar) ^ 2 = (∑ a : Ω ⊕ Ω, M a * (f a) ^ 2) - 2 * fbar * (∑ a : Ω ⊕ Ω, M a * f a) + fbar ^ 2 * Mtot := by
          have h1 : ∀ a, M a * (f a - fbar) ^ 2 = M a * (f a) ^ 2 - 2 * fbar * (M a * f a) + fbar ^ 2 * M a := fun a => by ring
          simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib]; rw [← Finset.mul_sum, ← Finset.mul_sum]
        rw [hexp]; have hmul : fbar * Mtot = ∑ a : Ω ⊕ Ω, M a * f a := div_mul_cancel₀ _ hMtot_pos.ne'
        have hsq_nn : 0 ≤ fbar ^ 2 * Mtot := mul_nonneg (sq_nonneg fbar) hMtot_pos.le
        rw [← hmul]; linarith [show 2 * fbar * (fbar * Mtot) = 2 * (fbar ^ 2 * Mtot) by ring]
      unfold Traces.vecNormSq
      calc ∑ x : Torus3D H.L, ‖z_push x‖ ^ 2
          = ∑ x ∈ st.curSt.activeSet, ‖z_push x‖ ^ 2 := (Finset.sum_subset (Finset.subset_univ _) fun x _ hx => by simp [z_push, hx]).symm
        _ ≤ ∑ x : Ω, (2 * ‖z (.inl x)‖ ^ 2 + 2 * ‖z (.inr x)‖ ^ 2) := by
            rw [← Finset.sum_coe_sort st.curSt.activeSet (fun x => ‖z_push x‖ ^ 2)]
            exact Finset.sum_le_sum fun x _ => by simp only [z_push, x.2, ↓reduceDIte]; exact (TrialConc.norm_add_sq_and_pow_four_le _ _).1
        _ = 2 * ∑ a : Ω ⊕ Ω, (M a) ^ 2 * (f a - fbar) ^ 2 := by
            rw [Fintype.sum_sum_type, ← Finset.sum_add_distrib, Finset.mul_sum]
            exact Finset.sum_congr rfl fun x _ => by dsimp only [z]; rw [Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, mul_pow, mul_pow]; ring
        _ ≤ 2 * ∑ a : Ω ⊕ Ω, (2 * (P.C_r / P.c_A) ^ 2) * (M a * (f a - fbar) ^ 2) := mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun a _ => by have := mul_le_mul_of_nonneg_right (hM_max a) (mul_nonneg (hM_nn a) (sq_nonneg (f a - fbar))); linarith) (by norm_num)
        _ = 4 * (P.C_r / P.c_A) ^ 2 * Replay.diagForm M (fun a => f a - fbar) := by rw [← Finset.mul_sum]; unfold Replay.diagForm; ring
        _ ≤ 4 * (P.C_r / P.c_A) ^ 2 * (2 * (C_pre + C_pre ^ 4) * T.Hscale) := mul_le_mul_of_nonneg_left (hcent_le.trans hdiag_le) (by positivity)
        _ = _ := by ring
    have hvn23 : (Traces.vecNorm z_push) ^ ((2 : ℝ) / 3) ≤
        (8 * (P.C_r / P.c_A) ^ 2 * (C_pre + C_pre ^ 4)) ^ ((1 : ℝ) / 3) * T.Hscale ^ ((1 : ℝ) / 3) := by
      rw [Traces.vecNorm, Real.sqrt_eq_rpow, ← Real.rpow_mul (Traces.vecNormSq_nonneg _),
        show (1 / 2 : ℝ) * (2 / 3 : ℝ) = 1 / 3 by norm_num, ← Real.mul_rpow (by positivity) hH_nn]
      exact Real.rpow_le_rpow (Traces.vecNormSq_nonneg _) hl2sq (by norm_num)
    have hl1_43 : (TrialUpdates.vecL1Norm z_push) ^ ((4 : ℝ) / 3) ≤ (4 * (P.C_r / P.c_A) * C_col ^ 2) ^ ((4 : ℝ) / 3) :=
      Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ => norm_nonneg _) hl1 (by norm_num)
    have habs1 := (TrialConc.cubic_return_exponent_absorption ht0 ht1).1
    have hsob := TrialUpdates.torus_invLaplacian_le_sobolev z_push
    calc C_pre * T.t * TrialUpdates.torusInvLap H.L z_push
        ≤ C_pre * T.t * (4 * ((8 * (P.C_r / P.c_A) ^ 2 * (C_pre + C_pre ^ 4)) ^ ((1 : ℝ) / 3) * T.Hscale ^ ((1 : ℝ) / 3)) *
          (4 * (P.C_r / P.c_A) * C_col ^ 2) ^ ((4 : ℝ) / 3)) :=
          mul_le_mul_of_nonneg_left (hsob.trans (mul_le_mul (mul_le_mul_of_nonneg_left hvn23 (by norm_num)) hl1_43
            (Real.rpow_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _) _)
            (mul_nonneg (by norm_num) (mul_nonneg (by positivity) (Real.rpow_nonneg hH_nn ((1 : ℝ) / 3)))))) (by positivity)
      _ = (4 * C_pre * (8 * (P.C_r / P.c_A) ^ 2 * (C_pre + C_pre ^ 4)) ^ ((1 : ℝ) / 3) *
          (4 * (P.C_r / P.c_A) * C_col ^ 2) ^ ((4 : ℝ) / 3)) * (T.t * T.Hscale ^ ((1 : ℝ) / 3)) := by ring
      _ ≤ (4 * C_pre * (8 * (P.C_r / P.c_A) ^ 2 * (C_pre + C_pre ^ 4)) ^ ((1 : ℝ) / 3) *
          (4 * (P.C_r / P.c_A) * C_col ^ 2) ^ ((4 : ℝ) / 3)) * (T.t ^ Freedman.kPar * T.Hscale) :=
          mul_le_mul_of_nonneg_left habs1 (by positivity)
      _ = _ := by ring
  have hfb_le : Mtot * fbar ^ 2 ≤ ((2 * (P.C_r / P.c_A) * C_col ^ 2) ^ 2 / ((3 / 8 : ℝ) * (P.c_r / P.C_A) ^ 2 / C_pre)) *
      T.t ^ Freedman.kPar * T.Hscale := by
    have heq : Mtot * fbar ^ 2 = (∑ a : Ω ⊕ Ω, M a * f a) ^ 2 / Mtot := by dsimp only [fbar]; field_simp [hMtot_pos.ne']
    have hnum := pow_le_pow_left₀ (Finset.sum_nonneg fun a _ => mul_nonneg (hM_nn a) (hf_nn a)) hMf_sum_le 2
    have h60 : T.t ^ (60 : ℝ) ≤ T.t ^ Freedman.kPar * T.Hscale := by
      unfold TileConfig.Hscale; rw [← Real.rpow_add ht0]
      exact Real.rpow_le_rpow_of_exponent_ge ht0 ht1 (by unfold Freedman.kPar Freedman.aStarPar Freedman.sPar Freedman.deltaPar; norm_num)
    rw [heq]
    calc (∑ a : Ω ⊕ Ω, M a * f a) ^ 2 / Mtot
        ≤ (2 * (P.C_r / P.c_A) * C_col ^ 2) ^ 2 / (((3 / 8 : ℝ) * (P.c_r / P.C_A) ^ 2 / C_pre) * T.t ^ (-60 : ℝ)) :=
          div_le_div₀ (by positivity) hnum (mul_pos (by positivity) (Real.rpow_pos_of_pos ht0 _)) hMtot_lo
      _ = ((2 * (P.C_r / P.c_A) * C_col ^ 2) ^ 2 / ((3 / 8 : ℝ) * (P.c_r / P.C_A) ^ 2 / C_pre)) * T.t ^ (60 : ℝ) := by
          rw [Real.rpow_neg ht0.le]; field_simp [(Real.rpow_pos_of_pos ht0 60).ne']
      _ ≤ ((2 * (P.C_r / P.c_A) * C_col ^ 2) ^ 2 / ((3 / 8 : ℝ) * (P.c_r / P.C_A) ^ 2 / C_pre)) * (T.t ^ Freedman.kPar * T.Hscale) :=
          mul_le_mul_of_nonneg_left h60 (by positivity)
      _ = _ := by ring
  exact ⟨hMtot_pos, hdiag_le, hElat_le, hfb_le⟩

/-- **Physical Cubic Return Bound**: derives
`∑ j, ∑ k, F^+_{ij} F^+_{jk} F^+_{ki} ≤ cubicReturnConst * t^k * H_scale` directly from
`hpre.hSharp_full` via `Replay.cubic_return_extraction` + `TrialConc.diagAugmented_cube_diag_eq`. -/
theorem tilePrestate_cubic_return {A_pass C_pre : ℝ} {T : TileConfig P H s l} {st : TileExecState P H T}
    (hpre : TilePrestateCond P H T A_pass C_pre st)
    (hM_dev : rowMassDevConst C_pre P.c_r P.C_r P.c_A P.C_A * T.t ^ Freedman.aStarPar ≤ 1 / 2)
    {i : Torus3D H.L} (hi : i ∈ st.curSt.activeSet) :
    let Fplus := TrialConc.diagAugmentedKernel (TrialConc.offDiagKernel (tilePhysH T st)) (C_pre ^ 2 * T.t)
    ∑ j : Torus3D H.L, ∑ k : Torus3D H.L, Fplus i j * Fplus j k * Fplus k i ≤
      cubicReturnConst C_pre P.c_r P.C_r P.c_A P.C_A * T.t ^ Freedman.kPar * T.Hscale := by
  intro Fplus
  have ht0 := T.t_pos; have ht1 := T.t_le_one; have hcr := P.hcr_pos; have hcA := P.hcA_pos
  have hCr : 0 < P.C_r := lt_of_lt_of_le hcr P.hcr_le; have hCA : 0 < P.C_A := lt_of_lt_of_le hcA P.hcA_le
  have hC0 : 0 < C_pre := lt_of_lt_of_le zero_lt_one hpre.hC_ge1
  have han := tilePrestate_physH_analytic_bounds hpre
  set C_M := rowMassDevConst C_pre P.c_r P.C_r P.c_A P.C_A
  let Ω := {x : Torus3D H.L // x ∈ st.curSt.activeSet}
  let b2 : Ω ⊕ Ω → ℝ := fun p => match p with
    | .inl x => if x.1 ∈ st.remSlots then P.w else 0
    | .inr x => if x.1 ∈ st.remSlots then P.q else st.portMass x.1
  let p_site : Ω → ℝ := fun x => TrialUpdates.pSite (st.curSt.site x.1).rExact (tileSiteA T st x.1)
  let P2 : Ω ⊕ Ω → ℝ := fun p => Real.sqrt (b2 p) * p_site (Sum.elim id id p)
  let F2 : Ω ⊕ Ω → Ω ⊕ Ω → ℝ := fun u v =>
    Real.sqrt (b2 u) * Real.sqrt (b2 v) * ‖tilePhysH T st (Sum.elim id id u).1 (Sum.elim id id v).1‖ ^ 2
  let A2 : Ω ⊕ Ω → Ω ⊕ Ω → ℝ := fun u v => P2 u * F2 u v * P2 v
  let M : Ω ⊕ Ω → ℝ := Replay.rowMass A2
  let iΩ : Ω := ⟨i, hi⟩
  let f : Ω ⊕ Ω → ℝ := fun a => if P2 a = 0 then 0 else F2 (.inr iΩ) a / P2 a
  set Mtot := ∑ a : Ω ⊕ Ω, M a
  set fbar := (∑ a : Ω ⊕ Ω, M a * f a) / Mtot
  obtain ⟨hb_bd, _, hp_bd, hM_err⟩ := tilePrestate_port2_rowMass_bounds hpre
  obtain ⟨hMtot_pos, hdiag_le, hElat_le, hfb_le⟩ := tilePrestate_cubic_return_sobolev hpre hM_dev hi
  have hM_lo : ∀ a, (1 / 2 : ℝ) * (P2 a) ^ 2 ≤ M a := fun a => by
    have h1 := (abs_le.mp (hM_err a)).1; have h2 := mul_le_mul_of_nonneg_right hM_dev (sq_nonneg (P2 a)); linarith
  have hM_hi : ∀ a, M a ≤ (1 + C_M * T.t ^ Freedman.aStarPar) * (P2 a) ^ 2 := fun a => by
    have h1 := (abs_le.mp (hM_err a)).2; linarith
  have hM_nn : ∀ a, 0 ≤ M a := fun a => (by positivity : 0 ≤ (1 / 2 : ℝ) * (P2 a) ^ 2).trans (hM_lo a)
  have hM_zero : ∀ a, P2 a = 0 → M a = 0 := fun a h0 => le_antisymm (by have := hM_hi a; rw [h0] at this; linarith) (hM_nn a)
  have hA2_sym : ∀ u v, A2 u v = A2 v u := fun u v => by
    dsimp only [A2, F2]
    have hs : ‖tilePhysH T st (Sum.elim id id u).1 (Sum.elim id id v).1‖ = ‖tilePhysH T st (Sum.elim id id v).1 (Sum.elim id id u).1‖ := by
      have := congrFun (congrFun han.1 (Sum.elim id id v).1) (Sum.elim id id u).1; rw [Matrix.transpose_apply] at this; rw [this]
    rw [hs]; ring
  have hb_inr_ge : ∀ x : Ω, (3 / 4 : ℝ) ≤ b2 (.inr x) := fun x => by
    dsimp only [b2]; split_ifs <;> [exact P.hq_lo.le; exact P.hq_lo.le.trans (hpre.hpm_act x.1 x.2).1]
  have hP2_inr_pos : ∀ x : Ω, 0 < P2 (.inr x) := fun x =>
    mul_pos (Real.sqrt_pos.mpr (by linarith [hb_inr_ge x])) (lt_of_lt_of_le (div_pos hcr hCA) (hp_bd x).1)
  let z : Ω ⊕ Ω → ℂ := fun a => ((M a * (f a - fbar) : ℝ) : ℂ)
  have hneut : ∑ a : Ω ⊕ Ω, z a = 0 := by
    rw [show ∑ a : Ω ⊕ Ω, z a = ((∑ a : Ω ⊕ Ω, M a * (f a - fbar) : ℝ) : ℂ) by simp [z]]
    rw [Complex.ofReal_eq_zero]; simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
    have hmf : Mtot * fbar = ∑ a : Ω ⊕ Ω, M a * f a := mul_div_cancel₀ _ hMtot_pos.ne'
    change (∑ a : Ω ⊕ Ω, M a * f a) - Mtot * fbar = 0; rw [hmf, sub_self]
  obtain ⟨X_z, hsharp_lb, hsharp_ub⟩ := hpre.hSharp_full z hneut
  have hdual_lb : 2 * (∑ a : Ω ⊕ Ω, M a * (f a - fbar) * (f a - fbar)) - Replay.dirichletForm A2 (fun a => f a - fbar) ≤ X_z := by
    refine (le_of_eq ?_).trans (hsharp_lb (fun a => f a - fbar))
    congr 2
  set ε : ℝ := (C_pre + C_M + C_pre * C_M) * T.t ^ Freedman.kPar
  have hC_M_nn : 0 ≤ C_M := (rowMassDevConst_pos hpre.hC_ge1 hcr hCr hcA hCA).le
  have hε_nn : 0 ≤ ε := by positivity
  let z_push : Torus3D H.L → ℂ := fun x => if hx : x ∈ st.curSt.activeSet then z (.inl ⟨x, hx⟩) + z (.inr ⟨x, hx⟩) else 0
  set E_lat : ℝ := C_pre * T.t * TrialUpdates.torusInvLap H.L z_push
  have hdual_ub : X_z ≤ (1 + ε) * Replay.diagForm M (fun a => f a - fbar) + E_lat := by
    have hsum_z : (∑ a : Ω ⊕ Ω, if P2 a = 0 then 0 else (P2 a)⁻¹ ^ 2 * ‖z a‖ ^ 2) ≤
        (1 + C_M * T.t ^ Freedman.kPar) * Replay.diagForm M (fun a => f a - fbar) := by
      have ha_le_k : T.t ^ Freedman.aStarPar ≤ T.t ^ Freedman.kPar :=
        Real.rpow_le_rpow_of_exponent_ge ht0 ht1 (by unfold Freedman.kPar Freedman.aStarPar Freedman.sPar; norm_num)
      rw [Replay.diagForm, Finset.mul_sum]; refine Finset.sum_le_sum fun a _ => ?_
      split_ifs with h0
      · rw [hM_zero a h0, zero_mul, mul_zero]
      · have hzn : ‖z a‖ ^ 2 = (M a) ^ 2 * (f a - fbar) ^ 2 := by
          dsimp only [z]; rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow]
        rw [hzn]
        have h1 : M a ≤ (1 + C_M * T.t ^ Freedman.kPar) * (P2 a) ^ 2 :=
          (hM_hi a).trans (mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _))
        have h2 := mul_le_mul_of_nonneg_right h1 (mul_nonneg (hM_nn a) (sq_nonneg (f a - fbar)))
        have h3 := mul_le_mul_of_nonneg_left h2 (sq_nonneg (P2 a)⁻¹)
        exact h3.trans_eq' (by field_simp [h0]) |>.trans_eq (by field_simp [h0])
    have hprod : (1 + C_pre * T.t ^ Freedman.kPar) * (1 + C_M * T.t ^ Freedman.kPar) ≤ 1 + ε := by
      have htk1 : T.t ^ Freedman.kPar ≤ 1 := Real.rpow_le_one ht0.le ht1 (by unfold Freedman.kPar Freedman.aStarPar Freedman.sPar; norm_num)
      have hsq : (T.t ^ Freedman.kPar) ^ 2 ≤ T.t ^ Freedman.kPar := by nlinarith [Real.rpow_nonneg ht0.le Freedman.kPar]
      have hcc := mul_le_mul_of_nonneg_left hsq (mul_nonneg hC0.le hC_M_nn)
      dsimp only [ε]; linarith [show (1 + C_pre * T.t ^ Freedman.kPar) * (1 + C_M * T.t ^ Freedman.kPar) =
        1 + (C_pre + C_M) * T.t ^ Freedman.kPar + C_pre * C_M * (T.t ^ Freedman.kPar) ^ 2 by ring]
    have hd_nn : 0 ≤ Replay.diagForm M (fun a => f a - fbar) := Finset.sum_nonneg fun a _ => mul_nonneg (hM_nn a) (sq_nonneg _)
    have h1 := mul_le_mul_of_nonneg_left hsum_z (by positivity : 0 ≤ 1 + C_pre * T.t ^ Freedman.kPar)
    have h2 := mul_le_mul_of_nonneg_right hprod hd_nn
    calc X_z ≤ (1 + C_pre * T.t ^ Freedman.kPar) * (∑ a : Ω ⊕ Ω, if P2 a = 0 then 0 else (P2 a)⁻¹ ^ 2 * ‖z a‖ ^ 2) + E_lat := hsharp_ub
      _ ≤ (1 + ε) * Replay.diagForm M (fun a => f a - fbar) + E_lat :=
          add_le_add ((h1.trans_eq (mul_assoc _ _ _).symm).trans h2) le_rfl
  have hq_ub : Replay.quadForm A2 f ≤ ε * Replay.diagForm M f + E_lat + Mtot * fbar ^ 2 :=
    Replay.cubic_return_extraction A2 hA2_sym hM_nn hMtot_pos.ne' f hε_nn hdual_lb hdual_ub
  have hoff_lb : (27 / 64 : ℝ) * ∑ j : Torus3D H.L, ∑ k : Torus3D H.L,
        TrialConc.offDiagKernel (tilePhysH T st) i j * TrialConc.offDiagKernel (tilePhysH T st) j k *
          TrialConc.offDiagKernel (tilePhysH T st) k i ≤ Replay.quadForm A2 f := by
    have hf_nn : ∀ a, 0 ≤ f a := fun a => by
      dsimp only [f]; split_ifs
      · exact le_rfl
      · exact div_nonneg (by dsimp only [F2]; positivity) (mul_nonneg (Real.sqrt_nonneg _) ((div_pos hcr hCA).le.trans (hp_bd _).1))
    have hterm_nn : ∀ a b : Ω ⊕ Ω, 0 ≤ A2 a b * f a * f b := fun a b =>
      mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) ((div_pos hcr hCA).le.trans (hp_bd _).1)) (by dsimp only [F2]; positivity))
        (mul_nonneg (Real.sqrt_nonneg _) ((div_pos hcr hCA).le.trans (hp_bd _).1))) (hf_nn a)) (hf_nn b)
    have hres_sum : ∑ j : Ω, ∑ k : Ω, A2 (.inr j) (.inr k) * f (.inr j) * f (.inr k) ≤ Replay.quadForm A2 f := by
      unfold Replay.quadForm; rw [Fintype.sum_sum_type]
      refine le_trans (Finset.sum_le_sum fun j _ => ?_)
        (le_add_of_nonneg_left (Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => hterm_nn (.inl a) b))
      rw [Fintype.sum_sum_type]
      exact le_add_of_nonneg_left (Finset.sum_nonneg fun b _ => hterm_nn (.inr j) (.inl b))
    have hres_ge : (27 / 64 : ℝ) * ∑ j : Ω, ∑ k : Ω,
          TrialConc.offDiagKernel (tilePhysH T st) i j.1 * TrialConc.offDiagKernel (tilePhysH T st) j.1 k.1 *
            TrialConc.offDiagKernel (tilePhysH T st) k.1 i ≤
        ∑ j : Ω, ∑ k : Ω, A2 (.inr j) (.inr k) * f (.inr j) * f (.inr k) := by
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun j _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun k _ => ?_
      have hjne := (hP2_inr_pos j).ne'; have hkne := (hP2_inr_pos k).ne'
      have hterm : A2 (.inr j) (.inr k) * f (.inr j) * f (.inr k) =
          b2 (.inr iΩ) * b2 (.inr j) * b2 (.inr k) *
            (‖tilePhysH T st i j.1‖ ^ 2 * ‖tilePhysH T st j.1 k.1‖ ^ 2 * ‖tilePhysH T st k.1 i‖ ^ 2) := by
        have hki : ‖tilePhysH T st i k.1‖ = ‖tilePhysH T st k.1 i‖ := by
          have := congrFun (congrFun han.1 k.1) i; rw [Matrix.transpose_apply] at this; rw [this]
        dsimp only [A2, f]; rw [ite_eq_right hjne, ite_eq_right hkne]
        have hcancel : P2 (.inr j) * F2 (.inr j) (.inr k) * P2 (.inr k) * (F2 (.inr iΩ) (.inr j) / P2 (.inr j)) * (F2 (.inr iΩ) (.inr k) / P2 (.inr k)) =
            F2 (.inr iΩ) (.inr j) * F2 (.inr j) (.inr k) * F2 (.inr iΩ) (.inr k) := by field_simp [hjne, hkne]
        rw [hcancel]; simp only [F2, iΩ, Sum.elim_inr, id]; rw [hki]
        have h1 := Real.mul_self_sqrt (hb_bd (.inr ⟨i, hi⟩)).1; have h2 := Real.mul_self_sqrt (hb_bd (.inr j)).1
        have h3 := Real.mul_self_sqrt (hb_bd (.inr k)).1
        have hs : Real.sqrt (b2 (.inr ⟨i, hi⟩)) * Real.sqrt (b2 (.inr j)) * ‖tilePhysH T st i j.1‖ ^ 2 *
            (Real.sqrt (b2 (.inr j)) * Real.sqrt (b2 (.inr k)) * ‖tilePhysH T st j.1 k.1‖ ^ 2) *
            (Real.sqrt (b2 (.inr ⟨i, hi⟩)) * Real.sqrt (b2 (.inr k)) * ‖tilePhysH T st k.1 i‖ ^ 2) =
            (Real.sqrt (b2 (.inr ⟨i, hi⟩)) * Real.sqrt (b2 (.inr ⟨i, hi⟩))) *
            (Real.sqrt (b2 (.inr j)) * Real.sqrt (b2 (.inr j))) *
            (Real.sqrt (b2 (.inr k)) * Real.sqrt (b2 (.inr k))) *
            (‖tilePhysH T st i j.1‖ ^ 2 * ‖tilePhysH T st j.1 k.1‖ ^ 2 * ‖tilePhysH T st k.1 i‖ ^ 2) := by ring
        rw [hs, h1, h2, h3]
      rw [hterm]
      have hb3 : (27 / 64 : ℝ) ≤ b2 (.inr iΩ) * b2 (.inr j) * b2 (.inr k) := by
        have h1 := hb_inr_ge iΩ; have h2 := hb_inr_ge j; have h3 := hb_inr_ge k
        nlinarith [mul_le_mul h1 h2 (by norm_num) (by linarith)]
      have ho : ∀ a b, TrialConc.offDiagKernel (tilePhysH T st) a b ≤ ‖tilePhysH T st a b‖ ^ 2 := fun a b => by
        unfold TrialConc.offDiagKernel; split_ifs <;> [exact sq_nonneg _; exact le_rfl]
      exact mul_le_mul hb3 (mul_le_mul (mul_le_mul (ho i j.1) (ho j.1 k.1) (TrialConc.offDiagKernel_nonneg _ _ _) (sq_nonneg _))
        (ho k.1 i) (TrialConc.offDiagKernel_nonneg _ _ _) (by positivity))
        (mul_nonneg (mul_nonneg (TrialConc.offDiagKernel_nonneg _ _ _) (TrialConc.offDiagKernel_nonneg _ _ _)) (TrialConc.offDiagKernel_nonneg _ _ _))
        (by linarith)
    have hact_sum : ∑ j : Torus3D H.L, ∑ k : Torus3D H.L,
          TrialConc.offDiagKernel (tilePhysH T st) i j * TrialConc.offDiagKernel (tilePhysH T st) j k *
            TrialConc.offDiagKernel (tilePhysH T st) k i =
        ∑ j : Ω, ∑ k : Ω, TrialConc.offDiagKernel (tilePhysH T st) i j.1 *
          TrialConc.offDiagKernel (tilePhysH T st) j.1 k.1 * TrialConc.offDiagKernel (tilePhysH T st) k.1 i := by
      have h0j : ∀ j, j ∉ st.curSt.activeSet → ∀ k, TrialConc.offDiagKernel (tilePhysH T st) i j *
          TrialConc.offDiagKernel (tilePhysH T st) j k * TrialConc.offDiagKernel (tilePhysH T st) k i = 0 := fun j hj k => by
        simp [TrialConc.offDiagKernel, tilePhysH, hj]
      have h0k : ∀ j k, k ∉ st.curSt.activeSet → TrialConc.offDiagKernel (tilePhysH T st) i j *
          TrialConc.offDiagKernel (tilePhysH T st) j k * TrialConc.offDiagKernel (tilePhysH T st) k i = 0 := fun j k hk => by
        simp [TrialConc.offDiagKernel, tilePhysH, hk]
      rw [← Finset.sum_subset (Finset.subset_univ st.curSt.activeSet) (fun j _ hj => Finset.sum_eq_zero fun k _ => h0j j hj k),
        ← Finset.sum_coe_sort st.curSt.activeSet]
      exact Finset.sum_congr rfl fun j _ => by
        rw [← Finset.sum_subset (Finset.subset_univ st.curSt.activeSet) (fun k _ hk => h0k j.1 k hk),
          ← Finset.sum_coe_sort st.curSt.activeSet]
    rw [hact_sum]; exact hres_ge.trans hres_sum
  have hdiag_aug := TrialConc.diagAugmented_cube_diag_eq (TrialConc.offDiagKernel (tilePhysH T st))
    (TrialConc.offDiagKernel_symm han.1) (TrialConc.offDiagKernel_diag _) (C_pre ^ 2 * T.t) i
  have hH_eq : TrialConc.rowFourthSum (TrialConc.offDiagKernel (tilePhysH T st)) i = TrialUpdates.rowFourthSumH (tilePhysH T st) i := by
    rw [rowFourthSumH_eq_erase]; unfold TrialConc.rowFourthSum TrialConc.offDiagKernel
    exact Finset.sum_congr rfl fun j hj => by rw [ite_eq_right (Ne.symm (Finset.mem_erase.mp hj).1)]; ring
  have habs := TrialConc.cubic_return_exponent_absorption ht0 ht1
  have ht3_eq : (C_pre ^ 2 * T.t) ^ 3 = C_pre ^ 6 * T.t ^ (3 : ℝ) := by
    rw [mul_pow, ← pow_mul, show T.t ^ (3 : ℝ) = T.t ^ 3 from by exact_mod_cast Real.rpow_natCast T.t 3]
  have hterm_d1 : 3 * (C_pre ^ 2 * T.t) * TrialConc.rowFourthSum (TrialConc.offDiagKernel (tilePhysH T st)) i ≤
      3 * C_pre ^ 3 * T.t ^ Freedman.kPar * T.Hscale := by
    rw [hH_eq]
    calc _ ≤ 3 * (C_pre ^ 2 * T.t) * (C_pre * T.Hscale) := mul_le_mul_of_nonneg_left (hpre.hH_cap i hi) (by positivity)
      _ = 3 * C_pre ^ 3 * (T.t * T.Hscale) := by ring
      _ ≤ 3 * C_pre ^ 3 * (T.t ^ Freedman.kPar * T.Hscale) := mul_le_mul_of_nonneg_left habs.2.1 (by positivity)
      _ = _ := by ring
  have hterm_d3 : (C_pre ^ 2 * T.t) ^ 3 ≤ C_pre ^ 6 * T.t ^ Freedman.kPar * T.Hscale := by
    calc (C_pre ^ 2 * T.t) ^ 3 = C_pre ^ 6 * T.t ^ 3 := ht3_eq
      _ ≤ C_pre ^ 6 * (T.t ^ Freedman.kPar * T.Hscale) := mul_le_mul_of_nonneg_left habs.2.2.1 (by positivity)
      _ = _ := by ring
  have hε_diag : ε * Replay.diagForm M f ≤ (C_pre + C_M + C_pre * C_M) * (2 * (C_pre + C_pre ^ 4)) * T.t ^ Freedman.kPar * T.Hscale :=
    (mul_le_mul_of_nonneg_left hdiag_le hε_nn).trans_eq (by dsimp only [ε]; ring)
  have hElat' : E_lat ≤ (4 * C_pre * (8 * (P.C_r / P.c_A) ^ 2 * (C_pre + C_pre ^ 4)) ^ ((1 : ℝ) / 3) *
      (4 * (P.C_r / P.c_A) * physColConst C_pre P.c_r P.C_r P.c_A P.C_A ^ 2) ^ ((4 : ℝ) / 3)) * T.t ^ Freedman.kPar * T.Hscale := hElat_le
  have hfb' : Mtot * fbar ^ 2 ≤ ((2 * (P.C_r / P.c_A) * physColConst C_pre P.c_r P.C_r P.c_A P.C_A ^ 2) ^ 2 /
      ((3 / 8 : ℝ) * (P.c_r / P.C_A) ^ 2 / C_pre)) * T.t ^ Freedman.kPar * T.Hscale := hfb_le
  rw [hdiag_aug]; unfold cubicReturnConst; dsimp only; linarith

/-- Explicit `B_cap`-dependent row-gain constant from `stepFillH_row_gain_le`. -/
def stepGainConst (B_cap : ℕ) (C_pre C_r c_A : ℝ) : ℝ :=
  let C_d : ℝ := 2 + C_pre + C_r
  let C_Bmax : ℝ := C_d + 2 * ((C_pre + C_r) / c_A) * C_d ^ 2
  let C_Bunm : ℝ := (C_pre + 1 + C_r) * (1 + 2 * ((C_pre + C_r) / c_A) * C_d)
  (B_cap : ℝ) ^ 2 * (C_Bmax * C_pre / c_A) + (5 * ((B_cap + 1 : ℕ) : ℝ)) ^ 6 * (C_Bunm * C_pre / c_A) +
    slotGammaMaxConst C_r c_A * C_pre

lemma stepGainConst_pos (B_cap : ℕ) {C_pre C_r c_A : ℝ} (hC : 1 ≤ C_pre) (hCr : 0 < C_r) (hcA : 0 < c_A) :
    0 < stepGainConst B_cap C_pre C_r c_A := by
  have hC0 : 0 < C_pre := by linarith
  have hgm : 0 < slotGammaMaxConst C_r c_A := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  unfold stepGainConst; dsimp only; positivity

private lemma stepGainConst_mono {B1 B2 : ℕ} (hB : B1 ≤ B2) {C_pre C_r c_A : ℝ}
    (hC : 1 ≤ C_pre) (hCr : 0 < C_r) (hcA : 0 < c_A) :
    let C_d : ℝ := 2 + C_pre + C_r
    let C_Bmax : ℝ := C_d + 2 * ((C_pre + C_r) / c_A) * C_d ^ 2
    let C_Bunm : ℝ := (C_pre + 1 + C_r) * (1 + 2 * ((C_pre + C_r) / c_A) * C_d)
    (B1 : ℝ) ^ 2 * (C_Bmax * C_pre / c_A) + (5 * ((B1 : ℝ) + 1)) ^ 6 * (C_Bunm * C_pre / c_A) +
      slotGammaMaxConst C_r c_A * C_pre ≤ stepGainConst B2 C_pre C_r c_A := by
  intro C_d C_Bmax C_Bunm
  have hC0 : 0 < C_pre := by linarith
  have hB1 : (B1 : ℝ) ≤ (B2 : ℝ) := by exact_mod_cast hB
  unfold stepGainConst; dsimp only
  have h1 := pow_le_pow_left₀ (Nat.cast_nonneg B1) hB1 2
  have h2 : (5 * ((B1 : ℝ) + 1)) ^ 6 ≤ (5 * ((B2 + 1 : ℕ) : ℝ)) ^ 6 := by
    push_cast; exact pow_le_pow_left₀ (by positivity) (by linarith) 6
  exact add_le_add (add_le_add (mul_le_mul_of_nonneg_right h1 (by positivity)) (mul_le_mul_of_nonneg_right h2 (by positivity))) le_rfl

/-- Row `ℓ⁴` bound for `stepFillH` on surviving rows: two Cauchy–Schwarz steps
plus `stepFillH_row_gain_le` give `∑_j ‖stepFillH i j‖^4 ≤ C_gain^4 * (C_pre + C_pre^4) * t^{4 β u} * H_scale`. -/
lemma stepFillH_row_gain_B_le {A_pass C_pre : ℝ} {B_cap : ℕ} {T : TileConfig P H s l} {st : TileExecState P H T}
    (hpre : TilePrestateCond P H T A_pass C_pre st) (hsm : TileStepSmallParams P H T C_pre) (hB : T.B_cap ≤ B_cap)
    {x : Torus3D H.L} (hx_rem : x ∈ st.remSlots) (hx_act : x ∈ st.curSt.activeSet)
    (hguard : (st.curSt.site x).kind = .coupled → ∀ p ∈ st.curSt.pendingSet, 10 * T.B_cap * T.R0 < ResetGeom.torusLinfDist H.L x p)
    (ξ : Bool) (ω' : TileOmega P H T) {i : Torus3D H.L} (hi : i ∈ st.curSt.activeSet \ stepZdel T st x ω') :
    ∑ δ ∈ cascadeDispBall T, ∑ δ' ∈ cascadeDispBall T, ‖stepDispC T st x ξ ω' δ δ'‖ * ‖tilePhysH T st i (x + δ)‖ ≤
      stepGainConst B_cap C_pre P.C_r P.c_A * T.t ^ (Freedman.betaPar * Freedman.uPar) := by
  have ht0 := T.t_pos; have ht1 := T.t_le_one
  have hCr : 0 < P.C_r := lt_of_lt_of_le P.hcr_pos P.hcr_le; have hcA := P.hcA_pos
  have hC0 : 0 < C_pre := lt_of_lt_of_le zero_lt_one hpre.hC_ge1
  have hx_nt : (st.curSt.site x).kind ≠ .terminal := (Finset.mem_filter.mp hx_act).2
  cases hk : (st.curSt.site x).kind with
  | terminal => exact absurd hk hx_nt
  | coupled =>
    exact (stepFillH_row_gain_le hpre hsm hx_rem hx_act (hguard hk) ξ ω' hi).trans
      (mul_le_mul_of_nonneg_right (stepGainConst_mono hB hpre.hC_ge1 hCr hcA) (Real.rpow_nonneg ht0.le _))
  | auxiliary =>
    have hdisp : ∀ δ δ', stepDispC T st x ξ ω' δ δ' = if δ = 0 ∧ δ' = 0 then slotGamma T st x ξ (omegaNextFlip T ω' x) / (Real.sqrt T.t : ℂ) else 0 := fun δ δ' => by
      unfold stepDispC; simp [hk, slotGamma]
    simp_rw [hdisp]
    rw [Finset.sum_eq_single (0 : Torus3D H.L)]
    · rw [Finset.sum_eq_single (0 : Torus3D H.L)]
      · simp only [and_self, ↓reduceIte, add_zero, norm_div, Complex.norm_of_nonneg (Real.sqrt_nonneg _)]
        have hγ := (tile_single_slot_gamma_and_c_moments hpre hsm.ht_small hsm.ht_U hsm.ht_aux hsm.ht_sec hsm.hlam_r hx_rem hx_act).2.2.2.2.2.2.2.2.2.2.2.2 ξ (omegaNextFlip T ω' x) (by simp [hk])
        have han := tilePrestate_physH_analytic_bounds hpre
        have hpow : T.t ^ Freedman.aPar ≤ T.t ^ (Freedman.betaPar * Freedman.uPar) :=
          Real.rpow_le_rpow_of_exponent_ge ht0 ht1 (by unfold Freedman.aPar Freedman.betaPar Freedman.uPar; norm_num)
        have hgm_nn : 0 ≤ slotGammaMaxConst P.C_r P.c_A := le_trans (by norm_num) (le_max_left _ _)
        have hprod := mul_le_mul (div_le_div_of_nonneg_right hγ (Real.sqrt_nonneg _)) (han.2.1 i x) (norm_nonneg _) (by positivity)
        have hle_G : slotGammaMaxConst P.C_r P.c_A * C_pre ≤ stepGainConst B_cap C_pre P.C_r P.c_A := by unfold stepGainConst; dsimp only; linarith [show 0 ≤ (B_cap : ℝ) ^ 2 * ((2 + C_pre + P.C_r + 2 * ((C_pre + P.C_r) / P.c_A) * (2 + C_pre + P.C_r) ^ 2) * C_pre / P.c_A) + (5 * ((B_cap + 1 : ℕ) : ℝ)) ^ 6 * (((C_pre + 1 + P.C_r) * (1 + 2 * ((C_pre + P.C_r) / P.c_A) * (2 + C_pre + P.C_r))) * C_pre / P.c_A) by positivity]
        calc _ ≤ slotGammaMaxConst P.C_r P.c_A * C_pre * T.t ^ Freedman.aPar := hprod.trans_eq (by field_simp [(Real.sqrt_pos.mpr ht0).ne'])
          _ ≤ stepGainConst B_cap C_pre P.C_r P.c_A * T.t ^ (Freedman.betaPar * Freedman.uPar) := mul_le_mul hle_G hpow (Real.rpow_nonneg ht0.le _) (stepGainConst_pos B_cap hpre.hC_ge1 hCr hcA).le
      · intro δ' _ hne; simp [hne]
      · intro h0; exact absurd (zero_mem_cascadeDispBall T) h0
    · intro δ _ hne; exact Finset.sum_eq_zero fun δ' _ => by simp [hne]
    · intro h0; exact absurd (zero_mem_cascadeDispBall T) h0

private lemma stepFillH_row_l4_le {A_pass C_pre : ℝ} {B_cap : ℕ} {T : TileConfig P H s l} {st : TileExecState P H T}
    (hpre : TilePrestateCond P H T A_pass C_pre st) (hsm : TileStepSmallParams P H T C_pre) (hB : T.B_cap ≤ B_cap)
    {x : Torus3D H.L} (hx_rem : x ∈ st.remSlots) (hx_act : x ∈ st.curSt.activeSet)
    (hguard : (st.curSt.site x).kind = .coupled → ∀ p ∈ st.curSt.pendingSet, 10 * T.B_cap * T.R0 < ResetGeom.torusLinfDist H.L x p)
    (ξ : Bool) (ω' : TileOmega P H T) {i : Torus3D H.L} (hi : i ∈ st.curSt.activeSet \ stepZdel T st x ω') :
    ∑ j : Torus3D H.L, ‖stepFillH T st x ξ ω' i j‖ ^ 4 ≤
      stepGainConst B_cap C_pre P.C_r P.c_A ^ 4 * (C_pre + C_pre ^ 4) *
        T.t ^ (4 * Freedman.betaPar * Freedman.uPar) * T.Hscale := by
  have ht0 := T.t_pos; have hC0 : 0 < C_pre := lt_of_lt_of_le zero_lt_one hpre.hC_ge1
  have hCr : 0 < P.C_r := lt_of_lt_of_le P.hcr_pos P.hcr_le; have hcA := P.hcA_pos
  have hH_nn : 0 ≤ T.Hscale := by unfold TileConfig.Hscale; positivity
  let S := (cascadeDispBall T) ×ˢ (cascadeDispBall T)
  let w : Torus3D H.L × Torus3D H.L → ℝ := fun p => ‖stepDispC T st x ξ ω' p.1 p.2‖ * ‖tilePhysH T st i (x + p.1)‖
  have hw_nn : ∀ p, 0 ≤ w p := fun p => mul_nonneg (norm_nonneg _) (norm_nonneg _)
  set W : ℝ := ∑ p ∈ S, w p
  have hW_nn : 0 ≤ W := Finset.sum_nonneg fun p _ => hw_nn p
  have hW_le : W ≤ stepGainConst B_cap C_pre P.C_r P.c_A * T.t ^ (Freedman.betaPar * Freedman.uPar) := by
    have hWeq : W = ∑ δ ∈ cascadeDispBall T, ∑ δ' ∈ cascadeDispBall T, ‖stepDispC T st x ξ ω' δ δ'‖ * ‖tilePhysH T st i (x + δ)‖ :=
      Finset.sum_product (cascadeDispBall T) (cascadeDispBall T) w
    rw [hWeq]; exact stepFillH_row_gain_B_le hpre hsm hB hx_rem hx_act hguard ξ ω' hi
  have hpt4 : ∀ j : Torus3D H.L, ‖stepFillH T st x ξ ω' i j‖ ^ 4 ≤ W ^ 3 * ∑ p ∈ S, w p * ‖tilePhysH T st (x + p.2) j‖ ^ 4 := fun j => by
    have htri : ‖stepFillH T st x ξ ω' i j‖ ≤ ∑ p ∈ S, w p * ‖tilePhysH T st (x + p.2) j‖ := by
      unfold stepFillH; rw [norm_neg, Finset.sum_product]
      exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun δ _ => (norm_sum_le _ _).trans (Finset.sum_le_sum fun δ' _ => by
        dsimp only [w]; rw [norm_mul, norm_mul]))
    have hcs1 : (∑ p ∈ S, w p * ‖tilePhysH T st (x + p.2) j‖) ^ 2 ≤ W * ∑ p ∈ S, w p * ‖tilePhysH T st (x + p.2) j‖ ^ 2 := by
      have h := Finset.sum_mul_sq_le_sq_mul_sq S (fun p => Real.sqrt (w p)) (fun p => Real.sqrt (w p) * ‖tilePhysH T st (x + p.2) j‖)
      convert h using 1
      · congr 1; exact Finset.sum_congr rfl fun p _ => by rw [← mul_assoc, Real.mul_self_sqrt (hw_nn p)]
      · congr 1
        · exact Finset.sum_congr rfl fun p _ => (Real.sq_sqrt (hw_nn p)).symm
        · exact Finset.sum_congr rfl fun p _ => by rw [mul_pow, Real.sq_sqrt (hw_nn p)]
    have hcs2 : (∑ p ∈ S, w p * ‖tilePhysH T st (x + p.2) j‖ ^ 2) ^ 2 ≤ W * ∑ p ∈ S, w p * ‖tilePhysH T st (x + p.2) j‖ ^ 4 := by
      have h := Finset.sum_mul_sq_le_sq_mul_sq S (fun p => Real.sqrt (w p)) (fun p => Real.sqrt (w p) * ‖tilePhysH T st (x + p.2) j‖ ^ 2)
      convert h using 1
      · congr 1; exact Finset.sum_congr rfl fun p _ => by rw [← mul_assoc, Real.mul_self_sqrt (hw_nn p)]
      · congr 1
        · exact Finset.sum_congr rfl fun p _ => (Real.sq_sqrt (hw_nn p)).symm
        · exact Finset.sum_congr rfl fun p _ => by rw [mul_pow, Real.sq_sqrt (hw_nn p)]; ring
    have h4 : (∑ p ∈ S, w p * ‖tilePhysH T st (x + p.2) j‖) ^ 4 ≤ W ^ 3 * ∑ p ∈ S, w p * ‖tilePhysH T st (x + p.2) j‖ ^ 4 := by
      rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul]
      calc ((∑ p ∈ S, w p * ‖tilePhysH T st (x + p.2) j‖) ^ 2) ^ 2
          ≤ (W * ∑ p ∈ S, w p * ‖tilePhysH T st (x + p.2) j‖ ^ 2) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) hcs1 2
        _ = W ^ 2 * (∑ p ∈ S, w p * ‖tilePhysH T st (x + p.2) j‖ ^ 2) ^ 2 := mul_pow _ _ 2
        _ ≤ W ^ 2 * (W * ∑ p ∈ S, w p * ‖tilePhysH T st (x + p.2) j‖ ^ 4) := mul_le_mul_of_nonneg_left hcs2 (sq_nonneg _)
        _ = _ := by ring
    exact (pow_le_pow_left₀ (norm_nonneg _) htri 4).trans h4
  calc ∑ j : Torus3D H.L, ‖stepFillH T st x ξ ω' i j‖ ^ 4
      ≤ ∑ j : Torus3D H.L, W ^ 3 * ∑ p ∈ S, w p * ‖tilePhysH T st (x + p.2) j‖ ^ 4 := Finset.sum_le_sum fun j _ => hpt4 j
    _ = W ^ 3 * ∑ p ∈ S, w p * ∑ j : Torus3D H.L, ‖tilePhysH T st (x + p.2) j‖ ^ 4 := by
        rw [← Finset.mul_sum, Finset.sum_comm]; congr 1; exact Finset.sum_congr rfl fun p _ => (Finset.mul_sum _ _ _).symm
    _ ≤ W ^ 3 * ∑ p ∈ S, w p * ((C_pre + C_pre ^ 4) * T.Hscale) := mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum fun p _ => mul_le_mul_of_nonneg_left (tilePrestate_row_l4_le hpre (x + p.2)) (hw_nn p)) (pow_nonneg hW_nn 3)
    _ = W ^ 4 * ((C_pre + C_pre ^ 4) * T.Hscale) := by rw [← Finset.sum_mul]; ring
    _ ≤ (stepGainConst B_cap C_pre P.C_r P.c_A * T.t ^ (Freedman.betaPar * Freedman.uPar)) ^ 4 * ((C_pre + C_pre ^ 4) * T.Hscale) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hW_nn hW_le 4) (mul_nonneg (by positivity) hH_nn)
    _ = stepGainConst B_cap C_pre P.C_r P.c_A ^ 4 * (C_pre + C_pre ^ 4) * T.t ^ (4 * Freedman.betaPar * Freedman.uPar) * T.Hscale := by
        rw [mul_pow, ← Real.rpow_natCast (T.t ^ _) 4, ← Real.rpow_mul ht0.le]
        have h4 : Freedman.betaPar * Freedman.uPar * (4 : ℕ) = 4 * Freedman.betaPar * Freedman.uPar := by push_cast; ring
        rw [h4]; ring

/-- Explicit constants for Channel 2 (`H_i`): jump, quadratic helper, drift, and variance. -/
def constJumpH (B_cap : ℕ) (C_pre C_r c_A : ℝ) : ℝ :=
  let G := stepGainConst B_cap C_pre C_r c_A
  let H0 := C_pre + C_pre ^ 4
  4 * C_pre ^ ((3 : ℝ) / 4) * G * H0 ^ ((1 : ℝ) / 4) +
    8 * Real.sqrt C_pre * G ^ 2 * Real.sqrt H0 + 11 * G ^ 4 * H0 +
    8 * (5 * ((B_cap + 1 : ℕ) : ℝ)) ^ 3 * C_pre ^ 4

def constQuadH (B_cap : ℕ) (C_pre c_r C_r c_A C_A : ℝ) : ℝ :=
  let C_col := physColConst C_pre c_r C_r c_A C_A
  let C_d := 2 + C_pre + C_r
  let C₀ := max ((C_d + 2 * ((C_pre + C_r) / c_A) * C_d ^ 2) / c_A) (slotGammaMaxConst C_r c_A)
  let C₁c := 4 * (C_pre + 1 + 2 * C_r) / c_A
  let K := 4 * (C₁c + C₁c ^ 2 + 2 * C₀ + 4 * C₀ ^ 2)
  let G := stepGainConst B_cap C_pre C_r c_A
  let M5 := (5 * ((B_cap + 1 : ℕ) : ℝ)) ^ 3
  let H0 := C_pre + C_pre ^ 4
  max (4 * cubicReturnConst C_pre c_r C_r c_A C_A + 2 * C_pre ^ 2 * K * C_col ^ 4 * M5 ^ 10)
    (max (8 * slotGammaFourthConst C_r c_A * H0 ^ 2 + 8 * (G + slotGammaMaxConst C_r c_A * C_pre) ^ 2 * C_pre ^ 2 * K * C_col ^ 4 * M5 ^ 10)
      (16 * M5 * H0 + 64 * slotGammaFourthConst C_r c_A * H0 ^ 2 + 64 * (G + slotGammaMaxConst C_r c_A * C_pre) ^ 2 * C_pre ^ 2 * K * C_col ^ 4 * M5 ^ 10))

def constMeanH (B_cap : ℕ) (C_pre c_r C_r c_A C_A : ℝ) : ℝ :=
  let C_col := physColConst C_pre c_r C_r c_A C_A
  let C_8 := physGramConst C_pre c_r C_r c_A C_A
  let C_d := 2 + C_pre + C_r
  let C₀ := max ((C_d + 2 * ((C_pre + C_r) / c_A) * C_d ^ 2) / c_A) (slotGammaMaxConst C_r c_A)
  let C₁c := 4 * (C_pre + 1 + 2 * C_r) / c_A
  let K := 4 * (C₁c + C₁c ^ 2 + 2 * C₀ + 4 * C₀ ^ 2)
  let M5 := (5 * ((B_cap + 1 : ℕ) : ℝ)) ^ 3
  let H0 := C_pre + C_pre ^ 4
  4 * Real.sqrt C_pre * (Real.sqrt 2 * C_8 * slotGammaMeanConst C_pre C_r c_A * Real.sqrt (4 + C_pre ^ 4 + C_pre ^ 2 + C_col ^ 2)) +
    8 * slotGammaMaxConst C_r c_A * C_pre ^ 2 * C_col * Real.sqrt H0 * M5 +
    4 * K * C_col ^ 3 * Real.sqrt H0 * M5 ^ 8 +
    12 * constQuadH B_cap C_pre c_r C_r c_A C_A

def constVarH (B_cap : ℕ) (C_pre c_r C_r c_A C_A : ℝ) : ℝ :=
  (48 * C_pre + 36 * constJumpH B_cap C_pre C_r c_A) * constQuadH B_cap C_pre c_r C_r c_A C_A

lemma constH_pos (B_cap : ℕ) {C_pre c_r C_r c_A C_A : ℝ}
    (hC : 1 ≤ C_pre) (hcr : 0 < c_r) (hCr : c_r ≤ C_r) (hcA : 0 < c_A) (hCA : c_A ≤ C_A) :
    0 < constJumpH B_cap C_pre C_r c_A ∧
    0 < constQuadH B_cap C_pre c_r C_r c_A C_A ∧
    0 < constMeanH B_cap C_pre c_r C_r c_A C_A ∧
    0 < constVarH B_cap C_pre c_r C_r c_A C_A := by
  have hC0 : 0 < C_pre := by linarith
  have hCr0 : 0 < C_r := lt_of_lt_of_le hcr hCr
  have hCA0 : 0 < C_A := lt_of_lt_of_le hcA hCA
  have hG := stepGainConst_pos B_cap hC hCr0 hcA
  have hcub := cubicReturnConst_pos hC hcr hCr hcA hCA
  have hj : 0 < constJumpH B_cap C_pre C_r c_A := by unfold constJumpH; dsimp only; positivity
  have hq : 0 < constQuadH B_cap C_pre c_r C_r c_A C_A := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  have hgm : 0 < slotGammaMaxConst C_r c_A := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hg1 : 0 < slotGammaMeanConst C_pre C_r c_A := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have h8 := physGramConst_pos hC hcr hCr hcA hCA
  have hcol := physColConst_pos hC hcr hCr hcA hCA
  have hm : 0 < constMeanH B_cap C_pre c_r C_r c_A C_A := by unfold constMeanH; dsimp only; positivity
  have hv : 0 < constVarH B_cap C_pre c_r C_r c_A C_A := by unfold constVarH; positivity
  exact ⟨hj, hq, hm, hv⟩

/-- Deterministic pointwise single-step jump bound for `H_i`. -/
private lemma step_H_pointwise_jump_le {A_pass C_pre : ℝ} {B_cap : ℕ} {T : TileConfig P H s l}
    (st0 : GlobalStageState H.L) (initSign : Torus3D H.L → Bool)
    {k : ℕ} (hk : k < T.numSlots) (hB : T.B_cap ≤ B_cap) (hC_ge1 : 1 ≤ C_pre)
    (hpre_k : ∀ ω, (runTilePrefix T st0 initSign A_pass k ω).stopped = false →
      TilePrestateCond P H T A_pass C_pre (runTilePrefix T st0 initSign A_pass k ω))
    (hsm : TileStepSmallParams P H T C_pre) (i : Torus3D H.L) (ω : TileOmega P H T) :
    |(runTilePrefix T st0 initSign A_pass (k + 1) ω).recH i -
        (runTilePrefix T st0 initSign A_pass k ω).recH i| ≤
      constJumpH B_cap C_pre P.C_r P.c_A * T.t ^ (100 * Freedman.sPar) * T.Hscale := by
  have ht0 := T.t_pos; have ht1 := T.t_le_one
  have hCr : 0 < P.C_r := lt_of_lt_of_le P.hcr_pos P.hcr_le; have hcA := P.hcA_pos
  have hC0 : 0 < C_pre := by linarith
  have hH_nn : 0 ≤ T.Hscale := by unfold TileConfig.Hscale; positivity
  have hG_pos := stepGainConst_pos B_cap hC_ge1 hCr hcA
  cases hstop : (runTilePrefix T st0 initSign A_pass k ω).stopped
  · set st := runTilePrefix T st0 initSign A_pass k ω
    have hpre := hpre_k ω hstop
    have hlen := (runTilePrefix_remSlots_invariants T st0 initSign A_pass k ω).1 hstop hk.le
    set x := st.remSlots[(omegaLehmer T ω ⟨k, hk⟩).val]'(by rw [hlen]; exact (omegaLehmer T ω ⟨k, hk⟩).isLt)
    have hself := stepOverride_self T st0 initSign A_pass hk ω
    have hdec := stepTileExec_step_decomp st0 initSign hk ω hstop hpre hsm (omegaLehmer T ω ⟨k, hk⟩) (omegaAuxBit T ω ⟨k, hk⟩) (fun c => ω c.1)
    simp only [hself] at hdec
    rw [hdec.2.2.2.2.2.1 i, hdec.1]
    by_cases hi : i ∈ st.curSt.activeSet \ stepZdel T st x ω
    · rw [ite_eq_left hi]
      have hiA : i ∈ st.curSt.activeSet := (Finset.mem_sdiff.mp hi).1
      have hx_rem : x ∈ st.remSlots := List.getElem_mem _
      by_cases hx_act : x ∈ st.curSt.activeSet
      · have hguard := runTilePrefix_coupled_guard_sep T st0 initSign A_pass k ω x hx_rem
        set ξ := omegaAuxBit T ω ⟨k, hk⟩
        have hsd := TrialConc.fourthSum_step_decomp (fun j => tilePhysH T st i j) (fun j => stepFillH T st x ξ ω i j) i
        have hlj := TrialConc.fourthSum_linear_and_jump_bounds (fun j => tilePhysH T st i j) (fun j => stepFillH T st x ξ ω i j) i
        have hd4 := stepFillH_row_l4_le hpre hsm hB hx_rem hx_act hguard ξ ω hi
        have hd4_er : ∑ j ∈ Finset.univ.erase i, ‖stepFillH T st x ξ ω i j‖ ^ 4 ≤
            stepGainConst B_cap C_pre P.C_r P.c_A ^ 4 * (C_pre + C_pre ^ 4) *
              T.t ^ (4 * Freedman.betaPar * Freedman.uPar) * T.Hscale :=
          (Finset.sum_le_univ_sum_of_nonneg fun _ => by positivity).trans hd4
        have hHi : ∑ j ∈ Finset.univ.erase i, ‖tilePhysH T st i j‖ ^ 4 ≤ C_pre * T.Hscale := by
          rw [← rowFourthSumH_eq_erase]; exact hpre.hH_cap i hiA
        have hsum_eq : ∑ j ∈ Finset.univ.erase i, (‖tilePhysH T st i j + stepFillH T st x ξ ω i j‖ ^ 4 - ‖tilePhysH T st i j‖ ^ 4) =
            (∑ j ∈ Finset.univ.erase i, ‖tilePhysH T st i j + stepFillH T st x ξ ω i j‖ ^ 4) -
              (∑ j ∈ Finset.univ.erase i, ‖tilePhysH T st i j‖ ^ 4) := Finset.sum_sub_distrib _ _
        rw [hsum_eq, hsd.1]
        set G := stepGainConst B_cap C_pre P.C_r P.c_A; set H0 := C_pre + C_pre ^ 4
        have hbu_le : T.t ^ (Freedman.betaPar * Freedman.uPar) ≤ T.t ^ (100 * Freedman.sPar) :=
          Real.rpow_le_rpow_of_exponent_ge ht0 ht1 (by unfold Freedman.betaPar Freedman.uPar Freedman.sPar; norm_num)
        have h2bu_le : T.t ^ (2 * Freedman.betaPar * Freedman.uPar) ≤ T.t ^ (100 * Freedman.sPar) :=
          Real.rpow_le_rpow_of_exponent_ge ht0 ht1 (by unfold Freedman.betaPar Freedman.uPar Freedman.sPar; norm_num)
        have h4bu_le : T.t ^ (4 * Freedman.betaPar * Freedman.uPar) ≤ T.t ^ (100 * Freedman.sPar) :=
          Real.rpow_le_rpow_of_exponent_ge ht0 ht1 (by unfold Freedman.betaPar Freedman.uPar Freedman.sPar; norm_num)
        have hL_bd : |4 * ∑ j ∈ Finset.univ.erase i, ‖tilePhysH T st i j‖ ^ 2 * (star (tilePhysH T st i j) * stepFillH T st x ξ ω i j).re| ≤
            4 * C_pre ^ ((3 : ℝ) / 4) * G * H0 ^ ((1 : ℝ) / 4) * T.t ^ (100 * Freedman.sPar) * T.Hscale := by
          have h1 := Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ => by positivity) hHi (by norm_num : (0 : ℝ) ≤ 3 / 4)
          have h2 := Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ => by positivity) hd4_er (by norm_num : (0 : ℝ) ≤ 1 / 4)
          rw [Real.mul_rpow hC0.le hH_nn] at h1
          rw [Real.mul_rpow (by positivity) hH_nn, Real.mul_rpow (by positivity) (Real.rpow_nonneg ht0.le _),
            Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast G 4, ← Real.rpow_mul hG_pos.le,
            ← Real.rpow_mul ht0.le] at h2
          have hG4 : G ^ ((4 : ℕ) * ((1 : ℝ) / 4)) = G := by push_cast; norm_num
          have hbu4 : T.t ^ (4 * Freedman.betaPar * Freedman.uPar * (1 / 4)) = T.t ^ (Freedman.betaPar * Freedman.uPar) := by congr 1; ring
          rw [hG4, hbu4] at h2
          have hH_pos : 0 < T.Hscale := Real.rpow_pos_of_pos ht0 _
          have hH34 : T.Hscale ^ ((3 : ℝ) / 4) * T.Hscale ^ ((1 : ℝ) / 4) = T.Hscale := by
            rw [← Real.rpow_add hH_pos]; norm_num
          calc _ ≤ 4 * (C_pre ^ ((3 : ℝ) / 4) * T.Hscale ^ ((3 : ℝ) / 4)) *
                (G * H0 ^ ((1 : ℝ) / 4) * T.t ^ (Freedman.betaPar * Freedman.uPar) * T.Hscale ^ ((1 : ℝ) / 4)) :=
                hlj.2.2.1.trans (mul_le_mul (mul_le_mul_of_nonneg_left h1 (by norm_num)) h2
                  (Real.rpow_nonneg (Finset.sum_nonneg fun _ _ => by positivity) _)
                  (mul_nonneg (by norm_num) (mul_nonneg (by positivity) (Real.rpow_nonneg hH_nn ((3 : ℝ) / 4)))))
            _ = 4 * C_pre ^ ((3 : ℝ) / 4) * G * H0 ^ ((1 : ℝ) / 4) * T.t ^ (Freedman.betaPar * Freedman.uPar) *
                (T.Hscale ^ ((3 : ℝ) / 4) * T.Hscale ^ ((1 : ℝ) / 4)) := by ring
            _ = 4 * C_pre ^ ((3 : ℝ) / 4) * G * H0 ^ ((1 : ℝ) / 4) * T.t ^ (Freedman.betaPar * Freedman.uPar) * T.Hscale := by rw [hH34]
            _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hbu_le (by positivity)) hH_nn
        have hhd_bd : ∑ j ∈ Finset.univ.erase i, ‖tilePhysH T st i j‖ ^ 2 * ‖stepFillH T st x ξ ω i j‖ ^ 2 ≤
            Real.sqrt C_pre * G ^ 2 * Real.sqrt H0 * T.t ^ (100 * Freedman.sPar) * T.Hscale := by
          have h1 := Real.sqrt_le_sqrt hHi; have h2 := Real.sqrt_le_sqrt hd4_er
          rw [Real.sqrt_mul hC0.le] at h1
          have hsqt : Real.sqrt (T.t ^ (4 * Freedman.betaPar * Freedman.uPar)) = T.t ^ (2 * Freedman.betaPar * Freedman.uPar) := by
            rw [Real.sqrt_eq_rpow, ← Real.rpow_mul ht0.le]; congr 1; ring
          rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
            show Real.sqrt (G ^ 4) = G ^ 2 by rw [show G ^ 4 = (G ^ 2) ^ 2 by ring, Real.sqrt_sq (sq_nonneg _)], hsqt] at h2
          calc _ ≤ (Real.sqrt C_pre * Real.sqrt T.Hscale) * (G ^ 2 * Real.sqrt H0 * T.t ^ (2 * Freedman.betaPar * Freedman.uPar) * Real.sqrt T.Hscale) :=
                hlj.2.2.2.trans (mul_le_mul h1 h2 (Real.sqrt_nonneg _) (by positivity))
            _ = Real.sqrt C_pre * G ^ 2 * Real.sqrt H0 * T.t ^ (2 * Freedman.betaPar * Freedman.uPar) * (Real.sqrt T.Hscale * Real.sqrt T.Hscale) := by ring
            _ = Real.sqrt C_pre * G ^ 2 * Real.sqrt H0 * T.t ^ (2 * Freedman.betaPar * Freedman.uPar) * T.Hscale := by rw [Real.mul_self_sqrt hH_nn]
            _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2bu_le (by positivity)) hH_nn
        have hd4_s : ∑ j : Torus3D H.L, ‖stepFillH T st x ξ ω i j‖ ^ 4 ≤ G ^ 4 * H0 * T.t ^ (100 * Freedman.sPar) * T.Hscale :=
          hd4.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h4bu_le (by positivity)) hH_nn)
        have hV_bd : ∑ j ∈ stepZdel T st x ω, ‖tilePhysH T st i j + stepFillH T st x ξ ω i j‖ ^ 4 ≤
            (8 * (5 * ((B_cap + 1 : ℕ) : ℝ)) ^ 3 * C_pre ^ 4 + 8 * G ^ 4 * H0) * T.t ^ (100 * Freedman.sPar) * T.Hscale := by
          have han := tilePrestate_physH_analytic_bounds hpre
          have hsub : stepZdel T st x ω ⊆ Finset.univ.filter (fun z => ResetGeom.torusLinfDist H.L x z ≤ (T.B_cap + 1) * T.R0) :=
            fun z hz => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdec.2.2.1 z hz⟩
          have hZ_card : ((stepZdel T st x ω).card : ℝ) ≤ (5 * ((B_cap + 1 : ℕ) : ℝ)) ^ 3 * T.t ^ (-(3 * Freedman.uPar)) := by
            have h1 : ((stepZdel T st x ω).card : ℝ) ≤ (((2 * ((T.B_cap + 1) * T.R0) + 1) ^ 3 : ℕ) : ℝ) := by
              exact_mod_cast (Finset.card_le_card hsub).trans (card_torusLinfBall_le H.L x ((T.B_cap + 1) * T.R0))
            have hB_cast : ((T.B_cap + 1 : ℕ) : ℝ) ≤ ((B_cap + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ hB
            exact h1.trans ((m_ball_rpow_le T).trans (mul_le_mul_of_nonneg_right
              (pow_le_pow_left₀ (by positivity) (by push_cast at hB_cast ⊢; linarith) 3) (Real.rpow_nonneg ht0.le _)))
          have hpowV : T.t ^ (-(3 * Freedman.uPar)) * T.t ^ 2 ≤ T.t ^ (100 * Freedman.sPar) * T.Hscale := by
            unfold TileConfig.Hscale; rw [← Real.rpow_natCast T.t 2, ← Real.rpow_add ht0, ← Real.rpow_add ht0]
            exact Real.rpow_le_rpow_of_exponent_ge ht0 ht1 (by unfold Freedman.uPar Freedman.sPar Freedman.deltaPar; norm_num)
          have hV1 : ∑ j ∈ stepZdel T st x ω, ‖tilePhysH T st i j‖ ^ 4 ≤ (5 * ((B_cap + 1 : ℕ) : ℝ)) ^ 3 * C_pre ^ 4 * T.t ^ (100 * Freedman.sPar) * T.Hscale := by
            calc _ ≤ ∑ _j ∈ stepZdel T st x ω, (C_pre * Real.sqrt T.t) ^ 4 := Finset.sum_le_sum fun j _ => pow_le_pow_left₀ (norm_nonneg _) (han.2.1 i j) 4
              _ = ((stepZdel T st x ω).card : ℝ) * (C_pre ^ 4 * T.t ^ 2) := by
                  rw [Finset.sum_const, nsmul_eq_mul, mul_pow, show (Real.sqrt T.t) ^ 4 = T.t ^ 2 by rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, Real.sq_sqrt ht0.le]]
              _ ≤ ((5 * ((B_cap + 1 : ℕ) : ℝ)) ^ 3 * T.t ^ (-(3 * Freedman.uPar))) * (C_pre ^ 4 * T.t ^ 2) := mul_le_mul_of_nonneg_right hZ_card (by positivity)
              _ = (5 * ((B_cap + 1 : ℕ) : ℝ)) ^ 3 * C_pre ^ 4 * (T.t ^ (-(3 * Freedman.uPar)) * T.t ^ 2) := by ring
              _ ≤ (5 * ((B_cap + 1 : ℕ) : ℝ)) ^ 3 * C_pre ^ 4 * (T.t ^ (100 * Freedman.sPar) * T.Hscale) := mul_le_mul_of_nonneg_left hpowV (by positivity)
              _ = _ := by ring
          calc ∑ j ∈ stepZdel T st x ω, ‖tilePhysH T st i j + stepFillH T st x ξ ω i j‖ ^ 4
              ≤ ∑ j ∈ stepZdel T st x ω, (8 * ‖tilePhysH T st i j‖ ^ 4 + 8 * ‖stepFillH T st x ξ ω i j‖ ^ 4) :=
                Finset.sum_le_sum fun j _ => (TrialConc.norm_add_sq_and_pow_four_le _ _).2
            _ = 8 * (∑ j ∈ stepZdel T st x ω, ‖tilePhysH T st i j‖ ^ 4) + 8 * ∑ j ∈ stepZdel T st x ω, ‖stepFillH T st x ξ ω i j‖ ^ 4 := by
                rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
            _ ≤ 8 * ((5 * ((B_cap + 1 : ℕ) : ℝ)) ^ 3 * C_pre ^ 4 * T.t ^ (100 * Freedman.sPar) * T.Hscale) +
                8 * (G ^ 4 * H0 * T.t ^ (100 * Freedman.sPar) * T.Hscale) :=
                add_le_add (mul_le_mul_of_nonneg_left hV1 (by norm_num))
                  (mul_le_mul_of_nonneg_left ((Finset.sum_le_univ_sum_of_nonneg fun _ => by positivity).trans hd4_s) (by norm_num))
            _ = _ := by ring
        have hV_nn : 0 ≤ ∑ j ∈ stepZdel T st x ω, ‖tilePhysH T st i j + stepFillH T st x ξ ω i j‖ ^ 4 := Finset.sum_nonneg fun _ _ => by positivity
        have hV_abs : |∑ j ∈ stepZdel T st x ω, ‖tilePhysH T st i j + stepFillH T st x ξ ω i j‖ ^ 4| ≤
            (8 * (5 * ((B_cap + 1 : ℕ) : ℝ)) ^ 3 * C_pre ^ 4 + 8 * G ^ 4 * H0) * T.t ^ (100 * Freedman.sPar) * T.Hscale := by
          rw [abs_of_nonneg hV_nn]; exact hV_bd
        set L_i := 4 * ∑ j ∈ Finset.univ.erase i, ‖tilePhysH T st i j‖ ^ 2 * (star (tilePhysH T st i j) * stepFillH T st x ξ ω i j).re
        set Q_i := (∑ j ∈ Finset.univ.erase i, ‖tilePhysH T st i j + stepFillH T st x ξ ω i j‖ ^ 4) - (∑ j ∈ Finset.univ.erase i, ‖tilePhysH T st i j‖ ^ 4) - L_i
        have htri : |L_i + Q_i - ∑ j ∈ stepZdel T st x ω, ‖tilePhysH T st i j + stepFillH T st x ξ ω i j‖ ^ 4| ≤
            |L_i| + |Q_i| + (8 * (5 * ((B_cap + 1 : ℕ) : ℝ)) ^ 3 * C_pre ^ 4 + 8 * G ^ 4 * H0) * T.t ^ (100 * Freedman.sPar) * T.Hscale :=
          (abs_sub (L_i + Q_i) _).trans (add_le_add (abs_add_le L_i Q_i) hV_abs)
        have hQ_bd := hsd.2.trans (add_le_add (mul_le_mul_of_nonneg_left hhd_bd (by norm_num))
          (mul_le_mul_of_nonneg_left ((Finset.sum_le_univ_sum_of_nonneg fun _ => by positivity).trans hd4_s) (by norm_num)))
        unfold constJumpH; dsimp only; linarith
      · have ht : (st.curSt.site x).kind = .terminal := by by_contra h; exact hx_act (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
        have hfill0 : ∀ j, stepFillH T st x (omegaAuxBit T ω ⟨k, hk⟩) ω i j = 0 := fun j => by unfold stepFillH; simp [stepDispC, ht]
        have hZ0 : stepZdel T st x ω = ∅ := by unfold stepZdel; simp [ht]
        have hzero : ∑ j ∈ Finset.univ.erase i, (‖tilePhysH T st i j + stepFillH T st x (omegaAuxBit T ω ⟨k, hk⟩) ω i j‖ ^ 4 - ‖tilePhysH T st i j‖ ^ 4) = 0 :=
          Finset.sum_eq_zero fun j _ => by rw [hfill0 j, add_zero, sub_self]
        rw [hzero, hZ0, Finset.sum_empty, sub_self, abs_zero]
        exact mul_nonneg (mul_nonneg (constH_pos B_cap hC_ge1 P.hcr_pos P.hcr_le hcA P.hcA_le).1.le (Real.rpow_nonneg ht0.le _)) hH_nn
    · rw [ite_eq_right hi, abs_zero]
      exact mul_nonneg (mul_nonneg (constH_pos B_cap hC_ge1 P.hcr_pos P.hcr_le hcA P.hcA_le).1.le (Real.rpow_nonneg ht0.le _)) hH_nn
  · change |(stepTileExec T A_pass ω (runTilePrefix T st0 initSign A_pass k ω)).recH i - (runTilePrefix T st0 initSign A_pass k ω).recH i| ≤ _
    rw [(stepTileExec_stopped_increments_zero T A_pass ω _ hstop).2.2.2.1, sub_self, abs_zero]
    exact mul_nonneg (mul_nonneg (constH_pos B_cap hC_ge1 P.hcr_pos P.hcr_le hcA P.hcA_le).1.le (Real.rpow_nonneg ht0.le _)) hH_nn

/-- Shared cascade-error `∑_idx 𝔼[∑_j ‖stepFillH - d0‖^2]` bound (factored out to keep proofs small & fast). -/
lemma step_H_err_l2_sum_le {A_pass C_pre : ℝ} {B_cap : ℕ} {T : TileConfig P H s l}
    (st0 : GlobalStageState H.L) (initSign : Torus3D H.L → Bool)
    {k : ℕ} (hk : k < T.numSlots) (hB : T.B_cap ≤ B_cap)
    (i : Torus3D H.L) (ω : TileOmega P H T)
    (hstop : (runTilePrefix T st0 initSign A_pass k ω).stopped = false)
    (hpre : TilePrestateCond P H T A_pass C_pre (runTilePrefix T st0 initSign A_pass k ω))
    (hsm : TileStepSmallParams P H T C_pre) :
    let st := runTilePrefix T st0 initSign A_pass k ω
    let hlen := (runTilePrefix_remSlots_invariants T st0 initSign A_pass k ω).1 hstop hk.le
    let Srest := stepRestCoords T st0 initSign A_pass k hk ω
    let wt := fun u : (c : {c // c ∈ Srest}) → TileVal H.L T.numSlots T.U_phys (H.m - s) c.1 => ∏ c, (tileP T).margin c.1 (u c)
    let C_col := physColConst C_pre P.c_r P.C_r P.c_A P.C_A
    let C_d := 2 + C_pre + P.C_r
    let C₀ := max ((C_d + 2 * ((C_pre + P.C_r) / P.c_A) * C_d ^ 2) / P.c_A) (slotGammaMaxConst P.C_r P.c_A)
    let C₁c := 4 * (C_pre + 1 + 2 * P.C_r) / P.c_A
    let K := 4 * (C₁c + C₁c ^ 2 + 2 * C₀ + 4 * C₀ ^ 2)
    let M5 : ℝ := (5 * ((B_cap + 1 : ℕ) : ℝ)) ^ 3
    ∑ idx : Fin (T.numSlots - k), (2⁻¹ : ℝ) * ∑ ξ : Bool, ∑ u, wt u *
      (let x := st.remSlots[idx.val]'(by rw [hlen]; exact idx.isLt)
       let ω' := stepOverride T st0 initSign A_pass k hk ω idx ξ u
       ∑ j : Torus3D H.L, ‖stepFillH T st x ξ ω' i j - (-(stepIdealC T st x ξ ω' 0 0) * tilePhysH T st i x * tilePhysH T st x j)‖ ^ 2) ≤
      K * C_col ^ 4 * M5 ^ 10 * T.t ^ (1 - 4 * Freedman.aPar - 30 * Freedman.uPar) := by
  intro st hlen Srest wt C_col C_d C₀ C₁c K M5
  have ht0 := T.t_pos; have hcr := P.hcr_pos; have hcA := P.hcA_pos
  have hCr : 0 < P.C_r := lt_of_lt_of_le hcr P.hcr_le; have hC0 : 0 < C_pre := lt_of_lt_of_le zero_lt_one hpre.hC_ge1
  have hC0_nn : 0 ≤ C₀ := le_trans (by positivity) (le_max_left _ _)
  have hwt_nn : ∀ u, 0 ≤ wt u := fun u => Finset.prod_nonneg fun c _ => (tileP T).margin_nonneg c.1 (u c)
  have hnd : st.remSlots.Nodup := (runTilePrefix_remSlots_invariants T st0 initSign A_pass k ω).2
  have han := tilePrestate_physH_analytic_bounds hpre
  set m_ball : ℝ := (((2 * ((T.B_cap + 1) * T.R0) + 1) ^ 3 : ℕ) : ℝ)
  have hB_cast : ((T.B_cap + 1 : ℕ) : ℝ) ≤ ((B_cap + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ hB
  have hm_B : m_ball ≤ M5 * T.t ^ (-(3 * Freedman.uPar)) :=
    (m_ball_rpow_le T).trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (by push_cast at hB_cast ⊢; linarith) 3) (Real.rpow_nonneg ht0.le _))
  have hslot : ∀ idx : Fin (T.numSlots - k), let x := st.remSlots[idx.val]'(by rw [hlen]; exact idx.isLt)
      (2⁻¹ : ℝ) * ∑ ξ : Bool, ∑ u, wt u *
        ∑ j : Torus3D H.L, ‖stepFillH T st x ξ (stepOverride T st0 initSign A_pass k hk ω idx ξ u) i j -
          (-(stepIdealC T st x ξ (stepOverride T st0 initSign A_pass k hk ω idx ξ u) 0 0) * tilePhysH T st i x * tilePhysH T st x j)‖ ^ 2 ≤
        K * C_col ^ 2 * m_ball ^ 8 * T.t ^ (1 - 4 * Freedman.aPar) * ∑ δ ∈ cascadeDispBall T, ∑ _δ' ∈ cascadeDispBall T, ‖tilePhysH T st i (x + δ)‖ ^ 2 := fun idx => by
    intro x; have hx_rem : x ∈ st.remSlots := List.getElem_mem _
    by_cases hx_act : x ∈ st.curSt.activeSet
    · have hpt : ∀ ξ u, ∑ j : Torus3D H.L, ‖stepFillH T st x ξ (stepOverride T st0 initSign A_pass k hk ω idx ξ u) i j -
            (-(stepIdealC T st x ξ (stepOverride T st0 initSign A_pass k hk ω idx ξ u) 0 0) * tilePhysH T st i x * tilePhysH T st x j)‖ ^ 2 ≤
          m_ball ^ 2 * C_col ^ 2 * ∑ δ ∈ cascadeDispBall T, ∑ δ' ∈ cascadeDispBall T,
            ‖stepDispC T st x ξ (stepOverride T st0 initSign A_pass k hk ω idx ξ u) δ δ' -
              stepIdealC T st x ξ (stepOverride T st0 initSign A_pass k hk ω idx ξ u) δ δ'‖ ^ 2 * ‖tilePhysH T st i (x + δ)‖ ^ 2 := fun ξ u => by
        set ω' := stepOverride T st0 initSign A_pass k hk ω idx ξ u
        have hj_bd : ∀ j : Torus3D H.L, ‖stepFillH T st x ξ ω' i j - (-(stepIdealC T st x ξ ω' 0 0) * tilePhysH T st i x * tilePhysH T st x j)‖ ^ 2 ≤
            m_ball ^ 2 * ∑ δ ∈ cascadeDispBall T, ∑ δ' ∈ cascadeDispBall T,
              ‖stepDispC T st x ξ ω' δ δ' - stepIdealC T st x ξ ω' δ δ'‖ ^ 2 * ‖tilePhysH T st i (x + δ)‖ ^ 2 * ‖tilePhysH T st (x + δ') j‖ ^ 2 := fun j => by
          have hid : -(stepIdealC T st x ξ ω' 0 0) * tilePhysH T st i x * tilePhysH T st x j =
              -∑ δ ∈ cascadeDispBall T, ∑ δ' ∈ cascadeDispBall T, stepIdealC T st x ξ ω' δ δ' * tilePhysH T st i (x + δ) * tilePhysH T st (x + δ') j := by
            rw [Finset.sum_eq_single (0 : Torus3D H.L)]
            · rw [Finset.sum_eq_single (0 : Torus3D H.L)]
              · simp
              · intro δ' _ hne; simp [stepIdealC, hne]
              · intro h0; exact absurd (zero_mem_cascadeDispBall T) h0
            · intro δ _ hne; exact Finset.sum_eq_zero fun δ' _ => by simp [stepIdealC, hne]
            · intro h0; exact absurd (zero_mem_cascadeDispBall T) h0
          have hdiff : stepFillH T st x ξ ω' i j - (-(stepIdealC T st x ξ ω' 0 0) * tilePhysH T st i x * tilePhysH T st x j) =
              -∑ δ ∈ cascadeDispBall T, ∑ δ' ∈ cascadeDispBall T, (stepDispC T st x ξ ω' δ δ' - stepIdealC T st x ξ ω' δ δ') * tilePhysH T st i (x + δ) * tilePhysH T st (x + δ') j := by
            unfold stepFillH; rw [hid, sub_neg_eq_add, neg_add_eq_sub, ← neg_sub, ← Finset.sum_sub_distrib]; congr 1
            exact Finset.sum_congr rfl fun δ _ => by rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun δ' _ => by ring
          have htri : ‖stepFillH T st x ξ ω' i j - (-(stepIdealC T st x ξ ω' 0 0) * tilePhysH T st i x * tilePhysH T st x j)‖ ≤
              ∑ p ∈ (cascadeDispBall T) ×ˢ (cascadeDispBall T), ‖stepDispC T st x ξ ω' p.1 p.2 - stepIdealC T st x ξ ω' p.1 p.2‖ * ‖tilePhysH T st i (x + p.1)‖ * ‖tilePhysH T st (x + p.2) j‖ := by
            rw [hdiff, norm_neg, Finset.sum_product]
            exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun δ _ => (norm_sum_le _ _).trans (Finset.sum_le_sum fun δ' _ => by rw [norm_mul, norm_mul]))
          have hcs := Finset.sum_mul_sq_le_sq_mul_sq ((cascadeDispBall T) ×ˢ (cascadeDispBall T)) (fun _ => (1 : ℝ))
            (fun p => ‖stepDispC T st x ξ ω' p.1 p.2 - stepIdealC T st x ξ ω' p.1 p.2‖ * ‖tilePhysH T st i (x + p.1)‖ * ‖tilePhysH T st (x + p.2) j‖)
          simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs
          rw [Finset.card_product, Finset.sum_product, Finset.sum_product] at hcs
          rw [Finset.sum_product] at htri
          have hc2 : (((cascadeDispBall T).card * (cascadeDispBall T).card : ℕ) : ℝ) ≤ m_ball ^ 2 := by
            push_cast; rw [sq]; have hc : ((cascadeDispBall T).card : ℝ) ≤ m_ball := by dsimp only [m_ball]; exact_mod_cast card_cascadeDispBall_le T
            exact mul_le_mul hc hc (Nat.cast_nonneg _) (by positivity)
          have hsq_eq : ∑ δ ∈ cascadeDispBall T, ∑ δ' ∈ cascadeDispBall T,
              (‖stepDispC T st x ξ ω' δ δ' - stepIdealC T st x ξ ω' δ δ'‖ * ‖tilePhysH T st i (x + δ)‖ * ‖tilePhysH T st (x + δ') j‖) ^ 2 =
              ∑ δ ∈ cascadeDispBall T, ∑ δ' ∈ cascadeDispBall T,
                ‖stepDispC T st x ξ ω' δ δ' - stepIdealC T st x ξ ω' δ δ'‖ ^ 2 * ‖tilePhysH T st i (x + δ)‖ ^ 2 * ‖tilePhysH T st (x + δ') j‖ ^ 2 :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
          exact (pow_le_pow_left₀ (norm_nonneg _) htri 2).trans (hcs.trans (mul_le_mul hc2 (le_of_eq hsq_eq)
            (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)))
        calc ∑ j : Torus3D H.L, ‖stepFillH T st x ξ ω' i j - (-(stepIdealC T st x ξ ω' 0 0) * tilePhysH T st i x * tilePhysH T st x j)‖ ^ 2
            ≤ m_ball ^ 2 * ∑ δ ∈ cascadeDispBall T, ∑ δ' ∈ cascadeDispBall T,
                ‖stepDispC T st x ξ ω' δ δ' - stepIdealC T st x ξ ω' δ δ'‖ ^ 2 * ‖tilePhysH T st i (x + δ)‖ ^ 2 *
                ∑ j : Torus3D H.L, ‖tilePhysH T st (x + δ') j‖ ^ 2 := by
              refine (Finset.sum_le_sum fun j _ => hj_bd j).trans_eq ?_
              rw [← Finset.mul_sum, Finset.sum_comm]; congr 1; refine Finset.sum_congr rfl fun δ _ => ?_
              rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun δ' _ => (Finset.mul_sum _ _ _).symm
          _ ≤ m_ball ^ 2 * (C_col ^ 2 * ∑ δ ∈ cascadeDispBall T, ∑ δ' ∈ cascadeDispBall T,
                ‖stepDispC T st x ξ ω' δ δ' - stepIdealC T st x ξ ω' δ δ'‖ ^ 2 * ‖tilePhysH T st i (x + δ)‖ ^ 2) := by
              refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
              rw [Finset.mul_sum]; refine Finset.sum_le_sum fun δ _ => ?_
              rw [Finset.mul_sum]; refine Finset.sum_le_sum fun δ' _ => ?_
              have := mul_le_mul_of_nonneg_left (han.2.2.1 (x + δ')) (by positivity : 0 ≤ ‖stepDispC T st x ξ ω' δ δ' - stepIdealC T st x ξ ω' δ δ'‖ ^ 2 * ‖tilePhysH T st i (x + δ)‖ ^ 2); linarith
          _ = _ := by ring
      have hper : ∀ ξ : Bool, ∑ u, wt u * ∑ j : Torus3D H.L, ‖stepFillH T st x ξ (stepOverride T st0 initSign A_pass k hk ω idx ξ u) i j -
            (-(stepIdealC T st x ξ (stepOverride T st0 initSign A_pass k hk ω idx ξ u) 0 0) * tilePhysH T st i x * tilePhysH T st x j)‖ ^ 2 ≤
          K * C_col ^ 2 * m_ball ^ 8 * T.t ^ (1 - 4 * Freedman.aPar) * ∑ δ ∈ cascadeDispBall T, ∑ _δ' ∈ cascadeDispBall T, ‖tilePhysH T st i (x + δ)‖ ^ 2 := fun ξ => by
        have hcm := tile_cascade_error_moments st0 initSign hk ω hstop hpre hsm.ht_small hsm.ht_U hsm.ht_aux hsm.ht_sec hsm.hlam_r hsm.hneum_casc hsm.hneum_ord hx_rem hx_act idx ξ
        calc _ ≤ m_ball ^ 2 * C_col ^ 2 * ∑ δ ∈ cascadeDispBall T, ∑ δ' ∈ cascadeDispBall T,
              (∑ u, wt u * ‖stepDispC T st x ξ (stepOverride T st0 initSign A_pass k hk ω idx ξ u) δ δ' -
                stepIdealC T st x ξ (stepOverride T st0 initSign A_pass k hk ω idx ξ u) δ δ'‖ ^ 2) * ‖tilePhysH T st i (x + δ)‖ ^ 2 := by
              refine (Finset.sum_le_sum fun u _ => mul_le_mul_of_nonneg_left (hpt ξ u) (hwt_nn u)).trans_eq ?_
              simp_rw [← mul_assoc, Finset.mul_sum]; rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun δ _ => ?_; rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun δ' _ => ?_; simp_rw [Finset.sum_mul, Finset.mul_sum]
              exact Finset.sum_congr rfl fun u _ => by ring
          _ ≤ m_ball ^ 2 * C_col ^ 2 * ∑ δ ∈ cascadeDispBall T, ∑ _δ' ∈ cascadeDispBall T, (K * m_ball ^ 6 * T.t ^ (1 - 4 * Freedman.aPar)) * ‖tilePhysH T st i (x + δ)‖ ^ 2 :=
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun δ _ => Finset.sum_le_sum fun δ' _ => mul_le_mul_of_nonneg_right (hcm δ δ' δ δ').2.1 (sq_nonneg _)) (by positivity)
          _ = _ := by simp_rw [← Finset.mul_sum]; ring
      have hs := Finset.sum_le_sum fun ξ (_ : ξ ∈ Finset.univ) => hper ξ
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_bool, nsmul_eq_mul, Nat.cast_ofNat] at hs
      have := mul_le_mul_of_nonneg_left hs (by norm_num : (0 : ℝ) ≤ 2⁻¹); linarith
    · have ht : (st.curSt.site x).kind = .terminal := by by_contra h; exact hx_act (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      have h0 : ∀ ξ u j, stepFillH T st x ξ (stepOverride T st0 initSign A_pass k hk ω idx ξ u) i j -
          (-(stepIdealC T st x ξ (stepOverride T st0 initSign A_pass k hk ω idx ξ u) 0 0) * tilePhysH T st i x * tilePhysH T st x j) = 0 := fun ξ u j => by
        unfold stepFillH; simp [stepDispC, stepIdealC, ht]
      simp_rw [h0, norm_zero, zero_pow two_ne_zero, Finset.sum_const_zero, mul_zero, Finset.sum_const_zero, mul_zero]
      exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
  refine (Finset.sum_le_sum fun idx _ => hslot idx).trans ?_
  rw [sum_remSlots_idx_eq st.remSlots hnd hlen (fun x => K * C_col ^ 2 * m_ball ^ 8 * T.t ^ (1 - 4 * Freedman.aPar) *
    ∑ δ ∈ cascadeDispBall T, ∑ _δ' ∈ cascadeDispBall T, ‖tilePhysH T st i (x + δ)‖ ^ 2)]
  refine (Finset.sum_le_univ_sum_of_nonneg fun _ => mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)).trans ?_
  rw [← Finset.mul_sum]
  have hswap : ∑ x : Torus3D H.L, ∑ δ ∈ cascadeDispBall T, ∑ _δ' ∈ cascadeDispBall T, ‖tilePhysH T st i (x + δ)‖ ^ 2 ≤ m_ball ^ 2 * C_col ^ 2 := by
    have hcb : ((cascadeDispBall T).card : ℝ) ≤ m_ball := by dsimp only [m_ball]; exact_mod_cast card_cascadeDispBall_le T
    rw [Finset.sum_comm]
    calc _ = ∑ δ ∈ cascadeDispBall T, ((cascadeDispBall T).card : ℝ) * ∑ x : Torus3D H.L, ‖tilePhysH T st i (x + δ)‖ ^ 2 :=
            Finset.sum_congr rfl fun δ _ => by rw [Finset.sum_comm]; simp [Finset.sum_const, Finset.mul_sum]
      _ ≤ ∑ _δ ∈ cascadeDispBall T, m_ball * C_col ^ 2 := Finset.sum_le_sum fun δ _ =>
            mul_le_mul hcb (by rw [sum_torus_add_right δ (fun y => ‖tilePhysH T st i y‖ ^ 2)]; exact han.2.2.1 i)
              (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
      _ = ((cascadeDispBall T).card : ℝ) * (m_ball * C_col ^ 2) := by simp
      _ ≤ m_ball * (m_ball * C_col ^ 2) := mul_le_mul_of_nonneg_right hcb (by positivity)
      _ = _ := by ring
  have hm10 : m_ball ^ 10 ≤ M5 ^ 10 * T.t ^ (-(30 * Freedman.uPar)) := by
    have h := pow_le_pow_left₀ (by positivity) hm_B 10
    rw [mul_pow, ← Real.rpow_natCast (T.t ^ (-(3 * Freedman.uPar))) 10, ← Real.rpow_mul ht0.le] at h; convert h using 3; push_cast; ring
  calc _ ≤ (K * C_col ^ 2 * m_ball ^ 8 * T.t ^ (1 - 4 * Freedman.aPar)) * (m_ball ^ 2 * C_col ^ 2) := mul_le_mul_of_nonneg_left hswap (by positivity)
    _ = K * C_col ^ 4 * m_ball ^ 10 * T.t ^ (1 - 4 * Freedman.aPar) := by ring
    _ ≤ K * C_col ^ 4 * (M5 ^ 10 * T.t ^ (-(30 * Freedman.uPar))) * T.t ^ (1 - 4 * Freedman.aPar) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm10 (by positivity)) (Real.rpow_nonneg ht0.le _)
    _ = K * C_col ^ 4 * M5 ^ 10 * T.t ^ (1 - 4 * Freedman.aPar - 30 * Freedman.uPar) := by
        rw [show K * C_col ^ 4 * (M5 ^ 10 * T.t ^ (-(30 * Freedman.uPar))) * T.t ^ (1 - 4 * Freedman.aPar) =
          K * C_col ^ 4 * M5 ^ 10 * (T.t ^ (-(30 * Freedman.uPar)) * T.t ^ (1 - 4 * Freedman.aPar)) by ring, ← Real.rpow_add ht0]; congr 2; ring

/-- Expected vanished-set ℓ⁴ row sum `E[∑_{j ∈ Z_del} |H_{ij}|⁴]`. -/
private lemma step_H_Zdel_l4_sum_le {A_pass C_pre : ℝ} {B_cap : ℕ} {T : TileConfig P H s l}
    (st0 : GlobalStageState H.L) (initSign : Torus3D H.L → Bool)
    {k : ℕ} (hk : k < T.numSlots) (hB : T.B_cap ≤ B_cap)
    {i : Torus3D H.L} (ω : TileOmega P H T)
    (hstop : (runTilePrefix T st0 initSign A_pass k ω).stopped = false)
    (hpre : TilePrestateCond P H T A_pass C_pre (runTilePrefix T st0 initSign A_pass k ω))
    (hsm : TileStepSmallParams P H T C_pre) :
    let st := runTilePrefix T st0 initSign A_pass k ω
    have hlen : st.remSlots.length = T.numSlots - k := (runTilePrefix_remSlots_invariants T st0 initSign A_pass k ω).1 hstop hk.le
    let Srest := stepRestCoords T st0 initSign A_pass k hk ω
    let wt := fun u : (c : {c // c ∈ Srest}) → TileVal H.L T.numSlots T.U_phys (H.m - s) c.1 => ∏ c, (tileP T).margin c.1 (u c)
    ∑ idx : Fin (T.numSlots - k), (2⁻¹ : ℝ) * ∑ ξ : Bool, ∑ u, wt u *
        (let x := st.remSlots[idx.val]'(by rw [hlen]; exact idx.isLt); let ω' := stepOverride T st0 initSign A_pass k hk ω idx ξ u
         ∑ j ∈ stepZdel T st x ω', ‖tilePhysH T st i j‖ ^ 4) ≤
      2 * (5 * ((B_cap + 1 : ℕ) : ℝ)) ^ 3 * (C_pre + C_pre ^ 4) * T.t ^ Freedman.kPar * T.Hscale := by
  intro st hlen Srest wt
  have ht0 := T.t_pos; have ht1 := T.t_le_one
  have hC0 : 0 < C_pre := lt_of_lt_of_le zero_lt_one hpre.hC_ge1
  have hH_nn : 0 ≤ T.Hscale := by unfold TileConfig.Hscale; positivity
  have hwt_nn : ∀ u, 0 ≤ wt u := fun u => Finset.prod_nonneg fun c _ => (tileP T).margin_nonneg c.1 (u c)
  have hnd : st.remSlots.Nodup := (runTilePrefix_remSlots_invariants T st0 initSign A_pass k ω).2
  set H0 := C_pre + C_pre ^ 4
  set m_ball : ℝ := (((2 * ((T.B_cap + 1) * T.R0) + 1) ^ 3 : ℕ) : ℝ)
  set M5 : ℝ := (5 * ((B_cap + 1 : ℕ) : ℝ)) ^ 3
  have hB_cast : ((T.B_cap + 1 : ℕ) : ℝ) ≤ ((B_cap + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ hB
  have hm_B : m_ball ≤ M5 * T.t ^ (-(3 * Freedman.uPar)) :=
    (m_ball_rpow_le T).trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (by push_cast at hB_cast ⊢; linarith) 3) (Real.rpow_nonneg ht0.le _))
  have hslot : ∀ idx : Fin (T.numSlots - k), let x := st.remSlots[idx.val]'(by rw [hlen]; exact idx.isLt)
      (2⁻¹ : ℝ) * ∑ ξ : Bool, ∑ u, wt u * ∑ j ∈ stepZdel T st x (stepOverride T st0 initSign A_pass k hk ω idx ξ u), ‖tilePhysH T st i j‖ ^ 4 ≤
        2 * T.t ^ (1 - 2 * Freedman.aPar) * ∑ δ ∈ cascadeDispBall T, ‖tilePhysH T st i (x + δ)‖ ^ 4 := fun idx => by
    intro x; have hx_rem : x ∈ st.remSlots := List.getElem_mem _
    by_cases hx_act : x ∈ st.curSt.activeSet
    · have hpt : ∀ ξ u, ∑ j ∈ stepZdel T st x (stepOverride T st0 initSign A_pass k hk ω idx ξ u), ‖tilePhysH T st i j‖ ^ 4 ≤
          if (stepZdel T st x (stepOverride T st0 initSign A_pass k hk ω idx ξ u)).Nonempty then
            ∑ δ ∈ cascadeDispBall T, ‖tilePhysH T st i (x + δ)‖ ^ 4 else 0 := fun ξ u => by
        by_cases hne : (stepZdel T st x (stepOverride T st0 initSign A_pass k hk ω idx ξ u)).Nonempty
        · rw [ite_eq_left hne]
          have hdec := stepTileExec_step_decomp st0 initSign hk ω hstop hpre hsm idx ξ u
          rw [← sum_cascadeDispBall_of_subset hdec.2.2.1 (fun j => ‖tilePhysH T st i j‖ ^ 4)]
          exact Finset.sum_le_sum fun δ _ => by split_ifs <;> [exact le_rfl; positivity]
        · rw [ite_eq_right hne, Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]
      have hper : ∀ ξ : Bool, ∑ u, wt u * ∑ j ∈ stepZdel T st x (stepOverride T st0 initSign A_pass k hk ω idx ξ u), ‖tilePhysH T st i j‖ ^ 4 ≤
          2 * T.t ^ (1 - 2 * Freedman.aPar) * ∑ δ ∈ cascadeDispBall T, ‖tilePhysH T st i (x + δ)‖ ^ 4 := fun ξ => by
        calc _ ≤ ∑ u, wt u * (if (stepZdel T st x (stepOverride T st0 initSign A_pass k hk ω idx ξ u)).Nonempty then
                ∑ δ ∈ cascadeDispBall T, ‖tilePhysH T st i (x + δ)‖ ^ 4 else 0) :=
              Finset.sum_le_sum fun u _ => mul_le_mul_of_nonneg_left (hpt ξ u) (hwt_nn u)
          _ = (∑ u ∈ Finset.univ.filter (fun u => (stepZdel T st x (stepOverride T st0 initSign A_pass k hk ω idx ξ u)).Nonempty), wt u) *
              ∑ δ ∈ cascadeDispBall T, ‖tilePhysH T st i (x + δ)‖ ^ 4 := by simp_rw [mul_ite, mul_zero]; rw [← Finset.sum_filter, ← Finset.sum_mul]
          _ ≤ _ := mul_le_mul_of_nonneg_right (prob_stepZdel_nonempty_le T st0 initSign A_pass hk ω hstop hx_rem hx_act idx ξ) (Finset.sum_nonneg fun _ _ => by positivity)
      have hs := Finset.sum_le_sum fun ξ (_ : ξ ∈ Finset.univ) => hper ξ
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_bool, nsmul_eq_mul, Nat.cast_ofNat] at hs
      exact (mul_le_mul_of_nonneg_left hs (by norm_num : (0 : ℝ) ≤ 2⁻¹)).trans_eq (by ring)
    · have ht : (st.curSt.site x).kind = .terminal := by by_contra h; exact hx_act (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      have hz : ∀ ξ u, stepZdel T st x (stepOverride T st0 initSign A_pass k hk ω idx ξ u) = ∅ := fun _ _ => by unfold stepZdel; simp [ht]
      simp_rw [hz, Finset.sum_empty, mul_zero, Finset.sum_const_zero, mul_zero]
      exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => by positivity)
  refine (Finset.sum_le_sum fun idx _ => hslot idx).trans ?_
  rw [sum_remSlots_idx_eq st.remSlots hnd hlen (fun x => 2 * T.t ^ (1 - 2 * Freedman.aPar) * ∑ δ ∈ cascadeDispBall T, ‖tilePhysH T st i (x + δ)‖ ^ 4)]
  refine (Finset.sum_le_univ_sum_of_nonneg fun _ => mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => by positivity)).trans ?_
  rw [← Finset.mul_sum, Finset.sum_comm]
  have hcb : ((cascadeDispBall T).card : ℝ) ≤ m_ball := by dsimp only [m_ball]; exact_mod_cast card_cascadeDispBall_le T
  have hpowZ : T.t ^ (1 - 2 * Freedman.aPar) * T.t ^ (-(3 * Freedman.uPar)) ≤ T.t ^ Freedman.kPar := by
    rw [← Real.rpow_add ht0]; exact Real.rpow_le_rpow_of_exponent_ge ht0 ht1 (by unfold Freedman.aPar Freedman.uPar Freedman.kPar Freedman.aStarPar Freedman.sPar; norm_num)
  calc _ ≤ 2 * T.t ^ (1 - 2 * Freedman.aPar) * ∑ _δ ∈ cascadeDispBall T, (H0 * T.Hscale) := mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum fun δ _ => by rw [sum_torus_add_right δ (fun y => ‖tilePhysH T st i y‖ ^ 4)]; exact tilePrestate_row_l4_le hpre i) (by positivity)
    _ = 2 * T.t ^ (1 - 2 * Freedman.aPar) * (((cascadeDispBall T).card : ℝ) * (H0 * T.Hscale)) := by simp
    _ ≤ 2 * T.t ^ (1 - 2 * Freedman.aPar) * ((M5 * T.t ^ (-(3 * Freedman.uPar))) * (H0 * T.Hscale)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hcb.trans hm_B) (mul_nonneg (by positivity) hH_nn)) (by positivity)
    _ = 2 * M5 * H0 * (T.t ^ (1 - 2 * Freedman.aPar) * T.t ^ (-(3 * Freedman.uPar))) * T.Hscale := by ring
    _ ≤ 2 * M5 * H0 * T.t ^ Freedman.kPar * T.Hscale := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpowZ (by positivity)) hH_nn

private lemma step_H_quad_and_vanish_sum_le {A_pass C_pre : ℝ} {B_cap : ℕ} {T : TileConfig P H s l}
    (st0 : GlobalStageState H.L) (initSign : Torus3D H.L → Bool)
    {k : ℕ} (hk : k < T.numSlots) (hB : T.B_cap ≤ B_cap)
    {i : Torus3D H.L} (ω : TileOmega P H T)
    (hstop : (runTilePrefix T st0 initSign A_pass k ω).stopped = false)
    (hpre : TilePrestateCond P H T A_pass C_pre (runTilePrefix T st0 initSign A_pass k ω))
    (hsm : TileStepSmallParams P H T C_pre)
    (hM_dev : rowMassDevConst C_pre P.c_r P.C_r P.c_A P.C_A * T.t ^ Freedman.aStarPar ≤ 1 / 2)
    (hiA : i ∈ (runTilePrefix T st0 initSign A_pass k ω).curSt.activeSet) :
    let st := runTilePrefix T st0 initSign A_pass k ω
    let hlen := (runTilePrefix_remSlots_invariants T st0 initSign A_pass k ω).1 hstop hk.le
    let Srest := stepRestCoords T st0 initSign A_pass k hk ω
    let wt := fun u : (c : {c // c ∈ Srest}) → TileVal H.L T.numSlots T.U_phys (H.m - s) c.1 => ∏ c, (tileP T).margin c.1 (u c)
    let Cq := constQuadH B_cap C_pre P.c_r P.C_r P.c_A P.C_A
    (∑ idx : Fin (T.numSlots - k), (2⁻¹ : ℝ) * ∑ ξ : Bool, ∑ u, wt u *
      (let x := st.remSlots[idx.val]'(by rw [hlen]; exact idx.isLt); let ω' := stepOverride T st0 initSign A_pass k hk ω idx ξ u
       if i ∈ st.curSt.activeSet \ stepZdel T st x ω' then ∑ j : Torus3D H.L, ‖tilePhysH T st i j‖ ^ 2 * ‖stepFillH T st x ξ ω' i j‖ ^ 2 else 0) ≤
      Cq * T.t ^ Freedman.kPar * T.Hscale) ∧
    (∑ idx : Fin (T.numSlots - k), (2⁻¹ : ℝ) * ∑ ξ : Bool, ∑ u, wt u *
      (let x := st.remSlots[idx.val]'(by rw [hlen]; exact idx.isLt); let ω' := stepOverride T st0 initSign A_pass k hk ω idx ξ u
       if i ∈ st.curSt.activeSet \ stepZdel T st x ω' then ∑ j : Torus3D H.L, ‖stepFillH T st x ξ ω' i j‖ ^ 4 else 0) ≤
      Cq * T.t ^ Freedman.kPar * T.Hscale) ∧
    (∑ idx : Fin (T.numSlots - k), (2⁻¹ : ℝ) * ∑ ξ : Bool, ∑ u, wt u *
      (let x := st.remSlots[idx.val]'(by rw [hlen]; exact idx.isLt); let ω' := stepOverride T st0 initSign A_pass k hk ω idx ξ u
       if i ∈ st.curSt.activeSet \ stepZdel T st x ω' then ∑ j ∈ stepZdel T st x ω', ‖tilePhysH T st i j + stepFillH T st x ξ ω' i j‖ ^ 4 else 0) ≤
      Cq * T.t ^ Freedman.kPar * T.Hscale) := by
  intro st hlen Srest wt Cq
  have ht0 := T.t_pos; have ht1 := T.t_le_one; have hcr := P.hcr_pos; have hcA := P.hcA_pos
  have hCr : 0 < P.C_r := lt_of_lt_of_le hcr P.hcr_le; have hCA : 0 < P.C_A := lt_of_lt_of_le hcA P.hcA_le
  have hC0 : 0 < C_pre := lt_of_lt_of_le zero_lt_one hpre.hC_ge1
  have hH_nn : 0 ≤ T.Hscale := by unfold TileConfig.Hscale; positivity
  have hwt_nn : ∀ u, 0 ≤ wt u := fun u => Finset.prod_nonneg fun c _ => (tileP T).margin_nonneg c.1 (u c)
  have hnd : st.remSlots.Nodup := (runTilePrefix_remSlots_invariants T st0 initSign A_pass k ω).2
  have han := tilePrestate_physH_analytic_bounds hpre
  set C_col := physColConst C_pre P.c_r P.C_r P.c_A P.C_A
  set C_d := 2 + C_pre + P.C_r
  set C₀ := max ((C_d + 2 * ((C_pre + P.C_r) / P.c_A) * C_d ^ 2) / P.c_A) (slotGammaMaxConst P.C_r P.c_A)
  set C₁c := 4 * (C_pre + 1 + 2 * P.C_r) / P.c_A
  set K := 4 * (C₁c + C₁c ^ 2 + 2 * C₀ + 4 * C₀ ^ 2)
  set G := stepGainConst B_cap C_pre P.C_r P.c_A
  set H0 := C_pre + C_pre ^ 4
  set m_ball : ℝ := (((2 * ((T.B_cap + 1) * T.R0) + 1) ^ 3 : ℕ) : ℝ)
  set M5 : ℝ := (5 * ((B_cap + 1 : ℕ) : ℝ)) ^ 3
  have hB_cast : ((T.B_cap + 1 : ℕ) : ℝ) ≤ ((B_cap + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ hB
  have hm_B : m_ball ≤ M5 * T.t ^ (-(3 * Freedman.uPar)) :=
    (m_ball_rpow_le T).trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (by push_cast at hB_cast ⊢; linarith) 3) (Real.rpow_nonneg ht0.le _))
  have hG_pos := stepGainConst_pos B_cap hpre.hC_ge1 hCr hcA
  have hgm_nn : 0 ≤ slotGammaMaxConst P.C_r P.c_A := le_trans (by norm_num) (le_max_left _ _)
  have hC0_nn : 0 ≤ C₀ := le_trans (by positivity) (le_max_left _ _)
  have hC4_nn : 0 ≤ slotGammaFourthConst P.C_r P.c_A := le_trans (by norm_num) (le_max_left _ _)
  let d0 : Fin (T.numSlots - k) → Bool → ((c : {c // c ∈ Srest}) → TileVal H.L T.numSlots T.U_phys (H.m - s) c.1) → Torus3D H.L → ℂ :=
    fun idx ξ u j =>
      let x := st.remSlots[idx.val]'(by rw [hlen]; exact idx.isLt);
      (-(stepIdealC T st x ξ (stepOverride T st0 initSign A_pass k hk ω idx ξ u) 0 0)) * tilePhysH T st i x * tilePhysH T st x j
  have herr_l2_sum := step_H_err_l2_sum_le st0 initSign hk hB i ω hstop hpre hsm
  let R : Finset (Torus3D H.L) := st.remSlots.toFinset ∩ st.curSt.activeSet
  let Eγ2 : Torus3D H.L → ℝ := fun x => (1 / 2 : ℝ) * ∑ ξ : Bool, ∑ f : Bool, Replay.flipStepWeight P.q s f * ‖slotGamma T st x ξ f‖ ^ 2
  let Eγ4 : Torus3D H.L → ℝ := fun x => (1 / 2 : ℝ) * ∑ ξ : Bool, ∑ f : Bool, Replay.flipStepWeight P.q s f * ‖slotGamma T st x ξ f‖ ^ 4
  let Fplus := TrialConc.diagAugmentedKernel (TrialConc.offDiagKernel (tilePhysH T st)) (C_pre ^ 2 * T.t)
  have hF_nn : ∀ a b, 0 ≤ Fplus a b := TrialConc.diagAugmentedKernel_nonneg (TrialConc.offDiagKernel_nonneg _) (by positivity)
  have hh_le : ∀ a b, ‖tilePhysH T st a b‖ ^ 2 ≤ Fplus a b := fun a b => by
    unfold Fplus TrialConc.diagAugmentedKernel TrialConc.offDiagKernel; split_ifs
    · rw [zero_add]; have := pow_le_pow_left₀ (norm_nonneg _) (han.2.1 a b) 2; rwa [mul_pow, Real.sq_sqrt ht0.le] at this
    · rw [add_zero]
  have hF_row : ∀ a, ∑ b : Torus3D H.L, Fplus a b ≤ C_col ^ 2 + C_pre ^ 2 := fun a => by
    unfold Fplus TrialConc.diagAugmentedKernel; simp_rw [Finset.sum_add_distrib]
    have h1 : ∑ b : Torus3D H.L, TrialConc.offDiagKernel (tilePhysH T st) a b ≤ C_col ^ 2 :=
      (Finset.sum_le_sum fun b _ => by unfold TrialConc.offDiagKernel; split_ifs <;> [exact sq_nonneg _; exact le_rfl]).trans (han.2.2.1 a)
    have h2 : ∑ b : Torus3D H.L, (if a = b then C_pre ^ 2 * T.t else 0) = C_pre ^ 2 * T.t := by simp
    rw [h2]; nlinarith [ht1, sq_nonneg C_pre]
  have hF_max : ∀ a b, Fplus a b ≤ C_pre ^ 2 * T.t := fun a b => by
    unfold Fplus TrialConc.diagAugmentedKernel TrialConc.offDiagKernel; split_ifs
    · rw [zero_add]
    · rw [add_zero]; have := pow_le_pow_left₀ (norm_nonneg _) (han.2.1 a b) 2; rwa [mul_pow, Real.sq_sqrt ht0.le] at this
  have hF_H : ∀ a, ∑ b : Torus3D H.L, (Fplus a b) ^ 2 ≤ H0 * T.Hscale := fun a => by
    rw [← Finset.add_sum_erase Finset.univ (fun b => (Fplus a b) ^ 2) (Finset.mem_univ a)]
    have hd : (Fplus a a) ^ 2 = C_pre ^ 4 * T.t ^ 2 := by unfold Fplus TrialConc.diagAugmentedKernel TrialConc.offDiagKernel; simp; ring
    have ht2 : T.t ^ 2 ≤ T.Hscale := by
      unfold TileConfig.Hscale; rw [← Real.rpow_natCast T.t 2]
      exact Real.rpow_le_rpow_of_exponent_ge ht0 ht1 (by unfold Freedman.deltaPar; norm_num)
    have hoff : ∑ b ∈ Finset.univ.erase a, (Fplus a b) ^ 2 ≤ C_pre * T.Hscale := by
      have heq : ∑ b ∈ Finset.univ.erase a, (Fplus a b) ^ 2 = ∑ b ∈ Finset.univ.erase a, ‖tilePhysH T st a b‖ ^ 4 :=
        Finset.sum_congr rfl fun b hb => by
          have hab : a ≠ b := Ne.symm (Finset.mem_erase.mp hb).1
          unfold Fplus TrialConc.diagAugmentedKernel TrialConc.offDiagKernel; rw [ite_eq_right hab, ite_eq_right hab, add_zero]; ring
      rw [heq, ← rowFourthSumH_eq_erase]
      by_cases ha : a ∈ st.curSt.activeSet
      · exact hpre.hH_cap a ha
      · rw [rowFourthSumH_eq_erase]; simp_rw [show ∀ b, tilePhysH T st a b = 0 from fun b => by simp [tilePhysH, ha], norm_zero, zero_pow (by norm_num : 4 ≠ 0), Finset.sum_const_zero]
        exact mul_nonneg hC0.le hH_nn
    rw [hd]; nlinarith [show C_pre ^ 4 * T.t ^ 2 ≤ C_pre ^ 4 * T.Hscale from mul_le_mul_of_nonneg_left ht2 (by positivity)]
  have hpm := TrialConc.principal_moment_majorants (tilePhysH T st) Fplus (tileDiagU T st) Eγ2 Eγ4 R i
    (by norm_num : (0 : ℝ) ≤ 2) hC4_nn P.hw_pos.le ht0 hF_nn hh_le
    (fun x _ => mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun f _ => mul_nonneg (Replay.flipStepWeight_nonneg P.hq0 P.hq_lt1 s f) (sq_nonneg _)))
    (fun x hx => (tile_single_slot_gamma_and_c_moments hpre hsm.ht_small hsm.ht_U hsm.ht_aux hsm.ht_sec hsm.hlam_r
      (List.mem_toFinset.mp (Finset.mem_inter.mp hx).1) (Finset.mem_inter.mp hx).2).2.2.2.2.2.1)
    (fun x hx => ((tile_single_slot_gamma_and_c_moments hpre hsm.ht_small hsm.ht_U hsm.ht_aux hsm.ht_sec hsm.hlam_r
      (List.mem_toFinset.mp (Finset.mem_inter.mp hx).1) (Finset.mem_inter.mp hx).2).2.2.2.2.2.2.1).trans (by
      have hlam2 : H.lam ^ 2 ≤ 1 := pow_le_one₀ (Real.sqrt_nonneg _) (lam_le_one H)
      have h1 : P.w * H.lam ^ 2 ≤ 1 := by nlinarith [P.hw_lt_quarter, P.hw_pos]
      nlinarith [mul_le_mul_of_nonneg_left h1 (mul_nonneg hC4_nn ht0.le)]))
    hF_row hF_max hF_H
  have hd0_h2_sum : ∑ idx : Fin (T.numSlots - k), (2⁻¹ : ℝ) * ∑ ξ : Bool, ∑ u, wt u *
        ∑ j : Torus3D H.L, ‖tilePhysH T st i j‖ ^ 2 * ‖d0 idx ξ u j‖ ^ 2 ≤
      2 * cubicReturnConst C_pre P.c_r P.C_r P.c_A P.C_A * T.t ^ Freedman.kPar * T.Hscale := by
    have hslot : ∀ idx : Fin (T.numSlots - k), let x := st.remSlots[idx.val]'(by rw [hlen]; exact idx.isLt)
        (2⁻¹ : ℝ) * ∑ ξ : Bool, ∑ u, wt u * ∑ j : Torus3D H.L, ‖tilePhysH T st i j‖ ^ 2 * ‖d0 idx ξ u j‖ ^ 2 =
          if x ∈ st.curSt.activeSet then ∑ j : Torus3D H.L, ‖tilePhysH T st i j‖ ^ 2 * (Eγ2 x * ‖tilePhysH T st i x * tilePhysH T st x j‖ ^ 2 / T.t) else 0 := fun idx => by
      intro x; have hx_rem : x ∈ st.remSlots := List.getElem_mem _
      by_cases hx_act : x ∈ st.curSt.activeSet
      · rw [ite_eq_left hx_act]; have hx_nt : (st.curSt.site x).kind ≠ .terminal := (Finset.mem_filter.mp hx_act).2
        have hnt' : (st.curSt.site (st.remSlots[idx.val]'(by rw [hlen]; exact idx.isLt))).kind ≠ .terminal := hx_nt
        have hpt : ∀ ξ u, ∑ j : Torus3D H.L, ‖tilePhysH T st i j‖ ^ 2 * ‖d0 idx ξ u j‖ ^ 2 =
            ∑ j : Torus3D H.L, ‖tilePhysH T st i j‖ ^ 2 * (‖slotGamma T st x ξ (omegaNextFlip T (stepOverride T st0 initSign A_pass k hk ω idx ξ u) x)‖ ^ 2 *
              ‖tilePhysH T st i x * tilePhysH T st x j‖ ^ 2 / T.t) := fun ξ u => Finset.sum_congr rfl fun j _ => by
          dsimp only [d0]; unfold stepIdealC; simp only [hnt', and_self, ↓reduceIte]
          change ‖tilePhysH T st i j‖ ^ 2 * ‖(-(slotGamma T st x ξ (omegaNextFlip T (stepOverride T st0 initSign A_pass k hk ω idx ξ u) x) / (Real.sqrt T.t : ℂ))) * tilePhysH T st i x * tilePhysH T st x j‖ ^ 2 = _
          rw [norm_mul, norm_mul, norm_neg, norm_div, Complex.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, mul_pow, div_pow, Real.sq_sqrt ht0.le, norm_mul, mul_pow]; ring
        simp_rw [hpt]
        have havg := avg_over_aux_and_rest_of_nextFlip T st0 initSign A_pass hk ω hstop hx_rem hx_act idx
          (fun ξ f => ∑ j : Torus3D H.L, ‖tilePhysH T st i j‖ ^ 2 * (‖slotGamma T st x ξ f‖ ^ 2 * ‖tilePhysH T st i x * tilePhysH T st x j‖ ^ 2 / T.t))
        simp only [smul_eq_mul, one_div] at havg; rw [havg]; dsimp only [Eγ2]
        simp_rw [Finset.mul_sum]; conv_lhs => arg 2; ext ξ; rw [Finset.sum_comm]
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ => ?_
        simp only [one_div, Finset.mul_sum, Finset.sum_mul, Finset.sum_div]
        exact Finset.sum_congr rfl fun ξ _ => Finset.sum_congr rfl fun f _ => by ring
      · rw [ite_eq_right hx_act]; have ht : (st.curSt.site x).kind = .terminal := by by_contra h; exact hx_act (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
        have ht' : (st.curSt.site (st.remSlots[idx.val]'(by rw [hlen]; exact idx.isLt))).kind = .terminal := ht
        simp [d0, stepIdealC, ht']
    simp_rw [hslot]
    rw [sum_remSlots_idx_eq st.remSlots hnd hlen (fun x => if x ∈ st.curSt.activeSet then
      ∑ j : Torus3D H.L, ‖tilePhysH T st i j‖ ^ 2 * (Eγ2 x * ‖tilePhysH T st i x * tilePhysH T st x j‖ ^ 2 / T.t) else 0),
      ← Finset.sum_filter, show st.remSlots.toFinset.filter (fun x => x ∈ st.curSt.activeSet) = R by ext x; simp [R], Finset.sum_comm]
    calc ∑ j : Torus3D H.L, ∑ x ∈ R, ‖tilePhysH T st i j‖ ^ 2 * (Eγ2 x * ‖tilePhysH T st i x * tilePhysH T st x j‖ ^ 2 / T.t)
        = ∑ j : Torus3D H.L, ‖tilePhysH T st i j‖ ^ 2 * ∑ x ∈ R, Eγ2 x * ‖tilePhysH T st i x * tilePhysH T st x j‖ ^ 2 / T.t :=
          Finset.sum_congr rfl fun j _ => (Finset.mul_sum _ _ _).symm
      _ ≤ ∑ j : Torus3D H.L, Fplus i j * (2 * P.w * ∑ x : Torus3D H.L, Fplus i x * Fplus x j) :=
          Finset.sum_le_sum fun j _ => mul_le_mul (hh_le i j) (hpm.1 j) (Finset.sum_nonneg fun x _ =>
            div_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun f _ => mul_nonneg (Replay.flipStepWeight_nonneg P.hq0 P.hq_lt1 s f) (sq_nonneg _))) (sq_nonneg _)) ht0.le) (hF_nn i j)
      _ = 2 * P.w * ∑ x : Torus3D H.L, ∑ j : Torus3D H.L, Fplus i x * Fplus x j * Fplus j i := by
          simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun j _ => ?_
          have hFs : Fplus j i = Fplus i j := TrialConc.diagAugmentedKernel_symm (TrialConc.offDiagKernel_symm han.1) (C_pre ^ 2 * T.t) j i
          rw [hFs]; ring
      _ ≤ 2 * (cubicReturnConst C_pre P.c_r P.C_r P.c_A P.C_A * T.t ^ Freedman.kPar * T.Hscale) := by
          have hc := tilePrestate_cubic_return hpre hM_dev hiA
          have := mul_le_mul (show 2 * P.w ≤ 2 by linarith [P.hw_lt_quarter]) hc (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => mul_nonneg (mul_nonneg (hF_nn _ _) (hF_nn _ _)) (hF_nn _ _)) (by norm_num); linarith
      _ = _ := by ring
  have hd0_l4_sum : ∑ idx : Fin (T.numSlots - k), (2⁻¹ : ℝ) * ∑ ξ : Bool, ∑ u, wt u *
        ∑ j : Torus3D H.L, ‖d0 idx ξ u j‖ ^ 4 ≤
      slotGammaFourthConst P.C_r P.c_A * H0 ^ 2 * T.t ^ Freedman.kPar * T.Hscale := by
    have hslot : ∀ idx : Fin (T.numSlots - k), let x := st.remSlots[idx.val]'(by rw [hlen]; exact idx.isLt)
        (2⁻¹ : ℝ) * ∑ ξ : Bool, ∑ u, wt u * ∑ j : Torus3D H.L, ‖d0 idx ξ u j‖ ^ 4 =
          if x ∈ st.curSt.activeSet then ∑ j : Torus3D H.L, Eγ4 x * ‖tilePhysH T st i x * tilePhysH T st x j‖ ^ 4 / T.t ^ 2 else 0 := fun idx => by
      intro x; have hx_rem : x ∈ st.remSlots := List.getElem_mem _
      by_cases hx_act : x ∈ st.curSt.activeSet
      · rw [ite_eq_left hx_act]; have hx_nt : (st.curSt.site x).kind ≠ .terminal := (Finset.mem_filter.mp hx_act).2
        have hnt' : (st.curSt.site (st.remSlots[idx.val]'(by rw [hlen]; exact idx.isLt))).kind ≠ .terminal := hx_nt
        have hpt : ∀ ξ u, ∑ j : Torus3D H.L, ‖d0 idx ξ u j‖ ^ 4 =
            ∑ j : Torus3D H.L, ‖slotGamma T st x ξ (omegaNextFlip T (stepOverride T st0 initSign A_pass k hk ω idx ξ u) x)‖ ^ 4 *
              ‖tilePhysH T st i x * tilePhysH T st x j‖ ^ 4 / T.t ^ 2 := fun ξ u => Finset.sum_congr rfl fun j _ => by
          dsimp only [d0]; unfold stepIdealC; simp only [hnt', and_self, ↓reduceIte]
          change ‖(-(slotGamma T st x ξ (omegaNextFlip T (stepOverride T st0 initSign A_pass k hk ω idx ξ u) x) / (Real.sqrt T.t : ℂ))) * tilePhysH T st i x * tilePhysH T st x j‖ ^ 4 = _
          rw [norm_mul, norm_mul, norm_neg, norm_div, Complex.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, mul_pow, div_pow,
            show (Real.sqrt T.t) ^ 4 = T.t ^ 2 by rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, Real.sq_sqrt ht0.le], norm_mul, mul_pow]; ring
        simp_rw [hpt]
        have havg := avg_over_aux_and_rest_of_nextFlip T st0 initSign A_pass hk ω hstop hx_rem hx_act idx
          (fun ξ f => ∑ j : Torus3D H.L, ‖slotGamma T st x ξ f‖ ^ 4 * ‖tilePhysH T st i x * tilePhysH T st x j‖ ^ 4 / T.t ^ 2)
        simp only [smul_eq_mul, one_div] at havg; rw [havg]; dsimp only [Eγ4]
        simp_rw [Finset.mul_sum]; conv_lhs => arg 2; ext ξ; rw [Finset.sum_comm]
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ => ?_
        simp only [one_div, Finset.sum_mul, Finset.sum_div]
        exact Finset.sum_congr rfl fun ξ _ => Finset.sum_congr rfl fun f _ => by ring
      · rw [ite_eq_right hx_act]; have ht : (st.curSt.site x).kind = .terminal := by by_contra h; exact hx_act (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
        have ht' : (st.curSt.site (st.remSlots[idx.val]'(by rw [hlen]; exact idx.isLt))).kind = .terminal := ht
        simp [d0, stepIdealC, ht']
    simp_rw [hslot]
    rw [sum_remSlots_idx_eq st.remSlots hnd hlen (fun x => if x ∈ st.curSt.activeSet then
      ∑ j : Torus3D H.L, Eγ4 x * ‖tilePhysH T st i x * tilePhysH T st x j‖ ^ 4 / T.t ^ 2 else 0),
      ← Finset.sum_filter, show st.remSlots.toFinset.filter (fun x => x ∈ st.curSt.activeSet) = R by ext x; simp [R]]
    have habs5 := (TrialConc.cubic_return_exponent_absorption ht0 ht1).2.2.2.2
    calc _ ≤ slotGammaFourthConst P.C_r P.c_A * (H0 * T.Hscale) ^ 2 / T.t := hpm.2.2.2.2
      _ = slotGammaFourthConst P.C_r P.c_A * H0 ^ 2 * (T.Hscale ^ 2 / T.t) := by ring
      _ ≤ slotGammaFourthConst P.C_r P.c_A * H0 ^ 2 * (T.t ^ Freedman.kPar * T.Hscale) := mul_le_mul_of_nonneg_left habs5 (by positivity)
      _ = _ := by ring
  have hpow_err : T.t * T.t ^ (1 - 4 * Freedman.aPar - 30 * Freedman.uPar) ≤ T.t ^ Freedman.kPar * T.Hscale := by
    unfold TileConfig.Hscale
    rw [show T.t * T.t ^ (1 - 4 * Freedman.aPar - 30 * Freedman.uPar) = T.t ^ (1 : ℝ) * T.t ^ (1 - 4 * Freedman.aPar - 30 * Freedman.uPar) by rw [Real.rpow_one],
      ← Real.rpow_add ht0, ← Real.rpow_add ht0]
    exact Real.rpow_le_rpow_of_exponent_ge ht0 ht1 (by unfold Freedman.aPar Freedman.uPar Freedman.kPar Freedman.aStarPar Freedman.sPar Freedman.deltaPar; norm_num)
  have hfac : ∀ f : Fin (T.numSlots - k) → Bool → ((c : {c // c ∈ Srest}) → TileVal H.L T.numSlots T.U_phys (H.m - s) c.1) → ℝ,
      ∀ c : ℝ, ∑ idx, (2⁻¹ : ℝ) * ∑ ξ, ∑ u, wt u * (c * f idx ξ u) = c * ∑ idx, (2⁻¹ : ℝ) * ∑ ξ, ∑ u, wt u * f idx ξ u := fun f c => by
    simp_rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have hadd_avg : ∀ (a b : ℝ)
      (F G : Fin (T.numSlots - k) → Bool → ((c : {c // c ∈ Srest}) → TileVal H.L T.numSlots T.U_phys (H.m - s) c.1) → ℝ),
      ∑ idx : Fin (T.numSlots - k), (2⁻¹ : ℝ) * ∑ ξ : Bool, ∑ u, wt u * (a * F idx ξ u + b * G idx ξ u) =
      a * (∑ idx : Fin (T.numSlots - k), (2⁻¹ : ℝ) * ∑ ξ : Bool, ∑ u, wt u * F idx ξ u) +
      b * (∑ idx : Fin (T.numSlots - k), (2⁻¹ : ℝ) * ∑ ξ : Bool, ∑ u, wt u * G idx ξ u) := fun a b F G => by
    simp_rw [mul_add, Finset.sum_add_distrib, mul_add, Finset.sum_add_distrib]
    rw [hfac F a, hfac G b]
  have h1 : ∑ idx : Fin (T.numSlots - k), (2⁻¹ : ℝ) * ∑ ξ : Bool, ∑ u, wt u *
        (let x := st.remSlots[idx.val]'(by rw [hlen]; exact idx.isLt); let ω' := stepOverride T st0 initSign A_pass k hk ω idx ξ u
         if i ∈ st.curSt.activeSet \ stepZdel T st x ω' then ∑ j : Torus3D H.L, ‖tilePhysH T st i j‖ ^ 2 * ‖stepFillH T st x ξ ω' i j‖ ^ 2 else 0) ≤
      (4 * cubicReturnConst C_pre P.c_r P.C_r P.c_A P.C_A + 2 * C_pre ^ 2 * K * C_col ^ 4 * M5 ^ 10) * T.t ^ Freedman.kPar * T.Hscale := by
    have hpt : ∀ idx ξ u, let x := st.remSlots[idx.val]'(by rw [hlen]; exact idx.isLt); let ω' := stepOverride T st0 initSign A_pass k hk ω idx ξ u
        (if i ∈ st.curSt.activeSet \ stepZdel T st x ω' then ∑ j : Torus3D H.L, ‖tilePhysH T st i j‖ ^ 2 * ‖stepFillH T st x ξ ω' i j‖ ^ 2 else 0) ≤
          2 * (∑ j : Torus3D H.L, ‖tilePhysH T st i j‖ ^ 2 * ‖d0 idx ξ u j‖ ^ 2) +
          2 * (C_pre ^ 2 * T.t) * ∑ j : Torus3D H.L, ‖stepFillH T st x ξ ω' i j - d0 idx ξ u j‖ ^ 2 := fun idx ξ u => by
      intro x ω'; split_ifs
      · calc _ ≤ ∑ j : Torus3D H.L, (2 * (‖tilePhysH T st i j‖ ^ 2 * ‖d0 idx ξ u j‖ ^ 2) +
                2 * (C_pre ^ 2 * T.t) * ‖stepFillH T st x ξ ω' i j - d0 idx ξ u j‖ ^ 2) := Finset.sum_le_sum fun j _ => by
              have h2 := (TrialConc.norm_add_sq_and_pow_four_le (d0 idx ξ u j) (stepFillH T st x ξ ω' i j - d0 idx ξ u j)).1
              rw [add_sub_cancel] at h2
              have hh2 : ‖tilePhysH T st i j‖ ^ 2 ≤ C_pre ^ 2 * T.t := by have := pow_le_pow_left₀ (norm_nonneg _) (han.2.1 i j) 2; rwa [mul_pow, Real.sq_sqrt ht0.le] at this
              have hm1 := mul_le_mul_of_nonneg_left h2 (sq_nonneg ‖tilePhysH T st i j‖)
              have hm2 := mul_le_mul_of_nonneg_right hh2 (sq_nonneg ‖stepFillH T st x ξ ω' i j - d0 idx ξ u j‖)
              linarith
          _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      · exact add_nonneg (mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => by positivity)) (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _))
    have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin (T.numSlots - k)))) fun idx _ =>
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum (s := (Finset.univ : Finset Bool)) fun ξ _ =>
        Finset.sum_le_sum (s := Finset.univ) fun u _ =>
          mul_le_mul_of_nonneg_left (hpt idx ξ u) (hwt_nn u)) (by norm_num : (0 : ℝ) ≤ 2⁻¹)
    rw [hadd_avg 2 (2 * (C_pre ^ 2 * T.t))] at hsum
    have h2b := mul_le_mul_of_nonneg_left herr_l2_sum (by positivity : 0 ≤ 2 * (C_pre ^ 2 * T.t))
    have h2c : 2 * (C_pre ^ 2 * T.t) * (K * C_col ^ 4 * M5 ^ 10 * T.t ^ (1 - 4 * Freedman.aPar - 30 * Freedman.uPar)) ≤
        2 * C_pre ^ 2 * K * C_col ^ 4 * M5 ^ 10 * T.t ^ Freedman.kPar * T.Hscale := by
      rw [show 2 * (C_pre ^ 2 * T.t) * (K * C_col ^ 4 * M5 ^ 10 * T.t ^ (1 - 4 * Freedman.aPar - 30 * Freedman.uPar)) =
        2 * C_pre ^ 2 * K * C_col ^ 4 * M5 ^ 10 * (T.t * T.t ^ (1 - 4 * Freedman.aPar - 30 * Freedman.uPar)) by ring]
      exact (mul_le_mul_of_nonneg_left hpow_err (by positivity)).trans_eq (by ring)
    exact hsum.trans ((add_le_add (mul_le_mul_of_nonneg_left hd0_h2_sum (by norm_num)) (h2b.trans h2c)).trans_eq (by ring))
  have h2 : ∑ idx : Fin (T.numSlots - k), (2⁻¹ : ℝ) * ∑ ξ : Bool, ∑ u, wt u *
        (let x := st.remSlots[idx.val]'(by rw [hlen]; exact idx.isLt); let ω' := stepOverride T st0 initSign A_pass k hk ω idx ξ u
         if i ∈ st.curSt.activeSet \ stepZdel T st x ω' then ∑ j : Torus3D H.L, ‖stepFillH T st x ξ ω' i j‖ ^ 4 else 0) ≤
      (8 * slotGammaFourthConst P.C_r P.c_A * H0 ^ 2 +
        8 * (G + slotGammaMaxConst P.C_r P.c_A * C_pre) ^ 2 * C_pre ^ 2 * K * C_col ^ 4 * M5 ^ 10) * T.t ^ Freedman.kPar * T.Hscale := by
    have hpt : ∀ idx ξ u, let x := st.remSlots[idx.val]'(by rw [hlen]; exact idx.isLt); let ω' := stepOverride T st0 initSign A_pass k hk ω idx ξ u
        (if i ∈ st.curSt.activeSet \ stepZdel T st x ω' then ∑ j : Torus3D H.L, ‖stepFillH T st x ξ ω' i j‖ ^ 4 else 0) ≤
          8 * (∑ j : Torus3D H.L, ‖d0 idx ξ u j‖ ^ 4) +
          8 * ((G + slotGammaMaxConst P.C_r P.c_A * C_pre) ^ 2 * C_pre ^ 2 * T.t) *
            ∑ j : Torus3D H.L, ‖stepFillH T st x ξ ω' i j - d0 idx ξ u j‖ ^ 2 := fun idx ξ u => by
      dsimp only; split_ifs with hi'
      · set x := st.remSlots[idx.val]'(by rw [hlen]; exact idx.isLt)
        set ω' := stepOverride T st0 initSign A_pass k hk ω idx ξ u
        have hx_rem : x ∈ st.remSlots := List.getElem_mem _
        by_cases hx_act : x ∈ st.curSt.activeSet
        · have hguard := runTilePrefix_coupled_guard_sep T st0 initSign A_pass k ω x hx_rem
          have hG_le : ∑ δ ∈ cascadeDispBall T, ∑ δ' ∈ cascadeDispBall T, ‖stepDispC T st x ξ ω' δ δ'‖ * ‖tilePhysH T st i (x + δ)‖ ≤ G :=
            (stepFillH_row_gain_B_le hpre hsm hB hx_rem hx_act hguard ξ ω' hi').trans
              (by simpa using mul_le_mul_of_nonneg_left (Real.rpow_le_one ht0.le ht1 (by unfold Freedman.betaPar Freedman.uPar; norm_num)) hG_pos.le)
          have hd_max : ∀ j, ‖stepFillH T st x ξ ω' i j - d0 idx ξ u j‖ ≤ (G + slotGammaMaxConst P.C_r P.c_A * C_pre) * C_pre * Real.sqrt T.t := fun j => by
            have h1 : ‖stepFillH T st x ξ ω' i j‖ ≤ G * C_pre * Real.sqrt T.t := by
              unfold stepFillH; rw [norm_neg]
              calc _ ≤ ∑ δ ∈ cascadeDispBall T, ∑ δ' ∈ cascadeDispBall T, (‖stepDispC T st x ξ ω' δ δ'‖ * ‖tilePhysH T st i (x + δ)‖) * (C_pre * Real.sqrt T.t) :=
                    (norm_sum_le _ _).trans (Finset.sum_le_sum fun δ _ => (norm_sum_le _ _).trans (Finset.sum_le_sum fun δ' _ => by
                      rw [norm_mul, norm_mul]; exact mul_le_mul_of_nonneg_left (han.2.1 (x + δ') j) (by positivity)))
                _ = (∑ δ ∈ cascadeDispBall T, ∑ δ' ∈ cascadeDispBall T, ‖stepDispC T st x ξ ω' δ δ'‖ * ‖tilePhysH T st i (x + δ)‖) * (C_pre * Real.sqrt T.t) := by simp_rw [← Finset.sum_mul]
                _ ≤ G * (C_pre * Real.sqrt T.t) := mul_le_mul_of_nonneg_right hG_le (by positivity)
                _ = _ := by ring
            have h2 : ‖d0 idx ξ u j‖ ≤ slotGammaMaxConst P.C_r P.c_A * C_pre ^ 2 * Real.sqrt T.t := by
              have hγ := ((tile_single_slot_gamma_and_c_moments hpre hsm.ht_small hsm.ht_U hsm.ht_aux hsm.ht_sec hsm.hlam_r hx_rem hx_act).2.2.2.2.2.2.2.2.2.2.2.1 ξ (omegaNextFlip T ω' x)).trans
                (by simpa using mul_le_mul_of_nonneg_left (lam_le_one H) hgm_nn)
              have hx_nt : (st.curSt.site x).kind ≠ .terminal := (Finset.mem_filter.mp hx_act).2
              have hnt' : (st.curSt.site (st.remSlots[idx.val]'(by rw [hlen]; exact idx.isLt))).kind ≠ .terminal := hx_nt
              dsimp only [d0]; unfold stepIdealC; simp only [hnt', and_self, ↓reduceIte]
              change ‖(-(slotGamma T st x ξ (omegaNextFlip T ω' x) / (Real.sqrt T.t : ℂ))) * tilePhysH T st i x * tilePhysH T st x j‖ ≤ _
              rw [norm_mul, norm_mul, norm_neg, norm_div, Complex.norm_of_nonneg (Real.sqrt_nonneg _)]
              exact (mul_le_mul (mul_le_mul (div_le_div_of_nonneg_right hγ (Real.sqrt_nonneg _)) (han.2.1 i x) (norm_nonneg _) (by positivity))
                (han.2.1 x j) (norm_nonneg _) (by positivity)).trans_eq (by field_simp [(Real.sqrt_pos.mpr ht0).ne'])
            exact (norm_sub_le _ _).trans (by linarith)
          calc _ ≤ ∑ j : Torus3D H.L, (8 * ‖d0 idx ξ u j‖ ^ 4 + 8 * ((G + slotGammaMaxConst P.C_r P.c_A * C_pre) ^ 2 * C_pre ^ 2 * T.t) * ‖stepFillH T st x ξ ω' i j - d0 idx ξ u j‖ ^ 2) :=
                Finset.sum_le_sum fun j _ => by
                  have h4 := (TrialConc.norm_add_sq_and_pow_four_le (d0 idx ξ u j) (stepFillH T st x ξ ω' i j - d0 idx ξ u j)).2
                  rw [add_sub_cancel] at h4
                  have hdm2 := pow_le_pow_left₀ (norm_nonneg _) (hd_max j) 2
                  rw [mul_pow, mul_pow, Real.sq_sqrt ht0.le] at hdm2
                  have h4e : ‖stepFillH T st x ξ ω' i j - d0 idx ξ u j‖ ^ 4 ≤
                      ((G + slotGammaMaxConst P.C_r P.c_A * C_pre) ^ 2 * C_pre ^ 2 * T.t) * ‖stepFillH T st x ξ ω' i j - d0 idx ξ u j‖ ^ 2 := by
                    rw [show ‖stepFillH T st x ξ ω' i j - d0 idx ξ u j‖ ^ 4 = ‖stepFillH T st x ξ ω' i j - d0 idx ξ u j‖ ^ 2 * ‖stepFillH T st x ξ ω' i j - d0 idx ξ u j‖ ^ 2 by ring]
                    exact mul_le_mul_of_nonneg_right hdm2 (sq_nonneg _)
                  linarith
            _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        · have ht : (st.curSt.site x).kind = .terminal := by by_contra h; exact hx_act (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
          simp_rw [show ∀ j, stepFillH T st x ξ ω' i j = 0 from fun j => by unfold stepFillH; simp [stepDispC, ht], norm_zero, zero_pow (by norm_num : 4 ≠ 0), Finset.sum_const_zero]
          exact add_nonneg (mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => by positivity)) (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _))
      · exact add_nonneg (mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => by positivity)) (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _))
    have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin (T.numSlots - k)))) fun idx _ =>
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum (s := (Finset.univ : Finset Bool)) fun ξ _ =>
        Finset.sum_le_sum (s := Finset.univ) fun u _ =>
          mul_le_mul_of_nonneg_left (hpt idx ξ u) (hwt_nn u)) (by norm_num : (0 : ℝ) ≤ 2⁻¹)
    rw [hadd_avg 8 (8 * ((G + slotGammaMaxConst P.C_r P.c_A * C_pre) ^ 2 * C_pre ^ 2 * T.t))] at hsum
    have h2b := mul_le_mul_of_nonneg_left herr_l2_sum (by positivity : 0 ≤ 8 * ((G + slotGammaMaxConst P.C_r P.c_A * C_pre) ^ 2 * C_pre ^ 2 * T.t))
    have h2c : 8 * ((G + slotGammaMaxConst P.C_r P.c_A * C_pre) ^ 2 * C_pre ^ 2 * T.t) * (K * C_col ^ 4 * M5 ^ 10 * T.t ^ (1 - 4 * Freedman.aPar - 30 * Freedman.uPar)) ≤
        8 * (G + slotGammaMaxConst P.C_r P.c_A * C_pre) ^ 2 * C_pre ^ 2 * K * C_col ^ 4 * M5 ^ 10 * T.t ^ Freedman.kPar * T.Hscale := by
      rw [show 8 * ((G + slotGammaMaxConst P.C_r P.c_A * C_pre) ^ 2 * C_pre ^ 2 * T.t) * (K * C_col ^ 4 * M5 ^ 10 * T.t ^ (1 - 4 * Freedman.aPar - 30 * Freedman.uPar)) =
        8 * (G + slotGammaMaxConst P.C_r P.c_A * C_pre) ^ 2 * C_pre ^ 2 * K * C_col ^ 4 * M5 ^ 10 * (T.t * T.t ^ (1 - 4 * Freedman.aPar - 30 * Freedman.uPar)) by ring]
      exact (mul_le_mul_of_nonneg_left hpow_err (by positivity)).trans_eq (by ring)
    exact hsum.trans ((add_le_add (mul_le_mul_of_nonneg_left hd0_l4_sum (by norm_num)) (h2b.trans h2c)).trans_eq (by ring))
  have h3_hZ := step_H_Zdel_l4_sum_le (i := i) st0 initSign hk hB ω hstop hpre hsm
  have h3 : ∑ idx : Fin (T.numSlots - k), (2⁻¹ : ℝ) * ∑ ξ : Bool, ∑ u, wt u *
        (let x := st.remSlots[idx.val]'(by rw [hlen]; exact idx.isLt); let ω' := stepOverride T st0 initSign A_pass k hk ω idx ξ u
         if i ∈ st.curSt.activeSet \ stepZdel T st x ω' then ∑ j ∈ stepZdel T st x ω', ‖tilePhysH T st i j + stepFillH T st x ξ ω' i j‖ ^ 4 else 0) ≤
      Cq * T.t ^ Freedman.kPar * T.Hscale := by
    have hpt : ∀ idx ξ u, let x := st.remSlots[idx.val]'(by rw [hlen]; exact idx.isLt); let ω' := stepOverride T st0 initSign A_pass k hk ω idx ξ u
        (if i ∈ st.curSt.activeSet \ stepZdel T st x ω' then ∑ j ∈ stepZdel T st x ω', ‖tilePhysH T st i j + stepFillH T st x ξ ω' i j‖ ^ 4 else 0) ≤
          8 * (∑ j ∈ stepZdel T st x ω', ‖tilePhysH T st i j‖ ^ 4) +
          8 * (if i ∈ st.curSt.activeSet \ stepZdel T st x ω' then ∑ j : Torus3D H.L, ‖stepFillH T st x ξ ω' i j‖ ^ 4 else 0) := fun idx ξ u => by
      dsimp only; split_ifs
      · calc _ ≤ ∑ j ∈ stepZdel T st _ _, (8 * ‖tilePhysH T st i j‖ ^ 4 + 8 * ‖stepFillH T st _ ξ _ i j‖ ^ 4) :=
              Finset.sum_le_sum fun j _ => (TrialConc.norm_add_sq_and_pow_four_le _ _).2
          _ = 8 * (∑ j ∈ stepZdel T st _ _, ‖tilePhysH T st i j‖ ^ 4) + 8 * ∑ j ∈ stepZdel T st _ _, ‖stepFillH T st _ ξ _ i j‖ ^ 4 := by
              rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
          _ ≤ _ := add_le_add le_rfl (mul_le_mul_of_nonneg_left (Finset.sum_le_univ_sum_of_nonneg fun _ => by positivity) (by norm_num))
      · rw [mul_zero, add_zero]; exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => by positivity)
    have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin (T.numSlots - k)))) fun idx _ =>
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum (s := (Finset.univ : Finset Bool)) fun ξ _ =>
        Finset.sum_le_sum (s := Finset.univ) fun u _ =>
          mul_le_mul_of_nonneg_left (hpt idx ξ u) (hwt_nn u)) (by norm_num : (0 : ℝ) ≤ 2⁻¹)
    rw [hadd_avg 8 8] at hsum
    have h3_le : 16 * M5 * H0 + 64 * slotGammaFourthConst P.C_r P.c_A * H0 ^ 2 +
        64 * (G + slotGammaMaxConst P.C_r P.c_A * C_pre) ^ 2 * C_pre ^ 2 * K * C_col ^ 4 * M5 ^ 10 ≤ Cq :=
      le_trans (le_max_right _ _) (le_max_right _ _)
    have hcomb := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h3_le (Real.rpow_nonneg ht0.le Freedman.kPar)) hH_nn
    exact hsum.trans ((add_le_add (mul_le_mul_of_nonneg_left h3_hZ (by norm_num)) (mul_le_mul_of_nonneg_left h2 (by norm_num))).trans ((le_of_eq (by dsimp only [M5, H0]; ring)).trans hcomb))
  exact ⟨h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg ht0.le _)) hH_nn),
    h2.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_trans (le_max_left _ _) (le_max_right _ _)) (Real.rpow_nonneg ht0.le _)) hH_nn),
    h3⟩

/-- Ideal linear drift bound for `H_i` via `TrialConc.principal_diag_h_mean_l2_le` (factored for fast elaboration). -/
private lemma step_H_L0_mean_le {A_pass C_pre : ℝ} {T : TileConfig P H s l}
    (st0 : GlobalStageState H.L) (initSign : Torus3D H.L → Bool)
    {k : ℕ} (hk : k < T.numSlots) {i : Torus3D H.L} (hi : i ∈ T.Q_test) (ω : TileOmega P H T)
    (hstop : (runTilePrefix T st0 initSign A_pass k ω).stopped = false)
    (hpre : TilePrestateCond P H T A_pass C_pre (runTilePrefix T st0 initSign A_pass k ω))
    (hsm : TileStepSmallParams P H T C_pre)
    (hiA : i ∈ (runTilePrefix T st0 initSign A_pass k ω).curSt.activeSet) :
    let st := runTilePrefix T st0 initSign A_pass k ω
    let hlen := (runTilePrefix_remSlots_invariants T st0 initSign A_pass k ω).1 hstop hk.le
    let Srest := stepRestCoords T st0 initSign A_pass k hk ω
    let wt := fun u : (c : {c // c ∈ Srest}) → TileVal H.L T.numSlots T.U_phys (H.m - s) c.1 => ∏ c, (tileP T).margin c.1 (u c)
    let C_col := physColConst C_pre P.c_r P.C_r P.c_A P.C_A
    let C_8 := physGramConst C_pre P.c_r P.C_r P.c_A P.C_A
    |∑ idx : Fin (T.numSlots - k), 2⁻¹ * ∑ ξ : Bool, ∑ u, wt u *
      (let x := st.remSlots[idx.val]'(by rw [hlen]; exact idx.isLt)
       4 * ∑ j ∈ Finset.univ.erase i, ‖tilePhysH T st i j‖ ^ 2 *
         (star (tilePhysH T st i j) * (-(stepIdealC T st x ξ (stepOverride T st0 initSign A_pass k hk ω idx ξ u) 0 0) * tilePhysH T st i x * tilePhysH T st x j)).re)| ≤
      4 * Real.sqrt C_pre * (Real.sqrt 2 * C_8 * slotGammaMeanConst C_pre P.C_r P.c_A * Real.sqrt (4 + C_pre ^ 4 + C_pre ^ 2 + C_col ^ 2)) *
        T.t ^ Freedman.kPar * T.Hscale := by
  intro st hlen Srest wt C_col C_8
  have ht0 := T.t_pos; have ht1 := T.t_le_one; have hcr := P.hcr_pos; have hcA := P.hcA_pos
  have hC0 : 0 < C_pre := lt_of_lt_of_le zero_lt_one hpre.hC_ge1
  have han := tilePrestate_physH_analytic_bounds hpre
  have hnd : st.remSlots.Nodup := (runTilePrefix_remSlots_invariants T st0 initSign A_pass k ω).2
  have hg1_nn : 0 ≤ slotGammaMeanConst C_pre P.C_r P.c_A := le_trans (by norm_num) (le_max_left _ _)
  let R : Finset (Torus3D H.L) := st.remSlots.toFinset ∩ st.curSt.activeSet
  let Eγ : Torus3D H.L → ℂ := fun x => ((1 / 2 : ℝ) : ℂ) * ∑ ξ : Bool, ∑ f : Bool, ((Replay.flipStepWeight P.q s f : ℝ) : ℂ) * slotGamma T st x ξ f
  have hL0_eq : ∑ idx : Fin (T.numSlots - k), 2⁻¹ * ∑ ξ : Bool, ∑ u, wt u *
        (let x := st.remSlots[idx.val]'(by rw [hlen]; exact idx.isLt)
         4 * ∑ j ∈ Finset.univ.erase i, ‖tilePhysH T st i j‖ ^ 2 *
           (star (tilePhysH T st i j) * (-(stepIdealC T st x ξ (stepOverride T st0 initSign A_pass k hk ω idx ξ u) 0 0) * tilePhysH T st i x * tilePhysH T st x j)).re) =
      4 * ∑ j ∈ Finset.univ.erase i, ‖tilePhysH T st i j‖ ^ 2 * (star (tilePhysH T st i j) * TrialConc.sumPrincipalRowMean (tilePhysH T st) Eγ T.t R i j).re := by
    have hslot : ∀ idx : Fin (T.numSlots - k), let x := st.remSlots[idx.val]'(by rw [hlen]; exact idx.isLt)
        2⁻¹ * ∑ ξ : Bool, ∑ u, wt u * (4 * ∑ j ∈ Finset.univ.erase i, ‖tilePhysH T st i j‖ ^ 2 *
          (star (tilePhysH T st i j) * (-(stepIdealC T st x ξ (stepOverride T st0 initSign A_pass k hk ω idx ξ u) 0 0) * tilePhysH T st i x * tilePhysH T st x j)).re) =
          if x ∈ st.curSt.activeSet then 4 * ∑ j ∈ Finset.univ.erase i, ‖tilePhysH T st i j‖ ^ 2 *
            (star (tilePhysH T st i j) * TrialConc.principalRowInc (tilePhysH T st) Eγ T.t x i j).re else 0 := fun idx => by
      intro x; have hx_rem : x ∈ st.remSlots := List.getElem_mem _
      by_cases hx_act : x ∈ st.curSt.activeSet
      · rw [ite_eq_left hx_act]; have hx_nt : (st.curSt.site x).kind ≠ .terminal := (Finset.mem_filter.mp hx_act).2
        have hpt : ∀ ξ u, 4 * ∑ j ∈ Finset.univ.erase i, ‖tilePhysH T st i j‖ ^ 2 *
            (star (tilePhysH T st i j) * (-(stepIdealC T st x ξ (stepOverride T st0 initSign A_pass k hk ω idx ξ u) 0 0) * tilePhysH T st i x * tilePhysH T st x j)).re =
            4 * ∑ j ∈ Finset.univ.erase i, ‖tilePhysH T st i j‖ ^ 2 *
              (star (tilePhysH T st i j) * (-(slotGamma T st x ξ (omegaNextFlip T (stepOverride T st0 initSign A_pass k hk ω idx ξ u) x) / (Real.sqrt T.t : ℂ)) *
                tilePhysH T st i x * tilePhysH T st x j)).re := fun ξ u => by unfold stepIdealC; simp only [hx_nt, and_self, ↓reduceIte]
        simp_rw [hpt]
        have havg := avg_over_aux_and_rest_of_nextFlip T st0 initSign A_pass hk ω hstop hx_rem hx_act idx
          (fun ξ f => 4 * ∑ j ∈ Finset.univ.erase i, ‖tilePhysH T st i j‖ ^ 2 *
            (star (tilePhysH T st i j) * (-(slotGamma T st x ξ f / (Real.sqrt T.t : ℂ)) * tilePhysH T st i x * tilePhysH T st x j)).re)
        simp only [smul_eq_mul, one_div] at havg; rw [havg]
        have hlin : ∀ j : Torus3D H.L, (2⁻¹ : ℝ) * ∑ ξ : Bool, ∑ f : Bool, Replay.flipStepWeight P.q s f *
            (star (tilePhysH T st i j) * (-(slotGamma T st x ξ f / (Real.sqrt T.t : ℂ)) * tilePhysH T st i x * tilePhysH T st x j)).re =
            (star (tilePhysH T st i j) * TrialConc.principalRowInc (tilePhysH T st) Eγ T.t x i j).re := fun j => by
          have hre : ∀ r : ℝ, ∀ c : ℂ, r * c.re = ((r : ℂ) * c).re := fun r c => by simp
          simp_rw [hre, ← Complex.re_sum, hre]; congr 1
          unfold TrialConc.principalRowInc
          have hneg : -(Eγ x) = ((2⁻¹ : ℝ) : ℂ) * ∑ ξ : Bool, ∑ f : Bool, -(((Replay.flipStepWeight P.q s f : ℝ) : ℂ) * slotGamma T st x ξ f) := by
            dsimp only [Eγ]; simp only [one_div, Complex.ofReal_inv, Complex.ofReal_ofNat]
            rw [← mul_neg, ← Finset.sum_neg_distrib]; congr 1
            exact Finset.sum_congr rfl fun _ _ => by rw [Finset.sum_neg_distrib]
          rw [hneg]; simp only [Finset.mul_sum, Finset.sum_mul, Finset.sum_div]
          exact Finset.sum_congr rfl fun ξ _ => Finset.sum_congr rfl fun f _ => by ring
        simp_rw [← hlin, Finset.mul_sum]; conv_lhs => arg 2; ext ξ; rw [Finset.sum_comm]
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ => ?_
        exact Finset.sum_congr rfl fun ξ _ => Finset.sum_congr rfl fun f _ => by ring
      · rw [ite_eq_right hx_act]; have ht : (st.curSt.site x).kind = .terminal := by by_contra h; exact hx_act (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
        simp [stepIdealC, ht]
    simp_rw [hslot]
    rw [sum_remSlots_idx_eq st.remSlots hnd hlen (fun x => if x ∈ st.curSt.activeSet then 4 * ∑ j ∈ Finset.univ.erase i,
      ‖tilePhysH T st i j‖ ^ 2 * (star (tilePhysH T st i j) * TrialConc.principalRowInc (tilePhysH T st) Eγ T.t x i j).re else 0),
      ← Finset.sum_filter, show st.remSlots.toFinset.filter (fun x => x ∈ st.curSt.activeSet) = R by ext x; simp [R],
      ← Finset.mul_sum, Finset.sum_comm]
    congr 1; refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.mul_sum]; congr 1; unfold TrialConc.sumPrincipalRowMean; rw [Finset.mul_sum, Complex.re_sum]
  rw [hL0_eq]
  have hL_abs := (TrialConc.fourthSum_linear_and_jump_bounds (fun j => tilePhysH T st i j) (fun j => TrialConc.sumPrincipalRowMean (tilePhysH T st) Eγ T.t R i j) i).1
  have hdiag_op : ∀ v : Torus3D H.L → ℂ, ∑ j : Torus3D H.L, ‖tilePhysH T st i j * ∑ x : Torus3D H.L, v x * tilePhysH T st x j‖ ^ 2 ≤
      C_8 ^ 2 * T.t ^ ((Freedman.deltaPar + 2 * Freedman.etaPar) / 2) * ∑ x : Torus3D H.L, ‖v x‖ ^ 2 := fun v => by
    have hop := (Traces.opNormLe_iff_sq _ (mul_nonneg (physGramConst_pos hpre.hC_ge1 hcr P.hcr_le hcA P.hcA_le).le (Real.rpow_nonneg ht0.le _))).mp (han.2.2.2.2 i) v
    have hlhs : ∑ j : Torus3D H.L, ‖tilePhysH T st i j * ∑ x : Torus3D H.L, v x * tilePhysH T st x j‖ ^ 2 =
        Traces.vecNormSq ((Matrix.diagonal (fun j => tilePhysH T st i j) * tilePhysH T st) *ᵥ v) := Finset.sum_congr rfl fun j _ => by
      congr 2; simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.diagonal_apply, ite_mul, zero_mul,
        Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.mul_sum]
      exact Finset.sum_congr rfl fun x _ => by
        have hsym : tilePhysH T st j x = tilePhysH T st x j := by simpa [Matrix.transpose_apply] using congrFun (congrFun han.1 x) j
        rw [hsym]; ring
    rw [hlhs]; refine hop.trans_eq ?_
    rw [mul_pow, ← Real.rpow_natCast (T.t ^ _) 2, ← Real.rpow_mul ht0.le]; congr 3; push_cast; ring
  have hpd := TrialConc.principal_diag_h_mean_l2_le (tilePhysH T st) Eγ (tileDiagU T st) R i
    (physGramConst_pos hpre.hC_ge1 hcr P.hcr_le hcA P.hcA_le).le hg1_nn P.hw_pos.le ht0 hdiag_op (fun x hx => by
      have hm := (tile_single_slot_gamma_and_c_moments hpre hsm.ht_small hsm.ht_U hsm.ht_aux hsm.ht_sec hsm.hlam_r
        (List.mem_toFinset.mp (Finset.mem_inter.mp hx).1) (Finset.mem_inter.mp hx).2).2.2.1
      simpa only [mul_assoc] using hm)
  have hS_sum : ∑ x ∈ R, ‖tilePhysH T st i x‖ ^ 2 * (‖tileDiagU T st x‖ ^ 2 + T.t) ≤ (4 + C_pre ^ 4 + C_pre ^ 2 + C_col ^ 2) * T.t ^ (Freedman.deltaPar / 2) := by
    refine (Finset.sum_le_univ_sum_of_nonneg fun _ => by positivity).trans ?_
    simp_rw [mul_add, Finset.sum_add_distrib]
    have hS1 : ∑ x : Torus3D H.L, ‖tilePhysH T st i x‖ ^ 2 * ‖tileDiagU T st x‖ ^ 2 ≤ (4 + C_pre ^ 4) * T.t ^ (Freedman.deltaPar / 2) := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i),
        show ∑ x ∈ Finset.univ.erase i, ‖tilePhysH T st i x‖ ^ 2 * ‖tileDiagU T st x‖ ^ 2 = TrialUpdates.weightedDefectS (tilePhysH T st) (tileDiagU T st) i by
          rw [weightedDefectS_eq_erase]; exact Finset.sum_congr rfl fun _ _ => by rw [norm_mul, mul_pow]]
      have hd : ‖tilePhysH T st i i‖ ^ 2 * ‖tileDiagU T st i‖ ^ 2 ≤ C_pre ^ 4 * T.t ^ (Freedman.deltaPar / 2) := by
        have h1 := pow_le_pow_left₀ (norm_nonneg _) (han.2.1 i i) 2; rw [mul_pow, Real.sq_sqrt ht0.le] at h1
        have ha1 : T.t ^ Freedman.aStarPar ≤ 1 := Real.rpow_le_one ht0.le ht1 (by unfold Freedman.aStarPar Freedman.sPar; norm_num)
        have hUi : ‖tileDiagU T st i‖ ≤ C_pre := (hpre.hU_cap i hiA).trans (by nlinarith [ha1, hC0])
        have h2 := pow_le_pow_left₀ (norm_nonneg _) hUi 2
        have ht_le : T.t ≤ T.t ^ (Freedman.deltaPar / 2) := by
          conv_lhs => rw [← Real.rpow_one T.t]
          exact Real.rpow_le_rpow_of_exponent_ge ht0 ht1 (by unfold Freedman.deltaPar; norm_num)
        calc _ ≤ (C_pre ^ 2 * T.t) * C_pre ^ 2 := mul_le_mul h1 h2 (sq_nonneg _) (by positivity)
          _ = C_pre ^ 4 * T.t := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left ht_le (by positivity)
      have hSt := (hpre.hS_test i hi hiA).trans (tileConfig_rExp_bounds T).2.2.2.2
      linarith [show (4 + C_pre ^ 4) * T.t ^ (Freedman.deltaPar / 2) = 4 * T.t ^ (Freedman.deltaPar / 2) + C_pre ^ 4 * T.t ^ (Freedman.deltaPar / 2) by ring]
    have hS2 : ∑ x : Torus3D H.L, ‖tilePhysH T st i x‖ ^ 2 * T.t ≤ C_col ^ 2 * T.t ^ (Freedman.deltaPar / 2) := by
      rw [← Finset.sum_mul]
      have ht_le : T.t ≤ T.t ^ (Freedman.deltaPar / 2) := by
        conv_lhs => rw [← Real.rpow_one T.t]
        exact Real.rpow_le_rpow_of_exponent_ge ht0 ht1 (by unfold Freedman.deltaPar; norm_num)
      exact mul_le_mul (han.2.2.1 i) ht_le ht0.le (by positivity)
    have : 0 ≤ C_pre ^ 2 * T.t ^ (Freedman.deltaPar / 2) := by positivity
    linarith
  have hHi : ∑ j ∈ Finset.univ.erase i, ‖tilePhysH T st i j‖ ^ 4 ≤ C_pre * T.Hscale := by rw [← rowFourthSumH_eq_erase]; exact hpre.hH_cap i hiA
  have hpow_eta : Real.sqrt T.Hscale * (Real.sqrt T.t * T.t ^ ((Freedman.deltaPar + 2 * Freedman.etaPar) / 4) * Real.sqrt (T.t ^ (Freedman.deltaPar / 2))) ≤ T.t ^ Freedman.kPar * T.Hscale := by
    unfold TileConfig.Hscale; simp_rw [Real.sqrt_eq_rpow]
    rw [← Real.rpow_mul ht0.le, ← Real.rpow_mul ht0.le, ← mul_assoc, ← mul_assoc, ← Real.rpow_add ht0, ← Real.rpow_add ht0, ← Real.rpow_add ht0, ← Real.rpow_add ht0]
    exact Real.rpow_le_rpow_of_exponent_ge ht0 ht1 (by unfold Freedman.kPar Freedman.aStarPar Freedman.sPar Freedman.deltaPar Freedman.etaPar; norm_num)
  have hpd' : Real.sqrt (∑ j ∈ Finset.univ.erase i, ‖tilePhysH T st i j * TrialConc.sumPrincipalRowMean (tilePhysH T st) Eγ T.t R i j‖ ^ 2) ≤
      Real.sqrt 2 * C_8 * slotGammaMeanConst C_pre P.C_r P.c_A * Real.sqrt (4 + C_pre ^ 4 + C_pre ^ 2 + C_col ^ 2) *
        (Real.sqrt T.t * T.t ^ ((Freedman.deltaPar + 2 * Freedman.etaPar) / 4) * Real.sqrt (T.t ^ (Freedman.deltaPar / 2))) := by
    have h1 := (Real.sqrt_le_sqrt (Finset.sum_le_univ_sum_of_nonneg (s := Finset.univ.erase i) fun _ => sq_nonneg _)).trans hpd
    have h2 := Real.sqrt_le_sqrt hS_sum; rw [Real.sqrt_mul (by positivity)] at h2
    have hw1 : P.w ≤ 1 := by linarith [P.hw_lt_quarter]
    have hC8_nn : 0 ≤ C_8 := (physGramConst_pos hpre.hC_ge1 hcr P.hcr_le hcA P.hcA_le).le
    calc _ ≤ Real.sqrt 2 * C_8 * slotGammaMeanConst C_pre P.C_r P.c_A * 1 * Real.sqrt T.t *
          T.t ^ ((Freedman.deltaPar + 2 * Freedman.etaPar) / 4) * (Real.sqrt (4 + C_pre ^ 4 + C_pre ^ 2 + C_col ^ 2) * Real.sqrt (T.t ^ (Freedman.deltaPar / 2))) :=
          h1.trans (mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hw1 (by positivity)) (Real.sqrt_nonneg _)) (Real.rpow_nonneg ht0.le _)) h2 (Real.sqrt_nonneg _) (by positivity))
      _ = _ := by ring
  have hHsq := Real.sqrt_le_sqrt hHi; rw [Real.sqrt_mul hC0.le] at hHsq
  have hC8_nn : 0 ≤ C_8 := (physGramConst_pos hpre.hC_ge1 hcr P.hcr_le hcA P.hcA_le).le
  calc _ ≤ 4 * (Real.sqrt C_pre * Real.sqrt T.Hscale) * (Real.sqrt 2 * C_8 * slotGammaMeanConst C_pre P.C_r P.c_A *
        Real.sqrt (4 + C_pre ^ 4 + C_pre ^ 2 + C_col ^ 2) * (Real.sqrt T.t * T.t ^ ((Freedman.deltaPar + 2 * Freedman.etaPar) / 4) * Real.sqrt (T.t ^ (Freedman.deltaPar / 2)))) :=
        hL_abs.trans (mul_le_mul (mul_le_mul_of_nonneg_left hHsq (by norm_num)) hpd' (Real.sqrt_nonneg _) (by positivity))
    _ = 4 * Real.sqrt C_pre * (Real.sqrt 2 * C_8 * slotGammaMeanConst C_pre P.C_r P.c_A * Real.sqrt (4 + C_pre ^ 4 + C_pre ^ 2 + C_col ^ 2)) *
        (Real.sqrt T.Hscale * (Real.sqrt T.t * T.t ^ ((Freedman.deltaPar + 2 * Freedman.etaPar) / 4) * Real.sqrt (T.t ^ (Freedman.deltaPar / 2)))) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left hpow_eta (by positivity)).trans_eq (by ring)

/-- Factored pointwise remainder bound `|ΔH_i - L0|` for `step_H_rem_mean_le`. -/
private lemma step_H_rem_pt_le {A_pass C_pre : ℝ} {T : TileConfig P H s l}
    (st0 : GlobalStageState H.L) (initSign : Torus3D H.L → Bool)
    {k : ℕ} (hk : k < T.numSlots) {i : Torus3D H.L} (ω : TileOmega P H T)
    (hstop : (runTilePrefix T st0 initSign A_pass k ω).stopped = false)
    (hpre : TilePrestateCond P H T A_pass C_pre (runTilePrefix T st0 initSign A_pass k ω))
    (hsm : TileStepSmallParams P H T C_pre)
    (hiA : i ∈ (runTilePrefix T st0 initSign A_pass k ω).curSt.activeSet)
    (idx : Fin (T.numSlots - k)) (ξ : Bool)
    (u : (c : {c // c ∈ stepRestCoords T st0 initSign A_pass k hk ω}) → TileVal H.L T.numSlots T.U_phys (H.m - s) c.1) :
    let st := runTilePrefix T st0 initSign A_pass k ω
    let hlen := (runTilePrefix_remSlots_invariants T st0 initSign A_pass k ω).1 hstop hk.le
    let x := st.remSlots[idx.val]'(by rw [hlen]; exact idx.isLt)
    let ω' := stepOverride T st0 initSign A_pass k hk ω idx ξ u
    let d0 := fun j => (-(stepIdealC T st x ξ ω' 0 0)) * tilePhysH T st i x * tilePhysH T st x j
    let L0 := 4 * ∑ j ∈ Finset.univ.erase i, ‖tilePhysH T st i j‖ ^ 2 * (star (tilePhysH T st i j) * d0 j).re
    let C_col := physColConst C_pre P.c_r P.C_r P.c_A P.C_A
    let H0 := C_pre + C_pre ^ 4
    |((runTilePrefix T st0 initSign A_pass (k + 1) ω').recH i - (runTilePrefix T st0 initSign A_pass k ω').recH i) - L0| ≤
      (if (stepZdel T st x ω').Nonempty ∧ ResetGeom.torusLinfDist H.L i x ≤ (T.B_cap + 1) * T.R0 then
        4 * slotGammaMaxConst P.C_r P.c_A * C_pre ^ 2 * C_col * Real.sqrt (H0 * T.Hscale) * Real.sqrt T.t else 0) +
      (4 * ∑ j : Torus3D H.L, ‖tilePhysH T st i j‖ ^ 3 * ∑ δ ∈ cascadeDispBall T, ∑ δ' ∈ cascadeDispBall T,
        ‖stepDispC T st x ξ ω' δ δ' - stepIdealC T st x ξ ω' δ δ'‖ * ‖tilePhysH T st i (x + δ)‖ * ‖tilePhysH T st (x + δ') j‖) +
      (8 * (if i ∈ st.curSt.activeSet \ stepZdel T st x ω' then ∑ j : Torus3D H.L, ‖tilePhysH T st i j‖ ^ 2 * ‖stepFillH T st x ξ ω' i j‖ ^ 2 else 0) +
       3 * (if i ∈ st.curSt.activeSet \ stepZdel T st x ω' then ∑ j : Torus3D H.L, ‖stepFillH T st x ξ ω' i j‖ ^ 4 else 0) +
       (if i ∈ st.curSt.activeSet \ stepZdel T st x ω' then ∑ j ∈ stepZdel T st x ω', ‖tilePhysH T st i j + stepFillH T st x ξ ω' i j‖ ^ 4 else 0)) := by
  intro st hlen x ω' d0 L0 C_col H0
  have ht0 := T.t_pos; have hcr := P.hcr_pos; have hcA := P.hcA_pos
  have hC0 : 0 < C_pre := lt_of_lt_of_le zero_lt_one hpre.hC_ge1
  have hH_nn : 0 ≤ T.Hscale := by unfold TileConfig.Hscale; positivity
  have hgm_nn : 0 ≤ slotGammaMaxConst P.C_r P.c_A := le_trans (by norm_num) (le_max_left _ _)
  have hCcol_nn : 0 ≤ C_col := (physColConst_pos hpre.hC_ge1 hcr P.hcr_le hcA P.hcA_le).le
  have han := tilePrestate_physH_analytic_bounds hpre
  have hL3_sum : ∑ j : Torus3D H.L, ‖tilePhysH T st i j‖ ^ 3 ≤ C_col * Real.sqrt (H0 * T.Hscale) := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Torus3D H.L)) (fun j => ‖tilePhysH T st i j‖) (fun j => ‖tilePhysH T st i j‖ ^ 2)
    have h1 : ∑ j : Torus3D H.L, ‖tilePhysH T st i j‖ * ‖tilePhysH T st i j‖ ^ 2 = ∑ j : Torus3D H.L, ‖tilePhysH T st i j‖ ^ 3 :=
      Finset.sum_congr rfl fun _ _ => by ring
    have h4 : ∑ j : Torus3D H.L, (‖tilePhysH T st i j‖ ^ 2) ^ 2 = ∑ j : Torus3D H.L, ‖tilePhysH T st i j‖ ^ 4 :=
      Finset.sum_congr rfl fun _ _ => by ring
    rw [h1, h4] at hcs
    refine le_of_sq_le_sq ?_ (mul_nonneg (physColConst_pos hpre.hC_ge1 hcr P.hcr_le hcA P.hcA_le).le (Real.sqrt_nonneg _))
    rw [mul_pow, Real.sq_sqrt (mul_nonneg (by positivity) hH_nn)]
    exact hcs.trans (mul_le_mul (han.2.2.1 i) (tilePrestate_row_l4_le hpre i) (Finset.sum_nonneg fun _ _ => by positivity) (by positivity))
  have hdec := stepTileExec_step_decomp st0 initSign hk ω hstop hpre hsm idx ξ u
  have hpref := (runTilePrefix_stepOverride_eq T st0 initSign A_pass hk ω idx ξ u).1
  have hΔeq : (runTilePrefix T st0 initSign A_pass (k + 1) ω').recH i - (runTilePrefix T st0 initSign A_pass k ω').recH i =
      if i ∈ st.curSt.activeSet \ stepZdel T st x ω' then
        (∑ j ∈ Finset.univ.erase i, (‖tilePhysH T st i j + stepFillH T st x ξ ω' i j‖ ^ 4 - ‖tilePhysH T st i j‖ ^ 4)) -
          ∑ j ∈ stepZdel T st x ω', ‖tilePhysH T st i j + stepFillH T st x ξ ω' i j‖ ^ 4 else 0 := by
    rw [hpref, hdec.2.2.2.2.2.1 i, hdec.1]
  rw [hΔeq]
  have hnn2 : 0 ≤ 4 * ∑ j : Torus3D H.L, ‖tilePhysH T st i j‖ ^ 3 * ∑ δ ∈ cascadeDispBall T, ∑ δ' ∈ cascadeDispBall T,
      ‖stepDispC T st x ξ ω' δ δ' - stepIdealC T st x ξ ω' δ δ'‖ * ‖tilePhysH T st i (x + δ)‖ * ‖tilePhysH T st (x + δ') j‖ :=
    mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity))
  by_cases hsurv : i ∈ st.curSt.activeSet \ stepZdel T st x ω'
  · rw [ite_eq_left hsurv, ite_eq_left hsurv, ite_eq_left hsurv, ite_eq_left hsurv]
    have hsum_eq : ∑ j ∈ Finset.univ.erase i, (‖tilePhysH T st i j + stepFillH T st x ξ ω' i j‖ ^ 4 - ‖tilePhysH T st i j‖ ^ 4) =
        (∑ j ∈ Finset.univ.erase i, ‖tilePhysH T st i j + stepFillH T st x ξ ω' i j‖ ^ 4) - ∑ j ∈ Finset.univ.erase i, ‖tilePhysH T st i j‖ ^ 4 :=
      Finset.sum_sub_distrib _ _
    set L_i := 4 * ∑ j ∈ Finset.univ.erase i, ‖tilePhysH T st i j‖ ^ 2 * (star (tilePhysH T st i j) * stepFillH T st x ξ ω' i j).re
    have hsd := TrialConc.fourthSum_step_decomp (fun j => tilePhysH T st i j) (fun j => stepFillH T st x ξ ω' i j) i
    set Q_i := (∑ j ∈ Finset.univ.erase i, ‖tilePhysH T st i j + stepFillH T st x ξ ω' i j‖ ^ 4) - (∑ j ∈ Finset.univ.erase i, ‖tilePhysH T st i j‖ ^ 4) - L_i
    have hsub_eq : (∑ j ∈ Finset.univ.erase i, (‖tilePhysH T st i j + stepFillH T st x ξ ω' i j‖ ^ 4 - ‖tilePhysH T st i j‖ ^ 4)) -
        (∑ j ∈ stepZdel T st x ω', ‖tilePhysH T st i j + stepFillH T st x ξ ω' i j‖ ^ 4) - L0 =
        (L_i - L0) + Q_i - ∑ j ∈ stepZdel T st x ω', ‖tilePhysH T st i j + stepFillH T st x ξ ω' i j‖ ^ 4 := by
      rw [hsum_eq, hsd.1]; ring
    rw [hsub_eq]
    have hLdiff : |L_i - L0| ≤ 4 * ∑ j : Torus3D H.L, ‖tilePhysH T st i j‖ ^ 3 * ∑ δ ∈ cascadeDispBall T, ∑ δ' ∈ cascadeDispBall T,
        ‖stepDispC T st x ξ ω' δ δ' - stepIdealC T st x ξ ω' δ δ'‖ * ‖tilePhysH T st i (x + δ)‖ * ‖tilePhysH T st (x + δ') j‖ := by
      have heq : L_i - L0 = 4 * ∑ j ∈ Finset.univ.erase i, ‖tilePhysH T st i j‖ ^ 2 *
          (star (tilePhysH T st i j) * (stepFillH T st x ξ ω' i j - d0 j)).re := by
        dsimp only [L_i, L0]; rw [← mul_sub, ← Finset.sum_sub_distrib]
        congr 1; exact Finset.sum_congr rfl fun j _ => by rw [mul_sub, Complex.sub_re]; ring
      rw [heq, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
      refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans ?_) (by norm_num)
      refine (Finset.sum_le_sum fun j _ => ?_).trans (Finset.sum_le_univ_sum_of_nonneg fun _ => by positivity)
      rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
      have hre : |(star (tilePhysH T st i j) * (stepFillH T st x ξ ω' i j - d0 j)).re| ≤
          ‖tilePhysH T st i j‖ * ‖stepFillH T st x ξ ω' i j - d0 j‖ :=
        (Complex.abs_re_le_norm _).trans (by rw [norm_mul, norm_star])
      have hfd : ‖stepFillH T st x ξ ω' i j - d0 j‖ ≤ ∑ δ ∈ cascadeDispBall T, ∑ δ' ∈ cascadeDispBall T,
          ‖stepDispC T st x ξ ω' δ δ' - stepIdealC T st x ξ ω' δ δ'‖ * ‖tilePhysH T st i (x + δ)‖ * ‖tilePhysH T st (x + δ') j‖ := by
        have hid : d0 j = -∑ δ ∈ cascadeDispBall T, ∑ δ' ∈ cascadeDispBall T,
            stepIdealC T st x ξ ω' δ δ' * tilePhysH T st i (x + δ) * tilePhysH T st (x + δ') j := by
          dsimp only [d0]; rw [Finset.sum_eq_single (0 : Torus3D H.L)]
          · rw [Finset.sum_eq_single (0 : Torus3D H.L)]
            · simp
            · intro δ' _ hne; simp [stepIdealC, hne]
            · intro h0; exact absurd (zero_mem_cascadeDispBall T) h0
          · intro δ _ hne; exact Finset.sum_eq_zero fun δ' _ => by simp [stepIdealC, hne]
          · intro h0; exact absurd (zero_mem_cascadeDispBall T) h0
        have hdiff : stepFillH T st x ξ ω' i j - d0 j = -∑ δ ∈ cascadeDispBall T, ∑ δ' ∈ cascadeDispBall T,
            (stepDispC T st x ξ ω' δ δ' - stepIdealC T st x ξ ω' δ δ') * tilePhysH T st i (x + δ) * tilePhysH T st (x + δ') j := by
          unfold stepFillH; rw [hid, sub_neg_eq_add, neg_add_eq_sub, ← neg_sub, ← Finset.sum_sub_distrib]; congr 1
          exact Finset.sum_congr rfl fun δ _ => by rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun δ' _ => by ring
        rw [hdiff, norm_neg]
        exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun δ _ => (norm_sum_le _ _).trans (Finset.sum_le_sum fun δ' _ => by rw [norm_mul, norm_mul]))
      calc ‖tilePhysH T st i j‖ ^ 2 * |(star (tilePhysH T st i j) * (stepFillH T st x ξ ω' i j - d0 j)).re|
          ≤ ‖tilePhysH T st i j‖ ^ 3 * ‖stepFillH T st x ξ ω' i j - d0 j‖ := by
            have := mul_le_mul_of_nonneg_left hre (sq_nonneg ‖tilePhysH T st i j‖); linarith
        _ ≤ _ := mul_le_mul_of_nonneg_left hfd (by positivity)
    have hQ : |Q_i| ≤ 8 * ∑ j : Torus3D H.L, ‖tilePhysH T st i j‖ ^ 2 * ‖stepFillH T st x ξ ω' i j‖ ^ 2 +
        3 * ∑ j : Torus3D H.L, ‖stepFillH T st x ξ ω' i j‖ ^ 4 :=
      hsd.2.trans (add_le_add (mul_le_mul_of_nonneg_left (Finset.sum_le_univ_sum_of_nonneg fun _ => by positivity) (by norm_num))
        (mul_le_mul_of_nonneg_left (Finset.sum_le_univ_sum_of_nonneg fun _ => by positivity) (by norm_num)))
    have hV_nn : 0 ≤ ∑ j ∈ stepZdel T st x ω', ‖tilePhysH T st i j + stepFillH T st x ξ ω' i j‖ ^ 4 := Finset.sum_nonneg fun _ _ => by positivity
    have htri : |(L_i - L0) + Q_i - ∑ j ∈ stepZdel T st x ω', ‖tilePhysH T st i j + stepFillH T st x ξ ω' i j‖ ^ 4| ≤
        |L_i - L0| + |Q_i| + ∑ j ∈ stepZdel T st x ω', ‖tilePhysH T st i j + stepFillH T st x ξ ω' i j‖ ^ 4 :=
      (abs_sub ((L_i - L0) + Q_i) _).trans (add_le_add (abs_add_le (L_i - L0) Q_i) (le_of_eq (abs_of_nonneg hV_nn)))
    have hnn1 : 0 ≤ if (stepZdel T st x ω').Nonempty ∧ ResetGeom.torusLinfDist H.L i x ≤ (T.B_cap + 1) * T.R0 then
        4 * slotGammaMaxConst P.C_r P.c_A * C_pre ^ 2 * C_col * Real.sqrt (H0 * T.Hscale) * Real.sqrt T.t else 0 := by
      split_ifs <;> positivity
    linarith
  · rw [ite_eq_right hsurv, ite_eq_right hsurv, ite_eq_right hsurv, ite_eq_right hsurv, zero_sub, abs_neg]
    have hiZ : i ∈ stepZdel T st x ω' := by by_contra h; exact hsurv (Finset.mem_sdiff.mpr ⟨hiA, h⟩)
    have hcond : (stepZdel T st x ω').Nonempty ∧ ResetGeom.torusLinfDist H.L i x ≤ (T.B_cap + 1) * T.R0 :=
      ⟨⟨i, hiZ⟩, by rw [torusLinfDist_symm]; exact hdec.2.2.1 i hiZ⟩
    rw [ite_eq_left hcond]; simp only [mul_zero, add_zero]
    have hx_rem : x ∈ st.remSlots := List.getElem_mem _
    by_cases hx_act : x ∈ st.curSt.activeSet
    · have hx_nt : (st.curSt.site x).kind ≠ .terminal := (Finset.mem_filter.mp hx_act).2
      have hslot := tile_single_slot_gamma_and_c_moments hpre hsm.ht_small hsm.ht_U hsm.ht_aux hsm.ht_sec hsm.hlam_r hx_rem hx_act
      have hγ : ‖slotGamma T st x ξ (omegaNextFlip T ω' x)‖ ≤ slotGammaMaxConst P.C_r P.c_A :=
        (hslot.2.2.2.2.2.2.2.2.2.2.2.1 ξ (omegaNextFlip T ω' x)).trans
          (by simpa using mul_le_mul_of_nonneg_left (lam_le_one H) hgm_nn)
      have hd0_le : ∀ j, ‖d0 j‖ ≤ slotGammaMaxConst P.C_r P.c_A * C_pre ^ 2 * Real.sqrt T.t := fun j => by
        dsimp only [d0]; unfold stepIdealC; simp only [hx_nt, and_self, ↓reduceIte]
        rw [norm_mul, norm_mul, norm_neg, norm_div, Complex.norm_of_nonneg (Real.sqrt_nonneg _)]
        exact (mul_le_mul (mul_le_mul (div_le_div_of_nonneg_right hγ (Real.sqrt_nonneg _)) (han.2.1 i x) (norm_nonneg _) (by positivity))
          (han.2.1 x j) (norm_nonneg _) (by positivity)).trans_eq (by field_simp [(Real.sqrt_pos.mpr ht0).ne'])
      have hL0_le : |L0| ≤ 4 * slotGammaMaxConst P.C_r P.c_A * C_pre ^ 2 * C_col * Real.sqrt (H0 * T.Hscale) * Real.sqrt T.t := by
        dsimp only [L0]; rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
        have h1 : |∑ j ∈ Finset.univ.erase i, ‖tilePhysH T st i j‖ ^ 2 * (star (tilePhysH T st i j) * d0 j).re| ≤
            ∑ j : Torus3D H.L, ‖tilePhysH T st i j‖ ^ 3 * (slotGammaMaxConst P.C_r P.c_A * C_pre ^ 2 * Real.sqrt T.t) :=
          (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun j _ => by
            rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
            have hre : |(star (tilePhysH T st i j) * d0 j).re| ≤ ‖tilePhysH T st i j‖ * ‖d0 j‖ :=
              (Complex.abs_re_le_norm _).trans (by rw [norm_mul, norm_star])
            calc ‖tilePhysH T st i j‖ ^ 2 * |(star (tilePhysH T st i j) * d0 j).re|
                ≤ ‖tilePhysH T st i j‖ ^ 3 * ‖d0 j‖ := by
                  have := mul_le_mul_of_nonneg_left hre (sq_nonneg ‖tilePhysH T st i j‖); linarith
              _ ≤ _ := mul_le_mul_of_nonneg_left (hd0_le j) (by positivity)).trans
            (Finset.sum_le_univ_sum_of_nonneg fun _ => by positivity))
        rw [← Finset.sum_mul] at h1
        calc 4 * |∑ j ∈ Finset.univ.erase i, ‖tilePhysH T st i j‖ ^ 2 * (star (tilePhysH T st i j) * d0 j).re|
            ≤ 4 * ((∑ j : Torus3D H.L, ‖tilePhysH T st i j‖ ^ 3) * (slotGammaMaxConst P.C_r P.c_A * C_pre ^ 2 * Real.sqrt T.t)) :=
              mul_le_mul_of_nonneg_left h1 (by norm_num)
          _ ≤ 4 * ((C_col * Real.sqrt (H0 * T.Hscale)) * (slotGammaMaxConst P.C_r P.c_A * C_pre ^ 2 * Real.sqrt T.t)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hL3_sum (by positivity)) (by norm_num)
          _ = _ := by ring
      linarith
    · have ht : (st.curSt.site x).kind = .terminal := by by_contra h; exact hx_act (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      have hL0_z : L0 = 0 := by simp [L0, d0, stepIdealC, ht]
      rw [hL0_z, abs_zero]; exact add_nonneg (by positivity) hnn2

/-- Factored cascade-error drift sum for `H_i` (term B of `step_H_rem_mean_le`). -/
private lemma step_H_rem_err_sum_le {A_pass C_pre : ℝ} {B_cap : ℕ} {T : TileConfig P H s l}
    (st0 : GlobalStageState H.L) (initSign : Torus3D H.L → Bool)
    {k : ℕ} (hk : k < T.numSlots) (hB : T.B_cap ≤ B_cap)
    {i : Torus3D H.L} (ω : TileOmega P H T)
    (hstop : (runTilePrefix T st0 initSign A_pass k ω).stopped = false)
    (hpre : TilePrestateCond P H T A_pass C_pre (runTilePrefix T st0 initSign A_pass k ω))
    (hsm : TileStepSmallParams P H T C_pre) :
    let st := runTilePrefix T st0 initSign A_pass k ω
    let hlen := (runTilePrefix_remSlots_invariants T st0 initSign A_pass k ω).1 hstop hk.le
    let Srest := stepRestCoords T st0 initSign A_pass k hk ω
    let wt := fun u : (c : {c // c ∈ Srest}) → TileVal H.L T.numSlots T.U_phys (H.m - s) c.1 => ∏ c, (tileP T).margin c.1 (u c)
    let C_col := physColConst C_pre P.c_r P.C_r P.c_A P.C_A
    let C_d := 2 + C_pre + P.C_r
    let C₀ := max ((C_d + 2 * ((C_pre + P.C_r) / P.c_A) * C_d ^ 2) / P.c_A) (slotGammaMaxConst P.C_r P.c_A)
    let C₁c := 4 * (C_pre + 1 + 2 * P.C_r) / P.c_A
    let K := 4 * (C₁c + C₁c ^ 2 + 2 * C₀ + 4 * C₀ ^ 2)
    let M5 : ℝ := (5 * ((B_cap + 1 : ℕ) : ℝ)) ^ 3
    let H0 := C_pre + C_pre ^ 4
    ∑ idx : Fin (T.numSlots - k), (2⁻¹ : ℝ) * ∑ ξ : Bool, ∑ u, wt u *
      (let x := st.remSlots[idx.val]'(by rw [hlen]; exact idx.isLt);
       4 * ∑ j : Torus3D H.L, ‖tilePhysH T st i j‖ ^ 3 * ∑ δ ∈ cascadeDispBall T, ∑ δ' ∈ cascadeDispBall T,
         ‖stepDispC T st x ξ (stepOverride T st0 initSign A_pass k hk ω idx ξ u) δ δ' -
           stepIdealC T st x ξ (stepOverride T st0 initSign A_pass k hk ω idx ξ u) δ δ'‖ *
           ‖tilePhysH T st i (x + δ)‖ * ‖tilePhysH T st (x + δ') j‖) ≤
      4 * K * C_col ^ 3 * Real.sqrt H0 * M5 ^ 8 * T.t ^ Freedman.kPar * T.Hscale := by
  intro st hlen Srest wt C_col C_d C₀ C₁c K M5 H0
  have ht0 := T.t_pos; have ht1 := T.t_le_one; have hcr := P.hcr_pos; have hcA := P.hcA_pos
  have hCr : 0 < P.C_r := lt_of_lt_of_le hcr P.hcr_le; have hC0 : 0 < C_pre := lt_of_lt_of_le zero_lt_one hpre.hC_ge1
  have hH_nn : 0 ≤ T.Hscale := by unfold TileConfig.Hscale; positivity
  have hC0_nn : 0 ≤ C₀ := le_trans (by positivity) (le_max_left _ _)
  have hnd : st.remSlots.Nodup := (runTilePrefix_remSlots_invariants T st0 initSign A_pass k ω).2
  have han := tilePrestate_physH_analytic_bounds hpre
  set m_ball : ℝ := (((2 * ((T.B_cap + 1) * T.R0) + 1) ^ 3 : ℕ) : ℝ)
  have hB_cast : ((T.B_cap + 1 : ℕ) : ℝ) ≤ ((B_cap + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ hB
  have hm_B : m_ball ≤ M5 * T.t ^ (-(3 * Freedman.uPar)) :=
    (m_ball_rpow_le T).trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (by push_cast at hB_cast ⊢; linarith) 3) (Real.rpow_nonneg ht0.le _))
  have hL3_sum : ∑ j : Torus3D H.L, ‖tilePhysH T st i j‖ ^ 3 ≤ C_col * Real.sqrt (H0 * T.Hscale) := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Torus3D H.L)) (fun j => ‖tilePhysH T st i j‖) (fun j => ‖tilePhysH T st i j‖ ^ 2)
    have h1 : ∑ j : Torus3D H.L, ‖tilePhysH T st i j‖ * ‖tilePhysH T st i j‖ ^ 2 = ∑ j : Torus3D H.L, ‖tilePhysH T st i j‖ ^ 3 :=
      Finset.sum_congr rfl fun _ _ => by ring
    have h4 : ∑ j : Torus3D H.L, (‖tilePhysH T st i j‖ ^ 2) ^ 2 = ∑ j : Torus3D H.L, ‖tilePhysH T st i j‖ ^ 4 :=
      Finset.sum_congr rfl fun _ _ => by ring
    rw [h1, h4] at hcs
    refine le_of_sq_le_sq ?_ (mul_nonneg (physColConst_pos hpre.hC_ge1 hcr P.hcr_le hcA P.hcA_le).le (Real.sqrt_nonneg _))
    rw [mul_pow, Real.sq_sqrt (mul_nonneg (by positivity) hH_nn)]
    exact hcs.trans (mul_le_mul (han.2.2.1 i) (tilePrestate_row_l4_le hpre i) (Finset.sum_nonneg fun _ _ => by positivity) (by positivity))
  have hslot : ∀ idx : Fin (T.numSlots - k), let x := st.remSlots[idx.val]'(by rw [hlen]; exact idx.isLt)
      (2⁻¹ : ℝ) * ∑ ξ : Bool, ∑ u, wt u * (4 * ∑ j : Torus3D H.L, ‖tilePhysH T st i j‖ ^ 3 * ∑ δ ∈ cascadeDispBall T, ∑ δ' ∈ cascadeDispBall T,
        ‖stepDispC T st x ξ (stepOverride T st0 initSign A_pass k hk ω idx ξ u) δ δ' -
          stepIdealC T st x ξ (stepOverride T st0 initSign A_pass k hk ω idx ξ u) δ δ'‖ * ‖tilePhysH T st i (x + δ)‖ * ‖tilePhysH T st (x + δ') j‖) ≤
      4 * K * m_ball ^ 6 * T.t ^ (1 - 4 * Freedman.aPar) * ∑ j : Torus3D H.L, ‖tilePhysH T st i j‖ ^ 3 *
        ∑ δ ∈ cascadeDispBall T, ∑ δ' ∈ cascadeDispBall T, ‖tilePhysH T st i (x + δ)‖ * ‖tilePhysH T st (x + δ') j‖ := fun idx => by
    intro x; have hx_rem : x ∈ st.remSlots := List.getElem_mem _
    by_cases hx_act : x ∈ st.curSt.activeSet
    · have hper : ∀ ξ : Bool, ∑ u, wt u * (4 * ∑ j : Torus3D H.L, ‖tilePhysH T st i j‖ ^ 3 * ∑ δ ∈ cascadeDispBall T, ∑ δ' ∈ cascadeDispBall T,
          ‖stepDispC T st x ξ (stepOverride T st0 initSign A_pass k hk ω idx ξ u) δ δ' -
            stepIdealC T st x ξ (stepOverride T st0 initSign A_pass k hk ω idx ξ u) δ δ'‖ * ‖tilePhysH T st i (x + δ)‖ * ‖tilePhysH T st (x + δ') j‖) ≤
        4 * K * m_ball ^ 6 * T.t ^ (1 - 4 * Freedman.aPar) * ∑ j : Torus3D H.L, ‖tilePhysH T st i j‖ ^ 3 *
          ∑ δ ∈ cascadeDispBall T, ∑ δ' ∈ cascadeDispBall T, ‖tilePhysH T st i (x + δ)‖ * ‖tilePhysH T st (x + δ') j‖ := fun ξ => by
        have hcm := tile_cascade_error_moments st0 initSign hk ω hstop hpre hsm.ht_small hsm.ht_U hsm.ht_aux hsm.ht_sec hsm.hlam_r hsm.hneum_casc hsm.hneum_ord hx_rem hx_act idx ξ
        have hreord : ∑ u, wt u * (4 * ∑ j : Torus3D H.L, ‖tilePhysH T st i j‖ ^ 3 * ∑ δ ∈ cascadeDispBall T, ∑ δ' ∈ cascadeDispBall T,
              ‖stepDispC T st x ξ (stepOverride T st0 initSign A_pass k hk ω idx ξ u) δ δ' -
                stepIdealC T st x ξ (stepOverride T st0 initSign A_pass k hk ω idx ξ u) δ δ'‖ * ‖tilePhysH T st i (x + δ)‖ * ‖tilePhysH T st (x + δ') j‖) =
            4 * ∑ j : Torus3D H.L, ‖tilePhysH T st i j‖ ^ 3 * ∑ δ ∈ cascadeDispBall T, ∑ δ' ∈ cascadeDispBall T,
              (∑ u, wt u * ‖stepDispC T st x ξ (stepOverride T st0 initSign A_pass k hk ω idx ξ u) δ δ' -
                stepIdealC T st x ξ (stepOverride T st0 initSign A_pass k hk ω idx ξ u) δ δ'‖) * (‖tilePhysH T st i (x + δ)‖ * ‖tilePhysH T st (x + δ') j‖) := by
          simp_rw [← mul_assoc, Finset.mul_sum]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun δ _ => ?_
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun δ' _ => ?_
          simp_rw [Finset.sum_mul, Finset.mul_sum]; exact Finset.sum_congr rfl fun u _ => by ring
        rw [hreord]
        have hrhs : 4 * K * m_ball ^ 6 * T.t ^ (1 - 4 * Freedman.aPar) * ∑ j : Torus3D H.L, ‖tilePhysH T st i j‖ ^ 3 *
            ∑ δ ∈ cascadeDispBall T, ∑ δ' ∈ cascadeDispBall T, ‖tilePhysH T st i (x + δ)‖ * ‖tilePhysH T st (x + δ') j‖ =
            4 * ∑ j : Torus3D H.L, ‖tilePhysH T st i j‖ ^ 3 * ∑ δ ∈ cascadeDispBall T, ∑ δ' ∈ cascadeDispBall T,
              (K * m_ball ^ 6 * T.t ^ (1 - 4 * Freedman.aPar)) * (‖tilePhysH T st i (x + δ)‖ * ‖tilePhysH T st (x + δ') j‖) := by
          simp_rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
        rw [hrhs]
        exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun δ _ => Finset.sum_le_sum fun δ' _ =>
            mul_le_mul_of_nonneg_right (hcm δ δ' δ δ').1 (mul_nonneg (norm_nonneg _) (norm_nonneg _))) (by positivity)) (by norm_num)
      have hs := Finset.sum_le_sum fun ξ (_ : ξ ∈ Finset.univ) => hper ξ
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_bool, nsmul_eq_mul, Nat.cast_ofNat] at hs
      have := mul_le_mul_of_nonneg_left hs (by norm_num : (0 : ℝ) ≤ 2⁻¹); linarith
    · have ht : (st.curSt.site x).kind = .terminal := by by_contra h; exact hx_act (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      simp_rw [show ∀ ξ u δ δ', stepDispC T st x ξ (stepOverride T st0 initSign A_pass k hk ω idx ξ u) δ δ' - stepIdealC T st x ξ (stepOverride T st0 initSign A_pass k hk ω idx ξ u) δ δ' = 0 from fun _ _ _ _ => by simp [stepDispC, stepIdealC, ht]]
      simp only [norm_zero, zero_mul, Finset.sum_const_zero, mul_zero]
      exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity))
  refine (Finset.sum_le_sum fun idx _ => hslot idx).trans ?_
  rw [sum_remSlots_idx_eq st.remSlots hnd hlen (fun x => 4 * K * m_ball ^ 6 * T.t ^ (1 - 4 * Freedman.aPar) *
    ∑ j : Torus3D H.L, ‖tilePhysH T st i j‖ ^ 3 * ∑ δ ∈ cascadeDispBall T, ∑ δ' ∈ cascadeDispBall T, ‖tilePhysH T st i (x + δ)‖ * ‖tilePhysH T st (x + δ') j‖)]
  refine (Finset.sum_le_univ_sum_of_nonneg fun _ => mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity))).trans ?_
  rw [← Finset.mul_sum, Finset.sum_comm]
  have hpair : ∀ j δ δ', ∑ x : Torus3D H.L, ‖tilePhysH T st i (x + δ)‖ * ‖tilePhysH T st (x + δ') j‖ ≤ C_col ^ 2 := fun j δ δ' => by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Torus3D H.L)) (fun x => ‖tilePhysH T st i (x + δ)‖) (fun x => ‖tilePhysH T st (x + δ') j‖)
    have h1 : ∑ x : Torus3D H.L, ‖tilePhysH T st i (x + δ)‖ ^ 2 ≤ C_col ^ 2 := by rw [sum_torus_add_right δ (fun y => ‖tilePhysH T st i y‖ ^ 2)]; exact han.2.2.1 i
    have h2 : ∑ x : Torus3D H.L, ‖tilePhysH T st (x + δ') j‖ ^ 2 ≤ C_col ^ 2 := by
      rw [sum_torus_add_right δ' (fun y => ‖tilePhysH T st y j‖ ^ 2)]
      have hsym : ∀ y, ‖tilePhysH T st y j‖ ^ 2 = ‖tilePhysH T st j y‖ ^ 2 := fun y => by
        have := congrFun (congrFun han.1 y) j; rw [Matrix.transpose_apply] at this; rw [this]
      simp_rw [hsym]; exact han.2.2.1 j
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [sq (C_col ^ 2)]; exact hcs.trans (mul_le_mul h1 h2 (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity))
  have hCcol_nn : 0 ≤ C_col := (physColConst_pos hpre.hC_ge1 hcr P.hcr_le hcA P.hcA_le).le
  have hcb : ((cascadeDispBall T).card : ℝ) ≤ m_ball := by dsimp only [m_ball]; exact_mod_cast card_cascadeDispBall_le T
  have hinner : ∑ j : Torus3D H.L, ∑ x : Torus3D H.L, ‖tilePhysH T st i j‖ ^ 3 *
        ∑ δ ∈ cascadeDispBall T, ∑ δ' ∈ cascadeDispBall T, ‖tilePhysH T st i (x + δ)‖ * ‖tilePhysH T st (x + δ') j‖ ≤
      C_col ^ 3 * Real.sqrt (H0 * T.Hscale) * m_ball ^ 2 := by
    have hswap_gen : ∀ (c : ℝ) (F : Torus3D H.L → Torus3D H.L → Torus3D H.L → ℝ),
        ∑ x : Torus3D H.L, c * ∑ δ ∈ cascadeDispBall T, ∑ δ' ∈ cascadeDispBall T, F x δ δ' =
        c * ∑ δ ∈ cascadeDispBall T, ∑ δ' ∈ cascadeDispBall T, ∑ x : Torus3D H.L, F x δ δ' := fun c F => by
      rw [← Finset.mul_sum]; congr 1; rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    have hswap : ∀ j : Torus3D H.L, ∑ x : Torus3D H.L, ‖tilePhysH T st i j‖ ^ 3 *
          ∑ δ ∈ cascadeDispBall T, ∑ δ' ∈ cascadeDispBall T, ‖tilePhysH T st i (x + δ)‖ * ‖tilePhysH T st (x + δ') j‖ =
        ‖tilePhysH T st i j‖ ^ 3 * ∑ δ ∈ cascadeDispBall T, ∑ δ' ∈ cascadeDispBall T,
          ∑ x : Torus3D H.L, ‖tilePhysH T st i (x + δ)‖ * ‖tilePhysH T st (x + δ') j‖ := fun j =>
      hswap_gen (‖tilePhysH T st i j‖ ^ 3) (fun x δ δ' => ‖tilePhysH T st i (x + δ)‖ * ‖tilePhysH T st (x + δ') j‖)
    have hdd : ∀ j : Torus3D H.L, ∑ δ ∈ cascadeDispBall T, ∑ δ' ∈ cascadeDispBall T,
          ∑ x : Torus3D H.L, ‖tilePhysH T st i (x + δ)‖ * ‖tilePhysH T st (x + δ') j‖ ≤ m_ball ^ 2 * C_col ^ 2 := fun j => by
      calc _ ≤ ∑ _δ ∈ cascadeDispBall T, ∑ _δ' ∈ cascadeDispBall T, C_col ^ 2 :=
              Finset.sum_le_sum fun δ _ => Finset.sum_le_sum fun δ' _ => hpair j δ δ'
        _ = ((cascadeDispBall T).card : ℝ) * (((cascadeDispBall T).card : ℝ) * C_col ^ 2) := by simp [Finset.sum_const, nsmul_eq_mul]
        _ ≤ m_ball * (m_ball * C_col ^ 2) := mul_le_mul hcb (mul_le_mul hcb le_rfl (sq_nonneg _) (by positivity)) (by positivity) (by positivity)
        _ = _ := by ring
    calc _ = ∑ j : Torus3D H.L, ‖tilePhysH T st i j‖ ^ 3 * ∑ δ ∈ cascadeDispBall T, ∑ δ' ∈ cascadeDispBall T,
            ∑ x : Torus3D H.L, ‖tilePhysH T st i (x + δ)‖ * ‖tilePhysH T st (x + δ') j‖ := Finset.sum_congr rfl fun j _ => hswap j
      _ ≤ ∑ j : Torus3D H.L, ‖tilePhysH T st i j‖ ^ 3 * (m_ball ^ 2 * C_col ^ 2) := Finset.sum_le_sum fun j _ =>
          mul_le_mul_of_nonneg_left (hdd j) (by positivity)
      _ = (∑ j : Torus3D H.L, ‖tilePhysH T st i j‖ ^ 3) * (m_ball ^ 2 * C_col ^ 2) := (Finset.sum_mul _ _ _).symm
      _ ≤ (C_col * Real.sqrt (H0 * T.Hscale)) * (m_ball ^ 2 * C_col ^ 2) := mul_le_mul_of_nonneg_right hL3_sum (by positivity)
      _ = _ := by ring
  have hm8 : m_ball ^ 8 ≤ M5 ^ 8 * T.t ^ (-(24 * Freedman.uPar)) := by
    have h := pow_le_pow_left₀ (by positivity) hm_B 8
    rw [mul_pow, ← Real.rpow_natCast (T.t ^ (-(3 * Freedman.uPar))) 8, ← Real.rpow_mul ht0.le] at h; convert h using 3; push_cast; ring
  have hpowB : T.t ^ (-(24 * Freedman.uPar)) * T.t ^ (1 - 4 * Freedman.aPar) * Real.sqrt T.Hscale ≤ T.t ^ Freedman.kPar * T.Hscale := by
    unfold TileConfig.Hscale; rw [Real.sqrt_eq_rpow, ← Real.rpow_mul ht0.le, ← Real.rpow_add ht0, ← Real.rpow_add ht0, ← Real.rpow_add ht0]
    exact Real.rpow_le_rpow_of_exponent_ge ht0 ht1 (by unfold Freedman.uPar Freedman.aPar Freedman.kPar Freedman.aStarPar Freedman.sPar Freedman.deltaPar; norm_num)
  calc _ ≤ (4 * K * m_ball ^ 6 * T.t ^ (1 - 4 * Freedman.aPar)) * (C_col ^ 3 * Real.sqrt (H0 * T.Hscale) * m_ball ^ 2) :=
        mul_le_mul_of_nonneg_left hinner (by positivity)
    _ = 4 * K * C_col ^ 3 * Real.sqrt H0 * m_ball ^ 8 * (T.t ^ (1 - 4 * Freedman.aPar) * Real.sqrt T.Hscale) := by rw [Real.sqrt_mul (by positivity)]; ring
    _ ≤ 4 * K * C_col ^ 3 * Real.sqrt H0 * (M5 ^ 8 * T.t ^ (-(24 * Freedman.uPar))) * (T.t ^ (1 - 4 * Freedman.aPar) * Real.sqrt T.Hscale) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm8 (by positivity)) (by positivity)
    _ = 4 * K * C_col ^ 3 * Real.sqrt H0 * M5 ^ 8 * (T.t ^ (-(24 * Freedman.uPar)) * T.t ^ (1 - 4 * Freedman.aPar) * Real.sqrt T.Hscale) := by ring
    _ ≤ 4 * K * C_col ^ 3 * Real.sqrt H0 * M5 ^ 8 * (T.t ^ Freedman.kPar * T.Hscale) := mul_le_mul_of_nonneg_left hpowB (by positivity)
    _ = _ := by ring

/-- Conditional drift sum bound for `H_i`. -/
private lemma step_H_mean_sum_le {A_pass C_pre : ℝ} {B_cap : ℕ} {T : TileConfig P H s l}
    (st0 : GlobalStageState H.L) (initSign : Torus3D H.L → Bool)
    {k : ℕ} (hk : k < T.numSlots) (hB : T.B_cap ≤ B_cap)
    {i : Torus3D H.L} (hi : i ∈ T.Q_test) (ω : TileOmega P H T)
    (hstop : (runTilePrefix T st0 initSign A_pass k ω).stopped = false)
    (hpre : TilePrestateCond P H T A_pass C_pre (runTilePrefix T st0 initSign A_pass k ω))
    (hsm : TileStepSmallParams P H T C_pre)
    (hM_dev : rowMassDevConst C_pre P.c_r P.C_r P.c_A P.C_A * T.t ^ Freedman.aStarPar ≤ 1 / 2) :
    let Δ := fun ω' => (runTilePrefix T st0 initSign A_pass (k + 1) ω').recH i - (runTilePrefix T st0 initSign A_pass k ω').recH i
    ‖∑ idx : Fin (T.numSlots - k), (2⁻¹ : ℝ) • ∑ ξ : Bool,
      ∑ u : (c : {c // c ∈ stepRestCoords T st0 initSign A_pass k hk ω}) → TileVal H.L T.numSlots T.U_phys (H.m - s) c.1,
        (∏ c, (tileP T).margin c.1 (u c)) • Δ (stepOverride T st0 initSign A_pass k hk ω idx ξ u)‖ ≤
      constMeanH B_cap C_pre P.c_r P.C_r P.c_A P.C_A * T.t ^ Freedman.kPar * T.Hscale := by
  intro Δ
  have ht0 := T.t_pos; have ht1 := T.t_le_one; have hcr := P.hcr_pos; have hcA := P.hcA_pos
  have hCr : 0 < P.C_r := lt_of_lt_of_le hcr P.hcr_le; have hC0 : 0 < C_pre := lt_of_lt_of_le zero_lt_one hpre.hC_ge1
  have hH_nn : 0 ≤ T.Hscale := by unfold TileConfig.Hscale; positivity
  set st := runTilePrefix T st0 initSign A_pass k ω
  have hinv := runTilePrefix_remSlots_invariants T st0 initSign A_pass k ω
  have hlen : st.remSlots.length = T.numSlots - k := hinv.1 hstop hk.le
  have hnd : st.remSlots.Nodup := hinv.2
  set Srest := stepRestCoords T st0 initSign A_pass k hk ω
  set wt := fun u : (c : {c // c ∈ Srest}) → TileVal H.L T.numSlots T.U_phys (H.m - s) c.1 => ∏ c, (tileP T).margin c.1 (u c)
  have hwt_nn : ∀ u, 0 ≤ wt u := fun u => Finset.prod_nonneg fun c _ => (tileP T).margin_nonneg c.1 (u c)
  by_cases hiA : i ∈ st.curSt.activeSet
  · have hL0_bd := step_H_L0_mean_le st0 initSign hk hi ω hstop hpre hsm hiA
    have hqv := step_H_quad_and_vanish_sum_le st0 initSign hk hB ω hstop hpre hsm hM_dev hiA
    have hB_err := step_H_rem_err_sum_le (i := i) st0 initSign hk hB ω hstop hpre hsm
    set C_col := physColConst C_pre P.c_r P.C_r P.c_A P.C_A
    set M5 : ℝ := (5 * ((B_cap + 1 : ℕ) : ℝ)) ^ 3
    set H0 := C_pre + C_pre ^ 4
    set m_ball : ℝ := (((2 * ((T.B_cap + 1) * T.R0) + 1) ^ 3 : ℕ) : ℝ)
    have hB_cast : ((T.B_cap + 1 : ℕ) : ℝ) ≤ ((B_cap + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ hB
    have hm_B : m_ball ≤ M5 * T.t ^ (-(3 * Freedman.uPar)) :=
      (m_ball_rpow_le T).trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (by push_cast at hB_cast ⊢; linarith) 3) (Real.rpow_nonneg ht0.le _))
    have hgm_nn : 0 ≤ slotGammaMaxConst P.C_r P.c_A := le_trans (by norm_num) (le_max_left _ _)
    have hCcol_nn : 0 ≤ C_col := (physColConst_pos hpre.hC_ge1 hcr P.hcr_le hcA P.hcA_le).le
    let L0 : Fin (T.numSlots - k) → Bool → ((c : {c // c ∈ Srest}) → TileVal H.L T.numSlots T.U_phys (H.m - s) c.1) → ℝ :=
      fun idx ξ u =>
        let x := st.remSlots[idx.val]'(by rw [hlen]; exact idx.isLt);
        4 * ∑ j ∈ Finset.univ.erase i, ‖tilePhysH T st i j‖ ^ 2 *
          (star (tilePhysH T st i j) * ((-(stepIdealC T st x ξ (stepOverride T st0 initSign A_pass k hk ω idx ξ u) 0 0)) * tilePhysH T st i x * tilePhysH T st x j)).re
    rw [Real.norm_eq_abs]; simp only [smul_eq_mul]
    have hsplit_gen : ∀ F G : Fin (T.numSlots - k) → Bool → ((c : {c // c ∈ Srest}) → TileVal H.L T.numSlots T.U_phys (H.m - s) c.1) → ℝ,
        (∑ idx : Fin (T.numSlots - k), (2⁻¹ : ℝ) * ∑ ξ : Bool, ∑ u, wt u * F idx ξ u) =
        (∑ idx : Fin (T.numSlots - k), (2⁻¹ : ℝ) * ∑ ξ : Bool, ∑ u, wt u * G idx ξ u) +
        (∑ idx : Fin (T.numSlots - k), (2⁻¹ : ℝ) * ∑ ξ : Bool, ∑ u, wt u * (F idx ξ u - G idx ξ u)) := fun F G => by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun idx _ => ?_
      rw [← mul_add, ← Finset.sum_add_distrib]
      refine congrArg ((2⁻¹ : ℝ) * ·) (Finset.sum_congr rfl fun ξ _ => ?_)
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun u _ => by ring
    have hsplit := hsplit_gen (fun idx ξ u => Δ (stepOverride T st0 initSign A_pass k hk ω idx ξ u)) L0
    have hA_del : ∑ idx : Fin (T.numSlots - k), (2⁻¹ : ℝ) * ∑ ξ : Bool, ∑ u, wt u *
          (let x := st.remSlots[idx.val]'(by rw [hlen]; exact idx.isLt); let ω' := stepOverride T st0 initSign A_pass k hk ω idx ξ u
           if (stepZdel T st x ω').Nonempty ∧ ResetGeom.torusLinfDist H.L i x ≤ (T.B_cap + 1) * T.R0 then
             4 * slotGammaMaxConst P.C_r P.c_A * C_pre ^ 2 * C_col * Real.sqrt (H0 * T.Hscale) * Real.sqrt T.t else 0) ≤
        8 * slotGammaMaxConst P.C_r P.c_A * C_pre ^ 2 * C_col * Real.sqrt H0 * M5 * T.t ^ Freedman.kPar * T.Hscale := by
      set cA := 4 * slotGammaMaxConst P.C_r P.c_A * C_pre ^ 2 * C_col * Real.sqrt (H0 * T.Hscale) * Real.sqrt T.t
      have hslot : ∀ idx : Fin (T.numSlots - k), let x := st.remSlots[idx.val]'(by rw [hlen]; exact idx.isLt)
          (2⁻¹ : ℝ) * ∑ ξ : Bool, ∑ u, wt u *
            (if (stepZdel T st x (stepOverride T st0 initSign A_pass k hk ω idx ξ u)).Nonempty ∧ ResetGeom.torusLinfDist H.L i x ≤ (T.B_cap + 1) * T.R0 then cA else 0) ≤
          if ResetGeom.torusLinfDist H.L i x ≤ (T.B_cap + 1) * T.R0 then (2 * T.t ^ (1 - 2 * Freedman.aPar)) * cA else 0 := fun idx => by
        intro x; have hx_rem : x ∈ st.remSlots := List.getElem_mem _
        by_cases hdist : ResetGeom.torusLinfDist H.L i x ≤ (T.B_cap + 1) * T.R0
        · rw [ite_eq_left hdist]
          have hper : ∀ ξ : Bool, ∑ u, wt u * (if (stepZdel T st x (stepOverride T st0 initSign A_pass k hk ω idx ξ u)).Nonempty ∧ ResetGeom.torusLinfDist H.L i x ≤ (T.B_cap + 1) * T.R0 then cA else 0) ≤
              (2 * T.t ^ (1 - 2 * Freedman.aPar)) * cA := fun ξ => by
            by_cases hx_act : x ∈ st.curSt.activeSet
            · have heq : ∑ u, wt u * (if (stepZdel T st x (stepOverride T st0 initSign A_pass k hk ω idx ξ u)).Nonempty ∧ ResetGeom.torusLinfDist H.L i x ≤ (T.B_cap + 1) * T.R0 then cA else 0) =
                  (∑ u ∈ Finset.univ.filter (fun u => (stepZdel T st x (stepOverride T st0 initSign A_pass k hk ω idx ξ u)).Nonempty), wt u) * cA := by
                rw [Finset.sum_mul, Finset.sum_filter]; exact Finset.sum_congr rfl fun u _ => by simp [hdist]
              rw [heq]; exact mul_le_mul_of_nonneg_right (prob_stepZdel_nonempty_le T st0 initSign A_pass hk ω hstop hx_rem hx_act idx ξ) (by positivity)
            · have ht : (st.curSt.site x).kind = .terminal := by by_contra h; exact hx_act (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
              simp [stepZdel, ht]; positivity
          have hs := Finset.sum_le_sum fun ξ (_ : ξ ∈ Finset.univ) => hper ξ
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_bool, nsmul_eq_mul, Nat.cast_ofNat] at hs
          have := mul_le_mul_of_nonneg_left hs (by norm_num : (0 : ℝ) ≤ 2⁻¹); linarith
        · rw [ite_eq_right hdist]; simp [hdist]
      refine (Finset.sum_le_sum fun idx _ => hslot idx).trans ?_
      rw [sum_remSlots_idx_eq st.remSlots hnd hlen (fun x => if ResetGeom.torusLinfDist H.L i x ≤ (T.B_cap + 1) * T.R0 then (2 * T.t ^ (1 - 2 * Freedman.aPar)) * cA else 0)]
      refine (Finset.sum_le_univ_sum_of_nonneg fun _ => by split_ifs <;> positivity).trans ?_
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      have hcard : ((Finset.univ.filter fun x : Torus3D H.L => ResetGeom.torusLinfDist H.L i x ≤ (T.B_cap + 1) * T.R0).card : ℝ) ≤ m_ball := by
        dsimp only [m_ball]; exact_mod_cast card_torusLinfBall_le H.L i ((T.B_cap + 1) * T.R0)
      have hpowA : T.t ^ (-(3 * Freedman.uPar)) * T.t ^ (1 - 2 * Freedman.aPar) * Real.sqrt T.Hscale * Real.sqrt T.t ≤ T.t ^ Freedman.kPar * T.Hscale := by
        unfold TileConfig.Hscale; simp_rw [Real.sqrt_eq_rpow]
        rw [← Real.rpow_mul ht0.le, ← Real.rpow_add ht0, ← Real.rpow_add ht0, ← Real.rpow_add ht0, ← Real.rpow_add ht0]
        exact Real.rpow_le_rpow_of_exponent_ge ht0 ht1 (by unfold Freedman.uPar Freedman.aPar Freedman.kPar Freedman.aStarPar Freedman.sPar Freedman.deltaPar; norm_num)
      calc _ ≤ (M5 * T.t ^ (-(3 * Freedman.uPar))) * ((2 * T.t ^ (1 - 2 * Freedman.aPar)) * cA) := mul_le_mul_of_nonneg_right (hcard.trans hm_B) (by positivity)
        _ = 8 * slotGammaMaxConst P.C_r P.c_A * C_pre ^ 2 * C_col * Real.sqrt H0 * M5 *
            (T.t ^ (-(3 * Freedman.uPar)) * T.t ^ (1 - 2 * Freedman.aPar) * Real.sqrt T.Hscale * Real.sqrt T.t) := by dsimp only [cA]; rw [Real.sqrt_mul (by positivity)]; ring
        _ ≤ 8 * slotGammaMaxConst P.C_r P.c_A * C_pre ^ 2 * C_col * Real.sqrt H0 * M5 * (T.t ^ Freedman.kPar * T.Hscale) :=
            mul_le_mul_of_nonneg_left hpowA (by positivity)
        _ = _ := by ring
    have htri_gen : ∀ F : Fin (T.numSlots - k) → Bool → ((c : {c // c ∈ Srest}) → TileVal H.L T.numSlots T.U_phys (H.m - s) c.1) → ℝ,
        |∑ idx : Fin (T.numSlots - k), (2⁻¹ : ℝ) * ∑ ξ : Bool, ∑ u, wt u * F idx ξ u| ≤
        ∑ idx : Fin (T.numSlots - k), (2⁻¹ : ℝ) * ∑ ξ : Bool, ∑ u, wt u * |F idx ξ u| := fun F =>
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun idx _ => by
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2⁻¹)]
        exact mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun ξ _ =>
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun u _ => by rw [abs_mul, abs_of_nonneg (hwt_nn u)]))) (by norm_num))
    have hrem_abs := htri_gen (fun idx ξ u => Δ (stepOverride T st0 initSign A_pass k hk ω idx ξ u) - L0 idx ξ u)
    have hsum_all := hrem_abs.trans (Finset.sum_le_sum fun idx _ => mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun ξ _ => Finset.sum_le_sum fun u _ =>
        mul_le_mul_of_nonneg_left (step_H_rem_pt_le st0 initSign hk ω hstop hpre hsm hiA idx ξ u) (hwt_nn u)) (by norm_num))
    simp_rw [mul_add, Finset.sum_add_distrib, mul_add, Finset.sum_add_distrib] at hsum_all
    have hfacC : ∀ f : Fin (T.numSlots - k) → Bool → ((c : {c // c ∈ Srest}) → TileVal H.L T.numSlots T.U_phys (H.m - s) c.1) → ℝ,
        ∀ c : ℝ, ∑ idx, (2⁻¹ : ℝ) * ∑ ξ, ∑ u, wt u * (c * f idx ξ u) = c * ∑ idx, (2⁻¹ : ℝ) * ∑ ξ, ∑ u, wt u * f idx ξ u := fun f c => by
      simp_rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    rw [hfacC _ 8, hfacC _ 3] at hsum_all
    rw [hsplit]
    have htri := (abs_add_le _ _).trans (add_le_add hL0_bd hsum_all)
    unfold constMeanH; dsimp only; linarith [hqv.1, hqv.2.1, hqv.2.2, hA_del, hB_err]
  · have h0 : ∀ idx ξ u, Δ (stepOverride T st0 initSign A_pass k hk ω idx ξ u) = 0 := fun idx ξ u => by
      have hdec := stepTileExec_step_decomp st0 initSign hk ω hstop hpre hsm idx ξ u
      have hpref := (runTilePrefix_stepOverride_eq T st0 initSign A_pass hk ω idx ξ u).1
      dsimp only [Δ]; rw [hpref, hdec.2.2.2.2.2.1 i, hdec.1]
      have hna : ¬(i ∈ st.curSt.activeSet \ stepZdel T st (st.remSlots[idx.val]'(by rw [hlen]; exact idx.isLt)) (stepOverride T st0 initSign A_pass k hk ω idx ξ u)) := fun h =>
        hiA (Finset.mem_sdiff.mp h).1
      rw [ite_eq_right hna]
    simp_rw [h0, smul_zero, Finset.sum_const_zero, smul_zero, Finset.sum_const_zero, norm_zero]
    exact mul_nonneg (mul_nonneg (constH_pos B_cap hpre.hC_ge1 hcr P.hcr_le hcA P.hcA_le).2.2.1.le (Real.rpow_nonneg ht0.le _)) hH_nn

/-- Conditional variance sum bound for `H_i`: reduces directly to `step_H_quad_and_vanish_sum_le`! -/
private lemma step_H_var_sum_le {A_pass C_pre : ℝ} {B_cap : ℕ} {T : TileConfig P H s l}
    (st0 : GlobalStageState H.L) (initSign : Torus3D H.L → Bool)
    {k : ℕ} (hk : k < T.numSlots) (hB : T.B_cap ≤ B_cap)
    (i : Torus3D H.L) (ω : TileOmega P H T)
    (hstop : (runTilePrefix T st0 initSign A_pass k ω).stopped = false)
    (hpre : TilePrestateCond P H T A_pass C_pre (runTilePrefix T st0 initSign A_pass k ω))
    (hsm : TileStepSmallParams P H T C_pre)
    (hM_dev : rowMassDevConst C_pre P.c_r P.C_r P.c_A P.C_A * T.t ^ Freedman.aStarPar ≤ 1 / 2) :
    let Δ := fun ω' => (runTilePrefix T st0 initSign A_pass (k + 1) ω').recH i - (runTilePrefix T st0 initSign A_pass k ω').recH i
    ‖∑ idx : Fin (T.numSlots - k), (2⁻¹ : ℝ) • ∑ ξ : Bool,
      ∑ u : (c : {c // c ∈ stepRestCoords T st0 initSign A_pass k hk ω}) → TileVal H.L T.numSlots T.U_phys (H.m - s) c.1,
        (∏ c, (tileP T).margin c.1 (u c)) • (Δ (stepOverride T st0 initSign A_pass k hk ω idx ξ u)) ^ 2‖ ≤
      constVarH B_cap C_pre P.c_r P.C_r P.c_A P.C_A * T.t ^ Freedman.kPar * T.Hscale ^ 2 := by
  intro Δ
  have ht0 := T.t_pos; have ht1 := T.t_le_one; have hcr := P.hcr_pos; have hcA := P.hcA_pos
  have hCr : 0 < P.C_r := lt_of_lt_of_le hcr P.hcr_le; have hC0 : 0 < C_pre := lt_of_lt_of_le zero_lt_one hpre.hC_ge1
  have hH_nn : 0 ≤ T.Hscale := by unfold TileConfig.Hscale; positivity
  set st := runTilePrefix T st0 initSign A_pass k ω
  have hlen := (runTilePrefix_remSlots_invariants T st0 initSign A_pass k ω).1 hstop hk.le
  set Srest := stepRestCoords T st0 initSign A_pass k hk ω
  set wt := fun u : (c : {c // c ∈ Srest}) → TileVal H.L T.numSlots T.U_phys (H.m - s) c.1 => ∏ c, (tileP T).margin c.1 (u c)
  have hwt_nn : ∀ u, 0 ≤ wt u := fun u => Finset.prod_nonneg fun c _ => (tileP T).margin_nonneg c.1 (u c)
  rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => smul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun u _ => smul_nonneg (hwt_nn u) (sq_nonneg _)))]
  simp only [smul_eq_mul]
  by_cases hiA : i ∈ st.curSt.activeSet
  · have hqv := step_H_quad_and_vanish_sum_le st0 initSign hk hB ω hstop hpre hsm hM_dev hiA
    set J := constJumpH B_cap C_pre P.C_r P.c_A
    have hJ_pos : 0 < J := (constH_pos B_cap hpre.hC_ge1 hcr P.hcr_le hcA P.hcA_le).1
    have hpt : ∀ idx ξ u, let x := st.remSlots[idx.val]'(by rw [hlen]; exact idx.isLt); let ω' := stepOverride T st0 initSign A_pass k hk ω idx ξ u
        (Δ ω') ^ 2 ≤
          ((48 * C_pre + 24 * J) * T.Hscale) * (if i ∈ st.curSt.activeSet \ stepZdel T st x ω' then ∑ j : Torus3D H.L, ‖tilePhysH T st i j‖ ^ 2 * ‖stepFillH T st x ξ ω' i j‖ ^ 2 else 0) +
          (9 * J * T.Hscale) * (if i ∈ st.curSt.activeSet \ stepZdel T st x ω' then ∑ j : Torus3D H.L, ‖stepFillH T st x ξ ω' i j‖ ^ 4 else 0) +
          (3 * J * T.Hscale) * (if i ∈ st.curSt.activeSet \ stepZdel T st x ω' then ∑ j ∈ stepZdel T st x ω', ‖tilePhysH T st i j + stepFillH T st x ξ ω' i j‖ ^ 4 else 0) := fun idx ξ u => by
      intro x ω'; have hx_rem : x ∈ st.remSlots := List.getElem_mem _
      have hdec := stepTileExec_step_decomp st0 initSign hk ω hstop hpre hsm idx ξ u
      have hpref := (runTilePrefix_stepOverride_eq T st0 initSign A_pass hk ω idx ξ u).1
      have hΔeq : Δ ω' = if i ∈ st.curSt.activeSet \ stepZdel T st x ω' then
          (∑ j ∈ Finset.univ.erase i, (‖tilePhysH T st i j + stepFillH T st x ξ ω' i j‖ ^ 4 - ‖tilePhysH T st i j‖ ^ 4)) -
            ∑ j ∈ stepZdel T st x ω', ‖tilePhysH T st i j + stepFillH T st x ξ ω' i j‖ ^ 4 else 0 := by
        have h1 := hdec.2.2.2.2.2.1 i; rw [hdec.1] at h1; dsimp only [Δ, ω']; rwa [hpref]
      rw [hΔeq]; by_cases hsurv : i ∈ st.curSt.activeSet \ stepZdel T st x ω'
      · rw [ite_eq_left hsurv, ite_eq_left hsurv, ite_eq_left hsurv, ite_eq_left hsurv]
        by_cases hx_act : x ∈ st.curSt.activeSet
        · have hguard := runTilePrefix_coupled_guard_sep T st0 initSign A_pass k ω x hx_rem
          have hsd := TrialConc.fourthSum_step_decomp (fun j => tilePhysH T st i j) (fun j => stepFillH T st x ξ ω' i j) i
          have hlj := TrialConc.fourthSum_linear_and_jump_bounds (fun j => tilePhysH T st i j) (fun j => stepFillH T st x ξ ω' i j) i
          have hd4 := stepFillH_row_l4_le hpre hsm hB hx_rem hx_act hguard ξ ω' hsurv
          have hHi : ∑ j ∈ Finset.univ.erase i, ‖tilePhysH T st i j‖ ^ 4 ≤ C_pre * T.Hscale := by rw [← rowFourthSumH_eq_erase]; exact hpre.hH_cap i hiA
          have hsum_eq : ∑ j ∈ Finset.univ.erase i, (‖tilePhysH T st i j + stepFillH T st x ξ ω' i j‖ ^ 4 - ‖tilePhysH T st i j‖ ^ 4) =
              (∑ j ∈ Finset.univ.erase i, ‖tilePhysH T st i j + stepFillH T st x ξ ω' i j‖ ^ 4) -
                (∑ j ∈ Finset.univ.erase i, ‖tilePhysH T st i j‖ ^ 4) := Finset.sum_sub_distrib _ _
          rw [hsum_eq, hsd.1]
          set L_i := 4 * ∑ j ∈ Finset.univ.erase i, ‖tilePhysH T st i j‖ ^ 2 * (star (tilePhysH T st i j) * stepFillH T st x ξ ω' i j).re
          set Q_i := (∑ j ∈ Finset.univ.erase i, ‖tilePhysH T st i j + stepFillH T st x ξ ω' i j‖ ^ 4) - (∑ j ∈ Finset.univ.erase i, ‖tilePhysH T st i j‖ ^ 4) - L_i
          set V_i := ∑ j ∈ stepZdel T st x ω', ‖tilePhysH T st i j + stepFillH T st x ξ ω' i j‖ ^ 4
          have h3sq : (L_i + Q_i - V_i) ^ 2 ≤ 3 * L_i ^ 2 + 3 * Q_i ^ 2 + 3 * V_i ^ 2 := by
            nlinarith [sq_nonneg (L_i - Q_i), sq_nonneg (L_i + V_i), sq_nonneg (Q_i + V_i)]
          have hL2 : L_i ^ 2 ≤ 16 * C_pre * T.Hscale * ∑ j : Torus3D H.L, ‖tilePhysH T st i j‖ ^ 2 * ‖stepFillH T st x ξ ω' i j‖ ^ 2 :=
            hlj.2.1.trans ((mul_le_mul (mul_le_mul_of_nonneg_left hHi (by norm_num)) (Finset.sum_le_univ_sum_of_nonneg fun _ => by positivity)
              (Finset.sum_nonneg fun _ _ => by positivity) (mul_nonneg (by positivity) (mul_nonneg hC0.le hH_nn))).trans_eq (by ring))
          set G := stepGainConst B_cap C_pre P.C_r P.c_A; set H0 := C_pre + C_pre ^ 4
          have hd4_le1 : ∑ j : Torus3D H.L, ‖stepFillH T st x ξ ω' i j‖ ^ 4 ≤ G ^ 4 * H0 * T.Hscale :=
            hd4.trans (by
              have h1 := Real.rpow_le_one ht0.le ht1 (by unfold Freedman.betaPar Freedman.uPar; norm_num : (0 : ℝ) ≤ 4 * Freedman.betaPar * Freedman.uPar)
              exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (by positivity)) hH_nn).trans_eq (by ring))
          have hhd_le1 : ∑ j ∈ Finset.univ.erase i, ‖tilePhysH T st i j‖ ^ 2 * ‖stepFillH T st x ξ ω' i j‖ ^ 2 ≤ Real.sqrt C_pre * G ^ 2 * Real.sqrt H0 * T.Hscale := by
            have h1 := Real.sqrt_le_sqrt hHi; rw [Real.sqrt_mul hC0.le] at h1
            have h2 := Real.sqrt_le_sqrt ((Finset.sum_le_univ_sum_of_nonneg (s := Finset.univ.erase i) fun _ => by positivity).trans hd4_le1)
            rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
              show Real.sqrt (G ^ 4) = G ^ 2 by rw [show G ^ 4 = (G ^ 2) ^ 2 by ring, Real.sqrt_sq (sq_nonneg _)]] at h2
            calc _ ≤ (Real.sqrt C_pre * Real.sqrt T.Hscale) * (G ^ 2 * Real.sqrt H0 * Real.sqrt T.Hscale) := hlj.2.2.2.trans (mul_le_mul h1 h2 (Real.sqrt_nonneg _) (by positivity))
              _ = Real.sqrt C_pre * G ^ 2 * Real.sqrt H0 * (Real.sqrt T.Hscale * Real.sqrt T.Hscale) := by ring
              _ = _ := by rw [Real.mul_self_sqrt hH_nn]
          have hQ_pt : |Q_i| ≤ J * T.Hscale := by
            have h1 := hsd.2.trans (add_le_add (mul_le_mul_of_nonneg_left hhd_le1 (by norm_num))
              (mul_le_mul_of_nonneg_left ((Finset.sum_le_univ_sum_of_nonneg fun _ => by positivity).trans hd4_le1) (by norm_num)))
            have hG_pos := stepGainConst_pos B_cap hpre.hC_ge1 hCr hcA
            have hle : 8 * Real.sqrt C_pre * G ^ 2 * Real.sqrt H0 + 3 * G ^ 4 * H0 ≤ J := by
              unfold J constJumpH; dsimp only; linarith [show 0 ≤ 4 * C_pre ^ ((3 : ℝ) / 4) * G * H0 ^ ((1 : ℝ) / 4) by positivity, show 0 ≤ 8 * G ^ 4 * H0 by positivity, show 0 ≤ 8 * (5 * ((B_cap + 1 : ℕ) : ℝ)) ^ 3 * C_pre ^ 4 by positivity]
            exact h1.trans (mul_le_mul_of_nonneg_right hle hH_nn |>.trans_eq' (by ring))
          have hV_pt : V_i ≤ J * T.Hscale := by
            have han := tilePrestate_physH_analytic_bounds hpre
            have hsub : stepZdel T st x ω' ⊆ Finset.univ.filter (fun z => ResetGeom.torusLinfDist H.L x z ≤ (T.B_cap + 1) * T.R0) :=
              fun z hz => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdec.2.2.1 z hz⟩
            have hB_cast : ((T.B_cap + 1 : ℕ) : ℝ) ≤ ((B_cap + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ hB
            have hZ_card : ((stepZdel T st x ω').card : ℝ) ≤ (5 * ((B_cap + 1 : ℕ) : ℝ)) ^ 3 * T.t ^ (-(3 * Freedman.uPar)) := by
              have h1 : ((stepZdel T st x ω').card : ℝ) ≤ (((2 * ((T.B_cap + 1) * T.R0) + 1) ^ 3 : ℕ) : ℝ) := by
                exact_mod_cast (Finset.card_le_card hsub).trans (card_torusLinfBall_le H.L x ((T.B_cap + 1) * T.R0))
              exact h1.trans ((m_ball_rpow_le T).trans (mul_le_mul_of_nonneg_right
                (pow_le_pow_left₀ (by positivity) (by push_cast at hB_cast ⊢; linarith) 3) (Real.rpow_nonneg ht0.le _)))
            have hpowV : T.t ^ (-(3 * Freedman.uPar)) * T.t ^ 2 ≤ T.Hscale := by
              unfold TileConfig.Hscale; rw [← Real.rpow_natCast T.t 2, ← Real.rpow_add ht0]
              exact Real.rpow_le_rpow_of_exponent_ge ht0 ht1 (by unfold Freedman.uPar Freedman.deltaPar; norm_num)
            have hV1 : ∑ j ∈ stepZdel T st x ω', ‖tilePhysH T st i j‖ ^ 4 ≤ (5 * ((B_cap + 1 : ℕ) : ℝ)) ^ 3 * C_pre ^ 4 * T.Hscale := by
              calc _ ≤ ∑ _j ∈ stepZdel T st x ω', (C_pre * Real.sqrt T.t) ^ 4 := Finset.sum_le_sum fun j _ => pow_le_pow_left₀ (norm_nonneg _) (han.2.1 i j) 4
                _ = ((stepZdel T st x ω').card : ℝ) * (C_pre ^ 4 * T.t ^ 2) := by rw [Finset.sum_const, nsmul_eq_mul, mul_pow, show (Real.sqrt T.t) ^ 4 = T.t ^ 2 by rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, Real.sq_sqrt ht0.le]]
                _ ≤ ((5 * ((B_cap + 1 : ℕ) : ℝ)) ^ 3 * T.t ^ (-(3 * Freedman.uPar))) * (C_pre ^ 4 * T.t ^ 2) := mul_le_mul_of_nonneg_right hZ_card (by positivity)
                _ = (5 * ((B_cap + 1 : ℕ) : ℝ)) ^ 3 * C_pre ^ 4 * (T.t ^ (-(3 * Freedman.uPar)) * T.t ^ 2) := by ring
                _ ≤ _ := mul_le_mul_of_nonneg_left hpowV (by positivity)
            have hV_all : V_i ≤ (8 * (5 * ((B_cap + 1 : ℕ) : ℝ)) ^ 3 * C_pre ^ 4 + 8 * G ^ 4 * H0) * T.Hscale := by
              calc V_i ≤ ∑ j ∈ stepZdel T st x ω', (8 * ‖tilePhysH T st i j‖ ^ 4 + 8 * ‖stepFillH T st x ξ ω' i j‖ ^ 4) :=
                    Finset.sum_le_sum fun j _ => (TrialConc.norm_add_sq_and_pow_four_le _ _).2
                _ = 8 * (∑ j ∈ stepZdel T st x ω', ‖tilePhysH T st i j‖ ^ 4) + 8 * ∑ j ∈ stepZdel T st x ω', ‖stepFillH T st x ξ ω' i j‖ ^ 4 := by
                    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
                _ ≤ (8 * (5 * ((B_cap + 1 : ℕ) : ℝ)) ^ 3 * C_pre ^ 4 + 8 * G ^ 4 * H0) * T.Hscale := by
                    have h8 := add_le_add (mul_le_mul_of_nonneg_left hV1 (by norm_num : (0 : ℝ) ≤ 8))
                      (mul_le_mul_of_nonneg_left ((Finset.sum_le_univ_sum_of_nonneg (s := stepZdel T st x ω') fun _ => by positivity).trans hd4_le1) (by norm_num : (0 : ℝ) ≤ 8))
                    exact h8.trans_eq (by ring)
            have hG_pos := stepGainConst_pos B_cap hpre.hC_ge1 hCr hcA
            have hle : 8 * (5 * ((B_cap + 1 : ℕ) : ℝ)) ^ 3 * C_pre ^ 4 + 8 * G ^ 4 * H0 ≤ J := by
              unfold J constJumpH; dsimp only; linarith [show 0 ≤ 4 * C_pre ^ ((3 : ℝ) / 4) * G * H0 ^ ((1 : ℝ) / 4) by positivity, show 0 ≤ 8 * Real.sqrt C_pre * G ^ 2 * Real.sqrt H0 by positivity, show 0 ≤ 3 * G ^ 4 * H0 by positivity]
            exact hV_all.trans (mul_le_mul_of_nonneg_right hle hH_nn)
          have hQ2 : Q_i ^ 2 ≤ (J * T.Hscale) * (8 * ∑ j : Torus3D H.L, ‖tilePhysH T st i j‖ ^ 2 * ‖stepFillH T st x ξ ω' i j‖ ^ 2 +
              3 * ∑ j : Torus3D H.L, ‖stepFillH T st x ξ ω' i j‖ ^ 4) := by
            rw [← sq_abs, sq]
            exact mul_le_mul hQ_pt (hsd.2.trans (add_le_add (mul_le_mul_of_nonneg_left (Finset.sum_le_univ_sum_of_nonneg fun _ => by positivity) (by norm_num))
              (mul_le_mul_of_nonneg_left (Finset.sum_le_univ_sum_of_nonneg fun _ => by positivity) (by norm_num)))) (abs_nonneg _) (mul_nonneg hJ_pos.le hH_nn)
          have hV2 : V_i ^ 2 ≤ (J * T.Hscale) * V_i := by rw [sq]; exact mul_le_mul_of_nonneg_right hV_pt (Finset.sum_nonneg fun _ _ => by positivity)
          linarith
        · have ht : (st.curSt.site x).kind = .terminal := by by_contra h; exact hx_act (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
          have hfill0 : ∀ j, stepFillH T st x ξ ω' i j = 0 := fun j => by unfold stepFillH; simp [stepDispC, ht]
          have hZ0 : stepZdel T st x ω' = ∅ := by unfold stepZdel; simp [ht]
          have hzero : ∀ j, ‖tilePhysH T st i j + stepFillH T st x ξ ω' i j‖ ^ 4 - ‖tilePhysH T st i j‖ ^ 4 = 0 := fun j => by rw [hfill0 j, add_zero, sub_self]
          simp_rw [hzero, Finset.sum_const_zero, hZ0, Finset.sum_empty, sub_self, zero_pow two_ne_zero]
          exact add_nonneg (add_nonneg (mul_nonneg (mul_nonneg (by positivity) hH_nn) (Finset.sum_nonneg fun _ _ => by positivity))
            (mul_nonneg (mul_nonneg (by positivity) hH_nn) (Finset.sum_nonneg fun _ _ => by positivity))) (mul_nonneg (mul_nonneg (by positivity) hH_nn) le_rfl)
      · rw [ite_eq_right hsurv, ite_eq_right hsurv, ite_eq_right hsurv, ite_eq_right hsurv]; simp
    have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin (T.numSlots - k)))) fun idx _ =>
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum (s := (Finset.univ : Finset Bool)) fun ξ _ =>
        Finset.sum_le_sum (s := Finset.univ) fun u _ =>
          mul_le_mul_of_nonneg_left (hpt idx ξ u) (hwt_nn u)) (by norm_num : (0 : ℝ) ≤ 2⁻¹)
    simp_rw [mul_add, Finset.sum_add_distrib, mul_add, Finset.sum_add_distrib] at hsum
    have hfac : ∀ f : Fin (T.numSlots - k) → Bool → ((c : {c // c ∈ Srest}) → TileVal H.L T.numSlots T.U_phys (H.m - s) c.1) → ℝ,
        ∀ c : ℝ, ∑ idx, (2⁻¹ : ℝ) * ∑ ξ, ∑ u, wt u * (c * f idx ξ u) = c * ∑ idx, (2⁻¹ : ℝ) * ∑ ξ, ∑ u, wt u * f idx ξ u := fun f c => by
      simp_rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    rw [hfac _ ((48 * C_pre + 24 * J) * T.Hscale), hfac _ (9 * J * T.Hscale), hfac _ (3 * J * T.Hscale)] at hsum
    have h1 := mul_le_mul_of_nonneg_left hqv.1 (mul_nonneg (show 0 ≤ 48 * C_pre + 24 * J by positivity) hH_nn)
    have h2 := mul_le_mul_of_nonneg_left hqv.2.1 (mul_nonneg (show 0 ≤ 9 * J by positivity) hH_nn)
    have h3 := mul_le_mul_of_nonneg_left hqv.2.2 (mul_nonneg (show 0 ≤ 3 * J by positivity) hH_nn)
    have hring : ((48 * C_pre + 24 * J) * T.Hscale) * (constQuadH B_cap C_pre P.c_r P.C_r P.c_A P.C_A * T.t ^ Freedman.kPar * T.Hscale) +
        (9 * J * T.Hscale) * (constQuadH B_cap C_pre P.c_r P.C_r P.c_A P.C_A * T.t ^ Freedman.kPar * T.Hscale) +
        (3 * J * T.Hscale) * (constQuadH B_cap C_pre P.c_r P.C_r P.c_A P.C_A * T.t ^ Freedman.kPar * T.Hscale) =
        constVarH B_cap C_pre P.c_r P.C_r P.c_A P.C_A * T.t ^ Freedman.kPar * T.Hscale ^ 2 := by
      unfold constVarH; dsimp only [J]; ring
    linarith
  · have h0 : ∀ idx ξ u, Δ (stepOverride T st0 initSign A_pass k hk ω idx ξ u) = 0 := fun idx ξ u => by
      have hdec := stepTileExec_step_decomp st0 initSign hk ω hstop hpre hsm idx ξ u
      have hpref := (runTilePrefix_stepOverride_eq T st0 initSign A_pass hk ω idx ξ u).1
      dsimp only [Δ]; rw [hpref, hdec.2.2.2.2.2.1 i, hdec.1]
      have hna : ¬(i ∈ st.curSt.activeSet \ stepZdel T st (st.remSlots[idx.val]'(by rw [hlen]; exact idx.isLt)) (stepOverride T st0 initSign A_pass k hk ω idx ξ u)) := fun h =>
        hiA (Finset.mem_sdiff.mp h).1
      rw [ite_eq_right hna]
    simp_rw [h0, zero_pow two_ne_zero, mul_zero, Finset.sum_const_zero, mul_zero, Finset.sum_const_zero]
    exact mul_nonneg (mul_nonneg (constH_pos B_cap hpre.hC_ge1 hcr P.hcr_le hcA P.hcA_le).2.2.2.le (Real.rpow_nonneg ht0.le _)) (sq_nonneg _)

/-- **Channel 2 (`H_i`) One-Step Conditional Moment & Jump Theorem**:
discharges `TileChannelStepBounds.hH` directly from `TilePrestateCond`. -/
theorem step_H_moments {A_pass C_pre : ℝ} {B_cap : ℕ} {T : TileConfig P H s l}
    (st0 : GlobalStageState H.L) (initSign : Torus3D H.L → Bool)
    (hB : T.B_cap ≤ B_cap) (hC_ge1 : 1 ≤ C_pre)
    (hpre_all : ∀ k < T.numSlots, ∀ ω, (runTilePrefix T st0 initSign A_pass k ω).stopped = false →
      TilePrestateCond P H T A_pass C_pre (runTilePrefix T st0 initSign A_pass k ω))
    (hsm : TileStepSmallParams P H T C_pre)
    (hM_dev : rowMassDevConst C_pre P.c_r P.C_r P.c_A P.C_A * T.t ^ Freedman.aStarPar ≤ 1 / 2) :
    let C_mH := constMeanH B_cap C_pre P.c_r P.C_r P.c_A P.C_A
    let C_vH := constVarH B_cap C_pre P.c_r P.C_r P.c_A P.C_A
    let C_bH := 2 * constJumpH B_cap C_pre P.C_r P.c_A
    (0 < C_mH ∧ 0 < C_vH ∧ 0 < C_bH) ∧
    (∀ i ∈ T.Q_test, ∀ k < T.numSlots,
      let Δ := fun ω => (runTilePrefix T st0 initSign A_pass (k + 1) ω).recH i -
        (runTilePrefix T st0 initSign A_pass k ω).recH i
      let μ := finCondExp (tileP T) (prefixTranscript T st0 initSign A_pass k) Δ
      (∀ ω, |μ ω| ≤ C_mH * T.t ^ Freedman.kPar * T.Hscale / ((T.numSlots - k : ℕ) : ℝ)) ∧
      (∀ ω, |Δ ω - μ ω| ≤ C_bH * T.t ^ (100 * Freedman.sPar) * T.Hscale) ∧
      (∀ ω, finCondExp (tileP T) (prefixTranscript T st0 initSign A_pass k) (fun ω' => (Δ ω') ^ 2) ω ≤
        C_vH * T.t ^ Freedman.kPar * T.Hscale ^ 2 / ((T.numSlots - k : ℕ) : ℝ))) := by
  intro C_mH C_vH C_bH
  have ht0 := T.t_pos; have hH_nn : 0 ≤ T.Hscale := by unfold TileConfig.Hscale; positivity
  have hch := constH_pos B_cap hC_ge1 P.hcr_pos P.hcr_le P.hcA_pos P.hcA_le
  have hpos : 0 < C_mH ∧ 0 < C_vH ∧ 0 < C_bH := ⟨hch.2.2.1, hch.2.2.2, by dsimp only [C_bH]; linarith [hch.1]⟩
  refine ⟨hpos, fun i hi k hk => ?_⟩; intro Δ μ
  have hzero_stop : ∀ ω, (runTilePrefix T st0 initSign A_pass k ω).stopped = true → Δ ω = 0 := fun ω hs => by
    change (stepTileExec T A_pass ω (runTilePrefix T st0 initSign A_pass k ω)).recH i - (runTilePrefix T st0 initSign A_pass k ω).recH i = 0
    rw [(stepTileExec_stopped_increments_zero T A_pass ω _ hs).2.2.2.1, sub_self]
  refine ⟨fun ω => by
      have hm : ‖μ ω‖ ≤ C_mH * T.t ^ Freedman.kPar * T.Hscale / ((T.numSlots - k : ℕ) : ℝ) :=
        (tile_condExp_norm_le_of_sum T st0 initSign A_pass k hk Δ (fun _ => C_mH * T.t ^ Freedman.kPar * T.Hscale)
        (fun _ => mul_nonneg (mul_nonneg hpos.1.le (Real.rpow_nonneg ht0.le _)) hH_nn) hzero_stop
        (fun ω' hs => step_H_mean_sum_le st0 initSign hk hB hi ω' hs (hpre_all k hk ω' hs) hsm hM_dev) ω).trans (by
          split_ifs
          · exact div_nonneg (mul_nonneg (mul_nonneg hpos.1.le (Real.rpow_nonneg ht0.le _)) hH_nn) (Nat.cast_nonneg _)
          · exact le_rfl)
      simpa [Real.norm_eq_abs] using hm,
    fun ω => by
      have h1 := (finCondExp_norm_le_of_pointwise (tileP T) (prefixTranscript T st0 initSign A_pass k) Δ
        (mul_nonneg (mul_nonneg hch.1.le (Real.rpow_nonneg ht0.le _)) hH_nn)
        (fun ω' => by simpa [Real.norm_eq_abs] using step_H_pointwise_jump_le st0 initSign hk hB hC_ge1 (hpre_all k hk) hsm i ω') ω).2
      rw [Real.norm_eq_abs] at h1; dsimp only [C_bH]; linarith,
    fun ω => by
      have hv : ‖finCondExp (tileP T) (prefixTranscript T st0 initSign A_pass k) (fun ω' => (Δ ω') ^ 2) ω‖ ≤
          C_vH * T.t ^ Freedman.kPar * T.Hscale ^ 2 / ((T.numSlots - k : ℕ) : ℝ) :=
        (tile_condExp_norm_le_of_sum T st0 initSign A_pass k hk (fun ω' => (Δ ω') ^ 2)
          (fun _ => C_vH * T.t ^ Freedman.kPar * T.Hscale ^ 2) (fun _ => mul_nonneg (mul_nonneg hpos.2.1.le (Real.rpow_nonneg ht0.le _)) (sq_nonneg _))
          (fun ω' hs => by rw [hzero_stop ω' hs, zero_pow two_ne_zero])
          (fun ω' hs => step_H_var_sum_le st0 initSign hk hB i ω' hs (hpre_all k hk ω' hs) hsm hM_dev) ω).trans (by
            split_ifs
            · exact div_nonneg (mul_nonneg (mul_nonneg hpos.2.1.le (Real.rpow_nonneg ht0.le _)) (sq_nonneg _)) (Nat.cast_nonneg _)
            · exact le_rfl)
      exact (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hv)⟩

end CubicReturnAndHChannel

end

end Anderson3D.OrdinaryTile
