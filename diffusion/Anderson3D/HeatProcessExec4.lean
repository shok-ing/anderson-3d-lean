import Anderson3D.HeatProcessExec3

/-!
# Concrete Adaptive Heat Process Execution — Part 4: All 7 Channels & Master Failure Bound

Section 3C of Part B (`Anderson3D.HeatExec`):
1. **Pathwise Trajectory Lemmas (`richRun`)**:
   - Reachable-state extraction from `(mkConcreteHeatProc ctx a).nextCoord st = some c`,
   - Monotonicity of `readSet`, permanence of `histH`, pairwise distinctness of active pivots,
   - Uniform column fourth-moment & `ℓ²`-sum bounds (`∑_{Prim} ‖liveRow i c‖⁴ ≤ (2 A)⁴ H` and
     `∑_{Prim} ‖liveRow i c‖² ≤ (2 A)² t^{0.32 δ}`),
   - Pathwise primary squared-defect cap (`≤ t^{-1 + 0.26 δ}`) and extra-step count cap (`≤ t^{-0.005} + 1`).
2. **Concrete Channel Observables & All 28 Branch Hypotheses**:
   - Defines `concreteRawRow2`, `concreteRawRow4`, `concreteRawPair`, `concreteVRow2`,
     `concreteVPair`, `concreteRawScore`, `concreteVScore`, `concreteErrPhi`, `concreteBranchFail`,
     and `concreteTotalNumFail`.
   - Discharges all 28 branch hypotheses of `AdaptiveHeat.adaptive_heat_clearing_master_theorem`
     directly from `HeatProcessExec` / `HeatProcessExec2` / `HeatProcessExec3` with no extra hypotheses.
3. **Concrete Master Conditional Failure Probability Bound (`concrete_heat_fail_prob_le`)**:
   - Exports `prodMeasure ctx.P_ext (concreteTotalNumFail ctx) ≤ ENNReal.ofReal (Real.exp (-t^{-heatFailExp}))`
     for all `D.inp.t ≤ t_star`.

No `sorry`, no extra hypotheses, no custom axioms.
-/

namespace Anderson3D.HeatExec

open scoped BigOperators ENNReal NNReal Matrix ComplexOrder
open Filter MeasureTheory Set Topology
open Anderson3D
open Anderson3D.ResetGeom
open Anderson3D.HeatScores
open Anderson3D.HeatDynamics
open Anderson3D.AdaptiveHeat
open AndersonTools
open AndersonTools.Freedman
open AndersonTools.Replay
open AndersonTools.Traces

noncomputable section

section ConcreteChannelsAndFailProb

variable {L : ℕ} [NeZero L] (ctx : HeatExecCtx L)

/-! ### 4A. Reachable-State Extraction & Pathwise Trajectory Lemmas on `richRun` -/

/-- Exact extraction of the underlying invariant `RichHeatState` whenever
`(mkConcreteHeatProc ctx a).nextCoord st = some c`. -/
lemma nextCoord_eq_some_spec (a : HeatBranchAddr ctx.M_init ctx.M_child ctx.J_max)
    {st : HeatBranchState L ctx.D} {c : {w // w ∈ ctx.D.extCoords}}
    (hc : (mkConcreteHeatProc ctx a).nextCoord st = some c) :
    let r := recoverRich ctx a st
    RichInvariant ctx r ∧
    projBranchState ctx r = st ∧
    r.status = .active ∧
    r.nextPivot = some c ∧
    c ∉ r.readSet ∧
    c.1 ∈ ctx.D.inp.A0 \ r.T_ext ∧
    r.yCur c.1 = (ctx.D.inp.b_ext c.1 : ℂ) - (ctx.D.inp.t : ℂ) * ctx.D.inp.r_ext c.1 ∧
    st.G_cur (extInQ ctx.D c) (extInQ ctx.D c) = r.G_full (extInQ ctx.D c) (extInQ ctx.D c) ∧
    ‖r.G_full (extInQ ctx.D c) (extInQ ctx.D c)‖ ≤ 2 * ctx.D.inp.A_bound ∧
    (∀ s : Bool, st.stepCoeff c s =
      heatCoeff ctx.D.inp.t (heatDelta (ctx.D.inp.b_ext c.1) ctx.D.inp.lam ctx.D.inp.t_f s)
        (ctx.D.inp.r_ext c.1) (r.G_full (extInQ ctx.D c) (extInQ ctx.D c))) ∧
    st.hCur = r.hCur ctx := by
  classical
  dsimp only [mkConcreteHeatProc, mkHeatBranchProcess] at hc
  split_ifs at hc with hact hcond
  have hproj : projBranchState ctx (recoverRich ctx a st) = st := hcond.2
  have hr : RichInvariant ctx (recoverRich ctx a st) := richRun_invariant ctx a _ _
  have hract : (recoverRich ctx a st).status = .active := by
    have := congrArg HeatBranchState.status hproj; exact this.trans hact
  have hcnot : c ∉ (recoverRich ctx a st).readSet :=
    ((richRun_basic ctx a _ _).1 c hc).2
  have hcnotT : c.1 ∉ (recoverRich ctx a st).T_ext := fun hT => by
    rcases Finset.mem_image.mp hT with ⟨w, hw, hweq⟩
    have hcw : c = w := Subtype.ext hweq.symm
    rw [← hcw] at hw; exact hcnot hw
  have hcA : c.1 ∈ ctx.D.inp.A0 \ (recoverRich ctx a st).T_ext :=
    Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp (Finset.mem_sdiff.mp c.2).1).1, hcnotT⟩
  have hyc : (recoverRich ctx a st).yCur c.1 =
      (ctx.D.inp.b_ext c.1 : ℂ) - (ctx.D.inp.t : ℂ) * ctx.D.inp.r_ext c.1 := by
    rw [hr.hy_out c.1 hcnotT]; exact (ctx.D.hr_ext c.1 c.2).2.2
  have hGcur : st.G_cur = maskActive ctx.D (recoverRich ctx a st).T_ext (recoverRich ctx a st).G_full :=
    (congrArg HeatBranchState.G_cur hproj).symm
  have hGcc_eq : st.G_cur (extInQ ctx.D c) (extInQ ctx.D c) =
      (recoverRich ctx a st).G_full (extInQ ctx.D c) (extInQ ctx.D c) := by
    rw [hGcur]; simp [maskActive, extInQ, hcA]
  have hGcc_le : ‖(recoverRich ctx a st).G_full (extInQ ctx.D c) (extInQ ctx.D c)‖ ≤ 2 * ctx.D.inp.A_bound := by
    have h1 := hr.hP1 (Or.inl hract) (extInQ ctx.D c) (extInQ ctx.D c)
      (Finset.mem_sdiff.mp c.2).1 (Finset.mem_sdiff.mp c.2).1
    simpa [torusL1Dist_self] using h1
  refine ⟨hr, hproj, hract, hc, hcnot, hcA, hyc, hGcc_eq, hGcc_le, fun s => ?_, ?_⟩
  · unfold HeatBranchState.stepCoeff; rw [hGcc_eq]
  · unfold HeatBranchState.hCur RichHeatState.hCur; rw [hGcur]

/-- Monotonicity of `readSet` along `richRun`. -/
lemma richRun_readSet_mono (a : HeatBranchAddr ctx.M_init ctx.M_child ctx.J_max)
    (ω : {x // x ∈ ctx.D.extCoords} → Bool) {k₁ k₂ : ℕ} (hle : k₁ ≤ k₂) :
    (richRun ctx a k₁ ω).readSet ⊆ (richRun ctx a k₂ ω).readSet := by
  induction k₂, hle using Nat.le_induction with
  | base => exact Subset.rfl
  | succ k _ ih =>
    refine ih.trans ?_
    dsimp only [richRun]; split_ifs with hact
    · cases hnp : (richRun ctx a k ω).nextPivot with
      | none => exact Subset.rfl
      | some c => rw [(richStepWith_readSet ctx a _ c _).1]; exact Finset.subset_insert _ _
    · exact Subset.rfl

/-- Once `richRun` leaves `.active`, it stays frozen forever. -/
lemma richRun_eq_of_not_active (a : HeatBranchAddr ctx.M_init ctx.M_child ctx.J_max)
    (ω : {x // x ∈ ctx.D.extCoords} → Bool) {k m : ℕ}
    (hnot : (richRun ctx a k ω).status ≠ .active) (hle : k ≤ m) :
    richRun ctx a m ω = richRun ctx a k ω := by
  induction m, hle using Nat.le_induction with
  | base => rfl
  | succ m _ ih => dsimp only [richRun]; rw [ih, ite_eq_right hnot]

/-- Once `c` is queried at active step `k`, `c ∈ readSet` and `histH i c = liveRow_k i c` forever after. -/
lemma richRun_histH_stable (a : HeatBranchAddr ctx.M_init ctx.M_child ctx.J_max)
    (ω : {x // x ∈ ctx.D.extCoords} → Bool) {k : ℕ} {c : {w // w ∈ ctx.D.extCoords}}
    (hact : (richRun ctx a k ω).status = .active) (hnp : (richRun ctx a k ω).nextPivot = some c) :
    ∀ m, k < m →
      c ∈ (richRun ctx a m ω).readSet ∧
      ∀ i : {w // w ∈ ctx.D.inp.Q},
        (richRun ctx a m ω).histH i c = (richRun ctx a k ω).liveRow ctx i (extInQ ctx.D c) := by
  have hstep_hist : ∀ (r : RichHeatState ctx) (d : {w // w ∈ ctx.D.extCoords}) (s : Bool),
      (richStepWith ctx a r d s).histH =
        fun i x => if x = d then r.liveRow ctx i (extInQ ctx.D d) else r.histH i x := by
    intro r d s; set rMid := richStepMid ctx r d s
    have hm : rMid.histH = fun i x => if x = d then r.liveRow ctx i (extInQ ctx.D d) else r.histH i x := rfl
    dsimp only [richStepWith]
    by_cases h1 : (projBranchState ctx r).spatialStopTriggered d s = true
    · rw [ite_eq_left h1]; exact hm
    · rw [ite_eq_right h1]
      by_cases h2 : richStepNumFailCond ctx rMid
      · rw [ite_eq_left h2]; exact hm
      · rw [ite_eq_right h2]
        cases popUnreadQueue ctx rMid.readSet rMid.queue with
        | some q => rfl
        | none => exact (advanceLevels_basic ctx a _ _).2.2.1.trans hm
  intro m hlt
  induction m, hlt using Nat.le_induction with
  | base =>
    have h1 : richRun ctx a (k + 1) ω = richStepWith ctx a (richRun ctx a k ω) c (ω c) := by
      dsimp only [richRun]; rw [ite_eq_left hact, hnp]
    rw [h1, (richStepWith_readSet ctx a _ c _).1, hstep_hist]
    exact ⟨Finset.mem_insert_self _ _, fun i => by simp⟩
  | succ m _ ih =>
    dsimp only [richRun]
    split_ifs with ha
    · cases hd : (richRun ctx a m ω).nextPivot with
      | none => exact ih
      | some d =>
        have hdnot : d ∉ (richRun ctx a m ω).readSet := ((richRun_basic ctx a m ω).1 d hd).2
        have hne : c ≠ d := fun h => hdnot (h ▸ ih.1)
        rw [(richStepWith_readSet ctx a _ d _).1, hstep_hist]
        exact ⟨Finset.mem_insert_of_mem ih.1, fun i => by simp [hne, ih.2 i]⟩
    · exact ih

/-- Active pivots across distinct steps of `richRun` are pairwise distinct. -/
lemma richRun_pivots_ne_of_lt (a : HeatBranchAddr ctx.M_init ctx.M_child ctx.J_max)
    (ω : {x // x ∈ ctx.D.extCoords} → Bool) {k₁ k₂ : ℕ} (hlt : k₁ < k₂)
    {c₁ c₂ : {w // w ∈ ctx.D.extCoords}}
    (hact₁ : (richRun ctx a k₁ ω).status = .active) (hnp₁ : (richRun ctx a k₁ ω).nextPivot = some c₁)
    (hnp₂ : (richRun ctx a k₂ ω).nextPivot = some c₂) :
    c₁ ≠ c₂ := fun heq => by
  have hmem := (richRun_histH_stable ctx a ω hact₁ hnp₁ k₂ hlt).1
  have hnot := ((richRun_basic ctx a k₂ ω).1 c₂ hnp₂).2
  exact hnot (heq ▸ hmem)

/-- Primary active steps in `Finset.range ctx.N`. -/
def primSteps (a : HeatBranchAddr ctx.M_init ctx.M_child ctx.J_max)
    (ω : {x // x ∈ ctx.D.extCoords} → Bool) : Finset ℕ :=
  (Finset.range ctx.N).filter fun k =>
    (richRun ctx a k ω).status = .active ∧ (richRun ctx a k ω).isExtra = false

/-- Extra active steps in `Finset.range ctx.N`. -/
def extraSteps (a : HeatBranchAddr ctx.M_init ctx.M_child ctx.J_max)
    (ω : {x // x ∈ ctx.D.extCoords} → Bool) : Finset ℕ :=
  (Finset.range ctx.N).filter fun k =>
    (richRun ctx a k ω).status = .active ∧ (richRun ctx a k ω).isExtra = true

/-- **Pathwise Column Fourth-Moment & `ℓ²` Sum Bounds:**
For every `i ∈ heatNearSet`, the cumulative fourth and second sums of `liveRow_k i c_k`
over all primary steps are bounded by `(2 A)⁴ H` and `(2 A)² t^{0.32 δ}` respectively. -/
lemma richRun_liveRow_sums_le (a : HeatBranchAddr ctx.M_init ctx.M_child ctx.J_max)
    (ω : {x // x ∈ ctx.D.extCoords} → Bool)
    (i : {w // w ∈ ctx.D.inp.Q}) (hiK : i.1 ∈ heatNearSet ctx.D.inp) :
    let f : ℕ → ℂ := fun k =>
      match (richRun ctx a k ω).nextPivot with
      | none => 0
      | some c => (richRun ctx a k ω).liveRow ctx i (extInQ ctx.D c)
    (∑ k ∈ primSteps ctx a ω, ‖f k‖ ^ 4 ≤ (2 * ctx.D.inp.A_bound) ^ 4 * ctx.H_val) ∧
    (∑ k ∈ primSteps ctx a ω, ‖f k‖ ^ 2 ≤ (2 * ctx.D.inp.A_bound) ^ 2 * ctx.D.inp.t ^ ((32 / 100 : ℝ) * deltaPar)) := by
  intro f
  have ht0 := ctx.D.inp.ht_pos
  have hA := ctx.D.inp.hA_ge1
  have h4 : ∑ k ∈ primSteps ctx a ω, ‖f k‖ ^ 4 ≤ (2 * ctx.D.inp.A_bound) ^ 4 * ctx.H_val := by
    by_cases hne : (primSteps ctx a ω).Nonempty
    · let k_last := (primSteps ctx a ω).max' hne
      have hk_mem : k_last ∈ primSteps ctx a ω := Finset.max'_mem _ hne
      have hact_last : (richRun ctx a k_last ω).status = .active := (Finset.mem_filter.mp hk_mem).2.1
      have hr_last := richRun_invariant ctx a k_last ω
      have hP2 := hr_last.hP2 (Or.inl hact_last) i hiK
      have hfr4 : ∑ j : {w // w ∈ ctx.D.inp.Q}, ‖(richRun ctx a k_last ω).frozenRow ctx i j‖ ^ 4 ≤
          (2 * ctx.D.inp.A_bound) ^ 4 * ctx.H_val := by
        have h1 := pow_le_pow_left₀ (lpNorm4_nonneg _) hP2 4
        rw [lpNorm4_pow4, mul_pow] at h1
        have hH : (ctx.H_val ^ ((1 : ℝ) / 4)) ^ 4 = ctx.H_val := by
          unfold HeatExecCtx.H_val; rw [← Real.rpow_natCast, ← Real.rpow_mul (Real.rpow_nonneg ht0.le _)]; norm_num
        rwa [hH] at h1
      have hpiv : ∀ k ∈ primSteps ctx a ω, ∃ c, (richRun ctx a k ω).nextPivot = some c := fun k hk =>
        Option.isSome_iff_exists.mp ((richRun_basic ctx a k ω).2.1 (Finset.mem_filter.mp hk).2.1).2
      let pivOf : ℕ → {w // w ∈ ctx.D.inp.Q} := fun k =>
        match (richRun ctx a k ω).nextPivot with
        | none => i
        | some c => extInQ ctx.D c
      have hterm : ∀ k ∈ primSteps ctx a ω,
          ‖f k‖ ^ 4 = ‖(richRun ctx a k_last ω).frozenRow ctx i (pivOf k)‖ ^ 4 := fun k hk => by
        obtain ⟨c, hc⟩ := hpiv k hk
        have hact_k : (richRun ctx a k ω).status = .active := (Finset.mem_filter.mp hk).2.1
        have hle : k ≤ k_last := Finset.le_max' _ k hk
        simp only [f, pivOf, hc]
        unfold RichHeatState.frozenRow
        have hc2 : (extInQ ctx.D c).1 ∈ ctx.D.extCoords := c.2
        have hce : (⟨(extInQ ctx.D c).1, hc2⟩ : {w // w ∈ ctx.D.extCoords}) = c := Subtype.ext rfl
        rw [dite_eq_left hc2, hce]
        rcases lt_or_eq_of_le hle with hlt | rfl
        · have hst := richRun_histH_stable ctx a ω hact_k hc k_last hlt
          rw [ite_eq_left hst.1, hst.2 i]
        · have hnot : c ∉ (richRun ctx a k_last ω).readSet :=
            ((richRun_basic ctx a k_last ω).1 c hc).2
          rw [ite_eq_right hnot]
      have hinj : Set.InjOn pivOf (primSteps ctx a ω : Set ℕ) := fun k₁ h1 k₂ h2 heq => by
        by_contra hne_k
        obtain ⟨c₁, hc₁⟩ := hpiv k₁ h1
        obtain ⟨c₂, hc₂⟩ := hpiv k₂ h2
        have hceq : c₁ = c₂ := Subtype.ext (by
          have := congrArg Subtype.val heq; simp only [pivOf, hc₁, hc₂, extInQ] at this; exact this)
        rcases lt_or_gt_of_ne hne_k with hlt | hgt
        · exact richRun_pivots_ne_of_lt ctx a ω hlt (Finset.mem_filter.mp h1).2.1 hc₁ hc₂ hceq
        · exact richRun_pivots_ne_of_lt ctx a ω hgt (Finset.mem_filter.mp h2).2.1 hc₂ hc₁ hceq.symm
      calc ∑ k ∈ primSteps ctx a ω, ‖f k‖ ^ 4
          = ∑ k ∈ primSteps ctx a ω, ‖(richRun ctx a k_last ω).frozenRow ctx i (pivOf k)‖ ^ 4 :=
            Finset.sum_congr rfl hterm
        _ = ∑ j ∈ (primSteps ctx a ω).image pivOf, ‖(richRun ctx a k_last ω).frozenRow ctx i j‖ ^ 4 :=
            (Finset.sum_image (f := fun j => ‖(richRun ctx a k_last ω).frozenRow ctx i j‖ ^ 4)
              (fun x hx y hy h => hinj hx hy h)).symm
        _ ≤ ∑ j : {w // w ∈ ctx.D.inp.Q}, ‖(richRun ctx a k_last ω).frozenRow ctx i j‖ ^ 4 :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => by positivity
        _ ≤ (2 * ctx.D.inp.A_bound) ^ 4 * ctx.H_val := hfr4
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]; unfold HeatExecCtx.H_val; positivity
  refine ⟨h4, ?_⟩
  have hcard : ((primSteps ctx a ω).card : ℝ) ≤ ctx.D.inp.t ^ (-(1 + ehPar)) := by
    have h1 : (primSteps ctx a ω).card ≤ ctx.N := by
      calc (primSteps ctx a ω).card ≤ (Finset.range ctx.N).card := Finset.card_le_card (Finset.filter_subset _ _)
        _ = ctx.N := Finset.card_range _
    exact (Nat.cast_le.mpr h1).trans (Nat.floor_le (Real.rpow_nonneg ht0.le _))
  have h2 := deterministic_column_sum_sq_le (primSteps ctx a ω) f
  have hmul : ((primSteps ctx a ω).card : ℝ) * ∑ k ∈ primSteps ctx a ω, ‖f k‖ ^ 4 ≤
      ((2 * ctx.D.inp.A_bound) ^ 2 * ctx.D.inp.t ^ ((32 / 100 : ℝ) * deltaPar)) ^ 2 := by
    have hprod := mul_le_mul hcard h4 (Finset.sum_nonneg fun _ _ => by positivity) (Real.rpow_nonneg ht0.le _)
    refine hprod.trans_eq ?_
    unfold HeatExecCtx.H_val
    have hpow : (ctx.D.inp.t ^ ((32 / 100 : ℝ) * deltaPar)) ^ 2 = ctx.D.inp.t ^ (deltaPar - ehPar) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul ht0.le]; congr 1; unfold deltaPar ehPar; push_cast; ring
    have hadd : ctx.D.inp.t ^ (-(1 + ehPar)) * ctx.D.inp.t ^ (1 + deltaPar) = ctx.D.inp.t ^ (deltaPar - ehPar) := by
      rw [← Real.rpow_add ht0]; congr 1; ring
    calc ctx.D.inp.t ^ (-(1 + ehPar)) * ((2 * ctx.D.inp.A_bound) ^ 4 * ctx.D.inp.t ^ (1 + deltaPar))
        = (2 * ctx.D.inp.A_bound) ^ 4 * (ctx.D.inp.t ^ (-(1 + ehPar)) * ctx.D.inp.t ^ (1 + deltaPar)) := by ring
      _ = (2 * ctx.D.inp.A_bound) ^ 4 * (ctx.D.inp.t ^ ((32 / 100 : ℝ) * deltaPar)) ^ 2 := by rw [hadd, hpow]
      _ = ((2 * ctx.D.inp.A_bound) ^ 2 * ctx.D.inp.t ^ ((32 / 100 : ℝ) * deltaPar)) ^ 2 := by ring
  exact h2.trans ((Real.sqrt_le_sqrt hmul).trans_eq (Real.sqrt_sq (by positivity)))

/-- Uniform `ℓ²` column sum bound on `hCur` across ALL `i : Q` (including `i ∉ heatNearSet`). -/
lemma richRun_hCur_sq_sum_le (a : HeatBranchAddr ctx.M_init ctx.M_child ctx.J_max)
    (ω : {x // x ∈ ctx.D.extCoords} → Bool) (i : {w // w ∈ ctx.D.inp.Q}) :
    ∑ k ∈ primSteps ctx a ω,
      (match (richRun ctx a k ω).nextPivot with
        | none => (0 : ℝ)
        | some c => ‖(richRun ctx a k ω).hCur ctx i (extInQ ctx.D c)‖ ^ 2) ≤
      (2 * ctx.D.inp.A_bound) ^ 2 * ctx.D.inp.t ^ ((32 / 100 : ℝ) * deltaPar) := by
  have ht0 := ctx.D.inp.ht_pos; have ht1 := ctx.ht1; have hA := ctx.D.inp.hA_ge1
  by_cases hiK : i.1 ∈ heatNearSet ctx.D.inp
  · refine (Finset.sum_le_sum fun k _ => ?_).trans (richRun_liveRow_sums_le ctx a ω i hiK).2
    cases hnp : (richRun ctx a k ω).nextPivot with
    | none => simp
    | some c =>
      dsimp only; refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
      simp only [RichHeatState.hCur, RichHeatState.liveRow, maskActive, Matrix.smul_apply, smul_eq_mul]
      split_ifs <;> simp_all
  · have hterm : ∀ k ∈ primSteps ctx a ω,
        (match (richRun ctx a k ω).nextPivot with
          | none => (0 : ℝ)
          | some c => ‖(richRun ctx a k ω).hCur ctx i (extInQ ctx.D c)‖ ^ 2) ≤ ctx.D.inp.t ^ (1001 : ℕ) := fun k hk => by
      cases hnp : (richRun ctx a k ω).nextPivot with
      | none => exact pow_nonneg ht0.le 1001
      | some c =>
        dsimp only
        by_cases hiA : i.1 ∈ ctx.D.inp.A0
        · have hact := (Finset.mem_filter.mp hk).2.1
          have hr := richRun_invariant ctx a k ω
          have hnd : (richRun ctx a k ω).status ≠ .deadBranch := by rw [hact]; decide
          have hy := hr.y_props ctx
          have hi_notT : i.1 ∉ (richRun ctx a k ω).T_ext := fun hT =>
            hiK (Finset.mem_sdiff.mp (hr.hT_sub hT)).1
          have hcnot : c ∉ (richRun ctx a k ω).readSet := ((richRun_basic ctx a k ω).1 c hnp).2
          have hc_notT : c.1 ∉ (richRun ctx a k ω).T_ext := fun hT => by
            rcases Finset.mem_image.mp hT with ⟨w, hw, hweq⟩
            have hcw : c = w := Subtype.ext hweq.symm
            rw [← hcw] at hw; exact hcnot hw
          have hfar := cutBox_far_entry_decay ctx.D ctx.ht_ok (richRun ctx a k ω).T_ext hr.hT_sub hr.hT_card
            (richRun ctx a k ω).yCur (richRun ctx a k ω).E_cur (richRun ctx a k ω).G_full
            hy.2.1 (fun w hw => (hy.2.2 w hw).1) (hr.hinv hnd).1 (hr.hinv hnd).2.1
            (i := i) (c := extInQ ctx.D c)
            (Finset.mem_sdiff.mpr ⟨hiA, hi_notT⟩) hiK
            (Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp (Finset.mem_sdiff.mp c.2).1).1, hc_notT⟩)
            (hr.hpiv_loc hact c hnp).1
          have hsq : ‖(richRun ctx a k ω).hCur ctx i (extInQ ctx.D c)‖ ^ 2 ≤ ctx.D.inp.t * (ctx.D.inp.t ^ (500 : ℕ)) ^ 2 := by
            simp only [RichHeatState.hCur, maskActive, Matrix.smul_apply, smul_eq_mul]
            split_ifs
            · rw [norm_mul, Complex.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt ht0.le]
              exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hfar 2) ht0.le
            · simp; positivity
          refine hsq.trans_eq ?_; ring
        · have h0 : (richRun ctx a k ω).hCur ctx i (extInQ ctx.D c) = 0 := by
            simp [RichHeatState.hCur, maskActive, hiA]
          rw [h0, norm_zero, zero_pow two_ne_zero]; exact pow_nonneg ht0.le 1001
    calc ∑ k ∈ primSteps ctx a ω, _
        ≤ ∑ _k ∈ primSteps ctx a ω, ctx.D.inp.t ^ (1001 : ℕ) := Finset.sum_le_sum hterm
      _ = ((primSteps ctx a ω).card : ℝ) * ctx.D.inp.t ^ (1001 : ℕ) := by simp
      _ ≤ ctx.D.inp.t ^ (-(1 + ehPar)) * ctx.D.inp.t ^ (1001 : ℕ) := by
          have hle_N : (primSteps ctx a ω).card ≤ ctx.N :=
            (Finset.card_le_card (Finset.filter_subset _ _)).trans_eq (Finset.card_range ctx.N)
          have hcard : ((primSteps ctx a ω).card : ℝ) ≤ ctx.D.inp.t ^ (-(1 + ehPar)) :=
            (Nat.cast_le.mpr hle_N).trans (Nat.floor_le (Real.rpow_nonneg ht0.le _))
          exact mul_le_mul_of_nonneg_right hcard (pow_nonneg ht0.le _)
      _ = ctx.D.inp.t ^ (1000 - ehPar) := by
          rw [← Real.rpow_natCast, ← Real.rpow_add ht0]; congr 1; push_cast; ring
      _ ≤ 1 * ctx.D.inp.t ^ ((32 / 100 : ℝ) * deltaPar) := by
          rw [one_mul]; exact Real.rpow_le_rpow_of_exponent_ge ht0 ht1 (by unfold ehPar deltaPar; norm_num)
      _ ≤ (2 * ctx.D.inp.A_bound) ^ 2 * ctx.D.inp.t ^ ((32 / 100 : ℝ) * deltaPar) :=
          mul_le_mul_of_nonneg_right (by nlinarith only [hA]) (Real.rpow_nonneg ht0.le _)

/-- Exact cumulative formulas for `primDefectSq` and `extraCount` along `richRun`. -/
lemma richRun_counters_eq (a : HeatBranchAddr ctx.M_init ctx.M_child ctx.J_max)
    (ω : {x // x ∈ ctx.D.extCoords} → Bool) :
    ∀ n : ℕ,
      (richRun ctx a n ω).primDefectSq =
        ∑ k ∈ (Finset.range n).filter (fun k => (richRun ctx a k ω).status = .active ∧ (richRun ctx a k ω).isExtra = false),
          (match (richRun ctx a k ω).nextPivot with
            | none => (0 : ℝ)
            | some c => ‖heatDefect (ctx.D.inp.b_ext c.1) ctx.D.inp.t (ctx.D.inp.r_ext c.1)
                ((richRun ctx a k ω).G_full (extInQ ctx.D c) (extInQ ctx.D c))‖ ^ 2) ∧
      (richRun ctx a n ω).extraCount =
        ((Finset.range n).filter (fun k => (richRun ctx a k ω).status = .active ∧ (richRun ctx a k ω).isExtra = true)).card := by
  have hstep_cnt : ∀ (r : RichHeatState ctx) (c : {w // w ∈ ctx.D.extCoords}) (s : Bool),
      (richStepWith ctx a r c s).primDefectSq = (richStepMid ctx r c s).primDefectSq ∧
      (richStepWith ctx a r c s).extraCount = (richStepMid ctx r c s).extraCount := by
    intro r c s; set rMid := richStepMid ctx r c s
    dsimp only [richStepWith]
    by_cases h1 : (projBranchState ctx r).spatialStopTriggered c s = true
    · rw [ite_eq_left h1]; exact ⟨rfl, rfl⟩
    · rw [ite_eq_right h1]
      by_cases h2 : richStepNumFailCond ctx rMid
      · rw [ite_eq_left h2]; exact ⟨rfl, rfl⟩
      · rw [ite_eq_right h2]
        cases popUnreadQueue ctx rMid.readSet rMid.queue with
        | some q => exact ⟨rfl, rfl⟩
        | none =>
          have hb := advanceLevels_basic ctx a (ctx.J_max - rMid.level) { rMid with status := .active, queue := [], blockRevs := ∅ }
          exact ⟨hb.2.2.2.2.2.2.2.1, hb.2.2.2.2.1⟩
  intro n; induction n with
  | zero =>
    have h0 : (richInit ctx a).primDefectSq = 0 ∧ (richInit ctx a).extraCount = 0 := by
      unfold richInit; cases ctx.initCells a.1 with
      | none => exact ⟨rfl, rfl⟩
      | some c =>
        dsimp only; split_ifs
        · exact ⟨(advanceLevels_basic ctx a ctx.J_max _).2.2.2.2.2.2.2.1,
            (advanceLevels_basic ctx a ctx.J_max _).2.2.2.2.1⟩
        · exact ⟨rfl, rfl⟩
    simp [richRun, h0.1, h0.2]
  | succ n ih =>
    rw [Finset.range_add_one, Finset.filter_insert, Finset.filter_insert]
    have hnot_mem : n ∉ Finset.range n := by simp
    dsimp only [richRun]
    by_cases hact : (richRun ctx a n ω).status = .active
    · rw [ite_eq_left hact]
      obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp ((richRun_basic ctx a n ω).2.1 hact).2
      rw [hc, (hstep_cnt _ c _).1, (hstep_cnt _ c _).2]
      by_cases hex : (richRun ctx a n ω).isExtra = true
      · have hnotf : ¬ ((richRun ctx a n ω).status = .active ∧ (richRun ctx a n ω).isExtra = false) := by simp [hex]
        rw [ite_eq_right hnotf, ite_eq_left ⟨hact, hex⟩, Finset.card_insert_of_notMem (fun h => hnot_mem (Finset.mem_filter.mp h).1)]
        constructor
        · change (if (richRun ctx a n ω).isExtra then _ else _) = _; rw [ite_eq_left hex]; exact ih.1
        · change (if (richRun ctx a n ω).isExtra then _ else _) = _; rw [ite_eq_left hex, ih.2]
      · have hf : (richRun ctx a n ω).isExtra = false := Bool.eq_false_iff.mpr hex
        have hnott : ¬ ((richRun ctx a n ω).status = .active ∧ (richRun ctx a n ω).isExtra = true) := by simp [hf]
        rw [ite_eq_left ⟨hact, hf⟩, ite_eq_right hnott, Finset.sum_insert (fun h => hnot_mem (Finset.mem_filter.mp h).1)]
        constructor
        · change (if (richRun ctx a n ω).isExtra = true then _ else _) = _; rw [ite_eq_right hex, hc, ih.1]; ring
        · change (if (richRun ctx a n ω).isExtra = true then _ else _) = _; rw [ite_eq_right hex, ih.2]
    · rw [ite_eq_right hact, ite_eq_right (fun h => hact h.1), ite_eq_right (fun h => hact h.1)]
      exact ih

/-- Pathwise squared-defect budget across all primary steps in `range ctx.N` (`≤ t^{-1 + 0.26 δ}`). -/
lemma richRun_primDefectSq_sum_le (a : HeatBranchAddr ctx.M_init ctx.M_child ctx.J_max)
    (ω : {x // x ∈ ctx.D.extCoords} → Bool) :
    ∑ k ∈ primSteps ctx a ω,
      (match (richRun ctx a k ω).nextPivot with
        | none => (0 : ℝ)
        | some c => ‖heatDefect (ctx.D.inp.b_ext c.1) ctx.D.inp.t (ctx.D.inp.r_ext c.1)
            ((richRun ctx a k ω).G_full (extInQ ctx.D c) (extInQ ctx.D c))‖ ^ 2) ≤
      ctx.D.inp.t ^ (-1 + (26 / 100 : ℝ) * deltaPar) := by
  by_cases hne : (primSteps ctx a ω).Nonempty
  · let k_last := (primSteps ctx a ω).max' hne
    have hk_mem : k_last ∈ primSteps ctx a ω := Finset.max'_mem _ hne
    have hact : (richRun ctx a k_last ω).status = .active := (Finset.mem_filter.mp hk_mem).2.1
    have hne_ex : (richRun ctx a k_last ω).isExtra = false := (Finset.mem_filter.mp hk_mem).2.2
    obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp ((richRun_basic ctx a k_last ω).2.1 hact).2
    have hbd := ((richRun_invariant ctx a k_last ω).hpiv_loc hact c hc).2.1 hne_ex |>.2.2.2.2.2
    have hsub : (primSteps ctx a ω).erase k_last =
        (Finset.range k_last).filter (fun k => (richRun ctx a k ω).status = .active ∧ (richRun ctx a k ω).isExtra = false) := by
      ext k; simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_range, primSteps]
      constructor
      · rintro ⟨hne', _, ha, hf⟩
        exact ⟨lt_of_le_of_ne (Finset.le_max' _ k (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by
          have hkN := Finset.mem_range.mp (Finset.mem_filter.mp hk_mem).1; omega), ha, hf⟩)) hne', ha, hf⟩
      · rintro ⟨hlt, ha, hf⟩
        have hkN := Finset.mem_range.mp (Finset.mem_filter.mp hk_mem).1
        exact ⟨hlt.ne, lt_trans hlt hkN, ha, hf⟩
    rw [← Finset.add_sum_erase _ _ hk_mem, hsub, ← (richRun_counters_eq ctx a ω k_last).1, hc]
    linarith only [hbd]
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]
    exact Real.rpow_nonneg ctx.D.inp.ht_pos.le _

/-- Pathwise extra-step count cap across `range ctx.N` (`≤ 2 t^{-0.005}`). -/
lemma richRun_extraSteps_card_le (a : HeatBranchAddr ctx.M_init ctx.M_child ctx.J_max)
    (ω : {x // x ∈ ctx.D.extCoords} → Bool) :
    ((extraSteps ctx a ω).card : ℝ) ≤ 2 * ctx.D.inp.t ^ (-(5 / 1000 : ℝ)) := by
  have ht0 := ctx.D.inp.ht_pos; have ht1 := ctx.ht1
  by_cases hne : (extraSteps ctx a ω).Nonempty
  · let k_last := (extraSteps ctx a ω).max' hne
    have hk_mem : k_last ∈ extraSteps ctx a ω := Finset.max'_mem _ hne
    have hact : (richRun ctx a k_last ω).status = .active := (Finset.mem_filter.mp hk_mem).2.1
    have hex : (richRun ctx a k_last ω).isExtra = true := (Finset.mem_filter.mp hk_mem).2.2
    have hlate : ctx.D.inp.t ^ aPar < ctx.D.inp.lam := by
      by_contra hnl
      have h1 := ((richRun_invariant ctx a k_last ω).hcnts hact).2.2 hnl
      rw [h1.2] at hex; cases hex
    have hcnt := ((richRun_invariant ctx a k_last ω).hcnts hact).2.1 hlate |>.2.1
    have hsub : (extraSteps ctx a ω).erase k_last =
        (Finset.range k_last).filter (fun k => (richRun ctx a k ω).status = .active ∧ (richRun ctx a k ω).isExtra = true) := by
      ext k; simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_range, extraSteps]
      constructor
      · rintro ⟨hne', hkN, ha, he⟩
        exact ⟨lt_of_le_of_ne (Finset.le_max' _ k (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hkN, ha, he⟩)) hne', ha, he⟩
      · rintro ⟨hlt, ha, he⟩
        exact ⟨hlt.ne, lt_trans hlt (Finset.mem_range.mp (Finset.mem_filter.mp hk_mem).1), ha, he⟩
    have hcard : (extraSteps ctx a ω).card = (richRun ctx a k_last ω).extraCount + 1 := by
      rw [(richRun_counters_eq ctx a ω k_last).2, ← hsub, Finset.card_erase_add_one hk_mem]
    have hge1 : (1 : ℝ) ≤ ctx.D.inp.t ^ (-(5 / 1000 : ℝ)) :=
      Real.one_le_rpow_of_pos_of_le_one_of_nonpos ht0 ht1 (by norm_num)
    rw [hcard, Nat.cast_add, Nat.cast_one]; linarith only [hcnt, hge1]
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty, Nat.cast_zero]; positivity

/-! ### 4B. Concrete Channel Observables (`rawRow2/4`, `rawPair`, `rawScore`, `errPhi`) -/

/-- Concrete Channel 4 raw frozen-row `ℓ²` increment vector (active primary steps, `i ∈ K`, off `omitNearRev`). -/
def concreteRawRow2 (a : HeatBranchAddr ctx.M_init ctx.M_child ctx.J_max)
    (i : {w // w ∈ ctx.D.inp.Q}) (st : HeatBranchState L ctx.D) (s : Bool) :
    {w // w ∈ ctx.D.inp.Q} → ℂ :=
  if st.status = .active ∧ st.isExtra = false ∧ i.1 ∈ heatNearSet ctx.D.inp then
    match (mkConcreteHeatProc ctx a).nextCoord st with
    | none => 0
    | some c =>
        if HeatBranchState.omitNearRev ctx.D i.1 c s = false then
          let r := recoverRich ctx a st
          fun j =>
            if j ∈ Finset.univ.erase (extInQ ctx.D c) then
              st.stepCoeff c s * r.liveRow ctx i (extInQ ctx.D c) * st.hCur (extInQ ctx.D c) j
            else 0
        else 0
  else 0

/-- Concrete Channel 4 normalized raw frozen-row `ℓ⁴` increment vector (`H^{-1/4} • concreteRawRow2`). -/
def concreteRawRow4 (a : HeatBranchAddr ctx.M_init ctx.M_child ctx.J_max)
    (i : {w // w ∈ ctx.D.inp.Q}) (st : HeatBranchState L ctx.D) (s : Bool) :
    {w // w ∈ ctx.D.inp.Q} → ℂ :=
  (((ctx.H_val ^ ((1 : ℝ) / 4)) : ℝ) : ℂ)⁻¹ • concreteRawRow2 ctx a i st s

/-- Concrete Channel 4 raw weighted live-pair increment on `K × K` (off `omitNearRev` at both endpoints). -/
def concreteRawPair (a : HeatBranchAddr ctx.M_init ctx.M_child ctx.J_max)
    (i j : {w // w ∈ ctx.D.inp.Q}) (st : HeatBranchState L ctx.D) (s : Bool) : ℂ :=
  if st.status = .active ∧ st.isExtra = false ∧ i.1 ∈ heatNearSet ctx.D.inp ∧ j.1 ∈ heatNearSet ctx.D.inp then
    match (mkConcreteHeatProc ctx a).nextCoord st with
    | none => 0
    | some c =>
        if HeatBranchState.omitNearRev ctx.D i.1 c s = false ∧ HeatBranchState.omitNearRev ctx.D j.1 c s = false then
          let r := recoverRich ctx a st
          (((1 + (torusL1Dist L i.1 j.1 : ℝ)) ^ betaPar : ℝ) : ℂ) *
            (st.stepCoeff c s / (Real.sqrt ctx.D.inp.t : ℂ)) *
            r.liveRow ctx i (extInQ ctx.D c) * r.liveRow ctx j (extInQ ctx.D c)
        else 0
  else 0

/-- Concrete Channel 4 predictable variance envelope for both `rawRow2` and `rawRow4`. -/
def concreteVRow (a : HeatBranchAddr ctx.M_init ctx.M_child ctx.J_max)
    (i : {w // w ∈ ctx.D.inp.Q}) (st : HeatBranchState L ctx.D) : ℝ :=
  if st.status = .active ∧ st.isExtra = false ∧ i.1 ∈ heatNearSet ctx.D.inp then
    match (mkConcreteHeatProc ctx a).nextCoord st with
    | none => 0
    | some c =>
        let r := recoverRich ctx a st
        heCc2 ctx.D.C_in ctx.D.inp.A_bound *
          (max (heCw ctx.D.c_D ctx.D.inp.A_bound) (2 * ctx.D.inp.A_bound)) ^ 2 *
          ‖r.liveRow ctx i (extInQ ctx.D c)‖ ^ 2
  else 0

/-- Concrete Channel 4 predictable variance envelope for `rawPair`. -/
def concreteVPair (a : HeatBranchAddr ctx.M_init ctx.M_child ctx.J_max)
    (i j : {w // w ∈ ctx.D.inp.Q}) (st : HeatBranchState L ctx.D) : ℝ :=
  if st.status = .active ∧ st.isExtra = false ∧ i.1 ∈ heatNearSet ctx.D.inp ∧ j.1 ∈ heatNearSet ctx.D.inp then
    match (mkConcreteHeatProc ctx a).nextCoord st with
    | none => 0
    | some c =>
        let r := recoverRich ctx a st
        heCc2 ctx.D.C_in ctx.D.inp.A_bound *
          (1 + (torusL1Dist L i.1 j.1 : ℝ)) ^ (2 * betaPar) *
          (ctx.D.inp.t)⁻¹ *
          ‖r.liveRow ctx i (extInQ ctx.D c)‖ ^ 2 * ‖r.liveRow ctx j (extInQ ctx.D c)‖ ^ 2
  else 0

/-- Concrete Channel 6 raw normalized score increment `(m'_i - m_i) / l` on surviving rows off `omitNearRev`. -/
def concreteRawScore (a : HeatBranchAddr ctx.M_init ctx.M_child ctx.J_max)
    (i : {w // w ∈ ctx.D.inp.Q}) (st : HeatBranchState L ctx.D) (s : Bool) : ℂ :=
  open Classical in
  if st.status = .active ∧ st.isExtra = false then
    match (mkConcreteHeatProc ctx a).nextCoord st with
    | none => 0
    | some c =>
        let r := recoverRich ctx a st
        let T' := (insert c r.readSet).image Subtype.val
        if HeatBranchState.omitNearRev ctx.D i.1 c s = false ∧ i.1 ∈ ctx.D.inp.A0 \ (ctx.D.inp.B ∪ T') then
          let y' := Function.update r.yCur c.1
            (((if s then heatTargetMag ctx.D.inp.lam ctx.D.inp.t_f else -heatTargetMag ctx.D.inp.lam ctx.D.inp.t_f : ℝ) : ℂ))
          let ξ := heatXi ctx.D.inp.t (heatDelta (ctx.D.inp.b_ext c.1) ctx.D.inp.lam ctx.D.inp.t_f s) (ctx.D.inp.r_ext c.1)
          let G' := heatUpdatedG r.G_full (extInQ ctx.D c) ξ
          (((ctx.safeRowScore T' y' G' r.beta (r.rho0 * r.tau) i -
             ctx.safeRowScore r.T_ext r.yCur r.G_full r.beta (r.rho0 * r.tau) i) / ctx.l : ℝ) : ℂ)
        else 0
  else 0

/-- Concrete Channel 6 predictable score variance envelope. -/
def concreteVScore (a : HeatBranchAddr ctx.M_init ctx.M_child ctx.J_max)
    (i : {w // w ∈ ctx.D.inp.Q}) (st : HeatBranchState L ctx.D) : ℝ :=
  if st.status = .active ∧ st.isExtra = false then
    match (mkConcreteHeatProc ctx a).nextCoord st with
    | none => 0
    | some c =>
        (heCsv2 ctx.D.c_D ctx.D.C_in ctx.D.inp.A_bound / ((2 * ctx.D.inp.A_bound) ^ 2 + 2)) *
          (‖st.hCur i (extInQ ctx.D c)‖ ^ 2 + ctx.l ^ 2 / ctx.D.inp.t)
  else 0

/-- Concrete Channel 7 predictable Lyapunov drift error function on `HeatBranchState`. -/
def concreteErrPhiState (a : HeatBranchAddr ctx.M_init ctx.M_child ctx.J_max)
    (st : HeatBranchState L ctx.D) : ℝ :=
  match (mkConcreteHeatProc ctx a).nextCoord st with
  | none => 0
  | some c =>
      let r := recoverRich ctx a st
      let Uc := heatDefect (ctx.D.inp.b_ext c.1) ctx.D.inp.t (ctx.D.inp.r_ext c.1)
        (r.G_full (extInQ ctx.D c) (extInQ ctx.D c))
      if st.isExtra = false then
        heClin2 ctx.D.c_D ctx.D.C_in ctx.D.inp.A_bound * ctx.l ^ 2 *
          ctx.D.inp.t ^ (-(14 / 1000 : ℝ) * deltaPar) * (‖Uc‖ + ctx.D.inp.t) +
          (ctx.J_max : ℝ) * ctx.D.inp.t ^ (2400 : ℕ)
      else
        (3 + heClin2 ctx.D.c_D ctx.D.C_in ctx.D.inp.A_bound * (‖Uc‖ + ctx.D.inp.t)) *
          ctx.l ^ 2 * ctx.D.inp.t ^ (-(14 / 1000 : ℝ) * deltaPar) +
          (ctx.J_max : ℝ) * ctx.D.inp.t ^ (2400 : ℕ)

/-- Concrete Channel 7 adapted drift error sequence `errPhi a k ω`. -/
def concreteErrPhi (a : HeatBranchAddr ctx.M_init ctx.M_child ctx.J_max) (k : ℕ)
    (ω : {x // x ∈ ctx.D.extCoords} → Bool) : ℝ :=
  concreteErrPhiState ctx a ((mkConcreteHeatProc ctx a).run k ω)

/-- Concrete 7-channel failure event for a single prescribed heat branch address `a`. -/
def concreteBranchFail (a : HeatBranchAddr ctx.M_init ctx.M_child ctx.J_max) :
    Set ({x // x ∈ ctx.D.extCoords} → Bool) :=
  let proc := mkConcreteHeatProc ctx a
  let P := ctx.P_ext
  let N := ctx.N
  let N_ext : ℕ := Nat.ceil (ctx.D.inp.t ^ (-(5 / 1000 : ℝ))) + 1
  let N_prim : ℕ := N - N_ext
  (if ctx.D.inp.t ^ aPar < ctx.D.inp.lam then
    {ω | ctx.D.inp.t ^ (-(4 / 1000 : ℝ)) ≤ ∑ k ∈ Finset.range N,
      proc.stepObs (fun st s => match proc.nextCoord st with
        | none => 0 | some c => if heatIsReversal (ctx.D.inp.b_ext c.1) s then 1 else 0) k ω}
   else ∅) ∪
  (if ctx.D.inp.t ^ aPar < ctx.D.inp.lam then
    {ω | ctx.D.inp.t ^ (-(1 / (10 : ℝ) ^ 9)) ≤ ∑ m ∈ Finset.range N_ext,
      proc.slotRevInd (fun st => decide (st.status = .active ∧ st.isExtra = true)) N
        (fun st s => match proc.nextCoord st with
          | none => false | some c => heatIsReversal (ctx.D.inp.b_ext c.1) s) m ω}
   else ∅) ∪
  {ω | ∃ k ≤ N, ctx.D.inp.t ^ ((-1 + (58 / 100 : ℝ) * deltaPar) / 2) / 10 ≤
    lpNorm2 (proc.centeredMartVec P (fun st s =>
      if st.status = .active ∧ st.isExtra = false then
        match proc.nextCoord st with
        | none => 0
        | some c => heatDiagIncVec st.hCur (st.stepCoeff c s) ctx.D.inp.t (extInQ ctx.D c) (st.retSet c)
      else 0) k ω)} ∪
  ((⋃ i : {w // w ∈ ctx.D.inp.Q}, {ω | ∃ k ≤ N, ctx.D.inp.t ^ (sPar / 2) / 100 ≤
      lpNorm2 (proc.centeredMartVec P (concreteRawRow2 ctx a i) k ω)}) ∪
   (⋃ i : {w // w ∈ ctx.D.inp.Q}, {ω | ∃ k ≤ N, ctx.D.inp.t ^ (sPar / 2) / 100 ≤
      lpNorm4 (proc.centeredMartVec P (concreteRawRow4 ctx a i) k ω)}) ∪
   (⋃ p : {w // w ∈ ctx.D.inp.Q} × {w // w ∈ ctx.D.inp.Q}, {ω | ∃ k ≤ N, ctx.D.inp.t ^ (sPar / 2) / 100 ≤
      ‖proc.centeredMartVec P (fun st s (_ : Unit) => concreteRawPair ctx a p.1 p.2 st s) k ω ()‖})) ∪
  {ω | ∃ k ≤ N, ctx.D.inp.t ^ ((-1 - (1 / 2 : ℝ) * deltaPar) / 2) / 10 ≤
    hsNorm (fun i j => proc.centeredMartVec P (fun st s p =>
      (if st.status = HeatStopStatus.active ∧ st.isExtra = false then
        match proc.nextCoord st with
        | none => 0
        | some c => heatSubmatInc st.hCur (st.stepCoeff c s) (extInQ ctx.D c) (st.retSet c)
      else 0) p.1 p.2) k ω (i, j))} ∪
  (⋃ i : {w // w ∈ ctx.D.inp.Q}, {ω | ∃ k ≤ N, (1 / 10 : ℝ) ≤
    ‖proc.centeredMartVec P (fun st s (_ : Unit) => concreteRawScore ctx a i st s) k ω ()‖}) ∪
  {ω | (N_prim : ℝ) ≤ ∑ k ∈ Finset.range N,
    (if (proc.run k ω).status = HeatStopStatus.active ∧ (proc.run k ω).isExtra = false then (1 : ℝ) else 0)}

/-- Concrete total 7-channel numerical failure event across all prescribed heat branches. -/
def concreteTotalNumFail : Set ({x // x ∈ ctx.D.extCoords} → Bool) :=
  ⋃ a : HeatBranchAddr ctx.M_init ctx.M_child ctx.J_max, concreteBranchFail ctx a

/-! ### 4C. Verification of All 28 Branch Hypotheses (Grouped Cleanly into 4 Helper Lemmas) -/

/-- Prestate helper: coefficient moments, `(P1)` spatial row bound on all of `A₀`, and Ward / `ℓ⁴` column bounds. -/
private lemma concrete_prestate_hyps_1_to_5 (a : HeatBranchAddr ctx.M_init ctx.M_child ctx.J_max) :
    let proc := mkConcreteHeatProc ctx a
    let P := ctx.P_ext
    (∀ st c, proc.nextCoord st = some c →
      ∑ s : Bool, P.margin c s * (if heatIsReversal (ctx.D.inp.b_ext c.1) s then (1 : ℝ) else 0) ≤
        ctx.D.inp.t / ctx.D.inp.lam ^ 2) ∧
    (∀ st c s, proc.nextCoord st = some c → ‖st.stepCoeff c s‖ ≤ heCpt ctx.D.C_in / Real.sqrt ctx.D.inp.t) ∧
    (∀ st c, proc.nextCoord st = some c → ∑ s : Bool, P.margin c s * ‖st.stepCoeff c s‖ ^ 2 ≤ heCc2 ctx.D.C_in ctx.D.inp.A_bound) ∧
    (∀ st c, proc.nextCoord st = some c →
      Real.sqrt (∑ i : {w // w ∈ ctx.D.inp.Q}, ‖st.hCur i (extInQ ctx.D c)‖ ^ 4) ≤
        (2 * ctx.D.inp.A_bound) ^ 2 * Real.sqrt (ctx.D.inp.t ^ (1 + deltaPar))) ∧
    (∀ st c, proc.nextCoord st = some c →
      lpNorm2 (fun i => st.hCur i (extInQ ctx.D c)) ≤ heCw ctx.D.c_D ctx.D.inp.A_bound ∧
      lpNorm2 (fun j => st.hCur (extInQ ctx.D c) j) ≤ heCw ctx.D.c_D ctx.D.inp.A_bound) := by
  intro proc P
  have ht0 := ctx.D.inp.ht_pos; have hCin := ctx.D.hCin_ge1; have hA := ctx.D.inp.hA_ge1; have hcD := ctx.D.hcD_pos
  have hlam1 : ctx.D.inp.lam ≤ 1 := (ctx.ht_ok.2.1.trans (min_le_left _ _)).trans (by norm_num)
  have hmomOf : ∀ st c, proc.nextCoord st = some c →
      (∑ s : Bool, P.margin c s * (if heatIsReversal (ctx.D.inp.b_ext c.1) s then (1 : ℝ) else 0) ≤ ctx.D.inp.t / ctx.D.inp.lam ^ 2) ∧
      (∀ s, ‖st.stepCoeff c s‖ ≤ heCpt ctx.D.C_in / Real.sqrt ctx.D.inp.t) ∧
      (∑ s : Bool, P.margin c s * ‖st.stepCoeff c s‖ ^ 2 ≤ heCc2 ctx.D.C_in ctx.D.inp.A_bound) := fun st c hc => by
    obtain ⟨_, _, _, _, _, _, _, _, hGcc_le, hsc_eq, _⟩ := nextCoord_eq_some_spec ctx a hc
    have hmom := (heat_prestate_coeff_moments hcD hCin hA).2.2.2.2.2.2 ht0 ctx.ht_ok.2.2.1 ctx.D.hlam_pos
      ctx.ht_ok.2.1 ctx.D.inp.ht_le_lam ctx.D.inp.htf_nn ctx.D.inp.htf_le_sq
      (ctx.D.hb_ext c.1 c.2) (ctx.D.hr_ext c.1 c.2).1 (ctx.D.hr_ext c.1 c.2).2.1 hGcc_le
    rcases hmom with ⟨_, hAhi, hpt, _, hrev, _, hcm2, _⟩
    refine ⟨hrev, fun s => ?_, ?_⟩
    · rw [hsc_eq s]
      exact (hpt s).2.2.trans (div_le_div_of_nonneg_right
        (mul_le_of_le_one_right (by positivity) hlam1) (Real.sqrt_nonneg _))
    · simp_rw [hsc_eq]
      have hU : ‖heatDefect (ctx.D.inp.b_ext c.1) ctx.D.inp.t (ctx.D.inp.r_ext c.1)
          ((recoverRich ctx a st).G_full (extInQ ctx.D c) (extInQ ctx.D c))‖ ≤ 4 * ctx.D.inp.A_bound + ctx.D.C_in := by
        unfold heatDefect
        calc ‖heatA (ctx.D.inp.b_ext c.1) ctx.D.inp.t (ctx.D.inp.r_ext c.1) *
                (recoverRich ctx a st).G_full (extInQ ctx.D c) (extInQ ctx.D c) - ctx.D.inp.r_ext c.1‖
            ≤ ‖heatA (ctx.D.inp.b_ext c.1) ctx.D.inp.t (ctx.D.inp.r_ext c.1) *
                (recoverRich ctx a st).G_full (extInQ ctx.D c) (extInQ ctx.D c)‖ + ‖ctx.D.inp.r_ext c.1‖ := norm_sub_le _ _
          _ ≤ 2 * (2 * ctx.D.inp.A_bound) + ctx.D.C_in := by
              rw [norm_mul]; exact add_le_add (mul_le_mul hAhi hGcc_le (norm_nonneg _) zero_le_two) (ctx.D.hr_ext c.1 c.2).1
          _ = 4 * ctx.D.inp.A_bound + ctx.D.C_in := by ring
      have h1 := (abs_le.mp hcm2).2
      have hA2 : ‖heatA (ctx.D.inp.b_ext c.1) ctx.D.inp.t (ctx.D.inp.r_ext c.1)‖ ^ 2 ≤ 4 := by
        nlinarith only [hAhi, norm_nonneg (heatA (ctx.D.inp.b_ext c.1) ctx.D.inp.t (ctx.D.inp.r_ext c.1))]
      have ht1 : ctx.D.inp.t ≤ 1 := ctx.ht1
      have hC2_pos : 0 < heC2 ctx.D.C_in := (heConsts_pos hcD hCin hA).2.2.1
      have h2 : heC2 ctx.D.C_in * (ctx.D.inp.t + ‖heatDefect (ctx.D.inp.b_ext c.1) ctx.D.inp.t (ctx.D.inp.r_ext c.1)
          ((recoverRich ctx a st).G_full (extInQ ctx.D c) (extInQ ctx.D c))‖) ≤
          heC2 ctx.D.C_in * (1 + 4 * ctx.D.inp.A_bound + ctx.D.C_in) :=
        mul_le_mul_of_nonneg_left (by linarith only [ht1, hU]) hC2_pos.le
      unfold heCc2 heC2 at h2 ⊢
      change (∑ s, heatProb (ctx.D.inp.b_ext c.1) ctx.D.inp.lam ctx.D.inp.t_f s *
        ‖heatCoeff ctx.D.inp.t (heatDelta (ctx.D.inp.b_ext c.1) ctx.D.inp.lam ctx.D.inp.t_f s) (ctx.D.inp.r_ext c.1)
          ((recoverRich ctx a st).G_full (extInQ ctx.D c) (extInQ ctx.D c))‖ ^ 2) ≤ _
      linarith only [h1, hA2, h2]
  refine ⟨fun st c hc => (hmomOf st c hc).1, fun st c s hc => (hmomOf st c hc).2.1 s,
    fun st c hc => (hmomOf st c hc).2.2, fun st c hc => ?_, fun st c hc => ?_⟩
  · obtain ⟨hr, _, hract, _, _, _, _, _, _, _, hhCur⟩ := nextCoord_eq_some_spec ctx a hc
    rw [hhCur]; exact hr.col_l4_le ctx hract c
  · obtain ⟨hr, _, hract, _, _, hcA, _, _, hGcc_le, _, hhCur⟩ := nextCoord_eq_some_spec ctx a hc
    have hnd : (recoverRich ctx a st).status ≠ .deadBranch := by rw [hract]; decide
    have hy := hr.y_props ctx
    rw [hhCur]
    exact heat_ward_col_norm_le ctx.D (recoverRich ctx a st).T_ext (recoverRich ctx a st).yCur
      (recoverRich ctx a st).E_cur (recoverRich ctx a st).G_full
      hy.2.1 (fun w hw => (hy.2.2 w hw).1) (hr.hinv hnd).1 (hr.hinv hnd).2.1 hcA hGcc_le

/-- Verification of Channel 4 hypotheses (Hyps 6–17): `vRow2`/`vRow4`/`vPair` nonneg, sums, jumps, and variances. -/
private lemma concrete_channel4_hyps_6_to_17 (a : HeatBranchAddr ctx.M_init ctx.M_child ctx.J_max) :
    let proc := mkConcreteHeatProc ctx a
    let P := ctx.P_ext
    let N := ctx.N
    (∀ i st, 0 ≤ concreteVRow ctx a i st) ∧
    (∀ i j st, 0 ≤ concreteVPair ctx a i j st) ∧
    (∀ i ω, ∑ k ∈ Finset.range N, concreteVRow ctx a i (proc.run k ω) ≤
      heCv2 ctx.D.c_D ctx.D.C_in ctx.D.inp.A_bound * ctx.D.inp.t ^ ((32 / 100 : ℝ) * deltaPar)) ∧
    (∀ i j ω, ∑ k ∈ Finset.range N, concreteVPair ctx a i j (proc.run k ω) ≤
      heCvp ctx.D.C_in ctx.D.inp.A_bound * ctx.D.inp.t ^ (deltaPar - 20 * betaPar)) ∧
    (∀ i k, k < N → ∀ ω c s, proc.nextCoord (proc.run k ω) = some c →
      lpNorm2 (concreteRawRow2 ctx a i (proc.run k ω) s) ≤
        heCj ctx.D.c_D ctx.D.C_in ctx.D.inp.A_bound * ctx.D.inp.t ^ (chiPar * betaPar)) ∧
    (∀ i k, k < N → ∀ ω c s, proc.nextCoord (proc.run k ω) = some c →
      lpNorm4 (concreteRawRow4 ctx a i (proc.run k ω) s) ≤
        heCj ctx.D.c_D ctx.D.C_in ctx.D.inp.A_bound * ctx.D.inp.t ^ (chiPar * betaPar)) ∧
    (∀ i j k, k < N → ∀ ω c s, proc.nextCoord (proc.run k ω) = some c →
      ‖concreteRawPair ctx a i j (proc.run k ω) s‖ ≤
        heCj ctx.D.c_D ctx.D.C_in ctx.D.inp.A_bound * ctx.D.inp.t ^ (chiPar * betaPar)) ∧
    (∀ i k, k < N → ∀ ω c, proc.nextCoord (proc.run k ω) = some c →
      ∑ s : Bool, P.margin c s * (lpNorm2 (concreteRawRow2 ctx a i (proc.run k ω) s)) ^ 2 ≤
        concreteVRow ctx a i (proc.run k ω)) ∧
    (∀ i k, k < N → ∀ ω c, proc.nextCoord (proc.run k ω) = some c →
      ∑ s : Bool, P.margin c s * (lpNorm4 (concreteRawRow4 ctx a i (proc.run k ω) s)) ^ 2 ≤
        concreteVRow ctx a i (proc.run k ω)) ∧
    (∀ i j k, k < N → ∀ ω c, proc.nextCoord (proc.run k ω) = some c →
      ∑ s : Bool, P.margin c s * ‖concreteRawPair ctx a i j (proc.run k ω) s‖ ^ 2 ≤
        concreteVPair ctx a i j (proc.run k ω)) := by
  intro proc P N
  have ht0 := ctx.D.inp.ht_pos; have ht1 := ctx.ht1; have hCin := ctx.D.hCin_ge1
  have hA := ctx.D.inp.hA_ge1; have hcD := ctx.D.hcD_pos
  have ⟨hCpt, _, _, _, hCc2, hCw, hCj, _, _, _, _, _, _, _, _⟩ := heConsts_pos hcD hCin hA
  have hH_nn : 0 ≤ ctx.H_val := Real.rpow_nonneg ht0.le _
  have hH4_pos : 0 < ctx.H_val ^ ((1 : ℝ) / 4) := Real.rpow_pos_of_pos (Real.rpow_pos_of_pos ht0 _) _
  have h1to5 := concrete_prestate_hyps_1_to_5 ctx a
  have hGcc_all : ∀ {G_cc : ℂ}, ‖G_cc‖ ≤ 2 * ctx.D.inp.A_bound →
      ∀ (c : {w // w ∈ ctx.D.extCoords}) (s : Bool),
        let cs := heatCoeff ctx.D.inp.t (heatDelta (ctx.D.inp.b_ext c.1) ctx.D.inp.lam ctx.D.inp.t_f s) (ctx.D.inp.r_ext c.1) G_cc
        ‖cs‖ ≤ heCpt ctx.D.C_in * ctx.D.inp.lam / Real.sqrt ctx.D.inp.t ∧
        (heatIsReversal (ctx.D.inp.b_ext c.1) s = false → ‖cs‖ ≤ heCpt ctx.D.C_in) := fun hG c s => by
    have hm := (heat_prestate_coeff_moments hcD hCin hA).2.2.2.2.2.2 ht0 ctx.ht_ok.2.2.1 ctx.D.hlam_pos
      ctx.ht_ok.2.1 ctx.D.inp.ht_le_lam ctx.D.inp.htf_nn ctx.D.inp.htf_le_sq
      (ctx.D.hb_ext c.1 c.2) (ctx.D.hr_ext c.1 c.2).1 (ctx.D.hr_ext c.1 c.2).2.1 hG
    exact ⟨(hm.2.2.1 s).2.2, fun hn => (hm.2.2.2.1 s hn).2⟩
  -- Helper: spatial row bound on unmasked `r.G_full` over all `A₀`
  have hsp_unmasked : ∀ {st : HeatBranchState L ctx.D} {c : {w // w ∈ ctx.D.extCoords}},
      proc.nextCoord st = some c →
      ∀ w : {u // u ∈ ctx.D.inp.Q}, w.1 ∈ ctx.D.inp.A0 →
        (1 + (torusL1Dist L w.1 c.1 : ℝ)) ^ betaPar * ‖(recoverRich ctx a st).G_full w (extInQ ctx.D c)‖ ≤ 2 * ctx.D.inp.A_bound := by
    intro st c hc w hwA
    obtain ⟨hr, _, hract, hnp, _, hcA, _, _, _, _, _⟩ := nextCoord_eq_some_spec ctx a hc
    by_cases hwK : w.1 ∈ heatNearSet ctx.D.inp
    · exact hr.hP1 (Or.inl hract) w (extInQ ctx.D c) hwK (Finset.mem_sdiff.mp c.2).1
    · have hnd : (recoverRich ctx a st).status ≠ .deadBranch := by rw [hract]; decide
      have hy := hr.y_props ctx
      have hw_notT : w.1 ∉ (recoverRich ctx a st).T_ext := fun hT => hwK (Finset.mem_sdiff.mp (hr.hT_sub hT)).1
      exact heat_sp_row_all_A0 ctx.D ctx.ht_ok _ hr.hT_sub hr.hT_card _ _ _ hy.2.1 (fun z hz => (hy.2.2 z hz).1)
        (hr.hinv hnd).1 (hr.hinv hnd).2.1 (hr.hP1 (Or.inl hract)) hcA (hr.hpiv_loc hract c hnp).1
        (Finset.mem_sdiff.mpr ⟨hwA, hw_notT⟩)
  -- Helper: `lpNorm2` and `lpNorm4` of `concreteRawRow2` / `concreteRawRow4`
  have hrow2_bd : ∀ i st c s, proc.nextCoord st = some c →
      lpNorm2 (concreteRawRow2 ctx a i st s) ≤
        if st.status = .active ∧ st.isExtra = false ∧ i.1 ∈ heatNearSet ctx.D.inp ∧ HeatBranchState.omitNearRev ctx.D i.1 c s = false then
          ‖st.stepCoeff c s * (recoverRich ctx a st).liveRow ctx i (extInQ ctx.D c)‖ *
            lpNorm2 (fun j => st.hCur (extInQ ctx.D c) j)
        else 0 := fun i st c s hc => by
    unfold concreteRawRow2; by_cases h1 : st.status = .active ∧ st.isExtra = false ∧ i.1 ∈ heatNearSet ctx.D.inp
    · rw [ite_eq_left h1, hc]; dsimp only
      by_cases h2 : HeatBranchState.omitNearRev ctx.D i.1 c s = false
      · rw [ite_eq_left h2, ite_eq_left ⟨h1.1, h1.2.1, h1.2.2, h2⟩]
        unfold lpNorm2; rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_mul (sq_nonneg _)]
        refine Real.sqrt_le_sqrt ?_; rw [Finset.mul_sum]; refine Finset.sum_le_sum fun j _ => ?_
        dsimp only; split_ifs
        · rw [norm_mul, mul_pow]
        · simp; positivity
      · rw [ite_eq_right h2, ite_eq_right (fun h => h2 h.2.2.2), lpNorm2_zero]
    · rw [ite_eq_right h1, ite_eq_right (fun h => h1 ⟨h.1, h.2.1, h.2.2.1⟩), lpNorm2_zero]
  have hrow4_bd : ∀ i st c s, proc.nextCoord st = some c →
      lpNorm4 (concreteRawRow4 ctx a i st s) ≤
        if st.status = .active ∧ st.isExtra = false ∧ i.1 ∈ heatNearSet ctx.D.inp ∧ HeatBranchState.omitNearRev ctx.D i.1 c s = false then
          ‖st.stepCoeff c s * (recoverRich ctx a st).liveRow ctx i (extInQ ctx.D c)‖ * (2 * ctx.D.inp.A_bound)
        else 0 := fun i st c s hc => by
    have hpow4_scale : ∀ v : {w // w ∈ ctx.D.inp.Q} → ℂ,
        lpNorm4 ((((ctx.H_val ^ ((1 : ℝ) / 4)) : ℝ) : ℂ)⁻¹ • v) = (ctx.H_val ^ ((1 : ℝ) / 4))⁻¹ * lpNorm4 v := fun v => by
      refine le_antisymm ?_ ?_
      · refine le_of_pow_le_pow_left₀ (by norm_num : 4 ≠ 0) (mul_nonneg (inv_nonneg.mpr hH4_pos.le) (lpNorm4_nonneg v)) ?_
        rw [lpNorm4_pow4, mul_pow, lpNorm4_pow4, Finset.mul_sum]
        refine Finset.sum_le_sum fun j _ => ?_
        simp only [Pi.smul_apply, smul_eq_mul, norm_mul, norm_inv, Complex.norm_of_nonneg hH4_pos.le, mul_pow]; exact le_rfl
      · refine le_of_pow_le_pow_left₀ (by norm_num : 4 ≠ 0) (lpNorm4_nonneg _) ?_
        rw [lpNorm4_pow4, mul_pow, lpNorm4_pow4, Finset.mul_sum]
        refine Finset.sum_le_sum fun j _ => ?_
        simp only [Pi.smul_apply, smul_eq_mul, norm_mul, norm_inv, Complex.norm_of_nonneg hH4_pos.le, mul_pow]; exact le_rfl
    unfold concreteRawRow4; rw [hpow4_scale]
    unfold concreteRawRow2; by_cases h1 : st.status = .active ∧ st.isExtra = false ∧ i.1 ∈ heatNearSet ctx.D.inp
    · rw [ite_eq_left h1, hc]; dsimp only
      by_cases h2 : HeatBranchState.omitNearRev ctx.D i.1 c s = false
      · rw [ite_eq_left h2, ite_eq_left ⟨h1.1, h1.2.1, h1.2.2, h2⟩]
        obtain ⟨hr, _, hract, _, _, _, _, _, _, _, hhCur⟩ := nextCoord_eq_some_spec ctx a hc
        have hGT := (hr.hinv (by rw [hract]; decide)).2.2
        have hcol4 : lpNorm4 (fun j => st.hCur (extInQ ctx.D c) j) ≤ 2 * ctx.D.inp.A_bound * ctx.H_val ^ ((1 : ℝ) / 4) := by
          have hsym : ∀ j, st.hCur (extInQ ctx.D c) j = st.hCur j (extInQ ctx.D c) := fun j => by
            rw [hhCur]; simp only [RichHeatState.hCur, maskActive, Matrix.smul_apply, smul_eq_mul, and_comm]
            split_ifs
            · have hsymG : (recoverRich ctx a st).G_full (extInQ ctx.D c) j = (recoverRich ctx a st).G_full j (extInQ ctx.D c) :=
                congrFun (congrFun hGT j) (extInQ ctx.D c)
              rw [hsymG]
            · rfl
          have h1' := h1to5.2.2.2.1 st c hc
          have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1' 2
          rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => by positivity), mul_pow,
            Real.sq_sqrt (Real.rpow_nonneg ht0.le _)] at hsq
          refine le_of_pow_le_pow_left₀ (by norm_num : 4 ≠ 0) (by positivity) ?_
          rw [lpNorm4_pow4, mul_pow]
          have hH : (ctx.H_val ^ ((1 : ℝ) / 4)) ^ 4 = ctx.D.inp.t ^ (1 + deltaPar) := by
            unfold HeatExecCtx.H_val; rw [← Real.rpow_natCast, ← Real.rpow_mul (Real.rpow_nonneg ht0.le _)]; norm_num
          rw [hH]; simp_rw [hsym]; refine hsq.trans_eq ?_; ring
        have hlp4 : lpNorm4 (fun j => if j ∈ Finset.univ.erase (extInQ ctx.D c) then
            st.stepCoeff c s * (recoverRich ctx a st).liveRow ctx i (extInQ ctx.D c) * st.hCur (extInQ ctx.D c) j else 0) ≤
            ‖st.stepCoeff c s * (recoverRich ctx a st).liveRow ctx i (extInQ ctx.D c)‖ * lpNorm4 (fun j => st.hCur (extInQ ctx.D c) j) := by
          refine le_of_pow_le_pow_left₀ (by norm_num : 4 ≠ 0) (mul_nonneg (norm_nonneg _) (lpNorm4_nonneg _)) ?_
          rw [lpNorm4_pow4, mul_pow, lpNorm4_pow4, Finset.mul_sum]
          refine Finset.sum_le_sum fun j _ => ?_
          split_ifs
          · rw [norm_mul, mul_pow]
          · simp; positivity
        calc (ctx.H_val ^ ((1 : ℝ) / 4))⁻¹ * lpNorm4 _
            ≤ (ctx.H_val ^ ((1 : ℝ) / 4))⁻¹ * (‖st.stepCoeff c s * (recoverRich ctx a st).liveRow ctx i (extInQ ctx.D c)‖ *
                (2 * ctx.D.inp.A_bound * ctx.H_val ^ ((1 : ℝ) / 4))) :=
              mul_le_mul_of_nonneg_left (hlp4.trans (mul_le_mul_of_nonneg_left hcol4 (norm_nonneg _))) (inv_nonneg.mpr hH4_pos.le)
          _ = ‖st.stepCoeff c s * (recoverRich ctx a st).liveRow ctx i (extInQ ctx.D c)‖ * (2 * ctx.D.inp.A_bound) := by
              field_simp [hH4_pos.ne']
      · rw [ite_eq_right h2, ite_eq_right (fun h => h2 h.2.2.2), lpNorm4_zero, mul_zero]
    · rw [ite_eq_right h1, ite_eq_right (fun h => h1 ⟨h.1, h.2.1, h.2.2.1⟩), lpNorm4_zero, mul_zero]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i st; unfold concreteVRow; split_ifs
    · cases proc.nextCoord st <;> dsimp only; exact le_rfl; positivity
    · exact le_rfl
  · intro i j st; unfold concreteVPair; split_ifs
    · cases proc.nextCoord st <;> dsimp only; exact le_rfl; positivity
    · exact le_rfl
  · -- `∑ vRow ≤ heCv2 * t^{0.32 δ}`
    intro i ω
    by_cases hiK : i.1 ∈ heatNearSet ctx.D.inp
    · have hsum_eq : ∑ k ∈ Finset.range N, concreteVRow ctx a i (proc.run k ω) =
          heCc2 ctx.D.C_in ctx.D.inp.A_bound * (max (heCw ctx.D.c_D ctx.D.inp.A_bound) (2 * ctx.D.inp.A_bound)) ^ 2 *
            ∑ k ∈ primSteps ctx a ω, match (richRun ctx a k ω).nextPivot with
              | none => (0 : ℝ) | some c => ‖(richRun ctx a k ω).liveRow ctx i (extInQ ctx.D c)‖ ^ 2 := by
        rw [Finset.mul_sum, primSteps, Finset.sum_filter]
        refine Finset.sum_congr rfl fun k _ => ?_
        unfold concreteVRow; rw [concreteProc_run_eq_proj]
        change (if (richRun ctx a k ω).status = .active ∧ (richRun ctx a k ω).isExtra = false ∧ i.1 ∈ heatNearSet ctx.D.inp then _ else 0) = _
        by_cases h1 : (richRun ctx a k ω).status = .active ∧ (richRun ctx a k ω).isExtra = false
        · rw [ite_eq_left ⟨h1.1, h1.2, hiK⟩, ite_eq_left h1, ← concreteProc_run_eq_proj,
            concreteProc_nextCoord_eq, concreteProc_run_eq_proj, ite_eq_left h1.1, recoverRich_proj_eq ctx a k ω h1.1]
          cases (richRun ctx a k ω).nextPivot <;> simp
        · rw [ite_eq_right (fun h => h1 ⟨h.1, h.2.1⟩), ite_eq_right h1]
      rw [hsum_eq]
      have hsq : ∑ k ∈ primSteps ctx a ω, (match (richRun ctx a k ω).nextPivot with
            | none => (0 : ℝ) | some c => ‖(richRun ctx a k ω).liveRow ctx i (extInQ ctx.D c)‖ ^ 2) ≤
          (2 * ctx.D.inp.A_bound) ^ 2 * ctx.D.inp.t ^ ((32 / 100 : ℝ) * deltaPar) := by
        convert (richRun_liveRow_sums_le ctx a ω i hiK).2 using 1
        refine Finset.sum_congr rfl fun k _ => ?_
        dsimp only; cases (richRun ctx a k ω).nextPivot <;> simp
      calc _ ≤ heCc2 ctx.D.C_in ctx.D.inp.A_bound * (max (heCw ctx.D.c_D ctx.D.inp.A_bound) (2 * ctx.D.inp.A_bound)) ^ 2 *
              ((2 * ctx.D.inp.A_bound) ^ 2 * ctx.D.inp.t ^ ((32 / 100 : ℝ) * deltaPar)) :=
            mul_le_mul_of_nonneg_left hsq (by positivity)
        _ ≤ heCv2 ctx.D.c_D ctx.D.C_in ctx.D.inp.A_bound * ctx.D.inp.t ^ ((32 / 100 : ℝ) * deltaPar) := by
            unfold heCv2; rw [← mul_assoc]; refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg ht0.le _)
            exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    · have h0 : ∀ k ∈ Finset.range N, concreteVRow ctx a i (proc.run k ω) = 0 := fun k _ => by
        unfold concreteVRow; rw [ite_eq_right (fun h => hiK h.2.2)]
      rw [Finset.sum_eq_zero h0]; have := (heConsts_pos hcD hCin hA).2.2.2.2.2.2.2.1; positivity
  · -- `∑ vPair ≤ heCvp * t^{δ - 20 β}`
    intro i j ω
    by_cases hij : i.1 ∈ heatNearSet ctx.D.inp ∧ j.1 ∈ heatNearSet ctx.D.inp
    · have hsum_eq : ∑ k ∈ Finset.range N, concreteVPair ctx a i j (proc.run k ω) =
          heCc2 ctx.D.C_in ctx.D.inp.A_bound * (1 + (torusL1Dist L i.1 j.1 : ℝ)) ^ (2 * betaPar) * (ctx.D.inp.t)⁻¹ *
            ∑ k ∈ primSteps ctx a ω, match (richRun ctx a k ω).nextPivot with
              | none => (0 : ℝ)
              | some c => ‖(richRun ctx a k ω).liveRow ctx i (extInQ ctx.D c)‖ ^ 2 *
                  ‖(richRun ctx a k ω).liveRow ctx j (extInQ ctx.D c)‖ ^ 2 := by
        rw [Finset.mul_sum, primSteps, Finset.sum_filter]
        refine Finset.sum_congr rfl fun k _ => ?_
        unfold concreteVPair; rw [concreteProc_run_eq_proj]
        change (if (richRun ctx a k ω).status = .active ∧ (richRun ctx a k ω).isExtra = false ∧
            i.1 ∈ heatNearSet ctx.D.inp ∧ j.1 ∈ heatNearSet ctx.D.inp then _ else 0) = _
        by_cases h1 : (richRun ctx a k ω).status = .active ∧ (richRun ctx a k ω).isExtra = false
        · rw [ite_eq_left ⟨h1.1, h1.2, hij.1, hij.2⟩, ite_eq_left h1, ← concreteProc_run_eq_proj,
            concreteProc_nextCoord_eq, concreteProc_run_eq_proj, ite_eq_left h1.1, recoverRich_proj_eq ctx a k ω h1.1]
          cases (richRun ctx a k ω).nextPivot <;> simp [mul_assoc]
        · rw [ite_eq_right (fun h => h1 ⟨h.1, h.2.1⟩), ite_eq_right h1]
      rw [hsum_eq]
      have hw : (1 + (torusL1Dist L i.1 j.1 : ℝ)) ^ (2 * betaPar) ≤ 4 * ctx.D.inp.t ^ (-20 * betaPar) := by
        have h1 : 1 + (torusL1Dist L i.1 j.1 : ℝ) ≤ 2 * ctx.D.inp.t ^ (-10 : ℝ) := by
          have hd := ctx.D.hQ_diam i.1 i.2 j.1 j.2
          have hge1 : (1 : ℝ) ≤ ctx.D.inp.t ^ (-10 : ℝ) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos ht0 ht1 (by norm_num)
          linarith only [hd, hge1]
        have h2 := Real.rpow_le_rpow (by linarith [Nat.cast_nonneg (α := ℝ) (torusL1Dist L i.1 j.1)]) h1 (by unfold betaPar; norm_num : (0 : ℝ) ≤ 2 * betaPar)
        rw [Real.mul_rpow zero_le_two (Real.rpow_nonneg ht0.le _), ← Real.rpow_mul ht0.le,
          show (-10 : ℝ) * (2 * betaPar) = -20 * betaPar by ring] at h2
        have h2b : (2 : ℝ) ^ (2 * betaPar) ≤ 4 :=
          (Real.rpow_le_rpow_of_exponent_le one_le_two (by unfold betaPar; norm_num : 2 * betaPar ≤ 2)).trans (by norm_num)
        exact h2.trans (mul_le_mul_of_nonneg_right h2b (Real.rpow_nonneg ht0.le _))
      have hcs : ∑ k ∈ primSteps ctx a ω, (match (richRun ctx a k ω).nextPivot with
            | none => (0 : ℝ)
            | some c => ‖(richRun ctx a k ω).liveRow ctx i (extInQ ctx.D c)‖ ^ 2 *
                ‖(richRun ctx a k ω).liveRow ctx j (extInQ ctx.D c)‖ ^ 2) ≤
          (2 * ctx.D.inp.A_bound) ^ 4 * ctx.H_val := by
        let fi : ℕ → ℝ := fun k => match (richRun ctx a k ω).nextPivot with
          | none => 0 | some c => ‖(richRun ctx a k ω).liveRow ctx i (extInQ ctx.D c)‖ ^ 2
        let fj : ℕ → ℝ := fun k => match (richRun ctx a k ω).nextPivot with
          | none => 0 | some c => ‖(richRun ctx a k ω).liveRow ctx j (extInQ ctx.D c)‖ ^ 2
        have heq : ∀ k, (match (richRun ctx a k ω).nextPivot with
            | none => (0 : ℝ)
            | some c => ‖(richRun ctx a k ω).liveRow ctx i (extInQ ctx.D c)‖ ^ 2 *
                ‖(richRun ctx a k ω).liveRow ctx j (extInQ ctx.D c)‖ ^ 2) = fi k * fj k := fun k => by
          dsimp only [fi, fj]; cases (richRun ctx a k ω).nextPivot <;> simp
        simp_rw [heq]
        have hsq := real_sum_mul_sq_le (primSteps ctx a ω) fi fj
        have hfi : ∑ k ∈ primSteps ctx a ω, (fi k) ^ 2 ≤ (2 * ctx.D.inp.A_bound) ^ 4 * ctx.H_val := by
          convert (richRun_liveRow_sums_le ctx a ω i hij.1).1 using 1
          refine Finset.sum_congr rfl fun k _ => ?_; dsimp only [fi]; cases (richRun ctx a k ω).nextPivot <;> simp; ring
        have hfj : ∑ k ∈ primSteps ctx a ω, (fj k) ^ 2 ≤ (2 * ctx.D.inp.A_bound) ^ 4 * ctx.H_val := by
          convert (richRun_liveRow_sums_le ctx a ω j hij.2).1 using 1
          refine Finset.sum_congr rfl fun k _ => ?_; dsimp only [fj]; cases (richRun ctx a k ω).nextPivot <;> simp; ring
        have hprod := hsq.trans (mul_le_mul hfi hfj (Finset.sum_nonneg fun _ _ => sq_nonneg _)
          (mul_nonneg (by positivity) hH_nn))
        rw [← sq] at hprod
        exact le_of_sq_le_sq hprod (mul_nonneg (by positivity) hH_nn)
      calc _ ≤ heCc2 ctx.D.C_in ctx.D.inp.A_bound * (4 * ctx.D.inp.t ^ (-20 * betaPar)) * (ctx.D.inp.t)⁻¹ *
              ((2 * ctx.D.inp.A_bound) ^ 4 * ctx.H_val) :=
            mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hw hCc2.le) (inv_nonneg.mpr ht0.le))
              hcs (Finset.sum_nonneg fun k _ => by cases (richRun ctx a k ω).nextPivot <;> positivity) (by positivity)
        _ = 4 * heCc2 ctx.D.C_in ctx.D.inp.A_bound * (2 * ctx.D.inp.A_bound) ^ 4 *
              ctx.D.inp.t ^ (deltaPar - 20 * betaPar) := by
            unfold HeatExecCtx.H_val
            have hpow : ctx.D.inp.t ^ (-20 * betaPar) * ctx.D.inp.t⁻¹ * ctx.D.inp.t ^ (1 + deltaPar) =
                ctx.D.inp.t ^ (deltaPar - 20 * betaPar) := by
              rw [← Real.rpow_neg_one, ← Real.rpow_add ht0, ← Real.rpow_add ht0]; congr 1; ring
            calc _ = 4 * heCc2 ctx.D.C_in ctx.D.inp.A_bound * (2 * ctx.D.inp.A_bound) ^ 4 *
                    (ctx.D.inp.t ^ (-20 * betaPar) * ctx.D.inp.t⁻¹ * ctx.D.inp.t ^ (1 + deltaPar)) := by ring
              _ = _ := by rw [hpow]
        _ ≤ heCvp ctx.D.C_in ctx.D.inp.A_bound * ctx.D.inp.t ^ (deltaPar - 20 * betaPar) := by
            unfold heCvp; refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg ht0.le _)
            exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    · have h0 : ∀ k ∈ Finset.range N, concreteVPair ctx a i j (proc.run k ω) = 0 := fun k _ => by
        unfold concreteVPair; rw [ite_eq_right (fun h => hij ⟨h.2.2.1, h.2.2.2⟩)]
      rw [Finset.sum_eq_zero h0]; have := (heConsts_pos hcD hCin hA).2.2.2.2.2.2.2.2.1; positivity
  · -- Jump `rawRow2`
    intro i k _ ω c s hc
    refine (hrow2_bd i (proc.run k ω) c s hc).trans ?_
    split_ifs with hcond
    · obtain ⟨_, _, _, _, _, hcA, _, _, hGcc_le, hsc_eq, _⟩ := nextCoord_eq_some_spec ctx a hc
      have hom := (heat_omit_step_bound ctx.D ctx.ht_ok hGcc_all hGcc_le (hsp_unmasked hc) s).1
        i (Finset.mem_filter.mp hcond.2.2.1).1 hcond.2.2.2
      have hlive_eq : (recoverRich ctx a (proc.run k ω)).liveRow ctx i (extInQ ctx.D c) =
          ((Real.sqrt ctx.D.inp.t : ℂ) • (recoverRich ctx a (proc.run k ω)).G_full) i (extInQ ctx.D c) := by
        simp [RichHeatState.liveRow, extInQ, hcA]
      rw [hsc_eq s, hlive_eq]
      have hw := (h1to5.2.2.2.2 (proc.run k ω) c hc).2
      calc ‖_‖ * lpNorm2 _ ≤ (2 * ctx.D.inp.A_bound * heCpt ctx.D.C_in * ctx.D.inp.t ^ (chiPar * betaPar)) *
              heCw ctx.D.c_D ctx.D.inp.A_bound := mul_le_mul hom hw (lpNorm2_nonneg _) (by positivity)
        _ ≤ heCj ctx.D.c_D ctx.D.C_in ctx.D.inp.A_bound * ctx.D.inp.t ^ (chiPar * betaPar) := by
            unfold heCj
            have h1 : 2 * ctx.D.inp.A_bound * heCpt ctx.D.C_in * heCw ctx.D.c_D ctx.D.inp.A_bound ≤
                8 * (2 * ctx.D.inp.A_bound) ^ 2 * heCpt ctx.D.C_in * max (heCw ctx.D.c_D ctx.D.inp.A_bound) (2 * ctx.D.inp.A_bound) :=
              mul_le_mul (mul_le_mul_of_nonneg_right (by nlinarith only [hA]) hCpt.le) (le_max_left _ _) hCw.le (by positivity)
            nlinarith only [h1, Real.rpow_nonneg ht0.le (chiPar * betaPar)]
    · positivity
  · -- Jump `rawRow4`
    intro i k _ ω c s hc
    refine (hrow4_bd i (proc.run k ω) c s hc).trans ?_
    split_ifs with hcond
    · obtain ⟨_, _, _, _, _, hcA, _, _, hGcc_le, hsc_eq, _⟩ := nextCoord_eq_some_spec ctx a hc
      have hom := (heat_omit_step_bound ctx.D ctx.ht_ok hGcc_all hGcc_le (hsp_unmasked hc) s).1
        i (Finset.mem_filter.mp hcond.2.2.1).1 hcond.2.2.2
      have hlive_eq : (recoverRich ctx a (proc.run k ω)).liveRow ctx i (extInQ ctx.D c) =
          ((Real.sqrt ctx.D.inp.t : ℂ) • (recoverRich ctx a (proc.run k ω)).G_full) i (extInQ ctx.D c) := by
        simp [RichHeatState.liveRow, extInQ, hcA]
      rw [hsc_eq s, hlive_eq]
      calc ‖_‖ * (2 * ctx.D.inp.A_bound) ≤ (2 * ctx.D.inp.A_bound * heCpt ctx.D.C_in * ctx.D.inp.t ^ (chiPar * betaPar)) *
              (2 * ctx.D.inp.A_bound) := mul_le_mul_of_nonneg_right hom (by positivity)
        _ ≤ heCj ctx.D.c_D ctx.D.C_in ctx.D.inp.A_bound * ctx.D.inp.t ^ (chiPar * betaPar) := by
            unfold heCj
            have h1 : 2 * ctx.D.inp.A_bound * heCpt ctx.D.C_in * (2 * ctx.D.inp.A_bound) ≤
                8 * (2 * ctx.D.inp.A_bound) ^ 2 * heCpt ctx.D.C_in * max (heCw ctx.D.c_D ctx.D.inp.A_bound) (2 * ctx.D.inp.A_bound) :=
              mul_le_mul (mul_le_mul_of_nonneg_right (by nlinarith only [hA]) hCpt.le) (le_max_right _ _) (by positivity) (by positivity)
            nlinarith only [h1, Real.rpow_nonneg ht0.le (chiPar * betaPar)]
    · positivity
  · -- Jump `rawPair`
    intro i j k _ ω c s hc
    unfold concreteRawPair; split_ifs with h1
    · rw [hc]; dsimp only
      by_cases h2' : HeatBranchState.omitNearRev ctx.D i.1 c s = false ∧ HeatBranchState.omitNearRev ctx.D j.1 c s = false
      · rw [ite_eq_left h2']
        obtain ⟨_, _, _, _, _, hcA, _, _, hGcc_le, hsc_eq, _⟩ := nextCoord_eq_some_spec ctx a hc
        have hom := (heat_omit_step_bound ctx.D ctx.ht_ok hGcc_all hGcc_le (hsp_unmasked hc) s).2
          i j (Finset.mem_filter.mp h1.2.2.1).1 (Finset.mem_filter.mp h1.2.2.2).1 h2'.1 h2'.2
        have hlive_eq : ∀ w : {u // u ∈ ctx.D.inp.Q}, (recoverRich ctx a (proc.run k ω)).liveRow ctx w (extInQ ctx.D c) =
            ((Real.sqrt ctx.D.inp.t : ℂ) • (recoverRich ctx a (proc.run k ω)).G_full) w (extInQ ctx.D c) := fun w => by
          simp [RichHeatState.liveRow, extInQ, hcA]
        rw [hsc_eq s, hlive_eq i, hlive_eq j, norm_mul, norm_mul, norm_mul, norm_div,
          Complex.norm_of_nonneg (Real.rpow_nonneg (by positivity) _),
          Complex.norm_of_nonneg (Real.sqrt_nonneg _)]
        refine hom.trans ?_; unfold heCj
        have hm : 1 ≤ max (heCw ctx.D.c_D ctx.D.inp.A_bound) (2 * ctx.D.inp.A_bound) :=
          le_trans (by linarith only [hA]) (le_max_right _ _)
        nlinarith only [hm, mul_nonneg (mul_nonneg (by positivity : 0 ≤ 8 * (2 * ctx.D.inp.A_bound) ^ 2) hCpt.le)
          (Real.rpow_nonneg ht0.le (chiPar * betaPar))]
      · rw [ite_eq_right h2', norm_zero]; positivity
    · rw [norm_zero]; positivity
  · -- Variance `rawRow2`
    intro i k _ ω c hc
    unfold concreteVRow
    by_cases h1 : (proc.run k ω).status = .active ∧ (proc.run k ω).isExtra = false ∧ i.1 ∈ heatNearSet ctx.D.inp
    · rw [ite_eq_left h1, hc]; dsimp only
      have hw := (h1to5.2.2.2.2 (proc.run k ω) c hc).2.trans (le_max_left _ (2 * ctx.D.inp.A_bound))
      have hterm : ∀ s : Bool, (lpNorm2 (concreteRawRow2 ctx a i (proc.run k ω) s)) ^ 2 ≤
          ‖(proc.run k ω).stepCoeff c s‖ ^ 2 *
            ((max (heCw ctx.D.c_D ctx.D.inp.A_bound) (2 * ctx.D.inp.A_bound)) ^ 2 *
              ‖(recoverRich ctx a (proc.run k ω)).liveRow ctx i (extInQ ctx.D c)‖ ^ 2) := fun s => by
        have hb := hrow2_bd i (proc.run k ω) c s hc
        split_ifs at hb with hcond
        · have hb' := hb.trans (mul_le_mul_of_nonneg_left hw (norm_nonneg _))
          have hsq := pow_le_pow_left₀ (lpNorm2_nonneg _) hb' 2
          rw [norm_mul, mul_pow, mul_pow] at hsq; linarith only [hsq]
        · rw [le_antisymm hb (lpNorm2_nonneg _), zero_pow two_ne_zero]; positivity
      calc ∑ s : Bool, P.margin c s * (lpNorm2 (concreteRawRow2 ctx a i (proc.run k ω) s)) ^ 2
          ≤ ∑ s : Bool, P.margin c s * (‖(proc.run k ω).stepCoeff c s‖ ^ 2 *
              ((max (heCw ctx.D.c_D ctx.D.inp.A_bound) (2 * ctx.D.inp.A_bound)) ^ 2 *
                ‖(recoverRich ctx a (proc.run k ω)).liveRow ctx i (extInQ ctx.D c)‖ ^ 2)) :=
            Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (hterm s) (P.margin_nonneg c s)
        _ = (∑ s : Bool, P.margin c s * ‖(proc.run k ω).stepCoeff c s‖ ^ 2) *
              ((max (heCw ctx.D.c_D ctx.D.inp.A_bound) (2 * ctx.D.inp.A_bound)) ^ 2 *
                ‖(recoverRich ctx a (proc.run k ω)).liveRow ctx i (extInQ ctx.D c)‖ ^ 2) := by
            rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by ring
        _ ≤ heCc2 ctx.D.C_in ctx.D.inp.A_bound *
              ((max (heCw ctx.D.c_D ctx.D.inp.A_bound) (2 * ctx.D.inp.A_bound)) ^ 2 *
                ‖(recoverRich ctx a (proc.run k ω)).liveRow ctx i (extInQ ctx.D c)‖ ^ 2) :=
            mul_le_mul_of_nonneg_right (h1to5.2.2.1 (proc.run k ω) c hc) (by positivity)
        _ = _ := by ring
    · rw [ite_eq_right h1]
      refine le_of_eq (Finset.sum_eq_zero fun s _ => ?_)
      have h0 : concreteRawRow2 ctx a i (proc.run k ω) s = 0 := by unfold concreteRawRow2; rw [ite_eq_right h1]
      rw [h0, lpNorm2_zero]; ring
  · -- Variance `rawRow4`
    intro i k _ ω c hc
    unfold concreteVRow
    by_cases h1 : (proc.run k ω).status = .active ∧ (proc.run k ω).isExtra = false ∧ i.1 ∈ heatNearSet ctx.D.inp
    · rw [ite_eq_left h1, hc]; dsimp only
      have hw : 2 * ctx.D.inp.A_bound ≤ max (heCw ctx.D.c_D ctx.D.inp.A_bound) (2 * ctx.D.inp.A_bound) := le_max_right _ _
      have hterm : ∀ s : Bool, (lpNorm4 (concreteRawRow4 ctx a i (proc.run k ω) s)) ^ 2 ≤
          ‖(proc.run k ω).stepCoeff c s‖ ^ 2 *
            ((max (heCw ctx.D.c_D ctx.D.inp.A_bound) (2 * ctx.D.inp.A_bound)) ^ 2 *
              ‖(recoverRich ctx a (proc.run k ω)).liveRow ctx i (extInQ ctx.D c)‖ ^ 2) := fun s => by
        have hb := hrow4_bd i (proc.run k ω) c s hc
        split_ifs at hb with hcond
        · have hb' := hb.trans (mul_le_mul_of_nonneg_left hw (norm_nonneg _))
          have hsq := pow_le_pow_left₀ (lpNorm4_nonneg _) hb' 2
          rw [norm_mul, mul_pow, mul_pow] at hsq; linarith only [hsq]
        · rw [le_antisymm hb (lpNorm4_nonneg _), zero_pow two_ne_zero]; positivity
      calc ∑ s : Bool, P.margin c s * (lpNorm4 (concreteRawRow4 ctx a i (proc.run k ω) s)) ^ 2
          ≤ ∑ s : Bool, P.margin c s * (‖(proc.run k ω).stepCoeff c s‖ ^ 2 *
              ((max (heCw ctx.D.c_D ctx.D.inp.A_bound) (2 * ctx.D.inp.A_bound)) ^ 2 *
                ‖(recoverRich ctx a (proc.run k ω)).liveRow ctx i (extInQ ctx.D c)‖ ^ 2)) :=
            Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (hterm s) (P.margin_nonneg c s)
        _ = (∑ s : Bool, P.margin c s * ‖(proc.run k ω).stepCoeff c s‖ ^ 2) *
              ((max (heCw ctx.D.c_D ctx.D.inp.A_bound) (2 * ctx.D.inp.A_bound)) ^ 2 *
                ‖(recoverRich ctx a (proc.run k ω)).liveRow ctx i (extInQ ctx.D c)‖ ^ 2) := by
            rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by ring
        _ ≤ heCc2 ctx.D.C_in ctx.D.inp.A_bound *
              ((max (heCw ctx.D.c_D ctx.D.inp.A_bound) (2 * ctx.D.inp.A_bound)) ^ 2 *
                ‖(recoverRich ctx a (proc.run k ω)).liveRow ctx i (extInQ ctx.D c)‖ ^ 2) :=
            mul_le_mul_of_nonneg_right (h1to5.2.2.1 (proc.run k ω) c hc) (by positivity)
        _ = _ := by ring
    · rw [ite_eq_right h1]
      refine le_of_eq (Finset.sum_eq_zero fun s _ => ?_)
      have h0 : concreteRawRow4 ctx a i (proc.run k ω) s = 0 := by unfold concreteRawRow4 concreteRawRow2; rw [ite_eq_right h1, smul_zero]
      rw [h0, lpNorm4_zero]; ring
  · -- Variance `rawPair`
    intro i j k _ ω c hc
    unfold concreteVPair
    by_cases h1 : (proc.run k ω).status = .active ∧ (proc.run k ω).isExtra = false ∧
        i.1 ∈ heatNearSet ctx.D.inp ∧ j.1 ∈ heatNearSet ctx.D.inp
    · rw [ite_eq_left h1, hc]; dsimp only
      have hwsq : ((1 + (torusL1Dist L i.1 j.1 : ℝ)) ^ betaPar) ^ 2 = (1 + (torusL1Dist L i.1 j.1 : ℝ)) ^ (2 * betaPar) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; congr 1; push_cast; ring
      have hterm : ∀ s : Bool, ‖concreteRawPair ctx a i j (proc.run k ω) s‖ ^ 2 ≤
          ‖(proc.run k ω).stepCoeff c s‖ ^ 2 *
            ((1 + (torusL1Dist L i.1 j.1 : ℝ)) ^ (2 * betaPar) * ctx.D.inp.t⁻¹ *
              ‖(recoverRich ctx a (proc.run k ω)).liveRow ctx i (extInQ ctx.D c)‖ ^ 2 *
              ‖(recoverRich ctx a (proc.run k ω)).liveRow ctx j (extInQ ctx.D c)‖ ^ 2) := fun s => by
        unfold concreteRawPair; rw [ite_eq_left h1, hc]; dsimp only
        split_ifs
        · rw [norm_mul, norm_mul, norm_mul, norm_div, Complex.norm_of_nonneg (Real.rpow_nonneg (by positivity) _),
            Complex.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, mul_pow, mul_pow, div_pow, Real.sq_sqrt ht0.le, hwsq, div_eq_mul_inv]
          linarith
        · rw [norm_zero, zero_pow two_ne_zero]; positivity
      calc ∑ s : Bool, P.margin c s * ‖concreteRawPair ctx a i j (proc.run k ω) s‖ ^ 2
          ≤ ∑ s : Bool, P.margin c s * (‖(proc.run k ω).stepCoeff c s‖ ^ 2 *
              ((1 + (torusL1Dist L i.1 j.1 : ℝ)) ^ (2 * betaPar) * ctx.D.inp.t⁻¹ *
                ‖(recoverRich ctx a (proc.run k ω)).liveRow ctx i (extInQ ctx.D c)‖ ^ 2 *
                ‖(recoverRich ctx a (proc.run k ω)).liveRow ctx j (extInQ ctx.D c)‖ ^ 2)) :=
            Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (hterm s) (P.margin_nonneg c s)
        _ = (∑ s : Bool, P.margin c s * ‖(proc.run k ω).stepCoeff c s‖ ^ 2) *
              ((1 + (torusL1Dist L i.1 j.1 : ℝ)) ^ (2 * betaPar) * ctx.D.inp.t⁻¹ *
                ‖(recoverRich ctx a (proc.run k ω)).liveRow ctx i (extInQ ctx.D c)‖ ^ 2 *
                ‖(recoverRich ctx a (proc.run k ω)).liveRow ctx j (extInQ ctx.D c)‖ ^ 2) := by
            rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by ring
        _ ≤ heCc2 ctx.D.C_in ctx.D.inp.A_bound *
              ((1 + (torusL1Dist L i.1 j.1 : ℝ)) ^ (2 * betaPar) * ctx.D.inp.t⁻¹ *
                ‖(recoverRich ctx a (proc.run k ω)).liveRow ctx i (extInQ ctx.D c)‖ ^ 2 *
                ‖(recoverRich ctx a (proc.run k ω)).liveRow ctx j (extInQ ctx.D c)‖ ^ 2) :=
            mul_le_mul_of_nonneg_right (h1to5.2.2.1 (proc.run k ω) c hc) (by positivity)
        _ = _ := by ring
    · rw [ite_eq_right h1]
      refine le_of_eq (Finset.sum_eq_zero fun s _ => ?_)
      have h0 : concreteRawPair ctx a i j (proc.run k ω) s = 0 := by unfold concreteRawPair; rw [ite_eq_right h1]
      rw [h0, norm_zero]; ring

/-- Helper: invokes `heat_single_step_package` cleanly on any active state `r` with `nextPivot = some c`. -/
lemma concrete_step_package_at (a : HeatBranchAddr ctx.M_init ctx.M_child ctx.J_max)
    {k : ℕ} {ω : {x // x ∈ ctx.D.extCoords} → Bool} {c : {w // w ∈ ctx.D.extCoords}}
    (hact : (richRun ctx a k ω).status = .active) (hc : (richRun ctx a k ω).nextPivot = some c) :
    let r := richRun ctx a k ω
    let P := ctx.P_ext
    let T' := (insert c r.readSet).image Subtype.val
    let y' : Bool → Torus3D L → ℂ := fun s => Function.update r.yCur c.1
      (((if s then heatTargetMag ctx.D.inp.lam ctx.D.inp.t_f else -heatTargetMag ctx.D.inp.lam ctx.D.inp.t_f : ℝ) : ℂ))
    let G' : Bool → Matrix {w // w ∈ ctx.D.inp.Q} {w // w ∈ ctx.D.inp.Q} ℂ := fun s =>
      heatUpdatedG r.G_full (extInQ ctx.D c)
        (heatXi ctx.D.inp.t (heatDelta (ctx.D.inp.b_ext c.1) ctx.D.inp.lam ctx.D.inp.t_f s) (ctx.D.inp.r_ext c.1))
    let mOld := ctx.safeRowScore r.T_ext r.yCur r.G_full r.beta (r.rho0 * r.tau)
    let mNew : Bool → {w // w ∈ ctx.D.inp.Q} → ℝ := fun s => ctx.safeRowScore T' (y' s) (G' s) r.beta (r.rho0 * r.tau)
    let Uc := heatDefect (ctx.D.inp.b_ext c.1) ctx.D.inp.t (ctx.D.inp.r_ext c.1) (r.G_full (extInQ ctx.D c) (extInQ ctx.D c))
    (∀ s i, i.1 ∈ ctx.D.inp.A0 \ (ctx.D.inp.B ∪ T') → HeatBranchState.omitNearRev ctx.D i.1 c s = false →
      |mNew s i - mOld i| / ctx.l ≤ heCsj ctx.D.c_D ctx.D.C_in ctx.D.inp.A_bound * ctx.D.inp.t ^ (chiPar * betaPar)) ∧
    (∀ s i, i.1 ∈ ctx.D.inp.A0 \ (ctx.D.inp.B ∪ T') →
      |mNew s i - mOld i| / ctx.l ≤ heCsj ctx.D.c_D ctx.D.C_in ctx.D.inp.A_bound * (ctx.D.inp.lam + ctx.l / ctx.D.inp.t)) ∧
    (∀ s i, i.1 ∈ ctx.D.inp.A0 \ (ctx.D.inp.B ∪ T') → heatIsReversal (ctx.D.inp.b_ext c.1) s = false →
      |mNew s i - mOld i| / ctx.l ≤ heCsj ctx.D.c_D ctx.D.C_in ctx.D.inp.A_bound * (Real.sqrt ctx.D.inp.t + ctx.l / Real.sqrt ctx.D.inp.t)) ∧
    (∀ i, i.1 ∈ ctx.D.inp.A0 \ (ctx.D.inp.B ∪ T') →
      ∑ s : Bool, P.margin c s * ((mNew s i - mOld i) / ctx.l) ^ 2 ≤
        (heCsv2 ctx.D.c_D ctx.D.C_in ctx.D.inp.A_bound / ((2 * ctx.D.inp.A_bound) ^ 2 + 2)) *
          (‖r.hCur ctx i (extInQ ctx.D c)‖ ^ 2 + ctx.l ^ 2 / ctx.D.inp.t)) ∧
    (∀ i, i.1 ∈ ctx.D.inp.A0 \ (ctx.D.inp.B ∪ T') →
      |∑ s : Bool, P.margin c s * ((mNew s i - mOld i) / ctx.l)| ≤
        heCsm ctx.D.c_D ctx.D.C_in ctx.D.inp.A_bound *
          (Real.sqrt ctx.D.inp.t * (‖Uc‖ + ctx.D.inp.t) * ‖r.hCur ctx i (extInQ ctx.D c)‖ +
            ‖r.hCur ctx i (extInQ ctx.D c)‖ ^ 2 +
            ctx.l * (‖Uc‖ + ctx.D.inp.t ^ (-nuPar) * ctx.D.inp.t) +
            ctx.l * ‖r.hCur ctx i (extInQ ctx.D c)‖ / Real.sqrt ctx.D.inp.t + ctx.l ^ 2 / ctx.D.inp.t)) ∧
    (r.isExtra = false →
      ∑ s : Bool, P.margin c s * (ctx.safeScorePhi T' (y' s) (G' s) r.beta (r.rho0 * r.tau) -
        ctx.safeScorePhi r.T_ext r.yCur r.G_full r.beta (r.rho0 * r.tau)) ≤
      -(ctx.l ^ 2) + heClin2 ctx.D.c_D ctx.D.C_in ctx.D.inp.A_bound * ctx.l ^ 2 *
        ctx.D.inp.t ^ (-(14 / 1000 : ℝ) * deltaPar) * (‖Uc‖ + ctx.D.inp.t)) ∧
    (∑ s : Bool, P.margin c s * (ctx.safeScorePhi T' (y' s) (G' s) r.beta (r.rho0 * r.tau) -
        ctx.safeScorePhi r.T_ext r.yCur r.G_full r.beta (r.rho0 * r.tau)) ≤
      (3 + heClin2 ctx.D.c_D ctx.D.C_in ctx.D.inp.A_bound * (‖Uc‖ + ctx.D.inp.t)) *
        ctx.l ^ 2 * ctx.D.inp.t ^ (-(14 / 1000 : ℝ) * deltaPar)) := by
  intro r P T' y' G' mOld mNew Uc
  let R_Q := qFilter ctx.D.inp.Q (ctx.D.inp.A0 \ (ctx.D.inp.B ∪ r.T_ext))
  let B_Q := qFilter ctx.D.inp.Q ctx.D.inp.B
  have hr := richRun_invariant ctx a k ω
  have hnd : r.status ≠ .deadBranch := by rw [hact]; decide
  have hy := hr.y_props ctx
  have hcnot : c ∉ r.readSet := ((richRun_basic ctx a k ω).1 c hc).2
  have hcnotT : c.1 ∉ r.T_ext := fun hT => by
    rcases Finset.mem_image.mp hT with ⟨w, hw, hweq⟩
    have hcw : c = w := Subtype.ext hweq.symm; rw [← hcw] at hw; exact hcnot hw
  have hcA : c.1 ∈ ctx.D.inp.A0 \ r.T_ext :=
    Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp (Finset.mem_sdiff.mp c.2).1).1, hcnotT⟩
  have hyc : r.yCur c.1 = (ctx.D.inp.b_ext c.1 : ℂ) - (ctx.D.inp.t : ℂ) * ctx.D.inp.r_ext c.1 := by
    rw [hr.hy_out c.1 hcnotT]; exact (ctx.D.hr_ext c.1 c.2).2.2
  have hM := hr.regMat_posDef ctx hnd
  have hαCG : (r.rho0 * r.tau) * (ctx.D.inp.t ^ (5500 : ℕ) / r.rho0) ≤ ctx.D.inp.t ^ (5500 : ℕ) := by
    have hτ1 : r.tau ≤ 1 := hr.hparams.2.2.2.2.2.trans (by
      cases hlev : r.level with
      | zero => simp [scheduleTau]
      | succ m =>
        rw [scheduleTau_eq_pow ctx.D.inp.t (m + 1) (Nat.succ_pos m)]
        exact pow_le_one₀ ctx.D.inp.ht_pos.le ctx.ht1)
    rw [show (r.rho0 * r.tau) * (ctx.D.inp.t ^ (5500 : ℕ) / r.rho0) = r.tau * ctx.D.inp.t ^ (5500 : ℕ) by
      have hr0 : r.rho0 ≠ 0 := hr.hparams.1.ne'
      rw [div_eq_mul_inv]
      calc (r.rho0 * r.tau) * (ctx.D.inp.t ^ (5500 : ℕ) * r.rho0⁻¹)
          = (r.rho0 * r.rho0⁻¹) * (r.tau * ctx.D.inp.t ^ (5500 : ℕ)) := by ring
        _ = r.tau * ctx.D.inp.t ^ (5500 : ℕ) := by rw [mul_inv_cancel₀ hr0, one_mul]]
    exact mul_le_of_le_one_left (pow_nonneg ctx.D.inp.ht_pos.le 5500) hτ1
  have hsc_le : ∀ i : {w // w ∈ R_Q},
      rowScore (cutBoxX ctx.D.inp.Q r.yCur R_Q B_Q r.G_full) (weightedGreenCol (cutBoxD ctx.D.inp.Q r.yCur) B_Q r.G_full)
        r.beta (r.rho0 * r.tau) hM i ≤ 8 * ctx.D.inp.t ^ (1 + ePar) := fun i => by
    have h1 := hr.hP4 (Or.inl hact) i.1
    unfold HeatExecCtx.safeRowScore at h1; dsimp only at h1
    rw [dite_eq_left hM, dite_eq_left i.2] at h1; exact h1
  have hpkg := heat_single_step_package ctx.D ctx.ht_ok ctx.hpos r.T_ext hr.hT_sub hr.hT_card
    r.yCur r.E_cur r.G_full (div_nonneg (pow_nonneg ctx.D.inp.ht_pos.le 5500) hr.hparams.1.le)
    hr.hparams.2.2.1 (mul_pos hr.hparams.1 hr.hparams.2.2.2.1) hαCG
    hy.2.1 hy.2.2 (hr.hinv hnd).1 (hr.hinv hnd).2.1 (hr.hinv hnd).2.2 (hr.hG_op (Or.inl hact))
    c hcA hyc (hr.hpiv_loc hact c hc).1 (hr.hP1 (Or.inl hact)) (hr.col_l4_le ctx hact c) hM hsc_le
  have hR'_eq : R_Q.erase (extInQ ctx.D c) = qFilter ctx.D.inp.Q (ctx.D.inp.A0 \ (ctx.D.inp.B ∪ T')) := by
    ext w; simp only [R_Q, T', RichHeatState.T_ext, qFilter, Finset.mem_erase, Finset.mem_filter,
      Finset.mem_univ, true_and, Finset.mem_sdiff, Finset.mem_union, Finset.image_insert, Finset.mem_insert]
    constructor
    · rintro ⟨hne, hwA, hnot⟩
      refine ⟨hwA, fun hu => ?_⟩
      rcases hu with hB | (hweq | hT)
      · exact hnot (Or.inl hB)
      · exact hne (Subtype.ext hweq)
      · exact hnot (Or.inr hT)
    · rintro ⟨hwA, hnot⟩
      refine ⟨fun heq => hnot (Or.inr (Or.inl (congrArg Subtype.val heq))), hwA, fun hu =>
        hu.elim (fun hB => hnot (Or.inl hB)) (fun hT => hnot (Or.inr (Or.inr hT)))⟩
  have hM' : ∀ s : Bool, (regMat (cutBoxX ctx.D.inp.Q (y' s) (qFilter ctx.D.inp.Q (ctx.D.inp.A0 \ (ctx.D.inp.B ∪ T'))) B_Q (G' s))
      (weightedGreenCol (cutBoxD ctx.D.inp.Q (y' s)) B_Q (G' s)) r.beta (r.rho0 * r.tau)).PosDef := fun s =>
    regMat_posDef_cutBox ctx.D T' (y' s) r.E_cur (G' s) (hpkg.1 s).2.1
      (fun b hb => by
        have hne : b ≠ c.1 := fun h => (Finset.mem_sdiff.mp c.2).2 (h ▸ hb)
        simp only [y', Function.update_of_ne hne]
        exact lt_of_lt_of_le (mul_pos ctx.D.hcD_pos ctx.D.inp.ht_pos)
          (hy.2.2 b (Finset.mem_sdiff.mpr ⟨ctx.D.inp.hB_sub_A0 hb, fun hT => (Finset.mem_sdiff.mp (hr.hT_sub hT)).2 hb⟩)).1)
      hr.hparams.2.2.1 (mul_pos hr.hparams.1 hr.hparams.2.2.2.1)
  have hM'_er : ∀ s : Bool, (regMat (cutBoxX ctx.D.inp.Q (y' s) (R_Q.erase (extInQ ctx.D c)) B_Q (G' s))
      (weightedGreenCol (cutBoxD ctx.D.inp.Q (y' s)) B_Q (G' s)) r.beta (r.rho0 * r.tau)).PosDef := fun s =>
    hR'_eq.symm ▸ hM' s
  have hres := hpkg.2 hM'_er
  have hcongr_row : ∀ (s : Bool) (i : {w // w ∈ ctx.D.inp.Q}) (hi : i ∈ qFilter ctx.D.inp.Q (ctx.D.inp.A0 \ (ctx.D.inp.B ∪ T'))),
      mNew s i = rowScore (cutBoxX ctx.D.inp.Q (y' s) (R_Q.erase (extInQ ctx.D c)) B_Q (G' s))
        (weightedGreenCol (cutBoxD ctx.D.inp.Q (y' s)) B_Q (G' s)) r.beta (r.rho0 * r.tau) (hM'_er s)
        ⟨i, hR'_eq.symm ▸ hi⟩ := fun s i hi => by
    dsimp only [mNew]; unfold HeatExecCtx.safeRowScore; dsimp only
    rw [dite_eq_left (hM' s), dite_eq_left hi]
    generalize_proofs hp1 hp2; revert hp1 hp2 hi; rw [← hR'_eq]; intros; rfl
  have hmOld_eq : ∀ (i : {w // w ∈ ctx.D.inp.Q}) (hi : i ∈ R_Q),
      mOld i = rowScore (cutBoxX ctx.D.inp.Q r.yCur R_Q B_Q r.G_full)
        (weightedGreenCol (cutBoxD ctx.D.inp.Q r.yCur) B_Q r.G_full) r.beta (r.rho0 * r.tau) hM ⟨i, hi⟩ := fun i hi => by
    dsimp only [mOld]; unfold HeatExecCtx.safeRowScore; dsimp only
    rw [dite_eq_left hM, dite_eq_left hi]
  have hphi_eq : ∀ s : Bool,
      ctx.safeScorePhi T' (y' s) (G' s) r.beta (r.rho0 * r.tau) -
        ctx.safeScorePhi r.T_ext r.yCur r.G_full r.beta (r.rho0 * r.tau) =
      ((∑ i : {w // w ∈ R_Q.erase (extInQ ctx.D c)},
          (rowScore (cutBoxX ctx.D.inp.Q (y' s) (R_Q.erase (extInQ ctx.D c)) B_Q (G' s))
            (weightedGreenCol (cutBoxD ctx.D.inp.Q (y' s)) B_Q (G' s)) r.beta (r.rho0 * r.tau) (hM'_er s) i) ^ 2) -
        10 * ctx.l * ∑ i : {w // w ∈ R_Q.erase (extInQ ctx.D c)},
          rowScore (cutBoxX ctx.D.inp.Q (y' s) (R_Q.erase (extInQ ctx.D c)) B_Q (G' s))
            (weightedGreenCol (cutBoxD ctx.D.inp.Q (y' s)) B_Q (G' s)) r.beta (r.rho0 * r.tau) (hM'_er s) i) -
      scorePotential (cutBoxX ctx.D.inp.Q r.yCur R_Q B_Q r.G_full)
        (weightedGreenCol (cutBoxD ctx.D.inp.Q r.yCur) B_Q r.G_full) r.beta (r.rho0 * r.tau) ctx.l hM := fun s => by
    unfold HeatExecCtx.safeScorePhi; dsimp only
    rw [dite_eq_left (hM' s), dite_eq_left hM]; congr 1
    unfold scorePotential scoreSqSum totalScore
    have hsum1 : ∀ (f : {w // w ∈ qFilter ctx.D.inp.Q (ctx.D.inp.A0 \ (ctx.D.inp.B ∪ T'))} → ℝ)
        (g : {w // w ∈ R_Q.erase (extInQ ctx.D c)} → ℝ),
        (∀ i hi, f ⟨i, hi⟩ = g ⟨i, hR'_eq.symm ▸ hi⟩) → ∑ i, f i = ∑ i, g i := fun f g hfg =>
      Finset.sum_bij (fun i _ => ⟨i.1, hR'_eq.symm ▸ i.2⟩) (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ h => Subtype.ext (by simpa using congrArg Subtype.val h))
        (fun j _ => ⟨⟨j.1, hR'_eq ▸ j.2⟩, Finset.mem_univ _, Subtype.ext rfl⟩)
        (fun i _ => hfg i.1 i.2)
    have hrow_eq : ∀ i hi,
        rowScore (cutBoxX ctx.D.inp.Q (y' s) (qFilter ctx.D.inp.Q (ctx.D.inp.A0 \ (ctx.D.inp.B ∪ T'))) B_Q (G' s))
          (weightedGreenCol (cutBoxD ctx.D.inp.Q (y' s)) B_Q (G' s)) r.beta (r.rho0 * r.tau) (hM' s) ⟨i, hi⟩ =
        rowScore (cutBoxX ctx.D.inp.Q (y' s) (R_Q.erase (extInQ ctx.D c)) B_Q (G' s))
          (weightedGreenCol (cutBoxD ctx.D.inp.Q (y' s)) B_Q (G' s)) r.beta (r.rho0 * r.tau) (hM'_er s) ⟨i, hR'_eq.symm ▸ hi⟩ := fun i hi => by
      have h1 := hcongr_row s i hi
      dsimp only [mNew] at h1; unfold HeatExecCtx.safeRowScore at h1; dsimp only at h1
      rwa [dite_eq_left (hM' s), dite_eq_left hi] at h1
    congr 1
    · exact hsum1 _ _ (fun i hi => congrArg (· ^ 2) (hrow_eq i hi))
    · congr 1; exact hsum1 _ _ hrow_eq
  refine ⟨fun s i hi hom => ?_, fun s i hi => ?_, fun s i hi hnr => ?_, fun i hi => ?_, fun i hi => ?_, fun hne => ?_, ?_⟩
  · have hiF : i ∈ qFilter ctx.D.inp.Q (ctx.D.inp.A0 \ (ctx.D.inp.B ∪ T')) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩
    have hiEr : i ∈ R_Q.erase (extInQ ctx.D c) := hR'_eq.symm ▸ hiF
    rw [hcongr_row s i hiF, hmOld_eq i (Finset.mem_of_mem_erase hiEr)]
    exact hres.1 s ⟨i, hiEr⟩ hom
  · have hiF : i ∈ qFilter ctx.D.inp.Q (ctx.D.inp.A0 \ (ctx.D.inp.B ∪ T')) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩
    have hiEr : i ∈ R_Q.erase (extInQ ctx.D c) := hR'_eq.symm ▸ hiF
    rw [hcongr_row s i hiF, hmOld_eq i (Finset.mem_of_mem_erase hiEr)]
    exact hres.2.1 s ⟨i, hiEr⟩
  · have hiF : i ∈ qFilter ctx.D.inp.Q (ctx.D.inp.A0 \ (ctx.D.inp.B ∪ T')) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩
    have hiEr : i ∈ R_Q.erase (extInQ ctx.D c) := hR'_eq.symm ▸ hiF
    rw [hcongr_row s i hiF, hmOld_eq i (Finset.mem_of_mem_erase hiEr)]
    exact hres.2.2.1 s ⟨i, hiEr⟩ hnr
  · have hiF : i ∈ qFilter ctx.D.inp.Q (ctx.D.inp.A0 \ (ctx.D.inp.B ∪ T')) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩
    have hiEr : i ∈ R_Q.erase (extInQ ctx.D c) := hR'_eq.symm ▸ hiF
    have heq : ∀ s, mNew s i - mOld i =
        rowScore (cutBoxX ctx.D.inp.Q (y' s) (R_Q.erase (extInQ ctx.D c)) B_Q (G' s))
          (weightedGreenCol (cutBoxD ctx.D.inp.Q (y' s)) B_Q (G' s)) r.beta (r.rho0 * r.tau) (hM'_er s) ⟨i, hiEr⟩ -
        rowScore (cutBoxX ctx.D.inp.Q r.yCur R_Q B_Q r.G_full)
          (weightedGreenCol (cutBoxD ctx.D.inp.Q r.yCur) B_Q r.G_full) r.beta (r.rho0 * r.tau) hM ⟨i, Finset.mem_of_mem_erase hiEr⟩ :=
      fun s => by rw [hcongr_row s i hiF, hmOld_eq i (Finset.mem_of_mem_erase hiEr)]
    simp_rw [heq]; exact hres.2.2.2.1 ⟨i, hiEr⟩
  · have hiF : i ∈ qFilter ctx.D.inp.Q (ctx.D.inp.A0 \ (ctx.D.inp.B ∪ T')) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩
    have hiEr : i ∈ R_Q.erase (extInQ ctx.D c) := hR'_eq.symm ▸ hiF
    have heq : ∀ s, mNew s i - mOld i =
        rowScore (cutBoxX ctx.D.inp.Q (y' s) (R_Q.erase (extInQ ctx.D c)) B_Q (G' s))
          (weightedGreenCol (cutBoxD ctx.D.inp.Q (y' s)) B_Q (G' s)) r.beta (r.rho0 * r.tau) (hM'_er s) ⟨i, hiEr⟩ -
        rowScore (cutBoxX ctx.D.inp.Q r.yCur R_Q B_Q r.G_full)
          (weightedGreenCol (cutBoxD ctx.D.inp.Q r.yCur) B_Q r.G_full) r.beta (r.rho0 * r.tau) hM ⟨i, Finset.mem_of_mem_erase hiEr⟩ :=
      fun s => by rw [hcongr_row s i hiF, hmOld_eq i (Finset.mem_of_mem_erase hiEr)]
    simp_rw [heq]; exact hres.2.2.2.2.1 ⟨i, hiEr⟩
  · simp_rw [hphi_eq]
    have h2l : 2 * ctx.l ≤ mOld (extInQ ctx.D c) := ((hr.hpiv_loc hact c hc).2.1 hne).2.2.2.2.1
    have hxR_mem : extInQ ctx.D c ∈ R_Q := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_sdiff.mpr
      ⟨(Finset.mem_sdiff.mp hcA).1, fun h => (Finset.mem_union.mp h).elim (Finset.mem_sdiff.mp c.2).2 hcnotT⟩⟩
    rw [hmOld_eq (extInQ ctx.D c) hxR_mem] at h2l
    exact hres.2.2.2.2.2.1 h2l
  · simp_rw [hphi_eq]; exact hres.2.2.2.2.2.2

/-- Verification of Channel 6 hypotheses (Hyps 18–21): `vScore` nonneg/sum, `rawScore` jump and variance. -/
private lemma concrete_channel6_hyps_18_to_21 (a : HeatBranchAddr ctx.M_init ctx.M_child ctx.J_max) :
    let proc := mkConcreteHeatProc ctx a
    let P := ctx.P_ext
    let N := ctx.N
    (∀ i st, 0 ≤ concreteVScore ctx a i st) ∧
    (∀ i ω, ∑ k ∈ Finset.range N, concreteVScore ctx a i (proc.run k ω) ≤
      heCsv2 ctx.D.c_D ctx.D.C_in ctx.D.inp.A_bound * ctx.D.inp.t ^ ((32 / 100 : ℝ) * deltaPar)) ∧
    (∀ i k, k < N → ∀ ω c s, proc.nextCoord (proc.run k ω) = some c →
      ‖concreteRawScore ctx a i (proc.run k ω) s‖ ≤
        heCsj ctx.D.c_D ctx.D.C_in ctx.D.inp.A_bound * ctx.D.inp.t ^ (chiPar * betaPar)) ∧
    (∀ i k, k < N → ∀ ω c, proc.nextCoord (proc.run k ω) = some c →
      ∑ s : Bool, P.margin c s * ‖concreteRawScore ctx a i (proc.run k ω) s‖ ^ 2 ≤
        concreteVScore ctx a i (proc.run k ω)) := by
  intro proc P N
  have ht0 := ctx.D.inp.ht_pos; have ht1 := ctx.ht1; have hCin := ctx.D.hCin_ge1
  have hA := ctx.D.inp.hA_ge1; have hcD := ctx.D.hcD_pos
  have hCsv2_pos : 0 < heCsv2 ctx.D.c_D ctx.D.C_in ctx.D.inp.A_bound := by
    unfold heCsv2; have := (heConsts_pos hcD hCin hA).2.2.2.2.2.2.2.2.2.2.2.2.2.1; positivity
  have hCsj_pos : 0 < heCsj ctx.D.c_D ctx.D.C_in ctx.D.inp.A_bound := (heConsts_pos hcD hCin hA).2.2.2.2.2.2.2.2.2.2.2.2.1
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i st; unfold concreteVScore; split_ifs
    · cases proc.nextCoord st <;> dsimp only; exact le_rfl; positivity
    · exact le_rfl
  · -- `∑ vScore ≤ heCsv2 * t^{0.32 δ}`
    intro i ω
    set K := heCsv2 ctx.D.c_D ctx.D.C_in ctx.D.inp.A_bound / ((2 * ctx.D.inp.A_bound) ^ 2 + 2)
    have hsum_eq : ∑ k ∈ Finset.range N, concreteVScore ctx a i (proc.run k ω) =
        K * ((∑ k ∈ primSteps ctx a ω, match (richRun ctx a k ω).nextPivot with
          | none => (0 : ℝ) | some c => ‖(richRun ctx a k ω).hCur ctx i (extInQ ctx.D c)‖ ^ 2) +
          ∑ k ∈ primSteps ctx a ω, match (richRun ctx a k ω).nextPivot with
          | none => (0 : ℝ) | some _ => ctx.l ^ 2 / ctx.D.inp.t) := by
      rw [← Finset.sum_add_distrib, Finset.mul_sum, primSteps, Finset.sum_filter]
      refine Finset.sum_congr rfl fun k _ => ?_
      unfold concreteVScore; rw [concreteProc_run_eq_proj]
      change (if (richRun ctx a k ω).status = .active ∧ (richRun ctx a k ω).isExtra = false then _ else 0) = _
      by_cases h1 : (richRun ctx a k ω).status = .active ∧ (richRun ctx a k ω).isExtra = false
      · rw [ite_eq_left h1, ite_eq_left h1, ← concreteProc_run_eq_proj, concreteProc_nextCoord_eq,
          concreteProc_run_eq_proj, ite_eq_left h1.1]
        cases (richRun ctx a k ω).nextPivot <;> simp [K, HeatBranchState.hCur, projBranchState, RichHeatState.hCur]
      · rw [ite_eq_right h1, ite_eq_right h1]
    rw [hsum_eq]
    have h1 := richRun_hCur_sq_sum_le ctx a ω i
    have h2 : ∑ k ∈ primSteps ctx a ω, (match (richRun ctx a k ω).nextPivot with
        | none => (0 : ℝ) | some _ => ctx.l ^ 2 / ctx.D.inp.t) ≤ ctx.D.inp.t ^ ((32 / 100 : ℝ) * deltaPar) := by
      have hle : ∑ k ∈ primSteps ctx a ω, (match (richRun ctx a k ω).nextPivot with
          | none => (0 : ℝ) | some _ => ctx.l ^ 2 / ctx.D.inp.t) ≤
          ((primSteps ctx a ω).card : ℝ) * (ctx.l ^ 2 / ctx.D.inp.t) := by
        calc _ ≤ ∑ _k ∈ primSteps ctx a ω, (ctx.l ^ 2 / ctx.D.inp.t) := Finset.sum_le_sum fun k _ => by
              cases (richRun ctx a k ω).nextPivot <;> simp; positivity
          _ = _ := by simp
      have hcard : ((primSteps ctx a ω).card : ℝ) ≤ ctx.D.inp.t ^ (-(1 + ehPar)) :=
        (Nat.cast_le.mpr ((Finset.card_le_card (Finset.filter_subset _ _)).trans_eq (Finset.card_range ctx.N))).trans
          (Nat.floor_le (Real.rpow_nonneg ht0.le _))
      have hl2t : ctx.l ^ 2 / ctx.D.inp.t = ctx.D.inp.t ^ (1 + 2 * ePar) := by
        unfold HeatExecCtx.l; rw [← Real.rpow_natCast, ← Real.rpow_mul ht0.le, div_eq_mul_inv,
          ← Real.rpow_neg_one, ← Real.rpow_add ht0]; congr 1; push_cast; ring
      calc _ ≤ ctx.D.inp.t ^ (-(1 + ehPar)) * ctx.D.inp.t ^ (1 + 2 * ePar) := by
            rw [← hl2t]; exact hle.trans (mul_le_mul_of_nonneg_right hcard (by positivity))
        _ = ctx.D.inp.t ^ (2 * ePar - ehPar) := by rw [← Real.rpow_add ht0]; congr 1; ring
        _ ≤ ctx.D.inp.t ^ ((32 / 100 : ℝ) * deltaPar) :=
            Real.rpow_le_rpow_of_exponent_ge ht0 ht1 (by unfold ePar ehPar deltaPar; norm_num)
    have hK_nn : 0 ≤ K := by dsimp only [K]; positivity
    have hsum_bd := mul_le_mul_of_nonneg_left (add_le_add h1 h2) hK_nn
    have hcoef : K * ((2 * ctx.D.inp.A_bound) ^ 2 + 1) ≤ heCsv2 ctx.D.c_D ctx.D.C_in ctx.D.inp.A_bound := by
      dsimp only [K]
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      nlinarith only [hCsv2_pos]
    calc K * (_ + _) ≤ K * (((2 * ctx.D.inp.A_bound) ^ 2 + 1) * ctx.D.inp.t ^ ((32 / 100 : ℝ) * deltaPar)) := by
          linarith only [hsum_bd]
      _ = (K * ((2 * ctx.D.inp.A_bound) ^ 2 + 1)) * ctx.D.inp.t ^ ((32 / 100 : ℝ) * deltaPar) := by ring
      _ ≤ heCsv2 ctx.D.c_D ctx.D.C_in ctx.D.inp.A_bound * ctx.D.inp.t ^ ((32 / 100 : ℝ) * deltaPar) :=
          mul_le_mul_of_nonneg_right hcoef (Real.rpow_nonneg ht0.le _)
  · -- Jump `rawScore`
    intro i k _ ω c s hc
    unfold concreteRawScore; by_cases h1 : (proc.run k ω).status = .active ∧ (proc.run k ω).isExtra = false
    · rw [ite_eq_left h1, hc]; dsimp only
      have hact : (richRun ctx a k ω).status = .active := by rw [concreteProc_run_eq_proj] at h1; exact h1.1
      have hrec : recoverRich ctx a (proc.run k ω) = richRun ctx a k ω := by
        rw [concreteProc_run_eq_proj]; exact recoverRich_proj_eq ctx a k ω hact
      have hnp : (richRun ctx a k ω).nextPivot = some c := by
        rw [concreteProc_nextCoord_eq, ite_eq_left hact] at hc; exact hc
      rw [hrec]
      have hl_pos : 0 < ctx.l := Real.rpow_pos_of_pos ht0 _
      by_cases h2 : HeatBranchState.omitNearRev ctx.D i.1 c s = false ∧
          i.1 ∈ ctx.D.inp.A0 \ (ctx.D.inp.B ∪ (insert c (richRun ctx a k ω).readSet).image Subtype.val)
      · rw [ite_eq_left h2, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos hl_pos]
        exact (concrete_step_package_at ctx a hact hnp).1 s i h2.2 h2.1
      · rw [ite_eq_right h2, norm_zero]; positivity
    · rw [ite_eq_right h1, norm_zero]; positivity
  · -- Variance `rawScore`
    intro i k _ ω c hc
    unfold concreteVScore; by_cases h1 : (proc.run k ω).status = .active ∧ (proc.run k ω).isExtra = false
    · rw [ite_eq_left h1, hc]; dsimp only
      have hact : (richRun ctx a k ω).status = .active := by rw [concreteProc_run_eq_proj] at h1; exact h1.1
      have hrec : recoverRich ctx a (proc.run k ω) = richRun ctx a k ω := by
        rw [concreteProc_run_eq_proj]; exact recoverRich_proj_eq ctx a k ω hact
      have hnp : (richRun ctx a k ω).nextPivot = some c := by
        rw [concreteProc_nextCoord_eq, ite_eq_left hact] at hc; exact hc
      have hhCur : (proc.run k ω).hCur = (richRun ctx a k ω).hCur ctx := by
        rw [concreteProc_run_eq_proj]; rfl
      rw [hhCur]
      let T' := (insert c (richRun ctx a k ω).readSet).image Subtype.val
      by_cases hi : i.1 ∈ ctx.D.inp.A0 \ (ctx.D.inp.B ∪ T')
      · refine (Finset.sum_le_sum fun s _ => ?_).trans ((concrete_step_package_at ctx a hact hnp).2.2.2.1 i hi)
        refine mul_le_mul_of_nonneg_left ?_ (P.margin_nonneg c s)
        unfold concreteRawScore; rw [ite_eq_left h1, hc, hrec]; dsimp only
        by_cases h2 : HeatBranchState.omitNearRev ctx.D i.1 c s = false ∧
            i.1 ∈ ctx.D.inp.A0 \ (ctx.D.inp.B ∪ (insert c (richRun ctx a k ω).readSet).image Subtype.val)
        · rw [ite_eq_left h2, Complex.norm_real, Real.norm_eq_abs, sq_abs]
        · rw [ite_eq_right h2, norm_zero, zero_pow two_ne_zero]; exact sq_nonneg _
      · have h0 : ∀ s : Bool, ‖concreteRawScore ctx a i (proc.run k ω) s‖ = 0 := fun s => by
          unfold concreteRawScore; rw [ite_eq_left h1, hc, hrec]; dsimp only
          rw [ite_eq_right (fun h => hi h.2), norm_zero]
        simp_rw [h0]; simp; positivity
    · rw [ite_eq_right h1]
      refine le_of_eq (Finset.sum_eq_zero fun s _ => ?_)
      have h0 : concreteRawScore ctx a i (proc.run k ω) s = 0 := by unfold concreteRawScore; rw [ite_eq_right h1]
      rw [h0, norm_zero]; ring

/-- Abstract helper with opaque `S : ℝ` so `ring` never expands `S ^ 4` in the kernel. -/
private lemma heClin2_tiny_aux {c_D C_in A_bound t S : ℝ} {B0 : ℕ}
    (ht0 : 0 < t) (hCin : 1 ≤ C_in) (hA : 1 ≤ A_bound) (hS1 : 1 ≤ S)
    (hCl_S : heClin c_D C_in A_bound ≤ S) (hAC_S : 4 * A_bound + C_in + 1 ≤ S)
    (hht : ((2 * B0 + 4 : ℕ) : ℝ) * S ^ 4 * t ^ (1 / (10 : ℝ) ^ 26) ≤ 1 / 64) :
    heClin2 c_D C_in A_bound * t ^ (1 / (10 : ℝ) ^ 26) ≤ 1 / 32 ∧
    2 * (3 + heClin2 c_D C_in A_bound * (4 * A_bound + C_in + 1)) *
      t ^ (1 / (10 : ℝ) ^ 26) ≤ 1 / 4 := by
  have hS0 : (0 : ℝ) ≤ S := zero_le_one.trans hS1
  have hS4 : S ≤ S ^ 4 := by
    have h1 : (1 : ℝ) ≤ S ^ 3 := one_le_pow₀ hS1
    calc S = S * 1 := (mul_one S).symm
      _ ≤ S * S ^ 3 := mul_le_mul_of_nonneg_left h1 hS0
      _ = S ^ 4 := by ring
  have hS24 : S ^ 2 ≤ S ^ 4 := by
    have h1 : (1 : ℝ) ≤ S ^ 2 := one_le_pow₀ hS1
    calc S ^ 2 = S ^ 2 * 1 := (mul_one _).symm
      _ ≤ S ^ 2 * S ^ 2 := mul_le_mul_of_nonneg_left h1 (sq_nonneg S)
      _ = S ^ 4 := by ring
  have hB4 : (4 : ℝ) ≤ ((2 * B0 + 4 : ℕ) : ℝ) := by exact_mod_cast (show 4 ≤ 2 * B0 + 4 by omega)
  have hB4_S4 : 4 * S ^ 4 ≤ ((2 * B0 + 4 : ℕ) : ℝ) * S ^ 4 :=
    mul_le_mul_of_nonneg_right hB4 (pow_nonneg hS0 4)
  have htp_nn : 0 ≤ t ^ (1 / (10 : ℝ) ^ 26) := Real.rpow_nonneg ht0.le _
  constructor
  · have hle : heClin2 c_D C_in A_bound ≤ (1 / 2 : ℝ) * (((2 * B0 + 4 : ℕ) : ℝ) * S ^ 4) := by
      unfold heClin2
      calc 2 * heClin c_D C_in A_bound
          ≤ 2 * S ^ 4 := mul_le_mul_of_nonneg_left (hCl_S.trans hS4) zero_le_two
        _ = (1 / 2 : ℝ) * (4 * S ^ 4) := by ring
        _ ≤ (1 / 2 : ℝ) * (((2 * B0 + 4 : ℕ) : ℝ) * S ^ 4) := mul_le_mul_of_nonneg_left hB4_S4 (by norm_num)
    calc heClin2 c_D C_in A_bound * t ^ (1 / (10 : ℝ) ^ 26)
        ≤ (1 / 2 : ℝ) * (((2 * B0 + 4 : ℕ) : ℝ) * S ^ 4) * t ^ (1 / (10 : ℝ) ^ 26) :=
          mul_le_mul_of_nonneg_right hle htp_nn
      _ = (1 / 2 : ℝ) * (((2 * B0 + 4 : ℕ) : ℝ) * S ^ 4 * t ^ (1 / (10 : ℝ) ^ 26)) := by ring
      _ ≤ (1 / 2 : ℝ) * (1 / 64 : ℝ) := mul_le_mul_of_nonneg_left hht (by norm_num)
      _ ≤ 1 / 32 := by norm_num
  · have hS2 : 3 + heClin2 c_D C_in A_bound * (4 * A_bound + C_in + 1) ≤ 5 * S ^ 2 := by
      unfold heClin2
      have h1 : heClin c_D C_in A_bound * (4 * A_bound + C_in + 1) ≤ S ^ 2 := by
        rw [sq]; exact mul_le_mul hCl_S hAC_S (by positivity) hS0
      have h3 : (3 : ℝ) ≤ 3 * S ^ 2 := by have := one_le_pow₀ (n := 2) hS1; linarith only [this]
      linarith only [h1, h3]
    have hle : 2 * (3 + heClin2 c_D C_in A_bound * (4 * A_bound + C_in + 1)) ≤
        3 * (((2 * B0 + 4 : ℕ) : ℝ) * S ^ 4) := by
      calc 2 * (3 + heClin2 c_D C_in A_bound * (4 * A_bound + C_in + 1))
          ≤ 2 * (5 * S ^ 2) := mul_le_mul_of_nonneg_left hS2 zero_le_two
        _ = 10 * S ^ 2 := by ring
        _ ≤ 10 * S ^ 4 := mul_le_mul_of_nonneg_left hS24 (by norm_num)
        _ ≤ 12 * S ^ 4 := mul_le_mul_of_nonneg_right (by norm_num) (pow_nonneg hS0 4)
        _ = 3 * (4 * S ^ 4) := by ring
        _ ≤ 3 * (((2 * B0 + 4 : ℕ) : ℝ) * S ^ 4) := mul_le_mul_of_nonneg_left hB4_S4 (by norm_num)
    calc 2 * (3 + heClin2 c_D C_in A_bound * (4 * A_bound + C_in + 1)) *
            t ^ (1 / (10 : ℝ) ^ 26)
        ≤ 3 * (((2 * B0 + 4 : ℕ) : ℝ) * S ^ 4) * t ^ (1 / (10 : ℝ) ^ 26) :=
          mul_le_mul_of_nonneg_right hle htp_nn
      _ = 3 * (((2 * B0 + 4 : ℕ) : ℝ) * S ^ 4 * t ^ (1 / (10 : ℝ) ^ 26)) := by ring
      _ ≤ 3 * (1 / 64 : ℝ) := mul_le_mul_of_nonneg_left hht (by norm_num)
      _ ≤ 1 / 4 := by norm_num

/-- Pure arithmetic helper bounding `heClin2` terms via `HeatExecClockOK`. -/
private lemma concrete_heClin2_tiny :
    heClin2 ctx.D.c_D ctx.D.C_in ctx.D.inp.A_bound * ctx.D.inp.t ^ (1 / (10 : ℝ) ^ 26) ≤ 1 / 32 ∧
    2 * (3 + heClin2 ctx.D.c_D ctx.D.C_in ctx.D.inp.A_bound * (4 * ctx.D.inp.A_bound + ctx.D.C_in + 1)) *
      ctx.D.inp.t ^ (1 / (10 : ℝ) ^ 26) ≤ 1 / 4 := by
  have ht0 := ctx.D.inp.ht_pos; have hCin := ctx.D.hCin_ge1
  have hA := ctx.D.inp.hA_ge1; have hcD := ctx.D.hcD_pos
  have ⟨hCpt, hC1, hC2, _, _, hCw, hCj, _, _, _, _, _, hCsj, _, hClin⟩ := heConsts_pos hcD hCin hA
  have hdiv : 0 < ctx.D.C_in / ctx.D.c_D := div_pos (by linarith only [hCin]) hcD
  have h4A : 4 * ctx.D.inp.A_bound ≤ 16 * ctx.D.inp.A_bound ^ 2 := by nlinarith only [hA]
  have hC : ctx.D.C_in ≤ heCpt ctx.D.C_in := by unfold heCpt; linarith
  exact heClin2_tiny_aux ht0 hCin hA
    (by linarith only [hCpt, hC1, hC2, hCw, hCj, hCsj, hClin, sq_nonneg ctx.D.inp.A_bound, hdiv])
    (by linarith only [hCpt, hC1, hC2, hCw, hCj, hCsj, sq_nonneg ctx.D.inp.A_bound, hdiv])
    (by linarith only [h4A, hC, hC1, hC2, hCw, hCj, hCsj, hClin, hdiv])
    ctx.ht_ok.2.2.2.2.2.2.2.2.2.2.2.1

/-- Helper for Hyp 27: Pathwise total Lyapunov error budget `∑ errPhi ≤ l * t^{-ν}`. -/
private lemma concrete_errPhi_sum_le (a : HeatBranchAddr ctx.M_init ctx.M_child ctx.J_max)
    (ω : {x // x ∈ ctx.D.extCoords} → Bool) :
    ∑ k ∈ Finset.range ctx.N, concreteErrPhi ctx a k ω ≤ ctx.D.inp.t ^ (1 + ePar) * ctx.D.inp.t ^ (-nuPar) := by
  let N := ctx.N
  have ht0 := ctx.D.inp.ht_pos; have ht1 := ctx.ht1; have hCin := ctx.D.hCin_ge1
  have hA := ctx.D.inp.hA_ge1; have hcD := ctx.D.hcD_pos
  have hl_pos : 0 < ctx.l := Real.rpow_pos_of_pos ht0 _
  have hClin2_pos : 0 < heClin2 ctx.D.c_D ctx.D.C_in ctx.D.inp.A_bound := by
    unfold heClin2; have := (heConsts_pos hcD hCin hA).2.2.2.2.2.2.2.2.2.2.2.2.2.2; positivity
  have ht_tiny := he3_t_tiny_le hcD hCin hA ht0 ctx.ht_ok
  obtain ⟨hS_le, hC_tiny⟩ := concrete_heClin2_tiny ctx
  have hsplit : ∑ k ∈ Finset.range N, concreteErrPhi ctx a k ω =
      (∑ k ∈ primSteps ctx a ω, concreteErrPhi ctx a k ω) +
      (∑ k ∈ extraSteps ctx a ω, concreteErrPhi ctx a k ω) := by
    have hdisj : Disjoint (primSteps ctx a ω) (extraSteps ctx a ω) := Finset.disjoint_left.mpr fun k h1 h2 => by
      have hf := (Finset.mem_filter.mp h1).2.2; have ht := (Finset.mem_filter.mp h2).2.2; rw [hf] at ht; cases ht
    rw [← Finset.sum_union hdisj]
    symm; refine Finset.sum_subset (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)) fun k hk hnot => ?_
    have hna : (richRun ctx a k ω).status ≠ .active := fun ha => by
      cases hex : (richRun ctx a k ω).isExtra
      · exact hnot (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hk, ha, hex⟩))
      · exact hnot (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hk, ha, hex⟩))
    unfold concreteErrPhi concreteErrPhiState
    rw [concreteProc_nextCoord_eq, ite_eq_right hna]
  have hJ_le : (ctx.J_max : ℝ) * ctx.D.inp.t ^ (2400 : ℕ) ≤ ctx.D.inp.t ^ (2300 : ℕ) := by
    have hlog_le : logClock ctx.D.inp.t ≤ ctx.D.inp.t ^ (-1 : ℝ) := by
      unfold logClock; rw [Real.rpow_neg_one, ← one_div]
      exact (Real.log_le_sub_one_of_pos (one_div_pos.mpr ht0)).trans (by linarith)
    have hJ_bd : (ctx.J_max : ℝ) ≤ 16 * ctx.D.inp.t ^ (-1 : ℝ) := by
      unfold HeatExecCtx.J_max
      have h1t : (1 : ℝ) ≤ ctx.D.inp.t ^ (-1 : ℝ) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos ht0 ht1 (by norm_num)
      have hcl := Nat.ceil_lt_add_one (show 0 ≤ 4 * (1 + logClock ctx.D.inp.t) by
        have := Real.log_nonneg ((one_le_div ht0).mpr ht1); unfold logClock; linarith)
      push_cast; linarith only [hcl, hlog_le, h1t]
    have ht99 : 16 * ctx.D.inp.t ^ (99 : ℕ) ≤ 1 := by
      have h1 : ctx.D.inp.t ^ (99 : ℕ) ≤ ctx.D.inp.t ^ (1 / (10 : ℝ) ^ 26) := by
        rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_ge ht0 ht1 (by norm_num)
      linarith only [h1, ht_tiny]
    have hpow : ctx.D.inp.t ^ (-1 : ℝ) * ctx.D.inp.t ^ (2400 : ℕ) = ctx.D.inp.t ^ (99 : ℕ) * ctx.D.inp.t ^ (2300 : ℕ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_add ht0, ← Real.rpow_add ht0]; norm_num
    calc (ctx.J_max : ℝ) * ctx.D.inp.t ^ (2400 : ℕ)
        ≤ (16 * ctx.D.inp.t ^ (-1 : ℝ)) * ctx.D.inp.t ^ (2400 : ℕ) := mul_le_mul_of_nonneg_right hJ_bd (pow_nonneg ht0.le _)
      _ = (16 * ctx.D.inp.t ^ (99 : ℕ)) * ctx.D.inp.t ^ (2300 : ℕ) := by rw [mul_assoc, hpow]; ring
      _ ≤ 1 * ctx.D.inp.t ^ (2300 : ℕ) := mul_le_mul_of_nonneg_right ht99 (pow_nonneg ht0.le _)
      _ = ctx.D.inp.t ^ (2300 : ℕ) := one_mul _
  have hNJ_le : (N : ℝ) * ((ctx.J_max : ℝ) * ctx.D.inp.t ^ (2400 : ℕ)) ≤ (1 / 4 : ℝ) * (ctx.l * ctx.D.inp.t ^ (-nuPar)) := by
    have hN_le : (N : ℝ) ≤ ctx.D.inp.t ^ (-(1 + ehPar)) := Nat.floor_le (Real.rpow_nonneg ht0.le _)
    calc (N : ℝ) * ((ctx.J_max : ℝ) * ctx.D.inp.t ^ (2400 : ℕ))
        ≤ ctx.D.inp.t ^ (-(1 + ehPar)) * ctx.D.inp.t ^ (2300 : ℕ) := mul_le_mul hN_le hJ_le (by positivity) (Real.rpow_nonneg ht0.le _)
      _ = ctx.D.inp.t ^ (2299 - ehPar) := by rw [← Real.rpow_natCast, ← Real.rpow_add ht0]; congr 1; push_cast; ring
      _ = ctx.D.inp.t ^ (2298 - ehPar - ePar + nuPar) * (ctx.l * ctx.D.inp.t ^ (-nuPar)) := by
          unfold HeatExecCtx.l; rw [← Real.rpow_add ht0, ← Real.rpow_add ht0]; congr 1; ring
      _ ≤ (1 / 4 : ℝ) * (ctx.l * ctx.D.inp.t ^ (-nuPar)) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          have h1 : ctx.D.inp.t ^ (2298 - ehPar - ePar + nuPar) ≤ ctx.D.inp.t ^ (1 / (10 : ℝ) ^ 26) :=
            Real.rpow_le_rpow_of_exponent_ge ht0 ht1 (by unfold ehPar ePar nuPar; norm_num)
          linarith only [h1, ht_tiny]
  have hprim_le : ∑ k ∈ primSteps ctx a ω, concreteErrPhi ctx a k ω ≤ (1 / 2 : ℝ) * (ctx.l * ctx.D.inp.t ^ (-nuPar)) := by
    let uNorm : ℕ → ℝ := fun k =>
      match (richRun ctx a k ω).nextPivot with
      | none => 0
      | some c => ‖heatDefect (ctx.D.inp.b_ext c.1) ctx.D.inp.t (ctx.D.inp.r_ext c.1)
          ((richRun ctx a k ω).G_full (extInQ ctx.D c) (extInQ ctx.D c))‖
    have hterm : ∀ k ∈ primSteps ctx a ω, concreteErrPhi ctx a k ω ≤
        heClin2 ctx.D.c_D ctx.D.C_in ctx.D.inp.A_bound * ctx.l ^ 2 * ctx.D.inp.t ^ (-(14 / 1000 : ℝ) * deltaPar) *
          (uNorm k + ctx.D.inp.t) + (ctx.J_max : ℝ) * ctx.D.inp.t ^ (2400 : ℕ) := fun k hk => by
      have hact := (Finset.mem_filter.mp hk).2.1; have hne := (Finset.mem_filter.mp hk).2.2
      have hne' : (projBranchState ctx (richRun ctx a k ω)).isExtra = false := hne
      unfold concreteErrPhi concreteErrPhiState
      rw [concreteProc_nextCoord_eq, ite_eq_left hact, concreteProc_run_eq_proj, recoverRich_proj_eq ctx a k ω hact]
      cases hnp : (richRun ctx a k ω).nextPivot with
      | none =>
        dsimp only [uNorm]; rw [hnp]
        exact add_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hClin2_pos.le (sq_nonneg _))
          (Real.rpow_nonneg ht0.le _)) (by linarith only [ht0])) (by positivity)
      | some c =>
        dsimp only; rw [ite_eq_left hne']; dsimp only [uNorm]; rw [hnp]
    have hsum_u : ∑ k ∈ primSteps ctx a ω, (uNorm k + ctx.D.inp.t) ≤ 2 * ctx.D.inp.t ^ (-1 + (13 / 100 : ℝ) * deltaPar - ehPar / 2) := by
      rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
      have hcard : ((primSteps ctx a ω).card : ℝ) ≤ ctx.D.inp.t ^ (-(1 + ehPar)) :=
        (Nat.cast_le.mpr ((Finset.card_le_card (Finset.filter_subset _ _)).trans_eq (Finset.card_range ctx.N))).trans
          (Nat.floor_le (Real.rpow_nonneg ht0.le _))
      have hcs := real_sum_mul_sq_le (primSteps ctx a ω) (fun _ => (1 : ℝ)) uNorm
      simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs
      have hu2 : ∑ k ∈ primSteps ctx a ω, (uNorm k) ^ 2 ≤ ctx.D.inp.t ^ (-1 + (26 / 100 : ℝ) * deltaPar) := by
        convert richRun_primDefectSq_sum_le ctx a ω using 1
        refine Finset.sum_congr rfl fun k _ => ?_; dsimp only [uNorm]; cases (richRun ctx a k ω).nextPivot <;> simp
      have hu_sq : (∑ k ∈ primSteps ctx a ω, uNorm k) ^ 2 ≤ (ctx.D.inp.t ^ (-1 + (13 / 100 : ℝ) * deltaPar - ehPar / 2)) ^ 2 := by
        refine hcs.trans ((mul_le_mul hcard hu2 (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Real.rpow_nonneg ht0.le _)).trans_eq ?_)
        rw [← Real.rpow_add ht0, ← Real.rpow_natCast, ← Real.rpow_mul ht0.le]; congr 1; push_cast; ring
      have hu_bd : ∑ k ∈ primSteps ctx a ω, uNorm k ≤ ctx.D.inp.t ^ (-1 + (13 / 100 : ℝ) * deltaPar - ehPar / 2) :=
        le_of_sq_le_sq hu_sq (Real.rpow_nonneg ht0.le _)
      have ht_bd : ((primSteps ctx a ω).card : ℝ) * ctx.D.inp.t ≤ ctx.D.inp.t ^ (-1 + (13 / 100 : ℝ) * deltaPar - ehPar / 2) := by
        calc _ ≤ ctx.D.inp.t ^ (-(1 + ehPar)) * ctx.D.inp.t := mul_le_mul_of_nonneg_right hcard ht0.le
          _ = ctx.D.inp.t ^ (-ehPar) := by rw [← Real.rpow_add_one ht0.ne']; congr 1; ring
          _ ≤ ctx.D.inp.t ^ (-1 + (13 / 100 : ℝ) * deltaPar - ehPar / 2) :=
              Real.rpow_le_rpow_of_exponent_ge ht0 ht1 (by unfold ehPar deltaPar; norm_num)
      linarith only [hu_bd, ht_bd]
    have hterm1 : heClin2 ctx.D.c_D ctx.D.C_in ctx.D.inp.A_bound * ctx.l ^ 2 * ctx.D.inp.t ^ (-(14 / 1000 : ℝ) * deltaPar) *
        (∑ k ∈ primSteps ctx a ω, (uNorm k + ctx.D.inp.t)) ≤ (1 / 4 : ℝ) * (ctx.l * ctx.D.inp.t ^ (-nuPar)) := by
      have h1 := mul_le_mul_of_nonneg_left hsum_u (by positivity : 0 ≤ heClin2 ctx.D.c_D ctx.D.C_in ctx.D.inp.A_bound * ctx.l ^ 2 * ctx.D.inp.t ^ (-(14 / 1000 : ℝ) * deltaPar))
      have hexp : ctx.l ^ 2 * ctx.D.inp.t ^ (-(14 / 1000 : ℝ) * deltaPar) * ctx.D.inp.t ^ (-1 + (13 / 100 : ℝ) * deltaPar - ehPar / 2) =
          ctx.D.inp.t ^ (ePar - ehPar / 2 + (116 / 1000 : ℝ) * deltaPar + nuPar) * (ctx.l * ctx.D.inp.t ^ (-nuPar)) := by
        unfold HeatExecCtx.l; rw [sq, mul_assoc, mul_assoc, ← Real.rpow_add ht0, ← Real.rpow_add ht0,
          ← Real.rpow_add ht0, ← Real.rpow_add ht0, ← Real.rpow_add ht0]; congr 1; ring
      have hgap : ctx.D.inp.t ^ (ePar - ehPar / 2 + (116 / 1000 : ℝ) * deltaPar + nuPar) ≤ ctx.D.inp.t ^ (1 / (10 : ℝ) ^ 26) :=
        Real.rpow_le_rpow_of_exponent_ge ht0 ht1 (by unfold ePar ehPar deltaPar nuPar; norm_num)
      calc _ ≤ 2 * (heClin2 ctx.D.c_D ctx.D.C_in ctx.D.inp.A_bound *
              ctx.D.inp.t ^ (ePar - ehPar / 2 + (116 / 1000 : ℝ) * deltaPar + nuPar)) * (ctx.l * ctx.D.inp.t ^ (-nuPar)) := by
            refine h1.trans_eq ?_; rw [show heClin2 ctx.D.c_D ctx.D.C_in ctx.D.inp.A_bound * ctx.l ^ 2 *
              ctx.D.inp.t ^ (-(14 / 1000 : ℝ) * deltaPar) * (2 * ctx.D.inp.t ^ (-1 + (13 / 100 : ℝ) * deltaPar - ehPar / 2)) =
              2 * heClin2 ctx.D.c_D ctx.D.C_in ctx.D.inp.A_bound * (ctx.l ^ 2 * ctx.D.inp.t ^ (-(14 / 1000 : ℝ) * deltaPar) *
                ctx.D.inp.t ^ (-1 + (13 / 100 : ℝ) * deltaPar - ehPar / 2)) by ring, hexp]; ring
        _ ≤ 2 * (1 / 32) * (ctx.l * ctx.D.inp.t ^ (-nuPar)) := by
            refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ zero_le_two) (by positivity)
            exact (mul_le_mul_of_nonneg_left hgap hClin2_pos.le).trans hS_le
        _ ≤ (1 / 4 : ℝ) * (ctx.l * ctx.D.inp.t ^ (-nuPar)) := by
            refine mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    have hcard_N : ((primSteps ctx a ω).card : ℝ) ≤ (N : ℝ) :=
      Nat.cast_le.mpr ((Finset.card_le_card (Finset.filter_subset _ _)).trans_eq (Finset.card_range ctx.N))
    calc ∑ k ∈ primSteps ctx a ω, concreteErrPhi ctx a k ω
        ≤ ∑ k ∈ primSteps ctx a ω, (heClin2 ctx.D.c_D ctx.D.C_in ctx.D.inp.A_bound * ctx.l ^ 2 *
            ctx.D.inp.t ^ (-(14 / 1000 : ℝ) * deltaPar) * (uNorm k + ctx.D.inp.t) +
            (ctx.J_max : ℝ) * ctx.D.inp.t ^ (2400 : ℕ)) := Finset.sum_le_sum hterm
      _ = heClin2 ctx.D.c_D ctx.D.C_in ctx.D.inp.A_bound * ctx.l ^ 2 * ctx.D.inp.t ^ (-(14 / 1000 : ℝ) * deltaPar) *
            (∑ k ∈ primSteps ctx a ω, (uNorm k + ctx.D.inp.t)) +
            ((primSteps ctx a ω).card : ℝ) * ((ctx.J_max : ℝ) * ctx.D.inp.t ^ (2400 : ℕ)) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
      _ ≤ (1 / 4 : ℝ) * (ctx.l * ctx.D.inp.t ^ (-nuPar)) + (1 / 4 : ℝ) * (ctx.l * ctx.D.inp.t ^ (-nuPar)) :=
          add_le_add hterm1 ((mul_le_mul_of_nonneg_right hcard_N (by positivity)).trans hNJ_le)
      _ = (1 / 2 : ℝ) * (ctx.l * ctx.D.inp.t ^ (-nuPar)) := by ring
  have hextra_le : ∑ k ∈ extraSteps ctx a ω, concreteErrPhi ctx a k ω ≤ (1 / 2 : ℝ) * (ctx.l * ctx.D.inp.t ^ (-nuPar)) := by
    have hterm : ∀ k ∈ extraSteps ctx a ω, concreteErrPhi ctx a k ω ≤
        (3 + heClin2 ctx.D.c_D ctx.D.C_in ctx.D.inp.A_bound * (4 * ctx.D.inp.A_bound + ctx.D.C_in + 1)) *
          ctx.l ^ 2 * ctx.D.inp.t ^ (-(14 / 1000 : ℝ) * deltaPar) + (ctx.J_max : ℝ) * ctx.D.inp.t ^ (2400 : ℕ) := fun k hk => by
      have hact := (Finset.mem_filter.mp hk).2.1; have hex := (Finset.mem_filter.mp hk).2.2
      have hex' : ¬ ((projBranchState ctx (richRun ctx a k ω)).isExtra = false) := by
        change ¬ ((richRun ctx a k ω).isExtra = false); simp [hex]
      unfold concreteErrPhi concreteErrPhiState
      rw [concreteProc_nextCoord_eq, ite_eq_left hact, concreteProc_run_eq_proj, recoverRich_proj_eq ctx a k ω hact]
      cases hnp : (richRun ctx a k ω).nextPivot with
      | none => dsimp only; positivity
      | some c =>
        dsimp only; rw [ite_eq_right hex']
        have hGcc : ‖(richRun ctx a k ω).G_full (extInQ ctx.D c) (extInQ ctx.D c)‖ ≤ 2 * ctx.D.inp.A_bound := by
          have h1 := (richRun_invariant ctx a k ω).hP1 (Or.inl hact) (extInQ ctx.D c) (extInQ ctx.D c)
            (Finset.mem_sdiff.mp c.2).1 (Finset.mem_sdiff.mp c.2).1
          simpa [torusL1Dist_self] using h1
        have hAhi : ‖heatA (ctx.D.inp.b_ext c.1) ctx.D.inp.t (ctx.D.inp.r_ext c.1)‖ ≤ 2 :=
          ((heat_prestate_coeff_moments hcD hCin hA).2.2.2.2.2.2 ht0 ctx.ht_ok.2.2.1 ctx.D.hlam_pos
            ctx.ht_ok.2.1 ctx.D.inp.ht_le_lam ctx.D.inp.htf_nn ctx.D.inp.htf_le_sq
            (ctx.D.hb_ext c.1 c.2) (ctx.D.hr_ext c.1 c.2).1 (ctx.D.hr_ext c.1 c.2).2.1 hGcc).2.1
        have hUc : ‖heatDefect (ctx.D.inp.b_ext c.1) ctx.D.inp.t (ctx.D.inp.r_ext c.1)
            ((richRun ctx a k ω).G_full (extInQ ctx.D c) (extInQ ctx.D c))‖ ≤ 4 * ctx.D.inp.A_bound + ctx.D.C_in := by
          unfold heatDefect
          calc _ ≤ ‖heatA (ctx.D.inp.b_ext c.1) ctx.D.inp.t (ctx.D.inp.r_ext c.1) *
                  (richRun ctx a k ω).G_full (extInQ ctx.D c) (extInQ ctx.D c)‖ + ‖ctx.D.inp.r_ext c.1‖ := norm_sub_le _ _
            _ ≤ 2 * (2 * ctx.D.inp.A_bound) + ctx.D.C_in := by
                rw [norm_mul]; exact add_le_add (mul_le_mul hAhi hGcc (norm_nonneg _) zero_le_two) (ctx.D.hr_ext c.1 c.2).1
            _ = _ := by ring
        refine add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)) (Real.rpow_nonneg ht0.le _)) le_rfl
        linarith [mul_le_mul_of_nonneg_left (show ‖heatDefect (ctx.D.inp.b_ext c.1) ctx.D.inp.t (ctx.D.inp.r_ext c.1)
          ((richRun ctx a k ω).G_full (extInQ ctx.D c) (extInQ ctx.D c))‖ + ctx.D.inp.t ≤
          4 * ctx.D.inp.A_bound + ctx.D.C_in + 1 by linarith only [hUc, ht1]) hClin2_pos.le]
    have hcard_ex := richRun_extraSteps_card_le ctx a ω
    have hcard_N : ((extraSteps ctx a ω).card : ℝ) ≤ (N : ℝ) :=
      Nat.cast_le.mpr ((Finset.card_le_card (Finset.filter_subset _ _)).trans_eq (Finset.card_range ctx.N))
    have hexp : ctx.D.inp.t ^ (-(5 / 1000 : ℝ)) * ctx.l ^ 2 * ctx.D.inp.t ^ (-(14 / 1000 : ℝ) * deltaPar) =
        ctx.D.inp.t ^ (1 + ePar - 5 / 1000 - (14 / 1000 : ℝ) * deltaPar + nuPar) * (ctx.l * ctx.D.inp.t ^ (-nuPar)) := by
      unfold HeatExecCtx.l; rw [sq, mul_assoc, mul_assoc, ← Real.rpow_add ht0, ← Real.rpow_add ht0,
        ← Real.rpow_add ht0, ← Real.rpow_add ht0, ← Real.rpow_add ht0]; congr 1; ring
    have hgap : ctx.D.inp.t ^ (1 + ePar - 5 / 1000 - (14 / 1000 : ℝ) * deltaPar + nuPar) ≤ ctx.D.inp.t ^ (1 / (10 : ℝ) ^ 26) :=
      Real.rpow_le_rpow_of_exponent_ge ht0 ht1 (by unfold ePar deltaPar nuPar; norm_num)
    calc ∑ k ∈ extraSteps ctx a ω, concreteErrPhi ctx a k ω
        ≤ ((extraSteps ctx a ω).card : ℝ) * ((3 + heClin2 ctx.D.c_D ctx.D.C_in ctx.D.inp.A_bound *
            (4 * ctx.D.inp.A_bound + ctx.D.C_in + 1)) * ctx.l ^ 2 * ctx.D.inp.t ^ (-(14 / 1000 : ℝ) * deltaPar)) +
          ((extraSteps ctx a ω).card : ℝ) * ((ctx.J_max : ℝ) * ctx.D.inp.t ^ (2400 : ℕ)) := by
          have h1 := Finset.sum_le_sum hterm
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul] at h1; exact h1
      _ ≤ (2 * ctx.D.inp.t ^ (-(5 / 1000 : ℝ))) * ((3 + heClin2 ctx.D.c_D ctx.D.C_in ctx.D.inp.A_bound *
            (4 * ctx.D.inp.A_bound + ctx.D.C_in + 1)) * ctx.l ^ 2 * ctx.D.inp.t ^ (-(14 / 1000 : ℝ) * deltaPar)) +
          (1 / 4 : ℝ) * (ctx.l * ctx.D.inp.t ^ (-nuPar)) :=
          add_le_add (mul_le_mul_of_nonneg_right hcard_ex (by positivity))
            ((mul_le_mul_of_nonneg_right hcard_N (by positivity)).trans hNJ_le)
      _ ≤ (1 / 4 : ℝ) * (ctx.l * ctx.D.inp.t ^ (-nuPar)) + (1 / 4 : ℝ) * (ctx.l * ctx.D.inp.t ^ (-nuPar)) := by
          refine add_le_add ?_ le_rfl
          have hrw : (2 * ctx.D.inp.t ^ (-(5 / 1000 : ℝ))) * ((3 + heClin2 ctx.D.c_D ctx.D.C_in ctx.D.inp.A_bound *
              (4 * ctx.D.inp.A_bound + ctx.D.C_in + 1)) * ctx.l ^ 2 * ctx.D.inp.t ^ (-(14 / 1000 : ℝ) * deltaPar)) =
              (2 * (3 + heClin2 ctx.D.c_D ctx.D.C_in ctx.D.inp.A_bound * (4 * ctx.D.inp.A_bound + ctx.D.C_in + 1)) *
                ctx.D.inp.t ^ (1 + ePar - 5 / 1000 - (14 / 1000 : ℝ) * deltaPar + nuPar)) * (ctx.l * ctx.D.inp.t ^ (-nuPar)) := by
            rw [show (2 * ctx.D.inp.t ^ (-(5 / 1000 : ℝ))) * ((3 + heClin2 ctx.D.c_D ctx.D.C_in ctx.D.inp.A_bound *
              (4 * ctx.D.inp.A_bound + ctx.D.C_in + 1)) * ctx.l ^ 2 * ctx.D.inp.t ^ (-(14 / 1000 : ℝ) * deltaPar)) =
              2 * (3 + heClin2 ctx.D.c_D ctx.D.C_in ctx.D.inp.A_bound * (4 * ctx.D.inp.A_bound + ctx.D.C_in + 1)) *
                (ctx.D.inp.t ^ (-(5 / 1000 : ℝ)) * ctx.l ^ 2 * ctx.D.inp.t ^ (-(14 / 1000 : ℝ) * deltaPar)) by ring, hexp]; ring
          rw [hrw]
          exact mul_le_mul_of_nonneg_right
            ((mul_le_mul_of_nonneg_left hgap (by positivity)).trans hC_tiny) (by positivity)
      _ = (1 / 2 : ℝ) * (ctx.l * ctx.D.inp.t ^ (-nuPar)) := by ring
  rw [hsplit]; change _ ≤ ctx.l * ctx.D.inp.t ^ (-nuPar); linarith only [hprim_le, hextra_le]

/-- Helper for Hyp 28: Conditional drift of `phiCur` at step `k`. -/
private lemma concrete_phi_condDrift_le (a : HeatBranchAddr ctx.M_init ctx.M_child ctx.J_max) (k : ℕ) :
    let proc := mkConcreteHeatProc ctx a
    let P := ctx.P_ext
    ∀ᵐ ω ∂(prodMeasure P),
      (prodMeasure P)[fun ω => (proc.run (k + 1) ω).phiCur - (proc.run k ω).phiCur | proc.filt k] ω ≤
        -(ctx.D.inp.t ^ (1 + ePar)) ^ 2 * (if (proc.run k ω).status = .active ∧ (proc.run k ω).isExtra = false then (1 : ℝ) else 0) +
          concreteErrPhi ctx a k ω := by
  intro proc P
  let φ_phi : HeatBranchState L ctx.D → Bool → ℝ := fun st s =>
    match proc.nextCoord st with
    | none => 0
    | some c => (proc.step st c s).phiCur - st.phiCur
  have hstep_eq : (fun ω => (proc.run (k + 1) ω).phiCur - (proc.run k ω).phiCur) = proc.stepObs φ_phi k := by
    funext ω; unfold AdaptiveQueryProcess.stepObs
    have hrun1 : proc.run (k + 1) ω = match proc.nextCoord (proc.run k ω) with
      | none => proc.run k ω
      | some c => proc.step (proc.run k ω) c (ω c) := by
      simp only [AdaptiveQueryProcess.run]; cases proc.nextCoord (proc.run k ω) <;> rfl
    rw [hrun1]
    cases hc : proc.nextCoord (proc.run k ω) <;> simp [φ_phi, hc]
  rw [hstep_eq]
  filter_upwards [proc.condExp_stepObs P k φ_phi] with ω hω
  rw [hω]
  by_cases hact : (richRun ctx a k ω).status = .active
  · obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp ((richRun_basic ctx a k ω).2.1 hact).2
    have hnc : proc.nextCoord (proc.run k ω) = some c := by
      rw [concreteProc_nextCoord_eq, ite_eq_left hact, hc]
    rw [hnc]; dsimp only [φ_phi]; rw [hnc]
    have hrec : recoverRich ctx a (proc.run k ω) = richRun ctx a k ω := by
      rw [concreteProc_run_eq_proj]; exact recoverRich_proj_eq ctx a k ω hact
    have hstep_phi : ∀ s : Bool, (proc.step (proc.run k ω) c s).phiCur =
        (richStepWith ctx a (richRun ctx a k ω) c s).phiVal := fun s => by
      rw [concreteProc_run_eq_proj]
      have hcond : (projBranchState ctx (richRun ctx a k ω)).status = .active ∧
          projBranchState ctx (recoverRich ctx a (projBranchState ctx (richRun ctx a k ω))) =
            projBranchState ctx (richRun ctx a k ω) ∧
          (recoverRich ctx a (projBranchState ctx (richRun ctx a k ω))).nextPivot = some c :=
        ⟨hact, by rw [recoverRich_proj_eq ctx a k ω hact], by rw [recoverRich_proj_eq ctx a k ω hact, hc]⟩
      dsimp only [proc, mkConcreteHeatProc, mkHeatBranchProcess]
      rw [ite_eq_left hcond, recoverRich_proj_eq ctx a k ω hact]
      rfl
    have hphi_old : (proc.run k ω).phiCur =
        ctx.safeScorePhi (richRun ctx a k ω).T_ext (richRun ctx a k ω).yCur (richRun ctx a k ω).G_full
          (richRun ctx a k ω).beta ((richRun ctx a k ω).rho0 * (richRun ctx a k ω).tau) := by
      rw [concreteProc_run_eq_proj]; exact (richRun_invariant ctx a k ω).hphi_eq (Or.inl hact)
    let Δ : Bool → ℝ := fun s =>
      ctx.safeScorePhi ((insert c (richRun ctx a k ω).readSet).image Subtype.val)
        (Function.update (richRun ctx a k ω).yCur c.1
          (((if s then heatTargetMag ctx.D.inp.lam ctx.D.inp.t_f else -heatTargetMag ctx.D.inp.lam ctx.D.inp.t_f : ℝ) : ℂ)))
        (heatUpdatedG (richRun ctx a k ω).G_full (extInQ ctx.D c)
          (heatXi ctx.D.inp.t (heatDelta (ctx.D.inp.b_ext c.1) ctx.D.inp.lam ctx.D.inp.t_f s) (ctx.D.inp.r_ext c.1)))
        (richRun ctx a k ω).beta ((richRun ctx a k ω).rho0 * (richRun ctx a k ω).tau) -
      ctx.safeScorePhi (richRun ctx a k ω).T_ext (richRun ctx a k ω).yCur (richRun ctx a k ω).G_full
        (richRun ctx a k ω).beta ((richRun ctx a k ω).rho0 * (richRun ctx a k ω).tau)
    have hphi_s : ∀ s : Bool, (proc.step (proc.run k ω) c s).phiCur - (proc.run k ω).phiCur ≤
        Δ s + (ctx.J_max : ℝ) * ctx.D.inp.t ^ (2400 : ℕ) := fun s => by
      rw [hstep_phi s, hphi_old]
      have hinv := (richStepWith_invariant ctx a (richRun ctx a k ω) (richRun_invariant ctx a k ω)
        hact c hc ((richRun_basic ctx a k ω).1 c hc).2 s).2
      have hT' : (insert c (richRun ctx a k ω).readSet).image Subtype.val =
          insert c.1 (richRun ctx a k ω).T_ext := Finset.image_insert _ _ _
      rw [← hT'] at hinv
      dsimp only [Δ]; linarith only [hinv]
    have hsum_le : ∑ s : Bool, P.margin c s * ((proc.step (proc.run k ω) c s).phiCur - (proc.run k ω).phiCur) ≤
        (∑ s : Bool, P.margin c s * Δ s) + (ctx.J_max : ℝ) * ctx.D.inp.t ^ (2400 : ℕ) := by
      calc _ ≤ ∑ s : Bool, P.margin c s * (Δ s + (ctx.J_max : ℝ) * ctx.D.inp.t ^ (2400 : ℕ)) :=
            Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (hphi_s s) (P.margin_nonneg c s)
        _ = (∑ s : Bool, P.margin c s * Δ s) + (∑ s : Bool, P.margin c s) * ((ctx.J_max : ℝ) * ctx.D.inp.t ^ (2400 : ℕ)) := by
            simp_rw [mul_add, Finset.sum_add_distrib, Finset.sum_mul]
        _ = _ := by rw [P.margin_sum_one c, one_mul]
    have hpkg := concrete_step_package_at ctx a hact hc
    unfold concreteErrPhi concreteErrPhiState; rw [hnc, hrec]; dsimp only
    by_cases hex : (richRun ctx a k ω).isExtra = false
    · have hcond : (proc.run k ω).status = .active ∧ (proc.run k ω).isExtra = false := by
        rw [concreteProc_run_eq_proj]; exact ⟨hact, hex⟩
      rw [ite_eq_left hcond, ite_eq_left hcond.2, mul_one]
      have h1 := hpkg.2.2.2.2.2.1 hex
      dsimp only [Δ, P] at hsum_le ⊢; dsimp only at h1
      change _ ≤ -(ctx.l ^ 2) + _
      linarith only [hsum_le, h1]
    · have hcond : ¬ ((proc.run k ω).status = .active ∧ (proc.run k ω).isExtra = false) := by
        rw [concreteProc_run_eq_proj]; intro h; exact hex h.2
      have hex' : ¬ ((proc.run k ω).isExtra = false) := by rw [concreteProc_run_eq_proj]; exact hex
      rw [ite_eq_right hcond, ite_eq_right hex', mul_zero, zero_add]
      have h1 := hpkg.2.2.2.2.2.2
      dsimp only [Δ, P] at hsum_le ⊢; dsimp only at h1
      linarith only [hsum_le, h1]
  · have hnc : proc.nextCoord (proc.run k ω) = none := by rw [concreteProc_nextCoord_eq, ite_eq_right hact]
    have hcond : ¬ ((proc.run k ω).status = .active ∧ (proc.run k ω).isExtra = false) := by
      rw [concreteProc_run_eq_proj]; intro h; exact hact h.1
    rw [hnc, ite_eq_right hcond]; unfold concreteErrPhi concreteErrPhiState; rw [hnc]; simp

/-- Verification of Channel 7 hypotheses (Hyps 22–28): Lyapunov potential bounds, `errPhi` sum, and conditional drift. -/
private lemma concrete_channel7_hyps_22_to_28 (a : HeatBranchAddr ctx.M_init ctx.M_child ctx.J_max) :
    let proc := mkConcreteHeatProc ctx a
    let P := ctx.P_ext
    let N := ctx.N
    (∀ k ≤ N, ∀ ω, -(10 * ctx.D.inp.t ^ (1 + ePar) * ctx.D.inp.t ^ (-nuPar)) ≤ (proc.run k ω).phiCur) ∧
    (∀ k ≤ N, ∀ ω, (proc.run k ω).phiCur ≤ ctx.D.inp.t ^ (-nuPar)) ∧
    (∀ k < N, ∀ ω, ((proc.run k ω).status = .active ∧ (proc.run k ω).isExtra = false) → (proc.run k ω).phiCur ≤ 0) ∧
    (∀ k < N, StronglyMeasurable[proc.filt k] (concreteErrPhi ctx a k)) ∧
    (∀ k < N, ∀ ω, 0 ≤ concreteErrPhi ctx a k ω) ∧
    (∀ ω, ∑ k ∈ Finset.range N, concreteErrPhi ctx a k ω ≤ ctx.D.inp.t ^ (1 + ePar) * ctx.D.inp.t ^ (-nuPar)) ∧
    (∀ k < N, ∀ᵐ ω ∂(prodMeasure P),
      (prodMeasure P)[fun ω => (proc.run (k + 1) ω).phiCur - (proc.run k ω).phiCur | proc.filt k] ω ≤
        -(ctx.D.inp.t ^ (1 + ePar)) ^ 2 * (if (proc.run k ω).status = .active ∧ (proc.run k ω).isExtra = false then (1 : ℝ) else 0) +
          concreteErrPhi ctx a k ω) := by
  intro proc P N
  have ht0 := ctx.D.inp.ht_pos; have hCin := ctx.D.hCin_ge1
  have hA := ctx.D.inp.hA_ge1; have hcD := ctx.D.hcD_pos
  have hl_pos : 0 < ctx.l := Real.rpow_pos_of_pos ht0 _
  have hClin2_pos : 0 < heClin2 ctx.D.c_D ctx.D.C_in ctx.D.inp.A_bound := by
    unfold heClin2; have := (heConsts_pos hcD hCin hA).2.2.2.2.2.2.2.2.2.2.2.2.2.2; positivity
  refine ⟨?_, ?_, ?_, ?_, ?_, concrete_errPhi_sum_le ctx a, fun k _ => concrete_phi_condDrift_le ctx a k⟩
  · intro k _ ω; rw [concreteProc_run_eq_proj]; exact (richRun_invariant ctx a k ω).hphi_lo
  · intro k _ ω; rw [concreteProc_run_eq_proj]; exact (richRun_invariant ctx a k ω).hphi_hi
  · intro k _ ω hact
    rw [concreteProc_run_eq_proj] at hact ⊢
    have hr := richRun_invariant ctx a k ω
    change (richRun ctx a k ω).phiVal ≤ 0
    rw [hr.hphi_eq (Or.inl hact.1)]
    exact ctx.safeScorePhi_nonpos_of_cap _ _ _ hr.hparams.2.2.1 (mul_pos hr.hparams.1 hr.hparams.2.2.2.1).le (hr.hP4 (Or.inl hact.1))
  · intro k _; exact proc.stronglyMeasurable_run_comp k (concreteErrPhiState ctx a)
  · intro k _ ω; unfold concreteErrPhi concreteErrPhiState
    cases proc.nextCoord (proc.run k ω) <;> dsimp only
    · exact le_rfl
    · split_ifs <;> positivity

/-! ### 4D. Concrete Master Conditional Failure Probability Bound (`concrete_heat_fail_prob_le`) -/

/-- **Unconditional Master Heat Failure Probability Theorem:**
For any uniform parameter tuple `(c_D, C_in, C_met, A_bound, B0)`, there exist uniform
`(C_cells, C_out, t_star)` such that on ANY concrete `HeatExecCtx L` matching those constants
with `D.inp.t ≤ t_star`:
1. `scheduleTau t J_max ≤ exp(-2 t^{-1.06})`,
2. `|HeatBranchAddr| ≤ exp(C_cells (1 + logClock t)²)`,
3. `prodMeasure ctx.P_ext (concreteTotalNumFail ctx) ≤ ENNReal.ofReal (Real.exp (-t^{-heatFailExp}))`! -/
theorem concrete_heat_fail_prob_le {c_D C_in C_met A_bound : ℝ} (B0 : ℕ)
    (hcD : 0 < c_D) (hCD : c_D ≤ C_in) (hCin : 1 ≤ C_in) (hCmet : 0 ≤ C_met) (hA : 1 ≤ A_bound) :
    ∃ (C_cells C_out t_star : ℝ), 0 ≤ C_cells ∧ 0 < C_out ∧ 0 < t_star ∧ t_star ≤ 1 / 2 ∧
      C_out = max (2 * (1 : ℝ) + 8) (10000 / (min c_D 1) ^ 4) ∧
      ∀ {L : ℕ} [NeZero L] (ctx : HeatExecCtx L),
        ctx.D.inp.t ≤ t_star →
        ctx.D.c_D = c_D → ctx.D.C_in = C_in → ctx.D.C_met = C_met →
        ctx.D.inp.A_bound = A_bound → ctx.D.inp.B0 = B0 →
        scheduleTau ctx.D.inp.t ctx.J_max ≤ Real.exp (-2 * ctx.D.inp.t ^ (-(106 / 100 : ℝ))) ∧
        ((Finset.univ : Finset (HeatBranchAddr ctx.M_init ctx.M_child ctx.J_max)).card : ℝ) ≤
          Real.exp (C_cells * (1 + logClock ctx.D.inp.t) ^ 2) ∧
        prodMeasure ctx.P_ext (concreteTotalNumFail ctx) ≤
          ENNReal.ofReal (Real.exp (-ctx.D.inp.t ^ (-heatFailExp))) := by
  have ⟨hCpt, _, _, _, hCc2, hCw, hCj, hCv2, hCvp, _, _, _, hCsj, hCsv, _⟩ := heConsts_pos hcD hCin hA
  have hCsv2 : 0 < heCsv2 c_D C_in A_bound := by unfold heCsv2; positivity
  obtain ⟨C_cells, C_out, t_star, hCc_nn, hCout_pos, hts_pos, hts_half, hmaster⟩ :=
    adaptive_heat_clearing_master_theorem B0 hcD hCD hCin hCmet hA
      hCpt hCc2 hCj hCv2 hCvp hCw hCsj hCsv2 zero_le_one
  refine ⟨C_cells, max (2 * (1 : ℝ) + 8) (10000 / (min c_D 1) ^ 4), t_star, hCc_nn,
    lt_of_lt_of_le (by positivity : (0 : ℝ) < 10000 / (min c_D 1) ^ 4) (le_max_right _ _),
    hts_pos, hts_half, rfl, ?_⟩
  intro L _ ctx ht_le hcDeq hCineq hCmeq hAeq hB0eq
  subst hcDeq; subst hCineq; subst hCmeq; subst hAeq; subst hB0eq
  have hm := hmaster ctx.D ht_le ctx.ht1 ctx.hpos rfl rfl rfl rfl rfl
  refine ⟨hm.1, hm.2.1, ?_⟩
  exact hm.2.2.1
    (mkConcreteHeatProc ctx) (concreteRawRow2 ctx) (concreteRawRow4 ctx) (concreteRawPair ctx)
    (concreteVRow ctx) (concreteVRow ctx) (concreteVPair ctx)
    (concreteRawScore ctx) (concreteVScore ctx) (concreteErrPhi ctx)
    (fun _ => ctx.D.inp.t ^ (-nuPar)) (concreteTotalNumFail ctx)
    (fun a => by
      have h1 := concrete_prestate_hyps_1_to_5 ctx a
      have h2 := concrete_channel4_hyps_6_to_17 ctx a
      have h3 := concrete_channel6_hyps_18_to_21 ctx a
      have h4 := concrete_channel7_hyps_22_to_28 ctx a
      exact ⟨h1.1, h1.2.1, h1.2.2.1, h1.2.2.2.1, h1.2.2.2.2,
        h2.1, h2.1, h2.2.1, h2.2.2.1, h2.2.2.1, h2.2.2.2.1,
        h2.2.2.2.2.1, h2.2.2.2.2.2.1, h2.2.2.2.2.2.2.1,
        h2.2.2.2.2.2.2.2.1, h2.2.2.2.2.2.2.2.2.1, h2.2.2.2.2.2.2.2.2.2,
        h3.1, h3.2.1, h3.2.2.1, h3.2.2.2,
        h4.1, h4.2.1, h4.2.2.1, h4.2.2.2.1, h4.2.2.2.2.1, h4.2.2.2.2.2.1, h4.2.2.2.2.2.2⟩)
    (fun ω hω => by
      rcases Set.mem_iUnion.mp hω with ⟨a, ha⟩
      refine Set.mem_iUnion.mpr ⟨a, ?_⟩
      dsimp only [concreteBranchFail, HeatExecCtx.P_ext, HeatExecCtx.N] at ha ⊢
      convert ha
      · cases (mkConcreteHeatProc ctx a).nextCoord _ <;> rfl
      · cases (mkConcreteHeatProc ctx a).nextCoord _ <;> rfl
      · cases (mkConcreteHeatProc ctx a).nextCoord _ <;> rfl
      · congr 1; funext i j; congr 1; funext st s p
        by_cases h : st.status = HeatStopStatus.active ∧ st.isExtra = false
        · simp only [h, and_self, ↓reduceIte]; cases (mkConcreteHeatProc ctx a).nextCoord st <;> rfl
        · simp only [h, ↓reduceIte])

end ConcreteChannelsAndFailProb

end

end Anderson3D.HeatExec
