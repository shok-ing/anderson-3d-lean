import Anderson3D.ReplayDAG

/-!
# Anderson3D Multiscale Induction, Pending Ancestry, `(V, Y)` Split & Pure AC Spectrum (`M5`)

Part 2 of M5 (`Anderson3D.Multiscale`):
1. **Inductive `m`-Stage Legal Execution**:
   Wires `Stage0Discharge.mkStage0StartData` + `StageState.initStageState_legal` at `s = 0` and
   `StageTrans.single_stage_transition` across every `s → s + 1`, yielding a concrete legal
   stage-`H.m` state family `finalStageState` outside `finalStageCuts`.
2. **Late-Reversal Spatial Count Alarms, Pending-Ancestry BFS, Greedy Separation & Clearing Marks**:

   Wires `StageState.flipProductSpace_siteFlipTail_le` + `ResetGeom.spatial_count_alarm_prob_le`
   to prove `Pr(SpatialAlarm_j(y)) ≤ exp(-PPar * z_j)`, builds the recursive witness `pendWitness`
   with `ResetGeom.exists_separated_ancestors`, `ResetGeom.pending_covering_event_prob_le`, and
   `ResetGeom.pending_witness_prob_induction` to prove `Pr(PendWit_j(x)) ≤ exp(-AtailPar * z_j)`,
   splits `PendWit` and clearing marks `D_j` (`ResetGeom.clearing_mark_prob_le`) into flip-only
   and stretched-exponential numerical parts.
3. **Post-Cutoff Global Discard & Simultaneous Path-Hitting Survival**:
   Wires `ResetGeom.feasible_ancestor_simultaneous_failure_bound` + `ResetGeom.global_discard_prob_le`
   for `Pr(GlobalDiscard) ≤ C * t_m^{AtailPar / 2 - 61}`, and `ResetGeom.no_retained_all_terminal_fwdPath`
   + `StageState.mem_torusGoodSet_compl_iff_fwdPath` for energy-independent path covering.
4. **`z_j ≤ b log(1/t_m)` Omission-Mask `(V, Y)` Split & Bolzano–Weierstrass Extension**:
   Uses `b = 1/250` (`b * K0Par = 6/125 < 1/20`), builds `V η a` (flip-only, conditional marginal
   `≤ 1/3584`, `Vol ≤ 27 * t_m^{-3/10}`, exact `0` covariance outside `Near` via `aux_flipOnly_cov_zero`)
   and `Y η a` (unconditional expectation `≤ C_Y (exp(-c_Y n^ζ) + t_m^θ)`), extracts `(A, d, U)`
   via `StageState.legal_endpoint_implies_realize`, and extends to EVERY `E ∈ Set.Ioo u v` via
   `StageState.realize_extend_to_all_Ioo`.
5. **Master End-to-End Wire Into `TraceOrliczBridge.ae_pure_ac_and_full_spectrum_of_torus_omission_masks`**:

   Exports `anderson3d_pure_AC_of_stage_replay_inputs`.

No `sorry`, no extra hypotheses, no custom axioms.
-/

namespace Anderson3D.Multiscale

open scoped BigOperators ENNReal NNReal Matrix ComplexOrder
open Filter MeasureTheory Set Topology
open Anderson3D
open Anderson3D.StageState
open Anderson3D.Stage0Discharge
open Anderson3D.StageTrans
open AndersonTools

noncomputable section

/-!
================================================================================
## Section 1: Inductive `m`-Stage Legal Execution
================================================================================
-/

section InductiveExecution

/-- Inductive accumulator holding the legal global state family and finite cut set at stage `s`. -/
structure StageExecAcc (P : ScaleParams) (H : HorizonConfig P)
    (η : Torus3D H.L → Bool) (s : ℕ) where
  state : ℝ → GlobalStageState H.L
  cuts : Finset ℝ
  legal : ∀ E ∈ Set.Ioo P.u P.v, E ∉ (cuts : Set ℝ) →
    (state E).stage = s ∧ LegalStageBoundary P H η (state E)
  evalE : ∀ E ∈ Set.Ioo P.u P.v, E ∉ (cuts : Set ℝ) → (state E).E = E

/-- Base stage `s = 0` initialized unconditionally from `Stage0StartData` via `initStageState_legal`. -/
def stage0ExecAcc (P : ScaleParams) (H : HorizonConfig P)
    (S0 : Stage0StartData P H) (η : Torus3D H.L → Bool) : StageExecAcc P H η 0 where
  state := StageState.initStageState P H S0
  cuts := S0.initCuts
  legal := fun _ hE _ => ⟨rfl, StageState.initStageState_legal P H S0 η hE⟩
  evalE := fun _ _ _ => rfl

/-- Single inductive step `s → s + 1` dispatching via `StageTrans.single_stage_transition`. -/
def stageStepExecAcc (P : ScaleParams) (H : HorizonConfig P) (I : StageReplayInputs P H)
    (ω : FullOmega H.L H.m I.PrivCoord I.PrivVal) (s : Fin H.m)
    (acc : StageExecAcc P H (fullOmegaTrueSign ω) s.val) :
    StageExecAcc P H (fullOmegaTrueSign ω) (s.val + 1) :=
  let out : StageTransitionOutput P H (fullOmegaTrueSign ω) s.val :=
    StageTrans.single_stage_transition P H (fullOmegaTrueSign ω) s.val
      (fun hclear =>
        let pre := I.sw.runSweepReset ω s acc.state acc.cuts acc.legal
        I.cm.runCommitReset ω s hclear pre.nextState pre.stageCuts pre.legal_next)
      (fun _ => I.sw.runSweepReset ω s acc.state acc.cuts acc.legal)
  { state := out.nextState
    cuts := out.stageCuts
    legal := out.legal_next
    evalE := fun E hE hnc => by
      by_cases hclear : s.val + 1 ≤ H.J_clear
      · have hout : out = I.cm.runCommitReset ω s hclear
            (I.sw.runSweepReset ω s acc.state acc.cuts acc.legal).nextState
            (I.sw.runSweepReset ω s acc.state acc.cuts acc.legal).stageCuts
            (I.sw.runSweepReset ω s acc.state acc.cuts acc.legal).legal_next := by
          dsimp only [out, StageTrans.single_stage_transition]
          exact dite_eq_left hclear
        rw [hout] at hnc ⊢
        exact I.cm.commitEvalE_eq ω s hclear _ _ _
          (fun E' hE' hnc' => I.sw.evalE_eq ω s acc.state acc.cuts acc.legal acc.evalE E' hE' hnc')
          E hE hnc
      · have hout : out = I.sw.runSweepReset ω s acc.state acc.cuts acc.legal := by
          dsimp only [out, StageTrans.single_stage_transition]
          exact dite_eq_right hclear
        rw [hout] at hnc ⊢
        exact I.sw.evalE_eq ω s acc.state acc.cuts acc.legal acc.evalE E hE hnc }

/-- Concrete `k`-stage legal execution (`0 ≤ k ≤ H.m`) obtained by iterating `stageStepExecAcc`. -/
def runMultiscaleStages (P : ScaleParams) (H : HorizonConfig P) (S0 : Stage0StartData P H)
    (I : StageReplayInputs P H) (ω : FullOmega H.L H.m I.PrivCoord I.PrivVal) :
    ∀ k : ℕ, k ≤ H.m → StageExecAcc P H (fullOmegaTrueSign ω) k
  | 0, _ => stage0ExecAcc P H S0 (fullOmegaTrueSign ω)
  | k + 1, hk =>
    stageStepExecAcc P H I ω ⟨k, Nat.lt_of_succ_le hk⟩
      (runMultiscaleStages P H S0 I ω k (Nat.le_of_succ_le hk))

/-- Stage-`H.m` global state family produced by the concrete `m`-stage induction. -/
def finalStageState (P : ScaleParams) (H : HorizonConfig P) (S0 : Stage0StartData P H)
    (I : StageReplayInputs P H) (ω : FullOmega H.L H.m I.PrivCoord I.PrivVal) :
    ℝ → GlobalStageState H.L :=
  (runMultiscaleStages P H S0 I ω H.m le_rfl).state

/-- Stage-`H.m` finite energy cut set produced by the concrete `m`-stage induction. -/
def finalStageCuts (P : ScaleParams) (H : HorizonConfig P) (S0 : Stage0StartData P H)
    (I : StageReplayInputs P H) (ω : FullOmega H.L H.m I.PrivCoord I.PrivVal) : Finset ℝ :=
  (runMultiscaleStages P H S0 I ω H.m le_rfl).cuts

/-- Unconditional legality of `finalStageState` on every open cell `E ∈ (u, v) \ finalStageCuts`. -/
theorem finalStage_legal (P : ScaleParams) (H : HorizonConfig P) (S0 : Stage0StartData P H)
    (I : StageReplayInputs P H) (ω : FullOmega H.L H.m I.PrivCoord I.PrivVal)
    {E : ℝ} (hE : E ∈ Set.Ioo P.u P.v) (hnc : E ∉ (finalStageCuts P H S0 I ω : Set ℝ)) :
    (finalStageState P H S0 I ω E).stage = H.m ∧
      LegalStageBoundary P H (fullOmegaTrueSign ω) (finalStageState P H S0 I ω E) :=
  (runMultiscaleStages P H S0 I ω H.m le_rfl).legal E hE hnc

/-- Energy label preservation at stage `H.m` on every open cell `E ∈ (u, v) \ finalStageCuts`. -/
theorem finalStage_evalE (P : ScaleParams) (H : HorizonConfig P) (S0 : Stage0StartData P H)
    (I : StageReplayInputs P H) (ω : FullOmega H.L H.m I.PrivCoord I.PrivVal)
    {E : ℝ} (hE : E ∈ Set.Ioo P.u P.v) (hnc : E ∉ (finalStageCuts P H S0 I ω : Set ℝ)) :
    (finalStageState P H S0 I ω E).E = E :=
  (runMultiscaleStages P H S0 I ω H.m le_rfl).evalE E hE hnc

end InductiveExecution

/-!
================================================================================
## Section 2: Elementary Exponential / Power / Stretched-Tail Helpers
================================================================================
-/

section ElementaryAsymptotics

lemma clock_le_clock0 (P : ScaleParams) (H : HorizonConfig P) (j : ℕ) :
    H.clock j ≤ H.clock 0 := by
  unfold HorizonConfig.clock Replay.clockM
  rw [pow_zero, mul_one]
  exact mul_le_of_le_one_right (Replay.lambdaSq_nonneg P.hq0 P.hq_lt1 H.hm_pos)
    (pow_le_one₀ P.hq0.le P.hq_lt1.le)

lemma clock_anti (P : ScaleParams) (H : HorizonConfig P) {a b : ℕ} (hab : a ≤ b) :
    H.clock b ≤ H.clock a := by
  unfold HorizonConfig.clock Replay.clockM
  exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one P.hq0.le P.hq_lt1.le hab)
    (Replay.lambdaSq_nonneg P.hq0 P.hq_lt1 H.hm_pos)

lemma clock_eq_clock0_mul_pow (P : ScaleParams) (H : HorizonConfig P) (j : ℕ) :
    H.clock j = Replay.clock (H.clock 0) P.q j := by
  unfold HorizonConfig.clock Replay.clock Replay.clockM; simp

/-- Polynomial-log prefactor absorbed by any stretched exponential margin via
`Replay.stretched_exp_absorption`. -/
lemma poly_log_mul_exp_neg_rpow_le {C_pre p_pow c_e c_t γ : ℝ}
    (hC : 0 ≤ C_pre) (hp : 0 ≤ p_pow) (hct : c_t < c_e) (hγ : 0 < γ) :
    ∃ t_star : ℝ, 0 < t_star ∧ t_star ≤ 1 / 2 ∧
      ∀ t : ℝ, 0 < t → t ≤ t_star →
        C_pre * (1 + Replay.logClock t) * t ^ (-p_pow) * Real.exp (-c_e * t ^ (-γ)) ≤
          Real.exp (-c_t * t ^ (-γ)) := by
  let C_w : ℝ := C_pre + 1 + p_pow
  have hCw : 0 ≤ C_w := by dsimp only [C_w]; positivity
  let t_abs : ℝ := Real.exp (-(C_w / ((c_e - c_t) * (min 1 (γ / 4)) ^ 4)))
  let t_star : ℝ := min (1 / 2) t_abs
  refine ⟨t_star, lt_min (by norm_num) (Real.exp_pos _), min_le_left _ _, fun t ht0 ht_le => ?_⟩
  have ht1 : t ≤ 1 := ht_le.trans ((min_le_left _ _).trans (by norm_num))
  have hz_nn : 0 ≤ Replay.logClock t := Real.log_nonneg ((one_le_div ht0).mpr ht1)
  have h1z_ge1 : 1 ≤ 1 + Replay.logClock t := by linarith
  have hpref : C_pre * (1 + Replay.logClock t) * t ^ (-p_pow) ≤
      Real.exp (C_w * (1 + Replay.logClock t) ^ 3) := by
    have h1 : C_pre * (1 + Replay.logClock t) ≤ Real.exp ((C_pre + 1) * (1 + Replay.logClock t)) := by
      have hlin : C_pre * (1 + Replay.logClock t) ≤ (C_pre + 1) * (1 + Replay.logClock t) := by
        nlinarith
      linarith [Real.add_one_le_exp ((C_pre + 1) * (1 + Replay.logClock t))]
    have h2 : t ^ (-p_pow) = Real.exp (p_pow * Replay.logClock t) := by
      unfold Replay.logClock
      rw [Real.log_div one_ne_zero ht0.ne', Real.log_one, zero_sub, Real.rpow_def_of_pos ht0]
      congr 1; ring
    have h3 : (C_pre + 1) * (1 + Replay.logClock t) + p_pow * Replay.logClock t ≤
        C_w * (1 + Replay.logClock t) ^ 3 := by
      have hcube : 1 + Replay.logClock t ≤ (1 + Replay.logClock t) ^ 3 :=
        le_self_pow₀ h1z_ge1 (by norm_num)
      have hlin2 : (C_pre + 1) * (1 + Replay.logClock t) + p_pow * Replay.logClock t ≤
          C_w * (1 + Replay.logClock t) := by dsimp only [C_w]; nlinarith
      exact hlin2.trans (mul_le_mul_of_nonneg_left hcube hCw)
    calc C_pre * (1 + Replay.logClock t) * t ^ (-p_pow)
        ≤ Real.exp ((C_pre + 1) * (1 + Replay.logClock t)) * Real.exp (p_pow * Replay.logClock t) := by
          rw [h2]; exact mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
      _ = Real.exp ((C_pre + 1) * (1 + Replay.logClock t) + p_pow * Replay.logClock t) :=
          (Real.exp_add _ _).symm
      _ ≤ Real.exp (C_w * (1 + Replay.logClock t) ^ 3) := Real.exp_le_exp.mpr h3
  have habs := Replay.stretched_exp_absorption hCw hct hγ ht0 (ht_le.trans (min_le_right _ _))
  calc C_pre * (1 + Replay.logClock t) * t ^ (-p_pow) * Real.exp (-c_e * t ^ (-γ))
      ≤ Real.exp (C_w * (1 + Replay.logClock t) ^ 3) * Real.exp (-c_e * t ^ (-γ)) :=
        mul_le_mul_of_nonneg_right hpref (Real.exp_pos _).le
    _ ≤ Real.exp (-c_t * t ^ (-γ)) := habs

/-- Any stretched exponential `exp(-c_e t^{-γ})` beats any polynomial `exp(-P_exp * logClock t)` for small `t`. -/
lemma exp_neg_rpow_le_exp_neg_mul_log {c_e γ P_exp : ℝ} (hc : 0 < c_e) (hγ : 0 < γ)
    (hP : 0 ≤ P_exp) :
    ∃ t_star : ℝ, 0 < t_star ∧ t_star ≤ 1 / 2 ∧
      ∀ t : ℝ, 0 < t → t ≤ t_star →
        Real.exp (-c_e * t ^ (-γ)) ≤ Real.exp (-(P_exp * Replay.logClock t)) := by
  obtain ⟨t_star, hts, hts_half, hbd⟩ :=
    poly_log_mul_exp_neg_rpow_le (C_pre := 1) (p_pow := P_exp) (c_e := c_e) (c_t := 0) (γ := γ)
      zero_le_one hP hc hγ
  refine ⟨t_star, hts, hts_half, fun t ht0 ht_le => ?_⟩
  have ht1 : t ≤ 1 := ht_le.trans (hts_half.trans (by norm_num))
  have hz_nn : 0 ≤ Replay.logClock t := Real.log_nonneg ((one_le_div ht0).mpr ht1)
  have h1 := hbd t ht0 ht_le
  rw [neg_zero, zero_mul, Real.exp_zero, one_mul] at h1
  have h2 : t ^ (-P_exp) * Real.exp (-c_e * t ^ (-γ)) ≤ 1 := by
    have hnn : 0 ≤ t ^ (-P_exp) * Real.exp (-c_e * t ^ (-γ)) := by positivity
    nlinarith
  have h3 : Real.exp (-c_e * t ^ (-γ)) ≤ (t ^ (-P_exp))⁻¹ := by
    rw [← one_div, le_div_iff₀ (Real.rpow_pos_of_pos ht0 _), mul_comm]; exact h2
  have hrew : Real.exp (-(P_exp * Replay.logClock t)) = (t ^ (-P_exp))⁻¹ := by
    unfold Replay.logClock
    rw [Real.log_div one_ne_zero ht0.ne', Real.log_one, zero_sub,
      Real.rpow_def_of_pos ht0, ← Real.exp_neg]
    congr 1; ring
  rwa [hrew]

/-- Constant absorption into a strict power slack `β₁ < β₂`: `C * t^{β₂} ≤ t^{β₁}` for small `t`. -/
lemma const_mul_rpow_le_rpow {C β₁ β₂ : ℝ} (_hC : 0 ≤ C) (hβ : β₁ < β₂) :
    ∃ t_star : ℝ, 0 < t_star ∧ t_star ≤ 1 / 2 ∧
      ∀ t : ℝ, 0 < t → t ≤ t_star → C * t ^ β₂ ≤ t ^ β₁ := by
  have hd : 0 < β₂ - β₁ := sub_pos.mpr hβ
  let M : ℝ := max 1 C
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left 1 C)
  let t_star : ℝ := min (1 / 2) (M ^ (-(1 / (β₂ - β₁))))
  refine ⟨t_star, lt_min (by norm_num) (Real.rpow_pos_of_pos hM_pos _), min_le_left _ _,
    fun t ht0 ht_le => ?_⟩
  have ht_M : t ≤ M ^ (-(1 / (β₂ - β₁))) := ht_le.trans (min_le_right _ _)
  have hpow : t ^ (β₂ - β₁) ≤ M⁻¹ := by
    have h1 := Real.rpow_le_rpow ht0.le ht_M hd.le
    rw [← Real.rpow_mul hM_pos.le,
      show -(1 / (β₂ - β₁)) * (β₂ - β₁) = -1 by field_simp [hd.ne'],
      Real.rpow_neg_one] at h1
    exact h1
  have hCM : C * t ^ (β₂ - β₁) ≤ 1 := by
    calc C * t ^ (β₂ - β₁) ≤ M * M⁻¹ :=
          mul_le_mul (le_max_right 1 C) hpow (Real.rpow_nonneg ht0.le _) hM_pos.le
      _ = 1 := mul_inv_cancel₀ hM_pos.ne'
  calc C * t ^ β₂ = (C * t ^ (β₂ - β₁)) * t ^ β₁ := by
        rw [mul_assoc, ← Real.rpow_add ht0]; congr 2; ring
    _ ≤ 1 * t ^ β₁ := mul_le_mul_of_nonneg_right hCM (Real.rpow_nonneg ht0.le _)
    _ = t ^ β₁ := one_mul _

/-- Stretched-exponential tail sum bound along geometric clocks `t_j = t_0 q^j`:
`∑_{j ∈ Ico k (m+1)} exp(-c * t_j^{-ξ}) ≤ (1 - exp(-c (q^{-ξ} - 1)))⁻¹ * exp(-c * t_k^{-ξ})`. -/
lemma stretched_exp_clock_tail_sum_le {t0 q c ξ : ℝ} (ht0 : 0 < t0) (hq0 : 0 < q) (hq1 : q < 1)
    (hc : 0 < c) (hξ : 0 < ξ) {k m : ℕ} (htk1 : Replay.clock t0 q k ≤ 1) :
    ∑ j ∈ Finset.Ico k (m + 1), Real.exp (-c * (Replay.clock t0 q j) ^ (-ξ)) ≤
      (1 - Real.exp (-c * (q ^ (-ξ) - 1)))⁻¹ * Real.exp (-c * (Replay.clock t0 q k) ^ (-ξ)) := by
  have hqneg_gt1 : 1 < q ^ (-ξ) := by
    rw [Real.rpow_neg hq0.le]
    exact one_lt_inv_iff₀.mpr ⟨Real.rpow_pos_of_pos hq0 _, Real.rpow_lt_one hq0.le hq1 hξ⟩
  let δ : ℝ := q ^ (-ξ) - 1
  have hδ_pos : 0 < δ := sub_pos.mpr hqneg_gt1
  let ρ : ℝ := Real.exp (-c * δ)
  have hρ_pos : 0 < ρ := Real.exp_pos _
  have hρ_lt1 : ρ < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
  have h1ρ_pos : 0 < 1 - ρ := sub_pos.mpr hρ_lt1
  have htk_pos : 0 < Replay.clock t0 q k := mul_pos ht0 (pow_pos hq0 k)
  have htk_inv_ge1 : 1 ≤ (Replay.clock t0 q k) ^ (-ξ) := by
    have := Real.rpow_le_rpow_of_nonpos htk_pos htk1 (neg_nonpos.mpr hξ.le)
    simpa using this
  have hterm : ∀ i : ℕ,
      Real.exp (-c * (Replay.clock t0 q (k + i)) ^ (-ξ)) ≤
        Real.exp (-c * (Replay.clock t0 q k) ^ (-ξ)) * ρ ^ i := fun i => by
    have hclk : Replay.clock t0 q (k + i) = Replay.clock t0 q k * q ^ i := by
      unfold Replay.clock; rw [pow_add]; ring
    have hpow : (Replay.clock t0 q (k + i)) ^ (-ξ) =
        (Replay.clock t0 q k) ^ (-ξ) * (q ^ (-ξ)) ^ i := by
      rw [hclk, Real.mul_rpow htk_pos.le (pow_nonneg hq0.le i), ← Real.rpow_natCast q i,
        ← Real.rpow_mul hq0.le, mul_comm (i : ℝ) (-ξ), Real.rpow_mul hq0.le, Real.rpow_natCast]
    have hbern : 1 + (i : ℝ) * δ ≤ (q ^ (-ξ)) ^ i := by
      clear hclk hpow
      have hq_eq : q ^ (-ξ) = 1 + δ := by dsimp only [δ]; ring
      rw [hq_eq]
      induction i with
      | zero => simp
      | succ n ih =>
        rw [pow_succ]; push_cast
        have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
        nlinarith [mul_nonneg hn hδ_pos.le]
    have hge : (Replay.clock t0 q k) ^ (-ξ) + (i : ℝ) * δ ≤
        (Replay.clock t0 q (k + i)) ^ (-ξ) := by
      rw [hpow]
      have h1 : (Replay.clock t0 q k) ^ (-ξ) * (1 + (i : ℝ) * δ) ≤
          (Replay.clock t0 q k) ^ (-ξ) * (q ^ (-ξ)) ^ i :=
        mul_le_mul_of_nonneg_left hbern (Real.rpow_nonneg htk_pos.le _)
      nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) i) hδ_pos.le]
    have hexp_eq : Real.exp (-c * (Replay.clock t0 q k) ^ (-ξ)) * ρ ^ i =
        Real.exp (-c * ((Replay.clock t0 q k) ^ (-ξ) + (i : ℝ) * δ)) := by
      dsimp only [ρ]
      rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring
    rw [hexp_eq]
    exact Real.exp_le_exp.mpr (by nlinarith)
  rw [Finset.sum_Ico_eq_sum_range]
  calc ∑ i ∈ Finset.range (m + 1 - k), Real.exp (-c * (Replay.clock t0 q (k + i)) ^ (-ξ))
      ≤ ∑ i ∈ Finset.range (m + 1 - k), Real.exp (-c * (Replay.clock t0 q k) ^ (-ξ)) * ρ ^ i :=
        Finset.sum_le_sum fun i _ => hterm i
    _ = Real.exp (-c * (Replay.clock t0 q k) ^ (-ξ)) * ∑ i ∈ Finset.range (m + 1 - k), ρ ^ i := by
        rw [← Finset.mul_sum]
    _ ≤ Real.exp (-c * (Replay.clock t0 q k) ^ (-ξ)) * (1 - ρ)⁻¹ := by
        refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
        rw [geom_sum_eq hρ_lt1.ne,
          show (ρ ^ (m + 1 - k) - 1) / (ρ - 1) = (1 - ρ ^ (m + 1 - k)) / (1 - ρ) by
            field_simp [sub_ne_zero.mpr hρ_lt1.ne, sub_ne_zero.mpr hρ_lt1.ne']; ring,
          inv_eq_one_div]
        exact div_le_div_of_nonneg_right (by linarith [pow_nonneg hρ_pos.le (m + 1 - k)]) h1ρ_pos.le
    _ = (1 - Real.exp (-c * (q ^ (-ξ) - 1)))⁻¹ * Real.exp (-c * (Replay.clock t0 q k) ^ (-ξ)) := by
        dsimp only [ρ, δ]; ring

end ElementaryAsymptotics

/-!
================================================================================
## Section 3: Late-Reversal Spatial Count Alarms, Pending-Ancestry Induction
& Clearing Mark Flip/Numerical Split
================================================================================
-/

section PendingAncestryAndClearingMarks

/-- Site-grouped flip product space over `Torus3D L` (grouping each site's `Fin (m - 1)` flip coins
into a single fiber) so `ResetGeom.spatial_count_alarm_prob_le` applies directly. -/
def siteGroupedFlipSpace (L : ℕ) [NeZero L] (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) (m : ℕ) :
    Replay.FiniteProductSpace (Torus3D L) (fun _ => Fin (m - 1) → Bool) where
  margin _ f := ∏ i : Fin (m - 1), Replay.flipStepWeight q (i.val + 1) (f i)
  margin_nonneg _ f := Finset.prod_nonneg fun i _ => Replay.flipStepWeight_nonneg hq0 hq1 (i.val + 1) (f i)
  margin_sum_one _ := by
    rw [← Fintype.prod_sum (f := fun (i : Fin (m - 1)) (b : Bool) => Replay.flipStepWeight q (i.val + 1) b)]
    exact Finset.prod_eq_one fun i _ => Replay.flipStepWeight_sum q (i.val + 1)

private def curryFlipEquiv (L m : ℕ) :
    ((Torus3D L × Fin (m - 1)) → Bool) ≃ (Torus3D L → Fin (m - 1) → Bool) :=
  Equiv.curry (Torus3D L) (Fin (m - 1)) Bool

private lemma siteGroupedFlipSpace_prob_eq (L : ℕ) [NeZero L] (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1)
    (m : ℕ) (f : (Torus3D L × Fin (m - 1)) → Bool) :
    (siteGroupedFlipSpace L q hq0 hq1 m).prob (curryFlipEquiv L m f) =
      (StageState.flipProductSpace L q hq0 hq1 m).prob f := by
  unfold Replay.FiniteProductSpace.prob siteGroupedFlipSpace StageState.flipProductSpace
  exact (Fintype.prod_prod_type (fun p : Torus3D L × Fin (m - 1) =>
    Replay.flipStepWeight q (p.2.val + 1) (f p))).symm

/-- Exact late-stage geometric ratio bound: whenever `1 ≤ j` and `t_j^a < λ_m`,
`q^{j - 1} ≤ q⁻¹ * t_j^{1 - 2a}`. -/
lemma late_stage_q_pow_le (P : ScaleParams) (H : HorizonConfig P) {j : ℕ}
    (hj1 : 1 ≤ j) (hlate : (H.clock j) ^ Freedman.aPar < H.lam) :
    P.q ^ (j - 1) ≤ P.q⁻¹ * (H.clock j) ^ (1 - 2 * Freedman.aPar) := by
  have htj : 0 < H.clock j := H.clock_pos j
  have hlam_sq : (H.clock j) ^ (2 * Freedman.aPar) < H.lam ^ 2 := by
    have hsq := pow_lt_pow_left₀ hlate (Real.rpow_nonneg htj.le _) two_ne_zero
    rwa [← Real.rpow_natCast ((H.clock j) ^ Freedman.aPar) 2, ← Real.rpow_mul htj.le,
      mul_comm Freedman.aPar _, Nat.cast_ofNat] at hsq
  have hlam_pos : 0 < H.lam ^ 2 := lt_of_le_of_lt (Real.rpow_nonneg htj.le _) hlam_sq
  have hclk_eq : H.clock j = H.lam ^ 2 * P.q ^ j := by rw [H.lam_sq]; rfl
  have hqj : P.q ^ j ≤ (H.clock j) ^ (1 - 2 * Freedman.aPar) := by
    have h1 : P.q ^ j = H.clock j / H.lam ^ 2 := by
      rw [hclk_eq, mul_div_cancel_left₀ _ hlam_pos.ne']
    rw [h1]
    calc H.clock j / H.lam ^ 2
        ≤ H.clock j / (H.clock j) ^ (2 * Freedman.aPar) :=
          div_le_div_of_nonneg_left htj.le (Real.rpow_pos_of_pos htj _) hlam_sq.le
      _ = (H.clock j) ^ (1 - 2 * Freedman.aPar) := by
          rw [Real.rpow_sub htj, Real.rpow_one]
  have hpow : P.q ^ (j - 1) = P.q⁻¹ * P.q ^ j := by
    have hsucc : j = (j - 1) + 1 := by omega
    conv_rhs => rw [hsucc, pow_succ', ← mul_assoc, inv_mul_cancel₀ P.hq0.ne', one_mul]
  rw [hpow]
  exact mul_le_mul_of_nonneg_left hqj (inv_nonneg.mpr P.hq0.le)

/-- Late-stage single-site flip tail bound `Pr(U_j(x)) ≤ (2 q (1 - q))⁻¹ t_j^{1 - 2a}`
(via `StageState.flipProductSpace_siteFlipTail_le`). -/
theorem late_siteFlipTail_prob_le (P : ScaleParams) (H : HorizonConfig P) {j : ℕ}
    (hj1 : 1 ≤ j) (hlate : (H.clock j) ^ Freedman.aPar < H.lam) (x : Torus3D H.L) :
    (StageState.flipProductSpace H.L P.q P.hq0 P.hq_lt1 H.m).eventProb
        (StageState.siteFlipTailEvent H.L H.m j x) ≤
      (2 * P.q * (1 - P.q))⁻¹ * (H.clock j) ^ (1 - 2 * Freedman.aPar) := by
  have h1 := StageState.flipProductSpace_siteFlipTail_le H.L P.q P.hq0 P.hq_lt1 H.m j x
  have h2 := late_stage_q_pow_le P H hj1 hlate
  have hden : 0 < 2 * (1 - P.q) := mul_pos two_pos (sub_pos.mpr P.hq_lt1)
  calc (StageState.flipProductSpace H.L P.q P.hq0 P.hq_lt1 H.m).eventProb
          (StageState.siteFlipTailEvent H.L H.m j x)
      ≤ P.q ^ (j - 1) / (2 * (1 - P.q)) := h1
    _ ≤ (P.q⁻¹ * (H.clock j) ^ (1 - 2 * Freedman.aPar)) / (2 * (1 - P.q)) :=
        div_le_div_of_nonneg_right h2 hden.le
    _ = (2 * P.q * (1 - P.q))⁻¹ * (H.clock j) ^ (1 - 2 * Freedman.aPar) := by
        field_simp [P.hq0.ne', (sub_pos.mpr P.hq_lt1).ne']

/-- Flip-coordinate support of `spatialCountAlarmFlipEvent`: depends ONLY on flip sites in `B₁(y, R)`. -/
lemma spatialCountAlarmFlipEvent_dependsOnlyOn (L m j : ℕ) [NeZero L] (R : ℕ) (y : Torus3D L) :
    ResetGeom.dependsOnlyOn
      ((Finset.univ.filter fun u : Torus3D L => ResetGeom.torusL1Dist L y u ≤ R) ×ˢ
        (Finset.univ : Finset (Fin (m - 1))))
      (spatialCountAlarmFlipEvent L m j R y) := by
  intro f₁ f₂ hagree
  simp only [spatialCountAlarmFlipEvent, Finset.mem_filter, Finset.mem_univ, true_and]
  have hflt : ((Finset.univ.filter fun x : Torus3D L => ResetGeom.torusL1Dist L y x ≤ R).filter
        fun x => f₁ ∈ StageState.siteFlipTailEvent L m j x) =
      ((Finset.univ.filter fun x : Torus3D L => ResetGeom.torusL1Dist L y x ≤ R).filter
        fun x => f₂ ∈ StageState.siteFlipTailEvent L m j x) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, StageState.siteFlipTailEvent]
    refine and_congr_right fun hx => exists_congr fun i => and_congr_right fun _ => ?_
    rw [hagree (x, i) (Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩,
      Finset.mem_univ _⟩)]
  rw [hflt]

/-- Flip-coordinate support of `ordInstallFlipEvent`: depends ONLY on flip sites in `B₁(v, R)`. -/
lemma ordInstallFlipEvent_dependsOnlyOn (L m j : ℕ) [NeZero L] (R : ℕ) (v : Torus3D L) :
    ResetGeom.dependsOnlyOn
      ((Finset.univ.filter fun u : Torus3D L => ResetGeom.torusL1Dist L v u ≤ R) ×ˢ
        (Finset.univ : Finset (Fin (m - 1))))
      (ordInstallFlipEvent L m j R v) := by
  intro f₁ f₂ hagree
  simp only [ordInstallFlipEvent, Finset.mem_filter, Finset.mem_univ, true_and,
    StageState.siteFlipTailEvent]
  refine exists_congr fun u => and_congr_right fun hu => exists_congr fun i =>
    and_congr_right fun _ => ?_
  rw [hagree (u, i) (Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩,
    Finset.mem_univ _⟩)]

/-- **Spatial Count Alarm Bound**:
for any `q ∈ (3/4, 1)` and `C_chi ≥ 1`, below an explicit `t_sp > 0`, every late spatial count
alarm event at stage `j ≥ 1` has probability `≤ exp(-PPar * z_j)`! -/
theorem spatialCountAlarm_prob_le_exp_neg_P {q C_chi : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hCchi : 1 ≤ C_chi) :
    ∃ t_sp : ℝ, 0 < t_sp ∧ t_sp ≤ 1 / 2 ∧
      ∀ (P : ScaleParams) (H : HorizonConfig P),
        P.q = q → H.clock 0 ≤ t_sp →
        ∀ {j : ℕ}, 1 ≤ j → (H.clock j) ^ Freedman.aPar < H.lam →
        ∀ (y : Torus3D H.L),
          (StageState.flipProductSpace H.L P.q P.hq0 P.hq_lt1 H.m).eventProb
              (spatialCountAlarmFlipEvent H.L H.m j
                (Nat.ceil (C_chi * (H.clock j) ^ (-Freedman.chiPar))) y) ≤
            Real.exp (-(Freedman.PPar * H.zClock j)) := by
  let C_base : ℝ := (5 * C_chi) ^ 3 * (2 * q * (1 - q))⁻¹
  have hCb_nn : 0 ≤ C_base := by
    have : 0 < 1 - q := sub_pos.mpr hq1
    dsimp only [C_base]; positivity
  let exp_tot : ℝ := (1 - 2 * Freedman.aPar - 3 * Freedman.chiPar) * ((Freedman.BPar : ℝ) + 1)
  have hgtP : Freedman.PPar < exp_tot := by linarith [Freedman.reversal_cap_beats_P]
  obtain ⟨t_sp, htsp_pos, htsp_half, hts_bd⟩ :=
    const_mul_rpow_le_rpow (C := C_base ^ (Freedman.BPar + 1)) (β₁ := Freedman.PPar)
      (β₂ := exp_tot) (pow_nonneg hCb_nn _) hgtP
  refine ⟨t_sp, htsp_pos, htsp_half, fun P H hq ht0 j hj1 hlate y => ?_⟩
  let R := Nat.ceil (C_chi * (H.clock j) ^ (-Freedman.chiPar))
  let S : Finset (Torus3D H.L) := Finset.univ.filter fun x => ResetGeom.torusL1Dist H.L y x ≤ R
  let P_grp := siteGroupedFlipSpace H.L P.q P.hq0 P.hq_lt1 H.m
  let U_grp : Torus3D H.L → Finset (Torus3D H.L → Fin (H.m - 1) → Bool) := fun x =>
    Finset.univ.filter fun g => ∃ i : Fin (H.m - 1), j - 1 ≤ i.val + 1 ∧ g x i = true
  have hprob_eq : (StageState.flipProductSpace H.L P.q P.hq0 P.hq_lt1 H.m).eventProb
        (spatialCountAlarmFlipEvent H.L H.m j R y) =
      P_grp.eventProb (Finset.univ.filter fun g =>
        Freedman.BPar + 1 ≤ (S.filter fun x => g ∈ U_grp x).card) := by
    unfold Replay.FiniteProductSpace.eventProb
    refine Finset.sum_bij (fun f _ => curryFlipEquiv H.L H.m f) ?_ ?_ ?_ ?_
    · intro f hf
      simp only [spatialCountAlarmFlipEvent, Finset.mem_filter, Finset.mem_univ, true_and] at hf ⊢
      convert hf using 2
      ext x; simp [S, U_grp, curryFlipEquiv, StageState.siteFlipTailEvent]
    · intro f₁ _ f₂ _ h; exact (curryFlipEquiv H.L H.m).injective h
    · intro g hg
      refine ⟨(curryFlipEquiv H.L H.m).symm g, ?_, (curryFlipEquiv H.L H.m).apply_symm_apply g⟩
      simp only [spatialCountAlarmFlipEvent, Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢
      convert hg using 2
      ext x; simp [S, U_grp, curryFlipEquiv, StageState.siteFlipTailEvent]
    · intro f _; exact (siteGroupedFlipSpace_prob_eq H.L P.q P.hq0 P.hq_lt1 H.m f).symm
  have hU_prob : ∀ x ∈ S, P_grp.eventProb (U_grp x) ≤
      (2 * q * (1 - q))⁻¹ * (H.clock j) ^ (1 - 2 * Freedman.aPar) := fun x _ => by
    have heq : P_grp.eventProb (U_grp x) =
        (StageState.flipProductSpace H.L P.q P.hq0 P.hq_lt1 H.m).eventProb
          (StageState.siteFlipTailEvent H.L H.m j x) := by
      unfold Replay.FiniteProductSpace.eventProb
      refine (Finset.sum_bij (fun f _ => curryFlipEquiv H.L H.m f) ?_ ?_ ?_ ?_).symm
      · intro f hf; simp only [U_grp, StageState.siteFlipTailEvent, Finset.mem_filter,
          Finset.mem_univ, true_and] at hf ⊢; exact hf
      · intro f₁ _ f₂ _ h; exact (curryFlipEquiv H.L H.m).injective h
      · intro g hg
        refine ⟨(curryFlipEquiv H.L H.m).symm g, ?_, (curryFlipEquiv H.L H.m).apply_symm_apply g⟩
        simp only [U_grp, StageState.siteFlipTailEvent, Finset.mem_filter,
          Finset.mem_univ, true_and] at hg ⊢; exact hg
      · intro f _; exact (siteGroupedFlipSpace_prob_eq H.L P.q P.hq0 P.hq_lt1 H.m f).symm
    rw [heq, ← hq]; exact late_siteFlipTail_prob_le P H hj1 hlate x
  have hU_dep : ∀ x ∈ S, ResetGeom.dependsOnlyOn ({x} : Finset (Torus3D H.L)) (U_grp x) :=
    fun x _ g₁ g₂ hagree => by
      simp only [U_grp, Finset.mem_filter, Finset.mem_univ, true_and]
      have hx := hagree x (Finset.mem_singleton_self x)
      rw [hx]
  have hp_nn : 0 ≤ (2 * q * (1 - q))⁻¹ * (H.clock j) ^ (1 - 2 * Freedman.aPar) := by
    have : 0 < 1 - q := sub_pos.mpr hq1
    have : 0 < H.clock j := H.clock_pos j
    positivity
  have hsp := ResetGeom.spatial_count_alarm_prob_le P_grp S Freedman.BPar hp_nn U_grp hU_dep hU_prob
  have htj : 0 < H.clock j := H.clock_pos j
  have htj1 : H.clock j ≤ 1 := H.clock_le_one j
  have hge1 : (1 : ℝ) ≤ (H.clock j) ^ (-Freedman.chiPar) := by
    have := Real.rpow_le_rpow_of_nonpos htj htj1 (neg_nonpos.mpr Freedman.chiPar_pos.le)
    simpa using this
  have hScard : (S.card : ℝ) ≤ (5 * C_chi) ^ 3 * (H.clock j) ^ (-3 * Freedman.chiPar) := by
    have h1 : (S.card : ℝ) ≤ (2 * (R : ℝ) + 1) ^ 3 := by
      exact_mod_cast ResetGeom.card_torus_l1_ball_le y R
    have hR_le : (R : ℝ) ≤ 2 * C_chi * (H.clock j) ^ (-Freedman.chiPar) := by
      dsimp only [R]
      have hceil := Nat.ceil_lt_add_one (show 0 ≤ C_chi * (H.clock j) ^ (-Freedman.chiPar) by positivity)
      nlinarith
    have h2 : 2 * (R : ℝ) + 1 ≤ 5 * C_chi * (H.clock j) ^ (-Freedman.chiPar) := by nlinarith
    have h3 := pow_le_pow_left₀ (by positivity) h2 3
    calc (S.card : ℝ) ≤ (5 * C_chi * (H.clock j) ^ (-Freedman.chiPar)) ^ 3 := h1.trans h3
      _ = (5 * C_chi) ^ 3 * (H.clock j) ^ (-3 * Freedman.chiPar) := by
          rw [mul_pow, ← Real.rpow_natCast ((H.clock j) ^ (-Freedman.chiPar)) 3,
            ← Real.rpow_mul htj.le]; congr 2; norm_num; ring
  have hprod : (S.card : ℝ) * ((2 * q * (1 - q))⁻¹ * (H.clock j) ^ (1 - 2 * Freedman.aPar)) ≤
      C_base * (H.clock j) ^ (1 - 2 * Freedman.aPar - 3 * Freedman.chiPar) := by
    have h1 := mul_le_mul_of_nonneg_right hScard hp_nn
    refine h1.trans_eq ?_
    dsimp only [C_base]
    rw [show (5 * C_chi) ^ 3 * (H.clock j) ^ (-3 * Freedman.chiPar) *
        ((2 * q * (1 - q))⁻¹ * (H.clock j) ^ (1 - 2 * Freedman.aPar)) =
        ((5 * C_chi) ^ 3 * (2 * q * (1 - q))⁻¹) *
        ((H.clock j) ^ (-3 * Freedman.chiPar) * (H.clock j) ^ (1 - 2 * Freedman.aPar)) by ring,
      ← Real.rpow_add htj]
    congr 2; ring
  rw [hprob_eq, exp_neg_mul_zClock P H j Freedman.PPar]
  calc P_grp.eventProb _
      ≤ ((S.card : ℝ) * ((2 * q * (1 - q))⁻¹ * (H.clock j) ^ (1 - 2 * Freedman.aPar))) ^
          (Freedman.BPar + 1) := hsp
    _ ≤ (C_base * (H.clock j) ^ (1 - 2 * Freedman.aPar - 3 * Freedman.chiPar)) ^
          (Freedman.BPar + 1) :=
        pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg _) hp_nn) hprod _
    _ = C_base ^ (Freedman.BPar + 1) * (H.clock j) ^ exp_tot := by
        rw [mul_pow, ← Real.rpow_natCast ((H.clock j) ^ _) (Freedman.BPar + 1),
          ← Real.rpow_mul htj.le]
        dsimp only [exp_tot]; push_cast; rfl
    _ ≤ (H.clock j) ^ Freedman.PPar := hts_bd (H.clock j) htj ((clock_le_clock0 P H j).trans ht0)

/-- **Ordinary Late-Reversal Installation Flip Bound**:
probability of `ordInstallFlipEvent` is at most `(5 C_u)³ (2 q (1 - q))⁻¹ t_j^{1 - 2a - 3u}`. -/
theorem ordInstallFlipEvent_prob_le (P : ScaleParams) (H : HorizonConfig P) {C_u : ℝ}
    (hCu : 1 ≤ C_u) {j : ℕ} (hj1 : 1 ≤ j) (hlate : (H.clock j) ^ Freedman.aPar < H.lam)
    (v : Torus3D H.L) :
    (StageState.flipProductSpace H.L P.q P.hq0 P.hq_lt1 H.m).eventProb
        (ordInstallFlipEvent H.L H.m j (Nat.ceil (C_u * (H.clock j) ^ (-Freedman.uPar))) v) ≤
      ((5 * C_u) ^ 3 * (2 * P.q * (1 - P.q))⁻¹) *
        (H.clock j) ^ (1 - 2 * Freedman.aPar - 3 * Freedman.uPar) := by
  let R := Nat.ceil (C_u * (H.clock j) ^ (-Freedman.uPar))
  let S : Finset (Torus3D H.L) := Finset.univ.filter fun u => ResetGeom.torusL1Dist H.L v u ≤ R
  let P_f := StageState.flipProductSpace H.L P.q P.hq0 P.hq_lt1 H.m
  have hcov : ordInstallFlipEvent H.L H.m j R v ⊆
      S.biUnion (fun u => StageState.siteFlipTailEvent H.L H.m j u) := by
    intro f hf
    obtain ⟨u, hu, hfu⟩ := (Finset.mem_filter.mp hf).2
    exact Finset.mem_biUnion.mpr ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩, hfu⟩
  have htj : 0 < H.clock j := H.clock_pos j
  have htj1 : H.clock j ≤ 1 := H.clock_le_one j
  have hge1 : (1 : ℝ) ≤ (H.clock j) ^ (-Freedman.uPar) := by
    have := Real.rpow_le_rpow_of_nonpos htj htj1 (neg_nonpos.mpr Freedman.uPar_pos.le)
    simpa using this
  have hScard : (S.card : ℝ) ≤ (5 * C_u) ^ 3 * (H.clock j) ^ (-3 * Freedman.uPar) := by
    have h1 : (S.card : ℝ) ≤ (2 * (R : ℝ) + 1) ^ 3 := by
      exact_mod_cast ResetGeom.card_torus_l1_ball_le v R
    have hR : (R : ℝ) ≤ 2 * C_u * (H.clock j) ^ (-Freedman.uPar) := by
      dsimp only [R]
      have hCu_ge1 : 1 ≤ C_u * (H.clock j) ^ (-Freedman.uPar) := by nlinarith
      linarith [Nat.ceil_lt_add_one (show 0 ≤ C_u * (H.clock j) ^ (-Freedman.uPar) by positivity)]
    have h2 : 2 * (R : ℝ) + 1 ≤ 5 * C_u * (H.clock j) ^ (-Freedman.uPar) := by nlinarith
    calc (S.card : ℝ) ≤ (5 * C_u * (H.clock j) ^ (-Freedman.uPar)) ^ 3 :=
          h1.trans (pow_le_pow_left₀ (by positivity) h2 3)
      _ = (5 * C_u) ^ 3 * (H.clock j) ^ (-3 * Freedman.uPar) := by
          rw [mul_pow, ← Real.rpow_natCast ((H.clock j) ^ (-Freedman.uPar)) 3,
            ← Real.rpow_mul htj.le]; congr 2; norm_num; ring
  have hp_nn : 0 ≤ (2 * P.q * (1 - P.q))⁻¹ * (H.clock j) ^ (1 - 2 * Freedman.aPar) := by
    have : 0 < 1 - P.q := sub_pos.mpr P.hq_lt1
    have : 0 < P.q := P.hq0
    positivity
  calc P_f.eventProb (ordInstallFlipEvent H.L H.m j R v)
      ≤ P_f.eventProb (S.biUnion fun u => StageState.siteFlipTailEvent H.L H.m j u) :=
        P_f.eventProb_mono hcov
    _ ≤ ∑ u ∈ S, P_f.eventProb (StageState.siteFlipTailEvent H.L H.m j u) :=
        P_f.eventProb_biUnion_le _ _
    _ ≤ ∑ _u ∈ S, (2 * P.q * (1 - P.q))⁻¹ * (H.clock j) ^ (1 - 2 * Freedman.aPar) :=
        Finset.sum_le_sum fun u _ => late_siteFlipTail_prob_le P H hj1 hlate u
    _ = (S.card : ℝ) * ((2 * P.q * (1 - P.q))⁻¹ * (H.clock j) ^ (1 - 2 * Freedman.aPar)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((5 * C_u) ^ 3 * (H.clock j) ^ (-3 * Freedman.uPar)) *
          ((2 * P.q * (1 - P.q))⁻¹ * (H.clock j) ^ (1 - 2 * Freedman.aPar)) :=
        mul_le_mul_of_nonneg_right hScard hp_nn
    _ = ((5 * C_u) ^ 3 * (2 * P.q * (1 - P.q))⁻¹) *
          (H.clock j) ^ (1 - 2 * Freedman.aPar - 3 * Freedman.uPar) := by
        rw [show (5 * C_u) ^ 3 * (H.clock j) ^ (-3 * Freedman.uPar) *
              ((2 * P.q * (1 - P.q))⁻¹ * (H.clock j) ^ (1 - 2 * Freedman.aPar)) =
            ((5 * C_u) ^ 3 * (2 * P.q * (1 - P.q))⁻¹) *
              ((H.clock j) ^ (-3 * Freedman.uPar) * (H.clock j) ^ (1 - 2 * Freedman.aPar)) by ring,
          ← Real.rpow_add htj]
        congr 2; ring

/-! ### 3B. Pending-Ancestry Witness Recursion, Greedy Separation & Flip/Num Split -/

/-- Support radius `W_j = ⌈e^{K₀ z_j}⌉ = ⌈t_j^{-12}⌉` for stage-`j` pending witnesses. -/
def witnessRadius (P : ScaleParams) (H : HorizonConfig P) (j : ℕ) : ℕ :=
  Nat.ceil (Real.exp (Freedman.K0Par * H.zClock j))

lemma witnessRadius_mono (P : ScaleParams) (H : HorizonConfig P) : Monotone (witnessRadius P H) := by
  intro a b hab
  unfold witnessRadius
  exact Nat.ceil_mono (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left (zClock_mono P H hab) Freedman.K0Par_pos.le))

/-- Lookback stage `r(j)`: largest `r < j` with `z_r ≤ α z_j`, or `0` if none. -/
def lookbackStage (P : ScaleParams) (H : HorizonConfig P) (j : ℕ) : ℕ :=
  let S := (Finset.range j).filter fun r => 1 ≤ r ∧ H.zClock r ≤ Freedman.alphaPar * H.zClock j
  if h : S.Nonempty then S.max' h else 0

lemma lookbackStage_lt (P : ScaleParams) (H : HorizonConfig P) {j : ℕ} (hj : 1 ≤ j) :
    lookbackStage P H j < j := by
  dsimp only [lookbackStage]
  split_ifs with h
  · exact Finset.mem_range.mp (Finset.mem_filter.mp (Finset.max'_mem _ h)).1
  · omega

lemma lookbackStage_spec (P : ScaleParams) (H : HorizonConfig P) {j : ℕ} (hj : 1 ≤ j) :
    (∀ ℓ : ℕ, lookbackStage P H j < ℓ → ℓ ≤ j →
      Freedman.alphaPar * H.zClock j < H.zClock ℓ) ∧
    (1 ≤ lookbackStage P H j →
      H.zClock (lookbackStage P H j) ≤ Freedman.alphaPar * H.zClock j ∧
      Freedman.alphaPar * H.zClock j - |Real.log P.q| ≤ H.zClock (lookbackStage P H j)) := by
  let S := (Finset.range j).filter fun r => 1 ≤ r ∧ H.zClock r ≤ Freedman.alphaPar * H.zClock j
  have hstep : ∀ k : ℕ, H.zClock (k + 1) = H.zClock k + |Real.log P.q| := fun k => by
    unfold HorizonConfig.zClock Replay.logClock
    rw [H.clock_succ k, show 1 / (P.q * H.clock k) = (1 / H.clock k) * P.q⁻¹ by
      field_simp [P.hq0.ne', (H.clock_pos k).ne'],
      Real.log_mul (one_div_pos.mpr (H.clock_pos k)).ne' (inv_pos.mpr P.hq0).ne',
      Real.log_inv, abs_of_neg (Real.log_neg P.hq0 P.hq_lt1)]
  have hgt_all : ∀ ℓ : ℕ, lookbackStage P H j < ℓ → ℓ ≤ j →
      Freedman.alphaPar * H.zClock j < H.zClock ℓ := fun ℓ hℓ_gt hℓ_le => by
    by_cases hℓj : ℓ = j
    · subst hℓj
      have hα1 : Freedman.alphaPar < 1 := by
        unfold Freedman.alphaPar Freedman.nuPar Freedman.K0Par; norm_num
      by_cases hz0 : H.zClock ℓ = 0
      · exfalso
        have hq : 0 < |Real.log P.q| := abs_pos.mpr (Real.log_neg P.hq0 P.hq_lt1).ne
        have h1 := stage_mul_abs_log_q_le_zClock P H ℓ
        have hℓpos : (1 : ℝ) ≤ (ℓ : ℝ) := Nat.one_le_cast.mpr hj
        nlinarith
      · have hzp : 0 < H.zClock ℓ := lt_of_le_of_ne (zClock_nonneg P H ℓ) (Ne.symm hz0)
        nlinarith
    · have hℓ_lt : ℓ < j := lt_of_le_of_ne hℓ_le hℓj
      by_contra hle; push Not at hle
      have hℓS : ℓ ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hℓ_lt, ⟨by omega, hle⟩⟩
      have hne : S.Nonempty := ⟨ℓ, hℓS⟩
      have hmax : ℓ ≤ lookbackStage P H j := by
        unfold lookbackStage; rw [dite_eq_left hne]; exact Finset.le_max' S ℓ hℓS
      omega
  refine ⟨hgt_all, fun hr1 => ?_⟩
  unfold lookbackStage at hr1 ⊢
  by_cases hne : S.Nonempty
  · rw [dite_eq_left hne]
    have hmem := Finset.mem_filter.mp (Finset.max'_mem S hne)
    have hlt : S.max' hne < j := Finset.mem_range.mp hmem.1
    have hnext : Freedman.alphaPar * H.zClock j < H.zClock (S.max' hne + 1) := by
      have hgt_succ : lookbackStage P H j < S.max' hne + 1 := by
        dsimp only [lookbackStage]; rw [dite_eq_left hne]; exact Nat.lt_succ_self _
      exact hgt_all (S.max' hne + 1) hgt_succ (Nat.succ_le_of_lt hlt)
    rw [hstep (S.max' hne)] at hnext
    exact ⟨hmem.2.2, by linarith⟩
  · rw [dite_eq_right hne] at hr1; omega

/-- Ancestor count `b_j = ⌊e^{0.2 ν z_j}⌋` when `lookbackStage P H j ≥ 1`, else `0`. -/
def ancBranchCount (P : ScaleParams) (H : HorizonConfig P) (j : ℕ) : ℕ :=
  if 1 ≤ lookbackStage P H j then Nat.floor (Real.exp ((2 / 10 : ℝ) * Freedman.nuPar * H.zClock j))
  else 0

/-- Purely flip-only direct spatial-alarm leaves covering stage `j` at site `x`. -/
def pendFlipLeavesRaw (P : ScaleParams) (H : HorizonConfig P) (I : StageReplayInputs P H)
    (j : ℕ) (x : Torus3D H.L) : Finset ((Torus3D H.L × Fin (H.m - 1)) → Bool) :=
  let r := lookbackStage P H j
  let stages := Finset.univ.filter fun s : Fin H.m =>
    r < s.val + 1 ∧ s.val + 1 ≤ j ∧ (H.clock (s.val + 1)) ^ Freedman.aPar < H.lam
  let sites := Finset.univ.filter fun y : Torus3D H.L =>
    (ResetGeom.torusL1Dist H.L x y : ℝ) ≤ (H.clock j) ^ (-Freedman.K0Par) / 2
  (stages ×ˢ sites).biUnion fun p =>
    spatialCountAlarmFlipEvent H.L H.m (p.1.val + 1)
      (Nat.ceil (I.sw.C_chi * (H.clock (p.1.val + 1)) ^ (-Freedman.chiPar))) p.2

/-- Numerical direct failure leaves covering stage `j` at site `x`. -/
def pendNumLeaves (P : ScaleParams) (H : HorizonConfig P) (I : StageReplayInputs P H)
    (j : ℕ) (x : Torus3D H.L) : Finset (FullOmega H.L H.m I.PrivCoord I.PrivVal) :=
  let r := lookbackStage P H j
  let stages := Finset.univ.filter fun s : Fin H.m => r < s.val + 1 ∧ s.val + 1 ≤ j
  let sites := Finset.univ.filter fun y : Torus3D H.L =>
    (ResetGeom.torusL1Dist H.L x y : ℝ) ≤ (H.clock j) ^ (-Freedman.K0Par) / 2
  (stages ×ˢ sites).biUnion fun p => I.sw.ordNumFail p.1 p.2 ∪ I.ht.heatNumFail p.1 p.2

/-- Eligible separated ancestor lists at lookback stage `r(j)` inside `B₁(x, W_j / 2)`. -/
def eligibleAncLists (P : ScaleParams) (H : HorizonConfig P) (j : ℕ) (x : Torus3D H.L) :
    Finset (Finset (Torus3D H.L)) :=
  let r := lookbackStage P H j
  let R_anc := witnessRadius P H j / 2
  let ball := Finset.univ.filter fun u : Torus3D H.L => ResetGeom.torusL1Dist H.L x u ≤ R_anc
  (ball.powersetCard (ancBranchCount P H j)).filter fun T =>
    ∀ u ∈ T, ∀ v ∈ T, u ≠ v → 3 * witnessRadius P H r < ResetGeom.torusL1Dist H.L u v

/-- Recursive concrete pending-ancestry covering witness `pendWitness P H I j x`. -/
def pendWitness (P : ScaleParams) (H : HorizonConfig P) (I : StageReplayInputs P H)
    (j : ℕ) (x : Torus3D H.L) : Finset (FullOmega H.L H.m I.PrivCoord I.PrivVal) :=
  if hj : j = 0 then ∅
  else
    let r := lookbackStage P H j
    have _ : r < j := lookbackStage_lt P H (Nat.pos_of_ne_zero hj)
    liftFlipEvent (PrivVal := I.PrivVal) (pendFlipLeavesRaw P H I j x) ∪
      pendNumLeaves P H I j x ∪
      if 1 ≤ r then
        (eligibleAncLists P H j x).biUnion fun T =>
          Finset.univ.filter fun ω => ∀ u ∈ T, ω ∈ pendWitness P H I r u
      else ∅
termination_by j

/-- Ancestor-list part of `pendWitness` (stretched-exponentially small in `z_j`!). -/
def pendAncPart (P : ScaleParams) (H : HorizonConfig P) (I : StageReplayInputs P H)
    (j : ℕ) (x : Torus3D H.L) : Finset (FullOmega H.L H.m I.PrivCoord I.PrivVal) :=
  if j = 0 then ∅
  else
    let r := lookbackStage P H j
    if 1 ≤ r then
      (eligibleAncLists P H j x).biUnion fun T =>
        Finset.univ.filter fun ω => ∀ u ∈ T, ω ∈ pendWitness P H I r u
    else ∅

/-- Non-flip-only (numerical + multi-ancestor) part of `pendWitness`:
`pendWitness j x = liftFlipEvent (pendFlipLeavesRaw j x) ∪ pendNumPart j x`. -/
def pendNumPart (P : ScaleParams) (H : HorizonConfig P) (I : StageReplayInputs P H)
    (j : ℕ) (x : Torus3D H.L) : Finset (FullOmega H.L H.m I.PrivCoord I.PrivVal) :=
  if j = 0 then ∅
  else pendNumLeaves P H I j x ∪ pendAncPart P H I j x

lemma pendWitness_eq_flip_union_num (P : ScaleParams) (H : HorizonConfig P)
    (I : StageReplayInputs P H) {j : ℕ} (hj : 1 ≤ j) (x : Torus3D H.L) :
    pendWitness P H I j x =
      liftFlipEvent (PrivVal := I.PrivVal) (pendFlipLeavesRaw P H I j x) ∪ pendNumPart P H I j x := by
  have hj0 : j ≠ 0 := by omega
  conv_lhs => rw [pendWitness]
  simp only [dite_eq_right hj0, pendNumPart, pendAncPart, ite_eq_right hj0, Finset.union_assoc]

/-- Support of `pendFlipLeavesRaw`: flip coordinates in `B₁(x, witnessRadius P H j)`. -/
lemma pendFlipLeavesRaw_dependsOnlyOn (P : ScaleParams) (H : HorizonConfig P)
    (I : StageReplayInputs P H) {j : ℕ}
    (hchi_small : I.sw.C_chi * (H.clock j) ^ (-Freedman.chiPar) + 1 ≤
      (H.clock j) ^ (-Freedman.K0Par) / 2)
    (x : Torus3D H.L) :
    ResetGeom.dependsOnlyOn
      ((Finset.univ.filter fun u : Torus3D H.L =>
          ResetGeom.torusL1Dist H.L x u ≤ witnessRadius P H j) ×ˢ
        (Finset.univ : Finset (Fin (H.m - 1))))
      (pendFlipLeavesRaw P H I j x) := by
  intro f₁ f₂ hagree
  simp only [pendFlipLeavesRaw, Finset.mem_biUnion, Finset.mem_product, Finset.mem_filter,
    Finset.mem_univ, true_and]
  refine exists_congr fun p => and_congr_right fun hp => ?_
  refine spatialCountAlarmFlipEvent_dependsOnlyOn H.L H.m (p.1.val + 1) _ p.2 f₁ f₂ fun idx hidx => ?_
  have h1 := (Finset.mem_filter.mp (Finset.mem_product.mp hidx).1).2
  have hclk_le : H.clock j ≤ H.clock (p.1.val + 1) := clock_anti P H hp.1.2.1
  have hpow_le : (H.clock (p.1.val + 1)) ^ (-Freedman.chiPar) ≤ (H.clock j) ^ (-Freedman.chiPar) :=
    Real.rpow_le_rpow_of_nonpos (H.clock_pos j) hclk_le (neg_nonpos.mpr Freedman.chiPar_pos.le)
  have hR_le : (Nat.ceil (I.sw.C_chi * (H.clock (p.1.val + 1)) ^ (-Freedman.chiPar)) : ℝ) ≤
      (H.clock j) ^ (-Freedman.K0Par) / 2 := by
    have hc := Nat.ceil_lt_add_one
      (show 0 ≤ I.sw.C_chi * (H.clock (p.1.val + 1)) ^ (-Freedman.chiPar) by
        have := I.sw.hCchi_ge1; have := H.clock_pos (p.1.val + 1); positivity)
    have hm := mul_le_mul_of_nonneg_left hpow_le (le_trans zero_le_one I.sw.hCchi_ge1)
    linarith
  have htri : (ResetGeom.torusL1Dist H.L x idx.1 : ℝ) ≤ (witnessRadius P H j : ℝ) := by
    have htriN : (ResetGeom.torusL1Dist H.L x idx.1 : ℝ) ≤
        (ResetGeom.torusL1Dist H.L x p.2 : ℝ) + (ResetGeom.torusL1Dist H.L p.2 idx.1 : ℝ) := by
      exact_mod_cast ResetGeom.torusL1Dist_triangle H.L x p.2 idx.1
    have h1R : (ResetGeom.torusL1Dist H.L p.2 idx.1 : ℝ) ≤
        (Nat.ceil (I.sw.C_chi * (H.clock (p.1.val + 1)) ^ (-Freedman.chiPar)) : ℝ) := by
      exact_mod_cast h1
    have hW : (H.clock j) ^ (-Freedman.K0Par) ≤ (witnessRadius P H j : ℝ) := by
      unfold witnessRadius; rw [← exp_mul_zClock P H j Freedman.K0Par]; exact Nat.le_ceil _
    linarith [hp.2]
  exact hagree idx (Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    by exact_mod_cast htri⟩, Finset.mem_univ _⟩)

/-- Full spatial support of `pendWitness P H I j x` lies inside `B₁(x, witnessRadius P H j)`! -/
theorem pendWitness_dependsOnlyOn (P : ScaleParams) (H : HorizonConfig P)
    (I : StageReplayInputs P H)
    (hchi_small : ∀ j : ℕ, I.sw.C_chi * (H.clock j) ^ (-Freedman.chiPar) + 1 ≤
      (H.clock j) ^ (-Freedman.K0Par) / 2)
    (h11_small : ∀ j : ℕ, (H.clock j) ^ (-11 : ℝ) ≤ (H.clock j) ^ (-Freedman.K0Par) / 2)
    (hr_rad : ∀ j : ℕ, 1 ≤ lookbackStage P H j →
      witnessRadius P H j / 2 + witnessRadius P H (lookbackStage P H j) ≤ witnessRadius P H j) :
    ∀ (j : ℕ) (x : Torus3D H.L),
      ResetGeom.dependsOnlyOn
        (fullSpatialSupport (m := H.m) I.privSite
          (Finset.univ.filter fun u : Torus3D H.L =>
            ResetGeom.torusL1Dist H.L x u ≤ witnessRadius P H j))
        (pendWitness P H I j x) := by
  intro j
  induction j using Nat.strongRecOn with
  | ind j ih =>
    intro x ω₁ ω₂ hagree
    conv_lhs => rw [pendWitness]
    conv_rhs => rw [pendWitness]
    by_cases hj0 : j = 0
    · simp [hj0]
    · simp only [dite_eq_right hj0, Finset.mem_union]
      have hflip_iff : ω₁ ∈ liftFlipEvent (PrivVal := I.PrivVal) (pendFlipLeavesRaw P H I j x) ↔
          ω₂ ∈ liftFlipEvent (PrivVal := I.PrivVal) (pendFlipLeavesRaw P H I j x) := by
        refine liftFlipEvent_dependsOnlyOn (PrivVal := I.PrivVal)
          (pendFlipLeavesRaw_dependsOnlyOn P H I (hchi_small j) x) ω₁ ω₂ fun c hc => ?_
        apply hagree c
        unfold fullSpatialSupport
        exact Finset.mem_union_left _ (Finset.mem_union_right _ hc)
      have hnum_iff : ω₁ ∈ pendNumLeaves P H I j x ↔ ω₂ ∈ pendNumLeaves P H I j x := by
        simp only [pendNumLeaves, Finset.mem_biUnion, Finset.mem_product, Finset.mem_filter,
          Finset.mem_univ, true_and, Finset.mem_union]
        refine exists_congr fun p => and_congr_right fun hp => ?_
        have hsub : fullSpatialSupport (m := H.m) I.privSite
              (Finset.univ.filter fun u : Torus3D H.L =>
                (ResetGeom.torusL1Dist H.L p.2 u : ℝ) ≤ (H.clock (p.1.val + 1)) ^ (-11 : ℝ)) ⊆
            fullSpatialSupport (m := H.m) I.privSite
              (Finset.univ.filter fun u : Torus3D H.L =>
                ResetGeom.torusL1Dist H.L x u ≤ witnessRadius P H j) := by
          have hS : ∀ u : Torus3D H.L,
              (ResetGeom.torusL1Dist H.L p.2 u : ℝ) ≤ (H.clock (p.1.val + 1)) ^ (-11 : ℝ) →
              ResetGeom.torusL1Dist H.L x u ≤ witnessRadius P H j := fun u hu1 => by
            have hclk_le := clock_anti P H hp.1.2
            have hpow11 : (H.clock (p.1.val + 1)) ^ (-11 : ℝ) ≤ (H.clock j) ^ (-11 : ℝ) :=
              Real.rpow_le_rpow_of_nonpos (H.clock_pos j) hclk_le (by norm_num)
            have htri : (ResetGeom.torusL1Dist H.L x u : ℝ) ≤
                (ResetGeom.torusL1Dist H.L x p.2 : ℝ) + (ResetGeom.torusL1Dist H.L p.2 u : ℝ) := by
              exact_mod_cast ResetGeom.torusL1Dist_triangle H.L x p.2 u
            have hW : (H.clock j) ^ (-Freedman.K0Par) ≤ (witnessRadius P H j : ℝ) := by
              unfold witnessRadius; rw [← exp_mul_zClock P H j Freedman.K0Par]; exact Nat.le_ceil _
            have hle : (ResetGeom.torusL1Dist H.L x u : ℝ) ≤ (witnessRadius P H j : ℝ) := by
              linarith [hp.2, h11_small j]
            exact_mod_cast hle
          intro c hc
          unfold fullSpatialSupport at hc ⊢
          simp only [Finset.mem_union, Finset.mem_image, Finset.mem_product, Finset.mem_filter,
            Finset.mem_univ, true_and] at hc ⊢
          rcases hc with (⟨u, hu, rfl⟩ | ⟨⟨u, i⟩, hu, rfl⟩) | ⟨d, hd, rfl⟩
          · exact Or.inl (Or.inl ⟨u, hS u hu, rfl⟩)
          · exact Or.inl (Or.inr ⟨(u, i), ⟨⟨hS u hu.1, trivial⟩, rfl⟩⟩)
          · exact Or.inr ⟨d, hS (I.privSite d) hd, rfl⟩
        exact or_congr
          (I.sw.ordNumFail_supp p.1 p.2 ω₁ ω₂ fun c hc => hagree c (hsub hc))
          (I.ht.heatNumFail_supp p.1 p.2 ω₁ ω₂ fun c hc => hagree c (hsub hc))
      have hanc_iff : (ω₁ ∈ if 1 ≤ lookbackStage P H j then
            (eligibleAncLists P H j x).biUnion fun T =>
              Finset.univ.filter fun ω => ∀ u ∈ T, ω ∈ pendWitness P H I (lookbackStage P H j) u
          else ∅) ↔
          (ω₂ ∈ if 1 ≤ lookbackStage P H j then
            (eligibleAncLists P H j x).biUnion fun T =>
              Finset.univ.filter fun ω => ∀ u ∈ T, ω ∈ pendWitness P H I (lookbackStage P H j) u
          else ∅) := by
        split_ifs with hr1
        · simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
          refine exists_congr fun T => and_congr_right fun hT => forall₂_congr fun u hu => ?_
          have hr_lt := lookbackStage_lt P H (Nat.pos_of_ne_zero hj0)
          have hu_dist : ResetGeom.torusL1Dist H.L x u ≤ witnessRadius P H j / 2 := by
            have hTsub := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hT).1).1
            exact (Finset.mem_filter.mp (hTsub hu)).2
          refine ih (lookbackStage P H j) hr_lt u ω₁ ω₂ fun c hc => hagree c ?_
          have hS : ∀ w : Torus3D H.L,
              ResetGeom.torusL1Dist H.L u w ≤ witnessRadius P H (lookbackStage P H j) →
              ResetGeom.torusL1Dist H.L x w ≤ witnessRadius P H j := fun w h1 => by
            have htri := ResetGeom.torusL1Dist_triangle H.L x u w
            have hrad := hr_rad j hr1
            omega
          unfold fullSpatialSupport at hc ⊢
          simp only [Finset.mem_union, Finset.mem_image, Finset.mem_product, Finset.mem_filter,
            Finset.mem_univ, true_and] at hc ⊢
          rcases hc with (⟨w, hw, rfl⟩ | ⟨⟨w, i⟩, hw, rfl⟩) | ⟨d, hd, rfl⟩
          · exact Or.inl (Or.inl ⟨w, hS w hw, rfl⟩)
          · exact Or.inl (Or.inr ⟨(w, i), ⟨⟨hS w hw.1, trivial⟩, rfl⟩⟩)
          · exact Or.inr ⟨d, hS (I.privSite d) hd, rfl⟩
        · simp
      exact or_congr (or_congr hflip_iff hnum_iff) hanc_iff

/-- **Greedy Ancestor-Separation Covering Theorem**:
every pending event `I.cm.stagePendingEv j x` (`j ≤ H.J_clear`) is covered by `pendWitness P H I j x`,
using `ResetGeom.exists_separated_ancestors`! -/
theorem stagePendingEv_subset_pendWitness (P : ScaleParams) (H : HorizonConfig P)
    (I : StageReplayInputs P H)
    (hexpl_rad : ∀ j : ℕ, 1 ≤ lookbackStage P H j →
      I.cm.C_exp * Real.exp ((8 + Freedman.nuPar) * H.zClock j) +
        I.cm.C_guard * Real.exp (Freedman.uPar * H.zClock j) ≤
        (witnessRadius P H j / 2 : ℕ))
    (hgreedy_room : ∀ j : ℕ, 1 ≤ lookbackStage P H j →
      let r := lookbackStage P H j
      let M_excl := (2 * (3 * witnessRadius P H r +
        Nat.ceil (I.cm.C_guard * Real.exp (Freedman.uPar * H.zClock j))) + 1) ^ 3
      ancBranchCount P H j * M_excl <
        (1 + Nat.floor (Real.exp (Freedman.nuPar * H.zClock j))) + M_excl) :
    ∀ j ≤ H.J_clear, ∀ x : Torus3D H.L, I.cm.stagePendingEv j x ⊆ pendWitness P H I j x := by
  intro j
  induction j using Nat.strongRecOn with
  | ind j ih =>
    intro hj x ω hω
    by_cases hj0 : j = 0
    · subst hj0; rw [I.cm.stagePendingEv_zero] at hω; exact (Finset.notMem_empty ω hω).elim
    · have hj1 : 1 ≤ j := Nat.pos_of_ne_zero hj0
      have hr_lt : lookbackStage P H j < j := lookbackStage_lt P H hj1
      rw [pendWitness, dite_eq_right hj0]
      rcases I.cm.pending_ancestry_bfs hj1 hj hr_lt x ω hω with
        ⟨s, y, hsr, hsj, hxy, hleaf⟩ | ⟨hr1, E_exp, anc, hcardE, hExp_rad, hanc_spec⟩
      · rcases hleaf with hord | hheat | ⟨hlate, hsp⟩
        · refine Finset.mem_union_left _ (Finset.mem_union_right _ ?_)
          exact Finset.mem_biUnion.mpr ⟨(s, y),
            Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsr, hsj⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxy⟩⟩,
            Finset.mem_union_left _ hord⟩
        · refine Finset.mem_union_left _ (Finset.mem_union_right _ ?_)
          exact Finset.mem_biUnion.mpr ⟨(s, y),
            Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsr, hsj⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxy⟩⟩,
            Finset.mem_union_right _ hheat⟩
        · refine Finset.mem_union_left _ (Finset.mem_union_left _ ?_)
          simp only [liftFlipEvent, Finset.mem_filter, Finset.mem_univ, true_and]
          exact Finset.mem_biUnion.mpr ⟨(s, y),
            Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsr, hsj, hlate⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxy⟩⟩,
            hsp⟩
      · refine Finset.mem_union_right _ ?_
        rw [ite_eq_left hr1]
        let r := lookbackStage P H j
        let R_g := Nat.ceil (I.cm.C_guard * Real.exp (Freedman.uPar * H.zClock j))
        let M_excl := (2 * (3 * witnessRadius P H r + R_g) + 1) ^ 3
        have hM_pos : 1 ≤ M_excl := by dsimp only [M_excl]; exact Nat.one_le_pow _ _ (by omega)
        -- Use clean totalized `anc' : Torus3D H.L → Torus3D H.L` so `d(w, anc' w) ≤ R_g` everywhere:
        let anc' : Torus3D H.L → Torus3D H.L := fun w => if w ∈ E_exp then anc w else w
        have hanc'_dist : ∀ w : Torus3D H.L, ResetGeom.torusL1Dist H.L w (anc' w) ≤ R_g := fun w => by
          dsimp only [anc']; split_ifs with hw
          · exact Nat.le_ceil _ |>.trans' (by exact_mod_cast (hanc_spec w hw).1) |> fun h =>
              by exact_mod_cast (hanc_spec w hw).1.trans (Nat.le_ceil _)
          · rw [ResetGeom.torusL1Dist_self]; exact Nat.zero_le _
        have hexcl' : ∀ (E : Finset (Torus3D H.L)) (u : Torus3D H.L),
            (E.filter fun w => (ResetGeom.torusL1Dist H.L u (anc' w) : ℝ) ≤
              3 * (witnessRadius P H r : ℝ)).card ≤ M_excl := fun E u => by
          have hsub : (E.filter fun w => (ResetGeom.torusL1Dist H.L u (anc' w) : ℝ) ≤
                3 * (witnessRadius P H r : ℝ)) ⊆
              (Finset.univ.filter fun w : Torus3D H.L =>
                ResetGeom.torusL1Dist H.L u w ≤ 3 * witnessRadius P H r + R_g) := fun w hw => by
            have h1 : ResetGeom.torusL1Dist H.L u (anc' w) ≤ 3 * witnessRadius P H r := by
              exact_mod_cast (Finset.mem_filter.mp hw).2
            have h2 := hanc'_dist w
            rw [ResetGeom.torusL1Dist_comm H.L w (anc' w)] at h2
            have htri := ResetGeom.torusL1Dist_triangle H.L u (anc' w) w
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
          exact (Finset.card_le_card hsub).trans (ResetGeom.card_torus_l1_ball_le u _)
        obtain ⟨T, hT_sub, hT_card, hT_sep⟩ := ResetGeom.exists_separated_ancestors
          (fun u v : Torus3D H.L => (ResetGeom.torusL1Dist H.L u v : ℝ))
          (fun u v => by rw [ResetGeom.torusL1Dist_comm])
          anc' (R_excl := 3 * (witnessRadius P H r : ℝ)) (M_excl := M_excl)
          (fun u => by rw [ResetGeom.torusL1Dist_self]; simp)
          hexcl' (ancBranchCount P H j) E_exp
          (lt_of_lt_of_le (hgreedy_room j hr1) (Nat.add_le_add_right hcardE M_excl)) hM_pos
        refine Finset.mem_biUnion.mpr ⟨T, ?_, ?_⟩
        · refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨fun u hu => ?_, hT_card⟩,
            fun u hu v hv hne => by exact_mod_cast hT_sep u hu v hv hne⟩
          rcases Finset.mem_image.mp (hT_sub hu) with ⟨w, hwE, rfl⟩
          simp only [anc', ite_eq_left hwE]
          have htri : (ResetGeom.torusL1Dist H.L x (anc w) : ℝ) ≤
              (ResetGeom.torusL1Dist H.L x w : ℝ) + (ResetGeom.torusL1Dist H.L w (anc w) : ℝ) := by
            exact_mod_cast ResetGeom.torusL1Dist_triangle H.L x w (anc w)
          have hle : (ResetGeom.torusL1Dist H.L x (anc w) : ℝ) ≤ (witnessRadius P H j / 2 : ℕ) :=
            htri.trans ((add_le_add (hExp_rad w hwE) (hanc_spec w hwE).1).trans (hexpl_rad j hr1))
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by exact_mod_cast hle⟩
        · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun u hu => ?_⟩
          rcases Finset.mem_image.mp (hT_sub hu) with ⟨w, hwE, rfl⟩
          simp only [anc', ite_eq_left hwE]
          exact ih r hr_lt (le_trans hr_lt.le hj) (anc w) (hanc_spec w hwE).2

/-- Helper Part 1 of `pendWitness_prob_and_split_uniform`: proves the uniform geometric margins,
`stagePendingEv ⊆ pendWitness`, and both leaf bounds (`pendFlipLeavesRaw` and `pendNumLeaves`). -/
private lemma pendWitness_geom_and_leaf_setup
    {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (Nc : ℕ)
    {C_ord C_heat c_fail γ_fail C_chi C_exp C_guard : ℝ}
    (hCord : 0 ≤ C_ord) (hCheat : 0 ≤ C_heat) (hcf : 0 < c_fail) (hγf : 0 < γ_fail)
    (hCchi : 1 ≤ C_chi) (hCexp : 1 ≤ C_exp) (hCguard : 1 ≤ C_guard) :
    let ξ_p : ℝ := min (γ_fail * Freedman.alphaPar) ((1 / 10 : ℝ) * Freedman.nuPar)
    ∃ (t_setup c_p : ℝ), 0 < t_setup ∧ t_setup ≤ 1 / 10 ∧ 0 < c_p ∧ c_p ≤ 1 / 2 ∧
      ∀ (P : ScaleParams) (H : HorizonConfig P) (I : StageReplayInputs P H),
        P.q = q → P.Nc = Nc → H.clock 0 ≤ t_setup →
        I.sw.C_ord_cut ≤ C_ord → I.ht.C_heat_cut ≤ C_heat →
        c_fail ≤ I.sw.c_tile_fail → γ_fail ≤ I.sw.γ_tile_fail →
        c_fail ≤ I.ht.c_heat_fail → γ_fail ≤ I.ht.γ_heat_fail →
        I.sw.C_chi ≤ C_chi → I.cm.C_exp ≤ C_exp → I.cm.C_guard ≤ C_guard →
        let P_full := fullProductSpace H.L P.q P.hq0 P.hq_lt1 H.m I.PrivCoord I.PrivVal I.P_priv
        let P_flip := StageState.flipProductSpace H.L P.q P.hq0 P.hq_lt1 H.m
        (∀ j : ℕ, I.sw.C_chi * (H.clock j) ^ (-Freedman.chiPar) + 1 ≤
          (H.clock j) ^ (-Freedman.K0Par) / 2) ∧
        (∀ j : ℕ, (H.clock j) ^ (-11 : ℝ) ≤ (H.clock j) ^ (-Freedman.K0Par) / 2) ∧
        (∀ j : ℕ, 1 ≤ lookbackStage P H j →
          witnessRadius P H j / 2 + witnessRadius P H (lookbackStage P H j) ≤ witnessRadius P H j) ∧
        (∀ j ≤ H.J_clear, ∀ x : Torus3D H.L,
          I.cm.stagePendingEv j x ⊆ pendWitness P H I j x) ∧
        (∀ j ≤ H.J_clear, ∀ x : Torus3D H.L,
          P_flip.eventProb (pendFlipLeavesRaw P H I j x) ≤
            (1 / 6 : ℝ) * Real.exp (-(Freedman.AtailPar * H.zClock j))) ∧
        (∀ j ≤ H.J_clear, ∀ x : Torus3D H.L,
          P_full.eventProb (pendNumLeaves P H I j x) ≤
            (1 / 3 : ℝ) * Real.exp (-(Freedman.AtailPar * H.zClock j)) ∧
          P_full.eventProb (pendNumLeaves P H I j x) ≤
            (1 / 2 : ℝ) * Real.exp (-c_p * Real.exp (ξ_p * H.zClock j))) := by
  intro ξ_p
  have habs_pos : 0 < |Real.log q| := abs_pos.mpr (Real.log_neg hq0 hq1).ne
  obtain ⟨t_sp, htsp_pos, _, hsp_thm⟩ := spatialCountAlarm_prob_le_exp_neg_P hq0 hq1 hCchi
  obtain ⟨t_rad, htrad_pos, _, hrad_thm⟩ := stageReplayDAG_ancestor_support_eq2 hq0 hq1 Nc
  let C_cubic : ℝ := (1 + 1 / |Real.log q|) * ((C_heat + 37) + ((Nc : ℝ) + 2) * (C_ord + 37))
  let t_dag : ℝ := Real.exp (-(C_cubic / ((c_fail / 2) * (min 1 (γ_fail / 4)) ^ 4)))
  have htdag_pos : 0 < t_dag := Real.exp_pos _
  obtain ⟨t_numP, htnumP_pos, _, hnumP_bd⟩ :=
    exp_neg_rpow_le_exp_neg_mul_log (c_e := c_fail / 2) (γ := γ_fail) (P_exp := Freedman.PPar)
      (by linarith) hγf Freedman.PPar_pos.le
  obtain ⟨t_r1, htr1_pos, _, hr1_bd⟩ :=
    const_mul_rpow_le_rpow (C := 4 * C_chi) (β₁ := Freedman.chiPar) (β₂ := Freedman.K0Par)
      (by positivity) (by unfold Freedman.chiPar Freedman.K0Par; norm_num)
  obtain ⟨t_r2, htr2_pos, _, hr2_bd⟩ :=
    const_mul_rpow_le_rpow (C := 4 * (C_exp + C_guard)) (β₁ := 8 + Freedman.nuPar) (β₂ := Freedman.K0Par)
      (by positivity) (by unfold Freedman.nuPar Freedman.K0Par; norm_num)
  obtain ⟨t_r3, htr3_pos, _, hr3_bd⟩ :=
    const_mul_rpow_le_rpow (C := 6) (β₁ := Freedman.K0Par * Freedman.alphaPar) (β₂ := Freedman.K0Par)
      (by norm_num) (by unfold Freedman.alphaPar Freedman.nuPar Freedman.K0Par; norm_num)
  let C_greed : ℝ := (15 + 2 * C_guard) ^ 3 + 2
  obtain ⟨t_gr, htgr_pos, _, hgr_bd⟩ :=
    const_mul_rpow_le_rpow (C := C_greed) (β₁ := (3 / 10 : ℝ) * Freedman.nuPar) (β₂ := Freedman.nuPar)
      (by dsimp only [C_greed]; positivity) (by unfold Freedman.nuPar; norm_num)
  let C_leaf : ℝ := 324 * (1 + 1 / |Real.log q|)
  have hP_gap : Freedman.AtailPar + 1 < Freedman.PPar * Freedman.alphaPar - 3 * Freedman.K0Par := by
    have h1 := Freedman.P_gt_threshold
    have hα := Freedman.alphaPar_pos
    have hmul : 4 * Freedman.AtailPar + 10 * Freedman.K0Par < Freedman.PPar * Freedman.alphaPar := by
      rwa [div_lt_iff₀ hα] at h1
    have hA := Freedman.AtailPar_pos
    unfold Freedman.K0Par at hmul ⊢; linarith
  obtain ⟨t_lf1, htlf1_pos, _, hlf1_bd⟩ :=
    linear_log_le_rpow_neg (C := 2 * C_leaf) (α := 1) (by dsimp only [C_leaf]; positivity) zero_lt_one
  let c_p : ℝ := min (c_fail / 8) (1 / 2)
  have hcp_pos : 0 < c_p := lt_min (by linarith) (by norm_num)
  obtain ⟨t_nl, htnl_pos, _, hnl_bd⟩ :=
    poly_log_mul_exp_neg_rpow_le (C_pre := 4 * C_leaf) (p_pow := 3 * Freedman.K0Par)
      (c_e := c_fail / 2) (c_t := c_fail / 4) (γ := γ_fail * Freedman.alphaPar)
      (by dsimp only [C_leaf]; positivity) (by unfold Freedman.K0Par; norm_num)
      (by linarith) (mul_pos hγf Freedman.alphaPar_pos)
  let t_setup : ℝ :=
    min (1 / 10) <| min t_sp <| min t_rad <| min t_dag <| min t_numP <|
    min t_r1 <| min t_r2 <| min t_r3 <| min t_gr <| min t_lf1 t_nl
  have htsetup_pos : 0 < t_setup :=
    lt_min (by norm_num) <| lt_min htsp_pos <| lt_min htrad_pos <| lt_min htdag_pos <|
    lt_min htnumP_pos <| lt_min htr1_pos <| lt_min htr2_pos <| lt_min htr3_pos <|
    lt_min htgr_pos <| lt_min htlf1_pos htnl_pos
  refine ⟨t_setup, c_p, htsetup_pos, min_le_left _ _, hcp_pos, min_le_right _ _, ?_⟩
  intro P H I hq hNc ht0 hCord_le hCheat_le hc_t hγ_t hc_h hγ_h hCchi_le hCexp_le hCguard_le
    P_full P_flip
  have ht_le : ∀ j, H.clock j ≤ t_setup := fun j => (clock_le_clock0 P H j).trans ht0
  have ht_sp_le : H.clock 0 ≤ t_sp := (ht_le 0).trans ((min_le_right _ _).trans (min_le_left _ _))
  have ht_rad_le : H.clock 0 ≤ t_rad :=
    (ht_le 0).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have ht_dag_le : ∀ j, H.clock j ≤ t_dag := fun j =>
    (ht_le j).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_left _ _))))
  have ht_numP_le : ∀ j, H.clock j ≤ t_numP := fun j =>
    (ht_le j).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))))
  have ht_r1_le : ∀ j, H.clock j ≤ t_r1 := fun j =>
    (ht_le j).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
        (min_le_left _ _))))))
  have ht_r2_le : ∀ j, H.clock j ≤ t_r2 := fun j =>
    (ht_le j).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans (min_le_left _ _)))))))
  have ht_r3_le : ∀ j, H.clock j ≤ t_r3 := fun j =>
    (ht_le j).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))))))
  have ht_gr_le : ∀ j, H.clock j ≤ t_gr := fun j =>
    (ht_le j).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
          (min_le_left _ _)))))))))
  have ht_lf1_le : ∀ j, H.clock j ≤ t_lf1 := fun j =>
    (ht_le j).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
          ((min_le_right _ _).trans (min_le_left _ _))))))))))
  have ht_nl_le : ∀ j, H.clock j ≤ t_nl := fun j =>
    (ht_le j).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
          ((min_le_right _ _).trans (min_le_right _ _))))))))))
  -- Verify geometric inequalities for `pendWitness_dependsOnlyOn` & `stagePendingEv_subset_pendWitness`
  have hchi_small : ∀ j : ℕ,
      I.sw.C_chi * (H.clock j) ^ (-Freedman.chiPar) + 1 ≤ (H.clock j) ^ (-Freedman.K0Par) / 2 := fun j => by
    have htj := H.clock_pos j
    have h1 := hr1_bd (H.clock j) htj (ht_r1_le j)
    have h2 : 4 * C_chi * (H.clock j) ^ (-Freedman.chiPar) ≤ (H.clock j) ^ (-Freedman.K0Par) := by
      have hmul := mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg htj.le (-(Freedman.chiPar + Freedman.K0Par)))
      have hL : 4 * C_chi * (H.clock j) ^ Freedman.K0Par * (H.clock j) ^ (-(Freedman.chiPar + Freedman.K0Par)) =
          4 * C_chi * (H.clock j) ^ (-Freedman.chiPar) := by
        rw [mul_assoc, ← Real.rpow_add htj]; congr 2; ring
      have hR : (H.clock j) ^ Freedman.chiPar * (H.clock j) ^ (-(Freedman.chiPar + Freedman.K0Par)) =
          (H.clock j) ^ (-Freedman.K0Par) := by rw [← Real.rpow_add htj]; congr 1; ring
      rwa [hL, hR] at hmul
    have hge1 : (1 : ℝ) ≤ (H.clock j) ^ (-Freedman.chiPar) := by
      have := Real.rpow_le_rpow_of_nonpos htj (H.clock_le_one j) (neg_nonpos.mpr Freedman.chiPar_pos.le)
      simpa using this
    have hCc : I.sw.C_chi * (H.clock j) ^ (-Freedman.chiPar) ≤ C_chi * (H.clock j) ^ (-Freedman.chiPar) :=
      mul_le_mul_of_nonneg_right hCchi_le (Real.rpow_nonneg htj.le _)
    nlinarith only [h2, hge1, hCc, hCchi]
  have h11_small : ∀ j : ℕ, (H.clock j) ^ (-11 : ℝ) ≤ (H.clock j) ^ (-Freedman.K0Par) / 2 := fun j => by
    have h := (hrad_thm P H hq hNc ht_rad_le (j := j) (u := .init 0) (v := .init 0) (Nat.zero_le j)
      Relation.ReflTransGen.refl).2
    have hnn : 0 ≤ (H.clock j) ^ (-Freedman.K0Par) := Real.rpow_nonneg (H.clock_pos j).le _
    linarith
  have hr_rad : ∀ j : ℕ, 1 ≤ lookbackStage P H j →
      witnessRadius P H j / 2 + witnessRadius P H (lookbackStage P H j) ≤ witnessRadius P H j := fun j hr1 => by
    have htj := H.clock_pos j
    have hj1 : 1 ≤ j := by
      by_contra h0; have : j = 0 := by omega
      subst this; unfold lookbackStage at hr1; simp at hr1
    have hzr := (lookbackStage_spec P H hj1).2 hr1
    have h1 := hr3_bd (H.clock j) htj (ht_r3_le j)
    have h2 : 6 * (H.clock j) ^ (-(Freedman.K0Par * Freedman.alphaPar)) ≤ (H.clock j) ^ (-Freedman.K0Par) := by
      have hmul := mul_le_mul_of_nonneg_right h1
        (Real.rpow_nonneg htj.le (-(Freedman.K0Par * Freedman.alphaPar + Freedman.K0Par)))
      have hL : 6 * (H.clock j) ^ Freedman.K0Par *
            (H.clock j) ^ (-(Freedman.K0Par * Freedman.alphaPar + Freedman.K0Par)) =
          6 * (H.clock j) ^ (-(Freedman.K0Par * Freedman.alphaPar)) := by
        rw [mul_assoc, ← Real.rpow_add htj]; congr 2; ring
      have hR : (H.clock j) ^ (Freedman.K0Par * Freedman.alphaPar) *
            (H.clock j) ^ (-(Freedman.K0Par * Freedman.alphaPar + Freedman.K0Par)) =
          (H.clock j) ^ (-Freedman.K0Par) := by rw [← Real.rpow_add htj]; congr 1; ring
      rwa [hL, hR] at hmul
    have hWr_le : (witnessRadius P H (lookbackStage P H j) : ℝ) ≤
        2 * (H.clock j) ^ (-(Freedman.K0Par * Freedman.alphaPar)) := by
      unfold witnessRadius
      have hexp_le : Real.exp (Freedman.K0Par * H.zClock (lookbackStage P H j)) ≤
          (H.clock j) ^ (-(Freedman.K0Par * Freedman.alphaPar)) := by
        rw [← exp_mul_zClock P H j (Freedman.K0Par * Freedman.alphaPar), mul_assoc]
        exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hzr.1 Freedman.K0Par_pos.le)
      have hge1 : (1 : ℝ) ≤ (H.clock j) ^ (-(Freedman.K0Par * Freedman.alphaPar)) := by
        have := Real.rpow_le_rpow_of_nonpos htj (H.clock_le_one j)
          (neg_nonpos.mpr (mul_pos Freedman.K0Par_pos Freedman.alphaPar_pos).le)
        simpa using this
      have hc := Nat.ceil_lt_add_one (Real.exp_pos (Freedman.K0Par * H.zClock (lookbackStage P H j))).le
      linarith only [hc, hexp_le, hge1]
    have hWj_ge : (H.clock j) ^ (-Freedman.K0Par) ≤ (witnessRadius P H j : ℝ) := by
      unfold witnessRadius; rw [← exp_mul_zClock P H j Freedman.K0Par]; exact Nat.le_ceil _
    have hge6 : (6 : ℝ) ≤ (witnessRadius P H j : ℝ) := by
      have hge1 : (1 : ℝ) ≤ (H.clock j) ^ (-(Freedman.K0Par * Freedman.alphaPar)) := by
        have := Real.rpow_le_rpow_of_nonpos htj (H.clock_le_one j)
          (neg_nonpos.mpr (mul_pos Freedman.K0Par_pos Freedman.alphaPar_pos).le)
        simpa using this
      linarith
    have hdiv : 3 * (witnessRadius P H (lookbackStage P H j) : ℝ) ≤ (witnessRadius P H j : ℝ) := by linarith
    have hnat : 3 * witnessRadius P H (lookbackStage P H j) ≤ witnessRadius P H j := by exact_mod_cast hdiv
    omega
  have hexpl_rad : ∀ j : ℕ, 1 ≤ lookbackStage P H j →
      I.cm.C_exp * Real.exp ((8 + Freedman.nuPar) * H.zClock j) +
        I.cm.C_guard * Real.exp (Freedman.uPar * H.zClock j) ≤
        (witnessRadius P H j / 2 : ℕ) := fun j _ => by
    have htj := H.clock_pos j
    have h1 := hr2_bd (H.clock j) htj (ht_r2_le j)
    have h2 : 4 * (C_exp + C_guard) * (H.clock j) ^ (-(8 + Freedman.nuPar)) ≤
        (H.clock j) ^ (-Freedman.K0Par) := by
      have hmul := mul_le_mul_of_nonneg_right h1
        (Real.rpow_nonneg htj.le (-(8 + Freedman.nuPar + Freedman.K0Par)))
      have hL : 4 * (C_exp + C_guard) * (H.clock j) ^ Freedman.K0Par *
            (H.clock j) ^ (-(8 + Freedman.nuPar + Freedman.K0Par)) =
          4 * (C_exp + C_guard) * (H.clock j) ^ (-(8 + Freedman.nuPar)) := by
        rw [mul_assoc, ← Real.rpow_add htj]; congr 2; ring
      have hR : (H.clock j) ^ (8 + Freedman.nuPar) *
            (H.clock j) ^ (-(8 + Freedman.nuPar + Freedman.K0Par)) =
          (H.clock j) ^ (-Freedman.K0Par) := by rw [← Real.rpow_add htj]; congr 1; ring
      rwa [hL, hR] at hmul
    have hu_le : Real.exp (Freedman.uPar * H.zClock j) ≤
        Real.exp ((8 + Freedman.nuPar) * H.zClock j) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
        (by unfold Freedman.uPar Freedman.nuPar; norm_num) (zClock_nonneg P H j))
    have hsum_le : I.cm.C_exp * Real.exp ((8 + Freedman.nuPar) * H.zClock j) +
          I.cm.C_guard * Real.exp (Freedman.uPar * H.zClock j) ≤
        (C_exp + C_guard) * (H.clock j) ^ (-(8 + Freedman.nuPar)) := by
      rw [← exp_mul_zClock P H j (8 + Freedman.nuPar)]
      have he1 := mul_le_mul_of_nonneg_right hCexp_le (Real.exp_pos ((8 + Freedman.nuPar) * H.zClock j)).le
      have he2 : I.cm.C_guard * Real.exp (Freedman.uPar * H.zClock j) ≤
          C_guard * Real.exp ((8 + Freedman.nuPar) * H.zClock j) :=
        mul_le_mul hCguard_le hu_le (Real.exp_pos _).le (le_trans zero_le_one hCguard)
      linarith only [he1, he2]
    have hWj_ge : (H.clock j) ^ (-Freedman.K0Par) ≤ (witnessRadius P H j : ℝ) := by
      unfold witnessRadius; rw [← exp_mul_zClock P H j Freedman.K0Par]; exact Nat.le_ceil _
    have hdiv_ge : (witnessRadius P H j : ℝ) / 2 - 1 ≤ (witnessRadius P H j / 2 : ℕ) := by
      have hmod := Nat.div_add_mod (witnessRadius P H j) 2
      have hlt : witnessRadius P H j % 2 ≤ 1 := Nat.lt_succ_iff.mp (Nat.mod_lt _ two_pos)
      have hcast : 2 * ((witnessRadius P H j / 2 : ℕ) : ℝ) + ((witnessRadius P H j % 2 : ℕ) : ℝ) =
          (witnessRadius P H j : ℝ) := by exact_mod_cast hmod
      have hltR : ((witnessRadius P H j % 2 : ℕ) : ℝ) ≤ 1 := by exact_mod_cast hlt
      linarith only [hcast, hltR]
    have hge4 : (4 : ℝ) ≤ (H.clock j) ^ (-Freedman.K0Par) := by
      have hge1 : (1 : ℝ) ≤ (H.clock j) ^ (-(8 + Freedman.nuPar)) := by
        have := Real.rpow_le_rpow_of_nonpos htj (H.clock_le_one j)
          (show -(8 + Freedman.nuPar) ≤ 0 by unfold Freedman.nuPar; norm_num)
        simpa using this
      nlinarith only [h2, hge1, hCexp, hCguard]
    linarith only [hsum_le, h2, hWj_ge, hdiv_ge, hge4]
  have hgreedy_room : ∀ j : ℕ, 1 ≤ lookbackStage P H j →
      let r := lookbackStage P H j
      let M_excl := (2 * (3 * witnessRadius P H r +
        Nat.ceil (I.cm.C_guard * Real.exp (Freedman.uPar * H.zClock j))) + 1) ^ 3
      ancBranchCount P H j * M_excl <
        (1 + Nat.floor (Real.exp (Freedman.nuPar * H.zClock j))) + M_excl := fun j hr1 => by
    intro r M_excl
    have htj := H.clock_pos j
    have hj1 : 1 ≤ j := by
      by_contra h0; have : j = 0 := by omega
      subst this; unfold lookbackStage at hr1; simp at hr1
    have hzr := (lookbackStage_spec P H hj1).2 hr1
    have hge1_30 : (1 : ℝ) ≤ (H.clock j) ^ (-(Freedman.nuPar / 30)) := by
      have := Real.rpow_le_rpow_of_nonpos htj (H.clock_le_one j)
        (show -(Freedman.nuPar / 30) ≤ 0 by unfold Freedman.nuPar; norm_num)
      simpa using this
    have hWr : (witnessRadius P H r : ℝ) ≤ 2 * (H.clock j) ^ (-(Freedman.nuPar / 30)) := by
      unfold witnessRadius
      have hKα : Freedman.K0Par * Freedman.alphaPar = Freedman.nuPar / 30 := by
        unfold Freedman.alphaPar Freedman.K0Par; field_simp
      have hexp : Real.exp (Freedman.K0Par * H.zClock r) ≤
          (H.clock j) ^ (-(Freedman.nuPar / 30)) := by
        rw [← exp_mul_zClock P H j (Freedman.nuPar / 30), ← hKα, mul_assoc]
        exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hzr.1 Freedman.K0Par_pos.le)
      have hc := Nat.ceil_lt_add_one (Real.exp_pos (Freedman.K0Par * H.zClock r)).le
      linarith only [hc, hexp, hge1_30]
    have hRg : (Nat.ceil (I.cm.C_guard * Real.exp (Freedman.uPar * H.zClock j)) : ℝ) ≤
        (C_guard + 1) * (H.clock j) ^ (-(Freedman.nuPar / 30)) := by
      have hu_le : Real.exp (Freedman.uPar * H.zClock j) ≤ (H.clock j) ^ (-(Freedman.nuPar / 30)) := by
        rw [← exp_mul_zClock P H j (Freedman.nuPar / 30)]
        exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
          (by unfold Freedman.uPar Freedman.nuPar; norm_num) (zClock_nonneg P H j))
      have hc := Nat.ceil_lt_add_one
        (show 0 ≤ I.cm.C_guard * Real.exp (Freedman.uPar * H.zClock j) by
          have := I.cm.hCguard_ge1; positivity)
      have hmul := mul_le_mul hCguard_le hu_le (Real.exp_pos _).le (le_trans zero_le_one hCguard)
      linarith only [hc, hmul, hge1_30]
    have hM_le : (M_excl : ℝ) ≤ (15 + 2 * C_guard) ^ 3 * (H.clock j) ^ (-(Freedman.nuPar / 10)) := by
      have hinner : 2 * (3 * (witnessRadius P H r : ℝ) +
            (Nat.ceil (I.cm.C_guard * Real.exp (Freedman.uPar * H.zClock j)) : ℝ)) + 1 ≤
          (15 + 2 * C_guard) * (H.clock j) ^ (-(Freedman.nuPar / 30)) := by
        linarith only [hWr, hRg, hge1_30]
      have hpow : (M_excl : ℝ) ≤
          ((15 + 2 * C_guard) * (H.clock j) ^ (-(Freedman.nuPar / 30))) ^ 3 := by
        have hcast : (M_excl : ℝ) =
            (2 * (3 * (witnessRadius P H r : ℝ) +
              (Nat.ceil (I.cm.C_guard * Real.exp (Freedman.uPar * H.zClock j)) : ℝ)) + 1) ^ 3 := by
          dsimp only [M_excl]; push_cast; rfl
        rw [hcast]
        exact pow_le_pow_left₀ (by positivity) hinner 3
      calc (M_excl : ℝ) ≤ ((15 + 2 * C_guard) * (H.clock j) ^ (-(Freedman.nuPar / 30))) ^ 3 := hpow
        _ = (15 + 2 * C_guard) ^ 3 * (H.clock j) ^ (-(Freedman.nuPar / 10)) := by
            rw [mul_pow, ← Real.rpow_natCast ((H.clock j) ^ _) 3, ← Real.rpow_mul htj.le]
            congr 2; ring
    have hb_le : (ancBranchCount P H j : ℝ) ≤ (H.clock j) ^ (-((2 / 10 : ℝ) * Freedman.nuPar)) := by
      unfold ancBranchCount; rw [ite_eq_left hr1, ← exp_mul_zClock P H j]
      exact Nat.floor_le (Real.exp_pos _).le
    have hprod_le : (ancBranchCount P H j : ℝ) * (M_excl : ℝ) <
        Real.exp (Freedman.nuPar * H.zClock j) := by
      have h1 := hgr_bd (H.clock j) htj (ht_gr_le j)
      have h2 : C_greed * (H.clock j) ^ (-((3 / 10 : ℝ) * Freedman.nuPar)) ≤
          (H.clock j) ^ (-Freedman.nuPar) := by
        have hmul := mul_le_mul_of_nonneg_right h1
          (Real.rpow_nonneg htj.le (-((13 / 10 : ℝ) * Freedman.nuPar)))
        have hL : C_greed * (H.clock j) ^ Freedman.nuPar *
              (H.clock j) ^ (-((13 / 10 : ℝ) * Freedman.nuPar)) =
            C_greed * (H.clock j) ^ (-((3 / 10 : ℝ) * Freedman.nuPar)) := by
          rw [mul_assoc, ← Real.rpow_add htj]; congr 2; ring
        have hR : (H.clock j) ^ ((3 / 10 : ℝ) * Freedman.nuPar) *
              (H.clock j) ^ (-((13 / 10 : ℝ) * Freedman.nuPar)) =
            (H.clock j) ^ (-Freedman.nuPar) := by rw [← Real.rpow_add htj]; congr 1; ring
        rwa [hL, hR] at hmul
      have hstrict : (15 + 2 * C_guard) ^ 3 < C_greed := by dsimp only [C_greed]; linarith
      have hpos_r : 0 < (H.clock j) ^ (-((3 / 10 : ℝ) * Freedman.nuPar)) :=
        Real.rpow_pos_of_pos htj _
      calc (ancBranchCount P H j : ℝ) * (M_excl : ℝ)
          ≤ (H.clock j) ^ (-((2 / 10 : ℝ) * Freedman.nuPar)) *
              ((15 + 2 * C_guard) ^ 3 * (H.clock j) ^ (-(Freedman.nuPar / 10))) :=
            mul_le_mul hb_le hM_le (Nat.cast_nonneg _) (Real.rpow_nonneg htj.le _)
        _ = (15 + 2 * C_guard) ^ 3 * (H.clock j) ^ (-((3 / 10 : ℝ) * Freedman.nuPar)) := by
            rw [show (H.clock j) ^ (-((2 / 10 : ℝ) * Freedman.nuPar)) *
                  ((15 + 2 * C_guard) ^ 3 * (H.clock j) ^ (-(Freedman.nuPar / 10))) =
                (15 + 2 * C_guard) ^ 3 * ((H.clock j) ^ (-((2 / 10 : ℝ) * Freedman.nuPar)) *
                  (H.clock j) ^ (-(Freedman.nuPar / 10))) by ring, ← Real.rpow_add htj]
            congr 2; ring
        _ < C_greed * (H.clock j) ^ (-((3 / 10 : ℝ) * Freedman.nuPar)) :=
            mul_lt_mul_of_pos_right hstrict hpos_r
        _ ≤ (H.clock j) ^ (-Freedman.nuPar) := h2
        _ = Real.exp (Freedman.nuPar * H.zClock j) := (exp_mul_zClock P H j _).symm
    have hfl := Nat.lt_floor_add_one (Real.exp (Freedman.nuPar * H.zClock j))
    have hltR : ((ancBranchCount P H j * M_excl : ℕ) : ℝ) <
        (((1 + Nat.floor (Real.exp (Freedman.nuPar * H.zClock j))) + M_excl : ℕ) : ℝ) := by
      push_cast; linarith [Nat.cast_nonneg (α := ℝ) M_excl]
    exact_mod_cast hltR
  -- Prove simultaneous numerical failure bounds for `ordNumFail` and `heatNumFail`
  have hord_fail : ∀ (s : Fin H.m) (y : Torus3D H.L),
      P_full.eventProb (I.sw.ordNumFail s y) ≤
        Real.exp (-(c_fail / 2) * (H.clock (s.val + 1)) ^ (-γ_fail)) := fun s y => by
    obtain ⟨α, _, A, C, Fail, hcnt, hf, hcov⟩ := I.sw.ordNumFail_cyl s y
    have hts := H.clock_pos (s.val + 1)
    have hts1 := H.clock_le_one (s.val + 1)
    have hstep_f : ∀ a ∈ A, P_full.eventProb (Fail a) ≤
        Real.exp (-c_fail * (H.clock (s.val + 1)) ^ (-γ_fail)) * P_full.eventProb (C a) := fun a ha => by
      refine (hf a ha).trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (P_full.eventProb_nonneg _))
      have hpow : (H.clock (s.val + 1)) ^ (-γ_fail) ≤ (H.clock (s.val + 1)) ^ (-I.sw.γ_tile_fail) :=
        Real.rpow_le_rpow_of_exponent_ge hts hts1 (neg_le_neg hγ_t)
      have hmul : c_fail * (H.clock (s.val + 1)) ^ (-γ_fail) ≤
          I.sw.c_tile_fail * (H.clock (s.val + 1)) ^ (-I.sw.γ_tile_fail) :=
        mul_le_mul hc_t hpow (Real.rpow_nonneg hts.le _) (le_trans hcf.le hc_t)
      linarith
    exact stageReplayDAG_simultaneous_numFail_bound P H P_full I.sw.dagBound
      (C_o := C_ord) (C_h := C_heat) (c_fail := c_fail) (γ_fail := γ_fail) (j := s.val + 1)
      I.sw.hdagBound_pos hCord hCheat hcf hγf
      (fun v hv => (I.sw.hdagBound_ord v hv).trans
        (mul_le_mul_of_nonneg_right hCord_le (by linarith [zClock_nonneg P H v.stageIdx])))
      (fun v hv => (I.ht.hdagBound_heat v hv).trans
        (mul_le_mul_of_nonneg_right hCheat_le (sq_nonneg _)))
      I.sw.dagCuts I.ht.hdag_step (.prelimReset s y) le_rfl A C Fail (I.sw.ordNumFail s y)
      hcnt hstep_f hcov (by simpa only [hq, hNc, t_dag, C_cubic] using ht_dag_le (s.val + 1))
  have hheat_fail : ∀ (s : Fin H.m) (y : Torus3D H.L), s.val + 1 ≤ H.J_clear →
      P_full.eventProb (I.ht.heatNumFail s y) ≤
        Real.exp (-(c_fail / 2) * (H.clock (s.val + 1)) ^ (-γ_fail)) := fun s y hsJ => by
    obtain ⟨α, _, A, C, Fail, hcnt, hf, hcov⟩ := I.ht.heatNumFail_cyl s y hsJ
    have hts := H.clock_pos (s.val + 1)
    have hts1 := H.clock_le_one (s.val + 1)
    have hstep_f : ∀ a ∈ A, P_full.eventProb (Fail a) ≤
        Real.exp (-c_fail * (H.clock (s.val + 1)) ^ (-γ_fail)) * P_full.eventProb (C a) := fun a ha => by
      refine (hf a ha).trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (P_full.eventProb_nonneg _))
      have hpow : (H.clock (s.val + 1)) ^ (-γ_fail) ≤ (H.clock (s.val + 1)) ^ (-I.ht.γ_heat_fail) :=
        Real.rpow_le_rpow_of_exponent_ge hts hts1 (neg_le_neg hγ_h)
      have hmul : c_fail * (H.clock (s.val + 1)) ^ (-γ_fail) ≤
          I.ht.c_heat_fail * (H.clock (s.val + 1)) ^ (-I.ht.γ_heat_fail) :=
        mul_le_mul hc_h hpow (Real.rpow_nonneg hts.le _) (le_trans hcf.le hc_h)
      linarith
    exact stageReplayDAG_simultaneous_numFail_bound P H P_full I.sw.dagBound
      (C_o := C_ord) (C_h := C_heat) (c_fail := c_fail) (γ_fail := γ_fail) (j := s.val + 1)
      I.sw.hdagBound_pos hCord hCheat hcf hγf
      (fun v hv => (I.sw.hdagBound_ord v hv).trans
        (mul_le_mul_of_nonneg_right hCord_le (by linarith [zClock_nonneg P H v.stageIdx])))
      (fun v hv => (I.ht.hdagBound_heat v hv).trans
        (mul_le_mul_of_nonneg_right hCheat_le (sq_nonneg _)))
      I.sw.dagCuts I.ht.hdag_step (.clearingAnchor s y) le_rfl A C Fail (I.ht.heatNumFail s y)
      hcnt hstep_f hcov (by simpa only [hq, hNc, t_dag, C_cubic] using ht_dag_le (s.val + 1))
  -- Helper: cardinality of `(stages ×ˢ sites)` at stage `j`: `≤ (C_leaf / 3) * (1 + z_j) * t_j^{-3 K₀}`
  have hleaf_pair_card : ∀ (j : ℕ) (x : Torus3D H.L),
      (((Finset.univ.filter fun s : Fin H.m => lookbackStage P H j < s.val + 1 ∧ s.val + 1 ≤ j) ×ˢ
        (Finset.univ.filter fun y : Torus3D H.L =>
          (ResetGeom.torusL1Dist H.L x y : ℝ) ≤ (H.clock j) ^ (-Freedman.K0Par) / 2)).card : ℝ) ≤
        (C_leaf / 3) * (1 + H.zClock j) * (H.clock j) ^ (-(3 * Freedman.K0Par)) := fun j x => by
    have htj := H.clock_pos j
    have hst_card : ((Finset.univ.filter fun s : Fin H.m =>
          lookbackStage P H j < s.val + 1 ∧ s.val + 1 ≤ j).card : ℝ) ≤
        (1 + 1 / |Real.log q|) * (1 + H.zClock j) := by
      have hsub : (Finset.univ.filter fun s : Fin H.m =>
            lookbackStage P H j < s.val + 1 ∧ s.val + 1 ≤ j).image (fun s => s.val) ⊆
          Finset.range j := fun k hk => by
        rcases Finset.mem_image.mp hk with ⟨s, hs, rfl⟩
        exact Finset.mem_range.mpr (by have := (Finset.mem_filter.mp hs).2.2; omega)
      have hc : (Finset.univ.filter fun s : Fin H.m =>
            lookbackStage P H j < s.val + 1 ∧ s.val + 1 ≤ j).card ≤ j := by
        rw [← Finset.card_image_of_injective _ Fin.val_injective]
        exact (Finset.card_le_card hsub).trans_eq (Finset.card_range j)
      have hj_le : (j : ℝ) ≤ H.zClock j / |Real.log q| := by
        rw [le_div_iff₀ habs_pos, ← hq]; exact stage_mul_abs_log_q_le_zClock P H j
      have hcast : ((Finset.univ.filter fun s : Fin H.m =>
            lookbackStage P H j < s.val + 1 ∧ s.val + 1 ≤ j).card : ℝ) ≤ (j : ℝ) := by
        exact_mod_cast hc
      have hzj := zClock_nonneg P H j
      have h1q : 0 ≤ 1 / |Real.log q| := by positivity
      rw [div_eq_mul_inv, mul_comm, ← one_div] at hj_le
      nlinarith only [hcast, hj_le, hzj, h1q]
    have hsite_card : ((Finset.univ.filter fun y : Torus3D H.L =>
          (ResetGeom.torusL1Dist H.L x y : ℝ) ≤ (H.clock j) ^ (-Freedman.K0Par) / 2).card : ℝ) ≤
        27 * (H.clock j) ^ (-(3 * Freedman.K0Par)) := by
      let R := Nat.floor ((H.clock j) ^ (-Freedman.K0Par) / 2)
      have hsub : (Finset.univ.filter fun y : Torus3D H.L =>
            (ResetGeom.torusL1Dist H.L x y : ℝ) ≤ (H.clock j) ^ (-Freedman.K0Par) / 2) ⊆
          Finset.univ.filter fun y : Torus3D H.L => ResetGeom.torusL1Dist H.L x y ≤ R := fun y hy =>
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.le_floor (Finset.mem_filter.mp hy).2⟩
      have h1 : ((Finset.univ.filter fun y : Torus3D H.L =>
            (ResetGeom.torusL1Dist H.L x y : ℝ) ≤ (H.clock j) ^ (-Freedman.K0Par) / 2).card : ℝ) ≤
          (2 * (R : ℝ) + 1) ^ 3 := by
        exact_mod_cast (Finset.card_le_card hsub).trans (ResetGeom.card_torus_l1_ball_le x R)
      have hR : (R : ℝ) ≤ (H.clock j) ^ (-Freedman.K0Par) / 2 := Nat.floor_le (by positivity)
      have hge1 : (1 : ℝ) ≤ (H.clock j) ^ (-Freedman.K0Par) := by
        have := Real.rpow_le_rpow_of_nonpos htj (H.clock_le_one j)
          (neg_nonpos.mpr Freedman.K0Par_pos.le)
        simpa using this
      have h2 : 2 * (R : ℝ) + 1 ≤ 3 * (H.clock j) ^ (-Freedman.K0Par) := by linarith
      calc _ ≤ (3 * (H.clock j) ^ (-Freedman.K0Par)) ^ 3 := h1.trans (pow_le_pow_left₀ (by positivity) h2 3)
        _ = 27 * (H.clock j) ^ (-(3 * Freedman.K0Par)) := by
            rw [mul_pow, ← Real.rpow_natCast ((H.clock j) ^ (-Freedman.K0Par)) 3,
              ← Real.rpow_mul htj.le]; norm_num; ring_nf
    rw [Finset.card_product, Nat.cast_mul]
    have h1 : 0 ≤ (1 + 1 / |Real.log q|) * (1 + H.zClock j) :=
      mul_nonneg (add_nonneg zero_le_one (div_nonneg zero_le_one habs_pos.le))
        (add_nonneg zero_le_one (zClock_nonneg P H j))
    calc _ ≤ ((1 + 1 / |Real.log q|) * (1 + H.zClock j)) * (27 * (H.clock j) ^ (-(3 * Freedman.K0Par))) :=
          mul_le_mul hst_card hsite_card (Nat.cast_nonneg _) h1
      _ ≤ (C_leaf / 3) * (1 + H.zClock j) * (H.clock j) ^ (-(3 * Freedman.K0Par)) := by
          have h2 : 0 ≤ (H.clock j) ^ (-(3 * Freedman.K0Par)) := Real.rpow_nonneg htj.le _
          have h3 : (1 + 1 / |Real.log q|) * (1 + H.zClock j) * (27 * (H.clock j) ^ (-(3 * Freedman.K0Par))) =
              (27 : ℝ) * ((1 + 1 / |Real.log q|) * (1 + H.zClock j) * (H.clock j) ^ (-(3 * Freedman.K0Par))) := by ring
          have h4 : (C_leaf / 3) * (1 + H.zClock j) * (H.clock j) ^ (-(3 * Freedman.K0Par)) =
              (108 : ℝ) * ((1 + 1 / |Real.log q|) * (1 + H.zClock j) * (H.clock j) ^ (-(3 * Freedman.K0Par))) := by
            dsimp only [C_leaf]; ring
          rw [h3, h4]
          exact mul_le_mul_of_nonneg_right (by norm_num) (mul_nonneg h1 h2)
  -- Bound `pendFlipLeavesRaw` probability `≤ (1/6) exp(-AtailPar * z_j)` and `pendNumLeaves` `≤ (1/2) exp(-c_p e^{ξ_p z_j})` AND `≤ (1/3) exp(-AtailPar * z_j)`
  have hflip_leaves_bd : ∀ j ≤ H.J_clear, ∀ x : Torus3D H.L,
      P_flip.eventProb (pendFlipLeavesRaw P H I j x) ≤
        (1 / 6 : ℝ) * Real.exp (-(Freedman.AtailPar * H.zClock j)) := fun j _ x => by
    by_cases hj0 : j = 0
    · subst hj0
      have hemp : pendFlipLeavesRaw P H I 0 x = ∅ := by
        ext f; simp only [pendFlipLeavesRaw, Finset.mem_biUnion, Finset.mem_product,
          Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        rintro ⟨⟨s, _⟩, ⟨⟨_, hle, _⟩, _⟩, _⟩; omega
      rw [hemp]; simp [Replay.FiniteProductSpace.eventProb]; positivity
    · have hj1 : 1 ≤ j := Nat.pos_of_ne_zero hj0
      have htj := H.clock_pos j
      let st_f := Finset.univ.filter fun s : Fin H.m =>
        lookbackStage P H j < s.val + 1 ∧ s.val + 1 ≤ j ∧ (H.clock (s.val + 1)) ^ Freedman.aPar < H.lam
      let sites := Finset.univ.filter fun y : Torus3D H.L =>
        (ResetGeom.torusL1Dist H.L x y : ℝ) ≤ (H.clock j) ^ (-Freedman.K0Par) / 2
      have heach : ∀ p ∈ st_f ×ˢ sites,
          P_flip.eventProb (spatialCountAlarmFlipEvent H.L H.m (p.1.val + 1)
            (Nat.ceil (I.sw.C_chi * (H.clock (p.1.val + 1)) ^ (-Freedman.chiPar))) p.2) ≤
            Real.exp (-(Freedman.PPar * Freedman.alphaPar * H.zClock j)) := fun p hp => by
        have hps := (Finset.mem_filter.mp (Finset.mem_product.mp hp).1).2
        have hmono : spatialCountAlarmFlipEvent H.L H.m (p.1.val + 1)
              (Nat.ceil (I.sw.C_chi * (H.clock (p.1.val + 1)) ^ (-Freedman.chiPar))) p.2 ⊆
            spatialCountAlarmFlipEvent H.L H.m (p.1.val + 1)
              (Nat.ceil (C_chi * (H.clock (p.1.val + 1)) ^ (-Freedman.chiPar))) p.2 := fun f hf => by
          simp only [spatialCountAlarmFlipEvent, Finset.mem_filter, Finset.mem_univ, true_and] at hf ⊢
          refine hf.trans (Finset.card_le_card (Finset.filter_subset_filter _ fun u hu => ?_))
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hu).2.trans ?_⟩
          exact Nat.ceil_mono (mul_le_mul_of_nonneg_right hCchi_le
            (Real.rpow_nonneg (H.clock_pos _).le _))
        have hsp := (P_flip.eventProb_mono hmono).trans
          (hsp_thm P H hq ht_sp_le (Nat.succ_pos _) hps.2.2 p.2)
        have hgt := (lookbackStage_spec P H hj1).1 (p.1.val + 1) hps.1 hps.2.1
        have hmul := mul_le_mul_of_nonneg_left hgt.le Freedman.PPar_pos.le
        exact hsp.trans (Real.exp_le_exp.mpr (by linarith only [hmul]))
      have hcard_sub : ((st_f ×ˢ sites).card : ℝ) ≤
          (C_leaf / 3) * (1 + H.zClock j) * (H.clock j) ^ (-(3 * Freedman.K0Par)) := by
        refine (Nat.cast_le.mpr (Finset.card_le_card (Finset.product_subset_product
          (fun s hs => Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            (Finset.mem_filter.mp hs).2.1, (Finset.mem_filter.mp hs).2.2.1⟩)
          Finset.Subset.rfl))).trans (hleaf_pair_card j x)
      have hlin := hlf1_bd (H.clock j) htj (ht_lf1_le j)
      calc P_flip.eventProb (pendFlipLeavesRaw P H I j x)
          ≤ ∑ p ∈ st_f ×ˢ sites, P_flip.eventProb _ := P_flip.eventProb_biUnion_le _ _
        _ ≤ ((st_f ×ˢ sites).card : ℝ) * Real.exp (-(Freedman.PPar * Freedman.alphaPar * H.zClock j)) :=
            (Finset.sum_le_sum heach).trans (by rw [Finset.sum_const, nsmul_eq_mul])
        _ ≤ ((C_leaf / 3) * (1 + H.zClock j) * (H.clock j) ^ (-(3 * Freedman.K0Par))) *
              Real.exp (-(Freedman.PPar * Freedman.alphaPar * H.zClock j)) :=
            mul_le_mul_of_nonneg_right hcard_sub (Real.exp_pos _).le
        _ ≤ (1 / 6 : ℝ) * ((2 * C_leaf * (1 + H.zClock j)) *
              Real.exp (-(Freedman.PPar * Freedman.alphaPar - 3 * Freedman.K0Par) * H.zClock j)) := by
            rw [← exp_mul_zClock P H j (3 * Freedman.K0Par)]
            have hre : Real.exp (3 * Freedman.K0Par * H.zClock j) *
                Real.exp (-(Freedman.PPar * Freedman.alphaPar * H.zClock j)) =
                Real.exp (-(Freedman.PPar * Freedman.alphaPar - 3 * Freedman.K0Par) * H.zClock j) := by
              rw [← Real.exp_add]; congr 1; ring
            have heq : (C_leaf / 3) * (1 + H.zClock j) * Real.exp (3 * Freedman.K0Par * H.zClock j) *
                Real.exp (-(Freedman.PPar * Freedman.alphaPar * H.zClock j)) =
                (1 / 6 : ℝ) * ((2 * C_leaf * (1 + H.zClock j)) *
                  Real.exp (-(Freedman.PPar * Freedman.alphaPar - 3 * Freedman.K0Par) * H.zClock j)) := by
              rw [← hre]; ring
            exact heq.le
        _ ≤ (1 / 6 : ℝ) * Real.exp (-(Freedman.AtailPar * H.zClock j)) := by
            refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
            have h1 : 2 * C_leaf * (1 + H.zClock j) ≤ Real.exp (H.zClock j) := by
              rw [show Real.exp (H.zClock j) = (H.clock j) ^ (-1 : ℝ) by
                simpa using exp_mul_zClock P H j 1]
              exact hlin
            calc (2 * C_leaf * (1 + H.zClock j)) *
                  Real.exp (-(Freedman.PPar * Freedman.alphaPar - 3 * Freedman.K0Par) * H.zClock j)
                ≤ Real.exp (H.zClock j) *
                    Real.exp (-(Freedman.PPar * Freedman.alphaPar - 3 * Freedman.K0Par) * H.zClock j) :=
                  mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
              _ = Real.exp (-(Freedman.PPar * Freedman.alphaPar - 3 * Freedman.K0Par - 1) * H.zClock j) := by
                  rw [← Real.exp_add]; congr 1; ring
              _ ≤ Real.exp (-(Freedman.AtailPar * H.zClock j)) :=
                  Real.exp_le_exp.mpr (by
                    have := mul_le_mul_of_nonneg_right (show Freedman.AtailPar ≤ Freedman.PPar * Freedman.alphaPar - 3 * Freedman.K0Par - 1 by linarith only [hP_gap]) (zClock_nonneg P H j)
                    linarith only [this])
  -- Bound `pendNumLeaves` probability (BOTH `≤ (1/3) exp(-AtailPar z_j)` AND `≤ (1/2) exp(-c_p e^{ξ_p z_j})`)
  have hnum_leaves_bd : ∀ j ≤ H.J_clear, ∀ x : Torus3D H.L,
      P_full.eventProb (pendNumLeaves P H I j x) ≤
        (1 / 3 : ℝ) * Real.exp (-(Freedman.AtailPar * H.zClock j)) ∧
      P_full.eventProb (pendNumLeaves P H I j x) ≤
        (1 / 2 : ℝ) * Real.exp (-c_p * Real.exp (ξ_p * H.zClock j)) := fun j hj x => by
    by_cases hj0 : j = 0
    · subst hj0
      have hemp : pendNumLeaves P H I 0 x = ∅ := by
        ext ω; simp only [pendNumLeaves, Finset.mem_biUnion, Finset.mem_product,
          Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        rintro ⟨⟨s, _⟩, ⟨⟨_, hle⟩, _⟩, _⟩; omega
      rw [hemp]; simp [Replay.FiniteProductSpace.eventProb]; constructor <;> positivity
    · have hj1 : 1 ≤ j := Nat.pos_of_ne_zero hj0
      have htj := H.clock_pos j
      let st_n := Finset.univ.filter fun s : Fin H.m => lookbackStage P H j < s.val + 1 ∧ s.val + 1 ≤ j
      let sites := Finset.univ.filter fun y : Torus3D H.L =>
        (ResetGeom.torusL1Dist H.L x y : ℝ) ≤ (H.clock j) ^ (-Freedman.K0Par) / 2
      have hraw : P_full.eventProb (pendNumLeaves P H I j x) ≤
          (2 * (C_leaf / 3) * (1 + H.zClock j) * (H.clock j) ^ (-(3 * Freedman.K0Par))) *
            Real.exp (-(c_fail / 2) * (H.clock j) ^ (-(γ_fail * Freedman.alphaPar))) := by
        have heach : ∀ p ∈ st_n ×ˢ sites,
            P_full.eventProb (I.sw.ordNumFail p.1 p.2 ∪ I.ht.heatNumFail p.1 p.2) ≤
              2 * Real.exp (-(c_fail / 2) * (H.clock j) ^ (-(γ_fail * Freedman.alphaPar))) := fun p hp => by
          have hps := (Finset.mem_filter.mp (Finset.mem_product.mp hp).1).2
          have hgt := (lookbackStage_spec P H hj1).1 (p.1.val + 1) hps.1 hps.2
          have hpow_ge : (H.clock j) ^ (-(γ_fail * Freedman.alphaPar)) ≤
              (H.clock (p.1.val + 1)) ^ (-γ_fail) := by
            rw [← exp_mul_zClock P H j (γ_fail * Freedman.alphaPar),
              ← exp_mul_zClock P H (p.1.val + 1) γ_fail, mul_assoc]
            exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hgt.le hγf.le)
          have h1 : P_full.eventProb (I.sw.ordNumFail p.1 p.2) ≤
              Real.exp (-(c_fail / 2) * (H.clock j) ^ (-(γ_fail * Freedman.alphaPar))) :=
            (hord_fail p.1 p.2).trans (Real.exp_le_exp.mpr (by
              rw [neg_mul, neg_mul]
              exact neg_le_neg (mul_le_mul_of_nonneg_left hpow_ge (by linarith only [hcf]))))
          have h2 : P_full.eventProb (I.ht.heatNumFail p.1 p.2) ≤
              Real.exp (-(c_fail / 2) * (H.clock j) ^ (-(γ_fail * Freedman.alphaPar))) :=
            (hheat_fail p.1 p.2 (le_trans hps.2 hj)).trans (Real.exp_le_exp.mpr (by
              rw [neg_mul, neg_mul]
              exact neg_le_neg (mul_le_mul_of_nonneg_left hpow_ge (by linarith only [hcf]))))
          have hun : P_full.eventProb (I.sw.ordNumFail p.1 p.2 ∪ I.ht.heatNumFail p.1 p.2) ≤
              P_full.eventProb (I.sw.ordNumFail p.1 p.2) + P_full.eventProb (I.ht.heatNumFail p.1 p.2) := by
            unfold Replay.FiniteProductSpace.eventProb
            linarith [Finset.sum_union_inter (s₁ := I.sw.ordNumFail p.1 p.2)
              (s₂ := I.ht.heatNumFail p.1 p.2) (f := P_full.prob),
              Finset.sum_nonneg (s := I.sw.ordNumFail p.1 p.2 ∩ I.ht.heatNumFail p.1 p.2)
                fun ω _ => P_full.prob_nonneg ω]
          linarith only [hun, h1, h2]
        calc P_full.eventProb (pendNumLeaves P H I j x)
            ≤ ∑ p ∈ st_n ×ˢ sites, P_full.eventProb (I.sw.ordNumFail p.1 p.2 ∪ I.ht.heatNumFail p.1 p.2) :=
              P_full.eventProb_biUnion_le _ _
          _ ≤ ((st_n ×ˢ sites).card : ℝ) *
                (2 * Real.exp (-(c_fail / 2) * (H.clock j) ^ (-(γ_fail * Freedman.alphaPar)))) :=
              (Finset.sum_le_sum heach).trans (by rw [Finset.sum_const, nsmul_eq_mul])
          _ ≤ _ := by
              have hc := hleaf_pair_card j x
              have hnn : 0 ≤ Real.exp (-(c_fail / 2) * (H.clock j) ^ (-(γ_fail * Freedman.alphaPar))) :=
                (Real.exp_pos _).le
              have hmul := mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ 2 *
                Real.exp (-(c_fail / 2) * (H.clock j) ^ (-(γ_fail * Freedman.alphaPar))))
              linarith only [hmul]
      -- Second bound (stretched-exp): directly from `hnl_bd`!
      have hstr : P_full.eventProb (pendNumLeaves P H I j x) ≤
          (1 / 2 : ℝ) * Real.exp (-c_p * Real.exp (ξ_p * H.zClock j)) := by
        have hnl := hnl_bd (H.clock j) htj (ht_nl_le j)
        have h1 : P_full.eventProb (pendNumLeaves P H I j x) ≤
            (1 / 6 : ℝ) * Real.exp (-(c_fail / 4) * (H.clock j) ^ (-(γ_fail * Freedman.alphaPar))) := by
          have hsc : 2 * (C_leaf / 3) * (1 + H.zClock j) * (H.clock j) ^ (-(3 * Freedman.K0Par)) *
                Real.exp (-(c_fail / 2) * (H.clock j) ^ (-(γ_fail * Freedman.alphaPar))) =
              (1 / 6 : ℝ) * (4 * C_leaf * (1 + H.zClock j) * (H.clock j) ^ (-(3 * Freedman.K0Par)) *
                Real.exp (-(c_fail / 2) * (H.clock j) ^ (-(γ_fail * Freedman.alphaPar)))) := by ring
          exact hraw.trans (by rw [hsc]; exact mul_le_mul_of_nonneg_left hnl (by norm_num))
        have h2 : Real.exp (-(c_fail / 4) * (H.clock j) ^ (-(γ_fail * Freedman.alphaPar))) ≤
            Real.exp (-c_p * Real.exp (ξ_p * H.zClock j)) := by
          apply Real.exp_le_exp.mpr
          rw [← exp_mul_zClock P H j (γ_fail * Freedman.alphaPar)]
          have hξ_le : ξ_p ≤ γ_fail * Freedman.alphaPar := min_le_left _ _
          have hcp_le : c_p ≤ c_fail / 4 := (min_le_left _ _).trans (by linarith)
          have hexp_le : Real.exp (ξ_p * H.zClock j) ≤
              Real.exp (γ_fail * Freedman.alphaPar * H.zClock j) :=
            Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hξ_le (zClock_nonneg P H j))
          have hmul := mul_le_mul hcp_le hexp_le (Real.exp_pos _).le (by linarith only [hcf])
          linarith only [hmul]
        linarith only [h1, h2, Real.exp_pos (-c_p * Real.exp (ξ_p * H.zClock j))]
      -- First bound (`≤ (1/3) exp(-AtailPar z_j)`): compare each leaf directly against `exp(-PPar α z_j)`!
      have hpol : P_full.eventProb (pendNumLeaves P H I j x) ≤
          (1 / 3 : ℝ) * Real.exp (-(Freedman.AtailPar * H.zClock j)) := by
        have h1 : P_full.eventProb (pendNumLeaves P H I j x) ≤
            (2 * (C_leaf / 3) * (1 + H.zClock j) * (H.clock j) ^ (-(3 * Freedman.K0Par))) *
              Real.exp (-(Freedman.PPar * Freedman.alphaPar * H.zClock j)) := by
          refine (P_full.eventProb_biUnion_le _ _).trans ?_
          have heach : ∀ p ∈ st_n ×ˢ sites,
              P_full.eventProb (I.sw.ordNumFail p.1 p.2 ∪ I.ht.heatNumFail p.1 p.2) ≤
                2 * Real.exp (-(Freedman.PPar * Freedman.alphaPar * H.zClock j)) := fun p hp => by
            have hps := (Finset.mem_filter.mp (Finset.mem_product.mp hp).1).2
            have hgt := (lookbackStage_spec P H hj1).1 (p.1.val + 1) hps.1 hps.2
            have hnp := hnumP_bd (H.clock (p.1.val + 1)) (H.clock_pos _) (ht_numP_le _)
            have hmul := mul_le_mul_of_nonneg_left hgt.le Freedman.PPar_pos.le
            have hord1 : P_full.eventProb (I.sw.ordNumFail p.1 p.2) ≤
                Real.exp (-(Freedman.PPar * Freedman.alphaPar * H.zClock j)) :=
              (hord_fail p.1 p.2).trans (hnp.trans (Real.exp_le_exp.mpr (by
                rw [mul_assoc]; exact neg_le_neg hmul)))
            have hheat1 : P_full.eventProb (I.ht.heatNumFail p.1 p.2) ≤
                Real.exp (-(Freedman.PPar * Freedman.alphaPar * H.zClock j)) :=
              (hheat_fail p.1 p.2 (le_trans hps.2 hj)).trans (hnp.trans (Real.exp_le_exp.mpr (by
                rw [mul_assoc]; exact neg_le_neg hmul)))
            have hun : P_full.eventProb (I.sw.ordNumFail p.1 p.2 ∪ I.ht.heatNumFail p.1 p.2) ≤
                P_full.eventProb (I.sw.ordNumFail p.1 p.2) + P_full.eventProb (I.ht.heatNumFail p.1 p.2) := by
              unfold Replay.FiniteProductSpace.eventProb
              linarith [Finset.sum_union_inter (s₁ := I.sw.ordNumFail p.1 p.2)
                (s₂ := I.ht.heatNumFail p.1 p.2) (f := P_full.prob),
                Finset.sum_nonneg (s := I.sw.ordNumFail p.1 p.2 ∩ I.ht.heatNumFail p.1 p.2)
                  fun ω _ => P_full.prob_nonneg ω]
            linarith only [hun, hord1, hheat1]
          calc ∑ p ∈ st_n ×ˢ sites, P_full.eventProb (I.sw.ordNumFail p.1 p.2 ∪ I.ht.heatNumFail p.1 p.2)
              ≤ ((st_n ×ˢ sites).card : ℝ) * (2 * Real.exp (-(Freedman.PPar * Freedman.alphaPar * H.zClock j))) :=
                (Finset.sum_le_sum heach).trans (by rw [Finset.sum_const, nsmul_eq_mul])
            _ ≤ _ := by
                have hc := hleaf_pair_card j x
                have hmul := mul_le_mul_of_nonneg_right hc
                  (by positivity : 0 ≤ 2 * Real.exp (-(Freedman.PPar * Freedman.alphaPar * H.zClock j)))
                linarith
        have hlin := hlf1_bd (H.clock j) htj (ht_lf1_le j)
        have h2 : 2 * C_leaf * (1 + H.zClock j) ≤ Real.exp (H.zClock j) := by
          rw [show Real.exp (H.zClock j) = (H.clock j) ^ (-1 : ℝ) by
            simpa using exp_mul_zClock P H j 1]
          exact hlin
        refine h1.trans ?_
        rw [← exp_mul_zClock P H j (3 * Freedman.K0Par)]
        have hre : 2 * (C_leaf / 3) * (1 + H.zClock j) * Real.exp (3 * Freedman.K0Par * H.zClock j) *
            Real.exp (-(Freedman.PPar * Freedman.alphaPar * H.zClock j)) =
            (1 / 3 : ℝ) * ((2 * C_leaf * (1 + H.zClock j)) *
              Real.exp (-(Freedman.PPar * Freedman.alphaPar - 3 * Freedman.K0Par) * H.zClock j)) := by
          rw [mul_assoc (2 * (C_leaf / 3) * (1 + H.zClock j)), ← Real.exp_add]
          have hex : 3 * Freedman.K0Par * H.zClock j + -(Freedman.PPar * Freedman.alphaPar * H.zClock j) =
              -(Freedman.PPar * Freedman.alphaPar - 3 * Freedman.K0Par) * H.zClock j := by ring
          rw [hex]; ring
        rw [hre]
        refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
        calc (2 * C_leaf * (1 + H.zClock j)) *
              Real.exp (-(Freedman.PPar * Freedman.alphaPar - 3 * Freedman.K0Par) * H.zClock j)
            ≤ Real.exp (H.zClock j) *
                Real.exp (-(Freedman.PPar * Freedman.alphaPar - 3 * Freedman.K0Par) * H.zClock j) :=
              mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
          _ = Real.exp (-(Freedman.PPar * Freedman.alphaPar - 3 * Freedman.K0Par - 1) * H.zClock j) := by
              rw [← Real.exp_add]; congr 1; ring
          _ ≤ Real.exp (-(Freedman.AtailPar * H.zClock j)) :=
              Real.exp_le_exp.mpr (by
                have := mul_le_mul_of_nonneg_right (show Freedman.AtailPar ≤ Freedman.PPar * Freedman.alphaPar - 3 * Freedman.K0Par - 1 by linarith only [hP_gap]) (zClock_nonneg P H j)
                linarith only [this])
      exact ⟨hpol, hstr⟩
  exact ⟨hchi_small, h11_small, hr_rad, stagePendingEv_subset_pendWitness P H I hexpl_rad hgreedy_room,
    hflip_leaves_bd, hnum_leaves_bd⟩

/-- **Master Pending-Witness Induction & Flip/Num Split**:
wires `ResetGeom.pending_covering_event_prob_le` + `ResetGeom.pending_witness_prob_induction`
to prove `Pr(pendWitness j x) ≤ exp(-AtailPar * z_j)` AND `Pr(pendNumPart j x) ≤ exp(-c_p e^{ξ_p z_j})`
uniformly for all `j ≤ H.J_clear` and all `x : Torus3D H.L`! -/
theorem pendWitness_prob_and_split_uniform
    {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (Nc : ℕ)
    {C_ord C_heat c_fail γ_fail C_chi C_exp C_guard : ℝ}
    (hCord : 0 ≤ C_ord) (hCheat : 0 ≤ C_heat) (hcf : 0 < c_fail) (hγf : 0 < γ_fail)
    (hCchi : 1 ≤ C_chi) (hCexp : 1 ≤ C_exp) (hCguard : 1 ≤ C_guard) :
    let ξ_p : ℝ := min (γ_fail * Freedman.alphaPar) ((1 / 10 : ℝ) * Freedman.nuPar)
    ∃ (t_pend c_p : ℝ), 0 < t_pend ∧ t_pend ≤ 1 / 2 ∧ 0 < c_p ∧ 0 < ξ_p ∧
      ∀ (P : ScaleParams) (H : HorizonConfig P) (I : StageReplayInputs P H),
        P.q = q → P.Nc = Nc → H.clock 0 ≤ t_pend →
        I.sw.C_ord_cut ≤ C_ord → I.ht.C_heat_cut ≤ C_heat →
        c_fail ≤ I.sw.c_tile_fail → γ_fail ≤ I.sw.γ_tile_fail →
        c_fail ≤ I.ht.c_heat_fail → γ_fail ≤ I.ht.γ_heat_fail →
        I.sw.C_chi ≤ C_chi → I.cm.C_exp ≤ C_exp → I.cm.C_guard ≤ C_guard →
        let P_full := fullProductSpace H.L P.q P.hq0 P.hq_lt1 H.m I.PrivCoord I.PrivVal I.P_priv
        let P_flip := StageState.flipProductSpace H.L P.q P.hq0 P.hq_lt1 H.m
        (∀ j ≤ H.J_clear, ∀ x : Torus3D H.L,
          I.cm.stagePendingEv j x ⊆ pendWitness P H I j x) ∧
        (∀ j ≤ H.J_clear, ∀ x : Torus3D H.L,
          P_full.eventProb (pendWitness P H I j x) ≤ Real.exp (-(Freedman.AtailPar * H.zClock j))) ∧
        (∀ j ≤ H.J_clear, ∀ x : Torus3D H.L,
          ResetGeom.dependsOnlyOn
            ((Finset.univ.filter fun u : Torus3D H.L =>
                ResetGeom.torusL1Dist H.L x u ≤ witnessRadius P H j) ×ˢ
              (Finset.univ : Finset (Fin (H.m - 1))))
            (pendFlipLeavesRaw P H I j x)) ∧
        (∀ j ≤ H.J_clear, ∀ x : Torus3D H.L,
          P_flip.eventProb (pendFlipLeavesRaw P H I j x) ≤
            Real.exp (-(Freedman.AtailPar * H.zClock j))) ∧
        (∀ j ≤ H.J_clear, ∀ x : Torus3D H.L,
          P_full.eventProb (pendNumPart P H I j x) ≤
            Real.exp (-c_p * Real.exp (ξ_p * H.zClock j))) := by
  intro ξ_p
  have hξ_pos : 0 < ξ_p := lt_min (mul_pos hγf Freedman.alphaPar_pos)
    (mul_pos (by norm_num) Freedman.nuPar_pos)
  obtain ⟨t_setup, c_p, htsetup_pos, htsetup_10, hcp_pos, hcp_half, hsetup⟩ :=
    pendWitness_geom_and_leaf_setup hq0 hq1 Nc hCord hCheat hcf hγf hCchi hCexp hCguard
  let C_anc0 : ℝ := 27 * Real.exp (Freedman.AtailPar * |Real.log q|)
  have hA_gap : 4 * Freedman.K0Par < Freedman.AtailPar * Freedman.alphaPar := by
    have h1 := Freedman.Atail_gt_threshold
    have hα := Freedman.alphaPar_pos
    have hmul : 100 * Freedman.K0Par < Freedman.AtailPar * Freedman.alphaPar := by
      rwa [div_lt_iff₀ hα] at h1
    unfold Freedman.K0Par at hmul ⊢; linarith
  obtain ⟨t_anc1, htanc1_pos, _, hanc1_bd⟩ :=
    const_mul_rpow_le_rpow (C := C_anc0)
      (β₁ := 4 * Freedman.K0Par) (β₂ := Freedman.AtailPar * Freedman.alphaPar)
      (by dsimp only [C_anc0]; positivity) hA_gap
  obtain ⟨t_an2, htan2_pos, _, han2_bd⟩ :=
    const_mul_rpow_le_rpow (C := max 4 (2 * (Freedman.AtailPar + 2)))
      (β₁ := 0) (β₂ := (1 / 10 : ℝ) * Freedman.nuPar)
      (by positivity) (mul_pos (by norm_num) Freedman.nuPar_pos)
  let t_pend : ℝ := min t_setup (min t_anc1 t_an2)
  have htpend_pos : 0 < t_pend := lt_min htsetup_pos (lt_min htanc1_pos htan2_pos)
  have htpend_half : t_pend ≤ 1 / 2 := (min_le_left _ _).trans (htsetup_10.trans (by norm_num))
  refine ⟨t_pend, c_p, htpend_pos, htpend_half, hcp_pos, hξ_pos, ?_⟩
  intro P H I hq hNc ht0 hCord_le hCheat_le hc_t hγ_t hc_h hγ_h hCchi_le hCexp_le hCguard_le
    P_full P_flip
  have ht_le : ∀ j, H.clock j ≤ t_pend := fun j => (clock_le_clock0 P H j).trans ht0
  have h10 : ∀ j, H.clock j ≤ 1 / 10 := fun j => (ht_le j).trans ((min_le_left _ _).trans htsetup_10)
  have ht_anc1_le : ∀ j, H.clock j ≤ t_anc1 := fun j =>
    (ht_le j).trans ((min_le_right _ _).trans (min_le_left _ _))
  have ht_an2_le : ∀ j, H.clock j ≤ t_an2 := fun j =>
    (ht_le j).trans ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨hchi_small, h11_small, hr_rad, hsub_pw, hflip_leaves_bd, hnum_leaves_bd⟩ :=
    hsetup P H I hq hNc (ht0.trans (min_le_left _ _)) hCord_le hCheat_le hc_t hγ_t hc_h hγ_h
      hCchi_le hCexp_le hCguard_le
  -- Define `Z j = max_x Pr(pendWitness j x)` and run `ResetGeom.pending_witness_prob_induction`!
  let Z : ℕ → ℝ := fun j =>
    Finset.univ.sup' ⟨(0 : Torus3D H.L), Finset.mem_univ 0⟩
      fun x => P_full.eventProb (pendWitness P H I j x)
  have hZ_nn : ∀ j ≤ H.J_clear, 0 ≤ Z j := fun j _ =>
    (P_full.eventProb_nonneg (pendWitness P H I j 0)).trans
      (Finset.le_sup' (f := fun x => P_full.eventProb (pendWitness P H I j x)) (Finset.mem_univ (0 : Torus3D H.L)))
  have hZ_le_pt : ∀ j x, P_full.eventProb (pendWitness P H I j x) ≤ Z j := fun j x =>
    Finset.le_sup' (fun u => P_full.eventProb (pendWitness P H I j u)) (Finset.mem_univ x)
  let C_anc : ℕ → ℝ := fun j => 27 * Real.exp (3 * Freedman.K0Par * H.zClock j)
  have hC_anc_nn : ∀ j ≤ H.J_clear, 0 ≤ C_anc j := fun j _ => by dsimp only [C_anc]; positivity
  -- Bound `eligibleAncLists` cardinality: `≤ (C_anc j)^{ancBranchCount j}`
  have hanc_list_card : ∀ (j : ℕ) (x : Torus3D H.L),
      ((eligibleAncLists P H j x).card : ℝ) ≤ (C_anc j) ^ ancBranchCount P H j := fun j x => by
    let ball := Finset.univ.filter fun u : Torus3D H.L =>
      ResetGeom.torusL1Dist H.L x u ≤ witnessRadius P H j / 2
    have h1 : (eligibleAncLists P H j x).card ≤ ball.card ^ ancBranchCount P H j := by
      calc (eligibleAncLists P H j x).card
          ≤ (ball.powersetCard (ancBranchCount P H j)).card :=
            Finset.card_le_card (Finset.filter_subset _ _)
        _ = ball.card.choose (ancBranchCount P H j) := Finset.card_powersetCard _ _
        _ ≤ ball.card ^ ancBranchCount P H j := Nat.choose_le_pow _ _
    have hball : (ball.card : ℝ) ≤ C_anc j := by
      have hb1 : (ball.card : ℝ) ≤ (2 * ((witnessRadius P H j / 2 : ℕ) : ℝ) + 1) ^ 3 := by
        exact_mod_cast ResetGeom.card_torus_l1_ball_le x (witnessRadius P H j / 2)
      have hW : (witnessRadius P H j : ℝ) ≤ 2 * Real.exp (Freedman.K0Par * H.zClock j) := by
        unfold witnessRadius
        have h1e : 1 ≤ Real.exp (Freedman.K0Par * H.zClock j) :=
          Real.one_le_exp (mul_nonneg Freedman.K0Par_pos.le (zClock_nonneg P H j))
        linarith [Nat.ceil_lt_add_one (Real.exp_pos (Freedman.K0Par * H.zClock j)).le]
      have h2div : 2 * ((witnessRadius P H j / 2 : ℕ) : ℝ) ≤ (witnessRadius P H j : ℝ) := by
        exact_mod_cast Nat.mul_div_le (witnessRadius P H j) 2
      have h1e : 1 ≤ Real.exp (Freedman.K0Par * H.zClock j) :=
        Real.one_le_exp (mul_nonneg Freedman.K0Par_pos.le (zClock_nonneg P H j))
      have h3 : 2 * ((witnessRadius P H j / 2 : ℕ) : ℝ) + 1 ≤
          3 * Real.exp (Freedman.K0Par * H.zClock j) := by linarith
      calc (ball.card : ℝ) ≤ (3 * Real.exp (Freedman.K0Par * H.zClock j)) ^ 3 :=
            hb1.trans (pow_le_pow_left₀ (by positivity) h3 3)
        _ = C_anc j := by
            dsimp only [C_anc]; rw [mul_pow, ← Real.exp_nat_mul]; norm_num; ring_nf
    exact (Nat.cast_le.mpr h1).trans (by
      rw [Nat.cast_pow]; exact pow_le_pow_left₀ (Nat.cast_nonneg _) hball _)
  -- Disjoint supports of `pendWitness r u` for `u ∈ T ∈ eligibleAncLists j x`
  have hsupp_all := pendWitness_dependsOnlyOn P H I hchi_small h11_small hr_rad
  have hanc_part_bd : ∀ j ≤ H.J_clear, ∀ x : Torus3D H.L,
      P_full.eventProb (pendAncPart P H I j x) ≤
        if 0 < ancBranchCount P H j then
          (C_anc j * Z (lookbackStage P H j)) ^ ancBranchCount P H j
        else 0 := fun j hj x => by
    by_cases hj0 : j = 0
    · subst hj0
      have : pendAncPart P H I 0 x = ∅ := by simp [pendAncPart]
      rw [this]; simp only [Replay.FiniteProductSpace.eventProb, Finset.sum_empty]
      split_ifs
      · exact pow_nonneg (mul_nonneg (hC_anc_nn 0 hj) (hZ_nn _ (Nat.zero_le _))) _
      · exact le_rfl
    · by_cases hb : 0 < ancBranchCount P H j
      · rw [ite_eq_left hb]
        have hr1 : 1 ≤ lookbackStage P H j := by
          unfold ancBranchCount at hb; split_ifs at hb with h; exact h; omega
        have heq : pendAncPart P H I j x =
            (eligibleAncLists P H j x).biUnion fun T =>
              Finset.univ.filter fun ω => ∀ u ∈ T, ω ∈ pendWitness P H I (lookbackStage P H j) u := by
          unfold pendAncPart; rw [ite_eq_right hj0, ite_eq_left hr1]
        rw [heq]
        have hcov := ResetGeom.pending_covering_event_prob_le P_full
          ((eligibleAncLists P H j x).biUnion fun T =>
            Finset.univ.filter fun ω => ∀ u ∈ T, ω ∈ pendWitness P H I (lookbackStage P H j) u)
          (∅ : Finset Unit) (fun _ => ∅)
          (eligibleAncLists P H j x)
          (fun u => fullSpatialSupport (m := H.m) I.privSite
            (Finset.univ.filter fun w => ResetGeom.torusL1Dist H.L u w ≤
              witnessRadius P H (lookbackStage P H j)))
          (fun u => pendWitness P H I (lookbackStage P H j) u)
          (ancBranchCount P H j) (p_leaf := 0) (Z_r := Z (lookbackStage P H j))
          (fun _ ha => (Finset.notMem_empty _ ha).elim)
          (fun u => hZ_le_pt (lookbackStage P H j) u)
          (fun u => hsupp_all (lookbackStage P H j) u)
          (fun T hT => by
            refine ⟨(Finset.mem_powersetCard.mp (Finset.mem_filter.mp hT).1).2, fun u hu v hv hne => ?_⟩
            have hsep := (Finset.mem_filter.mp hT).2 u hu v hv hne
            refine disjoint_fullSpatialSupport I.privSite (Finset.disjoint_left.mpr fun w hw1 hw2 => ?_)
            have h1 := (Finset.mem_filter.mp hw1).2
            have h2 := (Finset.mem_filter.mp hw2).2
            rw [ResetGeom.torusL1Dist_comm H.L v w] at h2
            have htri := ResetGeom.torusL1Dist_triangle H.L u w v
            omega)
          (fun ω hω => Finset.mem_union_right _
            (by simpa only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and] using hω))
        simp only [Finset.card_empty, Nat.cast_zero, mul_zero, zero_add] at hcov
        refine hcov.trans ?_
        rw [mul_pow]
        exact mul_le_mul_of_nonneg_right (hanc_list_card j x)
          (pow_nonneg (hZ_nn _ (le_trans (lookbackStage_lt P H (Nat.pos_of_ne_zero hj0)).le ‹j ≤ H.J_clear›)) _)
      · rw [ite_eq_right hb]
        have hr0 : ¬ 1 ≤ lookbackStage P H j := fun hr1 => by
          have htj := H.clock_pos j
          have h1 : 1 ≤ Real.exp ((2 / 10 : ℝ) * Freedman.nuPar * H.zClock j) :=
            Real.one_le_exp (by have := zClock_nonneg P H j; unfold Freedman.nuPar; positivity)
          have hpos : 0 < ancBranchCount P H j := by
            unfold ancBranchCount; rw [ite_eq_left hr1]; exact Nat.floor_pos.mpr h1
          exact hb hpos
        have hemp : pendAncPart P H I j x = ∅ := by
          unfold pendAncPart; rw [ite_eq_right hj0, ite_eq_right hr0]
        rw [hemp]; simp [Replay.FiniteProductSpace.eventProb]
  -- Prove the contraction bound `(C_anc j * exp(-A z_r))^{b_j} ≤ min ((1/2) exp(-A z_j)) ((1/2) exp(-c_p e^{ξ_p z_j}))`!
  have hanc_contr : ∀ j ≤ H.J_clear, 0 < ancBranchCount P H j →
      (C_anc j * Real.exp (-(Freedman.AtailPar * H.zClock (lookbackStage P H j)))) ^ ancBranchCount P H j ≤
        (1 / 2 : ℝ) * Real.exp (-(Freedman.AtailPar * H.zClock j)) ∧
      (C_anc j * Real.exp (-(Freedman.AtailPar * H.zClock (lookbackStage P H j)))) ^ ancBranchCount P H j ≤
        (1 / 2 : ℝ) * Real.exp (-c_p * Real.exp (ξ_p * H.zClock j)) := fun j _ hb => by
    have hr1 : 1 ≤ lookbackStage P H j := by
      unfold ancBranchCount at hb; split_ifs at hb with h; exact h; omega
    have hj1 : 1 ≤ j := by
      by_contra h0; have : j = 0 := by omega
      subst this; unfold lookbackStage at hr1; simp at hr1
    have htj := H.clock_pos j
    have hzj := zClock_nonneg P H j
    have hzr := (lookbackStage_spec P H hj1).2 hr1
    -- Base factor `C_anc j * exp(-A z_r) ≤ exp(-K₀ z_j)`!
    have hbase : C_anc j * Real.exp (-(Freedman.AtailPar * H.zClock (lookbackStage P H j))) ≤
        Real.exp (-(Freedman.K0Par * H.zClock j)) := by
      have h1 : Real.exp (-(Freedman.AtailPar * H.zClock (lookbackStage P H j))) ≤
          Real.exp (Freedman.AtailPar * |Real.log q|) *
            Real.exp (-(Freedman.AtailPar * Freedman.alphaPar * H.zClock j)) := by
        rw [← Real.exp_add, ← hq]
        have hmul := mul_le_mul_of_nonneg_left hzr.2 Freedman.AtailPar_pos.le
        exact Real.exp_le_exp.mpr (by linarith only [hmul])
      have h2 := hanc1_bd (H.clock j) htj (ht_anc1_le j)
      have h2e : C_anc0 * Real.exp (-(Freedman.AtailPar * Freedman.alphaPar * H.zClock j)) ≤
          Real.exp (-(4 * Freedman.K0Par * H.zClock j)) := by
        rwa [exp_neg_mul_zClock P H j, exp_neg_mul_zClock P H j]
      calc C_anc j * Real.exp (-(Freedman.AtailPar * H.zClock (lookbackStage P H j)))
          ≤ Real.exp (3 * Freedman.K0Par * H.zClock j) *
              (C_anc0 * Real.exp (-(Freedman.AtailPar * Freedman.alphaPar * H.zClock j))) := by
            dsimp only [C_anc, C_anc0]
            have hmul := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 27 * Real.exp (3 * Freedman.K0Par * H.zClock j))
            linarith
        _ ≤ Real.exp (3 * Freedman.K0Par * H.zClock j) *
              Real.exp (-(4 * Freedman.K0Par * H.zClock j)) :=
            mul_le_mul_of_nonneg_left h2e (Real.exp_pos _).le
        _ = Real.exp (-(Freedman.K0Par * H.zClock j)) := by
            rw [← Real.exp_add]; congr 1; ring
    have hpow : (C_anc j * Real.exp (-(Freedman.AtailPar * H.zClock (lookbackStage P H j)))) ^
          ancBranchCount P H j ≤
        Real.exp (-(Freedman.K0Par * H.zClock j * (ancBranchCount P H j : ℝ))) := by
      calc _ ≤ (Real.exp (-(Freedman.K0Par * H.zClock j))) ^ ancBranchCount P H j :=
            pow_le_pow_left₀ (by dsimp only [C_anc]; positivity) hbase _
        _ = Real.exp (-(Freedman.K0Par * H.zClock j * (ancBranchCount P H j : ℝ))) := by
            rw [← Real.exp_nat_mul]; congr 1; ring
    -- Lower bound `b_j ≥ (1/2) e^{0.2 ν z_j} ≥ (max 2 (AtailPar + 2)) * e^{0.1 ν z_j}`!
    have he10_ge : max 4 (2 * (Freedman.AtailPar + 2)) ≤
        Real.exp ((1 / 10 : ℝ) * Freedman.nuPar * H.zClock j) := by
      have h1 := han2_bd (H.clock j) htj (ht_an2_le j)
      rw [Real.rpow_zero] at h1
      have h2 := mul_le_mul_of_nonneg_right h1
        (Real.rpow_nonneg htj.le (-((1 / 10 : ℝ) * Freedman.nuPar)))
      rw [mul_assoc, ← Real.rpow_add htj, add_neg_cancel, Real.rpow_zero, mul_one, one_mul,
        ← exp_mul_zClock P H j] at h2
      exact h2
    have hb_ge : 2 * Real.exp ((1 / 10 : ℝ) * Freedman.nuPar * H.zClock j) ≤
        (ancBranchCount P H j : ℝ) ∧
        (Freedman.AtailPar + 2) * Real.exp ((1 / 10 : ℝ) * Freedman.nuPar * H.zClock j) ≤
        (ancBranchCount P H j : ℝ) := by
      have hfl := Nat.lt_floor_add_one (Real.exp ((2 / 10 : ℝ) * Freedman.nuPar * H.zClock j))
      have hb_eq : (ancBranchCount P H j : ℝ) =
          (Nat.floor (Real.exp ((2 / 10 : ℝ) * Freedman.nuPar * H.zClock j)) : ℝ) := by
        unfold ancBranchCount; rw [ite_eq_left hr1]
      have hsq : Real.exp ((2 / 10 : ℝ) * Freedman.nuPar * H.zClock j) =
          Real.exp ((1 / 10 : ℝ) * Freedman.nuPar * H.zClock j) *
            Real.exp ((1 / 10 : ℝ) * Freedman.nuPar * H.zClock j) := by
        rw [← Real.exp_add]; congr 1; ring
      have h4 : (4 : ℝ) ≤ Real.exp ((1 / 10 : ℝ) * Freedman.nuPar * H.zClock j) :=
        (le_max_left _ _).trans he10_ge
      have hA2 : 2 * (Freedman.AtailPar + 2) ≤ Real.exp ((1 / 10 : ℝ) * Freedman.nuPar * H.zClock j) :=
        (le_max_right _ _).trans he10_ge
      have hhalf : (1 / 2 : ℝ) * Real.exp ((2 / 10 : ℝ) * Freedman.nuPar * H.zClock j) ≤
          (ancBranchCount P H j : ℝ) := by
        rw [hb_eq, hsq]; rw [hsq] at hfl; nlinarith only [hfl, h4]
      rw [hsq] at hhalf
      exact ⟨by nlinarith only [hhalf, h4], by nlinarith only [hhalf, hA2, h4, Freedman.AtailPar_pos]⟩
    have hz_ge1 : 1 ≤ H.zClock j := by
      unfold HorizonConfig.zClock Replay.logClock
      have h10j := h10 j
      have hdiv : (10 : ℝ) ≤ 1 / H.clock j := by
        rw [le_div_iff₀ htj]; linarith
      have he1 : Real.exp 1 ≤ 10 := by
        have h1 : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by
          linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]
        have h2 : (1 / 4 : ℝ) ≤ Real.exp (-1 : ℝ) := by
          have hsq := pow_le_pow_left₀ (by norm_num) h1 2
          rw [← Real.exp_nat_mul] at hsq; norm_num at hsq; exact hsq
        have h3 := inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 4) h2
        rw [← Real.exp_neg, neg_neg] at h3; linarith
      calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
        _ ≤ Real.log (1 / H.clock j) := Real.log_le_log (Real.exp_pos 1) (he1.trans hdiv)
    have hlog2 : Real.log 2 ≤ 1 := by
      have : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      calc Real.log 2 ≤ Real.log (Real.exp 1) := Real.log_le_log two_pos this
        _ = 1 := Real.log_exp 1
    have hhalf_eq : ∀ y : ℝ, (1 / 2 : ℝ) * Real.exp y = Real.exp (y - Real.log 2) := fun y => by
      rw [Real.exp_sub, Real.exp_log two_pos]; ring
    refine ⟨hpow.trans ?_, hpow.trans ?_⟩
    · rw [hhalf_eq]
      apply Real.exp_le_exp.mpr
      have hK12 : (1 : ℝ) ≤ Freedman.K0Par := by unfold Freedman.K0Par; norm_num
      have he1 : (1 : ℝ) ≤ Real.exp ((1 / 10 : ℝ) * Freedman.nuPar * H.zClock j) :=
        (by norm_num : (1 : ℝ) ≤ 4).trans ((le_max_left _ _).trans he10_ge)
      have hb1 : Freedman.AtailPar + 2 ≤ (ancBranchCount P H j : ℝ) := by
        have := mul_le_mul_of_nonneg_left he1 (show 0 ≤ Freedman.AtailPar + 2 by linarith only [Freedman.AtailPar_pos])
        linarith only [this, hb_ge.2]
      have hKz : Freedman.K0Par * H.zClock j * (ancBranchCount P H j : ℝ) ≥
          (Freedman.AtailPar + 2) * H.zClock j := by
        have h1 := mul_le_mul_of_nonneg_right hK12 hzj
        have h2 := mul_le_mul_of_nonneg_left hb1 hzj
        have h3 := mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg (α := ℝ) (ancBranchCount P H j))
        linarith only [h2, h3]
      linarith only [hKz, hz_ge1, hlog2]
    · rw [hhalf_eq]
      apply Real.exp_le_exp.mpr
      have hK12 : (12 : ℝ) ≤ Freedman.K0Par := by unfold Freedman.K0Par; norm_num
      have hcp1 : c_p ≤ 1 / 2 := hcp_half
      have hξ_le : ξ_p ≤ (1 / 10 : ℝ) * Freedman.nuPar := min_le_right _ _
      have hexp_le : Real.exp (ξ_p * H.zClock j) ≤
          Real.exp ((1 / 10 : ℝ) * Freedman.nuPar * H.zClock j) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hξ_le hzj)
      have he4 : (4 : ℝ) ≤ Real.exp ((1 / 10 : ℝ) * Freedman.nuPar * H.zClock j) :=
        (le_max_left _ _).trans he10_ge
      have hKz : 12 * (ancBranchCount P H j : ℝ) ≤
          Freedman.K0Par * H.zClock j * (ancBranchCount P H j : ℝ) := by
        have h1 : (12 : ℝ) ≤ Freedman.K0Par * H.zClock j := by nlinarith only [hK12, hz_ge1]
        exact mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg _)
      have hcp_mul : c_p * Real.exp (ξ_p * H.zClock j) ≤ (1 / 2 : ℝ) * Real.exp ((1 / 10 : ℝ) * Freedman.nuPar * H.zClock j) :=
        mul_le_mul hcp1 hexp_le (Real.exp_pos _).le (by norm_num)
      linarith only [hKz, hb_ge.1, hcp_mul, he4, hlog2]
  -- Invoke `ResetGeom.pending_witness_prob_induction`!
  have hZ_bound : ∀ j ≤ H.J_clear, Z j ≤ Real.exp (-(Freedman.AtailPar * H.zClock j)) :=
    ResetGeom.pending_witness_prob_induction H.J_clear Z H.zClock (lookbackStage P H)
      (ancBranchCount P H) (fun j => (1 / 2 : ℝ) * Real.exp (-(Freedman.AtailPar * H.zClock j)))
      C_anc hZ_nn hC_anc_nn
      (fun j _ hb => by
        have hr1 : 1 ≤ lookbackStage P H j := by
          unfold ancBranchCount at hb; split_ifs at hb with h; exact h; omega
        have hj1 : 1 ≤ j := by
          by_contra h0; have : j = 0 := by omega
          subst this; unfold lookbackStage at hr1; simp at hr1
        exact lookbackStage_lt P H hj1)
      (fun j hj => by
        refine Finset.sup'_le _ _ fun x _ => ?_
        by_cases hj0 : j = 0
        · subst hj0
          have hemp : pendWitness P H I 0 x = ∅ := by rw [pendWitness]; simp
          rw [hemp]; simp only [Replay.FiniteProductSpace.eventProb, Finset.sum_empty]
          have hnn1 : 0 ≤ (1 / 2 : ℝ) * Real.exp (-(Freedman.AtailPar * H.zClock 0)) := by positivity
          split_ifs
          · exact add_nonneg hnn1 (pow_nonneg (mul_nonneg (hC_anc_nn 0 hj) (hZ_nn _ (Nat.zero_le _))) _)
          · linarith only [hnn1]
        · have hj1 : 1 ≤ j := Nat.pos_of_ne_zero hj0
          have hsplit := pendWitness_eq_flip_union_num P H I hj1 x
          have hun : P_full.eventProb (pendWitness P H I j x) ≤
              P_full.eventProb (liftFlipEvent (PrivVal := I.PrivVal) (pendFlipLeavesRaw P H I j x)) +
              P_full.eventProb (pendNumLeaves P H I j x) +
              P_full.eventProb (pendAncPart P H I j x) := by
            have hu : ∀ E₁ E₂ : Finset (FullOmega H.L H.m I.PrivCoord I.PrivVal),
                P_full.eventProb (E₁ ∪ E₂) ≤ P_full.eventProb E₁ + P_full.eventProb E₂ := fun E₁ E₂ => by
              unfold Replay.FiniteProductSpace.eventProb
              linarith [Finset.sum_union_inter (s₁ := E₁) (s₂ := E₂) (f := P_full.prob),
                Finset.sum_nonneg (s := E₁ ∩ E₂) fun ω _ => P_full.prob_nonneg ω]
            rw [hsplit, pendNumPart, ite_eq_right hj0]
            have hu1 := hu (liftFlipEvent (PrivVal := I.PrivVal) (pendFlipLeavesRaw P H I j x))
              (pendNumLeaves P H I j x ∪ pendAncPart P H I j x)
            have hu2 := hu (pendNumLeaves P H I j x) (pendAncPart P H I j x)
            linarith only [hu1, hu2]
          have hfl := fullProductSpace_liftFlip_eventProb H.L P.q P.hq0 P.hq_lt1 H.m I.P_priv
            (pendFlipLeavesRaw P H I j x)
          have h1 : P_flip.eventProb (pendFlipLeavesRaw P H I j x) ≤
              (1 / 6 : ℝ) * Real.exp (-(Freedman.AtailPar * H.zClock j)) := hflip_leaves_bd j hj x
          have h2 : P_full.eventProb (pendNumLeaves P H I j x) ≤
              (1 / 3 : ℝ) * Real.exp (-(Freedman.AtailPar * H.zClock j)) := (hnum_leaves_bd j hj x).1
          have h3 := hanc_part_bd j hj x
          linarith only [hun, hfl, h1, h2, h3])
      (fun _ _ => le_rfl)
      (fun j hj hb => (hanc_contr j hj hb).1)
  -- Assemble all 5 conclusions!
  refine ⟨hsub_pw,
    fun j hj x => (hZ_le_pt j x).trans (hZ_bound j hj),
    fun j _ x => pendFlipLeavesRaw_dependsOnlyOn P H I (hchi_small j) x,
    fun j hj x => (hflip_leaves_bd j hj x).trans (by linarith [Real.exp_pos (-(Freedman.AtailPar * H.zClock j))]),
    fun j hj x => ?_⟩
  by_cases hj0 : j = 0
  · subst hj0; simp [pendNumPart, Replay.FiniteProductSpace.eventProb]; exact (Real.exp_pos _).le
  · have hj1 : 1 ≤ j := Nat.pos_of_ne_zero hj0
    have hun : P_full.eventProb (pendNumPart P H I j x) ≤
        P_full.eventProb (pendNumLeaves P H I j x) + P_full.eventProb (pendAncPart P H I j x) := by
      unfold pendNumPart; rw [ite_eq_right hj0]
      unfold Replay.FiniteProductSpace.eventProb
      linarith [Finset.sum_union_inter (s₁ := pendNumLeaves P H I j x)
        (s₂ := pendAncPart P H I j x) (f := P_full.prob),
        Finset.sum_nonneg (s := pendNumLeaves P H I j x ∩ pendAncPart P H I j x)
          fun ω _ => P_full.prob_nonneg ω]
    have h1 : P_full.eventProb (pendNumLeaves P H I j x) ≤
        (1 / 2 : ℝ) * Real.exp (-c_p * Real.exp (ξ_p * H.zClock j)) := (hnum_leaves_bd j hj x).2
    have h2 : P_full.eventProb (pendAncPart P H I j x) ≤
        (1 / 2 : ℝ) * Real.exp (-c_p * Real.exp (ξ_p * H.zClock j)) := by
      have ha := hanc_part_bd j hj x
      split_ifs at ha with hb
      · have hr_le : lookbackStage P H j ≤ H.J_clear :=
          le_trans (lookbackStage_lt P H hj1).le hj
        have hpow_le : (C_anc j * Z (lookbackStage P H j)) ^ ancBranchCount P H j ≤
            (C_anc j * Real.exp (-(Freedman.AtailPar * H.zClock (lookbackStage P H j)))) ^
              ancBranchCount P H j :=
          pow_le_pow_left₀ (mul_nonneg (hC_anc_nn j hj) (hZ_nn _ hr_le))
            (mul_le_mul_of_nonneg_left (hZ_bound _ hr_le) (hC_anc_nn j hj)) _
        exact ha.trans (hpow_le.trans (hanc_contr j hj hb).2)
      · exact ha.trans (by positivity)
    linarith only [hun, h1, h2]

/-! ### 3C. Clearing Mark `D_j(x)` Flip/Num Split -/

/-- Flip-only part of the clearing-installation covering mark `D_j(x)` at stage `j ≥ 1`, site `x`. -/
def clearMarkFlipRaw (P : ScaleParams) (H : HorizonConfig P) (I : StageReplayInputs P H)
    (j : ℕ) (x : Torus3D H.L) : Finset ((Torus3D H.L × Fin (H.m - 1)) → Bool) :=
  let sites := Finset.univ.filter fun y : Torus3D H.L =>
    (ResetGeom.torusL1Dist H.L x y : ℝ) ≤ I.cm.C_clr_rad * (H.clock j) ^ (-4 : ℝ)
  sites.biUnion fun y =>
    pendFlipLeavesRaw P H I (j - 1) y ∪
      if (H.clock j) ^ Freedman.aPar < H.lam then
        spatialCountAlarmFlipEvent H.L H.m j
          (Nat.ceil (I.sw.C_chi * (H.clock j) ^ (-Freedman.chiPar))) y
      else ∅

/-- Numerical (stretched-exponential) part of the clearing-installation covering mark `D_j(x)`. -/
def clearMarkNum (P : ScaleParams) (H : HorizonConfig P) (I : StageReplayInputs P H)
    (j : ℕ) (x : Torus3D H.L) : Finset (FullOmega H.L H.m I.PrivCoord I.PrivVal) :=
  let sites := Finset.univ.filter fun y : Torus3D H.L =>
    (ResetGeom.torusL1Dist H.L x y : ℝ) ≤ I.cm.C_clr_rad * (H.clock j) ^ (-4 : ℝ)
  sites.biUnion fun y =>
    pendNumPart P H I (j - 1) y ∪
      (Finset.univ.filter fun s : Fin H.m => s.val + 1 = j).biUnion fun s =>
        I.sw.ordNumFail s y ∪ I.ht.heatNumFail s y

/-- Flip-coordinate support of `clearMarkFlipRaw P H I j x` lies inside `B₁(x, 2 * witnessRadius P H j)`. -/
lemma clearMarkFlipRaw_dependsOnlyOn (P : ScaleParams) (H : HorizonConfig P)
    (I : StageReplayInputs P H) {j : ℕ}
    (hchi_small : I.sw.C_chi * (H.clock j) ^ (-Freedman.chiPar) + 1 ≤
      (H.clock j) ^ (-Freedman.K0Par) / 2)
    (hchi_prev : I.sw.C_chi * (H.clock (j - 1)) ^ (-Freedman.chiPar) + 1 ≤
      (H.clock (j - 1)) ^ (-Freedman.K0Par) / 2)
    (hclr_le_W : I.cm.C_clr_rad * (H.clock j) ^ (-4 : ℝ) ≤ (witnessRadius P H j : ℝ))
    (x : Torus3D H.L) :
    ResetGeom.dependsOnlyOn
      ((Finset.univ.filter fun u : Torus3D H.L =>
          ResetGeom.torusL1Dist H.L x u ≤ 2 * witnessRadius P H j) ×ˢ
        (Finset.univ : Finset (Fin (H.m - 1))))
      (clearMarkFlipRaw P H I j x) := by
  intro f₁ f₂ hagree
  simp only [clearMarkFlipRaw, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_union]
  refine exists_congr fun y => and_congr_right fun hy => ?_
  have hy_W : ResetGeom.torusL1Dist H.L x y ≤ witnessRadius P H j := by
    exact_mod_cast hy.trans hclr_le_W
  have hsub_W : ∀ (u : Torus3D H.L), ResetGeom.torusL1Dist H.L y u ≤ witnessRadius P H j →
      ResetGeom.torusL1Dist H.L x u ≤ 2 * witnessRadius P H j := fun u hu => by
    have htri := ResetGeom.torusL1Dist_triangle H.L x y u; omega
  have h1 : f₁ ∈ pendFlipLeavesRaw P H I (j - 1) y ↔ f₂ ∈ pendFlipLeavesRaw P H I (j - 1) y := by
    refine pendFlipLeavesRaw_dependsOnlyOn P H I hchi_prev y f₁ f₂ fun idx hidx => ?_
    have hu := (Finset.mem_filter.mp (Finset.mem_product.mp hidx).1).2
    have hmono := witnessRadius_mono P H (Nat.sub_le j 1)
    exact hagree idx (Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      hsub_W idx.1 (hu.trans hmono)⟩, Finset.mem_univ _⟩)
  have h2 : (f₁ ∈ if (H.clock j) ^ Freedman.aPar < H.lam then
        spatialCountAlarmFlipEvent H.L H.m j
          (Nat.ceil (I.sw.C_chi * (H.clock j) ^ (-Freedman.chiPar))) y else ∅) ↔
      (f₂ ∈ if (H.clock j) ^ Freedman.aPar < H.lam then
        spatialCountAlarmFlipEvent H.L H.m j
          (Nat.ceil (I.sw.C_chi * (H.clock j) ^ (-Freedman.chiPar))) y else ∅) := by
    split_ifs with hlate
    · refine spatialCountAlarmFlipEvent_dependsOnlyOn H.L H.m j _ y f₁ f₂ fun idx hidx => ?_
      have hu := (Finset.mem_filter.mp (Finset.mem_product.mp hidx).1).2
      have hR_le : Nat.ceil (I.sw.C_chi * (H.clock j) ^ (-Freedman.chiPar)) ≤ witnessRadius P H j := by
        have h1R : (Nat.ceil (I.sw.C_chi * (H.clock j) ^ (-Freedman.chiPar)) : ℝ) ≤
            (H.clock j) ^ (-Freedman.K0Par) / 2 := by
          have := Nat.ceil_lt_add_one (show 0 ≤ I.sw.C_chi * (H.clock j) ^ (-Freedman.chiPar) by
            have := I.sw.hCchi_ge1; have := H.clock_pos j; positivity)
          linarith
        have hW : (H.clock j) ^ (-Freedman.K0Par) ≤ (witnessRadius P H j : ℝ) := by
          unfold witnessRadius; rw [← exp_mul_zClock P H j Freedman.K0Par]; exact Nat.le_ceil _
        have hle : (Nat.ceil (I.sw.C_chi * (H.clock j) ^ (-Freedman.chiPar)) : ℝ) ≤ (witnessRadius P H j : ℝ) := by
          linarith [h1R, hW, Real.rpow_nonneg (H.clock_pos j).le (-Freedman.K0Par)]
        exact_mod_cast hle
      exact hagree idx (Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        hsub_W idx.1 (hu.trans hR_le)⟩, Finset.mem_univ _⟩)
    · simp
  exact or_congr h1 h2

end PendingAncestryAndClearingMarks

/-!
================================================================================
## Section 4: Post-Cutoff Global Discard
================================================================================
-/

section GlobalDiscard

/-- Global post-cutoff discard event: EITHER some site remains pending
after the last clearing stage `H.J_clear`, OR some post-cutoff stage `s ≥ H.J_clear` aborts! -/
def globalDiscardEvent (P : ScaleParams) (H : HorizonConfig P) (I : StageReplayInputs P H) :
    Finset (FullOmega H.L H.m I.PrivCoord I.PrivVal) :=
  (Finset.univ.biUnion fun x : Torus3D H.L => I.cm.stagePendingEv H.J_clear x) ∪
    (((Finset.univ.filter fun s : Fin H.m => H.J_clear ≤ s.val) ×ˢ
      (Finset.univ : Finset (Torus3D H.L))).biUnion fun p => I.cm.postCutoffAbort p.1 p.2)

/-- **Global Discard Probability Bound**:
wires `ResetGeom.feasible_ancestor_simultaneous_failure_bound`, `stageReplayDAG_cubic_log_treeBound`,
`Replay.stretched_exp_absorption`, `spatialCountAlarm_prob_le_exp_neg_P`, and
`ResetGeom.global_discard_prob_le` to prove `Pr(globalDiscardEvent) ≤ C_disc * t_m^{AtailPar/2 - 61}`! -/
theorem globalDiscardEvent_prob_le
    {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (Nc : ℕ)
    {C_ord C_heat c_fail γ_fail C_chi : ℝ}
    (hCord : 0 ≤ C_ord) (hCheat : 0 ≤ C_heat) (hcf : 0 < c_fail) (hγf : 0 < γ_fail)
    (hCchi : 1 ≤ C_chi) :
    ∃ (t_disc C_disc : ℝ), 0 < t_disc ∧ t_disc ≤ 1 / 2 ∧ 0 ≤ C_disc ∧
      ∀ (P : ScaleParams) (H : HorizonConfig P) (I : StageReplayInputs P H),
        P.q = q → P.Nc = Nc → H.clock 0 ≤ t_disc →
        (H.L : ℝ) ≤ 4 * (H.clock H.m) ^ (-20 : ℝ) →
        I.sw.C_ord_cut ≤ C_ord → I.ht.C_heat_cut ≤ C_heat →
        c_fail ≤ I.sw.c_tile_fail → γ_fail ≤ I.sw.γ_tile_fail →
        I.sw.C_chi ≤ C_chi →
        (∀ x : Torus3D H.L,
          (fullProductSpace H.L P.q P.hq0 P.hq_lt1 H.m I.PrivCoord I.PrivVal I.P_priv).eventProb
            (I.cm.stagePendingEv H.J_clear x) ≤ Real.exp (-(Freedman.AtailPar * H.zClock H.J_clear))) →
        (fullProductSpace H.L P.q P.hq0 P.hq_lt1 H.m I.PrivCoord I.PrivVal I.P_priv).eventProb
            (globalDiscardEvent P H I) ≤
          C_disc * (H.clock H.m) ^ (Freedman.AtailPar / 2 - 61) := by
  have habs_pos : 0 < |Real.log q| := abs_pos.mpr (Real.log_neg hq0 hq1).ne
  obtain ⟨t_sp, htsp_pos, _, hsp_thm⟩ := spatialCountAlarm_prob_le_exp_neg_P hq0 hq1 hCchi
  let C_cubic : ℝ := (1 + 1 / |Real.log q|) * ((C_heat + 37) + ((Nc : ℝ) + 2) * (C_ord + 37))
  have hCcub_nn : 0 ≤ C_cubic := by dsimp only [C_cubic]; positivity
  let t_dag : ℝ := Real.exp (-(C_cubic / ((c_fail / 2) * (min 1 (γ_fail / 4)) ^ 4)))
  obtain ⟨t_numP, htnumP_pos, _, hnumP_bd⟩ :=
    exp_neg_rpow_le_exp_neg_mul_log (c_e := c_fail / 2) (γ := γ_fail) (P_exp := Freedman.PPar + 1)
      (by linarith) hγf (by linarith [Freedman.PPar_pos])
  -- `(1 + z_m) * t_m^{(PPar - 1)/2 - 60} ≤ t_m^{AtailPar / 2 - 61}` (huge room since `PPar ≫ AtailPar`!)
  have hPA : Freedman.AtailPar + 2 < Freedman.PPar := by
    have h1 := Freedman.P_gt_threshold
    have hα : Freedman.alphaPar < 1 := by unfold Freedman.alphaPar Freedman.nuPar Freedman.K0Par; norm_num
    have hA := Freedman.AtailPar_pos
    have hK : (12 : ℝ) = Freedman.K0Par := rfl
    have hmul : 4 * Freedman.AtailPar + 10 * Freedman.K0Par < Freedman.PPar * Freedman.alphaPar :=
      (div_lt_iff₀ Freedman.alphaPar_pos).mp h1
    nlinarith [Freedman.PPar_pos]
  obtain ⟨t_log, htlog_pos, _, hlog_bd⟩ :=
    linear_log_le_rpow_neg (C := 1 + 1 / |Real.log q|) (α := 1) (by positivity) zero_lt_one
  let t_disc : ℝ := min (1 / 4) (min t_sp (min t_dag (min t_numP t_log)))
  have htd_pos : 0 < t_disc :=
    lt_min (by norm_num) (lt_min htsp_pos (lt_min (Real.exp_pos _) (lt_min htnumP_pos htlog_pos)))
  let C_disc : ℝ := 128 * Real.exp (Freedman.PPar * |Real.log q|)
  refine ⟨t_disc, C_disc, htd_pos, (min_le_left _ _).trans (by norm_num),
    by dsimp only [C_disc]; positivity, ?_⟩
  intro P H I hq hNc ht0 hL4 hCord_le hCheat_le hc_t hγ_t hCchi_le hpendJ
  let P_full := fullProductSpace H.L P.q P.hq0 P.hq_lt1 H.m I.PrivCoord I.PrivVal I.P_priv
  let P_flip := StageState.flipProductSpace H.L P.q P.hq0 P.hq_lt1 H.m
  let PostNodes : Finset (Fin H.m × Torus3D H.L) :=
    (Finset.univ.filter fun s : Fin H.m => H.J_clear ≤ s.val) ×ˢ Finset.univ
  have ht_le : ∀ j, H.clock j ≤ t_disc := fun j => (clock_le_clock0 P H j).trans ht0
  have ht_sp_le : H.clock 0 ≤ t_sp := (ht_le 0).trans ((min_le_right _ _).trans (min_le_left _ _))
  have ht_dag_le : ∀ j, H.clock j ≤ t_dag := fun j =>
    (ht_le j).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have ht_numP_le : ∀ j, H.clock j ≤ t_numP := fun j =>
    (ht_le j).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_left _ _))))
  have ht_log_le : H.clock H.m ≤ t_log :=
    (ht_le H.m).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_right _ _))))
  -- Bound each post-cutoff abort event by `exp(-(PPar - 1) * z_J)` via `feasible_ancestor_simultaneous_failure_bound`
  have habort : ∀ p ∈ PostNodes,
      P_full.eventProb (I.cm.postCutoffAbort p.1 p.2) ≤
        Real.exp (-((Freedman.PPar - 1) * H.zClock H.J_clear)) := fun p hp => by
    have hsJ : H.J_clear ≤ p.1.val := (Finset.mem_filter.mp (Finset.mem_product.mp hp).1).2
    obtain ⟨α, _, A_all, A_feas, C, Fail, hsub, hcnt, hf, hcov⟩ := I.cm.postCutoffAbort_cover p.1 p.2 hsJ
    have hts := H.clock_pos (p.1.val + 1)
    have hts1 := H.clock_le_one (p.1.val + 1)
    have hstep_f : ∀ a ∈ A_feas, P_full.eventProb (Fail a) ≤
        Real.exp (-c_fail * (H.clock (p.1.val + 1)) ^ (-γ_fail)) * P_full.eventProb (C a) := fun a ha => by
      refine (hf a ha).trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (P_full.eventProb_nonneg _))
      have hpow : (H.clock (p.1.val + 1)) ^ (-γ_fail) ≤ (H.clock (p.1.val + 1)) ^ (-I.sw.γ_tile_fail) :=
        Real.rpow_le_rpow_of_exponent_ge hts hts1 (neg_le_neg hγ_t)
      have hmul : c_fail * (H.clock (p.1.val + 1)) ^ (-γ_fail) ≤
          I.sw.c_tile_fail * (H.clock (p.1.val + 1)) ^ (-I.sw.γ_tile_fail) :=
        mul_le_mul hc_t hpow (Real.rpow_nonneg hts.le _) (le_trans hcf.le hc_t)
      linarith
    -- Invoke `ResetGeom.feasible_ancestor_simultaneous_failure_bound` on `A_feas.biUnion Fail`!
    have hfeas := ResetGeom.feasible_ancestor_simultaneous_failure_bound P_full
      (stageReplayDAG H.L P.Nc H.m (replayStepRadius P H)) I.sw.dagBound I.sw.dagCuts I.ht.hdag_step
      (.prelimReset p.1 p.2) A_all A_feas hsub C Fail (A_feas.biUnion Fail)
      (Real.exp_pos _).le hcnt hstep_f Finset.Subset.rfl
    have hcub := stageReplayDAG_cubic_log_treeBound P H I.sw.dagBound
      (C_o := C_ord) (C_h := C_heat) I.sw.hdagBound_pos hCord hCheat
      (fun v hv => (I.sw.hdagBound_ord v hv).trans
        (mul_le_mul_of_nonneg_right hCord_le (by linarith [zClock_nonneg P H v.stageIdx])))
      (fun v hv => (I.ht.hdagBound_heat v hv).trans
        (mul_le_mul_of_nonneg_right hCheat_le (sq_nonneg _)))
    have hinp : (1 + ∑ w ∈ (stageReplayDAG H.L P.Nc H.m (replayStepRadius P H)).preds (.prelimReset p.1 p.2),
          (Replay.treeBound (stageReplayDAG H.L P.Nc H.m (replayStepRadius P H)) I.sw.dagBound w : ℝ)) ≤
        Real.exp (C_cubic * (1 + H.zClock (p.1.val + 1)) ^ 3) := by
      have h1 := (hcub.2 (.prelimReset p.1 p.2) le_rfl).2
      have hCeq : C_cubic = (1 + 1 / |Real.log P.q|) * ((C_heat + 37) + ((P.Nc : ℝ) + 2) * (C_ord + 37)) := by
        dsimp only [C_cubic]; rw [hq, hNc]
      rw [hCeq]
      unfold Replay.inputBound at h1
      push_cast at h1
      exact h1
    have habs := Replay.stretched_exp_absorption hCcub_nn (by linarith : c_fail / 2 < c_fail) hγf hts
      (by simpa [show c_fail - c_fail / 2 = c_fail / 2 by ring] using ht_dag_le (p.1.val + 1))
    have hnum_bd : P_full.eventProb (A_feas.biUnion Fail) ≤
        Real.exp (-((Freedman.PPar + 1) * H.zClock (p.1.val + 1))) := by
      calc P_full.eventProb (A_feas.biUnion Fail)
          ≤ Real.exp (-c_fail * (H.clock (p.1.val + 1)) ^ (-γ_fail)) *
              Real.exp (C_cubic * (1 + H.zClock (p.1.val + 1)) ^ 3) :=
            hfeas.trans (mul_le_mul_of_nonneg_left hinp (Real.exp_pos _).le)
        _ = Real.exp (C_cubic * (1 + H.zClock (p.1.val + 1)) ^ 3) *
              Real.exp (-c_fail * (H.clock (p.1.val + 1)) ^ (-γ_fail)) := mul_comm _ _
        _ ≤ Real.exp (-(c_fail / 2) * (H.clock (p.1.val + 1)) ^ (-γ_fail)) := habs
        _ ≤ Real.exp (-((Freedman.PPar + 1) * H.zClock (p.1.val + 1))) :=
            hnumP_bd (H.clock (p.1.val + 1)) hts (ht_numP_le (p.1.val + 1))
    have hsp_bd : P_full.eventProb (if (H.clock (p.1.val + 1)) ^ Freedman.aPar < H.lam then
          liftFlipEvent (PrivVal := I.PrivVal) (spatialCountAlarmFlipEvent H.L H.m (p.1.val + 1)
            (Nat.ceil (I.sw.C_chi * (H.clock (p.1.val + 1)) ^ (-Freedman.chiPar))) p.2) else ∅) ≤
        Real.exp (-(Freedman.PPar * H.zClock (p.1.val + 1))) := by
      split_ifs with hlate
      · rw [fullProductSpace_liftFlip_eventProb]
        have hmono : spatialCountAlarmFlipEvent H.L H.m (p.1.val + 1)
              (Nat.ceil (I.sw.C_chi * (H.clock (p.1.val + 1)) ^ (-Freedman.chiPar))) p.2 ⊆
            spatialCountAlarmFlipEvent H.L H.m (p.1.val + 1)
              (Nat.ceil (C_chi * (H.clock (p.1.val + 1)) ^ (-Freedman.chiPar))) p.2 := fun f hf => by
          simp only [spatialCountAlarmFlipEvent, Finset.mem_filter, Finset.mem_univ, true_and] at hf ⊢
          refine hf.trans (Finset.card_le_card (Finset.filter_subset_filter _ fun u hu => ?_))
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hu).2.trans ?_⟩
          exact Nat.ceil_mono (mul_le_mul_of_nonneg_right hCchi_le (Real.rpow_nonneg hts.le _))
        exact (P_flip.eventProb_mono hmono).trans (hsp_thm P H hq ht_sp_le (Nat.succ_pos _) hlate p.2)
      · simp [Replay.FiniteProductSpace.eventProb]; exact (Real.exp_pos _).le
    have hun : P_full.eventProb (I.cm.postCutoffAbort p.1 p.2) ≤
        P_full.eventProb (A_feas.biUnion Fail) +
          P_full.eventProb (if (H.clock (p.1.val + 1)) ^ Freedman.aPar < H.lam then
            liftFlipEvent (PrivVal := I.PrivVal) (spatialCountAlarmFlipEvent H.L H.m (p.1.val + 1)
              (Nat.ceil (I.sw.C_chi * (H.clock (p.1.val + 1)) ^ (-Freedman.chiPar))) p.2) else ∅) := by
      refine (P_full.eventProb_mono hcov).trans ?_
      let S₂ := if (H.clock (p.1.val + 1)) ^ Freedman.aPar < H.lam then
        liftFlipEvent (PrivVal := I.PrivVal) (spatialCountAlarmFlipEvent H.L H.m (p.1.val + 1)
          (Nat.ceil (I.sw.C_chi * (H.clock (p.1.val + 1)) ^ (-Freedman.chiPar))) p.2) else ∅
      change P_full.eventProb (A_feas.biUnion Fail ∪ S₂) ≤ P_full.eventProb (A_feas.biUnion Fail) + P_full.eventProb S₂
      unfold Replay.FiniteProductSpace.eventProb
      have hsum_eq := Finset.sum_union_inter (f := P_full.prob) (s₁ := A_feas.biUnion Fail) (s₂ := S₂)
      have hnn := Finset.sum_nonneg (s := A_feas.biUnion Fail ∩ S₂) fun ω _ => P_full.prob_nonneg ω
      linarith only [hsum_eq, hnn]
    have hz_ge : H.zClock H.J_clear ≤ H.zClock (p.1.val + 1) := zClock_mono P H (by omega)
    have h4 : H.clock (p.1.val + 1) ≤ 1 / 4 := (ht_le (p.1.val + 1)).trans (min_le_left _ _)
    have hz_ge1 : Real.log 2 ≤ H.zClock (p.1.val + 1) := by
      unfold HorizonConfig.zClock Replay.logClock
      exact Real.log_le_log two_pos (by rw [le_div_iff₀ hts]; linarith)
    have h2le : 2 * Real.exp (-(Freedman.PPar * H.zClock (p.1.val + 1))) ≤
        Real.exp (-((Freedman.PPar - 1) * H.zClock (p.1.val + 1))) := by
      rw [show (2 : ℝ) * Real.exp (-(Freedman.PPar * H.zClock (p.1.val + 1))) =
        Real.exp (Real.log 2 - Freedman.PPar * H.zClock (p.1.val + 1)) by
        rw [Real.exp_sub, Real.exp_log two_pos, div_eq_mul_inv, ← Real.exp_neg]]
      exact Real.exp_le_exp.mpr (by linarith only [hz_ge1])
    have hnum_le : Real.exp (-((Freedman.PPar + 1) * H.zClock (p.1.val + 1))) ≤
        Real.exp (-(Freedman.PPar * H.zClock (p.1.val + 1))) :=
      Real.exp_le_exp.mpr (by linarith [zClock_nonneg P H (p.1.val + 1)])
    have hmonoJ : Real.exp (-((Freedman.PPar - 1) * H.zClock (p.1.val + 1))) ≤
        Real.exp (-((Freedman.PPar - 1) * H.zClock H.J_clear)) :=
      Real.exp_le_exp.mpr (by
        have := mul_le_mul_of_nonneg_left hz_ge (show 0 ≤ Freedman.PPar - 1 by linarith only [hPA, Freedman.AtailPar_pos])
        linarith only [this])
    linarith
  -- Invoke `ResetGeom.global_discard_prob_le`!
  have hnodes_card : (PostNodes.card : ℝ) ≤ (1 + 1 / |Real.log q|) * (1 + H.zClock H.m) * (H.L : ℝ) ^ 3 := by
    dsimp only [PostNodes]
    rw [Finset.card_product, Finset.card_univ, TraceBridge.card_torus3D, Nat.cast_mul, Nat.cast_pow]
    have h1 : ((Finset.univ.filter fun s : Fin H.m => H.J_clear ≤ s.val).card : ℝ) ≤ (H.m : ℝ) := by
      have hc : (Finset.univ.filter fun s : Fin H.m => H.J_clear ≤ s.val).card ≤ H.m := by
        simpa [Fintype.card_fin] using Finset.card_filter_le (Finset.univ : Finset (Fin H.m)) _
      exact_mod_cast hc
    have hm_le : (H.m : ℝ) ≤ (1 + 1 / |Real.log q|) * (1 + H.zClock H.m) := by
      have hj := stage_mul_abs_log_q_le_zClock P H H.m
      rw [hq] at hj
      have hdiv : (H.m : ℝ) ≤ H.zClock H.m / |Real.log q| := (le_div_iff₀ habs_pos).mpr hj
      have h1q : 0 ≤ 1 / |Real.log q| := by positivity
      rw [div_eq_mul_inv, mul_comm, ← one_div] at hdiv
      have hzm := zClock_nonneg P H H.m
      nlinarith only [hdiv, h1q, hzm]
    exact mul_le_mul_of_nonneg_right (h1.trans hm_le) (by positivity)
  have hgd := ResetGeom.global_discard_prob_le P_full H.L (globalDiscardEvent P H I)
    (fun x => I.cm.stagePendingEv H.J_clear x) PostNodes (fun p => I.cm.postCutoffAbort p.1 p.2)
    (A := Freedman.AtailPar) (P_exp := Freedman.PPar - 1) (z_J := H.zClock H.J_clear)
    (z_m := H.zClock H.m) (C_ab := 1 + 1 / |Real.log q|)
    (Real.exp_pos _).le Finset.Subset.rfl hpendJ habort hnodes_card
  -- Convert `L^3 * exp(-A z_J)` and `(1+1/|log q|)(1+z_m) L^3 exp(-(P-1) z_J)` to `C_disc * t_m^{A/2 - 61}`!
  have htm := H.clock_pos H.m
  have htm1 := H.clock_le_one H.m
  have hL3 : (H.L : ℝ) ^ 3 ≤ 64 * (H.clock H.m) ^ (-60 : ℝ) := by
    calc (H.L : ℝ) ^ 3 ≤ (4 * (H.clock H.m) ^ (-20 : ℝ)) ^ 3 :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) hL4 3
      _ = 64 * (H.clock H.m) ^ (-60 : ℝ) := by
          rw [mul_pow, ← Real.rpow_natCast ((H.clock H.m) ^ (-20 : ℝ)) 3,
            ← Real.rpow_mul htm.le]; norm_num
  have hJ_ge : H.zClock H.m / 2 - |Real.log q| ≤ H.zClock H.J_clear := by
    rw [← hq]; exact H.hJ_z_ge
  have hexp_A : Real.exp (-(Freedman.AtailPar * H.zClock H.J_clear)) ≤
      Real.exp (Freedman.PPar * |Real.log q|) * (H.clock H.m) ^ (Freedman.AtailPar / 2) := by
    rw [← exp_neg_mul_zClock P H H.m (Freedman.AtailPar / 2), ← Real.exp_add]
    have h1 := mul_le_mul_of_nonneg_left hJ_ge Freedman.AtailPar_pos.le
    have h2 := mul_le_mul_of_nonneg_right (show Freedman.AtailPar ≤ Freedman.PPar by linarith only [hPA]) habs_pos.le
    exact Real.exp_le_exp.mpr (by linarith only [h1, h2])
  have hexp_P : Real.exp (-((Freedman.PPar - 1) * H.zClock H.J_clear)) ≤
      Real.exp (Freedman.PPar * |Real.log q|) * (H.clock H.m) ^ (Freedman.AtailPar / 2) := by
    have h1 := mul_le_mul_of_nonneg_right (show Freedman.AtailPar ≤ Freedman.PPar - 1 by linarith only [hPA])
      (zClock_nonneg P H H.J_clear)
    exact (Real.exp_le_exp.mpr (by linarith only [h1])).trans hexp_A
  have hlogm : (1 + 1 / |Real.log q|) * (1 + H.zClock H.m) ≤ (H.clock H.m) ^ (-1 : ℝ) :=
    hlog_bd (H.clock H.m) htm ht_log_le
  have h1_le_inv : (1 : ℝ) ≤ (H.clock H.m) ^ (-1 : ℝ) := by
    have := Real.rpow_le_rpow_of_nonpos htm htm1 (by norm_num : (-1 : ℝ) ≤ 0); simpa using this
  have hterm1 : (H.L : ℝ) ^ 3 * Real.exp (-(Freedman.AtailPar * H.zClock H.J_clear)) ≤
      64 * Real.exp (Freedman.PPar * |Real.log q|) * (H.clock H.m) ^ (Freedman.AtailPar / 2 - 61) := by
    calc (H.L : ℝ) ^ 3 * Real.exp (-(Freedman.AtailPar * H.zClock H.J_clear))
        ≤ (64 * (H.clock H.m) ^ (-60 : ℝ)) *
            (Real.exp (Freedman.PPar * |Real.log q|) * (H.clock H.m) ^ (Freedman.AtailPar / 2)) :=
          mul_le_mul hL3 hexp_A (Real.exp_pos _).le (by positivity)
      _ = 64 * Real.exp (Freedman.PPar * |Real.log q|) * (H.clock H.m) ^ (Freedman.AtailPar / 2 - 60) := by
          rw [show 64 * (H.clock H.m) ^ (-60 : ℝ) *
                (Real.exp (Freedman.PPar * |Real.log q|) * (H.clock H.m) ^ (Freedman.AtailPar / 2)) =
              64 * Real.exp (Freedman.PPar * |Real.log q|) *
                ((H.clock H.m) ^ (-60 : ℝ) * (H.clock H.m) ^ (Freedman.AtailPar / 2)) by ring,
            ← Real.rpow_add htm]; congr 2; ring
      _ ≤ 64 * Real.exp (Freedman.PPar * |Real.log q|) * (H.clock H.m) ^ (Freedman.AtailPar / 2 - 61) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact Real.rpow_le_rpow_of_exponent_ge htm htm1 (by linarith)
  have hterm2 : (1 + 1 / |Real.log q|) * (1 + H.zClock H.m) * (H.L : ℝ) ^ 3 *
        Real.exp (-((Freedman.PPar - 1) * H.zClock H.J_clear)) ≤
      64 * Real.exp (Freedman.PPar * |Real.log q|) * (H.clock H.m) ^ (Freedman.AtailPar / 2 - 61) := by
    calc _ ≤ (H.clock H.m) ^ (-1 : ℝ) * (64 * (H.clock H.m) ^ (-60 : ℝ)) *
              (Real.exp (Freedman.PPar * |Real.log q|) * (H.clock H.m) ^ (Freedman.AtailPar / 2)) := by
            refine mul_le_mul (mul_le_mul hlogm hL3 (by positivity) (Real.rpow_nonneg htm.le _))
              hexp_P (Real.exp_pos _).le (by positivity)
      _ = 64 * Real.exp (Freedman.PPar * |Real.log q|) * (H.clock H.m) ^ (Freedman.AtailPar / 2 - 61) := by
            rw [show (H.clock H.m) ^ (-1 : ℝ) * (64 * (H.clock H.m) ^ (-60 : ℝ)) *
                  (Real.exp (Freedman.PPar * |Real.log q|) * (H.clock H.m) ^ (Freedman.AtailPar / 2)) =
                64 * Real.exp (Freedman.PPar * |Real.log q|) *
                  (((H.clock H.m) ^ (-1 : ℝ) * (H.clock H.m) ^ (-60 : ℝ)) *
                    (H.clock H.m) ^ (Freedman.AtailPar / 2)) by ring,
              ← Real.rpow_add htm, ← Real.rpow_add htm]; congr 2; ring
  change P_full.eventProb (globalDiscardEvent P H I) ≤
    128 * Real.exp (Freedman.PPar * |Real.log q|) * (H.clock H.m) ^ (Freedman.AtailPar / 2 - 61)
  linarith only [hgd, hterm1, hterm2]

/-- **Concrete Simultaneous Path-Hitting Survival Bound**:
wires the concrete ordinary late-reversal marks `ordInstallFlipEvent` and clearing marks `ClrEv`
directly into `ResetGeom.simultaneous_path_hitting_survival_bound`. -/
theorem concrete_simultaneous_path_hitting_survival_bound
    (P : ScaleParams) (H : HorizonConfig P) (I : StageReplayInputs P H)
    (x₀ : Torus3D H.L) {n k₁ k₂ : ℕ} (hn : 1 ≤ n) (hL : 4 * n + 4 < H.L)
    (hk₁ : k₁ ≤ H.m) (hk₂ : k₂ ≤ H.J_clear)
    {C_u_max C_ord_cut C_clr_cut : ℝ} (hCu_ge1 : 1 ≤ C_u_max) (hCu_le : I.sw.C_u ≤ C_u_max)
    (hC1 : 0 < C_ord_cut) (hC2 : 0 < C_clr_cut)
    (hcut₁ : H.clock k₁ ≤ (C_ord_cut / (n : ℝ)) ^ (1 / (3 * Freedman.uPar)))
    (hcut₂ : H.clock k₂ ≤ (C_clr_cut / (n : ℝ)) ^ (1 / (1 + Freedman.ehPar)))
    (T_ret T_omit : FullOmega H.L H.m I.PrivCoord I.PrivVal → Finset (Torus3D H.L))
    (ClrEv : ℕ → Torus3D H.L → Finset (FullOmega H.L H.m I.PrivCoord I.PrivVal))
    (PathHit : Finset (FullOmega H.L H.m I.PrivCoord I.PrivVal))
    (hpath_metric : ∀ ω ∈ PathHit,
      (∀ y : Torus3D H.L, (ResetGeom.torusL1Dist H.L x₀ y : ℝ) / 2 - (n : ℝ) / 4 ≤
        ResetGeom.collapsedDist H.L (T_ret ω) x₀ y) ∧
      ∃ γ : Fin (n + 1) → Torus3D H.L,
        ResetGeom.IsForwardPath H.L x₀ n γ ∧ ∀ k : Fin (n + 1), γ k ∈ T_ret ω ∪ T_omit ω)
    (homit_cover : ∀ ω ∈ PathHit, ∀ v ∈ T_omit ω,
      (∃ j ∈ Finset.Ico k₁ (H.m + 1), 1 ≤ j ∧ (H.clock j) ^ Freedman.aPar < H.lam ∧
        fullOmegaFlips ω ∈ ordInstallFlipEvent H.L H.m j
          (Nat.ceil (I.sw.C_u * (H.clock j) ^ (-Freedman.uPar))) v) ∨
      (∃ j ∈ Finset.Ico k₂ (H.J_clear + 1), ω ∈ ClrEv j v))
    (hclr_p : ∀ j ∈ Finset.Ico k₂ (H.J_clear + 1), ∀ v : Torus3D H.L,
      (fullProductSpace H.L P.q P.hq0 P.hq_lt1 H.m I.PrivCoord I.PrivVal I.P_priv).eventProb (ClrEv j v) ≤
        (H.clock j) ^ (Freedman.AtailPar / 2)) :
    let P_full := fullProductSpace H.L P.q P.hq0 P.hq_lt1 H.m I.PrivCoord I.PrivVal I.P_priv
    let θ₁ : ℝ := 1 - 2 * Freedman.aPar - 3 * Freedman.uPar
    let β₁ : ℝ := 3 * Freedman.uPar
    let θ₂ : ℝ := Freedman.AtailPar / 2
    let β₂ : ℝ := 1 + Freedman.ehPar
    let C_ball : ℝ := (5 * C_u_max) ^ 3 * (2 * P.q * (1 - P.q))⁻¹
    P_full.eventProb PathHit ≤
      125 * (C_ball * C_ord_cut ^ (θ₁ / β₁) / (1 - P.q ^ θ₁) * (n : ℝ) ^ (3 - θ₁ / β₁) +
        C_clr_cut ^ (θ₂ / β₂) / (1 - P.q ^ θ₂) * (n : ℝ) ^ (3 - θ₂ / β₂)) := by
  intro P_full θ₁ β₁ θ₂ β₂ C_ball
  let OrdEv : ℕ → Torus3D H.L → Finset (FullOmega H.L H.m I.PrivCoord I.PrivVal) := fun j v =>
    if 1 ≤ j ∧ (H.clock j) ^ Freedman.aPar < H.lam then
      liftFlipEvent (PrivVal := I.PrivVal)
        (ordInstallFlipEvent H.L H.m j (Nat.ceil (I.sw.C_u * (H.clock j) ^ (-Freedman.uPar))) v)
    else ∅
  let ClrEv' : ℕ → Torus3D H.L → Finset (FullOmega H.L H.m I.PrivCoord I.PrivVal) := fun j v =>
    if j ≤ H.J_clear then ClrEv j v else ∅
  refine ResetGeom.simultaneous_path_hitting_survival_bound P_full x₀ hn hL hk₁
    (le_trans hk₂ H.hJ_le) (H.clock_pos 0) P.hq0 P.hq_lt1 Freedman.late_cascade_exponent_pos
    (div_pos Freedman.AtailPar_pos two_pos) (mul_pos (by norm_num) Freedman.uPar_pos)
    (by unfold β₂ Freedman.ehPar; norm_num) hC1 hC2
    (by rwa [← clock_eq_clock0_mul_pow P H k₁]) (by rwa [← clock_eq_clock0_mul_pow P H k₂])
    T_ret T_omit OrdEv ClrEv' PathHit hpath_metric ?_ ?_ ?_
    (by have := sub_pos.mpr P.hq_lt1; have := P.hq0; dsimp only [C_ball]; positivity)
  · intro ω hω v hv
    rcases homit_cover ω hω v hv with ⟨j, hj, hj1, hlate, hfl⟩ | ⟨j, hj, hclr⟩
    · refine Or.inl ⟨j, hj, ?_⟩
      dsimp only [OrdEv]; rw [ite_eq_left ⟨hj1, hlate⟩]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfl⟩
    · have hjJ : j ≤ H.J_clear := Nat.lt_succ_iff.mp (Finset.mem_Ico.mp hj).2
      refine Or.inr ⟨j, Finset.mem_Ico.mpr ⟨(Finset.mem_Ico.mp hj).1, by have := H.hJ_le; omega⟩, ?_⟩
      dsimp only [ClrEv']; rw [ite_eq_left hjJ]; exact hclr
  · intro j _ v
    dsimp only [OrdEv]; split_ifs with h
    · rw [fullProductSpace_liftFlip_eventProb H.L P.q P.hq0 P.hq_lt1 H.m I.P_priv]
      have hmono : ordInstallFlipEvent H.L H.m j (Nat.ceil (I.sw.C_u * (H.clock j) ^ (-Freedman.uPar))) v ⊆
          ordInstallFlipEvent H.L H.m j (Nat.ceil (C_u_max * (H.clock j) ^ (-Freedman.uPar))) v := fun f hf => by
        obtain ⟨u, hu, hfu⟩ := (Finset.mem_filter.mp hf).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, u, hu.trans (Nat.ceil_mono
          (mul_le_mul_of_nonneg_right hCu_le (Real.rpow_nonneg (H.clock_pos j).le _))), hfu⟩
      refine ((StageState.flipProductSpace H.L P.q P.hq0 P.hq_lt1 H.m).eventProb_mono hmono).trans ?_
      rw [← clock_eq_clock0_mul_pow P H j]
      exact ordInstallFlipEvent_prob_le P H hCu_ge1 h.1 h.2 v
    · simp only [Replay.FiniteProductSpace.eventProb, Finset.sum_empty]
      have := sub_pos.mpr P.hq_lt1; have := P.hq0; have := H.clock_pos 0
      dsimp only [C_ball]; unfold Replay.clock; positivity
  · intro j hj v
    dsimp only [ClrEv']; split_ifs with hjJ
    · rw [← clock_eq_clock0_mul_pow P H j]
      exact hclr_p j (Finset.mem_Ico.mpr ⟨(Finset.mem_Ico.mp hj).1, Nat.lt_succ_of_le hjJ⟩) v
    · simp only [Replay.FiniteProductSpace.eventProb, Finset.sum_empty]
      have := P.hq0; have := H.clock_pos 0; unfold Replay.clock; positivity

end GlobalDiscard

end

end Anderson3D.Multiscale
