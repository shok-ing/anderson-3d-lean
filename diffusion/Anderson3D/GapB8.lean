import Anderson3D.GapB7a
import Anderson3D.GapB7b

/-!
# Part B, section 8: common deterministic budget for Stops P1 and P2

* `richRun_spatialCap_of_ne_spatialFail`: in the late regime the `10 t^{-χ}`-ball reversal cap `B0`
  holds on every state of the run that did not end by the spatial stop.
* `b8RowEnv a ω i m`: per-step envelope (compensator, omitted means, omitted reversals, extra steps)
  of row `i`; `b8_rowEnv_sum_le`: its sum over `m < n ≤ N` is at most `1/256` off `concreteBranchFail`.

No `sorry`, no custom axioms.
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

section GapB8

variable {L : ℕ} [NeZero L] (ctx : HeatExecCtx L)

/-- One step of the run at an active state. -/
lemma b8_run_succ (a : HeatBranchAddr ctx.M_init ctx.M_child ctx.J_max)
    (ω : {x // x ∈ ctx.D.extCoords} → Bool) {k : ℕ} {c : {w // w ∈ ctx.D.extCoords}}
    (hact : (richRun ctx a k ω).status = .active) (hc : (richRun ctx a k ω).nextPivot = some c) :
    richRun ctx a (k + 1) ω = richStepWith ctx a (richRun ctx a k ω) c (ω c) := by
  dsimp only [richRun]; rw [ite_eq_left hact, hc]

/-- `richStepWith` keeps the prospective reversal set. -/
lemma b8_step_revCenters (a : HeatBranchAddr ctx.M_init ctx.M_child ctx.J_max)
    (r : RichHeatState ctx) (c : {w // w ∈ ctx.D.extCoords}) (s : Bool) :
    (richStepWith ctx a r c s).revCenters = (richStepMid ctx r c s).revCenters := by
  set rMid := richStepMid ctx r c s
  dsimp only [richStepWith]
  split_ifs
  · rfl
  · rfl
  · cases popUnreadQueue ctx rMid.readSet rMid.queue with
    | some q => rfl
    | none => exact (advanceLevels_basic ctx a (ctx.J_max - rMid.level)
        { rMid with status := .active, queue := [], blockRevs := ∅ }).2.2.2.1

/-- **Spatial cap.** In the late regime, every state of the run not ended by the spatial stop has at
most `B0` reversal centers in each `10 t^{-χ}`-ball centered in `Q`. -/
theorem richRun_spatialCap_of_ne_spatialFail (a : HeatBranchAddr ctx.M_init ctx.M_child ctx.J_max)
    (ω : {x // x ∈ ctx.D.extCoords} → Bool) (k : ℕ)
    (hns : (richRun ctx a k ω).status ≠ .spatialFail)
    (hlate : ctx.D.inp.t ^ aPar < ctx.D.inp.lam) :
    ∀ center ∈ ctx.D.inp.Q,
      ((richRun ctx a k ω).revCenters.filter fun w =>
        (torusL1Dist L w.1 center : ℝ) ≤ 10 * ctx.D.inp.t ^ (-chiPar)).card ≤ ctx.D.inp.B0 := by
  classical
  induction k with
  | zero =>
    intro center _
    have h0 : (richRun ctx a 0 ω).revCenters = ∅ := by
      have h := (richRun_rev_and_read_counts ctx a ω 0).1
      rw [Finset.range_zero, Finset.sum_empty] at h
      exact Finset.card_eq_zero.mp (by exact_mod_cast h)
    rw [h0, Finset.filter_empty, Finset.card_empty]; exact Nat.zero_le _
  | succ k ih =>
    by_cases hact : (richRun ctx a k ω).status = .active
    · obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp ((richRun_basic ctx a k ω).2.1 hact).2
      rw [b8_run_succ ctx a ω hact hc] at hns ⊢
      rw [b8_step_revCenters]
      by_cases hsp : (projBranchState ctx (richRun ctx a k ω)).spatialStopTriggered c (ω c) = true
      · exact absurd (by dsimp only [richStepWith]; rw [ite_eq_left hsp]) hns
      · intro center hcen
        by_contra hlt
        refine hsp ?_
        unfold HeatBranchState.spatialStopTriggered
        rw [decide_eq_true_iff]
        exact ⟨hlate, center, hcen, not_le.mp hlt⟩
    · have hsame : richRun ctx a (k + 1) ω = richRun ctx a k ω := by
        dsimp only [richRun]; rw [ite_eq_right hact]
      rw [hsame] at hns ⊢; exact ih hns

/-! ### The row envelope -/

/-- Defect size of the pivot at step `m`. -/
def b8U (a : HeatBranchAddr ctx.M_init ctx.M_child ctx.J_max)
    (ω : {x // x ∈ ctx.D.extCoords} → Bool) (m : ℕ) : ℝ :=
  match (richRun ctx a m ω).nextPivot with
  | none => 0
  | some c => ‖heatDefect (ctx.D.inp.b_ext c.1) ctx.D.inp.t (ctx.D.inp.r_ext c.1)
      ((richRun ctx a m ω).G_full (extInQ ctx.D c) (extInQ ctx.D c))‖

/-- Live row entry of row `u` at the pivot of step `m`. -/
def b8L (a : HeatBranchAddr ctx.M_init ctx.M_child ctx.J_max)
    (ω : {x // x ∈ ctx.D.extCoords} → Bool) (u : {w // w ∈ ctx.D.inp.Q}) (m : ℕ) : ℝ :=
  match (richRun ctx a m ω).nextPivot with
  | none => 0 | some c => ‖(richRun ctx a m ω).liveRow ctx u (extInQ ctx.D c)‖

open Classical in
/-- Indicator: active primary step with pivot within `2 t^{-χ}` of `u`. -/
def b8NP (a : HeatBranchAddr ctx.M_init ctx.M_child ctx.J_max)
    (ω : {x // x ∈ ctx.D.extCoords} → Bool) (u : {w // w ∈ ctx.D.inp.Q}) (m : ℕ) : ℝ :=
  if (richRun ctx a m ω).status = HeatStopStatus.active ∧ (richRun ctx a m ω).isExtra = false ∧
    (match (richRun ctx a m ω).nextPivot with
      | none => False
      | some c => (torusL1Dist L u.1 c.1 : ℝ) ≤ 2 * ctx.D.inp.t ^ (-chiPar)) then 1 else 0

open Classical in
/-- Indicator: active reversing step with pivot within `2 t^{-χ}` of `u`. -/
def b8NR (a : HeatBranchAddr ctx.M_init ctx.M_child ctx.J_max)
    (ω : {x // x ∈ ctx.D.extCoords} → Bool) (u : {w // w ∈ ctx.D.inp.Q}) (m : ℕ) : ℝ :=
  if (richRun ctx a m ω).status = HeatStopStatus.active ∧
    (match (richRun ctx a m ω).nextPivot with
      | none => False
      | some c => heatIsReversal (ctx.D.inp.b_ext c.1) (ω c) = true ∧
          (torusL1Dist L u.1 c.1 : ℝ) ≤ 2 * ctx.D.inp.t ^ (-chiPar)) then 1 else 0

/-- Indicator: active extra step. -/
def b8Ex (a : HeatBranchAddr ctx.M_init ctx.M_child ctx.J_max)
    (ω : {x // x ∈ ctx.D.extCoords} → Bool) (m : ℕ) : ℝ :=
  if (richRun ctx a m ω).status = HeatStopStatus.active ∧ (richRun ctx a m ω).isExtra = true then 1 else 0

/-- Indicator: active extra reversing step. -/
def b8ExRev (a : HeatBranchAddr ctx.M_init ctx.M_child ctx.J_max)
    (ω : {x // x ∈ ctx.D.extCoords} → Bool) (m : ℕ) : ℝ :=
  if (richRun ctx a m ω).status = HeatStopStatus.active ∧ (richRun ctx a m ω).isExtra = true then
    (match (richRun ctx a m ω).nextPivot with
      | none => (0 : ℝ) | some c => if heatIsReversal (ctx.D.inp.b_ext c.1) (ω c) then 1 else 0)
  else 0

/-- Late-regime indicator `[t^a < λ]`. -/
def b8Late : ℝ :=
  open Classical in if ctx.D.inp.t ^ aPar < ctx.D.inp.lam then 1 else 0

/-- Active-primary masked first-order term. -/
def b8Prim (a : HeatBranchAddr ctx.M_init ctx.M_child ctx.J_max)
    (ω : {x // x ∈ ctx.D.extCoords} → Bool) (u : {w // w ∈ ctx.D.inp.Q}) (m : ℕ) : ℝ :=
  if (richRun ctx a m ω).status = HeatStopStatus.active ∧ (richRun ctx a m ω).isExtra = false then
    Real.sqrt ctx.D.inp.t * (b8U ctx a ω m + ctx.D.inp.t) * b8L ctx a ω u m else 0

/-- Per-step envelope for one row: compensator, omitted nearby means, omitted nearby reversals,
extra steps, extra far reversals. -/
def b8RowEnv (a : HeatBranchAddr ctx.M_init ctx.M_child ctx.J_max)
    (ω : {x // x ∈ ctx.D.extCoords} → Bool) (u : {w // w ∈ ctx.D.inp.Q}) (m : ℕ) : ℝ :=
  let K2 : ℝ := 2 * ctx.D.inp.A_bound * heCpt ctx.D.C_in
  heC1 ctx.D.C_in * b8Prim ctx a ω u m +
  K2 * (b8Late ctx * (ctx.D.inp.t / ctx.D.inp.lam)) * b8NP ctx a ω u m +
  K2 * (b8Late ctx * ctx.D.inp.lam) * b8NR ctx a ω u m +
  K2 * Real.sqrt ctx.D.inp.t * b8Ex ctx a ω m +
  K2 * ctx.D.inp.t ^ (chiPar * betaPar) * b8ExRev ctx a ω m

lemma b8Late_eq_one (h : ctx.D.inp.t ^ aPar < ctx.D.inp.lam) : b8Late ctx = 1 := by
  unfold b8Late; exact ite_eq_left h

lemma b8Late_eq_zero (h : ¬ ctx.D.inp.t ^ aPar < ctx.D.inp.lam) : b8Late ctx = 0 := by
  unfold b8Late; exact ite_eq_right h

/-- Sum of the first-order primary terms. -/
lemma b8_prim_sum_le (a : HeatBranchAddr ctx.M_init ctx.M_child ctx.J_max)
    (ω : {x // x ∈ ctx.D.extCoords} → Bool) {n : ℕ} (hn : n ≤ ctx.N)
    {u : {w // w ∈ ctx.D.inp.Q}} (hu : u.1 ∈ heatNearSet ctx.D.inp) :
    ∑ m ∈ Finset.range n, b8Prim ctx a ω u m ≤
      4 * ctx.D.inp.A_bound * ctx.D.inp.t ^ ((29 / 100 : ℝ) * deltaPar) := by
  have h := ((he5_prim_cs_sums ctx a ω hn).2 u hu).1
  unfold b8Prim
  rw [← Finset.sum_filter]
  exact h

/-- Sum of the nearby-primary indicators. -/
lemma b8_NP_sum_le (a : HeatBranchAddr ctx.M_init ctx.M_child ctx.J_max)
    (ω : {x // x ∈ ctx.D.extCoords} → Bool) (n : ℕ) (u : {w // w ∈ ctx.D.inp.Q}) :
    ∑ m ∈ Finset.range n, b8NP ctx a ω u m ≤ 125 * ctx.D.inp.t ^ (-3 * chiPar) := by
  classical
  refine le_trans (le_of_eq ?_) (he5_near_prim_card_le ctx a ω n u.1)
  unfold b8NP
  rw [Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  split_ifs with h1 h2 h2
  · simp
  · exact absurd h1 h2
  · exact absurd h2 h1
  · simp

/-- Sum of the nearby-reversal indicators, given the spatial cap. -/
lemma b8_NR_sum_le (a : HeatBranchAddr ctx.M_init ctx.M_child ctx.J_max)
    (ω : {x // x ∈ ctx.D.extCoords} → Bool) (n : ℕ) (u : {w // w ∈ ctx.D.inp.Q})
    (hsp : ∀ center ∈ ctx.D.inp.Q,
      ((richRun ctx a n ω).revCenters.filter fun w =>
        (torusL1Dist L w.1 center : ℝ) ≤ 10 * ctx.D.inp.t ^ (-chiPar)).card ≤ ctx.D.inp.B0) :
    ∑ m ∈ Finset.range n, b8NR ctx a ω u m ≤ (ctx.D.inp.B0 : ℝ) := by
  classical
  refine le_trans (le_of_eq ?_) (Nat.cast_le.mpr (he5_nearby_rev_steps_card_le ctx a ω n u hsp))
  unfold b8NR
  rw [Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  split_ifs with h1 h2 h2
  · simp
  · exact absurd h1 h2
  · exact absurd h2 h1
  · simp

/-- Sum of the extra-step indicators. -/
lemma b8_Ex_sum_le (a : HeatBranchAddr ctx.M_init ctx.M_child ctx.J_max)
    (ω : {x // x ∈ ctx.D.extCoords} → Bool) {n : ℕ} (hn : n ≤ ctx.N) :
    ∑ m ∈ Finset.range n, b8Ex ctx a ω m ≤ 2 * ctx.D.inp.t ^ (-(5 / 1000 : ℝ)) := by
  classical
  refine le_trans ?_ (richRun_extraSteps_card_le ctx a ω)
  have h : ∑ m ∈ Finset.range n, b8Ex ctx a ω m =
      (((Finset.range n).filter fun m => (richRun ctx a m ω).status = .active ∧
        (richRun ctx a m ω).isExtra = true).card : ℝ) := by
    unfold b8Ex
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    split_ifs <;> simp
  rw [h]
  exact Nat.cast_le.mpr (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_mono hn)))

/-- Sum of the extra-reversal indicators off the fail event. -/
lemma b8_ExRev_sum_le (a : HeatBranchAddr ctx.M_init ctx.M_child ctx.J_max)
    {ω : {x // x ∈ ctx.D.extCoords} → Bool} (hω : ω ∉ concreteBranchFail ctx a) {n : ℕ} (hn : n ≤ ctx.N) :
    ∑ m ∈ Finset.range n, b8ExRev ctx a ω m ≤ ctx.D.inp.t ^ (-(1 / (10 : ℝ) ^ 9)) := by
  have ht0 := ctx.D.inp.ht_pos
  by_cases hlate : ctx.D.inp.t ^ aPar < ctx.D.inp.lam
  · refine le_trans (le_of_eq ?_) ((richRun_counters_ok_of_not_fail ctx a hω).2.1 hlate n hn).2.2.le
    rw [(richRun_rev_and_read_counts ctx a ω n).2.1, Finset.sum_filter]
    rfl
  · refine le_trans (le_of_eq (Finset.sum_eq_zero fun m _ => ?_)) (Real.rpow_nonneg ht0.le _)
    unfold b8ExRev
    refine ite_eq_right fun h => ?_
    have h1 := (((richRun_invariant ctx a m ω).hcnts h.1).2.2 hlate).2
    rw [h1] at h; exact absurd h.2 (by decide)

/-- **Total row budget.** Off `concreteBranchFail`, the row envelopes sum to at most `1/256`
over any prefix `n ≤ N` whose end state was not produced by the spatial stop. -/
theorem b8_rowEnv_sum_le (a : HeatBranchAddr ctx.M_init ctx.M_child ctx.J_max)
    {ω : {x // x ∈ ctx.D.extCoords} → Bool} (hω : ω ∉ concreteBranchFail ctx a) {n : ℕ} (hn : n ≤ ctx.N)
    (hns : (richRun ctx a n ω).status ≠ .spatialFail)
    {u : {w // w ∈ ctx.D.inp.Q}} (hu : u.1 ∈ heatNearSet ctx.D.inp) :
    ∑ m ∈ Finset.range n, b8RowEnv ctx a ω u m ≤ 1 / 256 := by
  have ht0 := ctx.D.inp.ht_pos; have ht1 := ctx.ht1; have hA := ctx.D.inp.hA_ge1
  have hlam0 := ctx.D.hlam_pos
  obtain ⟨hS17, hSmain, hStiny, hCpt_le, hC1_le, _, _, _, _, _, _, _, _, hA_le⟩ :=
    he5_S_bounds ctx.D.hcD_pos ctx.D.hCin_ge1 hA ht0 ctx.ht_ok
  set S := he5S ctx.D.c_D ctx.D.C_in ctx.D.inp.A_bound with hS_def
  have ⟨hCpt0, hC10, _, _, _, _, hCj0, _, _, _, _, _, hCsj0, _, _⟩ :=
    heConsts_pos ctx.D.hcD_pos ctx.D.hCin_ge1 hA
  have hS4 : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → x ≤ S → y ≤ S → x * y ≤ S ^ 4 := fun x y _ hy0 hx hy => by
    have h1 : x * y ≤ S * S := mul_le_mul hx hy hy0 (by linarith)
    have h2 : S ^ 2 ≤ S ^ 4 := pow_le_pow_right₀ (by linarith) (by norm_num)
    linarith [h1, h2, sq S]
  -- absorption: `S^4 t^e ≤ 1/(64·10^6)` for `e ≥ 2·10^{-26}`
  have habs : ∀ e : ℝ, 2 / (10 : ℝ) ^ 26 ≤ e → S ^ 4 * ctx.D.inp.t ^ e ≤ 1 / (64 * 10 ^ 6) := fun e he => by
    have h := he5_absorb_S4_plain (S := S) (t := ctx.D.inp.t) (e := e) (target := 0) (C_mul := 10 ^ 6)
      (B0 := ctx.D.inp.B0) ht0 ht1 (by linarith) (by norm_num) hSmain hStiny (by linarith) (by norm_num)
    rw [Real.rpow_zero, mul_one] at h
    have h' : (10 : ℝ) ^ 6 * (S ^ 4 * ctx.D.inp.t ^ e) ≤ 1 / 64 := by linarith [h]
    rw [le_div_iff₀ (by norm_num)]; linarith [h']
  have hAC : ctx.D.inp.A_bound * heCpt ctx.D.C_in ≤ S ^ 4 := hS4 _ _ (by linarith) hCpt0.le hA_le hCpt_le
  have hCA : heC1 ctx.D.C_in * ctx.D.inp.A_bound ≤ S ^ 4 := hS4 _ _ hC10.le (by linarith) hC1_le hA_le
  set K2 : ℝ := 2 * ctx.D.inp.A_bound * heCpt ctx.D.C_in with hK2
  have hK20 : 0 ≤ K2 := by positivity
  have hK2S : K2 ≤ 2 * S ^ 4 := by rw [hK2]; linarith
  have hsplit : ∑ m ∈ Finset.range n, b8RowEnv ctx a ω u m =
      heC1 ctx.D.C_in * ∑ m ∈ Finset.range n, b8Prim ctx a ω u m +
      K2 * (b8Late ctx * (ctx.D.inp.t / ctx.D.inp.lam)) * ∑ m ∈ Finset.range n, b8NP ctx a ω u m +
      K2 * (b8Late ctx * ctx.D.inp.lam) * ∑ m ∈ Finset.range n, b8NR ctx a ω u m +
      K2 * Real.sqrt ctx.D.inp.t * ∑ m ∈ Finset.range n, b8Ex ctx a ω m +
      K2 * ctx.D.inp.t ^ (chiPar * betaPar) * ∑ m ∈ Finset.range n, b8ExRev ctx a ω m := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    rfl
  -- part 1
  have hp1 : heC1 ctx.D.C_in * ∑ m ∈ Finset.range n, b8Prim ctx a ω u m ≤ 1 / 10 ^ 6 := by
    have h1 := mul_le_mul_of_nonneg_left (b8_prim_sum_le ctx a ω hn hu) hC10.le
    have h2 := mul_le_mul_of_nonneg_right hCA (Real.rpow_nonneg ht0.le ((29 / 100 : ℝ) * deltaPar))
    have h3 := habs ((29 / 100 : ℝ) * deltaPar) (by unfold deltaPar; norm_num)
    linarith
  -- part 2
  have hp2 : K2 * (b8Late ctx * (ctx.D.inp.t / ctx.D.inp.lam)) * ∑ m ∈ Finset.range n, b8NP ctx a ω u m ≤
      1 / 10 ^ 4 := by
    by_cases hlate : ctx.D.inp.t ^ aPar < ctx.D.inp.lam
    swap
    · rw [b8Late_eq_zero ctx hlate]; simp
    rw [b8Late_eq_one ctx hlate, one_mul]
    have hta : 0 < ctx.D.inp.t ^ aPar := Real.rpow_pos_of_pos ht0 _
    have hdiv : ctx.D.inp.t / ctx.D.inp.lam ≤ ctx.D.inp.t ^ (1 - aPar) := by
      rw [Real.rpow_sub ht0, Real.rpow_one]
      exact div_le_div_of_nonneg_left ht0.le hta hlate.le
    have h1 := b8_NP_sum_le ctx a ω n u
    have h2 : K2 * (ctx.D.inp.t / ctx.D.inp.lam) ≤ 2 * S ^ 4 * ctx.D.inp.t ^ (1 - aPar) :=
      mul_le_mul hK2S hdiv (by positivity) (by positivity)
    have h3 : K2 * (ctx.D.inp.t / ctx.D.inp.lam) * ∑ m ∈ Finset.range n, b8NP ctx a ω u m ≤
        2 * S ^ 4 * ctx.D.inp.t ^ (1 - aPar) * (125 * ctx.D.inp.t ^ (-3 * chiPar)) :=
      mul_le_mul h2 h1 (Finset.sum_nonneg fun m _ => by unfold b8NP; split_ifs <;> norm_num) (by positivity)
    have h4 : 2 * S ^ 4 * ctx.D.inp.t ^ (1 - aPar) * (125 * ctx.D.inp.t ^ (-3 * chiPar)) =
        250 * (S ^ 4 * ctx.D.inp.t ^ ((1 - aPar) + (-3 * chiPar))) := by
      rw [Real.rpow_add ht0]; ring
    have h5 := habs ((1 - aPar) + (-3 * chiPar)) (by unfold aPar chiPar; norm_num)
    linarith
  -- part 3
  have hp3 : K2 * (b8Late ctx * ctx.D.inp.lam) * ∑ m ∈ Finset.range n, b8NR ctx a ω u m ≤ 1 / 512 := by
    by_cases hlate : ctx.D.inp.t ^ aPar < ctx.D.inp.lam
    swap
    · rw [b8Late_eq_zero ctx hlate]; simp
    rw [b8Late_eq_one ctx hlate, one_mul]
    have h1 := b8_NR_sum_le ctx a ω n u (richRun_spatialCap_of_ne_spatialFail ctx a ω n hns hlate)
    have h2 := mul_le_mul_of_nonneg_left h1 (mul_nonneg hK20 hlam0.le)
    have h3 := ctx.ht_ok.2.2.2.2.2.2.2.2.2.2.1.trans (min_le_right _ _)
    have hB : (0 : ℝ) ≤ (ctx.D.inp.B0 : ℝ) := Nat.cast_nonneg _
    have h4 : 32 * (ctx.D.inp.A_bound ^ 2 * heCpt ctx.D.C_in * ctx.D.inp.lam * ctx.D.inp.B0) ≤ 1 / 32 := by
      refine le_trans ?_ h3
      have hx : (2 * (ctx.D.inp.B0 : ℝ)) * (16 * ctx.D.inp.A_bound ^ 2 * heCpt ctx.D.C_in) ≤
          ((2 * ctx.D.inp.B0 + 4 : ℕ) : ℝ) * (heCj ctx.D.c_D ctx.D.C_in ctx.D.inp.A_bound +
            heCsj ctx.D.c_D ctx.D.C_in ctx.D.inp.A_bound + 16 * ctx.D.inp.A_bound ^ 2 * heCpt ctx.D.C_in + 1) :=
        mul_le_mul (by push_cast; linarith) (by linarith) (by positivity) (by positivity)
      calc _ = (2 * (ctx.D.inp.B0 : ℝ)) * (16 * ctx.D.inp.A_bound ^ 2 * heCpt ctx.D.C_in) * ctx.D.inp.lam := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hx hlam0.le
    have h5 : K2 * ctx.D.inp.lam * ctx.D.inp.B0 ≤
        2 * (ctx.D.inp.A_bound ^ 2 * heCpt ctx.D.C_in * ctx.D.inp.lam * ctx.D.inp.B0) := by
      have hAA : ctx.D.inp.A_bound ≤ ctx.D.inp.A_bound ^ 2 := by nlinarith only [hA]
      have := mul_le_mul_of_nonneg_right hAA
        (by positivity : 0 ≤ heCpt ctx.D.C_in * ctx.D.inp.lam * ctx.D.inp.B0)
      rw [hK2]; linarith
    linarith
  -- part 4
  have hp4 : K2 * Real.sqrt ctx.D.inp.t * ∑ m ∈ Finset.range n, b8Ex ctx a ω m ≤ 1 / 10 ^ 6 := by
    have h1 := mul_le_mul_of_nonneg_left (b8_Ex_sum_le ctx a ω hn)
      (by positivity : 0 ≤ K2 * Real.sqrt ctx.D.inp.t)
    have h2 : K2 * Real.sqrt ctx.D.inp.t * (2 * ctx.D.inp.t ^ (-(5 / 1000 : ℝ))) =
        2 * (K2 * ctx.D.inp.t ^ ((1 / 2 : ℝ) + -(5 / 1000))) := by
      rw [Real.rpow_add ht0, ← Real.sqrt_eq_rpow]; ring
    have h3 := mul_le_mul_of_nonneg_right hK2S (Real.rpow_nonneg ht0.le ((1 / 2 : ℝ) + -(5 / 1000)))
    have h4 := habs ((1 / 2 : ℝ) + -(5 / 1000)) (by norm_num)
    linarith
  -- part 5
  have hp5 : K2 * ctx.D.inp.t ^ (chiPar * betaPar) * ∑ m ∈ Finset.range n, b8ExRev ctx a ω m ≤ 1 / 10 ^ 6 := by
    have h1 := mul_le_mul_of_nonneg_left (b8_ExRev_sum_le ctx a hω hn)
      (mul_nonneg hK20 (Real.rpow_nonneg ht0.le (chiPar * betaPar)))
    have h2 : K2 * ctx.D.inp.t ^ (chiPar * betaPar) * ctx.D.inp.t ^ (-(1 / (10 : ℝ) ^ 9)) =
        K2 * ctx.D.inp.t ^ (chiPar * betaPar + -(1 / (10 : ℝ) ^ 9)) := by
      rw [Real.rpow_add ht0]; ring
    have h3 := mul_le_mul_of_nonneg_right hK2S
      (Real.rpow_nonneg ht0.le (chiPar * betaPar + -(1 / (10 : ℝ) ^ 9)))
    have h4 := habs (chiPar * betaPar + -(1 / (10 : ℝ) ^ 9)) (by unfold chiPar betaPar; norm_num)
    linarith
  rw [hsplit]
  linarith

end GapB8

end

end Anderson3D.HeatExec
