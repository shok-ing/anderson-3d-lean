import Anderson3D.GapB5

/-!
# Part B, section 7c: the score stop `(P4)` cannot fire

Stop P4 of the concrete heat process (`checkP4` in `richStepNumFailCond`, evaluated on the
prospective post-query state `rMid = richStepMid ctx r c (ω c)`) is excluded off
`concreteBranchFail ctx a`.

1. **Deterministic score track on the prospective state** (`b7c_score_mid_le`): from
   `RichTraceInv.hScoreTrack`/`hCumScore` (GapB5), every surviving row of `rMid` has
   `m_i ≤ 3 l + l · ∑_{m ∈ [k₀, k]} L_i(m)` with `k₀` the last reset.
2. **Exact split of the normalized increments** (`b7c_scoreInc_sum_split`):
   `∑_{m<n} L_i(m) = Re M_n(i) + ∑_{m<n} (compensator + omitted late nearby primary reversals + extras)`,
   with `M_n(i)` the centered martingale of `concreteRawScore` (fail channel 6).
3. **Score stop** (`richRun_P4_of_not_fail`): off `concreteBranchFail ctx a` (so `|M_n(i)| < 1/10`
   for all `n ≤ N`) and under the explicit analytic input `P4CostBounds` (each of the three
   non-martingale prefix sums is at most `3/4` in absolute value; in fact each is
   `o(1)`, total `≤ 1/3`), `checkP4` holds on `rMid` at every active step.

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

section ScoreStopP4

variable {L : ℕ} [NeZero L] (ctx : HeatExecCtx L)

/-! ### 7c.1 Deterministic score track on the prospective state -/

/-- `safeRowScore` vanishes off the surviving rows `A₀ \ (B ∪ T_ext)`. -/
lemma b7c_safeRowScore_eq_zero_of_not_mem (T_ext : Finset (Torus3D L)) (y : Torus3D L → ℂ)
    (G : Matrix {w // w ∈ ctx.D.inp.Q} {w // w ∈ ctx.D.inp.Q} ℂ) (β α : ℝ)
    (i : {w // w ∈ ctx.D.inp.Q}) (hi : i.1 ∉ ctx.D.inp.A0 \ (ctx.D.inp.B ∪ T_ext)) :
    ctx.safeRowScore T_ext y G β α i = 0 := by
  classical
  unfold HeatExecCtx.safeRowScore; dsimp only
  split_ifs with hM hi'
  · exact absurd (Finset.mem_filter.mp hi').2 hi
  · rfl
  · rfl

/-- One-step identity: on a surviving row of `rMid`, `m_i(rMid) = m_i(r) + l · L_i(k)`. -/
lemma b7c_score_mid_eq (a : HeatBranchAddr ctx.M_init ctx.M_child ctx.J_max)
    (ω : {x // x ∈ ctx.D.extCoords} → Bool) {k : ℕ}
    (hact : (richRun ctx a k ω).status = .active) {c : {w // w ∈ ctx.D.extCoords}}
    (hc : (richRun ctx a k ω).nextPivot = some c) (i : {w // w ∈ ctx.D.inp.Q})
    (hi : i.1 ∈ ctx.D.inp.A0 \ (ctx.D.inp.B ∪ (richStepMid ctx (richRun ctx a k ω) c (ω c)).T_ext)) :
    ctx.safeRowScore (richStepMid ctx (richRun ctx a k ω) c (ω c)).T_ext
        (richStepMid ctx (richRun ctx a k ω) c (ω c)).yCur
        (richStepMid ctx (richRun ctx a k ω) c (ω c)).G_full
        (richStepMid ctx (richRun ctx a k ω) c (ω c)).beta
        ((richStepMid ctx (richRun ctx a k ω) c (ω c)).rho0 * (richStepMid ctx (richRun ctx a k ω) c (ω c)).tau) i =
      ctx.safeRowScore (richRun ctx a k ω).T_ext (richRun ctx a k ω).yCur (richRun ctx a k ω).G_full
        (richRun ctx a k ω).beta ((richRun ctx a k ω).rho0 * (richRun ctx a k ω).tau) i +
        ctx.l * activeScoreInc ctx a ω k i := by
  have hl_pos : 0 < ctx.l := Real.rpow_pos_of_pos ctx.D.inp.ht_pos _
  set r := richRun ctx a k ω with hr_def
  set rMid := richStepMid ctx r c (ω c) with hrMid_def
  have hsc : activeScoreInc ctx a ω k i =
      (ctx.safeRowScore rMid.T_ext rMid.yCur rMid.G_full r.beta (r.rho0 * r.tau) i -
       ctx.safeRowScore r.T_ext r.yCur r.G_full r.beta (r.rho0 * r.tau) i) / ctx.l := by
    unfold activeScoreInc; dsimp only; rw [← hr_def, ite_eq_left hact, hc]; dsimp only
    exact ite_eq_left hi
  rw [hsc, mul_div_cancel₀ _ hl_pos.ne']
  show ctx.safeRowScore rMid.T_ext rMid.yCur rMid.G_full r.beta (r.rho0 * r.tau) i = _
  ring

/-- **Score track on the prospective state** `rMid`: there is a reset time `k₀ ≤ k` with
`m_i(rMid) ≤ 3 l + l · ∑_{m ∈ [k₀, k]} L_i(m)` on every surviving row of `rMid`. -/
lemma b7c_score_mid_le (a : HeatBranchAddr ctx.M_init ctx.M_child ctx.J_max)
    (ω : {x // x ∈ ctx.D.extCoords} → Bool) {k : ℕ}
    (hact : (richRun ctx a k ω).status = .active) {c : {w // w ∈ ctx.D.extCoords}}
    (hc : (richRun ctx a k ω).nextPivot = some c) :
    ∃ k₀ ≤ k, ∀ i : {w // w ∈ ctx.D.inp.Q},
      i.1 ∈ ctx.D.inp.A0 \ (ctx.D.inp.B ∪ (richStepMid ctx (richRun ctx a k ω) c (ω c)).T_ext) →
      ctx.safeRowScore (richStepMid ctx (richRun ctx a k ω) c (ω c)).T_ext
          (richStepMid ctx (richRun ctx a k ω) c (ω c)).yCur
          (richStepMid ctx (richRun ctx a k ω) c (ω c)).G_full
          (richStepMid ctx (richRun ctx a k ω) c (ω c)).beta
          ((richStepMid ctx (richRun ctx a k ω) c (ω c)).rho0 * (richStepMid ctx (richRun ctx a k ω) c (ω c)).tau) i ≤
        3 * ctx.l + ctx.l * ∑ m ∈ Finset.Ico k₀ (k + 1), activeScoreInc ctx a ω m i := by
  have ht := richRun_traceInv ctx a ω k
  obtain ⟨k₀, hk₀, htr⟩ := ht.hScoreTrack hact
  refine ⟨k₀, hk₀, fun i hi => ?_⟩
  have hT'_eq : (richStepMid ctx (richRun ctx a k ω) c (ω c)).T_ext = insert c.1 (richRun ctx a k ω).T_ext :=
    Finset.image_insert _ _ _
  have hi_old : i.1 ∈ ctx.D.inp.A0 \ (ctx.D.inp.B ∪ (richRun ctx a k ω).T_ext) := by
    rw [hT'_eq] at hi; simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_insert] at hi ⊢
    exact ⟨hi.1, fun h => hi.2 (h.imp id Or.inr)⟩
  obtain ⟨hb0, hsc_old⟩ := htr i hi_old
  have hcum := ht.hCumScore i hi_old
  rw [b7c_score_mid_eq ctx a ω hact hc i hi]
  have hsplit : ∑ m ∈ Finset.Ico k₀ (k + 1), activeScoreInc ctx a ω m i =
      (∑ m ∈ Finset.range k, activeScoreInc ctx a ω m i - ∑ m ∈ Finset.range k₀, activeScoreInc ctx a ω m i) +
        activeScoreInc ctx a ω k i := by
    rw [Finset.sum_Ico_eq_sub _ (by omega : k₀ ≤ k + 1), Finset.sum_range_succ]; ring
  rw [hsplit, ← hcum, ← hb0, mul_add]
  linarith only [hsc_old]

/-- **Deterministic P4 criterion**: if every partial sum of `L_i` over a window `[k₀, k]` is at most `5`,
then `checkP4` holds on the prospective state `rMid`. -/
lemma b7c_checkP4_mid_of_window (a : HeatBranchAddr ctx.M_init ctx.M_child ctx.J_max)
    (ω : {x // x ∈ ctx.D.extCoords} → Bool) {k : ℕ}
    (hact : (richRun ctx a k ω).status = .active) {c : {w // w ∈ ctx.D.extCoords}}
    (hc : (richRun ctx a k ω).nextPivot = some c)
    (hwin : ∀ k₀ ≤ k, ∀ i : {w // w ∈ ctx.D.inp.Q},
      ∑ m ∈ Finset.Ico k₀ (k + 1), activeScoreInc ctx a ω m i ≤ 5) :
    ∀ i : {w // w ∈ ctx.D.inp.Q},
      ctx.safeRowScore (richStepMid ctx (richRun ctx a k ω) c (ω c)).T_ext
          (richStepMid ctx (richRun ctx a k ω) c (ω c)).yCur
          (richStepMid ctx (richRun ctx a k ω) c (ω c)).G_full
          (richStepMid ctx (richRun ctx a k ω) c (ω c)).beta
          ((richStepMid ctx (richRun ctx a k ω) c (ω c)).rho0 * (richStepMid ctx (richRun ctx a k ω) c (ω c)).tau) i ≤
        8 * ctx.l := by
  have hl_pos : 0 < ctx.l := Real.rpow_pos_of_pos ctx.D.inp.ht_pos _
  obtain ⟨k₀, hk₀, hle⟩ := b7c_score_mid_le ctx a ω hact hc
  intro i
  by_cases hi : i.1 ∈ ctx.D.inp.A0 \ (ctx.D.inp.B ∪ (richStepMid ctx (richRun ctx a k ω) c (ω c)).T_ext)
  · have h1 := hle i hi
    have h2 := mul_le_mul_of_nonneg_left (hwin k₀ hk₀ i) hl_pos.le
    linarith only [h1, h2]
  · rw [b7c_safeRowScore_eq_zero_of_not_mem ctx _ _ _ _ _ i hi]
    linarith only [hl_pos]

/-- Windows from prefixes: if all prefix sums `∑_{m<n} L_i(m)`, `n ≤ k + 1`, lie in `[-5/2, 5/2]`,
every window `[k₀, k]` sum is at most `5`. -/
lemma b7c_window_of_prefix (f : ℕ → ℝ) (k : ℕ)
    (hpre : ∀ n ≤ k + 1, |∑ m ∈ Finset.range n, f m| ≤ 5 / 2) :
    ∀ k₀ ≤ k, ∑ m ∈ Finset.Ico k₀ (k + 1), f m ≤ 5 := by
  intro k₀ hk₀
  rw [Finset.sum_Ico_eq_sub _ (by omega : k₀ ≤ k + 1)]
  have h1 := (abs_le.mp (hpre (k + 1) le_rfl)).2
  have h2 := (abs_le.mp (hpre k₀ (by omega))).1
  linarith only [h1, h2]

/-! ### 7c.2 Exact split of the normalized score increments -/

/-- Centered score martingale (fail channel 6) of row `i`, real part. -/
def b7cScoreMart (a : HeatBranchAddr ctx.M_init ctx.M_child ctx.J_max)
    (ω : {x // x ∈ ctx.D.extCoords} → Bool) (i : {w // w ∈ ctx.D.inp.Q}) (n : ℕ) : ℝ :=
  ((mkConcreteHeatProc ctx a).centeredMartVec ctx.P_ext
    (fun st s (_ : Unit) => concreteRawScore ctx a i st s) n ω ()).re

/-- Predictable compensator of the retained raw score increment at step `m` (real part). -/
def b7cScoreComp (a : HeatBranchAddr ctx.M_init ctx.M_child ctx.J_max)
    (ω : {x // x ∈ ctx.D.extCoords} → Bool) (i : {w // w ∈ ctx.D.inp.Q}) (m : ℕ) : ℝ :=
  ((mkConcreteHeatProc ctx a).stepMeanVec ctx.P_ext
    (fun st s (_ : Unit) => concreteRawScore ctx a i st s) ((mkConcreteHeatProc ctx a).run m ω) ()).re

/-- Whether step `m` is a primary step whose answered pivot is a late reversal within `2 t^{-χ}` of row `i`
(omitted from the martingale). -/
def b7cOmitAt (a : HeatBranchAddr ctx.M_init ctx.M_child ctx.J_max)
    (ω : {x // x ∈ ctx.D.extCoords} → Bool) (i : {w // w ∈ ctx.D.inp.Q}) (m : ℕ) : Bool :=
  match (richRun ctx a m ω).nextPivot with
  | none => false
  | some c => HeatBranchState.omitNearRev ctx.D i.1 c (ω c)

/-- Normalized score increment at an omitted primary late nearby reversal (zero otherwise). -/
def b7cScoreOmit (a : HeatBranchAddr ctx.M_init ctx.M_child ctx.J_max)
    (ω : {x // x ∈ ctx.D.extCoords} → Bool) (i : {w // w ∈ ctx.D.inp.Q}) (m : ℕ) : ℝ :=
  if (richRun ctx a m ω).isExtra = false ∧ b7cOmitAt ctx a ω i m = true then activeScoreInc ctx a ω m i else 0

/-- Normalized score increment at an extra (queue) step (zero otherwise). -/
def b7cScoreExtra (a : HeatBranchAddr ctx.M_init ctx.M_child ctx.J_max)
    (ω : {x // x ∈ ctx.D.extCoords} → Bool) (i : {w // w ∈ ctx.D.inp.Q}) (m : ℕ) : ℝ :=
  if (richRun ctx a m ω).isExtra = true then activeScoreInc ctx a ω m i else 0

/-- Real part of the raw retained score observable at step `m`. -/
def b7cScoreRaw (a : HeatBranchAddr ctx.M_init ctx.M_child ctx.J_max)
    (ω : {x // x ∈ ctx.D.extCoords} → Bool) (i : {w // w ∈ ctx.D.inp.Q}) (m : ℕ) : ℝ :=
  (match (mkConcreteHeatProc ctx a).nextCoord ((mkConcreteHeatProc ctx a).run m ω) with
   | none => 0
   | some c => concreteRawScore ctx a i ((mkConcreteHeatProc ctx a).run m ω) (ω c)).re

lemma b7c_mart_succ (a : HeatBranchAddr ctx.M_init ctx.M_child ctx.J_max)
    (ω : {x // x ∈ ctx.D.extCoords} → Bool) (i : {w // w ∈ ctx.D.inp.Q}) (m : ℕ) :
    b7cScoreMart ctx a ω i (m + 1) = b7cScoreMart ctx a ω i m + b7cScoreRaw ctx a ω i m - b7cScoreComp ctx a ω i m := by
  unfold b7cScoreMart b7cScoreRaw b7cScoreComp
  have h := congrArg (fun f : Unit → ℂ => (f ()).re)
    (AdaptiveQueryProcess.centeredMartVec_step_eq (mkConcreteHeatProc ctx a) ctx.P_ext
      (fun st s (_ : Unit) => concreteRawScore ctx a i st s) m ω)
  revert h
  unfold AdaptiveQueryProcess.stepMeanVec
  cases (mkConcreteHeatProc ctx a).nextCoord ((mkConcreteHeatProc ctx a).run m ω) with
  | none => intro h; dsimp only at h; simp only [Pi.sub_apply, Complex.sub_re, Pi.zero_apply, Complex.zero_re] at h ⊢; linarith
  | some c => intro h; dsimp only at h; simp only [Pi.sub_apply, Complex.sub_re] at h ⊢; linarith

lemma b7c_mid_T (r : RichHeatState ctx) (c : {w // w ∈ ctx.D.extCoords}) (s : Bool) :
    (richStepMid ctx r c s).T_ext = (insert c r.readSet).image Subtype.val := rfl

lemma b7c_mid_y (r : RichHeatState ctx) (c : {w // w ∈ ctx.D.extCoords}) (s : Bool) :
    (richStepMid ctx r c s).yCur = Function.update r.yCur c.1
      (((if s then heatTargetMag ctx.D.inp.lam ctx.D.inp.t_f else -heatTargetMag ctx.D.inp.lam ctx.D.inp.t_f : ℝ) : ℂ)) := rfl

lemma b7c_mid_G (r : RichHeatState ctx) (c : {w // w ∈ ctx.D.extCoords}) (s : Bool) :
    (richStepMid ctx r c s).G_full = heatUpdatedG r.G_full (extInQ ctx.D c)
      (heatXi ctx.D.inp.t (heatDelta (ctx.D.inp.b_ext c.1) ctx.D.inp.lam ctx.D.inp.t_f s) (ctx.D.inp.r_ext c.1)) := rfl

/-- Unfolded form of `activeScoreInc` at an active step with pivot `c`. -/
lemma b7c_activeScoreInc_eq (a : HeatBranchAddr ctx.M_init ctx.M_child ctx.J_max)
    (ω : {x // x ∈ ctx.D.extCoords} → Bool) {m : ℕ}
    (hact : (richRun ctx a m ω).status = .active) {c : {w // w ∈ ctx.D.extCoords}}
    (hc : (richRun ctx a m ω).nextPivot = some c) (i : {w // w ∈ ctx.D.inp.Q}) :
    activeScoreInc ctx a ω m i =
      if i.1 ∈ ctx.D.inp.A0 \ (ctx.D.inp.B ∪ (insert c (richRun ctx a m ω).readSet).image Subtype.val) then
        (ctx.safeRowScore ((insert c (richRun ctx a m ω).readSet).image Subtype.val)
            (Function.update (richRun ctx a m ω).yCur c.1
              (((if ω c then heatTargetMag ctx.D.inp.lam ctx.D.inp.t_f else -heatTargetMag ctx.D.inp.lam ctx.D.inp.t_f : ℝ) : ℂ)))
            (heatUpdatedG (richRun ctx a m ω).G_full (extInQ ctx.D c)
              (heatXi ctx.D.inp.t (heatDelta (ctx.D.inp.b_ext c.1) ctx.D.inp.lam ctx.D.inp.t_f (ω c)) (ctx.D.inp.r_ext c.1)))
            (richRun ctx a m ω).beta ((richRun ctx a m ω).rho0 * (richRun ctx a m ω).tau) i -
          ctx.safeRowScore (richRun ctx a m ω).T_ext (richRun ctx a m ω).yCur (richRun ctx a m ω).G_full
            (richRun ctx a m ω).beta ((richRun ctx a m ω).rho0 * (richRun ctx a m ω).tau) i) / ctx.l
      else 0 := by
  unfold activeScoreInc; dsimp only; rw [ite_eq_left hact, hc]; dsimp only
  rw [b7c_mid_T, b7c_mid_y, b7c_mid_G]

/-- Per-step split: `L_i(m) = raw_i(m) + omit_i(m) + extra_i(m)`. -/
lemma b7c_scoreInc_step_split (a : HeatBranchAddr ctx.M_init ctx.M_child ctx.J_max)
    (ω : {x // x ∈ ctx.D.extCoords} → Bool) (i : {w // w ∈ ctx.D.inp.Q}) (m : ℕ) :
    activeScoreInc ctx a ω m i =
      b7cScoreRaw ctx a ω i m + b7cScoreOmit ctx a ω i m + b7cScoreExtra ctx a ω i m := by
  classical
  have hnc := concreteProc_nextCoord_eq ctx a m ω
  by_cases hact : (richRun ctx a m ω).status = .active
  · cases hnp : (richRun ctx a m ω).nextPivot with
    | none =>
      have h0 : activeScoreInc ctx a ω m i = 0 := by
        unfold activeScoreInc; dsimp only; rw [ite_eq_left hact, hnp]
      rw [ite_eq_left hact, hnp] at hnc
      unfold b7cScoreRaw b7cScoreOmit b7cScoreExtra; rw [hnc, h0]; simp
    | some c =>
      rw [ite_eq_left hact, hnp] at hnc
      have hnc' : (mkConcreteHeatProc ctx a).nextCoord (projBranchState ctx (richRun ctx a m ω)) = some c := by
        rw [← concreteProc_run_eq_proj]; exact hnc
      have hrec := recoverRich_proj_eq ctx a m ω hact
      unfold b7cScoreRaw b7cScoreOmit b7cScoreExtra b7cOmitAt
      rw [hnc, hnp]; dsimp only
      rw [concreteProc_run_eq_proj ctx a m ω]
      unfold concreteRawScore
      have hst : (projBranchState ctx (richRun ctx a m ω)).status = .active := hact
      have hie : (projBranchState ctx (richRun ctx a m ω)).isExtra = (richRun ctx a m ω).isExtra := rfl
      rw [hie, hrec]
      cases hex : (richRun ctx a m ω).isExtra with
      | true => simp
      | false =>
        rw [ite_eq_left (show (projBranchState ctx (richRun ctx a m ω)).status = .active ∧ false = false from ⟨hst, rfl⟩), hnc']
        dsimp only
        by_cases hom : HeatBranchState.omitNearRev ctx.D i.1 c (ω c) = true
        · simp [hom]
        · have hom' : HeatBranchState.omitNearRev ctx.D i.1 c (ω c) = false := by simpa using hom
          simp only [hom', Bool.false_eq_true, and_false, ite_false, add_zero, true_and]
          rw [b7c_activeScoreInc_eq ctx a ω hact hnp i]
          split_ifs <;> simp
  · have h0 : activeScoreInc ctx a ω m i = 0 := by
      unfold activeScoreInc; dsimp only; rw [ite_eq_right hact]
    rw [ite_eq_right hact] at hnc
    unfold b7cScoreRaw b7cScoreOmit b7cScoreExtra; rw [hnc, h0]; simp

/-- **Exact prefix split**: `∑_{m<n} L_i(m) = Re M_n(i) + ∑_{m<n} (comp + omit + extra)`. -/
lemma b7c_scoreInc_sum_split (a : HeatBranchAddr ctx.M_init ctx.M_child ctx.J_max)
    (ω : {x // x ∈ ctx.D.extCoords} → Bool) (i : {w // w ∈ ctx.D.inp.Q}) (n : ℕ) :
    ∑ m ∈ Finset.range n, activeScoreInc ctx a ω m i =
      b7cScoreMart ctx a ω i n + ∑ m ∈ Finset.range n, b7cScoreComp ctx a ω i m +
        ∑ m ∈ Finset.range n, b7cScoreOmit ctx a ω i m + ∑ m ∈ Finset.range n, b7cScoreExtra ctx a ω i m := by
  induction n with
  | zero => simp [b7cScoreMart, AdaptiveQueryProcess.centeredMartVec]
  | succ n ih =>
    simp only [Finset.sum_range_succ]
    rw [ih, b7c_mart_succ ctx a ω i n, b7c_scoreInc_step_split ctx a ω i n]
    ring

/-! ### 7c.3 The score stop P4 cannot fire -/

/-- **Analytic input for the score stop**, stated pathwise on prefixes `n ≤ N`
for every row `i`:
* `hcomp`: the summed predictable compensator of the retained increments (which is `o(1)`),
* `homit`: the omitted primary late reversals within `2 t^{-χ}` of `i` (nearby reversals cost
  `C_A (B₀+1)(λ + l/t)` in total),
* `hextra`: all extra steps (nearby/far extra reversals and nonreversing extras, total
  `C_A(B₀+1)(λ+l/t) + C(t^{-10^{-9}}+1)(t^{10^{-8}}+l/t) + C(t^{-.005}+1)(√t + l/√t)`),
each bounded by `3/4` in absolute value (proved in `GapB9a`). -/
structure P4CostBounds (a : HeatBranchAddr ctx.M_init ctx.M_child ctx.J_max)
    (ω : {x // x ∈ ctx.D.extCoords} → Bool) : Prop where
  hcomp : ∀ i : {w // w ∈ ctx.D.inp.Q}, ∀ n ≤ ctx.N, |∑ m ∈ Finset.range n, b7cScoreComp ctx a ω i m| ≤ 3 / 4
  homit : ∀ i : {w // w ∈ ctx.D.inp.Q}, ∀ n ≤ ctx.N, |∑ m ∈ Finset.range n, b7cScoreOmit ctx a ω i m| ≤ 3 / 4
  hextra : ∀ i : {w // w ∈ ctx.D.inp.Q}, ∀ n ≤ ctx.N, |∑ m ∈ Finset.range n, b7cScoreExtra ctx a ω i m| ≤ 3 / 4

/-- Prefix bound `|∑_{m<n} L_i(m)| ≤ 5/2` for `n ≤ N`, off `concreteBranchFail` and under `P4CostBounds`. -/
lemma b7c_prefix_le_of_not_fail (a : HeatBranchAddr ctx.M_init ctx.M_child ctx.J_max)
    {ω : {x // x ∈ ctx.D.extCoords} → Bool} (hω : ω ∉ concreteBranchFail ctx a)
    (hcost : P4CostBounds ctx a ω) (i : {w // w ∈ ctx.D.inp.Q}) {n : ℕ} (hn : n ≤ ctx.N) :
    |∑ m ∈ Finset.range n, activeScoreInc ctx a ω m i| ≤ 5 / 2 := by
  have hM := (not_mem_concreteBranchFail_unpack ctx a hω).2.2.2.2.2.2.2.1 i n hn
  have hMre : |b7cScoreMart ctx a ω i n| ≤ 1 / 10 := by
    unfold b7cScoreMart
    exact (Complex.abs_re_le_norm _).trans hM.le
  rw [b7c_scoreInc_sum_split ctx a ω i n]
  have h1 := hcost.hcomp i n hn; have h2 := hcost.homit i n hn; have h3 := hcost.hextra i n hn
  have := abs_add_le (b7cScoreMart ctx a ω i n + ∑ m ∈ Finset.range n, b7cScoreComp ctx a ω i m +
      ∑ m ∈ Finset.range n, b7cScoreOmit ctx a ω i m) (∑ m ∈ Finset.range n, b7cScoreExtra ctx a ω i m)
  have := abs_add_le (b7cScoreMart ctx a ω i n + ∑ m ∈ Finset.range n, b7cScoreComp ctx a ω i m)
      (∑ m ∈ Finset.range n, b7cScoreOmit ctx a ω i m)
  have := abs_add_le (b7cScoreMart ctx a ω i n) (∑ m ∈ Finset.range n, b7cScoreComp ctx a ω i m)
  linarith

/-- **Stop P4 cannot fire**: off `concreteBranchFail ctx a` and under the analytic
input `P4CostBounds`, at every active step `k` with pivot `c`, every row score of the prospective
state `rMid = richStepMid ctx r c (ω c)` is at most `8 l`, i.e. `checkP4` holds on `rMid`. -/
theorem richRun_P4_of_not_fail (a : HeatBranchAddr ctx.M_init ctx.M_child ctx.J_max)
    {ω : {x // x ∈ ctx.D.extCoords} → Bool} (hω : ω ∉ concreteBranchFail ctx a)
    (hcost : P4CostBounds ctx a ω) {k : ℕ}
    (hact : (richRun ctx a k ω).status = .active) {c : {w // w ∈ ctx.D.extCoords}}
    (hc : (richRun ctx a k ω).nextPivot = some c) :
    (∀ i : {w // w ∈ ctx.D.inp.Q},
      ctx.safeRowScore (richStepMid ctx (richRun ctx a k ω) c (ω c)).T_ext
          (richStepMid ctx (richRun ctx a k ω) c (ω c)).yCur
          (richStepMid ctx (richRun ctx a k ω) c (ω c)).G_full
          (richStepMid ctx (richRun ctx a k ω) c (ω c)).beta
          ((richStepMid ctx (richRun ctx a k ω) c (ω c)).rho0 * (richStepMid ctx (richRun ctx a k ω) c (ω c)).tau) i ≤
        8 * ctx.l) ∧
    checkP4 ctx (richStepMid ctx (richRun ctx a k ω) c (ω c)).T_ext
        (richStepMid ctx (richRun ctx a k ω) c (ω c)).yCur
        (richStepMid ctx (richRun ctx a k ω) c (ω c)).G_full
        (richStepMid ctx (richRun ctx a k ω) c (ω c)).beta
        ((richStepMid ctx (richRun ctx a k ω) c (ω c)).rho0 * (richStepMid ctx (richRun ctx a k ω) c (ω c)).tau) = true := by
  classical
  have hcard : (richRun ctx a k ω).readSet.card = k := ((richRun_basic ctx a k ω).2.1 hact).1
  have hkN : k < ctx.N := hcard ▸ ((richRun_invariant ctx a k ω).hcnts hact).1
  have hwin : ∀ k₀ ≤ k, ∀ i : {w // w ∈ ctx.D.inp.Q},
      ∑ m ∈ Finset.Ico k₀ (k + 1), activeScoreInc ctx a ω m i ≤ 5 := fun k₀ hk₀ i =>
    b7c_window_of_prefix (fun m => activeScoreInc ctx a ω m i) k
      (fun n hn => b7c_prefix_le_of_not_fail ctx a hω hcost i (by omega)) k₀ hk₀
  have hall := b7c_checkP4_mid_of_window ctx a ω hact hc hwin
  refine ⟨hall, ?_⟩
  unfold checkP4
  exact decide_eq_true hall

end ScoreStopP4

end

end Anderson3D.HeatExec
