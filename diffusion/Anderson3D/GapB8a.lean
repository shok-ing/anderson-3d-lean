import Anderson3D.GapB8

/-!
# Part B, section 8a: Stop P1 never fires off `concreteBranchFail`

`richRun_P1_of_not_fail`: on every state of the concrete run up to time `N` that is neither dead nor
ended by the spatial stop, the live pair cap `(P1)` holds strictly.  `.numFail` states store the
prospective matrix, so this covers both the mid-step check and the child-checkpoint check.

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

section GapB8a

variable {L : ℕ} [NeZero L] (ctx : HeatExecCtx L)

/-- The pair envelope is dominated by the two row envelopes. -/
lemma b8a_stepBound_le (a : HeatBranchAddr ctx.M_init ctx.M_child ctx.J_max)
    (ω : {x // x ∈ ctx.D.extCoords} → Bool) (i j : {w // w ∈ ctx.D.inp.Q}) (m : ℕ) :
    b7StepBound ctx a ω i j m ≤
      8 * ctx.D.inp.A_bound * (b8RowEnv ctx a ω i m + b8RowEnv ctx a ω j m) := by
  have hA := ctx.D.inp.hA_ge1
  have hprim : (if (richRun ctx a m ω).status = HeatStopStatus.active ∧ (richRun ctx a m ω).isExtra = false then
      heC1 ctx.D.C_in * (4 * ctx.D.inp.A_bound) *
        (Real.sqrt ctx.D.inp.t * (b8U ctx a ω m + ctx.D.inp.t) * b8L ctx a ω i m +
         Real.sqrt ctx.D.inp.t * (b8U ctx a ω m + ctx.D.inp.t) * b8L ctx a ω j m)
    else 0) = heC1 ctx.D.C_in * (4 * ctx.D.inp.A_bound) * (b8Prim ctx a ω i m + b8Prim ctx a ω j m) := by
    unfold b8Prim; split_ifs <;> ring
  have heq : b7StepBound ctx a ω i j m =
      heC1 ctx.D.C_in * (4 * ctx.D.inp.A_bound) * (b8Prim ctx a ω i m + b8Prim ctx a ω j m) +
      b8Late ctx * (16 * ctx.D.inp.A_bound ^ 2 * heCpt ctx.D.C_in * (ctx.D.inp.t / ctx.D.inp.lam)) *
        (b8NP ctx a ω i m + b8NP ctx a ω j m) +
      b8Late ctx * (16 * ctx.D.inp.A_bound ^ 2 * heCpt ctx.D.C_in * ctx.D.inp.lam) *
        (b8NR ctx a ω i m + b8NR ctx a ω j m) +
      16 * ctx.D.inp.A_bound ^ 2 * heCpt ctx.D.C_in * Real.sqrt ctx.D.inp.t * b8Ex ctx a ω m +
      16 * ctx.D.inp.A_bound ^ 2 * heCpt ctx.D.C_in * ctx.D.inp.t ^ (chiPar * betaPar) * b8ExRev ctx a ω m := by
    rw [← hprim]; rfl
  have hC1 : 0 < heC1 ctx.D.C_in := (heConsts_pos ctx.D.hcD_pos ctx.D.hCin_ge1 hA).2.1
  have hCpt : 0 < heCpt ctx.D.C_in := (heConsts_pos ctx.D.hcD_pos ctx.D.hCin_ge1 hA).1
  have ht0 := ctx.D.inp.ht_pos
  have hU : 0 ≤ b8U ctx a ω m := by unfold b8U; split <;> positivity
  have hL : ∀ u, 0 ≤ b8L ctx a ω u m := fun u => by unfold b8L; split <;> positivity
  have hP : ∀ u, 0 ≤ b8Prim ctx a ω u m := fun u => by
    have := hL u
    unfold b8Prim; split_ifs <;> positivity
  have hEx : 0 ≤ b8Ex ctx a ω m := by unfold b8Ex; split_ifs <;> norm_num
  have hER : 0 ≤ b8ExRev ctx a ω m := by
    unfold b8ExRev; split_ifs
    · split
      · exact le_rfl
      · split_ifs <;> norm_num
    · exact le_rfl
  rw [heq]; unfold b8RowEnv; dsimp only
  have h1 : 0 ≤ ctx.D.inp.A_bound * heC1 ctx.D.C_in * (b8Prim ctx a ω i m + b8Prim ctx a ω j m) := by
    have := hP i; have := hP j; positivity
  have h2 : 0 ≤ ctx.D.inp.A_bound ^ 2 * heCpt ctx.D.C_in * Real.sqrt ctx.D.inp.t * b8Ex ctx a ω m := by positivity
  have h3 : 0 ≤ ctx.D.inp.A_bound ^ 2 * heCpt ctx.D.C_in * ctx.D.inp.t ^ (chiPar * betaPar) * b8ExRev ctx a ω m := by
    positivity
  linarith

/-- Weighted telescoped increments are martingale plus remainder; both are small. -/
lemma b8a_weighted_sum_le (a : HeatBranchAddr ctx.M_init ctx.M_child ctx.J_max)
    {ω : {x // x ∈ ctx.D.extCoords} → Bool} (hω : ω ∉ concreteBranchFail ctx a) {n : ℕ} (hn : n ≤ ctx.N)
    (hns : (richRun ctx a n ω).status ≠ .spatialFail)
    {i j : {w // w ∈ ctx.D.inp.Q}} (hi : i.1 ∈ heatNearSet ctx.D.inp) (hj : j.1 ∈ heatNearSet ctx.D.inp) :
    (1 + (torusL1Dist L i.1 j.1 : ℝ)) ^ betaPar * ‖∑ m ∈ Finset.range n, activeGInc ctx a ω m i j‖ ≤
      1 / 100 + ctx.D.inp.A_bound / 16 := by
  have hA := ctx.D.inp.hA_ge1
  have hw0 : 0 ≤ (1 + (torusL1Dist L i.1 j.1 : ℝ)) ^ betaPar := Real.rpow_nonneg (by positivity) _
  have hmart := ((not_mem_concreteBranchFail_unpack ctx a hω).2.2.2.2.2.1 i j n hn).le
  rw [b7_mart_eq_sum] at hmart
  have ht1 : ctx.D.inp.t ^ (sPar / 2) ≤ 1 :=
    Real.rpow_le_one ctx.D.inp.ht_pos.le ctx.ht1 (by unfold sPar; norm_num)
  have heq : (((1 + (torusL1Dist L i.1 j.1 : ℝ)) ^ betaPar : ℝ) : ℂ) *
      ∑ m ∈ Finset.range n, activeGInc ctx a ω m i j =
      ∑ m ∈ Finset.range n, b7MartInc ctx a ω i j m + ∑ m ∈ Finset.range n, b7Y ctx a ω i j m := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun m _ => by unfold b7Y; ring
  have hY : ‖∑ m ∈ Finset.range n, b7Y ctx a ω i j m‖ ≤ ctx.D.inp.A_bound / 16 := by
    calc ‖∑ m ∈ Finset.range n, b7Y ctx a ω i j m‖
        ≤ ∑ m ∈ Finset.range n, 8 * ctx.D.inp.A_bound * (b8RowEnv ctx a ω i m + b8RowEnv ctx a ω j m) :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ =>
            (b7_Y_le ctx a ω hi hj m).trans (b8a_stepBound_le ctx a ω i j m))
      _ = 8 * ctx.D.inp.A_bound * (∑ m ∈ Finset.range n, b8RowEnv ctx a ω i m +
            ∑ m ∈ Finset.range n, b8RowEnv ctx a ω j m) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib]
      _ ≤ 8 * ctx.D.inp.A_bound * (1 / 256 + 1 / 256) :=
          mul_le_mul_of_nonneg_left (add_le_add (b8_rowEnv_sum_le ctx a hω hn hns hi)
            (b8_rowEnv_sum_le ctx a hω hn hns hj)) (by positivity)
      _ = _ := by ring
  have hnorm : (1 + (torusL1Dist L i.1 j.1 : ℝ)) ^ betaPar * ‖∑ m ∈ Finset.range n, activeGInc ctx a ω m i j‖ =
      ‖(((1 + (torusL1Dist L i.1 j.1 : ℝ)) ^ betaPar : ℝ) : ℂ) * ∑ m ∈ Finset.range n, activeGInc ctx a ω m i j‖ := by
    rw [norm_mul, Complex.norm_of_nonneg hw0]
  rw [hnorm, heq]
  refine (norm_add_le _ _).trans ?_
  linarith

/-- The weighted checkpoint-transfer error is negligible. -/
lemma b8a_tel_err_absorb {lev : ℕ} (hlev : lev < ctx.J_max) (i j : {w // w ∈ ctx.D.inp.Q}) :
    (1 + (torusL1Dist L i.1 j.1 : ℝ)) ^ betaPar * ((lev : ℝ) * ctx.D.inp.t ^ (5500 : ℕ)) ≤ 1 / 4 := by
  have ht0 := ctx.D.inp.ht_pos; have ht1 := ctx.ht1
  have htq : ctx.D.inp.t ≤ 1 / 4 := ctx.ht_ok.2.2.1.trans (min_le_left _ _)
  have hge1 : (1 : ℝ) ≤ 1 + (torusL1Dist L i.1 j.1 : ℝ) := by
    linarith [Nat.cast_nonneg (α := ℝ) (torusL1Dist L i.1 j.1)]
  have hw : (1 + (torusL1Dist L i.1 j.1 : ℝ)) ^ betaPar ≤ 1 + ctx.D.inp.t ^ (-10 : ℝ) := by
    have h1 := Real.rpow_le_rpow_of_exponent_le hge1 (show betaPar ≤ 1 by unfold betaPar; norm_num)
    rw [Real.rpow_one] at h1
    linarith [ctx.D.hQ_diam i.1 i.2 j.1 j.2]
  have h10 : (1 : ℝ) ≤ ctx.D.inp.t ^ (-10 : ℝ) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos ht0 ht1 (by norm_num)
  have hlevR : (lev : ℝ) ≤ 10 / ctx.D.inp.t := (Nat.cast_le.mpr hlev.le).trans (he5_Jmax_le ctx)
  have hprod : 2 * ctx.D.inp.t ^ (-10 : ℝ) * ((10 / ctx.D.inp.t) * ctx.D.inp.t ^ (5500 : ℕ)) =
      20 * ctx.D.inp.t ^ (5489 : ℕ) := by
    have e1 : ctx.D.inp.t ^ (5500 : ℕ) = ctx.D.inp.t ^ (10 : ℕ) * ctx.D.inp.t * ctx.D.inp.t ^ (5489 : ℕ) := by
      rw [← pow_succ, ← pow_add]
    have e2 : ctx.D.inp.t ^ (-10 : ℝ) * ctx.D.inp.t ^ (10 : ℕ) = 1 := by
      rw [← Real.rpow_natCast, ← Real.rpow_add ht0]; norm_num
    rw [e1]
    calc _ = 20 * (ctx.D.inp.t ^ (-10 : ℝ) * ctx.D.inp.t ^ (10 : ℕ)) *
          (ctx.D.inp.t ^ (5489 : ℕ) * (ctx.D.inp.t / ctx.D.inp.t)) := by ring
      _ = _ := by rw [e2, div_self ht0.ne']; ring
  have hsmall : ctx.D.inp.t ^ (5489 : ℕ) ≤ (1 / 4 : ℝ) ^ (4 : ℕ) :=
    (pow_le_pow_of_le_one ht0.le ht1 (by norm_num)).trans (pow_le_pow_left₀ ht0.le htq 4)
  calc _ ≤ 2 * ctx.D.inp.t ^ (-10 : ℝ) * ((10 / ctx.D.inp.t) * ctx.D.inp.t ^ (5500 : ℕ)) :=
        mul_le_mul (hw.trans (by linarith)) (mul_le_mul_of_nonneg_right hlevR (by positivity))
          (by positivity) (by positivity)
    _ = 20 * ctx.D.inp.t ^ (5489 : ℕ) := hprod
    _ ≤ 20 * (1 / 4 : ℝ) ^ (4 : ℕ) := by linarith
    _ ≤ 1 / 4 := by norm_num

/-- **Stop P1 never fires off the fail event.** -/
theorem richRun_P1_of_not_fail (a : HeatBranchAddr ctx.M_init ctx.M_child ctx.J_max)
    {ω : {x // x ∈ ctx.D.extCoords} → Bool} (hω : ω ∉ concreteBranchFail ctx a) {k : ℕ} (hk : k ≤ ctx.N)
    (hnd : (richRun ctx a k ω).status ≠ .deadBranch) (hns : (richRun ctx a k ω).status ≠ .spatialFail) :
    ∀ i j : {w // w ∈ ctx.D.inp.Q}, i.1 ∈ heatNearSet ctx.D.inp → j.1 ∈ heatNearSet ctx.D.inp →
      (1 + (torusL1Dist L i.1 j.1 : ℝ)) ^ betaPar * ‖(richRun ctx a k ω).G_full i j‖ <
        15 / 16 * (2 * ctx.D.inp.A_bound) := by
  intro i j hi hj
  have hA := ctx.D.inp.hA_ge1
  have hw0 : 0 ≤ (1 + (torusL1Dist L i.1 j.1 : ℝ)) ^ betaPar := Real.rpow_nonneg (by positivity) _
  have htel := (richRun_traceInv ctx a ω k).hG_tel hnd i j (Finset.mem_filter.mp hi).1 (Finset.mem_filter.mp hj).1
  have h0 := ctx.D.hG0_spatial _ (b7b_initMid_mem ctx a ω k hnd) i.1 hi j.1 hj
  have hsum := b8a_weighted_sum_le ctx a hω hk hns hi hj
  have herr := b8a_tel_err_absorb ctx (richRun_invariant ctx a k ω).hlev_lt i j
  set r := richRun ctx a k ω
  set S := ∑ m ∈ Finset.range k, activeGInc ctx a ω m i j
  set G0 := (cutSchrodingerMat L ctx.D.inp.Q ctx.D.inp.y0 ((r.initLo + r.initHi) / 2))⁻¹ with hG0
  have h0' : (1 + (torusL1Dist L i.1 j.1 : ℝ)) ^ betaPar * ‖G0 i j‖ ≤ ctx.D.inp.A_bound := h0
  have htri : ‖r.G_full i j‖ ≤ ‖G0 i j‖ + ‖S‖ + (r.level : ℝ) * ctx.D.inp.t ^ (5500 : ℕ) := by
    have e : r.G_full i j = (G0 i j + S) + ((r.G_full i j - G0 i j) - S) := by ring
    rw [e]
    exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) htel)
  have h1 := mul_le_mul_of_nonneg_left htri hw0
  rw [mul_add, mul_add] at h1
  linarith

/-- `checkP1` returns `true` on every such state. -/
theorem richRun_checkP1_of_not_fail (a : HeatBranchAddr ctx.M_init ctx.M_child ctx.J_max)
    {ω : {x // x ∈ ctx.D.extCoords} → Bool} (hω : ω ∉ concreteBranchFail ctx a) {k : ℕ} (hk : k ≤ ctx.N)
    (hnd : (richRun ctx a k ω).status ≠ .deadBranch) (hns : (richRun ctx a k ω).status ≠ .spatialFail) :
    checkP1 ctx (richRun ctx a k ω).G_full = true := by
  unfold checkP1
  exact decide_eq_true fun i j hi hj => (richRun_P1_of_not_fail ctx a hω hk hnd hns i j hi hj).le.trans
    (mul_le_mul_of_nonneg_right ctx.D.inp.κ.lo (by have := ctx.D.inp.hA_ge1; positivity))

end GapB8a

end

end Anderson3D.HeatExec
