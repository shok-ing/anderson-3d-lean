import Anderson3D.GapBIn6
import Anderson3D.GapB9c

/-!
# Part B inputs, section 11: rows and pairs of surviving sites

The stops only need the row envelope `b8RowEnv` to be small; there the omitted nearby reversals enter
with their full size `λ`. For the bounds (2) one uses that a row which survives a completed branch is
farther than `t^{-u}` from every reversal, so that each such jump gains `t^{u β}`.

* `FarRev ctx a ω n u` : in the late regime `u` is farther than `t^{-u}` from every reversal before `n`.
* `farRev_of_completed`: true for every unread exterior site of a completed state.
* `kappa_live_le_envS`, `pairY_le_envS` : for such rows the non-martingale part of a row step and of a
  weighted pair step is at most the refined envelope `envS` (summed in `GapBIn12`).
-/

namespace Anderson3D.GapBIn

open scoped BigOperators ENNReal NNReal Matrix ComplexOrder
open Set
open Anderson3D
open Anderson3D.AdaptiveHeat
open Anderson3D.HeatScores
open Anderson3D.HeatDynamics
open Anderson3D.HeatExec
open Anderson3D.ResetGeom
open AndersonTools
open AndersonTools.Freedman
open AndersonTools.Replay
open AndersonTools.Traces

noncomputable section

variable {L : ℕ} [NeZero L] (ctx : HeatExecCtx L)

/-- In the late regime, `u` is farther than `t^{-u}` from every reversal before step `n`. -/
def FarRev (a : HeatBranchAddr ctx.M_init ctx.M_child ctx.J_max)
    (ω : {x // x ∈ ctx.D.extCoords} → Bool) (n : ℕ) (u : Torus3D L) : Prop :=
  ctx.D.inp.t ^ aPar < ctx.D.inp.lam → ∀ m < n, (richRun ctx a m ω).status = .active →
    ∀ c, (richRun ctx a m ω).nextPivot = some c → heatIsReversal (ctx.D.inp.b_ext c.1) (ω c) = true →
      ctx.D.inp.t ^ (-uPar) < (torusL1Dist L u c.1 : ℝ)

/-- A reversing pivot is one of the later reversal centers. -/
lemma mem_revCenters {a : HeatBranchAddr ctx.M_init ctx.M_child ctx.J_max}
    {ω : {x // x ∈ ctx.D.extCoords} → Bool} {m : ℕ} (hact : (richRun ctx a m ω).status = .active)
    {c : {w // w ∈ ctx.D.extCoords}} (hc : (richRun ctx a m ω).nextPivot = some c)
    (hr : heatIsReversal (ctx.D.inp.b_ext c.1) (ω c) = true) {n : ℕ} (hmn : m < n) :
    c ∈ (richRun ctx a n ω).revCenters := by
  induction n, hmn using Nat.le_induction with
  | base =>
    dsimp only [richRun]; rw [ite_eq_left hact, hc]; dsimp only
    rw [b9_richStepWith_revCenters]
    change c ∈ if heatIsReversal (ctx.D.inp.b_ext c.1) (ω c) = true then _ else _
    rw [ite_eq_left hr]; exact Finset.mem_insert_self _ _
  | succ k _ ih =>
    dsimp only [richRun]; split_ifs with ha
    · cases hnp : (richRun ctx a k ω).nextPivot with
      | none => exact ih
      | some d =>
        dsimp only; rw [b9_richStepWith_revCenters]
        change c ∈ if heatIsReversal (ctx.D.inp.b_ext d.1) (ω d) = true then _ else _
        split_ifs
        · exact Finset.mem_insert_of_mem ih
        · exact ih
    · exact ih

lemma farRev_of_completed {a : HeatBranchAddr ctx.M_init ctx.M_child ctx.J_max}
    {ω : {x // x ∈ ctx.D.extCoords} → Bool} {n : ℕ} (hcomp : (richRun ctx a n ω).status = .completed)
    {x : {w // w ∈ ctx.D.extCoords}} (hx : x ∉ (richRun ctx a n ω).readSet) :
    FarRev ctx a ω n x.1 := fun hlate _ hm hact _ hc hr =>
  richRun_completed_survivor_far_from_revs ctx a ω n hcomp hlate hx (mem_revCenters ctx hact hc hr hm)

/-! ## The refined envelope -/

/-- Row envelope of a site far from all reversals. -/
def envS (a : HeatBranchAddr ctx.M_init ctx.M_child ctx.J_max)
    (ω : {x // x ∈ ctx.D.extCoords} → Bool) (u : {w // w ∈ ctx.D.inp.Q}) (m : ℕ) : ℝ :=
  let K2 : ℝ := 2 * ctx.D.inp.A_bound * heCpt ctx.D.C_in
  heC1 ctx.D.C_in * b8Prim ctx a ω u m +
  K2 * (b8Late ctx * (ctx.D.inp.t / ctx.D.inp.lam)) * b8NP ctx a ω u m +
  3 * K2 * (b8Late ctx * ctx.D.inp.lam * ctx.D.inp.t ^ (uPar * betaPar)) * b8NR ctx a ω u m +
  K2 * Real.sqrt ctx.D.inp.t * b8Ex ctx a ω m +
  K2 * ctx.D.inp.t ^ (chiPar * betaPar) * b8ExRev ctx a ω m

lemma b8L_nonneg (a : HeatBranchAddr ctx.M_init ctx.M_child ctx.J_max)
    (ω : {x // x ∈ ctx.D.extCoords} → Bool) (u : {w // w ∈ ctx.D.inp.Q}) (m : ℕ) : 0 ≤ b8L ctx a ω u m := by
  unfold b8L; split
  · exact le_rfl
  · exact norm_nonneg _

lemma b8U_nonneg (a : HeatBranchAddr ctx.M_init ctx.M_child ctx.J_max)
    (ω : {x // x ∈ ctx.D.extCoords} → Bool) (m : ℕ) : 0 ≤ b8U ctx a ω m := by
  unfold b8U; split
  · exact le_rfl
  · exact norm_nonneg _

lemma b8NR_nonneg (a : HeatBranchAddr ctx.M_init ctx.M_child ctx.J_max)
    (ω : {x // x ∈ ctx.D.extCoords} → Bool) (u : {w // w ∈ ctx.D.inp.Q}) (m : ℕ) : 0 ≤ b8NR ctx a ω u m := by
  unfold b8NR; split_ifs <;> norm_num

/-- The parts of the refined envelope without nearby reversals are nonnegative. -/
lemma envS_parts (a : HeatBranchAddr ctx.M_init ctx.M_child ctx.J_max)
    (ω : {x // x ∈ ctx.D.extCoords} → Bool) (u : {w // w ∈ ctx.D.inp.Q}) (m : ℕ) :
    0 ≤ heC1 ctx.D.C_in * b8Prim ctx a ω u m +
      2 * ctx.D.inp.A_bound * heCpt ctx.D.C_in * (b8Late ctx * (ctx.D.inp.t / ctx.D.inp.lam)) * b8NP ctx a ω u m +
      2 * ctx.D.inp.A_bound * heCpt ctx.D.C_in * Real.sqrt ctx.D.inp.t * b8Ex ctx a ω m +
      2 * ctx.D.inp.A_bound * heCpt ctx.D.C_in * ctx.D.inp.t ^ (chiPar * betaPar) * b8ExRev ctx a ω m := by
  have ht0 := ctx.D.inp.ht_pos; have hA := ctx.D.inp.hA_ge1
  have hCpt : 0 < heCpt ctx.D.C_in := (heConsts_pos ctx.D.hcD_pos ctx.D.hCin_ge1 hA).1
  have hC1 : 0 < heC1 ctx.D.C_in := (heConsts_pos ctx.D.hcD_pos ctx.D.hCin_ge1 hA).2.1
  have hlam0 := ctx.D.hlam_pos
  have hNP0 : 0 ≤ b8NP ctx a ω u m := by unfold b8NP; split_ifs <;> norm_num
  have hEx0 : 0 ≤ b8Ex ctx a ω m := by unfold b8Ex; split_ifs <;> norm_num
  have hLt0 : 0 ≤ b8Late ctx := by unfold b8Late; split_ifs <;> norm_num
  have hER0 : 0 ≤ b8ExRev ctx a ω m := by
    unfold b8ExRev; split_ifs
    · split
      · exact le_rfl
      · split_ifs <;> norm_num
    · exact le_rfl
  have hUn := b8U_nonneg ctx a ω m
  have hLn := b8L_nonneg ctx a ω u m
  have hP0 : 0 ≤ b8Prim ctx a ω u m := by unfold b8Prim; split_ifs <;> positivity
  positivity

lemma envS_nonneg (a : HeatBranchAddr ctx.M_init ctx.M_child ctx.J_max)
    (ω : {x // x ∈ ctx.D.extCoords} → Bool) (u : {w // w ∈ ctx.D.inp.Q}) (m : ℕ) : 0 ≤ envS ctx a ω u m := by
  have h := envS_parts ctx a ω u m
  have hA := ctx.D.inp.hA_ge1
  have hCpt : 0 < heCpt ctx.D.C_in := (heConsts_pos ctx.D.hcD_pos ctx.D.hCin_ge1 hA).1
  have hLt0 : 0 ≤ b8Late ctx := by unfold b8Late; split_ifs <;> norm_num
  have h2 : 0 ≤ 3 * (2 * ctx.D.inp.A_bound * heCpt ctx.D.C_in) *
      (b8Late ctx * ctx.D.inp.lam * ctx.D.inp.t ^ (uPar * betaPar)) * b8NR ctx a ω u m := by
    have := ctx.D.hlam_pos; have := ctx.D.inp.ht_pos; have := b8NR_nonneg ctx a ω u m
    positivity
  unfold envS; dsimp only; linarith only [h, h2]

/-- Without the nearby-reversal part the two envelopes agree. -/
lemma envS_eq_rowEnv {a : HeatBranchAddr ctx.M_init ctx.M_child ctx.J_max}
    {ω : {x // x ∈ ctx.D.extCoords} → Bool} {u : {w // w ∈ ctx.D.inp.Q}} {m : ℕ}
    (h : b8Late ctx * b8NR ctx a ω u m = 0) : b8RowEnv ctx a ω u m = envS ctx a ω u m := by
  unfold envS b8RowEnv; dsimp only
  have e1 : 2 * ctx.D.inp.A_bound * heCpt ctx.D.C_in * (b8Late ctx * ctx.D.inp.lam) * b8NR ctx a ω u m = 0 := by
    linear_combination (2 * ctx.D.inp.A_bound * heCpt ctx.D.C_in * ctx.D.inp.lam) * h
  have e2 : 3 * (2 * ctx.D.inp.A_bound * heCpt ctx.D.C_in) *
      (b8Late ctx * ctx.D.inp.lam * ctx.D.inp.t ^ (uPar * betaPar)) * b8NR ctx a ω u m = 0 := by
    linear_combination (3 * (2 * ctx.D.inp.A_bound * heCpt ctx.D.C_in) * ctx.D.inp.lam *
      ctx.D.inp.t ^ (uPar * betaPar)) * h
  rw [e1, e2]

/-- Live entry of a far row at a reversing pivot. -/
lemma live_le_of_far {a : HeatBranchAddr ctx.M_init ctx.M_child ctx.J_max}
    {ω : {x // x ∈ ctx.D.extCoords} → Bool} {m : ℕ} {c : {w // w ∈ ctx.D.extCoords}}
    (hact : (richRun ctx a m ω).status = .active) (hc : (richRun ctx a m ω).nextPivot = some c)
    {u : {w // w ∈ ctx.D.inp.Q}} (hu : u.1 ∈ heatNearSet ctx.D.inp)
    (hfar : ctx.D.inp.t ^ (-uPar) < (torusL1Dist L u.1 c.1 : ℝ)) :
    ‖(richRun ctx a m ω).liveRow ctx u (extInQ ctx.D c)‖ ≤
      2 * ctx.D.inp.A_bound * Real.sqrt ctx.D.inp.t * ctx.D.inp.t ^ (uPar * betaPar) := by
  have ht0 := ctx.D.inp.ht_pos
  have hτ : 0 < ctx.D.inp.t ^ (uPar * betaPar) := Real.rpow_pos_of_pos ht0 _
  have h1 : ctx.D.inp.t ^ (-uPar) ≤ 1 + (torusL1Dist L u.1 c.1 : ℝ) := by linarith only [hfar]
  have h2 := Real.rpow_le_rpow (Real.rpow_nonneg ht0.le _) h1 betaPar_pos.le
  rw [← Real.rpow_mul ht0.le, show -uPar * betaPar = -(uPar * betaPar) by ring, Real.rpow_neg ht0.le] at h2
  have h4 := (he5_step_pointwise ctx a ω hact hc).2.2.2.2.1 u hu
  have h5 := (mul_le_mul_of_nonneg_right h2 (norm_nonneg ((richRun ctx a m ω).liveRow ctx u (extInQ ctx.D c)))).trans h4
  rw [inv_mul_le_iff₀ hτ] at h5; linarith only [h5]

/-- A mean of vectors of norm at most `M` has norm at most `M`. -/
lemma mean_norm_le (c : {w // w ∈ ctx.D.extCoords}) {f : Bool → ℂ} {M : ℝ} (h : ∀ s, ‖f s‖ ≤ M) :
    ‖∑ s : Bool, (ctx.P_ext.margin c s : ℂ) * f s‖ ≤ M := by
  refine (norm_sum_le _ _).trans ?_
  calc _ ≤ ∑ s : Bool, ctx.P_ext.margin c s * M := Finset.sum_le_sum fun s _ => by
        rw [norm_mul, Complex.norm_of_nonneg (ctx.P_ext.margin_nonneg c s)]
        exact mul_le_mul_of_nonneg_left (h s) (ctx.P_ext.margin_nonneg c s)
    _ = M := by rw [← Finset.sum_mul, ctx.P_ext.margin_sum_one c, one_mul]

/-- Coefficient of the non-martingale part times the live row, for a far row. -/
lemma kappa_live_le_envS {a : HeatBranchAddr ctx.M_init ctx.M_child ctx.J_max}
    {ω : {x // x ∈ ctx.D.extCoords} → Bool} {n m : ℕ} (hmn : m < n) {c : {w // w ∈ ctx.D.extCoords}}
    (hact : (richRun ctx a m ω).status = .active) (hc : (richRun ctx a m ω).nextPivot = some c)
    {u : {w // w ∈ ctx.D.inp.Q}} (hu : u.1 ∈ heatNearSet ctx.D.inp) (hfar : FarRev ctx a ω n u.1) :
    ‖b8bKappa ctx (richRun ctx a m ω) u c (ω c)‖ * ‖(richRun ctx a m ω).liveRow ctx u (extInQ ctx.D c)‖ ≤
      envS ctx a ω u m := by
  by_cases h0 : b8Late ctx * b8NR ctx a ω u m = 0
  · rw [← envS_eq_rowEnv ctx h0]; exact b8b_kappa_live_le ctx a hact hc hu
  have hlate : ctx.D.inp.t ^ aPar < ctx.D.inp.lam := by
    by_contra hl; exact h0 (by rw [b8Late_eq_zero ctx hl, zero_mul])
  have hNR : heatIsReversal (ctx.D.inp.b_ext c.1) (ω c) = true ∧ b8NR ctx a ω u m = 1 := by
    unfold b8NR at h0 ⊢; rw [hc] at h0 ⊢; dsimp only at h0 ⊢
    split_ifs at h0 ⊢ with h
    · exact ⟨h.2.1, rfl⟩
    · exact absurd (mul_zero _) h0
  have ht0 := ctx.D.inp.ht_pos; have hA := ctx.D.inp.hA_ge1
  have hCpt : 0 < heCpt ctx.D.C_in := (heConsts_pos ctx.D.hcD_pos ctx.D.hCin_ge1 hA).1
  have hlam0 := ctx.D.hlam_pos
  have hsq0 : 0 < Real.sqrt ctx.D.inp.t := Real.sqrt_pos.mpr ht0
  have hcs := (he5_step_pointwise ctx a ω hact hc).2.1
  set J : ℝ := heCpt ctx.D.C_in * ctx.D.inp.lam / Real.sqrt ctx.D.inp.t with hJ
  have hJ0 : 0 ≤ J := by positivity
  have hkeep : ∀ s, ‖b8bKeep ctx (richRun ctx a m ω) u c s‖ ≤ J := fun s => by
    unfold b8bKeep; split_ifs
    · exact hcs s
    · rw [norm_zero]; exact hJ0
  have hmean := mean_norm_le ctx c hkeep
  have hκ : ‖b8bKappa ctx (richRun ctx a m ω) u c (ω c)‖ ≤ 3 * J := by
    unfold b8bKappa
    have h1 := norm_sub_le ((projBranchState ctx (richRun ctx a m ω)).stepCoeff c (ω c))
      (b8bKeep ctx (richRun ctx a m ω) u c (ω c) -
        ∑ s : Bool, (ctx.P_ext.margin c s : ℂ) * b8bKeep ctx (richRun ctx a m ω) u c s)
    have h2 := norm_sub_le (b8bKeep ctx (richRun ctx a m ω) u c (ω c))
      (∑ s : Bool, (ctx.P_ext.margin c s : ℂ) * b8bKeep ctx (richRun ctx a m ω) u c s)
    linarith only [h1, h2, hcs (ω c), hkeep (ω c), hmean]
  have hl := live_le_of_far ctx hact hc hu (hfar hlate m hmn hact c hc hNR.1)
  refine (mul_le_mul hκ hl (norm_nonneg _) (by positivity)).trans ?_
  have hp := envS_parts ctx a ω u m
  have e : 3 * J * (2 * ctx.D.inp.A_bound * Real.sqrt ctx.D.inp.t * ctx.D.inp.t ^ (uPar * betaPar)) =
      3 * (2 * ctx.D.inp.A_bound * heCpt ctx.D.C_in) *
        (b8Late ctx * ctx.D.inp.lam * ctx.D.inp.t ^ (uPar * betaPar)) * b8NR ctx a ω u m := by
    rw [hNR.2, b8Late_eq_one ctx hlate, hJ]; field_simp
  rw [e]; unfold envS; dsimp only; linarith only [hp]

/-- Non-martingale part of a weighted pair step, for two far rows. -/
lemma pairY_le_envS {a : HeatBranchAddr ctx.M_init ctx.M_child ctx.J_max}
    {ω : {x // x ∈ ctx.D.extCoords} → Bool} {n m : ℕ} (hmn : m < n)
    {i j : {w // w ∈ ctx.D.inp.Q}} (hi : i.1 ∈ heatNearSet ctx.D.inp) (hj : j.1 ∈ heatNearSet ctx.D.inp)
    (hfi : FarRev ctx a ω n i.1) (hfj : FarRev ctx a ω n j.1) :
    ‖b7Y ctx a ω i j m‖ ≤ 8 * ctx.D.inp.A_bound * (envS ctx a ω i m + envS ctx a ω j m) := by
  have hA := ctx.D.inp.hA_ge1
  by_cases h0 : b8Late ctx * b8NR ctx a ω i m = 0 ∧ b8Late ctx * b8NR ctx a ω j m = 0
  · rw [← envS_eq_rowEnv ctx h0.1, ← envS_eq_rowEnv ctx h0.2]
    exact (b7_Y_le ctx a ω hi hj m).trans (b8a_stepBound_le ctx a ω i j m)
  have hlate : ctx.D.inp.t ^ aPar < ctx.D.inp.lam := by
    by_contra hl; exact h0 (by rw [b8Late_eq_zero ctx hl, zero_mul, zero_mul]; exact ⟨rfl, rfl⟩)
  have hNR : ∀ u, b8Late ctx * b8NR ctx a ω u m ≠ 0 → (richRun ctx a m ω).status = .active ∧
      ∃ c, (richRun ctx a m ω).nextPivot = some c ∧ heatIsReversal (ctx.D.inp.b_ext c.1) (ω c) = true := by
    intro u hu; unfold b8NR at hu
    split_ifs at hu with h
    · refine ⟨h.1, ?_⟩
      cases hc : (richRun ctx a m ω).nextPivot with
      | none => rw [hc] at h; exact h.2.elim
      | some c => rw [hc] at h; exact ⟨c, rfl, h.2.1⟩
    · exact absurd (mul_zero _) hu
  obtain ⟨hact, c, hc, hrev⟩ : (richRun ctx a m ω).status = .active ∧
      ∃ c, (richRun ctx a m ω).nextPivot = some c ∧ heatIsReversal (ctx.D.inp.b_ext c.1) (ω c) = true := by
    by_cases h1 : b8Late ctx * b8NR ctx a ω i m = 0
    · exact hNR j fun h2 => h0 ⟨h1, h2⟩
    · exact hNR i h1
  have hone : 1 ≤ b8NR ctx a ω i m + b8NR ctx a ω j m := by
    have key : ∀ u, b8NR ctx a ω u m = 0 ∨ b8NR ctx a ω u m = 1 := fun u => by
      unfold b8NR; split_ifs <;> simp
    have hin := b8NR_nonneg ctx a ω i m
    have hjn := b8NR_nonneg ctx a ω j m
    rcases key i with h1 | h1
    · rcases key j with h2 | h2
      · exact absurd ⟨by rw [h1, mul_zero], by rw [h2, mul_zero]⟩ h0
      · linarith only [h2, hin]
    · linarith only [h1, hjn]
  have ht0 := ctx.D.inp.ht_pos
  have hCpt : 0 < heCpt ctx.D.C_in := (heConsts_pos ctx.D.hcD_pos ctx.D.hCin_ge1 hA).1
  have hlam0 := ctx.D.hlam_pos
  have hsq0 : 0 < Real.sqrt ctx.D.inp.t := Real.sqrt_pos.mpr ht0
  have hsqsq : Real.sqrt ctx.D.inp.t * Real.sqrt ctx.D.inp.t = ctx.D.inp.t := Real.mul_self_sqrt ht0.le
  have hpt := he5_step_pointwise ctx a ω hact hc
  have hcs := hpt.2.1
  have hw5 := hpt.2.2.2.2.1
  have hli := live_le_of_far ctx hact hc hi (hfi hlate m hmn hact c hc hrev)
  have hlj := live_le_of_far ctx hact hc hj (hfj hlate m hmn hact c hc hrev)
  set τ := ctx.D.inp.t ^ (uPar * betaPar) with hτ
  have hτ0 : 0 ≤ τ := Real.rpow_nonneg ht0.le _
  set M : ℝ := 16 * ctx.D.inp.A_bound ^ 2 * heCpt ctx.D.C_in * ctx.D.inp.lam * τ with hM
  have hM0 : 0 ≤ M := by positivity
  have hWL := b7_weight_live (w := (1 + (torusL1Dist L i.1 j.1 : ℝ)) ^ betaPar)
    (norm_nonneg ((richRun ctx a m ω).liveRow ctx i (extInQ ctx.D c)))
    (norm_nonneg ((richRun ctx a m ω).liveRow ctx j (extInQ ctx.D c)))
    (Real.rpow_nonneg (by positivity) betaPar) (Real.rpow_nonneg (by positivity) betaPar)
    (he5_dist_max_weight L i.1 j.1 c.1) (hw5 i hi) (hw5 j hj)
  have hw0 : 0 ≤ (1 + (torusL1Dist L i.1 j.1 : ℝ)) ^ betaPar := Real.rpow_nonneg (by positivity) _
  have hV : ∀ s, ‖b7PairVal ctx (richRun ctx a m ω) i j c s‖ ≤ M := fun s => by
    unfold b7PairVal
    rw [norm_mul, norm_mul, norm_mul, norm_div, Complex.norm_of_nonneg hw0,
      Complex.norm_of_nonneg (Real.sqrt_nonneg _)]
    have h1 : ‖(projBranchState ctx (richRun ctx a m ω)).stepCoeff c s‖ / Real.sqrt ctx.D.inp.t ≤
        heCpt ctx.D.C_in * ctx.D.inp.lam / ctx.D.inp.t := by
      refine (div_le_div_of_nonneg_right (hcs s) hsq0.le).trans_eq ?_
      rw [div_div, hsqsq]
    have h2 : (1 + (torusL1Dist L i.1 j.1 : ℝ)) ^ betaPar *
        ‖(richRun ctx a m ω).liveRow ctx i (extInQ ctx.D c)‖ *
        ‖(richRun ctx a m ω).liveRow ctx j (extInQ ctx.D c)‖ ≤ 16 * ctx.D.inp.A_bound ^ 2 * ctx.D.inp.t * τ := by
      refine hWL.trans ?_
      calc _ ≤ 2 * (2 * ctx.D.inp.A_bound * Real.sqrt ctx.D.inp.t) *
            (4 * ctx.D.inp.A_bound * Real.sqrt ctx.D.inp.t * τ) :=
            mul_le_mul_of_nonneg_left (by linarith only [hli, hlj]) (by positivity)
        _ = 16 * ctx.D.inp.A_bound ^ 2 * (Real.sqrt ctx.D.inp.t * Real.sqrt ctx.D.inp.t) * τ := by ring
        _ = _ := by rw [hsqsq]
    calc _ = (‖(projBranchState ctx (richRun ctx a m ω)).stepCoeff c s‖ / Real.sqrt ctx.D.inp.t) *
          ((1 + (torusL1Dist L i.1 j.1 : ℝ)) ^ betaPar *
            ‖(richRun ctx a m ω).liveRow ctx i (extInQ ctx.D c)‖ *
            ‖(richRun ctx a m ω).liveRow ctx j (extInQ ctx.D c)‖) := by ring
      _ ≤ (heCpt ctx.D.C_in * ctx.D.inp.lam / ctx.D.inp.t) * (16 * ctx.D.inp.A_bound ^ 2 * ctx.D.inp.t * τ) :=
          mul_le_mul h1 h2 (by positivity) (by positivity)
      _ = M := by rw [hM]; field_simp
  have hraw : ∀ s, ‖concreteRawPair ctx a i j ((mkConcreteHeatProc ctx a).run m ω) s‖ ≤ M := fun s => by
    rw [b7_rawPair_run ctx a hact hc hi hj]; split_ifs
    · exact hV s
    · rw [norm_zero]; exact hM0
  have hmean := mean_norm_le ctx c hraw
  have hY : b7Y ctx a ω i j m = b7PairVal ctx (richRun ctx a m ω) i j c (ω c) -
      (concreteRawPair ctx a i j ((mkConcreteHeatProc ctx a).run m ω) (ω c) -
        ∑ s : Bool, (ctx.P_ext.margin c s : ℂ) *
          concreteRawPair ctx a i j ((mkConcreteHeatProc ctx a).run m ω) s) := by
    unfold b7Y b7MartInc
    rw [b7_nextCoord_run ctx a hact hc]
    dsimp only
    congr 1
    unfold activeGInc b7PairVal; dsimp only; rw [ite_eq_left hact, hc]; dsimp only; ring
  have hYM : ‖b7Y ctx a ω i j m‖ ≤ 3 * M := by
    rw [hY]
    have h1 := norm_sub_le (b7PairVal ctx (richRun ctx a m ω) i j c (ω c))
      (concreteRawPair ctx a i j ((mkConcreteHeatProc ctx a).run m ω) (ω c) -
        ∑ s : Bool, (ctx.P_ext.margin c s : ℂ) * concreteRawPair ctx a i j ((mkConcreteHeatProc ctx a).run m ω) s)
    have h2 := norm_sub_le (concreteRawPair ctx a i j ((mkConcreteHeatProc ctx a).run m ω) (ω c))
      (∑ s : Bool, (ctx.P_ext.margin c s : ℂ) * concreteRawPair ctx a i j ((mkConcreteHeatProc ctx a).run m ω) s)
    linarith only [h1, h2, hV (ω c), hraw (ω c), hmean]
  refine hYM.trans ?_
  have hpi := envS_parts ctx a ω i m
  have hpj := envS_parts ctx a ω j m
  have h1 : 3 * M ≤ 3 * M * (b8NR ctx a ω i m + b8NR ctx a ω j m) := le_mul_of_one_le_right (by positivity) hone
  refine h1.trans ?_
  have e : 3 * M * (b8NR ctx a ω i m + b8NR ctx a ω j m) = 8 * ctx.D.inp.A_bound *
      (3 * (2 * ctx.D.inp.A_bound * heCpt ctx.D.C_in) * (b8Late ctx * ctx.D.inp.lam * τ) * b8NR ctx a ω i m +
        3 * (2 * ctx.D.inp.A_bound * heCpt ctx.D.C_in) * (b8Late ctx * ctx.D.inp.lam * τ) * b8NR ctx a ω j m) := by
    rw [b8Late_eq_one ctx hlate, hM]; ring
  rw [e]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  unfold envS; dsimp only; linarith only [hpi, hpj]

end

end Anderson3D.GapBIn
