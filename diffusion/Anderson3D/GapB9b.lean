import Anderson3D.GapB9a

/-!
# Part B, section 9b: the squared-defect stop `(11)`

Off `concreteBranchFail ctx a`, for every `k ≤ N`, every non-dead state `richRun ctx a k ω` and every
unread exterior site `x`,
`primDefectSq + ‖U_x‖² ≤ t^{-1 + 0.26 δ}`,
so `selectPrimaryOrFail` never fails.  The diagonal vector martingale (channel 3) freezes the
coordinate of a queried site, so its value at the terminal time is its value at the query time.

Main result: `richRun_defect_budget_of_not_fail`.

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

section Stop11

variable {L : ℕ} [NeZero L] (ctx : HeatExecCtx L)

/-! ### 9b.1 The diagonal vector martingale at unread and at queried coordinates -/

/-- Raw diagonal vector of channel 3 (same body as in `concreteBranchFail`). -/
def b9DiagRaw (a : HeatBranchAddr ctx.M_init ctx.M_child ctx.J_max) (st : HeatBranchState L ctx.D) (s : Bool) :
    {w // w ∈ ctx.D.inp.Q} → ℂ :=
  if st.status = .active ∧ st.isExtra = false then
    match (mkConcreteHeatProc ctx a).nextCoord st with
    | none => 0
    | some c => heatDiagIncVec st.hCur (st.stepCoeff c s) ctx.D.inp.t (extInQ ctx.D c) (st.retSet c)
  else 0

/-- Channel 3 centered vector. -/
def b9X (a : HeatBranchAddr ctx.M_init ctx.M_child ctx.J_max)
    (ω : {x // x ∈ ctx.D.extCoords} → Bool) (k : ℕ) : {w // w ∈ ctx.D.inp.Q} → ℂ :=
  (mkConcreteHeatProc ctx a).centeredMartVec ctx.P_ext (b9DiagRaw ctx a) k ω

/-- Its increment at step `m`. -/
def b9I (a : HeatBranchAddr ctx.M_init ctx.M_child ctx.J_max)
    (ω : {x // x ∈ ctx.D.extCoords} → Bool) (m : ℕ) : {w // w ∈ ctx.D.inp.Q} → ℂ :=
  match (mkConcreteHeatProc ctx a).nextCoord ((mkConcreteHeatProc ctx a).run m ω) with
  | none => 0
  | some c => b9DiagRaw ctx a ((mkConcreteHeatProc ctx a).run m ω) (ω c) -
      (mkConcreteHeatProc ctx a).stepMeanVec ctx.P_ext (b9DiagRaw ctx a) ((mkConcreteHeatProc ctx a).run m ω)

lemma b9X_eq_sum (a : HeatBranchAddr ctx.M_init ctx.M_child ctx.J_max)
    (ω : {x // x ∈ ctx.D.extCoords} → Bool) (k : ℕ) : b9X ctx a ω k = ∑ m ∈ Finset.range k, b9I ctx a ω m := by
  unfold b9X; rw [he5_centeredMartVec_eq_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  unfold b9I; cases (mkConcreteHeatProc ctx a).nextCoord ((mkConcreteHeatProc ctx a).run m ω) <;> rfl

lemma b9I_of_not_active (a : HeatBranchAddr ctx.M_init ctx.M_child ctx.J_max)
    (ω : {x // x ∈ ctx.D.extCoords} → Bool) {m : ℕ} (h : (richRun ctx a m ω).status ≠ .active) :
    b9I ctx a ω m = 0 := by
  unfold b9I; rw [concreteProc_nextCoord_eq, ite_eq_right h]

/-- Value of the raw diagonal vector at an exterior coordinate. -/
lemma b9DiagRaw_apply (a : HeatBranchAddr ctx.M_init ctx.M_child ctx.J_max)
    (ω : {x // x ∈ ctx.D.extCoords} → Bool) {m : ℕ} (hact : (richRun ctx a m ω).status = .active)
    {c : {w // w ∈ ctx.D.extCoords}} (hc : (richRun ctx a m ω).nextPivot = some c) (s : Bool)
    (u : {w // w ∈ ctx.D.extCoords}) :
    b9DiagRaw ctx a ((mkConcreteHeatProc ctx a).run m ω) s (extInQ ctx.D u) =
      if (richRun ctx a m ω).isExtra = false ∧ u ∉ insert c (richRun ctx a m ω).readSet then
        ((projBranchState ctx (richRun ctx a m ω)).stepCoeff c s / (Real.sqrt ctx.D.inp.t : ℂ)) *
          ((projBranchState ctx (richRun ctx a m ω)).hCur (extInQ ctx.D u) (extInQ ctx.D c)) ^ 2
      else 0 := by
  have hnc := concreteProc_nextCoord_eq ctx a m ω
  rw [ite_eq_left hact, hc] at hnc
  unfold b9DiagRaw; rw [hnc, concreteProc_run_eq_proj]
  by_cases hex : (richRun ctx a m ω).isExtra = false
  · rw [ite_eq_left (show (projBranchState ctx (richRun ctx a m ω)).status = .active ∧
      (projBranchState ctx (richRun ctx a m ω)).isExtra = false from ⟨hact, hex⟩)]
    dsimp only; unfold heatDiagIncVec
    have hiff : extInQ ctx.D u ∈ (projBranchState ctx (richRun ctx a m ω)).retSet c ↔
        u ∉ insert c (richRun ctx a m ω).readSet := by
      unfold HeatBranchState.retSet
      rw [Finset.mem_filter]
      exact ⟨fun ⟨_, _, h⟩ => h, fun h => ⟨Finset.mem_univ _, u.2, h⟩⟩
    by_cases hu : u ∉ insert c (richRun ctx a m ω).readSet
    · rw [ite_eq_left (hiff.mpr hu), ite_eq_left ⟨hex, hu⟩]
    · rw [ite_eq_right (fun h => hu (hiff.mp h)), ite_eq_right (fun h => hu h.2)]
  · rw [ite_eq_right (show ¬ ((projBranchState ctx (richRun ctx a m ω)).status = .active ∧
      (projBranchState ctx (richRun ctx a m ω)).isExtra = false) from fun h => hex h.2), ite_eq_right (fun h => hex h.1)]
    rfl

lemma b9I_apply (a : HeatBranchAddr ctx.M_init ctx.M_child ctx.J_max)
    (ω : {x // x ∈ ctx.D.extCoords} → Bool) {m : ℕ} (hact : (richRun ctx a m ω).status = .active)
    {c : {w // w ∈ ctx.D.extCoords}} (hc : (richRun ctx a m ω).nextPivot = some c)
    (u : {w // w ∈ ctx.D.inp.Q}) :
    b9I ctx a ω m u = b9DiagRaw ctx a ((mkConcreteHeatProc ctx a).run m ω) (ω c) u -
      ∑ s : Bool, (ctx.P_ext.margin c s : ℂ) * b9DiagRaw ctx a ((mkConcreteHeatProc ctx a).run m ω) s u := by
  have hnc := concreteProc_nextCoord_eq ctx a m ω
  rw [ite_eq_left hact, hc] at hnc
  unfold b9I AdaptiveQueryProcess.stepMeanVec; rw [hnc]; rfl

/-- The coordinate of a queried site is frozen from its query on. -/
lemma b9X_stable (a : HeatBranchAddr ctx.M_init ctx.M_child ctx.J_max)
    (ω : {x // x ∈ ctx.D.extCoords} → Bool) {m : ℕ} (hact : (richRun ctx a m ω).status = .active)
    {c : {w // w ∈ ctx.D.extCoords}} (hc : (richRun ctx a m ω).nextPivot = some c) {k : ℕ} (hmk : m ≤ k) :
    b9X ctx a ω k (extInQ ctx.D c) = b9X ctx a ω m (extInQ ctx.D c) := by
  induction k, hmk using Nat.le_induction with
  | base => rfl
  | succ j hj ih =>
    have hs : b9X ctx a ω (j + 1) (extInQ ctx.D c) = b9X ctx a ω j (extInQ ctx.D c) + b9I ctx a ω j (extInQ ctx.D c) := by
      rw [b9X_eq_sum, b9X_eq_sum, Finset.sum_range_succ]; rfl
    rw [hs, ih]
    by_cases hactj : (richRun ctx a j ω).status = .active
    · obtain ⟨d, hd⟩ := Option.isSome_iff_exists.mp ((richRun_basic ctx a j ω).2.1 hactj).2
      have hmem : c ∈ insert d (richRun ctx a j ω).readSet := by
        rcases eq_or_lt_of_le hj with h | h
        · subst h; rw [hc] at hd; cases hd; exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem (richRun_histH_stable ctx a ω hact hc j h).1
      have h0 : ∀ s, b9DiagRaw ctx a ((mkConcreteHeatProc ctx a).run j ω) s (extInQ ctx.D c) = 0 := fun s => by
        rw [b9DiagRaw_apply ctx a ω hactj hd]; exact ite_eq_right (fun h => h.2 hmem)
      rw [b9I_apply ctx a ω hactj hd]; simp [h0]
    · rw [b9I_of_not_active ctx a ω hactj]; simp

/-! ### 9b.2 One-step comparison of the diagonal increment with channel 3 -/

/-- `‖liveRow u c‖` at step `m` (zero without pivot). -/
def b9Lv (a : HeatBranchAddr ctx.M_init ctx.M_child ctx.J_max)
    (ω : {x // x ∈ ctx.D.extCoords} → Bool) (i : {w // w ∈ ctx.D.inp.Q}) (m : ℕ) : ℝ :=
  match (richRun ctx a m ω).nextPivot with
  | none => 0
  | some c => ‖(richRun ctx a m ω).liveRow ctx i (extInQ ctx.D c)‖

open Classical in
lemma b9_diag_step_le (a : HeatBranchAddr ctx.M_init ctx.M_child ctx.J_max)
    (ω : {x // x ∈ ctx.D.extCoords} → Bool) {m : ℕ} (u : {w // w ∈ ctx.D.extCoords})
    (hu : u ∉ (richRun ctx a (m + 1) ω).readSet) :
    ‖activeGInc ctx a ω m (extInQ ctx.D u) (extInQ ctx.D u) - b9I ctx a ω m (extInQ ctx.D u)‖ ≤
      (if (richRun ctx a m ω).status = .active ∧ (richRun ctx a m ω).isExtra = false then
        heC1 ctx.D.C_in * ((b9U ctx a ω m + ctx.D.inp.t) * b9Lv ctx a ω (extInQ ctx.D u) m ^ 2) else 0) +
      (heCpt ctx.D.C_in * (2 * ctx.D.inp.A_bound) ^ 2 * Real.sqrt ctx.D.inp.t) * (if b9Ext ctx a ω m then 1 else 0) +
      (if b9ExtRev ctx a ω m then heCpt ctx.D.C_in / ctx.D.inp.t * b9H ctx a ω (extInQ ctx.D u) m ^ 2 else 0) := by
  have ht0 := ctx.D.inp.ht_pos
  have hsq0 : 0 < Real.sqrt ctx.D.inp.t := Real.sqrt_pos.mpr ht0
  have hlam := ctx.D.hlam_pos
  have hlam1 : ctx.D.inp.lam ≤ 1 := (ctx.ht_ok.2.1.trans (min_le_left _ _)).trans (by norm_num)
  have hcp := heConsts_pos ctx.D.hcD_pos ctx.D.hCin_ge1 ctx.D.inp.hA_ge1
  have hCpt : 0 < heCpt ctx.D.C_in := hcp.1
  have hC1 : 0 < heC1 ctx.D.C_in := hcp.2.1
  have hA := ctx.D.inp.hA_ge1
  have hU0 := b9U_nonneg ctx a ω m
  set T1 : ℝ := (if (richRun ctx a m ω).status = .active ∧ (richRun ctx a m ω).isExtra = false then
        heC1 ctx.D.C_in * ((b9U ctx a ω m + ctx.D.inp.t) * b9Lv ctx a ω (extInQ ctx.D u) m ^ 2) else 0) with hT1
  set T2 : ℝ := (heCpt ctx.D.C_in * (2 * ctx.D.inp.A_bound) ^ 2 * Real.sqrt ctx.D.inp.t) * (if b9Ext ctx a ω m then 1 else 0) with hT2
  set T3 : ℝ := (if b9ExtRev ctx a ω m then heCpt ctx.D.C_in / ctx.D.inp.t * b9H ctx a ω (extInQ ctx.D u) m ^ 2 else 0) with hT3
  have h1 : 0 ≤ T1 := by rw [hT1]; split_ifs <;> positivity
  have h2 : 0 ≤ T2 := by rw [hT2]; refine mul_nonneg (by positivity) ?_; split_ifs <;> norm_num
  have h3 : 0 ≤ T3 := by rw [hT3]; split_ifs <;> positivity
  by_cases hact : (richRun ctx a m ω).status = .active
  swap
  · have h0 : activeGInc ctx a ω m (extInQ ctx.D u) (extInQ ctx.D u) = 0 := by
      unfold activeGInc; dsimp only; rw [ite_eq_right hact]
    rw [h0, b9I_of_not_active ctx a ω hact]; simp; linarith only [h1, h2, h3]
  obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp ((richRun_basic ctx a m ω).2.1 hact).2
  have hcm := (richRun_histH_stable ctx a ω hact hc (m + 1) (Nat.lt_succ_self m)).1
  have huc : u ≠ c := fun h => hu (h ▸ hcm)
  have hum : u ∉ (richRun ctx a m ω).readSet := fun h => hu (richRun_readSet_mono ctx a ω (Nat.le_succ m) h)
  have hcr : c ∉ (richRun ctx a m ω).readSet := ((richRun_basic ctx a m ω).1 c hc).2
  have hmemA : ∀ w : {w // w ∈ ctx.D.extCoords}, w ∉ (richRun ctx a m ω).readSet →
      w.1 ∈ ctx.D.inp.A0 \ (richRun ctx a m ω).T_ext := fun w hw =>
    Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp (Finset.mem_sdiff.mp w.2).1).1, fun hT => by
      rcases Finset.mem_image.mp hT with ⟨z, hz, hzw⟩; exact hw (Subtype.ext hzw ▸ hz)⟩
  have hhl : (richRun ctx a m ω).hCur ctx (extInQ ctx.D u) (extInQ ctx.D c) =
      (richRun ctx a m ω).liveRow ctx (extInQ ctx.D u) (extInQ ctx.D c) := by
    simp [RichHeatState.hCur, RichHeatState.liveRow, maskActive, extInQ, hmemA u hum, hmemA c hcr]
  have hhp : (projBranchState ctx (richRun ctx a m ω)).hCur = (richRun ctx a m ω).hCur ctx := rfl
  have hp := he5_step_pointwise ctx a ω hact hc
  dsimp only at hp
  have hLv : b9Lv ctx a ω (extInQ ctx.D u) m = ‖(richRun ctx a m ω).liveRow ctx (extInQ ctx.D u) (extInQ ctx.D c)‖ := by
    unfold b9Lv; rw [hc]
  have hHv : b9H ctx a ω (extInQ ctx.D u) m = ‖(richRun ctx a m ω).liveRow ctx (extInQ ctx.D u) (extInQ ctx.D c)‖ := by
    unfold b9H; rw [hc]; dsimp only; rw [hhl]
  have hUv : b9U ctx a ω m = ‖heatDefect (ctx.D.inp.b_ext c.1) ctx.D.inp.t (ctx.D.inp.r_ext c.1)
      ((richRun ctx a m ω).G_full (extInQ ctx.D c) (extInQ ctx.D c))‖ := by unfold b9U; rw [hc]
  set v := (richRun ctx a m ω).liveRow ctx (extInQ ctx.D u) (extInQ ctx.D c)
  set cs : Bool → ℂ := fun s => (projBranchState ctx (richRun ctx a m ω)).stepCoeff c s with hcs
  have hg : activeGInc ctx a ω m (extInQ ctx.D u) (extInQ ctx.D u) = (cs (ω c) / (Real.sqrt ctx.D.inp.t : ℂ)) * v ^ 2 := by
    unfold activeGInc; dsimp only; rw [ite_eq_left hact, hc]; dsimp only; rw [sq, ← mul_assoc]
  have hsqn : ‖(Real.sqrt ctx.D.inp.t : ℂ)‖ = Real.sqrt ctx.D.inp.t := Complex.norm_of_nonneg hsq0.le
  have huK : (extInQ ctx.D u).1 ∈ heatNearSet ctx.D.inp := (Finset.mem_sdiff.mp u.2).1
  cases hex : (richRun ctx a m ω).isExtra with
  | false =>
    have hraw : ∀ s, b9DiagRaw ctx a ((mkConcreteHeatProc ctx a).run m ω) s (extInQ ctx.D u) =
        (cs s / (Real.sqrt ctx.D.inp.t : ℂ)) * v ^ 2 := fun s => by
      rw [b9DiagRaw_apply ctx a ω hact hc, ite_eq_left ⟨hex, fun h => (Finset.mem_insert.mp h).elim huc hum⟩, hhp, hhl]
    have hdiff : activeGInc ctx a ω m (extInQ ctx.D u) (extInQ ctx.D u) - b9I ctx a ω m (extInQ ctx.D u) =
        ((∑ s : Bool, (ctx.P_ext.margin c s : ℂ) * cs s) / (Real.sqrt ctx.D.inp.t : ℂ)) * v ^ 2 := by
      rw [b9I_apply ctx a ω hact hc, hg]; simp only [hraw]; rw [Finset.sum_div, Finset.sum_mul, sub_sub_cancel]
      exact Finset.sum_congr rfl fun s _ => by ring
    have hb : ‖((∑ s : Bool, (ctx.P_ext.margin c s : ℂ) * cs s) / (Real.sqrt ctx.D.inp.t : ℂ)) * v ^ 2‖ ≤ T1 := by
      rw [hT1, ite_eq_left ⟨hact, hex⟩, hLv, hUv, norm_mul, norm_div, hsqn, norm_pow, ← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      rw [div_le_iff₀ hsq0]; exact hp.2.2.2.1.trans_eq (by ring)
    rw [hdiff]; linarith only [hb, h2, h3]
  | true =>
    have hraw : ∀ s, b9DiagRaw ctx a ((mkConcreteHeatProc ctx a).run m ω) s (extInQ ctx.D u) = 0 := fun s => by
      rw [b9DiagRaw_apply ctx a ω hact hc]; exact ite_eq_right (fun h => by rw [hex] at h; cases h.1)
    have hI0 : b9I ctx a ω m (extInQ ctx.D u) = 0 := by rw [b9I_apply ctx a ω hact hc]; simp [hraw]
    have hlate : ctx.D.inp.t ^ aPar < ctx.D.inp.lam := by
      by_contra hnl
      have := (((richRun_invariant ctx a m ω).hcnts hact).2.2 hnl).2
      rw [hex] at this; cases this
    rw [hI0, sub_zero, hg, norm_mul, norm_div, hsqn, norm_pow]
    by_cases hrv : heatIsReversal (ctx.D.inp.b_ext c.1) (ω c) = true
    · have hER : b9ExtRev ctx a ω m := ⟨hlate, hact, hex, c, hc, hrv⟩
      have hb : ‖cs (ω c)‖ / Real.sqrt ctx.D.inp.t * ‖v‖ ^ 2 ≤ T3 := by
        rw [hT3, ite_eq_left hER, hHv]
        refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
        rw [div_le_iff₀ hsq0]
        refine (hp.2.1 (ω c)).trans ?_
        have e : heCpt ctx.D.C_in / ctx.D.inp.t * Real.sqrt ctx.D.inp.t = heCpt ctx.D.C_in * 1 / Real.sqrt ctx.D.inp.t := by
          have := Real.mul_self_sqrt ht0.le
          field_simp; rw [sq, this]
        rw [e]; exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hlam1 hCpt.le) hsq0.le
      linarith only [hb, h1, h2]
    · have hrv' : heatIsReversal (ctx.D.inp.b_ext c.1) (ω c) = false := by simpa using hrv
      have hE : b9Ext ctx a ω m := ⟨hact, hex⟩
      have hb : ‖cs (ω c)‖ / Real.sqrt ctx.D.inp.t * ‖v‖ ^ 2 ≤ T2 := by
        rw [hT2, ite_eq_left hE, mul_one]
        have hv2 : ‖v‖ ^ 2 ≤ (2 * ctx.D.inp.A_bound) ^ 2 * ctx.D.inp.t := by
          have := pow_le_pow_left₀ (norm_nonneg v) (hp.2.2.2.2.2.1 (extInQ ctx.D u) huK) 2
          rwa [mul_pow, Real.sq_sqrt ht0.le] at this
        have hc2 := div_le_div_of_nonneg_right (hp.2.2.1 (ω c) hrv') hsq0.le
        refine (mul_le_mul hc2 hv2 (sq_nonneg _) (by positivity)).trans_eq ?_
        have := Real.mul_self_sqrt ht0.le
        field_simp; rw [sq, this]
      linarith only [hb, h1, h3]

/-! ### 9b.3 Pointwise defect bound at unread sites -/

open Classical in
/-- Reversing-extra part of the diagonal motion at coordinate `i`. -/
def b9W (a : HeatBranchAddr ctx.M_init ctx.M_child ctx.J_max)
    (ω : {x // x ∈ ctx.D.extCoords} → Bool) (k : ℕ) (i : {w // w ∈ ctx.D.inp.Q}) : ℝ :=
  heCpt ctx.D.C_in / ctx.D.inp.t * ∑ m ∈ (Finset.range k).filter (fun m => b9ExtRev ctx a ω m), b9H ctx a ω i m ^ 2

lemma b9W_nonneg (a : HeatBranchAddr ctx.M_init ctx.M_child ctx.J_max)
    (ω : {x // x ∈ ctx.D.extCoords} → Bool) (k : ℕ) (i : {w // w ∈ ctx.D.inp.Q}) : 0 ≤ b9W ctx a ω k i := by
  have := (heConsts_pos ctx.D.hcD_pos ctx.D.hCin_ge1 ctx.D.inp.hA_ge1).1
  have := ctx.D.inp.ht_pos
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _)

lemma b9W_mono (a : HeatBranchAddr ctx.M_init ctx.M_child ctx.J_max)
    (ω : {x // x ∈ ctx.D.extCoords} → Bool) {m k : ℕ} (h : m ≤ k) (i : {w // w ∈ ctx.D.inp.Q}) :
    b9W ctx a ω m i ≤ b9W ctx a ω k i := by
  classical
  have := (heConsts_pos ctx.D.hcD_pos ctx.D.hCin_ge1 ctx.D.inp.hA_ge1).1
  have := ctx.D.inp.ht_pos
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.filter_subset_filter _ (Finset.range_mono h)) fun _ _ _ => sq_nonneg _) (by positivity)

/-- `S` of the clock condition at the current context. -/
abbrev b9S : ℝ := he5S ctx.D.c_D ctx.D.C_in ctx.D.inp.A_bound

/-- Defect bound at every unread exterior site of every non-dead state. -/
lemma b9_defect_le (a : HeatBranchAddr ctx.M_init ctx.M_child ctx.J_max)
    {ω : {x // x ∈ ctx.D.extCoords} → Bool} (hω : ω ∉ concreteBranchFail ctx a) {k : ℕ} (hk : k ≤ ctx.N)
    (hnd : (richRun ctx a k ω).status ≠ .deadBranch) (u : {w // w ∈ ctx.D.extCoords})
    (hu : u ∉ (richRun ctx a k ω).readSet) :
    ‖heatDefect (ctx.D.inp.b_ext u.1) ctx.D.inp.t (ctx.D.inp.r_ext u.1)
        ((richRun ctx a k ω).G_full (extInQ ctx.D u) (extInQ ctx.D u))‖ ≤
      2 * ‖b9X ctx a ω k (extInQ ctx.D u)‖ + 2 * b9W ctx a ω k (extInQ ctx.D u) +
        5 * b9S ctx ^ 2 * ctx.D.inp.t ^ ((63 / 100 : ℝ) * deltaPar) := by
  classical
  have ht0 := ctx.D.inp.ht_pos; have ht1 := ctx.ht1; have hA := ctx.D.inp.hA_ge1
  have hr := richRun_invariant ctx a k ω
  have hSb := he5_S_bounds ctx.D.hcD_pos ctx.D.hCin_ge1 hA ht0 ctx.ht_ok
  have hcp := heConsts_pos ctx.D.hcD_pos ctx.D.hCin_ge1 hA
  have hCpt : 0 < heCpt ctx.D.C_in := hcp.1
  have hC1 : 0 < heC1 ctx.D.C_in := hcp.2.1
  have huK : (extInQ ctx.D u).1 ∈ heatNearSet ctx.D.inp := (Finset.mem_sdiff.mp u.2).1
  have huA : (extInQ ctx.D u).1 ∈ ctx.D.inp.A0 := (Finset.mem_filter.mp huK).1
  obtain ⟨idx0, hidx0⟩ := hr.hinit_cell hnd
  have hic := ctx.initCells_spec.1 idx0 _ hidx0
  have hcs := hr.hcell_sub hnd
  set r := richRun ctx a k ω
  set E0 := (r.initLo + r.initHi) / 2
  have hE0 : E0 ∈ Set.Ioo ctx.D.E_lo ctx.D.E_hi := by
    have h1 := hic.1; have h2 := hic.2.2.1
    have h3 := hcs.2.2.2.1.1; have h4 := hcs.2.2.2.1.2
    have h5 := hcs.2.2.2.2.1; have h6 := hcs.2.2.2.2.2
    dsimp only at h1 h2
    constructor <;> dsimp only [E0] <;> linarith only [h1, h2, h3, h4, h5, h6, hcs.1, hcs.2.2.1]
  set G0 := (cutSchrodingerMat L ctx.D.inp.Q ctx.D.inp.y0 E0)⁻¹ (extInQ ctx.D u) (extInQ ctx.D u)
  set Gk := r.G_full (extInQ ctx.D u) (extInQ ctx.D u)
  have hU0 : ‖heatDefect (ctx.D.inp.b_ext u.1) ctx.D.inp.t (ctx.D.inp.r_ext u.1) G0‖ ≤ ctx.D.inp.t :=
    ctx.D.hG0_defect E0 hE0 u.1 u.2
  have hAx : ‖heatA (ctx.D.inp.b_ext u.1) ctx.D.inp.t (ctx.D.inp.r_ext u.1)‖ ≤ 2 := by
    have hmom := (heat_prestate_coeff_moments ctx.D.hcD_pos ctx.D.hCin_ge1 hA).2.2.2.2.2.2
      ht0 ctx.ht_ok.2.2.1 ctx.D.hlam_pos ctx.ht_ok.2.1 ctx.D.inp.ht_le_lam
      ctx.D.inp.htf_nn ctx.D.inp.htf_le_sq (ctx.D.hb_ext u.1 u.2)
      (ctx.D.hr_ext u.1 u.2).1 (ctx.D.hr_ext u.1 u.2).2.1 (G_xx := 0) (by rw [norm_zero]; linarith only [hA])
    exact hmom.2.1
  have htel := (richRun_traceInv ctx a ω k).hG_tel hnd (extInQ ctx.D u) (extInQ ctx.D u) huA huA
  have hsum : ‖(∑ m ∈ Finset.range k, activeGInc ctx a ω m (extInQ ctx.D u) (extInQ ctx.D u)) - b9X ctx a ω k (extInQ ctx.D u)‖ ≤
      heC1 ctx.D.C_in * (8 * ctx.D.inp.A_bound ^ 2 * ctx.D.inp.t ^ ((63 / 100 : ℝ) * deltaPar)) +
      (heCpt ctx.D.C_in * (2 * ctx.D.inp.A_bound) ^ 2 * Real.sqrt ctx.D.inp.t) * (3 * ctx.D.inp.t ^ (-(5 / 1000 : ℝ))) +
      b9W ctx a ω k (extInQ ctx.D u) := by
    rw [b9X_eq_sum, Finset.sum_apply, ← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun m hm => b9_diag_step_le ctx a ω u fun h =>
      hu (richRun_readSet_mono ctx a ω (Nat.succ_le_of_lt (Finset.mem_range.mp hm)) h)).trans ?_)
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_filter, ← Finset.sum_filter, ← Finset.mul_sum,
      ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_boole]
    refine add_le_add (add_le_add ?_ ?_) le_rfl
    · exact mul_le_mul_of_nonneg_left ((he5_prim_cs_sums ctx a ω hk).2 (extInQ ctx.D u) huK).2 hC1.le
    · exact mul_le_mul_of_nonneg_left (b9_ext_card_le ctx a hω hk) (by positivity)
  have hdef : heatDefect (ctx.D.inp.b_ext u.1) ctx.D.inp.t (ctx.D.inp.r_ext u.1) Gk =
      heatDefect (ctx.D.inp.b_ext u.1) ctx.D.inp.t (ctx.D.inp.r_ext u.1) G0 +
      heatA (ctx.D.inp.b_ext u.1) ctx.D.inp.t (ctx.D.inp.r_ext u.1) *
        (b9X ctx a ω k (extInQ ctx.D u) +
          ((∑ m ∈ Finset.range k, activeGInc ctx a ω m (extInQ ctx.D u) (extInQ ctx.D u)) - b9X ctx a ω k (extInQ ctx.D u)) +
          ((Gk - G0) - ∑ m ∈ Finset.range k, activeGInc ctx a ω m (extInQ ctx.D u) (extInQ ctx.D u))) := by
    unfold heatDefect; ring
  -- constants
  set S := b9S ctx
  set T := ctx.D.inp.t ^ ((63 / 100 : ℝ) * deltaPar)
  have hT0 : 0 < T := Real.rpow_pos_of_pos ht0 _
  have hpw : ∀ e : ℝ, (63 / 100 : ℝ) * deltaPar ≤ e → ctx.D.inp.t ^ e ≤ T := fun e he =>
    Real.rpow_le_rpow_of_exponent_ge ht0 ht1 he
  have hS17 : (17 : ℝ) ≤ S := hSb.1
  have hCptS : heCpt ctx.D.C_in ≤ S := hSb.2.2.2.1
  have hC1S : heC1 ctx.D.C_in ≤ S := hSb.2.2.2.2.1
  have hAS : 16 * ctx.D.inp.A_bound ^ 2 ≤ S := hSb.2.2.2.2.2.2.2.2.2.2.1
  have hA2 : 0 ≤ ctx.D.inp.A_bound ^ 2 := sq_nonneg _
  have hS2 : 0 ≤ S ^ 2 * T := by positivity
  have hS100 : 100 * T ≤ S ^ 2 * T := mul_le_mul_of_nonneg_right (by nlinarith only [hS17]) hT0.le
  have k1 : heC1 ctx.D.C_in * (8 * ctx.D.inp.A_bound ^ 2 * T) ≤ 1 / 2 * (S ^ 2 * T) := by
    have := mul_le_mul hC1S hAS (by positivity) (by linarith only [hS17])
    have := mul_le_mul_of_nonneg_right this hT0.le
    linarith only [this]
  have k2 : (heCpt ctx.D.C_in * (2 * ctx.D.inp.A_bound) ^ 2 * Real.sqrt ctx.D.inp.t) * (3 * ctx.D.inp.t ^ (-(5 / 1000 : ℝ))) ≤
      3 / 4 * (S ^ 2 * T) := by
    have e : Real.sqrt ctx.D.inp.t * ctx.D.inp.t ^ (-(5 / 1000 : ℝ)) = ctx.D.inp.t ^ ((1 : ℝ) / 2 + -(5 / 1000 : ℝ)) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add ht0]
    have h1 := mul_le_mul hCptS hAS (by positivity) (by linarith only [hS17])
    have h2 := mul_le_mul h1 (hpw ((1 : ℝ) / 2 + -(5 / 1000 : ℝ)) (by unfold deltaPar; norm_num)) (by positivity) (by positivity)
    rw [← e] at h2; linarith only [h2]
  have k3 : (r.level : ℝ) * ctx.D.inp.t ^ (5500 : ℕ) ≤ 1 / 10 * (S ^ 2 * T) := by
    have h1 : (r.level : ℝ) ≤ 10 / ctx.D.inp.t := (Nat.cast_le.mpr hr.hlev_lt.le).trans (he5_Jmax_le ctx)
    have h2 := mul_le_mul_of_nonneg_right h1 (pow_nonneg ht0.le 5500)
    have e : 10 / ctx.D.inp.t * ctx.D.inp.t ^ (5500 : ℕ) = 10 * ctx.D.inp.t ^ (5499 : ℝ) := by
      rw [show (5499 : ℝ) = ((5499 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, pow_succ ctx.D.inp.t 5499]; field_simp
    have h3 := hpw 5499 (by unfold deltaPar; norm_num)
    linarith only [h2, e, h3, hS100]
  have k0 : ctx.D.inp.t ≤ 1 / 10 * (S ^ 2 * T) := by
    have h3 := hpw 1 (by unfold deltaPar; norm_num)
    rw [Real.rpow_one] at h3
    linarith only [h3, hS100, hT0]
  rw [hdef]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul]
  have hin := (norm_add_le (b9X ctx a ω k (extInQ ctx.D u) +
          ((∑ m ∈ Finset.range k, activeGInc ctx a ω m (extInQ ctx.D u) (extInQ ctx.D u)) - b9X ctx a ω k (extInQ ctx.D u)))
          ((Gk - G0) - ∑ m ∈ Finset.range k, activeGInc ctx a ω m (extInQ ctx.D u) (extInQ ctx.D u))).trans
    (add_le_add (norm_add_le _ _) le_rfl)
  have hm := mul_le_mul hAx hin (norm_nonneg _) (by norm_num)
  linarith only [hU0, hm, hsum, htel, k0, k1, k2, k3, hS2]

/-! ### 9b.4 Summation over the queried sites -/

/-- Total squared motion caused by reversing extras. -/
lemma b9W_sq_sum_le (a : HeatBranchAddr ctx.M_init ctx.M_child ctx.J_max)
    {ω : {x // x ∈ ctx.D.extCoords} → Bool} (hω : ω ∉ concreteBranchFail ctx a) {k : ℕ} (hk : k ≤ ctx.N) :
    ∑ i : {w // w ∈ ctx.D.inp.Q}, b9W ctx a ω k i ^ 2 ≤
      (1 / 16) * b9S ctx ^ 4 * ctx.D.inp.t ^ (-1 + deltaPar - 2 / (10 : ℝ) ^ 9) := by
  classical
  have ht0 := ctx.D.inp.ht_pos; have hA := ctx.D.inp.hA_ge1
  have hSb := he5_S_bounds ctx.D.hcD_pos ctx.D.hCin_ge1 hA ht0 ctx.ht_ok
  have hCpt : 0 < heCpt ctx.D.C_in := (heConsts_pos ctx.D.hcD_pos ctx.D.hCin_ge1 hA).1
  set R := (Finset.range k).filter (fun m => b9ExtRev ctx a ω m)
  have hRc : (R.card : ℝ) ≤ ctx.D.inp.t ^ (-(1 / (10 : ℝ) ^ 9)) := b9_extRev_card_le ctx a hω hk
  have hcol : ∀ m ∈ R, ∑ i : {w // w ∈ ctx.D.inp.Q}, (b9H ctx a ω i m ^ 2) ^ 2 ≤
      (2 * ctx.D.inp.A_bound) ^ 4 * ctx.D.inp.t ^ (1 + deltaPar) := fun m hm => by
    obtain ⟨_, hact, _, c, hc, _⟩ := (Finset.mem_filter.mp hm).2
    have h := (richRun_invariant ctx a m ω).col_l4_le ctx hact c
    have h2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h 2
    rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => by positivity), mul_pow, Real.sq_sqrt (Real.rpow_nonneg ht0.le _)] at h2
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun i _ => ?_)) (h2.trans_eq (by ring))
    unfold b9H; rw [hc]; dsimp only; ring
  have hstep : ∀ i : {w // w ∈ ctx.D.inp.Q}, b9W ctx a ω k i ^ 2 ≤
      (heCpt ctx.D.C_in / ctx.D.inp.t) ^ 2 * ((R.card : ℝ) * ∑ m ∈ R, (b9H ctx a ω i m ^ 2) ^ 2) := fun i => by
    unfold b9W; rw [mul_pow]
    have h := Finset.sum_mul_sq_le_sq_mul_sq R (fun _ => (1 : ℝ)) (fun m => b9H ctx a ω i m ^ 2)
    simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at h
    exact mul_le_mul_of_nonneg_left h (sq_nonneg _)
  refine (Finset.sum_le_sum fun i _ => hstep i).trans ?_
  rw [← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_comm]
  have h1 : ∑ m ∈ R, ∑ i : {w // w ∈ ctx.D.inp.Q}, (b9H ctx a ω i m ^ 2) ^ 2 ≤
      (R.card : ℝ) * ((2 * ctx.D.inp.A_bound) ^ 4 * ctx.D.inp.t ^ (1 + deltaPar)) := by
    refine (Finset.sum_le_sum hcol).trans_eq ?_
    rw [Finset.sum_const, nsmul_eq_mul]
  have hK0 : 0 ≤ (2 * ctx.D.inp.A_bound) ^ 4 * ctx.D.inp.t ^ (1 + deltaPar) := by positivity
  have h2 : (R.card : ℝ) * ∑ m ∈ R, ∑ i : {w // w ∈ ctx.D.inp.Q}, (b9H ctx a ω i m ^ 2) ^ 2 ≤
      ctx.D.inp.t ^ (-(1 / (10 : ℝ) ^ 9)) * (ctx.D.inp.t ^ (-(1 / (10 : ℝ) ^ 9)) *
        ((2 * ctx.D.inp.A_bound) ^ 4 * ctx.D.inp.t ^ (1 + deltaPar))) :=
    mul_le_mul hRc (h1.trans (mul_le_mul_of_nonneg_right hRc hK0))
      (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
  refine (mul_le_mul_of_nonneg_left h2 (sq_nonneg _)).trans ?_
  have hpow : ctx.D.inp.t ^ (-(1 / (10 : ℝ) ^ 9)) * (ctx.D.inp.t ^ (-(1 / (10 : ℝ) ^ 9)) * ctx.D.inp.t ^ (1 + deltaPar)) =
      ctx.D.inp.t ^ (-1 + deltaPar - 2 / (10 : ℝ) ^ 9) * ctx.D.inp.t ^ 2 := by
    rw [← Real.rpow_natCast ctx.D.inp.t 2, ← Real.rpow_add ht0, ← Real.rpow_add ht0, ← Real.rpow_add ht0]
    congr 1; push_cast; ring
  have hc : (heCpt ctx.D.C_in * (4 * ctx.D.inp.A_bound ^ 2)) ^ 2 ≤ (1 / 16) * b9S ctx ^ 4 := by
    have h1 := mul_le_mul hSb.2.2.2.1 hSb.2.2.2.2.2.2.2.2.2.2.1 (by positivity) (by linarith only [hSb.1])
    have h2 := pow_le_pow_left₀ (by positivity) h1 2
    have e : (he5S ctx.D.c_D ctx.D.C_in ctx.D.inp.A_bound * he5S ctx.D.c_D ctx.D.C_in ctx.D.inp.A_bound) ^ 2 = b9S ctx ^ 4 := by
      unfold b9S; ring
    rw [e] at h2; linarith only [h2]
  have hfin := mul_le_mul_of_nonneg_right hc (Real.rpow_nonneg ht0.le (-1 + deltaPar - 2 / (10 : ℝ) ^ 9))
  refine le_trans (le_of_eq ?_) hfin
  have e2 : (heCpt ctx.D.C_in / ctx.D.inp.t) ^ 2 * (ctx.D.inp.t ^ (-(1 / (10 : ℝ) ^ 9)) * (ctx.D.inp.t ^ (-(1 / (10 : ℝ) ^ 9)) *
        ((2 * ctx.D.inp.A_bound) ^ 4 * ctx.D.inp.t ^ (1 + deltaPar)))) =
      (heCpt ctx.D.C_in / ctx.D.inp.t) ^ 2 * (2 * ctx.D.inp.A_bound) ^ 4 *
        (ctx.D.inp.t ^ (-(1 / (10 : ℝ) ^ 9)) * (ctx.D.inp.t ^ (-(1 / (10 : ℝ) ^ 9)) * ctx.D.inp.t ^ (1 + deltaPar))) := by ring
  rw [e2, hpow]; field_simp; ring

/-- **The squared-defect budget `(11)` holds at every reachable non-dead state**, for every unread site:
the stop in `selectPrimaryOrFail` never fires off `concreteBranchFail ctx a`. -/
theorem richRun_defect_budget_of_not_fail (a : HeatBranchAddr ctx.M_init ctx.M_child ctx.J_max)
    {ω : {x // x ∈ ctx.D.extCoords} → Bool} (hω : ω ∉ concreteBranchFail ctx a) {k : ℕ} (hk : k ≤ ctx.N)
    (hnd : (richRun ctx a k ω).status ≠ .deadBranch) (x : {w // w ∈ ctx.D.extCoords})
    (hx : x ∉ (richRun ctx a k ω).readSet) :
    (richRun ctx a k ω).primDefectSq +
      ‖heatDefect (ctx.D.inp.b_ext x.1) ctx.D.inp.t (ctx.D.inp.r_ext x.1)
        ((richRun ctx a k ω).G_full (extInQ ctx.D x) (extInQ ctx.D x))‖ ^ 2 ≤
      ctx.D.inp.κ.val * ctx.D.inp.t ^ (-1 + (26 / 100 : ℝ) * deltaPar) := by
  classical
  have ht0 := ctx.D.inp.ht_pos; have ht1 := ctx.ht1; have hA := ctx.D.inp.hA_ge1
  have hSb := he5_S_bounds ctx.D.hcD_pos ctx.D.hCin_ge1 hA ht0 ctx.ht_ok
  set S := b9S ctx
  have hS17 : (17 : ℝ) ≤ S := hSb.1
  set T := ctx.D.inp.t ^ ((63 / 100 : ℝ) * deltaPar)
  have hT0 : 0 < T := Real.rpow_pos_of_pos ht0 _
  let F : {w // w ∈ ctx.D.inp.Q} → ℝ := fun i =>
    12 * ‖b9X ctx a ω k i‖ ^ 2 + 12 * b9W ctx a ω k i ^ 2
  have hF0 : ∀ i, 0 ≤ F i := fun i => by dsimp only [F]; positivity
  have hsq : ∀ {p q s z : ℝ}, 0 ≤ z → z ≤ 2 * p + 2 * q + s → z ^ 2 ≤ 12 * p ^ 2 + 12 * q ^ 2 + 3 * s ^ 2 :=
    fun {p q s z} h0 h => by
      have h1 := pow_le_pow_left₀ h0 h 2
      nlinarith only [h1, sq_nonneg (2 * p - 2 * q), sq_nonneg (2 * p - s), sq_nonneg (2 * q - s)]
  set κ := 5 * S ^ 2 * T
  set P := (Finset.range k).filter (fun m => (richRun ctx a m ω).status = .active ∧ (richRun ctx a m ω).isExtra = false)
  let piv : ℕ → {w // w ∈ ctx.D.extCoords} := fun m => ((richRun ctx a m ω).nextPivot).getD x
  have hpiv : ∀ m ∈ P, m < k ∧ (richRun ctx a m ω).status = .active ∧ (richRun ctx a m ω).nextPivot = some (piv m) := fun m hm => by
    have h := Finset.mem_filter.mp hm
    obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp ((richRun_basic ctx a m ω).2.1 h.2.1).2
    exact ⟨Finset.mem_range.mp h.1, h.2.1, by dsimp only [piv]; rw [hc]; rfl⟩
  have hprim : (richRun ctx a k ω).primDefectSq ≤ ∑ m ∈ P, (F (extInQ ctx.D (piv m)) + 3 * κ ^ 2) := by
    rw [(richRun_counters_eq ctx a ω k).1]
    refine Finset.sum_le_sum fun m hm => ?_
    obtain ⟨hmk, hact, hc⟩ := hpiv m hm
    rw [hc]; dsimp only
    have hd := b9_defect_le ctx a hω (hmk.le.trans hk) (by rw [hact]; decide) (piv m) ((richRun_basic ctx a m ω).1 _ hc).2
    rw [← b9X_stable ctx a ω hact hc hmk.le] at hd
    have hW := b9W_mono ctx a ω hmk.le (extInQ ctx.D (piv m))
    exact hsq (norm_nonneg _) (hd.trans (by linarith only [hW]))
  have hxd := hsq (norm_nonneg _) (b9_defect_le ctx a hω hk hnd x hx)
  have hinj : Set.InjOn (fun m => extInQ ctx.D (piv m)) (P : Set ℕ) := fun m hm n hn h => by
    obtain ⟨_, ha1, hc1⟩ := hpiv m hm
    obtain ⟨_, ha2, hc2⟩ := hpiv n hn
    have hpe : piv m = piv n := Subtype.ext (show (piv m).1 = (piv n).1 from congrArg (fun z : {w // w ∈ ctx.D.inp.Q} => z.1) h)
    rcases lt_trichotomy m n with hl | hl | hl
    · exact absurd hpe (richRun_pivots_ne_of_lt ctx a ω hl ha1 hc1 hc2)
    · exact hl
    · exact absurd hpe.symm (richRun_pivots_ne_of_lt ctx a ω hl ha2 hc2 hc1)
  have hxnot : extInQ ctx.D x ∉ P.image (fun m => extInQ ctx.D (piv m)) := fun h => by
    obtain ⟨m, hm, he⟩ := Finset.mem_image.mp h
    obtain ⟨hmk, hact, hc⟩ := hpiv m hm
    have hpe : piv m = x := Subtype.ext (show (piv m).1 = x.1 from congrArg (fun z : {w // w ∈ ctx.D.inp.Q} => z.1) he)
    exact hx (hpe ▸ (richRun_histH_stable ctx a ω hact hc k hmk).1)
  have hsumF : ∑ m ∈ P, F (extInQ ctx.D (piv m)) + F (extInQ ctx.D x) ≤ ∑ i, F i := by
    have e : ∑ m ∈ P, F (extInQ ctx.D (piv m)) = ∑ i ∈ P.image (fun m => extInQ ctx.D (piv m)), F i :=
      (Finset.sum_image (f := F) hinj).symm
    rw [e, add_comm, ← Finset.sum_insert hxnot]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ => hF0 i
  have hX : ∑ i, ‖b9X ctx a ω k i‖ ^ 2 ≤ ctx.D.inp.t ^ (-1 + (58 / 100 : ℝ) * deltaPar) := by
    have h := (not_mem_concreteBranchFail_unpack ctx a hω).2.2.1 k hk
    have h' : lpNorm2 (b9X ctx a ω k) ≤ ctx.D.inp.t ^ ((-1 + (58 / 100 : ℝ) * deltaPar) / 2) :=
      le_trans h.le (div_le_self (Real.rpow_nonneg ht0.le _) (by norm_num))
    have h2 := pow_le_pow_left₀ (lpNorm2_nonneg _) h' 2
    rw [lpNorm2_sq, ← Real.rpow_natCast, ← Real.rpow_mul ht0.le] at h2
    refine h2.trans_eq ?_
    congr 1; push_cast; ring
  have hW := b9W_sq_sum_le ctx a hω hk
  have hFs : ∑ i, F i = 12 * ∑ i, ‖b9X ctx a ω k i‖ ^ 2 + 12 * ∑ i, b9W ctx a ω k i ^ 2 := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  have hPc : (P.card : ℝ) + 1 ≤ 2 * ctx.D.inp.t ^ (-(1 + ehPar)) := by
    have h1 : (P.card : ℝ) ≤ ctx.D.inp.t ^ (-(1 + ehPar)) :=
      (Nat.cast_le.mpr ((Finset.card_le_card (Finset.filter_subset _ _)).trans ((Finset.card_range k).le.trans hk))).trans
        (Nat.floor_le (Real.rpow_nonneg ht0.le _))
    have h2 : (1 : ℝ) ≤ ctx.D.inp.t ^ (-(1 + ehPar)) :=
      Real.one_le_rpow_of_pos_of_le_one_of_nonpos ht0 ht1 (by unfold ehPar; norm_num)
    linarith only [h1, h2]
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at hprim
  set tgt := ctx.D.inp.t ^ (-1 + (26 / 100 : ℝ) * deltaPar)
  have hab : ∀ {C e : ℝ}, 0 ≤ C → C ≤ (10 : ℝ) ^ 7 → -1 + (26 / 100 : ℝ) * deltaPar + 2 / (10 : ℝ) ^ 26 ≤ e →
      C * S ^ 4 * ctx.D.inp.t ^ e ≤ 1 / 64 * tgt := fun {C e} h0 h1 h2 =>
    he5_absorb_S4_plain ht0 ht1 (by linarith only [hS17]) h0 hSb.2.1 hSb.2.2.1 h2 h1
  have q1 := hab (C := 12) (e := -1 + (58 / 100 : ℝ) * deltaPar) (by norm_num) (by norm_num) (by unfold deltaPar; norm_num)
  have q1' : 12 * ctx.D.inp.t ^ (-1 + (58 / 100 : ℝ) * deltaPar) ≤ 12 * S ^ 4 * ctx.D.inp.t ^ (-1 + (58 / 100 : ℝ) * deltaPar) :=
    mul_le_mul_of_nonneg_right (by have : 1 ≤ S ^ 4 := one_le_pow₀ (by linarith only [hS17])
                                   linarith only [this]) (Real.rpow_nonneg ht0.le _)
  have q2 := hab (C := 12 / 16) (e := -1 + deltaPar - 2 / (10 : ℝ) ^ 9) (by norm_num) (by norm_num) (by unfold deltaPar; norm_num)
  have q3 := hab (C := 150) (e := -(1 + ehPar) + 2 * ((63 / 100 : ℝ) * deltaPar)) (by norm_num) (by norm_num)
    (by unfold deltaPar ehPar; norm_num)
  have q3' : ((P.card : ℝ) + 1) * (3 * κ ^ 2) ≤ 150 * S ^ 4 * ctx.D.inp.t ^ (-(1 + ehPar) + 2 * ((63 / 100 : ℝ) * deltaPar)) := by
    refine (mul_le_mul_of_nonneg_right hPc (by positivity)).trans_eq ?_
    have e : ctx.D.inp.t ^ (2 * ((63 / 100 : ℝ) * deltaPar)) = T ^ 2 := by
      dsimp only [T]; rw [← Real.rpow_natCast, ← Real.rpow_mul ht0.le]; congr 1; push_cast; ring
    rw [Real.rpow_add ht0, e]; dsimp only [κ]; ring
  have htgt : 0 < tgt := Real.rpow_pos_of_pos ht0 _
  have hxd' : ‖heatDefect (ctx.D.inp.b_ext x.1) ctx.D.inp.t (ctx.D.inp.r_ext x.1)
        ((richRun ctx a k ω).G_full (extInQ ctx.D x) (extInQ ctx.D x))‖ ^ 2 ≤ F (extInQ ctx.D x) + 3 * κ ^ 2 := hxd
  refine ctx.D.inp.κ.le_mul htgt.le ?_
  linarith only [hprim, hxd', hsumF, hFs, hX, hW, q1, q1', q2, q3, q3', htgt]

end Stop11

end

end Anderson3D.HeatExec
