import Anderson3D.GapB7c

/-!
# Part B, section 9a: discharge of `P4CostBounds` (score stop P4)

`GapB7c.richRun_P4_of_not_fail` reduced the score stop to three prefix-sum bounds
(`P4CostBounds`: compensator, omitted nearby reversals, extras).  Here all three are proved off
`concreteBranchFail ctx a`, from the single-step package `concrete_step_package_at` (HE4), the
Cauchy-Schwarz budgets (HE4), the counter caps (GapB5) and the spatial cap along active states.

Main results: `p4CostBounds_of_not_fail`, `richRun_P4_mid_of_not_fail`.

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

section P4Costs

variable {L : ℕ} [NeZero L] (ctx : HeatExecCtx L)

/-! ### 9a.1 Spatial cap along active states -/

/-- `richStepWith` keeps the reversal centers of the prospective state `rMid`. -/
lemma b9_richStepWith_revCenters (a : HeatBranchAddr ctx.M_init ctx.M_child ctx.J_max)
    (r : RichHeatState ctx) (c : {x // x ∈ ctx.D.extCoords}) (s : Bool) :
    (richStepWith ctx a r c s).revCenters = (richStepMid ctx r c s).revCenters := by
  unfold richStepWith; dsimp only
  split_ifs
  · rfl
  · rfl
  · split
    · rfl
    · exact (advanceLevels_basic ctx a _ _).2.2.2.1

/-- An active output of `richStepWith` means the spatial stop was not triggered. -/
lemma b9_richStepWith_not_spatial (a : HeatBranchAddr ctx.M_init ctx.M_child ctx.J_max)
    (r : RichHeatState ctx) (c : {x // x ∈ ctx.D.extCoords}) (s : Bool)
    (h : (richStepWith ctx a r c s).status = .active) :
    (projBranchState ctx r).spatialStopTriggered c s = false := by
  by_contra hsp
  have hsp' : (projBranchState ctx r).spatialStopTriggered c s = true := by simpa using hsp
  unfold richStepWith at h; dsimp only at h
  rw [ite_eq_left hsp'] at h
  simp at h

/-- Spatial cap (late regime) on every active state. -/
lemma b9_spatial_cap (a : HeatBranchAddr ctx.M_init ctx.M_child ctx.J_max)
    (ω : {x // x ∈ ctx.D.extCoords} → Bool) (hlate : ctx.D.inp.t ^ aPar < ctx.D.inp.lam) :
    ∀ n, (richRun ctx a n ω).status = .active → ∀ center ∈ ctx.D.inp.Q,
      ((richRun ctx a n ω).revCenters.filter fun w =>
        (torusL1Dist L w.1 center : ℝ) ≤ 10 * ctx.D.inp.t ^ (-chiPar)).card ≤ ctx.D.inp.B0 := by
  intro n; induction n with
  | zero =>
    intro hact center _
    have hcard : (richRun ctx a 0 ω).readSet.card = 0 := ((richRun_basic ctx a 0 ω).2.1 hact).1
    have hsub := (richRun_invariant ctx a 0 ω).hrev_sub
    have hrc : (richRun ctx a 0 ω).revCenters = ∅ :=
      Finset.subset_empty.mp (Finset.card_eq_zero.mp hcard ▸ hsub)
    rw [hrc]; simp
  | succ k ih =>
    intro hact'
    by_cases hact : (richRun ctx a k ω).status = .active
    · cases hnp : (richRun ctx a k ω).nextPivot with
      | none => have := ((richRun_basic ctx a k ω).2.1 hact).2; rw [hnp] at this; simp at this
      | some c =>
        have hrun : richRun ctx a (k + 1) ω = richStepWith ctx a (richRun ctx a k ω) c (ω c) := by
          dsimp only [richRun]; rw [ite_eq_left hact, hnp]
        rw [hrun] at hact' ⊢
        intro center hcQ
        have hsp := b9_richStepWith_not_spatial ctx a _ c (ω c) hact'
        rw [b9_richStepWith_revCenters]
        unfold HeatBranchState.spatialStopTriggered at hsp
        have hn := of_decide_eq_false hsp
        by_contra hlt
        exact hn ⟨hlate, center, hcQ, lt_of_not_ge hlt⟩
    · have hrun : richRun ctx a (k + 1) ω = richRun ctx a k ω := by
        dsimp only [richRun]; rw [ite_eq_right hact]
      rw [hrun] at hact'; exact absurd hact' hact

/-! ### 9a.2 Absorption helpers -/

/-- `C (2 B₀ + 4) x t^e ≤ 1/64` for `x ≤ S`, `e ≥ 2·10^{-26}`, `C ≤ 10^7`. -/
lemma b9_absorb_B {x C e : ℝ} (_hx0 : 0 ≤ x)
    (hx : x ≤ he5S ctx.D.c_D ctx.D.C_in ctx.D.inp.A_bound) (hC0 : 0 ≤ C) (hC : C ≤ (10 : ℝ) ^ 7)
    (he : 2 / (10 : ℝ) ^ 26 ≤ e) :
    C * ((2 * ctx.D.inp.B0 + 4 : ℕ) : ℝ) * x * ctx.D.inp.t ^ e ≤ 1 / 64 := by
  have ht0 := ctx.D.inp.ht_pos
  have hSb := he5_S_bounds ctx.D.hcD_pos ctx.D.hCin_ge1 ctx.D.inp.hA_ge1 ht0 ctx.ht_ok
  set S := he5S ctx.D.c_D ctx.D.C_in ctx.D.inp.A_bound
  have hS1 : (1 : ℝ) ≤ S := le_trans (by norm_num) hSb.1
  have hxS : x ≤ S ^ 4 := hx.trans (le_self_pow₀ hS1 (by norm_num))
  have h := he5_absorb_S4_rpow (S := S) (e := e) (target := 0) (C_mul := C) ht0 ctx.ht1
    (by linarith only [hS1]) hC0 hSb.2.1 hSb.2.2.1 (by linarith only [he]) hC
  rw [Real.rpow_zero, mul_one] at h
  refine le_trans ?_ h
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hxS (by positivity)) (Real.rpow_nonneg ht0.le _)

/-- `C x t^e ≤ 1/64` for `x ≤ S`, `e ≥ 2·10^{-26}`, `C ≤ 10^7`. -/
lemma b9_absorb {x C e : ℝ} (hx0 : 0 ≤ x)
    (hx : x ≤ he5S ctx.D.c_D ctx.D.C_in ctx.D.inp.A_bound) (hC0 : 0 ≤ C) (hC : C ≤ (10 : ℝ) ^ 7)
    (he : 2 / (10 : ℝ) ^ 26 ≤ e) : C * x * ctx.D.inp.t ^ e ≤ 1 / 64 := by
  have ht0 := ctx.D.inp.ht_pos
  refine le_trans ?_ (b9_absorb_B ctx hx0 hx hC0 hC he)
  have hB1 : (1 : ℝ) ≤ ((2 * ctx.D.inp.B0 + 4 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ 2 * ctx.D.inp.B0 + 4 by omega)
  have h1 : 0 ≤ C * x * ctx.D.inp.t ^ e := by positivity
  have h2 := mul_le_mul_of_nonneg_left hB1 h1
  linarith only [h2]

/-! ### 9a.3 Omitted reversals and extras -/

/-- Late active step whose answered pivot reverses within `2 t^{-χ}` of row `i`. -/
def b9Near (a : HeatBranchAddr ctx.M_init ctx.M_child ctx.J_max)
    (ω : {x // x ∈ ctx.D.extCoords} → Bool) (i : {w // w ∈ ctx.D.inp.Q}) (m : ℕ) : Prop :=
  ctx.D.inp.t ^ aPar < ctx.D.inp.lam ∧ (richRun ctx a m ω).status = .active ∧
    ∃ c, (richRun ctx a m ω).nextPivot = some c ∧ heatIsReversal (ctx.D.inp.b_ext c.1) (ω c) = true ∧
        (torusL1Dist L i.1 c.1 : ℝ) ≤ 2 * ctx.D.inp.t ^ (-chiPar)

/-- Late extra step whose answered pivot reverses. -/
def b9ExtRev (a : HeatBranchAddr ctx.M_init ctx.M_child ctx.J_max)
    (ω : {x // x ∈ ctx.D.extCoords} → Bool) (m : ℕ) : Prop :=
  ctx.D.inp.t ^ aPar < ctx.D.inp.lam ∧ (richRun ctx a m ω).status = .active ∧
    (richRun ctx a m ω).isExtra = true ∧
    ∃ c, (richRun ctx a m ω).nextPivot = some c ∧ heatIsReversal (ctx.D.inp.b_ext c.1) (ω c) = true

/-- Extra step. -/
def b9Ext (a : HeatBranchAddr ctx.M_init ctx.M_child ctx.J_max)
    (ω : {x // x ∈ ctx.D.extCoords} → Bool) (m : ℕ) : Prop :=
  (richRun ctx a m ω).status = .active ∧ (richRun ctx a m ω).isExtra = true

open Classical in
lemma b9_near_card_le (a : HeatBranchAddr ctx.M_init ctx.M_child ctx.J_max)
    (ω : {x // x ∈ ctx.D.extCoords} → Bool) (i : {w // w ∈ ctx.D.inp.Q}) (n : ℕ) :
    ((Finset.range n).filter fun m => b9Near ctx a ω i m).card ≤ ctx.D.inp.B0 + 1 := by
  set S := (Finset.range n).filter fun m => b9Near ctx a ω i m
  by_cases hne : S.Nonempty
  · set k := S.max' hne
    have hk : k ∈ S := Finset.max'_mem _ hne
    have hkn := (Finset.mem_filter.mp hk).2
    have hle := he5_nearby_rev_steps_card_le ctx a ω k i (b9_spatial_cap ctx a ω hkn.1 k hkn.2.1)
    have hsub : S ⊆ insert k ((Finset.range k).filter fun m =>
      (richRun ctx a m ω).status = HeatStopStatus.active ∧
        match (richRun ctx a m ω).nextPivot with
        | none => False
        | some c => heatIsReversal (ctx.D.inp.b_ext c.1) (ω c) = true ∧ (torusL1Dist L i.1 c.1 : ℝ) ≤ 2 * ctx.D.inp.t ^ (-chiPar)) := by
      intro m hm
      rcases eq_or_lt_of_le (Finset.le_max' S m hm) with h | h
      · exact Finset.mem_insert.mpr (Or.inl h)
      · refine Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr h, ?_⟩)
        obtain ⟨_, hact, c, hc, hr, hd⟩ := (Finset.mem_filter.mp hm).2
        refine ⟨hact, ?_⟩
        rw [hc]; exact ⟨hr, hd⟩
    exact (Finset.card_le_card hsub).trans ((Finset.card_insert_le _ _).trans (Nat.add_le_add_right hle 1))
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne]; simp

open Classical in
lemma b9_ext_card_le (a : HeatBranchAddr ctx.M_init ctx.M_child ctx.J_max)
    {ω : {x // x ∈ ctx.D.extCoords} → Bool} (hω : ω ∉ concreteBranchFail ctx a) {n : ℕ} (hn : n ≤ ctx.N) :
    (((Finset.range n).filter fun m => b9Ext ctx a ω m).card : ℝ) ≤ 3 * ctx.D.inp.t ^ (-(5 / 1000 : ℝ)) := by
  have hsub : ((Finset.range n).filter fun m => b9Ext ctx a ω m) ⊆ extraSteps ctx a ω := fun m hm => by
    have h := Finset.mem_filter.mp hm
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_range.mp h.1) hn), h.2⟩
  have _ := hω
  have h2 := richRun_extraSteps_card_le ctx a ω
  have h3 : (((Finset.range n).filter fun m => b9Ext ctx a ω m).card : ℝ) ≤ ((extraSteps ctx a ω).card : ℝ) :=
    Nat.cast_le.mpr (Finset.card_le_card hsub)
  linarith only [h2, h3, Real.rpow_nonneg ctx.D.inp.ht_pos.le (-(5 / 1000 : ℝ))]

open Classical in
lemma b9_extRev_card_le (a : HeatBranchAddr ctx.M_init ctx.M_child ctx.J_max)
    {ω : {x // x ∈ ctx.D.extCoords} → Bool} (hω : ω ∉ concreteBranchFail ctx a) {n : ℕ} (hn : n ≤ ctx.N) :
    (((Finset.range n).filter fun m => b9ExtRev ctx a ω m).card : ℝ) ≤ ctx.D.inp.t ^ (-(1 / (10 : ℝ) ^ 9)) := by
  by_cases hlate : ctx.D.inp.t ^ aPar < ctx.D.inp.lam
  · have h1 := ((richRun_counters_ok_of_not_fail ctx a hω).2.1 hlate n hn).2.2
    have h2 := (richRun_rev_and_read_counts ctx a ω n).2.1
    refine le_trans (le_of_eq ?_) h1.le
    rw [h2, Finset.card_filter, Nat.cast_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun m _ => ?_
    by_cases hae : (richRun ctx a m ω).status = .active ∧ (richRun ctx a m ω).isExtra = true
    · rw [ite_eq_left hae]
      cases hc : (richRun ctx a m ω).nextPivot with
      | none => simp [b9ExtRev, hc]
      | some c => simp [b9ExtRev, hc, hae.1, hae.2, hlate]
    · rw [ite_eq_right hae, ite_eq_right (fun h : b9ExtRev ctx a ω m => hae ⟨h.2.1, h.2.2.1⟩), Nat.cast_zero]
  · have h0 : ((Finset.range n).filter fun m => b9ExtRev ctx a ω m) = ∅ :=
      Finset.filter_eq_empty_iff.mpr fun m _ h => hlate h.1
    rw [h0]; simp; exact Real.rpow_nonneg ctx.D.inp.ht_pos.le _

/-- Jump bounds for the realized score increment (nearby / off-omission / nonreversing). -/
lemma b9_scoreInc_jumps (a : HeatBranchAddr ctx.M_init ctx.M_child ctx.J_max)
    (ω : {x // x ∈ ctx.D.extCoords} → Bool) {m : ℕ}
    (hact : (richRun ctx a m ω).status = .active) {c : {w // w ∈ ctx.D.extCoords}}
    (hc : (richRun ctx a m ω).nextPivot = some c) (i : {w // w ∈ ctx.D.inp.Q}) :
    (|activeScoreInc ctx a ω m i| ≤ heCsj ctx.D.c_D ctx.D.C_in ctx.D.inp.A_bound * (ctx.D.inp.lam + ctx.l / ctx.D.inp.t)) ∧
    (HeatBranchState.omitNearRev ctx.D i.1 c (ω c) = false →
      |activeScoreInc ctx a ω m i| ≤ heCsj ctx.D.c_D ctx.D.C_in ctx.D.inp.A_bound * ctx.D.inp.t ^ (chiPar * betaPar)) ∧
    (heatIsReversal (ctx.D.inp.b_ext c.1) (ω c) = false →
      |activeScoreInc ctx a ω m i| ≤ heCsj ctx.D.c_D ctx.D.C_in ctx.D.inp.A_bound *
        (Real.sqrt ctx.D.inp.t + ctx.l / Real.sqrt ctx.D.inp.t)) := by
  have ht0 := ctx.D.inp.ht_pos
  have hl_pos : 0 < ctx.l := Real.rpow_pos_of_pos ht0 _
  have hlam := ctx.D.hlam_pos
  have hCsj : 0 < heCsj ctx.D.c_D ctx.D.C_in ctx.D.inp.A_bound :=
    (heConsts_pos ctx.D.hcD_pos ctx.D.hCin_ge1 ctx.D.inp.hA_ge1).2.2.2.2.2.2.2.2.2.2.2.2.1
  have hp := concrete_step_package_at ctx a hact hc
  rw [b7c_activeScoreInc_eq ctx a ω hact hc i]
  by_cases hi : i.1 ∈ ctx.D.inp.A0 \ (ctx.D.inp.B ∪ (insert c (richRun ctx a m ω).readSet).image Subtype.val)
  · rw [ite_eq_left hi, abs_div, abs_of_pos hl_pos]
    exact ⟨hp.2.1 (ω c) i hi, hp.1 (ω c) i hi, hp.2.2.1 (ω c) i hi⟩
  · rw [ite_eq_right hi, abs_zero]
    exact ⟨by positivity, fun _ => by positivity, fun _ => by positivity⟩

open Classical in
/-- Per-step cost of omitted and extra steps. -/
lemma b9_omit_extra_step_le (a : HeatBranchAddr ctx.M_init ctx.M_child ctx.J_max)
    (ω : {x // x ∈ ctx.D.extCoords} → Bool) (i : {w // w ∈ ctx.D.inp.Q}) (m : ℕ) :
    |b7cScoreOmit ctx a ω i m| + |b7cScoreExtra ctx a ω i m| ≤
      heCsj ctx.D.c_D ctx.D.C_in ctx.D.inp.A_bound * (ctx.D.inp.lam + ctx.l / ctx.D.inp.t) *
          (if b9Near ctx a ω i m then 1 else 0) +
        heCsj ctx.D.c_D ctx.D.C_in ctx.D.inp.A_bound * ctx.D.inp.t ^ (chiPar * betaPar) *
          (if b9ExtRev ctx a ω m then 1 else 0) +
        heCsj ctx.D.c_D ctx.D.C_in ctx.D.inp.A_bound * (Real.sqrt ctx.D.inp.t + ctx.l / Real.sqrt ctx.D.inp.t) *
          (if b9Ext ctx a ω m then 1 else 0) := by
  have ht0 := ctx.D.inp.ht_pos
  have hl_pos : 0 < ctx.l := Real.rpow_pos_of_pos ht0 _
  have hlam := ctx.D.hlam_pos
  have hCsj : 0 < heCsj ctx.D.c_D ctx.D.C_in ctx.D.inp.A_bound :=
    (heConsts_pos ctx.D.hcD_pos ctx.D.hCin_ge1 ctx.D.inp.hA_ge1).2.2.2.2.2.2.2.2.2.2.2.2.1
  set J1 := heCsj ctx.D.c_D ctx.D.C_in ctx.D.inp.A_bound * (ctx.D.inp.lam + ctx.l / ctx.D.inp.t) with hJ1
  set J2 := heCsj ctx.D.c_D ctx.D.C_in ctx.D.inp.A_bound * ctx.D.inp.t ^ (chiPar * betaPar) with hJ2
  set J3 := heCsj ctx.D.c_D ctx.D.C_in ctx.D.inp.A_bound * (Real.sqrt ctx.D.inp.t + ctx.l / Real.sqrt ctx.D.inp.t) with hJ3
  have h1 : 0 ≤ J1 := by positivity
  have h2 : 0 ≤ J2 := by positivity
  have h3 : 0 ≤ J3 := by positivity
  have hR : 0 ≤ J1 * (if b9Near ctx a ω i m then (1 : ℝ) else 0) + J2 * (if b9ExtRev ctx a ω m then (1 : ℝ) else 0) +
      J3 * (if b9Ext ctx a ω m then (1 : ℝ) else 0) := by
    refine add_nonneg (add_nonneg ?_ ?_) ?_ <;> refine mul_nonneg (by assumption) ?_ <;> split_ifs <;> norm_num
  by_cases hact : (richRun ctx a m ω).status = .active
  swap
  · have h0 : activeScoreInc ctx a ω m i = 0 := by
      unfold activeScoreInc; dsimp only; rw [ite_eq_right hact]
    have e1 : b7cScoreOmit ctx a ω i m = 0 := by unfold b7cScoreOmit; rw [h0]; split_ifs <;> rfl
    have e2 : b7cScoreExtra ctx a ω i m = 0 := by unfold b7cScoreExtra; rw [h0]; split_ifs <;> rfl
    rw [e1, e2, abs_zero, add_zero]; exact hR
  obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp ((richRun_basic ctx a m ω).2.1 hact).2
  obtain ⟨hj1, hj2, hj3⟩ := b9_scoreInc_jumps ctx a ω hact hc i
  rw [← hJ1] at hj1; rw [← hJ2] at hj2; rw [← hJ3] at hj3
  cases hex : (richRun ctx a m ω).isExtra with
  | false =>
    have e2 : b7cScoreExtra ctx a ω i m = 0 := by unfold b7cScoreExtra; rw [ite_eq_right (by simp [hex])]
    rw [e2, abs_zero, add_zero]
    by_cases hom : HeatBranchState.omitNearRev ctx.D i.1 c (ω c) = true
    · have hN : b9Near ctx a ω i m := by
        have h := of_decide_eq_true hom
        exact ⟨h.1, hact, c, hc, h.2.1, h.2.2⟩
      have e1 : b7cScoreOmit ctx a ω i m = activeScoreInc ctx a ω m i := by
        unfold b7cScoreOmit b7cOmitAt; rw [hc]; exact ite_eq_left ⟨hex, hom⟩
      have hE : ¬ b9Ext ctx a ω m := fun h => by rw [h.2] at hex; cases hex
      have hER : ¬ b9ExtRev ctx a ω m := fun h => by rw [h.2.2.1] at hex; cases hex
      rw [e1, ite_eq_left hN, ite_eq_right hE, ite_eq_right hER]; linarith only [hj1]
    · have e1 : b7cScoreOmit ctx a ω i m = 0 := by
        unfold b7cScoreOmit b7cOmitAt; rw [hc]; exact ite_eq_right (fun h => hom h.2)
      rw [e1, abs_zero]; exact hR
  | true =>
    have e1 : b7cScoreOmit ctx a ω i m = 0 := by unfold b7cScoreOmit; rw [ite_eq_right (by simp [hex])]
    have e2 : b7cScoreExtra ctx a ω i m = activeScoreInc ctx a ω m i := by unfold b7cScoreExtra; rw [ite_eq_left hex]
    have hE : b9Ext ctx a ω m := ⟨hact, hex⟩
    have hlate : ctx.D.inp.t ^ aPar < ctx.D.inp.lam := by
      by_contra hnl
      have := (((richRun_invariant ctx a m ω).hcnts hact).2.2 hnl).2
      rw [hex] at this; cases this
    rw [e1, e2, abs_zero, zero_add]
    by_cases hrv : heatIsReversal (ctx.D.inp.b_ext c.1) (ω c) = true
    · have hER : b9ExtRev ctx a ω m := ⟨hlate, hact, hex, c, hc, hrv⟩
      by_cases hd : (torusL1Dist L i.1 c.1 : ℝ) ≤ 2 * ctx.D.inp.t ^ (-chiPar)
      · have hN : b9Near ctx a ω i m := ⟨hlate, hact, c, hc, hrv, hd⟩
        rw [ite_eq_left hN, ite_eq_left hE, ite_eq_left hER]; linarith only [hj1, h2, h3]
      · have hom : HeatBranchState.omitNearRev ctx.D i.1 c (ω c) = false :=
          decide_eq_false fun h => hd h.2.2
        have hN : ¬ b9Near ctx a ω i m := fun ⟨_, _, c', hc', _, hd'⟩ => by
          rw [hc] at hc'; cases hc'; exact hd hd'
        rw [ite_eq_right hN, ite_eq_left hE, ite_eq_left hER]; linarith only [hj2 hom, h3]
    · have hrv' : heatIsReversal (ctx.D.inp.b_ext c.1) (ω c) = false := by simpa using hrv
      have hN : ¬ b9Near ctx a ω i m := fun ⟨_, _, c', hc', hr', _⟩ => by
        rw [hc] at hc'; cases hc'; exact hrv hr'
      have hER : ¬ b9ExtRev ctx a ω m := fun ⟨_, _, _, c', hc', hr'⟩ => by
        rw [hc] at hc'; cases hc'; exact hrv hr'
      rw [ite_eq_right hN, ite_eq_right hER, ite_eq_left hE]; linarith only [hj3 hrv']

/-- Total cost of omitted and extra steps on every prefix `n ≤ N`: at most `1/8`. -/
lemma b9_omit_extra_sum_le (a : HeatBranchAddr ctx.M_init ctx.M_child ctx.J_max)
    {ω : {x // x ∈ ctx.D.extCoords} → Bool} (hω : ω ∉ concreteBranchFail ctx a)
    (i : {w // w ∈ ctx.D.inp.Q}) {n : ℕ} (hn : n ≤ ctx.N) :
    ∑ m ∈ Finset.range n, (|b7cScoreOmit ctx a ω i m| + |b7cScoreExtra ctx a ω i m|) ≤ 1 / 8 := by
  classical
  have ht0 := ctx.D.inp.ht_pos; have ht1 := ctx.ht1
  have hlam := ctx.D.hlam_pos
  have hsq0 : 0 < Real.sqrt ctx.D.inp.t := Real.sqrt_pos.mpr ht0
  have hl_pos : 0 < ctx.l := Real.rpow_pos_of_pos ht0 _
  have hcp := heConsts_pos ctx.D.hcD_pos ctx.D.hCin_ge1 ctx.D.inp.hA_ge1
  have hCsj : 0 < heCsj ctx.D.c_D ctx.D.C_in ctx.D.inp.A_bound := hcp.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hCj : 0 < heCj ctx.D.c_D ctx.D.C_in ctx.D.inp.A_bound := hcp.2.2.2.2.2.2.1
  have hCpt : 0 < heCpt ctx.D.C_in := hcp.1
  have hSb := he5_S_bounds ctx.D.hcD_pos ctx.D.hCin_ge1 ctx.D.inp.hA_ge1 ht0 ctx.ht_ok
  have hCsjS := hSb.2.2.2.2.2.2.2.2.1
  refine (Finset.sum_le_sum fun m _ => b9_omit_extra_step_le ctx a ω i m).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum,
    Finset.sum_boole, Finset.sum_boole, Finset.sum_boole]
  have hlt : ctx.l / ctx.D.inp.t = ctx.D.inp.t ^ ePar := by
    unfold HeatExecCtx.l; rw [Real.rpow_add ht0, Real.rpow_one, mul_div_cancel_left₀ _ ht0.ne']
  have hls : ctx.l / Real.sqrt ctx.D.inp.t ≤ Real.sqrt ctx.D.inp.t := by
    rw [div_le_iff₀ hsq0, Real.mul_self_sqrt ht0.le]; unfold HeatExecCtx.l
    exact (Real.rpow_le_rpow_of_exponent_ge ht0 ht1 (by unfold ePar; norm_num : (1 : ℝ) ≤ 1 + ePar)).trans_eq (Real.rpow_one _)
  set C := heCsj ctx.D.c_D ctx.D.C_in ctx.D.inp.A_bound
  have hT1 : C * (ctx.D.inp.lam + ctx.l / ctx.D.inp.t) *
      (((Finset.range n).filter fun m => b9Near ctx a ω i m).card : ℝ) ≤ 1 / 32 + 1 / 64 := by
    have hcard : (((Finset.range n).filter fun m => b9Near ctx a ω i m).card : ℝ) ≤ ((2 * ctx.D.inp.B0 + 4 : ℕ) : ℝ) :=
      Nat.cast_le.mpr ((b9_near_card_le ctx a ω i n).trans (by omega))
    have h1 := mul_le_mul_of_nonneg_left hcard (by positivity : 0 ≤ C * (ctx.D.inp.lam + ctx.l / ctx.D.inp.t))
    have hL := (ctx.ht_ok.2.2.2.2.2.2.2.2.2.2.1).trans (min_le_right _ _)
    have h2 : ((2 * ctx.D.inp.B0 + 4 : ℕ) : ℝ) * C * ctx.D.inp.lam ≤ 1 / 32 := by
      refine le_trans ?_ hL
      refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)) hlam.le
      have : 0 ≤ 16 * ctx.D.inp.A_bound ^ 2 * heCpt ctx.D.C_in := by positivity
      linarith only [hCj, this]
    have h3 := b9_absorb_B ctx (x := C) (C := 1) (e := ePar) hCsj.le hCsjS (by norm_num) (by norm_num) (by unfold ePar; norm_num)
    rw [hlt] at h1 ⊢
    linarith only [h1, h2, h3]
  have hT2 : C * ctx.D.inp.t ^ (chiPar * betaPar) *
      (((Finset.range n).filter fun m => b9ExtRev ctx a ω m).card : ℝ) ≤ 1 / 64 := by
    have h1 := mul_le_mul_of_nonneg_left (b9_extRev_card_le ctx a hω hn) (by positivity : 0 ≤ C * ctx.D.inp.t ^ (chiPar * betaPar))
    have h3 := b9_absorb ctx (x := C) (C := 1) (e := chiPar * betaPar + -(1 / (10 : ℝ) ^ 9)) hCsj.le hCsjS (by norm_num) (by norm_num)
      (by unfold chiPar betaPar; norm_num)
    rw [Real.rpow_add ht0] at h3
    linarith only [h1, h3]
  have hT3 : C * (Real.sqrt ctx.D.inp.t + ctx.l / Real.sqrt ctx.D.inp.t) *
      (((Finset.range n).filter fun m => b9Ext ctx a ω m).card : ℝ) ≤ 1 / 64 := by
    have h0 : C * (Real.sqrt ctx.D.inp.t + ctx.l / Real.sqrt ctx.D.inp.t) ≤ C * (2 * Real.sqrt ctx.D.inp.t) :=
      mul_le_mul_of_nonneg_left (by linarith only [hls]) hCsj.le
    have h1 := mul_le_mul h0 (b9_ext_card_le ctx a hω hn) (Nat.cast_nonneg _) (by positivity)
    have h3 := b9_absorb ctx (x := C) (C := 6) (e := (1 : ℝ) / 2 + -(5 / 1000 : ℝ)) hCsj.le hCsjS (by norm_num) (by norm_num)
      (by norm_num)
    rw [Real.rpow_add ht0, ← Real.sqrt_eq_rpow] at h3
    linarith only [h1, h3]
  linarith only [hT1, hT2, hT3]

/-! ### 9a.4 The compensator -/

/-- Pivot defect `‖U_c‖` at step `m` (zero without pivot). -/
def b9U (a : HeatBranchAddr ctx.M_init ctx.M_child ctx.J_max)
    (ω : {x // x ∈ ctx.D.extCoords} → Bool) (m : ℕ) : ℝ :=
  match (richRun ctx a m ω).nextPivot with
  | none => 0
  | some c => ‖heatDefect (ctx.D.inp.b_ext c.1) ctx.D.inp.t (ctx.D.inp.r_ext c.1)
      ((richRun ctx a m ω).G_full (extInQ ctx.D c) (extInQ ctx.D c))‖

/-- `‖h_{i c}‖` at step `m` (zero without pivot). -/
def b9H (a : HeatBranchAddr ctx.M_init ctx.M_child ctx.J_max)
    (ω : {x // x ∈ ctx.D.extCoords} → Bool) (i : {w // w ∈ ctx.D.inp.Q}) (m : ℕ) : ℝ :=
  match (richRun ctx a m ω).nextPivot with
  | none => 0
  | some c => ‖(richRun ctx a m ω).hCur ctx i (extInQ ctx.D c)‖

lemma b9U_nonneg (a : HeatBranchAddr ctx.M_init ctx.M_child ctx.J_max)
    (ω : {x // x ∈ ctx.D.extCoords} → Bool) (m : ℕ) : 0 ≤ b9U ctx a ω m := by
  unfold b9U; split <;> positivity

lemma b9H_nonneg (a : HeatBranchAddr ctx.M_init ctx.M_child ctx.J_max)
    (ω : {x // x ∈ ctx.D.extCoords} → Bool) (i : {w // w ∈ ctx.D.inp.Q}) (m : ℕ) : 0 ≤ b9H ctx a ω i m := by
  unfold b9H; split <;> positivity

lemma b9U_sq_sum_le (a : HeatBranchAddr ctx.M_init ctx.M_child ctx.J_max)
    (ω : {x // x ∈ ctx.D.extCoords} → Bool) :
    ∑ m ∈ primSteps ctx a ω, b9U ctx a ω m ^ 2 ≤ ctx.D.inp.t ^ (-1 + (26 / 100 : ℝ) * deltaPar) := by
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun m _ => ?_)) (richRun_primDefectSq_sum_le ctx a ω)
  unfold b9U; cases (richRun ctx a m ω).nextPivot <;> simp

lemma b9H_sq_sum_le (a : HeatBranchAddr ctx.M_init ctx.M_child ctx.J_max)
    (ω : {x // x ∈ ctx.D.extCoords} → Bool) (i : {w // w ∈ ctx.D.inp.Q}) :
    ∑ m ∈ primSteps ctx a ω, b9H ctx a ω i m ^ 2 ≤
      (2 * ctx.D.inp.A_bound) ^ 2 * ctx.D.inp.t ^ ((32 / 100 : ℝ) * deltaPar) := by
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun m _ => ?_)) (richRun_hCur_sq_sum_le ctx a ω i)
  unfold b9H; cases (richRun ctx a m ω).nextPivot <;> simp

/-- The bracket of the bound for the mean score increment at step `m`. -/
def b9E (a : HeatBranchAddr ctx.M_init ctx.M_child ctx.J_max)
    (ω : {x // x ∈ ctx.D.extCoords} → Bool) (i : {w // w ∈ ctx.D.inp.Q}) (m : ℕ) : ℝ :=
  Real.sqrt ctx.D.inp.t * (b9U ctx a ω m + ctx.D.inp.t) * b9H ctx a ω i m + b9H ctx a ω i m ^ 2 +
    ctx.l * (b9U ctx a ω m + ctx.D.inp.t ^ (-nuPar) * ctx.D.inp.t) +
    ctx.l * b9H ctx a ω i m / Real.sqrt ctx.D.inp.t + ctx.l ^ 2 / ctx.D.inp.t

lemma b9E_nonneg (a : HeatBranchAddr ctx.M_init ctx.M_child ctx.J_max)
    (ω : {x // x ∈ ctx.D.extCoords} → Bool) (i : {w // w ∈ ctx.D.inp.Q}) (m : ℕ) : 0 ≤ b9E ctx a ω i m := by
  have ht0 := ctx.D.inp.ht_pos
  have hl_pos : 0 < ctx.l := Real.rpow_pos_of_pos ht0 _
  have h1 := b9U_nonneg ctx a ω m; have h2 := b9H_nonneg ctx a ω i m
  unfold b9E; positivity

/-- Its sum: `∑_{prim} E ≤ 7 (2A)² t^{.29 δ}`. -/
lemma b9E_sum_le (a : HeatBranchAddr ctx.M_init ctx.M_child ctx.J_max)
    (ω : {x // x ∈ ctx.D.extCoords} → Bool) (i : {w // w ∈ ctx.D.inp.Q}) :
    ∑ m ∈ primSteps ctx a ω, b9E ctx a ω i m ≤
      7 * ((2 * ctx.D.inp.A_bound) ^ 2 * ctx.D.inp.t ^ ((29 / 100 : ℝ) * deltaPar)) := by
  have ht0 := ctx.D.inp.ht_pos; have ht1 := ctx.ht1; have hA := ctx.D.inp.hA_ge1
  have hl_pos : 0 < ctx.l := Real.rpow_pos_of_pos ht0 _
  set P := primSteps ctx a ω
  set t := ctx.D.inp.t
  set K := 2 * ctx.D.inp.A_bound
  have hK1 : 1 ≤ K := by dsimp only [K]; linarith only [hA]
  have hKK : K ≤ K ^ 2 := by nlinarith only [hK1]
  have h1K : 1 ≤ K ^ 2 := by nlinarith only [hK1]
  set T := t ^ ((29 / 100 : ℝ) * deltaPar)
  have hT0 : 0 < T := Real.rpow_pos_of_pos ht0 _
  have hpw : ∀ e : ℝ, (29 / 100 : ℝ) * deltaPar ≤ e → t ^ e ≤ T := fun e he =>
    Real.rpow_le_rpow_of_exponent_ge ht0 ht1 he
  have hcard : (P.card : ℝ) ≤ t ^ (-(1 + ehPar)) :=
    (Nat.cast_le.mpr ((Finset.card_le_card (Finset.filter_subset _ _)).trans_eq (Finset.card_range ctx.N))).trans
      (Nat.floor_le (Real.rpow_nonneg ht0.le _))
  have hsN : Real.sqrt (P.card : ℝ) ≤ t ^ (-(1 + ehPar) / 2) := by
    refine (Real.sqrt_le_sqrt hcard).trans_eq ?_
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul ht0.le]; congr 1; ring
  have hsU : Real.sqrt (∑ m ∈ P, b9U ctx a ω m ^ 2) ≤ t ^ ((-1 + (26 / 100 : ℝ) * deltaPar) / 2) := by
    refine (Real.sqrt_le_sqrt (b9U_sq_sum_le ctx a ω)).trans_eq ?_
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul ht0.le]; congr 1; ring
  have hsH : Real.sqrt (∑ m ∈ P, b9H ctx a ω i m ^ 2) ≤ K * t ^ ((16 / 100 : ℝ) * deltaPar) := by
    refine (Real.sqrt_le_sqrt (b9H_sq_sum_le ctx a ω i)).trans_eq ?_
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by linarith only [hA]), Real.sqrt_eq_rpow, ← Real.rpow_mul ht0.le]
    congr 2; ring
  have hUH : ∑ m ∈ P, b9U ctx a ω m * b9H ctx a ω i m ≤ t ^ ((-1 + (26 / 100 : ℝ) * deltaPar) / 2) * (K * t ^ ((16 / 100 : ℝ) * deltaPar)) :=
    (Real.sum_mul_le_sqrt_mul_sqrt _ _ _).trans (mul_le_mul hsU hsH (Real.sqrt_nonneg _) (by positivity))
  have hUs : ∑ m ∈ P, b9U ctx a ω m ≤ t ^ (-(1 + ehPar) / 2) * t ^ ((-1 + (26 / 100 : ℝ) * deltaPar) / 2) := by
    have h := Real.sum_mul_le_sqrt_mul_sqrt P (fun _ => (1 : ℝ)) (b9U ctx a ω)
    simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at h
    exact h.trans (mul_le_mul hsN hsU (Real.sqrt_nonneg _) (by positivity))
  have hHs : ∑ m ∈ P, b9H ctx a ω i m ≤ t ^ (-(1 + ehPar) / 2) * (K * t ^ ((16 / 100 : ℝ) * deltaPar)) := by
    have h := Real.sum_mul_le_sqrt_mul_sqrt P (fun _ => (1 : ℝ)) (b9H ctx a ω i)
    simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at h
    exact h.trans (mul_le_mul hsN hsH (Real.sqrt_nonneg _) (by positivity))
  have hsplit : ∑ m ∈ P, b9E ctx a ω i m =
      Real.sqrt t * (∑ m ∈ P, b9U ctx a ω m * b9H ctx a ω i m) + Real.sqrt t * t * (∑ m ∈ P, b9H ctx a ω i m) +
      (∑ m ∈ P, b9H ctx a ω i m ^ 2) + ctx.l * (∑ m ∈ P, b9U ctx a ω m) +
      (P.card : ℝ) * (ctx.l * (t ^ (-nuPar) * t)) + ctx.l / Real.sqrt t * (∑ m ∈ P, b9H ctx a ω i m) +
      (P.card : ℝ) * (ctx.l ^ 2 / t) := by
    rw [← nsmul_eq_mul, ← nsmul_eq_mul, ← Finset.sum_const, ← Finset.sum_const]
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    unfold b9E; ring
  have hsqt : Real.sqrt t = t ^ ((1 : ℝ) / 2) := Real.sqrt_eq_rpow t
  have hl_eq : ctx.l = t ^ (1 + ePar) := rfl
  have a1 : Real.sqrt t * (∑ m ∈ P, b9U ctx a ω m * b9H ctx a ω i m) ≤ K ^ 2 * T := by
    refine (mul_le_mul_of_nonneg_left hUH (Real.sqrt_nonneg _)).trans ?_
    have e : Real.sqrt t * (t ^ ((-1 + (26 / 100 : ℝ) * deltaPar) / 2) * (K * t ^ ((16 / 100 : ℝ) * deltaPar))) =
        K * t ^ ((1 : ℝ) / 2 + (-1 + (26 / 100 : ℝ) * deltaPar) / 2 + (16 / 100 : ℝ) * deltaPar) := by
      rw [hsqt, Real.rpow_add ht0, Real.rpow_add ht0]; ring
    rw [e]; exact mul_le_mul hKK (hpw _ (by linarith)) (by positivity) (by positivity)
  have a2 : Real.sqrt t * t * (∑ m ∈ P, b9H ctx a ω i m) ≤ K ^ 2 * T := by
    refine (mul_le_mul_of_nonneg_left hHs (by positivity)).trans ?_
    have e : Real.sqrt t * t * (t ^ (-(1 + ehPar) / 2) * (K * t ^ ((16 / 100 : ℝ) * deltaPar))) =
        K * t ^ ((1 : ℝ) / 2 + 1 + -(1 + ehPar) / 2 + (16 / 100 : ℝ) * deltaPar) := by
      rw [hsqt, Real.rpow_add ht0, Real.rpow_add ht0, Real.rpow_add ht0, Real.rpow_one]; ring
    rw [e]; exact mul_le_mul hKK (hpw _ (by unfold ehPar deltaPar; norm_num)) (by positivity) (by positivity)
  have a3 : (∑ m ∈ P, b9H ctx a ω i m ^ 2) ≤ K ^ 2 * T :=
    (b9H_sq_sum_le ctx a ω i).trans (mul_le_mul_of_nonneg_left (hpw _ (by unfold deltaPar; norm_num)) (sq_nonneg _))
  have hTK : T ≤ K ^ 2 * T := le_mul_of_one_le_left hT0.le h1K
  have a4 : ctx.l * (∑ m ∈ P, b9U ctx a ω m) ≤ K ^ 2 * T := by
    refine (mul_le_mul_of_nonneg_left hUs hl_pos.le).trans (le_trans ?_ hTK)
    rw [hl_eq, ← Real.rpow_add ht0, ← Real.rpow_add ht0]
    exact hpw _ (by unfold ePar ehPar deltaPar; norm_num)
  have a5 : (P.card : ℝ) * (ctx.l * (t ^ (-nuPar) * t)) ≤ K ^ 2 * T := by
    refine (mul_le_mul_of_nonneg_right hcard (by positivity)).trans (le_trans ?_ hTK)
    have e : t ^ (-(1 + ehPar)) * (ctx.l * (t ^ (-nuPar) * t)) = t ^ (-(1 + ehPar) + (1 + ePar) + -nuPar + 1) := by
      rw [hl_eq, Real.rpow_add ht0 (-(1 + ehPar) + (1 + ePar) + -nuPar) 1, Real.rpow_add ht0 (-(1 + ehPar) + (1 + ePar)) (-nuPar),
        Real.rpow_add ht0 (-(1 + ehPar)) (1 + ePar), Real.rpow_one]; ring
    rw [e]; exact hpw _ (by unfold ePar ehPar deltaPar nuPar; norm_num)
  have a6 : ctx.l / Real.sqrt t * (∑ m ∈ P, b9H ctx a ω i m) ≤ K ^ 2 * T := by
    refine (mul_le_mul_of_nonneg_left hHs (by positivity)).trans ?_
    have e : ctx.l / Real.sqrt t * (t ^ (-(1 + ehPar) / 2) * (K * t ^ ((16 / 100 : ℝ) * deltaPar))) =
        K * t ^ ((1 + ePar) - (1 : ℝ) / 2 + -(1 + ehPar) / 2 + (16 / 100 : ℝ) * deltaPar) := by
      rw [hl_eq, hsqt, ← Real.rpow_sub ht0,
        Real.rpow_add ht0 ((1 + ePar) - (1 : ℝ) / 2 + -(1 + ehPar) / 2) ((16 / 100 : ℝ) * deltaPar),
        Real.rpow_add ht0 ((1 + ePar) - (1 : ℝ) / 2) (-(1 + ehPar) / 2)]; ring
    rw [e]; exact mul_le_mul hKK (hpw _ (by unfold ePar ehPar deltaPar; norm_num)) (by positivity) (by positivity)
  have a7 : (P.card : ℝ) * (ctx.l ^ 2 / t) ≤ K ^ 2 * T := by
    refine (mul_le_mul_of_nonneg_right hcard (by positivity)).trans (le_trans ?_ hTK)
    have e : t ^ (-(1 + ehPar)) * (ctx.l ^ 2 / t) = t ^ (-(1 + ehPar) + ((1 + ePar) + (1 + ePar) - 1)) := by
      rw [hl_eq, Real.rpow_add ht0 (-(1 + ehPar)) ((1 + ePar) + (1 + ePar) - 1), Real.rpow_sub ht0,
        Real.rpow_add ht0 (1 + ePar) (1 + ePar), Real.rpow_one, sq]
    rw [e]; exact hpw _ (by unfold ePar ehPar deltaPar; norm_num)
  rw [hsplit]; linarith only [a1, a2, a3, a4, a5, a6, a7]

open Classical in
/-- Per-step bound of the score compensator: the bracket `b9E` plus the late omitted mean. -/
lemma b9_comp_step_le (a : HeatBranchAddr ctx.M_init ctx.M_child ctx.J_max)
    (ω : {x // x ∈ ctx.D.extCoords} → Bool) (i : {w // w ∈ ctx.D.inp.Q}) (m : ℕ) :
    |b7cScoreComp ctx a ω i m| ≤
      (if (richRun ctx a m ω).status = .active ∧ (richRun ctx a m ω).isExtra = false then
        heCsm ctx.D.c_D ctx.D.C_in ctx.D.inp.A_bound * b9E ctx a ω i m else 0) +
      (ctx.D.inp.t / ctx.D.inp.lam ^ 2) *
        (heCsj ctx.D.c_D ctx.D.C_in ctx.D.inp.A_bound * (ctx.D.inp.lam + ctx.l / ctx.D.inp.t)) *
        (if ctx.D.inp.t ^ aPar < ctx.D.inp.lam ∧ (richRun ctx a m ω).status = .active ∧ (richRun ctx a m ω).isExtra = false ∧
          (match (richRun ctx a m ω).nextPivot with
            | none => False
            | some c => (torusL1Dist L i.1 c.1 : ℝ) ≤ 2 * ctx.D.inp.t ^ (-chiPar)) then 1 else 0) := by
  have ht0 := ctx.D.inp.ht_pos
  have hl_pos : 0 < ctx.l := Real.rpow_pos_of_pos ht0 _
  have hlam := ctx.D.hlam_pos
  have hcp := heConsts_pos ctx.D.hcD_pos ctx.D.hCin_ge1 ctx.D.inp.hA_ge1
  have hCsj : 0 < heCsj ctx.D.c_D ctx.D.C_in ctx.D.inp.A_bound := hcp.2.2.2.2.2.2.2.2.2.2.2.2.1
  set J1 := heCsj ctx.D.c_D ctx.D.C_in ctx.D.inp.A_bound * (ctx.D.inp.lam + ctx.l / ctx.D.inp.t) with hJ1
  have hJ1n : 0 ≤ J1 := by positivity
  have hq : 0 ≤ ctx.D.inp.t / ctx.D.inp.lam ^ 2 := by positivity
  have hE := b9E_nonneg ctx a ω i m
  have hCsm : 0 ≤ heCsm ctx.D.c_D ctx.D.C_in ctx.D.inp.A_bound := by
    have := hcp.2.1; have := hcp.2.2.2.2.1; have := hcp.2.2.2.2.2.2.2.2.2.2.1; have := hcp.2.2.2.2.2.2.2.2.2.2.2.1
    have := ctx.D.hcD_pos; have := ctx.D.hCin_ge1
    unfold heCsm; positivity
  have hnc := concreteProc_nextCoord_eq ctx a m ω
  by_cases hae : (richRun ctx a m ω).status = .active ∧ (richRun ctx a m ω).isExtra = false
  swap
  · have h0 : b7cScoreComp ctx a ω i m = 0 := by
      unfold b7cScoreComp AdaptiveQueryProcess.stepMeanVec
      have hz : ∀ s, concreteRawScore ctx a i ((mkConcreteHeatProc ctx a).run m ω) s = 0 := fun s => by
        unfold concreteRawScore; rw [concreteProc_run_eq_proj]; exact ite_eq_right hae
      cases (mkConcreteHeatProc ctx a).nextCoord ((mkConcreteHeatProc ctx a).run m ω) with
      | none => simp
      | some c => simp [hz]
    rw [h0, abs_zero, ite_eq_right hae, zero_add]
    exact mul_nonneg (mul_nonneg hq hJ1n) (by split_ifs <;> norm_num)
  obtain ⟨hact, hex⟩ := hae
  obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp ((richRun_basic ctx a m ω).2.1 hact).2
  rw [ite_eq_left hact, hc] at hnc
  have hrec : recoverRich ctx a ((mkConcreteHeatProc ctx a).run m ω) = richRun ctx a m ω := by
    rw [concreteProc_run_eq_proj]; exact recoverRich_proj_eq ctx a m ω hact
  have hst : ((mkConcreteHeatProc ctx a).run m ω).status = .active ∧ ((mkConcreteHeatProc ctx a).run m ω).isExtra = false := by
    rw [concreteProc_run_eq_proj]; exact ⟨hact, hex⟩
  rw [ite_eq_left ⟨hact, hex⟩, hc]
  have hp := concrete_step_package_at ctx a hact hc
  have hpw := he5_step_pointwise ctx a ω hact hc
  dsimp only at hp hpw
  set r := richRun ctx a m ω with hr_def
  let X : Bool → ℝ := fun s =>
    (ctx.safeRowScore ((insert c r.readSet).image Subtype.val)
        (Function.update r.yCur c.1 (((if s then heatTargetMag ctx.D.inp.lam ctx.D.inp.t_f else -heatTargetMag ctx.D.inp.lam ctx.D.inp.t_f : ℝ) : ℂ)))
        (heatUpdatedG r.G_full (extInQ ctx.D c)
          (heatXi ctx.D.inp.t (heatDelta (ctx.D.inp.b_ext c.1) ctx.D.inp.lam ctx.D.inp.t_f s) (ctx.D.inp.r_ext c.1)))
        r.beta (r.rho0 * r.tau) i -
      ctx.safeRowScore r.T_ext r.yCur r.G_full r.beta (r.rho0 * r.tau) i) / ctx.l
  by_cases hi : i.1 ∈ ctx.D.inp.A0 \ (ctx.D.inp.B ∪ (insert c r.readSet).image Subtype.val)
  swap
  · have h0 : b7cScoreComp ctx a ω i m = 0 := by
      unfold b7cScoreComp AdaptiveQueryProcess.stepMeanVec
      have hz : ∀ s, concreteRawScore ctx a i ((mkConcreteHeatProc ctx a).run m ω) s = 0 := fun s => by
        unfold concreteRawScore; rw [ite_eq_left hst, hnc]; dsimp only; rw [hrec]
        exact ite_eq_right (fun h => hi h.2)
      rw [hnc]; simp [hz]
    rw [h0, abs_zero]
    exact add_nonneg (mul_nonneg hCsm hE) (mul_nonneg (mul_nonneg hq hJ1n) (by split_ifs <;> norm_num))
  have hraw : ∀ s, concreteRawScore ctx a i ((mkConcreteHeatProc ctx a).run m ω) s =
      ((if HeatBranchState.omitNearRev ctx.D i.1 c s = false then X s else 0 : ℝ) : ℂ) := fun s => by
    unfold concreteRawScore; rw [ite_eq_left hst, hnc]; dsimp only; rw [hrec]
    by_cases ho : HeatBranchState.omitNearRev ctx.D i.1 c s = false
    · rw [ite_eq_left ⟨ho, hi⟩, ite_eq_left ho]
    · rw [ite_eq_right (fun h => ho h.1), ite_eq_right ho]; simp
  have hcomp : b7cScoreComp ctx a ω i m =
      ∑ s : Bool, ctx.P_ext.margin c s * X s -
      ∑ s : Bool, ctx.P_ext.margin c s * (if HeatBranchState.omitNearRev ctx.D i.1 c s = false then 0 else X s) := by
    unfold b7cScoreComp AdaptiveQueryProcess.stepMeanVec
    rw [hnc]; dsimp only
    simp_rw [hraw]
    rw [← Finset.sum_sub_distrib, Complex.re_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [← Complex.ofReal_mul, Complex.ofReal_re]
    split_ifs <;> ring
  have hm1 : |∑ s : Bool, ctx.P_ext.margin c s * X s| ≤
      heCsm ctx.D.c_D ctx.D.C_in ctx.D.inp.A_bound * b9E ctx a ω i m := by
    have hEq : b9E ctx a ω i m =
        Real.sqrt ctx.D.inp.t * (‖heatDefect (ctx.D.inp.b_ext c.1) ctx.D.inp.t (ctx.D.inp.r_ext c.1)
            (r.G_full (extInQ ctx.D c) (extInQ ctx.D c))‖ + ctx.D.inp.t) * ‖r.hCur ctx i (extInQ ctx.D c)‖ +
            ‖r.hCur ctx i (extInQ ctx.D c)‖ ^ 2 +
            ctx.l * (‖heatDefect (ctx.D.inp.b_ext c.1) ctx.D.inp.t (ctx.D.inp.r_ext c.1)
              (r.G_full (extInQ ctx.D c) (extInQ ctx.D c))‖ + ctx.D.inp.t ^ (-nuPar) * ctx.D.inp.t) +
            ctx.l * ‖r.hCur ctx i (extInQ ctx.D c)‖ / Real.sqrt ctx.D.inp.t + ctx.l ^ 2 / ctx.D.inp.t := by
      unfold b9E b9U b9H; rw [← hr_def, hc]
    rw [hEq]; exact hp.2.2.2.2.1 i hi
  have hXb : ∀ s, |X s| ≤ J1 := fun s => by
    dsimp only [X]; rw [abs_div, abs_of_pos hl_pos]; exact hp.2.1 s i hi
  have hm2 : |∑ s : Bool, ctx.P_ext.margin c s * (if HeatBranchState.omitNearRev ctx.D i.1 c s = false then 0 else X s)| ≤
      (ctx.D.inp.t / ctx.D.inp.lam ^ 2) * J1 *
        (if ctx.D.inp.t ^ aPar < ctx.D.inp.lam ∧ r.status = .active ∧ r.isExtra = false ∧
          ((torusL1Dist L i.1 c.1 : ℝ) ≤ 2 * ctx.D.inp.t ^ (-chiPar)) then 1 else 0) := by
    by_cases hN : ctx.D.inp.t ^ aPar < ctx.D.inp.lam ∧ r.status = .active ∧ r.isExtra = false ∧
          ((torusL1Dist L i.1 c.1 : ℝ) ≤ 2 * ctx.D.inp.t ^ (-chiPar))
    · rw [ite_eq_left hN, mul_one]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have h1 : ∀ s : Bool, |ctx.P_ext.margin c s * (if HeatBranchState.omitNearRev ctx.D i.1 c s = false then 0 else X s)| ≤
          (ctx.P_ext.margin c s * (if heatIsReversal (ctx.D.inp.b_ext c.1) s then (1 : ℝ) else 0)) * J1 := fun s => by
        have hmn := ctx.P_ext.margin_nonneg c s
        rw [abs_mul, abs_of_nonneg hmn, mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ hmn
        by_cases ho : HeatBranchState.omitNearRev ctx.D i.1 c s = false
        · rw [ite_eq_left ho, abs_zero]; exact mul_nonneg (by split_ifs <;> norm_num) hJ1n
        · rw [ite_eq_right ho]
          have ho' : HeatBranchState.omitNearRev ctx.D i.1 c s = true := by simpa using ho
          rw [ite_eq_left (of_decide_eq_true ho').2.1, one_mul]; exact hXb s
      refine (Finset.sum_le_sum fun s _ => h1 s).trans ?_
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right hpw.1 hJ1n
    · rw [ite_eq_right hN, mul_zero]
      refine le_of_eq ?_
      rw [Finset.sum_eq_zero, abs_zero]
      intro s _
      have ho : HeatBranchState.omitNearRev ctx.D i.1 c s = false :=
        decide_eq_false fun h => hN ⟨h.1, hact, hex, h.2.2⟩
      rw [ite_eq_left ho, mul_zero]
  rw [hcomp]
  exact (abs_sub _ _).trans (add_le_add hm1 hm2)

/-- The compensator costs at most `1/8` on every prefix. -/
lemma b9_comp_sum_le (a : HeatBranchAddr ctx.M_init ctx.M_child ctx.J_max)
    (ω : {x // x ∈ ctx.D.extCoords} → Bool) (i : {w // w ∈ ctx.D.inp.Q}) {n : ℕ} (hn : n ≤ ctx.N) :
    ∑ m ∈ Finset.range n, |b7cScoreComp ctx a ω i m| ≤ 1 / 8 := by
  classical
  have ht0 := ctx.D.inp.ht_pos; have ht1 := ctx.ht1
  have hlam := ctx.D.hlam_pos
  have hl_pos : 0 < ctx.l := Real.rpow_pos_of_pos ht0 _
  have hcp := heConsts_pos ctx.D.hcD_pos ctx.D.hCin_ge1 ctx.D.inp.hA_ge1
  have hCsj : 0 < heCsj ctx.D.c_D ctx.D.C_in ctx.D.inp.A_bound := hcp.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hSb := he5_S_bounds ctx.D.hcD_pos ctx.D.hCin_ge1 ctx.D.inp.hA_ge1 ht0 ctx.ht_ok
  have hCsjS := hSb.2.2.2.2.2.2.2.2.1
  have hCsm : 0 ≤ heCsm ctx.D.c_D ctx.D.C_in ctx.D.inp.A_bound := by
    have := hcp.2.1; have := hcp.2.2.2.2.1; have := hcp.2.2.2.2.2.2.2.2.2.2.1; have := hcp.2.2.2.2.2.2.2.2.2.2.2.1
    have := ctx.D.hcD_pos; have := ctx.D.hCin_ge1
    unfold heCsm; positivity
  refine (Finset.sum_le_sum fun m _ => b9_comp_step_le ctx a ω i m).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_boole, ← Finset.sum_filter, ← Finset.mul_sum]
  have hA : heCsm ctx.D.c_D ctx.D.C_in ctx.D.inp.A_bound *
      (∑ m ∈ (Finset.range n).filter (fun m => (richRun ctx a m ω).status = .active ∧ (richRun ctx a m ω).isExtra = false),
        b9E ctx a ω i m) ≤ 7 / 100 := by
    have hsub : (Finset.range n).filter (fun m => (richRun ctx a m ω).status = .active ∧ (richRun ctx a m ω).isExtra = false) ⊆
        primSteps ctx a ω := Finset.filter_subset_filter _ (Finset.range_mono hn)
    have h1 := (Finset.sum_le_sum_of_subset_of_nonneg hsub fun m _ _ => b9E_nonneg ctx a ω i m).trans (b9E_sum_le ctx a ω i)
    have h2 := mul_le_mul_of_nonneg_left h1 hCsm
    have h3 := he5_heCsm_absorb ctx
    linarith only [h2, h3]
  refine (add_le_add hA (b := (_ : ℝ)) (d := 1 / 64) ?_).trans (by norm_num)
  by_cases hlate : ctx.D.inp.t ^ aPar < ctx.D.inp.lam
  · have hcard : (((Finset.range n).filter fun m => ctx.D.inp.t ^ aPar < ctx.D.inp.lam ∧
          (richRun ctx a m ω).status = .active ∧ (richRun ctx a m ω).isExtra = false ∧
          (match (richRun ctx a m ω).nextPivot with
            | none => False
            | some c => (torusL1Dist L i.1 c.1 : ℝ) ≤ 2 * ctx.D.inp.t ^ (-chiPar))).card : ℝ) ≤
        125 * ctx.D.inp.t ^ (-3 * chiPar) := by
      refine le_trans (Nat.cast_le.mpr (Finset.card_le_card fun m hm => ?_)) (he5_near_prim_card_le ctx a ω n i.1)
      have h := Finset.mem_filter.mp hm
      exact Finset.mem_filter.mpr ⟨h.1, h.2.2⟩
    have hta : 0 < ctx.D.inp.t ^ aPar := Real.rpow_pos_of_pos ht0 _
    have hlam1 : ctx.D.inp.lam ≤ 1 := (ctx.ht_ok.2.1.trans (min_le_left _ _)).trans (by norm_num)
    have hq : ctx.D.inp.t / ctx.D.inp.lam ^ 2 ≤ ctx.D.inp.t ^ (1 - 2 * aPar) := by
      rw [div_le_iff₀ (by positivity)]
      have h1 : (ctx.D.inp.t ^ aPar) ^ 2 ≤ ctx.D.inp.lam ^ 2 := pow_le_pow_left₀ hta.le hlate.le 2
      have h2 := mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg ht0.le (1 - 2 * aPar))
      have e : ctx.D.inp.t ^ (1 - 2 * aPar) * (ctx.D.inp.t ^ aPar) ^ 2 = ctx.D.inp.t := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul ht0.le, ← Real.rpow_add ht0]
        have : 1 - 2 * aPar + aPar * ((2 : ℕ) : ℝ) = 1 := by push_cast; ring
        rw [this, Real.rpow_one]
      linarith only [h2, e]
    have hlt : ctx.l / ctx.D.inp.t ≤ 1 := by
      rw [div_le_one ht0]; unfold HeatExecCtx.l
      exact (Real.rpow_le_rpow_of_exponent_ge ht0 ht1 (by unfold ePar; norm_num : (1 : ℝ) ≤ 1 + ePar)).trans_eq (Real.rpow_one _)
    have hJ : heCsj ctx.D.c_D ctx.D.C_in ctx.D.inp.A_bound * (ctx.D.inp.lam + ctx.l / ctx.D.inp.t) ≤
        heCsj ctx.D.c_D ctx.D.C_in ctx.D.inp.A_bound * 2 := mul_le_mul_of_nonneg_left (by linarith only [hlam1, hlt]) hCsj.le
    have h1 := mul_le_mul (mul_le_mul hq hJ (by positivity) (by positivity)) hcard (Nat.cast_nonneg _) (by positivity)
    refine h1.trans ?_
    have h3 := b9_absorb ctx (x := heCsj ctx.D.c_D ctx.D.C_in ctx.D.inp.A_bound) (C := 250) (e := (1 - 2 * aPar) + -3 * chiPar)
      hCsj.le hCsjS (by norm_num) (by norm_num) (by unfold aPar chiPar; norm_num)
    rw [Real.rpow_add ht0] at h3
    linarith only [h3]
  · rw [Finset.filter_eq_empty_iff.mpr fun m _ h => hlate h.1]; simp

/-! ### 9a.5 Discharge of `P4CostBounds` -/

/-- **`P4CostBounds` holds off the fail event**. -/
theorem p4CostBounds_of_not_fail (a : HeatBranchAddr ctx.M_init ctx.M_child ctx.J_max)
    {ω : {x // x ∈ ctx.D.extCoords} → Bool} (hω : ω ∉ concreteBranchFail ctx a) : P4CostBounds ctx a ω where
  hcomp i n hn := (Finset.abs_sum_le_sum_abs _ _).trans ((b9_comp_sum_le ctx a ω i hn).trans (by norm_num))
  homit i n hn := (Finset.abs_sum_le_sum_abs _ _).trans
    (((Finset.sum_le_sum fun _ _ => le_add_of_nonneg_right (abs_nonneg _)).trans
      (b9_omit_extra_sum_le ctx a hω i hn)).trans (by norm_num))
  hextra i n hn := (Finset.abs_sum_le_sum_abs _ _).trans
    (((Finset.sum_le_sum fun _ _ => le_add_of_nonneg_left (abs_nonneg _)).trans
      (b9_omit_extra_sum_le ctx a hω i hn)).trans (by norm_num))

/-- **Stop P4 never fires** on the prospective state, off `concreteBranchFail ctx a`. -/
theorem richRun_P4_mid_of_not_fail (a : HeatBranchAddr ctx.M_init ctx.M_child ctx.J_max)
    {ω : {x // x ∈ ctx.D.extCoords} → Bool} (hω : ω ∉ concreteBranchFail ctx a) {k : ℕ}
    (hact : (richRun ctx a k ω).status = .active) {c : {w // w ∈ ctx.D.extCoords}}
    (hc : (richRun ctx a k ω).nextPivot = some c) :
    checkP4 ctx (richStepMid ctx (richRun ctx a k ω) c (ω c)).T_ext
        (richStepMid ctx (richRun ctx a k ω) c (ω c)).yCur
        (richStepMid ctx (richRun ctx a k ω) c (ω c)).G_full
        (richStepMid ctx (richRun ctx a k ω) c (ω c)).beta
        ((richStepMid ctx (richRun ctx a k ω) c (ω c)).rho0 * (richStepMid ctx (richRun ctx a k ω) c (ω c)).tau) = true :=
  (richRun_P4_of_not_fail ctx a hω (p4CostBounds_of_not_fail ctx a hω) hact hc).2

end P4Costs

end

end Anderson3D.HeatExec
