import Anderson3D.GapBIn12

/-!
# Part B inputs, section 13: Hilbert-Schmidt and diagonal bounds, sites outside `K`

* `far_sum_le`  : a telescoped increment with an endpoint outside `K` is at most `t^{400}`.
* `hs_sum_le`   : the `ℓ²` norm over the pairs of unread exterior sites of `√t` times the telescoped
  increments is at most `(1/6) t^{-(1 + δ/2)/2}`.
* `diag_sum_le` : at an unread exterior site the telescoped diagonal increment is the diagonal martingale
  up to `b9W` and `t^{0.31 δ}`.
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
  {a : HeatBranchAddr ctx.M_init ctx.M_child ctx.J_max} {ω : {x // x ∈ ctx.D.extCoords} → Bool}

/-- Absorption of up to four structural constants into a small power. -/
lemma absorb4 {x C e tg : ℝ} (hC0 : 0 ≤ C) (hC : C ≤ (10 : ℝ) ^ 7) (hx : x ≤ C * b9S ctx ^ 4)
    (he : tg + 2 / (10 : ℝ) ^ 26 ≤ e) : x * ctx.D.inp.t ^ e ≤ 1 / 64 * ctx.D.inp.t ^ tg := by
  have ht0 := ctx.D.inp.ht_pos
  have hSb := he5_S_bounds ctx.D.hcD_pos ctx.D.hCin_ge1 ctx.D.inp.hA_ge1 ht0 ctx.ht_ok
  have hS : (17 : ℝ) ≤ b9S ctx := hSb.1
  exact (mul_le_mul_of_nonneg_right hx (Real.rpow_nonneg ht0.le _)).trans
    (he5_absorb_S4_plain (S := b9S ctx) (B0 := ctx.D.inp.B0) ht0 ctx.ht1 (by linarith only [hS]) hC0 hSb.2.1
      hSb.2.2.1 he hC)

/-- Products of up to four structural constants. -/
lemma prod4_le {x y z w : ℝ} (hx0 : 0 ≤ x) (hy0 : 0 ≤ y) (hz0 : 0 ≤ z) (hw0 : 0 ≤ w)
    (hx : x ≤ b9S ctx) (hy : y ≤ b9S ctx) (hz : z ≤ b9S ctx) (hw : w ≤ b9S ctx) :
    x * y * z * w ≤ b9S ctx ^ 4 := by
  have hS : 0 ≤ b9S ctx := hx0.trans hx
  calc x * y * z * w ≤ b9S ctx * b9S ctx * b9S ctx * b9S ctx :=
        mul_le_mul (mul_le_mul (mul_le_mul hx hy hy0 hS) hz hz0 (by positivity)) hw hw0 (by positivity)
    _ = _ := by ring

lemma cpt_nonneg : 0 ≤ heCpt ctx.D.C_in :=
  (heConsts_pos ctx.D.hcD_pos ctx.D.hCin_ge1 ctx.D.inp.hA_ge1).1.le

lemma lam_le_one : ctx.D.inp.lam ≤ 1 := (ctx.ht_ok.2.1.trans (min_le_left _ _)).trans (by norm_num)

lemma N_cast_le : (ctx.N : ℝ) ≤ ctx.D.inp.t ^ (-(1 + ehPar)) :=
  Nat.floor_le (Real.rpow_nonneg ctx.D.inp.ht_pos.le _)

/-! ## Endpoints outside `K` -/

lemma far_step_le {m : ℕ} {i j : {w // w ∈ ctx.D.inp.Q}} (hiA : i.1 ∈ ctx.D.inp.A0) (hjA : j.1 ∈ ctx.D.inp.A0)
    (hout : i.1 ∉ heatNearSet ctx.D.inp ∨ j.1 ∉ heatNearSet ctx.D.inp) :
    ‖activeGInc ctx a ω m i j‖ ≤ 2 * ctx.D.inp.A_bound * heCpt ctx.D.C_in * ctx.D.inp.t ^ (500 : ℕ) := by
  have ht0 := ctx.D.inp.ht_pos; have hA := ctx.D.inp.hA_ge1
  have hCpt := cpt_nonneg ctx
  have hsq0 : 0 < Real.sqrt ctx.D.inp.t := Real.sqrt_pos.mpr ht0
  have hsqsq : Real.sqrt ctx.D.inp.t * Real.sqrt ctx.D.inp.t = ctx.D.inp.t := Real.mul_self_sqrt ht0.le
  have hp0 : 0 ≤ ctx.D.inp.t ^ (500 : ℕ) := pow_nonneg ht0.le _
  have hp1 : ctx.D.inp.t ^ (500 : ℕ) ≤ 1 := pow_le_one₀ ht0.le ctx.ht1
  by_cases hact : (richRun ctx a m ω).status = .active
  swap
  · unfold activeGInc; dsimp only; rw [ite_eq_right hact, norm_zero]; positivity
  obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp ((richRun_basic ctx a m ω).2.1 hact).2
  obtain ⟨-, hcs, -, -, -, hL6, -, -, -, hfar⟩ := he5_step_pointwise ctx a ω hact hc
  have hcrude : ∀ u : {w // w ∈ ctx.D.inp.Q}, u.1 ∈ ctx.D.inp.A0 →
      ‖(richRun ctx a m ω).liveRow ctx u (extInQ ctx.D c)‖ ≤ 2 * ctx.D.inp.A_bound * Real.sqrt ctx.D.inp.t := by
    intro u hu
    by_cases hK : u.1 ∈ heatNearSet ctx.D.inp
    · exact hL6 u hK
    · refine (hfar u hu hK).trans ?_
      have h1 : Real.sqrt ctx.D.inp.t * ctx.D.inp.t ^ (500 : ℕ) ≤ Real.sqrt ctx.D.inp.t * 1 :=
        mul_le_mul_of_nonneg_left hp1 hsq0.le
      nlinarith only [h1, hA, hsq0]
  have hprod : ‖(richRun ctx a m ω).liveRow ctx i (extInQ ctx.D c)‖ *
      ‖(richRun ctx a m ω).liveRow ctx j (extInQ ctx.D c)‖ ≤
      2 * ctx.D.inp.A_bound * ctx.D.inp.t * ctx.D.inp.t ^ (500 : ℕ) := by
    rcases hout with h | h
    · refine (mul_le_mul (hfar i hiA h) (hcrude j hjA) (norm_nonneg _) (by positivity)).trans_eq ?_
      linear_combination (2 * ctx.D.inp.A_bound * ctx.D.inp.t ^ (500 : ℕ)) * hsqsq
    · refine (mul_le_mul (hcrude i hiA) (hfar j hjA h) (norm_nonneg _) (by positivity)).trans_eq ?_
      linear_combination (2 * ctx.D.inp.A_bound * ctx.D.inp.t ^ (500 : ℕ)) * hsqsq
  have hc1 : ‖(projBranchState ctx (richRun ctx a m ω)).stepCoeff c (ω c)‖ / Real.sqrt ctx.D.inp.t ≤
      heCpt ctx.D.C_in / ctx.D.inp.t := by
    refine (div_le_div_of_nonneg_right (hcs (ω c)) hsq0.le).trans ?_
    rw [div_div, hsqsq]
    exact div_le_div_of_nonneg_right (mul_le_of_le_one_right hCpt (lam_le_one ctx)) ht0.le
  unfold activeGInc; dsimp only; rw [ite_eq_left hact, hc]; dsimp only
  rw [norm_mul, norm_mul, norm_div, Complex.norm_of_nonneg hsq0.le, mul_assoc]
  refine (mul_le_mul hc1 hprod (by positivity) (by positivity)).trans_eq ?_
  field_simp

/-- Telescoped increments with an endpoint outside `K` are negligible. -/
theorem far_sum_le {n : ℕ} (hn : n ≤ ctx.N) {i j : {w // w ∈ ctx.D.inp.Q}} (hiA : i.1 ∈ ctx.D.inp.A0)
    (hjA : j.1 ∈ ctx.D.inp.A0) (hout : i.1 ∉ heatNearSet ctx.D.inp ∨ j.1 ∉ heatNearSet ctx.D.inp) :
    ‖∑ m ∈ Finset.range n, activeGInc ctx a ω m i j‖ ≤ (1 / 64) * ctx.D.inp.t ^ (400 : ℕ) := by
  have ht0 := ctx.D.inp.ht_pos; have hA := ctx.D.inp.hA_ge1
  have hCpt := cpt_nonneg ctx
  obtain ⟨hS17, _, _, hCpt_le, _, _, _, _, _, _, _, _, _, hA_le⟩ :=
    he5_S_bounds ctx.D.hcD_pos ctx.D.hCin_ge1 hA ht0 ctx.ht_ok
  have h1 : ‖∑ m ∈ Finset.range n, activeGInc ctx a ω m i j‖ ≤
      (n : ℝ) * (2 * ctx.D.inp.A_bound * heCpt ctx.D.C_in * ctx.D.inp.t ^ (500 : ℕ)) := by
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun m _ => far_step_le ctx hiA hjA hout).trans_eq ?_)
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have h2 : (n : ℝ) ≤ ctx.D.inp.t ^ (-(1 + ehPar)) := (Nat.cast_le.mpr hn).trans (N_cast_le ctx)
  refine h1.trans ((mul_le_mul_of_nonneg_right h2 (by positivity)).trans ?_)
  have h3 : ctx.D.inp.t ^ (-(1 + ehPar)) * (2 * ctx.D.inp.A_bound * heCpt ctx.D.C_in * ctx.D.inp.t ^ (500 : ℕ)) =
      (2 * (ctx.D.inp.A_bound * heCpt ctx.D.C_in * 1 * 1)) * ctx.D.inp.t ^ (500 + -(1 + ehPar)) := by
    rw [Real.rpow_add ht0, show (500 : ℝ) = ((500 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring
  rw [h3]
  have h4 := absorb4 ctx (x := 2 * (ctx.D.inp.A_bound * heCpt ctx.D.C_in * 1 * 1)) (C := 2)
    (e := 500 + -(1 + ehPar)) (tg := ((400 : ℕ) : ℝ)) (by norm_num) (by norm_num)
    (mul_le_mul_of_nonneg_left (prod4_le ctx (by linarith only [hA]) hCpt zero_le_one zero_le_one hA_le hCpt_le
      (by linarith only [hS17]) (by linarith only [hS17])) (by norm_num)) (by unfold ehPar; norm_num)
  rwa [Real.rpow_natCast] at h4

/-! ## Hilbert-Schmidt norm -/

/-- Raw matrix channel (same body as in `concreteBranchFail`). -/
def hsRaw (a : HeatBranchAddr ctx.M_init ctx.M_child ctx.J_max) (st : HeatBranchState L ctx.D) (s : Bool)
    (p : {w // w ∈ ctx.D.inp.Q} × {w // w ∈ ctx.D.inp.Q}) : ℂ :=
  (if st.status = HeatStopStatus.active ∧ st.isExtra = false then
    match (mkConcreteHeatProc ctx a).nextCoord st with
    | none => 0
    | some c => heatSubmatInc st.hCur (st.stepCoeff c s) (extInQ ctx.D c) (st.retSet c)
  else 0) p.1 p.2

/-- Increment of the centered matrix channel. -/
def hsI (a : HeatBranchAddr ctx.M_init ctx.M_child ctx.J_max) (ω : {x // x ∈ ctx.D.extCoords} → Bool) (m : ℕ) :
    {w // w ∈ ctx.D.inp.Q} × {w // w ∈ ctx.D.inp.Q} → ℂ :=
  match (mkConcreteHeatProc ctx a).nextCoord ((mkConcreteHeatProc ctx a).run m ω) with
  | none => 0
  | some c => hsRaw ctx a ((mkConcreteHeatProc ctx a).run m ω) (ω c) -
      (mkConcreteHeatProc ctx a).stepMeanVec ctx.P_ext (hsRaw ctx a) ((mkConcreteHeatProc ctx a).run m ω)

lemma hsI_of_not_active {m : ℕ} (h : (richRun ctx a m ω).status ≠ .active) : hsI ctx a ω m = 0 := by
  unfold hsI; rw [concreteProc_nextCoord_eq, ite_eq_right h]

/-- Raw matrix entry at two sites which stay unread. -/
lemma hsRaw_apply {m : ℕ} (hact : (richRun ctx a m ω).status = .active)
    {c : {w // w ∈ ctx.D.extCoords}} (hc : (richRun ctx a m ω).nextPivot = some c) (s : Bool)
    {u v : {w // w ∈ ctx.D.extCoords}} (hu : u ∉ insert c (richRun ctx a m ω).readSet)
    (hv : v ∉ insert c (richRun ctx a m ω).readSet) :
    hsRaw ctx a ((mkConcreteHeatProc ctx a).run m ω) s (extInQ ctx.D u, extInQ ctx.D v) =
      if (richRun ctx a m ω).isExtra = false then
        (projBranchState ctx (richRun ctx a m ω)).stepCoeff c s *
          (richRun ctx a m ω).hCur ctx (extInQ ctx.D u) (extInQ ctx.D c) *
          (richRun ctx a m ω).hCur ctx (extInQ ctx.D c) (extInQ ctx.D v)
      else 0 := by
  have hnc := b7_nextCoord_run ctx a hact hc
  unfold hsRaw; rw [hnc, concreteProc_run_eq_proj]
  by_cases hex : (richRun ctx a m ω).isExtra = false
  · rw [ite_eq_left (show (projBranchState ctx (richRun ctx a m ω)).status = .active ∧
      (projBranchState ctx (richRun ctx a m ω)).isExtra = false from ⟨hact, hex⟩), ite_eq_left hex]
    have hret : ∀ {w : {w // w ∈ ctx.D.extCoords}}, w ∉ insert c (richRun ctx a m ω).readSet →
        extInQ ctx.D w ∈ (projBranchState ctx (richRun ctx a m ω)).retSet c := fun {w} hw => by
      unfold HeatBranchState.retSet
      rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, w.2, hw⟩
    unfold heatSubmatInc
    exact ite_eq_left ⟨hret hu, hret hv⟩
  · rw [ite_eq_right (show ¬ ((projBranchState ctx (richRun ctx a m ω)).status = .active ∧
      (projBranchState ctx (richRun ctx a m ω)).isExtra = false) from fun h => hex h.2), ite_eq_right hex]
    rfl

/-- Rescaled pivot row at step `m`. -/
def pvRow (a : HeatBranchAddr ctx.M_init ctx.M_child ctx.J_max) (ω : {x // x ∈ ctx.D.extCoords} → Bool) (m : ℕ) :
    {w // w ∈ ctx.D.inp.Q} → ℂ :=
  match (richRun ctx a m ω).nextPivot with
  | none => 0
  | some c => fun j => (richRun ctx a m ω).hCur ctx (extInQ ctx.D c) j

open Classical in
/-- Size of the non-martingale coefficient of the matrix channel. -/
def hsCoef (a : HeatBranchAddr ctx.M_init ctx.M_child ctx.J_max) (ω : {x // x ∈ ctx.D.extCoords} → Bool)
    (m : ℕ) : ℝ :=
  (if (richRun ctx a m ω).status = .active ∧ (richRun ctx a m ω).isExtra = false then
    heC1 ctx.D.C_in * Real.sqrt ctx.D.inp.t * (b9U ctx a ω m + ctx.D.inp.t) else 0) +
  heCpt ctx.D.C_in * (if b9Ext ctx a ω m then 1 else 0) +
  heCpt ctx.D.C_in / Real.sqrt ctx.D.inp.t * (if b9ExtRev ctx a ω m then 1 else 0)

lemma hsCoef_nonneg (m : ℕ) : 0 ≤ hsCoef ctx a ω m := by
  have ht0 := ctx.D.inp.ht_pos
  have hC1 := (heConsts_pos ctx.D.hcD_pos ctx.D.hCin_ge1 ctx.D.inp.hA_ge1).2.1.le
  have hCpt := cpt_nonneg ctx
  have hU := b9U_nonneg ctx a ω m
  unfold hsCoef; split_ifs <;> positivity

/-- The current matrix is symmetric. -/
lemma hCur_symm {r : RichHeatState ctx} (hr : RichInvariant ctx r) (hnd : r.status ≠ .deadBranch)
    (i j : {w // w ∈ ctx.D.inp.Q}) : r.hCur ctx i j = r.hCur ctx j i := by
  have hGT := (hr.hinv hnd).2.2
  have h1 : r.G_full i j = r.G_full j i := congrFun (congrFun hGT j) i
  simp only [RichHeatState.hCur, maskActive, Matrix.smul_apply, smul_eq_mul, h1,
    and_comm (a := i.1 ∈ ctx.D.inp.A0 \ r.T_ext)]

/-- At two active sites the live entry is the current entry. -/
lemma hCur_eq_live {r : RichHeatState ctx} {i j : {w // w ∈ ctx.D.inp.Q}} (hi : i.1 ∈ ctx.D.inp.A0 \ r.T_ext)
    (hj : j.1 ∈ ctx.D.inp.A0 \ r.T_ext) : r.hCur ctx i j = r.liveRow ctx i j := by
  change (Real.sqrt ctx.D.inp.t : ℂ) * (if i.1 ∈ ctx.D.inp.A0 \ r.T_ext ∧ j.1 ∈ ctx.D.inp.A0 \ r.T_ext then
    r.G_full i j else 0) = if j.1 ∈ ctx.D.inp.A0 \ r.T_ext then (Real.sqrt ctx.D.inp.t : ℂ) * r.G_full i j else 0
  rw [ite_eq_left hj, ite_eq_left ⟨hi, hj⟩]

/-- An unread exterior site is active. -/
lemma unread_active {r : RichHeatState ctx} {w : {w // w ∈ ctx.D.extCoords}} (hw : w ∉ r.readSet) :
    w.1 ∈ ctx.D.inp.A0 \ r.T_ext :=
  Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp (Finset.mem_sdiff.mp w.2).1).1, fun hT => by
    rcases Finset.mem_image.mp hT with ⟨z, hz, hzw⟩; exact hw (Subtype.ext hzw ▸ hz)⟩

/-- One step of the matrix channel at two sites which stay unread. -/
lemma hs_step_le {m : ℕ} {u v : {w // w ∈ ctx.D.extCoords}} (hu : u ∉ (richRun ctx a (m + 1) ω).readSet)
    (hv : v ∉ (richRun ctx a (m + 1) ω).readSet) :
    ‖(Real.sqrt ctx.D.inp.t : ℂ) * activeGInc ctx a ω m (extInQ ctx.D u) (extInQ ctx.D v) -
      hsI ctx a ω m (extInQ ctx.D u, extInQ ctx.D v)‖ ≤
      hsCoef ctx a ω m * (‖pvRow ctx a ω m (extInQ ctx.D u)‖ * ‖pvRow ctx a ω m (extInQ ctx.D v)‖) := by
  classical
  have ht0 := ctx.D.inp.ht_pos
  have hsq0 : 0 < Real.sqrt ctx.D.inp.t := Real.sqrt_pos.mpr ht0
  have hsqC : (Real.sqrt ctx.D.inp.t : ℂ) ≠ 0 := by exact_mod_cast hsq0.ne'
  have hCpt := cpt_nonneg ctx
  by_cases hact : (richRun ctx a m ω).status = .active
  swap
  · have h0 : activeGInc ctx a ω m (extInQ ctx.D u) (extInQ ctx.D v) = 0 := by
      unfold activeGInc; dsimp only; rw [ite_eq_right hact]
    rw [h0, hsI_of_not_active ctx hact, mul_zero, Pi.zero_apply, sub_zero, norm_zero]
    exact mul_nonneg (hsCoef_nonneg ctx m) (by positivity)
  obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp ((richRun_basic ctx a m ω).2.1 hact).2
  have hcm := (richRun_histH_stable ctx a ω hact hc (m + 1) (Nat.lt_succ_self m)).1
  have hins : ∀ {w}, w ∉ (richRun ctx a (m + 1) ω).readSet → w ∉ insert c (richRun ctx a m ω).readSet :=
    fun {w} hw h => (Finset.mem_insert.mp h).elim (fun h => hw (h ▸ hcm))
      (fun h => hw (richRun_readSet_mono ctx a ω (Nat.le_succ m) h))
  have hcr : c ∉ (richRun ctx a m ω).readSet := ((richRun_basic ctx a m ω).1 c hc).2
  have hr := richRun_invariant ctx a m ω
  have hnd : (richRun ctx a m ω).status ≠ .deadBranch := by rw [hact]; decide
  have hpt := he5_step_pointwise ctx a ω hact hc
  have hcs := hpt.2.1; have hnr := hpt.2.2.1; have hmean := hpt.2.2.2.1
  have hpv : ∀ w, pvRow ctx a ω m w = (richRun ctx a m ω).hCur ctx (extInQ ctx.D c) w := fun w => by
    unfold pvRow; rw [hc]
  have hlive : ∀ {w}, w ∉ (richRun ctx a (m + 1) ω).readSet →
      (richRun ctx a m ω).liveRow ctx (extInQ ctx.D w) (extInQ ctx.D c) = pvRow ctx a ω m (extInQ ctx.D w) :=
    fun {w} hw => by
      rw [hpv, hCur_symm ctx hr hnd]
      exact (hCur_eq_live ctx (i := extInQ ctx.D w) (j := extInQ ctx.D c)
        (unread_active ctx fun h => hins hw (Finset.mem_insert_of_mem h)) (unread_active ctx hcr)).symm
  have hUv : b9U ctx a ω m = ‖heatDefect (ctx.D.inp.b_ext c.1) ctx.D.inp.t (ctx.D.inp.r_ext c.1)
      ((richRun ctx a m ω).G_full (extInQ ctx.D c) (extInQ ctx.D c))‖ := by unfold b9U; rw [hc]
  set cs : Bool → ℂ := fun s => (projBranchState ctx (richRun ctx a m ω)).stepCoeff c s with hcsd
  set pu := pvRow ctx a ω m (extInQ ctx.D u) with hpu
  set pv := pvRow ctx a ω m (extInQ ctx.D v) with hpvd
  have hg : (Real.sqrt ctx.D.inp.t : ℂ) * activeGInc ctx a ω m (extInQ ctx.D u) (extInQ ctx.D v) =
      cs (ω c) * (pu * pv) := by
    unfold activeGInc; dsimp only; rw [ite_eq_left hact, hc]; dsimp only
    rw [hlive hu, hlive hv]; field_simp; rfl
  have hraw : ∀ s, hsRaw ctx a ((mkConcreteHeatProc ctx a).run m ω) s (extInQ ctx.D u, extInQ ctx.D v) =
      if (richRun ctx a m ω).isExtra = false then cs s * (pu * pv) else 0 := fun s => by
    rw [hsRaw_apply ctx hact hc s (hins hu) (hins hv), hCur_symm ctx hr hnd (extInQ ctx.D u), ← hpv, ← hpv, mul_assoc]
  have hI : hsI ctx a ω m (extInQ ctx.D u, extInQ ctx.D v) =
      hsRaw ctx a ((mkConcreteHeatProc ctx a).run m ω) (ω c) (extInQ ctx.D u, extInQ ctx.D v) -
        ∑ s : Bool, (ctx.P_ext.margin c s : ℂ) *
          hsRaw ctx a ((mkConcreteHeatProc ctx a).run m ω) s (extInQ ctx.D u, extInQ ctx.D v) := by
    unfold hsI AdaptiveQueryProcess.stepMeanVec; rw [b7_nextCoord_run ctx a hact hc]; rfl
  have hpp : ‖pu * pv‖ = ‖pu‖ * ‖pv‖ := norm_mul _ _
  cases hex : (richRun ctx a m ω).isExtra with
  | false =>
    have hd : cs (ω c) * (pu * pv) - hsI ctx a ω m (extInQ ctx.D u, extInQ ctx.D v) =
        (∑ s : Bool, (ctx.P_ext.margin c s : ℂ) * cs s) * (pu * pv) := by
      rw [hI]; simp only [hraw, hex, ↓reduceIte]
      rw [sub_sub_cancel, Finset.sum_mul]; exact Finset.sum_congr rfl fun s _ => by ring
    rw [hg, hd, norm_mul, hpp]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    refine hmean.trans ?_
    rw [← hUv]; unfold hsCoef
    rw [ite_eq_left ⟨hact, hex⟩, add_assoc]
    refine le_add_of_nonneg_right ?_
    split_ifs <;> positivity
  | true =>
    have h0 : hsI ctx a ω m (extInQ ctx.D u, extInQ ctx.D v) = 0 := by rw [hI]; simp [hraw, hex]
    have hE : b9Ext ctx a ω m := ⟨hact, hex⟩
    have hlate : ctx.D.inp.t ^ aPar < ctx.D.inp.lam := by
      by_contra hnl
      have := ((hr.hcnts hact).2.2 hnl).2
      rw [hex] at this; cases this
    rw [h0, sub_zero, hg, norm_mul, hpp]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    unfold hsCoef
    rw [ite_eq_right (fun h : (richRun ctx a m ω).status = .active ∧ (richRun ctx a m ω).isExtra = false => by
      rw [hex] at h; exact Bool.noConfusion h.2), ite_eq_left hE, zero_add, mul_one]
    by_cases hrv : heatIsReversal (ctx.D.inp.b_ext c.1) (ω c) = true
    · rw [ite_eq_left (show b9ExtRev ctx a ω m from ⟨hlate, hact, hex, c, hc, hrv⟩), mul_one]
      refine (hcs (ω c)).trans (le_trans ?_ (le_add_of_nonneg_left hCpt))
      exact div_le_div_of_nonneg_right (mul_le_of_le_one_right hCpt (lam_le_one ctx)) hsq0.le
    · refine (hnr (ω c) (Bool.eq_false_iff.mpr hrv)).trans (le_add_of_nonneg_right ?_)
      split_ifs <;> positivity

/-- Sum of the coefficients. -/
lemma hsCoef_sum_le (hω : ω ∉ concreteBranchFail ctx a) {n : ℕ} (hn : n ≤ ctx.N) :
    heCw ctx.D.c_D ctx.D.inp.A_bound ^ 2 * ∑ m ∈ Finset.range n, hsCoef ctx a ω m ≤
      (3 / 64) * ctx.D.inp.t ^ ((-1 - (1 / 2 : ℝ) * deltaPar) / 2) := by
  classical
  have ht0 := ctx.D.inp.ht_pos; have hA := ctx.D.inp.hA_ge1
  have hsq0 : 0 < Real.sqrt ctx.D.inp.t := Real.sqrt_pos.mpr ht0
  have hCpt := cpt_nonneg ctx
  have hcp := heConsts_pos ctx.D.hcD_pos ctx.D.hCin_ge1 hA
  have hC1 := hcp.2.1.le
  have hCw := hcp.2.2.2.2.2.1.le
  obtain ⟨hS17, _, _, hCpt_le, hC1_le, _, hCw_le, _⟩ :=
    he5_S_bounds ctx.D.hcD_pos ctx.D.hCin_ge1 hA ht0 ctx.ht_ok
  have h1S : (1 : ℝ) ≤ b9S ctx := by linarith only [hS17]
  set W := heCw ctx.D.c_D ctx.D.inp.A_bound
  set tg : ℝ := (-1 - (1 / 2 : ℝ) * deltaPar) / 2 with htg
  have hsplit : ∑ m ∈ Finset.range n, hsCoef ctx a ω m =
      heC1 ctx.D.C_in * Real.sqrt ctx.D.inp.t *
        ∑ m ∈ (Finset.range n).filter (fun m => (richRun ctx a m ω).status = .active ∧
          (richRun ctx a m ω).isExtra = false), (b9U ctx a ω m + ctx.D.inp.t) +
      heCpt ctx.D.C_in * (((Finset.range n).filter fun m => b9Ext ctx a ω m).card : ℝ) +
      heCpt ctx.D.C_in / Real.sqrt ctx.D.inp.t * (((Finset.range n).filter fun m => b9ExtRev ctx a ω m).card : ℝ) := by
    unfold hsCoef
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_filter, ← Finset.mul_sum, ← Finset.mul_sum,
      ← Finset.mul_sum, Finset.sum_boole, Finset.sum_boole]
  have q1 := (he5_prim_cs_sums ctx a ω hn).1
  have q2 := b9_ext_card_le ctx a hω hn
  have q3 := b9_extRev_card_le ctx a hω hn
  have k1 : W ^ 2 * (heC1 ctx.D.C_in * Real.sqrt ctx.D.inp.t *
      ∑ m ∈ (Finset.range n).filter (fun m => (richRun ctx a m ω).status = .active ∧
          (richRun ctx a m ω).isExtra = false), (b9U ctx a ω m + ctx.D.inp.t)) ≤ 1 / 64 * ctx.D.inp.t ^ tg := by
    have h := mul_le_mul_of_nonneg_left q1 (by positivity : 0 ≤ W ^ 2 * (heC1 ctx.D.C_in * Real.sqrt ctx.D.inp.t))
    refine le_trans (le_trans (le_of_eq (mul_assoc _ _ _).symm) h) ?_
    have e : W ^ 2 * (heC1 ctx.D.C_in * Real.sqrt ctx.D.inp.t) *
        (2 * ctx.D.inp.t ^ (-1 - ehPar / 2 + (13 / 100 : ℝ) * deltaPar)) =
        2 * (W * W * heC1 ctx.D.C_in * 1) *
          ctx.D.inp.t ^ (1 / 2 + (-1 - ehPar / 2 + (13 / 100 : ℝ) * deltaPar)) := by
      rw [Real.rpow_add ht0 (1 / 2), ← Real.sqrt_eq_rpow]; ring
    rw [e]
    exact absorb4 ctx (C := 2) (by norm_num) (by norm_num) (mul_le_mul_of_nonneg_left
      (prod4_le ctx hCw hCw hC1 zero_le_one hCw_le hCw_le hC1_le h1S) (by norm_num))
      (by rw [htg]; unfold ehPar deltaPar; norm_num)
  have k2 : W ^ 2 * (heCpt ctx.D.C_in * (((Finset.range n).filter fun m => b9Ext ctx a ω m).card : ℝ)) ≤
      1 / 64 * ctx.D.inp.t ^ tg := by
    have h := mul_le_mul_of_nonneg_left q2 (by positivity : 0 ≤ W ^ 2 * heCpt ctx.D.C_in)
    refine le_trans (le_trans (le_of_eq (mul_assoc _ _ _).symm) h) ?_
    have e : W ^ 2 * heCpt ctx.D.C_in * (3 * ctx.D.inp.t ^ (-(5 / 1000 : ℝ))) =
        3 * (W * W * heCpt ctx.D.C_in * 1) * ctx.D.inp.t ^ (-(5 / 1000 : ℝ)) := by ring
    rw [e]
    exact absorb4 ctx (C := 3) (by norm_num) (by norm_num) (mul_le_mul_of_nonneg_left
      (prod4_le ctx hCw hCw hCpt zero_le_one hCw_le hCw_le hCpt_le h1S) (by norm_num))
      (by rw [htg]; unfold deltaPar; norm_num)
  have k3 : W ^ 2 * (heCpt ctx.D.C_in / Real.sqrt ctx.D.inp.t *
      (((Finset.range n).filter fun m => b9ExtRev ctx a ω m).card : ℝ)) ≤ 1 / 64 * ctx.D.inp.t ^ tg := by
    have h := mul_le_mul_of_nonneg_left q3
      (by positivity : 0 ≤ W ^ 2 * (heCpt ctx.D.C_in / Real.sqrt ctx.D.inp.t))
    refine le_trans (le_trans (le_of_eq (mul_assoc _ _ _).symm) h) ?_
    have e : W ^ 2 * (heCpt ctx.D.C_in / Real.sqrt ctx.D.inp.t) * ctx.D.inp.t ^ (-(1 / (10 : ℝ) ^ 9)) =
        1 * (W * W * heCpt ctx.D.C_in * 1) * ctx.D.inp.t ^ (-(1 / 2 : ℝ) + -(1 / (10 : ℝ) ^ 9)) := by
      rw [Real.rpow_add ht0, Real.rpow_neg ht0.le (1 / 2), ← Real.sqrt_eq_rpow]; ring
    rw [e]
    exact absorb4 ctx (C := 1) (by norm_num) (by norm_num) (mul_le_mul_of_nonneg_left
      (prod4_le ctx hCw hCw hCpt zero_le_one hCw_le hCw_le hCpt_le h1S) (by norm_num))
      (by rw [htg]; unfold deltaPar; norm_num)
  rw [hsplit, mul_add, mul_add]
  linarith only [k1, k2, k3]

/-- `ℓ²` norm of an outer product. -/
lemma lpNorm2_outer {ι : Type*} [Fintype ι] (e : ℝ) (he : 0 ≤ e) (v : ι → ℂ) :
    Real.sqrt (∑ p : ι × ι, (e * (‖v p.1‖ * ‖v p.2‖)) ^ 2) = e * lpNorm2 v ^ 2 := by
  have h : ∑ p : ι × ι, (e * (‖v p.1‖ * ‖v p.2‖)) ^ 2 = (e * lpNorm2 v ^ 2) ^ 2 := by
    rw [mul_pow, HeatDynamics.lpNorm2_sq, sq (∑ i, ‖v i‖ ^ 2), Finset.sum_mul_sum, Fintype.sum_prod_type,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
  rw [h, Real.sqrt_sq (mul_nonneg he (sq_nonneg _))]

/-- Restriction of a nonnegative sum over pairs of box sites to pairs of exterior sites. -/
lemma sum_ext_pairs_le {f : {w // w ∈ ctx.D.inp.Q} × {w // w ∈ ctx.D.inp.Q} → ℝ} (hf : ∀ p, 0 ≤ f p) :
    ∑ p : {w // w ∈ ctx.D.extCoords} × {w // w ∈ ctx.D.extCoords}, f (extInQ ctx.D p.1, extInQ ctx.D p.2) ≤
      ∑ p, f p := by
  classical
  have hinj : Function.Injective (fun p : {w // w ∈ ctx.D.extCoords} × {w // w ∈ ctx.D.extCoords} =>
      (extInQ ctx.D p.1, extInQ ctx.D p.2)) := fun p q h => by
    have h1 := congrArg (fun z => z.1.1) h; have h2 := congrArg (fun z => z.2.1) h
    exact Prod.ext (Subtype.ext h1) (Subtype.ext h2)
  rw [← Finset.sum_image (f := f) (s := Finset.univ)
    (g := fun p : {w // w ∈ ctx.D.extCoords} × {w // w ∈ ctx.D.extCoords} =>
      (extInQ ctx.D p.1, extInQ ctx.D p.2)) (fun p _ q _ h => hinj h)]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun p _ _ => hf p

/-- Both sites of a pair are unread at time `n`. -/
def LivePair (a : HeatBranchAddr ctx.M_init ctx.M_child ctx.J_max) (ω : {x // x ∈ ctx.D.extCoords} → Bool)
    (n : ℕ) (p : {w // w ∈ ctx.D.extCoords} × {w // w ∈ ctx.D.extCoords}) : Prop :=
  p.1 ∉ (richRun ctx a n ω).readSet ∧ p.2 ∉ (richRun ctx a n ω).readSet

open Classical in
/-- **Hilbert-Schmidt bound** over the pairs of sites which are exterior and unread at time `n`. -/
theorem hs_sum_le (hω : ω ∉ concreteBranchFail ctx a) {n : ℕ} (hn : n ≤ ctx.N) :
    lpNorm2 (fun p : {w // w ∈ ctx.D.extCoords} × {w // w ∈ ctx.D.extCoords} =>
      if LivePair ctx a ω n p then (Real.sqrt ctx.D.inp.t : ℂ) *
          ∑ m ∈ Finset.range n, activeGInc ctx a ω m (extInQ ctx.D p.1) (extInQ ctx.D p.2)
      else 0) ≤ (1 / 6) * ctx.D.inp.t ^ ((-1 - (1 / 2 : ℝ) * deltaPar) / 2) := by
  have ht0 := ctx.D.inp.ht_pos
  set X : {w // w ∈ ctx.D.extCoords} × {w // w ∈ ctx.D.extCoords} → ℂ := fun p =>
    if LivePair ctx a ω n p then
      ∑ m ∈ Finset.range n, hsI ctx a ω m (extInQ ctx.D p.1, extInQ ctx.D p.2) else 0 with hX
  set Z : ℕ → {w // w ∈ ctx.D.extCoords} × {w // w ∈ ctx.D.extCoords} → ℂ := fun m p =>
    if LivePair ctx a ω n p then
      (Real.sqrt ctx.D.inp.t : ℂ) * activeGInc ctx a ω m (extInQ ctx.D p.1) (extInQ ctx.D p.2) -
      hsI ctx a ω m (extInQ ctx.D p.1, extInQ ctx.D p.2) else 0 with hZ
  have hdec : (fun p : {w // w ∈ ctx.D.extCoords} × {w // w ∈ ctx.D.extCoords} =>
      if LivePair ctx a ω n p then (Real.sqrt ctx.D.inp.t : ℂ) *
        ∑ m ∈ Finset.range n, activeGInc ctx a ω m (extInQ ctx.D p.1) (extInQ ctx.D p.2) else 0) =
      X + ∑ m ∈ Finset.range n, Z m := by
    funext p; rw [Pi.add_apply, Finset.sum_apply, hX, hZ]
    by_cases hp : LivePair ctx a ω n p
    · simp only [ite_eq_left hp]
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun m _ => by ring
    · simp only [ite_eq_right hp, Finset.sum_const_zero, add_zero]
  have hXle : lpNorm2 X ≤ ctx.D.inp.t ^ ((-1 - (1 / 2 : ℝ) * deltaPar) / 2) / 10 := by
    have h := ((not_mem_concreteBranchFail_unpack ctx a hω).2.2.2.2.2.2.1 n hn).le
    refine le_trans ?_ h
    have hsum : ∀ p, ∑ m ∈ Finset.range n, hsI ctx a ω m p =
        (mkConcreteHeatProc ctx a).centeredMartVec ctx.P_ext (hsRaw ctx a) n ω p := fun p => by
      rw [he5_centeredMartVec_eq_sum, Finset.sum_apply]
      refine Finset.sum_congr rfl fun m _ => ?_
      unfold hsI; cases (mkConcreteHeatProc ctx a).nextCoord ((mkConcreteHeatProc ctx a).run m ω) <;> rfl
    have h2 := sum_ext_pairs_le ctx
      (f := fun p => ‖(mkConcreteHeatProc ctx a).centeredMartVec ctx.P_ext (hsRaw ctx a) n ω p‖ ^ 2)
      (fun _ => sq_nonneg _)
    rw [Fintype.sum_prod_type (f := fun p : {w // w ∈ ctx.D.inp.Q} × {w // w ∈ ctx.D.inp.Q} =>
      ‖(mkConcreteHeatProc ctx a).centeredMartVec ctx.P_ext (hsRaw ctx a) n ω p‖ ^ 2)] at h2
    refine Real.sqrt_le_sqrt (le_trans (Finset.sum_le_sum fun p _ => ?_) h2)
    rw [hX]; dsimp only
    by_cases hp : LivePair ctx a ω n p
    · rw [ite_eq_left hp, hsum]
    · rw [ite_eq_right hp, norm_zero, zero_pow two_ne_zero]; exact sq_nonneg _
  have hZle : ∀ m ∈ Finset.range n, lpNorm2 (Z m) ≤ hsCoef ctx a ω m * heCw ctx.D.c_D ctx.D.inp.A_bound ^ 2 :=
    fun m hm => by
      have hmn := Nat.succ_le_of_lt (Finset.mem_range.mp hm)
      have hc0 := hsCoef_nonneg ctx (a := a) (ω := ω) m
      have hpvn : lpNorm2 (pvRow ctx a ω m) ≤ heCw ctx.D.c_D ctx.D.inp.A_bound ∨ hsCoef ctx a ω m = 0 := by
        by_cases hact : (richRun ctx a m ω).status = .active
        · obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp ((richRun_basic ctx a m ω).2.1 hact).2
          left; unfold pvRow; rw [hc]
          exact (he5_step_pointwise ctx a ω hact hc).2.2.2.2.2.2.1
        · right; unfold hsCoef
          rw [ite_eq_right fun h : (richRun ctx a m ω).status = .active ∧ (richRun ctx a m ω).isExtra = false =>
              hact h.1, ite_eq_right fun h : b9Ext ctx a ω m => hact h.1,
            ite_eq_right fun h : b9ExtRev ctx a ω m => hact h.2.1]; ring
      have h1 : lpNorm2 (Z m) ≤ hsCoef ctx a ω m * lpNorm2 (pvRow ctx a ω m) ^ 2 := by
        rw [← lpNorm2_outer _ hc0]
        refine Real.sqrt_le_sqrt (le_trans (Finset.sum_le_sum fun p _ => ?_)
          (sum_ext_pairs_le ctx
            (f := fun p => (hsCoef ctx a ω m * (‖pvRow ctx a ω m p.1‖ * ‖pvRow ctx a ω m p.2‖)) ^ 2)
            fun _ => sq_nonneg _))
        rw [hZ]; dsimp only
        by_cases hp : LivePair ctx a ω n p
        · rw [ite_eq_left hp]
          exact pow_le_pow_left₀ (norm_nonneg _) (hs_step_le ctx
            (fun h => hp.1 (richRun_readSet_mono ctx a ω hmn h))
            (fun h => hp.2 (richRun_readSet_mono ctx a ω hmn h))) 2
        · rw [ite_eq_right hp, norm_zero, zero_pow two_ne_zero]; exact sq_nonneg _
      refine h1.trans ?_
      rcases hpvn with h | h
      · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.sqrt_nonneg _) h 2) hc0
      · rw [h, zero_mul, zero_mul]
  have hZs : lpNorm2 (∑ m ∈ Finset.range n, Z m) ≤
      (3 / 64) * ctx.D.inp.t ^ ((-1 - (1 / 2 : ℝ) * deltaPar) / 2) := by
    refine (he5_lpNorm2_sum_le _ _).trans ((Finset.sum_le_sum hZle).trans ?_)
    rw [← Finset.sum_mul, mul_comm]; exact hsCoef_sum_le ctx hω hn
  refine le_trans (le_of_eq (congrArg lpNorm2 hdec)) ((he5_lpNorm2_add_le _ _).trans ?_)
  linarith only [hXle, hZs, Real.rpow_nonneg ht0.le ((-1 - (1 / 2 : ℝ) * deltaPar) / 2)]

/-! ## Diagonal -/

/-- Telescoped diagonal increments at an unread exterior site. -/
theorem diag_sum_le (hω : ω ∉ concreteBranchFail ctx a) {n : ℕ} (hn : n ≤ ctx.N)
    {u : {w // w ∈ ctx.D.extCoords}} (hu : u ∉ (richRun ctx a n ω).readSet) :
    ‖∑ m ∈ Finset.range n, activeGInc ctx a ω m (extInQ ctx.D u) (extInQ ctx.D u)‖ ≤
      (‖b9X ctx a ω n (extInQ ctx.D u)‖ + b9W ctx a ω n (extInQ ctx.D u)) +
        (1 / 32) * ctx.D.inp.t ^ ((31 / 100 : ℝ) * deltaPar) := by
  classical
  have ht0 := ctx.D.inp.ht_pos; have hA := ctx.D.inp.hA_ge1
  have hCpt := cpt_nonneg ctx
  have hC1 := (heConsts_pos ctx.D.hcD_pos ctx.D.hCin_ge1 hA).2.1.le
  obtain ⟨hS17, _, _, hCpt_le, hC1_le, _, _, _, _, _, _, _, _, hA_le⟩ :=
    he5_S_bounds ctx.D.hcD_pos ctx.D.hCin_ge1 hA ht0 ctx.ht_ok
  have h1S : (1 : ℝ) ≤ b9S ctx := by linarith only [hS17]
  have hA0 : 0 ≤ ctx.D.inp.A_bound := by linarith only [hA]
  have huK : (extInQ ctx.D u).1 ∈ heatNearSet ctx.D.inp := (Finset.mem_sdiff.mp u.2).1
  have hsum : ‖(∑ m ∈ Finset.range n, activeGInc ctx a ω m (extInQ ctx.D u) (extInQ ctx.D u)) - b9X ctx a ω n (extInQ ctx.D u)‖ ≤
      heC1 ctx.D.C_in * (8 * ctx.D.inp.A_bound ^ 2 * ctx.D.inp.t ^ ((63 / 100 : ℝ) * deltaPar)) +
      (heCpt ctx.D.C_in * (2 * ctx.D.inp.A_bound) ^ 2 * Real.sqrt ctx.D.inp.t) * (3 * ctx.D.inp.t ^ (-(5 / 1000 : ℝ))) +
      b9W ctx a ω n (extInQ ctx.D u) := by
    rw [b9X_eq_sum, Finset.sum_apply, ← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun m hm => b9_diag_step_le ctx a ω u fun h =>
      hu (richRun_readSet_mono ctx a ω (Nat.succ_le_of_lt (Finset.mem_range.mp hm)) h)).trans ?_)
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_filter, ← Finset.sum_filter, ← Finset.mul_sum,
      ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_boole]
    refine add_le_add (add_le_add ?_ ?_) le_rfl
    · exact mul_le_mul_of_nonneg_left ((he5_prim_cs_sums ctx a ω hn).2 (extInQ ctx.D u) huK).2 hC1
    · exact mul_le_mul_of_nonneg_left (b9_ext_card_le ctx a hω hn) (by positivity)
  have k1 : heC1 ctx.D.C_in * (8 * ctx.D.inp.A_bound ^ 2 * ctx.D.inp.t ^ ((63 / 100 : ℝ) * deltaPar)) ≤
      1 / 64 * ctx.D.inp.t ^ ((31 / 100 : ℝ) * deltaPar) := by
    have e : heC1 ctx.D.C_in * (8 * ctx.D.inp.A_bound ^ 2 * ctx.D.inp.t ^ ((63 / 100 : ℝ) * deltaPar)) =
        8 * (heC1 ctx.D.C_in * ctx.D.inp.A_bound * ctx.D.inp.A_bound * 1) *
          ctx.D.inp.t ^ ((63 / 100 : ℝ) * deltaPar) := by ring
    rw [e]
    exact absorb4 ctx (C := 8) (by norm_num) (by norm_num) (mul_le_mul_of_nonneg_left
      (prod4_le ctx hC1 hA0 hA0 zero_le_one hC1_le hA_le hA_le h1S) (by norm_num))
      (by unfold deltaPar; norm_num)
  have k2 : (heCpt ctx.D.C_in * (2 * ctx.D.inp.A_bound) ^ 2 * Real.sqrt ctx.D.inp.t) *
      (3 * ctx.D.inp.t ^ (-(5 / 1000 : ℝ))) ≤ 1 / 64 * ctx.D.inp.t ^ ((31 / 100 : ℝ) * deltaPar) := by
    have e : (heCpt ctx.D.C_in * (2 * ctx.D.inp.A_bound) ^ 2 * Real.sqrt ctx.D.inp.t) *
        (3 * ctx.D.inp.t ^ (-(5 / 1000 : ℝ))) =
        12 * (heCpt ctx.D.C_in * ctx.D.inp.A_bound * ctx.D.inp.A_bound * 1) *
          ctx.D.inp.t ^ ((1 / 2 : ℝ) + -(5 / 1000 : ℝ)) := by
      rw [Real.rpow_add ht0, ← Real.sqrt_eq_rpow]; ring
    rw [e]
    exact absorb4 ctx (C := 12) (by norm_num) (by norm_num) (mul_le_mul_of_nonneg_left
      (prod4_le ctx hCpt hA0 hA0 zero_le_one hCpt_le hA_le hA_le h1S) (by norm_num))
      (by unfold deltaPar; norm_num)
  have h := norm_add_le (b9X ctx a ω n (extInQ ctx.D u))
    ((∑ m ∈ Finset.range n, activeGInc ctx a ω m (extInQ ctx.D u) (extInQ ctx.D u)) - b9X ctx a ω n (extInQ ctx.D u))
  rw [add_sub_cancel] at h
  linarith only [h, hsum, k1, k2]

end

end Anderson3D.GapBIn
