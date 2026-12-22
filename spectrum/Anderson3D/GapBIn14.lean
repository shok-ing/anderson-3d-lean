import Anderson3D.GapBIn13
import Anderson3D.GapBIn9

/-!
# Part B inputs, section 14: a completed branch passes the test

* `completed_exteriorBounds` : off `concreteBranchFail`, a branch which is completed at time `N`
  satisfies the five bounds (2) with every constant `C ≥ 1/5`.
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

/-! ## Elementary facts -/

lemma extChange_zero {r : RichHeatState ctx} {E : ℝ} {i j : Torus3D L}
    (h : ¬ (i ∈ survivors r ∧ j ∈ survivors r)) : extChange r E i j = 0 := by
  unfold extChange; rw [dite_eq_right h]

/-- A surviving site of `K` is an unread exterior site. -/
lemma surv_unread {r : RichHeatState ctx} {i : Torus3D L} (hi : i ∈ survivors r)
    (hK : i ∈ heatNearSet ctx.D.inp) :
    ∃ h : i ∈ ctx.D.extCoords, (⟨i, h⟩ : {w // w ∈ ctx.D.extCoords}) ∉ r.readSet := by
  have h2 := (Finset.mem_sdiff.mp hi).2
  refine ⟨Finset.mem_sdiff.mpr ⟨hK, fun hB => h2 (Finset.mem_union_left _ hB)⟩, fun hr => h2 ?_⟩
  exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨_, hr, rfl⟩)

lemma card_Q_le : (Fintype.card {w // w ∈ ctx.D.inp.Q} : ℝ) ≤ ctx.D.inp.t ^ (-30 : ℝ) := by
  simpa [Fintype.card_coe] using ctx.D.inp.hQ_card

/-- `|Q| t^{400} ≤ t^{370}`. -/
lemma card_tiny : (Fintype.card {w // w ∈ ctx.D.inp.Q} : ℝ) * ((1 / 32) * ctx.D.inp.t ^ (400 : ℕ)) ≤
    (1 / 32) * ctx.D.inp.t ^ (370 : ℕ) := by
  have ht0 := ctx.D.inp.ht_pos
  have h := mul_le_mul_of_nonneg_right (card_Q_le ctx)
    (by positivity : 0 ≤ (1 / 32) * ctx.D.inp.t ^ (400 : ℕ))
  refine h.trans_eq ?_
  have e : ctx.D.inp.t ^ (-30 : ℝ) * ctx.D.inp.t ^ (400 : ℕ) = ctx.D.inp.t ^ (370 : ℕ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_add ht0]; congr 1; norm_num
  linear_combination (1 / 32) * e

/-- The natural powers in the error terms are below every small real power. -/
lemma pow_le_small {k : ℕ} {e : ℝ} (h : e ≤ (k : ℝ)) : ctx.D.inp.t ^ k ≤ ctx.D.inp.t ^ e := by
  rw [← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_ge ctx.D.inp.ht_pos ctx.ht1 h

lemma weight_le {i j : Torus3D L} (hi : i ∈ ctx.D.inp.Q) (hj : j ∈ ctx.D.inp.Q) :
    (1 + (torusL1Dist L i j : ℝ)) ^ betaPar * ctx.D.inp.t ^ (400 : ℕ) ≤ 2 * ctx.D.inp.t ^ (sPar / 2) := by
  have ht0 := ctx.D.inp.ht_pos
  have hd := ctx.D.hQ_diam i hi j hj
  have h1 : (1 + (torusL1Dist L i j : ℝ)) ^ betaPar ≤ 1 + (torusL1Dist L i j : ℝ) := by
    have := Real.rpow_le_rpow_of_exponent_le (x := 1 + (torusL1Dist L i j : ℝ))
      (by linarith only [(Nat.cast_nonneg (torusL1Dist L i j) : (0 : ℝ) ≤ _)])
      (show betaPar ≤ 1 by unfold betaPar; norm_num)
    rwa [Real.rpow_one] at this
  have h2 : (1 : ℝ) ≤ ctx.D.inp.t ^ (-10 : ℝ) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos ht0 ctx.ht1 (by norm_num)
  have h3 : (1 + (torusL1Dist L i j : ℝ)) ^ betaPar ≤ 2 * ctx.D.inp.t ^ (-10 : ℝ) := by
    linarith only [h1, h2, hd]
  refine (mul_le_mul_of_nonneg_right h3 (pow_nonneg ht0.le _)).trans ?_
  have e : ctx.D.inp.t ^ (-10 : ℝ) * ctx.D.inp.t ^ (400 : ℕ) = ctx.D.inp.t ^ (390 : ℕ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_add ht0]; congr 1; norm_num
  rw [mul_assoc, e]
  exact mul_le_mul_of_nonneg_left (pow_le_small ctx (by unfold sPar; norm_num)) (by norm_num)

lemma lpNorm2_le_card {ι : Type*} [Fintype ι] (v : ι → ℂ) {ε : ℝ} (hε : 0 ≤ ε) (h : ∀ j, ‖v j‖ ≤ ε) :
    lpNorm2 v ≤ (Fintype.card ι : ℝ) * ε := by
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  have h1 : ∑ j, ‖v j‖ ^ 2 ≤ (Fintype.card ι : ℝ) * ε ^ 2 := by
    refine (Finset.sum_le_sum fun j _ => pow_le_pow_left₀ (norm_nonneg _) (h j) 2).trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have h2 : (Fintype.card ι : ℝ) ≤ (Fintype.card ι : ℝ) ^ 2 := by exact_mod_cast Nat.le_self_pow two_ne_zero _
  rw [mul_pow]
  exact h1.trans (mul_le_mul_of_nonneg_right h2 (sq_nonneg _))

lemma lpNorm4_le_card {ι : Type*} [Fintype ι] (v : ι → ℂ) {ε : ℝ} (hε : 0 ≤ ε) (h : ∀ j, ‖v j‖ ≤ ε) :
    lpNorm4 v ≤ (Fintype.card ι : ℝ) * ε := by
  refine le_of_pow_le_pow_left₀ (n := 4) (by norm_num) (by positivity) ?_
  rw [lpNorm4_pow4]
  have h1 : ∑ j, ‖v j‖ ^ 4 ≤ (Fintype.card ι : ℝ) * ε ^ 4 := by
    refine (Finset.sum_le_sum fun j _ => pow_le_pow_left₀ (norm_nonneg _) (h j) 4).trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have h2 : (Fintype.card ι : ℝ) ≤ (Fintype.card ι : ℝ) ^ 4 := by
    exact_mod_cast Nat.le_self_pow (by norm_num) _
  rw [mul_pow]
  exact h1.trans (mul_le_mul_of_nonneg_right h2 (by positivity))

lemma lpNorm2_mono {ι : Type*} [Fintype ι] {v w : ι → ℂ} (h : ∀ j, ‖v j‖ ≤ ‖w j‖) : lpNorm2 v ≤ lpNorm2 w :=
  Real.sqrt_le_sqrt (Finset.sum_le_sum fun j _ => pow_le_pow_left₀ (norm_nonneg _) (h j) 2)

lemma lpNorm4_mono {ι : Type*} [Fintype ι] {v w : ι → ℂ} (h : ∀ j, ‖v j‖ ≤ ‖w j‖) : lpNorm4 v ≤ lpNorm4 w := by
  refine le_of_pow_le_pow_left₀ (n := 4) (by norm_num) (lpNorm4_nonneg _) ?_
  rw [lpNorm4_pow4, lpNorm4_pow4]
  exact Finset.sum_le_sum fun j _ => pow_le_pow_left₀ (norm_nonneg _) (h j) 4

/-- Splitting a complex number according to a sum of two bounds. -/
lemma split_bound {z : ℂ} {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (h : ‖z‖ ≤ p + q) :
    ∃ x y : ℂ, z = x + y ∧ ‖x‖ ≤ p ∧ ‖y‖ ≤ q := by
  rcases eq_or_lt_of_le (add_nonneg hp hq) with h0 | h0
  · rw [← h0] at h
    exact ⟨0, 0, by rw [norm_le_zero_iff.mp h, add_zero], by rwa [norm_zero], by rwa [norm_zero]⟩
  · have hz : ‖z‖ / (p + q) ≤ 1 := (div_le_one h0).mpr h
    have hn : ∀ x : ℝ, 0 ≤ x → ‖z * ((x / (p + q) : ℝ) : ℂ)‖ ≤ x := fun x hx => by
      rw [norm_mul, Complex.norm_of_nonneg (div_nonneg hx h0.le)]
      calc ‖z‖ * (x / (p + q)) = ‖z‖ / (p + q) * x := by ring
        _ ≤ 1 * x := mul_le_mul_of_nonneg_right hz hx
        _ = x := one_mul x
    refine ⟨z * ((p / (p + q) : ℝ) : ℂ), z * ((q / (p + q) : ℝ) : ℂ), ?_, hn p hp, hn q hq⟩
    rw [← mul_add, ← Complex.ofReal_add, ← add_div, div_self h0.ne', Complex.ofReal_one, mul_one]

/-- `√t` times the increment of an entry is the increment of the rescaled row, at unread columns. -/
lemma rowInc_eq_gInc {m : ℕ} (i : {w // w ∈ ctx.D.inp.Q}) {v : {w // w ∈ ctx.D.extCoords}}
    (hv : v ∉ (richRun ctx a (m + 1) ω).readSet) :
    (Real.sqrt ctx.D.inp.t : ℂ) * activeGInc ctx a ω m i (extInQ ctx.D v) =
      activeRowInc ctx a ω m i (extInQ ctx.D v) := by
  have hsq0 : 0 < Real.sqrt ctx.D.inp.t := Real.sqrt_pos.mpr ctx.D.inp.ht_pos
  have hsqC : (Real.sqrt ctx.D.inp.t : ℂ) ≠ 0 := by exact_mod_cast hsq0.ne'
  by_cases hact : (richRun ctx a m ω).status = .active
  swap
  · unfold activeGInc activeRowInc; dsimp only
    rw [ite_eq_right hact, ite_eq_right hact, mul_zero]; rfl
  obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp ((richRun_basic ctx a m ω).2.1 hact).2
  have hcm := (richRun_histH_stable ctx a ω hact hc (m + 1) (Nat.lt_succ_self m)).1
  have hvr : v ∉ (richRun ctx a m ω).readSet := fun h => hv (richRun_readSet_mono ctx a ω (Nat.le_succ m) h)
  have hcr : c ∉ (richRun ctx a m ω).readSet := ((richRun_basic ctx a m ω).1 c hc).2
  have hnd : (richRun ctx a m ω).status ≠ .deadBranch := by rw [hact]; decide
  have hne : extInQ ctx.D v ∈ Finset.univ.erase (extInQ ctx.D c) :=
    Finset.mem_erase.mpr ⟨fun h => hv ((Subtype.ext (congrArg (fun z => z.1) h) : v = c) ▸ hcm),
      Finset.mem_univ _⟩
  have hl : (richRun ctx a m ω).liveRow ctx (extInQ ctx.D v) (extInQ ctx.D c) =
      (richRun ctx a m ω).hCur ctx (extInQ ctx.D c) (extInQ ctx.D v) := by
    rw [hCur_symm ctx (richRun_invariant ctx a m ω) hnd]
    exact (hCur_eq_live ctx (i := extInQ ctx.D v) (j := extInQ ctx.D c)
      (unread_active ctx hvr) (unread_active ctx hcr)).symm
  unfold activeGInc activeRowInc; dsimp only
  rw [ite_eq_left hact, ite_eq_left hact, hc]; dsimp only
  rw [ite_eq_left hne, hl]; field_simp

/-- Sums over `A₀` are sums over the box. -/
lemma sum_A0_le {f : Torus3D L → ℝ} (hf : ∀ x, 0 ≤ f x) :
    ∑ j ∈ ctx.D.inp.A0, f j ≤ ∑ j : {x // x ∈ ctx.D.inp.Q}, f j.1 := by
  rw [Finset.sum_coe_sort ctx.D.inp.Q f]
  exact Finset.sum_le_sum_of_subset_of_nonneg ctx.D.inp.hA0_sub_Q fun x _ _ => hf x

open Classical in
/-- Sum over `A₀` of a function supported on the exterior sites. -/
lemma sum_ext_dite (g : {w // w ∈ ctx.D.extCoords} → ℝ) :
    ∑ i ∈ ctx.D.inp.A0, (if h : i ∈ ctx.D.extCoords then g ⟨i, h⟩ else 0) = ∑ u, g u := by
  have hsub : ctx.D.extCoords ⊆ ctx.D.inp.A0 := fun x hx =>
    (Finset.mem_filter.mp (Finset.mem_sdiff.mp hx).1).1
  rw [← Finset.sum_subset hsub fun x _ hx => dite_eq_right hx,
    ← Finset.sum_coe_sort ctx.D.extCoords (fun i => if h : i ∈ ctx.D.extCoords then g ⟨i, h⟩ else 0)]
  exact Finset.sum_congr rfl fun u _ => dite_eq_left u.2

/-! ## The exterior change of a completed branch -/

section Completed

variable (hc : (richRun ctx a ctx.N ω).status = .completed)

include hc

/-- The exterior change is the telescoped increment up to `t^{400}`. -/
lemma ext_close {i j : Torus3D L} (hi : i ∈ survivors (richRun ctx a ctx.N ω))
    (hj : j ∈ survivors (richRun ctx a ctx.N ω)) :
    ‖extChange (richRun ctx a ctx.N ω) (richRun ctx a ctx.N ω).E_cur i j -
      ∑ m ∈ Finset.range ctx.N, activeGInc ctx a ω m ⟨i, survivors_sub_Q _ hi⟩ ⟨j, survivors_sub_Q _ hj⟩‖ ≤
      (1 / 64) * ctx.D.inp.t ^ (400 : ℕ) := by
  have ht0 := ctx.D.inp.ht_pos
  have hnd : (richRun ctx a ctx.N ω).status ≠ .deadBranch := by rw [hc]; decide
  have hr := richRun_invariant ctx a ctx.N ω
  have hiA := (Finset.mem_sdiff.mp hi).1; have hjA := (Finset.mem_sdiff.mp hj).1
  have htel := (richRun_traceInv ctx a ω ctx.N).hG_tel hnd ⟨i, survivors_sub_Q _ hi⟩ ⟨j, survivors_sub_Q _ hj⟩ hiA hjA
  obtain ⟨idx, hidx⟩ := hr.hinit_cell hnd
  have hosc := (ctx.initCells_spec.1 idx _ hidx).2.2.2.2.2.2.2
  have hcs := hr.hcell_sub hnd
  have hext : extChange (richRun ctx a ctx.N ω) (richRun ctx a ctx.N ω).E_cur i j =
      (richRun ctx a ctx.N ω).G_full ⟨i, survivors_sub_Q _ hi⟩ ⟨j, survivors_sub_Q _ hj⟩ -
        entryInv ctx (richRun ctx a ctx.N ω).E_cur ⟨i, survivors_sub_Q _ hi⟩ ⟨j, survivors_sub_Q _ hj⟩ := by
    unfold extChange; rw [dite_eq_left ⟨hi, hj⟩, preInv_E_cur hr hnd]
  rw [hext]
  set r := richRun ctx a ctx.N ω
  have hE0 : r.E_cur ∈ Icc r.initLo r.initHi :=
    ⟨hcs.1.trans hcs.2.2.2.2.1, hcs.2.2.2.2.2.trans hcs.2.2.1⟩
  have hEm : (r.initLo + r.initHi) / 2 ∈ Icc r.initLo r.initHi :=
    ⟨by linarith only [hE0.1, hE0.2], by linarith only [hE0.1, hE0.2]⟩
  have h1 : ‖entryInv ctx r.E_cur ⟨i, survivors_sub_Q _ hi⟩ ⟨j, survivors_sub_Q _ hj⟩ -
      entryInv ctx ((r.initLo + r.initHi) / 2) ⟨i, survivors_sub_Q _ hi⟩ ⟨j, survivors_sub_Q _ hj⟩‖ ≤
      ctx.D.inp.t ^ (5800 : ℕ) := by
    let ia : {x // x ∈ qFilter ctx.D.inp.Q ctx.D.inp.A0} :=
      ⟨⟨i, survivors_sub_Q _ hi⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hiA⟩⟩
    let ja : {x // x ∈ qFilter ctx.D.inp.Q ctx.D.inp.A0} :=
      ⟨⟨j, survivors_sub_Q _ hj⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjA⟩⟩
    exact norm_entry_le_of_opNormLe (hosc _ hEm _ hE0) ia ja
  have h2 : (r.level : ℝ) * ctx.D.inp.t ^ (5500 : ℕ) ≤ 10 * ctx.D.inp.t ^ (5499 : ℕ) := by
    have h3 : (r.level : ℝ) ≤ 10 / ctx.D.inp.t := (Nat.cast_le.mpr hr.hlev_lt.le).trans (he5_Jmax_le ctx)
    refine (mul_le_mul_of_nonneg_right h3 (pow_nonneg ht0.le 5500)).trans_eq ?_
    rw [pow_succ ctx.D.inp.t 5499]; field_simp
  have h4 : ctx.D.inp.t ^ (5800 : ℕ) ≤ ctx.D.inp.t ^ (5499 : ℕ) := pow_le_pow_of_le_one ht0.le ctx.ht1 (by norm_num)
  have h5 : 11 * ctx.D.inp.t ^ (5499 : ℕ) ≤ 1 / 64 * ctx.D.inp.t ^ (400 : ℕ) := by
    have hS : (17 : ℝ) ≤ b9S ctx := (he5_S_bounds ctx.D.hcD_pos ctx.D.hCin_ge1 ctx.D.inp.hA_ge1 ht0 ctx.ht_ok).1
    have hS4 : b9S ctx ≤ b9S ctx ^ 4 := le_self_pow₀ (by linarith only [hS]) (by norm_num)
    have h := absorb4 ctx (x := 11) (C := 1) (e := ((5499 : ℕ) : ℝ)) (tg := ((400 : ℕ) : ℝ)) (by norm_num)
      (by norm_num) (by linarith only [hS, hS4]) (by norm_num)
    rwa [Real.rpow_natCast, Real.rpow_natCast] at h
  have h6 := norm_sub_le
    ((r.G_full ⟨i, survivors_sub_Q _ hi⟩ ⟨j, survivors_sub_Q _ hj⟩ -
      entryInv ctx ((r.initLo + r.initHi) / 2) ⟨i, survivors_sub_Q _ hi⟩ ⟨j, survivors_sub_Q _ hj⟩) -
      ∑ m ∈ Finset.range ctx.N, activeGInc ctx a ω m ⟨i, survivors_sub_Q _ hi⟩ ⟨j, survivors_sub_Q _ hj⟩)
    (entryInv ctx r.E_cur ⟨i, survivors_sub_Q _ hi⟩ ⟨j, survivors_sub_Q _ hj⟩ -
      entryInv ctx ((r.initLo + r.initHi) / 2) ⟨i, survivors_sub_Q _ hi⟩ ⟨j, survivors_sub_Q _ hj⟩)
  have h7 : ‖(r.G_full ⟨i, survivors_sub_Q _ hi⟩ ⟨j, survivors_sub_Q _ hj⟩ -
      entryInv ctx ((r.initLo + r.initHi) / 2) ⟨i, survivors_sub_Q _ hi⟩ ⟨j, survivors_sub_Q _ hj⟩) -
      ∑ m ∈ Finset.range ctx.N, activeGInc ctx a ω m ⟨i, survivors_sub_Q _ hi⟩ ⟨j, survivors_sub_Q _ hj⟩‖ ≤
      (r.level : ℝ) * ctx.D.inp.t ^ (5500 : ℕ) := htel
  refine le_trans (le_of_eq (congrArg norm ?_)) (h6.trans (by linarith only [h1, h2, h4, h5, h7]))
  ring

/-- Entries with an endpoint outside `K` are negligible. -/
lemma ext_far {i j : Torus3D L} (hout : i ∉ heatNearSet ctx.D.inp ∨ j ∉ heatNearSet ctx.D.inp) :
    ‖extChange (richRun ctx a ctx.N ω) (richRun ctx a ctx.N ω).E_cur i j‖ ≤
      (1 / 32) * ctx.D.inp.t ^ (400 : ℕ) := by
  have h0 := pow_nonneg ctx.D.inp.ht_pos.le 400
  by_cases h : i ∈ survivors (richRun ctx a ctx.N ω) ∧ j ∈ survivors (richRun ctx a ctx.N ω)
  · have h1 := ext_close ctx hc h.1 h.2
    have h2 := far_sum_le ctx (a := a) (ω := ω) le_rfl (i := ⟨i, survivors_sub_Q _ h.1⟩)
      (j := ⟨j, survivors_sub_Q _ h.2⟩) (Finset.mem_sdiff.mp h.1).1 (Finset.mem_sdiff.mp h.2).1 hout
    have h3 := norm_le_norm_add_norm_sub' (extChange (richRun ctx a ctx.N ω) (richRun ctx a ctx.N ω).E_cur i j)
      (∑ m ∈ Finset.range ctx.N, activeGInc ctx a ω m ⟨i, survivors_sub_Q _ h.1⟩ ⟨j, survivors_sub_Q _ h.2⟩)
    linarith only [h1, h2, h3]
  · rw [extChange_zero ctx h, norm_zero]; positivity

variable (hω : ω ∉ concreteBranchFail ctx a)

include hω

lemma ext_sp {i j : Torus3D L} (hiA : i ∈ ctx.D.inp.A0) (hjA : j ∈ ctx.D.inp.A0) :
    (1 + (torusL1Dist L i j : ℝ)) ^ betaPar *
      ‖extChange (richRun ctx a ctx.N ω) (richRun ctx a ctx.N ω).E_cur i j‖ ≤
      (1 / 5) * ctx.D.inp.t ^ (sPar / 2) := by
  have ht0 := ctx.D.inp.ht_pos
  have hw := weight_le ctx (ctx.D.inp.hA0_sub_Q hiA) (ctx.D.inp.hA0_sub_Q hjA)
  have hw0 : 0 ≤ (1 + (torusL1Dist L i j : ℝ)) ^ betaPar := Real.rpow_nonneg (add_nonneg zero_le_one (Nat.cast_nonneg _)) _
  have hT := Real.rpow_nonneg ht0.le (sPar / 2)
  by_cases hs : i ∈ survivors (richRun ctx a ctx.N ω) ∧ j ∈ survivors (richRun ctx a ctx.N ω)
  swap
  · rw [extChange_zero ctx hs, norm_zero, mul_zero]; exact mul_nonneg (by norm_num) hT
  by_cases hK : i ∈ heatNearSet ctx.D.inp ∧ j ∈ heatNearSet ctx.D.inp
  swap
  · have h1 := mul_le_mul_of_nonneg_left (ext_far ctx hc (not_and_or.mp hK)) hw0
    linarith only [h1, hw, hT]
  obtain ⟨hiE, hiu⟩ := surv_unread ctx hs.1 hK.1
  obtain ⟨hjE, hju⟩ := surv_unread ctx hs.2 hK.2
  have fi : FarRev ctx a ω ctx.N i := farRev_of_completed ctx (x := ⟨i, hiE⟩) hc hiu
  have fj : FarRev ctx a ω ctx.N j := farRev_of_completed ctx (x := ⟨j, hjE⟩) hc hju
  have hns : (richRun ctx a ctx.N ω).status ≠ .spatialFail := by rw [hc]; decide
  have h1 := pair_sum_le ctx hω le_rfl hns (i := ⟨i, survivors_sub_Q _ hs.1⟩)
    (j := ⟨j, survivors_sub_Q _ hs.2⟩) hK.1 hK.2 fi fj
  have h2 := ext_close ctx hc hs.1 hs.2
  have h3 := norm_le_norm_add_norm_sub' (extChange (richRun ctx a ctx.N ω) (richRun ctx a ctx.N ω).E_cur i j)
    (∑ m ∈ Finset.range ctx.N, activeGInc ctx a ω m ⟨i, survivors_sub_Q _ hs.1⟩ ⟨j, survivors_sub_Q _ hs.2⟩)
  have h4 := mul_le_mul_of_nonneg_left (h3.trans (add_le_add le_rfl h2)) hw0
  rw [mul_add] at h4
  linarith only [h1, h4, hw, hT]

open Classical in
/-- Decomposition of a rescaled row: telescoped row increments and a negligible part. -/
lemma row_dec (i : Torus3D L) : ∃ w e : {x // x ∈ ctx.D.inp.Q} → ℂ,
    (∀ j, (Real.sqrt ctx.D.inp.t : ℂ) *
      extChange (richRun ctx a ctx.N ω) (richRun ctx a ctx.N ω).E_cur i j.1 = w j + e j) ∧
    (∀ j, ‖e j‖ ≤ (1 / 32) * ctx.D.inp.t ^ (400 : ℕ)) ∧
    lpNorm2 w ≤ (1 / 20) * ctx.D.inp.t ^ (sPar / 2) ∧
    lpNorm4 w ≤ ctx.H_val ^ ((1 : ℝ) / 4) * ((1 / 20) * ctx.D.inp.t ^ (sPar / 2)) := by
  have ht0 := ctx.D.inp.ht_pos
  have hT := Real.rpow_nonneg ht0.le (sPar / 2)
  have h400 := pow_nonneg ht0.le 400
  have hH : 0 ≤ ctx.H_val ^ ((1 : ℝ) / 4) := Real.rpow_nonneg (Real.rpow_nonneg ht0.le _) _
  have h32 : 0 ≤ (1 / 32 : ℝ) * ctx.D.inp.t ^ (400 : ℕ) := mul_nonneg (by norm_num) h400
  have h20 : 0 ≤ (1 / 20 : ℝ) * ctx.D.inp.t ^ (sPar / 2) := mul_nonneg (by norm_num) hT
  have hsq1 : Real.sqrt ctx.D.inp.t ≤ 1 := Real.sqrt_le_one.mpr ctx.ht1
  have hsm : ∀ (z : ℂ) (x : ℝ), ‖z‖ ≤ x → ‖(Real.sqrt ctx.D.inp.t : ℂ) * z‖ ≤ x := fun z x hz => by
    rw [norm_mul, Complex.norm_of_nonneg (Real.sqrt_nonneg _)]
    exact (mul_le_of_le_one_left (norm_nonneg _) hsq1).trans hz
  by_cases hi : i ∈ survivors (richRun ctx a ctx.N ω) ∧ i ∈ heatNearSet ctx.D.inp
  · obtain ⟨hiE, hiu⟩ := surv_unread ctx hi.1 hi.2
    set iq : {x // x ∈ ctx.D.inp.Q} := ⟨i, survivors_sub_Q _ hi.1⟩ with hiq
    have hns : (richRun ctx a ctx.N ω).status ≠ .spatialFail := by rw [hc]; decide
    have fi : FarRev ctx a ω ctx.N i := farRev_of_completed ctx (x := ⟨i, hiE⟩) hc hiu
    have r2 := row2_sum_le ctx hω le_rfl hns (i := iq) hi.2 fi
    have r4 := row4_sum_le ctx hω le_rfl hns (i := iq) hi.2 fi
    set R := ∑ m ∈ Finset.range ctx.N, activeRowInc ctx a ω m iq with hR
    set w : {x // x ∈ ctx.D.inp.Q} → ℂ := fun j =>
      if j.1 ∈ survivors (richRun ctx a ctx.N ω) ∧ j.1 ∈ heatNearSet ctx.D.inp then R j else 0 with hw
    have hwR : ∀ j, ‖w j‖ ≤ ‖R j‖ := fun j => by
      rw [hw]; dsimp only; split_ifs
      · exact le_rfl
      · rw [norm_zero]; exact norm_nonneg _
    refine ⟨w, fun j => (Real.sqrt ctx.D.inp.t : ℂ) *
      extChange (richRun ctx a ctx.N ω) (richRun ctx a ctx.N ω).E_cur i j.1 - w j, fun j => by ring, fun j => ?_,
      (lpNorm2_mono hwR).trans r2, (lpNorm4_mono hwR).trans r4⟩
    rw [hw]; dsimp only
    by_cases hj : j.1 ∈ survivors (richRun ctx a ctx.N ω) ∧ j.1 ∈ heatNearSet ctx.D.inp
    · rw [ite_eq_left hj]
      obtain ⟨hjE, hju⟩ := surv_unread ctx hj.1 hj.2
      have hRj : R j = (Real.sqrt ctx.D.inp.t : ℂ) * ∑ m ∈ Finset.range ctx.N, activeGInc ctx a ω m iq j := by
        rw [hR, Finset.sum_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun m hm => (rowInc_eq_gInc ctx iq (v := ⟨j.1, hjE⟩) fun h =>
          hju (richRun_readSet_mono ctx a ω (Nat.succ_le_of_lt (Finset.mem_range.mp hm)) h)).symm
      rw [hRj, ← mul_sub]
      exact hsm _ _ ((ext_close ctx hc hi.1 hj.1).trans (by linarith only [h400]))
    · rw [ite_eq_right hj, sub_zero]
      refine hsm _ _ ?_
      rcases not_and_or.mp hj with h | h
      · rw [extChange_zero ctx fun h' => h h'.2, norm_zero]; exact h32
      · exact ext_far ctx hc (Or.inr h)
  · refine ⟨0, fun j => (Real.sqrt ctx.D.inp.t : ℂ) *
      extChange (richRun ctx a ctx.N ω) (richRun ctx a ctx.N ω).E_cur i j.1, fun j => by simp, fun j => ?_, ?_, ?_⟩
    · refine hsm _ _ ?_
      rcases not_and_or.mp hi with h | h
      · rw [extChange_zero ctx fun h' => h h'.1, norm_zero]; exact h32
      · exact ext_far ctx hc (Or.inl h)
    · rw [HeatDynamics.lpNorm2_zero]; exact h20
    · rw [show lpNorm4 (0 : {x // x ∈ ctx.D.inp.Q} → ℂ) = 0 by simp [lpNorm4]]; exact mul_nonneg hH h20

lemma ext_l2 (i : Torus3D L) :
    Real.sqrt (ctx.D.inp.t * ∑ j ∈ ctx.D.inp.A0,
      ‖extChange (richRun ctx a ctx.N ω) (richRun ctx a ctx.N ω).E_cur i j‖ ^ 2) ≤
      (1 / 5) * ctx.D.inp.t ^ (sPar / 2) := by
  have ht0 := ctx.D.inp.ht_pos
  obtain ⟨w, e, hdec, he, hw2, _⟩ := row_dec ctx hc hω i
  have h1 : ctx.D.inp.t * ∑ j ∈ ctx.D.inp.A0,
      ‖extChange (richRun ctx a ctx.N ω) (richRun ctx a ctx.N ω).E_cur i j‖ ^ 2 ≤ ∑ j, ‖(w + e) j‖ ^ 2 := by
    refine (mul_le_mul_of_nonneg_left (sum_A0_le ctx fun _ => sq_nonneg _) ht0.le).trans_eq ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Pi.add_apply, ← hdec j, norm_mul, Complex.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt ht0.le]
  have h2 := lpNorm2_le_card e (by positivity) he
  have h3 := card_tiny ctx
  have h4 := pow_le_small ctx (k := 370) (e := sPar / 2) (by unfold sPar; norm_num)
  have h5 := Real.rpow_nonneg ht0.le (sPar / 2)
  refine (Real.sqrt_le_sqrt h1).trans ((he5_lpNorm2_add_le w e).trans ?_)
  linarith only [hw2, h2, h3, h4, h5]

lemma ext_l4 (i : Torus3D L) :
    Real.sqrt (Real.sqrt (ctx.D.inp.t ^ 2 * ∑ j ∈ ctx.D.inp.A0,
      ‖extChange (richRun ctx a ctx.N ω) (richRun ctx a ctx.N ω).E_cur i j‖ ^ 4)) ≤
      (1 / 5) * ctx.D.inp.t ^ (sPar / 2) * ctx.D.inp.t ^ ((1 + deltaPar) / 4) := by
  have ht0 := ctx.D.inp.ht_pos
  obtain ⟨w, e, hdec, he, _, hw4⟩ := row_dec ctx hc hω i
  have h1 : ctx.D.inp.t ^ 2 * ∑ j ∈ ctx.D.inp.A0,
      ‖extChange (richRun ctx a ctx.N ω) (richRun ctx a ctx.N ω).E_cur i j‖ ^ 4 ≤ (lpNorm4 (w + e) ^ 2) ^ 2 := by
    rw [← pow_mul, lpNorm4_pow4]
    refine (mul_le_mul_of_nonneg_left (sum_A0_le ctx fun _ => by positivity) (sq_nonneg _)).trans_eq ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Pi.add_apply, ← hdec j, norm_mul, Complex.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
      show Real.sqrt ctx.D.inp.t ^ 4 = (Real.sqrt ctx.D.inp.t ^ 2) ^ 2 by ring, Real.sq_sqrt ht0.le]
  have h2 := lpNorm4_le_card e (by positivity) he
  have h3 := card_tiny ctx
  have hHe : ctx.H_val ^ ((1 : ℝ) / 4) = ctx.D.inp.t ^ ((1 + deltaPar) / 4) := by
    unfold HeatExecCtx.H_val; rw [← Real.rpow_mul ht0.le]; congr 1; ring
  have h4 : ctx.D.inp.t ^ (370 : ℕ) ≤ ctx.D.inp.t ^ (sPar / 2) * ctx.D.inp.t ^ ((1 + deltaPar) / 4) := by
    rw [← Real.rpow_add ht0]
    exact pow_le_small ctx (by unfold sPar deltaPar; norm_num)
  have h5 : 0 ≤ ctx.D.inp.t ^ (sPar / 2) * ctx.D.inp.t ^ ((1 + deltaPar) / 4) := by positivity
  rw [hHe] at hw4
  have h6 : Real.sqrt (Real.sqrt (ctx.D.inp.t ^ 2 * ∑ j ∈ ctx.D.inp.A0,
      ‖extChange (richRun ctx a ctx.N ω) (richRun ctx a ctx.N ω).E_cur i j‖ ^ 4)) ≤ lpNorm4 (w + e) := by
    refine (Real.sqrt_le_sqrt (Real.sqrt_le_sqrt h1)).trans_eq ?_
    rw [Real.sqrt_sq (sq_nonneg _), Real.sqrt_sq (lpNorm4_nonneg _)]
  refine h6.trans ((he5_lpNorm4_add_le w e).trans ?_)
  linarith only [hw4, h2, h3, h4, h5]

open Classical in
lemma ext_hs :
    ctx.D.inp.t * ∑ i ∈ ctx.D.inp.A0, ∑ j ∈ ctx.D.inp.A0,
      ‖extChange (richRun ctx a ctx.N ω) (richRun ctx a ctx.N ω).E_cur i j‖ ^ 2 ≤
      (1 / 5) * ctx.D.inp.t ^ (-(1 + (1 / 2 : ℝ) * deltaPar)) := by
  have ht0 := ctx.D.inp.ht_pos
  set F : {w // w ∈ ctx.D.extCoords} × {w // w ∈ ctx.D.extCoords} → ℂ := fun p =>
      if LivePair ctx a ω ctx.N p then (Real.sqrt ctx.D.inp.t : ℂ) *
          ∑ m ∈ Finset.range ctx.N, activeGInc ctx a ω m (extInQ ctx.D p.1) (extInQ ctx.D p.2)
      else 0 with hF
  have hFn : lpNorm2 F ≤ (1 / 6) * ctx.D.inp.t ^ ((-1 - (1 / 2 : ℝ) * deltaPar) / 2) := hs_sum_le ctx hω le_rfl
  set W : Torus3D L → Torus3D L → ℝ := fun i j =>
    if hi : i ∈ ctx.D.extCoords then if hj : j ∈ ctx.D.extCoords then ‖F (⟨i, hi⟩, ⟨j, hj⟩)‖ ^ 2 else 0 else 0 with hW
  have hW0 : ∀ i j, 0 ≤ W i j := fun i j => by
    rw [hW]; dsimp only; split_ifs
    · exact sq_nonneg _
    · exact le_rfl
    · exact le_rfl
  set ε : ℝ := (1 / 32) * ctx.D.inp.t ^ (400 : ℕ) with hε
  have hε0 : 0 ≤ ε := by positivity
  have hterm : ∀ i j : Torus3D L,
      ctx.D.inp.t * ‖extChange (richRun ctx a ctx.N ω) (richRun ctx a ctx.N ω).E_cur i j‖ ^ 2 ≤
        2 * W i j + 2 * ε ^ 2 := fun i j => by
    set z := extChange (richRun ctx a ctx.N ω) (richRun ctx a ctx.N ω).E_cur i j with hz
    have hsmall : ‖z‖ ≤ ε → ctx.D.inp.t * ‖z‖ ^ 2 ≤ 2 * W i j + 2 * ε ^ 2 := fun h => by
      have h1 : ctx.D.inp.t * ‖z‖ ^ 2 ≤ 1 * ε ^ 2 :=
        mul_le_mul ctx.ht1 (pow_le_pow_left₀ (norm_nonneg _) h 2) (sq_nonneg _) zero_le_one
      linarith only [h1, hW0 i j, sq_nonneg ε]
    by_cases hs : i ∈ survivors (richRun ctx a ctx.N ω) ∧ j ∈ survivors (richRun ctx a ctx.N ω)
    swap
    · exact hsmall (by rw [hz, extChange_zero ctx hs, norm_zero]; exact hε0)
    by_cases hK : i ∈ heatNearSet ctx.D.inp ∧ j ∈ heatNearSet ctx.D.inp
    swap
    · exact hsmall (ext_far ctx hc (not_and_or.mp hK))
    obtain ⟨hiE, hiu⟩ := surv_unread ctx hs.1 hK.1
    obtain ⟨hjE, hju⟩ := surv_unread ctx hs.2 hK.2
    have hcl := ext_close ctx hc hs.1 hs.2
    set d := ∑ m ∈ Finset.range ctx.N, activeGInc ctx a ω m ⟨i, survivors_sub_Q _ hs.1⟩ ⟨j, survivors_sub_Q _ hs.2⟩
    have hWv : W i j = ctx.D.inp.t * ‖d‖ ^ 2 := by
      rw [hW]; dsimp only; rw [dite_eq_left hiE, dite_eq_left hjE, hF]; dsimp only
      rw [ite_eq_left (show LivePair ctx a ω ctx.N (⟨i, hiE⟩, ⟨j, hjE⟩) from ⟨hiu, hju⟩), norm_mul,
        Complex.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt ht0.le]
      rfl
    have h1 : ‖z‖ ≤ ‖d‖ + ε := by
      have := norm_le_norm_add_norm_sub' z d
      rw [hε]; linarith only [this, hcl, pow_nonneg ht0.le 400]
    have h2 : ‖z‖ ^ 2 ≤ 2 * ‖d‖ ^ 2 + 2 * ε ^ 2 := by
      have := pow_le_pow_left₀ (norm_nonneg _) h1 2
      nlinarith only [this, sq_nonneg (‖d‖ - ε)]
    have h3 := mul_le_mul_of_nonneg_left h2 ht0.le
    have h4 : ctx.D.inp.t * ε ^ 2 ≤ 1 * ε ^ 2 := mul_le_mul_of_nonneg_right ctx.ht1 (sq_nonneg _)
    rw [hWv]; linarith only [h3, h4]
  have hWs : ∑ i ∈ ctx.D.inp.A0, ∑ j ∈ ctx.D.inp.A0, W i j = lpNorm2 F ^ 2 := by
    have h1 : ∀ i, ∑ j ∈ ctx.D.inp.A0, W i j =
        if hi : i ∈ ctx.D.extCoords then ∑ v, ‖F (⟨i, hi⟩, v)‖ ^ 2 else 0 := fun i => by
      rw [hW]; dsimp only
      by_cases hi : i ∈ ctx.D.extCoords
      · simp only [dite_eq_left hi]
        exact sum_ext_dite ctx fun v => ‖F (⟨i, hi⟩, v)‖ ^ 2
      · simp only [dite_eq_right hi, Finset.sum_const_zero]
    simp only [h1]
    rw [sum_ext_dite ctx fun u => ∑ v, ‖F (u, v)‖ ^ 2, HeatDynamics.lpNorm2_sq, Fintype.sum_prod_type]
  have hcard : (ctx.D.inp.A0.card : ℝ) * ε ≤ 1 / 32 := by
    have h1 : (ctx.D.inp.A0.card : ℝ) ≤ (Fintype.card {w // w ∈ ctx.D.inp.Q} : ℝ) := by
      rw [Fintype.card_coe]; exact_mod_cast Finset.card_le_card ctx.D.inp.hA0_sub_Q
    have h2 := (mul_le_mul_of_nonneg_right h1 hε0).trans (card_tiny ctx)
    have h3 : ctx.D.inp.t ^ (370 : ℕ) ≤ 1 := pow_le_one₀ ht0.le ctx.ht1
    linarith only [h2, h3]
  have hF2 : lpNorm2 F ^ 2 ≤ (1 / 36) * ctx.D.inp.t ^ (-(1 + (1 / 2 : ℝ) * deltaPar)) := by
    refine (pow_le_pow_left₀ (lpNorm2_nonneg _) hFn 2).trans_eq ?_
    rw [mul_pow, ← Real.rpow_natCast (ctx.D.inp.t ^ _), ← Real.rpow_mul ht0.le]
    norm_num; ring_nf
  have hone : (1 : ℝ) ≤ ctx.D.inp.t ^ (-(1 + (1 / 2 : ℝ) * deltaPar)) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos ht0 ctx.ht1 (by unfold deltaPar; norm_num)
  have hsum : ctx.D.inp.t * ∑ i ∈ ctx.D.inp.A0, ∑ j ∈ ctx.D.inp.A0,
      ‖extChange (richRun ctx a ctx.N ω) (richRun ctx a ctx.N ω).E_cur i j‖ ^ 2 ≤
      2 * lpNorm2 F ^ 2 + 2 * ((ctx.D.inp.A0.card : ℝ) * ε) ^ 2 := by
    rw [Finset.mul_sum]
    refine (Finset.sum_le_sum fun i _ => ?_ :
      _ ≤ ∑ i ∈ ctx.D.inp.A0, (2 * ∑ j ∈ ctx.D.inp.A0, W i j + (ctx.D.inp.A0.card : ℝ) * (2 * ε ^ 2))).trans_eq ?_
    · rw [Finset.mul_sum]
      refine (Finset.sum_le_sum fun j _ => hterm i j).trans_eq ?_
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
    · rw [Finset.sum_add_distrib, ← Finset.mul_sum, hWs, Finset.sum_const, nsmul_eq_mul]; ring
  have h9 := pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg _) hε0) hcard 2
  linarith only [hsum, hF2, hone, h9]

open Classical in
lemma ext_diag :
    ∃ x y : Torus3D L → ℂ, (∀ i ∈ ctx.D.inp.A0,
      extChange (richRun ctx a ctx.N ω) (richRun ctx a ctx.N ω).E_cur i i = x i + y i) ∧
    (∑ i ∈ ctx.D.inp.A0, ‖x i‖ ^ 2 ≤ (1 / 5) * ctx.D.inp.t ^ (-(1 : ℝ) + (58 / 100 : ℝ) * deltaPar)) ∧
    (∀ i ∈ ctx.D.inp.A0, ‖y i‖ ≤ (1 / 5) * ctx.D.inp.t ^ ((31 / 100 : ℝ) * deltaPar)) := by
  have ht0 := ctx.D.inp.ht_pos
  set P : Torus3D L → ℝ := fun i => if h : i ∈ ctx.D.inp.Q then
    ‖b9X ctx a ω ctx.N ⟨i, h⟩‖ + b9W ctx a ω ctx.N ⟨i, h⟩ else 0 with hP
  have hP0 : ∀ i, 0 ≤ P i := fun i => by
    rw [hP]; dsimp only; split_ifs
    · exact add_nonneg (norm_nonneg _) (b9W_nonneg ctx a ω ctx.N _)
    · exact le_rfl
  set q : ℝ := (1 / 5) * ctx.D.inp.t ^ ((31 / 100 : ℝ) * deltaPar) with hq
  have hT := Real.rpow_nonneg ht0.le ((31 / 100 : ℝ) * deltaPar)
  have hq0 : 0 ≤ q := by positivity
  have h400 := pow_le_small ctx (k := 400) (e := (31 / 100 : ℝ) * deltaPar) (by unfold deltaPar; norm_num)
  have hb : ∀ i, ‖extChange (richRun ctx a ctx.N ω) (richRun ctx a ctx.N ω).E_cur i i‖ ≤ P i + q := fun i => by
    by_cases hs : i ∈ survivors (richRun ctx a ctx.N ω)
    swap
    · rw [extChange_zero ctx fun h => hs h.1, norm_zero]; exact add_nonneg (hP0 i) hq0
    by_cases hK : i ∈ heatNearSet ctx.D.inp
    swap
    · have := ext_far ctx hc (i := i) (j := i) (Or.inl hK)
      rw [hq]; linarith only [this, hP0 i, h400, hT]
    obtain ⟨hiE, hiu⟩ := surv_unread ctx hs hK
    have h1 := diag_sum_le ctx hω le_rfl hiu
    have h2 := ext_close ctx hc hs hs
    have h3 := norm_le_norm_add_norm_sub' (extChange (richRun ctx a ctx.N ω) (richRun ctx a ctx.N ω).E_cur i i)
      (∑ m ∈ Finset.range ctx.N, activeGInc ctx a ω m ⟨i, survivors_sub_Q _ hs⟩ ⟨i, survivors_sub_Q _ hs⟩)
    have h4 : P i = ‖b9X ctx a ω ctx.N (extInQ ctx.D ⟨i, hiE⟩)‖ + b9W ctx a ω ctx.N (extInQ ctx.D ⟨i, hiE⟩) := by
      rw [hP]; dsimp only; rw [dite_eq_left (survivors_sub_Q _ hs)]; rfl
    have h5 : ‖∑ m ∈ Finset.range ctx.N, activeGInc ctx a ω m ⟨i, survivors_sub_Q _ hs⟩ ⟨i, survivors_sub_Q _ hs⟩‖ ≤
        P i + (1 / 32) * ctx.D.inp.t ^ ((31 / 100 : ℝ) * deltaPar) := by rw [h4]; exact h1
    rw [hq]; linarith only [h2, h3, h5, h400, hT]
  choose x y hxy hx hy using fun i => split_bound (hP0 i) hq0 (hb i)
  refine ⟨x, y, fun i _ => hxy i, ?_, fun i _ => hy i⟩
  have hX : ∑ i, ‖b9X ctx a ω ctx.N i‖ ^ 2 ≤ (1 / 100) * ctx.D.inp.t ^ (-(1 : ℝ) + (58 / 100 : ℝ) * deltaPar) := by
    have h := (not_mem_concreteBranchFail_unpack ctx a hω).2.2.1 ctx.N le_rfl
    have h2 := pow_le_pow_left₀ (lpNorm2_nonneg _) h.le 2
    rw [HeatDynamics.lpNorm2_sq, div_pow, ← Real.rpow_natCast, ← Real.rpow_mul ht0.le] at h2
    refine h2.trans_eq ?_
    norm_num; ring_nf
  have hWs := b9W_sq_sum_le ctx a hω (k := ctx.N) le_rfl
  have hWa : (1 / 16) * b9S ctx ^ 4 * ctx.D.inp.t ^ (-1 + deltaPar - 2 / (10 : ℝ) ^ 9) ≤
      1 / 64 * ctx.D.inp.t ^ (-(1 : ℝ) + (58 / 100 : ℝ) * deltaPar) :=
    absorb4 ctx (C := 1 / 16) (by norm_num) (by norm_num) le_rfl (by unfold deltaPar; norm_num)
  have h1 : ∑ i ∈ ctx.D.inp.A0, ‖x i‖ ^ 2 ≤ ∑ i : {w // w ∈ ctx.D.inp.Q}, P i.1 ^ 2 :=
    (Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (hx i) 2).trans
      (sum_A0_le ctx fun _ => sq_nonneg _)
  have h2 : ∑ i : {w // w ∈ ctx.D.inp.Q}, P i.1 ^ 2 ≤
      2 * ∑ i, ‖b9X ctx a ω ctx.N i‖ ^ 2 + 2 * ∑ i, b9W ctx a ω ctx.N i ^ 2 := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    have h4 : P i.1 = ‖b9X ctx a ω ctx.N i‖ + b9W ctx a ω ctx.N i := by
      rw [hP]; dsimp only; rw [dite_eq_left i.2]
    rw [h4]; nlinarith only [sq_nonneg (‖b9X ctx a ω ctx.N i‖ - b9W ctx a ω ctx.N i)]
  have h3 := Real.rpow_nonneg ht0.le (-(1 : ℝ) + (58 / 100 : ℝ) * deltaPar)
  linarith only [h1, h2, hX, hWs, hWa, h3]

/-- **The five bounds (2) for a completed branch.** Off the numerical failure event of its branch, a
branch which is completed at time `N` satisfies them with every constant `C ≥ 1/5`. -/
theorem completed_exteriorBounds {C : ℝ} (hC : 1 / 5 ≤ C) : ExteriorBounds (richRun ctx a ctx.N ω) C := by
  have ht0 := ctx.D.inp.ht_pos
  have up : ∀ {x y : ℝ}, 0 ≤ y → x ≤ (1 / 5) * y → x ≤ C * y := fun hy h =>
    h.trans (mul_le_mul_of_nonneg_right hC hy)
  obtain ⟨x, y, h1, h2, h3⟩ := ext_diag ctx hc hω
  refine ⟨fun i hi j hj => up (by positivity) (ext_sp ctx hc hω hi hj), fun i _ => up (by positivity) (ext_l2 ctx hc hω i),
    fun i _ => ?_, up (by positivity) (ext_hs ctx hc hω),
    x, y, h1, up (by positivity) h2, fun i hi => up (by positivity) (h3 i hi)⟩
  rw [mul_assoc]
  exact up (by positivity) ((ext_l4 ctx hc hω i).trans_eq (mul_assoc _ _ _))

end Completed

end

end Anderson3D.GapBIn
