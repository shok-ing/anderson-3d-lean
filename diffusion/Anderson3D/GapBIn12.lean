import Anderson3D.GapBIn11

/-!
# Part B inputs, section 12: summed bounds for rows and pairs of surviving sites

* `envS_sum_le` : off `concreteBranchFail`, up to a time that is not a spatial stop, the refined envelope
  sums to at most `(1/8) t^{s/2 + 4e-26}`.
* `pair_sum_le`, `row2_sum_le`, `row4_sum_le` : the telescoped increments of pairs and rows far from the
  reversals are at most `t^{s/2} / 20` in the weighted, the `ℓ²` and the normalized `ℓ⁴` norm.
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

/-- Target exponent with room for one more structural constant. -/
def tgtS : ℝ := sPar / 2 + 4 / (10 : ℝ) ^ 26

/-- One structural constant is absorbed by `t^{4e-26}`. -/
lemma absorb_S {x : ℝ} (hx : x ≤ b9S ctx) :
    8 * x * ctx.D.inp.t ^ tgtS ≤ (1 / 8) * ctx.D.inp.t ^ (sPar / 2) := by
  have ht0 := ctx.D.inp.ht_pos; have ht1 := ctx.ht1
  have hSb := he5_S_bounds ctx.D.hcD_pos ctx.D.hCin_ge1 ctx.D.inp.hA_ge1 ht0 ctx.ht_ok
  have hS : (17 : ℝ) ≤ b9S ctx := hSb.1
  have h := he5_absorb_S4_plain (S := b9S ctx) (t := ctx.D.inp.t) (e := tgtS) (target := sPar / 2) (C_mul := 8)
    (B0 := ctx.D.inp.B0) ht0 ht1 (by linarith only [hS]) (by norm_num) hSb.2.1 hSb.2.2.1
    (by unfold tgtS; norm_num) (by norm_num)
  have hS4 : b9S ctx ≤ b9S ctx ^ 4 := by
    calc b9S ctx = b9S ctx ^ 1 := (pow_one _).symm
      _ ≤ b9S ctx ^ 4 := pow_le_pow_right₀ (by linarith only [hS]) (by norm_num)
  have h2 : 8 * x * ctx.D.inp.t ^ tgtS ≤ 8 * b9S ctx ^ 4 * ctx.D.inp.t ^ tgtS :=
    mul_le_mul_of_nonneg_right (by linarith only [hx, hS4]) (Real.rpow_nonneg ht0.le _)
  have h3 := Real.rpow_nonneg ht0.le (sPar / 2)
  linarith only [h, h2, h3]

/-- **Refined row budget.** -/
theorem envS_sum_le {a : HeatBranchAddr ctx.M_init ctx.M_child ctx.J_max}
    {ω : {x // x ∈ ctx.D.extCoords} → Bool} (hω : ω ∉ concreteBranchFail ctx a) {n : ℕ} (hn : n ≤ ctx.N)
    (hns : (richRun ctx a n ω).status ≠ .spatialFail)
    {u : {w // w ∈ ctx.D.inp.Q}} (hu : u.1 ∈ heatNearSet ctx.D.inp) :
    ∑ m ∈ Finset.range n, envS ctx a ω u m ≤ (1 / 8) * ctx.D.inp.t ^ tgtS := by
  have ht0 := ctx.D.inp.ht_pos; have ht1 := ctx.ht1; have hA := ctx.D.inp.hA_ge1
  have hlam0 := ctx.D.hlam_pos
  have hlam1 : ctx.D.inp.lam ≤ 1 := (ctx.ht_ok.2.1.trans (min_le_left _ _)).trans (by norm_num)
  obtain ⟨hS17, hSmain, hStiny, hCpt_le, hC1_le, _, _, _, _, _, _, _, _, hA_le⟩ :=
    he5_S_bounds ctx.D.hcD_pos ctx.D.hCin_ge1 hA ht0 ctx.ht_ok
  set S := he5S ctx.D.c_D ctx.D.C_in ctx.D.inp.A_bound with hS_def
  have ⟨hCpt0, hC10, _⟩ := heConsts_pos ctx.D.hcD_pos ctx.D.hCin_ge1 hA
  have hS4 : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → x ≤ S → y ≤ S → x * y ≤ S ^ 4 := fun x y _ hy0 hx hy => by
    have h1 : x * y ≤ S * S := mul_le_mul hx hy hy0 (by linarith only [hS17])
    have h2 : S ^ 2 ≤ S ^ 4 := pow_le_pow_right₀ (by linarith only [hS17]) (by norm_num)
    linarith only [h1, h2, sq S]
  have habs : ∀ C e : ℝ, 0 ≤ C → C ≤ (10 : ℝ) ^ 7 → 7 / (10 : ℝ) ^ 26 ≤ e →
      C * S ^ 4 * ctx.D.inp.t ^ e ≤ 1 / 64 * ctx.D.inp.t ^ tgtS := fun C e hC0 hC he =>
    he5_absorb_S4_plain (B0 := ctx.D.inp.B0) ht0 ht1 (by linarith only [hS17]) hC0 hSmain hStiny
      (le_trans (by unfold tgtS sPar; norm_num) he) hC
  have hAC : ctx.D.inp.A_bound * heCpt ctx.D.C_in ≤ S ^ 4 := hS4 _ _ (by linarith only [hA]) hCpt0.le hA_le hCpt_le
  have hCA : heC1 ctx.D.C_in * ctx.D.inp.A_bound ≤ S ^ 4 := hS4 _ _ hC10.le (by linarith only [hA]) hC1_le hA_le
  set K2 : ℝ := 2 * ctx.D.inp.A_bound * heCpt ctx.D.C_in with hK2
  have hK20 : 0 ≤ K2 := by positivity
  have hK2S : K2 ≤ 2 * S ^ 4 := by rw [hK2]; linarith only [hAC]
  have hsplit : ∑ m ∈ Finset.range n, envS ctx a ω u m =
      heC1 ctx.D.C_in * ∑ m ∈ Finset.range n, b8Prim ctx a ω u m +
      K2 * (b8Late ctx * (ctx.D.inp.t / ctx.D.inp.lam)) * ∑ m ∈ Finset.range n, b8NP ctx a ω u m +
      3 * K2 * (b8Late ctx * ctx.D.inp.lam * ctx.D.inp.t ^ (uPar * betaPar)) *
        ∑ m ∈ Finset.range n, b8NR ctx a ω u m +
      K2 * Real.sqrt ctx.D.inp.t * ∑ m ∈ Finset.range n, b8Ex ctx a ω m +
      K2 * ctx.D.inp.t ^ (chiPar * betaPar) * ∑ m ∈ Finset.range n, b8ExRev ctx a ω m := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    rfl
  have hp1 : heC1 ctx.D.C_in * ∑ m ∈ Finset.range n, b8Prim ctx a ω u m ≤ 1 / 64 * ctx.D.inp.t ^ tgtS := by
    have h1 := mul_le_mul_of_nonneg_left (b8_prim_sum_le ctx a ω hn hu) hC10.le
    have h2 := mul_le_mul_of_nonneg_right hCA (Real.rpow_nonneg ht0.le ((29 / 100 : ℝ) * deltaPar))
    have h3 := habs 4 ((29 / 100 : ℝ) * deltaPar) (by norm_num) (by norm_num) (by unfold deltaPar; norm_num)
    linarith only [h1, h2, h3]
  have hT0 : 0 ≤ ctx.D.inp.t ^ tgtS := Real.rpow_nonneg ht0.le _
  have hp2 : K2 * (b8Late ctx * (ctx.D.inp.t / ctx.D.inp.lam)) * ∑ m ∈ Finset.range n, b8NP ctx a ω u m ≤
      1 / 64 * ctx.D.inp.t ^ tgtS := by
    by_cases hlate : ctx.D.inp.t ^ aPar < ctx.D.inp.lam
    swap
    · rw [b8Late_eq_zero ctx hlate]; simp only [zero_mul, mul_zero]; positivity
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
        250 * S ^ 4 * ctx.D.inp.t ^ ((1 - aPar) + (-3 * chiPar)) := by
      rw [Real.rpow_add ht0]; ring
    exact h3.trans (h4.le.trans (habs 250 _ (by norm_num) (by norm_num) (by unfold aPar chiPar; norm_num)))
  have hp3 : 3 * K2 * (b8Late ctx * ctx.D.inp.lam * ctx.D.inp.t ^ (uPar * betaPar)) *
      ∑ m ∈ Finset.range n, b8NR ctx a ω u m ≤ 1 / 64 * ctx.D.inp.t ^ tgtS := by
    by_cases hlate : ctx.D.inp.t ^ aPar < ctx.D.inp.lam
    swap
    · rw [b8Late_eq_zero ctx hlate]; simp only [zero_mul, mul_zero]; positivity
    rw [b8Late_eq_one ctx hlate, one_mul]
    have h1 := b8_NR_sum_le ctx a ω n u (richRun_spatialCap_of_ne_spatialFail ctx a ω n hns hlate)
    have hτ0 := Real.rpow_nonneg ht0.le (uPar * betaPar)
    have h2 : 3 * K2 * (ctx.D.inp.lam * ctx.D.inp.t ^ (uPar * betaPar)) ≤
        6 * S ^ 4 * ctx.D.inp.t ^ (uPar * betaPar) :=
      mul_le_mul (by linarith only [hK2S]) (mul_le_of_le_one_left hτ0 hlam1) (by positivity) (by positivity)
    have h3 := mul_le_mul h2 h1 (Finset.sum_nonneg fun m _ => b8NR_nonneg ctx a ω u m) (by positivity)
    have h4 := he5_absorb_S4_rpow (S := S) (t := ctx.D.inp.t) (e := uPar * betaPar) (target := tgtS) (C_mul := 6)
      (B0 := ctx.D.inp.B0) ht0 ht1 (by linarith only [hS17]) (by norm_num) hSmain hStiny
      (by unfold tgtS sPar uPar betaPar; norm_num) (by norm_num)
    refine h3.trans (le_trans ?_ h4)
    have hB : (ctx.D.inp.B0 : ℝ) ≤ ((2 * ctx.D.inp.B0 + 4 : ℕ) : ℝ) := by exact_mod_cast (by omega)
    have h5 := mul_le_mul_of_nonneg_right hB
      (by positivity : 0 ≤ 6 * S ^ 4 * ctx.D.inp.t ^ (uPar * betaPar))
    linarith only [h5]
  have hp4 : K2 * Real.sqrt ctx.D.inp.t * ∑ m ∈ Finset.range n, b8Ex ctx a ω m ≤ 1 / 64 * ctx.D.inp.t ^ tgtS := by
    have h1 := mul_le_mul_of_nonneg_left (b8_Ex_sum_le ctx a ω hn)
      (by positivity : 0 ≤ K2 * Real.sqrt ctx.D.inp.t)
    have h2 : K2 * Real.sqrt ctx.D.inp.t * (2 * ctx.D.inp.t ^ (-(5 / 1000 : ℝ))) =
        2 * (K2 * ctx.D.inp.t ^ ((1 / 2 : ℝ) + -(5 / 1000))) := by
      rw [Real.rpow_add ht0, ← Real.sqrt_eq_rpow]; ring
    have h3 := mul_le_mul_of_nonneg_right hK2S (Real.rpow_nonneg ht0.le ((1 / 2 : ℝ) + -(5 / 1000)))
    have h4 := habs 4 ((1 / 2 : ℝ) + -(5 / 1000)) (by norm_num) (by norm_num) (by norm_num)
    linarith only [h1, h2, h3, h4]
  have hp5 : K2 * ctx.D.inp.t ^ (chiPar * betaPar) * ∑ m ∈ Finset.range n, b8ExRev ctx a ω m ≤
      1 / 64 * ctx.D.inp.t ^ tgtS := by
    have h1 := mul_le_mul_of_nonneg_left (b8_ExRev_sum_le ctx a hω hn)
      (mul_nonneg hK20 (Real.rpow_nonneg ht0.le (chiPar * betaPar)))
    have h2 : K2 * ctx.D.inp.t ^ (chiPar * betaPar) * ctx.D.inp.t ^ (-(1 / (10 : ℝ) ^ 9)) =
        K2 * ctx.D.inp.t ^ (chiPar * betaPar + -(1 / (10 : ℝ) ^ 9)) := by
      rw [Real.rpow_add ht0]; ring
    have h3 := mul_le_mul_of_nonneg_right hK2S
      (Real.rpow_nonneg ht0.le (chiPar * betaPar + -(1 / (10 : ℝ) ^ 9)))
    have h4 := habs 2 (chiPar * betaPar + -(1 / (10 : ℝ) ^ 9)) (by norm_num) (by norm_num)
      (by unfold chiPar betaPar; norm_num)
    linarith only [h1, h2, h3, h4]
  rw [hsplit]
  linarith only [hp1, hp2, hp3, hp4, hp5, hT0]

section Sums

variable {a : HeatBranchAddr ctx.M_init ctx.M_child ctx.J_max} {ω : {x // x ∈ ctx.D.extCoords} → Bool}
  {n : ℕ}

lemma rowInc_split (i : {w // w ∈ ctx.D.inp.Q}) :
    ∑ m ∈ Finset.range n, activeRowInc ctx a ω m i =
      ∑ m ∈ Finset.range n, (b7bRawAt ctx a ω i m - b7bMeanAt ctx a ω i m) +
        ∑ m ∈ Finset.range n, b8bZ ctx a ω i m := by
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun m _ => by unfold b8bZ; abel

/-- `ℓ²` size of the non-martingale part of a far row. -/
lemma Z_lpNorm2_le {i : {w // w ∈ ctx.D.inp.Q}} (hi : i.1 ∈ heatNearSet ctx.D.inp)
    (hfi : FarRev ctx a ω n i.1) {m : ℕ} (hmn : m < n) :
    lpNorm2 (b8bZ ctx a ω i m) ≤ heCw ctx.D.c_D ctx.D.inp.A_bound * envS ctx a ω i m := by
  by_cases hact : (richRun ctx a m ω).status = .active
  · obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp ((richRun_basic ctx a m ω).2.1 hact).2
    have hκ := kappa_live_le_envS ctx hmn hact hc hi hfi
    have hh := (he5_step_pointwise ctx a ω hact hc).2.2.2.2.2.2.1
    rw [b8b_Z_eq ctx a hact hc hi]
    set κ := b8bKappa ctx (richRun ctx a m ω) i c (ω c) * (richRun ctx a m ω).liveRow ctx i (extInQ ctx.D c) with hκd
    have h1 : lpNorm2 (fun j => if j ∈ Finset.univ.erase (extInQ ctx.D c) then
        κ * (richRun ctx a m ω).hCur ctx (extInQ ctx.D c) j else 0) ≤
        ‖κ‖ * lpNorm2 (fun j => (richRun ctx a m ω).hCur ctx (extInQ ctx.D c) j) := by
      rw [← he5_lpNorm2_smul]; unfold lpNorm2
      refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun j _ => pow_le_pow_left₀ (norm_nonneg _) ?_ 2)
      by_cases hj : j ∈ Finset.univ.erase (extInQ ctx.D c)
      · exact le_of_eq (congrArg norm (ite_eq_left hj))
      · refine le_trans (le_of_eq (congrArg norm (ite_eq_right hj))) ?_
        rw [norm_zero]; exact norm_nonneg _
    refine h1.trans ?_
    rw [mul_comm (heCw ctx.D.c_D ctx.D.inp.A_bound), hκd, norm_mul]
    exact mul_le_mul hκ hh (Real.sqrt_nonneg _) (envS_nonneg ctx a ω i m)
  · rw [b8b_Z_zero ctx a hact i, HeatDynamics.lpNorm2_zero]
    refine mul_nonneg ?_ (envS_nonneg ctx a ω i m)
    exact (heConsts_pos ctx.D.hcD_pos ctx.D.hCin_ge1 ctx.D.inp.hA_ge1).2.2.2.2.2.1.le

variable (hω : ω ∉ concreteBranchFail ctx a) (hn : n ≤ ctx.N)
  (hns : (richRun ctx a n ω).status ≠ .spatialFail)

include hω hn hns

/-- Weighted telescoped increment of a pair of far rows. -/
theorem pair_sum_le {i j : {w // w ∈ ctx.D.inp.Q}} (hi : i.1 ∈ heatNearSet ctx.D.inp)
    (hj : j.1 ∈ heatNearSet ctx.D.inp) (hfi : FarRev ctx a ω n i.1) (hfj : FarRev ctx a ω n j.1) :
    (1 + (torusL1Dist L i.1 j.1 : ℝ)) ^ betaPar * ‖∑ m ∈ Finset.range n, activeGInc ctx a ω m i j‖ ≤
      (1 / 20) * ctx.D.inp.t ^ (sPar / 2) := by
  have hA := ctx.D.inp.hA_ge1
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hA_le⟩ :=
    he5_S_bounds ctx.D.hcD_pos ctx.D.hCin_ge1 hA ctx.D.inp.ht_pos ctx.ht_ok
  have hw0 : 0 ≤ (1 + (torusL1Dist L i.1 j.1 : ℝ)) ^ betaPar := Real.rpow_nonneg (by positivity) _
  have hmart := ((not_mem_concreteBranchFail_unpack ctx a hω).2.2.2.2.2.1 i j n hn).le
  rw [b7_mart_eq_sum] at hmart
  have heq : (((1 + (torusL1Dist L i.1 j.1 : ℝ)) ^ betaPar : ℝ) : ℂ) *
      ∑ m ∈ Finset.range n, activeGInc ctx a ω m i j =
      ∑ m ∈ Finset.range n, b7MartInc ctx a ω i j m + ∑ m ∈ Finset.range n, b7Y ctx a ω i j m := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun m _ => by unfold b7Y; ring
  have hY : ‖∑ m ∈ Finset.range n, b7Y ctx a ω i j m‖ ≤ 2 * ctx.D.inp.A_bound * ctx.D.inp.t ^ tgtS := by
    calc ‖∑ m ∈ Finset.range n, b7Y ctx a ω i j m‖
        ≤ ∑ m ∈ Finset.range n, 8 * ctx.D.inp.A_bound * (envS ctx a ω i m + envS ctx a ω j m) :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun m hm =>
            pairY_le_envS ctx (Finset.mem_range.mp hm) hi hj hfi hfj)
      _ = 8 * ctx.D.inp.A_bound * (∑ m ∈ Finset.range n, envS ctx a ω i m +
            ∑ m ∈ Finset.range n, envS ctx a ω j m) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib]
      _ ≤ 8 * ctx.D.inp.A_bound * ((1 / 8) * ctx.D.inp.t ^ tgtS + (1 / 8) * ctx.D.inp.t ^ tgtS) :=
          mul_le_mul_of_nonneg_left (add_le_add (envS_sum_le ctx hω hn hns hi)
            (envS_sum_le ctx hω hn hns hj)) (by positivity)
      _ = _ := by ring
  have hab := absorb_S ctx hA_le
  have hnorm : (1 + (torusL1Dist L i.1 j.1 : ℝ)) ^ betaPar * ‖∑ m ∈ Finset.range n, activeGInc ctx a ω m i j‖ =
      ‖(((1 + (torusL1Dist L i.1 j.1 : ℝ)) ^ betaPar : ℝ) : ℂ) * ∑ m ∈ Finset.range n, activeGInc ctx a ω m i j‖ := by
    rw [norm_mul, Complex.norm_of_nonneg hw0]
  rw [hnorm, heq]
  refine (norm_add_le _ _).trans ?_
  linarith only [hmart, hY, hab, Real.rpow_nonneg ctx.D.inp.ht_pos.le (sPar / 2)]

/-- `ℓ²` size of the telescoped increments of a far row. -/
theorem row2_sum_le {i : {w // w ∈ ctx.D.inp.Q}} (hi : i.1 ∈ heatNearSet ctx.D.inp)
    (hfi : FarRev ctx a ω n i.1) :
    lpNorm2 (∑ m ∈ Finset.range n, activeRowInc ctx a ω m i) ≤ (1 / 20) * ctx.D.inp.t ^ (sPar / 2) := by
  obtain ⟨_, _, _, _, _, _, hCw_le, _⟩ :=
    he5_S_bounds ctx.D.hcD_pos ctx.D.hCin_ge1 ctx.D.inp.hA_ge1 ctx.D.inp.ht_pos ctx.ht_ok
  have hCw := (heConsts_pos ctx.D.hcD_pos ctx.D.hCin_ge1 ctx.D.inp.hA_ge1).2.2.2.2.2.1.le
  have h1 := ((not_mem_concreteBranchFail_unpack ctx a hω).2.2.2.1 i n hn).le
  rw [b7b_centered_row2_eq] at h1
  have h2 : lpNorm2 (∑ m ∈ Finset.range n, b8bZ ctx a ω i m) ≤
      heCw ctx.D.c_D ctx.D.inp.A_bound * ((1 / 8) * ctx.D.inp.t ^ tgtS) := by
    refine (he5_lpNorm2_sum_le _ _).trans ((Finset.sum_le_sum fun m hm =>
      Z_lpNorm2_le ctx hi hfi (Finset.mem_range.mp hm)).trans ?_)
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (envS_sum_le ctx hω hn hns hi) hCw
  have hab := absorb_S ctx hCw_le
  rw [rowInc_split]
  refine (he5_lpNorm2_add_le _ _).trans ?_
  linarith only [h1, h2, hab, Real.rpow_nonneg ctx.D.inp.ht_pos.le (sPar / 2)]

/-- `ℓ⁴` size of the telescoped increments of a far row. -/
theorem row4_sum_le {i : {w // w ∈ ctx.D.inp.Q}} (hi : i.1 ∈ heatNearSet ctx.D.inp)
    (hfi : FarRev ctx a ω n i.1) :
    lpNorm4 (∑ m ∈ Finset.range n, activeRowInc ctx a ω m i) ≤
      ctx.H_val ^ ((1 : ℝ) / 4) * ((1 / 20) * ctx.D.inp.t ^ (sPar / 2)) := by
  have ht0 := ctx.D.inp.ht_pos; have hA := ctx.D.inp.hA_ge1
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hA_le⟩ :=
    he5_S_bounds ctx.D.hcD_pos ctx.D.hCin_ge1 hA ht0 ctx.ht_ok
  have hH : 0 < ctx.H_val ^ ((1 : ℝ) / 4) := by unfold HeatExecCtx.H_val; positivity
  have h1 := (b7b_mart_lpNorm4_lt ctx a hω i hn).le
  have hstep : ∀ m ∈ Finset.range n, lpNorm4 (b8bZ ctx a ω i m) ≤
      2 * ctx.D.inp.A_bound * ctx.H_val ^ ((1 : ℝ) / 4) * envS ctx a ω i m := fun m hm => by
    by_cases hact : (richRun ctx a m ω).status = .active
    · obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp ((richRun_basic ctx a m ω).2.1 hact).2
      have hκ := kappa_live_le_envS ctx (Finset.mem_range.mp hm) hact hc hi hfi
      have hh := (he5_step_pointwise ctx a ω hact hc).2.2.2.2.2.2.2.1
      rw [b8b_Z_eq ctx a hact hc hi]
      refine (b7b_lpNorm4_masked_smul (Finset.univ.erase (extInQ ctx.D c))
        (b8bKappa ctx (richRun ctx a m ω) i c (ω c) * (richRun ctx a m ω).liveRow ctx i (extInQ ctx.D c))
        (fun j => (richRun ctx a m ω).hCur ctx (extInQ ctx.D c) j)).trans ?_
      rw [norm_mul, mul_comm (2 * ctx.D.inp.A_bound * ctx.H_val ^ ((1 : ℝ) / 4))]
      exact mul_le_mul hκ hh (lpNorm4_nonneg _) (envS_nonneg ctx a ω i m)
    · rw [b8b_Z_zero ctx a hact i, show lpNorm4 (0 : {w // w ∈ ctx.D.inp.Q} → ℂ) = 0 by simp [lpNorm4]]
      exact mul_nonneg (by positivity) (envS_nonneg ctx a ω i m)
  have h2 : lpNorm4 (∑ m ∈ Finset.range n, b8bZ ctx a ω i m) ≤
      2 * ctx.D.inp.A_bound * ctx.H_val ^ ((1 : ℝ) / 4) * ((1 / 8) * ctx.D.inp.t ^ tgtS) := by
    refine (he5_lpNorm4_sum_le _ _).trans ((Finset.sum_le_sum hstep).trans ?_)
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (envS_sum_le ctx hω hn hns hi) (by positivity)
  have hab := mul_le_mul_of_nonneg_left (absorb_S ctx hA_le) hH.le
  have h3 := mul_nonneg hH.le (Real.rpow_nonneg ht0.le (sPar / 2))
  rw [rowInc_split]
  refine (he5_lpNorm4_add_le _ _).trans ?_
  linarith only [h1, h2, hab, h3]

end Sums

end

end Anderson3D.GapBIn
