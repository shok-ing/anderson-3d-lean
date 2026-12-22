import Anderson3D.MsdLocNear
import Anderson3D.MsdGroup
import Anderson3D.GapALegalRowConst
import Anderson3D.GapAReset2Tilt

/-!
# The constants of the locality as functions of the clock

Moment proof, step 10. `C` is the constant of the decay of the Green function at a prestate (`PreCaps.decay`).

* `decay_sq`: the decay of `t |g|²`.
* `locC`: the constants: rate `t / C`, near distance `t^-3`, weight `ν = η t^3 / 8`.
* **`loc_num`**: below a clock threshold, for every contraction rate `η` in `[t^(1/2), 1]` and every volume, the conditions `LocNum` hold,
  and the error for the margin `t^-5 / 4` and a change of at most `exp (-t^-2)` is at most `exp (-1 / t)`.
-/

namespace Anderson3D.Msd

open Finset Filter
open Anderson3D Anderson3D.StageState Anderson3D.GapALegal Anderson3D.GapAReset2
open scoped BigOperators Topology

noncomputable section

/-- Exponential growth in `1 / t` is beaten by `exp (-c t^-y)`, `y > 1`. -/
theorem expG_tail {f : Clk → ℝ} (hf : ExpG f) {c y : ℝ} (hc : 0 < c) (hy : 1 < y) {B : ℝ} (hB : 0 ≤ B) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ h : t ∈ Clk, f ⟨t, h⟩ * Real.exp (-(c * t ^ (-y))) ≤ Real.exp (-(B / t)) := by
  obtain ⟨C, a, hC, ha, hb⟩ := hf
  have hpos : 0 < c / (C + a + B + 1) := by positivity
  filter_upwards [clk_pow_small (sub_pos.2 hy) hpos] with t ht h
  have ht0 : 0 < t := h.1
  have h1 : (C + a + B + 1) / t ≤ c * t ^ (-y) := by
    have e : t ^ (y - 1) * t ^ (-y) = t⁻¹ := by
      rw [← Real.rpow_add ht0, ← Real.rpow_neg_one]; congr 1; ring
    have h2 := mul_le_mul_of_nonneg_right ht (Real.rpow_nonneg ht0.le (-y))
    rw [e, div_mul_eq_mul_div, le_div_iff₀ (by positivity)] at h2
    rw [div_eq_mul_inv]; linarith
  have h3 : C ≤ C / t := le_div_self hC ht0 h.2
  have h4 : 0 ≤ 1 / t := by positivity
  have h5 : (C + a + B + 1) / t = C / t + a / t + B / t + 1 / t := by ring
  calc f ⟨t, h⟩ * Real.exp (-(c * t ^ (-y))) ≤ C * Real.exp (a / t) * Real.exp (-(c * t ^ (-y))) :=
        mul_le_mul_of_nonneg_right (hb ⟨t, h⟩).2 (Real.exp_pos _).le
    _ ≤ Real.exp C * Real.exp (a / t) * Real.exp (-(c * t ^ (-y))) := by
        have : C ≤ Real.exp C := by linarith [Real.add_one_le_exp C]
        gcongr
    _ = Real.exp (C + a / t + -(c * t ^ (-y))) := by rw [Real.exp_add, Real.exp_add]
    _ ≤ Real.exp (-(B / t)) := Real.exp_le_exp.2 (by linarith)

/-- The decay of the squared modulus. -/
lemma decay_sq {C t g d : ℝ} (hC : 0 < C) (ht : 0 < t) (hg0 : 0 ≤ g)
    (h : g ≤ (C / t) * Real.exp (-(t / C) * max 0 (d / 2 - C * t ^ (-1.03 : ℝ)))) :
    t * g ^ 2 ≤ C ^ 2 / t * Real.exp (2 * t ^ (-0.03 : ℝ)) * Real.exp (-(t / C * d)) := by
  have h1 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hg0 h 2) ht.le
  refine h1.trans ?_
  have e1 : t * t ^ (-1.03 : ℝ) = t ^ (-0.03 : ℝ) := by
    nth_rewrite 1 [← Real.rpow_one t]
    rw [← Real.rpow_add ht]; norm_num
  have h2 : Real.exp (-(t / C) * max 0 (d / 2 - C * t ^ (-1.03 : ℝ))) ^ 2 ≤
      Real.exp (2 * t ^ (-0.03 : ℝ)) * Real.exp (-(t / C * d)) := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have h3 := mul_le_mul_of_nonneg_left (le_max_right 0 (d / 2 - C * t ^ (-1.03 : ℝ))) (div_pos ht hC).le
    have h4 : t / C * (d / 2 - C * t ^ (-1.03 : ℝ)) = t / C * d / 2 - t ^ (-0.03 : ℝ) := by
      rw [← e1]; field_simp
    rw [h4] at h3
    push_cast; linarith
  rw [mul_pow]
  calc t * ((C / t) ^ 2 * Real.exp (-(t / C) * max 0 (d / 2 - C * t ^ (-1.03 : ℝ))) ^ 2)
      = C ^ 2 / t * Real.exp (-(t / C) * max 0 (d / 2 - C * t ^ (-1.03 : ℝ))) ^ 2 := by field_simp
    _ ≤ C ^ 2 / t * (Real.exp (2 * t ^ (-0.03 : ℝ)) * Real.exp (-(t / C * d))) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = _ := by ring

/-- The constants of the locality at the clock `t`. -/
def locC (C βm lo up η t : ℝ) : LocC where
  α := t / C
  D₀ := C ^ 2 / t * Real.exp (2 * t ^ (-0.03 : ℝ))
  Sg := 8788 / (t / (4 * C)) ^ 4
  r₀ := t ^ (-3 : ℝ)
  β := βm
  lo := lo
  up := up
  η := η
  ν := η * t ^ 3 / 8

/-- The product `D₀ Sg` has exponential growth in `1 / t`. -/
lemma expG_DS {C : ℝ} (hC : 0 < C) :
    ExpG fun t => C ^ 2 / (t : ℝ) * Real.exp (2 * (t : ℝ) ^ (-0.03 : ℝ)) * (8788 / ((t : ℝ) / (4 * C)) ^ 4) := by
  refine (((ExpG.const (c := C ^ 2 * 8788 * (4 * C) ^ 4) (by positivity)).mul (ExpG.rpow_neg (y := 5) (by norm_num))).mul
    (ExpG.exp (a := 2) (by norm_num))).mono fun t => ?_
  have ht : (0 : ℝ) < t := t.2.1
  refine ⟨by positivity, ?_⟩
  have e : (t : ℝ) ^ (-5 : ℝ) = ((t : ℝ) ^ 5)⁻¹ := by rw [Real.rpow_neg ht.le]; norm_num
  have h1 : (t : ℝ) ^ (-0.03 : ℝ) ≤ 1 / t := by
    rw [one_div, ← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_ge ht t.2.2 (by norm_num)
  have h2 : Real.exp (2 * (t : ℝ) ^ (-0.03 : ℝ)) ≤ Real.exp (2 / t) := Real.exp_le_exp.2 (by
    calc 2 * (t : ℝ) ^ (-0.03 : ℝ) ≤ 2 * (1 / t) := by linarith
      _ = 2 / t := by ring)
  rw [e]
  calc C ^ 2 / (t : ℝ) * Real.exp (2 * (t : ℝ) ^ (-0.03 : ℝ)) * (8788 / ((t : ℝ) / (4 * C)) ^ 4)
      = C ^ 2 * 8788 * (4 * C) ^ 4 * ((t : ℝ) ^ 5)⁻¹ * Real.exp (2 * (t : ℝ) ^ (-0.03 : ℝ)) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left h2 (by positivity)

/-- **The conditions of the locality below a clock threshold.** -/
theorem loc_num {C βm lo up : ℝ} (hC : 1 ≤ C) (hβ : 0 ≤ βm) (hlo : 0 < lo) (hup : 0 ≤ up) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ η : ℝ, t ^ (1 / 2 : ℝ) ≤ η → η ≤ 1 → ∀ (L : ℕ) [NeZero L],
      LocNum (locC C βm lo up η t) (dT L) ∧
        ∀ δ : ℝ, 0 ≤ δ → δ ≤ Real.exp (-t ^ (-2 : ℝ)) →
          (locC C βm lo up η t).err (t ^ (-5 : ℝ) / 4) δ ≤ Real.exp (-(1 / t)) := by
  have hC0 : 0 < C := by linarith
  have hDS := expG_DS hC0
  have hΛ : ExpG fun t => 2 * (up / lo) * (t : ℝ) ^ (-(1 / 2) : ℝ) :=
    (ExpG.const (by positivity)).mul (ExpG.rpow_neg (by norm_num))
  have hone : ExpG fun _ => (1 : ℝ) := ExpG.const zero_le_one
  have htot := (hΛ.mul (((ExpG.const (c := 2) (by norm_num)).mul hDS).add hone)).mul
    (hone.add ((ExpG.const hβ).mul (hΛ.mul hDS)))
  have hfar := hDS.mul (ExpG.const (c := βm * up * (4 / lo)) (by positivity))
  filter_upwards [expG_tail hfar (c := 1 / (4 * C)) (y := 2) (by positivity) (by norm_num) zero_le_one,
    expG_tail htot (c := 1 / 32) (y := 3 / 2) (by norm_num) (by norm_num) zero_le_two,
    expG_tail htot (c := 1) (y := 2) one_pos (by norm_num) zero_le_two,
    Ioc_mem_nhdsGT (zero_lt_one' ℝ), clk_pow_small (y := 2) (ε := 1 / C) (by norm_num) (by positivity)] with t h1 h2 h3 hclk hsq η hη hη1 L _
  have ht : 0 < t := hclk.1
  have ht1 : t ≤ 1 := hclk.2
  have hη0 : 0 < η := (Real.rpow_pos_of_pos ht _).trans_le hη
  replace h1 := h1 hclk
  replace h2 := h2 hclk
  replace h3 := h3 hclk
  set DS := C ^ 2 / t * Real.exp (2 * t ^ (-0.03 : ℝ)) * (8788 / (t / (4 * C)) ^ 4) with hDSd
  have hDS0 : 0 ≤ DS := by positivity
  have r3 : t ^ (-3 : ℝ) = (t ^ 3)⁻¹ := by rw [Real.rpow_neg ht.le]; norm_num
  have r5 : t ^ (-5 : ℝ) = (t ^ 5)⁻¹ := by rw [Real.rpow_neg ht.le]; norm_num
  have r2 : t ^ (-2 : ℝ) = (t ^ 2)⁻¹ := by rw [Real.rpow_neg ht.le]; norm_num
  have hN : LocNum (locC C βm lo up η t) (dT L) := by
    refine ⟨(div_pos ht hC0).le, ?_, hlo, hup, hβ, hη0, ?_, ?_, ?_, ?_, dT_met.nn, dT_met.self, dT_met.tri, fun i => ?_⟩
    · change 0 ≤ C ^ 2 / t * Real.exp (2 * t ^ (-0.03 : ℝ)); positivity
    · change 0 ≤ η * t ^ 3 / 8; positivity
    · change η * t ^ 3 / 8 ≤ t / C / 2
      have h4 : t ^ 2 ≤ 1 / C := by rw [← Real.rpow_natCast]; exact_mod_cast hsq
      have h5 : t * t ^ 2 ≤ t * (1 / C) := mul_le_mul_of_nonneg_left h4 ht.le
      have h6 : η * t ^ 3 ≤ 1 * t ^ 3 := mul_le_mul_of_nonneg_right hη1 (by positivity)
      have h7 : t * (1 / C) = t / C := by ring
      have h8 : 0 < t / C := div_pos ht hC0
      have h9 : t * t ^ 2 = t ^ 3 := by ring
      linarith
    · change Real.exp (η * t ^ 3 / 8 * t ^ (-3 : ℝ)) ≤ 1 + η / 4
      have e : η * t ^ 3 / 8 * t ^ (-3 : ℝ) = η / 8 := by rw [r3]; field_simp
      rw [e]
      have h4 := Real.abs_exp_sub_one_sub_id_le (x := η / 8) (by rw [abs_of_nonneg (by positivity)]; linarith)
      have h5 := (abs_le.1 h4).2
      nlinarith
    · change C ^ 2 / t * Real.exp (2 * t ^ (-0.03 : ℝ)) * (8788 / (t / (4 * C)) ^ 4) *
        Real.exp (-(t / C / 4 * t ^ (-3 : ℝ))) * βm * up ≤ η / 4 * lo
      have e : t / C / 4 * t ^ (-3 : ℝ) = 1 / (4 * C) * t ^ (-2 : ℝ) := by rw [r3, r2]; field_simp
      rw [e, ← hDSd]
      have h4 : Real.exp (-(1 / t)) ≤ η := by
        have h5 : Real.exp (-(1 / t)) ≤ t := by
          rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) ht, ← one_div]
          linarith [Real.add_one_le_exp (1 / t)]
        have h6 : t ≤ t ^ (1 / 2 : ℝ) := by
          nth_rewrite 1 [← Real.rpow_one t]
          exact Real.rpow_le_rpow_of_exponent_ge ht ht1 (by norm_num)
        linarith
      have h5 := mul_le_mul_of_nonneg_right (h1.trans h4) (by positivity : 0 ≤ lo / 4)
      calc _ = DS * (βm * up * (4 / lo)) * Real.exp (-(1 / (4 * C) * t ^ (-2 : ℝ))) * (lo / 4) := by field_simp
        _ ≤ _ := h5
        _ = _ := by ring
    · change ∑ j, Real.exp (-(t / C / 4 * (ResetGeom.torusL1Dist L i j : ℝ))) ≤ 8788 / (t / (4 * C)) ^ 4
      have e : t / C / 4 = t / (4 * C) := by field_simp
      rw [e]
      have hc : 0 < t / (4 * C) := by positivity
      have hc1 : t / (4 * C) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
      exact (ResetGeom.sum_exp_neg_torusL1Dist_le i hc).trans (exp_sum_const_le hc hc1)
  refine ⟨hN, fun δ hδ hδ1 => ?_⟩
  change (Real.exp (-(η * t ^ 3 / 8 * (t ^ (-5 : ℝ) / 4))) * ((η / 2)⁻¹ * (up / lo) * (2 * DS)) + (η / 2)⁻¹ * (up / lo) * δ) *
    (1 + βm * ((η / 2)⁻¹ * (up / lo) * DS)) ≤ Real.exp (-(1 / t))
  set Λ := 2 * (up / lo) * t ^ (-(1 / 2) : ℝ) with hΛd
  have hL : (η / 2)⁻¹ * (up / lo) ≤ Λ := by
    have h4 : (η / 2)⁻¹ ≤ 2 * t ^ (-(1 / 2) : ℝ) := by
      rw [Real.rpow_neg ht.le, inv_div, div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left (inv_anti₀ (Real.rpow_pos_of_pos ht _) hη) zero_le_two
    calc _ ≤ 2 * t ^ (-(1 / 2) : ℝ) * (up / lo) := mul_le_mul_of_nonneg_right h4 (by positivity)
      _ = Λ := by rw [hΛd]; ring
  have hL0 : 0 ≤ (η / 2)⁻¹ * (up / lo) := by positivity
  have hΛ0 : 0 ≤ Λ := hL0.trans hL
  have he : Real.exp (-(η * t ^ 3 / 8 * (t ^ (-5 : ℝ) / 4))) ≤ Real.exp (-(1 / 32 * t ^ (-(3 / 2) : ℝ))) := by
    refine Real.exp_le_exp.2 (neg_le_neg ?_)
    have e1 : t ^ (-(3 / 2) : ℝ) = t ^ (1 / 2 : ℝ) * t ^ (-2 : ℝ) := by rw [← Real.rpow_add ht]; norm_num
    have e2 : η * t ^ 3 / 8 * (t ^ (-5 : ℝ) / 4) = 1 / 32 * (η * t ^ (-2 : ℝ)) := by rw [r5, r2]; field_simp; norm_num
    rw [e1, e2]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hη (Real.rpow_nonneg ht.le _)) (by norm_num)
  have hhalf : Real.exp (-(2 / t)) + Real.exp (-(2 / t)) ≤ Real.exp (-(1 / t)) := by
    have e : Real.exp (-(2 / t)) = Real.exp (-(1 / t)) * Real.exp (-(1 / t)) := by rw [← Real.exp_add]; congr 1; ring
    have h4 : Real.exp (-(1 / t)) ≤ 1 / 2 := by
      rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
      have : 1 ≤ 1 / t := by rw [le_div_iff₀ ht]; linarith
      linarith [Real.add_one_le_exp (1 / t)]
    rw [e]
    nlinarith [Real.exp_pos (-(1 / t))]
  have g1 : Real.exp (-(η * t ^ 3 / 8 * (t ^ (-5 : ℝ) / 4))) * ((η / 2)⁻¹ * (up / lo) * (2 * DS)) + (η / 2)⁻¹ * (up / lo) * δ ≤
      Λ * (2 * DS + 1) * Real.exp (-(1 / 32 * t ^ (-(3 / 2) : ℝ))) + Λ * (2 * DS + 1) * Real.exp (-(1 * t ^ (-2 : ℝ))) := by
    refine add_le_add ?_ ?_
    · rw [mul_comm (Real.exp _)]
      refine mul_le_mul (mul_le_mul hL (by linarith) (by positivity) hΛ0) he (Real.exp_pos _).le (by positivity)
    · rw [one_mul]
      refine mul_le_mul (hL.trans (le_mul_of_one_le_right hΛ0 (by linarith))) hδ1 hδ (by positivity)
  have g2 : 1 + βm * ((η / 2)⁻¹ * (up / lo) * DS) ≤ 1 + βm * (Λ * DS) :=
    add_le_add le_rfl (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hL hDS0) hβ)
  refine (mul_le_mul g1 g2 (by positivity) (by positivity)).trans (le_trans (le_of_eq ?_) ((add_le_add h2 h3).trans hhalf))
  ring

end

end Anderson3D.Msd
