import Anderson3D.DensRun

/-!
# Site densities: the sum of the stage bounds

`stepBd_sum_le` : the changes of `κ⁻¹` over all stages from `n` on sum to at most `sumK · ρ^n` with
`ρ = q^(exp3/2) < 1`. The constants depend on `k` only: not on the disorder, the horizon or the volume.
-/

namespace Anderson3D.Dens

open scoped BigOperators
open Anderson3D Anderson3D.StageState Anderson3D.Multiscale Anderson3D.FullAssemblyRepaired3
open AndersonTools

noncomputable section

variable {a b : ℝ} {ha : -6 < a} {hab : a ≤ b} {hb : b < 6} {k : Consts3 ha hab hb}

/-- Ratio of the geometric bound. -/
def sumRho (k : Consts3 ha hab hb) : ℝ := k.q ^ (exp3 / 2)

/-- Constant of one stage. -/
def stepK (k : Consts3 ha hab hb) : ℝ := 8 * k.Cθ * ((2 : ℝ) ^ (exp3 / 2) / (exp3 / 2)) + 16

lemma exp3_le_one : exp3 ≤ 1 := by
  have h := exp3_le_half
  linarith

lemma sumRho_pos (k : Consts3 ha hab hb) : 0 < sumRho k :=
  Real.rpow_pos_of_pos (by linarith [k.hq_lo]) _

lemma sumRho_lt_one (k : Consts3 ha hab hb) : sumRho k < 1 :=
  Real.rpow_lt_one (by linarith [k.hq_lo]) k.hq_lt1 (half_pos exp3_pos)

lemma stepK_nonneg (k : Consts3 ha hab hb) : 0 ≤ stepK k := by
  have := k.hCθ; have := exp3_pos
  unfold stepK; positivity

lemma clock_rpow_le (z : Hz k) (s : ℕ) : z.H.clock s ^ (exp3 / 2) ≤ sumRho k ^ s := by
  have hq : 0 < k.q := by linarith [k.hq_lo]
  have h0 : z.H.clock s ≤ k.q ^ s := by
    have h := z.H.clock_le_one 0
    have e : z.H.clock s = z.H.clock 0 * k.q ^ s := by
      unfold HorizonConfig.clock Replay.clockM
      rw [pow_zero, mul_one]
      rfl
    rw [e]
    exact mul_le_of_le_one_left (pow_pos hq s).le h
  calc z.H.clock s ^ (exp3 / 2) ≤ (k.q ^ s) ^ (exp3 / 2) :=
        Real.rpow_le_rpow (z.H.clock_pos s).le h0 (half_pos exp3_pos).le
    _ = sumRho k ^ s := by
        unfold sumRho
        rw [← Real.rpow_natCast, ← Real.rpow_mul hq.le, ← Real.rpow_natCast, ← Real.rpow_mul hq.le, mul_comm]

lemma clock_pow_le (z : Hz k) (s : ℕ) : z.H.clock s ^ (5000 : ℕ) ≤ sumRho k ^ s := by
  have h1 := z.H.clock_le_one s
  have h2 := z.H.clock_pos s
  refine le_trans ?_ (clock_rpow_le z s)
  rw [← Real.rpow_natCast]
  refine Real.rpow_le_rpow_of_exponent_ge h2 h1 ?_
  have := exp3_le_one
  norm_num; linarith

lemma stepBd_le (z : Hz k) (s : ℕ) : stepBd z s ≤ stepK k * sumRho k ^ s := by
  have hρ := sumRho_pos k
  have hρ1 := (sumRho_lt_one k).le
  have hC := k.hCθ
  have hα := half_pos exp3_pos
  have ht := z.H.clock_pos (s + 1)
  have hpow : sumRho k ^ (s + 1) ≤ sumRho k ^ s := pow_le_pow_of_le_one hρ.le hρ1 (Nat.le_succ s)
  have hb : budget3 z.H exp3 k.Cθ s ≤ k.Cθ * ((2 : ℝ) ^ (exp3 / 2) / (exp3 / 2)) * sumRho k ^ s := by
    unfold budget3
    have h1 : Real.log (2 / z.H.clock (s + 1)) ≤ (2 / z.H.clock (s + 1)) ^ (exp3 / 2) / (exp3 / 2) :=
      Real.log_le_rpow_div (by positivity) hα
    have h2 : z.H.clock (s + 1) ^ exp3 * Real.log (2 / z.H.clock (s + 1)) ≤
        ((2 : ℝ) ^ (exp3 / 2) / (exp3 / 2)) * z.H.clock (s + 1) ^ (exp3 / 2) := by
      refine (mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg ht.le _)).trans (le_of_eq ?_)
      rw [Real.div_rpow (by norm_num) ht.le]
      have e : z.H.clock (s + 1) ^ exp3 = z.H.clock (s + 1) ^ (exp3 / 2) * z.H.clock (s + 1) ^ (exp3 / 2) := by
        rw [← Real.rpow_add ht]; congr 1; ring
      have h0 := (Real.rpow_pos_of_pos ht (exp3 / 2)).ne'
      rw [e]; field_simp
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left (h2.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))) hC.le
    exact (clock_rpow_le z (s + 1)).trans hpow
  have h3 := clock_pow_le z s
  have h4 := (clock_pow_le z (s + 1)).trans hpow
  unfold stepBd precBd stepK
  nlinarith

/-- **The sum over all later stages** is geometrically small in the first stage. -/
theorem stepBd_sum_le (z : Hz k) (n m : ℕ) :
    ∑ s ∈ Finset.Ico n m, stepBd z s ≤ stepK k / (1 - sumRho k) * sumRho k ^ n := by
  have hρ := sumRho_pos k
  have hρ1 := sumRho_lt_one k
  calc ∑ s ∈ Finset.Ico n m, stepBd z s ≤ ∑ s ∈ Finset.Ico n m, stepK k * sumRho k ^ s :=
        Finset.sum_le_sum fun s _ => stepBd_le z s
    _ = stepK k * ∑ s ∈ Finset.Ico n m, sumRho k ^ s := (Finset.mul_sum _ _ _).symm
    _ ≤ stepK k * (sumRho k ^ n / (1 - sumRho k)) :=
        mul_le_mul_of_nonneg_left (geom_sum_Ico_le_of_lt_one hρ.le hρ1) (stepK_nonneg k)
    _ = _ := by ring

end

end Anderson3D.Dens
