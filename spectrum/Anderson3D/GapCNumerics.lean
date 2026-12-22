import Anderson3D.GapCMetric

/-!
# Part C numerics: the accumulated guard radius (BFS numeric `N1`)

For a guard radius `g i = C_g t_i^{-β}` (`β > 0`), the accumulated guard movement is a geometric
sum: `∑_{0 < i ≤ j} g i ≤ C_g / (1 - q^β) · t_j^{-β} = C_g / (1 - q^β) · e^{β z_j}`
("guard movement sums to `O(e^{u z_j})` by the geometric progression"), with a constant depending
only on `q` and `β` (uniform in the horizon).
-/

namespace Anderson3D.GapC

open scoped BigOperators
open Anderson3D Anderson3D.StageState Anderson3D.Multiscale AndersonTools

noncomputable section

lemma exp_mul_zClock (P : ScaleParams) (H : HorizonConfig P) (β : ℝ) (j : ℕ) :
    Real.exp (β * H.zClock j) = (H.clock j) ^ (-β) := by
  have ht := H.clock_pos j
  rw [Real.rpow_def_of_pos ht]
  congr 1
  unfold HorizonConfig.zClock Replay.logClock
  rw [one_div, Real.log_inv]
  ring

lemma clock_succ_rpow_neg (P : ScaleParams) (H : HorizonConfig P) {β : ℝ} (j : ℕ) :
    (H.clock j) ^ (-β) = P.q ^ β * (H.clock (j + 1)) ^ (-β) := by
  have hq := P.hq0
  have ht := H.clock_pos j
  rw [H.clock_succ j, Real.mul_rpow hq.le ht.le, ← mul_assoc, Real.rpow_neg hq.le,
    mul_inv_cancel₀ (Real.rpow_pos_of_pos hq β).ne', one_mul]

/-- Geometric accumulation of `t_i^{-β}`. -/
theorem sum_clock_rpow_neg_le (P : ScaleParams) (H : HorizonConfig P) {β : ℝ} (hβ : 0 < β) :
    ∀ j : ℕ, ∑ i ∈ Finset.Ioc 0 j, (H.clock i) ^ (-β) ≤
      (H.clock j) ^ (-β) / (1 - P.q ^ β) := by
  have hr0 : 0 < P.q ^ β := Real.rpow_pos_of_pos P.hq0 β
  have hr1 : P.q ^ β < 1 := Real.rpow_lt_one P.hq0.le P.hq_lt1 hβ
  have hden : 0 < 1 - P.q ^ β := by linarith
  intro j
  induction j with
  | zero =>
    simp only [Finset.Ioc_self, Finset.sum_empty]
    exact div_nonneg (Real.rpow_nonneg (H.clock_pos 0).le _) hden.le
  | succ j ih =>
    rw [Finset.sum_Ioc_succ_top (Nat.zero_le j)]
    have hc := clock_succ_rpow_neg P H (β := β) j
    have hcpos : 0 ≤ (H.clock (j + 1)) ^ (-β) := Real.rpow_nonneg (H.clock_pos _).le _
    rw [hc] at ih
    have key : P.q ^ β * (H.clock (j + 1)) ^ (-β) / (1 - P.q ^ β) + (H.clock (j + 1)) ^ (-β) =
        (H.clock (j + 1)) ^ (-β) / (1 - P.q ^ β) := by
      field_simp
      ring
    linarith

/-- **BFS numeric `N1`** for the guard radius `g i = C_g t_i^{-u}`. -/
theorem guard_sum_le (P : ScaleParams) (H : HorizonConfig P) {C_g : ℝ} (hCg : 0 ≤ C_g) (j : ℕ) :
    ∑ i ∈ Finset.Ioc 0 j, C_g * (H.clock i) ^ (-Freedman.uPar) ≤
      (C_g / (1 - P.q ^ Freedman.uPar)) * Real.exp (Freedman.uPar * H.zClock j) := by
  have hu : 0 < Freedman.uPar := Freedman.uPar_pos
  rw [← Finset.mul_sum, exp_mul_zClock P H, div_mul_eq_mul_div, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (sum_clock_rpow_neg_le P H hu j) hCg

/-- The guard constant `C_g / (1 - q^u)` is at least `1` when `C_g ≥ 1`. -/
lemma guard_const_ge_one (P : ScaleParams) {C_g : ℝ} (hCg : 1 ≤ C_g) :
    1 ≤ C_g / (1 - P.q ^ Freedman.uPar) := by
  have hr0 : 0 < P.q ^ Freedman.uPar := Real.rpow_pos_of_pos P.hq0 _
  have hr1 : P.q ^ Freedman.uPar < 1 := Real.rpow_lt_one P.hq0.le P.hq_lt1 Freedman.uPar_pos
  rw [le_div_iff₀ (by linarith)]
  linarith

end

end Anderson3D.GapC
