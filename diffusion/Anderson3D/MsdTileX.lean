import Anderson3D.MsdTileVol

/-!
# One number above all constants of a slot

Moment proof, steps 9 and 15.

* `Xq A β q = A * (4 q / β) ^ (4 q)`. **`big_X`**: with `A = AP P C_pre B_cap` it is above every constant of a slot, for the weight of
  the power `q` and the contraction `η = β / 4`. `AP_congr`: `AP` depends on the fields of `P` only.
* **`X_small`**: every fixed power of `Xq A β q` is at most `exp (c S)`, uniformly for `q ≤ K₀ S ^ (1 - δ)` and `β ≥ (κ (q S) ^ b)⁻¹`.
-/

namespace Anderson3D.Msd

open Finset
open Anderson3D.AugSweep Anderson3D.GapAUniform
open Anderson3D.StageState Anderson3D.OrdinaryTile
open AndersonTools
open scoped BigOperators Nat

noncomputable section

/-- The lower bound of the vector of the contraction. -/
def loP (P : ScaleParams) : ℝ := min 1 (P.c_r / P.C_A ^ 2)
/-- The upper bound of the vector of the contraction. -/
def upP (P : ScaleParams) : ℝ := max 1 (P.C_r / P.c_A ^ 2)
/-- The bound of the diagonal. -/
def bmP (P : ScaleParams) : ℝ := (2 * P.C_A) ^ 2

lemma loP_pos (P : ScaleParams) : 0 < loP P := by
  have := P.hcr_pos
  have := P.hcA_pos.trans_le P.hcA_le
  exact lt_min one_pos (by positivity)

lemma ratio_ge (P : ScaleParams) : 1 ≤ upP P / loP P := by
  rw [one_le_div (loP_pos P)]
  exact (min_le_left _ _).trans (le_max_left _ _)

/-- The factor of `lamC` without the power. -/
def aP (P : ScaleParams) (C_pre : ℝ) : ℝ := (upP P / loP P * (1 + 2 * kerK P C_pre * bmP P)) ^ 2 * (1 + bmP P)

/-- The sum of all constants. -/
def AP (P : ScaleParams) (C_pre : ℝ) (B_cap : ℕ) : ℝ :=
  2 + kerK P C_pre + P.C_A + dispC P C_pre + dispK P C_pre + (5 * ((B_cap + 1) : ℝ)) ^ 3 + slotGammaMeanConst C_pre P.C_r P.c_A +
    slotGammaSecConst C_pre P.C_r P.c_A + (C_pre + 1) + |pvK P| + |gainK P C_pre B_cap| + 6751 +
    4 * aP P C_pre * (upP P / loP P) + bmP P * (upP P / loP P)

lemma AP_congr {P P₀ : ScaleParams} (h : fld P = fld P₀) (C_pre : ℝ) (B_cap : ℕ) : AP P C_pre B_cap = AP P₀ C_pre B_cap := by
  have h1 : P.C_r = P₀.C_r := congrArg Fld.C_r h
  have h2 : P.c_r = P₀.c_r := congrArg Fld.c_r h
  have h3 : P.C_A = P₀.C_A := congrArg Fld.C_A h
  have h4 : P.c_A = P₀.c_A := congrArg Fld.c_A h
  unfold AP aP upP loP bmP pvK gainK dispK dispC
  rw [kerK_fld h, h1, h2, h3, h4]

/-- One number above all constants. -/
def Xq (A β : ℝ) (q : ℕ) : ℝ := A * (4 * q / β) ^ (4 * q)

section Size

variable (P : ScaleParams) {C_pre : ℝ} (hC : 1 ≤ C_pre) (B_cap : ℕ) {β : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1) {q : ℕ} (hq : 1 ≤ q)
include hC hβ0 hβ1 hq

/-- **One number above all constants.** -/
theorem big_X : Big P C_pre B_cap (Xq (AP P C_pre B_cap) β q) ∧ Cw q ≤ Xq (AP P C_pre B_cap) β q ∧
    (0 ≤ lamC (upP P / loP P) (β / 4) (kerK P C_pre) (bmP P) q ∧
      lamC (upP P / loP P) (β / 4) (kerK P C_pre) (bmP P) q ≤ Xq (AP P C_pre B_cap) β q) ∧
    0 ≤ bmP P * ((β / 4)⁻¹ * (upP P / loP P)) ∧ bmP P * ((β / 4)⁻¹ * (upP P / loP P)) ≤ Xq (AP P C_pre B_cap) β q := by
  have hcA := P.hcA_pos
  have hCA : 0 < P.C_A := hcA.trans_le P.hcA_le
  have hK := kerK_ge P hC
  have hdC : 0 < dispC P C_pre := dispC_pos
  have hdK := dispK_ge P hC
  have hG1 : 0 ≤ slotGammaMeanConst C_pre P.C_r P.c_A := zero_le_two.trans (le_max_left _ _)
  have hG2 : 0 ≤ slotGammaSecConst C_pre P.C_r P.c_A := (by norm_num : (0 : ℝ) ≤ 24).trans (le_max_left _ _)
  have hB3 : (0 : ℝ) ≤ (5 * ((B_cap + 1) : ℝ)) ^ 3 := by positivity
  have hν := ratio_ge P
  set ν := upP P / loP P with hνd
  have hν0 : 0 < ν := by linarith
  have hbm : 0 ≤ bmP P := sq_nonneg _
  have ha0 : 0 ≤ aP P C_pre := by unfold aP; positivity
  have hav : 0 ≤ 4 * aP P C_pre * ν := by positivity
  have hbv : 0 ≤ bmP P * ν := by positivity
  have hp1 := le_abs_self (pvK P)
  have hp2 := le_abs_self (gainK P C_pre B_cap)
  have hp3 := abs_nonneg (pvK P)
  have hp4 := abs_nonneg (gainK P C_pre B_cap)
  set A := AP P C_pre B_cap with hA
  have hAd : A = 2 + kerK P C_pre + P.C_A + dispC P C_pre + dispK P C_pre + (5 * ((B_cap + 1) : ℝ)) ^ 3 +
      slotGammaMeanConst C_pre P.C_r P.c_A + slotGammaSecConst C_pre P.C_r P.c_A + (C_pre + 1) + |pvK P| + |gainK P C_pre B_cap| +
      6751 + 4 * aP P C_pre * ν + bmP P * ν := rfl
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  set z := 4 * (q : ℝ) / β with hz
  have hz4 : 4 ≤ z := by rw [hz, le_div_iff₀ hβ0]; nlinarith
  have hz1 : 1 ≤ z := by linarith
  have hzq : 1 ≤ z ^ (4 * q) := one_le_pow₀ hz1
  have hA0 : 0 ≤ A := by rw [hAd]; linarith
  have hAX : A ≤ Xq A β q := le_mul_of_one_le_right hA0 hzq
  have hinv : (β / 4)⁻¹ ≤ z := by
    rw [inv_div, hz]; exact div_le_div_of_nonneg_right (by linarith) hβ0.le
  have hinv0 : 0 < (β / 4)⁻¹ := by positivity
  have hzz : z ≤ z ^ (4 * q) := le_self_pow₀ hz1 (by omega)
  refine ⟨⟨hC, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ⟨?_, ?_⟩, by positivity, ?_⟩
  iterate 11 exact le_trans (by rw [hAd]; linarith) hAX
  · -- the constant of the weight
    have h1 : (10 : ℝ) ^ q ≤ z ^ (4 * q) := by
      rw [pow_mul]
      refine pow_le_pow_left₀ (by norm_num) ?_ q
      have : (4 : ℝ) ^ 4 ≤ z ^ 4 := pow_le_pow_left₀ (by norm_num) hz4 4
      linarith
    unfold Cw Xq
    exact mul_le_mul (by rw [hAd]; linarith) h1 (by positivity) hA0
  · unfold lamC; positivity
  · -- the constant of the resolvent
    have h1 : (q ! : ℝ) / (β / 4) ^ (q + 1) ≤ z ^ (q + 1) := by
      rw [div_eq_mul_inv, ← inv_pow]
      have h2 : (q ! : ℝ) ≤ (q : ℝ) ^ (q + 1) := by
        have h3 : (q ! : ℝ) ≤ (q : ℝ) ^ q := by exact_mod_cast Nat.factorial_le_pow q
        exact h3.trans (pow_le_pow_right₀ hq1 (Nat.le_succ q))
      calc _ ≤ (q : ℝ) ^ (q + 1) * (β / 4)⁻¹ ^ (q + 1) := mul_le_mul_of_nonneg_right h2 (by positivity)
        _ = _ := by rw [← mul_pow, hz]; congr 1; field_simp
    have h4 : 1 + (q ! : ℝ) / (β / 4) ^ (q + 1) ≤ 2 * z ^ (q + 1) := by
      have : 1 ≤ z ^ (q + 1) := one_le_pow₀ hz1
      linarith
    have h5 : 1 + ν * (β / 4)⁻¹ ≤ 2 * (ν * z) := by
      have h6 := mul_le_mul_of_nonneg_left hinv hν0.le
      have h7 : 1 ≤ ν * z := one_le_mul_of_one_le_of_one_le hν hz1
      linarith
    have h8 : z ^ (q + 1) * z ≤ z ^ (4 * q) := by rw [← pow_succ]; exact pow_le_pow_right₀ hz1 (by omega)
    have e : lamC ν (β / 4) (kerK P C_pre) (bmP P) q =
        aP P C_pre * (1 + (q ! : ℝ) / (β / 4) ^ (q + 1)) * (1 + ν * (β / 4)⁻¹) := rfl
    rw [e]
    calc _ ≤ aP P C_pre * (2 * z ^ (q + 1)) * (2 * (ν * z)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left h4 ha0) h5 (by positivity) (by positivity)
      _ = 4 * aP P C_pre * ν * (z ^ (q + 1) * z) := by ring
      _ ≤ A * z ^ (4 * q) := mul_le_mul (by rw [hAd]; linarith) h8 (by positivity) hA0
  · calc bmP P * ((β / 4)⁻¹ * ν) = bmP P * ν * (β / 4)⁻¹ := by ring
      _ ≤ A * z ^ (4 * q) := mul_le_mul (by rw [hAd]; linarith) (hinv.trans hzz) hinv0.le hA0

end Size

/-- **Every power of the constants is small against the clock.** -/
theorem X_small {A κ K₀ δ c : ℝ} (hA : 1 ≤ A) (hκ : 1 ≤ κ) (hδ : 0 < δ) (hδ1 : δ < 1) (hc : 0 < c) (b N : ℕ) :
    ∃ S₀ : ℝ, 1 ≤ S₀ ∧ ∀ S : ℝ, S₀ ≤ S → ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ K₀ * S ^ (1 - δ) → ∀ β : ℝ, 0 < β →
      (κ * (q * S) ^ b)⁻¹ ≤ β → Xq A β q ^ N ≤ Real.exp (c * S) := by
  set K := max 1 K₀ with hKd
  have hK1 : 1 ≤ K := le_max_left _ _
  set M := 4 * κ * K ^ (b + 1) with hM
  have hM1 : 1 ≤ M := by
    have : 1 ≤ K ^ (b + 1) := one_le_pow₀ hK1
    rw [hM]; nlinarith
  set K' := Real.log A + 4 * K * (Real.log M + (2 * b + 1) * (2 / δ)) with hK'
  have hlA : 0 ≤ Real.log A := Real.log_nonneg hA
  have hlM : 0 ≤ Real.log M := Real.log_nonneg hM1
  have hK'0 : 0 ≤ K' := by positivity
  refine ⟨max 1 ((K' * N / c) ^ (2 / δ)), le_max_left _ _, fun S hS q hq hqK β hβ0 hβ => ?_⟩
  have hS1 : 1 ≤ S := (le_max_left _ _).trans hS
  have hS0 : 0 < S := by linarith
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hqS : (q : ℝ) ≤ K * S ^ (1 - δ) := hqK.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hS0.le _))
  have hqS1 : (q : ℝ) ≤ K * S := hqS.trans (mul_le_mul_of_nonneg_left
    ((Real.rpow_le_rpow_of_exponent_le hS1 (by linarith)).trans_eq (Real.rpow_one S)) (by linarith))
  -- the base
  have hz : 4 * (q : ℝ) / β ≤ M * S ^ (2 * b + 1) := by
    have h1 : β⁻¹ ≤ κ * (q * S) ^ b := by
      rw [inv_le_comm₀ hβ0 (by positivity)]; exact hβ
    calc 4 * (q : ℝ) / β = 4 * q * β⁻¹ := div_eq_mul_inv _ _
      _ ≤ 4 * (K * S) * (κ * (K * S * S) ^ b) := by
          refine mul_le_mul (by linarith) (h1.trans ?_) (inv_pos.2 hβ0).le (by positivity)
          gcongr
      _ = _ := by rw [hM]; ring
  have hzp : 0 < 4 * (q : ℝ) / β := by positivity
  have hS2 : 1 ≤ S ^ (δ / 2) := Real.one_le_rpow hS1 (by linarith)
  have hlog : Real.log (4 * (q : ℝ) / β) ≤ (Real.log M + (2 * b + 1) * (2 / δ)) * S ^ (δ / 2) := by
    have h1 := Real.log_le_log hzp hz
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow] at h1
    have h2 : Real.log S ≤ S ^ (δ / 2) / (δ / 2) := Real.log_le_rpow_div hS0.le (by linarith)
    have h3 : S ^ (δ / 2) / (δ / 2) = 2 / δ * S ^ (δ / 2) := by field_simp
    rw [h3] at h2
    have h4 := mul_le_mul_of_nonneg_left h2 (show (0 : ℝ) ≤ 2 * b + 1 by positivity)
    have h5 : Real.log M ≤ Real.log M * S ^ (δ / 2) := le_mul_of_one_le_right hlM hS2
    push_cast at h1
    nlinarith
  have hL0 : 0 ≤ (Real.log M + (2 * b + 1) * (2 / δ)) * S ^ (δ / 2) := by positivity
  -- the logarithm of `X`
  have hX0 : 0 < Xq A β q := by unfold Xq; positivity
  have hlogX : Real.log (Xq A β q) ≤ K' * S ^ (1 - δ / 2) := by
    unfold Xq
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
    have h1 : 4 * (q : ℝ) * Real.log (4 * (q : ℝ) / β) ≤
        4 * (K * S ^ (1 - δ)) * ((Real.log M + (2 * b + 1) * (2 / δ)) * S ^ (δ / 2)) :=
      (mul_le_mul_of_nonneg_left hlog (by positivity)).trans (mul_le_mul_of_nonneg_right (by linarith) hL0)
    have h2 : S ^ (1 - δ) * S ^ (δ / 2) = S ^ (1 - δ / 2) := by rw [← Real.rpow_add hS0]; congr 1; ring
    have h3 : Real.log A ≤ Real.log A * S ^ (1 - δ / 2) := le_mul_of_one_le_right hlA (Real.one_le_rpow hS1 (by linarith))
    have h4 : 4 * (K * S ^ (1 - δ)) * ((Real.log M + (2 * b + 1) * (2 / δ)) * S ^ (δ / 2)) =
        4 * K * (Real.log M + (2 * b + 1) * (2 / δ)) * S ^ (1 - δ / 2) := by rw [← h2]; ring
    rw [h4] at h1
    push_cast
    rw [hK', add_mul]
    linarith
  -- against `c S`
  have hfin : K' * N * S ^ (1 - δ / 2) ≤ c * S := by
    have h1 : K' * N / c ≤ S ^ (δ / 2) := by
      have h2 := Real.rpow_le_rpow (by positivity) ((le_max_right _ _).trans hS) (show 0 ≤ δ / 2 by linarith)
      rwa [← Real.rpow_mul (by positivity), show 2 / δ * (δ / 2) = 1 by field_simp, Real.rpow_one] at h2
    rw [div_le_iff₀ hc] at h1
    have h2 : S ^ (δ / 2) * S ^ (1 - δ / 2) = S := by rw [← Real.rpow_add hS0]; norm_num
    calc _ ≤ S ^ (δ / 2) * c * S ^ (1 - δ / 2) := mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hS0.le _)
      _ = c * (S ^ (δ / 2) * S ^ (1 - δ / 2)) := by ring
      _ = _ := by rw [h2]
  rw [← Real.log_le_iff_le_exp (pow_pos hX0 N), Real.log_pow]
  calc (N : ℝ) * Real.log (Xq A β q) ≤ N * (K' * S ^ (1 - δ / 2)) := mul_le_mul_of_nonneg_left hlogX (Nat.cast_nonneg _)
    _ = K' * N * S ^ (1 - δ / 2) := by ring
    _ ≤ _ := hfin

end

end Anderson3D.Msd
