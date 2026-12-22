import Anderson3D.MsdTileX
import Anderson3D.MsdGood
import Anderson3D.MomThmADef
import Anderson3D.AugSweepData

/-!
# The error between two stages is exponentially small

Moment proof, step 15.

* `Cw_le`, `inv_le_Xq`: the constant of the weight and the inverse of the contraction are at most `Xq A β q`, for every `A ≥ 6751`.
* **`exists_passNum`**: the relative error of `pass_step`, for the constants of a group of stages, is at most `exp (-c S)`,
  `S = log (1 / t_m)`. The numbers `c`, `S₀` do not depend on the horizon.
-/

namespace Anderson3D.MomRun

open Filter
open scoped Topology
open Anderson3D Anderson3D.StageState Anderson3D.Msd Anderson3D.Multiscale
open Anderson3D.FullAssemblyRepaired3 Anderson3D.AugSweep
open AndersonTools

noncomputable section

section Size

variable {A β : ℝ} {q : ℕ} (hA : 6751 ≤ A) (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hq : 1 ≤ q)
include hA hβ0 hβ1 hq

lemma Cw_le : Cw q ≤ Xq A β q := by
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hz4 : 4 ≤ 4 * (q : ℝ) / β := by rw [le_div_iff₀ hβ0]; nlinarith
  have h1 : (10 : ℝ) ^ q ≤ (4 * (q : ℝ) / β) ^ (4 * q) := by
    rw [pow_mul]
    refine pow_le_pow_left₀ (by norm_num) ?_ q
    have : (4 : ℝ) ^ 4 ≤ (4 * (q : ℝ) / β) ^ 4 := pow_le_pow_left₀ (by norm_num) hz4 4
    linarith
  unfold Cw Xq
  exact mul_le_mul hA h1 (by positivity) (by linarith)

lemma inv_le_Xq : (β / 4)⁻¹ ≤ Xq A β q := by
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hz4 : 4 ≤ 4 * (q : ℝ) / β := by rw [le_div_iff₀ hβ0]; nlinarith
  have hz1 : 1 ≤ 4 * (q : ℝ) / β := by linarith
  have h1 : (β / 4)⁻¹ ≤ 4 * (q : ℝ) / β := by
    rw [inv_div]; exact div_le_div_of_nonneg_right (by linarith) hβ0.le
  have h2 : 4 * (q : ℝ) / β ≤ (4 * (q : ℝ) / β) ^ (4 * q) := le_self_pow₀ hz1 (by omega)
  unfold Xq
  exact (h1.trans h2).trans (le_mul_of_one_le_left (by positivity) (by linarith))

end Size

variable {a b : ℝ} {ha : -6 < a} {hab : a ≤ b} {hb : b < 6}

/-- **The error between two stages of a group.** -/
theorem exists_passNum (k : Consts3 ha hab hb) {K B K₀ δ : ℝ} (hK : 1 ≤ K) (hB : 1 ≤ B) (hδ : 0 < δ) (hδ1 : δ < 1) :
    ∃ c S₀ : ℝ, 0 < c ∧ 1 ≤ S₀ ∧ ∀ z : Hz k, S₀ ≤ Sz z → ∀ p : ℕ, ((p + 1 : ℕ) : ℝ) ≤ K₀ * Sz z ^ (1 - δ) →
      ∀ s n' : ℕ, s ≤ n' → Sz z / 100 ≤ z.H.zClock s → z.H.clock s ≤ (((p + 1 : ℕ) : ℝ) * Sz z) ^ 40 * z.H.clock n' →
        K * (B * Cw (p + 1)) ^ 14 * ((z.H.clock n' / z.H.clock s / 4)⁻¹) ^ 2 * z.H.clock s ^ rateExp ≤ Real.exp (-(c * Sz z)) := by
  have hr := rateExp_pos
  set u := rateExp / 400 with hu
  have hu0 : 0 < u := by positivity
  set K' := K * B ^ 14 with hK'
  have hK'0 : 0 ≤ K' := by positivity
  obtain ⟨S₁, hS₁, hX⟩ := X_small (A := 6751) (κ := 1) (K₀ := K₀) (by norm_num) le_rfl hδ hδ1 hu0 40 16
  have hev : ∀ᶠ S : ℝ in atTop, K' * Real.exp (-(u * S)) ≤ 1 := by
    have h1 : Tendsto (fun S : ℝ => K' * Real.exp (-(u * S))) atTop (𝓝 (K' * 0)) :=
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hu0)).const_mul K'
    rw [mul_zero] at h1
    exact h1.eventually_le_const one_pos
  obtain ⟨S₂, hS₂⟩ := eventually_atTop.1 hev
  refine ⟨2 * u, max S₁ S₂, by positivity, hS₁.trans (le_max_left _ _), fun z hS p hp s n' hsn hzs hcl => ?_⟩
  set S := Sz z
  have hSge : S₁ ≤ S := (le_max_left _ _).trans hS
  have hS0 : 0 < S := by linarith
  have ht0 : 0 < z.H.clock s := z.H.clock_pos _
  have hcn : 0 < z.H.clock n' := z.H.clock_pos _
  set β := z.H.clock n' / z.H.clock s with hβ
  have hβ0 : 0 < β := div_pos hcn ht0
  have hβ1 : β ≤ 1 := by
    rw [hβ, div_le_one ht0, clock_eq_clock0_mul_pow z.P z.H n', clock_eq_clock0_mul_pow z.P z.H s]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one z.P.hq0.le z.P.hq_lt1.le hsn) (z.H.clock_pos 0).le
  have hβlo : (1 * (((p + 1 : ℕ) : ℝ) * S) ^ 40)⁻¹ ≤ β := by
    rw [one_mul, hβ, inv_le_comm₀ (by positivity) (div_pos hcn ht0), inv_div, div_le_iff₀ hcn]; exact hcl
  have hq : 1 ≤ p + 1 := Nat.le_add_left 1 p
  have h0 := hX S hSge (p + 1) hq hp β hβ0 hβlo
  have h1 := Cw_le (A := 6751) le_rfl hβ0 hβ1 hq
  have h2 := inv_le_Xq (A := 6751) le_rfl hβ0 hβ1 hq
  have hCw : 0 ≤ Cw (p + 1) := by unfold Cw; positivity
  have hi : 0 ≤ (β / 4)⁻¹ := by positivity
  set X := Xq 6751 β (p + 1)
  have hX0 : 0 ≤ X := hCw.trans h1
  have h3 : z.H.clock s ^ rateExp ≤ Real.exp (-(4 * u * S)) := by
    have h4 : z.H.clock s ≤ Real.exp (-(1 / 100 * S)) := (clock_late hzs le_rfl).trans_eq (exp_neg_mul_zClock z.P z.H z.H.m _).symm
    refine (Real.rpow_le_rpow ht0.le h4 hr.le).trans_eq ?_
    rw [← Real.exp_mul]; congr 1; rw [hu]; ring
  have h5 : Cw (p + 1) ^ 14 * ((β / 4)⁻¹) ^ 2 ≤ Real.exp (u * S) := by
    refine le_trans ?_ h0
    calc _ ≤ X ^ 14 * X ^ 2 := by gcongr
      _ = X ^ 16 := by ring
  calc _ = K' * (Cw (p + 1) ^ 14 * ((β / 4)⁻¹) ^ 2) * z.H.clock s ^ rateExp := by rw [hK']; ring
    _ ≤ K' * Real.exp (u * S) * Real.exp (-(4 * u * S)) := by gcongr
    _ = K' * Real.exp (-(u * S)) * Real.exp (-(2 * u * S)) := by
        have e : Real.exp (u * S) * Real.exp (-(4 * u * S)) = Real.exp (-(u * S)) * Real.exp (-(2 * u * S)) := by
          rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
        linear_combination K' * e
    _ ≤ 1 * _ := mul_le_mul_of_nonneg_right (hS₂ S ((le_max_right _ _).trans hS)) (Real.exp_pos _).le
    _ = _ := one_mul _

end

end Anderson3D.MomRun
