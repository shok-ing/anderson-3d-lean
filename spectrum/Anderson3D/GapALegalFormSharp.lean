import Anderson3D.GapALegalFormDual

/-!
# Part A, O1: the sharp form at the sweep endpoint

`sharp_coeff_le`: the diagonal coefficient of `GapALegal.broad_sharp_pre_of_endpoint` is at most
`1 + q t^k + 10 e`, where `t` is the ENTERING clock and `e` bounds `ε_L, ε_M, ε_p`.
`sharp_mid_of_endpoint`: the sharp form of the post-sweep state with this coefficient. The
Laplacian term is written with the post-sweep clock `st_sw.t = q t`; its constant is the entering
constant times `(1 - ε_L)⁻¹`.
-/

namespace Anderson3D.GapALegalForm

open Anderson3D Anderson3D.StageState Anderson3D.SweepReset
open AndersonTools TrialUpdates

noncomputable section

lemma sharp_coeff_le {ε_L ε_M ε_p e q y : ℝ} (hL0 : 0 ≤ ε_L) (hL : ε_L ≤ e)
    (hM : ε_M ≤ e) (hp0 : 0 ≤ ε_p) (hp : ε_p ≤ e) (he : e ≤ 1 / 4) (hy : 0 ≤ q * y) (hy1 : q * y ≤ 1) :
    (1 - ε_L)⁻¹ * (1 + ε_p) * ((1 - ε_M)⁻¹ * (1 + q * y)) ≤ 1 + q * y + 10 * e := by
  have he0 : 0 ≤ e := hL0.trans hL
  have h1 : 0 < 1 - e := by linarith
  have a1 : (1 - ε_L)⁻¹ ≤ (1 - e)⁻¹ := inv_anti₀ h1 (by linarith)
  have a2 : (1 - ε_M)⁻¹ ≤ (1 - e)⁻¹ := inv_anti₀ h1 (by linarith)
  have b1 : 0 ≤ (1 - ε_L)⁻¹ := inv_nonneg.2 (by linarith)
  have b2 : 0 ≤ (1 - ε_M)⁻¹ := inv_nonneg.2 (by linarith)
  have b3 : 0 ≤ (1 - e)⁻¹ := inv_nonneg.2 h1.le
  have key : (1 - e)⁻¹ * (1 + e) * (1 - e)⁻¹ ≤ 1 + 5 * e := by
    have e1 : (1 - e)⁻¹ * (1 + e) * (1 - e)⁻¹ = (1 + e) / (1 - e) ^ 2 := by field_simp
    rw [e1, div_le_iff₀ (by positivity)]
    nlinarith [mul_nonneg he0 (sub_nonneg.2 he), mul_nonneg (mul_nonneg he0 he0) (sub_nonneg.2 he)]
  calc (1 - ε_L)⁻¹ * (1 + ε_p) * ((1 - ε_M)⁻¹ * (1 + q * y))
      ≤ (1 - e)⁻¹ * (1 + e) * ((1 - e)⁻¹ * (1 + q * y)) := by
        refine mul_le_mul (mul_le_mul a1 (by linarith) (by linarith) b3)
          (mul_le_mul_of_nonneg_right a2 (by linarith)) (mul_nonneg b2 (by linarith))
          (mul_nonneg b3 (by linarith))
    _ = ((1 - e)⁻¹ * (1 + e) * (1 - e)⁻¹) * (1 + q * y) := by ring
    _ ≤ (1 + 5 * e) * (1 + q * y) := mul_le_mul_of_nonneg_right key (by linarith)
    _ ≤ _ := by nlinarith

/-- **Sharp form at the sweep endpoint**: a weaker diagonal coefficient `D` in front of the same
quadratic form may be replaced by `1 + q t^k + 10 e`. -/
theorem sharp_mid_of_endpoint (P : ScaleParams) {L : ℕ} [NeZero L] (st_sw : GlobalStageState L)
    {t_s ε_L ε_M ε_p e C : ℝ} (ht : 0 < t_s) (ht1 : t_s ≤ 1)
    (hL0 : 0 ≤ ε_L) (hL : ε_L ≤ e) (hM : ε_M ≤ e) (hp0 : 0 ≤ ε_p) (hp : ε_p ≤ e)
    (he : e ≤ 1 / 4) (hk : 0 ≤ Freedman.kPar)
    (hsharp : ∀ u : {x // x ∈ st_sw.activeSet} → ℂ, (∑ i, u i = 0) → st_sw.activeInvForm u ≤
      ((1 - ε_L)⁻¹ * (1 + ε_p) * ((1 - ε_M)⁻¹ * (1 + P.q * t_s ^ Freedman.kPar))) *
          (∑ i : {x // x ∈ st_sw.activeSet}, (st_sw.siteP i.1)⁻¹ ^ 2 * ‖u i‖ ^ 2) +
        ((1 - ε_L)⁻¹ * C) * st_sw.t * torusInvLap L (st_sw.zeroPadActive u))
    (u : {x // x ∈ st_sw.activeSet} → ℂ) (hu : ∑ i, u i = 0) :
    st_sw.activeInvForm u ≤ (1 + P.q * t_s ^ Freedman.kPar + 10 * e) *
        (∑ i : {x // x ∈ st_sw.activeSet}, (st_sw.siteP i.1)⁻¹ ^ 2 * ‖u i‖ ^ 2) +
      ((1 - ε_L)⁻¹ * C) * st_sw.t * torusInvLap L (st_sw.zeroPadActive u) := by
  have hy : 0 ≤ t_s ^ Freedman.kPar := Real.rpow_nonneg ht.le _
  have hy1 : t_s ^ Freedman.kPar ≤ 1 := Real.rpow_le_one ht.le ht1 hk
  have hq1 : P.q * t_s ^ Freedman.kPar ≤ 1 := by nlinarith [P.hq_lt1, P.hq0]
  refine (hsharp u hu).trans (add_le_add (mul_le_mul_of_nonneg_right
    (sharp_coeff_le hL0 hL hM hp0 hp he (mul_nonneg P.hq0.le hy) hq1)
    (Finset.sum_nonneg fun i _ => by positivity)) le_rfl)

end

end Anderson3D.GapALegalForm
