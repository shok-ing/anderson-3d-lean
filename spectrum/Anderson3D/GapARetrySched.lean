import Anderson3D.GapAPreTrial

/-!
# Part A, retry trial: constants and form errors

* `exists_cPre`: one `C_pre` satisfies `GapAPre.CpreIn` for all parameters within fixed bounds.
* `exists_formClk`: the form errors `C t^(a/2)` are below `t^k` and `1/2` for small clocks.
* `formSmall_of_fit`: `FormSmall` from `SiteFit`. The weight error `c.εc` is the one of the
  preconversion, so the preconversion stays inside the error which `FormSmall` allows.
-/

namespace Anderson3D.OrdinaryTile.GapARetry

open Anderson3D Anderson3D.StageState Anderson3D.SweepReset Anderson3D.GapA.Exec Anderson3D.GapA.Sched
open Anderson3D.GapALegal hiding SiteOK
open Anderson3D.GapALegalForm Anderson3D.GapAL Anderson3D.GapAJoin Anderson3D.GapAUniform
open Anderson3D.OrdinaryTile.GapAPre Anderson3D.OrdinaryTile.GapAPass Anderson3D.Multiscale
open AndersonTools Filter Topology

noncomputable section

/-! ### Constants -/

/-- One `C_pre` for all parameters within fixed bounds. -/
theorem exists_cPre (c_r c_A c_b C_A C_r C_met C_sp C_sh : ℝ) (hr : 0 < c_r) (hA : 0 < c_A)
    (hb : 0 < c_b) :
    ∃ C₀ : ℝ, ∀ C_pre ≥ C₀, ∀ P : ScaleParams, c_r ≤ P.c_r → c_A ≤ P.c_A → c_b ≤ P.c_broad →
      P.C_A ≤ C_A → P.C_r ≤ C_r → P.C_met ≤ C_met → P.C_sp ≤ C_sp → P.C_sharp ≤ C_sh →
      CpreIn P C_pre := by
  set B := 2 * (c_b⁻¹ + (C_r / c_A) ^ 2) with hB
  refine ⟨max (2 * C_A + 4) (max (2 * C_sp + 11 + (C_r + C_r / c_A))
    (max (24 / (3 / 4 * min c_r 12)) (max (2 * C_met) (max (4 * B + 1) (max (B + 1)
      (max 11 (2 * C_sh))))))), fun C_pre hC P h1 h2 h3 h4 h5 h6 h7 h8 => ?_⟩
  simp only [ge_iff_le, max_le_iff] at hC
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := hC
  have hCr := C_r_pos P
  have e1 : P.C_r / P.c_A ≤ C_r / c_A := div_le_div₀ (hCr.le.trans h5) h5 hA h2
  have e2 : 0 ≤ P.C_r / P.c_A := div_nonneg hCr.le P.hcA_pos.le
  have e3 : cBroad P ≤ B := by
    unfold cBroad
    have := inv_anti₀ hb h3
    have := pow_le_pow_left₀ e2 e1 2
    rw [hB]; linarith
  have e4 : 24 / (3 / 4 * min P.c_r 12) ≤ 24 / (3 / 4 * min c_r 12) := by
    have : 0 < min c_r 12 := lt_min hr (by norm_num)
    have h' := min_le_min_right (12 : ℝ) h1
    exact div_le_div_of_nonneg_left (by norm_num) (by linarith) (by linarith)
  exact ⟨by linarith, by linarith, by unfold cRows; linarith, e4.trans a3, by linarith,
    ⟨by linarith, by linarith, a7, by linarith⟩⟩

/-- **The form errors are allowed**: `C t^(a/2) ≤ min (t^k) (1/2)` for small clocks. -/
theorem exists_formClk (C : ℝ) (hC : 0 ≤ C) :
    ∃ t₀ : ℝ, 0 < t₀ ∧ ∀ t : ℝ, 0 < t → t ≤ t₀ →
      C * formClk t ≤ t ^ Freedman.kPar ∧ C * formClk t ≤ 1 / 2 := by
  have hk : 0 < Freedman.kPar := by
    norm_num [Freedman.kPar, Freedman.aStarPar, Freedman.sPar]
  have hd : 0 < Freedman.aStarPar / 2 - Freedman.kPar := by
    norm_num [Freedman.kPar, Freedman.aStarPar, Freedman.sPar]
  have key : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ^ (Freedman.aStarPar / 2 - Freedman.kPar) ≤ 1 / (C + 1) ∧
      t ^ Freedman.kPar ≤ 1 / 2 := by
    filter_upwards [clk_pow_small hd (ε := 1 / (C + 1)) (by positivity),
      clk_pow_small hk (ε := 1 / 2) (by norm_num)] with t h1 h2 using ⟨h1, h2⟩
  obtain ⟨t₁, ht₁, h⟩ := (mem_nhdsGT_iff_exists_Ioo_subset).1 key
  refine ⟨t₁ / 2, half_pos ht₁, fun t ht htt => ?_⟩
  obtain ⟨h1, h2⟩ := h ⟨ht, lt_of_le_of_lt htt (half_lt_self ht₁)⟩
  have hp := Real.rpow_pos_of_pos ht Freedman.kPar
  have e : formClk t = t ^ (Freedman.aStarPar / 2 - Freedman.kPar) * t ^ Freedman.kPar := by
    unfold formClk; rw [← Real.rpow_add ht]; congr 1; ring
  have h3 : C * t ^ (Freedman.aStarPar / 2 - Freedman.kPar) ≤ 1 := by
    rw [le_div_iff₀ (by positivity)] at h1
    have := Real.rpow_nonneg ht.le (Freedman.aStarPar / 2 - Freedman.kPar)
    nlinarith
  have h4 : C * formClk t ≤ t ^ Freedman.kPar := by
    rw [e, ← mul_assoc]; exact mul_le_of_le_one_left hp.le h3
  exact ⟨h4, h4.trans h2⟩

/-- The weight error of a conversion is nonnegative. -/
lemma siteFit_εc_nn {P : ScaleParams} {H : HorizonConfig P} {s : ℕ} {c : SiteConst} {e : ℝ}
    (hc : SiteFit P H s c e) : 0 ≤ c.εc := by
  have h1 : 0 ≤ c.Ma := (lam_nonneg' H).trans hc.Ma
  have h2 : 0 ≤ c.Cr := by linarith [hc.Cr, C_r_pos P]
  have h3 : 0 ≤ c.e := (pow_nonneg (H.clock_pos s).le _).trans hc.e_ge
  have h4 := c.m_pos
  have h5 : 0 ≤ 2 * convA c.Ma c.Cr c.e / c.m := by unfold convA; positivity
  unfold SiteConst.εc; nlinarith

/-- **`FormSmall` from `SiteFit`**, for every tile of the stage. -/
theorem formSmall_of_fit {P : ScaleParams} {H : HorizonConfig P} {s l : ℕ} (T : TileConfig P H s l)
    {c : SiteConst} {e ε_L : ℝ} (hc : SiteFit P H s c e) (h0 : 0 ≤ ε_L) (h1 : ε_L ≤ 1 / 2)
    (ht : ε_L ≤ H.clock s ^ Freedman.kPar) (he : e ≤ H.clock s ^ Freedman.kPar) :
    FormSmall T c.εc ε_L :=
  ⟨h0, h1, ht, siteFit_εc_nn hc, hc.εc_le.trans he⟩

end

end Anderson3D.OrdinaryTile.GapARetry
