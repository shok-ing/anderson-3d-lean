import Anderson3D.GapARetryRecSum
import Anderson3D.GapALegalFormCaps

/-!
# Part A, form records of one tile: the preconversion part of the factor

* `convD_le`: the diagonal error of the preconversion is `O(t)`.
* **`convFactor_small`**: its factor `4 Pm² D` is at most `formClk t` below a clock which depends only on
  the constants.
-/

namespace Anderson3D.OrdinaryTile.GapARetry

open Anderson3D Anderson3D.StageState Anderson3D.GapA.Exec
open Anderson3D.GapALegal Anderson3D.GapALegalForm Anderson3D.GapAL Anderson3D.GapAJoin Filter
open AndersonTools
open scoped Topology

noncomputable section

variable (p : RowPar)

/-- Constant of the preconversion. -/
def convCst (G : ℝ) : ℝ :=
  p.CA / p.m₀ * (p.Cr + p.Cr / p.cA) * (2 * p.CA * G + p.CA / p.m₀ * (p.Cr + p.Cr / p.cA))

lemma convD_le {CH Cin : ℝ} (hCH : 0 ≤ CH) (hCin : 0 ≤ Cin) (t : Clk) {G : ℝ}
    (hG : (rowR p hCH hCin t).g ≤ G) :
    convD (rowK p t) (rowR p hCH hCin t) ≤ convCst p G * t := by
  have hm := p.m₀_pos
  have hCA := p.CA_nn
  have hCρ : 0 ≤ p.Cr + p.Cr / p.cA := add_nonneg p.Cr_nn (div_nonneg p.Cr_nn p.cA_pos.le)
  have ht : (0 : ℝ) < t := t.2.1
  change (t : ℝ) * (p.CA / p.m₀ * (p.Cr + p.Cr / p.cA) * (2 * p.CA * (rowR p hCH hCin t).g +
    p.CA / p.m₀ * (p.Cr + p.Cr / p.cA))) ≤ _
  unfold convCst
  rw [mul_comm _ (t : ℝ)]
  gcongr

/-- **The preconversion part of the factor of one tile.** -/
theorem convFactor_small {CH Cin : ℝ} (hCH : 0 ≤ CH) (hCin : 0 ≤ Cin) (Pm : ℝ) :
    ∃ t₀ : ℝ, 0 < t₀ ∧ ∀ t : Clk, (t : ℝ) ≤ t₀ →
      4 * (Pm ^ 2 * convD (rowK p t) (rowR p hCH hCin t)) ≤ formClk t := by
  obtain ⟨t₁, h1, -, hsm⟩ := row_small p hCH hCin
  have ha : 0 < Freedman.aStarPar := by unfold Freedman.aStarPar Freedman.sPar; norm_num
  have ha1 : Freedman.aStarPar ≤ 1 := by unfold Freedman.aStarPar Freedman.sPar; norm_num
  have hCρ : 0 ≤ p.Cr + p.Cr / p.cA := add_nonneg p.Cr_nn (div_nonneg p.Cr_nn p.cA_pos.le)
  have hm := p.m₀_pos
  have hCA := p.CA_nn
  set Gc : ℝ := (1 + (p.Cr + p.Cr / p.cA)) / p.m₀ with hGc
  have hGc0 : 0 ≤ Gc := by positivity
  have hcc : 0 ≤ convCst p Gc := by unfold convCst; positivity
  set X : ℝ := 4 * (Pm ^ 2 * convCst p Gc) with hX
  have hX0 : 0 ≤ X := by positivity
  obtain ⟨t₂, h2, hk⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1
    (clk_pow_small (half_pos ha) (ε := 1 / (X + 1)) (by positivity))
  have h2' : 0 < t₂ := h2
  refine ⟨min t₁ (t₂ / 2), lt_min h1 (by linarith), fun t ht => ?_⟩
  have ht0 : (0 : ℝ) < t := t.2.1
  have h3 : (t : ℝ) ^ (Freedman.aStarPar / 2) ≤ 1 / (X + 1) :=
    hk ⟨ht0, (ht.trans (min_le_right _ _)).trans_lt (by linarith)⟩
  have hcD := convD_le p hCH hCin t (hsm t (ht.trans (min_le_left _ _))).green
  have hF0 : 0 < (t : ℝ) ^ (Freedman.aStarPar / 2) := Real.rpow_pos_of_pos ht0 _
  have hta : (t : ℝ) ≤ (t : ℝ) ^ (Freedman.aStarPar / 2) * (t : ℝ) ^ (Freedman.aStarPar / 2) := by
    rw [← Real.rpow_add ht0]
    nth_rewrite 1 [← Real.rpow_one (t : ℝ)]
    exact Real.rpow_le_rpow_of_exponent_ge ht0 t.2.2 (by linarith)
  have h4 : X * (t : ℝ) ^ (Freedman.aStarPar / 2) ≤ 1 := by
    refine (mul_le_mul_of_nonneg_left h3 hX0).trans ?_
    rw [mul_one_div, div_le_one (by positivity)]; linarith
  have hform : formClk (t : ℝ) = (t : ℝ) ^ (Freedman.aStarPar / 2) := rfl
  rw [hform]
  calc _ ≤ 4 * (Pm ^ 2 * (convCst p Gc * t)) := by gcongr
    _ = X * t := by rw [hX]; ring
    _ ≤ X * ((t : ℝ) ^ (Freedman.aStarPar / 2) * (t : ℝ) ^ (Freedman.aStarPar / 2)) := by gcongr
    _ = X * (t : ℝ) ^ (Freedman.aStarPar / 2) * (t : ℝ) ^ (Freedman.aStarPar / 2) := by ring
    _ ≤ 1 * (t : ℝ) ^ (Freedman.aStarPar / 2) := mul_le_mul_of_nonneg_right h4 hF0.le
    _ = _ := one_mul _

end

end Anderson3D.OrdinaryTile.GapARetry
