import Anderson3D.GapCClassSums

/-!
# Part C: separation and slope numerics; the concrete retained-terminal metric

For sizes `M_j = ⌈C t_j^{-β}⌉` and separations `D_j = c t_j^{-γ}` with `γ = β + δ`, `δ > 0`:

* `sep_of_small`: `12 K M_j ≤ D_j` for all `j` once `t_0^δ ≤ c / (24 K C)`;
* `slope_sum_le`: `∑_{j ≤ m} 6 M_j / D_j ≤ (12 C / c) · t_0^δ / (1 - q^δ)`.

These are the "for sufficiently small `σ`" inequalities of the group separation, reduced to
explicit smallness of the initial clock `t_0 = H.clock 0`. Ordinary groups: `β = 3u, γ = 6u`
(`Δ = c'_B t^{-6u}`); clearing groups: `β = 1 + e_h, γ = 8` (`Δ = t^{-8}/2`).

`earlyTerminalMetric_concrete` combines everything: from the per-stage installation groups
(`RunOrdInstallGroups`, `RunClrInstallGroups`) with these nominal sizes and two smallness
conditions on `t_0`, the retained-terminal metric `EarlyTerminalMetric` holds with the explicit
cut constants of `retainedFamilyNumerics_concrete`.
-/

namespace Anderson3D.GapC

open scoped BigOperators
open Anderson3D Anderson3D.StageState Anderson3D.Multiscale AndersonTools

noncomputable section

variable {P : ScaleParams} {H : HorizonConfig P}

lemma clock_eq_mul (H : HorizonConfig P) (j : ℕ) : H.clock j = H.clock 0 * P.q ^ j := by
  unfold HorizonConfig.clock Replay.clockM
  simp

lemma clock_rpow_eq (H : HorizonConfig P) (δ : ℝ) (j : ℕ) :
    (H.clock j) ^ δ = (H.clock 0) ^ δ * (P.q ^ δ) ^ j := by
  rw [clock_eq_mul H j, Real.mul_rpow (H.clock_pos 0).le (pow_nonneg P.hq0.le j),
    ← Real.rpow_natCast, ← Real.rpow_mul P.hq0.le, ← Real.rpow_natCast, ← Real.rpow_mul P.hq0.le,
    mul_comm (j : ℝ) δ]

lemma clock_rpow_le_zero (H : HorizonConfig P) {δ : ℝ} (hδ : 0 < δ) (j : ℕ) :
    (H.clock j) ^ δ ≤ (H.clock 0) ^ δ := by
  rw [clock_rpow_eq H δ j]
  have h1 : (P.q ^ δ) ^ j ≤ 1 :=
    pow_le_one₀ (Real.rpow_nonneg P.hq0.le _) (Real.rpow_lt_one P.hq0.le P.hq_lt1 hδ).le
  have h0 : 0 ≤ (H.clock 0) ^ δ := Real.rpow_nonneg (H.clock_pos 0).le _
  nlinarith

lemma rpow_neg_split (H : HorizonConfig P) (β δ : ℝ) (j : ℕ) :
    (H.clock j) ^ (-(β + δ)) = (H.clock j) ^ (-β) * ((H.clock j) ^ δ)⁻¹ := by
  rw [show -(β + δ) = -β + -δ by ring, Real.rpow_add (H.clock_pos j), Real.rpow_neg (H.clock_pos j).le δ]

/-- **Separation from smallness of `t_0`.** -/
theorem sep_of_small {β δ C c K : ℝ} (hβ : 0 < β) (hδ : 0 < δ) (hC : 1 ≤ C) (_hc : 0 < c)
    (hK : 0 < K) (hsmall : (H.clock 0) ^ δ ≤ c / (24 * K * C)) (j : ℕ) :
    12 * K * (ceilM H β C j : ℝ) ≤ c * (H.clock j) ^ (-(β + δ)) := by
  have h1 := ceilM_le_two_mul (H := H) hβ hC j
  have htd : 0 < (H.clock j) ^ δ := Real.rpow_pos_of_pos (H.clock_pos j) _
  have htd_le : (H.clock j) ^ δ ≤ c / (24 * K * C) := (clock_rpow_le_zero H hδ j).trans hsmall
  have hb : 0 < (H.clock j) ^ (-β) := Real.rpow_pos_of_pos (H.clock_pos j) _
  rw [rpow_neg_split H β δ j]
  have hC0 : 0 < C := by linarith
  -- 24 K C ≤ c / t^δ
  have hinv : 24 * K * C ≤ c * ((H.clock j) ^ δ)⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀ htd]
    have := (le_div_iff₀ (by positivity : (0 : ℝ) < 24 * K * C)).mp htd_le
    linarith
  calc 12 * K * (ceilM H β C j : ℝ) ≤ 12 * K * (2 * (C * (H.clock j) ^ (-β))) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = (24 * K * C) * (H.clock j) ^ (-β) := by ring
    _ ≤ (c * ((H.clock j) ^ δ)⁻¹) * (H.clock j) ^ (-β) := mul_le_mul_of_nonneg_right hinv hb.le
    _ = c * ((H.clock j) ^ (-β) * ((H.clock j) ^ δ)⁻¹) := by ring

/-- **Slope sum.** -/
theorem slope_sum_le {β δ C c : ℝ} (hβ : 0 < β) (_hδ : 0 < δ) (hC : 1 ≤ C) (hc : 0 < c)
    (S : Finset ℕ) :
    ∑ j ∈ S, 6 * (ceilM H β C j : ℝ) / (c * (H.clock j) ^ (-(β + δ))) ≤
      (12 * C / c) * ∑ j ∈ S, (H.clock j) ^ δ := by
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  have h1 := ceilM_le_two_mul (H := H) hβ hC j
  have hb : 0 < (H.clock j) ^ (-β) := Real.rpow_pos_of_pos (H.clock_pos j) _
  have htd : 0 < (H.clock j) ^ δ := Real.rpow_pos_of_pos (H.clock_pos j) _
  rw [rpow_neg_split H β δ j]
  have hden : 0 < c * ((H.clock j) ^ (-β) * ((H.clock j) ^ δ)⁻¹) := by positivity
  rw [div_le_iff₀ hden]
  have : 6 * (ceilM H β C j : ℝ) ≤ 12 * (C * (H.clock j) ^ (-β)) := by linarith
  calc 6 * (ceilM H β C j : ℝ) ≤ 12 * (C * (H.clock j) ^ (-β)) := this
    _ = 12 * C / c * (H.clock j) ^ δ * (c * ((H.clock j) ^ (-β) * ((H.clock j) ^ δ)⁻¹)) := by
        field_simp

/-- Geometric sum of `t_j^δ` over stages `≤ N`. -/
theorem clock_rpow_sum_le {δ : ℝ} (hδ : 0 < δ) (S : Finset ℕ) (N : ℕ)
    (hS : ∀ j ∈ S, j ≤ N) :
    ∑ j ∈ S, (H.clock j) ^ δ ≤ (H.clock 0) ^ δ / (1 - P.q ^ δ) := by
  have hρ0 : 0 ≤ P.q ^ δ := Real.rpow_nonneg P.hq0.le _
  have hρ1 : P.q ^ δ < 1 := Real.rpow_lt_one P.hq0.le P.hq_lt1 hδ
  have ht0 : 0 ≤ (H.clock 0) ^ δ := Real.rpow_nonneg (H.clock_pos 0).le _
  have hsub : S ⊆ Finset.range (N + 1) := fun j hj => Finset.mem_range.mpr (by have := hS j hj; omega)
  calc ∑ j ∈ S, (H.clock j) ^ δ ≤ ∑ j ∈ Finset.range (N + 1), (H.clock j) ^ δ :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub
          (fun j _ _ => Real.rpow_nonneg (H.clock_pos j).le _)
    _ = (H.clock 0) ^ δ * ∑ j ∈ Finset.range (N + 1), (P.q ^ δ) ^ j := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => clock_rpow_eq H δ j
    _ ≤ (H.clock 0) ^ δ * (1 / (1 - P.q ^ δ)) := by
        refine mul_le_mul_of_nonneg_left ?_ ht0
        have := geom_sum_Ico_le_of_lt_one (m := 0) (n := N + 1) hρ0 hρ1
        simpa using this
    _ = (H.clock 0) ^ δ / (1 - P.q ^ δ) := by ring

/-- Ordinary separations `c_o t^{-6u}`. -/
def ordSep (H : HorizonConfig P) (c_o : ℝ) (j : ℕ) : ℝ := c_o * (H.clock j) ^ (-(6 * Freedman.uPar))

/-- Clearing separations `c_c t^{-8}`. -/
def clrSep (H : HorizonConfig P) (c_c : ℝ) (j : ℕ) : ℝ := c_c * (H.clock j) ^ (-(8 : ℝ))

/-- **Concrete retained-terminal metric.** Inputs: the per-stage installation groups with nominal
sizes `⌈C_ord t^{-3u}⌉`, `⌈C_clr t^{-1-e_h}⌉` and separations `c_o t^{-6u}`, `c_c t^{-8}`, and the
smallness of `t_0` (`hsmall_o`, `hsmall_c`, `hslope`). -/
theorem earlyTerminalMetric_concrete {S0 : Stage0StartData P H} {I : RepairedStageReplayInputs P H}
    {C_ord C_clr c_o c_c : ℝ} (hCo : 1 ≤ C_ord) (hCc : 1 ≤ C_clr) (hco : 0 < c_o) (hcc : 0 < c_c)
    (hO : RunOrdInstallGroups P H S0 I (ceilM H (3 * Freedman.uPar) C_ord) (ordSep H c_o))
    (hC : RunClrInstallGroups P H S0 I (ceilM H (1 + Freedman.ehPar) C_clr) (clrSep H c_c))
    (hsmall_o : (H.clock 0) ^ (3 * Freedman.uPar) ≤
      c_o / (24 * (classConstOrd P + classConstClr P) * C_ord))
    (hsmall_c : (H.clock 0) ^ (7 - Freedman.ehPar) ≤
      c_c / (24 * (classConstOrd P + classConstClr P) * C_clr))
    (hslope : (12 * C_ord / c_o) * ((H.clock 0) ^ (3 * Freedman.uPar) /
        (1 - P.q ^ (3 * Freedman.uPar))) +
      (12 * C_clr / c_c) * ((H.clock 0) ^ (7 - Freedman.ehPar) /
        (1 - P.q ^ (7 - Freedman.ehPar))) ≤ 1 / 2) :
    EarlyTerminalMetric P H S0 I
      (16 * (classConstOrd P + classConstClr P) * C_ord)
      (16 * (classConstOrd P + classConstClr P) * C_clr) := by
  have hu : 0 < 3 * Freedman.uPar := by have := Freedman.uPar_pos; linarith
  have he : 0 < 1 + Freedman.ehPar := by have := Freedman.ehPar_pos; linarith
  have hδc : 0 < 7 - Freedman.ehPar := by unfold Freedman.ehPar; norm_num
  have hKo := classConst_ge_two P hu
  have hKc := classConst_ge_two P he
  have hK : 0 < classConstOrd P + classConstClr P := by
    unfold classConstOrd classConstClr at *; linarith
  have hord_eq : ∀ j, ordSep H c_o j = c_o * (H.clock j) ^ (-(3 * Freedman.uPar + 3 * Freedman.uPar)) := by
    intro j; unfold ordSep; congr 2; ring
  have hclr_eq : ∀ j, clrSep H c_c j =
      c_c * (H.clock j) ^ (-((1 + Freedman.ehPar) + (7 - Freedman.ehPar))) := by
    intro j; unfold clrSep; congr 2; ring
  have hnum := retainedFamilyNumerics_concrete (H := H) hCo hCc (Do := ordSep H c_o)
    (Dc := clrSep H c_c)
    (fun j _ => by unfold ordSep; exact mul_pos hco (Real.rpow_pos_of_pos (H.clock_pos j) _))
    (fun j _ => by unfold clrSep; exact mul_pos hcc (Real.rpow_pos_of_pos (H.clock_pos j) _))
    (fun j _ => by rw [hord_eq]; exact sep_of_small hu hu hCo hco hK hsmall_o j)
    (fun j _ => by rw [hclr_eq]; exact sep_of_small he hδc hCc hcc hK hsmall_c j)
    (by
      have h1 := slope_sum_le (H := H) hu hu hCo hco (ordStages H)
      have h2 := slope_sum_le (H := H) he hδc hCc hcc (clrStages H)
      have h3 := clock_rpow_sum_le (H := H) hu (ordStages H) H.m
        (fun j hj => (Finset.mem_Icc.mp hj).2)
      have h4 := clock_rpow_sum_le (H := H) hδc (clrStages H) H.J_clear
        (fun j hj => (Finset.mem_Icc.mp hj).2)
      simp only [← hord_eq, ← hclr_eq] at h1 h2
      have hA : 0 ≤ 12 * C_ord / c_o := by positivity
      have hB : 0 ≤ 12 * C_clr / c_c := by
        have : (0 : ℝ) < C_clr := by linarith
        positivity
      have h5 := mul_le_mul_of_nonneg_left h3 hA
      have h6 := mul_le_mul_of_nonneg_left h4 hB
      linarith)
  exact earlyTerminalMetric_of_familyCover P H S0 I (retainedFamilyCover_of_groups hO hC hnum)

end

end Anderson3D.GapC
