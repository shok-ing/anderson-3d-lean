import Anderson3D.GapCLegalNext
import Anderson3D.GapCGeoNumerics

/-!
# Part C: the installation numerics below one clock threshold

`InstallNumerics` for the scales of the geometry files: ordinary groups `⌈C_ord t^{-3u}⌉`, separation
`c_o t^{-6u}`; clearing groups `⌈2 t^{-(1+e_h)}⌉`, separation `t^{-8}/2`. The only hypothesis is
`H.clock 0 ≤ installThresh q C_g C_ord c_o C_met`: the minimum of the geometry threshold
`geoClockThresh q C_g C_ord c_o 2 (1/2)` and one more term for the additive constant `C_met`. It is
positive and does not depend on the horizon.
-/

namespace Anderson3D.GapCLegal

open scoped BigOperators
open Anderson3D Anderson3D.StageState Anderson3D.GapC
open AndersonTools

noncomputable section

variable {P : ScaleParams} {H : HorizonConfig P}

/-- The scales used by the geometry files. -/
def stdScales (H : HorizonConfig P) (C_ord c_o : ℝ) : InstallScales where
  Mo := ceilM H (3 * Freedman.uPar) C_ord
  Mc := ceilM H (1 + Freedman.ehPar) 2
  Do := ordSep H c_o
  Dc := clrSep H (1 / 2)

/-- Exponent room between `t^{-1.03}` and `t^{-(1+e_h)}`. -/
def metExp : ℝ := 103 / 100 - (1 + Freedman.ehPar)

lemma metExp_pos : 0 < metExp := by unfold metExp Freedman.ehPar; norm_num

/-- Total additive cost constant. -/
def addConst (q C_ord : ℝ) : ℝ := 4 * geoClassK q * (C_ord + 2)

/-- Clock threshold for `InstallNumerics`: the geometry threshold and the `C_met` term. -/
def installThresh (q C_g C_ord c_o C_met : ℝ) : ℝ :=
  min (geoClockThresh q C_g C_ord c_o 2 (1 / 2)) ((C_met / addConst q C_ord) ^ (1 / metExp))

lemma addConst_pos {q C_ord : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hCo : 1 ≤ C_ord) :
    0 < addConst q C_ord := by
  have := geoClassK_pos hq0 hq1
  unfold addConst
  have : 0 < C_ord + 2 := by linarith
  positivity

lemma installThresh_pos {q C_g C_ord c_o C_met : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hCg : 0 ≤ C_g)
    (hCo : 1 ≤ C_ord) (hco : 0 < c_o) (hCm : 0 < C_met) : 0 < installThresh q C_g C_ord c_o C_met :=
  lt_min (geoClockThresh_pos hq0 hq1 hCg hCo hco (by norm_num) (by norm_num))
    (Real.rpow_pos_of_pos (div_pos hCm (addConst_pos hq0 hq1 hCo)) _)

lemma clock_antitone (H : HorizonConfig P) {i j : ℕ} (hij : i ≤ j) : H.clock j ≤ H.clock i := by
  rw [clock_eq_mul H i, clock_eq_mul H j]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one P.hq0.le P.hq_lt1.le hij) (H.clock_pos 0).le

lemma ceilM_mono (H : HorizonConfig P) {β C : ℝ} (hβ : 0 < β) (hC : 0 ≤ C) {i j : ℕ} (hij : i ≤ j) :
    ceilM H β C i ≤ ceilM H β C j :=
  Nat.ceil_le_ceil (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_nonpos (H.clock_pos j) (clock_antitone H hij) (by linarith)) hC)

lemma one_le_ceilM (H : HorizonConfig P) {β C : ℝ} (hβ : 0 < β) (hC : 1 ≤ C) (j : ℕ) :
    1 ≤ ceilM H β C j :=
  Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (by
    have := one_le_clock_rpow_neg H hβ j
    nlinarith)).ne'

/-- Sum of the sizes of one class through stage `k`. -/
lemma class_sum_through (H : HorizonConfig P) {β C : ℝ} (hβ : 0 < β) (hC : 1 ≤ C) (S : Finset ℕ)
    (k : ℕ) (hS : ∀ j ∈ S, j ≤ k) :
    ∑ j ∈ S, (ceilM H β C j : ℝ) ≤ 2 / (1 - P.q ^ β) * (2 * (C * (H.clock k) ^ (-β))) := by
  have h := ceilM_class_sum (H := H) hβ hC S (ceilM H β C k)
  rw [Finset.filter_true_of_mem fun j hj => ceilM_mono H hβ (by linarith) (hS j hj)] at h
  exact h.trans (mul_le_mul_of_nonneg_left (ceilM_le_two_mul hβ hC k) (classConst_pos P hβ).le)

/-- Separations are at most the torus side. -/
lemma sep_le_side (H : HorizonConfig P) {c x : ℝ} (hc1 : c ≤ 1) (hx : x ≤ 20) {j : ℕ}
    (hj : j ≤ H.m) : c * (H.clock j) ^ (-x) ≤ H.L := by
  have h1 : (H.clock j) ^ (-x) ≤ (H.clock j) ^ (-(20 : ℝ)) := clock_rpow_neg_mono H hx j
  have h2 : (H.clock j) ^ (-(20 : ℝ)) ≤ (H.clock H.m) ^ (-(20 : ℝ)) :=
    Real.rpow_le_rpow_of_nonpos (H.clock_pos _) (clock_antitone H hj) (by norm_num)
  have h3 : (H.clock H.m) ^ (-(20 : ℝ)) ≤ H.L := H.hL_ge_tm20
  have h4 : 0 ≤ (H.clock j) ^ (-x) := Real.rpow_nonneg (H.clock_pos j).le _
  have h5 : c * (H.clock j) ^ (-x) ≤ 1 * (H.clock j) ^ (-x) := mul_le_mul_of_nonneg_right hc1 h4
  linarith

/-- For every stage there is an `n` above the two cut thresholds. -/
lemma exists_cap_index (H : HorizonConfig P) {c₁ c₂ β₁ β₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂) (k : ℕ) :
    ∃ n : ℕ, 1 ≤ n ∧ (∀ j, j < k + 1 → (c₁ / (n : ℝ)) ^ (1 / β₁) < H.clock j) ∧
      (∀ j, j < k + 1 → (c₂ / (n : ℝ)) ^ (1 / β₂) < H.clock j) := by
  have hck := H.clock_pos k
  obtain ⟨n, hn⟩ := exists_nat_gt (max 1 (max (c₁ / (H.clock k) ^ β₁) (c₂ / (H.clock k) ^ β₂)))
  have hn1 : (1 : ℝ) < n := (le_max_left _ _).trans_lt hn
  have hn0 : (0 : ℝ) < n := by linarith
  have key : ∀ c β : ℝ, 0 < c → 0 < β → c / (H.clock k) ^ β < n →
      ∀ j, j < k + 1 → (c / (n : ℝ)) ^ (1 / β) < H.clock j := by
    intro c β hc hβ h j hj
    have hp : 0 < (H.clock k) ^ β := Real.rpow_pos_of_pos hck _
    have h1 : c / (n : ℝ) < (H.clock k) ^ β := by
      rw [div_lt_iff₀ hn0]
      rw [div_lt_iff₀ hp] at h
      linarith
    have h2 := Real.rpow_lt_rpow (by positivity) h1 (by positivity : 0 < 1 / β)
    rw [← Real.rpow_mul hck.le, mul_one_div_cancel hβ.ne', Real.rpow_one] at h2
    exact h2.trans_le (clock_antitone H (by omega))
  exact ⟨n, by exact_mod_cast hn1.le,
    key c₁ β₁ hc₁ hβ₁ (((le_max_left _ _).trans (le_max_right _ _)).trans_lt hn),
    key c₂ β₂ hc₂ hβ₂ (((le_max_right _ _).trans (le_max_right _ _)).trans_lt hn)⟩

/-- **`InstallNumerics` below the clock threshold.** -/
theorem installNumerics_std {C_g C_ord c_o : ℝ} (hCo : 1 ≤ C_ord) (hco : 0 < c_o) (hco1 : c_o ≤ 1)
    (hsmall : H.clock 0 ≤ installThresh P.q C_g C_ord c_o P.C_met) :
    InstallNumerics P H (stdScales H C_ord c_o) := by
  have hu := three_u_pos
  have he := one_eh_pos
  have hδc := seven_eh_pos
  have hK := geoClassK_pos P.hq0 P.hq_lt1
  have hKeq : geoClassK P.q = classConstOrd P + classConstClr P := rfl
  have hKo := classConst_ge_two P hu
  have hKc := classConst_ge_two P he
  have hK4 : 4 ≤ geoClassK P.q := by rw [hKeq]; unfold classConstOrd classConstClr; linarith
  have hthr := hsmall.trans (min_le_left _ _)
  obtain ⟨h1, h2⟩ := class_small H hK hCo hco hu
    (hthr.trans ((min_le_right _ _).trans (min_le_left _ _)))
  obtain ⟨h3, h4⟩ := class_small H hK (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (0 : ℝ) < 1 / 2) hδc
    (hthr.trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hord_eq : ∀ j, ordSep H c_o j =
      c_o * (H.clock j) ^ (-(3 * Freedman.uPar + 3 * Freedman.uPar)) := by
    intro j; unfold ordSep; congr 2; ring
  have hclr_eq : ∀ j, clrSep H (1 / 2) j =
      1 / 2 * (H.clock j) ^ (-((1 + Freedman.ehPar) + (7 - Freedman.ehPar))) := by
    intro j; unfold clrSep; congr 2; ring
  have hBo : ∀ j, 12 * geoClassK P.q * (ceilM H (3 * Freedman.uPar) C_ord j : ℝ) ≤ ordSep H c_o j :=
    fun j => by rw [hord_eq]; exact sep_of_small hu hu hCo hco hK h1 j
  have hBc : ∀ j, 12 * geoClassK P.q * (ceilM H (1 + Freedman.ehPar) 2 j : ℝ) ≤ clrSep H (1 / 2) j :=
    fun j => by rw [hclr_eq]; exact sep_of_small he hδc (by norm_num) (by norm_num) hK h3 j
  have hDo : ∀ j, 0 < ordSep H c_o j := fun j => mul_pos hco (Real.rpow_pos_of_pos (H.clock_pos j) _)
  have hDc : ∀ j, 0 < clrSep H (1 / 2) j :=
    fun j => mul_pos (by norm_num) (Real.rpow_pos_of_pos (H.clock_pos j) _)
  have hslope : ∑ j ∈ ordStages H, 6 * (ceilM H (3 * Freedman.uPar) C_ord j : ℝ) / ordSep H c_o j +
      ∑ j ∈ clrStages H, 6 * (ceilM H (1 + Freedman.ehPar) 2 j : ℝ) / clrSep H (1 / 2) j ≤ 1 / 2 := by
    have g1 := slope_sum_le (H := H) hu hu hCo hco (ordStages H)
    have g2 := slope_sum_le (H := H) he hδc (by norm_num : (1 : ℝ) ≤ 2)
      (by norm_num : (0 : ℝ) < 1 / 2) (clrStages H)
    have g3 := clock_rpow_sum_le (H := H) hu (ordStages H) H.m (fun j hj => (Finset.mem_Icc.mp hj).2)
    have g4 := clock_rpow_sum_le (H := H) hδc (clrStages H) H.J_clear
      (fun j hj => (Finset.mem_Icc.mp hj).2)
    simp only [← hord_eq, ← hclr_eq] at g1 g2
    have g5 := mul_le_mul_of_nonneg_left g3 (by positivity : 0 ≤ 12 * C_ord / c_o)
    have g6 := mul_le_mul_of_nonneg_left g4 (by norm_num : (0 : ℝ) ≤ 12 * 2 / (1 / 2))
    linarith
  have hnum := retainedFamilyNumerics_concrete (H := H) hCo (by norm_num : (1 : ℝ) ≤ 2)
    (Do := ordSep H c_o) (Dc := clrSep H (1 / 2)) (fun j _ => hDo j) (fun j _ => hDc j)
    (fun j _ => hBo j) (fun j _ => hBc j) hslope
  have hc1 : 0 < 16 * (classConstOrd P + classConstClr P) * C_ord := by rw [← hKeq]; positivity
  have hc2 : 0 < 16 * (classConstOrd P + classConstClr P) * 2 := by rw [← hKeq]; positivity
  have hge48 : ∀ {M : ℕ} {D : ℝ}, 1 ≤ M → 12 * geoClassK P.q * (M : ℝ) ≤ D → 48 ≤ D := by
    intro M D hM h
    have hM' : (1 : ℝ) ≤ M := by exact_mod_cast hM
    nlinarith
  have hL0 : (0 : ℝ) ≤ H.L := Nat.cast_nonneg _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro k _ ⟨b, j⟩ _
    cases b
    · exact hge48 (one_le_ceilM H hu hCo j) (hBo j)
    · exact hge48 (one_le_ceilM H he (by norm_num) j) (hBc j)
  · rintro k _ ⟨b, j⟩ hf
    rw [outIndex, mem_famIndex] at hf
    cases b
    · have hj : j ≤ H.m := by simpa using (hf.resolve_right (by simp)).2.2.2
      have h := sep_le_side H hco1 (x := 6 * Freedman.uPar)
        (by unfold Freedman.uPar; norm_num) hj
      change ordSep H c_o j ≤ _
      unfold ordSep; linarith
    · have hj : j ≤ H.J_clear := by simpa using (hf.resolve_left (by simp)).2.2.2
      have h := sep_le_side H (by norm_num : (1 / 2 : ℝ) ≤ 1) (x := 8) (by norm_num)
        (hj.trans H.hJ_le)
      change clrSep H (1 / 2) j ≤ _
      unfold clrSep; linarith
  · intro k _
    obtain ⟨n, hn, ha, hb⟩ := exists_cap_index H hc1 hc2 hu he k
    exact (hnum n (k + 1) (k + 1) hn ha hb).2.1
  · intro k _
    obtain ⟨n, hn, ha, hb⟩ := exists_cap_index H hc1 hc2 hu he k
    exact (hnum n (k + 1) (k + 1) hn ha hb).2.2.1
  · intro k _
    obtain ⟨n, hn, ha, hb⟩ := exists_cap_index H hc1 hc2 hu he k
    exact (hnum n (k + 1) (k + 1) hn ha hb).2.2.2.1
  · intro k _
    have hsum := sum_retained_le (H := H) (k + 1) (k + 1)
      (fun f => 2 * ((stdScales H C_ord c_o).M f : ℝ)) (fun _ _ => by positivity)
      (fun _ _ => by positivity) (fun f => f.2 ≤ k)
    rw [Finset.filter_true_of_mem (fun f hf => by
      rw [mem_famIndex] at hf; rcases hf with h | h <;> omega)] at hsum
    refine hsum.trans ?_
    rw [← Finset.mul_sum, ← Finset.mul_sum]
    have s1 := class_sum_through H hu hCo ((ordStages H).filter fun j => j ≤ k) k
      (fun j hj => (Finset.mem_filter.mp hj).2)
    have s2 := class_sum_through H he (by norm_num : (1 : ℝ) ≤ 2)
      ((clrStages H).filter fun j => j ≤ k) k (fun j hj => (Finset.mem_filter.mp hj).2)
    set T := (H.clock k) ^ (-(1 + Freedman.ehPar)) with hT
    have hT0 : 0 < T := Real.rpow_pos_of_pos (H.clock_pos k) _
    have hTu : (H.clock k) ^ (-(3 * Freedman.uPar)) ≤ T :=
      clock_rpow_neg_mono H (by unfold Freedman.uPar Freedman.ehPar; norm_num) k
    have hTu0 : 0 ≤ (H.clock k) ^ (-(3 * Freedman.uPar)) := Real.rpow_nonneg (H.clock_pos k).le _
    have e1 : ∑ j ∈ (ordStages H).filter (fun j => j ≤ k), ((stdScales H C_ord c_o).M (false, j) : ℝ) ≤
        geoClassK P.q * (2 * (C_ord * T)) := by
      refine s1.trans (mul_le_mul (by rw [hKeq]; unfold classConstOrd classConstClr; linarith) ?_
        (by positivity) hK.le)
      have := mul_le_mul_of_nonneg_left hTu (by linarith : (0 : ℝ) ≤ C_ord)
      linarith
    have e2 : ∑ j ∈ (clrStages H).filter (fun j => j ≤ k), ((stdScales H C_ord c_o).M (true, j) : ℝ) ≤
        geoClassK P.q * (2 * (2 * T)) := by
      refine s2.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
      rw [hKeq]; unfold classConstOrd classConstClr; linarith
    have hadd := addConst_pos P.hq0 P.hq_lt1 hCo
    have hsm := clock_rpow_le_of_le_rpow H (div_pos P.hCmet_pos hadd) metExp_pos
      (hsmall.trans (min_le_right _ _))
    have hsmk : addConst P.q C_ord * (H.clock k) ^ metExp ≤ P.C_met := by
      have := (clock_rpow_le_zero H metExp_pos k).trans hsm
      rw [le_div_iff₀ hadd] at this
      linarith
    have hsplit : (H.clock k) ^ metExp * (H.clock k) ^ (-(103 / 100 : ℝ)) = T := by
      rw [hT, ← Real.rpow_add (H.clock_pos k)]; congr 1; unfold metExp; ring
    have hfin := mul_le_mul_of_nonneg_right hsmk
      (Real.rpow_nonneg (H.clock_pos k).le (-(103 / 100 : ℝ)))
    rw [mul_assoc, hsplit] at hfin
    refine le_trans ?_ hfin
    unfold addConst
    calc _ ≤ 2 * (geoClassK P.q * (2 * (C_ord * T))) + 2 * (geoClassK P.q * (2 * (2 * T))) := by
          linarith
      _ = _ := by ring

end

end Anderson3D.GapCLegal
