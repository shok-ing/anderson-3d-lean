import Anderson3D.GapCFamilyNumerics
import Anderson3D.GapCNumerics
import Mathlib.Algebra.Order.Field.GeomSum

/-!
# Part C: concrete class sums and caps for the nominal sizes

For nominal sizes `ceilM β C j = ⌈C t_j^{-β}⌉` (`C ≥ 1`, `β > 0`) — ordinary groups `β = 3u`,
clearing groups `β = 1 + e_h` (`M = 3t^{-1-e_h}`) — we prove

* `class_sum_geometric`: an abstract geometric class-sum bound;
* `ceilM_class_sum`: `∑_{j : M_j ≤ X} M_j ≤ 2/(1 - q^β) · X` ("the sum of earlier additive costs at
  size `M` is at most `C M`");
* `ceilM_cap`: the threshold `(c/n)^{1/β} < t_j` gives `M_j ≤ 2 C n / c`;
* `retainedFamilyNumerics_concrete`: `RetainedFamilyNumerics` for these sizes with the explicit
  cut constants `c_ord_cut = 16 (C_o + C_c) C_ord`, `c_clr_cut = 16 (C_o + C_c) C_clr`, leaving
  only the separation and slope inequalities (the "sufficiently small `σ`" inputs) as hypotheses.
-/

namespace Anderson3D.GapC

open scoped BigOperators
open Anderson3D Anderson3D.StageState Anderson3D.Multiscale AndersonTools

noncomputable section

/-- **Abstract geometric class sum.** -/
theorem class_sum_geometric (S : Finset ℕ) (x : ℕ → ℕ) {A ρ : ℝ} (hA : 0 ≤ A) (hρ0 : 0 ≤ ρ)
    (hρ1 : ρ < 1) (hgeo : ∀ i ∈ S, ∀ j ∈ S, i ≤ j → (x i : ℝ) ≤ A * ρ ^ (j - i) * x j) (X : ℕ) :
    ∑ j ∈ S.filter (fun j => x j ≤ X), (x j : ℝ) ≤ A / (1 - ρ) * X := by
  set T := S.filter (fun j => x j ≤ X) with hT
  have hden : 0 < 1 - ρ := by linarith
  rcases T.eq_empty_or_nonempty with hTe | hTne
  · rw [hTe, Finset.sum_empty]; positivity
  · set J := T.max' hTne
    have hJT : J ∈ T := Finset.max'_mem T hTne
    obtain ⟨hJS, hJX⟩ := Finset.mem_filter.mp hJT
    have hjJ : ∀ j ∈ T, j ≤ J := fun j hj => Finset.le_max' T j hj
    have hterm : ∀ j ∈ T, (x j : ℝ) ≤ A * X * ρ ^ (J - j) := by
      intro j hj
      have h1 := hgeo j (Finset.mem_filter.mp hj).1 J hJS (hjJ j hj)
      have h2 : (x J : ℝ) ≤ X := by exact_mod_cast hJX
      have h3 : 0 ≤ A * ρ ^ (J - j) := by positivity
      calc (x j : ℝ) ≤ A * ρ ^ (J - j) * x J := h1
        _ ≤ A * ρ ^ (J - j) * X := mul_le_mul_of_nonneg_left h2 h3
        _ = A * X * ρ ^ (J - j) := by ring
    have hsum1 : ∑ j ∈ T, (x j : ℝ) ≤ ∑ j ∈ T, A * X * ρ ^ (J - j) := Finset.sum_le_sum hterm
    have hsub : T ⊆ Finset.range (J + 1) :=
      fun j hj => Finset.mem_range.mpr (Nat.lt_succ_of_le (hjJ j hj))
    have hsum2 : ∑ j ∈ T, ρ ^ (J - j) ≤ ∑ j ∈ Finset.range (J + 1), ρ ^ (J - j) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun j _ _ => by positivity)
    have hrefl : ∑ j ∈ Finset.range (J + 1), ρ ^ (J - j) = ∑ i ∈ Finset.range (J + 1), ρ ^ i := by
      have := Finset.sum_range_reflect (fun i => ρ ^ i) (J + 1)
      simpa using this
    have hgeom : ∑ i ∈ Finset.range (J + 1), ρ ^ i ≤ 1 / (1 - ρ) := by
      have := geom_sum_Ico_le_of_lt_one (m := 0) (n := J + 1) hρ0 hρ1
      simpa using this
    rw [← Finset.mul_sum] at hsum1
    have hAX : 0 ≤ A * X := by positivity
    calc ∑ j ∈ T, (x j : ℝ) ≤ A * X * ∑ j ∈ T, ρ ^ (J - j) := hsum1
      _ ≤ A * X * (1 / (1 - ρ)) :=
          mul_le_mul_of_nonneg_left (hsum2.trans (hrefl ▸ hgeom)) hAX
      _ = A / (1 - ρ) * X := by field_simp

variable {P : ScaleParams} {H : HorizonConfig P}

/-- Nominal size `⌈C t_j^{-β}⌉`. -/
def ceilM (H : HorizonConfig P) (β C : ℝ) (j : ℕ) : ℕ := Nat.ceil (C * (H.clock j) ^ (-β))

lemma clock_rpow_neg_shift (H : HorizonConfig P) (β : ℝ) (i : ℕ) :
    ∀ d : ℕ, (H.clock i) ^ (-β) = (P.q ^ β) ^ d * (H.clock (i + d)) ^ (-β)
  | 0 => by simp
  | d + 1 => by
    rw [clock_rpow_neg_shift H β i d, clock_succ_rpow_neg P H (β := β) (i + d), pow_succ,
      show i + (d + 1) = i + d + 1 by omega]
    ring

lemma one_le_clock_rpow_neg (H : HorizonConfig P) {β : ℝ} (hβ : 0 < β) (j : ℕ) :
    1 ≤ (H.clock j) ^ (-β) :=
  Real.one_le_rpow_of_pos_of_le_one_of_nonpos (H.clock_pos j) (H.clock_le_one j) (by linarith)

lemma ceilM_le_two_mul {β C : ℝ} (hβ : 0 < β) (hC : 1 ≤ C) (j : ℕ) :
    (ceilM H β C j : ℝ) ≤ 2 * (C * (H.clock j) ^ (-β)) := by
  have h1 := one_le_clock_rpow_neg H hβ j
  have ha : 1 ≤ C * (H.clock j) ^ (-β) := by nlinarith
  have := Nat.ceil_lt_add_one (by linarith : (0 : ℝ) ≤ C * (H.clock j) ^ (-β))
  unfold ceilM
  linarith

lemma ceilM_geo {β C : ℝ} (hβ : 0 < β) (hC : 1 ≤ C) (i j : ℕ) (hij : i ≤ j) :
    (ceilM H β C i : ℝ) ≤ 2 * (P.q ^ β) ^ (j - i) * ceilM H β C j := by
  have hshift := clock_rpow_neg_shift H β i (j - i)
  rw [show i + (j - i) = j by omega] at hshift
  have h1 := ceilM_le_two_mul (H := H) hβ hC i
  have h2 : C * (H.clock j) ^ (-β) ≤ (ceilM H β C j : ℝ) := Nat.le_ceil _
  have hρ : 0 ≤ (P.q ^ β) ^ (j - i) := pow_nonneg (Real.rpow_nonneg P.hq0.le _) _
  calc (ceilM H β C i : ℝ) ≤ 2 * (C * (H.clock i) ^ (-β)) := h1
    _ = 2 * (P.q ^ β) ^ (j - i) * (C * (H.clock j) ^ (-β)) := by rw [hshift]; ring
    _ ≤ 2 * (P.q ^ β) ^ (j - i) * ceilM H β C j :=
        mul_le_mul_of_nonneg_left h2 (by positivity)

/-- **Class sum for the nominal sizes.** -/
theorem ceilM_class_sum {β C : ℝ} (hβ : 0 < β) (hC : 1 ≤ C) (S : Finset ℕ) (X : ℕ) :
    ∑ j ∈ S.filter (fun j => ceilM H β C j ≤ X), (ceilM H β C j : ℝ) ≤
      2 / (1 - P.q ^ β) * X :=
  class_sum_geometric S (ceilM H β C) (by norm_num) (Real.rpow_nonneg P.hq0.le _)
    (Real.rpow_lt_one P.hq0.le P.hq_lt1 hβ) (fun i _ j _ hij => ceilM_geo hβ hC i j hij) X

/-- **Cap from the threshold.** -/
theorem ceilM_cap {β C c : ℝ} (hβ : 0 < β) (hC : 1 ≤ C) (hc : 0 < c) {n : ℕ} (hn : 1 ≤ n)
    {j : ℕ} (hj : (c / (n : ℝ)) ^ (1 / β) < H.clock j) :
    (ceilM H β C j : ℝ) ≤ 2 * C * n / c := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hcn : 0 < c / (n : ℝ) := div_pos hc hn'
  have hpos : 0 < (c / (n : ℝ)) ^ (1 / β) := Real.rpow_pos_of_pos hcn _
  have hlt := Real.rpow_lt_rpow_of_neg hpos hj (by linarith : -β < 0)
  have heq : ((c / (n : ℝ)) ^ (1 / β)) ^ (-β) = (n : ℝ) / c := by
    rw [← Real.rpow_mul hcn.le, show 1 / β * -β = -1 by field_simp, Real.rpow_neg_one, inv_div]
  rw [heq] at hlt
  have h1 := ceilM_le_two_mul (H := H) hβ hC j
  have h2 : 2 * (C * (H.clock j) ^ (-β)) ≤ 2 * (C * ((n : ℝ) / c)) := by
    have : 0 ≤ C := by linarith
    nlinarith
  calc (ceilM H β C j : ℝ) ≤ 2 * (C * ((n : ℝ) / c)) := h1.trans h2
    _ = 2 * C * n / c := by ring

/-- Class constants `2 / (1 - q^β)` for ordinary (`β = 3u`) and clearing (`β = 1 + e_h`) sizes. -/
def classConstOrd (P : ScaleParams) : ℝ := 2 / (1 - P.q ^ (3 * Freedman.uPar))
def classConstClr (P : ScaleParams) : ℝ := 2 / (1 - P.q ^ (1 + Freedman.ehPar))

lemma classConst_pos (P : ScaleParams) {β : ℝ} (hβ : 0 < β) : 0 < 2 / (1 - P.q ^ β) := by
  have := Real.rpow_lt_one P.hq0.le P.hq_lt1 hβ
  exact div_pos (by norm_num) (by linarith)

lemma classConst_ge_two (P : ScaleParams) {β : ℝ} (hβ : 0 < β) : 2 ≤ 2 / (1 - P.q ^ β) := by
  have h1 := Real.rpow_lt_one P.hq0.le P.hq_lt1 hβ
  have h0 := Real.rpow_nonneg P.hq0.le β
  rw [le_div_iff₀ (by linarith)]
  nlinarith

/-- **Concrete retained-family numerics.** Sizes `Mo = ⌈C_ord t^{-3u}⌉`, `Mc = ⌈C_clr t^{-1-e_h}⌉`;
cut constants `16 (C_o + C_c) C_ord`, `16 (C_o + C_c) C_clr`. The remaining hypotheses are the
separation (`12 (C_o+C_c) M ≤ D`) and slope (`∑ 6M/D ≤ 1/2`) inequalities. -/
theorem retainedFamilyNumerics_concrete {C_ord C_clr : ℝ} (hCo : 1 ≤ C_ord) (hCc : 1 ≤ C_clr)
    {Do Dc : ℕ → ℝ}
    (hDo : ∀ j ∈ ordStages H, 0 < Do j) (hDc : ∀ j ∈ clrStages H, 0 < Dc j)
    (hBo : ∀ j ∈ ordStages H, 12 * (classConstOrd P + classConstClr P) *
      (ceilM H (3 * Freedman.uPar) C_ord j : ℝ) ≤ Do j)
    (hBc : ∀ j ∈ clrStages H, 12 * (classConstOrd P + classConstClr P) *
      (ceilM H (1 + Freedman.ehPar) C_clr j : ℝ) ≤ Dc j)
    (hslope : ∑ j ∈ ordStages H, 6 * (ceilM H (3 * Freedman.uPar) C_ord j : ℝ) / Do j +
      ∑ j ∈ clrStages H, 6 * (ceilM H (1 + Freedman.ehPar) C_clr j : ℝ) / Dc j ≤ 1 / 2) :
    RetainedFamilyNumerics P H (ceilM H (3 * Freedman.uPar) C_ord)
      (ceilM H (1 + Freedman.ehPar) C_clr) Do Dc
      (16 * (classConstOrd P + classConstClr P) * C_ord)
      (16 * (classConstOrd P + classConstClr P) * C_clr) := by
  have hu : 0 < 3 * Freedman.uPar := by have := Freedman.uPar_pos; linarith
  have he : 0 < 1 + Freedman.ehPar := by have := Freedman.ehPar_pos; linarith
  have hKo := classConst_ge_two P hu
  have hKc := classConst_ge_two P he
  set K := classConstOrd P + classConstClr P with hK
  have hK2 : 4 ≤ K := by rw [hK]; unfold classConstOrd classConstClr; linarith
  refine retainedFamilyNumerics_of_classes (C_o := classConstOrd P) (C_c := classConstClr P)
    (by linarith) (fun X => ceilM_class_sum hu hCo _ X) (fun X => ceilM_class_sum he hCc _ X)
    hDo hDc hBo hBc hslope ?_
  intro n k₁ k₂ hn hk₁ hk₂
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  refine ⟨fun j _ hj => ?_, fun j _ hj => ?_⟩
  · have hc : 0 < 16 * K * C_ord := by positivity
    have hcap := ceilM_cap (H := H) hu hCo hc hn (j := j) (by
      have := hk₁ j hj
      simpa [one_div] using this)
    have : 2 * C_ord * n / (16 * K * C_ord) = n / (8 * K) := by field_simp; ring
    rw [this] at hcap
    have hK0 : 0 < 8 * K := by positivity
    calc 8 * K * (ceilM H (3 * Freedman.uPar) C_ord j : ℝ) ≤ 8 * K * (n / (8 * K)) :=
          mul_le_mul_of_nonneg_left hcap hK0.le
      _ = n := by field_simp
  · have hc : 0 < 16 * K * C_clr := by positivity
    have hcap := ceilM_cap (H := H) he hCc hc hn (j := j) (by
      have := hk₂ j hj
      simpa [one_div] using this)
    have : 2 * C_clr * n / (16 * K * C_clr) = n / (8 * K) := by field_simp; ring
    rw [this] at hcap
    have hK0 : 0 < 8 * K := by positivity
    calc 8 * K * (ceilM H (1 + Freedman.ehPar) C_clr j : ℝ) ≤ 8 * K * (n / (8 * K)) :=
          mul_le_mul_of_nonneg_left hcap hK0.le
      _ = n := by field_simp

end

end Anderson3D.GapC
