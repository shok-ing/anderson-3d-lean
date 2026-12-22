import Anderson3D.GapAReset2Power
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Row sums and the tilted cap for the reset, at stage level

* `matF_pVec_le`, `matF_row_le`, `matQ_pVec_le`: the Ward row-sum estimate (3), explicit.
* `matB_pow_head_le`: bounded powers of `B` in both norms.
* `far_const_le`, `exp_sum_le`: scalar bounds.
* `stage_tilted_cap`: `‖D_x B D_x⁻¹‖ ≤ (1 + ρ)/2` for the tilt `exp(t³ dist(x, ·))`, from the shifted
  cap, the collapsed metric bound and explicit smallness of `t`.
-/

namespace Anderson3D.GapAReset2

open Anderson3D Anderson3D.StageState Anderson3D.SweepReset
open Anderson3D.ResetGeom Anderson3D.ResetGeom.ResetParams
open AndersonTools
open scoped Matrix

noncomputable section

/-! ## 1. Row sums -/

/-- Lower bound of `p`. -/
def pLo (c_r M_A : ℝ) : ℝ := c_r / (M_A + 1)
/-- Upper bound of `p`. -/
def pHi (A_min M_r : ℝ) : ℝ := M_r / A_min
/-- The `O(t)` constant of the Ward row-sum estimate. -/
def wardC (A_min M_G M_A M_r : ℝ) : ℝ :=
  (M_r ^ 2 + (2 + M_A * M_G) ^ 2) * pHi A_min M_r + M_A * M_G ^ 2 * M_r
/-- Row-sum bound of `F`. -/
def rowC (c_r A_min M_G M_A M_r : ℝ) : ℝ :=
  (pHi A_min M_r + 2 + wardC A_min M_G M_A M_r) / pLo c_r M_A

section General

variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω]

lemma pLo_pos {c_r M_A : ℝ} (hcr : 0 < c_r) (hMA : 0 ≤ M_A) : 0 < pLo c_r M_A := by
  unfold pLo; positivity

lemma pHi_nonneg {A_min M_r : ℝ} (hAmin : 0 < A_min) (hMr : 0 ≤ M_r) : 0 ≤ pHi A_min M_r := by
  unfold pHi; positivity

lemma wardC_nonneg {A_min M_G M_A M_r : ℝ} (hAmin : 0 < A_min) (hMA : 0 ≤ M_A) (hMr : 0 ≤ M_r) :
    0 ≤ wardC A_min M_G M_A M_r := by
  have := pHi_nonneg hAmin hMr
  unfold wardC; positivity

lemma rowC_nonneg {c_r A_min M_G M_A M_r : ℝ} (hcr : 0 < c_r) (hAmin : 0 < A_min) (hMA : 0 ≤ M_A)
    (hMr : 0 ≤ M_r) : 0 ≤ rowC c_r A_min M_G M_A M_r := by
  have h1 := pHi_nonneg hAmin hMr
  have h2 := wardC_nonneg (M_G := M_G) hAmin hMA hMr
  have h3 := pLo_pos hcr hMA
  unfold rowC; positivity

lemma pVec_bounds (P : ResetParams Ω) (r : Ω → ℂ) {c_r A_min M_A M_r : ℝ} (hcr : 0 < c_r)
    (hAmin : 0 < A_min) (hr : ∀ i, c_r ≤ (r i).im) (hA_lo : ∀ i, A_min ≤ ‖P.siteA r i‖)
    (hA_hi : ∀ i, ‖P.siteA r i‖ ≤ M_A) (hr_hi : ∀ i, ‖r i‖ ≤ M_r) (i : Ω) :
    pLo c_r M_A ≤ P.pVec r i ∧ P.pVec r i ≤ pHi A_min M_r := by
  have hA : 0 < ‖P.siteA r i‖ := lt_of_lt_of_le hAmin (hA_lo i)
  have him : (r i).im ≤ M_r := ((le_abs_self _).trans (Complex.abs_im_le_norm _)).trans (hr_hi i)
  unfold pLo pHi pVec
  exact ⟨div_le_div₀ (hcr.le.trans (hr i)) (hr i) hA (by linarith [hA_hi i]),
    div_le_div₀ ((hcr.le.trans (hr i)).trans him) him hAmin (hA_lo i)⟩

/-- **Estimate (3), explicit.** `(F p)_i ≤ p_i + ‖U‖ + t C`. -/
theorem matF_pVec_le (P : ResetParams Ω) (r : Ω → ℂ) {c_r A_min M_G M_A M_r : ℝ} (hcr : 0 < c_r)
    (hAmin : 0 < A_min) (hMG : 0 ≤ M_G) (hMA : 0 ≤ M_A) (hMr : 0 ≤ M_r) (hr : ∀ i, c_r ≤ (r i).im)
    (hA_lo : ∀ i, A_min ≤ ‖P.siteA r i‖) (hA_hi : ∀ i, ‖P.siteA r i‖ ≤ M_A)
    (hGdiag : ∀ i, ‖P.matG r i i‖ ≤ M_G) (hr_hi : ∀ i, ‖r i‖ ≤ M_r) (hU : ‖P.siteU r‖ ≤ 2) (i : Ω) :
    ∑ j : Ω, P.matF r i j * P.pVec r j ≤
      P.pVec r i + (‖P.siteU r‖ + P.t * wardC A_min M_G M_A M_r) := by
  have hPH := pHi_nonneg hAmin hMr
  have ht := P.ht
  have hA : ∀ i, P.siteA r i ≠ 0 := fun i => norm_pos_iff.1 (lt_of_lt_of_le hAmin (hA_lo i))
  have h := (abs_le.1 (P.matF_mul_pVec_approx r (fun i => lt_of_lt_of_le hcr (hr i)) hA i)).2
  have hUi : ‖P.siteU r i‖ ≤ ‖P.siteU r‖ := norm_le_pi_norm _ i
  obtain ⟨hp1, hp2⟩ := pVec_bounds P r hcr hAmin hr hA_lo hA_hi hr_hi i
  have hp0 : 0 ≤ P.pVec r i := (pLo_pos hcr hMA).le.trans hp1
  have him : (r i).im ≤ M_r := ((le_abs_self _).trans (Complex.abs_im_le_norm _)).trans (hr_hi i)
  have him0 : 0 ≤ (r i).im := hcr.le.trans (hr i)
  have hAG : ‖P.siteA r i‖ * ‖P.matG r i i‖ ≤ M_A * M_G :=
    mul_le_mul (hA_hi i) (hGdiag i) (norm_nonneg _) hMA
  have hW : ‖P.siteWdiag r i‖ ≤ 2 + M_A * M_G := by
    by_cases hc : P.isCoupled i = true
    · have : P.siteWdiag r i = P.siteU r i := by simp only [siteWdiag, hc, ↓reduceIte]
      rw [this]; linarith [mul_nonneg hMA hMG]
    · have : P.siteWdiag r i = P.siteA r i * P.matG r i i := by
        simp only [siteWdiag, siteA, hc, Bool.false_eq_true, ↓reduceIte]
      rw [this, norm_mul]; linarith
  have h1 : ‖r i‖ ^ 2 * P.pVec r i ≤ M_r ^ 2 * pHi A_min M_r :=
    mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (hr_hi i) 2) hp2 hp0 (by positivity)
  have h2 : ‖P.siteWdiag r i‖ ^ 2 * P.pVec r i ≤ (2 + M_A * M_G) ^ 2 * pHi A_min M_r :=
    mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hW 2) hp2 hp0 (by positivity)
  have h3 : ‖P.siteA r i‖ * ‖P.matG r i i‖ ^ 2 * (r i).im ≤ M_A * M_G ^ 2 * M_r :=
    mul_le_mul (mul_le_mul (hA_hi i) (pow_le_pow_left₀ (norm_nonneg _) (hGdiag i) 2)
      (by positivity) hMA) him him0 (by positivity)
  have h4 : P.t * (‖r i‖ ^ 2 * P.pVec r i + ‖P.siteWdiag r i‖ ^ 2 * P.pVec r i +
      ‖P.siteA r i‖ * ‖P.matG r i i‖ ^ 2 * (r i).im) ≤ P.t * wardC A_min M_G M_A M_r := by
    refine mul_le_mul_of_nonneg_left ?_ ht.le
    unfold wardC; linarith
  linarith

/-- Row sums of `F` are bounded. -/
theorem matF_row_le (P : ResetParams Ω) (r : Ω → ℂ) {c_r A_min M_G M_A M_r : ℝ} (hcr : 0 < c_r)
    (hAmin : 0 < A_min) (hMG : 0 ≤ M_G) (hMA : 0 ≤ M_A) (hMr : 0 ≤ M_r) (hr : ∀ i, c_r ≤ (r i).im)
    (hA_lo : ∀ i, A_min ≤ ‖P.siteA r i‖) (hA_hi : ∀ i, ‖P.siteA r i‖ ≤ M_A)
    (hGdiag : ∀ i, ‖P.matG r i i‖ ≤ M_G) (hr_hi : ∀ i, ‖r i‖ ≤ M_r) (hU : ‖P.siteU r‖ ≤ 2)
    (ht1 : P.t ≤ 1) (i : Ω) : ∑ j : Ω, P.matF r i j ≤ rowC c_r A_min M_G M_A M_r := by
  have h := matF_pVec_le P r hcr hAmin hMG hMA hMr hr hA_lo hA_hi hGdiag hr_hi hU i
  have hp := pLo_pos hcr hMA
  have hC := wardC_nonneg (M_G := M_G) hAmin hMA hMr
  have hb := pVec_bounds P r hcr hAmin hr hA_lo hA_hi hr_hi
  unfold rowC
  rw [le_div_iff₀ hp, Finset.sum_mul]
  calc ∑ j : Ω, P.matF r i j * pLo c_r M_A ≤ ∑ j : Ω, P.matF r i j * P.pVec r j :=
        Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hb j).1 (P.matF_nonneg r i j)
    _ ≤ _ := by
        have h5 : P.t * wardC A_min M_G M_A M_r ≤ 1 * wardC A_min M_G M_A M_r :=
          mul_le_mul_of_nonneg_right ht1 hC
        linarith [(hb i).2]

/-- `Q p ≤ (1 + ε) p` with `ε = (‖U‖ + t C) / p_min`. -/
theorem matQ_pVec_le (P : ResetParams Ω) (r : Ω → ℂ) {c_r A_min M_G M_A M_r : ℝ} (hcr : 0 < c_r)
    (hAmin : 0 < A_min) (hMG : 0 ≤ M_G) (hMA : 0 ≤ M_A) (hMr : 0 ≤ M_r) (hr : ∀ i, c_r ≤ (r i).im)
    (hA_lo : ∀ i, A_min ≤ ‖P.siteA r i‖) (hA_hi : ∀ i, ‖P.siteA r i‖ ≤ M_A)
    (hGdiag : ∀ i, ‖P.matG r i i‖ ≤ M_G) (hr_hi : ∀ i, ‖r i‖ ≤ M_r) (hU : ‖P.siteU r‖ ≤ 2) (i : Ω) :
    ∑ j : Ω, P.matQ r i j * P.pVec r j ≤
      (1 + (‖P.siteU r‖ + P.t * wardC A_min M_G M_A M_r) / pLo c_r M_A) * P.pVec r i := by
  have h := matF_pVec_le P r hcr hAmin hMG hMA hMr hr hA_lo hA_hi hGdiag hr_hi hU i
  have hp := pLo_pos hcr hMA
  have hC := wardC_nonneg (M_G := M_G) hAmin hMA hMr
  have hb := (pVec_bounds P r hcr hAmin hr hA_lo hA_hi hr_hi i).1
  have he : 0 ≤ ‖P.siteU r‖ + P.t * wardC A_min M_G M_A M_r :=
    add_nonneg (norm_nonneg _) (mul_nonneg P.ht.le hC)
  have hQ : ∑ j : Ω, P.matQ r i j * P.pVec r j =
      (1 / 2) * (P.pVec r i + ∑ j : Ω, P.matF r i j * P.pVec r j) := by
    have h1 : ∀ j, P.matQ r i j * P.pVec r j =
        (1 / 2) * ((if i = j then P.pVec r j else 0) + P.matF r i j * P.pVec r j) := fun j => by
      simp only [matQ, Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply, smul_eq_mul]
      split_ifs <;> ring
    simp only [h1]
    rw [← Finset.mul_sum, Finset.sum_add_distrib]; simp
  have h2 : ‖P.siteU r‖ + P.t * wardC A_min M_G M_A M_r ≤
      (‖P.siteU r‖ + P.t * wardC A_min M_G M_A M_r) / pLo c_r M_A * P.pVec r i := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hp]; exact mul_le_mul_of_nonneg_left hb he
  rw [hQ]; linarith

/-- **Bounded powers of `B`** in both norms, while `(‖U‖ + t C) k / p_min ≤ X`. -/
theorem matB_pow_head_le (P : ResetParams Ω) (r : Ω → ℂ) {c_r A_min M_G M_A M_r X : ℝ}
    (hcr : 0 < c_r) (hAmin : 0 < A_min) (hMG : 0 ≤ M_G) (hMA : 0 ≤ M_A) (hMr : 0 ≤ M_r)
    (hr : ∀ i, c_r ≤ (r i).im) (hA_lo : ∀ i, A_min ≤ ‖P.siteA r i‖)
    (hA_hi : ∀ i, ‖P.siteA r i‖ ≤ M_A) (hGdiag : ∀ i, ‖P.matG r i i‖ ≤ M_G)
    (hr_hi : ∀ i, ‖r i‖ ≤ M_r) (hU : ‖P.siteU r‖ ≤ 2) (k : ℕ)
    (hk : (‖P.siteU r‖ + P.t * wardC A_min M_G M_A M_r) / pLo c_r M_A * k ≤ X) (v : Ω → ℂ) :
    ‖(P.matB r) ^ k *ᵥ v‖ ≤ pHi A_min M_r / pLo c_r M_A * Real.exp X * ‖v‖ ∧
    weightedBPlus (P.matF r) P.t ((P.matB r) ^ k *ᵥ v) ≤
      pHi A_min M_r / pLo c_r M_A * Real.exp X * weightedBPlus (P.matF r) P.t v := by
  have hp := pLo_pos hcr hMA
  have hC := wardC_nonneg (M_G := M_G) hAmin hMA hMr
  have hH := pHi_nonneg hAmin hMr
  have hb := pVec_bounds P r hcr hAmin hr hA_lo hA_hi hr_hi
  let ε : ℝ := (‖P.siteU r‖ + P.t * wardC A_min M_G M_A M_r) / pLo c_r M_A
  have hε : 0 ≤ ε := div_nonneg (add_nonneg (norm_nonneg _) (mul_nonneg P.ht.le hC)) hp.le
  have h := P.matB_pow_linf_and_BPlus_le r (P.pVec r) hp (by linarith : (0 : ℝ) ≤ 1 + ε)
    (fun i => (hb i).1) (fun i => (hb i).2)
    (matQ_pVec_le P r hcr hAmin hMG hMA hMr hr hA_lo hA_hi hGdiag hr_hi hU) k v
  have hpow : (1 + ε) ^ k ≤ Real.exp X := by
    calc (1 + ε) ^ k ≤ (Real.exp ε) ^ k :=
          pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp ε]) k
      _ = Real.exp (ε * k) := by rw [← Real.exp_nat_mul]; congr 1; ring
      _ ≤ Real.exp X := Real.exp_le_exp.2 hk
  have hR : pHi A_min M_r / pLo c_r M_A * (1 + ε) ^ k ≤ pHi A_min M_r / pLo c_r M_A * Real.exp X :=
    mul_le_mul_of_nonneg_left hpow (div_nonneg hH hp.le)
  exact ⟨h.2.1.trans (mul_le_mul_of_nonneg_right hR (norm_nonneg _)),
    h.2.2.trans (mul_le_mul_of_nonneg_right hR (weightedBPlus_nonneg _ _ _))⟩

end General

/-! ## 2. Scalar bounds -/

lemma one_sub_exp_neg_ge {x : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1) : x / 2 ≤ 1 - Real.exp (-x) := by
  have h1 : Real.exp (-x) ≤ 1 / (1 + x) := by
    rw [Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (by linarith) (by linarith [Real.add_one_le_exp x])
  have h2 : 1 / (1 + x) ≤ 1 - x / 2 := by
    rw [div_le_iff₀ (by linarith)]; nlinarith
  linarith

lemma exp_sum_const_le {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) :
    (1 + 12 / c) ^ 3 / (1 - Real.exp (-(c / 2))) ≤ 8788 / c ^ 4 := by
  have h1 := one_sub_exp_neg_ge (x := c / 2) (by linarith) (by linarith)
  have h2 : 1 + 12 / c ≤ 13 / c := by
    rw [show (13 : ℝ) / c = 1 / c + 12 / c by ring]
    have : 1 ≤ 1 / c := by rw [le_div_iff₀ hc]; linarith
    linarith
  calc (1 + 12 / c) ^ 3 / (1 - Real.exp (-(c / 2))) ≤ (13 / c) ^ 3 / (c / 2 / 2) :=
        div_le_div₀ (by positivity) (pow_le_pow_left₀ (by positivity) h2 3) (by positivity) h1
    _ = 8788 / c ^ 4 := by field_simp; norm_num

/-- The exponential row sum of the tilt `exp(t³ dist)`. -/
lemma tilt_exp_sum_le {L : ℕ} [NeZero L] (S : Finset (Torus3D L)) {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1)
    (i : {x // x ∈ S}) :
    ∑ k : {x // x ∈ S}, Real.exp (-(t ^ 3 * (torusL1Dist L k.1 i.1 : ℝ))) ≤ 8788 / t ^ 12 := by
  have ht3 : 0 < t ^ 3 := by positivity
  calc ∑ k : {x // x ∈ S}, Real.exp (-(t ^ 3 * (torusL1Dist L k.1 i.1 : ℝ)))
      = ∑ k ∈ S, Real.exp (-(t ^ 3 * (torusL1Dist L i.1 k : ℝ))) := by
        rw [← Finset.sum_coe_sort S]
        exact Finset.sum_congr rfl fun k _ => by rw [torusL1Dist_comm]
    _ ≤ ∑ k : Torus3D L, Real.exp (-(t ^ 3 * (torusL1Dist L i.1 k : ℝ))) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          fun _ _ _ => (Real.exp_pos _).le
    _ ≤ _ := (sum_exp_neg_torusL1Dist_le i.1 ht3).trans
        (exp_sum_const_le ht3 (pow_le_one₀ ht.le ht1))
    _ = 8788 / t ^ 12 := by rw [← pow_mul]

/-- Constant of the far part of the weighted row sum. -/
def farC (C_K κ : ℝ) : ℝ := C_K * (42000000000 / κ ^ 9)

/-- The far part of the weighted row sum is `O(t)` after multiplication by the tilt `t³`. -/
lemma far_const_le {C_K κ t : ℝ} (hCK : 0 ≤ C_K) (hκ : 0 < κ) (ht : 0 < t)
    (hκt : κ * t ≤ 1) :
    t ^ 3 * (C_K / t * (4 / (κ * t)) * ((1 + 12 / (κ * t / 2)) ^ 3 /
      (1 - Real.exp (-(κ * t / 2 / 2))) *
        Real.exp (-((κ * t / 2 / 2) * (⌊(t ^ 2)⁻¹⌋₊ : ℝ))))) ≤ farC C_K κ * t := by
  have ha : 0 < κ * t := by positivity
  have h1 := exp_sum_const_le (c := κ * t / 2) (by linarith) (by linarith)
  have hfl : (t ^ 2)⁻¹ - 1 ≤ (⌊(t ^ 2)⁻¹⌋₊ : ℝ) := by linarith [Nat.lt_floor_add_one ((t ^ 2)⁻¹)]
  let y : ℝ := κ / (4 * t)
  have hy : 0 < y := by positivity
  have h2 : Real.exp (-((κ * t / 2 / 2) * (⌊(t ^ 2)⁻¹⌋₊ : ℝ))) ≤ 3 * Real.exp (-y) := by
    have h3 : -((κ * t / 2 / 2) * (⌊(t ^ 2)⁻¹⌋₊ : ℝ)) ≤ 1 + -y := by
      have h4 := mul_le_mul_of_nonneg_left hfl (by positivity : 0 ≤ κ * t / 2 / 2)
      have h5 : κ * t / 2 / 2 * ((t ^ 2)⁻¹ - 1) = y - κ * t / 4 := by
        simp only [y]; field_simp; ring
      linarith
    calc _ ≤ Real.exp (1 + -y) := Real.exp_le_exp.2 h3
      _ = Real.exp 1 * Real.exp (-y) := Real.exp_add _ _
      _ ≤ 3 * Real.exp (-y) := mul_le_mul_of_nonneg_right
          (by linarith [Real.exp_one_lt_three]) (Real.exp_pos _).le
  have h6 : Real.exp (-y) ≤ 24 / y ^ 4 := by
    have h7 := Real.pow_div_factorial_le_exp y hy.le 4
    rw [show ((Nat.factorial 4 : ℕ) : ℝ) = 24 by norm_num [Nat.factorial]] at h7
    rw [Real.exp_neg, ← one_div, div_le_div_iff₀ (Real.exp_pos _) (by positivity)]
    rw [div_le_iff₀ (by norm_num)] at h7; linarith
  calc _ ≤ t ^ 3 * (C_K / t * (4 / (κ * t)) * (8788 / (κ * t / 2) ^ 4 * (3 * (24 / y ^ 4)))) := by
        gcongr
        exact h2.trans (mul_le_mul_of_nonneg_left h6 (by norm_num))
    _ = C_K * (8788 * 4 * 16 * 72 * 256 / κ ^ 9) * t := by simp only [y]; field_simp; ring
    _ ≤ farC C_K κ * t := by
        unfold farC; gcongr; norm_num

/-! ## 3. The tilted cap at stage level -/

/-- Off-diagonal decay of `K` in the collapsed metric. -/
theorem stage_matK_decay {L : ℕ} [NeZero L] (hL : 3 ≤ L) (st : GlobalStageState L) (ht : 0 < st.t)
    (hℓ : ∀ i ∈ st.activeSet, 0 < (st.site i).ℓ) (hTT : IsUnit (termBlockReal st).det)
    {c_r A_min M_G M_A M_a M_r ρ : ℝ} (hc : ResetCoords st c_r A_min M_G M_A M_a M_r ρ)
    (hn2 : st.t * c_r ≤ 12) (i j : {x // x ∈ st.activeSet}) (hij : i ≠ j) :
    ‖(stageResetParams st ht hℓ hTT).matK (fun k => (st.site k.1).rExact) i j‖ ≤
      4 * M_A ^ 2 / c_r ^ 2 / st.t *
        Real.exp (-(st.t * c_r / 12 * collapsedDist L st.terminalSet i.1 j.1)) := by
  have hcr := hc.hcr
  have hbr := stage_schur_bridge hL st ht hℓ hTT (fun i hi => lt_of_lt_of_le hc.hcr (hc.hr_im i hi))
  have hG := (globalStageState_exp_active_tail hL st ht hcr hn2 hc.hr_im hbr.1 hbr.2.1 j.1).2 j.2 i.1 i.2
  rw [hbr.2.2.1 i j, collapsedDist_comm hL st.terminalSet j.1 i.1] at hG
  have hAi : ‖(stageResetParams st ht hℓ hTT).siteA (fun k => (st.site k.1).rExact) i‖ ≤ M_A := by
    rw [← hbr.2.2.2.1 i]; exact hc.hA_hi i.1 i.2
  have hAj : ‖(stageResetParams st ht hℓ hTT).siteA (fun k => (st.site k.1).rExact) j‖ ≤ M_A := by
    rw [← hbr.2.2.2.1 j]; exact hc.hA_hi j.1 j.2
  have hMA := hc.hMA
  have hPt : (stageResetParams st ht hℓ hTT).t = st.t := rfl
  simp only [matK, hij, ↓reduceIte]
  rw [norm_mul, norm_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, hPt,
    abs_of_pos ht]
  let e : ℝ := Real.exp (-(st.t * c_r / 24 * collapsedDist L st.terminalSet i.1 j.1))
  have he : e ^ 2 = Real.exp (-(st.t * c_r / 12 * collapsedDist L st.terminalSet i.1 j.1)) := by
    simp only [e]; rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  rw [← he]
  calc _ ≤ st.t * M_A * (2 / (st.t * c_r) * e) ^ 2 * M_A := by
        refine mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hAi ht.le)
          (pow_le_pow_left₀ (norm_nonneg _) hG 2) (by positivity) (by positivity)) hAj
          (norm_nonneg _) (by positivity)
    _ = 4 * M_A ^ 2 / c_r ^ 2 / st.t * e ^ 2 := by field_simp; ring

/-- **The tilted cap** `‖D_x B D_x⁻¹‖ ≤ (1 + ρ)/2` for the tilt `exp(t³ dist(x, ·))`. -/
theorem stage_tilted_cap {L : ℕ} [NeZero L] (hL : 3 ≤ L) (st : GlobalStageState L) (ht : 0 < st.t)
    (ht1 : st.t ≤ 1)
    (hℓ : ∀ i ∈ st.activeSet, 0 < (st.site i).ℓ) (hTT : IsUnit (termBlockReal st).det)
    {c_r A_min M_G M_A M_a M_r ρ C_met : ℝ} (hc : ResetCoords st c_r A_min M_G M_A M_a M_r ρ)
    (hU : ‖fun i : {x // x ∈ st.activeSet} => st.siteU i.1‖ ≤ 2)
    (hmet : ∀ x y : Torus3D L, (torusL1Dist L x y : ℝ) / 2 - C_met * st.t ^ (-(103 / 100 : ℝ)) ≤
      collapsedDist L st.terminalSet x y)
    (hn1 : C_met * st.t ^ (-(103 / 100 : ℝ)) ≤ (st.t ^ 2)⁻¹ / 4)
    (hn2 : st.t * c_r ≤ 12) (hn3 : c_r / 48 * st.t ≤ 1) (hn4 : st.t ^ 2 ≤ c_r / 192)
    (hn5 : st.t * (2 * rowC c_r A_min M_G M_A M_r + farC (4 * M_A ^ 2 / c_r ^ 2) (c_r / 48)) ≤
      (1 - ρ) / 2) (x : {x // x ∈ st.activeSet}) :
    Traces.OpNormLe
      (Matrix.diagonal (fun i : {x // x ∈ st.activeSet} =>
          (Real.exp (st.t ^ 3 * (torusL1Dist L x.1 i.1 : ℝ)) : ℂ)) *
        (stageResetParams st ht hℓ hTT).matB (fun k => (st.site k.1).rExact) *
        Matrix.diagonal (fun i : {x // x ∈ st.activeSet} =>
          (Real.exp (-(st.t ^ 3 * (torusL1Dist L x.1 i.1 : ℝ))) : ℂ))) ((1 + ρ) / 2) := by
  let P_r := stageResetParams st ht hℓ hTT
  let r : {x // x ∈ st.activeSet} → ℂ := fun k => (st.site k.1).rExact
  let κ : ℝ := c_r / 48
  let C_K : ℝ := 4 * M_A ^ 2 / c_r ^ 2
  have hcr := hc.hcr
  have hMA := hc.hMA
  have hκ : 0 < κ := by positivity
  have hCK : 0 ≤ C_K := by positivity
  have hbr := stage_schur_bridge hL st ht hℓ hTT (fun i hi => lt_of_lt_of_le hc.hcr (hc.hr_im i hi))
  have hU_vec : (fun i : {x // x ∈ st.activeSet} => st.siteU i.1) = P_r.siteU r :=
    funext hbr.2.2.2.2.1
  have hU' : ‖P_r.siteU r‖ ≤ 2 := by rw [← hU_vec]; exact hU
  have hrow := matF_row_le P_r r hc.hcr hc.hAmin hc.hMG hc.hMA hc.hMr (fun i => hc.hr_im i.1 i.2)
    (fun i => by rw [← hbr.2.2.2.1 i]; exact hc.hA_lo i.1 i.2)
    (fun i => by rw [← hbr.2.2.2.1 i]; exact hc.hA_hi i.1 i.2)
    (fun i => by rw [← hbr.2.2.1 i i]; exact hc.hGdiag i.1 i.2)
    (fun i => hc.hr_hi i.1 i.2) hU' ht1
  have hrowC := rowC_nonneg (M_G := M_G) hc.hcr hc.hAmin hc.hMA hc.hMr
  let R : ℕ := ⌊(st.t ^ 2)⁻¹⌋₊
  let T : ℝ := (1 + 12 / (κ * st.t / 2)) ^ 3 / (1 - Real.exp (-(κ * st.t / 2 / 2))) *
    Real.exp (-((κ * st.t / 2 / 2) * (R : ℝ)))
  let g : ℝ := C_K / st.t * (4 / (κ * st.t))
  have hg : 0 ≤ g := by positivity
  have hκt : 0 < κ * st.t := by positivity
  have hT0 : 0 ≤ T := by
    have : 0 < 1 - Real.exp (-(κ * st.t / 2 / 2)) := by
      have := Real.exp_lt_one_iff.2 (by linarith : -(κ * st.t / 2 / 2) < 0); linarith
    positivity
  have hterm : ∀ i j : {x // x ∈ st.activeSet},
      ‖P_r.matK r i j‖ * ((torusL1Dist L i.1 j.1 : ℝ) *
        Real.exp (st.t ^ 3 * (torusL1Dist L i.1 j.1 : ℝ))) ≤
      3 * (st.t ^ 2)⁻¹ * P_r.matF r i j +
        g * (if R ≤ torusL1Dist L i.1 j.1 then
          Real.exp (-(κ * st.t / 2 * (torusL1Dist L i.1 j.1 : ℝ))) else 0) := by
    intro i j
    let d : ℝ := (torusL1Dist L i.1 j.1 : ℝ)
    have hd0 : 0 ≤ d := Nat.cast_nonneg _
    have hsec : 0 ≤ g * (if R ≤ torusL1Dist L i.1 j.1 then
        Real.exp (-(κ * st.t / 2 * (torusL1Dist L i.1 j.1 : ℝ))) else 0) :=
      mul_nonneg hg (by split_ifs <;> positivity)
    by_cases hd : d ≤ (st.t ^ 2)⁻¹
    · have h1 : Real.exp (st.t ^ 3 * d) ≤ 3 := by
        have h2 : st.t ^ 3 * d ≤ 1 := by
          calc st.t ^ 3 * d ≤ st.t ^ 3 * (st.t ^ 2)⁻¹ := mul_le_mul_of_nonneg_left hd (by positivity)
            _ = st.t := by field_simp
            _ ≤ 1 := ht1
        exact (Real.exp_le_exp.2 h2).trans Real.exp_one_lt_three.le
      have h3 : d * Real.exp (st.t ^ 3 * d) ≤ (st.t ^ 2)⁻¹ * 3 :=
        mul_le_mul hd h1 (Real.exp_pos _).le (by positivity)
      have h4 := mul_le_mul_of_nonneg_left h3 (norm_nonneg (P_r.matK r i j))
      have h5 : ‖P_r.matK r i j‖ * ((st.t ^ 2)⁻¹ * 3) = 3 * (st.t ^ 2)⁻¹ * P_r.matF r i j := by
        simp only [matF]; ring
      linarith
    · push Not at hd
      have hRd : R ≤ torusL1Dist L i.1 j.1 := by
        have h0 : (R : ℝ) ≤ (torusL1Dist L i.1 j.1 : ℝ) :=
          (Nat.floor_le (by positivity)).trans hd.le
        exact Nat.cast_le.1 h0
      have hij : i ≠ j := fun h => by
        subst h
        have : d = 0 := by simp only [d, torusL1Dist_self, Nat.cast_zero]
        rw [this] at hd
        exact absurd hd (not_lt.2 (by positivity))
      have hK := stage_matK_decay hL st ht hℓ hTT hc hn2 i j hij
      have hdT : d / 4 ≤ collapsedDist L st.terminalSet i.1 j.1 := by
        have h1 := hmet i.1 j.1
        simp only [d] at hd ⊢; linarith
      have hexp1 : Real.exp (-(st.t * c_r / 12 * collapsedDist L st.terminalSet i.1 j.1)) ≤
          Real.exp (-(κ * st.t * d)) := by
        refine Real.exp_le_exp.2 (neg_le_neg ?_)
        have h1 := mul_le_mul_of_nonneg_left hdT (by positivity : 0 ≤ st.t * c_r / 12)
        have h2 : st.t * c_r / 12 * (d / 4) = κ * st.t * d := by simp only [κ]; ring
        linarith
      have hd4 : d ≤ 4 / (κ * st.t) * Real.exp (κ * st.t / 4 * d) := by
        have h1 := Real.add_one_le_exp (κ * st.t / 4 * d)
        have h2 : κ * st.t / 4 * d ≤ Real.exp (κ * st.t / 4 * d) := by linarith
        calc d = 4 / (κ * st.t) * (κ * st.t / 4 * d) := by field_simp
          _ ≤ _ := mul_le_mul_of_nonneg_left h2 (by positivity)
      have hβ : Real.exp (st.t ^ 3 * d) ≤ Real.exp (κ * st.t / 4 * d) := by
        refine Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right ?_ hd0)
        have h1 := mul_le_mul_of_nonneg_left hn4 ht.le
        have h2 : st.t * (c_r / 192) = κ * st.t / 4 := by simp only [κ]; ring
        calc st.t ^ 3 = st.t * st.t ^ 2 := by ring
          _ ≤ κ * st.t / 4 := by linarith
      have hmain : ‖P_r.matK r i j‖ * (d * Real.exp (st.t ^ 3 * d)) ≤
          g * Real.exp (-(κ * st.t / 2 * d)) := by
        calc ‖P_r.matK r i j‖ * (d * Real.exp (st.t ^ 3 * d))
            ≤ (C_K / st.t * Real.exp (-(κ * st.t * d))) *
                (4 / (κ * st.t) * Real.exp (κ * st.t / 4 * d) * Real.exp (κ * st.t / 4 * d)) := by
              refine mul_le_mul (hK.trans (mul_le_mul_of_nonneg_left hexp1 (by positivity)))
                (mul_le_mul hd4 hβ (Real.exp_pos _).le (by positivity)) (by positivity)
                (by positivity)
          _ = g * (Real.exp (-(κ * st.t * d)) * Real.exp (κ * st.t / 4 * d) *
                Real.exp (κ * st.t / 4 * d)) := by simp only [g]; ring
          _ = g * Real.exp (-(κ * st.t / 2 * d)) := by
              rw [← Real.exp_add, ← Real.exp_add]; congr 2; ring
      simp only [hRd, ↓reduceIte]
      have hFnn : 0 ≤ 3 * (st.t ^ 2)⁻¹ * P_r.matF r i j :=
        mul_nonneg (by positivity) (P_r.matF_nonneg r i j)
      exact hmain.trans (le_add_of_nonneg_left hFnn)
  have hsum : ∀ i : {x // x ∈ st.activeSet}, ∑ j : {x // x ∈ st.activeSet},
      ‖P_r.matK r i j‖ * ((torusL1Dist L i.1 j.1 : ℝ) *
        Real.exp (st.t ^ 3 * (torusL1Dist L i.1 j.1 : ℝ))) ≤
      3 * (st.t ^ 2)⁻¹ * rowC c_r A_min M_G M_A M_r + g * T := by
    intro i
    refine (Finset.sum_le_sum fun j _ => hterm i j).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    refine add_le_add (mul_le_mul_of_nonneg_left (hrow i) (by positivity))
      (mul_le_mul_of_nonneg_left ?_ hg)
    calc ∑ j : {x // x ∈ st.activeSet}, (if R ≤ torusL1Dist L i.1 j.1 then
            Real.exp (-(κ * st.t / 2 * (torusL1Dist L i.1 j.1 : ℝ))) else 0)
        = ∑ y ∈ st.activeSet, (if R ≤ torusL1Dist L i.1 y then
            Real.exp (-(κ * st.t / 2 * (torusL1Dist L i.1 y : ℝ))) else 0) :=
          Finset.sum_coe_sort st.activeSet (fun y => if R ≤ torusL1Dist L i.1 y then
            Real.exp (-(κ * st.t / 2 * (torusL1Dist L i.1 y : ℝ))) else 0)
      _ ≤ ∑ y : Torus3D L, (if R ≤ torusL1Dist L i.1 y then
            Real.exp (-(κ * st.t / 2 * (torusL1Dist L i.1 y : ℝ))) else 0) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            fun y _ _ => by split_ifs <;> positivity
      _ ≤ T := by
          rw [← Finset.sum_filter]
          exact tail_sum_exp_neg_torusL1Dist_le i.1 (by positivity) R
  have hfar := far_const_le hCK hκ ht hn3
  have hSnn : 0 ≤ 3 * (st.t ^ 2)⁻¹ * rowC c_r A_min M_G M_A M_r + g * T := by positivity
  have hgap := tilted_matB_gap P_r r (fun i => lt_of_lt_of_le hcr (hc.hr_im i.1 i.2))
    (fun i j => (torusL1Dist L i.1 j.1 : ℝ)) (β := st.t ^ 3) (by positivity) hSnn
    (fun i j => by rw [torusL1Dist_comm])
    (fun x i j => by
      have h1 := torusL1Dist_triangle L x.1 j.1 i.1
      have h2 := torusL1Dist_triangle L x.1 i.1 j.1
      rw [torusL1Dist_comm L j.1 i.1] at h1
      have h1' : (torusL1Dist L x.1 i.1 : ℝ) ≤ torusL1Dist L x.1 j.1 + torusL1Dist L i.1 j.1 := by
        exact_mod_cast h1
      have h2' : (torusL1Dist L x.1 j.1 : ℝ) ≤ torusL1Dist L x.1 i.1 + torusL1Dist L i.1 j.1 := by
        exact_mod_cast h2
      rw [abs_le]; constructor <;> linarith)
    hsum (ρ := ρ) (by
      have h := hc.hB_pre
      rw [hbr.2.2.2.2.2.2.1] at h; exact h) x
  have hnear : (1 / 2 : ℝ) * st.t ^ 3 * (3 * (st.t ^ 2)⁻¹ * rowC c_r A_min M_G M_A M_r) =
      st.t * (3 / 2 * rowC c_r A_min M_G M_A M_r) := by field_simp
  have hle : ρ + (1 / 2) * st.t ^ 3 * (3 * (st.t ^ 2)⁻¹ * rowC c_r A_min M_G M_A M_r + g * T) ≤
      (1 + ρ) / 2 := by
    have h1 : st.t ^ 3 * (g * T) ≤ farC C_K κ * st.t := hfar
    have h2 : 0 ≤ st.t * rowC c_r A_min M_G M_A M_r := mul_nonneg ht.le hrowC
    have h3 : 0 ≤ st.t ^ 3 * (g * T) := by positivity
    have h4 : st.t * (2 * rowC c_r A_min M_G M_A M_r + farC C_K κ) ≤ (1 - ρ) / 2 := hn5
    rw [mul_add, hnear]
    linarith
  exact ⟨hgap.1.trans hle, fun v => (hgap.2 v).trans
    (mul_le_mul_of_nonneg_right hle (Traces.vecNorm_nonneg v))⟩

end

end Anderson3D.GapAReset2
