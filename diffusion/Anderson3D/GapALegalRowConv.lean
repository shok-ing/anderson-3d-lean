import Anderson3D.GapALegalRowEnd

/-!
# Part A, O3: what the preconversion of a tile does to the four records

A coupled site is rewritten as an auxiliary one with `ℓ = |A|`, computed
from stored data. The diagonal of the operator does not move, so the inverse is unchanged.

* `row_sq_sum_le`: `∑_j |G_ij|² ≤ ‖G_ii‖ / c` over surviving `j` (Ward identity).
* `conv_site`: `U^a = (ℓ / A) U + O(t) + O(stored error)` at one site.
* `ConvStep.lag, fourth, defect, pair`: the changes of the four records at every row.
-/

namespace Anderson3D.GapALegal

open Anderson3D Anderson3D.StageState Anderson3D.SweepReset
open AndersonTools
open scoped Matrix

noncomputable section

variable {L : ℕ} [NeZero L]

namespace MassState

/-- Ward identity on a row. -/
theorem row_sq_sum_le (hL : 3 ≤ L) {M : MassState L} (hU : IsUnit M.op.det) {c : ℝ}
    (hdamp : ∀ i ∈ M.act, c ≤ M.mass i * M.t * (M.site i).rExact.im) (i : Torus3D L) :
    c * ∑ j ∈ M.act, ‖M.res i j‖ ^ 2 ≤ ‖M.res i i‖ := by
  have hGt : M.resᵀ = M.res := by ext a b; exact M.res_symm hL b a
  have hMR : (-Operator.torusAdj3D L - (M.E : ℂ) • 1 - Matrix.diagonal (fun i => -M.diag i)) *
      M.res = 1 := by rw [← op_eq_negAdj_sub_diag]; exact op_mul_res hU
  have hRM : M.res * (-Operator.torusAdj3D L - (M.E : ℂ) • 1 -
      Matrix.diagonal (fun i => -M.diag i)) = 1 := by
    rw [← op_eq_negAdj_sub_diag]; exact res_mul_op hU
  have hw := (TrialUpdates.ward_complex_symm_entry_eq (negTorusAdj3D_props L hL).1 M.E hGt hMR hRM
    i i).2
  have hw' : (M.res i i).im = ∑ j, (-M.diag j).im * ‖M.res i j‖ ^ 2 := by
    have h2 : ((M.res i i).im : ℂ) = ((∑ j, (-M.diag j).im * ‖M.res i j‖ ^ 2 : ℝ) : ℂ) := by
      rw [hw]; push_cast
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [mul_assoc, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; rfl
    exact_mod_cast h2
  have hle : c * ∑ j ∈ M.act, ‖M.res i j‖ ^ 2 ≤ ∑ j, (-M.diag j).im * ‖M.res i j‖ ^ 2 := by
    rw [Finset.mul_sum]
    refine (Finset.sum_le_sum fun j hj => ?_).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ M.act) fun j _ hj => ?_)
    · refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      rw [Complex.neg_im, diag_im_act hj]; linarith [hdamp j hj]
    · rw [Complex.neg_im, diag_im_term hj]; simp
  exact hle.trans (hw' ▸ (le_abs_self _).trans (Complex.abs_im_le_norm _))

end MassState

/-! ### One site -/

/-- Error of `A` from the stored error `e` of `r`. -/
def convA (M_a C_r e : ℝ) : ℝ := (2 * M_a + 2 * C_r) * e

/-- Error of the lag at a converted site: `O(t) + O(e)`. -/
def convU (M_a C_r m M_x t e : ℝ) : ℝ :=
  2 * C_r / m * (2 * (M_x + 1) * convA M_a C_r e / m ^ 2 + (M_x + 1) ^ 2 / m ^ 2 * (t * C_r ^ 2)) +
    ((M_x + 1) * (2 * (C_r * convA M_a C_r e + e * (M_x + 1)) / m ^ 2) + 2 * e / m)

/-- `Im (r / A) = (1 + τ |r|²) Im r / |A|²`. -/
lemma im_div_A (a τ : ℝ) (r : ℂ) :
    (r / Replay.A_coupled a τ r).im =
      (1 + τ * ‖r‖ ^ 2) * r.im / ‖Replay.A_coupled a τ r‖ ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.div_im, ← sub_div]
  congr 1
  unfold Replay.A_coupled
  rw [Complex.normSq_apply]
  simp [pow_two]
  ring

lemma A_stored_close {a τ M_a C_r e : ℝ} {r r' : ℂ} (hτ : 0 < τ) (hτ1 : τ ≤ 1) (ha : |a| ≤ M_a)
    (hr : ‖r‖ ≤ C_r) (hr' : ‖r'‖ ≤ C_r) (he : ‖r' - r‖ ≤ e) :
    ‖Replay.A_coupled a τ r' - Replay.A_coupled a τ r‖ ≤ convA M_a C_r e := by
  have h : Replay.A_coupled a τ r' - Replay.A_coupled a τ r =
      (2 * (a : ℂ) - (τ : ℂ) * (r' + r)) * (r' - r) := by unfold Replay.A_coupled; ring
  have hMa : 0 ≤ M_a := (abs_nonneg _).trans ha
  have hCr : 0 ≤ C_r := (norm_nonneg _).trans hr
  rw [h, norm_mul]
  refine mul_le_mul ((norm_sub_le _ _).trans (add_le_add ?_ ?_)) he (norm_nonneg _) (by positivity)
  · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]; norm_num; exact ha
  · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hτ.le]
    calc τ * ‖r' + r‖ ≤ 1 * (C_r + C_r) :=
          mul_le_mul hτ1 ((norm_add_le _ _).trans (add_le_add hr' hr)) (norm_nonneg _) zero_le_one
      _ = 2 * C_r := by ring

/-- **Preconversion of one coupled site**: `ℓ` is `|A|` up to the
stored error, and `U^a = (ℓ / A) U + O(t) + O(e)`. -/
theorem conv_site {τ t M_a C_r m M_x e : ℝ} (sd : SiteData) (hk : sd.kind = .coupled) (G : ℂ)
    (hτ : 0 < τ) (hτt : τ ≤ t) (ht1 : t ≤ 1) (ha : |sd.a| ≤ M_a) (hr : ‖sd.rExact‖ ≤ C_r)
    (hr' : ‖sd.rStored‖ ≤ C_r) (he : ‖sd.rStored - sd.rExact‖ ≤ e) (hm : 0 < m) (hm1 : m ≤ 1)
    (hA : m ≤ ‖Replay.A_coupled sd.a τ sd.rExact‖) (hAM : ‖Replay.A_coupled sd.a τ sd.rExact‖ ≤ M_x)
    (hsmall : convA M_a C_r e ≤ m / 2) :
    let sd' := OrdinaryTile.preconvertSite τ sd
    sd'.kind = .auxiliary ∧ m / 2 ≤ sd'.ℓ ∧
    sd'.ℓ ≤ (1 + convA M_a C_r e / m) * ‖Replay.A_coupled sd.a τ sd.rExact‖ ∧
    ‖Replay.U_aux sd'.ℓ sd'.rExact G‖ ≤ (1 + convA M_a C_r e / m) *
      ‖Replay.U_coupled sd.a τ sd.rExact G‖ + convU M_a C_r m M_x t e := by
  intro sd'
  set r := sd.rExact with hrdef
  set r' := sd.rStored with hrdef'
  set A := Replay.A_coupled sd.a τ r with hAdef
  set A' := Replay.A_coupled sd.a τ r' with hAdef'
  set η := convA M_a C_r e with hη
  have hτ1 : τ ≤ 1 := hτt.trans ht1
  have ht0 : 0 < t := hτ.trans_le hτt
  have hCr : 0 ≤ C_r := (norm_nonneg _).trans hr
  have he0 : 0 ≤ e := (norm_nonneg _).trans he
  have hclose : ‖A' - A‖ ≤ η := A_stored_close hτ hτ1 ha hr hr' he
  have hη0 : 0 ≤ η := (norm_nonneg _).trans hclose
  have hMx : 0 ≤ M_x := (norm_nonneg _).trans hAM
  set ℓ := ‖A'‖ with hℓ
  have hℓ1 : ℓ ≤ ‖A‖ + η := by have := norm_sub_norm_le A' A; linarith
  have hℓ2 : ‖A‖ - η ≤ ℓ := by
    have := norm_sub_norm_le A A'; rw [norm_sub_rev] at this; linarith
  have hℓm : m / 2 ≤ ℓ := by linarith
  have hℓ0 : 0 < ℓ := by linarith
  have hℓM : ℓ ≤ M_x + 1 := by linarith
  have hA0 : A ≠ 0 := norm_pos_iff.1 (hm.trans_le hA)
  have hA'0 : A' ≠ 0 := norm_pos_iff.1 hℓ0
  have hℓc : (ℓ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hℓ0.ne'
  have hsd : sd' = { sd with
      kind := .auxiliary
      a := ((sd.a : ℂ) - (τ : ℂ) * r').re + τ * (ℓ ^ 2 * (r' / A').re)
      ℓ := ℓ
      rExact := ((((sd.a : ℂ) - (τ : ℂ) * r').re + τ * (ℓ ^ 2 * (r' / A').re) : ℝ) -
        ((sd.a : ℂ) - (τ : ℂ) * r)) / (τ : ℂ)
      rStored := ⟨ℓ ^ 2 * (r' / A').re, r'.im⟩ } := by
    simp only [sd', OrdinaryTile.preconvertSite, hk, ↓reduceIte]; rfl
  set ra := sd'.rExact with hra
  have hra_eq : ra = ((((sd.a : ℂ) - (τ : ℂ) * r').re + τ * (ℓ ^ 2 * (r' / A').re) : ℝ) -
        ((sd.a : ℂ) - (τ : ℂ) * r)) / (τ : ℂ) := by rw [hra, hsd]
  have hℓ' : sd'.ℓ = ℓ := by rw [hsd]
  have hre : ra.re = (r - r').re + ℓ ^ 2 * (r' / A').re := by
    rw [hra_eq, Complex.div_ofReal_re]
    simp only [Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im, zero_mul,
      sub_zero]
    field_simp; ring
  have him : ra.im = r.im := by
    rw [hra_eq, Complex.div_ofReal_im]
    simp only [Complex.sub_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, zero_mul,
      add_zero]
    field_simp; ring
  have hratio : ℓ ≤ (1 + η / m) * ‖A‖ := by
    have : η ≤ η / m * ‖A‖ := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hm]; exact mul_le_mul_of_nonneg_left hA hη0
    linarith
  refine ⟨by rw [hsd], by rw [hℓ']; exact hℓm, by rw [hℓ']; exact hratio, ?_⟩
  rw [hℓ']
  set D : ℂ := (ℓ : ℂ) * (r / A) - ra / (ℓ : ℂ) with hD
  have hdecomp : Replay.U_aux ℓ ra G = (ℓ : ℂ) / A * Replay.U_coupled sd.a τ r G + D := by
    rw [hD]; unfold Replay.U_aux Replay.U_coupled
    rw [← hAdef]; field_simp; ring
  have hq : ‖r / A - r' / A'‖ ≤ 2 * (C_r * η + e * (M_x + 1)) / m ^ 2 := by
    have h1 : r / A - r' / A' = (r * (A' - A) + (r - r') * A) / (A * A') := by
      field_simp; ring
    rw [h1, norm_div, norm_mul A A']
    have hnum : ‖r * (A' - A) + (r - r') * A‖ ≤ C_r * η + e * (M_x + 1) := by
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_mul]; exact mul_le_mul hr hclose (norm_nonneg _) hCr
      · rw [norm_mul, norm_sub_rev]
        exact mul_le_mul he (by linarith) (norm_nonneg _) he0
    have hden : m ^ 2 / 2 ≤ ‖A‖ * ‖A'‖ := by
      have := mul_le_mul hA hℓm (by linarith) (norm_nonneg A)
      calc m ^ 2 / 2 = m * (m / 2) := by ring
        _ ≤ _ := this
    calc _ ≤ (C_r * η + e * (M_x + 1)) / (m ^ 2 / 2) :=
          div_le_div₀ (by positivity) hnum (by positivity) hden
      _ = _ := by field_simp
  have hDre : |D.re| ≤ (M_x + 1) * (2 * (C_r * η + e * (M_x + 1)) / m ^ 2) + 2 * e / m := by
    have h1 : D.re = ℓ * (r / A - r' / A').re - (r - r').re / ℓ := by
      rw [hD, Complex.sub_re, Complex.re_ofReal_mul, Complex.div_ofReal_re, hre]
      simp only [Complex.sub_re]
      generalize (r / A).re = p₁
      generalize (r' / A').re = p₂
      field_simp; ring
    rw [h1]
    refine (abs_sub _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, abs_of_pos hℓ0]
      exact mul_le_mul hℓM ((Complex.abs_re_le_norm _).trans hq) (abs_nonneg _) (by linarith)
    · rw [abs_div, abs_of_pos hℓ0]
      calc |(r - r').re| / ℓ ≤ e / (m / 2) :=
            div_le_div₀ he0 ((Complex.abs_re_le_norm _).trans (by rw [norm_sub_rev]; exact he))
              (by linarith) hℓm
        _ = _ := by field_simp
  have hDim : |D.im| ≤ 2 * C_r / m * (2 * (M_x + 1) * η / m ^ 2 +
      (M_x + 1) ^ 2 / m ^ 2 * (t * C_r ^ 2)) := by
    have hAn : 0 < ‖A‖ := norm_pos_iff.2 hA0
    have h1 : D.im = r.im / ℓ * ((ℓ ^ 2 - ‖A‖ ^ 2) / ‖A‖ ^ 2 + ℓ ^ 2 / ‖A‖ ^ 2 * (τ * ‖r‖ ^ 2)) := by
      rw [hD, Complex.sub_im, Complex.im_ofReal_mul, Complex.div_ofReal_im, him, hAdef, im_div_A,
        ← hAdef]
      field_simp; ring
    have hA2 : m ^ 2 ≤ ‖A‖ ^ 2 := pow_le_pow_left₀ hm.le hA 2
    have h2 : |(ℓ ^ 2 - ‖A‖ ^ 2) / ‖A‖ ^ 2| ≤ 2 * (M_x + 1) * η / m ^ 2 := by
      rw [abs_div, abs_of_pos (by positivity : 0 < ‖A‖ ^ 2)]
      refine div_le_div₀ (by positivity) ?_ (by positivity) hA2
      rw [show ℓ ^ 2 - ‖A‖ ^ 2 = (ℓ + ‖A‖) * (ℓ - ‖A‖) by ring, abs_mul,
        abs_of_pos (by linarith : 0 < ℓ + ‖A‖)]
      exact mul_le_mul (by linarith) (abs_le.2 ⟨by linarith, by linarith⟩) (abs_nonneg _)
        (by positivity)
    have h3 : |ℓ ^ 2 / ‖A‖ ^ 2 * (τ * ‖r‖ ^ 2)| ≤ (M_x + 1) ^ 2 / m ^ 2 * (t * C_r ^ 2) := by
      rw [abs_of_nonneg (by positivity)]
      exact mul_le_mul (div_le_div₀ (by positivity) (pow_le_pow_left₀ hℓ0.le hℓM 2) (by positivity)
        hA2) (mul_le_mul hτt (pow_le_pow_left₀ (norm_nonneg _) hr 2) (by positivity) ht0.le)
        (by positivity) (by positivity)
    rw [h1, abs_mul]
    refine mul_le_mul ?_ ((abs_add_le _ _).trans (add_le_add h2 h3)) (abs_nonneg _) (by positivity)
    rw [abs_div, abs_of_pos hℓ0]
    calc |r.im| / ℓ ≤ C_r / (m / 2) :=
          div_le_div₀ hCr ((Complex.abs_im_le_norm _).trans hr) (by linarith) hℓm
      _ = _ := by field_simp
  rw [hdecomp]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_mul, norm_div, Complex.norm_real, Real.norm_of_nonneg hℓ0.le]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    rw [div_le_iff₀ (norm_pos_iff.2 hA0)]; exact hratio
  · refine (Complex.norm_le_abs_re_add_abs_im D).trans ?_
    unfold convU; linarith

/-! ### All rows -/

/-- A change of gauge at some sites: the operator is the same, `|A|` grows by at most the factor
`1 + η` and the lag by the same factor plus `e`. -/
structure ConvStep (M M₁ : MassState L) (η e : ℝ) : Prop where
  E_eq : M₁.E = M.E
  t_eq : M₁.t = M.t
  act_eq : M₁.act = M.act
  diag_eq : M₁.diag = M.diag
  η0 : 0 ≤ η
  η1 : η ≤ 1
  e0 : 0 ≤ e
  A_le : ∀ i ∈ M.act, ‖M₁.A i‖ ≤ (1 + η) * ‖M.A i‖
  U_le : ∀ i ∈ M.act, ‖M₁.U i‖ ≤ (1 + η) * ‖M.U i‖ + e

namespace ConvStep

variable {M M₁ : MassState L} {η e : ℝ} (h : ConvStep M M₁ η e)
include h

lemma res_eq : M₁.res = M.res := by
  unfold MassState.res MassState.op; rw [h.diag_eq, h.E_eq]

theorem lag {Λ : ℝ} (hΛ : ∀ i ∈ M.act, ‖M.U i‖ ≤ Λ) {i : Torus3D L} (hi : i ∈ M.act) :
    ‖M₁.U i‖ ≤ ‖M.U i‖ + (η * Λ + e) := by
  have h1 := h.U_le i hi
  have h2 := mul_le_mul_of_nonneg_left (hΛ i hi) h.η0
  linarith

lemma W_le {i j : Torus3D L} (hi : i ∈ M.act) (hj : j ∈ M.act) :
    M₁.W i j ≤ (1 + η) * M.W i j := by
  have hη := h.η0
  have hx : (0 : ℝ) ≤ 1 + η := by linarith
  have hs : ∀ k ∈ M.act, Real.sqrt ‖M₁.A k‖ ≤ Real.sqrt (1 + η) * Real.sqrt ‖M.A k‖ :=
    fun k hk => by rw [← Real.sqrt_mul hx]; exact Real.sqrt_le_sqrt (h.A_le k hk)
  unfold MassState.W
  rw [h.res_eq]
  calc _ ≤ Real.sqrt (1 + η) * Real.sqrt ‖M.A i‖ * ‖M.res i j‖ *
        (Real.sqrt (1 + η) * Real.sqrt ‖M.A j‖) :=
        mul_le_mul (mul_le_mul_of_nonneg_right (hs i hi) (norm_nonneg _)) (hs j hj)
          (Real.sqrt_nonneg _) (by positivity)
    _ = (Real.sqrt (1 + η) * Real.sqrt (1 + η)) *
        (Real.sqrt ‖M.A i‖ * ‖M.res i j‖ * Real.sqrt ‖M.A j‖) := by ring
    _ = _ := by rw [Real.mul_self_sqrt hx]

theorem pair {W₀ : ℝ} {i j : Torus3D L} (hi : i ∈ M.act) (hj : j ∈ M.act)
    (hW : wt i j * M.W i j ≤ W₀) : wt i j * M₁.W i j ≤ wt i j * M.W i j + η * W₀ := by
  have h1 := mul_le_mul_of_nonneg_left (h.W_le hi hj) (wt_nonneg i j)
  have h2 := mul_le_mul_of_nonneg_left hW h.η0
  linarith

lemma pow4_le : (1 + η) ^ 4 ≤ 1 + 15 * η := by
  have h0 := h.η0
  have h1 := h.η1
  have h2 : η ^ 2 ≤ η := by nlinarith
  have h3 : η ^ 3 ≤ η := by nlinarith
  have h4 : η ^ 4 ≤ η := by nlinarith
  nlinarith

theorem fourth {H₀ : ℝ} {i : Torus3D L} (hi : i ∈ M.act) (hH : M.H4 i ≤ H₀) :
    M₁.H4 i ≤ M.H4 i + 15 * η * H₀ := by
  have h1 : M₁.H4 i ≤ (1 + η) ^ 4 * M.H4 i := by
    unfold MassState.H4
    rw [h.act_eq, Finset.mul_sum]
    refine Finset.sum_le_sum fun j hj => ?_
    split_ifs
    · simp
    · rw [h.t_eq]
      have h2 := pow_le_pow_left₀ (M₁.W_nonneg i j) (h.W_le hi hj) 4
      calc (M.t * M₁.W i j ^ 2) ^ 2 = M.t ^ 2 * M₁.W i j ^ 4 := by ring
        _ ≤ M.t ^ 2 * ((1 + η) * M.W i j) ^ 4 := mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
        _ = _ := by ring
  have h2 := mul_le_mul_of_nonneg_right h.pow4_le (M.H4_nonneg i)
  have h3 := mul_le_mul_of_nonneg_left hH (by have := h.η0; positivity : 0 ≤ 15 * η)
  linarith

/-- `Fr` bounds the row sum `t ∑_j |W_ij|²`; see `rowF_le`. -/
theorem defect {Λ Fr : ℝ} (ht : 0 ≤ M.t) (hΛ : ∀ i ∈ M.act, ‖M.U i‖ ≤ Λ) (hΛ0 : 0 ≤ Λ)
    {i : Torus3D L} (hi : i ∈ M.act) (hF : ∑ j ∈ M.act, M.t * M.W i j ^ 2 ≤ Fr) :
    M₁.S2 i ≤ M.S2 i + Fr * (15 * η * Λ ^ 2 + 16 * Λ * e + 4 * e ^ 2) := by
  have hη0 := h.η0
  have hη1 := h.η1
  have he := h.e0
  set c₀ := 15 * η * Λ ^ 2 + 16 * Λ * e + 4 * e ^ 2 with hc₀
  have hc0 : 0 ≤ c₀ := by positivity
  have hpt : ∀ j ∈ M.act, (if j = i then (0 : ℝ) else M₁.t * M₁.W i j ^ 2 * ‖M₁.U j‖ ^ 2) ≤
      (if j = i then 0 else M.t * M.W i j ^ 2 * ‖M.U j‖ ^ 2) + M.t * M.W i j ^ 2 * c₀ := by
    intro j hj
    split_ifs
    · positivity
    · rw [h.t_eq]
      have h1 := pow_le_pow_left₀ (M₁.W_nonneg i j) (h.W_le hi hj) 2
      have h2 := pow_le_pow_left₀ (norm_nonneg _) (h.U_le j hj) 2
      have hu0 := norm_nonneg (M.U j)
      have hu := hΛ j hj
      have h3 : M₁.W i j ^ 2 * ‖M₁.U j‖ ^ 2 ≤
          M.W i j ^ 2 * ((1 + η) ^ 2 * ((1 + η) * ‖M.U j‖ + e) ^ 2) :=
        (mul_le_mul h1 h2 (sq_nonneg _) (sq_nonneg _)).trans_eq (by ring)
      have h4 : (1 + η) ^ 2 * ((1 + η) * ‖M.U j‖ + e) ^ 2 ≤ ‖M.U j‖ ^ 2 + c₀ := by
        have e1 : (1 + η) ^ 2 * ((1 + η) * ‖M.U j‖ + e) ^ 2 = (1 + η) ^ 4 * ‖M.U j‖ ^ 2 +
            (1 + η) ^ 3 * (2 * ‖M.U j‖ * e) + (1 + η) ^ 2 * e ^ 2 := by ring
        have e2 := mul_le_mul_of_nonneg_right h.pow4_le (sq_nonneg ‖M.U j‖)
        have e3 : (1 + η) ^ 3 ≤ 8 :=
          (pow_le_pow_left₀ (by linarith) (by linarith : 1 + η ≤ 2) 3).trans_eq (by norm_num)
        have e4 : (1 + η) ^ 2 ≤ 4 :=
          (pow_le_pow_left₀ (by linarith) (by linarith : 1 + η ≤ 2) 2).trans_eq (by norm_num)
        have e5 : (1 + η) ^ 3 * (2 * ‖M.U j‖ * e) ≤ 8 * (2 * Λ * e) :=
          mul_le_mul e3 (mul_le_mul_of_nonneg_right (by linarith) he) (by positivity) (by norm_num)
        have e6 := mul_le_mul_of_nonneg_right e4 (sq_nonneg e)
        have e7 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hu0 hu 2)
          (by positivity : 0 ≤ 15 * η)
        rw [e1, hc₀]; linarith
      have h5 := mul_le_mul_of_nonneg_left (h3.trans (mul_le_mul_of_nonneg_left h4 (sq_nonneg _))) ht
      linarith
  unfold MassState.S2 at *
  rw [h.act_eq]
  refine (Finset.sum_le_sum hpt).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.sum_mul]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hF hc0)

end ConvStep

/-- The row sum `t ∑_j |W_ij|²` is `O(1)` when the damping is of order `t`. -/
theorem rowF_le (hL : 3 ≤ L) {M : MassState L} (hU : IsUnit M.op.det) {c M_A g : ℝ} (hc : 0 < c)
    (ht : 0 ≤ M.t) (hMA : 0 ≤ M_A) (hA : ∀ i ∈ M.act, ‖M.A i‖ ≤ M_A)
    (hdamp : ∀ i ∈ M.act, c ≤ M.mass i * M.t * (M.site i).rExact.im) {i : Torus3D L}
    (hi : i ∈ M.act) (hg : ‖M.res i i‖ ≤ g) :
    ∑ j ∈ M.act, M.t * M.W i j ^ 2 ≤ M.t / c * M_A ^ 2 * g := by
  have h1 : ∑ j ∈ M.act, M.t * M.W i j ^ 2 ≤ M.t * M_A ^ 2 * ∑ j ∈ M.act, ‖M.res i j‖ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j hj => ?_
    have h2 := pow_le_pow_left₀ (M.W_nonneg i j) (MassState.W_le hMA (hA i hi) (hA j hj)) 2
    calc M.t * M.W i j ^ 2 ≤ M.t * (M_A * ‖M.res i j‖) ^ 2 := mul_le_mul_of_nonneg_left h2 ht
      _ = _ := by ring
  have h2 := (MassState.row_sq_sum_le hL hU hdamp i).trans hg
  have h3 : ∑ j ∈ M.act, ‖M.res i j‖ ^ 2 ≤ g / c := by
    rw [le_div_iff₀ hc]; linarith
  calc _ ≤ M.t * M_A ^ 2 * (g / c) := h1.trans (mul_le_mul_of_nonneg_left h3 (by positivity))
    _ = _ := by ring

end

end Anderson3D.GapALegal
