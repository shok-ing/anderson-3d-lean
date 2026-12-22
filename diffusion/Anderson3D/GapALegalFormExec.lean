import Anderson3D.GapALegalFormStep
import Anderson3D.GapALegalRowRun
import Anderson3D.GapAExec2Sweep

/-!
# Part A, O1/O2: the steps of the real execution

`SiteData₀ c t e` is what the entering state gives at a surviving site `e` (conservation law of the
report, coordinate bounds, stored error).  For it:

* `conv_step`: the preconversion is a `SiteStep.conv`, with phase `η = O(λ C_r + t C_r²)` and weight
  error of the order of the stored error;
* `coup_step`, `aux_step`: processing a slot keeps `p_i` exactly.

`trialBlk_step`: every step of a committed trial of `runTileFreeM` (state before the tile,
preconversion, slots, state after the tile) is a `SiteStep` at every site.
-/

namespace Anderson3D.GapALegalForm

open Anderson3D Anderson3D.StageState Anderson3D.SweepReset Anderson3D.OrdinaryTile
open Anderson3D.GapALegal Anderson3D.GapA.Exec
open AndersonTools TrialUpdates

noncomputable section

/-- Coordinate constants: `|a| ≤ Ma`, `‖r‖ ≤ Cr`, `m ≤ ‖A‖`, stored error `e`; `Ma` also bounds the
new report. -/
structure SiteConst where
  Ma : ℝ
  Cr : ℝ
  m : ℝ
  e : ℝ
  m_pos : 0 < m
  small : convA Ma Cr e ≤ m / 2
  flip : 2 * Ma * Cr < 1

namespace SiteConst

variable (c : SiteConst)

/-- Phase error of a conversion. -/
def ηc (t : ℝ) : ℝ := (convA c.Ma c.Cr c.e + 2 * (2 * c.Ma * c.Cr + t * c.Cr ^ 2)) / c.m
/-- Weight error of a conversion. -/
def εc : ℝ := (1 + 2 * convA c.Ma c.Cr c.e / c.m) ^ 2 - 1

end SiteConst

/-- Data of a surviving site at the entry of the stage; `lam2` is `λ_m²`. -/
structure SiteData₀ (c : SiteConst) (lam2 t : ℝ) (e : SiteData) : Prop where
  im_nn : 0 ≤ e.rExact.im
  ell : e.kind ≠ .coupled → 0 < e.ℓ
  cons : e.kind = .coupled → e.a ^ 2 + t = lam2
  a_le : e.kind = .coupled → |e.a| ≤ c.Ma
  r_le : e.kind = .coupled → ‖e.rExact‖ ≤ c.Cr
  rS_le : e.kind = .coupled → ‖e.rStored‖ ≤ c.Cr
  err : e.kind = .coupled → ‖e.rStored - e.rExact‖ ≤ c.e
  A_ge : e.kind = .coupled → c.m ≤ ‖Replay.A_coupled e.a t e.rExact‖

/-! ### Scalar facts -/

lemma convA_nn {c : SiteConst} {lam2 t : ℝ} {e : SiteData} (h : SiteData₀ c lam2 t e)
    (hk : e.kind = .coupled) : 0 ≤ convA c.Ma c.Cr c.e := by
  have h1 := (abs_nonneg _).trans (h.a_le hk)
  have h2 := (norm_nonneg _).trans (h.r_le hk)
  have h3 := (norm_nonneg _).trans (h.err hk)
  unfold convA; positivity

/-- **The preconversion.** -/
theorem conv_scalar {c : SiteConst} {lam2 t : ℝ} {e : SiteData} (h : SiteData₀ c lam2 t e)
    (hk : e.kind = .coupled) (ht : 0 < t) (ht1 : t ≤ 1) :
    let A := Replay.A_coupled e.a t e.rExact
    let e' := preconvertSite t e
    e'.kind = .auxiliary ∧ 0 < e'.ℓ ∧ e'.rExact.im = e.rExact.im ∧
      ‖(e'.ℓ : ℂ) / A - 1‖ ≤ c.ηc t ∧
      (pSite e.rExact A)⁻¹ ^ 2 ≤ (1 + c.εc) * (pSite e'.rExact (e'.ℓ : ℂ))⁻¹ ^ 2 := by
  intro A e'
  set Ah := Replay.A_coupled e.a t e.rStored with hAh
  set κ := convA c.Ma c.Cr c.e with hκ
  have hκ0 : 0 ≤ κ := convA_nn h hk
  have hm := c.m_pos
  have hclose : ‖Ah - A‖ ≤ κ := A_stored_close ht ht1 (h.a_le hk) (h.r_le hk) (h.rS_le hk) (h.err hk)
  have hA : c.m ≤ ‖A‖ := h.A_ge hk
  have hAh1 : ‖A‖ ≤ ‖Ah‖ + κ := by
    have := norm_sub_norm_le A Ah; rw [norm_sub_rev] at this; linarith
  have hAhm : c.m / 2 ≤ ‖Ah‖ := by linarith [c.small]
  have hAh0 : 0 < ‖Ah‖ := by linarith
  have hsd : e' = { e with
      kind := .auxiliary
      a := ((e.a : ℂ) - (t : ℂ) * e.rStored).re + t * (‖Ah‖ ^ 2 * (e.rStored / Ah).re)
      ℓ := ‖Ah‖
      rExact := ((((e.a : ℂ) - (t : ℂ) * e.rStored).re + t * (‖Ah‖ ^ 2 * (e.rStored / Ah).re) : ℝ) -
        ((e.a : ℂ) - (t : ℂ) * e.rExact)) / (t : ℂ)
      rStored := ⟨‖Ah‖ ^ 2 * (e.rStored / Ah).re, e.rStored.im⟩ } := by
    simp only [e', preconvertSite, hk, ↓reduceIte]; rfl
  have hℓ : e'.ℓ = ‖Ah‖ := by rw [hsd]
  have him : e'.rExact.im = e.rExact.im := by
    rw [hsd]
    dsimp only
    rw [Complex.div_ofReal_im]
    simp only [Complex.sub_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, zero_mul,
      add_zero, zero_sub, neg_neg]
    field_simp
  refine ⟨by rw [hsd], by rw [hℓ]; exact hAh0, him, ?_, ?_⟩
  · have hA0 : A ≠ 0 := norm_pos_iff.1 (by linarith)
    have hA1 : ‖A - 1‖ ≤ 2 * c.Ma * c.Cr + t * c.Cr ^ 2 := by
      have e1 : A - 1 = 2 * (e.a : ℂ) * e.rExact - (t : ℂ) * e.rExact ^ 2 := by
        simp only [A, Replay.A_coupled]; ring
      rw [e1]
      refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_two]
        exact mul_le_mul (mul_le_mul_of_nonneg_left (h.a_le hk) zero_le_two) (h.r_le hk)
          (norm_nonneg _) (by have := (abs_nonneg _).trans (h.a_le hk); positivity)
      · rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg ht.le]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (h.r_le hk) 2) ht.le
    have hz0 := (norm_nonneg _).trans hA1
    rw [hℓ, div_sub_one hA0, norm_div]
    unfold SiteConst.ηc
    refine div_le_div₀ (by positivity) ?_ hm hA
    have h1 : ‖((‖Ah‖ : ℝ) : ℂ) - 1‖ ≤ ‖Ah - 1‖ := by
      rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      have := abs_norm_sub_norm_le Ah 1
      rwa [norm_one] at this
    have h2 : ‖Ah - 1‖ ≤ κ + ‖A - 1‖ := by
      have := norm_add_le (Ah - A) (A - 1)
      rw [sub_add_sub_cancel] at this; linarith
    have h3 : ‖((‖Ah‖ : ℝ) : ℂ) - A‖ ≤ ‖((‖Ah‖ : ℝ) : ℂ) - 1‖ + ‖A - 1‖ := by
      have := norm_sub_le (((‖Ah‖ : ℝ) : ℂ) - 1) (A - 1)
      rwa [sub_sub_sub_cancel_right] at this
    linarith
  · unfold pSite
    rw [him, hℓ, Complex.norm_real, Real.norm_of_nonneg hAh0.le, inv_div, inv_div, div_pow, div_pow,
      ← mul_div_assoc]
    refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
    unfold SiteConst.εc
    rw [add_sub_cancel, ← mul_pow]
    refine pow_le_pow_left₀ (norm_nonneg _) (hAh1.trans ?_) 2
    have h1 : κ ≤ 2 * κ / c.m * ‖Ah‖ := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hm]; nlinarith
    linarith

/-- **A coupled slot keeps the comparison weight.** -/
theorem coup_scalar {a a' t t' : ℝ} {r : ℂ} (hcons : a' ^ 2 + t' = a ^ 2 + t)
    (hd : 1 - ((a' - a : ℝ) : ℂ) * r ≠ 0) (hA : Replay.A_coupled a t r ≠ 0) :
    Replay.A_coupled a' t' (r / (1 - ((a' - a : ℝ) : ℂ) * r)) ≠ 0 ∧
    pSite (r / (1 - ((a' - a : ℝ) : ℂ) * r))
      (Replay.A_coupled a' t' (r / (1 - ((a' - a : ℝ) : ℂ) * r))) =
        pSite r (Replay.A_coupled a t r) := by
  set d := 1 - ((a' - a : ℝ) : ℂ) * r with hdd
  have hc : ((a' : ℂ)) ^ 2 + (t' : ℂ) = (a : ℂ) ^ 2 + (t : ℂ) := by exact_mod_cast hcons
  have hA' : Replay.A_coupled a' t' (r / d) = Replay.A_coupled a t r / d ^ 2 := by
    rw [eq_div_iff (pow_ne_zero 2 hd)]
    unfold Replay.A_coupled
    have h1 : (1 + 2 * (a' : ℂ) * (r / d) - (t' : ℂ) * (r / d) ^ 2) * d ^ 2 =
        d ^ 2 + 2 * a' * r * d - t' * r ^ 2 := by field_simp
    rw [h1, hdd]
    push_cast
    linear_combination (-(r ^ 2)) * hc
  refine ⟨by rw [hA']; exact div_ne_zero hA (pow_ne_zero 2 hd), ?_⟩
  have him : (r / d).im = r.im / ‖d‖ ^ 2 := by
    rw [Complex.div_im, ← Complex.normSq_eq_norm_sq, ← sub_div]
    congr 1
    rw [hdd]
    simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, Complex.mul_re,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero]
    ring
  have hdn : ‖d‖ ≠ 0 := norm_ne_zero_iff.2 hd
  unfold pSite
  rw [hA', him, norm_div, norm_pow, div_div_div_cancel_right₀ (pow_ne_zero 2 hdn)]

lemma reportMag_sq (P : ScaleParams) (H : HorizonConfig P) (s : ℕ) :
    Replay.reportMag P.σ P.q H.m (s + 1) ^ 2 + P.q * H.clock s = Replay.lambdaSq P.σ P.q H.m := by
  have hl := Replay.lambdaSq_nonneg (σ := P.σ) P.hq0 P.hq_lt1 H.hm_pos
  have hq := pow_le_one₀ (n := s + 1) P.hq0.le P.hq_lt1.le
  unfold Replay.reportMag HorizonConfig.clock Replay.clockM
  rw [Real.sq_sqrt (mul_nonneg hl (by linarith)), pow_succ]; ring

end

end Anderson3D.GapALegalForm
