import Anderson3D.Defs
import AndersonTools.Traces
import AndersonTools.Freedman
import AndersonTools.Replay
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic

/-!
# Anderson3D Physical Heat Clearing Dynamics, Pinelis `ℓ^p`-Freedman & Lyapunov Duration

Formalization of the physical updates of a heat
and of the Lyapunov/duration analysis (Section 9 of the spectral paper):

* **Section 1**: Exact binary query law, single-step physical heat update algebra &
  conditional mean/second/fourth moment bounds, reversal-count supermartingale tail, and
  rank-1 physical observable increments (diagonal `ℓ²`, frozen row `ℓ²`/`ℓ⁴`, weighted pair,
  and Hilbert–Schmidt submatrix increments).
* **Section 2**: Complete Pinelis `ℓ²` and `ℓ⁴` Banach-space Freedman vector
  martingale tail inequalities, proved via smoothed
  `cosh(α r_ε(M_k))` exponential supermartingales, optional stopping, and `ε → 0⁺`, plus
  Hilbert–Schmidt matrix and raw-increment centering corollaries.
* **Section 3**: Lyapunov potential `Φ = 𝒫 - 10 ℓ 𝒜`, deterministic bounds and ridge
  monotonicity, strict negative drift via `heat_duration_potential_margin`, deterministic
  barrier-to-termination step bound, and conditional-Markov geometric duration decay.
* **Section 4**: Complete exponent ledger, simultaneous multi-observable
  and output-cell union bound, and final heat-clearing failure probability bound
  `≤ exp(-c t^{-10^{-12}})`.
-/

namespace Anderson3D.HeatDynamics

noncomputable section

open scoped BigOperators ENNReal NNReal Matrix ComplexOrder
open Filter MeasureTheory Set Topology
open AndersonTools.Traces
open AndersonTools.Freedman
open AndersonTools.Replay

/-!
================================================================================
## Section 1: Physical Heat Update, Binary Query Law & Conditional Moments

================================================================================
-/

section PhysicalHeatUpdate

/-- Target magnitude `a' = √(λ² - t_f)` after querying an exterior site. -/
def heatTargetMag (lam t_f : ℝ) : ℝ :=
  Real.sqrt (lam ^ 2 - t_f)

/-- Binary sign-query increment `Δ(s) = ±√(λ² - t_f) - b` (`true ↦ +`, `false ↦ -`). -/
def heatDelta (b lam t_f : ℝ) (s : Bool) : ℝ :=
  (if s then heatTargetMag lam t_f else -heatTargetMag lam t_f) - b

/-- Exact conditional binary query probabilities making `E_x Δ = 0`. -/
def heatProb (b lam t_f : ℝ) (s : Bool) : ℝ :=
  if s then (heatTargetMag lam t_f + b) / (2 * heatTargetMag lam t_f)
  else (heatTargetMag lam t_f - b) / (2 * heatTargetMag lam t_f)

/-- Conditional reversal probability `(1 - √((λ² - t)/(λ² - t_f))) / 2`. -/
def heatReversalProb (t t_f lam : ℝ) : ℝ :=
  (1 - Real.sqrt ((lam ^ 2 - t) / (lam ^ 2 - t_f))) / 2

lemma heatTargetMag_sq {lam t_f : ℝ} (h : t_f ≤ lam ^ 2) :
    (heatTargetMag lam t_f) ^ 2 = lam ^ 2 - t_f :=
  Real.sq_sqrt (sub_nonneg.mpr h)

lemma heatTargetMag_pos {lam t_f : ℝ} (h : t_f < lam ^ 2) :
    0 < heatTargetMag lam t_f :=
  Real.sqrt_pos.mpr (sub_pos.mpr h)

lemma abs_b_le_heatTargetMag {b t t_f lam : ℝ} (hb : b ^ 2 + t = lam ^ 2) (htf : t_f ≤ t) :
    |b| ≤ heatTargetMag lam t_f := by
  have hsq : |b| ^ 2 ≤ (heatTargetMag lam t_f) ^ 2 := by
    rw [sq_abs, heatTargetMag_sq (by nlinarith [sq_nonneg b])]
    linarith
  exact le_of_sq_le_sq hsq (Real.sqrt_nonneg _)

lemma heatProb_nonneg {b t t_f lam : ℝ} (hb : b ^ 2 + t = lam ^ 2) (htf : t_f ≤ t)
    (hpos : t_f < lam ^ 2) (s : Bool) :
    0 ≤ heatProb b lam t_f s := by
  have ha : 0 < heatTargetMag lam t_f := heatTargetMag_pos hpos
  have habs := abs_le.mp (abs_b_le_heatTargetMag hb htf)
  cases s <;> simp only [heatProb, ↓reduceIte, Bool.false_eq_true]
  · exact div_nonneg (by linarith) (by positivity)
  · exact div_nonneg (by linarith) (by positivity)

lemma heatProb_sum_one {b lam t_f : ℝ} (hpos : t_f < lam ^ 2) :
    ∑ s : Bool, heatProb b lam t_f s = 1 := by
  have ha : heatTargetMag lam t_f ≠ 0 := (heatTargetMag_pos hpos).ne'
  rw [Fintype.sum_bool]
  simp only [heatProb, ↓reduceIte, Bool.false_eq_true]
  field_simp [ha]
  ring

/-- Exact quadratic conservation `(b + Δ)² + t_f = λ²` and `Δ² + 2 b Δ = t - t_f`. -/
theorem heatDelta_conservation {b t t_f lam : ℝ} (hb : b ^ 2 + t = lam ^ 2)
    (htf : t_f ≤ lam ^ 2) (s : Bool) :
    (b + heatDelta b lam t_f s) ^ 2 + t_f = lam ^ 2 ∧
    (heatDelta b lam t_f s) ^ 2 + 2 * b * heatDelta b lam t_f s = t - t_f := by
  have hsq : (heatTargetMag lam t_f) ^ 2 = lam ^ 2 - t_f := heatTargetMag_sq htf
  have h1 : (b + heatDelta b lam t_f s) ^ 2 + t_f = lam ^ 2 := by
    cases s <;> simp only [heatDelta, ↓reduceIte, Bool.false_eq_true] <;> nlinarith
  exact ⟨h1, by linarith⟩

/-- Pointwise jump envelope `|Δ| ≤ 2 λ`. -/
theorem heatDelta_abs_le {b t t_f lam : ℝ} (hlam : 0 ≤ lam) (ht : 0 ≤ t) (htf0 : 0 ≤ t_f)
    (hb : b ^ 2 + t = lam ^ 2) (s : Bool) :
    |heatDelta b lam t_f s| ≤ 2 * lam := by
  have h1 : |b| ≤ lam := le_of_sq_le_sq (by rw [sq_abs]; linarith) hlam
  have h2 : heatTargetMag lam t_f ≤ lam := by
    rw [heatTargetMag, Real.sqrt_le_left hlam]; linarith
  have ha_nn : 0 ≤ heatTargetMag lam t_f := Real.sqrt_nonneg _
  have habs_b := abs_le.mp h1
  cases s <;> simp only [heatDelta, ↓reduceIte, Bool.false_eq_true] <;>
    rw [abs_le] <;> constructor <;> linarith

/-- Exact conditional mean zero `E_x Δ = 0` under the binary query law. -/
theorem heatQuery_mean_zero {b lam t_f : ℝ} (hpos : t_f < lam ^ 2) :
    ∑ s : Bool, heatProb b lam t_f s * heatDelta b lam t_f s = 0 := by
  have ha : heatTargetMag lam t_f ≠ 0 := (heatTargetMag_pos hpos).ne'
  rw [Fintype.sum_bool]
  simp only [heatProb, heatDelta, ↓reduceIte, Bool.false_eq_true]
  field_simp [ha]
  ring

/-- Exact conditional second moment `E_x Δ² = t - t_f` under the binary query law. -/
theorem heatQuery_second_moment {b t t_f lam : ℝ} (hb : b ^ 2 + t = lam ^ 2)
    (hpos : t_f < lam ^ 2) :
    ∑ s : Bool, heatProb b lam t_f s * (heatDelta b lam t_f s) ^ 2 = t - t_f := by
  have hterm : ∀ s : Bool,
      heatProb b lam t_f s * (heatDelta b lam t_f s) ^ 2 =
        heatProb b lam t_f s * (t - t_f) -
          2 * b * (heatProb b lam t_f s * heatDelta b lam t_f s) := by
    intro s
    have hc := (heatDelta_conservation hb hpos.le s).2
    linear_combination heatProb b lam t_f s * hc
  simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
    heatProb_sum_one hpos, heatQuery_mean_zero hpos]
  ring

/-- The reversal probability equals `min (heatProb true) (heatProb false)` and is at most
`(t - t_f) / (2 (λ² - t_f))`. -/
theorem heatReversalProb_eq_and_le {b t t_f lam : ℝ} (hb : b ^ 2 + t = lam ^ 2)
    (htf : t_f ≤ t) (hpos : t_f < lam ^ 2) :
    heatReversalProb t t_f lam = min (heatProb b lam t_f true) (heatProb b lam t_f false) ∧
    0 ≤ heatReversalProb t t_f lam ∧
    heatReversalProb t t_f lam ≤ (t - t_f) / (2 * (lam ^ 2 - t_f)) := by
  have ha_pos : 0 < heatTargetMag lam t_f := heatTargetMag_pos hpos
  have hden_pos : 0 < lam ^ 2 - t_f := sub_pos.mpr hpos
  have hnum_nn : 0 ≤ lam ^ 2 - t := by nlinarith [sq_nonneg b]
  have hrat_eq : Real.sqrt ((lam ^ 2 - t) / (lam ^ 2 - t_f)) = |b| / heatTargetMag lam t_f := by
    rw [Real.sqrt_div hnum_nn, show lam ^ 2 - t = b ^ 2 by linarith, Real.sqrt_sq_eq_abs]
    rfl
  have hmin : min (heatProb b lam t_f true) (heatProb b lam t_f false) =
      (heatTargetMag lam t_f - |b|) / (2 * heatTargetMag lam t_f) := by
    simp only [heatProb, ↓reduceIte, Bool.false_eq_true]
    rcases le_total 0 b with hb0 | hb0
    · rw [abs_of_nonneg hb0, min_eq_right (div_le_div_of_nonneg_right (by linarith) (by positivity))]
    · rw [abs_of_nonpos hb0, min_eq_left (div_le_div_of_nonneg_right (by linarith) (by positivity))]
      ring
  have heq : heatReversalProb t t_f lam =
      min (heatProb b lam t_f true) (heatProb b lam t_f false) := by
    rw [hmin, heatReversalProb, hrat_eq]
    field_simp [ha_pos.ne']
  have hnn : 0 ≤ heatReversalProb t t_f lam := by
    rw [heq]
    exact le_min (heatProb_nonneg hb htf hpos true) (heatProb_nonneg hb htf hpos false)
  have hle : heatReversalProb t t_f lam ≤ (t - t_f) / (2 * (lam ^ 2 - t_f)) := by
    have hrat_le1 : (lam ^ 2 - t) / (lam ^ 2 - t_f) ≤ 1 :=
      (div_le_one hden_pos).mpr (by linarith)
    have hrat_nn : 0 ≤ (lam ^ 2 - t) / (lam ^ 2 - t_f) := div_nonneg hnum_nn hden_pos.le
    have hrat_le_sqrt : (lam ^ 2 - t) / (lam ^ 2 - t_f) ≤
        Real.sqrt ((lam ^ 2 - t) / (lam ^ 2 - t_f)) := by
      have hsq : ((lam ^ 2 - t) / (lam ^ 2 - t_f)) ^ 2 ≤ (lam ^ 2 - t) / (lam ^ 2 - t_f) := by
        nlinarith
      calc (lam ^ 2 - t) / (lam ^ 2 - t_f)
          = Real.sqrt (((lam ^ 2 - t) / (lam ^ 2 - t_f)) ^ 2) := (Real.sqrt_sq hrat_nn).symm
        _ ≤ Real.sqrt ((lam ^ 2 - t) / (lam ^ 2 - t_f)) := Real.sqrt_le_sqrt hsq
    unfold heatReversalProb
    have hdiff : (1 - (lam ^ 2 - t) / (lam ^ 2 - t_f)) / 2 = (t - t_f) / (2 * (lam ^ 2 - t_f)) := by
      field_simp [hden_pos.ne']; ring
    linarith
  exact ⟨heq, hnn, hle⟩

/-- Late-regime reversal probability bound `p_rev ≤ t / λ²` whenever `t_f ≤ λ² / 2`. -/
theorem heatReversalProb_le_div_lam_sq {b t t_f lam : ℝ} (hb : b ^ 2 + t = lam ^ 2)
    (ht0 : 0 < t) (htf0 : 0 ≤ t_f) (htf : t_f ≤ t) (htf_half : t_f ≤ lam ^ 2 / 2) :
    heatReversalProb t t_f lam ≤ t / lam ^ 2 := by
  have hlam2 : 0 < lam ^ 2 := by nlinarith [sq_nonneg b]
  have hpos : t_f < lam ^ 2 := by linarith
  have h1 := (heatReversalProb_eq_and_le hb htf hpos).2.2
  have hden_ge : lam ^ 2 ≤ 2 * (lam ^ 2 - t_f) := by linarith
  calc heatReversalProb t t_f lam
      ≤ (t - t_f) / (2 * (lam ^ 2 - t_f)) := h1
    _ ≤ t / (2 * (lam ^ 2 - t_f)) :=
        div_le_div_of_nonneg_right (by linarith) (by linarith)
    _ ≤ t / lam ^ 2 :=
        div_le_div_of_nonneg_left ht0.le hlam2 hden_ge

/-- Non-reversal jump bound `|Δ_stay| ≤ (t - t_f) / √(λ² - t_f) ≤ √2 · t / λ ≤ √2 · √t`.
-/
theorem heatNonReversal_delta_le {b t t_f lam : ℝ} (hb : b ^ 2 + t = lam ^ 2)
    (ht0 : 0 < t) (hlam : 0 < lam) (htf0 : 0 ≤ t_f) (htf : t_f ≤ t)
    (htf_half : t_f ≤ lam ^ 2 / 2) (s : Bool)
    (hstay : (s = true ∧ 0 ≤ b) ∨ (s = false ∧ b ≤ 0)) :
    |heatDelta b lam t_f s| ≤ (t - t_f) / heatTargetMag lam t_f ∧
    (t - t_f) / heatTargetMag lam t_f ≤ Real.sqrt 2 * t / lam ∧
    Real.sqrt 2 * t / lam ≤ Real.sqrt 2 * Real.sqrt t := by
  have hlam2 : 0 < lam ^ 2 := sq_pos_of_pos hlam
  have ha_pos : 0 < heatTargetMag lam t_f := heatTargetMag_pos (by linarith)
  have ha_ge : |b| ≤ heatTargetMag lam t_f := abs_b_le_heatTargetMag hb htf
  have hstay_abs : |heatDelta b lam t_f s| = heatTargetMag lam t_f - |b| := by
    rcases hstay with ⟨rfl, hb0⟩ | ⟨rfl, hb0⟩
    · simp only [heatDelta, ↓reduceIte]
      rw [abs_of_nonneg hb0] at ha_ge ⊢
      exact abs_of_nonneg (by linarith)
    · simp only [heatDelta, Bool.false_eq_true, ↓reduceIte]
      rw [abs_of_nonpos hb0] at ha_ge ⊢
      rw [show -heatTargetMag lam t_f - b = -(heatTargetMag lam t_f + b) by ring, abs_neg,
        abs_of_nonneg (by linarith)]
      ring
  have h1 : |heatDelta b lam t_f s| ≤ (t - t_f) / heatTargetMag lam t_f := by
    rw [hstay_abs, le_div_iff₀ ha_pos]
    have hsq : (heatTargetMag lam t_f) ^ 2 - |b| ^ 2 = t - t_f := by
      rw [heatTargetMag_sq (by linarith), sq_abs]; linarith
    have habs_nn : 0 ≤ |b| := abs_nonneg b
    nlinarith
  have h2 : (t - t_f) / heatTargetMag lam t_f ≤ Real.sqrt 2 * t / lam := by
    have hden : lam / Real.sqrt 2 ≤ heatTargetMag lam t_f := by
      have hsq : (lam / Real.sqrt 2) ^ 2 ≤ (heatTargetMag lam t_f) ^ 2 := by
        rw [div_pow, Real.sq_sqrt zero_le_two, heatTargetMag_sq (by linarith)]
        linarith
      exact le_of_sq_le_sq hsq ha_pos.le
    calc (t - t_f) / heatTargetMag lam t_f
        ≤ t / heatTargetMag lam t_f := div_le_div_of_nonneg_right (by linarith) ha_pos.le
      _ ≤ t / (lam / Real.sqrt 2) :=
          div_le_div_of_nonneg_left ht0.le (div_pos hlam (Real.sqrt_pos.mpr two_pos)) hden
      _ = Real.sqrt 2 * t / lam := by
          field_simp [hlam.ne', (Real.sqrt_pos.mpr two_pos).ne']
  have h3 : Real.sqrt 2 * t / lam ≤ Real.sqrt 2 * Real.sqrt t := by
    have ht_le_lam : Real.sqrt t ≤ lam :=
      le_of_sq_le_sq (by rw [Real.sq_sqrt ht0.le]; nlinarith [sq_nonneg b]) hlam.le
    rw [div_le_iff₀ hlam]
    have hnn : 0 ≤ Real.sqrt 2 * Real.sqrt t := mul_nonneg (Real.sqrt_nonneg 2) (Real.sqrt_nonneg t)
    calc Real.sqrt 2 * t = (Real.sqrt 2 * Real.sqrt t) * Real.sqrt t := by
          rw [mul_assoc, Real.mul_self_sqrt ht0.le]
      _ ≤ (Real.sqrt 2 * Real.sqrt t) * lam := mul_le_mul_of_nonneg_left ht_le_lam hnn
  exact ⟨h1, h2, h3⟩

/-- Physical gauge factor `A_x = 1 + 2 b r - t r²`. -/
def heatA (b t : ℝ) (r : ℂ) : ℂ :=
  1 + 2 * (b : ℂ) * r - (t : ℂ) * r ^ 2

/-- Diagonal heat perturbation `ξ = Δ + t r`. -/
def heatXi (t Δ : ℝ) (r : ℂ) : ℂ :=
  (Δ : ℂ) + (t : ℂ) * r

/-- Scalar prestate defect `U_x = A_x G_{xx} - r`. -/
def heatDefect (b t : ℝ) (r G_xx : ℂ) : ℂ :=
  heatA b t r * G_xx - r

/-- Intermediate rational increment `z = ξ / (A_x + r ξ)`. -/
def heatZ (b t Δ : ℝ) (r : ℂ) : ℂ :=
  heatXi t Δ r / (heatA b t r + r * heatXi t Δ r)

/-- Physical heat rank-1 update scalar `c = -ξ / (√t (1 + ξ G_{xx}))`. -/
def heatCoeff (t Δ : ℝ) (r G_xx : ℂ) : ℂ :=
  -(heatXi t Δ r / ((Real.sqrt t : ℂ) * (1 + heatXi t Δ r * G_xx)))

/-- Pointwise bounds on `z` and `c` (first bound). -/
theorem heatCoeff_pointwise_bounds {b t t_f lam Δ c_den : ℝ} {r G_xx : ℂ}
    (ht : 0 < t) (ht1 : t ≤ 1) (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
    (htf0 : 0 ≤ t_f) (htf : t_f ≤ t ^ 2)
    (hb : b ^ 2 + t = lam ^ 2) (hΔ : (b + Δ) ^ 2 + t_f = lam ^ 2)
    (hcden : 0 < c_den)
    (hden1 : c_den ≤ ‖1 + 2 * (b : ℂ) * r + r * (Δ : ℂ)‖)
    (hdenG : c_den ≤ ‖1 + heatXi t Δ r * G_xx‖) :
    |Δ| ≤ 2 * lam ∧
    ‖heatZ b t Δ r‖ ≤ |Δ| + t_f * ‖r‖ / c_den ∧
    ‖heatZ b t Δ r‖ ≤ 2 + ‖r‖ / c_den ∧
    ‖heatCoeff t Δ r G_xx‖ ≤ ((2 + ‖r‖) / c_den) * lam / Real.sqrt t := by
  have halg := physical_heat_update_algebra b t t_f lam Δ r G_xx hb hΔ
  have hΔ_abs : |Δ| ≤ 2 * lam := by
    have hb_le : |b| ≤ lam := le_of_sq_le_sq (by rw [sq_abs]; linarith) hlam0
    have hbΔ_le : |b + Δ| ≤ lam := le_of_sq_le_sq (by rw [sq_abs]; linarith) hlam0
    have h1 := abs_le.mp hb_le
    have h2 := abs_le.mp hbΔ_le
    rw [abs_le]; constructor <;> linarith
  have hden1_ne : (1 + 2 * (b : ℂ) * r + r * (Δ : ℂ)) ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hden1; linarith
  have hz_eq : heatZ b t Δ r = (Δ : ℂ) + (t_f : ℂ) * r / (1 + 2 * (b : ℂ) * r + r * (Δ : ℂ)) :=
    halg.2.2.1 hden1_ne
  have hz_bd : ‖heatZ b t Δ r‖ ≤ |Δ| + t_f * ‖r‖ / c_den := by
    rw [hz_eq]
    calc ‖(Δ : ℂ) + (t_f : ℂ) * r / (1 + 2 * (b : ℂ) * r + r * (Δ : ℂ))‖
        ≤ ‖(Δ : ℂ)‖ + ‖(t_f : ℂ) * r / (1 + 2 * (b : ℂ) * r + r * (Δ : ℂ))‖ := norm_add_le _ _
      _ = |Δ| + t_f * ‖r‖ / ‖1 + 2 * (b : ℂ) * r + r * (Δ : ℂ)‖ := by
          rw [Complex.norm_real, Real.norm_eq_abs, norm_div, norm_mul,
            Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg htf0]
      _ ≤ |Δ| + t_f * ‖r‖ / c_den := by
          gcongr
  have htf_le1 : t_f ≤ 1 := by nlinarith
  have hz_bd2 : ‖heatZ b t Δ r‖ ≤ 2 + ‖r‖ / c_den := by
    have h1 : t_f * ‖r‖ / c_den ≤ ‖r‖ / c_den :=
      div_le_div_of_nonneg_right (by nlinarith [norm_nonneg r]) hcden.le
    linarith
  have hc_bd : ‖heatCoeff t Δ r G_xx‖ ≤ ((2 + ‖r‖) / c_den) * lam / Real.sqrt t := by
    unfold heatCoeff
    rw [norm_neg, norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg t)]
    have hxi : ‖heatXi t Δ r‖ ≤ (2 + ‖r‖) * lam := by
      unfold heatXi
      calc ‖(Δ : ℂ) + (t : ℂ) * r‖ ≤ ‖(Δ : ℂ)‖ + ‖(t : ℂ) * r‖ := norm_add_le _ _
        _ = |Δ| + t * ‖r‖ := by
            rw [Complex.norm_real, Real.norm_eq_abs, norm_mul,
              Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht]
        _ ≤ 2 * lam + lam * ‖r‖ := by
            have ht_le_lam : t ≤ lam := by nlinarith [sq_nonneg b]
            nlinarith [norm_nonneg r]
        _ = (2 + ‖r‖) * lam := by ring
    have hsqt_pos : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
    calc ‖heatXi t Δ r‖ / (Real.sqrt t * ‖1 + heatXi t Δ r * G_xx‖)
        ≤ ((2 + ‖r‖) * lam) / (Real.sqrt t * c_den) :=
          div_le_div₀ (by positivity) hxi (mul_pos hsqt_pos hcden)
            (mul_le_mul_of_nonneg_left hdenG hsqt_pos.le)
      _ = ((2 + ‖r‖) / c_den) * lam / Real.sqrt t := by
          field_simp [hsqt_pos.ne', hcden.ne']
  exact ⟨hΔ_abs, hz_bd, hz_bd2, hc_bd⟩

/-- **Exact Conditional Moment Bounds of the Physical Heat Update:**
For any finite zero-mean distribution `(S, w, Δ)` supported on `(b + Δ_k)² + t_f = λ²` with
denominator floor `c_den > 0`, proves explicit bounds on:
1. `‖E_x c‖ ≤ C₁ √t (‖U_x‖ + t)`
2. `|E_x ‖c‖² - ‖A_x‖²| ≤ C₂ (t + ‖U_x‖)`
3. `E_x ‖c‖⁴ ≤ C₄ / t`. -/
theorem heatCoeff_conditional_moments {ι : Type*} (S : Finset ι) (w Δ : ι → ℝ)
    {b t t_f lam c_den : ℝ} {r G_xx : ℂ}
    (ht : 0 < t) (ht1 : t ≤ 1) (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
    (htf0 : 0 ≤ t_f) (htf : t_f ≤ t ^ 2)
    (hb : b ^ 2 + t = lam ^ 2)
    (hcden : 0 < c_den) (hAx_ne : heatA b t r ≠ 0)
    (hw_nn : ∀ k ∈ S, 0 ≤ w k) (hw_sum : ∑ k ∈ S, w k = 1)
    (hmean : ∑ k ∈ S, w k * Δ k = 0)
    (hΔ_cons : ∀ k ∈ S, (b + Δ k) ^ 2 + t_f = lam ^ 2)
    (hden1 : ∀ k ∈ S, c_den ≤ ‖1 + 2 * (b : ℂ) * r + r * (Δ k : ℂ)‖)
    (hdenG : ∀ k ∈ S, c_den ≤ ‖1 + heatXi t (Δ k) r * G_xx‖)
    (hdenU : ∀ k ∈ S, c_den ≤ ‖1 + heatZ b t (Δ k) r * heatDefect b t r G_xx‖) :
    let A_x := heatA b t r
    let U_x := heatDefect b t r G_xx
    let c := fun k => heatCoeff t (Δ k) r G_xx
    let M_z : ℝ := 2 + ‖r‖ / c_den
    let C_z2 : ℝ := 2 + 2 * (‖r‖ / c_den) ^ 2
    let C₁ : ℝ := (‖A_x‖ / c_den) * max (‖r‖) C_z2
    let C₂ : ℝ := ‖A_x‖ ^ 2 * max (1 + 4 * ‖r‖ / c_den + (‖r‖ / c_den) ^ 2)
        ((c_den⁻¹ * (c_den⁻¹ + 1)) * M_z * C_z2)
    let C₄ : ℝ := ((2 + ‖r‖) / c_den) ^ 2 * (‖A_x‖ ^ 2 + C₂ * (1 + ‖U_x‖))
    ‖∑ k ∈ S, (w k : ℂ) * c k‖ ≤ C₁ * Real.sqrt t * (‖U_x‖ + t) ∧
    |(∑ k ∈ S, w k * ‖c k‖ ^ 2) - ‖A_x‖ ^ 2| ≤ C₂ * (t + ‖U_x‖) ∧
    ∑ k ∈ S, w k * ‖c k‖ ^ 4 ≤ C₄ / t := by
  intro A_x U_x c M_z C_z2 C₁ C₂ C₄
  have hsqt_pos : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
  have hsqt_ne : (Real.sqrt t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsqt_pos.ne'
  have hvar_Δ : ∑ k ∈ S, w k * (Δ k) ^ 2 = t - t_f := by
    have hterm : ∀ k ∈ S, w k * (Δ k) ^ 2 = w k * (t - t_f) - 2 * b * (w k * Δ k) := by
      intro k hk
      have h1 := (physical_heat_update_algebra b t t_f lam (Δ k) r G_xx hb (hΔ_cons k hk)).1
      linear_combination w k * h1
    rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, ← Finset.sum_mul,
      ← Finset.mul_sum, hw_sum, hmean]
    ring
  have hpt : ∀ k ∈ S,
      |Δ k| ≤ 2 * lam ∧
      ‖heatZ b t (Δ k) r‖ ≤ |Δ k| + t_f * ‖r‖ / c_den ∧
      ‖heatZ b t (Δ k) r‖ ≤ M_z ∧
      ‖c k‖ ≤ ((2 + ‖r‖) / c_den) * lam / Real.sqrt t := fun k hk =>
    heatCoeff_pointwise_bounds ht ht1 hlam0 hlam1 htf0 htf hb (hΔ_cons k hk) hcden
      (hden1 k hk) (hdenG k hk)
  have hz_eq : ∀ k ∈ S,
      heatZ b t (Δ k) r =
        (Δ k : ℂ) + (t_f : ℂ) * r / (1 + 2 * (b : ℂ) * r + r * (Δ k : ℂ)) := by
    intro k hk
    have hne : (1 + 2 * (b : ℂ) * r + r * (Δ k : ℂ)) ≠ 0 := by
      intro h0; have := hden1 k hk; rw [h0, norm_zero] at this; linarith
    exact (physical_heat_update_algebra b t t_f lam (Δ k) r G_xx hb (hΔ_cons k hk)).2.2.1 hne
  have hc_eq : ∀ k ∈ S,
      c k = -(A_x / (Real.sqrt t : ℂ)) *
        (heatZ b t (Δ k) r / (1 + heatZ b t (Δ k) r * U_x)) := by
    intro k hk
    have halg := physical_heat_update_algebra b t t_f lam (Δ k) r G_xx hb (hΔ_cons k hk)
    have hne1 : heatA b t r + r * heatXi t (Δ k) r ≠ 0 := by
      unfold heatA heatXi; rw [halg.2.1]
      intro h0; have := hden1 k hk; rw [h0, norm_zero] at this; linarith
    have hneG : 1 + heatXi t (Δ k) r * G_xx ≠ 0 := by
      intro h0; have := hdenG k hk; rw [h0, norm_zero] at this; linarith
    exact halg.2.2.2 ht hAx_ne hne1 hneG
  -- Second moment of `z`
  have hz2_sum : ∑ k ∈ S, w k * ‖heatZ b t (Δ k) r‖ ^ 2 ≤ C_z2 * t := by
    have hterm : ∀ k ∈ S,
        w k * ‖heatZ b t (Δ k) r‖ ^ 2 ≤
          w k * (2 * (Δ k) ^ 2 + 2 * (t_f * ‖r‖ / c_den) ^ 2) := by
      intro k hk
      have h1 := (hpt k hk).2.1
      have hsq : ‖heatZ b t (Δ k) r‖ ^ 2 ≤ 2 * (Δ k) ^ 2 + 2 * (t_f * ‖r‖ / c_den) ^ 2 := by
        have hnn : 0 ≤ t_f * ‖r‖ / c_den := div_nonneg (mul_nonneg htf0 (norm_nonneg r)) hcden.le
        have hle := sq_le_sq' (by linarith [norm_nonneg (heatZ b t (Δ k) r), abs_nonneg (Δ k)]) h1
        rw [add_sq, sq_abs] at hle
        nlinarith [sq_nonneg (|Δ k| - t_f * ‖r‖ / c_den), sq_abs (Δ k)]
      exact mul_le_mul_of_nonneg_left hsq (hw_nn k hk)
    calc ∑ k ∈ S, w k * ‖heatZ b t (Δ k) r‖ ^ 2
        ≤ ∑ k ∈ S, w k * (2 * (Δ k) ^ 2 + 2 * (t_f * ‖r‖ / c_den) ^ 2) :=
          Finset.sum_le_sum hterm
      _ = 2 * (∑ k ∈ S, w k * (Δ k) ^ 2) +
            2 * (t_f * ‖r‖ / c_den) ^ 2 * (∑ k ∈ S, w k) := by
          simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
          congr 1 <;> refine Finset.sum_congr rfl fun k _ => by ring
      _ = 2 * (t - t_f) + 2 * (t_f * ‖r‖ / c_den) ^ 2 := by rw [hvar_Δ, hw_sum, mul_one]
      _ ≤ 2 * t + 2 * (‖r‖ / c_den) ^ 2 * t := by
          have htf2 : t_f ^ 2 ≤ t := by
            have htf_le_t : t_f ≤ t := by nlinarith
            nlinarith
          have hmul : (t_f * ‖r‖ / c_den) ^ 2 = t_f ^ 2 * (‖r‖ / c_den) ^ 2 := by ring
          rw [hmul]
          nlinarith [sq_nonneg (‖r‖ / c_den)]
      _ = C_z2 * t := by dsimp only [C_z2]; ring
  -- Part 1: Mean bound `‖E_x c‖ ≤ C₁ √t (‖U_x‖ + t)`
  have hpart1 : ‖∑ k ∈ S, (w k : ℂ) * c k‖ ≤ C₁ * Real.sqrt t * (‖U_x‖ + t) := by
    let u : ι → ℂ := fun k => heatZ b t (Δ k) r / (1 + heatZ b t (Δ k) r * U_x)
    have hsum_c : ∑ k ∈ S, (w k : ℂ) * c k =
        -(A_x / (Real.sqrt t : ℂ)) * ∑ k ∈ S, (w k : ℂ) * u k := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [hc_eq k hk]; ring
    have hmean_c : ∑ k ∈ S, (w k : ℂ) * (Δ k : ℂ) = 0 := by
      have : ∑ k ∈ S, (w k : ℂ) * (Δ k : ℂ) = ((∑ k ∈ S, w k * Δ k : ℝ) : ℂ) := by
        push_cast; rfl
      rw [this, hmean, Complex.ofReal_zero]
    have hu_decomp : ∀ k ∈ S,
        u k - (Δ k : ℂ) =
          (t_f : ℂ) * r / (1 + 2 * (b : ℂ) * r + r * (Δ k : ℂ)) -
            (heatZ b t (Δ k) r) ^ 2 * U_x / (1 + heatZ b t (Δ k) r * U_x) := by
      intro k hk
      have hneU : 1 + heatZ b t (Δ k) r * U_x ≠ 0 := by
        intro h0; have := hdenU k hk; rw [h0, norm_zero] at this; linarith
      have h1 : u k - heatZ b t (Δ k) r =
          -(heatZ b t (Δ k) r) ^ 2 * U_x / (1 + heatZ b t (Δ k) r * U_x) := by
        dsimp only [u]; field_simp [hneU]; ring
      have h2 := hz_eq k hk
      linear_combination h1 + h2
    have hsum_u_eq : ∑ k ∈ S, (w k : ℂ) * u k = ∑ k ∈ S, (w k : ℂ) * (u k - (Δ k : ℂ)) := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, hmean_c, sub_zero]
    have hsum_u_le : ‖∑ k ∈ S, (w k : ℂ) * u k‖ ≤
        (t ^ 2 * ‖r‖ + C_z2 * t * ‖U_x‖) / c_den := by
      rw [hsum_u_eq]
      calc ‖∑ k ∈ S, (w k : ℂ) * (u k - (Δ k : ℂ))‖
          ≤ ∑ k ∈ S, ‖(w k : ℂ) * (u k - (Δ k : ℂ))‖ := norm_sum_le _ _
        _ ≤ ∑ k ∈ S, w k * (t ^ 2 * ‖r‖ / c_den +
              ‖heatZ b t (Δ k) r‖ ^ 2 * ‖U_x‖ / c_den) := by
            refine Finset.sum_le_sum fun k hk => ?_
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hw_nn k hk)]
            refine mul_le_mul_of_nonneg_left ?_ (hw_nn k hk)
            rw [hu_decomp k hk]
            calc ‖(t_f : ℂ) * r / (1 + 2 * (b : ℂ) * r + r * (Δ k : ℂ)) -
                    (heatZ b t (Δ k) r) ^ 2 * U_x / (1 + heatZ b t (Δ k) r * U_x)‖
                ≤ ‖(t_f : ℂ) * r / (1 + 2 * (b : ℂ) * r + r * (Δ k : ℂ))‖ +
                    ‖(heatZ b t (Δ k) r) ^ 2 * U_x / (1 + heatZ b t (Δ k) r * U_x)‖ :=
                  norm_sub_le _ _
              _ = t_f * ‖r‖ / ‖1 + 2 * (b : ℂ) * r + r * (Δ k : ℂ)‖ +
                    ‖heatZ b t (Δ k) r‖ ^ 2 * ‖U_x‖ / ‖1 + heatZ b t (Δ k) r * U_x‖ := by
                  simp only [norm_div, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
                    abs_of_nonneg htf0]
              _ ≤ t ^ 2 * ‖r‖ / c_den + ‖heatZ b t (Δ k) r‖ ^ 2 * ‖U_x‖ / c_den := by
                  have hterm1 : t_f * ‖r‖ / ‖1 + 2 * (b : ℂ) * r + r * (Δ k : ℂ)‖ ≤
                      t ^ 2 * ‖r‖ / c_den :=
                    div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right htf (norm_nonneg r))
                      hcden (hden1 k hk)
                  have hterm2 : ‖heatZ b t (Δ k) r‖ ^ 2 * ‖U_x‖ /
                        ‖1 + heatZ b t (Δ k) r * U_x‖ ≤
                      ‖heatZ b t (Δ k) r‖ ^ 2 * ‖U_x‖ / c_den :=
                    div_le_div_of_nonneg_left (by positivity) hcden (hdenU k hk)
                  linarith
        _ = (∑ k ∈ S, w k) * (t ^ 2 * ‖r‖ / c_den) +
              (∑ k ∈ S, w k * ‖heatZ b t (Δ k) r‖ ^ 2) * (‖U_x‖ / c_den) := by
            simp_rw [mul_add, Finset.sum_add_distrib, Finset.sum_mul]
            congr 1
            refine Finset.sum_congr rfl fun k _ => by ring
        _ ≤ (t ^ 2 * ‖r‖ + C_z2 * t * ‖U_x‖) / c_den := by
            rw [hw_sum, one_mul]
            have hle := mul_le_mul_of_nonneg_right hz2_sum (div_nonneg (norm_nonneg U_x) hcden.le)
            have hrw : t ^ 2 * ‖r‖ / c_den + C_z2 * t * (‖U_x‖ / c_den) =
                (t ^ 2 * ‖r‖ + C_z2 * t * ‖U_x‖) / c_den := by ring
            linarith
    rw [hsum_c, norm_mul, norm_neg, norm_div, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hsqt_pos]
    calc ‖A_x‖ / Real.sqrt t * ‖∑ k ∈ S, (w k : ℂ) * u k‖
        ≤ ‖A_x‖ / Real.sqrt t * ((t ^ 2 * ‖r‖ + C_z2 * t * ‖U_x‖) / c_den) :=
          mul_le_mul_of_nonneg_left hsum_u_le (by positivity)
      _ = (‖A_x‖ / c_den) * Real.sqrt t * (t * ‖r‖ + C_z2 * ‖U_x‖) := by
          field_simp [hsqt_pos.ne', hcden.ne']
          rw [Real.sq_sqrt ht.le]
      _ ≤ C₁ * Real.sqrt t * (‖U_x‖ + t) := by
          dsimp only [C₁]
          have hm1 : ‖r‖ ≤ max ‖r‖ C_z2 := le_max_left _ _
          have hm2 : C_z2 ≤ max ‖r‖ C_z2 := le_max_right _ _
          have hlin : t * ‖r‖ + C_z2 * ‖U_x‖ ≤ max ‖r‖ C_z2 * (‖U_x‖ + t) := by
            nlinarith [norm_nonneg U_x]
          have hpref : 0 ≤ (‖A_x‖ / c_den) * Real.sqrt t := by positivity
          calc (‖A_x‖ / c_den) * Real.sqrt t * (t * ‖r‖ + C_z2 * ‖U_x‖)
              ≤ (‖A_x‖ / c_den) * Real.sqrt t * (max ‖r‖ C_z2 * (‖U_x‖ + t)) :=
                mul_le_mul_of_nonneg_left hlin hpref
            _ = (‖A_x‖ / c_den) * max ‖r‖ C_z2 * Real.sqrt t * (‖U_x‖ + t) := by ring
  -- Part 2: Second moment `|E_x ‖c‖² - ‖A_x‖²| ≤ C₂ (t + ‖U_x‖)`
  have hpart2 : |(∑ k ∈ S, w k * ‖c k‖ ^ 2) - ‖A_x‖ ^ 2| ≤ C₂ * (t + ‖U_x‖) := by
    let u : ι → ℂ := fun k => heatZ b t (Δ k) r / (1 + heatZ b t (Δ k) r * U_x)
    have hnorm_c2 : ∀ k ∈ S, ‖c k‖ ^ 2 = (‖A_x‖ ^ 2 / t) * ‖u k‖ ^ 2 := by
      intro k hk
      rw [hc_eq k hk, norm_mul, norm_neg, norm_div, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hsqt_pos, mul_pow, div_pow, Real.sq_sqrt ht.le]
    have hsum_c2 : ∑ k ∈ S, w k * ‖c k‖ ^ 2 - ‖A_x‖ ^ 2 =
        (‖A_x‖ ^ 2 / t) * ((∑ k ∈ S, w k * ‖u k‖ ^ 2) - t) := by
      have h1 : ∑ k ∈ S, w k * ‖c k‖ ^ 2 = (‖A_x‖ ^ 2 / t) * ∑ k ∈ S, w k * ‖u k‖ ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k hk => by rw [hnorm_c2 k hk]; ring
      rw [h1]; field_simp [ht.ne']
    have hdiff_uz : ∀ k ∈ S,
        |‖u k‖ ^ 2 - ‖heatZ b t (Δ k) r‖ ^ 2| ≤
          (c_den⁻¹ * (c_den⁻¹ + 1)) * M_z * ‖U_x‖ * ‖heatZ b t (Δ k) r‖ ^ 2 := by
      intro k hk
      have hneU : 1 + heatZ b t (Δ k) r * U_x ≠ 0 := by
        intro h0; have := hdenU k hk; rw [h0, norm_zero] at this; linarith
      have hsub : ‖u k - heatZ b t (Δ k) r‖ ≤
          c_den⁻¹ * ‖heatZ b t (Δ k) r‖ ^ 2 * ‖U_x‖ := by
        have heq : u k - heatZ b t (Δ k) r =
            -(heatZ b t (Δ k) r) ^ 2 * U_x / (1 + heatZ b t (Δ k) r * U_x) := by
          dsimp only [u]; field_simp [hneU]; ring
        rw [heq, norm_div, norm_mul, norm_neg, norm_pow, div_eq_inv_mul]
        calc ‖1 + heatZ b t (Δ k) r * U_x‖⁻¹ * (‖heatZ b t (Δ k) r‖ ^ 2 * ‖U_x‖)
            ≤ c_den⁻¹ * (‖heatZ b t (Δ k) r‖ ^ 2 * ‖U_x‖) :=
              mul_le_mul_of_nonneg_right (inv_anti₀ hcden (hdenU k hk)) (by positivity)
          _ = c_den⁻¹ * ‖heatZ b t (Δ k) r‖ ^ 2 * ‖U_x‖ := by ring
      have hadd : ‖u k‖ + ‖heatZ b t (Δ k) r‖ ≤ (c_den⁻¹ + 1) * ‖heatZ b t (Δ k) r‖ := by
        have hu_le : ‖u k‖ ≤ c_den⁻¹ * ‖heatZ b t (Δ k) r‖ := by
          dsimp only [u]; rw [norm_div, div_eq_inv_mul]
          exact mul_le_mul_of_nonneg_right (inv_anti₀ hcden (hdenU k hk)) (norm_nonneg _)
        linarith
      have hfac : |‖u k‖ ^ 2 - ‖heatZ b t (Δ k) r‖ ^ 2| =
          |‖u k‖ - ‖heatZ b t (Δ k) r‖| * (‖u k‖ + ‖heatZ b t (Δ k) r‖) := by
        rw [show ‖u k‖ ^ 2 - ‖heatZ b t (Δ k) r‖ ^ 2 =
              (‖u k‖ - ‖heatZ b t (Δ k) r‖) * (‖u k‖ + ‖heatZ b t (Δ k) r‖) by ring,
          abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
      rw [hfac]
      calc |‖u k‖ - ‖heatZ b t (Δ k) r‖| * (‖u k‖ + ‖heatZ b t (Δ k) r‖)
          ≤ ‖u k - heatZ b t (Δ k) r‖ * ((c_den⁻¹ + 1) * ‖heatZ b t (Δ k) r‖) :=
            mul_le_mul (abs_norm_sub_norm_le _ _) hadd
              (add_nonneg (norm_nonneg _) (norm_nonneg _)) (norm_nonneg _)
        _ ≤ (c_den⁻¹ * ‖heatZ b t (Δ k) r‖ ^ 2 * ‖U_x‖) *
              ((c_den⁻¹ + 1) * ‖heatZ b t (Δ k) r‖) :=
            mul_le_mul_of_nonneg_right hsub (by positivity)
        _ = (c_den⁻¹ * (c_den⁻¹ + 1)) * ‖heatZ b t (Δ k) r‖ * ‖U_x‖ *
              ‖heatZ b t (Δ k) r‖ ^ 2 := by ring
        _ ≤ (c_den⁻¹ * (c_den⁻¹ + 1)) * M_z * ‖U_x‖ * ‖heatZ b t (Δ k) r‖ ^ 2 := by
            have hz_le := (hpt k hk).2.2.1
            have h1 : (c_den⁻¹ * (c_den⁻¹ + 1)) * ‖heatZ b t (Δ k) r‖ ≤
                (c_den⁻¹ * (c_den⁻¹ + 1)) * M_z :=
              mul_le_mul_of_nonneg_left hz_le (by positivity)
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 (norm_nonneg U_x))
              (sq_nonneg _)
    have hdiff_zΔ : ∀ k ∈ S,
        |‖heatZ b t (Δ k) r‖ ^ 2 - (Δ k) ^ 2| ≤
          (4 * ‖r‖ / c_den + (‖r‖ / c_den) ^ 2) * t ^ 2 := by
      intro k hk
      have he1_le : ‖heatZ b t (Δ k) r - (Δ k : ℂ)‖ ≤ t ^ 2 * ‖r‖ / c_den := by
        rw [hz_eq k hk, add_sub_cancel_left, norm_div, norm_mul, Complex.norm_real,
          Real.norm_eq_abs, abs_of_nonneg htf0]
        exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right htf (norm_nonneg r))
          hcden (hden1 k hk)
      have hΔ_le2 : |Δ k| ≤ 2 := by linarith [(hpt k hk).1]
      have hsum_le : ‖heatZ b t (Δ k) r‖ + |Δ k| ≤ 4 + t ^ 2 * ‖r‖ / c_den := by
        have h1 := (hpt k hk).2.1
        have htf_le : t_f * ‖r‖ / c_den ≤ t ^ 2 * ‖r‖ / c_den :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right htf (norm_nonneg r)) hcden.le
        linarith
      have hfac : |‖heatZ b t (Δ k) r‖ ^ 2 - (Δ k) ^ 2| =
          |‖heatZ b t (Δ k) r‖ - ‖(Δ k : ℂ)‖| * (‖heatZ b t (Δ k) r‖ + |Δ k|) := by
        rw [Complex.norm_real, Real.norm_eq_abs,
          show ‖heatZ b t (Δ k) r‖ ^ 2 - (Δ k) ^ 2 =
            (‖heatZ b t (Δ k) r‖ - |Δ k|) * (‖heatZ b t (Δ k) r‖ + |Δ k|) by
            rw [← sq_abs (Δ k)]; ring,
          abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg _) (abs_nonneg _))]
      rw [hfac]
      calc |‖heatZ b t (Δ k) r‖ - ‖(Δ k : ℂ)‖| * (‖heatZ b t (Δ k) r‖ + |Δ k|)
          ≤ (t ^ 2 * ‖r‖ / c_den) * (4 + t ^ 2 * ‖r‖ / c_den) :=
            mul_le_mul ((abs_norm_sub_norm_le _ _).trans he1_le) hsum_le
              (add_nonneg (norm_nonneg _) (abs_nonneg _)) (by positivity)
        _ = (4 * ‖r‖ / c_den) * t ^ 2 + t ^ 2 * (‖r‖ / c_den) ^ 2 * t ^ 2 := by ring
        _ ≤ (4 * ‖r‖ / c_den) * t ^ 2 + 1 * (‖r‖ / c_den) ^ 2 * t ^ 2 := by
            have ht2_le1 : t ^ 2 ≤ 1 := by nlinarith
            have hnn : 0 ≤ (‖r‖ / c_den) ^ 2 * t ^ 2 := by positivity
            nlinarith
        _ = (4 * ‖r‖ / c_den + (‖r‖ / c_den) ^ 2) * t ^ 2 := by ring
    have hmain_diff : |(∑ k ∈ S, w k * ‖u k‖ ^ 2) - t| ≤
        (1 + 4 * ‖r‖ / c_den + (‖r‖ / c_den) ^ 2) * t ^ 2 +
          ((c_den⁻¹ * (c_den⁻¹ + 1)) * M_z * C_z2) * t * ‖U_x‖ := by
      have hsplit : (∑ k ∈ S, w k * ‖u k‖ ^ 2) - t =
          (∑ k ∈ S, w k * (‖u k‖ ^ 2 - ‖heatZ b t (Δ k) r‖ ^ 2)) +
          (∑ k ∈ S, w k * (‖heatZ b t (Δ k) r‖ ^ 2 - (Δ k) ^ 2)) - t_f := by
        simp_rw [mul_sub, Finset.sum_sub_distrib, hvar_Δ]; ring
      rw [hsplit]
      have h1 : |∑ k ∈ S, w k * (‖u k‖ ^ 2 - ‖heatZ b t (Δ k) r‖ ^ 2)| ≤
          ((c_den⁻¹ * (c_den⁻¹ + 1)) * M_z * C_z2) * t * ‖U_x‖ := by
        calc |∑ k ∈ S, w k * (‖u k‖ ^ 2 - ‖heatZ b t (Δ k) r‖ ^ 2)|
            ≤ ∑ k ∈ S, |w k * (‖u k‖ ^ 2 - ‖heatZ b t (Δ k) r‖ ^ 2)| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ k ∈ S, w k * ((c_den⁻¹ * (c_den⁻¹ + 1)) * M_z * ‖U_x‖ *
                ‖heatZ b t (Δ k) r‖ ^ 2) := by
              refine Finset.sum_le_sum fun k hk => ?_
              rw [abs_mul, abs_of_nonneg (hw_nn k hk)]
              exact mul_le_mul_of_nonneg_left (hdiff_uz k hk) (hw_nn k hk)
          _ = (c_den⁻¹ * (c_den⁻¹ + 1)) * M_z * ‖U_x‖ *
                (∑ k ∈ S, w k * ‖heatZ b t (Δ k) r‖ ^ 2) := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
          _ ≤ (c_den⁻¹ * (c_den⁻¹ + 1)) * M_z * ‖U_x‖ * (C_z2 * t) :=
              mul_le_mul_of_nonneg_left hz2_sum (by positivity)
          _ = ((c_den⁻¹ * (c_den⁻¹ + 1)) * M_z * C_z2) * t * ‖U_x‖ := by ring
      have h2 : |∑ k ∈ S, w k * (‖heatZ b t (Δ k) r‖ ^ 2 - (Δ k) ^ 2)| ≤
          (4 * ‖r‖ / c_den + (‖r‖ / c_den) ^ 2) * t ^ 2 := by
        calc |∑ k ∈ S, w k * (‖heatZ b t (Δ k) r‖ ^ 2 - (Δ k) ^ 2)|
            ≤ ∑ k ∈ S, |w k * (‖heatZ b t (Δ k) r‖ ^ 2 - (Δ k) ^ 2)| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ k ∈ S, w k * ((4 * ‖r‖ / c_den + (‖r‖ / c_den) ^ 2) * t ^ 2) := by
              refine Finset.sum_le_sum fun k hk => ?_
              rw [abs_mul, abs_of_nonneg (hw_nn k hk)]
              exact mul_le_mul_of_nonneg_left (hdiff_zΔ k hk) (hw_nn k hk)
          _ = (4 * ‖r‖ / c_den + (‖r‖ / c_den) ^ 2) * t ^ 2 := by
              rw [← Finset.sum_mul, hw_sum, one_mul]
      have htri1 := abs_sub ((∑ k ∈ S, w k * (‖u k‖ ^ 2 - ‖heatZ b t (Δ k) r‖ ^ 2)) +
        (∑ k ∈ S, w k * (‖heatZ b t (Δ k) r‖ ^ 2 - (Δ k) ^ 2))) t_f
      have htri2 := abs_add_le (∑ k ∈ S, w k * (‖u k‖ ^ 2 - ‖heatZ b t (Δ k) r‖ ^ 2))
        (∑ k ∈ S, w k * (‖heatZ b t (Δ k) r‖ ^ 2 - (Δ k) ^ 2))
      rw [abs_of_nonneg htf0] at htri1
      linarith
    rw [hsum_c2, abs_mul, abs_of_nonneg (div_nonneg (sq_nonneg _) ht.le)]
    calc ‖A_x‖ ^ 2 / t * |(∑ k ∈ S, w k * ‖u k‖ ^ 2) - t|
        ≤ ‖A_x‖ ^ 2 / t * ((1 + 4 * ‖r‖ / c_den + (‖r‖ / c_den) ^ 2) * t ^ 2 +
            ((c_den⁻¹ * (c_den⁻¹ + 1)) * M_z * C_z2) * t * ‖U_x‖) :=
          mul_le_mul_of_nonneg_left hmain_diff (by positivity)
      _ = ‖A_x‖ ^ 2 * ((1 + 4 * ‖r‖ / c_den + (‖r‖ / c_den) ^ 2) * t +
            ((c_den⁻¹ * (c_den⁻¹ + 1)) * M_z * C_z2) * ‖U_x‖) := by
          field_simp [ht.ne']
      _ ≤ C₂ * (t + ‖U_x‖) := by
          dsimp only [C₂]
          have hm1 : 1 + 4 * ‖r‖ / c_den + (‖r‖ / c_den) ^ 2 ≤
              max (1 + 4 * ‖r‖ / c_den + (‖r‖ / c_den) ^ 2)
                ((c_den⁻¹ * (c_den⁻¹ + 1)) * M_z * C_z2) := le_max_left _ _
          have hm2 : (c_den⁻¹ * (c_den⁻¹ + 1)) * M_z * C_z2 ≤
              max (1 + 4 * ‖r‖ / c_den + (‖r‖ / c_den) ^ 2)
                ((c_den⁻¹ * (c_den⁻¹ + 1)) * M_z * C_z2) := le_max_right _ _
          have hlin : (1 + 4 * ‖r‖ / c_den + (‖r‖ / c_den) ^ 2) * t +
                ((c_den⁻¹ * (c_den⁻¹ + 1)) * M_z * C_z2) * ‖U_x‖ ≤
              max (1 + 4 * ‖r‖ / c_den + (‖r‖ / c_den) ^ 2)
                ((c_den⁻¹ * (c_den⁻¹ + 1)) * M_z * C_z2) * (t + ‖U_x‖) := by
            nlinarith [norm_nonneg U_x]
          calc ‖A_x‖ ^ 2 * ((1 + 4 * ‖r‖ / c_den + (‖r‖ / c_den) ^ 2) * t +
                  ((c_den⁻¹ * (c_den⁻¹ + 1)) * M_z * C_z2) * ‖U_x‖)
              ≤ ‖A_x‖ ^ 2 * (max (1 + 4 * ‖r‖ / c_den + (‖r‖ / c_den) ^ 2)
                  ((c_den⁻¹ * (c_den⁻¹ + 1)) * M_z * C_z2) * (t + ‖U_x‖)) :=
                mul_le_mul_of_nonneg_left hlin (sq_nonneg _)
            _ = _ := by ring
  -- Part 3: Fourth moment `E_x ‖c‖⁴ ≤ C₄ / t` via max² × 2nd moment
  have hpart3 : ∑ k ∈ S, w k * ‖c k‖ ^ 4 ≤ C₄ / t := by
    have hC2_nn : 0 ≤ C₂ := by
      dsimp only [C₂]
      refine mul_nonneg (sq_nonneg _) (le_trans ?_ (le_max_left _ _))
      positivity
    have hc2_bd : ∑ k ∈ S, w k * ‖c k‖ ^ 2 ≤ ‖A_x‖ ^ 2 + C₂ * (1 + ‖U_x‖) := by
      have habs := (abs_le.mp hpart2).2
      nlinarith
    have hmax2 : ∀ k ∈ S, ‖c k‖ ^ 2 ≤ ((2 + ‖r‖) / c_den) ^ 2 / t := by
      intro k hk
      have h1 : ‖c k‖ ≤ ((2 + ‖r‖) / c_den) / Real.sqrt t := by
        calc ‖c k‖ ≤ ((2 + ‖r‖) / c_den) * lam / Real.sqrt t := (hpt k hk).2.2.2
          _ ≤ ((2 + ‖r‖) / c_den) * 1 / Real.sqrt t := by
              gcongr
          _ = ((2 + ‖r‖) / c_den) / Real.sqrt t := by ring
      have hnn_rhs : 0 ≤ ((2 + ‖r‖) / c_den) / Real.sqrt t := by positivity
      have hsq := sq_le_sq' (by linarith [norm_nonneg (c k)]) h1
      rwa [div_pow, Real.sq_sqrt ht.le] at hsq
    calc ∑ k ∈ S, w k * ‖c k‖ ^ 4
        = ∑ k ∈ S, (w k * ‖c k‖ ^ 2) * ‖c k‖ ^ 2 := Finset.sum_congr rfl fun k _ => by ring
      _ ≤ ∑ k ∈ S, (w k * ‖c k‖ ^ 2) * (((2 + ‖r‖) / c_den) ^ 2 / t) :=
          Finset.sum_le_sum fun k hk =>
            mul_le_mul_of_nonneg_left (hmax2 k hk) (mul_nonneg (hw_nn k hk) (sq_nonneg _))
      _ = (∑ k ∈ S, w k * ‖c k‖ ^ 2) * (((2 + ‖r‖) / c_den) ^ 2 / t) := (Finset.sum_mul _ _ _).symm
      _ ≤ (‖A_x‖ ^ 2 + C₂ * (1 + ‖U_x‖)) * (((2 + ‖r‖) / c_den) ^ 2 / t) :=
          mul_le_mul_of_nonneg_right hc2_bd (by positivity)
      _ = C₄ / t := by dsimp only [C₄]; ring
  exact ⟨hpart1, hpart2, hpart3⟩

/-- Specialization of `heatCoeff_conditional_moments` to the exact binary query law
`heatProb` / `heatDelta`. -/
theorem heatQuery_coeff_moments {b t t_f lam c_den : ℝ} {r G_xx : ℂ}
    (ht : 0 < t) (ht1 : t ≤ 1) (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
    (htf0 : 0 ≤ t_f) (htf : t_f ≤ t ^ 2)
    (hb : b ^ 2 + t = lam ^ 2) (hpos : t_f < lam ^ 2)
    (hcden : 0 < c_den) (hAx_ne : heatA b t r ≠ 0)
    (hden1 : ∀ s : Bool, c_den ≤ ‖1 + 2 * (b : ℂ) * r + r * (heatDelta b lam t_f s : ℂ)‖)
    (hdenG : ∀ s : Bool, c_den ≤ ‖1 + heatXi t (heatDelta b lam t_f s) r * G_xx‖)
    (hdenU : ∀ s : Bool, c_den ≤ ‖1 + heatZ b t (heatDelta b lam t_f s) r * heatDefect b t r G_xx‖) :
    let A_x := heatA b t r
    let U_x := heatDefect b t r G_xx
    let c := fun s => heatCoeff t (heatDelta b lam t_f s) r G_xx
    let M_z : ℝ := 2 + ‖r‖ / c_den
    let C_z2 : ℝ := 2 + 2 * (‖r‖ / c_den) ^ 2
    let C₁ : ℝ := (‖A_x‖ / c_den) * max (‖r‖) C_z2
    let C₂ : ℝ := ‖A_x‖ ^ 2 * max (1 + 4 * ‖r‖ / c_den + (‖r‖ / c_den) ^ 2)
        ((c_den⁻¹ * (c_den⁻¹ + 1)) * M_z * C_z2)
    let C₄ : ℝ := ((2 + ‖r‖) / c_den) ^ 2 * (‖A_x‖ ^ 2 + C₂ * (1 + ‖U_x‖))
    ‖∑ s : Bool, (heatProb b lam t_f s : ℂ) * c s‖ ≤ C₁ * Real.sqrt t * (‖U_x‖ + t) ∧
    |(∑ s : Bool, heatProb b lam t_f s * ‖c s‖ ^ 2) - ‖A_x‖ ^ 2| ≤ C₂ * (t + ‖U_x‖) ∧
    ∑ s : Bool, heatProb b lam t_f s * ‖c s‖ ^ 4 ≤ C₄ / t :=
  heatCoeff_conditional_moments Finset.univ (heatProb b lam t_f) (heatDelta b lam t_f)
    ht ht1 hlam0 hlam1 htf0 htf hb hcden hAx_ne
    (fun s _ => heatProb_nonneg hb (by nlinarith) hpos s)
    (heatProb_sum_one hpos)
    (heatQuery_mean_zero hpos)
    (fun s _ => (heatDelta_conservation hb hpos.le s).1)
    (fun s _ => hden1 s) (fun s _ => hdenG s) (fun s _ => hdenU s)

/-! ### Rank-1 Physical Heat Matrix Update & Observable Increments -/

section ObservableIncrements

variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω]

/-- Rank-1 updated resolvent `G' = G - (ξ / (1 + ξ G_{xx})) E_x(G)`. -/
def heatUpdatedG (G : Matrix Ω Ω ℂ) (x : Ω) (ξ : ℂ) : Matrix Ω Ω ℂ :=
  Matrix.of fun i j => G i j - (ξ / (1 + ξ * G x x)) * (G i x * G x j)

/-- Physical heat diagonal increment vector `(c h_{ix}² / √t)_{i ∈ S_ret}`. -/
def heatDiagIncVec (h : Matrix Ω Ω ℂ) (c : ℂ) (t : ℝ) (x : Ω) (S_ret : Finset Ω) : Ω → ℂ :=
  fun i => if i ∈ S_ret then (c / (Real.sqrt t : ℂ)) * (h i x) ^ 2 else 0

/-- Physical heat frozen-row increment vector `(c h_{ix} h_{xj})_{j ∈ S_ret}`. -/
def heatRowIncVec (h : Matrix Ω Ω ℂ) (c : ℂ) (x i : Ω) (S_ret : Finset Ω) : Ω → ℂ :=
  fun j => if j ∈ S_ret then c * h i x * h x j else 0

/-- Physical heat submatrix increment `(c h_{ix} h_{xj})_{i, j ∈ S_ret}`. -/
def heatSubmatInc (h : Matrix Ω Ω ℂ) (c : ℂ) (x : Ω) (S_ret : Finset Ω) : Matrix Ω Ω ℂ :=
  Matrix.of fun i j => if i ∈ S_ret ∧ j ∈ S_ret then c * h i x * h x j else 0

/-- Exact rank-1 physical heat update on resolvent `G` and rescaled `h = √t G`
(direct wrapper over `sherman_morrison_physical_update`). -/
theorem heatUpdatedG_eq (A G : Matrix Ω Ω ℂ) (hAG : A * G = 1) (x : Ω) (ξ : ℂ)
    {t : ℝ} (ht : 0 < t) (hden : 1 + ξ * G x x ≠ 0) :
    let E_xx : Matrix Ω Ω ℂ := Matrix.of fun i j => if i = x ∧ j = x then 1 else 0
    let c : ℂ := -(ξ / ((Real.sqrt t : ℂ) * (1 + ξ * G x x)))
    (A + ξ • E_xx) * heatUpdatedG G x ξ = 1 ∧
    ∀ i j, (Real.sqrt t : ℂ) * heatUpdatedG G x ξ i j =
      (Real.sqrt t : ℂ) * G i j +
        c * (((Real.sqrt t : ℂ) * G i x) * ((Real.sqrt t : ℂ) * G x j)) :=
  sherman_morrison_physical_update A G hAG x ξ ht hden

omit [Fintype Ω] [DecidableEq Ω] in
/-- Complex-symmetric diagonal increment identity: `G'_{ii} - G_{ii} = (c / √t) h_{ix}²`. -/
theorem heatUpdatedG_diag_eq (G : Matrix Ω Ω ℂ) (hG : Gᵀ = G) (x : Ω) (ξ : ℂ)
    {t : ℝ} (ht : 0 < t) (hden : 1 + ξ * G x x ≠ 0) (i : Ω) :
    let c : ℂ := -(ξ / ((Real.sqrt t : ℂ) * (1 + ξ * G x x)))
    let h_ix : ℂ := (Real.sqrt t : ℂ) * G i x
    heatUpdatedG G x ξ i i - G i i = (c / (Real.sqrt t : ℂ)) * h_ix ^ 2 := by
  intro c h_ix
  have hsym : G x i = G i x := congrFun (congrFun hG i) x
  have hsqt : (Real.sqrt t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr ht).ne'
  simp only [heatUpdatedG, Matrix.of_apply, hsym, c, h_ix]
  field_simp [hsqt, hden]
  ring

/-- Joint diagonal `ℓ²` increment bound:
`‖(c h_{ix}² / √t)_{i ∈ S_ret}‖_2 ≤ (‖c‖ / √t) · (∑_i ‖h_{ix}‖⁴)^{1/2}`. -/
theorem lpNorm2_heatDiagIncVec_le (h : Matrix Ω Ω ℂ) (c : ℂ) {t : ℝ} (ht : 0 < t)
    (x : Ω) (S_ret : Finset Ω) :
    lpNorm2 (heatDiagIncVec h c t x S_ret) ≤
      (‖c‖ / Real.sqrt t) * Real.sqrt (∑ i : Ω, ‖h i x‖ ^ 4) := by
  have hsqt : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
  unfold lpNorm2
  rw [← Real.sqrt_sq (div_nonneg (norm_nonneg c) hsqt.le),
    ← Real.sqrt_mul (sq_nonneg _)]
  refine Real.sqrt_le_sqrt ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  dsimp only [heatDiagIncVec]
  by_cases hi : i ∈ S_ret
  · simp only [hi, ↓reduceIte, norm_mul, norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hsqt, mul_pow, div_pow]
    ring_nf; rfl
  · simp only [hi, ↓reduceIte, norm_zero, zero_pow two_ne_zero]
    positivity

/-- Frozen-row `ℓ²` increment bound:
`‖(c h_{ix} h_{xj})_{j ∈ S_ret}‖_2 ≤ ‖c‖ · ‖h_{ix}‖ · ‖h_{x,·}‖_2`. -/
theorem lpNorm2_heatRowIncVec_le (h : Matrix Ω Ω ℂ) (c : ℂ) (x i : Ω) (S_ret : Finset Ω) :
    lpNorm2 (heatRowIncVec h c x i S_ret) ≤ ‖c‖ * ‖h i x‖ * lpNorm2 (fun j => h x j) := by
  unfold lpNorm2
  rw [← Real.sqrt_sq (mul_nonneg (norm_nonneg c) (norm_nonneg (h i x))),
    ← Real.sqrt_mul (sq_nonneg _)]
  refine Real.sqrt_le_sqrt ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  dsimp only [heatRowIncVec]
  by_cases hj : j ∈ S_ret
  · simp only [hj, ↓reduceIte, norm_mul, mul_pow]; ring_nf; rfl
  · simp only [hj, ↓reduceIte, norm_zero, zero_pow two_ne_zero]; positivity

/-- Frozen-row `ℓ⁴` increment bound:
`‖(c h_{ix} h_{xj})_{j ∈ S_ret}‖_4 ≤ ‖c‖ · ‖h_{ix}‖ · ‖h_{x,·}‖_4`. -/
theorem lpNorm4_heatRowIncVec_le (h : Matrix Ω Ω ℂ) (c : ℂ) (x i : Ω) (S_ret : Finset Ω) :
    lpNorm4 (heatRowIncVec h c x i S_ret) ≤ ‖c‖ * ‖h i x‖ * lpNorm4 (fun j => h x j) := by
  have h1 : (lpNorm4 (heatRowIncVec h c x i S_ret)) ^ 4 ≤
      (‖c‖ * ‖h i x‖ * lpNorm4 (fun j => h x j)) ^ 4 := by
    have hlhs : (lpNorm4 (heatRowIncVec h c x i S_ret)) ^ 4 =
        ∑ j : Ω, ‖heatRowIncVec h c x i S_ret j‖ ^ 4 := by
      unfold lpNorm4
      calc (Real.sqrt (Real.sqrt (∑ j : Ω, ‖heatRowIncVec h c x i S_ret j‖ ^ 4))) ^ 4
          = ((Real.sqrt (Real.sqrt (∑ j : Ω, ‖heatRowIncVec h c x i S_ret j‖ ^ 4))) ^ 2) ^ 2 := by
            ring
        _ = ∑ j : Ω, ‖heatRowIncVec h c x i S_ret j‖ ^ 4 := by
            rw [Real.sq_sqrt (Real.sqrt_nonneg _),
              Real.sq_sqrt (Finset.sum_nonneg fun _ _ => by positivity)]
    have hrhs : (‖c‖ * ‖h i x‖ * lpNorm4 (fun j => h x j)) ^ 4 =
        (‖c‖ * ‖h i x‖) ^ 4 * ∑ j : Ω, ‖h x j‖ ^ 4 := by
      rw [mul_pow]
      congr 1
      unfold lpNorm4
      calc (Real.sqrt (Real.sqrt (∑ j : Ω, ‖h x j‖ ^ 4))) ^ 4
          = ((Real.sqrt (Real.sqrt (∑ j : Ω, ‖h x j‖ ^ 4))) ^ 2) ^ 2 := by ring
        _ = ∑ j : Ω, ‖h x j‖ ^ 4 := by
            rw [Real.sq_sqrt (Real.sqrt_nonneg _),
              Real.sq_sqrt (Finset.sum_nonneg fun _ _ => by positivity)]
    rw [hlhs, hrhs, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    dsimp only [heatRowIncVec]
    by_cases hj : j ∈ S_ret
    · simp only [hj, ↓reduceIte, norm_mul, mul_pow]; ring_nf; rfl
    · simp only [hj, ↓reduceIte, norm_zero, zero_pow (by norm_num : 4 ≠ 0)]; positivity
  exact le_of_pow_le_pow_left₀ (by norm_num : 4 ≠ 0)
    (mul_nonneg (mul_nonneg (norm_nonneg c) (norm_nonneg _)) (Real.sqrt_nonneg _)) h1

/-- Full submatrix Hilbert–Schmidt increment bound:
`‖(c h_{ix} h_{xj})_{i,j ∈ S_ret}‖_HS ≤ ‖c‖ · ‖h_{·,x}‖_2 · ‖h_{x,·}‖_2`. -/
theorem hsNorm_heatSubmatInc_le (h : Matrix Ω Ω ℂ) (c : ℂ) (x : Ω) (S_ret : Finset Ω) :
    hsNorm (heatSubmatInc h c x S_ret) ≤
      ‖c‖ * lpNorm2 (fun i => h i x) * lpNorm2 (fun j => h x j) := by
  have hsq : hsNormSq (heatSubmatInc h c x S_ret) ≤
      (‖c‖ * lpNorm2 (fun i => h i x) * lpNorm2 (fun j => h x j)) ^ 2 := by
    have hrhs : (‖c‖ * lpNorm2 (fun i => h i x) * lpNorm2 (fun j => h x j)) ^ 2 =
        ‖c‖ ^ 2 * (∑ i : Ω, ‖h i x‖ ^ 2) * (∑ j : Ω, ‖h x j‖ ^ 2) := by
      rw [mul_pow, mul_pow, lpNorm2, lpNorm2,
        Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
        Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    have hrhs2 : ‖c‖ ^ 2 * (∑ i : Ω, ‖h i x‖ ^ 2) * (∑ j : Ω, ‖h x j‖ ^ 2) =
        ∑ i : Ω, ∑ j : Ω, ‖c‖ ^ 2 * ‖h i x‖ ^ 2 * ‖h x j‖ ^ 2 := by
      calc ‖c‖ ^ 2 * (∑ i : Ω, ‖h i x‖ ^ 2) * (∑ j : Ω, ‖h x j‖ ^ 2)
          = (∑ i : Ω, ‖c‖ ^ 2 * ‖h i x‖ ^ 2) * (∑ j : Ω, ‖h x j‖ ^ 2) := by
            congr 1; exact Finset.mul_sum _ _ _
        _ = ∑ i : Ω, (‖c‖ ^ 2 * ‖h i x‖ ^ 2) * (∑ j : Ω, ‖h x j‖ ^ 2) := Finset.sum_mul _ _ _
        _ = ∑ i : Ω, ∑ j : Ω, ‖c‖ ^ 2 * ‖h i x‖ ^ 2 * ‖h x j‖ ^ 2 :=
            Finset.sum_congr rfl fun i _ => Finset.mul_sum _ _ _
    rw [hrhs, hrhs2]
    unfold hsNormSq
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    simp only [heatSubmatInc, Matrix.of_apply]
    by_cases hij : i ∈ S_ret ∧ j ∈ S_ret
    · simp only [hij, and_self, ↓reduceIte, norm_mul, mul_pow]; exact le_rfl
    · simp only [hij, ↓reduceIte, norm_zero, zero_pow two_ne_zero]; positivity
  exact (Real.sqrt_le_iff).mpr
    ⟨mul_nonneg (mul_nonneg (norm_nonneg c) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _), hsq⟩

/-- Deterministic column sum Cauchy–Schwarz bound:
`∑_{x ∈ S} |h_{ix}|² ≤ √(|S| · ∑_{x ∈ S} |h_{ix}|⁴)`. -/
theorem deterministic_column_sum_sq_le {α : Type*} (S : Finset α) (f : α → ℂ) :
    ∑ x ∈ S, ‖f x‖ ^ 2 ≤ Real.sqrt ((S.card : ℝ) * ∑ x ∈ S, ‖f x‖ ^ 4) := by
  refine Real.le_sqrt_of_sq_le ?_
  have hcs := real_sum_mul_sq_le S (fun _ => (1 : ℝ)) (fun x => ‖f x‖ ^ 2)
  simpa [show ∀ x, (‖f x‖ ^ 2) ^ 2 = ‖f x‖ ^ 4 by intro x; ring] using hcs

/-- Two-factor spatial weight splitting:
if `0 ≤ d_ij ≤ d_ix + d_xj`, then `(1 + d_ij)^b ≤ 2^b · max((1 + d_ix)^b, (1 + d_xj)^b)`. -/
theorem spatial_weight_two_factor_le {d_ij d_ix d_xj b : ℝ}
    (h0 : 0 ≤ d_ij) (h1 : 0 ≤ d_ix) (h2 : 0 ≤ d_xj) (htri : d_ij ≤ d_ix + d_xj) (hb : 0 ≤ b) :
    (1 + d_ij) ^ b ≤ (2 : ℝ) ^ b * max ((1 + d_ix) ^ b) ((1 + d_xj) ^ b) := by
  have hmax : 1 + d_ij ≤ 2 * max (1 + d_ix) (1 + d_xj) := by
    have ha : 1 + d_ix ≤ max (1 + d_ix) (1 + d_xj) := le_max_left _ _
    have hc : 1 + d_xj ≤ max (1 + d_ix) (1 + d_xj) := le_max_right _ _
    linarith
  have hnn : 0 ≤ max (1 + d_ix) (1 + d_xj) := le_trans (by linarith) (le_max_left _ _)
  calc (1 + d_ij) ^ b
      ≤ (2 * max (1 + d_ix) (1 + d_xj)) ^ b := Real.rpow_le_rpow (by linarith) hmax hb
    _ = (2 : ℝ) ^ b * (max (1 + d_ix) (1 + d_xj)) ^ b := Real.mul_rpow zero_le_two hnn
    _ = (2 : ℝ) ^ b * max ((1 + d_ix) ^ b) ((1 + d_xj) ^ b) := by
        congr 1
        rcases le_total (1 + d_ix) (1 + d_xj) with hle | hle
        · rw [max_eq_right hle, max_eq_right (Real.rpow_le_rpow (by linarith) hle hb)]
        · rw [max_eq_left hle, max_eq_left (Real.rpow_le_rpow (by linarith) hle hb)]

end ObservableIncrements

/-! ### Reversal-Count Exponential Supermartingale Tail -/

section ReversalCountTail

/-- Elementary exponential bound for a `[0, 1]`-valued variable:
`exp(u) ≤ 1 + (e - 1) u` for all `0 ≤ u ≤ 1`. -/
lemma exp_le_one_add_e_sub_one_mul {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    Real.exp u ≤ 1 + (Real.exp 1 - 1) * u := by
  have hconv := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (1 : ℝ))
    (show (0 : ℝ) ≤ 1 - u by linarith) hu0 (by ring)
  simp only [smul_eq_mul, mul_zero, zero_add, mul_one, Real.exp_zero] at hconv
  linarith

/-- **Iterated Reversal-Count MGF & Tail Bound:**
For adapted `[0, 1]`-valued indicators `I_k` with conditional mean `E[I_k | ℱ_k] ≤ p`,
`E[exp(∑_{k < n} I_k)] ≤ exp((e - 1) n p)` and
`μ {ω | M ≤ ∑_{k < n} I_k ω} ≤ exp((e - 1) n p - M)`. -/
theorem reversal_count_mgf_and_tail {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    (ℱ : ℕ → MeasurableSpace Ω) (hℱ_mono : Monotone ℱ)
    (n : ℕ) (hℱ_le : ∀ k ≤ n, ℱ k ≤ mΩ)
    (I : ℕ → Ω → ℝ) {p M : ℝ}
    (hI_meas : ∀ k < n, StronglyMeasurable[ℱ (k + 1)] (I k))
    (hI_01 : ∀ k < n, ∀ ω, 0 ≤ I k ω ∧ I k ω ≤ 1)
    (hI_cond : ∀ k < n, ∀ᵐ ω ∂μ, μ[I k | ℱ k] ω ≤ p) :
    (∫ ω, Real.exp (∑ k ∈ Finset.range n, I k ω) ∂μ) ≤
      Real.exp ((Real.exp 1 - 1) * (n : ℝ) * p) ∧
    μ {ω | M ≤ ∑ k ∈ Finset.range n, I k ω} ≤
      ENNReal.ofReal (Real.exp ((Real.exp 1 - 1) * (n : ℝ) * p - M)) := by
  have he1_nn : 0 ≤ Real.exp 1 - 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hS_meas : ∀ m ≤ n, StronglyMeasurable[ℱ m] (fun ω => ∑ k ∈ Finset.range m, I k ω) := by
    intro m hm
    induction m with
    | zero => simpa using (stronglyMeasurable_const : StronglyMeasurable[ℱ 0] (fun _ : Ω => (0 : ℝ)))
    | succ m ih =>
      have hmn : m < n := Nat.lt_of_succ_le hm
      have h1 : StronglyMeasurable[ℱ (m + 1)] (fun ω => ∑ k ∈ Finset.range m, I k ω) :=
        (ih hmn.le).mono (hℱ_mono (Nat.le_succ m))
      have h2 : StronglyMeasurable[ℱ (m + 1)] (I m) := hI_meas m hmn
      have heq : (fun ω => ∑ k ∈ Finset.range (m + 1), I k ω) =
          (fun ω => ∑ k ∈ Finset.range m, I k ω) + I m := by
        funext ω; simp [Finset.sum_range_succ]
      rw [heq]; exact h1.add h2
  have hS_bd : ∀ m ≤ n, ∀ ω, 0 ≤ ∑ k ∈ Finset.range m, I k ω ∧
      ∑ k ∈ Finset.range m, I k ω ≤ (m : ℝ) := by
    intro m hm ω
    constructor
    · exact Finset.sum_nonneg fun k hk => (hI_01 k (lt_of_lt_of_le (Finset.mem_range.mp hk) hm) ω).1
    · calc ∑ k ∈ Finset.range m, I k ω
          ≤ ∑ _k ∈ Finset.range m, (1 : ℝ) :=
            Finset.sum_le_sum fun k hk => (hI_01 k (lt_of_lt_of_le (Finset.mem_range.mp hk) hm) ω).2
        _ = (m : ℝ) := by simp
  have hexp_int : ∀ m ≤ n,
      Integrable (fun ω => Real.exp (∑ k ∈ Finset.range m, I k ω)) μ := by
    intro m hm
    refine Integrable.of_bound
      ((Real.continuous_exp.comp_stronglyMeasurable ((hS_meas m hm).mono (hℱ_le m hm)))).aestronglyMeasurable
      (Real.exp (m : ℝ)) (Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_exp.mpr (hS_bd m hm ω).2
  have hmgf : ∀ m ≤ n,
      ∫ ω, Real.exp (∑ k ∈ Finset.range m, I k ω) ∂μ ≤
        Real.exp ((Real.exp 1 - 1) * (m : ℝ) * p) := by
    intro m hm
    induction m with
    | zero =>
      simp [Measure.real, measure_univ]
    | succ m ih =>
      have hmn : m < n := Nat.lt_of_succ_le hm
      let E_m : Ω → ℝ := fun ω => Real.exp (∑ k ∈ Finset.range m, I k ω)
      have hEm_meas_Fm : StronglyMeasurable[ℱ m] E_m :=
        Real.continuous_exp.comp_stronglyMeasurable (hS_meas m hmn.le)
      have hEm_int : Integrable E_m μ := hexp_int m hmn.le
      have hIm_int : Integrable (I m) μ :=
        Integrable.of_bound ((hI_meas m hmn).mono (hℱ_le (m + 1) hm)).aestronglyMeasurable 1
          (Eventually.of_forall fun ω => by
            rw [Real.norm_eq_abs, abs_of_nonneg (hI_01 m hmn ω).1]; exact (hI_01 m hmn ω).2)
      have hEmIm_int : Integrable (fun ω => E_m ω * I m ω) μ :=
        Integrable.of_bound
          ((hEm_meas_Fm.mono (hℱ_le m hmn.le)).mul
            ((hI_meas m hmn).mono (hℱ_le (m + 1) hm))).aestronglyMeasurable
          (Real.exp (m : ℝ)) (Eventually.of_forall fun ω => by
            rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _),
              abs_of_nonneg (hI_01 m hmn ω).1]
            calc E_m ω * I m ω ≤ Real.exp (m : ℝ) * 1 :=
                  mul_le_mul (Real.exp_le_exp.mpr (hS_bd m hmn.le ω).2) (hI_01 m hmn ω).2
                    (hI_01 m hmn ω).1 (Real.exp_pos _).le
              _ = Real.exp (m : ℝ) := mul_one _)
      have hpt : ∀ ω, Real.exp (∑ k ∈ Finset.range (m + 1), I k ω) ≤
          E_m ω + (Real.exp 1 - 1) * (E_m ω * I m ω) := by
        intro ω
        rw [Finset.sum_range_succ, Real.exp_add]
        have hstep := exp_le_one_add_e_sub_one_mul (hI_01 m hmn ω).1 (hI_01 m hmn ω).2
        have hmul := mul_le_mul_of_nonneg_left hstep (Real.exp_pos (∑ k ∈ Finset.range m, I k ω)).le
        dsimp only [E_m]; linarith
      have hpull := condExp_mul_of_stronglyMeasurable_left hEm_meas_Fm hEmIm_int hIm_int
      have hcond_int : ∫ ω, E_m ω * I m ω ∂μ ≤ p * ∫ ω, E_m ω ∂μ := by
        rw [← integral_condExp (hℱ_le m hmn.le)]
        calc ∫ ω, μ[fun ω => E_m ω * I m ω | ℱ m] ω ∂μ
            ≤ ∫ ω, E_m ω * p ∂μ := by
              refine integral_mono_ae integrable_condExp (hEm_int.mul_const p) ?_
              filter_upwards [hpull, hI_cond m hmn] with ω h1 h2
              change μ[E_m * I m | ℱ m] ω ≤ _
              rw [h1]
              exact mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le
          _ = p * ∫ ω, E_m ω ∂μ := by rw [integral_mul_const, mul_comm]
      have h1 : ∫ ω, Real.exp (∑ k ∈ Finset.range (m + 1), I k ω) ∂μ ≤
          (1 + (Real.exp 1 - 1) * p) * ∫ ω, E_m ω ∂μ := by
        have hmono := integral_mono (hexp_int (m + 1) hm)
          (hEm_int.add (hEmIm_int.const_mul (Real.exp 1 - 1))) hpt
        simp only [Pi.add_apply] at hmono
        rw [integral_add hEm_int (hEmIm_int.const_mul (Real.exp 1 - 1)), integral_const_mul] at hmono
        nlinarith
      have hEm_nn : 0 ≤ ∫ ω, E_m ω ∂μ := integral_nonneg fun _ => (Real.exp_pos _).le
      calc ∫ ω, Real.exp (∑ k ∈ Finset.range (m + 1), I k ω) ∂μ
          ≤ Real.exp ((Real.exp 1 - 1) * p) * ∫ ω, E_m ω ∂μ := by
            have hle := Real.add_one_le_exp ((Real.exp 1 - 1) * p)
            nlinarith
        _ ≤ Real.exp ((Real.exp 1 - 1) * p) * Real.exp ((Real.exp 1 - 1) * (m : ℝ) * p) :=
            mul_le_mul_of_nonneg_left (ih hmn.le) (Real.exp_pos _).le
        _ = Real.exp ((Real.exp 1 - 1) * ((m + 1 : ℕ) : ℝ) * p) := by
            rw [← Real.exp_add]; congr 1; push_cast; ring
  have hmgf_n := hmgf n le_rfl
  refine ⟨hmgf_n, ?_⟩
  let A : Set Ω := {ω | M ≤ ∑ k ∈ Finset.range n, I k ω}
  have hA_meas : MeasurableSet A :=
    measurableSet_le measurable_const ((hS_meas n le_rfl).mono (hℱ_le n le_rfl)).measurable
  have hmarkov : Real.exp M * μ.real A ≤ Real.exp ((Real.exp 1 - 1) * (n : ℝ) * p) := by
    have hlow : Real.exp M * μ.real A = ∫ _ in A, Real.exp M ∂μ := by
      rw [setIntegral_const, smul_eq_mul, mul_comm]
    rw [hlow]
    calc ∫ _ in A, Real.exp M ∂μ
        ≤ ∫ ω in A, Real.exp (∑ k ∈ Finset.range n, I k ω) ∂μ :=
          setIntegral_mono_on (integrableOn_const (measure_ne_top μ A))
            (hexp_int n le_rfl).integrableOn hA_meas fun ω hω => Real.exp_le_exp.mpr hω
      _ ≤ ∫ ω, Real.exp (∑ k ∈ Finset.range n, I k ω) ∂μ :=
          setIntegral_le_integral (hexp_int n le_rfl)
            (Eventually.of_forall fun _ => (Real.exp_pos _).le)
      _ ≤ Real.exp ((Real.exp 1 - 1) * (n : ℝ) * p) := hmgf_n
  have hreal : μ.real A ≤ Real.exp ((Real.exp 1 - 1) * (n : ℝ) * p - M) := by
    rw [Real.exp_sub, le_div_iff₀ (Real.exp_pos M), mul_comm]
    exact hmarkov
  rw [← ENNReal.ofReal_toReal (measure_ne_top μ A)]
  exact ENNReal.ofReal_le_ofReal hreal

end ReversalCountTail

end PhysicalHeatUpdate

/-!
================================================================================
## Section 2: Full Pinelis `ℓ²` and `ℓ⁴` Banach-Space Freedman Inequality

================================================================================
-/

section PinelisFreedman

section LpNormToolkit

variable {ι : Type*} [Fintype ι]

lemma lpNorm2_nonneg (x : ι → ℂ) : 0 ≤ lpNorm2 x := Real.sqrt_nonneg _
lemma lpNorm4_nonneg (x : ι → ℂ) : 0 ≤ lpNorm4 x := Real.sqrt_nonneg _

lemma lpNorm2_zero : lpNorm2 (0 : ι → ℂ) = 0 := by simp [lpNorm2]
lemma lpNorm4_zero : lpNorm4 (0 : ι → ℂ) = 0 := by simp [lpNorm4]

lemma lpNorm2_sq (x : ι → ℂ) : (lpNorm2 x) ^ 2 = ∑ i : ι, ‖x i‖ ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)

lemma lpNorm4_pow4 (x : ι → ℂ) : (lpNorm4 x) ^ 4 = ∑ i : ι, ‖x i‖ ^ 4 := by
  unfold lpNorm4
  calc (Real.sqrt (Real.sqrt (∑ i : ι, ‖x i‖ ^ 4))) ^ 4
      = ((Real.sqrt (Real.sqrt (∑ i : ι, ‖x i‖ ^ 4))) ^ 2) ^ 2 := by ring
    _ = ∑ i : ι, ‖x i‖ ^ 4 := by
        rw [Real.sq_sqrt (Real.sqrt_nonneg _),
          Real.sq_sqrt (Finset.sum_nonneg fun _ _ => by positivity)]

lemma lpNorm2_add_le (x y : ι → ℂ) : lpNorm2 (x + y) ≤ lpNorm2 x + lpNorm2 y :=
  vecNorm_add_le x y

/-- Triangle inequality for `lpNorm4` proved via double Cauchy–Schwarz (zero `rpow`). -/
lemma lpNorm4_add_le (x y : ι → ℂ) : lpNorm4 (x + y) ≤ lpNorm4 x + lpNorm4 y := by
  by_cases h0 : lpNorm4 (x + y) = 0
  · rw [h0]; exact add_nonneg (lpNorm4_nonneg x) (lpNorm4_nonneg y)
  · have hc_pos : 0 < lpNorm4 (x + y) := lt_of_le_of_ne (lpNorm4_nonneg _) (Ne.symm h0)
    have hholder : ∀ u : ι → ℂ,
        ∑ i : ι, ‖u i‖ * ‖(x + y) i‖ ^ 3 ≤ lpNorm4 u * (lpNorm4 (x + y)) ^ 3 := by
      intro u
      have hcs1 := real_sum_mul_sq_le Finset.univ (fun i => ‖u i‖ * ‖(x + y) i‖)
        (fun i => ‖(x + y) i‖ ^ 2)
      have hcs2 := real_sum_mul_sq_le Finset.univ (fun i => ‖u i‖ ^ 2)
        (fun i => ‖(x + y) i‖ ^ 2)
      have h1_rw : ∑ i : ι, (‖u i‖ * ‖(x + y) i‖) * ‖(x + y) i‖ ^ 2 =
          ∑ i : ι, ‖u i‖ * ‖(x + y) i‖ ^ 3 := Finset.sum_congr rfl fun _ _ => by ring
      have h2_rw : ∑ i : ι, (‖u i‖ * ‖(x + y) i‖) ^ 2 =
          ∑ i : ι, ‖u i‖ ^ 2 * ‖(x + y) i‖ ^ 2 := Finset.sum_congr rfl fun _ _ => by ring
      have h3_rw : ∑ i : ι, (‖(x + y) i‖ ^ 2) ^ 2 = (lpNorm4 (x + y)) ^ 4 := by
        rw [lpNorm4_pow4]; exact Finset.sum_congr rfl fun _ _ => by ring
      have h4_rw : ∑ i : ι, (‖u i‖ ^ 2) ^ 2 = (lpNorm4 u) ^ 4 := by
        rw [lpNorm4_pow4]; exact Finset.sum_congr rfl fun _ _ => by ring
      rw [h1_rw, h2_rw, h3_rw] at hcs1
      rw [h4_rw, h3_rw] at hcs2
      have hpow4 : (∑ i : ι, ‖u i‖ * ‖(x + y) i‖ ^ 3) ^ 4 ≤
          (lpNorm4 u * (lpNorm4 (x + y)) ^ 3) ^ 4 := by
        calc (∑ i : ι, ‖u i‖ * ‖(x + y) i‖ ^ 3) ^ 4
            = ((∑ i : ι, ‖u i‖ * ‖(x + y) i‖ ^ 3) ^ 2) ^ 2 := by ring
          _ ≤ ((∑ i : ι, ‖u i‖ ^ 2 * ‖(x + y) i‖ ^ 2) * (lpNorm4 (x + y)) ^ 4) ^ 2 :=
              pow_le_pow_left₀ (sq_nonneg _) hcs1 2
          _ = (∑ i : ι, ‖u i‖ ^ 2 * ‖(x + y) i‖ ^ 2) ^ 2 * ((lpNorm4 (x + y)) ^ 4) ^ 2 :=
              mul_pow _ _ 2
          _ ≤ ((lpNorm4 u) ^ 4 * (lpNorm4 (x + y)) ^ 4) * ((lpNorm4 (x + y)) ^ 4) ^ 2 :=
              mul_le_mul_of_nonneg_right hcs2 (sq_nonneg _)
          _ = (lpNorm4 u * (lpNorm4 (x + y)) ^ 3) ^ 4 := by ring
      exact le_of_pow_le_pow_left₀ (by norm_num : 4 ≠ 0)
        (mul_nonneg (lpNorm4_nonneg u) (pow_nonneg hc_pos.le 3)) hpow4
    have hsum : (lpNorm4 (x + y)) ^ 4 ≤ (lpNorm4 x + lpNorm4 y) * (lpNorm4 (x + y)) ^ 3 := by
      rw [lpNorm4_pow4]
      calc ∑ i : ι, ‖(x + y) i‖ ^ 4
          = ∑ i : ι, ‖(x + y) i‖ * ‖(x + y) i‖ ^ 3 := Finset.sum_congr rfl fun _ _ => by ring
        _ ≤ ∑ i : ι, (‖x i‖ + ‖y i‖) * ‖(x + y) i‖ ^ 3 :=
            Finset.sum_le_sum fun i _ =>
              mul_le_mul_of_nonneg_right (norm_add_le (x i) (y i)) (by positivity)
        _ = (∑ i : ι, ‖x i‖ * ‖(x + y) i‖ ^ 3) + (∑ i : ι, ‖y i‖ * ‖(x + y) i‖ ^ 3) := by
            simp_rw [add_mul, Finset.sum_add_distrib]
        _ ≤ lpNorm4 x * (lpNorm4 (x + y)) ^ 3 + lpNorm4 y * (lpNorm4 (x + y)) ^ 3 :=
            add_le_add (hholder x) (hholder y)
        _ = (lpNorm4 x + lpNorm4 y) * (lpNorm4 (x + y)) ^ 3 := by ring
    have hc3_pos : 0 < (lpNorm4 (x + y)) ^ 3 := pow_pos hc_pos 3
    have : lpNorm4 (x + y) * (lpNorm4 (x + y)) ^ 3 ≤
        (lpNorm4 x + lpNorm4 y) * (lpNorm4 (x + y)) ^ 3 := by
      simpa [show lpNorm4 (x + y) * (lpNorm4 (x + y)) ^ 3 = (lpNorm4 (x + y)) ^ 4 by ring] using hsum
    exact le_of_mul_le_mul_right this hc3_pos

lemma norm_coord_le_lpNorm2 (x : ι → ℂ) (i : ι) : ‖x i‖ ≤ lpNorm2 x := by
  have h : ‖x i‖ ^ 2 ≤ (lpNorm2 x) ^ 2 := by
    rw [lpNorm2_sq]
    exact Finset.single_le_sum (f := fun j => ‖x j‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  exact le_of_sq_le_sq h (lpNorm2_nonneg x)

lemma norm_coord_le_lpNorm4 (x : ι → ℂ) (i : ι) : ‖x i‖ ≤ lpNorm4 x := by
  have h : ‖x i‖ ^ 4 ≤ (lpNorm4 x) ^ 4 := by
    rw [lpNorm4_pow4]
    exact Finset.single_le_sum (f := fun j => ‖x j‖ ^ 4) (fun _ _ => by positivity) (Finset.mem_univ i)
  exact le_of_pow_le_pow_left₀ (by norm_num : 4 ≠ 0) (lpNorm4_nonneg x) h

lemma continuous_lpNorm2 : Continuous (lpNorm2 : (ι → ℂ) → ℝ) := by
  unfold lpNorm2; fun_prop

lemma continuous_lpNorm4 : Continuous (lpNorm4 : (ι → ℂ) → ℝ) := by
  unfold lpNorm4; fun_prop

lemma r2Eps_pos_of_eps_pos (x v : ι → ℂ) {ε : ℝ} (hε : 0 < ε) (s : ℝ) :
    0 < r2Eps x v ε s := by
  unfold r2Eps
  refine Real.sqrt_pos.mpr ?_
  have h1 : 0 ≤ ∑ i : ι, ‖x i + (s : ℂ) * v i‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  positivity

lemma r4Eps_pos_of_eps_pos (x v : ι → ℂ) {ε : ℝ} (hε : 0 < ε) (s : ℝ) :
    0 < r4Eps x v ε s := by
  unfold r4Eps
  refine Real.sqrt_pos.mpr (Real.sqrt_pos.mpr ?_)
  have h1 : 0 ≤ ∑ i : ι, ‖x i + (s : ℂ) * v i‖ ^ 4 := Finset.sum_nonneg fun _ _ => by positivity
  positivity

lemma r2Eps_ge_eps (x v : ι → ℂ) {ε : ℝ} (hε : 0 ≤ ε) (s : ℝ) :
    ε ≤ r2Eps x v ε s := by
  unfold r2Eps
  have hsum_nn : 0 ≤ ∑ i : ι, ‖x i + (s : ℂ) * v i‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  calc ε = Real.sqrt (ε ^ 2) := (Real.sqrt_sq hε).symm
    _ ≤ Real.sqrt ((∑ i : ι, ‖x i + (s : ℂ) * v i‖ ^ 2) + ε ^ 2) :=
        Real.sqrt_le_sqrt (by linarith)

lemma r4Eps_ge_eps (x v : ι → ℂ) {ε : ℝ} (hε : 0 ≤ ε) (s : ℝ) :
    ε ≤ r4Eps x v ε s := by
  unfold r4Eps
  calc ε = Real.sqrt (Real.sqrt (ε ^ 4)) := by
        rw [show ε ^ 4 = (ε ^ 2) ^ 2 by ring, Real.sqrt_sq (sq_nonneg ε), Real.sqrt_sq hε]
    _ ≤ Real.sqrt (Real.sqrt ((∑ i : ι, ‖x i + (s : ℂ) * v i‖ ^ 4) + ε ^ 4)) :=
        Real.sqrt_le_sqrt (Real.sqrt_le_sqrt (by
          linarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) =>
            (by positivity : 0 ≤ ‖x i + (s : ℂ) * v i‖ ^ 4)]))

lemma lpNorm2_le_r2Eps0 (x : ι → ℂ) (ε : ℝ) : lpNorm2 x ≤ r2Eps x 0 ε 0 := by
  unfold lpNorm2 r2Eps
  refine Real.sqrt_le_sqrt ?_
  simp only [Complex.ofReal_zero, zero_mul, add_zero]
  linarith [sq_nonneg ε]

lemma lpNorm4_le_r4Eps0 (x : ι → ℂ) (ε : ℝ) : lpNorm4 x ≤ r4Eps x 0 ε 0 := by
  unfold lpNorm4 r4Eps
  refine Real.sqrt_le_sqrt (Real.sqrt_le_sqrt ?_)
  simp only [Complex.ofReal_zero, zero_mul, add_zero]
  linarith [show 0 ≤ ε ^ 4 by positivity]

lemma r2Eps_zero_le_add_eps (x : ι → ℂ) {ε : ℝ} (hε : 0 ≤ ε) :
    r2Eps x 0 ε 0 ≤ lpNorm2 x + ε := by
  unfold r2Eps lpNorm2
  refine (Real.sqrt_le_iff).mpr ⟨add_nonneg (Real.sqrt_nonneg _) hε, ?_⟩
  simp only [Complex.ofReal_zero, zero_mul, add_zero]
  have hsq : (Real.sqrt (∑ i : ι, ‖x i‖ ^ 2)) ^ 2 = ∑ i : ι, ‖x i‖ ^ 2 :=
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  nlinarith [Real.sqrt_nonneg (∑ i : ι, ‖x i‖ ^ 2)]

lemma r4Eps_zero_le_add_eps (x : ι → ℂ) {ε : ℝ} (hε : 0 ≤ ε) :
    r4Eps x 0 ε 0 ≤ lpNorm4 x + ε := by
  have hpow : (r4Eps x 0 ε 0) ^ 4 ≤ (lpNorm4 x + ε) ^ 4 := by
    have hlhs : (r4Eps x 0 ε 0) ^ 4 = (∑ i : ι, ‖x i‖ ^ 4) + ε ^ 4 := by
      unfold r4Eps
      simp only [Complex.ofReal_zero, zero_mul, add_zero]
      calc (Real.sqrt (Real.sqrt ((∑ i : ι, ‖x i‖ ^ 4) + ε ^ 4))) ^ 4
          = ((Real.sqrt (Real.sqrt ((∑ i : ι, ‖x i‖ ^ 4) + ε ^ 4))) ^ 2) ^ 2 := by ring
        _ = (∑ i : ι, ‖x i‖ ^ 4) + ε ^ 4 := by
            rw [Real.sq_sqrt (Real.sqrt_nonneg _),
              Real.sq_sqrt (add_nonneg (Finset.sum_nonneg fun _ _ => by positivity) (by positivity))]
    rw [hlhs, ← lpNorm4_pow4 x]
    have ha := lpNorm4_nonneg x
    nlinarith [pow_nonneg ha 2, pow_nonneg ha 3, sq_nonneg ε, pow_nonneg hε 3]
  exact le_of_pow_le_pow_left₀ (by norm_num : 4 ≠ 0) (add_nonneg (lpNorm4_nonneg x) hε) hpow

/-- Monotonicity of `Real.cosh` on `[0, ∞)`. -/
lemma cosh_le_cosh_of_nonneg {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    Real.cosh a ≤ Real.cosh b := by
  have hmono : MonotoneOn Real.cosh (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun x _ => (hasDerivAt_real_cosh x).continuousAt.continuousWithinAt)
      (fun x _ => (hasDerivAt_real_cosh x).differentiableAt.differentiableWithinAt)
      (fun x hx => by
        rw [(hasDerivAt_real_cosh x).deriv, Real.sinh_eq]
        have hx0 : 0 ≤ x := le_of_lt (by simpa [interior_Ici] using hx)
        linarith [Real.exp_le_exp.mpr (by linarith : -x ≤ x)])
  exact hmono (Set.mem_Ici.mpr ha) (Set.mem_Ici.mpr (ha.trans hab)) hab

lemma half_exp_le_cosh (a : ℝ) : (1 / 2 : ℝ) * Real.exp a ≤ Real.cosh a := by
  rw [Real.cosh_eq]
  linarith [Real.exp_pos (-a)]

/-- Growth bound along `[0, 1]` from a derivative bound `|r'(t)| ≤ V`: `r(s) ≤ r(0) + V`. -/
private lemma deriv_bound_growth {r r' : ℝ → ℝ} {V : ℝ} (hV : 0 ≤ V)
    (hr1 : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivAt r (r' s) s)
    (hb : ∀ s ∈ Set.Icc (0 : ℝ) 1, |r' s| ≤ V)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    r s ≤ r 0 + V := by
  let f : ℝ → ℝ := fun t => r 0 + V * t - r t
  have hf1 : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt f (V - r' t) t := fun t ht => by
    have h1 : HasDerivAt (fun u : ℝ => r 0 + V * u) V t := by
      have hm : HasDerivAt (fun u : ℝ => V * u) V t := by
        simpa using (hasDerivAt_id t).const_mul V
      exact hm.const_add (r 0)
    exact h1.sub (hr1 t ht)
  have hf_mono : MonotoneOn f (Set.Icc 0 1) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
      (fun t ht => (hf1 t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hf1 t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      (fun t ht => by
        rw [(hf1 t (interior_subset ht)).deriv]
        linarith [(abs_le.mp (hb t (interior_subset ht))).2])
  have hle := hf_mono ⟨le_rfl, zero_le_one⟩ hs hs.1
  dsimp only [f] at hle
  nlinarith [hs.2]

/-- Linear first-order derivative coefficient vector for `p = 2` smoothed `cosh(α r_ε)`. -/
def pinelisGrad2Re (α ε : ℝ) (x : ι → ℂ) (i : ι) : ℝ :=
  α * (Real.sinh (α * r2Eps x 0 ε 0) / r2Eps x 0 ε 0) * (x i).re

def pinelisGrad2Im (α ε : ℝ) (x : ι → ℂ) (i : ι) : ℝ :=
  α * (Real.sinh (α * r2Eps x 0 ε 0) / r2Eps x 0 ε 0) * (x i).im

/-- Linear first-order derivative coefficient vector for `p = 4` smoothed `cosh(α r_ε)`. -/
def pinelisGrad4Re (α ε : ℝ) (x : ι → ℂ) (i : ι) : ℝ :=
  α * (Real.sinh (α * r4Eps x 0 ε 0) / (r4Eps x 0 ε 0) ^ 3) * (‖x i‖ ^ 2 * (x i).re)

def pinelisGrad4Im (α ε : ℝ) (x : ι → ℂ) (i : ι) : ℝ :=
  α * (Real.sinh (α * r4Eps x 0 ε 0) / (r4Eps x 0 ε 0) ^ 3) * (‖x i‖ ^ 2 * (x i).im)

/-- **Deterministic One-Step Smoothed Pinelis `p = 2` Taylor Bound:**
for `ε > 0`, `α ≥ 0`, `α ‖v‖_2 ≤ 1`,
`cosh(α r_ε(x + v)) ≤ cosh(α r_ε(x)) + ⟨∇_ε(x), v⟩_ℝ + e · α² ‖v‖_2² cosh(α r_ε(x))`. -/
theorem pinelis_p2_one_step_taylor (x v : ι → ℂ) {ε α : ℝ}
    (hε : 0 < ε) (hα : 0 ≤ α) (hjump : α * lpNorm2 v ≤ 1) :
    Real.cosh (α * r2Eps (x + v) 0 ε 0) ≤
      Real.cosh (α * r2Eps x 0 ε 0) +
        (∑ i : ι, (pinelisGrad2Re α ε x i * (v i).re + pinelisGrad2Im α ε x i * (v i).im)) +
        Real.exp 1 * α ^ 2 * (lpNorm2 v) ^ 2 * Real.cosh (α * r2Eps x 0 ε 0) := by
  let r := r2Eps x v ε
  let r' : ℝ → ℝ := fun t =>
    (∑ i : ι, ((x i + (t : ℂ) * v i).re * (v i).re + (x i + (t : ℂ) * v i).im * (v i).im)) / r t
  let g : ℝ → ℝ := fun t => Real.cosh (α * r t)
  let g' : ℝ → ℝ := fun t => α * r' t * Real.sinh (α * r t)
  let M : ℝ := 2 * Real.exp 1 * α ^ 2 * (lpNorm2 v) ^ 2 * Real.cosh (α * r 0)
  have h0 : r 0 = r2Eps x 0 ε 0 := by
    simp [r, r2Eps]
  have h1 : r 1 = r2Eps (x + v) 0 ε 0 := by
    simp [r, r2Eps, Pi.add_apply]
  have hpin : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt r (r' s) s ∧ |r' s| ≤ lpNorm2 v ∧
      HasDerivAt g (g' s) s ∧
      ∃ d : ℝ, HasDerivAt g' d s ∧ d ≤ M := by
    intro s hs
    have hpos : 0 < r s := r2Eps_pos_of_eps_pos x v hε s
    have hp := pinelis_p2_directional_derivs x v ε s α hpos hα
    have hg1 : HasDerivAt g (g' s) s := by
      have hc := (hasDerivAt_real_cosh (α * r s)).comp s (hp.1.const_mul α)
      refine hc.congr_deriv ?_
      change Real.sinh (α * r s) * (α * r' s) = α * r' s * Real.sinh (α * r s)
      ring
    rcases hp.2.2 with ⟨r'', _, _, d, hd, hd_le⟩
    have hrs : r s ≤ r 0 + lpNorm2 v :=
      deriv_bound_growth (lpNorm2_nonneg v)
        (fun t _ => (pinelis_p2_directional_derivs x v ε t α
          (r2Eps_pos_of_eps_pos x v hε t) hα).1)
        (fun t _ => (pinelis_p2_directional_derivs x v ε t α
          (r2Eps_pos_of_eps_pos x v hε t) hα).2.1) hs
    have hcosh_le : Real.cosh (α * r s) ≤ Real.exp 1 * Real.cosh (α * r 0) := by
      calc Real.cosh (α * r s)
          ≤ Real.cosh (α * r 0 + α * lpNorm2 v) :=
            cosh_le_cosh_of_nonneg (mul_nonneg hα hpos.le) (by nlinarith)
        _ ≤ Real.exp (α * lpNorm2 v) * Real.cosh (α * r 0) :=
            cosh_add_le_exp_mul_cosh (mul_nonneg hα (lpNorm2_nonneg v))
        _ ≤ Real.exp 1 * Real.cosh (α * r 0) :=
            mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hjump) (Real.cosh_pos _).le
    have hdM : d ≤ M := by
      calc d ≤ 2 * α ^ 2 * (lpNorm2 v) ^ 2 * Real.cosh (α * r s) := hd_le
        _ ≤ 2 * α ^ 2 * (lpNorm2 v) ^ 2 * (Real.exp 1 * Real.cosh (α * r 0)) :=
            mul_le_mul_of_nonneg_left hcosh_le (by positivity)
        _ = M := by dsimp only [M]; ring
    exact ⟨hp.1, hp.2.1, hg1, d, hd, hdM⟩
  have htay := taylor_second_order_le (fun s hs => (hpin s hs).2.2.1)
    (fun s hs => (hpin s hs).2.2.2)
  have hg'0 : g' 0 =
      ∑ i : ι, (pinelisGrad2Re α ε x i * (v i).re + pinelisGrad2Im α ε x i * (v i).im) := by
    dsimp only [g', r', pinelisGrad2Re, pinelisGrad2Im]
    rw [h0]
    simp only [Complex.ofReal_zero, zero_mul, add_zero]
    rw [show α * ((∑ i : ι, ((x i).re * (v i).re + (x i).im * (v i).im)) / r2Eps x 0 ε 0) *
          Real.sinh (α * r2Eps x 0 ε 0) =
        (α * (Real.sinh (α * r2Eps x 0 ε 0) / r2Eps x 0 ε 0)) *
          ∑ i : ι, ((x i).re * (v i).re + (x i).im * (v i).im) by ring,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => by ring
  dsimp only [g, M] at htay
  rw [h0, h1, hg'0] at htay
  linarith

/-- **Deterministic One-Step Smoothed Pinelis `p = 4` Taylor Bound:**
for `ε > 0`, `α ≥ 0`, `α ‖v‖_4 ≤ 1`,
`cosh(α r_ε(x + v)) ≤ cosh(α r_ε(x)) + ⟨∇_ε(x), v⟩_ℝ + 2 e · α² ‖v‖_4² cosh(α r_ε(x))`. -/
theorem pinelis_p4_one_step_taylor (x v : ι → ℂ) {ε α : ℝ}
    (hε : 0 < ε) (hα : 0 ≤ α) (hjump : α * lpNorm4 v ≤ 1) :
    Real.cosh (α * r4Eps (x + v) 0 ε 0) ≤
      Real.cosh (α * r4Eps x 0 ε 0) +
        (∑ i : ι, (pinelisGrad4Re α ε x i * (v i).re + pinelisGrad4Im α ε x i * (v i).im)) +
        (2 * Real.exp 1) * α ^ 2 * (lpNorm4 v) ^ 2 * Real.cosh (α * r4Eps x 0 ε 0) := by
  let r := r4Eps x v ε
  let Φ' : ℝ → ℝ := fun t =>
    4 * ∑ i : ι, ‖x i + (t : ℂ) * v i‖ ^ 2 *
      ((x i + (t : ℂ) * v i).re * (v i).re + (x i + (t : ℂ) * v i).im * (v i).im)
  let r' : ℝ → ℝ := fun t => Φ' t / (4 * (r t) ^ 3)
  let g : ℝ → ℝ := fun t => Real.cosh (α * r t)
  let g' : ℝ → ℝ := fun t => α * r' t * Real.sinh (α * r t)
  let M : ℝ := 4 * Real.exp 1 * α ^ 2 * (lpNorm4 v) ^ 2 * Real.cosh (α * r 0)
  have h0 : r 0 = r4Eps x 0 ε 0 := by simp [r, r4Eps]
  have h1 : r 1 = r4Eps (x + v) 0 ε 0 := by simp [r, r4Eps, Pi.add_apply]
  have hpin : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt r (r' s) s ∧ |r' s| ≤ lpNorm4 v ∧
      HasDerivAt g (g' s) s ∧
      ∃ d : ℝ, HasDerivAt g' d s ∧ d ≤ M := by
    intro s hs
    have hpos : 0 < r s := r4Eps_pos_of_eps_pos x v hε s
    have hp := pinelis_p4_directional_derivs x v ε s α hpos hα
    have hg1 : HasDerivAt g (g' s) s := by
      have hc := (hasDerivAt_real_cosh (α * r s)).comp s (hp.1.const_mul α)
      refine hc.congr_deriv ?_
      change Real.sinh (α * r s) * (α * r' s) = α * r' s * Real.sinh (α * r s)
      ring
    rcases hp.2.2 with ⟨r'', _, _, d, hd, hd_le⟩
    have hrs : r s ≤ r 0 + lpNorm4 v :=
      deriv_bound_growth (lpNorm4_nonneg v)
        (fun t _ => (pinelis_p4_directional_derivs x v ε t α
          (r4Eps_pos_of_eps_pos x v hε t) hα).1)
        (fun t _ => (pinelis_p4_directional_derivs x v ε t α
          (r4Eps_pos_of_eps_pos x v hε t) hα).2.1) hs
    have hcosh_le : Real.cosh (α * r s) ≤ Real.exp 1 * Real.cosh (α * r 0) := by
      calc Real.cosh (α * r s)
          ≤ Real.cosh (α * r 0 + α * lpNorm4 v) :=
            cosh_le_cosh_of_nonneg (mul_nonneg hα hpos.le) (by nlinarith)
        _ ≤ Real.exp (α * lpNorm4 v) * Real.cosh (α * r 0) :=
            cosh_add_le_exp_mul_cosh (mul_nonneg hα (lpNorm4_nonneg v))
        _ ≤ Real.exp 1 * Real.cosh (α * r 0) :=
            mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hjump) (Real.cosh_pos _).le
    have hdM : d ≤ M := by
      calc d ≤ 4 * α ^ 2 * (lpNorm4 v) ^ 2 * Real.cosh (α * r s) := hd_le
        _ ≤ 4 * α ^ 2 * (lpNorm4 v) ^ 2 * (Real.exp 1 * Real.cosh (α * r 0)) :=
            mul_le_mul_of_nonneg_left hcosh_le (by positivity)
        _ = M := by dsimp only [M]; ring
    exact ⟨hp.1, hp.2.1, hg1, d, hd, hdM⟩
  have htay := taylor_second_order_le (fun s hs => (hpin s hs).2.2.1)
    (fun s hs => (hpin s hs).2.2.2)
  have hg'0 : g' 0 =
      ∑ i : ι, (pinelisGrad4Re α ε x i * (v i).re + pinelisGrad4Im α ε x i * (v i).im) := by
    dsimp only [g', r', Φ', pinelisGrad4Re, pinelisGrad4Im]
    rw [h0]
    simp only [Complex.ofReal_zero, zero_mul, add_zero]
    have h4 : (4 : ℝ) * (∑ i : ι, ‖x i‖ ^ 2 * ((x i).re * (v i).re + (x i).im * (v i).im)) /
        (4 * (r4Eps x 0 ε 0) ^ 3) =
        (∑ i : ι, ‖x i‖ ^ 2 * ((x i).re * (v i).re + (x i).im * (v i).im)) /
          (r4Eps x 0 ε 0) ^ 3 := by
      rw [mul_div_mul_left _ _ (by norm_num : (4 : ℝ) ≠ 0)]
    rw [h4,
      show α * ((∑ i : ι, ‖x i‖ ^ 2 * ((x i).re * (v i).re + (x i).im * (v i).im)) /
            (r4Eps x 0 ε 0) ^ 3) * Real.sinh (α * r4Eps x 0 ε 0) =
        (α * (Real.sinh (α * r4Eps x 0 ε 0) / (r4Eps x 0 ε 0) ^ 3)) *
          ∑ i : ι, ‖x i‖ ^ 2 * ((x i).re * (v i).re + (x i).im * (v i).im) by ring,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => by ring
  dsimp only [g, M] at htay
  rw [h0, h1, hg'0] at htay
  linarith

end LpNormToolkit

/-! ### Unified Measure-Theoretic Pinelis Supermartingale Engine -/

private lemma setIntegral_mul_condExp_zero {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (μ : Measure Ω) [IsProbabilityMeasure μ] {m : MeasurableSpace Ω} (hm : m ≤ mΩ)
    {f g : Ω → ℝ} {E : Set Ω} (hE : MeasurableSet[m] E)
    (hf_meas : StronglyMeasurable[m] f) (hg_int : Integrable g μ)
    (hfg_int : Integrable (fun ω => f ω * g ω) μ)
    (hg_zero : μ[g | m] =ᵐ[μ] 0) :
    ∫ ω in E, f ω * g ω ∂μ = 0 := by
  have hpull := condExp_mul_of_stronglyMeasurable_left hf_meas hfg_int hg_int
  have hset := setIntegral_condExp hm hfg_int hE
  rw [← hset]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [ae_restrict_of_ae hpull, ae_restrict_of_ae hg_zero] with ω h1 h2
  change μ[f * g | m] ω = 0
  rw [h1, Pi.mul_apply, h2, Pi.zero_apply, mul_zero]

/-- Shared measure-theoretic engine for Pinelis `ℓ^p`-Freedman (`p = 2, 4`):
given any norm `normFn` and smoothings `rEpsFn`, `gradRe`, `gradIm` satisfying the
one-step `cosh` Taylor bound with constant `C_p ≥ 1/2`, proves the exact maximal
crossing bound `μ {∃ k ≤ N, z ≤ normFn (M k)} ≤ 2 exp(-(1 / (4 C_p)) min(z²/V, z/D))`. -/
private theorem pinelis_freedman_core {Ω ι : Type*} [Fintype ι] {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    (ℱ : ℕ → MeasurableSpace Ω) (hℱ_mono : Monotone ℱ)
    (N : ℕ) (hℱ_le : ∀ k ≤ N, ℱ k ≤ mΩ)
    (normFn : (ι → ℂ) → ℝ)
    (rEpsFn : (ι → ℂ) → ℝ → ℝ)
    (gradRe gradIm : ℝ → ℝ → (ι → ℂ) → ι → ℝ)
    (C_p : ℝ) (hCp : 1 / 2 ≤ C_p)
    (hnorm_nonneg : ∀ x, 0 ≤ normFn x)
    (hnorm_cont : Continuous normFn)
    (hnorm_zero : normFn 0 = 0)
    (hnorm_add : ∀ x y, normFn (x + y) ≤ normFn x + normFn y)
    (hrEps_cont : ∀ ε, 0 < ε → Continuous (fun x => rEpsFn x ε))
    (hrEps_ge : ∀ x ε, 0 < ε → normFn x ≤ rEpsFn x ε)
    (hrEps_zero : ∀ ε, 0 < ε → rEpsFn 0 ε = ε)
    (hrEps_le : ∀ x ε, 0 < ε → rEpsFn x ε ≤ normFn x + ε)
    (hgradRe_cont : ∀ α ε i, 0 < ε → Continuous (fun x => gradRe α ε x i))
    (hgradIm_cont : ∀ α ε i, 0 < ε → Continuous (fun x => gradIm α ε x i))
    (hgrad_bd : ∀ α ε B, 0 < α → 0 < ε → 0 ≤ B →
      ∃ G : ℝ, 0 ≤ G ∧ ∀ x i, normFn x ≤ B → |gradRe α ε x i| ≤ G ∧ |gradIm α ε x i| ≤ G)
    (htaylor : ∀ x v ε α, 0 < ε → 0 ≤ α → α * normFn v ≤ 1 →
      Real.cosh (α * rEpsFn (x + v) ε) ≤
        Real.cosh (α * rEpsFn x ε) +
          (∑ i : ι, (gradRe α ε x i * (v i).re + gradIm α ε x i * (v i).im)) +
          C_p * α ^ 2 * (normFn v) ^ 2 * Real.cosh (α * rEpsFn x ε))
    (hcoord_le : ∀ x i, ‖x i‖ ≤ normFn x)
    (M : ℕ → Ω → (ι → ℂ)) (v : ℕ → Ω → ℝ)
    {D V z : ℝ} (hD : 0 < D) (hV : 0 < V) (hz : 0 < z)
    (hM_zero : ∀ ω, M 0 ω = 0)
    (hM_meas : ∀ k ≤ N, StronglyMeasurable[ℱ k] (M k))
    (hv_meas : ∀ k < N, StronglyMeasurable[ℱ k] (v k))
    (hv_nonneg : ∀ k < N, ∀ ω, 0 ≤ v k ω)
    (hv_sum : ∀ ω, ∑ k ∈ Finset.range N, v k ω ≤ V)
    (hjump : ∀ k < N, ∀ ω, normFn (M (k + 1) ω - M k ω) ≤ D)
    (hmart : ∀ k < N, ∀ i : ι,
      μ[fun ω => (M (k + 1) ω i - M k ω i).re | ℱ k] =ᵐ[μ] 0 ∧
      μ[fun ω => (M (k + 1) ω i - M k ω i).im | ℱ k] =ᵐ[μ] 0)
    (hvar : ∀ k < N, ∀ᵐ ω ∂μ,
      μ[fun ω => (normFn (M (k + 1) ω - M k ω)) ^ 2 | ℱ k] ω ≤ v k ω) :
    μ {ω | ∃ k ≤ N, z ≤ normFn (M k ω)} ≤
      ENNReal.ofReal (2 * Real.exp (-(1 / (4 * C_p)) * min (z ^ 2 / V) (z / D))) := by
  have hCp_pos : 0 < C_p := by linarith
  let E_cross : Set Ω := {ω | ∃ k ≤ N, z ≤ normFn (M k ω)}
  let S_proc : ℕ → Ω → ℝ := fun k ω => normFn (M k ω)
  let V_cum : ℕ → Ω → ℝ := fun k ω => ∑ j ∈ Finset.range k, v j ω
  have hM_bd : ∀ k ≤ N, ∀ ω, normFn (M k ω) ≤ (k : ℝ) * D := by
    intro k hk ω
    induction k with
    | zero => simp [hM_zero ω, hnorm_zero]
    | succ m ih =>
      have hm : m < N := Nat.lt_of_succ_le hk
      rw [show M (m + 1) ω = M m ω + (M (m + 1) ω - M m ω) by abel]
      calc normFn (M m ω + (M (m + 1) ω - M m ω))
          ≤ normFn (M m ω) + normFn (M (m + 1) ω - M m ω) := hnorm_add _ _
        _ ≤ (m : ℝ) * D + D := add_le_add (ih hm.le) (hjump m hm ω)
        _ = ((m + 1 : ℕ) : ℝ) * D := by push_cast; ring
  have hS_meas_Fk : ∀ k ≤ N, StronglyMeasurable[ℱ k] (S_proc k) := fun k hk =>
    hnorm_cont.comp_stronglyMeasurable (hM_meas k hk)
  have hS_meas : ∀ k ≤ N, Measurable (S_proc k) := fun k hk =>
    ((hS_meas_Fk k hk).mono (hℱ_le k hk)).measurable
  have hV_meas_Fk : ∀ k ≤ N, StronglyMeasurable[ℱ k] (V_cum k) := by
    intro k hk
    have hmeas : Measurable[ℱ k] (V_cum k) :=
      Finset.measurable_sum (Finset.range k) fun j hj =>
        ((hv_meas j (lt_of_lt_of_le (Finset.mem_range.mp hj) hk)).mono
          (hℱ_mono (Finset.mem_range.mp hj).le)).measurable
    exact hmeas.stronglyMeasurable
  have hV_nonneg : ∀ k ≤ N, ∀ ω, 0 ≤ V_cum k ω := fun k hk ω =>
    Finset.sum_nonneg fun j hj => hv_nonneg j (lt_of_lt_of_le (Finset.mem_range.mp hj) hk) ω
  have hV_le : ∀ k ≤ N, ∀ ω, V_cum k ω ≤ V := fun k hk ω =>
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hk)
      fun j hj _ => hv_nonneg j (Finset.mem_range.mp hj) ω).trans (hv_sum ω)
  have hE_meas : MeasurableSet E_cross := by
    have heq : E_cross = ⋃ k ∈ Finset.range (N + 1), {ω | z ≤ S_proc k ω} := by
      ext ω; simp [E_cross, S_proc]
    rw [heq]
    refine Finset.measurableSet_biUnion _ fun k hk =>
      measurableSet_le measurable_const (hS_meas k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)))
  -- Key step: for every `0 < α ≤ 1 / D` and `ε > 0`, prove the Markov bound with `cosh(α ε)`.
  have hmarkov_eps : ∀ (α ε : ℝ), 0 < α → α ≤ 1 / D → 0 < ε →
      μ.real E_cross ≤ 2 * Real.cosh (α * ε) * Real.exp (C_p * α ^ 2 * V - α * z) := by
    intro α ε hα0 hαD hε
    let τ := firstCrossingTime S_proc N z
    let Z : ℕ → Ω → ℝ := fun k ω =>
      Real.exp (-(C_p * α ^ 2 * V_cum k ω)) * Real.cosh (α * rEpsFn (M k ω) ε)
    have hZ_nn : ∀ k ω, 0 ≤ Z k ω := fun k ω =>
      mul_nonneg (Real.exp_pos _).le (Real.cosh_pos _).le
    have hZ_bd : ∀ k ≤ N, ∀ ω,
        Z k ω ≤ Real.cosh (α * ((k : ℝ) * D + ε)) := by
      intro k hk ω
      have hexp1 : Real.exp (-(C_p * α ^ 2 * V_cum k ω)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by have := hV_nonneg k hk ω; positivity))
      have hr_nn : 0 ≤ rEpsFn (M k ω) ε :=
        (hnorm_nonneg (M k ω)).trans (hrEps_ge (M k ω) ε hε)
      have hr_le : rEpsFn (M k ω) ε ≤ (k : ℝ) * D + ε :=
        (hrEps_le (M k ω) ε hε).trans (by linarith [hM_bd k hk ω])
      have hcosh : Real.cosh (α * rEpsFn (M k ω) ε) ≤ Real.cosh (α * ((k : ℝ) * D + ε)) :=
        cosh_le_cosh_of_nonneg (mul_nonneg hα0.le hr_nn) (mul_le_mul_of_nonneg_left hr_le hα0.le)
      calc Z k ω ≤ 1 * Real.cosh (α * rEpsFn (M k ω) ε) :=
            mul_le_mul_of_nonneg_right hexp1 (Real.cosh_pos _).le
        _ ≤ Real.cosh (α * ((k : ℝ) * D + ε)) := by rw [one_mul]; exact hcosh
    have hZ_meas_Fk : ∀ k ≤ N, StronglyMeasurable[ℱ k] (Z k) := fun k hk =>
      (Real.continuous_exp.comp_stronglyMeasurable
        (((hV_meas_Fk k hk).const_mul (C_p * α ^ 2)).neg)).mul
        (Real.continuous_cosh.comp_stronglyMeasurable
          (((hrEps_cont ε hε).comp_stronglyMeasurable (hM_meas k hk)).const_mul α))
    have hZ_int : ∀ k ≤ N, Integrable (Z k) μ := fun k hk =>
      Integrable.of_bound ((hZ_meas_Fk k hk).mono (hℱ_le k hk)).aestronglyMeasurable
        (Real.cosh (α * ((k : ℝ) * D + ε)))
        (Eventually.of_forall fun ω => by
          rw [Real.norm_eq_abs, abs_of_nonneg (hZ_nn k ω)]; exact hZ_bd k hk ω)
    have hsuper : ∀ k < N,
        ∫⁻ ω in {ω | k < τ ω}, ENNReal.ofReal (Z (k + 1) ω) ∂μ ≤
          ∫⁻ ω in {ω | k < τ ω}, ENNReal.ofReal (Z k ω) ∂μ := by
      intro k hk
      let E : Set Ω := {ω | k < τ ω}
      have hE_meas_Fk : MeasurableSet[ℱ k] E := by
        have heq : E = ⋂ j ∈ Finset.range (k + 1), {ω | S_proc j ω < z} := by
          ext ω
          simp only [E, Set.mem_ofPred_eq, Set.mem_iInter, Finset.mem_range, Nat.lt_succ_iff]
          exact firstCrossingTime_gt_iff S_proc N z ω hk
        rw [heq]
        refine Finset.measurableSet_biInter _ fun j hj => ?_
        have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        exact measurableSet_lt
          (((hS_meas_Fk j (le_trans hjk hk.le)).mono (hℱ_mono hjk)).measurable) measurable_const
      have hE_meas : MeasurableSet E := hℱ_le k hk.le E hE_meas_Fk
      rw [← ofReal_integral_eq_lintegral_ofReal (hZ_int (k + 1) hk).integrableOn
            (Eventually.of_forall fun ω => hZ_nn (k + 1) ω),
          ← ofReal_integral_eq_lintegral_ofReal (hZ_int k hk.le).integrableOn
            (Eventually.of_forall fun ω => hZ_nn k ω)]
      refine ENNReal.ofReal_le_ofReal ?_
      let dM : Ω → (ι → ℂ) := fun ω => M (k + 1) ω - M k ω
      let W : Ω → ℝ := fun ω => Real.exp (-(C_p * α ^ 2 * V_cum (k + 1) ω))
      let Csh : Ω → ℝ := fun ω => Real.cosh (α * rEpsFn (M k ω) ε)
      let Nsq : Ω → ℝ := fun ω => (normFn (dM ω)) ^ 2
      have hVstep : ∀ ω, V_cum (k + 1) ω = V_cum k ω + v k ω := fun ω => by
        simp [V_cum, Finset.sum_range_succ]
      have hW_meas_Fk : StronglyMeasurable[ℱ k] W := by
        have hVk1_Fk : StronglyMeasurable[ℱ k] (V_cum (k + 1)) := by
          have : V_cum (k + 1) = fun ω => V_cum k ω + v k ω := funext hVstep
          rw [this]; exact (hV_meas_Fk k hk.le).add (hv_meas k hk)
        exact Real.continuous_exp.comp_stronglyMeasurable ((hVk1_Fk.const_mul (C_p * α ^ 2)).neg)
      have hCsh_meas_Fk : StronglyMeasurable[ℱ k] Csh :=
        Real.continuous_cosh.comp_stronglyMeasurable
          (((hrEps_cont ε hε).comp_stronglyMeasurable (hM_meas k hk.le)).const_mul α)
      have hW_le1 : ∀ ω, 0 ≤ W ω ∧ W ω ≤ 1 := fun ω =>
        ⟨(Real.exp_pos _).le,
         Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by have := hV_nonneg (k + 1) hk ω; positivity))⟩
      have hCsh_bd : ∀ ω, 0 ≤ Csh ω ∧ Csh ω ≤ Real.cosh (α * ((k : ℝ) * D + ε)) := fun ω => by
        refine ⟨(Real.cosh_pos _).le, ?_⟩
        have hr_nn : 0 ≤ rEpsFn (M k ω) ε :=
          (hnorm_nonneg (M k ω)).trans (hrEps_ge (M k ω) ε hε)
        exact cosh_le_cosh_of_nonneg (mul_nonneg hα0.le hr_nn)
          (mul_le_mul_of_nonneg_left ((hrEps_le (M k ω) ε hε).trans (by linarith [hM_bd k hk.le ω])) hα0.le)
      -- Pointwise upper bound via Taylor
      have hpt : ∀ ω, Z (k + 1) ω ≤
          W ω * Csh ω +
          (∑ i : ι, (W ω * gradRe α ε (M k ω) i * (dM ω i).re +
                     W ω * gradIm α ε (M k ω) i * (dM ω i).im)) +
          C_p * α ^ 2 * (W ω * Csh ω * Nsq ω) := by
        intro ω
        have hj : α * normFn (dM ω) ≤ 1 := by
          calc α * normFn (dM ω) ≤ (1 / D) * D :=
                mul_le_mul hαD (hjump k hk ω) (hnorm_nonneg (dM ω)) (by positivity)
            _ = 1 := by field_simp [hD.ne']
        have hstep := htaylor (M k ω) (dM ω) ε α hε hα0.le hj
        rw [show M k ω + dM ω = M (k + 1) ω by dsimp only [dM]; abel] at hstep
        have hmul := mul_le_mul_of_nonneg_left hstep (hW_le1 ω).1
        rw [mul_add, mul_add, Finset.mul_sum] at hmul
        have hsum_eq : ∑ i : ι, W ω * (gradRe α ε (M k ω) i * (dM ω i).re +
              gradIm α ε (M k ω) i * (dM ω i).im) =
            ∑ i : ι, (W ω * gradRe α ε (M k ω) i * (dM ω i).re +
              W ω * gradIm α ε (M k ω) i * (dM ω i).im) :=
          Finset.sum_congr rfl fun i _ => by ring
        have hZeq : Z (k + 1) ω = W ω * Real.cosh (α * rEpsFn (M (k + 1) ω) ε) := rfl
        have hCeq : Csh ω = Real.cosh (α * rEpsFn (M k ω) ε) := rfl
        have hNeq : Nsq ω = (normFn (dM ω)) ^ 2 := rfl
        rw [hZeq, hCeq, hNeq]
        linarith
      -- Integrability of each piece
      have hWCsh_int : Integrable (fun ω => W ω * Csh ω) μ :=
        Integrable.of_bound ((hW_meas_Fk.mul hCsh_meas_Fk).mono (hℱ_le k hk.le)).aestronglyMeasurable
          (Real.cosh (α * ((k : ℝ) * D + ε)))
          (Eventually.of_forall fun ω => by
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hW_le1 ω).1, abs_of_nonneg (hCsh_bd ω).1]
            calc W ω * Csh ω ≤ 1 * Real.cosh (α * ((k : ℝ) * D + ε)) :=
                  mul_le_mul (hW_le1 ω).2 (hCsh_bd ω).2 (hCsh_bd ω).1 zero_le_one
              _ = Real.cosh (α * ((k : ℝ) * D + ε)) := one_mul _)
      have hdM_meas : StronglyMeasurable dM :=
        ((hM_meas (k + 1) hk).mono (hℱ_le (k + 1) hk)).sub ((hM_meas k hk.le).mono (hℱ_le k hk.le))
      have hNsq_meas : StronglyMeasurable Nsq :=
        (hnorm_cont.comp_stronglyMeasurable hdM_meas).pow 2
      have hNsq_int : Integrable Nsq μ :=
        Integrable.of_bound hNsq_meas.aestronglyMeasurable (D ^ 2)
          (Eventually.of_forall fun ω => by
            rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
            exact pow_le_pow_left₀ (hnorm_nonneg (dM ω)) (hjump k hk ω) 2)
      have hWCN_int : Integrable (fun ω => W ω * Csh ω * Nsq ω) μ :=
        Integrable.of_bound
          (((hW_meas_Fk.mul hCsh_meas_Fk).mono (hℱ_le k hk.le)).mul hNsq_meas).aestronglyMeasurable
          (Real.cosh (α * ((k : ℝ) * D + ε)) * D ^ 2)
          (Eventually.of_forall fun ω => by
            rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (mul_nonneg (hW_le1 ω).1 (hCsh_bd ω).1) (sq_nonneg _))]
            have h1 : W ω * Csh ω ≤ Real.cosh (α * ((k : ℝ) * D + ε)) := by
              nlinarith [(hW_le1 ω).2, (hCsh_bd ω).1, (hCsh_bd ω).2]
            have h2 : Nsq ω ≤ D ^ 2 := pow_le_pow_left₀ (hnorm_nonneg (dM ω)) (hjump k hk ω) 2
            exact mul_le_mul h1 h2 (sq_nonneg _) (Real.cosh_pos _).le)
      obtain ⟨G, hG_nn, hG_bd⟩ := hgrad_bd α ε ((k : ℝ) * D) hα0 hε (by positivity)
      have hlin_re_int : ∀ i : ι, Integrable (fun ω => W ω * gradRe α ε (M k ω) i * (dM ω i).re) μ := by
        intro i
        have hf : StronglyMeasurable[ℱ k] (fun ω => W ω * gradRe α ε (M k ω) i) :=
          hW_meas_Fk.mul ((hgradRe_cont α ε i hε).comp_stronglyMeasurable (hM_meas k hk.le))
        have hg : StronglyMeasurable (fun ω => (dM ω i).re) :=
          Complex.continuous_re.comp_stronglyMeasurable ((continuous_apply i).comp_stronglyMeasurable hdM_meas)
        refine Integrable.of_bound ((hf.mono (hℱ_le k hk.le)).mul hg).aestronglyMeasurable (G * D)
          (Eventually.of_forall fun ω => ?_)
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (hW_le1 ω).1]
        have h1 : W ω * |gradRe α ε (M k ω) i| ≤ G := by
          have := (hG_bd (M k ω) i (hM_bd k hk.le ω)).1
          nlinarith [(hW_le1 ω).1, (hW_le1 ω).2, abs_nonneg (gradRe α ε (M k ω) i)]
        have h2 : |(dM ω i).re| ≤ D :=
          (Complex.abs_re_le_norm _).trans ((hcoord_le (dM ω) i).trans (hjump k hk ω))
        exact mul_le_mul h1 h2 (abs_nonneg _) hG_nn
      have hlin_im_int : ∀ i : ι, Integrable (fun ω => W ω * gradIm α ε (M k ω) i * (dM ω i).im) μ := by
        intro i
        have hf : StronglyMeasurable[ℱ k] (fun ω => W ω * gradIm α ε (M k ω) i) :=
          hW_meas_Fk.mul ((hgradIm_cont α ε i hε).comp_stronglyMeasurable (hM_meas k hk.le))
        have hg : StronglyMeasurable (fun ω => (dM ω i).im) :=
          Complex.continuous_im.comp_stronglyMeasurable ((continuous_apply i).comp_stronglyMeasurable hdM_meas)
        refine Integrable.of_bound ((hf.mono (hℱ_le k hk.le)).mul hg).aestronglyMeasurable (G * D)
          (Eventually.of_forall fun ω => ?_)
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (hW_le1 ω).1]
        have h1 : W ω * |gradIm α ε (M k ω) i| ≤ G := by
          have := (hG_bd (M k ω) i (hM_bd k hk.le ω)).2
          nlinarith [(hW_le1 ω).1, (hW_le1 ω).2, abs_nonneg (gradIm α ε (M k ω) i)]
        have h2 : |(dM ω i).im| ≤ D :=
          (Complex.abs_im_le_norm _).trans ((hcoord_le (dM ω) i).trans (hjump k hk ω))
        exact mul_le_mul h1 h2 (abs_nonneg _) hG_nn
      have hlin_sum_int : Integrable (fun ω =>
          ∑ i : ι, (W ω * gradRe α ε (M k ω) i * (dM ω i).re +
                    W ω * gradIm α ε (M k ω) i * (dM ω i).im)) μ :=
        integrable_finsetSum Finset.univ fun i _ => (hlin_re_int i).add (hlin_im_int i)
      -- Martingale vanishing of the linear term on `E ∈ ℱ_k`
      have hlin_zero : ∫ ω in E, (∑ i : ι, (W ω * gradRe α ε (M k ω) i * (dM ω i).re +
            W ω * gradIm α ε (M k ω) i * (dM ω i).im)) ∂μ = 0 := by
        have hterm_int : ∀ i ∈ (Finset.univ : Finset ι),
            IntegrableOn (fun ω => W ω * gradRe α ε (M k ω) i * (dM ω i).re +
              W ω * gradIm α ε (M k ω) i * (dM ω i).im) E μ := fun i _ =>
          ((hlin_re_int i).add (hlin_im_int i)).integrableOn
        rw [integral_finsetSum Finset.univ hterm_int]
        refine Finset.sum_eq_zero fun i _ => ?_
        rw [integral_add (hlin_re_int i).integrableOn (hlin_im_int i).integrableOn]
        have hre_int : Integrable (fun ω => (dM ω i).re) μ :=
          Integrable.of_bound
            (Complex.continuous_re.comp_stronglyMeasurable
              ((continuous_apply i).comp_stronglyMeasurable hdM_meas)).aestronglyMeasurable D
            (Eventually.of_forall fun ω => by
              rw [Real.norm_eq_abs]
              exact (Complex.abs_re_le_norm _).trans ((hcoord_le (dM ω) i).trans (hjump k hk ω)))
        have him_int : Integrable (fun ω => (dM ω i).im) μ :=
          Integrable.of_bound
            (Complex.continuous_im.comp_stronglyMeasurable
              ((continuous_apply i).comp_stronglyMeasurable hdM_meas)).aestronglyMeasurable D
            (Eventually.of_forall fun ω => by
              rw [Real.norm_eq_abs]
              exact (Complex.abs_im_le_norm _).trans ((hcoord_le (dM ω) i).trans (hjump k hk ω)))
        have h1 := setIntegral_mul_condExp_zero μ (hℱ_le k hk.le) hE_meas_Fk
          (hW_meas_Fk.mul ((hgradRe_cont α ε i hε).comp_stronglyMeasurable (hM_meas k hk.le)))
          hre_int (hlin_re_int i) (hmart k hk i).1
        have h2 := setIntegral_mul_condExp_zero μ (hℱ_le k hk.le) hE_meas_Fk
          (hW_meas_Fk.mul ((hgradIm_cont α ε i hε).comp_stronglyMeasurable (hM_meas k hk.le)))
          him_int (hlin_im_int i) (hmart k hk i).2
        simp only [Pi.mul_apply] at h1 h2
        linarith
      -- Quadratic variance pull-out on `E ∈ ℱ_k`
      have hWCV_int : Integrable (fun ω => W ω * Csh ω * v k ω) μ := by
        have hv_bd : ∀ ω, |v k ω| ≤ V := fun ω => by
          rw [abs_of_nonneg (hv_nonneg k hk ω)]
          exact (Finset.single_le_sum (fun j hj => hv_nonneg j (Finset.mem_range.mp hj) ω)
            (Finset.mem_range.mpr hk)).trans (hv_sum ω)
        exact Integrable.of_bound
          (((hW_meas_Fk.mul hCsh_meas_Fk).mul (hv_meas k hk)).mono (hℱ_le k hk.le)).aestronglyMeasurable
          (Real.cosh (α * ((k : ℝ) * D + ε)) * V)
          (Eventually.of_forall fun ω => by
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (mul_nonneg (hW_le1 ω).1 (hCsh_bd ω).1)]
            have h1 : W ω * Csh ω ≤ Real.cosh (α * ((k : ℝ) * D + ε)) := by
              nlinarith [(hW_le1 ω).2, (hCsh_bd ω).1, (hCsh_bd ω).2]
            exact mul_le_mul h1 (hv_bd ω) (abs_nonneg _) (Real.cosh_pos _).le)
      have hquad_le : ∫ ω in E, W ω * Csh ω * Nsq ω ∂μ ≤ ∫ ω in E, W ω * Csh ω * v k ω ∂μ := by
        have hpull := condExp_mul_of_stronglyMeasurable_left (hW_meas_Fk.mul hCsh_meas_Fk)
          hWCN_int hNsq_int
        rw [← setIntegral_condExp (hℱ_le k hk.le) hWCN_int hE_meas_Fk]
        refine setIntegral_mono_ae_restrict integrable_condExp.integrableOn hWCV_int.integrableOn ?_
        filter_upwards [ae_restrict_of_ae hpull, ae_restrict_of_ae (hvar k hk)] with ω h1 h2
        change μ[W * Csh * Nsq | ℱ k] ω ≤ _
        rw [h1]
        exact mul_le_mul_of_nonneg_left h2 (mul_nonneg (hW_le1 ω).1 (hCsh_bd ω).1)
      -- Assemble Bochner set-integral inequality
      have hcomb : ∫ ω in E, Z (k + 1) ω ∂μ ≤
          (∫ ω in E, W ω * Csh ω ∂μ) + C_p * α ^ 2 * (∫ ω in E, W ω * Csh ω * v k ω ∂μ) := by
        have h12_int : IntegrableOn (fun ω => W ω * Csh ω +
            ∑ i : ι, (W ω * gradRe α ε (M k ω) i * (dM ω i).re +
              W ω * gradIm α ε (M k ω) i * (dM ω i).im)) E μ :=
          (hWCsh_int.add hlin_sum_int).integrableOn
        have h3_int : IntegrableOn (fun ω => C_p * α ^ 2 * (W ω * Csh ω * Nsq ω)) E μ :=
          (hWCN_int.const_mul (C_p * α ^ 2)).integrableOn
        have h1 := setIntegral_mono_on (hZ_int (k + 1) hk).integrableOn
          (h12_int.add h3_int) hE_meas fun ω _ => hpt ω
        simp only [Pi.add_apply] at h1
        rw [integral_add h12_int h3_int,
            integral_add hWCsh_int.integrableOn hlin_sum_int.integrableOn,
            integral_const_mul, hlin_zero, add_zero] at h1
        have h2 : C_p * α ^ 2 * ∫ ω in E, W ω * Csh ω * Nsq ω ∂μ ≤
            C_p * α ^ 2 * ∫ ω in E, W ω * Csh ω * v k ω ∂μ :=
          mul_le_mul_of_nonneg_left hquad_le (by positivity)
        linarith
      refine hcomb.trans ?_
      rw [← integral_const_mul, ← integral_add hWCsh_int.integrableOn (hWCV_int.const_mul _).integrableOn]
      refine setIntegral_mono_on (hWCsh_int.add (hWCV_int.const_mul _)).integrableOn
        (hZ_int k hk.le).integrableOn hE_meas fun ω _ => ?_
      have hW_eq : W ω = Real.exp (-(C_p * α ^ 2 * v k ω)) *
          Real.exp (-(C_p * α ^ 2 * V_cum k ω)) := by
        dsimp only [W]; rw [hVstep ω, ← Real.exp_add]; congr 1; ring
      have h1u : (1 + C_p * α ^ 2 * v k ω) * Real.exp (-(C_p * α ^ 2 * v k ω)) ≤ 1 := by
        have hle := Real.add_one_le_exp (C_p * α ^ 2 * v k ω)
        calc (1 + C_p * α ^ 2 * v k ω) * Real.exp (-(C_p * α ^ 2 * v k ω))
            ≤ Real.exp (C_p * α ^ 2 * v k ω) * Real.exp (-(C_p * α ^ 2 * v k ω)) :=
              mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
          _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      have hZk_nn : 0 ≤ Z k ω := hZ_nn k ω
      calc W ω * Csh ω + C_p * α ^ 2 * (W ω * Csh ω * v k ω)
          = ((1 + C_p * α ^ 2 * v k ω) * Real.exp (-(C_p * α ^ 2 * v k ω))) * Z k ω := by
            rw [hW_eq]; dsimp only [Z, Csh]; ring
        _ ≤ 1 * Z k ω := mul_le_mul_of_nonneg_right h1u hZk_nn
        _ = Z k ω := one_mul _
    -- Apply Optional Stopping Theorem at `τ`
    have hstop := optional_stopping_supermartingale_lintegral μ
      (fun k ω => ENNReal.ofReal (Z k ω)) τ N
      (firstCrossingTime_le S_proc N z)
      (fun k hk => measurableSet_firstCrossingTime_gt S_proc N z hS_meas hk)
      hsuper
    have hZ0 : ∫⁻ ω, ENNReal.ofReal (Z 0 ω) ∂μ = ENNReal.ofReal (Real.cosh (α * ε)) := by
      have hconst : ∀ ω, ENNReal.ofReal (Z 0 ω) = ENNReal.ofReal (Real.cosh (α * ε)) := fun ω => by
        dsimp only [Z, V_cum]
        simp [hM_zero ω, hrEps_zero ε hε]
      simp_rw [hconst, lintegral_const, measure_univ, mul_one]
    rw [hZ0] at hstop
    -- Markov inequality on `E_cross`
    let a_thr : ℝ := (1 / 2 : ℝ) * Real.exp (α * z - C_p * α ^ 2 * V)
    have ha_pos : 0 < a_thr := by positivity
    have hlow : ∀ ω ∈ E_cross, ENNReal.ofReal a_thr ≤ ENNReal.ofReal (Z (τ ω) ω) := by
      intro ω hω
      refine ENNReal.ofReal_le_ofReal ?_
      have hSge : z ≤ S_proc (τ ω) ω := firstCrossingTime_ge_of_exists S_proc N z ω hω
      have hrge : z ≤ rEpsFn (M (τ ω) ω) ε := hSge.trans (hrEps_ge (M (τ ω) ω) ε hε)
      have hVle : V_cum (τ ω) ω ≤ V := hV_le (τ ω) (firstCrossingTime_le S_proc N z ω) ω
      have hexp_v : Real.exp (-(C_p * α ^ 2 * V)) ≤ Real.exp (-(C_p * α ^ 2 * V_cum (τ ω) ω)) := by
        refine Real.exp_le_exp.mpr ?_
        have hCα : 0 ≤ C_p * α ^ 2 := by positivity
        nlinarith
      have hcosh_z : (1 / 2 : ℝ) * Real.exp (α * z) ≤ Real.cosh (α * rEpsFn (M (τ ω) ω) ε) :=
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hrge hα0.le))
          (by norm_num)).trans (half_exp_le_cosh _)
      calc a_thr = Real.exp (-(C_p * α ^ 2 * V)) * ((1 / 2 : ℝ) * Real.exp (α * z)) := by
            dsimp only [a_thr]
            rw [show Real.exp (-(C_p * α ^ 2 * V)) * ((1 / 2 : ℝ) * Real.exp (α * z)) =
              (1 / 2 : ℝ) * (Real.exp (-(C_p * α ^ 2 * V)) * Real.exp (α * z)) by ring,
              ← Real.exp_add]
            congr 2; ring
        _ ≤ Real.exp (-(C_p * α ^ 2 * V_cum (τ ω) ω)) * Real.cosh (α * rEpsFn (M (τ ω) ω) ε) :=
            mul_le_mul hexp_v hcosh_z (by positivity) (Real.exp_pos _).le
    have hmarkov : ENNReal.ofReal a_thr * μ E_cross ≤ ENNReal.ofReal (Real.cosh (α * ε)) :=
      calc ENNReal.ofReal a_thr * μ E_cross
          = ∫⁻ _ in E_cross, ENNReal.ofReal a_thr ∂μ := by rw [setLIntegral_const]
        _ ≤ ∫⁻ ω in E_cross, ENNReal.ofReal (Z (τ ω) ω) ∂μ :=
            setLIntegral_mono_ae' hE_meas (Eventually.of_forall hlow)
        _ ≤ ∫⁻ ω, ENNReal.ofReal (Z (τ ω) ω) ∂μ := setLIntegral_le_lintegral _ _
        _ ≤ ENNReal.ofReal (Real.cosh (α * ε)) := hstop
    have hmul_real : a_thr * μ.real E_cross ≤ Real.cosh (α * ε) := by
      have h1 : ENNReal.ofReal (a_thr * μ.real E_cross) ≤ ENNReal.ofReal (Real.cosh (α * ε)) := by
        rw [ENNReal.ofReal_mul ha_pos.le]
        simp only [Measure.real, ENNReal.ofReal_toReal (measure_ne_top μ E_cross)]
        exact hmarkov
      exact (ENNReal.ofReal_le_ofReal_iff (Real.cosh_pos _).le).mp h1
    have hdiv : μ.real E_cross ≤ Real.cosh (α * ε) / a_thr :=
      (le_div_iff₀ ha_pos).mpr (by linarith)
    refine hdiv.trans_eq ?_
    dsimp only [a_thr]
    rw [div_eq_mul_inv, mul_inv, ← Real.exp_neg]
    have harg : -(α * z - C_p * α ^ 2 * V) = C_p * α ^ 2 * V - α * z := by ring
    rw [harg]; ring
  -- Let `ε = 1 / (n + 1) → 0⁺` to drop `cosh(α ε) → 1`.
  have hmarkov_zero : ∀ α : ℝ, 0 < α → α ≤ 1 / D →
      μ.real E_cross ≤ 2 * Real.exp (C_p * α ^ 2 * V - α * z) := by
    intro α hα0 hαD
    have htend : Tendsto
        (fun n : ℕ => 2 * Real.cosh (α * (1 / ((n : ℝ) + 1))) *
          Real.exp (C_p * α ^ 2 * V - α * z))
        atTop (𝓝 (2 * Real.exp (C_p * α ^ 2 * V - α * z))) := by
      have h0 : Tendsto (fun n : ℕ => α * (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
        simpa using tendsto_const_nhds.mul
          (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      have hc : Tendsto (fun n : ℕ => Real.cosh (α * (1 / ((n : ℝ) + 1)))) atTop (𝓝 1) := by
        simpa [Function.comp_def, Real.cosh_zero] using (Real.continuous_cosh.tendsto 0).comp h0
      simpa using (tendsto_const_nhds.mul hc).mul tendsto_const_nhds
    exact ge_of_tendsto htend (Eventually.of_forall fun n =>
      hmarkov_eps α (1 / ((n : ℝ) + 1)) hα0 hαD (by positivity))
  -- Optimize `α` via `pinelis_exp_tail_optimization`
  have hopt := pinelis_exp_tail_optimization hCp hz hV hD hmarkov_zero
  rw [← ENNReal.ofReal_toReal (measure_ne_top μ E_cross)]
  exact ENNReal.ofReal_le_ofReal hopt

private lemma sinh_nonneg_of_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ Real.sinh x := by
  rw [Real.sinh_eq]; linarith [Real.exp_le_exp.mpr (by linarith : -x ≤ x)]

private lemma sinh_mono_le {x y : ℝ} (hxy : x ≤ y) : Real.sinh x ≤ Real.sinh y := by
  rw [Real.sinh_eq, Real.sinh_eq]
  linarith [Real.exp_le_exp.mpr hxy, Real.exp_le_exp.mpr (neg_le_neg hxy)]

private lemma continuous_r2Eps0 {ι : Type*} [Fintype ι] (ε : ℝ) :
    Continuous (fun x : ι → ℂ => r2Eps x 0 ε 0) := by
  have : (fun x : ι → ℂ => r2Eps x 0 ε 0) = fun x => Real.sqrt ((∑ i : ι, ‖x i‖ ^ 2) + ε ^ 2) := by
    ext x; simp [r2Eps]
  rw [this]; fun_prop

private lemma continuous_r4Eps0 {ι : Type*} [Fintype ι] (ε : ℝ) :
    Continuous (fun x : ι → ℂ => r4Eps x 0 ε 0) := by
  have : (fun x : ι → ℂ => r4Eps x 0 ε 0) =
      fun x => Real.sqrt (Real.sqrt ((∑ i : ι, ‖x i‖ ^ 4) + ε ^ 4)) := by
    ext x; simp [r4Eps]
  rw [this]; fun_prop

/-- **Unconditional Pinelis `ℓ²`-Freedman Vector Martingale Tail Inequality:**
No extra hypotheses. Proved from scratch via smoothed `cosh(α r_ε(M_k))`, `pinelis_p2_directional_derivs`,
optional stopping, `ε → 0⁺`, and `pinelis_exp_tail_optimization`. -/
theorem pinelis_freedman_lp2 {Ω ι : Type*} [Fintype ι] {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    (ℱ : ℕ → MeasurableSpace Ω) (hℱ_mono : Monotone ℱ)
    (N : ℕ) (hℱ_le : ∀ k ≤ N, ℱ k ≤ mΩ)
    (M : ℕ → Ω → (ι → ℂ)) (v : ℕ → Ω → ℝ)
    {D V z : ℝ} (hD : 0 < D) (hV : 0 < V) (hz : 0 < z)
    (hM_zero : ∀ ω, M 0 ω = 0)
    (hM_meas : ∀ k ≤ N, StronglyMeasurable[ℱ k] (M k))
    (hv_meas : ∀ k < N, StronglyMeasurable[ℱ k] (v k))
    (hv_nonneg : ∀ k < N, ∀ ω, 0 ≤ v k ω)
    (hv_sum : ∀ ω, ∑ k ∈ Finset.range N, v k ω ≤ V)
    (hjump : ∀ k < N, ∀ ω, lpNorm2 (M (k + 1) ω - M k ω) ≤ D)
    (hmart : ∀ k < N, ∀ i : ι,
      μ[fun ω => (M (k + 1) ω i - M k ω i).re | ℱ k] =ᵐ[μ] 0 ∧
      μ[fun ω => (M (k + 1) ω i - M k ω i).im | ℱ k] =ᵐ[μ] 0)
    (hvar : ∀ k < N, ∀ᵐ ω ∂μ,
      μ[fun ω => (lpNorm2 (M (k + 1) ω - M k ω)) ^ 2 | ℱ k] ω ≤ v k ω) :
    μ {ω | ∃ k ≤ N, z ≤ lpNorm2 (M k ω)} ≤
      ENNReal.ofReal (2 * Real.exp (-(1 / (4 * Real.exp 1)) * min (z ^ 2 / V) (z / D))) := by
  refine pinelis_freedman_core ℱ hℱ_mono N hℱ_le
    lpNorm2 (fun x ε => r2Eps x 0 ε 0) pinelisGrad2Re pinelisGrad2Im (Real.exp 1)
    (by linarith [exp_one_bounds.1])
    lpNorm2_nonneg continuous_lpNorm2 lpNorm2_zero lpNorm2_add_le
    (fun ε _ => continuous_r2Eps0 ε) (fun x ε _ => lpNorm2_le_r2Eps0 x ε)
    (fun ε hε => by simp [r2Eps, Real.sqrt_sq hε.le])
    (fun x ε hε => r2Eps_zero_le_add_eps x hε.le)
    (fun α ε i hε => (continuous_const.mul ((Real.continuous_sinh.comp
      (continuous_const.mul (continuous_r2Eps0 ε))).div (continuous_r2Eps0 ε)
      fun x => (r2Eps_pos_of_eps_pos x 0 hε 0).ne')).mul (Complex.continuous_re.comp (continuous_apply i)))
    (fun α ε i hε => (continuous_const.mul ((Real.continuous_sinh.comp
      (continuous_const.mul (continuous_r2Eps0 ε))).div (continuous_r2Eps0 ε)
      fun x => (r2Eps_pos_of_eps_pos x 0 hε 0).ne')).mul (Complex.continuous_im.comp (continuous_apply i)))
    (fun α ε B hα hε hB => by
      have hsinhB : 0 ≤ Real.sinh (α * (B + ε)) := sinh_nonneg_of_nonneg (by positivity)
      refine ⟨α * (Real.sinh (α * (B + ε)) / ε) * B, by positivity, fun x i hx => ?_⟩
      have hr_ge : ε ≤ r2Eps x 0 ε 0 := r2Eps_ge_eps x 0 hε.le 0
      have hr_le : r2Eps x 0 ε 0 ≤ B + ε := (r2Eps_zero_le_add_eps x hε.le).trans (by linarith)
      have hsinh_nn : 0 ≤ Real.sinh (α * r2Eps x 0 ε 0) :=
        sinh_nonneg_of_nonneg (mul_nonneg hα.le (hε.trans_le hr_ge).le)
      have hfrac : Real.sinh (α * r2Eps x 0 ε 0) / r2Eps x 0 ε 0 ≤ Real.sinh (α * (B + ε)) / ε :=
        div_le_div₀ hsinhB (sinh_mono_le (mul_le_mul_of_nonneg_left hr_le hα.le)) hε hr_ge
      have hcoord : ‖x i‖ ≤ B := (norm_coord_le_lpNorm2 x i).trans hx
      constructor
      · unfold pinelisGrad2Re
        rw [abs_mul, abs_mul, abs_of_pos hα, abs_of_nonneg (div_nonneg hsinh_nn (hε.trans_le hr_ge).le)]
        exact mul_le_mul (mul_le_mul_of_nonneg_left hfrac hα.le)
          ((Complex.abs_re_le_norm _).trans hcoord) (abs_nonneg _) (by positivity)
      · unfold pinelisGrad2Im
        rw [abs_mul, abs_mul, abs_of_pos hα, abs_of_nonneg (div_nonneg hsinh_nn (hε.trans_le hr_ge).le)]
        exact mul_le_mul (mul_le_mul_of_nonneg_left hfrac hα.le)
          ((Complex.abs_im_le_norm _).trans hcoord) (abs_nonneg _) (by positivity))
    (fun x v ε α hε hα hj => pinelis_p2_one_step_taylor x v hε hα hj)
    norm_coord_le_lpNorm2
    M v hD hV hz hM_zero hM_meas hv_meas hv_nonneg hv_sum hjump hmart hvar

/-- **Unconditional Pinelis `ℓ⁴`-Freedman Vector Martingale Tail Inequality:**
No extra hypotheses. Proved from scratch via smoothed `cosh(α r_ε(M_k))`, `pinelis_p4_directional_derivs`,
optional stopping, `ε → 0⁺`, and `pinelis_exp_tail_optimization`. -/
theorem pinelis_freedman_lp4 {Ω ι : Type*} [Fintype ι] {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    (ℱ : ℕ → MeasurableSpace Ω) (hℱ_mono : Monotone ℱ)
    (N : ℕ) (hℱ_le : ∀ k ≤ N, ℱ k ≤ mΩ)
    (M : ℕ → Ω → (ι → ℂ)) (v : ℕ → Ω → ℝ)
    {D V z : ℝ} (hD : 0 < D) (hV : 0 < V) (hz : 0 < z)
    (hM_zero : ∀ ω, M 0 ω = 0)
    (hM_meas : ∀ k ≤ N, StronglyMeasurable[ℱ k] (M k))
    (hv_meas : ∀ k < N, StronglyMeasurable[ℱ k] (v k))
    (hv_nonneg : ∀ k < N, ∀ ω, 0 ≤ v k ω)
    (hv_sum : ∀ ω, ∑ k ∈ Finset.range N, v k ω ≤ V)
    (hjump : ∀ k < N, ∀ ω, lpNorm4 (M (k + 1) ω - M k ω) ≤ D)
    (hmart : ∀ k < N, ∀ i : ι,
      μ[fun ω => (M (k + 1) ω i - M k ω i).re | ℱ k] =ᵐ[μ] 0 ∧
      μ[fun ω => (M (k + 1) ω i - M k ω i).im | ℱ k] =ᵐ[μ] 0)
    (hvar : ∀ k < N, ∀ᵐ ω ∂μ,
      μ[fun ω => (lpNorm4 (M (k + 1) ω - M k ω)) ^ 2 | ℱ k] ω ≤ v k ω) :
    μ {ω | ∃ k ≤ N, z ≤ lpNorm4 (M k ω)} ≤
      ENNReal.ofReal (2 * Real.exp (-(1 / (8 * Real.exp 1)) * min (z ^ 2 / V) (z / D))) := by
  have h8 : 4 * (2 * Real.exp 1) = 8 * Real.exp 1 := by ring
  rw [← h8]
  refine pinelis_freedman_core ℱ hℱ_mono N hℱ_le
    lpNorm4 (fun x ε => r4Eps x 0 ε 0) pinelisGrad4Re pinelisGrad4Im (2 * Real.exp 1)
    (by linarith [exp_one_bounds.1])
    lpNorm4_nonneg continuous_lpNorm4 lpNorm4_zero lpNorm4_add_le
    (fun ε _ => continuous_r4Eps0 ε) (fun x ε _ => lpNorm4_le_r4Eps0 x ε)
    (fun ε hε => by
      simp only [r4Eps, Pi.zero_apply, Complex.ofReal_zero, zero_mul, add_zero, norm_zero,
        zero_pow (by norm_num : 4 ≠ 0), Finset.sum_const_zero, zero_add]
      rw [show ε ^ 4 = (ε ^ 2) ^ 2 by ring, Real.sqrt_sq (sq_nonneg ε), Real.sqrt_sq hε.le])
    (fun x ε hε => r4Eps_zero_le_add_eps x hε.le)
    (fun α ε i hε => (continuous_const.mul ((Real.continuous_sinh.comp
      (continuous_const.mul (continuous_r4Eps0 ε))).div ((continuous_r4Eps0 ε).pow 3)
      fun x => (pow_pos (r4Eps_pos_of_eps_pos x 0 hε 0) 3).ne')).mul
      (((continuous_norm.comp (continuous_apply i)).pow 2).mul (Complex.continuous_re.comp (continuous_apply i))))
    (fun α ε i hε => (continuous_const.mul ((Real.continuous_sinh.comp
      (continuous_const.mul (continuous_r4Eps0 ε))).div ((continuous_r4Eps0 ε).pow 3)
      fun x => (pow_pos (r4Eps_pos_of_eps_pos x 0 hε 0) 3).ne')).mul
      (((continuous_norm.comp (continuous_apply i)).pow 2).mul (Complex.continuous_im.comp (continuous_apply i))))
    (fun α ε B hα hε hB => by
      have hsinhB : 0 ≤ Real.sinh (α * (B + ε)) := sinh_nonneg_of_nonneg (by positivity)
      refine ⟨α * (Real.sinh (α * (B + ε)) / ε ^ 3) * B ^ 3, by positivity, fun x i hx => ?_⟩
      have hr_ge : ε ≤ r4Eps x 0 ε 0 := r4Eps_ge_eps x 0 hε.le 0
      have hr_le : r4Eps x 0 ε 0 ≤ B + ε := (r4Eps_zero_le_add_eps x hε.le).trans (by linarith)
      have hsinh_nn : 0 ≤ Real.sinh (α * r4Eps x 0 ε 0) :=
        sinh_nonneg_of_nonneg (mul_nonneg hα.le (hε.trans_le hr_ge).le)
      have hfrac : Real.sinh (α * r4Eps x 0 ε 0) / (r4Eps x 0 ε 0) ^ 3 ≤
          Real.sinh (α * (B + ε)) / ε ^ 3 :=
        div_le_div₀ hsinhB (sinh_mono_le (mul_le_mul_of_nonneg_left hr_le hα.le))
          (pow_pos hε 3) (pow_le_pow_left₀ hε.le hr_ge 3)
      have hcoord : ‖x i‖ ≤ B := (norm_coord_le_lpNorm4 x i).trans hx
      have hpow2 : ‖x i‖ ^ 2 ≤ B ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hcoord 2
      constructor
      · unfold pinelisGrad4Re
        rw [abs_mul, abs_mul, abs_mul, abs_of_pos hα,
          abs_of_nonneg (div_nonneg hsinh_nn (pow_nonneg (hε.trans_le hr_ge).le 3)),
          abs_of_nonneg (sq_nonneg _)]
        have h3 : ‖x i‖ ^ 2 * |(x i).re| ≤ B ^ 3 :=
          (mul_le_mul hpow2 ((Complex.abs_re_le_norm _).trans hcoord) (abs_nonneg _) (sq_nonneg _)).trans_eq (by ring)
        exact mul_le_mul (mul_le_mul_of_nonneg_left hfrac hα.le) h3 (by positivity) (by positivity)
      · unfold pinelisGrad4Im
        rw [abs_mul, abs_mul, abs_mul, abs_of_pos hα,
          abs_of_nonneg (div_nonneg hsinh_nn (pow_nonneg (hε.trans_le hr_ge).le 3)),
          abs_of_nonneg (sq_nonneg _)]
        have h3 : ‖x i‖ ^ 2 * |(x i).im| ≤ B ^ 3 :=
          (mul_le_mul hpow2 ((Complex.abs_im_le_norm _).trans hcoord) (abs_nonneg _) (sq_nonneg _)).trans_eq (by ring)
        exact mul_le_mul (mul_le_mul_of_nonneg_left hfrac hα.le) h3 (by positivity) (by positivity))
    (fun x v ε α hε hα hj => pinelis_p4_one_step_taylor x v hε hα hj)
    norm_coord_le_lpNorm4
    M v hD hV hz hM_zero hM_meas hv_meas hv_nonneg hv_sum hjump hmart hvar

/-- **Hilbert–Schmidt Matrix Martingale Pinelis Tail Bound:**
direct specialization of `pinelis_freedman_lp2` to `Matrix m n ℂ` via flattening `m × n`. -/
theorem pinelis_freedman_hsNorm {Ω m n : Type*} [Fintype m] [Fintype n]
    {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (ℱ : ℕ → MeasurableSpace Ω) (hℱ_mono : Monotone ℱ)
    (N : ℕ) (hℱ_le : ∀ k ≤ N, ℱ k ≤ mΩ)
    (M : ℕ → Ω → Matrix m n ℂ) (v : ℕ → Ω → ℝ)
    {D V z : ℝ} (hD : 0 < D) (hV : 0 < V) (hz : 0 < z)
    (hM_zero : ∀ ω, M 0 ω = 0)
    (hM_meas : ∀ k ≤ N, StronglyMeasurable[ℱ k] (M k))
    (hv_meas : ∀ k < N, StronglyMeasurable[ℱ k] (v k))
    (hv_nonneg : ∀ k < N, ∀ ω, 0 ≤ v k ω)
    (hv_sum : ∀ ω, ∑ k ∈ Finset.range N, v k ω ≤ V)
    (hjump : ∀ k < N, ∀ ω, hsNorm (M (k + 1) ω - M k ω) ≤ D)
    (hmart : ∀ k < N, ∀ i : m, ∀ j : n,
      μ[fun ω => (M (k + 1) ω i j - M k ω i j).re | ℱ k] =ᵐ[μ] 0 ∧
      μ[fun ω => (M (k + 1) ω i j - M k ω i j).im | ℱ k] =ᵐ[μ] 0)
    (hvar : ∀ k < N, ∀ᵐ ω ∂μ,
      μ[fun ω => hsNormSq (M (k + 1) ω - M k ω) | ℱ k] ω ≤ v k ω) :
    μ {ω | ∃ k ≤ N, z ≤ hsNorm (M k ω)} ≤
      ENNReal.ofReal (2 * Real.exp (-(1 / (4 * Real.exp 1)) * min (z ^ 2 / V) (z / D))) := by
  let flat : Matrix m n ℂ → (m × n → ℂ) := fun A p => A p.1 p.2
  have hflat_norm : ∀ A : Matrix m n ℂ, lpNorm2 (flat A) = hsNorm A := fun A => by
    unfold lpNorm2 hsNorm hsNormSq flat
    rw [Fintype.sum_prod_type]
  have hflat_cont : Continuous flat :=
    continuous_pi fun p => (continuous_apply p.2).comp (continuous_apply p.1)
  have hflat_sub : ∀ k ω, flat (M (k + 1) ω) - flat (M k ω) = flat (M (k + 1) ω - M k ω) :=
    fun _ _ => rfl
  have hres := pinelis_freedman_lp2 (ι := m × n) ℱ hℱ_mono N hℱ_le
    (fun k ω => flat (M k ω)) v hD hV hz
    (fun ω => by ext p; simp [flat, hM_zero ω])
    (fun k hk => hflat_cont.comp_stronglyMeasurable (hM_meas k hk))
    hv_meas hv_nonneg hv_sum
    (fun k hk ω => by rw [hflat_sub, hflat_norm]; exact hjump k hk ω)
    (fun k hk p => hmart k hk p.1 p.2)
    (fun k hk => by
      filter_upwards [hvar k hk] with ω hω
      have heq : (fun ω' => (lpNorm2 (flat (M (k + 1) ω') - flat (M k ω'))) ^ 2) =
          (fun ω' => hsNormSq (M (k + 1) ω' - M k ω')) := by
        ext ω'; rw [hflat_sub, hflat_norm, hsNorm_sq]
      rwa [heq])
  simpa only [hflat_norm] using hres

/-- **Complex Scalar Martingale Pinelis Tail Bound (weighted entries):**
direct 1-coordinate specialization of `pinelis_freedman_lp2`. -/
theorem pinelis_freedman_scalar {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    (ℱ : ℕ → MeasurableSpace Ω) (hℱ_mono : Monotone ℱ)
    (N : ℕ) (hℱ_le : ∀ k ≤ N, ℱ k ≤ mΩ)
    (M : ℕ → Ω → ℂ) (v : ℕ → Ω → ℝ)
    {D V z : ℝ} (hD : 0 < D) (hV : 0 < V) (hz : 0 < z)
    (hM_zero : ∀ ω, M 0 ω = 0)
    (hM_meas : ∀ k ≤ N, StronglyMeasurable[ℱ k] (M k))
    (hv_meas : ∀ k < N, StronglyMeasurable[ℱ k] (v k))
    (hv_nonneg : ∀ k < N, ∀ ω, 0 ≤ v k ω)
    (hv_sum : ∀ ω, ∑ k ∈ Finset.range N, v k ω ≤ V)
    (hjump : ∀ k < N, ∀ ω, ‖M (k + 1) ω - M k ω‖ ≤ D)
    (hmart : ∀ k < N,
      μ[fun ω => (M (k + 1) ω - M k ω).re | ℱ k] =ᵐ[μ] 0 ∧
      μ[fun ω => (M (k + 1) ω - M k ω).im | ℱ k] =ᵐ[μ] 0)
    (hvar : ∀ k < N, ∀ᵐ ω ∂μ,
      μ[fun ω => ‖M (k + 1) ω - M k ω‖ ^ 2 | ℱ k] ω ≤ v k ω) :
    μ {ω | ∃ k ≤ N, z ≤ ‖M k ω‖} ≤
      ENNReal.ofReal (2 * Real.exp (-(1 / (4 * Real.exp 1)) * min (z ^ 2 / V) (z / D))) := by
  have hnorm : ∀ c : ℂ, lpNorm2 (fun _ : Unit => c) = ‖c‖ := fun c => by
    simp [lpNorm2, Real.sqrt_sq (norm_nonneg c)]
  have hres := pinelis_freedman_lp2 (ι := Unit) ℱ hℱ_mono N hℱ_le
    (fun k ω _ => M k ω) v hD hV hz
    (fun ω => by ext; simp [hM_zero ω])
    (fun k hk => (continuous_pi fun _ => continuous_id).comp_stronglyMeasurable (hM_meas k hk))
    hv_meas hv_nonneg hv_sum
    (fun k hk ω => by
      change lpNorm2 (fun _ : Unit => M (k + 1) ω - M k ω) ≤ D
      rw [hnorm]; exact hjump k hk ω)
    (fun k hk _ => hmart k hk)
    (fun k hk => by
      filter_upwards [hvar k hk] with ω hω
      have heq : (fun ω' => (lpNorm2 ((fun _ : Unit => M (k + 1) ω') - (fun _ : Unit => M k ω'))) ^ 2) =
          (fun ω' => ‖M (k + 1) ω' - M k ω'‖ ^ 2) := by
        ext ω'; exact congrArg (· ^ 2) (hnorm (M (k + 1) ω' - M k ω'))
      simpa only [heq] using hω)
  simpa only [hnorm] using hres

end PinelisFreedman

/-!
================================================================================
## Section 3: Lyapunov Potential `Φ = 𝒫 - 10 ℓ 𝒜`, Negative Drift & Duration Decay

================================================================================
-/

section LyapunovDuration

/-- Total exterior scattering score `𝒜 = ∑_{i ∈ R} m_i`. -/
def scoreA {Ω : Type*} (R : Finset Ω) (m : Ω → ℝ) : ℝ :=
  ∑ i ∈ R, m i

/-- Sum of squared exterior scattering scores `𝒫 = ∑_{i ∈ R} m_i²`. -/
def scoreP {Ω : Type*} (R : Finset Ω) (m : Ω → ℝ) : ℝ :=
  ∑ i ∈ R, (m i) ^ 2

/-- Heat-clearing Lyapunov duration potential `Φ = 𝒫 - 10 ℓ 𝒜`. -/
def lyapunovPhi {Ω : Type*} (ℓ : ℝ) (R : Finset Ω) (m : Ω → ℝ) : ℝ :=
  scoreP R m - 10 * ℓ * scoreA R m

lemma scoreA_nonneg {Ω : Type*} (R : Finset Ω) (m : Ω → ℝ) (hm : ∀ i ∈ R, 0 ≤ m i) :
    0 ≤ scoreA R m := Finset.sum_nonneg hm

lemma scoreP_nonneg {Ω : Type*} (R : Finset Ω) (m : Ω → ℝ) :
    0 ≤ scoreP R m := Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma scoreP_le_max_mul_scoreA {Ω : Type*} (R : Finset Ω) (m : Ω → ℝ) {M : ℝ}
    (hm_nn : ∀ i ∈ R, 0 ≤ m i) (hm_le : ∀ i ∈ R, m i ≤ M) :
    scoreP R m ≤ M * scoreA R m := by
  unfold scoreP scoreA
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i hi => ?_
  rw [sq]; exact mul_le_mul_of_nonneg_right (hm_le i hi) (hm_nn i hi)

lemma sum_score_pow4_le {Ω : Type*} (R : Finset Ω) (m : Ω → ℝ) {M r_star : ℝ}
    (hM : 0 ≤ M) (hm_nn : ∀ i ∈ R, 0 ≤ m i) (hm_le : ∀ i ∈ R, m i ≤ M) (hA : scoreA R m ≤ r_star) :
    ∑ i ∈ R, (m i) ^ 4 ≤ M ^ 3 * r_star := by
  calc ∑ i ∈ R, (m i) ^ 4
      = ∑ i ∈ R, (m i) ^ 3 * m i := Finset.sum_congr rfl fun _ _ => by ring
    _ ≤ ∑ i ∈ R, M ^ 3 * m i := Finset.sum_le_sum fun i hi =>
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (hm_nn i hi) (hm_le i hi) 3) (hm_nn i hi)
    _ = M ^ 3 * scoreA R m := (Finset.mul_sum _ _ _).symm
    _ ≤ M ^ 3 * r_star := mul_le_mul_of_nonneg_left hA (pow_nonneg hM 3)

/-- Exact deterministic lower bound `-10 ℓ r_* ≤ Φ`. -/
theorem lyapunovPhi_ge_neg_ten_mul {Ω : Type*} (R : Finset Ω) (m : Ω → ℝ) {ℓ r_star : ℝ}
    (hℓ : 0 ≤ ℓ) (hA : scoreA R m ≤ r_star) :
    -(10 * ℓ * r_star) ≤ lyapunovPhi ℓ R m := by
  unfold lyapunovPhi
  have hP := scoreP_nonneg R m
  nlinarith

/-- Exact deterministic upper bound `Φ ≤ 0` on every legal prestate (`∀ i ∈ R, 0 ≤ m_i ≤ 10 ℓ`,
in particular `m_i ≤ 8 ℓ`). -/
theorem lyapunovPhi_nonpos_of_cap {Ω : Type*} (R : Finset Ω) (m : Ω → ℝ) {ℓ : ℝ}
    (hm_nn : ∀ i ∈ R, 0 ≤ m i) (hm_cap : ∀ i ∈ R, m i ≤ 10 * ℓ) :
    lyapunovPhi ℓ R m ≤ 0 := by
  unfold lyapunovPhi
  have hP := scoreP_le_max_mul_scoreA R m hm_nn hm_cap
  linarith

/-- Continuous ridge decrease is nonincreasing for `Φ` whenever `0 ≤ m_i ≤ m'_i ≤ 5 ℓ`
(covering `m'_i ≤ 2 ℓ`). -/
theorem lyapunovPhi_antitone_on_ridge {Ω : Type*} (R : Finset Ω) (m m' : Ω → ℝ) {ℓ : ℝ}
    (hinc : ∀ i ∈ R, m i ≤ m' i) (hcap : ∀ i ∈ R, m i + m' i ≤ 10 * ℓ) :
    lyapunovPhi ℓ R m' ≤ lyapunovPhi ℓ R m := by
  unfold lyapunovPhi scoreP scoreA
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun i hi => ?_
  have h1 := hinc i hi
  have h2 := hcap i hi
  nlinarith

/-- Exact algebraic single-step change of `Φ` when deleting pivot `x ∈ R` with survivor score
increments `δ i = m' i - m i`. -/
theorem lyapunovPhi_step_decomp {Ω : Type*} [DecidableEq Ω] (R : Finset Ω) (x : Ω) (hx : x ∈ R)
    (ℓ : ℝ) (m m' : Ω → ℝ) :
    lyapunovPhi ℓ (R.erase x) m' - lyapunovPhi ℓ R m =
      -(m x) ^ 2 + (∑ i ∈ R.erase x, (2 * m i * (m' i - m i) + (m' i - m i) ^ 2)) -
        10 * ℓ * (scoreA (R.erase x) m' - scoreA R m) := by
  unfold lyapunovPhi scoreP
  have hP_split : ∑ i ∈ R, (m i) ^ 2 = (m x) ^ 2 + ∑ i ∈ R.erase x, (m i) ^ 2 :=
    (Finset.add_sum_erase R (fun i => (m i) ^ 2) hx).symm
  have hdiff : ∑ i ∈ R.erase x, (m' i) ^ 2 - ∑ i ∈ R.erase x, (m i) ^ 2 =
      ∑ i ∈ R.erase x, (2 * m i * (m' i - m i) + (m' i - m i) ^ 2) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  linarith

/-- **Exact Potential-Drift Scale Inequality via `heat_duration_potential_margin`:**
For `H = t^{1+δ}`, `ℓ = t^{1+e}`, `r_* = t^{-ν}` (`0 < t ≤ 1`),
`√t (r_* ℓ H)^{1/4} / ℓ = t^{(δ - 3e - ν)/4} ≤ t^{-0.014 δ}`. -/
theorem heat_duration_scale_margin {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) :
    let H : ℝ := t ^ (1 + deltaPar)
    let ℓ : ℝ := t ^ (1 + ePar)
    let r_star : ℝ := t ^ (-nuPar)
    Real.sqrt t * (r_star * ℓ * H) ^ ((1 : ℝ) / 4) / ℓ =
      t ^ ((deltaPar - 3 * ePar - nuPar) / 4) ∧
    t ^ ((deltaPar - 3 * ePar - nuPar) / 4) ≤ t ^ (-(14 / 1000 : ℝ) * deltaPar) := by
  intro H ℓ r_star
  have hsqrt : Real.sqrt t = t ^ ((1 : ℝ) / 2) := Real.sqrt_eq_rpow t
  have hprod : r_star * ℓ * H = t ^ (-nuPar + (1 + ePar) + (1 + deltaPar)) := by
    dsimp only [r_star, ℓ, H]
    rw [← Real.rpow_add ht0, ← Real.rpow_add ht0]
  have heq : Real.sqrt t * (r_star * ℓ * H) ^ ((1 : ℝ) / 4) / ℓ =
      t ^ ((deltaPar - 3 * ePar - nuPar) / 4) := by
    rw [hsqrt, hprod, ← Real.rpow_mul ht0.le, ← Real.rpow_add ht0]
    dsimp only [ℓ]
    rw [← Real.rpow_sub ht0]
    congr 1; ring
  have hle : t ^ ((deltaPar - 3 * ePar - nuPar) / 4) ≤ t ^ (-(14 / 1000 : ℝ) * deltaPar) :=
    Real.rpow_le_rpow_of_exponent_ge ht0 ht1 heat_duration_potential_margin.le
  exact ⟨heq, hle⟩

/-- **Hölder / Cauchy–Schwarz Fourth-Sum Bound for Linear Score Drift:**
`√(∑_{i ∈ R} m_i² v_i²) ≤ (M³ r_* · (∑_{i ∈ R} v_i⁴))^{1/4}`. -/
theorem score_linear_drift_holder {Ω : Type*} (R : Finset Ω) (m v_norm : Ω → ℝ)
    {M r_star V4 : ℝ} (hM : 0 ≤ M) (hr : 0 ≤ r_star) (hV4 : 0 ≤ V4)
    (hm_nn : ∀ i ∈ R, 0 ≤ m i) (hm_cap : ∀ i ∈ R, m i ≤ M) (hA : scoreA R m ≤ r_star)
    (hv4 : ∑ i ∈ R, (v_norm i) ^ 4 ≤ V4) :
    Real.sqrt (∑ i ∈ R, (m i) ^ 2 * (v_norm i) ^ 2) ≤ (M ^ 3 * r_star * V4) ^ ((1 : ℝ) / 4) := by
  have hm4 := sum_score_pow4_le R m hM hm_nn hm_cap hA
  have hcs := real_sum_mul_sq_le R (fun i => (m i) ^ 2) (fun i => (v_norm i) ^ 2)
  have hm4_eq : ∑ i ∈ R, ((m i) ^ 2) ^ 2 = ∑ i ∈ R, (m i) ^ 4 :=
    Finset.sum_congr rfl fun _ _ => by ring
  have hv4_eq : ∑ i ∈ R, ((v_norm i) ^ 2) ^ 2 = ∑ i ∈ R, (v_norm i) ^ 4 :=
    Finset.sum_congr rfl fun _ _ => by ring
  rw [hm4_eq, hv4_eq] at hcs
  have hsum_nn : 0 ≤ ∑ i ∈ R, (m i) ^ 2 * (v_norm i) ^ 2 :=
    Finset.sum_nonneg fun _ _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have hpow4 : (Real.sqrt (∑ i ∈ R, (m i) ^ 2 * (v_norm i) ^ 2)) ^ 4 ≤ M ^ 3 * r_star * V4 := by
    calc (Real.sqrt (∑ i ∈ R, (m i) ^ 2 * (v_norm i) ^ 2)) ^ 4
        = ((Real.sqrt (∑ i ∈ R, (m i) ^ 2 * (v_norm i) ^ 2)) ^ 2) ^ 2 := by ring
      _ = (∑ i ∈ R, (m i) ^ 2 * (v_norm i) ^ 2) ^ 2 := by rw [Real.sq_sqrt hsum_nn]
      _ ≤ (∑ i ∈ R, (m i) ^ 4) * (∑ i ∈ R, (v_norm i) ^ 4) := hcs
      _ ≤ (M ^ 3 * r_star) * V4 :=
          mul_le_mul hm4 hv4 (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)
  have hrhs_pow4 : ((M ^ 3 * r_star * V4) ^ ((1 : ℝ) / 4)) ^ 4 = M ^ 3 * r_star * V4 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num
  exact le_of_pow_le_pow_left₀ (by norm_num : 4 ≠ 0)
    (Real.rpow_nonneg (by positivity) _) (hrhs_pow4.symm ▸ hpow4)

/-- **Single-Step Strict Negative Drift of `Φ = 𝒫 - 10 ℓ 𝒜`:**
Combines the deleted pivot square `-m_x²` (`≤ -4 ℓ²` on primaries, `≤ 0` on extras) with
the linear drift bound using `heat_duration_scale_margin` and subleading `o(ℓ²)` errors. -/
theorem lyapunovPhi_single_step_drift {t m_x U_norm C_lin C_sub EΔΦ : ℝ}
    (ht0 : 0 < t) (ht1 : t ≤ 1) (hU : 0 ≤ U_norm) (hClin : 0 ≤ C_lin)
    (hsub_le : C_sub ≤ 3)
    (hE_bound :
      let H := t ^ (1 + deltaPar)
      let ℓ := t ^ (1 + ePar)
      let r_star := t ^ (-nuPar)
      EΔΦ ≤ -(m_x ^ 2) +
        C_lin * Real.sqrt t * (U_norm + t) * ℓ * (r_star * ℓ * H) ^ ((1 : ℝ) / 4) +
        C_sub * ℓ ^ 2) :
    let ℓ := t ^ (1 + ePar)
    (2 * ℓ ≤ m_x → EΔΦ ≤ -(ℓ ^ 2) +
      C_lin * ℓ ^ 2 * t ^ (-(14 / 1000 : ℝ) * deltaPar) * (U_norm + t)) ∧
    EΔΦ ≤ (3 + C_lin * (U_norm + t)) * ℓ ^ 2 * t ^ (-(14 / 1000 : ℝ) * deltaPar) := by
  intro ℓ
  set H : ℝ := t ^ (1 + deltaPar)
  set r_star : ℝ := t ^ (-nuPar)
  have hℓ_pos : 0 < ℓ := Real.rpow_pos_of_pos ht0 _
  have hsc := heat_duration_scale_margin ht0 ht1
  have hlin_le : C_lin * Real.sqrt t * (U_norm + t) * ℓ * (r_star * ℓ * H) ^ ((1 : ℝ) / 4) ≤
      C_lin * ℓ ^ 2 * t ^ (-(14 / 1000 : ℝ) * deltaPar) * (U_norm + t) := by
    have hid : C_lin * Real.sqrt t * (U_norm + t) * ℓ * (r_star * ℓ * H) ^ ((1 : ℝ) / 4) =
        C_lin * ℓ ^ 2 * (Real.sqrt t * (r_star * ℓ * H) ^ ((1 : ℝ) / 4) / ℓ) * (U_norm + t) := by
      field_simp [hℓ_pos.ne']
    rw [hid, hsc.1]
    have hcoeff : 0 ≤ C_lin * ℓ ^ 2 := by positivity
    have hUt : 0 ≤ U_norm + t := by linarith
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsc.2 hcoeff) hUt
  have ht_ge1 : 1 ≤ t ^ (-(14 / 1000 : ℝ) * deltaPar) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos ht0 ht1
      (by unfold deltaPar; norm_num)
  refine ⟨fun hprim => ?_, ?_⟩
  · have hmx : 4 * ℓ ^ 2 ≤ m_x ^ 2 := by nlinarith
    have hsub : C_sub * ℓ ^ 2 ≤ 3 * ℓ ^ 2 := mul_le_mul_of_nonneg_right hsub_le (sq_nonneg ℓ)
    linarith
  · have hsub : C_sub * ℓ ^ 2 ≤ 3 * ℓ ^ 2 * t ^ (-(14 / 1000 : ℝ) * deltaPar) := by
      nlinarith [sq_nonneg ℓ]
    have hmx0 : 0 ≤ m_x ^ 2 := sq_nonneg m_x
    linarith

/-- **Deterministic Barrier-Implies-Termination Step Bound:**
If `Φ_0 ≤ 0`, `Φ_k ≥ -10 ℓ r_*`, single-step drift `≤ -ℓ² I_k + err_k`, total error `≤ E_tot`,
and martingale partial sum `∑_{k < n} dM_k ≤ B_mart`, then the active primary count is bounded
deterministically by `10 r_* / ℓ + (E_tot + B_mart) / ℓ²`. -/
theorem lyapunov_deterministic_step_bound (n : ℕ) (Φ I_prim drift err dM : ℕ → ℝ)
    {ℓ r_star E_tot B_mart : ℝ} (hℓ : 0 < ℓ)
    (hΦ0 : Φ 0 ≤ 0) (hΦn : -(10 * ℓ * r_star) ≤ Φ n)
    (hdecomp : ∀ k < n, Φ (k + 1) - Φ k = drift k + dM k)
    (hdrift : ∀ k < n, drift k ≤ -(ℓ ^ 2) * I_prim k + err k)
    (herr : ∑ k ∈ Finset.range n, err k ≤ E_tot)
    (hmart : ∑ k ∈ Finset.range n, dM k ≤ B_mart) :
    ∑ k ∈ Finset.range n, I_prim k ≤ 10 * r_star / ℓ + (E_tot + B_mart) / ℓ ^ 2 := by
  have htele : Φ n - Φ 0 = ∑ k ∈ Finset.range n, (Φ (k + 1) - Φ k) := by
    clear hΦ0 hΦn hdecomp hdrift herr hmart
    induction n with
    | zero => simp
    | succ m ih => rw [Finset.sum_range_succ, ← ih]; ring
  have hsum_le : Φ n - Φ 0 ≤ -(ℓ ^ 2) * (∑ k ∈ Finset.range n, I_prim k) + E_tot + B_mart := by
    rw [htele]
    calc ∑ k ∈ Finset.range n, (Φ (k + 1) - Φ k)
        = ∑ k ∈ Finset.range n, (drift k + dM k) :=
          Finset.sum_congr rfl fun k hk => hdecomp k (Finset.mem_range.mp hk)
      _ ≤ ∑ k ∈ Finset.range n, (-(ℓ ^ 2) * I_prim k + err k + dM k) :=
          Finset.sum_le_sum fun k hk => by linarith [hdrift k (Finset.mem_range.mp hk)]
      _ = -(ℓ ^ 2) * (∑ k ∈ Finset.range n, I_prim k) +
            (∑ k ∈ Finset.range n, err k) + (∑ k ∈ Finset.range n, dM k) := by
          simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      _ ≤ -(ℓ ^ 2) * (∑ k ∈ Finset.range n, I_prim k) + E_tot + B_mart := by linarith
  have hmul : ℓ ^ 2 * (∑ k ∈ Finset.range n, I_prim k) ≤ 10 * ℓ * r_star + E_tot + B_mart := by
    linarith
  have hℓ2_pos : 0 < ℓ ^ 2 := sq_pos_of_pos hℓ
  rw [show 10 * r_star / ℓ + (E_tot + B_mart) / ℓ ^ 2 =
      (10 * ℓ * r_star + E_tot + B_mart) / ℓ ^ 2 by field_simp [hℓ.ne']; ring,
    le_div_iff₀ hℓ2_pos, mul_comm]
  exact hmul

/-- Deterministic clearing termination: once the barrier `10 r_* / ℓ + (E_tot + B_mart) / ℓ² < N_prim`
holds, the heat algorithm cannot reach `N_prim` primary queries. -/
theorem lyapunov_clearing_terminates_before_N (n N_prim : ℕ) (Φ I_prim drift err dM : ℕ → ℝ)
    {ℓ r_star E_tot B_mart : ℝ} (hℓ : 0 < ℓ)
    (hΦ0 : Φ 0 ≤ 0) (hΦn : -(10 * ℓ * r_star) ≤ Φ n)
    (hdecomp : ∀ k < n, Φ (k + 1) - Φ k = drift k + dM k)
    (hdrift : ∀ k < n, drift k ≤ -(ℓ ^ 2) * I_prim k + err k)
    (herr : ∑ k ∈ Finset.range n, err k ≤ E_tot)
    (hmart : ∑ k ∈ Finset.range n, dM k ≤ B_mart)
    (hbarrier : 10 * r_star / ℓ + (E_tot + B_mart) / ℓ ^ 2 < (N_prim : ℝ)) :
    ∑ k ∈ Finset.range n, I_prim k < (N_prim : ℝ) :=
  (lyapunov_deterministic_step_bound n Φ I_prim drift err dM hℓ hΦ0 hΦn
    hdecomp hdrift herr hmart).trans_lt hbarrier

/-- Sum of `{0, 1}`-valued terms equals a natural number cast. -/
private lemma sum_zero_one_eq_natCast {n : ℕ} (f : ℕ → ℝ)
    (hf : ∀ k < n, f k = 0 ∨ f k = 1) :
    ∃ c : ℕ, ∑ k ∈ Finset.range n, f k = (c : ℝ) := by
  induction n with
  | zero => exact ⟨0, by simp⟩
  | succ m ih =>
    obtain ⟨c, hc⟩ := ih fun k hk => hf k (Nat.lt_succ_of_lt hk)
    rcases hf m (Nat.lt_succ_self m) with h0 | h1
    · exact ⟨c, by rw [Finset.sum_range_succ, hc, h0, add_zero]⟩
    · exact ⟨c + 1, by rw [Finset.sum_range_succ, hc, h1]; push_cast; rfl⟩

/-- **Conditional-Markov Geometric Duration Decay:**
Iterating conditional expectations of `Φ = 𝒫 - 10 ℓ 𝒜` from the stopping time of completing
`m · L_blk` active primary queries proves
`μ {ω | m · L_blk ≤ ∑_{k < N} I_prim k ω} ≤ (1 / 2)^m = exp(-(log 2) m)`. -/
theorem lyapunov_conditional_markov_duration_tail {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    (ℱ : ℕ → MeasurableSpace Ω) (hℱ_mono : Monotone ℱ)
    (N : ℕ) (hℱ_le : ∀ k ≤ N, ℱ k ≤ mΩ)
    (Φ I_prim err : ℕ → Ω → ℝ)
    {ℓ r_star E_bud B_Φ : ℝ} (hℓ : 0 < ℓ)
    (hΦ_meas : ∀ k ≤ N, StronglyMeasurable[ℱ k] (Φ k))
    (hΦ_lower : ∀ k ≤ N, ∀ ω, -(10 * ℓ * r_star) ≤ Φ k ω)
    (hΦ_upper : ∀ k ≤ N, ∀ ω, Φ k ω ≤ B_Φ)
    (hI_meas : ∀ k < N, StronglyMeasurable[ℱ k] (I_prim k))
    (hI_01 : ∀ k < N, ∀ ω, I_prim k ω = 0 ∨ I_prim k ω = 1)
    (hΦ_nonpos_active : ∀ k < N, ∀ ω, I_prim k ω = 1 → Φ k ω ≤ 0)
    (herr_meas : ∀ k < N, StronglyMeasurable[ℱ k] (err k))
    (herr_nn : ∀ k < N, ∀ ω, 0 ≤ err k ω)
    (herr_sum : ∀ ω, ∑ k ∈ Finset.range N, err k ω ≤ E_bud)
    (hdrift : ∀ k < N, ∀ᵐ ω ∂μ,
      μ[fun ω => Φ (k + 1) ω - Φ k ω | ℱ k] ω ≤ -(ℓ ^ 2) * I_prim k ω + err k ω)
    {L_blk : ℕ} (hL_pos : 1 ≤ L_blk)
    (hL_ge : 2 * (10 * r_star / ℓ + E_bud / ℓ ^ 2) ≤ (L_blk : ℝ)) :
    ∀ m : ℕ,
      μ {ω | ((m * L_blk : ℕ) : ℝ) ≤ ∑ k ∈ Finset.range N, I_prim k ω} ≤
        ENNReal.ofReal ((1 / 2 : ℝ) ^ m) := by
  let S : ℕ → Ω → ℝ := fun k ω => ∑ j ∈ Finset.range k, I_prim j ω
  have hI_nn : ∀ k < N, ∀ ω, 0 ≤ I_prim k ω := fun k hk ω => by
    rcases hI_01 k hk ω with h | h <;> linarith
  have hI_le1 : ∀ k < N, ∀ ω, I_prim k ω ≤ 1 := fun k hk ω => by
    rcases hI_01 k hk ω with h | h <;> linarith
  have hS_meas_Fk : ∀ k ≤ N, StronglyMeasurable[ℱ k] (S k) := by
    intro k hk
    have hmeas : Measurable[ℱ k] (S k) :=
      Finset.measurable_sum (Finset.range k) fun j hj =>
        ((hI_meas j (lt_of_lt_of_le (Finset.mem_range.mp hj) hk)).mono
          (hℱ_mono (Finset.mem_range.mp hj).le)).measurable
    exact hmeas.stronglyMeasurable
  have hΦ_int : ∀ k ≤ N, Integrable (Φ k) μ := fun k hk =>
    Integrable.of_bound ((hΦ_meas k hk).mono (hℱ_le k hk)).aestronglyMeasurable
      (max (10 * ℓ * r_star) |B_Φ|)
      (Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs, abs_le]
        constructor
        · linarith [hΦ_lower k hk ω, le_max_left (10 * ℓ * r_star) |B_Φ|]
        · exact (hΦ_upper k hk ω).trans ((le_abs_self B_Φ).trans (le_max_right _ _)))
  have hI_int : ∀ k < N, Integrable (I_prim k) μ := fun k hk =>
    Integrable.of_bound ((hI_meas k hk).mono (hℱ_le k hk.le)).aestronglyMeasurable 1
      (Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hI_nn k hk ω)]; exact hI_le1 k hk ω)
  have herr_int : ∀ k < N, Integrable (err k) μ := fun k hk =>
    Integrable.of_bound ((herr_meas k hk).mono (hℱ_le k hk.le)).aestronglyMeasurable E_bud
      (Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs, abs_of_nonneg (herr_nn k hk ω)]
        exact (Finset.single_le_sum (fun j hj => herr_nn j (Finset.mem_range.mp hj) ω)
          (Finset.mem_range.mpr hk)).trans (herr_sum ω))
  -- Telescoping conditional expectation from any `k₀ < N` on any `A ∈ ℱ k₀` with `Φ k₀ ≤ 0` on `A`
  have hrem_bound : ∀ k₀ < N, ∀ A : Set Ω, MeasurableSet[ℱ k₀] A →
      (∀ ω ∈ A, Φ k₀ ω ≤ 0) →
      ∫ ω in A, (∑ k ∈ Finset.Ico k₀ N, I_prim k ω) ∂μ ≤
        (10 * r_star / ℓ + E_bud / ℓ ^ 2) * μ.real A := by
    intro k₀ hk₀ A hA_Fk hA_Φ0
    have hA_meas : MeasurableSet A := hℱ_le k₀ hk₀.le A hA_Fk
    have hstep_int : ∀ k ∈ Finset.Ico k₀ N,
        ∫ ω in A, (Φ (k + 1) ω - Φ k ω) ∂μ ≤
          -(ℓ ^ 2) * (∫ ω in A, I_prim k ω ∂μ) + ∫ ω in A, err k ω ∂μ := by
      intro k hk
      have hk0 : k₀ ≤ k := (Finset.mem_Ico.mp hk).1
      have hkN : k < N := (Finset.mem_Ico.mp hk).2
      have hA_k : MeasurableSet[ℱ k] A := hℱ_mono hk0 A hA_Fk
      have hsub_int : Integrable (fun ω => Φ (k + 1) ω - Φ k ω) μ :=
        (hΦ_int (k + 1) hkN).sub (hΦ_int k hkN.le)
      have hset := setIntegral_condExp (hℱ_le k hkN.le) hsub_int hA_k
      rw [← hset]
      have hrhs_int : Integrable (fun ω => -(ℓ ^ 2) * I_prim k ω + err k ω) μ :=
        ((hI_int k hkN).const_mul (-(ℓ ^ 2))).add (herr_int k hkN)
      have hmono : ∫ ω in A, μ[fun ω => Φ (k + 1) ω - Φ k ω | ℱ k] ω ∂μ ≤
          ∫ ω in A, (-(ℓ ^ 2) * I_prim k ω + err k ω) ∂μ :=
        setIntegral_mono_ae_restrict integrable_condExp.integrableOn
          hrhs_int.integrableOn (ae_restrict_of_ae (hdrift k hkN))
      rw [integral_add ((hI_int k hkN).const_mul (-(ℓ ^ 2))).integrableOn
            (herr_int k hkN).integrableOn,
          integral_const_mul] at hmono
      exact hmono
    have hsum_steps : ∑ k ∈ Finset.Ico k₀ N, ∫ ω in A, (Φ (k + 1) ω - Φ k ω) ∂μ ≤
        -(ℓ ^ 2) * (∑ k ∈ Finset.Ico k₀ N, ∫ ω in A, I_prim k ω ∂μ) +
          ∑ k ∈ Finset.Ico k₀ N, ∫ ω in A, err k ω ∂μ := by
      calc ∑ k ∈ Finset.Ico k₀ N, ∫ ω in A, (Φ (k + 1) ω - Φ k ω) ∂μ
          ≤ ∑ k ∈ Finset.Ico k₀ N,
              (-(ℓ ^ 2) * (∫ ω in A, I_prim k ω ∂μ) + ∫ ω in A, err k ω ∂μ) :=
            Finset.sum_le_sum hstep_int
        _ = -(ℓ ^ 2) * (∑ k ∈ Finset.Ico k₀ N, ∫ ω in A, I_prim k ω ∂μ) +
              ∑ k ∈ Finset.Ico k₀ N, ∫ ω in A, err k ω ∂μ := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    have htele_int : ∑ k ∈ Finset.Ico k₀ N, ∫ ω in A, (Φ (k + 1) ω - Φ k ω) ∂μ =
        ∫ ω in A, (Φ N ω - Φ k₀ ω) ∂μ := by
      have hsub_on : ∀ k ∈ Finset.Ico k₀ N, IntegrableOn (fun ω => Φ (k + 1) ω - Φ k ω) A μ :=
        fun k hk => ((hΦ_int (k + 1) (Finset.mem_Ico.mp hk).2).sub
          (hΦ_int k (Finset.mem_Ico.mp hk).2.le)).integrableOn
      rw [← integral_finsetSum (Finset.Ico k₀ N) hsub_on]
      congr 1; funext ω
      exact Finset.sum_Ico_sub (f := fun k => Φ k ω) hk₀.le
    have hI_sum_eq : ∑ k ∈ Finset.Ico k₀ N, ∫ ω in A, I_prim k ω ∂μ =
        ∫ ω in A, (∑ k ∈ Finset.Ico k₀ N, I_prim k ω) ∂μ :=
      (integral_finsetSum (Finset.Ico k₀ N) fun k hk =>
        (hI_int k (Finset.mem_Ico.mp hk).2).integrableOn).symm
    have herr_sum_eq : ∑ k ∈ Finset.Ico k₀ N, ∫ ω in A, err k ω ∂μ =
        ∫ ω in A, (∑ k ∈ Finset.Ico k₀ N, err k ω) ∂μ :=
      (integral_finsetSum (Finset.Ico k₀ N) fun k hk =>
        (herr_int k (Finset.mem_Ico.mp hk).2).integrableOn).symm
    have hΦ_diff_ge : -(10 * ℓ * r_star) * μ.real A ≤ ∫ ω in A, (Φ N ω - Φ k₀ ω) ∂μ := by
      have hc : -(10 * ℓ * r_star) * μ.real A = ∫ _ in A, -(10 * ℓ * r_star) ∂μ := by
        rw [setIntegral_const, smul_eq_mul, mul_comm]
      rw [hc]
      refine setIntegral_mono_on (integrableOn_const (measure_ne_top μ A))
        ((hΦ_int N le_rfl).sub (hΦ_int k₀ hk₀.le)).integrableOn hA_meas fun ω hω => ?_
      linarith [hΦ_lower N le_rfl ω, hA_Φ0 ω hω]
    have herr_le : ∫ ω in A, (∑ k ∈ Finset.Ico k₀ N, err k ω) ∂μ ≤ E_bud * μ.real A := by
      have hc : E_bud * μ.real A = ∫ _ in A, E_bud ∂μ := by
        rw [setIntegral_const, smul_eq_mul, mul_comm]
      rw [hc]
      refine setIntegral_mono_on
        (integrable_finsetSum (Finset.Ico k₀ N) fun k hk =>
          herr_int k (Finset.mem_Ico.mp hk).2).integrableOn
        (integrableOn_const (measure_ne_top μ A)) hA_meas fun ω _ => ?_
      have hsub : Finset.Ico k₀ N ⊆ Finset.range N := fun k hk =>
        Finset.mem_range.mpr (Finset.mem_Ico.mp hk).2
      exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun k hk _ =>
        herr_nn k (Finset.mem_range.mp hk) ω).trans (herr_sum ω)
    rw [htele_int, hI_sum_eq, herr_sum_eq] at hsum_steps
    have hmul : ℓ ^ 2 * ∫ ω in A, (∑ k ∈ Finset.Ico k₀ N, I_prim k ω) ∂μ ≤
        (10 * ℓ * r_star + E_bud) * μ.real A := by linarith
    have hℓ2_pos : 0 < ℓ ^ 2 := sq_pos_of_pos hℓ
    have hrw : (10 * r_star / ℓ + E_bud / ℓ ^ 2) * μ.real A =
        ((10 * ℓ * r_star + E_bud) * μ.real A) / ℓ ^ 2 := by
      have h1 : 10 * r_star / ℓ = 10 * ℓ * r_star / ℓ ^ 2 := by
        rw [sq, show 10 * ℓ * r_star = ℓ * (10 * r_star) by ring, mul_div_mul_left _ _ hℓ.ne']
      rw [h1, ← add_div, div_mul_eq_mul_div]
    rw [hrw, le_div_iff₀ hℓ2_pos, mul_comm]
    exact hmul
  -- Induction on `m` using the stopping time `σ_m` of starting primary `(m * L_blk)`
  let E : ℕ → Set Ω := fun m => {ω | ((m * L_blk : ℕ) : ℝ) ≤ S N ω}
  have hE_meas : ∀ m, MeasurableSet (E m) := fun m =>
    measurableSet_le measurable_const ((hS_meas_Fk N le_rfl).mono (hℱ_le N le_rfl)).measurable
  have hreal_bound : ∀ m : ℕ, μ.real (E m) ≤ (1 / 2 : ℝ) ^ m := by
    intro m
    induction m with
    | zero =>
      simp only [pow_zero]
      exact (measureReal_mono (Set.subset_univ _)).trans (by simp [Measure.real, measure_univ])
    | succ m ih =>
      classical
      let P_m : ℕ → Ω → Prop := fun k ω => S k ω = ((m * L_blk : ℕ) : ℝ) ∧ I_prim k ω = 1
      let A : ℕ → Set Ω := fun k => {ω | P_m k ω ∧ ∀ j < k, ¬ P_m j ω}
      have hA_Fk : ∀ k < N, MeasurableSet[ℱ k] (A k) := by
        intro k hk
        have hP_meas : ∀ j ≤ k, MeasurableSet[ℱ k] {ω | P_m j ω} := fun j hjk => by
          have hjN : j < N := lt_of_le_of_lt hjk hk
          have hS_j : Measurable[ℱ k] (S j) :=
            ((hS_meas_Fk j hjN.le).mono (hℱ_mono hjk)).measurable
          have hI_j : Measurable[ℱ k] (I_prim j) :=
            ((hI_meas j hjN).mono (hℱ_mono hjk)).measurable
          exact (measurableSet_eq_fun hS_j measurable_const).inter
            (measurableSet_eq_fun hI_j measurable_const)
        have heq : A k = {ω | P_m k ω} ∩ ⋂ j ∈ Finset.range k, ({ω | P_m j ω}ᶜ) := by
          ext ω; simp [A, Finset.mem_range]
        rw [heq]
        exact (hP_meas k le_rfl).inter (Finset.measurableSet_biInter _ fun j hj =>
          (hP_meas j (Finset.mem_range.mp hj).le).compl)
      have hA_meas : ∀ k < N, MeasurableSet (A k) := fun k hk => hℱ_le k hk.le _ (hA_Fk k hk)
      have hA_disj : Set.PairwiseDisjoint (Finset.range N : Set ℕ) A := by
        intro k₁ _ k₂ _ hne
        rw [Function.onFun, Set.disjoint_left]
        intro ω h1 h2
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact h2.2 k₁ hlt h1.1
        · exact h1.2 k₂ hgt h2.1
      have hA_sub_Em : ∀ k < N, A k ⊆ E m := by
        intro k hk ω hω
        have hSk : S k ω = ((m * L_blk : ℕ) : ℝ) := hω.1.1
        have hmono : S k ω ≤ S N ω :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hk.le)
            fun j hj _ => hI_nn j (Finset.mem_range.mp hj) ω
        show ((m * L_blk : ℕ) : ℝ) ≤ S N ω
        linarith
      have hEm1_cover : E (m + 1) ⊆ ⋃ k ∈ Finset.range N, A k := by
        intro ω hω
        have hSN : (((m + 1) * L_blk : ℕ) : ℝ) ≤ S N ω := hω
        have hgt : ((m * L_blk : ℕ) : ℝ) < S N ω := by
          have h1 : m * L_blk < (m + 1) * L_blk := by nlinarith
          have h2 : ((m * L_blk : ℕ) : ℝ) < (((m + 1) * L_blk : ℕ) : ℝ) := by exact_mod_cast h1
          linarith
        have hex : ∃ j, ((m * L_blk : ℕ) : ℝ) < S j ω := ⟨N, hgt⟩
        let j₀ := Nat.find hex
        have hj₀_gt : ((m * L_blk : ℕ) : ℝ) < S j₀ ω := Nat.find_spec hex
        have hj₀_le : j₀ ≤ N := Nat.find_min' hex hgt
        have hj₀_pos : 0 < j₀ := by
          by_contra h0
          have hj0 : j₀ = 0 := by omega
          rw [hj0] at hj₀_gt; simp [S] at hj₀_gt
          have : (0 : ℝ) ≤ (m : ℝ) * (L_blk : ℝ) := by positivity
          linarith
        let k := j₀ - 1
        have hkN : k < N := by omega
        have hk1 : k + 1 = j₀ := by omega
        have hSk_le : S k ω ≤ ((m * L_blk : ℕ) : ℝ) := by
          have hnot := Nat.find_min hex (show k < j₀ by omega)
          push Not at hnot; exact hnot
        have hSk1_eq : S (k + 1) ω = S k ω + I_prim k ω := by simp [S, Finset.sum_range_succ]
        have hIk1 : I_prim k ω = 1 := by
          rcases hI_01 k hkN ω with h0 | h1
          · rw [← hk1, hSk1_eq, h0, add_zero] at hj₀_gt; linarith
          · exact h1
        obtain ⟨c, hc⟩ := sum_zero_one_eq_natCast (fun j => I_prim j ω)
          (fun j hj => hI_01 j (lt_trans hj hkN) ω)
        have hSk_eq : S k ω = ((m * L_blk : ℕ) : ℝ) := by
          change S k ω = (c : ℝ) at hc
          rw [← hk1, hSk1_eq, hIk1, hc] at hj₀_gt
          rw [hc] at hSk_le ⊢
          have hc1 : c ≤ m * L_blk := by exact_mod_cast hSk_le
          have hc2 : m * L_blk < c + 1 := by
            exact_mod_cast (show ((m * L_blk : ℕ) : ℝ) < ((c + 1 : ℕ) : ℝ) by
              rw [Nat.cast_add, Nat.cast_one]; linarith)
          have hceq : c = m * L_blk := by omega
          rw [hceq]
        have hexP : ∃ r, P_m r ω := ⟨k, hSk_eq, hIk1⟩
        let r₀ := Nat.find hexP
        have hr₀_P : P_m r₀ ω := Nat.find_spec hexP
        have hr₀_le : r₀ ≤ k := Nat.find_min' hexP ⟨hSk_eq, hIk1⟩
        refine Set.mem_iUnion₂.mpr ⟨r₀, Finset.mem_range.mpr (lt_of_le_of_lt hr₀_le hkN), hr₀_P, ?_⟩
        intro j hj; exact Nat.find_min hexP hj
      have hpiece : ∀ k ∈ Finset.range N, μ.real (E (m + 1) ∩ A k) ≤ (1 / 2 : ℝ) * μ.real (A k) := by
        intro k hk
        have hkN : k < N := Finset.mem_range.mp hk
        have hmarkov : (L_blk : ℝ) * μ.real (E (m + 1) ∩ A k) ≤
            ∫ ω in A k, (∑ j ∈ Finset.Ico k N, I_prim j ω) ∂μ := by
          have hc : (L_blk : ℝ) * μ.real (E (m + 1) ∩ A k) =
              ∫ _ in (E (m + 1) ∩ A k), (L_blk : ℝ) ∂μ := by
            rw [setIntegral_const, smul_eq_mul, mul_comm]
          rw [hc]
          have hsum_int : Integrable (fun ω => ∑ j ∈ Finset.Ico k N, I_prim j ω) μ :=
            integrable_finsetSum (Finset.Ico k N) fun j hj => hI_int j (Finset.mem_Ico.mp hj).2
          calc ∫ _ in (E (m + 1) ∩ A k), (L_blk : ℝ) ∂μ
              ≤ ∫ ω in (E (m + 1) ∩ A k), (∑ j ∈ Finset.Ico k N, I_prim j ω) ∂μ := by
                refine setIntegral_mono_on (integrableOn_const (measure_ne_top μ _))
                  hsum_int.integrableOn ((hE_meas (m + 1)).inter (hA_meas k hkN)) fun ω hω => ?_
                have hsplit : ∑ j ∈ Finset.Ico k N, I_prim j ω = S N ω - S k ω := by
                  have h1 : S k ω + ∑ j ∈ Finset.Ico k N, I_prim j ω = S N ω := by
                    dsimp only [S]
                    rw [← Nat.Ico_zero_eq_range, ← Nat.Ico_zero_eq_range]
                    exact Finset.sum_Ico_consecutive _ (Nat.zero_le k) hkN.le
                  linarith
                rw [hsplit, hω.2.1.1]
                have hSN : (((m + 1) * L_blk : ℕ) : ℝ) ≤ S N ω := hω.1
                have hdiff : (((m + 1) * L_blk : ℕ) : ℝ) - ((m * L_blk : ℕ) : ℝ) = (L_blk : ℝ) := by
                  push_cast; ring
                linarith
            _ ≤ ∫ ω in A k, (∑ j ∈ Finset.Ico k N, I_prim j ω) ∂μ :=
                setIntegral_mono_set hsum_int.integrableOn
                  (Eventually.of_forall fun ω => Finset.sum_nonneg fun j hj =>
                    hI_nn j (Finset.mem_Ico.mp hj).2 ω)
                  (Eventually.of_forall fun _ hω => hω.2)
        have hrem := hrem_bound k hkN (A k) (hA_Fk k hkN) fun ω hω =>
          hΦ_nonpos_active k hkN ω hω.1.2
        have hLposR : (0 : ℝ) < (L_blk : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hL_pos)
        nlinarith [measureReal_nonneg (μ := μ) (s := A k)]
      have hdisj_inter : Set.PairwiseDisjoint (Finset.range N : Set ℕ) (fun k => E (m + 1) ∩ A k) :=
        fun k₁ h1 k₂ h2 hne =>
          (hA_disj h1 h2 hne).mono Set.inter_subset_right Set.inter_subset_right
      have hunion_eq : E (m + 1) = ⋃ k ∈ Finset.range N, (E (m + 1) ∩ A k) := by
        ext ω
        constructor
        · intro h
          obtain ⟨k, hk, hAk⟩ := Set.mem_iUnion₂.mp (hEm1_cover h)
          exact Set.mem_iUnion₂.mpr ⟨k, hk, h, hAk⟩
        · intro h
          obtain ⟨_, _, hE, _⟩ := Set.mem_iUnion₂.mp h
          exact hE
      have hEm1_sum : μ.real (E (m + 1)) = ∑ k ∈ Finset.range N, μ.real (E (m + 1) ∩ A k) := by
        calc μ.real (E (m + 1))
            = (μ (⋃ k ∈ Finset.range N, (E (m + 1) ∩ A k))).toReal :=
              congrArg ENNReal.toReal (congrArg μ hunion_eq)
          _ = (∑ k ∈ Finset.range N, μ (E (m + 1) ∩ A k)).toReal := by
              rw [measure_biUnion_finset hdisj_inter
                (fun k hk => (hE_meas (m + 1)).inter (hA_meas k (Finset.mem_range.mp hk)))]
          _ = ∑ k ∈ Finset.range N, μ.real (E (m + 1) ∩ A k) :=
              ENNReal.toReal_sum fun k _ => measure_ne_top μ _
      have hA_sum : ∑ k ∈ Finset.range N, μ.real (A k) = μ.real (⋃ k ∈ Finset.range N, A k) := by
        rw [Measure.real,
          measure_biUnion_finset hA_disj (fun k hk => hA_meas k (Finset.mem_range.mp hk)),
          ENNReal.toReal_sum (fun k _ => measure_ne_top μ _)]
        rfl
      calc μ.real (E (m + 1))
          = ∑ k ∈ Finset.range N, μ.real (E (m + 1) ∩ A k) := hEm1_sum
        _ ≤ ∑ k ∈ Finset.range N, (1 / 2 : ℝ) * μ.real (A k) := Finset.sum_le_sum hpiece
        _ = (1 / 2 : ℝ) * μ.real (⋃ k ∈ Finset.range N, A k) := by rw [← Finset.mul_sum, hA_sum]
        _ ≤ (1 / 2 : ℝ) * μ.real (E m) := by
            refine mul_le_mul_of_nonneg_left (measureReal_mono ?_) (by norm_num)
            exact Set.iUnion₂_subset fun k hk => hA_sub_Em k (Finset.mem_range.mp hk)
        _ ≤ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ m := mul_le_mul_of_nonneg_left ih (by norm_num)
        _ = (1 / 2 : ℝ) ^ (m + 1) := by rw [pow_succ']
  intro m
  rw [← ENNReal.ofReal_toReal (measure_ne_top μ (E m))]
  exact ENNReal.ofReal_le_ofReal (hreal_bound m)

/-- Exponential form of the Lyapunov duration bound: `(1 / 2)^m = exp(-log 2 · m)`. -/
theorem half_pow_eq_exp_neg_log_two (m : ℕ) :
    (1 / 2 : ℝ) ^ m = Real.exp (-(Real.log 2) * (m : ℝ)) := by
  have h2 : (1 / 2 : ℝ) = Real.exp (-(Real.log 2)) := by
    rw [Real.exp_neg, Real.exp_log two_pos, one_div]
  rw [h2, ← Real.exp_nat_mul]; congr 1; ring

end LyapunovDuration

/-!
================================================================================
## Section 4: Exponent Ledger & Heat-Clearing Failure Bound
`≤ exp(-c t^{-10^{-12}})`
================================================================================
-/

section HeatClearingFailureBound

/-- Canonical heat-clearing stretched-exponential failure exponent `c₁ = 10⁻¹²`. -/
def heatFailExp : ℝ := 1 / (10 : ℝ) ^ 12

/-- Single-execution failure exponent `10⁻¹¹`. -/
def heatSingleExecExp : ℝ := 1 / (10 : ℝ) ^ 11

/-- Pinelis row/pair union exponent `10⁻¹⁰`. -/
def heatPinelisUnionExp : ℝ := 1 / (10 : ℝ) ^ 10

lemma heatFailExp_pos : 0 < heatFailExp := by unfold heatFailExp; norm_num
lemma heatSingleExecExp_pos : 0 < heatSingleExecExp := by unfold heatSingleExecExp; norm_num
lemma heatPinelisUnionExp_pos : 0 < heatPinelisUnionExp := by unfold heatPinelisUnionExp; norm_num

/-- **Complete Exponent Margin Certificate:**
Verifies every strict exponent inequality of the heat dynamics and of the duration analysis
using the constants from `AndersonTools.Freedman`. -/
theorem heat_physical_exponent_ledger :
    -- Reversal counts & extra slots
    ehPar + 2 * aPar < (4 / 1000 : ℝ) ∧
    (4 / 1000 : ℝ) + 3 * uPar < (5 / 1000 : ℝ) ∧
    (0 : ℝ) < 1 - 2 * aPar - (5 / 1000 : ℝ) ∧
    -- Column sum
    (deltaPar - ehPar) / 2 = (32 / 100 : ℝ) * deltaPar ∧
    -- Joint diagonal `ℓ²` jump/variance margins & squared defect budget
    (-1 + deltaPar) / 2 - (-1 + (58 / 100 : ℝ) * deltaPar) / 2 = (21 / 10000 : ℝ) ∧
    (-1 + deltaPar - ehPar) - (-1 + (58 / 100 : ℝ) * deltaPar) = (6 / 10000 : ℝ) ∧
    (31 / 100 : ℝ) * deltaPar < (32 / 100 : ℝ) * deltaPar ∧
    -1 + (26 / 100 : ℝ) * deltaPar < -1 + (58 / 100 : ℝ) * deltaPar ∧
    -1 + (26 / 100 : ℝ) * deltaPar < -1 - ehPar + (64 / 100 : ℝ) * deltaPar ∧
    -- Passive row, weighted pair, retained/surviving reversal jump margins
    ((26 / 100 : ℝ) * deltaPar + (32 / 100 : ℝ) * deltaPar) / 2 = (29 / 100 : ℝ) * deltaPar ∧
    sPar < deltaPar - 20 * betaPar ∧
    sPar / 2 < (32 / 100 : ℝ) * deltaPar - 10 * betaPar ∧
    heatPinelisUnionExp < chiPar * betaPar - sPar / 2 ∧
    sPar / 2 < betaPar * uPar ∧
    -- Full matrix HS jump/variance/mean margins
    (-1 / 2 : ℝ) - (-1 - (5 / 10 : ℝ) * deltaPar) / 2 = (25 / 10000 : ℝ) ∧
    (-1 - ehPar) - (-1 - (5 / 10 : ℝ) * deltaPar) = (14 / 10000 : ℝ) ∧
    (-1 - (5 / 10 : ℝ) * deltaPar) / 2 < (-1 - ehPar + (26 / 100 : ℝ) * deltaPar) / 2 ∧
    -- Duration decay & stretched-exponential hierarchy
    heatFailExp < heatSingleExecExp ∧
    heatSingleExecExp < heatPinelisUnionExp ∧
    heatPinelisUnionExp < ehPar - ePar - nuPar ∧
    -(14 / 1000 : ℝ) * deltaPar < (deltaPar - 3 * ePar - nuPar) / 4 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    heat_duration_potential_margin⟩ <;>
    (simp only [deltaPar, ePar, ehPar, betaPar, nuPar, uPar, sPar, aPar, chiPar,
      heatFailExp, heatSingleExecExp, heatPinelisUnionExp]; norm_num)

/-- Stretched-exponential comparison: larger exponent `γ₂ ≥ γ₁ > 0` gives strictly smaller
tail `exp(-c t^{-γ₂}) ≤ exp(-c t^{-γ₁})` on `(0, 1]`. -/
theorem stretched_exp_mono_exponent {t c γ₁ γ₂ : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1)
    (hc : 0 ≤ c) (hγ : γ₁ ≤ γ₂) :
    Real.exp (-c * t ^ (-γ₂)) ≤ Real.exp (-c * t ^ (-γ₁)) := by
  refine Real.exp_le_exp.mpr ?_
  have hr : t ^ (-γ₁) ≤ t ^ (-γ₂) := Real.rpow_le_rpow_of_exponent_ge ht0 ht1 (by linarith)
  nlinarith

/-- Explicit threshold under which a stretched exponential `exp(-c t^{-γ_hi})` dominates
`K_pref * exp(-c' t^{-γ_lo})`. -/
theorem pref_mul_stretched_exp_le {K_pref c c' γ_lo γ_hi t : ℝ} (hK : 0 < K_pref)
    (ht_small : (Real.log K_pref + c' * t ^ (-γ_lo)) ≤ c * t ^ (-γ_hi)) :
    K_pref * Real.exp (-c * t ^ (-γ_hi)) ≤ Real.exp (-c' * t ^ (-γ_lo)) := by
  rw [← Real.exp_log hK, ← Real.exp_add]
  exact Real.exp_le_exp.mpr (by linarith)

/-- Existence of an explicit small-`t` threshold below which `C_poly · t^{-M} · exp(-c t^{-γ_hi}) ≤
exp(-c' t^{-γ_lo})` for any `0 < γ_lo < γ_hi`, `0 < c`, `0 ≤ c'`, `0 ≤ M`, `1 ≤ C_poly`. -/
theorem exists_threshold_poly_stretched_exp {C_poly M c c' γ_lo γ_hi : ℝ}
    (hC : 1 ≤ C_poly) (hM : 0 ≤ M) (hc : 0 < c) (hc' : 0 ≤ c')
    (hγ0 : 0 < γ_lo) (hγ : γ_lo < γ_hi) :
    ∃ t_star : ℝ, 0 < t_star ∧ t_star ≤ 1 ∧
      ∀ t : ℝ, 0 < t → t ≤ t_star →
        C_poly * t ^ (-M) * Real.exp (-c * t ^ (-γ_hi)) ≤ Real.exp (-c' * t ^ (-γ_lo)) := by
  let Δγ : ℝ := γ_hi - γ_lo
  have hΔγ : 0 < Δγ := sub_pos.mpr hγ
  let A : ℝ := max (Real.log C_poly) M
  have hA_nn : 0 ≤ A := le_trans hM (le_max_right _ _)
  let t₁ : ℝ := Real.exp (-(A / ((c / 2) * (min 1 (γ_hi / 4)) ^ 4)))
  let t₂ : ℝ := (min 1 (c / (2 * (c' + 1)))) ^ (1 / Δγ)
  have ht1_pos : 0 < t₁ := Real.exp_pos _
  have ht2_pos : 0 < t₂ := Real.rpow_pos_of_pos (lt_min zero_lt_one (by positivity)) _
  let t_star : ℝ := min 1 (min t₁ t₂)
  refine ⟨t_star, lt_min zero_lt_one (lt_min ht1_pos ht2_pos), min_le_left _ _, fun t ht0 ht_le => ?_⟩
  have ht1 : t ≤ 1 := ht_le.trans (min_le_left _ _)
  have ht_t1 : t ≤ t₁ := ht_le.trans ((min_le_right _ _).trans (min_le_left _ _))
  have ht_t2 : t ≤ t₂ := ht_le.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hγhi_pos : 0 < γ_hi := hγ0.trans hγ
  have hlog_nn : 0 ≤ logClock t := Real.log_nonneg ((one_le_div ht0).mpr ht1)
  have h1z_ge1 : 1 ≤ 1 + logClock t := by linarith
  have hcubic := cubic_log_le_stretched_margin (C_w := A) (c := c / 2) (c' := 0)
    (γ := γ_hi) hA_nn (by positivity) hγhi_pos ht0 (by simpa [t₁] using ht_t1)
  have hpoly_log : Real.log (C_poly * t ^ (-M)) ≤ (c / 2) * t ^ (-γ_hi) := by
    have hlog_eq : Real.log (C_poly * t ^ (-M)) = Real.log C_poly + M * logClock t := by
      rw [Real.log_mul (by linarith) (Real.rpow_pos_of_pos ht0 _).ne',
        Real.log_rpow ht0, logClock, Real.log_div one_ne_zero ht0.ne', Real.log_one]
      ring
    rw [hlog_eq]
    have h1 : Real.log C_poly + M * logClock t ≤ A * (1 + logClock t) := by
      nlinarith [le_max_left (Real.log C_poly) M, le_max_right (Real.log C_poly) M]
    have hsq : 1 ≤ (1 + logClock t) ^ 2 := by nlinarith
    have h2 : 1 + logClock t ≤ (1 + logClock t) ^ 3 := by nlinarith
    have h3 : A * (1 + logClock t) ≤ A * (1 + logClock t) ^ 3 := mul_le_mul_of_nonneg_left h2 hA_nn
    linarith
  have ht_Δγ : t ^ Δγ ≤ c / (2 * (c' + 1)) := by
    calc t ^ Δγ ≤ t₂ ^ Δγ := Real.rpow_le_rpow ht0.le ht_t2 hΔγ.le
      _ = min 1 (c / (2 * (c' + 1))) := by
          dsimp only [t₂]
          rw [← Real.rpow_mul (le_min zero_le_one (by positivity)),
            one_div_mul_cancel hΔγ.ne', Real.rpow_one]
      _ ≤ c / (2 * (c' + 1)) := min_le_right _ _
  have hdom : c' * t ^ (-γ_lo) ≤ (c / 2) * t ^ (-γ_hi) := by
    have h1 : c' * t ^ Δγ ≤ c / 2 :=
      (mul_le_mul (by linarith : c' ≤ c' + 1) ht_Δγ (Real.rpow_pos_of_pos ht0 _).le
        (by positivity)).trans_eq (by field_simp [show c' + 1 ≠ 0 by linarith])
    have hrel : t ^ (-γ_lo) = t ^ Δγ * t ^ (-γ_hi) := by
      rw [← Real.rpow_add ht0]; congr 1; dsimp only [Δγ]; ring
    rw [hrel, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg ht0.le _)
  exact pref_mul_stretched_exp_le (mul_pos (by linarith) (Real.rpow_pos_of_pos ht0 _)) (by linarith)

/-- **Output-Cell Union Absorption:**
For `≤ exp(C_cells (1 + log(1/t))²)` output cells / prescribed execution lists, each with
single-execution numerical failure probability `≤ exp(-c_exec t^{-10^{-11}})`, the total
simultaneous numerical failure probability is at most `exp(-t^{-10^{-12}})` for all `0 < t ≤ t_*`. -/
theorem heat_cell_union_failure_bound {C_cells c_exec : ℝ}
    (hC : 0 ≤ C_cells) (hc : 0 < c_exec) :
    ∃ t_star : ℝ, 0 < t_star ∧ t_star ≤ 1 ∧
      ∀ t : ℝ, 0 < t → t ≤ t_star →
        Real.exp (C_cells * (1 + logClock t) ^ 2) *
          Real.exp (-c_exec * t ^ (-heatSingleExecExp)) ≤
          Real.exp (-t ^ (-heatFailExp)) := by
  let t₁ : ℝ := Real.exp (-(C_cells / ((c_exec / 2) * (min 1 (heatSingleExecExp / 4)) ^ 4)))
  obtain ⟨t₂, ht2_pos, _, ht2_bd⟩ := exists_threshold_poly_stretched_exp
    (C_poly := 1) (M := 0) (c := c_exec / 2) (c' := 1)
    (γ_lo := heatFailExp) (γ_hi := heatSingleExecExp)
    le_rfl le_rfl (half_pos hc) zero_le_one heatFailExp_pos
    (by unfold heatFailExp heatSingleExecExp; norm_num)
  let t_star : ℝ := min 1 (min t₁ t₂)
  refine ⟨t_star, lt_min zero_lt_one (lt_min (Real.exp_pos _) ht2_pos), min_le_left _ _, fun t ht0 ht_le => ?_⟩
  have ht1 : t ≤ 1 := ht_le.trans (min_le_left _ _)
  have ht_t1 : t ≤ t₁ := ht_le.trans ((min_le_right _ _).trans (min_le_left _ _))
  have ht_t2 : t ≤ t₂ := ht_le.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hlog_nn : 0 ≤ logClock t := Real.log_nonneg ((one_le_div ht0).mpr ht1)
  have hsq_le_cube : (1 + logClock t) ^ 2 ≤ (1 + logClock t) ^ 3 := by nlinarith
  have habs := stretched_exp_absorption (C_w := C_cells) (c := c_exec) (c' := c_exec / 2)
    (γ := heatSingleExecExp) hC (by linarith) heatSingleExecExp_pos ht0
    (by simpa [t₁, show c_exec - c_exec / 2 = c_exec / 2 by ring] using ht_t1)
  calc Real.exp (C_cells * (1 + logClock t) ^ 2) * Real.exp (-c_exec * t ^ (-heatSingleExecExp))
      ≤ Real.exp (C_cells * (1 + logClock t) ^ 3) * Real.exp (-c_exec * t ^ (-heatSingleExecExp)) :=
        mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hsq_le_cube hC))
          (Real.exp_pos _).le
    _ ≤ Real.exp (-(c_exec / 2) * t ^ (-heatSingleExecExp)) := habs
    _ ≤ Real.exp (-t ^ (-heatFailExp)) := by
        simpa [one_mul, neg_zero, Real.rpow_zero] using ht2_bd t ht0 ht_t2

private lemma ofReal_sum7 (B : ℝ) (hB : 0 ≤ B) :
    ENNReal.ofReal B + ENNReal.ofReal B + ENNReal.ofReal B + ENNReal.ofReal B +
      ENNReal.ofReal B + ENNReal.ofReal B + ENNReal.ofReal B = ENNReal.ofReal (7 * B) := by
  have h2 : ENNReal.ofReal B + ENNReal.ofReal B = ENNReal.ofReal (2 * B) := by
    rw [← ENNReal.ofReal_add hB hB]; congr 1; ring
  have h4 : ENNReal.ofReal (2 * B) + ENNReal.ofReal (2 * B) = ENNReal.ofReal (4 * B) := by
    rw [← ENNReal.ofReal_add (by linarith) (by linarith)]; congr 1; ring
  have h6 : ENNReal.ofReal (4 * B) + ENNReal.ofReal (2 * B) = ENNReal.ofReal (6 * B) := by
    rw [← ENNReal.ofReal_add (by linarith) (by linarith)]; congr 1; ring
  calc ENNReal.ofReal B + ENNReal.ofReal B + ENNReal.ofReal B + ENNReal.ofReal B +
          ENNReal.ofReal B + ENNReal.ofReal B + ENNReal.ofReal B
      = (ENNReal.ofReal B + ENNReal.ofReal B) + (ENNReal.ofReal B + ENNReal.ofReal B) +
          (ENNReal.ofReal B + ENNReal.ofReal B) + ENNReal.ofReal B := by ac_rfl
    _ = ENNReal.ofReal (6 * B) + ENNReal.ofReal B := by rw [h2, h4, h6]
    _ = ENNReal.ofReal (7 * B) := by rw [← ENNReal.ofReal_add (by linarith) hB]; congr 1; ring

/-- **Master Heat-Clearing Simultaneous Failure Probability Theorem:**

Combines all seven numerical failure channels (total reversals, extra reversals, joint diagonal
`ℓ²` Pinelis tail, `n²` passive row `ℓ²`/`ℓ⁴` & weighted pair Pinelis tails, full submatrix HS
Pinelis tail, `n` score-cap tails, and Lyapunov duration decay) across at most
`K_cells ≤ exp(C_cells (1 + log(1/t))²)` prescribed execution lists on `(Ω, μ)`, proving
`μ TotalFail ≤ exp(-t^{-10^{-12}})` for all `0 < t ≤ t_*`. -/
theorem heat_clearing_failure_probability_bound
    {C_cells C_poly M_poly c_min : ℝ}
    (hC_cells : 0 ≤ C_cells) (hC_poly : 1 ≤ C_poly) (hM_poly : 0 ≤ M_poly) (hc_min : 0 < c_min) :
    ∃ t_star : ℝ, 0 < t_star ∧ t_star ≤ 1 ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
        {CellIdx : Type*} (Cells : Finset CellIdx)
        (FailRev FailExtRev FailDiag FailRowPair FailHS FailScore FailDur : CellIdx → Set Ω)
        (TotalFail : Set Ω) (t : ℝ),
        0 < t → t ≤ t_star →
        (Cells.card : ℝ) ≤ Real.exp (C_cells * (1 + logClock t) ^ 2) →
        TotalFail ⊆ ⋃ a ∈ Cells,
          (FailRev a ∪ FailExtRev a ∪ FailDiag a ∪ FailRowPair a ∪
            FailHS a ∪ FailScore a ∪ FailDur a) →
        (∀ a ∈ Cells,
          μ (FailRev a) ≤ ENNReal.ofReal (Real.exp (-c_min * t ^ (-(4 / 1000 : ℝ)))) ∧
          μ (FailExtRev a) ≤ ENNReal.ofReal (Real.exp (-c_min * t ^ (-(1 / (10 : ℝ) ^ 9)))) ∧
          μ (FailDiag a) ≤ ENNReal.ofReal (2 * Real.exp (-c_min * t ^ (-(6 / 10000 : ℝ)))) ∧
          μ (FailRowPair a) ≤ ENNReal.ofReal (C_poly * t ^ (-M_poly) *
            Real.exp (-c_min * t ^ (-heatPinelisUnionExp))) ∧
          μ (FailHS a) ≤ ENNReal.ofReal (2 * Real.exp (-c_min * t ^ (-(14 / 10000 : ℝ)))) ∧
          μ (FailScore a) ≤ ENNReal.ofReal (C_poly * t ^ (-M_poly) *
            Real.exp (-c_min * t ^ (-heatPinelisUnionExp))) ∧
          μ (FailDur a) ≤ ENNReal.ofReal (Real.exp (-c_min * t ^ (-(ehPar - ePar - nuPar))))) →
        μ TotalFail ≤ ENNReal.ofReal (Real.exp (-t ^ (-heatFailExp))) := by
  obtain ⟨t₁, ht1_pos, ht1_le1, ht1_bd⟩ := exists_threshold_poly_stretched_exp
    (C_poly := 7 * (C_poly + 2)) (M := M_poly) (c := c_min) (c' := 1)
    (γ_lo := heatSingleExecExp) (γ_hi := heatPinelisUnionExp)
    (by linarith) hM_poly hc_min zero_le_one heatSingleExecExp_pos
    (by unfold heatSingleExecExp heatPinelisUnionExp; norm_num)
  obtain ⟨t₂, ht2_pos, _, ht2_bd⟩ := heat_cell_union_failure_bound hC_cells zero_lt_one
  refine ⟨min t₁ t₂, lt_min ht1_pos ht2_pos, (min_le_left _ _).trans ht1_le1, ?_⟩
  intro Ω _ μ CellIdx Cells FailRev FailExtRev FailDiag FailRowPair FailHS FailScore FailDur
    TotalFail t ht0 ht_le hcells hcover hch
  have ht_t1 : t ≤ t₁ := ht_le.trans (min_le_left _ _)
  have ht_t2 : t ≤ t₂ := ht_le.trans (min_le_right _ _)
  have ht1 : t ≤ 1 := ht_t1.trans ht1_le1
  have h1_le_tM : 1 ≤ t ^ (-M_poly) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos ht0 ht1 (neg_nonpos.mpr hM_poly)
  let E₀ : ℝ := Real.exp (-c_min * t ^ (-heatPinelisUnionExp))
  let B : ℝ := (C_poly + 2) * t ^ (-M_poly) * E₀
  have hB_nn : 0 ≤ B := by positivity
  have hchan_c : ∀ {S : Set Ω} (K γ : ℝ), 0 ≤ K → K ≤ C_poly + 2 → heatPinelisUnionExp ≤ γ →
      μ S ≤ ENNReal.ofReal (K * Real.exp (-c_min * t ^ (-γ))) → μ S ≤ ENNReal.ofReal B := by
    intro S K γ _ hK_le hγ hμ
    refine hμ.trans (ENNReal.ofReal_le_ofReal ?_)
    have hKt : K ≤ (C_poly + 2) * t ^ (-M_poly) :=
      (show K ≤ (C_poly + 2) * 1 by linarith).trans (mul_le_mul_of_nonneg_left h1_le_tM (by linarith))
    exact mul_le_mul hKt (stretched_exp_mono_exponent ht0 ht1 hc_min.le hγ)
      (Real.exp_pos _).le (by positivity)
  have hchan_p : ∀ {S : Set Ω},
      μ S ≤ ENNReal.ofReal (C_poly * t ^ (-M_poly) * E₀) → μ S ≤ ENNReal.ofReal B := fun hμ =>
    hμ.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg ht0.le _)) (Real.exp_pos _).le))
  have hcell_bound : ∀ a ∈ Cells,
      μ (FailRev a ∪ FailExtRev a ∪ FailDiag a ∪ FailRowPair a ∪
          FailHS a ∪ FailScore a ∪ FailDur a) ≤
        ENNReal.ofReal (Real.exp (-t ^ (-heatSingleExecExp))) := by
    intro a ha
    rcases hch a ha with ⟨h1, h2, h3, h4, h5, h6, h7⟩
    have h1' : μ (FailRev a) ≤ ENNReal.ofReal B :=
      hchan_c 1 (4 / 1000) zero_le_one (by linarith) (by unfold heatPinelisUnionExp; norm_num) (by simpa using h1)
    have h2' : μ (FailExtRev a) ≤ ENNReal.ofReal B :=
      hchan_c 1 (1 / (10 : ℝ) ^ 9) zero_le_one (by linarith) (by unfold heatPinelisUnionExp; norm_num) (by simpa using h2)
    have h3' : μ (FailDiag a) ≤ ENNReal.ofReal B :=
      hchan_c 2 (6 / 10000) (by norm_num) (by linarith) (by unfold heatPinelisUnionExp; norm_num) h3
    have h4' : μ (FailRowPair a) ≤ ENNReal.ofReal B := hchan_p h4
    have h5' : μ (FailHS a) ≤ ENNReal.ofReal B :=
      hchan_c 2 (14 / 10000) (by norm_num) (by linarith) (by unfold heatPinelisUnionExp; norm_num) h5
    have h6' : μ (FailScore a) ≤ ENNReal.ofReal B := hchan_p h6
    have h7' : μ (FailDur a) ≤ ENNReal.ofReal B :=
      hchan_c 1 (ehPar - ePar - nuPar) zero_le_one (by linarith)
        (by unfold heatPinelisUnionExp ehPar ePar nuPar; norm_num) (by simpa using h7)
    have hunion7 : ∀ {S₁ S₂ : Set Ω} {x y : ENNReal}, μ S₁ ≤ x → μ S₂ ≤ y → μ (S₁ ∪ S₂) ≤ x + y :=
      fun hx hy => (measure_union_le _ _).trans (add_le_add hx hy)
    have h7B := hunion7 (hunion7 (hunion7 (hunion7 (hunion7 (hunion7 h1' h2') h3') h4') h5') h6') h7'
    rw [ofReal_sum7 B hB_nn] at h7B
    refine h7B.trans (ENNReal.ofReal_le_ofReal ?_)
    simpa [B, E₀, mul_assoc, one_mul] using ht1_bd t ht0 ht_t1
  calc μ TotalFail
      ≤ μ (⋃ a ∈ Cells, (FailRev a ∪ FailExtRev a ∪ FailDiag a ∪ FailRowPair a ∪
            FailHS a ∪ FailScore a ∪ FailDur a)) := measure_mono hcover
    _ ≤ ∑ a ∈ Cells, μ (FailRev a ∪ FailExtRev a ∪ FailDiag a ∪ FailRowPair a ∪
            FailHS a ∪ FailScore a ∪ FailDur a) := measure_biUnion_finset_le Cells _
    _ ≤ ∑ _a ∈ Cells, ENNReal.ofReal (Real.exp (-t ^ (-heatSingleExecExp))) :=
        Finset.sum_le_sum hcell_bound
    _ = (Cells.card : ENNReal) * ENNReal.ofReal (Real.exp (-t ^ (-heatSingleExecExp))) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ = ENNReal.ofReal ((Cells.card : ℝ) * Real.exp (-t ^ (-heatSingleExecExp))) := by
        rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
    _ ≤ ENNReal.ofReal (Real.exp (C_cells * (1 + logClock t) ^ 2) *
          Real.exp (-t ^ (-heatSingleExecExp))) :=
        ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hcells (Real.exp_pos _).le)
    _ ≤ ENNReal.ofReal (Real.exp (-t ^ (-heatFailExp))) :=
        ENNReal.ofReal_le_ofReal (by simpa [one_mul] using ht2_bd t ht0 ht_t2)

end HeatClearingFailureBound

end
end Anderson3D.HeatDynamics
