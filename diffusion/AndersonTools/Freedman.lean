import AndersonTools.Defs
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Decomposition.Lebesgue
import Mathlib.MeasureTheory.Measure.MutuallySingular
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Tactic

/-!
# Freedman Tail, Half-Annulus No-Jump, Spatial/Time Decay & Pure AC Assembly

This module formalizes the core analytic, probabilistic, spectral, and measure-theoretic engines of
the proof of 3D Anderson–Bernoulli purely absolutely continuous spectrum and continuous sample Green
functions. Section 5 also treats the density and continuity statements for sample Green functions,
under explicit hypotheses:

* **Section 1**: Complete exponent certificate, strict hierarchy and
  all margin inequalities, geometric clock sums, port-duality slack, and binary flip rates.
* **Section 2**: Exact scalar exponential Taylor bounds via calculus,
  optional stopping for discrete nonnegative supermartingales, Freedman tail optimization,
  Hermitian dilation, Golden–Thompson trace inequality (proved unconditionally in the diagonal and
  commuting cases; cleanly parameterized as `GoldenThompsonHyp` in general), Matrix Freedman tail
  bound, and van der Corput 1st/2nd/3rd-derivative oscillatory-integral scale algebra.
* **Section 3**: Cayley transform and inverse Cayley separation bounds,
  regulated functions admitting one-sided limits, the unconditional Half-Annulus No-Jump Theorem,
  Regulated + No-Jump ⇒ `ContinuousOn`, and complex-symmetric / general polarization.
* **Section 4**: Conditional-probability spatial-decay
  boost, deterministic long/short-range pair coupling, stretched-exponential log-tail of `C_x`,
  and exact sub-exponential time decay optimization (`exp(-c (log(2 + |u|))^{1/3})`).
* **Section 5**: Purely absolutely continuous spectrum
  `IsPurelyACOn μ I ↔ μ.singularPart volume I = 0`, Orlicz uniform integrability with stretched-exp
  logarithmic growth `exp(c (log(2 + y))^ζ)`, vague liminf domination ⇒ pure AC spectrum,
  continuous positive density ⇒ pure AC + full support, and the Master 3D Anderson–Bernoulli
  Pure AC & Continuous Sample Green Functions Theorem.
-/

namespace AndersonTools.Freedman

noncomputable section

open scoped BigOperators ENNReal NNReal Matrix
open Filter MeasureTheory Set Topology

/-!
## Section 1: Complete Exponent Certificate
-/

/-- Main fourth-sum exponent `δ = 0.01`. -/
def deltaPar : ℝ := 1 / 100

/-- Weighted defect buffer exponent `η = 10⁻⁷`. -/
def etaPar : ℝ := 1 / (10 : ℝ) ^ 7

/-- Spatial decay exponent `β = 10⁻⁵`. -/
def betaPar : ℝ := 1 / (10 : ℝ) ^ 5

/-- Late-stage threshold exponent `a = 10⁻⁴`. -/
def aPar : ℝ := 1 / (10 : ℝ) ^ 4

/-- Spatial alarm ball exponent `χ = 10⁻³`. -/
def chiPar : ℝ := 1 / (10 : ℝ) ^ 3

/-- Clearing core cardinality exponent `ν = 10⁻¹⁶`. -/
def nuPar : ℝ := 1 / (10 : ℝ) ^ 16

/-- Late reversal exploration radius exponent `u = 10⁻²⁰`. -/
def uPar : ℝ := 1 / (10 : ℝ) ^ 20

/-- Heat threshold exponent `e = 0.0035`. -/
def ePar : ℝ := 35 / 10000

/-- Heat query cap exponent `e_h = 0.0036`. -/
def ehPar : ℝ := 36 / 10000

/-- Net lag and off-diagonal allowance exponent `s = 10⁻²⁸`. -/
def sPar : ℝ := 1 / (10 : ℝ) ^ 28

/-- Survivor record norm exponent `a_* = s / 100 = 10⁻³⁰`. -/
def aStarPar : ℝ := sPar / 100

/-- Sharp diagonal energy allowance exponent `k = a_* / 1000 = 10⁻³³`. -/
def kPar : ℝ := aStarPar / 1000

/-- Support radius growth constant `K_0 = 12`. -/
def K0Par : ℝ := 12

/-- Ancestry decay parameter `α = ν / (30 K_0)`. -/
def alphaPar : ℝ := nuPar / (30 * K0Par)

/-- Pending-site tail exponent `A_tail = 101 K_0 / α > 100 K_0 / α`. -/
def AtailPar : ℝ := 101 * K0Par / alphaPar

/-- Reversal witness exponent threshold `P = (4 A_tail + 11 K_0) / α > (4 A_tail + 10 K_0) / α`. -/
def PPar : ℝ := (4 * AtailPar + 11 * K0Par) / alphaPar

/-- Explicit finite reversal cap `B = 10^42 ≥ 100` satisfying `(1 - 2a - 3χ)(B + 1) > P + 1`. -/
def BPar : ℕ := 10 ^ 42

lemma deltaPar_pos : 0 < deltaPar := by unfold deltaPar; norm_num
lemma etaPar_pos : 0 < etaPar := by unfold etaPar; norm_num
lemma betaPar_pos : 0 < betaPar := by unfold betaPar; norm_num
lemma aPar_pos : 0 < aPar := by unfold aPar; norm_num
lemma chiPar_pos : 0 < chiPar := by unfold chiPar; norm_num
lemma nuPar_pos : 0 < nuPar := by unfold nuPar; norm_num
lemma uPar_pos : 0 < uPar := by unfold uPar; norm_num
lemma ePar_pos : 0 < ePar := by unfold ePar; norm_num
lemma ehPar_pos : 0 < ehPar := by unfold ehPar; norm_num
lemma sPar_pos : 0 < sPar := by unfold sPar; norm_num
lemma aStarPar_pos : 0 < aStarPar := by unfold aStarPar sPar; norm_num
lemma kPar_pos : 0 < kPar := by unfold kPar aStarPar sPar; norm_num
lemma K0Par_pos : 0 < K0Par := by unfold K0Par; norm_num
lemma alphaPar_pos : 0 < alphaPar := by unfold alphaPar nuPar K0Par; norm_num
lemma AtailPar_pos : 0 < AtailPar := by unfold AtailPar alphaPar nuPar K0Par; norm_num
lemma PPar_pos : 0 < PPar := by unfold PPar AtailPar alphaPar nuPar K0Par; norm_num
lemma BPar_ge_100 : 100 ≤ BPar := by unfold BPar; norm_num

/-- Strict ordering of the 12 primary exponents. -/
theorem exponent_hierarchy :
    0 < kPar ∧ kPar < aStarPar ∧ aStarPar < sPar ∧ sPar < uPar ∧ uPar < nuPar ∧
    nuPar < etaPar ∧ etaPar < betaPar ∧ betaPar < aPar ∧ aPar < chiPar ∧
    chiPar < ePar ∧ ePar < ehPar ∧ ehPar < deltaPar ∧ deltaPar < 1 := by
  unfold kPar aStarPar sPar uPar nuPar etaPar betaPar aPar chiPar ePar ehPar deltaPar
  norm_num

/-- Completion fourth-sum margin `3 e > δ`. -/
theorem three_e_gt_delta : deltaPar < 3 * ePar := by
  unfold deltaPar ePar; norm_num

/-- Heat query budget strictly dominates heat threshold (`e_h > e`). -/
theorem eh_gt_e : ePar < ehPar := by
  unfold ePar ehPar; norm_num

/-- Sharp diagonal energy slack beats survivor record perturbation (`a_*/2 > k`). -/
theorem half_aStar_gt_k : kPar < aStarPar / 2 := by
  unfold kPar aStarPar sPar; norm_num

/-- Preliminary reset weighted defect exponent strictly exceeds `δ/4`. -/
theorem prelim_reset_gamma_gt_quarter_delta :
    deltaPar / 4 < deltaPar / 4 + etaPar / 16 := by
  unfold deltaPar etaPar; norm_num

/-- Second reset weighted defect exponent `0.30 δ` strictly exceeds `δ/4`. -/
theorem second_reset_gamma_gt_quarter_delta :
    deltaPar / 4 < (3 / 10 : ℝ) * deltaPar := by
  unfold deltaPar; norm_num

/-- Heat duration potential drift margin `(δ - 3e - ν)/4 > -0.014 δ`. -/
theorem heat_duration_potential_margin :
    -(14 / 1000 : ℝ) * deltaPar < (deltaPar - 3 * ePar - nuPar) / 4 := by
  unfold deltaPar ePar nuPar; norm_num

/-- Spatial alarm radius strictly dominates reversal cascade radius (`χ - 3u > 0`). -/
theorem chi_sub_three_u_pos : 0 < chiPar - 3 * uPar := by
  unfold chiPar uPar; norm_num

/-- Reversal count-alarm per-center exponent `1 - 2a - 3χ > 0`. -/
theorem flip_ball_exponent_pos : 0 < 1 - 2 * aPar - 3 * chiPar := by
  unfold aPar chiPar; norm_num

/-- Cascade exploration per-center exponent `1 - 2a - 3u > 0`. -/
theorem late_cascade_exponent_pos : 0 < 1 - 2 * aPar - 3 * uPar := by
  unfold aPar uPar; norm_num

/-- Clearing separation `t^{-8}` strictly exceeds heat budget `t^{-1-e_h}` (`8 - 1 - e_h > 0`). -/
theorem clearing_separation_margin : 0 < (8 : ℝ) - 1 - ehPar := by
  unfold ehPar; norm_num

/-- Cut volume / cube scale margin `24 - 1 - e_h > 0`. -/
theorem cut_volume_margin : 0 < (24 : ℝ) - 1 - ehPar := by
  unfold ehPar; norm_num

/-- Compressed-resolvent covariance exponent `1 - 3/10 - 1/4 > 0`. -/
theorem traces_covariance_exponent_pos : (0 : ℝ) < 1 - 3 / 10 - 1 / 4 := by
  norm_num

/-- `A_tail` strictly exceeds `100 K_0 / α`. -/
theorem Atail_gt_threshold : 100 * K0Par / alphaPar < AtailPar := by
  unfold AtailPar alphaPar nuPar K0Par; norm_num

/-- `P` strictly exceeds `(4 A_tail + 10 K_0) / α`. -/
theorem P_gt_threshold : (4 * AtailPar + 10 * K0Par) / alphaPar < PPar := by
  unfold PPar AtailPar alphaPar nuPar K0Par; norm_num

/-- Simultaneous discard exponent `A_tail / 2 - 61 > 0`. -/
theorem discard_exponent_pos : 0 < AtailPar / 2 - 61 := by
  unfold AtailPar alphaPar nuPar K0Par; norm_num

/-- Explicit reversal cap `B = 10^42` satisfies `(1 - 2a - 3χ)(B + 1) > P + 1`. -/
theorem reversal_cap_beats_P :
    PPar + 1 < (1 - 2 * aPar - 3 * chiPar) * ((BPar : ℝ) + 1) := by
  unfold PPar AtailPar alphaPar nuPar K0Par aPar chiPar BPar
  norm_num

/-- Existence of a positive color-step buffer `d < min(10⁻²⁷, η/(100 N_c))` preserving
`δ/2 + η/4 - l·d > δ/2 + η/8` across all `N_c` tile colors. -/
theorem exists_color_buffer (Nc : ℕ) (hNc : 1 ≤ Nc) :
    ∃ d : ℝ, 0 < d ∧ d < min (1 / (10 : ℝ) ^ 27) (etaPar / (100 * (Nc : ℝ))) ∧
      ∀ l : ℕ, l ≤ Nc → deltaPar / 2 + etaPar / 8 < deltaPar / 2 + etaPar / 4 - (l : ℝ) * d := by
  have hNc_pos : (0 : ℝ) < (Nc : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hNc)
  let m : ℝ := min (1 / (10 : ℝ) ^ 27) (etaPar / (100 * (Nc : ℝ)))
  have hm_pos : 0 < m := by
    refine lt_min (by norm_num) ?_
    exact div_pos etaPar_pos (by positivity)
  refine ⟨m / 2, by linarith, by change m / 2 < m; linarith, ?_⟩
  intro l hl
  have hl_le : (l : ℝ) ≤ (Nc : ℝ) := by exact_mod_cast hl
  have hd_le : m / 2 ≤ etaPar / (200 * (Nc : ℝ)) := by
    have h1 : m ≤ etaPar / (100 * (Nc : ℝ)) := min_le_right _ _
    have h2 : (etaPar / (100 * (Nc : ℝ))) / 2 = etaPar / (200 * (Nc : ℝ)) := by ring
    linarith
  have hld : (l : ℝ) * (m / 2) ≤ etaPar / 200 := by
    calc (l : ℝ) * (m / 2)
        ≤ (Nc : ℝ) * (etaPar / (200 * (Nc : ℝ))) := by
          gcongr
      _ = etaPar / 200 := by
          field_simp [hNc_pos.ne']
  have heta : 0 < etaPar := etaPar_pos
  linarith

/-- Sharp port-duality slack `(q^k - q) > 0` for `0 < q < 1` and `0 < k < 1`. -/
theorem port_duality_slack_pos {q k : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hk1 : k < 1) :
    0 < q ^ k - q := by
  have hlt : q ^ (1 : ℝ) < q ^ k := Real.rpow_lt_rpow_of_exponent_gt hq0 hq1 hk1
  simpa using sub_pos.mpr hlt

/-- Geometric clock tail bound `∑_{j < N} (t_0 q^j)^θ ≤ t_0^θ / (1 - q^θ)`. -/
theorem geometric_clock_sum_le {t0 q θ : ℝ} (ht0 : 0 < t0) (hq0 : 0 < q) (hq1 : q < 1)
    (hθ : 0 < θ) (N : ℕ) :
    ∑ j ∈ Finset.range N, (t0 * q ^ j) ^ θ ≤ t0 ^ θ / (1 - q ^ θ) := by
  have hqθ_lt : q ^ θ < 1 := Real.rpow_lt_one hq0.le hq1 hθ
  have hqθ_nonneg : 0 ≤ q ^ θ := Real.rpow_nonneg hq0.le θ
  have h1sub : 0 < 1 - q ^ θ := sub_pos.mpr hqθ_lt
  have hterm : ∀ j : ℕ, (t0 * q ^ j) ^ θ = t0 ^ θ * (q ^ θ) ^ j := by
    intro j
    rw [Real.mul_rpow ht0.le (pow_nonneg hq0.le j), ← Real.rpow_natCast q j,
      ← Real.rpow_mul hq0.le, mul_comm (j : ℝ) θ, Real.rpow_mul hq0.le, Real.rpow_natCast]
  simp_rw [hterm, ← Finset.mul_sum]
  rw [geom_sum_eq (ne_of_lt hqθ_lt)]
  have hquot : ((q ^ θ) ^ N - 1) / (q ^ θ - 1) = (1 - (q ^ θ) ^ N) / (1 - q ^ θ) := by
    field_simp [sub_ne_zero.mpr hqθ_lt.ne, sub_ne_zero.mpr hqθ_lt.ne']
    ring
  rw [hquot]
  have hpow_nonneg : 0 ≤ (q ^ θ) ^ N := pow_nonneg hqθ_nonneg N
  have ht0θ_nonneg : 0 ≤ t0 ^ θ := Real.rpow_nonneg ht0.le θ
  calc t0 ^ θ * ((1 - (q ^ θ) ^ N) / (1 - q ^ θ))
      ≤ t0 ^ θ * (1 / (1 - q ^ θ)) := by
        gcongr
        linarith
    _ = t0 ^ θ / (1 - q ^ θ) := by ring

/-- Binary flip probability `p_j = (1/2)(1 - √((1 - q^j)/(1 - q^{j+1})))`. -/
noncomputable def flipProb (q : ℝ) (j : ℕ) : ℝ :=
  (1 / 2 : ℝ) * (1 - Real.sqrt ((1 - q ^ j) / (1 - q ^ (j + 1))))

/-- Exact positivity, upper bound `< 1/2`, and geometric decay `p_j ≤ (1-q) q^j / (2(1-q^{j+1}))`
for the stage-to-stage binary flip probabilities. -/
theorem flipProb_bounds {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {j : ℕ} (hj : 1 ≤ j) :
    0 < flipProb q j ∧ flipProb q j < 1 / 2 ∧
      flipProb q j ≤ (1 - q) * q ^ j / (2 * (1 - q ^ (j + 1))) := by
  have hqj_pos : 0 < q ^ j := pow_pos hq0 j
  have hqj_lt1 : q ^ j < 1 := pow_lt_one₀ hq0.le hq1 (Nat.pos_of_ne_zero (by omega)).ne'
  have hqj1_lt_qj : q ^ (j + 1) < q ^ j := by
    rw [pow_succ]
    nlinarith
  have hnum_pos : 0 < 1 - q ^ j := sub_pos.mpr hqj_lt1
  have hden_pos : 0 < 1 - q ^ (j + 1) := by linarith
  have hrat_pos : 0 < (1 - q ^ j) / (1 - q ^ (j + 1)) := div_pos hnum_pos hden_pos
  have hrat_lt1 : (1 - q ^ j) / (1 - q ^ (j + 1)) < 1 := (div_lt_one hden_pos).mpr (by linarith)
  have hsqrt_pos : 0 < Real.sqrt ((1 - q ^ j) / (1 - q ^ (j + 1))) := Real.sqrt_pos.mpr hrat_pos
  have hsqrt_lt1 : Real.sqrt ((1 - q ^ j) / (1 - q ^ (j + 1))) < 1 := by
    rw [Real.sqrt_lt' zero_lt_one]; simpa using hrat_lt1
  have hrat_le_sqrt : (1 - q ^ j) / (1 - q ^ (j + 1)) ≤ Real.sqrt ((1 - q ^ j) / (1 - q ^ (j + 1))) := by
    have hsq : ((1 - q ^ j) / (1 - q ^ (j + 1))) ^ 2 ≤ (1 - q ^ j) / (1 - q ^ (j + 1)) := by
      nlinarith
    calc (1 - q ^ j) / (1 - q ^ (j + 1))
        = Real.sqrt (((1 - q ^ j) / (1 - q ^ (j + 1))) ^ 2) := (Real.sqrt_sq hrat_pos.le).symm
      _ ≤ Real.sqrt ((1 - q ^ j) / (1 - q ^ (j + 1))) := Real.sqrt_le_sqrt hsq
  have hdiff : 1 - (1 - q ^ j) / (1 - q ^ (j + 1)) = (1 - q) * q ^ j / (1 - q ^ (j + 1)) := by
    field_simp [hden_pos.ne']
    rw [pow_succ]
    ring
  refine ⟨?_, ?_, ?_⟩
  · unfold flipProb; linarith
  · unfold flipProb; linarith
  · unfold flipProb
    have hle : 1 - Real.sqrt ((1 - q ^ j) / (1 - q ^ (j + 1))) ≤
        1 - (1 - q ^ j) / (1 - q ^ (j + 1)) := by linarith
    calc (1 / 2 : ℝ) * (1 - Real.sqrt ((1 - q ^ j) / (1 - q ^ (j + 1))))
        ≤ (1 / 2 : ℝ) * ((1 - q) * q ^ j / (1 - q ^ (j + 1))) := by
          rw [← hdiff]; linarith
      _ = (1 - q) * q ^ j / (2 * (1 - q ^ (j + 1))) := by
          field_simp [hden_pos.ne']

/-- Master bundled exponent certificate collecting all strict inequalities. -/
theorem exponent_certificate_complete :
    deltaPar < 3 * ePar ∧
    ePar < ehPar ∧
    kPar < aStarPar / 2 ∧
    deltaPar / 4 < deltaPar / 4 + etaPar / 16 ∧
    deltaPar / 4 < (3 / 10 : ℝ) * deltaPar ∧
    -(14 / 1000 : ℝ) * deltaPar < (deltaPar - 3 * ePar - nuPar) / 4 ∧
    0 < chiPar - 3 * uPar ∧
    0 < 1 - 2 * aPar - 3 * chiPar ∧
    0 < 1 - 2 * aPar - 3 * uPar ∧
    0 < (8 : ℝ) - 1 - ehPar ∧
    0 < (24 : ℝ) - 1 - ehPar ∧
    (0 : ℝ) < 1 - 3 / 10 - 1 / 4 ∧
    100 * K0Par / alphaPar < AtailPar ∧
    (4 * AtailPar + 10 * K0Par) / alphaPar < PPar ∧
    0 < AtailPar / 2 - 61 ∧
    100 ≤ BPar ∧
    PPar + 1 < (1 - 2 * aPar - 3 * chiPar) * ((BPar : ℝ) + 1) :=
  ⟨three_e_gt_delta, eh_gt_e, half_aStar_gt_k, prelim_reset_gamma_gt_quarter_delta,
   second_reset_gamma_gt_quarter_delta, heat_duration_potential_margin, chi_sub_three_u_pos,
   flip_ball_exponent_pos, late_cascade_exponent_pos, clearing_separation_margin,
   cut_volume_margin, traces_covariance_exponent_pos, Atail_gt_threshold, P_gt_threshold,
   discard_exponent_pos, BPar_ge_100, reversal_cap_beats_P⟩

/-!
## Section 2: Matrix & Scalar Freedman Exponential Tail Algebra & van der Corput
-/

/-- Elementary unconditional bounds `9/4 ≤ exp 1 < 3` proved directly from `1 + x ≤ exp x`. -/
lemma exp_one_bounds : (9 / 4 : ℝ) ≤ Real.exp 1 ∧ Real.exp 1 < 3 := by
  constructor
  · have hhalf : (3 / 2 : ℝ) ≤ Real.exp (1 / 2) := by
      linarith [Real.add_one_le_exp (1 / 2 : ℝ)]
    have hsq : ((3 / 2 : ℝ)) ^ 2 ≤ (Real.exp (1 / 2)) ^ 2 :=
      pow_le_pow_left₀ (by norm_num) hhalf 2
    rw [← Real.exp_nat_mul] at hsq
    norm_num at hsq
    exact hsq
  · have hsixth : (5 / 6 : ℝ) ≤ Real.exp (-(1 / 6 : ℝ)) := by
      linarith [Real.add_one_le_exp (-(1 / 6 : ℝ))]
    have hpow : ((5 / 6 : ℝ)) ^ 6 ≤ (Real.exp (-(1 / 6 : ℝ))) ^ 6 :=
      pow_le_pow_left₀ (by norm_num) hsixth 6
    rw [← Real.exp_nat_mul] at hpow
    have harg : (6 : ℕ) * (-(1 / 6 : ℝ)) = -1 := by norm_num
    rw [harg, Real.exp_neg] at hpow
    have hgt : (1 / 3 : ℝ) < (5 / 6 : ℝ) ^ 6 := by norm_num
    have hinv : (1 / 3 : ℝ) < (Real.exp 1)⁻¹ := lt_of_lt_of_le hgt hpow
    have hpos : 0 < Real.exp 1 := Real.exp_pos 1
    have hmul := mul_lt_mul_of_pos_right hinv hpos
    rw [inv_mul_cancel₀ hpos.ne'] at hmul
    linarith

/-- Exact calculus-based exponential upper bound `exp x ≤ 1 + x + ((e - 1)/2) x²` for all `x ≤ 1`,
proved unconditionally via convexity of `exp` on `[0, 1]` and monotonicity of the derivative on
`(-∞, 0]`. -/
theorem exp_le_one_add_add_half_e_sub_one_sq {x : ℝ} (hx : x ≤ 1) :
    Real.exp x ≤ 1 + x + ((Real.exp 1 - 1) / 2) * x ^ 2 := by
  let c : ℝ := Real.exp 1 - 1
  have hc_gt : 1 < c := by
    have h := exp_one_bounds.1
    dsimp only [c]; linarith
  let g : ℝ → ℝ := fun t => 1 + t + (c / 2) * t ^ 2 - Real.exp t
  let g' : ℝ → ℝ := fun t => 1 + c * t - Real.exp t
  have hg_deriv : ∀ t : ℝ, HasDerivAt g (g' t) t := by
    intro t
    have h1 : HasDerivAt (fun s : ℝ => 1 + s) 1 t := (hasDerivAt_id t).const_add (1 : ℝ)
    have h2 : HasDerivAt (fun s : ℝ => (c / 2) * s ^ 2) ((c / 2) * (2 * t)) t := by
      have hp : HasDerivAt (fun s : ℝ => s ^ 2) (2 * t) t := by
        simpa using hasDerivAt_pow 2 t
      exact hp.const_mul (c / 2)
    have h3 : HasDerivAt (fun s : ℝ => (1 + s) + (c / 2) * s ^ 2 - Real.exp s)
        (1 + (c / 2) * (2 * t) - Real.exp t) t :=
      (h1.add h2).sub (Real.hasDerivAt_exp t)
    convert h3 using 1
    dsimp only [g']; ring
  have hg'_deriv : ∀ t : ℝ, HasDerivAt g' (c - Real.exp t) t := by
    intro t
    have h1 : HasDerivAt (fun s : ℝ => 1 + c * s) c t := by
      have hm : HasDerivAt (fun s : ℝ => c * s) c t := by
        simpa using (hasDerivAt_id t).const_mul c
      exact hm.const_add (1 : ℝ)
    exact h1.sub (Real.hasDerivAt_exp t)
  have hg_cont : Continuous g := by
    dsimp only [g]; fun_prop
  have hg'_cont : Continuous g' := by
    dsimp only [g']; fun_prop
  have hg0 : g 0 = 0 := by dsimp only [g]; simp
  have hg'0 : g' 0 = 0 := by dsimp only [g']; simp
  have hnonneg : 0 ≤ g x := by
    rcases le_total x 0 with hx0 | hx0
    · have hg'_mono : MonotoneOn g' (Set.Iic (0 : ℝ)) := by
        refine monotoneOn_of_deriv_nonneg (convex_Iic 0) hg'_cont.continuousOn
          (fun t _ => (hg'_deriv t).differentiableAt.differentiableWithinAt) ?_
        intro t ht
        rw [(hg'_deriv t).deriv]
        have ht_le : t ≤ 0 := le_of_lt (by simpa [interior_Iic] using ht)
        have hexp : Real.exp t ≤ 1 := Real.exp_le_one_iff.mpr ht_le
        linarith
      have hg_anti : AntitoneOn g (Set.Iic (0 : ℝ)) := by
        refine antitoneOn_of_deriv_nonpos (convex_Iic 0) hg_cont.continuousOn
          (fun t _ => (hg_deriv t).differentiableAt.differentiableWithinAt) ?_
        intro t ht
        rw [(hg_deriv t).deriv]
        have ht_le : t ≤ 0 := le_of_lt (by simpa [interior_Iic] using ht)
        have hle : g' t ≤ g' 0 := hg'_mono (Set.mem_Iic.mpr ht_le) (Set.mem_Iic.mpr (le_refl 0)) ht_le
        linarith
      have hge : g 0 ≤ g x := hg_anti (Set.mem_Iic.mpr hx0) (Set.mem_Iic.mpr (le_refl 0)) hx0
      linarith
    · have hg_mono : MonotoneOn g (Set.Icc (0 : ℝ) 1) := by
        refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1) hg_cont.continuousOn
          (fun t _ => (hg_deriv t).differentiableAt.differentiableWithinAt) ?_
        intro t ht
        rw [(hg_deriv t).deriv]
        have ht_mem : t ∈ Set.Ioo (0 : ℝ) 1 := by simpa [interior_Icc] using ht
        have hconv := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (1 : ℝ))
          (show (0 : ℝ) ≤ 1 - t by linarith [ht_mem.2])
          (show (0 : ℝ) ≤ t by linarith [ht_mem.1])
          (by ring)
        simp only [smul_eq_mul, mul_zero, zero_add, mul_one, Real.exp_zero] at hconv
        dsimp only [g', c]
        linarith
      have hge : g 0 ≤ g x := hg_mono ⟨le_refl 0, by norm_num⟩ ⟨hx0, hx⟩ hx0
      linarith
  dsimp only [g, c] at hnonneg
  linarith

/-- Clean quadratic scalar exponential bound `exp x ≤ 1 + x + x²` for all `x ≤ 1`
(Taylor input for Freedman's inequality). -/
theorem exp_le_one_add_add_sq {x : ℝ} (hx : x ≤ 1) :
    Real.exp x ≤ 1 + x + x ^ 2 := by
  have h1 := exp_le_one_add_add_half_e_sub_one_sq hx
  have he : Real.exp 1 < 3 := exp_one_bounds.2
  have hc : (Real.exp 1 - 1) / 2 ≤ 1 := by linarith
  have hsq : 0 ≤ x ^ 2 := sq_nonneg x
  nlinarith

/-- Symmetric `|x| ≤ 1` specialization of `exp_le_one_add_add_sq`. -/
theorem exp_le_one_add_add_sq_of_abs_le_one {x : ℝ} (hx : |x| ≤ 1) :
    Real.exp x ≤ 1 + x + x ^ 2 :=
  exp_le_one_add_add_sq (le_trans (le_abs_self x) hx)

/-- Scalar one-step moment generating function bound: for a mean-zero random variable `X` with
`|X| ≤ b`, `E[X²] ≤ v`, and `0 < θ ≤ 1/b`, one has `E[exp(θ X)] ≤ exp(θ² v)`. -/
theorem scalar_mgf_step_bound {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → ℝ} {b v θ : ℝ}
    (hb : 0 < b) (hθ0 : 0 < θ) (hθb : θ ≤ 1 / b)
    (hX_int : Integrable X μ) (hX2_int : Integrable (fun ω => X ω ^ 2) μ)
    (hX_exp_int : Integrable (fun ω => Real.exp (θ * X ω)) μ)
    (hmean : ∫ ω, X ω ∂μ = 0) (hvar : ∫ ω, X ω ^ 2 ∂μ ≤ v)
    (hbd : ∀ ω, |X ω| ≤ b) :
    ∫ ω, Real.exp (θ * X ω) ∂μ ≤ Real.exp (θ ^ 2 * v) := by
  have hpt : ∀ ω, Real.exp (θ * X ω) ≤ 1 + θ * X ω + θ ^ 2 * X ω ^ 2 := by
    intro ω
    have hθX : θ * X ω ≤ 1 := by
      calc θ * X ω ≤ θ * |X ω| := by gcongr; exact le_abs_self _
        _ ≤ (1 / b) * b := by
            gcongr
            exact hbd ω
        _ = 1 := by field_simp [hb.ne']
    have h := exp_le_one_add_add_sq hθX
    have hsq : (θ * X ω) ^ 2 = θ ^ 2 * X ω ^ 2 := by ring
    linarith
  have h1_int : Integrable (fun _ : Ω => (1 : ℝ)) μ := integrable_const 1
  have h2_int : Integrable (fun ω => θ * X ω) μ := hX_int.const_mul θ
  have h3_int : Integrable (fun ω => θ ^ 2 * X ω ^ 2) μ := hX2_int.const_mul (θ ^ 2)
  have h12_int : Integrable (fun ω => 1 + θ * X ω) μ := h1_int.add h2_int
  have hlin_int : Integrable (fun ω => (1 + θ * X ω) + θ ^ 2 * X ω ^ 2) μ := h12_int.add h3_int
  have hint_le : ∫ ω, Real.exp (θ * X ω) ∂μ ≤ ∫ ω, ((1 + θ * X ω) + θ ^ 2 * X ω ^ 2) ∂μ :=
    integral_mono hX_exp_int hlin_int hpt
  have hrhs : ∫ ω, ((1 + θ * X ω) + θ ^ 2 * X ω ^ 2) ∂μ = 1 + θ ^ 2 * ∫ ω, X ω ^ 2 ∂μ := by
    rw [integral_add h12_int h3_int, integral_add h1_int h2_int,
      integral_const, smul_eq_mul, integral_const_mul, integral_const_mul,
      hmean, mul_zero, add_zero]
    simp [Measure.real, measure_univ]
  have hθ2_nonneg : 0 ≤ θ ^ 2 := sq_nonneg θ
  calc ∫ ω, Real.exp (θ * X ω) ∂μ
      ≤ 1 + θ ^ 2 * ∫ ω, X ω ^ 2 ∂μ := by linarith
    _ ≤ 1 + θ ^ 2 * v := by nlinarith
    _ ≤ Real.exp (θ ^ 2 * v) := by linarith [Real.add_one_le_exp (θ ^ 2 * v)]

/-- Finite-distribution (discrete `Finset`) scalar one-step MGF bound. -/
theorem scalar_mgf_step_bound_finset {ι : Type*} (s : Finset ι) (w : ι → ℝ) (X : ι → ℝ)
    {b v θ : ℝ} (hb : 0 < b) (hθ0 : 0 < θ) (hθb : θ ≤ 1 / b)
    (hw_nonneg : ∀ i ∈ s, 0 ≤ w i) (hw_sum : ∑ i ∈ s, w i = 1)
    (hmean : ∑ i ∈ s, w i * X i = 0) (hvar : ∑ i ∈ s, w i * X i ^ 2 ≤ v)
    (hbd : ∀ i ∈ s, |X i| ≤ b) :
    ∑ i ∈ s, w i * Real.exp (θ * X i) ≤ Real.exp (θ ^ 2 * v) := by
  have hpt : ∀ i ∈ s, w i * Real.exp (θ * X i) ≤ w i * (1 + θ * X i + θ ^ 2 * X i ^ 2) := by
    intro i hi
    have hθX : θ * X i ≤ 1 := by
      calc θ * X i ≤ θ * |X i| := by gcongr; exact le_abs_self _
        _ ≤ (1 / b) * b := by gcongr; exact hbd i hi
        _ = 1 := by field_simp [hb.ne']
    have hexp := exp_le_one_add_add_sq hθX
    have hsq : (θ * X i) ^ 2 = θ ^ 2 * X i ^ 2 := by ring
    exact mul_le_mul_of_nonneg_left (by linarith) (hw_nonneg i hi)
  have hsum_le : ∑ i ∈ s, w i * Real.exp (θ * X i) ≤
      ∑ i ∈ s, w i * (1 + θ * X i + θ ^ 2 * X i ^ 2) := Finset.sum_le_sum hpt
  have hexpand : ∑ i ∈ s, w i * (1 + θ * X i + θ ^ 2 * X i ^ 2) =
      (∑ i ∈ s, w i) + θ * (∑ i ∈ s, w i * X i) + θ ^ 2 * (∑ i ∈ s, w i * X i ^ 2) := by
    simp_rw [Finset.mul_sum]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl ?_
    intro i _
    ring
  have hθ2_nonneg : 0 ≤ θ ^ 2 := sq_nonneg θ
  calc ∑ i ∈ s, w i * Real.exp (θ * X i)
      ≤ 1 + θ ^ 2 * (∑ i ∈ s, w i * X i ^ 2) := by
        rw [hexpand, hw_sum, hmean, mul_zero, add_zero] at hsum_le
        exact hsum_le
    _ ≤ 1 + θ ^ 2 * v := by nlinarith
    _ ≤ Real.exp (θ ^ 2 * v) := by linarith [Real.add_one_le_exp (θ ^ 2 * v)]

/-- Predictable variance partial-sum monotonicity: nonnegative per-step predictable variance bounds
`v_l ≥ 0` summing to at most `V` yield `0 ≤ ∑_{l < n} v_l ≤ V` for all prefixes `n ≤ N`. -/
theorem predictable_variance_partial_sum_le {Ω : Type*} (v : ℕ → Ω → ℝ) {N : ℕ} {V : ℝ}
    (hv_nonneg : ∀ k ω, 0 ≤ v k ω)
    (hv_sum : ∀ ω, ∑ k ∈ Finset.range N, v k ω ≤ V)
    {n : ℕ} (hn : n ≤ N) (ω : Ω) :
    0 ≤ ∑ k ∈ Finset.range n, v k ω ∧ ∑ k ∈ Finset.range n, v k ω ≤ V := by
  refine ⟨Finset.sum_nonneg (fun k _ => hv_nonneg k ω), ?_⟩
  have hsub : Finset.range n ⊆ Finset.range N := Finset.range_mono hn
  calc ∑ k ∈ Finset.range n, v k ω
      ≤ ∑ k ∈ Finset.range N, v k ω :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun k _ _ => hv_nonneg k ω)
    _ ≤ V := hv_sum ω

/-- Discrete nonnegative supermartingale expectation telescoping `E[M_n] ≤ E[M_0]`. -/
theorem supermartingale_telescoping (E : ℕ → ℝ≥0∞) (hstep : ∀ k, E (k + 1) ≤ E k) (n : ℕ) :
    E n ≤ E 0 := by
  induction n with
  | zero => exact le_refl _
  | succ k ih => exact le_trans (hstep k) ih

/-- Optional Stopping Theorem for discrete nonnegative supermartingales at any bounded stopping
time `τ ≤ N`, proved unconditionally via `lintegral` without integrability assumptions. -/
theorem optional_stopping_supermartingale_lintegral {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (M : ℕ → Ω → ℝ≥0∞) (τ : Ω → ℕ) (N : ℕ)
    (hτ_le : ∀ ω, τ ω ≤ N)
    (hτ_meas : ∀ k < N, MeasurableSet {ω | k < τ ω})
    (hsuper : ∀ k < N,
      ∫⁻ ω in {ω | k < τ ω}, M (k + 1) ω ∂μ ≤ ∫⁻ ω in {ω | k < τ ω}, M k ω ∂μ) :
    ∫⁻ ω, M (τ ω) ω ∂μ ≤ ∫⁻ ω, M 0 ω ∂μ := by
  have htrunc : ∀ m ≤ N, ∫⁻ ω, M (min (τ ω) m) ω ∂μ ≤ ∫⁻ ω, M 0 ω ∂μ := by
    intro m hm
    induction m with
    | zero =>
      simp
    | succ k ih =>
      have hk : k < N := Nat.lt_of_succ_le hm
      have hA : MeasurableSet {ω | k < τ ω} := hτ_meas k hk
      let A : Set Ω := {ω | k < τ ω}
      have hsplit1 : ∫⁻ ω, M (min (τ ω) (k + 1)) ω ∂μ =
          (∫⁻ ω in A, M (min (τ ω) (k + 1)) ω ∂μ) + (∫⁻ ω in Aᶜ, M (min (τ ω) (k + 1)) ω ∂μ) :=
        (lintegral_add_compl (fun ω => M (min (τ ω) (k + 1)) ω) hA).symm
      have hsplit0 : ∫⁻ ω, M (min (τ ω) k) ω ∂μ =
          (∫⁻ ω in A, M (min (τ ω) k) ω ∂μ) + (∫⁻ ω in Aᶜ, M (min (τ ω) k) ω ∂μ) :=
        (lintegral_add_compl (fun ω => M (min (τ ω) k) ω) hA).symm
      have hA_eq1 : ∫⁻ ω in A, M (min (τ ω) (k + 1)) ω ∂μ = ∫⁻ ω in A, M (k + 1) ω ∂μ := by
        refine setLIntegral_congr_fun hA ?_
        intro ω hω
        dsimp only
        rw [min_eq_right (Nat.succ_le_of_lt hω)]
      have hA_eq0 : ∫⁻ ω in A, M (min (τ ω) k) ω ∂μ = ∫⁻ ω in A, M k ω ∂μ := by
        refine setLIntegral_congr_fun hA ?_
        intro ω hω
        dsimp only
        rw [min_eq_right (Nat.le_of_lt hω)]
      have hAc_eq : ∫⁻ ω in Aᶜ, M (min (τ ω) (k + 1)) ω ∂μ =
          ∫⁻ ω in Aᶜ, M (min (τ ω) k) ω ∂μ := by
        refine setLIntegral_congr_fun hA.compl ?_
        intro ω hω
        dsimp only
        have hle : τ ω ≤ k := Nat.le_of_not_lt hω
        rw [min_eq_left (Nat.le_succ_of_le hle), min_eq_left hle]
      have hstep_m : ∫⁻ ω, M (min (τ ω) (k + 1)) ω ∂μ ≤ ∫⁻ ω, M (min (τ ω) k) ω ∂μ := by
        rw [hsplit1, hsplit0, hA_eq1, hA_eq0, hAc_eq]
        exact add_le_add (hsuper k hk) (le_refl _)
      exact le_trans hstep_m (ih (Nat.le_of_lt hk))
  have hN := htrunc N (le_refl N)
  have heq : (fun ω => M (min (τ ω) N) ω) = (fun ω => M (τ ω) ω) := by
    funext ω
    rw [min_eq_left (hτ_le ω)]
  rw [heq] at hN
  exact hN

/-- First-crossing stopping time `τ(ω) = min {k ≤ N : S_k(ω) ≥ x}` (or `N` if no crossing occurs). -/
def firstCrossingTime {Ω : Type*} (S : ℕ → Ω → ℝ) (N : ℕ) (x : ℝ) (ω : Ω) : ℕ :=
  open Classical in
  Nat.find (⟨N, Or.inl rfl⟩ : ∃ k, k = N ∨ x ≤ S k ω)

lemma firstCrossingTime_le {Ω : Type*} (S : ℕ → Ω → ℝ) (N : ℕ) (x : ℝ) (ω : Ω) :
    firstCrossingTime S N x ω ≤ N := by
  classical
  unfold firstCrossingTime
  exact Nat.find_min' (⟨N, Or.inl rfl⟩ : ∃ k, k = N ∨ x ≤ S k ω) (Or.inl rfl)

lemma firstCrossingTime_ge_of_exists {Ω : Type*} (S : ℕ → Ω → ℝ) (N : ℕ) (x : ℝ) (ω : Ω)
    (h : ∃ k ≤ N, x ≤ S k ω) :
    x ≤ S (firstCrossingTime S N x ω) ω := by
  classical
  rcases h with ⟨k, hkN, hkx⟩
  unfold firstCrossingTime
  have hspec := Nat.find_spec (⟨N, Or.inl rfl⟩ : ∃ j, j = N ∨ x ≤ S j ω)
  rcases hspec with hτN | hτx
  · have hle : Nat.find (⟨N, Or.inl rfl⟩ : ∃ j, j = N ∨ x ≤ S j ω) ≤ k :=
      Nat.find_min' _ (Or.inr hkx)
    have hk_eq : k = Nat.find (⟨N, Or.inl rfl⟩ : ∃ j, j = N ∨ x ≤ S j ω) :=
      le_antisymm (by rw [hτN]; exact hkN) hle
    exact hk_eq ▸ hkx
  · exact hτx

lemma firstCrossingTime_gt_iff {Ω : Type*} (S : ℕ → Ω → ℝ) (N : ℕ) (x : ℝ) (ω : Ω)
    {k : ℕ} (hk : k < N) :
    k < firstCrossingTime S N x ω ↔ ∀ j ≤ k, S j ω < x := by
  classical
  unfold firstCrossingTime
  rw [Nat.lt_find_iff]
  constructor
  · intro h j hj
    have hnot := h j hj
    push Not at hnot
    exact hnot.2
  · intro h j hj
    push Not
    exact ⟨Nat.ne_of_lt (Nat.lt_of_le_of_lt hj hk), h j hj⟩

lemma measurableSet_firstCrossingTime_gt {Ω : Type*} [MeasurableSpace Ω]
    (S : ℕ → Ω → ℝ) (N : ℕ) (x : ℝ)
    (hS_meas : ∀ j ≤ N, Measurable (S j)) {k : ℕ} (hk : k < N) :
    MeasurableSet {ω | k < firstCrossingTime S N x ω} := by
  have heq : {ω | k < firstCrossingTime S N x ω} =
      ⋂ j ∈ Finset.range (k + 1), {ω | S j ω < x} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, Finset.mem_range, Nat.lt_succ_iff]
    exact firstCrossingTime_gt_iff S N x ω hk
  rw [heq]
  refine Finset.measurableSet_biInter _ ?_
  intro j hj
  have hjN : j ≤ N := le_trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) (Nat.le_of_lt hk)
  exact measurableSet_lt (hS_meas j hjN) measurable_const

/-- Exact Freedman exponent optimization: minimizing
`exp(-θ x + C θ² V)` over `0 < θ ≤ 1/b` via `θ = min(x/(2 C V), 1/b)` gives
`-θ x + C θ² V ≤ -min(x²/(4 C V), x/(2 b))`. -/
theorem freedman_exponent_opt {C V b x : ℝ} (hC : 0 < C) (hV : 0 < V) (hb : 0 < b) (hx : 0 < x) :
    let θ := min (x / (2 * C * V)) (1 / b)
    0 < θ ∧ θ ≤ 1 / b ∧ -θ * x + C * θ ^ 2 * V ≤ -min (x ^ 2 / (4 * C * V)) (x / (2 * b)) := by
  intro θ
  have hθ0 : 0 < θ := lt_min (by positivity) (by positivity)
  have hθb : θ ≤ 1 / b := min_le_right _ _
  refine ⟨hθ0, hθb, ?_⟩
  rcases le_total (x / (2 * C * V)) (1 / b) with hcase | hcase
  · have hθ_eq : θ = x / (2 * C * V) := min_eq_left hcase
    rw [hθ_eq]
    have hval : -(x / (2 * C * V)) * x + C * (x / (2 * C * V)) ^ 2 * V = -(x ^ 2 / (4 * C * V)) := by
      field_simp [hC.ne', hV.ne']
      ring
    rw [hval]
    exact neg_le_neg (min_le_left _ _)
  · have hθ_eq : θ = 1 / b := min_eq_right hcase
    rw [hθ_eq]
    have hCV : 2 * C * V ≤ b * x := by
      have h1 : 1 / b ≤ x / (2 * C * V) := hcase
      have hden : 0 < 2 * C * V := by positivity
      rw [div_le_div_iff₀ hb hden] at h1
      linarith
    have hquad : C * (1 / b) ^ 2 * V ≤ x / (2 * b) := by
      have h2b : 0 < 2 * b ^ 2 := by positivity
      rw [show C * (1 / b) ^ 2 * V = (2 * C * V) / (2 * b ^ 2) by field_simp [hb.ne']]
      rw [show x / (2 * b) = (b * x) / (2 * b ^ 2) by field_simp [hb.ne']]
      exact div_le_div_of_nonneg_right hCV h2b.le
    have hval : -(1 / b) * x + C * (1 / b) ^ 2 * V ≤ -(x / (2 * b)) := by
      have hxb : -(1 / b) * x + x / (2 * b) = -(x / (2 * b)) := by ring
      linarith
    exact le_trans hval (neg_le_neg (min_le_right _ _))

/-- Unified Freedman rate constant `c = min(1/(4 C), 1/2) > 0`:
`c * min(x²/V, x/b) ≤ min(x²/(4 C V), x/(2 b))`. -/
theorem freedman_unified_rate {C V b x : ℝ} (hC : 0 < C) (hV : 0 < V) (hb : 0 < b) (hx : 0 ≤ x) :
    0 < min (1 / (4 * C)) (1 / 2) ∧
      min (1 / (4 * C)) (1 / 2) * min (x ^ 2 / V) (x / b) ≤
        min (x ^ 2 / (4 * C * V)) (x / (2 * b)) := by
  have hc : 0 < min (1 / (4 * C)) (1 / 2) := lt_min (by positivity) (by norm_num)
  refine ⟨hc, le_min ?_ ?_⟩
  · have h1 : min (1 / (4 * C)) (1 / 2) ≤ 1 / (4 * C) := min_le_left _ _
    have h2 : min (x ^ 2 / V) (x / b) ≤ x ^ 2 / V := min_le_left _ _
    have hm_nonneg : 0 ≤ min (x ^ 2 / V) (x / b) := le_min (by positivity) (by positivity)
    calc min (1 / (4 * C)) (1 / 2) * min (x ^ 2 / V) (x / b)
        ≤ (1 / (4 * C)) * (x ^ 2 / V) :=
          mul_le_mul h1 h2 hm_nonneg (by positivity)
      _ = x ^ 2 / (4 * C * V) := by ring
  · have h1 : min (1 / (4 * C)) (1 / 2) ≤ 1 / 2 := min_le_right _ _
    have h2 : min (x ^ 2 / V) (x / b) ≤ x / b := min_le_right _ _
    have hm_nonneg : 0 ≤ min (x ^ 2 / V) (x / b) := le_min (by positivity) (by positivity)
    calc min (1 / (4 * C)) (1 / 2) * min (x ^ 2 / V) (x / b)
        ≤ (1 / 2) * (x / b) := mul_le_mul h1 h2 hm_nonneg (by norm_num)
      _ = x / (2 * b) := by ring

/-- One-sided Freedman crossing tail bound from optional stopping + Markov's inequality +
Freedman exponent optimization. -/
theorem freedman_crossing_bound {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (S V_cum : ℕ → Ω → ℝ) (N : ℕ) {C V b D0 x : ℝ}
    (hC : 0 < C) (hV : 0 < V) (hb : 0 < b) (hD0 : 0 ≤ D0) (hx : 0 < x)
    (hS_meas : ∀ k ≤ N, Measurable (S k))
    (hV_le : ∀ k ≤ N, ∀ ω, V_cum k ω ≤ V)
    (hsuper_stopped :
      let θ := min (x / (2 * C * V)) (1 / b)
      let τ := firstCrossingTime S N x
      ∫⁻ ω, ENNReal.ofReal (Real.exp (θ * S (τ ω) ω - C * θ ^ 2 * V_cum (τ ω) ω)) ∂μ ≤
        ENNReal.ofReal D0) :
    μ {ω | ∃ k ≤ N, x ≤ S k ω} ≤
      ENNReal.ofReal (D0 * Real.exp (-min (1 / (4 * C)) (1 / 2) * min (x ^ 2 / V) (x / b))) := by
  let θ := min (x / (2 * C * V)) (1 / b)
  let τ := firstCrossingTime S N x
  let E_cross : Set Ω := {ω | ∃ k ≤ N, x ≤ S k ω}
  have hopt := freedman_exponent_opt hC hV hb hx
  have hθ0 : 0 < θ := hopt.1
  have hrate := freedman_unified_rate hC hV hb hx.le
  have hE_meas : MeasurableSet E_cross := by
    have heq : E_cross = ⋃ k ∈ Finset.range (N + 1), {ω | x ≤ S k ω} := by
      ext ω; simp [E_cross]
    rw [heq]
    refine Finset.measurableSet_biUnion _ ?_
    intro k hk
    exact measurableSet_le measurable_const (hS_meas k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)))
  let a_thr : ℝ := Real.exp (θ * x - C * θ ^ 2 * V)
  have ha_pos : 0 < a_thr := Real.exp_pos _
  have hlow : ∀ ω ∈ E_cross, ENNReal.ofReal a_thr ≤
      ENNReal.ofReal (Real.exp (θ * S (τ ω) ω - C * θ ^ 2 * V_cum (τ ω) ω)) := by
    intro ω hω
    apply ENNReal.ofReal_le_ofReal
    apply Real.exp_le_exp.mpr
    have hSge : x ≤ S (τ ω) ω := firstCrossingTime_ge_of_exists S N x ω hω
    have hVle : V_cum (τ ω) ω ≤ V := hV_le (τ ω) (firstCrossingTime_le S N x ω) ω
    have hCθ2 : 0 ≤ C * θ ^ 2 := by positivity
    nlinarith
  have hmarkov : ENNReal.ofReal a_thr * μ E_cross ≤ ENNReal.ofReal D0 := by
    calc ENNReal.ofReal a_thr * μ E_cross
        = ∫⁻ _ in E_cross, ENNReal.ofReal a_thr ∂μ := by rw [setLIntegral_const]
      _ ≤ ∫⁻ ω in E_cross,
            ENNReal.ofReal (Real.exp (θ * S (τ ω) ω - C * θ ^ 2 * V_cum (τ ω) ω)) ∂μ :=
          setLIntegral_mono_ae' hE_meas (Filter.Eventually.of_forall hlow)
      _ ≤ ∫⁻ ω, ENNReal.ofReal (Real.exp (θ * S (τ ω) ω - C * θ ^ 2 * V_cum (τ ω) ω)) ∂μ :=
          setLIntegral_le_lintegral _ _
      _ ≤ ENNReal.ofReal D0 := hsuper_stopped
  have ha_ne0 : ENNReal.ofReal a_thr ≠ 0 := (ENNReal.ofReal_pos.mpr ha_pos).ne'
  have ha_netop : ENNReal.ofReal a_thr ≠ ⊤ := ENNReal.ofReal_ne_top
  have hmul : (ENNReal.ofReal a_thr)⁻¹ * (ENNReal.ofReal a_thr * μ E_cross) ≤
      (ENNReal.ofReal a_thr)⁻¹ * ENNReal.ofReal D0 :=
    mul_le_mul_right hmarkov _
  rw [← mul_assoc, ENNReal.inv_mul_cancel ha_ne0 ha_netop, one_mul] at hmul
  have hdiv : μ E_cross ≤ ENNReal.ofReal (D0 * Real.exp (-θ * x + C * θ ^ 2 * V)) := by
    calc μ E_cross
        ≤ (ENNReal.ofReal a_thr)⁻¹ * ENNReal.ofReal D0 := hmul
      _ = ENNReal.ofReal (a_thr⁻¹ * D0) := by
          rw [← ENNReal.ofReal_inv_of_pos ha_pos, ← ENNReal.ofReal_mul (inv_pos.mpr ha_pos).le]
      _ = ENNReal.ofReal (D0 * Real.exp (-θ * x + C * θ ^ 2 * V)) := by
          congr 1
          dsimp only [a_thr]
          rw [← Real.exp_neg]
          ring_nf
  refine le_trans hdiv (ENNReal.ofReal_le_ofReal ?_)
  have hexp_bound : -θ * x + C * θ ^ 2 * V ≤
      -min (1 / (4 * C)) (1 / 2) * min (x ^ 2 / V) (x / b) := by
    have h1 := hopt.2.2
    have h2 := hrate.2
    linarith
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_bound) hD0

/-- Two-sided symmetric Freedman crossing bound:
union bound over `S` and `-S` yields `2 D0 exp(-c min(x²/V, x/b))`. -/
theorem freedman_two_sided_union {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (S : ℕ → Ω → ℝ) (N : ℕ) {D0 x r : ℝ} (hD0 : 0 ≤ D0)
    (hpos : μ {ω | ∃ k ≤ N, x ≤ S k ω} ≤ ENNReal.ofReal (D0 * Real.exp (-r)))
    (hneg : μ {ω | ∃ k ≤ N, x ≤ -S k ω} ≤ ENNReal.ofReal (D0 * Real.exp (-r))) :
    μ {ω | ∃ k ≤ N, x ≤ |S k ω|} ≤ ENNReal.ofReal (2 * D0 * Real.exp (-r)) := by
  have hsub : {ω | ∃ k ≤ N, x ≤ |S k ω|} ⊆
      {ω | ∃ k ≤ N, x ≤ S k ω} ∪ {ω | ∃ k ≤ N, x ≤ -S k ω} := by
    intro ω ⟨k, hk, hkx⟩
    rcases le_total 0 (S k ω) with h0 | h0
    · left; refine ⟨k, hk, ?_⟩; rwa [abs_of_nonneg h0] at hkx
    · right; refine ⟨k, hk, ?_⟩; rwa [abs_of_nonpos h0] at hkx
  calc μ {ω | ∃ k ≤ N, x ≤ |S k ω|}
      ≤ μ ({ω | ∃ k ≤ N, x ≤ S k ω} ∪ {ω | ∃ k ≤ N, x ≤ -S k ω}) := measure_mono hsub
    _ ≤ μ {ω | ∃ k ≤ N, x ≤ S k ω} + μ {ω | ∃ k ≤ N, x ≤ -S k ω} := measure_union_le _ _
    _ ≤ ENNReal.ofReal (D0 * Real.exp (-r)) + ENNReal.ofReal (D0 * Real.exp (-r)) :=
        add_le_add hpos hneg
    _ = ENNReal.ofReal (2 * D0 * Real.exp (-r)) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1; ring

/-!
### Golden–Thompson Trace Inequality, Hermitian Dilation & Matrix Freedman
-/

/-- Diagonal matrix exponential `diag(e^{d_i})`. -/
def diagExp {D : ℕ} (d : Fin D → ℝ) : Matrix (Fin D) (Fin D) ℝ :=
  Matrix.diagonal (fun i => Real.exp (d i))

/-- Unconditional diagonal Golden–Thompson identity:
`Tr(exp(diag(a + b))) = Tr(exp(diag a) * exp(diag b))`. -/
theorem golden_thompson_diagonal_eq {D : ℕ} (a b : Fin D → ℝ) :
    Matrix.trace (diagExp (a + b)) = Matrix.trace (diagExp a * diagExp b) := by
  unfold diagExp
  rw [Matrix.diagonal_mul_diagonal]
  simp only [Matrix.trace_diagonal, Pi.add_apply, Real.exp_add]

/-- Unconditional diagonal Golden–Thompson inequality. -/
theorem golden_thompson_diagonal {D : ℕ} (a b : Fin D → ℝ) :
    Matrix.trace (diagExp (a + b)) ≤ Matrix.trace (diagExp a * diagExp b) :=
  le_of_eq (golden_thompson_diagonal_eq a b)

/-- Trace of the identity diagonal exponential equals the ambient dimension `D`. -/
theorem trace_diagExp_zero (D : ℕ) : Matrix.trace (diagExp (0 : Fin D → ℝ)) = (D : ℝ) := by
  unfold diagExp
  simp

/-- Each diagonal exponential entry is dominated by the trace of `diagExp d`. -/
theorem exp_le_trace_diagExp {D : ℕ} (d : Fin D → ℝ) (i : Fin D) :
    Real.exp (d i) ≤ Matrix.trace (diagExp d) := by
  unfold diagExp
  rw [Matrix.trace_diagonal]
  exact Finset.single_le_sum (fun j _ => (Real.exp_pos (d j)).le) (Finset.mem_univ i)

/-- Unconditional commuting Golden–Thompson theorem in any Banach/normed algebra with a linear
trace functional `tr`: `Commute A B → tr(exp(A + B)) = tr(exp A * exp B)`. -/
theorem golden_thompson_commuting_eq {E : Type*} [NormedRing E] [NormedAlgebra ℚ E]
    [CompleteSpace E] (tr : E → ℝ) {A B : E} (hAB : Commute A B) :
    tr (NormedSpace.exp (A + B)) = tr (NormedSpace.exp A * NormedSpace.exp B) := by
  rw [NormedSpace.exp_add_of_commute hAB]

/-- Hermitian predicate `Aᴴ = A` for finite-dimensional complex matrices. -/
abbrev IsHermMat {ι : Type*} (A : Matrix ι ι ℂ) : Prop := Aᴴ = A

/-- Hermitian dilation of a rectangular `m × n` complex matrix `A`:
`[[0, A], [Aᴴ, 0]]`. -/
def hermitianDilation {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ) :
    Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℂ :=
  Matrix.fromBlocks 0 A Aᴴ 0

/-- The Hermitian dilation of any rectangular matrix is Hermitian. -/
theorem hermitianDilation_isHermitian {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ) :
    IsHermMat (hermitianDilation A) := by
  unfold IsHermMat hermitianDilation
  simp [Matrix.fromBlocks_conjTranspose]

/-- Square of the Hermitian dilation is block-diagonal `diag(A Aᴴ, Aᴴ A)`. -/
theorem hermitianDilation_sq {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ) :
    hermitianDilation A * hermitianDilation A = Matrix.fromBlocks (A * Aᴴ) 0 0 (Aᴴ * A) := by
  unfold hermitianDilation
  rw [Matrix.fromBlocks_multiply]
  simp

/-- Honest parameterized Golden–Thompson & Hermitian matrix-exponential interface for
`D × D` complex Hermitian matrices. -/
structure GoldenThompsonHyp (D : ℕ) where
  mExp : Matrix (Fin D) (Fin D) ℂ → Matrix (Fin D) (Fin D) ℂ
  maxEig : Matrix (Fin D) (Fin D) ℂ → ℝ
  mExp_zero : mExp 0 = 1
  trace_re_nonneg : ∀ A, IsHermMat A → 0 ≤ (Matrix.trace (mExp A)).re
  golden_thompson : ∀ A B, IsHermMat A → IsHermMat B →
    (Matrix.trace (mExp (A + B))).re ≤ (Matrix.trace (mExp A * mExp B)).re
  exp_maxEig_le_trace : ∀ A, IsHermMat A → Real.exp (maxEig A) ≤ (Matrix.trace (mExp A)).re
  scalar_shift : ∀ A, IsHermMat A → ∀ s : ℝ,
    (Matrix.trace (mExp (A - (s : ℂ) • (1 : Matrix (Fin D) (Fin D) ℂ)))).re =
      Real.exp (-s) * (Matrix.trace (mExp A)).re
  smul_real_maxEig : ∀ A, IsHermMat A → ∀ θ : ℝ, 0 ≤ θ →
    maxEig ((θ : ℂ) • A) = θ * maxEig A

/-- Trace of `mExp 0` equals `D` under `GoldenThompsonHyp D`. -/
lemma GoldenThompsonHyp.trace_mExp_zero {D : ℕ} (gt : GoldenThompsonHyp D) :
    (Matrix.trace (gt.mExp 0)).re = (D : ℝ) := by
  rw [gt.mExp_zero, Matrix.trace_one]
  simp

/-- One-step Golden–Thompson exponential trace inequality: if `E[mExp(θ X) | F]` is trace-dominated
by `exp(C θ² v) * I` against the positive factor `mExp(H)`, then the matrix-exponential trace
obeys the scalar supermartingale recurrence. -/
theorem golden_thompson_step_trace_le {D : ℕ} (gt : GoldenThompsonHyp D)
    {A B : Matrix (Fin D) (Fin D) ℂ} (hA : IsHermMat A) (hB : IsHermMat B)
    {c_step : ℝ} (hc : (Matrix.trace (gt.mExp A * gt.mExp B)).re ≤
      c_step * (Matrix.trace (gt.mExp A)).re) :
    (Matrix.trace (gt.mExp (A + B))).re ≤ c_step * (Matrix.trace (gt.mExp A)).re :=
  le_trans (gt.golden_thompson A B hA hB) hc

/-- Matrix Freedman exponential tail inequality (compare Lemma 2.1 of the spectral paper):
for a `D × D` Hermitian martingale partial sum `S_k` with cumulative predictable scalar variance
majorant `V_cum k ≤ V`, bounded increments `‖X_l‖ ≤ b`, and Golden–Thompson matrix-exponential
supermartingale property for both `+S` and `-S`, the maximum operator-norm crossing probability
satisfies `Pr(max_{k ≤ N} max(λ_max(S_k), λ_max(-S_k)) ≥ x) ≤ 2 D exp(-c min(x²/V, x/b))`. -/
theorem matrix_freedman_tail_bound {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {D : ℕ} (gt : GoldenThompsonHyp D)
    (S : ℕ → Ω → Matrix (Fin D) (Fin D) ℂ) (V_cum : ℕ → Ω → ℝ) (N : ℕ)
    {C V b x : ℝ} (hC : 0 < C) (hV : 0 < V) (hb : 0 < b) (hx : 0 < x)
    (hS_zero : ∀ ω, S 0 ω = 0) (hV_zero : ∀ ω, V_cum 0 ω = 0)
    (hS_herm : ∀ k ≤ N, ∀ ω, IsHermMat (S k ω))
    (hV_le : ∀ k ≤ N, ∀ ω, V_cum k ω ≤ V)
    (hmeas_pos : ∀ j ≤ N, Measurable (fun ω => gt.maxEig (S j ω)))
    (hmeas_neg : ∀ j ≤ N, Measurable (fun ω => gt.maxEig (-S j ω)))
    (hsuper_pos :
      let θ := min (x / (2 * C * V)) (1 / b)
      let τ := firstCrossingTime (fun k ω => gt.maxEig (S k ω)) N x
      ∀ k < N,
        ∫⁻ ω in {ω | k < τ ω},
          ENNReal.ofReal (Matrix.trace (gt.mExp ((θ : ℂ) • S (k + 1) ω -
            ((C * θ ^ 2 * V_cum (k + 1) ω : ℝ) : ℂ) • 1))).re ∂μ ≤
        ∫⁻ ω in {ω | k < τ ω},
          ENNReal.ofReal (Matrix.trace (gt.mExp ((θ : ℂ) • S k ω -
            ((C * θ ^ 2 * V_cum k ω : ℝ) : ℂ) • 1))).re ∂μ)
    (hsuper_neg :
      let θ := min (x / (2 * C * V)) (1 / b)
      let τ := firstCrossingTime (fun k ω => gt.maxEig (-S k ω)) N x
      ∀ k < N,
        ∫⁻ ω in {ω | k < τ ω},
          ENNReal.ofReal (Matrix.trace (gt.mExp ((θ : ℂ) • (-S (k + 1) ω) -
            ((C * θ ^ 2 * V_cum (k + 1) ω : ℝ) : ℂ) • 1))).re ∂μ ≤
        ∫⁻ ω in {ω | k < τ ω},
          ENNReal.ofReal (Matrix.trace (gt.mExp ((θ : ℂ) • (-S k ω) -
            ((C * θ ^ 2 * V_cum k ω : ℝ) : ℂ) • 1))).re ∂μ) :
    μ {ω | ∃ k ≤ N, x ≤ max (gt.maxEig (S k ω)) (gt.maxEig (-S k ω))} ≤
      ENNReal.ofReal (2 * (D : ℝ) *
        Real.exp (-min (1 / (4 * C)) (1 / 2) * min (x ^ 2 / V) (x / b))) := by
  have hone_side : ∀ (T : ℕ → Ω → Matrix (Fin D) (Fin D) ℂ),
      (∀ ω, T 0 ω = 0) →
      (∀ k ≤ N, ∀ ω, IsHermMat (T k ω)) →
      (∀ j ≤ N, Measurable (fun ω => gt.maxEig (T j ω))) →
      (let θ := min (x / (2 * C * V)) (1 / b)
       let τ := firstCrossingTime (fun k ω => gt.maxEig (T k ω)) N x
       ∀ k < N,
         ∫⁻ ω in {ω | k < τ ω},
           ENNReal.ofReal (Matrix.trace (gt.mExp ((θ : ℂ) • T (k + 1) ω -
             ((C * θ ^ 2 * V_cum (k + 1) ω : ℝ) : ℂ) • 1))).re ∂μ ≤
         ∫⁻ ω in {ω | k < τ ω},
           ENNReal.ofReal (Matrix.trace (gt.mExp ((θ : ℂ) • T k ω -
             ((C * θ ^ 2 * V_cum k ω : ℝ) : ℂ) • 1))).re ∂μ) →
      μ {ω | ∃ k ≤ N, x ≤ gt.maxEig (T k ω)} ≤
        ENNReal.ofReal ((D : ℝ) *
          Real.exp (-min (1 / (4 * C)) (1 / 2) * min (x ^ 2 / V) (x / b))) := by
    intro T hT0 hTherm hTmeas hTsuper
    let θ := min (x / (2 * C * V)) (1 / b)
    let fS : ℕ → Ω → ℝ := fun k ω => gt.maxEig (T k ω)
    let τ := firstCrossingTime fS N x
    let M : ℕ → Ω → ℝ≥0∞ := fun k ω =>
      ENNReal.ofReal (Matrix.trace (gt.mExp ((θ : ℂ) • T k ω -
        ((C * θ ^ 2 * V_cum k ω : ℝ) : ℂ) • 1))).re
    have hopt := freedman_exponent_opt hC hV hb hx
    have hθ0 : 0 < θ := hopt.1
    have hrate := freedman_unified_rate hC hV hb hx.le
    have hstop : ∫⁻ ω, M (τ ω) ω ∂μ ≤ ∫⁻ ω, M 0 ω ∂μ :=
      optional_stopping_supermartingale_lintegral μ M τ N
        (fun ω => firstCrossingTime_le fS N x ω)
        (fun k hk => measurableSet_firstCrossingTime_gt fS N x hTmeas hk)
        hTsuper
    have hM0 : ∫⁻ ω, M 0 ω ∂μ = ENNReal.ofReal (D : ℝ) := by
      have hconst : ∀ ω, M 0 ω = ENNReal.ofReal (D : ℝ) := by
        intro ω
        dsimp only [M]
        rw [hT0 ω, hV_zero ω]
        simp [gt.trace_mExp_zero]
      simp_rw [hconst]
      simp [measure_univ]
    have hE_meas : MeasurableSet {ω | ∃ k ≤ N, x ≤ fS k ω} := by
      have heq : {ω | ∃ k ≤ N, x ≤ fS k ω} = ⋃ k ∈ Finset.range (N + 1), {ω | x ≤ fS k ω} := by
        ext ω; simp
      rw [heq]
      refine Finset.measurableSet_biUnion _ ?_
      intro k hk
      exact measurableSet_le measurable_const (hTmeas k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)))
    let a_thr : ℝ := Real.exp (θ * x - C * θ ^ 2 * V)
    have ha_pos : 0 < a_thr := Real.exp_pos _
    have hlow : ∀ ω ∈ {ω | ∃ k ≤ N, x ≤ fS k ω}, ENNReal.ofReal a_thr ≤ M (τ ω) ω := by
      intro ω hω
      have hτN : τ ω ≤ N := firstCrossingTime_le fS N x ω
      have hT_herm : IsHermMat ((θ : ℂ) • T (τ ω) ω) := by
        unfold IsHermMat
        rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, hTherm (τ ω) hτN ω]
      have hshift := gt.scalar_shift ((θ : ℂ) • T (τ ω) ω) hT_herm (C * θ ^ 2 * V_cum (τ ω) ω)
      have heig := gt.exp_maxEig_le_trace ((θ : ℂ) • T (τ ω) ω) hT_herm
      have hsmul := gt.smul_real_maxEig (T (τ ω) ω) (hTherm (τ ω) hτN ω) θ hθ0.le
      have hge_x : x ≤ fS (τ ω) ω := firstCrossingTime_ge_of_exists fS N x ω hω
      have hVle : V_cum (τ ω) ω ≤ V := hV_le (τ ω) hτN ω
      dsimp only [M]
      rw [hshift]
      apply ENNReal.ofReal_le_ofReal
      calc a_thr = Real.exp (-(C * θ ^ 2 * V)) * Real.exp (θ * x) := by
            dsimp only [a_thr]; rw [← Real.exp_add]; congr 1; ring
        _ ≤ Real.exp (-(C * θ ^ 2 * V_cum (τ ω) ω)) * Real.exp (θ * fS (τ ω) ω) := by
            have hCθ2 : 0 ≤ C * θ ^ 2 := by positivity
            exact mul_le_mul (Real.exp_le_exp.mpr (by nlinarith))
              (Real.exp_le_exp.mpr (by nlinarith)) (Real.exp_pos _).le (Real.exp_pos _).le
        _ ≤ Real.exp (-(C * θ ^ 2 * V_cum (τ ω) ω)) *
              (Matrix.trace (gt.mExp ((θ : ℂ) • T (τ ω) ω))).re := by
            rw [← hsmul]
            exact mul_le_mul_of_nonneg_left heig (Real.exp_pos _).le
    have hmarkov : ENNReal.ofReal a_thr * μ {ω | ∃ k ≤ N, x ≤ fS k ω} ≤ ENNReal.ofReal (D : ℝ) := by
      calc ENNReal.ofReal a_thr * μ {ω | ∃ k ≤ N, x ≤ fS k ω}
          = ∫⁻ _ in {ω | ∃ k ≤ N, x ≤ fS k ω}, ENNReal.ofReal a_thr ∂μ := by
            rw [setLIntegral_const]
        _ ≤ ∫⁻ ω in {ω | ∃ k ≤ N, x ≤ fS k ω}, M (τ ω) ω ∂μ :=
            setLIntegral_mono_ae' hE_meas (Filter.Eventually.of_forall hlow)
        _ ≤ ∫⁻ ω, M (τ ω) ω ∂μ := setLIntegral_le_lintegral _ _
        _ ≤ ∫⁻ ω, M 0 ω ∂μ := hstop
        _ = ENNReal.ofReal (D : ℝ) := hM0
    have hdiv : μ {ω | ∃ k ≤ N, x ≤ fS k ω} ≤
        ENNReal.ofReal ((D : ℝ) * Real.exp (-θ * x + C * θ ^ 2 * V)) := by
      have ha_ne0 : ENNReal.ofReal a_thr ≠ 0 := (ENNReal.ofReal_pos.mpr ha_pos).ne'
      have ha_netop : ENNReal.ofReal a_thr ≠ ⊤ := ENNReal.ofReal_ne_top
      have hmul : (ENNReal.ofReal a_thr)⁻¹ * (ENNReal.ofReal a_thr * μ {ω | ∃ k ≤ N, x ≤ fS k ω}) ≤
          (ENNReal.ofReal a_thr)⁻¹ * ENNReal.ofReal (D : ℝ) :=
        mul_le_mul_right hmarkov _
      rw [← mul_assoc, ENNReal.inv_mul_cancel ha_ne0 ha_netop, one_mul] at hmul
      calc μ {ω | ∃ k ≤ N, x ≤ fS k ω}
          ≤ (ENNReal.ofReal a_thr)⁻¹ * ENNReal.ofReal (D : ℝ) := hmul
        _ = ENNReal.ofReal (a_thr⁻¹ * (D : ℝ)) := by
            rw [← ENNReal.ofReal_inv_of_pos ha_pos, ← ENNReal.ofReal_mul (inv_pos.mpr ha_pos).le]
        _ = ENNReal.ofReal ((D : ℝ) * Real.exp (-θ * x + C * θ ^ 2 * V)) := by
            congr 1
            dsimp only [a_thr]
            rw [← Real.exp_neg]
            ring_nf
    refine le_trans hdiv (ENNReal.ofReal_le_ofReal ?_)
    have hexp_le : -θ * x + C * θ ^ 2 * V ≤
        -min (1 / (4 * C)) (1 / 2) * min (x ^ 2 / V) (x / b) := by
      have h1 := hopt.2.2
      have h2 := hrate.2
      linarith
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_le) (Nat.cast_nonneg D)
  have hpos := hone_side S hS_zero hS_herm hmeas_pos hsuper_pos
  have hneg := hone_side (fun k ω => -S k ω) (fun ω => by simp [hS_zero ω])
    (fun k hk ω => by
      unfold IsHermMat
      rw [Matrix.conjTranspose_neg, hS_herm k hk ω])
    hmeas_neg hsuper_neg
  have hsub : {ω | ∃ k ≤ N, x ≤ max (gt.maxEig (S k ω)) (gt.maxEig (-S k ω))} ⊆
      {ω | ∃ k ≤ N, x ≤ gt.maxEig (S k ω)} ∪ {ω | ∃ k ≤ N, x ≤ gt.maxEig (-S k ω)} := by
    intro ω ⟨k, hk, hkx⟩
    rcases le_max_iff.mp hkx with h1 | h2
    · exact Or.inl ⟨k, hk, h1⟩
    · exact Or.inr ⟨k, hk, h2⟩
  calc μ {ω | ∃ k ≤ N, x ≤ max (gt.maxEig (S k ω)) (gt.maxEig (-S k ω))}
      ≤ μ ({ω | ∃ k ≤ N, x ≤ gt.maxEig (S k ω)} ∪ {ω | ∃ k ≤ N, x ≤ gt.maxEig (-S k ω)}) :=
        measure_mono hsub
    _ ≤ μ {ω | ∃ k ≤ N, x ≤ gt.maxEig (S k ω)} + μ {ω | ∃ k ≤ N, x ≤ gt.maxEig (-S k ω)} :=
        measure_union_le _ _
    _ ≤ ENNReal.ofReal ((D : ℝ) *
          Real.exp (-min (1 / (4 * C)) (1 / 2) * min (x ^ 2 / V) (x / b))) +
        ENNReal.ofReal ((D : ℝ) *
          Real.exp (-min (1 / (4 * C)) (1 / 2) * min (x ^ 2 / V) (x / b))) :=
        add_le_add hpos hneg
    _ = ENNReal.ofReal (2 * (D : ℝ) *
          Real.exp (-min (1 / (4 * C)) (1 / 2) * min (x ^ 2 / V) (x / b))) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1; ring

/-!
### Elementary van der Corput 1st/2nd/3rd-Derivative Oscillatory-Integral Scale Algebra
-/

/-- Mean Value Theorem sublevel diameter bound: if `f' ≥ m > 0` on `(c, d)` and `|f x|, |f y| ≤ M`
on `[c, d]`, then `|x - y| ≤ 2 M / m`. -/
theorem mvt_sublevel_diam_le {f : ℝ → ℝ} {c d m M x y : ℝ}
    (hm : 0 < m) (hM : 0 ≤ M)
    (hcont : ContinuousOn f (Set.Icc c d))
    (hdiff : DifferentiableOn ℝ f (Set.Ioo c d))
    (hderiv : ∀ t ∈ Set.Ioo c d, m ≤ deriv f t)
    (hx : x ∈ Set.Icc c d) (hy : y ∈ Set.Icc c d)
    (hfx : |f x| ≤ M) (hfy : |f y| ≤ M) :
    |x - y| ≤ 2 * M / m := by
  have hstep : ∀ u v : ℝ, u ∈ Set.Icc c d → v ∈ Set.Icc c d → u ≤ v →
      |f u| ≤ M → |f v| ≤ M → v - u ≤ 2 * M / m := by
    intro u v hu hv huv hfu hfv
    rcases eq_or_lt_of_le huv with rfl | hlt
    · simp; positivity
    · have hsub_Icc : Set.Icc u v ⊆ Set.Icc c d := Set.Icc_subset_Icc hu.1 hv.2
      have hsub_Ioo : Set.Ioo u v ⊆ Set.Ioo c d :=
        fun t ht => ⟨lt_of_le_of_lt hu.1 ht.1, lt_of_lt_of_le ht.2 hv.2⟩
      obtain ⟨ξ, hξ, hξ_eq⟩ := exists_deriv_eq_slope f hlt
        (hcont.mono hsub_Icc) (hdiff.mono hsub_Ioo)
      have hξ_ge : m ≤ (f v - f u) / (v - u) := by
        rw [← hξ_eq]
        exact hderiv ξ (hsub_Ioo hξ)
      have hfv_u : f v - f u ≤ 2 * M := by
        have h1 : f v ≤ M := (abs_le.mp hfv).2
        have h2 : -M ≤ f u := (abs_le.mp hfu).1
        linarith
      have hpos : 0 < v - u := sub_pos.mpr hlt
      have hm_mul : m * (v - u) ≤ f v - f u := (le_div_iff₀ hpos).mp hξ_ge
      exact (le_div_iff₀ hm).mpr (by linarith)
  rcases le_total x y with hxy | hyx
  · rw [abs_of_nonpos (sub_nonpos.mpr hxy), neg_sub]
    exact hstep x y hx hy hxy hfx hfy
  · rw [abs_of_nonneg (sub_nonneg.mpr hyx)]
    exact hstep y x hy hx hyx hfy hfx

/-- First-derivative van der Corput integration-by-parts boundary + total-variation bound:
for monotone `|φ'| ≥ b > 0` at endpoints `u_c, u_d ≥ b`, `1/u_d + 1/u_c + |1/u_d - 1/u_c| ≤ 4/b`. -/
theorem vdc_first_deriv_scale {b uc ud : ℝ} (hb : 0 < b) (huc : b ≤ uc) (hud : b ≤ ud) :
    ud⁻¹ + uc⁻¹ + |ud⁻¹ - uc⁻¹| ≤ 4 / b := by
  have huc_pos : 0 < uc := lt_of_lt_of_le hb huc
  have hud_pos : 0 < ud := lt_of_lt_of_le hb hud
  have h1 : uc⁻¹ ≤ b⁻¹ := inv_anti₀ hb huc
  have h2 : ud⁻¹ ≤ b⁻¹ := inv_anti₀ hb hud
  have h3 : |ud⁻¹ - uc⁻¹| ≤ ud⁻¹ + uc⁻¹ := by
    calc |ud⁻¹ - uc⁻¹| ≤ |ud⁻¹| + |uc⁻¹| := abs_sub _ _
      _ = ud⁻¹ + uc⁻¹ := by rw [abs_of_pos (inv_pos.mpr hud_pos), abs_of_pos (inv_pos.mpr huc_pos)]
  have h4 : 4 / b = 4 * b⁻¹ := by ring
  linarith

/-- Second-derivative van der Corput sublevel diameter bound:
if `φ'' ≥ a > 0`, the region `|φ'| ≤ √a` has diameter at most `2 / √a`. -/
theorem vdc_second_deriv_diam {φ' : ℝ → ℝ} {c d a x y : ℝ} (ha : 0 < a)
    (hcont : ContinuousOn φ' (Set.Icc c d))
    (hdiff : DifferentiableOn ℝ φ' (Set.Ioo c d))
    (hderiv : ∀ t ∈ Set.Ioo c d, a ≤ deriv φ' t)
    (hx : x ∈ Set.Icc c d) (hy : y ∈ Set.Icc c d)
    (hfx : |φ' x| ≤ Real.sqrt a) (hfy : |φ' y| ≤ Real.sqrt a) :
    |x - y| ≤ 2 / Real.sqrt a := by
  have h := mvt_sublevel_diam_le ha (Real.sqrt_nonneg a) hcont hdiff hderiv hx hy hfx hfy
  have heq : 2 * Real.sqrt a / a = 2 / Real.sqrt a := by
    have hsq : Real.sqrt a * Real.sqrt a = a := Real.mul_self_sqrt ha.le
    have hsp : Real.sqrt a ≠ 0 := (Real.sqrt_pos.mpr ha).ne'
    field_simp [ha.ne', hsp]
    linarith [hsq]
  linarith

/-- Exact second-derivative van der Corput scale sum `2/√a + 4/√a = 6/√a`. -/
theorem vdc_second_deriv_scale_eq {a : ℝ} :
    2 / Real.sqrt a + 4 / Real.sqrt a = 6 / Real.sqrt a := by ring

/-- Two-wing second-derivative van der Corput scale sum `2/√a + 4/√a + 4/√a = 10/√a`. -/
theorem vdc_second_deriv_two_wings_eq {a : ℝ} :
    2 / Real.sqrt a + 4 / Real.sqrt a + 4 / Real.sqrt a = 10 / Real.sqrt a := by ring

/-- Third-derivative van der Corput sublevel diameter bound:
if `φ''' ≥ a > 0`, the region `|φ''| ≤ a^{2/3}` has diameter at most `2 a^{-1/3}`. -/
theorem vdc_third_deriv_diam {φ'' : ℝ → ℝ} {c d a x y : ℝ} (ha : 0 < a)
    (hcont : ContinuousOn φ'' (Set.Icc c d))
    (hdiff : DifferentiableOn ℝ φ'' (Set.Ioo c d))
    (hderiv : ∀ t ∈ Set.Ioo c d, a ≤ deriv φ'' t)
    (hx : x ∈ Set.Icc c d) (hy : y ∈ Set.Icc c d)
    (hfx : |φ'' x| ≤ a ^ ((2 : ℝ) / 3)) (hfy : |φ'' y| ≤ a ^ ((2 : ℝ) / 3)) :
    |x - y| ≤ 2 * a ^ (-(1 : ℝ) / 3) := by
  have h := mvt_sublevel_diam_le ha (Real.rpow_nonneg ha.le _) hcont hdiff hderiv hx hy hfx hfy
  have heq : 2 * a ^ ((2 : ℝ) / 3) / a = 2 * a ^ (-(1 : ℝ) / 3) := by
    rw [mul_div_assoc, ← Real.rpow_sub_one ha.ne']
    norm_num
  linarith

/-- Exact third-derivative van der Corput scale identity:
`2 a^{-1/3} + 6 / √(a^{2/3}) = 8 a^{-1/3}`. -/
theorem vdc_third_deriv_scale_eq {a : ℝ} (ha : 0 < a) :
    2 * a ^ (-(1 : ℝ) / 3) + 6 / Real.sqrt (a ^ ((2 : ℝ) / 3)) = 8 * a ^ (-(1 : ℝ) / 3) := by
  have hsqrt : Real.sqrt (a ^ ((2 : ℝ) / 3)) = a ^ ((1 : ℝ) / 3) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul ha.le]
    norm_num
  have hdiv : 6 / a ^ ((1 : ℝ) / 3) = 6 * a ^ (-(1 : ℝ) / 3) := by
    rw [div_eq_mul_inv, ← Real.rpow_neg ha.le]
    congr 2; ring
  rw [hsqrt, hdiv]
  ring

/-- Derivatives of the 1D lattice dispersion phase `φ(k) = m k + 2 u cos k`
and the uniform lower bound `max(|φ''(k)|, |φ'''(k)|) ≥ √2 |u|`. -/
theorem vdc_lattice_phase_nondegenerate (m u k : ℝ) :
    HasDerivAt (fun t : ℝ => m * t + 2 * u * Real.cos t) (m - 2 * u * Real.sin k) k ∧
    HasDerivAt (fun t : ℝ => m - 2 * u * Real.sin t) (-2 * u * Real.cos k) k ∧
    HasDerivAt (fun t : ℝ => -2 * u * Real.cos t) (2 * u * Real.sin k) k ∧
    Real.sqrt 2 * |u| ≤ max |-2 * u * Real.cos k| |2 * u * Real.sin k| := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h1 : HasDerivAt (fun t : ℝ => m * t) (m * 1) k := (hasDerivAt_id k).const_mul m
    have h2 : HasDerivAt (fun t : ℝ => 2 * u * Real.cos t) ((2 * u) * (-Real.sin k)) k :=
      (Real.hasDerivAt_cos k).const_mul (2 * u)
    convert h1.add h2 using 1; ring
  · have h1 : HasDerivAt (fun _ : ℝ => m) 0 k := hasDerivAt_const k m
    have h2 : HasDerivAt (fun t : ℝ => 2 * u * Real.sin t) ((2 * u) * Real.cos k) k :=
      (Real.hasDerivAt_sin k).const_mul (2 * u)
    convert h1.sub h2 using 1; ring
  · have h2 : HasDerivAt (fun t : ℝ => (-2 * u) * Real.cos t) ((-2 * u) * (-Real.sin k)) k :=
      (Real.hasDerivAt_cos k).const_mul (-2 * u)
    convert h2 using 1; ring
  · have htrig : Real.sin k ^ 2 + Real.cos k ^ 2 = 1 := Real.sin_sq_add_cos_sq k
    have hmax_sq : (1 / 2 : ℝ) ≤ (max |Real.cos k| |Real.sin k|) ^ 2 := by
      have hc : Real.cos k ^ 2 ≤ (max |Real.cos k| |Real.sin k|) ^ 2 := by
        rw [← sq_abs (Real.cos k)]
        exact pow_le_pow_left₀ (abs_nonneg _) (le_max_left _ _) 2
      have hs : Real.sin k ^ 2 ≤ (max |Real.cos k| |Real.sin k|) ^ 2 := by
        rw [← sq_abs (Real.sin k)]
        exact pow_le_pow_left₀ (abs_nonneg _) (le_max_right _ _) 2
      linarith
    have hmax_ge : Real.sqrt 2 / 2 ≤ max |Real.cos k| |Real.sin k| := by
      have hsqrt_half : Real.sqrt (1 / 2) = Real.sqrt 2 / 2 := by
        rw [Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 1), Real.sqrt_one]
        have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
        have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
        field_simp [hs2]
        linarith
      rw [← hsqrt_half]
      have hnn : 0 ≤ max |Real.cos k| |Real.sin k| := le_trans (abs_nonneg _) (le_max_left _ _)
      rw [← Real.sqrt_sq hnn]
      exact Real.sqrt_le_sqrt hmax_sq
    have h1 : |-2 * u * Real.cos k| = 2 * |u| * |Real.cos k| := by
      rw [abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have h2 : |2 * u * Real.sin k| = 2 * |u| * |Real.sin k| := by
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    rw [h1, h2, ← mul_max_of_nonneg _ _ (by positivity : 0 ≤ 2 * |u|)]
    calc Real.sqrt 2 * |u| = (2 * |u|) * (Real.sqrt 2 / 2) := by ring
      _ ≤ (2 * |u|) * max |Real.cos k| |Real.sin k| :=
          mul_le_mul_of_nonneg_left hmax_ge (by positivity)

/-!
## Section 3: Cayley Transform & Half-Annulus No-Jump Continuity Theorem
-/

/-- Cayley transform mapping the closed upper half-plane `{Im f ≥ 0}` into the closed unit disk
`{‖b‖ ≤ 1} \ {1}`. -/
def cayley (f : ℂ) : ℂ := (f - Complex.I) / (f + Complex.I)

/-- Inverse Cayley transform mapping `ℂ \ {1}` back to the upper half-plane. -/
def invCayley (b : ℂ) : ℂ := Complex.I * (1 + b) / (1 - b)

/-- If `Im f ≥ 0`, then `f + i ≠ 0`. -/
lemma add_I_ne_zero_of_im_nonneg {f : ℂ} (hf : 0 ≤ f.im) : f + Complex.I ≠ 0 := by
  intro h
  have him : (f + Complex.I).im = 0 := by rw [h]; simp
  simp only [Complex.add_im, Complex.I_im] at him
  linarith

/-- On the closed upper half-plane, `‖f - i‖ ≤ ‖f + i‖`. -/
lemma norm_sub_I_le_norm_add_I {f : ℂ} (hf : 0 ≤ f.im) :
    ‖f - Complex.I‖ ≤ ‖f + Complex.I‖ := by
  rw [Complex.norm_def, Complex.norm_def]
  apply Real.sqrt_le_sqrt
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
    Complex.I_re, Complex.I_im, sub_zero, add_zero]
  nlinarith

/-- On the open upper half-plane, `‖f - i‖ < ‖f + i‖`. -/
lemma norm_sub_I_lt_norm_add_I {f : ℂ} (hf : 0 < f.im) :
    ‖f - Complex.I‖ < ‖f + Complex.I‖ := by
  rw [Complex.norm_def, Complex.norm_def]
  apply Real.sqrt_lt_sqrt (Complex.normSq_nonneg _)
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
    Complex.I_re, Complex.I_im, sub_zero, add_zero]
  nlinarith

/-- Boundedness of the Cayley transform: `0 ≤ f.im → ‖cayley f‖ ≤ 1`. -/
theorem norm_cayley_le_one {f : ℂ} (hf : 0 ≤ f.im) : ‖cayley f‖ ≤ 1 := by
  unfold cayley
  rw [norm_div]
  have hden : 0 < ‖f + Complex.I‖ := norm_pos_iff.mpr (add_I_ne_zero_of_im_nonneg hf)
  exact (div_le_one hden).mpr (norm_sub_I_le_norm_add_I hf)

/-- Strict contraction on the open upper half-plane: `0 < f.im → ‖cayley f‖ < 1`. -/
theorem norm_cayley_lt_one {f : ℂ} (hf : 0 < f.im) : ‖cayley f‖ < 1 := by
  unfold cayley
  rw [norm_div]
  have hden : 0 < ‖f + Complex.I‖ := norm_pos_iff.mpr (add_I_ne_zero_of_im_nonneg hf.le)
  exact (div_lt_one hden).mpr (norm_sub_I_lt_norm_add_I hf)

/-- The Cayley transform never hits `1` on the closed upper half-plane. -/
theorem cayley_ne_one {f : ℂ} (hf : 0 ≤ f.im) : cayley f ≠ 1 := by
  unfold cayley
  intro h
  have hne : f + Complex.I ≠ 0 := add_I_ne_zero_of_im_nonneg hf
  have hmul : f - Complex.I = f + Complex.I := by
    have := (div_eq_iff hne).mp h
    simpa using this
  have hI : (2 : ℂ) * Complex.I = 0 := by linear_combination -hmul
  have h2I : (2 : ℂ) * Complex.I ≠ 0 := mul_ne_zero (by norm_num) Complex.I_ne_zero
  exact h2I hI

/-- Exact algebraic identity `1 - cayley f = 2 i / (f + i)`. -/
lemma one_sub_cayley {f : ℂ} (hf : 0 ≤ f.im) :
    1 - cayley f = 2 * Complex.I / (f + Complex.I) := by
  unfold cayley
  have hne : f + Complex.I ≠ 0 := add_I_ne_zero_of_im_nonneg hf
  field_simp [hne]
  ring

/-- Strict separation of `cayley f` from `1` under a norm bound `‖f‖ ≤ M`:
`2 / (M + 1) ≤ ‖1 - cayley f‖`. -/
theorem norm_one_sub_cayley_ge {f : ℂ} {M : ℝ} (hf : 0 ≤ f.im) (hM : ‖f‖ ≤ M) :
    2 / (M + 1) ≤ ‖1 - cayley f‖ := by
  rw [one_sub_cayley hf, norm_div, norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one]
  have hden_pos : 0 < ‖f + Complex.I‖ := norm_pos_iff.mpr (add_I_ne_zero_of_im_nonneg hf)
  have hden_le : ‖f + Complex.I‖ ≤ M + 1 := by
    calc ‖f + Complex.I‖ ≤ ‖f‖ + ‖Complex.I‖ := norm_add_le f Complex.I
      _ = ‖f‖ + 1 := by rw [Complex.norm_I]
      _ ≤ M + 1 := by linarith
  exact div_le_div_of_nonneg_left (by norm_num) hden_pos hden_le

/-- Left inverse identity `invCayley (cayley f) = f` on `{Im f ≥ 0}`. -/
theorem invCayley_cayley {f : ℂ} (hf : 0 ≤ f.im) : invCayley (cayley f) = f := by
  unfold invCayley cayley
  have hne : f + Complex.I ≠ 0 := add_I_ne_zero_of_im_nonneg hf
  have h1 : 1 - (f - Complex.I) / (f + Complex.I) = 2 * Complex.I / (f + Complex.I) :=
    one_sub_cayley hf
  have h2 : 1 + (f - Complex.I) / (f + Complex.I) = 2 * f / (f + Complex.I) := by
    field_simp [hne]; ring
  rw [h1, h2]
  have h2I : (2 : ℂ) * Complex.I ≠ 0 := mul_ne_zero (by norm_num) Complex.I_ne_zero
  field_simp [hne, h2I]

/-- Right inverse identity `cayley (invCayley b) = b` for every `b ≠ 1`. -/
theorem cayley_invCayley {b : ℂ} (hb : b ≠ 1) : cayley (invCayley b) = b := by
  unfold cayley invCayley
  have h1b : 1 - b ≠ 0 := sub_ne_zero.mpr hb.symm
  have hnum : Complex.I * (1 + b) / (1 - b) - Complex.I = 2 * Complex.I * b / (1 - b) := by
    field_simp [h1b]; ring
  have hden : Complex.I * (1 + b) / (1 - b) + Complex.I = 2 * Complex.I / (1 - b) := by
    field_simp [h1b]; ring
  rw [hnum, hden]
  have h2I : (2 : ℂ) * Complex.I ≠ 0 := mul_ne_zero (by norm_num) Complex.I_ne_zero
  field_simp [h1b, h2I]

/-- `invCayley` maps the closed unit disk away from `1` back into `{Im ≥ 0}`. -/
theorem im_invCayley_nonneg {b : ℂ} (hb_norm : ‖b‖ ≤ 1) (hb_ne : b ≠ 1) :
    0 ≤ (invCayley b).im := by
  unfold invCayley
  have h1b : 1 - b ≠ 0 := sub_ne_zero.mpr hb_ne.symm
  have hns_pos : 0 < Complex.normSq (1 - b) := Complex.normSq_pos.mpr h1b
  rw [Complex.div_im, ← sub_div]
  have hnum : (Complex.I * (1 + b)).im * (1 - b).re - (Complex.I * (1 + b)).re * (1 - b).im =
      1 - Complex.normSq b := by
    simp only [Complex.mul_im, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
      Complex.one_re, Complex.one_im, Complex.normSq_apply]
    ring
  rw [hnum]
  have hns_le : Complex.normSq b ≤ 1 := by
    have hsq : ‖b‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg b]
    rwa [Complex.normSq_eq_norm_sq]
  exact div_nonneg (by linarith) hns_pos.le

/-- Continuity of `invCayley` at every `b ≠ 1`. -/
theorem continuousAt_invCayley {b : ℂ} (hb : b ≠ 1) : ContinuousAt invCayley b := by
  unfold invCayley
  refine ContinuousAt.div ?_ ?_ (sub_ne_zero.mpr hb.symm)
  · exact continuousAt_const.mul (continuousAt_const.add continuousAt_id)
  · exact continuousAt_const.sub continuousAt_id

/-- Continuity of `cayley` at every `f` with `0 ≤ f.im`. -/
theorem continuousAt_cayley {f : ℂ} (hf : 0 ≤ f.im) : ContinuousAt cayley f := by
  unfold cayley
  refine ContinuousAt.div ?_ ?_ (add_I_ne_zero_of_im_nonneg hf)
  · exact continuousAt_id.sub continuousAt_const
  · exact continuousAt_id.add continuousAt_const

/-!
### Unconditional Half-Annulus No-Jump Theorem
-/

/-- Exact complex interval integral `∫ v in r..δ, Δ / (v : ℂ) = Δ * log(δ / r)` for `0 < r ≤ δ`. -/
lemma intervalIntegral_const_div_ofReal (Δ : ℂ) {r δ : ℝ} (hr : 0 < r) (hδ : r ≤ δ) :
    (∫ v in r..δ, Δ / (v : ℂ)) = Δ * ((Real.log (δ / r) : ℝ) : ℂ) := by
  have hrewrite : (fun v : ℝ => Δ / (v : ℂ)) = fun v : ℝ => Δ * (((v : ℝ)⁻¹ : ℝ) : ℂ) := by
    funext v
    rw [div_eq_mul_inv, Complex.ofReal_inv]
  rw [hrewrite, intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal,
    integral_inv_of_pos hr (lt_of_lt_of_le hr hδ)]

/-- **Half-Annulus No-Jump Theorem — Unconditional:**
If `b : ℝ → ℂ` has right limit `L_R` and left limit `L_L` at `a`, and the principal-value integral
`∫_r^R (b(a+v) - b(a-v)) / v dv` is uniformly bounded in norm by `C` for all `0 < r < R`, then
`L_R = L_L`. -/
theorem half_annulus_no_jump {b : ℝ → ℂ} {a : ℝ} {L_R L_L : ℂ} {R C : ℝ}
    (hR_pos : 0 < R) (hC : 0 ≤ C)
    (hlimR : Tendsto (fun v : ℝ => b (a + v)) (nhdsWithin 0 (Set.Ioi 0)) (nhds L_R))
    (hlimL : Tendsto (fun v : ℝ => b (a - v)) (nhdsWithin 0 (Set.Ioi 0)) (nhds L_L))
    (hint : ∀ r ∈ Set.Ioo 0 R,
      IntervalIntegrable (fun v : ℝ => (b (a + v) - b (a - v)) / (v : ℂ)) volume r R)
    (hbd : ∀ r ∈ Set.Ioo 0 R,
      ‖∫ v in r..R, (b (a + v) - b (a - v)) / (v : ℂ)‖ ≤ C) :
    L_R = L_L := by
  by_contra hne
  let Δ : ℂ := L_R - L_L
  have hΔ_ne : Δ ≠ 0 := sub_ne_zero.mpr hne
  have hΔ_pos : 0 < ‖Δ‖ := norm_pos_iff.mpr hΔ_ne
  let ε : ℝ := ‖Δ‖ / 2
  have hε_pos : 0 < ε := by dsimp only [ε]; linarith
  have hdiff : Tendsto (fun v : ℝ => b (a + v) - b (a - v))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds Δ) := hlimR.sub hlimL
  rw [Metric.tendsto_nhdsWithin_nhds] at hdiff
  obtain ⟨δ₀, hδ₀_pos, hδ₀_prop⟩ := hdiff ε hε_pos
  let δ : ℝ := min (δ₀ / 2) (R / 2)
  have hδ_pos : 0 < δ := lt_min (by linarith) (by linarith)
  have hδ_lt_δ₀ : δ < δ₀ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hδ_lt_R : δ < R := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  let g : ℝ → ℂ := fun v => (b (a + v) - b (a - v)) / (v : ℂ)
  let C' : ℝ := C + ‖∫ v in δ..R, g v‖
  have hC'_nonneg : 0 ≤ C' := add_nonneg hC (norm_nonneg _)
  let t_exp : ℝ := 2 * C' / ‖Δ‖ + 1
  have ht_pos : 0 < t_exp := by
    have : 0 ≤ 2 * C' / ‖Δ‖ := by positivity
    dsimp only [t_exp]; linarith
  let r : ℝ := δ * Real.exp (-t_exp)
  have hr_pos : 0 < r := mul_pos hδ_pos (Real.exp_pos _)
  have hexp_lt1 : Real.exp (-t_exp) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hr_lt_δ : r < δ := by
    calc r = δ * Real.exp (-t_exp) := rfl
      _ < δ * 1 := mul_lt_mul_of_pos_left hexp_lt1 hδ_pos
      _ = δ := mul_one δ
  have hr_lt_R : r < R := lt_trans hr_lt_δ hδ_lt_R
  have hlog : Real.log (δ / r) = t_exp := by
    have hdiv : δ / r = Real.exp t_exp := by
      dsimp only [r]
      rw [← div_div, div_self hδ_pos.ne', one_div, Real.exp_neg, inv_inv]
    rw [hdiv, Real.log_exp]
  have hint_rR : IntervalIntegrable g volume r R := hint r ⟨hr_pos, hr_lt_R⟩
  have hint_δR : IntervalIntegrable g volume δ R := hint δ ⟨hδ_pos, hδ_lt_R⟩
  have hint_rδ : IntervalIntegrable g volume r δ := by
    refine hint_rR.mono_set ?_
    rw [Set.uIcc_of_le hr_lt_δ.le, Set.uIcc_of_le hr_lt_R.le]
    exact Set.Icc_subset_Icc_right hδ_lt_R.le
  have hsplit := intervalIntegral.integral_add_adjacent_intervals hint_rδ hint_δR
  have hg_rδ_le : ‖∫ v in r..δ, g v‖ ≤ C' := by
    have heq : (∫ v in r..δ, g v) = (∫ v in r..R, g v) - (∫ v in δ..R, g v) := by
      linear_combination hsplit
    rw [heq]
    calc ‖(∫ v in r..R, g v) - (∫ v in δ..R, g v)‖
        ≤ ‖∫ v in r..R, g v‖ + ‖∫ v in δ..R, g v‖ := norm_sub_le _ _
      _ ≤ C + ‖∫ v in δ..R, g v‖ := add_le_add (hbd r ⟨hr_pos, hr_lt_R⟩) (le_refl _)
  have hint_Δ : IntervalIntegrable (fun v : ℝ => Δ / (v : ℂ)) volume r δ := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le hr_lt_δ.le]
    refine continuousOn_const.div Complex.continuous_ofReal.continuousOn ?_
    intro v hv
    exact Complex.ofReal_ne_zero.mpr (lt_of_lt_of_le hr_pos hv.1).ne'
  have hint_rem : IntervalIntegrable (fun v : ℝ => g v - Δ / (v : ℂ)) volume r δ :=
    hint_rδ.sub hint_Δ
  have hint_εinv : IntervalIntegrable (fun v : ℝ => ε * v⁻¹) volume r δ := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le hr_lt_δ.le]
    refine continuousOn_const.mul (continuousOn_inv₀.mono ?_)
    intro v hv
    exact (lt_of_lt_of_le hr_pos hv.1).ne'
  have hrem_pt : ∀ v ∈ Set.Icc r δ, ‖g v - Δ / (v : ℂ)‖ ≤ ε * v⁻¹ := by
    intro v hv
    have hv_pos : 0 < v := lt_of_lt_of_le hr_pos hv.1
    have hv_lt : v < δ₀ := lt_of_le_of_lt hv.2 hδ_lt_δ₀
    have hclose : dist (b (a + v) - b (a - v)) Δ < ε := by
      refine hδ₀_prop hv_pos ?_
      rw [Real.dist_eq, sub_zero, abs_of_pos hv_pos]
      exact hv_lt
    have hnorm_close : ‖(b (a + v) - b (a - v)) - Δ‖ ≤ ε := by
      rw [← dist_eq_norm]; exact hclose.le
    have hsub : g v - Δ / (v : ℂ) = ((b (a + v) - b (a - v)) - Δ) / (v : ℂ) := by
      dsimp only [g]; rw [← sub_div]
    rw [hsub, norm_div, Complex.norm_real, Real.norm_of_nonneg hv_pos.le, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right hnorm_close (inv_nonneg.mpr hv_pos.le)
  have hrem_int : ‖∫ v in r..δ, (g v - Δ / (v : ℂ))‖ ≤ ε * Real.log (δ / r) := by
    calc ‖∫ v in r..δ, (g v - Δ / (v : ℂ))‖
        ≤ ∫ v in r..δ, ‖g v - Δ / (v : ℂ)‖ :=
          intervalIntegral.norm_integral_le_integral_norm hr_lt_δ.le
      _ ≤ ∫ v in r..δ, ε * v⁻¹ :=
          intervalIntegral.integral_mono_on hr_lt_δ.le hint_rem.norm hint_εinv hrem_pt
      _ = ε * ∫ v in r..δ, v⁻¹ := intervalIntegral.integral_const_mul _ _
      _ = ε * Real.log (δ / r) := by rw [integral_inv_of_pos hr_pos hδ_pos]
  have hmain_eq : (∫ v in r..δ, (g v - Δ / (v : ℂ))) =
      (∫ v in r..δ, g v) - Δ * ((Real.log (δ / r) : ℝ) : ℂ) := by
    rw [intervalIntegral.integral_sub hint_rδ hint_Δ,
      intervalIntegral_const_div_ofReal Δ hr_pos hr_lt_δ.le]
  have hlog_pos : 0 < Real.log (δ / r) := by rw [hlog]; exact ht_pos
  have htri : ‖Δ‖ * Real.log (δ / r) ≤ ‖∫ v in r..δ, g v‖ + ‖∫ v in r..δ, (g v - Δ / (v : ℂ))‖ := by
    have hnorm_prod : ‖Δ * ((Real.log (δ / r) : ℝ) : ℂ)‖ = ‖Δ‖ * Real.log (δ / r) := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hlog_pos.le]
    rw [← hnorm_prod, hmain_eq]
    have hdecomp : Δ * ((Real.log (δ / r) : ℝ) : ℂ) =
        (∫ v in r..δ, g v) - ((∫ v in r..δ, g v) - Δ * ((Real.log (δ / r) : ℝ) : ℂ)) := by ring
    conv_lhs => rw [hdecomp]
    exact norm_sub_le _ _
  have hineq : (‖Δ‖ / 2) * t_exp ≤ C' := by
    have h1 : ‖Δ‖ * t_exp ≤ C' + (‖Δ‖ / 2) * t_exp := by
      have := le_trans htri (add_le_add hg_rδ_le hrem_int)
      rw [hlog] at this
      dsimp only [ε] at this
      linarith
    linarith
  have hcontra : (‖Δ‖ / 2) * t_exp = C' + ‖Δ‖ / 2 := by
    dsimp only [t_exp]
    field_simp [hΔ_pos.ne']
  linarith

/-- Structure packaging the half-annulus Cauchy principal-value bound at an interior point `a`
(where `C = 2 π` comes from Cauchy's theorem on the upper half-annulus). -/
structure HalfAnnulusCauchyBound (b : ℝ → ℂ) (a : ℝ) where
  R : ℝ
  C : ℝ
  R_pos : 0 < R
  C_nonneg : 0 ≤ C
  integrable : ∀ r ∈ Set.Ioo 0 R,
    IntervalIntegrable (fun v : ℝ => (b (a + v) - b (a - v)) / (v : ℂ)) volume r R
  bound : ∀ r ∈ Set.Ioo 0 R,
    ‖∫ v in r..R, (b (a + v) - b (a - v)) / (v : ℂ)‖ ≤ C

/-- Corollary: `HalfAnnulusCauchyBound` forces the left and right limits of `b` at `a` to agree. -/
theorem HalfAnnulusCauchyBound.left_eq_right {b : ℝ → ℂ} {a : ℝ} {L_R L_L : ℂ}
    (h : HalfAnnulusCauchyBound b a)
    (hlimR : Tendsto (fun v : ℝ => b (a + v)) (nhdsWithin 0 (Set.Ioi 0)) (nhds L_R))
    (hlimL : Tendsto (fun v : ℝ => b (a - v)) (nhdsWithin 0 (Set.Ioi 0)) (nhds L_L)) :
    L_R = L_L :=
  half_annulus_no_jump h.R_pos h.C_nonneg hlimR hlimL h.integrable h.bound

/-!
### Regulated Functions, One-Sided Limits, Continuity & Polarization
-/

/-- A complex function is locally step-constant on `I` if at every `a ∈ I` it is constant on small
one-sided neighborhoods `(a, a + δ)` and `(a - δ, a)`. -/
def IsStepFunctionOn (g : ℝ → ℂ) (I : Set ℝ) : Prop :=
  ∀ a ∈ I, ∃ δ > 0, ∃ cL cR : ℂ,
    (∀ v ∈ Set.Ioo 0 δ, g (a + v) = cR) ∧ (∀ v ∈ Set.Ioo 0 δ, g (a - v) = cL)

/-- A complex function is regulated on `I` if it is uniformly approximable on `I` by step functions.
-/
def IsRegulatedOn (b : ℝ → ℂ) (I : Set ℝ) : Prop :=
  ∀ ε > 0, ∃ g : ℝ → ℂ, IsStepFunctionOn g I ∧ ∀ E ∈ I, ‖b E - g E‖ ≤ ε

/-- Unconditional completeness theorem: every regulated function on an open set `I ⊆ ℝ` has both
right and left limits at every point `a ∈ I`. -/
theorem regulated_has_one_sided_limits {b : ℝ → ℂ} {I : Set ℝ}
    (hI : IsOpen I) (hreg : IsRegulatedOn b I) {a : ℝ} (ha : a ∈ I) :
    (∃ L_R : ℂ, Tendsto (fun v : ℝ => b (a + v)) (nhdsWithin 0 (Set.Ioi 0)) (nhds L_R)) ∧
    (∃ L_L : ℂ, Tendsto (fun v : ℝ => b (a - v)) (nhdsWithin 0 (Set.Ioi 0)) (nhds L_L)) := by
  have hnebot : (nhdsWithin (0 : ℝ) (Set.Ioi 0)).NeBot := nhdsWithin_Ioi_neBot (le_refl 0)
  obtain ⟨rI, hrI_pos, hrI_sub⟩ := Metric.isOpen_iff.mp hI a ha
  -- Helper for both signs s ∈ {1, -1}
  have hside : ∀ (s : ℝ), |s| = 1 →
      (∀ g, IsStepFunctionOn g I → ∃ δ > 0, ∃ c : ℂ, ∀ v ∈ Set.Ioo 0 δ, g (a + s * v) = c) →
      ∃ L : ℂ, Tendsto (fun v : ℝ => b (a + s * v)) (nhdsWithin 0 (Set.Ioi 0)) (nhds L) := by
    intro s hs hstep_s
    let F : Filter ℂ := Filter.map (fun v : ℝ => b (a + s * v)) (nhdsWithin 0 (Set.Ioi 0))
    have hF_cauchy : Cauchy F := by
      rw [Metric.cauchy_iff]
      refine ⟨hnebot.map _, ?_⟩
      intro ε hε
      obtain ⟨g, hg_step, hg_approx⟩ := hreg (ε / 4) (by linarith)
      obtain ⟨δ, hδ_pos, c, hc⟩ := hstep_s g hg_step
      let δ' : ℝ := min δ rI
      have hδ'_pos : 0 < δ' := lt_min hδ_pos hrI_pos
      refine ⟨(fun v : ℝ => b (a + s * v)) '' Set.Ioo 0 δ', ?_, ?_⟩
      · rw [Filter.mem_map]
        have hmem : Set.Ioo 0 δ' ∈ nhdsWithin (0 : ℝ) (Set.Ioi 0) :=
          Ioo_mem_nhdsGT hδ'_pos
        exact Filter.mem_of_superset hmem (Set.subset_preimage_image _ _)
      · intro z₁ hz₁ z₂ hz₂
        rcases hz₁ with ⟨v₁, hv₁, rfl⟩
        rcases hz₂ with ⟨v₂, hv₂, rfl⟩
        have hv₁_I : a + s * v₁ ∈ I := by
          apply hrI_sub
          rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_mul, hs, one_mul,
            abs_of_pos hv₁.1]
          exact lt_of_lt_of_le hv₁.2 (min_le_right _ _)
        have hv₂_I : a + s * v₂ ∈ I := by
          apply hrI_sub
          rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_mul, hs, one_mul,
            abs_of_pos hv₂.1]
          exact lt_of_lt_of_le hv₂.2 (min_le_right _ _)
        have hv₁_g : g (a + s * v₁) = c := hc v₁ ⟨hv₁.1, lt_of_lt_of_le hv₁.2 (min_le_left _ _)⟩
        have hv₂_g : g (a + s * v₂) = c := hc v₂ ⟨hv₂.1, lt_of_lt_of_le hv₂.2 (min_le_left _ _)⟩
        have h1 : ‖b (a + s * v₁) - c‖ ≤ ε / 4 := by rw [← hv₁_g]; exact hg_approx _ hv₁_I
        have h2 : ‖b (a + s * v₂) - c‖ ≤ ε / 4 := by rw [← hv₂_g]; exact hg_approx _ hv₂_I
        rw [dist_eq_norm]
        calc ‖b (a + s * v₁) - b (a + s * v₂)‖
            = ‖(b (a + s * v₁) - c) - (b (a + s * v₂) - c)‖ := by congr 1; ring
          _ ≤ ‖b (a + s * v₁) - c‖ + ‖b (a + s * v₂) - c‖ := norm_sub_le _ _
          _ ≤ ε / 4 + ε / 4 := add_le_add h1 h2
          _ < ε := by linarith
    obtain ⟨L, hL⟩ := CompleteSpace.complete hF_cauchy
    exact ⟨L, hL⟩
  constructor
  · obtain ⟨L_R, hR⟩ := hside 1 (by norm_num) (by
      intro g hg
      obtain ⟨δ, hδ, _, cR, hR, _⟩ := hg a ha
      exact ⟨δ, hδ, cR, fun v hv => by simpa using hR v hv⟩)
    exact ⟨L_R, by simpa using hR⟩
  · obtain ⟨L_L, hL⟩ := hside (-1) (by norm_num) (by
      intro g hg
      obtain ⟨δ, hδ, cL, _, _, hL⟩ := hg a ha
      refine ⟨δ, hδ, cL, fun v hv => ?_⟩
      simpa [sub_eq_add_neg] using hL v hv)
    refine ⟨L_L, ?_⟩
    convert hL using 1
    funext v; congr 1; ring

/-- Equal one-sided limits at `a` equal to `b a` imply `ContinuousAt b a`. -/
theorem continuousAt_of_left_right_limit_eq {b : ℝ → ℂ} {a : ℝ}
    (hlimR : Tendsto (fun v : ℝ => b (a + v)) (nhdsWithin 0 (Set.Ioi 0)) (nhds (b a)))
    (hlimL : Tendsto (fun v : ℝ => b (a - v)) (nhdsWithin 0 (Set.Ioi 0)) (nhds (b a))) :
    ContinuousAt b a := by
  rw [Metric.continuousAt_iff]
  intro ε hε
  rw [Metric.tendsto_nhdsWithin_nhds] at hlimR hlimL
  obtain ⟨δ₁, hδ₁, hR⟩ := hlimR ε hε
  obtain ⟨δ₂, hδ₂, hL⟩ := hlimL ε hε
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, ?_⟩
  intro x hx
  rcases lt_trichotomy x a with hlt | rfl | hgt
  · have hv : 0 < a - x := sub_pos.mpr hlt
    have hv_lt : a - x < δ₂ := by
      rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hlt), neg_sub] at hx
      exact lt_of_lt_of_le hx (min_le_right _ _)
    have h := hL hv (by rw [Real.dist_eq, sub_zero, abs_of_pos hv]; exact hv_lt)
    simpa [sub_sub_cancel] using h
  · simpa using hε
  · have hv : 0 < x - a := sub_pos.mpr hgt
    have hv_lt : x - a < δ₁ := by
      rw [Real.dist_eq, abs_of_pos hv] at hx
      exact lt_of_lt_of_le hx (min_le_left _ _)
    have h := hR hv (by rw [Real.dist_eq, sub_zero, abs_of_pos hv]; exact hv_lt)
    simpa [add_sub_cancel] using h

/-- **Regulated + Half-Annulus No-Jump ⇒ `ContinuousOn`**:
If `b : ℝ → ℂ` has right limit `L_R a` and left limit `L_L a` at every `a ∈ I`, obeys the
half-annulus Cauchy bound at every `a ∈ I`, and agrees with the right limit (`b a = L_R a`) on `I`,
then `L_R = L_L` on `I` and `ContinuousOn b I`. -/
theorem continuousOn_of_limits_and_no_jump {b : ℝ → ℂ} {I : Set ℝ}
    (L_R L_L : ℝ → ℂ)
    (hlimR : ∀ a ∈ I, Tendsto (fun v : ℝ => b (a + v)) (nhdsWithin 0 (Set.Ioi 0)) (nhds (L_R a)))
    (hlimL : ∀ a ∈ I, Tendsto (fun v : ℝ => b (a - v)) (nhdsWithin 0 (Set.Ioi 0)) (nhds (L_L a)))
    (hrep : ∀ a ∈ I, b a = L_R a)
    (hcauchy : ∀ a ∈ I, HalfAnnulusCauchyBound b a) :
    (∀ a ∈ I, L_R a = L_L a) ∧ ContinuousOn b I := by
  have heq : ∀ a ∈ I, L_R a = L_L a := fun a ha =>
    (hcauchy a ha).left_eq_right (hlimR a ha) (hlimL a ha)
  refine ⟨heq, ?_⟩
  intro a ha
  refine (continuousAt_of_left_right_limit_eq ?_ ?_).continuousWithinAt
  · rw [hrep a ha]; exact hlimR a ha
  · rw [hrep a ha, heq a ha]; exact hlimL a ha

/-- **Inverse Cayley Continuity Transfer:**
If `f : ℝ → ℂ` takes values in `{Im ≥ 0}` on `I` and its Cayley transform `cayley ∘ f` is
continuous on `I`, then `f` itself is continuous on `I` (and stays uniformly separated from `1`
under any local norm bound `‖f‖ ≤ M`). -/
theorem continuousOn_of_cayley_continuousOn {f : ℝ → ℂ} {I : Set ℝ}
    (him : ∀ E ∈ I, 0 ≤ (f E).im)
    (hcont : ContinuousOn (fun E => cayley (f E)) I) :
    ContinuousOn f I := by
  have hcomp : ContinuousOn (fun E => invCayley (cayley (f E))) I := by
    intro E hE
    exact ContinuousAt.comp_continuousWithinAt (g := invCayley) (f := fun E => cayley (f E))
      (continuousAt_invCayley (cayley_ne_one (him E hE))) (hcont E hE)
  exact hcomp.congr (fun E hE => (invCayley_cayley (him E hE)).symm)

/-- **Full Scalar Green Continuity Pipeline:**
Given `f : ℝ → ℂ` with `0 ≤ (f E).im` on open `I`, whose Cayley transform `b = cayley ∘ f`
is regulated on `I`, agrees with its right limits on `I`, and obeys the half-annulus Cauchy bound
at every `a ∈ I`, we deduce unconditionally `ContinuousOn f I`. -/
theorem scalar_green_continuousOn_of_regulated_no_jump {f : ℝ → ℂ} {I : Set ℝ}
    (hI : IsOpen I) (him : ∀ E ∈ I, 0 ≤ (f E).im)
    (hreg : IsRegulatedOn (fun E => cayley (f E)) I)
    (hrep : ∀ a ∈ I, ∀ L : ℂ,
      Tendsto (fun v : ℝ => cayley (f (a + v))) (nhdsWithin 0 (Set.Ioi 0)) (nhds L) →
      cayley (f a) = L)
    (hcauchy : ∀ a ∈ I, HalfAnnulusCauchyBound (fun E => cayley (f E)) a) :
    ContinuousOn f I := by
  have hb_cont : ContinuousOn (fun E => cayley (f E)) I := by
    intro a ha
    obtain ⟨⟨L_R, hlimR⟩, ⟨L_L, hlimL⟩⟩ := regulated_has_one_sided_limits hI hreg ha
    have heq : L_R = L_L := (hcauchy a ha).left_eq_right hlimR hlimL
    have hba : cayley (f a) = L_R := hrep a ha L_R hlimR
    refine (continuousAt_of_left_right_limit_eq ?_ ?_).continuousWithinAt
    · rwa [hba]
    · rwa [hba, heq]
  exact continuousOn_of_cayley_continuousOn him hb_cont

/-- Complex-symmetric polarization continuity:
if `F_{xy} = (1/2) (F_{x+y,x+y} - F_{xx} - F_{yy})` and the three diagonal quadratic forms are
continuous on `I`, then `F_{xy}` is continuous on `I`. -/
theorem green_polarization_continuousOn {F_xy F_xx F_yy F_sum : ℝ → ℂ} {I : Set ℝ}
    (hpol : ∀ E ∈ I, F_xy E = (1 / 2 : ℂ) * (F_sum E - F_xx E - F_yy E))
    (hxx : ContinuousOn F_xx I) (hyy : ContinuousOn F_yy I) (hsum : ContinuousOn F_sum I) :
    ContinuousOn F_xy I := by
  have hcomb : ContinuousOn (fun E => (1 / 2 : ℂ) * (F_sum E - F_xx E - F_yy E)) I :=
    continuousOn_const.mul ((hsum.sub hxx).sub hyy)
  exact hcomb.congr hpol

/-- General four-term Hermitian polarization identity preserving `ContinuousOn`. -/
theorem green_polarization_four_term_continuousOn {F_xy q1 q2 q3 q4 : ℝ → ℂ} {I : Set ℝ}
    (hpol : ∀ E ∈ I, F_xy E = (1 / 4 : ℂ) * (q1 E - q2 E - Complex.I * q3 E + Complex.I * q4 E))
    (h1 : ContinuousOn q1 I) (h2 : ContinuousOn q2 I)
    (h3 : ContinuousOn q3 I) (h4 : ContinuousOn q4 I) :
    ContinuousOn F_xy I := by
  have hcomb : ContinuousOn
      (fun E => (1 / 4 : ℂ) * (q1 E - q2 E - Complex.I * q3 E + Complex.I * q4 E)) I :=
    continuousOn_const.mul (((h1.sub h2).sub (continuousOn_const.mul h3)).add
      (continuousOn_const.mul h4))
  exact hcomb.congr hpol

/-!
## Section 4: Strengthened Spatial Decay & Sub-Exponential Time Decay
-/

/-- Desintegration step: if `∫⁻_{D_0} condProb = μ(D_0 ∩ B)` and `condProb > 1/4` on `D_0`, then
`(1/4) μ(D_0) ≤ μ(D_0 ∩ B)`. -/
lemma quarter_mul_le_of_condProb_gt_quarter {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (B : Set Ω) (condProb : Ω → ℝ)
    (hmeas : MeasurableSet {ω | (1 / 4 : ℝ) < condProb ω})
    (hdesint : ∫⁻ ω in {ω | (1 / 4 : ℝ) < condProb ω}, ENNReal.ofReal (condProb ω) ∂μ =
      μ ({ω | (1 / 4 : ℝ) < condProb ω} ∩ B)) :
    ENNReal.ofReal (1 / 4) * μ {ω | (1 / 4 : ℝ) < condProb ω} ≤
      μ ({ω | (1 / 4 : ℝ) < condProb ω} ∩ B) := by
  rw [← hdesint, ← setLIntegral_const]
  refine setLIntegral_mono_ae' hmeas (Filter.Eventually.of_forall ?_)
  intro ω hω
  exact ENNReal.ofReal_le_ofReal (le_of_lt hω)

/-- **Conditional-Probability Spatial-Decay Boost:**
From `Pr(D_0 ∩ B_{x,n}) ≤ p'_n Pr(D_0) + C exp(-c n^ζ)` with `0 ≤ p'_n ≤ 1/8` applied to
`D_0 = {Pr(B_{x,n} | H) > 1/4}`, we deduce `Pr(D_0) ≤ 8 C exp(-c n^ζ)`. -/
theorem spatial_decay_conditioning_boost {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (D0 B : Set Ω) {p' C c ζ : ℝ} {n : ℕ}
    (hp0 : 0 ≤ p') (hp8 : p' ≤ 1 / 8) (hC : 0 ≤ C)
    (hlow : ENNReal.ofReal (1 / 4) * μ D0 ≤ μ (D0 ∩ B))
    (h14 : μ (D0 ∩ B) ≤ ENNReal.ofReal p' * μ D0 + ENNReal.ofReal (C * Real.exp (-c * (n : ℝ) ^ ζ))) :
    μ D0 ≤ ENNReal.ofReal (8 * C * Real.exp (-c * (n : ℝ) ^ ζ)) := by
  have hcomb : ENNReal.ofReal (1 / 4) * μ D0 ≤
      ENNReal.ofReal p' * μ D0 + ENNReal.ofReal (C * Real.exp (-c * (n : ℝ) ^ ζ)) :=
    le_trans hlow h14
  have hD0_fin : μ D0 ≠ ⊤ := measure_ne_top μ D0
  have hrhs_fin : ENNReal.ofReal p' * μ D0 + ENNReal.ofReal (C * Real.exp (-c * (n : ℝ) ^ ζ)) ≠ ⊤ :=
    ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top hD0_fin, ENNReal.ofReal_ne_top⟩
  have hreal := ENNReal.toReal_mono hrhs_fin hcomb
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 4),
    ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hD0_fin) ENNReal.ofReal_ne_top,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal hp0,
    ENNReal.toReal_ofReal (mul_nonneg hC (Real.exp_pos _).le)] at hreal
  have hD0_nn : 0 ≤ (μ D0).toReal := ENNReal.toReal_nonneg
  have hbound : (μ D0).toReal ≤ 8 * C * Real.exp (-c * (n : ℝ) ^ ζ) := by nlinarith
  rw [← ENNReal.ofReal_toReal hD0_fin]
  exact ENNReal.ofReal_le_ofReal hbound

/-- Least positive integer path length `d_x(ω) = min {n ≥ 1 : Pr(B_{x,n} | H)(ω) ≤ 1/4}`.
-/
def leastPathLength {Ω : Type*} (condProb : ℕ → Ω → ℝ)
    (hex : ∀ ω, ∃ n, 1 ≤ n ∧ condProb n ω ≤ 1 / 4) (ω : Ω) : ℕ :=
  open Classical in Nat.find (hex ω)

lemma leastPathLength_spec {Ω : Type*} (condProb : ℕ → Ω → ℝ)
    (hex : ∀ ω, ∃ n, 1 ≤ n ∧ condProb n ω ≤ 1 / 4) (ω : Ω) :
    1 ≤ leastPathLength condProb hex ω ∧ condProb (leastPathLength condProb hex ω) ω ≤ 1 / 4 := by
  classical
  unfold leastPathLength
  exact Nat.find_spec (hex ω)

lemma leastPathLength_gt_imp {Ω : Type*} (condProb : ℕ → Ω → ℝ)
    (hex : ∀ ω, ∃ n, 1 ≤ n ∧ condProb n ω ≤ 1 / 4) {n : ℕ} (hn : 1 ≤ n) {ω : Ω}
    (hgt : n < leastPathLength condProb hex ω) :
    (1 / 4 : ℝ) < condProb n ω := by
  classical
  unfold leastPathLength at hgt
  have hnot := Nat.find_min (hex ω) hgt
  push Not at hnot
  exact hnot hn

/-- Tail bound `Pr(d_x > n) ≤ 8 C exp(-c n^ζ)` for all `n ≥ max 1 n_0`. -/
theorem spatial_path_length_tail_bound {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (B : ℕ → Set Ω) (condProb : ℕ → Ω → ℝ)
    (hex : ∀ ω, ∃ n, 1 ≤ n ∧ condProb n ω ≤ 1 / 4)
    {p' : ℕ → ℝ} {C c ζ : ℝ} {n0 : ℕ}
    (hC : 0 ≤ C)
    (hp : ∀ n ≥ n0, 0 ≤ p' n ∧ p' n ≤ 1 / 8)
    (hmeas : ∀ n ≥ 1, MeasurableSet {ω | (1 / 4 : ℝ) < condProb n ω})
    (hdesint : ∀ n ≥ 1,
      ∫⁻ ω in {ω | (1 / 4 : ℝ) < condProb n ω}, ENNReal.ofReal (condProb n ω) ∂μ =
        μ ({ω | (1 / 4 : ℝ) < condProb n ω} ∩ B n))
    (h14 : ∀ n ≥ n0,
      μ ({ω | (1 / 4 : ℝ) < condProb n ω} ∩ B n) ≤
        ENNReal.ofReal (p' n) * μ {ω | (1 / 4 : ℝ) < condProb n ω} +
          ENNReal.ofReal (C * Real.exp (-c * (n : ℝ) ^ ζ)))
    {n : ℕ} (hn1 : 1 ≤ n) (hn0 : n0 ≤ n) :
    μ {ω | n < leastPathLength condProb hex ω} ≤
      ENNReal.ofReal (8 * C * Real.exp (-c * (n : ℝ) ^ ζ)) := by
  have hsub : {ω | n < leastPathLength condProb hex ω} ⊆ {ω | (1 / 4 : ℝ) < condProb n ω} :=
    fun _ hω => leastPathLength_gt_imp condProb hex hn1 hω
  refine le_trans (measure_mono hsub) ?_
  exact spatial_decay_conditioning_boost μ _ (B n) (hp n hn0).1 (hp n hn0).2 hC
    (quarter_mul_le_of_condProb_gt_quarter μ (B n) (condProb n) (hmeas n hn1) (hdesint n hn1))
    (h14 n hn0)

/-- Pair-coupling auxiliary witness existence:
if the conditional probabilities of the two bad events `B_x, B_y` are each at most `1/4`, then
their simultaneous complement has probability at least `1/2 > 0`, so a joint good witness exists. -/
theorem pair_auxiliary_witness_exists {Ξ : Type*} [MeasurableSpace Ξ] (ν : Measure Ξ)
    [IsProbabilityMeasure ν] {Bx By : Set Ξ}
    (hBx : ν Bx ≤ ENNReal.ofReal (1 / 4)) (hBy : ν By ≤ ENNReal.ofReal (1 / 4)) :
    ∃ ξ : Ξ, ξ ∉ Bx ∧ ξ ∉ By := by
  have hunion : ν (Bx ∪ By) ≤ ENNReal.ofReal (1 / 2) := by
    calc ν (Bx ∪ By) ≤ ν Bx + ν By := measure_union_le Bx By
      _ ≤ ENNReal.ofReal (1 / 4) + ENNReal.ofReal (1 / 4) := add_le_add hBx hBy
      _ = ENNReal.ofReal (1 / 2) := by
          rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num
  have hlt1 : ν (Bx ∪ By) < ν Set.univ := by
    rw [measure_univ]
    refine lt_of_le_of_lt hunion ?_
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_lt_ofReal_iff (by norm_num) |>.mpr (by norm_num)
  have hne : Bx ∪ By ≠ Set.univ := by
    intro h; rw [h] at hlt1; exact lt_irrefl _ hlt1
  have hcomp_nonempty : (Bx ∪ By)ᶜ.Nonempty := Set.nonempty_compl.mpr hne
  rcases hcomp_nonempty with ⟨ξ, hξ⟩
  rw [Set.mem_compl_iff, Set.mem_union] at hξ
  push Not at hξ
  exact ⟨ξ, hξ.1, hξ.2⟩

/-- Deterministic long-range endpoint separation:
if `dist x y > 4(d_x + d_y + 1)` and active endpoints satisfy `dist a x ≤ 2 d_x`,
`dist b y ≤ 2 d_y`, then `1 + dist a b ≥ (1/2)(1 + dist x y)`. -/
theorem spatial_long_range_sep {α : Type*} [PseudoMetricSpace α] {x y a b : α} {dx dy : ℕ}
    (hax : dist a x ≤ 2 * (dx : ℝ)) (hby : dist b y ≤ 2 * (dy : ℝ))
    (hfar : 4 * ((dx : ℝ) + (dy : ℝ) + 1) < dist x y) :
    (1 / 2 : ℝ) * (1 + dist x y) ≤ 1 + dist a b := by
  have htri : dist x y ≤ dist x a + dist a b + dist b y := by
    calc dist x y ≤ dist x b + dist b y := dist_triangle x b y
      _ ≤ (dist x a + dist a b) + dist b y := add_le_add (dist_triangle x a b) (le_refl _)
  rw [dist_comm x a] at htri
  linarith

/-- Long-range polynomial decay transfer: `(1 + dist a b)^{-β} ≤ 2^β (1 + dist x y)^{-β}`. -/
theorem spatial_long_range_power {α : Type*} [PseudoMetricSpace α] {x y a b : α} {dx dy : ℕ}
    {β : ℝ} (hβ : 0 < β) (hax : dist a x ≤ 2 * (dx : ℝ)) (hby : dist b y ≤ 2 * (dy : ℝ))
    (hfar : 4 * ((dx : ℝ) + (dy : ℝ) + 1) < dist x y) :
    (1 + dist a b) ^ (-β) ≤ (2 : ℝ) ^ β * (1 + dist x y) ^ (-β) := by
  have hsep := spatial_long_range_sep hax hby hfar
  have hpos_xy : 0 < 1 + dist x y := by linarith [dist_nonneg (x := x) (y := y)]
  have hpos_half : 0 < (1 / 2 : ℝ) * (1 + dist x y) := by positivity
  have hpow : (1 + dist a b) ^ (-β) ≤ ((1 / 2 : ℝ) * (1 + dist x y)) ^ (-β) :=
    Real.rpow_le_rpow_of_nonpos hpos_half hsep (neg_nonpos.mpr hβ.le)
  have hsplit : ((1 / 2 : ℝ) * (1 + dist x y)) ^ (-β) = (2 : ℝ) ^ β * (1 + dist x y) ^ (-β) := by
    rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 1 / 2) hpos_xy.le, one_div,
      Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), inv_inv]
  linarith

/-- Elementary induction bound `5 + 4 n ≤ 10^n` for all integers `n ≥ 1`. -/
lemma five_add_four_mul_le_ten_pow {n : ℕ} (hn : 1 ≤ n) :
    (5 : ℝ) + 4 * (n : ℝ) ≤ (10 : ℝ) ^ n := by
  induction n with
  | zero => omega
  | succ k ih =>
    rcases k with _ | m
    · norm_num
    · have hm : 1 ≤ m + 1 := Nat.succ_le_succ (Nat.zero_le m)
      have hih := ih hm
      have hpow_ge : (1 : ℝ) ≤ (10 : ℝ) ^ (m + 1) := one_le_pow₀ (by norm_num)
      push_cast at hih ⊢
      rw [pow_succ]
      linarith

/-- **Unified Spatial Pair-Coupling Bound:**
Combines long-range endpoint separation (`dist x y > 4(d_x + d_y + 1)`) and short-range
absorption (`dist x y ≤ 4(d_x + d_y + 1)`) into the single multiplicative bound
`val ≤ (C_2 · 10^β)^{d_x} · (C_2 · 10^β)^{d_y} · (1 + dist x y)^{-β}`. -/
theorem spatial_pair_coupling_bound {α : Type*} [PseudoMetricSpace α] {x y : α} {dx dy : ℕ}
    {β C2 val : ℝ} (hdx : 1 ≤ dx) (hdy : 1 ≤ dy) (hβ : 0 < β) (hC2 : 1 ≤ C2)
    (hlong : 4 * ((dx : ℝ) + (dy : ℝ) + 1) < dist x y →
      ∃ a b : α, dist a x ≤ 2 * (dx : ℝ) ∧ dist b y ≤ 2 * (dy : ℝ) ∧
        val ≤ C2 ^ (dx + dy) * (1 + dist a b) ^ (-β))
    (hshort : dist x y ≤ 4 * ((dx : ℝ) + (dy : ℝ) + 1) → val ≤ C2 ^ (dx + dy)) :
    val ≤ (C2 * (10 : ℝ) ^ β) ^ dx * (C2 * (10 : ℝ) ^ β) ^ dy * (1 + dist x y) ^ (-β) := by
  have hC2_pos : 0 < C2 := by linarith
  have h10β_ge1 : (1 : ℝ) ≤ (10 : ℝ) ^ β := Real.one_le_rpow (by norm_num) hβ.le
  have hpos_xy : 0 < 1 + dist x y := by linarith [dist_nonneg (x := x) (y := y)]
  have hsum_ge1 : 1 ≤ dx + dy := by omega
  have hprod_eq : (C2 * (10 : ℝ) ^ β) ^ dx * (C2 * (10 : ℝ) ^ β) ^ dy =
      C2 ^ (dx + dy) * ((10 : ℝ) ^ β) ^ (dx + dy) := by
    rw [mul_pow, mul_pow, pow_add, pow_add]; ring
  rw [hprod_eq]
  by_cases hfar : 4 * ((dx : ℝ) + (dy : ℝ) + 1) < dist x y
  · obtain ⟨a, b, hax, hby, hval⟩ := hlong hfar
    have hpow := spatial_long_range_power hβ hax hby hfar
    have h2le10 : (2 : ℝ) ^ β ≤ (10 : ℝ) ^ β := Real.rpow_le_rpow (by norm_num) (by norm_num) hβ.le
    have h10lepow : (10 : ℝ) ^ β ≤ ((10 : ℝ) ^ β) ^ (dx + dy) := by
      calc (10 : ℝ) ^ β = ((10 : ℝ) ^ β) ^ 1 := (pow_one _).symm
        _ ≤ ((10 : ℝ) ^ β) ^ (dx + dy) := pow_le_pow_right₀ h10β_ge1 hsum_ge1
    have h2lepow : (2 : ℝ) ^ β ≤ ((10 : ℝ) ^ β) ^ (dx + dy) := le_trans h2le10 h10lepow
    have hC2pow_nn : 0 ≤ C2 ^ (dx + dy) := pow_nonneg hC2_pos.le _
    have hxy_nn : 0 ≤ (1 + dist x y) ^ (-β) := Real.rpow_nonneg hpos_xy.le _
    calc val ≤ C2 ^ (dx + dy) * (1 + dist a b) ^ (-β) := hval
      _ ≤ C2 ^ (dx + dy) * ((2 : ℝ) ^ β * (1 + dist x y) ^ (-β)) :=
          mul_le_mul_of_nonneg_left hpow hC2pow_nn
      _ ≤ C2 ^ (dx + dy) * (((10 : ℝ) ^ β) ^ (dx + dy) * (1 + dist x y) ^ (-β)) := by
          gcongr
      _ = C2 ^ (dx + dy) * ((10 : ℝ) ^ β) ^ (dx + dy) * (1 + dist x y) ^ (-β) := by ring
  · push Not at hfar
    have hval := hshort hfar
    have hdist_le : 1 + dist x y ≤ (10 : ℝ) ^ (dx + dy) := by
      have h5 := five_add_four_mul_le_ten_pow hsum_ge1
      push_cast at h5
      linarith
    have hpow_le : (1 + dist x y) ^ β ≤ ((10 : ℝ) ^ β) ^ (dx + dy) := by
      have h1 : (1 + dist x y) ^ β ≤ ((10 : ℝ) ^ (dx + dy)) ^ β :=
        Real.rpow_le_rpow hpos_xy.le hdist_le hβ.le
      have h2 : ((10 : ℝ) ^ (dx + dy)) ^ β = ((10 : ℝ) ^ β) ^ (dx + dy) := by
        rw [← Real.rpow_natCast (10 : ℝ) (dx + dy), ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 10),
          mul_comm, Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 10), Real.rpow_natCast]
      linarith
    have hcancel : (1 + dist x y) ^ β * (1 + dist x y) ^ (-β) = 1 := by
      rw [← Real.rpow_add hpos_xy, add_neg_cancel, Real.rpow_zero]
    have h1_le : 1 ≤ ((10 : ℝ) ^ β) ^ (dx + dy) * (1 + dist x y) ^ (-β) := by
      conv_lhs => rw [← hcancel]
      exact mul_le_mul_of_nonneg_right hpow_le (Real.rpow_nonneg hpos_xy.le _)
    have hC2pow_nn : 0 ≤ C2 ^ (dx + dy) := pow_nonneg hC2_pos.le _
    calc val ≤ C2 ^ (dx + dy) := hval
      _ = C2 ^ (dx + dy) * 1 := (mul_one _).symm
      _ ≤ C2 ^ (dx + dy) * (((10 : ℝ) ^ β) ^ (dx + dy) * (1 + dist x y) ^ (-β)) :=
          mul_le_mul_of_nonneg_left h1_le hC2pow_nn
      _ = C2 ^ (dx + dy) * ((10 : ℝ) ^ β) ^ (dx + dy) * (1 + dist x y) ^ (-β) := by ring

/-- Stretched-exponential log-tail of `C_x = C_base^{d_x}`:
a stretched-exponential tail `Pr(d_x > m) ≤ C_0 exp(-c_0 m^ζ)` for `m ≥ n_0` yields deterministic
`C_1 > 0, c_1 > 0` such that `Pr(log C_x > n) ≤ C_1 exp(-c_1 n^ζ)` for all `n : ℕ`. -/
theorem log_Cx_stretched_exp_tail {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (d : Ω → ℕ) {C_base C0 c0 ζ : ℝ} {n0 : ℕ}
    (hbase : 2 ≤ C_base) (hC0 : 0 ≤ C0) (hc0 : 0 < c0) (hζ : 0 < ζ)
    (htail : ∀ m ≥ n0, μ {ω | m < d ω} ≤ ENNReal.ofReal (C0 * Real.exp (-c0 * (m : ℝ) ^ ζ))) :
    ∃ C1 c1 : ℝ, 0 < C1 ∧ 0 < c1 ∧
      ∀ n : ℕ, μ {ω | (n : ℝ) < Real.log (C_base ^ (d ω))} ≤
        ENNReal.ofReal (C1 * Real.exp (-c1 * (n : ℝ) ^ ζ)) := by
  have hbase_pos : 0 < C_base := by linarith
  have hL_pos : 0 < Real.log C_base := Real.log_pos (by linarith)
  let L : ℝ := Real.log C_base
  let c1 : ℝ := c0 * (2 * L) ^ (-ζ)
  have hc1_pos : 0 < c1 := by
    dsimp only [c1]; positivity
  let N_thr : ℝ := L * max ((n0 : ℝ) + 1) 2
  have hN_nonneg : 0 ≤ N_thr := by
    dsimp only [N_thr]; positivity
  let C1 : ℝ := max C0 (Real.exp (c1 * N_thr ^ ζ)) + 1
  have hC1_pos : 0 < C1 := by
    have : 0 ≤ max C0 (Real.exp (c1 * N_thr ^ ζ)) := le_trans hC0 (le_max_left _ _)
    dsimp only [C1]; linarith
  refine ⟨C1, c1, hC1_pos, hc1_pos, ?_⟩
  intro n
  by_cases hbig : N_thr ≤ (n : ℝ)
  · let m : ℕ := Nat.floor ((n : ℝ) / L)
    have hdiv_ge : max ((n0 : ℝ) + 1) 2 ≤ (n : ℝ) / L :=
      (le_div_iff₀ hL_pos).mpr (by dsimp only [N_thr] at hbig; linarith)
    have hdiv_ge_n0 : (n0 : ℝ) + 1 ≤ (n : ℝ) / L := le_trans (le_max_left _ _) hdiv_ge
    have hdiv_ge_2 : (2 : ℝ) ≤ (n : ℝ) / L := le_trans (le_max_right _ _) hdiv_ge
    have hm_ge_n0 : n0 ≤ m := by
      have h1 : n0 ≤ Nat.floor ((n : ℝ) / L) :=
        Nat.le_floor (by linarith)
      exact h1
    have hm_lower : (n : ℝ) / (2 * L) ≤ (m : ℝ) := by
      have hfl : (n : ℝ) / L - 1 < (m : ℝ) := Nat.sub_one_lt_floor _
      have hhalf : (n : ℝ) / (2 * L) ≤ (n : ℝ) / L - 1 := by
        have : (n : ℝ) / (2 * L) = ((n : ℝ) / L) / 2 := by ring
        linarith
      linarith
    have hsub : {ω | (n : ℝ) < Real.log (C_base ^ (d ω))} ⊆ {ω | m < d ω} := by
      intro ω hω
      change (n : ℝ) < Real.log (C_base ^ (d ω)) at hω
      rw [Real.log_pow] at hω
      have hlt_real : (n : ℝ) / L < (d ω : ℝ) := (div_lt_iff₀ hL_pos).mpr hω
      have hm_le : (m : ℝ) ≤ (n : ℝ) / L := Nat.floor_le (by positivity)
      exact_mod_cast lt_of_le_of_lt hm_le hlt_real
    have hpow_ge : (2 * L) ^ (-ζ) * (n : ℝ) ^ ζ ≤ (m : ℝ) ^ ζ := by
      have h1 : ((n : ℝ) / (2 * L)) ^ ζ ≤ (m : ℝ) ^ ζ :=
        Real.rpow_le_rpow (by positivity) hm_lower hζ.le
      have h2 : ((n : ℝ) / (2 * L)) ^ ζ = (2 * L) ^ (-ζ) * (n : ℝ) ^ ζ := by
        rw [div_eq_mul_inv, Real.mul_rpow (Nat.cast_nonneg n) (inv_nonneg.mpr (by positivity)),
          Real.inv_rpow (by positivity), Real.rpow_neg (by positivity), mul_comm]
      linarith
    have hexp_le : -c0 * (m : ℝ) ^ ζ ≤ -c1 * (n : ℝ) ^ ζ := by
      dsimp only [c1]
      nlinarith
    have hC0_le : C0 ≤ C1 := by
      have : C0 ≤ max C0 (Real.exp (c1 * N_thr ^ ζ)) := le_max_left _ _
      dsimp only [C1]; linarith
    calc μ {ω | (n : ℝ) < Real.log (C_base ^ (d ω))}
        ≤ μ {ω | m < d ω} := measure_mono hsub
      _ ≤ ENNReal.ofReal (C0 * Real.exp (-c0 * (m : ℝ) ^ ζ)) := htail m hm_ge_n0
      _ ≤ ENNReal.ofReal (C1 * Real.exp (-c1 * (n : ℝ) ^ ζ)) := by
          apply ENNReal.ofReal_le_ofReal
          exact mul_le_mul hC0_le (Real.exp_le_exp.mpr hexp_le) (Real.exp_pos _).le hC1_pos.le
  · push Not at hbig
    have hpow_le : (n : ℝ) ^ ζ ≤ N_thr ^ ζ :=
      Real.rpow_le_rpow (Nat.cast_nonneg n) hbig.le hζ.le
    have h1_le : (1 : ℝ) ≤ C1 * Real.exp (-c1 * (n : ℝ) ^ ζ) := by
      have hexp_ge : Real.exp (c1 * N_thr ^ ζ) * Real.exp (-c1 * (n : ℝ) ^ ζ) ≥ 1 := by
        rw [← Real.exp_add]
        exact Real.one_le_exp (by nlinarith)
      have hC1_ge : Real.exp (c1 * N_thr ^ ζ) ≤ C1 := by
        have : Real.exp (c1 * N_thr ^ ζ) ≤ max C0 (Real.exp (c1 * N_thr ^ ζ)) := le_max_right _ _
        dsimp only [C1]; linarith
      calc (1 : ℝ) ≤ Real.exp (c1 * N_thr ^ ζ) * Real.exp (-c1 * (n : ℝ) ^ ζ) := hexp_ge
        _ ≤ C1 * Real.exp (-c1 * (n : ℝ) ^ ζ) :=
            mul_le_mul_of_nonneg_right hC1_ge (Real.exp_pos _).le
    calc μ {ω | (n : ℝ) < Real.log (C_base ^ (d ω))}
        ≤ μ Set.univ := measure_mono (Set.subset_univ _)
      _ = 1 := measure_univ
      _ = ENNReal.ofReal 1 := ENNReal.ofReal_one.symm
      _ ≤ ENNReal.ofReal (C1 * Real.exp (-c1 * (n : ℝ) ^ ζ)) := ENNReal.ofReal_le_ofReal h1_le

/-!
### Sub-Exponential Time Decay Optimization
-/

/-- Deterministic sub-exponential time decay exponent `c_2 = min(c_0 (1/(16 C_σ))^{1/3} / 2, 1/2)`. -/
def timeDecayRate (c0 Cσ : ℝ) : ℝ :=
  min (c0 * (1 / (16 * Cσ)) ^ ((1 : ℝ) / 3) / 2) (1 / 2)

lemma timeDecayRate_pos {c0 Cσ : ℝ} (hc0 : 0 < c0) (hCσ : 0 < Cσ) :
    0 < timeDecayRate c0 Cσ := by
  unfold timeDecayRate
  refine lt_min ?_ (by norm_num)
  have h1 : 0 < (1 / (16 * Cσ)) ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos (by positivity) _
  positivity

/-- **Exact Sub-Exponential Time Decay Optimization — Unconditional:**
From piecewise-polynomial approximation error
`|F(u)| ≤ A_0 exp(-c_0 j) + A_1 |u|⁻¹ exp(C_σ (1 + j)³)` for all `|u| ≥ 1` and integers `j ≥ j_0`,
together with a small-time bound `|F(u)| ≤ M_0` for `|u| < 1`, optimizing `j = ⌊c_1 (log(2+|u|))^{1/3}⌋`
proves `|F(u)| ≤ C_{xy} exp(-c_2 (log(2 + |u|))^{1/3})` for ALL `u ∈ ℝ` with deterministic
`c_2 = timeDecayRate c_0 C_σ > 0`. -/
theorem subexp_time_decay_opt {F : ℝ → ℝ} {A0 A1 M0 c0 Cσ : ℝ} {j0 : ℕ}
    (hA0 : 0 ≤ A0) (hA1 : 0 ≤ A1) (hM0 : 0 ≤ M0) (hc0 : 0 < c0) (hCσ : 0 < Cσ)
    (hsmall : ∀ u : ℝ, |u| < 1 → |F u| ≤ M0)
    (happrox : ∀ u : ℝ, 1 ≤ |u| → ∀ j : ℕ, j0 ≤ j →
      |F u| ≤ A0 * Real.exp (-c0 * (j : ℝ)) + A1 * |u|⁻¹ * Real.exp (Cσ * (1 + (j : ℝ)) ^ 3)) :
    ∃ Cxy : ℝ, 0 < Cxy ∧
      ∀ u : ℝ, |F u| ≤ Cxy * Real.exp (-(timeDecayRate c0 Cσ) * (Real.log (2 + |u|)) ^ ((1 : ℝ) / 3)) := by
  let c1 : ℝ := (1 / (16 * Cσ)) ^ ((1 : ℝ) / 3)
  have hc1_pos : 0 < c1 := Real.rpow_pos_of_pos (by positivity) _
  have hc1_cube : Cσ * (2 * c1) ^ 3 = 1 / 2 := by
    have h3 : c1 ^ 3 = 1 / (16 * Cσ) := by
      dsimp only [c1]
      rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 1 / (16 * Cσ))]
      norm_num
    have h23 : (2 * c1) ^ 3 = 8 * c1 ^ 3 := by ring
    rw [h23, h3]
    field_simp [hCσ.ne']
    norm_num
  let c2 : ℝ := timeDecayRate c0 Cσ
  have hc2_pos : 0 < c2 := timeDecayRate_pos hc0 hCσ
  have hc2_le1 : c2 ≤ c0 * c1 / 2 := min_le_left _ _
  have hc2_le2 : c2 ≤ 1 / 2 := min_le_right _ _
  let L0 : ℝ := max (2 / c1) (2 * ((j0 : ℝ) + 1) / c1) + 1
  have hL0_pos : 0 < L0 := by
    have : 0 ≤ max (2 / c1) (2 * ((j0 : ℝ) + 1) / c1) := le_trans (by positivity) (le_max_left _ _)
    dsimp only [L0]; linarith
  let U_thr : ℝ := max 2 (Real.exp (L0 ^ 3))
  have hU_ge2 : 2 ≤ U_thr := le_max_left _ _
  -- Uniform bound M_all for |u| < U_thr
  let M_all : ℝ := max M0 (A0 * Real.exp (-c0 * (j0 : ℝ)) + A1 * Real.exp (Cσ * (1 + (j0 : ℝ)) ^ 3))
  have hM_all_nn : 0 ≤ M_all := le_trans hM0 (le_max_left _ _)
  let C_small : ℝ := M_all * Real.exp (c2 * (Real.log (2 + U_thr)) ^ ((1 : ℝ) / 3))
  let Cxy : ℝ := max (A0 + 2 * A1) C_small + 1
  have hCxy_pos : 0 < Cxy := by
    have : 0 ≤ max (A0 + 2 * A1) C_small := le_trans (by positivity) (le_max_left _ _)
    dsimp only [Cxy]; linarith
  refine ⟨Cxy, hCxy_pos, ?_⟩
  intro u
  let Lu : ℝ := (Real.log (2 + |u|)) ^ ((1 : ℝ) / 3)
  have h2u_ge2 : 2 ≤ 2 + |u| := by linarith [abs_nonneg u]
  have hlog_pos : 0 < Real.log (2 + |u|) := Real.log_pos (by linarith)
  have hLu_pos : 0 < Lu := Real.rpow_pos_of_pos hlog_pos _
  have hLu_cube : Lu ^ 3 = Real.log (2 + |u|) := by
    dsimp only [Lu]
    rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul hlog_pos.le]
    norm_num
  by_cases hbig : U_thr ≤ |u|
  · have hu_ge2 : 2 ≤ |u| := le_trans hU_ge2 hbig
    have hu_ge1 : 1 ≤ |u| := by linarith
    have hexp_le_2u : Real.exp (L0 ^ 3) ≤ 2 + |u| := by
      have : Real.exp (L0 ^ 3) ≤ U_thr := le_max_right _ _
      linarith
    have hlog_ge : L0 ^ 3 ≤ Real.log (2 + |u|) := by
      have := Real.log_le_log (Real.exp_pos _) hexp_le_2u
      rwa [Real.log_exp] at this
    have hLu_ge : L0 ≤ Lu := by
      have h1 : (L0 ^ 3) ^ ((1 : ℝ) / 3) ≤ (Real.log (2 + |u|)) ^ ((1 : ℝ) / 3) :=
        Real.rpow_le_rpow (by positivity) hlog_ge (by norm_num)
      have h2 : (L0 ^ 3) ^ ((1 : ℝ) / 3) = L0 := by
        rw [← Real.rpow_natCast L0 3, ← Real.rpow_mul hL0_pos.le]
        norm_num
      linarith
    have hc1Lu_ge2 : 2 ≤ c1 * Lu := by
      have h1 : 2 / c1 ≤ L0 := by
        have := le_max_left (2 / c1) (2 * ((j0 : ℝ) + 1) / c1)
        dsimp only [L0]; linarith
      have h2 : 2 / c1 ≤ Lu := le_trans h1 hLu_ge
      have hmul := mul_le_mul_of_nonneg_left h2 hc1_pos.le
      rwa [mul_div_cancel₀ _ hc1_pos.ne'] at hmul
    have hc1Lu_ge_j0 : (j0 : ℝ) + 1 ≤ c1 * Lu := by
      have h1 : 2 * ((j0 : ℝ) + 1) / c1 ≤ L0 := by
        have := le_max_right (2 / c1) (2 * ((j0 : ℝ) + 1) / c1)
        dsimp only [L0]; linarith
      have h2 : 2 * ((j0 : ℝ) + 1) / c1 ≤ Lu := le_trans h1 hLu_ge
      have hmul := mul_le_mul_of_nonneg_left h2 hc1_pos.le
      rw [mul_div_cancel₀ _ hc1_pos.ne'] at hmul
      linarith
    let j : ℕ := Nat.floor (c1 * Lu)
    have hj_ge_j0 : j0 ≤ j := Nat.le_floor (by linarith)
    have hj_le : (j : ℝ) ≤ c1 * Lu := Nat.floor_le (by positivity)
    have hj_ge_half : (c1 / 2) * Lu ≤ (j : ℝ) := by
      have hfl : c1 * Lu - 1 < (j : ℝ) := Nat.sub_one_lt_floor _
      linarith
    have hterm1 : A0 * Real.exp (-c0 * (j : ℝ)) ≤ A0 * Real.exp (-c2 * Lu) := by
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hA0
      have h1 : c2 * Lu ≤ (c0 * c1 / 2) * Lu := mul_le_mul_of_nonneg_right hc2_le1 hLu_pos.le
      have h2 : (c0 * c1 / 2) * Lu = c0 * ((c1 / 2) * Lu) := by ring
      have h3 : c0 * ((c1 / 2) * Lu) ≤ c0 * (j : ℝ) := mul_le_mul_of_nonneg_left hj_ge_half hc0.le
      linarith
    have hcube_ub : Cσ * (1 + (j : ℝ)) ^ 3 ≤ (1 / 2 : ℝ) * Real.log (2 + |u|) := by
      have h1j : 1 + (j : ℝ) ≤ 2 * c1 * Lu := by linarith
      have hpow3 : (1 + (j : ℝ)) ^ 3 ≤ (2 * c1 * Lu) ^ 3 :=
        pow_le_pow_left₀ (by positivity) h1j 3
      calc Cσ * (1 + (j : ℝ)) ^ 3
          ≤ Cσ * (2 * c1 * Lu) ^ 3 := mul_le_mul_of_nonneg_left hpow3 hCσ.le
        _ = (Cσ * (2 * c1) ^ 3) * Lu ^ 3 := by ring
        _ = (1 / 2 : ℝ) * Real.log (2 + |u|) := by rw [hc1_cube, hLu_cube]
    have hu_inv_le : |u|⁻¹ ≤ 2 * Real.exp (-Real.log (2 + |u|)) := by
      rw [Real.exp_neg, Real.exp_log (by linarith : (0 : ℝ) < 2 + |u|)]
      have h2u_le : 2 + |u| ≤ 2 * |u| := by linarith
      have hinv := inv_anti₀ (by linarith : (0 : ℝ) < 2 + |u|) h2u_le
      calc |u|⁻¹ = 2 * (2 * |u|)⁻¹ := by field_simp [show |u| ≠ 0 by linarith]
        _ ≤ 2 * (2 + |u|)⁻¹ := mul_le_mul_of_nonneg_left hinv (by norm_num)
    have hlog_ge1 : 1 ≤ Real.log (2 + |u|) := by
      have hexp1 : Real.exp 1 ≤ 2 + |u| := by linarith [exp_one_bounds.2]
      have := Real.log_le_log (Real.exp_pos 1) hexp1
      rwa [Real.log_exp] at this
    have hLu_le_log : Lu ≤ Real.log (2 + |u|) := by
      dsimp only [Lu]
      calc (Real.log (2 + |u|)) ^ ((1 : ℝ) / 3)
          ≤ (Real.log (2 + |u|)) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hlog_ge1 (by norm_num)
        _ = Real.log (2 + |u|) := Real.rpow_one _
    have hterm2 : A1 * |u|⁻¹ * Real.exp (Cσ * (1 + (j : ℝ)) ^ 3) ≤ 2 * A1 * Real.exp (-c2 * Lu) := by
      calc A1 * |u|⁻¹ * Real.exp (Cσ * (1 + (j : ℝ)) ^ 3)
          ≤ A1 * (2 * Real.exp (-Real.log (2 + |u|))) *
              Real.exp ((1 / 2 : ℝ) * Real.log (2 + |u|)) := by
            gcongr
        _ = 2 * A1 * Real.exp (-(1 / 2 : ℝ) * Real.log (2 + |u|)) := by
            have hexp : Real.exp (-Real.log (2 + |u|)) *
                Real.exp ((1 / 2 : ℝ) * Real.log (2 + |u|)) =
                Real.exp (-(1 / 2 : ℝ) * Real.log (2 + |u|)) := by
              rw [← Real.exp_add]; congr 1; ring
            linear_combination 2 * A1 * hexp
        _ ≤ 2 * A1 * Real.exp (-c2 * Lu) := by
            refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
            nlinarith
    have hsum_le : A0 + 2 * A1 ≤ Cxy := by
      have : A0 + 2 * A1 ≤ max (A0 + 2 * A1) C_small := le_max_left _ _
      dsimp only [Cxy]; linarith
    calc |F u|
        ≤ A0 * Real.exp (-c0 * (j : ℝ)) + A1 * |u|⁻¹ * Real.exp (Cσ * (1 + (j : ℝ)) ^ 3) :=
          happrox u hu_ge1 j hj_ge_j0
      _ ≤ A0 * Real.exp (-c2 * Lu) + 2 * A1 * Real.exp (-c2 * Lu) := add_le_add hterm1 hterm2
      _ = (A0 + 2 * A1) * Real.exp (-c2 * Lu) := by ring
      _ ≤ Cxy * Real.exp (-c2 * Lu) := mul_le_mul_of_nonneg_right hsum_le (Real.exp_pos _).le
  · push Not at hbig
    have hFu_le : |F u| ≤ M_all := by
      by_cases hu1 : |u| < 1
      · exact le_trans (hsmall u hu1) (le_max_left _ _)
      · push Not at hu1
        have h1 := happrox u hu1 j0 (le_refl j0)
        have hinv1 : |u|⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hu1
        have h2 : A1 * |u|⁻¹ * Real.exp (Cσ * (1 + (j0 : ℝ)) ^ 3) ≤
            A1 * Real.exp (Cσ * (1 + (j0 : ℝ)) ^ 3) := by
          have : A1 * |u|⁻¹ ≤ A1 * 1 := mul_le_mul_of_nonneg_left hinv1 hA1
          rw [mul_one] at this
          exact mul_le_mul_of_nonneg_right this (Real.exp_pos _).le
        exact le_trans (by linarith) (le_max_right _ _)
    have hLu_le : Lu ≤ (Real.log (2 + U_thr)) ^ ((1 : ℝ) / 3) := by
      refine Real.rpow_le_rpow hlog_pos.le ?_ (by norm_num)
      exact Real.log_le_log (by linarith) (by linarith)
    have hC_small_le : C_small ≤ Cxy := by
      have : C_small ≤ max (A0 + 2 * A1) C_small := le_max_right _ _
      dsimp only [Cxy]; linarith
    have hexp_ge : (1 : ℝ) ≤ Real.exp (c2 * (Real.log (2 + U_thr)) ^ ((1 : ℝ) / 3)) *
        Real.exp (-c2 * Lu) := by
      rw [← Real.exp_add]
      exact Real.one_le_exp (by nlinarith)
    calc |F u| ≤ M_all := hFu_le
      _ = M_all * 1 := (mul_one _).symm
      _ ≤ M_all * (Real.exp (c2 * (Real.log (2 + U_thr)) ^ ((1 : ℝ) / 3)) * Real.exp (-c2 * Lu)) :=
          mul_le_mul_of_nonneg_left hexp_ge hM_all_nn
      _ = C_small * Real.exp (-c2 * Lu) := by dsimp only [C_small]; ring
      _ ≤ Cxy * Real.exp (-c2 * Lu) := mul_le_mul_of_nonneg_right hC_small_le (Real.exp_pos _).le

/-!
## Section 5: Measure-Theoretic Purely Absolutely Continuous Spectrum & Master Assembly

-/

/-- A Borel measure `μ` on `ℝ` is purely absolutely continuous on `I ⊆ ℝ` if its restriction
to `I` is absolutely continuous with respect to Lebesgue measure `volume`. -/
def IsPurelyACOn (μ : Measure ℝ) (I : Set ℝ) : Prop :=
  μ.restrict I ≪ volume

/-- **Lebesgue Decomposition Equivalence (`IsPurelyACOn μ I ↔ μ_sing(I) = 0`):**
Whenever `μ` admits a Lebesgue decomposition with respect to Lebesgue measure `volume`,
`μ` is purely absolutely continuous on `I` if and only if its singular part vanishes on `I`. -/
theorem isPurelyACOn_iff_singularPart_eq_zero (μ : Measure ℝ)
    [Measure.HaveLebesgueDecomposition μ volume] (I : Set ℝ) :
    IsPurelyACOn μ I ↔ μ.singularPart volume I = 0 := by
  constructor
  · intro hac
    obtain ⟨S, hS_meas, hS_sing, hS_vol⟩ := μ.mutuallySingular_singularPart volume
    have hISc : μ.singularPart volume (I ∩ Sᶜ) = 0 := by
      have hle1 : μ.singularPart volume (I ∩ Sᶜ) ≤ μ (I ∩ Sᶜ) :=
        Measure.singularPart_le μ volume (I ∩ Sᶜ)
      have hle2 : μ (I ∩ Sᶜ) = (μ.restrict I) Sᶜ := by
        rw [Measure.restrict_apply hS_meas.compl, Set.inter_comm]
      have hzero : (μ.restrict I) Sᶜ = 0 := hac hS_vol
      exact nonpos_iff_eq_zero.mp (by rw [hle2, hzero] at hle1; exact hle1)
    have hcov : I ⊆ S ∪ (I ∩ Sᶜ) := by
      intro x hx
      by_cases hxS : x ∈ S
      · exact Or.inl hxS
      · exact Or.inr ⟨hx, hxS⟩
    have hle : μ.singularPart volume I ≤
        μ.singularPart volume S + μ.singularPart volume (I ∩ Sᶜ) :=
      le_trans (measure_mono hcov) (measure_union_le S (I ∩ Sᶜ))
    rw [hS_sing, hISc, add_zero] at hle
    exact nonpos_iff_eq_zero.mp hle
  · intro hsing A hvolA
    obtain ⟨B, hAB, hB_meas, hB_vol⟩ := exists_measurable_superset_of_null hvolA
    have hle : (μ.restrict I) A ≤ μ (B ∩ I) := by
      calc (μ.restrict I) A ≤ (μ.restrict I) B := measure_mono hAB
        _ = μ (B ∩ I) := Measure.restrict_apply hB_meas
    have hdecomp := μ.haveLebesgueDecomposition_add volume
    have hmu : μ (B ∩ I) =
        μ.singularPart volume (B ∩ I) + (volume.withDensity (μ.rnDeriv volume)) (B ∩ I) := by
      conv_lhs => rw [hdecomp]
      rfl
    have hpart1 : μ.singularPart volume (B ∩ I) = 0 :=
      nonpos_iff_eq_zero.mp (le_trans (measure_mono Set.inter_subset_right) (le_of_eq hsing))
    have hpart2 : (volume.withDensity (μ.rnDeriv volume)) (B ∩ I) = 0 := by
      have hvolBI : volume (B ∩ I) = 0 :=
        nonpos_iff_eq_zero.mp (le_trans (measure_mono Set.inter_subset_left) (le_of_eq hB_vol))
      exact withDensity_absolutelyContinuous volume (μ.rnDeriv volume) hvolBI
    rw [hpart1, hpart2, add_zero] at hmu
    exact nonpos_iff_eq_zero.mp (hmu ▸ hle)

/-- Uniform integrability of a sequence of nonnegative functions `q_m` on `I ⊆ ℝ` with respect to
Lebesgue measure. -/
def UniformlyIntegrableOn (q : ℕ → ℝ → ℝ≥0∞) (I : Set ℝ) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ U ⊆ I, MeasurableSet U → volume U < ENNReal.ofReal δ →
    ∀ m : ℕ, ∫⁻ E in U, q m E ∂volume ≤ ENNReal.ofReal ε

/-- **Orlicz Superlinear Bound ⇒ Uniform Integrability (De La Vallée-Poussin Criterion):**
If `q_m ≥ 0` satisfies `sup_m ∫_I q_m Φ(q_m) dvol ≤ M < ∞` for a nonnegative function `Φ`
with `Φ(y) → ∞` as `y → ∞`, then `q_m` is uniformly integrable on `I`. -/
theorem uniform_integrability_of_orlicz_bound {q : ℕ → ℝ → ℝ} {Φ : ℝ → ℝ} {I : Set ℝ} {M : ℝ}
    (hM : 0 ≤ M) (hq_nn : ∀ m E, 0 ≤ q m E) (hΦ_nn : ∀ y, 0 ≤ y → 0 ≤ Φ y)
    (hΦ_top : Tendsto Φ atTop atTop)
    (horlicz : ∀ m : ℕ,
      ∫⁻ E in I, ENNReal.ofReal (q m E * Φ (q m E)) ∂volume ≤ ENNReal.ofReal M) :
    UniformlyIntegrableOn (fun m E => ENNReal.ofReal (q m E)) I := by
  intro ε hε
  obtain ⟨K0, hK0⟩ := Filter.eventually_atTop.mp
    ((Filter.tendsto_atTop.mp hΦ_top) (2 * (M + 1) / ε))
  let K : ℝ := max K0 1
  have hK_pos : 0 < K := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let δ : ℝ := ε / (2 * K)
  have hδ_pos : 0 < δ := by dsimp only [δ]; positivity
  refine ⟨δ, hδ_pos, ?_⟩
  intro U hUI _ hvolU m
  let α : ℝ := ε / (2 * (M + 1))
  have hα_pos : 0 < α := by dsimp only [α]; positivity
  have hpt : ∀ E : ℝ, ENNReal.ofReal (q m E) ≤
      ENNReal.ofReal K + ENNReal.ofReal α * ENNReal.ofReal (q m E * Φ (q m E)) := by
    intro E
    rw [← ENNReal.ofReal_mul hα_pos.le,
      ← ENNReal.ofReal_add hK_pos.le
        (mul_nonneg hα_pos.le (mul_nonneg (hq_nn m E) (hΦ_nn _ (hq_nn m E))))]
    apply ENNReal.ofReal_le_ofReal
    by_cases hqK : q m E ≤ K
    · have hnn : 0 ≤ α * (q m E * Φ (q m E)) :=
        mul_nonneg hα_pos.le (mul_nonneg (hq_nn m E) (hΦ_nn _ (hq_nn m E)))
      linarith
    · push Not at hqK
      have hΦ_ge : 2 * (M + 1) / ε ≤ Φ (q m E) :=
        hK0 (q m E) (le_trans (le_max_left K0 1) hqK.le)
      have hαΦ : 1 ≤ α * Φ (q m E) := by
        have h1 : α * (2 * (M + 1) / ε) = 1 := by
          dsimp only [α]
          field_simp [hε.ne', (show (0 : ℝ) < M + 1 by linarith).ne']
        have h2 := mul_le_mul_of_nonneg_left hΦ_ge hα_pos.le
        linarith
      have hq_le : q m E ≤ α * (q m E * Φ (q m E)) := by
        have hmul := mul_le_mul_of_nonneg_left hαΦ (hq_nn m E)
        linarith
      linarith
  have hint_le : ∫⁻ E in U, ENNReal.ofReal (q m E) ∂volume ≤
      ENNReal.ofReal K * volume U +
        ENNReal.ofReal α * ∫⁻ E in U, ENNReal.ofReal (q m E * Φ (q m E)) ∂volume := by
    calc ∫⁻ E in U, ENNReal.ofReal (q m E) ∂volume
        ≤ ∫⁻ E in U, (ENNReal.ofReal K +
            ENNReal.ofReal α * ENNReal.ofReal (q m E * Φ (q m E))) ∂volume :=
          lintegral_mono hpt
      _ = (∫⁻ _ in U, ENNReal.ofReal K ∂volume) +
            ∫⁻ E in U, ENNReal.ofReal α * ENNReal.ofReal (q m E * Φ (q m E)) ∂volume :=
          lintegral_add_left measurable_const _
      _ = ENNReal.ofReal K * volume U +
            ENNReal.ofReal α * ∫⁻ E in U, ENNReal.ofReal (q m E * Φ (q m E)) ∂volume := by
          rw [setLIntegral_const, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have hterm1 : ENNReal.ofReal K * volume U ≤ ENNReal.ofReal (ε / 2) := by
    calc ENNReal.ofReal K * volume U
        ≤ ENNReal.ofReal K * ENNReal.ofReal δ := mul_le_mul_right hvolU.le _
      _ = ENNReal.ofReal (K * δ) := (ENNReal.ofReal_mul hK_pos.le).symm
      _ = ENNReal.ofReal (ε / 2) := by
          congr 1; dsimp only [δ]; field_simp [hK_pos.ne']
  have hterm2 : ENNReal.ofReal α * ∫⁻ E in U, ENNReal.ofReal (q m E * Φ (q m E)) ∂volume ≤
      ENNReal.ofReal (ε / 2) := by
    have hsub : ∫⁻ E in U, ENNReal.ofReal (q m E * Φ (q m E)) ∂volume ≤ ENNReal.ofReal M :=
      le_trans (lintegral_mono_set hUI) (horlicz m)
    calc ENNReal.ofReal α * ∫⁻ E in U, ENNReal.ofReal (q m E * Φ (q m E)) ∂volume
        ≤ ENNReal.ofReal α * ENNReal.ofReal M := mul_le_mul_right hsub _
      _ = ENNReal.ofReal (α * M) := (ENNReal.ofReal_mul hα_pos.le).symm
      _ ≤ ENNReal.ofReal (ε / 2) := by
          apply ENNReal.ofReal_le_ofReal
          dsimp only [α]
          have hM1 : 0 < M + 1 := by linarith
          rw [show ε / (2 * (M + 1)) * M = (ε / 2) * (M / (M + 1)) by field_simp [hM1.ne']]
          have hfrac : M / (M + 1) ≤ 1 := (div_le_one hM1).mpr (by linarith)
          nlinarith
  calc ∫⁻ E in U, ENNReal.ofReal (q m E) ∂volume
      ≤ ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) :=
        le_trans hint_le (add_le_add hterm1 hterm2)
    _ = ENNReal.ofReal ε := by
        rw [← ENNReal.ofReal_add (by linarith) (by linarith)]; congr 1; ring

/-- Stretched-exponential logarithmic Orlicz weight `Φ_{c,ζ}(y) = exp(c (log(2 + max(y, 0)))^ζ)`.
-/
def stretchedExpLogWeight (c ζ y : ℝ) : ℝ :=
  Real.exp (c * (Real.log (2 + max y 0)) ^ ζ)

lemma stretchedExpLogWeight_nonneg (c ζ y : ℝ) : 0 ≤ stretchedExpLogWeight c ζ y :=
  (Real.exp_pos _).le

/-- Unconditional superlinear divergence `exp(c (log(2 + y))^ζ) → ∞` as `y → ∞` for `c, ζ > 0`. -/
theorem stretchedExpLogWeight_tendsto_atTop {c ζ : ℝ} (hc : 0 < c) (hζ : 0 < ζ) :
    Tendsto (stretchedExpLogWeight c ζ) atTop atTop := by
  unfold stretchedExpLogWeight
  have h1 : Tendsto (fun y : ℝ => 2 + max y 0) atTop atTop := by
    refine Filter.tendsto_atTop_mono (fun y => show y ≤ 2 + max y 0 by linarith [le_max_left y 0])
      tendsto_id
  have h2 : Tendsto (fun y : ℝ => Real.log (2 + max y 0)) atTop atTop :=
    Real.tendsto_log_atTop.comp h1
  have h3 : Tendsto (fun y : ℝ => (Real.log (2 + max y 0)) ^ ζ) atTop atTop :=
    (tendsto_rpow_atTop hζ).comp h2
  have h4 : Tendsto (fun y : ℝ => c * (Real.log (2 + max y 0)) ^ ζ) atTop atTop :=
    Filter.Tendsto.const_mul_atTop hc h3
  exact Real.tendsto_exp_atTop.comp h4

/-- Corollary: the stretched-exponential log-Orlicz bound implies
uniform integrability on `I`. -/
theorem uniform_integrability_of_stretched_exp_log {q : ℕ → ℝ → ℝ} {I : Set ℝ} {c ζ M : ℝ}
    (hc : 0 < c) (hζ : 0 < ζ) (hM : 0 ≤ M) (hq_nn : ∀ m E, 0 ≤ q m E)
    (horlicz : ∀ m : ℕ,
      ∫⁻ E in I, ENNReal.ofReal (q m E * stretchedExpLogWeight c ζ (q m E)) ∂volume ≤
        ENNReal.ofReal M) :
    UniformlyIntegrableOn (fun m E => ENNReal.ofReal (q m E)) I :=
  uniform_integrability_of_orlicz_bound hM hq_nn
    (fun y _ => stretchedExpLogWeight_nonneg c ζ y)
    (stretchedExpLogWeight_tendsto_atTop hc hζ) horlicz

/-- **Uniform Integrability + Vague Open-Set Domination ⇒ Purely AC Spectrum:**
If `μ` is dominated on open subsets `U ⊆ I` of an open set `I ⊆ ℝ` by `liminf_m ∫_U q_m dvol`
where `q_m` is uniformly integrable on `I`, then `μ` is purely absolutely continuous on `I`
(`IsPurelyACOn μ I`). -/
theorem pure_AC_of_uniform_integrable_vague_dom {μ : Measure ℝ} {I : Set ℝ} {q : ℕ → ℝ → ℝ≥0∞}
    (hI : IsOpen I) (hui : UniformlyIntegrableOn q I)
    (hvague : ∀ U : Set ℝ, IsOpen U → U ⊆ I →
      μ U ≤ Filter.liminf (fun m => ∫⁻ E in U, q m E ∂volume) Filter.atTop) :
    IsPurelyACOn μ I := by
  intro N hvolN
  obtain ⟨B, hNB, hB_meas, hB_vol⟩ := exists_measurable_superset_of_null hvolN
  have hvolBI : volume (B ∩ I) = 0 :=
    nonpos_iff_eq_zero.mp (le_trans (measure_mono Set.inter_subset_left) (le_of_eq hB_vol))
  have hbound : ∀ ε : ℝ, 0 < ε → (μ.restrict I) N ≤ ENNReal.ofReal ε := by
    intro ε hε
    obtain ⟨δ, hδ_pos, hδ_prop⟩ := hui ε hε
    have hlt : volume (B ∩ I) < ENNReal.ofReal δ := by
      rw [hvolBI]; exact ENNReal.ofReal_pos.mpr hδ_pos
    obtain ⟨V, hsubV, hV_open, hV_lt⟩ := Set.exists_isOpen_lt_of_lt (B ∩ I) (ENNReal.ofReal δ) hlt
    let U : Set ℝ := V ∩ I
    have hU_open : IsOpen U := hV_open.inter hI
    have hU_subI : U ⊆ I := Set.inter_subset_right
    have hBI_subU : B ∩ I ⊆ U := Set.subset_inter hsubV Set.inter_subset_right
    have hU_vol : volume U < ENNReal.ofReal δ :=
      lt_of_le_of_lt (measure_mono Set.inter_subset_left) hV_lt
    have hliminf : Filter.liminf (fun m => ∫⁻ E in U, q m E ∂volume) Filter.atTop ≤
        ENNReal.ofReal ε :=
      Filter.liminf_le_of_le (by isBoundedDefault) (fun b hb => by
        obtain ⟨m, hm⟩ := hb.exists
        exact le_trans hm (hδ_prop U hU_subI hU_open.measurableSet hU_vol m))
    have hres_le : (μ.restrict I) N ≤ μ U := by
      calc (μ.restrict I) N ≤ (μ.restrict I) B := measure_mono hNB
        _ = μ (B ∩ I) := Measure.restrict_apply hB_meas
        _ ≤ μ U := measure_mono hBI_subU
    exact le_trans hres_le (le_trans (hvague U hU_open hU_subI) hliminf)
  by_contra hne
  have hfin : (μ.restrict I) N ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hbound 1 zero_lt_one)
  have hpos : 0 < ((μ.restrict I) N).toReal :=
    ENNReal.toReal_pos hne hfin
  have hle_half := ENNReal.toReal_mono ENNReal.ofReal_ne_top
    (hbound (((μ.restrict I) N).toReal / 2) (by linarith))
  rw [ENNReal.toReal_ofReal (by linarith)] at hle_half
  linarith

/-- Corollary: Under Lebesgue decomposition, `μ.singularPart volume I = 0` follows from stretched-exp
logarithmic Orlicz bounds and vague liminf domination. -/
theorem singularPart_eq_zero_of_stretched_exp_orlicz {μ : Measure ℝ}
    [Measure.HaveLebesgueDecomposition μ volume] {I : Set ℝ} {q : ℕ → ℝ → ℝ} {c ζ M : ℝ}
    (hI : IsOpen I) (hc : 0 < c) (hζ : 0 < ζ) (hM : 0 ≤ M) (hq_nn : ∀ m E, 0 ≤ q m E)
    (horlicz : ∀ m : ℕ,
      ∫⁻ E in I, ENNReal.ofReal (q m E * stretchedExpLogWeight c ζ (q m E)) ∂volume ≤
        ENNReal.ofReal M)
    (hvague : ∀ U : Set ℝ, IsOpen U → U ⊆ I →
      μ U ≤ Filter.liminf (fun m => ∫⁻ E in U, ENNReal.ofReal (q m E) ∂volume) Filter.atTop) :
    IsPurelyACOn μ I ∧ μ.singularPart volume I = 0 := by
  have hac : IsPurelyACOn μ I :=
    pure_AC_of_uniform_integrable_vague_dom hI
      (uniform_integrability_of_stretched_exp_log hc hζ hM hq_nn horlicz) hvague
  exact ⟨hac, (isPurelyACOn_iff_singularPart_eq_zero μ I).mp hac⟩

/-- **Continuous Density ⇒ Purely AC Spectrum:**
If `μ.restrict I = (volume.restrict I).withDensity (fun E => ENNReal.ofReal (f E))`, then
`IsPurelyACOn μ I` and (under Lebesgue decomposition) `μ.singularPart volume I = 0`. -/
theorem pure_AC_of_density {μ : Measure ℝ} {I : Set ℝ} {f : ℝ → ℝ}
    (hdens : μ.restrict I = (volume.restrict I).withDensity (fun E => ENNReal.ofReal (f E))) :
    IsPurelyACOn μ I := by
  unfold IsPurelyACOn
  rw [hdens]
  exact (withDensity_absolutelyContinuous (volume.restrict I) _).trans
    Measure.restrict_le_self.absolutelyContinuous

/-- **Continuous Positive Density ⇒ Full Topological Support on `I`:**
If `f` is continuous and strictly positive on open `I`, and
`μ.restrict I = (volume.restrict I).withDensity (fun E => ENNReal.ofReal (f E))`,
then every nonempty open subset `J ⊆ I` (in particular every open subinterval `Set.Ioo a b ⊆ I`)
carries strictly positive spectral mass `0 < μ J`. -/
theorem pos_measure_of_pos_continuous_density {μ : Measure ℝ} {I J : Set ℝ} {f : ℝ → ℝ}
    (hI : IsOpen I) (hJ : IsOpen J) (hJI : J ⊆ I) (hJne : J.Nonempty)
    (hcont : ContinuousOn f I) (hfpos : ∀ E ∈ I, 0 < f E)
    (hdens : μ.restrict I = (volume.restrict I).withDensity (fun E => ENNReal.ofReal (f E))) :
    0 < μ J := by
  rcases hJne with ⟨E0, hE0J⟩
  have hE0I : E0 ∈ I := hJI hE0J
  have hf0 : 0 < f E0 := hfpos E0 hE0I
  obtain ⟨r1, hr1_pos, hr1_sub⟩ := Metric.isOpen_iff.mp hJ E0 hE0J
  have hcontAt : ContinuousAt f E0 := hcont.continuousAt (hI.mem_nhds hE0I)
  obtain ⟨r2, hr2_pos, hr2_prop⟩ := (Metric.continuousAt_iff.mp hcontAt) (f E0 / 2) (by linarith)
  let r : ℝ := min r1 r2
  have hr_pos : 0 < r := lt_min hr1_pos hr2_pos
  have hball_sub_J : Metric.ball E0 r ⊆ J :=
    (Metric.ball_subset_ball (min_le_left _ _)).trans hr1_sub
  have hball_sub_I : Metric.ball E0 r ⊆ I := hball_sub_J.trans hJI
  have hball_eq : Metric.ball E0 r = Set.Ioo (E0 - r) (E0 + r) := Real.ball_eq_Ioo E0 r
  have hf_low : ∀ E ∈ Metric.ball E0 r, ENNReal.ofReal (f E0 / 2) ≤ ENNReal.ofReal (f E) := by
    intro E hE
    apply ENNReal.ofReal_le_ofReal
    have hdist : dist E E0 < r2 := lt_of_lt_of_le (Metric.mem_ball.mp hE) (min_le_right _ _)
    have hclose := hr2_prop hdist
    rw [Real.dist_eq] at hclose
    linarith [(abs_lt.mp hclose).1]
  have hmeas_ball : MeasurableSet (Metric.ball E0 r) := Metric.isOpen_ball.measurableSet
  have hcalc : ENNReal.ofReal (f E0 / 2) * volume (Metric.ball E0 r) ≤ μ J := by
    calc ENNReal.ofReal (f E0 / 2) * volume (Metric.ball E0 r)
        = ∫⁻ _ in Metric.ball E0 r, ENNReal.ofReal (f E0 / 2) ∂volume := by
          rw [setLIntegral_const]
      _ ≤ ∫⁻ E in Metric.ball E0 r, ENNReal.ofReal (f E) ∂volume :=
          setLIntegral_mono_ae' hmeas_ball (Filter.Eventually.of_forall hf_low)
      _ = ((volume.restrict I).withDensity (fun E => ENNReal.ofReal (f E))) (Metric.ball E0 r) := by
          rw [withDensity_apply _ hmeas_ball, Measure.restrict_restrict hmeas_ball,
            Set.inter_eq_left.mpr hball_sub_I]
      _ = (μ.restrict I) (Metric.ball E0 r) := by rw [← hdens]
      _ = μ (Metric.ball E0 r) := by
          rw [Measure.restrict_apply hmeas_ball, Set.inter_eq_left.mpr hball_sub_I]
      _ ≤ μ J := measure_mono hball_sub_J
  have hvol_pos : 0 < volume (Metric.ball E0 r) := by
    rw [hball_eq, Real.volume_Ioo]
    exact ENNReal.ofReal_pos.mpr (by linarith)
  have hmul_pos : 0 < ENNReal.ofReal (f E0 / 2) * volume (Metric.ball E0 r) :=
    ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (by linarith)).ne' hvol_pos.ne'
  exact lt_of_lt_of_le hmul_pos hcalc

/-- Specialization to open subintervals `Set.Ioo a b ⊆ I` (`a < b`). -/
theorem pos_measure_Ioo_of_pos_continuous_density {μ : Measure ℝ} {I : Set ℝ} {f : ℝ → ℝ}
    {a b : ℝ} (hab : a < b) (hI : IsOpen I) (hsub : Set.Ioo a b ⊆ I)
    (hcont : ContinuousOn f I) (hfpos : ∀ E ∈ I, 0 < f E)
    (hdens : μ.restrict I = (volume.restrict I).withDensity (fun E => ENNReal.ofReal (f E))) :
    0 < μ (Set.Ioo a b) :=
  pos_measure_of_pos_continuous_density hI isOpen_Ioo hsub
    ⟨(a + b) / 2, by constructor <;> linarith⟩ hcont hfpos hdens

/-!
### Assembly: Master 3D Anderson–Bernoulli Pure AC & Continuous Sample Green Functions

-/

/-- Explicit analytic hypotheses (used only in this file) for the 3D Anderson–Bernoulli theorem on an open
interval `I ⊆ (-6, 6)`.
Every algebraic, probabilistic-tail, Cayley/no-jump, spatial/time-decay, and measure-theoretic
pure-AC deduction is proved unconditionally inside this file; only the finite-volume spectral
representation, vague Poisson convergence, regulated boundary approximation, and conditional
path-witness bounds are parameterized here. -/
structure AssemblyHyp (Site : Type*) [PseudoMetricSpace Site]
    (Ω : Type*) [MeasurableSpace Ω] (μ_prob : Measure Ω) [IsProbabilityMeasure μ_prob] where
  /-- Working open energy interval `I ⊆ (-6, 6)`. -/
  I : Set ℝ
  I_open : IsOpen I
  /-- Sample-dependent site spectral measures `μ_x(ω)` on `ℝ`. -/
  specMeas : Ω → Site → Measure ℝ
  haveLebDec : ∀ ω x, Measure.HaveLebesgueDecomposition (specMeas ω x) volume
  /-- Sample boundary Green functions `F_{xy}(ω, E + i0)`. -/
  green : Ω → Site → Site → ℝ → ℂ
  /-- Sum-vector diagonal Green functions `F_{x+y,x+y}(ω, E + i0)` for polarization. -/
  greenSum : Ω → Site → Site → ℝ → ℂ
  /-- Positive imaginary part on `I` for diagonal and sum-vector Cauchy transforms. -/
  diag_im_pos : ∀ ω x, ∀ E ∈ I, 0 < (green ω x x E).im
  sum_im_nonneg : ∀ ω x y, ∀ E ∈ I, 0 ≤ (greenSum ω x y E).im
  /-- Complex-symmetric polarization identity for off-diagonal Green functions. -/
  polarization : ∀ ω x y, ∀ E ∈ I,
    green ω x y E = (1 / 2 : ℂ) * (greenSum ω x y E - green ω x x E - green ω y y E)
  /-- Regulated Cayley transforms + right-limit representative + half-annulus Cauchy bound. -/
  diag_cayley_reg : ∀ ω x, IsRegulatedOn (fun E => cayley (green ω x x E)) I
  diag_cayley_rep : ∀ ω x, ∀ a ∈ I, ∀ L : ℂ,
    Tendsto (fun v : ℝ => cayley (green ω x x (a + v))) (nhdsWithin 0 (Set.Ioi 0)) (nhds L) →
    cayley (green ω x x a) = L
  diag_half_annulus : ∀ ω x, ∀ a ∈ I, HalfAnnulusCauchyBound (fun E => cayley (green ω x x E)) a
  sum_cayley_reg : ∀ ω x y, IsRegulatedOn (fun E => cayley (greenSum ω x y E)) I
  sum_cayley_rep : ∀ ω x y, ∀ a ∈ I, ∀ L : ℂ,
    Tendsto (fun v : ℝ => cayley (greenSum ω x y (a + v))) (nhdsWithin 0 (Set.Ioi 0)) (nhds L) →
    cayley (greenSum ω x y a) = L
  sum_half_annulus : ∀ ω x y, ∀ a ∈ I, HalfAnnulusCauchyBound (fun E => cayley (greenSum ω x y E)) a
  /-- Spectral density identification `dμ_x / dE = π⁻¹ Im F_{xx}(E + i0)` on `I`. -/
  density_eq : ∀ ω x,
    (specMeas ω x).restrict I =
      (volume.restrict I).withDensity (fun E => ENNReal.ofReal (Real.pi⁻¹ * (green ω x x E).im))
  /-- Stretched-exponential logarithmic Orlicz integrability of Poisson approximants. -/
  c_orlicz : ℝ
  ζ_tail : ℝ
  c_orlicz_pos : 0 < c_orlicz
  ζ_tail_pos : 0 < ζ_tail
  orlicz_bound : Ω → Site → ℝ
  orlicz_bound_nonneg : ∀ ω x, 0 ≤ orlicz_bound ω x
  density_orlicz_le : ∀ ω x,
    ∫⁻ E in I, ENNReal.ofReal ((Real.pi⁻¹ * (green ω x x E).im) *
      stretchedExpLogWeight c_orlicz ζ_tail (Real.pi⁻¹ * (green ω x x E).im)) ∂volume ≤
      ENNReal.ofReal (orlicz_bound ω x)
  /-- Strengthened spatial-decay conditional path-length inputs. -/
  badPath : Site → ℕ → Set Ω
  condBadPath : Site → ℕ → Ω → ℝ
  condBadPath_exists : ∀ x ω, ∃ n, 1 ≤ n ∧ condBadPath x n ω ≤ 1 / 4
  p_prime : ℕ → ℝ
  C_tail : ℝ
  c_tail : ℝ
  n0_tail : ℕ
  C_tail_nonneg : 0 ≤ C_tail
  c_tail_pos : 0 < c_tail
  p_prime_le : ∀ n ≥ n0_tail, 0 ≤ p_prime n ∧ p_prime n ≤ 1 / 8
  condBadPath_meas : ∀ x, ∀ n ≥ 1, MeasurableSet {ω | (1 / 4 : ℝ) < condBadPath x n ω}
  condBadPath_desint : ∀ x, ∀ n ≥ 1,
    ∫⁻ ω in {ω | (1 / 4 : ℝ) < condBadPath x n ω}, ENNReal.ofReal (condBadPath x n ω) ∂μ_prob =
      μ_prob ({ω | (1 / 4 : ℝ) < condBadPath x n ω} ∩ badPath x n)
  condBadPath_eq14 : ∀ x, ∀ n ≥ n0_tail,
    μ_prob ({ω | (1 / 4 : ℝ) < condBadPath x n ω} ∩ badPath x n) ≤
      ENNReal.ofReal (p_prime n) * μ_prob {ω | (1 / 4 : ℝ) < condBadPath x n ω} +
        ENNReal.ofReal (C_tail * Real.exp (-c_tail * (n : ℝ) ^ ζ_tail))
  /-- Active-endpoint Green expansion bound at the least good path lengths `d_x, d_y`. -/
  C2_spatial : ℝ
  C2_spatial_ge2 : 2 ≤ C2_spatial
  green_long_range : ∀ ω x y, ∀ E ∈ I,
    let dx := leastPathLength (condBadPath x) (condBadPath_exists x) ω
    let dy := leastPathLength (condBadPath y) (condBadPath_exists y) ω
    4 * ((dx : ℝ) + (dy : ℝ) + 1) < dist x y →
    ∃ a b : Site, dist a x ≤ 2 * (dx : ℝ) ∧ dist b y ≤ 2 * (dy : ℝ) ∧
      ‖green ω x y E‖ ≤ C2_spatial ^ (dx + dy) * (1 + dist a b) ^ (-betaPar)
  green_short_range : ∀ ω x y, ∀ E ∈ I,
    let dx := leastPathLength (condBadPath x) (condBadPath_exists x) ω
    let dy := leastPathLength (condBadPath y) (condBadPath_exists y) ω
    dist x y ≤ 4 * ((dx : ℝ) + (dy : ℝ) + 1) →
    ‖green ω x y E‖ ≤ C2_spatial ^ (dx + dy)
  /-- Piecewise-polynomial time-evolution approximation inputs. -/
  timeEvolution : Ω → Site → Site → Set ℝ → ℝ → ℝ
  c0_time : ℝ
  Cσ_time : ℝ
  c0_time_pos : 0 < c0_time
  Cσ_time_pos : 0 < Cσ_time
  time_approx_exists : ∀ ω x y, ∀ J' ⊆ I,
    ∃ A0 A1 M0 : ℝ, ∃ j0 : ℕ, 0 ≤ A0 ∧ 0 ≤ A1 ∧ 0 ≤ M0 ∧
      (∀ u : ℝ, |u| < 1 → |timeEvolution ω x y J' u| ≤ M0) ∧
      (∀ u : ℝ, 1 ≤ |u| → ∀ j : ℕ, j0 ≤ j →
        |timeEvolution ω x y J' u| ≤
          A0 * Real.exp (-c0_time * (j : ℝ)) +
            A1 * |u|⁻¹ * Real.exp (Cσ_time * (1 + (j : ℝ)) ^ 3))

/-- **Master 3D Anderson–Bernoulli theorem under explicit hypotheses:**
Assembles three conclusions from `AssemblyHyp`:
1. **Purely AC spectrum & full support on `I`:** every site spectral measure satisfies
   `IsPurelyACOn (μ_x) I`, `(μ_x).singularPart volume I = 0`, and `0 < μ_x (Set.Ioo a b)` on
   every nonempty open subinterval `(a, b) ⊆ I`.
2. **Continuous sample Green functions & strengthened spatial decay (`β = 10⁻⁵`):** every
   `F_{xy}(E + i0)` is continuous on `I`, with `‖F_{xy}(E + i0)‖ ≤ C_x C_y (1 + dist x y)^{-β}`
   where `C_x ≥ 1` obeys the stretched-exponential tail `Pr(log C_x > n) ≤ C_1 exp(-c_1 n^ζ)`.
3. **Sub-exponential time decay & stretched-exp log-integrability:** for every pair `(x, y)` and
   subinterval `J' ⊆ I`, `|U_{xy,J'}(v)| ≤ C_{xy} exp(-c_2 (log(2 + |v|))^{1/3})` with deterministic
   `c_2 = timeDecayRate c0 Cσ > 0`, and the site spectral density has finite stretched-exponential
   logarithmic Orlicz integral on `I`. -/
theorem master_anderson3D_pure_AC_and_continuous_boundary
    {Site : Type*} [PseudoMetricSpace Site]
    {Ω : Type*} [MeasurableSpace Ω] {μ_prob : Measure Ω} [IsProbabilityMeasure μ_prob]
    (H : AssemblyHyp Site Ω μ_prob) :
    -- Part 1: Purely AC spectrum + vanishing singular part + full support on every subinterval
    (∀ ω x,
      haveI := H.haveLebDec ω x
      IsPurelyACOn (H.specMeas ω x) H.I ∧
      (H.specMeas ω x).singularPart volume H.I = 0 ∧
      (∀ a b : ℝ, a < b → Set.Ioo a b ⊆ H.I → 0 < H.specMeas ω x (Set.Ioo a b))) ∧
    -- Part 2: Continuous Green functions + spatial decay β = 10⁻⁵ + stretched-exp log C_x tail
    (∀ ω x y, ContinuousOn (H.green ω x y) H.I) ∧
    (∃ C_site : Ω → Site → ℝ, ∃ C1 c1 : ℝ, 0 < C1 ∧ 0 < c1 ∧
      (∀ ω x, 1 ≤ C_site ω x) ∧
      (∀ ω x y, ∀ E ∈ H.I,
        ‖H.green ω x y E‖ ≤ C_site ω x * C_site ω y * (1 + dist x y) ^ (-betaPar)) ∧
      (∀ x, ∀ n : ℕ,
        μ_prob {ω | (n : ℝ) < Real.log (C_site ω x)} ≤
          ENNReal.ofReal (C1 * Real.exp (-c1 * (n : ℝ) ^ H.ζ_tail)))) ∧
    -- Part 3: Sub-exponential time decay exp(-c_2 (log(2+|v|))^{1/3}) + Orlicz density finiteness
    (0 < timeDecayRate H.c0_time H.Cσ_time ∧
      (∀ ω x y, ∀ J' ⊆ H.I, ∃ Cxy : ℝ, 0 < Cxy ∧
        ∀ v : ℝ, |H.timeEvolution ω x y J' v| ≤
          Cxy * Real.exp (-(timeDecayRate H.c0_time H.Cσ_time) *
            (Real.log (2 + |v|)) ^ ((1 : ℝ) / 3))) ∧
      (∀ ω x,
        ∫⁻ E in H.I, ENNReal.ofReal ((Real.pi⁻¹ * (H.green ω x x E).im) *
          stretchedExpLogWeight H.c_orlicz H.ζ_tail (Real.pi⁻¹ * (H.green ω x x E).im)) ∂volume <
          ⊤)) := by
  -- Step 1: Continuity of all diagonal and sum-vector Green functions via Cayley + No-Jump
  have hdiag_cont : ∀ ω x, ContinuousOn (H.green ω x x) H.I := fun ω x =>
    scalar_green_continuousOn_of_regulated_no_jump H.I_open
      (fun E hE => (H.diag_im_pos ω x E hE).le)
      (H.diag_cayley_reg ω x) (H.diag_cayley_rep ω x) (H.diag_half_annulus ω x)
  have hsum_cont : ∀ ω x y, ContinuousOn (H.greenSum ω x y) H.I := fun ω x y =>
    scalar_green_continuousOn_of_regulated_no_jump H.I_open
      (H.sum_im_nonneg ω x y)
      (H.sum_cayley_reg ω x y) (H.sum_cayley_rep ω x y) (H.sum_half_annulus ω x y)
  have hgreen_cont : ∀ ω x y, ContinuousOn (H.green ω x y) H.I := fun ω x y =>
    green_polarization_continuousOn (H.polarization ω x y)
      (hdiag_cont ω x) (hdiag_cont ω y) (hsum_cont ω x y)
  -- Step 2: Part 1 — Pure AC + vanishing singular part + full support on subintervals
  have hpart1 : ∀ ω x,
      haveI := H.haveLebDec ω x
      IsPurelyACOn (H.specMeas ω x) H.I ∧
      (H.specMeas ω x).singularPart volume H.I = 0 ∧
      (∀ a b : ℝ, a < b → Set.Ioo a b ⊆ H.I → 0 < H.specMeas ω x (Set.Ioo a b)) := by
    intro ω x
    have := H.haveLebDec ω x
    have hac : IsPurelyACOn (H.specMeas ω x) H.I := pure_AC_of_density (H.density_eq ω x)
    have hsing : (H.specMeas ω x).singularPart volume H.I = 0 :=
      (isPurelyACOn_iff_singularPart_eq_zero (H.specMeas ω x) H.I).mp hac
    have hdens_cont : ContinuousOn (fun E => Real.pi⁻¹ * (H.green ω x x E).im) H.I :=
      continuousOn_const.mul (Complex.continuous_im.comp_continuousOn (hdiag_cont ω x))
    have hdens_pos : ∀ E ∈ H.I, 0 < Real.pi⁻¹ * (H.green ω x x E).im := fun E hE =>
      mul_pos (inv_pos.mpr Real.pi_pos) (H.diag_im_pos ω x E hE)
    refine ⟨hac, hsing, fun a b hab hsub => ?_⟩
    exact pos_measure_Ioo_of_pos_continuous_density hab H.I_open hsub
      hdens_cont hdens_pos (H.density_eq ω x)
  -- Step 3: Part 2 — Spatial decay constant C_x = (C2 * 10^β)^{d_x} + stretched-exp log-tail
  let C_base : ℝ := H.C2_spatial * (10 : ℝ) ^ betaPar
  have h10β_ge1 : (1 : ℝ) ≤ (10 : ℝ) ^ betaPar :=
    Real.one_le_rpow (by norm_num) betaPar_pos.le
  have hCbase_ge2 : 2 ≤ C_base := by
    dsimp only [C_base]
    nlinarith [H.C2_spatial_ge2]
  let d_site : Site → Ω → ℕ := fun x =>
    leastPathLength (H.condBadPath x) (H.condBadPath_exists x)
  let C_site : Ω → Site → ℝ := fun ω x => C_base ^ (d_site x ω)
  have hC_ge1 : ∀ ω x, 1 ≤ C_site ω x := fun ω x =>
    one_le_pow₀ (by linarith)
  have hspatial : ∀ ω x y, ∀ E ∈ H.I,
      ‖H.green ω x y E‖ ≤ C_site ω x * C_site ω y * (1 + dist x y) ^ (-betaPar) := by
    intro ω x y E hE
    exact spatial_pair_coupling_bound
      (leastPathLength_spec (H.condBadPath x) (H.condBadPath_exists x) ω).1
      (leastPathLength_spec (H.condBadPath y) (H.condBadPath_exists y) ω).1
      betaPar_pos (by linarith [H.C2_spatial_ge2])
      (H.green_long_range ω x y E hE) (H.green_short_range ω x y E hE)
  -- Construct deterministic C1, c1 independent of site x
  let n_eff : ℕ := max 1 H.n0_tail
  have hL_pos : 0 < Real.log C_base := Real.log_pos (by linarith)
  let c1 : ℝ := H.c_tail * (2 * Real.log C_base) ^ (-H.ζ_tail)
  have hc1_pos : 0 < c1 := by
    dsimp only [c1]
    have hc := H.c_tail_pos
    positivity
  let N_thr : ℝ := Real.log C_base * max ((n_eff : ℝ) + 1) 2
  let C1 : ℝ := max (8 * H.C_tail) (Real.exp (c1 * N_thr ^ H.ζ_tail)) + 1
  have hC1_pos : 0 < C1 := by
    have : 0 ≤ max (8 * H.C_tail) (Real.exp (c1 * N_thr ^ H.ζ_tail)) :=
      le_trans (mul_nonneg (by norm_num) H.C_tail_nonneg) (le_max_left _ _)
    dsimp only [C1]; linarith
  have hlog_tail : ∀ x, ∀ n : ℕ,
      μ_prob {ω | (n : ℝ) < Real.log (C_site ω x)} ≤
        ENNReal.ofReal (C1 * Real.exp (-c1 * (n : ℝ) ^ H.ζ_tail)) := by
    intro x n
    have hdx_tail : ∀ m ≥ n_eff,
        μ_prob {ω | m < d_site x ω} ≤
          ENNReal.ofReal (8 * H.C_tail * Real.exp (-H.c_tail * (m : ℝ) ^ H.ζ_tail)) := by
      intro m hm
      exact spatial_path_length_tail_bound μ_prob (H.badPath x) (H.condBadPath x)
        (H.condBadPath_exists x) H.C_tail_nonneg H.p_prime_le
        (H.condBadPath_meas x) (H.condBadPath_desint x) (H.condBadPath_eq14 x)
        (le_trans (le_max_left 1 H.n0_tail) hm) (le_trans (le_max_right 1 H.n0_tail) hm)
    -- Apply same two-regime bound directly using deterministic C1, c1
    by_cases hbig : N_thr ≤ (n : ℝ)
    · let m : ℕ := Nat.floor ((n : ℝ) / Real.log C_base)
      have hdiv_ge : max ((n_eff : ℝ) + 1) 2 ≤ (n : ℝ) / Real.log C_base :=
        (le_div_iff₀ hL_pos).mpr (by dsimp only [N_thr] at hbig; linarith)
      have hm_ge : n_eff ≤ m := Nat.le_floor (by linarith [le_max_left ((n_eff : ℝ) + 1) 2])
      have hm_lower : (n : ℝ) / (2 * Real.log C_base) ≤ (m : ℝ) := by
        have hfl : (n : ℝ) / Real.log C_base - 1 < (m : ℝ) := Nat.sub_one_lt_floor _
        have h2 : (2 : ℝ) ≤ (n : ℝ) / Real.log C_base := le_trans (le_max_right _ _) hdiv_ge
        have : (n : ℝ) / (2 * Real.log C_base) = ((n : ℝ) / Real.log C_base) / 2 := by ring
        linarith
      have hsub : {ω | (n : ℝ) < Real.log (C_site ω x)} ⊆ {ω | m < d_site x ω} := by
        intro ω hω
        change (n : ℝ) < Real.log (C_base ^ (d_site x ω)) at hω
        rw [Real.log_pow] at hω
        have hlt_real : (n : ℝ) / Real.log C_base < (d_site x ω : ℝ) := (div_lt_iff₀ hL_pos).mpr hω
        have hm_le : (m : ℝ) ≤ (n : ℝ) / Real.log C_base := Nat.floor_le (by positivity)
        exact_mod_cast lt_of_le_of_lt hm_le hlt_real
      have hpow_ge : (2 * Real.log C_base) ^ (-H.ζ_tail) * (n : ℝ) ^ H.ζ_tail ≤
          (m : ℝ) ^ H.ζ_tail := by
        have h1 : ((n : ℝ) / (2 * Real.log C_base)) ^ H.ζ_tail ≤ (m : ℝ) ^ H.ζ_tail :=
          Real.rpow_le_rpow (by positivity) hm_lower H.ζ_tail_pos.le
        have h2 : ((n : ℝ) / (2 * Real.log C_base)) ^ H.ζ_tail =
            (2 * Real.log C_base) ^ (-H.ζ_tail) * (n : ℝ) ^ H.ζ_tail := by
          rw [div_eq_mul_inv, Real.mul_rpow (Nat.cast_nonneg n) (inv_nonneg.mpr (by positivity)),
            Real.inv_rpow (by positivity), Real.rpow_neg (by positivity), mul_comm]
        linarith
      have hC0_le : 8 * H.C_tail ≤ C1 := by
        have : 8 * H.C_tail ≤ max (8 * H.C_tail) (Real.exp (c1 * N_thr ^ H.ζ_tail)) :=
          le_max_left _ _
        dsimp only [C1]; linarith
      calc μ_prob {ω | (n : ℝ) < Real.log (C_site ω x)}
          ≤ μ_prob {ω | m < d_site x ω} := measure_mono hsub
        _ ≤ ENNReal.ofReal (8 * H.C_tail * Real.exp (-H.c_tail * (m : ℝ) ^ H.ζ_tail)) :=
            hdx_tail m hm_ge
        _ ≤ ENNReal.ofReal (C1 * Real.exp (-c1 * (n : ℝ) ^ H.ζ_tail)) := by
            apply ENNReal.ofReal_le_ofReal
            refine mul_le_mul hC0_le (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le hC1_pos.le
            dsimp only [c1]; nlinarith [H.c_tail_pos]
    · push Not at hbig
      have hpow_le : (n : ℝ) ^ H.ζ_tail ≤ N_thr ^ H.ζ_tail :=
        Real.rpow_le_rpow (Nat.cast_nonneg n) hbig.le H.ζ_tail_pos.le
      have h1_le : (1 : ℝ) ≤ C1 * Real.exp (-c1 * (n : ℝ) ^ H.ζ_tail) := by
        have hexp_ge : Real.exp (c1 * N_thr ^ H.ζ_tail) * Real.exp (-c1 * (n : ℝ) ^ H.ζ_tail) ≥ 1 := by
          rw [← Real.exp_add]
          exact Real.one_le_exp (by nlinarith)
        have hC1_ge : Real.exp (c1 * N_thr ^ H.ζ_tail) ≤ C1 := by
          have : Real.exp (c1 * N_thr ^ H.ζ_tail) ≤
              max (8 * H.C_tail) (Real.exp (c1 * N_thr ^ H.ζ_tail)) := le_max_right _ _
          dsimp only [C1]; linarith
        exact le_trans hexp_ge (mul_le_mul_of_nonneg_right hC1_ge (Real.exp_pos _).le)
      calc μ_prob {ω | (n : ℝ) < Real.log (C_site ω x)}
          ≤ μ_prob Set.univ := measure_mono (Set.subset_univ _)
        _ = 1 := measure_univ
        _ = ENNReal.ofReal 1 := ENNReal.ofReal_one.symm
        _ ≤ ENNReal.ofReal (C1 * Real.exp (-c1 * (n : ℝ) ^ H.ζ_tail)) :=
            ENNReal.ofReal_le_ofReal h1_le
  -- Step 4: Part 3 — Sub-exponential time decay & Orlicz finiteness
  have htime : ∀ ω x y, ∀ J' ⊆ H.I, ∃ Cxy : ℝ, 0 < Cxy ∧
      ∀ v : ℝ, |H.timeEvolution ω x y J' v| ≤
        Cxy * Real.exp (-(timeDecayRate H.c0_time H.Cσ_time) *
          (Real.log (2 + |v|)) ^ ((1 : ℝ) / 3)) := by
    intro ω x y J' hJ'
    obtain ⟨A0, A1, M0, j0, hA0, hA1, hM0, hsmall, happrox⟩ := H.time_approx_exists ω x y J' hJ'
    exact (subexp_time_decay_opt hA0 hA1 hM0 H.c0_time_pos H.Cσ_time_pos hsmall happrox)
  have horlicz_fin : ∀ ω x,
      ∫⁻ E in H.I, ENNReal.ofReal ((Real.pi⁻¹ * (H.green ω x x E).im) *
        stretchedExpLogWeight H.c_orlicz H.ζ_tail (Real.pi⁻¹ * (H.green ω x x E).im)) ∂volume <
        ⊤ := fun ω x =>
    lt_of_le_of_lt (H.density_orlicz_le ω x) ENNReal.ofReal_lt_top
  exact ⟨hpart1, hgreen_cont, ⟨C_site, C1, c1, hC1_pos, hc1_pos, hC_ge1, hspatial, hlog_tail⟩,
    ⟨timeDecayRate_pos H.c0_time_pos H.Cσ_time_pos, htime, horlicz_fin⟩⟩

end

end AndersonTools.Freedman
