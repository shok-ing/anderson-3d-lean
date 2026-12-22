import AndersonTools.Defs
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.MeanInequalities
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Matrix.Diagonal
import Mathlib.Data.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic

/-!
# Deterministic Replay, Phase Gauge, Dual Forms, Metric & Reset Algebra

Formalizes the algebraic, combinatorial, matrix, Schur-complement, cylinder-counting,
metric-induction, and geometric-series foundations for 3D Anderson–Bernoulli
purely absolutely continuous spectrum:

1. **Exact Binary Flip Martingale & Clock Scheme**:
   `t_j = λ_m² q^j`, `λ_m² = σ² / (1 - q^m)`, `p_n = (1 - √((1 - q^n)/(1 - q^{n+1}))) / 2`,
   exact single-step and multi-step martingale identities, conditional variance `w t_n`,
   and conservation `a_n² + t_n = λ_m²`.
2. **Finite Cylinder-Counting Lemma & Stretched-Exponential Absorption**:
   finite interval partitions and common-refinement cell bounds, layered DAG recurrence
   `T_v = B_v (1 + ∑_{w → v} T_w)`, finite product spaces, adaptive branch trees with
   exact cylinder-membership characterization (zero sibling leakage), expectation-count
   identity, simultaneous failure bound, `log T_v ≤ C_w (1 + z_j)^3` tree growth,
   and explicit stretched-exponential absorption.
3. **Common Phase Gauge & Two-Port Schur Elimination**:
   Woodbury / Sherman–Morrison / Schur complement identities, diagonal congruence
   commutation with Schur elimination, two-port duplication `Q`, shifted-ball
   invariance, Möbius contractions and shifted-cap margin `w(1-ρ)(2ρ-1) > 0`,
   and two-phase geometric decay recurrence.
4. **Two-Port Dual Form & Cubic Return**:
   exact port-duality decomposition `|z₁|²/w + |z₂|²/q - |z₁+z₂|² = |q z₁ - w z₂|²/(wq) ≥ 0`,
   sharp diagonal propagation and strict port-duality slack `(q^k - q) t^k > 0`,
   and cubic-return algebraic extraction `⟨f, A f⟩`.
5. **Collapsed Terminal Metric, Geometric Shell Sums & Reset Algebra**:

   graph-path collapsed terminal metric group-addition induction, geometric shell-sum
   convergence `∑ t_j^θ ≤ t_0^θ / (1 - q^θ)`, exact coupled/auxiliary reset algebra
   including `Im(r_i / A_i) = (1 + t |r_i|²) Im(r_i) / |A_i|²`, Ward identity, coupled
   Jacobian identity, and Neumann series algebra `(I - K)⁻¹ = (1/2) ∑ B^j`.
-/

namespace AndersonTools.Replay

open scoped BigOperators Matrix ComplexOrder

noncomputable section

/-!
================================================================================
## Section 1: Exact Binary Flip Martingale & Clock Scheme
================================================================================
-/

section BinaryFlipMartingale

/-- Variance normalization `λ_m² = σ² / (1 - q^m)` for horizon `m`. -/
def lambdaSq (σ q : ℝ) (m : ℕ) : ℝ :=
  σ ^ 2 / (1 - q ^ m)

/-- Geometric clock `t_j = t₀ q^j`. -/
def clock (t0 q : ℝ) (j : ℕ) : ℝ :=
  t0 * q ^ j

/-- Horizon-normalized clock `t_j = λ_m² q^j`. -/
def clockM (σ q : ℝ) (m j : ℕ) : ℝ :=
  lambdaSq σ q m * q ^ j

/-- Logarithmic clock variable `z_j = log(1 / t_j)`. -/
def logClock (t : ℝ) : ℝ :=
  Real.log (1 / t)

/-- Nonzero report magnitude `|a_n| = √(λ_m² (1 - q^n))`. -/
def reportMag (σ q : ℝ) (m n : ℕ) : ℝ :=
  Real.sqrt (lambdaSq σ q m * (1 - q ^ n))

/-- Signed report value `a_n = s · |a_n|` for sign `s ∈ {-1, 1}`. -/
def reportVal (σ q : ℝ) (m n : ℕ) (s : ℝ) : ℝ :=
  s * reportMag σ q m n

/-- Binary flip probability `p_n = (1 - √((1 - q^n)/(1 - q^{n+1}))) / 2`. -/
def flipProb (q : ℝ) (n : ℕ) : ℝ :=
  (1 - Real.sqrt ((1 - q ^ n) / (1 - q ^ (n + 1)))) / 2

/-- One-step conditional expectation `E[a_{n+1} | a_n]` under the flip kernel. -/
def condExpNext (σ q : ℝ) (m n : ℕ) (s : ℝ) : ℝ :=
  (1 - flipProb q n) * reportVal σ q m (n + 1) s +
    flipProb q n * reportVal σ q m (n + 1) (-s)

/-- One-step conditional second moment `E[a_{n+1}² | a_n]`. -/
def condSqNext (σ q : ℝ) (m n : ℕ) (s : ℝ) : ℝ :=
  (1 - flipProb q n) * (reportVal σ q m (n + 1) s) ^ 2 +
    flipProb q n * (reportVal σ q m (n + 1) (-s)) ^ 2

/-- One-step conditional variance `E[(a_{n+1} - a_n)² | a_n]`. -/
def condVarNext (σ q : ℝ) (m n : ℕ) (s : ℝ) : ℝ :=
  (1 - flipProb q n) * (reportVal σ q m (n + 1) s - reportVal σ q m n s) ^ 2 +
    flipProb q n * (reportVal σ q m (n + 1) (-s) - reportVal σ q m n s) ^ 2

lemma one_sub_pow_pos {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {n : ℕ} (hn : 0 < n) :
    0 < 1 - q ^ n := by
  have hlt : q ^ n < 1 := pow_lt_one₀ hq0.le hq1 (Nat.ne_of_gt hn)
  linarith

lemma one_sub_pow_nonneg {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (n : ℕ) :
    0 ≤ 1 - q ^ n := by
  have hle : q ^ n ≤ 1 := pow_le_one₀ hq0 hq1
  linarith

lemma one_sub_pow_lt_succ {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (n : ℕ) :
    1 - q ^ n < 1 - q ^ (n + 1) := by
  have hpos : 0 < q ^ n := pow_pos hq0 n
  have hlt : q ^ (n + 1) < q ^ n := by
    rw [pow_succ]
    nlinarith
  linarith

lemma lambdaSq_pos {σ q : ℝ} (hσ : 0 < σ) (hq0 : 0 < q) (hq1 : q < 1) {m : ℕ} (hm : 0 < m) :
    0 < lambdaSq σ q m := by
  unfold lambdaSq
  exact div_pos (sq_pos_of_pos hσ) (one_sub_pow_pos hq0 hq1 hm)

lemma lambdaSq_nonneg {σ q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {m : ℕ} (hm : 0 < m) :
    0 ≤ lambdaSq σ q m := by
  unfold lambdaSq
  exact div_nonneg (sq_nonneg σ) (one_sub_pow_pos hq0 hq1 hm).le

lemma lambdaSq_ge_sq {σ q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {m : ℕ} (hm : 0 < m) :
    σ ^ 2 ≤ lambdaSq σ q m := by
  unfold lambdaSq
  have hden : 0 < 1 - q ^ m := one_sub_pow_pos hq0 hq1 hm
  have hle : 1 - q ^ m ≤ 1 := by
    have : 0 ≤ q ^ m := pow_nonneg hq0.le m
    linarith
  rw [le_div_iff₀ hden]
  nlinarith [sq_nonneg σ]

lemma lambdaSq_le_four_sq {σ q : ℝ} {m : ℕ} (hqm : q ^ m ≤ 3 / 4) :
    lambdaSq σ q m ≤ 4 * σ ^ 2 := by
  unfold lambdaSq
  have hden : (1 : ℝ) / 4 ≤ 1 - q ^ m := by linarith
  have hpos : 0 < 1 - q ^ m := by linarith
  rw [div_le_iff₀ hpos]
  nlinarith [sq_nonneg σ]

lemma sqrt_lambdaSq_le_two_sigma {σ q : ℝ} (hσ : 0 ≤ σ) {m : ℕ} (hqm : q ^ m ≤ 3 / 4) :
    Real.sqrt (lambdaSq σ q m) ≤ 2 * σ := by
  calc
    Real.sqrt (lambdaSq σ q m) ≤ Real.sqrt (4 * σ ^ 2) :=
      Real.sqrt_le_sqrt (lambdaSq_le_four_sq hqm)
    _ = Real.sqrt ((2 * σ) ^ 2) := by ring_nf
    _ = 2 * σ := Real.sqrt_sq (by linarith)

lemma clockM_zero (σ q : ℝ) (m : ℕ) : clockM σ q m 0 = lambdaSq σ q m := by
  simp [clockM]

lemma clockM_succ (σ q : ℝ) (m j : ℕ) : clockM σ q m (j + 1) = q * clockM σ q m j := by
  unfold clockM
  rw [pow_succ]
  ring

lemma clockM_pos {σ q : ℝ} (hσ : 0 < σ) (hq0 : 0 < q) (hq1 : q < 1) {m : ℕ} (hm : 0 < m)
    (j : ℕ) : 0 < clockM σ q m j :=
  mul_pos (lambdaSq_pos hσ hq0 hq1 hm) (pow_pos hq0 j)

lemma reportMag_nonneg (σ q : ℝ) (m n : ℕ) : 0 ≤ reportMag σ q m n :=
  Real.sqrt_nonneg _

lemma reportMag_sq {σ q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {m : ℕ} (hm : 0 < m) (n : ℕ) :
    (reportMag σ q m n) ^ 2 = lambdaSq σ q m * (1 - q ^ n) := by
  unfold reportMag
  exact Real.sq_sqrt (mul_nonneg (lambdaSq_nonneg hq0 hq1 hm) (one_sub_pow_nonneg hq0.le hq1.le n))

/-- Exact energy-clock conservation `a_n² + t_n = λ_m²`. -/
theorem reportVal_sq_add_clockM {σ q s : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {m : ℕ} (hm : 0 < m) (n : ℕ) (hs : s ^ 2 = 1) :
    (reportVal σ q m n s) ^ 2 + clockM σ q m n = lambdaSq σ q m := by
  unfold reportVal clockM
  rw [mul_pow, hs, one_mul, reportMag_sq hq0 hq1 hm n]
  ring

/-- At the final step `n = m`, the report magnitude equals the exact physical amplitude `σ`. -/
theorem reportMag_terminal {σ q : ℝ} (hσ : 0 ≤ σ) (hq0 : 0 < q) (hq1 : q < 1)
    {m : ℕ} (hm : 0 < m) :
    reportMag σ q m m = σ := by
  unfold reportMag lambdaSq
  have hne : 1 - q ^ m ≠ 0 := (one_sub_pow_pos hq0 hq1 hm).ne'
  rw [div_mul_cancel₀ _ hne]
  exact Real.sqrt_sq hσ

theorem reportVal_terminal_sq {σ q s : ℝ} (hσ : 0 ≤ σ) (hq0 : 0 < q) (hq1 : q < 1)
    {m : ℕ} (hm : 0 < m) (hs : s ^ 2 = 1) :
    (reportVal σ q m m s) ^ 2 = σ ^ 2 := by
  unfold reportVal
  rw [reportMag_terminal hσ hq0 hq1 hm, mul_pow, hs, one_mul]

/-- Exact identity `1 - 2 p_n = √((1 - q^n)/(1 - q^{n+1}))`. -/
theorem one_sub_two_flipProb (q : ℝ) (n : ℕ) :
    1 - 2 * flipProb q n = Real.sqrt ((1 - q ^ n) / (1 - q ^ (n + 1))) := by
  unfold flipProb
  ring

/-- Flip probability lies in `[0, 1/2]` for all `n` and `0 < q < 1`. -/
theorem flipProb_bounds {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (n : ℕ) :
    0 ≤ flipProb q n ∧ flipProb q n ≤ 1 / 2 := by
  have hnum_nonneg : 0 ≤ 1 - q ^ n := one_sub_pow_nonneg hq0.le hq1.le n
  have hden_pos : 0 < 1 - q ^ (n + 1) := one_sub_pow_pos hq0 hq1 (Nat.succ_pos n)
  have hlt : 1 - q ^ n < 1 - q ^ (n + 1) := one_sub_pow_lt_succ hq0 hq1 n
  have hratio_le : (1 - q ^ n) / (1 - q ^ (n + 1)) ≤ 1 := (div_le_one hden_pos).2 hlt.le
  have hsqrt_le : Real.sqrt ((1 - q ^ n) / (1 - q ^ (n + 1))) ≤ 1 := by
    calc
      Real.sqrt ((1 - q ^ n) / (1 - q ^ (n + 1))) ≤ Real.sqrt 1 := Real.sqrt_le_sqrt hratio_le
      _ = 1 := Real.sqrt_one
  have hsqrt_nonneg : 0 ≤ Real.sqrt ((1 - q ^ n) / (1 - q ^ (n + 1))) := Real.sqrt_nonneg _
  unfold flipProb
  constructor <;> linarith

/-- Strict bounds `0 < p_n < 1/2` for all `n ≥ 1` and `0 < q < 1`. -/
theorem flipProb_strict_bounds {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {n : ℕ} (hn : 0 < n) :
    0 < flipProb q n ∧ flipProb q n < 1 / 2 := by
  have hnum_pos : 0 < 1 - q ^ n := one_sub_pow_pos hq0 hq1 hn
  have hden_pos : 0 < 1 - q ^ (n + 1) := one_sub_pow_pos hq0 hq1 (Nat.succ_pos n)
  have hlt : 1 - q ^ n < 1 - q ^ (n + 1) := one_sub_pow_lt_succ hq0 hq1 n
  have hratio_pos : 0 < (1 - q ^ n) / (1 - q ^ (n + 1)) := div_pos hnum_pos hden_pos
  have hratio_lt : (1 - q ^ n) / (1 - q ^ (n + 1)) < 1 := (div_lt_one hden_pos).2 hlt
  have hsqrt_pos : 0 < Real.sqrt ((1 - q ^ n) / (1 - q ^ (n + 1))) := Real.sqrt_pos.2 hratio_pos
  have hsqrt_lt : Real.sqrt ((1 - q ^ n) / (1 - q ^ (n + 1))) < 1 := by
    calc
      Real.sqrt ((1 - q ^ n) / (1 - q ^ (n + 1))) < Real.sqrt 1 :=
        Real.sqrt_lt_sqrt hratio_pos.le hratio_lt
      _ = 1 := Real.sqrt_one
  unfold flipProb
  constructor <;> linarith

/-- Ratio identity `(1 - 2 p_n) · |a_{n+1}| = |a_n|`. -/
theorem one_sub_two_flipProb_mul_reportMag {σ q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {m : ℕ} (hm : 0 < m) (n : ℕ) :
    (1 - 2 * flipProb q n) * reportMag σ q m (n + 1) = reportMag σ q m n := by
  rw [one_sub_two_flipProb]
  unfold reportMag
  have hlam : 0 ≤ lambdaSq σ q m := lambdaSq_nonneg hq0 hq1 hm
  have hnum : 0 ≤ 1 - q ^ n := one_sub_pow_nonneg hq0.le hq1.le n
  have hden : 0 < 1 - q ^ (n + 1) := one_sub_pow_pos hq0 hq1 (Nat.succ_pos n)
  rw [← Real.sqrt_mul (div_nonneg hnum hden.le)]
  congr 1
  field_simp [hden.ne']

/-- Exact one-step martingale conditional expectation `E[a_{n+1} | a_n] = a_n`. -/
theorem condExpNext_eq {σ q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {m : ℕ} (hm : 0 < m) (n : ℕ) (s : ℝ) :
    condExpNext σ q m n s = reportVal σ q m n s := by
  unfold condExpNext reportVal
  have hlin :
      (1 - flipProb q n) * (s * reportMag σ q m (n + 1)) +
        flipProb q n * (-s * reportMag σ q m (n + 1)) =
      s * ((1 - 2 * flipProb q n) * reportMag σ q m (n + 1)) := by ring
  rw [hlin, one_sub_two_flipProb_mul_reportMag hq0 hq1 hm n]

/-- Exact one-step conditional second moment `E[a_{n+1}² | a_n] = a_{n+1}²`. -/
theorem condSqNext_eq (σ q : ℝ) (m n : ℕ) (s : ℝ) :
    condSqNext σ q m n s = (reportVal σ q m (n + 1) s) ^ 2 := by
  unfold condSqNext reportVal
  ring

/-- Exact one-step conditional variance `Var(a_{n+1} | a_n) = w · t_n` with `w = 1 - q`. -/
theorem condVarNext_eq {σ q s : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {m : ℕ} (hm : 0 < m) (n : ℕ) (hs : s ^ 2 = 1) :
    condVarNext σ q m n s = (1 - q) * clockM σ q m n := by
  have hexp :
      condVarNext σ q m n s =
        condSqNext σ q m n s - 2 * reportVal σ q m n s * condExpNext σ q m n s +
          (reportVal σ q m n s) ^ 2 := by
    unfold condVarNext condSqNext condExpNext
    ring
  rw [hexp, condSqNext_eq, condExpNext_eq hq0 hq1 hm n s]
  have hdiff :
      (reportVal σ q m (n + 1) s) ^ 2 - 2 * reportVal σ q m n s * reportVal σ q m n s +
        (reportVal σ q m n s) ^ 2 =
      (reportVal σ q m (n + 1) s) ^ 2 - (reportVal σ q m n s) ^ 2 := by ring
  rw [hdiff]
  unfold reportVal clockM
  rw [mul_pow, hs, one_mul, mul_pow, hs, one_mul,
    reportMag_sq hq0 hq1 hm (n + 1), reportMag_sq hq0 hq1 hm n, pow_succ]
  ring

/-- Telescoping sum of conditional variances across steps `n .. b - 1` equals `t_n - t_b`. -/
theorem sum_step_variances_Ico (σ q : ℝ) (m n b : ℕ) (hnb : n ≤ b) :
    ∑ k ∈ Finset.Ico n b, (1 - q) * clockM σ q m k =
      clockM σ q m n - clockM σ q m b := by
  have hterm : ∀ k : ℕ, (1 - q) * clockM σ q m k = clockM σ q m k - clockM σ q m (k + 1) := by
    intro k
    rw [clockM_succ]
    ring
  simp_rw [hterm]
  induction b, hnb using Nat.le_induction with
  | base => simp
  | succ k hnk ih =>
    rw [Finset.sum_Ico_succ_top hnk, ih]
    ring

/-- Full variance budget across `0 .. m - 1` equals exact physical variance `σ²`. -/
theorem sum_step_variances_total {σ q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {m : ℕ} (hm : 0 < m) :
    ∑ k ∈ Finset.range m, (1 - q) * clockM σ q m k = σ ^ 2 := by
  rw [← Nat.Ico_zero_eq_range, sum_step_variances_Ico σ q m 0 m (Nat.zero_le m), clockM_zero]
  unfold clockM lambdaSq
  have hne : 1 - q ^ m ≠ 0 := (one_sub_pow_pos hq0 hq1 hm).ne'
  field_simp [hne]

/-- Sign value `±1` of a boolean (`false ↦ +1`, `true ↦ -1`). -/
def signVal (b : Bool) : ℝ :=
  if b then -1 else 1

lemma signVal_sq (b : Bool) : (signVal b) ^ 2 = 1 := by
  cases b <;> simp [signVal]

lemma signVal_xor (b c : Bool) : signVal (xor b c) = signVal b * signVal c := by
  cases b <;> cases c <;> simp [signVal]

/-- Single-step flip kernel weight on `Bool` (`true` = flip, `false` = stay). -/
def flipStepWeight (q : ℝ) (n : ℕ) (b : Bool) : ℝ :=
  if b then flipProb q n else 1 - flipProb q n

lemma flipStepWeight_sum (q : ℝ) (n : ℕ) :
    ∑ b : Bool, flipStepWeight q n b = 1 := by
  simp [flipStepWeight]

lemma flipStepWeight_nonneg {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (n : ℕ) (b : Bool) :
    0 ≤ flipStepWeight q n b := by
  have hb := flipProb_bounds hq0 hq1 n
  cases b <;> simp [flipStepWeight] <;> linarith

/-- Cumulative sign after applying a `k`-step flip trajectory `flips : Fin k → Bool`. -/
def foldSign : {k : ℕ} → Bool → (Fin k → Bool) → Bool
  | 0, s0, _ => s0
  | _ + 1, s0, flips => foldSign (xor s0 (flips 0)) (fun i => flips i.succ)

/-- Exact product weight of a `k`-step binary flip trajectory starting at stage `n0`. -/
def pathWeight (q : ℝ) (n0 : ℕ) : {k : ℕ} → (Fin k → Bool) → ℝ
  | 0, _ => 1
  | _ + 1, flips => flipStepWeight q n0 (flips 0) * pathWeight q (n0 + 1) (fun i => flips i.succ)

/-- Sum over `Fin (k + 1) → Bool` decomposes cleanly into head bit and tail trajectory. -/
private lemma sum_fin_succ_bool {k : ℕ} (f : (Fin (k + 1) → Bool) → ℝ) :
    ∑ flips : Fin (k + 1) → Bool, f flips =
      ∑ b : Bool, ∑ tail : Fin k → Bool, f (Fin.cons b tail) := by
  rw [← Fintype.sum_prod_type']
  refine Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (k + 1) => Bool)).symm _ _ ?_
  intro flips
  simp [Fin.consEquiv]

lemma pathWeight_nonneg {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (n0 : ℕ) :
    ∀ {k : ℕ} (flips : Fin k → Bool), 0 ≤ pathWeight q n0 flips
  | 0, _ => by simp [pathWeight]
  | _ + 1, flips =>
    mul_nonneg (flipStepWeight_nonneg hq0 hq1 n0 (flips 0))
      (pathWeight_nonneg hq0 hq1 (n0 + 1) (fun i => flips i.succ))

/-- Total mass of the `k`-step flip trajectory distribution is identically `1`. -/
theorem sum_pathWeight_eq_one (q : ℝ) :
    ∀ (k n0 : ℕ), ∑ flips : Fin k → Bool, pathWeight q n0 flips = 1
  | 0, _ => by simp [pathWeight]
  | k + 1, n0 => by
    rw [sum_fin_succ_bool]
    simp_rw [pathWeight, Fin.cons_zero, Fin.cons_succ, ← Finset.mul_sum,
      sum_pathWeight_eq_one q k (n0 + 1), mul_one]
    exact flipStepWeight_sum q n0

/-- Multi-step martingale expectation: `E[a_{n0 + k} | a_{n0}] = a_{n0}` over all binary paths. -/
theorem multiStep_martingale_exp {σ q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {m : ℕ} (hm : 0 < m) :
    ∀ (k n0 : ℕ) (s0 : Bool),
      ∑ flips : Fin k → Bool,
          pathWeight q n0 flips * reportVal σ q m (n0 + k) (signVal (foldSign s0 flips)) =
        reportVal σ q m n0 (signVal s0)
  | 0, n0, s0 => by simp [pathWeight, foldSign]
  | k + 1, n0, s0 => by
    rw [sum_fin_succ_bool]
    have hstep : ∀ b : Bool,
        ∑ tail : Fin k → Bool,
            pathWeight q n0 (Fin.cons b tail) *
              reportVal σ q m (n0 + (k + 1)) (signVal (foldSign s0 (Fin.cons b tail))) =
          flipStepWeight q n0 b * reportVal σ q m (n0 + 1) (signVal (xor s0 b)) := by
      intro b
      simp_rw [pathWeight, foldSign, Fin.cons_zero, Fin.cons_succ, mul_assoc, ← Finset.mul_sum]
      have hidx : n0 + (k + 1) = (n0 + 1) + k := by omega
      rw [hidx, multiStep_martingale_exp hq0 hq1 hm k (n0 + 1) (xor s0 b)]
    simp_rw [hstep]
    rw [Fintype.sum_bool]
    have hxfalse : signVal (xor s0 false) = signVal s0 := by simp
    have hxtrue : signVal (xor s0 true) = -signVal s0 := by cases s0 <;> simp [signVal]
    rw [hxfalse, hxtrue]
    have heq :
        flipStepWeight q n0 true * reportVal σ q m (n0 + 1) (-signVal s0) +
          flipStepWeight q n0 false * reportVal σ q m (n0 + 1) (signVal s0) =
        condExpNext σ q m n0 (signVal s0) := by
      simp [flipStepWeight, condExpNext]
      ring
    rw [heq, condExpNext_eq hq0 hq1 hm n0 (signVal s0)]

/-- Multi-step conditional quadratic variation: `E[(a_{n0 + k} - a_{n0})² | a_{n0}] = t_{n0} - t_{n0 + k}`. -/
theorem multiStep_martingale_var {σ q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {m : ℕ} (hm : 0 < m)
    (k n0 : ℕ) (s0 : Bool) :
    ∑ flips : Fin k → Bool,
        pathWeight q n0 flips *
          (reportVal σ q m (n0 + k) (signVal (foldSign s0 flips)) -
            reportVal σ q m n0 (signVal s0)) ^ 2 =
      clockM σ q m n0 - clockM σ q m (n0 + k) := by
  have hexp : ∀ flips : Fin k → Bool,
      pathWeight q n0 flips *
          (reportVal σ q m (n0 + k) (signVal (foldSign s0 flips)) -
            reportVal σ q m n0 (signVal s0)) ^ 2 =
        pathWeight q n0 flips * (reportMag σ q m (n0 + k)) ^ 2 -
          2 * reportVal σ q m n0 (signVal s0) *
            (pathWeight q n0 flips *
              reportVal σ q m (n0 + k) (signVal (foldSign s0 flips))) +
          pathWeight q n0 flips * (reportMag σ q m n0) ^ 2 := by
    intro flips
    have h1 : (reportVal σ q m (n0 + k) (signVal (foldSign s0 flips))) ^ 2 =
        (reportMag σ q m (n0 + k)) ^ 2 := by
      unfold reportVal
      rw [mul_pow, signVal_sq, one_mul]
    have h2 : (reportVal σ q m n0 (signVal s0)) ^ 2 = (reportMag σ q m n0) ^ 2 := by
      unfold reportVal
      rw [mul_pow, signVal_sq, one_mul]
    linear_combination pathWeight q n0 flips * (h1 + h2)
  simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
    ← Finset.mul_sum, sum_pathWeight_eq_one q k n0, one_mul,
    multiStep_martingale_exp hq0 hq1 hm k n0 s0]
  have hval2 : (reportVal σ q m n0 (signVal s0)) ^ 2 = (reportMag σ q m n0) ^ 2 := by
    unfold reportVal
    rw [mul_pow, signVal_sq, one_mul]
  have hlin :
      (reportMag σ q m (n0 + k)) ^ 2 -
        2 * reportVal σ q m n0 (signVal s0) * reportVal σ q m n0 (signVal s0) +
        (reportMag σ q m n0) ^ 2 =
      (reportMag σ q m (n0 + k)) ^ 2 - (reportMag σ q m n0) ^ 2 := by
    nlinarith [hval2]
  rw [hlin, reportMag_sq hq0 hq1 hm (n0 + k), reportMag_sq hq0 hq1 hm n0]
  unfold clockM
  ring

end BinaryFlipMartingale

/-!
================================================================================
## Section 2: Finite Cylinder-Counting Lemma, DAG Recurrence & Stretched-Exp Absorption

================================================================================
-/

section CylinderCounting

/-! ### 2A. Finite Interval Partitions & Common-Refinement Cell Count Bounds -/

/-- Number of open subintervals (cells) created by a finite set of interior cut points. -/
def cellCount (cuts : Finset ℝ) : ℕ :=
  cuts.card + 1

/-- Cell rank of a point `x : ℝ` with respect to cut set `cuts`: number of cuts strictly left of `x`. -/
def cutRank (cuts : Finset ℝ) (x : ℝ) : ℕ :=
  (cuts.filter (· < x)).card

/-- Two points lie in the same cell of `cuts` iff no cut separates them on the left. -/
def sameCell (cuts : Finset ℝ) (x y : ℝ) : Prop :=
  ∀ c ∈ cuts, c < x ↔ c < y

lemma cutRank_lt_cellCount (cuts : Finset ℝ) (x : ℝ) :
    cutRank cuts x < cellCount cuts := by
  unfold cutRank cellCount
  exact Nat.lt_succ_of_le (Finset.card_filter_le cuts (· < x))

lemma sameCell_iff_cutRank_eq (cuts : Finset ℝ) (x y : ℝ) :
    sameCell cuts x y ↔ cutRank cuts x = cutRank cuts y := by
  constructor
  · intro h
    unfold cutRank
    congr 1
    ext c
    simp only [Finset.mem_filter]
    exact and_congr_right (h c)
  · intro h
    unfold cutRank at h
    rcases le_total x y with hxy | hyx
    · have hsub : cuts.filter (· < x) ⊆ cuts.filter (· < y) := by
        intro c hc
        simp only [Finset.mem_filter] at hc ⊢
        exact ⟨hc.1, lt_of_lt_of_le hc.2 hxy⟩
      have heq := Finset.eq_of_subset_of_card_le hsub h.ge
      intro c hc
      have hmem : c ∈ cuts.filter (· < x) ↔ c ∈ cuts.filter (· < y) := by rw [heq]
      simpa [Finset.mem_filter, hc] using hmem
    · have hsub : cuts.filter (· < y) ⊆ cuts.filter (· < x) := by
        intro c hc
        simp only [Finset.mem_filter] at hc ⊢
        exact ⟨hc.1, lt_of_lt_of_le hc.2 hyx⟩
      have heq := Finset.eq_of_subset_of_card_le hsub h.le
      intro c hc
      have hmem : c ∈ cuts.filter (· < x) ↔ c ∈ cuts.filter (· < y) := by rw [heq]
      simpa [Finset.mem_filter, hc] using hmem

lemma sameCell_of_subset {S₁ S₂ : Finset ℝ} (hsub : S₁ ⊆ S₂) {x y : ℝ}
    (h : sameCell S₂ x y) : sameCell S₁ x y :=
  fun c hc => h c (hsub hc)

/-- Common refinement cell bound: `#(cells of ⋃_{i ∈ P} S_i) ≤ 1 + ∑_{i ∈ P} #(S_i)`. -/
theorem cellCount_biUnion_le_one_add_sum_card {ι : Type*} (P : Finset ι) (S : ι → Finset ℝ) :
    cellCount (P.biUnion S) ≤ 1 + ∑ i ∈ P, (S i).card := by
  unfold cellCount
  have hcard : (P.biUnion S).card ≤ ∑ i ∈ P, (S i).card := Finset.card_biUnion_le
  omega

/-- Common refinement cell bound valid for ALL `P` (including `P = ∅`):
`#(cells of ⋃_{i ∈ P} S_i) ≤ 1 + ∑_{i ∈ P} #(cells of S_i)`. -/
theorem cellCount_biUnion_le_one_add_sum {ι : Type*} (P : Finset ι) (S : ι → Finset ℝ) :
    cellCount (P.biUnion S) ≤ 1 + ∑ i ∈ P, cellCount (S i) := by
  calc
    cellCount (P.biUnion S) ≤ 1 + ∑ i ∈ P, (S i).card :=
      cellCount_biUnion_le_one_add_sum_card P S
    _ ≤ 1 + ∑ i ∈ P, cellCount (S i) := by
      gcongr with i _
      exact Nat.le_succ _

/-- Sharp common-refinement bound when `P` is nonempty:
`#(cells of ⋃_{i ∈ P} S_i) ≤ ∑_{i ∈ P} #(cells of S_i)`. -/
theorem cellCount_biUnion_le_sum_of_nonempty {ι : Type*} {P : Finset ι} (hP : P.Nonempty)
    (S : ι → Finset ℝ) :
    cellCount (P.biUnion S) ≤ ∑ i ∈ P, cellCount (S i) := by
  have hcard : (P.biUnion S).card ≤ ∑ i ∈ P, (S i).card := Finset.card_biUnion_le
  have hsum : ∑ i ∈ P, cellCount (S i) = (∑ i ∈ P, (S i).card) + P.card := by
    calc
      ∑ i ∈ P, cellCount (S i) = ∑ i ∈ P, ((S i).card + 1) := rfl
      _ = (∑ i ∈ P, (S i).card) + P.card := by simp [Finset.sum_add_distrib]
  have hP1 : 1 ≤ P.card := Finset.card_pos.2 hP
  change (P.biUnion S).card + 1 ≤ ∑ i ∈ P, cellCount (S i)
  omega

/-! ### 2B. Finite Layered DAG & Tree-Growth Recurrence `T_v = B_v (1 + ∑_{w → v} T_w)` -/

/-- A finite layered DAG with strict topological layer ranks. -/
structure LayeredDAG (V : Type*) [DecidableEq V] where
  preds : V → Finset V
  layer : V → ℕ
  preds_layer_lt : ∀ v w, w ∈ preds v → layer w < layer v

/-- Recursive tree-count upper bound `T_v = B_v · (1 + ∑_{w → v} T_w)` on a layered DAG. -/
def treeBound {V : Type*} [DecidableEq V] (G : LayeredDAG V) (B : V → ℕ) (v : V) : ℕ :=
  B v * (1 + ∑ w ∈ (G.preds v).attach, treeBound G B w.1)
termination_by G.layer v
decreasing_by exact G.preds_layer_lt v w.1 w.2

/-- Input cell-count upper bound `1 + ∑_{w → v} T_w` at node `v`. -/
def inputBound {V : Type*} [DecidableEq V] (G : LayeredDAG V) (B : V → ℕ) (v : V) : ℕ :=
  1 + ∑ w ∈ G.preds v, treeBound G B w

/-- Exact recurrence identity `T_v = B_v · (1 + ∑_{w → v} T_w)`. -/
theorem treeBound_eq {V : Type*} [DecidableEq V] (G : LayeredDAG V) (B : V → ℕ) (v : V) :
    treeBound G B v = B v * inputBound G B v := by
  rw [treeBound]
  unfold inputBound
  congr 2
  exact Finset.sum_attach (G.preds v) (treeBound G B)

theorem treeBound_pos {V : Type*} [DecidableEq V] (G : LayeredDAG V) (B : V → ℕ)
    (hB : ∀ v, 1 ≤ B v) (v : V) : 1 ≤ treeBound G B v := by
  rw [treeBound_eq]
  unfold inputBound
  have hBv : 1 ≤ B v := hB v
  have h1 : 1 ≤ 1 + ∑ w ∈ G.preds v, treeBound G B w := Nat.le_add_right 1 _
  exact Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega))

/-- Deterministic cut-count induction across the entire layered DAG:
if every node produces at most `B_v` output cells per input cell, then every node `v`
has at most `1 + ∑_{w → v} T_w` input cells and at most `T_v` output cells. -/
theorem dag_cellCount_le_treeBound {V : Type*} [DecidableEq V]
    (G : LayeredDAG V) (B : V → ℕ) (outCuts : V → Finset ℝ)
    (hstep : ∀ v, cellCount (outCuts v) ≤ B v * cellCount ((G.preds v).biUnion outCuts)) :
    ∀ v, cellCount (outCuts v) ≤ treeBound G B v := by
  intro v
  suffices h : ∀ n u, G.layer u = n → cellCount (outCuts u) ≤ treeBound G B u from
    h (G.layer v) v rfl
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro u hu
    rw [treeBound_eq]
    refine (hstep u).trans (Nat.mul_le_mul_left (B u) ?_)
    calc
      cellCount ((G.preds u).biUnion outCuts)
          ≤ 1 + ∑ w ∈ G.preds u, cellCount (outCuts w) :=
        cellCount_biUnion_le_one_add_sum (G.preds u) outCuts
      _ ≤ 1 + ∑ w ∈ G.preds u, treeBound G B w := by
        gcongr with w hw
        exact ih (G.layer w) (hu ▸ G.preds_layer_lt u w hw) w rfl

/-- Deterministic input-cell bound `cellCount(inCuts v) ≤ 1 + ∑_{w → v} T_w`. -/
theorem dag_input_cellCount_le_inputBound {V : Type*} [DecidableEq V]
    (G : LayeredDAG V) (B : V → ℕ) (outCuts : V → Finset ℝ)
    (hstep : ∀ v, cellCount (outCuts v) ≤ B v * cellCount ((G.preds v).biUnion outCuts))
    (v : V) :
    cellCount ((G.preds v).biUnion outCuts) ≤ inputBound G B v := by
  unfold inputBound
  calc
    cellCount ((G.preds v).biUnion outCuts)
        ≤ 1 + ∑ w ∈ G.preds v, cellCount (outCuts w) :=
      cellCount_biUnion_le_one_add_sum (G.preds v) outCuts
    _ ≤ 1 + ∑ w ∈ G.preds v, treeBound G B w := by
      gcongr with w _
      exact dag_cellCount_le_treeBound G B outCuts hstep w

/-- Logarithmic layer-sum bound for `log T_v`:
if every node `u` at layer `ℓ` satisfies `log B_u + log (1 + deg_u) ≤ Δ(ℓ)`,
then `log T_v ≤ ∑_{ℓ=0}^{layer v} Δ(ℓ)`. -/
theorem log_treeBound_le_layer_sum {V : Type*} [DecidableEq V]
    (G : LayeredDAG V) (B : V → ℕ) (Δ : ℕ → ℝ)
    (hB : ∀ v, 1 ≤ B v) (hΔ : ∀ ℓ, 0 ≤ Δ ℓ)
    (hbound : ∀ u, Real.log (B u : ℝ) + Real.log (1 + (G.preds u).card : ℝ) ≤ Δ (G.layer u)) :
    ∀ v, Real.log (treeBound G B v : ℝ) ≤ ∑ ℓ ∈ Finset.range (G.layer v + 1), Δ ℓ := by
  intro v
  suffices h : ∀ n u, G.layer u = n →
      Real.log (treeBound G B u : ℝ) ≤ ∑ ℓ ∈ Finset.range (n + 1), Δ ℓ from
    h (G.layer v) v rfl
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro u hu
    let S_prev : ℝ := ∑ ℓ ∈ Finset.range n, Δ ℓ
    have hS_nonneg : 0 ≤ S_prev := Finset.sum_nonneg (fun ℓ _ => hΔ ℓ)
    have hprev_le : ∀ w ∈ G.preds u, (treeBound G B w : ℝ) ≤ Real.exp S_prev := by
      intro w hw
      have hlw : G.layer w < n := hu ▸ G.preds_layer_lt u w hw
      have hlogw : Real.log (treeBound G B w : ℝ) ≤ ∑ ℓ ∈ Finset.range (G.layer w + 1), Δ ℓ :=
        ih (G.layer w) hlw w rfl
      have hsub : Finset.range (G.layer w + 1) ⊆ Finset.range n :=
        Finset.range_mono (Nat.succ_le_of_lt hlw)
      have hsum_le : ∑ ℓ ∈ Finset.range (G.layer w + 1), Δ ℓ ≤ S_prev :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun ℓ _ _ => hΔ ℓ)
      have hpos : (0 : ℝ) < (treeBound G B w : ℝ) :=
        Nat.cast_pos.2 (Nat.lt_of_lt_of_le Nat.zero_lt_one (treeBound_pos G B hB w))
      rw [← Real.exp_log hpos]
      exact Real.exp_le_exp.2 (hlogw.trans hsum_le)
    have hexp_ge_one : (1 : ℝ) ≤ Real.exp S_prev := Real.one_le_exp hS_nonneg
    have hinp : (inputBound G B u : ℝ) ≤ (1 + (G.preds u).card : ℝ) * Real.exp S_prev := by
      unfold inputBound
      push_cast
      have hsum :
          ∑ w ∈ G.preds u, (treeBound G B w : ℝ) ≤ ((G.preds u).card : ℝ) * Real.exp S_prev := by
        calc
          ∑ w ∈ G.preds u, (treeBound G B w : ℝ)
              ≤ ∑ _w ∈ G.preds u, Real.exp S_prev := Finset.sum_le_sum hprev_le
          _ = ((G.preds u).card : ℝ) * Real.exp S_prev := by simp
      linarith
    have hTpos : (0 : ℝ) < (treeBound G B u : ℝ) :=
      Nat.cast_pos.2 (Nat.lt_of_lt_of_le Nat.zero_lt_one (treeBound_pos G B hB u))
    have hBpos : (0 : ℝ) < (B u : ℝ) :=
      Nat.cast_pos.2 (Nat.lt_of_lt_of_le Nat.zero_lt_one (hB u))
    have hdegpos : (0 : ℝ) < (1 + (G.preds u).card : ℝ) := by positivity
    have hTle :
        (treeBound G B u : ℝ) ≤ (B u : ℝ) * ((1 + (G.preds u).card : ℝ) * Real.exp S_prev) := by
      rw [treeBound_eq, Nat.cast_mul]
      exact mul_le_mul_of_nonneg_left hinp hBpos.le
    calc
      Real.log (treeBound G B u : ℝ)
          ≤ Real.log ((B u : ℝ) * ((1 + (G.preds u).card : ℝ) * Real.exp S_prev)) :=
        Real.log_le_log hTpos hTle
      _ = Real.log (B u : ℝ) + Real.log (1 + (G.preds u).card : ℝ) + S_prev := by
        rw [Real.log_mul hBpos.ne' (mul_pos hdegpos (Real.exp_pos S_prev)).ne',
          Real.log_mul hdegpos.ne' (Real.exp_pos S_prev).ne', Real.log_exp]
        ring
      _ ≤ Δ n + S_prev := by
        have hb := hbound u
        rw [hu] at hb
        linarith
      _ = ∑ ℓ ∈ Finset.range (n + 1), Δ ℓ := by
        rw [Finset.sum_range_succ]
        ring

/-- Cubic tree-growth bound `log T_v ≤ C_w (1 + z)^3`:
with `N_s ≤ C_s (1 + z)` stages, each contributing one heat layer of log-cost `≤ C_h (1 + z)^2`
and `L_o ≤ C_L (1 + z)` ordinary/reset layers of log-cost `≤ C_o (1 + z)` each. -/
theorem cubic_tree_growth_bound {z N_s L_o C_s C_h C_L C_o S_log : ℝ}
    (hz : 0 ≤ z) (hNs0 : 0 ≤ N_s) (hNs : N_s ≤ C_s * (1 + z))
    (hLo : L_o ≤ C_L * (1 + z)) (hCh : 0 ≤ C_h) (hCo : 0 ≤ C_o) (hCL : 0 ≤ C_L)
    (hS : S_log ≤ N_s * (C_h * (1 + z) ^ 2 + L_o * (C_o * (1 + z)))) :
    S_log ≤ (C_s * (C_h + C_L * C_o)) * (1 + z) ^ 3 := by
  have h1 : 0 ≤ 1 + z := by linarith
  have hinner :
      C_h * (1 + z) ^ 2 + L_o * (C_o * (1 + z)) ≤
        (C_h + C_L * C_o) * (1 + z) ^ 2 := by
    have hmul : L_o * (C_o * (1 + z)) ≤ (C_L * (1 + z)) * (C_o * (1 + z)) :=
      mul_le_mul_of_nonneg_right hLo (mul_nonneg hCo h1)
    linarith [hmul, show (C_L * (1 + z)) * (C_o * (1 + z)) = C_L * C_o * (1 + z) ^ 2 by ring]
  have hstep1 :
      N_s * (C_h * (1 + z) ^ 2 + L_o * (C_o * (1 + z))) ≤
        (C_s * (1 + z)) * ((C_h + C_L * C_o) * (1 + z) ^ 2) := by
    have hpos_rhs : 0 ≤ (C_h + C_L * C_o) * (1 + z) ^ 2 := by positivity
    exact (mul_le_mul_of_nonneg_left hinner hNs0).trans (mul_le_mul_of_nonneg_right hNs hpos_rhs)
  have hident :
      (C_s * (1 + z)) * ((C_h + C_L * C_o) * (1 + z) ^ 2) =
        (C_s * (C_h + C_L * C_o)) * (1 + z) ^ 3 := by ring
  linarith [hS, hstep1, hident]

/-! ### 2C. Finite Product Probability Space, Cylinders & Adaptive Trees (Zero Sibling Leakage) -/

/-- A finite independent product probability space over coordinates `Coord` with finite ranges `Val i`. -/
structure FiniteProductSpace (Coord : Type*) [Fintype Coord] [DecidableEq Coord]
    (Val : Coord → Type*) [∀ i, Fintype (Val i)] where
  margin : (i : Coord) → Val i → ℝ
  margin_nonneg : ∀ i x, 0 ≤ margin i x
  margin_sum_one : ∀ i, ∑ x : Val i, margin i x = 1

namespace FiniteProductSpace

variable {Coord : Type*} [Fintype Coord] [DecidableEq Coord]
variable {Val : Coord → Type*} [∀ i, Fintype (Val i)]

/-- Product probability weight of an assignment `ω : (i : Coord) → Val i`. -/
def prob (P : FiniteProductSpace Coord Val) (ω : (i : Coord) → Val i) : ℝ :=
  ∏ i : Coord, P.margin i (ω i)

/-- Probability of a finite event `E` in the product space. -/
def eventProb (P : FiniteProductSpace Coord Val) (E : Finset ((i : Coord) → Val i)) : ℝ :=
  ∑ ω ∈ E, P.prob ω

lemma prob_nonneg (P : FiniteProductSpace Coord Val) (ω : (i : Coord) → Val i) :
    0 ≤ P.prob ω :=
  Finset.prod_nonneg (fun i _ => P.margin_nonneg i (ω i))

lemma sum_prob_eq_one (P : FiniteProductSpace Coord Val) :
    ∑ ω : (i : Coord) → Val i, P.prob ω = 1 := by
  unfold prob
  rw [← Fintype.prod_sum (fun i x => P.margin i x)]
  exact Finset.prod_eq_one (fun i _ => P.margin_sum_one i)

lemma eventProb_nonneg (P : FiniteProductSpace Coord Val)
    (E : Finset ((i : Coord) → Val i)) : 0 ≤ P.eventProb E :=
  Finset.sum_nonneg (fun ω _ => P.prob_nonneg ω)

lemma eventProb_mono (P : FiniteProductSpace Coord Val)
    {E₁ E₂ : Finset ((i : Coord) → Val i)} (h : E₁ ⊆ E₂) :
    P.eventProb E₁ ≤ P.eventProb E₂ :=
  Finset.sum_le_sum_of_subset_of_nonneg h (fun ω _ _ => P.prob_nonneg ω)

lemma eventProb_le_one (P : FiniteProductSpace Coord Val)
    (E : Finset ((i : Coord) → Val i)) : P.eventProb E ≤ 1 := by
  calc
    P.eventProb E ≤ P.eventProb Finset.univ := P.eventProb_mono (Finset.subset_univ E)
    _ = 1 := P.sum_prob_eq_one

lemma eventProb_biUnion_le {α : Type*} [∀ i, DecidableEq (Val i)]
    (P : FiniteProductSpace Coord Val) (A : Finset α)
    (E : α → Finset ((i : Coord) → Val i)) :
    P.eventProb (A.biUnion E) ≤ ∑ a ∈ A, P.eventProb (E a) := by
  classical
  induction A using Finset.induction_on with
  | empty => simp [eventProb]
  | insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    have hunion :
        P.eventProb (E a ∪ s.biUnion E) ≤ P.eventProb (E a) + P.eventProb (s.biUnion E) := by
      unfold eventProb
      have h := Finset.sum_union_inter (s₁ := E a) (s₂ := s.biUnion E) (f := P.prob)
      have hinter : 0 ≤ ∑ ω ∈ E a ∩ s.biUnion E, P.prob ω :=
        Finset.sum_nonneg (fun ω _ => P.prob_nonneg ω)
      linarith
    linarith

/-- Cylinder fixing coordinates in `S` to match `vals`. -/
def cylinder [∀ i, DecidableEq (Val i)] (S : Finset Coord)
    (vals : (i : Coord) → Val i) : Finset ((i : Coord) → Val i) :=
  Finset.univ.filter (fun ω => ∀ i ∈ S, ω i = vals i)

/-- Equivalence splitting `ω : ∀ i, Val i` into coordinates on `S` and on `Sᶜ`. -/
private def splitEquiv (S : Finset Coord) :
    ((i : Coord) → Val i) ≃
      ((i : {x // x ∈ S}) → Val i.1) × ((i : {x // x ∉ S}) → Val i.1) where
  toFun ω := (fun i => ω i.1, fun i => ω i.1)
  invFun p i := if hi : i ∈ S then p.1 ⟨i, hi⟩ else p.2 ⟨i, hi⟩
  left_inv ω := by
    funext i
    by_cases hi : i ∈ S <;> simp [hi]
  right_inv p := by
    ext ⟨i, hi⟩
    · simp [hi]
    · simp [hi]

private lemma prob_split (P : FiniteProductSpace Coord Val) (S : Finset Coord)
    (ω : (i : Coord) → Val i) :
    P.prob ω =
      (∏ i : {x // x ∈ S}, P.margin i.1 (ω i.1)) *
        (∏ i : {x // x ∉ S}, P.margin i.1 (ω i.1)) := by
  unfold prob
  rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i => i ∈ S)]
  congr 1
  · have h1 : Finset.univ.filter (fun i => i ∈ S) = S := by
      ext i; simp
    rw [h1]
    exact Finset.prod_subtype S (fun _ => Iff.rfl) (fun i => P.margin i (ω i))
  · have h2 : Finset.univ.filter (fun i => i ∉ S) = Sᶜ := by
      ext i; simp
    rw [h2]
    exact Finset.prod_subtype Sᶜ (fun x => Finset.mem_compl) (fun i => P.margin i (ω i))

private lemma sum_cylinder_eq [∀ i, DecidableEq (Val i)]
    (S : Finset Coord) (vals : (i : Coord) → Val i) (f : ((i : Coord) → Val i) → ℝ) :
    ∑ ω ∈ cylinder S vals, f ω =
      ∑ u : (i : {x // x ∉ S}) → Val i.1,
        f ((splitEquiv S).symm (fun i => vals i.1, u)) := by
  refine Finset.sum_bij (fun ω _ => (splitEquiv S ω).2) ?_ ?_ ?_ ?_
  · intro _ _; exact Finset.mem_univ _
  · intro ω₁ h₁ ω₂ h₂ heq
    simp only [cylinder, Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
    funext i
    by_cases hi : i ∈ S
    · rw [h₁ i hi, h₂ i hi]
    · exact congr_fun heq ⟨i, hi⟩
  · intro u _
    refine ⟨(splitEquiv S).symm (fun i => vals i.1, u), ?_, ?_⟩
    · simp only [cylinder, Finset.mem_filter, Finset.mem_univ, true_and, splitEquiv]
      intro i hi
      simp [hi]
    · funext ⟨i, hi⟩
      simp [splitEquiv, hi]
  · intro ω hω
    simp only [cylinder, Finset.mem_filter, Finset.mem_univ, true_and] at hω
    congr 1
    funext i
    by_cases hi : i ∈ S
    · simp [splitEquiv, hi, hω i hi]
    · simp [splitEquiv, hi]

private lemma prob_splitEquiv_symm (P : FiniteProductSpace Coord Val) (S : Finset Coord)
    (a : (i : {x // x ∈ S}) → Val i.1) (b : (i : {x // x ∉ S}) → Val i.1) :
    P.prob ((splitEquiv S).symm (a, b)) =
      (∏ i : {x // x ∈ S}, P.margin i.1 (a i)) *
        (∏ i : {x // x ∉ S}, P.margin i.1 (b i)) := by
  rw [prob_split P S]
  congr 1
  · refine Finset.prod_congr rfl (fun i _ => by simp [splitEquiv, i.2])
  · refine Finset.prod_congr rfl (fun i _ => by simp [splitEquiv, i.2])

/-- Exact probability of a cylinder `cyl(S, vals)` equals `∏_{i ∈ S} margin_i(vals_i)`. -/
theorem eventProb_cylinder [∀ i, DecidableEq (Val i)]
    (P : FiniteProductSpace Coord Val) (S : Finset Coord) (vals : (i : Coord) → Val i) :
    P.eventProb (cylinder S vals) = ∏ i ∈ S, P.margin i (vals i) := by
  unfold eventProb
  rw [sum_cylinder_eq]
  simp_rw [prob_splitEquiv_symm, ← Finset.mul_sum]
  have hcomp : ∑ u : (i : {x // x ∉ S}) → Val i.1, ∏ i : {x // x ∉ S}, P.margin i.1 (u i) = 1 := by
    rw [← Fintype.prod_sum (fun (i : {x // x ∉ S}) x => P.margin i.1 x)]
    exact Finset.prod_eq_one (fun i _ => P.margin_sum_one i.1)
  rw [hcomp, mul_one]
  exact (Finset.prod_subtype S (fun _ => Iff.rfl) (fun i => P.margin i (vals i))).symm

/-- Exact independence of unread coordinates given a cylinder:
if event `E` depends only on coordinates outside `S`, then `Pr(cyl(S, vals) ∩ E) = Pr(cyl(S, vals)) · Pr(E)`. -/
theorem eventProb_cylinder_inter_unread [∀ i, DecidableEq (Val i)]
    (P : FiniteProductSpace Coord Val) (S : Finset Coord) (vals : (i : Coord) → Val i)
    (E : Finset ((i : Coord) → Val i))
    (hunread : ∀ ω₁ ω₂, (∀ i, i ∉ S → ω₁ i = ω₂ i) → (ω₁ ∈ E ↔ ω₂ ∈ E)) :
    P.eventProb (cylinder S vals ∩ E) = P.eventProb (cylinder S vals) * P.eventProb E := by
  let vS : (i : {x // x ∈ S}) → Val i.1 := fun i => vals i.1
  let indE : ((i : {x // x ∉ S}) → Val i.1) → ℝ := fun u =>
    if (splitEquiv S).symm (vS, u) ∈ E then 1 else 0
  have hindE_eq : ∀ ω : (i : Coord) → Val i,
      (if ω ∈ E then (1 : ℝ) else 0) = indE (splitEquiv S ω).2 := by
    intro ω
    have hiff : ω ∈ E ↔ (splitEquiv S).symm (vS, (splitEquiv S ω).2) ∈ E := by
      refine hunread ω _ ?_
      intro i hi
      simp [splitEquiv, hi]
    simp only [indE, hiff]
  have hE :
      P.eventProb E =
        ∑ u : (i : {x // x ∉ S}) → Val i.1,
          indE u * ∏ i : {x // x ∉ S}, P.margin i.1 (u i) := by
    have h1 : P.eventProb E =
        ∑ ω : (i : Coord) → Val i, (if ω ∈ E then (1 : ℝ) else 0) * P.prob ω := by
      unfold eventProb
      simp only [ite_mul, one_mul, zero_mul, ← Finset.sum_filter]
      congr 1
      ext ω
      simp
    rw [h1]
    simp_rw [hindE_eq]
    rw [← Equiv.sum_comp (splitEquiv S).symm, Fintype.sum_prod_type]
    have hinner :
        ∀ a : (i : {x // x ∈ S}) → Val i.1,
          ∑ b : (i : {x // x ∉ S}) → Val i.1,
              indE (splitEquiv S ((splitEquiv S).symm (a, b))).2 *
                P.prob ((splitEquiv S).symm (a, b)) =
            (∏ i : {x // x ∈ S}, P.margin i.1 (a i)) *
              ∑ b : (i : {x // x ∉ S}) → Val i.1,
                indE b * ∏ i : {x // x ∉ S}, P.margin i.1 (b i) := by
      intro a
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro b _
      rw [Equiv.apply_symm_apply, prob_splitEquiv_symm]
      ring
    simp_rw [hinner, ← Finset.sum_mul]
    have hSsum : ∑ a : (i : {x // x ∈ S}) → Val i.1, ∏ i : {x // x ∈ S}, P.margin i.1 (a i) = 1 := by
      rw [← Fintype.prod_sum (fun (i : {x // x ∈ S}) x => P.margin i.1 x)]
      exact Finset.prod_eq_one (fun i _ => P.margin_sum_one i.1)
    rw [hSsum, one_mul]
  have hinter :
      P.eventProb (cylinder S vals ∩ E) =
        (∏ i ∈ S, P.margin i (vals i)) *
          ∑ u : (i : {x // x ∉ S}) → Val i.1,
            indE u * ∏ i : {x // x ∉ S}, P.margin i.1 (u i) := by
    have hrew :
        P.eventProb (cylinder S vals ∩ E) =
          ∑ ω ∈ cylinder S vals, (if ω ∈ E then (1 : ℝ) else 0) * P.prob ω := by
      unfold eventProb
      simp only [ite_mul, one_mul, zero_mul, ← Finset.sum_filter]
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext ω
      simp [Finset.mem_inter, Finset.mem_filter]
    rw [hrew, sum_cylinder_eq]
    simp_rw [hindE_eq, Equiv.apply_symm_apply, prob_splitEquiv_symm]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro u _
    have hSprod : (∏ i : {x // x ∈ S}, P.margin i.1 (vals i.1)) = ∏ i ∈ S, P.margin i (vals i) :=
      (Finset.prod_subtype S (fun _ => Iff.rfl) (fun i => P.margin i (vals i))).symm
    rw [hSprod]
    ring
  rw [hinter, hE, eventProb_cylinder]

/-- Exact finite expectation-count identity:
even when cylinders `C_a` are NOT disjoint, if `∑_a 1_{C_a}(ω) = count(ω)` pointwise,
then `∑_a Pr(C_a) = E[count]`. -/
theorem sum_eventProb_eq_expectation_count {α : Type*} [∀ i, DecidableEq (Val i)]
    (P : FiniteProductSpace Coord Val) (A : Finset α)
    (C : α → Finset ((i : Coord) → Val i)) (count : ((i : Coord) → Val i) → ℕ)
    (hcount : ∀ ω, (A.filter (fun a => ω ∈ C a)).card = count ω) :
    ∑ a ∈ A, P.eventProb (C a) =
      ∑ ω : (i : Coord) → Val i, P.prob ω * (count ω : ℝ) := by
  have h1 : ∀ a ∈ A, P.eventProb (C a) =
      ∑ ω : (i : Coord) → Val i, if ω ∈ C a then P.prob ω else 0 := by
    intro a _
    unfold eventProb
    rw [← Finset.sum_filter]
    congr 1
    ext ω
    simp
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  refine Finset.sum_congr rfl ?_
  intro ω _
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, hcount ω, mul_comm]

/-- **Finite Cylinder-Counting Lemma**:
simultaneous failure probability over all attainable `(cell, ancestral transcript)` cylinders
is bounded by `p_v · K` whenever pointwise cylinder multiplicity is at most `K` and each
cylinder's conditional failure probability is at most `p_v`. -/
theorem finite_cylinder_counting_lemma {α : Type*} [∀ i, DecidableEq (Val i)]
    (P : FiniteProductSpace Coord Val) (A : Finset α)
    (C Fail : α → Finset ((i : Coord) → Val i))
    (TotalFail : Finset ((i : Coord) → Val i))
    (count : ((i : Coord) → Val i) → ℕ) (K : ℕ) (pv : ℝ)
    (hpv : 0 ≤ pv)
    (hcount : ∀ ω, (A.filter (fun a => ω ∈ C a)).card = count ω)
    (hbound : ∀ ω, count ω ≤ K)
    (hfail : ∀ a ∈ A, P.eventProb (Fail a) ≤ pv * P.eventProb (C a))
    (hcover : TotalFail ⊆ A.biUnion Fail) :
    P.eventProb TotalFail ≤ pv * (K : ℝ) := by
  calc
    P.eventProb TotalFail
        ≤ P.eventProb (A.biUnion Fail) := P.eventProb_mono hcover
    _ ≤ ∑ a ∈ A, P.eventProb (Fail a) := P.eventProb_biUnion_le A Fail
    _ ≤ ∑ a ∈ A, pv * P.eventProb (C a) := Finset.sum_le_sum hfail
    _ = pv * ∑ a ∈ A, P.eventProb (C a) := by rw [← Finset.mul_sum]
    _ = pv * ∑ ω : (i : Coord) → Val i, P.prob ω * (count ω : ℝ) := by
      rw [P.sum_eventProb_eq_expectation_count A C count hcount]
    _ ≤ pv * ∑ ω : (i : Coord) → Val i, P.prob ω * (K : ℝ) := by
      refine mul_le_mul_of_nonneg_left ?_ hpv
      refine Finset.sum_le_sum (fun ω _ => mul_le_mul_of_nonneg_left
        (Nat.cast_le.2 (hbound ω)) (P.prob_nonneg ω))
    _ = pv * ((∑ ω : (i : Coord) → Val i, P.prob ω) * (K : ℝ)) := by
      rw [← Finset.sum_mul]
    _ = pv * (K : ℝ) := by rw [P.sum_prob_eq_one, one_mul]

/-- **DAG Simultaneous Failure Bound**:
combining the finite cylinder-counting lemma with the layered DAG cut-count recurrence
gives `Pr(TotalFail) ≤ p_v · (1 + ∑_{w → v} T_w)`. -/
theorem dag_simultaneous_failure_bound {V α : Type*} [DecidableEq V] [∀ i, DecidableEq (Val i)]
    (P : FiniteProductSpace Coord Val) (G : LayeredDAG V) (B : V → ℕ)
    (outCuts : ((i : Coord) → Val i) → V → Finset ℝ)
    (hstep : ∀ ω v, cellCount (outCuts ω v) ≤ B v * cellCount ((G.preds v).biUnion (outCuts ω)))
    (v : V) (A : Finset α) (C Fail : α → Finset ((i : Coord) → Val i))
    (TotalFail : Finset ((i : Coord) → Val i)) (pv : ℝ) (hpv : 0 ≤ pv)
    (hcount : ∀ ω, (A.filter (fun a => ω ∈ C a)).card = cellCount ((G.preds v).biUnion (outCuts ω)))
    (hfail : ∀ a ∈ A, P.eventProb (Fail a) ≤ pv * P.eventProb (C a))
    (hcover : TotalFail ⊆ A.biUnion Fail) :
    P.eventProb TotalFail ≤ pv * (1 + ∑ w ∈ G.preds v, (treeBound G B w : ℝ)) := by
  have hmain := P.finite_cylinder_counting_lemma A C Fail TotalFail
    (fun ω => cellCount ((G.preds v).biUnion (outCuts ω)))
    (inputBound G B v) pv hpv hcount
    (fun ω => dag_input_cellCount_le_inputBound G B (outCuts ω) (hstep ω) v)
    hfail hcover
  simpa [inputBound] using hmain

end FiniteProductSpace

/-- Finite adaptive decision tree querying coordinates along a single branch (zero sibling leakage). -/
inductive AdaptiveTree (Coord : Type*) (Val : Coord → Type*) (Out : Type*)
  | leaf (out : Out)
  | query (coord : Coord) (next : Val coord → AdaptiveTree Coord Val Out)

namespace AdaptiveTree

variable {Coord : Type*} [DecidableEq Coord] {Val : Coord → Type*} {Out : Type*}

/-- Output produced by traversing `t` along assignment `ω`. -/
def eval : AdaptiveTree Coord Val Out → ((i : Coord) → Val i) → Out
  | .leaf out, _ => out
  | .query c next, ω => eval (next (ω c)) ω

/-- Exact finite set of coordinates read along the branch taken by `ω` (no sibling coordinates). -/
def readCoords : AdaptiveTree Coord Val Out → ((i : Coord) → Val i) → Finset Coord
  | .leaf _, _ => ∅
  | .query c next, ω => insert c (readCoords (next (ω c)) ω)

/-- Ordered query-reply transcript along the branch taken by `ω`. -/
def transcript : AdaptiveTree Coord Val Out → ((i : Coord) → Val i) → List (Sigma Val)
  | .leaf _, _ => []
  | .query c next, ω => ⟨c, ω c⟩ :: transcript (next (ω c)) ω

/-- Agreement on `readCoords t ω` preserves output, read coordinates, and exact transcript. -/
theorem eval_eq_of_agree :
    ∀ (t : AdaptiveTree Coord Val Out) (ω ω' : (i : Coord) → Val i),
      (∀ i ∈ readCoords t ω, ω' i = ω i) →
      eval t ω' = eval t ω ∧ readCoords t ω' = readCoords t ω ∧ transcript t ω' = transcript t ω
  | .leaf out, _, _, _ => ⟨rfl, rfl, rfl⟩
  | .query c next, ω, ω', h => by
    have hc : ω' c = ω c := h c (Finset.mem_insert_self c _)
    have hsub : ∀ i ∈ readCoords (next (ω c)) ω, ω' i = ω i :=
      fun i hi => h i (Finset.mem_insert_of_mem hi)
    have ih := eval_eq_of_agree (next (ω c)) ω ω' hsub
    refine ⟨?_, ?_, ?_⟩
    · simp only [eval, hc, ih.1]
    · simp only [readCoords, hc, ih.2.1]
    · simp only [transcript, hc, ih.2.2]

/-- Conversely, identical transcript forces agreement on every coordinate in `readCoords t ω`. -/
theorem agree_of_transcript_eq :
    ∀ (t : AdaptiveTree Coord Val Out) (ω ω' : (i : Coord) → Val i),
      transcript t ω' = transcript t ω → ∀ i ∈ readCoords t ω, ω' i = ω i
  | .leaf _, _, _, _, i, hi => by simp [readCoords] at hi
  | .query c next, ω, ω', h, i, hi => by
    simp only [transcript, List.cons.injEq, Sigma.mk.inj_iff, heq_eq_eq, true_and] at h
    rcases h with ⟨hc, htail⟩
    rw [hc] at htail
    rcases Finset.mem_insert.1 hi with rfl | hrest
    · exact hc
    · exact agree_of_transcript_eq (next (ω c)) ω ω' htail i hrest

/-- **Exact Cylinder-Membership Characterization**:
the event that an adaptive branch produces a given transcript is EXACTLY the cylinder
fixing the coordinates queried on that branch — with zero sibling leakage. -/
theorem transcript_event_eq_cylinder [Fintype Coord] [∀ i, Fintype (Val i)]
    [∀ i, DecidableEq (Val i)]
    (t : AdaptiveTree Coord Val Out) (ω : (i : Coord) → Val i) :
    Finset.univ.filter (fun ω' => transcript t ω' = transcript t ω) =
      FiniteProductSpace.cylinder (readCoords t ω) ω := by
  ext ω'
  simp only [FiniteProductSpace.cylinder, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨agree_of_transcript_eq t ω ω', fun h => (eval_eq_of_agree t ω ω' h).2.2⟩

end AdaptiveTree

/-! ### 2D. Stretched-Exponential Absorption -/

/-- Elementary 4th-power bound: for `0 < t ≤ 1` and `γ > 0`, `(1 + (γ/4) log(1/t))⁴ ≤ t^{-γ}`. -/
lemma fourth_power_log_le_rpow_neg {t γ : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) (hγ : 0 < γ) :
    (1 + (γ / 4) * logClock t) ^ 4 ≤ t ^ (-γ) := by
  have hlog : 0 ≤ logClock t := Real.log_nonneg ((one_le_div ht0).2 ht1)
  have hbase : 0 ≤ 1 + (γ / 4) * logClock t := by positivity
  have hexp1 : 1 + (γ / 4) * logClock t ≤ Real.exp ((γ / 4) * logClock t) := by
    linarith [Real.add_one_le_exp ((γ / 4) * logClock t)]
  have hpow : (1 + (γ / 4) * logClock t) ^ 4 ≤ (Real.exp ((γ / 4) * logClock t)) ^ 4 :=
    pow_le_pow_left₀ hbase hexp1 4
  have hexp4 : (Real.exp ((γ / 4) * logClock t)) ^ 4 = Real.exp (γ * logClock t) := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  have hrpow : Real.exp (γ * logClock t) = t ^ (-γ) := by
    unfold logClock
    rw [Real.log_div one_ne_zero ht0.ne', Real.log_one, zero_sub,
      Real.rpow_def_of_pos ht0]
    congr 1
    ring
  linarith [hpow, hexp4, hrpow]

/-- Explicit threshold below which `C_w (1 + log(1/t))³ ≤ (c - c') t^{-γ}`. -/
theorem cubic_log_le_stretched_margin {C_w c c' γ t : ℝ}
    (hCw : 0 ≤ C_w) (hcc' : c' < c) (hγ : 0 < γ) (ht0 : 0 < t)
    (ht_small : t ≤ Real.exp (-(C_w / ((c - c') * (min 1 (γ / 4)) ^ 4)))) :
    C_w * (1 + logClock t) ^ 3 ≤ (c - c') * t ^ (-γ) := by
  let κ : ℝ := min 1 (γ / 4)
  have hκ_pos : 0 < κ := lt_min zero_lt_one (by linarith)
  have hκ_le_one : κ ≤ 1 := min_le_left _ _
  have hκ_le_γ4 : κ ≤ γ / 4 := min_le_right _ _
  have hM_nonneg : 0 ≤ C_w / ((c - c') * κ ^ 4) := by
    have hdiff : 0 < c - c' := sub_pos.2 hcc'
    positivity
  have ht1 : t ≤ 1 := ht_small.trans (Real.exp_le_one_iff.2 (neg_nonpos.2 hM_nonneg))
  have hlog_ge : C_w / ((c - c') * κ ^ 4) ≤ logClock t := by
    unfold logClock
    rw [Real.log_div one_ne_zero ht0.ne', Real.log_one, zero_sub]
    have hlt : Real.log t ≤ -(C_w / ((c - c') * κ ^ 4)) := by
      calc
        Real.log t ≤ Real.log (Real.exp (-(C_w / ((c - c') * κ ^ 4)))) :=
          Real.log_le_log ht0 ht_small
        _ = -(C_w / ((c - c') * κ ^ 4)) := Real.log_exp _
    linarith
  have hlog_nonneg : 0 ≤ logClock t := hM_nonneg.trans hlog_ge
  have h1z_pos : 0 < 1 + logClock t := by linarith
  have hκ_mul : κ * (1 + logClock t) ≤ 1 + (γ / 4) * logClock t := by
    nlinarith [hκ_le_one, hκ_le_γ4, hlog_nonneg]
  have hfourth : (κ * (1 + logClock t)) ^ 4 ≤ t ^ (-γ) := by
    calc
      (κ * (1 + logClock t)) ^ 4 ≤ (1 + (γ / 4) * logClock t) ^ 4 :=
        pow_le_pow_left₀ (mul_nonneg hκ_pos.le h1z_pos.le) hκ_mul 4
      _ ≤ t ^ (-γ) := fourth_power_log_le_rpow_neg ht0 ht1 hγ
  have h1z_ge : C_w / ((c - c') * κ ^ 4) ≤ 1 + logClock t := by linarith
  have hdenom_pos : 0 < (c - c') * κ ^ 4 := mul_pos (sub_pos.2 hcc') (pow_pos hκ_pos 4)
  have hCw_le : C_w ≤ (c - c') * κ ^ 4 * (1 + logClock t) := by
    rw [div_le_iff₀ hdenom_pos, mul_comm] at h1z_ge
    exact h1z_ge
  calc
    C_w * (1 + logClock t) ^ 3
        ≤ ((c - c') * κ ^ 4 * (1 + logClock t)) * (1 + logClock t) ^ 3 :=
      mul_le_mul_of_nonneg_right hCw_le (pow_nonneg h1z_pos.le 3)
    _ = (c - c') * (κ * (1 + logClock t)) ^ 4 := by ring
    _ ≤ (c - c') * t ^ (-γ) := mul_le_mul_of_nonneg_left hfourth (sub_pos.2 hcc').le

/-- **Stretched-Exponential Absorption**:
`exp(C_w (1 + z)³) · exp(-c t^{-γ}) ≤ exp(-c' t^{-γ})` for all `0 < t ≤ t_*`. -/
theorem stretched_exp_absorption {C_w c c' γ t : ℝ}
    (hCw : 0 ≤ C_w) (hcc' : c' < c) (hγ : 0 < γ) (ht0 : 0 < t)
    (ht_small : t ≤ Real.exp (-(C_w / ((c - c') * (min 1 (γ / 4)) ^ 4)))) :
    Real.exp (C_w * (1 + logClock t) ^ 3) * Real.exp (-c * t ^ (-γ)) ≤
      Real.exp (-c' * t ^ (-γ)) := by
  rw [← Real.exp_add]
  apply Real.exp_le_exp.2
  have h := cubic_log_le_stretched_margin hCw hcc' hγ ht0 ht_small
  linarith

end CylinderCounting

/-!
================================================================================
## Section 3: Common Phase Gauge & Two-Port Schur Elimination
================================================================================
-/

section PhaseGaugeSchur

/-! ### 3A. Finite-Rank Woodbury, Sherman–Morrison & Schur Complement Identities -/

section WoodburySchur

variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

/-- Finite-rank resolvent / Woodbury identity (right): `(1 + G₀ V) G = G₀ ⇒ (1 + G₀ V)(1 - G V) = 1`. -/
theorem woodbury_resolvent_mul_right (G₀ G V : Matrix n n ℂ)
    (hres : (1 + G₀ * V) * G = G₀) :
    (1 + G₀ * V) * (1 - G * V) = 1 := by
  calc
    (1 + G₀ * V) * (1 - G * V) = (1 + G₀ * V) - ((1 + G₀ * V) * G) * V := by
      simp [mul_sub, Matrix.mul_assoc]
    _ = (1 + G₀ * V) - G₀ * V := by rw [hres]
    _ = 1 := by abel

/-- Finite-rank resolvent / Woodbury identity (left): `G (1 + V G₀) = G₀ ⇒ (1 - G V)(1 + G₀ V) = 1`. -/
theorem woodbury_resolvent_mul_left (G₀ G V : Matrix n n ℂ)
    (hres : G * (1 + V * G₀) = G₀) :
    (1 - G * V) * (1 + G₀ * V) = 1 := by
  have h1 : G * V + G * V * G₀ * V = G₀ * V := by
    calc
      G * V + G * V * G₀ * V = G * (1 + V * G₀) * V := by
        simp [mul_add, add_mul, Matrix.mul_assoc]
      _ = G₀ * V := by rw [hres]
  calc
    (1 - G * V) * (1 + G₀ * V) = 1 + G₀ * V - (G * V + G * V * G₀ * V) := by
      simp only [sub_mul, mul_add, one_mul, mul_one, Matrix.mul_assoc]
      abel
    _ = 1 + G₀ * V - G₀ * V := by rw [h1]
    _ = 1 := by abel

/-- Exact resolvent inverse formula `(1 + G₀ V)⁻¹ = 1 - G V`. -/
theorem woodbury_resolvent_inv (G₀ G V : Matrix n n ℂ)
    (hres : (1 + G₀ * V) * G = G₀) :
    (1 + G₀ * V)⁻¹ = 1 - G * V :=
  Matrix.inv_eq_right_inv (woodbury_resolvent_mul_right G₀ G V hres)

/-- Full general Woodbury matrix identity `(A + U C V)(A⁻¹ - A⁻¹ U (C⁻¹ + V A⁻¹ U)⁻¹ V A⁻¹) = 1`. -/
theorem woodbury_general_mul_right (A Ainv : Matrix n n ℂ) (C Cinv Sinv : Matrix m m ℂ)
    (U : Matrix n m ℂ) (V : Matrix m n ℂ)
    (hA : A * Ainv = 1) (hC : C * Cinv = 1)
    (hS : (Cinv + V * Ainv * U) * Sinv = 1) :
    (A + U * C * V) * (Ainv - Ainv * U * Sinv * V * Ainv) = 1 := by
  have h1 : A * Ainv - A * (Ainv * U * Sinv * V * Ainv) = 1 - U * Sinv * V * Ainv := by
    rw [hA]
    congr 1
    simp only [← Matrix.mul_assoc, hA, Matrix.one_mul]
  have h2 :
      U * Sinv * V * Ainv + U * C * V * (Ainv * U * Sinv * V * Ainv) = U * C * V * Ainv := by
    have hpull :
        U * Sinv * V * Ainv + U * C * V * (Ainv * U * Sinv * V * Ainv) =
          U * C * ((Cinv + V * Ainv * U) * Sinv) * V * Ainv := by
      simp only [Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc]
      have hCC : U * (C * (Cinv * (Sinv * (V * Ainv)))) = U * (Sinv * (V * Ainv)) := by
        rw [← Matrix.mul_assoc C Cinv, hC, Matrix.one_mul]
      rw [hCC]
    rw [hpull, hS, Matrix.mul_one]
  calc
    (A + U * C * V) * (Ainv - Ainv * U * Sinv * V * Ainv)
        = (A * Ainv - A * (Ainv * U * Sinv * V * Ainv)) +
            (U * C * V * Ainv - U * C * V * (Ainv * U * Sinv * V * Ainv)) := by
      simp only [Matrix.add_mul, Matrix.mul_sub]
      abel
    _ = (1 - U * Sinv * V * Ainv) +
          (U * C * V * Ainv - U * C * V * (Ainv * U * Sinv * V * Ainv)) := by rw [h1]
    _ = 1 + (U * C * V * Ainv - (U * Sinv * V * Ainv + U * C * V * (Ainv * U * Sinv * V * Ainv))) := by
      abel
    _ = 1 + (U * C * V * Ainv - U * C * V * Ainv) := by rw [h2]
    _ = 1 := by abel

/-- Sherman–Morrison rank-one update: `(A + u vᵀ)⁻¹ = A⁻¹ - (1 + vᵀ A⁻¹ u)⁻¹ (A⁻¹ u)(vᵀ A⁻¹)`. -/
theorem sherman_morrison_inv (A Ainv : Matrix n n ℂ) (u v : n → ℂ)
    (hA : A * Ainv = 1) (hdenom : 1 + dotProduct v (Ainv *ᵥ u) ≠ 0) :
    (A + Matrix.vecMulVec u v)⁻¹ =
      Ainv - (1 + dotProduct v (Ainv *ᵥ u))⁻¹ • Matrix.vecMulVec (Ainv *ᵥ u) (v ᵥ* Ainv) := by
  apply Matrix.inv_eq_right_inv
  let denom : ℂ := 1 + dotProduct v (Ainv *ᵥ u)
  have hAuv : A * Matrix.vecMulVec (Ainv *ᵥ u) (v ᵥ* Ainv) = Matrix.vecMulVec u (v ᵥ* Ainv) := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct]
    calc
      ∑ k, A i k * ((∑ l, Ainv k l * u l) * (v ᵥ* Ainv) j)
          = (∑ k, ∑ l, A i k * Ainv k l * u l) * (v ᵥ* Ainv) j := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl (fun k _ => ?_)
        rw [Finset.sum_mul, Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl (fun l _ => by ring)
      _ = (∑ l, (∑ k, A i k * Ainv k l) * u l) * (v ᵥ* Ainv) j := by
        congr 1
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun l _ => (Finset.sum_mul _ _ _).symm)
      _ = (∑ l, (1 : Matrix n n ℂ) i l * u l) * (v ᵥ* Ainv) j := by
        congr 1
        refine Finset.sum_congr rfl (fun l _ => by rw [← Matrix.mul_apply, hA])
      _ = u i * (v ᵥ* Ainv) j := by simp [Matrix.one_apply]
  have huvA : Matrix.vecMulVec u v * Ainv = Matrix.vecMulVec u (v ᵥ* Ainv) := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.vecMul, dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun k _ => by ring)
  have huvuv :
      Matrix.vecMulVec u v * Matrix.vecMulVec (Ainv *ᵥ u) (v ᵥ* Ainv) =
        dotProduct v (Ainv *ᵥ u) • Matrix.vecMulVec u (v ᵥ* Ainv) := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.smul_apply, smul_eq_mul, dotProduct]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl (fun k _ => by ring)
  have hcoeff : (1 : ℂ) - denom⁻¹ - denom⁻¹ * dotProduct v (Ainv *ᵥ u) = 0 := by
    dsimp [denom]
    field_simp [hdenom]
    ring
  calc
    (A + Matrix.vecMulVec u v) *
        (Ainv - denom⁻¹ • Matrix.vecMulVec (Ainv *ᵥ u) (v ᵥ* Ainv))
        = A * Ainv - denom⁻¹ • (A * Matrix.vecMulVec (Ainv *ᵥ u) (v ᵥ* Ainv)) +
            (Matrix.vecMulVec u v * Ainv -
              denom⁻¹ • (Matrix.vecMulVec u v * Matrix.vecMulVec (Ainv *ᵥ u) (v ᵥ* Ainv))) := by
      simp only [Matrix.add_mul, Matrix.mul_sub, Matrix.mul_smul, smul_add]
      abel
    _ = 1 - denom⁻¹ • Matrix.vecMulVec u (v ᵥ* Ainv) +
          (Matrix.vecMulVec u (v ᵥ* Ainv) -
            (denom⁻¹ * dotProduct v (Ainv *ᵥ u)) • Matrix.vecMulVec u (v ᵥ* Ainv)) := by
      rw [hA, hAuv, huvA, huvuv, smul_smul]
    _ = 1 + (1 - denom⁻¹ - denom⁻¹ * dotProduct v (Ainv *ᵥ u)) •
          Matrix.vecMulVec u (v ᵥ* Ainv) := by
      ext i j
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    _ = 1 + (0 : ℂ) • Matrix.vecMulVec u (v ᵥ* Ainv) := by rw [hcoeff]
    _ = 1 := by simp

/-- Explicit Schur complement `D - C A⁻¹ B` for a block matrix `fromBlocks A B C D`. -/
def schurBlock {V S : Type*} [Fintype V]
    (Ainv : Matrix V V ℂ) (B : Matrix V S ℂ) (C : Matrix S V ℂ) (D : Matrix S S ℂ) :
    Matrix S S ℂ :=
  D - C * Ainv * B

/-- Schur elimination operator `T_V(R) = I - Schur_V(I - R)` on survivor block `S`. -/
def schurElim {V S : Type*} [Fintype V] [DecidableEq S]
    (P : Matrix V V ℂ) (R_VS : Matrix V S ℂ) (R_SV : Matrix S V ℂ)
    (R_SS : Matrix S S ℂ) : Matrix S S ℂ :=
  1 - schurBlock P (-R_VS) (-R_SV) (1 - R_SS)

/-- Exact closed form `T_V(R) = R_SS + R_SV (I - R_VV)⁻¹ R_VS`. -/
theorem schurElim_eq {V S : Type*} [Fintype V] [DecidableEq S]
    (P : Matrix V V ℂ) (R_VS : Matrix V S ℂ) (R_SV : Matrix S V ℂ)
    (R_SS : Matrix S S ℂ) :
    schurElim P R_VS R_SV R_SS = R_SS + R_SV * P * R_VS := by
  unfold schurElim schurBlock
  simp only [Matrix.neg_mul, Matrix.mul_neg, neg_neg]
  abel

/-- Survivor-padded record `fromBlocks 0 0 0 J` passes linearly through Schur elimination. -/
theorem schurElim_add_survivor_record {V S : Type*} [Fintype V] [DecidableEq S]
    (P : Matrix V V ℂ) (R_VS : Matrix V S ℂ)
    (R_SV : Matrix S V ℂ) (R_SS J : Matrix S S ℂ) :
    schurElim P R_VS R_SV (R_SS + J) = schurElim P R_VS R_SV R_SS + J := by
  simp only [schurElim_eq]
  abel

/-- Future diagonal conversion matrix `fromBlocks 1 0 0 D_S`, equal to `1` on eliminated pivots `V`. -/
def futureConv {V S : Type*} [DecidableEq V] (D_S : Matrix S S ℂ) : Matrix (V ⊕ S) (V ⊕ S) ℂ :=
  Matrix.fromBlocks 1 0 0 D_S

/-- Block action of a future diagonal conversion equal to `1` on eliminated pivots `V`. -/
theorem fromBlocks_congr_future {V S : Type*} [Fintype V] [DecidableEq V] [Fintype S]
    (D_S : Matrix S S ℂ)
    (R_VV : Matrix V V ℂ) (R_VS : Matrix V S ℂ) (R_SV : Matrix S V ℂ) (R_SS : Matrix S S ℂ) :
    futureConv D_S * Matrix.fromBlocks R_VV R_VS R_SV R_SS * futureConv D_S =
      Matrix.fromBlocks R_VV (R_VS * D_S) (D_S * R_SV) (D_S * R_SS * D_S) := by
  unfold futureConv
  simp [Matrix.fromBlocks_multiply]

/-- **Exact Phase-Gauge Commutation Identity**:
a future diagonal conversion equal to `1` on eliminated pivots commutes with Schur elimination. -/
theorem schurElim_congr_future {V S : Type*} [Fintype V] [Fintype S] [DecidableEq S]
    (D_S : Matrix S S ℂ) (P : Matrix V V ℂ)
    (R_VS : Matrix V S ℂ) (R_SV : Matrix S V ℂ) (R_SS : Matrix S S ℂ) :
    schurElim P (R_VS * D_S) (D_S * R_SV) (D_S * R_SS * D_S) =
      D_S * schurElim P R_VS R_SV R_SS * D_S := by
  simp only [schurElim_eq, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]

/-- Pullback of survivor record `J` under future conversion `D_S`. -/
theorem schurElim_record_pullback {V S : Type*} [Fintype V] [Fintype S] [DecidableEq S]
    (D_S : Matrix S S ℂ) (P : Matrix V V ℂ)
    (R_VS : Matrix V S ℂ) (R_SV : Matrix S V ℂ) (R_SS J : Matrix S S ℂ) :
    D_S * (schurElim P R_VS R_SV R_SS + J) * D_S =
      schurElim P (R_VS * D_S) (D_S * R_SV) (D_S * R_SS * D_S) + D_S * J * D_S := by
  rw [Matrix.mul_add, Matrix.add_mul, schurElim_congr_future]

/-- Two-port duplicated matrix `Q K Qᵀ` with bit-port weight `w` and reserve-port weight `q`. -/
def dupMat {S : Type*} (w q : ℝ) (K : Matrix S S ℂ) : Matrix (S ⊕ S) (S ⊕ S) ℂ :=
  Matrix.fromBlocks
    ((w : ℂ) • K) ((Real.sqrt (w * q) : ℂ) • K)
    ((Real.sqrt (w * q) : ℂ) • K) ((q : ℂ) • K)

/-- Lifting a physical diagonal `D` to two ports commutes with `Q K Qᵀ`. -/
theorem dupMat_congr_diag {S : Type*} [Fintype S] (w q : ℝ) (D K : Matrix S S ℂ) :
    Matrix.fromBlocks D 0 0 D * dupMat w q K * Matrix.fromBlocks D 0 0 D =
      dupMat w q (D * K * D) := by
  unfold dupMat
  simp [Matrix.fromBlocks_multiply]

/-- Square matrices over `ℂ` with a right inverse also satisfy the left-inverse equation. -/
theorem matrix_mul_eq_one_comm {S : Type*} [Fintype S] [DecidableEq S]
    (A B : Matrix S S ℂ) (h : A * B = 1) : B * A = 1 := by
  have hinv : A⁻¹ = B := Matrix.inv_eq_right_inv h
  have hunit : IsUnit A.det := Matrix.isUnit_det_of_right_inverse h
  rw [← hinv]
  exact Matrix.nonsing_inv_mul A hunit

/-- **Full-Sweep Bit-Port Elimination Identity**:
eliminating the bit port of `Q T Qᵀ` yields `q T (I - w T)⁻¹`. -/
theorem dupMat_schurElim_eq {S : Type*} [Fintype S] [DecidableEq S]
    {w q : ℝ} (hw : 0 ≤ w) (hq : 0 ≤ q) (T P : Matrix S S ℂ)
    (hP : (1 - (w : ℂ) • T) * P = 1) :
    schurElim P ((Real.sqrt (w * q) : ℂ) • T) ((Real.sqrt (w * q) : ℂ) • T) ((q : ℂ) • T) =
      (q : ℂ) • T * P := by
  rw [schurElim_eq]
  have hsq : (Real.sqrt (w * q) : ℂ) * (Real.sqrt (w * q) : ℂ) = (w : ℂ) * (q : ℂ) := by
    exact_mod_cast Real.mul_self_sqrt (mul_nonneg hw hq)
  have hleft :
      ((Real.sqrt (w * q) : ℂ) • T) * P * ((Real.sqrt (w * q) : ℂ) • T) =
        ((w : ℂ) * (q : ℂ)) • (T * P * T) := by
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hsq]
  have hP' : P * (1 - (w : ℂ) • T) = 1 := matrix_mul_eq_one_comm _ _ hP
  have hTPw : (1 : Matrix S S ℂ) + (w : ℂ) • (P * T) = P := by
    have : P - (w : ℂ) • (P * T) = 1 := by
      simpa [Matrix.mul_sub] using hP'
    calc
      1 + (w : ℂ) • (P * T) = (P - (w : ℂ) • (P * T)) + (w : ℂ) • (P * T) := by rw [this]
      _ = P := by abel
  rw [hleft]
  calc
    (q : ℂ) • T + ((w : ℂ) * (q : ℂ)) • (T * P * T)
        = (q : ℂ) • (T * (1 + (w : ℂ) • (P * T))) := by
      simp only [Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul, smul_add, smul_smul,
        Matrix.mul_assoc]
      ring_nf
    _ = (q : ℂ) • (T * P) := by rw [hTPw]
    _ = (q : ℂ) • T * P := by rw [Matrix.smul_mul]

/-- **Shifted-Ball Möbius Matrix Identity**:
for `B_T = (I + T)/2` and `w + q = 1`,
`(I + q T (I - w T)⁻¹)/2 = [w I + (1 - 2w) B_T] [(1 + w) I - 2w B_T]⁻¹`. -/
theorem shifted_mobius_matrix_identity {S : Type*} [Fintype S] [DecidableEq S]
    {w q : ℝ} (hwq : w + q = 1) (T P : Matrix S S ℂ)
    (hP : (1 - (w : ℂ) • T) * P = 1) :
    let B_T : Matrix S S ℂ := ((1 : ℂ) / 2) • (1 + T)
    (((1 + w : ℝ) : ℂ) • (1 : Matrix S S ℂ) - ((2 * w : ℝ) : ℂ) • B_T) * P = 1 ∧
      ((1 : ℂ) / 2) • (1 + (q : ℂ) • T * P) =
        (((w : ℂ) • (1 : Matrix S S ℂ) + ((1 - 2 * w : ℝ) : ℂ) • B_T)) * P := by
  intro B_T
  have hq : (q : ℂ) = 1 - (w : ℂ) := by
    have : q = 1 - w := by linarith
    exact_mod_cast this
  have hB : ((2 : ℂ)) • B_T = 1 + T := by
    simp only [B_T, smul_smul]
    norm_num
  have hden :
      (((1 + w : ℝ) : ℂ) • (1 : Matrix S S ℂ) - ((2 * w : ℝ) : ℂ) • B_T) =
        1 - (w : ℂ) • T := by
    ext i j
    simp only [B_T, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    push_cast
    ring
  refine ⟨by rw [hden, hP], ?_⟩
  have hnum :
      (1 : Matrix S S ℂ) - (w : ℂ) • T + (q : ℂ) • T =
        (2 : ℂ) • ((w : ℂ) • (1 : Matrix S S ℂ) + ((1 - 2 * w : ℝ) : ℂ) • B_T) := by
    ext i j
    simp only [B_T, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, hq]
    push_cast
    ring
  calc
    ((1 : ℂ) / 2) • (1 + (q : ℂ) • T * P)
        = ((1 : ℂ) / 2) • ((1 - (w : ℂ) • T) * P + (q : ℂ) • T * P) := by rw [hP]
    _ = ((1 : ℂ) / 2) • ((1 - (w : ℂ) • T + (q : ℂ) • T) * P) := by rw [Matrix.add_mul]
    _ = ((1 : ℂ) / 2) • (((2 : ℂ) • ((w : ℂ) • (1 : Matrix S S ℂ) +
          ((1 - 2 * w : ℝ) : ℂ) • B_T)) * P) := by rw [hnum]
    _ = (((w : ℂ) • (1 : Matrix S S ℂ) + ((1 - 2 * w : ℝ) : ℂ) • B_T)) * P := by
      rw [Matrix.smul_mul, smul_smul]
      norm_num

end WoodburySchur

/-! ### 3B. Euclidean ℓ² Inner Product, Disjoint Block Sum & Shifted-Ball Invariance -/

section EuclideanShiftedBall

/-- Squared Euclidean ℓ² norm `‖u‖₂² = ∑_i ‖u_i‖²` on `ι → ℂ`. -/
def vecNormSq {ι : Type*} [Fintype ι] (u : ι → ℂ) : ℝ :=
  ∑ i : ι, ‖u i‖ ^ 2

/-- Standard sesquilinear inner product `⟨u, v⟩ = ∑_i conj(u_i) v_i` on `ι → ℂ`. -/
def vecInner {ι : Type*} [Fintype ι] (u v : ι → ℂ) : ℂ :=
  ∑ i : ι, star (u i) * v i

lemma vecNormSq_nonneg {ι : Type*} [Fintype ι] (u : ι → ℂ) : 0 ≤ vecNormSq u :=
  Finset.sum_nonneg (fun _ _ => sq_nonneg _)

lemma vecNormSq_eq_zero_iff {ι : Type*} [Fintype ι] (u : ι → ℂ) :
    vecNormSq u = 0 ↔ u = 0 := by
  unfold vecNormSq
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)]
  constructor
  · intro h
    funext i
    have hi := h i (Finset.mem_univ i)
    exact norm_eq_zero.1 (sq_eq_zero_iff.1 hi)
  · rintro rfl i _
    simp

lemma vecNormSq_sum_elim {V S : Type*} [Fintype V] [Fintype S] (u : V → ℂ) (v : S → ℂ) :
    vecNormSq (Sum.elim u v) = vecNormSq u + vecNormSq v := by
  unfold vecNormSq
  rw [Fintype.sum_sum_type]
  rfl

lemma vecNormSq_smul {ι : Type*} [Fintype ι] (c : ℂ) (u : ι → ℂ) :
    vecNormSq (c • u) = ‖c‖ ^ 2 * vecNormSq u := by
  unfold vecNormSq
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  simp [Pi.smul_apply, mul_pow]

lemma vecInner_self_re {ι : Type*} [Fintype ι] (u : ι → ℂ) :
    (vecInner u u).re = vecNormSq u := by
  unfold vecInner vecNormSq
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [RCLike.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

/-- Cauchy–Schwarz for real part of `vecInner`: `Re⟨u, v⟩ ≤ ‖u‖₂ ‖v‖₂`. -/
theorem vecInner_re_le {ι : Type*} [Fintype ι] (u v : ι → ℂ) :
    (vecInner u v).re ≤ Real.sqrt (vecNormSq u) * Real.sqrt (vecNormSq v) := by
  have hterm : ∀ i : ι, (star (u i) * v i).re ≤ ‖u i‖ * ‖v i‖ := by
    intro i
    calc
      (star (u i) * v i).re ≤ ‖star (u i) * v i‖ := Complex.re_le_norm _
      _ = ‖u i‖ * ‖v i‖ := by rw [norm_mul, norm_star]
  calc
    (vecInner u v).re = ∑ i : ι, (star (u i) * v i).re := Complex.re_sum _ _
    _ ≤ ∑ i : ι, ‖u i‖ * ‖v i‖ := Finset.sum_le_sum (fun i _ => hterm i)
    _ ≤ Real.sqrt (vecNormSq u) * Real.sqrt (vecNormSq v) := by
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i : ι => ‖u i‖) (fun i : ι => ‖v i‖)
      have hnn : 0 ≤ ∑ i : ι, ‖u i‖ * ‖v i‖ :=
        Finset.sum_nonneg (fun i _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))
      have hprod : 0 ≤ Real.sqrt (vecNormSq u) * Real.sqrt (vecNormSq v) :=
        mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      have hsq : (∑ i : ι, ‖u i‖ * ‖v i‖) ^ 2 ≤
          (Real.sqrt (vecNormSq u) * Real.sqrt (vecNormSq v)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (vecNormSq_nonneg u), Real.sq_sqrt (vecNormSq_nonneg v)]
        exact hcs
      nlinarith

/-- Euclidean triangle inequality for `√(vecNormSq ·)`. -/
theorem sqrt_vecNormSq_add_le {ι : Type*} [Fintype ι] (u v : ι → ℂ) :
    Real.sqrt (vecNormSq (u + v)) ≤ Real.sqrt (vecNormSq u) + Real.sqrt (vecNormSq v) := by
  have hexp : vecNormSq (u + v) = vecNormSq u + 2 * (vecInner u v).re + vecNormSq v := by
    unfold vecNormSq vecInner
    rw [Complex.re_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    simp only [Pi.add_apply, ← Complex.normSq_eq_norm_sq, Complex.normSq_add, RCLike.star_def]
    have hre : (u i * starRingEnd ℂ (v i)).re = (starRingEnd ℂ (u i) * v i).re := by
      rw [← Complex.conj_re (u i * starRingEnd ℂ (v i))]
      simp [map_mul, mul_comm]
    linarith
  have hcs := vecInner_re_le u v
  have hsq : vecNormSq (u + v) ≤ (Real.sqrt (vecNormSq u) + Real.sqrt (vecNormSq v)) ^ 2 := by
    rw [add_sq, Real.sq_sqrt (vecNormSq_nonneg u), Real.sq_sqrt (vecNormSq_nonneg v)]
    linarith
  calc
    Real.sqrt (vecNormSq (u + v))
        ≤ Real.sqrt ((Real.sqrt (vecNormSq u) + Real.sqrt (vecNormSq v)) ^ 2) :=
      Real.sqrt_le_sqrt hsq
    _ = Real.sqrt (vecNormSq u) + Real.sqrt (vecNormSq v) :=
      Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))

/-- Disjointly supported same-site error blocks sum without multiplying operator norms. -/
theorem disjoint_blocks_normSq_le {ι n : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype n] [DecidableEq n]
    (S : ι → Finset n) (hdisj : ∀ a b, a ≠ b → Disjoint (S a) (S b))
    (E : ι → Matrix n n ℂ)
    (hsupp : ∀ a r c, E a r c ≠ 0 → r ∈ S a ∧ c ∈ S a)
    (M : ℝ)
    (hblock : ∀ a (v : n → ℂ), vecNormSq (E a *ᵥ v) ≤ M ^ 2 * ∑ c ∈ S a, ‖v c‖ ^ 2)
    (v : n → ℂ) :
    vecNormSq ((∑ a : ι, E a) *ᵥ v) ≤ M ^ 2 * vecNormSq v := by
  have hrow : ∀ r : n,
      ‖((∑ a : ι, E a) *ᵥ v) r‖ ^ 2 = ∑ a : ι, ‖(E a *ᵥ v) r‖ ^ 2 := by
    intro r
    have hmul : ((∑ a : ι, E a) *ᵥ v) r = ∑ a : ι, (E a *ᵥ v) r := by
      simp only [Matrix.mulVec, dotProduct, Matrix.sum_apply, Finset.sum_mul]
      exact Finset.sum_comm
    rw [hmul]
    by_cases hex : ∃ a : ι, r ∈ S a
    · rcases hex with ⟨a₀, ha₀⟩
      have hzero : ∀ a : ι, a ≠ a₀ → (E a *ᵥ v) r = 0 := by
        intro a hne
        simp only [Matrix.mulVec, dotProduct]
        refine Finset.sum_eq_zero (fun c _ => ?_)
        have hE0 : E a r c = 0 := by
          by_contra hne0
          have hr := (hsupp a r c hne0).1
          exact Finset.disjoint_left.1 (hdisj a a₀ hne) hr ha₀
        simp [hE0]
      rw [Finset.sum_eq_single a₀ (fun a _ hne => hzero a hne) (by simp),
        Finset.sum_eq_single a₀ (fun a _ hne => by simp [hzero a hne]) (by simp)]
    · push Not at hex
      have hzero : ∀ a : ι, (E a *ᵥ v) r = 0 := by
        intro a
        simp only [Matrix.mulVec, dotProduct]
        refine Finset.sum_eq_zero (fun c _ => ?_)
        have hE0 : E a r c = 0 := by
          by_contra hne0
          exact hex a (hsupp a r c hne0).1
        simp [hE0]
      simp [hzero]
  have hsum_disj : ∑ a : ι, ∑ c ∈ S a, ‖v c‖ ^ 2 ≤ vecNormSq v := by
    have hpw : Pairwise (fun a b : ι => Disjoint (S a) (S b)) := hdisj
    rw [← Finset.sum_biUnion (fun a _ b _ hab => hpw hab)]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => sq_nonneg _)
  calc
    vecNormSq ((∑ a : ι, E a) *ᵥ v)
        = ∑ r : n, ∑ a : ι, ‖(E a *ᵥ v) r‖ ^ 2 := by
      unfold vecNormSq
      exact Finset.sum_congr rfl (fun r _ => hrow r)
    _ = ∑ a : ι, vecNormSq (E a *ᵥ v) := Finset.sum_comm
    _ ≤ ∑ a : ι, M ^ 2 * ∑ c ∈ S a, ‖v c‖ ^ 2 := Finset.sum_le_sum (fun a _ => hblock a v)
    _ = M ^ 2 * ∑ a : ι, ∑ c ∈ S a, ‖v c‖ ^ 2 := by rw [← Finset.mul_sum]
    _ ≤ M ^ 2 * vecNormSq v := mul_le_mul_of_nonneg_left hsum_disj (sq_nonneg M)

/-- Exact extension identities `(Ru)_V = u_V`, `(Ru)_{V^c} = T_V(R) v`,
`(Bu)_V = u_V`, `(Bu)_{V^c} = ((I + T_V(R))/2) v`. -/
theorem schur_extension_identities {V S : Type*} [Fintype V] [DecidableEq V]
    [Fintype S] [DecidableEq S]
    (R_VV : Matrix V V ℂ) (R_VS : Matrix V S ℂ) (R_SV : Matrix S V ℂ) (R_SS : Matrix S S ℂ)
    (P : Matrix V V ℂ) (hP : (1 - R_VV) * P = 1) (v : S → ℂ) :
    let R := Matrix.fromBlocks R_VV R_VS R_SV R_SS
    let B := ((1 : ℂ) / 2) • ((1 : Matrix (V ⊕ S) (V ⊕ S) ℂ) + R)
    let uV := P *ᵥ (R_VS *ᵥ v)
    let u := Sum.elim uV v
    R *ᵥ u = Sum.elim uV (schurElim P R_VS R_SV R_SS *ᵥ v) ∧
      B *ᵥ u = Sum.elim uV ((((1 : ℂ) / 2) • (1 + schurElim P R_VS R_SV R_SS)) *ᵥ v) := by
  intro R B uV u
  have h1 : R_VV *ᵥ uV + R_VS *ᵥ v = uV := by
    have hsub : (1 - R_VV) *ᵥ uV = R_VS *ᵥ v := by
      simp only [uV, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hP, Matrix.one_mul]
    have hexp : uV - R_VV *ᵥ uV = R_VS *ᵥ v := by
      simpa [Matrix.sub_mulVec, Matrix.one_mulVec] using hsub
    ext i
    have := congr_fun hexp i
    simp only [Pi.sub_apply] at this
    simp only [Pi.add_apply]
    linear_combination -this
  have h2 : R_SV *ᵥ uV + R_SS *ᵥ v = schurElim P R_VS R_SV R_SS *ᵥ v := by
    rw [schurElim_eq, Matrix.add_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    abel
  have hR : R *ᵥ u = Sum.elim uV (schurElim P R_VS R_SV R_SS *ᵥ v) := by
    simp only [R, u, Matrix.fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr, h1, h2]
  refine ⟨hR, ?_⟩
  have hB : B *ᵥ u = ((1 : ℂ) / 2) • (u + R *ᵥ u) := by
    simp only [B, Matrix.smul_mulVec, Matrix.add_mulVec, Matrix.one_mulVec]
  rw [hB, hR]
  ext x
  cases x with
  | inl i =>
    simp only [u, Pi.smul_apply, Pi.add_apply, Sum.elim_inl, smul_eq_mul]
    ring
  | inr j =>
    simp only [u, Pi.smul_apply, Pi.add_apply, Sum.elim_inr, Matrix.smul_mulVec,
      Matrix.add_mulVec, Matrix.one_mulVec, smul_eq_mul]

/-- **Shifted-Ball Invariance**:
`‖(I + R)/2‖ ≤ ρ₁ ≤ 1 ⇒ ‖(I + T_V(R))/2‖ ≤ ρ₁`. -/
theorem schurElim_shifted_ball_invariance {V S : Type*} [Fintype V] [DecidableEq V]
    [Fintype S] [DecidableEq S]
    (R_VV : Matrix V V ℂ) (R_VS : Matrix V S ℂ) (R_SV : Matrix S V ℂ) (R_SS : Matrix S S ℂ)
    (P : Matrix V V ℂ) (hP : (1 - R_VV) * P = 1)
    {ρ₁ : ℝ} (hρ0 : 0 ≤ ρ₁) (hρ1 : ρ₁ ≤ 1)
    (hB : ∀ u : V ⊕ S → ℂ,
      vecNormSq ((((1 : ℂ) / 2) • (1 + Matrix.fromBlocks R_VV R_VS R_SV R_SS)) *ᵥ u) ≤
        ρ₁ ^ 2 * vecNormSq u)
    (v : S → ℂ) :
    vecNormSq ((((1 : ℂ) / 2) • (1 + schurElim P R_VS R_SV R_SS)) *ᵥ v) ≤
      ρ₁ ^ 2 * vecNormSq v := by
  let uV := P *ᵥ (R_VS *ᵥ v)
  let u := Sum.elim uV v
  have hId := (schur_extension_identities R_VV R_VS R_SV R_SS P hP v).2
  have hbu := hB u
  rw [hId, vecNormSq_sum_elim, vecNormSq_sum_elim] at hbu
  have h1 : 0 ≤ (1 - ρ₁ ^ 2) * vecNormSq uV := by
    have : ρ₁ ^ 2 ≤ 1 := by nlinarith
    exact mul_nonneg (by linarith) (vecNormSq_nonneg uV)
  linarith

/-- **Unshifted Contraction Preservation**:
`‖R‖ ≤ r ≤ 1 ⇒ ‖T_V(R)‖ ≤ r`. -/
theorem schurElim_contraction_invariance {V S : Type*} [Fintype V] [DecidableEq V]
    [Fintype S] [DecidableEq S]
    (R_VV : Matrix V V ℂ) (R_VS : Matrix V S ℂ) (R_SV : Matrix S V ℂ) (R_SS : Matrix S S ℂ)
    (P : Matrix V V ℂ) (hP : (1 - R_VV) * P = 1)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (hR : ∀ u : V ⊕ S → ℂ,
      vecNormSq (Matrix.fromBlocks R_VV R_VS R_SV R_SS *ᵥ u) ≤ r ^ 2 * vecNormSq u)
    (v : S → ℂ) :
    vecNormSq (schurElim P R_VS R_SV R_SS *ᵥ v) ≤ r ^ 2 * vecNormSq v := by
  let uV := P *ᵥ (R_VS *ᵥ v)
  let u := Sum.elim uV v
  have hId := (schur_extension_identities R_VV R_VS R_SV R_SS P hP v).1
  have hru := hR u
  rw [hId, vecNormSq_sum_elim, vecNormSq_sum_elim] at hru
  have h1 : 0 ≤ (1 - r ^ 2) * vecNormSq uV := by
    have : r ^ 2 ≤ 1 := by nlinarith
    exact mul_nonneg (by linarith) (vecNormSq_nonneg uV)
  linarith

/-- **Almost-Contraction Bound**:
if `‖(I+R)/2‖ ≤ ρ₁ < 1` and `‖R‖ ≤ M`, then `‖T_V(R)‖² ≤ 1 + (M² - 1)_+ / (1 - ρ₁²)`. -/
theorem schurElim_almost_contraction {V S : Type*} [Fintype V] [DecidableEq V]
    [Fintype S] [DecidableEq S]
    (R_VV : Matrix V V ℂ) (R_VS : Matrix V S ℂ) (R_SV : Matrix S V ℂ) (R_SS : Matrix S S ℂ)
    (P : Matrix V V ℂ) (hP : (1 - R_VV) * P = 1)
    {ρ₁ M : ℝ} (hρ0 : 0 ≤ ρ₁) (hρ1 : ρ₁ < 1)
    (hB : ∀ u : V ⊕ S → ℂ,
      vecNormSq ((((1 : ℂ) / 2) • (1 + Matrix.fromBlocks R_VV R_VS R_SV R_SS)) *ᵥ u) ≤
        ρ₁ ^ 2 * vecNormSq u)
    (hR : ∀ u : V ⊕ S → ℂ,
      vecNormSq (Matrix.fromBlocks R_VV R_VS R_SV R_SS *ᵥ u) ≤ M ^ 2 * vecNormSq u)
    (v : S → ℂ) :
    vecNormSq (schurElim P R_VS R_SV R_SS *ᵥ v) ≤
      (1 + max (M ^ 2 - 1) 0 / (1 - ρ₁ ^ 2)) * vecNormSq v := by
  let uV := P *ᵥ (R_VS *ᵥ v)
  let u := Sum.elim uV v
  have hIds := schur_extension_identities R_VV R_VS R_SV R_SS P hP v
  have hbu := hB u
  rw [hIds.2, vecNormSq_sum_elim, vecNormSq_sum_elim] at hbu
  have hden : 0 < 1 - ρ₁ ^ 2 := by nlinarith
  have hu_le : vecNormSq u ≤ vecNormSq v / (1 - ρ₁ ^ 2) := by
    rw [le_div_iff₀ hden]
    have hsub_nn : 0 ≤ vecNormSq ((((1 : ℂ) / 2) • (1 + schurElim P R_VS R_SV R_SS)) *ᵥ v) :=
      vecNormSq_nonneg _
    have hu_eq : vecNormSq u = vecNormSq uV + vecNormSq v := vecNormSq_sum_elim uV v
    nlinarith
  have hru := hR u
  rw [hIds.1, vecNormSq_sum_elim] at hru
  have hdiff : vecNormSq (schurElim P R_VS R_SV R_SS *ᵥ v) ≤
      vecNormSq v + (M ^ 2 - 1) * vecNormSq u := by
    have hu_eq : vecNormSq u = vecNormSq uV + vecNormSq v := vecNormSq_sum_elim uV v
    nlinarith
  have hpos_part : (M ^ 2 - 1) * vecNormSq u ≤ max (M ^ 2 - 1) 0 * (vecNormSq v / (1 - ρ₁ ^ 2)) :=
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (vecNormSq_nonneg u)).trans
      (mul_le_mul_of_nonneg_left hu_le (le_max_right _ _))
  have hfinal :
      vecNormSq v + max (M ^ 2 - 1) 0 * (vecNormSq v / (1 - ρ₁ ^ 2)) =
        (1 + max (M ^ 2 - 1) 0 / (1 - ρ₁ ^ 2)) * vecNormSq v := by ring
  linarith

/-- Numerical-range bound from shifted-ball cap:
`‖(I + T)/2‖ ≤ ρ₁ ⇒ Re⟨v, T v⟩ ≤ (2 ρ₁ - 1) ‖v‖₂²`. -/
theorem shifted_ball_re_inner_le {S : Type*} [Fintype S] [DecidableEq S]
    (T : Matrix S S ℂ) {ρ₁ : ℝ} (hρ0 : 0 ≤ ρ₁)
    (hB : ∀ v : S → ℂ, vecNormSq ((((1 : ℂ) / 2) • (1 + T)) *ᵥ v) ≤ ρ₁ ^ 2 * vecNormSq v)
    (v : S → ℂ) :
    (vecInner v (T *ᵥ v)).re ≤ (2 * ρ₁ - 1) * vecNormSq v := by
  have hcs := vecInner_re_le v ((((1 : ℂ) / 2) • (1 + T)) *ᵥ v)
  have hnorm : Real.sqrt (vecNormSq ((((1 : ℂ) / 2) • (1 + T)) *ᵥ v)) ≤
      ρ₁ * Real.sqrt (vecNormSq v) := by
    calc
      Real.sqrt (vecNormSq ((((1 : ℂ) / 2) • (1 + T)) *ᵥ v))
          ≤ Real.sqrt (ρ₁ ^ 2 * vecNormSq v) := Real.sqrt_le_sqrt (hB v)
      _ = Real.sqrt (ρ₁ ^ 2) * Real.sqrt (vecNormSq v) := Real.sqrt_mul (sq_nonneg ρ₁) _
      _ = ρ₁ * Real.sqrt (vecNormSq v) := by rw [Real.sqrt_sq hρ0]
  have hinner :
      (vecInner v ((((1 : ℂ) / 2) • (1 + T)) *ᵥ v)).re =
        (1 / 2) * vecNormSq v + (1 / 2) * (vecInner v (T *ᵥ v)).re := by
    have hsplit : vecInner v ((((1 : ℂ) / 2) • (1 + T)) *ᵥ v) =
        ((1 : ℂ) / 2) * vecInner v v + ((1 : ℂ) / 2) * vecInner v (T *ᵥ v) := by
      unfold vecInner
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      simp only [Matrix.smul_mulVec, Matrix.add_mulVec, Matrix.one_mulVec, Pi.smul_apply,
        Pi.add_apply, smul_eq_mul]
      ring
    rw [hsplit, Complex.add_re]
    have hhalf : ∀ z : ℂ, (((1 : ℂ) / 2) * z).re = (1 / 2) * z.re := by
      intro z; simp [Complex.mul_re]
    rw [hhalf, hhalf, vecInner_self_re]
  have hrhs :
      Real.sqrt (vecNormSq v) * Real.sqrt (vecNormSq ((((1 : ℂ) / 2) • (1 + T)) *ᵥ v)) ≤
        ρ₁ * vecNormSq v := by
    calc
      Real.sqrt (vecNormSq v) * Real.sqrt (vecNormSq ((((1 : ℂ) / 2) • (1 + T)) *ᵥ v))
          ≤ Real.sqrt (vecNormSq v) * (ρ₁ * Real.sqrt (vecNormSq v)) :=
        mul_le_mul_of_nonneg_left hnorm (Real.sqrt_nonneg _)
      _ = ρ₁ * (Real.sqrt (vecNormSq v) * Real.sqrt (vecNormSq v)) := by ring
      _ = ρ₁ * vecNormSq v := by rw [Real.mul_self_sqrt (vecNormSq_nonneg v)]
  linarith

/-- **Full-Sweep Operator Norm Bound**:
under `‖(I + T)/2‖ ≤ ρ₁ < 1` and `‖T‖ ≤ M`,
`‖q T (I - w T)⁻¹ v‖₂ ≤ (q M / (1 - w (2 ρ₁ - 1))) ‖v‖₂`. -/
theorem full_sweep_operator_norm_le {S : Type*} [Fintype S] [DecidableEq S]
    (T P : Matrix S S ℂ) {w q ρ₁ M : ℝ}
    (hw0 : 0 < w) (hw1 : w < 1) (hq : q = 1 - w) (hρ0 : 0 ≤ ρ₁) (hρ1 : ρ₁ < 1) (hM : 0 ≤ M)
    (hP : (1 - (w : ℂ) • T) * P = 1)
    (hB : ∀ u : S → ℂ, vecNormSq ((((1 : ℂ) / 2) • (1 + T)) *ᵥ u) ≤ ρ₁ ^ 2 * vecNormSq u)
    (hT : ∀ u : S → ℂ, vecNormSq (T *ᵥ u) ≤ M ^ 2 * vecNormSq u)
    (v : S → ℂ) :
    Real.sqrt (vecNormSq (((q : ℂ) • T * P) *ᵥ v)) ≤
      (q * M / (1 - w * (2 * ρ₁ - 1))) * Real.sqrt (vecNormSq v) := by
  let u : S → ℂ := P *ᵥ v
  have hden : 0 < 1 - w * (2 * ρ₁ - 1) := by nlinarith
  have huv : (1 - (w : ℂ) • T) *ᵥ u = v := by
    simp only [u, Matrix.mulVec_mulVec, hP, Matrix.one_mulVec]
  have hre : (1 - w * (2 * ρ₁ - 1)) * vecNormSq u ≤ (vecInner u v).re := by
    have hsplit : (vecInner u v).re = vecNormSq u - w * (vecInner u (T *ᵥ u)).re := by
      rw [← huv]
      have h1 : vecInner u ((1 - (w : ℂ) • T) *ᵥ u) =
          vecInner u u - (w : ℂ) * vecInner u (T *ᵥ u) := by
        unfold vecInner
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        simp only [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, Pi.sub_apply,
          Pi.smul_apply, smul_eq_mul]
        ring
      rw [h1, Complex.sub_re, vecInner_self_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero]
    have hnr := shifted_ball_re_inner_le T hρ0 hB u
    nlinarith
  have hu_bound : Real.sqrt (vecNormSq u) ≤ Real.sqrt (vecNormSq v) / (1 - w * (2 * ρ₁ - 1)) := by
    rw [le_div_iff₀ hden]
    have hcs := vecInner_re_le u v
    by_cases hu0 : Real.sqrt (vecNormSq u) = 0
    · rw [hu0, zero_mul]
      exact Real.sqrt_nonneg _
    · have hu_pos : 0 < Real.sqrt (vecNormSq u) :=
        lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hu0)
      have hsq : Real.sqrt (vecNormSq u) * ((1 - w * (2 * ρ₁ - 1)) * Real.sqrt (vecNormSq u)) ≤
          Real.sqrt (vecNormSq u) * Real.sqrt (vecNormSq v) := by
        calc
          Real.sqrt (vecNormSq u) * ((1 - w * (2 * ρ₁ - 1)) * Real.sqrt (vecNormSq u))
              = (1 - w * (2 * ρ₁ - 1)) * (Real.sqrt (vecNormSq u) * Real.sqrt (vecNormSq u)) := by ring
          _ = (1 - w * (2 * ρ₁ - 1)) * vecNormSq u := by rw [Real.mul_self_sqrt (vecNormSq_nonneg u)]
          _ ≤ (vecInner u v).re := hre
          _ ≤ Real.sqrt (vecNormSq u) * Real.sqrt (vecNormSq v) := hcs
      have hcancel := le_of_mul_le_mul_left hsq hu_pos
      linarith
  have hq0 : 0 ≤ q := by linarith
  have hvec : ((q : ℂ) • T * P) *ᵥ v = (q : ℂ) • (T *ᵥ u) := by
    simp only [u, Matrix.smul_mul, Matrix.smul_mulVec, Matrix.mulVec_mulVec]
  rw [hvec, vecNormSq_smul, Complex.norm_real, Real.norm_of_nonneg hq0]
  calc
    Real.sqrt (q ^ 2 * vecNormSq (T *ᵥ u))
        ≤ Real.sqrt (q ^ 2 * (M ^ 2 * vecNormSq u)) :=
      Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (hT u) (sq_nonneg q))
    _ = Real.sqrt ((q * M) ^ 2 * vecNormSq u) := by ring_nf
    _ = q * M * Real.sqrt (vecNormSq u) := by
      rw [Real.sqrt_mul (sq_nonneg (q * M)), Real.sqrt_sq (mul_nonneg hq0 hM)]
    _ ≤ q * M * (Real.sqrt (vecNormSq v) / (1 - w * (2 * ρ₁ - 1))) :=
      mul_le_mul_of_nonneg_left hu_bound (mul_nonneg hq0 hM)
    _ = (q * M / (1 - w * (2 * ρ₁ - 1))) * Real.sqrt (vecNormSq v) := by ring

end EuclideanShiftedBall

/-! ### 3C. Möbius Contractions, Shifted-Cap Margin & Geometric Decay Recurrence -/

section MobiusAndGeometricDecay

/-- Möbius strict contraction `q / (1 - w r) < 1` and `q r / (1 - w r) < r`. -/
theorem mobius_contraction_factor_lt_one {w r : ℝ} (hw0 : 0 < w) (hw1 : w < 1)
    (hr1 : r < 1) :
    (1 - w) / (1 - w * r) < 1 := by
  have hden : 0 < 1 - w * r := by nlinarith
  rw [div_lt_one hden]
  nlinarith

theorem mobius_contraction_lt {w r : ℝ} (hw0 : 0 < w) (hw1 : w < 1)
    (hr0 : 0 < r) (hr1 : r < 1) :
    (1 - w) * r / (1 - w * r) < r := by
  have hfac := mobius_contraction_factor_lt_one hw0 hw1 hr1
  have hrew : (1 - w) * r / (1 - w * r) = ((1 - w) / (1 - w * r)) * r := by ring
  rw [hrew]
  nlinarith

/-- Strict unshifted gap after one full sweep:
`q (1 + C t) / (1 - w (2 ρ₁ - 1)) < 1` whenever `q C t < 2 w (1 - ρ₁)`. -/
theorem first_sweep_unshifted_gap {w q ρ₁ C t : ℝ}
    (hw0 : 0 < w) (hw1 : w < 1) (hq : q = 1 - w) (hρ1 : ρ₁ < 1)
    (ht : q * C * t < 2 * w * (1 - ρ₁)) :
    q * (1 + C * t) / (1 - w * (2 * ρ₁ - 1)) < 1 := by
  have hden : 0 < 1 - w * (2 * ρ₁ - 1) := by nlinarith
  rw [div_lt_one hden]
  nlinarith

/-- Shifted-cap margin positivity: `w (1 - ρ) (2 ρ - 1) > 0` for `w > 0, 1/2 < ρ < 1`. -/
theorem shifted_cap_margin_pos {w ρ : ℝ} (hw0 : 0 < w) (hρhalf : 1 / 2 < ρ) (hρ1 : ρ < 1) :
    0 < w * (1 - ρ) * (2 * ρ - 1) := by
  have h1 : 0 < 1 - ρ := by linarith
  have h2 : 0 < 2 * ρ - 1 := by linarith
  positivity

/-- Exact shifted-ball Möbius gap identity. -/
theorem shifted_mobius_exact_gap {w ρ : ℝ} (hw0 : 0 < w) (hw1 : w ≤ 1) (hρ1 : ρ < 1) :
    ρ - (w + (1 - 2 * w) * ρ) / (1 + w - 2 * w * ρ) =
      w * (1 - ρ) * (2 * ρ - 1) / (1 + w - 2 * w * ρ) := by
  have hden : 1 + w - 2 * w * ρ ≠ 0 := by nlinarith
  rw [eq_div_iff hden, sub_mul, div_mul_cancel₀ _ hden]
  ring

theorem shifted_mobius_lt {w ρ : ℝ} (hw0 : 0 < w) (hw1 : w ≤ 1) (hρhalf : 1 / 2 < ρ) (hρ1 : ρ < 1) :
    (w + (1 - 2 * w) * ρ) / (1 + w - 2 * w * ρ) < ρ := by
  have hgap := shifted_mobius_exact_gap hw0 hw1 hρ1
  have hden : 0 < 1 + w - 2 * w * ρ := by nlinarith
  have hnum := shifted_cap_margin_pos hw0 hρhalf hρ1
  have hpos : 0 < w * (1 - ρ) * (2 * ρ - 1) / (1 + w - 2 * w * ρ) := div_pos hnum hden
  linarith

/-- Linear geometric decay recurrence:
if `r_{j+1} ≤ θ r_j + C (t₀ q^j)^α` with `0 ≤ θ < q^α`, then
`r_j ≤ (r₀ / t₀^α + C / (q^α - θ)) · (t₀ q^j)^α` for all `j`. -/
theorem linear_geometric_decay {θ q α t0 C : ℝ} {r : ℕ → ℝ}
    (hθ0 : 0 ≤ θ) (hq0 : 0 < q) (hθlt : θ < q ^ α) (ht0 : 0 < t0) (hC : 0 ≤ C)
    (hrec : ∀ j, r (j + 1) ≤ θ * r j + C * (clock t0 q j) ^ α) :
    ∀ j, r j ≤ (max (r 0) 0 / t0 ^ α + C / (q ^ α - θ)) * (clock t0 q j) ^ α := by
  let K : ℝ := max (r 0) 0 / t0 ^ α + C / (q ^ α - θ)
  have hgap : 0 < q ^ α - θ := sub_pos.2 hθlt
  have hCK : C / (q ^ α - θ) ≤ K := by
    have : 0 ≤ max (r 0) 0 / t0 ^ α := div_nonneg (le_max_right _ _) (Real.rpow_pos_of_pos ht0 α).le
    linarith
  have hKmul : θ * K + C ≤ q ^ α * K := by
    have h1 : C ≤ (q ^ α - θ) * K := by
      have := (div_le_iff₀ hgap).1 hCK
      linarith
    linarith
  intro j
  induction j with
  | zero =>
    simp only [clock, pow_zero, mul_one]
    have h1 : r 0 ≤ max (r 0) 0 := le_max_left _ _
    have h2 : 0 ≤ C / (q ^ α - θ) * t0 ^ α :=
      mul_nonneg (div_nonneg hC hgap.le) (Real.rpow_pos_of_pos ht0 α).le
    have h3 : max (r 0) 0 / t0 ^ α * t0 ^ α = max (r 0) 0 :=
      div_mul_cancel₀ _ (Real.rpow_pos_of_pos ht0 α).ne'
    have hKeq : K * t0 ^ α = max (r 0) 0 + C / (q ^ α - θ) * t0 ^ α := by
      dsimp [K]
      rw [add_mul, h3]
    linarith
  | succ j ih =>
    have hclk_pos : 0 < clock t0 q j := mul_pos ht0 (pow_pos hq0 j)
    have hclk_succ : (clock t0 q (j + 1)) ^ α = q ^ α * (clock t0 q j) ^ α := by
      have : clock t0 q (j + 1) = q * clock t0 q j := by unfold clock; rw [pow_succ]; ring
      rw [this, Real.mul_rpow hq0.le hclk_pos.le]
    calc
      r (j + 1) ≤ θ * r j + C * (clock t0 q j) ^ α := hrec j
      _ ≤ θ * (K * (clock t0 q j) ^ α) + C * (clock t0 q j) ^ α := by
        linarith [mul_le_mul_of_nonneg_left ih hθ0]
      _ = (θ * K + C) * (clock t0 q j) ^ α := by ring
      _ ≤ (q ^ α * K) * (clock t0 q j) ^ α :=
        mul_le_mul_of_nonneg_right hKmul (Real.rpow_pos_of_pos hclk_pos α).le
      _ = K * (clock t0 q (j + 1)) ^ α := by rw [hclk_succ]; ring

/-- Single-phase Möbius geometric decay when `q / (1 - w r₀) < q^α`. -/
theorem mobius_geometric_decay_single_phase {w q α t0 C r0 : ℝ} {r : ℕ → ℝ}
    (hw0 : 0 < w) (hw1 : w < 1) (hq : q = 1 - w) (ht0 : 0 < t0) (hC : 0 ≤ C)
    (hr0 : r0 < 1) (hθlt : q / (1 - w * r0) < q ^ α)
    (hrec : ∀ j, r (j + 1) ≤ (q / (1 - w * r0)) * r j + C * (clock t0 q j) ^ α) :
    ∀ j, r j ≤ (max (r 0) 0 / t0 ^ α + C / (q ^ α - q / (1 - w * r0))) * (clock t0 q j) ^ α := by
  have hq0 : 0 < q := by linarith
  have hden : 0 < 1 - w * r0 := by nlinarith
  exact linear_geometric_decay (div_nonneg hq0.le hden.le) hq0 hθlt ht0 hC hrec

/-- Clean geometric decay under two bases `θ < μ` and `β < μ`. -/
theorem two_base_geometric_decay {θ β μ C : ℝ} {r : ℕ → ℝ}
    (hθ0 : 0 ≤ θ) (hβ0 : 0 ≤ β) (hθμ : θ < μ) (hβμ : β < μ) (hC : 0 ≤ C)
    (hrec : ∀ j, r (j + 1) ≤ θ * r j + C * β ^ j) :
    ∀ j, r j ≤ (max (r 0) 0 + C / (μ - θ)) * μ ^ j := by
  let K : ℝ := max (r 0) 0 + C / (μ - θ)
  have hgap : 0 < μ - θ := sub_pos.2 hθμ
  have hμ0 : 0 ≤ μ := hθ0.trans hθμ.le
  have hKge : C / (μ - θ) ≤ K := by linarith [le_max_right (r 0) 0]
  have hKstep : θ * K + C ≤ μ * K := by
    have hC_le : C ≤ (μ - θ) * K := by
      have := (div_le_iff₀ hgap).1 hKge
      linarith
    linarith
  intro j
  induction j with
  | zero =>
    simp only [pow_zero, mul_one]
    have : 0 ≤ C / (μ - θ) := div_nonneg hC hgap.le
    linarith [le_max_left (r 0) 0]
  | succ j ih =>
    have hβle : β ^ j ≤ μ ^ j := pow_le_pow_left₀ hβ0 hβμ.le j
    calc
      r (j + 1) ≤ θ * r j + C * β ^ j := hrec j
      _ ≤ θ * (K * μ ^ j) + C * μ ^ j := by
        have h1 := mul_le_mul_of_nonneg_left ih hθ0
        have h2 := mul_le_mul_of_nonneg_left hβle hC
        linarith
      _ = (θ * K + C) * μ ^ j := by ring
      _ ≤ (μ * K) * μ ^ j := mul_le_mul_of_nonneg_right hKstep (pow_nonneg hμ0 j)
      _ = K * μ ^ (j + 1) := by rw [pow_succ]; ring

/-- **Two-Phase Nonlinear Möbius Geometric Decay**:
for ANY uniform cap `r_j ≤ r₀ < 1` and `0 < α < 1`, if
`r_{j+1} ≤ (q / (1 - w r_j)) r_j + C t_j^α`, then `r_j` eventually enters the regime
`q / (1 - w r_j) ≤ q^{(1+α)/2} < q^α` and satisfies `r_j ≤ C' t_j^α` for ALL `j : ℕ`. -/
theorem mobius_geometric_decay_two_phase {w q α t0 C r0 : ℝ} {r : ℕ → ℝ}
    (hw0 : 0 < w) (hw1 : w < 1) (hq : q = 1 - w) (hα0 : 0 < α) (hα1 : α < 1)
    (ht0 : 0 < t0) (hC : 0 ≤ C) (hr0_lt : r0 < 1)
    (hnn : ∀ j, 0 ≤ r j) (hcap : ∀ j, r j ≤ r0)
    (hrec : ∀ j, r (j + 1) ≤ (q / (1 - w * r j)) * r j + C * (clock t0 q j) ^ α) :
    ∃ C' : ℝ, 0 ≤ C' ∧ ∀ j, r j ≤ C' * (clock t0 q j) ^ α := by
  have hq0 : 0 < q := by linarith
  have hq1 : q < 1 := by linarith
  have hθ0_lt : q / (1 - w * r0) < 1 := by
    rw [hq]; exact mobius_contraction_factor_lt_one hw0 hw1 hr0_lt
  have hθ0_nn : 0 ≤ q / (1 - w * r0) := div_nonneg hq0.le (by nlinarith)
  have hqα_lt : q ^ α < 1 := Real.rpow_lt_one hq0.le hq1 hα0
  have hqα_pos : 0 < q ^ α := Real.rpow_pos_of_pos hq0 α
  -- Phase 1: uniform decay `r_j ≤ K₁ μ^j` with `μ < 1`.
  let μ : ℝ := (1 + max (q / (1 - w * r0)) (q ^ α)) / 2
  have hθ0_μ : q / (1 - w * r0) < μ := by
    have : max (q / (1 - w * r0)) (q ^ α) < 1 := max_lt hθ0_lt hqα_lt
    have : q / (1 - w * r0) ≤ max (q / (1 - w * r0)) (q ^ α) := le_max_left _ _
    dsimp [μ]; linarith
  have hqα_μ : q ^ α < μ := by
    have : max (q / (1 - w * r0)) (q ^ α) < 1 := max_lt hθ0_lt hqα_lt
    have : q ^ α ≤ max (q / (1 - w * r0)) (q ^ α) := le_max_right _ _
    dsimp [μ]; linarith
  have hμ1 : μ < 1 := by
    have : max (q / (1 - w * r0)) (q ^ α) < 1 := max_lt hθ0_lt hqα_lt
    dsimp [μ]; linarith
  have hμ0 : 0 ≤ μ := hθ0_nn.trans hθ0_μ.le
  have hrec_unif : ∀ j, r (j + 1) ≤ (q / (1 - w * r0)) * r j + (C * t0 ^ α) * (q ^ α) ^ j := by
    intro j
    have hden_j : 0 < 1 - w * r j := by nlinarith [hcap j]
    have hden_le : 1 - w * r0 ≤ 1 - w * r j := by nlinarith [hcap j]
    have hfrac : q / (1 - w * r j) ≤ q / (1 - w * r0) :=
      div_le_div_of_nonneg_left hq0.le (by nlinarith) hden_le
    have hclk : (clock t0 q j) ^ α = t0 ^ α * (q ^ α) ^ j := by
      unfold clock
      rw [Real.mul_rpow ht0.le (pow_nonneg hq0.le j), ← Real.rpow_natCast q j,
        ← Real.rpow_mul hq0.le, mul_comm (j : ℝ) α, Real.rpow_mul hq0.le, Real.rpow_natCast]
    calc
      r (j + 1) ≤ (q / (1 - w * r j)) * r j + C * (clock t0 q j) ^ α := hrec j
      _ ≤ (q / (1 - w * r0)) * r j + C * (clock t0 q j) ^ α := by
        linarith [mul_le_mul_of_nonneg_right hfrac (hnn j)]
      _ = (q / (1 - w * r0)) * r j + (C * t0 ^ α) * (q ^ α) ^ j := by rw [hclk]; ring
  have hphase1 : ∀ j, r j ≤ (max (r 0) 0 + (C * t0 ^ α) / (μ - q / (1 - w * r0))) * μ ^ j :=
    two_base_geometric_decay hθ0_nn hqα_pos.le hθ0_μ hqα_μ
      (mul_nonneg hC (Real.rpow_pos_of_pos ht0 α).le) hrec_unif
  -- Phase 2 threshold: `θ₂ = q^{(1+α)/2} < q^α`, so choose `r_* > 0` with `q / (1 - w r_*) ≤ θ₂`.
  let θ₂ : ℝ := q ^ ((1 + α) / 2)
  have hq_lt_θ₂ : q < θ₂ := by
    have h1 : (1 + α) / 2 < (1 : ℝ) := by linarith
    calc
      q = q ^ (1 : ℝ) := (Real.rpow_one q).symm
      _ < q ^ ((1 + α) / 2) := Real.rpow_lt_rpow_of_exponent_gt hq0 hq1 h1
  have hθ₂_lt_qα : θ₂ < q ^ α := by
    have h1 : α < (1 + α) / 2 := by linarith
    exact Real.rpow_lt_rpow_of_exponent_gt hq0 hq1 h1
  have hθ₂_pos : 0 < θ₂ := Real.rpow_pos_of_pos hq0 _
  let rStar : ℝ := (1 - q / θ₂) / w
  have hrStar_pos : 0 < rStar := by
    have : q / θ₂ < 1 := (div_lt_one hθ₂_pos).2 hq_lt_θ₂
    exact div_pos (by linarith) hw0
  -- Find `J` so that `∀ j ≥ J, K₁ μ^j ≤ rStar`.
  let K₁ : ℝ := max (r 0) 0 + (C * t0 ^ α) / (μ - q / (1 - w * r0))
  have hK₁_nn : 0 ≤ K₁ :=
    add_nonneg (le_max_right _ _)
      (div_nonneg (mul_nonneg hC (Real.rpow_pos_of_pos ht0 α).le) (sub_pos.2 hθ0_μ).le)
  have hExistsJ : ∃ J : ℕ, K₁ * μ ^ J ≤ rStar := by
    by_cases hK0 : K₁ = 0
    · exact ⟨0, by rw [hK0, zero_mul]; exact hrStar_pos.le⟩
    · have hKpos : 0 < K₁ := lt_of_le_of_ne hK₁_nn (Ne.symm hK0)
      rcases exists_pow_lt_of_lt_one (div_pos hrStar_pos hKpos) hμ1 with ⟨J, hJ⟩
      refine ⟨J, ?_⟩
      have := (lt_div_iff₀ hKpos).1 hJ
      linarith
  rcases hExistsJ with ⟨J, hJ⟩
  have hr_small : ∀ j, J ≤ j → r j ≤ rStar := by
    intro j hj
    have hpow : μ ^ j ≤ μ ^ J := pow_le_pow_of_le_one hμ0 hμ1.le hj
    exact (hphase1 j).trans ((mul_le_mul_of_nonneg_left hpow hK₁_nn).trans hJ)
  -- Shifted sequence `s k = r (J + k)` obeys linear recurrence with rate `θ₂ < q^α`!
  let s : ℕ → ℝ := fun k => r (J + k)
  let tJ : ℝ := clock t0 q J
  have htJ_pos : 0 < tJ := mul_pos ht0 (pow_pos hq0 J)
  have hrec_s : ∀ k, s (k + 1) ≤ θ₂ * s k + C * (clock tJ q k) ^ α := by
    intro k
    have hclk : clock t0 q (J + k) = clock tJ q k := by
      unfold tJ clock
      rw [pow_add]
      ring
    have hrs : r (J + k) ≤ rStar := hr_small (J + k) (Nat.le_add_right J k)
    have hden_s : q / θ₂ ≤ 1 - w * r (J + k) := by
      have h1 : w * r (J + k) ≤ w * rStar := mul_le_mul_of_nonneg_left hrs hw0.le
      have h2 : w * rStar = 1 - q / θ₂ := mul_div_cancel₀ _ hw0.ne'
      linarith
    have hfrac : q / (1 - w * r (J + k)) ≤ θ₂ := by
      have hden_pos : 0 < 1 - w * r (J + k) := lt_of_lt_of_le (div_pos hq0 hθ₂_pos) hden_s
      rw [div_le_iff₀ hden_pos]
      have := mul_le_mul_of_nonneg_left hden_s hθ₂_pos.le
      have hmul : θ₂ * (q / θ₂) = q := mul_div_cancel₀ _ hθ₂_pos.ne'
      linarith
    have hstep := hrec (J + k)
    rw [show J + k + 1 = J + (k + 1) by omega, hclk] at hstep
    calc
      s (k + 1) ≤ (q / (1 - w * r (J + k))) * s k + C * (clock tJ q k) ^ α := hstep
      _ ≤ θ₂ * s k + C * (clock tJ q k) ^ α := by
        linarith [mul_le_mul_of_nonneg_right hfrac (hnn (J + k))]
  have hphase2 := linear_geometric_decay hθ₂_pos.le hq0 hθ₂_lt_qα htJ_pos hC hrec_s
  let C₂ : ℝ := max (s 0) 0 / tJ ^ α + C / (q ^ α - θ₂)
  have hC₂_nn : 0 ≤ C₂ :=
    add_nonneg (div_nonneg (le_max_right _ _) (Real.rpow_pos_of_pos htJ_pos α).le)
      (div_nonneg hC (sub_pos.2 hθ₂_lt_qα).le)
  -- For `j < J`, `clock t0 q j ≥ clock t0 q J = tJ`, so `r j / (clock t0 q j)^α ≤ r0 / tJ^α`.
  let C' : ℝ := max C₂ (r0 / tJ ^ α)
  refine ⟨C', le_trans hC₂_nn (le_max_left _ _), ?_⟩
  intro j
  by_cases hj : J ≤ j
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hj
    have hclk : clock t0 q (J + k) = clock tJ q k := by
      unfold tJ clock
      rw [pow_add]
      ring
    rw [hclk]
    exact (hphase2 k).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _)
        (Real.rpow_pos_of_pos (mul_pos htJ_pos (pow_pos hq0 k)) α).le)
  · have hlt : j ≤ J := Nat.le_of_lt (Nat.lt_of_not_ge hj)
    have hclk_ge : tJ ≤ clock t0 q j := by
      unfold tJ clock
      exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hq0.le hq1.le hlt) ht0.le
    have hrpow_ge : tJ ^ α ≤ (clock t0 q j) ^ α :=
      Real.rpow_le_rpow htJ_pos.le hclk_ge hα0.le
    calc
      r j ≤ r0 := hcap j
      _ = (r0 / tJ ^ α) * tJ ^ α := (div_mul_cancel₀ _ (Real.rpow_pos_of_pos htJ_pos α).ne').symm
      _ ≤ C' * tJ ^ α :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_pos_of_pos htJ_pos α).le
      _ ≤ C' * (clock t0 q j) ^ α :=
        mul_le_mul_of_nonneg_left hrpow_ge (le_trans hC₂_nn (le_max_left _ _))

end MobiusAndGeometricDecay

end PhaseGaugeSchur

/-!
================================================================================
## Section 4: Two-Port Dual Form & Cubic Return
================================================================================
-/

section TwoPortDualAndCubicReturn

/-! ### 4A. Exact Port-Duality Decomposition & Legendre Maximizer -/

/-- **Exact Two-Port Duality Decomposition**:
for `w, q > 0` with `w + q = 1` and any complex charges `z₁, z₂`,
`|z₁|²/w + |z₂|²/q - |z₁ + z₂|² = |q z₁ - w z₂|² / (w q)`. -/
theorem port_duality_decomposition {w q : ℝ} (hw : 0 < w) (hq : 0 < q) (hwq : w + q = 1)
    (z₁ z₂ : ℂ) :
    ‖z₁‖ ^ 2 / w + ‖z₂‖ ^ 2 / q - ‖z₁ + z₂‖ ^ 2 =
      ‖(q : ℂ) * z₁ - (w : ℂ) * z₂‖ ^ 2 / (w * q) := by
  have hcross :
      w * q * (‖z₁‖ ^ 2 / w + ‖z₂‖ ^ 2 / q - ‖z₁ + z₂‖ ^ 2) =
        q * ‖z₁‖ ^ 2 + w * ‖z₂‖ ^ 2 - w * q * ‖z₁ + z₂‖ ^ 2 := by
    field_simp [hw.ne', hq.ne']
  rw [eq_div_iff (mul_pos hw hq).ne', mul_comm, hcross]
  simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_add, Complex.normSq_sub,
    Complex.normSq_mul, Complex.normSq_ofReal]
  have hre :
      ((q : ℂ) * z₁ * starRingEnd ℂ ((w : ℂ) * z₂)).re =
        w * q * (z₁ * starRingEnd ℂ z₂).re := by
    simp only [map_mul, Complex.conj_ofReal]
    have hmul : (q : ℂ) * z₁ * ((w : ℂ) * starRingEnd ℂ z₂) =
        ((w * q : ℝ) : ℂ) * (z₁ * starRingEnd ℂ z₂) := by push_cast; ring
    rw [hmul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  rw [hre]
  linear_combination -(q * Complex.normSq z₁ + w * Complex.normSq z₂) * hwq

/-- Nonnegativity of the two-port fluctuation dual energy. -/
theorem port_duality_nonneg {w q : ℝ} (hw : 0 < w) (hq : 0 < q) (hwq : w + q = 1) (z₁ z₂ : ℂ) :
    0 ≤ ‖z₁‖ ^ 2 / w + ‖z₂‖ ^ 2 / q - ‖z₁ + z₂‖ ^ 2 := by
  rw [port_duality_decomposition hw hq hwq z₁ z₂]
  exact div_nonneg (sq_nonneg _) (mul_pos hw hq).le

/-- Exact site-fluctuation variance identity `w |f₁ - f̄|² + q |f₂ - f̄|² = w q |f₁ - f₂|²`. -/
theorem port_fluctuation_energy_eq {w q : ℝ} (hwq : w + q = 1) (f₁ f₂ : ℂ) :
    let fbar : ℂ := (w : ℂ) * f₁ + (q : ℂ) * f₂
    w * ‖f₁ - fbar‖ ^ 2 + q * ‖f₂ - fbar‖ ^ 2 = w * q * ‖f₁ - f₂‖ ^ 2 := by
  intro fbar
  have hwc : (w : ℂ) + (q : ℂ) = 1 := by exact_mod_cast hwq
  have h1 : f₁ - fbar = (q : ℂ) * (f₁ - f₂) := by
    dsimp [fbar]; linear_combination -f₁ * hwc
  have h2 : f₂ - fbar = -(w : ℂ) * (f₁ - f₂) := by
    dsimp [fbar]; linear_combination -f₂ * hwc
  rw [h1, h2, norm_mul, norm_mul, norm_neg, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs]
  linear_combination w * q * ‖f₁ - f₂‖ ^ 2 * hwq

/-- Exact Legendre–Fenchel dual bound for the single-site fluctuation energy. -/
theorem port_legendre_dual_le {w q M : ℝ} (hw : 0 < w) (hq : 0 < q) (hwq : w + q = 1)
    (hM : 0 < M) (z₁ z₂ f₁ f₂ : ℂ) :
    let fbar : ℂ := (w : ℂ) * f₁ + (q : ℂ) * f₂
    2 * (star z₁ * (f₁ - fbar) + star z₂ * (f₂ - fbar)).re -
        M * (w * ‖f₁ - fbar‖ ^ 2 + q * ‖f₂ - fbar‖ ^ 2) ≤
      M⁻¹ * (‖z₁‖ ^ 2 / w + ‖z₂‖ ^ 2 / q - ‖z₁ + z₂‖ ^ 2) := by
  intro fbar
  rw [port_fluctuation_energy_eq hwq f₁ f₂, port_duality_decomposition hw hq hwq z₁ z₂]
  have hwc : (w : ℂ) + (q : ℂ) = 1 := by exact_mod_cast hwq
  have hlin : star z₁ * (f₁ - fbar) + star z₂ * (f₂ - fbar) =
      star ((q : ℂ) * z₁ - (w : ℂ) * z₂) * (f₁ - f₂) := by
    have h1 : f₁ - fbar = (q : ℂ) * (f₁ - f₂) := by dsimp [fbar]; linear_combination -f₁ * hwc
    have h2 : f₂ - fbar = -(w : ℂ) * (f₁ - f₂) := by dsimp [fbar]; linear_combination -f₂ * hwc
    rw [h1, h2]
    simp only [star_sub, star_mul, RCLike.star_def, Complex.conj_ofReal]
    ring
  rw [hlin]
  let a : ℂ := (q : ℂ) * z₁ - (w : ℂ) * z₂
  let b : ℂ := f₁ - f₂
  have hsq_nn : 0 ≤ ‖((M * w * q : ℝ) : ℂ) * b - a‖ ^ 2 := sq_nonneg _
  have hexp :
      ‖((M * w * q : ℝ) : ℂ) * b - a‖ ^ 2 =
        (M * w * q) ^ 2 * ‖b‖ ^ 2 - 2 * (M * w * q) * (star a * b).re + ‖a‖ ^ 2 := by
    simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_sub, Complex.normSq_mul,
      Complex.normSq_ofReal]
    have hre :
        (((M * w * q : ℝ) : ℂ) * b * starRingEnd ℂ a).re =
          (M * w * q) * (star a * b).re := by
      have hmul : ((M * w * q : ℝ) : ℂ) * b * starRingEnd ℂ a =
          ((M * w * q : ℝ) : ℂ) * (star a * b) := by
        simp only [RCLike.star_def]; ring
      rw [hmul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    rw [hre]
    ring
  have hMwq : 0 < M * w * q := mul_pos (mul_pos hM hw) hq
  have hineq : 2 * (M * w * q) * (star a * b).re - (M * w * q) ^ 2 * ‖b‖ ^ 2 ≤ ‖a‖ ^ 2 := by
    linarith [hsq_nn, hexp]
  have hdiv := div_le_div_of_nonneg_right hineq hMwq.le
  have hlhs :
      (2 * (M * w * q) * (star a * b).re - (M * w * q) ^ 2 * ‖b‖ ^ 2) / (M * w * q) =
        2 * (star a * b).re - M * (w * q * ‖b‖ ^ 2) := by
    field_simp [hMwq.ne']
  have hrhs : ‖a‖ ^ 2 / (M * w * q) = M⁻¹ * (‖a‖ ^ 2 / (w * q)) := by
    field_simp [hM.ne', hw.ne', hq.ne']
  linarith [hdiv, hlhs, hrhs]

/-- Reserve-port projection recovers the exact full-sweep unperturbed target:
when `z₁ = 0`, `q · (|0|²/w + |z|²/q - |z|²) = w |z|²`. -/
theorem port_dual_reserve_projection {w q : ℝ} (hq : 0 < q) (hwq : w + q = 1)
    (z : ℂ) :
    q * (‖(0 : ℂ)‖ ^ 2 / w + ‖z‖ ^ 2 / q - ‖(0 : ℂ) + z‖ ^ 2) = w * ‖z‖ ^ 2 := by
  simp only [norm_zero, zero_pow two_ne_zero, zero_div, zero_add]
  field_simp [hq.ne']
  nlinarith

/-! ### 4B. Sharp Diagonal Propagation & Strict Port-Duality Slack -/

/-- Sharp diagonal propagation identity `q (1 + t^k) + w = 1 + q t^k`. -/
theorem sharp_diag_propagation {w q t k : ℝ} (hwq : w + q = 1) :
    q * (1 + t ^ k) + w = 1 + q * t ^ k := by
  linarith

/-- Strict port-duality slack `(q^k - q) t^k > 0` for `0 < q < 1, k < 1, t > 0`. -/
theorem port_duality_slack_pos {q t k : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hk1 : k < 1) (ht : 0 < t) :
    0 < (q ^ k - q) * t ^ k := by
  have hqlt : q < q ^ k := by
    calc
      q = q ^ (1 : ℝ) := (Real.rpow_one q).symm
      _ < q ^ k := Real.rpow_lt_rpow_of_exponent_gt hq0 hq1 hk1
  exact mul_pos (sub_pos.2 hqlt) (Real.rpow_pos_of_pos ht k)

/-- Exact slack decomposition `(1 + q t^k) + (q^k - q) t^k = 1 + (q t)^k`. -/
theorem port_duality_slack_decomp {q t k : ℝ} (hq0 : 0 ≤ q) (ht0 : 0 ≤ t) :
    (1 + q * t ^ k) + (q ^ k - q) * t ^ k = 1 + (q * t) ^ k := by
  rw [Real.mul_rpow hq0 ht0]
  ring

/-- Error absorption into the strict port-duality slack when `α > k`:
for `0 < t ≤ ((q^k - q) / C_err)^{1/(α - k)}`, `1 + q t^k + C_err t^α ≤ 1 + (q t)^k`. -/
theorem port_duality_slack_absorption {q k α C_err t : ℝ}
    (hq0 : 0 < q) (hq1 : q < 1) (hk1 : k < 1) (hkα : k < α)
    (hC : 0 < C_err) (ht0 : 0 < t)
    (ht_small : t ≤ ((q ^ k - q) / C_err) ^ ((α - k)⁻¹)) :
    1 + q * t ^ k + C_err * t ^ α ≤ 1 + (q * t) ^ k := by
  have hslack : 0 < q ^ k - q := by
    have : q < q ^ k := by
      calc
        q = q ^ (1 : ℝ) := (Real.rpow_one q).symm
        _ < q ^ k := Real.rpow_lt_rpow_of_exponent_gt hq0 hq1 hk1
    linarith
  have hdiff : 0 < α - k := sub_pos.2 hkα
  have hpow : t ^ (α - k) ≤ (q ^ k - q) / C_err := by
    calc
      t ^ (α - k) ≤ (((q ^ k - q) / C_err) ^ ((α - k)⁻¹)) ^ (α - k) :=
        Real.rpow_le_rpow ht0.le ht_small hdiff.le
      _ = (q ^ k - q) / C_err := by
        rw [← Real.rpow_mul (div_nonneg hslack.le hC.le), inv_mul_cancel₀ hdiff.ne', Real.rpow_one]
  have hmul : C_err * t ^ α ≤ (q ^ k - q) * t ^ k := by
    have ht_split : t ^ α = t ^ (α - k) * t ^ k := by
      rw [← Real.rpow_add ht0]
      congr 1
      ring
    rw [ht_split]
    have h1 : C_err * t ^ (α - k) ≤ q ^ k - q := by
      rwa [le_div_iff₀' hC] at hpow
    calc
      C_err * (t ^ (α - k) * t ^ k) = (C_err * t ^ (α - k)) * t ^ k := by ring
      _ ≤ (q ^ k - q) * t ^ k :=
        mul_le_mul_of_nonneg_right h1 (Real.rpow_pos_of_pos ht0 k).le
  linarith [port_duality_slack_decomp hq0.le ht0.le (k := k), hmul]

/-! ### 4C. Cubic-Return Algebraic Extraction -/

section CubicReturn

variable {ι : Type*} [Fintype ι]

/-- Row mass `M_j = ∑_k A_{jk}` of a symmetric nonnegative edge-weight matrix `A`. -/
def rowMass (A : ι → ι → ℝ) (j : ι) : ℝ :=
  ∑ k : ι, A j k

/-- Quadratic form `⟨u, A u⟩ = ∑_{j,k} A_{jk} u_j u_k`. -/
def quadForm (A : ι → ι → ℝ) (u : ι → ℝ) : ℝ :=
  ∑ j : ι, ∑ k : ι, A j k * u j * u k

/-- Diagonal quadratic form `⟨u, M u⟩ = ∑_j M_j u_j²`. -/
def diagForm (M : ι → ℝ) (u : ι → ℝ) : ℝ :=
  ∑ j : ι, M j * (u j) ^ 2

/-- Dirichlet form `D(u) = (1/2) ∑_{j,k} A_{jk} (u_j - u_k)²`. -/
def dirichletForm (A : ι → ι → ℝ) (u : ι → ℝ) : ℝ :=
  (1 / 2) * ∑ j : ι, ∑ k : ι, A j k * (u j - u k) ^ 2

/-- Exact Dirichlet-form identity `D(u) = ⟨u, M u⟩ - ⟨u, A u⟩` for symmetric `A`. -/
theorem dirichletForm_eq_diag_sub_quad (A : ι → ι → ℝ) (hsym : ∀ j k, A j k = A k j)
    (u : ι → ℝ) :
    dirichletForm A u = diagForm (rowMass A) u - quadForm A u := by
  unfold dirichletForm diagForm quadForm rowMass
  have h1 :
      ∑ j : ι, ∑ k : ι, A j k * (u j - u k) ^ 2 =
        (∑ j : ι, ∑ k : ι, A j k * (u j) ^ 2) -
          2 * (∑ j : ι, ∑ k : ι, A j k * u j * u k) +
          (∑ j : ι, ∑ k : ι, A j k * (u k) ^ 2) := by
    have hpt : ∀ j k : ι,
        A j k * (u j - u k) ^ 2 =
          A j k * (u j) ^ 2 - 2 * (A j k * u j * u k) + A j k * (u k) ^ 2 := by
      intro j k; ring
    simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hsym_sum :
      (∑ j : ι, ∑ k : ι, A j k * (u k) ^ 2) = ∑ j : ι, ∑ k : ι, A j k * (u j) ^ 2 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun k _ => Finset.sum_congr rfl (fun j _ => by rw [hsym j k]))
  have hrow : (∑ j : ι, (∑ k : ι, A j k) * (u j) ^ 2) = ∑ j : ι, ∑ k : ι, A j k * (u j) ^ 2 := by
    refine Finset.sum_congr rfl (fun j _ => Finset.sum_mul _ _ _)
  rw [h1, hsym_sum, hrow]
  ring

/-- `M`-weighted mean of `f`, centered vector `g = f - f̄`, and neutral charge `z = M g`. -/
theorem centered_charge_identities (A : ι → ι → ℝ) (hsym : ∀ j k, A j k = A k j)
    (f : ι → ℝ) (hMtot : ∑ j : ι, rowMass A j ≠ 0) :
    let M := rowMass A
    let Mtot := ∑ j : ι, M j
    let fbar := (∑ j : ι, M j * f j) / Mtot
    let g := fun j => f j - fbar
    let z := fun j => M j * g j
    (∑ j : ι, z j = 0) ∧
      (diagForm M g = diagForm M f - Mtot * fbar ^ 2) ∧
      (quadForm A g = quadForm A f - Mtot * fbar ^ 2) ∧
      (2 * (∑ j : ι, z j * g j) - dirichletForm A g = diagForm M g + quadForm A g) := by
  intro M Mtot fbar g z
  have hMf : ∑ j : ι, M j * f j = Mtot * fbar := by
    dsimp [fbar]
    exact (mul_div_cancel₀ _ hMtot).symm
  have hneut : ∑ j : ι, z j = 0 := by
    have : ∑ j : ι, M j * (f j - fbar) = (∑ j : ι, M j * f j) - Mtot * fbar := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
      rfl
    dsimp [z, g]
    linarith
  have hdiag : diagForm M g = diagForm M f - Mtot * fbar ^ 2 := by
    unfold diagForm
    have hpt : ∀ j : ι, M j * (f j - fbar) ^ 2 =
        M j * (f j) ^ 2 - 2 * fbar * (M j * f j) + M j * fbar ^ 2 := by
      intro j; ring
    simp_rw [g, hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      ← Finset.sum_mul]
    change (∑ j : ι, M j * (f j) ^ 2) - 2 * fbar * (∑ j : ι, M j * f j) + Mtot * fbar ^ 2 = _
    rw [hMf]
    ring
  have hquad : quadForm A g = quadForm A f - Mtot * fbar ^ 2 := by
    unfold quadForm
    have hpt : ∀ j k : ι, A j k * (f j - fbar) * (f k - fbar) =
        A j k * f j * f k - fbar * (A j k * f j) - fbar * (A j k * f k) +
          fbar ^ 2 * A j k := by
      intro j k; ring
    simp_rw [g, hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have hsum1 : ∑ j : ι, ∑ k : ι, A j k * f j = ∑ j : ι, M j * f j := by
      refine Finset.sum_congr rfl (fun j _ => by rw [← Finset.sum_mul]; rfl)
    have hsum2 : ∑ j : ι, ∑ k : ι, A j k * f k = ∑ j : ι, M j * f j := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      have : (∑ j : ι, A j k * f k) = (∑ j : ι, A k j) * f k := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl (fun j _ => by rw [hsym j k])
      exact this
    have hsum3 : ∑ j : ι, ∑ k : ι, A j k = Mtot := rfl
    rw [hsum1, hsum2, hsum3, hMf]
    ring
  have htest : 2 * (∑ j : ι, z j * g j) - dirichletForm A g = diagForm M g + quadForm A g := by
    rw [dirichletForm_eq_diag_sub_quad A hsym g]
    have hzg : ∑ j : ι, z j * g j = diagForm M g := by
      unfold diagForm
      refine Finset.sum_congr rfl (fun j _ => by dsimp [z]; ring)
    rw [hzg]
    ring
  exact ⟨hneut, hdiag, hquad, htest⟩

/-- **Cubic-Return Algebraic Extraction**:
from dual-form testing `2 ⟨z, g⟩ - D(g) ≤ X_z ≤ (1 + ε) ⟨g, M g⟩ + E_lat`,
subtracting `⟨g, M g⟩` yields `⟨g, A g⟩ ≤ ε ⟨g, M g⟩ + E_lat` and
`⟨f, A f⟩ ≤ ε ⟨f, M f⟩ + E_lat + Mtot · f̄²`. -/
theorem cubic_return_extraction (A : ι → ι → ℝ) (hsym : ∀ j k, A j k = A k j)
    (hM_nn : ∀ j, 0 ≤ rowMass A j) (hMtot : ∑ j : ι, rowMass A j ≠ 0)
    (f : ι → ℝ) {X_z ε E_lat : ℝ} (hε : 0 ≤ ε)
    (hdual_lb : 2 * (∑ j : ι, rowMass A j * (f j - (∑ k, rowMass A k * f k) / (∑ k, rowMass A k)) *
        (f j - (∑ k, rowMass A k * f k) / (∑ k, rowMass A k))) -
      dirichletForm A (fun j => f j - (∑ k, rowMass A k * f k) / (∑ k, rowMass A k)) ≤ X_z)
    (hdual_ub : X_z ≤ (1 + ε) * diagForm (rowMass A)
        (fun j => f j - (∑ k, rowMass A k * f k) / (∑ k, rowMass A k)) + E_lat) :
    let Mtot := ∑ k : ι, rowMass A k
    let fbar := (∑ k : ι, rowMass A k * f k) / Mtot
    quadForm A f ≤ ε * diagForm (rowMass A) f + E_lat + Mtot * fbar ^ 2 := by
  intro Mtot fbar
  have hids := centered_charge_identities A hsym f hMtot
  have htest := hids.2.2.2
  have hquad := hids.2.2.1
  have hdiag := hids.2.1
  have hMtot_nn : 0 ≤ Mtot := Finset.sum_nonneg (fun j _ => hM_nn j)
  have hg_le : diagForm (rowMass A) (fun j => f j - fbar) ≤ diagForm (rowMass A) f := by
    have : 0 ≤ Mtot * fbar ^ 2 := mul_nonneg hMtot_nn (sq_nonneg _)
    linarith
  have hAg : quadForm A (fun j => f j - fbar) ≤
      ε * diagForm (rowMass A) (fun j => f j - fbar) + E_lat := by
    linarith [hdual_lb, hdual_ub, htest]
  have hε_le : ε * diagForm (rowMass A) (fun j => f j - fbar) ≤ ε * diagForm (rowMass A) f :=
    mul_le_mul_of_nonneg_left hg_le hε
  linarith

/-- Exact identification `⟨f, A f⟩ = (F³)_{ii}` for `A_{jk} = P_j F_{jk} P_k` and `f_j = F_{ij}/P_j`. -/
theorem quadForm_eq_cube_diag (F : ι → ι → ℝ) (hFsym : ∀ j k, F j k = F k j)
    (P : ι → ℝ) (hP : ∀ j, P j ≠ 0) (i : ι) :
    quadForm (fun j k => P j * F j k * P k) (fun j => F i j / P j) =
      ∑ j : ι, ∑ k : ι, F i j * F j k * F k i := by
  unfold quadForm
  refine Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun k _ => ?_))
  have hj := hP j
  have hk := hP k
  rw [hFsym k i]
  field_simp [hj, hk]

/-- Reserve-port cubic-return transfer (final paragraph):
for nonnegative two-port matrix `F_port` whose reserve-reserve block is `q · F_phys`,
`(F_phys³)_{ii} ≤ q⁻³ (F_port³)_{res(i),res(i)}`. -/
theorem reserve_port_cubic_transfer (F_phys : ι → ι → ℝ)
    (F_port : ι ⊕ ι → ι ⊕ ι → ℝ) {q : ℝ} (hq : 0 < q)
    (hF_nn : ∀ a b, 0 ≤ F_port a b)
    (hres : ∀ j k, F_port (Sum.inr j) (Sum.inr k) = q * F_phys j k) (i : ι) :
    ∑ j : ι, ∑ k : ι, F_phys i j * F_phys j k * F_phys k i ≤
      q ^ (-3 : ℤ) * ∑ j : ι ⊕ ι, ∑ k : ι ⊕ ι,
        F_port (Sum.inr i) j * F_port j k * F_port k (Sum.inr i) := by
  have hsub :
      q ^ 3 * ∑ j : ι, ∑ k : ι, F_phys i j * F_phys j k * F_phys k i ≤
        ∑ j : ι ⊕ ι, ∑ k : ι ⊕ ι,
          F_port (Sum.inr i) j * F_port j k * F_port k (Sum.inr i) := by
    have hinner :
        ∀ j : ι,
          q ^ 3 * ∑ k : ι, F_phys i j * F_phys j k * F_phys k i ≤
            ∑ k : ι ⊕ ι, F_port (Sum.inr i) (Sum.inr j) *
              F_port (Sum.inr j) k * F_port k (Sum.inr i) := by
      intro j
      rw [Fintype.sum_sum_type]
      have hleft_nn : 0 ≤ ∑ k : ι, F_port (Sum.inr i) (Sum.inr j) *
          F_port (Sum.inr j) (Sum.inl k) * F_port (Sum.inl k) (Sum.inr i) :=
        Finset.sum_nonneg (fun k _ => mul_nonneg (mul_nonneg (hF_nn _ _) (hF_nn _ _)) (hF_nn _ _))
      have hright_eq :
          ∑ k : ι, F_port (Sum.inr i) (Sum.inr j) *
              F_port (Sum.inr j) (Sum.inr k) * F_port (Sum.inr k) (Sum.inr i) =
            q ^ 3 * ∑ k : ι, F_phys i j * F_phys j k * F_phys k i := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun k _ => ?_)
        rw [hres i j, hres j k, hres k i]
        ring
      linarith
    rw [Fintype.sum_sum_type, Finset.mul_sum]
    have hleft_nn : 0 ≤ ∑ j : ι, ∑ k : ι ⊕ ι,
        F_port (Sum.inr i) (Sum.inl j) * F_port (Sum.inl j) k * F_port k (Sum.inr i) :=
      Finset.sum_nonneg (fun j _ => Finset.sum_nonneg (fun k _ =>
        mul_nonneg (mul_nonneg (hF_nn _ _) (hF_nn _ _)) (hF_nn _ _)))
    have hright := Finset.sum_le_sum (s := Finset.univ) (fun j _ => hinner j)
    linarith
  have hinv : q ^ (-3 : ℤ) = (q ^ 3)⁻¹ := by simp [zpow_neg]
  rw [hinv, ← div_eq_inv_mul, le_div_iff₀' (pow_pos hq 3)]
  exact hsub

end CubicReturn

end TwoPortDualAndCubicReturn

/-!
================================================================================
## Section 5: Collapsed Terminal Metric, Shell-Sum Convergence & Reset Algebra

================================================================================
-/

section MetricShellReset

/-! ### 5A. Collapsed Terminal Metric Group-Addition Induction -/

/-- Sum of edge weights along consecutive pairs of a path `p : List V`. -/
def pathLen {V : Type*} (w : V → V → ℝ) : List V → ℝ
  | [] => 0
  | [_] => 0
  | x :: y :: rest => w x y + pathLen w (y :: rest)

/-- Collapsed edge weight: zero when either endpoint lies in terminal set `T`, else `w x y`. -/
def collapsedWeight {V : Type*} [DecidableEq V] (T : Finset V) (w : V → V → ℝ) (x y : V) : ℝ :=
  if x ∈ T ∨ y ∈ T then 0 else w x y

/-- Number of consecutive edges in `p` incident to a finite vertex subset `S`. -/
def incidentCount {V : Type*} [DecidableEq V] (S : Finset V) : List V → ℕ
  | [] => 0
  | [_] => 0
  | x :: y :: rest => (if x ∈ S ∨ y ∈ S then 1 else 0) + incidentCount S (y :: rest)

private lemma incidentCount_add_head_le {V : Type*} [DecidableEq V] (S : Finset V) :
    ∀ (p : List V), p.Nodup →
      incidentCount S p + (match p with | [] => 0 | a :: _ => if a ∈ S then 1 else 0) ≤
        2 * (p.toFinset ∩ S).card
  | [], _ => by simp [incidentCount]
  | [a], _ => by
    by_cases ha : a ∈ S
    · simp [incidentCount, ha]
    · simp [incidentCount, ha]
  | a :: b :: rest, hnd => by
    have ha_not : a ∉ b :: rest := (List.nodup_cons.1 hnd).1
    have hnd' : (b :: rest).Nodup := (List.nodup_cons.1 hnd).2
    have ih := incidentCount_add_head_le S (b :: rest) hnd'
    have hto : (a :: b :: rest).toFinset = insert a (b :: rest).toFinset := List.toFinset_cons
    have ha_not_fin : a ∉ (b :: rest).toFinset := by simpa [List.mem_toFinset] using ha_not
    by_cases ha : a ∈ S
    · have hinter : (insert a (b :: rest).toFinset) ∩ S = insert a ((b :: rest).toFinset ∩ S) := by
        ext x; simp only [Finset.mem_inter, Finset.mem_insert]; constructor
        · rintro ⟨rfl | hx, hxS⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨hx, hxS⟩
        · rintro (rfl | ⟨hx, hxS⟩)
          · exact ⟨Or.inl rfl, ha⟩
          · exact ⟨Or.inr hx, hxS⟩
      have hcard : ((a :: b :: rest).toFinset ∩ S).card = ((b :: rest).toFinset ∩ S).card + 1 := by
        rw [hto, hinter, Finset.card_insert_of_notMem (fun hm => ha_not_fin (Finset.mem_inter.1 hm).1)]
      simp only [incidentCount, ha, true_or, ↓reduceIte]
      rw [hcard]
      by_cases hb : b ∈ S <;> simp only [hb, ↓reduceIte] at ih <;> omega
    · have hinter : (insert a (b :: rest).toFinset) ∩ S = (b :: rest).toFinset ∩ S := by
        ext x; simp only [Finset.mem_inter, Finset.mem_insert]; constructor
        · rintro ⟨rfl | hx, hxS⟩
          · exact absurd hxS ha
          · exact ⟨hx, hxS⟩
        · rintro ⟨hx, hxS⟩; exact ⟨Or.inr hx, hxS⟩
      have hcard : ((a :: b :: rest).toFinset ∩ S).card = ((b :: rest).toFinset ∩ S).card := by
        rw [hto, hinter]
      rw [hcard]
      by_cases hb : b ∈ S
      · simp only [incidentCount, ha, hb, or_true, ↓reduceIte, add_zero] at ih ⊢; omega
      · simp only [incidentCount, ha, hb, or_self, ↓reduceIte, zero_add, add_zero] at ih ⊢; omega

/-- Along any simple (`Nodup`) path, a group `S` of terminals is incident to at most `2 |S|` edges. -/
theorem incidentCount_le_two_mul_card {V : Type*} [DecidableEq V] (S : Finset V)
    (p : List V) (hnd : p.Nodup) :
    incidentCount S p ≤ 2 * S.card := by
  have h1 := incidentCount_add_head_le S p hnd
  have hsub : (p.toFinset ∩ S).card ≤ S.card := Finset.card_le_card Finset.inter_subset_right
  omega

/-- Edge-incidence count is subadditive over finite unions of terminal groups. -/
theorem incidentCount_biUnion_le {V ι : Type*} [DecidableEq V] (G : Finset ι)
    (grp : ι → Finset V) :
    ∀ p : List V, incidentCount (G.biUnion grp) p ≤ ∑ i ∈ G, incidentCount (grp i) p
  | [] => by simp [incidentCount]
  | [_] => by simp [incidentCount]
  | x :: y :: rest => by
    have ih := incidentCount_biUnion_le G grp (y :: rest)
    have hstep : (if x ∈ G.biUnion grp ∨ y ∈ G.biUnion grp then 1 else 0) ≤
        ∑ i ∈ G, if x ∈ grp i ∨ y ∈ grp i then 1 else 0 := by
      by_cases h : x ∈ G.biUnion grp ∨ y ∈ G.biUnion grp
      · simp only [h, ↓reduceIte]
        rcases h with hx | hy
        · rcases Finset.mem_biUnion.1 hx with ⟨i, hiG, hxi⟩
          calc
            1 = (if x ∈ grp i ∨ y ∈ grp i then 1 else 0) := by simp [hxi]
            _ ≤ ∑ j ∈ G, if x ∈ grp j ∨ y ∈ grp j then 1 else 0 :=
              Finset.single_le_sum (f := fun j => if x ∈ grp j ∨ y ∈ grp j then 1 else 0)
                (fun _ _ => Nat.zero_le _) hiG
        · rcases Finset.mem_biUnion.1 hy with ⟨i, hiG, hyi⟩
          calc
            1 = (if x ∈ grp i ∨ y ∈ grp i then 1 else 0) := by simp [hyi]
            _ ≤ ∑ j ∈ G, if x ∈ grp j ∨ y ∈ grp j then 1 else 0 :=
              Finset.single_le_sum (f := fun j => if x ∈ grp j ∨ y ∈ grp j then 1 else 0)
                (fun _ _ => Nat.zero_le _) hiG
      · simp only [h, ↓reduceIte]
        exact Nat.zero_le _
    simp only [incidentCount, Finset.sum_add_distrib]
    omega

/-- Collapsing edges of weight `≤ 1` incident to `T` reduces path length by at most `incidentCount T p`. -/
theorem pathLen_sub_collapsed_le {V : Type*} [DecidableEq V] (T : Finset V) (w : V → V → ℝ)
    (hw1 : ∀ x y, w x y ≤ 1) :
    ∀ p : List V, pathLen w p - pathLen (collapsedWeight T w) p ≤ (incidentCount T p : ℝ)
  | [] => by simp [pathLen, incidentCount]
  | [_] => by simp [pathLen, incidentCount]
  | x :: y :: rest => by
    have ih := pathLen_sub_collapsed_le T w hw1 (y :: rest)
    simp only [pathLen, collapsedWeight, incidentCount, Nat.cast_add]
    by_cases h : x ∈ T ∨ y ∈ T
    · simp only [h, ↓reduceIte, Nat.cast_one]
      linarith [hw1 x y]
    · simp only [h, ↓reduceIte, Nat.cast_zero, zero_add]
      linarith

/-- **Collapsed Terminal Metric Group-Addition Step**:
if `oldLen ≥ a · dist - b` (`a ≤ 1`, `0 ≤ b`, `0 ≤ dist`, `a D - b > 2 M`),
`r ≤ 1 + oldLen / (a D - b)` visited groups each remove at most `2 M`, then
`newLen ≥ (a - 2 M / (a D - b)) · dist - (b + 2 M)`. -/
theorem collapsed_metric_group_step {a b D M dist oldLen newLen r : ℝ}
    (ha1 : a ≤ 1) (hb : 0 ≤ b) (hM : 0 ≤ M) (hdist : 0 ≤ dist)
    (hgap : 2 * M < a * D - b)
    (hold : a * dist - b ≤ oldLen)
    (hr : r ≤ 1 + oldLen / (a * D - b))
    (hnew : oldLen - 2 * M * r ≤ newLen) :
    (a - 2 * M / (a * D - b)) * dist - (b + 2 * M) ≤ newLen := by
  have hΔ : 0 < a * D - b := by linarith
  have hfac_pos : 0 < 1 - 2 * M / (a * D - b) := by
    rw [sub_pos, div_lt_one hΔ]; exact hgap
  have hstep1 : (1 - 2 * M / (a * D - b)) * oldLen - 2 * M ≤ newLen := by
    have : 2 * M * r ≤ 2 * M * (1 + oldLen / (a * D - b)) :=
      mul_le_mul_of_nonneg_left hr (by linarith)
    have heq : oldLen - 2 * M * (1 + oldLen / (a * D - b)) =
        (1 - 2 * M / (a * D - b)) * oldLen - 2 * M := by ring
    linarith
  have hstep2 : (1 - 2 * M / (a * D - b)) * (a * dist - b) - 2 * M ≤ newLen := by
    have := mul_le_mul_of_nonneg_left hold hfac_pos.le
    linarith
  have hslope : a - 2 * M / (a * D - b) ≤ (1 - 2 * M / (a * D - b)) * a := by
    have hnn : 0 ≤ (2 * M / (a * D - b)) * (1 - a) :=
      mul_nonneg (div_nonneg (by linarith) hΔ.le) (by linarith)
    linarith
  have hinter : -(b + 2 * M) ≤ -(1 - 2 * M / (a * D - b)) * b - 2 * M := by
    have hnn : 0 ≤ (2 * M / (a * D - b)) * b :=
      mul_nonneg (div_nonneg (by linarith) hΔ.le) hb
    linarith
  have hmul_dist := mul_le_mul_of_nonneg_right hslope hdist
  linarith

/-- Combinatorial graph-path version of the collapsed terminal metric group-addition theorem. -/
theorem collapsed_metric_path_group_step {V ι : Type*} [DecidableEq V]
    (VGroups : Finset ι) (grp : ι → Finset V) (w : V → V → ℝ) (p : List V)
    {a b D dist : ℝ} {M : ℕ}
    (hw1 : ∀ x y, w x y ≤ 1) (hnd : p.Nodup) (hsize : ∀ i ∈ VGroups, (grp i).card ≤ M)
    (ha1 : a ≤ 1) (hb : 0 ≤ b) (hdist : 0 ≤ dist)
    (hgap : 2 * (M : ℝ) < a * D - b)
    (hold : a * dist - b ≤ pathLen w p)
    (hvisit : (VGroups.card : ℝ) ≤ 1 + pathLen w p / (a * D - b)) :
    (a - 2 * (M : ℝ) / (a * D - b)) * dist - (b + 2 * (M : ℝ)) ≤
      pathLen (collapsedWeight (VGroups.biUnion grp) w) p := by
  have hloss :
      pathLen w p - pathLen (collapsedWeight (VGroups.biUnion grp) w) p ≤
        2 * (M : ℝ) * (VGroups.card : ℝ) := by
    have h1 := pathLen_sub_collapsed_le (VGroups.biUnion grp) w hw1 p
    have h2 : incidentCount (VGroups.biUnion grp) p ≤ 2 * M * VGroups.card := by
      calc
        incidentCount (VGroups.biUnion grp) p
            ≤ ∑ i ∈ VGroups, incidentCount (grp i) p := incidentCount_biUnion_le VGroups grp p
        _ ≤ ∑ i ∈ VGroups, 2 * (grp i).card :=
          Finset.sum_le_sum (fun i _ => incidentCount_le_two_mul_card (grp i) p hnd)
        _ ≤ ∑ _i ∈ VGroups, 2 * M :=
          Finset.sum_le_sum (fun i hi => Nat.mul_le_mul_left 2 (hsize i hi))
        _ = 2 * M * VGroups.card := by simp [mul_comm]
    have h2r : (incidentCount (VGroups.biUnion grp) p : ℝ) ≤ 2 * (M : ℝ) * (VGroups.card : ℝ) := by
      exact_mod_cast h2
    linarith
  exact collapsed_metric_group_step ha1 hb (Nat.cast_nonneg M) hdist hgap hold hvisit
    (by linarith)

/-- Multi-stage metric slope preservation:
if `a₀ = 1`, `a_{j+1} ≥ a_j - 6 M_j / D_j`, and `∑_{j < n} 6 M_j / D_j ≤ 1/2`, then `a_n ≥ 1/2`. -/
theorem metric_multistage_slope_ge_half {a M D : ℕ → ℝ} (ha0 : a 0 = 1)
    (hstep : ∀ j, a j - 6 * M j / D j ≤ a (j + 1)) :
    ∀ n, ∑ j ∈ Finset.range n, 6 * M j / D j ≤ 1 / 2 → (1 / 2 : ℝ) ≤ a n := by
  have htel : ∀ n, 1 - ∑ j ∈ Finset.range n, 6 * M j / D j ≤ a n := by
    intro n
    induction n with
    | zero => simp [ha0]
    | succ n ih =>
      rw [Finset.sum_range_succ]
      linarith [hstep n]
  intro n hsum
  linarith [htel n]

/-! ### 5B. Exact Geometric Shell-Sum Convergence -/

/-- Exact closed-form finite geometric shell sum `∑_{j=0}^m t_j^θ = t₀^θ (1 - q^{θ(m+1)}) / (1 - q^θ)`. -/
theorem geom_shell_sum_eq {t0 q θ : ℝ} (ht0 : 0 ≤ t0) (hq0 : 0 < q) (hq1 : q < 1)
    (hθ : 0 < θ) (m : ℕ) :
    ∑ j ∈ Finset.range (m + 1), (clock t0 q j) ^ θ =
      t0 ^ θ * (1 - (q ^ θ) ^ (m + 1)) / (1 - q ^ θ) := by
  have hterm : ∀ j : ℕ, (clock t0 q j) ^ θ = t0 ^ θ * (q ^ θ) ^ j := by
    intro j
    unfold clock
    rw [Real.mul_rpow ht0 (pow_nonneg hq0.le j), ← Real.rpow_natCast q j,
      ← Real.rpow_mul hq0.le, mul_comm (j : ℝ) θ, Real.rpow_mul hq0.le, Real.rpow_natCast]
  simp_rw [hterm, ← Finset.mul_sum]
  have hqθ_lt : q ^ θ < 1 := Real.rpow_lt_one hq0.le hq1 hθ
  have hne : q ^ θ ≠ 1 := ne_of_lt hqθ_lt
  rw [geom_sum_eq hne]
  have hden : 1 - q ^ θ ≠ 0 := sub_ne_zero.2 hne.symm
  have hden' : q ^ θ - 1 ≠ 0 := sub_ne_zero.2 hne
  field_simp [hden, hden']
  ring

/-- Uniform geometric shell-sum convergence bound `∑_{j=0}^m t_j^θ ≤ t₀^θ / (1 - q^θ)`. -/
theorem geom_shell_sum_le {t0 q θ : ℝ} (ht0 : 0 ≤ t0) (hq0 : 0 < q) (hq1 : q < 1)
    (hθ : 0 < θ) (m : ℕ) :
    ∑ j ∈ Finset.range (m + 1), (clock t0 q j) ^ θ ≤ t0 ^ θ / (1 - q ^ θ) := by
  rw [geom_shell_sum_eq ht0 hq0 hq1 hθ m]
  have hden : 0 < 1 - q ^ θ := sub_pos.2 (Real.rpow_lt_one hq0.le hq1 hθ)
  have hpow : 0 ≤ (q ^ θ) ^ (m + 1) := pow_nonneg (Real.rpow_pos_of_pos hq0 θ).le _
  have htθ : 0 ≤ t0 ^ θ := Real.rpow_nonneg ht0 θ
  refine div_le_div_of_nonneg_right ?_ hden.le
  nlinarith

/-- Geometric shell tail sum bound `∑_{j=k}^m t_j^θ ≤ t_k^θ / (1 - q^θ)`. -/
theorem geom_shell_tail_sum_le {t0 q θ : ℝ} (ht0 : 0 ≤ t0) (hq0 : 0 < q) (hq1 : q < 1)
    (hθ : 0 < θ) {k m : ℕ} (hkm : k ≤ m) :
    ∑ j ∈ Finset.Ico k (m + 1), (clock t0 q j) ^ θ ≤ (clock t0 q k) ^ θ / (1 - q ^ θ) := by
  have hshift :
      ∑ j ∈ Finset.Ico k (m + 1), (clock t0 q j) ^ θ =
        ∑ i ∈ Finset.range (m - k + 1), (clock (clock t0 q k) q i) ^ θ := by
    have hcard : m + 1 - k = m - k + 1 := by omega
    rw [Finset.sum_Ico_eq_sum_range, hcard]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    congr 1
    unfold clock
    rw [pow_add]
    ring
  rw [hshift]
  exact geom_shell_sum_le (mul_nonneg ht0 (pow_nonneg hq0.le k)) hq0 hq1 hθ (m - k)

/-! ### 5C. Coupled/Auxiliary Reset Algebra & Neumann Series -/

/-- Coupled site factor `A_i = 1 + 2 a_i r_i - t r_i²`. -/
def A_coupled (a t : ℝ) (r : ℂ) : ℂ :=
  1 + 2 * (a : ℂ) * r - (t : ℂ) * r ^ 2

/-- Coupled reset residual `U_i = A_i G_{ii} - r_i`. -/
def U_coupled (a t : ℝ) (r G_ii : ℂ) : ℂ :=
  A_coupled a t r * G_ii - r

/-- Auxiliary reset residual `U_i = ℓ_i G_{ii} - r_i / ℓ_i`. -/
def U_aux (ℓ : ℝ) (r G_ii : ℂ) : ℂ :=
  (ℓ : ℂ) * G_ii - r / (ℓ : ℂ)

/-- Exact imaginary-part numerator identity `Im(r · conj(A_i)) = (1 + t |r|²) Im(r)`. -/
theorem im_mul_conj_A_coupled (a t : ℝ) (r : ℂ) :
    (r * starRingEnd ℂ (A_coupled a t r)).im = (1 + t * ‖r‖ ^ 2) * r.im := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  unfold A_coupled
  simp [sq]
  ring

/-- **Exact Coupled `Im(r_i / A_i)` Identity**:
`Im(r_i / A_i) = (1 + t |r_i|²) Im(r_i) / |A_i|²`. -/
theorem im_div_A_coupled (a t : ℝ) (r : ℂ) :
    (r / A_coupled a t r).im = (1 + t * ‖r‖ ^ 2) * r.im / ‖A_coupled a t r‖ ^ 2 := by
  rw [Complex.div_im, ← sub_div, Complex.normSq_eq_norm_sq]
  have h1 : r.im * (A_coupled a t r).re - r.re * (A_coupled a t r).im =
      (r * starRingEnd ℂ (A_coupled a t r)).im := by
    simp [Complex.mul_im]
    ring
  rw [h1, im_mul_conj_A_coupled]

/-- Coupled diagonal Jacobian identity:
`t A_i G_{ii}² + (2 a_i - 2 t r_i) G_{ii} - 1 = (t U_i² - 1 + 2 a_i U_i) / A_i`. -/
theorem coupled_diag_deriv_eq (a t : ℝ) (r G_ii : ℂ) (hA : A_coupled a t r ≠ 0) :
    (t : ℂ) * A_coupled a t r * G_ii ^ 2 + (2 * (a : ℂ) - 2 * (t : ℂ) * r) * G_ii - 1 =
      ((t : ℂ) * (U_coupled a t r G_ii) ^ 2 - 1 + 2 * (a : ℂ) * U_coupled a t r G_ii) /
        A_coupled a t r := by
  rw [eq_div_iff hA]
  unfold U_coupled A_coupled
  ring

/-- Auxiliary diagonal Jacobian identity:
`ℓ_i (t G_{ii}²) - 1/ℓ_i = (t (ℓ_i G_{ii})² - 1) / ℓ_i`. -/
theorem aux_diag_deriv_eq (ℓ t : ℝ) (G_ii : ℂ) (hℓ : (ℓ : ℂ) ≠ 0) :
    (ℓ : ℂ) * ((t : ℂ) * G_ii ^ 2) - 1 / (ℓ : ℂ) =
      ((t : ℂ) * ((ℓ : ℂ) * G_ii) ^ 2 - 1) / (ℓ : ℂ) := by
  field_simp [hℓ]

/-- Exact Ward imaginary-part matrix identity `G - Gᴴ = Gᴴ diag(2 i t Im r) G`. -/
theorem ward_imag_matrix_eq {n : Type*} [Fintype n] [DecidableEq n]
    (M G : Matrix n n ℂ) (a : n → ℝ) (t : ℝ) (r : n → ℂ)
    (hM : Mᴴ = M)
    (hinv : (M + Matrix.diagonal (fun i => (a i : ℂ) - (t : ℂ) * r i)) * G = 1) :
    G - Gᴴ = Gᴴ * Matrix.diagonal (fun i => ((2 * t * (r i).im : ℝ) : ℂ) * Complex.I) * G := by
  let H : Matrix n n ℂ := M + Matrix.diagonal (fun i => (a i : ℂ) - (t : ℂ) * r i)
  have hH_conj : Gᴴ * Hᴴ = 1 := by
    rw [← Matrix.conjTranspose_mul, hinv, Matrix.conjTranspose_one]
  have hdiff : Hᴴ - H = Matrix.diagonal (fun i => ((2 * t * (r i).im : ℝ) : ℂ) * Complex.I) := by
    ext i j
    have hMij : star (M j i) = M i j := congrFun (congrFun hM i) j
    simp only [H, Matrix.sub_apply, Matrix.conjTranspose_apply, Matrix.add_apply,
      star_add, hMij, Matrix.diagonal_apply]
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte, add_sub_add_left_eq_sub, RCLike.star_def,
        map_sub, map_mul, Complex.conj_ofReal]
      apply Complex.ext
      · simp [Complex.mul_re]
      · simp [Complex.mul_im]; ring
    · have hji : j ≠ i := Ne.symm hij
      simp [hij, hji]
  calc
    G - Gᴴ = Gᴴ * Hᴴ * G - Gᴴ * (H * G) := by rw [hH_conj, hinv, Matrix.one_mul, Matrix.mul_one]
    _ = Gᴴ * (Hᴴ - H) * G := by simp [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
    _ = Gᴴ * Matrix.diagonal (fun i => ((2 * t * (r i).im : ℝ) : ℂ) * Complex.I) * G := by
      rw [hdiff]

/-- Exact diagonal Ward identity `Im(G_{ii}) = ∑_j t Im(r_j) |G_{ji}|²`. -/
theorem ward_diag_imag_eq {n : Type*} [Fintype n] [DecidableEq n]
    (M G : Matrix n n ℂ) (a : n → ℝ) (t : ℝ) (r : n → ℂ)
    (hM : Mᴴ = M)
    (hinv : (M + Matrix.diagonal (fun i => (a i : ℂ) - (t : ℂ) * r i)) * G = 1) (i : n) :
    (G i i).im = ∑ j : n, t * (r j).im * ‖G j i‖ ^ 2 := by
  have hmat := congrFun (congrFun (ward_imag_matrix_eq M G a t r hM hinv) i) i
  have him := congrArg Complex.im hmat
  have hlhs : (G i i - Gᴴ i i).im = 2 * (G i i).im := by
    simp only [Matrix.conjTranspose_apply, Complex.sub_im, RCLike.star_def, Complex.conj_im]
    ring
  have hrhs :
      ((Gᴴ * Matrix.diagonal (fun k => ((2 * t * (r k).im : ℝ) : ℂ) * Complex.I) * G) i i).im =
        2 * ∑ j : n, t * (r j).im * ‖G j i‖ ^ 2 := by
    rw [Matrix.mul_apply, Complex.im_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [Matrix.mul_diagonal, Matrix.conjTranspose_apply]
    have hnorm : star (G j i) * G j i = ((‖G j i‖ ^ 2 : ℝ) : ℂ) := by
      rw [RCLike.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have hrew :
        star (G j i) * (((2 * t * (r j).im : ℝ) : ℂ) * Complex.I) * G j i =
          (((2 * t * (r j).im * ‖G j i‖ ^ 2 : ℝ) : ℂ)) * Complex.I := by
      calc
        star (G j i) * (((2 * t * (r j).im : ℝ) : ℂ) * Complex.I) * G j i
            = (((2 * t * (r j).im : ℝ) : ℂ) * (star (G j i) * G j i)) * Complex.I := by ring
        _ = (((2 * t * (r j).im : ℝ) : ℂ) * ((‖G j i‖ ^ 2 : ℝ) : ℂ)) * Complex.I := by rw [hnorm]
        _ = (((2 * t * (r j).im * ‖G j i‖ ^ 2 : ℝ) : ℂ)) * Complex.I := by push_cast; ring
    rw [hrew, Complex.mul_I_im, Complex.ofReal_re]
    ring
  simp only [Matrix.sub_apply] at him
  linarith

/-- Truncated Neumann series `P_N = (1/2) ∑_{j=0}^{N-1} B^j` for `B = (I + K)/2`. -/
def neumannPartial {n : Type*} [Fintype n] [DecidableEq n] (B : Matrix n n ℂ) (N : ℕ) :
    Matrix n n ℂ :=
  ((1 : ℂ) / 2) • ∑ j ∈ Finset.range N, B ^ j

lemma one_sub_K_eq_two_one_sub_B {n : Type*} [Fintype n] [DecidableEq n] (K : Matrix n n ℂ) :
    1 - K = (2 : ℂ) • (1 - ((1 : ℂ) / 2) • (1 + K)) := by
  ext i j
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  ring

/-- Exact finite Neumann telescoping `(1 - K) · ((1/2) ∑_{j < N} B^j) = 1 - B^N`. -/
theorem neumann_partial_mul_right {n : Type*} [Fintype n] [DecidableEq n]
    (K : Matrix n n ℂ) (N : ℕ) :
    let B := ((1 : ℂ) / 2) • ((1 : Matrix n n ℂ) + K)
    (1 - K) * neumannPartial B N = 1 - B ^ N := by
  intro B
  unfold neumannPartial
  rw [one_sub_K_eq_two_one_sub_B K, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  have h1 : ((2 : ℂ) * ((1 : ℂ) / 2)) = 1 := by norm_num
  rw [h1, one_smul]
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, Matrix.mul_add, ih, pow_succ']
    simp only [Matrix.sub_mul, Matrix.one_mul]
    abel

/-- Exact finite Neumann telescoping (left) `((1/2) ∑_{j < N} B^j) · (1 - K) = 1 - B^N`. -/
theorem neumann_partial_mul_left {n : Type*} [Fintype n] [DecidableEq n]
    (K : Matrix n n ℂ) (N : ℕ) :
    let B := ((1 : ℂ) / 2) • ((1 : Matrix n n ℂ) + K)
    neumannPartial B N * (1 - K) = 1 - B ^ N := by
  intro B
  unfold neumannPartial
  rw [one_sub_K_eq_two_one_sub_B K, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  have h1 : (((1 : ℂ) / 2) * (2 : ℂ)) = 1 := by norm_num
  rw [h1, one_smul]
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, Matrix.add_mul, ih, pow_succ]
    simp only [Matrix.mul_sub, Matrix.mul_one]
    abel

/-- Exact Neumann series remainder `P - P_N = P B^N` when `(1 - K) P = 1`. -/
theorem neumann_inv_sub_partial {n : Type*} [Fintype n] [DecidableEq n]
    (K P : Matrix n n ℂ) (hP : (1 - K) * P = 1) (N : ℕ) :
    let B := ((1 : ℂ) / 2) • ((1 : Matrix n n ℂ) + K)
    P - neumannPartial B N = B ^ N * P := by
  intro B
  have hleft := neumann_partial_mul_left K N
  calc
    P - neumannPartial B N
        = P - neumannPartial B N * ((1 - K) * P) := by rw [hP, Matrix.mul_one]
    _ = P - (neumannPartial B N * (1 - K)) * P := by rw [Matrix.mul_assoc]
    _ = P - (1 - B ^ N) * P := by rw [hleft]
    _ = B ^ N * P := by simp [Matrix.sub_mul]

/-- Operator-norm bound on `(1 - K)⁻¹` and Neumann truncation remainder under `‖B‖ ≤ ρ < 1`.
-/
theorem neumann_inv_and_remainder_norm_le {n : Type*} [Fintype n] [DecidableEq n]
    (K P : Matrix n n ℂ) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hP : (1 - K) * P = 1)
    (hB : ∀ v : n → ℂ, vecNormSq ((((1 : ℂ) / 2) • (1 + K)) *ᵥ v) ≤ ρ ^ 2 * vecNormSq v)
    (N : ℕ) (v : n → ℂ) :
    let B := ((1 : ℂ) / 2) • ((1 : Matrix n n ℂ) + K)
    Real.sqrt (vecNormSq (P *ᵥ v)) ≤ (1 / (2 * (1 - ρ))) * Real.sqrt (vecNormSq v) ∧
      Real.sqrt (vecNormSq ((P - neumannPartial B N) *ᵥ v)) ≤
        (ρ ^ N / (2 * (1 - ρ))) * Real.sqrt (vecNormSq v) := by
  intro B
  have hPbound : Real.sqrt (vecNormSq (P *ᵥ v)) ≤ (1 / (2 * (1 - ρ))) * Real.sqrt (vecNormSq v) := by
    let u : n → ℂ := P *ᵥ v
    have huv : (2 : ℂ) • (u - B *ᵥ u) = v := by
      have h1 : (1 - K) *ᵥ u = v := by simp only [u, Matrix.mulVec_mulVec, hP, Matrix.one_mulVec]
      rw [one_sub_K_eq_two_one_sub_B K] at h1
      simpa [B, Matrix.smul_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec] using h1
    have htri : Real.sqrt (vecNormSq u) ≤
        Real.sqrt (vecNormSq (u - B *ᵥ u)) + Real.sqrt (vecNormSq (B *ᵥ u)) := by
      have hsum : u = (u - B *ᵥ u) + B *ᵥ u := by ext i; simp
      conv_lhs => rw [hsum]
      exact sqrt_vecNormSq_add_le _ _
    have hBu : Real.sqrt (vecNormSq (B *ᵥ u)) ≤ ρ * Real.sqrt (vecNormSq u) := by
      calc
        Real.sqrt (vecNormSq (B *ᵥ u)) ≤ Real.sqrt (ρ ^ 2 * vecNormSq u) :=
          Real.sqrt_le_sqrt (hB u)
        _ = ρ * Real.sqrt (vecNormSq u) := by
          rw [Real.sqrt_mul (sq_nonneg ρ), Real.sqrt_sq hρ0]
    have hdiff : Real.sqrt (vecNormSq (u - B *ᵥ u)) = (1 / 2) * Real.sqrt (vecNormSq v) := by
      have hv2 : vecNormSq v = 4 * vecNormSq (u - B *ᵥ u) := by
        rw [← huv, vecNormSq_smul]
        norm_num
      rw [hv2, Real.sqrt_mul (by norm_num), show Real.sqrt 4 = 2 by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      ring
    have hden : 0 < 2 * (1 - ρ) := by linarith
    have hlin : (1 - ρ) * Real.sqrt (vecNormSq u) ≤ (1 / 2) * Real.sqrt (vecNormSq v) := by
      linarith
    have hdiv : Real.sqrt (vecNormSq u) ≤ ((1 / 2) * Real.sqrt (vecNormSq v)) / (1 - ρ) :=
      (le_div_iff₀ (by linarith)).2 (by linarith)
    calc
      Real.sqrt (vecNormSq u) ≤ ((1 / 2) * Real.sqrt (vecNormSq v)) / (1 - ρ) := hdiv
      _ = (1 / (2 * (1 - ρ))) * Real.sqrt (vecNormSq v) := by
        have h1ρ : (1 - ρ) ≠ 0 := by linarith
        field_simp [h1ρ]
  have hpow : ∀ k (w : n → ℂ), Real.sqrt (vecNormSq ((B ^ k) *ᵥ w)) ≤
      ρ ^ k * Real.sqrt (vecNormSq w) := by
    intro k
    induction k with
    | zero => intro w; simp
    | succ k ih =>
      intro w
      rw [pow_succ', ← Matrix.mulVec_mulVec]
      calc
        Real.sqrt (vecNormSq (B *ᵥ ((B ^ k) *ᵥ w)))
            ≤ Real.sqrt (ρ ^ 2 * vecNormSq ((B ^ k) *ᵥ w)) := Real.sqrt_le_sqrt (hB _)
        _ = ρ * Real.sqrt (vecNormSq ((B ^ k) *ᵥ w)) := by
          rw [Real.sqrt_mul (sq_nonneg ρ), Real.sqrt_sq hρ0]
        _ ≤ ρ * (ρ ^ k * Real.sqrt (vecNormSq w)) := mul_le_mul_of_nonneg_left (ih w) hρ0
        _ = ρ ^ (k + 1) * Real.sqrt (vecNormSq w) := by rw [pow_succ']; ring
  refine ⟨hPbound, ?_⟩
  rw [neumann_inv_sub_partial K P hP N, ← Matrix.mulVec_mulVec]
  calc
    Real.sqrt (vecNormSq ((B ^ N) *ᵥ (P *ᵥ v)))
        ≤ ρ ^ N * Real.sqrt (vecNormSq (P *ᵥ v)) := hpow N (P *ᵥ v)
    _ ≤ ρ ^ N * ((1 / (2 * (1 - ρ))) * Real.sqrt (vecNormSq v)) :=
      mul_le_mul_of_nonneg_left hPbound (pow_nonneg hρ0 N)
    _ = (ρ ^ N / (2 * (1 - ρ))) * Real.sqrt (vecNormSq v) := by ring

/-- Block-end contraction for finite-depth local resets:
if `b_{k+1} ≤ θ b_k + δ` (`0 ≤ θ < 1`, `δ ≥ 0`), then `b_K ≤ θ^K b_0 + δ / (1 - θ)`. -/
theorem reset_block_contraction {θ δ : ℝ} {b : ℕ → ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ < 1)
    (hδ : 0 ≤ δ) (hrec : ∀ k, b (k + 1) ≤ θ * b k + δ) :
    ∀ K, b K ≤ θ ^ K * b 0 + δ / (1 - θ) := by
  have h1θ : 0 < 1 - θ := sub_pos.2 hθ1
  intro K
  induction K with
  | zero =>
    simp only [pow_zero, one_mul]
    linarith [div_nonneg hδ h1θ.le]
  | succ K ih =>
    have hstep : θ * (δ / (1 - θ)) + δ = δ / (1 - θ) := by
      field_simp [h1θ.ne']
      ring
    calc
      b (K + 1) ≤ θ * b K + δ := hrec K
      _ ≤ θ * (θ ^ K * b 0 + δ / (1 - θ)) + δ := by
        linarith [mul_le_mul_of_nonneg_left ih hθ0]
      _ = θ ^ (K + 1) * b 0 + (θ * (δ / (1 - θ)) + δ) := by rw [pow_succ']; ring
      _ = θ ^ (K + 1) * b 0 + δ / (1 - θ) := by rw [hstep]

end MetricShellReset

end

end AndersonTools.Replay
