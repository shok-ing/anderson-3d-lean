import Anderson3D.StageState

/-!
# Clocks, reports and flips for a general sequence of steps

`q j = 1 - w_j` is the retention at step `j`, `hP q j = ∏_{i<j} q i`, `λ² = σ² / (1 - hP q m)`,
`t_j = λ² hP q j`. The report at stage `j` has size `√(λ² - t_j)` and the flip probability at step `j` is
`(1 - √((1 - hP q j) / (1 - hP q (j+1)))) / 2`.

* For a constant sequence these are the definitions of `Replay` (`clockV_const`, `flipP_const`, ...).
* `repMag_terminal`: the last report has size `σ`. `condMean_eq`: the reports are a martingale.
* `prod_one_sub_two_flipP`: a direct question from stage `n` to stage `b` has the reversal probability
  `(1 - √((1 - h_n)/(1 - h_b)))/2`.
* `sum_clockV_rpow_le`, `sum_clockV_rpow_neg_le`, `card_mul_log_le`, `sum_flipP_tail_le`: the sums over
  stages, with constants that depend only on an upper bound `hi` of the retentions.
* `last3`: constant steps, then three free ones. `exists_last3_eq`: three last retentions in
  `[q, (1+q)/2]` reach every value `h ≤ q²` of `hP`.
-/

namespace Anderson3D.VarStep

open scoped BigOperators
open Finset
open AndersonTools

noncomputable section

/-- Product of the first `j` retentions. -/
def hP (q : ℕ → ℝ) (j : ℕ) : ℝ := ∏ i ∈ range j, q i

/-- `λ² = σ² / (1 - h_m)`. -/
def lamSqV (σ : ℝ) (q : ℕ → ℝ) (m : ℕ) : ℝ := σ ^ 2 / (1 - hP q m)

/-- `t_j = λ² h_j`. -/
def clockV (σ : ℝ) (q : ℕ → ℝ) (m j : ℕ) : ℝ := lamSqV σ q m * hP q j

/-- Size of the report at stage `n`. -/
def repMag (σ : ℝ) (q : ℕ → ℝ) (m n : ℕ) : ℝ := Real.sqrt (lamSqV σ q m * (1 - hP q n))

/-- Flip probability at step `n`. -/
def flipP (q : ℕ → ℝ) (n : ℕ) : ℝ := (1 - Real.sqrt ((1 - hP q n) / (1 - hP q (n + 1)))) / 2

/-- All retentions lie in `[lo, hi]` with `0 < lo` and `hi < 1`. -/
structure Ret (q : ℕ → ℝ) (lo hi : ℝ) : Prop where
  lo_pos : 0 < lo
  hi_lt : hi < 1
  le_lo : ∀ j, lo ≤ q j
  le_hi : ∀ j, q j ≤ hi

/-! ## 1. A constant sequence -/

lemma hP_const (c : ℝ) (j : ℕ) : hP (fun _ => c) j = c ^ j := by simp [hP]

lemma lamSqV_const (σ c : ℝ) (m : ℕ) : lamSqV σ (fun _ => c) m = Replay.lambdaSq σ c m := by
  simp [lamSqV, Replay.lambdaSq, hP_const]

lemma clockV_const (σ c : ℝ) (m j : ℕ) : clockV σ (fun _ => c) m j = Replay.clockM σ c m j := by
  simp [clockV, Replay.clockM, hP_const, lamSqV_const]

lemma repMag_const (σ c : ℝ) (m n : ℕ) : repMag σ (fun _ => c) m n = Replay.reportMag σ c m n := by
  simp [repMag, Replay.reportMag, hP_const, lamSqV_const]

lemma flipP_const (c : ℝ) (n : ℕ) : flipP (fun _ => c) n = Replay.flipProb c n := by
  simp [flipP, Replay.flipProb, hP_const]

/-! ## 2. The clock -/

@[simp] lemma hP_zero (q : ℕ → ℝ) : hP q 0 = 1 := by simp [hP]

lemma hP_succ (q : ℕ → ℝ) (j : ℕ) : hP q (j + 1) = hP q j * q j := by simp [hP, prod_range_succ]

lemma hP_congr {q q' : ℕ → ℝ} {j : ℕ} (h : ∀ i < j, q i = q' i) : hP q j = hP q' j :=
  prod_congr rfl fun i hi => h i (mem_range.1 hi)

/-- `t_{j+1} = q_j t_j`. -/
theorem clockV_succ (σ : ℝ) (q : ℕ → ℝ) (m j : ℕ) :
    clockV σ q m (j + 1) = q j * clockV σ q m j := by
  unfold clockV; rw [hP_succ]; ring

lemma clockV_zero (σ : ℝ) (q : ℕ → ℝ) (m : ℕ) : clockV σ q m 0 = lamSqV σ q m := by simp [clockV]

namespace Ret

variable {q : ℕ → ℝ} {lo hi : ℝ} (R : Ret q lo hi)
include R

lemma pos (j : ℕ) : 0 < q j := R.lo_pos.trans_le (R.le_lo j)
lemma lt_one (j : ℕ) : q j < 1 := (R.le_hi j).trans_lt R.hi_lt
lemma hi_pos : 0 < hi := (R.pos 0).trans_le (R.le_hi 0)

lemma hP_pos (j : ℕ) : 0 < hP q j := prod_pos fun i _ => R.pos i

lemma hP_succ_lt (j : ℕ) : hP q (j + 1) < hP q j := by
  rw [hP_succ]; exact mul_lt_of_lt_one_right (R.hP_pos j) (R.lt_one j)

lemma hP_anti : StrictAnti (hP q) := strictAnti_nat_of_succ_lt R.hP_succ_lt

lemma hP_le_one (j : ℕ) : hP q j ≤ 1 := by simpa using R.hP_anti.antitone (Nat.zero_le j)

lemma hP_lt_one {j : ℕ} (hj : 0 < j) : hP q j < 1 := by simpa using R.hP_anti hj

lemma one_sub_pos {j : ℕ} (hj : 0 < j) : 0 < 1 - hP q j := sub_pos.2 (R.hP_lt_one hj)
lemma one_sub_nonneg (j : ℕ) : 0 ≤ 1 - hP q j := sub_nonneg.2 (R.hP_le_one j)

/-- `h_{j+k} ≤ h_j hi^k`. -/
lemma hP_add_le (j k : ℕ) : hP q (j + k) ≤ hP q j * hi ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← add_assoc, hP_succ, pow_succ, ← mul_assoc]
    exact mul_le_mul ih (R.le_hi _) (R.pos _).le (mul_nonneg (R.hP_pos j).le (pow_nonneg R.hi_pos.le _))

/-- `h_j lo^k ≤ h_{j+k}`. -/
lemma le_hP_add (j k : ℕ) : hP q j * lo ^ k ≤ hP q (j + k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← add_assoc, hP_succ, pow_succ, ← mul_assoc]
    exact mul_le_mul ih (R.le_lo _) R.lo_pos.le (R.hP_pos _).le

variable {σ : ℝ} {m : ℕ}

lemma lamSqV_pos (hσ : 0 < σ) (hm : 0 < m) : 0 < lamSqV σ q m :=
  div_pos (sq_pos_of_pos hσ) (R.one_sub_pos hm)

lemma lamSqV_nonneg (hm : 0 < m) : 0 ≤ lamSqV σ q m :=
  div_nonneg (sq_nonneg σ) (R.one_sub_pos hm).le

lemma clockV_pos (hσ : 0 < σ) (hm : 0 < m) (j : ℕ) : 0 < clockV σ q m j :=
  mul_pos (R.lamSqV_pos hσ hm) (R.hP_pos j)

lemma clockV_anti (hm : 0 < m) : Antitone (clockV σ q m) := fun _ _ h =>
  mul_le_mul_of_nonneg_left (R.hP_anti.antitone h) (R.lamSqV_nonneg hm)

lemma clockV_add_le (hm : 0 < m) (j k : ℕ) : clockV σ q m (j + k) ≤ clockV σ q m j * hi ^ k := by
  unfold clockV; rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (R.hP_add_le j k) (R.lamSqV_nonneg hm)

lemma le_clockV_add (hm : 0 < m) (j k : ℕ) : clockV σ q m j * lo ^ k ≤ clockV σ q m (j + k) := by
  unfold clockV; rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (R.le_hP_add j k) (R.lamSqV_nonneg hm)

/-- `t_j ≤ 4 σ²` when `h_m ≤ 3/4`. -/
lemma clockV_le_four_sq (h34 : hP q m ≤ 3 / 4) (hm : 0 < m) (j : ℕ) : clockV σ q m j ≤ 4 * σ ^ 2 := by
  refine (R.clockV_anti hm (Nat.zero_le j)).trans ?_
  rw [clockV_zero, lamSqV, div_le_iff₀ (by linarith)]
  nlinarith [sq_nonneg σ]

/-- `t_0 - t_m = σ²`: the clock runs through exactly the variance of one sign. -/
theorem clockV_total (hm : 0 < m) : clockV σ q m 0 - clockV σ q m m = σ ^ 2 := by
  have h := (R.one_sub_pos hm).ne'
  unfold clockV lamSqV
  rw [hP_zero]; field_simp

end Ret

/-! ## 3. Reports and flips -/

lemma repMag_nonneg (σ : ℝ) (q : ℕ → ℝ) (m n : ℕ) : 0 ≤ repMag σ q m n := Real.sqrt_nonneg _

lemma one_sub_two_flipP (q : ℕ → ℝ) (n : ℕ) :
    1 - 2 * flipP q n = Real.sqrt ((1 - hP q n) / (1 - hP q (n + 1))) := by unfold flipP; ring

section Reports

variable {q : ℕ → ℝ} {lo hi σ : ℝ} {m : ℕ} (R : Ret q lo hi)
include R

/-- `a_n² + t_n = λ²`. -/
theorem repMag_sq_add_clockV (hm : 0 < m) (n : ℕ) :
    repMag σ q m n ^ 2 + clockV σ q m n = lamSqV σ q m := by
  unfold repMag clockV
  rw [Real.sq_sqrt (mul_nonneg (R.lamSqV_nonneg hm) (R.one_sub_nonneg n))]; ring

/-- **The last report has size `σ`.** -/
theorem repMag_terminal (hσ : 0 ≤ σ) (hm : 0 < m) : repMag σ q m m = σ := by
  unfold repMag lamSqV
  rw [div_mul_cancel₀ _ (R.one_sub_pos hm).ne', Real.sqrt_sq hσ]

lemma flip_ratio_le_one (n : ℕ) : (1 - hP q n) / (1 - hP q (n + 1)) ≤ 1 :=
  (div_le_one (R.one_sub_pos n.succ_pos)).2 (by linarith [R.hP_succ_lt n])

lemma flip_ratio_nonneg (n : ℕ) : 0 ≤ (1 - hP q n) / (1 - hP q (n + 1)) :=
  div_nonneg (R.one_sub_nonneg n) (R.one_sub_nonneg _)

theorem flipP_bounds (n : ℕ) : 0 ≤ flipP q n ∧ flipP q n ≤ 1 / 2 := by
  have h1 : Real.sqrt ((1 - hP q n) / (1 - hP q (n + 1))) ≤ 1 :=
    Real.sqrt_le_one.2 (flip_ratio_le_one R n)
  have h2 := Real.sqrt_nonneg ((1 - hP q n) / (1 - hP q (n + 1)))
  unfold flipP; constructor <;> linarith

/-- `p_n ≤ h_n / 2`. -/
theorem flipP_le_half (n : ℕ) : flipP q n ≤ hP q n / 2 := by
  have h0 := flip_ratio_nonneg R n
  have h1 := flip_ratio_le_one R n
  have h2 : (1 - hP q n) / (1 - hP q (n + 1)) ≤ Real.sqrt ((1 - hP q n) / (1 - hP q (n + 1))) :=
    Real.le_sqrt_of_sq_le (by nlinarith)
  have hd := R.one_sub_pos n.succ_pos
  have h3 : 1 - hP q n ≤ (1 - hP q n) / (1 - hP q (n + 1)) := by
    rw [le_div_iff₀ hd]
    nlinarith [R.one_sub_nonneg n, R.hP_pos (n + 1)]
  unfold flipP; linarith

/-- `(1 - 2 p_n) |a_{n+1}| = |a_n|`. -/
theorem one_sub_two_flipP_mul (n : ℕ) :
    (1 - 2 * flipP q n) * repMag σ q m (n + 1) = repMag σ q m n := by
  have hd := R.one_sub_pos n.succ_pos
  rw [one_sub_two_flipP]; unfold repMag
  rw [← Real.sqrt_mul (flip_ratio_nonneg R n)]
  congr 1; field_simp

/-- **Martingale property**: the mean of the next report given the sign `s` is the present report. -/
theorem condMean_eq (n : ℕ) (s : ℝ) :
    (1 - flipP q n) * (s * repMag σ q m (n + 1)) + flipP q n * (-s * repMag σ q m (n + 1)) =
      s * repMag σ q m n := by
  rw [← one_sub_two_flipP_mul (σ := σ) (m := m) R n]; ring

/-- **Conditional variance** `w_n t_n`. -/
theorem condVar_eq (hm : 0 < m) (n : ℕ) {s : ℝ} (hs : s ^ 2 = 1) :
    (1 - flipP q n) * (s * repMag σ q m (n + 1) - s * repMag σ q m n) ^ 2 +
      flipP q n * (-s * repMag σ q m (n + 1) - s * repMag σ q m n) ^ 2 =
      (1 - q n) * clockV σ q m n := by
  have h1 := condMean_eq (σ := σ) (m := m) R n s
  have h2 := repMag_sq_add_clockV (σ := σ) R hm n
  have h3 := repMag_sq_add_clockV (σ := σ) R hm (n + 1)
  rw [clockV_succ] at h3
  have h4 : (1 - flipP q n) * (s * repMag σ q m (n + 1) - s * repMag σ q m n) ^ 2 +
      flipP q n * (-s * repMag σ q m (n + 1) - s * repMag σ q m n) ^ 2 =
      s ^ 2 * repMag σ q m (n + 1) ^ 2 - 2 * (s * repMag σ q m n) *
        ((1 - flipP q n) * (s * repMag σ q m (n + 1)) + flipP q n * (-s * repMag σ q m (n + 1))) +
      s ^ 2 * repMag σ q m n ^ 2 := by ring
  have h5 : (s * repMag σ q m n) * (s * repMag σ q m n) = s ^ 2 * repMag σ q m n ^ 2 := by ring
  rw [h4, h1, mul_assoc 2, h5, hs]; linarith

/-- **A direct question from stage `n` to stage `b`** uses the flips in between: the product of the
contractions is `√((1 - h_n)/(1 - h_b))`. -/
theorem prod_one_sub_two_flipP {n b : ℕ} (hn : 0 < n) (hnb : n ≤ b) :
    ∏ i ∈ Ico n b, (1 - 2 * flipP q i) = Real.sqrt ((1 - hP q n) / (1 - hP q b)) := by
  induction b, hnb using Nat.le_induction with
  | base => simp [div_self (R.one_sub_pos hn).ne']
  | succ b hnb ih =>
    have h1 := (R.one_sub_pos (hn.trans_le hnb)).ne'
    rw [prod_Ico_succ_top hnb, ih, one_sub_two_flipP,
      ← Real.sqrt_mul (div_nonneg (R.one_sub_nonneg n) (R.one_sub_nonneg b))]
    congr 1; field_simp

end Reports

/-! ## 4. Sums over stages -/

section Sums

variable {q : ℕ → ℝ} {lo hi σ : ℝ} {m : ℕ} (R : Ret q lo hi)
include R

/-- **Later stages**: `∑_{j ≥ i} t_j^θ ≤ t_i^θ / (1 - hi^θ)`. -/
theorem sum_clockV_rpow_le (hσ : 0 < σ) (hm : 0 < m) {θ : ℝ} (hθ : 0 < θ) (i : ℕ) (S : Finset ℕ)
    (hS : ∀ j ∈ S, i ≤ j) :
    ∑ j ∈ S, clockV σ q m j ^ θ ≤ clockV σ q m i ^ θ / (1 - hi ^ θ) := by
  have h0 := R.hi_pos
  have hr0 : 0 ≤ hi ^ θ := Real.rpow_nonneg h0.le θ
  have hr1 : hi ^ θ < 1 := Real.rpow_lt_one h0.le R.hi_lt hθ
  have hc := (R.clockV_pos hσ hm i).le
  have hsum := summable_geometric_of_lt_one hr0 hr1
  have hinj : Set.InjOn (fun j => j - i) (S : Set ℕ) := fun a ha b hb h => by
    have := hS a ha; have := hS b hb; dsimp only at h; omega
  calc ∑ j ∈ S, clockV σ q m j ^ θ ≤ ∑ j ∈ S, clockV σ q m i ^ θ * (hi ^ θ) ^ (j - i) := by
        refine sum_le_sum fun j hj => ?_
        obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (hS j hj)
        rw [Nat.add_sub_cancel_left, ← Real.rpow_natCast, ← Real.rpow_mul h0.le, mul_comm θ,
          Real.rpow_mul h0.le, Real.rpow_natCast, ← Real.mul_rpow hc (pow_nonneg h0.le k)]
        exact Real.rpow_le_rpow (R.clockV_pos hσ hm _).le (R.clockV_add_le hm i k) hθ.le
    _ = clockV σ q m i ^ θ * ∑ k ∈ S.image fun j => j - i, (hi ^ θ) ^ k := by
        rw [sum_image hinj, mul_sum]
    _ ≤ clockV σ q m i ^ θ * (1 - hi ^ θ)⁻¹ := by
        refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hc _)
        rw [← tsum_geometric_of_lt_one hr0 hr1]
        exact hsum.sum_le_tsum _ fun k _ => pow_nonneg hr0 k
    _ = _ := (div_eq_mul_inv _ _).symm

/-- **Earlier stages**: `∑_{j ≤ i} t_j^{-β} ≤ t_i^{-β} / (1 - hi^β)`. -/
theorem sum_clockV_rpow_neg_le (hσ : 0 < σ) (hm : 0 < m) {β : ℝ} (hβ : 0 < β) (i : ℕ) :
    ∑ j ∈ range (i + 1), clockV σ q m j ^ (-β) ≤ clockV σ q m i ^ (-β) / (1 - hi ^ β) := by
  have h0 := R.hi_pos
  have hr0 : 0 ≤ hi ^ β := Real.rpow_nonneg h0.le β
  have hr1 : hi ^ β < 1 := Real.rpow_lt_one h0.le R.hi_lt hβ
  have hd : 0 < 1 - hi ^ β := by linarith
  have key : ∀ j, clockV σ q m j ^ (-β) ≤ hi ^ β * clockV σ q m (j + 1) ^ (-β) := fun j => by
    have h1 := R.clockV_pos hσ hm j
    have h2 := R.clockV_pos hσ hm (j + 1)
    have h3 : clockV σ q m (j + 1) ≤ hi * clockV σ q m j := by
      rw [clockV_succ]; exact mul_le_mul_of_nonneg_right (R.le_hi j) h1.le
    have h4 : clockV σ q m (j + 1) ^ β ≤ hi ^ β * clockV σ q m j ^ β := by
      rw [← Real.mul_rpow h0.le h1.le]; exact Real.rpow_le_rpow h2.le h3 hβ.le
    have h5 := Real.rpow_pos_of_pos h1 β
    have h6 := Real.rpow_pos_of_pos h2 β
    rw [Real.rpow_neg h1.le, Real.rpow_neg h2.le, ← div_eq_mul_inv, le_div_iff₀ h6, inv_mul_le_iff₀ h5]
    linarith
  induction i with
  | zero =>
    have h1 := Real.rpow_nonneg (R.clockV_pos hσ hm 0).le (-β)
    simp only [zero_add, range_one, sum_singleton]
    rw [le_div_iff₀ hd]; nlinarith
  | succ i ih =>
    rw [sum_range_succ]
    have h2 : clockV σ q m i ^ (-β) / (1 - hi ^ β) ≤
        hi ^ β * clockV σ q m (i + 1) ^ (-β) / (1 - hi ^ β) := div_le_div_of_nonneg_right (key i) hd.le
    have h3 : hi ^ β * clockV σ q m (i + 1) ^ (-β) / (1 - hi ^ β) + clockV σ q m (i + 1) ^ (-β) =
        clockV σ q m (i + 1) ^ (-β) / (1 - hi ^ β) := by field_simp; ring
    linarith

/-- **Number of stages** before the clock value `t_j`: `j |log hi| ≤ log (t_0 / t_j)`. -/
theorem card_mul_log_le (hσ : 0 < σ) (hm : 0 < m) (j : ℕ) :
    (j : ℝ) * |Real.log hi| ≤ Real.log (clockV σ q m 0 / clockV σ q m j) := by
  have h0 := R.hi_pos
  have h1 := R.clockV_pos hσ hm j
  have h2 := R.clockV_add_le (σ := σ) hm 0 j
  rw [zero_add] at h2
  rw [abs_of_neg (Real.log_neg h0 R.hi_lt), mul_neg, ← Real.log_pow, ← Real.log_inv]
  refine Real.log_le_log (inv_pos.2 (pow_pos h0 j)) ?_
  rw [le_div_iff₀ h1, inv_mul_le_iff₀ (pow_pos h0 j)]; linarith

/-- **Tail of the flip probabilities**: `∑_{n ≥ j} p_n ≤ h_j / (2 (1 - hi))`. -/
theorem sum_flipP_tail_le (j b : ℕ) :
    ∑ n ∈ Ico j b, flipP q n ≤ hP q j / (2 * (1 - hi)) := by
  have h0 := R.hi_pos
  have h1 : 0 < 1 - hi := by linarith [R.hi_lt]
  have hj := R.hP_pos j
  calc ∑ n ∈ Ico j b, flipP q n = ∑ k ∈ range (b - j), flipP q (j + k) := sum_Ico_eq_sum_range _ _ _
    _ ≤ ∑ k ∈ range (b - j), hP q j / 2 * hi ^ k := sum_le_sum fun k _ =>
        (flipP_le_half R _).trans (by linarith [R.hP_add_le j k])
    _ ≤ hP q j / 2 * (1 - hi)⁻¹ := by
        rw [← mul_sum, ← tsum_geometric_of_lt_one h0.le R.hi_lt]
        exact mul_le_mul_of_nonneg_left ((summable_geometric_of_lt_one h0.le R.hi_lt).sum_le_tsum _
          fun k _ => pow_nonneg h0.le k) (by linarith)
    _ = _ := by field_simp

/-- **Cutoff**: a stage `J` with `t_m ≤ t_J²` lies before the last `k` steps, when `t_m < lo^(2k)`. -/
theorem cutoff_lt (hσ : 0 < σ) (hm : 0 < m) {J k : ℕ} (hJ : clockV σ q m m ≤ clockV σ q m J ^ 2)
    (hkm : k ≤ m) (hsmall : clockV σ q m m < lo ^ (2 * k)) : J < m - k := by
  by_contra h
  have h0 := R.clockV_pos hσ hm m
  have h1 : clockV σ q m J ≤ clockV σ q m (m - k) := R.clockV_anti hm (not_lt.1 h)
  have h2 := R.le_clockV_add (σ := σ) hm (m - k) k
  rw [Nat.sub_add_cancel hkm] at h2
  have h3 : 0 < lo ^ k := pow_pos R.lo_pos k
  have h4 := R.clockV_pos hσ hm J
  have h5 : clockV σ q m J * lo ^ k ≤ clockV σ q m m :=
    (mul_le_mul_of_nonneg_right h1 h3.le).trans h2
  have h6 : (clockV σ q m J * lo ^ k) ^ 2 ≤ clockV σ q m m ^ 2 :=
    pow_le_pow_left₀ (mul_pos h4 h3).le h5 2
  have h7 : clockV σ q m m * lo ^ (2 * k) ≤ clockV σ q m m ^ 2 := by
    refine le_trans ?_ h6
    rw [mul_pow, ← pow_mul, mul_comm k 2]
    exact mul_le_mul_of_nonneg_right hJ (pow_nonneg R.lo_pos.le _)
  nlinarith

end Sums

/-! ## 5. Constant steps, then three free ones -/

/-- Retention `q` up to step `m - 4`, then `x, y, z`. -/
def last3 (q x y z : ℝ) (m : ℕ) (j : ℕ) : ℝ :=
  if j + 3 < m then q else if j + 3 = m then x else if j + 2 = m then y else z

lemma last3_early {q x y z : ℝ} {m j : ℕ} (h : j + 3 < m) : last3 q x y z m j = q := by simp [last3, h]

theorem hP_last3 (q x y z : ℝ) (n : ℕ) : hP (last3 q x y z (n + 3)) (n + 3) = q ^ n * x * y * z := by
  rw [hP_succ, hP_succ, hP_succ,
    hP_congr (q' := fun _ => q) fun i hi => last3_early (by omega), hP_const]
  simp [last3]

lemma ret_last3 {q x y z : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hx : x ∈ Set.Icc q ((1 + q) / 2))
    (hy : y ∈ Set.Icc q ((1 + q) / 2)) (hz : z ∈ Set.Icc q ((1 + q) / 2)) (m : ℕ) :
    Ret (last3 q x y z m) q ((1 + q) / 2) where
  lo_pos := hq0
  hi_lt := by linarith
  le_lo j := by unfold last3; split_ifs; exacts [le_rfl, hx.1, hy.1, hz.1]
  le_hi j := by unfold last3; split_ifs; exacts [by linarith, hx.2, hy.2, hz.2]

/-- `(1 - w/2)³ > (1 - w)²`. -/
lemma overlap {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) : q ^ 2 < ((1 + q) / 2) ^ 3 := by
  have h : ((1 + q) / 2) ^ 3 - q ^ 2 = (1 - q) * (1 + 4 * q - q ^ 2) / 8 := by ring
  have : 0 < (1 - q) * (1 + 4 * q - q ^ 2) := mul_pos (by linarith) (by nlinarith)
  linarith

/-- **Three last steps in `[w/2, w]` reach every small final value** of `h`. -/
theorem exists_last3_eq {q h : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hh0 : 0 < h) (hh : h ≤ q ^ 2) :
    ∃ n : ℕ, ∃ x ∈ Set.Icc q ((1 + q) / 2), hP (last3 q x x x (n + 3)) (n + 3) = h := by
  obtain ⟨N, h1, h2⟩ := exists_nat_pow_near_of_lt_one hh0 (hh.trans (pow_le_one₀ hq0.le hq1.le)) hq0 hq1
  have hN : 2 ≤ N := by
    by_contra hN
    have : q ^ 2 ≤ q ^ (N + 1) := pow_le_pow_of_le_one hq0.le hq1.le (by omega)
    linarith
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hN
  have hqn : 0 < q ^ n := pow_pos hq0 n
  have h3 : q ^ 3 ≤ h / q ^ n := by
    rw [le_div_iff₀ hqn, ← pow_add, show 3 + n = n + 2 + 1 by omega]; exact h1.le
  have h4 : h / q ^ n ≤ q ^ 2 := by
    rw [div_le_iff₀ hqn, ← pow_add, add_comm 2 n]; exact h2
  have h5 : 0 ≤ h / q ^ n := (div_pos hh0 hqn).le
  have h6 : ((h / q ^ n) ^ ((1 : ℝ) / 3)) ^ 3 = h / q ^ n := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul h5]; norm_num
  have h7 : 0 ≤ (h / q ^ n) ^ ((1 : ℝ) / 3) := Real.rpow_nonneg h5 _
  refine ⟨n, (h / q ^ n) ^ ((1 : ℝ) / 3), ⟨?_, ?_⟩, ?_⟩
  · exact le_of_pow_le_pow_left₀ three_ne_zero h7 (h6.symm ▸ h3)
  · exact le_of_pow_le_pow_left₀ three_ne_zero (by linarith) (h6.symm ▸ h4.trans (overlap hq0 hq1).le)
  · rw [hP_last3, mul_assoc, mul_assoc, ← pow_three, h6]; field_simp

/-- **Few changed flips**: under `last3` the last three steps flip with total probability at most
`q^n / (1 - q)`. -/
theorem sum_flipP_last3_le {q x y z : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hx : x ∈ Set.Icc q ((1 + q) / 2))
    (hy : y ∈ Set.Icc q ((1 + q) / 2)) (hz : z ∈ Set.Icc q ((1 + q) / 2)) (n : ℕ) :
    ∑ i ∈ Ico n (n + 3), flipP (last3 q x y z (n + 3)) i ≤ q ^ n / (1 - q) := by
  refine (sum_flipP_tail_le (ret_last3 hq0 hq1 hx hy hz (n + 3)) n (n + 3)).trans_eq ?_
  rw [hP_congr (q' := fun _ => q) fun i hi => last3_early (by omega), hP_const]
  congr 1; ring

/-! ## 6. When is a stage with a changed step a stage of a constant-step horizon? -/

/-- **Obstruction to instantiation.** If two constant-step horizons (retentions `c`, `d`, lengths `M`, `N`)
have the same `σ` and `λ`, then `c^M = d^N`. So with the same first step the final value `h` is a power of
that retention, whatever the last steps are. -/
theorem pow_eq_of_lambdaSq_eq {σ c d : ℝ} (hσ : 0 < σ) (hc0 : 0 < c) (hc1 : c < 1) (hd0 : 0 < d)
    (hd1 : d < 1) {M N : ℕ} (hM : 0 < M) (hN : 0 < N)
    (h : Replay.lambdaSq σ c M = Replay.lambdaSq σ d N) : c ^ M = d ^ N := by
  have h1 : 0 < 1 - c ^ M := sub_pos.2 (pow_lt_one₀ hc0.le hc1 hM.ne')
  have h2 : 0 < 1 - d ^ N := sub_pos.2 (pow_lt_one₀ hd0.le hd1 hN.ne')
  unfold Replay.lambdaSq at h
  rw [div_eq_div_iff h1.ne' h2.ne'] at h
  have := mul_left_cancel₀ (sq_pos_of_pos hσ).ne' h
  linarith

end

end Anderson3D.VarStep
