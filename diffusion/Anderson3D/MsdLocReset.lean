import Anderson3D.MsdKern
import Anderson3D.MsdWeight
import Anderson3D.MsdLocExp

/-!
# A small diagonal change of the operator, in the weighted class

Moment proof, step 14, for abstract data. A reset changes the kernel by `F = h z h'` with a small diagonal `z`.

* **`cut_prod`**: the weighted sum of `|h z h'|²`. For every cut the sum over the middle site is split by the set of the cut, and the operator
  norm is used on the side without a weight. No commutator and no dyadic levels are needed.
* **`reset_cls`**: hence the weighted sum of `|h'|²` is at most three times the one of `|h|²`, and `| |h'|² - |h|² |` is small in the class `Cls`.
-/

namespace Anderson3D.Msd

open Finset
open AndersonTools
open AndersonTools.Traces (vecNormSq vecNorm OpNormLe)
open scoped BigOperators Matrix

noncomputable section

set_option linter.unusedSectionVars false

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]

/-- The weighted sum. -/
def wsum (ρ : V → V → ℝ) (X : Matrix V V ℝ) : ℝ := ∑ i, ∑ j, ρ i j * X i j

lemma wsum_mono {ρ : V → V → ℝ} (hρ : ∀ i j, 0 ≤ ρ i j) {X Y : Matrix V V ℝ} (h : ∀ i j, X i j ≤ Y i j) :
    wsum ρ X ≤ wsum ρ Y := sum_le_sum fun i _ => sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (h i j) (hρ i j)

lemma wsum_nn {ρ : V → V → ℝ} (hρ : ∀ i j, 0 ≤ ρ i j) {X : Matrix V V ℝ} (h : ∀ i j, 0 ≤ X i j) : 0 ≤ wsum ρ X :=
  sum_nonneg fun i _ => sum_nonneg fun j _ => mul_nonneg (hρ i j) (h i j)

lemma opNorm_sq {A : Matrix V V ℂ} {N : ℝ} (h : OpNormLe A N) (v : V → ℂ) :
    ∑ i, ‖∑ j, A i j * v j‖ ^ 2 ≤ N ^ 2 * ∑ j, ‖v j‖ ^ 2 := by
  have h1 := h.2 v
  unfold vecNorm at h1
  have h0 : ∀ w : V → ℂ, 0 ≤ vecNormSq w := fun w => sum_nonneg fun i _ => sq_nonneg _
  have h2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
  rw [mul_pow, Real.sq_sqrt (h0 _), Real.sq_sqrt (h0 _)] at h2
  exact h2

/-- The product `h z h'` with a diagonal `z`. -/
def mid (h h' : Matrix V V ℂ) (z : V → ℂ) : Matrix V V ℂ := fun a b => ∑ x, h a x * z x * h' x b

variable {h h' : Matrix V V ℂ} {z : V → ℂ} {N e : ℝ}

/-- One row of the product. -/
lemma mid_row (hs' : ∀ i j, h' i j = h' j i) (hN' : OpNormLe h' N) (hz : ∀ x, ‖z x‖ ≤ e) (a : V) :
    ∑ b, ‖mid h h' z a b‖ ^ 2 ≤ N ^ 2 * e ^ 2 * ∑ x, sqM h a x := by
  have h1 := opNorm_sq hN' fun x => h a x * z x
  have e1 : ∀ b, mid h h' z a b = ∑ x, h' b x * (h a x * z x) := fun b =>
    sum_congr rfl fun x _ => by rw [hs' b x]; ring
  simp only [e1]
  refine h1.trans ?_
  rw [mul_assoc, mul_sum _ _ (e ^ 2)]
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun x _ => ?_) (sq_nonneg _)
  rw [norm_mul, mul_pow, mul_comm]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hz x) 2) (sq_nonneg _)

lemma mid_col (hN : OpNormLe h N) (hz : ∀ x, ‖z x‖ ≤ e) (b : V) :
    ∑ a, ‖mid h h' z a b‖ ^ 2 ≤ N ^ 2 * e ^ 2 * ∑ x, sqM h' x b := by
  have h1 := opNorm_sq hN fun x => z x * h' x b
  have e1 : ∀ a, mid h h' z a b = ∑ x, h a x * (z x * h' x b) := fun a => sum_congr rfl fun x _ => by ring
  simp only [e1]
  refine h1.trans ?_
  rw [mul_assoc, mul_sum _ _ (e ^ 2)]
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun x _ => ?_) (sq_nonneg _)
  rw [norm_mul, mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hz x) 2) (sq_nonneg _)

/-- **The weighted square sum of a product with a small diagonal in the middle.** -/
theorem cut_prod {Q : CutSys V E} {ρ : V → V → ℝ} {C : ℝ} (hQ : Q.Ok ρ C) (hC : 0 ≤ C)
    (hs' : ∀ i j, h' i j = h' j i) (hN : OpNormLe h N) (hN' : OpNormLe h' N) (hz : ∀ x, ‖z x‖ ≤ e) :
    wsum Q.tot (fun a b => ‖mid h h' z a b‖ ^ 2) ≤ 2 * C ^ 2 * (N * e) ^ 2 * (wsum ρ (sqM h) + wsum ρ (sqM h')) := by
  classical
  let z₀ : E → V → ℂ := fun q x => if x ∈ Q.S q then 0 else z x
  let z₁ : E → V → ℂ := fun q x => if x ∈ Q.S q then z x else 0
  have hsplit : ∀ q a b, ‖mid h h' z a b‖ ^ 2 ≤ 2 * ‖mid h h' (z₀ q) a b‖ ^ 2 + 2 * ‖mid h h' (z₁ q) a b‖ ^ 2 := fun q a b => by
    have e1 : mid h h' z a b = mid h h' (z₀ q) a b + mid h h' (z₁ q) a b := by
      unfold mid
      rw [← sum_add_distrib]
      refine sum_congr rfl fun x _ => ?_
      simp only [z₀, z₁]; split_ifs <;> ring
    rw [e1]
    have h1 := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (mid h h' (z₀ q) a b) (mid h h' (z₁ q) a b)) 2
    nlinarith [sq_nonneg (‖mid h h' (z₀ q) a b‖ - ‖mid h h' (z₁ q) a b‖)]
  -- the part off `S`: the weight sits on the left
  have hrow : ∀ q a, ∑ b, ‖mid h h' (z₀ q) a b‖ ^ 2 ≤ (N * e) ^ 2 * ∑ x, (if x ∈ Q.S q then 0 else sqM h a x) := fun q a => by
    have h1 := opNorm_sq hN' fun x => h a x * z₀ q x
    have e1 : ∀ b, mid h h' (z₀ q) a b = ∑ x, h' b x * (h a x * z₀ q x) := fun b =>
      sum_congr rfl fun x _ => by rw [hs' b x]; ring
    simp only [e1]
    refine h1.trans ?_
    rw [mul_pow, mul_assoc, mul_sum _ _ (e ^ 2)]
    refine mul_le_mul_of_nonneg_left (sum_le_sum fun x _ => ?_) (sq_nonneg _)
    simp only [z₀]
    split_ifs
    · simp
    · rw [norm_mul, mul_pow, mul_comm]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hz x) 2) (sq_nonneg _)
  have hcol : ∀ q b, ∑ a, ‖mid h h' (z₁ q) a b‖ ^ 2 ≤ (N * e) ^ 2 * ∑ x, (if x ∈ Q.S q then sqM h' x b else 0) := fun q b => by
    have h1 := opNorm_sq hN fun x => z₁ q x * h' x b
    have e1 : ∀ a, mid h h' (z₁ q) a b = ∑ x, h a x * (z₁ q x * h' x b) := fun a => sum_congr rfl fun x _ => by ring
    simp only [e1]
    refine h1.trans ?_
    rw [mul_pow, mul_assoc, mul_sum _ _ (e ^ 2)]
    refine mul_le_mul_of_nonneg_left (sum_le_sum fun x _ => ?_) (sq_nonneg _)
    simp only [z₁]
    split_ifs
    · rw [norm_mul, mul_pow]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hz x) 2) (sq_nonneg _)
    · simp
  have hNe : 0 ≤ (N * e) ^ 2 := sq_nonneg _
  have hA : ∑ q, ∑ a, ∑ b, Q.w q * (Q.φ q a * Q.ψ q b) * ‖mid h h' (z₀ q) a b‖ ^ 2 ≤ C ^ 2 * (N * e) ^ 2 * wsum ρ (sqM h) := by
    have h1 : ∀ q a, ∑ b, Q.w q * (Q.φ q a * Q.ψ q b) * ‖mid h h' (z₀ q) a b‖ ^ 2 ≤
        C * (N * e) ^ 2 * ∑ x, (if x ∈ Q.S q then 0 else Q.w q * Q.φ q a) * sqM h a x := fun q a => by
      have hwφ : 0 ≤ Q.w q * Q.φ q a := mul_nonneg (hQ.w0 q) (hQ.φ0 q a)
      calc _ ≤ ∑ b, Q.w q * Q.φ q a * C * ‖mid h h' (z₀ q) a b‖ ^ 2 := sum_le_sum fun b _ => by
            refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
            rw [← mul_assoc]; exact mul_le_mul_of_nonneg_left (hQ.ψC q b) hwφ
        _ = Q.w q * Q.φ q a * C * ∑ b, ‖mid h h' (z₀ q) a b‖ ^ 2 := (mul_sum _ _ _).symm
        _ ≤ Q.w q * Q.φ q a * C * ((N * e) ^ 2 * ∑ x, (if x ∈ Q.S q then 0 else sqM h a x)) :=
            mul_le_mul_of_nonneg_left (hrow q a) (mul_nonneg hwφ hC)
        _ = C * (N * e) ^ 2 * ∑ x, Q.w q * Q.φ q a * (if x ∈ Q.S q then 0 else sqM h a x) := by
            rw [← mul_sum]; ring
        _ = _ := by
            congr 1
            exact sum_congr rfl fun x _ => by split_ifs <;> ring
    calc _ ≤ ∑ q, ∑ a, C * (N * e) ^ 2 * ∑ x, (if x ∈ Q.S q then 0 else Q.w q * Q.φ q a) * sqM h a x :=
          sum_le_sum fun q _ => sum_le_sum fun a _ => h1 q a
      _ = C * (N * e) ^ 2 * ∑ a, ∑ x, (∑ q, (if x ∈ Q.S q then 0 else Q.w q * Q.φ q a)) * sqM h a x := by
          rw [sum_comm]
          simp only [← mul_sum, sum_mul]
          congr 1
          exact sum_congr rfl fun a _ => sum_comm
      _ ≤ C * (N * e) ^ 2 * ∑ a, ∑ x, C * ρ a x * sqM h a x := by
          refine mul_le_mul_of_nonneg_left (sum_le_sum fun a _ => sum_le_sum fun x _ => ?_) (mul_nonneg hC hNe)
          exact mul_le_mul_of_nonneg_right (hQ.decl a x) (sqM_nn _ _)
      _ = _ := by
          unfold wsum
          simp only [mul_sum]
          exact sum_congr rfl fun a _ => sum_congr rfl fun x _ => by ring
  have hB : ∑ q, ∑ b, ∑ a, Q.w q * (Q.φ q a * Q.ψ q b) * ‖mid h h' (z₁ q) a b‖ ^ 2 ≤ C ^ 2 * (N * e) ^ 2 * wsum ρ (sqM h') := by
    have h1 : ∀ q b, ∑ a, Q.w q * (Q.φ q a * Q.ψ q b) * ‖mid h h' (z₁ q) a b‖ ^ 2 ≤
        C * (N * e) ^ 2 * ∑ x, (if x ∈ Q.S q then Q.w q * Q.ψ q b else 0) * sqM h' x b := fun q b => by
      have hwψ : 0 ≤ Q.w q * Q.ψ q b := mul_nonneg (hQ.w0 q) (hQ.ψ0 q b)
      calc _ ≤ ∑ a, Q.w q * Q.ψ q b * C * ‖mid h h' (z₁ q) a b‖ ^ 2 := sum_le_sum fun a _ => by
            refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
            calc _ = Q.w q * Q.ψ q b * Q.φ q a := by ring
              _ ≤ _ := mul_le_mul_of_nonneg_left (hQ.φC q a) hwψ
        _ = Q.w q * Q.ψ q b * C * ∑ a, ‖mid h h' (z₁ q) a b‖ ^ 2 := (mul_sum _ _ _).symm
        _ ≤ Q.w q * Q.ψ q b * C * ((N * e) ^ 2 * ∑ x, (if x ∈ Q.S q then sqM h' x b else 0)) :=
            mul_le_mul_of_nonneg_left (hcol q b) (mul_nonneg hwψ hC)
        _ = C * (N * e) ^ 2 * ∑ x, Q.w q * Q.ψ q b * (if x ∈ Q.S q then sqM h' x b else 0) := by
            rw [← mul_sum]; ring
        _ = _ := by
            congr 1
            exact sum_congr rfl fun x _ => by split_ifs <;> ring
    calc _ ≤ ∑ q, ∑ b, C * (N * e) ^ 2 * ∑ x, (if x ∈ Q.S q then Q.w q * Q.ψ q b else 0) * sqM h' x b :=
          sum_le_sum fun q _ => sum_le_sum fun b _ => h1 q b
      _ = C * (N * e) ^ 2 * ∑ b, ∑ x, (∑ q, (if x ∈ Q.S q then Q.w q * Q.ψ q b else 0)) * sqM h' x b := by
          rw [sum_comm]
          simp only [← mul_sum, sum_mul]
          congr 1
          exact sum_congr rfl fun a _ => sum_comm
      _ ≤ C * (N * e) ^ 2 * ∑ b, ∑ x, C * ρ x b * sqM h' x b := by
          refine mul_le_mul_of_nonneg_left (sum_le_sum fun b _ => sum_le_sum fun x _ => ?_) (mul_nonneg hC hNe)
          exact mul_le_mul_of_nonneg_right (hQ.decr x b) (sqM_nn _ _)
      _ = C * (N * e) ^ 2 * ∑ x, ∑ b, C * ρ x b * sqM h' x b := by rw [sum_comm]
      _ = _ := by
          unfold wsum
          simp only [mul_sum]
          exact sum_congr rfl fun a _ => sum_congr rfl fun x _ => by ring
  have e0 : wsum Q.tot (fun a b => ‖mid h h' z a b‖ ^ 2) = ∑ q, ∑ a, ∑ b, Q.w q * (Q.φ q a * Q.ψ q b) * ‖mid h h' z a b‖ ^ 2 := by
    unfold wsum CutSys.tot
    simp only [sum_mul]
    calc _ = ∑ a, ∑ q, ∑ b, Q.w q * (Q.φ q a * Q.ψ q b) * ‖mid h h' z a b‖ ^ 2 := sum_congr rfl fun a _ => sum_comm
      _ = _ := sum_comm
  rw [e0]
  calc _ ≤ ∑ q, ∑ a, ∑ b, (2 * (Q.w q * (Q.φ q a * Q.ψ q b) * ‖mid h h' (z₀ q) a b‖ ^ 2) +
        2 * (Q.w q * (Q.φ q a * Q.ψ q b) * ‖mid h h' (z₁ q) a b‖ ^ 2)) :=
        sum_le_sum fun q _ => sum_le_sum fun a _ => sum_le_sum fun b _ => by
          have := mul_le_mul_of_nonneg_left (hsplit q a b) (mul_nonneg (hQ.w0 q) (mul_nonneg (hQ.φ0 q a) (hQ.ψ0 q b)))
          linarith
    _ = 2 * (∑ q, ∑ a, ∑ b, Q.w q * (Q.φ q a * Q.ψ q b) * ‖mid h h' (z₀ q) a b‖ ^ 2) +
        2 * ∑ q, ∑ b, ∑ a, Q.w q * (Q.φ q a * Q.ψ q b) * ‖mid h h' (z₁ q) a b‖ ^ 2 := by
        simp only [sum_add_distrib, ← mul_sum]
        congr 2
        exact sum_congr rfl fun q _ => sum_comm
    _ ≤ _ := by linarith

/-- The same for the weight itself. -/
lemma cut_prod_wt {ρ : V → V → ℝ} {C : ℝ} (hρ : Cuts ρ C) (hC : 0 ≤ C)
    (hs' : ∀ i j, h' i j = h' j i) (hN : OpNormLe h N) (hN' : OpNormLe h' N) (hz : ∀ x, ‖z x‖ ≤ e) :
    wsum ρ (fun a b => ‖mid h h' z a b‖ ^ 2) ≤ 2 * C ^ 3 * (N * e) ^ 2 * (wsum ρ (sqM h) + wsum ρ (sqM h')) := by
  obtain ⟨n, Q, hQ, hl⟩ := hρ
  have h1 := cut_prod hQ hC hs' hN hN' hz
  calc _ ≤ C * wsum Q.tot (fun a b => ‖mid h h' z a b‖ ^ 2) := by
        unfold wsum
        rw [mul_sum]
        refine sum_le_sum fun i _ => ?_
        rw [mul_sum]
        refine sum_le_sum fun j _ => ?_
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (hl i j) (sq_nonneg _)
    _ ≤ _ := (mul_le_mul_of_nonneg_left h1 hC).trans (le_of_eq (by ring))

/-! ### The change of the squared moduli -/

/-- The absolute change of a kernel. -/
def dK (M M' : Matrix V V ℝ) : Matrix V V ℝ := fun i j => |M' i j - M i j|

/-- One entry: `| |h'|² - |h|² | ≤ ε |h|² + (2 / ε) |F|²`. -/
lemma sq_change {x y : ℂ} {ε : ℝ} (h0 : 0 < ε) (h1 : ε ≤ 1) :
    |‖x + y‖ ^ 2 - ‖x‖ ^ 2| ≤ ε * ‖x‖ ^ 2 + 2 / ε * ‖y‖ ^ 2 := by
  have h2 : |‖x + y‖ - ‖x‖| ≤ ‖y‖ := by
    refine (abs_norm_sub_norm_le _ _).trans (le_of_eq ?_); rw [add_sub_cancel_left]
  have h3 : ‖x + y‖ ≤ ‖x‖ + ‖y‖ := norm_add_le _ _
  have hx := norm_nonneg x
  have hy := norm_nonneg y
  have e1 : ‖x + y‖ ^ 2 - ‖x‖ ^ 2 = (‖x + y‖ - ‖x‖) * (‖x + y‖ + ‖x‖) := by ring
  have h4 : 0 ≤ ‖x + y‖ + ‖x‖ := add_nonneg (norm_nonneg _) hx
  rw [e1, abs_mul, abs_of_nonneg h4]
  have h5 : |‖x + y‖ - ‖x‖| * (‖x + y‖ + ‖x‖) ≤ ‖y‖ * (2 * ‖x‖ + ‖y‖) :=
    mul_le_mul h2 (by linarith) h4 hy
  refine h5.trans ?_
  have h6 : 2 / ε * ‖y‖ ^ 2 = 1 / ε * ‖y‖ ^ 2 + 1 / ε * ‖y‖ ^ 2 := by ring
  have h7 : ‖y‖ ^ 2 ≤ 1 / ε * ‖y‖ ^ 2 := le_mul_of_one_le_left (sq_nonneg _) (by rw [le_div_iff₀ h0]; linarith)
  have h8 : 2 * (‖x‖ * ‖y‖) ≤ ε * ‖x‖ ^ 2 + 1 / ε * ‖y‖ ^ 2 := by
    have h9 : 0 ≤ (ε * ‖x‖ - ‖y‖) ^ 2 / ε := by positivity
    have e2 : (ε * ‖x‖ - ‖y‖) ^ 2 / ε = ε * ‖x‖ ^ 2 + 1 / ε * ‖y‖ ^ 2 - 2 * (‖x‖ * ‖y‖) := by field_simp; ring
    linarith
  rw [h6]
  have e3 : ‖y‖ * (2 * ‖x‖ + ‖y‖) = 2 * (‖x‖ * ‖y‖) + ‖y‖ ^ 2 := by ring
  linarith

/-- **A small diagonal change of the operator.** The weighted sum at most triples, and the change of the squared moduli is small in the
class. -/
theorem reset_cls {ρ : V → V → ℝ} {C D K ε : ℝ} (hρ : Cuts ρ C) (hw : WOk ρ D C) (hs : ∀ i j, h i j = h j i)
    (hs' : ∀ i j, h' i j = h' j i) (hN : OpNormLe h N) (hN' : OpNormLe h' N) (he0 : 0 ≤ e) (hz : ∀ x, ‖z x‖ ≤ e)
    (hF : ∀ a b, h' a b = h a b + mid h h' z a b) (hM : Cls ρ D K (sqM h)) (he : N * e ≤ ε) (h0 : 0 < ε)
    (h1 : 16 * C ^ 3 * ε ^ 2 ≤ 1) :
    wsum ρ (sqM h') ≤ 3 * wsum ρ (sqM h) ∧ Cls ρ D (17 * C ^ 3 * ε * K) (dK (sqM h) (sqM h')) := by
  have hC0 : 0 ≤ C := hw.C0
  have hC1 : 1 ≤ C ^ 3 := one_le_pow₀ hw.C1
  have hε1 : ε ≤ 1 := by
    have h2 : ε ^ 2 ≤ 1 := by nlinarith [sq_nonneg ε]
    exact (sq_le_one_iff₀ h0.le).1 h2
  set F : Matrix V V ℝ := fun a b => ‖mid h h' z a b‖ ^ 2 with hFdef
  have hNe : (N * e) ^ 2 ≤ ε ^ 2 := pow_le_pow_left₀ (mul_nonneg hN.1 he0) he 2
  set W := wsum ρ (sqM h) with hW
  set W' := wsum ρ (sqM h') with hW'
  have hW0 : 0 ≤ W := wsum_nn hw.nn fun i j => sqM_nn i j
  have hW0' : 0 ≤ W' := wsum_nn hw.nn fun i j => sqM_nn i j
  have hFw : wsum ρ F ≤ 2 * C ^ 3 * ε ^ 2 * (W + W') := (cut_prod_wt hρ hC0 hs' hN hN' hz).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hNe (by positivity)) (add_nonneg hW0 hW0'))
  have hadd : ∀ (α β : ℝ) (X Y : Matrix V V ℝ), wsum ρ (fun i j => α * X i j + β * Y i j) = α * wsum ρ X + β * wsum ρ Y :=
    fun α β X Y => by
      unfold wsum
      simp only [mul_add, sum_add_distrib, mul_sum]
      congr 1 <;> exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  have h2 : W' ≤ 2 * W + 2 * wsum ρ F := by
    rw [hW', hW, ← hadd 2 2]
    refine wsum_mono hw.nn fun i j => ?_
    simp only [sqM, hFdef, hF i j]
    have h3 := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (h i j) (mid h h' z i j)) 2
    nlinarith [sq_nonneg (‖h i j‖ - ‖mid h h' z i j‖)]
  have h3 : W' ≤ 3 * W := by
    have h4 : 2 * C ^ 3 * ε ^ 2 * (W + W') ≤ 1 / 8 * (W + W') :=
      mul_le_mul_of_nonneg_right (by linarith) (add_nonneg hW0 hW0')
    linarith
  have hd : ∀ i j, dK (sqM h) (sqM h') i j ≤ ε * sqM h i j + 2 / ε * F i j := fun i j => by
    simp only [dK, sqM, hFdef]
    rw [hF i j]
    exact sq_change h0 hε1
  have h2ε : 0 ≤ 2 / ε := by positivity
  have hc3 : 3 * ε * K ≤ 17 * C ^ 3 * ε * K := by
    refine mul_le_mul_of_nonneg_right ?_ hM.K0
    have := mul_le_mul_of_nonneg_right hC1 h0.le
    linarith
  have hr : ∀ i, ∑ j, dK (sqM h) (sqM h') i j ≤ 17 * C ^ 3 * ε * K := fun i => by
    have h4 := mid_row (h := h) hs' hN' hz i
    have h5 := hM.row i
    calc _ ≤ ∑ j, (ε * sqM h i j + 2 / ε * F i j) := sum_le_sum fun j _ => hd i j
      _ = ε * ∑ j, sqM h i j + 2 / ε * ∑ j, F i j := by rw [sum_add_distrib, mul_sum, mul_sum]
      _ ≤ ε * K + 2 / ε * (ε ^ 2 * K) := by
          refine add_le_add (mul_le_mul_of_nonneg_left h5 h0.le) (mul_le_mul_of_nonneg_left (h4.trans ?_) h2ε)
          rw [← mul_pow]
          exact mul_le_mul hNe h5 (sum_nonneg fun x _ => sqM_nn _ _) (sq_nonneg _)
      _ = 3 * ε * K := by field_simp; ring
      _ ≤ _ := hc3
  have hsym : ∀ i j, dK (sqM h) (sqM h') i j = dK (sqM h) (sqM h') j i := fun i j => by
    simp only [dK, sqM]; rw [hs i j, hs' i j]
  refine ⟨h3, by have := hM.K0; positivity, fun i j => abs_nonneg _, hr, fun j => ?_, ?_⟩
  · simp only [fun i => hsym i j]; exact hr j
  · change wsum ρ (dK (sqM h) (sqM h')) ≤ _
    have h4 : wsum ρ (dK (sqM h) (sqM h')) ≤ ε * W + 2 / ε * wsum ρ F := by
      rw [hW, ← hadd]; exact wsum_mono hw.nn hd
    have h5 : wsum ρ F ≤ 8 * C ^ 3 * ε ^ 2 * W := by
      have := mul_le_mul_of_nonneg_left h3 (show 0 ≤ 2 * C ^ 3 * ε ^ 2 by positivity)
      linarith
    have h6 := mul_le_mul_of_nonneg_left h5 h2ε
    have h7 : 2 / ε * (8 * C ^ 3 * ε ^ 2 * W) = 16 * C ^ 3 * ε * W := by field_simp; ring
    have h8 : ε * W ≤ C ^ 3 * ε * W := mul_le_mul_of_nonneg_right (le_mul_of_one_le_left h0.le hC1) hW0
    have h9 : 17 * C ^ 3 * ε * W ≤ 17 * C ^ 3 * ε * (K * D) := mul_le_mul_of_nonneg_left hM.wt (by positivity)
    linarith

/-! ### The change of the potential -/

/-- **Change of the kernel.** -/
theorem pot_change_cls {ρ : V → V → ℝ} {C D K κ : ℝ} {M M' : Matrix V V ℝ} {b : V → ℝ} (hw : WOk ρ D C) (hM : Mᵀ = M)
    (h : IsUnit (1 - M * Matrix.diagonal b)) (h' : IsUnit (1 - M' * Matrix.diagonal b))
    (hΛ : Cls ρ D K (res (M * Matrix.diagonal b))) (hΛ' : Cls ρ D K (res (M' * Matrix.diagonal b))) (hd : Cls ρ D κ (dK M M')) :
    ∃ X : Matrix V V ℝ, Cls ρ D (4 * C ^ 2 * K ^ 2 * κ) X ∧ ∀ i j, |pot M' b i j - pot M b i j| ≤ X i j := by
  refine ⟨res (M' * Matrix.diagonal b) * dK M M' * (res (M * Matrix.diagonal b))ᵀ, ?_, fun i j => ?_⟩
  · have h1 := (hΛ'.mul hw hd).mul hw (hΛ.transpose hw.symm)
    have e1 : 2 * C * (2 * C * K * κ) * K = 4 * C ^ 2 * K ^ 2 * κ := by ring
    rwa [e1] at h1
  · have e1 : pot M' b - pot M b = res (M' * Matrix.diagonal b) * (M' - M) * (res (M * Matrix.diagonal b))ᵀ := by
      rw [pot_sub_pot h' h, res_transpose h hM]
      noncomm_ring
    have e2 := congrFun (congrFun e1 i) j
    rw [Matrix.sub_apply] at e2
    rw [e2, Matrix.mul_apply, Matrix.mul_apply]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k _ => ?_)
    rw [abs_mul, Matrix.transpose_apply, abs_of_nonneg (hΛ.nn j k), Matrix.mul_apply, Matrix.mul_apply]
    refine mul_le_mul_of_nonneg_right ((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun l _ => ?_)) (hΛ.nn j k)
    rw [abs_mul, abs_of_nonneg (hΛ'.nn i l)]
    exact le_rfl

/-- **Change of the diagonal.** -/
theorem pot_diag_cls {ρ : V → V → ℝ} {C D K δ : ℝ} {M : Matrix V V ℝ} {b b' : V → ℝ} (hw : WOk ρ D C)
    (h : IsUnit (1 - M * Matrix.diagonal b)) (h' : IsUnit (1 - M * Matrix.diagonal b')) (hP : Cls ρ D K (pot M b))
    (hP' : Cls ρ D K (pot M b')) (hb : ∀ i, |b' i - b i| ≤ δ) (hδ : 0 ≤ δ) :
    ∃ X : Matrix V V ℝ, Cls ρ D (2 * C * K ^ 2 * δ) X ∧ ∀ i j, |pot M b' i j - pot M b i j| ≤ X i j := by
  have h1 := hP'.mul hw hP
  refine ⟨δ • (pot M b' * pot M b), ⟨by have := hw.C0; positivity, fun i j => mul_nonneg hδ (h1.nn i j), fun i => ?_, fun j => ?_, ?_⟩,
    fun i j => ?_⟩
  · simp only [Matrix.smul_apply, smul_eq_mul, ← mul_sum]
    exact (mul_le_mul_of_nonneg_left (h1.row i) hδ).trans (le_of_eq (by ring))
  · simp only [Matrix.smul_apply, smul_eq_mul, ← mul_sum]
    exact (mul_le_mul_of_nonneg_left (h1.col j) hδ).trans (le_of_eq (by ring))
  · have h2 := mul_le_mul_of_nonneg_left h1.wt hδ
    refine (le_of_eq ?_).trans (h2.trans (le_of_eq (by ring)))
    simp only [Matrix.smul_apply, smul_eq_mul, mul_sum]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  · -- `Ψ' = Λ' M`, and `(1 - M B) Ψ' = M + M (B' - B) Ψ'`, read from the right
    have e3 : pot M b' * (1 - Matrix.diagonal b' * M) = M := by
      have : M * (1 - Matrix.diagonal b' * M) = (1 - M * Matrix.diagonal b') * M := by noncomm_ring
      unfold pot
      rw [Matrix.mul_assoc, this, ← Matrix.mul_assoc, res_left h', Matrix.one_mul]
    have e4 := pot_eq h
    have e1 : pot M b' - pot M b = pot M b' * (Matrix.diagonal b' - Matrix.diagonal b) * pot M b := by
      have t1 : pot M b' * (1 - Matrix.diagonal b' * M) * Matrix.diagonal b * pot M b = M * Matrix.diagonal b * pot M b := by
        rw [e3]
      have t2 : pot M b' * (1 - Matrix.diagonal b' * M) = M := e3
      -- `Ψ' = M + Ψ' B' M`, `Ψ = M + M B Ψ`
      have t3 : pot M b' = M + pot M b' * Matrix.diagonal b' * M := by
        have : pot M b' - pot M b' * Matrix.diagonal b' * M = M := by
          refine Eq.trans ?_ t2
          noncomm_ring
        exact sub_eq_iff_eq_add.1 this
      have t4 : pot M b' * Matrix.diagonal b' * pot M b =
          pot M b' * Matrix.diagonal b' * M + pot M b' * Matrix.diagonal b' * (M * Matrix.diagonal b * pot M b) := by
        conv_lhs => rw [e4]
        rw [Matrix.mul_add]
      have t5 : pot M b' * Matrix.diagonal b * pot M b =
          M * Matrix.diagonal b * pot M b + pot M b' * Matrix.diagonal b' * (M * Matrix.diagonal b * pot M b) := by
        conv_lhs => rw [t3]
        noncomm_ring
      calc _ = (M + pot M b' * Matrix.diagonal b' * M) - (M + M * Matrix.diagonal b * pot M b) := by rw [← t3, ← e4]
        _ = pot M b' * Matrix.diagonal b' * pot M b - pot M b' * Matrix.diagonal b * pot M b := by rw [t4, t5]; abel
        _ = _ := by noncomm_ring
    have e2 := congrFun (congrFun e1 i) j
    rw [Matrix.sub_apply] at e2
    rw [e2, Matrix.diagonal_sub, Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, mul_sum]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k _ => ?_)
    rw [Matrix.mul_diagonal, abs_mul, abs_mul, abs_of_nonneg (hP'.nn i k), abs_of_nonneg (hP.nn k j)]
    have h3 := mul_le_mul_of_nonneg_left (hb k) (mul_nonneg (hP'.nn i k) (hP.nn k j))
    linarith

/-- Rescaling of the clock at the end of a sweep. -/
lemma pot_scale {M : Matrix V V ℝ} {b : V → ℝ} {q : ℝ} (hq : q ≠ 0) :
    pot (q • M) (fun i => q⁻¹ * b i) = q • pot M b := by
  have e : (q • M) * Matrix.diagonal (fun i => q⁻¹ * b i) = M * Matrix.diagonal b := by
    ext i j
    rw [Matrix.mul_diagonal, Matrix.mul_diagonal, Matrix.smul_apply, smul_eq_mul]
    field_simp
  unfold pot
  rw [e, Matrix.mul_smul]

/-- From the class to the weight of a family of cuts. -/
lemma tot_change {ρ : V → V → ℝ} {C D K : ℝ} {Q : CutSys V E} (hQ : Q.Ok ρ C) (hC : 0 ≤ C) {P P' X : Matrix V V ℝ} (hX : Cls ρ D K X)
    (h : ∀ i j, |P' i j - P i j| ≤ X i j) : wsum Q.tot P' ≤ wsum Q.tot P + C * (K * D) := by
  have h0 : ∀ a b, 0 ≤ Q.tot a b := fun a b => sum_nonneg fun e _ => mul_nonneg (hQ.w0 e) (mul_nonneg (hQ.φ0 e a) (hQ.ψ0 e b))
  have h1 : wsum Q.tot P' ≤ wsum Q.tot P + C * wsum ρ X := by
    unfold wsum
    rw [mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun i _ => ?_
    rw [mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun j _ => ?_
    have h2 := mul_le_mul_of_nonneg_left ((le_abs_self _).trans (h i j)) (h0 i j)
    have h3 := mul_le_mul_of_nonneg_right (hQ.up i j) (hX.nn i j)
    linarith
  exact h1.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hX.wt hC))

end

end Anderson3D.Msd
