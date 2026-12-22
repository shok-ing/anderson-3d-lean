import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic

/-!
# Weights made of cuts, and the class of kernels with bounded rows and a bounded weighted sum

Moment proof, steps 3 and 7 to 9.

* `Cls ρ D K X`: a nonnegative kernel with rows and columns at most `K` and `∑ ρ X ≤ K D`. The class is closed under
  products (`Cls.mul`).
* `CutSys`: a finite family of cuts `e` with weights `w`, two profiles `φ`, `ψ` and a set `S` between them; its total
  weight is `tot a b = ∑ w φ(a) ψ(b)`. `CutSys.Ok`: `tot` is comparable with a weight `ρ` that satisfies a triangle
  inequality up to a constant, and for every site `x` the cuts with `x ∉ S` can be decoupled on the side of `φ`, the ones
  with `x ∈ S` on the side of `ψ`.
* `two_sided`, `one_sided_left`, `one_sided_right`: the three ways in which a sum over the cuts is used.
-/

namespace Anderson3D.Msd

open Finset
open scoped BigOperators Matrix

noncomputable section

variable {V : Type*} [Fintype V]

/-! ### The class -/

/-- A nonnegative kernel with rows and columns at most `K` and weighted sum at most `K D`. -/
structure Cls (ρ : V → V → ℝ) (D K : ℝ) (X : Matrix V V ℝ) : Prop where
  K0 : 0 ≤ K
  nn : ∀ i j, 0 ≤ X i j
  row : ∀ i, ∑ j, X i j ≤ K
  col : ∀ j, ∑ i, X i j ≤ K
  wt : ∑ i, ∑ j, ρ i j * X i j ≤ K * D

/-- The weights in use: at least 1, symmetric, a triangle inequality up to `C`. -/
structure WOk (ρ : V → V → ℝ) (D C : ℝ) : Prop where
  C1 : 1 ≤ C
  one : ∀ i j, 1 ≤ ρ i j
  symm : ∀ i j, ρ i j = ρ j i
  tri : ∀ i j k, ρ i k ≤ C * (ρ i j + ρ j k)
  diag : ∀ i, ρ i i ≤ C
  D0 : 0 ≤ D

namespace WOk

variable {ρ : V → V → ℝ} {D C : ℝ}

omit [Fintype V] in
lemma nn (h : WOk ρ D C) (i j : V) : 0 ≤ ρ i j := zero_le_one.trans (h.one i j)
omit [Fintype V] in
lemma C0 (h : WOk ρ D C) : 0 ≤ C := zero_le_one.trans h.C1

end WOk

variable {ρ : V → V → ℝ} {D C K K' : ℝ} {X Y : Matrix V V ℝ}

lemma Cls.mono (h : Cls ρ D K X) (hD : 0 ≤ D) (hK : K ≤ K') : Cls ρ D K' X :=
  ⟨h.K0.trans hK, h.nn, fun i => (h.row i).trans hK, fun j => (h.col j).trans hK,
    h.wt.trans (mul_le_mul_of_nonneg_right hK hD)⟩

lemma Cls.transpose (h : Cls ρ D K X) (hs : ∀ i j, ρ i j = ρ j i) : Cls ρ D K Xᵀ :=
  ⟨h.K0, fun i j => h.nn j i, h.col, h.row, by
    rw [sum_comm]
    refine le_trans (le_of_eq ?_) h.wt
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [Matrix.transpose_apply, hs j i]⟩

lemma Cls.add (h : Cls ρ D K X) (h' : Cls ρ D K' Y) : Cls ρ D (K + K') (X + Y) where
  K0 := add_nonneg h.K0 h'.K0
  nn i j := add_nonneg (h.nn i j) (h'.nn i j)
  row i := by simp only [Matrix.add_apply, sum_add_distrib]; exact add_le_add (h.row i) (h'.row i)
  col j := by simp only [Matrix.add_apply, sum_add_distrib]; exact add_le_add (h.col j) (h'.col j)
  wt := by
    simp only [Matrix.add_apply, mul_add, sum_add_distrib, add_mul]
    exact add_le_add h.wt h'.wt

/-- **The class is closed under products.** -/
lemma Cls.mul (hw : WOk ρ D C) (h : Cls ρ D K X) (h' : Cls ρ D K' Y) : Cls ρ D (2 * C * K * K') (X * Y) := by
  have hC := hw.C1
  have hKK : 0 ≤ K * K' := mul_nonneg h.K0 h'.K0
  have hle : K * K' ≤ 2 * C * K * K' := by nlinarith
  refine ⟨by have := hw.C0; have := h.K0; have := h'.K0; positivity, fun i j => ?_, fun i => ?_, fun j => ?_, ?_⟩
  · rw [Matrix.mul_apply]; exact sum_nonneg fun k _ => mul_nonneg (h.nn i k) (h'.nn k j)
  · refine le_trans ?_ hle
    simp only [Matrix.mul_apply]
    rw [sum_comm]
    calc _ = ∑ k, X i k * ∑ j, Y k j := sum_congr rfl fun k _ => (mul_sum _ _ _).symm
      _ ≤ ∑ k, X i k * K' := sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (h'.row k) (h.nn i k)
      _ ≤ K * K' := by rw [← sum_mul]; exact mul_le_mul_of_nonneg_right (h.row i) h'.K0
  · refine le_trans ?_ hle
    simp only [Matrix.mul_apply]
    rw [sum_comm]
    calc _ = ∑ k, (∑ i, X i k) * Y k j := sum_congr rfl fun k _ => (sum_mul _ _ _).symm
      _ ≤ ∑ k, K * Y k j := sum_le_sum fun k _ => mul_le_mul_of_nonneg_right (h.col k) (h'.nn k j)
      _ ≤ K * K' := by rw [← mul_sum]; exact mul_le_mul_of_nonneg_left (h'.col j) h.K0
  · have h1 : ∀ i j, ρ i j * (X * Y) i j ≤ ∑ k, C * (ρ i k * X i k * Y k j + X i k * (ρ k j * Y k j)) := fun i j => by
      rw [Matrix.mul_apply, mul_sum]
      refine sum_le_sum fun k _ => ?_
      have := mul_le_mul_of_nonneg_right (hw.tri i k j) (mul_nonneg (h.nn i k) (h'.nn k j))
      calc _ ≤ _ := this
        _ = _ := by ring
    have h2 : ∑ i, ∑ j, ∑ k, ρ i k * X i k * Y k j ≤ K * D * K' := by
      calc _ = ∑ i, ∑ k, ρ i k * X i k * ∑ j, Y k j := sum_congr rfl fun i _ => by
            rw [sum_comm]; exact sum_congr rfl fun k _ => (mul_sum _ _ _).symm
        _ ≤ ∑ i, ∑ k, ρ i k * X i k * K' := sum_le_sum fun i _ => sum_le_sum fun k _ =>
            mul_le_mul_of_nonneg_left (h'.row k) (mul_nonneg (hw.nn i k) (h.nn i k))
        _ = (∑ i, ∑ k, ρ i k * X i k) * K' := by simp only [sum_mul]
        _ ≤ _ := mul_le_mul_of_nonneg_right h.wt h'.K0
    have h3 : ∑ i, ∑ j, ∑ k, X i k * (ρ k j * Y k j) ≤ K * (K' * D) := by
      calc _ = ∑ j, ∑ k, (∑ i, X i k) * (ρ k j * Y k j) := by
            rw [sum_comm]
            refine sum_congr rfl fun j _ => ?_
            rw [sum_comm]; exact sum_congr rfl fun k _ => (sum_mul _ _ _).symm
        _ ≤ ∑ j, ∑ k, K * (ρ k j * Y k j) := sum_le_sum fun j _ => sum_le_sum fun k _ =>
            mul_le_mul_of_nonneg_right (h.col k) (mul_nonneg (hw.nn k j) (h'.nn k j))
        _ = K * ∑ k, ∑ j, ρ k j * Y k j := by rw [sum_comm]; simp only [mul_sum]
        _ ≤ _ := mul_le_mul_of_nonneg_left h'.wt h.K0
    calc _ ≤ ∑ i, ∑ j, ∑ k, C * (ρ i k * X i k * Y k j + X i k * (ρ k j * Y k j)) :=
          sum_le_sum fun i _ => sum_le_sum fun j _ => h1 i j
      _ = C * (∑ i, ∑ j, ∑ k, ρ i k * X i k * Y k j + ∑ i, ∑ j, ∑ k, X i k * (ρ k j * Y k j)) := by
          simp only [← mul_sum, sum_add_distrib]
      _ ≤ C * (K * D * K' + K * (K' * D)) := mul_le_mul_of_nonneg_left (add_le_add h2 h3) hw.C0
      _ = _ := by ring

/-- The projection to a set of at most `D` sites. -/
lemma Cls.proj [DecidableEq V] (hw : WOk ρ D C) (B : Finset V) (hB : (B.card : ℝ) ≤ D) :
    Cls ρ D C (Matrix.diagonal fun i => if i ∈ B then (1 : ℝ) else 0) where
  K0 := hw.C0
  nn i j := by rw [Matrix.diagonal_apply]; split_ifs <;> norm_num
  row i := by
    simp only [Matrix.diagonal_apply, sum_ite_eq, mem_univ, ite_true]
    split_ifs
    · exact hw.C1
    · exact hw.C0
  col i := by
    simp only [Matrix.diagonal_apply, sum_ite_eq', mem_univ, ite_true]
    split_ifs
    · exact hw.C1
    · exact hw.C0
  wt := by
    simp only [Matrix.diagonal_apply, mul_ite, mul_one, mul_zero, sum_ite_eq, mem_univ, ite_true]
    rw [← sum_filter, filter_mem_eq_inter, univ_inter]
    calc _ ≤ ∑ _i ∈ B, C := sum_le_sum fun i _ => hw.diag i
      _ = C * B.card := by rw [sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ _ := mul_le_mul_of_nonneg_left hB hw.C0

/-- Entries are at most the row bound. -/
lemma Cls.entry (h : Cls ρ D K X) (i j : V) : X i j ≤ K :=
  (single_le_sum (f := fun j => X i j) (fun j _ => h.nn i j) (mem_univ j)).trans (h.row i)

/-! ### Cuts -/

/-- A family of cuts. -/
structure CutSys (V E : Type*) where
  w : E → ℝ
  φ : E → V → ℝ
  ψ : E → V → ℝ
  S : E → Finset V

variable {E : Type*} [Fintype E] [DecidableEq V]

/-- The total weight of a family of cuts. -/
def CutSys.tot (Q : CutSys V E) (a b : V) : ℝ := ∑ e, Q.w e * (Q.φ e a * Q.ψ e b)

/-- The total weight is at most a constant times `ρ`, and each site decouples every cut on one of its sides. -/
structure CutSys.Ok (Q : CutSys V E) (ρ : V → V → ℝ) (C : ℝ) : Prop where
  w0 : ∀ e, 0 ≤ Q.w e
  φ0 : ∀ e a, 0 ≤ Q.φ e a
  ψ0 : ∀ e a, 0 ≤ Q.ψ e a
  φC : ∀ e a, Q.φ e a ≤ C
  ψC : ∀ e a, Q.ψ e a ≤ C
  up : ∀ a b, Q.tot a b ≤ C * ρ a b
  decl : ∀ a x, ∑ e, (if x ∈ Q.S e then 0 else Q.w e * Q.φ e a) ≤ C * ρ a x
  decr : ∀ x b, ∑ e, (if x ∈ Q.S e then Q.w e * Q.ψ e b else 0) ≤ C * ρ x b

/-- The weight `ρ` itself is bounded by a family of cuts. -/
def Cuts (ρ : V → V → ℝ) (C : ℝ) : Prop :=
  ∃ (n : ℕ) (Q : CutSys V (Fin n)), Q.Ok ρ C ∧ ∀ a b, ρ a b ≤ C * Q.tot a b

/-- Weights at the two ends. -/
def CutSys.ends (Q : CutSys V E) (ω ω' : V → ℝ) : CutSys V E where
  w := Q.w
  φ e a := ω a * Q.φ e a
  ψ e b := ω' b * Q.ψ e b
  S := Q.S

omit [Fintype V] [DecidableEq V] in
lemma CutSys.ends_tot (Q : CutSys V E) (ω ω' : V → ℝ) (a b : V) : (Q.ends ω ω').tot a b = ω a * ω' b * Q.tot a b := by
  unfold CutSys.tot CutSys.ends
  rw [mul_sum]
  exact sum_congr rfl fun e _ => by ring

omit [Fintype V] in
/-- Bounded end weights are allowed. -/
lemma CutSys.Ok.ends {Q : CutSys V E} (h : Q.Ok ρ C) {ω ω' : V → ℝ} (h0 : ∀ a, 0 ≤ ω a) (h1 : ∀ a, ω a ≤ 1)
    (h0' : ∀ a, 0 ≤ ω' a) (h1' : ∀ a, ω' a ≤ 1) : (Q.ends ω ω').Ok ρ C where
  w0 := h.w0
  φ0 e a := mul_nonneg (h0 a) (h.φ0 e a)
  ψ0 e a := mul_nonneg (h0' a) (h.ψ0 e a)
  φC e a := (mul_le_of_le_one_left (h.φ0 e a) (h1 a)).trans (h.φC e a)
  ψC e a := (mul_le_of_le_one_left (h.ψ0 e a) (h1' a)).trans (h.ψC e a)
  up a b := by
    rw [CutSys.ends_tot]
    refine (mul_le_of_le_one_left ?_ ((mul_le_of_le_one_left (h0' b) (h1 a)).trans (h1' b))).trans (h.up a b)
    exact sum_nonneg fun e _ => mul_nonneg (h.w0 e) (mul_nonneg (h.φ0 e a) (h.ψ0 e b))
  decl a x := le_trans (sum_le_sum fun e _ => by
    by_cases hx : x ∈ Q.S e
    · simp only [CutSys.ends, hx, ite_true, le_refl]
    · simp only [CutSys.ends, hx, ite_false]
      exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (h.φ0 e a) (h1 a)) (h.w0 e)) (h.decl a x)
  decr x b := le_trans (sum_le_sum fun e _ => by
    by_cases hx : x ∈ Q.S e
    · simp only [CutSys.ends, hx, ite_true]
      exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (h.ψ0 e b) (h1' b)) (h.w0 e)
    · simp only [CutSys.ends, hx, ite_false, le_refl]) (h.decr x b)

/-- The image of a profile. -/
def img (f : V → ℝ) (X : Matrix V V ℝ) (x : V) : ℝ := ∑ a, f a * X a x

omit [DecidableEq V] in
lemma img_nn {f : V → ℝ} (hf : ∀ a, 0 ≤ f a) (hX : ∀ i j, 0 ≤ X i j) (x : V) : 0 ≤ img f X x :=
  sum_nonneg fun a _ => mul_nonneg (hf a) (hX a x)

omit [DecidableEq V] in
lemma img_le {f : V → ℝ} {c : ℝ} (hf : ∀ a, f a ≤ c) (hc : 0 ≤ c) (h : Cls ρ D K X) (x : V) : img f X x ≤ c * K := by
  calc _ ≤ ∑ a, c * X a x := sum_le_sum fun a _ => mul_le_mul_of_nonneg_right (hf a) (h.nn a x)
    _ ≤ _ := by rw [← mul_sum]; exact mul_le_mul_of_nonneg_left (h.col x) hc

omit [DecidableEq V] in
lemma img_mul (f : V → ℝ) (X Y : Matrix V V ℝ) : img (img f X) Y = img f (X * Y) := by
  funext x
  simp only [img, Matrix.mul_apply, sum_mul, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by ring

omit [DecidableEq V] in
lemma img_mono {f : V → ℝ} (hf : ∀ a, 0 ≤ f a) (h : ∀ i j, X i j ≤ Y i j) (x : V) : img f X x ≤ img f Y x :=
  sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (h a x) (hf a)

variable {Q : CutSys V E}

/-- **Two-sided use.** The two profiles meet at `σ x` and `τ x`. -/
theorem CutSys.Ok.two_sided (hQ : Q.Ok ρ C) (hw : WOk ρ D C) (hX : Cls ρ D K X) (hY : Cls ρ D K' Y) (σ τ : V ≃ V)
    (hst : ∀ x, ρ (σ x) (τ x) ≤ C) :
    ∑ x, ∑ e, Q.w e * (img (Q.φ e) X (σ x) * img (Q.ψ e) Y (τ x)) ≤ 3 * C ^ 4 * (K * K' * D) := by
  have hC := hw.C1
  have hC0 := hw.C0
  have hK := hX.K0
  have hK' := hY.K0
  have e1 : ∀ x, ∑ e, Q.w e * (img (Q.φ e) X (σ x) * img (Q.ψ e) Y (τ x)) =
      ∑ a, ∑ b, Q.tot a b * (X a (σ x) * Y b (τ x)) := fun x => by
    simp only [img, CutSys.tot, sum_mul_sum]
    simp only [mul_sum, sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun a _ => ?_
    rw [sum_comm]
    exact sum_congr rfl fun b _ => sum_congr rfl fun e _ => by ring
  have e2 : ∀ x a b, Q.tot a b * (X a (σ x) * Y b (τ x)) ≤
      C ^ 3 * (ρ a (σ x) * X a (σ x) * Y b (τ x) + C * (X a (σ x) * Y b (τ x)) +
        X a (σ x) * (ρ b (τ x) * Y b (τ x))) := fun x a b => by
    have h1 := hw.tri a (σ x) b
    have h2 := hw.tri (σ x) (τ x) b
    have h3 := hw.nn a (σ x)
    have h5 : ρ a b ≤ C ^ 2 * (ρ a (σ x) + C + ρ b (τ x)) := by
      rw [hw.symm b (τ x)]
      have h6 : ρ (σ x) b ≤ C * (C + ρ (τ x) b) := h2.trans (mul_le_mul_of_nonneg_left (by linarith [hst x]) hC0)
      have h7 : ρ a (σ x) ≤ C * ρ a (σ x) := le_mul_of_one_le_left h3 hC
      calc _ ≤ C * (C * ρ a (σ x) + C * (C + ρ (τ x) b)) := h1.trans (mul_le_mul_of_nonneg_left (add_le_add h7 h6) hC0)
        _ = _ := by ring
    have h8 : Q.tot a b ≤ C ^ 3 * (ρ a (σ x) + C + ρ b (τ x)) :=
      (hQ.up a b).trans ((mul_le_mul_of_nonneg_left h5 hC0).trans_eq (by ring))
    exact (mul_le_mul_of_nonneg_right h8 (mul_nonneg (hX.nn _ _) (hY.nn _ _))).trans_eq (by ring)
  have s1 : ∑ x, ∑ a, ∑ b, ρ a (σ x) * X a (σ x) * Y b (τ x) ≤ K * D * K' := by
    calc _ = ∑ x, ∑ a, ρ a (σ x) * X a (σ x) * ∑ b, Y b (τ x) := by simp only [mul_sum]
      _ ≤ ∑ x, ∑ a, ρ a (σ x) * X a (σ x) * K' := sum_le_sum fun x _ => sum_le_sum fun a _ =>
          mul_le_mul_of_nonneg_left (hY.col _) (mul_nonneg (hw.nn _ _) (hX.nn _ _))
      _ = (∑ x, ∑ a, ρ a (σ x) * X a (σ x)) * K' := by simp only [sum_mul]
      _ = (∑ a, ∑ x, ρ a x * X a x) * K' := by
          rw [Equiv.sum_comp σ (fun x => ∑ a, ρ a x * X a x), sum_comm]
      _ ≤ _ := mul_le_mul_of_nonneg_right hX.wt hK'
  have s2 : ∑ x, ∑ a, ∑ b, C * (X a (σ x) * Y b (τ x)) ≤ C * (K * K' * D) := by
    calc _ = C * ∑ x, (∑ a, X a (σ x)) * ∑ b, Y b (τ x) := by
          simp only [sum_mul_sum]; simp only [mul_sum]
      _ ≤ C * ∑ x, (∑ a, ρ a (σ x) * X a (σ x)) * K' := mul_le_mul_of_nonneg_left (sum_le_sum fun x _ =>
          mul_le_mul (sum_le_sum fun a _ => le_mul_of_one_le_left (hX.nn _ _) (hw.one _ _)) (hY.col _)
            (sum_nonneg fun b _ => hY.nn _ _) (sum_nonneg fun a _ => mul_nonneg (hw.nn _ _) (hX.nn _ _))) hC0
      _ = C * ((∑ a, ∑ x, ρ a x * X a x) * K') := by
          rw [← sum_mul, Equiv.sum_comp σ (fun x => ∑ a, ρ a x * X a x), sum_comm]
      _ ≤ C * (K * D * K') := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hX.wt hK') hC0
      _ = _ := by ring
  have s3 : ∑ x, ∑ a, ∑ b, X a (σ x) * (ρ b (τ x) * Y b (τ x)) ≤ K * (K' * D) := by
    calc _ = ∑ x, (∑ a, X a (σ x)) * ∑ b, ρ b (τ x) * Y b (τ x) := by simp only [sum_mul_sum]
      _ ≤ ∑ x, K * ∑ b, ρ b (τ x) * Y b (τ x) := sum_le_sum fun x _ =>
          mul_le_mul_of_nonneg_right (hX.col _) (sum_nonneg fun b _ => mul_nonneg (hw.nn _ _) (hY.nn _ _))
      _ = K * ∑ b, ∑ x, ρ b x * Y b x := by
          rw [← mul_sum, Equiv.sum_comp τ (fun x => ∑ b, ρ b x * Y b x), sum_comm]
      _ ≤ _ := mul_le_mul_of_nonneg_left hY.wt hK
  have hD := hw.D0
  calc _ = ∑ x, ∑ a, ∑ b, Q.tot a b * (X a (σ x) * Y b (τ x)) := sum_congr rfl fun x _ => e1 x
    _ ≤ ∑ x, ∑ a, ∑ b, C ^ 3 * (ρ a (σ x) * X a (σ x) * Y b (τ x) + C * (X a (σ x) * Y b (τ x)) +
        X a (σ x) * (ρ b (τ x) * Y b (τ x))) := sum_le_sum fun x _ => sum_le_sum fun a _ => sum_le_sum fun b _ => e2 x a b
    _ = C ^ 3 * (∑ x, ∑ a, ∑ b, ρ a (σ x) * X a (σ x) * Y b (τ x) + ∑ x, ∑ a, ∑ b, C * (X a (σ x) * Y b (τ x)) +
        ∑ x, ∑ a, ∑ b, X a (σ x) * (ρ b (τ x) * Y b (τ x))) := by simp only [← mul_sum, sum_add_distrib]
    _ ≤ C ^ 3 * (K * D * K' + C * (K * K' * D) + K * (K' * D)) :=
        mul_le_mul_of_nonneg_left (add_le_add (add_le_add s1 s2) s3) (by positivity)
    _ ≤ _ := by
        have hp : 0 ≤ C ^ 3 * (K * K' * D) := by positivity
        nlinarith

/-- **One-sided use, left.** The cuts with `x ∉ S`. -/
theorem CutSys.Ok.one_sided_left (hQ : Q.Ok ρ C) (hw : WOk ρ D C) (hX : Cls ρ D K X) :
    ∑ x, ∑ e, (if x ∈ Q.S e then 0 else Q.w e * img (Q.φ e) X x) ≤ C * (K * D) := by
  have e1 : ∀ x, ∑ e, (if x ∈ Q.S e then 0 else Q.w e * img (Q.φ e) X x) =
      ∑ a, (∑ e, if x ∈ Q.S e then 0 else Q.w e * Q.φ e a) * X a x := fun x => by
    simp only [img, sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun e _ => ?_
    split_ifs
    · simp
    · rw [mul_sum]; exact sum_congr rfl fun a _ => by ring
  calc _ = ∑ x, ∑ a, (∑ e, if x ∈ Q.S e then 0 else Q.w e * Q.φ e a) * X a x := sum_congr rfl fun x _ => e1 x
    _ ≤ ∑ x, ∑ a, C * ρ a x * X a x := sum_le_sum fun x _ => sum_le_sum fun a _ =>
        mul_le_mul_of_nonneg_right (hQ.decl a x) (hX.nn _ _)
    _ = C * ∑ a, ∑ x, ρ a x * X a x := by rw [sum_comm]; simp only [mul_sum, mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_left hX.wt hw.C0

/-- **One-sided use, right.** The cuts with `x ∈ S`. -/
theorem CutSys.Ok.one_sided_right (hQ : Q.Ok ρ C) (hw : WOk ρ D C) (hX : Cls ρ D K X) :
    ∑ x, ∑ e, (if x ∈ Q.S e then Q.w e * img (Q.ψ e) X x else 0) ≤ C * (K * D) := by
  have e1 : ∀ x, ∑ e, (if x ∈ Q.S e then Q.w e * img (Q.ψ e) X x else 0) =
      ∑ a, (∑ e, if x ∈ Q.S e then Q.w e * Q.ψ e a else 0) * X a x := fun x => by
    simp only [img, sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun e _ => ?_
    split_ifs
    · rw [mul_sum]; exact sum_congr rfl fun a _ => by ring
    · simp
  calc _ = ∑ x, ∑ a, (∑ e, if x ∈ Q.S e then Q.w e * Q.ψ e a else 0) * X a x := sum_congr rfl fun x _ => e1 x
    _ ≤ ∑ x, ∑ a, C * ρ a x * X a x := sum_le_sum fun x _ => sum_le_sum fun a _ =>
        mul_le_mul_of_nonneg_right ((hQ.decr x a).trans_eq (by rw [hw.symm])) (hX.nn _ _)
    _ = C * ∑ a, ∑ x, ρ a x * X a x := by rw [sum_comm]; simp only [mul_sum, mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_left hX.wt hw.C0

end

end Anderson3D.Msd
