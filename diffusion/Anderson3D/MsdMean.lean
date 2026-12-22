import Anderson3D.MsdSplit

/-!
# The first-order term of one slot, assembled

Moment proof, step 7. `first_order`: the mean over the pivot and over the outcome of `Λ J Λᵀ`, in the
weight of a family of cuts. The displacements of a slot lie in a finite set `G`; the lost sites are `x + q`, `q ∈ G`.
The four contributions: mean of the linear coefficients (operator bound), mean of the quadratic coefficients, lost rows and
columns, error of the split of the jump.
-/

namespace Anderson3D.Msd

open Finset Anderson3D.AugSweep
open AndersonTools
open AndersonTools.Traces (vecNormSq vecNorm OpNormLe)
open scoped BigOperators Matrix ComplexConjugate

noncomputable section

set_option linter.unusedSectionVars false

variable {V U : Type*} [Fintype V] [DecidableEq V] [AddCommGroup V] [Fintype U]
variable {E : Type*} [Fintype E] {h : Matrix V V ℂ} {a R W O : ℝ}
variable {ρ : V → V → ℝ} {D C K₀ K₁ K₂ : ℝ} {Q : CutSys V E} {Λ : Matrix V V ℝ}

/-- The displacements of a slot. -/
structure DispOk (S : StepData V V U) (G : Finset V) (ρ : V → V → ℝ) (C : ℝ) : Prop where
  wt0 : ∀ u, 0 ≤ S.wt u
  zero : (0 : V × V) ∈ S.Q
  zeroG : (0 : V) ∈ G
  mem : ∀ p ∈ S.Q, p.1 ∈ G ∧ p.2 ∈ G
  near : ∀ x, ∀ q ∈ G, ∀ q' ∈ G, ρ (x + q) (x + q') ≤ C
  lost : ∀ x ∈ S.X, ∀ u, ∀ i ∈ S.W x u, ∃ q ∈ G, i = x + q

/-- Moments of the coefficients of a slot. -/
structure MeanOk (S : StepData V V U) (G : Finset V) (O : ℝ) (μ : V × V → ℝ) (e₂ : V × V → V × V → ℝ)
    (l₁ : V × V → ℝ) (l₂ : V × V → V × V → ℝ) : Prop where
  μ0 : ∀ p, 0 < μ p
  lin : ∀ p ∈ S.Q, ∀ x ∈ S.X, O * ‖∑ u, (S.wt u : ℂ) * S.c x u p‖ ≤ μ p
  quad : ∀ p ∈ S.Q, ∀ r ∈ S.Q, ∀ x ∈ S.X, ‖∑ u, (S.wt u : ℂ) * gqR S x u p r‖ ≤ e₂ p r
  lost₁ : ∀ q ∈ G, ∀ p ∈ S.Q, ∀ x ∈ S.X, ∑ u, S.wt u * (if x + q ∈ S.W x u then ‖S.c x u p‖ else 0) ≤ l₁ p
  lost₂ : ∀ q ∈ G, ∀ p ∈ S.Q, ∀ r ∈ S.Q, ∀ x ∈ S.X,
    ∑ u, S.wt u * (if x + q ∈ S.W x u then ‖gqR S x u p r‖ else 0) ≤ l₂ p r
  e0 : ∀ p r, 0 ≤ e₂ p r
  l0 : ∀ p, 0 ≤ l₁ p
  l0' : ∀ p r, 0 ≤ l₂ p r

/-- The averaged coefficient of a linear term. -/
def avgLin (S : StepData V V U) (p : V × V) (x : V) : ℂ := if x ∈ S.X then ∑ u, (S.wt u : ℂ) * S.c x u p else 0

/-- One end of a kernel is the site `x + q`. -/
def atL (N : V → Matrix V V ℝ) (q x : V) : Matrix V V ℝ := fun i l => if i = x + q then N x i l else 0
/-- One end of a kernel is the site `x + q`. -/
def atR (N : V → Matrix V V ℝ) (q x : V) : Matrix V V ℝ := fun i l => if l = x + q then N x i l else 0

variable {S : StepData V V U} {G : Finset V} {μ : V × V → ℝ} {e₂ : V × V → V × V → ℝ} {l₁ : V × V → ℝ}
  {l₂ : V × V → V × V → ℝ}

/-- The mean of the unrestricted record. -/
lemma mean_full (hm : MeanOk S G O μ e₂ l₁ l₂) (i l : V) :
    |∑ x ∈ S.X, ∑ u, S.wt u * (fullR S h x u i l).re| ≤
      ∑ p ∈ S.Q, 2 * (‖hwh h (avgLin S p) (Equiv.addRight p.1) (Equiv.addRight p.2) i l‖ * ‖h i l‖) +
        ∑ p ∈ S.Q, ∑ r ∈ S.Q, e₂ p r * ∑ x, absQ h p r x i l := by
  set k : V × V → V → ℂ := fun p x => h i (x + p.1) * h l (x + p.2) * conj (h i l) with hk
  set kq : V × V → V × V → V → ℂ := fun p r x =>
    h i (x + p.1) * conj (h i (x + r.1)) * (h l (x + p.2) * conj (h l (x + r.2))) with hkq
  set A : ℂ := ∑ x ∈ S.X, ∑ u, (S.wt u : ℂ) * ∑ p ∈ S.Q, S.c x u p * k p x with hA
  set B : ℂ := ∑ x ∈ S.X, ∑ u, (S.wt u : ℂ) * ∑ p ∈ S.Q, ∑ r ∈ S.Q, gqR S x u p r * kq p r x with hB
  have e1 : ∑ x ∈ S.X, ∑ u, S.wt u * (fullR S h x u i l).re = (-A - conj A + B).re := by
    rw [hA, hB, map_sum]
    simp only [map_sum (starRingEnd ℂ), ← sum_neg_distrib, ← sum_sub_distrib, ← sum_add_distrib, Complex.re_sum]
    refine sum_congr rfl fun x _ => sum_congr rfl fun u _ => ?_
    rw [full_eq, map_mul, Complex.conj_ofReal, ← mul_neg, ← mul_sub, ← mul_add, Complex.re_ofReal_mul]
  have e2 : A = ∑ p ∈ S.Q, hwh h (avgLin S p) (Equiv.addRight p.1) (Equiv.addRight p.2) i l * conj (h i l) := by
    rw [hA]
    simp only [mul_sum]
    calc _ = ∑ x ∈ S.X, ∑ p ∈ S.Q, ∑ u, (S.wt u : ℂ) * (S.c x u p * k p x) := sum_congr rfl fun x _ => sum_comm
      _ = ∑ p ∈ S.Q, ∑ x ∈ S.X, ∑ u, (S.wt u : ℂ) * (S.c x u p * k p x) := sum_comm
      _ = _ := sum_congr rfl fun p _ => by
          unfold hwh avgLin
          rw [sum_mul, ← sum_subset (subset_univ S.X) (fun x _ hx => by simp [hx])]
          refine sum_congr rfl fun x hx => ?_
          rw [ite_eq_left hx, sum_mul, sum_mul]
          refine sum_congr rfl fun u _ => ?_
          simp only [hk, Equiv.coe_addRight]; ring
  have e3 : B = ∑ p ∈ S.Q, ∑ r ∈ S.Q, ∑ x ∈ S.X, (∑ u, (S.wt u : ℂ) * gqR S x u p r) * kq p r x := by
    rw [hB]
    simp only [mul_sum, sum_mul]
    calc _ = ∑ x ∈ S.X, ∑ p ∈ S.Q, ∑ u, ∑ r ∈ S.Q, (S.wt u : ℂ) * (gqR S x u p r * kq p r x) :=
          sum_congr rfl fun x _ => sum_comm
      _ = ∑ p ∈ S.Q, ∑ x ∈ S.X, ∑ u, ∑ r ∈ S.Q, (S.wt u : ℂ) * (gqR S x u p r * kq p r x) := sum_comm
      _ = ∑ p ∈ S.Q, ∑ x ∈ S.X, ∑ r ∈ S.Q, ∑ u, (S.wt u : ℂ) * (gqR S x u p r * kq p r x) :=
          sum_congr rfl fun p _ => sum_congr rfl fun x _ => sum_comm
      _ = ∑ p ∈ S.Q, ∑ r ∈ S.Q, ∑ x ∈ S.X, ∑ u, (S.wt u : ℂ) * (gqR S x u p r * kq p r x) :=
          sum_congr rfl fun p _ => sum_comm
      _ = _ := sum_congr rfl fun p _ => sum_congr rfl fun r _ => sum_congr rfl fun x _ =>
          sum_congr rfl fun u _ => (mul_assoc _ _ _).symm
  have b1 : ‖A‖ ≤ ∑ p ∈ S.Q, ‖hwh h (avgLin S p) (Equiv.addRight p.1) (Equiv.addRight p.2) i l‖ * ‖h i l‖ := by
    rw [e2]
    exact (norm_sum_le _ _).trans (le_of_eq (sum_congr rfl fun p _ => by rw [norm_mul, RCLike.norm_conj]))
  have b2 : ‖B‖ ≤ ∑ p ∈ S.Q, ∑ r ∈ S.Q, e₂ p r * ∑ x, absQ h p r x i l := by
    rw [e3]
    refine (norm_sum_le _ _).trans (sum_le_sum fun p hp => (norm_sum_le _ _).trans (sum_le_sum fun r hr =>
      (norm_sum_le _ _).trans ?_))
    calc _ ≤ ∑ x ∈ S.X, e₂ p r * absQ h p r x i l := sum_le_sum fun x hx => by
          rw [norm_mul, hkq]; dsimp only; rw [norm_quadK]
          exact mul_le_mul_of_nonneg_right (hm.quad p hp r hr x hx) (absQ_nn _ _ _ _ _)
      _ ≤ ∑ x, e₂ p r * absQ h p r x i l := sum_le_univ_sum_of_nonneg fun x => mul_nonneg (hm.e0 _ _) (absQ_nn _ _ _ _ _)
      _ = _ := (mul_sum _ _ _).symm
  rw [e1]
  refine (Complex.abs_re_le_norm _).trans ((norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans ?_) b2))
  rw [norm_neg, RCLike.norm_conj, ← mul_sum]
  linarith

/-- The lost part of the record. -/
lemma mean_lost (hd : DispOk S G ρ C) (hm : MeanOk S G O μ e₂ l₁ l₂) (i l : V) :
    ∑ x ∈ S.X, ∑ u, S.wt u * (if i ∈ S.W x u ∨ l ∈ S.W x u then |(fullR S h x u i l).re| else 0) ≤
      ∑ q ∈ G, (∑ p ∈ S.Q, 2 * l₁ p * ∑ x, (atL (absL h p) q x i l + atR (absL h p) q x i l) +
        ∑ p ∈ S.Q, ∑ r ∈ S.Q, l₂ p r * ∑ x, (atL (absQ h p r) q x i l + atR (absQ h p r) q x i l)) := by
  -- indicator of a lost end
  set I : V → V → ℝ := fun q x => (if i = x + q then 1 else 0) + (if l = x + q then 1 else 0) with hI
  have hI0 : ∀ q x, 0 ≤ I q x := fun q x => by simp only [hI]; split_ifs <;> norm_num
  have eL : ∀ (N : V → Matrix V V ℝ) q x, atL N q x i l + atR N q x i l = I q x * N x i l := fun N q x => by
    simp only [hI, atL, atR]; split_ifs <;> ring
  have hin : ∀ (x : V) u q, 0 ≤ I q x * (if x + q ∈ S.W x u then (1 : ℝ) else 0) := fun x u q =>
    mul_nonneg (hI0 q x) (by split_ifs <;> norm_num)
  have s1 : ∀ x ∈ S.X, ∀ u, ∀ B : ℝ, 0 ≤ B → (if i ∈ S.W x u ∨ l ∈ S.W x u then B else 0) ≤
      ∑ q ∈ G, I q x * (if x + q ∈ S.W x u then (1 : ℝ) else 0) * B := fun x hx u B hB => by
    have h0 : ∀ q ∈ G, 0 ≤ I q x * (if x + q ∈ S.W x u then (1 : ℝ) else 0) * B := fun q _ => mul_nonneg (hin x u q) hB
    split_ifs with hl
    · have : ∃ q ∈ G, x + q ∈ S.W x u ∧ 1 ≤ I q x := by
        rcases hl with hl | hl
        · obtain ⟨q, hq, rfl⟩ := hd.lost x hx u i hl
          exact ⟨q, hq, hl, by simp only [hI, ite_true]; split_ifs <;> norm_num⟩
        · obtain ⟨q, hq, rfl⟩ := hd.lost x hx u l hl
          exact ⟨q, hq, hl, by simp only [hI, ite_true]; split_ifs <;> norm_num⟩
      obtain ⟨q, hq, hqW, hq1⟩ := this
      refine le_trans ?_ (single_le_sum h0 hq)
      rw [ite_eq_left hqW, mul_one]
      nlinarith
    · exact sum_nonneg h0
  calc _ ≤ ∑ x ∈ S.X, ∑ u, S.wt u * ∑ q ∈ G, I q x * (if x + q ∈ S.W x u then (1 : ℝ) else 0) *
        (∑ p ∈ S.Q, 2 * ‖S.c x u p‖ * absL h p x i l + ∑ p ∈ S.Q, ∑ r ∈ S.Q, ‖gqR S x u p r‖ * absQ h p r x i l) := by
        refine sum_le_sum fun x hx => sum_le_sum fun u _ => mul_le_mul_of_nonneg_left ?_ (hd.wt0 u)
        refine (s1 x hx u _ (abs_nonneg _)).trans (sum_le_sum fun q _ =>
          mul_le_mul_of_nonneg_left (full_abs S h x u i l) (hin x u q))
    _ = ∑ q ∈ G, (∑ p ∈ S.Q, ∑ x ∈ S.X, 2 * (∑ u, S.wt u * (if x + q ∈ S.W x u then ‖S.c x u p‖ else 0)) *
          (I q x * absL h p x i l) + ∑ p ∈ S.Q, ∑ r ∈ S.Q, ∑ x ∈ S.X,
          (∑ u, S.wt u * (if x + q ∈ S.W x u then ‖gqR S x u p r‖ else 0)) * (I q x * absQ h p r x i l)) := by
        have e1 : ∀ x u, S.wt u * ∑ q ∈ G, I q x * (if x + q ∈ S.W x u then (1 : ℝ) else 0) *
            (∑ p ∈ S.Q, 2 * ‖S.c x u p‖ * absL h p x i l + ∑ p ∈ S.Q, ∑ r ∈ S.Q, ‖gqR S x u p r‖ * absQ h p r x i l) =
            ∑ q ∈ G, (∑ p ∈ S.Q, 2 * (S.wt u * (if x + q ∈ S.W x u then ‖S.c x u p‖ else 0)) * (I q x * absL h p x i l) +
              ∑ p ∈ S.Q, ∑ r ∈ S.Q, S.wt u * (if x + q ∈ S.W x u then ‖gqR S x u p r‖ else 0) *
                (I q x * absQ h p r x i l)) := fun x u => by
          rw [mul_sum]
          refine sum_congr rfl fun q _ => ?_
          rw [mul_add, mul_add, mul_sum, mul_sum, mul_sum, mul_sum]
          congr 1
          · refine sum_congr rfl fun p _ => ?_
            split_ifs <;> ring
          · refine sum_congr rfl fun p _ => ?_
            rw [mul_sum, mul_sum]
            refine sum_congr rfl fun r _ => ?_
            split_ifs <;> ring
        simp_rw [e1]
        calc _ = ∑ x ∈ S.X, ∑ q ∈ G, ∑ u, (∑ p ∈ S.Q, 2 * (S.wt u * (if x + q ∈ S.W x u then ‖S.c x u p‖ else 0)) *
                (I q x * absL h p x i l) + ∑ p ∈ S.Q, ∑ r ∈ S.Q, S.wt u * (if x + q ∈ S.W x u then ‖gqR S x u p r‖ else 0) *
                (I q x * absQ h p r x i l)) := sum_congr rfl fun x _ => sum_comm
          _ = ∑ q ∈ G, ∑ x ∈ S.X, ∑ u, (∑ p ∈ S.Q, 2 * (S.wt u * (if x + q ∈ S.W x u then ‖S.c x u p‖ else 0)) *
                (I q x * absL h p x i l) + ∑ p ∈ S.Q, ∑ r ∈ S.Q, S.wt u * (if x + q ∈ S.W x u then ‖gqR S x u p r‖ else 0) *
                (I q x * absQ h p r x i l)) := sum_comm
          _ = _ := by
            refine sum_congr rfl fun q _ => ?_
            simp only [sum_add_distrib]
            congr 1
            · calc _ = ∑ x ∈ S.X, ∑ p ∈ S.Q, ∑ u, 2 * (S.wt u * (if x + q ∈ S.W x u then ‖S.c x u p‖ else 0)) *
                      (I q x * absL h p x i l) := sum_congr rfl fun x _ => sum_comm
                _ = ∑ p ∈ S.Q, ∑ x ∈ S.X, ∑ u, 2 * (S.wt u * (if x + q ∈ S.W x u then ‖S.c x u p‖ else 0)) *
                      (I q x * absL h p x i l) := sum_comm
                _ = _ := sum_congr rfl fun p _ => sum_congr rfl fun x _ => by rw [mul_sum, sum_mul]
            · calc _ = ∑ x ∈ S.X, ∑ p ∈ S.Q, ∑ u, ∑ r ∈ S.Q, S.wt u * (if x + q ∈ S.W x u then ‖gqR S x u p r‖ else 0) *
                      (I q x * absQ h p r x i l) := sum_congr rfl fun x _ => sum_comm
                _ = ∑ p ∈ S.Q, ∑ x ∈ S.X, ∑ u, ∑ r ∈ S.Q, S.wt u * (if x + q ∈ S.W x u then ‖gqR S x u p r‖ else 0) *
                      (I q x * absQ h p r x i l) := sum_comm
                _ = _ := sum_congr rfl fun p _ => by
                    rw [sum_comm (s := S.Q)]
                    refine sum_congr rfl fun x _ => ?_
                    rw [sum_comm]
                    exact sum_congr rfl fun r _ => (sum_mul _ _ _).symm
    _ ≤ _ := by
        refine sum_le_sum fun q hq => add_le_add (sum_le_sum fun p hp => ?_) (sum_le_sum fun p hp => sum_le_sum fun r hr => ?_)
        · rw [mul_sum]
          have h0 : ∀ x, 0 ≤ I q x * absL h p x i l := fun x => mul_nonneg (hI0 q x) (absL_nn _ _ _ _)
          calc _ ≤ ∑ x ∈ S.X, 2 * l₁ p * (I q x * absL h p x i l) := sum_le_sum fun x hx =>
                mul_le_mul_of_nonneg_right (by linarith [hm.lost₁ q hq p hp x hx]) (h0 x)
            _ ≤ ∑ x, 2 * l₁ p * (I q x * absL h p x i l) :=
                sum_le_univ_sum_of_nonneg fun x => mul_nonneg (by linarith [hm.l0 p]) (h0 x)
            _ = _ := sum_congr rfl fun x _ => by rw [eL]
        · rw [mul_sum]
          have h0 : ∀ x, 0 ≤ I q x * absQ h p r x i l := fun x => mul_nonneg (hI0 q x) (absQ_nn _ _ _ _ _)
          calc _ ≤ ∑ x ∈ S.X, l₂ p r * (I q x * absQ h p r x i l) := sum_le_sum fun x hx =>
                mul_le_mul_of_nonneg_right (hm.lost₂ q hq p hp r hr x hx) (h0 x)
            _ ≤ ∑ x, l₂ p r * (I q x * absQ h p r x i l) :=
                sum_le_univ_sum_of_nonneg fun x => mul_nonneg (hm.l0' p r) (h0 x)
            _ = _ := sum_congr rfl fun x _ => by rw [eL]

/-- **The first-order term of one slot.** -/
theorem first_order (hK : Ker h a R W O) (hQ : Q.Ok ρ C) (hw : WOk ρ D C) (hρ : Cuts ρ C) (hΛ : Cls ρ D K₀ Λ)
    (hK1 : Cls ρ D K₁ (Λ * twoM h)) (hM : Cls ρ D K₂ (sqM h)) (hd : DispOk S G ρ C) (hm : MeanOk S G O μ e₂ l₁ l₂)
    {J : V → U → Matrix V V ℝ} {ε : V → U → ℝ} {ε₁ : ℝ} (hε0 : 0 ≤ ε₁)
    (hε : ∀ x ∈ S.X, ∑ u, S.wt u * ε x u ≤ ε₁)
    (hJ : ∀ x ∈ S.X, ∀ u i l, |J x u i l - recR S h x u i l| ≤ ε x u * absQ h 0 0 x i l) :
    ∑ x ∈ S.X, ∑ u, S.wt u * cutSum Q Λ (J x u) ≤
      (10 * C ^ 8 * (K₀ ^ 2 * K₂) * ∑ p ∈ S.Q, μ p + 3 * C ^ 4 * (K₁ * K₁) * (∑ p ∈ S.Q, ∑ r ∈ S.Q, e₂ p r + ε₁) +
        6 * C ^ 4 * (K₀ * K₁) * (G.card * (2 * a * ∑ p ∈ S.Q, l₁ p + a ^ 2 * ∑ p ∈ S.Q, ∑ r ∈ S.Q, l₂ p r))) * D := by
  have hO := hK.op.1
  set N₁ : V × V → Matrix V V ℝ := fun p i l =>
    ‖hwh h (avgLin S p) (Equiv.addRight p.1) (Equiv.addRight p.2) i l‖ * ‖h i l‖ with hN₁
  set N₂ : V × V → V × V → Matrix V V ℝ := fun p r => ∑ x, absQ h p r x with hN₂
  set N₃ : V → V × V → Matrix V V ℝ := fun q p => ∑ x, atL (absL h p) q x + ∑ x, atR (absL h p) q x with hN₃
  set N₄ : V → V × V → V × V → Matrix V V ℝ := fun q p r =>
    ∑ x, atL (absQ h p r) q x + ∑ x, atR (absQ h p r) q x with hN₄
  set N : Matrix V V ℝ := ∑ p ∈ S.Q, (2 : ℝ) • N₁ p + ∑ p ∈ S.Q, ∑ r ∈ S.Q, e₂ p r • N₂ p r +
    ∑ q ∈ G, (∑ p ∈ S.Q, (2 * l₁ p) • N₃ q p + ∑ p ∈ S.Q, ∑ r ∈ S.Q, l₂ p r • N₄ q p r) + ε₁ • N₂ 0 0 with hN
  -- pointwise
  have pt : ∀ i l, (∑ x ∈ S.X, ∑ u, S.wt u • J x u) i l ≤ N i l := fun i l => by
    have e0 : (∑ x ∈ S.X, ∑ u, S.wt u • J x u) i l = ∑ x ∈ S.X, ∑ u, S.wt u * J x u i l := by
      simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    have e1 : ∀ x u, S.wt u * J x u i l = S.wt u * (fullR S h x u i l).re -
        S.wt u * (if i ∈ S.W x u ∨ l ∈ S.W x u then (fullR S h x u i l).re else 0) +
        S.wt u * (J x u i l - recR S h x u i l) := fun x u => by
      unfold recR; split_ifs <;> ring
    have a1 := (le_abs_self _).trans (mean_full (h := h) hm i l)
    have a2 := mean_lost (h := h) hd hm i l
    have a3 : -∑ x ∈ S.X, ∑ u, S.wt u * (if i ∈ S.W x u ∨ l ∈ S.W x u then (fullR S h x u i l).re else 0) ≤
        ∑ x ∈ S.X, ∑ u, S.wt u * (if i ∈ S.W x u ∨ l ∈ S.W x u then |(fullR S h x u i l).re| else 0) := by
      rw [← sum_neg_distrib]
      refine sum_le_sum fun x _ => ?_
      rw [← sum_neg_distrib]
      refine sum_le_sum fun u _ => ?_
      rw [← mul_neg]
      refine mul_le_mul_of_nonneg_left ?_ (hd.wt0 u)
      split_ifs
      · exact neg_le_abs _
      · rw [neg_zero]
    have a4 : ∑ x ∈ S.X, ∑ u, S.wt u * (J x u i l - recR S h x u i l) ≤ ε₁ * ∑ x, absQ h 0 0 x i l := by
      calc _ ≤ ∑ x ∈ S.X, ∑ u, S.wt u * (ε x u * absQ h 0 0 x i l) := sum_le_sum fun x hx => sum_le_sum fun u _ =>
            mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hJ x hx u i l)) (hd.wt0 u)
        _ = ∑ x ∈ S.X, (∑ u, S.wt u * ε x u) * absQ h 0 0 x i l := sum_congr rfl fun x _ => by
            rw [sum_mul]; exact sum_congr rfl fun u _ => by ring
        _ ≤ ∑ x ∈ S.X, ε₁ * absQ h 0 0 x i l := sum_le_sum fun x hx =>
            mul_le_mul_of_nonneg_right (hε x hx) (absQ_nn _ _ _ _ _)
        _ ≤ ∑ x, ε₁ * absQ h 0 0 x i l := sum_le_univ_sum_of_nonneg fun x => mul_nonneg hε0 (absQ_nn _ _ _ _ _)
        _ = _ := (mul_sum _ _ _).symm
    have e2 : N i l = ∑ p ∈ S.Q, 2 * (‖hwh h (avgLin S p) (Equiv.addRight p.1) (Equiv.addRight p.2) i l‖ * ‖h i l‖) +
        ∑ p ∈ S.Q, ∑ r ∈ S.Q, e₂ p r * ∑ x, absQ h p r x i l +
        ∑ q ∈ G, (∑ p ∈ S.Q, 2 * l₁ p * ∑ x, (atL (absL h p) q x i l + atR (absL h p) q x i l) +
          ∑ p ∈ S.Q, ∑ r ∈ S.Q, l₂ p r * ∑ x, (atL (absQ h p r) q x i l + atR (absQ h p r) q x i l)) +
        ε₁ * ∑ x, absQ h 0 0 x i l := by
      simp only [hN, Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
      simp only [hN₁, hN₂, hN₃, hN₄, Matrix.add_apply, Matrix.sum_apply, sum_add_distrib]
    rw [e0, e2]
    simp_rw [e1]
    simp only [sum_add_distrib, sum_sub_distrib] at a1 a2 a3 a4 ⊢
    linarith
  have lhs : ∑ x ∈ S.X, ∑ u, S.wt u * cutSum Q Λ (J x u) = cutSum Q Λ (∑ x ∈ S.X, ∑ u, S.wt u • J x u) := by
    rw [cutSum_sum]
    refine sum_congr rfl fun x _ => ?_
    rw [cutSum_sum]
    exact sum_congr rfl fun u _ => (cutSum_smul _ _).symm
  have G0 := hd.zeroG
  -- the values
  have v1 : ∀ p ∈ S.Q, cutSum Q Λ (N₁ p) ≤ 5 * C ^ 8 * (K₀ ^ 2 * K₂ * μ p * D) := fun p hp => by
    refine cutSum_op hK ⟨hm.μ0 p, fun x => ?_⟩ hQ hw hρ hΛ hM _ _ fun x => hd.near x _ (hd.mem p hp).1 _ (hd.mem p hp).2
    rw [← mul_pow]
    refine pow_le_pow_left₀ (mul_nonneg hO (norm_nonneg _)) ?_ 2
    unfold avgLin
    split_ifs with hx
    · exact hm.lin p hp x hx
    · rw [norm_zero, mul_zero]; exact (hm.μ0 p).le
  have v2 : ∀ p ∈ S.Q, ∀ r ∈ S.Q, cutSum Q Λ (N₂ p r) ≤ 3 * C ^ 4 * (K₁ * K₁ * D) := fun p hp r hr =>
    cutSum_quad hQ hw hΛ.nn hK1 (Equiv.addRight p.1) (Equiv.addRight r.1) (Equiv.addRight p.2) (Equiv.addRight r.2)
      (fun x => hd.near x _ (hd.mem p hp).1 _ (hd.mem p hp).2) fun x => hd.near x _ (hd.mem r hr).1 _ (hd.mem r hr).2
  have v3 : ∀ q ∈ G, ∀ p ∈ S.Q, cutSum Q Λ (N₃ q p) ≤ 2 * (a * (3 * C ^ 4 * (K₀ * K₁ * D))) := fun q hq p hp => by
    have := cutSum_lost_lin hK hQ hw hΛ hK1 (Equiv.addRight q) (Equiv.addRight p.1) (Equiv.addRight p.2)
      (fun x => hd.near x _ hq _ (hd.mem p hp).2) fun x => hd.near x _ hq _ hq
    have h2 := cutSum_lost_lin' hK hQ hw hΛ hK1 (Equiv.addRight q) (Equiv.addRight p.1) (Equiv.addRight p.2)
      (fun x => hd.near x _ (hd.mem p hp).1 _ hq) fun x => hd.near x _ hq _ hq
    rw [mul_comm K₁ K₀] at h2
    simp only [hN₃]
    rw [cutSum_add, two_mul]
    exact add_le_add this h2
  have v4 : ∀ q ∈ G, ∀ p ∈ S.Q, ∀ r ∈ S.Q, cutSum Q Λ (N₄ q p r) ≤ 2 * (a ^ 2 * (3 * C ^ 4 * (K₀ * K₁ * D))) :=
      fun q hq p hp r hr => by
    have := cutSum_lost_quad hK hQ hw hΛ hK1 (Equiv.addRight q) (Equiv.addRight p.1) (Equiv.addRight r.1)
      (Equiv.addRight p.2) (Equiv.addRight r.2) (fun x => hd.near x _ hq _ (hd.mem p hp).2)
      fun x => hd.near x _ hq _ (hd.mem r hr).2
    have h2 := cutSum_lost_quad' hK hQ hw hΛ hK1 (Equiv.addRight q) (Equiv.addRight p.1) (Equiv.addRight r.1)
      (Equiv.addRight p.2) (Equiv.addRight r.2) (fun x => hd.near x _ (hd.mem p hp).1 _ hq)
      fun x => hd.near x _ (hd.mem r hr).1 _ hq
    rw [mul_comm K₁ K₀] at h2
    simp only [hN₄]
    rw [cutSum_add, two_mul]
    exact add_le_add this h2
  rw [lhs]
  refine (cutSum_mono hQ hΛ.nn pt).trans ?_
  rw [hN]
  simp only [cutSum_add, cutSum_sum, cutSum_smul]
  have w1 : ∑ p ∈ S.Q, 2 * cutSum Q Λ (N₁ p) ≤ ∑ p ∈ S.Q, 2 * (5 * C ^ 8 * (K₀ ^ 2 * K₂ * μ p * D)) :=
    sum_le_sum fun p hp => mul_le_mul_of_nonneg_left (v1 p hp) (by norm_num)
  have w2 : ∑ p ∈ S.Q, ∑ r ∈ S.Q, e₂ p r * cutSum Q Λ (N₂ p r) ≤
      ∑ p ∈ S.Q, ∑ r ∈ S.Q, e₂ p r * (3 * C ^ 4 * (K₁ * K₁ * D)) :=
    sum_le_sum fun p hp => sum_le_sum fun r hr => mul_le_mul_of_nonneg_left (v2 p hp r hr) (hm.e0 p r)
  have w3 : ∑ q ∈ G, (∑ p ∈ S.Q, 2 * l₁ p * cutSum Q Λ (N₃ q p) + ∑ p ∈ S.Q, ∑ r ∈ S.Q, l₂ p r * cutSum Q Λ (N₄ q p r)) ≤
      ∑ _q ∈ G, (∑ p ∈ S.Q, 2 * l₁ p * (2 * (a * (3 * C ^ 4 * (K₀ * K₁ * D)))) +
        ∑ p ∈ S.Q, ∑ r ∈ S.Q, l₂ p r * (2 * (a ^ 2 * (3 * C ^ 4 * (K₀ * K₁ * D))))) :=
    sum_le_sum fun q hq => add_le_add
      (sum_le_sum fun p hp => mul_le_mul_of_nonneg_left (v3 q hq p hp) (by linarith [hm.l0 p]))
      (sum_le_sum fun p hp => sum_le_sum fun r hr => mul_le_mul_of_nonneg_left (v4 q hq p hp r hr) (hm.l0' p r))
  have w4 := mul_le_mul_of_nonneg_left (v2 0 hd.zero 0 hd.zero) hε0
  refine (add_le_add (add_le_add (add_le_add w1 w2) w3) w4).trans_eq ?_
  rw [sum_const, nsmul_eq_mul]
  simp only [← sum_mul, ← mul_sum]
  ring

end

end Anderson3D.Msd
