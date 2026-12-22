import Anderson3D.AugSweepRow

/-!
# The augmented sweep, part 3: size, square sum and mean of one record

Section 5.3 of the diffusion paper, for abstract data. At one prestate `(P, H)` with the bounds `Caps`, the
pivot `x` runs through a set `X` of sites, and an outcome `u` of finite probability `wt u` gives the coefficients
`c x u (δ, δ')` of the update

`H' = H - ∑ c_{δδ'} P_{·,x+δ} P_{·,x+δ'}ᵀ`

and the lost indices `W x u`. `θ x` is the corrected pivot weight `θ / (1 - θ M_xx)`.

* `StepData.full`: the record before restriction; `record_eq`: the exact identity which defines it.
* `StepData.record`: the record, zero on the lost indices.
* `record_norm`: the maximum.
* `record_sq`, `record_sq_adj`: the sum of squares over the pivot, both sides.
* `record_mean`: the mean. The size of a cascade multiplies only its own small moments, through `E₁`, `E₂`.
-/

namespace Anderson3D.AugSweep

open scoped BigOperators Matrix
open AndersonTools
open AndersonTools.Traces (vecNormSq vecNorm OpNormLe)

noncomputable section

set_option linter.unusedSectionVars false

section Helpers

variable {ι α : Type*} [Fintype ι]

lemma vecNormSq_sum_le (s : Finset α) (v : α → ι → ℂ) :
    vecNormSq (∑ p ∈ s, v p) ≤ s.card * ∑ p ∈ s, vecNormSq (v p) := by
  unfold vecNormSq
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Finset.sum_apply]
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_
  have h1 := Finset.sum_mul_sq_le_sq_mul_sq s (fun _ => (1 : ℝ)) (fun p => ‖v p i‖)
  simpa using h1

lemma vecNormSq_add_le (v w : ι → ℂ) : vecNormSq (v + w) ≤ 2 * vecNormSq v + 2 * vecNormSq w := by
  unfold vecNormSq
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  have h1 := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (v i) (w i)) 2
  rw [Pi.add_apply]
  nlinarith [sq_nonneg (‖v i‖ - ‖w i‖)]

lemma sum_smul_mulVec (s : Finset α) (c : α → ℂ) (A : α → Matrix ι ι ℂ) (f : ι → ℂ) :
    (∑ p ∈ s, c p • A p) *ᵥ f = ∑ p ∈ s, c p • (A p *ᵥ f) := by
  rw [Matrix.sum_mulVec]
  exact Finset.sum_congr rfl fun p _ => Matrix.smul_mulVec _ _ _

lemma opNormLe_sum' (s : Finset α) (A : α → Matrix ι ι ℂ) (e : α → ℝ) (h : ∀ p ∈ s, OpNormLe (A p) (e p)) :
    OpNormLe (∑ p ∈ s, A p) (∑ p ∈ s, e p) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using HeatScores.opNormLe_zero
  | insert p s hp ih =>
    rw [Finset.sum_insert hp, Finset.sum_insert hp]
    exact Traces.opNormLe_add (h p (Finset.mem_insert_self _ _))
      (ih fun r hr => h r (Finset.mem_insert_of_mem hr))

variable {κ : ℂ →+* ℂ} (iso : ∀ z, ‖κ z‖ = ‖z‖) (inv : ∀ z, κ (κ z) = z)

lemma map_map_self {A : Matrix ι ι ℂ} (inv : ∀ z, κ (κ z) = z) : (A.map κ).map κ = A := by
  ext i l; exact inv _

include iso

lemma vecNormSq_map (f : ι → ℂ) : vecNormSq (fun i => κ (f i)) = vecNormSq f := by
  unfold vecNormSq; simp_rw [iso]

include inv

lemma map_mulVec_sq (A : Matrix ι ι ℂ) (f : ι → ℂ) :
    vecNormSq (A.map κ *ᵥ f) = vecNormSq (A *ᵥ fun i => κ (f i)) := by
  rw [← vecNormSq_map iso (A *ᵥ fun i => κ (f i))]
  congr 1
  funext i
  simp only [Matrix.mulVec, dotProduct, map_sum, map_mul, inv, Matrix.map_apply]

lemma opNormLe_map {A : Matrix ι ι ℂ} {C : ℝ} (hA : OpNormLe A C) : OpNormLe (A.map κ) C := by
  rw [Traces.opNormLe_iff_sq _ hA.1]
  intro f
  rw [map_mulVec_sq iso inv]
  refine ((Traces.opNormLe_iff_sq _ hA.1).1 hA _).trans_eq ?_
  rw [vecNormSq_map iso]

end Helpers

section Cut

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Restriction of a kernel to the indices outside `W`. -/
def cut (W : Finset ι) (A : Matrix ι ι ℂ) : Matrix ι ι ℂ := fun i l => if i ∈ W ∨ l ∈ W then 0 else A i l

lemma cut_mulVec_sq (W : Finset ι) (A : Matrix ι ι ℂ) (f : ι → ℂ) :
    vecNormSq (cut W A *ᵥ f) ≤ vecNormSq (A *ᵥ fun l => if l ∈ W then 0 else f l) := by
  refine Finset.sum_le_sum fun i _ => ?_
  by_cases hi : i ∈ W
  · have h0 : (cut W A *ᵥ f) i = 0 := by
      simp only [Matrix.mulVec, dotProduct, cut, hi, true_or, ↓reduceIte, zero_mul, Finset.sum_const_zero]
    rw [h0, norm_zero, zero_pow two_ne_zero]; exact sq_nonneg _
  · refine le_of_eq ?_
    congr 2
    simp only [Matrix.mulVec, dotProduct, cut, hi, false_or]
    refine Finset.sum_congr rfl fun l _ => ?_
    split_ifs <;> simp

lemma cut_vec_le (W : Finset ι) (f : ι → ℂ) :
    vecNormSq (fun l => if l ∈ W then 0 else f l) ≤ vecNormSq f := by
  refine Finset.sum_le_sum fun l _ => ?_
  dsimp only
  split_ifs
  · rw [norm_zero, zero_pow two_ne_zero]; exact sq_nonneg _
  · exact le_rfl

lemma opNormLe_cut (W : Finset ι) {A : Matrix ι ι ℂ} {C : ℝ} (hA : OpNormLe A C) : OpNormLe (cut W A) C := by
  rw [Traces.opNormLe_iff_sq _ hA.1]
  intro f
  exact (cut_mulVec_sq W A f).trans (((Traces.opNormLe_iff_sq _ hA.1).1 hA _).trans
    (mul_le_mul_of_nonneg_left (cut_vec_le W f) (sq_nonneg _)))

lemma cut_transpose (W : Finset ι) (A : Matrix ι ι ℂ) : (cut W A)ᵀ = cut W Aᵀ := by
  ext i l
  simp only [Matrix.transpose_apply, cut, or_comm]

end Cut

/-! ## The data of one slot -/

/-- One slot seen from its prestate: the pivot runs through `X`, the outcomes have the weights `wt`. -/
structure StepData (ι Ω U : Type*) where
  X : Finset Ω
  /-- pairs of displacements of a cascade -/
  Q : Finset (Ω × Ω)
  wt : U → ℝ
  c : Ω → U → Ω × Ω → ℂ
  θ : Ω → ℂ
  /-- lost indices -/
  W : Ω → U → Finset ι
  /-- indices which may be lost -/
  Wm : Ω → Finset ι

namespace StepData

variable {ι Ω U : Type*} [Fintype ι] [DecidableEq ι] [Fintype Ω] [DecidableEq Ω] [AddCommGroup Ω] [Fintype U]
variable (D : StepData ι Ω U) (κ : ℂ →+* ℂ) (P : Matrix ι Ω ℂ) (H : Matrix ι ι ℂ)

/-- Coefficient of a quadratic term. The pivot term is counted with the pair `(0, 0)`. -/
def gq (x : Ω) (u : U) (p r : Ω × Ω) : ℂ := D.c x u p * κ (D.c x u r) - if p = 0 ∧ r = 0 then D.θ x else 0

/-- Linear kernel at the pivot `x`. -/
def kl (p : Ω × Ω) (x : Ω) : Matrix ι ι ℂ := lin κ P H (x + p.1) (x + p.2)

/-- Quadratic kernel at the pivot `x`. -/
def kq (p r : Ω × Ω) (x : Ω) : Matrix ι ι ℂ := quad κ P (x + p.1) (x + r.1) (x + p.2) (x + r.2)

/-- The record before restriction. -/
def full (x : Ω) (u : U) : Matrix ι ι ℂ :=
  -(∑ p ∈ D.Q, D.c x u p • kl κ P H p x) - (∑ p ∈ D.Q, D.c x u p • kl κ P H p x).map κ +
    ∑ p ∈ D.Q, ∑ r ∈ D.Q, D.gq κ x u p r • kq κ P p r x

/-- The record of the slot. -/
def record (x : Ω) (u : U) : Matrix ι ι ℂ := cut (D.W x u) (D.full κ P H x u)

/-- **The exact identity of the record.** `H'` is the kernel after the update. -/
theorem record_eq (inv : ∀ z, κ (κ z) = z) (h0 : (0 : Ω × Ω) ∈ D.Q) (x : Ω) (u : U) {H' : Matrix ι ι ℂ} {i l : ι}
    (hH : H' i l = H i l - ∑ p ∈ D.Q, D.c x u p * (P i (x + p.1) * P l (x + p.2))) :
    H' i l * κ (H' i l) = H i l * κ (H i l) +
      (P i x * κ (P i x)) * D.θ x * (P l x * κ (P l x)) + D.full κ P H x u i l := by
  set S := ∑ p ∈ D.Q, D.c x u p * (P i (x + p.1) * P l (x + p.2)) with hS
  have h1 : (∑ p ∈ D.Q, D.c x u p • kl κ P H p x) i l = S * κ (H i l) := by
    rw [Matrix.sum_apply, hS, Finset.sum_mul]
    refine Finset.sum_congr rfl fun p _ => ?_
    simp only [Matrix.smul_apply, smul_eq_mul, kl, lin]; ring
  have h2 : (∑ p ∈ D.Q, ∑ r ∈ D.Q, D.gq κ x u p r • kq κ P p r x) i l =
      S * κ S - (P i x * κ (P i x)) * D.θ x * (P l x * κ (P l x)) := by
    have h3 : ∀ p r, (D.gq κ x u p r • kq κ P p r x) i l =
        D.c x u p * (P i (x + p.1) * P l (x + p.2)) * κ (D.c x u r * (P i (x + r.1) * P l (x + r.2))) -
          if p = 0 then if r = 0 then (P i x * κ (P i x)) * D.θ x * (P l x * κ (P l x)) else 0 else 0 := by
      intro p r
      simp only [Matrix.smul_apply, smul_eq_mul, kq, quad, gq, map_mul]
      by_cases hp : p = 0
      · by_cases hr : r = 0
        · subst hp hr; simp only [and_self, ↓reduceIte, Prod.fst_zero, Prod.snd_zero, add_zero]; ring
        · simp only [hp, hr, and_false, ↓reduceIte]; ring
      · simp only [hp, false_and, ↓reduceIte]; ring
    simp only [Matrix.sum_apply]
    simp_rw [h3, Finset.sum_sub_distrib]
    congr 1
    · rw [hS, map_sum, Finset.sum_mul_sum]
    · rw [Finset.sum_eq_single_of_mem 0 h0 (fun p _ hp => by simp [hp])]
      rw [Finset.sum_eq_single_of_mem 0 h0 (fun p _ hp => by simp [hp])]
      simp
  unfold full
  rw [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.map_apply, h2, h1, hH]
  simp only [map_sub, map_mul, inv]
  ring

/-! ### The hypotheses on the coefficients -/

/-- Bounds of the coefficients. `κ₀` maximum, `S` second moments, `ϑ` pivot weight, `n` number of lost indices per
pivot and of pivots per lost index, `e₁`, `e₂` the means. -/
structure Ok (κ₀ S ϑ : ℝ) (n : ℕ) (e₁ : Ω × Ω → ℝ) (e₂ : Ω × Ω → Ω × Ω → ℝ) : Prop where
  wt0 : ∀ u, 0 ≤ D.wt u
  wt1 : ∑ u, D.wt u = 1
  max0 : 0 ≤ κ₀
  S1 : 1 ≤ S
  θ0 : 0 ≤ ϑ
  cmax : ∀ x ∈ D.X, ∀ u, ∀ p ∈ D.Q, ‖D.c x u p‖ ≤ κ₀
  c2 : ∀ x ∈ D.X, ∀ p ∈ D.Q, ∑ u, D.wt u * ‖D.c x u p‖ ^ 2 ≤ S
  θb : ∀ x ∈ D.X, ‖D.θ x‖ ≤ ϑ
  mean1 : ∀ x ∈ D.X, ∀ p ∈ D.Q, ‖∑ u, (D.wt u : ℂ) * D.c x u p‖ ≤ e₁ p
  mean2 : ∀ x ∈ D.X, ∀ p ∈ D.Q, ∀ r ∈ D.Q, ‖∑ u, (D.wt u : ℂ) * D.gq κ x u p r‖ ≤ e₂ p r
  e1 : ∀ p, 0 ≤ e₁ p
  e2 : ∀ p r, 0 ≤ e₂ p r
  lost : ∀ x ∈ D.X, ∀ u, D.W x u ⊆ D.Wm x
  lost_card : ∀ x ∈ D.X, (D.Wm x).card ≤ n
  lost_mult : ∀ l, (D.X.filter fun x => l ∈ D.Wm x).card ≤ n

variable {D κ P H}
variable {a R V β O κ₀ S ϑ : ℝ} {n : ℕ} {e₁ : Ω × Ω → ℝ} {e₂ : Ω × Ω → Ω × Ω → ℝ}

lemma gq_norm (hO : D.Ok κ κ₀ S ϑ n e₁ e₂) (iso : ∀ z, ‖κ z‖ = ‖z‖) {x : Ω} (hx : x ∈ D.X) (u : U)
    (p r : Ω × Ω) : ‖D.gq κ x u p r‖ ≤ ‖D.c x u p‖ * ‖D.c x u r‖ + ϑ := by
  unfold gq
  refine (norm_sub_le _ _).trans (add_le_add (by rw [norm_mul, iso]) ?_)
  split_ifs
  · exact hO.θb x hx
  · rw [norm_zero]; exact hO.θ0

/-- The bound of the maximum. -/
def maxBd (N : ℕ) (a V β κ₀ ϑ : ℝ) : ℝ := 2 * (N * (κ₀ * (β * a))) + N * (N * ((κ₀ * κ₀ + ϑ) * V))

theorem full_norm (hC : ∀ p x, OpNormLe (kl κ P H p x) (β * a)) (hC' : ∀ p r x, OpNormLe (kq κ P p r x) V)
    (iso : ∀ z, ‖κ z‖ = ‖z‖) (inv : ∀ z, κ (κ z) = z)
    (hO : D.Ok κ κ₀ S ϑ n e₁ e₂) {x : Ω} (hx : x ∈ D.X) (u : U) :
    OpNormLe (D.full κ P H x u) (maxBd D.Q.card a V β κ₀ ϑ) := by
  have h1 : OpNormLe (∑ p ∈ D.Q, D.c x u p • kl κ P H p x) (D.Q.card * (κ₀ * (β * a))) := by
    have := opNormLe_sum' D.Q (fun p => D.c x u p • kl κ P H p x) (fun _ => κ₀ * (β * a)) fun p hp =>
      Traces.opNormLe_mono (Traces.opNormLe_smul _ (hC p x))
        (mul_le_mul_of_nonneg_right (hO.cmax x hx u p hp) (hC p x).1)
    simpa using this
  have h2 : OpNormLe (∑ p ∈ D.Q, ∑ r ∈ D.Q, D.gq κ x u p r • kq κ P p r x)
      (D.Q.card * (D.Q.card * ((κ₀ * κ₀ + ϑ) * V))) := by
    have := opNormLe_sum' D.Q (fun p => ∑ r ∈ D.Q, D.gq κ x u p r • kq κ P p r x)
      (fun _ => ∑ _r ∈ D.Q, (κ₀ * κ₀ + ϑ) * V) fun p hp => opNormLe_sum' D.Q _ _ fun r hr =>
        Traces.opNormLe_mono (Traces.opNormLe_smul _ (hC' p r x)) (mul_le_mul_of_nonneg_right
          ((gq_norm hO iso hx u p r).trans (add_le_add_left (mul_le_mul (hO.cmax x hx u p hp)
            (hO.cmax x hx u r hr) (norm_nonneg _) hO.max0) _)) (hC' p r x).1)
    simpa using this
  have h3 := Traces.opNormLe_add (Traces.opNormLe_sub (Traces.opNormLe_neg h1) (opNormLe_map iso inv h1)) h2
  refine Traces.opNormLe_mono h3 (le_of_eq ?_)
  unfold maxBd; ring

/-- Average of squares over the outcomes and the pivots, for one family of kernels. -/
lemma avg_sq (g : Ω → U → ℂ) (T : Ω → Matrix ι ι ℂ) (f : ι → ℂ) {G K : ℝ} (hG0 : 0 ≤ G)
    (hg : ∀ x ∈ D.X, ∑ u, D.wt u * ‖g x u‖ ^ 2 ≤ G) (hT : ∑ x, vecNormSq (T x *ᵥ f) ≤ K) :
    ∑ x ∈ D.X, ∑ u, D.wt u * vecNormSq (g x u • (T x *ᵥ f)) ≤ G * K := by
  calc _ = ∑ x ∈ D.X, (∑ u, D.wt u * ‖g x u‖ ^ 2) * vecNormSq (T x *ᵥ f) := by
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [Traces.vecNormSq_smul]; ring
    _ ≤ ∑ x ∈ D.X, G * vecNormSq (T x *ᵥ f) := Finset.sum_le_sum fun x hx =>
        mul_le_mul_of_nonneg_right (hg x hx) (Traces.vecNormSq_nonneg _)
    _ ≤ ∑ x, G * vecNormSq (T x *ᵥ f) := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        fun x _ _ => mul_nonneg hG0 (Traces.vecNormSq_nonneg _)
    _ ≤ G * K := by rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left hT hG0

variable (h : Caps κ P H a R V β O)
include h

/-- **Maximum of a record.** -/
theorem record_norm (hO : D.Ok κ κ₀ S ϑ n e₁ e₂) {x : Ω} (hx : x ∈ D.X) (u : U) :
    OpNormLe (D.record κ P H x u) (maxBd D.Q.card a V β κ₀ ϑ) :=
  opNormLe_cut _ (full_norm (fun _ _ => h.lin_norm _ _) (fun _ _ _ => h.quad_norm _ _ _ _) h.iso h.inv hO hx u)

/-! ### Sum of squares -/

/-- The bound of the square sum before restriction. -/
def sqBd (N : ℕ) (R V β κ₀ S ϑ : ℝ) : ℝ :=
  8 * (N * (N * (S * (β ^ 2 * R)))) + 2 * (N * (N * (N * (N * ((2 * κ₀ ^ 2 * S + 2 * ϑ ^ 2) * (V * R ^ 2))))))

theorem full_sq (hO : D.Ok κ κ₀ S ϑ n e₁ e₂) (f : ι → ℂ) :
    ∑ x ∈ D.X, ∑ u, D.wt u * vecNormSq (D.full κ P H x u *ᵥ f) ≤
      sqBd D.Q.card R V β κ₀ S ϑ * vecNormSq f := by
  have hS0 : 0 ≤ S := zero_le_one.trans hO.S1
  set N : ℝ := ((D.Q.card : ℕ) : ℝ) with hN
  have hN0 : 0 ≤ N := Nat.cast_nonneg _
  -- one application
  have hone : ∀ x u, vecNormSq (D.full κ P H x u *ᵥ f) ≤
      4 * (N * ∑ p ∈ D.Q, vecNormSq (D.c x u p • (kl κ P H p x *ᵥ f))) +
      4 * (N * ∑ p ∈ D.Q, vecNormSq (D.c x u p • (kl κ P H p x *ᵥ fun i => κ (f i)))) +
      2 * (N * ∑ p ∈ D.Q, (N * ∑ r ∈ D.Q, vecNormSq (D.gq κ x u p r • (kq κ P p r x *ᵥ f)))) := by
    intro x u
    unfold full
    rw [Matrix.add_mulVec, sub_eq_add_neg, Matrix.add_mulVec]
    have h1 := vecNormSq_add_le ((-(∑ p ∈ D.Q, D.c x u p • kl κ P H p x)) *ᵥ f +
      (-(∑ p ∈ D.Q, D.c x u p • kl κ P H p x).map κ) *ᵥ f)
      ((∑ p ∈ D.Q, ∑ r ∈ D.Q, D.gq κ x u p r • kq κ P p r x) *ᵥ f)
    have h2 := vecNormSq_add_le ((-(∑ p ∈ D.Q, D.c x u p • kl κ P H p x)) *ᵥ f)
      ((-(∑ p ∈ D.Q, D.c x u p • kl κ P H p x).map κ) *ᵥ f)
    have hneg : ∀ A : Matrix ι ι ℂ, vecNormSq ((-A) *ᵥ f) = vecNormSq (A *ᵥ f) := fun A => by
      rw [Matrix.neg_mulVec]; unfold vecNormSq; simp_rw [Pi.neg_apply, norm_neg]
    rw [hneg, hneg, map_mulVec_sq h.iso h.inv] at h2
    have hl : ∀ f : ι → ℂ, vecNormSq ((∑ p ∈ D.Q, D.c x u p • kl κ P H p x) *ᵥ f) ≤
        N * ∑ p ∈ D.Q, vecNormSq (D.c x u p • (kl κ P H p x *ᵥ f)) := fun f => by
      rw [sum_smul_mulVec]; exact vecNormSq_sum_le _ _
    have hq : vecNormSq ((∑ p ∈ D.Q, ∑ r ∈ D.Q, D.gq κ x u p r • kq κ P p r x) *ᵥ f) ≤
        N * ∑ p ∈ D.Q, (N * ∑ r ∈ D.Q, vecNormSq (D.gq κ x u p r • (kq κ P p r x *ᵥ f))) := by
      rw [Matrix.sum_mulVec]
      refine (vecNormSq_sum_le _ _).trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun p _ => ?_) hN0)
      rw [sum_smul_mulVec]; exact vecNormSq_sum_le _ _
    linarith [hl f, hl fun i => κ (f i)]
  have hL : ∀ f : ι → ℂ, ∀ p ∈ D.Q, ∑ x ∈ D.X, ∑ u, D.wt u * vecNormSq (D.c x u p • (kl κ P H p x *ᵥ f)) ≤
      S * (β ^ 2 * R * vecNormSq f) := fun f p hp =>
    avg_sq (fun x u => D.c x u p) (kl κ P H p) f hS0 (fun x hx => hO.c2 x hx p hp)
      (h.lin_sq (Equiv.addRight p.1) (Equiv.addRight p.2) f)
  have hG0 : 0 ≤ 2 * κ₀ ^ 2 * S + 2 * ϑ ^ 2 := by positivity
  have hq2 : ∀ x ∈ D.X, ∀ p ∈ D.Q, ∀ r ∈ D.Q, ∑ u, D.wt u * ‖D.gq κ x u p r‖ ^ 2 ≤
      2 * κ₀ ^ 2 * S + 2 * ϑ ^ 2 := by
    intro x hx p hp r hr
    calc _ ≤ ∑ u, (2 * κ₀ ^ 2 * (D.wt u * ‖D.c x u r‖ ^ 2) + 2 * ϑ ^ 2 * D.wt u) := by
          refine Finset.sum_le_sum fun u _ => ?_
          have h1 := pow_le_pow_left₀ (norm_nonneg _) (gq_norm hO h.iso hx u p r) 2
          have h2 : (‖D.c x u p‖ * ‖D.c x u r‖) ^ 2 ≤ κ₀ ^ 2 * ‖D.c x u r‖ ^ 2 := by
            rw [mul_pow]
            exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hO.cmax x hx u p hp) 2)
              (sq_nonneg _)
          have h3 : ‖D.gq κ x u p r‖ ^ 2 ≤ 2 * (κ₀ ^ 2 * ‖D.c x u r‖ ^ 2) + 2 * ϑ ^ 2 := by
            nlinarith [sq_nonneg (‖D.c x u p‖ * ‖D.c x u r‖ - ϑ)]
          have := mul_le_mul_of_nonneg_left h3 (hO.wt0 u)
          linarith
      _ ≤ _ := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hO.wt1, mul_one]
          have := mul_le_mul_of_nonneg_left (hO.c2 x hx r hr) (show 0 ≤ 2 * κ₀ ^ 2 by positivity)
          linarith
  have hQ : ∀ p ∈ D.Q, ∀ r ∈ D.Q, ∑ x ∈ D.X, ∑ u, D.wt u * vecNormSq (D.gq κ x u p r • (kq κ P p r x *ᵥ f)) ≤
      (2 * κ₀ ^ 2 * S + 2 * ϑ ^ 2) * (V * R ^ 2 * vecNormSq f) := fun p hp r hr =>
    avg_sq (fun x u => D.gq κ x u p r) (kq κ P p r) f hG0 (fun x hx => hq2 x hx p hp r hr)
      (h.quad_sq (Equiv.addRight p.1) (Equiv.addRight r.1) (Equiv.addRight p.2) (Equiv.addRight r.2) f)
  -- exchange of the sums
  have hex : ∀ F : Ω × Ω → Ω → U → ℝ, ∑ x ∈ D.X, ∑ u, D.wt u * ∑ p ∈ D.Q, F p x u =
      ∑ p ∈ D.Q, ∑ x ∈ D.X, ∑ u, D.wt u * F p x u := fun F => by
    symm
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun u _ => (Finset.mul_sum _ _ _).symm
  have hA : ∀ f : ι → ℂ, ∑ x ∈ D.X, ∑ u, D.wt u * ∑ p ∈ D.Q, vecNormSq (D.c x u p • (kl κ P H p x *ᵥ f)) ≤
      N * (S * (β ^ 2 * R * vecNormSq f)) := fun f => by
    rw [hex]
    refine (Finset.sum_le_sum (hL f)).trans_eq ?_
    rw [Finset.sum_const, nsmul_eq_mul]
  have hB : ∑ x ∈ D.X, ∑ u, D.wt u * ∑ p ∈ D.Q, (N * ∑ r ∈ D.Q,
      vecNormSq (D.gq κ x u p r • (kq κ P p r x *ᵥ f))) ≤
      N * (N * (N * ((2 * κ₀ ^ 2 * S + 2 * ϑ ^ 2) * (V * R ^ 2 * vecNormSq f)))) := by
    rw [hex]
    refine (Finset.sum_le_sum (g := fun _ => N * (N * ((2 * κ₀ ^ 2 * S + 2 * ϑ ^ 2) * (V * R ^ 2 * vecNormSq f))))
      fun p hp => ?_).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul])
    have h1 : ∑ x ∈ D.X, ∑ u, D.wt u * (N * ∑ r ∈ D.Q, vecNormSq (D.gq κ x u p r • (kq κ P p r x *ᵥ f))) =
        N * ∑ r ∈ D.Q, ∑ x ∈ D.X, ∑ u, D.wt u * vecNormSq (D.gq κ x u p r • (kq κ P p r x *ᵥ f)) := by
      rw [← hex, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun u _ => by ring
    rw [h1]
    refine mul_le_mul_of_nonneg_left ?_ hN0
    refine (Finset.sum_le_sum (hQ p hp)).trans_eq ?_
    rw [Finset.sum_const, nsmul_eq_mul]
  have hA1 := hA f
  have hA2 := hA fun i => κ (f i)
  rw [vecNormSq_map h.iso] at hA2
  calc _ ≤ ∑ x ∈ D.X, ∑ u, D.wt u * (4 * (N * ∑ p ∈ D.Q, vecNormSq (D.c x u p • (kl κ P H p x *ᵥ f))) +
      4 * (N * ∑ p ∈ D.Q, vecNormSq (D.c x u p • (kl κ P H p x *ᵥ fun i => κ (f i)))) +
      2 * (N * ∑ p ∈ D.Q, (N * ∑ r ∈ D.Q, vecNormSq (D.gq κ x u p r • (kq κ P p r x *ᵥ f))))) :=
        Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun u _ =>
          mul_le_mul_of_nonneg_left (hone x u) (hO.wt0 u)
    _ = 4 * N * (∑ x ∈ D.X, ∑ u, D.wt u * ∑ p ∈ D.Q, vecNormSq (D.c x u p • (kl κ P H p x *ᵥ f))) +
        4 * N * (∑ x ∈ D.X, ∑ u, D.wt u * ∑ p ∈ D.Q,
          vecNormSq (D.c x u p • (kl κ P H p x *ᵥ fun i => κ (f i)))) +
        2 * N * (∑ x ∈ D.X, ∑ u, D.wt u * ∑ p ∈ D.Q, (N * ∑ r ∈ D.Q,
          vecNormSq (D.gq κ x u p r • (kq κ P p r x *ᵥ f)))) := by
        simp_rw [Finset.mul_sum (s := D.X), Finset.mul_sum (s := (Finset.univ : Finset U)),
          ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun u _ => ?_
        ring
    _ ≤ _ := by
        have k1 := mul_le_mul_of_nonneg_left hA1 (show 0 ≤ 4 * N by positivity)
        have k2 := mul_le_mul_of_nonneg_left hA2 (show 0 ≤ 4 * N by positivity)
        have k3 := mul_le_mul_of_nonneg_left hB (show 0 ≤ 2 * N by positivity)
        refine (add_le_add (add_le_add k1 k2) k3).trans_eq ?_
        unfold sqBd; ring

/-- **Sum of squares of the records over the pivot.** -/
theorem record_sq (hO : D.Ok κ κ₀ S ϑ n e₁ e₂) (f : ι → ℂ) :
    ∑ x ∈ D.X, ∑ u, D.wt u * vecNormSq (D.record κ P H x u *ᵥ f) ≤
      (2 * sqBd D.Q.card R V β κ₀ S ϑ + 2 * (maxBd D.Q.card a V β κ₀ ϑ ^ 2 * n)) * vecNormSq f := by
  set b := maxBd D.Q.card a V β κ₀ ϑ with hb
  have hone : ∀ x ∈ D.X, ∀ u, vecNormSq (D.record κ P H x u *ᵥ f) ≤
      2 * vecNormSq (D.full κ P H x u *ᵥ f) + 2 * (b ^ 2 * ∑ l, if l ∈ D.Wm x then ‖f l‖ ^ 2 else 0) := by
    intro x hx u
    refine (cut_mulVec_sq _ _ f).trans ?_
    have hf : (fun l => if l ∈ D.W x u then 0 else f l) = f + fun l => if l ∈ D.W x u then -f l else 0 := by
      funext l; rw [Pi.add_apply]; split_ifs <;> simp
    rw [hf, Matrix.mulVec_add]
    refine (vecNormSq_add_le _ _).trans (add_le_add_right (mul_le_mul_of_nonneg_left ?_ zero_le_two) _)
    have hn := full_norm (fun _ _ => h.lin_norm _ _) (fun _ _ _ => h.quad_norm _ _ _ _) h.iso h.inv hO hx u
    refine ((Traces.opNormLe_iff_sq _ hn.1).1 hn _).trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
    refine Finset.sum_le_sum fun l _ => ?_
    dsimp only
    by_cases hl : l ∈ D.W x u
    · rw [ite_eq_left hl, ite_eq_left (hO.lost x hx u hl), norm_neg]
    · rw [ite_eq_right hl, norm_zero, zero_pow two_ne_zero]; split_ifs
      · exact sq_nonneg _
      · exact le_rfl
  have hsum : ∑ x ∈ D.X, ∑ l, (if l ∈ D.Wm x then ‖f l‖ ^ 2 else 0) ≤ n * vecNormSq f := by
    rw [Finset.sum_comm]
    unfold vecNormSq
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun l _ => ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hO.lost_mult l) (sq_nonneg _)
  calc _ ≤ ∑ x ∈ D.X, ∑ u, D.wt u * (2 * vecNormSq (D.full κ P H x u *ᵥ f) +
        2 * (b ^ 2 * ∑ l, if l ∈ D.Wm x then ‖f l‖ ^ 2 else 0)) := Finset.sum_le_sum fun x hx =>
          Finset.sum_le_sum fun u _ => mul_le_mul_of_nonneg_left (hone x hx u) (hO.wt0 u)
    _ = 2 * (∑ x ∈ D.X, ∑ u, D.wt u * vecNormSq (D.full κ P H x u *ᵥ f)) +
        2 * b ^ 2 * ∑ x ∈ D.X, ∑ l, (if l ∈ D.Wm x then ‖f l‖ ^ 2 else 0) := by
        rw [Finset.mul_sum (s := D.X), Finset.mul_sum (s := D.X), ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun x _ => ?_
        simp_rw [mul_add]
        rw [Finset.sum_add_distrib, ← Finset.sum_mul, hO.wt1, one_mul, ← mul_assoc]
        congr 1
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun u _ => by ring
    _ ≤ _ := by
        have k1 := mul_le_mul_of_nonneg_left (full_sq h hO f) (zero_le_two (α := ℝ))
        have k2 := mul_le_mul_of_nonneg_left hsum (show 0 ≤ 2 * b ^ 2 by positivity)
        refine (add_le_add k1 k2).trans_eq ?_
        ring

/-! ### The adjoint -/

/-- The data of the transposed records. -/
def swap (D : StepData ι Ω U) : StepData ι Ω U where
  X := D.X
  Q := D.Q.map ⟨Prod.swap, Prod.swap_injective⟩
  wt := D.wt
  c := fun x u p => D.c x u p.swap
  θ := D.θ
  W := D.W
  Wm := D.Wm

omit h in
lemma swap_eq_zero (p : Ω × Ω) : p.swap = 0 ↔ p = 0 := by
  constructor
  · intro h; exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
  · rintro rfl; rfl

omit h in
lemma swap_gq (x : Ω) (u : U) (p r : Ω × Ω) : D.swap.gq κ x u p.swap r.swap = D.gq κ x u p r := by
  unfold gq swap
  simp only [Prod.swap_swap, swap_eq_zero]

omit h in
lemma swap_mem {p : Ω × Ω} (hp : p ∈ D.swap.Q) : p.swap ∈ D.Q := by
  obtain ⟨r, hr, rfl⟩ := Finset.mem_map.1 hp
  simpa using hr

omit h in
lemma swap_ok (hO : D.Ok κ κ₀ S ϑ n e₁ e₂) :
    D.swap.Ok κ κ₀ S ϑ n (fun p => e₁ p.swap) (fun p r => e₂ p.swap r.swap) where
  wt0 := hO.wt0
  wt1 := hO.wt1
  max0 := hO.max0
  S1 := hO.S1
  θ0 := hO.θ0
  cmax := fun x hx u p hp => hO.cmax x hx u _ (swap_mem hp)
  c2 := fun x hx p hp => hO.c2 x hx _ (swap_mem hp)
  θb := hO.θb
  mean1 := fun x hx p hp => hO.mean1 x hx _ (swap_mem hp)
  mean2 := fun x hx p hp r hr => by
    have h1 := hO.mean2 x hx _ (swap_mem hp) _ (swap_mem hr)
    have h2 : ∀ u, D.gq κ x u p.swap r.swap = D.swap.gq κ x u p r := fun u => by
      rw [← swap_gq, Prod.swap_swap, Prod.swap_swap]
    simp_rw [h2] at h1
    exact h1
  e1 := fun p => hO.e1 _
  e2 := fun p r => hO.e2 _ _
  lost := hO.lost
  lost_card := hO.lost_card
  lost_mult := hO.lost_mult

lemma kl_transpose (p : Ω × Ω) (x : Ω) : (kl κ P H p x)ᵀ = kl κ P H p.swap x := by
  ext i l
  simp only [Matrix.transpose_apply, kl, lin, Prod.fst_swap, Prod.snd_swap]
  rw [h.symm l i]; ring

omit h in
lemma kq_transpose (p r : Ω × Ω) (x : Ω) : (kq κ P p r x)ᵀ = kq κ P p.swap r.swap x := by
  ext i l
  simp only [Matrix.transpose_apply, kq, quad, Prod.fst_swap, Prod.snd_swap]
  ring

lemma full_transpose (x : Ω) (u : U) : (D.full κ P H x u)ᵀ = D.swap.full κ P H x u := by
  unfold full
  have h1 : (∑ p ∈ D.Q, D.c x u p • kl κ P H p x)ᵀ = ∑ p ∈ D.swap.Q, D.swap.c x u p • kl κ P H p x := by
    rw [Matrix.transpose_sum]
    simp only [swap, Finset.sum_map, Function.Embedding.coeFn_mk, Prod.swap_swap]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Matrix.transpose_smul, kl_transpose h]
  have h2 : (∑ p ∈ D.Q, ∑ r ∈ D.Q, D.gq κ x u p r • kq κ P p r x)ᵀ =
      ∑ p ∈ D.swap.Q, ∑ r ∈ D.swap.Q, D.swap.gq κ x u p r • kq κ P p r x := by
    rw [Matrix.transpose_sum]
    simp_rw [show D.swap.Q = D.Q.map ⟨Prod.swap, Prod.swap_injective⟩ from rfl, Finset.sum_map,
      Function.Embedding.coeFn_mk, swap_gq]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Matrix.transpose_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Matrix.transpose_smul, kq_transpose]
  rw [Matrix.transpose_add, Matrix.transpose_sub, Matrix.transpose_neg, ← Matrix.transpose_map, h1, h2]

lemma record_transpose (x : Ω) (u : U) : (D.record κ P H x u)ᵀ = D.swap.record κ P H x u := by
  unfold record
  rw [cut_transpose, full_transpose h]; rfl

/-- **Sum of squares of the adjoint records over the pivot.** -/
theorem record_sq_adj (hO : D.Ok κ κ₀ S ϑ n e₁ e₂) (f : ι → ℂ) :
    ∑ x ∈ D.X, ∑ u, D.wt u * vecNormSq ((D.record κ P H x u)ᴴ *ᵥ f) ≤
      (2 * sqBd D.Q.card R V β κ₀ S ϑ + 2 * (maxBd D.Q.card a V β κ₀ ϑ ^ 2 * n)) * vecNormSq f := by
  have h1 := record_sq h (swap_ok hO) (HeatScores.vecConj f)
  have hc : D.swap.Q.card = D.Q.card := Finset.card_map _
  rw [HeatScores.vecNormSq_vecConj, hc] at h1
  refine (le_of_eq ?_).trans h1
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun u _ => ?_
  congr 1
  have h2 : (D.record κ P H x u)ᴴ = HeatScores.matConj (D.swap.record κ P H x u) := by
    rw [← record_transpose h]; ext i l; rfl
  have h3 : (D.record κ P H x u)ᴴ *ᵥ f =
      HeatScores.vecConj (D.swap.record κ P H x u *ᵥ HeatScores.vecConj f) := by
    rw [h2, ← HeatScores.matConj_mulVec, HeatScores.vecConj_vecConj]
  rw [h3, HeatScores.vecNormSq_vecConj]

/-! ### Mean -/

/-- Weighted sum of restricted kernels. -/
def EE (D : StepData ι Ω U) (g : Ω → U → ℂ) (T : Ω → Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  ∑ x ∈ D.X, ∑ u, ((D.wt u : ℂ) * g x u) • cut (D.W x u) (T x)

omit h in
/-- The mean without restriction plus the defect of the restriction. `B` bounds the rows and columns of the defect. -/
lemma EE_norm (hO : D.Ok κ κ₀ S ϑ n e₁ e₂) (g : Ω → U → ℂ) (T : Ω → Matrix ι ι ℂ) {e s B : ℝ}
    (hs : 0 ≤ s) (hB : 0 ≤ B)
    (hm : OpNormLe (∑ x, (if x ∈ D.X then ∑ u, (D.wt u : ℂ) * g x u else 0) • T x) e)
    (ha : ∀ x ∈ D.X, ∑ u, D.wt u * ‖g x u‖ ≤ s)
    (hr : ∀ i, ∑ l, ∑ x ∈ D.X, (if i ∈ D.Wm x ∨ l ∈ D.Wm x then ‖T x i l‖ else 0) ≤ B)
    (hc : ∀ l, ∑ i, ∑ x ∈ D.X, (if i ∈ D.Wm x ∨ l ∈ D.Wm x then ‖T x i l‖ else 0) ≤ B) :
    OpNormLe (D.EE g T) (e + s * B) := by
  set F : Matrix ι ι ℂ := fun i l => ∑ x ∈ D.X, ∑ u, ((D.wt u : ℂ) * g x u) *
    (if i ∈ D.W x u ∨ l ∈ D.W x u then T x i l else 0) with hF
  have hdec : D.EE g T = (∑ x, (if x ∈ D.X then ∑ u, (D.wt u : ℂ) * g x u else 0) • T x) - F := by
    ext i l
    have hE : D.EE g T i l = ∑ x ∈ D.X, ∑ u, ((D.wt u : ℂ) * g x u) *
        (if i ∈ D.W x u ∨ l ∈ D.W x u then 0 else T x i l) := by
      simp only [EE, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, cut]
    have hS : (∑ x, (if x ∈ D.X then ∑ u, (D.wt u : ℂ) * g x u else 0) • T x) i l =
        ∑ x ∈ D.X, (∑ u, (D.wt u : ℂ) * g x u) * T x i l := by
      rw [Matrix.sum_apply]
      simp only [Matrix.smul_apply, smul_eq_mul, ite_mul, zero_mul]
      rw [Finset.sum_ite_mem, Finset.univ_inter]
    rw [Matrix.sub_apply, hE, hS]
    change _ = _ - ∑ x ∈ D.X, ∑ u, ((D.wt u : ℂ) * g x u) *
      (if i ∈ D.W x u ∨ l ∈ D.W x u then T x i l else 0)
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun u _ => ?_
    split_ifs <;> ring
  have hent : ∀ i l, ‖F i l‖ ≤ s * ∑ x ∈ D.X, (if i ∈ D.Wm x ∨ l ∈ D.Wm x then ‖T x i l‖ else 0) := by
    intro i l
    rw [Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun x hx => ?_)
    have h1 : ∀ u, ‖((D.wt u : ℂ) * g x u) * (if i ∈ D.W x u ∨ l ∈ D.W x u then T x i l else 0)‖ ≤
        (D.wt u * ‖g x u‖) * (if i ∈ D.Wm x ∨ l ∈ D.Wm x then ‖T x i l‖ else 0) := fun u => by
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hO.wt0 u)]
      refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (hO.wt0 u) (norm_nonneg _))
      by_cases hu : i ∈ D.W x u ∨ l ∈ D.W x u
      · rw [ite_eq_left hu, ite_eq_left (hu.imp (fun h => hO.lost x hx u h) fun h => hO.lost x hx u h)]
      · rw [ite_eq_right hu, norm_zero]; split_ifs
        · exact norm_nonneg _
        · exact le_rfl
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun u _ => h1 u).trans ?_)
    rw [← Finset.sum_mul]
    refine mul_le_mul_of_nonneg_right (ha x hx) ?_
    split_ifs
    · exact norm_nonneg _
    · exact le_rfl
  have h0 : 0 ≤ s * B := mul_nonneg hs hB
  have h2 := SweepCommit.schur_test_opNorm F h0 h0
    (fun i => (Finset.sum_le_sum fun l _ => hent i l).trans (by
      rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left (hr i) hs))
    (fun l => (Finset.sum_le_sum fun i _ => hent i l).trans (by
      rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left (hc l) hs))
  rw [Real.sqrt_mul_self h0] at h2
  rw [hdec]
  exact Traces.opNormLe_sub hm h2

omit h in
/-- Splitting of the defect of the restriction. -/
lemma split_or (hO : D.Ok κ κ₀ S ϑ n e₁ e₂) (T : Ω → ι → ℝ) (hT : ∀ x l, 0 ≤ T x l) (i : ι) {B₁ B₂ : ℝ}
    (hB₁ : 0 ≤ B₁) (h1 : ∀ x, ∑ l, T x l ≤ B₁)
    (h2 : ∑ x ∈ D.X, ∑ l, (if l ∈ D.Wm x then T x l else 0) ≤ B₂) :
    ∑ l, ∑ x ∈ D.X, (if i ∈ D.Wm x ∨ l ∈ D.Wm x then T x l else 0) ≤ n * B₁ + B₂ := by
  rw [Finset.sum_comm]
  have h3 : ∀ x ∈ D.X, ∑ l, (if i ∈ D.Wm x ∨ l ∈ D.Wm x then T x l else 0) ≤
      (if i ∈ D.Wm x then B₁ else 0) + ∑ l, (if l ∈ D.Wm x then T x l else 0) := by
    intro x _
    by_cases hi : i ∈ D.Wm x
    · simp only [hi, true_or, ↓reduceIte]
      have : 0 ≤ ∑ l, (if l ∈ D.Wm x then T x l else 0) := Finset.sum_nonneg fun l _ => by
        split_ifs
        · exact hT x l
        · exact le_rfl
      linarith [h1 x]
    · simp only [hi, false_or, ↓reduceIte, zero_add, le_refl]
  refine (Finset.sum_le_sum h3).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  exact add_le_add (mul_le_mul_of_nonneg_right (by exact_mod_cast hO.lost_mult i) hB₁) h2

/-- Defect of a linear term: rows. -/
lemma lin_defect (hO : D.Ok κ κ₀ S ϑ n e₁ e₂) (p : Ω × Ω) (i : ι) :
    ∑ l, ∑ x ∈ D.X, (if i ∈ D.Wm x ∨ l ∈ D.Wm x then ‖kl κ P H p x i l‖ else 0) ≤ 2 * n * (a * R) := by
  have hent : ∀ x l, ‖kl κ P H p x i l‖ = ‖P i (x + p.1)‖ * (‖P l (x + p.2)‖ * ‖H i l‖) := fun x l => by
    simp only [kl, lin, norm_mul, h.iso]; ring
  have h1 := split_or hO (fun x l => ‖kl κ P H p x i l‖) (fun _ _ => norm_nonneg _) i
    (B₁ := a * R) (B₂ := n * (a * R)) (mul_nonneg h.a0 h.R0) (fun x => by
      simp_rw [hent]; rw [← Finset.mul_sum]
      exact mul_le_mul (h.entry _ _) (h.mixed i _) (Finset.sum_nonneg fun _ _ => by positivity) h.a0) ?_
  · refine h1.trans (le_of_eq (by ring))
  calc _ ≤ ∑ x ∈ D.X, ∑ l, a * ((if l ∈ D.Wm x then ‖P i (x + p.1)‖ ^ 2 / 2 else 0) +
          (if l ∈ D.Wm x then ‖H i l‖ ^ 2 / 2 else 0)) := by
        refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun l _ => ?_
        split_ifs
        · rw [hent]
          have h2 : ‖P i (x + p.1)‖ * ‖H i l‖ ≤ ‖P i (x + p.1)‖ ^ 2 / 2 + ‖H i l‖ ^ 2 / 2 := by
            nlinarith [sq_nonneg (‖P i (x + p.1)‖ - ‖H i l‖)]
          calc _ = ‖P l (x + p.2)‖ * (‖P i (x + p.1)‖ * ‖H i l‖) := by ring
            _ ≤ _ := mul_le_mul (h.entry _ _) h2 (by positivity) h.a0
        · simp
    _ = a * (∑ x ∈ D.X, ((D.Wm x).card : ℝ) * (‖P i (x + p.1)‖ ^ 2 / 2) +
          ∑ l, ((D.X.filter fun x => l ∈ D.Wm x).card : ℝ) * (‖H i l‖ ^ 2 / 2)) := by
        simp_rw [← Finset.mul_sum, Finset.sum_add_distrib]
        congr 2
        · refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun l _ => ?_
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    _ ≤ a * (n * (R / 2) + n * (R / 2)) := by
        refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) h.a0
        · calc _ ≤ ∑ x ∈ D.X, (n : ℝ) * (‖P i (x + p.1)‖ ^ 2 / 2) := Finset.sum_le_sum fun x hx =>
                mul_le_mul_of_nonneg_right (by exact_mod_cast hO.lost_card x hx) (by positivity)
            _ ≤ ∑ x, (n : ℝ) * (‖P i (x + p.1)‖ ^ 2 / 2) := Finset.sum_le_sum_of_subset_of_nonneg
                (Finset.subset_univ _) fun _ _ _ => by positivity
            _ = n * ((∑ x, ‖P i (x + p.1)‖ ^ 2) / 2) := by rw [← Finset.mul_sum, Finset.sum_div]
            _ ≤ _ := by
                refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right ?_ zero_le_two) (Nat.cast_nonneg _)
                exact (Equiv.sum_comp (Equiv.addRight p.1) (fun y => ‖P i y‖ ^ 2)).trans_le (h.rowP i)
        · calc _ ≤ ∑ l, (n : ℝ) * (‖H i l‖ ^ 2 / 2) := Finset.sum_le_sum fun l _ =>
                mul_le_mul_of_nonneg_right (by exact_mod_cast hO.lost_mult l) (by positivity)
            _ = n * ((∑ l, ‖H i l‖ ^ 2) / 2) := by rw [← Finset.mul_sum, Finset.sum_div]
            _ ≤ _ := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (h.rowH i) zero_le_two)
                (Nat.cast_nonneg _)
    _ = _ := by ring

/-- Defect of a quadratic term: rows. -/
lemma quad_defect (hO : D.Ok κ κ₀ S ϑ n e₁ e₂) (p r : Ω × Ω) (i : ι) :
    ∑ l, ∑ x ∈ D.X, (if i ∈ D.Wm x ∨ l ∈ D.Wm x then ‖kq κ P p r x i l‖ else 0) ≤ 2 * n * (a ^ 2 * R) := by
  have hent : ∀ x l, ‖kq κ P p r x i l‖ =
      (‖P i (x + p.1)‖ * ‖P i (x + r.1)‖) * (‖P l (x + p.2)‖ * ‖P l (x + r.2)‖) := fun x l => by
    simp only [kq, quad, norm_mul, h.iso]
  have haa : ∀ i y y', ‖P i y‖ * ‖P i y'‖ ≤ a ^ 2 := fun i y y' => by
    rw [sq]; exact mul_le_mul (h.entry _ _) (h.entry _ _) (norm_nonneg _) h.a0
  have h1 := split_or hO (fun x l => ‖kq κ P p r x i l‖) (fun _ _ => norm_nonneg _) i
    (B₁ := a ^ 2 * R) (B₂ := n * (a ^ 2 * R)) (mul_nonneg (sq_nonneg _) h.R0) (fun x => by
      simp_rw [hent]; rw [← Finset.mul_sum]
      exact mul_le_mul (haa _ _ _) (h.col_mul _ _) (Finset.sum_nonneg fun _ _ => by positivity) (sq_nonneg _)) ?_
  · refine h1.trans (le_of_eq (by ring))
  calc _ ≤ ∑ x ∈ D.X, ∑ l, (if l ∈ D.Wm x then (‖P i (x + p.1)‖ * ‖P i (x + r.1)‖) * a ^ 2 else 0) := by
        refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun l _ => ?_
        split_ifs
        · rw [hent]; exact mul_le_mul_of_nonneg_left (haa _ _ _) (by positivity)
        · exact le_rfl
    _ = ∑ x ∈ D.X, ((D.Wm x).card : ℝ) * ((‖P i (x + p.1)‖ * ‖P i (x + r.1)‖) * a ^ 2) := by
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ x ∈ D.X, (n : ℝ) * ((‖P i (x + p.1)‖ * ‖P i (x + r.1)‖) * a ^ 2) := Finset.sum_le_sum fun x hx =>
        mul_le_mul_of_nonneg_right (by exact_mod_cast hO.lost_card x hx) (by positivity)
    _ ≤ ∑ x, (n : ℝ) * ((‖P i (x + p.1)‖ * ‖P i (x + r.1)‖) * a ^ 2) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => by positivity
    _ = n * (a ^ 2 * ∑ x, ‖P i (x + p.1)‖ * ‖P i (x + r.1)‖) := by
        simp_rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ => by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (h.row_mul i (Equiv.addRight p.1) (Equiv.addRight r.1)) (sq_nonneg _)) (Nat.cast_nonneg _)

omit h in
lemma avg_c (hO : D.Ok κ κ₀ S ϑ n e₁ e₂) {x : Ω} (hx : x ∈ D.X) {p : Ω × Ω} (hp : p ∈ D.Q) :
    ∑ u, D.wt u * ‖D.c x u p‖ ≤ S := by
  calc _ ≤ ∑ u, (D.wt u / 2 + D.wt u * ‖D.c x u p‖ ^ 2 / 2) := Finset.sum_le_sum fun u _ => by
        nlinarith [mul_nonneg (hO.wt0 u) (sq_nonneg (‖D.c x u p‖ - 1))]
    _ = 1 / 2 + (∑ u, D.wt u * ‖D.c x u p‖ ^ 2) / 2 := by
        rw [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.sum_div, hO.wt1]
    _ ≤ S := by linarith [hO.c2 x hx p hp, hO.S1]

omit h in
lemma avg_gq (hO : D.Ok κ κ₀ S ϑ n e₁ e₂) (iso : ∀ z, ‖κ z‖ = ‖z‖) {x : Ω} (hx : x ∈ D.X) {p r : Ω × Ω}
    (hp : p ∈ D.Q) (hr : r ∈ D.Q) : ∑ u, D.wt u * ‖D.gq κ x u p r‖ ≤ S + ϑ := by
  calc _ ≤ ∑ u, (D.wt u * ‖D.c x u p‖ ^ 2 / 2 + D.wt u * ‖D.c x u r‖ ^ 2 / 2 + D.wt u * ϑ) :=
        Finset.sum_le_sum fun u _ => by
          have h1 := gq_norm hO iso hx u p r
          have h2 : ‖D.c x u p‖ * ‖D.c x u r‖ ≤ ‖D.c x u p‖ ^ 2 / 2 + ‖D.c x u r‖ ^ 2 / 2 := by
            nlinarith [sq_nonneg (‖D.c x u p‖ - ‖D.c x u r‖)]
          have := mul_le_mul_of_nonneg_left (h1.trans (add_le_add_left h2 _)) (hO.wt0 u)
          linarith
    _ = (∑ u, D.wt u * ‖D.c x u p‖ ^ 2) / 2 + (∑ u, D.wt u * ‖D.c x u r‖ ^ 2) / 2 + ϑ := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.sum_div,
          ← Finset.sum_mul, hO.wt1, one_mul]
    _ ≤ _ := by linarith [hO.c2 x hx p hp, hO.c2 x hx r hr]

lemma EE_kl (hO : D.Ok κ κ₀ S ϑ n e₁ e₂) {p : Ω × Ω} (hp : p ∈ D.Q) :
    OpNormLe (D.EE (fun x u => D.c x u p) (kl κ P H p)) (O * e₁ p * R + S * (2 * n * (a * R))) := by
  have hB : 0 ≤ 2 * (n : ℝ) * (a * R) := by have := h.a0; have := h.R0; positivity
  refine EE_norm hO _ _ (zero_le_one.trans hO.S1) hB ?_ (fun x hx => avg_c hO hx hp) (lin_defect h hO p) ?_
  · refine h.lin_mean (Equiv.addRight p.1) (Equiv.addRight p.2) _ (hO.e1 p) fun x => ?_
    split_ifs with hx
    · exact hO.mean1 x hx p hp
    · rw [norm_zero]; exact hO.e1 p
  · intro l
    refine (le_of_eq ?_).trans (lin_defect h hO p.swap l)
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun x _ => ?_
    rw [← kl_transpose h, Matrix.transpose_apply]; simp only [or_comm]

lemma EE_kq (hO : D.Ok κ κ₀ S ϑ n e₁ e₂) {p r : Ω × Ω} (hp : p ∈ D.Q) (hr : r ∈ D.Q) :
    OpNormLe (D.EE (fun x u => D.gq κ x u p r) (kq κ P p r))
      (e₂ p r * R ^ 2 + (S + ϑ) * (2 * n * (a ^ 2 * R))) := by
  have hB : 0 ≤ 2 * (n : ℝ) * (a ^ 2 * R) := by have := h.a0; have := h.R0; positivity
  have hs : 0 ≤ S + ϑ := add_nonneg (zero_le_one.trans hO.S1) hO.θ0
  refine EE_norm hO _ _ hs hB ?_ (fun x hx => avg_gq hO h.iso hx hp hr) (quad_defect h hO p r) ?_
  · refine h.quad_mean (Equiv.addRight p.1) (Equiv.addRight r.1) (Equiv.addRight p.2) (Equiv.addRight r.2) _
      (hO.e2 p r) fun x => ?_
    split_ifs with hx
    · exact hO.mean2 x hx p hp r hr
    · rw [norm_zero]; exact hO.e2 p r
  · intro l
    refine (le_of_eq ?_).trans (quad_defect h hO p.swap r.swap l)
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun x _ => ?_
    rw [← kq_transpose, Matrix.transpose_apply]; simp only [or_comm]

/-- **Mean of the records over pivot and outcome.** -/
theorem record_mean (hO : D.Ok κ κ₀ S ϑ n e₁ e₂) {E₁ E₂ : ℝ} (hE₁ : ∑ p ∈ D.Q, e₁ p ≤ E₁)
    (hE₂ : ∑ p ∈ D.Q, ∑ r ∈ D.Q, e₂ p r ≤ E₂) :
    OpNormLe (∑ x ∈ D.X, ∑ u, (D.wt u : ℂ) • D.record κ P H x u)
      (2 * (O * E₁ * R + D.Q.card * (S * (2 * n * (a * R)))) +
        (E₂ * R ^ 2 + D.Q.card * (D.Q.card * ((S + ϑ) * (2 * n * (a ^ 2 * R)))))) := by
  set M₁ := ∑ p ∈ D.Q, D.EE (fun x u => D.c x u p) (kl κ P H p) with hM₁
  set M₂ := ∑ p ∈ D.Q, ∑ r ∈ D.Q, D.EE (fun x u => D.gq κ x u p r) (kq κ P p r) with hM₂
  have hdec : ∑ x ∈ D.X, ∑ u, (D.wt u : ℂ) • D.record κ P H x u = -M₁ - M₁.map κ + M₂ := by
    ext i l
    have e1 : M₁ i l = ∑ x ∈ D.X, ∑ u, (D.wt u : ℂ) *
        (if i ∈ D.W x u ∨ l ∈ D.W x u then 0 else ∑ p ∈ D.Q, D.c x u p * kl κ P H p x i l) := by
      simp only [hM₁, EE, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, cut]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ => ?_
      split_ifs
      · simp
      · rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun p _ => by ring
    have e2 : M₂ i l = ∑ x ∈ D.X, ∑ u, (D.wt u : ℂ) *
        (if i ∈ D.W x u ∨ l ∈ D.W x u then 0 else
          ∑ p ∈ D.Q, ∑ r ∈ D.Q, D.gq κ x u p r * kq κ P p r x i l) := by
      simp only [hM₂, EE, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, cut]
      have hex : ∀ F : Ω × Ω → Ω × Ω → Ω → U → ℂ, ∑ p ∈ D.Q, ∑ r ∈ D.Q, ∑ x ∈ D.X, ∑ u, F p r x u =
          ∑ x ∈ D.X, ∑ u, ∑ p ∈ D.Q, ∑ r ∈ D.Q, F p r x u := fun F => by
        rw [Finset.sum_congr rfl fun p _ => Finset.sum_comm, Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.sum_congr rfl fun p _ => Finset.sum_comm, Finset.sum_comm]
      rw [hex]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun u _ => ?_
      split_ifs
      · simp
      · simp_rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun r _ => by ring
    rw [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.map_apply, e1, e2]
    simp only [map_sum, map_mul, h.real, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, record, cut, full,
      Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.map_apply]
    rw [← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ => ?_
    split_ifs
    · simp
    · simp only [map_sum, map_mul]; ring
  have hR2 := sq_nonneg R
  have h1 : OpNormLe M₁ (O * E₁ * R + D.Q.card * (S * (2 * n * (a * R)))) := by
    refine Traces.opNormLe_mono (opNormLe_sum' D.Q _ _ fun p hp => EE_kl h hO hp) ?_
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.sum_mul, ← Finset.mul_sum]
    exact add_le_add_left (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hE₁ h.O0) h.R0) _
  have h2 : OpNormLe M₂ (E₂ * R ^ 2 + D.Q.card * (D.Q.card * ((S + ϑ) * (2 * n * (a ^ 2 * R))))) := by
    refine Traces.opNormLe_mono (opNormLe_sum' D.Q _ _ fun p hp => opNormLe_sum' D.Q _ _ fun r hr =>
      EE_kq h hO hp hr) ?_
    simp_rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.sum_mul]
    exact add_le_add_left (mul_le_mul_of_nonneg_right hE₂ hR2) _
  rw [hdec]
  refine Traces.opNormLe_mono (Traces.opNormLe_add (Traces.opNormLe_sub (Traces.opNormLe_neg h1)
    (opNormLe_map h.iso h.inv h1)) h2) (le_of_eq (by ring))

end StepData

end

end Anderson3D.AugSweep
