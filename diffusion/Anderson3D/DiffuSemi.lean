import Anderson3D.DiffuDefs

set_option linter.unusedSectionVars false

/-!
# Diffusion, analytic part: normalized norms and the seminorm `SemiLe`

`nrm`: normalized `ℓ²` norm; `OpB`: bound of an operator in this norm; `SupB`: absolute row sums; Schur tests.
-/

namespace Anderson3D.Diffu

open Set Filter Topology Anderson3D Anderson3D.Operator AndersonTools
open scoped BigOperators Matrix

noncomputable section

section

variable {L : ℕ} [NeZero L] {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]

/-- Normalized `ℓ²` norm. -/
def nrm (L : ℕ) (f : α → ℂ) : ℝ := √(((L : ℝ) ^ 3)⁻¹ * ∑ i, ‖f i‖ ^ 2)

lemma nrm_nonneg (f : α → ℂ) : 0 ≤ nrm L f := Real.sqrt_nonneg _

lemma nrm_sq (f : α → ℂ) : nrm L f ^ 2 = ((L : ℝ) ^ 3)⁻¹ * ∑ i, ‖f i‖ ^ 2 := Real.sq_sqrt (by positivity)

lemma nrm_eq (f : α → ℂ) : nrm L f = √(((L : ℝ) ^ 3)⁻¹) * ‖WithLp.toLp 2 f‖ := by
  rw [nrm, Real.sqrt_mul (by positivity), EuclideanSpace.norm_eq]

lemma nrm_add (f g : α → ℂ) : nrm L (f + g) ≤ nrm L f + nrm L g := by
  rw [nrm_eq, nrm_eq, nrm_eq, ← mul_add, WithLp.toLp_add]
  exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (Real.sqrt_nonneg _)

lemma nrm_smul (c : ℂ) (f : α → ℂ) : nrm L (c • f) = ‖c‖ * nrm L f := by
  rw [nrm_eq, nrm_eq, WithLp.toLp_smul, norm_smul]; ring

lemma nrm_neg (f : α → ℂ) : nrm L (-f) = nrm L f := by rw [nrm_eq, nrm_eq, WithLp.toLp_neg, norm_neg]

lemma nrm_sub (f g : α → ℂ) : nrm L (f - g) ≤ nrm L f + nrm L g := by
  rw [sub_eq_add_neg, ← nrm_neg g]; exact nrm_add _ _

lemma nrm_sub_le (f g h : α → ℂ) : nrm L (f - h) ≤ nrm L (f - g) + nrm L (g - h) := by
  rw [← sub_add_sub_cancel f g h]; exact nrm_add _ _

lemma nrm_zero : nrm L (0 : α → ℂ) = 0 := by simp [nrm]

lemma nrm_mono {f g : α → ℂ} (h : ∀ i, ‖f i‖ ≤ ‖g i‖) : nrm L f ≤ nrm L g :=
  Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (h i) 2) (by positivity))

lemma nrm_mul_le {f g : α → ℂ} {B : ℝ} (hB : 0 ≤ B) (h : ∀ i, ‖f i‖ ≤ B * ‖g i‖) : nrm L f ≤ B * nrm L g := by
  have : B * nrm L g = nrm L ((B : ℂ) • g) := by rw [nrm_smul, Complex.norm_real, Real.norm_of_nonneg hB]
  rw [this]
  refine nrm_mono fun i => ?_
  rw [Pi.smul_apply, norm_smul, Complex.norm_real, Real.norm_of_nonneg hB]; exact h i

/-- On the sites. -/
lemma nrm_torus (f : Torus3D L → ℂ) : nrm L f = √(avg L fun x => ‖f x‖ ^ 2) := rfl

lemma nrm_torus_le {f : Torus3D L → ℂ} {B : ℝ} (hB : 0 ≤ B) (h : ∀ x, ‖f x‖ ≤ B) : nrm L f ≤ B := by
  rw [nrm]
  refine Real.sqrt_le_iff.2 ⟨hB, ?_⟩
  have hN : (0 : ℝ) < (L : ℝ) ^ 3 := by have := NeZero.pos L; positivity
  rw [inv_mul_le_iff₀ hN]
  refine (Finset.sum_le_card_nsmul _ _ (B ^ 2) fun x _ => pow_le_pow_left₀ (norm_nonneg _) (h x) 2).trans (le_of_eq ?_)
  rw [Finset.card_univ, nsmul_eq_mul]
  have : (Fintype.card (Torus3D L) : ℝ) = (L : ℝ) ^ 3 := by
    simp [Torus3D, ZMod.card]
  rw [this]

/-- Operator bound in the normalized norm. -/
def OpB (L : ℕ) (M : Matrix α β ℂ) (K : ℝ) : Prop := 0 ≤ K ∧ ∀ f, nrm L (M *ᵥ f) ≤ K * nrm L f

/-- Absolute row sums. -/
def SupB (M : Matrix α β ℂ) (K : ℝ) : Prop := 0 ≤ K ∧ ∀ i, ∑ j, ‖M i j‖ ≤ K

lemma SupB.apply {M : Matrix α β ℂ} {K : ℝ} (h : SupB M K) {f : β → ℂ} {B : ℝ} (hB : 0 ≤ B) (hf : ∀ j, ‖f j‖ ≤ B) (i : α) :
    ‖(M *ᵥ f) i‖ ≤ K * B := by
  rw [Matrix.mulVec, dotProduct]
  refine (norm_sum_le _ _).trans ?_
  calc _ ≤ ∑ j, ‖M i j‖ * B := Finset.sum_le_sum fun j _ => by rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hf j) (norm_nonneg _)
    _ = (∑ j, ‖M i j‖) * B := (Finset.sum_mul _ _ _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right (h.2 i) hB

/-- **Schur test with a weight.** -/
theorem schur {M : Matrix α β ℂ} {p : α → ℝ} {q : β → ℝ} {a b : ℝ} (hq : ∀ j, 0 ≤ q j) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hz : ∀ i j, q j = 0 → M i j = 0)
    (h1 : ∀ i, ∑ j, ‖M i j‖ * q j ≤ a * p i) (h2 : ∀ j, ∑ i, ‖M i j‖ * p i ≤ b * q j) : OpB L M √(a * b) := by
  refine ⟨Real.sqrt_nonneg _, fun f => ?_⟩
  rw [nrm, nrm, ← Real.sqrt_mul (by positivity)]
  refine Real.sqrt_le_sqrt ?_
  rw [mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have h3 : ∀ i, ‖(M *ᵥ f) i‖ ^ 2 ≤ a * ∑ j, p i * ‖M i j‖ * (‖f j‖ ^ 2 / q j) := fun i => by
    have e1 : ‖(M *ᵥ f) i‖ ≤ ∑ j, √(‖M i j‖ * q j) * √(‖M i j‖ * (‖f j‖ ^ 2 / q j)) := by
      rw [Matrix.mulVec, dotProduct]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
      rw [norm_mul, ← Real.sqrt_mul (mul_nonneg (norm_nonneg _) (hq j))]
      refine Real.le_sqrt_of_sq_le ?_
      by_cases h0 : q j = 0
      · rw [hz i j h0]; simp
      · refine le_of_eq ?_
        field_simp
    have e2 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => √(‖M i j‖ * q j)) fun j => √(‖M i j‖ * (‖f j‖ ^ 2 / q j))
    have e3 : ∑ j, √(‖M i j‖ * q j) ^ 2 = ∑ j, ‖M i j‖ * q j := Finset.sum_congr rfl fun j _ => Real.sq_sqrt (mul_nonneg (norm_nonneg _) (hq j))
    have e4 : ∑ j, √(‖M i j‖ * (‖f j‖ ^ 2 / q j)) ^ 2 = ∑ j, ‖M i j‖ * (‖f j‖ ^ 2 / q j) := Finset.sum_congr rfl fun j _ =>
      Real.sq_sqrt (mul_nonneg (norm_nonneg _) (div_nonneg (sq_nonneg _) (hq j)))
    rw [e3, e4] at e2
    refine (pow_le_pow_left₀ (norm_nonneg _) e1 2).trans (e2.trans ?_)
    have e5 : 0 ≤ ∑ j, ‖M i j‖ * (‖f j‖ ^ 2 / q j) := Finset.sum_nonneg fun j _ => mul_nonneg (norm_nonneg _) (div_nonneg (sq_nonneg _) (hq j))
    refine (mul_le_mul_of_nonneg_right (h1 i) e5).trans (le_of_eq ?_)
    rw [mul_assoc, Finset.mul_sum]
    simp only [mul_assoc]
  refine (Finset.sum_le_sum fun i _ => h3 i).trans ?_
  rw [← Finset.mul_sum, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ ha
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [← Finset.sum_mul]
  by_cases h0 : q j = 0
  · rw [h0]; simp; positivity
  · have h4 : ∑ i, p i * ‖M i j‖ ≤ b * q j := (le_of_eq (Finset.sum_congr rfl fun i _ => mul_comm _ _)).trans (h2 j)
    refine (mul_le_mul_of_nonneg_right h4 (div_nonneg (sq_nonneg _) (hq j))).trans (le_of_eq ?_)
    field_simp

/-- Schur test, equal bounds of the row sums and of the column sums. -/
lemma OpB.of_sup {M : Matrix α β ℂ} {K : ℝ} (h1 : SupB M K) (h2 : SupB Mᵀ K) : OpB L M K := by
  have := schur (L := L) (M := M) (p := fun _ => 1) (q := fun _ => 1) (fun _ => zero_le_one) h1.1 h1.1
    (fun _ _ h => absurd h one_ne_zero) (fun i => by simpa using h1.2 i) (fun j => by simpa using h2.2 j)
  rwa [Real.sqrt_mul_self h1.1] at this

lemma OpB.mono {M : Matrix α β ℂ} {a b : ℝ} (h : OpB L M a) (hab : a ≤ b) : OpB L M b :=
  ⟨h.1.trans hab, fun f => (h.2 f).trans (mul_le_mul_of_nonneg_right hab (nrm_nonneg f))⟩

lemma SupB.mono {M : Matrix α β ℂ} {a b : ℝ} (h : SupB M a) (hab : a ≤ b) : SupB M b := ⟨h.1.trans hab, fun i => (h.2 i).trans hab⟩

lemma semiLe_iff {M : Matrix α β ℂ} {c : ℝ} : SemiLe L M c ↔ 0 ≤ c ∧ ∀ f : β → ℂ, (∀ j, ‖f j‖ ≤ 1) → nrm L (M *ᵥ f) ≤ c := by
  refine and_congr_right fun hc => forall₂_congr fun f _ => ?_
  rw [nrm, Real.sqrt_le_left hc]

namespace SemiLe

variable {M N : Matrix α β ℂ} {a b c : ℝ}

lemma apply (h : SemiLe L M c) {f : β → ℂ} {B : ℝ} (hB : 0 ≤ B) (hf : ∀ j, ‖f j‖ ≤ B) : nrm L (M *ᵥ f) ≤ c * B := by
  rcases hB.eq_or_lt with h0 | h0
  · have : f = 0 := funext fun j => norm_le_zero_iff.1 (by rw [h0]; exact hf j)
    rw [this, Matrix.mulVec_zero, nrm_zero, ← h0, mul_zero]
  · have h1 := (semiLe_iff.1 h).2 ((B⁻¹ : ℂ) • f) fun j => by
      rw [Pi.smul_apply, norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hB, inv_mul_le_iff₀ h0, mul_one]; exact hf j
    rw [Matrix.mulVec_smul, nrm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hB, inv_mul_le_iff₀ h0] at h1
    linarith

lemma add (h : SemiLe L M a) (k : SemiLe L N b) : SemiLe L (M + N) (a + b) := semiLe_iff.2 ⟨add_nonneg h.1 k.1, fun f hf => by
  rw [Matrix.add_mulVec]
  exact (nrm_add _ _).trans (add_le_add ((semiLe_iff.1 h).2 f hf) ((semiLe_iff.1 k).2 f hf))⟩

lemma smul (h : SemiLe L M a) (z : ℂ) : SemiLe L (z • M) (‖z‖ * a) := semiLe_iff.2 ⟨mul_nonneg (norm_nonneg _) h.1, fun f hf => by
  rw [Matrix.smul_mulVec, nrm_smul]
  exact mul_le_mul_of_nonneg_left ((semiLe_iff.1 h).2 f hf) (norm_nonneg _)⟩

lemma neg (h : SemiLe L M a) : SemiLe L (-M) a := by
  have := h.smul (-1); rwa [neg_one_smul, norm_neg, norm_one, one_mul] at this

lemma sub (h : SemiLe L M a) (k : SemiLe L N b) : SemiLe L (M - N) (a + b) := by rw [sub_eq_add_neg]; exact h.add k.neg

lemma mono (h : SemiLe L M a) (hab : a ≤ b) : SemiLe L M b := semiLe_iff.2 ⟨h.1.trans hab, fun f hf => ((semiLe_iff.1 h).2 f hf).trans hab⟩

lemma zero : SemiLe L (0 : Matrix α β ℂ) 0 := semiLe_iff.2 ⟨le_rfl, fun f _ => by rw [Matrix.zero_mulVec, nrm_zero]⟩

/-- Left multiplication by an operator that is bounded in `ℓ²`. -/
lemma opMul {A : Matrix γ α ℂ} (hA : OpB L A a) (h : SemiLe L M b) : SemiLe L (A * M) (a * b) := semiLe_iff.2 ⟨mul_nonneg hA.1 h.1, fun f hf => by
  rw [← Matrix.mulVec_mulVec]
  exact (hA.2 _).trans (mul_le_mul_of_nonneg_left ((semiLe_iff.1 h).2 f hf) hA.1)⟩

/-- Right multiplication by an operator that is bounded in `ℓ^∞`. -/
lemma mulSup {A : Matrix β γ ℂ} (h : SemiLe L M b) (hA : SupB A a) : SemiLe L (M * A) (b * a) := semiLe_iff.2 ⟨mul_nonneg h.1 hA.1, fun f hf => by
  rw [← Matrix.mulVec_mulVec]
  exact h.apply hA.1 fun j => by simpa using hA.apply zero_le_one hf j⟩

lemma ofOp {A : Matrix α (Torus3D L) ℂ} (hA : OpB L A a) : SemiLe L A a := semiLe_iff.2 ⟨hA.1, fun f hf =>
  (hA.2 f).trans ((mul_le_mul_of_nonneg_left (nrm_torus_le zero_le_one hf) hA.1).trans (mul_one a).le)⟩

/-- A kernel with bounded row sums on the sites. -/
lemma ofSup {A : Matrix (Torus3D L) β ℂ} (hA : SupB A a) : SemiLe L A a := semiLe_iff.2 ⟨hA.1, fun f hf =>
  nrm_torus_le hA.1 fun i => by simpa using hA.apply zero_le_one hf i⟩

end SemiLe

end

end

end Anderson3D.Diffu
