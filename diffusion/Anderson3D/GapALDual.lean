import Anderson3D.GapALNorm

/-!
# Part A, channel `L` in the potential norm: massless bounds and the dual norm

* `gramT π b hb` is the Gram matrix with the fixed mass `massK L b`, `invT` its inverse square root.
* `form_le_of_opNorm`: an operator norm bound for `invT * R * invT` with `R` Hermitian and
  `R 1 = 0` bounds the form of `R` by the massless energy of every splitting.
* `opNorm_le_of_form`: the converse direction, for real graph Laplacians.
* `invT_split`, `invT_osc`: for `f = invT *ᵥ b` there is a splitting of energy at most `‖b‖²`.
* `invT_dual_sq_le`: the dual norm bound for a neutral charge.
-/

namespace Anderson3D.GapAL

open scoped BigOperators Matrix ComplexOrder Matrix.Norms.L2Operator
open Anderson3D Anderson3D.StageState Anderson3D.OrdinaryTile
open AndersonTools

noncomputable section

variable {D L : ℕ} [NeZero L]

/-- Gram matrix with the fixed mass. -/
def gramT (π : Fin D → Torus3D L) (b : ℝ) : Matrix (Fin D) (Fin D) ℂ := gramN π (massK L b) b

lemma gramT_posDef (π : Fin D → Torus3D L) {b : ℝ} (hb : 0 < b) : (gramT π b).PosDef :=
  gramN_posDef π (massK_pos hb) hb

/-- Inverse square root of the Gram matrix. -/
def invT (π : Fin D → Torus3D L) {b : ℝ} (hb : 0 < b) : Matrix (Fin D) (Fin D) ℂ :=
  rieszInvSqrt (gramT π b) (gramT_posDef π hb)

lemma invT_isHermitian (π : Fin D → Torus3D L) {b : ℝ} (hb : 0 < b) : (invT π hb)ᴴ = invT π hb :=
  (rieszInvSqrt_isHermitian _ _).eq

lemma splitEnergy_nonneg (π : Fin D → Torus3D L) {b : ℝ} (hb : 0 < b) (f : Fin D → ℂ)
    (v : Torus3D L → ℂ) : 0 ≤ splitEnergy π b f v :=
  add_nonneg (Traces.vecNormSq_nonneg _) (mul_nonneg (inv_nonneg.mpr hb.le) (grad_nonneg v))

/-- The mean of `v`. -/
def meanT (v : Torus3D L → ℂ) : ℂ :=
  ((Fintype.card (Torus3D L) : ℝ) : ℂ)⁻¹ * ∑ x : Torus3D L, v x

lemma sum_sub_meanT (v : Torus3D L → ℂ) : ∑ x : Torus3D L, (v x - meanT v) = 0 := by
  have hcard_ne : ((Fintype.card (Torus3D L) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Nat.cast_ne_zero.mpr (by simp [Torus3D, ZMod.card, NeZero.ne L]))
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, sub_eq_zero]
  unfold meanT
  push_cast at hcard_ne ⊢
  rw [← mul_assoc, mul_inv_cancel₀ hcard_ne, one_mul]

lemma grad_sub_const (v : Torus3D L → ℂ) (c : ℂ) :
    TrialUpdates.torusGradNormSq L (fun x => v x - c) = TrialUpdates.torusGradNormSq L v := by
  unfold TrialUpdates.torusGradNormSq
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by simp

/-- The mean-free part of `v` is bounded by `2 ‖∇v‖`. -/
lemma sup_sub_mean_le (v : Torus3D L → ℂ) (x : Torus3D L) :
    ‖v x - meanT v‖ ≤ 2 * Real.sqrt (TrialUpdates.torusGradNormSq L v) := by
  have h := (TrialUpdates.torus_meanZero_pairing_and_sup_le (fun x => v x - meanT v)
    (sum_sub_meanT v)).2 x
  rwa [grad_sub_const] at h

/-- Oscillation of a lattice function. -/
lemma osc_le (v : Torus3D L → ℂ) (x y : Torus3D L) :
    ‖v x - v y‖ ≤ 4 * Real.sqrt (TrialUpdates.torusGradNormSq L v) := by
  have h : v x - v y = (v x - meanT v) - (v y - meanT v) := by ring
  rw [h]
  linarith [norm_sub_le (v x - meanT v) (v y - meanT v), sup_sub_mean_le v x, sup_sub_mean_le v y]

lemma mass_mean_le {b : ℝ} (hb : 0 < b) (v : Torus3D L → ℂ) :
    massK L b * Traces.vecNormSq (fun x => v x - meanT v) ≤
      b⁻¹ * TrialUpdates.torusGradNormSq L v := by
  have hg := grad_nonneg v
  have hL : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne L))
  have hcard : (Fintype.card (Torus3D L) : ℝ) = (L : ℝ) ^ 3 := by simp [Torus3D, ZMod.card]
  have h1 : Traces.vecNormSq (fun x => v x - meanT v) ≤
      (L : ℝ) ^ 3 * (4 * TrialUpdates.torusGradNormSq L v) := by
    unfold Traces.vecNormSq
    calc ∑ x : Torus3D L, ‖v x - meanT v‖ ^ 2
        ≤ ∑ _x : Torus3D L, 4 * TrialUpdates.torusGradNormSq L v :=
          Finset.sum_le_sum fun x _ => by
            have h := pow_le_pow_left₀ (norm_nonneg _) (sup_sub_mean_le v x) 2
            rw [mul_pow, Real.sq_sqrt hg] at h
            linarith
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]
  calc massK L b * Traces.vecNormSq (fun x => v x - meanT v)
      ≤ massK L b * ((L : ℝ) ^ 3 * (4 * TrialUpdates.torusGradNormSq L v)) :=
        mul_le_mul_of_nonneg_left h1 (massK_pos hb).le
    _ = b⁻¹ * TrialUpdates.torusGradNormSq L v := by unfold massK; field_simp

/-- After subtraction of a constant the Gram form is at most twice the massless energy. -/
lemma gramT_shift_le (π : Fin D → Torus3D L) {b : ℝ} (hb : 0 < b) (f : Fin D → ℂ)
    (v : Torus3D L → ℂ) :
    (Traces.cInner (fun a => f a - meanT v) (gramT π b *ᵥ fun a => f a - meanT v)).re ≤
      2 * splitEnergy π b f v := by
  have h := (gramN_le_and_decomp π (massK_pos (L := L) hb) hb).1 (fun a => f a - meanT v)
    (fun x => v x - meanT v)
  have h1 : splitEnergy π b (fun a => f a - meanT v) (fun x => v x - meanT v) =
      splitEnergy π b f v := by
    unfold splitEnergy; rw [grad_sub_const]; simp
  rw [h1] at h
  refine h.trans ?_
  have h2 := mass_mean_le hb v
  have h3 : b⁻¹ * TrialUpdates.torusGradNormSq L v ≤ splitEnergy π b f v :=
    le_add_of_nonneg_left (Traces.vecNormSq_nonneg _)
  linarith

/-- The form of a Hermitian matrix that kills constants does not see constants. -/
lemma form_sub_const {R : Matrix (Fin D) (Fin D) ℂ} (hR : Rᴴ = R) (hR1 : R *ᵥ (fun _ => 1) = 0)
    (f : Fin D → ℂ) (c : ℂ) :
    Traces.cInner (fun a => f a - c) (R *ᵥ fun a => f a - c) = Traces.cInner f (R *ᵥ f) := by
  have h1 : (fun a => f a - c) = f - c • (fun _ : Fin D => (1 : ℂ)) := by
    funext a; simp
  have h2 : R *ᵥ (f - c • (fun _ : Fin D => (1 : ℂ))) = R *ᵥ f := by
    rw [Matrix.mulVec_sub, Matrix.mulVec_smul, hR1, smul_zero, sub_zero]
  have h3 : Traces.cInner (c • (fun _ : Fin D => (1 : ℂ))) (R *ᵥ f) = 0 := by
    have h4 := cInner_adj R (c • (fun _ : Fin D => (1 : ℂ))) f
    rw [hR, Matrix.mulVec_smul, hR1, smul_zero] at h4
    rw [← h4]; simp [Traces.cInner]
  rw [h1, h2]
  have h5 : Traces.cInner (f - c • (fun _ : Fin D => (1 : ℂ))) (R *ᵥ f) =
      Traces.cInner f (R *ᵥ f) - Traces.cInner (c • (fun _ : Fin D => (1 : ℂ))) (R *ᵥ f) := by
    unfold Traces.cInner
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by rw [Pi.sub_apply, star_sub, sub_mul]
  rw [h5, h3, sub_zero]

/-- **Massless form bound** from the operator norm in the Riesz basis. -/
theorem form_le_of_opNorm (π : Fin D → Torus3D L) {b : ℝ} (hb : 0 < b)
    {R : Matrix (Fin D) (Fin D) ℂ} (hR : Rᴴ = R) (hR1 : R *ᵥ (fun _ => 1) = 0) {δ : ℝ}
    (hδ : 0 ≤ δ) (h : ‖invT π hb * R * invT π hb‖ ≤ δ) (f : Fin D → ℂ) (v : Torus3D L → ℂ) :
    |(Traces.cInner f (R *ᵥ f)).re| ≤ 2 * δ * splitEnergy π b f v := by
  have h1 := (riesz_quadForm_and_bound (gramT π b) R (gramT_posDef π hb) hδ).2 h
    (fun a => f a - meanT v)
  rw [form_sub_const hR hR1] at h1
  calc _ ≤ _ := h1
    _ ≤ δ * (2 * splitEnergy π b f v) := mul_le_mul_of_nonneg_left (gramT_shift_le π hb f v) hδ
    _ = _ := by ring

/-- For `f = invT *ᵥ u` there is a splitting of energy at most `‖u‖²`. -/
theorem invT_split (π : Fin D → Torus3D L) {b : ℝ} (hb : 0 < b) (u : Fin D → ℂ) :
    ∃ v : Torus3D L → ℂ, splitEnergy π b (invT π hb *ᵥ u) v ≤ Traces.vecNormSq u := by
  obtain ⟨v, hv⟩ := (gramN_le_and_decomp π (massK_pos (L := L) hb) hb).2 (invT π hb *ᵥ u)
  refine ⟨v, ?_⟩
  have h := congrArg Complex.re
    ((riesz_quadForm_and_bound (gramT π b) (0 : Matrix (Fin D) (Fin D) ℂ) (gramT_posDef π hb)
      (C := 0) le_rfl).1 u)
  rw [Complex.ofReal_re] at h
  have h2 : splitEnergy π b (invT π hb *ᵥ u) v + massK L b * Traces.vecNormSq v =
      Traces.vecNormSq u := hv.trans h
  linarith [mul_nonneg (massK_pos (L := L) hb).le (Traces.vecNormSq_nonneg v)]

/-- Bounds on the two parts of a splitting. -/
lemma split_parts (π : Fin D → Torus3D L) {b E : ℝ} (hb : 0 < b) {f : Fin D → ℂ}
    {v : Torus3D L → ℂ} (h : splitEnergy π b f v ≤ E) :
    Traces.vecNormSq (fun a => f a - v (π a)) ≤ E ∧
    TrialUpdates.torusGradNormSq L v ≤ b * E ∧
    ∀ x y : Torus3D L, ‖v x - v y‖ ^ 2 ≤ 16 * b * E := by
  unfold splitEnergy at h
  have h1 := Traces.vecNormSq_nonneg (fun a => f a - v (π a))
  have h2 := mul_nonneg (inv_nonneg.mpr hb.le) (grad_nonneg v)
  have h3 : TrialUpdates.torusGradNormSq L v ≤ b * E := by
    have h4 : b⁻¹ * TrialUpdates.torusGradNormSq L v ≤ E := by linarith
    calc _ = b * (b⁻¹ * TrialUpdates.torusGradNormSq L v) := by
          rw [← mul_assoc, mul_inv_cancel₀ hb.ne', one_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_left h4 hb.le
  refine ⟨by linarith, h3, fun x y => ?_⟩
  have h5 := pow_le_pow_left₀ (norm_nonneg _) (osc_le v x y) 2
  rw [mul_pow, Real.sq_sqrt (grad_nonneg v)] at h5
  linarith

/-- **Dual norm bound**: for a neutral charge `g`,
`‖invT g‖² ≤ 2 (‖g‖₂² + 8 t ‖g‖₂^{2/3} ‖g‖₁^{4/3})`. -/
theorem invT_dual_sq_le (π : Fin D → Torus3D L)
    (hdup : ∀ x : Torus3D L, (Finset.univ.filter (fun p : Fin D => π p = x)).card ≤ 2)
    {t₀ t : ℝ} (ht₀ : 0 < t₀) (ht₀1 : t₀ ≤ 1) (ht : 0 < t) (hb : 0 < t₀ * t)
    (g : Fin D → ℂ) (hg : ∑ a, g a = 0) :
    Traces.vecNormSq (invT π hb *ᵥ g) ≤
      2 * (Traces.vecNormSq g + 8 * t * (Traces.vecNorm g) ^ (2 / 3 : ℝ) *
        (TrialUpdates.vecL1Norm g) ^ (4 / 3 : ℝ)) := by
  set h : Fin D → ℂ := invT π hb *ᵥ g with hh
  obtain ⟨v, hv⟩ := invT_split π hb h
  have h1 := TrialUpdates.neutral_dual_potential_bound π hdup g
    (fun a => (invT π hb *ᵥ h) a - v (π a)) v ht₀ ht₀1 ht hg hv
  have h2 : (fun p => (invT π hb *ᵥ h) p - v (π p) + v (π p)) = invT π hb *ᵥ h := by
    funext p; ring
  have h3 : Traces.cInner g (invT π hb *ᵥ h) = ((Traces.vecNormSq h : ℝ) : ℂ) := by
    have h4 := cInner_adj (invT π hb) g h
    rw [invT_isHermitian, ← hh, cInner_self] at h4
    exact h4.symm
  dsimp only at h1
  rw [h2, h3, Complex.norm_real, Real.norm_eq_abs, sq_abs] at h1
  rcases (Traces.vecNormSq_nonneg h).eq_or_lt with h0 | hpos
  · rw [← h0]
    have := Traces.vecNormSq_nonneg g
    have := Real.rpow_nonneg (Traces.vecNorm_nonneg g) (2 / 3 : ℝ)
    have : 0 ≤ TrialUpdates.vecL1Norm g := Finset.sum_nonneg fun _ _ => norm_nonneg _
    positivity
  · rw [sq] at h1
    exact le_of_mul_le_mul_right h1 hpos

end

end Anderson3D.GapAL
