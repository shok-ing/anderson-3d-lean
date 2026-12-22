import Anderson3D.MomTimeTorusOp

/-!
# Comparison of the widths of a resolvent on the torus

`width_torus`: for `0 < t ≤ s ≤ (5/4)^k t`,
`∑_{a,b} s ‖s R_s(a,b)‖² d(a,b)⁴ ≤ C 23^(2k) (s/t) ∑_{a,b} t ‖t R_t(a,b)‖² d(a,b)⁴`
at every energy and for every configuration of signs, `C = 81 π⁴ / 4`. For `s ≤ Q t` the ratio costs only a constant.

The normalized resolvents satisfy `s R_s = (s/t) t R_t + i ((s-t)/t) (t R_t) (s R_s)`; `Msd.second_resolvent` is applied to steps with
`s ≤ (5/4) t`. The comparison goes from the smaller width to the larger one.
-/

namespace Anderson3D.MsdLat

open Finset Matrix MeasureTheory AndersonTools.Traces Anderson3D.Msd Anderson3D.Damp Anderson3D.MomTime Anderson3D.TraceBridge
open scoped BigOperators ComplexOrder

noncomputable section

section Abstract

variable {n : Type*} [Fintype n] [DecidableEq n] {H : Matrix n n ℂ} (hH : H.IsHermitian)

/-- The normalized resolvent `s R(E + i s)`. -/
def nres (s E : ℝ) : Matrix n n ℂ := fn hH fun x => (s : ℂ) * ((x : ℂ) - (E + s * Complex.I))⁻¹

lemma nres_eq (s E : ℝ) : nres hH s E = (s : ℂ) • res hH s E := fn_smul hH _ _

lemma den_ne {s : ℝ} (hs : 0 < s) (E x : ℝ) : (x : ℂ) - (E + s * Complex.I) ≠ 0 := fun h => by
  have := congrArg Complex.im h; simp at this; exact hs.ne' this

lemma opNormLe_nres {s : ℝ} (hs : 0 < s) (E : ℝ) : OpNormLe (nres hH s E) 1 := by
  refine opNormLe_fn hH zero_le_one fun k => ?_
  have h1 : s ≤ ‖((hH.eigenvalues k : ℝ) : ℂ) - (E + s * Complex.I)‖ := by
    have h2 := Complex.abs_im_le_norm (((hH.eigenvalues k : ℝ) : ℂ) - (E + s * Complex.I))
    have h3 : (((hH.eigenvalues k : ℝ) : ℂ) - (E + s * Complex.I)).im = -s := by simp
    rwa [h3, abs_neg, abs_of_pos hs] at h2
  rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hs.le, ← div_eq_mul_inv]
  exact (div_le_one (hs.trans_le h1)).2 h1

lemma nres_step {t s : ℝ} (ht : 0 < t) (hs : 0 < s) (E : ℝ) :
    nres hH s E = ((s / t : ℝ) : ℂ) • nres hH t E + (Complex.I * ((s - t) / t : ℝ)) • (nres hH t E * nres hH s E) := by
  unfold nres
  rw [fn_mul, ← fn_smul, ← fn_smul, fn_add]
  congr 1
  funext x
  have h1 := den_ne ht E x
  have h2 := den_ne hs E x
  have h3 : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  obtain ⟨A, hA⟩ : ∃ A, A = ((x : ℂ) - (E + t * Complex.I))⁻¹ := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, B = ((x : ℂ) - (E + s * Complex.I))⁻¹ := ⟨_, rfl⟩
  have a1 : A * ((x : ℂ) - (E + t * Complex.I)) = 1 := by rw [hA]; exact inv_mul_cancel₀ h1
  have b1 : ((x : ℂ) - (E + s * Complex.I)) * B = 1 := by rw [hB]; exact mul_inv_cancel₀ h2
  rw [← hA, ← hB]
  push_cast
  field_simp
  linear_combination (-B) * a1 + A * b1

/-- One step. -/
lemma width_step (X : n → ℝ) {t s : ℝ} (ht : 0 < t) (h1 : t ≤ s) (h2 : s ≤ 5 / 4 * t) (E : ℝ) :
    hsNorm (cm X (cm X (nres hH s E))) ≤ 23 * hsNorm (cm X (cm X (nres hH t E))) := by
  have hs := ht.trans_le h1
  have h := second_resolvent X (c := s / t) (θ := (s - t) / t) (by positivity) (div_nonneg (by linarith) ht.le)
    (by rw [div_le_iff₀ ht]; linarith) (opNormLe_nres hH ht E) (opNormLe_mono (opNormLe_nres hH hs E) (by norm_num)) (nres_step hH ht hs E)
  refine h.trans (mul_le_mul_of_nonneg_right ?_ (hsNorm_nonneg _))
  have : s / t ≤ 5 / 4 := by rw [div_le_iff₀ ht]; exact h2
  linarith

/-- Many steps. -/
lemma width_all (X : n → ℝ) {t : ℝ} (ht : 0 < t) (E : ℝ) (k : ℕ) : ∀ s, t ≤ s → s ≤ (5 / 4) ^ k * t →
    hsNorm (cm X (cm X (nres hH s E))) ≤ 23 ^ k * hsNorm (cm X (cm X (nres hH t E))) := by
  induction k with
  | zero => intro s h1 h2; rw [pow_zero, one_mul] at h2; rw [le_antisymm h2 h1, pow_zero, one_mul]
  | succ k ih =>
    intro s h1 h2
    have hs := ht.trans_le h1
    have h3 := ih (max t (4 / 5 * s)) (le_max_left _ _) (max_le (le_mul_of_one_le_left ht.le (one_le_pow₀ (by norm_num))) (by
      rw [pow_succ] at h2; linarith))
    have h4 := width_step hH X (t := max t (4 / 5 * s)) (lt_max_of_lt_left ht) (max_le h1 (by linarith))
      (by have := le_max_right t (4 / 5 * s); linarith) E
    calc _ ≤ 23 * hsNorm (cm X (cm X (nres hH (max t (4 / 5 * s)) E))) := h4
      _ ≤ 23 * (23 ^ k * hsNorm (cm X (cm X (nres hH t E)))) := mul_le_mul_of_nonneg_left h3 (by norm_num)
      _ = _ := by ring

lemma width_sum (X : n → ℝ) {t s : ℝ} (ht : 0 < t) (E : ℝ) (k : ℕ) (h1 : t ≤ s) (h2 : s ≤ (5 / 4) ^ k * t) :
    ∑ a, ∑ b, (X a - X b) ^ 4 * (s ^ 2 * ‖res hH s E a b‖ ^ 2) ≤
      (23 ^ k) ^ 2 * ∑ a, ∑ b, (X a - X b) ^ 4 * (t ^ 2 * ‖res hH t E a b‖ ^ 2) := by
  have e : ∀ s : ℝ, ∑ a, ∑ b, (X a - X b) ^ 4 * (s ^ 2 * ‖res hH s E a b‖ ^ 2) = hsNorm (cm X (cm X (nres hH s E))) ^ 2 := fun s => by
    rw [hsNorm_sq, show hsNormSq (cm X (cm X (nres hH s E))) = hs2 X (nres hH s E) from rfl, hs2_eq]
    refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
    rw [nres_eq, Matrix.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real, mul_pow, Real.norm_eq_abs, sq_abs]
  rw [e, e, ← mul_pow]
  exact pow_le_pow_left₀ (hsNorm_nonneg _) (width_all hH X ht E k s h1 h2) 2

end Abstract

/-- **Comparison of widths with the distance of the torus.** -/
theorem width_torus (L : ℕ) [NeZero L] (σ : ℝ) (η : Torus3D L → Bool) {t s : ℝ} (ht : 0 < t) (E : ℝ) (k : ℕ) (h1 : t ≤ s)
    (h2 : s ≤ (5 / 4) ^ k * t) :
    ∑ a, ∑ b, s ^ 3 * ‖torusRes3DOf L σ η (E + Complex.I * s) a b‖ ^ 2 * (ResetGeom.torusL1Dist L a b : ℝ) ^ 4 ≤
      81 * Real.pi ^ 4 / 4 * (23 ^ k) ^ 2 * (s / t) *
        ∑ a, ∑ b, t ^ 3 * ‖torusRes3DOf L σ η (E + Complex.I * t) a b‖ ^ 2 * (ResetGeom.torusL1Dist L a b : ℝ) ^ 4 := by
  have hs := ht.trans_le h1
  have hθ := θL_pos L
  have hH := Dens.torusHam_herm L σ η
  rw [resOf_eq L σ η ht E, resOf_eq L σ η hs E]
  set K := 27 * Real.pi ^ 4 / (8 * θL L ^ 4) with hK
  have hK0 : 0 ≤ K := by positivity
  have c1 : ∀ X : Torus3D L → ℝ, (∀ a b, (X a - X b) ^ 4 ≤ θL L ^ 4 * (ResetGeom.torusL1Dist L a b : ℝ) ^ 4) →
      ∑ a, ∑ b, (X a - X b) ^ 4 * (s ^ 2 * ‖res hH s E a b‖ ^ 2) ≤ (23 ^ k) ^ 2 * (θL L ^ 4 *
        ∑ a, ∑ b, (ResetGeom.torusL1Dist L a b : ℝ) ^ 4 * (t ^ 2 * ‖res hH t E a b‖ ^ 2)) := fun X hX => by
    refine (width_sum hH X ht E k h1 h2).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    simp only [mul_sum]
    refine sum_le_sum fun a _ => sum_le_sum fun b _ => ?_
    exact (mul_le_mul_of_nonneg_right (hX a b) (show 0 ≤ t ^ 2 * ‖res hH t E a b‖ ^ 2 by positivity)).trans (le_of_eq (mul_assoc _ _ _))
  set S := ∑ a, ∑ b, (ResetGeom.torusL1Dist L a b : ℝ) ^ 4 * (t ^ 2 * ‖res hH t E a b‖ ^ 2) with hS
  have c2 : ∑ a, ∑ b, (ResetGeom.torusL1Dist L a b : ℝ) ^ 4 * (s ^ 2 * ‖res hH s E a b‖ ^ 2) ≤
      K * (6 * ((23 ^ k) ^ 2 * (θL L ^ 4 * S))) := by
    calc _ ≤ ∑ a, ∑ b, K * ∑ j, ((Xc L j a - Xc L j b) ^ 4 * (s ^ 2 * ‖res hH s E a b‖ ^ 2) +
          (Xs L j a - Xs L j b) ^ 4 * (s ^ 2 * ‖res hH s E a b‖ ^ 2)) := by
          refine sum_le_sum fun a _ => sum_le_sum fun b _ => ?_
          simp only [← add_mul]
          rw [← sum_mul]
          exact (mul_le_mul_of_nonneg_right (dist_lower L a b) (show 0 ≤ s ^ 2 * ‖res hH s E a b‖ ^ 2 by positivity)).trans
            (le_of_eq (mul_assoc _ _ _))
      _ = K * ∑ j, ((∑ a, ∑ b, (Xc L j a - Xc L j b) ^ 4 * (s ^ 2 * ‖res hH s E a b‖ ^ 2)) +
          ∑ a, ∑ b, (Xs L j a - Xs L j b) ^ 4 * (s ^ 2 * ‖res hH s E a b‖ ^ 2)) := by
          simp only [← mul_sum]
          congr 1
          have q : ∀ f : Fin 3 → Torus3D L → Torus3D L → ℝ, ∑ a, ∑ b, ∑ j, f j a b = ∑ j, ∑ a, ∑ b, f j a b := fun f => by
            rw [sum_comm (s := (univ : Finset (Fin 3)))]
            exact sum_congr rfl fun a _ => sum_comm
          rw [q]
          simp only [sum_add_distrib]
      _ ≤ K * ∑ _j : Fin 3, (((23 ^ k) ^ 2 * (θL L ^ 4 * S)) + ((23 ^ k) ^ 2 * (θL L ^ 4 * S))) :=
          mul_le_mul_of_nonneg_left (sum_le_sum fun j _ => add_le_add (c1 _ (dist_upper_c L j)) (c1 _ (dist_upper_s L j))) hK0
      _ = _ := by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring
  have e : ∀ r : ℝ, ∑ a, ∑ b, r ^ 3 * ‖res hH r E a b‖ ^ 2 * (ResetGeom.torusL1Dist L a b : ℝ) ^ 4 =
      r * ∑ a, ∑ b, (ResetGeom.torusL1Dist L a b : ℝ) ^ 4 * (r ^ 2 * ‖res hH r E a b‖ ^ 2) := fun r => by
    simp only [mul_sum]
    exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by ring
  rw [e, e, ← hS]
  refine (mul_le_mul_of_nonneg_left c2 hs.le).trans (le_of_eq ?_)
  rw [hK]; clear_value S; field_simp; ring

end

end Anderson3D.MsdLat
