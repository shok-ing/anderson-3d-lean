import Anderson3D.GapALegalFormEnergy

/-!
# Part C: from the dual lower bound to the primal upper bound

Converse of `GapALegalForm.exists_split_le`: if `c E_b* ≤ X` on neutral charges, then
`D(f) ≤ c⁻¹ (∑ |f - v|² + b⁻¹ ‖∇v‖²)` for EVERY lattice function `v`.
-/

namespace Anderson3D.GapCForm

open Anderson3D
open AndersonTools TrialUpdates

noncomputable section

variable {L : ℕ} [NeZero L]

lemma lapSymbol_pos {k : Torus3D L} (hk : k ≠ 0) : 0 < torusLapSymbol L k := by
  have hn : 1 ≤ torusLinfNorm k := by
    by_contra h0
    push Not at h0
    have h00 : zmodAbs (k 0) = 0 := by unfold torusLinfNorm at h0; omega
    have h01 : zmodAbs (k 1) = 0 := by unfold torusLinfNorm at h0; omega
    have h02 : zmodAbs (k 2) = 0 := by unfold torusLinfNorm at h0; omega
    apply hk; funext d
    have hd0 : zmodAbs (k d) = 0 := by
      match d with
      | ⟨0, _⟩ => exact h00
      | ⟨1, _⟩ => exact h01
      | ⟨2, _⟩ => exact h02
    unfold zmodAbs at hd0; have hlt := ZMod.val_lt (k d); exact (ZMod.val_eq_zero _).mp (by omega)
  have hL : (0 : ℝ) < L := Nat.cast_pos.mpr (NeZero.pos L)
  have hn' : (1 : ℝ) ≤ torusLinfNorm k := by exact_mod_cast hn
  exact lt_of_lt_of_le (by positivity) (torusLapSymbol_ge k)

/-- Young inequality for the pairing of a neutral charge with a lattice function. -/
lemma two_re_pairing_le (g v : Torus3D L → ℂ) (hg : ∑ x, g x = 0) {s : ℝ} (hs : 0 < s) :
    2 * (Traces.cInner g v).re ≤ s * torusInvLap L g + s⁻¹ * torusGradNormSq L v := by
  have h0 : torusDFT L g 0 = 0 := by
    unfold torusDFT torusChar torusZeta
    simp [hg]
  rw [← torusDFT_inner_eq, torusGradNormSq_eq_fourier]
  unfold Traces.cInner torusInvLap
  rw [Complex.re_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.sum_filter,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun k _ => ?_
  by_cases hk : k = 0
  · subst hk
    rw [h0]
    have : 0 ≤ torusLapSymbol L 0 := mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    simp only [star_zero, zero_mul, Complex.zero_re, mul_zero, ne_eq, not_true_eq_false, ↓reduceIte,
      zero_add]
    positivity
  · have hμ := lapSymbol_pos hk
    simp only [ne_eq, hk, not_false_eq_true, ↓reduceIte]
    set μ := torusLapSymbol L k
    have h1 : (star (torusDFT L g k) * torusDFT L v k).re ≤ ‖torusDFT L g k‖ * ‖torusDFT L v k‖ := by
      refine (Complex.re_le_norm _).trans (le_of_eq ?_)
      rw [norm_mul, norm_star]
    set a := ‖torusDFT L g k‖
    set c := ‖torusDFT L v k‖
    have h2 : s * (a ^ 2 / μ) + s⁻¹ * (μ * c ^ 2) - 2 * (a * c) = (s * a - μ * c) ^ 2 / (s * μ) := by
      field_simp; ring
    have h3 : 0 ≤ (s * a - μ * c) ^ 2 / (s * μ) := by positivity
    linarith

/-- **Primal upper bound from the dual lower bound.** -/
theorem dirichlet_le_split {A : Finset (Torus3D L)} {b c : ℝ} (hb : 0 < b) (hc : 0 < c)
    (w : {i // i ∈ A} → {i // i ∈ A} → ℝ) (hw : ∀ i j, 0 ≤ w i j) (hsym : ∀ i j, w i j = w j i)
    (hlow : ∀ z : {i // i ∈ A} → ℂ, ∑ i, z i = 0 →
      c * (Traces.vecNormSq z + b * torusInvLap L fun x => if hx : x ∈ A then z ⟨x, hx⟩ else 0) ≤
        SweepCommit.dualForm (SweepCommit.dirichletFormC w) z)
    (f : {i // i ∈ A} → ℂ) (v : Torus3D L → ℂ) :
    SweepCommit.dirichletFormC w f ≤
      c⁻¹ * ((∑ i, ‖f i - v i.1‖ ^ 2) + b⁻¹ * torusGradNormSq L v) := by
  let z : {i // i ∈ A} → ℂ := fun i => ∑ j, (w i j : ℂ) * (f i - f j)
  have hz : ∑ i, z i = 0 := by
    have h1 : ∑ i, z i = -∑ i, z i := by
      calc ∑ i, z i = ∑ j, ∑ i, (w i j : ℂ) * (f i - f j) := Finset.sum_comm
        _ = ∑ j, -z j := Finset.sum_congr rfl fun j _ => by
            simp only [z]; rw [← Finset.sum_neg_distrib]
            exact Finset.sum_congr rfl fun i _ => by rw [hsym i j]; ring
        _ = _ := Finset.sum_neg_distrib _
    have h2 : (2 : ℂ) * ∑ i, z i = 0 := by linear_combination h1
    exact (mul_eq_zero.mp h2).resolve_left two_ne_zero
  -- polarization
  have hpol : ∀ h : {i // i ∈ A} → ℂ, 2 * (Traces.cInner z h).re =
      ∑ i, ∑ j, w i j * (star (f i - f j) * (h i - h j)).re := fun h => by
    have h1 : Traces.cInner z h = ∑ i, ∑ j, (w i j : ℂ) * (star (f i - f j) * h i) := by
      unfold Traces.cInner
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [z]
      rw [star_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ => by
        rw [star_mul', Complex.star_def, Complex.conj_ofReal]; ring
    have h2 : Traces.cInner z h = ∑ i, ∑ j, (w i j : ℂ) * (star (f i - f j) * -h j) := by
      rw [h1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [hsym j i, show f j - f i = -(f i - f j) by ring, star_neg]; ring
    have h3 : (2 : ℂ) * Traces.cInner z h =
        ∑ i, ∑ j, (w i j : ℂ) * (star (f i - f j) * (h i - h j)) := by
      rw [two_mul]; nth_rw 1 [h1]; rw [h2, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    have h4 := congrArg Complex.re h3
    rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.re_ofReal_mul] at h4
    rw [h4, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Complex.re_sum]
    exact Finset.sum_congr rfl fun j _ => Complex.re_ofReal_mul _ _
  have hself : (Traces.cInner z f).re = SweepCommit.dirichletFormC w f := by
    have h1 := hpol f
    have h2 : ∀ i j, w i j * (star (f i - f j) * (f i - f j)).re = w i j * ‖f i - f j‖ ^ 2 :=
      fun i j => by
        rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
    simp_rw [h2] at h1
    unfold SweepCommit.dirichletFormC; linarith
  have hdual : SweepCommit.dualForm (SweepCommit.dirichletFormC w) z ≤ SweepCommit.dirichletFormC w f := by
    unfold SweepCommit.dualForm
    refine csSup_le ⟨_, 0, rfl⟩ ?_
    rintro _ ⟨h, rfl⟩
    rw [hpol h]
    unfold SweepCommit.dirichletFormC
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun j _ => ?_
    have h1 : (star (f i - f j) * (h i - h j)).re ≤ ‖f i - f j‖ * ‖h i - h j‖ := by
      refine (Complex.re_le_norm _).trans (le_of_eq ?_); rw [norm_mul, norm_star]
    have h2 : (star (f i - f j) * (h i - h j)).re ≤
        (1 / 2) * ‖f i - f j‖ ^ 2 + (1 / 2) * ‖h i - h j‖ ^ 2 := by
      nlinarith [sq_nonneg (‖f i - f j‖ - ‖h i - h j‖)]
    have := mul_le_mul_of_nonneg_left h2 (hw i j)
    linarith
  have hN := (hlow z hz).trans hdual
  set zp : Torus3D L → ℂ := fun x => if hx : x ∈ A then z ⟨x, hx⟩ else 0 with hzp
  have hsumA : ∀ h : Torus3D L → ℂ, (∀ x ∉ A, h x = 0) → ∑ i : {i // i ∈ A}, h i.1 = ∑ x, h x :=
    fun h h0 => (Finset.sum_coe_sort A h).trans
      (Finset.sum_subset (Finset.subset_univ A) fun x _ hx => h0 x hx)
  have hzpA : ∀ i : {i // i ∈ A}, zp i.1 = z i := fun i => by simp [zp, i.2]
  have hzp0 : ∑ x, zp x = 0 := by
    rw [← hsumA zp fun x hx => by simp [zp, hx]]; simp only [hzpA]; exact hz
  have hsplit : (Traces.cInner z f).re =
      (Traces.cInner z fun i => f i - v i.1).re + (Traces.cInner zp v).re := by
    have h1 : Traces.cInner zp v = ∑ i : {i // i ∈ A}, star (z i) * v i.1 := by
      have h2 := hsumA (fun x => star (zp x) * v x) fun x hx => by simp [zp, hx]
      simp only [hzpA] at h2
      exact h2.symm
    rw [h1, ← Complex.add_re]; congr 1
    unfold Traces.cInner; rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hα : 2 * (Traces.cInner z fun i => f i - v i.1).re ≤
      c * Traces.vecNormSq z + c⁻¹ * ∑ i, ‖f i - v i.1‖ ^ 2 := by
    unfold Traces.cInner Traces.vecNormSq
    rw [Complex.re_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    have h1 : (star (z i) * (f i - v i.1)).re ≤ ‖z i‖ * ‖f i - v i.1‖ := by
      refine (Complex.re_le_norm _).trans (le_of_eq ?_); rw [norm_mul, norm_star]
    have h2 : c * ‖z i‖ ^ 2 + c⁻¹ * ‖f i - v i.1‖ ^ 2 - 2 * (‖z i‖ * ‖f i - v i.1‖) =
        (c * ‖z i‖ - ‖f i - v i.1‖) ^ 2 / c := by field_simp; ring
    have h3 : 0 ≤ (c * ‖z i‖ - ‖f i - v i.1‖) ^ 2 / c := by positivity
    linarith
  have hv := two_re_pairing_le zp v hzp0 (mul_pos hc hb)
  rw [mul_inv] at hv
  have hmul : c * (Traces.vecNormSq z + b * torusInvLap L zp) =
      c * Traces.vecNormSq z + c * b * torusInvLap L zp := by ring
  rw [hmul] at hN
  rw [mul_add, ← mul_assoc]
  linarith

end

end Anderson3D.GapCForm
