import Anderson3D.DiffuDual
import Anderson3D.DiffuFrozen
import Anderson3D.GapALegalFormEnergy

set_option linter.unusedSectionVars false

/-!
# Diffusion, analytic part: extension from the active set with control of the gradient

`exists_ext`: if the dual of a form `D` on charges carried by `A` is at most `C (|z|² + b Λ⁺(z))` and `A` has covering
radius `r`, then every function agrees on `A` with a function whose lattice gradient is at most `K D`.
-/

namespace Anderson3D.Diffu

open Set Filter Topology Anderson3D AndersonTools Anderson3D.Operator TrialUpdates GapALegalForm
open scoped BigOperators ComplexConjugate

noncomputable section

variable {L : ℕ} [NeZero L]

lemma projTorus_bv (j : Fin 3) : projTorus L (bv j) = torusBasis L j := by
  funext i
  by_cases h : i = j
  · subst h; simp [projTorus, bv, torusBasis]
  · simp [projTorus, bv, torusBasis, h]

/-- `ℓ²` size of the increment by `u`. -/
def shN (v : Torus3D L → ℂ) (u : Site3D) : ℝ := Traces.vecNorm fun x => v (x + projTorus L u) - v x

lemma shN_nonneg (v : Torus3D L → ℂ) (u : Site3D) : 0 ≤ shN v u := Real.sqrt_nonneg _

lemma shN_sq (v : Torus3D L → ℂ) (u : Site3D) : shN v u ^ 2 = ∑ x, ‖v (x + projTorus L u) - v x‖ ^ 2 := by
  rw [shN, Traces.vecNorm, Real.sq_sqrt (by unfold Traces.vecNormSq; positivity)]; rfl

lemma shN_zero (v : Torus3D L → ℂ) : shN v 0 = 0 := by
  have : shN v 0 ^ 2 = 0 := by rw [shN_sq, projTorus_zero']; simp
  exact pow_eq_zero_iff two_ne_zero |>.1 this

lemma vecNorm_shift (g : Torus3D L → ℂ) (a : Torus3D L) : Traces.vecNorm (fun x => g (x + a)) = Traces.vecNorm g := by
  rw [Traces.vecNorm, Traces.vecNorm]; congr 1
  exact Equiv.sum_comp (Equiv.addRight a) fun x => ‖g x‖ ^ 2

lemma shN_add (v : Torus3D L → ℂ) (a b : Site3D) : shN v (a + b) ≤ shN v a + shN v b := by
  have h := Traces.vecNorm_add_le (fun x => v (x + projTorus L b + projTorus L a) - v (x + projTorus L b))
    (fun x => v (x + projTorus L b) - v x)
  have e : (fun x => v (x + projTorus L (a + b)) - v x) = (fun x => v (x + projTorus L b + projTorus L a) - v (x + projTorus L b)) +
      fun x => v (x + projTorus L b) - v x := by
    funext x
    simp only [Pi.add_apply, projTorus_add']
    rw [add_comm (projTorus L a), ← add_assoc]; ring
  rw [shN, e]
  refine h.trans (add_le_add (le_of_eq ?_) le_rfl)
  exact vecNorm_shift (fun y => v (y + projTorus L a) - v y) (projTorus L b)

lemma shN_neg (v : Torus3D L → ℂ) (a : Site3D) : shN v (-a) = shN v a := by
  have h : shN v (-a) ^ 2 = shN v a ^ 2 := by
    rw [shN_sq, shN_sq, ← Equiv.sum_comp (Equiv.addRight (projTorus L a))]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Equiv.coe_addRight, add_assoc, ← projTorus_add', add_neg_cancel, projTorus_zero', add_zero, norm_sub_rev]
  exact (pow_left_inj₀ (shN_nonneg _ _) (shN_nonneg _ _) two_ne_zero).1 h

lemma shN_nsmul (v : Torus3D L → ℂ) (a : Site3D) (n : ℕ) : shN v (n • a) ≤ n * shN v a := by
  induction n with
  | zero => simp [shN_zero]
  | succ n ih =>
    rw [succ_nsmul]; refine (shN_add v _ _).trans ?_
    push_cast; linarith

lemma shN_zsmul (v : Torus3D L → ℂ) (a : Site3D) (n : ℤ) : shN v (n • a) ≤ |(n : ℝ)| * shN v a := by
  rcases Int.natAbs_eq n with h | h
  · rw [h, natCast_zsmul]; simpa using shN_nsmul v a n.natAbs
  · rw [h, neg_smul, shN_neg, natCast_zsmul]; simpa using shN_nsmul v a n.natAbs

lemma shN_bv (v : Torus3D L → ℂ) (j : Fin 3) : shN v (bv j) ≤ √(torusGradNormSq L v) := by
  refine Real.le_sqrt_of_sq_le ?_
  rw [shN_sq, projTorus_bv]
  exact Finset.sum_le_sum fun x _ => Finset.single_le_sum (f := fun j : Fin 3 => ‖v (x + torusBasis L j) - v x‖ ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ j)

/-- Increments by `u` cost at most `|u|₁` gradients. -/
lemma shN_le (v : Torus3D L → ℂ) (u : Site3D) : shN v u ≤ siteNorm u * √(torusGradNormSq L v) := by
  have h1 : shN v u ≤ shN v (u 0 • bv 0) + shN v (u 1 • bv 1) + shN v (u 2 • bv 2) := by
    conv_lhs => rw [sum_bv u, Fin.sum_univ_three]
    exact (shN_add v _ _).trans (add_le_add (shN_add v _ _) le_rfl)
  have h2 : ∀ j, shN v (u j • bv j) ≤ |(u j : ℝ)| * √(torusGradNormSq L v) := fun j =>
    (shN_zsmul v _ _).trans (mul_le_mul_of_nonneg_left (shN_bv v j) (abs_nonneg _))
  rw [siteNorm, Fin.sum_univ_three]
  linarith [h2 0, h2 1, h2 2]

lemma sum_shift_le (v : Torus3D L → ℂ) (u : Site3D) :
    ∑ x, ‖v (x + projTorus L u) - v x‖ ^ 2 ≤ siteNorm u ^ 2 * torusGradNormSq L v := by
  rw [← shN_sq]
  calc _ ≤ (siteNorm u * √(torusGradNormSq L v)) ^ 2 := pow_le_pow_left₀ (shN_nonneg _ _) (shN_le v u) 2
    _ = _ := by rw [mul_pow, Real.sq_sqrt (grad_nonneg v)]

/-- **Splitting by duality.** -/
theorem exists_split {A : Finset (Torus3D L)} (hA : A.Nonempty) {b C : ℝ} (hb : 0 < b) (hC : 0 < C) (D : (Torus3D L → ℂ) → ℝ)
    (h2 : ∀ (a : ℝ) f, D (fun i => (a : ℂ) * f i) = a ^ 2 * D f)
    (hbdd : ∀ z : Torus3D L → ℂ, (∀ i, i ∉ A → z i = 0) → ∑ i, z i = 0 → DBdd D z)
    (hup : ∀ z : Torus3D L → ℂ, (∀ i, i ∉ A → z i = 0) → ∑ i, z i = 0 →
      SweepCommit.dualForm D z ≤ C * (Traces.vecNormSq z + b * torusInvLap L z)) (f : Torus3D L → ℂ) :
    ∃ v : Torus3D L → ℂ, ∑ x ∈ A, ‖f x - v x‖ ^ 2 + b⁻¹ * torusGradNormSq L v ≤ C * D f := by
  obtain ⟨v, hv⟩ := exists_minimizer hA (inv_pos.mpr hb) f
  refine ⟨v, ?_⟩
  set z : Torus3D L → ℂ := fun x => if x ∈ A then f x - v x else 0 with hz
  set 𝓔 := ∑ x ∈ A, ‖f x - v x‖ ^ 2 + b⁻¹ * torusGradNormSq L v with hE
  have hz0 : ∀ i, i ∉ A → z i = 0 := fun i hi => by simp [hz, hi]
  have hzs : ∑ i, z i = 0 := by
    rw [Finset.sum_congr rfl fun x _ => hv x, ← Finset.mul_sum, sum_lap, mul_zero]
  have hzn : Traces.vecNormSq z = ∑ x ∈ A, ‖f x - v x‖ ^ 2 := by
    unfold Traces.vecNormSq
    rw [← Finset.sum_subset (Finset.subset_univ A) fun x _ hx => by rw [hz0 x hx]; simp]
    exact Finset.sum_congr rfl fun x hx => by simp [hz, hx]
  have h1 : b * torusInvLap L z ≤ b⁻¹ * torusGradNormSq L v := by
    calc b * torusInvLap L z ≤ b * (b⁻¹ ^ 2 * torusGradNormSq L v) :=
          mul_le_mul_of_nonneg_left (invLap_lap_le v z (inv_pos.mpr hb).le hv) hb.le
      _ = _ := by field_simp
  have h3 : SweepCommit.dualForm D z ≤ C * 𝓔 := by
    refine (hup z hz0 hzs).trans (mul_le_mul_of_nonneg_left ?_ hC.le)
    rw [hzn, hE]; linarith
  have h4 : rp z f = 𝓔 := by
    have e1 : rp z v = b⁻¹ * torusGradNormSq L v := by
      rw [← lap_pairing_self, ← rp_eq]
      simp only [rp, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [show z x = ((b⁻¹ : ℝ) : ℂ) * lap v x from hv x, map_mul, Complex.conj_ofReal, mul_assoc, Complex.re_ofReal_mul]
    have e2 : rp z (f - v) = ∑ x ∈ A, ‖f x - v x‖ ^ 2 := by
      rw [← hzn, rp]; unfold Traces.vecNormSq
      refine Finset.sum_congr rfl fun x _ => ?_
      by_cases hx : x ∈ A
      · rw [show z x = f x - v x by simp [hz, hx], Pi.sub_apply, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
      · rw [hz0 x hx]; simp
    rw [rp_sub_right] at e2; rw [hE]; linarith
  have h5 := (le_dual (hbdd z hz0 hzs) fun i => (C : ℂ) * f i).trans h3
  rw [rp_smul_right, h4, h2] at h5
  have h6 : C * 𝓔 ≤ C * (C * D f) := by nlinarith
  exact le_of_mul_le_mul_left h6 hC

/-- Box that contains the ball of radius `r`. -/
def box (r : ℕ) : Finset Site3D := Fintype.piFinset fun _ => Finset.Icc (-(r : ℤ)) r

lemma mem_box {r : ℕ} {w : Site3D} (h : siteNorm w ≤ r) : w ∈ box r := by
  rw [box, Fintype.mem_piFinset]
  intro i
  have h1 : |(w i : ℝ)| ≤ siteNorm w := Finset.single_le_sum (f := fun i => |(w i : ℝ)|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
  have h2 : |w i| ≤ (r : ℤ) := by exact_mod_cast h1.trans h
  rw [Finset.mem_Icc]; exact abs_le.1 h2

/-- Constant of the extension. -/
def Kext (r : ℕ) (b C : ℝ) : ℝ := 2 * (C * b) + 24 * (2 * ((box r).card * C) + 2 * ((box r).card * (r ^ 2 * (C * b))))

lemma Kext_nonneg (r : ℕ) {b C : ℝ} (hb : 0 < b) (hC : 0 < C) : 0 ≤ Kext r b C := by unfold Kext; positivity

/-- **Extension from a set with bounded covering radius.** -/
theorem exists_ext {A : Finset (Torus3D L)} {b C : ℝ} (hb : 0 < b) (hC : 0 < C) (D : (Torus3D L → ℂ) → ℝ)
    (h2 : ∀ (a : ℝ) f, D (fun i => (a : ℂ) * f i) = a ^ 2 * D f)
    (hbdd : ∀ z : Torus3D L → ℂ, (∀ i, i ∉ A → z i = 0) → ∑ i, z i = 0 → DBdd D z)
    (hup : ∀ z : Torus3D L → ℂ, (∀ i, i ∉ A → z i = 0) → ∑ i, z i = 0 →
      SweepCommit.dualForm D z ≤ C * (Traces.vecNormSq z + b * torusInvLap L z))
    {r : ℕ} (hr : ∀ x, ∃ w : Site3D, siteNorm w ≤ r ∧ x + projTorus L w ∈ A) (f : Torus3D L → ℂ) :
    ∃ h : Torus3D L → ℂ, (∀ x ∈ A, h x = f x) ∧ (∀ x, ∃ y, h x = f y) ∧ torusGradNormSq L h ≤ Kext r b C * D f := by
  classical
  have hA : A.Nonempty := let ⟨_, _, h⟩ := hr 0; ⟨_, h⟩
  obtain ⟨v, hv⟩ := exists_split hA hb hC D h2 hbdd hup f
  choose w hw1 hw2 using hr
  let π : Torus3D L → Torus3D L := fun x => if x ∈ A then x else x + projTorus L (w x)
  let w' : Torus3D L → Site3D := fun x => if x ∈ A then 0 else w x
  have hπ : ∀ x, π x = x + projTorus L (w' x) := fun x => by
    by_cases hx : x ∈ A <;> simp [π, w', hx, projTorus_zero']
  have hπA : ∀ x, π x ∈ A := fun x => by
    by_cases hx : x ∈ A <;> simp [π, hx, hw2 x]
  have hw' : ∀ x, siteNorm (w' x) ≤ r := fun x => by
    by_cases hx : x ∈ A
    · simp [w', hx, siteNorm]
    · simp only [w', hx, ↓reduceIte]; exact hw1 x
  refine ⟨fun x => f (π x), fun x hx => by simp [π, hx], fun x => ⟨π x, rfl⟩, ?_⟩
  have hS0 : 0 ≤ ∑ x ∈ A, ‖f x - v x‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hG0 := grad_nonneg v
  have h3 : ∑ x ∈ A, ‖f x - v x‖ ^ 2 ≤ C * D f := by
    have : 0 ≤ b⁻¹ * torusGradNormSq L v := by positivity
    linarith
  have h4 : torusGradNormSq L v ≤ C * b * D f := by
    have : b⁻¹ * torusGradNormSq L v ≤ C * D f := by linarith
    rw [inv_mul_le_iff₀ hb] at this; linarith
  have hD0 : 0 ≤ C * D f := hS0.trans h3
  set n : ℝ := ((box r).card : ℝ) with hn
  -- distance to the smooth part
  have h5 : ∑ x, ‖f (π x) - v (π x)‖ ^ 2 ≤ n * (C * D f) := by
    have h6 : ∀ x, ‖f (π x) - v (π x)‖ ^ 2 ≤ ∑ u ∈ box r, if x + projTorus L u ∈ A then ‖f (x + projTorus L u) - v (x + projTorus L u)‖ ^ 2 else 0 := fun x => by
      have := Finset.single_le_sum (f := fun u => if x + projTorus L u ∈ A then ‖f (x + projTorus L u) - v (x + projTorus L u)‖ ^ 2 else 0)
        (fun u _ => by positivity) (mem_box (hw' x))
      rw [← hπ, ite_eq_left (hπA x)] at this
      exact this
    refine (Finset.sum_le_sum fun x _ => h6 x).trans ?_
    rw [Finset.sum_comm, hn, ← nsmul_eq_mul]
    refine Finset.sum_le_card_nsmul _ _ _ fun u _ => ?_
    refine (le_of_eq (Equiv.sum_comp (Equiv.addRight (projTorus L u)) fun x => if x ∈ A then ‖f x - v x‖ ^ 2 else 0)).trans ?_
    rw [Finset.sum_ite_mem, Finset.univ_inter]
    exact h3
  have h7 : ∑ x, ‖v (π x) - v x‖ ^ 2 ≤ n * (r ^ 2 * (C * b * D f)) := by
    have h6 : ∀ x, ‖v (π x) - v x‖ ^ 2 ≤ ∑ u ∈ (box r).filter (fun u => siteNorm u ≤ r), ‖v (x + projTorus L u) - v x‖ ^ 2 := fun x => by
      have hm : w' x ∈ (box r).filter (fun u => siteNorm u ≤ r) := Finset.mem_filter.2 ⟨mem_box (hw' x), hw' x⟩
      have := Finset.single_le_sum (f := fun u => ‖v (x + projTorus L u) - v x‖ ^ 2) (fun u _ => sq_nonneg _) hm
      rwa [← hπ] at this
    refine (Finset.sum_le_sum fun x _ => h6 x).trans ?_
    rw [Finset.sum_comm]
    refine (Finset.sum_le_card_nsmul _ _ (r ^ 2 * (C * b * D f)) fun u hu => ?_).trans ?_
    · refine (sum_shift_le v u).trans (mul_le_mul ?_ h4 hG0 (by positivity))
      have : 0 ≤ siteNorm u := Finset.sum_nonneg fun _ _ => abs_nonneg _
      exact pow_le_pow_left₀ this (Finset.mem_filter.1 hu).2 2
    · rw [nsmul_eq_mul]
      refine mul_le_mul_of_nonneg_right ?_ (by have := hG0.trans h4; positivity)
      rw [hn]; exact_mod_cast Finset.card_filter_le _ _
  -- assemble
  set g : Torus3D L → ℂ := fun x => f (π x) - v x with hg
  have h8 : ∑ x, ‖g x‖ ^ 2 ≤ 2 * (n * (C * D f)) + 2 * (n * (r ^ 2 * (C * b * D f))) := by
    refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_left h5 zero_le_two) (mul_le_mul_of_nonneg_left h7 zero_le_two))
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun x _ => ?_
    have e : g x = (f (π x) - v (π x)) + (v (π x) - v x) := by rw [hg]; ring
    rw [e]
    have := norm_add_le (f (π x) - v (π x)) (v (π x) - v x)
    nlinarith [norm_nonneg ((f (π x) - v (π x)) + (v (π x) - v x)), sq_nonneg (‖f (π x) - v (π x)‖ - ‖v (π x) - v x‖),
      norm_nonneg (f (π x) - v (π x)), norm_nonneg (v (π x) - v x)]
  have h9 : torusGradNormSq L (fun x => f (π x)) ≤ 2 * torusGradNormSq L v + 24 * ∑ x, ‖g x‖ ^ 2 := by
    have h10 : ∀ j : Fin 3, ∑ x, ‖g (x + torusBasis L j)‖ ^ 2 = ∑ x, ‖g x‖ ^ 2 := fun j =>
      Equiv.sum_comp (Equiv.addRight (torusBasis L j)) fun x => ‖g x‖ ^ 2
    have h11 : ∀ x j, ‖f (π (x + torusBasis L j)) - f (π x)‖ ^ 2 ≤ 2 * ‖v (x + torusBasis L j) - v x‖ ^ 2 +
        (4 * ‖g (x + torusBasis L j)‖ ^ 2 + 4 * ‖g x‖ ^ 2) := fun x j => by
      have e : f (π (x + torusBasis L j)) - f (π x) = (v (x + torusBasis L j) - v x) + (g (x + torusBasis L j) - g x) := by
        rw [hg]; ring
      rw [e]
      have a1 := norm_add_le (v (x + torusBasis L j) - v x) (g (x + torusBasis L j) - g x)
      have a2 := norm_sub_le (g (x + torusBasis L j)) (g x)
      have a3 := pow_le_pow_left₀ (norm_nonneg _) a1 2
      have a4 := pow_le_pow_left₀ (norm_nonneg _) a2 2
      nlinarith [sq_nonneg (‖v (x + torusBasis L j) - v x‖ - ‖g (x + torusBasis L j) - g x‖),
        sq_nonneg (‖g (x + torusBasis L j)‖ - ‖g x‖)]
    calc _ ≤ ∑ x : Torus3D L, ∑ j : Fin 3, (2 * ‖v (x + torusBasis L j) - v x‖ ^ 2 +
        (4 * ‖g (x + torusBasis L j)‖ ^ 2 + 4 * ‖g x‖ ^ 2)) := Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun j _ => h11 x j
      _ = _ := by
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
        rw [Finset.sum_comm (f := fun (x : Torus3D L) (j : Fin 3) => ‖g (x + torusBasis L j)‖ ^ 2)]
        simp only [h10, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        rw [← Finset.mul_sum]; unfold torusGradNormSq; push_cast; ring
  calc _ ≤ _ := h9
    _ ≤ 2 * (C * b * D f) + 24 * (2 * (n * (C * D f)) + 2 * (n * (r ^ 2 * (C * b * D f)))) := by gcongr
    _ = _ := by rw [Kext, ← hn]; ring

end

end Anderson3D.Diffu
