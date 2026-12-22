import Anderson3D.MomTimePoly
import Anderson3D.MomTimeTorusOp

/-!
# Time transfer: translation covariance of the time-evolved filter on the torus

* `ham_cov`, `ham_pow_cov` : the torus Hamiltonian of the shifted configuration `η (· + a)` and its powers have the
  entries of the original ones at the shifted sites.
* `Ek_tendsto` : the approximation error `Ek g M T k` tends to `0` as `k → ∞`.
* `cov_fn` : the same covariance for `fT T F` of the torus Hamiltonian (by polynomial approximation).
* `col_avg` : the expected weighted column sum at `b` is the average over all columns.
-/

set_option linter.unusedSectionVars false

namespace Anderson3D.MomTime

open Finset Matrix Filter Topology Anderson3D.Damp Anderson3D.TraceBridge Anderson3D.Operator
open scoped BigOperators

noncomputable section

/-! ### Covariance of the Hamiltonian and its powers -/

theorem ham_cov (L : ℕ) [NeZero L] (σ : ℝ) (a : Torus3D L) (η : Torus3D L → Bool) (u v : Torus3D L) :
    torusHam3DOf L σ (shiftTorusConfig L a η) u v = torusHam3DOf L σ η (u + a) (v + a) := by
  simp only [torusHam3DOf, Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul,
    torusAdj3D, torusPot3DOf]
  congr 1
  · congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    have hiff : v = u - torusStep L k ↔ v + a = u + a - torusStep L k := by
      rw [show u + a - torusStep L k = (u - torusStep L k) + a by abel]
      exact ⟨fun h => by rw [h], fun h => add_right_cancel h⟩
    by_cases h : v = u - torusStep L k
    · rw [ite_eq_left h, ite_eq_left (hiff.mp h)]
    · rw [ite_eq_right h, ite_eq_right (fun h' => h (hiff.mpr h'))]
  · congr 1
    by_cases huv : u = v
    · subst huv; simp [shiftTorusConfig]
    · have hne : u + a ≠ v + a := fun h => huv (add_right_cancel h)
      simp [Matrix.diagonal_apply_ne _ huv, Matrix.diagonal_apply_ne _ hne]

theorem ham_pow_cov (L : ℕ) [NeZero L] (σ : ℝ) (a : Torus3D L) (η : Torus3D L → Bool) (j : ℕ)
    (u v : Torus3D L) :
    (torusHam3DOf L σ (shiftTorusConfig L a η) ^ j) u v = (torusHam3DOf L σ η ^ j) (u + a) (v + a) := by
  induction j generalizing v with
  | zero =>
    simp only [pow_zero, Matrix.one_apply, add_left_inj]
  | succ j ih =>
    rw [pow_succ, pow_succ, Matrix.mul_apply, Matrix.mul_apply]
    simp_rw [ih, ham_cov]
    exact Equiv.sum_comp (Equiv.addRight a)
      fun w => (torusHam3DOf L σ η ^ j) (u + a) w * torusHam3DOf L σ η w (v + a)

/-! ### The approximation error tends to zero -/

theorem Ek_tendsto (g : ℝ → ℂ) (M T : ℝ) : Tendsto (fun k : ℕ => Ek g M T k) atTop (𝓝 0) := by
  have h1 : Tendsto (fun k : ℕ => Real.exp (-(k : ℝ) / 2)) atTop (𝓝 0) := by
    have h : Tendsto (fun k : ℕ => -(k : ℝ) / 2) atTop atBot := by
      have h0 := (tendsto_natCast_atTop_atTop (R := ℝ)).atTop_div_const (by norm_num : (0 : ℝ) < 2)
      exact (tendsto_neg_atTop_atBot.comp h0).congr fun k => by rw [Function.comp_apply, neg_div]
    exact Real.tendsto_exp_atBot.comp h
  have h2 : Tendsto (fun k : ℕ => (2 * Real.exp 2 * M * T / k) ^ 6) atTop (𝓝 0) := by
    have h0 := (tendsto_const_div_atTop_nhds_zero_nat (2 * Real.exp 2 * M * T)).pow 6
    rwa [zero_pow (by norm_num)] at h0
  have h3 := (h1.const_mul (∫ τ, ‖g τ‖)).add (h2.const_mul (∫ τ, (1 + |τ|) ^ 6 * ‖g τ‖))
  rw [mul_zero, mul_zero, add_zero] at h3
  unfold Ek
  exact h3

/-! ### Comparison of two functions of Hermitian matrices with the same polynomial entries -/

theorem fn_entry_diff_le {n : Type*} [Fintype n] [DecidableEq n] {F g : ℝ → ℂ} (hF : SRep F g) {T : ℝ}
    (hT : 1 ≤ T) {H₁ H₂ : Matrix n n ℂ} (h₁ : H₁.IsHermitian) (h₂ : H₂.IsHermitian) {M : ℝ} (hM : 0 < M)
    (e₁ : ∀ i, |h₁.eigenvalues i| ≤ M) (e₂ : ∀ i, |h₂.eigenvalues i| ≤ M) (u v u' v' : n)
    (hp : ∀ j : ℕ, (H₁ ^ j) u v = (H₂ ^ j) u' v') (k : ℕ) (hk : 1 ≤ k) :
    ‖fn h₁ (fT T F) u v - fn h₂ (fT T F) u' v'‖ ≤ 2 * Ek g M T k := by
  obtain ⟨c, hc⟩ := poly_approx hF hT hM k hk
  have hE0 : 0 ≤ Ek g M T k := (norm_nonneg _).trans (hc 0 (by rw [abs_zero]; exact hM.le))
  have hsplit : ∀ {H : Matrix n n ℂ} (hH : H.IsHermitian), fn hH (fT T F) =
      fn hH (fun t => fT T F t - ∑ j ∈ Finset.range k, c j * (t : ℂ) ^ j) +
        ∑ j ∈ Finset.range k, c j • H ^ j := by
    intro H hH
    rw [← fn_poly hH, fn_add]
    congr 1
    funext t
    exact (sub_add_cancel _ _).symm
  have hpoly : (∑ j ∈ Finset.range k, c j • H₁ ^ j) u v = (∑ j ∈ Finset.range k, c j • H₂ ^ j) u' v' := by
    rw [Matrix.sum_apply, Matrix.sum_apply]
    exact Finset.sum_congr rfl fun j _ => by rw [Matrix.smul_apply, Matrix.smul_apply, hp j]
  have b₁ : ‖fn h₁ (fun t => fT T F t - ∑ j ∈ Finset.range k, c j * (t : ℂ) ^ j) u v‖ ≤ Ek g M T k :=
    entry_le (opNormLe_fn h₁ (f := fun t => fT T F t - ∑ j ∈ Finset.range k, c j * (t : ℂ) ^ j) hE0
      fun i => hc _ (e₁ i)) _ _
  have b₂ : ‖fn h₂ (fun t => fT T F t - ∑ j ∈ Finset.range k, c j * (t : ℂ) ^ j) u' v'‖ ≤ Ek g M T k :=
    entry_le (opNormLe_fn h₂ (f := fun t => fT T F t - ∑ j ∈ Finset.range k, c j * (t : ℂ) ^ j) hE0
      fun i => hc _ (e₂ i)) _ _
  rw [hsplit h₁, hsplit h₂, Matrix.add_apply, Matrix.add_apply, hpoly, add_sub_add_right_eq_sub]
  calc _ ≤ _ := norm_sub_le _ _
    _ ≤ Ek g M T k + Ek g M T k := add_le_add b₁ b₂
    _ = 2 * Ek g M T k := by ring

/-! ### Covariance of the time-evolved filter -/

theorem cov_fn (L : ℕ) [NeZero L] (σ : ℝ) {F g : ℝ → ℂ} (hF : SRep F g) {T : ℝ} (hT : 1 ≤ T)
    (a : Torus3D L) (η : Torus3D L → Bool) (u v : Torus3D L) :
    fn (Dens.torusHam_herm L σ (shiftTorusConfig L a η)) (fT T F) u v =
      fn (Dens.torusHam_herm L σ η) (fT T F) (u + a) (v + a) := by
  have hb : ∀ k : ℕ, 1 ≤ k → ‖fn (Dens.torusHam_herm L σ (shiftTorusConfig L a η)) (fT T F) u v -
      fn (Dens.torusHam_herm L σ η) (fT T F) (u + a) (v + a)‖ ≤ 2 * Ek g (6 + |σ|) T k := fun k hk =>
    fn_entry_diff_le hF hT (Dens.torusHam_herm L σ (shiftTorusConfig L a η)) (Dens.torusHam_herm L σ η)
      (by positivity) (eigOf_le L σ _) (eigOf_le L σ η) u v (u + a) (v + a)
      (fun j => ham_pow_cov L σ a η j u v) k hk
  have hlim : Tendsto (fun k : ℕ => 2 * Ek g (6 + |σ|) T k) atTop (𝓝 0) := by
    have h := (Ek_tendsto g (6 + |σ|) T).const_mul 2
    rwa [mul_zero] at h
  have h0 := ge_of_tendsto hlim (eventually_atTop.2 ⟨1, hb⟩)
  exact sub_eq_zero.1 (norm_le_zero_iff.1 h0)

/-! ### Column averages -/

lemma torusL1Dist_add (L : ℕ) [NeZero L] (a b c : Torus3D L) :
    ResetGeom.torusL1Dist L (a + c) (b + c) = ResetGeom.torusL1Dist L a b := by
  simp only [ResetGeom.torusL1Dist, ResetGeom.zmodDist, Pi.add_apply, add_sub_add_right_eq_sub]

/-- The expected weighted column sum at `b`. -/
def colS (L : ℕ) [NeZero L] (σ : ℝ) (F : ℝ → ℂ) (T : ℝ) (b : Torus3D L) : ℝ :=
  ∑ η, (torusProductSpace L).prob η * ∑ a, (ResetGeom.torusL1Dist L a b : ℝ) ^ 4 *
    ‖fn (Dens.torusHam_herm L σ η) (fT T F) a b‖ ^ 2

lemma colS_add (L : ℕ) [NeZero L] (σ : ℝ) {F g : ℝ → ℂ} (hF : SRep F g) {T : ℝ} (hT : 1 ≤ T)
    (b c : Torus3D L) : colS L σ F T b = colS L σ F T (b + c) := by
  unfold colS
  refine (Equiv.sum_comp (shiftTorusConfig L c) _).symm.trans ?_
  refine Finset.sum_congr rfl fun η _ => ?_
  rw [torusProductSpace_prob, torusProductSpace_prob]
  congr 1
  simp_rw [cov_fn L σ hF hT c η]
  have e : ∀ a : Torus3D L, (ResetGeom.torusL1Dist L a b : ℝ) =
      (ResetGeom.torusL1Dist L (a + c) (b + c) : ℝ) := fun a => by rw [torusL1Dist_add]
  simp_rw [e]
  exact Equiv.sum_comp (Equiv.addRight c) fun a => (ResetGeom.torusL1Dist L a (b + c) : ℝ) ^ 4 *
    ‖fn (Dens.torusHam_herm L σ η) (fT T F) a (b + c)‖ ^ 2

theorem col_avg (L : ℕ) [NeZero L] (σ : ℝ) {F g : ℝ → ℂ} (hF : SRep F g) {T : ℝ} (hT : 1 ≤ T)
    (b : Torus3D L) :
    ∑ η, (torusProductSpace L).prob η * ∑ a, (ResetGeom.torusL1Dist L a b : ℝ) ^ 4 *
        ‖fn (Dens.torusHam_herm L σ η) (fT T F) a b‖ ^ 2 =
      ((L : ℝ) ^ 3)⁻¹ * ∑ η, (torusProductSpace L).prob η * ∑ a, ∑ b',
        (ResetGeom.torusL1Dist L a b' : ℝ) ^ 4 * ‖fn (Dens.torusHam_herm L σ η) (fT T F) a b'‖ ^ 2 := by
  have hsum : ∑ η, (torusProductSpace L).prob η * ∑ a, ∑ b',
      (ResetGeom.torusL1Dist L a b' : ℝ) ^ 4 * ‖fn (Dens.torusHam_herm L σ η) (fT T F) a b'‖ ^ 2 =
        ∑ b', colS L σ F T b' := by
    unfold colS
    calc _ = ∑ η, ∑ b', (torusProductSpace L).prob η * ∑ a,
          (ResetGeom.torusL1Dist L a b' : ℝ) ^ 4 * ‖fn (Dens.torusHam_herm L σ η) (fT T F) a b'‖ ^ 2 :=
          Finset.sum_congr rfl fun η _ => by rw [Finset.sum_comm, Finset.mul_sum]
      _ = _ := Finset.sum_comm
  have hconst : ∀ b' : Torus3D L, colS L σ F T b' = colS L σ F T b := fun b' => by
    rw [colS_add L σ hF hT b' (b - b'), add_sub_cancel]
  have hL : ((L : ℝ) ^ 3) ≠ 0 := pow_ne_zero 3 (Nat.cast_ne_zero.2 (NeZero.ne L))
  change colS L σ F T b = _
  rw [hsum, Finset.sum_congr rfl fun b' _ => hconst b', Finset.sum_const, Finset.card_univ, card_torus3D,
    nsmul_eq_mul, Nat.cast_pow, ← mul_assoc, inv_mul_cancel₀ hL, one_mul]

end

end Anderson3D.MomTime
