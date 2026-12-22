import Anderson3D.MomTimeIface
import Anderson3D.DensPoint
import Anderson3D.ResetAndGeometry

/-!
# Periodic position functions on the torus

For `θL L = 2π / L` and a coordinate `j`, `Xc L j a = cos (θL L · a_j)` and `Xs L j a = sin (θL L · a_j)` are
well-defined functions on `Torus3D L` (the argument has period `L`).

* `opNormLe_schur` : Schur test (row and column sums of `‖A a b‖` at most `C`).
* `opXc1`, `opXc2`, `opXs1`, `opXs2` : `‖[X, H]‖ ≤ 6 θ`, `‖[X, [X, H]]‖ ≤ 6 θ²` for the torus Hamiltonian.
* `eigOf_le` : the eigenvalues of the torus Hamiltonian lie in `[-(6 + |σ|), 6 + |σ|]`.
* `resOf_eq` : the torus resolvent is the resolvent `res` of the functional calculus.
* `dist_upper_c`, `dist_upper_s`, `dist_lower` : comparison of `X`-differences with the torus `ℓ¹` distance.
-/

set_option linter.unusedSectionVars false

namespace Anderson3D.MomTime

open Finset Matrix Real AndersonTools.Traces Anderson3D.Msd Anderson3D.Damp
open Anderson3D.TraceBridge Anderson3D.Operator
open scoped BigOperators

noncomputable section

/-- **Schur test.** -/
theorem opNormLe_schur {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℂ) {C : ℝ} (hC : 0 ≤ C)
    (hr : ∀ a, ∑ b, ‖A a b‖ ≤ C) (hc : ∀ b, ∑ a, ‖A a b‖ ≤ C) : OpNormLe A C := by
  rw [opNormLe_iff_sq _ hC]
  intro v
  have h1 : ∀ a, ‖(A *ᵥ v) a‖ ^ 2 ≤ C * ∑ b, ‖A a b‖ * ‖v b‖ ^ 2 := by
    intro a
    have e1 : ‖(A *ᵥ v) a‖ ≤ ∑ b, ‖A a b‖ * ‖v b‖ := by
      rw [Matrix.mulVec, dotProduct]
      exact (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun b _ => norm_mul _ _))
    have e2 : (∑ b, ‖A a b‖ * ‖v b‖) ^ 2 ≤ (∑ b, ‖A a b‖) * ∑ b, ‖A a b‖ * ‖v b‖ ^ 2 :=
      Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun b _ => norm_nonneg _) (fun b _ => by positivity)
        (fun b _ => le_of_eq (by ring))
    have e3 : 0 ≤ ∑ b, ‖A a b‖ * ‖v b‖ ^ 2 := Finset.sum_nonneg fun b _ => by positivity
    calc ‖(A *ᵥ v) a‖ ^ 2 ≤ (∑ b, ‖A a b‖ * ‖v b‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) e1 2
      _ ≤ (∑ b, ‖A a b‖) * ∑ b, ‖A a b‖ * ‖v b‖ ^ 2 := e2
      _ ≤ C * ∑ b, ‖A a b‖ * ‖v b‖ ^ 2 := mul_le_mul_of_nonneg_right (hr a) e3
  unfold vecNormSq
  have e4 : ∑ a, ∑ b, ‖A a b‖ * ‖v b‖ ^ 2 = ∑ b, (∑ a, ‖A a b‖) * ‖v b‖ ^ 2 := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun b _ => (Finset.sum_mul _ _ _).symm
  calc ∑ a, ‖(A *ᵥ v) a‖ ^ 2 ≤ ∑ a, C * ∑ b, ‖A a b‖ * ‖v b‖ ^ 2 := Finset.sum_le_sum fun a _ => h1 a
    _ = C * ∑ b, (∑ a, ‖A a b‖) * ‖v b‖ ^ 2 := by rw [← Finset.mul_sum, e4]
    _ ≤ C * ∑ b, C * ‖v b‖ ^ 2 :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_right (hc b) (sq_nonneg _)) hC
    _ = C ^ 2 * ∑ b, ‖v b‖ ^ 2 := by rw [← Finset.mul_sum]; ring

/-- `2π / L`. -/
def θL (L : ℕ) : ℝ := 2 * Real.pi / L

/-- `cos (θL L · a_j)`. -/
def Xc (L : ℕ) (j : Fin 3) (a : Torus3D L) : ℝ := Real.cos (θL L * ((a j).val : ℝ))

/-- `sin (θL L · a_j)`. -/
def Xs (L : ℕ) (j : Fin 3) (a : Torus3D L) : ℝ := Real.sin (θL L * ((a j).val : ℝ))

section Torus

variable (L : ℕ) [NeZero L]

lemma θL_pos : 0 < θL L := by
  have : (0 : ℝ) < L := by exact_mod_cast NeZero.pos L
  unfold θL; positivity

lemma θL_mul : θL L * L = 2 * Real.pi := by
  have : (L : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne L
  unfold θL; field_simp

/-- A `2π`-periodic function evaluated at `θL L · x` only depends on `x mod L`. -/
lemma per_val (g : ℝ → ℝ) (hp : ∀ u (q : ℕ), g (u + q * (2 * Real.pi)) = g u) (x y : ZMod L) :
    g (θL L * (x.val : ℝ)) = g (θL L * (y.val : ℝ) + θL L * ((x - y).val : ℝ)) := by
  obtain ⟨N, hN⟩ : ∃ N, N = y.val + (x - y).val := ⟨_, rfl⟩
  have h1 : (N : ZMod L) = x := by
    rw [hN, Nat.cast_add, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, add_sub_cancel]
  have h2 : x.val = N % L := by rw [← h1, ZMod.val_natCast]
  have h3 : N = x.val + N / L * L := by rw [h2, mul_comm]; exact (Nat.mod_add_div N L).symm
  have h5 : y.val + (x - y).val = x.val + N / L * L := by rw [← hN]; exact h3
  have h6 : ((y.val : ℝ) + ((x - y).val : ℝ)) = (x.val : ℝ) + ((N / L : ℕ) : ℝ) * L := by exact_mod_cast h5
  have h4 : θL L * (y.val : ℝ) + θL L * ((x - y).val : ℝ) = θL L * x.val + ((N / L : ℕ) : ℝ) * (2 * Real.pi) := by
    rw [← θL_mul L, ← mul_add, h6]; ring
  rw [h4, hp]

/-- A `1`-Lipschitz, `2π`-periodic function: differences are bounded by `θL L` times the cyclic distance. -/
lemma lip_val (g : ℝ → ℝ) (hl : ∀ u h, |g (u + h) - g u| ≤ |h|)
    (hp : ∀ u (q : ℕ), g (u + q * (2 * Real.pi)) = g u) (x y : ZMod L) :
    |g (θL L * (x.val : ℝ)) - g (θL L * (y.val : ℝ))| ≤ θL L * (ResetGeom.zmodDist x y : ℝ) := by
  have h1 : ∀ x y : ZMod L, |g (θL L * (x.val : ℝ)) - g (θL L * (y.val : ℝ))| ≤ θL L * ((x - y).val : ℝ) :=
    fun x y => by
      rw [per_val L g hp x y]
      exact (hl _ _).trans (le_of_eq (abs_of_nonneg (mul_nonneg (θL_pos L).le (Nat.cast_nonneg _))))
  unfold ResetGeom.zmodDist
  rcases min_choice (x - y).val (y - x).val with h | h <;> rw [h]
  · exact h1 x y
  · rw [abs_sub_comm]; exact h1 y x

lemma cos_lip (u h : ℝ) : |Real.cos (u + h) - Real.cos u| ≤ |h| :=
  (Real.abs_cos_sub_cos_le (u + h) u).trans_eq (by rw [add_sub_cancel_left])

lemma sin_lip (u h : ℝ) : |Real.sin (u + h) - Real.sin u| ≤ |h| :=
  (Real.abs_sin_sub_sin_le (u + h) u).trans_eq (by rw [add_sub_cancel_left])

/-- Neighbours are at cyclic distance at most `1` in every coordinate. -/
lemma nb_dist (a : Torus3D L) (k : Fin 6) (j : Fin 3) :
    ResetGeom.zmodDist (a j) ((a - torusStep L k) j) ≤ 1 := by
  have hs : (a - torusStep L k) j = a j - ((unitStep3D k j : ℤ) : ZMod L) := rfl
  have hu : unitStep3D k j = 0 ∨ unitStep3D k j = 1 ∨ unitStep3D k j = -1 := by
    fin_cases k <;> fin_cases j <;> simp [unitStep3D]
  unfold ResetGeom.zmodDist
  rw [hs, sub_sub_cancel, sub_sub_cancel_left]
  rcases hu with h | h | h <;> rw [h]
  · simp
  · exact (min_le_left _ _).trans (by rw [Int.cast_one, ZMod.val_one_eq_one_mod]; exact Nat.mod_le _ _)
  · exact (min_le_right _ _).trans (by rw [Int.cast_neg, Int.cast_one, neg_neg, ZMod.val_one_eq_one_mod]; exact Nat.mod_le _ _)

lemma X_nb (g : ℝ → ℝ) (hl : ∀ u h, |g (u + h) - g u| ≤ |h|)
    (hp : ∀ u (q : ℕ), g (u + q * (2 * Real.pi)) = g u) (j : Fin 3) (a : Torus3D L) (k : Fin 6) :
    |g (θL L * ((a j).val : ℝ)) - g (θL L * (((a - torusStep L k) j).val : ℝ))| ≤ θL L := by
  refine (lip_val L g hl hp _ _).trans ?_
  have h := nb_dist L a k j
  calc θL L * (ResetGeom.zmodDist (a j) ((a - torusStep L k) j) : ℝ) ≤ θL L * 1 :=
        mul_le_mul_of_nonneg_left (by exact_mod_cast h) (θL_pos L).le
    _ = θL L := mul_one _

/-- Off the diagonal the torus Hamiltonian is minus the adjacency matrix. -/
lemma ham_off (σ : ℝ) (η : Torus3D L → Bool) {a b : Torus3D L} (hab : a ≠ b) :
    torusHam3DOf L σ η a b = -(∑ k : Fin 6, if b = a - torusStep L k then (1 : ℂ) else 0) := by
  have e : torusHam3DOf L σ η a b = -(∑ k : Fin 6, if b = a - torusStep L k then (1 : ℂ) else 0) +
      (σ : ℂ) * Matrix.diagonal (fun u => (signVal (η u) : ℂ)) a b := rfl
  rw [e, Matrix.diagonal_apply_ne _ hab, mul_zero, add_zero]

lemma nsum_le (a b : Torus3D L) :
    ‖∑ k : Fin 6, if b = a - torusStep L k then (1 : ℂ) else 0‖ ≤
      ∑ k : Fin 6, if b = a - torusStep L k then (1 : ℝ) else 0 := by
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  split_ifs <;> simp

lemma ent_le (σ : ℝ) (η : Torus3D L → Bool) (a b : Torus3D L) {D c : ℝ} (hc : 0 ≤ c) (h0 : a = b → D = 0)
    (hD : 0 ≤ D) (hDc : ∀ k, b = a - torusStep L k → D ≤ c) :
    D * ‖torusHam3DOf L σ η a b‖ ≤ ∑ k : Fin 6, if b = a - torusStep L k then c else 0 := by
  by_cases hab : a = b
  · rw [h0 hab, zero_mul]
    refine Finset.sum_nonneg fun k _ => ?_
    split_ifs
    exacts [hc, le_rfl]
  · rw [ham_off L σ η hab, norm_neg]
    refine (mul_le_mul_of_nonneg_left (nsum_le L a b) hD).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    split_ifs with h
    · rw [mul_one]; exact hDc k h
    · rw [mul_zero]

/-- Schur test for matrices dominated by the neighbour pattern. -/
lemma opNormLe_nb (A : Matrix (Torus3D L) (Torus3D L) ℂ) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ a b, ‖A a b‖ ≤ ∑ k : Fin 6, if b = a - torusStep L k then c else 0) : OpNormLe A (6 * c) := by
  refine opNormLe_schur A (mul_nonneg (by norm_num) hc) (fun a => ?_) (fun b => ?_)
  · refine (Finset.sum_le_sum fun b _ => h a b).trans (le_of_eq ?_)
    rw [Finset.sum_comm]
    simp
  · refine (Finset.sum_le_sum fun a _ => h a b).trans (le_of_eq ?_)
    have e : ∀ (a : Torus3D L) (k : Fin 6), (b = a - torusStep L k) ↔ (a = b + torusStep L k) := fun a k =>
      ⟨fun h => by rw [h, sub_add_cancel], fun h => by rw [h, add_sub_cancel_right]⟩
    simp only [e]
    rw [Finset.sum_comm]
    simp

lemma opX1 (g : ℝ → ℝ) (hl : ∀ u h, |g (u + h) - g u| ≤ |h|)
    (hp : ∀ u (q : ℕ), g (u + q * (2 * Real.pi)) = g u) (σ : ℝ) (η : Torus3D L → Bool) (j : Fin 3) :
    OpNormLe (cm (fun a => g (θL L * ((a j).val : ℝ))) (torusHam3DOf L σ η)) (6 * θL L) := by
  refine opNormLe_nb L _ (θL_pos L).le fun a b => ?_
  have hn : ‖cm (fun a => g (θL L * ((a j).val : ℝ))) (torusHam3DOf L σ η) a b‖ =
      |g (θL L * ((a j).val : ℝ)) - g (θL L * ((b j).val : ℝ))| * ‖torusHam3DOf L σ η a b‖ := by
    show ‖((g (θL L * ((a j).val : ℝ)) - g (θL L * ((b j).val : ℝ)) : ℝ) : ℂ) * torusHam3DOf L σ η a b‖ = _
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  rw [hn]
  refine ent_le L σ η a b (θL_pos L).le (fun h => by rw [h, sub_self, abs_zero]) (abs_nonneg _) fun k hk => ?_
  rw [hk]; exact X_nb L g hl hp j a k

lemma opX2 (g : ℝ → ℝ) (hl : ∀ u h, |g (u + h) - g u| ≤ |h|)
    (hp : ∀ u (q : ℕ), g (u + q * (2 * Real.pi)) = g u) (σ : ℝ) (η : Torus3D L → Bool) (j : Fin 3) :
    OpNormLe (cm (fun a => g (θL L * ((a j).val : ℝ))) (cm (fun a => g (θL L * ((a j).val : ℝ)))
      (torusHam3DOf L σ η))) (6 * θL L ^ 2) := by
  refine opNormLe_nb L _ (sq_nonneg _) fun a b => ?_
  have hn : ‖cm (fun a => g (θL L * ((a j).val : ℝ))) (cm (fun a => g (θL L * ((a j).val : ℝ)))
      (torusHam3DOf L σ η)) a b‖ =
      (|g (θL L * ((a j).val : ℝ)) - g (θL L * ((b j).val : ℝ))| *
        |g (θL L * ((a j).val : ℝ)) - g (θL L * ((b j).val : ℝ))|) * ‖torusHam3DOf L σ η a b‖ := by
    show ‖((g (θL L * ((a j).val : ℝ)) - g (θL L * ((b j).val : ℝ)) : ℝ) : ℂ) *
      (((g (θL L * ((a j).val : ℝ)) - g (θL L * ((b j).val : ℝ)) : ℝ) : ℂ) * torusHam3DOf L σ η a b)‖ = _
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_assoc]
  rw [hn]
  refine ent_le L σ η a b (sq_nonneg _) (fun h => by rw [h, sub_self, abs_zero, mul_zero])
    (mul_nonneg (abs_nonneg _) (abs_nonneg _)) fun k hk => ?_
  rw [hk, sq]
  have h := X_nb L g hl hp j a k
  exact mul_le_mul h h (abs_nonneg _) (θL_pos L).le

lemma per_cos : ∀ u (q : ℕ), Real.cos (u + q * (2 * Real.pi)) = Real.cos u := Real.cos_add_nat_mul_two_pi
lemma per_sin : ∀ u (q : ℕ), Real.sin (u + q * (2 * Real.pi)) = Real.sin u := Real.sin_add_nat_mul_two_pi

theorem opXc1 (σ : ℝ) (η : Torus3D L → Bool) (j : Fin 3) :
    OpNormLe (cm (Xc L j) (torusHam3DOf L σ η)) (6 * θL L) :=
  opX1 L Real.cos cos_lip per_cos σ η j

theorem opXc2 (σ : ℝ) (η : Torus3D L → Bool) (j : Fin 3) :
    OpNormLe (cm (Xc L j) (cm (Xc L j) (torusHam3DOf L σ η))) (6 * θL L ^ 2) :=
  opX2 L Real.cos cos_lip per_cos σ η j

theorem opXs1 (σ : ℝ) (η : Torus3D L → Bool) (j : Fin 3) :
    OpNormLe (cm (Xs L j) (torusHam3DOf L σ η)) (6 * θL L) :=
  opX1 L Real.sin sin_lip per_sin σ η j

theorem opXs2 (σ : ℝ) (η : Torus3D L → Bool) (j : Fin 3) :
    OpNormLe (cm (Xs L j) (cm (Xs L j) (torusHam3DOf L σ η))) (6 * θL L ^ 2) :=
  opX2 L Real.sin sin_lip per_sin σ η j

/-- Operator bound of the torus Hamiltonian. -/
lemma opHam (σ : ℝ) (η : Torus3D L → Bool) : OpNormLe (torusHam3DOf L σ η) (6 + |σ|) := by
  have h1 : OpNormLe (-torusAdj3D L) 6 := by
    have h := opNormLe_nb L (torusAdj3D L) zero_le_one (fun a b => nsum_le L a b)
    rw [mul_one] at h
    exact opNormLe_neg h
  have h2 : OpNormLe ((σ : ℂ) • torusPot3DOf L η) |σ| := by
    have h3 : OpNormLe (torusPot3DOf L η) 1 := opNormLe_diagonal _ zero_le_one fun u => by
      cases η u <;> simp [signVal]
    have h := opNormLe_smul (σ : ℂ) h3
    rwa [Complex.norm_real, Real.norm_eq_abs, mul_one] at h
  exact opNormLe_add h1 h2

theorem eigOf_le (σ : ℝ) (η : Torus3D L → Bool) (k : Torus3D L) :
    |(Dens.torusHam_herm L σ η).eigenvalues k| ≤ 6 + |σ| := by
  have hv := (opHam L σ η).2 ((Dens.torusHam_herm L σ η).eigenvectorBasis k).ofLp
  rw [mulVec_eigenvectorBasis_csmul, vecNorm_smul, vecNorm_eigenvectorBasis, mul_one, mul_one,
    Complex.norm_real, Real.norm_eq_abs] at hv
  exact hv

theorem resOf_eq (σ : ℝ) (η : Torus3D L → Bool) {t : ℝ} (ht : 0 < t) (E : ℝ) :
    torusRes3DOf L σ η ((E : ℂ) + Complex.I * (t : ℂ)) = res (Dens.torusHam_herm L σ η) t E := by
  unfold torusRes3DOf res
  rw [← fn_shift (Dens.torusHam_herm L σ η)]
  refine Matrix.inv_eq_right_inv ?_
  have hf : (fun x : ℝ => ((x : ℂ) - ((E : ℂ) + Complex.I * (t : ℂ))) * ((x : ℂ) - ((E : ℂ) + (t : ℂ) * Complex.I))⁻¹)
      = fun _ => 1 := by
    funext x
    have hne : ((x : ℂ) - ((E : ℂ) + (t : ℂ) * Complex.I)) ≠ 0 := by
      intro h
      have h' := congrArg Complex.im h
      simp at h'
      linarith
    rw [mul_comm Complex.I (t : ℂ), mul_inv_cancel₀ hne]
  rw [fn_mul, hf, fn_one]

theorem dist_upper_gen (g : ℝ → ℝ) (hl : ∀ u h, |g (u + h) - g u| ≤ |h|)
    (hp : ∀ u (q : ℕ), g (u + q * (2 * Real.pi)) = g u) (j : Fin 3) (a b : Torus3D L) :
    (g (θL L * ((a j).val : ℝ)) - g (θL L * ((b j).val : ℝ))) ^ 4 ≤
      θL L ^ 4 * (ResetGeom.torusL1Dist L a b : ℝ) ^ 4 := by
  have h1 := lip_val L g hl hp (a j) (b j)
  have h2 : ResetGeom.zmodDist (a j) (b j) ≤ ResetGeom.torusL1Dist L a b :=
    Finset.single_le_sum (f := fun i => ResetGeom.zmodDist (a i) (b i)) (fun i _ => Nat.zero_le _) (Finset.mem_univ j)
  have h3 : |g (θL L * ((a j).val : ℝ)) - g (θL L * ((b j).val : ℝ))| ≤ θL L * (ResetGeom.torusL1Dist L a b : ℝ) :=
    h1.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast h2) (θL_pos L).le)
  calc (g (θL L * ((a j).val : ℝ)) - g (θL L * ((b j).val : ℝ))) ^ 4
        = |g (θL L * ((a j).val : ℝ)) - g (θL L * ((b j).val : ℝ))| ^ 4 := by
          exact (Even.pow_abs ⟨2, rfl⟩ _).symm
    _ ≤ (θL L * (ResetGeom.torusL1Dist L a b : ℝ)) ^ 4 := pow_le_pow_left₀ (abs_nonneg _) h3 4
    _ = θL L ^ 4 * (ResetGeom.torusL1Dist L a b : ℝ) ^ 4 := mul_pow _ _ _

theorem dist_upper_c (j : Fin 3) (a b : Torus3D L) :
    (Xc L j a - Xc L j b) ^ 4 ≤ θL L ^ 4 * (ResetGeom.torusL1Dist L a b : ℝ) ^ 4 :=
  dist_upper_gen L Real.cos cos_lip per_cos j a b

theorem dist_upper_s (j : Fin 3) (a b : Torus3D L) :
    (Xs L j a - Xs L j b) ^ 4 ≤ θL L ^ 4 * (ResetGeom.torusL1Dist L a b : ℝ) ^ 4 :=
  dist_upper_gen L Real.sin sin_lip per_sin j a b

/-- One step of the lower bound: a shift by `h ∈ [0, π]` moves `(cos, sin)` by at least `2 h / π`. -/
lemma shift_lower (v h : ℝ) (h0 : 0 ≤ h) (hπ : h ≤ Real.pi) :
    8 * h ^ 4 ≤ Real.pi ^ 4 * ((Real.cos (v + h) - Real.cos v) ^ 4 + (Real.sin (v + h) - Real.sin v) ^ 4) := by
  have hpi := Real.pi_pos
  obtain ⟨P, hP⟩ : ∃ P, P = (Real.cos (v + h) - Real.cos v) ^ 2 := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = (Real.sin (v + h) - Real.sin v) ^ 2 := ⟨_, rfl⟩
  have hPQ : P + Q = 4 * Real.sin (h / 2) ^ 2 := by
    rw [hP, hQ, Real.cos_add, Real.sin_add]
    have h1 := Real.sin_sq_add_cos_sq v
    have h2 := Real.sin_sq_add_cos_sq h
    have h3 : Real.cos h = 2 * Real.cos (h / 2) ^ 2 - 1 := by
      rw [← Real.cos_two_mul]; ring_nf
    have h4 := Real.sin_sq_add_cos_sq (h / 2)
    linear_combination ((Real.cos h - 1) ^ 2 + Real.sin h ^ 2) * h1 + h2 - 2 * h3 - 4 * h4
  have hj : 2 / Real.pi * (h / 2) ≤ Real.sin (h / 2) := Real.mul_le_sin (by linarith) (by linarith)
  have e : Real.pi * (2 / Real.pi * (h / 2)) = h := by field_simp
  have hs : h ≤ Real.pi * Real.sin (h / 2) := by
    calc h = Real.pi * (2 / Real.pi * (h / 2)) := e.symm
      _ ≤ Real.pi * Real.sin (h / 2) := mul_le_mul_of_nonneg_left hj hpi.le
  have hsq : h ^ 2 ≤ (Real.pi * Real.sin (h / 2)) ^ 2 := pow_le_pow_left₀ h0 hs 2
  have hPQ' : 4 * h ^ 2 ≤ Real.pi ^ 2 * (P + Q) := by
    rw [hPQ]
    calc 4 * h ^ 2 ≤ 4 * (Real.pi * Real.sin (h / 2)) ^ 2 := by linarith
      _ = Real.pi ^ 2 * (4 * Real.sin (h / 2) ^ 2) := by ring
  have hP0 : 0 ≤ P := by rw [hP]; positivity
  have hQ0 : 0 ≤ Q := by rw [hQ]; positivity
  have q1 : (P + Q) ^ 2 ≤ 2 * (P ^ 2 + Q ^ 2) := by nlinarith [sq_nonneg (P - Q)]
  have q2 : 16 * h ^ 4 ≤ (Real.pi ^ 2 * (P + Q)) ^ 2 := by
    calc 16 * h ^ 4 = (4 * h ^ 2) ^ 2 := by ring
      _ ≤ (Real.pi ^ 2 * (P + Q)) ^ 2 := pow_le_pow_left₀ (by positivity) hPQ' 2
  have q3 := mul_le_mul_of_nonneg_left q1 (by positivity : (0 : ℝ) ≤ Real.pi ^ 4)
  have e1 : (Real.cos (v + h) - Real.cos v) ^ 4 = P ^ 2 := by rw [hP]; ring
  have e2 : (Real.sin (v + h) - Real.sin v) ^ 4 = Q ^ 2 := by rw [hQ]; ring
  rw [e1, e2]
  nlinarith [q2, q3]

lemma two_zmodDist_le (x y : ZMod L) : 2 * ResetGeom.zmodDist x y ≤ L := by
  unfold ResetGeom.zmodDist
  have hlt := ZMod.val_lt (x - y)
  rw [show y - x = -(x - y) from (neg_sub x y).symm, ZMod.neg_val]
  split_ifs
  · simp
  · have := min_le_left (x - y).val (L - (x - y).val)
    have := min_le_right (x - y).val (L - (x - y).val)
    omega

lemma coord_lower (x y : ZMod L) :
    8 * (θL L * (ResetGeom.zmodDist x y : ℝ)) ^ 4 ≤ Real.pi ^ 4 *
      ((Real.cos (θL L * (x.val : ℝ)) - Real.cos (θL L * (y.val : ℝ))) ^ 4 +
        (Real.sin (θL L * (x.val : ℝ)) - Real.sin (θL L * (y.val : ℝ))) ^ 4) := by
  have hz : θL L * (ResetGeom.zmodDist x y : ℝ) ≤ Real.pi := by
    have hL : (0 : ℝ) < L := by exact_mod_cast NeZero.pos L
    have h2 : (2 * ResetGeom.zmodDist x y : ℝ) ≤ L := by exact_mod_cast two_zmodDist_le L x y
    rw [θL, div_mul_eq_mul_div, div_le_iff₀ hL]
    nlinarith [Real.pi_pos]
  have hz0 : 0 ≤ θL L * (ResetGeom.zmodDist x y : ℝ) := mul_nonneg (θL_pos L).le (Nat.cast_nonneg _)
  revert hz hz0
  unfold ResetGeom.zmodDist
  rcases min_choice (x - y).val (y - x).val with h | h <;> rw [h] <;> intro hz hz0
  · rw [per_val L Real.cos per_cos x y, per_val L Real.sin per_sin x y]
    exact shift_lower _ _ hz0 hz
  · rw [per_val L Real.cos per_cos y x, per_val L Real.sin per_sin y x]
    calc 8 * (θL L * ((y - x).val : ℝ)) ^ 4 ≤ Real.pi ^ 4 *
          ((Real.cos (θL L * (x.val : ℝ) + θL L * ((y - x).val : ℝ)) - Real.cos (θL L * (x.val : ℝ))) ^ 4 +
            (Real.sin (θL L * (x.val : ℝ) + θL L * ((y - x).val : ℝ)) - Real.sin (θL L * (x.val : ℝ))) ^ 4) :=
          shift_lower _ _ hz0 hz
      _ = _ := by ring

lemma sum3_lower (θ p z0 z1 z2 S0 S1 S2 : ℝ) (hθ : 0 < θ) (h0 : 8 * (θ * z0) ^ 4 ≤ p ^ 4 * S0)
    (h1 : 8 * (θ * z1) ^ 4 ≤ p ^ 4 * S1) (h2 : 8 * (θ * z2) ^ 4 ≤ p ^ 4 * S2) :
    (z0 + z1 + z2) ^ 4 ≤ 27 * p ^ 4 / (8 * θ ^ 4) * (S0 + S1 + S2) := by
  have q1 : (z0 + z1 + z2) ^ 2 ≤ 3 * (z0 ^ 2 + z1 ^ 2 + z2 ^ 2) := by
    nlinarith [sq_nonneg (z0 - z1), sq_nonneg (z1 - z2), sq_nonneg (z0 - z2)]
  have q2 : (z0 ^ 2 + z1 ^ 2 + z2 ^ 2) ^ 2 ≤ 3 * (z0 ^ 4 + z1 ^ 4 + z2 ^ 4) := by
    nlinarith [sq_nonneg (z0 ^ 2 - z1 ^ 2), sq_nonneg (z1 ^ 2 - z2 ^ 2), sq_nonneg (z0 ^ 2 - z2 ^ 2)]
  have q3 : (z0 + z1 + z2) ^ 4 ≤ 27 * (z0 ^ 4 + z1 ^ 4 + z2 ^ 4) := by
    calc (z0 + z1 + z2) ^ 4 = ((z0 + z1 + z2) ^ 2) ^ 2 := by ring
      _ ≤ (3 * (z0 ^ 2 + z1 ^ 2 + z2 ^ 2)) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) q1 2
      _ = 9 * (z0 ^ 2 + z1 ^ 2 + z2 ^ 2) ^ 2 := by ring
      _ ≤ 9 * (3 * (z0 ^ 4 + z1 ^ 4 + z2 ^ 4)) := mul_le_mul_of_nonneg_left q2 (by norm_num)
      _ = 27 * (z0 ^ 4 + z1 ^ 4 + z2 ^ 4) := by ring
  have hθ4 : 0 < 8 * θ ^ 4 := by positivity
  rw [div_mul_eq_mul_div, le_div_iff₀ hθ4]
  calc (z0 + z1 + z2) ^ 4 * (8 * θ ^ 4) ≤ 27 * (z0 ^ 4 + z1 ^ 4 + z2 ^ 4) * (8 * θ ^ 4) :=
        mul_le_mul_of_nonneg_right q3 hθ4.le
    _ = 27 * (8 * (θ * z0) ^ 4 + 8 * (θ * z1) ^ 4 + 8 * (θ * z2) ^ 4) := by ring
    _ ≤ 27 * (p ^ 4 * S0 + p ^ 4 * S1 + p ^ 4 * S2) := by linarith
    _ = 27 * p ^ 4 * (S0 + S1 + S2) := by ring

theorem dist_lower (a b : Torus3D L) :
    (ResetGeom.torusL1Dist L a b : ℝ) ^ 4 ≤ 27 * Real.pi ^ 4 / (8 * θL L ^ 4) *
      ∑ j, ((Xc L j a - Xc L j b) ^ 4 + (Xs L j a - Xs L j b) ^ 4) := by
  have hc : ∀ j, 8 * (θL L * (ResetGeom.zmodDist (a j) (b j) : ℝ)) ^ 4 ≤
      Real.pi ^ 4 * ((Xc L j a - Xc L j b) ^ 4 + (Xs L j a - Xs L j b) ^ 4) := fun j => coord_lower L (a j) (b j)
  rw [ResetGeom.torusL1Dist, Nat.cast_sum, Fin.sum_univ_three, Fin.sum_univ_three]
  exact sum3_lower _ _ _ _ _ _ _ _ (θL_pos L) (hc 0) (hc 1) (hc 2)

end Torus

end

end Anderson3D.MomTime
