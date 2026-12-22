import Anderson3D.OperatorSpectral

/-!
# Finite propagation of powers of `ham3D` and agreement with the periodic torus

* `lat_pow_far`: `⟨δ_x, H^k δ_y⟩ = 0` when `k < l1Dist3D x y`.
* `tor_pow_eq`: the matrix entries of `(torusHam3D L σ ω)^k` between projected sites agree with
  the lattice entries of `(ham3D σ ω)^k`, as long as the box is large enough.
-/

namespace Anderson3D.MomTime

open Anderson3D.Operator

noncomputable section

/-- Evaluation at a site, as a `ℂ`-linear map on `Hilb3D`. -/
def evalAt (x : Site3D) : Hilb3D →ₗ[ℂ] ℂ where
  toFun ψ := (ψ : Site3D → ℂ) x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma evalAt_apply (x : Site3D) (ψ : Hilb3D) : evalAt x ψ = (ψ : Site3D → ℂ) x := rfl

/-- `H δ_y = -∑_j δ_{y + e_j} + σ ω(y) δ_y`. -/
lemma ham3D_siteBasis (σ : ℝ) (ω : Config3D) (y : Site3D) :
    ham3D σ ω (siteBasis y) =
      -(∑ j : Fin 6, siteBasis (y + unitStep3D j)) +
        ((σ : ℂ) * (signVal (ω y) : ℂ)) • siteBasis y := by
  apply lp.ext
  funext z
  show (ham3D σ ω (siteBasis y) : Site3D → ℂ) z = evalAt z (-(∑ j : Fin 6,
    siteBasis (y + unitStep3D j)) + ((σ : ℂ) * (signVal (ω y) : ℂ)) • siteBasis y)
  rw [ham3D_apply]
  simp only [map_add, map_neg, map_sum, map_smul, evalAt_apply, smul_eq_mul, siteBasis_apply,
    sub_eq_iff_eq_add]
  by_cases hzy : z = y
  · rw [hzy]
  · rw [ite_eq_right hzy, mul_zero, mul_zero]

lemma op_mul_ham_siteBasis (T : Op3D) (σ : ℝ) (ω : Config3D) (y x : Site3D) :
    ((T * ham3D σ ω) (siteBasis y)) x =
      -(∑ j : Fin 6, (T (siteBasis (y + unitStep3D j))) x) +
        (σ : ℂ) * (signVal (ω y) : ℂ) * (T (siteBasis y)) x := by
  show evalAt x (T (ham3D σ ω (siteBasis y))) = _
  rw [ham3D_siteBasis]
  simp only [map_add, map_neg, map_sum, map_smul, evalAt_apply, smul_eq_mul]

private lemma natAbs_step_sum (j : Fin 6) : ∑ i : Fin 3, (unitStep3D j i).natAbs = 1 := by
  fin_cases j <;> simp [unitStep3D, Fin.sum_univ_three]

lemma l1_le_step (x y : Site3D) (j : Fin 6) :
    l1Dist3D x y ≤ l1Dist3D x (y + unitStep3D j) + 1 := by
  unfold l1Dist3D
  rw [← natAbs_step_sum j, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  have h : x i - y i = (x i - (y + unitStep3D j) i) + unitStep3D j i := by
    simp only [Pi.add_apply]; ring
  rw [h]
  exact Int.natAbs_add_le _ _

theorem lat_pow_far (σ : ℝ) (ω : Config3D) (x y : Site3D) (k : ℕ) (hk : k < l1Dist3D x y) :
    (((ham3D σ ω) ^ k) (siteBasis y)) x = 0 := by
  induction k generalizing y with
  | zero =>
    rw [pow_zero, show ((1 : Op3D) (siteBasis y)) = siteBasis y from rfl, siteBasis_apply,
      ite_eq_right (by rintro rfl; simp [l1Dist3D] at hk)]
  | succ k ih =>
    rw [pow_succ, op_mul_ham_siteBasis, ih y (by omega),
      Finset.sum_eq_zero (fun j _ => ih _ (by have := l1_le_step x y j; omega))]
    ring

lemma linf_add_step_le (y : Site3D) (j : Fin 6) :
    linfDist3D (y + unitStep3D j) 0 ≤ linfDist3D y 0 + 1 := by
  have h1 : linfDist3D (y + unitStep3D j) y ≤ 1 := by
    unfold linfDist3D
    fin_cases j <;> simp [unitStep3D]
  have h2 := linfDist3D_triangle (y + unitStep3D j) y 0
  omega

lemma proj_add_step (L : ℕ) (y : Site3D) (j : Fin 6) :
    projTorus L (y + unitStep3D j) = projTorus L y + torusStep L j := by
  funext i
  simp only [projTorus, torusStep, Pi.add_apply, Int.cast_add]

lemma tor_mul_ham_apply (L : ℕ) [NeZero L] (σ : ℝ) (ω : Config3D)
    (P : Matrix (Torus3D L) (Torus3D L) ℂ) (a b : Torus3D L) :
    (P * torusHam3D L σ ω) a b =
      -(∑ j : Fin 6, P a (b + torusStep L j)) +
        (σ : ℂ) * (signVal (ω (torusRep L b)) : ℂ) * P a b := by
  have hcol : ∀ c : Torus3D L, torusHam3D L σ ω c b =
      -(∑ j : Fin 6, if b + torusStep L j = c then (1 : ℂ) else 0) +
        (σ : ℂ) * (if c = b then (signVal (ω (torusRep L b)) : ℂ) else 0) := by
    intro c
    simp only [torusHam3D, torusAdj3D, torusPot3D, Matrix.add_apply, Matrix.neg_apply,
      Matrix.smul_apply, Matrix.diagonal_apply, smul_eq_mul, eq_sub_iff_add_eq]
    by_cases h : c = b
    · rw [h]
    · rw [ite_eq_right h, ite_eq_right h]
  rw [Matrix.mul_apply]
  simp only [hcol, mul_add, mul_neg, Finset.mul_sum, Finset.sum_add_distrib,
    Finset.sum_neg_distrib]
  rw [Finset.sum_comm]
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte]
  ring

theorem tor_pow_eq (L : ℕ) [NeZero L] (σ : ℝ) (ω : Config3D) (x y : Site3D) (k : ℕ)
    (hy : 2 * (linfDist3D y 0 + k) < L) (hx : 2 * linfDist3D x 0 < L) :
    ((torusHam3D L σ ω) ^ k) (projTorus L x) (projTorus L y) =
      (((ham3D σ ω) ^ k) (siteBasis y)) x := by
  induction k generalizing y with
  | zero =>
    have hy0 : 2 * linfDist3D y 0 < L := by omega
    rw [pow_zero, pow_zero, show ((1 : Op3D) (siteBasis y)) = siteBasis y from rfl,
      Matrix.one_apply, siteBasis_apply]
    by_cases h : x = y
    · rw [h, ite_eq_left rfl, ite_eq_left rfl]
    · have hp : projTorus L x ≠ projTorus L y := by
        intro hp
        apply h
        have := congrArg (torusRep L) hp
        rwa [torusRep_projTorus hx, torusRep_projTorus hy0] at this
      rw [ite_eq_right h, ite_eq_right hp]
  | succ k ih =>
    have hy0 : 2 * linfDist3D y 0 < L := by omega
    have hsum : ∑ j : Fin 6, ((torusHam3D L σ ω) ^ k) (projTorus L x)
        (projTorus L y + torusStep L j) =
        ∑ j : Fin 6, (((ham3D σ ω) ^ k) (siteBasis (y + unitStep3D j))) x := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← proj_add_step, ih _ (by have := linf_add_step_le y j; omega)]
    rw [pow_succ, pow_succ, tor_mul_ham_apply, op_mul_ham_siteBasis, ih y (by omega),
      torusRep_projTorus hy0, hsum]

end

end Anderson3D.MomTime
