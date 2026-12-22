import Anderson3D.MomAvgRank

/-!
# Removal of the damping: matrices that are small up to small rank

`rk ε X` : the least rank of a matrix `Z` with `‖X - Z‖ ≤ ε`. This is the number of singular values above `ε`, but only
the calculus below is used.
* `rk_add`, `rk_mul`, `rk_hs` : sums, products, and the bound by the Hilbert-Schmidt norm.
* `hs_of_rk` : a bounded matrix with small `rk`, which is a matrix of moderate rank plus one with small
  Hilbert-Schmidt norm, has small Hilbert-Schmidt norm.
-/

set_option linter.unusedSectionVars false

namespace Anderson3D.Damp

open Finset Matrix AndersonTools.Traces Anderson3D.Msd
open scoped BigOperators ComplexOrder

noncomputable section

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Least rank of an approximation with error `ε`. -/
def rk (ε : ℝ) (X : Matrix n n ℂ) : ℕ := sInf {k | ∃ Z : Matrix n n ℂ, Z.rank ≤ k ∧ OpNormLe (X - Z) ε}

variable {ε ε' K : ℝ} {X Y Z : Matrix n n ℂ}

lemma op_zero (hε : 0 ≤ ε) : OpNormLe (0 : Matrix n n ℂ) ε := by
  refine ⟨hε, fun v => ?_⟩
  rw [Matrix.zero_mulVec, vecNorm_zero]; exact mul_nonneg hε (vecNorm_nonneg v)

lemma rk_spec (hε : 0 ≤ ε) (X : Matrix n n ℂ) : ∃ Z : Matrix n n ℂ, Z.rank ≤ rk ε X ∧ OpNormLe (X - Z) ε :=
  Nat.sInf_mem (s := {k | ∃ Z : Matrix n n ℂ, Z.rank ≤ k ∧ OpNormLe (X - Z) ε}) ⟨X.rank, X, le_rfl, by rw [sub_self]; exact op_zero hε⟩

lemma rk_le {k : ℕ} (hZ : Z.rank ≤ k) (h : OpNormLe (X - Z) ε) : rk ε X ≤ k := Nat.sInf_le ⟨Z, hZ, h⟩

lemma rk_mono (hε : 0 ≤ ε) (h : ε ≤ ε') : rk ε' X ≤ rk ε X := by
  obtain ⟨Z, h1, h2⟩ := rk_spec hε X
  exact rk_le h1 (opNormLe_mono h2 h)

lemma rk_zero (h : OpNormLe X ε) : rk ε X = 0 := Nat.le_zero.1 (rk_le (Z := 0) (by rw [Matrix.rank_zero]) (by rwa [sub_zero]))

lemma rk_add (hε : 0 ≤ ε) (hε' : 0 ≤ ε') : rk (ε + ε') (X + Y) ≤ rk ε X + rk ε' Y := by
  obtain ⟨Z, h1, h2⟩ := rk_spec hε X
  obtain ⟨Z', h3, h4⟩ := rk_spec hε' Y
  refine rk_le (Z := Z + Z') ((rank_add_le' _ _).trans (Nat.add_le_add h1 h3)) ?_
  rw [add_sub_add_comm]; exact opNormLe_add h2 h4

lemma rk_mul (hε : 0 ≤ ε) (hK : 0 ≤ K) : rk (ε * K) (X * Y) ≤ rk ε X + rk K Y := by
  obtain ⟨Z, h1, h2⟩ := rk_spec hε X
  obtain ⟨Z', h3, h4⟩ := rk_spec hK Y
  refine rk_le (Z := Z * (Y - Z') + X * Z') ((rank_add_le' _ _).trans (Nat.add_le_add ?_ ?_)) ?_
  · exact (Matrix.rank_mul_le_left _ _).trans h1
  · exact (Matrix.rank_mul_le_right _ _).trans h3
  · have e : X * Y - (Z * (Y - Z') + X * Z') = (X - Z) * (Y - Z') := by noncomm_ring
    rw [e]; exact opNormLe_mul h2 h4

lemma rk_mul_right (hε : 0 ≤ ε) (hY : OpNormLe Y K) : rk (ε * K) (X * Y) ≤ rk ε X := by
  have := rk_mul (X := X) (Y := Y) hε hY.1
  rwa [rk_zero hY, add_zero] at this

lemma rk_mul_left (hε : 0 ≤ ε) (hX : OpNormLe X K) : rk (K * ε) (X * Y) ≤ rk ε Y := by
  have := rk_mul (X := X) (Y := Y) hX.1 hε
  rwa [rk_zero hX, zero_add] at this

/-- Bound by the Hilbert-Schmidt norm. -/
lemma rk_hs (hε : 0 < ε) (X : Matrix n n ℂ) : (rk ε X : ℝ) * ε ^ 2 ≤ hsNormSq X := by
  obtain ⟨Q, h1, -, h3⟩ := exists_trunc X hε 1
  have hsch : schat 1 X = hsNormSq X := by
    have hP := isHermitian_conjTranspose_mul_self X
    rw [hsNormSq_eq_trace_conjTranspose_mul, hP.trace_eq_sum_eigenvalues, Complex.re_sum, schat]
    exact sum_congr rfl fun i _ => by simp
  rw [hsch, mul_one] at h3
  refine le_trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg ε)) h3
  exact_mod_cast rk_le (Z := X - X * Q) le_rfl (by rwa [sub_sub_cancel])

/-- Projection onto the row space, with its norms. -/
lemma exists_cut (Z : Matrix n n ℂ) : ∃ Q : Matrix n n ℂ, Z * (1 - Q) = 0 ∧ OpNormLe Q 1 ∧ OpNormLe (1 - Q) 1 ∧ hsNormSq Q = Z.rank ∧ Q.rank = Z.rank := by
  obtain ⟨Q, a1, a2, a3, a4⟩ := exists_proj Z
  have hr : Q.rank = Z.rank := by
    have := (rank_proj a1 a2).trans a4
    exact_mod_cast this
  have h1 : ∀ v, vecNormSq (Q *ᵥ v) + vecNormSq ((1 - Q) *ᵥ v) = vecNormSq v := fun v => by
    have hh : (1 - Q)ᴴ * (1 - Q) = 1 - Q := by
      rw [conjTranspose_sub, conjTranspose_one, a1]
      calc (1 - Q) * (1 - Q) = 1 - Q - Q + Q * Q := by noncomm_ring
        _ = _ := by rw [a2]; abel
    rw [← quad_gram, ← quad_gram, hh, a1, a2, ← Complex.add_re, ← cInner_add_right, ← Matrix.add_mulVec, add_sub_cancel, Matrix.one_mulVec, cInner_self_re]
  refine ⟨Q, by rw [mul_sub, mul_one, a3, sub_self], (opNormLe_iff_sq _ zero_le_one).2 fun v => ?_, (opNormLe_iff_sq _ zero_le_one).2 fun v => ?_, ?_, hr⟩
  · have := vecNormSq_nonneg ((1 - Q) *ᵥ v); linarith [h1 v]
  · have := vecNormSq_nonneg (Q *ᵥ v); linarith [h1 v]
  · rw [hsNormSq_eq_trace_conjTranspose_mul, a1, a2, a4, Complex.natCast_re]

/-- **From small rank to a small Hilbert-Schmidt norm.** -/
theorem hs_of_rk {M : ℝ} (hX : OpNormLe X M) (hε : 0 ≤ ε) {Θ S : Matrix n n ℂ} (h : X = Θ + S) :
    hsNorm X ≤ M * √(rk ε X) + ε * √(Θ.rank) + hsNorm S := by
  obtain ⟨Z, h1, h2⟩ := rk_spec hε X
  obtain ⟨Q, a1, a2, a3, a4, -⟩ := exists_cut Z
  obtain ⟨Q', b1, b2, b3, b4, -⟩ := exists_cut (Θ * (1 - Q))
  have hr : (Θ * (1 - Q)).rank ≤ Θ.rank := Matrix.rank_mul_le_left _ _
  have e : X = X * Q + ((X - Z) * (1 - Q) * Q' + S * ((1 - Q) * (1 - Q'))) := by
    have e1 : (X - Z) * (1 - Q) = X * (1 - Q) := by rw [sub_mul, a1, sub_zero]
    have e2 : S * ((1 - Q) * (1 - Q')) = X * (1 - Q) * (1 - Q') := by
      rw [← mul_assoc, h, add_mul, add_mul, b1, zero_add]
    rw [e1, e2]; noncomm_ring
  have c1 : hsNorm (X * Q) ≤ M * √(rk ε X) := by
    refine (hsNorm_mul_le_opNorm_mul_hsNorm hX).trans (mul_le_mul_of_nonneg_left ?_ hX.1)
    rw [hsNorm, a4]; exact Real.sqrt_le_sqrt (by exact_mod_cast h1)
  have c2 : hsNorm ((X - Z) * (1 - Q) * Q') ≤ ε * √(Θ.rank) := by
    have h3 := opNormLe_mul h2 a3
    rw [mul_one] at h3
    refine (hsNorm_mul_le_opNorm_mul_hsNorm h3).trans (mul_le_mul_of_nonneg_left ?_ hε)
    rw [hsNorm, b4]; exact Real.sqrt_le_sqrt (by exact_mod_cast hr)
  have c3 : hsNorm (S * ((1 - Q) * (1 - Q'))) ≤ hsNorm S := by
    have := hs_mul_right (A := S) (opNormLe_mul a3 b3)
    rwa [mul_one, mul_one] at this
  calc hsNorm X = hsNorm (X * Q + ((X - Z) * (1 - Q) * Q' + S * ((1 - Q) * (1 - Q')))) := congrArg _ e
    _ ≤ _ := (hsNorm_add_le _ _).trans (add_le_add_right (hsNorm_add_le _ _) _)
    _ ≤ _ := by linarith

end

end Anderson3D.Damp
