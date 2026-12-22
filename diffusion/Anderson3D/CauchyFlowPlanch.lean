import Anderson3D.CauchyFlow

/-!
# Resolvent and time evolution of a finite real symmetric matrix

`mat A v = A + diag v` with real `v`; `res A v t E = (mat A v - E - i t)⁻¹`; `evo A v s = exp (-i s (mat A v))`.

* `planch`: `∫ ‖∑ c_j / (a_j - E - i t)‖² dE = 2π ∫₀^∞ e^{-2ts} ‖∑ c_j e^{-i s a_j}‖² ds`.
* `planch_res`: the same for the entries of `res` and of `evo`.
* `spread_le`: `∑ ‖evo x y‖² (f x - f y)² ≤ s² ∑ (A x y)² (f x - f y)²`, uniformly in `v`.
-/

open MeasureTheory Filter Topology Matrix Finset
open Anderson3D.Cauchy2D

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false

namespace Anderson3D.CauchyFlow

/-! ### Two integrals -/

lemma integral_cau (g : ℝ → ℂ) : ∫ w, g w ∂cau = ∫ w : ℝ, (Real.pi⁻¹ * (1 + w ^ 2)⁻¹) • g w := by
  rw [cau_eq, integral_withDensity_eq_integral_toReal_smul (by fun_prop) (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (Eventually.of_forall fun w => ?_)
  simp only
  rw [ENNReal.toReal_ofReal (by positivity)]

lemma integrable_cau {g : ℝ → ℂ} (h : Integrable g cau) :
    Integrable fun w : ℝ => (Real.pi⁻¹ * (1 + w ^ 2)⁻¹) • g w := by
  rw [cau_eq, integrable_withDensity_iff_integrable_smul' (by fun_prop)
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)] at h
  refine h.congr (Eventually.of_forall fun w => ?_)
  simp only
  rw [ENNReal.toReal_ofReal (by positivity)]

/-- Product of two resolvent factors. -/
noncomputable def ker (a b t E : ℝ) : ℂ := ((a - E - Complex.I * t : ℂ) * (b - E + Complex.I * t))⁻¹

lemma ker_aux {a b t : ℝ} (ht : 0 < t) :
    Integrable (ker a b t) ∧ ∫ E, ker a b t E = 2 * Real.pi / (2 * t + Complex.I * (a - b)) := by
  have ht' : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  set g : ℂ → ℂ := fun w => -Real.pi * (w - Complex.I) / (b - a - t * (w - Complex.I)) with hg
  have hD : ∀ w ∈ LH, t ≤ ‖(b - a - t * (w - Complex.I) : ℂ)‖ := fun w hw => by
    have h1 : w.im ≤ 0 := hw
    refine le_trans ?_ ((le_abs_self _).trans (Complex.abs_im_le_norm _))
    simp
    nlinarith
  have hD0 : ∀ w ∈ LH, (b - a - t * (w - Complex.I) : ℂ) ≠ 0 := fun w hw h => by
    have := hD w hw
    rw [h, norm_zero] at this
    linarith
  have hgb : ∀ w ∈ LH, ‖g w‖ ≤ Real.pi * ((1 + ‖(b - a : ℂ)‖ / t) / t) := fun w hw => by
    have h1 := hD w hw
    have h2 : 0 < ‖(b - a - t * (w - Complex.I) : ℂ)‖ := ht.trans_le h1
    simp only [hg]
    rw [norm_div, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos, mul_div_assoc]
    refine mul_le_mul_of_nonneg_left ?_ Real.pi_pos.le
    rw [div_le_iff₀ h2, div_mul_eq_mul_div, le_div_iff₀ ht]
    have h3 : ‖w - Complex.I‖ * t = ‖(b - a : ℂ) - (b - a - t * (w - Complex.I))‖ := by
      rw [show (b - a : ℂ) - (b - a - t * (w - Complex.I)) = (w - Complex.I) * t by ring, norm_mul, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos ht]
    rw [h3]
    refine (norm_sub_le _ _).trans ?_
    have h4 : ‖(b - a : ℂ)‖ ≤ ‖(b - a : ℂ)‖ / t * ‖(b - a - t * (w - Complex.I) : ℂ)‖ := by
      rw [div_mul_eq_mul_div, le_div_iff₀ ht]
      exact mul_le_mul_of_nonneg_left h1 (norm_nonneg _)
    linarith
  have hgd : ∀ w ∈ LH, DifferentiableAt ℂ g w := fun w hw => by
    simp only [hg]
    exact DifferentiableAt.div (by fun_prop) (by fun_prop) (hD0 w hw)
  have hgc : Continuous fun w : ℝ => g w := continuous_iff_continuousAt.2 fun w =>
    (hgd w (ofReal_mem_LH w)).continuousAt.comp (f := fun w : ℝ => (w : ℂ)) (by fun_prop)
  have hgi : Integrable (fun w : ℝ => g w) cau := Integrable.of_bound hgc.aestronglyMeasurable _
    (Eventually.of_forall fun w => hgb w (ofReal_mem_LH w))
  have hm := cau_mean (f := g) (fun w hw => (hgd w hw).continuousAt.continuousWithinAt)
    (fun w hw => (hgd w (le_of_lt (show w.im < 0 from hw))).differentiableWithinAt) hgb
  have hk : ∀ w : ℝ, ker a b t (a + t * w) = (t : ℂ)⁻¹ * ((Real.pi⁻¹ * (1 + w ^ 2)⁻¹ : ℝ) • g w) := fun w => by
    have h1 : (w - Complex.I : ℂ) ≠ 0 := fun h => by simpa using congrArg Complex.im h
    have h2 : (w + Complex.I : ℂ) ≠ 0 := fun h => by simpa using congrArg Complex.im h
    have h3 := hD0 w (ofReal_mem_LH w)
    have h4 : (1 + (w : ℂ) ^ 2) = (w - Complex.I) * (w + Complex.I) := by linear_combination Complex.I_sq
    have h5 : (a - (a + t * w) - Complex.I * t : ℂ) = -t * (w + Complex.I) := by ring
    have h6 : (b - (a + t * w) + Complex.I * t : ℂ) = b - a - t * (w - Complex.I) := by ring
    rw [ker, Complex.real_smul]
    push_cast
    rw [h4, h5, h6]
    simp only [hg]
    field_simp
  have hint : Integrable fun w : ℝ => ker a b t (a + t * w) := by
    simp only [hk]
    exact (integrable_cau hgi).const_mul _
  have hi2 : Integrable fun E : ℝ => ker a b t (a + E) :=
    (integrable_comp_mul_left_iff (fun E => ker a b t (a + E)) ht.ne').1 hint
  have hi3 : Integrable (ker a b t) := by
    have := hi2.comp_add_left (-a)
    simpa using this
  refine ⟨hi3, ?_⟩
  have e1 : ∫ E, ker a b t E = ∫ E, ker a b t (a + E) := (integral_add_left_eq_self _ _).symm
  have e2 := Measure.integral_comp_mul_left (fun E => ker a b t (a + E)) t
  simp only [hk] at e2
  rw [integral_const_mul, ← integral_cau (fun w => g w), hm, abs_of_pos (inv_pos.2 ht), Complex.real_smul] at e2
  rw [e1]
  have e3 : ∫ E, ker a b t (a + E) = g (-Complex.I) := by
    have : ((t⁻¹ : ℝ) : ℂ) ≠ 0 := by simpa using ht'
    refine mul_left_cancel₀ this ?_
    rw [← e2]; push_cast; rfl
  rw [e3]
  simp only [hg]
  have h7 : (b - a - t * (-Complex.I - Complex.I) : ℂ) = Complex.I * (2 * t + Complex.I * (a - b)) := by
    linear_combination -(a - b : ℂ) * Complex.I_sq
  rw [h7, show (-Real.pi * (-Complex.I - Complex.I) : ℂ) = Complex.I * (2 * Real.pi) by ring,
    mul_div_mul_left _ _ Complex.I_ne_zero]

lemma exp_aux {a b t : ℝ} (ht : 0 < t) :
    IntegrableOn (fun s : ℝ => Complex.exp (-(2 * t + Complex.I * (a - b)) * s)) (Set.Ioi 0) ∧
      ∫ s : ℝ in Set.Ioi 0, Complex.exp (-(2 * t + Complex.I * (a - b)) * s) = 1 / (2 * t + Complex.I * (a - b)) := by
  have hre : (-(2 * t + Complex.I * (a - b)) : ℂ).re < 0 := by simp; linarith
  refine ⟨integrableOn_exp_mul_complex_Ioi hre 0, ?_⟩
  rw [integral_exp_mul_complex_Ioi hre]
  rw [Complex.ofReal_zero, mul_zero, Complex.exp_zero, neg_div_neg_eq]

/-- **Plancherel** for a finite sum of resolvent factors, both sides being integrable. -/
theorem planch {ι : Type*} [Fintype ι] (c : ι → ℂ) (a : ι → ℝ) {t : ℝ} (ht : 0 < t) :
    Integrable (fun E : ℝ => ‖∑ j, c j * (a j - E - Complex.I * t : ℂ)⁻¹‖ ^ 2) ∧
    IntegrableOn (fun s : ℝ => Real.exp (-(2 * t * s)) * ‖∑ j, c j * Complex.exp (-(Complex.I * s) * a j)‖ ^ 2)
      (Set.Ioi 0) ∧
    ∫ E : ℝ, ‖∑ j, c j * (a j - E - Complex.I * t : ℂ)⁻¹‖ ^ 2
      = 2 * Real.pi * ∫ s : ℝ in Set.Ioi 0,
        Real.exp (-(2 * t * s)) * ‖∑ j, c j * Complex.exp (-(Complex.I * s) * a j)‖ ^ 2 := by
  have h1 : ∀ E : ℝ, ((‖∑ j, c j * (a j - E - Complex.I * t : ℂ)⁻¹‖ ^ 2 : ℝ) : ℂ)
      = ∑ j, ∑ k, c j * (starRingEnd ℂ) (c k) * ker (a j) (a k) t E := fun E => by
    rw [Complex.ofReal_pow, ← Complex.mul_conj', map_sum, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    rw [ker, mul_inv, map_mul, map_inv₀]
    simp only [map_sub, map_mul, Complex.conj_ofReal, Complex.conj_I]
    rw [show (a k - E - -Complex.I * t : ℂ) = a k - E + Complex.I * t by ring]
    ring
  have h2 : ∀ s : ℝ, ((Real.exp (-(2 * t * s)) * ‖∑ j, c j * Complex.exp (-(Complex.I * s) * a j)‖ ^ 2 : ℝ) : ℂ)
      = ∑ j, ∑ k, c j * (starRingEnd ℂ) (c k) * Complex.exp (-(2 * t + Complex.I * (a j - a k)) * s) := fun s => by
    rw [Complex.ofReal_mul, Complex.ofReal_pow, ← Complex.mul_conj', map_sum, Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_mul, ← Complex.exp_conj]
    simp only [map_neg, map_mul, Complex.conj_ofReal, Complex.conj_I]
    rw [show (-(2 * t + Complex.I * (a j - a k)) * s : ℂ)
      = ((-(2 * t * s) : ℝ) : ℂ) + (-(Complex.I * s) * a j + -(-Complex.I * s) * a k) by push_cast; ring,
      Complex.exp_add, Complex.exp_add, Complex.ofReal_exp]
    ring
  have i1 : ∀ j k, Integrable fun E : ℝ => c j * (starRingEnd ℂ) (c k) * ker (a j) (a k) t E := fun j k =>
    (ker_aux ht).1.const_mul _
  have i2 : ∀ j k, IntegrableOn (fun s : ℝ => c j * (starRingEnd ℂ) (c k)
      * Complex.exp (-(2 * t + Complex.I * (a j - a k)) * s)) (Set.Ioi 0) := fun j k => (exp_aux ht).1.const_mul _
  have I1 : Integrable fun E : ℝ => ((‖∑ j, c j * (a j - E - Complex.I * t : ℂ)⁻¹‖ ^ 2 : ℝ) : ℂ) := by
    simp only [h1]
    exact integrable_finsetSum _ fun j _ => integrable_finsetSum _ fun k _ => i1 j k
  have I2 : Integrable (fun s : ℝ => ((Real.exp (-(2 * t * s)) *
      ‖∑ j, c j * Complex.exp (-(Complex.I * s) * a j)‖ ^ 2 : ℝ) : ℂ)) (volume.restrict (Set.Ioi 0)) := by
    simp only [h2]
    exact integrable_finsetSum _ fun j _ => integrable_finsetSum _ fun k _ => i2 j k
  refine ⟨Integrable.iff_ofReal.2 I1, IntegrableOn.iff_ofReal.2 I2, ?_⟩
  have e : ((∫ E : ℝ, ‖∑ j, c j * (a j - E - Complex.I * t : ℂ)⁻¹‖ ^ 2 : ℝ) : ℂ)
      = ((2 * Real.pi * ∫ s : ℝ in Set.Ioi 0,
        Real.exp (-(2 * t * s)) * ‖∑ j, c j * Complex.exp (-(Complex.I * s) * a j)‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_mul, ← integral_complex_ofReal, ← integral_complex_ofReal]
    simp only [h1, h2]
    rw [integral_finsetSum _ fun j _ => integrable_finsetSum _ fun k _ => i1 j k,
      integral_finsetSum _ fun j _ => integrable_finsetSum _ fun k _ => i2 j k, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_finsetSum _ fun k _ => i1 j k, integral_finsetSum _ fun k _ => i2 j k, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [integral_const_mul, integral_const_mul, (ker_aux ht).2, (exp_aux ht).2]
    push_cast
    ring
  exact_mod_cast e

/-! ### Eigenbasis -/

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- `A + diag v`. -/
noncomputable def mat (A : Matrix V V ℝ) (v : V → ℝ) : Matrix V V ℂ :=
  A.map (fun r => (r : ℂ)) + diagonal fun x => (v x : ℂ)

/-- `(A + diag v - E - i t)⁻¹`. -/
noncomputable def res (A : Matrix V V ℝ) (v : V → ℝ) (t E : ℝ) : Matrix V V ℂ :=
  (A.map (fun r => (r : ℂ)) + diagonal fun x => ((v x - E : ℝ) : ℂ) - Complex.I * t)⁻¹

/-- `exp (-i s (A + diag v))`. -/
noncomputable def evo (A : Matrix V V ℝ) (v : V → ℝ) (s : ℝ) : Matrix V V ℂ :=
  NormedSpace.exp (-(Complex.I * s) • mat A v)

lemma mat_herm {A : Matrix V V ℝ} (hA : A.IsSymm) (v : V → ℝ) : (mat A v).IsHermitian := by
  ext x y
  rw [conjTranspose_apply, mat, Matrix.add_apply, Matrix.add_apply, map_apply, map_apply, hA.apply]
  by_cases h : x = y
  · subst h; simp
  · simp [h, Ne.symm h]

lemma diag_basis {M : Matrix V V ℂ} (hM : M.IsHermitian) : ∃ (P : Matrix V V ℂ) (a : V → ℝ),
    P * Pᴴ = 1 ∧ Pᴴ * P = 1 ∧ M = P * diagonal (fun j => (a j : ℂ)) * Pᴴ := by
  refine ⟨hM.eigenvectorUnitary, hM.eigenvalues, ?_, ?_, ?_⟩
  · exact Unitary.mul_star_self_of_mem hM.eigenvectorUnitary.2
  · exact Unitary.star_mul_self_of_mem hM.eigenvectorUnitary.2
  · have := hM.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at this
    exact this

lemma conj_apply (P : Matrix V V ℂ) (e : V → ℂ) (x y : V) :
    (P * diagonal e * Pᴴ) x y = ∑ j, P x j * (starRingEnd ℂ) (P y j) * e j := by
  rw [mul_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_diagonal, conjTranspose_apply, RCLike.star_def]
  ring

lemma exp_conj_diag {P : Matrix V V ℂ} (h1 : P * Pᴴ = 1) (a : V → ℝ) (s : ℝ) :
    NormedSpace.exp (-(Complex.I * s) • (P * diagonal (fun j => (a j : ℂ)) * Pᴴ))
      = P * diagonal (fun j => Complex.exp (-(Complex.I * s) * a j)) * Pᴴ := by
  have hinv : P⁻¹ = Pᴴ := inv_eq_right_inv h1
  have hu : IsUnit P := (isUnit_iff_isUnit_det P).2 (isUnit_det_of_right_inverse h1)
  have h3 : -(Complex.I * s) • (P * diagonal (fun j => (a j : ℂ)) * Pᴴ)
      = P * diagonal (fun j => -(Complex.I * s) * a j) * P⁻¹ := by
    rw [hinv, ← smul_mul_assoc, ← mul_smul_comm, ← diagonal_smul]
    rfl
  rw [h3, Matrix.exp_conj _ _ hu, Matrix.exp_diagonal, hinv]
  congr 3
  ext j
  rw [Pi.coe_exp, Complex.exp_eq_exp_ℂ]

lemma res_conj_diag {A : Matrix V V ℝ} {v : V → ℝ} {P : Matrix V V ℂ} (h1 : P * Pᴴ = 1) (h2 : Pᴴ * P = 1) {a : V → ℝ}
    (hM : mat A v = P * diagonal (fun j => (a j : ℂ)) * Pᴴ) {t : ℝ} (ht : 0 < t) (E : ℝ) :
    res A v t E = P * diagonal (fun j => (a j - E - Complex.I * t : ℂ)⁻¹) * Pᴴ := by
  have h3 : A.map (fun r => (r : ℂ)) + diagonal (fun x => ((v x - E : ℝ) : ℂ) - Complex.I * t)
      = P * diagonal (fun j => (a j - E - Complex.I * t : ℂ)) * Pᴴ := by
    have e1 : (diagonal (fun j => (a j - E - Complex.I * t : ℂ)) : Matrix V V ℂ)
        = diagonal (fun j => (a j : ℂ)) - (E + Complex.I * t : ℂ) • 1 := by
      ext x y
      by_cases h : x = y
      · subst h; simp; ring
      · simp [h]
    rw [e1, mul_sub, sub_mul, ← hM, mul_smul_comm, mul_one, smul_mul_assoc, h1]
    ext x y
    rw [mat]
    by_cases h : x = y
    · subst h; simp; ring
    · simp [h]
  rw [res, h3]
  refine inv_eq_right_inv ?_
  have h4 : ∀ j, (a j - E - Complex.I * t : ℂ) ≠ 0 := fun j h => by
    have := congrArg Complex.im h
    simp at this
    exact ht.ne' this
  calc P * diagonal (fun j => (a j - E - Complex.I * t : ℂ)) * Pᴴ
        * (P * diagonal (fun j => (a j - E - Complex.I * t : ℂ)⁻¹) * Pᴴ)
      = P * (diagonal (fun j => (a j - E - Complex.I * t : ℂ)) * (Pᴴ * P)
        * diagonal (fun j => (a j - E - Complex.I * t : ℂ)⁻¹)) * Pᴴ := by simp only [mul_assoc]
    _ = 1 := by
      rw [h2, mul_one, diagonal_mul_diagonal]
      simp only [mul_inv_cancel₀ (h4 _)]
      rw [diagonal_one, mul_one, h1]

/-- **Plancherel** for the entries of the resolvent and of the evolution. -/
theorem planch_res {A : Matrix V V ℝ} (hA : A.IsSymm) (v : V → ℝ) {t : ℝ} (ht : 0 < t) (x y : V) :
    Integrable (fun E : ℝ => ‖res A v t E x y‖ ^ 2) ∧
    IntegrableOn (fun s : ℝ => Real.exp (-(2 * t * s)) * ‖evo A v s x y‖ ^ 2) (Set.Ioi 0) ∧
    ∫ E : ℝ, ‖res A v t E x y‖ ^ 2
      = 2 * Real.pi * ∫ s : ℝ in Set.Ioi 0, Real.exp (-(2 * t * s)) * ‖evo A v s x y‖ ^ 2 := by
  obtain ⟨P, a, h1, h2, hM⟩ := diag_basis (mat_herm hA v)
  have e1 : ∀ E, res A v t E x y = ∑ j, P x j * (starRingEnd ℂ) (P y j) * (a j - E - Complex.I * t : ℂ)⁻¹ := fun E => by
    rw [res_conj_diag h1 h2 hM ht, conj_apply]
  have e2 : ∀ s, evo A v s x y = ∑ j, P x j * (starRingEnd ℂ) (P y j) * Complex.exp (-(Complex.I * s) * a j) :=
    fun s => by rw [evo, hM, exp_conj_diag h1, conj_apply]
  simp only [e1, e2]
  exact planch _ a ht

/-! ### Commutator bound -/

lemma hs_trace (N : Matrix V V ℂ) : ((∑ x, ∑ y, ‖N x y‖ ^ 2 : ℝ) : ℂ) = (N * Nᴴ).trace := by
  simp only [trace, diag_apply, mul_apply, conjTranspose_apply, RCLike.star_def, Complex.mul_conj']
  push_cast
  rfl

lemma hs_conj {P : Matrix V V ℂ} (h1 : P * Pᴴ = 1) (N : Matrix V V ℂ) :
    ∑ x, ∑ y, ‖(Pᴴ * N * P) x y‖ ^ 2 = ∑ x, ∑ y, ‖N x y‖ ^ 2 := by
  have : ((∑ x, ∑ y, ‖(Pᴴ * N * P) x y‖ ^ 2 : ℝ) : ℂ) = ((∑ x, ∑ y, ‖N x y‖ ^ 2 : ℝ) : ℂ) := by
    rw [hs_trace, hs_trace]
    calc (Pᴴ * N * P * (Pᴴ * N * P)ᴴ).trace = (Pᴴ * (N * (P * Pᴴ) * Nᴴ * P)).trace := by
          simp only [conjTranspose_mul, conjTranspose_conjTranspose, mul_assoc]
      _ = (N * Nᴴ).trace := by
          rw [h1, mul_one, trace_mul_comm, mul_assoc, h1, mul_one]
  exact_mod_cast this

lemma norm_exp_sub_le (s a b : ℝ) :
    ‖Complex.exp (-(Complex.I * s) * a) - Complex.exp (-(Complex.I * s) * b)‖ ≤ |s| * |a - b| := by
  have h1 : Complex.exp (-(Complex.I * s) * a) - Complex.exp (-(Complex.I * s) * b)
      = Complex.exp (((-(s * b) : ℝ) : ℂ) * Complex.I) * (Complex.exp (Complex.I * ((-(s * (a - b)) : ℝ) : ℂ)) - 1) := by
    rw [mul_sub, mul_one, ← Complex.exp_add]
    congr 2 <;> push_cast <;> ring
  rw [h1, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans ?_
  rw [Real.norm_eq_abs, abs_neg, abs_mul]

/-- Weighted sum of squares of the evolution. -/
noncomputable def spread (A : Matrix V V ℝ) (v f : V → ℝ) (s : ℝ) : ℝ :=
  ∑ x, ∑ y, ‖evo A v s x y‖ ^ 2 * (f x - f y) ^ 2

/-- Hopping strength `∑ (A x y)² (f x - f y)²`. -/
def hopS (A : Matrix V V ℝ) (f : V → ℝ) : ℝ := ∑ x, ∑ y, A x y ^ 2 * (f x - f y) ^ 2

lemma hopS_nonneg (A : Matrix V V ℝ) (f : V → ℝ) : 0 ≤ hopS A f :=
  Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => by positivity

lemma spread_nonneg (A : Matrix V V ℝ) (v f : V → ℝ) (s : ℝ) : 0 ≤ spread A v f s :=
  Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => by positivity

/-- **Ballistic bound**, uniform in the potential. -/
theorem spread_le {A : Matrix V V ℝ} (hA : A.IsSymm) (v f : V → ℝ) (s : ℝ) : spread A v f s ≤ s ^ 2 * hopS A f := by
  obtain ⟨P, a, h1, h2, hM⟩ := diag_basis (mat_herm hA v)
  set F : Matrix V V ℂ := diagonal fun x => (f x : ℂ) with hF
  have hc : ∀ N : Matrix V V ℂ, ∑ x, ∑ y, ‖(F * N - N * F) x y‖ ^ 2 = ∑ x, ∑ y, ‖N x y‖ ^ 2 * (f x - f y) ^ 2 := by
    intro N
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    rw [Matrix.sub_apply, hF, diagonal_mul, mul_diagonal, mul_comm (N x y), ← sub_mul, norm_mul, mul_pow, mul_comm]
    congr 1
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  -- the commutator with `P (diag e) P*` in the eigenbasis
  have hk : ∀ e : V → ℂ, ∀ j k, (Pᴴ * (F * (P * diagonal e * Pᴴ) - P * diagonal e * Pᴴ * F) * P) j k
      = (Pᴴ * F * P) j k * (e k - e j) := by
    intro e j k
    have : Pᴴ * (F * (P * diagonal e * Pᴴ) - P * diagonal e * Pᴴ * F) * P
        = Pᴴ * F * P * diagonal e * (Pᴴ * P) - (Pᴴ * P) * diagonal e * (Pᴴ * F * P) := by
      rw [mul_sub, sub_mul]; simp only [mul_assoc]
    rw [this, h2, mul_one, one_mul, Matrix.sub_apply, mul_diagonal, diagonal_mul]
    ring
  have h3 : spread A v f s = ∑ j, ∑ k, ‖(Pᴴ * F * P) j k *
      (Complex.exp (-(Complex.I * s) * a k) - Complex.exp (-(Complex.I * s) * a j))‖ ^ 2 := by
    rw [spread, ← hc (evo A v s), ← hs_conj h1]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    rw [evo, hM, exp_conj_diag h1, hk]
  have h4 : hopS A f = ∑ j, ∑ k, ‖(Pᴴ * F * P) j k * ((a k : ℂ) - a j)‖ ^ 2 := by
    have h5 : hopS A f = ∑ x, ∑ y, ‖mat A v x y‖ ^ 2 * (f x - f y) ^ 2 := by
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
      by_cases h : x = y
      · subst h; simp
      · rw [mat, Matrix.add_apply, diagonal_apply_ne _ h, add_zero, map_apply, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    rw [h5, ← hc (mat A v), ← hs_conj h1]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    rw [hM, hk]
  rw [h3, h4, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ => ?_
  rw [norm_mul, norm_mul, mul_pow, mul_pow, mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  rw [← sq_abs s, ← mul_pow, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_exp_sub_le s _ _) 2

end Anderson3D.CauchyFlow
