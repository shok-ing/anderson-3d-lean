import Anderson3D.PrefixGreen
import Anderson3D.PrefixLemma
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.CStarAlgebra.Spectrum
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric
import Anderson3D.GapALRec

/-!
# The test of the second Laplacian record converges as the torus grows

The test `lapN` of a trial compares `‖invT * R * invT‖` with a power of `t`, where `invT = (gramT)^(-1/2)`,
`gramT` is defined with the Laplacian of the whole torus, and `R` is the raw Laplacian record.

* `gramT_inv`: `(gramT π b)⁻¹ = 1 + b g_L(π a - π c)`, `g_L` the torus Green function with mass `1/(4L³)`.
* `gramT_inv_tendsto`: this converges to `capMat p 4 b = 1 + b (4 + G(p a - p c))`, `G = latGreen` the Green
  function of `ℤ³`; `invT_tendsto`: `invT` converges to the positive root of the limit.
* `rootNorm_const`: for Hermitian `R` with `R 1 = 0` the tested norm does not see the constant `4`.
* `testNorm_tendsto`: `‖invT * R * invT‖ → limNorm p b R = ‖S R S‖`, `S = (1 + b G(p a - p c))^(1/2)`;
  `testNorm_tendstoUniformlyOn`: uniformly on compact sets of `(b, R)`.
* `recLN_tendsto`: the same for the tested norm of a tile; `recLN_test_conv`: the hypothesis of
  `PrefixLemma.run_eventually`.  The rule for `PrefixTree` is in `PrefixGreenTree`.
* `norm_recLN_reindex`: the tested norm does not depend on the enumeration of the ports.

No `sorry`, no custom axioms.
-/

namespace Anderson3D.PrefixGreen

open Filter Topology Set Matrix
open Anderson3D.FreeStart Anderson3D.GapAL Anderson3D.OrdinaryTile Anderson3D.StageState
open AndersonTools
open scoped BigOperators ComplexOrder MatrixOrder Matrix.Norms.L2Operator

noncomputable section

/-! ## The inverse of the lattice block -/

section Torus

variable {L : ℕ} [NeZero L]

/-- Spectral parameter of the massive Laplacian. -/
def zL (L : ℕ) : ℂ := -((6 + mu L : ℝ) : ℂ)

/-- Kronecker symbol on the torus. -/
def dl (u v : Torus3D L) : ℂ := if u = v then 1 else 0

omit [NeZero L] in
lemma dl_comm (u v : Torus3D L) : dl u v = dl v u := by unfold dl; exact if_congr eq_comm rfl rfl
omit [NeZero L] in
lemma dl_add (u v e : Torus3D L) : dl (u + e) v = dl u (v - e) := by
  unfold dl; exact if_congr eq_sub_iff_add_eq.symm rfl rfl
lemma sum_dl (v : Torus3D L) (f : Torus3D L → ℂ) : ∑ u, dl u v * f u = f v := by
  rw [Finset.sum_eq_single v]
  · unfold dl; rw [ite_eq_left rfl, one_mul]
  · intro u _ hu; unfold dl; rw [ite_eq_right hu, zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h
omit [NeZero L] in
lemma star_dl (u v : Torus3D L) : star (dl u v) = dl u v := by unfold dl; split_ifs <;> simp

lemma grad_sq (x y : Torus3D L) :
    ((gradMat L)ᴴ * gradMat L) x y = 6 * dl x y - FreeStart.torusAdj3D L x y := by
  have h1 : ((gradMat L)ᴴ * gradMat L) x y = ∑ d : Fin 3, (2 * dl x y -
      dl y (x + TrialUpdates.torusBasis L d) - dl y (x + -TrialUpdates.torusBasis L d)) := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun d _ => ?_
    set e := TrialUpdates.torusBasis L d with he
    have h2 : ∀ u : Torus3D L, (gradMat L)ᴴ x (u, d) * gradMat L (u, d) y =
        dl u (x - e) * (dl (u + e) y - dl u y) - dl u x * (dl (u + e) y - dl u y) := fun u => by
      have h3 : ∀ z, gradMat L (u, d) z = dl (u + e) z - dl u z := fun z => rfl
      rw [Matrix.conjTranspose_apply, h3, h3, star_sub, star_dl, star_dl, dl_add u x]; ring
    rw [Finset.sum_congr rfl fun u _ => h2 u, Finset.sum_sub_distrib, sum_dl, sum_dl, sub_add_cancel,
      dl_comm (x + e) y, dl_comm (x - e) y, sub_eq_add_neg x e]
    ring
  have h0 : FreeStart.torusAdj3D L x y = ∑ s : Fin 6, dl y (x + torusStep3D L s) := rfl
  have hs : ∀ s : Fin 6, torusStep3D L s =
      ![TrialUpdates.torusBasis L 0, -TrialUpdates.torusBasis L 0, TrialUpdates.torusBasis L 1,
        -TrialUpdates.torusBasis L 1, TrialUpdates.torusBasis L 2, -TrialUpdates.torusBasis L 2] s := fun s => by
    funext j
    fin_cases s <;> fin_cases j <;> simp [torusStep3D, unitStep3D, TrialUpdates.torusBasis]
  rw [h1, h0]
  simp only [hs, Fin.sum_univ_six, Fin.sum_univ_three, Matrix.cons_val]
  ring

lemma latGram_eq {b : ℝ} (hb : 0 < b) : latGram L (massK L b) b =
    ((b⁻¹ : ℝ) : ℂ) • (-FreeStart.torusAdj3D L - zL L • (1 : Matrix (Torus3D L) (Torus3D L) ℂ)) := by
  have hL : (0 : ℝ) < L := Nat.cast_pos.2 (NeZero.pos L)
  have hm : ((massK L b : ℝ) : ℂ) = ((b⁻¹ : ℝ) : ℂ) * ((mu L : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul]; congr 1; unfold massK mu; field_simp
  ext x y
  unfold latGram zL
  rw [hm]
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.neg_apply, grad_sq,
    show (1 : Matrix (Torus3D L) (Torus3D L) ℂ) x y = dl x y from Matrix.one_apply, smul_eq_mul]
  push_cast; ring

lemma latGram_mul {b : ℝ} (hb : 0 < b) :
    latGram L (massK L b) b * (((b : ℝ) : ℂ) • torusFreeGreenMat L (zL L)) = 1 := by
  rw [latGram_eq hb, Matrix.smul_mul, Matrix.mul_smul, show (-FreeStart.torusAdj3D L - zL L • (1 : Matrix (Torus3D L) (Torus3D L) ℂ)) *
      torusFreeGreenMat L (zL L) = 1 from torusFreeGreenMat_mul_left L mu_ne, smul_smul,
    ← Complex.ofReal_mul, inv_mul_cancel₀ hb.ne', Complex.ofReal_one, one_smul]

variable {D : ℕ}

/-- `1 + b g_L(π a - π c)`. -/
def capL (π : Fin D → Torus3D L) (b : ℝ) : Matrix (Fin D) (Fin D) ℂ :=
  1 + pullMat π * (((b : ℝ) : ℂ) • torusFreeGreenMat L (zL L)) * (pullMat π)ᴴ

lemma capL_apply (π : Fin D → Torus3D L) (b : ℝ) (a c : Fin D) :
    capL π b a c = (1 : Matrix (Fin D) (Fin D) ℂ) a c + (b : ℂ) * torusFreeGreen3D L (zL L) (π a - π c) := by
  unfold capL
  rw [Matrix.add_apply, Matrix.mul_apply]
  congr 1
  simp only [Matrix.mul_apply, pullMat, Matrix.of_apply, Matrix.conjTranspose_apply, Matrix.smul_apply,
    smul_eq_mul, torusFreeGreenMat, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
    apply_ite star, star_one, star_zero, mul_ite, mul_one, mul_zero]

lemma gramT_mul_capL (π : Fin D → Torus3D L) {b : ℝ} (hb : 0 < b) : gramT π b * capL π b = 1 := by
  have hE : IsUnit (elimMat π (massK L b) b).det :=
    (Matrix.isUnit_iff_isUnit_det _).1 (elimMat_posDef π (massK_pos hb) hb).isUnit
  unfold gramT gramN capL
  set E := elimMat π (massK L b) b with hEdef
  set A := latGram L (massK L b) b with hA
  set A' := ((b : ℝ) : ℂ) • torusFreeGreenMat L (zL L) with hA'
  set P := pullMat π
  have h1 : A * A' = 1 := latGram_mul hb
  have h2 : E⁻¹ * E = 1 := Matrix.nonsing_inv_mul _ hE
  have h3 : Pᴴ * P = E - A := by rw [hEdef]; unfold elimMat; rw [← hA, add_sub_cancel_right]
  have h4 : E⁻¹ * (Pᴴ * P) * A' = A' - E⁻¹ := by
    rw [h3, Matrix.mul_sub, Matrix.sub_mul, h2, Matrix.one_mul, Matrix.mul_assoc, h1, Matrix.mul_one]
  have h5 : P * E⁻¹ * Pᴴ * (P * A' * Pᴴ) = P * A' * Pᴴ - P * E⁻¹ * Pᴴ := by
    calc P * E⁻¹ * Pᴴ * (P * A' * Pᴴ) = P * (E⁻¹ * (Pᴴ * P) * A') * Pᴴ := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [h4, Matrix.mul_sub, Matrix.sub_mul]
  rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_add, Matrix.mul_one, h5]
  abel

/-- **The matrix that `gramT` inverts.** -/
theorem gramT_inv (π : Fin D → Torus3D L) {b : ℝ} (hb : 0 < b) : (gramT π b)⁻¹ = capL π b :=
  Matrix.inv_eq_right_inv (gramT_mul_capL π hb)

lemma invT_posSemidef (π : Fin D → Torus3D L) {b : ℝ} (hb : 0 < b) : (invT π hb).PosSemidef := by
  unfold invT OrdinaryTile.rieszInvSqrt
  rw [Unitary.conjStarAlgAut_apply]
  have hd : (Matrix.diagonal fun i =>
      (((√((gramT_posDef π hb).isHermitian.eigenvalues i))⁻¹ : ℝ) : ℂ)).PosSemidef :=
    Matrix.posSemidef_diagonal_iff.2 fun i => by exact_mod_cast inv_nonneg.2 (Real.sqrt_nonneg _)
  exact hd.mul_mul_conjTranspose_same _

lemma invT_sq (π : Fin D → Torus3D L) {b : ℝ} (hb : 0 < b) : invT π hb * invT π hb = capL π b := by
  have h1 : invT π hb * gramT π b * invT π hb = 1 := rieszInvSqrt_mul_M_mul_rieszInvSqrt _ _
  have h2 : gramT π b * invT π hb * invT π hb = 1 := by
    rw [Matrix.mul_assoc] at h1; exact mul_eq_one_comm.1 h1
  rw [← gramT_inv π hb]
  exact (Matrix.inv_eq_right_inv (by rw [← Matrix.mul_assoc]; exact h2)).symm

end Torus

/-! ## Positive roots -/

lemma root_unique {n : Type*} [Fintype n] [DecidableEq n] {A B : Matrix n n ℂ} (hA : A.PosSemidef)
    (hB : B.PosSemidef) (h : A * A = B * B) : A = B :=
  (CFC.mul_self_eq_mul_self_iff A B hA.nonneg hB.nonneg).1 h

/-- The positive root is continuous. -/
theorem tendsto_root {n X : Type*} [Fintype n] [DecidableEq n] {l : Filter X} {A S : X → Matrix n n ℂ}
    {S₀ : Matrix n n ℂ} (hS₀ : S₀.PosSemidef) (hA : Tendsto A l (𝓝 (S₀ * S₀)))
    (hS : ∀ᶠ x in l, (S x).PosSemidef ∧ S x * S x = A x) : Tendsto S l (𝓝 S₀) := by
  have hsq : ∀ {M : Matrix n n ℂ}, M.PosSemidef → 0 ≤ M * M := fun {M} hM => by
    have h := Matrix.posSemidef_conjTranspose_mul_self M
    rw [hM.isHermitian.eq] at h
    exact h.nonneg
  have h1 : Tendsto A l (𝓝[{M | 0 ≤ M}] (S₀ * S₀)) :=
    tendsto_nhdsWithin_iff.2 ⟨hA, hS.mono fun x hx => by rw [← hx.2]; exact hsq hx.1⟩
  have h2 := (CFC.continuousOn_sqrt (A := Matrix n n ℂ) (S₀ * S₀) (hsq hS₀)).tendsto.comp h1
  rw [CFC.sqrt_unique rfl hS₀.nonneg] at h2
  refine h2.congr' (hS.mono fun x hx => ?_)
  exact CFC.sqrt_unique hx.2 hx.1.nonneg

/-! ## The limit -/

section Limit

variable {D : ℕ}

/-- `1 + b (c + G(p a - p a'))`. -/
def capMat (p : Fin D → Site3D) (c b : ℝ) : Matrix (Fin D) (Fin D) ℂ :=
  1 + Matrix.of fun a a' => ((b * (c + latGreen (p a - p a')) : ℝ) : ℂ)

/-- Green function of `ℤ³` on the ports. -/
def greenMat (p : Fin D → Site3D) : Matrix (Fin D) (Fin D) ℂ :=
  Matrix.of fun a a' => ((latGreen (p a - p a') : ℝ) : ℂ)

/-- Matrix of ones. -/
def oneMat (D : ℕ) : Matrix (Fin D) (Fin D) ℂ := Matrix.of fun _ _ => 1

lemma capMat_eq (p : Fin D → Site3D) (c b : ℝ) :
    capMat p c b = 1 + ((b : ℂ) • greenMat p + ((b * c : ℝ) : ℂ) • oneMat D) := by
  ext a a'
  simp only [capMat, greenMat, oneMat, Matrix.add_apply, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
  push_cast; ring

lemma phase_sub (k : Fin 3 → ℝ) (x y : Site3D) : phase k (x - y) = phase k x - phase k y := by
  unfold phase
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun j _ => by rw [Pi.sub_apply]; push_cast; ring

lemma latGreen_neg (x : Site3D) : latGreen (-x) = latGreen x := by
  have h : ∀ k, phase k (-x) = -phase k x := fun k => by
    have := phase_sub k 0 x
    rw [zero_sub] at this
    rw [this]; simp [phase]
  unfold latGreen
  simp only [h, Real.cos_neg]

/-- The Green function is a positive kernel. -/
lemma greenMat_posSemidef (p : Fin D → Site3D) : (greenMat p).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun v => ?_⟩
  · ext a a'
    simp only [greenMat, Matrix.conjTranspose_apply, Matrix.of_apply, Complex.star_def, Complex.conj_ofReal]
    rw [← latGreen_neg, neg_sub]
  · set f : (Fin 3 → ℝ) → ℝ := fun k => (Complex.normSq (∑ a, (Real.cos (phase k (p a)) : ℂ) * v a) +
      Complex.normSq (∑ a, (Real.sin (phase k (p a)) : ℂ) * v a)) / sym k with hf
    have hint : ∀ a a', MeasureTheory.Integrable (fun k => star (v a) *
        (((Real.cos (phase k (p a - p a')) / sym k : ℝ) : ℂ) * v a')) (MeasureTheory.volume.restrict box) :=
      fun a a' => ((integrableOn_latGreen (p a - p a')).ofReal.mul_const _).const_mul _
    have h1 : star v ⬝ᵥ (greenMat p *ᵥ v) = ((((2 * Real.pi) ^ 3)⁻¹ * ∫ k in box, f k : ℝ) : ℂ) := by
      have h2 : star v ⬝ᵥ (greenMat p *ᵥ v) = (((2 * Real.pi) ^ 3)⁻¹ : ℝ) *
          ∫ k in box, ∑ a, ∑ a', star (v a) * (((Real.cos (phase k (p a - p a')) / sym k : ℝ) : ℂ) * v a') := by
        rw [MeasureTheory.integral_finsetSum _ fun a _ => MeasureTheory.integrable_finsetSum _ fun a' _ => hint a a',
          Finset.mul_sum]
        simp only [dotProduct, Matrix.mulVec, Pi.star_apply]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [MeasureTheory.integral_finsetSum _ fun a' _ => hint a a', Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a' _ => ?_
        rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_mul_const, integral_complex_ofReal]
        simp only [greenMat, Matrix.of_apply, latGreen]
        push_cast; ring
      rw [h2, Complex.ofReal_mul, ← integral_complex_ofReal]
      congr 1
      refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun k => ?_)
      dsimp only
      rw [hf]
      dsimp only
      rw [Complex.ofReal_div, Complex.ofReal_add, Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_conj_mul_self,
        map_sum, map_sum, Finset.sum_mul_sum, Finset.sum_mul_sum, ← Finset.sum_add_distrib, Finset.sum_div]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← Finset.sum_add_distrib, Finset.sum_div]
      refine Finset.sum_congr rfl fun a' _ => ?_
      rw [phase_sub, Real.cos_sub, map_mul, map_mul, Complex.conj_ofReal, Complex.conj_ofReal, Complex.star_def]
      push_cast; ring
    rw [h1]
    refine Complex.zero_le_real.2 (mul_nonneg (by positivity) (MeasureTheory.integral_nonneg fun k => ?_))
    exact div_nonneg (add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _)) (sym_nonneg k)

lemma oneMat_posSemidef : (oneMat D).PosSemidef := by
  have h := Matrix.posSemidef_vecMulVec_self_star (fun _ : Fin D => (1 : ℂ))
  have h2 : Matrix.vecMulVec (fun _ : Fin D => (1 : ℂ)) (star fun _ : Fin D => (1 : ℂ)) = oneMat D := by
    ext a a'; simp [oneMat, Matrix.vecMulVec_apply]
  rwa [h2] at h

lemma capMat_posSemidef (p : Fin D → Site3D) {c b : ℝ} (hc : 0 ≤ c) (hb : 0 ≤ b) :
    (capMat p c b).PosSemidef := by
  rw [capMat_eq]
  exact Matrix.PosSemidef.one.add (((greenMat_posSemidef p).smul (Complex.zero_le_real.2 hb)).add
    (oneMat_posSemidef.smul (Complex.zero_le_real.2 (mul_nonneg hb hc))))

/-- Positive root of the limit. -/
def capRoot (p : Fin D → Site3D) (c b : ℝ) : Matrix (Fin D) (Fin D) ℂ := CFC.sqrt (capMat p c b)

lemma capRoot_posSemidef (p : Fin D → Site3D) (c b : ℝ) : (capRoot p c b).PosSemidef :=
  (CFC.sqrt_nonneg _).posSemidef

lemma capRoot_sq (p : Fin D → Site3D) {c b : ℝ} (hc : 0 ≤ c) (hb : 0 ≤ b) :
    capRoot p c b * capRoot p c b = capMat p c b :=
  CFC.sqrt_mul_sqrt_self _ (capMat_posSemidef p hc hb).nonneg

/-- **Limit of the tested norm**: `‖S R S‖`, `S = (1 + b G(p a - p a'))^(1/2)`, `G` the Green function of
`ℤ³`. -/
def limNorm (p : Fin D → Site3D) (b : ℝ) (R : Matrix (Fin D) (Fin D) ℂ) : ℝ :=
  ‖capRoot p 0 b * R * capRoot p 0 b‖

/-! ### Constants drop out -/

lemma spectralRadius_congr' {A B : Type*} [NormedRing A] [NormedAlgebra ℂ A] [NormedRing B] [NormedAlgebra ℂ B]
    {a : A} {b : B} (h : quasispectrum ℂ a = quasispectrum ℂ b) : spectralRadius ℂ a = spectralRadius ℂ b := by
  unfold spectralRadius
  rw [h]

lemma spectralRadius_congr {A B : Matrix (Fin D) (Fin D) ℂ} (h : spectrum ℂ A \ {0} = spectrum ℂ B \ {0}) :
    spectralRadius ℂ A = spectralRadius ℂ B := by
  have h1 : quasispectrum ℂ A = quasispectrum ℂ B := by
    rw [quasispectrum_eq_spectrum_union_zero, quasispectrum_eq_spectrum_union_zero, ← Set.sdiff_union_self, h,
      Set.sdiff_union_self]
  exact spectralRadius_congr' h1

lemma norm_eq_of_spectrum {A B : Matrix (Fin D) (Fin D) ℂ} (hA : Aᴴ = A) (hB : Bᴴ = B)
    (h : spectrum ℂ A \ {0} = spectrum ℂ B \ {0}) : ‖A‖ = ‖B‖ := by
  have h1 := IsSelfAdjoint.toReal_spectralRadius_complex_eq_norm (a := A) hA
  have h2 := IsSelfAdjoint.toReal_spectralRadius_complex_eq_norm (a := B) hB
  rw [← h1, ← h2, spectralRadius_congr h]

/-- `‖S R S‖` depends on `R S²` only. -/
theorem norm_sandwich {S T R : Matrix (Fin D) (Fin D) ℂ} (hS : Sᴴ = S) (hT : Tᴴ = T) (hR : Rᴴ = R)
    (h : R * (S * S) = R * (T * T)) : ‖S * R * S‖ = ‖T * R * T‖ := by
  have hherm : ∀ {S : Matrix (Fin D) (Fin D) ℂ}, Sᴴ = S → (S * R * S)ᴴ = S * R * S := fun {S} hS => by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hS, hR, Matrix.mul_assoc]
  refine norm_eq_of_spectrum (hherm hS) (hherm hT) ?_
  rw [Matrix.mul_assoc S R S, Matrix.mul_assoc T R T, spectrum.nonzero_mul_comm S (R * S),
    spectrum.nonzero_mul_comm T (R * T), Matrix.mul_assoc, Matrix.mul_assoc, h]

lemma mul_oneMat {R : Matrix (Fin D) (Fin D) ℂ} (hR1 : R *ᵥ (fun _ => 1) = 0) : R * oneMat D = 0 := by
  ext a a'
  have h := congrFun hR1 a
  simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, oneMat] using h

/-- **A constant added to the Green function does not change the tested norm** of a neutral matrix. -/
theorem rootNorm_const (p : Fin D → Site3D) {c c' b : ℝ} (hc : 0 ≤ c) (hc' : 0 ≤ c') (hb : 0 ≤ b)
    {R : Matrix (Fin D) (Fin D) ℂ} (hR : Rᴴ = R) (hR1 : R *ᵥ (fun _ => 1) = 0) :
    ‖capRoot p c b * R * capRoot p c b‖ = ‖capRoot p c' b * R * capRoot p c' b‖ := by
  refine norm_sandwich (capRoot_posSemidef p c b).isHermitian.eq (capRoot_posSemidef p c' b).isHermitian.eq hR ?_
  rw [capRoot_sq p hc hb, capRoot_sq p hc' hb, capMat_eq, capMat_eq]
  simp only [Matrix.mul_add, Matrix.mul_smul, mul_oneMat hR1, smul_zero, add_zero]

end Limit

/-! ## Convergence -/

section Conv

variable {X : Type*} {l : Filter X} {D : ℕ} {L : X → ℕ} [∀ x, NeZero (L x)] {p : Fin D → Site3D}
  {π : ∀ x, Fin D → Torus3D (L x)} {b : X → ℝ} {b₀ : ℝ}

/-- **The entries converge** to those of `1 + b₀ (4 + G(p a - p a'))`.  The ports are given up to a
translation: only the differences `π a - π a'` are fixed. -/
theorem gramT_inv_tendsto (hL : Tendsto L l atTop) (hb : ∀ x, 0 < b x) (hbt : Tendsto b l (𝓝 b₀))
    (hπ : ∀ᶠ x in l, ∀ a a', π x a - π x a' = red (L x) (p a - p a')) :
    Tendsto (fun x => (gramT (π x) (b x))⁻¹) l (𝓝 (capMat p 4 b₀)) := by
  refine tendsto_pi_nhds.2 fun a => tendsto_pi_nhds.2 fun a' => ?_
  have h1 : Tendsto (fun x => (1 : Matrix (Fin D) (Fin D) ℂ) a a' +
      ((b x * (4 + riem (L x) (p a - p a')) : ℝ) : ℂ)) l (𝓝 (capMat p 4 b₀ a a')) :=
    tendsto_const_nhds.add ((Complex.continuous_ofReal.tendsto _).comp
      (hbt.mul (((riem_tendsto (p a - p a')).comp hL).const_add 4)))
  refine h1.congr' ?_
  filter_upwards [hπ] with x hx
  rw [gramT_inv _ (hb x), capL_apply, hx a a']
  unfold zL
  rw [torusGreen_eq]; push_cast; ring

/-- **`invT` converges** to the positive root of the limit. -/
theorem invT_tendsto (hL : Tendsto L l atTop) (hb : ∀ x, 0 < b x) (hbt : Tendsto b l (𝓝 b₀)) (hb₀ : 0 ≤ b₀)
    (hπ : ∀ᶠ x in l, ∀ a a', π x a - π x a' = red (L x) (p a - p a')) :
    Tendsto (fun x => invT (π x) (hb x)) l (𝓝 (capRoot p 4 b₀)) :=
  tendsto_root (capRoot_posSemidef p 4 b₀)
    (by rw [capRoot_sq p (by norm_num) hb₀]; exact gramT_inv_tendsto hL hb hbt hπ)
    (Eventually.of_forall fun x => ⟨invT_posSemidef _ _, by rw [invT_sq, gramT_inv _ (hb x)]⟩)

/-- **The tested norm converges** along every sequence of tori, clocks and records. -/
theorem testNorm_tendsto (hL : Tendsto L l atTop) (hb : ∀ x, 0 < b x) (hbt : Tendsto b l (𝓝 b₀)) (hb₀ : 0 ≤ b₀)
    (hπ : ∀ᶠ x in l, ∀ a a', π x a - π x a' = red (L x) (p a - p a'))
    {R : X → Matrix (Fin D) (Fin D) ℂ} {R₀ : Matrix (Fin D) (Fin D) ℂ} (hR : Tendsto R l (𝓝 R₀))
    (hH : R₀ᴴ = R₀) (h1 : R₀ *ᵥ (fun _ => 1) = 0) :
    Tendsto (fun x => ‖invT (π x) (hb x) * R x * invT (π x) (hb x)‖) l (𝓝 (limNorm p b₀ R₀)) := by
  unfold limNorm
  rw [rootNorm_const p le_rfl (by norm_num : (0 : ℝ) ≤ 4) hb₀ hH h1]
  have h2 := invT_tendsto hL hb hbt hb₀ hπ
  exact ((h2.mul hR).mul h2).norm

/-- The limit is a continuous function of the clock and the record. -/
theorem limNorm_tendsto (p : Fin D → Site3D) {β : X → ℝ} (hβ : ∀ᶠ x in l, 0 ≤ β x) (hβt : Tendsto β l (𝓝 b₀))
    (hb₀ : 0 ≤ b₀) {R : X → Matrix (Fin D) (Fin D) ℂ} {R₀ : Matrix (Fin D) (Fin D) ℂ} (hR : Tendsto R l (𝓝 R₀)) :
    Tendsto (fun x => limNorm p (β x) (R x)) l (𝓝 (limNorm p b₀ R₀)) := by
  have h1 : Tendsto (fun x => capMat p 0 (β x)) l (𝓝 (capMat p 0 b₀)) :=
    tendsto_pi_nhds.2 fun a => tendsto_pi_nhds.2 fun a' =>
      tendsto_const_nhds.add ((Complex.continuous_ofReal.tendsto _).comp (hβt.mul_const _))
  have h2 : Tendsto (fun x => capRoot p 0 (β x)) l (𝓝 (capRoot p 0 b₀)) :=
    tendsto_root (capRoot_posSemidef p 0 b₀) (by rw [capRoot_sq p le_rfl hb₀]; exact h1)
      (hβ.mono fun x hx => ⟨capRoot_posSemidef _ _ _, capRoot_sq p le_rfl hx⟩)
  exact ((h2.mul hR).mul h2).norm

/-- Tested norm as a function of the clock and the record, `0` for clocks which are not positive. -/
def testN {L : ℕ} [NeZero L] (π : Fin D → Torus3D L) (y : ℝ × Matrix (Fin D) (Fin D) ℂ) : ℝ :=
  if h : 0 < y.1 then ‖invT π h * y.2 * invT π h‖ else 0

/-- **Uniform convergence on compact sets** of clocks `b > 0` and neutral records, for the ports `p` on the
torus of side `L + 1`. -/
theorem testNorm_tendstoUniformlyOn (p : Fin D → Site3D) {K : Set (ℝ × Matrix (Fin D) (Fin D) ℂ)}
    (hK : IsCompact K) (hKp : ∀ y ∈ K, 0 < y.1 ∧ y.2ᴴ = y.2 ∧ y.2 *ᵥ (fun _ => 1) = 0) :
    TendstoUniformlyOn (fun (L : ℕ) y => testN (fun a => red (L + 1) (p a)) y)
      (fun y => limNorm p y.1 y.2) atTop K := by
  rw [← tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hK, tendstoLocallyUniformlyOn_iff_forall_tendsto]
  intro y hy
  obtain ⟨h0, hH, h1⟩ := hKp y hy
  have hf1 : Tendsto (fun q : ℕ × (ℝ × Matrix (Fin D) (Fin D) ℂ) => q.2.1) (atTop ×ˢ 𝓝[K] y) (𝓝 y.1) :=
    (continuous_fst.tendsto y).comp (tendsto_snd.mono_right nhdsWithin_le_nhds)
  have hf2 : Tendsto (fun q : ℕ × (ℝ × Matrix (Fin D) (Fin D) ℂ) => q.2.2) (atTop ×ˢ 𝓝[K] y) (𝓝 y.2) :=
    (continuous_snd.tendsto y).comp (tendsto_snd.mono_right nhdsWithin_le_nhds)
  have hpos : ∀ᶠ q : ℕ × (ℝ × Matrix (Fin D) (Fin D) ℂ) in atTop ×ˢ 𝓝[K] y, 0 < q.2.1 :=
    hf1.eventually_const_lt h0
  have ha : Tendsto (fun q : ℕ × (ℝ × Matrix (Fin D) (Fin D) ℂ) => limNorm p q.2.1 q.2.2) (atTop ×ˢ 𝓝[K] y)
      (𝓝 (limNorm p y.1 y.2)) := limNorm_tendsto p (hpos.mono fun _ h => h.le) hf1 h0.le hf2
  have hc : Tendsto (fun q : ℕ × (ℝ × Matrix (Fin D) (Fin D) ℂ) => testN (fun a => red (q.1 + 1) (p a)) q.2)
      (atTop ×ˢ 𝓝[K] y) (𝓝 (limNorm p y.1 y.2)) := by
    -- a positive clock everywhere, equal to the given one eventually
    let b' : ℕ × (ℝ × Matrix (Fin D) (Fin D) ℂ) → ℝ := fun q => if 0 < q.2.1 then q.2.1 else 1
    have hb' : ∀ q, 0 < b' q := fun q => by
      change 0 < ite _ _ _
      split_ifs with h
      · exact h
      · exact one_pos
    have he : ∀ᶠ q in (atTop : Filter ℕ) ×ˢ 𝓝[K] y, b' q = q.2.1 := hpos.mono fun q h => ite_eq_left h
    have h2 := testNorm_tendsto (l := (atTop : Filter ℕ) ×ˢ 𝓝[K] y) (L := fun q => q.1 + 1) (p := p)
      (π := fun q a => red (q.1 + 1) (p a)) (b := b')
      ((tendsto_add_atTop_nat 1).comp tendsto_fst) hb' (hf1.congr' (he.mono fun _ h => h.symm)) h0.le
      (Eventually.of_forall fun q a a' => by funext j; simp [red]) hf2 hH h1
    refine h2.congr' ?_
    filter_upwards [he, hpos] with q h3 h4
    unfold testN
    rw [dite_eq_left h4]
    have h5 : ∀ (s : ℝ) (hs : 0 < s), s = q.2.1 → invT (fun a => red (q.1 + 1) (p a)) hs =
        invT (fun a => red (q.1 + 1) (p a)) h4 := fun s hs h => by subst h; rfl
    rw [h5 _ (hb' q) h3]
  exact (ha.prodMk_nhds hc).mono_right (nhds_le_uniformity _)

end Conv

/-! ## Enumeration of the ports -/

section Reindex

variable {D n : ℕ}

lemma submatrix_conj (e : Fin D ≃ Fin n) (A B : Matrix (Fin n) (Fin n) ℂ) :
    (A * B).submatrix e e = A.submatrix e e * B.submatrix e e := (Matrix.submatrix_mul_equiv A B e e e).symm

lemma norm_submatrix_herm (e : Fin D ≃ Fin n) {A : Matrix (Fin n) (Fin n) ℂ} (hA : Aᴴ = A) :
    ‖A.submatrix e e‖ = ‖A‖ := by
  have hAe : (A.submatrix e e)ᴴ = A.submatrix e e := by rw [Matrix.conjTranspose_submatrix, hA]
  have h1 := IsSelfAdjoint.toReal_spectralRadius_complex_eq_norm (a := A) hA
  have h2 := IsSelfAdjoint.toReal_spectralRadius_complex_eq_norm (a := A.submatrix e e) hAe
  have h3 : spectrum ℂ (A.submatrix e e) = spectrum ℂ A := by
    have h := AlgEquiv.spectrum_eq (Matrix.reindexAlgEquiv ℂ ℂ e.symm) A
    simpa [Matrix.coe_reindexAlgEquiv, Matrix.reindex_apply] using h
  rw [← h1, ← h2]
  refine congrArg _ (spectralRadius_congr' ?_).symm
  rw [quasispectrum_eq_spectrum_union_zero, quasispectrum_eq_spectrum_union_zero, h3]

/-- The operator norm does not depend on the enumeration. -/
lemma norm_submatrix (e : Fin D ≃ Fin n) (A : Matrix (Fin n) (Fin n) ℂ) : ‖A.submatrix e e‖ = ‖A‖ := by
  have h1 : ‖(Aᴴ * A).submatrix e e‖ = ‖Aᴴ * A‖ := norm_submatrix_herm e (by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose])
  rw [submatrix_conj, ← Matrix.conjTranspose_submatrix, Matrix.l2_opNorm_conjTranspose_mul_self,
    Matrix.l2_opNorm_conjTranspose_mul_self] at h1
  exact (mul_self_inj (norm_nonneg _) (norm_nonneg _)).1 h1

lemma invT_reindex {L : ℕ} [NeZero L] (e : Fin D ≃ Fin n) (π : Fin n → Torus3D L) {b : ℝ} (hb : 0 < b) :
    invT (π ∘ e) hb = (invT π hb).submatrix e e := by
  refine root_unique (invT_posSemidef _ hb) ((invT_posSemidef π hb).submatrix e) ?_
  rw [invT_sq, ← submatrix_conj, invT_sq]
  ext a a'
  rw [Matrix.submatrix_apply, capL_apply, capL_apply, Matrix.one_apply, Matrix.one_apply]
  simp [e.injective.eq_iff]

end Reindex

/-! ## Tiles -/

section Tile

/-- **The tested norm does not depend on the enumeration of the ports.** -/
theorem norm_recLN_reindex {P : ScaleParams} {H : HorizonConfig P} {s j D : ℕ} (T : TileConfig P H s j)
    (st : TileExecState P H T) (e : Fin D ≃ PortIdx T) :
    ‖recLN T st‖ = ‖invT (portSite T ∘ e) (tb_pos T) * (rawL T st).submatrix e e *
      invT (portSite T ∘ e) (tb_pos T)‖ := by
  rw [recLN_eq, invT_reindex e (portSite T) (tb_pos T), ← submatrix_conj, ← submatrix_conj]
  exact (norm_submatrix e _).symm

variable {X : Type*} {l : Filter X} {D : ℕ} {P : X → ScaleParams} {H : ∀ x, HorizonConfig (P x)} {s j : X → ℕ}
  {T : ∀ x, TileConfig (P x) (H x) (s x) (j x)} {e : ∀ x, Fin D ≃ PortIdx (T x)} {p : Fin D → Site3D} {b₀ : ℝ}

/-- **The quantity tested in the clause `lapN` converges**: the horizon, the tile and its state depend on `x`,
and the raw record converges in a fixed chart. -/
theorem recLN_tendsto (hL : Tendsto (fun x => (H x).L) l atTop) (hb₀ : 0 ≤ b₀)
    (hb : Tendsto (fun x => (H x).clock 0 * (T x).t) l (𝓝 b₀))
    (hπ : ∀ᶠ x in l, ∀ a a', portSite (T x) (e x a) - portSite (T x) (e x a') = red (H x).L (p a - p a'))
    {st : ∀ x, TileExecState (P x) (H x) (T x)} {R₀ : Matrix (Fin D) (Fin D) ℂ}
    (hR : Tendsto (fun x => (rawL (T x) (st x)).submatrix (e x) (e x)) l (𝓝 R₀))
    (hH : R₀ᴴ = R₀) (h1 : R₀ *ᵥ (fun _ => 1) = 0) :
    Tendsto (fun x => ‖recLN (T x) (st x)‖) l (𝓝 (limNorm p b₀ R₀)) :=
  (testNorm_tendsto (π := fun x => portSite (T x) ∘ e x) (p := p) hL (fun x => tb_pos (T x)) hb hb₀ hπ hR hH
    h1).congr fun x => (norm_recLN_reindex (T x) (st x) (e x)).symm

/-- The test of the clause `lapN` at one prefix, in the format of `PrefixLemma`. -/
def lapTest {P : ScaleParams} {H : HorizonConfig P} {s j : ℕ} (T : TileConfig P H s j) (cT : ℝ) (up : Bool)
    (st : TileExecState P H T) : PrefixLemma.Test :=
  ⟨‖recLN T st‖, cT / 10 * T.t ^ (Freedman.aStarPar / 2), up⟩

/-- **The hypothesis of `PrefixLemma.run_eventually` for this test**, with a limit threshold `≠ 0`. -/
theorem recLN_test_conv (hL : Tendsto (fun x => (H x).L) l atTop) {t₀ c₀ : ℝ} (ht₀ : 0 < t₀) (hc₀ : 0 < c₀)
    (ht : Tendsto (fun x => (T x).t) l (𝓝 t₀)) (hc : Tendsto (fun x => (H x).clock 0) l (𝓝 c₀))
    (hπ : ∀ᶠ x in l, ∀ a a', portSite (T x) (e x a) - portSite (T x) (e x a') = red (H x).L (p a - p a'))
    {st : ∀ x, TileExecState (P x) (H x) (T x)} {R₀ : Matrix (Fin D) (Fin D) ℂ}
    (hR : Tendsto (fun x => (rawL (T x) (st x)).submatrix (e x) (e x)) l (𝓝 R₀))
    (hH : R₀ᴴ = R₀) (h1 : R₀ *ᵥ (fun _ => 1) = 0) {cT : ℝ} (hcT : 0 < cT) (up : Bool) :
    let T₀ : PrefixLemma.Test := ⟨limNorm p (c₀ * t₀) R₀, cT / 10 * t₀ ^ (Freedman.aStarPar / 2), up⟩
    T₀.thr ≠ 0 ∧ Tendsto (fun x => (lapTest (T x) cT up (st x)).val) l (𝓝 T₀.val) ∧
      Tendsto (fun x => (lapTest (T x) cT up (st x)).thr) l (𝓝 T₀.thr) ∧
      ∀ᶠ x in l, (lapTest (T x) cT up (st x)).up = T₀.up := by
  refine ⟨?_, ?_, ?_, Eventually.of_forall fun _ => rfl⟩
  · exact (mul_pos (by positivity) (Real.rpow_pos_of_pos ht₀ _)).ne'
  · exact recLN_tendsto hL (mul_pos hc₀ ht₀).le (hc.mul ht) hπ hR hH h1
  · exact (ht.rpow_const (Or.inl ht₀.ne')).const_mul _

end Tile

end

end Anderson3D.PrefixGreen
