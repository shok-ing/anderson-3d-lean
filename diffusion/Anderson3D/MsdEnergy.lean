import Anderson3D.MsdPoisson
import Anderson3D.MsdAbsorb

/-!
# From real energies to height `t` for the masked resolvent

`bz H P t z = t P (H - z - i t P)⁻¹ P` for a Hermitian matrix `H` and a set `P` of sites. It is analytic with norm at most
`t / (t + Im z)` in the upper half plane and has boundary values outside a finite set of energies. `energy_transfer`
moves a bound for the average logarithmic size of a cross block from real energies near `E` to `E + i t`; energies far
from `E` are damped by a scalar factor. `block_transfer` then removes the absorption and gives the block of the resolvent
`t P (H - E - i t)⁻¹ P`.
-/

set_option linter.unusedSectionVars false

namespace Anderson3D.Msd

open Finset Matrix AndersonTools.Traces Filter Topology
open scoped BigOperators ComplexOrder

noncomputable section

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The matrix `H - z - i t P`. -/
def mz (H : Matrix n n ℂ) (P : Finset n) (t : ℝ) (z : ℂ) : Matrix n n ℂ := H - z • 1 - (Complex.I * t) • projMat P

/-- The masked resolvent in clock units. -/
def bz (H : Matrix n n ℂ) (P : Finset n) (t : ℝ) (z : ℂ) : Matrix n n ℂ :=
  (t : ℂ) • (projMat P * (mz H P t z)⁻¹ * projMat P)

/-- The compressed resolvent in clock units. -/
def cz (H : Matrix n n ℂ) (P : Finset n) (t : ℝ) (z : ℂ) : Matrix n n ℂ :=
  (t : ℂ) • (projMat P * (H - z • 1)⁻¹ * projMat P)

lemma cInner_herm_im {H : Matrix n n ℂ} (hH : H.IsHermitian) (v : n → ℂ) : (cInner v (H *ᵥ v)).im = 0 := by
  have hc : star (cInner v (H *ᵥ v)) = cInner v (H *ᵥ v) := by rw [cInner_conj_symm, cInner_mulVec_left, hH.eq]
  have := congrArg Complex.im hc
  simp only [Complex.star_def, Complex.conj_im] at this
  linarith

/-- Dissipation identity. -/
lemma mz_im {H : Matrix n n ℂ} (hH : H.IsHermitian) (P : Finset n) (t : ℝ) (z : ℂ) (v : n → ℂ) :
    (cInner v (mz H P t z *ᵥ v)).im = -(z.im * vecNormSq v + t * vecNormSq (projMat P *ᵥ v)) := by
  have h1 : cInner v (projMat P *ᵥ v) = (vecNormSq (projMat P *ᵥ v) : ℂ) := by
    rw [← cInner_self, cInner_mulVec_left, projMat_conjTranspose, Matrix.mulVec_mulVec, projMat_mul_self]
  rw [mz, Matrix.sub_mulVec, Matrix.sub_mulVec, cInner_sub_right, cInner_sub_right, Matrix.smul_mulVec, Matrix.smul_mulVec,
    Matrix.one_mulVec, cInner_smul_right, cInner_smul_right, h1, cInner_self, Complex.sub_im, Complex.sub_im,
    cInner_herm_im hH]
  simp
  ring

lemma mz_det {H : Matrix n n ℂ} (hH : H.IsHermitian) (P : Finset n) {t : ℝ} (ht : 0 ≤ t) {z : ℂ} (hz : 0 < z.im) :
    IsUnit (mz H P t z).det := by
  rw [isUnit_iff_ne_zero]
  intro h0
  obtain ⟨v, hv, h⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
  have h1 := mz_im hH P t z v
  rw [h] at h1
  have h2 : cInner v (0 : n → ℂ) = 0 := by simp [cInner]
  rw [h2, Complex.zero_im] at h1
  have h3 := mul_nonneg ht (vecNormSq_nonneg (projMat P *ᵥ v))
  have h4 : 0 < vecNormSq v := by
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hv
    exact sum_pos' (fun _ _ => sq_nonneg _) ⟨i, mem_univ i, by have := norm_pos_iff.2 hi; positivity⟩
  nlinarith [mul_pos hz h4]

lemma bz_op {H : Matrix n n ℂ} (hH : H.IsHermitian) (P : Finset n) {t : ℝ} (ht : 0 < t) {z : ℂ} (hz : 0 < z.im) :
    OpNormLe (bz H P t z) (t / (t + z.im)) := by
  have hd := mz_det hH P ht.le hz
  refine ⟨by positivity, fun w => ?_⟩
  set v := (mz H P t z)⁻¹ *ᵥ (projMat P *ᵥ w) with hv
  have h1 : mz H P t z *ᵥ v = projMat P *ᵥ w := by
    rw [hv, Matrix.mulVec_mulVec, mul_nonsing_inv _ hd, Matrix.one_mulVec]
  have h2 := mz_im hH P t z v
  rw [h1] at h2
  have h3 : ∀ v' : n → ℂ, cInner v' (projMat P *ᵥ w) = cInner (projMat P *ᵥ v') w := fun v' => by
    rw [cInner_mulVec_left, projMat_conjTranspose]
  have h4 : z.im * vecNormSq v + t * vecNormSq (projMat P *ᵥ v) ≤ vecNorm (projMat P *ᵥ v) * vecNorm w := by
    have := (Complex.abs_im_le_norm (cInner v (projMat P *ᵥ w))).trans
      ((congrArg norm (h3 v)).le.trans (norm_cInner_le _ _))
    rw [h2, abs_neg] at this
    exact (le_abs_self _).trans this
  have h5 : vecNormSq (projMat P *ᵥ v) ≤ vecNormSq v := by
    have := (opNormLe_iff_sq _ zero_le_one).1 (op_projMat P) v
    rwa [one_pow, one_mul] at this
  have h6 : (t + z.im) * vecNorm (projMat P *ᵥ v) ≤ vecNorm w := by
    have h7 : (t + z.im) * vecNorm (projMat P *ᵥ v) ^ 2 ≤ vecNorm (projMat P *ᵥ v) * vecNorm w := by
      rw [vecNorm_sq]; nlinarith [mul_le_mul_of_nonneg_left h5 hz.le]
    rcases (vecNorm_nonneg (projMat P *ᵥ v)).eq_or_lt with h0 | h0
    · rw [← h0, mul_zero]; exact vecNorm_nonneg w
    · by_contra hc
      push Not at hc
      nlinarith
  have e : bz H P t z *ᵥ w = (t : ℂ) • (projMat P *ᵥ v) := by
    rw [bz, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  rw [e, vecNorm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  nlinarith

/-- Relation between the two resolvents. -/
lemma cz_eq {H : Matrix n n ℂ} (hH : H.IsHermitian) (P : Finset n) {t : ℝ} (ht : 0 ≤ t) {z : ℂ} (hz : 0 < z.im) :
    cz H P t z = bz H P t z - Complex.I • (bz H P t z * cz H P t z) := by
  have h1 := mz_det hH P ht hz
  have h2 : IsUnit (H - z • 1).det := by
    have := mz_det hH P le_rfl hz
    simpa [mz] using this
  set R := (H - z • 1)⁻¹ with hR
  set G := (mz H P t z)⁻¹ with hG
  have e : G - R = (Complex.I * t) • (G * projMat P * R) := by
    have e1 : (Complex.I * t) • projMat P = (H - z • 1) - mz H P t z := by rw [mz]; abel
    calc G - R = G * ((H - z • 1) * R) - (G * mz H P t z) * R := by
          rw [hR, mul_nonsing_inv _ h2, hG, nonsing_inv_mul _ h1, mul_one, one_mul]
      _ = G * ((H - z • 1) - mz H P t z) * R := by noncomm_ring
      _ = _ := by rw [← e1, mul_smul_comm, smul_mul_assoc]
  have hPP := projMat_mul_self P
  have e2 : bz H P t z - cz H P t z = Complex.I • (bz H P t z * cz H P t z) := by
    have e3 : bz H P t z * cz H P t z = ((t : ℂ) * t) • (projMat P * (G * projMat P * R) * projMat P) := by
      rw [bz, cz, smul_mul_smul_comm]
      congr 1
      calc _ = projMat P * G * (projMat P * projMat P) * R * projMat P := by simp only [mul_assoc]; rfl
        _ = _ := by rw [hPP]; simp only [mul_assoc]
    have e4 : bz H P t z - cz H P t z = (t : ℂ) • (projMat P * (G - R) * projMat P) := by
      rw [bz, cz, ← smul_sub]; congr 1; noncomm_ring
    rw [e4, e, e3, mul_smul_comm, smul_mul_assoc, smul_smul, smul_smul]
    congr 1; ring
  rw [← e2]; abel

/-! ### Analyticity and boundary values -/

lemma mz_analytic (H : Matrix n n ℂ) (P : Finset n) (t : ℝ) (i j : n) (w : ℂ) : AnalyticAt ℂ (fun z => mz H P t z i j) w := by
  simp only [mz, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  exact (analyticAt_const.sub (analyticAt_id.mul analyticAt_const)).sub analyticAt_const

lemma bz_analytic (H : Matrix n n ℂ) (P : Finset n) (t : ℝ) {w : ℂ} (hw : (mz H P t w).det ≠ 0) (i j : n) :
    AnalyticAt ℂ (fun z => bz H P t z i j) w := by
  have hdet : AnalyticAt ℂ (fun z => (mz H P t z).det) w :=
    det_analytic (s := Set.univ) (fun i j z _ => mz_analytic H P t i j z) w (Set.mem_univ w)
  have hadj : ∀ a b, AnalyticAt ℂ (fun z => (mz H P t z).adjugate a b) w := fun a b => by
    simp only [Matrix.adjugate_apply]
    refine det_analytic (s := Set.univ) (fun i j z _ => ?_) w (Set.mem_univ w)
    simp only [Matrix.updateRow_apply]
    split_ifs
    · exact analyticAt_const
    · exact mz_analytic H P t i j z
  have hinv : ∀ a b, AnalyticAt ℂ (fun z => (mz H P t z)⁻¹ a b) w := fun a b => by
    simp only [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv']
    exact (hdet.inv hw).mul (hadj a b)
  simp only [bz, Matrix.smul_apply, projMat, Matrix.mul_diagonal, Matrix.diagonal_mul, smul_eq_mul]
  exact analyticAt_const.mul ((analyticAt_const.mul (hinv i j)).mul analyticAt_const)

/-- Exceptional energies. -/
def badE (H : Matrix n n ℂ) (P : Finset n) (t : ℝ) : Set ℝ := {e | (mz H P t (e : ℂ)).det = 0}

lemma badE_finite (H : Matrix n n ℂ) (P : Finset n) (t : ℝ) : (badE H P t).Finite := by
  set A := H - (Complex.I * t) • projMat P with hA
  have e : ∀ z : ℂ, (mz H P t z).det = (-1) ^ Fintype.card n * A.charpoly.eval z := fun z => by
    rw [Matrix.eval_charpoly, ← Matrix.det_neg]
    congr 1
    rw [mz, hA, Matrix.scalar_apply, ← Matrix.smul_one_eq_diagonal]; abel
  have hne : A.charpoly ≠ 0 := A.charpoly_monic.ne_zero
  have h := (A.charpoly.roots.toFinset.finite_toSet).preimage (f := fun e : ℝ => (e : ℂ)) Complex.ofReal_injective.injOn
  refine h.subset fun e' he => ?_
  have h1 : (mz H P t (e' : ℂ)).det = 0 := he
  rw [e] at h1
  have h2 : A.charpoly.eval (e' : ℂ) = 0 := (mul_eq_zero.1 h1).resolve_left (by simp)
  simp only [Set.mem_preimage, Finset.mem_coe, Multiset.mem_toFinset]
  exact (Polynomial.mem_roots hne).2 h2

lemma hs_le_card {A : Matrix n n ℂ} {c : ℝ} (hA : OpNormLe A c) : hsNormSq A ≤ Fintype.card n * c ^ 2 := by
  have h := hsNormSq_mul_le_hsNormSq_mul_opNormSq (A := (1 : Matrix n n ℂ)) hA
  rw [one_mul] at h
  refine h.trans (le_of_eq ?_)
  congr 1
  unfold hsNormSq
  calc _ = ∑ _i : n, (1 : ℝ) := sum_congr rfl fun i _ => by
        rw [sum_eq_single i (fun j _ hj => by rw [Matrix.one_apply_ne hj.symm]; simp) (by simp)]; simp
    _ = _ := by simp

lemma op_block {A : Matrix n n ℂ} {c : ℝ} (hA : OpNormLe A c) (I J : Finset n) : OpNormLe (projMat I * A * projMat J) c := by
  have := opNormLe_mul (opNormLe_mul (op_projMat I) hA) (op_projMat J)
  rwa [one_mul, mul_one] at this

/-- Damping factor, equal to one at `E + i t`. -/
def damp (E t : ℝ) (z : ℂ) : ℂ := 2 * Complex.I * t / (z - E + Complex.I * t)

lemma damp_den {E t : ℝ} (ht : 0 < t) {z : ℂ} (hz : 0 ≤ z.im) :
    z - E + Complex.I * t ≠ 0 ∧ t ≤ ‖z - E + Complex.I * t‖ ∧ |z.re - E| ≤ ‖z - E + Complex.I * t‖ := by
  have h1 : (z - E + Complex.I * t).im = z.im + t := by simp
  have h2 : (z - E + Complex.I * t).re = z.re - E := by simp
  have h3 := Complex.abs_im_le_norm (z - E + Complex.I * t)
  have h4 := Complex.abs_re_le_norm (z - E + Complex.I * t)
  rw [h1, abs_of_pos (by linarith)] at h3
  rw [h2] at h4
  refine ⟨fun h => ?_, by linarith, h4⟩
  rw [h, norm_zero] at h3; linarith

lemma damp_norm {E t : ℝ} (ht : 0 < t) {z : ℂ} (hz : 0 ≤ z.im) :
    ‖damp E t z‖ ≤ 2 ∧ ∀ δ > 0, δ ≤ |z.re - E| → ‖damp E t z‖ ≤ 2 * t / δ := by
  obtain ⟨h0, h1, h2⟩ := damp_den (E := E) ht hz
  have e : ‖damp E t z‖ = 2 * t / ‖z - E + Complex.I * t‖ := by
    rw [damp, norm_div, norm_mul, norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht]
    norm_num
  rw [e]
  refine ⟨?_, fun δ hδ h => ?_⟩
  · rw [div_le_iff₀ (by linarith)]; linarith
  · exact div_le_div_of_nonneg_left (by positivity) hδ (h.trans h2)

/-- **From real energies to height `t`.** -/
theorem energy_transfer {Ω : Type*} (s : Finset Ω) (q : Ω → ℝ) (hq : ∀ ω, 0 ≤ q ω) {H : Ω → Matrix n n ℂ}
    (hH : ∀ ω, (H ω).IsHermitian) (P I J : Ω → Finset n) {E t δ b S : ℝ} (ht : 0 < t) (hδ : 0 < δ) (hS : 0 ≤ S) (hb : 0 ≤ b)
    (d : ℕ) (hreal : ∀ e : ℝ, |e - E| < δ → (∀ ω ∈ s, e ∉ badE (H ω) (P ω) t) →
      ∑ ω ∈ s, q ω * gd (((2 ^ d * S : ℝ) : ℂ) • (projMat (I ω) * bz (H ω) (P ω) t e * projMat (J ω))) ≤ b) :
    ∑ ω ∈ s, q ω * gd ((S : ℂ) • (projMat (I ω) * bz (H ω) (P ω) t (E + Complex.I * t) * projMat (J ω))) ≤
      b + (∑ ω ∈ s, q ω) * (Fintype.card n * (S * (2 * t / δ) ^ d) ^ 2) := by
  classical
  -- restrict to the finite sample space
  set F : Set ℝ := ⋃ ω ∈ s, badE (H ω) (P ω) t with hF
  have hFf : F.Finite := s.finite_toSet.biUnion fun ω _ => badE_finite (H ω) (P ω) t
  set Z : s → ℂ → Matrix n n ℂ := fun ω z =>
    (damp E t z ^ d * S) • (projMat (I ω) * bz (H ω) (P ω) t z * projMat (J ω)) with hZ
  have hopB : ∀ ω : s, ∀ z : ℂ, 0 < z.im → OpNormLe (bz (H ω) (P ω) t z) 1 := fun ω z hz =>
    opNormLe_mono (bz_op (hH ω) (P ω) ht hz) (by rw [div_le_one (by linarith)]; linarith)
  have hcont : ∀ ω : s, ∀ e ∉ F, ContinuousAt (Z ω) (e : ℂ) := by
    intro ω e he
    have hd : (mz (H ω) (P ω) t (e : ℂ)).det ≠ 0 := fun h => he (Set.mem_biUnion ω.2 h)
    have h1 : ContinuousAt (fun z => bz (H ω) (P ω) t z) (e : ℂ) :=
      continuousAt_pi.2 fun i => continuousAt_pi.2 fun j => (bz_analytic (H ω) (P ω) t hd i j).continuousAt
    have h2 : ContinuousAt (damp E t) (e : ℂ) := by
      unfold damp
      exact continuousAt_const.div (by fun_prop) (damp_den (E := E) ht (by simp)).1
    exact ((h2.pow d).mul continuousAt_const).smul ((continuousAt_const.mul h1).mul continuousAt_const)
  have hbd : ∀ e : ℝ, e ∉ F → ∀ ω : s, OpNormLe (bz (H ω) (P ω) t (e : ℂ)) 1 := by
    intro e he ω
    have hd : (mz (H ω) (P ω) t (e : ℂ)).det ≠ 0 := fun h => he (Set.mem_biUnion ω.2 h)
    have h1 : ContinuousAt (fun z => bz (H ω) (P ω) t z) (e : ℂ) :=
      continuousAt_pi.2 fun i => continuousAt_pi.2 fun j => (bz_analytic (H ω) (P ω) t hd i j).continuousAt
    have hlim : Tendsto (fun k : ℕ => (e : ℂ) + Complex.I * ((1 / ((k : ℝ) + 1) : ℝ) : ℂ)) atTop (𝓝 (e : ℂ)) := by
      have h3 := (Complex.continuous_ofReal.tendsto 0).comp tendsto_one_div_add_atTop_nhds_zero_nat
      have h4 := (h3.const_mul Complex.I).const_add (e : ℂ)
      simpa [Function.comp_def] using h4
    refine (opNormLe_iff_sq _ zero_le_one).2 fun v => ?_
    have hc : ContinuousAt (fun z => vecNormSq (bz (H ω) (P ω) t z *ᵥ v)) (e : ℂ) := by
      have hcv : Continuous fun A : Matrix n n ℂ => vecNormSq (A *ᵥ v) := by unfold vecNormSq; fun_prop
      exact hcv.continuousAt.comp h1
    refine le_of_tendsto (hc.tendsto.comp hlim) (Eventually.of_forall fun k => ?_)
    refine (opNormLe_iff_sq _ zero_le_one).1 (hopB ω _ ?_) v
    simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, zero_mul,
      one_mul, zero_add]
    positivity
  have key := gd_transfer (E := E) (b := b + (∑ ω ∈ s, q ω) * (Fintype.card n * (S * (2 * t / δ) ^ d) ^ 2))
    (c := fun _ => Fintype.card n * (2 ^ d * S) ^ 2)
    (Finset.univ : Finset s) (fun ω => q ω) (fun ω => hq ω) (Z := Z) (Zb := fun ω e => Z ω (e : ℂ)) ht hFf ?_ ?_ ?_ ?_
  · have h1 : damp E t (E + Complex.I * t) = 1 := by
      have h0 : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
      have h2 := Complex.I_ne_zero
      unfold damp
      rw [div_eq_one_iff_eq (damp_den (E := E) ht (by simp [ht.le])).1]; ring
    simp only [hZ, h1, one_pow, one_mul] at key
    rwa [Finset.sum_coe_sort s fun ω => q ω *
      gd ((S : ℂ) • (projMat (I ω) * bz (H ω) (P ω) t (E + Complex.I * t) * projMat (J ω)))] at key
  · intro ω i j z hz
    have hz' : 0 < z.im := hz
    have h1 := bz_analytic (H ω) (P ω) t (mz_det (hH ω) (P ω) ht.le hz').ne_zero i j
    simp only [hZ, Matrix.smul_apply, projMat, Matrix.mul_diagonal, Matrix.diagonal_mul, smul_eq_mul]
    have h2 : AnalyticAt ℂ (damp E t) z := by
      unfold damp
      exact analyticAt_const.div ((analyticAt_id.sub analyticAt_const).add analyticAt_const) (damp_den (E := E) ht hz'.le).1
    exact ((h2.pow d).mul analyticAt_const).mul ((analyticAt_const.mul h1).mul analyticAt_const)
  · intro ω z hz
    refine (gd_le_hs _).trans (hs_le_card ?_)
    refine opNormLe_mono (opNormLe_smul _ (op_block (hopB ω z hz) (I ω) (J ω))) ?_
    rw [mul_one, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hS]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (damp_norm ht hz.le).1 d) hS
  · intro ω e he
    exact (hcont ω e he).tendsto.mono_left nhdsWithin_le_nhds
  · intro e he
    have hcr : 0 ≤ (∑ ω ∈ s, q ω) * (Fintype.card n * (S * (2 * t / δ) ^ d) ^ 2) :=
      mul_nonneg (sum_nonneg fun ω _ => hq ω) (by positivity)
    by_cases hcase : |e - E| < δ
    · refine le_trans ?_ ((hreal e hcase fun ω hω h => he (Set.mem_biUnion hω h)).trans (le_add_of_nonneg_right hcr))
      rw [← Finset.sum_coe_sort s fun ω => q ω *
        gd (((2 ^ d * S : ℝ) : ℂ) • (projMat (I ω) * bz (H ω) (P ω) t e * projMat (J ω)))]
      refine sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left ?_ (hq ω)
      simp only [hZ]
      rw [gd_phase]
      refine gd_smul_mono _ (norm_nonneg _) ?_
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hS]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (damp_norm ht (by simp)).1 d) hS
    · refine le_trans ?_ (le_add_of_nonneg_left hb)
      rw [← Finset.sum_coe_sort s, sum_mul]
      refine sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left ?_ (hq ω)
      refine (gd_le_hs _).trans (hs_le_card ?_)
      refine opNormLe_mono (opNormLe_smul _ (op_block (hbd e he ω) (I ω) (J ω))) ?_
      rw [mul_one, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hS, mul_comm]
      refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) ?_ d) hS
      exact (damp_norm ht (by simp)).2 δ hδ (by simpa using not_lt.1 hcase)

/-- **Cross blocks of the compressed resolvent at height `t`**, from the cross blocks of the masked resolvent at real
energies near `E`. `D` is a distance function, at most `0` on `I` and larger than `1` on `J`. -/
theorem block_transfer {Ω : Type*} (s : Finset Ω) (q : Ω → ℝ) (hq : ∀ ω, 0 ≤ q ω) {H : Ω → Matrix n n ℂ}
    (hH : ∀ ω, (H ω).IsHermitian) (P I J : Ω → Finset n) (D : Ω → n → ℝ) (hI : ∀ ω, ∀ x ∈ I ω, D ω x ≤ 0)
    (hJ : ∀ ω, ∀ x ∈ J ω, 1 < D ω x) {E t δ b S : ℝ} (ht : 0 < t) (hδ : 0 < δ) (hS : 0 ≤ S) (hb : 0 ≤ b) (d N : ℕ)
    (hreal : ∀ k < N, ∀ j ≤ k, ∀ e : ℝ, |e - E| < δ → (∀ ω ∈ s, e ∉ badE (H ω) (P ω) t) →
      ∑ ω ∈ s, q ω * gd (((2 ^ d * (S * (N + 1)) : ℝ) : ℂ) • (projMat (lowS (D ω) (j * (1 / ((k : ℝ) + 1)))) *
        bz (H ω) (P ω) t e * projMat (highS (D ω) ((j + 1 : ℕ) * (1 / ((k : ℝ) + 1)))))) ≤ b) :
    ∑ ω ∈ s, q ω * gd ((S : ℂ) • (projMat (I ω) * cz (H ω) (P ω) t (E + Complex.I * t) * projMat (J ω))) ≤
      N * (N + 1) * (b + (∑ ω ∈ s, q ω) * (Fintype.card n * (S * (N + 1) * (2 * t / δ) ^ d) ^ 2)) +
        (S * (N + 1) * (1 / 2) ^ N) ^ 2 * ∑ ω ∈ s, q ω * hsNormSq (cz (H ω) (P ω) t (E + Complex.I * t)) := by
  set z : ℂ := E + Complex.I * t with hz
  have hzi : z.im = t := by simp [hz]
  have hz0 : 0 < z.im := by rw [hzi]; exact ht
  set K := b + (∑ ω ∈ s, q ω) * (Fintype.card n * (S * (N + 1) * (2 * t / δ) ^ d) ^ 2) with hK
  have hK0 : 0 ≤ K := add_nonneg hb (mul_nonneg (sum_nonneg fun ω _ => hq ω) (by positivity))
  set T : ℕ → ℕ → Ω → ℝ := fun k j ω => gd (((S * (N + 1) : ℝ) : ℂ) • (projMat (lowS (D ω) (j * (1 / ((k : ℝ) + 1)))) *
    bz (H ω) (P ω) t z * projMat (highS (D ω) ((j + 1 : ℕ) * (1 / ((k : ℝ) + 1)))))) with hT
  have h1 : ∀ ω, gd ((S : ℂ) • (projMat (I ω) * cz (H ω) (P ω) t z * projMat (J ω))) ≤
      ∑ k ∈ range N, ∑ j ∈ range (k + 1), T k j ω + (S * (N + 1) * (1 / 2) ^ N) ^ 2 * hsNormSq (cz (H ω) (P ω) t z) :=
    fun ω => absorb (cz_eq (hH ω) (P ω) ht.le hz0)
      (opNormLe_mono (bz_op (hH ω) (P ω) ht hz0) (by rw [hzi]; exact le_of_eq (by field_simp; norm_num))) (hI ω) (hJ ω) N hS
  have h2 : ∀ k ∈ range N, ∀ j ∈ range (k + 1), ∑ ω ∈ s, q ω * T k j ω ≤ K := fun k hk j hj =>
    energy_transfer s q hq hH P _ _ ht hδ (by positivity) hb d
      (hreal k (mem_range.1 hk) j (Nat.lt_succ_iff.1 (mem_range.1 hj)))
  calc _ ≤ ∑ ω ∈ s, q ω * (∑ k ∈ range N, ∑ j ∈ range (k + 1), T k j ω +
        (S * (N + 1) * (1 / 2) ^ N) ^ 2 * hsNormSq (cz (H ω) (P ω) t z)) :=
        sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (h1 ω) (hq ω)
    _ = ∑ k ∈ range N, ∑ j ∈ range (k + 1), ∑ ω ∈ s, q ω * T k j ω +
        (S * (N + 1) * (1 / 2) ^ N) ^ 2 * ∑ ω ∈ s, q ω * hsNormSq (cz (H ω) (P ω) t z) := by
        simp only [mul_add, sum_add_distrib, mul_sum]
        congr 1
        · rw [sum_comm]
          exact sum_congr rfl fun k _ => sum_comm
        · exact sum_congr rfl fun ω _ => by ring
    _ ≤ _ := by
        refine add_le_add ?_ le_rfl
        calc _ ≤ ∑ k ∈ range N, ((N : ℝ) + 1) * K := by
              refine sum_le_sum fun k hk => (sum_le_sum (h2 k hk)).trans ?_
              rw [sum_const, card_range, nsmul_eq_mul]
              refine mul_le_mul_of_nonneg_right ?_ hK0
              have : k + 1 ≤ N + 1 := by have := mem_range.1 hk; omega
              exact_mod_cast this
          _ = _ := by rw [sum_const, card_range, nsmul_eq_mul]; ring

end

end Anderson3D.Msd
