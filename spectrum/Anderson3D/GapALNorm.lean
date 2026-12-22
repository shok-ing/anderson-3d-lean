import Anderson3D.GapAPreCond
import Anderson3D.TileMatrixMoments

/-!
# Part A, channel `L` in the potential norm: the energy norm and its dual

The potential norm (compare (12) of the spectral paper):
for `f` on the ports, the least value of `‖f - v ∘ site‖² + b⁻¹ ‖∇v‖²` over lattice functions `v`,
with `b = t₀ t`. There is no mass on `v`. For a positive definite Gram matrix we add the mass
`κ = 1 / (4 L³ b)` and let `v` live on the whole torus. Since graph Laplacian forms do not see
constants, the torus Poincaré inequality removes the mass at the cost of a factor `2`.

Everything here is stated for a site map `π : Fin D → Torus3D L`, with at most two ports per site
where needed; no tile law and no run occurs.
-/

namespace Anderson3D.GapAL

open scoped BigOperators Matrix ComplexOrder Matrix.Norms.L2Operator
open Anderson3D Anderson3D.StageState Anderson3D.OrdinaryTile
open AndersonTools

noncomputable section

section Generic

variable {D L : ℕ} [NeZero L]

/-- Massless energy of a splitting `f = (f - v ∘ π) + v ∘ π`. -/
def splitEnergy (π : Fin D → Torus3D L) (b : ℝ) (f : Fin D → ℂ) (v : Torus3D L → ℂ) : ℝ :=
  Traces.vecNormSq (fun a => f a - v (π a)) + b⁻¹ * TrialUpdates.torusGradNormSq L v

/-- The mass that makes the Gram matrix definite. -/
def massK (L : ℕ) (b : ℝ) : ℝ := 1 / (4 * (L : ℝ) ^ 3 * b)

lemma massK_pos {b : ℝ} (hb : 0 < b) : 0 < massK L b := by
  have : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne L))
  unfold massK; positivity

/-- Pullback of lattice functions to the ports. -/
def pullMat (π : Fin D → Torus3D L) : Matrix (Fin D) (Torus3D L) ℂ :=
  Matrix.of fun a x => if π a = x then 1 else 0

lemma pullMat_mulVec (π : Fin D → Torus3D L) (v : Torus3D L → ℂ) (a : Fin D) :
    (pullMat π *ᵥ v) a = v (π a) := by
  simp [pullMat, Matrix.mulVec, dotProduct]

/-- Lattice gradient. -/
def gradMat (L : ℕ) [NeZero L] : Matrix (Torus3D L × Fin 3) (Torus3D L) ℂ :=
  Matrix.of fun e x => (if e.1 + TrialUpdates.torusBasis L e.2 = x then 1 else 0) -
    (if e.1 = x then 1 else 0)

lemma gradMat_mulVec (v : Torus3D L → ℂ) (e : Torus3D L × Fin 3) :
    (gradMat L *ᵥ v) e = v (e.1 + TrialUpdates.torusBasis L e.2) - v e.1 := by
  simp [gradMat, Matrix.mulVec, dotProduct, sub_mul, Finset.sum_sub_distrib]

lemma vecNormSq_gradMat (v : Torus3D L → ℂ) :
    Traces.vecNormSq (gradMat L *ᵥ v) = TrialUpdates.torusGradNormSq L v := by
  unfold Traces.vecNormSq TrialUpdates.torusGradNormSq
  rw [Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun d _ => by rw [gradMat_mulVec]

lemma cInner_adj {ι κ : Type*} [Fintype ι] [Fintype κ] (A : Matrix ι κ ℂ) (x : κ → ℂ) (y : ι → ℂ) :
    Traces.cInner (A *ᵥ x) y = Traces.cInner x (Aᴴ *ᵥ y) := by
  unfold Traces.cInner
  simp only [Matrix.mulVec, dotProduct, star_sum, star_mul, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by
    simp only [Matrix.conjTranspose_apply]; ring

lemma cInner_self {ι : Type*} [Fintype ι] (u : ι → ℂ) :
    Traces.cInner u u = ((Traces.vecNormSq u : ℝ) : ℂ) := by
  unfold Traces.cInner Traces.vecNormSq
  simp only [Complex.ofReal_sum, Complex.ofReal_pow]
  exact Finset.sum_congr rfl fun i _ => by rw [Complex.star_def, Complex.conj_mul']

/-- `κ + b⁻¹ ∇ᴴ∇` on the torus. -/
def latGram (L : ℕ) [NeZero L] (κ b : ℝ) : Matrix (Torus3D L) (Torus3D L) ℂ :=
  ((κ : ℝ) : ℂ) • 1 + ((b⁻¹ : ℝ) : ℂ) • ((gradMat L)ᴴ * gradMat L)

lemma cInner_latGram (κ b : ℝ) (v : Torus3D L → ℂ) :
    Traces.cInner v (latGram L κ b *ᵥ v) =
      ((κ * Traces.vecNormSq v + b⁻¹ * TrialUpdates.torusGradNormSq L v : ℝ) : ℂ) := by
  have h1 : Traces.cInner v (latGram L κ b *ᵥ v) =
      ((κ : ℝ) : ℂ) * Traces.cInner v v +
        ((b⁻¹ : ℝ) : ℂ) * Traces.cInner v (((gradMat L)ᴴ * gradMat L) *ᵥ v) := by
    unfold latGram Traces.cInner
    rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  rw [h1, ← Matrix.mulVec_mulVec, ← cInner_adj, cInner_self, cInner_self, vecNormSq_gradMat]
  push_cast; ring

/-- The block `πᴴπ + κ + b⁻¹ ∇ᴴ∇` that is eliminated. -/
def elimMat (π : Fin D → Torus3D L) (κ b : ℝ) : Matrix (Torus3D L) (Torus3D L) ℂ :=
  (pullMat π)ᴴ * pullMat π + latGram L κ b

/-- Gram matrix of the energy norm on the ports. -/
def gramN (π : Fin D → Torus3D L) (κ b : ℝ) : Matrix (Fin D) (Fin D) ℂ :=
  1 - pullMat π * (elimMat π κ b)⁻¹ * (pullMat π)ᴴ

lemma grad_nonneg (v : Torus3D L → ℂ) : 0 ≤ TrialUpdates.torusGradNormSq L v :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma latGram_isHermitian (κ b : ℝ) : (latGram L κ b)ᴴ = latGram L κ b := by
  unfold latGram
  rw [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.conjTranspose_smul,
    Matrix.conjTranspose_one, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  simp

lemma elimMat_isHermitian (π : Fin D → Torus3D L) (κ b : ℝ) :
    (elimMat π κ b)ᴴ = elimMat π κ b := by
  unfold elimMat
  rw [Matrix.conjTranspose_add, latGram_isHermitian, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose]

lemma cInner_elimMat (π : Fin D → Torus3D L) (κ b : ℝ) (v : Torus3D L → ℂ) :
    Traces.cInner v (elimMat π κ b *ᵥ v) =
      ((Traces.vecNormSq (pullMat π *ᵥ v) + (κ * Traces.vecNormSq v +
        b⁻¹ * TrialUpdates.torusGradNormSq L v) : ℝ) : ℂ) := by
  have h1 : Traces.cInner v (elimMat π κ b *ᵥ v) =
      Traces.cInner v (((pullMat π)ᴴ * pullMat π) *ᵥ v) +
        Traces.cInner v (latGram L κ b *ᵥ v) := by
    unfold elimMat Traces.cInner
    rw [Matrix.add_mulVec, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by rw [Pi.add_apply]; ring
  rw [h1, cInner_latGram, ← Matrix.mulVec_mulVec, ← cInner_adj, cInner_self]
  push_cast; ring

lemma vecNormSq_pos {ι : Type*} [Fintype ι] {v : ι → ℂ} (hv : v ≠ 0) : 0 < Traces.vecNormSq v := by
  obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := by
    by_contra hall; push Not at hall; exact hv (funext hall)
  exact lt_of_lt_of_le (sq_pos_of_pos (norm_pos_iff.mpr hi))
    (Finset.single_le_sum (fun j _ => sq_nonneg ‖v j‖) (Finset.mem_univ i))

lemma elimMat_posDef (π : Fin D → Torus3D L) {κ b : ℝ} (hκ : 0 < κ) (hb : 0 < b) :
    (elimMat π κ b).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨elimMat_isHermitian π κ b, fun v hv => ?_⟩
  change (0 : ℂ) < Traces.cInner v (elimMat π κ b *ᵥ v)
  rw [cInner_elimMat]
  have h1 := mul_pos hκ (vecNormSq_pos hv)
  have h2 := mul_nonneg (inv_nonneg.mpr hb.le) (grad_nonneg v)
  exact Complex.zero_lt_real.mpr (by linarith [Traces.vecNormSq_nonneg (pullMat π *ᵥ v)])

/-- `gramN` is the Gram matrix of the energy norm: upper bound for every `v`, equality for one. -/
theorem gramN_le_and_decomp (π : Fin D → Torus3D L) {κ b : ℝ} (hκ : 0 < κ) (hb : 0 < b) :
    (∀ (f : Fin D → ℂ) (v : Torus3D L → ℂ),
      (Traces.cInner f (gramN π κ b *ᵥ f)).re ≤ splitEnergy π b f v + κ * Traces.vecNormSq v) ∧
    (∀ f : Fin D → ℂ, ∃ v : Torus3D L → ℂ,
      splitEnergy π b f v + κ * Traces.vecNormSq v = (Traces.cInner f (gramN π κ b *ᵥ f)).re) := by
  have hE := elimMat_posDef π hκ hb
  have hdet : IsUnit (elimMat π κ b).det := (Matrix.isUnit_iff_isUnit_det _).mp hE.isUnit
  have hinvR : elimMat π κ b * (elimMat π κ b)⁻¹ = 1 := Matrix.mul_nonsing_inv _ hdet
  have hinvH : ((elimMat π κ b)⁻¹)ᴴ = (elimMat π κ b)⁻¹ := by
    rw [Matrix.conjTranspose_nonsing_inv, elimMat_isHermitian]
  have hpsd : ∀ u : Torus3D L → ℂ, 0 ≤ (Traces.cInner u (elimMat π κ b *ᵥ u)).re := fun u => by
    rw [cInner_elimMat, Complex.ofReal_re]
    have h1 := mul_nonneg hκ.le (Traces.vecNormSq_nonneg u)
    have h2 := mul_nonneg (inv_nonneg.mpr hb.le) (grad_nonneg u)
    linarith [Traces.vecNormSq_nonneg (pullMat π *ᵥ u)]
  have hvar := fun (v : Torus3D L → ℂ) (f : Fin D → ℂ) =>
    TrialUpdates.dirichlet_schur_variational_le (elimMat π κ b) (-(pullMat π)ᴴ) 1 _
      (elimMat_isHermitian π κ b) hinvR hinvH hpsd v f
  have hS : (1 : Matrix (Fin D) (Fin D) ℂ) -
      (-(pullMat π)ᴴ)ᴴ * (elimMat π κ b)⁻¹ * (-(pullMat π)ᴴ) = gramN π κ b := by
    unfold gramN
    rw [Matrix.conjTranspose_neg, Matrix.conjTranspose_conjTranspose, Matrix.neg_mul,
      Matrix.mul_neg, Matrix.neg_mul, neg_neg]
  have hq : ∀ (v : Torus3D L → ℂ) (f : Fin D → ℂ),
      (Traces.cInner (Sum.elim v f) (Matrix.fromBlocks (elimMat π κ b) (-(pullMat π)ᴴ)
        (-(pullMat π)ᴴ)ᴴ 1 *ᵥ Sum.elim v f)).re =
      splitEnergy π b f v + κ * Traces.vecNormSq v := fun v f => by
    have h1 : Traces.cInner (Sum.elim v f) (Matrix.fromBlocks (elimMat π κ b) (-(pullMat π)ᴴ)
        (-(pullMat π)ᴴ)ᴴ 1 *ᵥ Sum.elim v f) =
        Traces.cInner v (elimMat π κ b *ᵥ v) - Traces.cInner v ((pullMat π)ᴴ *ᵥ f) -
          Traces.cInner f (pullMat π *ᵥ v) + Traces.cInner f f := by
      rw [Matrix.fromBlocks_mulVec]
      unfold Traces.cInner
      rw [Fintype.sum_sum_type]
      simp only [Sum.elim_inl, Sum.elim_inr, Sum.elim_comp_inl, Sum.elim_comp_inr, Pi.add_apply,
        Matrix.conjTranspose_neg, Matrix.conjTranspose_conjTranspose, Matrix.neg_mulVec,
        Pi.neg_apply, Matrix.one_mulVec, mul_add, mul_neg, Finset.sum_add_distrib,
        Finset.sum_neg_distrib]
      ring
    have h2 : Traces.vecNormSq (fun a => f a - v (π a)) =
        (Traces.cInner f f - Traces.cInner f (pullMat π *ᵥ v) -
          Traces.cInner (pullMat π *ᵥ v) f + Traces.cInner (pullMat π *ᵥ v) (pullMat π *ᵥ v)).re := by
      have h3 : (fun a => f a - v (π a)) = f - pullMat π *ᵥ v :=
        funext fun a => by rw [Pi.sub_apply, pullMat_mulVec]
      rw [h3, ← Complex.ofReal_re (Traces.vecNormSq (f - pullMat π *ᵥ v)), ← cInner_self]
      congr 1
      unfold Traces.cInner
      simp only [Pi.sub_apply, star_sub, sub_mul, mul_sub, Finset.sum_sub_distrib]; ring
    rw [h1, cInner_elimMat, ← cInner_adj]
    unfold splitEnergy
    rw [h2, cInner_self (pullMat π *ᵥ v)]
    simp only [Complex.add_re, Complex.sub_re, Complex.ofReal_re]; ring
  refine ⟨fun f v => ?_, fun f => ?_⟩
  · have h := (hvar v f).2.1
    rw [hS] at h
    exact h.trans_eq (hq v f)
  · have h := (hvar 0 f).2.2
    rw [hS] at h
    exact ⟨-((elimMat π κ b)⁻¹ *ᵥ (-(pullMat π)ᴴ *ᵥ f)), (hq _ f).symm.trans h⟩

lemma gramN_isHermitian (π : Fin D → Torus3D L) (κ b : ℝ) : (gramN π κ b).IsHermitian := by
  change (gramN π κ b)ᴴ = _
  unfold gramN
  rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_nonsing_inv,
    elimMat_isHermitian, Matrix.mul_assoc]

theorem gramN_posDef (π : Fin D → Torus3D L) {κ b : ℝ} (hκ : 0 < κ) (hb : 0 < b) :
    (gramN π κ b).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨gramN_isHermitian π κ b, fun f hf => ?_⟩
  obtain ⟨v, hv⟩ := (gramN_le_and_decomp π hκ hb).2 f
  have him : (star f ⬝ᵥ (gramN π κ b *ᵥ f)).im = 0 := by
    have h := cInner_adj (gramN π κ b) f f
    rw [(gramN_isHermitian π κ b).eq] at h
    have h2 : (starRingEnd ℂ) (Traces.cInner f (gramN π κ b *ᵥ f)) =
        Traces.cInner f (gramN π κ b *ᵥ f) := by
      rw [← h]
      conv_lhs => rw [h]
      unfold Traces.cInner
      rw [map_sum]
      exact Finset.sum_congr rfl fun i _ => by
        simp only [map_mul, Complex.star_def, Complex.conj_conj]; ring
    exact Complex.conj_eq_iff_im.mp h2
  have hre : 0 < (star f ⬝ᵥ (gramN π κ b *ᵥ f)).re := by
    change 0 < (Traces.cInner f (gramN π κ b *ᵥ f)).re
    rw [← hv]
    unfold splitEnergy
    have h2 := mul_nonneg (inv_nonneg.mpr hb.le) (grad_nonneg v)
    by_cases h0 : v = 0
    · have h3 : (fun a => f a - v (π a)) = f := funext fun a => by rw [h0]; simp
      rw [h3]
      linarith [vecNormSq_pos hf, mul_nonneg hκ.le (Traces.vecNormSq_nonneg v)]
    · linarith [mul_pos hκ (vecNormSq_pos h0), Traces.vecNormSq_nonneg (fun a => f a - v (π a))]
  exact Complex.lt_def.mpr ⟨hre, him.symm⟩

end Generic

end

end Anderson3D.GapAL
