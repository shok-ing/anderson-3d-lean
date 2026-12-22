import Anderson3D.AugSweepDet
import Anderson3D.DiffuMeas

/-!
# The augmented sweep, part 19: from the stacked kernels to the errors of the interface

`Diffu.StageRec` writes the observables of a stage as real and complex matrices; the elimination works with the blocks
`N`, `Nb`, `C` of a stacked kernel, for `κ` the identity or the conjugation.

* `obsN`, `obsB`, `obsC`: the blocks of a record. `Kk a N` is `F` or `K`, `Bk a Nb` is `B` or `B'`, `obsC` is `C` or `C'`.
* `liveO`: the indices of a record, its active sites and the measurement rows with both ends active.
* **`stageErrV_of_ends`**: if, for both `κ`, the image `endV` of every bounded test under the kernel of the next record is
  within `Y √(L³)` of the main term `mainV`, then `StageErrV` holds with `Y`.
-/

namespace Anderson3D.AugSweep

open scoped BigOperators Matrix
open Anderson3D Anderson3D.Operator
open AndersonTools
open AndersonTools.Traces (vecNormSq vecNorm OpNormLe)

noncomputable section

set_option linter.unusedSectionVars false

variable {L : ℕ} [NeZero L] {k : ℕ}

/-- The measurement indices. -/
abbrev Mix (L k : ℕ) : Type := Torus3D L × Fin k

/-- `t |g|²` or `t g²`. -/
def obsN (κ : ℂ →+* ℂ) (r : Diffu.StageRec L) (t : ℝ) : Matrix (Torus3D L) (Torus3D L) ℂ :=
  fun x y => t * (r.g x y * κ (r.g x y))

/-- The mixed block. -/
def obsB (κ : ℂ →+* ℂ) (r : Diffu.StageRec L) (sh : Fin k → Diffu.Shape) (t : ℝ) : Matrix (Torus3D L) (Mix L k) ℂ :=
  fun x m => t * ((r.g *ᵥ r.row (sh m.2) m.1) x * κ ((r.g *ᵥ r.row (sh m.2) m.1) x))

/-- The block of the measurement rows. -/
def obsC (κ : ℂ →+* ℂ) (r : Diffu.StageRec L) (sh : Fin k → Diffu.Shape) (t : ℝ) : Matrix (Mix L k) (Mix L k) ℂ :=
  fun m m' => t * ((r.row (sh m.2) m.1 ⬝ᵥ (r.g *ᵥ r.row (sh m'.2) m'.1)) *
    κ (r.row (sh m.2) m.1 ⬝ᵥ (r.g *ᵥ r.row (sh m'.2) m'.1)))

/-- The kernel on the output indices. -/
def obsK (κ : ℂ →+* ℂ) (r : Diffu.StageRec L) (sh : Fin k → Diffu.Shape) (t : ℝ) :
    Matrix (Torus3D L ⊕ Mix L k) (Torus3D L ⊕ Mix L k) ℂ :=
  Matrix.fromBlocks (obsN κ r t) (obsB κ r sh t) (obsB κ r sh t)ᵀ (obsC κ r sh t)

/-- The live output indices of a record. -/
def liveO (r : Diffu.StageRec L) (sh : Fin k → Diffu.Shape) : Finset (Torus3D L ⊕ Mix L k) :=
  open Classical in Finset.univ.filter fun
    | Sum.inl x => x ∈ r.D
    | Sum.inr m => m.1 ∈ r.D ∧ m.1 + projTorus L (sh m.2).1 ∈ r.D

lemma mem_liveO_inl {r : Diffu.StageRec L} {sh : Fin k → Diffu.Shape} {x : Torus3D L} :
    (Sum.inl x : Torus3D L ⊕ Mix L k) ∈ liveO r sh ↔ x ∈ r.D := by simp [liveO]

lemma mem_liveO_inr {r : Diffu.StageRec L} {sh : Fin k → Diffu.Shape} {m : Mix L k} :
    (Sum.inr m : Torus3D L ⊕ Mix L k) ∈ liveO r sh ↔ m.1 ∈ r.D ∧ m.1 + projTorus L (sh m.2).1 ∈ r.D := by simp [liveO]

/-- A record padded by zero. -/
structure Padded (r : Diffu.StageRec L) : Prop where
  a : ∀ x ∉ r.D, r.a x = 0
  g : ∀ x y, x ∉ r.D ∨ y ∉ r.D → r.g x y = 0
  symm : ∀ x y, r.g x y = r.g y x

lemma row_dead {r : Diffu.StageRec L} {sh : Fin k → Diffu.Shape} {m : Mix L k}
    (h : (Sum.inr m : Torus3D L ⊕ Mix L k) ∉ liveO r sh) : r.row (sh m.2) m.1 = 0 := by
  rw [mem_liveO_inr] at h
  unfold Diffu.StageRec.row
  exact ite_eq_right h

variable {κ : ℂ →+* ℂ} {r r' : Diffu.StageRec L} {sh : Fin k → Diffu.Shape} {t : ℝ}

lemma obsB_dead (x : Torus3D L) {m : Mix L k} (h : (Sum.inr m : Torus3D L ⊕ Mix L k) ∉ liveO r sh) :
    obsB κ r sh t x m = 0 := by
  unfold obsB; rw [row_dead h, Matrix.mulVec_zero, Pi.zero_apply, zero_mul, mul_zero]

lemma obsC_dead {m m' : Mix L k} (h : (Sum.inr m : Torus3D L ⊕ Mix L k) ∉ liveO r sh ∨
    (Sum.inr m' : Torus3D L ⊕ Mix L k) ∉ liveO r sh) : obsC κ r sh t m m' = 0 := by
  unfold obsC
  rcases h with h | h
  · rw [row_dead h, zero_dotProduct, zero_mul, mul_zero]
  · rw [row_dead h, Matrix.mulVec_zero, dotProduct_zero, zero_mul, mul_zero]

/-! ## The seminorm from the errors -/

lemma semiLe_of {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ] {M : Matrix α β ℂ} {ia : α → γ}
    (hi : Function.Injective ia) {q Y : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hY : 0 ≤ Y) {Δ : (γ → ℂ) → γ → ℂ}
    (hΔ : ∀ φ : γ → ℂ, (∀ i, ‖φ i‖ ≤ 1) → vecNorm (Δ φ) ≤ Y * Real.sqrt ((L : ℝ) ^ 3))
    (h : ∀ f : β → ℂ, (∀ j, ‖f j‖ ≤ 1) → ∃ φ : γ → ℂ, (∀ i, ‖φ i‖ ≤ 1) ∧ ∀ i, (M *ᵥ f) i = q * Δ φ (ia i)) :
    Diffu.SemiLe L M Y := by
  classical
  refine ⟨hY, fun f hf => ?_⟩
  obtain ⟨φ, h1, h2⟩ := h f hf
  have hL : (0 : ℝ) < (L : ℝ) ^ 3 := pow_pos (Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne L))) 3
  have h3 : vecNormSq (Δ φ) ≤ Y ^ 2 * (L : ℝ) ^ 3 := by
    have h4 := pow_le_pow_left₀ (Traces.vecNorm_nonneg _) (hΔ φ h1) 2
    rwa [vecNorm, Real.sq_sqrt (vecNormSq_nn _), mul_pow, Real.sq_sqrt hL.le] at h4
  have h5 : ∑ i, ‖(M *ᵥ f) i‖ ^ 2 ≤ vecNormSq (Δ φ) := by
    calc _ ≤ ∑ i, ‖Δ φ (ia i)‖ ^ 2 := Finset.sum_le_sum fun i _ => by
          rw [h2 i, norm_mul, Complex.norm_real, Real.norm_of_nonneg hq0]
          exact pow_le_pow_left₀ (by positivity) (mul_le_of_le_one_left (norm_nonneg _) hq1) 2
      _ = ∑ j ∈ Finset.univ.image ia, ‖Δ φ j‖ ^ 2 := (Finset.sum_image (f := fun j => ‖Δ φ j‖ ^ 2) fun _ _ _ _ h => hi h).symm
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => sq_nonneg _
  rw [inv_mul_le_iff₀ hL]
  linarith

/-- The error of the image of a test. -/
def dlt (κ : ℂ →+* ℂ) (r r' : Diffu.StageRec L) (sh : Fin k → Diffu.Shape) (t : ℝ) (V : Torus3D L → ℂ) (w : ℝ)
    (φ : Torus3D L ⊕ Mix L k → ℂ) : Torus3D L ⊕ Mix L k → ℂ :=
  endV r'.a (obsK κ r' sh t) (liveO r' sh) φ - mainV r.a (obsN κ r t) (obsB κ r sh t) (obsC κ r sh t) V w φ

/-- The image after the stage without the restriction to the live indices. -/
lemma endV_inl (h : Padded r') (φ : Torus3D L ⊕ Mix L k → ℂ) (x : Torus3D L) :
    endV r'.a (obsK κ r' sh t) (liveO r' sh) φ (Sum.inl x) = (Kk r'.a (obsN κ r' t) *ᵥ fun y => φ (Sum.inl y)) x +
      (Bk r'.a (obsB κ r' sh t) *ᵥ fun m => φ (Sum.inr m)) x := by
  have h1 : (Kk r'.a (obsN κ r' t) *ᵥ fun y => φ (Sum.inl y)) x + (Bk r'.a (obsB κ r' sh t) *ᵥ fun m => φ (Sum.inr m)) x =
      r'.a x * ∑ j, obsK κ r' sh t (Sum.inl x) j * (wgt r'.a j * φ j) := by
    rw [Fintype.sum_sum_type, mul_add, Finset.mul_sum, Finset.mul_sum]
    refine congrArg₂ _ (Finset.sum_congr rfl fun y _ => ?_) (Finset.sum_congr rfl fun m _ => ?_)
    · simp only [Kk, obsK, Matrix.fromBlocks_apply₁₁, wgt]; ring
    · simp only [Bk, obsK, Matrix.fromBlocks_apply₁₂, wgt, Complex.ofReal_one, one_mul]; ring
  rw [h1]
  unfold endV
  by_cases hx : x ∈ r'.D
  · rw [ite_eq_left (mem_liveO_inl.2 hx)]
    refine congrArg _ (Finset.sum_subset (Finset.subset_univ _) fun j _ hj => ?_)
    rcases j with y | m
    · have hy : y ∉ r'.D := fun h' => hj (mem_liveO_inl.2 h')
      simp only [wgt, h.a y hy, Complex.ofReal_zero, zero_mul, mul_zero]
    · simp only [obsK, Matrix.fromBlocks_apply₁₂, obsB_dead x hj, zero_mul]
  · rw [ite_eq_right fun h' => hx (mem_liveO_inl.1 h'), h.a x hx, Complex.ofReal_zero, zero_mul]

lemma endV_inr (h : Padded r') (φ : Torus3D L ⊕ Mix L k → ℂ) (m : Mix L k) :
    endV r'.a (obsK κ r' sh t) (liveO r' sh) φ (Sum.inr m) = ((Bk r'.a (obsB κ r' sh t))ᵀ *ᵥ fun y => φ (Sum.inl y)) m +
      (obsC κ r' sh t *ᵥ fun m => φ (Sum.inr m)) m := by
  have h1 : ((Bk r'.a (obsB κ r' sh t))ᵀ *ᵥ fun y => φ (Sum.inl y)) m + (obsC κ r' sh t *ᵥ fun m => φ (Sum.inr m)) m =
      ∑ j, obsK κ r' sh t (Sum.inr m) j * (wgt r'.a j * φ j) := by
    rw [Fintype.sum_sum_type]
    refine congrArg₂ _ (Finset.sum_congr rfl fun y _ => ?_) (Finset.sum_congr rfl fun m _ => ?_)
    · simp only [Matrix.transpose_apply, Bk, obsK, Matrix.fromBlocks_apply₂₁, wgt]; ring
    · simp only [obsK, Matrix.fromBlocks_apply₂₂, wgt, Complex.ofReal_one, one_mul]
  rw [h1]
  unfold endV
  by_cases hm : (Sum.inr m : Torus3D L ⊕ Mix L k) ∈ liveO r' sh
  · rw [ite_eq_left hm]
    simp only [wgt, Complex.ofReal_one, one_mul]
    refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj => ?_
    rcases j with y | m'
    · have hy : y ∉ r'.D := fun h' => hj (mem_liveO_inl.2 h')
      simp only [h.a y hy, Complex.ofReal_zero, zero_mul, mul_zero]
    · simp only [obsK, Matrix.fromBlocks_apply₂₂, obsC_dead (Or.inr hj), zero_mul]
  · rw [ite_eq_right hm]
    refine (Finset.sum_eq_zero fun j _ => ?_).symm
    rcases j with y | m'
    · simp only [obsK, Matrix.fromBlocks_apply₂₁, Matrix.transpose_apply, obsB_dead y hm, zero_mul]
    · simp only [obsK, Matrix.fromBlocks_apply₂₂, obsC_dead (Or.inl hm), zero_mul]

/-- **The four blocks for one `κ`**, in complex form. -/
theorem blocks_semiLe (h' : Padded r') {V : Torus3D L → ℂ} {q Y : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hY : 0 ≤ Y)
    (hsym : ∀ x y, r.g x y = r.g y x)
    (hdet : IsUnit (1 - ((1 - q : ℝ) : ℂ) • (Kk r.a (obsN κ r t) * Matrix.diagonal V)).det)
    (hΔ : ∀ φ : Torus3D L ⊕ Mix L k → ℂ, (∀ i, ‖φ i‖ ≤ 1) →
      vecNorm (dlt κ r r' sh t V (1 - q) φ) ≤ Y * Real.sqrt ((L : ℝ) ^ 3)) :
    let K := Kk r.a (obsN κ r t)
    let B := Bk r.a (obsB κ r sh t)
    let T := (q : ℂ) • (1 - ((1 - q : ℝ) : ℂ) • (K * Matrix.diagonal V))⁻¹
    Diffu.SemiLe L ((q : ℂ) • Kk r'.a (obsN κ r' t) - T * K) Y ∧
    Diffu.SemiLe L ((q : ℂ) • Bk r'.a (obsB κ r' sh t) - T * B) Y ∧
    Diffu.SemiLe L ((q : ℂ) • Bk r'.a (obsB κ r' sh t) - T * B)ᵀ Y ∧
    Diffu.SemiLe L ((q : ℂ) • obsC κ r' sh t -
      ((q : ℂ) • obsC κ r sh t + ((1 - q : ℝ) : ℂ) • (Bᵀ * Matrix.diagonal V * T * B))) Y := by
  intro K B T
  set w : ℂ := ((1 - q : ℝ) : ℂ) with hw
  set R := 1 - w • (K * Matrix.diagonal V) with hR
  have hKT : Kᵀ = K := by
    ext x y
    rw [Matrix.transpose_apply]
    simp only [K, Kk, obsN]; rw [hsym y x]; ring
  have helim1 : ∀ f : Torus3D L → ℂ, (∀ j, ‖f j‖ ≤ 1) → ∀ i, ‖(Sum.elim f 0 : Torus3D L ⊕ Mix L k → ℂ) i‖ ≤ 1 :=
    fun f hf i => by rcases i with x | m <;> simp [hf]
  have helim2 : ∀ f : Mix L k → ℂ, (∀ j, ‖f j‖ ≤ 1) → ∀ i, ‖(Sum.elim 0 f : Torus3D L ⊕ Mix L k → ℂ) i‖ ≤ 1 :=
    fun f hf i => by rcases i with x | m <;> simp [hf]
  -- the solution
  have hs1 : ∀ f : Torus3D L → ℂ, solS K V (1 - q) (srcG r.a (obsN κ r t) (obsB κ r sh t) (Sum.elim f 0)) = R⁻¹ *ᵥ (K *ᵥ f) :=
    fun f => by
      unfold solS srcG
      simp only [Sum.elim_inl, Sum.elim_inr]
      have : (fun _ : Mix L k => (0 : Mix L k → ℂ) ‹_›) = 0 := rfl
      rw [this, Matrix.mulVec_zero, add_zero]
  have hs2 : ∀ f : Mix L k → ℂ, solS K V (1 - q) (srcG r.a (obsN κ r t) (obsB κ r sh t) (Sum.elim 0 f)) = R⁻¹ *ᵥ (B *ᵥ f) :=
    fun f => by
      unfold solS srcG
      simp only [Sum.elim_inl, Sum.elim_inr]
      have : (fun _ : Torus3D L => (0 : Torus3D L → ℂ) ‹_›) = 0 := rfl
      rw [this, Matrix.mulVec_zero, zero_add]
  have hdiag : ∀ s : Torus3D L → ℂ, (fun x => ((1 - q : ℝ) : ℂ) * V x * s x) = w • (Matrix.diagonal V *ᵥ s) := fun s => by
    funext x; rw [Pi.smul_apply, Matrix.mulVec_diagonal, smul_eq_mul, mul_assoc]
  refine ⟨semiLe_of (ia := Sum.inl) Sum.inl_injective hq0 hq1 hY hΔ fun f hf => ⟨Sum.elim f 0, helim1 f hf, fun x => ?_⟩,
    semiLe_of (ia := Sum.inl) Sum.inl_injective hq0 hq1 hY hΔ fun f hf => ⟨Sum.elim 0 f, helim2 f hf, fun x => ?_⟩,
    semiLe_of (ia := Sum.inr) Sum.inr_injective hq0 hq1 hY hΔ fun f hf => ⟨Sum.elim f 0, helim1 f hf, fun m => ?_⟩,
    semiLe_of (ia := Sum.inr) Sum.inr_injective hq0 hq1 hY hΔ fun f hf => ⟨Sum.elim 0 f, helim2 f hf, fun m => ?_⟩⟩
  · unfold dlt
    rw [Pi.sub_apply, endV_inl h']
    change _ = (q : ℂ) * (_ - solS K V (1 - q) _ x)
    rw [hs1]
    simp only [Sum.elim_inl, Sum.elim_inr]
    have e0 : (Bk r'.a (obsB κ r' sh t) *ᵥ fun m => (0 : Mix L k → ℂ) m) x = 0 := congrFun (Matrix.mulVec_zero _) x
    rw [e0, add_zero, Matrix.sub_mulVec, Pi.sub_apply, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul]
    simp only [T, Matrix.smul_mul, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, ← Matrix.mulVec_mulVec]
    ring
  · unfold dlt
    rw [Pi.sub_apply, endV_inl h']
    change _ = (q : ℂ) * (_ - solS K V (1 - q) _ x)
    rw [hs2]
    simp only [Sum.elim_inl, Sum.elim_inr]
    have e0 : (Kk r'.a (obsN κ r' t) *ᵥ fun m => (0 : Torus3D L → ℂ) m) x = 0 := congrFun (Matrix.mulVec_zero _) x
    rw [e0, zero_add, Matrix.sub_mulVec, Pi.sub_apply, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul]
    simp only [T, Matrix.smul_mul, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, ← Matrix.mulVec_mulVec]
    ring
  · -- the transposed block
    have hRT : (R⁻¹)ᵀ = 1 + w • (Matrix.diagonal V * R⁻¹ * K) := by
      have h1 : Rᵀ = 1 - w • (Matrix.diagonal V * K) := by
        rw [hR, Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_smul, Matrix.transpose_mul, hKT,
          Matrix.diagonal_transpose]
      rw [Matrix.transpose_nonsing_inv]
      refine Matrix.inv_eq_right_inv ?_
      have h2 : R * R⁻¹ = 1 := Matrix.mul_nonsing_inv _ hdet
      have h3 : w • (K * Matrix.diagonal V * R⁻¹) = R⁻¹ - 1 := by
        have : R * R⁻¹ = R⁻¹ - w • (K * Matrix.diagonal V * R⁻¹) := by
          conv_lhs => rw [hR]
          rw [Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul]
        rw [h2] at this
        rw [this]; abel
      rw [h1, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_add, Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul]
      have h4 : w • (Matrix.diagonal V * K * (Matrix.diagonal V * R⁻¹ * K)) =
          Matrix.diagonal V * R⁻¹ * K - Matrix.diagonal V * K := by
        have : w • (Matrix.diagonal V * K * (Matrix.diagonal V * R⁻¹ * K)) =
            Matrix.diagonal V * (w • (K * Matrix.diagonal V * R⁻¹)) * K := by
          simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
        rw [this, h3, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one]
      rw [h4, smul_sub]
      abel
    have hTT : Tᵀ = (q : ℂ) • (1 + w • (Matrix.diagonal V * R⁻¹ * K)) := by
      rw [← hRT]; exact Matrix.transpose_smul _ _
    unfold dlt
    rw [Pi.sub_apply, endV_inr h']
    change _ = (q : ℂ) * (_ - ((Bᵀ *ᵥ _) m + (Bᵀ *ᵥ fun x => ((1 - q : ℝ) : ℂ) * V x * solS K V (1 - q) _ x) m +
      (obsC κ r sh t *ᵥ _) m))
    rw [hs1, hdiag]
    simp only [Sum.elim_inl, Sum.elim_inr]
    have e0 : ∀ M : Matrix (Mix L k) (Mix L k) ℂ, (M *ᵥ fun m => (0 : Mix L k → ℂ) m) m = 0 :=
      fun M => congrFun (Matrix.mulVec_zero _) m
    rw [e0, e0, add_zero, add_zero, Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_mul, Matrix.sub_mulVec,
      Pi.sub_apply, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul]
    simp only [hTT, Matrix.mul_smul, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul,
      Matrix.mul_add, Matrix.mul_one, Matrix.add_mulVec, Pi.add_apply, Matrix.mulVec_smul, ← Matrix.mulVec_mulVec]
    ring
  · unfold dlt
    rw [Pi.sub_apply, endV_inr h']
    change _ = (q : ℂ) * (_ - ((Bᵀ *ᵥ _) m + (Bᵀ *ᵥ fun x => ((1 - q : ℝ) : ℂ) * V x * solS K V (1 - q) _ x) m +
      (obsC κ r sh t *ᵥ _) m))
    rw [hs2, hdiag]
    simp only [Sum.elim_inl, Sum.elim_inr]
    have e0 : ∀ M : Matrix (Mix L k) (Torus3D L) ℂ, (M *ᵥ fun m => (0 : Torus3D L → ℂ) m) m = 0 :=
      fun M => congrFun (Matrix.mulVec_zero _) m
    rw [e0, e0, zero_add, zero_add, Matrix.sub_mulVec, Pi.sub_apply, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul]
    simp only [T, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, Matrix.add_mulVec,
      Pi.add_apply, Matrix.mulVec_smul, ← Matrix.mulVec_mulVec]
    ring

/-! ## The errors of the interface -/

lemma toC_F (r : Diffu.StageRec L) (t : ℝ) : Diffu.toC (r.F t) = Kk r.a (obsN (starRingEnd ℂ) r t) := by
  ext x y
  change ((r.F t x y : ℝ) : ℂ) = _
  unfold Diffu.StageRec.F Kk obsN
  rw [Complex.mul_conj']; push_cast; ring

lemma toC_B (r : Diffu.StageRec L) (sh : Fin k → Diffu.Shape) (t : ℝ) :
    Diffu.toC (r.B sh t) = Bk r.a (obsB (starRingEnd ℂ) r sh t) := by
  ext x m
  change ((r.B sh t x m : ℝ) : ℂ) = _
  unfold Diffu.StageRec.B Bk obsB
  rw [Complex.mul_conj']; push_cast; ring

lemma toC_C (r : Diffu.StageRec L) (sh : Fin k → Diffu.Shape) (t : ℝ) :
    Diffu.toC (r.C sh t) = obsC (starRingEnd ℂ) r sh t := by
  ext m m'
  change ((r.C sh t m m' : ℝ) : ℂ) = _
  unfold Diffu.StageRec.C obsC
  rw [Complex.mul_conj']; push_cast; ring

lemma K_eq (r : Diffu.StageRec L) (t : ℝ) : r.K t = Kk r.a (obsN (RingHom.id ℂ) r t) := by
  ext x y
  unfold Diffu.StageRec.K Kk obsN
  rw [RingHom.id_apply]; ring

lemma B'_eq (r : Diffu.StageRec L) (sh : Fin k → Diffu.Shape) (t : ℝ) :
    r.B' sh t = Bk r.a (obsB (RingHom.id ℂ) r sh t) := by
  ext x m
  unfold Diffu.StageRec.B' Bk obsB
  rw [RingHom.id_apply]; ring

lemma C'_eq (r : Diffu.StageRec L) (sh : Fin k → Diffu.Shape) (t : ℝ) : r.C' sh t = obsC (RingHom.id ℂ) r sh t := by
  ext m m'
  unfold Diffu.StageRec.C' obsC
  rw [RingHom.id_apply]; ring

lemma obsN_scale (κ : ℂ →+* ℂ) (r : Diffu.StageRec L) (a : Torus3D L → ℝ) (q t : ℝ) :
    Kk a (obsN κ r (q * t)) = (q : ℂ) • Kk a (obsN κ r t) := by
  ext x y; simp only [Kk, obsN, Matrix.smul_apply, smul_eq_mul]; push_cast; ring

lemma obsB_scale (κ : ℂ →+* ℂ) (r : Diffu.StageRec L) (sh : Fin k → Diffu.Shape) (a : Torus3D L → ℝ) (q t : ℝ) :
    Bk a (obsB κ r sh (q * t)) = (q : ℂ) • Bk a (obsB κ r sh t) := by
  ext x y; simp only [Bk, obsB, Matrix.smul_apply, smul_eq_mul]; push_cast; ring

lemma obsC_scale (κ : ℂ →+* ℂ) (r : Diffu.StageRec L) (sh : Fin k → Diffu.Shape) (q t : ℝ) :
    obsC κ r sh (q * t) = (q : ℂ) • obsC κ r sh t := by
  ext x y; simp only [obsC, Matrix.smul_apply, smul_eq_mul]; push_cast; ring

section ToC

variable {α β γ : Type*}

lemma toC_sub (M N : Matrix α β ℝ) : Diffu.toC (M - N) = Diffu.toC M - Diffu.toC N := by
  ext; simp [Diffu.toC]
lemma toC_add (M N : Matrix α β ℝ) : Diffu.toC (M + N) = Diffu.toC M + Diffu.toC N := by
  ext; simp [Diffu.toC]
lemma toC_smul (q : ℝ) (M : Matrix α β ℝ) : Diffu.toC (q • M) = (q : ℂ) • Diffu.toC M := by
  ext; simp [Diffu.toC]
lemma toC_transpose (M : Matrix α β ℝ) : Diffu.toC Mᵀ = (Diffu.toC M)ᵀ := rfl
lemma toC_mul [Fintype β] (M : Matrix α β ℝ) (N : Matrix β γ ℝ) : Diffu.toC (M * N) = Diffu.toC M * Diffu.toC N := by
  ext; simp [Diffu.toC, Matrix.mul_apply]
lemma toC_one [DecidableEq α] : Diffu.toC (1 : Matrix α α ℝ) = 1 := by
  ext i j; by_cases h : i = j <;> simp [Diffu.toC, Matrix.one_apply, h]

lemma toC_det [Fintype α] [DecidableEq α] (M : Matrix α α ℝ) : (Diffu.toC M).det = (M.det : ℂ) :=
  (RingHom.map_det Complex.ofRealHom M).symm

lemma toC_inv [Fintype α] [DecidableEq α] {M : Matrix α α ℝ} (h : IsUnit (Diffu.toC M).det) :
    Diffu.toC M⁻¹ = (Diffu.toC M)⁻¹ := by
  have h1 : IsUnit M.det := by
    rw [toC_det, isUnit_iff_ne_zero, Complex.ofReal_ne_zero] at h
    exact isUnit_iff_ne_zero.2 h
  symm
  refine Matrix.inv_eq_right_inv ?_
  rw [← toC_mul, Matrix.mul_nonsing_inv _ h1, toC_one]

end ToC

lemma sweepT_symm {q : ℝ} {F : Matrix (Torus3D L) (Torus3D L) ℝ} (hF : Fᵀ = F) (h : IsUnit (1 - (1 - q) • F).det) :
    (Diffu.sweepT q F * F)ᵀ = Diffu.sweepT q F * F := by
  unfold Diffu.sweepT
  set R := 1 - (1 - q) • F with hR
  have h1 : Rᵀ = R := by rw [hR, Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_smul, hF]
  have h2 : F * R = R * F := by
    rw [hR, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_smul, Matrix.smul_mul]
  have h3 : F * R⁻¹ = R⁻¹ * F := by
    calc F * R⁻¹ = R⁻¹ * R * (F * R⁻¹) := by rw [Matrix.nonsing_inv_mul _ h, Matrix.one_mul]
      _ = R⁻¹ * (R * F) * R⁻¹ := by simp only [Matrix.mul_assoc]
      _ = R⁻¹ * F * (R * R⁻¹) := by rw [← h2]; simp only [Matrix.mul_assoc]
      _ = _ := by rw [Matrix.mul_nonsing_inv _ h, Matrix.mul_one]
  rw [Matrix.transpose_mul, Matrix.transpose_smul, Matrix.transpose_nonsing_inv, h1, hF, Matrix.mul_smul, h3,
    Matrix.smul_mul]

/-- **The errors of the interface from the images of the tests**, for both squares. -/
theorem stageErrV_of_ends (h0 : Padded r) (h' : Padded r') {V : Torus3D L → ℂ} {q Y : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hY : 0 ≤ Y)
    (hdet1 : IsUnit (1 - ((1 - q : ℝ) : ℂ) • (Kk r.a (obsN (starRingEnd ℂ) r t) * Matrix.diagonal fun _ => 1)).det)
    (hdet2 : IsUnit (1 - ((1 - q : ℝ) : ℂ) • (Kk r.a (obsN (RingHom.id ℂ) r t) * Matrix.diagonal V)).det)
    (h1 : ∀ φ : Torus3D L ⊕ Mix L k → ℂ, (∀ i, ‖φ i‖ ≤ 1) →
      vecNorm (dlt (starRingEnd ℂ) r r' sh t (fun _ => 1) (1 - q) φ) ≤ Y * Real.sqrt ((L : ℝ) ^ 3))
    (h2 : ∀ φ : Torus3D L ⊕ Mix L k → ℂ, (∀ i, ‖φ i‖ ≤ 1) →
      vecNorm (dlt (RingHom.id ℂ) r r' sh t V (1 - q) φ) ≤ Y * Real.sqrt ((L : ℝ) ^ 3)) :
    StageErrV q t r r' sh V Y := by
  obtain ⟨a1, a2, a3, a4⟩ := blocks_semiLe h' hq0 hq1 hY h0.symm hdet1 h1
  obtain ⟨-, b2, b3, b4⟩ := blocks_semiLe h' hq0 hq1 hY h0.symm hdet2 h2
  have hone : (Matrix.diagonal fun _ : Torus3D L => (1 : ℂ)) = 1 := Matrix.diagonal_one
  have hR : Diffu.toC (1 - (1 - q) • r.F t) =
      1 - ((1 - q : ℝ) : ℂ) • (Kk r.a (obsN (starRingEnd ℂ) r t) * Matrix.diagonal fun _ => 1) := by
    rw [toC_sub, toC_one, toC_smul, toC_F, hone, Matrix.mul_one]
  have hT : Diffu.toC (Diffu.sweepT q (r.F t)) = (q : ℂ) • (1 - ((1 - q : ℝ) : ℂ) •
      (Kk r.a (obsN (starRingEnd ℂ) r t) * Matrix.diagonal fun _ => 1))⁻¹ := by
    unfold Diffu.sweepT
    rw [toC_smul, toC_inv (by rw [hR]; exact hdet1), hR]
  have hFs : ∀ (r : Diffu.StageRec L), (∀ x y, r.g x y = r.g y x) → ∀ s, (r.F s)ᵀ = r.F s := fun r hr s => by
    ext x y; rw [Matrix.transpose_apply]; unfold Diffu.StageRec.F; rw [hr y x]; ring
  have hdR : IsUnit (1 - (1 - q) • r.F t).det := by
    have h3 := hdet1
    rw [← hR, toC_det, isUnit_iff_ne_zero, Complex.ofReal_ne_zero] at h3
    exact isUnit_iff_ne_zero.2 h3
  have eF : Diffu.SemiLe L (Diffu.toC (r'.F (q * t) - Diffu.sweepT q (r.F t) * r.F t)) Y := by
    rw [toC_sub, toC_mul, hT, toC_F, toC_F, obsN_scale]; exact a1
  have eB : Diffu.toC (r'.B sh (q * t) - Diffu.sweepT q (r.F t) * r.B sh t) = (q : ℂ) • Bk r'.a (obsB (starRingEnd ℂ) r' sh t) -
      (q : ℂ) • (1 - ((1 - q : ℝ) : ℂ) • (Kk r.a (obsN (starRingEnd ℂ) r t) * Matrix.diagonal fun _ => 1))⁻¹ *
        Bk r.a (obsB (starRingEnd ℂ) r sh t) := by
    rw [toC_sub, toC_mul, hT, toC_B, toC_B, obsB_scale]
  refine ⟨eF, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Matrix.transpose_sub, sweepT_symm (hFs r h0.symm t) hdR, hFs r' h'.symm]; exact eF
  · rw [eB]; exact a2
  · rw [toC_transpose, eB]; exact a3
  · rw [toC_sub, toC_add, toC_smul, toC_smul, toC_mul, toC_mul, toC_transpose, hT, toC_B, toC_C, toC_C, obsC_scale]
    rw [hone] at a4 ⊢
    simp only [Matrix.mul_one] at a4 ⊢
    exact a4
  · rw [B'_eq, B'_eq, K_eq, obsB_scale]; exact b2
  · rw [B'_eq, B'_eq, K_eq, obsB_scale]; exact b3
  · rw [B'_eq, C'_eq, C'_eq, K_eq, obsC_scale]; exact b4

end

end Anderson3D.AugSweep
