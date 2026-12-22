import Anderson3D.DiffuCollDef
import Anderson3D.BdryPath

set_option linter.unusedSectionVars false

/-!
# Diffusion, analytic part: path matrices

For the final active set `D` of a run let `J_r` be the set of sites from which every directed path of length `r` meets `D`.
`RunData.pathA r`, `RunData.pathB r` are real local matrices with `1_{J_r} = A_r + B_r (H - E)`, `H` the true operator on the
torus, and the columns of `A_r` are carried by `D`. This is the identity before (25) of 09/05.
-/

namespace Anderson3D.Diffu

open MeasureTheory Set Filter Topology ProbabilityTheory Anderson3D AndersonTools Anderson3D.Operator TrialUpdates
open Anderson3D.TraceBridge Anderson3D.Bdry AndersonTools.Traces
open scoped BigOperators ComplexConjugate Matrix ENNReal

noncomputable section

/-! ### Deterministic part -/

section

variable {L : ℕ} [NeZero L] {A : Finset (Torus3D L)} {d : Torus3D L → ℂ}

/-- The directed steps on the lattice. -/
def dst : Fin 6 → Site3D
  | 0 => ![1, 0, 0]
  | 1 => ![2, 0, 0]
  | 2 => ![1, 1, 0]
  | 3 => ![1, -1, 0]
  | 4 => ![1, 0, 1]
  | 5 => ![1, 0, -1]

lemma proj_dst (s : Fin 6) : projTorus L (dst s) = torusDirectedStep L s := by
  funext i; fin_cases s <;> fin_cases i <;> simp [projTorus, dst, torusDirectedStep]

/-- Displacements of paths of length at most `k`. -/
def rch : ℕ → Finset Site3D
  | 0 => {0}
  | k + 1 => rch k ∪ Finset.univ.biUnion fun s : Fin 6 => (rch k).image fun w => dst s + w

lemma zero_mem_rch : ∀ k, (0 : Site3D) ∈ rch k
  | 0 => Finset.mem_singleton_self _
  | k + 1 => Finset.mem_union_left _ (zero_mem_rch k)

lemma step_mem_rch {k : ℕ} (s : Fin 6) {w : Site3D} (hw : w ∈ rch k) : dst s + w ∈ rch (k + 1) :=
  Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨s, Finset.mem_univ _, Finset.mem_image_of_mem _ hw⟩)

lemma near_step {k : ℕ} {i p : Torus3D L} (s : Fin 6) (h : Near L (rch k) (i + torusDirectedStep L s) p) : Near L (rch (k + 1)) i p := by
  obtain ⟨w, hw, e⟩ := h
  exact ⟨_, step_mem_rch s hw, by rw [e, projTorus_add', proj_dst, add_assoc]⟩

lemma near_self (k : ℕ) (i : Torus3D L) : Near L (rch k) i i := ⟨0, zero_mem_rch k, by rw [projTorus_zero', add_zero]⟩

lemma co_near {p : Torus3D L} : ∀ (k : ℕ) (i : Torus3D L), co A d k i p ≠ 0 → Near L (rch k) i p
  | 0, i, h => by
    simp only [co] at h
    split_ifs at h with h1
    · rw [h1.2]; exact near_self 0 i
    · exact absurd rfl h
  | k + 1, i, h => by
    simp only [co] at h
    split_ifs at h with h1 h2
    · rw [h2]; exact near_self _ i
    · exact absurd rfl h
    · by_contra hc
      have key : ∀ s : Fin 6, co A d k (i + torusDirectedStep L s) p = 0 := fun s => by
        by_contra hs; exact hc (near_step s (co_near k _ hs))
      exact h (by simp only [key]; ring)

lemma so_near {p : Torus3D L} : ∀ (k : ℕ) (i : Torus3D L), so A d p k i ≠ 0 → Near L (rch k) i p
  | 0, i, h => absurd rfl h
  | k + 1, i, h => by
    simp only [so] at h
    split_ifs at h with h1 h2
    · exact absurd rfl h
    · rw [← h2]; exact near_step 0 (near_self k _)
    · by_contra hc
      have key : ∀ s : Fin 6, so A d p k (i + torusDirectedStep L s) = 0 := fun s => by
        by_contra hs; exact hc (near_step s (so_near k _ hs))
      exact h (by simp only [key]; ring)

lemma six_le {a b c e f g : ℂ} {d0 : ℂ} {K Λ : ℝ} (hd : ‖d0‖ ≤ Λ) (ha : ‖a‖ ≤ K) (hb : ‖b‖ ≤ K) (hc : ‖c‖ ≤ K) (he : ‖e‖ ≤ K) (hf : ‖f‖ ≤ K) (hg : ‖g‖ ≤ K) :
    ‖d0 * a - (b + c + e + f + g)‖ ≤ (Λ + 5) * K := by
  have h1 : ‖d0 * a‖ ≤ Λ * K := by rw [norm_mul]; exact mul_le_mul hd ha (norm_nonneg _) ((norm_nonneg _).trans hd)
  have h2 : ‖b + c + e + f + g‖ ≤ 5 * K := by
    refine (norm_add_le _ _).trans ?_
    have := norm_add_le (b + c + e) f
    have := norm_add_le (b + c) e
    have := norm_add_le b c
    linarith
  exact (norm_sub_le _ _).trans (by linarith)

lemma co_le {Λ : ℝ} (hΛ : 0 ≤ Λ) (hd : ∀ x, ‖d x‖ ≤ Λ) (p : Torus3D L) : ∀ (k : ℕ) (i : Torus3D L), ‖co A d k i p‖ ≤ (Λ + 6) ^ k
  | 0, i => by simp only [co]; split_ifs <;> simp
  | k + 1, i => by
    have h1 : (1 : ℝ) ≤ (Λ + 6) ^ (k + 1) := one_le_pow₀ (by linarith)
    have h0 : (0 : ℝ) ≤ (Λ + 6) ^ k := by positivity
    simp only [co]
    split_ifs
    · simpa using h1
    · simpa using h1.trans' zero_le_one
    · refine (six_le (hd _) (co_le hΛ hd p k _) (co_le hΛ hd p k _) (co_le hΛ hd p k _) (co_le hΛ hd p k _) (co_le hΛ hd p k _) (co_le hΛ hd p k _)).trans ?_
      rw [pow_succ]; nlinarith

lemma so_le {Λ : ℝ} (hΛ : 0 ≤ Λ) (hd : ∀ x, ‖d x‖ ≤ Λ) (p : Torus3D L) : ∀ (k : ℕ) (i : Torus3D L), ‖so A d p k i‖ ≤ (Λ + 6) ^ k
  | 0, i => by simp [so]
  | k + 1, i => by
    have h1 : (1 : ℝ) ≤ (Λ + 6) ^ k := one_le_pow₀ (by linarith)
    have h2 := six_le (hd (i + torusDirectedStep L 0)) (so_le hΛ hd p k (i + torusDirectedStep L 0)) (so_le hΛ hd p k (i + torusDirectedStep L 1))
      (so_le hΛ hd p k (i + torusDirectedStep L 2)) (so_le hΛ hd p k (i + torusDirectedStep L 3)) (so_le hΛ hd p k (i + torusDirectedStep L 4)) (so_le hΛ hd p k (i + torusDirectedStep L 5))
    have h3 : (Λ + 6) ^ (k + 1) = (Λ + 5) * (Λ + 6) ^ k + (Λ + 6) ^ k := by ring
    simp only [so]
    split_ifs
    · rw [norm_zero]; positivity
    · refine (norm_sub_le _ _).trans ?_
      rw [norm_one, h3]; linarith
    · rw [sub_zero, h3]; linarith

lemma co_im (hd : ∀ x, (d x).im = 0) (p : Torus3D L) : ∀ (k : ℕ) (i : Torus3D L), (co A d k i p).im = 0
  | 0, i => by simp only [co]; split_ifs <;> simp
  | k + 1, i => by
    simp only [co]
    split_ifs
    · simp
    · simp
    · simp only [Complex.sub_im, Complex.add_im, Complex.mul_im, hd, co_im hd p k]; ring

lemma so_im (hd : ∀ x, (d x).im = 0) (p : Torus3D L) : ∀ (k : ℕ) (i : Torus3D L), (so A d p k i).im = 0
  | 0, i => by simp [so]
  | k + 1, i => by
    simp only [so]
    split_ifs
    · simp
    · simp only [Complex.sub_im, Complex.add_im, Complex.mul_im, hd, so_im hd p k, Complex.one_im]; ring
    · simp only [Complex.sub_im, Complex.add_im, Complex.mul_im, hd, so_im hd p k, Complex.zero_im]; ring

lemma mem_good_zero {i : Torus3D L} : i ∈ torusGoodSet L A 0 ↔ i ∈ A := by unfold torusGoodSet; rw [goodSet_zero]

lemma mem_good_succ {k : ℕ} {i : Torus3D L} : i ∈ torusGoodSet L A (k + 1) ↔ i ∈ A ∨ ∀ s, i + torusDirectedStep L s ∈ torusGoodSet L A k := by
  unfold torusGoodSet
  rw [mem_goodSet_iff]
  simp only [mem_goodSet_iff _ A k]
  exact Iff.rfl

lemma good_of_mem {k : ℕ} {i : Torus3D L} (h : i ∈ A) : i ∈ torusGoodSet L A k := by
  cases k with
  | zero => exact mem_good_zero.2 h
  | succ k => exact mem_good_succ.2 (Or.inl h)

lemma good_mono {k : ℕ} : ∀ {i : Torus3D L}, i ∈ torusGoodSet L A k → i ∈ torusGoodSet L A (k + 1) := by
  induction k with
  | zero => exact fun h => good_of_mem (mem_good_zero.1 h)
  | succ k ih =>
    intro i h
    rcases mem_good_succ.1 h with h | h
    · exact good_of_mem h
    · exact mem_good_succ.2 (Or.inr fun s => ih (h s))

lemma co_of_mem {k : ℕ} {i : Torus3D L} (h : i ∈ A) (p : Torus3D L) : co A d k i p = if p = i then 1 else 0 := by
  cases k <;> simp [co, h]

lemma co_step {i : Torus3D L} (hi : i ∉ A) (k : ℕ) (p : Torus3D L) : co A d (k + 1) i p =
    d (i + torusDirectedStep L 0) * co A d k (i + torusDirectedStep L 0) p -
      (co A d k (i + torusDirectedStep L 1) p + co A d k (i + torusDirectedStep L 2) p + co A d k (i + torusDirectedStep L 3) p +
        co A d k (i + torusDirectedStep L 4) p + co A d k (i + torusDirectedStep L 5) p) := by
  rw [co, ite_eq_right hi]

lemma so_step {i : Torus3D L} (hi : i ∉ A) (k : ℕ) (p : Torus3D L) : so A d p (k + 1) i =
    d (i + torusDirectedStep L 0) * so A d p k (i + torusDirectedStep L 0) -
      (so A d p k (i + torusDirectedStep L 1) + so A d p k (i + torusDirectedStep L 2) + so A d p k (i + torusDirectedStep L 3) +
        so A d p k (i + torusDirectedStep L 4) + so A d p k (i + torusDirectedStep L 5)) - (if i + torusDirectedStep L 0 = p then 1 else 0) := by
  rw [so, ite_eq_right hi]

lemma co_succ (p : Torus3D L) : ∀ (k : ℕ) (i : Torus3D L), i ∈ torusGoodSet L A k → co A d (k + 1) i p = co A d k i p
  | 0, i, h => by rw [co_of_mem (mem_good_zero.1 h), co_of_mem (mem_good_zero.1 h)]
  | k + 1, i, h => by
    by_cases hi : i ∈ A
    · rw [co_of_mem hi, co_of_mem hi]
    · have hs := fun s => co_succ p k (i + torusDirectedStep L s) ((mem_good_succ.1 h).resolve_left hi s)
      rw [co_step hi, co_step hi]
      simp only [hs]

lemma co_stable (p : Torus3D L) {k l : ℕ} (hkl : k ≤ l) {i : Torus3D L} (h : i ∈ torusGoodSet L A k) : co A d l i p = co A d k i p ∧ i ∈ torusGoodSet L A l := by
  induction hkl with
  | refl => exact ⟨rfl, h⟩
  | step _ ih => exact ⟨(co_succ p _ _ ih.2).trans ih.1, good_mono ih.2⟩

/-- Path expansion for a general right side. -/
theorem path_gen {f h : Torus3D L → ℂ}
    (hf : ∀ i, f i = d (i + torusDirectedStep L 0) * f (i + torusDirectedStep L 0) -
      (f (i + torusDirectedStep L 1) + f (i + torusDirectedStep L 2) + f (i + torusDirectedStep L 3) +
        f (i + torusDirectedStep L 4) + f (i + torusDirectedStep L 5)) - h (i + torusDirectedStep L 0)) :
    ∀ (k : ℕ) (i : Torus3D L), i ∈ torusGoodSet L A k → f i = (∑ p, co A d k i p * f p) + ∑ p, so A d p k i * h p
  | 0, i, hi => by
    simp [co, so, mem_good_zero.1 hi]
  | k + 1, i, hi => by
    by_cases hiA : i ∈ A
    · simp [co, so, hiA]
    · have hs := fun s => path_gen hf k (i + torusDirectedStep L s) ((mem_good_succ.1 hi).resolve_left hiA s)
      have e1 : ∑ p, co A d (k + 1) i p * f p =
          d (i + torusDirectedStep L 0) * (∑ p, co A d k (i + torusDirectedStep L 0) p * f p) -
          ((∑ p, co A d k (i + torusDirectedStep L 1) p * f p) + (∑ p, co A d k (i + torusDirectedStep L 2) p * f p) +
            (∑ p, co A d k (i + torusDirectedStep L 3) p * f p) + (∑ p, co A d k (i + torusDirectedStep L 4) p * f p) +
            (∑ p, co A d k (i + torusDirectedStep L 5) p * f p)) := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
          ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun p _ => ?_
        simp only [co, hiA, ↓reduceIte]; ring
      have e2 : ∑ p, so A d p (k + 1) i * h p =
          d (i + torusDirectedStep L 0) * (∑ p, so A d p k (i + torusDirectedStep L 0) * h p) -
          ((∑ p, so A d p k (i + torusDirectedStep L 1) * h p) + (∑ p, so A d p k (i + torusDirectedStep L 2) * h p) +
            (∑ p, so A d p k (i + torusDirectedStep L 3) * h p) + (∑ p, so A d p k (i + torusDirectedStep L 4) * h p) +
            (∑ p, so A d p k (i + torusDirectedStep L 5) * h p)) - h (i + torusDirectedStep L 0) := by
        have e3 : h (i + torusDirectedStep L 0) = ∑ p, (if i + torusDirectedStep L 0 = p then (1 : ℂ) else 0) * h p := by simp
        rw [e3, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
          ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun p _ => ?_
        simp only [so, hiA, ↓reduceIte]; ring
      rw [e1, e2, hf i, hs 0, hs 1, hs 2, hs 3, hs 4, hs 5]; ring

/-- The recurrence of a function `f` with `h = (H - z) f`. -/
lemma fun_eq (σ : ℝ) (η : Torus3D L → Bool) (z : ℂ) (f : Torus3D L → ℂ) (i : Torus3D L) :
    f i = dg σ η z (i + torusDirectedStep L 0) * f (i + torusDirectedStep L 0) -
      (f (i + torusDirectedStep L 1) + f (i + torusDirectedStep L 2) + f (i + torusDirectedStep L 3) +
        f (i + torusDirectedStep L 4) + f (i + torusDirectedStep L 5)) -
      ((torusHam3DOf L σ η - z • (1 : Matrix (Torus3D L) (Torus3D L) ℂ)) *ᵥ f) (i + torusDirectedStep L 0) := by
  set j := i + torusDirectedStep L 0 with hj
  have hη : signVal (extendTorus L η (torusRep L j)) = signVal (η j) := congrArg signVal (congrFun (restrictTorus_extendTorus L η) j)
  have e : ((torusHam3DOf L σ η - z • (1 : Matrix (Torus3D L) (Torus3D L) ℂ)) *ᵥ f) j = -(∑ k : Fin 6, f (j - torusStep L k)) + dg σ η z j * f j := by
    rw [torusHam3DOf_eq_torusHam3D, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, torusHam3D_mulVec, hη]
    unfold dg; push_cast; ring
  rw [e, hj, step_shift_sum f i]; ring

open Classical in
/-- Path matrix. -/
def pA (A : Finset (Torus3D L)) (d : Torus3D L → ℂ) (r : ℕ) : Matrix (Torus3D L) (Torus3D L) ℂ :=
  fun x y => if x ∈ torusGoodSet L A r then co A d r x y else 0

open Classical in
/-- Coefficients of `H - E`. -/
def pB (A : Finset (Torus3D L)) (d : Torus3D L → ℂ) (r : ℕ) : Matrix (Torus3D L) (Torus3D L) ℂ :=
  fun x y => if x ∈ torusGoodSet L A r then so A d y r x else 0

open Classical in
theorem path_mat (σ : ℝ) (η : Torus3D L → Bool) (z : ℂ) (r : ℕ) :
    Matrix.diagonal (fun x => if x ∈ torusGoodSet L A r then (1 : ℂ) else 0) =
      pA A (dg σ η z) r + pB A (dg σ η z) r * (torusHam3DOf L σ η - z • (1 : Matrix (Torus3D L) (Torus3D L) ℂ)) := by
  ext x y
  rw [Matrix.add_apply, Matrix.mul_apply, Matrix.diagonal_apply]
  by_cases hx : x ∈ torusGoodSet L A r
  · have h := path_gen (A := A) (fun_eq σ η z (Pi.single y 1)) r x hx
    simp only [pA, pB, hx, ite_true]
    rw [show (if x = y then (1 : ℂ) else 0) = (Pi.single y (1 : ℂ) : Torus3D L → ℂ) x by rw [Pi.single_apply], h]
    congr 1
    · simp [Pi.single_apply]
    · simp
  · simp [pA, pB, hx]

end

/-! ### The matrices of a run -/

namespace RunData

variable {σ u v : ℝ} {R : RunData σ u v} {c C θ : ℝ} {e δ : ℕ → ℝ}

/-- `A_r`. -/
def pathA (R : RunData σ u v) (r : ℕ) : R.MatF := fun n ω E => pA (R.fin n ω E).D (dg σ (R.sgn n ω) (E : ℂ)) r

/-- `B_r`, the coefficient of `H - E`. -/
def pathB (R : RunData σ u v) (r : ℕ) : R.MatF := fun n ω E => pB (R.fin n ω E).D (dg σ (R.sgn n ω) (E : ℂ)) r

open Classical in
/-- Projection to the sites whose directed paths of length `r` meet the final active set. -/
def pathY (R : RunData σ u v) (r : ℕ) : R.MatF := fun n ω E =>
  Matrix.diagonal fun x => if x ∈ torusGoodSet (R.L n) (R.fin n ω E).D r then 1 else 0

/-- **`1_{J_r} = A_r + B_r (H - E)`.** -/
theorem pathY_eq (r n : ℕ) (ω : R.Ω) (E : ℝ) : R.pathY r n ω E = R.pathA r n ω E +
    R.pathB r n ω E * (torusHam3DOf (R.L n) σ (R.sgn n ω) - (E : ℂ) • (1 : Matrix (Torus3D (R.L n)) (Torus3D (R.L n)) ℂ)) := by
  unfold pathY pathA pathB; convert path_mat σ (R.sgn n ω) (E : ℂ) r

lemma dg_im (n : ℕ) (ω : R.Ω) (E : ℝ) (x : Torus3D (R.L n)) : (dg σ (R.sgn n ω) (E : ℂ) x).im = 0 := by simp [dg]

lemma dg_le {E : ℝ} (hE : E ∈ Ioo u v) (n : ℕ) (ω : R.Ω) (x : Torus3D (R.L n)) : ‖dg σ (R.sgn n ω) (E : ℂ) x‖ ≤ |σ| + (|u| + |v|) := by
  have h1 : |signVal (R.sgn n ω x)| = 1 := by unfold signVal; split_ifs <;> simp
  refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
  · rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, h1, mul_one]
  · rw [Complex.norm_real, Real.norm_eq_abs]
    refine abs_le.2 ⟨?_, ?_⟩
    · linarith [hE.1, neg_abs_le u, abs_nonneg v]
    · linarith [hE.2, le_abs_self v, abs_nonneg u]

lemma pathA_real (r n : ℕ) (ω : R.Ω) (E : ℝ) (x y : Torus3D (R.L n)) : (R.pathA r n ω E x y).im = 0 := by
  unfold pathA pA; split_ifs
  · exact co_im (dg_im n ω E) y r x
  · rfl

lemma pathB_real (r n : ℕ) (ω : R.Ω) (E : ℝ) (x y : Torus3D (R.L n)) : (R.pathB r n ω E x y).im = 0 := by
  unfold pathB pB; split_ifs
  · exact so_im (dg_im n ω E) y r x
  · rfl

lemma pathA_row (r n : ℕ) (ω : R.Ω) (E : ℝ) {x : Torus3D (R.L n)} (hx : x ∉ torusGoodSet (R.L n) (R.fin n ω E).D r) (y : Torus3D (R.L n)) : R.pathA r n ω E x y = 0 := by
  unfold pathA pA; exact ite_eq_right hx

lemma pathA_stable {r r' : ℕ} (hr : r ≤ r') (n : ℕ) (ω : R.Ω) (E : ℝ) {x : Torus3D (R.L n)} (hx : x ∈ torusGoodSet (R.L n) (R.fin n ω E).D r) (y : Torus3D (R.L n)) :
    R.pathA r' n ω E x y = R.pathA r n ω E x y := by
  obtain ⟨h1, h2⟩ := co_stable (d := dg σ (R.sgn n ω) (E : ℂ)) y hr hx
  unfold pathA pA; rw [ite_eq_left hx, ite_eq_left h2, h1]

lemma pathA_active (r n : ℕ) (ω : R.Ω) (E : ℝ) {x : Torus3D (R.L n)} (hx : x ∈ (R.fin n ω E).D) (y : Torus3D (R.L n)) :
    R.pathA r n ω E x y = if y = x then 1 else 0 := by
  unfold pathA pA; rw [ite_eq_left (good_of_mem hx), co_of_mem hx]

lemma good_active (r n : ℕ) (ω : R.Ω) (E : ℝ) {x : Torus3D (R.L n)} (hx : x ∈ (R.fin n ω E).D) : x ∈ torusGoodSet (R.L n) (R.fin n ω E).D r := good_of_mem hx

lemma pathA_act (r : ℕ) : R.ActC (R.pathA r) := Eventually.of_forall fun n z _ x y hy => by
  unfold pathA pA; split_ifs
  · by_contra h; exact hy (co_supp r x h).1
  · rfl

/-! ### Norms -/

lemma card_near {L : ℕ} (F : Finset Site3D) {f : Torus3D L → ℝ} [NeZero L] {K : ℝ} (hf : ∀ y, 0 ≤ f y) (hK : ∀ y, f y ≤ K) (g : Site3D → Torus3D L) (h : ∀ y, f y ≠ 0 → ∃ w ∈ F, y = g w) :
    ∑ y, f y ≤ F.card * K := by
  classical
  have h1 : ∑ y, f y = ∑ y ∈ F.image g, f y := (Finset.sum_subset (Finset.subset_univ _) fun y _ hy => by
    by_contra hc
    obtain ⟨w, hw, e⟩ := h y hc
    exact hy (e ▸ Finset.mem_image_of_mem _ hw)).symm
  have hK0 : 0 ≤ K := (hf 0).trans (hK 0)
  rw [h1]
  refine (Finset.sum_le_card_nsmul _ _ K fun y _ => hK y).trans ?_
  rw [nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_image_le) hK0

lemma op_near {L : ℕ} [NeZero L] (F : Finset Site3D) {M : Matrix (Torus3D L) (Torus3D L) ℂ} {K : ℝ} (hK : ∀ x y, ‖M x y‖ ≤ K) (h : ∀ x y, M x y ≠ 0 → Near L F x y) :
    Traces.OpNormLe M (F.card * K) ∧ Traces.OpNormLe Mᵀ (F.card * K) := by
  have hK0 : 0 ≤ F.card * K := mul_nonneg (Nat.cast_nonneg _) ((norm_nonneg _).trans (hK 0 0))
  have h1 : ∀ x, ∑ y, ‖M x y‖ ≤ F.card * K := fun x => card_near F (fun _ => norm_nonneg _) (hK x) (fun w => x + projTorus L w) fun y hy => h x y (norm_ne_zero_iff.1 hy)
  have h2 : ∀ y, ∑ x, ‖M x y‖ ≤ F.card * K := fun y => card_near F (fun _ => norm_nonneg _) (fun x => hK x y) (fun w => y - projTorus L w) fun x hx => by
    obtain ⟨w, hw, e⟩ := h x y (norm_ne_zero_iff.1 hx)
    exact ⟨w, hw, by rw [e, add_sub_cancel_right]⟩
  have e : √(F.card * K * (F.card * K)) = F.card * K := Real.sqrt_mul_self hK0
  exact ⟨e ▸ ResetGeom.opNormLe_of_row_col_sum M hK0 hK0 h1 h2, e ▸ ResetGeom.opNormLe_of_row_col_sum Mᵀ hK0 hK0 h2 h1⟩

/-- Bound of the norms of the path matrices. -/
def pathK (σ u v : ℝ) (r : ℕ) : ℝ := (rch r).card * (|σ| + (|u| + |v|) + 6) ^ r

theorem pathA_norm (r n : ℕ) (ω : R.Ω) {E : ℝ} (hE : E ∈ Ioo u v) :
    Traces.OpNormLe (R.pathA r n ω E) (pathK σ u v r) ∧ Traces.OpNormLe (R.pathA r n ω E)ᵀ (pathK σ u v r) := by
  have hΛ : 0 ≤ |σ| + (|u| + |v|) := by positivity
  refine op_near (rch r) (fun x y => ?_) fun x y h => ?_
  · unfold pathA pA; split_ifs
    · exact co_le hΛ (dg_le hE n ω) y r x
    · rw [norm_zero]; positivity
  · unfold pathA pA at h; split_ifs at h
    · exact co_near r x h
    · exact absurd rfl h

theorem pathB_norm (r n : ℕ) (ω : R.Ω) {E : ℝ} (hE : E ∈ Ioo u v) :
    Traces.OpNormLe (R.pathB r n ω E) (pathK σ u v r) ∧ Traces.OpNormLe (R.pathB r n ω E)ᵀ (pathK σ u v r) := by
  have hΛ : 0 ≤ |σ| + (|u| + |v|) := by positivity
  refine op_near (rch r) (fun x y => ?_) fun x y h => ?_
  · unfold pathB pB; split_ifs
    · exact so_le hΛ (dg_le hE n ω) y r x
    · rw [norm_zero]; positivity
  · unfold pathB pB at h; split_ifs at h
    · exact so_near r x h
    · exact absurd rfl h

/-! ### Locality -/

lemma proj_eq_ev (hB : R.Basic) (w w' : Site3D) : ∀ᶠ n in atTop, projTorus (R.L n) w = projTorus (R.L n) w' ↔ w = w' := by
  filter_upwards [canon_ev w (L_lim hB), canon_ev w' (L_lim hB)] with n h1 h2
  exact ⟨fun h => by rw [← show torusRep _ (projTorus _ w) = w from h1, h]; exact h2, fun h => by rw [h]⟩

lemma Loc.delta (hB : R.Basic) (w w' : Site3D) : R.Loc fun n _ _ x => if x + projTorus (R.L n) w = x + projTorus (R.L n) w' then 1 else 0 := by
  refine (Loc.const hB (if w = w' then 1 else 0)).congr ?_
  filter_upwards [proj_eq_ev hB w w'] with n hn z _ x
  simp only [add_right_inj, hn]

lemma Loc.dg (h : R.Ctx c C θ e δ) (hw : ∀ n, ∀ z ∈ R.S n, z.2 ∈ Ioo u v) : R.Loc fun n ω E x => Bdry.dg σ (R.sgn n ω) (E : ℂ) x := by
  have h1 : R.Loc fun _ _ E _ => ((max u (min E v) : ℝ) : ℂ) := by
    refine Loc.ofE h.bs (B := |u| + |v|) (Complex.measurable_ofReal.comp (measurable_const.max (measurable_id.min measurable_const))) fun E => ?_
    rw [Complex.norm_real, Real.norm_eq_abs]
    have a1 := neg_abs_le u; have a2 := le_abs_self u; have a3 := neg_abs_le v; have a4 := le_abs_self v
    have a5 := abs_nonneg u; have a6 := abs_nonneg v
    refine abs_le.2 ⟨(by linarith : -(|u| + |v|) ≤ u).trans (le_max_left _ _), max_le (by linarith) ((min_le_right _ _).trans (by linarith))⟩
  refine ((Loc.smul h.bs (Loc.V h) (σ : ℂ)).sub h.bs h1).congr (Eventually.of_forall fun n z hz x => ?_)
  have hE := hw n z hz
  rw [min_eq_left hE.2.le, max_eq_right hE.1.le, Bdry.dg]; push_cast; ring

/-- One step of the recursion. -/
lemma Loc.six (h : R.Ctx c C θ e δ) {d : ∀ n, R.Ω → ℝ → Torus3D (R.L n) → ℂ} (hd : R.Loc d) {f : Site3D → ∀ n, R.Ω → ℝ → Torus3D (R.L n) → ℂ} (hf : ∀ w, R.Loc (f w)) (w : Site3D) :
    R.Loc fun n ω E x => d n ω E (x + projTorus (R.L n) (dst 0)) * f (w - dst 0) n ω E (x + projTorus (R.L n) (dst 0)) -
      (f (w - dst 1) n ω E (x + projTorus (R.L n) (dst 1)) + f (w - dst 2) n ω E (x + projTorus (R.L n) (dst 2)) + f (w - dst 3) n ω E (x + projTorus (R.L n) (dst 3)) +
        f (w - dst 4) n ω E (x + projTorus (R.L n) (dst 4)) + f (w - dst 5) n ω E (x + projTorus (R.L n) (dst 5))) := by
  have hs := fun s => (hf (w - dst s)).shift h.pr (dst s)
  exact ((hd.shift h.pr (dst 0)).mul (hs 0)).sub h.bs ((((((hs 1).add (hs 2)).add (hs 3)).add (hs 4))).add (hs 5))

lemma step_arg {L : ℕ} [NeZero L] (x : Torus3D L) (w : Site3D) (s : Fin 6) : x + torusDirectedStep L s + projTorus L (w - dst s) = x + projTorus L w := by
  rw [← proj_dst, add_assoc, ← projTorus_add', add_sub_cancel]

lemma all_six {p : Fin 6 → Prop} : (∀ s, p s) ↔ p 0 ∧ p 1 ∧ p 2 ∧ p 3 ∧ p 4 ∧ p 5 :=
  ⟨fun h => ⟨h 0, h 1, h 2, h 3, h 4, h 5⟩, fun ⟨h0, h1, h2, h3, h4, h5⟩ s => by fin_cases s <;> assumption⟩

lemma Loc.co (h : R.Ctx c C θ e δ) (hw : ∀ n, ∀ z ∈ R.S n, z.2 ∈ Ioo u v) : ∀ (k : ℕ) (w : Site3D),
    R.Loc fun n ω E x => Bdry.co (R.fin n ω E).D (Bdry.dg σ (R.sgn n ω) (E : ℂ)) k x (x + projTorus (R.L n) w)
  | 0, w => by
    refine ((Loc.mask h).mul (Loc.delta h.bs w 0)).congr (Eventually.of_forall fun n z _ x => ?_)
    simp only [Bdry.co, projTorus_zero', add_zero]
    split_ifs <;> simp_all
  | k + 1, w => by
    refine (((Loc.mask h).mul (Loc.delta h.bs w 0)).add (((Loc.const h.bs 1).sub h.bs (Loc.mask h)).mul (Loc.six h (Loc.dg h hw) (Loc.co h hw k) w))).congr
      (Eventually.of_forall fun n z _ x => ?_)
    simp only [projTorus_zero', add_zero]
    by_cases hx : x ∈ (R.fin n z.1 z.2).D
    · rw [co_of_mem hx]; simp [hx]
    · rw [co_step hx, ite_eq_right hx, zero_mul, zero_add, sub_zero, one_mul]
      simp only [proj_dst, step_arg]

lemma Loc.so (h : R.Ctx c C θ e δ) (hw : ∀ n, ∀ z ∈ R.S n, z.2 ∈ Ioo u v) : ∀ (k : ℕ) (w : Site3D),
    R.Loc fun n ω E x => Bdry.so (R.fin n ω E).D (Bdry.dg σ (R.sgn n ω) (E : ℂ)) (x + projTorus (R.L n) w) k x
  | 0, w => Loc.const h.bs 0
  | k + 1, w => by
    refine (((Loc.const h.bs 1).sub h.bs (Loc.mask h)).mul ((Loc.six h (Loc.dg h hw) (Loc.so h hw k) w).sub h.bs (Loc.delta h.bs (dst 0) w))).congr
      (Eventually.of_forall fun n z _ x => ?_)
    by_cases hx : x ∈ (R.fin n z.1 z.2).D
    · rw [Bdry.so, ite_eq_left hx, ite_eq_left hx, sub_self, zero_mul]
    · rw [so_step hx, ite_eq_right hx, sub_zero, one_mul]
      simp only [proj_dst, step_arg]

open Classical in
lemma Loc.good (h : R.Ctx c C θ e δ) : ∀ k : ℕ, R.Loc fun n ω E x => if x ∈ torusGoodSet (R.L n) (R.fin n ω E).D k then 1 else 0
  | 0 => (Loc.mask h).congr (Eventually.of_forall fun n z _ x => by simp only [mem_good_zero])
  | k + 1 => by
    have hs := fun s => (Loc.good h k).shift h.pr (dst s)
    refine ((Loc.mask h).add (((Loc.const h.bs 1).sub h.bs (Loc.mask h)).mul ((((((hs 0).mul (hs 1)).mul (hs 2)).mul (hs 3)).mul (hs 4)).mul (hs 5)))).congr
      (Eventually.of_forall fun n z _ x => ?_)
    simp only [mem_good_succ, proj_dst, all_six]
    by_cases hx : x ∈ (R.fin n z.1 z.2).D
    · simp [hx]
    · simp only [hx, ite_false, false_or, zero_add, sub_zero, one_mul, ite_zero_mul_ite_zero, mul_one, and_assoc]

lemma locMat_of (hB : R.Basic) {V : R.MatF} (F : Finset Site3D) (hF : ∀ n, ∀ z ∈ R.S n, ∀ x y, V n z.1 z.2 x y ≠ 0 → Near (R.L n) F x y)
    (hV : ∀ w ∈ F, R.Loc fun n ω E x => V n ω E x (x + projTorus (R.L n) w)) : R.LocMat V := by
  refine ⟨F, fun w n ω E x => V n ω E x (x + projTorus (R.L n) w), hV, ?_⟩
  have h1 : ∀ᶠ n in atTop, ∀ p ∈ F ×ˢ F, projTorus (R.L n) p.1 = projTorus (R.L n) p.2 ↔ p.1 = p.2 :=
    (Finset.eventually_all _).2 fun p _ => proj_eq_ev hB p.1 p.2
  filter_upwards [h1] with n hn z hz
  ext x y
  rw [locMat]
  by_cases h0 : V n z.1 z.2 x y = 0
  · rw [h0]
    refine (Finset.sum_eq_zero fun w _ => ?_).symm
    split_ifs with e
    · rw [← e, h0]
    · rfl
  · obtain ⟨w, hw, e⟩ := hF n z hz x y h0
    rw [Finset.sum_eq_single w (fun w' hw' hne => ?_) (fun h => absurd hw h), ite_eq_left e, ← e]
    refine ite_eq_right fun e' => hne ?_
    exact (hn (w', w) (Finset.mk_mem_product hw' hw)).1 (add_left_cancel (e'.symm.trans e))

/-- **The path matrices are local.** -/
theorem pathA_loc (h : R.Ctx c C θ e δ) (hw : ∀ n, ∀ z ∈ R.S n, z.2 ∈ Ioo u v) (r : ℕ) : R.LocMat (R.pathA r) := by
  refine locMat_of h.bs (rch r) (fun n z _ x y h0 => ?_) fun w _ => ?_
  · unfold pathA pA at h0; split_ifs at h0
    · exact co_near r x h0
    · exact absurd rfl h0
  · refine ((Loc.good h r).mul (Loc.co h hw r w)).congr (Eventually.of_forall fun n z _ x => ?_)
    unfold pathA pA; split_ifs <;> simp

theorem pathB_loc (h : R.Ctx c C θ e δ) (hw : ∀ n, ∀ z ∈ R.S n, z.2 ∈ Ioo u v) (r : ℕ) : R.LocMat (R.pathB r) := by
  refine locMat_of h.bs (rch r) (fun n z _ x y h0 => ?_) fun w _ => ?_
  · unfold pathB pB at h0; split_ifs at h0
    · exact so_near r x h0
    · exact absurd rfl h0
  · refine ((Loc.good h r).mul (Loc.so h hw r w)).congr (Eventually.of_forall fun n z _ x => ?_)
    unfold pathB pB; split_ifs <;> simp

end RunData

end

end Anderson3D.Diffu
