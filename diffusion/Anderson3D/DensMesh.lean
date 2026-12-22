import Anderson3D.DensPoint
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Site densities: a smooth mesh of energies, and measurability of resolvent entries

`mesh u Δ k` are smooth functions with values in `[0,1]`, supported within `Δ` of `u + k Δ`, with sum one on
`[u, u + N Δ]`. There is no gap between the cells.
-/

namespace Anderson3D.Dens

open scoped BigOperators Matrix ContDiff
open Set MeasureTheory Filter Topology

noncomputable section

/-- Smooth partition of the energy axis. -/
def mesh (u Δ : ℝ) (k : ℕ) (E : ℝ) : ℝ :=
  Real.smoothTransition ((E - u) / Δ - k + 1) - Real.smoothTransition ((E - u) / Δ - k)

lemma mesh_nonneg (u Δ : ℝ) (k : ℕ) (E : ℝ) : 0 ≤ mesh u Δ k E :=
  sub_nonneg.mpr (Real.smoothTransition.monotone (by linarith))

lemma mesh_contDiff (u Δ : ℝ) (k : ℕ) : ContDiff ℝ ∞ (mesh u Δ k) := by
  have h : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  have h1 : ContDiff ℝ ∞ fun E : ℝ => (E - u) / Δ - k := by fun_prop
  exact (h.comp (h1.add contDiff_const)).sub (h.comp h1)

lemma mesh_near {u Δ : ℝ} (hΔ : 0 < Δ) {k : ℕ} {E : ℝ} (h : mesh u Δ k E ≠ 0) : |E - (u + k * Δ)| < Δ := by
  by_contra hc
  refine h ?_
  unfold mesh
  have e : (E - u) / Δ - k = (E - (u + k * Δ)) / Δ := by field_simp; ring
  rw [e]
  rcases le_abs'.mp (not_lt.mp hc) with h1 | h1
  · have h2 : (E - (u + k * Δ)) / Δ ≤ -1 := by rw [div_le_iff₀ hΔ]; linarith
    rw [Real.smoothTransition.zero_of_nonpos (by linarith), Real.smoothTransition.zero_of_nonpos (by linarith), sub_zero]
  · have h2 : 1 ≤ (E - (u + k * Δ)) / Δ := by rw [le_div_iff₀ hΔ]; linarith
    rw [Real.smoothTransition.one_of_one_le (by linarith), Real.smoothTransition.one_of_one_le h2, sub_self]

lemma mesh_sum {u Δ : ℝ} (hΔ : 0 < Δ) {N : ℕ} {E : ℝ} (h1 : u ≤ E) (h2 : E ≤ u + N * Δ) :
    ∑ k ∈ Finset.range (N + 1), mesh u Δ k E = 1 := by
  have h := Finset.sum_range_sub' (fun k : ℕ => Real.smoothTransition ((E - u) / Δ - k + 1)) (N + 1)
  have e : ∀ k : ℕ, mesh u Δ k E = Real.smoothTransition ((E - u) / Δ - (k : ℕ) + 1) -
      Real.smoothTransition ((E - u) / Δ - ((k + 1 : ℕ) : ℝ) + 1) := fun k => by
    unfold mesh; congr 2; push_cast; ring
  simp_rw [e]
  rw [h, Real.smoothTransition.one_of_one_le, Real.smoothTransition.zero_of_nonpos, sub_zero]
  · have : (E - u) / Δ ≤ N := by rw [div_le_iff₀ hΔ]; linarith
    push_cast; linarith
  · have : 0 ≤ (E - u) / Δ := div_nonneg (by linarith) hΔ.le
    push_cast; linarith

section Meas

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma measurable_inv_entry (x y : ι) : Measurable fun M : ι → ι → ℂ => (Matrix.of M)⁻¹ x y := by
  have h1 : Continuous fun M : ι → ι → ℂ => (Matrix.of M).det := Continuous.matrix_det continuous_id
  have h2 : Continuous fun M : ι → ι → ℂ => (Matrix.of M).adjugate x y :=
    (Continuous.matrix_adjugate (A := fun M : ι → ι → ℂ => Matrix.of M) continuous_id).matrix_elem x y
  have e : (fun M : ι → ι → ℂ => (Matrix.of M)⁻¹ x y) =
      fun M => ((Matrix.of M).det)⁻¹ * (Matrix.of M).adjugate x y := by
    funext M; rw [Matrix.inv_def, Matrix.smul_apply, Ring.inverse_eq_inv', smul_eq_mul]
  rw [e]; exact h1.measurable.inv.mul h2.measurable

/-- Entries of the damped resolvent are measurable in the energy if the damping is. -/
lemma dres_measurable (H : Matrix ι ι ℂ) {d : ℝ → ι → ℂ} (hd : ∀ i, Measurable fun E => d E i) (x y : ι) :
    Measurable fun E : ℝ => dres H (d E) E x y := by
  have h : Measurable fun E : ℝ => (fun i j => (H - (E : ℂ) • 1 - Matrix.diagonal (d E)) i j : ι → ι → ℂ) := by
    refine Measurable.of_eval fun i => Measurable.of_eval fun j => ?_
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.diagonal_apply]
    refine ((measurable_const.sub (Complex.measurable_ofReal.mul_const _)).sub ?_)
    split_ifs
    · exact hd i
    · exact measurable_const
  exact (measurable_inv_entry x y).comp h

lemma dres_continuous {H : Matrix ι ι ℂ} (hH : H.IsHermitian) {d : ι → ℂ} (hd : ∀ i, 0 < (d i).im) (x y : ι) :
    Continuous fun E : ℝ => dres H d E x y := by
  have : Nonempty ι := ⟨x⟩
  obtain ⟨i, hi⟩ := Finite.exists_min fun i => (d i).im
  have h := strip_cont (cres_differentiableOn hH (γ := (d i).im) hi x y) (s := 0) (by linarith [hd i])
  simpa [cres_eq0] using h

end Meas

end

end Anderson3D.Dens
