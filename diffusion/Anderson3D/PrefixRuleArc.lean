import Anderson3D.PrefixRuleSym
import Anderson3D.GapLocBox

/-!
# Level cuts of translated matrices

* `arc_equiv`: the level cuts of a block of a resolvent do not depend on the numbering of the index set.
* `cutMat_shift'`: the matrix of a translated box is the same matrix in the translated numbering.

No `sorry`, no custom axioms.
-/

namespace Anderson3D.PrefixRule

open Anderson3D Anderson3D.ResetGeom

noncomputable section

section Equiv

set_option linter.unusedSectionVars false

variable {ι ι' : Type*} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι']

lemma energyPoly_equiv (M : Matrix ι' ι' ℂ) (e : ι ≃ ι') :
    energyPolyMat (M.submatrix e e) = (energyPolyMat M).submatrix e e := by
  ext i j : 2
  by_cases h : i = j
  · subst h; simp [energyPolyMat]
  · simp [energyPolyMat, h]

lemma denPoly_equiv (M : Matrix ι' ι' ℂ) (e : ι ≃ ι') : resolventDenPoly (M.submatrix e e) = resolventDenPoly M := by
  unfold resolventDenPoly; rw [energyPoly_equiv, Matrix.det_submatrix_equiv_self]

lemma rePoly_equiv (M : Matrix ι' ι' ℂ) (e : ι ≃ ι') (i j : ι) :
    resolventReNumPoly (M.submatrix e e) i j = resolventReNumPoly M (e i) (e j) := by
  unfold resolventReNumPoly
  rw [energyPoly_equiv, Matrix.det_submatrix_equiv_self, Matrix.adjugate_submatrix_equiv_self]; rfl

lemma imPoly_equiv (M : Matrix ι' ι' ℂ) (e : ι ≃ ι') (i j : ι) :
    resolventImNumPoly (M.submatrix e e) i j = resolventImNumPoly M (e i) (e j) := by
  unfold resolventImNumPoly
  rw [energyPoly_equiv, Matrix.det_submatrix_equiv_self, Matrix.adjugate_submatrix_equiv_self]; rfl

/-- **Level cuts and numbering.** -/
theorem arc_equiv {M : Matrix ι ι ℂ} {M' : Matrix ι' ι' ℂ} (e : ι ≃ ι') (hM : M'.submatrix e e = M) {S : Finset ι}
    {S' : Finset ι'} (hS : ∀ i, e i ∈ S' ↔ i ∈ S) (K : ℕ) (δ : ℝ) :
    activeResolventCuts M' S' K δ = activeResolventCuts M S K δ := by
  subst hM
  unfold activeResolventCuts
  ext x
  simp only [Finset.mem_biUnion, Finset.mem_product]
  constructor
  · rintro ⟨⟨i, j⟩, ⟨hi, hj⟩, hx⟩
    refine ⟨(e.symm i, e.symm j), ⟨(hS _).1 (by rwa [e.apply_symm_apply]), (hS _).1 (by rwa [e.apply_symm_apply])⟩, ?_⟩
    rw [rePoly_equiv, imPoly_equiv, denPoly_equiv, e.apply_symm_apply, e.apply_symm_apply]; exact hx
  · rintro ⟨⟨i, j⟩, ⟨hi, hj⟩, hx⟩
    rw [rePoly_equiv, imPoly_equiv, denPoly_equiv] at hx
    exact ⟨(e i, e j), ⟨(hS i).2 hi, (hS j).2 hj⟩, hx⟩

end Equiv

variable {L : ℕ} [NeZero L] {d : Torus3D L} {Q Q' : Finset (Torus3D L)}

lemma cutMat_shift' (hQ : Sh d Q Q') {y y' : Torus3D L → ℂ} (hy : ∀ x ∈ Q, y' (x + d) = y x) (E : ℝ) :
    (cutSchrodingerMat L Q' y' E).submatrix hQ.equiv hQ.equiv = cutSchrodingerMat L Q y E := by
  ext i j
  change cutSchrodingerMat L Q' y' E (hQ.equiv i) (hQ.equiv j) = _
  unfold cutSchrodingerMat
  rw [hQ.equiv_val, hQ.equiv_val, hy i.1 i.2]
  simp only [EmbeddingLike.apply_eq_iff_eq, torusAdj_shift]

end

end Anderson3D.PrefixRule
