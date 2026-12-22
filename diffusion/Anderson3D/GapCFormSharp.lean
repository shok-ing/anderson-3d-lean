import Anderson3D.StageState

/-!
# The sharp form clause between the sweep and the commit

`SharpMid st D C` is the sharp half of Comparison Form `(A)` with free constants. At the sweep end the
construction gives `D ≤ 1 + q t^k + O(t^{a_*/2})`, which is what the commit needs
(`PreCommitCore.hD_pre_slack`); `LegalStageBoundary.form_sharp` alone only gives `D = 1 + (q t)^k`.
-/

namespace Anderson3D.GapCForm

open Anderson3D Anderson3D.StageState
open AndersonTools

noncomputable section

variable {L : ℕ} [NeZero L]

/-- Sharp comparison form with diagonal constant `D` and Laplacian constant `C`. -/
def SharpMid (st : GlobalStageState L) (D C : ℝ) : Prop :=
  ∀ u : {x // x ∈ st.activeSet} → ℂ, (∑ i, u i = 0) →
    st.activeInvForm u ≤ D * (∑ i : {x // x ∈ st.activeSet}, (st.siteP i.1)⁻¹ ^ 2 * ‖u i‖ ^ 2) +
      C * st.t * TrialUpdates.torusInvLap L (st.zeroPadActive u)

theorem SharpMid.mono {st : GlobalStageState L} {D C D' C' : ℝ} (h : SharpMid st D C)
    (hD : D ≤ D') (hC : C ≤ C') (ht : 0 ≤ st.t) : SharpMid st D' C' := fun u hu => by
  have h1 : 0 ≤ TrialUpdates.torusInvLap L (st.zeroPadActive u) :=
    Finset.sum_nonneg fun _ _ => div_nonneg (sq_nonneg _)
      (mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => sq_nonneg _))
  exact (h u hu).trans (add_le_add
    (mul_le_mul_of_nonneg_right hD (Finset.sum_nonneg fun _ _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)))
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC ht) h1))

end

end Anderson3D.GapCForm
