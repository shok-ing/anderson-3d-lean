import Anderson3D.BdryReset

/-!
# Boundary values, step (11), part 6: a maximum-norm bound of the reset correction is enough

`B₊(z) ≤ (√R_F + √t) ‖z‖_∞` when the rows of `F` have sums at most `R_F`. So the entry of the full
inverse moves by at most a constant times the maximum norm of the reset correction.
-/

namespace Anderson3D.Bdry

open Anderson3D Anderson3D.StageState Anderson3D.SweepReset

noncomputable section

lemma weightedBPlus_le_norm {Ω : Type*} [Fintype Ω] (F : Matrix Ω Ω ℝ) (hF : ∀ i j, 0 ≤ F i j)
    (t : ℝ) (z : Ω → ℂ) {R : ℝ} (hR : ∀ i, ∑ j, F i j ≤ R) :
    ResetGeom.ResetParams.weightedBPlus F t z ≤ (Real.sqrt R + Real.sqrt t) * ‖z‖ := by
  have h : ∀ i, Real.sqrt (∑ j, F i j * ‖z j‖ ^ 2) ≤ Real.sqrt R * ‖z‖ := fun i => by
    have hR0 : 0 ≤ R := (Finset.sum_nonneg fun j _ => hF i j).trans (hR i)
    have h1 : ∑ j, F i j * ‖z j‖ ^ 2 ≤ R * ‖z‖ ^ 2 := by
      calc ∑ j, F i j * ‖z j‖ ^ 2 ≤ ∑ j, F i j * ‖z‖ ^ 2 := Finset.sum_le_sum fun j _ =>
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm z j) 2)
              (hF i j)
        _ = (∑ j, F i j) * ‖z‖ ^ 2 := (Finset.sum_mul _ _ _).symm
        _ ≤ _ := mul_le_mul_of_nonneg_right (hR i) (sq_nonneg _)
    refine (Real.sqrt_le_sqrt h1).trans (le_of_eq ?_)
    rw [Real.sqrt_mul hR0, Real.sqrt_sq (norm_nonneg z)]
  rw [add_mul]
  refine add_le_add ?_ le_rfl
  -- the maximum is a supremum in `NNReal`; as in the private `ResetGeom.finSupNN_le` (ResetAndGeometry.lean)
  change ((Finset.univ.sup fun i : Ω => Real.toNNReal (Real.sqrt (∑ j, F i j * ‖z j‖ ^ 2)) : NNReal) : ℝ) ≤ _
  rw [← Real.coe_toNNReal (Real.sqrt R * ‖z‖) (by positivity)]
  exact_mod_cast Finset.sup_le fun i _ => Real.toNNReal_le_toNNReal (h i)

variable {L : ℕ} [NeZero L]

/-- **Green increments, exact reset, from the maximum norm of the correction.** -/
theorem reset_green_change_sup (hL : 3 ≤ L) (st : GlobalStageState L) (ht : 0 < st.t)
    (hℓ : ∀ i ∈ st.activeSet, 0 < (st.site i).ℓ) (hTT : IsUnit (termBlockReal st).det)
    (z rStoredNew : {i // i ∈ st.activeSet} → ℂ) {c_r A_min M_G R_F ε : ℝ} (hcr : 0 < c_r)
    (hAmin : 0 < A_min) (hMG : 0 ≤ M_G) (hz : ‖z‖ ≤ c_r / 2) (hzε : ‖z‖ ≤ ε)
    (hFrow : ∀ i : {x // x ∈ st.activeSet}, ∑ j, st.activeF i j ≤ R_F)
    (hr_im : ∀ i ∈ st.activeSet, c_r ≤ (st.site i).rExact.im)
    (hA_lo : ∀ i ∈ st.activeSet, A_min ≤ ‖st.siteA i‖)
    (hGdiag : ∀ i ∈ st.activeSet, ‖st.fullRes i i‖ ≤ M_G) {i j : Torus3D L}
    (hi : i ∈ st.activeSet) (hj : j ∈ st.activeSet) :
    ‖(updateActiveR st ((fun k => (st.site k.1).rExact) + z) rStoredNew).fullRes i j -
      st.fullRes i j‖ ≤ 2 * Real.sqrt (M_G / c_r) * max (1 / A_min) M_G *
        ((Real.sqrt R_F + Real.sqrt st.t) * ε) :=
  reset_green_change hL st ht hℓ hTT z rStoredNew hcr hAmin hMG hz
    ((weightedBPlus_le_norm _ (fun _ _ => norm_nonneg _) _ z hFrow).trans
      (mul_le_mul_of_nonneg_left hzε (by positivity))) hr_im hA_lo hGdiag hi hj

end

end Anderson3D.Bdry
