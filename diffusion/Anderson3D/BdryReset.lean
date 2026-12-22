import Anderson3D.SweepAndReset

/-!
# Boundary values, step (11), part 4: the exact reset changes the physical inverse little

`reset_green_change`: for the stage state after `updateActiveR`, every active entry of the full
inverse moves by at most `2 C_G C_row ψ`, where `ψ` bounds the norm `B₊` of the correction `z`. In
the run `ψ = 2 C_inv B₊(U)` (`ResetGeom.ResetParams.reset_fixed_point_exists_unique`), a positive
power of the clock (`GapALegal.bPlusExp_lower`).

The estimate is `ResetGeom.ResetParams.matG_diff_l2_and_max_le`; the passage to stage states follows
the step `hGdiff_ij` inside the proof of `SweepReset.postReset_spatial_decay`.
-/

namespace Anderson3D.Bdry

open Anderson3D Anderson3D.StageState Anderson3D.SweepReset
open AndersonTools

noncomputable section

variable {L : ℕ} [NeZero L]

/-- **Green increments, exact reset.** -/
theorem reset_green_change (hL : 3 ≤ L) (st : GlobalStageState L) (ht : 0 < st.t)
    (hℓ : ∀ i ∈ st.activeSet, 0 < (st.site i).ℓ) (hTT : IsUnit (termBlockReal st).det)
    (z rStoredNew : {i // i ∈ st.activeSet} → ℂ) {c_r A_min M_G ψ : ℝ} (hcr : 0 < c_r)
    (hAmin : 0 < A_min) (hMG : 0 ≤ M_G) (hz : ‖z‖ ≤ c_r / 2)
    (hBP : ResetGeom.ResetParams.weightedBPlus st.activeF st.t z ≤ ψ)
    (hr_im : ∀ i ∈ st.activeSet, c_r ≤ (st.site i).rExact.im)
    (hA_lo : ∀ i ∈ st.activeSet, A_min ≤ ‖st.siteA i‖)
    (hGdiag : ∀ i ∈ st.activeSet, ‖st.fullRes i i‖ ≤ M_G) {i j : Torus3D L}
    (hi : i ∈ st.activeSet) (hj : j ∈ st.activeSet) :
    ‖(updateActiveR st ((fun k => (st.site k.1).rExact) + z) rStoredNew).fullRes i j -
      st.fullRes i j‖ ≤ 2 * Real.sqrt (M_G / c_r) * max (1 / A_min) M_G * ψ := by
  set r : {x // x ∈ st.activeSet} → ℂ := fun k => (st.site k.1).rExact with hr
  set P_r := stageResetParams st ht hℓ hTT with hP
  have hpos : ∀ k : {x // x ∈ st.activeSet}, 0 < ((r + z) k).im := fun k => by
    simp only [Pi.add_apply, Complex.add_im]
    linarith [hr_im k.1 k.2, (abs_le.1 (Complex.abs_im_le_norm (z k))).1,
      (norm_le_pi_norm z k).trans hz]
  have hb := stage_schur_bridge hL st ht hℓ hTT (fun k hk => lt_of_lt_of_le hcr (hr_im k hk))
  have hb' := updateActiveR_schur_bridge hL st ht hℓ hTT (r + z) rStoredNew hpos
  have hd := P_r.matG_diff_l2_and_max_le r z hcr hAmin hMG (fun k => hr_im k.1 k.2) hz
    (fun k => by rw [← hb.2.2.2.1 k]; exact hA_lo k.1 k.2)
    (fun k => by rw [← hb.2.2.1 k k]; exact hGdiag k.1 k.2)
  have hBP' : ResetGeom.ResetParams.weightedBPlus (P_r.matF r) P_r.t z ≤ ψ := by
    have hPt : P_r.t = st.t := rfl
    rw [← hb.2.2.2.2.2.2.2.1, hPt]; exact hBP
  have hC : 0 ≤ 2 * Real.sqrt (M_G / c_r) * max (1 / A_min) M_G :=
    mul_nonneg (by positivity) (le_max_of_le_right hMG)
  have h1 := (hd.2.1 ⟨i, hi⟩ ⟨j, hj⟩).trans (mul_le_mul_of_nonneg_left hBP' hC)
  rw [← hb.2.2.1 ⟨i, hi⟩ ⟨j, hj⟩, ← hb'.2.2.1 ⟨i, hi⟩ ⟨j, hj⟩] at h1
  exact h1

/-- Triangle inequality along the four parts of a stage. -/
theorem stage_green_change {G₀ G₁ G₂ G₃ G₄ : ℂ} {a b c d : ℝ} (h1 : ‖G₁ - G₀‖ ≤ a)
    (h2 : ‖G₂ - G₁‖ ≤ b) (h3 : ‖G₃ - G₂‖ ≤ c) (h4 : ‖G₄ - G₃‖ ≤ d) :
    ‖G₄ - G₀‖ ≤ a + b + c + d := by
  have e : G₄ - G₀ = (G₁ - G₀) + (G₂ - G₁) + (G₃ - G₂) + (G₄ - G₃) := by ring
  rw [e]
  refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
    (add_le_add ((norm_add_le _ _).trans (add_le_add h1 h2)) h3)) h4)

end

end Anderson3D.Bdry
