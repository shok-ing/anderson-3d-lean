import Anderson3D.StageTransition
import Anderson3D.TileTrialSetup

/-!
# Part A: the unbuffered invariant cannot absorb one honest sweep + reset

`StageTrans.prelimSweep_and_firstReset_legal` asks for *interior margins* on the post-sweep
coordinates (e.g. `hr_margin : P.c_r ≤ c_r_pre - θ₁` with `c_r_pre ≤ Im r` on every active site,
`θ₁ ≥ ‖z₁‖`), while `LegalStageBoundary` (the entering invariant of
`ReplayDAG.SweepResetExecContract.runSweepReset`) only gives the closed bounds with the *same*
fixed constants `P.c_r, P.M_aux, …`.  An ordinary sweep does not move auxiliary `r`
(`OrdinaryTile.auxSlotUpdate` keeps `r, ℓ`) and moves auxiliary `a` by `± ℓ √(w t)`.

* (ii) `reset_margin_forces_zero_displacement`: if some active site of `st_sweep` has
  `Im r ≤ P.c_r` (e.g. an auxiliary site sitting on the boundary in a legal `st_in`, untouched in
  `r` by the sweep), the reset hypotheses of `prelimSweep_and_firstReset_legal` force `z₁ = 0`
  and then `st_sweep.siteU i = 0` on every active site: the sweep output must already be
  exactly reset.  `no_reset_data_of_boundary_and_lag` is the contrapositive.
* (i) `auxSlotUpdate_exists_escape` + `not_legal_updateActiveR_of_a_gt`: from `|a| = P.M_aux`
  one of the two fair auxiliary signs gives `|a'| > P.M_aux`, after which **no** first reset
  (`updateActiveR`, which keeps `a`) can produce a `LegalStageBoundary` state.

So the constants of the invariant need stage-indexed buffers. They are introduced in
`GapALegalBuffer`, and the final proof uses the buffered invariant.
-/

namespace Anderson3D.GapALegalAudit

open Anderson3D Anderson3D.StageState Anderson3D.SweepReset

noncomputable section

/-- **(ii) Reset margin forces a zero displacement.**  Exactly the hypotheses `hθ0, hz₁, hr_pre,
`hr_margin, hU_zero₁` of `prelimSweep_and_firstReset_legal`, plus one active site with
`Im r ≤ P.c_r`, force `z₁ = 0` and `U = 0` on the whole active set of the pre-reset state. -/
theorem reset_margin_forces_zero_displacement (P : ScaleParams) (H : HorizonConfig P)
    (st : GlobalStageState H.L) (ht : 0 < st.t) (hℓ : ∀ i ∈ st.activeSet, 0 < (st.site i).ℓ)
    (hTT : IsUnit (termBlockReal st).det) (z₁ : {i // i ∈ st.activeSet} → ℂ)
    {c_r_pre C_r_pre θ₁ : ℝ} (hθ0 : 0 ≤ θ₁) (hz₁ : ‖z₁‖ ≤ θ₁)
    (hr_pre : ∀ i ∈ st.activeSet, c_r_pre ≤ (st.site i).rExact.im ∧
      (st.site i).rExact.im ≤ C_r_pre ∧ ‖(st.site i).rExact‖ ≤ C_r_pre)
    (hr_margin : P.c_r ≤ c_r_pre - θ₁ ∧ C_r_pre + θ₁ ≤ P.C_r)
    (hU_zero₁ : let r_sw : {i // i ∈ st.activeSet} → ℂ := fun i => (st.site i.1).rExact
      (stageResetParams st ht hℓ hTT).siteU (r_sw + z₁) = 0)
    (i₀ : Torus3D H.L) (hi₀ : i₀ ∈ st.activeSet) (hbd : (st.site i₀).rExact.im ≤ P.c_r) :
    z₁ = 0 ∧ ∀ i ∈ st.activeSet, st.siteU i = 0 := by
  have hθ : θ₁ = 0 := by
    have := (hr_pre i₀ hi₀).1; linarith [hr_margin.1]
  have hz : z₁ = 0 := by
    rw [hθ] at hz₁; exact norm_le_zero_iff.mp hz₁
  refine ⟨hz, fun i hi => ?_⟩
  have hr_pos : ∀ j ∈ st.activeSet, 0 < (st.site j).rExact.im := fun j hj => by
    have := (hr_pre j hj).1; linarith [hr_margin.1, P.hcr_pos]
  have hL : 3 ≤ H.L := by have := H.hL_ge8; omega
  obtain ⟨-, -, -, -, hU, -⟩ := stage_schur_bridge hL st ht hℓ hTT hr_pos
  rw [hU ⟨i, hi⟩]
  have h0 := congrFun hU_zero₁ ⟨i, hi⟩
  simp only [hz, add_zero] at h0
  exact h0

/-- **(ii), contrapositive.** If the post-sweep state has an active site on (or below) the lower
`Im r` boundary and a nonzero lag somewhere, then NO choice of reset data `z₁` and constants
satisfies the reset-margin hypotheses of `prelimSweep_and_firstReset_legal`. -/
theorem no_reset_data_of_boundary_and_lag (P : ScaleParams) (H : HorizonConfig P)
    (st : GlobalStageState H.L) (ht : 0 < st.t) (hℓ : ∀ i ∈ st.activeSet, 0 < (st.site i).ℓ)
    (hTT : IsUnit (termBlockReal st).det)
    (i₀ : Torus3D H.L) (hi₀ : i₀ ∈ st.activeSet) (hbd : (st.site i₀).rExact.im ≤ P.c_r)
    (j₀ : Torus3D H.L) (hj₀ : j₀ ∈ st.activeSet) (hlag : st.siteU j₀ ≠ 0) :
    ¬ ∃ (z₁ : {i // i ∈ st.activeSet} → ℂ) (c_r_pre C_r_pre θ₁ : ℝ), 0 ≤ θ₁ ∧ ‖z₁‖ ≤ θ₁ ∧
      (∀ i ∈ st.activeSet, c_r_pre ≤ (st.site i).rExact.im ∧
        (st.site i).rExact.im ≤ C_r_pre ∧ ‖(st.site i).rExact‖ ≤ C_r_pre) ∧
      (P.c_r ≤ c_r_pre - θ₁ ∧ C_r_pre + θ₁ ≤ P.C_r) ∧
      (stageResetParams st ht hℓ hTT).siteU ((fun i => (st.site i.1).rExact) + z₁) = 0 := by
  rintro ⟨z₁, c_r_pre, C_r_pre, θ₁, hθ0, hz₁, hr_pre, hr_margin, hU⟩
  exact hlag ((reset_margin_forces_zero_displacement P H st ht hℓ hTT z₁ hθ0 hz₁ hr_pre hr_margin
    hU i₀ hi₀ hbd).2 j₀ hj₀)

/-- **(i) Auxiliary drift escapes the fixed `M_aux` box.** From `|a| = P.M_aux`, one of the two
fair signs `ξ` of the concrete auxiliary slot update gives `|a'| > P.M_aux`. -/
theorem auxSlotUpdate_exists_escape (P : ScaleParams) {t : ℝ} (ht : 0 < t) (sd : SiteData)
    (hℓ : 0 < sd.ℓ) (ha : |sd.a| = P.M_aux) (G_xx : ℂ) :
    ∃ ξ : Bool, P.M_aux < |(OrdinaryTile.auxSlotUpdate P t sd ξ G_xx).1.a| := by
  have hδ : 0 < sd.ℓ * Real.sqrt (P.w * t) :=
    mul_pos hℓ (Real.sqrt_pos.mpr (mul_pos P.hw_pos ht))
  rcases le_or_gt 0 sd.a with h0 | h0
  · refine ⟨true, ?_⟩
    simp only [OrdinaryTile.auxSlotUpdate, Anderson3D.signVal, ite_true, one_mul]
    rw [abs_of_nonneg h0] at ha
    rw [abs_of_pos (by linarith)]; linarith
  · refine ⟨false, ?_⟩
    simp only [OrdinaryTile.auxSlotUpdate, Anderson3D.signVal, Bool.false_eq_true, ite_false]
    rw [abs_of_neg h0] at ha
    rw [abs_of_neg (by nlinarith)]; nlinarith

/-- **(i), consequence.** If the post-sweep state has an active site with `|a| > P.M_aux`, then
no first reset `updateActiveR st z rS` (which keeps every `a` and every `kind`) is legal. -/
theorem not_legal_updateActiveR_of_a_gt (P : ScaleParams) (H : HorizonConfig P)
    (η : Torus3D H.L → Bool) (st : GlobalStageState H.L) (i₀ : Torus3D H.L)
    (hi₀ : i₀ ∈ st.activeSet) (ha : P.M_aux < |(st.site i₀).a|)
    (z rS : {i // i ∈ st.activeSet} → ℂ) :
    ¬ LegalStageBoundary P H η (updateActiveR st z rS) := by
  intro hleg
  have hmem : i₀ ∈ (updateActiveR st z rS).activeSet := hi₀
  have := hleg.a_bound i₀ hmem
  simp only [updateActiveR] at this
  linarith

/-- **(i), sweep-level statement.** A legal-at-the-boundary auxiliary site (`|a| = P.M_aux`) whose
honest slot update is the one returned by `auxSlotUpdate_exists_escape` (probability `1/2`) and
which stays auxiliary to sweep end makes every first-reset output illegal. -/
theorem honest_aux_step_breaks_legality (P : ScaleParams) (H : HorizonConfig P)
    (η : Torus3D H.L → Bool) {t : ℝ} (ht : 0 < t) (sd : SiteData) (hℓ : 0 < sd.ℓ)
    (ha : |sd.a| = P.M_aux) (G_xx : ℂ) (st_sweep : GlobalStageState H.L) (i₀ : Torus3D H.L)
    (hi₀ : i₀ ∈ st_sweep.activeSet) :
    ∃ ξ : Bool, ((st_sweep.site i₀).a = (OrdinaryTile.auxSlotUpdate P t sd ξ G_xx).1.a →
      ∀ z rS, ¬ LegalStageBoundary P H η (updateActiveR st_sweep z rS)) := by
  obtain ⟨ξ, hξ⟩ := auxSlotUpdate_exists_escape P ht sd hℓ ha G_xx
  exact ⟨ξ, fun heq z rS => not_legal_updateActiveR_of_a_gt P H η st_sweep i₀ hi₀
    (by rw [heq]; exact hξ) z rS⟩

end

end Anderson3D.GapALegalAudit
