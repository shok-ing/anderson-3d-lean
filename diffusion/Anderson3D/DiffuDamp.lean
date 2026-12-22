import Anderson3D.DiffuDampZ
import Anderson3D.DiffuDampCmp
import Anderson3D.DiffuDampLim
import Anderson3D.DiffuPathF
import Anderson3D.DiffuAsm

/-!
# Removal of the damping: the torus profile and the matrix of diffusion constants

* `RunData.exists_profile` : a run with the properties of `RunData.Good`, on energies in the window, has the torus profile
  with the shift `z = w0 / m_∞` and the matrix `A / μ`; `Im z > 0` at almost every energy.
* `RunData.exists_matrix`, `RunData.exists_scalar` : the weak Abel limit on `ℤ³` with a measurable matrix that is positive
  definite at almost every energy for the averaged spectral measure, and with a scalar.
-/

namespace Anderson3D.Diffu

open MeasureTheory Set Filter Topology ProbabilityTheory Anderson3D AndersonTools Anderson3D.Operator
open scoped BigOperators ENNReal

noncomputable section

namespace RunData

variable {σ u v : ℝ} {R : RunData σ u v} {c C θ : ℝ} {e δ pr : ℕ → ℝ} {μ : ℝ → ℝ} {A : ℝ → Matrix (Fin 3) (Fin 3) ℝ}

/-- **The torus profile.** -/
theorem exists_profile (h : R.Ctx c C θ e δ) (hr : R.Rows e) (hE : R.Endpoint C pr) (H : R.Hom c C θ μ A)
    (hw : ∀ n, ∀ z ∈ R.S n, z.2 ∈ Ioo u v) : ∃ z Cz, R.TorusProfile z (fun E => (μ E)⁻¹ • A E) Cz := by
  obtain ⟨Ar, Lm, K, P⟩ := exists_path h hw
  obtain ⟨Ms, w0, L⟩ := exists_dlim h hr hE H P
  have hC := h.C0
  have hm0 := h.m0_pos
  obtain ⟨B, hB⟩ := L.w0_bdd
  have hb := zz_bdd hC hm0 H.μ_mem L hB
  have hD : R.Damped (zz Ms w0) := damped_of_small h hE hb fun ε hε => zz_small h hE P H.μ_meas hm0 H.μ_mem L hε
  refine ⟨zz Ms w0, _, ⟨zz_meas L, hb, fun E => ?_, ?_, fun i j => ?_, fun E k => ?_⟩,
    prof_of_damped h hr H P hb hD (out_left h.bs hE) (out_right h.bs hE)⟩
  · rw [zz_im hC hm0 H.μ_mem L]
    exact mul_nonneg (kinf_nn hC hm0 H.μ_mem L E) (hm0.le.trans (H.μ_mem E).1)
  · filter_upwards [fin_mass h hE P H.μ_meas hm0 H.μ_mem L] with E ⟨b, hb⟩
    rw [zz_im hC hm0 H.μ_mem L]
    exact mul_pos (kinf_pos hC hm0 H.μ_mem L hb) (hm0.trans_le (H.μ_mem E).1)
  · simp only [Matrix.smul_apply, smul_eq_mul]
    exact H.μ_meas.inv.mul (H.A_meas i j)
  · rw [quad_smulM, quad_eq_qf]
    exact mul_nonneg (inv_nonneg.2 (hm0.le.trans (H.μ_mem E).1)) (H.A_nn E k).1

theorem profileOf (R : RunData σ u v) : R.ProfileOf := fun _ _ _ _ _ _ _ _ h hr hE H hw => exists_profile h hr hE H hw

/-- **The matrix of diffusion constants.** -/
theorem exists_matrix (hR : R.Good) (hac : ACw σ u v) : ∃ D : ℝ → Matrix (Fin 3) (Fin 3) ℝ, (∀ i j, Measurable fun E => D E i j) ∧
    (∀ᵐ E ∂(dosW σ u v), ∀ ξ : Fin 3 → ℝ, ξ ≠ 0 → 0 < quad (D E) ξ) ∧
    (∃ K : ℝ, ∀ E ξ, quad (D E) ξ ≤ K * nsq ξ) ∧ WeakAbelMat σ u v D :=
  homog_of_profile hR hac (profileOf _)

/-- **The diffusion constant.** -/
theorem exists_scalar (hR : R.Good) (hac : ACw σ u v) :
    ∃ d : ℝ → ℝ, (∀ E, 0 < d E) ∧ Measurable d ∧ (∃ K : ℝ, ∀ᵐ E ∂(dosW σ u v), d E ≤ K) ∧ WeakAbel σ u v d :=
  weakAbel_scalar hR hac (profileOf _)

end RunData

end

end Anderson3D.Diffu
