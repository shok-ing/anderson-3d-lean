import Anderson3D.DiffuCut
import Anderson3D.DiffuLim
import Anderson3D.DiffuVolRun
import Anderson3D.DiffuIso
import Anderson3D.BdryDosAc

/-!
# Diffusion, analytic part: assembly from the torus profile

`RunData.homog_of_profile`: a run with all properties `Good` whose torus profile exists (`ProfileOf`, supplied by the removal
of the damping) has the weak Abel limit with one deterministic matrix `D E`, measurable in `E` and positive definite at almost
every energy for the averaged spectral measure. `RunData.weakAbel_scalar` adds the isotropy.

Origin of the positivity: `D E = 2 Im z(E) μ(E)⁻¹ A(E)`.
* `A` is bounded below by a multiple of the identity, uniformly along the runs: `Hom.A_pos`, proved in `homogenization` from the
  upper half of `Energy.broad`.
* `Im z(E) > 0` for almost every energy: `ShiftOK.im_pos`, a part of `TorusProfile`. It says that `m_∞(E) < ∞` almost everywhere,
  and it comes with the hypothesis `ProfileOf`, which is proved in `profileOf` (module `DiffuDamp`). There is no pointwise lower bound for `Im z`.
* Lebesgue-almost every energy becomes almost every energy for `dosW` by the absolute continuity `ACw`.
Finiteness: `D E` is bounded above uniformly in `E` (`Hom.A_nn`, `ShiftOK.bdd`).
-/

namespace Anderson3D.Diffu

open MeasureTheory Set Filter Topology ProbabilityTheory Anderson3D Anderson3D.Operator
open scoped BigOperators ENNReal

lemma quad_eq_qf (M : Matrix (Fin 3) (Fin 3) ℝ) (ξ : Fin 3 → ℝ) : quad M ξ = qf M ξ := by
  rw [quad_eq, qf]; exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

lemma quad_smulM (a : ℝ) (M : Matrix (Fin 3) (Fin 3) ℝ) (ξ : Fin 3 → ℝ) : quad (a • M) ξ = a * quad M ξ := by
  rw [quad, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, quad]

namespace RunData

variable {σ u v : ℝ} {R : RunData σ u v}

/-- **Named hypothesis**, proved in `profileOf` (module `DiffuDamp`): what the removal of the damping supplies, for the homogenized data `μ`, `A` of a run whose retained
pairs lie over the window. It includes `0 < Im z` almost everywhere. -/
def ProfileOf (R : RunData σ u v) : Prop :=
  ∀ (c C θ : ℝ) (e δ pr : ℕ → ℝ) (μ : ℝ → ℝ) (A : ℝ → Matrix (Fin 3) (Fin 3) ℝ), R.Ctx c C θ e δ → R.Rows e → R.Endpoint C pr →
    R.Hom c C θ μ A → (∀ n, ∀ z ∈ R.S n, z.2 ∈ Ioo u v) → ∃ z Cz, R.TorusProfile z (fun E => (μ E)⁻¹ • A E) Cz

/-- **The matrix of diffusion constants**: existence, measurability, positivity almost everywhere, weak Abel limit. -/
theorem homog_of_profile (hR : R.Good) (hac : ACw σ u v) (hP : R.cut.ProfileOf) :
    ∃ D : ℝ → Matrix (Fin 3) (Fin 3) ℝ, (∀ i j, Measurable fun E => D E i j) ∧
      (∀ᵐ E ∂(dosW σ u v), ∀ ξ : Fin 3 → ℝ, ξ ≠ 0 → 0 < quad (D E) ξ) ∧
      (∃ K : ℝ, ∀ E ξ, quad (D E) ξ ≤ K * nsq ξ) ∧ WeakAbelMat σ u v D := by
  obtain ⟨c, C, θ, e, δ, pr, h1, h2, h3⟩ := ctx_of_good hR.cut
  obtain ⟨μ, A, H⟩ := exists_hom h1
  obtain ⟨z, Cz, hz⟩ := hP c C θ e δ pr μ A h1 h2 h3 H (cut_win (R := R))
  refine ⟨fun E => (2 * (z E).im) • ((μ E)⁻¹ • A E), fun i j => ?_, ?_, ⟨2 * Cz * ((m0 c C)⁻¹ * (c * θ)⁻¹), fun E ξ => ?_⟩, weakAbel_of_torus h1.bs hz hac⟩
  · simp only [Matrix.smul_apply, smul_eq_mul]
    exact ((Complex.measurable_im.comp hz.shift.meas).const_mul 2).mul (H.μ_meas.inv.mul (H.A_meas i j))
  · refine BdryRun.ae_dosW hac ?_
    filter_upwards [hz.shift.im_pos, H.A_pos] with E a1 a2 ξ hξ
    have hμ : 0 < μ E := lt_of_lt_of_le h1.m0_pos (H.μ_mem E).1
    have h4 : 0 < ∑ j, ξ j ^ 2 := by
      obtain ⟨j, hj⟩ := Function.ne_iff.1 hξ
      exact Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨j, Finset.mem_univ j, by have : ξ j ≠ 0 := hj; positivity⟩
    have h5 : 0 < qf (A E) ξ := by
      have h6 := h4.trans_le (a2 ξ)
      have h7 : 0 ≤ 8 * θ * C := by have := h1.θ0; have := h1.C0; positivity
      exact pos_of_mul_pos_right h6 h7
    rw [quad_smulM, quad_smulM, quad_eq_qf]; positivity
  · have hm := h1.m0_pos
    have hct : 0 < c * θ := mul_pos h1.c0 h1.θ0
    have a1 : (z E).im ≤ Cz := (Complex.im_le_norm _).trans (hz.shift.bdd E)
    have a2 : (μ E)⁻¹ ≤ (m0 c C)⁻¹ := inv_anti₀ hm (H.μ_mem E).1
    have a3 : qf (A E) ξ ≤ (c * θ)⁻¹ * nsq ξ := by
      rw [inv_mul_eq_div, le_div_iff₀ hct, mul_comm]; exact (H.A_nn E ξ).2
    have a4 := (H.A_nn E ξ).1
    have a5 := hz.shift.im_nn E
    have a6 : 0 ≤ (μ E)⁻¹ := inv_nonneg.2 (hm.le.trans (H.μ_mem E).1)
    change quad ((2 * (z E).im) • (μ E)⁻¹ • A E) ξ ≤ _
    rw [quad_smulM, quad_smulM, quad_eq_qf]
    calc 2 * (z E).im * ((μ E)⁻¹ * qf (A E) ξ) ≤ 2 * Cz * ((m0 c C)⁻¹ * ((c * θ)⁻¹ * nsq ξ)) :=
          mul_le_mul (by linarith) (mul_le_mul a2 a3 a4 (inv_nonneg.2 hm.le)) (mul_nonneg a6 a4) (by linarith)
      _ = 2 * Cz * ((m0 c C)⁻¹ * (c * θ)⁻¹) * nsq ξ := by ring

/-- **The scalar diffusion constant**: positive, by choice of a version, bounded almost everywhere for the averaged spectral
measure, with the weak Abel limit. -/
theorem weakAbel_scalar (hR : R.Good) (hac : ACw σ u v) (hP : R.cut.ProfileOf) :
    ∃ d : ℝ → ℝ, (∀ E, 0 < d E) ∧ Measurable d ∧ (∃ K : ℝ, ∀ᵐ E ∂(dosW σ u v), d E ≤ K) ∧ WeakAbel σ u v d := by
  obtain ⟨D, h1, h2, ⟨K, h3⟩, h4⟩ := homog_of_profile hR hac hP
  obtain ⟨d, a1, a2, a3, a4⟩ := isotropy_pos h1 h2 h4
  refine ⟨d, a1, a2, ⟨K, a4.mono fun E hE => ?_⟩, a3⟩
  have h5 := h3 E (Pi.single 0 1)
  have h6 : nsq (Pi.single 0 1 : Fin 3 → ℝ) = 1 := by simp [nsq, Pi.single_apply]
  rwa [hE.2, h6, mul_one, mul_one] at h5

end RunData

end Anderson3D.Diffu
