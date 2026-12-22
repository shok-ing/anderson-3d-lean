import Anderson3D.DiffuFilter

/-!
# Diffusion, analytic part: signed permutations of the axes

`spE π s` is the signed permutation `(x_i) ↦ (s_i x_{π i})` of `ℤ³`, and `spT π s` its transpose on frequencies.

* `hop_spE`: it respects the hopping. With `measurePreserving_relabC` (the law of the potential is invariant) and
  `relab_ham` (`U H(ω) U* = H(Tω)`) this gives `relab_resolvent`, `relab_evol`, `vectorMeasure_relab`.
* `resPhase_spE`: `⟪R φ, U_p R φ⟫` at the moved potential and the moved vector is the value at `(ω, φ)` with
  the frequency `spT π s p`. The site `0` is fixed (`spE_zero`), so nothing moves for `φ = e_0`.
-/

namespace Anderson3D.Diffu

open MeasureTheory Set Filter Topology Anderson3D Anderson3D.Operator Anderson3D.VectorSpectral
open scoped InnerProductSpace ENNReal

noncomputable section

variable {σ : ℝ}

/-! ### General relabellings that respect the hopping -/

lemma relab_symm_apply (e : Site3D ≃ Site3D) (ψ : Hilb3D) : relab e (relab e.symm ψ) = ψ := by
  ext x
  rw [relab_apply, relab_apply, Equiv.symm_symm, Equiv.apply_symm_apply]

lemma relab_resolvent {e : Site3D ≃ Site3D} (he : Hop e) (ω : Config3D) {z : ℂ} (hz : z.im ≠ 0) (ψ : Hilb3D) :
    relab e (resolvent3D σ ω z ψ) = resolvent3D σ (relabC e ω) z (relab e ψ) := by
  refine relab_cfcC he ω (g := fun t : ℝ => ((t : ℂ) - z)⁻¹) ?_ ψ
  refine Continuous.inv₀ (by fun_prop) fun t h => hz ?_
  have h1 := congrArg Complex.im h
  simpa using h1

lemma relab_evol {e : Site3D ≃ Site3D} (he : Hop e) (ω : Config3D) (s : ℝ) (ψ : Hilb3D) :
    relab e (evol σ ω s ψ) = evol σ (relabC e ω) s (relab e ψ) := relab_cfcC he ω (cont_ev s) ψ

/-- The spectral measures move with the potential and the vector. -/
theorem vectorMeasure_relab {e : Site3D ≃ Site3D} (he : Hop e) (ω : Config3D) (ψ : Hilb3D) :
    vectorMeasure σ (relabC e ω) (relab e ψ) = vectorMeasure σ ω ψ := by
  refine vectorMeasure_unique σ ω _ fun f hf => ?_
  rw [integral_vectorMeasure σ _ _ hf, ← relab_cfc he ω hf, LinearIsometry.inner_map_map]

/-- The action on potentials as a measurable equivalence. -/
def relabM (e : Site3D ≃ Site3D) : Config3D ≃ᵐ Config3D where
  toFun := relabC e
  invFun := relabC e.symm
  left_inv ω := funext fun x => by simp [relabC]
  right_inv ω := funext fun x => by simp [relabC]
  measurable_toFun := (measurePreserving_relabC e).measurable
  measurable_invFun := (measurePreserving_relabC e.symm).measurable

/-- Means are invariant; no measurability of `F` is needed. -/
lemma lintegral_relabC (e : Site3D ≃ Site3D) (F : Config3D → ℝ≥0∞) :
    ∫⁻ ω, F (relabC e ω) ∂bernoulliMeasure3D = ∫⁻ ω, F ω ∂bernoulliMeasure3D :=
  (measurePreserving_relabC e).lintegral_comp_emb (relabM e).measurableEmbedding F

/-! ### Signed permutations -/

/-- `(x_i) ↦ (s_i x_{π i})`. -/
def spE (π : Equiv.Perm (Fin 3)) (s : Fin 3 → ℤˣ) : Site3D ≃ Site3D where
  toFun x := fun i => (s i : ℤ) * x (π i)
  invFun y := fun j => (s (π.symm j) : ℤ) * y (π.symm j)
  left_inv x := funext fun j => by simp [← mul_assoc]
  right_inv y := funext fun i => by simp [← mul_assoc]

lemma spE_apply (π : Equiv.Perm (Fin 3)) (s : Fin 3 → ℤˣ) (x : Site3D) (i : Fin 3) :
    spE π s x i = (s i : ℤ) * x (π i) := rfl

lemma spE_symm_apply (π : Equiv.Perm (Fin 3)) (s : Fin 3 → ℤˣ) (y : Site3D) (j : Fin 3) :
    (spE π s).symm y j = (s (π.symm j) : ℤ) * y (π.symm j) := rfl

lemma spE_zero (π : Equiv.Perm (Fin 3)) (s : Fin 3 → ℤˣ) : spE π s 0 = 0 := funext fun i => by simp [spE_apply]

/-- The transpose on frequencies. -/
def spT (π : Equiv.Perm (Fin 3)) (s : Fin 3 → ℤˣ) (ξ : Fin 3 → ℝ) : Fin 3 → ℝ :=
  fun j => ((s (π.symm j) : ℤ) : ℝ) * ξ (π.symm j)

lemma spT_smul (π : Equiv.Perm (Fin 3)) (s : Fin 3 → ℤˣ) (c : ℝ) (ξ : Fin 3 → ℝ) :
    spT π s (c • ξ) = c • spT π s ξ := funext fun j => by simp only [spT, Pi.smul_apply, smul_eq_mul]; ring

lemma dotp_spE (π : Equiv.Perm (Fin 3)) (s : Fin 3 → ℤˣ) (ξ : Fin 3 → ℝ) (x : Site3D) :
    dotp ξ (spE π s x) = dotp (spT π s ξ) x := by
  rw [dotp, dotp, ← Equiv.sum_comp π fun j => spT π s ξ j * (x j : ℝ)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [spE_apply, spT, Equiv.symm_apply_apply]; push_cast; ring

lemma phase_spE (π : Equiv.Perm (Fin 3)) (s : Fin 3 → ℤˣ) (p : Fin 3 → ℝ) (ψ : Hilb3D) :
    phase p (relab (spE π s) ψ) = relab (spE π s) (phase (spT π s p) ψ) := by
  ext x
  rw [phase_apply, relab_apply, relab_apply, phase_apply, pw, pw, ← dotp_spE, Equiv.apply_symm_apply]

/-- The six steps are `±e_i`. -/
lemma sum_steps (F : Site3D → ℂ) :
    ∑ k : Fin 6, F (unitStep3D k) = ∑ i : Fin 3, (F (Pi.single i 1) + F (Pi.single i (-1))) := by
  have h0 : unitStep3D 0 = Pi.single 0 1 := by decide
  have h1 : unitStep3D 1 = Pi.single 0 (-1) := by decide
  have h2 : unitStep3D 2 = Pi.single 1 1 := by decide
  have h3 : unitStep3D 3 = Pi.single 1 (-1) := by decide
  have h4 : unitStep3D 4 = Pi.single 2 1 := by decide
  have h5 : unitStep3D 5 = Pi.single 2 (-1) := by decide
  rw [Fin.sum_univ_six, Fin.sum_univ_three, h0, h1, h2, h3, h4, h5]; ring

lemma spE_symm_single (π : Equiv.Perm (Fin 3)) (s : Fin 3 → ℤˣ) (i : Fin 3) (c : ℤ) :
    (spE π s).symm (Pi.single i c) = Pi.single (π i) ((s i : ℤ) * c) := by
  funext j
  rw [spE_symm_apply]
  by_cases h : j = π i
  · subst h; simp
  · have h2 : π.symm j ≠ i := fun h3 => h (by rw [← h3, Equiv.apply_symm_apply])
    rw [Pi.single_eq_of_ne h, Pi.single_eq_of_ne h2, mul_zero]

/-- **Signed permutations respect the hopping.** -/
theorem hop_spE (π : Equiv.Perm (Fin 3)) (s : Fin 3 → ℤˣ) : Hop (spE π s) := by
  intro f x
  have hsub : ∀ u : Site3D, (spE π s).symm (x - u) = (spE π s).symm x - (spE π s).symm u := fun u => by
    funext j; simp only [spE_symm_apply, Pi.sub_apply]; ring
  simp only [hsub]
  rw [sum_steps fun u => f ((spE π s).symm x - (spE π s).symm u), sum_steps fun u => f ((spE π s).symm x - u)]
  refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) (Equiv.sum_comp π fun i : Fin 3 =>
    f ((spE π s).symm x - (Pi.single i 1 : Site3D)) + f ((spE π s).symm x - (Pi.single i (-1) : Site3D)))
  rw [spE_symm_single, spE_symm_single]
  rcases Int.units_eq_one_or (s i) with h | h
  · rw [h]; simp
  · rw [h]; simp only [Units.val_neg, Units.val_one, mul_one, mul_neg, neg_neg]; exact add_comm _ _

/-- **The law of the potential is invariant under signed permutations.** -/
theorem mp_spE (π : Equiv.Perm (Fin 3)) (s : Fin 3 → ℤˣ) :
    MeasurePreserving (relabC (spE π s)) bernoulliMeasure3D bernoulliMeasure3D := measurePreserving_relabC _

/-- `U H(ω) = H(Tω) U`. -/
theorem ham_spE (π : Equiv.Perm (Fin 3)) (s : Fin 3 → ℤˣ) (ω : Config3D) (ψ : Hilb3D) :
    relab (spE π s) (ham3D σ ω ψ) = ham3D σ (relabC (spE π s) ω) (relab (spE π s) ψ) := relab_ham (hop_spE π s) ω ψ

/-- `U R(z; ω) = R(z; Tω) U`. -/
theorem resolvent_spE (π : Equiv.Perm (Fin 3)) (s : Fin 3 → ℤˣ) (ω : Config3D) {z : ℂ} (hz : z.im ≠ 0) (ψ : Hilb3D) :
    relab (spE π s) (resolvent3D σ ω z ψ) = resolvent3D σ (relabC (spE π s) ω) z (relab (spE π s) ψ) :=
  relab_resolvent (hop_spE π s) ω hz ψ

/-- `U exp(-itH(ω)) = exp(-itH(Tω)) U`. -/
theorem evol_spE (π : Equiv.Perm (Fin 3)) (s : Fin 3 → ℤˣ) (ω : Config3D) (t : ℝ) (ψ : Hilb3D) :
    relab (spE π s) (evol σ ω t ψ) = evol σ (relabC (spE π s) ω) t (relab (spE π s) ψ) := relab_evol (hop_spE π s) ω t ψ

/-- The spectral measure of `Uψ` at `Tω` is that of `ψ` at `ω`. -/
theorem vectorMeasure_spE (π : Equiv.Perm (Fin 3)) (s : Fin 3 → ℤˣ) (ω : Config3D) (ψ : Hilb3D) :
    vectorMeasure σ (relabC (spE π s) ω) (relab (spE π s) ψ) = vectorMeasure σ ω ψ := vectorMeasure_relab (hop_spE π s) ω ψ

/-- **Covariance of the resolvent profile.** -/
theorem resPhase_spE (π : Equiv.Perm (Fin 3)) (s : Fin 3 → ℤˣ) (ω : Config3D) (φ : Hilb3D) (p : Fin 3 → ℝ) (E : ℝ)
    {η : ℝ} (hη : η ≠ 0) :
    resPhase σ (relabC (spE π s) ω) (relab (spE π s) φ) p E η = resPhase σ ω φ (spT π s p) E η := by
  have hz : ((E : ℂ) + η * Complex.I).im ≠ 0 := by simpa using hη
  rw [resPhase, resPhase, ← relab_resolvent (hop_spE π s) ω hz, phase_spE, LinearIsometry.inner_map_map]

/-- Covariance of the profile in time. -/
theorem timePhase_spE (π : Equiv.Perm (Fin 3)) (s : Fin 3 → ℤˣ) (ω : Config3D) (φ : Hilb3D) (p : Fin 3 → ℝ) (t : ℝ) :
    timePhase σ (relabC (spE π s) ω) (relab (spE π s) φ) p t = timePhase σ ω φ (spT π s p) t := by
  rw [timePhase, timePhase, ← relab_evol (hop_spE π s) ω, phase_spE, LinearIsometry.inner_map_map]

lemma relab_spE_site0 (π : Equiv.Perm (Fin 3)) (s : Fin 3 → ℤˣ) :
    relab (spE π s) (siteBasis 0) = siteBasis 0 := by rw [relab_site, spE_zero]

end

end Anderson3D.Diffu
