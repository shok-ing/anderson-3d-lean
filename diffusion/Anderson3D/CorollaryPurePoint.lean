import Anderson3D.CorollaryEigenfunction
import Anderson3D.DiffuFilter

/-!
# Pure point spectrum of `ham3D` in a set of energies

* `eigenvalues σ ω`: the real numbers `E` with `H ψ = E ψ` for some `ψ ≠ 0` in `ℓ²(ℤ³)`; a countable set.
* `ppSubspace σ ω`: the closed span of all eigenvectors.
* `range_subset_pp`: if every polynomially bounded solution with energy in the Borel set `W` is square summable, then
  `1_W(H) ℓ² ⊆ ppSubspace`, that is, the spectrum in `W` is pure point.
-/

namespace Anderson3D.Corollary

open MeasureTheory Set Filter
open Anderson3D Anderson3D.Operator Anderson3D.VectorSpectral Anderson3D.Diffu
open scoped InnerProductSpace ENNReal

noncomputable section

variable (σ : ℝ) (ω : Config3D)

/-- `ψ` satisfies `H ψ = E ψ`. The zero vector is allowed. -/
def IsEigen (E : ℝ) (ψ : Hilb3D) : Prop := ham3D σ ω ψ = (E : ℂ) • ψ

/-- Eigenvalues of `H` in `ℓ²(ℤ³)`. -/
def eigenvalues : Set ℝ := {E | ∃ ψ : Hilb3D, ψ ≠ 0 ∧ IsEigen σ ω E ψ}

/-- **`H_pp(H)`**: the closed linear span of the eigenvectors. -/
def ppSubspace : Submodule ℂ Hilb3D :=
  (Submodule.span ℂ {ψ : Hilb3D | ∃ E : ℝ, IsEigen σ ω E ψ}).topologicalClosure

variable {σ ω}

lemma eigen_orthogonal {E F : ℝ} {φ ψ : Hilb3D} (hφ : IsEigen σ ω E φ) (hψ : IsEigen σ ω F ψ) (h : E ≠ F) :
    ⟪φ, ψ⟫_ℂ = 0 := by
  have h1 : ⟪ham3D σ ω φ, ψ⟫_ℂ = ⟪φ, ham3D σ ω ψ⟫_ℂ :=
    (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.1 (isSelfAdjoint_ham3D σ ω)) φ ψ
  rw [show ham3D σ ω φ = (E : ℂ) • φ from hφ, show ham3D σ ω ψ = (F : ℂ) • ψ from hψ, inner_smul_left,
    inner_smul_right, Complex.conj_ofReal, ← sub_eq_zero, ← sub_mul] at h1
  refine (mul_eq_zero.1 h1).resolve_left ?_
  rw [← Complex.ofReal_sub]
  exact Complex.ofReal_ne_zero.2 (sub_ne_zero.2 h)

lemma IsEigen.smul {E : ℝ} {ψ : Hilb3D} (h : IsEigen σ ω E ψ) (c : ℂ) : IsEigen σ ω E (c • ψ) := by
  unfold IsEigen at h ⊢
  rw [map_smul, h, smul_comm]

/-- `ℓ²` is separable, so there are at most countably many eigenvalues. -/
theorem countable_eigenvalues : (eigenvalues σ ω).Countable := by
  have h : ∀ E : ℝ, ∃ ψ : Hilb3D, E ∈ eigenvalues σ ω → ‖ψ‖ = 1 ∧ IsEigen σ ω E ψ := fun E => by
    by_cases hE : E ∈ eigenvalues σ ω
    · obtain ⟨ψ, h0, h1⟩ := hE
      refine ⟨((‖ψ‖⁻¹ : ℝ) : ℂ) • ψ, fun _ => ⟨?_, h1.smul _⟩⟩
      rw [norm_smul, Complex.norm_real, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 h0)]
    · exact ⟨0, fun h => absurd h hE⟩
  choose v hv using h
  refine PairwiseDisjoint.countable_of_isOpen (s := fun E => Metric.ball (v E) (1 / 2)) ?_
    (fun E _ => Metric.isOpen_ball) (fun E _ => ⟨v E, Metric.mem_ball_self (by norm_num)⟩)
  intro E hE F hF hne
  refine Metric.ball_disjoint_ball ?_
  have h1 := norm_sub_sq (𝕜 := ℂ) (v E) (v F)
  rw [eigen_orthogonal (hv E hE).2 (hv F hF).2 hne, (hv E hE).1, (hv F hF).1, map_zero] at h1
  rw [dist_eq_norm]
  nlinarith [norm_nonneg (v E - v F)]

/-- `1_{E}(H) ψ` satisfies `H φ = E φ`. -/
theorem isEigen_proj (E : ℝ) (ψ : Hilb3D) :
    IsEigen σ ω E (spectralProj σ ω (measurableSet_singleton E) ψ) := by
  set φ := spectralProj σ ω (measurableSet_singleton E) ψ
  have h1 : vectorMeasure σ ω φ {E}ᶜ = 0 := vectorMeasure_compl_of_range σ ω _ ⟨ψ, rfl⟩
  have hc : Continuous fun t : ℝ => t - E := by fun_prop
  have h2 := norm_act_sq σ ω hc φ
  have h3 : ∫ t, (t - E) ^ 2 ∂(vectorMeasure σ ω φ) = 0 := by
    refine integral_eq_zero_of_ae ?_
    filter_upwards [compl_mem_ae_iff.2 h1] with t ht
    have : t = E := by simpa using ht
    rw [this, sub_self]; simp
  rw [h3] at h2
  have h4 := norm_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 h2)
  have h5 := act_sub σ ω (f := fun t => t) (g := fun _ => E) continuous_id continuous_const φ
  rw [h4] at h5
  replace h4 := h5.symm
  unfold act at h4
  rw [cfc_id' ℝ (ham3D σ ω) (isSelfAdjoint_ham3D σ ω), cfc_const E (ham3D σ ω) (isSelfAdjoint_ham3D σ ω),
    Algebra.algebraMap_eq_smul_one, sub_eq_zero] at h4
  unfold IsEigen
  rw [h4]
  change E • φ = (E : ℂ) • φ
  exact (Complex.coe_smul E φ).symm

/-- A vector orthogonal to all eigenvectors has no mass on the set of eigenvalues. -/
lemma vm_eigenvalues_eq_zero {χ : Hilb3D} (h : ∀ E : ℝ, ∀ ψ : Hilb3D, IsEigen σ ω E ψ → ⟪ψ, χ⟫_ℂ = 0) :
    vectorMeasure σ ω χ (eigenvalues σ ω) = 0 := by
  rw [← biUnion_of_singleton (eigenvalues σ ω)]
  refine (measure_biUnion_null_iff countable_eigenvalues).2 fun E _ => ?_
  have h1 := h E _ (isEigen_proj E χ)
  have h2 := inner_spectralProj_self σ ω (measurableSet_singleton E) χ
  rw [← inner_spectralProj_left, h1] at h2
  have h3 : (vectorMeasure σ ω χ).real {E} = 0 := by exact_mod_cast h2.symm
  exact (measureReal_eq_zero_iff).1 h3

/-- If the site vectors have no mass on `W` outside the eigenvalues, the spectrum in `W` is pure point. -/
theorem range_subset_pp_of_null {W : Set ℝ} (hW : MeasurableSet W)
    (h : ∀ x : Site3D, spectralMeasure σ ω x (W \ eigenvalues σ ω) = 0) :
    range (spectralProj σ ω hW) ⊆ (ppSubspace σ ω : Set Hilb3D) := by
  rintro _ ⟨ψ, rfl⟩
  have hm : MeasurableSet (W \ eigenvalues σ ω) := hW.diff countable_eigenvalues.measurableSet
  rw [SetLike.mem_coe, ppSubspace, ← Submodule.orthogonal_orthogonal_eq_closure, Submodule.mem_orthogonal]
  intro χ hχ
  rw [Submodule.mem_orthogonal] at hχ
  have h1 : vectorMeasure σ ω χ (eigenvalues σ ω) = 0 :=
    vm_eigenvalues_eq_zero fun E φ hφ => hχ φ (Submodule.subset_span ⟨E, hφ⟩)
  have h2 := vectorMeasure_eq_zero σ ω hm h χ
  have h3 : vectorMeasure σ ω χ W = 0 := by
    refine measure_mono_null (fun t ht => ?_) (measure_union_null h2 h1)
    by_cases hb : t ∈ eigenvalues σ ω
    · exact Or.inr hb
    · exact Or.inl ⟨ht, hb⟩
  rw [← inner_spectralProj_left, (vectorMeasure_eq_zero_iff σ ω hW χ).1 h3, inner_zero_left]

/-! ## Solutions that are square summable -/

/-- A square summable real solution is an eigenvector. -/
lemma mem_eigenvalues_of_sol {u : Site3D → ℝ} {E : ℝ} (hu : IsSol σ ω u E) (hs : Summable fun x => u x ^ 2)
    {y : Site3D} (hy : u y ≠ 0) : E ∈ eigenvalues σ ω := by
  have hm : Memℓp (fun x => (u x : ℂ)) 2 := by
    refine memℓp_gen ?_
    simpa using hs
  let ψ : Hilb3D := ⟨fun x => (u x : ℂ), hm⟩
  have hψ : ∀ x, ψ x = (u x : ℂ) := fun x => rfl
  refine ⟨ψ, fun h0 => hy ?_, ?_⟩
  · have := hψ y
    rw [h0] at this
    exact Complex.ofReal_eq_zero.1 this.symm
  · unfold IsEigen
    ext x
    rw [ham3D_apply]
    change _ = (E : ℂ) * ψ x
    simp only [hψ]
    exact_mod_cast hu x

/-- The null sets behind `range_subset_pp`. -/
theorem null_of_sol {W : Set ℝ}
    (h : ∀ E ∈ W, ∀ u : Site3D → ℝ, IsSol σ ω u E → (∃ C : ℝ, ∀ x, |u x| ≤ C * gw x) → Summable fun x => u x ^ 2)
    (x : Site3D) : spectralMeasure σ ω x (W \ eigenvalues σ ω) = 0 := by
  rw [← vectorMeasure_siteBasis]
  refine measure_mono_null (fun t ht => ?_) (ae_iff.1 (ae_exists_solution σ ω x))
  rintro ⟨u, h1, h2, h3⟩
  exact ht.2 (mem_eigenvalues_of_sol h3 (h t ht.1 u h3 h2) h1)

/-- **Criterion.** If every real solution of `H u = E u` with `E ∈ W` and at most the growth of `∏ (1 + x_i²)` is
square summable, then the spectrum in `W` is pure point. -/
theorem range_subset_pp {W : Set ℝ} (hW : MeasurableSet W)
    (h : ∀ E ∈ W, ∀ u : Site3D → ℝ, IsSol σ ω u E → (∃ C : ℝ, ∀ x, |u x| ≤ C * gw x) → Summable fun x => u x ^ 2) :
    range (spectralProj σ ω hW) ⊆ (ppSubspace σ ω : Set Hilb3D) := by
  exact range_subset_pp_of_null hW (null_of_sol h)

/-- If the spectrum in `W` is pure point and `1_B(H) ≠ 0` for some Borel `B ⊆ W`, then `B` contains an eigenvalue. -/
theorem exists_eigenvalue {W B : Set ℝ} (hB : MeasurableSet B) (hBW : B ⊆ W)
    (h : ∀ x : Site3D, spectralMeasure σ ω x (W \ eigenvalues σ ω) = 0) (h0 : spectralProj σ ω hB ≠ 0) :
    ∃ E ∈ B, E ∈ eigenvalues σ ω := by
  by_contra hn
  push Not at hn
  refine h0 (ContinuousLinearMap.ext fun ψ => ?_)
  refine (vectorMeasure_eq_zero_iff σ ω hB ψ).1 (vectorMeasure_eq_zero σ ω hB (fun x => ?_) ψ)
  have hs : B ⊆ W \ eigenvalues σ ω := fun t ht => ⟨hBW ht, hn t ht⟩
  exact measure_mono_null hs (h x)

/-- Where the spectrum is pure point, vectors of the absolutely continuous subspace have no component. -/
theorem proj_ac_eq_zero {W : Set ℝ} (hW : MeasurableSet W)
    (h : ∀ x : Site3D, spectralMeasure σ ω x (W \ eigenvalues σ ω) = 0) {ψ : Hilb3D} (hψ : ψ ∈ acSubspace σ ω) :
    spectralProj σ ω hW ψ = 0 := by
  refine (vectorMeasure_eq_zero_iff σ ω hW ψ).1 ?_
  have h1 := vectorMeasure_eq_zero σ ω (hW.diff countable_eigenvalues.measurableSet) h ψ
  have h2 : vectorMeasure σ ω ψ (eigenvalues σ ω) = 0 :=
    (mem_acSubspace σ ω).1 hψ (countable_eigenvalues.measure_zero volume)
  refine measure_mono_null (fun t ht => ?_) (measure_union_null h1 h2)
  by_cases hb : t ∈ eigenvalues σ ω
  · exact Or.inr hb
  · exact Or.inl ⟨ht, hb⟩

/-! ## No eigenvalues where the spectrum is absolutely continuous -/

/-- The spectral measure of an eigenvector sits at its eigenvalue. -/
lemma vm_eigen {E : ℝ} {ψ : Hilb3D} (h : IsEigen σ ω E ψ) : vectorMeasure σ ω ψ {E}ᶜ = 0 := by
  have hc : Continuous fun t : ℝ => t - E := by fun_prop
  have h2 := norm_act_sq σ ω hc ψ
  have h5 := act_sub σ ω (f := fun t => t) (g := fun _ => E) continuous_id continuous_const ψ
  have h6 : act σ ω (fun t => t) ψ - act σ ω (fun _ => E) ψ = 0 := by
    unfold act
    rw [cfc_id' ℝ (ham3D σ ω) (isSelfAdjoint_ham3D σ ω), cfc_const E (ham3D σ ω) (isSelfAdjoint_ham3D σ ω),
      Algebra.algebraMap_eq_smul_one, sub_eq_zero, show ham3D σ ω ψ = (E : ℂ) • ψ from h]
    exact Complex.coe_smul E ψ
  rw [h5, h6, norm_zero, zero_pow two_ne_zero] at h2
  have h7 := (integral_eq_zero_iff_of_nonneg (fun t => sq_nonneg _)
    ((memLp_cont σ ω hc ψ).integrable_sq)).1 h2.symm
  refine measure_mono_null (fun t ht => ?_) (ae_iff.1 h7)
  intro h8
  exact ht (sub_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 h8))

/-- If `1_B(H) ℓ² ⊆ H_ac`, there is no eigenvalue in `B`. -/
theorem no_eigenvalue {B : Set ℝ} (hB : MeasurableSet B)
    (h : range (spectralProj σ ω hB) ⊆ (acSubspace σ ω : Set Hilb3D)) {E : ℝ} (hE : E ∈ B) :
    E ∉ eigenvalues σ ω := by
  rintro ⟨ψ, h0, h1⟩
  have h2 := vm_eigen h1
  have h3 : vectorMeasure σ ω ψ Bᶜ = 0 :=
    measure_mono_null (compl_subset_compl.2 (singleton_subset_iff.2 hE)) h2
  have h4 := norm_sub_spectralProj σ ω hB ψ
  rw [(vectorMeasure_eq_zero_iff σ ω hB.compl ψ).1 h3, norm_zero, norm_eq_zero, sub_eq_zero] at h4
  have h5 : vectorMeasure σ ω ψ {E} = 0 := (mem_acSubspace σ ω).1 (h ⟨ψ, h4⟩) Real.volume_singleton
  have h6 := vectorMeasure_univ σ ω ψ
  rw [← union_compl_self {E}, measure_union_null h5 h2] at h6
  have h7 := ENNReal.ofReal_eq_zero.1 h6.symm
  exact h0 (norm_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 (le_antisymm h7 (sq_nonneg _))))

end

end Anderson3D.Corollary
