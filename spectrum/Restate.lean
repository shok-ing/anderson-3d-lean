/-
A restatement of the main theorem with Mathlib definitions only.

This file is not part of the proof, and no module imports it. `Audit.restated` is proved from
`Anderson3D.anderson_main`. Its statement uses the four short definitions at the top of this file
(`L2`, `IsAnderson`, `IsSpectralMeasure`, `signs`) and Mathlib, and none of the project's own
definitions. A reader can judge the statement from these definitions and the two theorems
`restated` and `restated_witness` near the end. The second one shows that the statement is not
vacuous. `restated` leaves out the last clause of `anderson_main` (nonzero spectral projections).

It was written by an AI system in an audit of an earlier copy of this code.
Check: `lake env lean Restate.lean`, after `lake build`.
-/
import Anderson3D.MainTheorem

open MeasureTheory Set
open scoped ENNReal InnerProductSpace

namespace Audit

/-- ℓ²(ℤ³), Mathlib's `lp`. -/
noncomputable abbrev L2 := lp (fun _ : Fin 3 → ℤ => ℂ) 2

/-- `H` acts as `-(sum over the six neighbours) + σ X`. Mathlib vocabulary only. -/
def IsAnderson (σ : ℝ) (X : (Fin 3 → ℤ) → ℝ) (H : L2 →L[ℂ] L2) : Prop :=
  ∀ (ψ : L2) (x : Fin 3 → ℤ),
    (H ψ) x = -(∑ i : Fin 3, (ψ (x + Pi.single i 1) + ψ (x - Pi.single i 1))) + ((σ * X x : ℝ) : ℂ) * ψ x

/-- `μ` is a finite, compactly supported measure whose moments are `⟪ψ, Hⁿ ψ⟫`. -/
def IsSpectralMeasure (H : L2 →L[ℂ] L2) (ψ : L2) (μ : Measure ℝ) : Prop :=
  IsFiniteMeasure μ ∧ (∃ R : ℝ, μ (Icc (-R) R)ᶜ = 0) ∧
    ∀ n : ℕ, ((∫ t, t ^ n ∂μ : ℝ) : ℂ) = ⟪ψ, (H ^ n) ψ⟫_ℂ

/-- Independent fair real signs. -/
noncomputable def signs : Measure ((Fin 3 → ℤ) → ℝ) :=
  Measure.infinitePi fun _ => (2⁻¹ : ℝ≥0∞) • Measure.dirac (1 : ℝ) + (2⁻¹ : ℝ≥0∞) • Measure.dirac (-1 : ℝ)

/-- Compactly supported finite measures are fixed by their moments. -/
theorem moment_unique {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν] {R S : ℝ}
    (hμ : μ (Icc (-R) R)ᶜ = 0) (hν : ν (Icc (-S) S)ᶜ = 0)
    (h : ∀ n : ℕ, ∫ t, t ^ n ∂μ = ∫ t, t ^ n ∂ν) : μ = ν := by
  set M := max R S
  have hμ' : ∀ᵐ t ∂μ, t ∈ Icc (-M) M := by
    have hs : (Icc (-M) M)ᶜ ⊆ (Icc (-R) R)ᶜ := compl_subset_compl.2
      (Icc_subset_Icc (neg_le_neg (le_max_left R S)) (le_max_left R S))
    exact measure_mono_null hs hμ
  have hν' : ∀ᵐ t ∂ν, t ∈ Icc (-M) M := by
    have hs : (Icc (-M) M)ᶜ ⊆ (Icc (-S) S)ᶜ := compl_subset_compl.2
      (Icc_subset_Icc (neg_le_neg (le_max_right R S)) (le_max_right R S))
    exact measure_mono_null hs hν
  have hint : ∀ (ρ : Measure ℝ) [IsFiniteMeasure ρ], (∀ᵐ t ∂ρ, t ∈ Icc (-M) M) →
      ∀ f : ℝ → ℝ, Continuous f → Integrable f ρ := fun ρ _ hρ f hf => by
    obtain ⟨C, hC⟩ := (isCompact_Icc (a := -M) (b := M)).exists_bound_of_continuousOn hf.continuousOn
    exact Integrable.of_bound hf.aestronglyMeasurable C (hρ.mono fun t ht => hC t ht)
  have hpoly : ∀ p : Polynomial ℝ, ∫ t, p.eval t ∂μ = ∫ t, p.eval t ∂ν := fun p => by
    simp only [Polynomial.eval_eq_sum_range]
    rw [integral_finsetSum _ fun i _ => (hint μ hμ' _ (by fun_prop)),
      integral_finsetSum _ fun i _ => (hint ν hν' _ (by fun_prop))]
    exact Finset.sum_congr rfl fun i _ => by rw [integral_const_mul, integral_const_mul, h i]
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun f => ?_
  have hf : Continuous (f : ℝ → ℝ) := f.continuous
  refine eq_of_forall_dist_le fun ε hε => ?_
  set K := μ.real univ + ν.real univ + 1
  have hK : 0 < K := by positivity
  obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn (-M) M f hf.continuousOn (ε / K) (by positivity)
  have key : ∀ (ρ : Measure ℝ) [IsFiniteMeasure ρ], (∀ᵐ t ∂ρ, t ∈ Icc (-M) M) →
      ‖∫ t, (p.eval t - f t) ∂ρ‖ ≤ ε / K * ρ.real univ := fun ρ _ hρ =>
    norm_integral_le_of_norm_le_const (hρ.mono fun t ht => (hp t ht).le)
  have k1 := key μ hμ'
  have k2 := key ν hν'
  rw [integral_sub (hint μ hμ' _ p.continuous) (hint μ hμ' _ hf)] at k1
  rw [integral_sub (hint ν hν' _ p.continuous) (hint ν hν' _ hf), ← hpoly p] at k2
  rw [Real.norm_eq_abs, abs_le] at k1 k2
  have h3 : ε / K * μ.real univ + ε / K * ν.real univ ≤ ε := by
    rw [← mul_add, div_mul_eq_mul_div, div_le_iff₀ hK]
    exact mul_le_mul_of_nonneg_left (by simp [K]) hε.le
  rw [Real.dist_eq, abs_le]
  constructor <;> linarith [k1.1, k1.2, k2.1, k2.2]

open Anderson3D Anderson3D.Operator Anderson3D.VectorSpectral

theorem isAnderson_ham (σ : ℝ) (ω : Config3D) : IsAnderson σ (fun x => signVal (ω x)) (ham3D σ ω) := by
  intro ψ x
  have e1 : unitStep3D 0 = Pi.single 0 1 := by decide
  have e2 : unitStep3D 1 = -Pi.single 0 1 := by decide
  have e3 : unitStep3D 2 = Pi.single 1 1 := by decide
  have e4 : unitStep3D 3 = -Pi.single 1 1 := by decide
  have e5 : unitStep3D 4 = Pi.single 2 1 := by decide
  have e6 : unitStep3D 5 = -Pi.single 2 1 := by decide
  rw [ham3D_apply, Fin.sum_univ_six, Fin.sum_univ_three, e1, e2, e3, e4, e5, e6]
  simp only [sub_neg_eq_add]
  push_cast
  ring

theorem isAnderson_unique {σ : ℝ} {X : (Fin 3 → ℤ) → ℝ} {H K : L2 →L[ℂ] L2}
    (h1 : IsAnderson σ X H) (h2 : IsAnderson σ X K) : H = K := by
  refine ContinuousLinearMap.ext fun ψ => ?_
  ext x
  rw [h1 ψ x, h2 ψ x]

theorem isSpectral_vectorMeasure (σ : ℝ) (ω : Config3D) (ψ : L2) :
    IsSpectralMeasure (ham3D σ ω) ψ (vectorMeasure σ ω ψ) := by
  refine ⟨inferInstance, ⟨6 + |σ|, vectorMeasure_compl_Icc_eq_zero σ ω ψ⟩, fun n => ?_⟩
  have hs := isSelfAdjoint_ham3D σ ω
  have h1 := integral_vectorMeasure σ ω ψ (f := fun t => t ^ n) (by fun_prop)
  have h2 : cfc (fun t : ℝ => t ^ n) (ham3D σ ω) = ham3D σ ω ^ n := cfc_pow_id (ham3D σ ω) n hs
  rw [h2] at h1
  rw [h1]
  refine Complex.ext rfl ?_
  rw [Complex.ofReal_im]
  exact (inner_self_im_eq_zero_of_isSelfAdjoint (hs.pow n) ψ).symm

theorem isSpectral_unique {H : L2 →L[ℂ] L2} {ψ : L2} {μ ν : Measure ℝ}
    (h1 : IsSpectralMeasure H ψ μ) (h2 : IsSpectralMeasure H ψ ν) : μ = ν := by
  obtain ⟨_, ⟨R, hR⟩, a⟩ := h1
  obtain ⟨_, ⟨S, hS⟩, b⟩ := h2
  exact moment_unique hR hS fun n => Complex.ofReal_injective ((a n).trans (b n).symm)

/-- From the conclusion of `anderson_main` to: `μ_ψ` restricted to `(u,v)` is a.c. for every `ψ`. -/
theorem restrict_ac {σ : ℝ} {ω : Config3D} {u v : ℝ}
    (h : range (spectralProj σ ω (measurableSet_Ioo (a := u) (b := v))) ⊆ (acSubspace σ ω : Set Hilb3D))
    (ψ : L2) : (vectorMeasure σ ω ψ).restrict (Ioo u v) ≪ volume := by
  refine Measure.AbsolutelyContinuous.mk fun N hN h0 => ?_
  rw [Measure.restrict_apply hN]
  set I := Ioo u v
  have hI : MeasurableSet I := measurableSet_Ioo
  have hNI := hN.inter hI
  have h0' : volume (N ∩ I) = 0 := measure_mono_null inter_subset_left h0
  rw [vectorMeasure_eq_zero_iff σ ω hNI]
  -- `1_{N∩I} 1_I ψ = 0`
  have h1 : spectralProj σ ω hNI (spectralProj σ ω hI ψ) = 0 :=
    (ac_iff σ ω _).1 (h ⟨ψ, rfl⟩) _ hNI h0'
  -- `1_{N∩I} (1 - 1_I) ψ = 0`
  have h2 : spectralProj σ ω hNI (ψ - spectralProj σ ω hI ψ) = 0 := by
    have e : ψ - spectralProj σ ω hI ψ = spectralProj σ ω hI.compl ψ := by
      have : spectralProj σ ω hI.compl = 1 - spectralProj σ ω hI := by
        refine (spectralProj_unique σ ω hI.compl fun φ => ?_).symm
        change ⟪φ, φ - spectralProj σ ω hI φ⟫_ℂ = _
        rw [inner_sub_right, inner_spectralProj_self, measureReal_compl hI, inner_self_eq_norm_sq_to_K,
          measureReal_def, measureReal_def, vectorMeasure_univ, ENNReal.toReal_ofReal (sq_nonneg _)]
        push_cast; rfl
      rw [this]; rfl
    rw [e]
    have h3 := vectorMeasure_compl_of_range σ ω hI.compl (ψ := spectralProj σ ω hI.compl ψ) ⟨ψ, rfl⟩
    rw [compl_compl] at h3
    exact (vectorMeasure_eq_zero_iff σ ω hNI _).1 (measure_mono_null inter_subset_right h3)
  rw [map_sub, h1, sub_zero] at h2
  exact h2

theorem embedding_signs : MeasurableEmbedding fun (ω : Config3D) (x : Site3D) => signVal (ω x) := by
  have hm : Measurable fun (ω : Config3D) (x : Site3D) => signVal (ω x) :=
    measurable_pi_iff.2 fun x => (measurable_from_top (f := signVal)).comp (measurable_pi_apply x)
  let g : ((Fin 3 → ℤ) → ℝ) → Config3D := fun X x => decide (0 < X x)
  have hg : Measurable g := measurable_pi_iff.2 fun x =>
    measurable_to_bool (by
      have : (fun X : (Fin 3 → ℤ) → ℝ => decide (0 < X x)) ⁻¹' {true} = {X | 0 < X x} := by
        ext X; simp
      rw [this]; exact measurableSet_lt measurable_const (measurable_pi_apply x))
  have hl : Function.LeftInverse g fun (ω : Config3D) (x : Site3D) => signVal (ω x) := fun ω => by
    funext x; cases h : ω x <;> simp [g, signVal, h]
  refine MeasurableEmbedding.of_measurable_inverse hm ?_ hg hl
  have : range (fun (ω : Config3D) (x : Site3D) => signVal (ω x)) =
      {X | (fun x => signVal (g X x)) = X} := by
    ext X; constructor
    · rintro ⟨ω, rfl⟩; exact congrArg (fun ω' : Config3D => fun x => signVal (ω' x)) (hl ω)
    · intro h; exact ⟨g X, h⟩
  rw [this]
  exact measurableSet_eq_fun (hm.comp hg) measurable_id

theorem map_signs : bernoulliMeasure3D.map (fun (ω : Config3D) (x : Site3D) => signVal (ω x)) = signs := by
  rw [bernoulliMeasure3D, Measure.infinitePi_map_pi (f := fun _ => signVal) _ fun _ => measurable_from_top, signs]
  congr 1
  funext _
  rw [bernoulliHalf, Measure.map_add _ _ measurable_from_top, Measure.map_smul, Measure.map_smul,
    Measure.map_dirac' measurable_from_top, Measure.map_dirac' measurable_from_top]
  · simp [signVal]
  all_goals exact measurable_from_top.aemeasurable

/-- **The main theorem in Mathlib vocabulary only.** -/
theorem restated {a b : ℝ} (ha : -6 < a) (hab : a ≤ b) (hb : b < 6) :
    ∃ u v : ℝ, -6 < u ∧ u < a ∧ b < v ∧ v < 6 ∧ ∃ σ₀ : ℝ, 0 < σ₀ ∧ ∀ σ : ℝ, 0 < σ → σ < σ₀ →
      ∀ᵐ X ∂signs,
        (∃ H, IsAnderson σ X H) ∧ ∀ H, IsAnderson σ X H →
          IsSelfAdjoint H ∧ Ioo u v ⊆ spectrum ℝ H ∧
          ∀ ψ : L2, (∃ μ, IsSpectralMeasure H ψ μ) ∧
            ∀ μ, IsSpectralMeasure H ψ μ → μ.restrict (Ioo u v) ≪ volume := by
  obtain ⟨u, v, h1, h2, h3, h4, σ₀, h5, h⟩ := anderson_main ha hab hb
  refine ⟨u, v, h1, h2, h3, h4, σ₀, h5, fun σ g1 g2 => ?_⟩
  rw [← map_signs, embedding_signs.ae_map_iff]
  filter_upwards [h σ g1 g2] with ω hω
  refine ⟨⟨_, isAnderson_ham σ ω⟩, fun H hH => ?_⟩
  obtain rfl := isAnderson_unique hH (isAnderson_ham σ ω)
  refine ⟨isSelfAdjoint_ham3D σ ω, hω.1, fun ψ => ⟨⟨_, isSpectral_vectorMeasure σ ω ψ⟩, fun μ hμ => ?_⟩⟩
  rw [isSpectral_unique hμ (isSpectral_vectorMeasure σ ω ψ)]
  exact restrict_ac hω.2.1 ψ

/-- Not vacuous: some positive disorder and some actual array of signs `±1` satisfy the conclusion. -/
theorem restated_witness : ∃ σ : ℝ, 0 < σ ∧ ∃ X : (Fin 3 → ℤ) → ℝ, (∀ x, X x = 1 ∨ X x = -1) ∧
    ∃ H, IsAnderson σ X H ∧ Icc (-5 : ℝ) 5 ⊆ spectrum ℝ H ∧
      ∀ ψ : L2, ∃ μ, IsSpectralMeasure H ψ μ ∧ μ.restrict (Icc (-5 : ℝ) 5) ≪ volume := by
  obtain ⟨u, v, -, h2, h3, -, σ₀, h5, h⟩ := restated (a := -5) (b := 5) (by norm_num) (by norm_num) (by norm_num)
  have h' := h (σ₀ / 2) (by positivity) (by linarith)
  rw [← map_signs, embedding_signs.ae_map_iff] at h'
  obtain ⟨ω, ⟨H, hH⟩, hω⟩ := h'.exists
  have hsub : Icc (-5 : ℝ) 5 ⊆ Ioo u v := fun t ht => ⟨h2.trans_le ht.1, ht.2.trans_lt h3⟩
  refine ⟨σ₀ / 2, by positivity, fun x => signVal (ω x), fun x => ?_, H, hH, hsub.trans (hω H hH).2.1,
    fun ψ => ?_⟩
  · cases h : ω x <;> simp [signVal, h]
  · obtain ⟨⟨μ, hμ⟩, hac⟩ := (hω H hH).2.2 ψ
    exact ⟨μ, hμ, (Measure.restrict_mono hsub le_rfl).absolutelyContinuous.trans (hac μ hμ)⟩

end Audit

#print axioms Audit.restated
#print axioms Audit.restated_witness

-- Every constant in the statements, unfolding only `Audit.*` definitions, with its module of origin.
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let mut todo : List Name := [``Audit.restated, ``Audit.restated_witness]
  let mut seen : NameSet := {}
  let mut mods : NameSet := {}
  let mut bad : Array Name := #[]
  let mut n : Nat := 0
  while !todo.isEmpty do
    let c := todo.head!; todo := todo.tail!
    if seen.contains c then continue
    seen := seen.insert c
    let some i := env.find? c | throwError "missing {c}"
    let mut e := i.type.getUsedConstants
    if let .defnInfo d := i then
      if (`Audit).isPrefixOf c then e := e ++ d.value.getUsedConstants
    match env.getModuleIdxFor? c with
    | none => todo := e.toList ++ todo          -- declared in this file
    | some k =>
      n := n + 1
      let m := env.header.moduleNames[k]!
      mods := mods.insert m.getRoot
      if m.getRoot == `Anderson3D || m.getRoot == `AndersonTools then bad := bad.push c
  logInfo m!"{n} imported constants in the statements; module roots {mods.toList}; from the package: {bad}"

set_option pp.fullNames true in
#check @Audit.restated_witness
#print spectrum
#print resolventSet
#print MeasureTheory.Measure.AbsolutelyContinuous
#print IsSelfAdjoint
