/-
Restatements of the main theorems with Mathlib definitions only.

This file is not part of the proof, and no module imports it. The statements use the short definitions
at the top of this file and Mathlib, and none of the project's own definitions. A reader can judge them
from these definitions and the four theorems near the end:

* `Audit.restated`: the limit law, proved from `DiffuSketch.diffusion_main`;
* `Audit.restated_witness`: every window contains packets of norm one, so the first statement is not
  vacuous. It is proved from `DiffuSketch.diffusion_finite`;
* `Audit.restated_exact`: the limit law, the exact growth of the second moment for smooth packets, and
  the conductivity, with one `D`. It is proved from `Anderson3D.Exact.exact_diffusion`;
* `Audit.restated_exact_witness`: the smooth packet `F(H) δ₀` is not almost surely zero if `F ≠ 0`.

It was written by an AI system. Parts are taken from audits of earlier copies of this code.
Check: `lake env lean Restate.lean`, after `lake build`.
-/
import Anderson3D.DiffuFinalFin
import Anderson3D.ExactMeanSquare

open MeasureTheory Set Filter Topology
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

/-- `ψ` is a random vector with energies in `(u, v)`. For almost every array of signs `X`, `H X` is the
Anderson operator, `μ X` is the spectral measure of `ψ X`, and `μ X` has no mass outside `(u, v)`. -/
def IsPacket (σ u v : ℝ) (H : ((Fin 3 → ℤ) → ℝ) → L2 →L[ℂ] L2) (ψ : ((Fin 3 → ℤ) → ℝ) → L2)
    (μ : ((Fin 3 → ℤ) → ℝ) → Measure ℝ) : Prop :=
  AEStronglyMeasurable ψ signs ∧
    ∀ᵐ X ∂signs, IsAnderson σ X (H X) ∧ IsSpectralMeasure (H X) (ψ X) (μ X) ∧ μ X (Ioo u v)ᶜ = 0

/-- A smooth function of the energy with compact support in `(u, v)`. -/
def IsSmooth (u v : ℝ) (F : ℝ → ℂ) : Prop :=
  ContDiff ℝ (⊤ : ℕ∞) F ∧ HasCompactSupport F ∧ tsupport F ⊆ Ioo u v

/-- `F(a)` for a self-adjoint element `a` of a C*-algebra, here a bounded operator on ℓ²(ℤ³): Mathlib's continuous
functional calculus for the real and the imaginary part of `F`. -/
noncomputable def fn {A : Type*} [CStarAlgebra A] (F : ℝ → ℂ) (a : A) : A :=
  cfc (fun t : ℝ => (F t).re) a + Complex.I • cfc (fun t : ℝ => (F t).im) a

/-- The smooth packet `∑ j, F j (H) (w j)`. -/
noncomputable def smoothPacket {n : ℕ} (F : Fin n → ℝ → ℂ) (w : Fin n → L2) (H : L2 →L[ℂ] L2) : L2 :=
  ∑ j, fn (F j) H (w j)

/-- The unit vector at the site `0`. -/
noncomputable def origin : L2 := lp.single 2 0 (1 : ℂ)

/-- `V` acts as the velocity `i [H, ℓ·x]` in the direction `ℓ`. The potential commutes with `ℓ·x`, so only the hopping enters. -/
def IsVelocity (ℓ : Fin 3 → ℝ) (V : L2 →L[ℂ] L2) : Prop :=
  ∀ (ψ : L2) (x : Fin 3 → ℤ),
    (V ψ) x = Complex.I * ∑ i : Fin 3, (ℓ i : ℂ) * (ψ (x - Pi.single i 1) - ψ (x + Pi.single i 1))

/-- The resolvent `(H - z)⁻¹`, and its imaginary part `(R - R*) / (2 i)`. -/
noncomputable def green (H : L2 →L[ℂ] L2) (z : ℂ) : L2 →L[ℂ] L2 := Ring.inverse (H - z • 1)

noncomputable def imGreen (H : L2 →L[ℂ] L2) (z : ℂ) : L2 →L[ℂ] L2 :=
  (2 * Complex.I)⁻¹ • (green H z - star (green H z))

/-- The averaged Kubo-Greenwood conductivity `π⁻¹ 𝔼 ⟪δ₀, V (Im R) V (Im R) δ₀⟫` at the energy `E` with broadening `η`. -/
noncomputable def conductivity (H : ((Fin 3 → ℤ) → ℝ) → L2 →L[ℂ] L2) (V : L2 →L[ℂ] L2) (E η : ℝ) : ℂ :=
  (Real.pi : ℂ)⁻¹ *
    ∫ X, ⟪origin, V (imGreen (H X) (E + η * Complex.I) (V (imGreen (H X) (E + η * Complex.I) origin)))⟫_ℂ ∂signs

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

/-- The signs as an array of truth values. -/
noncomputable def unsign (X : (Fin 3 → ℤ) → ℝ) : Config3D := fun x => decide (0 < X x)

theorem measurable_unsign : Measurable unsign := measurable_pi_iff.2 fun x =>
  measurable_to_bool (by
    have : (fun X : (Fin 3 → ℤ) → ℝ => unsign X x) ⁻¹' {true} = {X | 0 < X x} := by
      ext X; simp [unsign]
    rw [this]; exact measurableSet_lt measurable_const (measurable_pi_apply x))

theorem unsign_signVal (ω : Config3D) : (unsign fun x => signVal (ω x)) = ω := by
  funext x; cases h : ω x <;> simp [unsign, signVal, h]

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

section Evolution

open Anderson3D.Diffu

lemma cfcC_sum (ω : Config3D) (σ s : ℝ) (n : ℕ) :
    cfcC (fun l : ℝ => ∑ m ∈ Finset.range n, (-(Complex.I * (s : ℂ) * (l : ℂ))) ^ m / (m.factorial : ℂ)) (ham3D σ ω) =
      ∑ m ∈ Finset.range n, ((m.factorial : ℂ)⁻¹) • ((-(Complex.I * (s : ℂ))) • ham3D σ ω) ^ m := by
  have hH := isSelfAdjoint_ham3D σ ω
  have hl : cfcC (fun l : ℝ => -(Complex.I * (s : ℂ) * (l : ℂ))) (ham3D σ ω) = (-(Complex.I * (s : ℂ))) • ham3D σ ω := by
    have e : (fun l : ℝ => -(Complex.I * (s : ℂ) * (l : ℂ))) = fun l => (fun _ : ℝ => -(Complex.I * (s : ℂ))) l * (l : ℂ) := by
      funext l; ring
    rw [e, cfcC_mul (g₁ := fun _ : ℝ => -(Complex.I * (s : ℂ))) (g₂ := fun l : ℝ => (l : ℂ))
      continuousOn_const Complex.continuous_ofReal.continuousOn, cfcC_const _ hH, cfcC_id hH, smul_mul_assoc, one_mul]
  have hp : ∀ m : ℕ, cfcC (fun l : ℝ => (-(Complex.I * (s : ℂ) * (l : ℂ))) ^ m) (ham3D σ ω) =
      ((-(Complex.I * (s : ℂ))) • ham3D σ ω) ^ m := fun m => by
    induction m with
    | zero => simp only [pow_zero]; rw [cfcC_const 1 hH, one_smul]
    | succ m ih =>
      simp only [pow_succ]
      rw [cfcC_mul (g₁ := fun l : ℝ => (-(Complex.I * (s : ℂ) * (l : ℂ))) ^ m) (g₂ := fun l : ℝ => -(Complex.I * (s : ℂ) * (l : ℂ)))
        (Continuous.continuousOn (by fun_prop)) (Continuous.continuousOn (by fun_prop)), ih, hl]
  induction n with
  | zero => simp only [Finset.range_zero, Finset.sum_empty]; rw [cfcC_const 0 hH]; exact zero_smul ℂ (1 : Op3D)
  | succ n ih =>
    simp only [Finset.sum_range_succ]
    rw [cfcC_add (g₁ := fun l : ℝ => ∑ m ∈ Finset.range n, (-(Complex.I * (s : ℂ) * (l : ℂ))) ^ m / (m.factorial : ℂ))
      (g₂ := fun l : ℝ => (-(Complex.I * (s : ℂ) * (l : ℂ))) ^ n / (n.factorial : ℂ))
      (Continuous.continuousOn (by fun_prop)) (Continuous.continuousOn (by fun_prop)), ih]
    congr 1
    have e : (fun l : ℝ => (-(Complex.I * (s : ℂ) * (l : ℂ))) ^ n / (n.factorial : ℂ)) =
        fun l => (fun _ : ℝ => ((n.factorial : ℂ)⁻¹)) l * (-(Complex.I * (s : ℂ) * (l : ℂ))) ^ n := by
      funext l; rw [div_eq_inv_mul]
    rw [e, cfcC_mul (g₁ := fun _ : ℝ => ((n.factorial : ℂ)⁻¹)) (g₂ := fun l : ℝ => (-(Complex.I * (s : ℂ) * (l : ℂ))) ^ n)
      continuousOn_const (Continuous.continuousOn (by fun_prop)), cfcC_const _ hH, hp, smul_mul_assoc, one_mul]

/-- **`evol` is the exponential series of `-i s H`** in the operator norm. -/
theorem evol_eq_exp (σ : ℝ) (ω : Config3D) (s : ℝ) :
    evol σ ω s = NormedSpace.exp ((-(Complex.I * (s : ℂ))) • ham3D σ ω) := by
  set A : Op3D := (-(Complex.I * (s : ℂ))) • ham3D σ ω
  have h1 : Tendsto (fun n => ∑ m ∈ Finset.range n, ((m.factorial : ℂ)⁻¹) • A ^ m) atTop (𝓝 (NormedSpace.exp A)) :=
    (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) A).tendsto_sum_nat
  refine tendsto_nhds_unique ?_ h1
  set M : ℝ := |s| * (6 + |σ|)
  have hM : 0 ≤ M := by positivity
  have h2 : Tendsto (fun n : ℕ => M ^ n / (n.factorial : ℝ) * 2) atTop (𝓝 0) := by
    simpa using (FloorSemiring.tendsto_pow_div_factorial_atTop M).mul_const 2
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ h2
  filter_upwards [eventually_ge_atTop ⌈2 * M⌉₊] with n hn
  rw [← cfcC_sum, norm_sub_rev, evol, ← cfcC_sub (g₁ := fun l : ℝ => Complex.exp (-(Complex.I * (s : ℂ) * (l : ℂ))))
    (g₂ := fun l : ℝ => ∑ m ∈ Finset.range n, (-(Complex.I * (s : ℂ) * (l : ℂ))) ^ m / (m.factorial : ℂ))
    (Continuous.continuousOn (by fun_prop)) (Continuous.continuousOn (by fun_prop))]
  refine norm_cfcC_le (Continuous.continuousOn (by fun_prop)) (by positivity) fun l hl => ?_
  have h3 : ‖-(Complex.I * (s : ℂ) * (l : ℂ))‖ ≤ M := by
    rw [norm_neg, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (abs_le.2 (spectrum_ham3D_subset σ ω hl)) (abs_nonneg _)
  refine (Complex.exp_bound' ?_).trans ?_
  · have h4 : 2 * M ≤ n := (Nat.le_ceil _).trans (by exact_mod_cast hn)
    rw [div_le_iff₀ (by positivity)]
    push_cast
    linarith
  · gcongr

end Evolution

open Anderson3D.Diffu

lemma mem_range_of_compl {σ u v : ℝ} {ω : Config3D} {ψ : L2} (h : vectorMeasure σ ω ψ (Ioo u v)ᶜ = 0) :
    ψ ∈ range (spectralProj σ ω (measurableSet_Ioo (a := u) (b := v))) := by
  have h2 := norm_sub_spectralProj σ ω (measurableSet_Ioo (a := u) (b := v)) ψ
  rw [(vectorMeasure_eq_zero_iff σ ω measurableSet_Ioo.compl _).1 h, norm_zero, norm_eq_zero, sub_eq_zero] at h2
  exact ⟨_, h2⟩

/-- The limit law of the project in the vocabulary of this file. -/
theorem law_of_diffuses {σ u v : ℝ} {D : ℝ → ℝ} (d3 : DiffuSketch.DiffusesOn σ u v D) :
    ∀ H ψ μ, IsPacket σ u v H ψ μ →
      ∀ Φ : (Fin 3 → ℝ) → ℝ, Continuous Φ → (∃ B, ∀ y, |Φ y| ≤ B) → ∀ ε : ℝ, 0 < ε →
        Tendsto (fun T : ℝ => signs {X | ε ≤
          |(∑' x : Fin 3 → ℤ, ‖NormedSpace.exp ((-(Complex.I * (T : ℂ))) • H X) (ψ X) x‖ ^ 2 *
              Φ (fun i => (x i : ℝ) / √T)) -
            ∫ E, (∫ y : Fin 3 → ℝ, Φ y * ((4 * Real.pi * D E) ^ (-(3 / 2) : ℝ) *
              Real.exp (-(∑ i, y i ^ 2) / (4 * D E)))) ∂(μ X)|}) atTop (𝓝 0) := by
  intro H ψ μ ⟨p1, p2⟩ Φ hΦ hB ε hε
  rw [← map_signs, embedding_signs.ae_map_iff] at p2
  rw [← map_signs] at p1
  have q1 : AEStronglyMeasurable (fun ω : Config3D => ψ fun x => signVal (ω x)) bernoulliMeasure3D :=
    p1.comp_measurable embedding_signs.measurable
  have q2 : ∀ᵐ ω ∂bernoulliMeasure3D, H (fun x => signVal (ω x)) = ham3D σ ω ∧
      μ (fun x => signVal (ω x)) = vectorMeasure σ ω (ψ fun x => signVal (ω x)) ∧
      vectorMeasure σ ω (ψ fun x => signVal (ω x)) (Ioo u v)ᶜ = 0 := by
    filter_upwards [p2] with ω ⟨r1, r2, r3⟩
    have e := isAnderson_unique r1 (isAnderson_ham σ ω)
    rw [e] at r2
    have e2 := isSpectral_unique r2 (isSpectral_vectorMeasure σ ω _)
    exact ⟨e, e2, e2 ▸ r3⟩
  refine (d3 _ q1 (q2.mono fun ω hω => mem_range_of_compl hω.2.2) Φ hΦ hB ε hε).congr fun T => ?_
  rw [← map_signs, embedding_signs.map_apply]
  refine measure_congr ?_
  filter_upwards [q2] with ω ⟨e1, e2, _⟩
  refine propext ?_
  have e3 : ∀ x : Fin 3 → ℤ, spos T x = fun i => (x i : ℝ) / √T := fun x =>
    funext fun i => by rw [spos, div_eq_inv_mul]
  change (ε ≤ |(∑' x : Site3D, ‖evol σ ω T (ψ fun x => signVal (ω x)) x‖ ^ 2 * Φ (spos T x)) - _|) ↔
    (ε ≤ |(∑' x : Fin 3 → ℤ, ‖NormedSpace.exp ((-(Complex.I * (T : ℂ))) • H fun x => signVal (ω x))
      (ψ fun x => signVal (ω x)) x‖ ^ 2 * Φ (fun i => (x i : ℝ) / √T)) - _|)
  rw [e1, e2, ← evol_eq_exp]
  simp only [e3]
  rfl

/-- **The main theorem in Mathlib vocabulary only.** The time evolution is the exponential series of
`-i T H` in the operator norm. The limit is taken for each packet and each test function separately, in
probability with respect to the signs. -/
theorem restated {a b : ℝ} (ha : -6 < a) (hab : a ≤ b) (hb : b < 6) :
    ∃ u v : ℝ, -6 < u ∧ u < a ∧ b < v ∧ v < 6 ∧ ∃ σ₀ : ℝ, 0 < σ₀ ∧ ∀ σ : ℝ, 0 < σ → σ < σ₀ →
      ∃ D : ℝ → ℝ, Measurable D ∧ (∀ E, 0 < D E) ∧
        ∀ H ψ μ, IsPacket σ u v H ψ μ →
          ∀ Φ : (Fin 3 → ℝ) → ℝ, Continuous Φ → (∃ B, ∀ y, |Φ y| ≤ B) → ∀ ε : ℝ, 0 < ε →
            Tendsto (fun T : ℝ => signs {X | ε ≤
              |(∑' x : Fin 3 → ℤ, ‖NormedSpace.exp ((-(Complex.I * (T : ℂ))) • H X) (ψ X) x‖ ^ 2 *
                  Φ (fun i => (x i : ℝ) / √T)) -
                ∫ E, (∫ y : Fin 3 → ℝ, Φ y * ((4 * Real.pi * D E) ^ (-(3 / 2) : ℝ) *
                  Real.exp (-(∑ i, y i ^ 2) / (4 * D E)))) ∂(μ X)|}) atTop (𝓝 0) := by
  obtain ⟨u, v, h1, h2, h3, h4, σ₀, h5, h⟩ := DiffuSketch.diffusion_main a b ha hab hb
  refine ⟨u, v, h1, h2, h3, h4, σ₀, h5, fun σ g1 g2 => ?_⟩
  obtain ⟨D, d1, d2, d3⟩ := h σ g1 g2
  exact ⟨D, d1, d2, law_of_diffuses d3⟩

/-- Not vacuous: for small disorder every window in `(-6, 6)` contains a packet of norm one. -/
theorem restated_witness {u v : ℝ} (hu : -6 < u) (huv : u < v) (hv : v < 6) :
    ∃ σ₁ : ℝ, 0 < σ₁ ∧ ∀ σ : ℝ, 0 < σ → σ < σ₁ →
      ∃ H ψ μ, IsPacket σ u v H ψ μ ∧ ∀ᵐ X ∂signs, ‖ψ X‖ = 1 := by
  obtain ⟨u', v', -, h2, h3, -, σ₁, h5, h⟩ := DiffuSketch.diffusion_finite u v hu huv.le hv
  refine ⟨σ₁, h5, fun σ g1 g2 => ?_⟩
  obtain ⟨D, K, -, -, -, -, d⟩ := h σ g1 g2
  obtain ⟨ψ, p1, p2, -, p4, -⟩ := d u v h2.le huv h3.le
  refine ⟨fun X => ham3D σ (unsign X), fun X => ψ (unsign X), fun X => vectorMeasure σ (unsign X) (ψ (unsign X)),
    ⟨(p1.comp measurable_unsign).aestronglyMeasurable, ?_⟩, ?_⟩
  · rw [← map_signs, embedding_signs.ae_map_iff]
    refine Eventually.of_forall fun ω => ?_
    simp only [unsign_signVal]
    exact ⟨isAnderson_ham σ ω, isSpectral_vectorMeasure σ ω _,
      vectorMeasure_compl_of_range σ ω measurableSet_Ioo (p2 ω)⟩
  · rw [← map_signs, embedding_signs.ae_map_iff]
    simp only [unsign_signVal]
    exact p4

section Exact

open Anderson3D.Exact Anderson3D.Corollary

theorem fn_eq (F : ℝ → ℂ) (σ : ℝ) (ω : Config3D) : fn F (ham3D σ ω) = cfcC F (ham3D σ ω) := rfl

lemma ae_ham {σ : ℝ} {H : ((Fin 3 → ℤ) → ℝ) → L2 →L[ℂ] L2} (hH : ∀ᵐ X ∂signs, IsAnderson σ X (H X)) :
    ∀ᵐ ω ∂bernoulliMeasure3D, H (fun x => signVal (ω x)) = ham3D σ ω := by
  rw [← map_signs, embedding_signs.ae_map_iff] at hH
  exact hH.mono fun ω h => isAnderson_unique h (isAnderson_ham σ ω)

lemma mem_finSupp {w : L2} (h : {x | w x ≠ 0}.Finite) : w ∈ FinSupp := by
  have e : w = ∑ x ∈ h.toFinset, w x • siteBasis x := by
    ext y
    rw [lp.coeFn_sum, Finset.sum_apply]
    simp only [lp.coeFn_smul, Pi.smul_apply, siteBasis_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq]
    by_cases hy : w y = 0
    · simp [hy]
    · simp [hy]
  rw [e]
  exact Submodule.sum_mem _ fun x _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨x, rfl⟩)

lemma isVelocity_unique {ℓ : Fin 3 → ℝ} {V : L2 →L[ℂ] L2} (h : IsVelocity ℓ V) : V = vel ℓ := by
  refine ContinuousLinearMap.ext fun ψ => ?_
  ext x
  have e1 : unitStep3D 0 = Pi.single 0 1 := by decide
  have e2 : unitStep3D 1 = -Pi.single 0 1 := by decide
  have e3 : unitStep3D 2 = Pi.single 1 1 := by decide
  have e4 : unitStep3D 3 = -Pi.single 1 1 := by decide
  have e5 : unitStep3D 4 = Pi.single 2 1 := by decide
  have e6 : unitStep3D 5 = -Pi.single 2 1 := by decide
  have l1 : ∀ i : Fin 3, lx ℓ (Pi.single i 1) = ℓ i := fun i => by
    rw [lx, Finset.sum_eq_single i (fun k _ hk => by rw [Pi.single_eq_of_ne hk, Int.cast_zero, mul_zero])
      (fun h => absurd (Finset.mem_univ i) h), Pi.single_eq_same, Int.cast_one, mul_one]
  rw [h ψ x, vel_apply, Fin.sum_univ_six, Fin.sum_univ_three, e1, e2, e3, e4, e5, e6]
  simp only [lx_neg, l1, sub_neg_eq_add]
  push_cast
  ring

lemma green_eq (σ : ℝ) (ω : Config3D) {z : ℂ} (hz : 0 < z.im) : green (ham3D σ ω) z = resolvent3D σ ω z :=
  Ring.inverse_unit (⟨ham3D σ ω - z • 1, resolvent3D σ ω z, ham3D_sub_smul_mul_resolvent3D σ ω hz,
    resolvent3D_mul_ham3D_sub_smul σ ω hz⟩ : (L2 →L[ℂ] L2)ˣ)

/-- **Diffusion, exact growth and conductivity in Mathlib vocabulary only**, on every window `(u, v)` with
`-6 < u < v < 6`, for one deterministic `D` with `0 < D ≤ K` and one density `ρ`:

1. `ρ` is the density of the averaged spectral measure of `δ₀` on the window;
2. the limit law for every packet, in probability;
3. for every smooth packet `ψ = ∑ j, F j (H) (w j)`, with fixed vectors `w j` of finite support, the second moment of
   the position is finite for large times almost surely, and divided by `T` it converges to `6 ∫ D dμ` in the mean;
4. the averaged conductivity converges to `|ℓ|² ρ D` in `L¹(K', dE)` for compact `K'` in the window. -/
theorem restated_exact {u v : ℝ} (hu : -6 < u) (huv : u < v) (hv : v < 6) :
    ∃ σ₀ : ℝ, 0 < σ₀ ∧ ∀ σ : ℝ, 0 < σ → σ < σ₀ →
      ∃ (D ρ : ℝ → ℝ) (K : ℝ), Measurable D ∧ (∀ E, 0 < D E ∧ D E ≤ K) ∧ Measurable ρ ∧ (∀ E, 0 ≤ ρ E) ∧
        ∀ H : ((Fin 3 → ℤ) → ℝ) → L2 →L[ℂ] L2, (∀ᵐ X ∂signs, IsAnderson σ X (H X)) →
          (∀ m : ((Fin 3 → ℤ) → ℝ) → Measure ℝ, (∀ᵐ X ∂signs, IsSpectralMeasure (H X) origin (m X)) →
            ∀ B : Set ℝ, MeasurableSet B → B ⊆ Ioo u v →
              ∫⁻ X, m X B ∂signs = ∫⁻ E in B, ENNReal.ofReal (ρ E)) ∧
          (∀ ψ μ, IsPacket σ u v H ψ μ →
            ∀ Φ : (Fin 3 → ℝ) → ℝ, Continuous Φ → (∃ B, ∀ y, |Φ y| ≤ B) → ∀ ε : ℝ, 0 < ε →
              Tendsto (fun T : ℝ => signs {X | ε ≤
                |(∑' x : Fin 3 → ℤ, ‖NormedSpace.exp ((-(Complex.I * (T : ℂ))) • H X) (ψ X) x‖ ^ 2 *
                    Φ (fun i => (x i : ℝ) / √T)) -
                  ∫ E, (∫ y : Fin 3 → ℝ, Φ y * ((4 * Real.pi * D E) ^ (-(3 / 2) : ℝ) *
                    Real.exp (-(∑ i, y i ^ 2) / (4 * D E)))) ∂(μ X)|}) atTop (𝓝 0)) ∧
          (∀ (n : ℕ) (F : Fin n → ℝ → ℂ) (w : Fin n → L2) (μ : ((Fin 3 → ℤ) → ℝ) → Measure ℝ),
            (∀ j, IsSmooth u v (F j)) → (∀ j, {x | w j x ≠ 0}.Finite) →
            (∀ᵐ X ∂signs, IsSpectralMeasure (H X) (smoothPacket F w (H X)) (μ X)) →
              (∀ᶠ T : ℝ in atTop, ∀ᵐ X ∂signs, Summable fun x : Fin 3 → ℤ =>
                ‖NormedSpace.exp ((-(Complex.I * (T : ℂ))) • H X) (smoothPacket F w (H X)) x‖ ^ 2 * ∑ i, (x i : ℝ) ^ 2) ∧
              Tendsto (fun T : ℝ => ∫⁻ X, ‖T⁻¹ * (∑' x : Fin 3 → ℤ,
                ‖NormedSpace.exp ((-(Complex.I * (T : ℂ))) • H X) (smoothPacket F w (H X)) x‖ ^ 2 * ∑ i, (x i : ℝ) ^ 2) -
                  6 * ∫ E, D E ∂(μ X)‖ₑ ∂signs) atTop (𝓝 0)) ∧
          ∀ (ℓ : Fin 3 → ℝ) (V : L2 →L[ℂ] L2), IsVelocity ℓ V → ∀ K' : Set ℝ, IsCompact K' → K' ⊆ Ioo u v →
            Tendsto (fun η : ℝ => ∫⁻ E in K', ‖conductivity H V E η - (((∑ i, ℓ i ^ 2) * (ρ E * D E) : ℝ) : ℂ)‖ₑ)
              (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨σ₀, h0, h⟩ := exact_diffusion u v hu huv hv
  refine ⟨σ₀, h0, fun σ g1 g2 => ?_⟩
  obtain ⟨hac, D, K, d1, d2, d3, ⟨d4, d5⟩, -, -⟩ := h σ g1 g2
  refine ⟨D, rhoW σ u v, K, d1, d2, (Measure.measurable_rnDeriv _ _).ennreal_toReal, fun _ => ENNReal.toReal_nonneg,
    fun H hH => ?_⟩
  have q := ae_ham hH
  refine ⟨fun m hm B hB hBs => ?_, fun ψ μ hp => law_of_diffuses d3 H ψ μ hp, fun n F w μ hF hw hμ => ?_,
    fun ℓ V hV K' hK' hs => ?_⟩
  · rw [← map_signs, embedding_signs.ae_map_iff] at hm
    rw [← map_signs, embedding_signs.lintegral_map, ← withDensity_apply _ hB, rho_density hac, dosW,
      Measure.restrict_apply hB, inter_eq_self_of_subset_left hBs, dosMeasure_apply σ 0 hB]
    refine lintegral_congr_ae ?_
    filter_upwards [q, hm] with ω e1 e2
    rw [e1] at e2
    rw [isSpectral_unique e2 (isSpectral_vectorMeasure σ ω _), ← vectorMeasure_siteBasis]
    rfl
  · have hF' : ∀ j, SmoothFilter u v (F j) := fun j => ⟨(hF j).1, (hF j).2.1, (hF j).2.2⟩
    have hw' : ∀ j, w j ∈ FinSupp := fun j => mem_finSupp (hw j)
    rw [← map_signs, embedding_signs.ae_map_iff] at hμ
    have q2 : ∀ᵐ ω ∂bernoulliMeasure3D, H (fun x => signVal (ω x)) = ham3D σ ω ∧
        smoothPacket F w (ham3D σ ω) = pkt σ F w ω ∧ μ (fun x => signVal (ω x)) = vectorMeasure σ ω (pkt σ F w ω) := by
      filter_upwards [q, hμ] with ω e1 e2
      rw [e1] at e2
      have e3 : smoothPacket F w (ham3D σ ω) = pkt σ F w ω := rfl
      rw [e3] at e2
      exact ⟨e1, e3, isSpectral_unique e2 (isSpectral_vectorMeasure σ ω _)⟩
    constructor
    · filter_upwards [d4.summable n F w hF' hw'] with T hT
      rw [← map_signs, embedding_signs.ae_map_iff]
      filter_upwards [hT, q2] with ω k1 ⟨e1, e2, _⟩
      rw [e1, e2, ← evol_eq_exp]
      exact k1
    · refine (mean_square_limit d4 d2 hF' hw').1.congr fun T => ?_
      rw [← map_signs, embedding_signs.lintegral_map]
      refine lintegral_congr_ae ?_
      filter_upwards [q2] with ω ⟨e1, e2, e3⟩
      simp only [e1, e2, e3, ← evol_eq_exp]
      rfl
  · have hV' := isVelocity_unique hV
    refine (d5 ℓ K' hK' hs).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with η hη
    refine lintegral_congr fun E => ?_
    have hz : 0 < ((E : ℂ) + η * Complex.I).im := by simpa using hη
    have : conductivity H V E η = kubo σ ℓ E η := by
      rw [conductivity, kubo, ← map_signs, embedding_signs.integral_map, hV']
      congr 1
      refine integral_congr_ae ?_
      filter_upwards [q] with ω e1
      have e2 : imGreen (ham3D σ ω) ((E : ℂ) + η * Complex.I) = imRes σ ω (E + η * Complex.I) := by
        rw [imGreen, green_eq σ ω hz, imRes]
      simp only [e1, e2]
      rfl
    rw [this]

/-- The smooth packet `F(H) δ₀` is not almost surely zero if `F ≠ 0`. So the third part of `restated_exact` is not empty,
and its limit `6 ∫ D dμ` is positive wherever the packet is not zero. -/
theorem restated_exact_witness {u v : ℝ} (hu : -6 < u) (huv : u < v) (hv : v < 6) :
    ∃ σ₁ : ℝ, 0 < σ₁ ∧ ∀ σ : ℝ, 0 < σ → σ < σ₁ → ∀ F : ℝ → ℂ, IsSmooth u v F → F ≠ 0 →
      ∀ H : ((Fin 3 → ℤ) → ℝ) → L2 →L[ℂ] L2, (∀ᵐ X ∂signs, IsAnderson σ X (H X)) →
        ¬ ∀ᵐ X ∂signs, fn F (H X) origin = 0 := by
  obtain ⟨σ₀, h0, h⟩ := exact_diffusion u v hu huv hv
  refine ⟨σ₀, h0, fun σ g1 g2 F hF hne H hH hz => ?_⟩
  obtain ⟨-, D, K, d1, d2, -, ⟨d4, -⟩, -, -⟩ := h σ g1 g2
  have hF' : SmoothFilter u v F := ⟨hF.1, hF.2.1, hF.2.2⟩
  have p := d4.mean_pos F hF' hne (fun _ => 1) (fun e => one_ne_zero (congrFun e 0))
  rw [← mean_dos hF' (fun E => (d2 E).1) d1 d4.bdd] at p
  rw [← map_signs, embedding_signs.ae_map_iff] at hz
  have : ∫ ω, ∫ E, D E ∂(vectorMeasure σ ω (cfcC F (ham3D σ ω) (siteBasis 0))) ∂bernoulliMeasure3D = 0 := by
    refine integral_eq_zero_of_ae ?_
    filter_upwards [ae_ham hH, hz] with ω e1 e2
    rw [e1] at e2
    have e3 : cfcC F (ham3D σ ω) (siteBasis 0) = 0 := e2
    have e4 : vectorMeasure σ ω (0 : Hilb3D) = 0 := by
      rw [← Measure.measure_univ_eq_zero, vectorMeasure_univ, norm_zero, zero_pow two_ne_zero, ENNReal.ofReal_zero]
    rw [e3, e4, integral_zero_measure]
    rfl
  rw [this, mul_zero] at p
  exact lt_irrefl _ p

end Exact

end Audit

#print axioms Audit.restated
#print axioms Audit.restated_witness
#print axioms Audit.restated_exact
#print axioms Audit.restated_exact_witness

-- Every constant in the statements, unfolding only `Audit.*` definitions, with its module of origin.
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let mut todo : List Name := [``Audit.restated, ``Audit.restated_witness, ``Audit.restated_exact, ``Audit.restated_exact_witness]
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
