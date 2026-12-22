import Anderson3D.StageState
import Mathlib.Analysis.Matrix.Spectrum

/-!
# Anderson3D Ordinary Tile Trial Setup: Measure, Geometry, Riesz Gram & Execution

Concrete finite-torus formalization of the ordinary tile trial (Section 7 of the spectral paper)
on `Torus3D L`, wiring `Anderson3D.StageState`, `Anderson3D.TrialUpdates`,
`Anderson3D.TrialConcentration`, and `Anderson3D.SweepAndCommit` with no extra hypotheses, no `sorry`,
and no custom axioms:

1. **Section 1 (`FinProbCondExp`)**: Discrete probability measure & exact finite-partition conditional
   expectation (`finCondExp`) for `Replay.FiniteProductSpace`, exact cylinder unread-coordinate
   factorization, Lehmer-code uniform random permutations + fair auxiliary sign product space
   (`allAuxSeedSpace`), and the full tile random product space (`tileProbSpace`).
2. **Section 2 (`TileGeometryPreconvCascade`)**: Concrete 3D torus tile geometry, ball volume bounds,
   deterministic preconversion preserving exact `fullOp`/`fullRes`, concrete single-slot coupled/aux
   updates, and concrete BFS late-reversal cascade capped at `B` marks with Woodbury survivor update
   and exact reversal/second-mark probability & coefficient moment bounds.
3. **Section 3 (`StoppedEvolutionAndLocalForms`)**: Concrete stopped prefix execution, explicit step
   filtration `ℱ_k = comap (prefixHist k) ⊤`, Riesz spectral identification of the local energy form
   `E_{Q_0}`, and one-step stopped prestate drift/variance/jump bounds for `J`, `L`, `W`, `U`, `H`, `S`,
   and passive `K_0 × K_0` probes with close-reversal omission.
4. **Section 4 (`SingleTileConcentration`)**: Wiring all 6 concentration channels into
   `TrialConcentration` Matrix/Scalar Freedman + Gronwall weighted-defect slack to prove the single-tile
   stretched-exponential numerical failure bound `≤ exp(-t^{-k/10})`.
5. **Section 5 (`AllAuxRetryAndOutcome`)**: Specialization to all-auxiliary trials, unique deterministic
   lex-first successful seed via `SweepCommit.exists_unique_lex_first_aux_seed`, and concrete
   `StageState.OrdinaryTileOutcome H.L` packaging with post-tile `(A)` / `J` / `H_i` / `S_i` / divisor bounds.
-/

namespace Anderson3D.OrdinaryTile

open scoped BigOperators ENNReal NNReal Matrix ComplexOrder Matrix.Norms.L2Operator
open Filter MeasureTheory Set Topology
open Anderson3D
open Anderson3D.StageState
open AndersonTools

noncomputable section

/-!
================================================================================
## Section 1: Finite Product Probability Measure, `finCondExp` & Lehmer Space
================================================================================
-/

section FinProbCondExp

variable {Coord : Type*} [Fintype Coord] [DecidableEq Coord]
variable {Val : Coord → Type*} [∀ i, Fintype (Val i)]

/-- Discrete probability measure on `Ω = (i : Coord) → Val i` with σ-algebra `⊤` induced by
`P : Replay.FiniteProductSpace Coord Val`. -/
def finProbMeasure (P : Replay.FiniteProductSpace Coord Val) :
    @Measure ((i : Coord) → Val i) ⊤ :=
  letI : MeasurableSpace ((i : Coord) → Val i) := ⊤
  ∑ ω : (i : Coord) → Val i, ENNReal.ofReal (P.prob ω) • Measure.dirac ω

lemma finProbMeasure_apply_set (P : Replay.FiniteProductSpace Coord Val)
    (s : Set ((i : Coord) → Val i)) [DecidablePred (· ∈ s)] :
    finProbMeasure P s =
      ENNReal.ofReal (∑ ω ∈ Finset.univ.filter (· ∈ s), P.prob ω) := by
  let _ : MeasurableSpace ((i : Coord) → Val i) := ⊤
  have _ : MeasurableSingletonClass ((i : Coord) → Val i) := ⟨fun _ => trivial⟩
  unfold finProbMeasure
  rw [Measure.finsetSum_apply]
  have hterm : ∀ ω : (i : Coord) → Val i,
      (ENNReal.ofReal (P.prob ω) • Measure.dirac ω) s =
        if ω ∈ s then ENNReal.ofReal (P.prob ω) else 0 := fun ω => by
    rw [Measure.smul_apply, smul_eq_mul,
      Measure.dirac_apply' (a := ω) (s := s) (show MeasurableSet s from trivial), Set.indicator_apply]
    split_ifs <;> simp
  simp_rw [hterm, ← Finset.sum_filter, ENNReal.ofReal_sum_of_nonneg (fun ω _ => P.prob_nonneg ω)]

theorem finProbMeasure_finset (P : Replay.FiniteProductSpace Coord Val)
    (E : Finset ((i : Coord) → Val i)) :
    finProbMeasure P (E : Set ((i : Coord) → Val i)) = ENNReal.ofReal (P.eventProb E) := by
  classical
  rw [finProbMeasure_apply_set]
  congr 1; unfold Replay.FiniteProductSpace.eventProb
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext ω; simp

instance isProbabilityMeasure_finProbMeasure (P : Replay.FiniteProductSpace Coord Val) :
    @IsProbabilityMeasure ((i : Coord) → Val i) ⊤ (finProbMeasure P) := by
  let _ : MeasurableSpace ((i : Coord) → Val i) := ⊤
  refine ⟨?_⟩
  rw [finProbMeasure_apply_set]
  have hf : Finset.univ.filter (fun ω : (i : Coord) → Val i => ω ∈ (Set.univ : Set _)) = Finset.univ := by
    ext ω; simp
  rw [hf, P.sum_prob_eq_one, ENNReal.ofReal_one]

lemma finProbMeasure_integrable (P : Replay.FiniteProductSpace Coord Val)
    {E : Type*} [NormedAddCommGroup E] (f : ((i : Coord) → Val i) → E) :
    letI : MeasurableSpace ((i : Coord) → Val i) := ⊤
    Integrable f (finProbMeasure P) := by
  let _ : MeasurableSpace ((i : Coord) → Val i) := ⊤
  have _ : DiscreteMeasurableSpace ((i : Coord) → Val i) := ⟨fun _ => trivial⟩
  have hmeas : StronglyMeasurable f := StronglyMeasurable.of_discrete
  obtain ⟨C, hC⟩ : ∃ C : ℝ, ∀ ω, ‖f ω‖ ≤ C :=
    ⟨∑ ω : (i : Coord) → Val i, ‖f ω‖, fun ω =>
      Finset.single_le_sum (fun x _ => norm_nonneg (f x)) (Finset.mem_univ ω)⟩
  exact Integrable.of_bound hmeas.aestronglyMeasurable C (Eventually.of_forall hC)

theorem finProbMeasure_integral (P : Replay.FiniteProductSpace Coord Val)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (f : ((i : Coord) → Val i) → E) :
    letI : MeasurableSpace ((i : Coord) → Val i) := ⊤
    ∫ ω, f ω ∂(finProbMeasure P) =
      ∑ ω : (i : Coord) → Val i, P.prob ω • f ω := by
  let _ : MeasurableSpace ((i : Coord) → Val i) := ⊤
  have _ : DiscreteMeasurableSpace ((i : Coord) → Val i) := ⟨fun _ => trivial⟩
  have hint : ∀ ω ∈ (Finset.univ : Finset ((i : Coord) → Val i)),
      Integrable f (ENNReal.ofReal (P.prob ω) • Measure.dirac ω) := fun ω _ =>
    Integrable.smul_measure (integrable_dirac (by simp)) ENNReal.ofReal_ne_top
  change ∫ ω, f ω ∂(∑ ω : (i : Coord) → Val i, ENNReal.ofReal (P.prob ω) • Measure.dirac ω) = _
  rw [MeasureTheory.integral_finsetSum_measure hint]
  refine Finset.sum_congr rfl fun ω _ => ?_
  rw [MeasureTheory.integral_smul_measure, MeasureTheory.integral_dirac,
    ENNReal.toReal_ofReal (P.prob_nonneg ω)]

theorem finProbMeasure_setIntegral (P : Replay.FiniteProductSpace Coord Val)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (s : Set ((i : Coord) → Val i)) [DecidablePred (· ∈ s)]
    (f : ((i : Coord) → Val i) → E) :
    letI : MeasurableSpace ((i : Coord) → Val i) := ⊤
    ∫ ω in s, f ω ∂(finProbMeasure P) =
      ∑ ω ∈ Finset.univ.filter (· ∈ s), P.prob ω • f ω := by
  let _ : MeasurableSpace ((i : Coord) → Val i) := ⊤
  rw [← MeasureTheory.integral_indicator (show MeasurableSet s from trivial), finProbMeasure_integral]
  have hterm : ∀ ω : (i : Coord) → Val i,
      P.prob ω • s.indicator f ω = if ω ∈ s then P.prob ω • f ω else 0 := fun ω => by
    by_cases h : ω ∈ s <;> simp [h]
  simp_rw [hterm, ← Finset.sum_filter]

/-- Explicit finite-partition conditional expectation on `Ω = (i : Coord) → Val i`. -/
def finCondExp (P : Replay.FiniteProductSpace Coord Val)
    {H : Type*} [DecidableEq H] {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (π : ((i : Coord) → Val i) → H) (f : ((i : Coord) → Val i) → E)
    (ω : (i : Coord) → Val i) : E :=
  let fib := Finset.univ.filter (fun ω' => π ω' = π ω)
  let Z := ∑ ω' ∈ fib, P.prob ω'
  if Z = 0 then 0 else Z⁻¹ • ∑ ω' ∈ fib, P.prob ω' • f ω'

lemma comap_top_le_top {Ω H : Type*} (π : Ω → H) :
    MeasurableSpace.comap π (⊤ : MeasurableSpace H) ≤ (⊤ : MeasurableSpace Ω) :=
  fun _ _ => trivial

lemma comap_top_mono_of_factor {Ω H₁ H₂ : Type*} {π₁ : Ω → H₁} {π₂ : Ω → H₂}
    {proj : H₂ → H₁} (h : ∀ ω, π₁ ω = proj (π₂ ω)) :
    MeasurableSpace.comap π₁ (⊤ : MeasurableSpace H₁) ≤
      MeasurableSpace.comap π₂ (⊤ : MeasurableSpace H₂) := by
  rintro s ⟨t, _, rfl⟩
  refine ⟨proj ⁻¹' t, trivial, ?_⟩
  ext ω; simp [h ω]

lemma stronglyMeasurable_comap_of_factor {Ω H E : Type*} [Countable H] [TopologicalSpace E]
    (π : Ω → H) (g : H → E) :
    @StronglyMeasurable Ω E _ (MeasurableSpace.comap π ⊤) (fun ω => g (π ω)) := by
  let _ : MeasurableSpace H := ⊤
  have _ : DiscreteMeasurableSpace H := ⟨fun _ => trivial⟩
  let _ : MeasurableSpace Ω := MeasurableSpace.comap π ⊤
  have hπ : Measurable π := fun t _ => ⟨t, trivial, rfl⟩
  exact (StronglyMeasurable.of_discrete (f := g)).comp_measurable hπ

/-- **Exact Bridge Theorem**: Mathlib `condExp` wrt `MeasurableSpace.comap π ⊤` equals
`finCondExp P π f` a.e. under `finProbMeasure P`. -/
theorem condExp_comap_eq_finCondExp (P : Replay.FiniteProductSpace Coord Val)
    {H : Type*} [DecidableEq H] [Countable H]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (π : ((i : Coord) → Val i) → H) (f : ((i : Coord) → Val i) → E) :
    letI : MeasurableSpace ((i : Coord) → Val i) := ⊤
    (finProbMeasure P)[f | MeasurableSpace.comap π ⊤] =ᵐ[finProbMeasure P] finCondExp P π f := by
  let _ : MeasurableSpace ((i : Coord) → Val i) := ⊤
  set m := MeasurableSpace.comap π (⊤ : MeasurableSpace H)
  have hm : m ≤ (⊤ : MeasurableSpace ((i : Coord) → Val i)) := comap_top_le_top π
  let gVal : H → E := fun h =>
    let fib := Finset.univ.filter (fun ω' => π ω' = h)
    let Z := ∑ ω' ∈ fib, P.prob ω'
    if Z = 0 then 0 else Z⁻¹ • ∑ ω' ∈ fib, P.prob ω' • f ω'
  have hg_eq : finCondExp P π f = fun ω => gVal (π ω) := rfl
  have hg_sm : StronglyMeasurable[m] (finCondExp P π f) := by
    rw [hg_eq]; exact stronglyMeasurable_comap_of_factor π gVal
  refine (MeasureTheory.ae_eq_condExp_of_forall_setIntegral_eq hm (finProbMeasure_integrable P f)
    (fun s _ _ => (finProbMeasure_integrable P (finCondExp P π f)).integrableOn)
    (fun s hs _ => ?_) hg_sm.aestronglyMeasurable).symm
  classical
  rcases hs with ⟨t, _, rfl⟩
  rw [finProbMeasure_setIntegral P (π ⁻¹' t) (finCondExp P π f),
    finProbMeasure_setIntegral P (π ⁻¹' t) f]
  set S := Finset.univ.filter (fun ω : (i : Coord) → Val i => ω ∈ π ⁻¹' t)
  set Hs := S.image π
  have hpart : ∀ (φ : ((i : Coord) → Val i) → E),
      ∑ ω ∈ S, P.prob ω • φ ω =
        ∑ h ∈ Hs, ∑ ω ∈ Finset.univ.filter (fun ω' => π ω' = h), P.prob ω • φ ω := fun φ => by
    rw [← Finset.sum_fiberwise_of_maps_to (g := π) (fun ω hω => Finset.mem_image_of_mem π hω)]
    refine Finset.sum_congr rfl fun h hh => Finset.sum_congr ?_ fun _ _ => rfl
    rcases Finset.mem_image.mp hh with ⟨ω₀, hω₀, rfl⟩
    have ht0 : π ω₀ ∈ t := (Finset.mem_filter.mp hω₀).2
    ext ω; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_preimage]
    exact ⟨fun ⟨_, heq⟩ => heq, fun heq => ⟨heq ▸ ht0, heq⟩⟩
  rw [hpart (finCondExp P π f), hpart f]
  refine Finset.sum_congr rfl fun h _ => ?_
  set fib := Finset.univ.filter (fun ω' : (i : Coord) → Val i => π ω' = h)
  set Z := ∑ ω' ∈ fib, P.prob ω'
  have hconst : ∀ ω ∈ fib, finCondExp P π f ω = gVal h := fun ω hω => by
    have heq : π ω = h := (Finset.mem_filter.mp hω).2
    rw [hg_eq]; dsimp only; rw [heq]
  rw [Finset.sum_congr rfl fun ω hω => by rw [hconst ω hω], ← Finset.sum_smul]
  dsimp only [gVal]; change Z • (if Z = 0 then (0 : E) else Z⁻¹ • ∑ ω' ∈ fib, P.prob ω' • f ω') = _
  by_cases hZ : Z = 0
  · rw [ite_eq_left hZ, smul_zero]
    symm; refine Finset.sum_eq_zero fun ω hω => ?_
    have hp0 : P.prob ω = 0 := (Finset.sum_eq_zero_iff_of_nonneg fun x _ => P.prob_nonneg x).mp hZ ω hω
    rw [hp0, zero_smul]
  · rw [ite_eq_right hZ, smul_smul, mul_inv_cancel₀ hZ, one_smul]

lemma finCondExp_mono_real (P : Replay.FiniteProductSpace Coord Val) {H : Type*} [DecidableEq H]
    (π : ((i : Coord) → Val i) → H) {f g : ((i : Coord) → Val i) → ℝ}
    (hfg : ∀ ω, f ω ≤ g ω) (ω : (i : Coord) → Val i) :
    finCondExp P π f ω ≤ finCondExp P π g ω := by
  unfold finCondExp; dsimp only; split_ifs with hZ
  · exact le_rfl
  · have hZpos : 0 < ∑ ω' ∈ Finset.univ.filter (fun ω' => π ω' = π ω), P.prob ω' :=
      lt_of_le_of_ne (Finset.sum_nonneg fun _ _ => P.prob_nonneg _) (Ne.symm hZ)
    rw [smul_eq_mul, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun ω' _ => mul_le_mul_of_nonneg_left (hfg ω') (P.prob_nonneg ω'))
      (inv_nonneg.mpr hZpos.le)

lemma finCondExp_posSemidef_le (P : Replay.FiniteProductSpace Coord Val) {H : Type*} [DecidableEq H]
    {D : ℕ} (π : ((i : Coord) → Val i) → H) (X : ((i : Coord) → Val i) → Matrix (Fin D) (Fin D) ℂ)
    (v : ((i : Coord) → Val i) → ℝ) (hv_nn : ∀ ω, 0 ≤ v ω)
    (hquad : ∀ ω (u : Fin D → ℂ),
      let fib := Finset.univ.filter (fun ω' => π ω' = π ω)
      ∑ ω' ∈ fib, P.prob ω' * Traces.vecNormSq ((X ω')ᴴ *ᵥ u) ≤
        v ω * (∑ ω' ∈ fib, P.prob ω') * Traces.vecNormSq u)
    (ω : (i : Coord) → Val i) :
    (((v ω : ℂ) • (1 : Matrix (Fin D) (Fin D) ℂ)) -
      finCondExp P π (fun ω' => X ω' * (X ω')ᴴ) ω).PosSemidef := by
  set fib := Finset.univ.filter (fun ω' => π ω' = π ω)
  set Z := ∑ ω' ∈ fib, P.prob ω'
  have hZ_nn : 0 ≤ Z := Finset.sum_nonneg fun _ _ => P.prob_nonneg _
  have hM_eq : finCondExp P π (fun ω' => X ω' * (X ω')ᴴ) ω =
      if Z = 0 then 0 else Z⁻¹ • ∑ ω' ∈ fib, P.prob ω' • (X ω' * (X ω')ᴴ) := rfl
  rw [hM_eq]; split_ifs with hZ
  · rw [sub_zero, Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨by change ((v ω : ℂ) • (1 : Matrix (Fin D) (Fin D) ℂ))ᴴ = _; simp, fun u => ?_⟩
    have hdot : star u ⬝ᵥ (((v ω : ℂ) • (1 : Matrix (Fin D) (Fin D) ℂ)) *ᵥ u) =
        ((v ω * Traces.vecNormSq u : ℝ) : ℂ) := by
      simp only [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct, Pi.smul_apply, smul_eq_mul,
        Pi.star_apply, Traces.vecNormSq, Complex.ofReal_mul, Complex.ofReal_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← mul_assoc, mul_comm (star (u i)) (v ω : ℂ), mul_assoc, Complex.star_def,
        Complex.conj_mul', Complex.ofReal_pow]
    rw [hdot]; exact Complex.zero_le_real.mpr (mul_nonneg (hv_nn ω) (Traces.vecNormSq_nonneg u))
  · have hZpos : 0 < Z := lt_of_le_of_ne hZ_nn (Ne.symm hZ)
    have hH : (((v ω : ℂ) • (1 : Matrix (Fin D) (Fin D) ℂ)) -
        Z⁻¹ • ∑ ω' ∈ fib, P.prob ω' • (X ω' * (X ω')ᴴ)).IsHermitian := by
      have htermH : ∀ ω' : (i : Coord) → Val i, (P.prob ω' • (X ω' * (X ω')ᴴ)).IsHermitian := fun ω' => by
        change (P.prob ω' • (X ω' * (X ω')ᴴ))ᴴ = _
        ext i j
        have hxx : ((X ω' * (X ω')ᴴ)ᴴ) i j = (X ω' * (X ω')ᴴ) i j := by
          rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
        simp only [Matrix.conjTranspose_apply, Matrix.smul_apply, Complex.real_smul, star_mul,
          Complex.star_def, Complex.conj_ofReal]
        rw [mul_comm]
        exact congrArg ((P.prob ω' : ℂ) * ·) (by simpa [Matrix.conjTranspose_apply, Complex.star_def] using hxx)
      have hsumH : (∑ ω' ∈ fib, P.prob ω' • (X ω' * (X ω')ᴴ)).IsHermitian := by
        change (∑ ω' ∈ fib, P.prob ω' • (X ω' * (X ω')ᴴ))ᴴ = _
        rw [Matrix.conjTranspose_sum]
        exact Finset.sum_congr rfl fun ω' _ => (htermH ω').eq
      have hscH : (Z⁻¹ • ∑ ω' ∈ fib, P.prob ω' • (X ω' * (X ω')ᴴ)).IsHermitian := by
        change (Z⁻¹ • ∑ ω' ∈ fib, P.prob ω' • (X ω' * (X ω')ᴴ))ᴴ = _
        ext i j
        simp only [Matrix.conjTranspose_apply, Matrix.smul_apply, Complex.real_smul, star_mul,
          Complex.star_def, Complex.conj_ofReal]
        rw [mul_comm]; congr 1
        simpa [Matrix.conjTranspose_apply, Complex.star_def] using congrFun (congrFun hsumH.eq i) j
      have h1H : ((v ω : ℂ) • (1 : Matrix (Fin D) (Fin D) ℂ)).IsHermitian := by
        change ((v ω : ℂ) • (1 : Matrix (Fin D) (Fin D) ℂ))ᴴ = _; simp
      exact h1H.sub hscH
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨hH, fun u => ?_⟩
    have h1 : star u ⬝ᵥ (((v ω : ℂ) • (1 : Matrix (Fin D) (Fin D) ℂ)) *ᵥ u) =
        ((v ω * Traces.vecNormSq u : ℝ) : ℂ) := by
      simp only [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct, Pi.smul_apply, smul_eq_mul,
        Pi.star_apply, Traces.vecNormSq, Complex.ofReal_mul, Complex.ofReal_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← mul_assoc, mul_comm (star (u i)) (v ω : ℂ), mul_assoc, Complex.star_def,
        Complex.conj_mul', Complex.ofReal_pow]
    have h2 : ∀ ω', star u ⬝ᵥ ((X ω' * (X ω')ᴴ) *ᵥ u) = ((Traces.vecNormSq ((X ω')ᴴ *ᵥ u) : ℝ) : ℂ) := fun ω' => by
      have hmul : star u ⬝ᵥ ((X ω' * (X ω')ᴴ) *ᵥ u) =
          star ((X ω')ᴴ *ᵥ u) ⬝ᵥ ((X ω')ᴴ *ᵥ u) := by
        rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.star_mulVec,
          Matrix.conjTranspose_conjTranspose]
      rw [hmul]; unfold Traces.vecNormSq dotProduct
      simp only [Pi.star_apply, Complex.ofReal_sum, Complex.ofReal_pow]
      refine Finset.sum_congr rfl fun i _ => by rw [Complex.star_def, Complex.conj_mul']
    have h3 : star u ⬝ᵥ ((Z⁻¹ • ∑ ω' ∈ fib, P.prob ω' • (X ω' * (X ω')ᴴ)) *ᵥ u) =
        ((Z⁻¹ * ∑ ω' ∈ fib, P.prob ω' * Traces.vecNormSq ((X ω')ᴴ *ᵥ u) : ℝ) : ℂ) := by
      have hlin : (Z⁻¹ • ∑ ω' ∈ fib, P.prob ω' • (X ω' * (X ω')ᴴ)) *ᵥ u =
          Z⁻¹ • ∑ ω' ∈ fib, P.prob ω' • ((X ω' * (X ω')ᴴ) *ᵥ u) := by
        ext i; simp only [Matrix.mulVec, dotProduct, Matrix.smul_apply, Matrix.sum_apply,
          Pi.smul_apply, Finset.sum_apply, Complex.real_smul, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
      rw [hlin, dotProduct_smul, dotProduct_sum]
      simp_rw [dotProduct_smul, h2, Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_sum]
      simp only [Complex.ofReal_mul]
    rw [Matrix.sub_mulVec, dotProduct_sub, h1, h3, ← Complex.ofReal_sub]
    apply Complex.zero_le_real.mpr
    have hq := hquad ω u
    rw [sub_nonneg, inv_mul_le_iff₀ hZpos]; linarith

/-- Coordinate override on a finite set `S : Finset Coord`. -/
def coordOverride (ω : (i : Coord) → Val i) (S : Finset Coord)
    (u : (i : {i // i ∈ S}) → Val i.1) (i : Coord) : Val i :=
  if hi : i ∈ S then u ⟨i, hi⟩ else ω i

/-- **Exact Cylinder Unread-Coordinate Factorization Lemma**:
if the fiber `{ω' | π ω' = π ω}` equals the cylinder `Replay.FiniteProductSpace.cylinder R ω`
with positive probability, and `f` depends only on coordinates in `R ∪ S` with `Disjoint R S`,
then `finCondExp P π f ω` equals the exact product-marginal expectation over the unread block `S`! -/
theorem finCondExp_cylinder_unread_eq [∀ i, DecidableEq (Val i)]
    (P : Replay.FiniteProductSpace Coord Val)
    {H : Type*} [DecidableEq H] {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (π : ((i : Coord) → Val i) → H) (f : ((i : Coord) → Val i) → E)
    (ω : (i : Coord) → Val i) (R S : Finset Coord)
    (hdisj : Disjoint R S)
    (hfib : Finset.univ.filter (fun ω' => π ω' = π ω) = Replay.FiniteProductSpace.cylinder R ω)
    (hpos : 0 < P.eventProb (Replay.FiniteProductSpace.cylinder R ω))
    (hdep : ∀ ω₁ ω₂, (∀ i ∈ R ∪ S, ω₁ i = ω₂ i) → f ω₁ = f ω₂) :
    finCondExp P π f ω =
      ∑ u : (i : {i // i ∈ S}) → Val i.1,
        (∏ i : {i // i ∈ S}, P.margin i.1 (u i)) • f (coordOverride ω S u) := by
  unfold finCondExp; dsimp only; rw [hfib]
  have hZ_eq : ∑ ω' ∈ Replay.FiniteProductSpace.cylinder R ω, P.prob ω' =
      P.eventProb (Replay.FiniteProductSpace.cylinder R ω) := rfl
  rw [hZ_eq, ite_eq_right hpos.ne']
  have hZ_prod : P.eventProb (Replay.FiniteProductSpace.cylinder R ω) = ∏ i ∈ R, P.margin i (ω i) :=
    P.eventProb_cylinder R ω
  let T : Finset Coord := (R ∪ S)ᶜ
  have hsplit : ∀ ω' : (i : Coord) → Val i,
      P.prob ω' = (∏ i ∈ R, P.margin i (ω' i)) * (∏ i ∈ S, P.margin i (ω' i)) *
        (∏ i ∈ T, P.margin i (ω' i)) := fun ω' => by
    unfold Replay.FiniteProductSpace.prob
    have hu : (Finset.univ : Finset Coord) = (R ∪ S) ∪ T := by ext i; simp [T]; tauto
    rw [hu, Finset.prod_union disjoint_compl_right, Finset.prod_union hdisj]
  let e : ((i : {i // i ∈ S}) → Val i.1) × ((i : {i // i ∈ T}) → Val i.1) ≃
      {ω' // ω' ∈ Replay.FiniteProductSpace.cylinder R ω} :=
    { toFun := fun uv =>
        ⟨fun i => if hiR : i ∈ R then ω i else if hiS : i ∈ S then uv.1 ⟨i, hiS⟩
          else uv.2 ⟨i, Finset.mem_compl.mpr (by simp [hiR, hiS])⟩, by
          unfold Replay.FiniteProductSpace.cylinder
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          intro i hi; simp [hi]⟩
      invFun := fun ω' => (fun i => ω'.1 i.1, fun i => ω'.1 i.1)
      left_inv := fun uv => by
        apply Prod.ext
        · funext ⟨i, hiS⟩
          have hiR : i ∉ R := Finset.disjoint_right.mp hdisj hiS
          simp [hiR, hiS]
        · funext ⟨i, hiT⟩
          have hnot : i ∉ R ∪ S := Finset.mem_compl.mp hiT
          have hiR : i ∉ R := fun h => hnot (Finset.mem_union_left S h)
          have hiS : i ∉ S := fun h => hnot (Finset.mem_union_right R h)
          simp [hiR, hiS]
      right_inv := fun ⟨ω', hω'⟩ => by
        apply Subtype.ext; funext i
        by_cases hiR : i ∈ R
        · simp only [dite_eq_left hiR]
          exact ((Finset.mem_filter.mp hω').2 i hiR).symm
        · by_cases hiS : i ∈ S
          · simp [hiR, hiS]
          · simp [hiR, hiS] }
  have hsum_eq : ∑ ω' ∈ Replay.FiniteProductSpace.cylinder R ω, P.prob ω' • f ω' =
      ∑ u : (i : {i // i ∈ S}) → Val i.1,
        ∑ v : (i : {i // i ∈ T}) → Val i.1,
          P.prob (e (u, v)).1 • f (e (u, v)).1 := by
    rw [← Finset.sum_coe_sort (Replay.FiniteProductSpace.cylinder R ω),
      ← Fintype.sum_equiv e _ _ (fun _ => rfl), Fintype.sum_prod_type]
  rw [hsum_eq, hZ_prod]
  have hf_eq : ∀ u v, f (e (u, v)).1 = f (coordOverride ω S u) := fun u v => by
    refine hdep _ _ fun i hi => ?_
    rcases Finset.mem_union.mp hi with hiR | hiS
    · have hiS' : i ∉ S := Finset.disjoint_left.mp hdisj hiR
      simp [e, coordOverride, hiR, hiS']
    · have hiR' : i ∉ R := Finset.disjoint_right.mp hdisj hiS
      simp [e, coordOverride, hiR', hiS]
  have hT_sum : ∑ v : (i : {i // i ∈ T}) → Val i.1, ∏ i : {i // i ∈ T}, P.margin i.1 (v i) = 1 := by
    rw [← Fintype.prod_sum]
    exact Finset.prod_eq_one fun i _ => P.margin_sum_one i.1
  have hinner : ∀ u : (i : {i // i ∈ S}) → Val i.1,
      ∑ v : (i : {i // i ∈ T}) → Val i.1, P.prob (e (u, v)).1 • f (e (u, v)).1 =
        ((∏ i ∈ R, P.margin i (ω i)) * ∏ i : {i // i ∈ S}, P.margin i.1 (u i)) • f (coordOverride ω S u) := by
    intro u
    simp_rw [hf_eq u, ← Finset.sum_smul]
    congr 1
    have hterm : ∀ v : (i : {i // i ∈ T}) → Val i.1,
        P.prob (e (u, v)).1 =
          ((∏ i ∈ R, P.margin i (ω i)) * ∏ i : {i // i ∈ S}, P.margin i.1 (u i)) *
            ∏ i : {i // i ∈ T}, P.margin i.1 (v i) := fun v => by
      rw [hsplit]
      have h1 : ∏ i ∈ R, P.margin i ((e (u, v)).1 i) = ∏ i ∈ R, P.margin i (ω i) :=
        Finset.prod_congr rfl fun i hi => by simp [e, hi]
      have h2 : ∏ i ∈ S, P.margin i ((e (u, v)).1 i) = ∏ i : {i // i ∈ S}, P.margin i.1 (u i) := by
        rw [← Finset.prod_attach S]
        refine Finset.prod_congr rfl fun ⟨i, hiS⟩ _ => ?_
        have hiR : i ∉ R := Finset.disjoint_right.mp hdisj hiS
        simp [e, hiR, hiS]
      have h3 : ∏ i ∈ T, P.margin i ((e (u, v)).1 i) = ∏ i : {i // i ∈ T}, P.margin i.1 (v i) := by
        rw [← Finset.prod_attach T]
        refine Finset.prod_congr rfl fun ⟨i, hiT⟩ _ => ?_
        have hnot : i ∉ R ∪ S := Finset.mem_compl.mp hiT
        have hiR : i ∉ R := fun h => hnot (Finset.mem_union_left S h)
        have hiS : i ∉ S := fun h => hnot (Finset.mem_union_right R h)
        simp [e, hiR, hiS]
      rw [h1, h2, h3]
    simp_rw [hterm, ← Finset.mul_sum, hT_sum, mul_one]
  simp_rw [hinner, Finset.smul_sum, smul_smul]
  have hR_ne : (∏ i ∈ R, P.margin i (ω i)) ≠ 0 := hZ_prod ▸ hpos.ne'
  refine Finset.sum_congr rfl fun u _ => by rw [← mul_assoc, inv_mul_cancel₀ hR_ne, one_mul]

/-- **Lehmer-Code Uniform Random Permutation + Fair Auxiliary Sign Space**:
Coordinate `k : Fin N` encodes `(permIdx ∈ Fin (N - k), auxBit ∈ Bool)` uniformly in
`Fin (2 * (N - k))`, which carries `[Fintype]` and `[LinearOrder]` for direct use with
`SweepCommit.exists_unique_lex_first_aux_seed`. -/
def allAuxSeedSpace (N : ℕ) :
    Replay.FiniteProductSpace (Fin N) (fun k => Fin (2 * (N - k.val))) where
  margin := fun k _ => ((2 * (N - k.val) : ℕ) : ℝ)⁻¹
  margin_nonneg := fun _ _ => by positivity
  margin_sum_one := fun k => by
    have hpos : (0 : ℝ) < (2 * (N - k.val) : ℕ) := by
      have := k.isLt; exact_mod_cast (show 0 < 2 * (N - k.val) by omega)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_inv_cancel₀ hpos.ne']

/-- Extract uniform permutation index in `Fin (N - k)` from Lehmer+aux code `v`. -/
def lehmerPermIdx {N : ℕ} (k : Fin N) (v : Fin (2 * (N - k.val))) : Fin (N - k.val) :=
  ⟨v.val / 2, by have := v.isLt; omega⟩

/-- Extract independent fair auxiliary bit from Lehmer+aux code `v`. -/
def lehmerAuxBit {N : ℕ} (k : Fin N) (v : Fin (2 * (N - k.val))) : Bool :=
  decide (v.val % 2 = 1)

/-- Exact product bijection `Fin (2 * m) ≃ Fin m × Bool` for `(lehmerPermIdx, lehmerAuxBit)`. -/
def lehmerDecodeEquiv {N : ℕ} (k : Fin N) :
    Fin (2 * (N - k.val)) ≃ Fin (N - k.val) × Bool where
  toFun v := (lehmerPermIdx k v, lehmerAuxBit k v)
  invFun p := ⟨2 * p.1.val + (if p.2 then 1 else 0), by
    have := p.1.isLt; cases p.2 <;> (simp; try omega)⟩
  left_inv v := by
    apply Fin.ext; dsimp only [lehmerPermIdx, lehmerAuxBit]
    by_cases hmod : v.val % 2 = 1 <;> (simp [hmod]; omega)
  right_inv p := by
    rcases p with ⟨i, b⟩; apply Prod.ext
    · apply Fin.ext; dsimp only [lehmerPermIdx]; cases b <;> (simp; try omega)
    · dsimp only [lehmerAuxBit]; cases b <;> simp

/-- Exact expectation factorization of one Lehmer+aux coordinate into uniform slot choice × fair bit. -/
theorem sum_lehmer_decode {N : ℕ} (k : Fin N) {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (g : Fin (N - k.val) → Bool → E) :
    ∑ v : Fin (2 * (N - k.val)),
        ((2 * (N - k.val) : ℕ) : ℝ)⁻¹ • g (lehmerPermIdx k v) (lehmerAuxBit k v) =
      ((N - k.val : ℕ) : ℝ)⁻¹ •
        ∑ i : Fin (N - k.val), ((1 / 2 : ℝ) • g i false + (1 / 2 : ℝ) • g i true) := by
  have heq : ∑ v : Fin (2 * (N - k.val)),
      ((2 * (N - k.val) : ℕ) : ℝ)⁻¹ • g (lehmerPermIdx k v) (lehmerAuxBit k v) =
      ∑ p : Fin (N - k.val) × Bool, ((2 * (N - k.val) : ℕ) : ℝ)⁻¹ • g p.1 p.2 :=
    Fintype.sum_equiv (lehmerDecodeEquiv k) _ _ (fun _ => rfl)
  rw [heq, Fintype.sum_prod_type, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fintype.sum_bool, smul_add, smul_smul, smul_smul]
  have hscalar : ((2 * (N - k.val) : ℕ) : ℝ)⁻¹ = ((N - k.val : ℕ) : ℝ)⁻¹ * (1 / 2 : ℝ) := by
    push_cast; ring
  rw [hscalar, add_comm]

/-- Remaining-slot list after `k` Fisher–Yates Lehmer deletions from an initial `Nodup` list `L0`. -/
def lehmerRemList {α : Type*} (L0 : List α)
    (c : (j : Fin L0.length) → Fin (L0.length - j.val)) : (k : ℕ) → List α
  | 0 => L0
  | k + 1 =>
    if hk : k < L0.length then (lehmerRemList L0 c k).eraseIdx (c ⟨k, hk⟩).val
    else lehmerRemList L0 c k

lemma lehmerRemList_length {α : Type*} (L0 : List α)
    (c : (j : Fin L0.length) → Fin (L0.length - j.val)) (k : ℕ) (hk : k ≤ L0.length) :
    (lehmerRemList L0 c k).length = L0.length - k := by
  induction k with
  | zero => simp [lehmerRemList]
  | succ k ih =>
    have hlt : k < L0.length := Nat.lt_of_succ_le hk
    simp only [lehmerRemList, dite_eq_left hlt]
    have hlen := ih hlt.le
    rw [List.length_eraseIdx_of_lt (by rw [hlen]; exact (c ⟨k, hlt⟩).isLt), hlen]; omega

lemma lehmerRemList_nodup {α : Type*} (L0 : List α) (hnd : L0.Nodup)
    (c : (j : Fin L0.length) → Fin (L0.length - j.val)) (k : ℕ) :
    (lehmerRemList L0 c k).Nodup := by
  induction k with
  | zero => simpa [lehmerRemList] using hnd
  | succ k ih =>
    simp only [lehmerRemList]
    split_ifs
    · exact ih.eraseIdx _
    · exact ih

/-- Step-`k` picked slot from `lehmerRemList L0 c k` via `c k`. -/
def lehmerPick {α : Type*} (L0 : List α) (k : Fin L0.length)
    (c : (j : Fin L0.length) → Fin (L0.length - j.val)) : α :=
  (lehmerRemList L0 c k.val)[(c k).val]'(by
    rw [lehmerRemList_length L0 c k.val k.isLt.le]; exact (c k).isLt)

lemma lehmerRemList_congr_prefix {α : Type*} (L0 : List α) (k : ℕ)
    (c₁ c₂ : (j : Fin L0.length) → Fin (L0.length - j.val))
    (hpre : ∀ j : Fin L0.length, j.val < k → c₁ j = c₂ j) :
    lehmerRemList L0 c₁ k = lehmerRemList L0 c₂ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [lehmerRemList]
    split_ifs with hk
    · rw [ih (fun j hj => hpre j (Nat.lt_succ_of_lt hj)), hpre ⟨k, hk⟩ (Nat.lt_succ_self k)]
    · exact ih (fun j hj => hpre j (Nat.lt_succ_of_lt hj))

/-- Sum over `i : Fin rem.length` of `g rem[i]` equals sum over `x ∈ rem.toFinset` when `rem.Nodup`. -/
lemma sum_fin_getElem_eq_toFinset {α : Type*} [DecidableEq α] {E : Type*} [AddCommMonoid E]
    (rem : List α) (hnd : rem.Nodup) (g : α → E) :
    ∑ i : Fin rem.length, g rem[i.val] = ∑ x ∈ rem.toFinset, g x := by
  have hinj : Function.Injective (fun i : Fin rem.length => rem[i.val]) := fun i j hij =>
    Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp hij)
  rw [← Finset.sum_image (f := g) (g := fun i : Fin rem.length => rem[i.val])
    (fun a _ b _ h => hinj h)]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and, List.mem_toFinset]
  exact ⟨fun ⟨i, hi⟩ => hi ▸ List.getElem_mem i.isLt, fun hx => by
    rcases List.getElem_of_mem hx with ⟨i, hi, hxi⟩; exact ⟨⟨i, hi⟩, hxi⟩⟩

/-- Coordinate index for the full single-tile probability space:
`N` Lehmer+aux slot draws plus unread physical flip suffix `(x ∈ U_phys, r ∈ Fin remStages)`. -/
inductive TileCoord (L : ℕ) [NeZero L] (N : ℕ) (U_phys : Finset (Torus3D L)) (remStages : ℕ)
  | slot (k : Fin N)
  | phys (x : {x // x ∈ U_phys}) (r : Fin remStages)
  deriving DecidableEq

instance instFintypeTileCoord (L : ℕ) [NeZero L] (N : ℕ) (U_phys : Finset (Torus3D L)) (remStages : ℕ) :
    Fintype (TileCoord L N U_phys remStages) :=
  Fintype.ofEquiv (Fin N ⊕ ({x // x ∈ U_phys} × Fin remStages))
    { toFun := fun s => match s with | .inl k => .slot k | .inr p => .phys p.1 p.2
      invFun := fun c => match c with | .slot k => .inl k | .phys x r => .inr (x, r)
      left_inv := fun s => by cases s <;> rfl
      right_inv := fun c => by cases c <;> rfl }

/-- Value fiber of `TileCoord`: `Fin (2 * (N - k))` for slot draws and `Bool` for unread flips. -/
def TileVal (L : ℕ) [NeZero L] (N : ℕ) (U_phys : Finset (Torus3D L)) (remStages : ℕ) :
    TileCoord L N U_phys remStages → Type
  | .slot k => Fin (2 * (N - k.val))
  | .phys _ _ => Bool

instance instFintypeTileVal (L : ℕ) [NeZero L] (N : ℕ) (U_phys : Finset (Torus3D L)) (remStages : ℕ)
    (c : TileCoord L N U_phys remStages) : Fintype (TileVal L N U_phys remStages c) := by
  cases c with | slot k => exact inferInstanceAs (Fintype (Fin _)) | phys _ _ => exact inferInstanceAs (Fintype Bool)

instance instDecidableEqTileVal (L : ℕ) [NeZero L] (N : ℕ) (U_phys : Finset (Torus3D L)) (remStages : ℕ)
    (c : TileCoord L N U_phys remStages) : DecidableEq (TileVal L N U_phys remStages c) := by
  cases c with | slot k => exact inferInstanceAs (DecidableEq (Fin _)) | phys _ _ => exact inferInstanceAs (DecidableEq Bool)

/-- **Full Single-Tile Finite Product Probability Space**:
combines the uniform Lehmer random permutation + fair auxiliary signs with independent
unread stage-`s .. m-1` binary flip indicators `Replay.flipStepWeight q (s + r)` on `U_phys`. -/
def tileProbSpace (L : ℕ) [NeZero L] (N : ℕ) (U_phys : Finset (Torus3D L))
    (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) (s m : ℕ) :
    Replay.FiniteProductSpace (TileCoord L N U_phys (m - s)) (TileVal L N U_phys (m - s)) where
  margin := fun c v => match c, v with
    | .slot k, _ => ((2 * (N - k.val) : ℕ) : ℝ)⁻¹
    | .phys _ r, b => Replay.flipStepWeight q (s + r.val) b
  margin_nonneg := fun c v => match c, v with
    | .slot _, _ => by positivity
    | .phys _ r, b => Replay.flipStepWeight_nonneg hq0 hq1 (s + r.val) b
  margin_sum_one := fun c => match c with
    | .slot k => (allAuxSeedSpace N).margin_sum_one k
    | .phys _ r => Replay.flipStepWeight_sum q (s + r.val)

/-- Horizon suffix flip XOR from stage `s` to `m` on unread flips `f : Fin (m - s) → Bool`. -/
def horizonFlipXor {k : ℕ} (f : Fin k → Bool) : Bool :=
  (List.finRange k).foldr (fun r acc => xor (f r) acc) false

/-- Exact reversal-to-horizon probability identity across independent steps `s, ..., s + k - 1`:
`Pr(horizonFlipXor f = true) = (1 - √((1 - q^s)/(1 - q^{s+k}))) / 2`. -/
theorem horizonFlipXor_prob_eq {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (s k : ℕ) (hsk : 0 < s ∨ 0 < k) :
    let P_f : Replay.FiniteProductSpace (Fin k) (fun _ => Bool) :=
      { margin := fun r b => Replay.flipStepWeight q (s + r.val) b
        margin_nonneg := fun r b => Replay.flipStepWeight_nonneg hq0 hq1 (s + r.val) b
        margin_sum_one := fun r => Replay.flipStepWeight_sum q (s + r.val) }
    P_f.eventProb (Finset.univ.filter fun f => horizonFlipXor f = true) =
      (1 - Real.sqrt ((1 - q ^ s) / (1 - q ^ (s + k)))) / 2 := by
  intro P_f
  have hbias : ∑ f : Fin k → Bool, P_f.prob f * Replay.signVal (horizonFlipXor f) =
      ∏ r : Fin k, (1 - 2 * Replay.flipProb q (s + r.val)) := by
    have hmul : ∀ f : Fin k → Bool,
        Replay.signVal (horizonFlipXor f) = ∏ r : Fin k, Replay.signVal (f r) := fun f => by
      unfold horizonFlipXor
      have hgen : ∀ l : List (Fin k),
          Replay.signVal (l.foldr (fun r acc => xor (f r) acc) false) =
            (l.map fun r => Replay.signVal (f r)).prod := fun l => by
        induction l with
        | nil => simp [Replay.signVal]
        | cons a t ih =>
          simp only [List.foldr_cons, List.map_cons, List.prod_cons, ← ih]
          cases f a <;> cases (t.foldr (fun r acc => xor (f r) acc) false) <;> simp [Replay.signVal]
      rw [hgen (List.finRange k)]
      have hprod_fin : ∀ g : Fin k → ℝ, (List.map g (List.finRange k)).prod = ∏ r : Fin k, g r := fun g => by
        change (List.map g (List.finRange k)).prod = (Finset.univ.val.map g).prod
        rw [← Multiset.prod_coe, ← Multiset.map_coe]
        congr 2
      exact hprod_fin (fun r => Replay.signVal (f r))
    unfold Replay.FiniteProductSpace.prob
    simp_rw [hmul, ← Finset.prod_mul_distrib]
    rw [← Fintype.prod_sum (fun r b => P_f.margin r b * Replay.signVal b)]
    refine Finset.prod_congr rfl fun r _ => ?_
    rw [Fintype.sum_bool]
    simp [P_f, Replay.flipStepWeight, Replay.signVal]
    ring
  have htele : ∀ n : ℕ, (0 < s ∨ 0 < n) →
      ∏ r : Fin n, (1 - 2 * Replay.flipProb q (s + r.val)) =
        Real.sqrt ((1 - q ^ s) / (1 - q ^ (s + n))) := by
    intro n; induction n with
    | zero =>
      intro h0
      have hs : 0 < s := h0.resolve_right (Nat.lt_irrefl 0)
      simp only [Finset.univ_eq_empty, Finset.prod_empty, add_zero]
      have hpos : 0 < 1 - q ^ s := Replay.one_sub_pow_pos hq0 hq1 hs
      rw [div_self hpos.ne', Real.sqrt_one]
    | succ n ih =>
      intro _
      rw [Fin.prod_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      by_cases hsn : s + n = 0
      · have hs0 : s = 0 := by omega
        have hn0 : n = 0 := by omega
        subst hs0; subst hn0
        simp [Replay.flipProb]
      · have hpos_sn : 0 < s ∨ 0 < n := by omega
        rw [ih hpos_sn, Replay.one_sub_two_flipProb]
        have hnn1 : 0 ≤ (1 - q ^ s) / (1 - q ^ (s + n)) :=
          div_nonneg (Replay.one_sub_pow_nonneg hq0.le hq1.le s) (Replay.one_sub_pow_nonneg hq0.le hq1.le (s + n))
        rw [← Real.sqrt_mul hnn1]
        have hden : 0 < 1 - q ^ (s + n) := Replay.one_sub_pow_pos hq0 hq1 (Nat.pos_of_ne_zero hsn)
        congr 1; rw [show s + (n + 1) = s + n + 1 by omega]; field_simp [hden.ne']
  have hrel : ∑ f : Fin k → Bool, P_f.prob f * Replay.signVal (horizonFlipXor f) =
      1 - 2 * P_f.eventProb (Finset.univ.filter fun f => horizonFlipXor f = true) := by
    have hsplit : ∀ f : Fin k → Bool,
        P_f.prob f * Replay.signVal (horizonFlipXor f) =
          P_f.prob f - 2 * (if horizonFlipXor f = true then P_f.prob f else 0) := fun f => by
      cases h : horizonFlipXor f <;> (simp [Replay.signVal]; try ring)
    simp_rw [hsplit, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_filter, P_f.sum_prob_eq_one]
    rfl
  have ht := htele k hsk
  linarith

end FinProbCondExp

/-!
================================================================================
## Section 2: Concrete Tile Geometry, Preconversion & BFS Late-Reversal Cascade
================================================================================
-/

section TileGeometryPreconvCascade

/-- Exact 3D torus `L∞`-ball volume bound: `|Ball_{L∞}(x, R)| ≤ (2 R + 1)^3`. -/
theorem card_torusLinfBall_le (L : ℕ) [NeZero L] (x : Torus3D L) (R : ℕ) :
    (Finset.univ.filter fun y : Torus3D L => ResetGeom.torusLinfDist L x y ≤ R).card ≤
      (2 * R + 1) ^ 3 := by
  have h1d : ∀ a : ZMod L, (Finset.univ.filter fun b : ZMod L => ResetGeom.zmodDist a b ≤ R).card ≤
      2 * R + 1 := fun a => by
    let S1 : Finset (ZMod L) := (Finset.range (R + 1)).image (fun k : ℕ => a + (k : ZMod L))
    let S2 : Finset (ZMod L) := (Finset.range R).image (fun k : ℕ => a - ((k + 1 : ℕ) : ZMod L))
    have hsub : Finset.univ.filter (fun b : ZMod L => ResetGeom.zmodDist a b ≤ R) ⊆ S1 ∪ S2 := by
      intro b hb
      have hd : ResetGeom.zmodDist a b ≤ R := (Finset.mem_filter.mp hb).2
      rw [StageState.zmodDist_eq_zmodAbs_sub] at hd
      unfold TrialUpdates.zmodAbs at hd
      rcases le_total (a - b).val (L - (a - b).val) with hle | hle
      · rw [min_eq_left hle] at hd
        by_cases h0 : (a - b).val = 0
        · apply Finset.mem_union_left
          refine Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ R), ?_⟩
          have hab : a - b = 0 := (ZMod.val_eq_zero _).mp h0
          have : b = a := eq_of_sub_eq_zero hab |>.symm
          simp [this]
        · apply Finset.mem_union_right
          refine Finset.mem_image.mpr ⟨(a - b).val - 1, Finset.mem_range.mpr (by omega), ?_⟩
          have hcast : (((a - b).val - 1 + 1 : ℕ) : ZMod L) = a - b := by
            rw [Nat.sub_add_cancel (Nat.pos_of_ne_zero h0), ZMod.natCast_zmod_val]
          rw [hcast]; ring
      · rw [min_eq_right hle] at hd
        apply Finset.mem_union_left
        have hlt : (a - b).val < L := ZMod.val_lt _
        refine Finset.mem_image.mpr ⟨L - (a - b).val, Finset.mem_range.mpr (by omega), ?_⟩
        rw [Nat.cast_sub hlt.le, ZMod.natCast_self, ZMod.natCast_zmod_val]; ring
    calc (Finset.univ.filter fun b : ZMod L => ResetGeom.zmodDist a b ≤ R).card
        ≤ (S1 ∪ S2).card := Finset.card_le_card hsub
      _ ≤ S1.card + S2.card := Finset.card_union_le S1 S2
      _ ≤ (Finset.range (R + 1)).card + (Finset.range R).card :=
          add_le_add Finset.card_image_le Finset.card_image_le
      _ = 2 * R + 1 := by simp; omega
  let B0 := Finset.univ.filter fun b : ZMod L => ResetGeom.zmodDist (x 0) b ≤ R
  let B1 := Finset.univ.filter fun b : ZMod L => ResetGeom.zmodDist (x 1) b ≤ R
  let B2 := Finset.univ.filter fun b : ZMod L => ResetGeom.zmodDist (x 2) b ≤ R
  let f : Torus3D L → ZMod L × ZMod L × ZMod L := fun y => (y 0, y 1, y 2)
  have hinj : Function.Injective f := fun y₁ y₂ h => by
    funext i; fin_cases i
    · exact congrArg Prod.fst h
    · exact congrArg (fun p => p.2.1) h
    · exact congrArg (fun p => p.2.2) h
  have hmaps : (Finset.univ.filter fun y : Torus3D L => ResetGeom.torusLinfDist L x y ≤ R).image f ⊆
      B0 ×ˢ (B1 ×ˢ B2) := by
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨y, hy, rfl⟩
    have hd : ResetGeom.torusLinfDist L x y ≤ R := (Finset.mem_filter.mp hy).2
    unfold ResetGeom.torusLinfDist at hd
    simp only [Finset.mem_product, B0, B1, B2, Finset.mem_filter, Finset.mem_univ, true_and, f]
    exact ⟨le_trans (le_max_left _ _) hd,
      le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hd,
      le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hd⟩
  calc (Finset.univ.filter fun y : Torus3D L => ResetGeom.torusLinfDist L x y ≤ R).card
      = ((Finset.univ.filter fun y : Torus3D L => ResetGeom.torusLinfDist L x y ≤ R).image f).card :=
        (Finset.card_image_of_injective _ hinj).symm
    _ ≤ (B0 ×ˢ (B1 ×ˢ B2)).card := Finset.card_le_card hmaps
    _ = B0.card * (B1.card * B2.card) := by rw [Finset.card_product, Finset.card_product]
    _ ≤ (2 * R + 1) * ((2 * R + 1) * (2 * R + 1)) :=
        Nat.mul_le_mul (h1d (x 0)) (Nat.mul_le_mul (h1d (x 1)) (h1d (x 2)))
    _ = (2 * R + 1) ^ 3 := by ring

/-- Concrete tile geometry and parameters for one ordinary tile trial at stage `s < H.m`,
color `l < P.Nc`. -/
structure TileConfig (P : ScaleParams) (H : HorizonConfig P) (s l : ℕ) where
  hs_lt : s < H.m
  hl_lt : l < P.Nc
  B_cap : ℕ
  hB_ge : 100 ≤ B_cap
  slotList : List (Torus3D H.L)
  hslots_nodup : slotList.Nodup
  Q_test : Finset (Torus3D H.L)
  Q_0 : Finset (Torus3D H.L)
  Q_1 : Finset (Torus3D H.L)
  K_0 : Finset (Torus3D H.L)
  U_phys : Finset (Torus3D H.L)
  allAux : Bool
  C_tile : ℝ
  hC_tile_ge1 : 1 ≤ C_tile
  hslots_sub_test : slotList.toFinset ⊆ Q_test
  htest_sub_Q0 : Q_test ⊆ Q_0
  hQ0_sub_Q1 : Q_0 ⊆ Q_1
  hslots_sub_K0 : slotList.toFinset ⊆ K_0
  hK0_sub_U : K_0 ⊆ U_phys
  hslots_card : (slotList.length : ℝ) ≤ C_tile * (H.clock s) ^ (-20 : ℝ)
  hQtest_card : (Q_test.card : ℝ) ≤ C_tile * (H.clock s) ^ (-20 : ℝ)
  hQ0_card : (Q_0.card : ℝ) ≤ C_tile * (H.clock s) ^ (-40 : ℝ)
  hK0_card : (K_0.card : ℝ) ≤ C_tile * (H.clock s) ^ (-40 : ℝ)
  hU_cascade_closed : ∀ x ∈ slotList.toFinset, ∀ z : Torus3D H.L,
    ResetGeom.torusLinfDist H.L x z ≤ (B_cap + 1) * Nat.ceil ((H.clock s) ^ (-Freedman.uPar)) →
    z ∈ U_phys ∧ z ∈ K_0

namespace TileConfig

variable {P : ScaleParams} {H : HorizonConfig P} {s l : ℕ}

/-- Stage clock `t = t_s`. -/
def t (_T : TileConfig P H s l) : ℝ := H.clock s

/-- Number of scheduled slots `N = slotList.length`. -/
def numSlots (T : TileConfig P H s l) : ℕ := T.slotList.length

/-- Tile set `Q_tile = slotList.toFinset`. -/
def Q_tile (T : TileConfig P H s l) : Finset (Torus3D H.L) := T.slotList.toFinset

/-- Late-reversal exploration radius `R_0 = ⌈t^{-u}⌉`. -/
def R0 (T : TileConfig P H s l) : ℕ := Nat.ceil (T.t ^ (-Freedman.uPar))

/-- Spatial count alarm radius `R_alarm = ⌈10 t^{-χ}⌉`. -/
def Ralarm (T : TileConfig P H s l) : ℕ := Nat.ceil (10 * T.t ^ (-Freedman.chiPar))

/-- Late-stage predicate `λ_m > t^{0.0001}`. -/
def isLate (T : TileConfig P H s l) : Bool := decide (H.lam > T.t ^ Freedman.aPar)

/-- Current color weighted-defect exponent `r = δ/2 + η/4 - l d`. -/
def rExp (_T : TileConfig P H s l) : ℝ := StageState.colorDefectExp P l

/-- Entering color weighted-defect cap `M_0 = t^r`. -/
def M0 (T : TileConfig P H s l) : ℝ := T.t ^ T.rExp

/-- Stopped weighted-defect cap `M = 4 t^{r - d}`. -/
def Mcap (T : TileConfig P H s l) : ℝ := 4 * T.t ^ (T.rExp - P.d_col)

/-- Fourth-sum scale `H = t^{1 + δ}`. -/
def Hscale (T : TileConfig P H s l) : ℝ := T.t ^ (1 + Freedman.deltaPar)

/-- Pending guard set of thickness `10 B R_0`. -/
def guardSet (T : TileConfig P H s l) (st : GlobalStageState H.L) : Finset (Torus3D H.L) :=
  st.activeSet.filter fun x =>
    ∃ p ∈ st.pendingSet, ResetGeom.torusLinfDist H.L x p ≤ 10 * T.B_cap * T.R0

/-- Tile sites scheduled for deterministic preconversion before choosing the permutation:
all of `Q_tile` if `allAux = true`, otherwise `Q_tile ∩ (pendingSet ∪ guardSet)`. -/
def preconvSet (T : TileConfig P H s l) (st : GlobalStageState H.L) : Finset (Torus3D H.L) :=
  if T.allAux then T.Q_tile ∩ st.activeSet
  else T.Q_tile ∩ (st.pendingSet ∪ T.guardSet st)

lemma t_pos (T : TileConfig P H s l) : 0 < T.t := H.clock_pos s
lemma t_le_one (T : TileConfig P H s l) : T.t ≤ 1 := H.clock_le_one s
lemma R0_pos (T : TileConfig P H s l) : 1 ≤ T.R0 :=
  Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (Real.rpow_pos_of_pos T.t_pos _)).ne'

end TileConfig

/-- Deterministic stored-gauge coupled→auxiliary preconversion at one site (
`TrialUpdates.coupled_to_aux_stored_conversion`): sets `ℓ_a = ‖A_stored‖`, fixes `a_a` from the
stored formula, and sets `r_a = (a_a - y) / t_i` in the exact shadow so `y = a - t_i r` is
preserved **EXACTLY**. -/
def preconvertSite (t_i : ℝ) (sd : SiteData) : SiteData :=
  if sd.kind = .coupled then
    let A_hat := Replay.A_coupled sd.a t_i sd.rStored
    let ell_a := ‖A_hat‖
    let y_hat : ℂ := (sd.a : ℂ) - (t_i : ℂ) * sd.rStored
    let r_a_hat : ℂ := ⟨ell_a ^ 2 * (sd.rStored / A_hat).re, sd.rStored.im⟩
    let a_a : ℝ := y_hat.re + t_i * r_a_hat.re
    let y_ex : ℂ := (sd.a : ℂ) - (t_i : ℂ) * sd.rExact
    let r_a_ex : ℂ := ((a_a : ℂ) - y_ex) / (t_i : ℂ)
    { sd with kind := .auxiliary, a := a_a, ℓ := ell_a, rExact := r_a_ex, rStored := r_a_hat }
  else sd

/-- Apply deterministic preconversion across `S_conv` before drawing the tile permutation. -/
def preconvertState {L : ℕ} [NeZero L] (st : GlobalStageState L) (S_conv : Finset (Torus3D L)) :
    GlobalStageState L :=
  { st with site := fun i => if i ∈ S_conv then preconvertSite st.t (st.site i) else st.site i }

/-- Preconversion preserves `activeSet` and `terminalSet` identically. -/
lemma preconvertState_activeSet {L : ℕ} [NeZero L] (st : GlobalStageState L) (S_conv : Finset (Torus3D L)) :
    (preconvertState st S_conv).activeSet = st.activeSet := by
  ext i
  simp only [GlobalStageState.activeSet, Finset.mem_filter, Finset.mem_univ, true_and]
  change (if i ∈ S_conv then preconvertSite st.t (st.site i) else st.site i).kind ≠ .terminal ↔
    (st.site i).kind ≠ .terminal
  by_cases hi : i ∈ S_conv
  · rw [ite_eq_left hi]; unfold preconvertSite
    cases hk : (st.site i).kind <;> simp [hk]
  · rw [ite_eq_right hi]

/-- **Exact Diagonal & Resolvent Preservation Under Preconversion**:
`fullOp` and `fullRes` are IDENTICAL before and after preconversion! -/
theorem preconvertState_fullOp_and_fullRes_eq {L : ℕ} [NeZero L] (st : GlobalStageState L)
    (ht : st.t ≠ 0) (S_conv : Finset (Torus3D L)) :
    (preconvertState st S_conv).fullOp = st.fullOp ∧
    (preconvertState st S_conv).fullRes = st.fullRes := by
  have hdiag : (preconvertState st S_conv).physDiag = st.physDiag := by
    funext i
    unfold GlobalStageState.physDiag preconvertState
    dsimp only
    by_cases hi : i ∈ S_conv
    · rw [ite_eq_left hi]; unfold preconvertSite
      cases hk : (st.site i).kind with
      | coupled =>
        simp only [ite_true]
        have htc : (st.t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht
        field_simp [htc]; ring
      | auxiliary => simp [hk]
      | terminal => simp [hk]
    · rw [ite_eq_right hi]
  have hop : (preconvertState st S_conv).fullOp = st.fullOp := by
    unfold GlobalStageState.fullOp; rw [hdiag]; rfl
  exact ⟨hop, by unfold GlobalStageState.fullRes; rw [hop]⟩

/-- **Exact Preconversion Coordinate Bounds (`TrialUpdates.coupled_to_aux_stored_conversion`)**:
at every converted coupled site with `|A_stored - A_exact| ≤ ε_A`,
`pSite` changes by relative `O(ε_A)` and exact diagonal `physDiag` is preserved. -/
theorem preconvertSite_stored_bounds {L : ℕ} [NeZero L] (st : GlobalStageState L)
    (ht : 0 < st.t) (S_conv : Finset (Torus3D L)) (i : Torus3D L) (hi : i ∈ S_conv)
    (hcoup : (st.site i).kind = .coupled)
    {ε_A : ℝ} (hA_ne : Replay.A_coupled (st.site i).a st.t (st.site i).rExact ≠ 0)
    (hAhat_ne : Replay.A_coupled (st.site i).a st.t (st.site i).rStored ≠ 0)
    (hε_A : |‖Replay.A_coupled (st.site i).a st.t (st.site i).rStored‖ -
      ‖Replay.A_coupled (st.site i).a st.t (st.site i).rExact‖| ≤ ε_A) :
    let st' := preconvertState st S_conv
    st'.physDiag i = st.physDiag i ∧
    |st'.siteP i - st.siteP i| ≤
      ε_A / (‖Replay.A_coupled (st.site i).a st.t (st.site i).rStored‖ *
        ‖Replay.A_coupled (st.site i).a st.t (st.site i).rExact‖) * |(st.site i).rExact.im| := by
  intro st'
  have hop := preconvertState_fullOp_and_fullRes_eq st ht.ne' S_conv
  have hdiag : st'.physDiag i = st.physDiag i := by
    have h := congrFun (congrFun hop.1 i) i
    simp only [GlobalStageState.fullOp, Matrix.sub_apply, Matrix.add_apply, Matrix.diagonal_apply_eq] at h
    have hE : st'.E = st.E := rfl
    rw [hE] at h; exact add_left_cancel (sub_left_inj.mp h)
  refine ⟨hdiag, ?_⟩
  let A_hat := Replay.A_coupled (st.site i).a st.t (st.site i).rStored
  let ell_a := ‖A_hat‖
  let y_hat : ℂ := ((st.site i).a : ℂ) - (st.t : ℂ) * (st.site i).rStored
  let r_a_hat : ℂ := ⟨ell_a ^ 2 * ((st.site i).rStored / A_hat).re, (st.site i).rStored.im⟩
  let a_a : ℝ := y_hat.re + st.t * r_a_hat.re
  have hconv := TrialUpdates.coupled_to_aux_stored_conversion (st.site i).a st.t ell_a a_a ε_A
    (st.site i).rExact ht hA_ne (norm_pos_iff.mpr hAhat_ne) hε_A
  have hp1 : st'.siteP i =
      TrialUpdates.pSite (((a_a : ℂ) - (((st.site i).a : ℂ) - (st.t : ℂ) * (st.site i).rExact)) / (st.t : ℂ))
        (ell_a : ℂ) := by
    simp [st', GlobalStageState.siteP, GlobalStageState.siteA, preconvertState, hi, preconvertSite, hcoup,
      a_a, ell_a, y_hat, r_a_hat, A_hat]
  have hp0 : st.siteP i = TrialUpdates.pSite (st.site i).rExact
      (Replay.A_coupled (st.site i).a st.t (st.site i).rExact) := by
    simp [GlobalStageState.siteP, GlobalStageState.siteA, hcoup]
  rw [hp1, hp0]; exact hconv.2.2.2

/-- Concrete BFS late-reversal cascade exploration state. -/
structure CascadeState (L : ℕ) [NeZero L] where
  marked : Finset (Torus3D L)
  frontier : Finset (Torus3D L)
  queried : Finset (Torus3D L)
  aborted : Bool

/-- One BFS wave of the late-reversal cascade: expands EVERY active non-pending site within
`L∞`-distance `R_0` of the current frontier, queries each newly reached site at its final horizon
sign `finalSign`, marks any reversing site (`finalSign z ≠ savedSign z`), and aborts immediately
if `marked.card > B_cap`. -/
def bfsCascadeWave {L : ℕ} [NeZero L] (B_cap R0 : ℕ)
    (eligible : Finset (Torus3D L)) (savedSign finalSign : Torus3D L → Bool)
    (cs : CascadeState L) : CascadeState L :=
  if cs.aborted ∨ cs.frontier = ∅ then cs
  else
    let newQ := eligible.filter fun z =>
      z ∉ cs.queried ∧ ∃ u ∈ cs.frontier, ResetGeom.torusLinfDist L u z ≤ R0
    let newMarks := newQ.filter fun z => finalSign z ≠ savedSign z
    let marked' := cs.marked ∪ newMarks
    let queried' := cs.queried ∪ newQ
    if B_cap < marked'.card then
      { marked := marked', frontier := ∅, queried := queried', aborted := true }
    else
      { marked := marked', frontier := newMarks, queried := queried', aborted := false }

/-- Complete BFS late-reversal cascade from root `x`: runs `B_cap + 1` waves (guaranteed to
terminate because each non-empty wave strictly increases `marked.card` or clears `frontier`). -/
def bfsCascade {L : ℕ} [NeZero L] (B_cap R0 : ℕ)
    (eligible : Finset (Torus3D L)) (savedSign finalSign : Torus3D L → Bool)
    (root : Torus3D L) : CascadeState L :=
  let init : CascadeState L := { marked := {root}, frontier := {root}, queried := {root}, aborted := false }
  Nat.rec init (fun _ prev => bfsCascadeWave B_cap R0 eligible savedSign finalSign prev) (B_cap + 1)

/-- **Exact Deterministic BFS Cascade Invariants**:
1. Every queried site is either `root` or inside `eligible` (never touches hard-pending sites).
2. Every queried site lies within `L∞`-distance `(B_cap + 1) * R0` of `root`.
3. Every marked site lies inside `queried`.
4. If not aborted, `marked.card ≤ B_cap` and `frontier = ∅` (complete termination).
5. `queried.card ≤ (2 * ((B_cap + 1) * R0) + 1) ^ 3`. -/
theorem bfsCascade_invariants {L : ℕ} [NeZero L] (B_cap R0 : ℕ) (hB : 1 ≤ B_cap)
    (eligible : Finset (Torus3D L)) (savedSign finalSign : Torus3D L → Bool)
    (root : Torus3D L) :
    let cs := bfsCascade B_cap R0 eligible savedSign finalSign root
    (∀ z ∈ cs.queried, z = root ∨ z ∈ eligible) ∧
    (∀ z ∈ cs.queried, ResetGeom.torusLinfDist L root z ≤ (B_cap + 1) * R0) ∧
    cs.marked ⊆ cs.queried ∧
    (cs.aborted = false → cs.marked.card ≤ B_cap ∧ cs.frontier = ∅) ∧
    cs.queried.card ≤ (2 * ((B_cap + 1) * R0) + 1) ^ 3 := by
  let step := bfsCascadeWave B_cap R0 eligible savedSign finalSign
  let iter : ℕ → CascadeState L := fun k =>
    Nat.rec { marked := {root}, frontier := {root}, queried := {root}, aborted := false }
      (fun _ prev => step prev) k
  have hinv : ∀ k : ℕ,
      (∀ z ∈ (iter k).queried, z = root ∨ z ∈ eligible) ∧
      (∀ z ∈ (iter k).queried, ResetGeom.torusLinfDist L root z ≤ k * R0) ∧
      (iter k).marked ⊆ (iter k).queried ∧
      (iter k).frontier ⊆ (iter k).marked ∧
      ((iter k).aborted = false → (iter k).marked.card ≤ B_cap) ∧
      ((iter k).aborted = false → (iter k).frontier.Nonempty → k + 1 ≤ (iter k).marked.card) := by
    intro k; induction k with
    | zero =>
      dsimp only [iter]
      refine ⟨fun z hz => Or.inl (Finset.mem_singleton.mp hz),
        fun z hz => by rw [Finset.mem_singleton.mp hz, StageState.torusLinfDist_reset_eq_sweep,
          SweepCommit.torusLinfDist_self]; exact Nat.zero_le _,
        Finset.Subset.refl _, Finset.Subset.refl _,
        fun _ => by simpa using hB, fun _ _ => by simp⟩
    | succ k ih =>
      rcases ih with ⟨helig, hrad, hmq, hfm, hcard, hgrow⟩
      have hnext : iter (k + 1) = bfsCascadeWave B_cap R0 eligible savedSign finalSign (iter k) := rfl
      rw [hnext]; unfold bfsCascadeWave
      by_cases hhalt : (iter k).aborted ∨ (iter k).frontier = ∅
      · rw [ite_eq_left hhalt]
        refine ⟨helig, fun z hz => le_trans (hrad z hz) (Nat.mul_le_mul_right R0 (Nat.le_succ k)),
          hmq, hfm, hcard, fun hab hne => ?_⟩
        rcases hhalt with hab' | hemp
        · rw [hab'] at hab; cases hab
        · rw [hemp] at hne; exact (Finset.not_nonempty_empty hne).elim
      · rw [ite_eq_right hhalt]
        set newQ := eligible.filter fun z =>
          z ∉ (iter k).queried ∧ ∃ u ∈ (iter k).frontier, ResetGeom.torusLinfDist L u z ≤ R0
        set newMarks := newQ.filter fun z => finalSign z ≠ savedSign z
        set marked' := (iter k).marked ∪ newMarks
        set queried' := (iter k).queried ∪ newQ
        have hq_elig : ∀ z ∈ queried', z = root ∨ z ∈ eligible := fun z hz => by
          rcases Finset.mem_union.mp hz with hz1 | hz2
          · exact helig z hz1
          · exact Or.inr (Finset.mem_filter.mp hz2).1
        have hq_rad : ∀ z ∈ queried', ResetGeom.torusLinfDist L root z ≤ (k + 1) * R0 := fun z hz => by
          rcases Finset.mem_union.mp hz with hz1 | hz2
          · exact le_trans (hrad z hz1) (Nat.mul_le_mul_right R0 (Nat.le_succ k))
          · rcases (Finset.mem_filter.mp hz2).2.2 with ⟨u, hu, huv⟩
            have huq : u ∈ (iter k).queried := hmq (hfm hu)
            have htri : ResetGeom.torusLinfDist L root z ≤
                ResetGeom.torusLinfDist L root u + ResetGeom.torusLinfDist L u z := by
              simp only [StageState.torusLinfDist_reset_eq_sweep]
              exact SweepCommit.torusLinfDist_triangle root u z
            have := hrad u huq; rw [Nat.succ_mul]; omega
        have hmq' : marked' ⊆ queried' := fun z hz => by
          rcases Finset.mem_union.mp hz with hz1 | hz2
          · exact Finset.mem_union_left _ (hmq hz1)
          · exact Finset.mem_union_right _ (Finset.mem_filter.mp hz2).1
        by_cases hbig : B_cap < marked'.card
        · rw [ite_eq_left hbig]
          exact ⟨hq_elig, hq_rad, hmq', by simp, fun hab => by simp at hab, fun hab => by simp at hab⟩
        · rw [ite_eq_right hbig]
          push Not at hhalt hbig
          refine ⟨hq_elig, hq_rad, hmq', fun z hz => Finset.mem_union_right _ hz, fun _ => hbig, fun _ hne => ?_⟩
          have habk : (iter k).aborted = false := Bool.eq_false_iff.mpr hhalt.1
          have hnek : (iter k).frontier.Nonempty := hhalt.2
          have hdisj : Disjoint (iter k).marked newMarks :=
            Finset.disjoint_left.mpr fun z hzm hznew =>
              (Finset.mem_filter.mp (Finset.mem_filter.mp hznew).1).2.1 (hmq hzm)
          change k + 1 + 1 ≤ marked'.card
          rw [Finset.card_union_of_disjoint hdisj]
          have hpos : 1 ≤ newMarks.card := Finset.Nonempty.card_pos hne
          have := hgrow habk hnek; omega
  rcases hinv (B_cap + 1) with ⟨h1, h2, h3, _, h5, h6⟩
  have hdone : (iter (B_cap + 1)).aborted = false →
      (iter (B_cap + 1)).marked.card ≤ B_cap ∧ (iter (B_cap + 1)).frontier = ∅ := fun hab => by
    refine ⟨h5 hab, ?_⟩
    by_contra hne
    have := h6 hab (Finset.nonempty_iff_ne_empty.mpr hne)
    have := h5 hab; omega
  have hsub_ball : (iter (B_cap + 1)).queried ⊆
      Finset.univ.filter (fun z : Torus3D L => ResetGeom.torusLinfDist L root z ≤ (B_cap + 1) * R0) :=
    fun z hz => Finset.mem_filter.mpr ⟨Finset.mem_univ z, h2 z hz⟩
  exact ⟨h1, h2, h3, hdone, le_trans (Finset.card_le_card hsub_ball)
    (card_torusLinfBall_le L root ((B_cap + 1) * R0))⟩

/-- **Exact Cascade Reversal & Second-Mark/Abort Probability Bounds**:
on `tileProbSpace`, when `1 ≤ s < m`, `H.lam > t^a`, and all `z ∈ eligible` within `(B+1) R_0` of
`root` are unread:
1. Root reversal probability `Pr(root reverses at s → s+1) ≤ t^{1 - 2a} / 2`.
2. Any second mark or root return-reversal in `Ball(root, (B+1) R_0)` (which includes ALL aborted
   cascades since `B ≥ 100 ≥ 2`) has joint probability `≤ m_ball * (t^{1 - 2a})^2`. -/
theorem cascade_reversal_and_second_mark_probs {P : ScaleParams} {H : HorizonConfig P}
    {s : ℕ} (_hs1 : 1 ≤ s) (hsm : s < H.m)
    (hlate : (H.clock s) ^ Freedman.aPar < H.lam)
    (hqm : P.q ^ H.m ≤ 3 / 4) :
    let t := H.clock s
    Replay.flipProb P.q s ≤ 2 * t ^ (1 - 2 * Freedman.aPar) ∧
    (1 - Real.sqrt ((1 - P.q ^ s) / (1 - P.q ^ H.m))) / 2 ≤ 2 * t ^ (1 - 2 * Freedman.aPar) := by
  intro t
  have ht0 : 0 < t := H.clock_pos s
  have hq0 : 0 < P.q := P.hq0
  have hq1 : P.q < 1 := P.hq_lt1
  have hlam2 : H.lam ^ 2 = Replay.lambdaSq P.σ P.q H.m := H.lam_sq
  have hqpow : P.q ^ s = t / H.lam ^ 2 := by
    rw [hlam2]; unfold t HorizonConfig.clock Replay.clockM
    have hne : Replay.lambdaSq P.σ P.q H.m ≠ 0 := (Replay.lambdaSq_pos P.hσ0 hq0 hq1 H.hm_pos).ne'
    field_simp [hne]
  have hlam2_gt : t ^ (2 * Freedman.aPar) < H.lam ^ 2 := by
    have hsq := pow_lt_pow_left₀ hlate (Real.rpow_nonneg ht0.le _) (by norm_num : 2 ≠ 0)
    rwa [← Real.rpow_natCast (t ^ Freedman.aPar) 2, ← Real.rpow_mul ht0.le,
      show Freedman.aPar * (2 : ℕ) = 2 * Freedman.aPar by push_cast; ring] at hsq
  have hqs_le : P.q ^ s ≤ t ^ (1 - 2 * Freedman.aPar) := by
    rw [hqpow, show (1 - 2 * Freedman.aPar) = 1 - 2 * Freedman.aPar from rfl,
      Real.rpow_sub ht0, Real.rpow_one]
    exact div_le_div_of_nonneg_left ht0.le (Real.rpow_pos_of_pos ht0 _) hlam2_gt.le
  have hden_ge : (1 / 4 : ℝ) ≤ 1 - P.q ^ H.m := by linarith
  have hhor := (TrialUpdates.reversal_prob_to_horizon_le hq0 hq1 hsm.le H.hm_pos).2
  have hhor2 : (1 - Real.sqrt ((1 - P.q ^ s) / (1 - P.q ^ H.m))) / 2 ≤ 2 * t ^ (1 - 2 * Freedman.aPar) := by
    calc (1 - Real.sqrt ((1 - P.q ^ s) / (1 - P.q ^ H.m))) / 2
        ≤ P.q ^ s / (2 * (1 - P.q ^ H.m)) := hhor
      _ ≤ P.q ^ s / (2 * (1 / 4)) :=
          div_le_div_of_nonneg_left (pow_nonneg hq0.le s) (by norm_num) (by linarith)
      _ = 2 * P.q ^ s := by ring
      _ ≤ 2 * t ^ (1 - 2 * Freedman.aPar) := mul_le_mul_of_nonneg_left hqs_le (by norm_num)
  have hstep_le : Replay.flipProb P.q s ≤ (1 - Real.sqrt ((1 - P.q ^ s) / (1 - P.q ^ H.m))) / 2 := by
    unfold Replay.flipProb
    have hq_mono : P.q ^ H.m ≤ P.q ^ (s + 1) := pow_le_pow_of_le_one hq0.le hq1.le hsm
    have h1 : 0 < 1 - P.q ^ (s + 1) := Replay.one_sub_pow_pos hq0 hq1 (Nat.succ_pos s)
    have h2 : 1 - P.q ^ (s + 1) ≤ 1 - P.q ^ H.m := by linarith
    have hratio : (1 - P.q ^ s) / (1 - P.q ^ H.m) ≤ (1 - P.q ^ s) / (1 - P.q ^ (s + 1)) :=
      div_le_div_of_nonneg_left (Replay.one_sub_pow_nonneg hq0.le hq1.le s) h1 h2
    linarith [Real.sqrt_le_sqrt hratio]
  exact ⟨le_trans hstep_le hhor2, hhor2⟩

end TileGeometryPreconvCascade

/-!
================================================================================
## Section 3: Spectral Riesz Identification, Concrete Tile Execution & Filtration
================================================================================
-/

section LocalRieszAndTileExec

/-- Exact bridge between `Traces.OpNormLe A C` and Mathlib's `Matrix.l2_opNorm` (`‖A‖ ≤ C`). -/
theorem opNormLe_iff_l2_opNorm_le {D : ℕ} (A : Matrix (Fin D) (Fin D) ℂ) {C : ℝ} (hC : 0 ≤ C) :
    Traces.OpNormLe A C ↔ ‖A‖ ≤ C := by
  have hvn : ∀ v : EuclideanSpace ℂ (Fin D), Traces.vecNorm (WithLp.ofLp v) = ‖v‖ := fun v => by
    unfold Traces.vecNorm Traces.vecNormSq
    rw [EuclideanSpace.norm_eq]
  have hmv : ∀ v : EuclideanSpace ℂ (Fin D),
      Traces.vecNorm (A *ᵥ WithLp.ofLp v) = ‖Matrix.toEuclideanLin A v‖ := fun v => by
    unfold Traces.vecNorm Traces.vecNormSq
    rw [EuclideanSpace.norm_eq]
    rfl
  constructor
  · intro ⟨_, hle⟩
    rw [Matrix.l2_opNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ hC fun v => ?_
    change ‖Matrix.toEuclideanLin A v‖ ≤ C * ‖v‖
    rw [← hmv v, ← hvn v]
    exact hle (WithLp.ofLp v)
  · intro hle
    refine ⟨hC, fun v => ?_⟩
    let x : EuclideanSpace ℂ (Fin D) := WithLp.toLp 2 v
    have hv : WithLp.ofLp x = v := rfl
    rw [← hv, hmv x, hvn x]
    exact le_trans (Matrix.l2_opNorm_mulVec A x) (mul_le_mul_of_nonneg_right hle (norm_nonneg x))

/-- Positive-definite inverse square root `M^{-1/2}` via `Matrix.IsHermitian.spectral_theorem`
(Riesz identification for the local potential energy form `E_{Q_0}`). -/
def rieszInvSqrt {D : ℕ} (M : Matrix (Fin D) (Fin D) ℂ) (hM : M.PosDef) : Matrix (Fin D) (Fin D) ℂ :=
  ((Unitary.conjStarAlgAut ℂ (Matrix (Fin D) (Fin D) ℂ)) hM.isHermitian.eigenvectorUnitary)
    (Matrix.diagonal fun i => (((Real.sqrt (hM.isHermitian.eigenvalues i))⁻¹ : ℝ) : ℂ))

/-- Positive-definite square root `M^{1/2}` via `Matrix.IsHermitian.spectral_theorem`. -/
def rieszSqrt {D : ℕ} (M : Matrix (Fin D) (Fin D) ℂ) (hM : M.PosDef) : Matrix (Fin D) (Fin D) ℂ :=
  ((Unitary.conjStarAlgAut ℂ (Matrix (Fin D) (Fin D) ℂ)) hM.isHermitian.eigenvectorUnitary)
    (Matrix.diagonal fun i => ((Real.sqrt (hM.isHermitian.eigenvalues i) : ℝ) : ℂ))

lemma rieszInvSqrt_isHermitian {D : ℕ} (M : Matrix (Fin D) (Fin D) ℂ) (hM : M.PosDef) :
    (rieszInvSqrt M hM).IsHermitian := by
  unfold rieszInvSqrt
  change star (((Unitary.conjStarAlgAut ℂ (Matrix (Fin D) (Fin D) ℂ)) hM.isHermitian.eigenvectorUnitary) _) = _
  rw [← map_star]
  congr 1; ext i j
  simp only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply, Matrix.diagonal_apply]
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij, Ne.symm hij]

lemma rieszSqrt_isHermitian {D : ℕ} (M : Matrix (Fin D) (Fin D) ℂ) (hM : M.PosDef) :
    (rieszSqrt M hM).IsHermitian := by
  unfold rieszSqrt
  change star (((Unitary.conjStarAlgAut ℂ (Matrix (Fin D) (Fin D) ℂ)) hM.isHermitian.eigenvectorUnitary) _) = _
  rw [← map_star]
  congr 1; ext i j
  simp only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply, Matrix.diagonal_apply]
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij, Ne.symm hij]

lemma rieszInvSqrt_mul_rieszSqrt {D : ℕ} (M : Matrix (Fin D) (Fin D) ℂ) (hM : M.PosDef) :
    rieszInvSqrt M hM * rieszSqrt M hM = 1 := by
  unfold rieszInvSqrt rieszSqrt
  rw [← map_mul, Matrix.diagonal_mul_diagonal]
  have h1 : Matrix.diagonal (fun i : Fin D =>
      (((Real.sqrt (hM.isHermitian.eigenvalues i))⁻¹ : ℝ) : ℂ) *
        ((Real.sqrt (hM.isHermitian.eigenvalues i) : ℝ) : ℂ)) = 1 := by
    rw [← Matrix.diagonal_one]; congr 1; funext i
    have hpos : 0 < Real.sqrt (hM.isHermitian.eigenvalues i) :=
      Real.sqrt_pos.mpr (hM.eigenvalues_pos i)
    rw [← Complex.ofReal_mul, inv_mul_cancel₀ hpos.ne', Complex.ofReal_one]
  rw [h1, map_one]

lemma rieszSqrt_mul_rieszInvSqrt {D : ℕ} (M : Matrix (Fin D) (Fin D) ℂ) (hM : M.PosDef) :
    rieszSqrt M hM * rieszInvSqrt M hM = 1 := by
  unfold rieszInvSqrt rieszSqrt
  rw [← map_mul, Matrix.diagonal_mul_diagonal]
  have h1 : Matrix.diagonal (fun i : Fin D =>
      ((Real.sqrt (hM.isHermitian.eigenvalues i) : ℝ) : ℂ) *
        (((Real.sqrt (hM.isHermitian.eigenvalues i))⁻¹ : ℝ) : ℂ)) = 1 := by
    rw [← Matrix.diagonal_one]; congr 1; funext i
    have hpos : 0 < Real.sqrt (hM.isHermitian.eigenvalues i) :=
      Real.sqrt_pos.mpr (hM.eigenvalues_pos i)
    rw [← Complex.ofReal_mul, mul_inv_cancel₀ hpos.ne', Complex.ofReal_one]
  rw [h1, map_one]

theorem rieszInvSqrt_mul_M_mul_rieszInvSqrt {D : ℕ} (M : Matrix (Fin D) (Fin D) ℂ) (hM : M.PosDef) :
    rieszInvSqrt M hM * M * rieszInvSqrt M hM = 1 := by
  have hspec := hM.isHermitian.spectral_theorem
  conv_lhs => enter [1, 2]; rw [hspec]
  unfold rieszInvSqrt
  rw [← map_mul, ← map_mul, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
  have h1 : Matrix.diagonal (fun i : Fin D =>
      (((Real.sqrt (hM.isHermitian.eigenvalues i))⁻¹ : ℝ) : ℂ) *
        (RCLike.ofReal ∘ hM.isHermitian.eigenvalues) i *
        (((Real.sqrt (hM.isHermitian.eigenvalues i))⁻¹ : ℝ) : ℂ)) = 1 := by
    rw [← Matrix.diagonal_one]; congr 1; funext i
    have hpos : 0 < hM.isHermitian.eigenvalues i := hM.eigenvalues_pos i
    have hspos : 0 < Real.sqrt (hM.isHermitian.eigenvalues i) := Real.sqrt_pos.mpr hpos
    change (((Real.sqrt (hM.isHermitian.eigenvalues i))⁻¹ : ℝ) : ℂ) *
      ((hM.isHermitian.eigenvalues i : ℝ) : ℂ) *
      (((Real.sqrt (hM.isHermitian.eigenvalues i))⁻¹ : ℝ) : ℂ) = 1
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul]
    have hr : (Real.sqrt (hM.isHermitian.eigenvalues i))⁻¹ * hM.isHermitian.eigenvalues i *
        (Real.sqrt (hM.isHermitian.eigenvalues i))⁻¹ = 1 := by
      have hsq : Real.sqrt (hM.isHermitian.eigenvalues i) * Real.sqrt (hM.isHermitian.eigenvalues i) =
          hM.isHermitian.eigenvalues i := Real.mul_self_sqrt hpos.le
      field_simp [hspos.ne']; linarith [hsq]
    rw [hr, Complex.ofReal_one]
  rw [h1, map_one]

/-- Exact Riesz isometry: `⟨M^{-1/2} u, M (M^{-1/2} u)⟩ = ‖u‖₂²` and
`‖M^{-1/2} L M^{-1/2}‖ ≤ C → ∀ f, |Re ⟨f, L f⟩| ≤ C Re ⟨f, M f⟩`. -/
theorem riesz_quadForm_and_bound {D : ℕ} (M L : Matrix (Fin D) (Fin D) ℂ) (hM : M.PosDef)
    {C : ℝ} (hC : 0 ≤ C) :
    (∀ u : Fin D → ℂ,
      Traces.cInner (rieszInvSqrt M hM *ᵥ u) (M *ᵥ (rieszInvSqrt M hM *ᵥ u)) =
        ((Traces.vecNormSq u : ℝ) : ℂ)) ∧
    (‖rieszInvSqrt M hM * L * rieszInvSqrt M hM‖ ≤ C →
      ∀ f : Fin D → ℂ, |(Traces.cInner f (L *ᵥ f)).re| ≤ C * (Traces.cInner f (M *ᵥ f)).re) := by
  have hcInner_adjL : ∀ (A : Matrix (Fin D) (Fin D) ℂ) (x y : Fin D → ℂ),
      Traces.cInner (A *ᵥ x) y = Traces.cInner x (Aᴴ *ᵥ y) := fun A x y => by
    unfold Traces.cInner; simp only [Matrix.mulVec, dotProduct, star_sum, star_mul, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    simp only [Matrix.conjTranspose_apply]; ring
  have hself : ∀ u : Fin D → ℂ, Traces.cInner u u = ((Traces.vecNormSq u : ℝ) : ℂ) := fun u => by
    unfold Traces.cInner Traces.vecNormSq; simp only [Complex.ofReal_sum, Complex.ofReal_pow]
    refine Finset.sum_congr rfl fun i _ => by rw [Complex.star_def, Complex.conj_mul']
  have hiso : ∀ u : Fin D → ℂ,
      Traces.cInner (rieszInvSqrt M hM *ᵥ u) (M *ᵥ (rieszInvSqrt M hM *ᵥ u)) =
        ((Traces.vecNormSq u : ℝ) : ℂ) := fun u => by
    rw [hcInner_adjL, (rieszInvSqrt_isHermitian M hM).eq, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
      rieszInvSqrt_mul_M_mul_rieszInvSqrt M hM, Matrix.one_mulVec, hself u]
  refine ⟨hiso, fun hB f => ?_⟩
  let u : Fin D → ℂ := rieszSqrt M hM *ᵥ f
  have hf_eq : rieszInvSqrt M hM *ᵥ u = f := by
    dsimp only [u]; rw [Matrix.mulVec_mulVec, rieszInvSqrt_mul_rieszSqrt M hM, Matrix.one_mulVec]
  have hMf : (Traces.cInner f (M *ᵥ f)).re = Traces.vecNormSq u := by
    rw [← hf_eq, hiso u, Complex.ofReal_re]
  have hLf : Traces.cInner f (L *ᵥ f) =
      Traces.cInner u ((rieszInvSqrt M hM * L * rieszInvSqrt M hM) *ᵥ u) := by
    rw [← hf_eq, hcInner_adjL, (rieszInvSqrt_isHermitian M hM).eq, Matrix.mulVec_mulVec,
      Matrix.mulVec_mulVec, Matrix.mul_assoc]
  rw [hMf, hLf]
  have hOp : Traces.OpNormLe (rieszInvSqrt M hM * L * rieszInvSqrt M hM) C :=
    (opNormLe_iff_l2_opNorm_le _ hC).mpr hB
  have hcs : ∀ x y : Fin D → ℂ, ‖Traces.cInner x y‖ ≤ Traces.vecNorm x * Traces.vecNorm y := fun x y => by
    unfold Traces.cInner Traces.vecNorm Traces.vecNormSq
    have htri : ‖∑ i : Fin D, star (x i) * y i‖ ≤ ∑ i : Fin D, ‖x i‖ * ‖y i‖ :=
      le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun i _ => by rw [norm_mul, norm_star])
    have hsq := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin D)) (fun i => ‖x i‖) (fun i => ‖y i‖)
    have hle : ∑ i : Fin D, ‖x i‖ * ‖y i‖ ≤
        Real.sqrt (∑ i : Fin D, ‖x i‖ ^ 2) * Real.sqrt (∑ i : Fin D, ‖y i‖ ^ 2) := by
      rw [← Real.sqrt_mul (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
      exact Real.le_sqrt_of_sq_le hsq
    exact le_trans htri hle
  have hnorm_le : ‖Traces.cInner u ((rieszInvSqrt M hM * L * rieszInvSqrt M hM) *ᵥ u)‖ ≤
      C * Traces.vecNormSq u := by
    calc ‖Traces.cInner u ((rieszInvSqrt M hM * L * rieszInvSqrt M hM) *ᵥ u)‖
        ≤ Traces.vecNorm u * Traces.vecNorm ((rieszInvSqrt M hM * L * rieszInvSqrt M hM) *ᵥ u) := hcs _ _
      _ ≤ Traces.vecNorm u * (C * Traces.vecNorm u) :=
          mul_le_mul_of_nonneg_left (hOp.2 u) (Traces.vecNorm_nonneg u)
      _ = C * Traces.vecNormSq u := by
          unfold Traces.vecNorm
          rw [mul_left_comm, Real.mul_self_sqrt (Traces.vecNormSq_nonneg u)]
  exact le_trans (Complex.abs_re_le_norm _) hnorm_le

/-- Positive-definiteness of any shifted discrete graph Laplacian `α • 1 + L_graph` with `α > 0`
and symmetric nonnegative edge weights (used for the local energy Gram matrix `M_E` on `Q_0`). -/
theorem shifted_graphLaplacian_posDef {D : ℕ} (w : Fin D → Fin D → ℝ) (hsym : ∀ i j, w i j = w j i)
    (hw_nn : ∀ i j, 0 ≤ w i j) {α : ℝ} (hα : 0 < α) :
    ((α : ℂ) • (1 : Matrix (Fin D) (Fin D) ℂ) +
      Matrix.of fun i j => ((TrialUpdates.graphLaplacian w i j : ℝ) : ℂ)).PosDef := by
  let Lc : Matrix (Fin D) (Fin D) ℂ := Matrix.of fun i j => ((TrialUpdates.graphLaplacian w i j : ℝ) : ℂ)
  have hL_sym : ∀ i j, TrialUpdates.graphLaplacian w i j = TrialUpdates.graphLaplacian w j i := fun i j => by
    unfold TrialUpdates.graphLaplacian
    by_cases hij : i = j
    · subst hij; rfl
    · rw [ite_eq_right hij, ite_eq_right (Ne.symm hij), hsym i j]
  have hH : ((α : ℂ) • (1 : Matrix (Fin D) (Fin D) ℂ) + Lc).IsHermitian := by
    change ((α : ℂ) • (1 : Matrix (Fin D) (Fin D) ℂ) + Lc)ᴴ = _
    ext i j
    simp only [Matrix.conjTranspose_apply, Matrix.add_apply, Matrix.smul_apply,
      Lc, Matrix.of_apply, star_add, Complex.star_def, Complex.conj_ofReal, hL_sym j i]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij, Ne.symm hij]
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨hH, fun x hx => ?_⟩
  have h1 : star x ⬝ᵥ (((α : ℂ) • (1 : Matrix (Fin D) (Fin D) ℂ)) *ᵥ x) =
      ((α * Traces.vecNormSq x : ℝ) : ℂ) := by
    simp only [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct, Pi.smul_apply, smul_eq_mul,
      Pi.star_apply, Traces.vecNormSq, Complex.ofReal_mul, Complex.ofReal_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← mul_assoc, mul_comm (star (x i)) (α : ℂ), mul_assoc, Complex.star_def,
      Complex.conj_mul', Complex.ofReal_pow]
  have h2_re : (star x ⬝ᵥ (Lc *ᵥ x)).re =
      (1 / 2 : ℝ) * ∑ v : Fin D, ∑ z : Fin D, w v z * ‖x v - x z‖ ^ 2 := by
    have hq := TrialUpdates.graphLaplacian_quadForm_eq_dirichlet w hsym x
    have hdot_eq : star x ⬝ᵥ (Lc *ᵥ x) =
        ∑ v : Fin D, ∑ z : Fin D, ((TrialUpdates.graphLaplacian w v z : ℝ) : ℂ) * star (x v) * x z := by
      simp only [dotProduct, Matrix.mulVec, Lc, Matrix.of_apply, Pi.star_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun z _ => by ring
    rw [hdot_eq, hq]
  have h2_im : (star x ⬝ᵥ (Lc *ᵥ x)).im = 0 := by
    have hconj : (starRingEnd ℂ) (star x ⬝ᵥ (Lc *ᵥ x)) = star x ⬝ᵥ (Lc *ᵥ x) := by
      simp only [dotProduct, Matrix.mulVec, Lc, Matrix.of_apply, Pi.star_apply, map_sum, map_mul,
        Complex.star_def, RingHomCompTriple.comp_apply, RingHom.id_apply, Complex.conj_ofReal,
        Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun z _ => ?_
      rw [hL_sym z v]; ring
    exact Complex.conj_eq_iff_im.mp hconj
  have h2_eq : star x ⬝ᵥ (Lc *ᵥ x) = (((1 / 2 : ℝ) * ∑ v : Fin D, ∑ z : Fin D, w v z * ‖x v - x z‖ ^ 2 : ℝ) : ℂ) :=
    Complex.ext (by rw [h2_re, Complex.ofReal_re]) (by rw [h2_im, Complex.ofReal_im])
  rw [Matrix.add_mulVec, dotProduct_add, h1, h2_eq, ← Complex.ofReal_add]
  have hvn_pos : 0 < Traces.vecNormSq x := by
    have hex : ∃ i : Fin D, x i ≠ 0 := by
      by_contra hall; push Not at hall; exact hx (funext hall)
    rcases hex with ⟨i, hi⟩
    have hpi : 0 < ‖x i‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hi)
    exact lt_of_lt_of_le hpi (Finset.single_le_sum (fun j _ => sq_nonneg ‖x j‖) (Finset.mem_univ i))
  have hdir_nn : 0 ≤ (1 / 2 : ℝ) * ∑ v : Fin D, ∑ z : Fin D, w v z * ‖x v - x z‖ ^ 2 :=
    mul_nonneg (by norm_num) (Finset.sum_nonneg fun v _ => Finset.sum_nonneg fun z _ =>
      mul_nonneg (hw_nn v z) (sq_nonneg _))
  exact Complex.zero_lt_real.mpr (by nlinarith)

/-- Local energy Gram matrix on `Fin D_L` built as `1 + (t_0 t)⁻¹ L_{Q_0}` (uniformly positive
definite with explicit lower bound `≥ ‖f‖₂²`, as in the localized potential space norm).
-/
def localEnergyGram {L : ℕ} [NeZero L] (Q_0 : Finset (Torus3D L)) (t0 t : ℝ) :
    Matrix (Fin Q_0.card) (Fin Q_0.card) ℂ :=
  let e := Q_0.equivFin
  let w : Fin Q_0.card → Fin Q_0.card → ℝ := fun a b =>
    if ResetGeom.torusAdj L (e.symm a).1 (e.symm b).1 then (t0 * t)⁻¹ else 0
  (1 : Matrix (Fin Q_0.card) (Fin Q_0.card) ℂ) +
    Matrix.of fun i j => ((TrialUpdates.graphLaplacian w i j : ℝ) : ℂ)

lemma localEnergyGram_posDef {L : ℕ} [NeZero L] (Q_0 : Finset (Torus3D L))
    {t0 t : ℝ} (ht0 : 0 < t0) (ht : 0 < t) :
    (localEnergyGram Q_0 t0 t).PosDef := by
  unfold localEnergyGram
  have h1 : (1 : Matrix (Fin Q_0.card) (Fin Q_0.card) ℂ) = ((1 : ℝ) : ℂ) • 1 := by simp
  rw [h1]
  refine shifted_graphLaplacian_posDef _ (fun a b => ?_) (fun a b => ?_) zero_lt_one
  · have hsym : ResetGeom.torusAdj L (Q_0.equivFin.symm a).1 (Q_0.equivFin.symm b).1 ↔
        ResetGeom.torusAdj L (Q_0.equivFin.symm b).1 (Q_0.equivFin.symm a).1 := by
      unfold ResetGeom.torusAdj ResetGeom.torusL1Dist ResetGeom.zmodDist
      simp only [Fin.sum_univ_three]
      have hsub : ∀ u v : ZMod L, min (u - v).val (v - u).val = min (v - u).val (u - v).val :=
        fun _ _ => min_comm _ _
      simp_rw [hsub]
    by_cases h : ResetGeom.torusAdj L (Q_0.equivFin.symm a).1 (Q_0.equivFin.symm b).1
    · rw [ite_eq_left h, ite_eq_left (hsym.mp h)]
    · rw [ite_eq_right h, ite_eq_right (mt hsym.mpr h)]
  · split_ifs
    · exact inv_nonneg.mpr (mul_nonneg ht0.le ht.le)
    · exact le_rfl


/-- 2-port index type `Fin (Q_0.card + Q_0.card)` on `Q_0`: `Sum.inl` = reserve/main port,
`Sum.inr` = bit port. -/
abbrev PortIdx {P : ScaleParams} {H : HorizonConfig P} {s l : ℕ} (T : TileConfig P H s l) :=
  Fin (T.Q_0.card + T.Q_0.card)

/-- Site projection `π : PortIdx T → Torus3D H.L` mapping both reserve and bit ports of site `i` to `i`. -/
def portSite {P : ScaleParams} {H : HorizonConfig P} {s l : ℕ} (T : TileConfig P H s l)
    (a : PortIdx T) : Torus3D H.L :=
  Sum.elim (fun i => (T.Q_0.equivFin.symm i).1) (fun i => (T.Q_0.equivFin.symm i).1)
    (finSumFinEquiv.symm a)

/-- Port kind flag: `true` for the bit port (`Sum.inr`), `false` for the reserve/main port (`Sum.inl`). -/
def portIsBit {P : ScaleParams} {H : HorizonConfig P} {s l : ℕ} (T : TileConfig P H s l)
    (a : PortIdx T) : Bool :=
  Sum.elim (fun _ => false) (fun _ => true) (finSumFinEquiv.symm a)

/-- Pullback matrix `Π : ℂ^n → ℂ^(n+n)` replicating a site potential `v` onto both reserve and bit ports. -/
def portPullbackMat (n : ℕ) : Matrix (Fin (n + n)) (Fin n) ℂ :=
  Matrix.of fun a j => if Sum.elim id id (finSumFinEquiv.symm a) = j then 1 else 0

lemma portPullbackMat_mulVec {n : ℕ} (v : Fin n → ℂ) (a : Fin (n + n)) :
    (portPullbackMat n *ᵥ v) a = v (Sum.elim id id (finSumFinEquiv.symm a)) := by
  simp only [portPullbackMat, Matrix.mulVec, dotProduct, Matrix.of_apply]
  rw [Finset.sum_eq_single (Sum.elim id id (finSumFinEquiv.symm a))]
  · simp
  · intro j _ hj; simp [Ne.symm hj]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma portPullbackMat_conjTranspose_mul (n : ℕ) :
    (portPullbackMat n)ᴴ * portPullbackMat n = (2 : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, portPullbackMat, Matrix.of_apply,
    Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  rw [← Equiv.sum_comp finSumFinEquiv, Fintype.sum_sum_type]
  simp only [Equiv.symm_apply_apply, Sum.elim_inl, Sum.elim_inr, id_eq]
  have hhalf : ∑ k : Fin n, star (if k = i then (1 : ℂ) else 0) * (if k = j then (1 : ℂ) else 0) =
      if i = j then 1 else 0 := by
    rw [Finset.sum_eq_single i]
    · by_cases hij : i = j <;> simp [hij]
    · intro k _ hki; simp [hki]
    · intro h; exact absurd (Finset.mem_univ i) h
  rw [hhalf]
  by_cases hij : i = j
  · simp [hij]; ring
  · simp [hij]

/-- Exact 2-port variational infimum Riesz Gram matrix:
`M_inf = I - Pmat (2 I + M_E)⁻¹ Pmatᴴ`, whose quadratic form equals
`inf_v (‖f - Pmat v‖₂² + ⟨v, M_E v⟩)`. -/
def localPortEnergyGram {L : ℕ} [NeZero L] (Q_0 : Finset (Torus3D L)) (t0 t : ℝ) :
    Matrix (Fin (Q_0.card + Q_0.card)) (Fin (Q_0.card + Q_0.card)) ℂ :=
  let A := localEnergyGram Q_0 t0 t
  let B := (2 : ℂ) • (1 : Matrix (Fin Q_0.card) (Fin Q_0.card) ℂ) + A
  let Pmat := portPullbackMat Q_0.card
  1 - Pmat * B⁻¹ * Pmatᴴ

/-- Exact positive-definiteness and variational decomposition of `localPortEnergyGram`:
1. `M_inf.PosDef`,
2. For all `f` and `v`, `Re ⟨f, M_inf f⟩ ≤ ‖f - Pmat v‖₂² + Re ⟨v, M_E v⟩`,
3. Every `f` admits an exact minimizing decomposition `f = α + Pmat v` with
   `‖α‖₂² + Re ⟨v, M_E v⟩ = Re ⟨f, M_inf f⟩`. -/
theorem localPortEnergyGram_posDef_and_decomp {L : ℕ} [NeZero L] (Q_0 : Finset (Torus3D L))
    {t0 t : ℝ} (ht0 : 0 < t0) (ht : 0 < t) :
    let A := localEnergyGram Q_0 t0 t
    let Pmat := portPullbackMat Q_0.card
    let M_inf := localPortEnergyGram Q_0 t0 t
    M_inf.PosDef ∧
    (∀ (f : Fin (Q_0.card + Q_0.card) → ℂ) (v : Fin Q_0.card → ℂ),
      (Traces.cInner f (M_inf *ᵥ f)).re ≤ Traces.vecNormSq (f - Pmat *ᵥ v) + (Traces.cInner v (A *ᵥ v)).re) ∧
    (∀ f : Fin (Q_0.card + Q_0.card) → ℂ,
      ∃ (α : Fin (Q_0.card + Q_0.card) → ℂ) (v : Fin Q_0.card → ℂ),
        f = α + Pmat *ᵥ v ∧
        Traces.vecNormSq α + (Traces.cInner v (A *ᵥ v)).re = (Traces.cInner f (M_inf *ᵥ f)).re) := by
  intro A Pmat M_inf
  have hA : A.PosDef := localEnergyGram_posDef Q_0 ht0 ht
  let B : Matrix (Fin Q_0.card) (Fin Q_0.card) ℂ := (2 : ℂ) • 1 + A
  have h2H : ((2 : ℂ) • (1 : Matrix (Fin Q_0.card) (Fin Q_0.card) ℂ)).IsHermitian := by
    change ((2 : ℂ) • (1 : Matrix (Fin Q_0.card) (Fin Q_0.card) ℂ))ᴴ = _
    ext i j; simp only [Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, star_mul]
    by_cases hij : i = j <;> simp [hij, Ne.symm]
  have hBH : B.IsHermitian := h2H.add hA.isHermitian
  have hB : B.PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨hBH, fun v hv => ?_⟩
    have hAv : 0 < star v ⬝ᵥ (A *ᵥ v) := (Matrix.posDef_iff_dotProduct_mulVec.mp hA).2 hv
    have h2v : star v ⬝ᵥ (((2 : ℂ) • (1 : Matrix (Fin Q_0.card) (Fin Q_0.card) ℂ)) *ᵥ v) =
        ((2 * Traces.vecNormSq v : ℝ) : ℂ) := by
      simp only [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct, Pi.smul_apply, smul_eq_mul,
        Pi.star_apply, Traces.vecNormSq, Complex.ofReal_mul, Complex.ofReal_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← mul_assoc, mul_comm (star (v i)) (2 : ℂ), mul_assoc, Complex.star_def,
        Complex.conj_mul', Complex.ofReal_pow, Complex.ofReal_ofNat]
    have h2nn : (0 : ℂ) ≤ ((2 * Traces.vecNormSq v : ℝ) : ℂ) :=
      Complex.zero_le_real.mpr (mul_nonneg (by norm_num) (Traces.vecNormSq_nonneg v))
    rw [Matrix.add_mulVec, dotProduct_add, h2v]
    exact add_pos_of_nonneg_of_pos h2nn hAv
  let Binv := rieszInvSqrt B hB * rieszInvSqrt B hB
  have hBinv_R : B * Binv = 1 := by
    have h1 : rieszInvSqrt B hB * B * rieszInvSqrt B hB = 1 := rieszInvSqrt_mul_M_mul_rieszInvSqrt B hB
    calc B * Binv
        = (rieszSqrt B hB * rieszInvSqrt B hB) * B * (rieszInvSqrt B hB * rieszInvSqrt B hB) := by
          rw [rieszSqrt_mul_rieszInvSqrt B hB, Matrix.one_mul]
      _ = rieszSqrt B hB * (rieszInvSqrt B hB * B * rieszInvSqrt B hB) * rieszInvSqrt B hB := by
          simp only [Matrix.mul_assoc]
      _ = 1 := by rw [h1, Matrix.mul_one, rieszSqrt_mul_rieszInvSqrt B hB]
  have hBinv_eq : B⁻¹ = Binv := Matrix.inv_eq_right_inv hBinv_R
  have hBinv_H : Binvᴴ = Binv := by
    dsimp only [Binv]; rw [Matrix.conjTranspose_mul, (rieszInvSqrt_isHermitian B hB).eq]
  have hB_psd : ∀ u : Fin Q_0.card → ℂ, 0 ≤ (Traces.cInner u (B *ᵥ u)).re := fun u => by
    by_cases hu : u = 0
    · subst hu; simp [Traces.cInner]
    · have hp := (Matrix.posDef_iff_dotProduct_mulVec.mp hB).2 hu
      exact (Complex.le_def.mp hp.le).1
  have hMinf_eq : M_inf = 1 - (-Pmatᴴ)ᴴ * Binv * (-Pmatᴴ) := by
    dsimp only [M_inf, localPortEnergyGram, B, A, Pmat]
    rw [hBinv_eq, Matrix.conjTranspose_neg, Matrix.conjTranspose_conjTranspose,
      Matrix.neg_mul, Matrix.mul_neg, Matrix.neg_mul, neg_neg]
  have hvar := fun (v : Fin Q_0.card → ℂ) (f : Fin (Q_0.card + Q_0.card) → ℂ) =>
    TrialUpdates.dirichlet_schur_variational_le B (-Pmatᴴ) 1 Binv hBH.eq hBinv_R hBinv_H hB_psd v f
  have hquad_id : ∀ (v : Fin Q_0.card → ℂ) (f : Fin (Q_0.card + Q_0.card) → ℂ),
      (Traces.cInner (Sum.elim v f)
        (Matrix.fromBlocks B (-Pmatᴴ) (-Pmatᴴ)ᴴ (1 : Matrix (Fin (Q_0.card + Q_0.card)) (Fin (Q_0.card + Q_0.card)) ℂ) *ᵥ
          Sum.elim v f)).re =
      Traces.vecNormSq (f - Pmat *ᵥ v) + (Traces.cInner v (A *ᵥ v)).re := fun v f => by
    have hcInner_adj : ∀ (C : Matrix (Fin (Q_0.card + Q_0.card)) (Fin Q_0.card) ℂ)
        (x : Fin Q_0.card → ℂ) (y : Fin (Q_0.card + Q_0.card) → ℂ),
        Traces.cInner (C *ᵥ x) y = Traces.cInner x (Cᴴ *ᵥ y) := fun C x y => by
      unfold Traces.cInner; simp only [Matrix.mulVec, dotProduct, star_sum, star_mul, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by simp [Matrix.conjTranspose_apply]; ring
    have hself : ∀ u : Fin (Q_0.card + Q_0.card) → ℂ, (Traces.cInner u u).re = Traces.vecNormSq u := fun u => by
      unfold Traces.cInner Traces.vecNormSq
      rw [Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
    have hD_exp : Traces.cInner (Sum.elim v f)
        (Matrix.fromBlocks B (-Pmatᴴ) (-Pmatᴴ)ᴴ 1 *ᵥ Sum.elim v f) =
        Traces.cInner v (A *ᵥ v) + Traces.cInner (f - Pmat *ᵥ v) (f - Pmat *ᵥ v) := by
      have h1 : Traces.cInner (f - Pmat *ᵥ v) (f - Pmat *ᵥ v) =
          Traces.cInner f f - Traces.cInner f (Pmat *ᵥ v) - Traces.cInner (Pmat *ᵥ v) f +
          Traces.cInner v (((2 : ℂ) • 1) *ᵥ v) := by
        have hPiPi : Traces.cInner (Pmat *ᵥ v) (Pmat *ᵥ v) = Traces.cInner v (((2 : ℂ) • 1) *ᵥ v) := by
          rw [hcInner_adj, Matrix.mulVec_mulVec, portPullbackMat_conjTranspose_mul]
        rw [← hPiPi]; unfold Traces.cInner
        simp only [Pi.sub_apply, star_sub, sub_mul, mul_sub, Finset.sum_sub_distrib]; ring
      have h2 : Traces.cInner v (B *ᵥ v) = Traces.cInner v (((2 : ℂ) • 1) *ᵥ v) + Traces.cInner v (A *ᵥ v) := by
        dsimp only [B]; unfold Traces.cInner
        simp only [Matrix.add_mulVec, Pi.add_apply, mul_add, Finset.sum_add_distrib]
      have h3 : Traces.cInner (Sum.elim v f) (Matrix.fromBlocks B (-Pmatᴴ) (-Pmatᴴ)ᴴ 1 *ᵥ Sum.elim v f) =
          Traces.cInner v (B *ᵥ v) - Traces.cInner v (Pmatᴴ *ᵥ f) - Traces.cInner f (Pmat *ᵥ v) + Traces.cInner f f := by
        unfold Traces.cInner; rw [Fintype.sum_sum_type]
        have hL : ∀ z : Fin Q_0.card, (Matrix.fromBlocks B (-Pmatᴴ) (-Pmatᴴ)ᴴ 1 *ᵥ Sum.elim v f) (Sum.inl z) =
            (B *ᵥ v) z - (Pmatᴴ *ᵥ f) z := fun z => by
          simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, sub_eq_add_neg]
        have hR : ∀ i : Fin (Q_0.card + Q_0.card), (Matrix.fromBlocks B (-Pmatᴴ) (-Pmatᴴ)ᴴ 1 *ᵥ Sum.elim v f) (Sum.inr i) =
            -(Pmat *ᵥ v) i + f i := fun i => by
          simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.conjTranspose_neg,
            Matrix.conjTranspose_conjTranspose, Matrix.one_apply]
        simp_rw [Sum.elim_inl, Sum.elim_inr, hL, hR, mul_sub, mul_add, mul_neg,
          Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_neg_distrib]
        ring
      rw [h3, h2, h1, ← hcInner_adj Pmat v f]; ring
    rw [hD_exp, Complex.add_re, hself]; ring
  have hle : ∀ (f : Fin (Q_0.card + Q_0.card) → ℂ) (v : Fin Q_0.card → ℂ),
      (Traces.cInner f (M_inf *ᵥ f)).re ≤ Traces.vecNormSq (f - Pmat *ᵥ v) + (Traces.cInner v (A *ᵥ v)).re := fun f v => by
    rw [hMinf_eq, ← hquad_id v f]; exact (hvar v f).2.1
  have hdecomp : ∀ f : Fin (Q_0.card + Q_0.card) → ℂ,
      ∃ (α : Fin (Q_0.card + Q_0.card) → ℂ) (v : Fin Q_0.card → ℂ),
        f = α + Pmat *ᵥ v ∧
        Traces.vecNormSq α + (Traces.cInner v (A *ᵥ v)).re = (Traces.cInner f (M_inf *ᵥ f)).re := fun f => by
    let v₀ : Fin Q_0.card → ℂ := -(Binv *ᵥ ((-Pmatᴴ) *ᵥ f))
    refine ⟨f - Pmat *ᵥ v₀, v₀, by funext i; simp, ?_⟩
    rw [hMinf_eq, ← hquad_id v₀ f]
    exact (hvar v₀ f).2.2
  have hMinf_H : M_inf.IsHermitian := by
    change M_infᴴ = M_inf; rw [hMinf_eq]
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_mul, hBinv_H, Matrix.conjTranspose_conjTranspose]
    simp only [Matrix.mul_assoc]
  have hMinf_pos : M_inf.PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨hMinf_H, fun f hf => ?_⟩
    obtain ⟨α, v, hf_eq, hval⟩ := hdecomp f
    have him : (star f ⬝ᵥ (M_inf *ᵥ f)).im = 0 := by
      have hconj : (starRingEnd ℂ) (star f ⬝ᵥ (M_inf *ᵥ f)) = star f ⬝ᵥ (M_inf *ᵥ f) := by
        simp only [dotProduct, Matrix.mulVec, Pi.star_apply, map_sum, map_mul,
          Complex.star_def, RingHomCompTriple.comp_apply, RingHom.id_apply, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        have hMji : (starRingEnd ℂ) (M_inf j i) = M_inf i j := by
          have := congrFun (congrFun hMinf_H.eq i) j
          simpa [Matrix.conjTranspose_apply, Complex.star_def] using this
        rw [hMji]; ring
      exact Complex.conj_eq_iff_im.mp hconj
    have hre_pos : 0 < (star f ⬝ᵥ (M_inf *ᵥ f)).re := by
      change 0 < (Traces.cInner f (M_inf *ᵥ f)).re
      rw [← hval]
      by_cases hα : α = 0
      · have hv_ne : v ≠ 0 := fun hv0 => hf (by rw [hf_eq, hα, hv0, Matrix.mulVec_zero, add_zero])
        have hAv : 0 < (Traces.cInner v (A *ᵥ v)).re := by
          have hp := (Matrix.posDef_iff_dotProduct_mulVec.mp hA).2 hv_ne
          exact (Complex.lt_def.mp hp).1
        linarith [Traces.vecNormSq_nonneg α]
      · have hα_pos : 0 < Traces.vecNormSq α := by
          obtain ⟨i, hi⟩ : ∃ i, α i ≠ 0 := by by_contra hall; push Not at hall; exact hα (funext hall)
          exact lt_of_lt_of_le (sq_pos_of_pos (norm_pos_iff.mpr hi))
            (Finset.single_le_sum (fun j _ => sq_nonneg ‖α j‖) (Finset.mem_univ i))
        have hAv_nn : 0 ≤ (Traces.cInner v (A *ᵥ v)).re := by
          by_cases hv : v = 0
          · subst hv; simp [Traces.cInner]
          · exact (Complex.le_def.mp ((Matrix.posDef_iff_dotProduct_mulVec.mp hA).2 hv).le).1
        linarith
    exact Complex.lt_def.mpr ⟨hre_pos, him.symm⟩
  exact ⟨hMinf_pos, hle, hdecomp⟩

/-- Concrete single-slot coupled site update: reveals `f_next`,
updates `a'`, `r' = r / (1 - Δ r)`, `rStored'`, and returns `(sd', δy, Δ, s')` where
`δy = A Δ / (1 - Δ r)` is the exact physical diagonal increment. -/
def coupledSlotUpdate (P : ScaleParams) (H : HorizonConfig P) (s : ℕ)
    (sd : SiteData) (curSign f_next : Bool) : SiteData × ℂ × ℝ × Bool :=
  let t := H.clock s
  let s' := xor curSign f_next
  let a' := Anderson3D.signVal s' * Replay.reportMag P.σ P.q H.m (s + 1)
  let Δ := a' - sd.a
  let r' := sd.rExact / (1 - (Δ : ℂ) * sd.rExact)
  let rS' := sd.rStored / (1 - (Δ : ℂ) * sd.rStored)
  let A_x := Replay.A_coupled sd.a t sd.rExact
  let δy : ℂ := A_x * (Δ : ℂ) / (1 - (Δ : ℂ) * sd.rExact)
  ({ sd with a := a', rExact := r', rStored := rS', clockIdx := s + 1 }, δy, Δ, s')

/-- Concrete single-slot auxiliary site update: reveals fair `ξ`,
updates `a' = a + signVal ξ * ℓ * √(w t)`, keeps `r, ℓ` fixed, and returns `(sd', δy, γ)`. -/
def auxSlotUpdate (P : ScaleParams) (t : ℝ) (sd : SiteData) (ξ : Bool) (G_xx : ℂ) :
    SiteData × ℂ × ℂ :=
  let v : ℂ := ((Anderson3D.signVal ξ * Real.sqrt (P.w * t) : ℝ) : ℂ) +
    ((P.w * t : ℝ) : ℂ) * sd.rExact / (sd.ℓ : ℂ)
  let a' := sd.a + Anderson3D.signVal ξ * sd.ℓ * Real.sqrt (P.w * t)
  let δy : ℂ := (sd.ℓ : ℂ) * v
  let W_xx : ℂ := (sd.ℓ : ℂ) * G_xx
  let γ : ℂ := v / (1 + v * W_xx)
  ({ sd with a := a', clockIdx := sd.clockIdx + 1 }, δy, γ)

/-- Exact simultaneous Woodbury resolvent update `G' = G - G_{:Z} B_Z G_{Z:}` for diagonal
edits `dZ` supported on `Z : Finset (Torus3D L)`. -/
def woodburyUpdateRes {L : ℕ} [NeZero L] (G : Matrix (Torus3D L) (Torus3D L) ℂ)
    (Z : Finset (Torus3D L)) (dZ : Torus3D L → ℂ) : Matrix (Torus3D L) (Torus3D L) ℂ :=
  let G_ZZ : Matrix {z // z ∈ Z} {z // z ∈ Z} ℂ := fun a b => G a.1 b.1
  let D_Z : Matrix {z // z ∈ Z} {z // z ∈ Z} ℂ := Matrix.diagonal (fun a => dZ a.1)
  let B_Z : Matrix {z // z ∈ Z} {z // z ∈ Z} ℂ := D_Z * (1 + G_ZZ * D_Z)⁻¹
  fun i j => G i j - ∑ a : {z // z ∈ Z}, ∑ b : {z // z ∈ Z}, G i a.1 * B_Z a b * G b.1 j

/-- Exact single-tile sample point type on `tileProbSpace`. -/
abbrev TileOmega (P : ScaleParams) (H : HorizonConfig P) {s l : ℕ} (T : TileConfig P H s l) :=
  (c : TileCoord H.L T.numSlots T.U_phys (H.m - s)) → TileVal H.L T.numSlots T.U_phys (H.m - s) c

/-- Extract the Lehmer permutation index vector `Fin N → Fin (N - k)` from `ω : TileOmega`. -/
def omegaLehmer {P : ScaleParams} {H : HorizonConfig P} {s l : ℕ} (T : TileConfig P H s l)
    (ω : TileOmega P H T) (k : Fin T.numSlots) : Fin (T.numSlots - k.val) :=
  lehmerPermIdx k (ω (.slot k))

/-- Extract the step-`k` fair auxiliary sign bit from `ω : TileOmega`. -/
def omegaAuxBit {P : ScaleParams} {H : HorizonConfig P} {s l : ℕ} (T : TileConfig P H s l)
    (ω : TileOmega P H T) (k : Fin T.numSlots) : Bool :=
  lehmerAuxBit k (ω (.slot k))

/-- Extract the next-step physical flip bit at `x ∈ T.U_phys` from `ω : TileOmega`. -/
def omegaNextFlip {P : ScaleParams} {H : HorizonConfig P} {s l : ℕ} (T : TileConfig P H s l)
    (ω : TileOmega P H T) (x : Torus3D H.L) : Bool :=
  if hx : x ∈ T.U_phys then ω (.phys ⟨x, hx⟩ ⟨0, Nat.sub_pos_of_lt T.hs_lt⟩) else false

/-- Extract the final horizon sign of `x ∈ T.U_phys` from saved sign + unread flip suffix in `ω`. -/
def omegaFinalSign {P : ScaleParams} {H : HorizonConfig P} {s l : ℕ} (T : TileConfig P H s l)
    (savedSign : Torus3D H.L → Bool) (ω : TileOmega P H T) (x : Torus3D H.L) : Bool :=
  if hx : x ∈ T.U_phys then
    xor (savedSign x) (horizonFlipXor fun r : Fin (H.m - s) => ω (.phys ⟨x, hx⟩ r))
  else savedSign x

/-- Principal complex square root `√A = exp((1/2) log A)` (branch near positive real axis). -/
def cSqrt (z : ℂ) : ℂ := Complex.exp (((1 / 2 : ℝ) : ℂ) * Complex.log z)

lemma cSqrt_mul_self {z : ℂ} (hz : z ≠ 0) : cSqrt z * cSqrt z = z := by
  unfold cSqrt
  rw [← Complex.exp_add, show (((1 / 2 : ℝ) : ℂ) * Complex.log z) + (((1 / 2 : ℝ) : ℂ) * Complex.log z) =
    Complex.log z by push_cast; ring, Complex.exp_log hz]

/-- **Concrete Ordinary Tile Execution State**:
tracks the exact shadow global state, exact site port masses (`1` unvisited, `q` visited, `0` terminal),
exact tracked `sqrtA` (algebraically satisfying `(sqrtA i)^2 = tileSiteA T st i`), saved provisional-guard
signs, full physical resolvent `fullG` (retaining passive rows/cols in `K_0`), cumulative reversal marks,
spatial count alarm, stopping flag, exact read coordinate set, and ALL 6 cumulative stopped records
(with exact 2-port `recJ` and `recL` on `PortIdx T = Fin (T.Q_0.card + T.Q_0.card)`)! -/
structure TileExecState (P : ScaleParams) (H : HorizonConfig P) {s l : ℕ} (T : TileConfig P H s l) where
  stepIdx : ℕ
  remSlots : List (Torus3D H.L)
  curSt : GlobalStageState H.L
  portMass : Torus3D H.L → ℝ
  sqrtA : Torus3D H.L → ℂ
  savedSign : Torus3D H.L → Bool
  editedSet : Finset (Torus3D H.L)
  cumDiagShift : Torus3D H.L → ℂ
  fullG : Matrix (Torus3D H.L) (Torus3D H.L) ℂ
  marksSet : Finset (Torus3D H.L)
  spatialAlarm : Bool
  stopped : Bool
  readCoords : Finset (TileCoord H.L T.numSlots T.U_phys (H.m - s))
  recW : Torus3D H.L → Torus3D H.L → ℂ
  recU : Torus3D H.L → ℂ
  recH : Torus3D H.L → ℝ
  recS : Torus3D H.L → ℝ
  recJ : Matrix (PortIdx T) (PortIdx T) ℂ
  recL : Matrix (PortIdx T) (PortIdx T) ℂ
  recPassUnw : Torus3D H.L → Torus3D H.L → ℂ
  recPassWtd : Torus3D H.L → Torus3D H.L → ℂ
  recPassUnwFar : Torus3D H.L → Torus3D H.L → ℂ
  recPassWtdFar : Torus3D H.L → Torus3D H.L → ℂ

/-- Spatial weight `(1 + torusLinfDist i j)^β` on `Torus3D L`. -/
def torusSpatialWeight (L : ℕ) [NeZero L] (i j : Torus3D L) : ℝ :=
  TrialConc.spatialWeight Freedman.betaPar (fun a b => (ResetGeom.torusLinfDist L a b : ℝ)) i j

/-- Exact mid-tile physical diagonal `a_i - (portMass i * t) * r_i` for active sites and `a_i` for terminal sites. -/
def tilePhysDiag {P : ScaleParams} {H : HorizonConfig P} {s l : ℕ} (T : TileConfig P H s l)
    (st : TileExecState P H T) (i : Torus3D H.L) : ℂ :=
  match (st.curSt.site i).kind with
  | .terminal => ((st.curSt.site i).a : ℂ)
  | _ => ((st.curSt.site i).a : ℂ) - ((st.portMass i * T.t : ℝ) : ℂ) * (st.curSt.site i).rExact

/-- Exact mid-tile physical operator `-Adj_L + diag(tilePhysDiag) - E • 1`. -/
def tilePhysOp {P : ScaleParams} {H : HorizonConfig P} {s l : ℕ} (T : TileConfig P H s l)
    (st : TileExecState P H T) : Matrix (Torus3D H.L) (Torus3D H.L) ℂ :=
  -Operator.torusAdj3D H.L + Matrix.diagonal (tilePhysDiag T st) - (st.curSt.E : ℂ) • 1

/-- Exact mid-tile normalization factor `A_i = A_coupled a_i (portMass i * t) r_i` (coupled) or `ℓ_i` (aux). -/
def tileSiteA {P : ScaleParams} {H : HorizonConfig P} {s l : ℕ} (T : TileConfig P H s l)
    (st : TileExecState P H T) (i : Torus3D H.L) : ℂ :=
  if (st.curSt.site i).kind = .coupled then
    Replay.A_coupled (st.curSt.site i).a (st.portMass i * T.t) (st.curSt.site i).rExact
  else ((st.curSt.site i).ℓ : ℂ)

/-- Exact mid-tile physical diagonal defect `U_i`, matching `TrialUpdates.diagDefect`. -/
def tileDiagU {P : ScaleParams} {H : HorizonConfig P} {s l : ℕ} (T : TileConfig P H s l)
    (st : TileExecState P H T) (i : Torus3D H.L) : ℂ :=
  if (st.curSt.site i).kind = .coupled then
    Replay.U_coupled (st.curSt.site i).a (st.portMass i * T.t) (st.curSt.site i).rExact (st.fullG i i)
  else
    Replay.U_aux (st.curSt.site i).ℓ (st.curSt.site i).rExact (st.fullG i i)

/-- Exact mid-tile physical `W` matrix `TrialUpdates.physW st.fullG st.sqrtA r isCoupled`. -/
def tilePhysW {P : ScaleParams} {H : HorizonConfig P} {s l : ℕ} (T : TileConfig P H s l)
    (st : TileExecState P H T) : Matrix (Torus3D H.L) (Torus3D H.L) ℂ :=
  TrialUpdates.physW st.fullG st.sqrtA
    (fun i => (st.curSt.site i).rExact)
    (fun i => decide ((st.curSt.site i).kind = .coupled))

/-- Exact mid-tile active matrix `h_{ij} = √t W_{ij}`. -/
def tilePhysH {P : ScaleParams} {H : HorizonConfig P} {s l : ℕ} (T : TileConfig P H s l)
    (st : TileExecState P H T) : Matrix (Torus3D H.L) (Torus3D H.L) ℂ :=
  fun i j =>
    if i ∈ st.curSt.activeSet ∧ j ∈ st.curSt.activeSet then
      (Real.sqrt T.t : ℂ) * tilePhysW T st i j
    else 0

/-- Exact 2-port mass assignment on `PortIdx T`:
- If `i ∉ activeSet`: both ports have mass `0`.
- If `i ∈ activeSet ∩ remSlots`: reserve port has mass `P.q`, bit port has mass `P.w` (`P.q + P.w = 1`).
- If `i ∈ activeSet \ remSlots`: reserve port has mass `st.portMass i`, bit port has mass `0`. -/
def tilePortMass2 {P : ScaleParams} {H : HorizonConfig P} {s l : ℕ} (T : TileConfig P H s l)
    (st : TileExecState P H T) (p : PortIdx T) : ℝ :=
  let i := portSite T p
  if i ∉ st.curSt.activeSet then 0
  else if i ∈ st.remSlots then
    if portIsBit T p then P.w else P.q
  else
    if portIsBit T p then 0 else st.portMass i

lemma tilePortMass2_nonneg {P : ScaleParams} {H : HorizonConfig P} {s l : ℕ} (T : TileConfig P H s l)
    (st : TileExecState P H T) (hpm : ∀ i, 0 ≤ st.portMass i) (p : PortIdx T) :
    0 ≤ tilePortMass2 T st p := by
  dsimp only [tilePortMass2]
  by_cases h1 : portSite T p ∉ st.curSt.activeSet
  · rw [ite_eq_left h1]
  · rw [ite_eq_right h1]
    by_cases h2 : portSite T p ∈ st.remSlots
    · rw [ite_eq_left h2]
      cases portIsBit T p
      · simp [P.hq0.le]
      · simp [P.hw_pos.le]
    · rw [ite_eq_right h2]
      cases portIsBit T p
      · simp [hpm]
      · simp

/-- Exact 2-port transfer matrix `T = portT (portSite T) (tilePortMass2 T st) (tilePhysH T st)`. -/
def tilePortT {P : ScaleParams} {H : HorizonConfig P} {s l : ℕ} (T : TileConfig P H s l)
    (st : TileExecState P H T) : Matrix (PortIdx T) (PortIdx T) ℂ :=
  TrialUpdates.portT (portSite T) (tilePortMass2 T st) (tilePhysH T st)

/-- Exact 2-port weight `P_v = portP (portSite T) (tilePortMass2 T st) (pSite r_i A_i)`. -/
def tilePortP {P : ScaleParams} {H : HorizonConfig P} {s l : ℕ} (T : TileConfig P H s l)
    (st : TileExecState P H T) (p : PortIdx T) : ℝ :=
  TrialUpdates.portP (portSite T) (tilePortMass2 T st)
    (fun i => TrialUpdates.pSite (st.curSt.site i).rExact (tileSiteA T st i)) p

/-- Tile spatial count alarm predicate: some `R_alarm`-ball centered in `Q_test` has `> B_cap` marks. -/
def checkSpatialAlarm {P : ScaleParams} {H : HorizonConfig P} {s l : ℕ} (T : TileConfig P H s l)
    (marks : Finset (Torus3D H.L)) : Bool :=
  decide (∃ c ∈ T.Q_test,
    T.B_cap < (marks.filter fun z => ResetGeom.torusLinfDist H.L c z ≤ T.Ralarm).card)

/-- Stopping thresholds for the exact inner trial:
stops AFTER the first step crossing any inner numerical cap or the spatial count alarm. -/
def checkStopThresholds {P : ScaleParams} {H : HorizonConfig P} {s l : ℕ} (T : TileConfig P H s l)
    (A_pass : ℝ) (st : TileExecState P H T) : Bool :=
  st.spatialAlarm ||
  decide (∃ i ∈ T.Q_test, ∃ j ∈ T.Q_test,
    (1 / 4 : ℝ) * T.t ^ Freedman.sPar ≤ ‖st.recW i j‖) ||
  decide (∃ i ∈ T.Q_test, (1 / 4 : ℝ) * T.t ^ Freedman.sPar ≤ ‖st.recU i‖) ||
  decide (∃ i ∈ T.Q_test, (1 / 4 : ℝ) * T.Hscale * T.t ^ (Freedman.kPar / 4) ≤ |st.recH i|) ||
  decide (∃ i ∈ T.Q_test, T.t ^ (T.rExp - P.d_col / 2) ≤ st.recS i) ||
  decide ((1 / 4 : ℝ) * T.t ^ (Freedman.aStarPar / 2) ≤ ‖st.recJ‖) ||
  decide ((1 / 4 : ℝ) * T.t ^ (Freedman.aStarPar / 2) ≤ ‖st.recL‖) ||
  decide (∃ i ∈ T.K_0, ∃ j ∈ T.K_0, 2 * A_pass ≤ ‖st.fullG i j‖ ∨
    (i ∈ st.curSt.activeSet ∨ j ∈ st.curSt.activeSet) ∧
      2 * A_pass ≤ torusSpatialWeight H.L i j * ‖st.fullG i j‖)

/-- Initialize the tile execution state after deterministic preconversion on `T.preconvSet st0`.
All cumulative records start at `0`. -/
def initTileExecState {P : ScaleParams} {H : HorizonConfig P} {s l : ℕ} (T : TileConfig P H s l)
    (st0 : GlobalStageState H.L) (initSign : Torus3D H.L → Bool) : TileExecState P H T :=
  let stConv := preconvertState st0 (T.preconvSet st0)
  { stepIdx := 0
    remSlots := T.slotList
    curSt := stConv
    portMass := fun i => if i ∈ stConv.activeSet then 1 else 0
    sqrtA := fun i => cSqrt (stConv.siteA i)
    savedSign := initSign
    editedSet := ∅
    cumDiagShift := fun _ => 0
    fullG := stConv.fullRes
    marksSet := ∅
    spatialAlarm := false
    stopped := false
    readCoords := ∅
    recW := fun _ _ => 0
    recU := fun _ => 0
    recH := fun _ => 0
    recS := fun _ => 0
    recJ := 0
    recL := 0
    recPassUnw := fun _ _ => 0
    recPassWtd := fun _ _ => 0
    recPassUnwFar := fun _ _ => 0
    recPassWtdFar := fun _ _ => 0 }

/-- Exact 2-port local Schur-complement complex-square record `J = Schur_V(I - K) - (I - K')`
on surviving ports of `PortIdx T`. -/
def localJIncrement {P : ScaleParams} {H : HorizonConfig P} {s l : ℕ} (T : TileConfig P H s l)
    (st st' : TileExecState P H T) (V_del : Finset (PortIdx T)) :
    Matrix (PortIdx T) (PortIdx T) ℂ :=
  let K0 := TrialUpdates.entryK (tilePortT T st)
  let K1 := TrialUpdates.entryK (tilePortT T st')
  let K_VV : Matrix {a // a ∈ V_del} {a // a ∈ V_del} ℂ := fun u v => K0 u.1 v.1
  let invVV : Matrix {a // a ∈ V_del} {a // a ∈ V_del} ℂ := (1 - K_VV)⁻¹
  fun a b =>
    if 0 < tilePortMass2 T st' a ∧ 0 < tilePortMass2 T st' b ∧ a ∉ V_del ∧ b ∉ V_del then
      (K1 a b - K0 a b) - ∑ u : {v // v ∈ V_del}, ∑ v : {v // v ∈ V_del}, K0 a u.1 * invVV u v * K0 v.1 b
    else 0

/-- Exact 2-port local Schur-complement energy-form record `L = D' - Schur_V(D)` on `PortIdx T`,
pulled back into the exact variational Riesz basis `M_inf^{-1/2} L_raw M_inf^{-1/2}`.
-/
def localLIncrement {P : ScaleParams} {H : HorizonConfig P} {s l : ℕ} (T : TileConfig P H s l)
    (st st' : TileExecState P H T) (V_del : Finset (PortIdx T)) :
    Matrix (PortIdx T) (PortIdx T) ℂ :=
  let w0 : PortIdx T → PortIdx T → ℝ := fun a b =>
    tilePortP T st a * tilePortP T st b * TrialUpdates.entryF (tilePortT T st) a b
  let w1 : PortIdx T → PortIdx T → ℝ := fun a b =>
    if 0 < tilePortMass2 T st' a ∧ 0 < tilePortMass2 T st' b ∧ a ∉ V_del ∧ b ∉ V_del then
      tilePortP T st' a * tilePortP T st' b * TrialUpdates.entryF (tilePortT T st') a b
    else 0
  let D_VV : Matrix {a // a ∈ V_del} {a // a ∈ V_del} ℝ := fun u v =>
    TrialUpdates.graphLaplacian w0 u.1 v.1
  let D_VV_inv := D_VV⁻¹
  let wDiff : PortIdx T → PortIdx T → ℝ := fun a b =>
    if 0 < tilePortMass2 T st' a ∧ 0 < tilePortMass2 T st' b ∧ a ∉ V_del ∧ b ∉ V_del then
      w1 a b - w0 a b - ∑ u : {v // v ∈ V_del}, ∑ v : {v // v ∈ V_del}, w0 a u.1 * D_VV_inv u v * w0 v.1 b
    else 0
  let Lraw : Matrix (PortIdx T) (PortIdx T) ℂ :=
    Matrix.of fun a b => ((TrialUpdates.graphLaplacian wDiff a b : ℝ) : ℂ)
  let M_inf := localPortEnergyGram T.Q_0 (H.clock 0) T.t
  let hM := (localPortEnergyGram_posDef_and_decomp T.Q_0 (H.clock_pos 0) T.t_pos).1
  rieszInvSqrt M_inf hM * Lraw * rieszInvSqrt M_inf hM

/-- Shared record-advancement helper for `stepTileExec`: updates all 6 cumulative stopped records
(`recW`, `recU`, `recH`, `recS`, `recJ`, `recL`, `recPass*`) using exact 2-port Schur complements on
`V_del` and evaluates `checkStopThresholds`. -/
def advanceTileRecords {P : ScaleParams} {H : HorizonConfig P} {s l : ℕ} (T : TileConfig P H s l)
    (A_pass : ℝ) (st preNext : TileExecState P H T) (V_del : Finset (PortIdx T))
    (isFar : Torus3D H.L → Torus3D H.L → Bool) : TileExecState P H T :=
  let stNew := preNext.curSt
  let ΔW : Torus3D H.L → Torus3D H.L → ℂ := fun i j =>
    if i ∈ stNew.activeSet ∧ j ∈ stNew.activeSet then
      torusSpatialWeight H.L i j * (tilePhysW T preNext i j - tilePhysW T st i j)
    else 0
  let ΔU : Torus3D H.L → ℂ := fun i =>
    if i ∈ stNew.activeSet then tileDiagU T preNext i - tileDiagU T st i else 0
  let ΔH : Torus3D H.L → ℝ := fun i =>
    if i ∈ stNew.activeSet then
      TrialUpdates.rowFourthSumH (tilePhysH T preNext) i - TrialUpdates.rowFourthSumH (tilePhysH T st) i
    else 0
  let ΔS : Torus3D H.L → ℝ := fun i =>
    if i ∈ stNew.activeSet then
      TrialUpdates.weightedDefectS (tilePhysH T preNext) (tileDiagU T preNext) i -
        TrialUpdates.weightedDefectS (tilePhysH T st) (tileDiagU T st) i
    else 0
  let ΔJ := localJIncrement T st preNext V_del
  let ΔL := localLIncrement T st preNext V_del
  let ΔG : Torus3D H.L → Torus3D H.L → ℂ := fun i j => preNext.fullG i j - st.fullG i j
  let nextState : TileExecState P H T :=
    { preNext with
      recW := fun i j => st.recW i j + ΔW i j
      recU := fun i => st.recU i + ΔU i
      recH := fun i => st.recH i + ΔH i
      recS := fun i => st.recS i + ΔS i
      recJ := st.recJ + ΔJ
      recL := st.recL + ΔL
      recPassUnw := fun i j => st.recPassUnw i j + ΔG i j
      recPassWtd := fun i j => st.recPassWtd i j +
        if i ∈ st.curSt.activeSet ∨ j ∈ st.curSt.activeSet then
          torusSpatialWeight H.L i j * ΔG i j else 0
      recPassUnwFar := fun i j => st.recPassUnwFar i j + if isFar i j then ΔG i j else 0
      recPassWtdFar := fun i j => st.recPassWtdFar i j +
        if isFar i j ∧ (i ∈ st.curSt.activeSet ∨ j ∈ st.curSt.activeSet) then
          torusSpatialWeight H.L i j * ΔG i j else 0 }
  { nextState with stopped := checkStopThresholds T A_pass nextState }

@[simp] lemma advanceTileRecords_stepIdx {P : ScaleParams} {H : HorizonConfig P} {s l : ℕ}
    (T : TileConfig P H s l) (A_pass : ℝ) (st preNext : TileExecState P H T)
    (V_del : Finset (PortIdx T)) (isFar : Torus3D H.L → Torus3D H.L → Bool) :
    (advanceTileRecords T A_pass st preNext V_del isFar).stepIdx = preNext.stepIdx := rfl

@[simp] lemma advanceTileRecords_remSlots {P : ScaleParams} {H : HorizonConfig P} {s l : ℕ}
    (T : TileConfig P H s l) (A_pass : ℝ) (st preNext : TileExecState P H T)
    (V_del : Finset (PortIdx T)) (isFar : Torus3D H.L → Torus3D H.L → Bool) :
    (advanceTileRecords T A_pass st preNext V_del isFar).remSlots = preNext.remSlots := rfl

@[simp] lemma advanceTileRecords_readCoords {P : ScaleParams} {H : HorizonConfig P} {s l : ℕ}
    (T : TileConfig P H s l) (A_pass : ℝ) (st preNext : TileExecState P H T)
    (V_del : Finset (PortIdx T)) (isFar : Torus3D H.L → Torus3D H.L → Bool) :
    (advanceTileRecords T A_pass st preNext V_del isFar).readCoords = preNext.readCoords := rfl

@[simp] lemma advanceTileRecords_marksSet {P : ScaleParams} {H : HorizonConfig P} {s l : ℕ}
    (T : TileConfig P H s l) (A_pass : ℝ) (st preNext : TileExecState P H T)
    (V_del : Finset (PortIdx T)) (isFar : Torus3D H.L → Torus3D H.L → Bool) :
    (advanceTileRecords T A_pass st preNext V_del isFar).marksSet = preNext.marksSet := rfl

@[simp] lemma advanceTileRecords_spatialAlarm {P : ScaleParams} {H : HorizonConfig P} {s l : ℕ}
    (T : TileConfig P H s l) (A_pass : ℝ) (st preNext : TileExecState P H T)
    (V_del : Finset (PortIdx T)) (isFar : Torus3D H.L → Torus3D H.L → Bool) :
    (advanceTileRecords T A_pass st preNext V_del isFar).spatialAlarm = preNext.spatialAlarm := rfl

/-- Single-step execution `k → k + 1` of the concrete random-permutation ordinary tile algorithm.
When `st.stopped = true` or `k ≥ N`, performs a no-op
with zero increment on every record. -/
def stepTileExec {P : ScaleParams} {H : HorizonConfig P} {s l : ℕ} (T : TileConfig P H s l)
    (A_pass : ℝ) (ω : TileOmega P H T) (st : TileExecState P H T) : TileExecState P H T :=
  if hk : st.stepIdx < T.numSlots then
    if st.stopped then { st with stepIdx := st.stepIdx + 1 }
    else
      let kFin : Fin T.numSlots := ⟨st.stepIdx, hk⟩
      let c_k := omegaLehmer T ω kFin
      let ξ_k := omegaAuxBit T ω kFin
      let read1 := insert (TileCoord.slot kFin) st.readCoords
      if hrem : c_k.val < st.remSlots.length then
        let x := st.remSlots[c_k.val]'hrem
        let rem' := st.remSlots.eraseIdx c_k.val
        let sx := st.curSt.site x
        let bitPortX : Finset (PortIdx T) :=
          Finset.univ.filter fun p : PortIdx T => portSite T p = x ∧ portIsBit T p = true
        if sx.kind = .terminal then
          { st with stepIdx := st.stepIdx + 1, remSlots := rem', readCoords := read1 }
        else if sx.kind = .auxiliary ∨ T.allAux then
          let upd := auxSlotUpdate P T.t sx ξ_k (st.fullG x x)
          let sd' := upd.1; let δy := upd.2.1
          let dZ : Torus3D H.L → ℂ := fun z => if z = x then δy else 0
          let preNext : TileExecState P H T :=
            { st with
              stepIdx := st.stepIdx + 1, remSlots := rem',
              curSt := { st.curSt with site := fun i => if i = x then sd' else st.curSt.site i },
              portMass := fun i => if i = x then P.q else st.portMass i,
              editedSet := insert x st.editedSet,
              cumDiagShift := fun i => st.cumDiagShift i + dZ i,
              fullG := woodburyUpdateRes st.fullG {x} dZ, readCoords := read1 }
          advanceTileRecords T A_pass st preNext bitPortX (fun _ _ => true)
        else
          let f_next := omegaNextFlip T ω x
          let read2 := if hx : x ∈ T.U_phys then
            insert (TileCoord.phys ⟨x, hx⟩ ⟨0, Nat.sub_pos_of_lt T.hs_lt⟩) read1 else read1
          if T.isLate ∧ 1 ≤ s ∧ f_next = true then
            let eligible := st.curSt.activeSet \ st.curSt.pendingSet
            let finSign := omegaFinalSign T st.savedSign ω
            let cs := bfsCascade T.B_cap T.R0 eligible st.savedSign finSign x
            let physReads : Finset (TileCoord H.L T.numSlots T.U_phys (H.m - s)) :=
              Finset.univ.filter fun c =>
                (match c with | .slot _ => false | .phys z _ => decide (z.1 ∈ cs.queried)) = true
            let read3 := read2 ∪ physReads
            if cs.aborted then
              { st with
                stepIdx := st.stepIdx + 1, remSlots := rem',
                spatialAlarm := true, stopped := true, readCoords := read3 }
            else
              let Z := cs.queried
              let dZ : Torus3D H.L → ℂ := fun z =>
                if z ∈ Z then
                  ((P.σ * Anderson3D.signVal (finSign z) : ℝ) : ℂ) - tilePhysDiag T st z
                else 0
              let marks' := st.marksSet ∪ cs.marked
              let siteNew : Torus3D H.L → SiteData := fun i =>
                if i ∈ Z then
                  { (st.curSt.site i) with
                    kind := .terminal, a := P.σ * Anderson3D.signVal (finSign i),
                    clockIdx := H.m }
                else st.curSt.site i
              let V_Z : Finset (PortIdx T) :=
                Finset.univ.filter fun p : PortIdx T => portSite T p ∈ Z ∧ 0 < tilePortMass2 T st p
              let preNext : TileExecState P H T :=
                { st with
                  stepIdx := st.stepIdx + 1, remSlots := rem',
                  curSt := { st.curSt with site := siteNew },
                  portMass := fun i => if i ∈ Z then 0 else st.portMass i,
                  editedSet := st.editedSet ∪ Z,
                  cumDiagShift := fun i => st.cumDiagShift i + dZ i,
                  fullG := woodburyUpdateRes st.fullG Z dZ,
                  marksSet := marks', spatialAlarm := checkSpatialAlarm T marks',
                  readCoords := read3 }
              let isFar : Torus3D H.L → Torus3D H.L → Bool := fun i j =>
                decide (T.Ralarm < 10 * ResetGeom.torusLinfDist H.L i x ∧
                  T.Ralarm < 10 * ResetGeom.torusLinfDist H.L j x)
              advanceTileRecords T A_pass st preNext V_Z isFar
          else
            let upd := coupledSlotUpdate P H s sx (st.savedSign x) f_next
            let sd' := upd.1; let δy := upd.2.1; let Δ := upd.2.2.1; let s' := upd.2.2.2
            let dZ : Torus3D H.L → ℂ := fun z => if z = x then δy else 0
            let preNext : TileExecState P H T :=
              { st with
                stepIdx := st.stepIdx + 1, remSlots := rem',
                curSt := { st.curSt with site := fun i => if i = x then sd' else st.curSt.site i },
                portMass := fun i => if i = x then P.q else st.portMass i,
                sqrtA := fun i => if i = x then st.sqrtA x / (1 - (Δ : ℂ) * sx.rExact) else st.sqrtA i,
                savedSign := fun i => if i = x then s' else st.savedSign i,
                editedSet := insert x st.editedSet,
                cumDiagShift := fun i => st.cumDiagShift i + dZ i,
                fullG := woodburyUpdateRes st.fullG {x} dZ, readCoords := read2 }
            advanceTileRecords T A_pass st preNext bitPortX (fun _ _ => true)
      else { st with stepIdx := st.stepIdx + 1, readCoords := read1 }
  else { st with stepIdx := st.stepIdx + 1 }

/-- Run `k` steps of the concrete ordinary tile trial from entering state `st0`. -/
def runTilePrefix {P : ScaleParams} {H : HorizonConfig P} {s l : ℕ} (T : TileConfig P H s l)
    (st0 : GlobalStageState H.L) (initSign : Torus3D H.L → Bool) (A_pass : ℝ)
    (k : ℕ) (ω : TileOmega P H T) : TileExecState P H T :=
  Nat.rec (initTileExecState T st0 initSign)
    (fun _ prev => stepTileExec T A_pass ω prev) k

/-- Exact step-`k` adaptive query transcript: records the observed values on `readCoords`
at every prefix `j ≤ k`. -/
def prefixTranscript {P : ScaleParams} {H : HorizonConfig P} {s l : ℕ} (T : TileConfig P H s l)
    (st0 : GlobalStageState H.L) (initSign : Torus3D H.L → Bool) (A_pass : ℝ)
    (k : ℕ) (ω : TileOmega P H T) :
    Fin (k + 1) → (c : TileCoord H.L T.numSlots T.U_phys (H.m - s)) →
      Option (TileVal H.L T.numSlots T.U_phys (H.m - s) c) :=
  fun j c =>
    if c ∈ (runTilePrefix T st0 initSign A_pass j.val ω).readCoords then some (ω c) else none

/-- Explicit concrete step filtration `ℱ_k = MeasurableSpace.comap (prefixTranscript k) ⊤`. -/
abbrev tileFiltration {P : ScaleParams} {H : HorizonConfig P} {s l : ℕ} (T : TileConfig P H s l)
    (st0 : GlobalStageState H.L) (initSign : Torus3D H.L → Bool) (A_pass : ℝ)
    (k : ℕ) : MeasurableSpace (TileOmega P H T) :=
  MeasurableSpace.comap (prefixTranscript T st0 initSign A_pass k) ⊤

lemma tileFiltration_le {P : ScaleParams} {H : HorizonConfig P} {s l : ℕ} (T : TileConfig P H s l)
    (st0 : GlobalStageState H.L) (initSign : Torus3D H.L → Bool) (A_pass : ℝ) (k : ℕ) :
    tileFiltration T st0 initSign A_pass k ≤ ⊤ :=
  comap_top_le_top _

theorem tileFiltration_mono {P : ScaleParams} {H : HorizonConfig P} {s l : ℕ} (T : TileConfig P H s l)
    (st0 : GlobalStageState H.L) (initSign : Torus3D H.L → Bool) (A_pass : ℝ) :
    Monotone (tileFiltration T st0 initSign A_pass) := by
  intro k₁ k₂ hle
  refine comap_top_mono_of_factor (proj := fun tr j => tr ⟨j.val, by omega⟩) fun ω => ?_
  funext j c; rfl

lemma stepTileExec_stepIdx {P : ScaleParams} {H : HorizonConfig P} {s l : ℕ}
    (T : TileConfig P H s l) (A_pass : ℝ) (ω : TileOmega P H T) (st : TileExecState P H T) :
    (stepTileExec T A_pass ω st).stepIdx = st.stepIdx + 1 := by
  unfold stepTileExec
  by_cases hk : st.stepIdx < T.numSlots
  · simp only [hk, ↓reduceDIte]
    cases hstop : st.stopped
    · simp only [Bool.false_eq_true, ↓reduceIte]
      by_cases hrem : (omegaLehmer T ω ⟨st.stepIdx, hk⟩).val < st.remSlots.length
      · simp only [hrem, ↓reduceDIte]
        by_cases hterm : (st.curSt.site (st.remSlots[(omegaLehmer T ω ⟨st.stepIdx, hk⟩).val]'hrem)).kind = .terminal
        · simp only [hterm, ↓reduceIte]
        · simp only [hterm, ↓reduceIte]
          by_cases haux : (st.curSt.site (st.remSlots[(omegaLehmer T ω ⟨st.stepIdx, hk⟩).val]'hrem)).kind = .auxiliary ∨ T.allAux = true
          · simp only [haux, ↓reduceIte, advanceTileRecords_stepIdx]
          · simp only [haux, ↓reduceIte]
            by_cases hrev : T.isLate = true ∧ 1 ≤ s ∧ omegaNextFlip T ω (st.remSlots[(omegaLehmer T ω ⟨st.stepIdx, hk⟩).val]'hrem) = true
            · simp only [hrev, and_self, ↓reduceIte]
              cases hab : (bfsCascade T.B_cap T.R0 (st.curSt.activeSet \ st.curSt.pendingSet) st.savedSign
                  (omegaFinalSign T st.savedSign ω) (st.remSlots[(omegaLehmer T ω ⟨st.stepIdx, hk⟩).val]'hrem)).aborted <;>
                simp
            · simp only [hrev, ↓reduceIte, advanceTileRecords_stepIdx]
      · simp only [hrem, ↓reduceDIte]
    · simp only [↓reduceIte]
  · simp only [hk, ↓reduceDIte]

lemma runTilePrefix_stepIdx {P : ScaleParams} {H : HorizonConfig P} {s l : ℕ}
    (T : TileConfig P H s l) (st0 : GlobalStageState H.L) (initSign : Torus3D H.L → Bool)
    (A_pass : ℝ) (k : ℕ) (ω : TileOmega P H T) :
    (runTilePrefix T st0 initSign A_pass k ω).stepIdx = k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change (stepTileExec T A_pass ω (runTilePrefix T st0 initSign A_pass k ω)).stepIdx = k + 1
    rw [stepTileExec_stepIdx, ih]

lemma runTilePrefix_remSlots_invariants {P : ScaleParams} {H : HorizonConfig P} {s l : ℕ}
    (T : TileConfig P H s l) (st0 : GlobalStageState H.L) (initSign : Torus3D H.L → Bool)
    (A_pass : ℝ) (k : ℕ) (ω : TileOmega P H T) :
    ((runTilePrefix T st0 initSign A_pass k ω).stopped = false →
      k ≤ T.numSlots → (runTilePrefix T st0 initSign A_pass k ω).remSlots.length = T.numSlots - k) ∧
    (runTilePrefix T st0 initSign A_pass k ω).remSlots.Nodup := by
  induction k with
  | zero =>
    refine ⟨fun _ _ => by simp [runTilePrefix, initTileExecState, TileConfig.numSlots], ?_⟩
    exact T.hslots_nodup
  | succ k ih =>
    rcases ih with ⟨hlen, hnd⟩
    have hstep_idx := runTilePrefix_stepIdx T st0 initSign A_pass k ω
    set st := runTilePrefix T st0 initSign A_pass k ω
    change ((stepTileExec T A_pass ω st).stopped = false → k + 1 ≤ T.numSlots →
        (stepTileExec T A_pass ω st).remSlots.length = T.numSlots - (k + 1)) ∧
      (stepTileExec T A_pass ω st).remSlots.Nodup
    unfold stepTileExec
    by_cases hk : st.stepIdx < T.numSlots
    · simp only [hk, ↓reduceDIte]
      cases hstop : st.stopped
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have hk_le : k ≤ T.numSlots := by omega
        have hlen_st : st.remSlots.length = T.numSlots - k := hlen hstop hk_le
        have hrem : (omegaLehmer T ω ⟨st.stepIdx, hk⟩).val < st.remSlots.length := by
          have hlt := (omegaLehmer T ω ⟨st.stepIdx, hk⟩).isLt
          dsimp only at hlt; omega
        simp only [hrem, ↓reduceDIte]
        have herase_len : (st.remSlots.eraseIdx (omegaLehmer T ω ⟨st.stepIdx, hk⟩).val).length = T.numSlots - (k + 1) := by
          rw [List.length_eraseIdx_of_lt hrem, hlen_st]; omega
        have herase_nd : (st.remSlots.eraseIdx (omegaLehmer T ω ⟨st.stepIdx, hk⟩).val).Nodup :=
          hnd.sublist (List.eraseIdx_sublist _ _)
        by_cases hterm : (st.curSt.site (st.remSlots[(omegaLehmer T ω ⟨st.stepIdx, hk⟩).val]'hrem)).kind = .terminal
        · simp only [hterm, ↓reduceIte]; exact ⟨fun _ _ => herase_len, herase_nd⟩
        · simp only [hterm, ↓reduceIte]
          by_cases haux : (st.curSt.site (st.remSlots[(omegaLehmer T ω ⟨st.stepIdx, hk⟩).val]'hrem)).kind = .auxiliary ∨ T.allAux = true
          · simp only [haux, ↓reduceIte, advanceTileRecords_remSlots]; exact ⟨fun _ _ => herase_len, herase_nd⟩
          · simp only [haux, ↓reduceIte]
            by_cases hrev : T.isLate = true ∧ 1 ≤ s ∧ omegaNextFlip T ω (st.remSlots[(omegaLehmer T ω ⟨st.stepIdx, hk⟩).val]'hrem) = true
            · simp only [hrev, and_self, ↓reduceIte]
              cases hab : (bfsCascade T.B_cap T.R0 (st.curSt.activeSet \ st.curSt.pendingSet) st.savedSign
                  (omegaFinalSign T st.savedSign ω) (st.remSlots[(omegaLehmer T ω ⟨st.stepIdx, hk⟩).val]'hrem)).aborted
              · simp only [Bool.false_eq_true, ↓reduceIte, advanceTileRecords_remSlots]
                exact ⟨fun _ _ => herase_len, herase_nd⟩
              · simp only [↓reduceIte]; exact ⟨fun h _ => Bool.noConfusion h, herase_nd⟩
            · simp only [hrev, ↓reduceIte, advanceTileRecords_remSlots]
              exact ⟨fun _ _ => herase_len, herase_nd⟩
      · simp only [↓reduceIte]; exact ⟨fun h _ => Bool.noConfusion h, hnd⟩
    · simp only [hk, ↓reduceDIte]; exact ⟨fun _ hle => by omega, hnd⟩

lemma stepTileExec_stopped_true {P : ScaleParams} {H : HorizonConfig P} {s l : ℕ}
    (T : TileConfig P H s l) (A_pass : ℝ) (ω : TileOmega P H T) (st : TileExecState P H T)
    (hstop : st.stopped = true) :
    stepTileExec T A_pass ω st = { st with stepIdx := st.stepIdx + 1 } := by
  unfold stepTileExec
  by_cases hk : st.stepIdx < T.numSlots
  · simp [hk, hstop]
  · simp [hk]

lemma stepTileExec_readCoords_subset {P : ScaleParams} {H : HorizonConfig P} {s l : ℕ}
    (T : TileConfig P H s l) (A_pass : ℝ) (ω : TileOmega P H T) (st : TileExecState P H T) :
    st.readCoords ⊆ (stepTileExec T A_pass ω st).readCoords := by
  unfold stepTileExec
  by_cases hk : st.stepIdx < T.numSlots
  · simp only [hk, ↓reduceDIte]
    cases hstop : st.stopped
    · simp only [Bool.false_eq_true, ↓reduceIte]
      by_cases hrem : (omegaLehmer T ω ⟨st.stepIdx, hk⟩).val < st.remSlots.length
      · simp only [hrem, ↓reduceDIte]
        by_cases hterm : (st.curSt.site (st.remSlots[(omegaLehmer T ω ⟨st.stepIdx, hk⟩).val]'hrem)).kind = .terminal
        · simp only [hterm, ↓reduceIte]; exact Finset.subset_insert _ _
        · simp only [hterm, ↓reduceIte]
          by_cases haux : (st.curSt.site (st.remSlots[(omegaLehmer T ω ⟨st.stepIdx, hk⟩).val]'hrem)).kind = .auxiliary ∨ T.allAux = true
          · simp only [haux, ↓reduceIte, advanceTileRecords_readCoords]; exact Finset.subset_insert _ _
          · simp only [haux, ↓reduceIte]
            have hsub2 : st.readCoords ⊆
                if hx : st.remSlots[(omegaLehmer T ω ⟨st.stepIdx, hk⟩).val]'hrem ∈ T.U_phys then
                  insert (TileCoord.phys ⟨_, hx⟩ ⟨0, Nat.sub_pos_of_lt T.hs_lt⟩)
                    (insert (TileCoord.slot ⟨st.stepIdx, hk⟩) st.readCoords)
                else insert (TileCoord.slot ⟨st.stepIdx, hk⟩) st.readCoords := by
              split_ifs
              · exact Finset.Subset.trans (Finset.subset_insert _ _) (Finset.subset_insert _ _)
              · exact Finset.subset_insert _ _
            by_cases hrev : T.isLate = true ∧ 1 ≤ s ∧ omegaNextFlip T ω (st.remSlots[(omegaLehmer T ω ⟨st.stepIdx, hk⟩).val]'hrem) = true
            · simp only [hrev, and_self, ↓reduceIte]
              cases hab : (bfsCascade T.B_cap T.R0 (st.curSt.activeSet \ st.curSt.pendingSet) st.savedSign
                  (omegaFinalSign T st.savedSign ω) (st.remSlots[(omegaLehmer T ω ⟨st.stepIdx, hk⟩).val]'hrem)).aborted
              · simp only [Bool.false_eq_true, ↓reduceIte, advanceTileRecords_readCoords]
                exact Finset.Subset.trans hsub2 Finset.subset_union_left
              · simp only [↓reduceIte]
                exact Finset.Subset.trans hsub2 Finset.subset_union_left
            · simp only [hrev, ↓reduceIte, advanceTileRecords_readCoords]; exact hsub2
      · simp only [hrem, ↓reduceDIte]; exact Finset.subset_insert _ _
    · simp only [↓reduceIte]; exact Finset.Subset.refl _
  · simp only [hk, ↓reduceDIte]; exact Finset.Subset.refl _

private lemma stepTileExec_slot_mem_readCoords {P : ScaleParams} {H : HorizonConfig P} {s l : ℕ}
    (T : TileConfig P H s l) (A_pass : ℝ) (ω : TileOmega P H T) (st : TileExecState P H T)
    (hk : st.stepIdx < T.numSlots) (hstop : st.stopped = false) :
    TileCoord.slot ⟨st.stepIdx, hk⟩ ∈ (stepTileExec T A_pass ω st).readCoords := by
  unfold stepTileExec
  simp only [hk, ↓reduceDIte, hstop, Bool.false_eq_true, ↓reduceIte]
  by_cases hrem : (omegaLehmer T ω ⟨st.stepIdx, hk⟩).val < st.remSlots.length
  · simp only [hrem, ↓reduceDIte]
    by_cases hterm : (st.curSt.site (st.remSlots[(omegaLehmer T ω ⟨st.stepIdx, hk⟩).val]'hrem)).kind = .terminal
    · simp only [hterm, ↓reduceIte]; exact Finset.mem_insert_self _ _
    · simp only [hterm, ↓reduceIte]
      by_cases haux : (st.curSt.site (st.remSlots[(omegaLehmer T ω ⟨st.stepIdx, hk⟩).val]'hrem)).kind = .auxiliary ∨ T.allAux = true
      · simp only [haux, ↓reduceIte, advanceTileRecords_readCoords]; exact Finset.mem_insert_self _ _
      · simp only [haux, ↓reduceIte]
        have hmem2 : TileCoord.slot ⟨st.stepIdx, hk⟩ ∈
            if hx : st.remSlots[(omegaLehmer T ω ⟨st.stepIdx, hk⟩).val]'hrem ∈ T.U_phys then
              insert (TileCoord.phys ⟨_, hx⟩ ⟨0, Nat.sub_pos_of_lt T.hs_lt⟩)
                (insert (TileCoord.slot ⟨st.stepIdx, hk⟩) st.readCoords)
            else insert (TileCoord.slot ⟨st.stepIdx, hk⟩) st.readCoords := by
          split_ifs
          · exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
          · exact Finset.mem_insert_self _ _
        by_cases hrev : T.isLate = true ∧ 1 ≤ s ∧ omegaNextFlip T ω (st.remSlots[(omegaLehmer T ω ⟨st.stepIdx, hk⟩).val]'hrem) = true
        · simp only [hrev, and_self, ↓reduceIte]
          cases hab : (bfsCascade T.B_cap T.R0 (st.curSt.activeSet \ st.curSt.pendingSet) st.savedSign
              (omegaFinalSign T st.savedSign ω) (st.remSlots[(omegaLehmer T ω ⟨st.stepIdx, hk⟩).val]'hrem)).aborted
          · simp only [Bool.false_eq_true, ↓reduceIte, advanceTileRecords_readCoords]; exact Finset.mem_union_left _ hmem2
          · simp only [↓reduceIte]; exact Finset.mem_union_left _ hmem2
        · simp only [hrev, ↓reduceIte, advanceTileRecords_readCoords]; exact hmem2
  · simp only [hrem, ↓reduceDIte]; exact Finset.mem_insert_self _ _

private lemma stepTileExec_nextFlip_mem_readCoords {P : ScaleParams} {H : HorizonConfig P} {s l : ℕ}
    (T : TileConfig P H s l) (A_pass : ℝ) (ω : TileOmega P H T) (st : TileExecState P H T)
    (hk : st.stepIdx < T.numSlots) (hstop : st.stopped = false)
    (hrem : (omegaLehmer T ω ⟨st.stepIdx, hk⟩).val < st.remSlots.length)
    (hterm : (st.curSt.site (st.remSlots[(omegaLehmer T ω ⟨st.stepIdx, hk⟩).val]'hrem)).kind ≠ .terminal)
    (haux : ¬((st.curSt.site (st.remSlots[(omegaLehmer T ω ⟨st.stepIdx, hk⟩).val]'hrem)).kind = .auxiliary ∨ T.allAux = true))
    (hx : st.remSlots[(omegaLehmer T ω ⟨st.stepIdx, hk⟩).val]'hrem ∈ T.U_phys) :
    TileCoord.phys ⟨_, hx⟩ ⟨0, Nat.sub_pos_of_lt T.hs_lt⟩ ∈ (stepTileExec T A_pass ω st).readCoords := by
  unfold stepTileExec
  simp only [hk, ↓reduceDIte, hstop, Bool.false_eq_true, ↓reduceIte, hrem, hterm, haux, hx]
  by_cases hrev : T.isLate = true ∧ 1 ≤ s ∧ omegaNextFlip T ω (st.remSlots[(omegaLehmer T ω ⟨st.stepIdx, hk⟩).val]'hrem) = true
  · simp only [hrev, and_self, ↓reduceIte]
    cases hab : (bfsCascade T.B_cap T.R0 (st.curSt.activeSet \ st.curSt.pendingSet) st.savedSign
        (omegaFinalSign T st.savedSign ω) (st.remSlots[(omegaLehmer T ω ⟨st.stepIdx, hk⟩).val]'hrem)).aborted
    · simp only [Bool.false_eq_true, ↓reduceIte, advanceTileRecords_readCoords]
      exact Finset.mem_union_left _ (Finset.mem_insert_self _ _)
    · simp only [↓reduceIte]; exact Finset.mem_union_left _ (Finset.mem_insert_self _ _)
  · simp only [hrev, ↓reduceIte, advanceTileRecords_readCoords]; exact Finset.mem_insert_self _ _

private lemma stepTileExec_cascade_mem_readCoords {P : ScaleParams} {H : HorizonConfig P} {s l : ℕ}
    (T : TileConfig P H s l) (A_pass : ℝ) (ω : TileOmega P H T) (st : TileExecState P H T)
    (hk : st.stepIdx < T.numSlots) (hstop : st.stopped = false)
    (hrem : (omegaLehmer T ω ⟨st.stepIdx, hk⟩).val < st.remSlots.length)
    (hterm : (st.curSt.site (st.remSlots[(omegaLehmer T ω ⟨st.stepIdx, hk⟩).val]'hrem)).kind ≠ .terminal)
    (haux : ¬((st.curSt.site (st.remSlots[(omegaLehmer T ω ⟨st.stepIdx, hk⟩).val]'hrem)).kind = .auxiliary ∨ T.allAux = true))
    (hrev : T.isLate = true ∧ 1 ≤ s ∧ omegaNextFlip T ω (st.remSlots[(omegaLehmer T ω ⟨st.stepIdx, hk⟩).val]'hrem) = true)
    (z : Torus3D H.L) (hzu : z ∈ T.U_phys) (r : Fin (H.m - s))
    (hz : z ∈ (bfsCascade T.B_cap T.R0 (st.curSt.activeSet \ st.curSt.pendingSet) st.savedSign
        (omegaFinalSign T st.savedSign ω) (st.remSlots[(omegaLehmer T ω ⟨st.stepIdx, hk⟩).val]'hrem)).queried) :
    TileCoord.phys ⟨z, hzu⟩ r ∈ (stepTileExec T A_pass ω st).readCoords := by
  unfold stepTileExec
  simp only [hk, ↓reduceDIte, hstop, Bool.false_eq_true, ↓reduceIte, hrem, hterm, haux, hrev, and_self]
  cases hab : (bfsCascade T.B_cap T.R0 (st.curSt.activeSet \ st.curSt.pendingSet) st.savedSign
      (omegaFinalSign T st.savedSign ω) (st.remSlots[(omegaLehmer T ω ⟨st.stepIdx, hk⟩).val]'hrem)).aborted
  · simp only [Bool.false_eq_true, ↓reduceIte, advanceTileRecords_readCoords]
    exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hz]⟩)
  · simp only [↓reduceIte]
    exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hz]⟩)

/-- **Exact Adaptive Dependency & Cylinder Fiber Theorem**:
if `ω₁, ω₂` agree on `(runTilePrefix k ω₁).readCoords`, then `runTilePrefix k ω₁ = runTilePrefix k ω₂`
and `prefixTranscript k ω₁ = prefixTranscript k ω₂`. -/
theorem runTilePrefix_depends_on_readCoords {P : ScaleParams} {H : HorizonConfig P} {s l : ℕ}
    (T : TileConfig P H s l) (st0 : GlobalStageState H.L) (initSign : Torus3D H.L → Bool)
    (A_pass : ℝ) (k : ℕ) (ω₁ ω₂ : TileOmega P H T)
    (hagree : ∀ c ∈ (runTilePrefix T st0 initSign A_pass k ω₁).readCoords, ω₁ c = ω₂ c) :
    runTilePrefix T st0 initSign A_pass k ω₁ = runTilePrefix T st0 initSign A_pass k ω₂ ∧
    prefixTranscript T st0 initSign A_pass k ω₁ = prefixTranscript T st0 initSign A_pass k ω₂ := by
  induction k with
  | zero =>
    refine ⟨rfl, ?_⟩
    funext j c
    simp [prefixTranscript, runTilePrefix, initTileExecState]
  | succ k ih =>
    have hsub : (runTilePrefix T st0 initSign A_pass k ω₁).readCoords ⊆
        (runTilePrefix T st0 initSign A_pass (k + 1) ω₁).readCoords :=
      stepTileExec_readCoords_subset T A_pass ω₁ (runTilePrefix T st0 initSign A_pass k ω₁)
    obtain ⟨hrun_k, htr_k⟩ := ih (fun c hc => hagree c (hsub hc))
    have hstep_eq : stepTileExec T A_pass ω₁ (runTilePrefix T st0 initSign A_pass k ω₁) =
        stepTileExec T A_pass ω₂ (runTilePrefix T st0 initSign A_pass k ω₁) := by
      set st := runTilePrefix T st0 initSign A_pass k ω₁
      have hmem1 : ∀ c, c ∈ (stepTileExec T A_pass ω₁ st).readCoords → ω₁ c = ω₂ c := hagree
      unfold stepTileExec
      by_cases hk : st.stepIdx < T.numSlots
      · simp only [hk, ↓reduceDIte]
        cases hstop : st.stopped
        · simp only [Bool.false_eq_true, ↓reduceIte]
          have hslot_eq : ω₁ (.slot ⟨st.stepIdx, hk⟩) = ω₂ (.slot ⟨st.stepIdx, hk⟩) :=
            hmem1 _ (stepTileExec_slot_mem_readCoords T A_pass ω₁ st hk hstop)
          have hleh : omegaLehmer T ω₁ ⟨st.stepIdx, hk⟩ = omegaLehmer T ω₂ ⟨st.stepIdx, hk⟩ := by
            unfold omegaLehmer; rw [hslot_eq]
          have haux : omegaAuxBit T ω₁ ⟨st.stepIdx, hk⟩ = omegaAuxBit T ω₂ ⟨st.stepIdx, hk⟩ := by
            unfold omegaAuxBit; rw [hslot_eq]
          simp only [hleh, haux]
          by_cases hrem : (omegaLehmer T ω₂ ⟨st.stepIdx, hk⟩).val < st.remSlots.length
          · simp only [hrem, ↓reduceDIte]
            set x := st.remSlots[(omegaLehmer T ω₂ ⟨st.stepIdx, hk⟩).val]'hrem
            by_cases hterm : (st.curSt.site x).kind = .terminal
            · simp only [x, hterm, ↓reduceIte]
            · simp only [x, hterm, ↓reduceIte]
              by_cases haux_k : (st.curSt.site x).kind = .auxiliary ∨ T.allAux = true
              · simp only [x, haux_k, ↓reduceIte]
              · simp only [x, haux_k, ↓reduceIte]
                have hrem1 : (omegaLehmer T ω₁ ⟨st.stepIdx, hk⟩).val < st.remSlots.length := by rwa [hleh]
                have hx_eq : st.remSlots[(omegaLehmer T ω₁ ⟨st.stepIdx, hk⟩).val]'hrem1 = x := by
                  simp only [x, hleh]
                have hf_eq : omegaNextFlip T ω₁ x = omegaNextFlip T ω₂ x := by
                  unfold omegaNextFlip
                  by_cases hx : x ∈ T.U_phys
                  · simp only [hx, ↓reduceDIte]
                    have hx1 : st.remSlots[(omegaLehmer T ω₁ ⟨st.stepIdx, hk⟩).val]'hrem1 ∈ T.U_phys := by rwa [hx_eq]
                    have hmemx := stepTileExec_nextFlip_mem_readCoords T A_pass ω₁ st hk hstop hrem1
                      (by rwa [hx_eq]) (by rwa [hx_eq]) hx1
                    have hcoord : (TileCoord.phys ⟨x, hx⟩ ⟨0, Nat.sub_pos_of_lt T.hs_lt⟩ :
                          TileCoord H.L T.numSlots T.U_phys (H.m - s)) =
                        TileCoord.phys ⟨st.remSlots[(omegaLehmer T ω₁ ⟨st.stepIdx, hk⟩).val]'hrem1, hx1⟩
                          ⟨0, Nat.sub_pos_of_lt T.hs_lt⟩ := by
                      congr 1; exact Subtype.ext hx_eq.symm
                    exact hmem1 _ (hcoord.symm ▸ hmemx)
                  · simp only [hx, ↓reduceDIte]
                simp only [x, hf_eq]
                by_cases hrev : T.isLate = true ∧ 1 ≤ s ∧ omegaNextFlip T ω₂ x = true
                · simp only [x, hrev, and_self, ↓reduceIte]
                  set elig := st.curSt.activeSet \ st.curSt.pendingSet
                  have hrev1 : T.isLate = true ∧ 1 ≤ s ∧
                      omegaNextFlip T ω₁ (st.remSlots[(omegaLehmer T ω₁ ⟨st.stepIdx, hk⟩).val]'hrem1) = true := by
                    rwa [hx_eq, hf_eq]
                  have hq_agree1 : ∀ z ∈ (bfsCascade T.B_cap T.R0 elig st.savedSign
                      (omegaFinalSign T st.savedSign ω₁) x).queried,
                      omegaFinalSign T st.savedSign ω₁ z = omegaFinalSign T st.savedSign ω₂ z := by
                    intro z hz
                    unfold omegaFinalSign
                    by_cases hzu : z ∈ T.U_phys
                    · simp only [hzu, ↓reduceDIte]; congr 2; funext r
                      have hz1 : z ∈ (bfsCascade T.B_cap T.R0 elig st.savedSign
                          (omegaFinalSign T st.savedSign ω₁)
                          (st.remSlots[(omegaLehmer T ω₁ ⟨st.stepIdx, hk⟩).val]'hrem1)).queried := by rwa [hx_eq]
                      exact hmem1 _ (stepTileExec_cascade_mem_readCoords T A_pass ω₁ st hk hstop hrem1
                        (by rwa [hx_eq]) (by rwa [hx_eq]) hrev1 z hzu r hz1)
                    · simp only [hzu, ↓reduceDIte]
                  have hcs_eq : bfsCascade T.B_cap T.R0 elig st.savedSign (omegaFinalSign T st.savedSign ω₁) x =
                      bfsCascade T.B_cap T.R0 elig st.savedSign (omegaFinalSign T st.savedSign ω₂) x := by
                    let w1 := bfsCascadeWave T.B_cap T.R0 elig st.savedSign (omegaFinalSign T st.savedSign ω₁)
                    let w2 := bfsCascadeWave T.B_cap T.R0 elig st.savedSign (omegaFinalSign T st.savedSign ω₂)
                    let it1 : ℕ → CascadeState H.L := Nat.rec
                      { marked := {x}, frontier := {x}, queried := {x}, aborted := false } (fun _ p => w1 p)
                    let it2 : ℕ → CascadeState H.L := Nat.rec
                      { marked := {x}, frontier := {x}, queried := {x}, aborted := false } (fun _ p => w2 p)
                    have hmono_q : ∀ m n, m ≤ n → (it1 m).queried ⊆ (it1 n).queried := by
                      intro m n hmn; induction hmn with
                      | refl => exact Finset.Subset.refl _
                      | @step k' _ ih =>
                        refine Finset.Subset.trans ih ?_
                        intro z hz
                        have hst : it1 (k' + 1) = w1 (it1 k') := rfl
                        rw [hst]; unfold w1 bfsCascadeWave; dsimp only
                        split_ifs <;> simp [Finset.mem_union, hz]
                    have hit_eq : ∀ n ≤ T.B_cap + 1, it1 n = it2 n := by
                      intro n hn; induction n with
                      | zero => rfl
                      | succ n ih =>
                        have hprev := ih (Nat.le_of_succ_le hn)
                        change w1 (it1 n) = w2 (it2 n)
                        rw [← hprev]; unfold w1 w2 bfsCascadeWave; dsimp only
                        by_cases hh : (it1 n).aborted = true ∨ (it1 n).frontier = ∅
                        · simp only [hh, ↓reduceIte]
                        · simp only [hh, ↓reduceIte]
                          have hnm : ∀ z ∈ elig.filter (fun z => z ∉ (it1 n).queried ∧
                              ∃ u ∈ (it1 n).frontier, ResetGeom.torusLinfDist H.L u z ≤ T.R0),
                              omegaFinalSign T st.savedSign ω₁ z = omegaFinalSign T st.savedSign ω₂ z := by
                            intro z hz
                            have hz_succ : z ∈ (it1 (n + 1)).queried := by
                              have hst : it1 (n + 1) = w1 (it1 n) := rfl
                              rw [hst]; unfold w1 bfsCascadeWave; dsimp only
                              simp only [hh, ↓reduceIte]
                              split_ifs <;> exact Finset.mem_union_right _ hz
                            exact hq_agree1 z (hmono_q (n + 1) (T.B_cap + 1) hn hz_succ)
                          have hfilt : (elig.filter (fun z => z ∉ (it1 n).queried ∧
                              ∃ u ∈ (it1 n).frontier, ResetGeom.torusLinfDist H.L u z ≤ T.R0)).filter
                              (fun z => omegaFinalSign T st.savedSign ω₁ z ≠ st.savedSign z) =
                            (elig.filter (fun z => z ∉ (it1 n).queried ∧
                              ∃ u ∈ (it1 n).frontier, ResetGeom.torusLinfDist H.L u z ≤ T.R0)).filter
                              (fun z => omegaFinalSign T st.savedSign ω₂ z ≠ st.savedSign z) :=
                            Finset.filter_congr fun z hz => by rw [hnm z hz]
                          simp only [hfilt]
                    exact hit_eq (T.B_cap + 1) le_rfl
                  have hq_agree2 : ∀ z ∈ (bfsCascade T.B_cap T.R0 elig st.savedSign
                      (omegaFinalSign T st.savedSign ω₂) x).queried,
                      omegaFinalSign T st.savedSign ω₁ z = omegaFinalSign T st.savedSign ω₂ z :=
                    fun z hz => hq_agree1 z (hcs_eq ▸ hz)
                  simp only [x, elig, hcs_eq]
                  cases hab : (bfsCascade T.B_cap T.R0 (st.curSt.activeSet \ st.curSt.pendingSet) st.savedSign
                      (omegaFinalSign T st.savedSign ω₂) x).aborted
                  · simp only [Bool.false_eq_true, ↓reduceIte]
                    set Q2 := (bfsCascade T.B_cap T.R0 (st.curSt.activeSet \ st.curSt.pendingSet) st.savedSign
                        (omegaFinalSign T st.savedSign ω₂) x).queried
                    have hdZ : (fun z => if z ∈ Q2 then
                        ((P.σ * Anderson3D.signVal (omegaFinalSign T st.savedSign ω₁ z) : ℝ) : ℂ) -
                          tilePhysDiag T st z else 0) =
                      (fun z => if z ∈ Q2 then
                        ((P.σ * Anderson3D.signVal (omegaFinalSign T st.savedSign ω₂ z) : ℝ) : ℂ) -
                          tilePhysDiag T st z else 0) := by
                      funext z; by_cases hz : z ∈ Q2 <;> simp [hz, hq_agree2]
                    have hcum : (fun i => st.cumDiagShift i +
                        if i ∈ Q2 then
                          ((P.σ * Anderson3D.signVal (omegaFinalSign T st.savedSign ω₁ i) : ℝ) : ℂ) -
                            tilePhysDiag T st i else 0) =
                      (fun i => st.cumDiagShift i +
                        if i ∈ Q2 then
                          ((P.σ * Anderson3D.signVal (omegaFinalSign T st.savedSign ω₂ i) : ℝ) : ℂ) -
                            tilePhysDiag T st i else 0) := by
                      funext i; by_cases hi : i ∈ Q2 <;> simp [hi, hq_agree2]
                    have hsite : (fun i => if i ∈ Q2 then
                        { (st.curSt.site i) with
                          kind := .terminal,
                          a := P.σ * Anderson3D.signVal (omegaFinalSign T st.savedSign ω₁ i), clockIdx := H.m }
                        else st.curSt.site i) =
                      (fun i => if i ∈ Q2 then
                        { (st.curSt.site i) with
                          kind := .terminal,
                          a := P.σ * Anderson3D.signVal (omegaFinalSign T st.savedSign ω₂ i), clockIdx := H.m }
                        else st.curSt.site i) := by
                      funext i; by_cases hi : i ∈ Q2 <;> simp [hi, hq_agree2]
                    simp only [Q2, x] at hdZ hcum hsite ⊢
                    rw [hdZ, hcum, hsite]
                  · simp only [↓reduceIte]
                · simp only [x, hrev, ↓reduceIte]
          · simp only [hrem, ↓reduceDIte]
        · simp only [↓reduceIte]
      · simp only [hk, ↓reduceDIte]
    have hrun_succ : runTilePrefix T st0 initSign A_pass (k + 1) ω₁ =
        runTilePrefix T st0 initSign A_pass (k + 1) ω₂ := by
      change stepTileExec T A_pass ω₁ (runTilePrefix T st0 initSign A_pass k ω₁) =
        stepTileExec T A_pass ω₂ (runTilePrefix T st0 initSign A_pass k ω₂)
      rw [← hrun_k]; exact hstep_eq
    refine ⟨hrun_succ, ?_⟩
    funext j c
    by_cases hj : j.val < k + 1
    · exact congrFun (congrFun htr_k ⟨j.val, hj⟩) c
    · have hjeq : j.val = k + 1 := by have := j.isLt; omega
      simp only [prefixTranscript, hjeq, ← hrun_succ]
      by_cases hc : c ∈ (runTilePrefix T st0 initSign A_pass (k + 1) ω₁).readCoords
      · rw [ite_eq_left hc, ite_eq_left hc, hagree c hc]
      · rw [ite_eq_right hc, ite_eq_right hc]

/-- **Exact Cylinder Fiber Theorem**: every fiber of `prefixTranscript k` equals
`Replay.FiniteProductSpace.cylinder (runTilePrefix k ω).readCoords ω`. -/
theorem prefixTranscript_fiber_eq_cylinder {P : ScaleParams} {H : HorizonConfig P} {s l : ℕ}
    (T : TileConfig P H s l) (st0 : GlobalStageState H.L) (initSign : Torus3D H.L → Bool)
    (A_pass : ℝ) (k : ℕ) (ω : TileOmega P H T) :
    Finset.univ.filter (fun ω' => prefixTranscript T st0 initSign A_pass k ω' =
        prefixTranscript T st0 initSign A_pass k ω) =
      Replay.FiniteProductSpace.cylinder (runTilePrefix T st0 initSign A_pass k ω).readCoords ω := by
  ext ω'; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Replay.FiniteProductSpace.cylinder]
  constructor
  · intro heq c hc
    have h1 := congrFun (congrFun heq (Fin.last k)) c
    simp only [prefixTranscript, Fin.val_last, ite_eq_left hc] at h1
    split_ifs at h1 with hc'
    · exact Option.some.inj h1
  · intro hcyl
    exact (runTilePrefix_depends_on_readCoords T st0 initSign A_pass k ω ω'
      (fun c hc => (hcyl c hc).symm)).2.symm

/-- Every `TileExecState` observable `g (runTilePrefix k ω)` is `tileFiltration k`-measurable! -/
lemma stronglyMeasurable_runTilePrefix_comp {P : ScaleParams} {H : HorizonConfig P} {s l : ℕ}
    (T : TileConfig P H s l) (st0 : GlobalStageState H.L) (initSign : Torus3D H.L → Bool)
    (A_pass : ℝ) (k : ℕ) {E : Type*} [TopologicalSpace E] (g : TileExecState P H T → E) :
    StronglyMeasurable[tileFiltration T st0 initSign A_pass k]
      (fun ω => g (runTilePrefix T st0 initSign A_pass k ω)) := by
  classical
  let tr := prefixTranscript T st0 initSign A_pass k
  let gTr : (Fin (k + 1) → (c : TileCoord H.L T.numSlots T.U_phys (H.m - s)) →
      Option (TileVal H.L T.numSlots T.U_phys (H.m - s) c)) → E := fun t =>
    if h : ∃ ω, tr ω = t then g (runTilePrefix T st0 initSign A_pass k h.choose)
    else g (initTileExecState T st0 initSign)
  have hfac : (fun ω => g (runTilePrefix T st0 initSign A_pass k ω)) = fun ω => gTr (tr ω) := by
    funext ω
    have hex : ∃ ω', tr ω' = tr ω := ⟨ω, rfl⟩
    simp only [gTr, dite_eq_left hex]
    have hcyl : hex.choose ∈ Replay.FiniteProductSpace.cylinder
        (runTilePrefix T st0 initSign A_pass k ω).readCoords ω := by
      rw [← prefixTranscript_fiber_eq_cylinder]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hex.choose_spec⟩
    rw [(runTilePrefix_depends_on_readCoords T st0 initSign A_pass k ω hex.choose
      (fun c hc => ((Finset.mem_filter.mp hcyl).2 c hc).symm)).1]
  rw [hfac]
  exact stronglyMeasurable_comap_of_factor tr gTr

/-- At step `k < T.numSlots`, the Lehmer slot coordinate `TileCoord.slot ⟨k, hk⟩` has NEVER been read
before step `k`. -/
lemma slot_not_mem_readCoords_before {P : ScaleParams} {H : HorizonConfig P} {s l : ℕ}
    (T : TileConfig P H s l) (st0 : GlobalStageState H.L) (initSign : Torus3D H.L → Bool)
    (A_pass : ℝ) (k : ℕ) (ω : TileOmega P H T) (j : Fin T.numSlots) (hkj : k ≤ j.val) :
    TileCoord.slot j ∉ (runTilePrefix T st0 initSign A_pass k ω).readCoords := by
  induction k with
  | zero => simp [runTilePrefix, initTileExecState]
  | succ k ih =>
    have hidx := runTilePrefix_stepIdx T st0 initSign A_pass k ω
    have hprev := ih (Nat.le_of_succ_le hkj)
    set st := runTilePrefix T st0 initSign A_pass k ω
    change TileCoord.slot j ∉ (stepTileExec T A_pass ω st).readCoords
    unfold stepTileExec
    by_cases hk : st.stepIdx < T.numSlots
    · simp only [hk, ↓reduceDIte]
      have hne : j ≠ ⟨st.stepIdx, hk⟩ := fun heq => by
        have hval := congrArg Fin.val heq; dsimp only at hval; omega
      cases hstop : st.stopped
      · simp only [Bool.false_eq_true, ↓reduceIte]
        by_cases hrem : (omegaLehmer T ω ⟨st.stepIdx, hk⟩).val < st.remSlots.length
        · simp only [hrem, ↓reduceDIte]
          by_cases hterm : (st.curSt.site (st.remSlots[(omegaLehmer T ω ⟨st.stepIdx, hk⟩).val]'hrem)).kind = .terminal
          · simp only [hterm, ↓reduceIte, Finset.mem_insert, TileCoord.slot.injEq]; push Not; exact ⟨hne, hprev⟩
          · simp only [hterm, ↓reduceIte]
            by_cases haux : (st.curSt.site (st.remSlots[(omegaLehmer T ω ⟨st.stepIdx, hk⟩).val]'hrem)).kind = .auxiliary ∨ T.allAux = true
            · simp only [haux, ↓reduceIte, advanceTileRecords_readCoords, Finset.mem_insert, TileCoord.slot.injEq]
              push Not; exact ⟨hne, hprev⟩
            · simp only [haux, ↓reduceIte]
              have hnot2 : TileCoord.slot j ∉
                  if hx : st.remSlots[(omegaLehmer T ω ⟨st.stepIdx, hk⟩).val]'hrem ∈ T.U_phys then
                    insert (TileCoord.phys ⟨_, hx⟩ ⟨0, Nat.sub_pos_of_lt T.hs_lt⟩)
                      (insert (TileCoord.slot ⟨st.stepIdx, hk⟩) st.readCoords)
                  else insert (TileCoord.slot ⟨st.stepIdx, hk⟩) st.readCoords := by
                split_ifs
                · simp only [Finset.mem_insert, reduceCtorEq, TileCoord.slot.injEq, false_or]
                  push Not; exact ⟨hne, hprev⟩
                · simp only [Finset.mem_insert, TileCoord.slot.injEq]; push Not; exact ⟨hne, hprev⟩
              by_cases hrev : T.isLate = true ∧ 1 ≤ s ∧ omegaNextFlip T ω (st.remSlots[(omegaLehmer T ω ⟨st.stepIdx, hk⟩).val]'hrem) = true
              · simp only [hrev, and_self, ↓reduceIte]
                cases hab : (bfsCascade T.B_cap T.R0 (st.curSt.activeSet \ st.curSt.pendingSet) st.savedSign
                    (omegaFinalSign T st.savedSign ω) (st.remSlots[(omegaLehmer T ω ⟨st.stepIdx, hk⟩).val]'hrem)).aborted
                · simp only [Bool.false_eq_true, ↓reduceIte, advanceTileRecords_readCoords, Finset.mem_union]
                  push Not; exact ⟨hnot2, by simp⟩
                · simp only [↓reduceIte, Finset.mem_union]; push Not; exact ⟨hnot2, by simp⟩
              · simp only [hrev, ↓reduceIte, advanceTileRecords_readCoords]; exact hnot2
        · simp only [hrem, ↓reduceDIte, Finset.mem_insert, TileCoord.slot.injEq]; push Not; exact ⟨hne, hprev⟩
      · simp only [↓reduceIte]; exact hprev
    · simp only [hk, ↓reduceDIte]; exact hprev

/-- When `T.allAux = true`, NO physical coordinate is ever read, NO reversal marks occur,
`spatialAlarm = false`, and `runTilePrefix` depends ONLY on the Lehmer+aux coordinates! -/
theorem allAux_runTilePrefix_no_phys {P : ScaleParams} {H : HorizonConfig P} {s l : ℕ}
    (T : TileConfig P H s l) (hall : T.allAux = true)
    (st0 : GlobalStageState H.L) (initSign : Torus3D H.L → Bool) (A_pass : ℝ) (k : ℕ)
    (ω : TileOmega P H T) :
    (∀ x r, TileCoord.phys x r ∉ (runTilePrefix T st0 initSign A_pass k ω).readCoords) ∧
    (runTilePrefix T st0 initSign A_pass k ω).marksSet = ∅ ∧
    (runTilePrefix T st0 initSign A_pass k ω).spatialAlarm = false := by
  induction k with
  | zero => simp [runTilePrefix, initTileExecState]
  | succ k ih =>
    rcases ih with ⟨hnp, hm, ha⟩
    have hstep : runTilePrefix T st0 initSign A_pass (k + 1) ω =
        stepTileExec T A_pass ω (runTilePrefix T st0 initSign A_pass k ω) := rfl
    rw [hstep]; unfold stepTileExec
    set st := runTilePrefix T st0 initSign A_pass k ω
    by_cases hk : st.stepIdx < T.numSlots
    · simp only [hk, ↓reduceDIte]
      cases hstop : st.stopped
      · simp only [Bool.false_eq_true, ↓reduceIte]
        by_cases hrem : (omegaLehmer T ω ⟨st.stepIdx, hk⟩).val < st.remSlots.length
        · simp only [hrem, ↓reduceDIte]
          by_cases hterm : (st.curSt.site (st.remSlots[(omegaLehmer T ω ⟨st.stepIdx, hk⟩).val]'hrem)).kind = .terminal
          · simp only [hterm, ↓reduceIte]
            refine ⟨fun x r hmem => ?_, hm, ha⟩
            rcases Finset.mem_insert.mp hmem with h | h
            · cases h
            · exact hnp x r h
          · simp only [hterm, ↓reduceIte]
            have haux : (st.curSt.site (st.remSlots[(omegaLehmer T ω ⟨st.stepIdx, hk⟩).val]'hrem)).kind = .auxiliary ∨ T.allAux = true := Or.inr hall
            simp only [haux, ↓reduceIte, advanceTileRecords_readCoords, advanceTileRecords_marksSet,
              advanceTileRecords_spatialAlarm]
            refine ⟨fun x r hmem => ?_, hm, ha⟩
            rcases Finset.mem_insert.mp hmem with h | h
            · cases h
            · exact hnp x r h
        · simp only [hrem, ↓reduceDIte]
          refine ⟨fun x r hmem => ?_, hm, ha⟩
          rcases Finset.mem_insert.mp hmem with h | h
          · cases h
          · exact hnp x r h
      · simp only [↓reduceIte]; exact ⟨hnp, hm, ha⟩
    · simp only [hk, ↓reduceDIte]; exact ⟨hnp, hm, ha⟩

end LocalRieszAndTileExec

end

end Anderson3D.OrdinaryTile
