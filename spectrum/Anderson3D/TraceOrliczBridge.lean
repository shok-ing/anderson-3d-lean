import Anderson3D.Defs
import Anderson3D.OperatorSpectral
import AndersonTools.Traces
import AndersonTools.Freedman
import AndersonTools.Replay

/-!
# 3D Anderson–Bernoulli Finite-Torus Trace, Omission Absorption & Orlicz Pure AC Bridge

Formalization bridging finite-torus global clearing outputs
(Section 12 of the spectral paper)
into `Anderson3D.Operator.spectralMeasure_singularPart_eq_zero_of_torus_orlicz`
and `Anderson3D.Operator.ae_full_spectrum_open_interval`.

## Architecture
1. **Section 1 — Finite-Torus Bernoulli Measure ↔ `bernoulliMeasure3D` Projection Bridge:**
   Defines `restrictTorus L`, proves `(bernoulliMeasure3D).map (restrictTorus L) = torusBernoulliMeasure L`,
   connects exact singleton/event probabilities and expectations with `FiniteProductSpace`, proves
   torus translation invariance of `torusRes3D`, and proves fair-sign XOR independence.
2. **Section 2 — Finite-Torus Spectral Representation & Uniform Energy Integrals:**
   Proves the explicit spectral sum formula for `Im (torusRes3D L σ ω (E + I * t))_{uu}`,
   continuity in `E`, pointwise bound `≤ t⁻¹`, uniform energy integral bound `∫_I q ≤ π`,
   and constructs the exact Hermitian square root `S_D` of `D = t • matIm R`.
3. **Section 3 — Torus Compressed-Resolvent Trace, Peak-Mass & Omission Absorption:**
   Instantiates `active_column_G_bound_no_symmetry`, `column_l2_propagation_no_symmetry`,
   `compressed_resolvent_peak_mass`, and `independent_omission_absorption` directly on
   `torusHam3D` and `torusRes3D`, proves unconditional existence of `Z = (H_L - E - i t P_G)⁻¹`,
   and derives the uniform stretched-exponential level-tail estimates.
4. **Section 4 — Energy-Integrated Stretched-Exp Orlicz Bounds:**
   Integrates both pointwise stretched-exp tail bounds (via `stretched_exp_level_summation` and
   Tonelli/Fubini `lintegral_lintegral_swap`) and simultaneous energy-integrated level-tail bounds
   (via `stretched_exp_series_uniform_bound`) into uniform-in-`m` expected Orlicz bounds.
5. **Section 5 — Fatou Subsequence Extraction & Master Pure AC + Full Spectrum Theorems:**
   Applies Fatou's lemma (`lintegral_liminf_le`), extracts sample-dependent finite-Orlicz
   subsequences, wires into `spectralMeasure_singularPart_eq_zero_of_torus_orlicz`, takes the
   countable intersection over `x : Site3D`, and combines with `ae_full_spectrum_open_interval`.
-/

namespace Anderson3D.TraceBridge

open MeasureTheory Filter Topology Set
open scoped BigOperators ENNReal NNReal ComplexConjugate Matrix ComplexOrder
open Anderson3D Anderson3D.Operator
open AndersonTools.Traces
open AndersonTools.Freedman
open AndersonTools.Replay (FiniteProductSpace)

noncomputable section

/-!
================================================================================
## Section 1: Finite-Torus Bernoulli Measure ↔ `bernoulliMeasure3D` Bridge
================================================================================
-/

/-- Restriction of an infinite Bernoulli configuration `ω : Config3D` to the centered
fundamental cube `torusRep L` of the periodic torus `Torus3D L`. -/
def restrictTorus (L : ℕ) [NeZero L] (ω : Config3D) : Torus3D L → Bool :=
  fun v => ω (torusRep L v)

/-- Uniform product Bernoulli probability measure on finite torus configurations `Torus3D L → Bool`. -/
def torusBernoulliMeasure (L : ℕ) [NeZero L] : Measure (Torus3D L → Bool) :=
  Measure.pi (fun _ : Torus3D L => bernoulliHalf)

instance instIsProbabilityMeasure_torusBernoulliMeasure (L : ℕ) [NeZero L] :
    IsProbabilityMeasure (torusBernoulliMeasure L) := by
  unfold torusBernoulliMeasure; infer_instance

/-- Uniform fair Bernoulli `FiniteProductSpace` on `Torus3D L → Bool`. -/
def torusProductSpace (L : ℕ) [NeZero L] :
    FiniteProductSpace (Torus3D L) (fun _ => Bool) where
  margin := fun _ _ => (1 / 2 : ℝ)
  margin_nonneg := fun _ _ => by norm_num
  margin_sum_one := fun _ => by simp

lemma card_torus3D (L : ℕ) [NeZero L] : Fintype.card (Torus3D L) = L ^ 3 := by
  simp [Torus3D, Fintype.card_pi, ZMod.card]

lemma measurableSet_torusConfig (L : ℕ) [NeZero L] (s : Set (Torus3D L → Bool)) :
    MeasurableSet s := by
  classical
  have hs : s = ⋃ η ∈ (Finset.univ.filter (fun η : Torus3D L → Bool => η ∈ s)),
      ({η} : Set (Torus3D L → Bool)) := by
    ext η; simp
  rw [hs]
  refine Finset.measurableSet_biUnion _ fun η _ => ?_
  rw [← Set.univ_pi_singleton]
  exact MeasurableSet.univ_pi fun _ => MeasurableSet.singleton _

lemma measurable_of_torusConfig {β : Type*} [MeasurableSpace β] (L : ℕ) [NeZero L]
    (f : (Torus3D L → Bool) → β) : Measurable f :=
  fun s _ => measurableSet_torusConfig L (f ⁻¹' s)

lemma measurable_restrictTorus (L : ℕ) [NeZero L] : Measurable (restrictTorus L) :=
  measurable_pi_iff.mpr fun v => measurable_pi_apply (torusRep L v)

private lemma bernoulliHalf_singleton' (b : Bool) : bernoulliHalf {b} = 1 / 2 := by
  cases b <;> simp [bernoulliHalf, Measure.dirac_apply' _ (MeasurableSet.singleton _)]

lemma torusBernoulliMeasure_singleton (L : ℕ) [NeZero L] (η : Torus3D L → Bool) :
    torusBernoulliMeasure L {η} = (1 / 2 : ℝ≥0∞) ^ (L ^ 3) := by
  unfold torusBernoulliMeasure
  rw [← Set.univ_pi_singleton, Measure.pi_pi]
  simp only [bernoulliHalf_singleton', Finset.prod_const, Finset.card_univ, card_torus3D]

lemma torusProductSpace_prob (L : ℕ) [NeZero L] (η : Torus3D L → Bool) :
    (torusProductSpace L).prob η = (1 / 2 : ℝ) ^ (L ^ 3) := by
  unfold FiniteProductSpace.prob torusProductSpace
  simp only [Finset.prod_const, Finset.card_univ, card_torus3D]

lemma torusProductSpace_prob_zpow (L : ℕ) [NeZero L] (η : Torus3D L → Bool) :
    (torusProductSpace L).prob η = (2 : ℝ) ^ (-(L ^ 3 : ℤ)) := by
  rw [torusProductSpace_prob L η, zpow_neg, show ((L : ℤ) ^ 3) = ((L ^ 3 : ℕ) : ℤ) by push_cast; rfl,
    zpow_natCast, one_div, inv_pow]

lemma torusBernoulliMeasure_singleton_eq_ofReal_prob (L : ℕ) [NeZero L] (η : Torus3D L → Bool) :
    torusBernoulliMeasure L {η} = ENNReal.ofReal ((torusProductSpace L).prob η) := by
  rw [torusBernoulliMeasure_singleton, torusProductSpace_prob, ENNReal.ofReal_pow (by norm_num)]
  congr 1
  rw [ENNReal.ofReal_div_of_pos two_pos, ENNReal.ofReal_one, ENNReal.ofReal_ofNat]

lemma torusBernoulliMeasure_coe_finset (L : ℕ) [NeZero L] (E : Finset (Torus3D L → Bool)) :
    torusBernoulliMeasure L (E : Set (Torus3D L → Bool)) =
      ENNReal.ofReal ((torusProductSpace L).eventProb E) := by
  have hE : (E : Set (Torus3D L → Bool)) = ⋃ η ∈ E, ({η} : Set (Torus3D L → Bool)) := by
    ext η; simp
  rw [hE, measure_biUnion_finset]
  · simp_rw [torusBernoulliMeasure_singleton_eq_ofReal_prob]
    rw [FiniteProductSpace.eventProb, ENNReal.ofReal_sum_of_nonneg fun η _ =>
      (torusProductSpace L).prob_nonneg η]
  · intro η₁ _ η₂ _ hne; exact Set.disjoint_singleton.mpr hne
  · intro η _; exact measurableSet_torusConfig L {η}

/-- **Exact Projection Bridge (`bernoulliMeasure3D.map (restrictTorus L) = torusBernoulliMeasure L`):**
Pushforward of the infinite-volume i.i.d. Bernoulli measure under `restrictTorus L` equals the
exact uniform product measure on `Torus3D L → Bool` with singleton mass `2 ^ (-L^3)`. -/
theorem map_restrictTorus_bernoulliMeasure3D (L : ℕ) [NeZero L] :
    bernoulliMeasure3D.map (restrictTorus L) = torusBernoulliMeasure L := by
  classical
  let S : Finset Site3D := Finset.univ.image (torusRep L)
  have hS_card : S.card = L ^ 3 := by
    rw [Finset.card_image_of_injective _ (torusRep_injective L), Finset.card_univ, card_torus3D]
  have hsing : ∀ η : Torus3D L → Bool,
      bernoulliMeasure3D.map (restrictTorus L) {η} = torusBernoulliMeasure L {η} := fun η => by
    rw [Measure.map_apply (measurable_restrictTorus L) (measurableSet_torusConfig L {η}),
      torusBernoulliMeasure_singleton]
    let g : S → Bool := fun x => η (projTorus L x.1)
    have hpre : restrictTorus L ⁻¹' ({η} : Set (Torus3D L → Bool)) =
        S.restrict ⁻¹' ({g} : Set (S → Bool)) := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_singleton_iff]
      constructor
      · intro h; funext ⟨x, hx⟩
        rcases Finset.mem_image.mp hx with ⟨v, _, rfl⟩
        have hv := congrFun h v
        simpa [restrictTorus, Finset.restrict, g, projTorus_torusRep] using hv
      · intro h; funext v
        have hv := congrFun h ⟨torusRep L v, Finset.mem_image.mpr ⟨v, Finset.mem_univ v, rfl⟩⟩
        simpa [restrictTorus, Finset.restrict, g, projTorus_torusRep] using hv
    have hm_r : Measurable (S.restrict : Config3D → S → Bool) :=
      measurable_pi_iff.mpr fun i => measurable_pi_apply i.1
    rw [hpre, ← Measure.map_apply hm_r (MeasurableSet.singleton g), bernoulliMeasure3D,
      Measure.infinitePi_map_restrict, ← Set.univ_pi_singleton, Measure.pi_pi]
    simp only [bernoulliHalf_singleton', Finset.prod_const, Finset.card_univ, Fintype.card_coe, hS_card]
  ext s _
  let F : Finset (Torus3D L → Bool) := Finset.univ.filter (fun η => η ∈ s)
  have hs : s = ⋃ η ∈ F, ({η} : Set (Torus3D L → Bool)) := by ext η; simp [F]
  rw [hs, measure_biUnion_finset, measure_biUnion_finset]
  · exact Finset.sum_congr rfl fun η _ => hsing η
  · intro η₁ _ η₂ _ hne; exact Set.disjoint_singleton.mpr hne
  · intro η _; exact measurableSet_torusConfig L {η}
  · intro η₁ _ η₂ _ hne; exact Set.disjoint_singleton.mpr hne
  · intro η _; exact measurableSet_torusConfig L {η}

/-- Exact probability bridge between `bernoulliMeasure3D` preimages and `FiniteProductSpace.eventProb`. -/
theorem bernoulliMeasure3D_preimage_restrictTorus (L : ℕ) [NeZero L]
    (E : Finset (Torus3D L → Bool)) :
    bernoulliMeasure3D (restrictTorus L ⁻¹' (E : Set (Torus3D L → Bool))) =
      ENNReal.ofReal ((torusProductSpace L).eventProb E) := by
  rw [← Measure.map_apply (measurable_restrictTorus L) (measurableSet_torusConfig L _),
    map_restrictTorus_bernoulliMeasure3D, torusBernoulliMeasure_coe_finset]

lemma lintegral_torusBernoulliMeasure (L : ℕ) [NeZero L] (f : (Torus3D L → Bool) → ℝ≥0∞) :
    ∫⁻ η, f η ∂torusBernoulliMeasure L =
      ∑ η : Torus3D L → Bool, ENNReal.ofReal ((torusProductSpace L).prob η) * f η := by
  have huniv : (Set.univ : Set (Torus3D L → Bool)) =
      ⋃ η ∈ (Finset.univ : Finset (Torus3D L → Bool)), ({η} : Set (Torus3D L → Bool)) := by
    ext η; simp
  rw [← setLIntegral_univ, huniv, lintegral_biUnion_finset]
  · refine Finset.sum_congr rfl fun η _ => ?_
    rw [lintegral_singleton, torusBernoulliMeasure_singleton_eq_ofReal_prob, mul_comm]
  · intro η₁ _ η₂ _ hne; exact Set.disjoint_singleton.mpr hne
  · intro η _; exact measurableSet_torusConfig L {η}

theorem lintegral_comp_restrictTorus (L : ℕ) [NeZero L] (f : (Torus3D L → Bool) → ℝ≥0∞) :
    ∫⁻ ω, f (restrictTorus L ω) ∂bernoulliMeasure3D =
      ∑ η : Torus3D L → Bool, ENNReal.ofReal ((torusProductSpace L).prob η) * f η := by
  rw [← lintegral_map (measurable_of_torusConfig L f) (measurable_restrictTorus L),
    map_restrictTorus_bernoulliMeasure3D, lintegral_torusBernoulliMeasure]

theorem lintegral_ofReal_comp_restrictTorus (L : ℕ) [NeZero L] (f : (Torus3D L → Bool) → ℝ)
    (hf : ∀ η, 0 ≤ f η) :
    ∫⁻ ω, ENNReal.ofReal (f (restrictTorus L ω)) ∂bernoulliMeasure3D =
      ENNReal.ofReal (∑ η : Torus3D L → Bool, (torusProductSpace L).prob η * f η) := by
  rw [lintegral_comp_restrictTorus L (fun η => ENNReal.ofReal (f η)),
    ENNReal.ofReal_sum_of_nonneg fun η _ => mul_nonneg ((torusProductSpace L).prob_nonneg η) (hf η)]
  exact Finset.sum_congr rfl fun η _ =>
    (ENNReal.ofReal_mul ((torusProductSpace L).prob_nonneg η)).symm

/-! ### Torus Hamiltonian / Resolvent Factorization & Translation Invariance -/

/-- Diagonal random potential directly on finite torus configurations `η : Torus3D L → Bool`. -/
def torusPot3DOf (L : ℕ) (η : Torus3D L → Bool) : Matrix (Torus3D L) (Torus3D L) ℂ :=
  Matrix.diagonal (fun u => (Anderson3D.signVal (η u) : ℂ))

/-- Periodic torus Hamiltonian directly on finite torus configurations `η : Torus3D L → Bool`. -/
def torusHam3DOf (L : ℕ) (σ : ℝ) (η : Torus3D L → Bool) : Matrix (Torus3D L) (Torus3D L) ℂ :=
  -torusAdj3D L + (σ : ℂ) • torusPot3DOf L η

/-- Periodic torus resolvent directly on finite torus configurations `η : Torus3D L → Bool`. -/
def torusRes3DOf (L : ℕ) [NeZero L] (σ : ℝ) (η : Torus3D L → Bool) (z : ℂ) :
    Matrix (Torus3D L) (Torus3D L) ℂ :=
  (torusHam3DOf L σ η - z • (1 : Matrix (Torus3D L) (Torus3D L) ℂ))⁻¹

lemma torusHam3D_eq_of_restrictTorus (L : ℕ) [NeZero L] (σ : ℝ) (ω : Config3D) :
    torusHam3D L σ ω = torusHam3DOf L σ (restrictTorus L ω) := rfl

lemma torusRes3D_eq_of_restrictTorus (L : ℕ) [NeZero L] (σ : ℝ) (ω : Config3D) (z : ℂ) :
    torusRes3D L σ ω z = torusRes3DOf L σ (restrictTorus L ω) z := rfl

/-- Embed a finite torus configuration `η` into `Config3D` so `restrictTorus L (extendTorus L η) = η`. -/
def extendTorus (L : ℕ) (η : Torus3D L → Bool) : Config3D :=
  fun x => η (projTorus L x)

lemma restrictTorus_extendTorus (L : ℕ) [NeZero L] (η : Torus3D L → Bool) :
    restrictTorus L (extendTorus L η) = η := by
  funext v; simp [restrictTorus, extendTorus, projTorus_torusRep]

lemma torusHam3DOf_eq_torusHam3D (L : ℕ) [NeZero L] (σ : ℝ) (η : Torus3D L → Bool) :
    torusHam3DOf L σ η = torusHam3D L σ (extendTorus L η) := by
  rw [torusHam3D_eq_of_restrictTorus, restrictTorus_extendTorus]

lemma torusRes3DOf_eq_torusRes3D (L : ℕ) [NeZero L] (σ : ℝ) (η : Torus3D L → Bool) (z : ℂ) :
    torusRes3DOf L σ η z = torusRes3D L σ (extendTorus L η) z := by
  rw [torusRes3D_eq_of_restrictTorus, restrictTorus_extendTorus]

/-- Lattice translation `η ↦ (v ↦ η (v + a))` on finite torus configurations. -/
def shiftTorusConfig (L : ℕ) (a : Torus3D L) : (Torus3D L → Bool) ≃ (Torus3D L → Bool) where
  toFun η v := η (v + a)
  invFun η v := η (v - a)
  left_inv η := by funext v; simp
  right_inv η := by funext v; simp

/-- Unitary shift permutation matrix `(P_a)_{u, v} = δ_{v, u + a}` on `Torus3D L`. -/
private def torusShiftMat (L : ℕ) (a : Torus3D L) : Matrix (Torus3D L) (Torus3D L) ℂ :=
  fun u v => if v = u + a then 1 else 0

private lemma torusShiftMat_mul_conjTranspose (L : ℕ) [NeZero L] (a : Torus3D L) :
    torusShiftMat L a * (torusShiftMat L a)ᴴ = 1 := by
  ext u v
  rw [Matrix.mul_apply, Matrix.one_apply]
  have hterm : ∀ w, torusShiftMat L a u w * (torusShiftMat L a)ᴴ w v =
      if w = u + a then (if u + a = v + a then (1 : ℂ) else 0) else 0 := fun w => by
    simp only [torusShiftMat, Matrix.conjTranspose_apply]
    by_cases hw : w = u + a
    · subst hw; by_cases hv : u + a = v + a <;> simp [hv]
    · simp [hw]
  simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  by_cases huv : u = v
  · subst huv; simp
  · simp [huv, show u + a ≠ v + a from fun h => huv (add_right_cancel h)]

private lemma torusShiftMat_conjTranspose_mul (L : ℕ) [NeZero L] (a : Torus3D L) :
    (torusShiftMat L a)ᴴ * torusShiftMat L a = 1 := by
  ext u v
  rw [Matrix.mul_apply, Matrix.one_apply]
  have hterm : ∀ w, (torusShiftMat L a)ᴴ u w * torusShiftMat L a w v =
      if w = u - a then (if v = u then (1 : ℂ) else 0) else 0 := fun w => by
    simp only [torusShiftMat, Matrix.conjTranspose_apply]
    have hiff : u = w + a ↔ w = u - a := ⟨fun h => eq_sub_of_add_eq h.symm, fun h => by rw [h, sub_add_cancel]⟩
    by_cases hw : w = u - a
    · subst hw; simp only [sub_add_cancel, ↓reduceIte, star_one, one_mul]
    · simp [show u ≠ w + a from fun h => hw (hiff.mp h), hw]
  simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  by_cases huv : u = v
  · subst huv; simp
  · simp [huv, Ne.symm huv]

private lemma torusShiftMat_conj_apply (L : ℕ) [NeZero L] (a : Torus3D L)
    (M : Matrix (Torus3D L) (Torus3D L) ℂ) (u v : Torus3D L) :
    (torusShiftMat L a * M * (torusShiftMat L a)ᴴ) u v = M (u + a) (v + a) := by
  rw [Matrix.mul_apply]
  have h1 : ∀ w, (torusShiftMat L a * M) u w = M (u + a) w := fun w => by
    rw [Matrix.mul_apply]
    simp only [torusShiftMat, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  simp_rw [h1, Matrix.conjTranspose_apply, torusShiftMat]
  have h2 : ∀ w, M (u + a) w * star (if w = v + a then (1 : ℂ) else 0) =
      if w = v + a then M (u + a) (v + a) else 0 := fun w => by
    by_cases hw : w = v + a
    · subst hw; simp
    · simp [hw]
  simp only [h2, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

lemma torusHam3DOf_shiftTorusConfig (L : ℕ) [NeZero L] (σ : ℝ) (a : Torus3D L)
    (η : Torus3D L → Bool) :
    torusHam3DOf L σ (shiftTorusConfig L a η) =
      torusShiftMat L a * torusHam3DOf L σ η * (torusShiftMat L a)ᴴ := by
  ext u v
  rw [torusShiftMat_conj_apply]
  simp only [torusHam3DOf, Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul,
    torusAdj3D, torusPot3DOf]
  congr 1
  · congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    have hiff : v = u - torusStep L k ↔ v + a = u + a - torusStep L k := by
      rw [show u + a - torusStep L k = (u - torusStep L k) + a by abel]
      exact ⟨fun h => by rw [h], fun h => add_right_cancel h⟩
    by_cases h : v = u - torusStep L k
    · rw [ite_eq_left h, ite_eq_left (hiff.mp h)]
    · rw [ite_eq_right h, ite_eq_right (fun h' => h (hiff.mpr h'))]
  · congr 1
    by_cases huv : u = v
    · subst huv; simp [shiftTorusConfig]
    · have hne : u + a ≠ v + a := fun h => huv (add_right_cancel h)
      simp [Matrix.diagonal_apply_ne _ huv, Matrix.diagonal_apply_ne _ hne]

/-- Exact translation equivariance of the finite torus resolvent. -/
theorem torusRes3DOf_shiftTorusConfig (L : ℕ) [NeZero L] (σ : ℝ) (a : Torus3D L)
    (η : Torus3D L → Bool) {z : ℂ} (hz : 0 < z.im) (u v : Torus3D L) :
    torusRes3DOf L σ (shiftTorusConfig L a η) z u v = torusRes3DOf L σ η z (u + a) (v + a) := by
  let P := torusShiftMat L a
  have hPP' : P * Pᴴ = 1 := torusShiftMat_mul_conjTranspose L a
  have hP'P : Pᴴ * P = 1 := torusShiftMat_conjTranspose_mul L a
  let A := torusHam3DOf L σ η - z • (1 : Matrix (Torus3D L) (Torus3D L) ℂ)
  let A' := torusHam3DOf L σ (shiftTorusConfig L a η) - z • (1 : Matrix (Torus3D L) (Torus3D L) ℂ)
  have hA' : A' = P * A * Pᴴ := by
    simp only [A', A, P, torusHam3DOf_shiftTorusConfig L σ a η, Matrix.mul_sub, Matrix.sub_mul,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hPP']
  have hAR : A * torusRes3DOf L σ η z = 1 := by
    rw [show A = torusHam3D L σ (extendTorus L η) - z • 1 by rw [← torusHam3DOf_eq_torusHam3D],
      torusRes3DOf_eq_torusRes3D]
    exact torusHam3D_sub_smul_mul_torusRes3D L σ (extendTorus L η) hz
  have hmul : A' * (P * torusRes3DOf L σ η z * Pᴴ) = 1 := by
    rw [hA']
    calc P * A * Pᴴ * (P * torusRes3DOf L σ η z * Pᴴ)
        = P * (A * ((Pᴴ * P) * torusRes3DOf L σ η z)) * Pᴴ := by simp only [Matrix.mul_assoc]
      _ = P * (A * torusRes3DOf L σ η z) * Pᴴ := by rw [hP'P, Matrix.one_mul]
      _ = 1 := by rw [hAR, Matrix.mul_one, hPP']
  have hinv : torusRes3DOf L σ (shiftTorusConfig L a η) z = P * torusRes3DOf L σ η z * Pᴴ :=
    Matrix.inv_eq_right_inv hmul
  rw [hinv, torusShiftMat_conj_apply]

/-- Torus translation invariance of arbitrary functionals of diagonal resolvent imaginary parts. -/
theorem torus_diag_expectation_invariant (L : ℕ) [NeZero L] (σ : ℝ) {t : ℝ} (ht : 0 < t)
    (G : (ℝ → ℝ) → ℝ≥0∞) (u v : Torus3D L) :
    ∫⁻ ω, G (fun E => (torusRes3D L σ ω ((E : ℂ) + Complex.I * (t : ℂ)) u u).im) ∂bernoulliMeasure3D =
      ∫⁻ ω, G (fun E => (torusRes3D L σ ω ((E : ℂ) + Complex.I * (t : ℂ)) v v).im) ∂bernoulliMeasure3D := by
  have hrew : ∀ w : Torus3D L,
      ∫⁻ ω, G (fun E => (torusRes3D L σ ω ((E : ℂ) + Complex.I * (t : ℂ)) w w).im) ∂bernoulliMeasure3D =
        ∑ η : Torus3D L → Bool, ENNReal.ofReal ((torusProductSpace L).prob η) *
          G (fun E => (torusRes3DOf L σ η ((E : ℂ) + Complex.I * (t : ℂ)) w w).im) := fun w =>
    lintegral_comp_restrictTorus L
      (fun η => G (fun E => (torusRes3DOf L σ η ((E : ℂ) + Complex.I * (t : ℂ)) w w).im))
  rw [hrew u, hrew v]
  refine (Equiv.sum_comp (shiftTorusConfig L (v - u)) _).symm.trans ?_
  refine Finset.sum_congr rfl fun η _ => ?_
  rw [torusProductSpace_prob, torusProductSpace_prob]
  congr 2
  funext E
  have hz : 0 < ((E : ℂ) + Complex.I * (t : ℂ)).im := by simp [ht]
  rw [torusRes3DOf_shiftTorusConfig L σ (v - u) η hz u u, show u + (v - u) = v by abel]

/-- Real-valued finite-torus sum-to-origin translation invariance. -/
theorem torus_sum_expectation_eq_vol_mul (L : ℕ) [NeZero L] (σ : ℝ) {t : ℝ} (ht : 0 < t)
    (G : (ℝ → ℝ) → ℝ) (u₀ : Torus3D L) :
    ∑ η : Torus3D L → Bool, (torusProductSpace L).prob η *
        (∑ u : Torus3D L, G (fun E => (torusRes3DOf L σ η ((E : ℂ) + Complex.I * (t : ℂ)) u u).im)) =
      (L ^ 3 : ℝ) * ∑ η : Torus3D L → Bool, (torusProductSpace L).prob η *
        G (fun E => (torusRes3DOf L σ η ((E : ℂ) + Complex.I * (t : ℂ)) u₀ u₀).im) := by
  rw [Finset.sum_congr rfl fun η _ => Finset.mul_sum _ _ _, Finset.sum_comm]
  have hsite : ∀ u : Torus3D L,
      ∑ η : Torus3D L → Bool, (torusProductSpace L).prob η *
          G (fun E => (torusRes3DOf L σ η ((E : ℂ) + Complex.I * (t : ℂ)) u u).im) =
        ∑ η : Torus3D L → Bool, (torusProductSpace L).prob η *
          G (fun E => (torusRes3DOf L σ η ((E : ℂ) + Complex.I * (t : ℂ)) u₀ u₀).im) := fun u => by
    refine (Equiv.sum_comp (shiftTorusConfig L (u₀ - u)) _).symm.trans ?_
    refine Finset.sum_congr rfl fun η _ => ?_
    rw [torusProductSpace_prob, torusProductSpace_prob]
    congr 2
    funext E
    have hz : 0 < ((E : ℂ) + Complex.I * (t : ℂ)).im := by simp [ht]
    rw [torusRes3DOf_shiftTorusConfig L σ (u₀ - u) η hz u u, show u + (u₀ - u) = u₀ by abel]
  simp_rw [hsite, Finset.sum_const, Finset.card_univ, card_torus3D, nsmul_eq_mul, Nat.cast_pow]

/-- Exact fair-sign XOR independence: flipping fair Bernoulli signs by
any independent flip array leaves the final true signs fair and independent of the flip array. -/
theorem fair_bool_xor_independent {Aux : Type*} [Fintype Aux] (L : ℕ) [NeZero L]
    (w_aux : Aux → ℝ) (flip : Aux → Torus3D L → Bool)
    (F : (Torus3D L → Bool) → Aux → ℝ) :
    ∑ η : Torus3D L → Bool, ∑ a : Aux,
        (torusProductSpace L).prob η * w_aux a * F (fun v => xor (η v) (flip a v)) a =
      ∑ η : Torus3D L → Bool, ∑ a : Aux,
        (torusProductSpace L).prob η * w_aux a * F η a := by
  conv_lhs => rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  let e : (Torus3D L → Bool) ≃ (Torus3D L → Bool) :=
    { toFun := fun η v => xor (η v) (flip a v)
      invFun := fun η v => xor (η v) (flip a v)
      left_inv := fun η => by funext v; dsimp only; cases η v <;> cases flip a v <;> rfl
      right_inv := fun η => by funext v; dsimp only; cases η v <;> cases flip a v <;> rfl }
  refine (Equiv.sum_comp e _).symm.trans ?_
  refine Finset.sum_congr rfl fun η _ => ?_
  rw [torusProductSpace_prob, torusProductSpace_prob]
  have hinv : (fun v => xor (e η v) (flip a v)) = η := e.left_inv η
  rw [hinv]

/-- Periodic `ℓ∞` distance on `Torus3D L` via the balanced representative `torusRep L`. -/
def torusLinfDist (L : ℕ) (u v : Torus3D L) : ℕ :=
  linfDist3D (torusRep L (u - v)) 0

/-- Ball volume bound on `Torus3D L`: `#{v | torusLinfDist L u v ≤ h} ≤ (2h + 1)³`. -/
theorem card_torusLinfBall_le (L : ℕ) [NeZero L] (u : Torus3D L) (h : ℕ) :
    (Finset.univ.filter (fun v : Torus3D L => torusLinfDist L u v ≤ h)).card ≤ (2 * h + 1) ^ 3 := by
  let S := Finset.univ.filter (fun v : Torus3D L => torusLinfDist L u v ≤ h)
  have hinj : Function.Injective (fun v : Torus3D L => torusRep L (u - v)) := fun v₁ v₂ hEq => by
    have hsub := torusRep_injective L hEq
    exact sub_right_inj.mp hsub
  have hsub : S.image (fun v => torusRep L (u - v)) ⊆ cube3D 0 h := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨v, hv, rfl⟩
    exact mem_cube3D.mpr (Finset.mem_filter.mp hv).2
  calc S.card = (S.image (fun v => torusRep L (u - v))).card :=
        (Finset.card_image_of_injective S hinj).symm
    _ ≤ (cube3D 0 h).card := Finset.card_le_card hsub
    _ = (2 * h + 1) ^ 3 := card_cube3D 0 h

/-!
================================================================================
## Section 2: Finite-Torus Spectral Representation, Continuity & Energy Integrals
================================================================================
-/

lemma torusHam3D_sub_E_diag_eq (L : ℕ) (σ : ℝ) (ω : Config3D) (E t : ℝ) :
    torusHam3D L σ ω - ((E : ℂ) + Complex.I * (t : ℂ)) • (1 : Matrix (Torus3D L) (Torus3D L) ℂ) =
      torusHam3D L σ ω - (E : ℂ) • 1 - Matrix.diagonal (fun _ => Complex.I * (t : ℂ)) := by
  ext u v; by_cases huv : u = v
  · subst huv; simp [sub_sub, add_smul]
  · simp [Matrix.one_apply_ne huv, Matrix.diagonal_apply_ne _ huv]

lemma torusRes3D_left_inv_diag (L : ℕ) [NeZero L] (σ : ℝ) (ω : Config3D) (E : ℝ)
    {t : ℝ} (ht : 0 < t) :
    (torusHam3D L σ ω - (E : ℂ) • 1 - Matrix.diagonal (fun _ => Complex.I * (t : ℂ))) *
      torusRes3D L σ ω ((E : ℂ) + Complex.I * (t : ℂ)) = 1 := by
  rw [← torusHam3D_sub_E_diag_eq]
  exact torusHam3D_sub_smul_mul_torusRes3D L σ ω (by simp [ht])

lemma torusRes3D_right_inv_diag (L : ℕ) [NeZero L] (σ : ℝ) (ω : Config3D) (E : ℝ)
    {t : ℝ} (ht : 0 < t) :
    torusRes3D L σ ω ((E : ℂ) + Complex.I * (t : ℂ)) *
      (torusHam3D L σ ω - (E : ℂ) • 1 - Matrix.diagonal (fun _ => Complex.I * (t : ℂ))) = 1 := by
  rw [← torusHam3D_sub_E_diag_eq]
  exact torusRes3D_mul_torusHam3D_sub_smul L σ ω (by simp [ht])

/-- Explicit spectral diagonalization of `torusRes3D L σ ω (E + I * t)`. -/
theorem torusRes3D_eq_spectral (L : ℕ) [NeZero L] (σ : ℝ) (ω : Config3D) (E : ℝ)
    {t : ℝ} (ht : 0 < t) :
    let hH := torusHam3D_isHermitian L σ ω
    let U : Matrix (Torus3D L) (Torus3D L) ℂ := hH.eigenvectorUnitary
    let lam := hH.eigenvalues
    torusRes3D L σ ω ((E : ℂ) + Complex.I * (t : ℂ)) =
      U * Matrix.diagonal (fun k => (((lam k - E : ℝ) : ℂ) - Complex.I * (t : ℂ))⁻¹) * Uᴴ := by
  intro hH U lam
  have hUU' : U * Uᴴ = 1 := Unitary.coe_mul_star_self hH.eigenvectorUnitary
  have hU'U : Uᴴ * U = 1 := Unitary.coe_star_mul_self hH.eigenvectorUnitary
  have hspec : torusHam3D L σ ω = U * Matrix.diagonal (fun k => (lam k : ℂ)) * Uᴴ := by
    simpa [U, lam, Function.comp_def, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using
      hH.spectral_theorem
  have hA : torusHam3D L σ ω - ((E : ℂ) + Complex.I * (t : ℂ)) • 1 =
      U * Matrix.diagonal (fun k => ((lam k - E : ℝ) : ℂ) - Complex.I * (t : ℂ)) * Uᴴ := by
    have hdiag_c : Matrix.diagonal (fun _ : Torus3D L => (E : ℂ) + Complex.I * (t : ℂ)) =
        ((E : ℂ) + Complex.I * (t : ℂ)) • (1 : Matrix (Torus3D L) (Torus3D L) ℂ) := by
      ext i j; by_cases hij : i = j
      · subst hij; simp
      · simp [Matrix.diagonal_apply_ne _ hij, Matrix.one_apply_ne hij]
    have hconst : ((E : ℂ) + Complex.I * (t : ℂ)) • (1 : Matrix (Torus3D L) (Torus3D L) ℂ) =
        U * Matrix.diagonal (fun _ => (E : ℂ) + Complex.I * (t : ℂ)) * Uᴴ := by
      rw [hdiag_c, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hUU']
    rw [hspec, hconst, ← Matrix.sub_mul, ← Matrix.mul_sub]
    congr 2; ext i j; by_cases hij : i = j
    · subst hij; simp only [Matrix.sub_apply, Matrix.diagonal_apply_eq]; push_cast; ring
    · simp [hij]
  have hne : ∀ k : Torus3D L, ((lam k - E : ℝ) : ℂ) - Complex.I * (t : ℂ) ≠ 0 := fun k hk => by
    have him := congrArg Complex.im hk
    simp only [Complex.sub_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, zero_mul, one_mul, zero_add, zero_sub, Complex.zero_im] at him
    linarith
  apply Matrix.inv_eq_right_inv
  rw [hA]
  calc U * Matrix.diagonal (fun k => ((lam k - E : ℝ) : ℂ) - Complex.I * (t : ℂ)) * Uᴴ *
        (U * Matrix.diagonal (fun k => (((lam k - E : ℝ) : ℂ) - Complex.I * (t : ℂ))⁻¹) * Uᴴ)
      = U * (Matrix.diagonal (fun k => ((lam k - E : ℝ) : ℂ) - Complex.I * (t : ℂ)) *
          ((Uᴴ * U) * Matrix.diagonal (fun k => (((lam k - E : ℝ) : ℂ) - Complex.I * (t : ℂ))⁻¹))) * Uᴴ := by
        simp only [Matrix.mul_assoc]
    _ = U * (Matrix.diagonal (fun k => ((lam k - E : ℝ) : ℂ) - Complex.I * (t : ℂ)) *
          Matrix.diagonal (fun k => (((lam k - E : ℝ) : ℂ) - Complex.I * (t : ℂ))⁻¹)) * Uᴴ := by
        rw [hU'U, Matrix.one_mul]
    _ = U * 1 * Uᴴ := by
        congr 2; rw [Matrix.diagonal_mul_diagonal]
        ext i j; by_cases hij : i = j
        · subst hij; simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq]
          exact mul_inv_cancel₀ (hne i)
        · simp [hij]
    _ = 1 := by rw [Matrix.mul_one, hUU']

private lemma inv_sub_I_im (a t : ℝ) :
    (((a : ℂ) - Complex.I * (t : ℂ))⁻¹).im = t / (a ^ 2 + t ^ 2) := by
  have hsq : Complex.normSq ((a : ℂ) - Complex.I * (t : ℂ)) = a ^ 2 + t ^ 2 := by
    simp [Complex.normSq_apply]; ring
  rw [Complex.inv_im, hsq]
  simp only [Complex.sub_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
    Complex.ofReal_re, zero_mul, one_mul, zero_add, zero_sub, neg_neg]

/-- Exact Poisson-sum formula for `Im (torusRes3D L σ ω (E + I * t))_{uu}` with unitary weights. -/
theorem torusRes3D_diag_im_eq_spectral_sum (L : ℕ) [NeZero L] (σ : ℝ) (ω : Config3D) (E : ℝ)
    {t : ℝ} (ht : 0 < t) (u : Torus3D L) :
    let hH := torusHam3D_isHermitian L σ ω
    let U : Matrix (Torus3D L) (Torus3D L) ℂ := hH.eigenvectorUnitary
    let lam := hH.eigenvalues
    (torusRes3D L σ ω ((E : ℂ) + Complex.I * (t : ℂ)) u u).im =
      ∑ k : Torus3D L, ‖U u k‖ ^ 2 * (t / ((lam k - E) ^ 2 + t ^ 2)) := by
  intro hH U lam
  rw [torusRes3D_eq_spectral L σ ω E ht]
  rw [Matrix.mul_apply, Complex.im_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Matrix.mul_diagonal, Matrix.conjTranspose_apply]
  have h1 : U u k * (((lam k - E : ℝ) : ℂ) - Complex.I * (t : ℂ))⁻¹ * star (U u k) =
      ((‖U u k‖ ^ 2 : ℝ) : ℂ) * (((lam k - E : ℝ) : ℂ) - Complex.I * (t : ℂ))⁻¹ := by
    calc U u k * (((lam k - E : ℝ) : ℂ) - Complex.I * (t : ℂ))⁻¹ * star (U u k)
        = (star (U u k) * U u k) * (((lam k - E : ℝ) : ℂ) - Complex.I * (t : ℂ))⁻¹ := by ring
      _ = ((‖U u k‖ ^ 2 : ℝ) : ℂ) * (((lam k - E : ℝ) : ℂ) - Complex.I * (t : ℂ))⁻¹ := by
        rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
  change (U u k * (((lam k - E : ℝ) : ℂ) - Complex.I * (t : ℂ))⁻¹ * star (U u k)).im = _
  rw [h1, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
    inv_sub_I_im (lam k - E) t]

private lemma torusHam3D_unitary_row_norm_sq_sum (L : ℕ) [NeZero L] (σ : ℝ) (ω : Config3D)
    (u : Torus3D L) :
    let U : Matrix (Torus3D L) (Torus3D L) ℂ := (torusHam3D_isHermitian L σ ω).eigenvectorUnitary
    ∑ k : Torus3D L, ‖U u k‖ ^ 2 = 1 := by
  intro U
  have hUU' : U * Uᴴ = 1 := Unitary.coe_mul_star_self (torusHam3D_isHermitian L σ ω).eigenvectorUnitary
  have hdiag := congrFun (congrFun hUU' u) u
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq] at hdiag
  have hre := congrArg Complex.re hdiag
  rw [Complex.re_sum, Complex.one_re] at hre
  rw [← hre]
  refine Finset.sum_congr rfl fun k _ => ?_
  have h1 : U u k * star (U u k) = ((‖U u k‖ ^ 2 : ℝ) : ℂ) := by
    rw [mul_comm, Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
  rw [h1, Complex.ofReal_re]

lemma torusRes3D_diag_im_continuous (L : ℕ) [NeZero L] (σ : ℝ) (ω : Config3D)
    {t : ℝ} (ht : 0 < t) (u : Torus3D L) :
    Continuous (fun E : ℝ => (torusRes3D L σ ω ((E : ℂ) + Complex.I * (t : ℂ)) u u).im) := by
  have heq : (fun E : ℝ => (torusRes3D L σ ω ((E : ℂ) + Complex.I * (t : ℂ)) u u).im) =
      fun E : ℝ => ∑ k : Torus3D L,
        ‖((torusHam3D_isHermitian L σ ω).eigenvectorUnitary : Matrix _ _ ℂ) u k‖ ^ 2 *
          (t / (((torusHam3D_isHermitian L σ ω).eigenvalues k - E) ^ 2 + t ^ 2)) :=
    funext fun E => torusRes3D_diag_im_eq_spectral_sum L σ ω E ht u
  rw [heq]
  refine continuous_finsetSum _ fun k _ => continuous_const.mul (continuous_const.div ?_ fun E => by positivity)
  exact ((continuous_const.sub continuous_id).pow 2).add continuous_const

/-- Pointwise upper bound `Im (torusRes3D L σ ω (E + I * t))_{uu} ≤ t⁻¹`. -/
lemma torusRes3D_diag_im_le_inv (L : ℕ) [NeZero L] (σ : ℝ) (ω : Config3D) (E : ℝ)
    {t : ℝ} (ht : 0 < t) (u : Torus3D L) :
    (torusRes3D L σ ω ((E : ℂ) + Complex.I * (t : ℂ)) u u).im ≤ t⁻¹ := by
  rw [torusRes3D_diag_im_eq_spectral_sum L σ ω E ht u]
  let hH := torusHam3D_isHermitian L σ ω
  let U : Matrix (Torus3D L) (Torus3D L) ℂ := hH.eigenvectorUnitary
  calc ∑ k : Torus3D L, ‖U u k‖ ^ 2 * (t / ((hH.eigenvalues k - E) ^ 2 + t ^ 2))
      ≤ ∑ k : Torus3D L, ‖U u k‖ ^ 2 * t⁻¹ := Finset.sum_le_sum fun k _ =>
        mul_le_mul_of_nonneg_left (by
          rw [div_le_iff₀ (by positivity)]
          calc t = t⁻¹ * t ^ 2 := by field_simp [ht.ne']
            _ ≤ t⁻¹ * ((hH.eigenvalues k - E) ^ 2 + t ^ 2) :=
              mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)) (sq_nonneg _)
    _ = (∑ k : Torus3D L, ‖U u k‖ ^ 2) * t⁻¹ := (Finset.sum_mul _ _ _).symm
    _ = t⁻¹ := by rw [torusHam3D_unitary_row_norm_sq_sum L σ ω u, one_mul]

/-- Elementary Cauchy-kernel energy integral bound `∫_{Ioo a b} t / ((λ - E)² + t²) dE ≤ π`. -/
private lemma setIntegral_cauchy_Ioo_le_pi (lam a b : ℝ) {t : ℝ} (ht : 0 < t) (hab : a ≤ b) :
    ∫ E in Set.Ioo a b, t / ((lam - E) ^ 2 + t ^ 2) ∂volume ≤ Real.pi := by
  let f : ℝ → ℝ := fun E => t / ((lam - E) ^ 2 + t ^ 2)
  let F : ℝ → ℝ := fun E => Real.arctan ((E - lam) / t)
  have hf_cont : Continuous f :=
    continuous_const.div (((continuous_const.sub continuous_id).pow 2).add continuous_const)
      (fun E => by positivity)
  have hderiv : ∀ E ∈ Set.uIcc a b, HasDerivAt F (f E) E := fun E _ => by
    have h1 : HasDerivAt (fun E => (E - lam) / t) (1 / t) E := by
      simpa using ((hasDerivAt_id E).sub_const lam).div_const t
    have h2 := (Real.hasDerivAt_arctan _).comp E h1
    have hEq : 1 / (1 + ((E - lam) / t) ^ 2) * (1 / t) = f E := by
      dsimp only [f]
      have hd1 : (lam - E) ^ 2 + t ^ 2 ≠ 0 := by positivity
      have hd2 : 1 + ((E - lam) / t) ^ 2 ≠ 0 := by positivity
      field_simp [ht.ne', hd1, hd2]; ring
    rwa [hEq] at h2
  have hint_eq : ∫ E in Set.Ioo a b, f E ∂volume = F b - F a := by
    rw [MeasureTheory.setIntegral_congr_set MeasureTheory.Ioo_ae_eq_Ioc,
      ← intervalIntegral.integral_of_le hab,
      intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hf_cont.intervalIntegrable a b)]
  rw [hint_eq]
  linarith [Real.arctan_lt_pi_div_two ((b - lam) / t), Real.neg_pi_div_two_lt_arctan ((a - lam) / t)]

/-- **Uniform Energy Integral Bound:**
For every configuration `ω`, site `u : Torus3D L`, `t > 0`, and `a ≤ b`,
`∫_{E ∈ Ioo a b} Im (torusRes3D L σ ω (E + I * t))_{uu} dE ≤ π`. -/
theorem torusRes3D_diag_im_setIntegral_le_pi (L : ℕ) [NeZero L] (σ : ℝ) (ω : Config3D)
    {t a b : ℝ} (ht : 0 < t) (hab : a ≤ b) (u : Torus3D L) :
    ∫ E in Set.Ioo a b, (torusRes3D L σ ω ((E : ℂ) + Complex.I * (t : ℂ)) u u).im ∂volume ≤ Real.pi := by
  let hH := torusHam3D_isHermitian L σ ω
  let U : Matrix (Torus3D L) (Torus3D L) ℂ := hH.eigenvectorUnitary
  let term : Torus3D L → ℝ → ℝ := fun k E => ‖U u k‖ ^ 2 * (t / ((hH.eigenvalues k - E) ^ 2 + t ^ 2))
  have hint : ∀ k : Torus3D L, IntegrableOn (term k) (Set.Ioo a b) volume := fun k => by
    have hc : Continuous (term k) := continuous_const.mul (continuous_const.div
      (((continuous_const.sub continuous_id).pow 2).add continuous_const) (fun E => by positivity))
    exact hc.continuousOn.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
  have heq : (fun E : ℝ => (torusRes3D L σ ω ((E : ℂ) + Complex.I * (t : ℂ)) u u).im) =
      fun E => ∑ k : Torus3D L, term k E :=
    funext fun E => torusRes3D_diag_im_eq_spectral_sum L σ ω E ht u
  rw [heq, integral_finsetSum Finset.univ (fun k _ => hint k)]
  calc ∑ k : Torus3D L, ∫ E in Set.Ioo a b, term k E ∂volume
      = ∑ k : Torus3D L, ‖U u k‖ ^ 2 * ∫ E in Set.Ioo a b, t / ((hH.eigenvalues k - E) ^ 2 + t ^ 2) ∂volume :=
        Finset.sum_congr rfl fun k _ => integral_const_mul _ _
    _ ≤ ∑ k : Torus3D L, ‖U u k‖ ^ 2 * Real.pi := Finset.sum_le_sum fun k _ =>
        mul_le_mul_of_nonneg_left (setIntegral_cauchy_Ioo_le_pi (hH.eigenvalues k) a b ht hab) (sq_nonneg _)
    _ = (∑ k : Torus3D L, ‖U u k‖ ^ 2) * Real.pi := (Finset.sum_mul _ _ _).symm
    _ = Real.pi := by rw [torusHam3D_unitary_row_norm_sq_sum L σ ω u, one_mul]

theorem torusRes3D_diag_im_setLIntegral_le_pi (L : ℕ) [NeZero L] (σ : ℝ) (ω : Config3D)
    {t a b : ℝ} (ht : 0 < t) (hab : a ≤ b) (u : Torus3D L) :
    ∫⁻ E in Set.Ioo a b,
        ENNReal.ofReal (torusRes3D L σ ω ((E : ℂ) + Complex.I * (t : ℂ)) u u).im ∂volume ≤
      ENNReal.ofReal Real.pi := by
  have hint : IntegrableOn (fun E : ℝ => (torusRes3D L σ ω ((E : ℂ) + Complex.I * (t : ℂ)) u u).im)
      (Set.Ioo a b) volume :=
    (torusRes3D_diag_im_continuous L σ ω ht u).continuousOn.integrableOn_Icc.mono_set
      Set.Ioo_subset_Icc_self
  rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint
    (ae_of_all _ fun E => torusRes3D_diag_im_nonneg L σ ω (by simp [ht]) u)]
  exact ENNReal.ofReal_le_ofReal (torusRes3D_diag_im_setIntegral_le_pi L σ ω ht hab u)

/-- Explicit Hermitian square root `S_D` of `D = t • matIm (torusRes3D L σ ω (E + I * t))`. -/
def torusRes3DSqrtD (L : ℕ) [NeZero L] (σ : ℝ) (ω : Config3D) (E t : ℝ) :
    Matrix (Torus3D L) (Torus3D L) ℂ :=
  let hH := torusHam3D_isHermitian L σ ω
  let U : Matrix (Torus3D L) (Torus3D L) ℂ := hH.eigenvectorUnitary
  U * Matrix.diagonal (fun k => ((t / Real.sqrt ((hH.eigenvalues k - E) ^ 2 + t ^ 2) : ℝ) : ℂ)) * Uᴴ

lemma torusRes3DSqrtD_isHermitian (L : ℕ) [NeZero L] (σ : ℝ) (ω : Config3D) (E t : ℝ) :
    (torusRes3DSqrtD L σ ω E t).IsHermitian := by
  unfold torusRes3DSqrtD
  rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, diag_real_conjTranspose, Matrix.mul_assoc]

lemma torusRes3DSqrtD_sq (L : ℕ) [NeZero L] (σ : ℝ) (ω : Config3D) (E : ℝ) {t : ℝ} (ht : 0 < t) :
    torusRes3DSqrtD L σ ω E t * torusRes3DSqrtD L σ ω E t =
      (t : ℂ) • matIm (torusRes3D L σ ω ((E : ℂ) + Complex.I * (t : ℂ))) := by
  let hH := torusHam3D_isHermitian L σ ω
  let U : Matrix (Torus3D L) (Torus3D L) ℂ := hH.eigenvectorUnitary
  let lam := hH.eigenvalues
  have hU'U : Uᴴ * U = 1 := Unitary.coe_star_mul_self hH.eigenvectorUnitary
  have hLHS : torusRes3DSqrtD L σ ω E t * torusRes3DSqrtD L σ ω E t =
      U * Matrix.diagonal (fun k => ((t ^ 2 / ((lam k - E) ^ 2 + t ^ 2) : ℝ) : ℂ)) * Uᴴ := by
    unfold torusRes3DSqrtD
    calc U * Matrix.diagonal (fun k => ((t / Real.sqrt ((lam k - E) ^ 2 + t ^ 2) : ℝ) : ℂ)) * Uᴴ *
          (U * Matrix.diagonal (fun k => ((t / Real.sqrt ((lam k - E) ^ 2 + t ^ 2) : ℝ) : ℂ)) * Uᴴ)
        = U * (Matrix.diagonal (fun k => ((t / Real.sqrt ((lam k - E) ^ 2 + t ^ 2) : ℝ) : ℂ)) *
            ((Uᴴ * U) * Matrix.diagonal (fun k => ((t / Real.sqrt ((lam k - E) ^ 2 + t ^ 2) : ℝ) : ℂ)))) * Uᴴ := by
          simp only [Matrix.mul_assoc]
      _ = U * (Matrix.diagonal (fun k => ((t / Real.sqrt ((lam k - E) ^ 2 + t ^ 2) : ℝ) : ℂ)) *
            Matrix.diagonal (fun k => ((t / Real.sqrt ((lam k - E) ^ 2 + t ^ 2) : ℝ) : ℂ))) * Uᴴ := by
          rw [hU'U, Matrix.one_mul]
      _ = U * Matrix.diagonal (fun k => ((t ^ 2 / ((lam k - E) ^ 2 + t ^ 2) : ℝ) : ℂ)) * Uᴴ := by
          congr 2; rw [Matrix.diagonal_mul_diagonal]
          ext i j; by_cases hij : i = j
          · subst hij; simp only [Matrix.diagonal_apply_eq]; norm_cast
            rw [div_mul_div_comm, ← sq, Real.mul_self_sqrt (by positivity)]
          · simp [hij]
  have hR_spec := torusRes3D_eq_spectral L σ ω E ht
  have hRHS : (t : ℂ) • matIm (torusRes3D L σ ω ((E : ℂ) + Complex.I * (t : ℂ))) =
      U * Matrix.diagonal (fun k => ((t ^ 2 / ((lam k - E) ^ 2 + t ^ 2) : ℝ) : ℂ)) * Uᴴ := by
    let D0 : Matrix (Torus3D L) (Torus3D L) ℂ :=
      Matrix.diagonal (fun k => (((lam k - E : ℝ) : ℂ) - Complex.I * (t : ℂ))⁻¹)
    have hR' : torusRes3D L σ ω ((E : ℂ) + Complex.I * (t : ℂ)) = U * D0 * Uᴴ := hR_spec
    rw [hR']
    unfold matIm
    have hsub : U * D0 * Uᴴ - (U * D0 * Uᴴ)ᴴ = U * (D0 - D0ᴴ) * Uᴴ := by
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        ← Matrix.mul_assoc U, ← Matrix.sub_mul, ← Matrix.mul_sub]
    rw [hsub, smul_smul, ← Matrix.smul_mul, ← Matrix.mul_smul]
    congr 2
    ext i j; by_cases hij : i = j
    · subst hij
      simp only [D0, Matrix.smul_apply, Matrix.sub_apply, Matrix.diagonal_apply_eq,
        Matrix.conjTranspose_apply, smul_eq_mul]
      have hdiff : (((lam i - E : ℝ) : ℂ) - Complex.I * (t : ℂ))⁻¹ -
          star ((((lam i - E : ℝ) : ℂ) - Complex.I * (t : ℂ))⁻¹) =
          2 * Complex.I * ((t / ((lam i - E) ^ 2 + t ^ 2) : ℝ) : ℂ) := by
        rw [← inv_sub_I_im (lam i - E) t]
        generalize (((lam i - E : ℝ) : ℂ) - Complex.I * (t : ℂ))⁻¹ = z
        apply Complex.ext <;> simp; ring
      rw [hdiff]
      have h2I : (2 * Complex.I : ℂ) ≠ 0 := by simp [Complex.I_ne_zero]
      have hcalc : (t : ℂ) * (2 * Complex.I)⁻¹ * (2 * Complex.I * ((t / ((lam i - E) ^ 2 + t ^ 2) : ℝ) : ℂ)) =
          (t : ℂ) * ((t / ((lam i - E) ^ 2 + t ^ 2) : ℝ) : ℂ) := by
        field_simp [h2I]
      rw [hcalc]
      norm_cast; ring
    · simp [D0, Matrix.diagonal_apply_ne _ hij]
  rw [hLHS, hRHS]

lemma torusRes3DSqrtD_sq_opNormLe (L : ℕ) [NeZero L] (σ : ℝ) (ω : Config3D) (E : ℝ)
    {t : ℝ} (ht : 0 < t) :
    OpNormLe (torusRes3DSqrtD L σ ω E t * torusRes3DSqrtD L σ ω E t) 1 := by
  let hH := torusHam3D_isHermitian L σ ω
  let U : Matrix (Torus3D L) (Torus3D L) ℂ := hH.eigenvectorUnitary
  let lam := hH.eigenvalues
  have hU_op : OpNormLe U 1 := opNormLe_of_unitary U (Unitary.coe_star_mul_self hH.eigenvectorUnitary)
  have hU'_op : OpNormLe Uᴴ 1 := opNormLe_conjTranspose hU_op
  have hD_op : OpNormLe (Matrix.diagonal (fun k => ((t / Real.sqrt ((lam k - E) ^ 2 + t ^ 2) : ℝ) : ℂ))) 1 :=
    opNormLe_diagonal _ zero_le_one fun k => by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity), div_le_one (by positivity)]
      calc t = Real.sqrt (t ^ 2) := (Real.sqrt_sq ht.le).symm
        _ ≤ Real.sqrt ((lam k - E) ^ 2 + t ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
  have hSD_op : OpNormLe (torusRes3DSqrtD L σ ω E t) 1 := by
    have h1 := opNormLe_mul (opNormLe_mul hU_op hD_op) hU'_op
    rw [one_mul, one_mul] at h1
    exact h1
  have h2 := opNormLe_mul hSD_op hSD_op
  rwa [one_mul] at h2

lemma torusRes3DSqrtD_sq_diag (L : ℕ) [NeZero L] (σ : ℝ) (ω : Config3D) (E : ℝ)
    {t : ℝ} (ht : 0 < t) (i : Torus3D L) :
    ((torusRes3DSqrtD L σ ω E t * torusRes3DSqrtD L σ ω E t) i i).re =
      t * (torusRes3D L σ ω ((E : ℂ) + Complex.I * (t : ℂ)) i i).im := by
  rw [torusRes3DSqrtD_sq L σ ω E ht]
  simp only [Matrix.smul_apply, smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero]
  congr 1
  have h := quadForm_matIm_eq_im_cInner (torusRes3D L σ ω ((E : ℂ) + Complex.I * (t : ℂ)))
    (Pi.single i (1 : ℂ))
  simpa [cInner, Pi.single_apply] using h

/-!
================================================================================
## Section 3: Torus Compressed-Resolvent Trace, Peak-Mass & Omission Absorption

================================================================================
-/

/-- The 6 forward directed steps `e₁, 2e₁, e₁ + e₂, e₁ - e₂, e₁ + e₃, e₁ - e₃` on `Torus3D L`.
-/
def torusDirectedStep (L : ℕ) : Fin 6 → Torus3D L
  | 0 => ![1, 0, 0]
  | 1 => ![2, 0, 0]
  | 2 => ![1, 1, 0]
  | 3 => ![1, -1, 0]
  | 4 => ![1, 0, 1]
  | 5 => ![1, 0, -1]

/-- The `n`-step good set `G_n ⊆ Torus3D L`: sites from which every length-`n` directed path
meets the active set `A`. -/
def torusGoodSet (L : ℕ) [NeZero L] (A : Finset (Torus3D L)) (n : ℕ) : Finset (Torus3D L) :=
  goodSet (torusDirectedStep L) A n

private lemma torusAdj3D_transpose (L : ℕ) : (torusAdj3D L)ᵀ = torusAdj3D L := by
  ext u v
  rw [Matrix.transpose_apply, torusAdj3D, torusAdj3D]
  refine (Fintype.sum_equiv oppStep _ _ fun k => ?_).symm
  have hiff : (u = v - torusStep L (oppStep k)) ↔ (v = u - torusStep L k) := by
    rw [torusStep_oppStep, sub_neg_eq_add]
    exact ⟨fun h => by rw [h]; abel, fun h => by rw [h]; abel⟩
  by_cases h : v = u - torusStep L k
  · rw [ite_eq_left h, ite_eq_left (hiff.mpr h)]
  · rw [ite_eq_right h, ite_eq_right (fun h' => h (hiff.mp h'))]

private lemma torusHam3D_transpose (L : ℕ) (σ : ℝ) (ω : Config3D) :
    (torusHam3D L σ ω)ᵀ = torusHam3D L σ ω := by
  rw [torusHam3D, Matrix.transpose_add, Matrix.transpose_neg, Matrix.transpose_smul,
    torusAdj3D_transpose, torusPot3D, Matrix.diagonal_transpose]

private lemma torus_step_shift_sum (L : ℕ) (φ : Torus3D L → ℂ) (i : Torus3D L) :
    ∑ k : Fin 6, φ (i + torusDirectedStep L 0 - torusStep L k) =
      φ i + (φ (i + torusDirectedStep L 1) + φ (i + torusDirectedStep L 2) +
        φ (i + torusDirectedStep L 3) + φ (i + torusDirectedStep L 4) +
        φ (i + torusDirectedStep L 5)) := by
  have hvec : ∀ (a b c : ZMod L) (x y z : ℤ) (p q r : ZMod L),
      a - (x : ZMod L) = p → b - (y : ZMod L) = q → c - (z : ZMod L) = r →
      i + ![a, b, c] - projTorus L ![x, y, z] = i + ![p, q, r] := by
    intro a b c x y z p q r h1 h2 h3
    funext j; fin_cases j
    · show i 0 + a - (x : ZMod L) = i 0 + p; rw [add_sub_assoc, h1]
    · show i 1 + b - (y : ZMod L) = i 1 + q; rw [add_sub_assoc, h2]
    · show i 2 + c - (z : ZMod L) = i 2 + r; rw [add_sub_assoc, h3]
  have h0 : i + torusDirectedStep L 0 - torusStep L 0 = i := by
    have h := hvec 1 0 0 1 0 0 0 0 0 (by push_cast; ring) (by push_cast; ring) (by push_cast; ring)
    have hz : i + (![0, 0, 0] : Fin 3 → ZMod L) = i := by
      funext j; fin_cases j <;> (show i _ + 0 = i _; exact add_zero _)
    exact h.trans hz
  have h1 : i + torusDirectedStep L 0 - torusStep L 1 = i + torusDirectedStep L 1 :=
    hvec 1 0 0 (-1) 0 0 2 0 0 (by push_cast; ring) (by push_cast; ring) (by push_cast; ring)
  have h2 : i + torusDirectedStep L 0 - torusStep L 2 = i + torusDirectedStep L 3 :=
    hvec 1 0 0 0 1 0 1 (-1) 0 (by push_cast; ring) (by push_cast; ring) (by push_cast; ring)
  have h3 : i + torusDirectedStep L 0 - torusStep L 3 = i + torusDirectedStep L 2 :=
    hvec 1 0 0 0 (-1) 0 1 1 0 (by push_cast; ring) (by push_cast; ring) (by push_cast; ring)
  have h4 : i + torusDirectedStep L 0 - torusStep L 4 = i + torusDirectedStep L 5 :=
    hvec 1 0 0 0 0 1 1 0 (-1) (by push_cast; ring) (by push_cast; ring) (by push_cast; ring)
  have h5 : i + torusDirectedStep L 0 - torusStep L 5 = i + torusDirectedStep L 4 :=
    hvec 1 0 0 0 0 (-1) 1 0 1 (by push_cast; ring) (by push_cast; ring) (by push_cast; ring)
  rw [Fin.sum_univ_six, h0, h1, h2, h3, h4, h5]; ring

private lemma torus_nn_resolvent_col_eq (L : ℕ) [NeZero L] (σ : ℝ) (ω : Config3D) (E : ℝ)
    (d : Torus3D L → ℂ) (U : Matrix (Torus3D L) (Torus3D L) ℂ)
    (hAU : (torusHam3D L σ ω - (E : ℂ) • 1 - Matrix.diagonal d) * U = 1)
    (x i : Torus3D L) :
    let diag : Torus3D L → ℂ := fun j =>
      ((σ * Anderson3D.signVal (ω (torusRep L j)) - E : ℝ) : ℂ) - d j
    U i x = diag (i + torusDirectedStep L 0) * U (i + torusDirectedStep L 0) x -
      (U (i + torusDirectedStep L 1) x + U (i + torusDirectedStep L 2) x +
        U (i + torusDirectedStep L 3) x + U (i + torusDirectedStep L 4) x +
        U (i + torusDirectedStep L 5) x) -
      (if i + torusDirectedStep L 0 = x then (1 : ℂ) else 0) := by
  intro diag
  let y := i + torusDirectedStep L 0
  have hent := congrFun (congrFun hAU y) x
  have hLHS : ((torusHam3D L σ ω - (E : ℂ) • 1 - Matrix.diagonal d) * U) y x =
      -(∑ k : Fin 6, U (y - torusStep L k) x) + diag y * U y x := by
    have hmv : ((torusHam3D L σ ω - (E : ℂ) • 1 - Matrix.diagonal d) * U) y x =
        ((torusHam3D L σ ω - (E : ℂ) • 1 - Matrix.diagonal d) *ᵥ (fun j => U j x)) y := rfl
    rw [hmv, Matrix.sub_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      Pi.sub_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec_diagonal,
      torusHam3D_mulVec]
    dsimp only [diag]; push_cast; ring
  rw [hLHS, Matrix.one_apply, torus_step_shift_sum L (fun j => U j x) i] at hent
  linear_combination -hent

private lemma torus_nn_resolvent_row_eq (L : ℕ) [NeZero L] (σ : ℝ) (ω : Config3D) (E : ℝ)
    (d : Torus3D L → ℂ) (U : Matrix (Torus3D L) (Torus3D L) ℂ)
    (hUA : U * (torusHam3D L σ ω - (E : ℂ) • 1 - Matrix.diagonal d) = 1)
    (a j : Torus3D L) :
    let diag : Torus3D L → ℂ := fun y =>
      ((σ * Anderson3D.signVal (ω (torusRep L y)) - E : ℝ) : ℂ) - d y
    U a j = diag (j + torusDirectedStep L 0) * U a (j + torusDirectedStep L 0) -
      (U a (j + torusDirectedStep L 1) + U a (j + torusDirectedStep L 2) +
        U a (j + torusDirectedStep L 3) + U a (j + torusDirectedStep L 4) +
        U a (j + torusDirectedStep L 5)) -
      (if j + torusDirectedStep L 0 = a then (1 : ℂ) else 0) := by
  have hT : (torusHam3D L σ ω - (E : ℂ) • 1 - Matrix.diagonal d) * Uᵀ = 1 := by
    have h := congrArg Matrix.transpose hUA
    rw [Matrix.transpose_mul, Matrix.transpose_one, Matrix.transpose_sub, Matrix.transpose_sub,
      torusHam3D_transpose, Matrix.transpose_smul, Matrix.transpose_one, Matrix.diagonal_transpose] at h
    exact h
  simpa [Matrix.transpose_apply] using torus_nn_resolvent_col_eq L σ ω E d Uᵀ hT a j

lemma torus_column_satisfiesRecurrence (L : ℕ) [NeZero L] (σ : ℝ) (ω : Config3D) (E : ℝ)
    (A : Finset (Torus3D L)) (d : Torus3D L → ℂ) {C_d : ℝ} (hCd : 0 ≤ C_d)
    (hd_le : ∀ j, ‖d j‖ ≤ C_d) (U : Matrix (Torus3D L) (Torus3D L) ℂ)
    (hAU : (torusHam3D L σ ω - (E : ℂ) • 1 - Matrix.diagonal d) * U = 1)
    (x : Torus3D L) :
    SatisfiesRecurrence (torusDirectedStep L) A (|σ| + |E| + C_d + 5) x (fun i => U i x) := by
  let diag : Torus3D L → ℂ := fun j =>
    ((σ * Anderson3D.signVal (ω (torusRep L j)) - E : ℝ) : ℂ) - d j
  have hdiag : ∀ j, ‖diag j‖ ≤ |σ| + |E| + C_d := fun j => by
    dsimp only [diag]
    have hsign : |Anderson3D.signVal (ω (torusRep L j))| = 1 := by
      unfold Anderson3D.signVal; cases ω (torusRep L j) <;> simp
    have h1 : ‖((σ * Anderson3D.signVal (ω (torusRep L j)) - E : ℝ) : ℂ)‖ ≤ |σ| + |E| := by
      rw [Complex.norm_real, Real.norm_eq_abs]
      calc |σ * Anderson3D.signVal (ω (torusRep L j)) - E|
          ≤ |σ * Anderson3D.signVal (ω (torusRep L j))| + |E| := abs_sub _ _
        _ = |σ| + |E| := by rw [abs_mul, hsign, mul_one]
    exact (norm_sub_le _ _).trans (add_le_add h1 (hd_le j))
  exact satisfiesRecurrence_of_nn_resolvent (torusDirectedStep L) A diag (|σ| + |E| + C_d)
    (by positivity) hdiag x (fun i => U i x) (fun i _ => torus_nn_resolvent_col_eq L σ ω E d U hAU x i)

/-- **Instantiation of `active_column_G_bound_no_symmetry` on `torusHam3D`:**
For every active column `x ∈ A`, `∑_{i ∈ G_n} |U_{ix}|² ≤ C₀^(2n) / t` with no appeal to `Uᵀ = U`. -/
theorem torus_active_column_G_bound (L : ℕ) [NeZero L] (σ : ℝ) (ω : Config3D) (E : ℝ)
    (A : Finset (Torus3D L)) (d : Torus3D L → ℂ) (U : Matrix (Torus3D L) (Torus3D L) ℂ)
    {t c_W C_W C_U : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) (hcW : 0 < c_W) (hCW : 0 ≤ C_W) (hCU : 0 ≤ C_U)
    (hd_norm : ∀ j, ‖d j‖ ≤ C_W * t) (hd_im_nn : ∀ j, 0 ≤ (d j).im)
    (hd_im_A : ∀ j ∈ A, c_W * t ≤ (d j).im)
    (hAU : (torusHam3D L σ ω - (E : ℂ) • 1 - Matrix.diagonal d) * U = 1)
    (hUA : U * (torusHam3D L σ ω - (E : ℂ) • 1 - Matrix.diagonal d) = 1)
    (hU_diag : ∀ j ∈ A, (U j j).im ≤ C_U)
    {n : ℕ} (hn : 1 ≤ n) {x : Torus3D L} (hx : x ∈ A) :
    let M_rec : ℝ := |σ| + |E| + C_W + 5
    let C₀ : ℝ := Real.sqrt ((1 + 12 * M_rec ^ 2) * (C_U / c_W + 2))
    ∑ i ∈ torusGoodSet L A n, ‖U i x‖ ^ 2 ≤ C₀ ^ (2 * n) / t ∧
      Real.sqrt t * Real.sqrt (∑ i ∈ torusGoodSet L A n, ‖U i x‖ ^ 2) ≤ C₀ ^ n := by
  intro M_rec C₀
  have hrec : SatisfiesRecurrence (torusDirectedStep L) A M_rec x (fun i => U i x) :=
    torus_column_satisfiesRecurrence L σ ω E A d hCW
      (fun j => (hd_norm j).trans (by nlinarith)) U hAU x
  have hA_col : ∑ i ∈ A, ‖U i x‖ ^ 2 ≤ (C_U / c_W) / t := by
    have hward := (im_diag_eq_sum_dissipative (torusHam3D_isHermitian L σ ω) E hAU hUA x).1
    have hle : (c_W * t) * ∑ i ∈ A, ‖U i x‖ ^ 2 ≤ C_U := by
      calc (c_W * t) * ∑ i ∈ A, ‖U i x‖ ^ 2
          = ∑ i ∈ A, (c_W * t) * ‖U i x‖ ^ 2 := Finset.mul_sum _ _ _
        _ ≤ ∑ i ∈ A, (d i).im * ‖U i x‖ ^ 2 :=
            Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_right (hd_im_A i hi) (sq_nonneg _)
        _ ≤ ∑ i : Torus3D L, (d i).im * ‖U i x‖ ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ A)
              fun i _ _ => mul_nonneg (hd_im_nn i) (sq_nonneg _)
        _ = (U x x).im := hward.symm
        _ ≤ C_U := hU_diag x hx
    rw [div_div, le_div_iff₀ (mul_pos hcW ht0)]
    linarith
  exact active_column_G_bound_no_symmetry (torusDirectedStep L) A
    (by dsimp only [M_rec]; linarith [abs_nonneg σ, abs_nonneg E])
    (div_nonneg hCU hcW.le) ht0 ht1 x (fun i => U i x) hrec hA_col hn

/-- Full `G_n`-column `ℓ²` bound for EVERY `x ∈ G_n`, proved with linear exponent in `n` via
`max_row_propagation_on_goodSet` and `column_l2_propagation_no_symmetry`. -/
theorem torus_goodSet_column_G_bound (L : ℕ) [NeZero L] (σ : ℝ) (ω : Config3D) (E : ℝ)
    (A : Finset (Torus3D L)) (d : Torus3D L → ℂ) (U : Matrix (Torus3D L) (Torus3D L) ℂ)
    {t c_W C_W C_U : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) (hcW : 0 < c_W) (hCW : 0 ≤ C_W) (hCU : 0 ≤ C_U)
    (hd_norm : ∀ j, ‖d j‖ ≤ C_W * t) (hd_im_nn : ∀ j, 0 ≤ (d j).im)
    (hd_im_A : ∀ j ∈ A, c_W * t ≤ (d j).im)
    (hAU : (torusHam3D L σ ω - (E : ℂ) • 1 - Matrix.diagonal d) * U = 1)
    (hUA : U * (torusHam3D L σ ω - (E : ℂ) • 1 - Matrix.diagonal d) = 1)
    (hU_diag : ∀ j ∈ A, (U j j).im ≤ C_U)
    {n : ℕ} (hn : 1 ≤ n) :
    let M_rec : ℝ := |σ| + |E| + C_W + 5
    let C₁ : ℝ := (M_rec + 1) * (Real.sqrt (C_U / c_W) + 1)
    let C₂ : ℝ := Real.sqrt (1 + 12 * M_rec ^ 2) * (C₁ + 2)
    ∀ x ∈ torusGoodSet L A n, t * ∑ i ∈ torusGoodSet L A n, ‖U i x‖ ^ 2 ≤ C₂ ^ (2 * n) := by
  intro M_rec C₁ C₂ x hx
  have hM_ge1 : 1 ≤ M_rec := by dsimp only [M_rec]; linarith [abs_nonneg σ, abs_nonneg E]
  let diag : Torus3D L → ℂ := fun y =>
    ((σ * Anderson3D.signVal (ω (torusRep L y)) - E : ℝ) : ℂ) - d y
  have hdiag_le : ∀ y, ‖diag y‖ ≤ |σ| + |E| + C_W := fun y => by
    dsimp only [diag]
    have hsign : |Anderson3D.signVal (ω (torusRep L y))| = 1 := by
      unfold Anderson3D.signVal; cases ω (torusRep L y) <;> simp
    have h1 : ‖((σ * Anderson3D.signVal (ω (torusRep L y)) - E : ℝ) : ℂ)‖ ≤ |σ| + |E| := by
      rw [Complex.norm_real, Real.norm_eq_abs]
      calc |σ * Anderson3D.signVal (ω (torusRep L y)) - E|
          ≤ |σ * Anderson3D.signVal (ω (torusRep L y))| + |E| := abs_sub _ _
        _ = |σ| + |E| := by rw [abs_mul, hsign, mul_one]
    exact (norm_sub_le _ _).trans (add_le_add h1 ((hd_norm y).trans (by nlinarith)))
  -- Step 1: Propagate `f j := √(∑_{a ∈ A} |U_{a j}|²)` from `A` to `G_n` via `max_row_propagation_on_goodSet`.
  let vecA : Torus3D L → ({a // a ∈ A} → ℂ) := fun j a => U a.1 j
  let f : Torus3D L → ℝ := fun j => vecNorm (vecA j)
  have hf_A : ∀ j ∈ A, f j ≤ Real.sqrt (C_U / (c_W * t)) := fun j hj => by
    have hward := (im_diag_eq_sum_dissipative (torusHam3D_isHermitian L σ ω) E hAU hUA j).1
    have hle : (c_W * t) * vecNormSq (vecA j) ≤ C_U := by
      have hsum : vecNormSq (vecA j) = ∑ a ∈ A, ‖U a j‖ ^ 2 :=
        Finset.sum_coe_sort A (fun a => ‖U a j‖ ^ 2)
      rw [hsum, Finset.mul_sum]
      calc ∑ a ∈ A, c_W * t * ‖U a j‖ ^ 2
          ≤ ∑ a ∈ A, (d a).im * ‖U a j‖ ^ 2 :=
            Finset.sum_le_sum fun a ha => mul_le_mul_of_nonneg_right (hd_im_A a ha) (sq_nonneg _)
        _ ≤ ∑ a : Torus3D L, (d a).im * ‖U a j‖ ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ A)
              fun a _ _ => mul_nonneg (hd_im_nn a) (sq_nonneg _)
        _ = (U j j).im := hward.symm
        _ ≤ C_U := hU_diag j hj
    exact Real.sqrt_le_sqrt ((le_div_iff₀ (mul_pos hcW ht0)).mpr (by linarith))
  have hf_rec : ∀ j : Torus3D L, j ∉ A →
      f j ≤ M_rec * (Finset.univ.sup' ⟨0, Finset.mem_univ 0⟩ (fun s : Fin 6 => f (j + torusDirectedStep L s))) + 1 := by
    intro j _
    let mx := Finset.univ.sup' ⟨0, Finset.mem_univ 0⟩ (fun s : Fin 6 => f (j + torusDirectedStep L s))
    have hmx : ∀ s : Fin 6, f (j + torusDirectedStep L s) ≤ mx := fun s =>
      Finset.le_sup' (fun s : Fin 6 => f (j + torusDirectedStep L s)) (Finset.mem_univ s)
    let δvec : {a // a ∈ A} → ℂ := fun a => if j + torusDirectedStep L 0 = a.1 then 1 else 0
    have hvec_eq : vecA j =
        (diag (j + torusDirectedStep L 0) • vecA (j + torusDirectedStep L 0) +
          (-(vecA (j + torusDirectedStep L 1) + vecA (j + torusDirectedStep L 2) +
            vecA (j + torusDirectedStep L 3) + vecA (j + torusDirectedStep L 4) +
            vecA (j + torusDirectedStep L 5)))) + (-δvec) := by
      funext a
      have heq := torus_nn_resolvent_row_eq L σ ω E d U hUA a.1 j
      simp only [vecA, δvec, Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
      dsimp only [diag]; linear_combination heq
    have hneg_norm : ∀ v : {a // a ∈ A} → ℂ, vecNorm (-v) = vecNorm v := fun v => by
      simp [vecNorm, vecNormSq]
    have hδ_le : vecNorm δvec ≤ 1 := by
      apply Real.sqrt_le_one.mpr
      unfold vecNormSq
      have hcard : (Finset.univ.filter (fun a : {a // a ∈ A} => j + torusDirectedStep L 0 = a.1)).card ≤ 1 :=
        Finset.card_le_one.mpr fun a₁ ha₁ a₂ ha₂ =>
          Subtype.ext ((Finset.mem_filter.mp ha₁).2.symm.trans (Finset.mem_filter.mp ha₂).2)
      have hsum : ∑ a : {a // a ∈ A}, ‖δvec a‖ ^ 2 =
          ((Finset.univ.filter (fun a : {a // a ∈ A} => j + torusDirectedStep L 0 = a.1)).card : ℝ) := by
        simp only [δvec]
        have hpt : ∀ a : {a // a ∈ A}, ‖(if j + torusDirectedStep L 0 = a.1 then (1 : ℂ) else 0)‖ ^ 2 =
            if j + torusDirectedStep L 0 = a.1 then (1 : ℝ) else 0 := fun a => by
          split_ifs <;> simp
        simp_rw [hpt, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
      rw [hsum]; exact_mod_cast hcard
    have htri : f j ≤ ‖diag (j + torusDirectedStep L 0)‖ * f (j + torusDirectedStep L 0) +
        (f (j + torusDirectedStep L 1) + f (j + torusDirectedStep L 2) +
          f (j + torusDirectedStep L 3) + f (j + torusDirectedStep L 4) +
          f (j + torusDirectedStep L 5)) + vecNorm δvec := by
      dsimp only [f]
      rw [hvec_eq]
      have h1 := vecNorm_add_le
        (diag (j + torusDirectedStep L 0) • vecA (j + torusDirectedStep L 0) +
          (-(vecA (j + torusDirectedStep L 1) + vecA (j + torusDirectedStep L 2) +
            vecA (j + torusDirectedStep L 3) + vecA (j + torusDirectedStep L 4) +
            vecA (j + torusDirectedStep L 5)))) (-δvec)
      have h2 := vecNorm_add_le
        (diag (j + torusDirectedStep L 0) • vecA (j + torusDirectedStep L 0))
        (-(vecA (j + torusDirectedStep L 1) + vecA (j + torusDirectedStep L 2) +
          vecA (j + torusDirectedStep L 3) + vecA (j + torusDirectedStep L 4) +
          vecA (j + torusDirectedStep L 5)))
      have h3 := vecNorm_add_le (vecA (j + torusDirectedStep L 1) + vecA (j + torusDirectedStep L 2) +
        vecA (j + torusDirectedStep L 3) + vecA (j + torusDirectedStep L 4)) (vecA (j + torusDirectedStep L 5))
      have h4 := vecNorm_add_le (vecA (j + torusDirectedStep L 1) + vecA (j + torusDirectedStep L 2) +
        vecA (j + torusDirectedStep L 3)) (vecA (j + torusDirectedStep L 4))
      have h5 := vecNorm_add_le (vecA (j + torusDirectedStep L 1) + vecA (j + torusDirectedStep L 2))
        (vecA (j + torusDirectedStep L 3))
      have h6 := vecNorm_add_le (vecA (j + torusDirectedStep L 1)) (vecA (j + torusDirectedStep L 2))
      rw [hneg_norm] at h1
      rw [hneg_norm, vecNorm_smul] at h2
      linarith
    have hdiag_mul : ‖diag (j + torusDirectedStep L 0)‖ * f (j + torusDirectedStep L 0) ≤
        (|σ| + |E| + C_W) * mx :=
      mul_le_mul (hdiag_le _) (hmx 0) (vecNorm_nonneg _) (by positivity)
    dsimp only [M_rec]
    linarith [hmx 1, hmx 2, hmx 3, hmx 4, hmx 5]
  have hf_G := max_row_propagation_on_goodSet (torusDirectedStep L) A hM_ge1
    (Real.sqrt_nonneg _) f hf_A hf_rec n x hx
  have hA_x : ∑ a ∈ A, ‖U a x‖ ^ 2 ≤ C₁ ^ (2 * n) / t := by
    have hsqt_le : Real.sqrt (C_U / (c_W * t)) + 1 ≤ (Real.sqrt (C_U / c_W) + 1) / Real.sqrt t := by
      have h1 : Real.sqrt (C_U / (c_W * t)) = Real.sqrt (C_U / c_W) / Real.sqrt t := by
        rw [← div_div, Real.sqrt_div (div_nonneg hCU hcW.le)]
      have h2 : (1 : ℝ) ≤ 1 / Real.sqrt t := by
        rw [le_div_iff₀ (Real.sqrt_pos.mpr ht0), one_mul]
        exact Real.sqrt_le_one.mpr ht1
      rw [h1, add_div]; linarith
    have hC1_ge : (M_rec + 1) ^ n * (Real.sqrt (C_U / c_W) + 1) ≤ C₁ ^ n := by
      dsimp only [C₁]; rw [mul_pow]
      exact mul_le_mul_of_nonneg_left
        (by simpa using pow_le_pow_right₀ (by linarith [Real.sqrt_nonneg (C_U / c_W)] :
          (1 : ℝ) ≤ Real.sqrt (C_U / c_W) + 1) hn) (pow_nonneg (by linarith) n)
    have hfx_le : f x ≤ C₁ ^ n / Real.sqrt t := by
      calc f x ≤ (M_rec + 1) ^ n * (Real.sqrt (C_U / (c_W * t)) + 1) := hf_G
        _ ≤ (M_rec + 1) ^ n * ((Real.sqrt (C_U / c_W) + 1) / Real.sqrt t) :=
            mul_le_mul_of_nonneg_left hsqt_le (pow_nonneg (by linarith) n)
        _ = ((M_rec + 1) ^ n * (Real.sqrt (C_U / c_W) + 1)) / Real.sqrt t := by ring
        _ ≤ C₁ ^ n / Real.sqrt t := div_le_div_of_nonneg_right hC1_ge (Real.sqrt_nonneg t)
    have hsum_eq : ∑ a ∈ A, ‖U a x‖ ^ 2 = (f x) ^ 2 := by
      rw [show f x ^ 2 = vecNormSq (vecA x) from vecNorm_sq (vecA x)]
      exact (Finset.sum_coe_sort A (fun a => ‖U a x‖ ^ 2)).symm
    rw [hsum_eq]
    calc (f x) ^ 2 ≤ (C₁ ^ n / Real.sqrt t) ^ 2 :=
          pow_le_pow_left₀ (vecNorm_nonneg _) hfx_le 2
      _ = C₁ ^ (2 * n) / t := by
          rw [div_pow, Real.sq_sqrt ht0.le, ← pow_mul, mul_comm n 2]
  -- Step 2: Propagate column `x` across `G_n` via `column_l2_propagation_no_symmetry`.
  have hrec_x := torus_column_satisfiesRecurrence L σ ω E A d hCW
    (fun j => (hd_norm j).trans (by nlinarith)) U hAU x
  have hcol_G := column_l2_propagation_no_symmetry (torusDirectedStep L) A hM_ge1 x (fun i => U i x) hrec_x n
  have hC1_ge1 : 1 ≤ C₁ := by
    have : 2 ≤ M_rec + 1 := by linarith
    have : 1 ≤ Real.sqrt (C_U / c_W) + 1 := by linarith [Real.sqrt_nonneg (C_U / c_W)]
    dsimp only [C₁]; nlinarith
  have hC1_sq_le : C₁ ^ (2 * n) + 2 ≤ (C₁ + 2) ^ (2 * n) := by
    have hgen : ∀ m : ℕ, 1 ≤ m → ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a ^ m + b ^ m ≤ (a + b) ^ m := by
      intro m hm a b ha hb
      induction m, hm using Nat.le_induction with
      | base => simp
      | succ k _ ih =>
        rw [pow_succ, pow_succ, pow_succ]
        nlinarith [pow_nonneg ha k, pow_nonneg hb k]
    have h1 : C₁ ^ (2 * n) + 2 ^ (2 * n) ≤ (C₁ + 2) ^ (2 * n) :=
      hgen (2 * n) (by omega) C₁ 2 (by linarith) (by norm_num)
    have h2 : (2 : ℝ) ≤ 2 ^ (2 * n) := by
      simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega : 1 ≤ 2 * n)
    linarith
  have hC2_pow : C₂ ^ (2 * n) = (1 + 12 * M_rec ^ 2) ^ n * (C₁ + 2) ^ (2 * n) := by
    dsimp only [C₂]
    rw [mul_pow, pow_mul, Real.sq_sqrt (by positivity)]
  rw [hC2_pow]
  have hmul_t : t * ((∑ a ∈ A, ‖U a x‖ ^ 2) + 2) ≤ C₁ ^ (2 * n) + 2 := by
    have h1 := mul_le_mul_of_nonneg_left hA_x ht0.le
    rw [mul_div_cancel₀ _ ht0.ne'] at h1
    nlinarith
  calc t * ∑ i ∈ torusGoodSet L A n, ‖U i x‖ ^ 2
      ≤ t * ((1 + 12 * M_rec ^ 2) ^ n * ((∑ a ∈ A, ‖U a x‖ ^ 2) + 2)) :=
        mul_le_mul_of_nonneg_left hcol_G ht0.le
    _ = (1 + 12 * M_rec ^ 2) ^ n * (t * ((∑ a ∈ A, ‖U a x‖ ^ 2) + 2)) := by ring
    _ ≤ (1 + 12 * M_rec ^ 2) ^ n * (C₁ + 2) ^ (2 * n) :=
        mul_le_mul_of_nonneg_left (hmul_t.trans hC1_sq_le) (pow_nonneg (by positivity) n)

/-- **Unconditional Existence & `G_n`-Column Bound for Compressed Resolvent `Z = (H_L - E - i t P_G)⁻¹`:**
Proved with no extra hypotheses from the existence of `U = (H_L - E - W)⁻¹`. -/
theorem torus_exists_compressed_resolvent_Z (L : ℕ) [NeZero L] (σ : ℝ) (ω : Config3D) (E : ℝ)
    (A : Finset (Torus3D L)) (d : Torus3D L → ℂ) (U : Matrix (Torus3D L) (Torus3D L) ℂ)
    {t c_W C_W C_U : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) (hcW : 0 < c_W) (hCW : 0 ≤ C_W) (hCU : 0 ≤ C_U)
    (hd_supp : ∀ j, j ∉ A → d j = 0)
    (hd_norm : ∀ j, ‖d j‖ ≤ C_W * t) (hd_im_nn : ∀ j, 0 ≤ (d j).im)
    (hd_im_A : ∀ j ∈ A, c_W * t ≤ (d j).im)
    (hAU : (torusHam3D L σ ω - (E : ℂ) • 1 - Matrix.diagonal d) * U = 1)
    (hUA : U * (torusHam3D L σ ω - (E : ℂ) • 1 - Matrix.diagonal d) = 1)
    (hU_diag : ∀ j ∈ A, (U j j).im ≤ C_U)
    {n : ℕ} (hn : 1 ≤ n) :
    let G := torusGoodSet L A n
    let M_rec : ℝ := |σ| + |E| + C_W + 5
    let C₁ : ℝ := (M_rec + 1) * (Real.sqrt (C_U / c_W) + 1)
    let C₂ : ℝ := Real.sqrt (1 + 12 * M_rec ^ 2) * (C₁ + 2)
    let C₃ : ℝ := (2 + C_W) * C₂
    ∃ Z : Matrix (Torus3D L) (Torus3D L) ℂ,
      (torusHam3D L σ ω - (E : ℂ) • 1 - Matrix.diagonal (fun i => if i ∈ G then Complex.I * (t : ℂ) else 0)) * Z = 1 ∧
      Z * (torusHam3D L σ ω - (E : ℂ) • 1 - Matrix.diagonal (fun i => if i ∈ G then Complex.I * (t : ℂ) else 0)) = 1 ∧
      ∀ x ∈ G, t * ∑ g ∈ G, ‖Z g x‖ ^ 2 ≤ C₃ ^ (2 * n) := by
  intro G M_rec C₁ C₂ C₃
  let dZ : Torus3D L → ℂ := fun i => if i ∈ G then Complex.I * (t : ℂ) else 0
  let AZ : Matrix (Torus3D L) (Torus3D L) ℂ := torusHam3D L σ ω - (E : ℂ) • 1 - Matrix.diagonal dZ
  have hAG_sub : A ⊆ G := subset_goodSet (torusDirectedStep L) A n
  -- Step 1: AZ is injective, hence invertible on finite-dimensional `Torus3D L → ℂ`.
  have hAZ_inj : Function.Injective (Matrix.mulVecLin AZ) := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    have hH_im : (cInner v ((torusHam3D L σ ω - (E : ℂ) • 1) *ᵥ v)).im = 0 := by
      have hconj : star (cInner v ((torusHam3D L σ ω - (E : ℂ) • 1) *ᵥ v)) =
          cInner v ((torusHam3D L σ ω - (E : ℂ) • 1) *ᵥ v) := by
        rw [cInner_conj_symm, cInner_mulVec_left, Matrix.conjTranspose_sub,
          (torusHam3D_isHermitian L σ ω).eq, Matrix.conjTranspose_smul, Matrix.conjTranspose_one]
        simp
      exact Complex.conj_eq_iff_im.mp hconj
    have hquad0 : (cInner v (AZ *ᵥ v)).im = 0 := by
      change (cInner v ((Matrix.mulVecLin AZ v))).im = 0; rw [hv]; simp [cInner]
    have hquad_dZ : (cInner v ((Matrix.diagonal dZ) *ᵥ v)).im = t * ∑ g ∈ G, ‖v g‖ ^ 2 := by
      unfold cInner
      rw [Complex.im_sum, Finset.mul_sum, ← Finset.sum_subset (Finset.subset_univ G)]
      · refine Finset.sum_congr rfl fun g hg => ?_
        simp only [Matrix.mulVec_diagonal, dZ, hg, ↓reduceIte]
        have h1 : star (v g) * (Complex.I * (t : ℂ) * v g) = Complex.I * ((t * ‖v g‖ ^ 2 : ℝ) : ℂ) := by
          calc star (v g) * (Complex.I * (t : ℂ) * v g)
              = Complex.I * (t : ℂ) * (star (v g) * v g) := by ring
            _ = Complex.I * ((t * ‖v g‖ ^ 2 : ℝ) : ℂ) := by
              rw [Complex.star_def, Complex.conj_mul']; push_cast; ring
        rw [h1, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]; ring
      · intro i _ hi; simp [Matrix.mulVec_diagonal, dZ, hi]
    have hsplit : (cInner v (AZ *ᵥ v)).im =
        (cInner v ((torusHam3D L σ ω - (E : ℂ) • 1) *ᵥ v)).im - (cInner v ((Matrix.diagonal dZ) *ᵥ v)).im := by
      simp only [AZ, Matrix.sub_mulVec, cInner_sub_right, Complex.sub_im]
    rw [hH_im, hquad_dZ, zero_sub] at hsplit
    have hsum0 : ∑ g ∈ G, ‖v g‖ ^ 2 = 0 := by
      have hmul0 : t * ∑ g ∈ G, ‖v g‖ ^ 2 = 0 := by linarith
      exact (mul_eq_zero.mp hmul0).resolve_left ht0.ne'
    have hv_G : ∀ g ∈ G, v g = 0 := fun g hg =>
      norm_eq_zero.mp (sq_eq_zero_iff.mp
        ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).mp hsum0 g hg))
    have hd_v : (Matrix.diagonal d) *ᵥ v = 0 := by
      funext i; change (Matrix.diagonal d *ᵥ v) i = 0; rw [Matrix.mulVec_diagonal]
      by_cases hi : i ∈ A
      · rw [hv_G i (hAG_sub hi), mul_zero]
      · rw [hd_supp i hi, zero_mul]
    have hdZ_v : (Matrix.diagonal dZ) *ᵥ v = 0 := by
      funext i; change (Matrix.diagonal dZ *ᵥ v) i = 0; rw [Matrix.mulVec_diagonal]
      by_cases hi : i ∈ G
      · rw [hv_G i hi, mul_zero]
      · simp [dZ, hi]
    have hAU_v : (torusHam3D L σ ω - (E : ℂ) • 1 - Matrix.diagonal d) *ᵥ v = 0 := by
      rw [Matrix.sub_mulVec, hd_v, sub_zero]
      have hv0 : AZ *ᵥ v = 0 := hv
      rw [show AZ = torusHam3D L σ ω - (E : ℂ) • 1 - Matrix.diagonal dZ from rfl,
        Matrix.sub_mulVec, hdZ_v, sub_zero] at hv0
      exact hv0
    calc v = (1 : Matrix (Torus3D L) (Torus3D L) ℂ) *ᵥ v := (Matrix.one_mulVec v).symm
      _ = (U * (torusHam3D L σ ω - (E : ℂ) • 1 - Matrix.diagonal d)) *ᵥ v := by rw [hUA]
      _ = U *ᵥ ((torusHam3D L σ ω - (E : ℂ) • 1 - Matrix.diagonal d) *ᵥ v) :=
          (Matrix.mulVec_mulVec _ _ _).symm
      _ = 0 := by rw [hAU_v, Matrix.mulVec_zero]
  let e : (Torus3D L → ℂ) ≃ₗ[ℂ] (Torus3D L → ℂ) :=
    LinearEquiv.ofBijective _ ⟨hAZ_inj, LinearMap.injective_iff_surjective.mp hAZ_inj⟩
  let Z : Matrix (Torus3D L) (Torus3D L) ℂ := LinearMap.toMatrix' e.symm.toLinearMap
  have hZA : Z * AZ = 1 := by
    ext u v
    have h1 : ((Z * AZ) *ᵥ Pi.single v (1 : ℂ)) u = ((1 : Matrix _ _ ℂ) *ᵥ Pi.single v (1 : ℂ)) u := by
      rw [← Matrix.mulVec_mulVec]
      change (Matrix.toLin' Z (Matrix.mulVecLin AZ (Pi.single v (1 : ℂ)))) u = _
      rw [Matrix.toLin'_toMatrix']
      change e.symm (e (Pi.single v (1 : ℂ))) u = _
      rw [e.symm_apply_apply, Matrix.one_mulVec]
    simpa [Matrix.mulVec_single_one] using h1
  have hAZ_unit : IsUnit AZ.det := Matrix.isUnit_det_of_left_inverse hZA
  have hAZ_mul : AZ * Z = 1 := by
    have hZeq : Z = AZ⁻¹ := Matrix.inv_eq_left_inv hZA |>.symm
    rw [hZeq]; exact Matrix.mul_nonsing_inv AZ hAZ_unit
  refine ⟨Z, hAZ_mul, hZA, fun x hx => ?_⟩
  -- Step 2: Resolvent identity `Z - U = Z * diag(dZ - d) * U` and dissipative bound `‖Z_{GG}‖ ≤ t⁻¹`.
  have hZU : Z - U = Z * Matrix.diagonal (fun j => dZ j - d j) * U := by
    have hdiff : (torusHam3D L σ ω - (E : ℂ) • 1 - Matrix.diagonal d) - AZ =
        Matrix.diagonal (fun j => dZ j - d j) := by
      ext i j; by_cases hij : i = j
      · subst hij; simp [AZ]
      · simp [AZ, hij]
    calc Z - U = Z * ((torusHam3D L σ ω - (E : ℂ) • 1 - Matrix.diagonal d) * U) - (Z * AZ) * U := by
          rw [hAU, hZA, Matrix.mul_one, Matrix.one_mul]
      _ = Z * ((torusHam3D L σ ω - (E : ℂ) • 1 - Matrix.diagonal d) - AZ) * U := by
          simp only [Matrix.mul_assoc, Matrix.mul_sub, Matrix.sub_mul]
      _ = Z * Matrix.diagonal (fun j => dZ j - d j) * U := by rw [hdiff]
  have hZGG_op : OpNormLe (submat Z G G) t⁻¹ := by
    simpa [Real.sqrt_mul_self ht0.le] using opNormLe_submat_of_dissipative
      (torusHam3D_isHermitian L σ ω) E
      (fun j => by by_cases hj : j ∈ G <;> simp [dZ, hj, ht0.le])
      hAZ_mul hZA G G ht0 ht0 (fun j hj => by simp [dZ, hj]) (fun j hj => by simp [dZ, hj])
  let uG : {g // g ∈ G} → ℂ := fun g => U g.1 x
  let zG : {g // g ∈ G} → ℂ := fun g => Z g.1 x
  let ΔG : Matrix {g // g ∈ G} {g // g ∈ G} ℂ := Matrix.diagonal (fun g => dZ g.1 - d g.1)
  have hΔG_op : OpNormLe ΔG ((1 + C_W) * t) :=
    opNormLe_diagonal _ (mul_nonneg (by linarith) ht0.le) fun g => by
      have h1 : ‖dZ g.1‖ = t := by simp [dZ, g.2, abs_of_pos ht0]
      have h2 := hd_norm g.1
      linarith [norm_sub_le (dZ g.1) (d g.1)]
  have hzG_eq : zG = uG + (submat Z G G * ΔG) *ᵥ uG := by
    funext g
    have hent := congrFun (congrFun hZU g.1) x
    simp only [Matrix.sub_apply] at hent
    have hRHS : (Z * Matrix.diagonal (fun j => dZ j - d j) * U) g.1 x = ((submat Z G G * ΔG) *ᵥ uG) g := by
      change ∑ j : Torus3D L, (Z * Matrix.diagonal (fun j => dZ j - d j)) g.1 j * U j x =
        ∑ j : {a // a ∈ G}, (submat Z G G * ΔG) g j * U j.1 x
      rw [← Finset.sum_subset (Finset.subset_univ G)]
      · rw [← Finset.sum_coe_sort G (fun j => (Z * Matrix.diagonal (fun j => dZ j - d j)) g.1 j * U j x)]
        exact Finset.sum_congr rfl fun j _ => by simp [ΔG, submat, Matrix.mul_diagonal]
      · intro j _ hjG
        have hjA : j ∉ A := fun h => hjG (hAG_sub h)
        simp [Matrix.mul_diagonal, dZ, hjG, hd_supp j hjA]
    rw [hRHS] at hent
    dsimp only [zG, uG]; simp only [Pi.add_apply]; linear_combination hent
  have hprod_op : OpNormLe (submat Z G G * ΔG) (1 + C_W) := by
    have hmul := opNormLe_mul hZGG_op hΔG_op
    rwa [show t⁻¹ * ((1 + C_W) * t) = 1 + C_W by field_simp [ht0.ne']] at hmul
  have hzG_norm : vecNorm zG ≤ (2 + C_W) * vecNorm uG := by
    rw [hzG_eq]
    have htri := vecNorm_add_le uG ((submat Z G G * ΔG) *ᵥ uG)
    have hstep := hprod_op.2 uG
    linarith
  have hU_bound := torus_goodSet_column_G_bound L σ ω E A d U ht0 ht1 hcW hCW hCU
    hd_norm hd_im_nn hd_im_A hAU hUA hU_diag hn x hx
  have hzG_sq : ∑ g ∈ G, ‖Z g x‖ ^ 2 = vecNorm zG ^ 2 := by
    rw [vecNorm_sq]; exact (Finset.sum_coe_sort G (fun g => ‖Z g x‖ ^ 2)).symm
  have huG_sq : ∑ g ∈ G, ‖U g x‖ ^ 2 = vecNorm uG ^ 2 := by
    rw [vecNorm_sq]; exact (Finset.sum_coe_sort G (fun g => ‖U g x‖ ^ 2)).symm
  have h2CW_pow : (2 + C_W) ^ 2 ≤ (2 + C_W) ^ (2 * n) :=
    pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ 2 + C_W) (by omega)
  rw [hzG_sq]
  calc t * vecNorm zG ^ 2
      ≤ t * ((2 + C_W) * vecNorm uG) ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (vecNorm_nonneg _) hzG_norm 2) ht0.le
    _ = (2 + C_W) ^ 2 * (t * ∑ g ∈ G, ‖U g x‖ ^ 2) := by rw [huG_sq]; ring
    _ ≤ (2 + C_W) ^ (2 * n) * C₂ ^ (2 * n) :=
        mul_le_mul h2CW_pow hU_bound (mul_nonneg ht0.le (Finset.sum_nonneg fun _ _ => sq_nonneg _))
          (pow_nonneg (by linarith) _)
    _ = C₃ ^ (2 * n) := by dsimp only [C₃]; rw [← mul_pow]

/-- Explicit peak-mass base constant `K_torus` satisfying `2 * C₃^(2n) ≤ K^n / 2` for `n ≥ 1`. -/
def torusPeakBase (σ E C_W c_W C_U : ℝ) : ℝ :=
  let M_rec : ℝ := |σ| + |E| + C_W + 5
  let C₁ : ℝ := (M_rec + 1) * (Real.sqrt (C_U / c_W) + 1)
  let C₂ : ℝ := Real.sqrt (1 + 12 * M_rec ^ 2) * (C₁ + 2)
  let C₃ : ℝ := (2 + C_W) * C₂
  4 * C₃ ^ 2 + 2

lemma torusPeakBase_gt_one (σ E C_W c_W C_U : ℝ) : 1 < torusPeakBase σ E C_W c_W C_U := by
  unfold torusPeakBase
  nlinarith [sq_nonneg ((2 + C_W) * (Real.sqrt (1 + 12 * (|σ| + |E| + C_W + 5) ^ 2) *
      ((|σ| + |E| + C_W + 5 + 1) * (Real.sqrt (C_U / c_W) + 1) + 2)))]

/-- **Instantiation of `compressed_resolvent_peak_mass` on `torusHam3D` & `torusRes3D`:**
No extra hypotheses, unconditional deterministic peak-mass inequality
with explicit constant `C₀ = 128` and base `K = torusPeakBase σ E C_W c_W C_U`. -/
theorem torus_compressed_resolvent_peak_mass (L : ℕ) [NeZero L] (σ : ℝ) (ω : Config3D) (E : ℝ)
    (A : Finset (Torus3D L)) (d : Torus3D L → ℂ) (U : Matrix (Torus3D L) (Torus3D L) ℂ)
    {t c_W C_W C_U M : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) (hcW : 0 < c_W) (hCW : 0 ≤ C_W) (hCU : 0 ≤ C_U)
    (hd_supp : ∀ j, j ∉ A → d j = 0)
    (hd_norm : ∀ j, ‖d j‖ ≤ C_W * t) (hd_im_nn : ∀ j, 0 ≤ (d j).im)
    (hd_im_A : ∀ j ∈ A, c_W * t ≤ (d j).im)
    (hAU : (torusHam3D L σ ω - (E : ℂ) • 1 - Matrix.diagonal d) * U = 1)
    (hUA : U * (torusHam3D L σ ω - (E : ℂ) • 1 - Matrix.diagonal d) = 1)
    (hU_diag : ∀ j ∈ A, (U j j).im ≤ C_U)
    {n : ℕ} (hn : 1 ≤ n) (hMK : torusPeakBase σ E C_W c_W C_U ^ n ≤ M) :
    let G := torusGoodSet L A n
    let B := Gᶜ
    let R := torusRes3D L σ ω ((E : ℂ) + Complex.I * (t : ℂ))
    let q : Torus3D L → ℝ := fun i => (R i i).im
    let F : Finset (Torus3D L) := Finset.univ.filter (fun i => M < q i)
    let hM_B := (sandwich_projMat_psd (torusRes3DSqrtD_isHermitian L σ ω E t) B).isHermitian
    ∑ i ∈ F, q i ≤ 128 * (∑ i ∈ B ∩ F, q i + t * hsNormSq (submat R B F) +
        t⁻¹ * (eigCount (1 / 4 : ℝ) hM_B : ℝ)) ∧
      128 * (∑ i ∈ B ∩ F, q i + t * hsNormSq (submat R B F) +
        t⁻¹ * (eigCount (1 / 4 : ℝ) hM_B : ℝ)) ≤ 6 * 128 * ∑ b ∈ B, q b := by
  intro G B R q F hM_B
  obtain ⟨Z, hZ1, hZ2, hZ_col⟩ := torus_exists_compressed_resolvent_Z L σ ω E A d U
    ht0 ht1 hcW hCW hCU hd_supp hd_norm hd_im_nn hd_im_A hAU hUA hU_diag hn
  let M_rec : ℝ := |σ| + |E| + C_W + 5
  let C₁ : ℝ := (M_rec + 1) * (Real.sqrt (C_U / c_W) + 1)
  let C₂ : ℝ := Real.sqrt (1 + 12 * M_rec ^ 2) * (C₁ + 2)
  let C₃ : ℝ := (2 + C_W) * C₂
  have hK_cond : 2 * C₃ ^ (2 * n) ≤ torusPeakBase σ E C_W c_W C_U ^ n / 2 := by
    have h4 : 4 * C₃ ^ 2 ≤ torusPeakBase σ E C_W c_W C_U := by
      unfold torusPeakBase; dsimp only [C₃, C₂, C₁, M_rec]; linarith
    have hpow4 : (4 : ℝ) ≤ 4 ^ n := by simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 4) hn
    have hstep : 4 * C₃ ^ (2 * n) ≤ (4 * C₃ ^ 2) ^ n := by
      calc 4 * C₃ ^ (2 * n) = 4 * (C₃ ^ 2) ^ n := by rw [pow_mul]
        _ ≤ 4 ^ n * (C₃ ^ 2) ^ n := mul_le_mul_of_nonneg_right hpow4 (pow_nonneg (sq_nonneg C₃) n)
        _ = (4 * C₃ ^ 2) ^ n := (mul_pow 4 (C₃ ^ 2) n).symm
    have hstep2 : (4 * C₃ ^ 2) ^ n ≤ torusPeakBase σ E C_W c_W C_U ^ n :=
      pow_le_pow_left₀ (by positivity) h4 n
    linarith
  exact compressed_resolvent_peak_mass (torusHam3D_isHermitian L σ ω) E G ht0 hMK hK_cond
    (torusRes3D_left_inv_diag L σ ω E ht0) (torusRes3D_right_inv_diag L σ ω E ht0)
    hZ1 hZ2 hZ_col (torusRes3DSqrtD_isHermitian L σ ω E t) (torusRes3DSqrtD_sq L σ ω E ht0)

/-- **Instantiation of `independent_omission_absorption` on `torusHam3D` & `torusRes3D`:**
Supports both successful realizations (with endpoint `A, d, U`)
and failed realizations (where `Y = Finset.univ`), with explicit constants `3584` and `147456`. -/
theorem torus_independent_omission_absorption {Aux : Type*} [Fintype Aux]
    (L : ℕ) [NeZero L] (σ : ℝ) (ω : Config3D) (E : ℝ)
    {t c_W C_W C_U M p : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1)
    (hcW : 0 < c_W) (hCW : 0 ≤ C_W) (hCU : 0 ≤ C_U) (hM_nn : 0 ≤ M)
    (hp0 : 0 ≤ p) (hp_small : p ≤ 1 / 3584)
    (w : Aux → ℝ) (hw_nn : ∀ a, 0 ≤ w a) (hw_sum : ∑ a : Aux, w a = 1)
    {n : ℕ} (hn : 1 ≤ n) (hMK : torusPeakBase σ E C_W c_W C_U ^ n ≤ M)
    (V Y : Aux → Finset (Torus3D L))
    (hV_prob : ∀ i, ∑ a : Aux, w a * (if i ∈ V a then (1 : ℝ) else 0) ≤ p)
    (Near : Torus3D L → Torus3D L → Prop) [DecidableRel Near] (Vol : ℕ)
    (hVol : ∀ i : Torus3D L, (Finset.univ.filter (Near i)).card ≤ Vol)
    (hPairIndep : ∀ i j : Torus3D L, ¬ Near i j →
      let μ := fun k => ∑ a : Aux, w a * (if k ∈ V a then (1 : ℝ) else 0)
      ∑ a : Aux, w a * ((if i ∈ V a then (1 : ℝ) else 0) - μ i) *
        ((if j ∈ V a then (1 : ℝ) else 0) - μ j) = 0)
    (hRealize : ∀ a : Aux,
      (Y a = Finset.univ) ∨
      ∃ (A : Finset (Torus3D L)) (d : Torus3D L → ℂ) (U : Matrix (Torus3D L) (Torus3D L) ℂ),
        (torusGoodSet L A n)ᶜ ⊆ V a ∪ Y a ∧
        (∀ j, j ∉ A → d j = 0) ∧ (∀ j, ‖d j‖ ≤ C_W * t) ∧
        (∀ j, 0 ≤ (d j).im) ∧ (∀ j ∈ A, c_W * t ≤ (d j).im) ∧
        (torusHam3D L σ ω - (E : ℂ) • 1 - Matrix.diagonal d) * U = 1 ∧
        U * (torusHam3D L σ ω - (E : ℂ) • 1 - Matrix.diagonal d) = 1 ∧
        (∀ j ∈ A, (U j j).im ≤ C_U)) :
    let R := torusRes3D L σ ω ((E : ℂ) + Complex.I * (t : ℂ))
    let q : Torus3D L → ℝ := fun i => (R i i).im
    let F : Finset (Torus3D L) := Finset.univ.filter (fun i => M < q i)
    ∑ i ∈ F, q i ≤ 3584 * (∑ a : Aux, w a * ∑ i ∈ Y a, q i) +
      147456 * (Vol : ℝ) * t * M * ∑ i : Torus3D L, q i := by
  classical
  intro R q F
  let S_D := torusRes3DSqrtD L σ ω E t
  have hSD_herm := torusRes3DSqrtD_isHermitian L σ ω E t
  have hR1 := torusRes3D_left_inv_diag L σ ω E ht0
  have hR2 := torusRes3D_right_inv_diag L σ ω E ht0
  have hq_col : ∀ i, q i = t * ∑ j : Torus3D L, ‖R j i‖ ^ 2 := fun i => by
    have h := (im_diag_eq_sum_dissipative (torusHam3D_isHermitian L σ ω) E hR1 hR2 i).1
    simp only [Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, one_mul, zero_add] at h
    rwa [← Finset.mul_sum] at h
  have hq_row : ∀ i, q i = t * ∑ j : Torus3D L, ‖R i j‖ ^ 2 := fun i => by
    have h := (im_diag_eq_sum_dissipative (torusHam3D_isHermitian L σ ω) E hR1 hR2 i).2
    simp only [Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, one_mul, zero_add] at h
    rwa [← Finset.mul_sum] at h
  have hq_nn : ∀ i, 0 ≤ q i := fun i => torusRes3D_diag_im_nonneg L σ ω (by simp [ht0]) i
  -- Choose B a = (torusGoodSet L A n)ᶜ on successful realizations and Finset.univ on failed ones.
  let hasGood : Aux → Prop := fun a =>
    ∃ (A : Finset (Torus3D L)) (d : Torus3D L → ℂ) (U : Matrix (Torus3D L) (Torus3D L) ℂ),
      (torusGoodSet L A n)ᶜ ⊆ V a ∪ Y a ∧
      (∀ j, j ∉ A → d j = 0) ∧ (∀ j, ‖d j‖ ≤ C_W * t) ∧
      (∀ j, 0 ≤ (d j).im) ∧ (∀ j ∈ A, c_W * t ≤ (d j).im) ∧
      (torusHam3D L σ ω - (E : ℂ) • 1 - Matrix.diagonal d) * U = 1 ∧
      U * (torusHam3D L σ ω - (E : ℂ) • 1 - Matrix.diagonal d) = 1 ∧
      (∀ j ∈ A, (U j j).im ≤ C_U)
  let B : Aux → Finset (Torus3D L) := fun a =>
    if h : hasGood a then (torusGoodSet L h.choose n)ᶜ else Finset.univ
  have hBVY : ∀ a : Aux, B a ⊆ V a ∪ Y a := fun a => by
    dsimp only [B]
    by_cases h : hasGood a
    · rw [dite_eq_left h]; exact h.choose_spec.choose_spec.choose_spec.1
    · rw [dite_eq_right h]
      have hfail : Y a = Finset.univ := (hRealize a).resolve_right h
      rw [hfail]; exact Finset.subset_union_right
  have hPeak : ∀ a : Aux,
      let hMB := (sandwich_projMat_psd hSD_herm (B a)).isHermitian
      ∑ i ∈ F, q i ≤ (128 : ℝ) * (∑ i ∈ B a ∩ F, q i + t * hsNormSq (submat R (B a) F) +
        t⁻¹ * (eigCount (1 / 4 : ℝ) hMB : ℝ)) := fun a => by
    intro hMB
    by_cases h : hasGood a
    · have hBeq : (torusGoodSet L h.choose n)ᶜ = B a := by dsimp only [B]; rw [dite_eq_left h]
      rcases h.choose_spec.choose_spec.choose_spec with
        ⟨_, hd_supp, hd_norm, hd_im_nn, hd_im_A, hAU, hUA, hU_diag⟩
      have hp := (torus_compressed_resolvent_peak_mass L σ ω E h.choose h.choose_spec.choose
        h.choose_spec.choose_spec.choose ht0 ht1 hcW hCW hCU hd_supp hd_norm hd_im_nn hd_im_A
        hAU hUA hU_diag hn hMK).1
      have htrans : ∀ (B₁ B₂ : Finset (Torus3D L)), B₁ = B₂ →
          (let hM₁ := (sandwich_projMat_psd hSD_herm B₁).isHermitian
           ∑ i ∈ F, q i ≤ (128 : ℝ) * (∑ i ∈ B₁ ∩ F, q i + t * hsNormSq (submat R B₁ F) +
             t⁻¹ * (eigCount (1 / 4 : ℝ) hM₁ : ℝ))) →
          (let hM₂ := (sandwich_projMat_psd hSD_herm B₂).isHermitian
           ∑ i ∈ F, q i ≤ (128 : ℝ) * (∑ i ∈ B₂ ∩ F, q i + t * hsNormSq (submat R B₂ F) +
             t⁻¹ * (eigCount (1 / 4 : ℝ) hM₂ : ℝ))) := by
        rintro B₁ _ rfl h'; exact h'
      exact htrans _ _ hBeq hp
    · have hBeq : B a = Finset.univ := dite_eq_right h
      have hsum_nn : 0 ≤ ∑ i ∈ F, q i := Finset.sum_nonneg fun i _ => hq_nn i
      have h1 : 0 ≤ t * hsNormSq (submat R (B a) F) := mul_nonneg ht0.le (hsNormSq_nonneg _)
      have h2 : 0 ≤ t⁻¹ * (eigCount (1 / 4 : ℝ) hMB : ℝ) :=
        mul_nonneg (inv_nonneg.mpr ht0.le) (Nat.cast_nonneg _)
      have hBF : B a ∩ F = F := by rw [hBeq, Finset.univ_inter]
      rw [hBF]; linarith
  have habs := (independent_omission_absorption w hw_nn hw_sum R S_D q ht0 hM_nn hp0
    (by norm_num : (0 : ℝ) < 128) (by linarith) (by linarith) hq_nn hq_col hq_row hSD_herm
    (torusRes3DSqrtD_sq_opNormLe L σ ω E ht0) (torusRes3DSqrtD_sq_diag L σ ω E ht0)
    B V Y hBVY hV_prob Near Vol hVol hPairIndep hPeak).2
  linarith

/-- Uniform peak base on a bounded energy interval `Ioo u v`: dominates `torusPeakBase σ E C_W c_W C_U`
for all `E ∈ Ioo u v`. -/
def torusPeakBaseInterval (σ u v C_W c_W C_U : ℝ) : ℝ :=
  torusPeakBase σ (max |u| |v|) C_W c_W C_U

lemma torusPeakBaseInterval_gt_one (σ u v C_W c_W C_U : ℝ) :
    1 < torusPeakBaseInterval σ u v C_W c_W C_U :=
  torusPeakBase_gt_one σ (max |u| |v|) C_W c_W C_U

lemma torusPeakBase_le_interval {σ u v E C_W c_W C_U : ℝ}
    (hCW : 0 ≤ C_W) (hE : E ∈ Set.Ioo u v) :
    torusPeakBase σ E C_W c_W C_U ≤ torusPeakBaseInterval σ u v C_W c_W C_U := by
  have hE_abs : |E| ≤ max |u| |v| := abs_le.mpr ⟨by
    have h1 : -|u| ≤ u := neg_abs_le u
    have h2 : |u| ≤ max |u| |v| := le_max_left _ _
    linarith [hE.1], by
    have h1 : v ≤ |v| := le_abs_self v
    have h2 : |v| ≤ max |u| |v| := le_max_right _ _
    linarith [hE.2]⟩
  have habs_max : |(max |u| |v|)| = max |u| |v| :=
    abs_of_nonneg (le_trans (abs_nonneg u) (le_max_left _ _))
  unfold torusPeakBaseInterval torusPeakBase
  rw [habs_max]
  have hM : |σ| + |E| + C_W + 5 ≤ |σ| + max |u| |v| + C_W + 5 := by linarith
  have hM_nn : 0 ≤ |σ| + |E| + C_W + 5 := by positivity
  have hsq : 1 + 12 * (|σ| + |E| + C_W + 5) ^ 2 ≤ 1 + 12 * (|σ| + max |u| |v| + C_W + 5) ^ 2 := by
    nlinarith
  have hsqrt : Real.sqrt (1 + 12 * (|σ| + |E| + C_W + 5) ^ 2) ≤
      Real.sqrt (1 + 12 * (|σ| + max |u| |v| + C_W + 5) ^ 2) := Real.sqrt_le_sqrt hsq
  have hC1 : (|σ| + |E| + C_W + 5 + 1) * (Real.sqrt (C_U / c_W) + 1) ≤
      (|σ| + max |u| |v| + C_W + 5 + 1) * (Real.sqrt (C_U / c_W) + 1) :=
    mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have hC2 : Real.sqrt (1 + 12 * (|σ| + |E| + C_W + 5) ^ 2) *
        ((|σ| + |E| + C_W + 5 + 1) * (Real.sqrt (C_U / c_W) + 1) + 2) ≤
      Real.sqrt (1 + 12 * (|σ| + max |u| |v| + C_W + 5) ^ 2) *
        ((|σ| + max |u| |v| + C_W + 5 + 1) * (Real.sqrt (C_U / c_W) + 1) + 2) :=
    mul_le_mul hsqrt (by linarith) (by positivity) (Real.sqrt_nonneg _)
  have hC3 : (2 + C_W) * (Real.sqrt (1 + 12 * (|σ| + |E| + C_W + 5) ^ 2) *
        ((|σ| + |E| + C_W + 5 + 1) * (Real.sqrt (C_U / c_W) + 1) + 2)) ≤
      (2 + C_W) * (Real.sqrt (1 + 12 * (|σ| + max |u| |v| + C_W + 5) ^ 2) *
        ((|σ| + max |u| |v| + C_W + 5 + 1) * (Real.sqrt (C_U / c_W) + 1) + 2)) :=
    mul_le_mul_of_nonneg_left hC2 (by linarith)
  nlinarith [mul_nonneg (by linarith : 0 ≤ 2 + C_W)
    (mul_nonneg (Real.sqrt_nonneg (1 + 12 * (|σ| + |E| + C_W + 5) ^ 2))
      (by positivity : 0 ≤ (|σ| + |E| + C_W + 5 + 1) * (Real.sqrt (C_U / c_W) + 1) + 2))]

/-- **Energy-Integrated Torus Peak-Mass Bound from Simultaneous Omission Masks:**
Integrates `torus_independent_omission_absorption` over `E ∈ Ioo u v`, averages over `η` under
`torusProductSpace L`, divides by volume `L^3` via torus translation invariance, and lifts to
`bernoulliMeasure3D`. -/
theorem torus_integrated_tail_of_omission_masks {Aux : Type*} [Fintype Aux]
    (L : ℕ) [NeZero L] (σ : ℝ) {u v t c_W C_W C_U M p p_Y : ℝ}
    (huv : u ≤ v) (ht0 : 0 < t) (ht1 : t ≤ 1)
    (hcW : 0 < c_W) (hCW : 0 ≤ C_W) (hCU : 0 ≤ C_U) (hM_nn : 0 ≤ M)
    (hp0 : 0 ≤ p) (hp_small : p ≤ 1 / 3584)
    (w : (Torus3D L → Bool) → Aux → ℝ)
    (hw_nn : ∀ η a, 0 ≤ w η a) (hw_sum : ∀ η, ∑ a : Aux, w η a = 1)
    {n : ℕ} (hn : 1 ≤ n) (hMK : torusPeakBaseInterval σ u v C_W c_W C_U ^ n ≤ M)
    (V Y : (Torus3D L → Bool) → Aux → Finset (Torus3D L))
    (hV_prob : ∀ η i, ∑ a : Aux, w η a * (if i ∈ V η a then (1 : ℝ) else 0) ≤ p)
    (Near : Torus3D L → Torus3D L → Prop) [DecidableRel Near] (Vol : ℕ)
    (hVol : ∀ i : Torus3D L, (Finset.univ.filter (Near i)).card ≤ Vol)
    (hPairIndep : ∀ η, ∀ i j : Torus3D L, ¬ Near i j →
      let μ := fun k => ∑ a : Aux, w η a * (if k ∈ V η a then (1 : ℝ) else 0)
      ∑ a : Aux, w η a * ((if i ∈ V η a then (1 : ℝ) else 0) - μ i) *
        ((if j ∈ V η a then (1 : ℝ) else 0) - μ j) = 0)
    (hY_uncond : ∀ i : Torus3D L,
      ∑ η : Torus3D L → Bool, (torusProductSpace L).prob η *
        (∑ a : Aux, w η a * (if i ∈ Y η a then (1 : ℝ) else 0)) ≤ p_Y)
    (hRealize : ∀ η : Torus3D L → Bool, ∀ E ∈ Set.Ioo u v, ∀ a : Aux,
      (Y η a = Finset.univ) ∨
      ∃ (A : Finset (Torus3D L)) (d : Torus3D L → ℂ) (U : Matrix (Torus3D L) (Torus3D L) ℂ),
        (torusGoodSet L A n)ᶜ ⊆ V η a ∪ Y η a ∧
        (∀ j, j ∉ A → d j = 0) ∧ (∀ j, ‖d j‖ ≤ C_W * t) ∧
        (∀ j, 0 ≤ (d j).im) ∧ (∀ j ∈ A, c_W * t ≤ (d j).im) ∧
        (torusHam3DOf L σ η - (E : ℂ) • 1 - Matrix.diagonal d) * U = 1 ∧
        U * (torusHam3DOf L σ η - (E : ℂ) • 1 - Matrix.diagonal d) = 1 ∧
        (∀ j ∈ A, (U j j).im ≤ C_U))
    (u₀ : Torus3D L) :
    ∫⁻ ω, (∫⁻ E in Set.Ioo u v,
        ENNReal.ofReal (if M < (torusRes3D L σ ω ((E : ℂ) + Complex.I * (t : ℂ)) u₀ u₀).im
          then (torusRes3D L σ ω ((E : ℂ) + Complex.I * (t : ℂ)) u₀ u₀).im else 0) ∂volume)
        ∂bernoulliMeasure3D ≤
      ENNReal.ofReal (3584 * Real.pi * p_Y + 147456 * Real.pi * (Vol : ℝ) * t * M) := by
  -- Define `qOf η E i` and integrate the pointwise-in-E absorption bound over `E ∈ Ioo u v`.
  let qOf : (Torus3D L → Bool) → ℝ → Torus3D L → ℝ := fun η E i =>
    (torusRes3DOf L σ η ((E : ℂ) + Complex.I * (t : ℂ)) i i).im
  have hq_nn : ∀ η E i, 0 ≤ qOf η E i := fun η E i => by
    dsimp only [qOf]; rw [torusRes3DOf_eq_torusRes3D]
    exact torusRes3D_diag_im_nonneg L σ (extendTorus L η) (by simp [ht0]) i
  have hq_cont : ∀ η i, Continuous (fun E : ℝ => qOf η E i) := fun η i => by
    have heq : (fun E : ℝ => qOf η E i) =
        fun E : ℝ => (torusRes3D L σ (extendTorus L η) ((E : ℂ) + Complex.I * (t : ℂ)) i i).im :=
      funext fun E => by dsimp only [qOf]; rw [torusRes3DOf_eq_torusRes3D]
    rw [heq]; exact torusRes3D_diag_im_continuous L σ (extendTorus L η) ht0 i
  have hq_int_pi : ∀ η i, ∫ E in Set.Ioo u v, qOf η E i ∂volume ≤ Real.pi := fun η i => by
    have heq : (fun E : ℝ => qOf η E i) =
        fun E : ℝ => (torusRes3D L σ (extendTorus L η) ((E : ℂ) + Complex.I * (t : ℂ)) i i).im :=
      funext fun E => by dsimp only [qOf]; rw [torusRes3DOf_eq_torusRes3D]
    rw [heq]; exact torusRes3D_diag_im_setIntegral_le_pi L σ (extendTorus L η) ht0 huv i
  have hq_intble : ∀ η i, IntegrableOn (fun E => qOf η E i) (Set.Ioo u v) volume := fun η i =>
    (hq_cont η i).continuousOn.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
  let cutQ : (Torus3D L → Bool) → Torus3D L → ℝ → ℝ := fun η i E =>
    if M < qOf η E i then qOf η E i else 0
  have hcutQ_nn : ∀ η i E, 0 ≤ cutQ η i E := fun η i E => by
    dsimp only [cutQ]; split_ifs
    · exact hq_nn η E i
    · exact le_rfl
  have hcutQ_intble : ∀ η i, IntegrableOn (cutQ η i) (Set.Ioo u v) volume := fun η i => by
    have hmeas : Measurable (cutQ η i) :=
      Measurable.ite (measurableSet_lt measurable_const (hq_cont η i).measurable)
        (hq_cont η i).measurable measurable_const
    refine (hq_intble η i).mono' hmeas.aestronglyMeasurable (ae_of_all _ fun E => ?_)
    rw [Real.norm_of_nonneg (hcutQ_nn η i E)]
    dsimp only [cutQ]; split_ifs
    · exact le_rfl
    · exact hq_nn η E i
  -- Step 1: Pointwise-in-`(η, E)` inequality for `E ∈ Ioo u v`.
  have hpt : ∀ η : Torus3D L → Bool, ∀ E ∈ Set.Ioo u v,
      ∑ i : Torus3D L, cutQ η i E ≤
        3584 * (∑ a : Aux, w η a * ∑ i ∈ Y η a, qOf η E i) +
          147456 * (Vol : ℝ) * t * M * ∑ i : Torus3D L, qOf η E i := fun η E hE => by
    have hMK_E : torusPeakBase σ E C_W c_W C_U ^ n ≤ M :=
      (pow_le_pow_left₀ (by linarith [torusPeakBase_gt_one σ E C_W c_W C_U])
        (torusPeakBase_le_interval hCW hE) n).trans hMK
    have hReal_ext : ∀ a : Aux,
        (Y η a = Finset.univ) ∨
        ∃ (A : Finset (Torus3D L)) (d : Torus3D L → ℂ) (U : Matrix (Torus3D L) (Torus3D L) ℂ),
          (torusGoodSet L A n)ᶜ ⊆ V η a ∪ Y η a ∧
          (∀ j, j ∉ A → d j = 0) ∧ (∀ j, ‖d j‖ ≤ C_W * t) ∧
          (∀ j, 0 ≤ (d j).im) ∧ (∀ j ∈ A, c_W * t ≤ (d j).im) ∧
          (torusHam3D L σ (extendTorus L η) - (E : ℂ) • 1 - Matrix.diagonal d) * U = 1 ∧
          U * (torusHam3D L σ (extendTorus L η) - (E : ℂ) • 1 - Matrix.diagonal d) = 1 ∧
          (∀ j ∈ A, (U j j).im ≤ C_U) := fun a => by
      simpa [← torusHam3DOf_eq_torusHam3D] using hRealize η E hE a
    have habs := torus_independent_omission_absorption L σ (extendTorus L η) E ht0 ht1
      hcW hCW hCU hM_nn hp0 hp_small (w η) (hw_nn η) (hw_sum η) hn hMK_E
      (V η) (Y η) (hV_prob η) Near Vol hVol (hPairIndep η) hReal_ext
    have hsum_eq : ∑ i : Torus3D L, cutQ η i E =
        ∑ i ∈ Finset.univ.filter (fun i => M < qOf η E i), qOf η E i := by
      dsimp only [cutQ]; rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
    rw [hsum_eq]
    simpa only [qOf, ← torusRes3DOf_eq_torusRes3D] using habs
  -- Step 2: Integrate over `E ∈ Ioo u v` for fixed `η`.
  have hint_η : ∀ η : Torus3D L → Bool,
      ∑ i : Torus3D L, ∫ E in Set.Ioo u v, cutQ η i E ∂volume ≤
        3584 * Real.pi * (∑ i : Torus3D L, ∑ a : Aux, w η a * (if i ∈ Y η a then (1 : ℝ) else 0)) +
          147456 * Real.pi * (Vol : ℝ) * t * M * (L ^ 3 : ℝ) := fun η => by
    have hL_int : IntegrableOn (fun E => ∑ i : Torus3D L, cutQ η i E) (Set.Ioo u v) volume :=
      integrable_finsetSum _ fun i _ => hcutQ_intble η i
    have hR1_int : IntegrableOn (fun E => 3584 * (∑ a : Aux, w η a * ∑ i ∈ Y η a, qOf η E i))
        (Set.Ioo u v) volume :=
      (integrable_finsetSum _ fun a _ =>
        (integrable_finsetSum _ fun i _ => hq_intble η i).const_mul (w η a)).const_mul 3584
    have hR2_int : IntegrableOn (fun E => 147456 * (Vol : ℝ) * t * M * ∑ i : Torus3D L, qOf η E i)
        (Set.Ioo u v) volume :=
      (integrable_finsetSum _ fun i _ => hq_intble η i).const_mul _
    have hmono : ∫ E in Set.Ioo u v, (∑ i : Torus3D L, cutQ η i E) ∂volume ≤
        ∫ E in Set.Ioo u v, (3584 * (∑ a : Aux, w η a * ∑ i ∈ Y η a, qOf η E i) +
          147456 * (Vol : ℝ) * t * M * ∑ i : Torus3D L, qOf η E i) ∂volume :=
      setIntegral_mono_on hL_int (hR1_int.add hR2_int) measurableSet_Ioo (hpt η)
    rw [integral_finsetSum _ (fun i _ => hcutQ_intble η i), integral_add hR1_int hR2_int,
      integral_const_mul, integral_const_mul,
      integral_finsetSum _ (fun a _ => (integrable_finsetSum _ fun i _ => hq_intble η i).const_mul (w η a)),
      integral_finsetSum _ (fun i _ => hq_intble η i)] at hmono
    have hterm1 : ∑ a : Aux, ∫ E in Set.Ioo u v, w η a * ∑ i ∈ Y η a, qOf η E i ∂volume ≤
        Real.pi * ∑ i : Torus3D L, ∑ a : Aux, w η a * (if i ∈ Y η a then (1 : ℝ) else 0) := by
      have h1 : ∀ a : Aux, ∫ E in Set.Ioo u v, w η a * ∑ i ∈ Y η a, qOf η E i ∂volume ≤
          w η a * ((Y η a).card : ℝ) * Real.pi := fun a => by
        rw [integral_const_mul, integral_finsetSum _ (fun i _ => hq_intble η i)]
        have hsum_le : ∑ i ∈ Y η a, ∫ E in Set.Ioo u v, qOf η E i ∂volume ≤ ((Y η a).card : ℝ) * Real.pi := by
          calc ∑ i ∈ Y η a, ∫ E in Set.Ioo u v, qOf η E i ∂volume
              ≤ ∑ _i ∈ Y η a, Real.pi := Finset.sum_le_sum fun i _ => hq_int_pi η i
            _ = ((Y η a).card : ℝ) * Real.pi := by simp
        calc w η a * ∑ i ∈ Y η a, ∫ E in Set.Ioo u v, qOf η E i ∂volume
            ≤ w η a * (((Y η a).card : ℝ) * Real.pi) := mul_le_mul_of_nonneg_left hsum_le (hw_nn η a)
          _ = w η a * ((Y η a).card : ℝ) * Real.pi := by ring
      have hcard_eq : ∀ a : Aux, ((Y η a).card : ℝ) = ∑ i : Torus3D L, if i ∈ Y η a then (1 : ℝ) else 0 :=
        fun a => by simp
      calc ∑ a : Aux, ∫ E in Set.Ioo u v, w η a * ∑ i ∈ Y η a, qOf η E i ∂volume
          ≤ ∑ a : Aux, w η a * ((Y η a).card : ℝ) * Real.pi := Finset.sum_le_sum fun a _ => h1 a
        _ = Real.pi * ∑ a : Aux, ∑ i : Torus3D L, w η a * (if i ∈ Y η a then (1 : ℝ) else 0) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => ?_
            rw [hcard_eq a, ← Finset.mul_sum]; ring
        _ = Real.pi * ∑ i : Torus3D L, ∑ a : Aux, w η a * (if i ∈ Y η a then (1 : ℝ) else 0) := by
            rw [Finset.sum_comm]
    have hterm2 : ∑ i : Torus3D L, ∫ E in Set.Ioo u v, qOf η E i ∂volume ≤ Real.pi * (L ^ 3 : ℝ) := by
      calc ∑ i : Torus3D L, ∫ E in Set.Ioo u v, qOf η E i ∂volume
          ≤ ∑ _i : Torus3D L, Real.pi := Finset.sum_le_sum fun i _ => hq_int_pi η i
        _ = Real.pi * (L ^ 3 : ℝ) := by simp [mul_comm]
    have hmul1 : 3584 * (∑ a : Aux, ∫ E in Set.Ioo u v, w η a * ∑ i ∈ Y η a, qOf η E i ∂volume) ≤
        3584 * Real.pi * ∑ i : Torus3D L, ∑ a : Aux, w η a * (if i ∈ Y η a then (1 : ℝ) else 0) := by
      linarith [mul_le_mul_of_nonneg_left hterm1 (by norm_num : (0 : ℝ) ≤ 3584)]
    have hmul2 : 147456 * (Vol : ℝ) * t * M * ∑ i : Torus3D L, ∫ E in Set.Ioo u v, qOf η E i ∂volume ≤
        147456 * Real.pi * (Vol : ℝ) * t * M * (L ^ 3 : ℝ) := by
      have hcoef : 0 ≤ 147456 * (Vol : ℝ) * t * M := by positivity
      calc 147456 * (Vol : ℝ) * t * M * ∑ i : Torus3D L, ∫ E in Set.Ioo u v, qOf η E i ∂volume
          ≤ 147456 * (Vol : ℝ) * t * M * (Real.pi * (L ^ 3 : ℝ)) := mul_le_mul_of_nonneg_left hterm2 hcoef
        _ = 147456 * Real.pi * (Vol : ℝ) * t * M * (L ^ 3 : ℝ) := by ring
    linarith
  -- Step 3: Average over `η` under `torusProductSpace L` and divide by `L ^ 3`.
  let G_int : (ℝ → ℝ) → ℝ := fun f => ∫ E in Set.Ioo u v, (if M < f E then f E else 0) ∂volume
  have hLHS_trans : ∑ η : Torus3D L → Bool, (torusProductSpace L).prob η *
        (∑ i : Torus3D L, ∫ E in Set.Ioo u v, cutQ η i E ∂volume) =
      (L ^ 3 : ℝ) * ∑ η : Torus3D L → Bool, (torusProductSpace L).prob η *
        (∫ E in Set.Ioo u v, cutQ η u₀ E ∂volume) :=
    torus_sum_expectation_eq_vol_mul L σ ht0 G_int u₀
  have hY_avg : ∑ η : Torus3D L → Bool, (torusProductSpace L).prob η *
        (∑ i : Torus3D L, ∑ a : Aux, w η a * (if i ∈ Y η a then (1 : ℝ) else 0)) ≤ (L ^ 3 : ℝ) * p_Y := by
    rw [Finset.sum_congr rfl fun η _ => Finset.mul_sum _ _ _, Finset.sum_comm]
    calc ∑ i : Torus3D L, ∑ η : Torus3D L → Bool,
            (torusProductSpace L).prob η * ∑ a : Aux, w η a * (if i ∈ Y η a then (1 : ℝ) else 0)
        ≤ ∑ _i : Torus3D L, p_Y := Finset.sum_le_sum fun i _ => hY_uncond i
      _ = (L ^ 3 : ℝ) * p_Y := by simp
  have havg_sum : (L ^ 3 : ℝ) * ∑ η : Torus3D L → Bool, (torusProductSpace L).prob η *
        (∫ E in Set.Ioo u v, cutQ η u₀ E ∂volume) ≤
      (L ^ 3 : ℝ) * (3584 * Real.pi * p_Y + 147456 * Real.pi * (Vol : ℝ) * t * M) := by
    rw [← hLHS_trans]
    calc ∑ η : Torus3D L → Bool, (torusProductSpace L).prob η *
            (∑ i : Torus3D L, ∫ E in Set.Ioo u v, cutQ η i E ∂volume)
        ≤ ∑ η : Torus3D L → Bool, (torusProductSpace L).prob η *
            (3584 * Real.pi * (∑ i : Torus3D L, ∑ a : Aux, w η a * (if i ∈ Y η a then (1 : ℝ) else 0)) +
              147456 * Real.pi * (Vol : ℝ) * t * M * (L ^ 3 : ℝ)) :=
          Finset.sum_le_sum fun η _ => mul_le_mul_of_nonneg_left (hint_η η) ((torusProductSpace L).prob_nonneg η)
      _ = 3584 * Real.pi * (∑ η : Torus3D L → Bool, (torusProductSpace L).prob η *
            (∑ i : Torus3D L, ∑ a : Aux, w η a * (if i ∈ Y η a then (1 : ℝ) else 0))) +
          (147456 * Real.pi * (Vol : ℝ) * t * M * (L ^ 3 : ℝ)) *
            (∑ η : Torus3D L → Bool, (torusProductSpace L).prob η) := by
          rw [Finset.sum_congr rfl fun η _ => mul_add _ _ _, Finset.sum_add_distrib,
            Finset.mul_sum, Finset.mul_sum]
          congr 1
          · exact Finset.sum_congr rfl fun η _ => by ring
          · exact Finset.sum_congr rfl fun η _ => by ring
      _ ≤ 3584 * Real.pi * ((L ^ 3 : ℝ) * p_Y) + (147456 * Real.pi * (Vol : ℝ) * t * M * (L ^ 3 : ℝ)) * 1 := by
          rw [(torusProductSpace L).sum_prob_eq_one]
          exact add_le_add (mul_le_mul_of_nonneg_left hY_avg (by positivity)) le_rfl
      _ = (L ^ 3 : ℝ) * (3584 * Real.pi * p_Y + 147456 * Real.pi * (Vol : ℝ) * t * M) := by ring
  have hL3_pos : (0 : ℝ) < (L ^ 3 : ℝ) := by
    have hLpos : 0 < L := Nat.pos_of_ne_zero (NeZero.ne L)
    positivity
  have hreal_bound : ∑ η : Torus3D L → Bool, (torusProductSpace L).prob η *
        (∫ E in Set.Ioo u v, cutQ η u₀ E ∂volume) ≤
      3584 * Real.pi * p_Y + 147456 * Real.pi * (Vol : ℝ) * t * M :=
    le_of_mul_le_mul_left havg_sum hL3_pos
  -- Step 4: Lift back to `lintegral` over `bernoulliMeasure3D` via `lintegral_ofReal_comp_restrictTorus`.
  have hlhs_eq : ∫⁻ ω, (∫⁻ E in Set.Ioo u v,
        ENNReal.ofReal (if M < (torusRes3D L σ ω ((E : ℂ) + Complex.I * (t : ℂ)) u₀ u₀).im
          then (torusRes3D L σ ω ((E : ℂ) + Complex.I * (t : ℂ)) u₀ u₀).im else 0) ∂volume)
        ∂bernoulliMeasure3D =
      ENNReal.ofReal (∑ η : Torus3D L → Bool, (torusProductSpace L).prob η *
        (∫ E in Set.Ioo u v, cutQ η u₀ E ∂volume)) := by
    have hinner : ∀ ω : Config3D,
        ∫⁻ E in Set.Ioo u v,
            ENNReal.ofReal (if M < (torusRes3D L σ ω ((E : ℂ) + Complex.I * (t : ℂ)) u₀ u₀).im
              then (torusRes3D L σ ω ((E : ℂ) + Complex.I * (t : ℂ)) u₀ u₀).im else 0) ∂volume =
          ENNReal.ofReal (∫ E in Set.Ioo u v, cutQ (restrictTorus L ω) u₀ E ∂volume) := fun ω =>
      (MeasureTheory.ofReal_integral_eq_lintegral_ofReal (hcutQ_intble (restrictTorus L ω) u₀)
        (ae_of_all _ fun E => hcutQ_nn (restrictTorus L ω) u₀ E)).symm
    simp_rw [hinner]
    exact lintegral_ofReal_comp_restrictTorus L
      (fun η => ∫ E in Set.Ioo u v, cutQ η u₀ E ∂volume)
      (fun η => setIntegral_nonneg measurableSet_Ioo fun E _ => hcutQ_nn η u₀ E)
  rw [hlhs_eq]
  exact ENNReal.ofReal_le_ofReal hreal_bound

/-- **Full-Range Stretched-Exponential Level Tail:**
Promotes the mid-range bound `n₀ ≤ n ≤ ⌊c₁ log(1/t)⌋` (with `c₁ log K ≤ 1/4` and
`Vol ≤ C_vol * t^(-3/10)`) to ALL levels `n ∈ Finset.Icc 1 (N - 1)` (where `t⁻¹ ≤ K^N`)
with uniform constants `C_all, c_all > 0` independent of `t` and `L`. -/
theorem torus_stretched_exp_level_tail_all_n
    {K c₁ C_Y c_Y C_vol ζ θ : ℝ} {n₀ : ℕ}
    (hK : 1 < K) (hc1_pos : 0 < c₁) (hc1K : c₁ * Real.log K ≤ 1 / 4)
    (hCY : 0 ≤ C_Y) (hcY : 0 < c_Y) (hCvol : 0 ≤ C_vol)
    (hζ0 : 0 < ζ) (hζ1 : ζ ≤ 1) (hθ : 0 < θ) :
    let θ' : ℝ := min θ (1 - 3 / 10 - 1 / 4)
    let C_mid : ℝ := 3584 * Real.pi * C_Y + 147456 * Real.pi * C_vol
    let c_eff : ℝ := min c_Y (θ' / c₁)
    let c_all : ℝ := min c_eff (c_eff * (c₁ * Real.log K / 2) ^ ζ)
    let t_star : ℝ := Real.exp (-(max (n₀ : ℝ) 2 / c₁))
    let N_star : ℕ := max 1 (Nat.ceil (Real.log (1 / t_star) / Real.log K))
    let C_all : ℝ := max (2 * C_mid) (Real.pi * Real.exp (c_all * (max n₀ N_star : ℝ) ^ ζ))
    0 < c_all ∧ 0 ≤ C_all ∧
    ∀ (L : ℕ) [NeZero L] (σ u v t : ℝ) (u₀ : Torus3D L),
      u ≤ v → 0 < t → t ≤ 1 →
      (∀ n : ℕ, n₀ ≤ n → (n : ℝ) ≤ c₁ * Real.log (1 / t) →
        ∫⁻ ω, (∫⁻ E in Set.Ioo u v,
          ENNReal.ofReal (if K ^ n < (torusRes3D L σ ω ((E : ℂ) + Complex.I * (t : ℂ)) u₀ u₀).im
            then (torusRes3D L σ ω ((E : ℂ) + Complex.I * (t : ℂ)) u₀ u₀).im else 0) ∂volume)
          ∂bernoulliMeasure3D ≤
        ENNReal.ofReal (3584 * Real.pi * (C_Y * (Real.exp (-c_Y * (n : ℝ) ^ ζ) + t ^ θ)) +
          147456 * Real.pi * (C_vol * t ^ (-(3 / 10 : ℝ))) * t * K ^ n)) →
      let N : ℕ := max 1 (Nat.ceil (Real.log (1 / t) / Real.log K))
      ∀ n ∈ Finset.Icc 1 (N - 1),
        ∫⁻ ω, (∫⁻ E in Set.Ioo u v,
          ENNReal.ofReal (if K ^ n < (torusRes3D L σ ω ((E : ℂ) + Complex.I * (t : ℂ)) u₀ u₀).im
            then (torusRes3D L σ ω ((E : ℂ) + Complex.I * (t : ℂ)) u₀ u₀).im else 0) ∂volume)
          ∂bernoulliMeasure3D ≤
        ENNReal.ofReal (C_all * Real.exp (-c_all * (n : ℝ) ^ ζ)) := by
  intro θ' C_mid c_eff c_all t_star N_star C_all
  have hlogK_pos : 0 < Real.log K := Real.log_pos hK
  have hθ'_pos : 0 < θ' := lt_min hθ traces_covariance_exponent_pos
  have hceff_pos : 0 < c_eff := lt_min hcY (div_pos hθ'_pos hc1_pos)
  have hcall_pos : 0 < c_all := lt_min hceff_pos (mul_pos hceff_pos (Real.rpow_pos_of_pos (by positivity) ζ))
  have hCmid_nn : 0 ≤ C_mid := by dsimp only [C_mid]; positivity
  have hCall_nn : 0 ≤ C_all := le_trans (mul_nonneg zero_le_two hCmid_nn) (le_max_left _ _)
  refine ⟨hcall_pos, hCall_nn, fun L _ σ u v t u₀ huv ht0 ht1 hmid => ?_⟩
  intro N n hn
  have hlog1t_nn : 0 ≤ Real.log (1 / t) := Real.log_nonneg ((one_le_div ht0).mpr ht1)
  -- Trivial universal bound `≤ π` for any level `n`.
  have htriv_pi : ∀ m : ℕ,
      ∫⁻ ω, (∫⁻ E in Set.Ioo u v,
        ENNReal.ofReal (if K ^ m < (torusRes3D L σ ω ((E : ℂ) + Complex.I * (t : ℂ)) u₀ u₀).im
          then (torusRes3D L σ ω ((E : ℂ) + Complex.I * (t : ℂ)) u₀ u₀).im else 0) ∂volume)
        ∂bernoulliMeasure3D ≤ ENNReal.ofReal Real.pi := fun m => by
    calc ∫⁻ ω, (∫⁻ E in Set.Ioo u v,
            ENNReal.ofReal (if K ^ m < (torusRes3D L σ ω ((E : ℂ) + Complex.I * (t : ℂ)) u₀ u₀).im
              then (torusRes3D L σ ω ((E : ℂ) + Complex.I * (t : ℂ)) u₀ u₀).im else 0) ∂volume)
            ∂bernoulliMeasure3D
        ≤ ∫⁻ ω, (∫⁻ E in Set.Ioo u v,
            ENNReal.ofReal (torusRes3D L σ ω ((E : ℂ) + Complex.I * (t : ℂ)) u₀ u₀).im ∂volume)
            ∂bernoulliMeasure3D := lintegral_mono fun ω => lintegral_mono fun E =>
          ENNReal.ofReal_le_ofReal (by
            split_ifs
            · exact le_rfl
            · exact torusRes3D_diag_im_nonneg L σ ω (by simp [ht0]) u₀)
      _ ≤ ∫⁻ _ω, ENNReal.ofReal Real.pi ∂bernoulliMeasure3D :=
          lintegral_mono fun ω => torusRes3D_diag_im_setLIntegral_le_pi L σ ω ht0 huv u₀
      _ = ENNReal.ofReal Real.pi := by simp
  -- Helper: whenever `n ≤ max n₀ N_star`, the trivial `π` bound beats `C_all * exp(-c_all * n^ζ)`.
  have hsmall_n : ∀ m : ℕ, m ≤ max n₀ N_star →
      ENNReal.ofReal Real.pi ≤ ENNReal.ofReal (C_all * Real.exp (-c_all * (m : ℝ) ^ ζ)) := fun m hm => by
    apply ENNReal.ofReal_le_ofReal
    have hm_rpow : (m : ℝ) ^ ζ ≤ (max n₀ N_star : ℝ) ^ ζ :=
      Real.rpow_le_rpow (Nat.cast_nonneg m) (by exact_mod_cast hm) hζ0.le
    have hexp_ge : (1 : ℝ) ≤ Real.exp (c_all * (max n₀ N_star : ℝ) ^ ζ) * Real.exp (-c_all * (m : ℝ) ^ ζ) := by
      rw [← Real.exp_add]; exact Real.one_le_exp (by nlinarith)
    have hC_ge : Real.pi * Real.exp (c_all * (max n₀ N_star : ℝ) ^ ζ) ≤ C_all := le_max_right _ _
    calc Real.pi = Real.pi * 1 := (mul_one _).symm
      _ ≤ Real.pi * (Real.exp (c_all * (max n₀ N_star : ℝ) ^ ζ) * Real.exp (-c_all * (m : ℝ) ^ ζ)) :=
          mul_le_mul_of_nonneg_left hexp_ge Real.pi_pos.le
      _ = (Real.pi * Real.exp (c_all * (max n₀ N_star : ℝ) ^ ζ)) * Real.exp (-c_all * (m : ℝ) ^ ζ) := by ring
      _ ≤ C_all * Real.exp (-c_all * (m : ℝ) ^ ζ) := mul_le_mul_of_nonneg_right hC_ge (Real.exp_pos _).le
  -- Helper: mid-range conversion `n₀ ≤ m ≤ c₁ log(1/t)` and `1 ≤ m` gives `2 C_mid exp(-c_eff * m^ζ)`.
  have hmid_clean : ∀ m : ℕ, 1 ≤ m → n₀ ≤ m → (m : ℝ) ≤ c₁ * Real.log (1 / t) →
      ∫⁻ ω, (∫⁻ E in Set.Ioo u v,
        ENNReal.ofReal (if K ^ m < (torusRes3D L σ ω ((E : ℂ) + Complex.I * (t : ℂ)) u₀ u₀).im
          then (torusRes3D L σ ω ((E : ℂ) + Complex.I * (t : ℂ)) u₀ u₀).im else 0) ∂volume)
        ∂bernoulliMeasure3D ≤
      ENNReal.ofReal (2 * C_mid * Real.exp (-c_eff * (m : ℝ) ^ ζ)) := fun m hm1 hmn0 hmc1 => by
    refine (hmid m hmn0 hmc1).trans (ENNReal.ofReal_le_ofReal ?_)
    have hKm : K ^ m ≤ t ^ (-(1 / 4 : ℝ)) := by
      have hlog_le : (m : ℝ) * Real.log K ≤ (1 / 4 : ℝ) * Real.log (1 / t) := by
        calc (m : ℝ) * Real.log K ≤ (c₁ * Real.log (1 / t)) * Real.log K :=
              mul_le_mul_of_nonneg_right hmc1 hlogK_pos.le
          _ = (c₁ * Real.log K) * Real.log (1 / t) := by ring
          _ ≤ (1 / 4 : ℝ) * Real.log (1 / t) := mul_le_mul_of_nonneg_right hc1K hlog1t_nn
      have h1 : K ^ m = Real.exp ((m : ℝ) * Real.log K) := by
        rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by linarith : 0 < K), mul_comm]
      have h2 : t ^ (-(1 / 4 : ℝ)) = Real.exp ((1 / 4 : ℝ) * Real.log (1 / t)) := by
        rw [Real.rpow_def_of_pos ht0, Real.log_div one_ne_zero ht0.ne', Real.log_one, zero_sub]; ring_nf
      rw [h1, h2]; exact Real.exp_le_exp.mpr hlog_le
    have hcov_pow : t ^ (-(3 / 10 : ℝ)) * t * K ^ m ≤ t ^ (1 - 3 / 10 - 1 / 4 : ℝ) := by
      calc t ^ (-(3 / 10 : ℝ)) * t * K ^ m
          ≤ t ^ (-(3 / 10 : ℝ)) * t * t ^ (-(1 / 4 : ℝ)) :=
            mul_le_mul_of_nonneg_left hKm (mul_nonneg (Real.rpow_nonneg ht0.le _) ht0.le)
        _ = t ^ (-(3 / 10 : ℝ)) * t ^ (1 : ℝ) * t ^ (-(1 / 4 : ℝ)) := by rw [Real.rpow_one]
        _ = t ^ (1 - 3 / 10 - 1 / 4 : ℝ) := by
            rw [← Real.rpow_add ht0, ← Real.rpow_add ht0]; congr 1; ring
    have ht_θ' : t ^ θ ≤ t ^ θ' ∧ t ^ (1 - 3 / 10 - 1 / 4 : ℝ) ≤ t ^ θ' :=
      ⟨Real.rpow_le_rpow_of_exponent_ge ht0 ht1 (min_le_left _ _),
        Real.rpow_le_rpow_of_exponent_ge ht0 ht1 (min_le_right _ _)⟩
    have ht_exp : t ^ θ' ≤ Real.exp (-c_eff * (m : ℝ) ^ ζ) := by
      have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
      have hm_rpow_le : (m : ℝ) ^ ζ ≤ (m : ℝ) := by
        simpa using Real.rpow_le_rpow_of_exponent_le hm_ge1 hζ1
      have h1 : t ^ θ' = Real.exp (-θ' * Real.log (1 / t)) := by
        rw [Real.rpow_def_of_pos ht0, Real.log_div one_ne_zero ht0.ne', Real.log_one, zero_sub]; ring_nf
      rw [h1]; apply Real.exp_le_exp.mpr
      have hdiv : (m : ℝ) / c₁ ≤ Real.log (1 / t) := (div_le_iff₀ hc1_pos).mpr (by linarith)
      have hceff_le : c_eff ≤ θ' / c₁ := min_le_right _ _
      calc -θ' * Real.log (1 / t) ≤ -θ' * ((m : ℝ) / c₁) := by nlinarith
        _ = -(θ' / c₁) * (m : ℝ) := by ring
        _ ≤ -c_eff * (m : ℝ) := by nlinarith
        _ ≤ -c_eff * (m : ℝ) ^ ζ := by nlinarith
    have hcY_exp : Real.exp (-c_Y * (m : ℝ) ^ ζ) ≤ Real.exp (-c_eff * (m : ℝ) ^ ζ) :=
      Real.exp_le_exp.mpr (by nlinarith [min_le_left c_Y (θ' / c₁), Real.rpow_nonneg (Nat.cast_nonneg m) ζ])
    have h1 : 3584 * Real.pi * (C_Y * (Real.exp (-c_Y * (m : ℝ) ^ ζ) + t ^ θ)) ≤
        3584 * Real.pi * C_Y * (2 * Real.exp (-c_eff * (m : ℝ) ^ ζ)) := by
      have hsum : Real.exp (-c_Y * (m : ℝ) ^ ζ) + t ^ θ ≤ 2 * Real.exp (-c_eff * (m : ℝ) ^ ζ) := by
        linarith [ht_θ'.1]
      have := mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ 3584 * Real.pi * C_Y)
      linarith
    have h2 : 147456 * Real.pi * (C_vol * t ^ (-(3 / 10 : ℝ))) * t * K ^ m ≤
        147456 * Real.pi * C_vol * (2 * Real.exp (-c_eff * (m : ℝ) ^ ζ)) := by
      have hmul : C_vol * (t ^ (-(3 / 10 : ℝ)) * t * K ^ m) ≤
          C_vol * (2 * Real.exp (-c_eff * (m : ℝ) ^ ζ)) :=
        mul_le_mul_of_nonneg_left (by linarith [ht_θ'.2, Real.exp_pos (-c_eff * (m : ℝ) ^ ζ)]) hCvol
      have := mul_le_mul_of_nonneg_left hmul (by positivity : 0 ≤ 147456 * Real.pi)
      linarith
    dsimp only [C_mid]; linarith
  -- Case split on whether `t` is large (`t_star < t`) or small (`t ≤ t_star`).
  by_cases ht_big : t_star < t
  · have hN_le : N ≤ N_star := by
      dsimp only [N, N_star]
      refine max_le (le_max_left _ _) (le_trans ?_ (le_max_right _ _))
      refine Nat.ceil_mono (div_le_div_of_nonneg_right (Real.log_le_log (by positivity) ?_) hlogK_pos.le)
      exact one_div_le_one_div_of_le (Real.exp_pos _) ht_big.le
    have hn_le : n ≤ max n₀ N_star := by
      have hnN := (Finset.mem_Icc.mp hn).2
      exact le_trans (by omega : n ≤ N) (le_trans hN_le (le_max_right n₀ N_star))
    exact (htriv_pi n).trans (hsmall_n n hn_le)
  · push Not at ht_big
    have hlog_ge : max (n₀ : ℝ) 2 ≤ c₁ * Real.log (1 / t) := by
      have h1 : Real.log t ≤ -(max (n₀ : ℝ) 2 / c₁) :=
        (Real.log_le_log ht0 ht_big).trans (le_of_eq (Real.log_exp _))
      rw [Real.log_div one_ne_zero ht0.ne', Real.log_one, zero_sub]
      have h2 := mul_le_mul_of_nonneg_left (by linarith : max (n₀ : ℝ) 2 / c₁ ≤ -Real.log t) hc1_pos.le
      rwa [mul_div_cancel₀ _ hc1_pos.ne'] at h2
    by_cases hn_small : n < n₀
    · exact (htriv_pi n).trans (hsmall_n n (le_trans hn_small.le (le_max_left _ _)))
    · push Not at hn_small
      by_cases hn_mid : (n : ℝ) ≤ c₁ * Real.log (1 / t)
      · refine (hmid_clean n (Finset.mem_Icc.mp hn).1 hn_small hn_mid).trans (ENNReal.ofReal_le_ofReal ?_)
        refine mul_le_mul (le_max_left _ _) (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le hCall_nn
        nlinarith [min_le_left c_eff (c_eff * (c₁ * Real.log K / 2) ^ ζ), Real.rpow_nonneg (Nat.cast_nonneg n) ζ]
      · push Not at hn_mid
        let n_max : ℕ := Nat.floor (c₁ * Real.log (1 / t))
        have hnmax_le : (n_max : ℝ) ≤ c₁ * Real.log (1 / t) := Nat.floor_le (by positivity)
        have hnmax_ge_n0 : n₀ ≤ n_max := Nat.le_floor (le_trans (le_max_left _ _) hlog_ge)
        have hnmax_ge1 : 1 ≤ n_max := Nat.le_floor (le_trans (by norm_num : ((1 : ℕ) : ℝ) ≤ 2)
          (le_trans (le_max_right _ _) hlog_ge))
        have hnmax_lt_n : n_max < n := by exact_mod_cast lt_of_le_of_lt hnmax_le hn_mid
        have hmono_cut : ∫⁻ ω, (∫⁻ E in Set.Ioo u v,
              ENNReal.ofReal (if K ^ n < (torusRes3D L σ ω ((E : ℂ) + Complex.I * (t : ℂ)) u₀ u₀).im
                then (torusRes3D L σ ω ((E : ℂ) + Complex.I * (t : ℂ)) u₀ u₀).im else 0) ∂volume)
              ∂bernoulliMeasure3D ≤
            ∫⁻ ω, (∫⁻ E in Set.Ioo u v,
              ENNReal.ofReal (if K ^ n_max < (torusRes3D L σ ω ((E : ℂ) + Complex.I * (t : ℂ)) u₀ u₀).im
                then (torusRes3D L σ ω ((E : ℂ) + Complex.I * (t : ℂ)) u₀ u₀).im else 0) ∂volume)
              ∂bernoulliMeasure3D := by
          refine lintegral_mono fun ω => lintegral_mono fun E => ENNReal.ofReal_le_ofReal ?_
          have hpow : K ^ n_max ≤ K ^ n := pow_le_pow_right₀ hK.le hnmax_lt_n.le
          split_ifs with h1 h2
          · exact le_rfl
          · exfalso; exact h2 (lt_of_le_of_lt hpow h1)
          · exact torusRes3D_diag_im_nonneg L σ ω (by simp [ht0]) u₀
          · exact le_rfl
        refine hmono_cut.trans ((hmid_clean n_max hnmax_ge1 hnmax_ge_n0 hnmax_le).trans
          (ENNReal.ofReal_le_ofReal ?_))
        have hn_lt_log : (n : ℝ) ≤ Real.log (1 / t) / Real.log K := by
          have hnN := (Finset.mem_Icc.mp hn).2
          have hN_gt1 : 1 < N := by omega
          have hN_eq : N = Nat.ceil (Real.log (1 / t) / Real.log K) := by
            dsimp only [N]; rw [max_eq_right]; by_contra hlt; push Not at hlt; omega
          have hlt : ((N - 1 : ℕ) : ℝ) < Real.log (1 / t) / Real.log K := by
            rw [hN_eq, Nat.cast_sub (by omega : 1 ≤ Nat.ceil (Real.log (1 / t) / Real.log K)), Nat.cast_one]
            have h := Nat.ceil_lt_add_one (a := Real.log (1 / t) / Real.log K) (by positivity)
            linarith
          exact le_trans (by exact_mod_cast hnN) hlt.le
        have hnmax_lower : (c₁ * Real.log K / 2) * (n : ℝ) ≤ (n_max : ℝ) := by
          have hfl : c₁ * Real.log (1 / t) - 1 < (n_max : ℝ) := Nat.sub_one_lt_floor _
          have h2 : (2 : ℝ) ≤ c₁ * Real.log (1 / t) := le_trans (le_max_right _ _) hlog_ge
          have hlog_ge_n : (n : ℝ) * Real.log K ≤ Real.log (1 / t) := (le_div_iff₀ hlogK_pos).mp hn_lt_log
          nlinarith
        have hrpow_ge : (c₁ * Real.log K / 2) ^ ζ * (n : ℝ) ^ ζ ≤ (n_max : ℝ) ^ ζ := by
          rw [← Real.mul_rpow (by positivity) (Nat.cast_nonneg n)]
          exact Real.rpow_le_rpow (by positivity) hnmax_lower hζ0.le
        refine mul_le_mul (le_max_left _ _) (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le hCall_nn
        have hcall_le : c_all ≤ c_eff * (c₁ * Real.log K / 2) ^ ζ := min_le_right _ _
        nlinarith [Real.rpow_nonneg (Nat.cast_nonneg n) ζ]

/-- **Joint Markov Tail Estimate from Integrated Level Bound:**
For any `y ≥ K^n`, the integrated tail bound `≤ C * exp(-c * n^ζ)` implies
`∫⁻ ω, volume {E ∈ Ioo u v | y ≤ q_u₀ ω E} ≤ ENNReal.ofReal ((C / y) * exp(-c * n^ζ))`. -/
theorem torus_joint_markov_tail_of_level_bound (L : ℕ) [NeZero L] (σ : ℝ) {u v t y K B : ℝ}
    (ht0 : 0 < t) (hy : 0 < y) (n : ℕ) (hKn : K ^ n < y)
    (u₀ : Torus3D L)
    (hlevel : ∫⁻ ω, (∫⁻ E in Set.Ioo u v,
        ENNReal.ofReal (if K ^ n < (torusRes3D L σ ω ((E : ℂ) + Complex.I * (t : ℂ)) u₀ u₀).im
          then (torusRes3D L σ ω ((E : ℂ) + Complex.I * (t : ℂ)) u₀ u₀).im else 0) ∂volume)
        ∂bernoulliMeasure3D ≤ ENNReal.ofReal B) :
    ∫⁻ ω, volume ({E : ℝ | E ∈ Set.Ioo u v ∧
        y ≤ (torusRes3D L σ ω ((E : ℂ) + Complex.I * (t : ℂ)) u₀ u₀).im}) ∂bernoulliMeasure3D ≤
      ENNReal.ofReal (B / y) := by
  have hy_ne0 : ENNReal.ofReal y ≠ 0 := (ENNReal.ofReal_pos.mpr hy).ne'
  have hmul : ENNReal.ofReal y * ∫⁻ ω, volume ({E : ℝ | E ∈ Set.Ioo u v ∧
      y ≤ (torusRes3D L σ ω ((E : ℂ) + Complex.I * (t : ℂ)) u₀ u₀).im}) ∂bernoulliMeasure3D ≤
      ENNReal.ofReal B := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine le_trans (lintegral_mono fun ω => ?_) hlevel
    let S : Set ℝ := {E : ℝ | E ∈ Set.Ioo u v ∧
      y ≤ (torusRes3D L σ ω ((E : ℂ) + Complex.I * (t : ℂ)) u₀ u₀).im}
    have hS_meas : MeasurableSet S :=
      measurableSet_Ioo.inter (measurableSet_le measurable_const
        (torusRes3D_diag_im_continuous L σ ω ht0 u₀).measurable)
    calc ENNReal.ofReal y * volume S
        = ∫⁻ _ in S, ENNReal.ofReal y ∂volume := (setLIntegral_const _ _).symm
      _ ≤ ∫⁻ E in S, ENNReal.ofReal (if K ^ n < (torusRes3D L σ ω ((E : ℂ) + Complex.I * (t : ℂ)) u₀ u₀).im
            then (torusRes3D L σ ω ((E : ℂ) + Complex.I * (t : ℂ)) u₀ u₀).im else 0) ∂volume :=
          setLIntegral_mono_ae' hS_meas (ae_of_all _ fun E hE => ENNReal.ofReal_le_ofReal (by
            have hgt : K ^ n < (torusRes3D L σ ω ((E : ℂ) + Complex.I * (t : ℂ)) u₀ u₀).im :=
              lt_of_lt_of_le hKn hE.2
            rw [ite_eq_left hgt]; exact hE.2))
      _ ≤ ∫⁻ E in Set.Ioo u v, ENNReal.ofReal (if K ^ n < (torusRes3D L σ ω ((E : ℂ) + Complex.I * (t : ℂ)) u₀ u₀).im
            then (torusRes3D L σ ω ((E : ℂ) + Complex.I * (t : ℂ)) u₀ u₀).im else 0) ∂volume :=
          lintegral_mono_set fun E hE => hE.1
  calc ∫⁻ ω, volume ({E : ℝ | E ∈ Set.Ioo u v ∧
          y ≤ (torusRes3D L σ ω ((E : ℂ) + Complex.I * (t : ℂ)) u₀ u₀).im}) ∂bernoulliMeasure3D
      = (ENNReal.ofReal y)⁻¹ * (ENNReal.ofReal y * ∫⁻ ω, volume ({E : ℝ | E ∈ Set.Ioo u v ∧
          y ≤ (torusRes3D L σ ω ((E : ℂ) + Complex.I * (t : ℂ)) u₀ u₀).im}) ∂bernoulliMeasure3D) := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel hy_ne0 ENNReal.ofReal_ne_top, one_mul]
    _ ≤ (ENNReal.ofReal y)⁻¹ * ENNReal.ofReal B := mul_le_mul_right hmul _
    _ = ENNReal.ofReal (B / y) := by
        rw [← ENNReal.ofReal_inv_of_pos hy, ← ENNReal.ofReal_mul (inv_nonneg.mpr hy.le), div_eq_inv_mul]

/-!
================================================================================
## Section 4: Energy-Integrated Stretched-Exp Orlicz Bounds
================================================================================
-/

/-- Helper: joint measurability on `Config3D × ℝ` for any function factoring through `restrictTorus L`. -/
private lemma measurable_uncurry_of_restrictTorus (L : ℕ) [NeZero L]
    (G : (Torus3D L → Bool) → ℝ → ℝ≥0∞) (hG : ∀ η, Measurable (G η)) :
    Measurable (fun p : Config3D × ℝ => G (restrictTorus L p.1) p.2) := by
  intro s hs
  have hpre : (fun p : Config3D × ℝ => G (restrictTorus L p.1) p.2) ⁻¹' s =
      ⋃ η : Torus3D L → Bool,
        (restrictTorus L ⁻¹' ({η} : Set (Torus3D L → Bool))) ×ˢ (G η ⁻¹' s) := by
    ext ⟨ω, E⟩
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_prod, Set.mem_singleton_iff]
    exact ⟨fun h => ⟨restrictTorus L ω, rfl, h⟩, fun ⟨η, hη, hGη⟩ => hη ▸ hGη⟩
  rw [hpre]
  exact MeasurableSet.iUnion fun η =>
    ((measurableSet_torusConfig L {η}).preimage (measurable_restrictTorus L)).prod (hG η hs)

/-- Scaling monotonicity: `0 < 1/π ≤ 1` shrinks the Orlicz integrand `y ↦ y * stretchedExpLogWeight c ζ y`. -/
lemma orlicz_inv_pi_le (c ζ y : ℝ) (hc : 0 < c) (hζ : 0 < ζ) (hy : 0 ≤ y) :
    (1 / Real.pi * y) * stretchedExpLogWeight c ζ (1 / Real.pi * y) ≤
      y * stretchedExpLogWeight c ζ y := by
  have hpi : (1 : ℝ) / Real.pi ≤ 1 := by
    rw [div_le_one Real.pi_pos]; linarith [Real.two_le_pi]
  have hy1 : 1 / Real.pi * y ≤ y := by nlinarith
  have hy1_nn : 0 ≤ 1 / Real.pi * y := mul_nonneg (by positivity) hy
  have hW_le : stretchedExpLogWeight c ζ (1 / Real.pi * y) ≤ stretchedExpLogWeight c ζ y := by
    unfold stretchedExpLogWeight
    rw [max_eq_left hy1_nn, max_eq_left hy]
    refine Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (Real.log_nonneg (by linarith))
        (Real.log_le_log (by linarith) (by linarith)) hζ.le) hc.le)
  exact mul_le_mul hy1 hW_le (stretchedExpLogWeight_nonneg c ζ _) hy

/-- **Path B — Energy-Integrated Stretched-Exp Orlicz Bound from Simultaneous Level-Tail Estimates:**
Directly converts level tails into a
uniform-in-`(L, t)` expected stretched-exp Orlicz bound using `stretched_exp_series_uniform_bound`. -/
theorem torus_expected_orlicz_of_integrated_level_tail
    (L : ℕ) [NeZero L] (σ : ℝ) {u v t K ζ c C : ℝ}
    (huv : u ≤ v) (ht0 : 0 < t) (hK : 1 < K) (hζ : 0 < ζ) (hc : 0 < c) (hC : 0 ≤ C)
    (u₀ : Torus3D L)
    (hTail : let N := max 1 (Nat.ceil (Real.log (1 / t) / Real.log K))
      ∀ n ∈ Finset.Icc 1 (N - 1),
        ∫⁻ ω, (∫⁻ E in Set.Ioo u v,
          ENNReal.ofReal (if K ^ n < (torusRes3D L σ ω ((E : ℂ) + Complex.I * (t : ℂ)) u₀ u₀).im
            then (torusRes3D L σ ω ((E : ℂ) + Complex.I * (t : ℂ)) u₀ u₀).im else 0) ∂volume)
          ∂bernoulliMeasure3D ≤ ENNReal.ofReal (C * Real.exp (-c * (n : ℝ) ^ ζ))) :
    let L_K : ℝ := Real.log (2 + K)
    let c₂ : ℝ := c / (2 * (2 * L_K) ^ ζ)
    let k : ℕ := Nat.ceil (2 / ζ)
    let M_orlicz : ℝ := Real.exp (c₂ * L_K ^ ζ) * Real.pi + C * (2 * (Nat.factorial k : ℝ) / (c / 2) ^ k)
    0 < c₂ ∧ 0 ≤ M_orlicz ∧
    ∫⁻ ω, (∫⁻ E in Set.Ioo u v,
        ENNReal.ofReal (((1 / Real.pi) * (torusRes3D L σ ω ((E : ℂ) + Complex.I * (t : ℂ)) u₀ u₀).im) *
          stretchedExpLogWeight c₂ ζ ((1 / Real.pi) * (torusRes3D L σ ω ((E : ℂ) + Complex.I * (t : ℂ)) u₀ u₀).im))
        ∂volume) ∂bernoulliMeasure3D ≤ ENNReal.ofReal M_orlicz := by
  intro L_K c₂ k M_orlicz
  have hLK_pos : 0 < L_K := Real.log_pos (by linarith)
  have hc2_pos : 0 < c₂ := div_pos hc (mul_pos two_pos (Real.rpow_pos_of_pos (by linarith) ζ))
  have hMorlicz_nn : 0 ≤ M_orlicz := by dsimp only [M_orlicz]; positivity
  refine ⟨hc2_pos, hMorlicz_nn, ?_⟩
  let N : ℕ := max 1 (Nat.ceil (Real.log (1 / t) / Real.log K))
  have hN1 : 1 ≤ N := le_max_left _ _
  have ht_le_KN : t⁻¹ ≤ K ^ N := by
    have hlogK_pos : 0 < Real.log K := Real.log_pos hK
    by_cases ht1 : 1 ≤ t
    · calc t⁻¹ ≤ 1 := inv_le_one_of_one_le₀ ht1
        _ ≤ K ^ N := one_le_pow₀ hK.le
    · push Not at ht1
      have hceil : Real.log (1 / t) / Real.log K ≤ (N : ℝ) :=
        le_trans (Nat.le_ceil _) (by exact_mod_cast le_max_right 1 _)
      have hlog : Real.log (t⁻¹) ≤ (N : ℝ) * Real.log K := by
        rw [← one_div]; exact (div_le_iff₀ hlogK_pos).mp hceil
      have h1 : t⁻¹ = Real.exp (Real.log (t⁻¹)) := (Real.exp_log (inv_pos.mpr ht0)).symm
      have h2 : K ^ N = Real.exp ((N : ℝ) * Real.log K) := by
        rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by linarith : 0 < K), mul_comm]
      rw [h1, h2]; exact Real.exp_le_exp.mpr hlog
  -- Pointwise level-decomposition bound for any `0 ≤ y ≤ K^N`.
  have hpt_decomp : ∀ y : ℝ, 0 ≤ y → y ≤ K ^ N →
      y * stretchedExpLogWeight c₂ ζ y ≤
        Real.exp (c₂ * L_K ^ ζ) * y +
          ∑ n ∈ Finset.Icc 1 (N - 1),
            Real.exp (c₂ * L_K ^ ζ * ((n : ℝ) + 1) ^ ζ) * (if K ^ n < y then y else 0) := by
    intro y hy_nn hy_top
    unfold stretchedExpLogWeight
    rw [max_eq_left hy_nn]
    have hsum_nn : 0 ≤ ∑ n ∈ Finset.Icc 1 (N - 1),
        Real.exp (c₂ * L_K ^ ζ * ((n : ℝ) + 1) ^ ζ) * (if K ^ n < y then y else 0) :=
      Finset.sum_nonneg fun _ _ => mul_nonneg (Real.exp_pos _).le (by split_ifs <;> linarith)
    by_cases hleK : y ≤ K
    · have hlog : Real.log (2 + y) ≤ L_K := Real.log_le_log (by linarith) (by linarith)
      have hexp := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (Real.log_nonneg (by linarith)) hlog hζ.le) hc2_pos.le)
      nlinarith [mul_le_mul_of_nonneg_left hexp hy_nn]
    · push Not at hleK
      let S := (Finset.Icc 1 (N - 1)).filter (fun n => K ^ n < y)
      have hS_ne : S.Nonempty := ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, by
        by_contra hlt; have hN1' : N = 1 := by omega
        rw [hN1', pow_one] at hy_top; linarith⟩, by simpa using hleK⟩⟩
      let n := S.max' hS_ne
      rcases Finset.mem_filter.mp (Finset.max'_mem S hS_ne) with ⟨hn_icc, hgt⟩
      have hle : y ≤ K ^ (n + 1) := by
        by_cases htop : n = N - 1
        · rw [show n + 1 = N by omega]; exact hy_top
        · by_contra hgt'; push Not at hgt'
          have hleN1 := (Finset.mem_Icc.mp hn_icc).2
          have := Finset.le_max' S (n + 1) (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hgt'⟩)
          omega
      have h2K : ∀ m : ℕ, 1 ≤ m → 2 + K ^ m ≤ (2 + K) ^ m := fun m hm => by
        induction m, hm using Nat.le_induction with
        | base => simp
        | succ m _ ih =>
          have h1 : (1 : ℝ) ≤ (2 + K) ^ m := one_le_pow₀ (by linarith)
          have h2 : K ^ m ≤ (2 + K) ^ m := pow_le_pow_left₀ (by linarith) (by linarith) m
          calc 2 + K ^ (m + 1) = 2 + K * K ^ m := by ring
            _ ≤ 2 * (2 + K) ^ m + K * (2 + K) ^ m := by nlinarith
            _ = (2 + K) ^ (m + 1) := by ring
      have hlog : Real.log (2 + y) ≤ ((n : ℝ) + 1) * L_K := by
        calc Real.log (2 + y) ≤ Real.log ((2 + K) ^ (n + 1)) :=
              Real.log_le_log (by linarith) (by linarith [h2K (n + 1) (Nat.succ_pos n)])
          _ = ((n + 1 : ℕ) : ℝ) * L_K := Real.log_pow (2 + K) (n + 1)
          _ = ((n : ℝ) + 1) * L_K := by push_cast; rfl
      have hrpow : (Real.log (2 + y)) ^ ζ ≤ L_K ^ ζ * ((n : ℝ) + 1) ^ ζ := by
        rw [mul_comm, ← Real.mul_rpow (by positivity : 0 ≤ (n : ℝ) + 1) hLK_pos.le]
        exact Real.rpow_le_rpow (Real.log_nonneg (by linarith)) hlog hζ.le
      have hexp : Real.exp (c₂ * (Real.log (2 + y)) ^ ζ) ≤ Real.exp (c₂ * L_K ^ ζ * ((n : ℝ) + 1) ^ ζ) :=
        Real.exp_le_exp.mpr (by rw [mul_assoc c₂]; exact mul_le_mul_of_nonneg_left hrpow hc2_pos.le)
      have hsingle : Real.exp (c₂ * L_K ^ ζ * ((n : ℝ) + 1) ^ ζ) * y ≤
          ∑ m ∈ Finset.Icc 1 (N - 1),
            Real.exp (c₂ * L_K ^ ζ * ((m : ℝ) + 1) ^ ζ) * (if K ^ m < y then y else 0) := by
        simpa [hgt] using Finset.single_le_sum
          (f := fun m : ℕ => Real.exp (c₂ * L_K ^ ζ * ((m : ℝ) + 1) ^ ζ) * (if K ^ m < y then y else 0))
          (fun _ _ => mul_nonneg (Real.exp_pos _).le (by split_ifs <;> linarith)) hn_icc
      nlinarith [mul_le_mul_of_nonneg_left hexp hy_nn, mul_nonneg (Real.exp_pos (c₂ * L_K ^ ζ)).le hy_nn]
  let q : Config3D → ℝ → ℝ := fun ω E => (torusRes3D L σ ω ((E : ℂ) + Complex.I * (t : ℂ)) u₀ u₀).im
  have hq_nn : ∀ ω E, 0 ≤ q ω E := fun ω E => torusRes3D_diag_im_nonneg L σ ω (by simp [ht0]) u₀
  have hq_top : ∀ ω E, q ω E ≤ K ^ N := fun ω E =>
    (torusRes3D_diag_im_le_inv L σ ω E ht0 u₀).trans ht_le_KN
  have hq_measE : ∀ ω, Measurable (fun E => q ω E) := fun ω =>
    (torusRes3D_diag_im_continuous L σ ω ht0 u₀).measurable
  -- Apply `hpt_decomp` inside `lintegral` over `E` and `ω`.
  let baseTerm : Config3D → ℝ≥0∞ := fun ω =>
    ∫⁻ E in Set.Ioo u v, ENNReal.ofReal (Real.exp (c₂ * L_K ^ ζ) * q ω E) ∂volume
  let lvlTerm : ℕ → Config3D → ℝ≥0∞ := fun n ω =>
    ∫⁻ E in Set.Ioo u v, ENNReal.ofReal (Real.exp (c₂ * L_K ^ ζ * ((n : ℝ) + 1) ^ ζ) *
      (if K ^ n < q ω E then q ω E else 0)) ∂volume
  have hbase_meas : Measurable baseTerm := by
    have hfac : baseTerm = (fun η => ∫⁻ E in Set.Ioo u v,
        ENNReal.ofReal (Real.exp (c₂ * L_K ^ ζ) *
          (torusRes3DOf L σ η ((E : ℂ) + Complex.I * (t : ℂ)) u₀ u₀).im) ∂volume) ∘ restrictTorus L := by
      funext ω; simp only [Function.comp_apply, baseTerm, q, torusRes3D_eq_of_restrictTorus]
    rw [hfac]; exact (measurable_of_torusConfig L _).comp (measurable_restrictTorus L)
  have hlvl_meas : ∀ n, Measurable (lvlTerm n) := fun n => by
    have hfac : lvlTerm n = (fun η => ∫⁻ E in Set.Ioo u v,
        ENNReal.ofReal (Real.exp (c₂ * L_K ^ ζ * ((n : ℝ) + 1) ^ ζ) *
          (if K ^ n < (torusRes3DOf L σ η ((E : ℂ) + Complex.I * (t : ℂ)) u₀ u₀).im
            then (torusRes3DOf L σ η ((E : ℂ) + Complex.I * (t : ℂ)) u₀ u₀).im else 0)) ∂volume) ∘
        restrictTorus L := by
      funext ω; simp only [Function.comp_apply, lvlTerm, q, torusRes3D_eq_of_restrictTorus]; rfl
    rw [hfac]; exact (measurable_of_torusConfig L _).comp (measurable_restrictTorus L)
  have hinner_le : ∀ ω,
      ∫⁻ E in Set.Ioo u v, ENNReal.ofReal (((1 / Real.pi) * q ω E) *
          stretchedExpLogWeight c₂ ζ ((1 / Real.pi) * q ω E)) ∂volume ≤
        baseTerm ω + ∑ n ∈ Finset.Icc 1 (N - 1), lvlTerm n ω := fun ω => by
    have h1 : ∀ E : ℝ, ENNReal.ofReal (((1 / Real.pi) * q ω E) *
          stretchedExpLogWeight c₂ ζ ((1 / Real.pi) * q ω E)) ≤
        ENNReal.ofReal (Real.exp (c₂ * L_K ^ ζ) * q ω E) +
          ∑ n ∈ Finset.Icc 1 (N - 1),
            ENNReal.ofReal (Real.exp (c₂ * L_K ^ ζ * ((n : ℝ) + 1) ^ ζ) *
              (if K ^ n < q ω E then q ω E else 0)) := fun E => by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun n _ =>
            mul_nonneg (Real.exp_pos _).le (by split_ifs <;> linarith [hq_nn ω E])),
        ← ENNReal.ofReal_add (mul_nonneg (Real.exp_pos _).le (hq_nn ω E))
          (Finset.sum_nonneg fun n _ => mul_nonneg (Real.exp_pos _).le (by split_ifs <;> linarith [hq_nn ω E]))]
      exact ENNReal.ofReal_le_ofReal
        ((orlicz_inv_pi_le c₂ ζ (q ω E) hc2_pos hζ (hq_nn ω E)).trans
          (hpt_decomp (q ω E) (hq_nn ω E) (hq_top ω E)))
    have hbaseE_meas : Measurable (fun E => ENNReal.ofReal (Real.exp (c₂ * L_K ^ ζ) * q ω E)) :=
      ENNReal.measurable_ofReal.comp (measurable_const.mul (hq_measE ω))
    have hlvlE_meas : ∀ n : ℕ, Measurable (fun E => ENNReal.ofReal
        (Real.exp (c₂ * L_K ^ ζ * ((n : ℝ) + 1) ^ ζ) * (if K ^ n < q ω E then q ω E else 0))) := fun n =>
      ENNReal.measurable_ofReal.comp (measurable_const.mul
        (Measurable.ite (measurableSet_lt measurable_const (hq_measE ω)) (hq_measE ω) measurable_const))
    calc ∫⁻ E in Set.Ioo u v, ENNReal.ofReal (((1 / Real.pi) * q ω E) *
            stretchedExpLogWeight c₂ ζ ((1 / Real.pi) * q ω E)) ∂volume
        ≤ ∫⁻ E in Set.Ioo u v, (ENNReal.ofReal (Real.exp (c₂ * L_K ^ ζ) * q ω E) +
            ∑ n ∈ Finset.Icc 1 (N - 1),
              ENNReal.ofReal (Real.exp (c₂ * L_K ^ ζ * ((n : ℝ) + 1) ^ ζ) *
                (if K ^ n < q ω E then q ω E else 0))) ∂volume := lintegral_mono h1
      _ = baseTerm ω + ∑ n ∈ Finset.Icc 1 (N - 1), lvlTerm n ω := by
          rw [lintegral_add_left hbaseE_meas, lintegral_finsetSum _ fun n _ => hlvlE_meas n]
  have hbase_bound : ∫⁻ ω, baseTerm ω ∂bernoulliMeasure3D ≤
      ENNReal.ofReal (Real.exp (c₂ * L_K ^ ζ) * Real.pi) := by
    have hω_le : ∀ ω, baseTerm ω ≤ ENNReal.ofReal (Real.exp (c₂ * L_K ^ ζ) * Real.pi) := fun ω => by
      dsimp only [baseTerm]
      have hmul_eq : ∀ E, ENNReal.ofReal (Real.exp (c₂ * L_K ^ ζ) * q ω E) =
          ENNReal.ofReal (Real.exp (c₂ * L_K ^ ζ)) * ENNReal.ofReal (q ω E) :=
        fun E => ENNReal.ofReal_mul (Real.exp_pos _).le
      simp_rw [hmul_eq]
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ENNReal.ofReal_mul (Real.exp_pos _).le]
      exact mul_le_mul_right (torusRes3D_diag_im_setLIntegral_le_pi L σ ω ht0 huv u₀) _
    calc ∫⁻ ω, baseTerm ω ∂bernoulliMeasure3D
        ≤ ∫⁻ _ω, ENNReal.ofReal (Real.exp (c₂ * L_K ^ ζ) * Real.pi) ∂bernoulliMeasure3D :=
          lintegral_mono hω_le
      _ = ENNReal.ofReal (Real.exp (c₂ * L_K ^ ζ) * Real.pi) := by simp
  have hlvl_bound : ∑ n ∈ Finset.Icc 1 (N - 1), ∫⁻ ω, lvlTerm n ω ∂bernoulliMeasure3D ≤
      ENNReal.ofReal (C * (2 * (Nat.factorial k : ℝ) / (c / 2) ^ k)) := by
    have hstep : ∀ n ∈ Finset.Icc 1 (N - 1),
        ∫⁻ ω, lvlTerm n ω ∂bernoulliMeasure3D ≤ ENNReal.ofReal (C * Real.exp (-(c / 2) * (n : ℝ) ^ ζ)) := fun n hn => by
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hn).1
      have h2n : ((n : ℝ) + 1) ^ ζ ≤ (2 : ℝ) ^ ζ * (n : ℝ) ^ ζ := by
        rw [← Real.mul_rpow zero_le_two (by linarith)]
        exact Real.rpow_le_rpow (by linarith) (by linarith) hζ.le
      have hcancel : c₂ * L_K ^ ζ * (2 : ℝ) ^ ζ = c / 2 := by
        dsimp only [c₂]; rw [Real.mul_rpow zero_le_two hLK_pos.le]
        have hne : (2 : ℝ) ^ ζ * L_K ^ ζ ≠ 0 :=
          mul_ne_zero (Real.rpow_pos_of_pos two_pos ζ).ne' (Real.rpow_pos_of_pos hLK_pos ζ).ne'
        field_simp [hne]
      have hexp_b : c₂ * L_K ^ ζ * ((n : ℝ) + 1) ^ ζ ≤ (c / 2) * (n : ℝ) ^ ζ := by
        calc c₂ * L_K ^ ζ * ((n : ℝ) + 1) ^ ζ
            ≤ c₂ * L_K ^ ζ * ((2 : ℝ) ^ ζ * (n : ℝ) ^ ζ) :=
              mul_le_mul_of_nonneg_left h2n (mul_nonneg hc2_pos.le (Real.rpow_nonneg hLK_pos.le ζ))
          _ = (c₂ * L_K ^ ζ * (2 : ℝ) ^ ζ) * (n : ℝ) ^ ζ := by ring
          _ = (c / 2) * (n : ℝ) ^ ζ := by rw [hcancel]
      have hpull : ∀ ω, lvlTerm n ω = ENNReal.ofReal (Real.exp (c₂ * L_K ^ ζ * ((n : ℝ) + 1) ^ ζ)) *
          ∫⁻ E in Set.Ioo u v, ENNReal.ofReal (if K ^ n < q ω E then q ω E else 0) ∂volume := fun ω => by
        dsimp only [lvlTerm]
        simp_rw [ENNReal.ofReal_mul (Real.exp_pos _).le]
        exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      simp_rw [hpull]
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      calc ENNReal.ofReal (Real.exp (c₂ * L_K ^ ζ * ((n : ℝ) + 1) ^ ζ)) *
              ∫⁻ ω, (∫⁻ E in Set.Ioo u v, ENNReal.ofReal (if K ^ n < q ω E then q ω E else 0) ∂volume)
                ∂bernoulliMeasure3D
          ≤ ENNReal.ofReal (Real.exp (c₂ * L_K ^ ζ * ((n : ℝ) + 1) ^ ζ)) *
              ENNReal.ofReal (C * Real.exp (-c * (n : ℝ) ^ ζ)) :=
            mul_le_mul_right (hTail n hn) _
        _ = ENNReal.ofReal (C * Real.exp (c₂ * L_K ^ ζ * ((n : ℝ) + 1) ^ ζ + -c * (n : ℝ) ^ ζ)) := by
            rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, Real.exp_add]; congr 1; ring
        _ ≤ ENNReal.ofReal (C * Real.exp (-(c / 2) * (n : ℝ) ^ ζ)) :=
            ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hC)
    calc ∑ n ∈ Finset.Icc 1 (N - 1), ∫⁻ ω, lvlTerm n ω ∂bernoulliMeasure3D
        ≤ ∑ n ∈ Finset.Icc 1 (N - 1), ENNReal.ofReal (C * Real.exp (-(c / 2) * (n : ℝ) ^ ζ)) :=
          Finset.sum_le_sum hstep
      _ = ENNReal.ofReal (C * ∑ n ∈ Finset.Icc 1 (N - 1), Real.exp (-(c / 2) * (n : ℝ) ^ ζ)) := by
          rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => mul_nonneg hC (Real.exp_pos _).le), ← Finset.mul_sum]
      _ ≤ ENNReal.ofReal (C * (2 * (Nat.factorial k : ℝ) / (c / 2) ^ k)) :=
          ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
            (stretched_exp_series_uniform_bound (half_pos hc) hζ (N - 1)) hC)
  calc ∫⁻ ω, (∫⁻ E in Set.Ioo u v, ENNReal.ofReal (((1 / Real.pi) * q ω E) *
          stretchedExpLogWeight c₂ ζ ((1 / Real.pi) * q ω E)) ∂volume) ∂bernoulliMeasure3D
      ≤ ∫⁻ ω, (baseTerm ω + ∑ n ∈ Finset.Icc 1 (N - 1), lvlTerm n ω) ∂bernoulliMeasure3D :=
        lintegral_mono hinner_le
    _ = (∫⁻ ω, baseTerm ω ∂bernoulliMeasure3D) +
          ∑ n ∈ Finset.Icc 1 (N - 1), ∫⁻ ω, lvlTerm n ω ∂bernoulliMeasure3D := by
        rw [lintegral_add_left hbase_meas, lintegral_finsetSum _ fun n _ => hlvl_meas n]
    _ ≤ ENNReal.ofReal (Real.exp (c₂ * L_K ^ ζ) * Real.pi) +
          ENNReal.ofReal (C * (2 * (Nat.factorial k : ℝ) / (c / 2) ^ k)) :=
        add_le_add hbase_bound hlvl_bound
    _ = ENNReal.ofReal M_orlicz := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]

/-- **Path A — Pointwise Stretched-Exp Tail ⇒ Uniform Orlicz Bound via `stretched_exp_level_summation`
and Tonelli/Fubini (`lintegral_lintegral_swap`):**
From `ℙ(Im R_L(E + i t)_{u₀ u₀} ≥ y) ≤ C * exp(-c * (log(2 + y))^(1 + η))` (for `η > 0`),
instantiates `AndersonTools.Traces.stretched_exp_level_summation` directly on the
finite-torus expectation functional `Φ_E` and integrates over `E ∈ Ioo u v` via `lintegral_lintegral_swap`. -/
theorem torus_expected_orlicz_of_pointwise_tail
    {c C η : ℝ} (hc : 0 < c) (hC : 0 ≤ C) (hη : 0 < η) :
    ∃ c₂ B_pt : ℝ, 0 < c₂ ∧ 0 ≤ B_pt ∧
    ∀ (L : ℕ) [NeZero L] (σ u v t : ℝ) (u₀ : Torus3D L),
      u ≤ v → 0 < t →
      (∀ E ∈ Set.Ioo u v, ∀ y : ℝ, 0 ≤ y →
        bernoulliMeasure3D {ω : Config3D |
          y ≤ (torusRes3D L σ ω ((E : ℂ) + Complex.I * (t : ℂ)) u₀ u₀).im} ≤
          ENNReal.ofReal (C * Real.exp (-c * (Real.log (2 + y)) ^ (1 + η)))) →
      ∫⁻ ω, (∫⁻ E in Set.Ioo u v,
          ENNReal.ofReal (((1 / Real.pi) * (torusRes3D L σ ω ((E : ℂ) + Complex.I * (t : ℂ)) u₀ u₀).im) *
            stretchedExpLogWeight c₂ 1 ((1 / Real.pi) * (torusRes3D L σ ω ((E : ℂ) + Complex.I * (t : ℂ)) u₀ u₀).im))
          ∂volume) ∂bernoulliMeasure3D ≤
        ENNReal.ofReal (B_pt * (v - u)) := by
  -- Use base K = 2, ζ = 1: exp(-c * (log(2 + 2^m))^(1 + η)) dominates 2^(m + 1) * exp(-m).
  let K : ℝ := 2
  have hK : 1 < K := by dsimp only [K]; norm_num
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  -- Find explicit threshold `R_thr` such that for all `x ≥ R_thr`, `2 * x ≤ c * x^(1 + η)`.
  let R_thr : ℝ := max 1 ((2 / c) ^ (1 / η))
  have hR_pos : 0 < R_thr := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hdom : ∀ x : ℝ, 0 ≤ x → 2 * x - c * x ^ (1 + η) ≤ 2 * R_thr := fun x hx => by
    by_cases hbig : R_thr ≤ x
    · have hx1 : 1 ≤ x := le_trans (le_max_left _ _) hbig
      have hx_pos : 0 < x := by linarith
      have hpow_ge : 2 / c ≤ x ^ η := by
        have h1 : (2 / c) ^ (1 / η) ≤ x := le_trans (le_max_right _ _) hbig
        have h2 := Real.rpow_le_rpow (Real.rpow_nonneg (by positivity) _) h1 hη.le
        rwa [← Real.rpow_mul (by positivity), one_div_mul_cancel hη.ne', Real.rpow_one] at h2
      have hcx : 2 * x ≤ c * x ^ (1 + η) := by
        rw [Real.rpow_add hx_pos, Real.rpow_one]
        have hmul := mul_le_mul_of_nonneg_left hpow_ge hc.le
        rw [mul_div_cancel₀ _ hc.ne'] at hmul
        nlinarith [mul_le_mul_of_nonneg_right hmul hx_pos.le]
      linarith
    · push Not at hbig
      have hnn : 0 ≤ c * x ^ (1 + η) := mul_nonneg hc.le (Real.rpow_nonneg hx _)
      linarith
  let C_shell : ℝ := 2 * C * Real.exp (2 * R_thr)
  have hCshell_nn : 0 ≤ C_shell := by dsimp only [C_shell]; positivity
  let c_tail : ℝ := Real.log 2 / 2
  have hctail_pos : 0 < c_tail := half_pos hlog2
  let k_ser : ℕ := Nat.ceil (2 / (1 : ℝ))
  let S_tail : ℝ := 2 * (Nat.factorial k_ser : ℝ) / c_tail ^ k_ser
  let C_lvl : ℝ := C_shell * S_tail
  have hClvl_nn : 0 ≤ C_lvl := by dsimp only [C_lvl, S_tail]; positivity
  let M₀ : ℝ := 2 + C_lvl
  let L_K : ℝ := Real.log (2 + K)
  let c₂ : ℝ := c_tail / (2 * (2 * L_K) ^ (1 : ℝ))
  let B_pt : ℝ := Real.exp (c₂ * L_K ^ (1 : ℝ)) * M₀ +
    C_lvl * (2 * (Nat.factorial k_ser : ℝ) / (c_tail / 2) ^ k_ser)
  have hLK_pos : 0 < L_K := Real.log_pos (by dsimp only [K]; norm_num)
  have hc2_pos : 0 < c₂ := div_pos hctail_pos (mul_pos two_pos (by rw [Real.rpow_one]; linarith))
  have hBpt_nn : 0 ≤ B_pt := by dsimp only [B_pt, M₀]; positivity
  refine ⟨c₂, B_pt, hc2_pos, hBpt_nn, fun L _ σ u v t u₀ huv ht0 htail => ?_⟩
  let N : ℕ := max 1 (Nat.ceil (Real.log (1 / t) / Real.log K))
  have hN1 : 1 ≤ N := le_max_left _ _
  have ht_le_KN : t⁻¹ ≤ K ^ N := by
    by_cases ht1 : 1 ≤ t
    · calc t⁻¹ ≤ 1 := inv_le_one_of_one_le₀ ht1
        _ ≤ K ^ N := one_le_pow₀ hK.le
    · push Not at ht1
      have hceil : Real.log (1 / t) / Real.log K ≤ (N : ℝ) :=
        le_trans (Nat.le_ceil _) (by exact_mod_cast le_max_right 1 _)
      have hlog : Real.log (t⁻¹) ≤ (N : ℝ) * Real.log K := by
        rw [← one_div]; exact (div_le_iff₀ hlog2).mp hceil
      have h1 : t⁻¹ = Real.exp (Real.log (t⁻¹)) := (Real.exp_log (inv_pos.mpr ht0)).symm
      have h2 : K ^ N = Real.exp ((N : ℝ) * Real.log K) := by
        rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by linarith : 0 < K), mul_comm]
      rw [h1, h2]; exact Real.exp_le_exp.mpr hlog
  -- Step 1: For every fixed `E ∈ Ioo u v`, instantiate `stretched_exp_level_summation` on `Φ`.
  let Φ : ((Torus3D L → Bool) → ℝ) → ℝ := fun f =>
    ∑ η : Torus3D L → Bool, (torusProductSpace L).prob η * f η
  have hΦ_mono : ∀ f g, (∀ η, f η ≤ g η) → Φ f ≤ Φ g := fun f g hfg =>
    Finset.sum_le_sum fun η _ => mul_le_mul_of_nonneg_left (hfg η) ((torusProductSpace L).prob_nonneg η)
  have hΦ_add : ∀ f g, Φ (fun η => f η + g η) = Φ f + Φ g := fun f g => by
    dsimp only [Φ]; simp_rw [mul_add, Finset.sum_add_distrib]
  have hΦ_smul : ∀ (r : ℝ) f, 0 ≤ r → Φ (fun η => r * f η) = r * Φ f := fun r f _ => by
    dsimp only [Φ]; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun η _ => by ring
  have hΦ_zero : Φ (fun _ => 0) = 0 := by simp [Φ]
  have hE_orlicz : ∀ E ∈ Set.Ioo u v,
      ∫⁻ ω, ENNReal.ofReal (((1 / Real.pi) * (torusRes3D L σ ω ((E : ℂ) + Complex.I * (t : ℂ)) u₀ u₀).im) *
          stretchedExpLogWeight c₂ 1 ((1 / Real.pi) * (torusRes3D L σ ω ((E : ℂ) + Complex.I * (t : ℂ)) u₀ u₀).im))
        ∂bernoulliMeasure3D ≤ ENNReal.ofReal B_pt := fun E hE => by
    let qE : (Torus3D L → Bool) → ℝ := fun η =>
      (torusRes3DOf L σ η ((E : ℂ) + Complex.I * (t : ℂ)) u₀ u₀).im
    have hqE_nn : ∀ η, 0 ≤ qE η := fun η => by
      dsimp only [qE]; rw [torusRes3DOf_eq_torusRes3D]
      exact torusRes3D_diag_im_nonneg L σ (extendTorus L η) (by simp [ht0]) u₀
    have hqE_top : ∀ η, qE η ≤ K ^ N := fun η => by
      dsimp only [qE]; rw [torusRes3DOf_eq_torusRes3D]
      exact (torusRes3D_diag_im_le_inv L σ (extendTorus L η) E ht0 u₀).trans ht_le_KN
    -- Shell tail probability in `torusProductSpace L`: `eventProb {qE ≥ y} ≤ C * exp(-c * (log(2+y))^(1+η))`.
    have hprob_ge : ∀ y : ℝ, 0 ≤ y →
        (torusProductSpace L).eventProb (Finset.univ.filter (fun η => y ≤ qE η)) ≤
          C * Real.exp (-c * (Real.log (2 + y)) ^ (1 + η)) := fun y hy => by
      have hpre : restrictTorus L ⁻¹' ((Finset.univ.filter (fun η => y ≤ qE η) : Finset _) : Set _) =
          {ω : Config3D | y ≤ (torusRes3D L σ ω ((E : ℂ) + Complex.I * (t : ℂ)) u₀ u₀).im} := by
        ext ω; simp [qE, torusRes3D_eq_of_restrictTorus]
      have h1 := htail E hE y hy
      rw [← hpre, bernoulliMeasure3D_preimage_restrictTorus] at h1
      exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hC (Real.exp_pos _).le)).mp h1
    -- Shell expectation bound: `Φ(if K^m < qE then qE else 0) ≤ C_lvl * exp(-c_tail * m)` for `m ≥ 0`.
    have hshell_bound : ∀ m : ℕ, 1 ≤ m →
        Φ (fun η => if K ^ m < qE η then qE η else 0) ≤ C_lvl * Real.exp (-c_tail * (m : ℝ) ^ (1 : ℝ)) := fun m hm => by
      -- Pointwise dyadic shell cover: `if K^m < y then y else 0 ≤ ∑ j ∈ Icc m (N-1), K^(j+1) * 1_{K^j ≤ y}`.
      have hcov : ∀ η : Torus3D L → Bool,
          (if K ^ m < qE η then qE η else 0) ≤
            ∑ j ∈ Finset.Icc m (N - 1), K ^ (j + 1) * (if K ^ j ≤ qE η then (1 : ℝ) else 0) := fun η => by
        by_cases hgt : K ^ m < qE η
        · rw [ite_eq_left hgt]
          let S := (Finset.Icc m (N - 1)).filter (fun j => K ^ j < qE η)
          have hS_ne : S.Nonempty := ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, by
            by_contra hlt; have : N ≤ m := by omega
            have hle_top := (hqE_top η).trans (pow_le_pow_right₀ hK.le this); linarith⟩, hgt⟩⟩
          let j := S.max' hS_ne
          rcases Finset.mem_filter.mp (Finset.max'_mem S hS_ne) with ⟨hj_icc, hj_gt⟩
          have hj_le : qE η ≤ K ^ (j + 1) := by
            by_cases htop : j = N - 1
            · rw [show j + 1 = N by omega]; exact hqE_top η
            · by_contra hgt'; push Not at hgt'
              rcases Finset.mem_Icc.mp hj_icc with ⟨hge_m, hleN1⟩
              have := Finset.le_max' S (j + 1)
                (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hgt'⟩)
              omega
          have hsingle : K ^ (j + 1) * (if K ^ j ≤ qE η then (1 : ℝ) else 0) ≤
              ∑ r ∈ Finset.Icc m (N - 1), K ^ (r + 1) * (if K ^ r ≤ qE η then (1 : ℝ) else 0) :=
            Finset.single_le_sum (f := fun r : ℕ => K ^ (r + 1) * (if K ^ r ≤ qE η then (1 : ℝ) else 0))
              (fun r _ => mul_nonneg (pow_nonneg (by positivity) _) (by split_ifs <;> norm_num)) hj_icc
          rw [ite_eq_left hj_gt.le, mul_one] at hsingle
          exact hj_le.trans hsingle
        · rw [ite_eq_right hgt]
          exact Finset.sum_nonneg fun r _ => mul_nonneg (pow_nonneg (by positivity) _) (by split_ifs <;> norm_num)
      have hΦ_sum : ∀ (s : Finset ℕ) (g : ℕ → (Torus3D L → Bool) → ℝ),
          Φ (fun η => ∑ r ∈ s, g r η) = ∑ r ∈ s, Φ (g r) := fun s g => by
        dsimp only [Φ]; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      have hterm : ∀ j ∈ Finset.Icc m (N - 1),
          K ^ (j + 1) * Φ (fun η => if K ^ j ≤ qE η then (1 : ℝ) else 0) ≤
            C_shell * Real.exp (-c_tail * (m : ℝ)) * Real.exp (-c_tail * (j : ℝ)) := fun j hj => by
        have hΦ_ind : Φ (fun η => if K ^ j ≤ qE η then (1 : ℝ) else 0) =
            (torusProductSpace L).eventProb (Finset.univ.filter (fun η => K ^ j ≤ qE η)) := by
          dsimp only [Φ, FiniteProductSpace.eventProb]
          simp only [mul_ite, mul_one, mul_zero, ← Finset.sum_filter]
        rw [hΦ_ind]
        have hpr := hprob_ge (K ^ j) (pow_nonneg (by positivity) j)
        have hlog_ge : (j : ℝ) * Real.log 2 ≤ Real.log (2 + K ^ j) := by
          rw [← Real.log_pow 2 j]
          exact Real.log_le_log (pow_pos two_pos j) (by dsimp only [K]; linarith)
        have hlog_nn : 0 ≤ Real.log (2 + K ^ j) := Real.log_nonneg (by linarith [pow_nonneg (by positivity : (0 : ℝ) ≤ K) j])
        have hstep_exp : K ^ (j + 1) * Real.exp (-c * (Real.log (2 + K ^ j)) ^ (1 + η)) ≤
            2 * Real.exp (2 * R_thr) * Real.exp (-(2 * c_tail) * (j : ℝ)) := by
          have hKj : K ^ j = Real.exp ((j : ℝ) * Real.log 2) := by
            dsimp only [K]; rw [← Real.rpow_natCast, Real.rpow_def_of_pos two_pos, mul_comm]
          have hdom_j := hdom (Real.log (2 + K ^ j)) hlog_nn
          have hcalc : (j : ℝ) * Real.log 2 + (-c * (Real.log (2 + K ^ j)) ^ (1 + η)) ≤
              2 * R_thr + (-(2 * c_tail) * (j : ℝ)) := by
            dsimp only [c_tail]; linarith
          calc K ^ (j + 1) * Real.exp (-c * (Real.log (2 + K ^ j)) ^ (1 + η))
              = 2 * (Real.exp ((j : ℝ) * Real.log 2) * Real.exp (-c * (Real.log (2 + K ^ j)) ^ (1 + η))) := by
                rw [pow_succ', hKj]; dsimp only [K]; ring
            _ = 2 * Real.exp ((j : ℝ) * Real.log 2 + -c * (Real.log (2 + K ^ j)) ^ (1 + η)) := by rw [Real.exp_add]
            _ ≤ 2 * Real.exp (2 * R_thr + (-(2 * c_tail) * (j : ℝ))) :=
                mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hcalc) zero_le_two
            _ = 2 * Real.exp (2 * R_thr) * Real.exp (-(2 * c_tail) * (j : ℝ)) := by rw [Real.exp_add]; ring
        have hmj : (m : ℝ) ≤ (j : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hj).1
        have hsplit : Real.exp (-(2 * c_tail) * (j : ℝ)) ≤
            Real.exp (-c_tail * (m : ℝ)) * Real.exp (-c_tail * (j : ℝ)) := by
          rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by nlinarith)
        calc K ^ (j + 1) * (torusProductSpace L).eventProb (Finset.univ.filter (fun η => K ^ j ≤ qE η))
            ≤ K ^ (j + 1) * (C * Real.exp (-c * (Real.log (2 + K ^ j)) ^ (1 + η))) :=
              mul_le_mul_of_nonneg_left hpr (pow_nonneg (by positivity) _)
          _ = C * (K ^ (j + 1) * Real.exp (-c * (Real.log (2 + K ^ j)) ^ (1 + η))) := by ring
          _ ≤ C * (2 * Real.exp (2 * R_thr) * Real.exp (-(2 * c_tail) * (j : ℝ))) :=
              mul_le_mul_of_nonneg_left hstep_exp hC
          _ = C_shell * Real.exp (-(2 * c_tail) * (j : ℝ)) := by dsimp only [C_shell]; ring
          _ ≤ C_shell * (Real.exp (-c_tail * (m : ℝ)) * Real.exp (-c_tail * (j : ℝ))) :=
              mul_le_mul_of_nonneg_left hsplit hCshell_nn
          _ = C_shell * Real.exp (-c_tail * (m : ℝ)) * Real.exp (-c_tail * (j : ℝ)) := by ring
      have hsub_Icc : Finset.Icc m (N - 1) ⊆ Finset.Icc 1 (N - 1) :=
        Finset.Icc_subset_Icc hm le_rfl
      calc Φ (fun η => if K ^ m < qE η then qE η else 0)
          ≤ Φ (fun η => ∑ j ∈ Finset.Icc m (N - 1), K ^ (j + 1) * (if K ^ j ≤ qE η then (1 : ℝ) else 0)) :=
            hΦ_mono _ _ hcov
        _ = ∑ j ∈ Finset.Icc m (N - 1), K ^ (j + 1) * Φ (fun η => if K ^ j ≤ qE η then (1 : ℝ) else 0) := by
            rw [hΦ_sum]; exact Finset.sum_congr rfl fun j _ => hΦ_smul _ _ (pow_nonneg (by positivity) _)
        _ ≤ ∑ j ∈ Finset.Icc m (N - 1), C_shell * Real.exp (-c_tail * (m : ℝ)) * Real.exp (-c_tail * (j : ℝ)) :=
            Finset.sum_le_sum hterm
        _ = C_shell * Real.exp (-c_tail * (m : ℝ)) * ∑ j ∈ Finset.Icc m (N - 1), Real.exp (-c_tail * (j : ℝ) ^ (1 : ℝ)) := by
            rw [← Finset.mul_sum]; congr 1; exact Finset.sum_congr rfl fun j _ => by rw [Real.rpow_one]
        _ ≤ C_shell * Real.exp (-c_tail * (m : ℝ)) * ∑ j ∈ Finset.Icc 1 (N - 1), Real.exp (-c_tail * (j : ℝ) ^ (1 : ℝ)) :=
            mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum_of_subset_of_nonneg hsub_Icc fun _ _ _ => (Real.exp_pos _).le)
              (mul_nonneg hCshell_nn (Real.exp_pos _).le)
        _ ≤ C_shell * Real.exp (-c_tail * (m : ℝ)) * S_tail :=
            mul_le_mul_of_nonneg_left (stretched_exp_series_uniform_bound hctail_pos zero_lt_one (N - 1))
              (mul_nonneg hCshell_nn (Real.exp_pos _).le)
        _ = C_lvl * Real.exp (-c_tail * (m : ℝ) ^ (1 : ℝ)) := by rw [Real.rpow_one]; dsimp only [C_lvl]; ring
    have hM0_bound : Φ qE ≤ M₀ := by
      have hsplit : ∀ η, qE η ≤ 2 + (if K ^ 1 < qE η then qE η else 0) := fun η => by
        by_cases h2 : K ^ 1 < qE η
        · rw [ite_eq_left h2]; linarith
        · rw [ite_eq_right h2]; dsimp only [K] at h2; linarith
      have h1 := hΦ_mono _ _ hsplit
      rw [hΦ_add, show Φ (fun _ => (2 : ℝ)) = 2 by
        dsimp only [Φ]; rw [← Finset.sum_mul, (torusProductSpace L).sum_prob_eq_one, one_mul]] at h1
      have h2 : Φ (fun η => if K ^ 1 < qE η then qE η else 0) ≤ C_lvl := by
        have h2a := hshell_bound 1 le_rfl
        rw [Nat.cast_one, Real.one_rpow, mul_one] at h2a
        have h2b : C_lvl * Real.exp (-c_tail) ≤ C_lvl * 1 :=
          mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr (by linarith)) hClvl_nn
        linarith
      dsimp only [M₀]; linarith
    -- Invoke `AndersonTools.Traces.stretched_exp_level_summation` DIRECTLY on `Φ`!
    have hsum_thm := (stretched_exp_level_summation Φ hΦ_mono hΦ_add hΦ_smul hΦ_zero qE
      hK zero_lt_one hctail_pos hClvl_nn hN1 hqE_nn hqE_top hM0_bound
      (fun n hn => hshell_bound n (Finset.mem_Icc.mp hn).1)).2
    have hpt_le : ∀ ω : Config3D,
        ENNReal.ofReal (((1 / Real.pi) * (torusRes3D L σ ω ((E : ℂ) + Complex.I * (t : ℂ)) u₀ u₀).im) *
          stretchedExpLogWeight c₂ 1 ((1 / Real.pi) * (torusRes3D L σ ω ((E : ℂ) + Complex.I * (t : ℂ)) u₀ u₀).im)) ≤
        ENNReal.ofReal (qE (restrictTorus L ω) *
          Real.exp (c₂ * (Real.log (2 + qE (restrictTorus L ω))) ^ (1 : ℝ))) := fun ω => by
      apply ENNReal.ofReal_le_ofReal
      have hqeq : (torusRes3D L σ ω ((E : ℂ) + Complex.I * (t : ℂ)) u₀ u₀).im = qE (restrictTorus L ω) := by
        simp [qE, torusRes3D_eq_of_restrictTorus]
      rw [hqeq]
      have h1 := orlicz_inv_pi_le c₂ 1 (qE (restrictTorus L ω)) hc2_pos zero_lt_one (hqE_nn _)
      simpa only [stretchedExpLogWeight, max_eq_left (hqE_nn _)] using h1
    calc ∫⁻ ω, ENNReal.ofReal (((1 / Real.pi) * (torusRes3D L σ ω ((E : ℂ) + Complex.I * (t : ℂ)) u₀ u₀).im) *
            stretchedExpLogWeight c₂ 1 ((1 / Real.pi) * (torusRes3D L σ ω ((E : ℂ) + Complex.I * (t : ℂ)) u₀ u₀).im))
            ∂bernoulliMeasure3D
        ≤ ∫⁻ ω, ENNReal.ofReal (qE (restrictTorus L ω) *
            Real.exp (c₂ * (Real.log (2 + qE (restrictTorus L ω))) ^ (1 : ℝ))) ∂bernoulliMeasure3D :=
          lintegral_mono hpt_le
      _ = ENNReal.ofReal (Φ (fun η => qE η * Real.exp (c₂ * (Real.log (2 + qE η)) ^ (1 : ℝ)))) :=
          lintegral_ofReal_comp_restrictTorus L
            (fun η => qE η * Real.exp (c₂ * (Real.log (2 + qE η)) ^ (1 : ℝ)))
            (fun η => mul_nonneg (hqE_nn η) (Real.exp_pos _).le)
      _ ≤ ENNReal.ofReal B_pt := ENNReal.ofReal_le_ofReal hsum_thm
  -- Step 2: Swap `∫⁻ ω, ∫⁻ E in Ioo u v` via Tonelli/Fubini (`lintegral_lintegral_swap`).
  let kern : (Torus3D L → Bool) → ℝ → ℝ≥0∞ := fun η E =>
    ENNReal.ofReal (((1 / Real.pi) * (torusRes3DOf L σ η ((E : ℂ) + Complex.I * (t : ℂ)) u₀ u₀).im) *
      stretchedExpLogWeight c₂ 1 ((1 / Real.pi) * (torusRes3DOf L σ η ((E : ℂ) + Complex.I * (t : ℂ)) u₀ u₀).im))
  have hkern_meas : ∀ η, Measurable (kern η) := fun η => by
    have hq_c : Continuous (fun E : ℝ => (torusRes3DOf L σ η ((E : ℂ) + Complex.I * (t : ℂ)) u₀ u₀).im) := by
      have heq : (fun E : ℝ => (torusRes3DOf L σ η ((E : ℂ) + Complex.I * (t : ℂ)) u₀ u₀).im) =
          fun E : ℝ => (torusRes3D L σ (extendTorus L η) ((E : ℂ) + Complex.I * (t : ℂ)) u₀ u₀).im :=
        funext fun E => by rw [torusRes3DOf_eq_torusRes3D]
      rw [heq]; exact torusRes3D_diag_im_continuous L σ (extendTorus L η) ht0 u₀
    have hq_scaled : Continuous (fun E : ℝ =>
        (1 / Real.pi) * (torusRes3DOf L σ η ((E : ℂ) + Complex.I * (t : ℂ)) u₀ u₀).im) :=
      continuous_const.mul hq_c
    have hW_c : Continuous (fun y : ℝ => stretchedExpLogWeight c₂ 1 y) := by
      unfold stretchedExpLogWeight
      exact Real.continuous_exp.comp (continuous_const.mul
        (((continuous_const.add (continuous_id.max continuous_const)).log
          (fun y => by dsimp only [Pi.add_apply, id_eq]; linarith [le_max_right y 0])).rpow_const
          fun _ => Or.inr zero_le_one))
    exact ENNReal.measurable_ofReal.comp (hq_scaled.mul (hW_c.comp hq_scaled)).measurable
  have hjoint_meas : Measurable (fun p : Config3D × ℝ => kern (restrictTorus L p.1) p.2) :=
    measurable_uncurry_of_restrictTorus L kern hkern_meas
  have hswap : ∫⁻ ω, (∫⁻ E in Set.Ioo u v, kern (restrictTorus L ω) E ∂volume) ∂bernoulliMeasure3D =
      ∫⁻ E in Set.Ioo u v, (∫⁻ ω, kern (restrictTorus L ω) E ∂bernoulliMeasure3D) ∂volume :=
    lintegral_lintegral_swap hjoint_meas.aemeasurable
  have hrew : ∫⁻ ω, (∫⁻ E in Set.Ioo u v,
        ENNReal.ofReal (((1 / Real.pi) * (torusRes3D L σ ω ((E : ℂ) + Complex.I * (t : ℂ)) u₀ u₀).im) *
          stretchedExpLogWeight c₂ 1 ((1 / Real.pi) * (torusRes3D L σ ω ((E : ℂ) + Complex.I * (t : ℂ)) u₀ u₀).im))
        ∂volume) ∂bernoulliMeasure3D =
      ∫⁻ E in Set.Ioo u v, (∫⁻ ω, kern (restrictTorus L ω) E ∂bernoulliMeasure3D) ∂volume := by
    simpa only [kern, torusRes3D_eq_of_restrictTorus] using hswap
  rw [hrew]
  calc ∫⁻ E in Set.Ioo u v, (∫⁻ ω, kern (restrictTorus L ω) E ∂bernoulliMeasure3D) ∂volume
      ≤ ∫⁻ _E in Set.Ioo u v, ENNReal.ofReal B_pt ∂volume :=
        setLIntegral_mono_ae' measurableSet_Ioo (ae_of_all _ fun E hE => by
          simpa only [kern, ← torusRes3D_eq_of_restrictTorus] using hE_orlicz E hE)
    _ = ENNReal.ofReal B_pt * volume (Set.Ioo u v) := setLIntegral_const _ _
    _ = ENNReal.ofReal (B_pt * (v - u)) := by
        rw [Real.volume_Ioo, ENNReal.ofReal_mul hBpt_nn]

/-!
================================================================================
## Section 5: Fatou Subsequence Extraction & Master Pure AC Theorems

================================================================================
-/

/-- Extract a strictly increasing subsequence `φ : ℕ → ℕ` from a frequently-true predicate on `ℕ`. -/
private lemma exists_strictMono_of_frequently {P : ℕ → Prop} (hP : ∃ᶠ m in atTop, P m) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ k : ℕ, P (φ k) := by
  have hunb : ∀ N : ℕ, ∃ m : ℕ, N ≤ m ∧ P m := Filter.frequently_atTop.mp hP
  let next : ℕ → ℕ := fun N => (hunb N).choose
  have hnext_ge : ∀ N, N ≤ next N := fun N => (hunb N).choose_spec.1
  have hnext_P : ∀ N, P (next N) := fun N => (hunb N).choose_spec.2
  let φ : ℕ → ℕ := Nat.rec (next 0) (fun _ prev => next (prev + 1))
  have hstep : ∀ k, φ k < φ (k + 1) := fun k => Nat.lt_of_lt_of_le (Nat.lt_succ_self (φ k)) (hnext_ge (φ k + 1))
  refine ⟨φ, strictMono_nat_of_lt_succ hstep, fun k => ?_⟩
  cases k with
  | zero => exact hnext_P 0
  | succ k => exact hnext_P (φ k + 1)

/-- **Fatou Subsequence Bridge to `spectralMeasure_singularPart_eq_zero_of_torus_orlicz`:**
From a uniform-in-`m` expected stretched-exp Orlicz bound at site `x`, Fatou's lemma
(`lintegral_liminf_le`) yields a sample-dependent subsequence for almost every `ω` along which
`spectralMeasure_singularPart_eq_zero_of_torus_orlicz` proves purely AC spectrum on open `I`. -/
theorem ae_pure_ac_site_of_expected_torus_orlicz
    (σ : ℝ) (x : Site3D)
    (L : ℕ → ℕ) [∀ m, NeZero (L m)] (hL : ∀ m, 8 ≤ L m)
    (t : ℕ → ℝ) (ht_pos : ∀ m, 0 < t m) (ht_zero : Tendsto t atTop (𝓝 0))
    (hvanish : Tendsto (fun m => (t m)⁻¹ ^ 2 * Real.exp (-(1 / 192 : ℝ) * t m * (L m : ℝ)))
      atTop (𝓝 0))
    {I : Set ℝ} (hI : IsOpen I) {c ζ M : ℝ} (hc : 0 < c) (hζ : 0 < ζ)
    (hexp : ∀ m : ℕ,
      let qm := fun (ω : Config3D) (E : ℝ) => (1 / Real.pi) *
        (torusRes3D (L m) σ ω ((E : ℂ) + Complex.I * (t m : ℂ))
          (projTorus (L m) x) (projTorus (L m) x)).im
      ∫⁻ ω, (∫⁻ E in I, ENNReal.ofReal (qm ω E * stretchedExpLogWeight c ζ (qm ω E)) ∂volume)
        ∂bernoulliMeasure3D ≤ ENNReal.ofReal M) :
    ∀ᵐ ω ∂bernoulliMeasure3D,
      IsPurelyACOn (spectralMeasure σ ω x) I ∧ (spectralMeasure σ ω x).singularPart volume I = 0 := by
  let F : ℕ → Config3D → ℝ≥0∞ := fun m ω =>
    let qm := fun E : ℝ => (1 / Real.pi) *
      (torusRes3D (L m) σ ω ((E : ℂ) + Complex.I * (t m : ℂ))
        (projTorus (L m) x) (projTorus (L m) x)).im
    ∫⁻ E in I, ENNReal.ofReal (qm E * stretchedExpLogWeight c ζ (qm E)) ∂volume
  have hF_meas : ∀ m : ℕ, Measurable (F m) := fun m => by
    let F_fin : (Torus3D (L m) → Bool) → ℝ≥0∞ := fun η =>
      let qm := fun E : ℝ => (1 / Real.pi) *
        (torusRes3DOf (L m) σ η ((E : ℂ) + Complex.I * (t m : ℂ))
          (projTorus (L m) x) (projTorus (L m) x)).im
      ∫⁻ E in I, ENNReal.ofReal (qm E * stretchedExpLogWeight c ζ (qm E)) ∂volume
    have heq : F m = F_fin ∘ restrictTorus (L m) := by
      funext ω; simp only [Function.comp_apply, F, F_fin, torusRes3D_eq_of_restrictTorus]
    rw [heq]; exact (measurable_of_torusConfig (L m) F_fin).comp (measurable_restrictTorus (L m))
  have hfatou : ∫⁻ ω, Filter.liminf (fun m => F m ω) atTop ∂bernoulliMeasure3D ≤ ENNReal.ofReal M := by
    calc ∫⁻ ω, Filter.liminf (fun m => F m ω) atTop ∂bernoulliMeasure3D
        ≤ Filter.liminf (fun m => ∫⁻ ω, F m ω ∂bernoulliMeasure3D) atTop :=
          MeasureTheory.lintegral_liminf_le hF_meas
      _ ≤ ENNReal.ofReal M :=
          Filter.liminf_le_of_le (by isBoundedDefault) fun b hb => by
            obtain ⟨m, hm⟩ := hb.exists
            exact le_trans hm (hexp m)
  have hae_fin : ∀ᵐ ω ∂bernoulliMeasure3D, Filter.liminf (fun m => F m ω) atTop < ⊤ :=
    ae_lt_top (Measurable.liminf hF_meas) (lt_of_le_of_lt hfatou ENNReal.ofReal_lt_top).ne
  filter_upwards [hae_fin] with ω hω_fin
  let M_ω : ℝ := (Filter.liminf (fun m => F m ω) atTop).toReal + 1
  have hMω_nn : 0 ≤ M_ω := by dsimp only [M_ω]; positivity
  have hlt_Mω : Filter.liminf (fun m => F m ω) atTop < ENNReal.ofReal M_ω := by
    have h1 : Filter.liminf (fun m => F m ω) atTop =
        ENNReal.ofReal (Filter.liminf (fun m => F m ω) atTop).toReal :=
      (ENNReal.ofReal_toReal hω_fin.ne).symm
    rw [h1]
    exact (ENNReal.ofReal_lt_ofReal_iff (by dsimp only [M_ω]; positivity)).mpr
      (by dsimp only [M_ω]; linarith)
  have hfreq : ∃ᶠ m in atTop, F m ω < ENNReal.ofReal M_ω :=
    Filter.frequently_lt_of_liminf_lt (by isBoundedDefault) hlt_Mω
  obtain ⟨φ, hφ_mono, hφ_lt⟩ := exists_strictMono_of_frequently hfreq
  have : ∀ k : ℕ, NeZero (L (φ k)) := fun k => inferInstance
  exact spectralMeasure_singularPart_eq_zero_of_torus_orlicz σ ω x
    (fun k => L (φ k)) (fun k => hL (φ k))
    (fun k => t (φ k)) (fun k => ht_pos (φ k))
    (ht_zero.comp hφ_mono.tendsto_atTop) (hvanish.comp hφ_mono.tendsto_atTop)
    hI hc hζ hMω_nn (fun k => (hφ_lt k).le)

/-- **All-Sites Pure AC & Full Spectrum from Expected Origin Orlicz Bound:**
Promotes the expected stretched-exp Orlicz bound at the single torus origin `0 : Torus3D (L m)`
to ALL sites `x : Site3D` via torus translation invariance + countable intersection (`ae_all_iff`),
and combines with `Anderson3D.Operator.ae_full_spectrum_open_interval`. -/
theorem ae_pure_ac_all_sites_and_full_spectrum_of_expected_torus_orlicz
    (σ : ℝ) (hσ0 : 0 < σ) (hσ6 : σ < 6) {u v : ℝ} (hu : -6 + σ ≤ u) (hv : v ≤ 6 + σ)
    (L : ℕ → ℕ) [∀ m, NeZero (L m)] (hL : ∀ m, 8 ≤ L m)
    (t : ℕ → ℝ) (ht_pos : ∀ m, 0 < t m) (ht_zero : Tendsto t atTop (𝓝 0))
    (hvanish : Tendsto (fun m => (t m)⁻¹ ^ 2 * Real.exp (-(1 / 192 : ℝ) * t m * (L m : ℝ)))
      atTop (𝓝 0))
    {c ζ M : ℝ} (hc : 0 < c) (hζ : 0 < ζ)
    (hexp0 : ∀ m : ℕ,
      let qm := fun (ω : Config3D) (E : ℝ) => (1 / Real.pi) *
        (torusRes3D (L m) σ ω ((E : ℂ) + Complex.I * (t m : ℂ)) 0 0).im
      ∫⁻ ω, (∫⁻ E in Set.Ioo u v, ENNReal.ofReal (qm ω E * stretchedExpLogWeight c ζ (qm ω E)) ∂volume)
        ∂bernoulliMeasure3D ≤ ENNReal.ofReal M) :
    ∀ᵐ ω ∂bernoulliMeasure3D,
      (∀ x : Site3D, (spectralMeasure σ ω x).singularPart volume (Set.Ioo u v) = 0) ∧
      (∀ c' d' : ℝ, u ≤ c' → c' < d' → d' ≤ v →
        ∃ x : Site3D, 0 < spectralMeasure σ ω x (Set.Ioo c' d')) := by
  have hall_sites : ∀ᵐ ω ∂bernoulliMeasure3D,
      ∀ x : Site3D, (spectralMeasure σ ω x).singularPart volume (Set.Ioo u v) = 0 := by
    rw [ae_all_iff]
    intro x
    have hexp_x : ∀ m : ℕ,
        let qm := fun (ω : Config3D) (E : ℝ) => (1 / Real.pi) *
          (torusRes3D (L m) σ ω ((E : ℂ) + Complex.I * (t m : ℂ))
            (projTorus (L m) x) (projTorus (L m) x)).im
        ∫⁻ ω, (∫⁻ E in Set.Ioo u v, ENNReal.ofReal (qm ω E * stretchedExpLogWeight c ζ (qm ω E)) ∂volume)
          ∂bernoulliMeasure3D ≤ ENNReal.ofReal M := fun m => by
      let G : (ℝ → ℝ) → ℝ≥0∞ := fun f =>
        ∫⁻ E in Set.Ioo u v,
          ENNReal.ofReal (((1 / Real.pi) * f E) * stretchedExpLogWeight c ζ ((1 / Real.pi) * f E)) ∂volume
      have hinv := torus_diag_expectation_invariant (L m) σ (ht_pos m) G (projTorus (L m) x) 0
      simpa only [G] using hinv.le.trans (hexp0 m)
    filter_upwards [ae_pure_ac_site_of_expected_torus_orlicz σ x L hL t ht_pos ht_zero hvanish
      isOpen_Ioo hc hζ hexp_x] with ω hω
    exact hω.2
  filter_upwards [hall_sites, ae_full_spectrum_open_interval σ hσ0 hσ6] with ω hsing hfull
  exact ⟨hsing, fun c' d' hc' hcd' hd' => hfull c' d' (le_trans hu hc') hcd' (le_trans hd' hv)⟩

/-- **Master Theorem 1 — Pointwise Stretched-Exp Tail ⇒ Almost-Sure Pure AC & Full Spectrum
on `I = (u, v)`:**
Given the Stage-1 finite-torus stretched-exp pointwise tail bound on `torusRes3D (L m) σ ω (E + I * t m)`
for a sequence `(L m, t m)` with `t m → 0⁺` and `(t m)⁻² exp(-(1/192) t m L m) → 0`, proves almost surely
under `bernoulliMeasure3D` that every site spectral measure has zero singular part on `(u, v)` and
every nonempty open subinterval `(c', d') ⊆ (u, v)` carries positive spectral mass. -/
theorem ae_pure_ac_and_full_spectrum_of_pointwise_tail
    (σ : ℝ) (hσ0 : 0 < σ) (hσ6 : σ < 6) {u v : ℝ} (hu : -6 + σ ≤ u) (huv : u ≤ v) (hv : v ≤ 6 + σ)
    (L : ℕ → ℕ) [∀ m, NeZero (L m)] (hL : ∀ m, 8 ≤ L m)
    (t : ℕ → ℝ) (ht_pos : ∀ m, 0 < t m) (ht_zero : Tendsto t atTop (𝓝 0))
    (hvanish : Tendsto (fun m => (t m)⁻¹ ^ 2 * Real.exp (-(1 / 192 : ℝ) * t m * (L m : ℝ)))
      atTop (𝓝 0))
    {c C η : ℝ} (hc : 0 < c) (hC : 0 ≤ C) (hη : 0 < η)
    (htail : ∀ m : ℕ, ∀ E ∈ Set.Ioo u v, ∀ y : ℝ, 0 ≤ y →
      bernoulliMeasure3D {ω : Config3D |
        y ≤ (torusRes3D (L m) σ ω ((E : ℂ) + Complex.I * (t m : ℂ)) 0 0).im} ≤
        ENNReal.ofReal (C * Real.exp (-c * (Real.log (2 + y)) ^ (1 + η)))) :
    ∀ᵐ ω ∂bernoulliMeasure3D,
      (∀ x : Site3D, (spectralMeasure σ ω x).singularPart volume (Set.Ioo u v) = 0) ∧
      (∀ c' d' : ℝ, u ≤ c' → c' < d' → d' ≤ v →
        ∃ x : Site3D, 0 < spectralMeasure σ ω x (Set.Ioo c' d')) := by
  obtain ⟨c₂, _, hc2_pos, _, horlicz⟩ := torus_expected_orlicz_of_pointwise_tail hc hC hη
  exact ae_pure_ac_all_sites_and_full_spectrum_of_expected_torus_orlicz
    σ hσ0 hσ6 hu hv L hL t ht_pos ht_zero hvanish hc2_pos zero_lt_one
    (fun m => horlicz (L m) σ u v (t m) 0 huv (ht_pos m) (htail m))

/-- **Master Theorem 2 — Energy-Integrated Stretched-Exp Level Tail
⇒ Almost-Sure Pure AC & Full Spectrum on `I = (u, v)`:**
Requires no pointwise-in-energy tail assumption; accepts directly the
integrated tail bound with any `0 < ζ`! -/
theorem ae_pure_ac_and_full_spectrum_of_integrated_level_tail
    (σ : ℝ) (hσ0 : 0 < σ) (hσ6 : σ < 6) {u v : ℝ} (hu : -6 + σ ≤ u) (huv : u ≤ v) (hv : v ≤ 6 + σ)
    (L : ℕ → ℕ) [∀ m, NeZero (L m)] (hL : ∀ m, 8 ≤ L m)
    (t : ℕ → ℝ) (ht_pos : ∀ m, 0 < t m) (ht_zero : Tendsto t atTop (𝓝 0))
    (hvanish : Tendsto (fun m => (t m)⁻¹ ^ 2 * Real.exp (-(1 / 192 : ℝ) * t m * (L m : ℝ)))
      atTop (𝓝 0))
    {K ζ c C : ℝ} (hK : 1 < K) (hζ : 0 < ζ) (hc : 0 < c) (hC : 0 ≤ C)
    (hTail : ∀ m : ℕ,
      let N := max 1 (Nat.ceil (Real.log (1 / t m) / Real.log K))
      ∀ n ∈ Finset.Icc 1 (N - 1),
        ∫⁻ ω, (∫⁻ E in Set.Ioo u v,
          ENNReal.ofReal (if K ^ n < (torusRes3D (L m) σ ω ((E : ℂ) + Complex.I * (t m : ℂ)) 0 0).im
            then (torusRes3D (L m) σ ω ((E : ℂ) + Complex.I * (t m : ℂ)) 0 0).im else 0) ∂volume)
          ∂bernoulliMeasure3D ≤ ENNReal.ofReal (C * Real.exp (-c * (n : ℝ) ^ ζ))) :
    ∀ᵐ ω ∂bernoulliMeasure3D,
      (∀ x : Site3D, (spectralMeasure σ ω x).singularPart volume (Set.Ioo u v) = 0) ∧
      (∀ c' d' : ℝ, u ≤ c' → c' < d' → d' ≤ v →
        ∃ x : Site3D, 0 < spectralMeasure σ ω x (Set.Ioo c' d')) := by
  let L_K : ℝ := Real.log (2 + K)
  let c₂ : ℝ := c / (2 * (2 * L_K) ^ ζ)
  have hLK_pos : 0 < L_K := Real.log_pos (by linarith)
  have hc2_pos : 0 < c₂ := div_pos hc (mul_pos two_pos (Real.rpow_pos_of_pos (by linarith) ζ))
  exact ae_pure_ac_all_sites_and_full_spectrum_of_expected_torus_orlicz
    σ hσ0 hσ6 hu hv L hL t ht_pos ht_zero hvanish hc2_pos hζ fun m =>
      (torus_expected_orlicz_of_integrated_level_tail (L m) σ huv (ht_pos m) hK hζ hc hC 0 (hTail m)).2.2

/-- **Master Theorem 3 — Full End-to-End Clearing-Mask to Pure AC & Full Spectrum:**

Wires the finite-torus endpoint active-set & omission-mask decomposition `(A, d, U, V, Y)` at each
horizon `(L m, t m)` directly through `active_column_G_bound_no_symmetry` →
`compressed_resolvent_peak_mass` → `independent_omission_absorption` → Fatou →
`spectralMeasure_singularPart_eq_zero_of_torus_orlicz` → `ae_full_spectrum_open_interval`. -/
theorem ae_pure_ac_and_full_spectrum_of_torus_omission_masks
    (σ : ℝ) (hσ0 : 0 < σ) (hσ6 : σ < 6) {u v : ℝ} (hu : -6 + σ ≤ u) (huv : u ≤ v) (hv : v ≤ 6 + σ)
    (L : ℕ → ℕ) [∀ m, NeZero (L m)] (hL : ∀ m, 8 ≤ L m)
    (t : ℕ → ℝ) (ht_pos : ∀ m, 0 < t m) (ht_le1 : ∀ m, t m ≤ 1) (ht_zero : Tendsto t atTop (𝓝 0))
    (hvanish : Tendsto (fun m => (t m)⁻¹ ^ 2 * Real.exp (-(1 / 192 : ℝ) * t m * (L m : ℝ)))
      atTop (𝓝 0))
    {c_W C_W C_U c₁ C_Y c_Y C_vol ζ θ : ℝ} {n₀ : ℕ}
    (hcW : 0 < c_W) (hCW : 0 ≤ C_W) (hCU : 0 ≤ C_U) (hn0 : 1 ≤ n₀)
    (hc1_pos : 0 < c₁) (hc1K : c₁ * Real.log (torusPeakBaseInterval σ u v C_W c_W C_U) ≤ 1 / 4)
    (hCY : 0 ≤ C_Y) (hcY : 0 < c_Y) (hCvol : 0 ≤ C_vol)
    (hζ0 : 0 < ζ) (hζ1 : ζ ≤ 1) (hθ : 0 < θ)
    (hMask : ∀ m : ℕ, ∀ n : ℕ, n₀ ≤ n → (n : ℝ) ≤ c₁ * Real.log (1 / t m) →
      ∃ (Aux : Type) (_ : Fintype Aux)
        (w : (Torus3D (L m) → Bool) → Aux → ℝ)
        (V Y : (Torus3D (L m) → Bool) → Aux → Finset (Torus3D (L m)))
        (Near : Torus3D (L m) → Torus3D (L m) → Prop) (_ : DecidableRel Near) (Vol : ℕ),
        (∀ η a, 0 ≤ w η a) ∧ (∀ η, ∑ a : Aux, w η a = 1) ∧
        (∀ η i, ∑ a : Aux, w η a * (if i ∈ V η a then (1 : ℝ) else 0) ≤ 1 / 3584) ∧
        (∀ i : Torus3D (L m), (Finset.univ.filter (Near i)).card ≤ Vol) ∧
        ((Vol : ℝ) ≤ C_vol * (t m) ^ (-(3 / 10 : ℝ))) ∧
        (∀ η, ∀ i j : Torus3D (L m), ¬ Near i j →
          let μ := fun k => ∑ a : Aux, w η a * (if k ∈ V η a then (1 : ℝ) else 0)
          ∑ a : Aux, w η a * ((if i ∈ V η a then (1 : ℝ) else 0) - μ i) *
            ((if j ∈ V η a then (1 : ℝ) else 0) - μ j) = 0) ∧
        (∀ i : Torus3D (L m),
          ∑ η : Torus3D (L m) → Bool, (torusProductSpace (L m)).prob η *
            (∑ a : Aux, w η a * (if i ∈ Y η a then (1 : ℝ) else 0)) ≤
            C_Y * (Real.exp (-c_Y * (n : ℝ) ^ ζ) + (t m) ^ θ)) ∧
        (∀ η : Torus3D (L m) → Bool, ∀ E ∈ Set.Ioo u v, ∀ a : Aux,
          (Y η a = Finset.univ) ∨
          ∃ (A : Finset (Torus3D (L m))) (d : Torus3D (L m) → ℂ)
            (U : Matrix (Torus3D (L m)) (Torus3D (L m)) ℂ),
            (torusGoodSet (L m) A n)ᶜ ⊆ V η a ∪ Y η a ∧
            (∀ j, j ∉ A → d j = 0) ∧ (∀ j, ‖d j‖ ≤ C_W * t m) ∧
            (∀ j, 0 ≤ (d j).im) ∧ (∀ j ∈ A, c_W * t m ≤ (d j).im) ∧
            (torusHam3DOf (L m) σ η - (E : ℂ) • 1 - Matrix.diagonal d) * U = 1 ∧
            U * (torusHam3DOf (L m) σ η - (E : ℂ) • 1 - Matrix.diagonal d) = 1 ∧
            (∀ j ∈ A, (U j j).im ≤ C_U))) :
    ∀ᵐ ω ∂bernoulliMeasure3D,
      (∀ x : Site3D, (spectralMeasure σ ω x).singularPart volume (Set.Ioo u v) = 0) ∧
      (∀ c' d' : ℝ, u ≤ c' → c' < d' → d' ≤ v →
        ∃ x : Site3D, 0 < spectralMeasure σ ω x (Set.Ioo c' d')) := by
  let K := torusPeakBaseInterval σ u v C_W c_W C_U
  have hK : 1 < K := torusPeakBaseInterval_gt_one σ u v C_W c_W C_U
  have hall := torus_stretched_exp_level_tail_all_n (n₀ := n₀) hK hc1_pos hc1K hCY hcY hCvol hζ0 hζ1 hθ
  refine ae_pure_ac_and_full_spectrum_of_integrated_level_tail
    σ hσ0 hσ6 hu huv hv L hL t ht_pos ht_zero hvanish hK hζ0 hall.1 hall.2.1 fun m => ?_
  refine hall.2.2 (L m) σ u v (t m) 0 huv (ht_pos m) (ht_le1 m) fun n hn_ge hn_le => ?_
  rcases hMask m n hn_ge hn_le with
    ⟨Aux, hFin, w, V, Y, Near, hDec, Vol, hw_nn, hw_sum, hV_prob, hVol_card, hVol_bound,
      hPairIndep, hY_uncond, hRealize⟩
  have hn1 : 1 ≤ n := le_trans hn0 hn_ge
  have hM_nn : 0 ≤ K ^ n := pow_nonneg (by linarith) n
  have h1 := torus_integrated_tail_of_omission_masks (L m) σ huv (ht_pos m) (ht_le1 m)
    hcW hCW hCU hM_nn (by norm_num : (0 : ℝ) ≤ 1 / 3584) le_rfl w hw_nn hw_sum hn1 le_rfl
    V Y hV_prob Near Vol hVol_card hPairIndep hY_uncond hRealize 0
  refine h1.trans (ENNReal.ofReal_le_ofReal ?_)
  have hcoef_nn : 0 ≤ 147456 * Real.pi * t m * K ^ n :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) Real.pi_pos.le) (ht_pos m).le) hM_nn
  have hvol_mul : 147456 * Real.pi * (Vol : ℝ) * t m * K ^ n ≤
      147456 * Real.pi * (C_vol * (t m) ^ (-(3 / 10 : ℝ))) * t m * K ^ n := by
    have := mul_le_mul_of_nonneg_right hVol_bound hcoef_nn
    linarith
  linarith

end

end Anderson3D.TraceBridge
