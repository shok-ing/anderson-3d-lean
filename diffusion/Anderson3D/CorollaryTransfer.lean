import Anderson3D.CorollaryLiZhang
import Anderson3D.CorollaryPurePoint

/-!
# From the published theorem to `ham3D`

Everything in this file is proved. The published theorem enters only as the hypothesis `LiZhangLocalization`.

* `laplacian_eq`: the neighbours at Euclidean distance one are the six unit steps.
* `map_zeroOne`: `V_x = (1 + s_x) / 2` maps the law of fair signs to the law of Li and Zhang.
* `sol_iff_lz`: `H u = E u` for `H = ham3D σ ω` is their equation with `δ = 2 σ`, energy `E + 6 + σ`.
* `sol_flip`: `(-1)^(x₁ + x₂ + x₃) u` solves the equation for the flipped signs with energy `-E`.
* `measurePreserving_flip`: flipping all signs preserves the law.
* `decay_both_ends`: the resulting decay in intervals at both ends of the spectrum.
-/

namespace Anderson3D.Corollary

open MeasureTheory Set Filter
open Anderson3D Anderson3D.Operator Anderson3D.LiZhang
open scoped ENNReal

noncomputable section

/-! ## The Laplacian -/

lemma euclNorm_eq_one_iff (z : Site3D) : euclNorm z = 1 ↔ ∃ k : Fin 6, unitStep3D k = z := by
  unfold euclNorm
  rw [Real.sqrt_eq_one, Fin.sum_univ_three]
  constructor
  · intro h
    have h1 : z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2 = 1 := by exact_mod_cast h
    have b : ∀ n : ℤ, n ^ 2 ≤ 1 → -1 ≤ n ∧ n ≤ 1 := fun n hn => abs_le.1 (by
      rw [← sq_le_one_iff_abs_le_one]; exact hn)
    obtain ⟨a1, a2⟩ := b (z 0) (by nlinarith [sq_nonneg (z 1), sq_nonneg (z 2)])
    obtain ⟨b1, b2⟩ := b (z 1) (by nlinarith [sq_nonneg (z 0), sq_nonneg (z 2)])
    obtain ⟨c1, c2⟩ := b (z 2) (by nlinarith [sq_nonneg (z 0), sq_nonneg (z 1)])
    have e : z = ![z 0, z 1, z 2] := by funext i; fin_cases i <;> rfl
    generalize z 0 = p at *
    generalize z 1 = q at *
    generalize z 2 = r at *
    subst e
    interval_cases p <;> interval_cases q <;> interval_cases r <;> first
      | (exfalso; revert h1; norm_num; done)
      | exact ⟨0, rfl⟩
      | exact ⟨1, rfl⟩
      | exact ⟨2, rfl⟩
      | exact ⟨3, rfl⟩
      | exact ⟨4, rfl⟩
      | exact ⟨5, rfl⟩
  · rintro ⟨k, rfl⟩
    fin_cases k <;> simp [unitStep3D]

lemma unitStep3D_injective : Function.Injective unitStep3D := by decide

/-- Their Laplacian is `-6 u(a)` plus the sum over the six unit steps. -/
theorem laplacian_eq (u : Site3D → ℝ) (a : Site3D) :
    laplacian u a = -6 * u a + ∑ k : Fin 6, u (a - unitStep3D k) := by
  have hs : {b : Site3D | euclNorm (b - a) = 1} = range fun k : Fin 6 => a - unitStep3D k := by
    ext b
    rw [mem_ofPred_eq, euclNorm_eq_one_iff, mem_range]
    have hop : ∀ k : Fin 6, ∃ l : Fin 6, unitStep3D l = -unitStep3D k := by decide
    constructor
    · rintro ⟨k, hk⟩
      obtain ⟨l, hl⟩ := hop k
      exact ⟨l, by rw [hl, hk]; abel⟩
    · rintro ⟨k, rfl⟩
      obtain ⟨l, hl⟩ := hop k
      exact ⟨l, by rw [hl]; abel⟩
  have hi : Function.Injective fun k : Fin 6 => a - unitStep3D k := fun k l h =>
    unitStep3D_injective (sub_right_injective h)
  rw [laplacian, hs, finsum_mem_range hi, finsum_eq_sum_of_fintype]

/-! ## The affine change of the potential -/

/-- `(1 + s) / 2 ∈ {0, 1}` for a sign `s`. -/
def zeroOne (b : Bool) : ℝ := (1 + signVal b) / 2

lemma measurable_zeroOne : Measurable zeroOne := measurable_of_countable _

/-- The potential of Li and Zhang that belongs to the signs `ω`. -/
def toPotential (ω : Config3D) : Site3D → ℝ := fun x => zeroOne (ω x)

lemma map_zeroOne : bernoulliHalf.map zeroOne = zeroOneHalf := by
  have h1 : zeroOne true = 1 := by norm_num [zeroOne, signVal]
  have h2 : zeroOne false = 0 := by norm_num [zeroOne, signVal]
  rw [bernoulliHalf, Measure.map_add _ _ measurable_zeroOne, Measure.map_smul, Measure.map_smul,
    Measure.map_dirac' measurable_zeroOne, Measure.map_dirac' measurable_zeroOne, h1, h2, zeroOneHalf, add_comm]
  all_goals exact measurable_zeroOne.aemeasurable

/-- Fair signs give the law of Li and Zhang. -/
theorem measurePreserving_toPotential : MeasurePreserving toPotential bernoulliMeasure3D potentialLaw := by
  refine ⟨measurable_pi_iff.2 fun x => measurable_zeroOne.comp (measurable_pi_apply x), ?_⟩
  have h := Measure.infinitePi_map_pi (fun _ : Site3D => bernoulliHalf) (f := fun _ => zeroOne)
    fun _ => measurable_zeroOne
  rw [map_zeroOne] at h
  exact h

/-- **`H u = E u` is the equation of Li and Zhang** with `δ = 2 σ` and energy `E + 6 + σ`. -/
theorem sol_iff_lz (σ : ℝ) (ω : Config3D) (u : Site3D → ℝ) (E : ℝ) :
    IsSol σ ω u E ↔ ∀ a, lzHam (2 * σ) (toPotential ω) u a = (E + 6 + σ) * u a := by
  refine forall_congr' fun a => ?_
  rw [lzHam, laplacian_eq, toPotential, zeroOne]
  constructor <;> intro h <;> linarith

/-! ## The symmetry of the lattice -/

/-- Flip all signs. -/
def flipC (ω : Config3D) : Config3D := fun x => !(ω x)

lemma signVal_not (b : Bool) : signVal (!b) = -signVal b := by cases b <;> simp [signVal]

/-- **Flipping all signs preserves the law of fair signs.** -/
theorem measurePreserving_flip : MeasurePreserving flipC bernoulliMeasure3D bernoulliMeasure3D := by
  refine ⟨measurable_pi_iff.2 fun x => (measurable_of_countable _).comp (measurable_pi_apply x), ?_⟩
  have h := Measure.infinitePi_map_pi (fun _ : Site3D => bernoulliHalf) (f := fun _ => Bool.not)
    fun _ => measurable_of_countable _
  have h1 : bernoulliHalf.map Bool.not = bernoulliHalf := by
    rw [bernoulliHalf, Measure.map_add _ _ (measurable_of_countable _), Measure.map_smul, Measure.map_smul,
      Measure.map_dirac' (measurable_of_countable _), Measure.map_dirac' (measurable_of_countable _), add_comm]
    · rfl
    all_goals exact (measurable_of_countable _).aemeasurable
  rw [h1] at h
  exact h

/-- `(-1)^(x₁ + x₂ + x₃)`. -/
def par (x : Site3D) : ℝ := if Even (x 0 + x 1 + x 2) then 1 else -1

lemma par_step (x : Site3D) (k : Fin 6) : par (x - unitStep3D k) = -par x := by
  have h : Even ((x - unitStep3D k) 0 + (x - unitStep3D k) 1 + (x - unitStep3D k) 2) ↔
      ¬ Even (x 0 + x 1 + x 2) := by
    fin_cases k <;> simp [unitStep3D] <;> grind
  unfold par
  by_cases h1 : Even (x 0 + x 1 + x 2)
  · rw [ite_eq_left h1, ite_eq_right fun h2 => h.1 h2 h1]
  · rw [ite_eq_right h1, ite_eq_left (h.2 h1), neg_neg]

lemma par_mul_self (x : Site3D) : par x * par x = 1 := by unfold par; split_ifs <;> norm_num

lemma abs_par (x : Site3D) : |par x| = 1 := by unfold par; split_ifs <;> norm_num

/-- **Symmetry**: `(-1)^(x₁ + x₂ + x₃) u` solves the equation for the flipped signs with energy `-E`. -/
theorem sol_flip {σ : ℝ} {ω : Config3D} {u : Site3D → ℝ} {E : ℝ} (h : IsSol σ ω u E) :
    IsSol σ (flipC ω) (fun x => par x * u x) (-E) := by
  intro x
  have h1 := h x
  simp only [par_step, flipC, signVal_not, neg_mul, Finset.sum_neg_distrib, ← Finset.mul_sum]
  linear_combination (-par x) * h1

/-! ## Growth and decay -/

lemma sq_le_euclNorm (x : Site3D) (i : Fin 3) : (x i : ℝ) ^ 2 ≤ euclNorm x ^ 2 := by
  rw [euclNorm, Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)]
  exact Finset.single_le_sum (f := fun i => (x i : ℝ) ^ 2) (fun i _ => sq_nonneg _) (Finset.mem_univ i)

lemma euclNorm_nonneg (x : Site3D) : 0 ≤ euclNorm x := Real.sqrt_nonneg _

lemma gw_le (x : Site3D) : gw x ≤ (1 + euclNorm x) ^ 6 := by
  have h : ∀ i, 1 + (x i : ℝ) ^ 2 ≤ (1 + euclNorm x) ^ 2 := fun i => by
    nlinarith [sq_le_euclNorm x i, euclNorm_nonneg x]
  have h0 : ∀ i, 0 ≤ 1 + (x i : ℝ) ^ 2 := fun i => by positivity
  calc gw x ≤ (1 + euclNorm x) ^ 2 * ((1 + euclNorm x) ^ 2 * (1 + euclNorm x) ^ 2) :=
        mul_le_mul (h 0) (mul_le_mul (h 1) (h 2) (h0 2) (by positivity)) (mul_nonneg (h0 1) (h0 2)) (by positivity)
    _ = _ := by ring

lemma polyBounded_of_gw {u : Site3D → ℝ} (h : ∃ C : ℝ, ∀ x, |u x| ≤ C * gw x) : PolyBounded u := by
  obtain ⟨C, hC⟩ := h
  refine ⟨6, |C|, ?_⟩
  rintro _ ⟨x, rfl⟩
  have h1 := euclNorm_nonneg x
  change |u x| / (1 + euclNorm x) ^ 6 ≤ |C|
  rw [div_le_iff₀ (by positivity)]
  exact (hC x).trans (mul_le_mul (le_abs_self C) (gw_le x) (gw_pos x).le (abs_nonneg C))

lemma summable_sq_of_expDecay {u : Site3D → ℝ} (h : ExpDecay u) : Summable fun x => u x ^ 2 := by
  obtain ⟨t, ht, C, hC⟩ := h
  have hC' : ∀ x, Real.exp (t * euclNorm x) * |u x| ≤ C := fun x => hC ⟨x, rfl⟩
  have hC0 : 0 ≤ C := (mul_nonneg (Real.exp_nonneg _) (abs_nonneg _)).trans (hC' 0)
  -- `(1 + r)^3 ≤ K exp(t r)`
  obtain ⟨K, hK0, hK⟩ : ∃ K : ℝ, 0 < K ∧ ∀ r : ℝ, 0 ≤ r → (1 + r) ^ 3 ≤ K * Real.exp (t * r) := by
    refine ⟨Real.exp t * (6 / t ^ 3), by positivity, fun r hr => ?_⟩
    have h1 := Real.pow_div_factorial_le_exp (t * (1 + r)) (by positivity) 3
    rw [show ((Nat.factorial 3 : ℕ) : ℝ) = 6 by norm_num [Nat.factorial], div_le_iff₀ (by norm_num), mul_pow,
      show t * (1 + r) = t + t * r by ring, Real.exp_add] at h1
    have h2 : (1 + r) ^ 3 = (t ^ 3 * (1 + r) ^ 3) / t ^ 3 := by field_simp
    rw [h2, div_le_iff₀ (by positivity)]
    calc _ ≤ _ := h1
      _ = _ := by field_simp
  refine Summable.of_nonneg_of_le (fun x => sq_nonneg _) (fun x => ?_) (summable_gw.mul_left ((K * C) ^ 2))
  have h0 := euclNorm_nonneg x
  have h1 : (1 + euclNorm x) ^ 3 * |u x| ≤ K * C := by
    calc _ ≤ K * Real.exp (t * euclNorm x) * |u x| := mul_le_mul_of_nonneg_right (hK _ h0) (abs_nonneg _)
      _ = K * (Real.exp (t * euclNorm x) * |u x|) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hC' x) hK0.le
  have h2 := pow_le_pow_left₀ (by positivity) h1 2
  rw [mul_pow, ← pow_mul, sq_abs] at h2
  rw [← div_eq_mul_inv, le_div_iff₀ (gw_pos x), mul_comm]
  exact (mul_le_mul_of_nonneg_right (gw_le x) (sq_nonneg _)).trans h2

lemma polyBounded_par {u : Site3D → ℝ} : PolyBounded (fun x => par x * u x) ↔ PolyBounded u := by
  simp only [PolyBounded, abs_mul, abs_par, one_mul]

lemma expDecay_par {u : Site3D → ℝ} : ExpDecay (fun x => par x * u x) ↔ ExpDecay u := by
  simp only [ExpDecay, abs_mul, abs_par, one_mul]

/-! ## Both ends of the spectrum -/

/-- The closed intervals of length `ℓ` at the two ends of `[-6 - σ, 6 + σ]`. -/
def edgeSet (σ ℓ : ℝ) : Set ℝ := Icc (-6 - σ) (-6 - σ + ℓ) ∪ Icc (6 + σ - ℓ) (6 + σ)

lemma measurableSet_edgeSet (σ ℓ : ℝ) : MeasurableSet (edgeSet σ ℓ) := measurableSet_Icc.union measurableSet_Icc

/-- **Decay at both ends, conditional on the published theorem of Li and Zhang.** For fixed `σ > 0` there is a
deterministic `ℓ ∈ (0, σ / 2]` such that almost surely every polynomially bounded real solution of `H u = E u` with
energy in the two end intervals decays exponentially. -/
theorem decay_both_ends (hLZ : LiZhangLocalization) {σ : ℝ} (hσ : 0 < σ) :
    ∃ ℓ : ℝ, 0 < ℓ ∧ ℓ ≤ σ / 2 ∧ ∀ᵐ ω ∂bernoulliMeasure3D, ∀ E ∈ edgeSet σ ℓ, ∀ u : Site3D → ℝ,
      IsSol σ ω u E → PolyBounded u → ExpDecay u := by
  obtain ⟨lam, h0, h⟩ := hLZ (2 * σ) (by positivity)
  have h1 : ∀ᵐ ω ∂bernoulliMeasure3D, ∀ u : Site3D → ℝ, ∀ l ∈ Icc 0 lam,
      (∀ a, lzHam (2 * σ) (toPotential ω) u a = l * u a) → PolyBounded u → ExpDecay u :=
    measurePreserving_toPotential.quasiMeasurePreserving.ae h
  have h2 := measurePreserving_flip.quasiMeasurePreserving.ae h1
  refine ⟨min lam (σ / 2), lt_min h0 (by positivity), min_le_right _ _, ?_⟩
  filter_upwards [h1, h2] with ω k1 k2 E hE u hu hp
  have hl := min_le_left lam (σ / 2)
  rcases hE with hE | hE
  · exact k1 u (E + 6 + σ) ⟨by linarith [hE.1], by linarith [hE.2]⟩ ((sol_iff_lz σ ω u E).1 hu) hp
  · exact expDecay_par.1 (k2 _ (-E + 6 + σ) ⟨by linarith [hE.2], by linarith [hE.1]⟩
      ((sol_iff_lz σ (flipC ω) _ (-E)).1 (sol_flip hu)) (polyBounded_par.2 hp))

end

end Anderson3D.Corollary
