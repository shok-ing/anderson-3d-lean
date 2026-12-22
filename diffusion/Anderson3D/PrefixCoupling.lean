import Anderson3D.PrefixTreeInst
import Anderson3D.TileTrialSetup
import Mathlib.Probability.ProductMeasure

/-!
# One probability space for the samples of all horizons

The sample of a horizon is a finite product; its coordinates and alphabets depend on the horizon.  All of them
are images of one family of independent uniform variables `U : J → ℝ`:

* `unif`, `unif_lt`, `finU`: a coin with probability `p` is `U < p`, a uniform letter of `Fin n` is
  `⌊n U⌋`.  These rules do not depend on the horizon except through `p` and `n`.
* `couple_mass`, `couple_integral`: reading the coordinates off different variables gives exactly the law of
  the finite product.
* `exists_index`: the coordinates of a window use prescribed variables; all other coordinates use reserve
  variables.  So the window reads the same variables for every horizon, torus and root.
* `mean_eq_of_couple`: two samples with outputs that agree after the coupling have equal means.
* `prob_mul_of_disjoint`: outputs which read disjoint sets of coordinates are independent.

No `sorry`, no custom axioms.
-/

namespace Anderson3D.PrefixTree

open MeasureTheory Set
open scoped ENNReal
open AndersonTools

/-! ## Uniform variables -/

/-- The uniform law on `[0, 1)`. -/
noncomputable def unif : Measure ℝ := volume.restrict (Ico 0 1)

instance : IsProbabilityMeasure unif := ⟨by unfold unif; simp⟩

lemma unif_lt {p : ℝ} (h1 : p ≤ 1) : unif {u | u < p} = ENNReal.ofReal p := by
  unfold unif
  rw [show {u : ℝ | u < p} = Iio p from rfl, Measure.restrict_apply measurableSet_Iio,
    show Iio p ∩ Ico 0 1 = Ico 0 p by ext u; simp only [mem_inter_iff, mem_Iio, mem_Ico]; constructor <;> intro h
                                      · exact ⟨h.2.1, h.1⟩
                                      · exact ⟨h.2, h.1, h.2.trans_le h1⟩]
  simp

lemma unif_not_lt {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) : unif {u | ¬ u < p} = ENNReal.ofReal (1 - p) := by
  rw [show {u : ℝ | ¬ u < p} = {u | u < p}ᶜ from rfl, prob_compl_eq_one_sub (by exact measurableSet_Iio), unif_lt h1,
    ENNReal.ofReal_sub _ h0, ENNReal.ofReal_one]

lemma unif_lt_le (p : ℝ) : unif {u | u < p} ≤ ENNReal.ofReal p := by
  rcases le_total p 1 with h | h
  · exact (unif_lt h).le
  · exact prob_le_one.trans (by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal h)

lemma unif_eq (p : ℝ) : unif {u | u = p} = 0 := by
  unfold unif
  exact le_antisymm ((Measure.restrict_apply_le _ _).trans (by simp)) bot_le

/-- A letter of `Fin n` from one uniform variable. -/
noncomputable def finU {n : ℕ} (hn : 0 < n) (u : ℝ) : Fin n := ⟨min ⌊u * n⌋₊ (n - 1), by omega⟩

lemma measurableSet_finU {n : ℕ} (hn : 0 < n) (k : Fin n) : MeasurableSet {u | finU hn u = k} := by
  have h1 : Measurable fun u : ℝ => ⌊u * n⌋₊ := 
    (show Monotone fun u : ℝ => ⌊u * n⌋₊ from fun u v h =>
      Nat.floor_mono (mul_le_mul_of_nonneg_right h (Nat.cast_nonneg n))).measurable
  have h2 : {u | finU hn u = k} = (fun u : ℝ => ⌊u * n⌋₊) ⁻¹' {a | min a (n - 1) = k} := by
    ext u; simp [finU, Fin.ext_iff]
  rw [h2]; exact h1 .of_discrete

lemma unif_finU {n : ℕ} (hn : 0 < n) (k : Fin n) : unif {u | finU hn u = k} = ENNReal.ofReal ((n : ℝ)⁻¹) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  unfold unif
  rw [Measure.restrict_apply (measurableSet_finU hn k)]
  have h1 : {u | finU hn u = k} ∩ Ico 0 1 = Ico ((k : ℝ) / n) (((k : ℝ) + 1) / n) := by
    ext u
    simp only [mem_inter_iff, mem_ofPred_eq, mem_Ico, finU, Fin.ext_iff]
    rw [div_le_iff₀ hn', lt_div_iff₀ hn']
    have hk := k.2
    constructor
    · rintro ⟨h, h0, h1⟩
      have h2 : 0 ≤ u * n := by positivity
      have h3 : u * n < n := by nlinarith
      have h4 : ⌊u * n⌋₊ < n := (Nat.floor_lt h2).mpr h3
      have h5 : ⌊u * n⌋₊ = k := by omega
      exact (Nat.floor_eq_iff h2).mp h5
    · rintro ⟨h, h'⟩
      have h2 : 0 ≤ u * n := le_trans (Nat.cast_nonneg _) h
      have h3 : ((k : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast hk
      rw [(Nat.floor_eq_iff h2).mpr ⟨h, h'⟩]
      refine ⟨by omega, ?_, ?_⟩
      · by_contra hu
        exact absurd (mul_neg_of_neg_of_pos (not_le.mp hu) hn') (not_lt.mpr h2)
      · by_contra hu
        have : (n : ℝ) ≤ u * n := by nlinarith [not_lt.mp hu]
        linarith
  rw [h1, Real.volume_Ico]
  congr 1; field_simp; ring

/-! ## The coupling -/

section Couple

variable {J ι : Type*} [Fintype ι] [DecidableEq ι] {V : ι → Type*} [∀ i, Fintype (V i)]

/-- The common law of all uniform variables. -/
noncomputable def unifLaw (J : Type*) : Measure (J → ℝ) := Measure.infinitePi fun _ : J => unif

instance : IsProbabilityMeasure (unifLaw J) := by unfold unifLaw; infer_instance

/-- The sample read off the uniform variables: coordinate `i` uses the variable `j i` and the rule `f i`. -/
def couple (j : ι → J) (f : ∀ i, ℝ → V i) (U : J → ℝ) : ∀ i, V i := fun i => f i (U (j i))

/-- Rules which give the margins of `P`. -/
structure RuleOK (P : Replay.FiniteProductSpace ι V) (f : ∀ i, ℝ → V i) : Prop where
  meas : ∀ i v, MeasurableSet {u | f i u = v}
  law : ∀ i v, unif {u | f i u = v} = ENNReal.ofReal (P.margin i v)

omit [Fintype ι] [DecidableEq ι] [∀ i, Fintype (V i)] in
lemma couple_preimage (j : ι → J) (f : ∀ i, ℝ → V i) (ω : ∀ i, V i) :
    {U | couple j f U = ω} = ⋂ i, (fun U : J → ℝ => U (j i)) ⁻¹' {u | f i u = ω i} := by
  ext U; simp [couple, funext_iff]

lemma measurableSet_couple {P : Replay.FiniteProductSpace ι V} {f : ∀ i, ℝ → V i} (hf : RuleOK P f) (j : ι → J)
    (ω : ∀ i, V i) : MeasurableSet {U | couple j f U = ω} := by
  rw [couple_preimage]
  exact MeasurableSet.iInter fun i => measurable_pi_apply _ (hf.meas i _)

/-- **The coupled sample has the law of the horizon**: point masses. -/
theorem couple_mass {P : Replay.FiniteProductSpace ι V} {f : ∀ i, ℝ → V i} (hf : RuleOK P f) {j : ι → J}
    (hj : Function.Injective j) (ω : ∀ i, V i) :
    unifLaw J {U | couple j f U = ω} = ENNReal.ofReal (P.prob ω) := by
  classical
  -- the box of the variables `j i`
  let t : J → Set ℝ := fun a => if h : ∃ i, j i = a then {u | f h.choose u = ω h.choose} else univ
  have ht : ∀ i, t (j i) = {u | f i u = ω i} := fun i => by
    have hex : ∃ i', j i' = j i := ⟨i, rfl⟩
    have he : hex.choose = i := hj hex.choose_spec
    change (if h : ∃ i', j i' = j i then {u | f h.choose u = ω h.choose} else univ) = _
    rw [dite_eq_left hex, he]
  have h1 : {U | couple j f U = ω} = Set.pi (Finset.univ.image j : Finset J) t := by
    rw [couple_preimage]
    ext U
    simp only [mem_iInter, mem_preimage, Finset.coe_image, Finset.coe_univ, image_univ, Set.mem_pi, mem_range,
      forall_exists_index, forall_apply_eq_imp_iff, ht]
  rw [h1, unifLaw, Measure.infinitePi_pi _ fun a ha => ?_, Finset.prod_image fun a _ b _ h => hj h]
  · simp only [ht, hf.law]
    rw [← ENNReal.ofReal_prod_of_nonneg fun i _ => P.margin_nonneg i _]
    rfl
  · obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp ha
    rw [ht]; exact hf.meas i _

/-- **The coupled sample has the law of the horizon**: means. -/
theorem couple_integral {P : Replay.FiniteProductSpace ι V} {f : ∀ i, ℝ → V i} (hf : RuleOK P f) {j : ι → J}
    (hj : Function.Injective j) (g : (∀ i, V i) → ℝ) :
    ∫ U, g (couple j f U) ∂unifLaw J = ∑ ω, P.prob ω * g ω := by
  classical
  have h1 : ∀ U, g (couple j f U) = ∑ ω, {U | couple j f U = ω}.indicator (fun _ => g ω) U := fun U => by
    rw [Finset.sum_eq_single (couple j f U)]
    · simp
    · intro ω _ hne
      exact indicator_of_notMem (fun h => hne (Eq.symm h)) _
    · exact fun h => absurd (Finset.mem_univ _) h
  simp only [h1]
  rw [integral_finsetSum _ fun ω _ => (integrable_const _).indicator (measurableSet_couple hf j ω)]
  refine Finset.sum_congr rfl fun ω _ => ?_
  rw [integral_indicator_const _ (measurableSet_couple hf j ω), measureReal_def, couple_mass hf hj,
    ENNReal.toReal_ofReal (P.prob_nonneg ω), smul_eq_mul]

/-- The coupled sample is measurable, for the discrete structure on the finite sample space. -/
lemma measurable_couple {P : Replay.FiniteProductSpace ι V} {f : ∀ i, ℝ → V i} (hf : RuleOK P f) (j : ι → J)
    {S : Type*} [MeasurableSpace S] (g : (∀ i, V i) → S) : Measurable fun U : J → ℝ => g (couple j f U) := by
  intro A _
  have h1 : (fun U : J → ℝ => g (couple j f U)) ⁻¹' A = ⋃ ω ∈ {ω | g ω ∈ A}, {U | couple j f U = ω} := by
    ext U; simp
  rw [h1]
  exact MeasurableSet.biUnion (Set.toFinite _).countable fun ω _ => measurableSet_couple hf j ω

/-- **Equal means** for two samples (two tori, two roots, two horizons) whose outputs agree after the coupling. -/
theorem mean_eq_of_couple {P : Replay.FiniteProductSpace ι V} {f : ∀ i, ℝ → V i} (hf : RuleOK P f) {j : ι → J}
    (hj : Function.Injective j) {ι' : Type*} [Fintype ι'] [DecidableEq ι'] {V' : ι' → Type*} [∀ i, Fintype (V' i)]
    {P' : Replay.FiniteProductSpace ι' V'} {f' : ∀ i, ℝ → V' i} (hf' : RuleOK P' f') {j' : ι' → J}
    (hj' : Function.Injective j') {g : (∀ i, V i) → ℝ} {g' : (∀ i, V' i) → ℝ}
    (h : ∀ U, g (couple j f U) = g' (couple j' f' U)) :
    ∑ ω, P.prob ω * g ω = ∑ ω, P'.prob ω * g' ω := by
  rw [← couple_integral hf hj, ← couple_integral hf' hj']
  simp only [h]

end Couple

/-! ## Which variables a window uses -/

/-- **Prescribed variables for a window, reserve variables for the rest.**  `c k` is the coordinate which the
universal index `k ∈ W` names, if there is one. -/
theorem exists_index {K ι : Type*} [Fintype ι] (c : K → Option ι) (W : Set K)
    (hc : ∀ k ∈ W, ∀ k' ∈ W, ∀ i, c k = some i → c k' = some i → k = k') :
    ∃ j : ι → K ⊕ ℕ, Function.Injective j ∧ ∀ k ∈ W, ∀ i, c k = some i → j i = Sum.inl k := by
  classical
  let N : ι → ℕ := fun i => (Fintype.equivFin ι i).val
  have hN : Function.Injective N := fun a b h => (Fintype.equivFin ι).injective (Fin.ext h)
  refine ⟨fun i => if h : ∃ k ∈ W, c k = some i then Sum.inl h.choose else Sum.inr (N i), fun a b hab => ?_,
    fun k hk i hi => ?_⟩
  · dsimp only at hab
    split_ifs at hab with ha hb hb
    · have h1 := ha.choose_spec.2
      rw [Sum.inl.inj hab] at h1
      exact Option.some.inj (h1.symm.trans hb.choose_spec.2)
    · exact hN (Sum.inr.inj hab)
  · have hex : ∃ k ∈ W, c k = some i := ⟨k, hk, hi⟩
    dsimp only
    rw [dite_eq_left hex]
    exact congrArg _ (hc _ hex.choose_spec.1 _ hk i hex.choose_spec.2 hi)

/-! ## Independence at a distance -/

section Indep

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {V : ι → Type*} [∀ i, Fintype (V i)]

/-- Exchange the coordinates in `B` between two samples. -/
def swapOn (B : Finset ι) (p : (∀ i, V i) × (∀ i, V i)) : (∀ i, V i) × (∀ i, V i) :=
  (fun i => if i ∈ B then p.2 i else p.1 i, fun i => if i ∈ B then p.1 i else p.2 i)

omit [Fintype ι] [∀ i, Fintype (V i)] in
lemma swapOn_swapOn (B : Finset ι) (p : (∀ i, V i) × (∀ i, V i)) : swapOn B (swapOn B p) = p := by
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_) <;> unfold swapOn <;> dsimp only <;> split_ifs <;> rfl

lemma prob_swapOn (P : Replay.FiniteProductSpace ι V) (B : Finset ι) (p : (∀ i, V i) × (∀ i, V i)) :
    P.prob (swapOn B p).1 * P.prob (swapOn B p).2 = P.prob p.1 * P.prob p.2 := by
  unfold Replay.FiniteProductSpace.prob
  rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  unfold swapOn; dsimp only
  split_ifs
  · exact mul_comm _ _
  · rfl

/-- **Outputs which read disjoint sets of coordinates have uncorrelated values.** -/
theorem prob_mul_of_disjoint (P : Replay.FiniteProductSpace ι V) {A B : Finset ι} (hAB : Disjoint A B)
    {g g' : (∀ i, V i) → ℝ} (hg : ∀ ω ω', (∀ i ∈ A, ω i = ω' i) → g ω = g ω')
    (hg' : ∀ ω ω', (∀ i ∈ B, ω i = ω' i) → g' ω = g' ω') :
    ∑ ω, P.prob ω * (g ω * g' ω) = (∑ ω, P.prob ω * g ω) * ∑ ω, P.prob ω * g' ω := by
  let e : (∀ i, V i) × (∀ i, V i) ≃ (∀ i, V i) × (∀ i, V i) :=
    ⟨swapOn B, swapOn B, swapOn_swapOn B, swapOn_swapOn B⟩
  have h1 : (∑ ω, P.prob ω * g ω) * ∑ ω, P.prob ω * g' ω =
      ∑ p : (∀ i, V i) × (∀ i, V i), P.prob p.1 * P.prob p.2 * (g p.1 * g' p.2) := by
    rw [Finset.sum_mul_sum, Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun ω _ => Finset.sum_congr rfl fun ω' _ => by ring
  have h2 : ∑ ω, P.prob ω * (g ω * g' ω) =
      ∑ p : (∀ i, V i) × (∀ i, V i), P.prob p.1 * P.prob p.2 * (g p.1 * g' p.1) := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun ω _ => ?_
    have h3 : ∀ ω', P.prob ω * P.prob ω' * (g ω * g' ω) = P.prob ω' * (P.prob ω * (g ω * g' ω)) := fun ω' => by
      ring
    simp only [h3]
    rw [← Finset.sum_mul, P.sum_prob_eq_one, one_mul]
  rw [h1, h2, ← e.sum_comp]
  refine Finset.sum_congr rfl fun p _ => ?_
  change P.prob (swapOn B p).1 * P.prob (swapOn B p).2 * (g (swapOn B p).1 * g' (swapOn B p).1) = _
  rw [prob_swapOn, hg (swapOn B p).1 p.1 fun i hi => ite_eq_right (Finset.disjoint_left.mp hAB hi),
    hg' (swapOn B p).1 p.2 fun i hi => ite_eq_left hi]

end Indep

end Anderson3D.PrefixTree
