import Anderson3D.GapALCascLin

/-!
# Part A, channel `L`: one cascade update in the mixed norm

`mixN t g = ‖g‖₂² + t^{3/2} ‖g‖₁²` controls the dual energy norm (linearised).
For a cascade weight `lin + quad + bridge` the output is bounded by the local energy at the marked
ports times `(λ²/t) g` (coefficient of a reversal, with the distance gain `g`), plus the local energy
at all queried ports with a bounded coefficient.
-/

namespace Anderson3D.GapALCasc

open scoped BigOperators Matrix ComplexOrder Matrix.Norms.L2Operator
open Anderson3D AndersonTools

noncomputable section

section Mix

variable {Port : Type*} [Fintype Port]

/-- Two-norm squared plus `t^{3/2}` times one-norm squared. -/
def mixN (t : ℝ) (g : Port → ℂ) : ℝ :=
  Traces.vecNormSq g + t ^ (3 / 2 : ℝ) * TrialUpdates.vecL1Norm g ^ 2

lemma mixN_add {t : ℝ} (ht : 0 ≤ t) (g h : Port → ℂ) :
    mixN t (fun a => g a + h a) ≤ 2 * (mixN t g + mixN t h) := by
  have h2 : ∀ p q : ℝ, (p + q) ^ 2 ≤ 2 * (p ^ 2 + q ^ 2) := fun p q => by
    nlinarith [sq_nonneg (p - q)]
  have h1 : Traces.vecNormSq (fun a => g a + h a) ≤
      2 * (Traces.vecNormSq g + Traces.vecNormSq h) := by
    unfold Traces.vecNormSq
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    exact Finset.sum_le_sum fun a _ =>
      (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans (h2 _ _)
  have h3 : TrialUpdates.vecL1Norm (fun a => g a + h a) ≤
      TrialUpdates.vecL1Norm g + TrialUpdates.vecL1Norm h := by
    unfold TrialUpdates.vecL1Norm
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun a _ => norm_add_le _ _
  have h4 : TrialUpdates.vecL1Norm (fun a => g a + h a) ^ 2 ≤
      2 * (TrialUpdates.vecL1Norm g ^ 2 + TrialUpdates.vecL1Norm h ^ 2) :=
    (pow_le_pow_left₀ (Finset.sum_nonneg fun a _ => norm_nonneg _) h3 2).trans (h2 _ _)
  have h5 := mul_le_mul_of_nonneg_left h4 (Real.rpow_nonneg ht (3 / 2 : ℝ))
  unfold mixN
  linarith

lemma lapOut_add (w1 w2 : Port → Port → ℝ) (f : Port → ℂ) :
    lapOut (fun a j => w1 a j + w2 a j) f = fun a => lapOut w1 f a + lapOut w2 f a := by
  funext a
  unfold lapOut
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => by push_cast; ring

lemma mixN_lapOut_add {t : ℝ} (ht : 0 ≤ t) (w1 w2 : Port → Port → ℝ) (f : Port → ℂ) {x y : ℝ}
    (h1 : mixN t (lapOut w1 f) ≤ x) (h2 : mixN t (lapOut w2 f) ≤ y) :
    mixN t (lapOut (fun a j => w1 a j + w2 a j) f) ≤ 2 * (x + y) := by
  rw [lapOut_add]
  have := mixN_add ht (lapOut w1 f) (lapOut w2 f)
  linarith

/-- Bridge outputs in the mixed norm. -/
lemma bridge_mix {F : Matrix Port Port ℝ} (hF : ∀ i j, 0 ≤ F i j) {t C_row K Fs : ℝ} (ht : 0 ≤ t)
    (hC : 1 ≤ C_row) (hK : 0 ≤ K) (hFs : 0 ≤ Fs) (hcol : ∀ z, ∑ i, F i z ≤ C_row)
    (N S : Finset Port) (hsup : ∀ a ∈ S, ∀ z ∈ N, F a z ≤ Fs) (w : Port → Port → ℝ)
    (hw0 : ∀ a, a ∉ S → ∀ j, w a j = 0)
    (hw : ∀ a j, |w a j| ≤ K * ∑ z ∈ N, ∑ z' ∈ N, F a z * F j z') (f : Port → ℂ) :
    mixN t (lapOut w f) ≤ (Fs + t ^ (3 / 2 : ℝ)) *
      (6 * K ^ 2 * (N.card : ℝ) ^ 3 * C_row ^ 4 * TrialUpdates.localEnergyB F N f) := by
  obtain ⟨h1, h2⟩ := bridge_out_norms hF hC hK hFs hcol N S hsup w hw0 hw f
  have h3 := mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg ht (3 / 2 : ℝ))
  unfold mixN
  linarith

omit [Fintype Port] in
/-- A weight with a sum of two majorants is a sum of two weights with these majorants. -/
lemma exists_weight_split (w m1 m2 : Port → Port → ℝ) (h1 : ∀ a j, 0 ≤ m1 a j)
    (h2 : ∀ a j, 0 ≤ m2 a j) (hw : ∀ a j, |w a j| ≤ m1 a j + m2 a j) :
    ∃ w1 w2 : Port → Port → ℝ, (∀ a j, w a j = w1 a j + w2 a j) ∧
      (∀ a j, |w1 a j| ≤ m1 a j) ∧ (∀ a j, |w2 a j| ≤ m2 a j) ∧
      (∀ a j, w a j = 0 → w1 a j = 0 ∧ w2 a j = 0) := by
  have key : ∀ a j, ∀ m : ℝ, 0 ≤ m → |w a j * (m / (m1 a j + m2 a j))| ≤ m := fun a j m hm => by
    have hs := add_nonneg (h1 a j) (h2 a j)
    rw [abs_mul, abs_of_nonneg (div_nonneg hm hs)]
    refine (mul_le_mul_of_nonneg_right (hw a j) (div_nonneg hm hs)).trans ?_
    rcases hs.eq_or_lt with h | h
    · rw [← h, zero_mul]; exact hm
    · rw [mul_div_cancel₀ _ h.ne']
  refine ⟨fun a j => w a j * (m1 a j / (m1 a j + m2 a j)),
    fun a j => w a j * (m2 a j / (m1 a j + m2 a j)), fun a j => ?_, fun a j => key a j _ (h1 a j),
    fun a j => key a j _ (h2 a j), fun a j h => by simp [h]⟩
  rcases (add_nonneg (h1 a j) (h2 a j)).eq_or_lt with h | h
  · have hz : w a j = 0 := abs_nonpos_iff.mp ((hw a j).trans h.ge)
    simp [hz]
  · rw [← mul_add, ← add_div, div_self h.ne', mul_one]

/-- Splitting a double sum over centers into marked pairs and the rest. -/
lemma sum_marked_split {ι : Type*} [Fintype ι] (mk : ι → Prop) [DecidablePred mk]
    (c : ι → ι → ℂ) (X Y : ι → ℂ) :
    ∑ z : ι, ∑ z' : ι, c z z' * X z * Y z' =
      ∑ z : {z // mk z}, ∑ z' : {z // mk z}, c z.1 z'.1 * X z.1 * Y z'.1 +
      ∑ z : ι, ∑ z' : ι, (if mk z ∧ mk z' then 0 else c z z') * X z * Y z' := by
  have hs : ∀ g : ι → ℂ, ∑ z : {z // mk z}, g z.1 = ∑ z : ι, if mk z then g z else 0 := fun g => by
    rw [← Finset.sum_filter]
    exact (Finset.sum_subtype _ (fun x => by simp) g).symm
  rw [hs fun z => ∑ z' : {z // mk z}, c z z'.1 * X z * Y z'.1, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun z _ => ?_
  by_cases hz : mk z
  · rw [ite_eq_left hz, hs fun z' => c z z' * X z * Y z', ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun z' _ => ?_
    by_cases hz' : mk z' <;> simp [hz, hz']
  · rw [ite_eq_right hz, zero_add]
    exact Finset.sum_congr rfl fun z' _ => by simp [hz]

omit [Fintype Port] in
/-- Squared bridge `|∑ c T T|² ≤ n² Λ ∑ F F`. -/
lemma sq_bridge_le {ι : Type*} [Fintype ι] (T : Matrix Port Port ℂ) (hT : ∀ a b, T b a = T a b)
    (rep : ι → Port) (hinj : Function.Injective rep) (c : ι → ι → ℂ) {Λ : ℝ}
    (hc : ∀ z z', ‖c z z'‖ ^ 2 ≤ Λ) (N : Finset Port) (hN : ∀ i, rep i ∈ N) (a j : Port) :
    ‖∑ z : ι, ∑ z' : ι, c z z' * T a (rep z) * T (rep z') j‖ ^ 2 ≤
      (Fintype.card ι : ℝ) ^ 2 * Λ * ∑ z ∈ N, ∑ z' ∈ N,
        TrialUpdates.entryF T a z * TrialUpdates.entryF T j z' := by
  classical
  have hF : ∀ i j, 0 ≤ TrialUpdates.entryF T i j := fun _ _ => sq_nonneg _
  rcases isEmpty_or_nonempty ι with h | ⟨⟨i0⟩⟩
  · simp
  have hΛ : 0 ≤ Λ := (sq_nonneg _).trans (hc i0 i0)
  have h1 : ‖∑ z : ι, ∑ z' : ι, c z z' * T a (rep z) * T (rep z') j‖ ≤
      ∑ p : ι × ι, 1 * (‖c p.1 p.2‖ * ‖T a (rep p.1)‖ * ‖T (rep p.2) j‖) := by
    rw [Fintype.sum_prod_type]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun z _ => (norm_sum_le _ _).trans
      (Finset.sum_le_sum fun z' _ => ?_))
    rw [norm_mul, norm_mul, one_mul]
  refine (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans
    ((Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans ?_)
  rw [mul_assoc]
  refine mul_le_mul ?_ ?_ (Finset.sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _)
  · simp only [one_pow, Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_univ,
      Fintype.card_prod]
    push_cast; exact (sq _).ge
  · have h2 : ∑ p : ι × ι, (‖c p.1 p.2‖ * ‖T a (rep p.1)‖ * ‖T (rep p.2) j‖) ^ 2 ≤
        Λ * ∑ z : ι, ∑ z' : ι, TrialUpdates.entryF T a (rep z) *
          TrialUpdates.entryF T j (rep z') := by
      rw [Fintype.sum_prod_type, Finset.mul_sum]
      refine Finset.sum_le_sum fun z _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun z' _ => ?_
      rw [mul_pow, mul_pow, hT j (rep z'), mul_assoc]
      exact mul_le_mul_of_nonneg_right (hc z z') (mul_nonneg (hF _ _) (hF _ _))
    refine h2.trans (mul_le_mul_of_nonneg_left ?_ hΛ)
    have h3 : ∀ g : Port → ℝ, (∀ p, 0 ≤ g p) → ∑ z : ι, g (rep z) ≤ ∑ z ∈ N, g z := fun g hg => by
      rw [← Finset.sum_image (g := rep) (f := g) (fun _ _ _ _ h => hinj h)]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr fun i _ => hN i)
        fun p _ _ => hg p
    calc ∑ z : ι, ∑ z' : ι, TrialUpdates.entryF T a (rep z) * TrialUpdates.entryF T j (rep z')
        ≤ ∑ z : ι, ∑ z' ∈ N, TrialUpdates.entryF T a (rep z) * TrialUpdates.entryF T j z' :=
          Finset.sum_le_sum fun z _ =>
            h3 (fun p => TrialUpdates.entryF T a (rep z) * TrialUpdates.entryF T j p)
              fun p => mul_nonneg (hF _ _) (hF _ _)
      _ ≤ _ := h3 (fun p => ∑ z' ∈ N, TrialUpdates.entryF T a p * TrialUpdates.entryF T j z')
          fun p => Finset.sum_nonneg fun _ _ => mul_nonneg (hF _ _) (hF _ _)

variable [DecidableEq Port]

/-- Linear outputs in the mixed norm. -/
lemma linear_mix {ι : Type*} [Fintype ι] (T : Matrix Port Port ℂ)
    (hT : ∀ a b, T b a = T a b) {P : Port → ℝ} {t Pm C_row C₈ CT Λ Γ : ℝ} (ht : 0 ≤ t)
    (hP : ∀ j, |P j| ≤ Pm) (hC : 1 ≤ C_row) (hC₈ : 0 ≤ C₈) (hCT : 0 ≤ CT) (hΛ : 0 ≤ Λ) (hΓ : 0 ≤ Γ)
    (hcol : ∀ z, ∑ i, TrialUpdates.entryF T i z ≤ C_row) (S : Finset Port) (rep : ι → Port)
    (hinj : Function.Injective rep) (N : Finset Port) (hN : ∀ i, rep i ∈ N) (c : ι → ι → ℂ)
    (hgram : ∀ i, Traces.OpNormLe
      (Matrix.diagonal (fun a => T a (rep i)) * T.map (starRingEnd ℂ)) C₈)
    (hop : Traces.OpNormLe (T.map (starRingEnd ℂ)) CT)
    (hcL : ∀ z z', ‖c z z'‖ ^ 2 ≤ Λ) (ρ : ι → ι → ℝ)
    (hrow : ∀ z z', ∀ a ∈ S, ‖∑ j ∈ S, (P j : ℂ) * star (T a j) * T (rep z') j‖ ≤ ρ z z')
    (hcρ : ∀ z z', ‖c z z'‖ ^ 2 * ρ z z' ^ 2 ≤ Γ) (f : Port → ℂ) :
    mixN t (lapOut (linWeight T P S rep c) f) ≤ 24 * (Fintype.card ι : ℝ) ^ 3 * Pm ^ 2 *
      C_row ^ 2 * (C₈ ^ 2 * Pm ^ 2 * Λ + Γ + t ^ (3 / 2 : ℝ) * CT ^ 2 * Pm ^ 2 * Λ) *
        TrialUpdates.localEnergyB (TrialUpdates.entryF T) N f := by
  obtain ⟨h1, h2⟩ := linear_out_norms T hT hP hC hC₈ hCT hΛ hΓ hcol S rep hinj N hN c hgram hop hcL
    ρ hrow hcρ f
  have hB : 0 ≤ TrialUpdates.localEnergyB (TrialUpdates.entryF T) N f :=
    add_nonneg (Finset.sum_nonneg fun z _ => edge_nonneg (fun _ _ => sq_nonneg _) f z)
      (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have h3 := mul_le_mul_of_nonneg_left h2 (Real.rpow_nonneg ht (3 / 2 : ℝ))
  have h4 : 16 * (Fintype.card ι : ℝ) ^ 3 * Pm ^ 2 * C_row * (C₈ ^ 2 * Pm ^ 2 * Λ + Γ) *
      TrialUpdates.localEnergyB (TrialUpdates.entryF T) N f ≤
      24 * (Fintype.card ι : ℝ) ^ 3 * Pm ^ 2 * C_row ^ 2 * (C₈ ^ 2 * Pm ^ 2 * Λ + Γ) *
      TrialUpdates.localEnergyB (TrialUpdates.entryF T) N f := by
    have hc : 16 * C_row ≤ 24 * C_row ^ 2 := by nlinarith
    have := mul_le_mul_of_nonneg_right hc (show 0 ≤ (Fintype.card ι : ℝ) ^ 3 * Pm ^ 2 *
      (C₈ ^ 2 * Pm ^ 2 * Λ + Γ) * TrialUpdates.localEnergyB (TrialUpdates.entryF T) N f by
        positivity)
    linarith
  unfold mixN
  linarith

omit [Fintype Port] [DecidableEq Port] in
lemma linWeight_split {ι : Type*} [Fintype ι] (mk : ι → Prop) [DecidablePred mk]
    [DecidableEq Port] (T : Matrix Port Port ℂ) (P : Port → ℝ) (S : Finset Port) (rep : ι → Port)
    (c : ι → ι → ℂ) (a j : Port) :
    linWeight T P S rep c a j =
      linWeight T P S (fun z : {z // mk z} => rep z.1) (fun z z' => c z.1 z'.1) a j +
      linWeight T P S rep (fun z z' => if mk z ∧ mk z' then 0 else c z z') a j := by
  unfold linWeight
  split_ifs
  · rw [sum_marked_split mk c (fun z => T a (rep z)) (fun z => T (rep z) j), mul_add,
      Complex.add_re]
    ring
  · ring

end Mix

end

end Anderson3D.GapALCasc
