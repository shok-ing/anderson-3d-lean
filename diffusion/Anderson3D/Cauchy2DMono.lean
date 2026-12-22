import Anderson3D.Cauchy2DClose

/-!
# Closing many ports; monotonicity in the absorption

* `pi_update`: resampling one coordinate of independent Cauchy variables preserves the law.
* `close_many`: at every site a part `c x` of one port `m x` is closed by an independent Cauchy variable.
* `mono`: for `0 < s ≤ s' ≤ L`, the mean energy with absorption `s` and noise `L - s` is at most the one with
  absorption `s'` and noise `L - s'`.
-/

open MeasureTheory Filter Topology Matrix Finset

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false

namespace Anderson3D.Cauchy2D

variable {V : Type*} [Fintype V] [DecidableEq V] {P : Type*} [Fintype P] [DecidableEq P]

lemma pi_update (e : V) : MeasurePreserving (fun p : (V → ℝ) × ℝ => Function.update p.1 e p.2)
    ((cauV V).prod cau) (cauV V) where
  measurable := measurable_pi_iff.2 fun x => by
    by_cases h : x = e
    · subst h; simpa using measurable_snd
    · simp only [Function.update_of_ne h]; exact (measurable_pi_apply x).comp measurable_fst
  map_eq := by
    have hmeas : Measurable (fun p : (V → ℝ) × ℝ => Function.update p.1 e p.2) := measurable_pi_iff.2 fun x => by
      by_cases h : x = e
      · subst h; simpa using measurable_snd
      · simp only [Function.update_of_ne h]; exact (measurable_pi_apply x).comp measurable_fst
    refine (Measure.pi_eq fun s hs => ?_).symm
    rw [Measure.map_apply hmeas (MeasurableSet.univ_pi hs)]
    have : (fun p : (V → ℝ) × ℝ => Function.update p.1 e p.2) ⁻¹' Set.univ.pi s
        = (Set.univ.pi (Function.update s e Set.univ)) ×ˢ s e := by
      ext ⟨X, w⟩
      simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_prod]
      constructor
      · intro h
        refine ⟨fun x => ?_, by simpa using h e⟩
        by_cases hx : x = e
        · subst hx; simp
        · simpa [hx] using h x
      · rintro ⟨h1, h2⟩ x
        by_cases hx : x = e
        · subst hx; simpa using h2
        · simpa [hx] using h1 x
    rw [this, Measure.prod_prod, cauV, Measure.pi_pi, ← Finset.mul_prod_erase _ _ (Finset.mem_univ e),
      ← Finset.mul_prod_erase (a := e) _ (fun i => cau (s i)) (Finset.mem_univ e)]
    simp only [Function.update_self, measure_univ, one_mul]
    rw [mul_comm]
    congr 1
    refine Finset.prod_congr rfl fun x hx => ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hx)]

lemma integral_update {F : (V → ℝ) → ℝ} (hF : Measurable F) {C : ℝ} (hC : ∀ X, |F X| ≤ C) (e : V) :
    ∫ X, F X ∂cauV V = ∫ X, ∫ w, F (Function.update X e w) ∂cau ∂cauV V := by
  have h1 : ∫ X, F X ∂cauV V = ∫ p, F (Function.update p.1 e p.2) ∂((cauV V).prod cau) := by
    rw [← (pi_update (V := V) e).map_eq, integral_map (pi_update (V := V) e).measurable.aemeasurable
      hF.aestronglyMeasurable, (pi_update (V := V) e).map_eq]
  rw [h1, integral_prod]
  exact Integrable.of_bound (hF.comp (pi_update e).measurable).aestronglyMeasurable C
    (Eventually.of_forall fun p => hC _)

lemma integral_cauV_add {a b : V → ℝ} (ha : ∀ x, 0 ≤ a x) (hb : ∀ x, 0 ≤ b x) {F : (V → ℝ) → ℝ}
    (hF : Measurable F) {C : ℝ} (hC : ∀ X, |F X| ≤ C) :
    ∫ X, ∫ Y, F (fun x => a x * X x + b x * Y x) ∂cauV V ∂cauV V = ∫ X, F (fun x => (a x + b x) * X x) ∂cauV V := by
  have h1 := cauV_add a b ha hb
  have h2 := cauV_scale (fun x => a x + b x)
  have e1 := integral_map (μ := cauV V) h2.measurable.aemeasurable (f := F) hF.aestronglyMeasurable
  have e2 := integral_map (μ := (cauV V).prod (cauV V)) h1.measurable.aemeasurable (f := F) hF.aestronglyMeasurable
  rw [h2.map_eq] at e1
  rw [h1.map_eq] at e2
  rw [← e1, e2, integral_prod]
  exact Integrable.of_bound (hF.comp h1.measurable).aestronglyMeasurable C (Eventually.of_forall fun p => hC _)

/-- A constant that bounds the energy when the absorption at `x` is at least `τ x`. -/
noncomputable def Qbd (σ : P → V) (a : P → ℝ) (τ : V → ℝ) (f : P → ℝ) : ℝ :=
  2 * ∑ p, ∑ q, a p * a q * ((τ (σ p))⁻¹ * (τ (σ q))⁻¹) * (f p - f q) ^ 2

lemma Qe_le_Qbd {A : Matrix V V ℝ} (hA : A.IsSymm) {z : V → ℂ} {τ : V → ℝ} (hτ : ∀ x, 0 < τ x)
    (hz : ∀ x, τ x ≤ -(z x).im) (σ : P → V) {a : P → ℝ} (ha : ∀ p, 0 ≤ a p) (f : P → ℝ) :
    Qe σ a (gr A z) f ≤ Qbd σ a τ f := by
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun q _ => ?_) (by norm_num)
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (mul_nonneg (ha p) (ha q))) (sq_nonneg _)
  refine (norm_gr_sq_le hA (fun x => by linarith [hτ x, hz x]) _ _).trans ?_
  have h : ∀ x, (-(z x).im)⁻¹ ≤ (τ x)⁻¹ := fun x => inv_anti₀ (hτ x) (hz x)
  exact mul_le_mul (h _) (h _) (inv_nonneg.2 ((hτ _).le.trans (hz _))) (inv_nonneg.2 (hτ _).le)

lemma measurable_Qe {Ω : Type*} [MeasurableSpace Ω] (A : Matrix V V ℝ) {z : Ω → V → ℂ} (hz : Measurable z) (σ : P → V)
    (a : P → ℝ) (f : P → ℝ) : Measurable fun ω => Qe σ a (gr A (z ω)) f := by
  unfold Qe
  refine Measurable.const_mul (Finset.measurable_fun_sum _ fun p _ => Finset.measurable_fun_sum _ fun q _ => ?_) _
  exact ((((measurable_gr A _ _).comp hz).norm.pow_const 2).const_mul _).mul_const _

/-- The diagonal after the amounts `c x` of absorption have been turned into the potentials `c x * X x`. -/
noncomputable def shutAll (z : V → ℂ) (c : V → ℝ) (X : V → ℝ) : V → ℂ := fun x => z x + c x * (X x + Complex.I)

/-- The strengths after closing the amount `c x` of the port `m x`. -/
def cutP (a : P → ℝ) (m : V → P) (c : V → ℝ) : P → ℝ := fun p => a p - ∑ x, if m x = p then c x else 0

lemma measurable_shutAll (z : V → ℂ) (c : V → ℝ) : Measurable (shutAll z c) := by
  unfold shutAll; fun_prop

lemma shutAll_im (z : V → ℂ) (c X : V → ℝ) (x : V) : (shutAll z c X x).im = (z x).im + c x := by simp [shutAll]

lemma fib_cutP {σ : P → V} {m : V → P} (hm : ∀ x, σ (m x) = x) (a : P → ℝ) (c : V → ℝ) (x : V) :
    fib σ (cutP a m c) x = fib σ a x - c x := by
  have h1 : c x = ∑ p, if σ p = x then ∑ y, (if m y = p then c y else 0) else 0 := by
    have h2 : ∀ p, (if σ p = x then ∑ y, (if m y = p then c y else 0) else 0) = if m x = p then c x else 0 := by
      intro p
      split_ifs with h1 h2 h2
      · rw [Finset.sum_eq_single x]
        · simp [h2]
        · intro y _ hy
          refine ite_eq_right fun h => hy ?_
          rw [← hm y, h, h1]
        · simp
      · refine Finset.sum_eq_zero fun y _ => ite_eq_right fun h => h2 ?_
        rw [← h1, ← h, hm]
      · exact absurd (by rw [← h2, hm]) h1
      · rfl
    simp only [h2, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  conv_rhs => rw [h1]
  rw [fib, fib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  split_ifs <;> simp [cutP]

/-- **Closing many ports**: independent Cauchy draws do not increase the mean energy of data fixed beforehand. -/
theorem close_many {A : Matrix V V ℝ} (hA : A.IsSymm) {z : V → ℂ} {σ : P → V} {a : P → ℝ} (ha : ∀ p, 0 ≤ a p)
    {m : V → P} (hm : ∀ x, σ (m x) = x) {c : V → ℝ} (hc : ∀ x, 0 ≤ c x) (hcz : ∀ x, (z x).im + c x < 0)
    (hca : ∀ x, c x ≤ a (m x)) (hT : ∀ x, -(z x).im = fib σ a x) (f : P → ℝ) :
    ∫ X, Qe σ (cutP a m c) (gr A (shutAll z c X)) f ∂cauV V ≤ Qe σ a (gr A z) f := by
  have key : ∀ S : Finset V, ∫ X, Qe σ (cutP a m fun x => if x ∈ S then c x else 0)
      (gr A (shutAll z (fun x => if x ∈ S then c x else 0) X)) f ∂cauV V ≤ Qe σ a (gr A z) f := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      have h1 : cutP a m (fun x => if x ∈ (∅ : Finset V) then c x else 0) = a := by ext p; simp [cutP]
      have h2 : ∀ X, shutAll z (fun x => if x ∈ (∅ : Finset V) then c x else 0) X = z := fun X => by
        ext x; simp [shutAll]
      simp only [h1, h2]
      simp
    | insert e S he ih =>
      refine le_trans ?_ ih
      set d : V → ℝ := fun x => if x ∈ S then c x else 0 with hd
      set d' : V → ℝ := fun x => if x ∈ insert e S then c x else 0 with hd'
      have hd0 : ∀ x, 0 ≤ d x := fun x => by simp only [hd]; split_ifs; exacts [hc x, le_rfl]
      have hdc : ∀ x, d x ≤ c x := fun x => by simp only [hd]; split_ifs; exacts [le_rfl, hc x]
      have hdc' : ∀ x, d' x ≤ c x := fun x => by simp only [hd']; split_ifs; exacts [le_rfl, hc x]
      have hde : d e = 0 := by simp [hd, he]
      have hinj : Function.Injective m := fun x y h => by rw [← hm x, h, hm]
      have hpos : ∀ d : V → ℝ, (∀ x, d x ≤ c x) → ∀ p, 0 ≤ cutP a m d p := by
        intro d hdc p
        unfold cutP
        by_cases hp : ∃ x, m x = p
        · obtain ⟨x, rfl⟩ := hp
          rw [Finset.sum_eq_single x (fun y _ hy => ite_eq_right fun h => hy (hinj h)) (by simp)]
          simp only [ite_true]
          linarith [hca x, hdc x]
        · rw [Finset.sum_eq_zero fun x _ => ite_eq_right fun h => hp ⟨x, h⟩, sub_zero]
          exact ha p
      have him : ∀ d : V → ℝ, (∀ x, d x ≤ c x) → ∀ X x, -((z x).im + c x) ≤ -(shutAll z d X x).im := by
        intro d hdc X x
        rw [shutAll_im]; linarith [hdc x]
      have hτ : ∀ x, 0 < -((z x).im + c x) := fun x => by linarith [hcz x]
      have hbd : ∀ d : V → ℝ, (∀ x, d x ≤ c x) → ∀ X, |Qe σ (cutP a m d) (gr A (shutAll z d X)) f|
          ≤ Qbd σ (cutP a m d) (fun x => -((z x).im + c x)) f := by
        intro d hdc X
        rw [abs_of_nonneg (Qe_nonneg (hpos d hdc) _ _)]
        exact Qe_le_Qbd hA hτ (him d hdc X) σ (hpos d hdc) f
      have hms : ∀ d : V → ℝ, Measurable fun X => Qe σ (cutP a m d) (gr A (shutAll z d X)) f := fun d =>
        measurable_Qe A (measurable_shutAll z d) σ _ f
      rw [integral_update (hms d') (hbd d' hdc') e]
      have hint : Integrable (fun X => ∫ w, Qe σ (cutP a m d') (gr A (shutAll z d' (Function.update X e w))) f ∂cau)
          (cauV V) := by
        have h1 : Integrable (fun p : (V → ℝ) × ℝ =>
            Qe σ (cutP a m d') (gr A (shutAll z d' (Function.update p.1 e p.2))) f) ((cauV V).prod cau) :=
          Integrable.of_bound ((hms d').comp (pi_update e).measurable).aestronglyMeasurable _
            (Eventually.of_forall fun p => hbd d' hdc' _)
        exact h1.integral_prod_left
      refine integral_mono hint
        (Integrable.of_bound (hms d).aestronglyMeasurable _ (Eventually.of_forall fun X => hbd d hdc X)) fun X => ?_
      have e1 : cutP a m d' = cutP a m d - Pi.single (m e) (c e) := by
        ext p
        simp only [cutP, Pi.sub_apply, sub_sub]
        congr 1
        have : ∀ x, (if m x = p then d' x else 0) = (if m x = p then d x else 0)
            + if x = e then (Pi.single (m e) (c e) : P → ℝ) p else 0 := by
          intro x
          by_cases hx : x = e
          · subst hx
            by_cases hp : m x = p
            · subst hp; simp [hde, hd']
            · simp [hp, Ne.symm hp]
          · have : d' x = d x := by simp [hd, hd', hx]
            simp [this, hx]
        simp only [this, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      have e2 : ∀ w : ℝ, shutAll z d' (Function.update X e w) = shut (shutAll z d X) e (c e) w := by
        intro w
        ext x
        rw [shut_apply]
        simp only [shutAll]
        by_cases hx : x = e
        · subst hx; simp [hde, hd']
        · have : d' x = d x := by simp [hd, hd', hx]
          simp [hx, this]
      simp only [e1, e2]
      refine close_one hA (fun x => ?_) (hc e) ?_ (fun x => ?_) (hm e) f
      · rw [shutAll_im]; linarith [hdc x, hcz x]
      · rw [shutAll_im, hde]; linarith [hcz e]
      · rw [shutAll_im, fib_cutP hm, ← hT]; ring
  simpa using key Finset.univ

lemma fib_id (s : V → ℝ) (x : V) : fib (fun y : V => y) s x = s x := by simp [fib]

/-- **Monotonicity in the absorption**, with the total scale `L` fixed at every site. -/
theorem mono {A : Matrix V V ℝ} (hA : A.IsSymm) (b : V → ℝ) {s s' L : V → ℝ} (h0 : ∀ x, 0 < s x) (h1 : ∀ x, s x ≤ s' x)
    (h2 : ∀ x, s' x ≤ L x) (f : V → ℝ) :
    ∫ X, Qe (fun x => x) s (gr A (pot (fun x => b x + (L x - s x) * X x) s)) f ∂cauV V
      ≤ ∫ X, Qe (fun x => x) s' (gr A (pot (fun x => b x + (L x - s' x) * X x) s')) f ∂cauV V := by
  have hs' : ∀ x, 0 < s' x := fun x => (h0 x).trans_le (h1 x)
  set F : (V → ℝ) → ℝ := fun Y => Qe (fun x => x) s (gr A (pot (fun x => b x + Y x) s)) f with hF
  have hFm : Measurable F := measurable_Qe A (by unfold pot; fun_prop) _ _ _
  have hFb : ∀ Y, |F Y| ≤ Qbd (fun x => x) s s f := fun Y => by
    rw [abs_of_nonneg (Qe_nonneg (fun p => (h0 p).le) _ _)]
    exact Qe_le_Qbd hA h0 (fun x => by simp) _ (fun p => (h0 p).le) f
  have e1 := integral_cauV_add (a := fun x => L x - s' x) (b := fun x => s' x - s x) (fun x => by linarith [h2 x])
    (fun x => by linarith [h1 x]) hFm hFb
  have e2 : ∀ x, L x - s' x + (s' x - s x) = L x - s x := fun x => by ring
  simp only [e2] at e1
  have e3 : ∫ X, Qe (fun x => x) s (gr A (pot (fun x => b x + (L x - s x) * X x) s)) f ∂cauV V
      = ∫ X, F (fun x => (L x - s x) * X x) ∂cauV V := rfl
  rw [e3, ← e1]
  have hb' : ∀ X : V → ℝ, |Qe (fun x => x) s' (gr A (pot (fun x => b x + (L x - s' x) * X x) s')) f|
      ≤ Qbd (fun x => x) s' s' f := fun X => by
    rw [abs_of_nonneg (Qe_nonneg (fun p => (hs' p).le) _ _)]
    exact Qe_le_Qbd hA hs' (fun x => by simp) _ (fun p => (hs' p).le) f
  refine integral_mono ?_ (Integrable.of_bound (measurable_Qe A (by unfold pot; fun_prop) _ _ _).aestronglyMeasurable _
    (Eventually.of_forall hb')) fun X => ?_
  · have : Integrable (fun p : (V → ℝ) × (V → ℝ) => F (fun x => (L x - s' x) * p.1 x + (s' x - s x) * p.2 x))
        ((cauV V).prod (cauV V)) :=
      Integrable.of_bound (hFm.comp (by fun_prop)).aestronglyMeasurable _ (Eventually.of_forall fun p => hFb _)
    exact this.integral_prod_left
  · have := close_many (σ := fun x : V => x) (m := fun x => x) (a := s') (c := fun x => s' x - s x) hA
      (z := pot (fun x => b x + (L x - s' x) * X x) s') (fun p => (hs' p).le) (fun _ => rfl)
      (fun x => by linarith [h1 x]) (fun x => by simp [h0 x]) (fun x => by linarith [h0 x])
      (fun x => by rw [pot_im, neg_neg, fib_id]) f
    refine le_trans (le_of_eq ?_) this
    refine integral_congr_ae (Eventually.of_forall fun Y => ?_)
    simp only [hF]
    congr 2
    · ext x; simp [cutP]
    · ext x
      simp only [pot, shutAll]
      push_cast
      ring

end Anderson3D.Cauchy2D
