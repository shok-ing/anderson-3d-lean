import Mathlib

/-!
# Functions with few cells: one-sided limits, and decay of the Fourier integral

General functions of one real variable. A finite set `S` cuts the line into the cells `∀ p ∈ S, p < E ↔ p < E'`.

* `CellPoly S N K g` : on each cell of `S`, `g` is a polynomial of degree less than `N` with coefficients at most `K`.
* `CellPoly.side_limits` : such a function is almost constant on each side of every point.
* **`CellPoly.osc_int`** : its integral against `exp (-i s E)` over any interval in `[-R, R]` is at most `(card S + 1) N K B / |s|`.
* `CellApprox f u v A κ M j₀` : for `j ≥ j₀`, `f` is within `M exp (-κ j)` of a `CellPoly` with at most `M exp (A (1 + j)^3)` cuts.
* **`CellApprox.decay`** : then `‖∫_J f(E) exp (-i s E)‖ ≤ C exp (-c (log (2 + |s|))^(1/3))`, uniformly in the interval `J ⊆ (u, v)`; `c` depends on `A, κ` only.
* `osc_int_of_modulus` : the bound from a modulus of continuity. A cell count does not give a modulus, so this is a separate statement.
-/

namespace Anderson3D.Bdry

open Set Filter Topology MeasureTheory intervalIntegral

noncomputable section

/-- Equal position with respect to all cuts. -/
def SameCell (S : Finset ℝ) (E E' : ℝ) : Prop := ∀ p ∈ S, p < E ↔ p < E'

/-- Piecewise polynomial functions with cells given by `S`. -/
def CellPoly (S : Finset ℝ) (N : ℕ) (K : ℝ) (g : ℝ → ℂ) : Prop :=
  ∃ c : ℕ → ℝ → ℂ, (∀ n E E', SameCell S E E' → c n E = c n E') ∧ (∀ n E, ‖c n E‖ ≤ K) ∧
    ∀ E, g E = ∑ n ∈ Finset.range N, c n E * (E : ℂ) ^ n

variable {S : Finset ℝ} {N : ℕ} {K : ℝ} {g : ℝ → ℂ}

/-! ## One-sided limits -/

lemma exists_gap (S : Finset ℝ) (a : ℝ) : ∃ r : ℝ, 0 < r ∧ (∀ p ∈ S, p ≤ a ∨ a + r ≤ p) ∧ ∀ p ∈ S, a ≤ p ∨ p ≤ a - r := by
  induction S using Finset.induction_on with
  | empty => exact ⟨1, one_pos, by simp, by simp⟩
  | insert p S _ ih =>
    obtain ⟨r, hr, h1, h2⟩ := ih
    by_cases hp : p = a
    · refine ⟨r, hr, fun q hq => ?_, fun q hq => ?_⟩
      · rcases Finset.mem_insert.1 hq with rfl | hq
        · exact Or.inl hp.le
        · exact h1 q hq
      · rcases Finset.mem_insert.1 hq with rfl | hq
        · exact Or.inl hp.ge
        · exact h2 q hq
    · have hpa : 0 < |p - a| := abs_pos.2 (sub_ne_zero.2 hp)
      refine ⟨min r |p - a|, lt_min hr hpa, fun q hq => ?_, fun q hq => ?_⟩
      · rcases Finset.mem_insert.1 hq with rfl | hq
        · rcases le_total q a with h | h
          · exact Or.inl h
          · exact Or.inr (by linarith [min_le_right r |q - a|, abs_of_nonneg (sub_nonneg.2 h)])
        · exact (h1 q hq).imp id fun h => by linarith [min_le_left r |p - a|]
      · rcases Finset.mem_insert.1 hq with rfl | hq
        · rcases le_total a q with h | h
          · exact Or.inl h
          · exact Or.inr (by linarith [min_le_right r |q - a|, abs_of_nonpos (sub_nonpos.2 h)])
        · exact (h2 q hq).imp id fun h => by linarith [min_le_left r |p - a|]

/-- A polynomial with frozen coefficients is continuous. -/
lemma poly_cont (c : ℕ → ℂ) (N : ℕ) : Continuous fun E : ℝ => ∑ n ∈ Finset.range N, c n * (E : ℂ) ^ n := by fun_prop

lemma CellPoly.side_limits (h : CellPoly S N K g) (a : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ ∃ c₁ c₂ : ℂ, (∀ E ∈ Ioo a (a + r), ‖g E - c₁‖ ≤ ε) ∧ ∀ E ∈ Ioo (a - r) a, ‖g E - c₂‖ ≤ ε := by
  obtain ⟨c, h1, -, h3⟩ := h
  obtain ⟨r, hr, g1, g2⟩ := exists_gap S a
  have loc : ∀ e : ℝ, ∃ ρ : ℝ, 0 < ρ ∧ ∀ E : ℝ, |E - a| < ρ →
      ‖(∑ n ∈ Finset.range N, c n e * (E : ℂ) ^ n) - ∑ n ∈ Finset.range N, c n e * (a : ℂ) ^ n‖ ≤ ε := fun e => by
    obtain ⟨ρ, h4, h5⟩ := Metric.continuousAt_iff.1 (poly_cont (fun n => c n e) N).continuousAt ε hε
    exact ⟨ρ, h4, fun E hE => by simpa [dist_eq_norm] using (h5 (by simpa [Real.dist_eq] using hE)).le⟩
  obtain ⟨ρ₁, k1, k2⟩ := loc (a + r / 2)
  obtain ⟨ρ₂, k3, k4⟩ := loc (a - r / 2)
  refine ⟨min r (min ρ₁ ρ₂), lt_min hr (lt_min k1 k3), ∑ n ∈ Finset.range N, c n (a + r / 2) * (a : ℂ) ^ n,
    ∑ n ∈ Finset.range N, c n (a - r / 2) * (a : ℂ) ^ n, fun E hE => ?_, fun E hE => ?_⟩
  · have m1 := min_le_left r (min ρ₁ ρ₂)
    have m2 := (min_le_right r (min ρ₁ ρ₂)).trans (min_le_left _ _)
    have hs : SameCell S E (a + r / 2) := fun p hp => by
      rcases g1 p hp with h | h
      · exact ⟨fun _ => by linarith, fun _ => by linarith [hE.1]⟩
      · exact ⟨fun h' => by linarith [hE.2], fun h' => by linarith⟩
    rw [h3 E]
    simp_rw [h1 _ _ _ hs]
    exact k2 E (by rw [abs_of_pos (by linarith [hE.1])]; linarith [hE.2])
  · have m1 := min_le_left r (min ρ₁ ρ₂)
    have m2 := (min_le_right r (min ρ₁ ρ₂)).trans (min_le_right _ _)
    have hs : SameCell S E (a - r / 2) := fun p hp => by
      rcases g2 p hp with h | h
      · exact ⟨fun h' => by linarith [hE.2], fun h' => by linarith⟩
      · exact ⟨fun _ => by linarith, fun _ => by linarith [hE.1]⟩
    rw [h3 E]
    simp_rw [h1 _ _ _ hs]
    exact k4 E (by rw [abs_of_neg (by linarith [hE.2])]; linarith [hE.1])

/-! ## Integrals over cells -/

/-- A coefficient constant on cells, times a function whose integrals over intervals are at most `B`. -/
lemma cell_int {R : ℝ} {h : ℝ → ℂ} (hh : Continuous h) {B : ℝ} (hB : ∀ a b : ℝ, -R ≤ a → a ≤ b → b ≤ R → ‖∫ E in a..b, h E‖ ≤ B)
    (hK : 0 ≤ K) (S : Finset ℝ) : ∀ c : ℝ → ℂ, (∀ E E', SameCell S E E' → c E = c E') → (∀ E, ‖c E‖ ≤ K) →
      ∀ a b : ℝ, -R ≤ a → a ≤ b → b ≤ R → IntervalIntegrable (fun E => c E * h E) volume a b ∧
        ‖∫ E in a..b, c E * h E‖ ≤ ((S.card : ℝ) + 1) * (K * B) := by
  -- the constant case
  have const : ∀ (c : ℝ → ℂ) (a b : ℝ), (∀ E, ‖c E‖ ≤ K) → -R ≤ a → a ≤ b → b ≤ R → (∀ E ∈ Ioc a b, c E = c b) →
      IntervalIntegrable (fun E => c E * h E) volume a b ∧ ‖∫ E in a..b, c E * h E‖ ≤ K * B := fun c a b hcK ha hab hb hc => by
    have e : ∀ E ∈ uIoc a b, c b * h E = c E * h E := fun E hE => by rw [uIoc_of_le hab] at hE; rw [hc E hE]
    refine ⟨((hh.intervalIntegrable a b).const_mul (c b)).congr e, ?_⟩
    rw [← integral_congr_ae (Eventually.of_forall e), intervalIntegral.integral_const_mul, norm_mul]
    exact mul_le_mul (hcK b) (hB a b ha hab hb) (norm_nonneg _) hK
  induction S using Finset.induction_on_max with
  | empty =>
    intro c hc hcK a b ha hab hb
    have := const c a b hcK ha hab hb fun E _ => hc E b fun p hp => absurd hp (Finset.notMem_empty p)
    simpa using this
  | insert p S hS ih =>
    intro c hc hcK a b ha hab hb
    have hp : p ∉ S := fun h => lt_irrefl p (hS p h)
    rw [Finset.card_insert_of_notMem hp]
    push_cast
    have hKB : 0 ≤ K * B := mul_nonneg hK ((norm_nonneg _).trans (hB a b ha hab hb))
    -- to the left of `p` the function has the cuts `S`
    have hc' := ih (fun E => c (min E p)) (fun E E' hE => hc _ _ fun q hq => by
        rcases Finset.mem_insert.1 hq with rfl | hq
        · exact ⟨fun h => absurd (min_le_right E q) (not_le.2 h), fun h => absurd (min_le_right E' q) (not_le.2 h)⟩
        · have h1 := hS q hq
          have h2 := hE q hq
          simp only [lt_min_iff, h1, and_true]
          exact h2) fun E => hcK _
    have left : ∀ b' : ℝ, a ≤ b' → b' ≤ R → b' ≤ p → IntervalIntegrable (fun E => c E * h E) volume a b' ∧
        ‖∫ E in a..b', c E * h E‖ ≤ ((S.card : ℝ) + 1) * (K * B) := fun b' h1 h2 h3 => by
      obtain ⟨i1, i2⟩ := hc' a b' ha h1 h2
      have e : ∀ E ∈ uIoc a b', c (min E p) * h E = c E * h E := fun E hE => by
        rw [uIoc_of_le h1] at hE; rw [min_eq_left (hE.2.trans h3)]
      refine ⟨i1.congr e, ?_⟩
      rwa [← integral_congr_ae (Eventually.of_forall e)]
    have right : ∀ a' : ℝ, -R ≤ a' → a' ≤ b → p ≤ a' → IntervalIntegrable (fun E => c E * h E) volume a' b ∧
        ‖∫ E in a'..b, c E * h E‖ ≤ K * B := fun a' h1 h2 h3 => by
      refine const c a' b hcK h1 h2 hb fun E hE => hc E b fun q hq => ?_
      have h4 : q ≤ p := by
        rcases Finset.mem_insert.1 hq with rfl | hq
        · exact le_rfl
        · exact (hS q hq).le
      exact ⟨fun _ => by linarith [hE.1, hE.2], fun _ => by linarith [hE.1]⟩
    have hcard : 0 ≤ (S.card : ℝ) * (K * B) := by positivity
    rcases le_total b p with h1 | h1
    · obtain ⟨i1, i2⟩ := left b hab hb h1
      exact ⟨i1, i2.trans (by linarith)⟩
    · rcases le_total p a with h2 | h2
      · obtain ⟨i1, i2⟩ := right a ha hab h2
        exact ⟨i1, i2.trans (by linarith)⟩
      · obtain ⟨i1, i2⟩ := left p h2 (h1.trans hb) le_rfl
        obtain ⟨j1, j2⟩ := right p (ha.trans h2) h1 le_rfl
        refine ⟨i1.trans j1, ?_⟩
        rw [← integral_add_adjacent_intervals i1 j1]
        exact (norm_add_le _ _).trans (by linarith)

/-- One monomial against the oscillating exponential. -/
lemma mono_osc {R : ℝ} (hR : 1 ≤ R) (n : ℕ) {s : ℝ} (hs : s ≠ 0) {a b : ℝ} (ha : -R ≤ a) (hab : a ≤ b) (hb : b ≤ R) :
    ‖∫ E in a..b, (E : ℂ) ^ n * Complex.exp (-(Complex.I * s * E))‖ ≤ 2 * R ^ n * (1 + n) / |s| := by
  have hs' : (s : ℂ) ≠ 0 := by exact_mod_cast hs
  have hR0 : 0 < R := by linarith
  have hexp : ∀ E : ℝ, ‖Complex.exp (-(Complex.I * s * E))‖ = 1 := fun E => by
    rw [show -(Complex.I * s * E) = ((-(s * E) : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.norm_exp_ofReal_mul_I]
  have hv : ∀ E : ℝ, ‖Complex.I / s * Complex.exp (-(Complex.I * s * E))‖ = 1 / |s| := fun E => by
    rw [norm_mul, hexp, mul_one, norm_div, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs]
  have habs : ∀ E ∈ Icc a b, |E| ≤ R := fun E hE => abs_le.2 ⟨ha.trans hE.1, hE.2.trans hb⟩
  have ibp := integral_mul_deriv_eq_deriv_mul (a := a) (b := b) (u := fun E : ℝ => (E : ℂ) ^ n)
    (u' := fun E : ℝ => (n : ℂ) * (E : ℂ) ^ (n - 1)) (v := fun E : ℝ => Complex.I / s * Complex.exp (-(Complex.I * s * E)))
    (v' := fun E : ℝ => Complex.exp (-(Complex.I * s * E)))
    (fun E _ => by simpa using ((hasDerivAt_pow n (E : ℂ)).comp_ofReal))
    (fun E _ => by
      have h1 : HasDerivAt (fun E : ℝ => -(Complex.I * s * E)) (-(Complex.I * s)) E := by
        have h0 := (((hasDerivAt_id E).ofReal_comp).const_mul (Complex.I * (s : ℂ))).neg
        rw [Complex.ofReal_one, mul_one] at h0
        exact h0
      have h2 := (h1.cexp).const_mul (Complex.I / s)
      have e : Complex.I / s * (Complex.exp (-(Complex.I * s * E)) * -(Complex.I * s)) =
          Complex.exp (-(Complex.I * s * E)) := by
        rw [div_mul_eq_mul_div, div_eq_iff hs']
        linear_combination (-(Complex.exp (-(Complex.I * s * E)) * s)) * Complex.I_sq
      rwa [e] at h2)
    (Continuous.intervalIntegrable (by fun_prop) _ _) (Continuous.intervalIntegrable (by fun_prop) _ _)
  rw [ibp]
  have hs0 : 0 < |s| := abs_pos.2 hs
  have hRn : 0 < R ^ n := by positivity
  have t : ∀ E ∈ Icc a b, ‖(E : ℂ) ^ n * (Complex.I / s * Complex.exp (-(Complex.I * s * E)))‖ ≤ R ^ n * (1 / |s|) := fun E hE => by
    rw [norm_mul, hv, norm_pow, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (habs E hE) n) (by positivity)
  have t3 : ‖∫ E in a..b, (n : ℂ) * (E : ℂ) ^ (n - 1) * (Complex.I / s * Complex.exp (-(Complex.I * s * E)))‖ ≤
      n * R ^ (n - 1) * (1 / |s|) * |b - a| := by
    refine norm_integral_le_of_norm_le_const fun E hE => ?_
    rw [uIoc_of_le hab] at hE
    rw [norm_mul, hv, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, Complex.norm_natCast]
    gcongr
    exact habs E (Ioc_subset_Icc_self hE)
  have t4 : (n : ℝ) * R ^ (n - 1) * (1 / |s|) * |b - a| ≤ 2 * n * R ^ n * (1 / |s|) := by
    rw [abs_of_nonneg (show 0 ≤ b - a by linarith)]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · have e : R ^ n = R ^ (n - 1) * R := by rw [← pow_succ, Nat.sub_add_cancel hn]
      rw [e]
      have : b - a ≤ 2 * R := by linarith
      calc _ ≤ (n : ℝ) * R ^ (n - 1) * (1 / |s|) * (2 * R) := by gcongr
        _ = _ := by ring
  refine (norm_sub_le _ _).trans ?_
  have t5 := norm_sub_le ((b : ℂ) ^ n * (Complex.I / s * Complex.exp (-(Complex.I * s * b))))
    ((a : ℂ) ^ n * (Complex.I / s * Complex.exp (-(Complex.I * s * a))))
  have e : 2 * R ^ n * (1 + n) / |s| = R ^ n * (1 / |s|) + R ^ n * (1 / |s|) + 2 * n * R ^ n * (1 / |s|) := by ring
  rw [e]
  linarith [t b (right_mem_Icc.2 hab), t a (left_mem_Icc.2 hab)]

/-- **The oscillating integral of a piecewise polynomial.** -/
theorem CellPoly.osc_int (hK : 0 ≤ K) (h : CellPoly S N K g) {R : ℝ} (hR : 1 ≤ R) {s : ℝ} (hs : s ≠ 0) {a b : ℝ}
    (ha : -R ≤ a) (hab : a ≤ b) (hb : b ≤ R) :
    IntervalIntegrable (fun E : ℝ => g E * Complex.exp (-(Complex.I * s * E))) volume a b ∧
      ‖∫ E in a..b, g E * Complex.exp (-(Complex.I * s * E))‖ ≤
        ((S.card : ℝ) + 1) * (2 * K * N * R ^ N * (1 + N)) / |s| := by
  obtain ⟨c, h1, h2, h3⟩ := h
  have hs0 : 0 < |s| := abs_pos.2 hs
  have e : ∀ E : ℝ, g E * Complex.exp (-(Complex.I * s * E)) =
      ∑ n ∈ Finset.range N, c n E * ((E : ℂ) ^ n * Complex.exp (-(Complex.I * s * E))) := fun E => by
    rw [h3 E, Finset.sum_mul]
    exact Finset.sum_congr rfl fun n _ => mul_assoc _ _ _
  have key := fun n : ℕ => cell_int (R := R) (h := fun E : ℝ => (E : ℂ) ^ n * Complex.exp (-(Complex.I * s * E)))
    (by fun_prop) (fun a b => mono_osc hR n hs) hK S (c n) (h1 n) (h2 n) a b ha hab hb
  simp_rw [e]
  refine ⟨?_, ?_⟩
  · have h5 := IntervalIntegrable.sum (Finset.range N) fun n _ => (key n).1
    convert h5 using 1
    funext E
    rw [Finset.sum_apply]
  rw [integral_finsetSum fun n _ => (key n).1]
  refine (norm_sum_le_of_le (f := fun n => ∫ E in a..b, c n E * ((E : ℂ) ^ n * Complex.exp (-(Complex.I * s * E))))
    (n := fun _ => ((S.card : ℝ) + 1) * (K * (2 * R ^ N * (1 + N) / |s|))) _ fun n hn => (key n).2.trans ?_).trans ?_
  · have hn' : n ≤ N := (Finset.mem_range.1 hn).le
    have : R ^ n ≤ R ^ N := pow_le_pow_right₀ hR hn'
    have h5 : (n : ℝ) ≤ N := by exact_mod_cast hn'
    gcongr
  · rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    exact le_of_eq (by ring)

/-! ## The rate -/

/-- Approximation at every scale by functions with a number of cells of size `exp (A j³)`. -/
def CellApprox (f : ℝ → ℂ) (u v A κ M : ℝ) (N j₀ : ℕ) : Prop :=
  ∀ j : ℕ, j₀ ≤ j → ∃ (S : Finset ℝ) (g : ℝ → ℂ), (S.card : ℝ) ≤ M * Real.exp (A * (1 + (j : ℝ)) ^ 3) ∧
    CellPoly S N M g ∧ ∀ᵐ E : ℝ, E ∈ Ioo u v → ‖f E - g E‖ ≤ M * Real.exp (-(κ * j))

lemma CellApprox.imag {f : ℝ → ℂ} {u v A κ M : ℝ} {N j₀ : ℕ} (h : CellApprox f u v A κ M N j₀) :
    CellApprox (fun E => ((f E).im : ℂ)) u v A κ M N j₀ := by
  intro j hj
  obtain ⟨S, g, h1, ⟨c, k1, k2, k3⟩, h3⟩ := h j hj
  refine ⟨S, fun E => ((g E).im : ℂ), h1, ⟨fun n E => ((c n E).im : ℂ), fun n E E' hE => by simp only [k1 n E E' hE],
    fun n E => ?_, fun E => ?_⟩, ?_⟩
  · rw [Complex.norm_real]
    exact (Complex.abs_im_le_norm _).trans (k2 n E)
  · simp only [k3 E, Complex.im_sum, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [← Complex.ofReal_pow, Complex.im_mul_ofReal, Complex.ofReal_mul]
  · filter_upwards [h3] with E hE hEI
    rw [← Complex.ofReal_sub, ← Complex.sub_im, Complex.norm_real]
    exact (Complex.abs_im_le_norm _).trans (hE hEI)

set_option maxHeartbeats 1600000 in
/-- **Decay in time at the rate `exp (-c (log (2 + |s|))^(1/3))`.** The rate `c` depends on `A` and `κ` only. -/
theorem CellApprox.decay {A κ : ℝ} (hA : 0 < A) (hκ : 0 < κ) : ∃ c : ℝ, 0 < c ∧
    ∀ (f : ℝ → ℂ) (u v M : ℝ) (N j₀ : ℕ), u < v → 0 ≤ M → AEStronglyMeasurable f (volume.restrict (Ioo u v)) →
      (∀ᵐ E : ℝ, E ∈ Ioo u v → ‖f E‖ ≤ M) → CellApprox f u v A κ M N j₀ →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ s a b : ℝ, u ≤ a → a ≤ b → b ≤ v →
        ‖∫ E in a..b, f E * Complex.exp (-(Complex.I * s * E))‖ ≤ C * Real.exp (-(c * Real.log (2 + |s|) ^ (1 / 3 : ℝ))) := by
  -- the scale used at the time `s` is `⌊θ L^(1/3)⌋`, `L = log (2 + |s|)`
  set θ : ℝ := min 1 (1 / (8 * A)) with hθ
  have hθ0 : 0 < θ := lt_min one_pos (by positivity)
  have hθ1 : θ ≤ 1 := min_le_left _ _
  have hθA : 4 * A * θ ^ 3 ≤ 1 / 2 := by
    have h1 : θ ^ 3 ≤ θ := pow_le_of_le_one hθ0.le hθ1 (by norm_num)
    have h2 : θ ≤ 1 / (8 * A) := min_le_right _ _
    calc 4 * A * θ ^ 3 ≤ 4 * A * (1 / (8 * A)) := by gcongr; exact h1.trans h2
      _ = 1 / 2 := by field_simp; norm_num
  refine ⟨min (κ * θ) (1 / 2), lt_min (by positivity) (by norm_num), fun f u v M N j₀ huv hM hfm hfb hf => ?_⟩
  set c : ℝ := min (κ * θ) (1 / 2) with hc
  have hc0 : 0 < c := lt_min (by positivity) (by norm_num)
  set R : ℝ := max 1 (max |u| |v|) with hR
  have hR1 : 1 ≤ R := le_max_left _ _
  have hRu : -R ≤ u := by have := neg_abs_le u; have := (le_max_left |u| |v|).trans (le_max_right 1 _); linarith
  have hRv : v ≤ R := (le_abs_self v).trans ((le_max_right |u| |v|).trans (le_max_right 1 _))
  set P : ℝ := 2 * M * N * R ^ N * (1 + N) with hP
  have hP0 : 0 ≤ P := by positivity
  -- times where the trivial bound is used
  set L₀ : ℝ := max (Real.log 3) (((j₀ : ℝ) + 1) / θ) ^ 3 with hL₀
  have hmax1 : 1 ≤ max (Real.log 3) (((j₀ : ℝ) + 1) / θ) := by
    refine le_max_of_le_right ?_
    rw [le_div_iff₀ hθ0]
    have : (0 : ℝ) ≤ j₀ := Nat.cast_nonneg _
    linarith
  set C₁ : ℝ := M * (v - u) * Real.exp (c * max (Real.log 3) (((j₀ : ℝ) + 1) / θ)) with hC₁
  set C₂ : ℝ := M * (v - u) * Real.exp κ + 3 * P * (M * Real.exp (4 * A) + 1) with hC₂
  have hvu : 0 < v - u := by linarith
  have hC10 : 0 ≤ C₁ := by positivity
  have hC20 : 0 ≤ C₂ := by positivity
  refine ⟨C₁ + C₂, by positivity, fun s a b ha hab hb => ?_⟩
  have hexp : ∀ E : ℝ, ‖Complex.exp (-(Complex.I * s * E))‖ = 1 := fun E => by
    rw [show -(Complex.I * s * E) = ((-(s * E) : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.norm_exp_ofReal_mul_I]
  have hsub : ∀ᵐ E : ℝ, E ∈ uIoc a b → E ∈ Ioo u v := by
    have h1 : ∀ᵐ E : ℝ, E ≠ v := by simp [ae_iff, measure_singleton]
    filter_upwards [h1] with E hE hEI
    rw [uIoc_of_le hab] at hEI
    exact ⟨ha.trans_lt hEI.1, lt_of_le_of_ne (hEI.2.trans hb) hE⟩
  -- integral of an almost everywhere small function
  have small : ∀ (φ : ℝ → ℂ) (δ : ℝ), 0 ≤ δ → (∀ᵐ E : ℝ, E ∈ Ioo u v → ‖φ E‖ ≤ δ) → ‖∫ E in a..b, φ E‖ ≤ δ * (v - u) := by
    intro φ δ hδ hφ
    have h1 : ∀ᵐ E : ℝ, E ∈ uIoc a b → ‖φ E‖ ≤ δ := by
      filter_upwards [hφ, hsub] with E h2 h3 h4 using h2 (h3 h4)
    refine (norm_integral_le_of_norm_le_const_ae h1).trans ?_
    rw [abs_of_nonneg (show 0 ≤ b - a by linarith)]
    exact mul_le_mul_of_nonneg_left (by linarith) hδ
  set L : ℝ := Real.log (2 + |s|) with hL
  have hLpos : 0 < L := Real.log_pos (by linarith [abs_nonneg s])
  set X : ℝ := L ^ (1 / 3 : ℝ) with hX
  have hX0 : 0 < X := Real.rpow_pos_of_pos hLpos _
  have hX3 : X ^ 3 = L := by
    rw [hX, ← Real.rpow_natCast, ← Real.rpow_mul hLpos.le]; norm_num
  by_cases hcase : X ≤ max (Real.log 3) (((j₀ : ℝ) + 1) / θ)
  · -- bounded times
    have h1 := small (fun E => f E * Complex.exp (-(Complex.I * s * E))) M hM (by
      filter_upwards [hfb] with E hE hEI
      rw [norm_mul, hexp, mul_one]; exact hE hEI)
    have h2 : 1 ≤ Real.exp (c * max (Real.log 3) (((j₀ : ℝ) + 1) / θ)) * Real.exp (-(c * X)) := by
      rw [← Real.exp_add]
      exact Real.one_le_exp (by nlinarith)
    have h3 : M * (v - u) ≤ C₁ * Real.exp (-(c * X)) := by
      rw [hC₁, mul_assoc]
      exact le_mul_of_one_le_right (by positivity) h2
    have h4 : 0 ≤ C₂ * Real.exp (-(c * X)) := by positivity
    rw [add_mul]
    linarith
  · -- large times
    rw [not_le] at hcase
    have hX1 : 1 ≤ X := hmax1.trans hcase.le
    have hXj : ((j₀ : ℝ) + 1) / θ < X := (le_max_right _ _).trans_lt hcase
    have hLX : X ≤ L := by rw [← hX3]; exact le_self_pow₀ hX1 (by norm_num)
    have hL3 : Real.log 3 < L := ((le_max_left _ _).trans_lt hcase).trans_le hLX
    have hs1 : 1 < |s| := by
      have h1 := (Real.log_lt_log_iff (by norm_num) (by linarith [abs_nonneg s])).1 hL3
      linarith
    have hs0 : s ≠ 0 := fun h => by rw [h, abs_zero] at hs1; linarith
    set j : ℕ := ⌊θ * X⌋₊ with hj
    have hjle : (j : ℝ) ≤ θ * X := Nat.floor_le (by positivity)
    have hjgt : θ * X < j + 1 := Nat.lt_floor_add_one _
    have hjj : j₀ ≤ j := by
      refine Nat.le_floor ?_
      rw [div_lt_iff₀ hθ0] at hXj
      linarith
    obtain ⟨S, g, g1, g2, g3⟩ := hf j hjj
    obtain ⟨i1, i2⟩ := g2.osc_int hM hR1 hs0 (hRu.trans ha) hab (hb.trans hRv)
    have hfi : IntervalIntegrable (fun E : ℝ => f E * Complex.exp (-(Complex.I * s * E))) volume a b := by
      have h1 : IntegrableOn f (Ioo u v) := by
        refine Integrable.of_bound hfm M ?_
        rw [ae_restrict_iff' measurableSet_Ioo]
        exact hfb
      have h2 : IntegrableOn f (Ioc a b) := by
        rw [integrableOn_Ioc_iff_integrableOn_Ioo]
        exact h1.mono_set (Ioo_subset_Ioo ha hb)
      have h3 : IntervalIntegrable f volume a b := (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).2 h2
      exact h3.mul_continuousOn (by fun_prop)
    have e1 : ∫ E in a..b, f E * Complex.exp (-(Complex.I * s * E)) =
        (∫ E in a..b, (f E - g E) * Complex.exp (-(Complex.I * s * E))) +
          ∫ E in a..b, g E * Complex.exp (-(Complex.I * s * E)) := by
      have h1 := integral_sub hfi i1
      have h2 : ∫ E in a..b, (f E - g E) * Complex.exp (-(Complex.I * s * E)) =
          ∫ E in a..b, (f E * Complex.exp (-(Complex.I * s * E)) - g E * Complex.exp (-(Complex.I * s * E))) := by
        congr 1; funext E; ring
      rw [h2, h1]; ring
    have b1 := small (fun E => (f E - g E) * Complex.exp (-(Complex.I * s * E))) (M * Real.exp (-(κ * j))) (by positivity) (by
      filter_upwards [g3] with E hE hEI
      rw [norm_mul, hexp, mul_one]; exact hE hEI)
    have q1 : Real.exp (-(κ * j)) ≤ Real.exp κ * Real.exp (-(c * X)) := by
      rw [← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      have h1 : c * X ≤ κ * θ * X := mul_le_mul_of_nonneg_right (min_le_left _ _) hX0.le
      nlinarith [mul_lt_mul_of_pos_left hjgt hκ]
    have q2 : A * (1 + (j : ℝ)) ^ 3 ≤ 4 * A + L / 2 := by
      have h1 : (1 + (j : ℝ)) ^ 3 ≤ 4 * (1 + (θ * X) ^ 3) := by
        have h2 : (0 : ℝ) ≤ j := Nat.cast_nonneg _
        have h3 : (1 + (j : ℝ)) ^ 3 ≤ (1 + θ * X) ^ 3 := by gcongr
        have h4 : 0 ≤ θ * X := by positivity
        nlinarith [mul_nonneg (by linarith : 0 ≤ 1 + θ * X) (sq_nonneg (1 - θ * X))]
      have h5 : (θ * X) ^ 3 = θ ^ 3 * L := by rw [mul_pow, hX3]
      rw [h5] at h1
      calc A * (1 + (j : ℝ)) ^ 3 ≤ A * (4 * (1 + θ ^ 3 * L)) := mul_le_mul_of_nonneg_left h1 hA.le
        _ = 4 * A + (4 * A * θ ^ 3) * L := by ring
        _ ≤ 4 * A + 1 / 2 * L := by gcongr
        _ = _ := by ring
    have q3 : (S.card : ℝ) + 1 ≤ (M * Real.exp (4 * A) + 1) * Real.exp (L / 2) := by
      have h1 : Real.exp (A * (1 + (j : ℝ)) ^ 3) ≤ Real.exp (4 * A) * Real.exp (L / 2) := by
        rw [← Real.exp_add]; exact Real.exp_le_exp.2 q2
      have h2 : 1 ≤ Real.exp (L / 2) := Real.one_le_exp (by positivity)
      have h3 := mul_le_mul_of_nonneg_left h1 hM
      nlinarith
    have q4 : Real.exp (L / 2) / |s| ≤ 3 * Real.exp (-(c * X)) := by
      have h1 : Real.exp L = 2 + |s| := Real.exp_log (by linarith [abs_nonneg s])
      have h2 : Real.exp (L / 2) * Real.exp (L / 2) = 2 + |s| := by rw [← Real.exp_add, add_halves, h1]
      have h3 : Real.exp (-(L / 2)) ≤ Real.exp (-(c * X)) := by
        refine Real.exp_le_exp.2 ?_
        have h4 : c * X ≤ 1 / 2 * L := mul_le_mul (min_le_right _ _) hLX hX0.le (by norm_num)
        linarith
      refine le_trans ?_ (mul_le_mul_of_nonneg_left h3 (by norm_num : (0 : ℝ) ≤ 3))
      rw [Real.exp_neg, div_le_iff₀ (by linarith), ← div_eq_mul_inv, div_mul_eq_mul_div, le_div_iff₀ (Real.exp_pos _), h2]
      linarith
    rw [e1]
    refine (norm_add_le _ _).trans ?_
    have b2 : ‖∫ E in a..b, g E * Complex.exp (-(Complex.I * s * E))‖ ≤
        3 * P * (M * Real.exp (4 * A) + 1) * Real.exp (-(c * X)) := by
      refine i2.trans ?_
      calc ((S.card : ℝ) + 1) * (2 * M * N * R ^ N * (1 + N)) / |s|
          ≤ ((M * Real.exp (4 * A) + 1) * Real.exp (L / 2)) * P / |s| := by gcongr
        _ = P * (M * Real.exp (4 * A) + 1) * (Real.exp (L / 2) / |s|) := by ring
        _ ≤ P * (M * Real.exp (4 * A) + 1) * (3 * Real.exp (-(c * X))) := by gcongr
        _ = _ := by ring
    have b3 : M * Real.exp (-(κ * j)) * (v - u) ≤ M * (v - u) * Real.exp κ * Real.exp (-(c * X)) := by
      calc M * Real.exp (-(κ * j)) * (v - u) = M * (v - u) * Real.exp (-(κ * j)) := by ring
        _ ≤ M * (v - u) * (Real.exp κ * Real.exp (-(c * X))) := by gcongr
        _ = _ := by ring
    have b4 : 0 ≤ C₁ * Real.exp (-(c * X)) := by positivity
    have e5 : (C₁ + C₂) * Real.exp (-(c * X)) = C₁ * Real.exp (-(c * X)) +
        (M * (v - u) * Real.exp κ * Real.exp (-(c * X)) +
          3 * P * (M * Real.exp (4 * A) + 1) * Real.exp (-(c * X))) := by rw [hC₂]; ring
    rw [e5]
    linarith

/-! ## From a modulus of continuity -/

/-- **A modulus of continuity bounds the oscillating integral**: `ω` bounds the change over the distance `π / |s|`. -/
theorem osc_int_of_modulus {f : ℝ → ℂ} {a b M ω s : ℝ} (hab : a ≤ b) (hf : ContinuousOn f (Icc a b)) (hs : s ≠ 0)
    (hM : 0 ≤ M) (hω : 0 ≤ ω) (hb : ∀ E ∈ Icc a b, ‖f E‖ ≤ M)
    (hm : ∀ E, a ≤ E → E + Real.pi / |s| ≤ b → ‖f E - f (E + Real.pi / |s|)‖ ≤ ω) :
    ‖∫ E in a..b, f E * Complex.exp (-(Complex.I * s * E))‖ ≤ (b - a) * ω / 2 + M * (Real.pi / |s|) := by
  have hs0 : 0 < |s| := abs_pos.2 hs
  set h : ℝ := Real.pi / |s| with hh
  have hh0 : 0 < h := div_pos Real.pi_pos hs0
  set e : ℝ → ℂ := fun E => Complex.exp (-(Complex.I * s * E)) with he
  have hexp : ∀ E : ℝ, ‖e E‖ = 1 := fun E => by
    rw [he]
    dsimp only
    rw [show -(Complex.I * s * E) = ((-(s * E) : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.norm_exp_ofReal_mul_I]
  have hshift : ∀ E : ℝ, e (E + h) = -e E := fun E => by
    have h1 : Complex.exp (-(Complex.I * s * h)) = -1 := by
      rcases lt_or_gt_of_ne hs with h2 | h2
      · have h3 : s * h = -Real.pi := by rw [hh, abs_of_neg h2]; field_simp
        rw [show -(Complex.I * s * h) = -(((s * h : ℝ) : ℂ) * Complex.I) by push_cast; ring, h3]
        push_cast
        rw [neg_mul, neg_neg, Complex.exp_pi_mul_I]
      · have h3 : s * h = Real.pi := by rw [hh, abs_of_pos h2]; field_simp
        rw [show -(Complex.I * s * h) = -(((s * h : ℝ) : ℂ) * Complex.I) by push_cast; ring, h3, Complex.exp_neg,
          Complex.exp_pi_mul_I]
        norm_num
    simp only [he]
    rw [show -(Complex.I * s * ((E + h : ℝ) : ℂ)) = -(Complex.I * s * E) + -(Complex.I * s * h) by push_cast; ring,
      Complex.exp_add, h1, mul_neg_one]
  have hec : Continuous e := by rw [he]; fun_prop
  have hint : ∀ p q : ℝ, a ≤ p → p ≤ q → q ≤ b → IntervalIntegrable (fun E => f E * e E) volume p q := fun p q h1 h2 h3 =>
    ContinuousOn.intervalIntegrable (by
      rw [uIcc_of_le h2]
      exact (hf.mono (Icc_subset_Icc h1 h3)).mul hec.continuousOn)
  have triv : ∀ p q : ℝ, a ≤ p → p ≤ q → q ≤ b → ‖∫ E in p..q, f E * e E‖ ≤ M * (q - p) := fun p q h1 h2 h3 => by
    have := norm_integral_le_of_norm_le_const (a := p) (b := q) (f := fun E => f E * e E) (C := M) fun E hE => by
      rw [uIoc_of_le h2] at hE
      rw [norm_mul, hexp, mul_one]
      exact hb E ⟨h1.trans hE.1.le, hE.2.trans h3⟩
    rwa [abs_of_nonneg (by linarith)] at this
  have hba : 0 ≤ b - a := by linarith
  by_cases hc : b - a ≤ h
  · refine (triv a b le_rfl hab le_rfl).trans ?_
    have h1 := mul_le_mul_of_nonneg_left hc hM
    have h2 : 0 ≤ (b - a) * ω / 2 := by positivity
    linarith
  · rw [not_le] at hc
    have e1 : ∫ E in a..(b - h), f (E + h) * e E = -∫ E in (a + h)..b, f E * e E := by
      have h1 := integral_comp_add_right (a := a) (b := b - h) (fun E => f E * e E) h
      rw [sub_add_cancel] at h1
      rw [← h1, ← intervalIntegral.integral_neg]
      refine integral_congr fun E _ => ?_
      rw [hshift]
      ring
    have i1 := hint a (b - h) le_rfl (by linarith) (by linarith)
    have i2 : IntervalIntegrable (fun E => f (E + h) * e E) volume a (b - h) :=
      ContinuousOn.intervalIntegrable (by
        rw [uIcc_of_le (by linarith)]
        refine ContinuousOn.mul (hf.comp (by fun_prop) fun E hE => ⟨by linarith [hE.1], by linarith [hE.2]⟩) hec.continuousOn)
    have e2 : (2 : ℂ) * ∫ E in a..b, f E * e E = (∫ E in a..(b - h), (f E - f (E + h)) * e E) +
        (∫ E in (b - h)..b, f E * e E) + ∫ E in a..(a + h), f E * e E := by
      have h1 : ∫ E in a..(b - h), (f E - f (E + h)) * e E =
          (∫ E in a..(b - h), f E * e E) - ∫ E in a..(b - h), f (E + h) * e E := by
        rw [← integral_sub i1 i2]
        exact integral_congr fun E _ => sub_mul _ _ _
      have h2 := integral_add_adjacent_intervals i1 (hint (b - h) b (by linarith) (by linarith) le_rfl)
      have h3 := integral_add_adjacent_intervals (hint a (a + h) le_rfl (by linarith) (by linarith))
        (hint (a + h) b (by linarith) (by linarith) le_rfl)
      rw [h1, e1]
      linear_combination -h2 - h3
    have b1 : ‖∫ E in a..(b - h), (f E - f (E + h)) * e E‖ ≤ ω * (b - a) := by
      have := norm_integral_le_of_norm_le_const (a := a) (b := b - h) (f := fun E => (f E - f (E + h)) * e E) (C := ω)
        fun E hE => by
          rw [uIoc_of_le (by linarith)] at hE
          rw [norm_mul, hexp, mul_one]
          exact hm E hE.1.le (by linarith [hE.2])
      rw [abs_of_nonneg (by linarith)] at this
      exact this.trans (mul_le_mul_of_nonneg_left (by linarith) hω)
    have b2 := triv (b - h) b (by linarith) (by linarith) le_rfl
    have b3 := triv a (a + h) le_rfl (by linarith) (by linarith)
    rw [show b - (b - h) = h by ring] at b2
    rw [show a + h - a = h by ring] at b3
    have b4 : ‖(2 : ℂ) * ∫ E in a..b, f E * e E‖ ≤ ω * (b - a) + M * h + M * h := by
      rw [e2]
      exact (norm_add₃_le).trans (by linarith)
    rw [norm_mul, Complex.norm_ofNat] at b4
    linarith

end

end Anderson3D.Bdry
