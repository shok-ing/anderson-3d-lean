import Anderson3D.BdryMoll

/-!
# Weak boundary values: existence with a bound, and a countable set of test functions

* `testNorm φ` : `∫ |φ| + ∫ |φ'| + ∫ |φ''|`.
* `pair_cauchy`, `pair_bound` : the pairing of a function of class `HalfPlane` with a test function converges at the rate `√η` and is bounded, with constants proportional to `testNorm`.
* `exists_dense_tests` : a sequence of test functions in `(u, v)` which is dense for `testNorm`.
* **`weakBdry_of_dense`** : convergence along one sequence of heights, for the functions of this sequence only, gives the weak boundary value.
-/

namespace Anderson3D.Bdry

open Set Filter Topology MeasureTheory

noncomputable section

/-- Size of a test function. -/
def testNorm (φ : ℝ → ℝ) : ℝ := (∫ s, |φ s|) + (∫ s, |deriv φ s|) + ∫ s, |deriv (deriv φ) s|

/-- Pairing on the line at height `y`. -/
def pair (φ : ℝ → ℝ) (F : ℂ → ℂ) (y : ℝ) : ℂ := ∫ E : ℝ, (φ E : ℂ) * F (E + y * Complex.I)

variable {φ ψ : ℝ → ℝ} {F : ℂ → ℂ} {C u v : ℝ}

lemma testNorm_nonneg (φ : ℝ → ℝ) : 0 ≤ testNorm φ :=
  add_nonneg (add_nonneg (integral_nonneg fun _ => abs_nonneg _) (integral_nonneg fun _ => abs_nonneg _))
    (integral_nonneg fun _ => abs_nonneg _)

lemma l1_le_testNorm (φ : ℝ → ℝ) : ∫ s, |φ s| ≤ testNorm φ := by
  have h1 : 0 ≤ ∫ s, |deriv φ s| := integral_nonneg fun _ => abs_nonneg _
  have h2 : 0 ≤ ∫ s, |deriv (deriv φ) s| := integral_nonneg fun _ => abs_nonneg _
  unfold testNorm; linarith

lemma testNorm_reflect (φ : ℝ → ℝ) : testNorm (fun s => φ (0 - s)) = testNorm φ := by
  have d1 : ∀ g : ℝ → ℝ, deriv (fun s => g (0 - s)) = fun s => -deriv g (0 - s) := fun g => by
    funext s; exact deriv_comp_const_sub g 0 s
  have d2 : deriv (deriv fun s => φ (0 - s)) = fun s => deriv (deriv φ) (0 - s) := by
    rw [d1 φ]
    funext s
    rw [deriv.fun_neg, deriv_comp_const_sub (deriv φ) 0 s, neg_neg]
  unfold testNorm
  rw [d2, d1 φ]
  simp only [abs_neg]
  rw [integral_sub_left_eq_self (fun s => |φ s|) volume 0, integral_sub_left_eq_self (fun s => |deriv φ s|) volume 0,
    integral_sub_left_eq_self (fun s => |deriv (deriv φ) s|) volume 0]

lemma pair_eq_moll (φ : ℝ → ℝ) (F : ℂ → ℂ) (y : ℝ) : pair φ F y = moll (fun s => φ (0 - s)) F ((0 : ℝ) + y * Complex.I) := by
  rw [moll_eq]
  unfold pair
  simp only [sub_sub_cancel]

lemma pair_cauchy (h : HalfPlane F C) (hφ : IsTest φ) {y y' : ℝ} (hy : 0 < y) (hyy : y ≤ y') (hy1 : y' ≤ 1) :
    ‖pair φ F y' - pair φ F y‖ ≤ 8 * (testNorm φ * C) * Real.sqrt y' := by
  have h1 := moll_cauchy_const h (hφ.reflect 0) (x := 0) hy hyy hy1
  rw [← pair_eq_moll, ← pair_eq_moll, ← add_mul, ← add_mul] at h1
  rw [← testNorm_reflect φ]
  exact h1

lemma pair_bound (h : HalfPlane F C) (hφ : IsTest φ) {y : ℝ} (hy : 0 < y) (hy1 : y ≤ 1) :
    ‖pair φ F y‖ ≤ 10 * (testNorm φ * C) := by
  have h1 := pair_cauchy h hφ hy hy1 le_rfl
  rw [Real.sqrt_one, mul_one] at h1
  have h2 := moll_norm h (hφ.reflect 0) (z := (0 : ℝ) + (1 : ℝ) * Complex.I) (by rw [im_line]; exact one_pos)
  rw [← pair_eq_moll, im_line, integral_sub_left_eq_self (fun s => |φ s|) volume 0] at h2
  have h3 := mul_le_mul_of_nonneg_right (l1_le_testNorm φ) h.nonneg
  have h4 := norm_sub_norm_le (pair φ F y) (pair φ F 1)
  rw [norm_sub_rev] at h4
  norm_num at h2
  linarith

lemma IsTest.sub (hφ : IsTest φ) (hψ : IsTest ψ) : IsTest fun s => φ s - ψ s :=
  ⟨hφ.smooth.sub hψ.smooth, hφ.supp.sub hψ.supp⟩

lemma deriv_out (hs : tsupport φ ⊆ Ioo u v) : tsupport (deriv φ) ⊆ Ioo u v :=
  (closure_minimal (support_deriv_subset) (isClosed_tsupport φ)).trans hs

lemma zero_out (hs : tsupport φ ⊆ Ioo u v) {E : ℝ} (hE : E ∉ Ioo u v) : φ E = 0 := by
  by_contra h
  exact hE (hs (subset_tsupport φ h))

lemma l1_small (huv : u ≤ v) (hs : ∀ E ∉ Ioo u v, φ E = 0) {ε : ℝ} (hb : ∀ E ∈ Icc u v, |φ E| ≤ ε) :
    ∫ E, |φ E| ≤ ε * (v - u) := by
  have h1 : ∫ E, |φ E| = ∫ E in Ioo u v, |φ E| :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero fun E hE => by rw [hs E hE, abs_zero]).symm
  have h2 := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := Ioo u v) (f := fun E => |φ E|) (C := ε)
    (by simp) fun E hE => by rw [Real.norm_eq_abs, abs_abs]; exact hb E (Ioo_subset_Icc_self hE)
  rw [h1]
  refine (le_abs_self _).trans ?_
  rw [← Real.norm_eq_abs]
  refine h2.trans (le_of_eq ?_)
  rw [Real.volume_real_Ioo_of_le huv]

/-- **A dense sequence of test functions.** -/
theorem exists_dense_tests (huv : u ≤ v) : ∃ φ : ℕ → ℝ → ℝ, (∀ k, IsTest (φ k) ∧ tsupport (φ k) ⊆ Ioo u v) ∧
    ∀ ψ : ℝ → ℝ, IsTest ψ → tsupport ψ ⊆ Ioo u v → ∀ ε : ℝ, 0 < ε → ∃ k, testNorm (fun s => ψ s - φ k s) ≤ ε := by
  let T : Type := {φ : ℝ → ℝ // IsTest φ ∧ tsupport φ ⊆ Ioo u v}
  let G : T → C(Icc u v, ℝ) × C(Icc u v, ℝ) × C(Icc u v, ℝ) := fun φ =>
    (⟨fun x => φ.1 x, φ.2.1.cont.comp continuous_subtype_val⟩,
      ⟨fun x => deriv φ.1 x, φ.2.1.deriv.cont.comp continuous_subtype_val⟩,
      ⟨fun x => deriv (deriv φ.1) x, φ.2.1.deriv.deriv.cont.comp continuous_subtype_val⟩)
  have ht0 : IsTest fun _ : ℝ => (0 : ℝ) := ⟨contDiff_const, HasCompactSupport.zero⟩
  let z : T := ⟨fun _ => 0, ht0, by
    have : tsupport (fun _ : ℝ => (0 : ℝ)) = ∅ := tsupport_eq_empty_iff.2 rfl
    rw [this]; exact empty_subset _⟩
  have : Nonempty (range G) := ⟨⟨G z, z, rfl⟩⟩
  have hd := TopologicalSpace.denseRange_denseSeq (range G)
  choose p hp using fun k => (TopologicalSpace.denseSeq (range G) k).2
  refine ⟨fun k => (p k).1, fun k => (p k).2, fun ψ hψ hs ε hε => ?_⟩
  have hvu : 0 < 3 * (v - u) + 1 := by linarith
  have hδ : 0 < ε / (3 * (v - u) + 1) := div_pos hε hvu
  set δ := ε / (3 * (v - u) + 1) with hδd
  let q : T := ⟨ψ, hψ, hs⟩
  obtain ⟨k, hk⟩ := hd.exists_dist_lt (⟨G q, q, rfl⟩ : range G) hδ
  refine ⟨k, ?_⟩
  have h1 : dist (G q) (G (p k)) < δ := by rw [hp k]; exact hk
  have h2 : dist (G q).1 (G (p k)).1 < δ := lt_of_le_of_lt (le_max_left _ _) h1
  have h3 : dist (G q).2 (G (p k)).2 < δ := lt_of_le_of_lt (le_max_right _ _) h1
  have h4 : dist (G q).2.1 (G (p k)).2.1 < δ := lt_of_le_of_lt (le_max_left _ _) h3
  have h5 : dist (G q).2.2 (G (p k)).2.2 < δ := lt_of_le_of_lt (le_max_right _ _) h3
  have hk1 := (p k).2.1
  have hk2 := (p k).2.2
  have e1 : deriv (fun s => ψ s - (p k).1 s) = fun s => deriv ψ s - deriv (p k).1 s := by
    funext s; exact deriv_fun_sub (hψ.differentiable s) (hk1.differentiable s)
  have e2 : deriv (deriv fun s => ψ s - (p k).1 s) = fun s => deriv (deriv ψ) s - deriv (deriv (p k).1) s := by
    rw [e1]; funext s; exact deriv_fun_sub (hψ.deriv.differentiable s) (hk1.deriv.differentiable s)
  have n1 := l1_small (φ := fun s => ψ s - (p k).1 s) huv (fun E hE => by
      rw [zero_out hs hE, zero_out hk2 hE, sub_zero]) (ε := δ) fun E hE =>
    ((ContinuousMap.dist_apply_le_dist (f := (G q).1) (g := (G (p k)).1) (⟨E, hE⟩ : Icc u v)).trans h2.le)
  have n2 := l1_small (φ := fun s => deriv ψ s - deriv (p k).1 s) huv (fun E hE => by
      rw [zero_out (deriv_out hs) hE, zero_out (deriv_out hk2) hE, sub_zero]) (ε := δ) fun E hE =>
    ((ContinuousMap.dist_apply_le_dist (f := (G q).2.1) (g := (G (p k)).2.1) (⟨E, hE⟩ : Icc u v)).trans h4.le)
  have n3 := l1_small (φ := fun s => deriv (deriv ψ) s - deriv (deriv (p k).1) s) huv (fun E hE => by
      rw [zero_out (deriv_out (deriv_out hs)) hE, zero_out (deriv_out (deriv_out hk2)) hE, sub_zero]) (ε := δ) fun E hE =>
    ((ContinuousMap.dist_apply_le_dist (f := (G q).2.2) (g := (G (p k)).2.2) (⟨E, hE⟩ : Icc u v)).trans h5.le)
  unfold testNorm
  rw [e2, e1]
  have h6 : δ * (3 * (v - u) + 1) = ε := div_mul_cancel₀ _ hvu.ne'
  linarith

/-- **The weak boundary value from one sequence of heights and countably many test functions.** -/
theorem weakBdry_of_dense (h : HalfPlane F C) {φ : ℕ → ℝ → ℝ} (hφ : ∀ k, IsTest (φ k) ∧ tsupport (φ k) ⊆ Ioo u v)
    (hd : ∀ ψ : ℝ → ℝ, IsTest ψ → tsupport ψ ⊆ Ioo u v → ∀ ε : ℝ, 0 < ε → ∃ k, testNorm (fun s => ψ s - φ k s) ≤ ε)
    {f : ℝ → ℂ} {M : ℝ} (hfm : AEStronglyMeasurable f (volume.restrict (Ioo u v)))
    (hfb : ∀ᵐ E : ℝ, E ∈ Ioo u v → ‖f E‖ ≤ M) {t : ℕ → ℝ} (ht0 : ∀ i, 0 < t i) (ht : Tendsto t atTop (𝓝 0))
    (hl : ∀ k, Tendsto (fun i => pair (φ k) F (t i)) atTop (𝓝 (∫ E : ℝ, (φ k E : ℂ) * f E))) : WeakBdry F f u v := by
  have hfi : IntegrableOn f (Ioo u v) := by
    refine Integrable.of_bound hfm M ?_
    rw [ae_restrict_iff' measurableSet_Ioo]
    exact hfb
  have hloc : LocallyIntegrableOn f (Ioo u v) := hfi.locallyIntegrableOn
  have hC := h.nonneg
  have key : ∀ k, ∀ y : ℝ, 0 < y → y ≤ 1 →
      ‖pair (φ k) F y - ∫ E : ℝ, (φ k E : ℂ) * f E‖ ≤ 8 * (testNorm (φ k) * C) * Real.sqrt y := fun k y hy hy1 => by
    refine le_of_tendsto ((hl k).const_sub (pair (φ k) F y)).norm ?_
    filter_upwards [ht.eventually_le_const hy] with i hi
    exact pair_cauchy h (hφ k).1 (ht0 i) hi hy1
  intro ψ hψ hs
  change Tendsto (pair ψ F) (𝓝[>] 0) (𝓝 (∫ E : ℝ, (ψ E : ℂ) * f E))
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hden : 0 < 2 * (10 * C + |M| + 1) := by positivity
  obtain ⟨k, hk⟩ := hd ψ hψ hs (ε / (2 * (10 * C + |M| + 1))) (div_pos hε hden)
  have hsq : Tendsto (fun y : ℝ => 8 * (testNorm (φ k) * C) * Real.sqrt y) (𝓝[>] 0) (𝓝 0) := by
    have := (Real.continuous_sqrt.tendsto 0).const_mul (8 * (testNorm (φ k) * C))
    rw [Real.sqrt_zero, mul_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  filter_upwards [hsq.eventually_lt_const (half_pos hε), Ioc_mem_nhdsGT (zero_lt_one' ℝ)] with y hy1 hy2
  have ht1 := hψ.sub (hφ k).1
  have b1 := pair_bound h ht1 hy2.1 hy2.2
  have b2 := key k y hy2.1 hy2.2
  have c1 : Continuous fun E : ℝ => F (E + y * Complex.I) :=
    h.diff.continuousOn.comp_continuous (by fun_prop) fun E => by simpa using hy2.1
  have e1 : pair (fun s => ψ s - φ k s) F y = pair ψ F y - pair (φ k) F y := by
    unfold pair
    rw [← integral_sub (hψ.integrable_mul c1) ((hφ k).1.integrable_mul c1)]
    refine integral_congr_ae (Eventually.of_forall fun E => ?_)
    dsimp only; push_cast; ring
  have e2 : (∫ E : ℝ, ((ψ E - φ k E : ℝ) : ℂ) * f E) = (∫ E : ℝ, (ψ E : ℂ) * f E) - ∫ E : ℝ, (φ k E : ℂ) * f E := by
    rw [← integral_sub (hψ.integrable_loc hloc hs) ((hφ k).1.integrable_loc hloc (hφ k).2)]
    refine integral_congr_ae (Eventually.of_forall fun E => ?_)
    dsimp only; push_cast; ring
  have b3 : ‖∫ E : ℝ, ((ψ E - φ k E : ℝ) : ℂ) * f E‖ ≤ testNorm (fun s => ψ s - φ k s) * |M| := by
    refine (norm_integral_le_of_norm_le (ht1.integrable_abs.mul_const |M|) ?_).trans ?_
    · filter_upwards [hfb] with E hE
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      by_cases hEI : E ∈ Ioo u v
      · exact mul_le_mul_of_nonneg_left ((hE hEI).trans (le_abs_self M)) (abs_nonneg _)
      · rw [zero_out hs hEI, zero_out (hφ k).2 hEI, sub_zero, abs_zero, zero_mul, zero_mul]
    · rw [integral_mul_const]
      exact mul_le_mul_of_nonneg_right (l1_le_testNorm _) (abs_nonneg _)
  rw [e1] at b1
  rw [e2] at b3
  rw [dist_eq_norm]
  have e3 : pair ψ F y - ∫ E : ℝ, (ψ E : ℂ) * f E = (pair ψ F y - pair (φ k) F y) +
      (pair (φ k) F y - ∫ E : ℝ, (φ k E : ℂ) * f E) -
        ((∫ E : ℝ, (ψ E : ℂ) * f E) - ∫ E : ℝ, (φ k E : ℂ) * f E) := by ring
  rw [e3]
  have b4 : testNorm (fun s => ψ s - φ k s) * (10 * C + |M|) ≤ ε / 2 := by
    have h1 : 0 ≤ 10 * C + |M| := by positivity
    calc _ ≤ ε / (2 * (10 * C + |M| + 1)) * (10 * C + |M| + 1) := by
          refine mul_le_mul hk (by linarith) h1 (div_pos hε hden).le
      _ = ε / 2 := by field_simp
  have b5 := norm_sub_le (pair ψ F y - pair (φ k) F y + (pair (φ k) F y - ∫ E : ℝ, (φ k E : ℂ) * f E))
    ((∫ E : ℝ, (ψ E : ℂ) * f E) - ∫ E : ℝ, (φ k E : ℂ) * f E)
  have b6 := norm_add_le (pair ψ F y - pair (φ k) F y) (pair (φ k) F y - ∫ E : ℝ, (φ k E : ℂ) * f E)
  linarith

end

end Anderson3D.Bdry
