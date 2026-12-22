import Anderson3D.BdryMoll

/-!
# Boundary values of holomorphic functions, part 2: continuity

`F` is holomorphic on the upper half plane with `‖F z‖ ≤ C (1 + 1 / Im z)`, and `f` is its weak boundary value on `(u, v)`.

* **`near_point`** : if `‖f - c‖ ≤ ε` almost everywhere near `a`, then `‖F z - c‖ ≤ ε'` for `z` near `a`, for each `ε' > ε`. Maximum principle on a box, after smoothing.
* **`no_jump`** : if `f` is within `ε` of `c₁` on the right of `a` and of `c₂` on the left, then `‖c₁ - c₂‖ ≤ 2 ε`. Cauchy's theorem on a half annulus, as a rectangle in the variable `log (z - a)`.
* `Regulated f u v` : at every point and every scale `ε`, `f` is within `ε` of one constant on each side.
* **`boundary_continuous`** : if `f` is regulated, `F` extends continuously to `(u, v)`, and the extension is `f` almost everywhere.
-/

namespace Anderson3D.Bdry

open Set Filter Topology MeasureTheory

noncomputable section

variable {F : ℂ → ℂ} {C : ℝ} {f : ℝ → ℂ} {u v : ℝ}

lemma WeakBdry.sub_const (h : HalfPlane F C) (hw : WeakBdry F f u v) (hf : LocallyIntegrableOn f (Ioo u v)) (c : ℂ) :
    WeakBdry (fun z => F z - c) (fun E => f E - c) u v := by
  intro φ hφ hs
  have hc : Integrable fun E : ℝ => (φ E : ℂ) * c := hφ.integrable_mul continuous_const
  have e1 : ∫ E : ℝ, (φ E : ℂ) * (f E - c) = (∫ E : ℝ, (φ E : ℂ) * f E) - ∫ E : ℝ, (φ E : ℂ) * c := by
    rw [← integral_sub (hφ.integrable_loc hf hs) hc]
    exact integral_congr_ae (Eventually.of_forall fun s => mul_sub _ _ _)
  rw [e1]
  refine ((hw φ hφ hs).sub_const _).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with η hη
  have hl : Continuous fun E : ℝ => F (E + η * Complex.I) :=
    h.diff.continuousOn.comp_continuous (by fun_prop) fun s => by simpa using hη
  rw [← integral_sub (hφ.integrable_mul hl) hc]
  exact integral_congr_ae (Eventually.of_forall fun s => (mul_sub _ _ _).symm)

lemma locInt_sub_const (hf : LocallyIntegrableOn f (Ioo u v)) (c : ℂ) :
    LocallyIntegrableOn (fun E => f E - c) (Ioo u v) :=
  hf.sub (continuous_const.locallyIntegrable.locallyIntegrableOn _)

lemma moll_growth (h : HalfPlane F C) {φ : ℝ → ℝ} {δ : ℝ} (hφ : IsMoll φ δ) {z : ℂ} (hz : 0 < z.im) :
    ‖moll φ F z‖ ≤ C * (1 + 1 / z.im) := by
  have h1 := moll_norm h hφ.test hz
  rwa [show (fun s => |φ s|) = φ from funext fun s => abs_of_nonneg (hφ.nonneg s), hφ.mass, one_mul] at h1

/-- Smoothing with small width changes little at a fixed point. -/
lemma moll_tendsto (h : HalfPlane F C) {z : ℂ} (hz : 0 < z.im) {τ : ℝ} (hτ : 0 < τ) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ φ, δ ≤ δ₀ → IsMoll φ δ → ‖moll φ F z - F z‖ ≤ τ := by
  have h1 := (h.line hz).continuousAt (x := 0)
  obtain ⟨δ₀, h2, h3⟩ := Metric.continuousAt_iff.1 h1 τ hτ
  refine ⟨δ₀ / 2, by positivity, fun δ φ hδ hφ => moll_near h hφ hz fun s hs => ?_⟩
  have h4 : dist s 0 < δ₀ := by
    rw [Real.dist_eq, sub_zero]
    exact (abs_le.2 ⟨by linarith [hs.1], by linarith [hs.2]⟩ : |s| ≤ δ₀ / 2).trans_lt (by linarith)
  have h5 := (h3 h4).le
  rwa [dist_eq_norm, Complex.ofReal_zero, sub_zero] at h5

/-! ## The maximum principle near a boundary point -/

/-- Weight of the maximum principle: size `ρ²` at `a`, small on the far sides of the box, zero at the corners. -/
def wgt (a ρ k : ℝ) (z : ℂ) : ℂ :=
  ((z - a) ^ 2 - (ρ : ℂ) ^ 2) * Complex.exp (Complex.I * (k * ρ : ℝ) * (z - a) - (k : ℂ) * (z - a) ^ 2)

lemma wgt_diff (a ρ k : ℝ) : Differentiable ℂ (wgt a ρ k) := by unfold wgt; fun_prop

lemma wgt_norm (a ρ k x y : ℝ) :
    ‖wgt a ρ k ((a + x : ℝ) + y * Complex.I)‖ =
      ‖((x : ℂ) + y * Complex.I) ^ 2 - (ρ : ℂ) ^ 2‖ * Real.exp (-(k * ρ * y) - k * (x ^ 2 - y ^ 2)) := by
  have e : (((a + x : ℝ) : ℂ) + y * Complex.I) - a = (x : ℂ) + y * Complex.I := by push_cast; ring
  unfold wgt
  rw [e, norm_mul, Complex.norm_exp]
  congr 2
  simp [pow_two]

lemma wgt_bottom {a ρ k x : ℝ} (hk : 0 ≤ k) (hx : |x| ≤ ρ) :
    ‖wgt a ρ k ((a + x : ℝ) + (0 : ℝ) * Complex.I)‖ ≤ ρ ^ 2 := by
  have hx2 : x ^ 2 ≤ ρ ^ 2 := sq_le_sq' (by linarith [(abs_le.1 hx).1]) (abs_le.1 hx).2
  rw [wgt_norm]
  have e1 : ‖((x : ℂ) + (0 : ℝ) * Complex.I) ^ 2 - (ρ : ℂ) ^ 2‖ ≤ ρ ^ 2 := by
    have : ((x : ℂ) + (0 : ℝ) * Complex.I) ^ 2 - (ρ : ℂ) ^ 2 = ((x ^ 2 - ρ ^ 2 : ℝ) : ℂ) := by push_cast; ring
    rw [this, Complex.norm_real, Real.norm_eq_abs, abs_le]
    constructor <;> linarith [sq_nonneg x, sq_nonneg ρ]
  refine (mul_le_of_le_one_right (norm_nonneg _) (Real.exp_le_one_iff.2 ?_)).trans e1
  have := mul_nonneg hk (sq_nonneg x)
  linarith

lemma wgt_top {a ρ k x : ℝ} (hk : 0 ≤ k) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hx : |x| ≤ ρ) :
    ‖wgt a ρ k ((a + x : ℝ) + (ρ / 2 : ℝ) * Complex.I)‖ ≤ 6 * Real.exp (-(k * ρ ^ 2 / 4)) := by
  rw [wgt_norm]
  have e1 : ‖((x : ℂ) + (ρ / 2 : ℝ) * Complex.I) ^ 2 - (ρ : ℂ) ^ 2‖ ≤ 6 := by
    have n1 : ‖(x : ℂ) + (ρ / 2 : ℝ) * Complex.I‖ ≤ 2 := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
        Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ ρ / 2)]
      linarith
    refine (norm_sub_le _ _).trans ?_
    rw [norm_pow, norm_pow, Complex.norm_real, Real.norm_of_nonneg hρ.le]
    have h1 := pow_le_pow_left₀ (norm_nonneg ((x : ℂ) + (ρ / 2 : ℝ) * Complex.I)) n1 2
    have h2 := pow_le_one₀ (n := 2) hρ.le hρ1
    linarith
  refine mul_le_mul e1 (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le (by norm_num)
  have := mul_nonneg hk (sq_nonneg x)
  have e : -(k * ρ * (ρ / 2)) - k * (x ^ 2 - (ρ / 2) ^ 2) = -(k * ρ ^ 2 / 4) - k * x ^ 2 := by ring
  rw [e]
  linarith

lemma wgt_side {a ρ k x y : ℝ} (hk : 0 ≤ k) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hx : |x| = ρ) (hy : 0 ≤ y) (hy2 : y ≤ ρ / 2) :
    ‖wgt a ρ k ((a + x : ℝ) + y * Complex.I)‖ ≤ 3 * y * Real.exp (-(k * ρ ^ 2 / 4)) := by
  have hx2 : x ^ 2 = ρ ^ 2 := by rw [← sq_abs, hx]
  rw [wgt_norm]
  have e1 : ‖((x : ℂ) + y * Complex.I) ^ 2 - (ρ : ℂ) ^ 2‖ ≤ 3 * y := by
    have e5 : ((x : ℂ) + y * Complex.I) ^ 2 - (ρ : ℂ) ^ 2 = (y : ℂ) * (2 * x * Complex.I - y) := by
      have : (x : ℂ) ^ 2 = (ρ : ℂ) ^ 2 := by exact_mod_cast hx2
      linear_combination this + (y : ℂ) ^ 2 * Complex.I_sq
    rw [e5, norm_mul, Complex.norm_real, Real.norm_of_nonneg hy, mul_comm]
    refine mul_le_mul_of_nonneg_right ((norm_sub_le _ _).trans ?_) hy
    rw [norm_mul, norm_mul, Complex.norm_I, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, hx,
      Real.norm_of_nonneg hy, Complex.norm_ofNat]
    linarith
  refine mul_le_mul e1 (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le (by linarith)
  have h1 : 0 ≤ k * ρ * y := by positivity
  have h2 : y ^ 2 ≤ (ρ / 2) ^ 2 := pow_le_pow_left₀ hy hy2 2
  have h3 := mul_le_mul_of_nonneg_left h2 hk
  have h4 := mul_nonneg hk (sq_nonneg ρ)
  rw [hx2]
  have e : k * (ρ / 2) ^ 2 = k * ρ ^ 2 / 4 := by ring
  rw [e] at h3
  linarith

/-- The box around the boundary point `a`. -/
def abox (a ρ : ℝ) : Set ℂ := Ioo (a - ρ) (a + ρ) ×ℂ Ioo 0 (ρ / 2)

lemma abox_closure {a ρ : ℝ} (hρ : 0 < ρ) : closure (abox a ρ) = Icc (a - ρ) (a + ρ) ×ℂ Icc 0 (ρ / 2) := by
  rw [abox, Complex.closure_reProdIm, closure_Ioo (show a - ρ < a + ρ by linarith).ne,
    closure_Ioo (show (0 : ℝ) < ρ / 2 by positivity).ne]

/-- Coordinates of a point of the frontier. -/
lemma abox_frontier {a ρ : ℝ} (hρ : 0 < ρ) {w : ℂ} (hw : w ∈ frontier (abox a ρ)) :
    ∃ x y : ℝ, w = ((a + x : ℝ) : ℂ) + y * Complex.I ∧ |x| ≤ ρ ∧ 0 ≤ y ∧ y ≤ ρ / 2 ∧
      (y = 0 ∨ y = ρ / 2 ∨ |x| = ρ) := by
  have hwc : w ∈ closure (abox a ρ) := frontier_subset_closure hw
  rw [abox_closure hρ] at hwc
  refine ⟨w.re - a, w.im, ?_, abs_le.2 ⟨by linarith [hwc.1.1], by linarith [hwc.1.2]⟩, hwc.2.1, hwc.2.2, ?_⟩
  · rw [show a + (w.re - a) = w.re by ring, Complex.re_add_im]
  · rw [abox, Complex.frontier_reProdIm, frontier_Ioo (by linarith), frontier_Ioo (by linarith)] at hw
    rcases hw with h1 | h1
    · have h2 : w.im = 0 ∨ w.im = ρ / 2 := h1.2
      exact h2.elim Or.inl fun h => Or.inr (Or.inl h)
    · have h2 : w.re = a - ρ ∨ w.re = a + ρ := h1.1
      refine Or.inr (Or.inr ?_)
      rcases h2 with h2 | h2
      · rw [show w.re - a = -ρ by linarith, abs_neg, abs_of_pos hρ]
      · rw [show w.re - a = ρ by linarith, abs_of_pos hρ]

/-- **The box estimate** for a function `G` which is `G₀(z + iη)`, of size `M₀` on the bottom. -/
lemma box_est {G : ℂ → ℂ} {a ρ C k η M₀ : ℝ} (hC : 0 ≤ C) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hk : 0 ≤ k) (hη : 0 < η)
    (hM : 0 ≤ M₀) (hd : ∀ z : ℂ, 0 ≤ z.im → DifferentiableAt ℂ G z)
    (hg : ∀ z : ℂ, 0 ≤ z.im → ‖G z‖ ≤ C * (1 + 1 / (z.im + η)))
    (hb : ∀ x : ℝ, |x| ≤ ρ → ‖G ((a + x : ℝ) + (0 : ℝ) * Complex.I)‖ ≤ M₀) {z : ℂ} (hz : z ∈ abox a ρ) :
    ‖wgt a ρ k z * G z‖ ≤ ρ ^ 2 * M₀ + 6 * C * (1 + 2 / ρ) * Real.exp (-(k * ρ ^ 2 / 4)) := by
  have hexp0 := (Real.exp_pos (-(k * ρ ^ 2 / 4))).le
  have hA0 : 0 ≤ 6 * C * (1 + 2 / ρ) * Real.exp (-(k * ρ ^ 2 / 4)) := by positivity
  have hm0 : 0 ≤ ρ ^ 2 * M₀ := by positivity
  have hbd : Bornology.IsBounded (abox a ρ) :=
    ((Metric.isBounded_Ioo (a - ρ) (a + ρ)).reProdIm (Metric.isBounded_Ioo 0 (ρ / 2)))
  have hdc : DiffContOnCl ℂ (fun z => wgt a ρ k z * G z) (abox a ρ) := by
    refine DifferentiableOn.diffContOnCl fun z hz => ?_
    rw [abox_closure hρ] at hz
    exact ((wgt_diff a ρ k z).mul (hd z hz.2.1)).differentiableWithinAt
  refine Complex.norm_le_of_forall_mem_frontier_norm_le hbd hdc (fun w hw => ?_) (subset_closure hz)
  obtain ⟨x, y, rfl, hx, hy, hy2, hfr⟩ := abox_frontier hρ hw
  have himw : (((a + x : ℝ) : ℂ) + y * Complex.I).im = y := by simp
  have hG := hg _ (by rw [himw]; exact hy)
  rw [himw] at hG
  rw [norm_mul]
  rcases hfr with h0 | h0 | h0
  · subst h0
    have := mul_le_mul (wgt_bottom (a := a) hk hx) (hb x hx) (norm_nonneg _) (sq_nonneg ρ)
    linarith
  · subst h0
    have e3 : ‖G ((a + x : ℝ) + (ρ / 2 : ℝ) * Complex.I)‖ ≤ C * (1 + 2 / ρ) := by
      refine hG.trans (mul_le_mul_of_nonneg_left ?_ hC)
      have : 1 / (ρ / 2 + η) ≤ 2 / ρ := by rw [div_le_div_iff₀ (by linarith) hρ]; linarith
      linarith
    have h1 := mul_le_mul (wgt_top (a := a) hk hρ hρ1 hx) e3 (norm_nonneg _) (by positivity)
    have e4 : 6 * Real.exp (-(k * ρ ^ 2 / 4)) * (C * (1 + 2 / ρ)) =
      6 * C * (1 + 2 / ρ) * Real.exp (-(k * ρ ^ 2 / 4)) := by ring
    linarith
  · have e3 : y * ‖G ((a + x : ℝ) + y * Complex.I)‖ ≤ 2 * C := by
      refine (mul_le_mul_of_nonneg_left hG hy).trans ?_
      have h1 : y * (1 + 1 / (y + η)) ≤ 2 := by
        have h2 : y * (1 / (y + η)) ≤ 1 := by
          rw [mul_one_div, div_le_one (by linarith)]; linarith
        rw [mul_add, mul_one]
        linarith
      calc _ = C * (y * (1 + 1 / (y + η))) := by ring
        _ ≤ C * 2 := mul_le_mul_of_nonneg_left h1 hC
        _ = _ := mul_comm _ _
    have e4 : 3 * (2 * C) ≤ 6 * C * (1 + 2 / ρ) := by
      have : 0 ≤ 6 * C * (2 / ρ) := by positivity
      linarith
    calc _ ≤ 3 * y * Real.exp (-(k * ρ ^ 2 / 4)) * ‖G ((a + x : ℝ) + y * Complex.I)‖ :=
          mul_le_mul_of_nonneg_right (wgt_side hk hρ hρ1 h0 hy hy2) (norm_nonneg _)
      _ = 3 * (y * ‖G ((a + x : ℝ) + y * Complex.I)‖) * Real.exp (-(k * ρ ^ 2 / 4)) := by ring
      _ ≤ 3 * (2 * C) * Real.exp (-(k * ρ ^ 2 / 4)) := by gcongr
      _ ≤ 6 * C * (1 + 2 / ρ) * Real.exp (-(k * ρ ^ 2 / 4)) := mul_le_mul_of_nonneg_right e4 hexp0
      _ ≤ _ := by linarith

/-- **Boundary values of size `ε` near `a` give values of size `ε'` near `a`.** -/
theorem near_zero (h : HalfPlane F C) (hw : WeakBdry F f u v) (hf : LocallyIntegrableOn f (Ioo u v))
    {a r ε ε' : ℝ} (hr : 0 < r) (hu : u ≤ a - r) (hv : a + r ≤ v) (hε : 0 ≤ ε) (hlt : ε < ε')
    (hb : ∀ᵐ E : ℝ, E ∈ Ioo (a - r) (a + r) → ‖f E‖ ≤ ε) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ z : ℂ, 0 < z.im → ‖z - a‖ < ρ → ‖F z‖ ≤ ε' := by
  have hC := h.nonneg
  set ρ : ℝ := min (r / 2) 1 with hρd
  have hρ : 0 < ρ := lt_min (by positivity) one_pos
  have hρ1 : ρ ≤ 1 := min_le_right _ _
  have hρr : ρ ≤ r / 2 := min_le_left _ _
  set A : ℝ := 6 * C * (1 + 2 / ρ) with hA
  have hA0 : 0 ≤ A := by positivity
  set U : Set ℂ := abox a ρ with hU
  -- the box estimate for the smoothed and shifted function
  have box : ∀ k : ℝ, 0 ≤ k → ∀ (δ : ℝ) (φ : ℝ → ℝ), δ < r / 2 → IsMoll φ δ → ∃ K : ℝ, 0 ≤ K ∧
      ∀ η : ℝ, 0 < η → η ≤ 1 → ∀ z ∈ U,
        ‖wgt a ρ k z * moll φ F (z + η * Complex.I)‖ ≤
          ρ ^ 2 * (ε + K * Real.sqrt η) + A * Real.exp (-(k * ρ ^ 2 / 4)) := by
    intro k hk δ φ hδ hφ
    obtain ⟨K, hK, hKb⟩ := moll_near_bdry h hw hf hφ
    refine ⟨K, hK, fun η hη hη1 z hz => ?_⟩
    have him : ∀ z : ℂ, (z + η * Complex.I).im = z.im + η := fun z => by simp
    refine box_est (G := fun z => moll φ F (z + η * Complex.I)) hC hρ hρ1 hk hη (by positivity)
      (fun z hz => ?_) (fun z hz => ?_) (fun x hx => ?_) hz
    · have h1 := (moll_hasDerivAt h hφ.test (z := z + η * Complex.I) (by rw [him]; linarith)).differentiableAt
      exact DifferentiableAt.comp (g := moll φ F) (f := fun z : ℂ => z + η * Complex.I) z h1
        (differentiableAt_id.add_const _)
    · have h1 := moll_growth h hφ (z := z + η * Complex.I) (by rw [him]; linarith)
      rwa [him] at h1
    · have h1 := hKb (a - r) (a + r) ε 0 hu hv (by simpa using hb) (a + x)
        (by linarith [(abs_le.1 hx).1]) (by linarith [(abs_le.1 hx).2]) η hη hη1
      rw [sub_zero] at h1
      simpa using h1
  -- remove the shift and the smoothing
  have box2 : ∀ k : ℝ, 0 ≤ k → ∀ z ∈ U, ‖wgt a ρ k z‖ * ‖F z‖ ≤ ρ ^ 2 * ε + A * Real.exp (-(k * ρ ^ 2 / 4)) := by
    intro k hk z hz
    have hzi : 0 < z.im := hz.2.1
    refine le_of_forall_pos_le_add fun τ hτ => ?_
    have hW0 := norm_nonneg (wgt a ρ k z)
    obtain ⟨δ₀, hδ₀, hδ⟩ := moll_tendsto h hzi (τ := τ / (‖wgt a ρ k z‖ + 1)) (by positivity)
    obtain ⟨φ, hφ⟩ := exists_moll (δ := min δ₀ (r / 4)) (lt_min hδ₀ (by positivity))
    obtain ⟨K, -, hKb⟩ := box k hk _ φ ((min_le_right _ _).trans_lt (by linarith)) hφ
    have t1 : Tendsto (fun η : ℝ => ‖wgt a ρ k z * moll φ F (z + η * Complex.I)‖) (𝓝[>] 0)
        (𝓝 ‖wgt a ρ k z * moll φ F z‖) := by
      have c1 : ContinuousAt (moll φ F) (z + (0 : ℝ) * Complex.I) := by
        simpa using (moll_hasDerivAt h hφ.test hzi).continuousAt
      have c2 : ContinuousAt (fun η : ℝ => moll φ F (z + η * Complex.I)) 0 :=
        ContinuousAt.comp (f := fun η : ℝ => z + η * Complex.I) c1 (by fun_prop)
      have c3 := c2.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
      simp only [Complex.ofReal_zero, zero_mul, add_zero] at c3
      exact (c3.const_mul _).norm
    have t2 : Tendsto (fun η : ℝ => ρ ^ 2 * (ε + K * Real.sqrt η) + A * Real.exp (-(k * ρ ^ 2 / 4))) (𝓝[>] 0)
        (𝓝 (ρ ^ 2 * (ε + K * Real.sqrt 0) + A * Real.exp (-(k * ρ ^ 2 / 4)))) :=
      (Continuous.tendsto (by fun_prop) 0).mono_left nhdsWithin_le_nhds
    have h1 := le_of_tendsto_of_tendsto t1 t2 (by
      filter_upwards [Ioc_mem_nhdsGT one_pos] with η hη
      exact hKb η hη.1 hη.2 z hz)
    rw [Real.sqrt_zero, mul_zero, add_zero, norm_mul] at h1
    have h2 := hδ _ φ (min_le_left _ _) hφ
    have h3 : ‖F z‖ ≤ ‖moll φ F z‖ + τ / (‖wgt a ρ k z‖ + 1) := by
      have := norm_sub_norm_le (F z) (moll φ F z)
      rw [norm_sub_rev] at this
      linarith
    have h4 : ‖wgt a ρ k z‖ * (τ / (‖wgt a ρ k z‖ + 1)) ≤ τ := by
      rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith
    nlinarith [mul_le_mul_of_nonneg_left h3 hW0]
  -- choose the exponent
  set γ : ℝ := (ε' - ε) / 2 with hγ
  have hγ0 : 0 < γ := by rw [hγ]; linarith
  obtain ⟨k, hk0, hk⟩ : ∃ k : ℝ, 0 ≤ k ∧ A * Real.exp (-(k * ρ ^ 2 / 4)) ≤ ρ ^ 2 * γ := by
    have t : Tendsto (fun k : ℝ => A * Real.exp (-(k * ρ ^ 2 / 4))) atTop (𝓝 (A * 0)) := by
      refine (Real.tendsto_exp_neg_atTop_nhds_zero.comp ?_).const_mul A
      exact (tendsto_id.atTop_mul_const (by positivity : 0 < ρ ^ 2)).atTop_div_const (by norm_num)
    rw [mul_zero] at t
    obtain ⟨k, h1, h2⟩ := ((eventually_ge_atTop (0 : ℝ)).and (t.eventually_le_const (by positivity : 0 < ρ ^ 2 * γ))).exists
    exact ⟨k, h1, h2⟩
  have c1 : Tendsto (fun z : ℂ => ‖wgt a ρ k z‖ * ε') (𝓝 (a : ℂ)) (𝓝 (ρ ^ 2 * ε')) := by
    have h1 := ((wgt_diff a ρ k).continuous.norm.mul_const ε').tendsto (a : ℂ)
    have h2 : ‖wgt a ρ k a‖ = ρ ^ 2 := by
      unfold wgt
      simp [abs_of_pos hρ]
    rwa [h2] at h1
  have hε' : 0 < ε' := hε.trans_lt hlt
  obtain ⟨ρ', hρ', hc⟩ := Metric.eventually_nhds_iff.1 (c1.eventually_const_lt
    (show ρ ^ 2 * (ε + γ) < ρ ^ 2 * ε' from mul_lt_mul_of_pos_left (by rw [hγ]; linarith) (by positivity)))
  refine ⟨min ρ' (ρ / 2), lt_min hρ' (by positivity), fun z hz hzn => ?_⟩
  have hzU : z ∈ U := by
    have h1 := (abs_le.1 (Complex.abs_re_le_norm (z - a)))
    have h2 := (abs_le.1 (Complex.abs_im_le_norm (z - a)))
    have h3 := hzn.trans_le (min_le_right _ _)
    simp only [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, sub_zero] at h1 h2
    exact ⟨⟨by linarith [h1.1], by linarith [h1.2]⟩, ⟨hz, by linarith [h2.2]⟩⟩
  have h1 := box2 k hk0 z hzU
  have h2 : ρ ^ 2 * (ε + γ) < ‖wgt a ρ k z‖ * ε' := hc (by rw [dist_eq_norm]; exact hzn.trans_le (min_le_left _ _))
  exact (lt_of_mul_lt_mul_left (show ‖wgt a ρ k z‖ * ‖F z‖ < ‖wgt a ρ k z‖ * ε' by linarith) (norm_nonneg _)).le

/-- **Boundary values within `ε` of `c` near `a` give values within `ε'` of `c` near `a`.** -/
theorem near_point (h : HalfPlane F C) (hw : WeakBdry F f u v) (hf : LocallyIntegrableOn f (Ioo u v))
    {a r ε ε' : ℝ} {c : ℂ} (hr : 0 < r) (hu : u ≤ a - r) (hv : a + r ≤ v) (hε : 0 ≤ ε) (hlt : ε < ε')
    (hb : ∀ᵐ E : ℝ, E ∈ Ioo (a - r) (a + r) → ‖f E - c‖ ≤ ε) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ z : ℂ, 0 < z.im → ‖z - a‖ < ρ → ‖F z - c‖ ≤ ε' :=
  near_zero (h.sub_const c) (hw.sub_const h hf c) (locInt_sub_const hf c) hr hu hv hε hlt hb

/-! ## No jumps -/

/-- Cauchy's theorem on a half annulus: the function is bounded there, near `c₁` on the right part of the real
diameter and near `c₂` on the left part. -/
lemma half_annulus {G : ℂ → ℂ} {a l₁ l₂ M ε : ℝ} {c₁ c₂ : ℂ} (hl : l₁ ≤ l₂)
    (hd : ∀ z : ℂ, 0 ≤ z.im → DifferentiableAt ℂ G z)
    (hM : ∀ z : ℂ, 0 ≤ z.im → ‖z - a‖ ≤ Real.exp l₂ → ‖G z‖ ≤ M)
    (h₁ : ∀ s ∈ Icc l₁ l₂, ‖G ((a + Real.exp s : ℝ)) - c₁‖ ≤ ε)
    (h₂ : ∀ s ∈ Icc l₁ l₂, ‖G ((a - Real.exp s : ℝ)) - c₂‖ ≤ ε) :
    (l₂ - l₁) * ‖c₁ - c₂‖ ≤ 2 * Real.pi * M + (l₂ - l₁) * (2 * ε) := by
  set H : ℂ → ℂ := fun w => G (a + Complex.exp w) with hH
  have him : ∀ x y : ℝ, 0 ≤ y → y ≤ Real.pi → 0 ≤ ((a : ℂ) + Complex.exp (x + y * Complex.I)).im := fun x y h0 h1 => by
    rw [Complex.add_im, Complex.ofReal_im, zero_add, Complex.exp_im]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero, Complex.ofReal_im,
      Complex.I_im, mul_one, sub_self, add_zero, Complex.add_im, Complex.mul_im, zero_add]
    exact mul_nonneg (Real.exp_pos _).le (Real.sin_nonneg_of_nonneg_of_le_pi h0 h1)
  have hHd : ∀ x y : ℝ, 0 ≤ y → y ≤ Real.pi → DifferentiableAt ℂ H (x + y * Complex.I) := fun x y h0 h1 =>
    DifferentiableAt.comp (g := G) (f := fun w : ℂ => (a : ℂ) + Complex.exp w) _ (hd _ (him x y h0 h1)) (by fun_prop)
  have hpi := Real.pi_pos
  have key := Complex.integral_boundary_rect_eq_zero_of_differentiableOn H (l₁ : ℂ) (l₂ + Real.pi * Complex.I) (by
    intro w hw
    have h1 : w.im ∈ uIcc (0 : ℝ) Real.pi := by simpa using hw.2
    rw [uIcc_of_le hpi.le] at h1
    have h2 := hHd w.re w.im h1.1 h1.2
    rw [Complex.re_add_im] at h2
    exact h2.differentiableWithinAt)
  simp only [Complex.ofReal_re, Complex.ofReal_im, Complex.add_re, Complex.mul_re, Complex.I_re, mul_zero,
    Complex.I_im, mul_one, sub_self, add_zero, Complex.add_im, Complex.mul_im, zero_add, Complex.ofReal_zero,
    zero_mul] at key
  -- the values on the four sides
  have b1 : ∀ s : ℝ, H s = G ((a + Real.exp s : ℝ)) := fun s => by simp [hH]
  have b2 : ∀ s : ℝ, H (s + Real.pi * Complex.I) = G ((a - Real.exp s : ℝ)) := fun s => by
    simp only [hH]
    rw [Complex.exp_add, Complex.exp_pi_mul_I]
    congr 1
    push_cast
    ring
  have b3 : ∀ x y : ℝ, x ≤ l₂ → 0 ≤ y → y ≤ Real.pi → ‖H (x + y * Complex.I)‖ ≤ M := fun x y hx h0 h1 => by
    refine hM _ (him x y h0 h1) ?_
    rw [add_sub_cancel_left, Complex.norm_exp]
    refine Real.exp_le_exp.2 ?_
    simpa using hx
  have c1 : ContinuousOn (fun s : ℝ => H s) (uIcc l₁ l₂) := fun s _ => by
    have h1 := (hHd s 0 le_rfl hpi.le).continuousAt
    simp only [Complex.ofReal_zero, zero_mul, add_zero] at h1
    exact (ContinuousAt.comp (f := fun s : ℝ => (s : ℂ)) h1 (by fun_prop)).continuousWithinAt
  have c2 : ContinuousOn (fun s : ℝ => H (s + Real.pi * Complex.I)) (uIcc l₁ l₂) := fun s _ =>
    (ContinuousAt.comp (f := fun s : ℝ => (s : ℂ) + Real.pi * Complex.I)
      (hHd s Real.pi hpi.le le_rfl).continuousAt (by fun_prop)).continuousWithinAt
  have e1 : ∫ s in l₁..l₂, (H s - H (s + Real.pi * Complex.I) - (c₁ - c₂)) =
      Complex.I • (∫ y in (0 : ℝ)..Real.pi, H (l₁ + y * Complex.I)) -
        Complex.I • (∫ y in (0 : ℝ)..Real.pi, H (l₂ + y * Complex.I)) - (l₂ - l₁ : ℝ) • (c₁ - c₂) := by
    rw [intervalIntegral.integral_sub (c1.intervalIntegrable.sub c2.intervalIntegrable) (by simp),
      intervalIntegral.integral_sub c1.intervalIntegrable c2.intervalIntegrable, intervalIntegral.integral_const]
    linear_combination key
  have e2 : ‖∫ s in l₁..l₂, (H s - H (s + Real.pi * Complex.I) - (c₁ - c₂))‖ ≤ 2 * ε * |l₂ - l₁| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun s hs => ?_
    rw [uIoc_of_le hl] at hs
    have h3 := h₁ s (Ioc_subset_Icc_self hs)
    have h4 := h₂ s (Ioc_subset_Icc_self hs)
    rw [b1, b2, show ∀ p q : ℂ, p - q - (c₁ - c₂) = (p - c₁) - (q - c₂) from fun p q => by ring]
    exact (norm_sub_le _ _).trans (by linarith)
  have side : ∀ x : ℝ, x ≤ l₂ → ‖Complex.I • ∫ y in (0 : ℝ)..Real.pi, H (x + y * Complex.I)‖ ≤ M * Real.pi := fun x hx => by
    rw [norm_smul, Complex.norm_I, one_mul]
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := Real.pi)
      (f := fun y : ℝ => H (x + y * Complex.I)) (C := M) fun y hy => by
        rw [uIoc_of_le hpi.le] at hy
        exact b3 x y hx hy.1.le hy.2
    rwa [sub_zero, abs_of_pos hpi] at this
  have hl0 : 0 ≤ l₂ - l₁ := by linarith
  have e3 : (l₂ - l₁) * ‖c₁ - c₂‖ = ‖(l₂ - l₁ : ℝ) • (c₁ - c₂)‖ := by rw [norm_smul, Real.norm_of_nonneg hl0]
  rw [abs_of_nonneg hl0] at e2
  have e4 : (l₂ - l₁ : ℝ) • (c₁ - c₂) = Complex.I • (∫ y in (0 : ℝ)..Real.pi, H (l₁ + y * Complex.I)) -
      Complex.I • (∫ y in (0 : ℝ)..Real.pi, H (l₂ + y * Complex.I)) -
        ∫ s in l₁..l₂, (H s - H (s + Real.pi * Complex.I) - (c₁ - c₂)) := by rw [e1]; ring
  rw [e3, e4]
  refine (norm_sub_le _ _).trans ?_
  have h5 := norm_sub_le (Complex.I • ∫ y in (0 : ℝ)..Real.pi, H (l₁ + y * Complex.I))
    (Complex.I • ∫ y in (0 : ℝ)..Real.pi, H (l₂ + y * Complex.I))
  linarith [side l₁ hl, side l₂ le_rfl]

/-- **No jump.** Values within `ε` of `c₁` on the right and of `c₂` on the left force `‖c₁ - c₂‖ ≤ 2 ε`. -/
theorem no_jump (h : HalfPlane F C) (hw : WeakBdry F f u v) (hf : LocallyIntegrableOn f (Ioo u v))
    {a r ε : ℝ} {c₁ c₂ : ℂ} (hr : 0 < r) (hu : u ≤ a - r) (hv : a + r ≤ v) (hε : 0 ≤ ε)
    (h₁ : ∀ᵐ E : ℝ, E ∈ Ioo a (a + r) → ‖f E - c₁‖ ≤ ε) (h₂ : ∀ᵐ E : ℝ, E ∈ Ioo (a - r) a → ‖f E - c₂‖ ≤ ε) :
    ‖c₁ - c₂‖ ≤ 2 * ε := by
  set M : ℝ := max ‖c₁‖ ‖c₂‖ + ε with hM
  have hM0 : 0 ≤ M := add_nonneg (le_max_of_le_left (norm_nonneg _)) hε
  have hbd : ∀ᵐ E : ℝ, E ∈ Ioo (a - r) (a + r) → ‖f E‖ ≤ M := by
    have hne : ∀ᵐ E : ℝ, E ≠ a := by simp [ae_iff, measure_singleton]
    filter_upwards [h₁, h₂, hne] with E k1 k2 k3 hE
    rcases lt_or_gt_of_ne k3 with h4 | h4
    · have := norm_sub_norm_le (f E) c₂
      linarith [k2 ⟨hE.1, h4⟩, le_max_right ‖c₁‖ ‖c₂‖]
    · have := norm_sub_norm_le (f E) c₁
      linarith [k1 ⟨h4, hE.2⟩, le_max_left ‖c₁‖ ‖c₂‖]
  obtain ⟨ρ, hρ, hρb⟩ := near_zero h hw hf hr hu hv hM0 (lt_add_one M) hbd
  set r₀ : ℝ := min (ρ / 2) (r / 2) with hr₀
  have hr0 : 0 < r₀ := lt_min (by positivity) (by positivity)
  have hr0ρ : r₀ ≤ ρ / 2 := min_le_left _ _
  have hr0r : r₀ ≤ r / 2 := min_le_right _ _
  -- the estimate for every length `T`
  have key : ∀ T : ℝ, 0 < T → T * ‖c₁ - c₂‖ ≤ 2 * Real.pi * (M + 1) + T * (2 * ε) := by
    intro T hT
    set r₁ : ℝ := r₀ * Real.exp (-T) with hr₁
    have hr1 : 0 < r₁ := by positivity
    have hr10 : r₁ ≤ r₀ := mul_le_of_le_one_right hr0.le (Real.exp_le_one_iff.2 (by linarith))
    set δ : ℝ := min (r₁ / 2) (min (ρ / 8) (r / 4)) with hδd
    have hδ : 0 < δ := lt_min (by positivity) (lt_min (by positivity) (by positivity))
    have d1 : δ ≤ r₁ / 2 := min_le_left _ _
    have d2 : δ ≤ ρ / 8 := (min_le_right _ _).trans (min_le_left _ _)
    have d3 : δ ≤ r / 4 := (min_le_right _ _).trans (min_le_right _ _)
    obtain ⟨φ, hφ⟩ := exists_moll hδ
    obtain ⟨K, hK, hKb⟩ := moll_near_bdry h hw hf hφ
    have step : ∀ η : ℝ, 0 < η → η ≤ min 1 (ρ / 8) →
        T * ‖c₁ - c₂‖ ≤ 2 * Real.pi * (M + 1) + T * (2 * (ε + K * Real.sqrt η)) := by
      intro η hη hη'
      have hη1 := hη'.trans (min_le_left _ _)
      have hη2 := hη'.trans (min_le_right _ _)
      have him : ∀ z : ℂ, (z + η * Complex.I).im = z.im + η := fun z => by simp
      have hlog : Real.log r₀ - Real.log r₁ = T := by
        rw [hr₁, Real.log_mul hr0.ne' (Real.exp_pos _).ne', Real.log_exp]; ring
      have hexp : ∀ s ∈ Icc (Real.log r₁) (Real.log r₀), r₁ ≤ Real.exp s ∧ Real.exp s ≤ r₀ := fun s hs =>
        ⟨(Real.log_le_iff_le_exp hr1).1 hs.1, (Real.le_log_iff_exp_le hr0).1 hs.2⟩
      have := half_annulus (G := fun z => moll φ F (z + η * Complex.I)) (a := a) (l₁ := Real.log r₁)
        (l₂ := Real.log r₀) (M := M + 1) (ε := ε + K * Real.sqrt η) (c₁ := c₁) (c₂ := c₂)
        (Real.log_le_log hr1 hr10)
        (fun z hz => by
          have k1 := (moll_hasDerivAt h hφ.test (z := z + η * Complex.I) (by rw [him]; linarith)).differentiableAt
          exact DifferentiableAt.comp (g := moll φ F) (f := fun z : ℂ => z + η * Complex.I) z k1
            (differentiableAt_id.add_const _))
        (fun z hz hzn => by
          rw [Real.exp_log hr0] at hzn
          have k1 := moll_near h hφ (z := z + η * Complex.I) (c := 0) (τ := M + 1) (by rw [him]; linarith)
            fun s hs => by
              rw [sub_zero]
              refine hρb _ (by rw [Complex.sub_im, him, Complex.ofReal_im]; linarith) ?_
              have k2 : z + η * Complex.I - (s : ℝ) - a = (z - a) + (η * Complex.I - (s : ℝ)) := by ring
              rw [k2]
              have k3 : ‖(η : ℂ) * Complex.I - (s : ℝ)‖ ≤ η + δ := by
                refine (norm_sub_le _ _).trans ?_
                rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
                  Real.norm_of_nonneg hη.le, Real.norm_eq_abs]
                linarith [abs_le.2 hs]
              have k4 := norm_add_le (z - a) ((η : ℂ) * Complex.I - (s : ℝ))
              linarith
          rwa [sub_zero] at k1)
        (fun s hs => by
          obtain ⟨k1, k2⟩ := hexp s hs
          exact hKb a (a + r) ε c₁ (by linarith) hv h₁ (a + Real.exp s) (by linarith) (by linarith) η hη hη1)
        (fun s hs => by
          obtain ⟨k1, k2⟩ := hexp s hs
          exact hKb (a - r) a ε c₂ hu (by linarith) h₂ (a - Real.exp s) (by linarith) (by linarith) η hη hη1)
      rwa [hlog] at this
    have t2 : Tendsto (fun η : ℝ => 2 * Real.pi * (M + 1) + T * (2 * (ε + K * Real.sqrt η))) (𝓝[>] 0)
        (𝓝 (2 * Real.pi * (M + 1) + T * (2 * (ε + K * Real.sqrt 0)))) :=
      (Continuous.tendsto (by fun_prop) 0).mono_left nhdsWithin_le_nhds
    rw [Real.sqrt_zero, mul_zero, add_zero] at t2
    refine ge_of_tendsto t2 ?_
    filter_upwards [Ioc_mem_nhdsGT (show (0 : ℝ) < min 1 (ρ / 8) from lt_min one_pos (by positivity))] with η hη
    exact step η hη.1 hη.2
  by_contra hcon
  rw [not_le] at hcon
  set g : ℝ := ‖c₁ - c₂‖ - 2 * ε with hg
  have hg0 : 0 < g := by linarith
  have hP : 0 < 2 * Real.pi * (M + 1) := by have := Real.pi_pos; positivity
  have h3 := key ((2 * Real.pi * (M + 1) + 1) / g) (by positivity)
  have h4 : (2 * Real.pi * (M + 1) + 1) / g * g = 2 * Real.pi * (M + 1) + 1 := div_mul_cancel₀ _ hg0.ne'
  have h5 : (2 * Real.pi * (M + 1) + 1) / g * g =
    (2 * Real.pi * (M + 1) + 1) / g * ‖c₁ - c₂‖ - (2 * Real.pi * (M + 1) + 1) / g * (2 * ε) := by rw [hg]; ring
  linarith

/-! ## Continuity -/

/-- At every point of `(u, v)` and every scale, `f` is almost constant on each side. -/
def Regulated (f : ℝ → ℂ) (u v : ℝ) : Prop :=
  ∀ a ∈ Ioo u v, ∀ ε : ℝ, 0 < ε → ∃ r : ℝ, 0 < r ∧ u ≤ a - r ∧ a + r ≤ v ∧ ∃ c₁ c₂ : ℂ,
    (∀ᵐ E : ℝ, E ∈ Ioo a (a + r) → ‖f E - c₁‖ ≤ ε) ∧ ∀ᵐ E : ℝ, E ∈ Ioo (a - r) a → ‖f E - c₂‖ ≤ ε

/-- The limit at one boundary point. -/
theorem exists_limit (h : HalfPlane F C) (hw : WeakBdry F f u v) (hf : LocallyIntegrableOn f (Ioo u v))
    (hreg : Regulated f u v) {a : ℝ} (ha : a ∈ Ioo u v) :
    ∃ y : ℂ, Tendsto F (𝓝[{z : ℂ | 0 < z.im}] (a : ℂ)) (𝓝 y) := by
  have hne : (𝓝[{z : ℂ | 0 < z.im}] (a : ℂ)).NeBot := by
    refine mem_closure_iff_nhdsWithin_neBot.1 ?_
    rw [Complex.closure_setOfPred_lt_im]
    simp
  refine cauchy_map_iff_exists_tendsto.1 ?_
  rw [Metric.cauchy_iff]
  refine ⟨hne.map _, fun ε hε => ?_⟩
  obtain ⟨r, hr, hu, hv, c₁, c₂, k1, k2⟩ := hreg a ha (ε / 16) (by positivity)
  have hj := no_jump h hw hf hr hu hv (by positivity) k1 k2
  have hnea : ∀ᵐ E : ℝ, E ≠ a := by simp [ae_iff, measure_singleton]
  obtain ⟨ρ, hρ, hb⟩ := near_point (c := c₁) (ε := 3 * (ε / 16)) (ε' := 4 * (ε / 16)) h hw hf hr hu hv (by positivity)
    (by linarith) (by
      filter_upwards [k1, k2, hnea] with E q1 q2 q3 hE
      rcases lt_or_gt_of_ne q3 with h4 | h4
      · have q4 := norm_sub_le_norm_sub_add_norm_sub (f E) c₂ c₁
        rw [norm_sub_rev c₂ c₁] at q4
        linarith [q2 ⟨hE.1, h4⟩]
      · linarith [q1 ⟨h4, hE.2⟩])
  refine ⟨F '' (Metric.ball (a : ℂ) ρ ∩ {z : ℂ | 0 < z.im}),
    image_mem_map (inter_mem (mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds _ hρ)) self_mem_nhdsWithin), ?_⟩
  rintro _ ⟨z, ⟨hz1, hz2⟩, rfl⟩ _ ⟨w, ⟨hw1, hw2⟩, rfl⟩
  have q1 := hb z hz2 (by simpa [dist_eq_norm] using hz1)
  have q2 := hb w hw2 (by simpa [dist_eq_norm] using hw1)
  rw [dist_eq_norm]
  have q3 := norm_sub_le_norm_sub_add_norm_sub (F z) c₁ (F w)
  rw [norm_sub_rev c₁ (F w)] at q3
  linarith

/-- **Continuous boundary values.** -/
theorem boundary_continuous (h : HalfPlane F C) (hw : WeakBdry F f u v) (hf : LocallyIntegrableOn f (Ioo u v))
    (hreg : Regulated f u v) :
    ∃ g : ℝ → ℂ, ContinuousOn g (Ioo u v) ∧
      (∀ E ∈ Ioo u v, Tendsto F (𝓝[{z : ℂ | 0 < z.im}] (E : ℂ)) (𝓝 (g E))) ∧ ∀ᵐ E : ℝ, E ∈ Ioo u v → f E = g E := by
  set S : Set ℂ := {z : ℂ | 0 < z.im} with hS
  set Fe : ℂ → ℂ := extendFrom S F with hFe
  set T : Set ℂ := S ∪ (fun E : ℝ => (E : ℂ)) '' Ioo u v with hT
  have hTc : T ⊆ closure S := by
    rintro z (hz | ⟨E, -, rfl⟩)
    · exact subset_closure hz
    · rw [hS, Complex.closure_setOfPred_lt_im]; simp
  have hlim : ∀ z ∈ T, ∃ y, Tendsto F (𝓝[S] z) (𝓝 y) := by
    rintro z (hz | ⟨E, hE, rfl⟩)
    · exact ⟨F z, h.diff.continuousOn z hz⟩
    · exact exists_limit h hw hf hreg hE
  have hcont : ContinuousOn Fe T := continuousOn_extendFrom hTc hlim
  have hin : ∀ z ∈ S, Fe z = F z := fun z hz =>
    extendFrom_eq (subset_closure hz) (h.diff.continuousOn z hz)
  have hg : ContinuousOn (fun E : ℝ => Fe E) (Ioo u v) :=
    hcont.comp Complex.continuous_ofReal.continuousOn fun E hE => Or.inr ⟨E, hE, rfl⟩
  refine ⟨fun E => Fe E, hg, fun E hE => tendsto_extendFrom (exists_limit h hw hf hreg hE), ?_⟩
  have hzero := isOpen_Ioo.ae_eq_zero_of_integral_contDiff_smul_eq_zero (μ := volume)
    (f := fun E : ℝ => f E - Fe E) (U := Ioo u v)
    (hf.sub (hg.locallyIntegrableOn measurableSet_Ioo)) fun φ hφ hφc hφs => by
      have ht : IsTest φ := ⟨hφ, hφc⟩
      have h0 : ∀ E, φ E ≠ 0 → E ∈ tsupport φ := fun E hE => subset_tsupport φ hE
      -- a common bound near the support
      have hK : IsCompact ((fun p : ℝ × ℝ => (p.1 : ℂ) + p.2 * Complex.I) '' (tsupport φ ×ˢ Icc (0 : ℝ) 1)) :=
        (IsCompact.prod hφc isCompact_Icc).image (by fun_prop)
      have hKT : (fun p : ℝ × ℝ => (p.1 : ℂ) + p.2 * Complex.I) '' (tsupport φ ×ˢ Icc (0 : ℝ) 1) ⊆ T := by
        rintro _ ⟨⟨E, y⟩, ⟨hE, hy⟩, rfl⟩
        rcases hy.1.eq_or_lt with h1 | h1
        · exact Or.inr ⟨E, hφs hE, by simp [show y = 0 from h1.symm]⟩
        · exact Or.inl (by simpa [hS] using h1)
      obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn (hcont.mono hKT)
      have t1 : Tendsto (fun η : ℝ => ∫ E : ℝ, (φ E : ℂ) * F (E + η * Complex.I)) (𝓝[>] 0)
          (𝓝 (∫ E : ℝ, (φ E : ℂ) * Fe E)) := by
        refine tendsto_integral_filter_of_dominated_convergence (fun E => |φ E| * M) ?_ ?_
          (ht.integrable_abs.mul_const M) (Eventually.of_forall fun E => ?_)
        · filter_upwards [self_mem_nhdsWithin] with η hη
          refine (ht.integrable_mul (G := fun E : ℝ => F (E + η * Complex.I)) ?_).aestronglyMeasurable
          exact h.diff.continuousOn.comp_continuous (by fun_prop) fun s => by simpa using hη
        · filter_upwards [Ioc_mem_nhdsGT one_pos] with η hη
          refine Eventually.of_forall fun E => ?_
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          by_cases hE : φ E = 0
          · simp [hE]
          · refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
            rw [← hin _ (show (E : ℂ) + η * Complex.I ∈ S by simpa [hS] using hη.1)]
            exact hM _ ⟨(E, η), ⟨h0 E hE, hη.1.le, hη.2⟩, rfl⟩
        · by_cases hE : φ E = 0
          · simp [hE]
          · refine Tendsto.const_mul _ ?_
            have h1 := tendsto_extendFrom (exists_limit h hw hf hreg (hφs (h0 E hE)))
            refine h1.comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
            · have h2 : Tendsto (fun η : ℝ => (E : ℂ) + η * Complex.I) (𝓝 0) (𝓝 ((E : ℂ) + (0 : ℝ) * Complex.I)) :=
                Continuous.tendsto (by fun_prop) 0
              simp only [Complex.ofReal_zero, zero_mul, add_zero] at h2
              exact h2.mono_left nhdsWithin_le_nhds
            · filter_upwards [self_mem_nhdsWithin] with η hη
              simpa [hS] using hη
      have e1 := tendsto_nhds_unique (hw φ ht hφs) t1
      have e2 : ∫ E : ℝ, φ E • (f E - Fe E) = (∫ E : ℝ, (φ E : ℂ) * f E) - ∫ E : ℝ, (φ E : ℂ) * Fe E := by
        rw [← integral_sub (ht.integrable_loc hf hφs)
          (ht.integrable_loc (hg.locallyIntegrableOn measurableSet_Ioo) hφs)]
        refine integral_congr_ae (Eventually.of_forall fun E => ?_)
        simp only [Complex.real_smul, mul_sub]
      rw [e2, e1, sub_self]
  filter_upwards [hzero] with E hE hEI
  exact sub_eq_zero.1 (hE hEI)

end

end Anderson3D.Bdry
