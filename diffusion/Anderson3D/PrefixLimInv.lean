import Anderson3D.PrefixTreeInst

/-!
# Invertible limits

In Lean the inverse of a singular matrix is `0`. So a quantity of the run which contains an inverse converges only if the limit of
the matrix is invertible. This file gives the general reasons.

* `IsBox c M` : in some torus and some chart, `M` is a cut lattice operator with real diagonal at terminal sites, damping at least
  `c` at the other sites, no cut edge at a terminal site, and the metric condition. The horizon does not occur in `c` or `M`.
* `isClosed_isBox` : for `c > 0` these matrices form a closed set. So a limit of box operators of different horizons is a box
  operator, and `IsBox.isUnit` : it is invertible at every real energy. `IsBox.exists_inv_le` : one bound for all inverses.
* `box_eventually`, `tame_box_inv`, `box_lim_isUnit`, `stableOn_osc_box` : consequences for the run.
* `isUnit_step_divisor` : the divisor of one step is invertible if the cumulative divisors before and after it are.
* `tame_wood` : the Woodbury update.
* `heat_divisor_ne_zero`, `tame_heat_reply` : one reply of the heat step.
* `one_sub_mul_ne_zero`, `tame_div_one_sub` : change of the clock of a site.
-/

namespace Anderson3D.PrefixLim

open Filter Topology Set Matrix
open Anderson3D.ResetGeom Anderson3D.PrefixTree

variable {n : Type*} [Fintype n] [DecidableEq n]

/-! ## Box operators -/

/-- `M` is a cut lattice operator in a chart, with damping at least `c` off the terminal set `T`. -/
def IsBox (c : ℝ) (M : Matrix n n ℂ) : Prop :=
  ∃ (L : ℕ) (_ : NeZero L) (Q T : Finset (Torus3D L)) (y : Torus3D L → ℂ) (b : ℝ) (e : n ≃ {x // x ∈ Q}),
    4 * (Nat.ceil (2 * b) + 2) + 2 < L ∧
    (∀ x ∈ Q, x ∈ T → ∀ w : Torus3D L, torusAdj L x w → w ∈ Q) ∧
    (∀ x ∈ Q, x ∈ T → (y x).im = 0) ∧ (∀ x ∈ Q, x ∉ T → c ≤ -(y x).im) ∧
    (∀ x z : Torus3D L, (torusL1Dist L x z : ℝ) / 2 - b ≤ collapsedDist L T x z) ∧
    M = (cutSchrodingerMat L Q y 0).submatrix e e

omit [Fintype n] in
lemma chart_apply {L : ℕ} [NeZero L] {Q : Finset (Torus3D L)} (y : Torus3D L → ℂ) (e : n ≃ {x // x ∈ Q}) (i j : n) :
    (cutSchrodingerMat L Q y 0).submatrix e e i j =
      (if i = j then y (e i).1 else 0) - if torusAdj L (e i).1 (e j).1 then 1 else 0 := by
  simp only [Matrix.submatrix_apply, cutSchrodingerMat, e.injective.eq_iff, Complex.ofReal_zero, sub_zero]

lemma not_torusAdj_self {L : ℕ} [NeZero L] (x : Torus3D L) : ¬ torusAdj L x x := by
  unfold torusAdj; rw [torusL1Dist_self]; exact zero_ne_one

/-- **A box operator is invertible at every real energy.** -/
theorem IsBox.isUnit {c : ℝ} (hc : 0 < c) {M : Matrix n n ℂ} (h : IsBox c M) (E : ℝ) :
    IsUnit (M - (E : ℂ) • 1).det := by
  obtain ⟨L, _, Q, T, y, b, e, hL, h1, h2, h3, h4, rfl⟩ := h
  exact chart_box_isUnit Q T y hL h1 h2 (fun x hx hxT => by linarith [h3 x hx hxT]) h4 e E

omit [Fintype n] in
/-- A real diagonal may be added, in particular an energy. -/
theorem IsBox.add_real {c : ℝ} {M : Matrix n n ℂ} (h : IsBox c M) (d : n → ℝ) :
    IsBox c (M + Matrix.diagonal fun i => (d i : ℂ)) := by
  classical
  obtain ⟨L, hN, Q, T, y, b, e, hL, h1, h2, h3, h4, rfl⟩ := h
  let D : Torus3D L → ℝ := fun x => if hx : x ∈ Q then d (e.symm ⟨x, hx⟩) else 0
  have hD : ∀ i, D (e i).1 = d i := fun i => by
    change (if hx : (e i).1 ∈ Q then d (e.symm ⟨(e i).1, hx⟩) else 0) = d i
    rw [dite_eq_left (e i).2]; simp
  refine ⟨L, hN, Q, T, fun x => y x + (D x : ℂ), b, e, hL, h1, ?_, ?_, h4, ?_⟩
  · intro x hx hT; rw [Complex.add_im, Complex.ofReal_im, add_zero]; exact h2 x hx hT
  · intro x hx hT; rw [Complex.add_im, Complex.ofReal_im, add_zero]; exact h3 x hx hT
  · ext i j
    rw [Matrix.add_apply, chart_apply, chart_apply, Matrix.diagonal_apply, hD]
    by_cases hij : i = j
    · subst hij; simp only [↓reduceIte]; ring
    · simp [hij]

omit [Fintype n] in
theorem IsBox.sub_energy {c : ℝ} {M : Matrix n n ℂ} (h : IsBox c M) (E : ℝ) : IsBox c (M - (E : ℂ) • 1) := by
  have h1 := h.add_real fun _ => -E
  convert h1 using 1
  ext i j
  by_cases hij : i = j
  · subst hij; simp [sub_eq_add_neg]
  · simp [hij]

omit [Fintype n] [DecidableEq n] in
theorem IsBox.mono {c c' : ℝ} (h : c' ≤ c) {M : Matrix n n ℂ} (hM : IsBox c M) : IsBox c' M := by
  obtain ⟨L, hN, Q, T, y, b, e, hL, h1, h2, h3, h4, h5⟩ := hM
  exact ⟨L, hN, Q, T, y, b, e, hL, h1, h2, fun x hx hT => h.trans (h3 x hx hT), h4, h5⟩

/-- **Limits of box operators are box operators**, also if the horizons, the tori and the charts differ. -/
theorem isClosed_isBox {c : ℝ} (hc : 0 < c) : IsClosed {M : Matrix n n ℂ | IsBox c M} := by
  rw [← closure_subset_iff_isClosed]
  intro M₀ hM₀
  have hcont : ∀ i j, Continuous fun M : Matrix n n ℂ => M i j := fun i j => continuous_id.matrix_elem i j
  have hdiag : ∀ i, (M₀ i i).im = 0 ∨ (M₀ i i).im ≤ -c := fun i => by
    have hcl : IsClosed {M : Matrix n n ℂ | (M i i).im = 0 ∨ (M i i).im ≤ -c} :=
      (isClosed_eq (Complex.continuous_im.comp (hcont i i)) continuous_const).union
        (isClosed_le (Complex.continuous_im.comp (hcont i i)) continuous_const)
    refine closure_minimal ?_ hcl hM₀
    rintro M ⟨L, _, Q, T, y, b, e, -, -, h2, h3, -, rfl⟩
    change ((cutSchrodingerMat L Q y 0).submatrix e e i i).im = 0 ∨ ((cutSchrodingerMat L Q y 0).submatrix e e i i).im ≤ -c
    rw [chart_apply, ite_eq_left rfl, ite_eq_right (not_torusAdj_self _), sub_zero]
    by_cases hT : (e i).1 ∈ T
    · exact Or.inl (h2 _ (e i).2 hT)
    · exact Or.inr (by linarith [h3 _ (e i).2 hT])
  have hoff : ∀ i j, i ≠ j → M₀ i j = 0 ∨ M₀ i j = -1 := fun i j hij => by
    have hcl : IsClosed {M : Matrix n n ℂ | M i j = 0 ∨ M i j = -1} :=
      (isClosed_eq (hcont i j) continuous_const).union (isClosed_eq (hcont i j) continuous_const)
    refine closure_minimal ?_ hcl hM₀
    rintro M ⟨L, _, Q, T, y, b, e, -, -, -, -, -, rfl⟩
    change (cutSchrodingerMat L Q y 0).submatrix e e i j = 0 ∨ (cutSchrodingerMat L Q y 0).submatrix e e i j = -1
    rw [chart_apply, ite_eq_right hij]
    split_ifs
    · right; ring
    · left; ring
  -- one box operator near the limit
  have hr : 0 < min c 1 / 2 := by have := lt_min hc one_pos; linarith
  have hnear : ∀ᶠ M in 𝓝 M₀, ∀ i j, ‖M i j - M₀ i j‖ < min c 1 / 2 :=
    eventually_all.2 fun i => eventually_all.2 fun j => by
      have h1 : Tendsto (fun M : Matrix n n ℂ => ‖M i j - M₀ i j‖) (𝓝 M₀) (𝓝 0) := by
        simpa using (((hcont i j).tendsto M₀).sub_const (M₀ i j)).norm
      exact h1.eventually_lt_const hr
  obtain ⟨M, hM, hMn⟩ := ((mem_closure_iff_frequently.1 hM₀).and_eventually hnear).exists
  obtain ⟨L, hN, Q, T, y, b, e, hL, h1, h2, h3, h4, rfl⟩ := hM
  have hcr : min c 1 / 2 ≤ c / 2 := by linarith [min_le_left c 1]
  have h1r : min c 1 / 2 ≤ 1 / 2 := by linarith [min_le_right c 1]
  have him : ∀ i, |(y (e i).1).im - (M₀ i i).im| < c / 2 := fun i => by
    have h5 := hMn i i
    rw [chart_apply, ite_eq_left rfl, ite_eq_right (not_torusAdj_self _), sub_zero] at h5
    have h6 := Complex.abs_im_le_norm (y (e i).1 - M₀ i i)
    rw [Complex.sub_im] at h6
    linarith
  let y₀ : Torus3D L → ℂ := fun x => if hx : x ∈ Q then M₀ (e.symm ⟨x, hx⟩) (e.symm ⟨x, hx⟩) else 0
  have hy₀ : ∀ i, y₀ (e i).1 = M₀ i i := fun i => by
    change (if hx : (e i).1 ∈ Q then M₀ (e.symm ⟨(e i).1, hx⟩) (e.symm ⟨(e i).1, hx⟩) else 0) = _
    rw [dite_eq_left (e i).2]; simp
  have hsurj : ∀ x ∈ Q, ∃ i, (e i).1 = x := fun x hx => ⟨e.symm ⟨x, hx⟩, by simp⟩
  refine ⟨L, hN, Q, T, y₀, b, e, hL, h1, ?_, ?_, h4, ?_⟩
  · intro x hx hT
    obtain ⟨i, rfl⟩ := hsurj x hx
    rw [hy₀]
    have h5 := abs_lt.1 (him i)
    rw [h2 _ hx hT] at h5
    rcases hdiag i with h6 | h6
    · exact h6
    · linarith [h5.2]
  · intro x hx hT
    obtain ⟨i, rfl⟩ := hsurj x hx
    rw [hy₀]
    have h5 := abs_lt.1 (him i)
    have h7 := h3 _ hx hT
    rcases hdiag i with h6 | h6
    · linarith [h5.1]
    · linarith
  · ext i j
    rw [chart_apply, hy₀]
    by_cases hij : i = j
    · subst hij; rw [ite_eq_left rfl, ite_eq_right (not_torusAdj_self _), sub_zero]
    · have h5 := hMn i j
      rw [chart_apply, ite_eq_right hij] at h5
      rw [ite_eq_right hij]
      rcases hoff i j hij with h6 | h6 <;> rw [h6] at h5 ⊢ <;> split_ifs at h5 ⊢ <;> norm_num at h5 ⊢ <;> linarith

theorem IsBox.of_tendsto {X : Type*} {l : Filter X} [NeBot l] {c : ℝ} (hc : 0 < c) {M : X → Matrix n n ℂ}
    {M₀ : Matrix n n ℂ} (ht : Tendsto M l (𝓝 M₀)) (h : ∀ᶠ x in l, IsBox c (M x)) : IsBox c M₀ :=
  (isClosed_isBox hc).mem_of_tendsto ht h

/-- **One bound for the inverses of all box operators** of a given size with bounded entries, whatever the horizon. -/
theorem IsBox.exists_inv_le {c : ℝ} (hc : 0 < c) (R : ℝ) :
    ∃ K : ℝ, ∀ M : Matrix n n ℂ, IsBox c M → (∀ i j, ‖M i j‖ ≤ R) → ∀ i j, ‖M⁻¹ i j‖ ≤ K := by
  have hK : IsCompact {N : Matrix n n ℂ | ∀ i j, N i j ∈ Metric.closedBall (0 : ℂ) R} := by
    have := isCompact_univ_pi (X := fun _ : n => n → ℂ) fun _ : n =>
      isCompact_univ_pi (X := fun _ : n => ℂ) fun _ : n => isCompact_closedBall (0 : ℂ) R
    refine this.of_isClosed_subset ?_ fun N hN i _ j _ => hN i j
    simp only [ofPred_forall]
    exact isClosed_iInter fun i => isClosed_iInter fun j =>
      Metric.isClosed_closedBall.preimage (continuous_id.matrix_elem i j)
  have hS := hK.inter_right (isClosed_isBox (n := n) hc)
  have hcont : ContinuousOn (fun M : Matrix n n ℂ => M⁻¹)
      ({N : Matrix n n ℂ | ∀ i j, N i j ∈ Metric.closedBall (0 : ℂ) R} ∩ {M | IsBox c M}) := fun M hM => by
    have h := hM.2.isUnit hc 0
    rw [Complex.ofReal_zero, zero_smul, sub_zero] at h
    exact (continuousAt_matrix_inv h).continuousWithinAt
  choose K hK' using fun i j => hS.exists_bound_of_continuousOn
    (((continuous_id.matrix_elem i j).comp_continuousOn hcont : ContinuousOn (fun M : Matrix n n ℂ => M⁻¹ i j) _))
  refine ⟨∑ i, ∑ j, |K i j|, fun M hM hR i j => ?_⟩
  have h1 := hK' i j M ⟨fun i j => by simpa using hR i j, hM⟩
  have h2 : |K i j| ≤ ∑ j, |K i j| :=
    Finset.single_le_sum (f := fun j => |K i j|) (fun _ _ => abs_nonneg _) (Finset.mem_univ j)
  have h3 : ∑ j, |K i j| ≤ ∑ i, ∑ j, |K i j| :=
    Finset.single_le_sum (f := fun i => ∑ j, |K i j|) (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ i)
  exact h1.trans ((le_abs_self _).trans (h2.trans h3))

section Tame

variable {X : Type*} {l : ℝ → Filter X} {C : Set ℝ} [∀ κ, NeBot (l κ)]

omit [Fintype n] [DecidableEq n] [∀ κ, NeBot (l κ)] in
/-- A damping which converges to a positive number is bounded below. -/
theorem box_eventually {M : ℝ → X → Matrix n n ℂ} {c : ℝ → X → ℝ}
    (hc : ∀ κ ∈ C, ∃ c₀ > 0, Tendsto (c κ) (l κ) (𝓝 c₀)) (h : ∀ κ ∈ C, ∀ᶠ x in l κ, IsBox (c κ x) (M κ x)) :
    ∀ κ ∈ C, ∃ c > 0, ∀ᶠ x in l κ, IsBox c (M κ x) := fun κ hκ => by
  obtain ⟨c₀, h0, h1⟩ := hc κ hκ
  refine ⟨c₀ / 2, by linarith, ?_⟩
  filter_upwards [h1.eventually_const_lt (show c₀ / 2 < c₀ by linarith), h κ hκ] with x h2 h3
  exact h3.mono h2.le

/-- Hypothesis `hU` of `stableOn_osc`. -/
theorem box_lim_isUnit {M : ℝ → X → Matrix n n ℂ} (h : ∀ κ ∈ C, ∃ c > 0, ∀ᶠ x in l κ, IsBox c (M κ x)) :
    ∀ κ ∈ C, ∀ M₀, Tendsto (M κ) (l κ) (𝓝 M₀) → ∀ E : ℝ, IsUnit (M₀ - (E : ℂ) • 1).det := fun κ hκ _ ht E =>
  let ⟨_, hc, h⟩ := h κ hκ
  (IsBox.of_tendsto hc ht h).isUnit hc E

/-- **Inverses of box operators** at a tame energy are tame. No bound on the inverse is needed. -/
theorem tame_box_inv {M : ℝ → X → Matrix n n ℂ} (hM : TameOn l C M)
    (h : ∀ κ ∈ C, ∃ c > 0, ∀ᶠ x in l κ, IsBox c (M κ x)) {E : ℝ → X → ℝ} (hE : TameOn l C E) :
    TameOn l C fun κ x => (M κ x - (E κ x : ℂ) • 1)⁻¹ := by
  refine (hM.prodMk hE).map (g := fun p : Matrix n n ℂ × ℝ => (p.1 - (p.2 : ℂ) • 1)⁻¹) fun κ hκ y hy => ?_
  have h1 := box_lim_isUnit h κ hκ y.1 ((continuous_fst.tendsto y).comp hy) y.2
  have h2 : Continuous fun p : Matrix n n ℂ × ℝ => p.1 - (p.2 : ℂ) • (1 : Matrix n n ℂ) :=
    continuous_fst.sub ((Complex.continuous_ofReal.comp continuous_snd).smul continuous_const)
  exact ContinuousAt.comp (f := fun p : Matrix n n ℂ × ℝ => p.1 - (p.2 : ℂ) • (1 : Matrix n n ℂ))
    (g := fun M : Matrix n n ℂ => M⁻¹) (continuousAt_matrix_inv h1) h2.continuousAt

theorem tame_box_inv_zero {M : ℝ → X → Matrix n n ℂ} (hM : TameOn l C M)
    (h : ∀ κ ∈ C, ∃ c > 0, ∀ᶠ x in l κ, IsBox c (M κ x)) : TameOn l C fun κ x => (M κ x)⁻¹ :=
  (tame_box_inv hM h (.const 0)).congr fun _ _ => Eventually.of_forall fun _ => by
    rw [Complex.ofReal_zero, zero_smul, sub_zero]

/-- **Oscillation tests of box inverses** on a cell. -/
theorem stableOn_osc_box {M : ℝ → X → Matrix n n ℂ} (hM : TameOn l C M)
    (h : ∀ κ ∈ C, ∃ c > 0, ∀ᶠ x in l κ, IsBox c (M κ x)) {δ : X → ℝ} {δ₀ : ℝ}
    (hδ : ∀ κ ∈ C, Tendsto δ (l κ) (𝓝 δ₀)) (hδ0 : δ₀ ≠ 0) {a b : ℝ} (hab : a ≤ b) (i j : n) :
    (StableOn l C fun κ x => decide (oscOn a b (fun E => ((M κ x - (E : ℂ) • 1)⁻¹ i j).re) ≤ κ * δ x)) ∧
    StableOn l C fun κ x => decide (oscOn a b (fun E => ((M κ x - (E : ℂ) • 1)⁻¹ i j).im) ≤ κ * δ x) :=
  stableOn_osc hM hδ hδ0 hab (fun κ hκ M₀ ht E _ => box_lim_isUnit h κ hκ M₀ ht E) i j

end Tame

/-! ## Woodbury divisors -/

/-- The divisor of an update supported on `Z` may be computed on `Z`. -/
theorem det_one_add_restrict (G : Matrix n n ℂ) (Z : Finset n) (d : n → ℂ) (hd : ∀ i, i ∉ Z → d i = 0) :
    (1 + G * Matrix.diagonal d).det =
      (1 + G.submatrix (Subtype.val : {z // z ∈ Z} → n) Subtype.val * Matrix.diagonal fun a : {z // z ∈ Z} => d a.1).det := by
  have h : G * Matrix.diagonal d = (G * Matrix.diagonal d).submatrix id (Subtype.val : {z // z ∈ Z} → n) *
      (1 : Matrix n n ℂ).submatrix Subtype.val id := by
    ext i j
    rw [Matrix.mul_apply (M := (G * Matrix.diagonal d).submatrix id Subtype.val)]
    simp only [Matrix.submatrix_apply, id_eq, Matrix.mul_diagonal, Matrix.one_apply, mul_ite, mul_one, mul_zero]
    by_cases hj : j ∈ Z
    · rw [Finset.sum_eq_single ⟨j, hj⟩ (fun a _ ha => ite_eq_right fun h => ha (Subtype.ext h))
        fun h => absurd (Finset.mem_univ _) h, ite_eq_left rfl]
    · rw [hd j hj, mul_zero]
      exact (Finset.sum_eq_zero fun a _ => ite_eq_right fun h : a.1 = j => hj (h ▸ a.2)).symm
  rw [h, Matrix.det_one_add_mul_comm]
  congr 2
  ext a b
  rw [Matrix.mul_apply]
  simp [Matrix.one_apply, Matrix.mul_diagonal]

/-- **The divisor of one step** from the cumulative divisors before and after the step. -/
theorem isUnit_step_divisor {G D D' : Matrix n n ℂ} (h : IsUnit (1 + G * D).det) (h' : IsUnit (1 + G * D').det) :
    IsUnit (1 + (1 + G * D)⁻¹ * G * (D' - D)).det := by
  have h1 : 1 + (1 + G * D)⁻¹ * G * (D' - D) = (1 + G * D)⁻¹ * (1 + G * D') := by
    have h2 : (1 + G * D)⁻¹ * (1 + G * D) = 1 := Matrix.nonsing_inv_mul _ h
    calc 1 + (1 + G * D)⁻¹ * G * (D' - D) = (1 + G * D)⁻¹ * (1 + G * D) + (1 + G * D)⁻¹ * G * (D' - D) := by rw [h2]
      _ = (1 + G * D)⁻¹ * (1 + G * D') := by noncomm_ring
  rw [h1, Matrix.det_mul]
  exact (Matrix.isUnit_nonsing_inv_det _ h).mul h'

/-- Divisor of the update `d` on `Z`. -/
def divZ (G : Matrix n n ℂ) (Z : Finset n) (d : n → ℂ) : Matrix {z // z ∈ Z} {z // z ∈ Z} ℂ :=
  1 + G.submatrix Subtype.val Subtype.val * Matrix.diagonal fun a : {z // z ∈ Z} => d a.1

/-- The updated inverse, by the formula of `woodburyUpdateRes`. -/
noncomputable def wood (G : Matrix n n ℂ) (Z : Finset n) (d : n → ℂ) : Matrix n n ℂ := fun i j =>
  G i j - ∑ a : {z // z ∈ Z}, ∑ b : {z // z ∈ Z}, G i a.1 * (Matrix.diagonal (fun a : {z // z ∈ Z} => d a.1) * (divZ G Z d)⁻¹) a b * G b.1 j

omit [Fintype n] in
lemma continuous_divZ (Z : Finset n) : Continuous fun p : Matrix n n ℂ × (n → ℂ) => divZ p.1 Z p.2 := by
  unfold divZ
  refine continuous_const.add ((continuous_fst.matrix_submatrix _ _).matrix_mul ?_)
  exact Continuous.matrix_diagonal (continuous_pi fun a => (continuous_apply a.1).comp continuous_snd)

omit [Fintype n] in
lemma continuousAt_wood (Z : Finset n) {p : Matrix n n ℂ × (n → ℂ)} (h : IsUnit (divZ p.1 Z p.2).det) :
    ContinuousAt (fun p : Matrix n n ℂ × (n → ℂ) => wood p.1 Z p.2) p := by
  have hG : ∀ i j, ContinuousAt (fun p : Matrix n n ℂ × (n → ℂ) => p.1 i j) p := fun i j =>
    (continuous_fst.matrix_elem i j).continuousAt
  have hI : ContinuousAt (fun p : Matrix n n ℂ × (n → ℂ) => (divZ p.1 Z p.2)⁻¹) p :=
    ContinuousAt.comp (f := fun p : Matrix n n ℂ × (n → ℂ) => divZ p.1 Z p.2)
      (g := fun M : Matrix {z // z ∈ Z} {z // z ∈ Z} ℂ => M⁻¹) (continuousAt_matrix_inv h) (continuous_divZ Z).continuousAt
  have hI' : ∀ a b, ContinuousAt (fun p : Matrix n n ℂ × (n → ℂ) => (divZ p.1 Z p.2)⁻¹ a b) p := fun a b =>
    (continuousAt_pi.1 (continuousAt_pi.1 hI a) b)
  refine continuousAt_pi.2 fun i => continuousAt_pi.2 fun j => ?_
  simp only [wood, Matrix.diagonal_mul]
  refine (hG i j).sub (tendsto_finsetSum _ fun a _ => tendsto_finsetSum _ fun b _ => ?_)
  exact ((hG i a.1).mul ((((continuous_apply a.1).comp continuous_snd).continuousAt).mul (hI' a b))).mul (hG b.1 j)

omit [Fintype n] in
/-- **The update is tame** if the limit of the divisor is invertible. -/
theorem tame_wood_of_lim {X : Type*} {l : ℝ → Filter X} {C : Set ℝ} {G : ℝ → X → Matrix n n ℂ} {d : ℝ → X → n → ℂ}
    (hG : TameOn l C G) (hd : TameOn l C d) (Z : Finset n)
    (h : ∀ κ ∈ C, ∀ g δ, Tendsto (G κ) (l κ) (𝓝 g) → Tendsto (d κ) (l κ) (𝓝 δ) → IsUnit (divZ g Z δ).det) :
    TameOn l C fun κ x => wood (G κ x) Z (d κ x) :=
  (hG.prodMk hd).map (g := fun p => wood p.1 Z p.2) fun κ hκ y hy =>
    continuousAt_wood Z (h κ hκ y.1 y.2 ((continuous_fst.tendsto y).comp hy) ((continuous_snd.tendsto y).comp hy))

omit [Fintype n] in
/-- **The update is tame after a passed divisor test.** -/
theorem tame_wood {X : Type*} {l : ℝ → Filter X} {C : Set ℝ} [∀ κ, NeBot (l κ)] {G : ℝ → X → Matrix n n ℂ}
    {d : ℝ → X → n → ℂ} (hG : TameOn l C G) (hd : TameOn l C d) (Z : Finset n)
    (h : ∀ κ ∈ C, ∃ K : ℝ, ∀ᶠ x in l κ, IsUnit (divZ (G κ x) Z (d κ x)).det ∧ ∀ i j, ‖(divZ (G κ x) Z (d κ x))⁻¹ i j‖ ≤ K) :
    TameOn l C fun κ x => wood (G κ x) Z (d κ x) :=
  tame_wood_of_lim hG hd Z fun κ hκ g δ h1 h2 => by
    obtain ⟨K, hK⟩ := h κ hκ
    exact isUnit_det_of_tendsto (((continuous_divZ Z).tendsto (g, δ)).comp (h1.prodMk_nhds h2)) (hK.mono fun _ h => h.1)
      (hK.mono fun _ h => h.2)

/-! ## The heat step -/

/-- **The divisor of a reply** is not zero if the operators before and after the reply are invertible. -/
theorem heat_divisor_ne_zero {M : Matrix n n ℂ} (h : IsUnit M.det) (a : n) (ξ : ℂ)
    (h' : IsUnit (M + Matrix.diagonal (Pi.single a ξ)).det) : 1 + ξ * M⁻¹ a a ≠ 0 := by
  intro h0
  let v : n → ℂ := fun i => M⁻¹ i a
  have hMv : M *ᵥ v = Pi.single a 1 := by
    have h1 : M * M⁻¹ = 1 := Matrix.mul_nonsing_inv _ h
    funext i
    have h2 := congrFun (congrFun h1 i) a
    rw [Matrix.mul_apply] at h2
    change ∑ j, M i j * M⁻¹ j a = _
    rw [h2, Matrix.one_apply, Pi.single_apply]
  have hv : v ≠ 0 := fun h1 => by
    rw [h1, Matrix.mulVec_zero] at hMv
    have := congrFun hMv a
    simp at this
  have hz : (M + Matrix.diagonal (Pi.single a ξ)) *ᵥ v = 0 := by
    rw [Matrix.add_mulVec, hMv]
    funext i
    rw [Pi.add_apply, Matrix.mulVec_diagonal, Pi.zero_apply]
    by_cases hi : i = a
    · subst hi; rw [Pi.single_eq_same, Pi.single_eq_same]; exact h0
    · rw [Pi.single_eq_of_ne hi, Pi.single_eq_of_ne hi]; ring
  exact h'.ne_zero (Matrix.exists_mulVec_eq_zero_iff.1 ⟨v, hv, hz⟩)

/-- **One reply of the heat step is tame**: the operators before and after it are box operators. -/
theorem tame_heat_reply {X : Type*} {l : ℝ → Filter X} {C : Set ℝ} [∀ κ, NeBot (l κ)] {M : ℝ → X → Matrix n n ℂ}
    {ξ : ℝ → X → ℂ} (a : n) (hM : TameOn l C M) (hξ : TameOn l C ξ) (h : ∀ κ ∈ C, ∃ c > 0, ∀ᶠ x in l κ, IsBox c (M κ x))
    (h' : ∀ κ ∈ C, ∃ c > 0, ∀ᶠ x in l κ, IsBox c (M κ x + Matrix.diagonal (Pi.single a (ξ κ x)))) :
    TameOn l C fun κ x => HeatDynamics.heatUpdatedG (M κ x)⁻¹ a (ξ κ x) := by
  have hlim : ∀ κ ∈ C, ∀ m z, Tendsto (M κ) (l κ) (𝓝 m) → Tendsto (ξ κ) (l κ) (𝓝 z) → 1 + z * m⁻¹ a a ≠ 0 := by
    intro κ hκ m z h1 h2
    obtain ⟨c, hc, h3⟩ := h κ hκ
    obtain ⟨c', hc', h4⟩ := h' κ hκ
    have h5 := (IsBox.of_tendsto hc h1 h3).isUnit hc 0
    have hs : Continuous fun z : ℂ => (Matrix.diagonal (Pi.single a z) : Matrix n n ℂ) :=
      Continuous.matrix_diagonal (continuous_const.update a continuous_id)
    have h6 := (IsBox.of_tendsto hc' (h1.add ((hs.tendsto z).comp h2)) h4).isUnit hc' 0
    rw [Complex.ofReal_zero, zero_smul, sub_zero] at h5 h6
    exact heat_divisor_ne_zero h5 a z h6
  refine (hM.prodMk hξ).map (g := fun p : Matrix n n ℂ × ℂ => HeatDynamics.heatUpdatedG p.1⁻¹ a p.2) fun κ hκ y hy => ?_
  have h1 := (continuous_fst.tendsto y).comp hy
  have h2 := hlim κ hκ y.1 y.2 h1 ((continuous_snd.tendsto y).comp hy)
  have h3 := box_lim_isUnit h κ hκ y.1 h1 0
  rw [Complex.ofReal_zero, zero_smul, sub_zero] at h3
  have hI : ContinuousAt (fun p : Matrix n n ℂ × ℂ => p.1⁻¹) y :=
    ContinuousAt.comp (f := fun p : Matrix n n ℂ × ℂ => p.1) (g := fun M : Matrix n n ℂ => M⁻¹)
      (continuousAt_matrix_inv h3) continuousAt_fst
  have he : ∀ i j, ContinuousAt (fun p : Matrix n n ℂ × ℂ => p.1⁻¹ i j) y := fun i j =>
    continuousAt_pi.1 (continuousAt_pi.1 hI i) j
  refine continuousAt_pi.2 fun i => continuousAt_pi.2 fun j => ?_
  change ContinuousAt (fun p : Matrix n n ℂ × ℂ =>
    p.1⁻¹ i j - (p.2 / (1 + p.2 * p.1⁻¹ a a)) * (p.1⁻¹ i a * p.1⁻¹ a j)) y
  exact (he i j).sub ((continuousAt_snd.div (continuousAt_const.add (continuousAt_snd.mul (he a a))) h2).mul
    ((he i a).mul (he a j)))

/-! ## The clock of a site -/

lemma one_sub_mul_ne_zero (Δ : ℝ) {r : ℂ} (hr : 0 < r.im) : 1 - (Δ : ℂ) * r ≠ 0 := by
  intro h
  have h1 := congrArg Complex.im h
  have h2 := congrArg Complex.re h
  simp only [Complex.sub_im, Complex.one_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, zero_sub,
    Complex.zero_im, neg_eq_zero, mul_eq_zero] at h1
  rcases h1 with h1 | h1
  · rw [h1] at h2; simp at h2
  · exact hr.ne' h1

/-- `r / (1 - Δ r)` is tame if `Im r` stays away from `0`. -/
theorem tame_div_one_sub {X : Type*} {l : ℝ → Filter X} {C : Set ℝ} [∀ κ, NeBot (l κ)] {Δ : ℝ → X → ℝ} {r : ℝ → X → ℂ}
    (hΔ : TameOn l C Δ) (hr : TameOn l C r) (h : ∀ κ ∈ C, ∃ c > 0, ∀ᶠ x in l κ, c ≤ (r κ x).im) :
    TameOn l C fun κ x => r κ x / (1 - (Δ κ x : ℂ) * r κ x) := by
  refine (hΔ.prodMk hr).map (g := fun p : ℝ × ℂ => p.2 / (1 - (p.1 : ℂ) * p.2)) fun κ hκ y hy => ?_
  obtain ⟨c, hc, h1⟩ := h κ hκ
  have h2 : c ≤ y.2.im := ge_of_tendsto ((Complex.continuous_im.tendsto _).comp ((continuous_snd.tendsto y).comp hy)) h1
  exact continuousAt_snd.div (continuousAt_const.sub
    (((Complex.continuous_ofReal.comp continuous_fst).continuousAt).mul continuousAt_snd))
    (one_sub_mul_ne_zero _ (hc.trans_le h2))

/-- Quotients whose denominators stay away from `0`. -/
theorem tame_div {X : Type*} {l : ℝ → Filter X} {C : Set ℝ} [∀ κ, NeBot (l κ)] {u v : ℝ → X → ℂ} (hu : TameOn l C u)
    (hv : TameOn l C v) (h : ∀ κ ∈ C, ∃ c > 0, ∀ᶠ x in l κ, c ≤ ‖v κ x‖) : TameOn l C fun κ x => u κ x / v κ x := by
  refine (hu.prodMk hv).map (g := fun p : ℂ × ℂ => p.1 / p.2) fun κ hκ y hy => ?_
  obtain ⟨c, hc, h1⟩ := h κ hκ
  have h2 : c ≤ ‖y.2‖ := ge_of_tendsto ((continuous_snd.tendsto y).comp hy).norm h1
  exact continuousAt_fst.div continuousAt_snd (norm_pos_iff.1 (hc.trans_le h2))

end Anderson3D.PrefixLim
