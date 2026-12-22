import Anderson3D.CauchyFlowStep

/-!
# The flow equation for Cauchy noise on a finite graph

`A` is a real symmetric matrix on a finite set `V`, `b` a real background, `X` a family of independent standard Cauchy
variables. At absorption `t` the noise has width `lam - t`:

  `G = (A + diag (b + (lam - t) X) - i t)⁻¹`.

* `hasDerivWithinAt_Phi`, `hasDerivAt_Phi`: `d/dt E Q_t(f) = 4 E ∑_x Im G x x (mean change of f seen from x)²`.
  At `t = lam` this is the derivative from the left; there the noise width is `0`.
* `continuousOn_Rate`: the right side is continuous, so `E Q_t(f)` is continuously differentiable on `(0, lam]`.
* `Phi_mono`: `E Q_t(f)` is nondecreasing in `t`.
* `Phi_defect`, `Phi_le_free`: the noise-free energy at absorption `lam` is an upper bound, with exact defect.

Scope.
* `b` is a fixed vector; the energy is part of `A` or `b`. A random background independent of the noise follows by
  averaging over it, and is not in the statements.
* Along the flow the noise width `lam - t` changes with `t`. Nothing here concerns the limit `t → 0` at fixed disorder.
* Symmetry of `A` is essential.
-/

open MeasureTheory Filter Topology Matrix Finset
open Anderson3D.Cauchy2D

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false

namespace Anderson3D.CauchyFlow

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The resolvent `(A + diag (b + (lam - t) X) - i t)⁻¹`. -/
noncomputable def G (A : Matrix V V ℝ) (b : V → ℝ) (lam t : ℝ) (X : V → ℝ) : Matrix V V ℂ :=
  (A.map (fun r => (r : ℂ)) + diagonal fun x => ((b x + (lam - t) * X x : ℝ) : ℂ) - Complex.I * t)⁻¹

/-- The Dirichlet energy `Q_t(f) = ½ ∑ 4 t² ‖G x y‖² (f x - f y)²`. -/
noncomputable def Q (t : ℝ) (g : Matrix V V ℂ) (f : V → ℝ) : ℝ :=
  1 / 2 * ∑ x, ∑ y, 4 * t ^ 2 * ‖g x y‖ ^ 2 * (f x - f y) ^ 2

/-- The mean change of `f` seen from `x`: the weights are `‖G x y‖²`, normalized. -/
noncomputable def change (g : Matrix V V ℂ) (f : V → ℝ) (x : V) : ℝ :=
  (∑ y, ‖g x y‖ ^ 2 * (f y - f x)) / ∑ y, ‖g x y‖ ^ 2

/-- The mean energy `E Q_t(f)`. -/
noncomputable def Phi (A : Matrix V V ℝ) (b : V → ℝ) (lam : ℝ) (f : V → ℝ) (t : ℝ) : ℝ :=
  ∫ X, Q t (G A b lam t X) f ∂cauV V

/-- The right side of the flow equation. -/
noncomputable def Rate (A : Matrix V V ℝ) (b : V → ℝ) (lam : ℝ) (f : V → ℝ) (t : ℝ) : ℝ :=
  4 * ∫ X, ∑ x, (G A b lam t X x x).im * change (G A b lam t X) f x ^ 2 ∂cauV V

lemma G_eq (A : Matrix V V ℝ) (b : V → ℝ) (lam t : ℝ) (X : V → ℝ) :
    G A b lam t X = gr A (zz b lam (fun _ => t) X) := rfl

lemma Q_eq (t : ℝ) (g : Matrix V V ℂ) (f : V → ℝ) : Q t g f = Qe (fun x => x) (fun _ => t) g f := by
  simp only [Q, Qe, Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring

lemma Phi_eq (A : Matrix V V ℝ) (b : V → ℝ) (lam : ℝ) (f : V → ℝ) (t : ℝ) :
    Phi A b lam f t = Psi A b lam f (fun _ => t) := by simp only [Phi, Psi, Q_eq, G_eq]

section

variable {A : Matrix V V ℝ} (hA : A.IsSymm) (b f : V → ℝ) {lam t : ℝ} (ht : 0 < t)
include hA ht

/-- Ward identity at constant absorption. -/
lemma im_G (X : V → ℝ) (x : V) : (G A b lam t X x x).im = t * ∑ y, ‖G A b lam t X x y‖ ^ 2 := by
  rw [G_eq, ← sum_ward hA b lam (fun _ => ht) X x, Finset.mul_sum]
  exact Finset.sum_congr rfl fun y _ => by rw [gr_symm hA]

/-- The denominator in `change` is positive. -/
theorem weight_pos (X : V → ℝ) (x : V) : 0 < ∑ y, ‖G A b lam t X x y‖ ^ 2 := by
  have h1 : 0 < (G A b lam t X x x).im := im_gr_pos hA (zz_neg (fun _ => ht) X) x
  rw [im_G hA b ht] at h1
  exact pos_of_mul_pos_right h1 ht.le

lemma drop_eq (X : V → ℝ) (x : V) : drop A (zz b lam (fun _ => t) X) (fun _ => t) f x 0
    = 4 * ((G A b lam t X x x).im * change (G A b lam t X) f x ^ 2) := by
  have h1 := weight_pos (lam := lam) hA b ht X x
  have h2 : drift A (zz b lam (fun _ => t) X) (fun _ => t) f x = t * ∑ y, ‖G A b lam t X x y‖ ^ 2 * (f y - f x) := by
    rw [drift, Finset.mul_sum]
    exact Finset.sum_congr rfl fun y _ => by rw [G_eq, gr_symm hA _ y x]; ring
  rw [drop, h2, ← G_eq, zero_mul, sub_zero, im_G hA b ht, change]
  field_simp

/-- `Q_t(f)` is integrable. -/
theorem integrable_Q : Integrable (fun X => Q t (G A b lam t X) f) (cauV V) := by
  simp only [Q_eq, G_eq]
  exact integrable_Qe hA b lam f fun _ => ht

lemma integrable_term (x : V) :
    Integrable (fun X => (G A b lam t X x x).im * change (G A b lam t X) f x ^ 2) (cauV V) := by
  have h := (integrable_drop hA b lam f (τ := fun _ => t) (fun _ => ht) x (c := 0) (by positivity)).const_mul (1 / 4)
  refine h.congr (Eventually.of_forall fun X => ?_)
  simp only [drop_eq hA b f ht]
  ring

/-- The integrand on the right side is integrable. -/
theorem integrable_rate :
    Integrable (fun X => ∑ x, (G A b lam t X x x).im * change (G A b lam t X) f x ^ 2) (cauV V) :=
  integrable_finsetSum _ fun x _ => integrable_term hA b f ht x

lemma Rate_eq : Rate A b lam f t
    = ∑ x, ∫ X, drop A (zz b lam (fun _ => t) X) (fun _ => t) f x 0 ∂cauV V := by
  rw [Rate, integral_finsetSum _ fun x _ => integrable_term hA b f ht x, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [drop_eq hA b f ht]
  rw [integral_const_mul]

theorem Rate_nonneg : 0 ≤ Rate A b lam f t := by
  refine mul_nonneg (by norm_num) (integral_nonneg fun X => Finset.sum_nonneg fun x _ => mul_nonneg ?_ (sq_nonneg _))
  rw [im_G hA b ht]
  exact mul_nonneg ht.le (weight_pos hA b ht X x).le

/-- **Flow equation**, on `(0, lam]`; at `t = lam` it is the derivative from the left. -/
theorem hasDerivWithinAt_Phi (hl : t ≤ lam) :
    HasDerivWithinAt (Phi A b lam f) (Rate A b lam f t) (Set.Iic lam) t := by
  rw [hasDerivWithinAt_iff_tendsto_slope, Rate_eq hA b f ht]
  set l := 𝓝[Set.Iic lam \ {t}] t with hldef
  have hid : Tendsto (fun s : ℝ => s) l (𝓝 t) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hlo : Tendsto (fun s : ℝ => min s t) l (𝓝 t) := by simpa using hid.min (tendsto_const_nhds (x := t))
  have hhi : Tendsto (fun s : ℝ => max s t) l (𝓝 t) := by simpa using hid.max (tendsto_const_nhds (x := t))
  have hgap : Tendsto (fun s : ℝ => max s t - min s t) l (𝓝 0) := by simpa using hhi.sub hlo
  have hmem : ∀ᶠ s in l, s ≤ lam ∧ s ≠ t := by
    filter_upwards [self_mem_nhdsWithin] with s hs using ⟨hs.1, hs.2⟩
  have hpos : ∀ᶠ s in l, 0 < min s t := hlo.eventually (lt_mem_nhds ht)
  -- lower the absorption from `max s t` to `min s t` on the set `S`
  have key : ∀ S : Finset V, Tendsto (fun s => (Psi A b lam f (fun _ => max s t)
      - Psi A b lam f (fun x => if x ∈ S then min s t else max s t)) / (max s t - min s t)) l
      (𝓝 (∑ x ∈ S, ∫ X, drop A (zz b lam (fun _ => t) X) (fun _ => t) f x 0 ∂cauV V)) := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp [tendsto_const_nhds]
    | insert e S he ih =>
      rw [Finset.sum_insert he, add_comm]
      have hlim := tendsto_rate hA b lam f ht (l := l) (τ := fun s x => if x ∈ S then min s t else max s t)
        (fun x => by by_cases h : x ∈ S <;> simp only [h, ite_true, ite_false] <;> assumption) hgap e
      refine (ih.add hlim).congr' ?_
      filter_upwards [hmem, hpos] with s hs hp
      have hlt : min s t < max s t := min_lt_max.2 hs.2
      have hmax : max s t ≤ lam := max_le hs.1 hl
      have h1 := Psi_step hA b f (lam := lam) (τ := fun x => if x ∈ S then min s t else max s t)
        (fun x => by split_ifs <;> linarith) (fun x => by split_ifs <;> linarith) e
        (c := max s t - min s t) (by linarith) (by simp only [he, ite_false]; linarith)
      have h2 : (fun x => if x ∈ S then min s t else max s t) - Pi.single e (max s t - min s t)
          = fun x => if x ∈ insert e S then min s t else max s t := by
        ext x
        by_cases hx : x = e
        · subst hx; simp [he]
        · simp [hx]
      rw [h2] at h1
      have h3 : max s t - min s t ≠ 0 := by linarith
      rw [div_add' _ _ _ h3, div_left_inj' h3]
      linear_combination -h1
  have h := key Finset.univ
  refine h.congr' ?_
  filter_upwards [hmem] with s hs
  simp only [Finset.mem_univ, ite_true, ← Phi_eq]
  rw [slope_def_field]
  rcases lt_or_gt_of_ne hs.2 with h1 | h1
  · rw [max_eq_right h1.le, min_eq_left h1.le, ← neg_sub (Phi A b lam f s), ← neg_sub s t, neg_div_neg_eq]
  · rw [max_eq_left h1.le, min_eq_right h1.le]

/-- **Flow equation** in the interior. -/
theorem hasDerivAt_Phi (hl : t < lam) : HasDerivAt (Phi A b lam f) (Rate A b lam f t) t :=
  (hasDerivWithinAt_Phi hA b f ht hl.le).hasDerivAt (Iic_mem_nhds hl)

/-- The rate is continuous at every positive absorption. -/
theorem continuousAt_Rate : ContinuousAt (Rate A b lam f) t := by
  have h1 : Tendsto (fun s => ∑ x, ∫ X, drop A (zz b lam (fun _ => s) X) (fun _ => s) f x 0 ∂cauV V) (𝓝 t)
      (𝓝 (∑ x, ∫ X, drop A (zz b lam (fun _ => t) X) (fun _ => t) f x 0 ∂cauV V)) :=
    tendsto_finsetSum _ fun x _ => tendsto_rate hA b lam f ht (τ := fun s _ => s) (fun _ => tendsto_id)
      (c := fun _ => 0) tendsto_const_nhds x
  rw [ContinuousAt, Rate_eq hA b f ht]
  refine h1.congr' ?_
  filter_upwards [lt_mem_nhds ht] with s hs using (Rate_eq hA b f hs).symm

omit ht

theorem continuousOn_Rate (lam : ℝ) : ContinuousOn (Rate A b lam f) (Set.Ioi 0) := fun _ hs =>
  (continuousAt_Rate hA b f hs).continuousWithinAt

/-- **Monotonicity** of the mean energy in the absorption. -/
theorem Phi_mono (lam : ℝ) : MonotoneOn (Phi A b lam f) (Set.Ioc 0 lam) := by
  refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ioc 0 lam) (f' := Rate A b lam f)
    (fun s hs => ((hasDerivWithinAt_Phi hA b f hs.1 hs.2).continuousWithinAt).mono fun _ h => h.2) (fun s hs => ?_)
    (fun s hs => ?_)
  · rw [interior_Ioc] at hs ⊢
    exact (hasDerivAt_Phi hA b f hs.1 hs.2).hasDerivWithinAt
  · rw [interior_Ioc] at hs
    exact Rate_nonneg hA b f hs.1

/-- At `t = lam` there is no noise. -/
lemma Phi_self (lam : ℝ) : Phi A b lam f lam = Q lam (G A b lam lam 0) f := by
  have : ∀ X, G A b lam lam X = G A b lam lam 0 := fun X => by simp [G]
  simp [Phi, this]

include ht

/-- **Exact defect** from the noise-free energy at absorption `lam`. -/
theorem Phi_defect (hl : t ≤ lam) :
    Q lam (G A b lam lam 0) f - Phi A b lam f t = ∫ s in t..lam, Rate A b lam f s := by
  rw [← Phi_self hA b f lam]
  refine (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hl (fun s hs => ?_) (fun s hs => ?_) ?_).symm
  · exact ((hasDerivWithinAt_Phi hA b f (ht.trans_le hs.1) hs.2).continuousWithinAt).mono fun _ h => h.2
  · exact hasDerivAt_Phi hA b f (ht.trans hs.1) hs.2
  · refine ContinuousOn.intervalIntegrable ((continuousOn_Rate hA b f lam).mono fun s hs => ?_)
    rw [Set.uIcc_of_le hl] at hs
    exact ht.trans_le hs.1

/-- **Drude bound on a finite graph**: the noise-free energy at absorption `lam` is an upper bound. -/
theorem Phi_le_free (hl : t ≤ lam) : Phi A b lam f t ≤ Q lam (G A b lam lam 0) f := by
  rw [← Phi_self hA b f lam]
  exact Phi_mono hA b f lam ⟨ht, hl⟩ ⟨ht.trans_le hl, le_rfl⟩ hl

end

end Anderson3D.CauchyFlow
