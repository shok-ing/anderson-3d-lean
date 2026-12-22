import Anderson3D.MomTimeFc

/-!
# Commutator balls for `e^{i τ H}`

* `ball1`: `‖[X, e^{iτH}]‖ ≤ |τ| ‖[X, H]‖`.
* `ball2`: `‖[X, [X, e^{iτH}]]‖ ≤ τ² ‖[X, H]‖² + |τ| ‖[X, [X, H]]‖`.

Both by the Duhamel formula `[X, e^{iτH}] = ∫₀^τ e^{i(τ-s)H} [X, iH] e^{isH} ds` (entrywise).
-/

set_option linter.unusedSectionVars false

namespace Anderson3D.MomTime

open Finset Matrix MeasureTheory AndersonTools.Traces Anderson3D.Msd Anderson3D.Damp
open scoped BigOperators ComplexOrder

noncomputable section

variable {n : Type*} [Fintype n] [DecidableEq n]

/-! ### Entrywise calculus -/

lemma hasDerivAt_finsum {ι : Type*} (u : Finset ι) {A : ι → ℝ → ℂ} {A' : ι → ℂ} {s : ℝ}
    (h : ∀ i ∈ u, HasDerivAt (A i) (A' i) s) : HasDerivAt (fun t => ∑ i ∈ u, A i t) (∑ i ∈ u, A' i) s := by
  have h' := HasDerivAt.sum h
  rwa [Finset.sum_fn] at h'

lemma hasDerivAt_mul_entry {P Q : ℝ → Matrix n n ℂ} {P' Q' : Matrix n n ℂ} {s : ℝ}
    (hP : ∀ a b, HasDerivAt (fun t => P t a b) (P' a b) s)
    (hQ : ∀ a b, HasDerivAt (fun t => Q t a b) (Q' a b) s) (a b : n) :
    HasDerivAt (fun t => (P t * Q t) a b) ((P' * Q s + P s * Q') a b) s := by
  have e1 : (fun t => (P t * Q t) a b) = fun t => ∑ k, P t a k * Q t k b := funext fun _ => Matrix.mul_apply
  rw [e1, Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply, ← Finset.sum_add_distrib]
  exact hasDerivAt_finsum _ fun k _ => (hP a k).mul (hQ k b)

lemma continuous_mul_entry {P Q : ℝ → Matrix n n ℂ} (hP : ∀ a b, Continuous fun t => P t a b)
    (hQ : ∀ a b, Continuous fun t => Q t a b) (a b : n) : Continuous fun t => (P t * Q t) a b := by
  simp only [Matrix.mul_apply]
  exact continuous_finsetSum _ fun k _ => (hP a k).mul (hQ k b)

lemma cm_apply (X : n → ℝ) (Z : Matrix n n ℂ) (a b : n) : cm X Z a b = ((X a - X b : ℝ) : ℂ) * Z a b := rfl

lemma cm_neg (X : n → ℝ) (A : Matrix n n ℂ) : cm X (-A) = -cm X A := by
  funext a b
  simp only [cm, Matrix.neg_apply, mul_neg]

lemma cm_smul (X : n → ℝ) (c : ℂ) (A : Matrix n n ℂ) : cm X (c • A) = c • cm X A := by
  funext a b
  simp only [cm, Matrix.smul_apply, smul_eq_mul]
  ring

/-- Operator norm of an entrywise integral over `[0, τ]`. -/
lemma opNormLe_interval {τ β : ℝ} (hτ : 0 ≤ τ) {A : Matrix n n ℂ} {B : ℝ → Matrix n n ℂ}
    (hA : ∀ a b, A a b = ∫ s in (0 : ℝ)..τ, B s a b) (hB : ∀ s, 0 ≤ s → s ≤ τ → OpNormLe (B s) β)
    (hBc : ∀ a b, Continuous fun s => B s a b) : OpNormLe A (τ * β) := by
  have hg : ∀ s, ‖(Set.Ioc (0 : ℝ) τ).indicator (fun _ => (1 : ℂ)) s‖ * β =
      (Set.Ioc (0 : ℝ) τ).indicator (fun _ => β) s := fun s => by
    by_cases hs : s ∈ Set.Ioc (0 : ℝ) τ
    · rw [Set.indicator_of_mem hs, Set.indicator_of_mem hs, norm_one, one_mul]
    · rw [Set.indicator_of_notMem hs, Set.indicator_of_notMem hs, norm_zero, zero_mul]
  have hgB : ∀ a b s, (Set.Ioc (0 : ℝ) τ).indicator (fun _ => (1 : ℂ)) s * B (max 0 (min s τ)) a b =
      (Set.Ioc (0 : ℝ) τ).indicator (fun s => B s a b) s := fun a b s => by
    by_cases hs : s ∈ Set.Ioc (0 : ℝ) τ
    · rw [Set.indicator_of_mem hs, Set.indicator_of_mem hs, one_mul, min_eq_left hs.2, max_eq_right hs.1.le]
    · rw [Set.indicator_of_notMem hs, Set.indicator_of_notMem hs, zero_mul]
  have hfin : volume (Set.Ioc (0 : ℝ) τ) ≠ ⊤ := by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top
  have hint : Integrable fun s => ‖(Set.Ioc (0 : ℝ) τ).indicator (fun _ => (1 : ℂ)) s‖ * β := by
    simp only [hg]
    exact (integrable_indicator_iff measurableSet_Ioc).2 (integrableOn_const hfin)
  have key := opNormLe_integral (A := A) (B := fun s => B (max 0 (min s τ)))
    (g := (Set.Ioc (0 : ℝ) τ).indicator fun _ => (1 : ℂ)) (β := fun _ => β)
    (fun a b => by
      rw [hA, intervalIntegral.integral_of_le hτ, ← integral_indicator measurableSet_Ioc]
      refine integral_congr_ae (Filter.Eventually.of_forall fun s => ?_)
      exact (hgB a b s).symm)
    (fun s => hB _ (le_max_left _ _) (max_le hτ (min_le_right _ _)))
    ((measurable_const.indicator measurableSet_Ioc).aestronglyMeasurable)
    (fun a b => (hBc a b).comp (continuous_const.max (continuous_id.min continuous_const))) hint
  have hval : ∫ s, ‖(Set.Ioc (0 : ℝ) τ).indicator (fun _ => (1 : ℂ)) s‖ * β = τ * β := by
    simp only [hg]
    rw [integral_indicator measurableSet_Ioc, ← intervalIntegral.integral_of_le hτ,
      intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  rwa [hval] at key

/-! ### The time evolution -/

variable {H : Matrix n n ℂ} (hH : H.IsHermitian)

lemma ev_H_comm (s : ℝ) : H * ev hH s = ev hH s * H := by
  have h1 := fn_mul hH (fun x => (x : ℂ)) (fun x => Complex.exp (Complex.I * ((s * x : ℝ) : ℂ)))
  have h2 := fn_mul hH (fun x => Complex.exp (Complex.I * ((s * x : ℝ) : ℂ))) (fun x => (x : ℂ))
  rw [fn_id] at h1 h2
  rw [ev, h1, h2]
  congr 1
  funext x
  ring

lemma ev_adj (τ : ℝ) : (ev hH τ)ᴴ = ev hH (-τ) := by
  rw [ev, ev, fn_adj]
  congr 1
  funext x
  simp only [Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal]
  congr 1
  push_cast
  ring

lemma hasDerivAt_ev_gen {φ : ℝ → ℝ} {φ' s : ℝ} (hφ : HasDerivAt φ φ' s) (a b : n) :
    HasDerivAt (fun t => ev hH (φ t) a b) ((((φ' : ℂ) * Complex.I) • (H * ev hH (φ s))) a b) s := by
  have h1 := fn_mul hH (fun x => (x : ℂ)) (fun x => Complex.exp (Complex.I * ((φ s * x : ℝ) : ℂ)))
  have h2 := fn_smul hH ((φ' : ℂ) * Complex.I)
    (fun x => (x : ℂ) * Complex.exp (Complex.I * ((φ s * x : ℝ) : ℂ)))
  rw [fn_id] at h1
  rw [ev, h1, ← h2]
  simp only [ev, fn_apply]
  refine hasDerivAt_finsum _ fun k _ => ?_
  have h0 : HasDerivAt (fun t : ℝ => Complex.I * ((φ t * hH.eigenvalues k : ℝ) : ℂ))
      (Complex.I * ((φ' * hH.eigenvalues k : ℝ) : ℂ)) s :=
    (hφ.mul_const (hH.eigenvalues k)).ofReal_comp.const_mul Complex.I
  refine ((h0.cexp.const_mul (Um hH a k)).mul_const (star (Um hH b k))).congr_deriv ?_
  push_cast
  ring

lemma hasDerivAt_ev (s : ℝ) (a b : n) :
    HasDerivAt (fun t => ev hH t a b) ((Complex.I • (H * ev hH s)) a b) s := by
  refine (hasDerivAt_ev_gen hH (hasDerivAt_id' s) a b).congr_deriv ?_
  rw [Complex.ofReal_one, one_mul]

lemma hasDerivAt_ev_sub (τ s : ℝ) (a b : n) :
    HasDerivAt (fun t => ev hH (τ - t) a b) ((-(Complex.I • (H * ev hH (τ - s)))) a b) s := by
  refine (hasDerivAt_ev_gen hH ((hasDerivAt_id' s).const_sub τ) a b).congr_deriv ?_
  rw [Complex.ofReal_neg, Complex.ofReal_one, neg_one_mul, neg_smul]

lemma continuous_duh (τ : ℝ) (K : Matrix n n ℂ) (a b : n) :
    Continuous fun s => (Complex.I • (ev hH (τ - s) * K * ev hH s)) a b := by
  simp only [Matrix.smul_apply, smul_eq_mul]
  have hE1 : ∀ i j, Continuous fun t => ev hH (τ - t) i j := fun i j =>
    (continuous_ev_entry hH i j).comp (continuous_sub_left τ)
  have hP := continuous_mul_entry (P := fun t => ev hH (τ - t)) (Q := fun _ => K) hE1
    (fun _ _ => continuous_const)
  have h3 := continuous_mul_entry (P := fun t => ev hH (τ - t) * K) (Q := fun t => ev hH t) hP
    (continuous_ev_entry hH) a b
  exact Continuous.mul continuous_const h3

variable (X : n → ℝ)

/-- **Duhamel formula**, entrywise: `[X, e^{iτH}] = ∫₀^τ e^{i(τ-s)H} (i [X, H]) e^{isH} ds`. -/
lemma duhamel (τ : ℝ) (a b : n) :
    cm X (ev hH τ) a b = ∫ s in (0 : ℝ)..τ, (Complex.I • (ev hH (τ - s) * cm X H * ev hH s)) a b := by
  have hderiv : ∀ s, HasDerivAt (fun t => (ev hH (τ - t) * diagonal (fun i => (X i : ℂ)) * ev hH t) a b)
      ((Complex.I • (ev hH (τ - s) * cm X H * ev hH s)) a b) s := by
    intro s
    have h1 : ∀ i j, HasDerivAt (fun t => (ev hH (τ - t) * diagonal (fun i => (X i : ℂ))) i j)
        ((-(Complex.I • (H * ev hH (τ - s))) * diagonal (fun i => (X i : ℂ)) + ev hH (τ - s) * 0 :
          Matrix n n ℂ) i j) s :=
      hasDerivAt_mul_entry (fun i j => hasDerivAt_ev_sub hH τ s i j)
        (fun i j => hasDerivAt_const s (diagonal (fun i => (X i : ℂ)) i j))
    have h2 := hasDerivAt_mul_entry h1 (fun i j => hasDerivAt_ev hH s i j) a b
    refine h2.congr_deriv (congrArg (fun M : Matrix n n ℂ => M a b) ?_)
    rw [ev_H_comm hH (τ - s), cm_eq]
    simp only [neg_mul, smul_mul_assoc, mul_smul_comm, mul_sub, sub_mul, smul_sub, mul_assoc, mul_zero,
      add_zero]
    abel
  have hF := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hderiv s)
    ((continuous_duh hH τ (cm X H) a b).intervalIntegrable 0 τ)
  rw [hF]
  simp only [sub_self, sub_zero, ev_zero, one_mul, mul_one]
  rw [cm_eq, Matrix.sub_apply]

lemma ball1_nonneg {c₁ : ℝ} (h1 : OpNormLe (cm X H) c₁) {τ : ℝ} (hτ : 0 ≤ τ) :
    OpNormLe (cm X (ev hH τ)) (τ * c₁) := by
  refine opNormLe_interval hτ (fun a b => duhamel hH X τ a b) (fun s _ _ => ?_)
    (fun a b => continuous_duh hH τ (cm X H) a b)
  have h := opNormLe_smul Complex.I (opNormLe_mul (opNormLe_mul (opNormLe_ev hH (τ - s)) h1) (opNormLe_ev hH s))
  exact opNormLe_mono h (by simp)

theorem ball1 {c₁ : ℝ} (h1 : OpNormLe (cm X H) c₁) (τ : ℝ) : OpNormLe (cm X (ev hH τ)) (|τ| * c₁) := by
  rcases le_or_gt 0 τ with hτ | hτ
  · rw [abs_of_nonneg hτ]
    exact ball1_nonneg hH X h1 hτ
  · have e : cm X (ev hH τ) = -(cm X (ev hH (-τ)))ᴴ := by
      rw [cm_adj, ev_adj]
      simp only [neg_neg]
    rw [e, abs_of_neg hτ]
    exact opNormLe_neg (opNormLe_conjTranspose (ball1_nonneg hH X h1 (by linarith)))

lemma ball2_nonneg {c₁ c₂ : ℝ} (h1 : OpNormLe (cm X H) c₁) (h2 : OpNormLe (cm X (cm X H)) c₂) {τ : ℝ}
    (hτ : 0 ≤ τ) : OpNormLe (cm X (cm X (ev hH τ))) (τ * (τ * c₁ ^ 2 + c₂)) := by
  refine opNormLe_interval hτ (B := fun s => cm X (Complex.I • (ev hH (τ - s) * cm X H * ev hH s)))
    (fun a b => ?_) (fun s hs0 hs1 => ?_) (fun a b => ?_)
  · rw [cm_apply, duhamel hH X τ a b, ← intervalIntegral.integral_const_mul]
    rfl
  · rw [cm_smul, cm_mul, cm_mul]
    have h := opNormLe_smul Complex.I (opNormLe_add
      (opNormLe_mul (opNormLe_add (opNormLe_mul (ball1 hH X h1 (τ - s)) h1)
        (opNormLe_mul (opNormLe_ev hH (τ - s)) h2)) (opNormLe_ev hH s))
      (opNormLe_mul (opNormLe_mul (opNormLe_ev hH (τ - s)) h1) (ball1 hH X h1 s)))
    refine opNormLe_mono h (le_of_eq ?_)
    rw [Complex.norm_I, abs_of_nonneg (sub_nonneg.2 hs1), abs_of_nonneg hs0]
    ring
  · simp only [cm_apply]
    exact continuous_const.mul (continuous_duh hH τ (cm X H) a b)

theorem ball2 {c₁ c₂ : ℝ} (h1 : OpNormLe (cm X H) c₁) (h2 : OpNormLe (cm X (cm X H)) c₂) (τ : ℝ) :
    OpNormLe (cm X (cm X (ev hH τ))) (τ ^ 2 * c₁ ^ 2 + |τ| * c₂) := by
  rcases le_or_gt 0 τ with hτ | hτ
  · refine opNormLe_mono (ball2_nonneg hH X h1 h2 hτ) (le_of_eq ?_)
    rw [abs_of_nonneg hτ]
    ring
  · have e : cm X (cm X (ev hH τ)) = (cm X (cm X (ev hH (-τ))))ᴴ := by
      rw [cm_adj, cm_adj, cm_neg, ev_adj]
      simp only [neg_neg]
    rw [e]
    refine opNormLe_mono (opNormLe_conjTranspose (ball2_nonneg hH X h1 h2 (τ := -τ) (by linarith)))
      (le_of_eq ?_)
    rw [abs_of_neg hτ]
    ring

end

end Anderson3D.MomTime
