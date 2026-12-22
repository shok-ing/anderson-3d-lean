import Anderson3D.DiffuIns2

set_option linter.unusedSectionVars false

/-!
# Diffusion, analytic part: averages of local fields

`exists_lim`: the torus average of a local field converges in first mean to a deterministic measurable function of the
energy. Only the convergence of the empirical laws is used.
-/

namespace Anderson3D.Diffu

open MeasureTheory Set Filter Topology ProbabilityTheory Anderson3D AndersonTools Anderson3D.Operator TrialUpdates
open scoped BigOperators ComplexConjugate Matrix ENNReal

noncomputable section

namespace RunData

variable {σ u v : ℝ} {R : RunData σ u v} {c C θ : ℝ} {e δ : ℕ → ℝ}

/-- Real case. -/
lemma lim_real (hB : R.Basic) (hP : R.Prefix δ) {f : ∀ n, R.Ω → ℝ → Torus3D (R.L n) → ℝ} {g : ℕ → ℝ → C(R.Env, ℝ)} {B : ℝ}
    (hm : ∀ s, Measurable fun q : ℝ × R.Env => g s q.1 q.2) (hg : ∀ s E y, |g s E y| ≤ B)
    (h : R.Van fun s n ω E => avg (R.L n) fun x => |f n ω E x - g s E (R.X n ω E x)|) :
    ∃ Y : ℝ → ℝ, Measurable Y ∧ (∀ E, |Y E| ≤ B) ∧ R.Neg0 fun n ω E => |avg (R.L n) (f n ω E) - Y E| := by
  have := hP.markov
  have hB0 : ∀ s E, |∫ y, g s E y ∂(R.law E)| ≤ B := fun s E => by
    have h1 := norm_integral_le_of_norm_le_const (μ := R.law E) (f := fun y => g s E y) (C := B) (Eventually.of_forall fun y => hg s E y)
    simpa using h1
  have hym : ∀ s, Measurable fun E => ∫ y, g s E y ∂(R.law E) := fun s =>
    ((hm s).stronglyMeasurable.integral_kernel_prod_right' (κ := R.law)).measurable
  have hd : ∀ s, R.Neg0 fun n ω E => |avg (R.L n) (fun x => g s E (R.X n ω E x)) - ∫ y, g s E y ∂(R.law E)| := fun s ε hε => by
    have hℓ := R.ℓ_nonneg
    have key := mean_of_ultra hB hP (h := fun n z => |avg (R.L n) (fun x => g s z.2 (R.X n z.1 z.2 x)) - ∫ y, g s z.2 y ∂(R.law z.2)|)
      (fun n => ((avg_meas fun x => (hm s).comp (measurable_snd.prodMk (hB.X_meas n x))).sub ((hym s).comp measurable_snd)).abs)
      (B := 2 * B) (a := ε / (2 * (R.ℓ + 1))) (by positivity) (fun n z _ => (abs_sub _ _).trans (by
        have := hB0 s z.2
        have h2 : |avg (R.L n) fun x => g s z.2 (R.X n z.1 z.2 x)| ≤ B := (abs_avg_le _).trans (avg_le_of fun x => hg s _ _)
        linarith))
      (fun z _ 𝒰 _ _ hX => by
        have h3 := ((hX.emp (g s z.2)).sub_const (∫ y, g s z.2 y ∂(R.law z.2))).abs
        rw [sub_self, abs_zero] at h3
        exact (h3.eventually (gt_mem_nhds (show 0 < ε / (2 * (R.ℓ + 1)) by positivity))).mono fun n hn => hn.le) (ε := ε / 2) (by positivity)
    filter_upwards [key] with n hn
    refine hn.mono (fun _ _ => le_rfl) ?_
    have : ε / (2 * (R.ℓ + 1)) * R.ℓ ≤ ε / 2 := by
      rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) two_pos]; nlinarith
    linarith
  obtain ⟨Y, h1, h2, h3, -⟩ := exists_det hB (y := fun s E => ∫ y, g s E y ∂(R.law E)) hym hB0 (r := fun n ω E => avg (R.L n) (f n ω E))
    ((h.add (Van.of_neg0 hd)).mono (Eventually.of_forall fun s => Eventually.of_forall fun n z _ => by
      refine (abs_sub_le _ (avg (R.L n) fun x => g s z.2 (R.X n z.1 z.2 x)) _).trans (add_le_add ?_ le_rfl)
      have e : avg (R.L n) (f n z.1 z.2) - avg (R.L n) (fun x => g s z.2 (R.X n z.1 z.2 x)) = avg (R.L n) fun x => f n z.1 z.2 x - g s z.2 (R.X n z.1 z.2 x) := by
        simp only [avg, Finset.sum_sub_distrib, mul_sub]
      rw [e]; exact abs_avg_le _))
  exact ⟨Y, h1, h2, h3⟩

/-- **The average of a local field has a deterministic limit.** -/
theorem exists_lim (hB : R.Basic) (hP : R.Prefix δ) {β : ∀ n, R.Ω → ℝ → Torus3D (R.L n) → ℂ} (hβ : R.Loc β) :
    ∃ (Y : ℝ → ℂ) (B : ℝ), Measurable Y ∧ (∀ E, ‖Y E‖ ≤ B) ∧ R.Neg0 fun n ω E => ‖cavg (R.L n) (β n ω E) - Y E‖ := by
  obtain ⟨B, h0, -, b, hm, hb, h4⟩ := hβ
  obtain ⟨Y1, a1, a2, a3⟩ := lim_real hB hP (f := fun n ω E x => (β n ω E x).re) (g := fun s E => ⟨fun y => (b s E y).re, by fun_prop⟩) (B := B)
    (fun s => Complex.measurable_re.comp (hm s)) (fun s E y => (Complex.abs_re_le_norm _).trans (hb s E y))
    (h4.mono (Eventually.of_forall fun s => Eventually.of_forall fun n z _ => by
      refine le_trans (avg_mono fun x => ?_) (avg_le_nrm _)
      change |(β n z.1 z.2 x).re - (b s z.2 (R.X n z.1 z.2 x)).re| ≤ _
      rw [← Complex.sub_re]; exact Complex.abs_re_le_norm _))
  obtain ⟨Y2, b1, b2, b3⟩ := lim_real hB hP (f := fun n ω E x => (β n ω E x).im) (g := fun s E => ⟨fun y => (b s E y).im, by fun_prop⟩) (B := B)
    (fun s => Complex.measurable_im.comp (hm s)) (fun s E y => (Complex.abs_im_le_norm _).trans (hb s E y))
    (h4.mono (Eventually.of_forall fun s => Eventually.of_forall fun n z _ => by
      refine le_trans (avg_mono fun x => ?_) (avg_le_nrm _)
      change |(β n z.1 z.2 x).im - (b s z.2 (R.X n z.1 z.2 x)).im| ≤ _
      rw [← Complex.sub_im]; exact Complex.abs_im_le_norm _))
  refine ⟨fun E => (Y1 E : ℂ) + (Y2 E : ℂ) * Complex.I, B + B, (Complex.measurable_ofReal.comp a1).add ((Complex.measurable_ofReal.comp b1).mul_const _),
    fun E => (norm_add_le _ _).trans (add_le_add (by rw [Complex.norm_real]; exact a2 E) (by rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real]; exact b2 E)),
    (a3.add b3).mono' (Eventually.of_forall fun n z _ => ?_)⟩
  refine (Complex.norm_le_abs_re_add_abs_im _).trans (le_of_eq ?_)
  have e1 : ∀ f : Torus3D (R.L n) → ℂ, (cavg (R.L n) f).re = avg (R.L n) fun x => (f x).re := fun f => by
    rw [cavg, Complex.re_ofReal_mul, Complex.re_sum]; rfl
  have e2 : ∀ f : Torus3D (R.L n) → ℂ, (cavg (R.L n) f).im = avg (R.L n) fun x => (f x).im := fun f => by
    rw [cavg, Complex.im_ofReal_mul, Complex.im_sum]; rfl
  simp [e1, e2]

/-- Deterministic value of the average of a local field. -/
theorem exists_im (h : R.Ctx c C θ e δ) (hr : R.Rows e) {U V : R.MatF} (hU : R.LocMat U) (hU' : R.ActC U) (hV : R.LocMat V) (hV' : R.ActC V) :
    ∃ (Y : ℝ → ℂ) (B : ℝ), Measurable Y ∧ (∀ E, ‖Y E‖ ≤ B) ∧
      R.Neg0 fun n ω E => ‖cavg (R.L n) (fun x => (U n ω E * R.Gf n ω E * (V n ω E)ᴴ) x x) - Y E‖ :=
  exists_lim h.bs h.pr (Loc.quad h hr hU hU' hV hV')

end RunData

end

end Anderson3D.Diffu
