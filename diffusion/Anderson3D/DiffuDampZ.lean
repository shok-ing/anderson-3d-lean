import Anderson3D.DiffuDampFin

/-!
# Removal of the damping: choice of the shift

`kinf E = inf_l 1 / Ms l E`, the inverse of the limit mass, and `zz E = kinf E · w0 E`. Then `Im zz = kinf · μ`, positive at
almost every energy by `fin_mass`, and the insertions of `zz A_lᵀ A_l - W` vanish as `l → ∞` (`ins_van`).
-/

set_option linter.unusedSectionVars false

namespace Anderson3D.Diffu

open MeasureTheory Set Filter Topology ProbabilityTheory Anderson3D AndersonTools Anderson3D.Operator TrialUpdates
open Anderson3D.TraceBridge AndersonTools.Traces
open scoped BigOperators ComplexConjugate Matrix ENNReal

noncomputable section

/-- Inverse of the limit mass. -/
def kinf (Ms : ℕ → ℝ → ℝ) (E : ℝ) : ℝ := ⨅ l, (Ms l E)⁻¹

/-- The shift that replaces the damping. -/
def zz (Ms : ℕ → ℝ → ℝ) (w0 : ℝ → ℂ) (E : ℝ) : ℂ := (kinf Ms E : ℂ) * w0 E

namespace RunData

variable {σ u v : ℝ} {R : RunData σ u v} {c C θ : ℝ} {e δ pr : ℕ → ℝ} {A Lm : ℕ → R.MatF} {K : ℕ → ℝ}
  {μ : ℝ → ℝ} {Ms : ℕ → ℝ → ℝ} {w0 : ℝ → ℂ} {m M' : ℝ}

section

variable (hC : 0 < C) (hm0 : 0 < m) (hm : ∀ E, m ≤ μ E ∧ μ E ≤ M') (L : R.DLim c C μ A Ms w0)
include hC hm0 hm L

lemma Ms_ge (l : ℕ) (E : ℝ) : m / C ≤ Ms l E := (div_le_div_of_nonneg_right (hm E).1 hC.le).trans (L.Ms_low l E)

lemma Ms_pos (l : ℕ) (E : ℝ) : 0 < Ms l E := (div_pos hm0 hC).trans_le (Ms_ge hC hm0 hm L l E)

lemma kinf_nn (E : ℝ) : 0 ≤ kinf Ms E := le_ciInf fun l => (inv_pos.2 (Ms_pos hC hm0 hm L l E)).le

lemma kinf_le (l : ℕ) (E : ℝ) : kinf Ms E ≤ (Ms l E)⁻¹ :=
  ciInf_le ⟨0, by rintro _ ⟨l, rfl⟩; exact (inv_pos.2 (Ms_pos hC hm0 hm L l E)).le⟩ l

lemma kinf_bdd (E : ℝ) : kinf Ms E ≤ C / m := by
  refine (kinf_le hC hm0 hm L 0 E).trans ?_
  rw [← inv_div]; exact inv_anti₀ (div_pos hm0 hC) (Ms_ge hC hm0 hm L 0 E)

lemma kinf_Ms (l : ℕ) (E : ℝ) : 0 ≤ kinf Ms E * Ms l E ∧ kinf Ms E * Ms l E ≤ 1 := by
  have h1 := Ms_pos hC hm0 hm L l E
  refine ⟨mul_nonneg (kinf_nn hC hm0 hm L E) h1.le, ?_⟩
  have := mul_le_mul_of_nonneg_right (kinf_le hC hm0 hm L l E) h1.le
  rwa [inv_mul_cancel₀ h1.ne'] at this

lemma kinf_pos {E B : ℝ} (hB : ∀ l, Ms l E ≤ B) : 0 < kinf Ms E :=
  (inv_pos.2 ((Ms_pos hC hm0 hm L 0 E).trans_le (hB 0))).trans_le (le_ciInf fun l => inv_anti₀ (Ms_pos hC hm0 hm L l E) (hB l))

lemma kinf_lim {E B : ℝ} (hB : ∀ l, Ms l E ≤ B) : Tendsto (fun l => kinf Ms E * Ms l E) atTop (𝓝 1) := by
  have h1 : Antitone fun l => (Ms l E)⁻¹ := antitone_nat_of_succ_le fun l => inv_anti₀ (Ms_pos hC hm0 hm L l E) (L.Ms_mono l E)
  have h2 : Tendsto (fun l => (Ms l E)⁻¹) atTop (𝓝 (kinf Ms E)) :=
    tendsto_atTop_ciInf h1 ⟨0, by rintro _ ⟨l, rfl⟩; exact (inv_pos.2 (Ms_pos hC hm0 hm L l E)).le⟩
  have h3 := kinf_pos hC hm0 hm L hB
  have h4 := (h2.inv₀ h3.ne').const_mul (kinf Ms E)
  rw [mul_inv_cancel₀ h3.ne'] at h4
  simpa only [inv_inv] using h4

lemma zz_im (E : ℝ) : (zz Ms w0 E).im = kinf Ms E * μ E := by rw [zz, Complex.im_ofReal_mul, L.w0_im]

lemma zz_bdd {B : ℝ} (hB : ∀ E, ‖w0 E‖ ≤ B) (E : ℝ) : ‖zz Ms w0 E‖ ≤ C / m * B := by
  rw [zz, norm_mul, Complex.norm_real, Real.norm_of_nonneg (kinf_nn hC hm0 hm L E)]
  exact mul_le_mul (kinf_bdd hC hm0 hm L E) (hB E) (norm_nonneg _) (div_pos hC hm0).le

end

lemma kinf_meas (L : R.DLim c C μ A Ms w0) : Measurable (kinf Ms) := Measurable.iInf fun l => (L.Ms_meas l).inv

lemma zz_meas (L : R.DLim c C μ A Ms w0) : Measurable (zz Ms w0) := (Complex.measurable_ofReal.comp (kinf_meas L)).mul L.w0_meas

/-- **The insertions of `z A_lᵀ A_l - W` vanish.** -/
theorem ins_van (h : R.Ctx c C θ e δ) (hE : R.Endpoint C pr) (P : R.PathF A Lm K) (hμ : Measurable μ) (hm0 : 0 < m)
    (hm : ∀ E, m ≤ μ E ∧ μ E ≤ M') (L : R.DLim c C μ A Ms w0) :
    R.Van fun l n ω E => R.hsT n (R.Bb n ω E * (zz Ms w0 E • ((A l n ω E)ᵀ * A l n ω E) - R.Wd n ω E) * R.Bb n ω E) := by
  have hc := h.c0
  have hC := h.C0
  obtain ⟨B, hB⟩ := L.w0_bdd
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  obtain ⟨g, hg⟩ : ∃ g : ℕ → ℝ → ℝ, ∀ l E, g l E = ‖zz Ms w0 E * Ms l E - w0 E‖ ^ 2 / (c ^ 2 * μ E) := ⟨_, fun _ _ => rfl⟩
  have gm : ∀ l, Measurable (g l) := fun l => by
    rw [funext (hg l)]
    exact ((((zz_meas L).mul (Complex.measurable_ofReal.comp (L.Ms_meas l))).sub L.w0_meas).norm.pow_const 2).div (hμ.const_mul _)
  have hμ0 : ∀ E, 0 < μ E := fun E => hm0.trans_le (hm E).1
  have g0 : ∀ l E, 0 ≤ g l E := fun l E => by rw [hg]; have := hμ0 E; positivity
  have e1 : ∀ l E, ‖zz Ms w0 E * Ms l E - w0 E‖ = |kinf Ms E * Ms l E - 1| * ‖w0 E‖ := fun l E => by
    have : zz Ms w0 E * Ms l E - w0 E = ((kinf Ms E * Ms l E - 1 : ℝ) : ℂ) * w0 E := by rw [zz]; push_cast; ring
    rw [this, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have gb : ∀ l E, g l E ≤ B ^ 2 / (c ^ 2 * m) := fun l E => by
    rw [hg, e1]
    have h1 : |kinf Ms E * Ms l E - 1| ≤ 1 := by
      obtain ⟨a, b⟩ := kinf_Ms hC hm0 hm L l E
      rw [abs_le]; constructor <;> linarith
    have h2 : |kinf Ms E * Ms l E - 1| * ‖w0 E‖ ≤ B := by
      have := mul_le_mul h1 (hB E) (norm_nonneg _) zero_le_one
      rwa [one_mul] at this
    exact div_le_div₀ (sq_nonneg B) (pow_le_pow_left₀ (by positivity) h2 2) (by positivity) (mul_le_mul_of_nonneg_left (hm E).1 (sq_nonneg c))
  have hlim : Tendsto (fun l => ∫⁻ E in Ioo u v, ENNReal.ofReal (g l E)) atTop (𝓝 (∫⁻ _E in Ioo u v, 0)) := by
    refine tendsto_lintegral_of_dominated_convergence (fun _ => ENNReal.ofReal (B ^ 2 / (c ^ 2 * m))) (fun l => (gm l).ennreal_ofReal)
      (fun l => Eventually.of_forall fun E => ENNReal.ofReal_le_ofReal (gb l E)) ?_ ?_
    · rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioo]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
    · filter_upwards [fin_mass h hE P hμ hm0 hm L] with E ⟨b, hb⟩
      have h1 := (((kinf_lim hC hm0 hm L hb).sub_const 1).abs.mul_const ‖w0 E‖).pow 2 |>.div_const (c ^ 2 * μ E)
      rw [sub_self, abs_zero, zero_mul, zero_pow two_ne_zero, zero_div] at h1
      have h2 := ENNReal.tendsto_ofReal h1
      rw [ENNReal.ofReal_zero] at h2
      refine h2.congr fun l => ?_
      rw [hg, e1]
  rw [lintegral_zero] at hlim
  have hV : R.Van fun l _ _ E => g l E := fun ε hε => by
    filter_upwards [hlim.eventually (ge_mem_nhds (ENNReal.ofReal_pos.2 hε))] with l hl
    exact Eventually.of_forall fun n => meanLe_det h.bs n (gm l) (g0 l) hl
  have hW : R.Van fun l n ω E => max (R.hsT n (R.Bb n ω E * (zz Ms w0 E • ((A l n ω E)ᵀ * A l n ω E) - R.Wd n ω E) * R.Bb n ω E) -
      ‖zz Ms w0 E * Ms l E - w0 E‖ ^ 2 / (c ^ 2 * μ E)) 0 := fun ε hε =>
    Eventually.of_forall fun l => L.insW l (zz Ms w0) (zz_meas L) ⟨_, zz_bdd hC hm0 hm L hB⟩ ε hε
  refine (hW.add hV).mono (Eventually.of_forall fun l => Eventually.of_forall fun n z _ => ?_)
  simp only [hg]
  exact sub_le_iff_le_add.1 (le_max_left _ _)

/-- **(27) for the final shift.** -/
theorem zz_small (h : R.Ctx c C θ e δ) (hE : R.Endpoint C pr) (P : R.PathF A Lm K) (hμ : Measurable μ) (hm0 : 0 < m)
    (hm : ∀ E, m ≤ μ E ∧ μ E ≤ M') (L : R.DLim c C μ A Ms w0) {ε : ℝ} (hε : 0 < ε) :
    R.Neg0 fun n ω E => R.rkT ε n (R.PD n ω E * Bn n ω E * (zz Ms w0 E • 1 - R.Wd n ω E) * Bn n ω E) := by
  obtain ⟨B, hB⟩ := L.w0_bdd
  exact ins_small h hE P (zz_bdd h.C0 hm0 hm L hB) (ins_van h hE P hμ hm0 hm L) hε

end RunData

end

end Anderson3D.Diffu
