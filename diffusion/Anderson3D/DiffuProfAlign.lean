import Anderson3D.DiffuProfLim
import Anderson3D.DiffuIsoDef

/-!
# Diffusion, analytic part: from profiles along clocks with an energy dependent shift to Abel profiles

`ClockProf σ u v φ T z Sg` : for the clocks `T n` and the shift `E ↦ T n z(E)`, the normalized profile of the column is
`1 / (1 + k · Sg(E) k)`, in first mean on `{Im z ≥ γ}`, uniformly for frequencies near `√(T n) k`. The functions `z`,
`Sg` are measurable only.

`align` : then the profile holds at the spectral parameter `E + iη`, for every small `η`, with
`1 / (1 + Im z(E) ξ · Sg(E) ξ)`. The finitely many pieces on which `z` is nearly constant are translated.
-/

namespace Anderson3D.Diffu

open MeasureTheory Set Filter Topology Anderson3D Anderson3D.Operator Anderson3D.VectorSpectral ProbabilityTheory
open scoped InnerProductSpace ENNReal ComplexConjugate NNReal

noncomputable section

variable {σ u v : ℝ}

/-! ### Two nearby spectral parameters -/

/-- Normalized phase integral of a column. -/
def ap (σ : ℝ) (φ : Hilb3D) (p : Fin 3 → ℝ) (η : ℝ) (ω : Config3D) (E : ℝ) : ℂ := (η : ℂ) * resPhase σ ω φ p E η

lemma norm_ap_le (φ : Hilb3D) (p : Fin 3 → ℝ) {η : ℝ} (hη : 0 < η) (ω : Config3D) (E : ℝ) : ‖ap σ φ p η ω E‖ ≤ msc σ φ η ω E := by
  rw [ap, norm_mul, Complex.norm_real, Real.norm_of_nonneg hη.le, msc]
  exact mul_le_mul_of_nonneg_left (norm_resPhase_le ω φ p E η) hη.le

lemma cont_ap (φ : Hilb3D) (p : Fin 3 → ℝ) {η : ℝ} (hη : 0 < η) : Continuous fun q : Config3D × ℝ => ap σ φ p η q.1 q.2 :=
  continuous_const.mul ((cont_res2 φ hη).inner ((phase p).continuous.comp (cont_res2 φ hη)))

lemma res_sub (ω : Config3D) (φ : Hilb3D) {z w : ℂ} (hz : 0 < z.im) (hw : 0 < w.im) :
    ‖resolvent3D σ ω z φ - resolvent3D σ ω w φ‖ ≤ ‖z - w‖ * z.im⁻¹ * ‖resolvent3D σ ω w φ‖ := by
  set A := resolvent3D σ ω z
  set ψ := resolvent3D σ ω w φ
  have h1 : ham3D σ ω ψ - w • ψ = φ := congrArg (fun B : Op3D => B φ) (ham3D_sub_smul_mul_resolvent3D σ ω hw)
  have h2 : A (ham3D σ ω ψ - z • ψ) = ψ := congrArg (fun B : Op3D => B ψ) (resolvent3D_mul_ham3D_sub_smul σ ω hz)
  have h3 : A φ - ψ = (z - w) • A ψ := by
    have e : A φ - ψ = A φ - A (ham3D σ ω ψ - z • ψ) := by rw [h2]
    have e2 : φ - (ham3D σ ω ψ - z • ψ) = (z - w) • ψ := by
      nth_rw 1 [← h1]
      rw [sub_smul]; abel
    rw [e, ← map_sub, e2, map_smul]
  rw [h3, norm_smul, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right (norm_resolvent3D_le σ ω hz) (norm_nonneg _))

/-- Change of the spectral parameter by a small multiple of its height. -/
lemma param_change (φ : Hilb3D) (p : Fin 3 → ℝ) (ω : Config3D) {E E' a η c : ℝ} (hη : 0 < η) (hc0 : 0 ≤ c) (hc : c ≤ 1 / 2)
    (h : ‖((E' : ℂ) + a * Complex.I) - (E + η * Complex.I)‖ ≤ c * η) :
    0 < a ∧ ‖ap σ φ p a ω E' - ap σ φ p η ω E‖ ≤ 10 * c * msc σ φ η ω E ∧ |msc σ φ a ω E' - msc σ φ η ω E| ≤ 10 * c * msc σ φ η ω E := by
  have h1 : |a - η| ≤ c * η := by
    refine le_trans ?_ h
    have := Complex.abs_im_le_norm (((E' : ℂ) + a * Complex.I) - (E + η * Complex.I))
    simpa using this
  obtain ⟨h2, h3⟩ := abs_le.1 h1
  have hcη : c * η ≤ η / 2 := by nlinarith
  have ha : η / 2 ≤ a := by linarith
  have ha0 : 0 < a := by linarith
  set R := resolvent3D σ ω (E' + a * Complex.I) φ with hR
  set R0 := resolvent3D σ ω (E + η * Complex.I) φ with hR0
  have h4 : ‖R - R0‖ ≤ 2 * c * ‖R0‖ := by
    refine (res_sub (σ := σ) ω φ (im_pos' E' ha0) (im_pos' E hη)).trans ?_
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    rw [show ((E' : ℂ) + a * Complex.I).im = a by simp]
    calc _ ≤ c * η * a⁻¹ := mul_le_mul_of_nonneg_right h (by positivity)
      _ ≤ 2 * c := by rw [← div_eq_mul_inv, div_le_iff₀ ha0]; nlinarith
  have h5 : ‖R‖ ≤ (1 + 2 * c) * ‖R0‖ := by
    have := norm_le_norm_add_norm_sub' R R0
    linarith
  have hN := norm_nonneg R0
  have hN' := norm_nonneg R
  have h5' : ‖R‖ ≤ 2 * ‖R0‖ := h5.trans (by nlinarith)
  have hR2 : ‖R‖ ^ 2 ≤ 4 * ‖R0‖ ^ 2 := by nlinarith
  have hgen : ∀ U : Op3D, (∀ ψ, ‖U ψ‖ = ‖ψ‖) → ‖(a : ℂ) * ⟪R, U R⟫_ℂ - (η : ℂ) * ⟪R0, U R0⟫_ℂ‖ ≤ 10 * c * (η * ‖R0‖ ^ 2) := fun U hU => by
    have e : (a : ℂ) * ⟪R, U R⟫_ℂ - (η : ℂ) * ⟪R0, U R0⟫_ℂ = ((a - η : ℝ) : ℂ) * ⟪R, U R⟫_ℂ +
        (η : ℂ) * (⟪R - R0, U R⟫_ℂ + ⟪R0, U (R - R0)⟫_ℂ) := by
      rw [inner_sub_left, map_sub, inner_sub_right]; push_cast; ring
    rw [e]
    have i1 : ‖⟪R, U R⟫_ℂ‖ ≤ 4 * ‖R0‖ ^ 2 := by
      refine (norm_inner_le_norm _ _).trans ?_; rw [hU, ← sq]; exact hR2
    have i2 : ‖⟪R - R0, U R⟫_ℂ‖ ≤ 4 * c * ‖R0‖ ^ 2 := by
      refine (norm_inner_le_norm _ _).trans ?_; rw [hU]
      exact (mul_le_mul h4 h5' hN' (by positivity)).trans (le_of_eq (by ring))
    have i3 : ‖⟪R0, U (R - R0)⟫_ℂ‖ ≤ 2 * c * ‖R0‖ ^ 2 := by
      refine (norm_inner_le_norm _ _).trans ?_; rw [hU]
      exact (mul_le_mul_of_nonneg_left h4 hN).trans (le_of_eq (by ring))
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_of_nonneg hη.le]
    have j1 : |a - η| * ‖⟪R, U R⟫_ℂ‖ ≤ c * η * (4 * ‖R0‖ ^ 2) := mul_le_mul h1 i1 (norm_nonneg _) (by positivity)
    have j2 : η * ‖⟪R - R0, U R⟫_ℂ + ⟪R0, U (R - R0)⟫_ℂ‖ ≤ η * (4 * c * ‖R0‖ ^ 2 + 2 * c * ‖R0‖ ^ 2) :=
      mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add i2 i3)) hη.le
    exact (add_le_add j1 j2).trans (le_of_eq (by ring))
  refine ⟨ha0, hgen (phase p) (norm_phase_apply p), ?_⟩
  have h6 := hgen 1 fun _ => rfl
  have e1 : ∀ ψ : Hilb3D, ⟪ψ, (1 : Op3D) ψ⟫_ℂ = ((‖ψ‖ ^ 2 : ℝ) : ℂ) := fun ψ => by
    change ⟪ψ, ψ⟫_ℂ = _
    rw [inner_self_eq_norm_sq_to_K]; norm_cast
  rw [e1, e1, ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at h6
  exact h6
where
  im_pos' (E : ℝ) {t : ℝ} (ht : 0 < t) : 0 < ((E : ℂ) + t * Complex.I).im := by simpa using ht

/-! ### Profiles along clocks -/

/-- Deviation from the profile, at clock `t` and with the shift `t z`. -/
def dev (σ : ℝ) (φ : Hilb3D) (t : ℝ) (z : ℝ → ℂ) (Sg : ℝ → Matrix (Fin 3) (Fin 3) ℝ) (k κ : Fin 3 → ℝ) (ω : Config3D) (E : ℝ) : ℂ :=
  ap σ φ (√t • κ) (t * (z E).im) ω (E + t * (z E).re) -
    (((1 + quad (Sg E) k)⁻¹ * msc σ φ (t * (z E).im) ω (E + t * (z E).re) : ℝ) : ℂ)

/-- **Profiles along clocks** with the energy dependent shift. -/
def ClockProf (σ u v : ℝ) (φ : Hilb3D) (T : ℕ → ℝ) (z : ℝ → ℂ) (Sg : ℝ → Matrix (Fin 3) (Fin 3) ℝ) : Prop :=
  ∀ k : Fin 3 → ℝ, ∀ γ > 0, Tendsto (fun p : ℕ × (Fin 3 → ℝ) => ∫⁻ E in Ioo u v ∩ {E | γ ≤ (z E).im},
    ∫⁻ ω, ‖dev σ φ (T p.1) z Sg k p.2 ω E‖ₑ ∂bernoulliMeasure3D) (atTop ×ˢ 𝓝 k) (𝓝 0)

/-- Choice of a clock near `η / b`. -/
lemma mesh {T : ℕ → ℝ} (hT : ∀ n, 0 < T n) (hr : ∀ ε > 0, ∀ᶠ s in 𝓝[>] (0 : ℝ), ∃ n, |T n / s - 1| ≤ ε) {b : ℝ} (hb : 0 < b)
    (ξ : Fin 3 → ℝ) {G : ℕ × (Fin 3 → ℝ) → Prop} (hG : ∀ᶠ p in atTop ×ˢ 𝓝 (√b • ξ), G p) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ η in 𝓝[>] (0 : ℝ), ∃ n, |T n * b - η| ≤ ε * η ∧ G (n, √(η / T n) • ξ) := by
  obtain ⟨P1, h1, P2, h2, h12⟩ := eventually_prod_iff.1 hG
  obtain ⟨N, hN⟩ := eventually_atTop.1 h1
  have h3 : Tendsto (fun r : ℝ => √(b / r) • ξ) (𝓝 1) (𝓝 (√b • ξ)) := by
    have : ContinuousAt (fun r : ℝ => √(b / r) • ξ) 1 := by
      refine ContinuousAt.smul (Real.continuous_sqrt.continuousAt.comp ?_) continuousAt_const
      exact continuousAt_const.div continuousAt_id one_ne_zero
    have h := this.tendsto
    rwa [div_one] at h
  obtain ⟨d, hd, hd2⟩ := Metric.eventually_nhds_iff.1 (h3.eventually h2)
  obtain ⟨m, hm, hmT⟩ : ∃ m > 0, ∀ n < N, m ≤ T n := by
    clear hN
    induction N with
    | zero => exact ⟨1, one_pos, fun n hn => absurd hn (Nat.not_lt_zero _)⟩
    | succ N ih =>
      obtain ⟨m, hm, h⟩ := ih
      refine ⟨min m (T N), lt_min hm (hT N), fun n hn => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hn with h' | rfl
      · exact (min_le_left _ _).trans (h n h')
      · exact min_le_right _ _
  set e := min (min ε (d / 2)) (1 / 2) with he
  have he0 : 0 < e := lt_min (lt_min hε (by positivity)) (by norm_num)
  have hs : Tendsto (fun η : ℝ => η / b) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have : Tendsto (fun η : ℝ => η / b) (𝓝 0) (𝓝 (0 / b)) := (continuous_id.div_const b).tendsto 0
      rw [zero_div] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with η hη
      exact div_pos hη hb
  filter_upwards [hs.eventually (hr e he0), self_mem_nhdsWithin, Ioo_mem_nhdsGT (show (0 : ℝ) < m * b / 2 by positivity)] with η hη hη0 hη1
  have hη0 : 0 < η := hη0
  obtain ⟨n, hn⟩ := hη
  have e1 : T n / (η / b) = T n * b / η := by field_simp
  rw [e1] at hn
  have h4 : |T n * b - η| ≤ e * η := by
    have : T n * b - η = (T n * b / η - 1) * η := by field_simp
    rw [this, abs_mul, abs_of_pos hη0]
    exact mul_le_mul_of_nonneg_right hn hη0.le
  refine ⟨n, h4.trans (mul_le_mul_of_nonneg_right ((min_le_left _ _).trans (min_le_left _ _)) hη0.le), h12 (hN n ?_) ?_⟩
  · by_contra hc
    have h5 := hmT n (not_le.1 hc)
    have h6 := (abs_le.1 h4).2
    have h7 : e * η ≤ 1 / 2 * η := mul_le_mul_of_nonneg_right (min_le_right _ _) hη0.le
    have h8 := mul_le_mul_of_nonneg_right h5 hb.le
    have h9 := hη1.2
    linarith
  · have h5 := @hd2 (T n * b / η) (by
      rw [Real.dist_eq]
      exact lt_of_le_of_lt (hn.trans ((min_le_left _ _).trans (min_le_right _ _))) (by linarith))
    have e2 : b / (T n * b / η) = η / T n := by have := (hT n).ne'; field_simp
    rwa [e2] at h5

/-- Translations are continuous in measure. -/
lemma shift_small {S : Set ℝ} (hS : MeasurableSet S) (hf : volume S ≠ ⊤) :
    Tendsto (fun τ : ℝ => volume (S \ {E | E - τ ∈ S})) (𝓝 0) (𝓝 0) := by
  let F : ℝ → C(ℝ, ℝ) := fun τ => ⟨fun E => E - τ, by fun_prop⟩
  have hF : Continuous F := ContinuousMap.continuous_of_continuous_uncurry _ (by
    change Continuous fun p : ℝ × ℝ => p.2 - p.1; fun_prop)
  have h := tendsto_measure_symmDiff_preimage_nhds_zero (μ := (volume : Measure ℝ)) (ν := volume) (hF.tendsto 0)
    (Eventually.of_forall fun τ => measurePreserving_sub_right volume τ) (measurePreserving_sub_right volume 0) hS.nullMeasurableSet hf
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => zero_le) fun τ => measure_mono fun E hE => ?_
  refine Or.inr ⟨?_, hE.2⟩
  change E - 0 ∈ S
  rw [sub_zero]; exact hE.1

end

end Anderson3D.Diffu
