import Anderson3D.ExactDiffusion

/-!
# The coefficient of exact growth is the one of the limit law

`coef_same`: if `D` has the limit law `DiffusesOn` and `D'` has `LinearGrowth` on the same window, then `D = D'` almost everywhere for the
averaged spectral measure.
-/

namespace Anderson3D.Exact

open MeasureTheory Set Filter Topology ProbabilityTheory
open Anderson3D.Corollary Anderson3D.Operator Anderson3D.VectorSpectral Anderson3D.Diffu Anderson3D.MsdLat DiffuSketch
open scoped ENNReal NNReal InnerProductSpace

noncomputable section

attribute [local irreducible] vectorMeasure evol

variable {σ u v : ℝ} {D D' : ℝ → ℝ}

/-! ### `D` is the coefficient of the diffusion theorem -/

lemma test_eq (hD : Measurable D) (hD0 : ∀ E, 0 < D E) (h : DiffusesOn σ u v D) (h' : LinearGrowth σ u v D') {F : ℝ → ℂ}
    (hF : SmoothFilter u v F) :
    ∫ E, ‖F E‖ ^ 2 * Real.exp (-D E) ∂(dosMeasure σ 0) = ∫ E, ‖F E‖ ^ 2 * Real.exp (-D' E) ∂(dosMeasure σ 0) := by
  have hcos : Continuous fun y : R3 => Real.cos (y 0) := by fun_prop
  have hB : ∀ y : R3, |Real.cos (y 0)| ≤ 1 := fun y => Real.abs_cos_le_one _
  have hF' : ∀ j : Fin 1, SmoothFilter u v ((fun _ => F) j) := fun _ => hF
  set φ : Config3D → Hilb3D := pkt σ (fun _ : Fin 1 => F) (fun _ => siteBasis 0) with hφ
  have eφ : ∀ ω, φ ω = cfcC F (ham3D σ ω) (siteBasis 0) := fun ω => by rw [hφ, pkt, Fin.sum_univ_one]
  have cφ : Continuous φ := cont_pkt hF'
  have g1 := h φ cφ.aestronglyMeasurable (Eventually.of_forall fun ω => pkt_range hF' ω) _ hcos ⟨1, hB⟩
  simp only [inner_heat hD0 hcos] at g1
  have g2 : ∀ ε : ℝ, 0 < ε → Tendsto (fun T => bernoulliMeasure3D {ω | ε ≤ |posInt σ ω (φ ω) T (fun y => Real.cos (y 0)) -
      limInt σ D' ω (φ ω) fun y => Real.cos (y 0)|}) atTop (𝓝 0) := fun ε hε => by
    have k := h'.growth 1 (fun _ => F) (fun _ => siteBasis 0) hF' (fun _ => Submodule.subset_span ⟨0, rfl⟩) (fun y => Real.cos (y 0)) 1 0 1
      hcos le_rfl le_rfl (by norm_num) fun y => by rw [Real.rpow_zero, mul_one]; exact hB y
    simp only [ENNReal.rpow_one] at k
    have h0 : ENNReal.ofReal ε ≠ 0 := (ENNReal.ofReal_pos.2 hε).ne'
    have k2 := ENNReal.Tendsto.div_const k (Or.inr h0)
    rw [ENNReal.zero_div] at k2
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds k2 (fun _ => zero_le) fun T => ?_
    refine (measure_mono fun ω hω => ?_).trans (meas_ge_le_lintegral_div
      (aemeas_diff (σ := σ) h'.meas cφ.aestronglyMeasurable hcos hB T).enorm h0 ENNReal.ofReal_ne_top |>.trans_eq ?_)
    · change ENNReal.ofReal ε ≤ ‖_‖ₑ
      rw [← ofReal_norm, Real.norm_eq_abs]
      exact ENNReal.ofReal_le_ofReal hω
    · congr 1
      refine lintegral_congr fun ω => ?_
      rw [limInt_eq (fun E => (h'.pos E).le) ω _ hcos]; rfl
  have g3 := ae_eq_of_inProb g1 g2
  simp only [limInt, cos_gauss (hD0 _), cos_gauss (h'.pos _)] at g3
  have hb : ∀ {G : ℝ → ℝ}, (∀ E, 0 < G E) → ∀ E, |Real.exp (-G E)| ≤ 1 := fun hG E => by
    rw [abs_of_pos (Real.exp_pos _)]; exact Real.exp_le_one_iff.2 (by linarith [hG E])
  obtain ⟨M, hM⟩ := hF.cpt.exists_bound_of_continuous hF.smooth.continuous
  have k : ∀ {G : ℝ → ℝ}, Measurable G → (∀ E, 0 < G E) →
      ∫ ω, ∫ E, Real.exp (-G E) ∂(vectorMeasure σ ω (φ ω)) ∂bernoulliMeasure3D = ∫ E, ‖F E‖ ^ 2 * Real.exp (-G E) ∂(dosMeasure σ 0) := by
    intro G hG hG0
    have hm : Measurable fun E => ‖F E‖ ^ 2 * Real.exp (-G E) :=
      (hF.smooth.continuous.norm.pow 2).measurable.mul (Real.measurable_exp.comp hG.neg)
    have hn : Measurable fun E => ENNReal.ofReal (‖F E‖ ^ 2) := (hF.smooth.continuous.norm.pow 2).measurable.ennreal_ofReal
    rw [integral_dos (σ := σ) hm (C := M ^ 2) fun E => by
      rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
      exact (mul_le_of_le_one_right (sq_nonneg _) (hb hG0 E)).trans (pow_le_pow_left₀ (norm_nonneg _) (hM E) 2)]
    refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    simp only
    rw [eφ, vectorMeasure_filter ω (siteBasis 0) hF.smooth.continuous,
      integral_withDensity_eq_integral_toReal_smul hn
        (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (Eventually.of_forall fun E => ?_)
    simp only [ENNReal.toReal_ofReal (sq_nonneg _), smul_eq_mul]
  rw [← k hD hD0, ← k h'.meas h'.pos]
  exact integral_congr_ae g3

/-- **Same function**: every coefficient of exact growth is the coefficient of the diffusion theorem, almost everywhere for the
averaged spectral measure. -/
theorem coef_same (hD : Measurable D) (hD0 : ∀ E, 0 < D E) (h : DiffusesOn σ u v D) (h' : LinearGrowth σ u v D') :
    ∀ᵐ E ∂(dosW σ u v), D E = D' E := by
  have hb : ∀ {G : ℝ → ℝ}, Measurable G → (∀ E, 0 < G E) → Integrable (fun E => Real.exp (-G E)) (dosMeasure σ 0) := fun hG hG0 =>
    Integrable.of_bound (Real.measurable_exp.comp hG.neg).aestronglyMeasurable 1 (Eventually.of_forall fun E => by
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]; exact Real.exp_le_one_iff.2 (by linarith [hG0 E]))
  have hi : Integrable (fun E => Real.exp (-D E) - Real.exp (-D' E)) (dosMeasure σ 0) := (hb hD hD0).sub (hb h'.meas h'.pos)
  have ib : ∀ {G : ℝ → ℝ}, Measurable G → (∀ E, 0 < G E) → ∀ f : ℝ → ℝ, Continuous f → HasCompactSupport f →
      Integrable (fun E => f E * Real.exp (-G E)) (dosMeasure σ 0) := fun hG hG0 f hf hfc => by
    obtain ⟨M, hM⟩ := hfc.exists_bound_of_continuous hf
    exact (hb hG hG0).bdd_mul hf.aestronglyMeasurable (Eventually.of_forall hM)
  have sq0 : ∀ f : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) f → HasCompactSupport f → tsupport f ⊆ Ioo u v →
      ∫ E, f E ^ 2 * (Real.exp (-D E) - Real.exp (-D' E)) ∂(dosMeasure σ 0) = 0 := fun f f1 f2 f3 => by
    have hF : SmoothFilter u v fun E => (f E : ℂ) :=
      ⟨Complex.ofRealCLM.contDiff.comp f1, f2.comp_left (g := fun t : ℝ => (t : ℂ)) Complex.ofReal_zero,
        (tsupport_comp_subset (g := fun t : ℝ => (t : ℂ)) Complex.ofReal_zero f).trans f3⟩
    have k := test_eq hD hD0 h h' hF
    simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs] at k
    have c2 : HasCompactSupport fun E => f E ^ 2 := f2.comp_left (g := fun t : ℝ => t ^ 2) (by norm_num)
    have c1 : Continuous fun E => f E ^ 2 := f1.continuous.pow 2
    simp only [mul_sub]
    rw [integral_sub (ib hD hD0 _ c1 c2) (ib h'.meas h'.pos _ c1 c2), k, sub_self]
  have h0 := isOpen_Ioo.ae_eq_zero_of_integral_contDiff_smul_eq_zero (U := Ioo u v) (μ := dosMeasure σ 0)
    (f := fun E => Real.exp (-D E) - Real.exp (-D' E)) (hi.locallyIntegrable.locallyIntegrableOn _) fun g g1 g2 g3 => by
      obtain ⟨G, G1, G2, G3, G4, -⟩ := MomTime.exists_cutoff g2 g3
      have p := sq0 (fun E => g E + G E) (g1.add G1) (g2.add G2) ((tsupport_add g G).trans (union_subset g3 G3))
      have m := sq0 (fun E => g E - G E) (g1.sub G1) (g2.sub G2) ((tsupport_sub g G).trans (union_subset g3 G3))
      have ii : ∀ f : ℝ → ℝ, Continuous f → HasCompactSupport f →
          Integrable (fun E => f E ^ 2 * (Real.exp (-D E) - Real.exp (-D' E))) (dosMeasure σ 0) := fun f f1 f2 => by
        have c2 : HasCompactSupport fun E => f E ^ 2 := f2.comp_left (g := fun t : ℝ => t ^ 2) (by norm_num)
        have c1 : Continuous fun E => f E ^ 2 := f1.pow 2
        simp only [mul_sub]
        exact (ib hD hD0 _ c1 c2).sub (ib h'.meas h'.pos _ c1 c2)
      have e : ∀ E, g E • (Real.exp (-D E) - Real.exp (-D' E)) = 1 / 4 * ((g E + G E) ^ 2 * (Real.exp (-D E) - Real.exp (-D' E)) -
          (g E - G E) ^ 2 * (Real.exp (-D E) - Real.exp (-D' E))) := fun E => by
        by_cases hE : E ∈ tsupport g
        · rw [G4 E hE, smul_eq_mul]; ring
        · rw [image_eq_zero_of_notMem_tsupport hE, zero_smul]; ring
      simp only [e]
      rw [integral_const_mul, integral_sub (ii (fun E => g E + G E) (g1.continuous.add G1.continuous) (g2.add G2))
        (ii (fun E => g E - G E) (g1.continuous.sub G1.continuous) (g2.sub G2)), p, m, sub_self, mul_zero]
  rw [dosW, ae_restrict_iff' measurableSet_Ioo]
  filter_upwards [h0] with E hE hE2
  exact neg_injective (Real.exp_injective (sub_eq_zero.1 (hE hE2)))

end

end Anderson3D.Exact
