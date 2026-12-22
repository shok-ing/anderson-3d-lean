import Anderson3D.DiffuVolTor
import Anderson3D.DiffuProfAbel

/-!
# Diffusion, analytic part: from the runs on the torus to the lattice

`RunData.TorusProfile z Sg Cz` : on retained pairs the columns of the true operator on the torus, at the shift
`T z(E)`, have the profile `1 / (1 + k · Sg(E) k)`, in first mean and averaged over the source.

`clock_of_torus` : then `ClockProf` holds for every finitely supported source. The sum over sources is removed by the
invariance of the law of the true signs only; the discarded samples and pairs cost `o(1)`.
-/

namespace Anderson3D.Diffu

open MeasureTheory Set Filter Topology Anderson3D Anderson3D.Operator Anderson3D.VectorSpectral Anderson3D.TraceBridge
open scoped InnerProductSpace ENNReal ComplexConjugate Matrix BigOperators

noncomputable section

variable {σ u v : ℝ}

namespace RunData

/-- **Profile on the torus** at the shift `T z(E)`. -/
structure TorusProfile (R : RunData σ u v) (z : ℝ → ℂ) (Sg : ℝ → Matrix (Fin 3) (Fin 3) ℝ) (Cz : ℝ) : Prop where
  shift : ShiftOK u v z Sg Cz
  prof : ∀ (k : Fin 3 → ℝ) (ψ : ∀ n, Torus3D (R.L n) → ℂ) (ep : ℕ → Site3D → ℂ), R.PhaseT k ψ ep →
    ∀ (w : Site3D →₀ ℂ), ∀ γ > 0, R.Neg0 fun n ω E => if γ ≤ (z E).im then avg (R.L n) fun x =>
      R.T n * (z E).im * ‖(∑ y, conj (ψ n x) * ψ n y * ((‖colT (R.L n) σ w (R.T n) z (R.sgn n ω) E x y‖ ^ 2 : ℝ) : ℂ)) -
        (((1 + quad (Sg E) k)⁻¹ * ∑ y, ‖colT (R.L n) σ w (R.T n) z (R.sgn n ω) E x y‖ ^ 2 : ℝ) : ℂ)‖ else 0

end RunData

lemma gw_mul (L : ℕ) [NeZero L] (T : ℝ) (κ : Fin 3 → ℝ) (x y : Torus3D L) :
    conj (RunData.gw L T κ x) * RunData.gw L T κ (y + x) = RunData.gw L T κ y := by
  have h1 : RunData.gw L T κ (y + x) = RunData.gw L T κ y * RunData.gw L T κ x := by
    unfold RunData.gw
    rw [← pw_add]
    refine RunData.pw_grid _ _ _ ?_
    rw [projTorus_torusRep, projTorus_add', projTorus_torusRep, projTorus_torusRep]
  have h2 : conj (RunData.gw L T κ x) * RunData.gw L T κ x = 1 := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, RunData.gw, norm_pw]; simp
  rw [h1, mul_left_comm, h2, mul_one]

/-- The average over the sources is removed by the invariance of the signs. -/
lemma shift_avg {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (L : ℕ) [NeZero L] {s : Ω → Torus3D L → Bool} (hs : Measurable s)
    (hl : P.map s = torusBernoulliMeasure L) (H : (Torus3D L → Bool) → ℝ≥0∞) :
    ∫⁻ ω, H (restrictTorus L ω) ∂bernoulliMeasure3D =
      ENNReal.ofReal ((L : ℝ) ^ 3)⁻¹ * ∑ x : Torus3D L, ∫⁻ ω, H (shiftTorusConfig L x (s ω)) ∂P := by
  have hm : ∀ G : (Torus3D L → Bool) → ℝ≥0∞, Measurable G := fun G => Measurable.of_discrete
  have h1 : ∫⁻ ω, H (restrictTorus L ω) ∂bernoulliMeasure3D = ∫⁻ η, H η ∂torusBernoulliMeasure L := by
    rw [← map_restrictTorus_bernoulliMeasure3D L, lintegral_map (hm H) (measurable_restrictTorus L)]
  have h2 : ∀ x : Torus3D L, ∫⁻ ω, H (shiftTorusConfig L x (s ω)) ∂P = ∫⁻ η, H η ∂torusBernoulliMeasure L := fun x => by
    rw [← lintegral_map (hm fun η => H (shiftTorusConfig L x η)) hs, hl, lintegral_torusBernoulliMeasure, lintegral_torusBernoulliMeasure,
      ← Equiv.sum_comp (shiftTorusConfig L x) fun η => ENNReal.ofReal ((torusProductSpace L).prob η) * H η]
    simp only [torusProductSpace_prob]
  have hN : (0 : ℝ) < (L : ℝ) ^ 3 := by have := NeZero.pos L; positivity
  simp only [h1, h2, Finset.sum_const, Finset.card_univ, card_torus3D, nsmul_eq_mul]
  rw [← mul_assoc, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
  push_cast
  rw [inv_mul_cancel₀ hN.ne', ENNReal.ofReal_one, one_mul]

variable {R : RunData σ u v} {z : ℝ → ℂ} {Sg : ℝ → Matrix (Fin 3) (Fin 3) ℝ} {Cz : ℝ}

/-- The side conditions of `dT_dev` hold from some run on. -/
lemma ev_side (hB : R.Basic) (w : Site3D →₀ ℂ) (hCz : ∀ E, ‖z E‖ ≤ Cz) : ∀ᶠ n in atTop,
    8 ≤ R.L n ∧ wr w + Nt (R.T n) < R.L n / 8 ∧ wr w ≤ Nt (R.T n) ∧ ∀ E, R.T n * (z E).im ≤ 1 := by
  have hCz0 : 0 ≤ Cz := (norm_nonneg _).trans (hCz 0)
  have h1 : ∀ᶠ n in atTop, R.T n < min 1 (min (Cz + 1)⁻¹ ((wr w : ℝ) + 1)⁻¹) :=
    hB.T_lim.eventually (gt_mem_nhds (by positivity))
  filter_upwards [h1, hB.L_big.eventually_ge_atTop 48] with n h2 h3
  have hT := RunData.T_pos hB n
  obtain ⟨h4, h5⟩ := lt_min_iff.1 h2
  obtain ⟨h6, h7⟩ := lt_min_iff.1 h5
  set s := (R.T n)⁻¹ with hs
  have hs1 : 1 ≤ s := one_le_inv_iff₀.2 ⟨hT, h4.le⟩
  have hs2 : (wr w : ℝ) + 1 ≤ s := by
    rw [hs]; exact (le_inv_comm₀ hT (by positivity)).1 h7.le
  have hN1 : s ^ 2 ≤ Nt (R.T n) := Nat.le_ceil _
  have hN2 : (Nt (R.T n) : ℝ) < s ^ 2 + 1 := Nat.ceil_lt_add_one (by positivity)
  have hw : wr w ≤ Nt (R.T n) := by
    have : (wr w : ℝ) ≤ Nt (R.T n) := by nlinarith
    exact_mod_cast this
  have hL : 48 * s ^ 4 ≤ R.L n := by
    have e : (R.L n : ℝ) = R.L n * R.T n ^ 4 * s ^ 4 := by rw [hs]; field_simp
    rw [e]; exact mul_le_mul_of_nonneg_right h3 (by positivity)
  have hs4 : s ^ 2 ≤ s ^ 4 := pow_le_pow_right₀ hs1 (by norm_num)
  have hs3 : 1 ≤ s ^ 2 := one_le_pow₀ hs1
  have h8 : 24 * Nt (R.T n) ≤ R.L n := by
    have : (24 * Nt (R.T n) : ℝ) ≤ R.L n := by nlinarith
    exact_mod_cast this
  have h9 : 1 ≤ Nt (R.T n) := by
    have : (1 : ℝ) ≤ Nt (R.T n) := hs3.trans hN1
    exact_mod_cast this
  refine ⟨by omega, by omega, hw, fun E => ?_⟩
  have h10 : (z E).im ≤ Cz := (Complex.im_le_norm _).trans (hCz E)
  have h11 : R.T n * (Cz + 1) ≤ 1 := by
    have := mul_le_mul_of_nonneg_right h6.le (show 0 ≤ Cz + 1 by positivity)
    rwa [inv_mul_cancel₀ (by positivity)] at this
  nlinarith

set_option maxHeartbeats 1600000 in
/-- **From the torus to the lattice**, along the clocks. -/
theorem clock_of_torus (hB : R.Basic) (h : R.TorusProfile z Sg Cz) (w : Site3D →₀ ℂ) : ClockProf σ u v (srcV w) R.T z Sg := by
  intro k γ hγ
  refine tendsto_of_seqs fun κ hκ => ?_
  have hS := h.shift
  have := hB.prob
  have hT := RunData.T_pos hB
  set G : Set ℝ := {E | γ ≤ (z E).im} with hG
  have hGm : MeasurableSet G := measurableSet_le measurable_const (Complex.measurable_im.comp hS.meas)
  set W := Ioo u v ∩ G with hW
  have hWm : MeasurableSet W := measurableSet_Ioo.inter hGm
  have hWv : volume W ≤ ENNReal.ofReal (v - u) := (measure_mono inter_subset_left).trans Real.volume_Ioo.le
  -- deviation on the torus
  obtain ⟨D, hD⟩ : ∃ D : ∀ n, (Torus3D (R.L n) → Bool) → ℝ → ℂ, ∀ n η E, D n η E = dT (R.L n) σ w (R.T n) z Sg k (RunData.gw (R.L n) (R.T n) (κ n)) η E :=
    ⟨_, fun _ _ _ => rfl⟩
  have hDm : ∀ n η, Measurable (D n η) := fun n η => by
    rw [show D n η = _ from funext (hD n η)]; exact meas_dT _ w _ hS.meas hS.Sg_meas k _ η
  have hDj : ∀ n, Measurable fun p : (Torus3D (R.L n) → Bool) × ℝ => ‖D n p.1 p.2‖ₑ := fun n =>
    measurable_from_prod_countable_right fun η => (hDm n η).enorm
  obtain ⟨H, hH⟩ : ∃ H : ∀ n, (Torus3D (R.L n) → Bool) → ℝ≥0∞, ∀ n η, H n η = ∫⁻ E in W, ‖D n η E‖ₑ := ⟨_, fun _ _ => rfl⟩
  -- comparison error
  set er : ℕ → ℝ := fun n => 2 * volErr w (R.L n) (Nt (R.T n)) (R.T n * γ) (3 * Real.pi * Nt (R.T n) / R.L n) with her
  have her0 : Tendsto er atTop (𝓝 0) := by
    have := (volErr_lim w hT hB.T_lim hB.L_big hγ (show 0 ≤ 3 * Real.pi by have := Real.pi_pos; positivity)).const_mul 2
    rwa [mul_zero] at this
  have hcmp : ∀ᶠ n in atTop, ∀ ω : Config3D, ∀ E ∈ W, ‖D n (restrictTorus (R.L n) ω) E - dev σ (srcV w) (R.T n) z Sg k (κ n) ω E‖ ≤ er n := by
    filter_upwards [ev_side hB w hS.bdd] with n ⟨a1, a2, a3, a4⟩ ω E hE
    rw [hD]; exact dT_dev _ w hS.Sg_nn a1 a2 a3 (hT n) hγ k (κ n) ω hE.2 (a4 E)
  have hen : ∀ {a b : ℂ} {r : ℝ}, ‖a - b‖ ≤ r → ‖a‖ₑ ≤ ‖b‖ₑ + ENNReal.ofReal r := fun {a b r} hab => by
    have h1 : ‖a‖ₑ ≤ ‖b‖ₑ + ‖a - b‖ₑ := by
      have := enorm_add_le b (a - b); rwa [add_sub_cancel] at this
    refine h1.trans (add_le_add_right ?_ _)
    rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal hab
  have hadd : ∀ (f : ℝ → ℝ≥0∞) (r : ℝ), ∫⁻ E in W, (f E + ENNReal.ofReal r) ≤ (∫⁻ E in W, f E) + ENNReal.ofReal r * ENNReal.ofReal (v - u) := fun f r => by
    rw [lintegral_add_right _ measurable_const, setLIntegral_const]
    exact add_le_add_right (mul_le_mul_right hWv _) _
  -- first step: to the torus, source at the origin
  have s1 : ∀ᶠ n in atTop, ∫⁻ E in W, ∫⁻ ω, ‖dev σ (srcV w) (R.T n) z Sg k (κ n) ω E‖ₑ ∂bernoulliMeasure3D ≤
      (∫⁻ ω, H n (restrictTorus (R.L n) ω) ∂bernoulliMeasure3D) + ENNReal.ofReal (er n) * ENNReal.ofReal (v - u) := by
    filter_upwards [hcmp] with n hn
    have b1 : ∀ E ∈ W, ∫⁻ ω, ‖dev σ (srcV w) (R.T n) z Sg k (κ n) ω E‖ₑ ∂bernoulliMeasure3D ≤
        (∫⁻ ω, ‖D n (restrictTorus (R.L n) ω) E‖ₑ ∂bernoulliMeasure3D) + ENNReal.ofReal (er n) := fun E hE => by
      refine (lintegral_mono fun ω => hen (b := D n (restrictTorus (R.L n) ω) E) (r := er n) (by rw [norm_sub_rev]; exact hn ω E hE)).trans ?_
      rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one]
    refine (setLIntegral_mono' hWm b1).trans ((hadd _ _).trans (le_of_eq ?_))
    congr 1
    simp only [hH]
    have hj : Measurable (Function.uncurry fun (E : ℝ) (ω : Config3D) => ‖D n (restrictTorus (R.L n) ω) E‖ₑ) :=
      (hDj n).comp (((measurable_restrictTorus _).comp measurable_snd).prodMk measurable_fst)
    exact lintegral_lintegral_swap hj.aemeasurable
  -- a bound for every configuration
  set K : ℝ≥0∞ := ENNReal.ofReal (2 * Cz * (1 + (Cz + 1) / γ) ^ 2 * (Real.pi * ‖srcV w‖ ^ 2)) + ENNReal.ofReal 1 * ENNReal.ofReal (v - u) with hK
  have hKt : K ≠ ⊤ := by rw [hK]; exact ENNReal.add_ne_top.2 ⟨ENNReal.ofReal_ne_top, ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top⟩
  have s2 : ∀ᶠ n in atTop, ∀ η, H n η ≤ K := by
    filter_upwards [hcmp, her0.eventually (gt_mem_nhds one_pos)] with n hn h1 η
    have b1 : ∀ E ∈ W, ‖D n η E‖ₑ ≤ ‖dev σ (srcV w) (R.T n) z Sg k (κ n) (extendTorus (R.L n) η) E‖ₑ + ENNReal.ofReal 1 := fun E hE => by
      refine hen (le_trans ?_ h1.le)
      have := hn (extendTorus (R.L n) η) E hE
      rwa [restrictTorus_extendTorus] at this
    rw [hH]
    exact (setLIntegral_mono' hWm b1).trans ((hadd _ _).trans (add_le_add_left
      (dev_crude hS.Sg_nn hS.bdd (srcV w) (hT n) hγ k (κ n) _ (fun E hE => hE.2) hWm) _))
  -- the integrand on the run
  set F : ∀ n, R.Ω × ℝ → ℝ≥0∞ := fun n p => G.indicator (fun E => ENNReal.ofReal ((R.L n : ℝ) ^ 3)⁻¹ *
    ∑ x, ‖D n (shiftTorusConfig (R.L n) x (R.sgn n p.1)) E‖ₑ) p.2 with hF
  have hFm : ∀ n, Measurable (F n) := fun n => by
    have h1 : Measurable fun p : R.Ω × ℝ => ENNReal.ofReal ((R.L n : ℝ) ^ 3)⁻¹ * ∑ x, ‖D n (shiftTorusConfig (R.L n) x (R.sgn n p.1)) p.2‖ₑ := by
      refine Measurable.const_mul (Finset.measurable_sum _ fun x _ => ?_) _
      refine (hDj n).comp (Measurable.prodMk ?_ measurable_snd)
      exact (Measurable.of_discrete (f := shiftTorusConfig (R.L n) x)).comp ((hB.sgn_meas n).comp measurable_fst)
    exact h1.indicator (measurable_snd hGm)
  have hres : ∀ f : ℝ → ℝ≥0∞, ∫⁻ E in Ioo u v, G.indicator f E = ∫⁻ E in W, f E := fun f => by
    rw [lintegral_indicator hGm, Measure.restrict_restrict hGm, hW, inter_comm]
  have hin : ∀ n ω, ∫⁻ E in Ioo u v, F n (ω, E) = ENNReal.ofReal ((R.L n : ℝ) ^ 3)⁻¹ * ∑ x, H n (shiftTorusConfig (R.L n) x (R.sgn n ω)) := fun n ω => by
    simp only [hF]
    rw [hres, lintegral_const_mul _ (Finset.measurable_sum _ fun x _ => (hDm n _).enorm), lintegral_finsetSum _ fun x _ => (hDm n _).enorm]
    simp only [hH]
  have s3 : ∀ n, ∫⁻ ω, H n (restrictTorus (R.L n) ω) ∂bernoulliMeasure3D = ∫⁻ p, F n p ∂(R.Q) := fun n => by
    rw [shift_avg (R.L n) (hB.sgn_meas n) (hB.sgn_law n), RunData.Q, lintegral_prod _ (hFm n).aemeasurable]
    simp only [hin]
    have hm : ∀ x, Measurable fun ω => H n (shiftTorusConfig (R.L n) x (R.sgn n ω)) := fun x =>
      (Measurable.of_discrete (f := fun η => H n (shiftTorusConfig (R.L n) x η))).comp (hB.sgn_meas n)
    rw [lintegral_const_mul _ (Finset.measurable_sum _ fun x _ => hm x), lintegral_finsetSum _ fun x _ => hm x]
  -- crude bound of the integrand
  set K' : ℝ := 2 * w1 w ^ 2 / γ with hK'
  have hK'0 : 0 ≤ K' := by rw [hK']; positivity
  have havg : ∀ n (c : ℝ≥0∞), ENNReal.ofReal ((R.L n : ℝ) ^ 3)⁻¹ * ∑ _x : Torus3D (R.L n), c = c := fun n c => by
    have hN : (0 : ℝ) < (R.L n : ℝ) ^ 3 := by have := NeZero.pos (R.L n); positivity
    rw [Finset.sum_const, Finset.card_univ, card_torus3D, nsmul_eq_mul, ← mul_assoc, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
    push_cast
    rw [inv_mul_cancel₀ hN.ne', ENNReal.ofReal_one, one_mul]
  have hFc : ∀ n p, F n p ≤ ENNReal.ofReal (K' * (R.T n)⁻¹) := fun n p => by
    by_cases hp : p.2 ∈ G
    · simp only [hF]
      rw [indicator_of_mem hp]
      refine (mul_le_mul_right (Finset.sum_le_sum fun x _ => ?_) _).trans (havg n _).le
      rw [← ofReal_norm, hD]
      exact ENNReal.ofReal_le_ofReal (dT_crude _ w hS.Sg_nn (hT n) hγ k (fun y => (norm_pw _ _).le) _ hp)
    · simp only [hF]; rw [indicator_of_notMem hp]; exact zero_le
  -- the three parts
  have p1 : Tendsto (fun n => ∫⁻ p in R.S n, F n p ∂(R.Q)) atTop (𝓝 0) := by
    rw [ENNReal.tendsto_nhds_zero]
    intro ε hε
    obtain ⟨r, hr0, hr⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hε
    have hr0' : (0 : ℝ) < r := by exact_mod_cast hr0
    filter_upwards [h.prof k _ _ (RunData.phase_seq hB hκ) w γ hγ r hr0'] with n ⟨M, hMm, hM0, hMS, hMi⟩
    refine le_trans (setLIntegral_mono' (hB.S_meas n) fun p hp => ?_) ((setLIntegral_le_lintegral _ _).trans (hMi.trans ?_))
    · by_cases hq : p.2 ∈ G
      · have h1 := hMS p hp
        beta_reduce at h1
        rw [ite_eq_left (show γ ≤ (z p.2).im from hq)] at h1
        refine le_trans (le_of_eq ?_) (ENNReal.ofReal_le_ofReal h1)
        have ha : 0 < R.T n * (z p.2).im := mul_pos (hT n) (hγ.trans_le hq)
        have e : ∀ x, R.T n * (z p.2).im * ‖(∑ y, conj (RunData.gw (R.L n) (R.T n) (κ n) x) * RunData.gw (R.L n) (R.T n) (κ n) y *
            ((‖colT (R.L n) σ w (R.T n) z (R.sgn n p.1) p.2 x y‖ ^ 2 : ℝ) : ℂ)) -
            (((1 + quad (Sg p.2) k)⁻¹ * ∑ y, ‖colT (R.L n) σ w (R.T n) z (R.sgn n p.1) p.2 x y‖ ^ 2 : ℝ) : ℂ)‖ =
            ‖D n (shiftTorusConfig (R.L n) x (R.sgn n p.1)) p.2‖ := fun x => by
          rw [hD]; exact dT_shift (R.L n) w k (R.sgn n p.1) ha _ _ x fun y => gw_mul _ _ _ x y
        simp only [hF]
        rw [indicator_of_mem hq]
        simp only [e, avg]
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_sum_of_nonneg fun _ _ => norm_nonneg _]
        simp only [ofReal_norm]
      · simp only [hF]; rw [indicator_of_notMem hq]; exact zero_le
    · rw [ENNReal.ofReal_coe_nnreal]; exact hr.le
  have p2 : Tendsto (fun n => ∫⁻ p in {p | p.1 ∉ R.Bad n} \ R.S n, F n p ∂(R.Q)) atTop (𝓝 0) := by
    have h1 := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal K') hB.S_lim (Or.inr ENNReal.ofReal_ne_top)
    rw [mul_zero] at h1
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun _ => zero_le) fun n => ?_
    refine (lintegral_mono fun p => hFc n p).trans ?_
    rw [setLIntegral_const, ENNReal.ofReal_mul hK'0, ENNReal.ofReal_inv_of_pos (hT n), ENNReal.div_eq_inv_mul, ← mul_assoc]
  have p3 : Tendsto (fun n => ∫⁻ p in {p | p.1 ∈ R.Bad n}, F n p ∂(R.Q)) atTop (𝓝 0) := by
    have h1 := ENNReal.Tendsto.const_mul (a := K) hB.Bad_lim (Or.inr hKt)
    rw [mul_zero] at h1
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1 (Eventually.of_forall fun _ => zero_le) ?_
    filter_upwards [s2] with n hn
    have e : {p : R.Ω × ℝ | p.1 ∈ R.Bad n} = R.Bad n ×ˢ univ := by ext p; simp
    rw [e, RunData.Q, ← Measure.prod_restrict, Measure.restrict_univ, lintegral_prod _ (hFm n).aemeasurable]
    simp only [hin]
    refine (lintegral_mono fun ω => (mul_le_mul_right (Finset.sum_le_sum fun x _ => hn _) _).trans (havg n K).le).trans ?_
    rw [setLIntegral_const]
  have p4 : Tendsto (fun n => ENNReal.ofReal (er n) * ENNReal.ofReal (v - u)) atTop (𝓝 0) := by
    have h1 := ENNReal.Tendsto.mul_const (b := ENNReal.ofReal (v - u)) (ENNReal.tendsto_ofReal her0) (Or.inr ENNReal.ofReal_ne_top)
    rwa [ENNReal.ofReal_zero, zero_mul] at h1
  have p5 := ((p1.add p2).add p3).add p4
  simp only [add_zero] at p5
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds p5 (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [s1] with n hn
  refine hn.trans (add_le_add_left ?_ _)
  rw [s3, ← setLIntegral_univ]
  have hcov : (univ : Set (R.Ω × ℝ)) ⊆ (R.S n ∪ ({p | p.1 ∉ R.Bad n} \ R.S n)) ∪ {p | p.1 ∈ R.Bad n} := fun p _ => by
    by_cases h1 : p.1 ∈ R.Bad n
    · exact Or.inr h1
    · by_cases h2 : p ∈ R.S n
      · exact Or.inl (Or.inl h2)
      · exact Or.inl (Or.inr ⟨h1, h2⟩)
  exact (lintegral_mono_set hcov).trans ((lintegral_union_le _ _ _).trans (add_le_add_left (lintegral_union_le _ _ _) _))

/-- **From the torus profile to the Abel limit on the lattice.** -/
theorem weakAbel_of_torus (hB : R.Basic) (h : R.TorusProfile z Sg Cz) (hac : ACw σ u v) :
    WeakAbelMat σ u v (fun E => (2 * (z E).im) • Sg E) := by
  rw [weakAbelMat_iff]
  intro φ hφ ξ f hf hfc hfs
  obtain ⟨w, rfl⟩ := mem_finSupp_iff.1 hφ
  exact abel_of_clock hac h.shift (srcV w) (RunData.T_pos hB) hB.reach (clock_of_torus hB h w) ξ hf hfc hfs

end

end Anderson3D.Diffu
