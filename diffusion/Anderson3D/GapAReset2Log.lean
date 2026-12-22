import Anderson3D.GapAReset2Tilt

/-!
# Uniform power bounds and the logarithmic inverse bound for the reset

All constants are quantified before the torus, the state, its kind of horizon, `σ` and the energy.

* `reset_uniform_powers`: at `m = ⌈C₁ log(2/t)⌉`, bounded powers of `B` up to `m` in both norms and
  `B^m`, `B^m (1 - K)⁻¹` of sup norm at most `t^N`.
* `reset_power_bounds` (estimate (6)): the same for the half-step derivative `L`.
* `reset_inverse_log` (estimate (4)): `A (1 - K)⁻¹` is bounded by `C₀ log(2/t)` in `ℓ∞` and `B₊`.
-/

namespace Anderson3D.GapAReset2

open Anderson3D Anderson3D.StageState Anderson3D.SweepReset
open Anderson3D.ResetGeom Anderson3D.ResetGeom.ResetParams
open AndersonTools
open scoped Matrix

noncomputable section

/-! ## 1. The logarithm -/

lemma log_two_div_ge {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) : 1 / 2 ≤ Real.log (2 / t) := by
  have h := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 2 / t by positivity)
  rw [inv_div] at h; linarith

lemma mul_log_two_div_le {t : ℝ} (ht : 0 < t) : t * Real.log (2 / t) ≤ 2 := by
  have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 / t by positivity)
  calc t * Real.log (2 / t) ≤ t * (2 / t) := mul_le_mul_of_nonneg_left (by linarith) ht.le
    _ = 2 := by field_simp

/-- The number of steps after which `σ^m ≤ t^n`. -/
lemma pow_ceil_log_le {σ t : ℝ} (hσ : 0 < σ) (hσ1 : σ < 1) (ht : 0 < t) (n : ℕ) :
    σ ^ ⌈(n : ℝ) / (-Real.log σ) * Real.log (2 / t)⌉₊ ≤ t ^ n := by
  have hl : 0 < -Real.log σ := neg_pos.2 (Real.log_neg hσ hσ1)
  have hm := Nat.le_ceil ((n : ℝ) / (-Real.log σ) * Real.log (2 / t))
  have h1 := mul_le_mul_of_nonneg_right hm hl.le
  have h2 : (n : ℝ) / (-Real.log σ) * Real.log (2 / t) * (-Real.log σ) = n * Real.log (2 / t) := by
    rw [mul_right_comm, div_mul_cancel₀ _ hl.ne']
  calc σ ^ ⌈(n : ℝ) / (-Real.log σ) * Real.log (2 / t)⌉₊
      = Real.exp ((⌈(n : ℝ) / (-Real.log σ) * Real.log (2 / t)⌉₊ : ℝ) * Real.log σ) := by
        rw [Real.exp_nat_mul, Real.exp_log hσ]
    _ ≤ Real.exp ((n : ℝ) * -Real.log (2 / t)) := Real.exp_le_exp.2 (by linarith)
    _ = (t / 2) ^ n := by
        rw [Real.exp_nat_mul, Real.exp_neg, Real.exp_log (by positivity), inv_div]
    _ ≤ t ^ n := pow_le_pow_left₀ (by positivity) (by linarith) n

/-- The metric error is below a quarter of the cutoff `t⁻²`. -/
lemma metric_error_le {C_met t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1)
    (hC : t ≤ (1 / (4 * |C_met| + 1)) ^ 2) :
    C_met * t ^ (-(103 / 100 : ℝ)) ≤ (t ^ 2)⁻¹ / 4 := by
  have hs : Real.sqrt t ≤ 1 / (4 * |C_met| + 1) := Real.sqrt_le_iff.2 ⟨by positivity, hC⟩
  have h1 : t ^ (-(103 / 100 : ℝ)) ≤ t ^ (-(3 / 2 : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_ge ht ht1 (by norm_num)
  have h2 : t ^ (-(3 / 2 : ℝ)) = (t ^ 2)⁻¹ * Real.sqrt t := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_neg ht.le, ← Real.rpow_add ht]
    norm_num
  have h3 : |C_met| * Real.sqrt t ≤ 1 / 4 := by
    calc |C_met| * Real.sqrt t ≤ |C_met| * (1 / (4 * |C_met| + 1)) :=
          mul_le_mul_of_nonneg_left hs (abs_nonneg _)
      _ ≤ 1 / 4 := by
          rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
          linarith [abs_nonneg C_met]
  calc C_met * t ^ (-(103 / 100 : ℝ)) ≤ |C_met| * ((t ^ 2)⁻¹ * Real.sqrt t) :=
        mul_le_mul (le_abs_self _) (h2 ▸ h1) (by positivity) (abs_nonneg _)
    _ = (t ^ 2)⁻¹ * (|C_met| * Real.sqrt t) := by ring
    _ ≤ (t ^ 2)⁻¹ * (1 / 4) := mul_le_mul_of_nonneg_left h3 (by positivity)
    _ = _ := by ring

/-- `1 - K` is invertible when `B` has operator norm below one. -/
lemma isUnit_one_sub_matK {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (P : ResetParams Ω) (r : Ω → ℂ)
    {ρ : ℝ} (hρ1 : ρ < 1) (hBop : Traces.OpNormLe (P.matB r) ρ) :
    IsUnit (1 - P.matK r).det := by
  apply isUnit_det_of_mulVec_injective; intro v hv
  have h2B : (2 : ℂ) • (1 - P.matB r) = 1 - P.matK r := by
    ext a b; simp only [matB, Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply, Matrix.one_apply, smul_eq_mul]
    by_cases h : a = b
    · subst h; simp; ring
    · simp [h]
  have hBv : P.matB r *ᵥ v = v := by
    have h1 : ((2 : ℂ) • (1 - P.matB r)) *ᵥ v = 0 := by rw [h2B]; exact hv
    rw [Matrix.smul_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec] at h1
    exact (sub_eq_zero.1 ((smul_eq_zero.1 h1).resolve_left (by norm_num))).symm
  have hnorm := hBop.2 v; rw [hBv] at hnorm
  have hsq0 : Traces.vecNormSq v = 0 := by rw [← Traces.vecNorm_sq, show Traces.vecNorm v = 0 by nlinarith [Traces.vecNorm_nonneg v]]; norm_num
  funext i; exact norm_eq_zero.1 (sq_eq_zero_iff.1 ((Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).1 hsq0 i (Finset.mem_univ i)))

/-! ## 2. Uniform powers -/

/-- **Uniform powers of `B`.** The constants `C_h, C₁, t₀` depend only on the parameter bounds and on
the requested exponent `N`. -/
theorem reset_uniform_powers (c_r A_min M_G M_A M_r ρ C_met : ℝ) (hcr : 0 < c_r) (hAmin : 0 < A_min)
    (hMA : 0 ≤ M_A) (hMr : 0 ≤ M_r) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (N : ℕ) :
    ∃ C_h C₁ t₀ : ℝ, 0 ≤ C_h ∧ 0 < C₁ ∧ 0 < t₀ ∧ t₀ ≤ 1 ∧
      ∀ (L : ℕ) [NeZero L] (_ : 3 ≤ L) (st : GlobalStageState L) (ht : 0 < st.t)
        (hℓ : ∀ i ∈ st.activeSet, 0 < (st.site i).ℓ) (hTT : IsUnit (termBlockReal st).det) (M_a : ℝ),
        st.t ≤ t₀ → ResetCoords st c_r A_min M_G M_A M_a M_r ρ →
        (∀ x y : Torus3D L, (torusL1Dist L x y : ℝ) / 2 - C_met * st.t ^ (-(103 / 100 : ℝ)) ≤
          collapsedDist L st.terminalSet x y) →
        ‖fun i : {x // x ∈ st.activeSet} => st.siteU i.1‖ * Real.log (2 / st.t) ≤ 1 →
        let P_r := stageResetParams st ht hℓ hTT
        let r := fun k : {x // x ∈ st.activeSet} => (st.site k.1).rExact
        let m := ⌈C₁ * Real.log (2 / st.t)⌉₊
        (∀ i, ∑ j, P_r.matF r i j ≤ rowC c_r A_min M_G M_A M_r) ∧
        (∀ k ≤ m, ∀ v, ‖(P_r.matB r) ^ k *ᵥ v‖ ≤ C_h * ‖v‖ ∧
          weightedBPlus (P_r.matF r) P_r.t ((P_r.matB r) ^ k *ᵥ v) ≤
            C_h * weightedBPlus (P_r.matF r) P_r.t v) ∧
        (∀ v, ‖(P_r.matB r) ^ m *ᵥ v‖ ≤ st.t ^ N * ‖v‖) ∧
        (∀ v, ‖((P_r.matB r) ^ m * (1 - P_r.matK r)⁻¹) *ᵥ v‖ ≤ st.t ^ N * ‖v‖) := by
  let σ : ℝ := (1 + ρ) / 2
  have hσ : 0 < σ := by simp only [σ]; linarith
  have hσ1 : σ < 1 := by simp only [σ]; linarith
  have hl : 0 < -Real.log σ := neg_pos.2 (Real.log_neg hσ hσ1)
  let C₁ : ℝ := ((N + 13 : ℕ) : ℝ) / (-Real.log σ)
  have hC₁ : 0 < C₁ := div_pos (by positivity) hl
  let C_w : ℝ := wardC A_min M_G M_A M_r
  have hCw : 0 ≤ C_w := wardC_nonneg hAmin hMA hMr
  have hp := pLo_pos hcr hMA
  have hpH := pHi_nonneg hAmin hMr
  let X : ℝ := (C₁ * (1 + 2 * C_w) + (2 + C_w)) / pLo c_r M_A
  let C_h : ℝ := pHi A_min M_r / pLo c_r M_A * Real.exp X
  have hCh : 0 ≤ C_h := by positivity
  let X₅ : ℝ := 2 * rowC c_r A_min M_G M_A M_r + farC (4 * M_A ^ 2 / c_r ^ 2) (c_r / 48)
  have hrowC := rowC_nonneg (M_G := M_G) hcr hAmin hMA hMr
  have hX₅ : 0 ≤ X₅ := by
    have : 0 ≤ farC (4 * M_A ^ 2 / c_r ^ 2) (c_r / 48) := by unfold farC; positivity
    positivity
  let K₃ : ℝ := 8788 * (1 + 1 / (2 * (1 - σ)))
  have hK₃' : 0 ≤ 1 / (2 * (1 - σ)) := by
    have : 0 < 1 - σ := by linarith
    positivity
  have hK₃ : 0 < K₃ := by positivity
  let t₀ : ℝ := min 1 (min ((1 / (4 * |C_met| + 1)) ^ 2) (min (12 / c_r) (min (48 / c_r)
    (min (c_r / 192) (min ((1 - ρ) / 2 / (X₅ + 1)) (1 / K₃))))))
  have ht₀ : 0 < t₀ := by
    have h1 : 0 < 1 - ρ := by linarith
    simp only [t₀, lt_min_iff]
    exact ⟨one_pos, by positivity, by positivity, by positivity, by positivity, by positivity,
      by positivity⟩
  refine ⟨C_h, C₁, t₀, hCh, hC₁, ht₀, min_le_left _ _, ?_⟩
  intro L _ hL st ht hℓ hTT M_a htt hc hmet hUlog P_r r m
  simp only [t₀, le_min_iff] at htt
  obtain ⟨ht1, hmetC, h12, h48, h192, h5, h6⟩ := htt
  let ℓ : ℝ := Real.log (2 / st.t)
  have hℓ1 : 1 / 2 ≤ ℓ := log_two_div_ge ht ht1
  have htℓ : st.t * ℓ ≤ 2 := mul_log_two_div_le ht
  have hbr := stage_schur_bridge hL st ht hℓ hTT (fun i hi => lt_of_lt_of_le hc.hcr (hc.hr_im i hi))
  have hU_vec : (fun i : {x // x ∈ st.activeSet} => st.siteU i.1) = P_r.siteU r :=
    funext hbr.2.2.2.2.1
  have hUn := norm_nonneg (P_r.siteU r)
  have hUℓ : ‖P_r.siteU r‖ * ℓ ≤ 1 := by rw [← hU_vec]; exact hUlog
  have hU2 : ‖P_r.siteU r‖ ≤ 2 := by nlinarith
  have hr' : ∀ i, c_r ≤ (r i).im := fun i => hc.hr_im i.1 i.2
  have hAlo : ∀ i, A_min ≤ ‖P_r.siteA r i‖ := fun i => by
    rw [← hbr.2.2.2.1 i]; exact hc.hA_lo i.1 i.2
  have hAhi : ∀ i, ‖P_r.siteA r i‖ ≤ M_A := fun i => by
    rw [← hbr.2.2.2.1 i]; exact hc.hA_hi i.1 i.2
  have hGd : ∀ i, ‖P_r.matG r i i‖ ≤ M_G := fun i => by
    rw [← hbr.2.2.1 i i]; exact hc.hGdiag i.1 i.2
  have hrhi : ∀ i, ‖r i‖ ≤ M_r := fun i => hc.hr_hi i.1 i.2
  have hPt : P_r.t = st.t := rfl
  have hBop : Traces.OpNormLe (P_r.matB r) ρ := by
    have h := hc.hB_pre
    rw [hbr.2.2.2.2.2.2.1] at h; exact h
  have htilt : ∀ x : {x // x ∈ st.activeSet}, Traces.OpNormLe
      (Matrix.diagonal (fun i : {x // x ∈ st.activeSet} =>
          (Real.exp (st.t ^ 3 * (torusL1Dist L x.1 i.1 : ℝ)) : ℂ)) * P_r.matB r *
        Matrix.diagonal (fun i : {x // x ∈ st.activeSet} =>
          (Real.exp (-(st.t ^ 3 * (torusL1Dist L x.1 i.1 : ℝ))) : ℂ))) σ :=
    stage_tilted_cap hL st ht ht1 hℓ hTT hc (by rw [hU_vec]; exact hU2) hmet
      (metric_error_le ht ht1 hmetC)
      (by rw [le_div_iff₀ hcr] at h12; exact h12)
      (by rw [le_div_iff₀ hcr] at h48; linarith)
      (by nlinarith)
      (by
        have h1 : 0 < X₅ + 1 := by linarith
        rw [le_div_iff₀ h1] at h5
        change st.t * X₅ ≤ (1 - ρ) / 2
        nlinarith)
  have hS : ∀ i : {x // x ∈ st.activeSet}, ∑ k : {x // x ∈ st.activeSet},
      Real.exp (-(st.t ^ 3 * (torusL1Dist L k.1 i.1 : ℝ))) ≤ 8788 / st.t ^ 12 :=
    fun i => tilt_exp_sum_le st.activeSet ht ht1 i
  have hd0 : ∀ x : {x // x ∈ st.activeSet}, (torusL1Dist L x.1 x.1 : ℝ) = 0 := fun x => by
    rw [torusL1Dist_self, Nat.cast_zero]
  have hσm : σ ^ m ≤ st.t ^ (N + 13) := pow_ceil_log_le hσ hσ1 ht (N + 13)
  have hσm0 : 0 ≤ σ ^ m := by positivity
  have h6' : st.t * K₃ ≤ 1 := by rwa [le_div_iff₀ hK₃] at h6
  have hsmall : ∀ q : ℝ, 0 ≤ q → 8788 * q ≤ K₃ → σ ^ m * q * (8788 / st.t ^ 12) ≤ st.t ^ N := by
    intro q hq hqK
    calc σ ^ m * q * (8788 / st.t ^ 12) ≤ st.t ^ (N + 13) * q * (8788 / st.t ^ 12) := by gcongr
      _ = st.t ^ N * (st.t * (8788 * q)) := by
          rw [pow_add]; field_simp
      _ ≤ st.t ^ N * 1 := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact (mul_le_mul_of_nonneg_left hqK ht.le).trans h6'
      _ = st.t ^ N := mul_one _
  refine ⟨matF_row_le P_r r hcr hAmin hc.hMG hMA hMr hr' hAlo hAhi hGd hrhi hU2 ht1, ?_, ?_, ?_⟩
  · intro k hk v
    refine matB_pow_head_le P_r r hcr hAmin hc.hMG hMA hMr hr' hAlo hAhi hGd hrhi hU2 k ?_ v
    have hkm : (k : ℝ) ≤ C₁ * ℓ + 1 := by
      have h1 : (k : ℝ) ≤ m := by exact_mod_cast hk
      exact h1.trans (Nat.ceil_lt_add_one (by positivity)).le
    simp only [X]
    rw [div_mul_eq_mul_div]
    refine div_le_div_of_nonneg_right ?_ hp.le
    change (‖P_r.siteU r‖ + st.t * C_w) * k ≤ _
    have h1 : 0 ≤ ‖P_r.siteU r‖ + st.t * C_w := by positivity
    calc (‖P_r.siteU r‖ + st.t * C_w) * k ≤ (‖P_r.siteU r‖ + st.t * C_w) * (C₁ * ℓ + 1) :=
          mul_le_mul_of_nonneg_left hkm h1
      _ = C₁ * (‖P_r.siteU r‖ * ℓ + (st.t * ℓ) * C_w) + (‖P_r.siteU r‖ + st.t * C_w) := by ring
      _ ≤ C₁ * (1 + 2 * C_w) + (2 + 1 * C_w) := by gcongr
      _ = _ := by ring
  · intro v
    have h := mulVec_le_of_tilt ((P_r.matB r) ^ m)
      (fun i j : {x // x ∈ st.activeSet} => (torusL1Dist L i.1 j.1 : ℝ)) (β := st.t ^ 3) hσm0 hd0
      (fun x => tilted_pow_opNorm _ _ (htilt x) m) (by positivity) hS v
    refine h.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg v))
    have := hsmall 1 zero_le_one (by simp only [K₃]; linarith)
    rwa [mul_one] at this
  · intro v
    have hIK := isUnit_one_sub_matK P_r r hρ1 hBop
    have h := mulVec_le_of_tilt ((P_r.matB r) ^ m * (1 - P_r.matK r)⁻¹)
      (fun i j : {x // x ∈ st.activeSet} => (torusL1Dist L i.1 j.1 : ℝ)) (β := st.t ^ 3)
      (mul_nonneg hσm0 hK₃') hd0
      (fun x => tilted_tail_opNorm P_r r _ hσ1 hIK (htilt x) m) (by positivity) hS v
    exact h.trans (mul_le_mul_of_nonneg_right (hsmall _ hK₃' (by simp only [K₃]; linarith))
      (norm_nonneg v))

/-! ## 3. Estimate (6) -/

/-- **Estimate (6).** Bounded powers of the half-step derivative and one small power, with constants
fixed before the torus, the state and the energy. -/
theorem reset_power_bounds (c_r A_min M_G M_A M_r ρ C_met : ℝ) (hcr : 0 < c_r) (hAmin : 0 < A_min)
    (hMA : 0 ≤ M_A) (hMr : 0 ≤ M_r) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (N : ℕ) :
    ∃ C_L C₁ t₀ : ℝ, 0 ≤ C_L ∧ 0 < C₁ ∧ 0 < t₀ ∧ t₀ ≤ 1 ∧
      ∀ (L : ℕ) [NeZero L] (_ : 3 ≤ L) (st : GlobalStageState L) (ht : 0 < st.t)
        (hℓ : ∀ i ∈ st.activeSet, 0 < (st.site i).ℓ) (hTT : IsUnit (termBlockReal st).det) (M_a : ℝ),
        st.t ≤ t₀ → ResetCoords st c_r A_min M_G M_A M_a M_r ρ →
        (∀ x y : Torus3D L, (torusL1Dist L x y : ℝ) / 2 - C_met * st.t ^ (-(103 / 100 : ℝ)) ≤
          collapsedDist L st.terminalSet x y) →
        ‖fun i : {x // x ∈ st.activeSet} => st.siteU i.1‖ * Real.log (2 / st.t) ≤ 1 →
        let Lm := halfStepL (stageResetParams st ht hℓ hTT)
          (fun k : {x // x ∈ st.activeSet} => (st.site k.1).rExact)
        let m := ⌈C₁ * Real.log (2 / st.t)⌉₊
        (∀ j ≤ m, ∀ v, ‖Lm ^ j *ᵥ v‖ ≤ C_L * ‖v‖) ∧ (∀ v, ‖Lm ^ m *ᵥ v‖ ≤ st.t ^ N * ‖v‖) := by
  obtain ⟨C_h, C₁, t₀, hCh, hC₁, ht₀, ht₀1, H⟩ :=
    reset_uniform_powers c_r A_min M_G M_A M_r ρ C_met hcr hAmin hMA hMr hρ0 hρ1 (N + 1)
  have hq : 0 ≤ M_A / A_min := by positivity
  refine ⟨M_A / A_min * C_h, C₁, min t₀ (1 / (M_A / A_min + 1)), by positivity, hC₁,
    lt_min ht₀ (by positivity), (min_le_left _ _).trans ht₀1, ?_⟩
  intro L _ hL st ht hℓ hTT M_a htt hc hmet hUlog Lm m
  obtain ⟨_, h2, h3, _⟩ := H L hL st ht hℓ hTT M_a (htt.trans (min_le_left _ _)) hc hmet hUlog
  have hbr := stage_schur_bridge hL st ht hℓ hTT (fun i hi => lt_of_lt_of_le hc.hcr (hc.hr_im i hi))
  have hAlo : ∀ i, A_min ≤ ‖(stageResetParams st ht hℓ hTT).siteA
      (fun k : {x // x ∈ st.activeSet} => (st.site k.1).rExact) i‖ := fun i => by
    rw [← hbr.2.2.2.1 i]; exact hc.hA_lo i.1 i.2
  have hAhi : ∀ i, ‖(stageResetParams st ht hℓ hTT).siteA
      (fun k : {x // x ∈ st.activeSet} => (st.site k.1).rExact) i‖ ≤ M_A := fun i => by
    rw [← hbr.2.2.2.1 i]; exact hc.hA_hi i.1 i.2
  refine ⟨fun j hj v => halfStepL_pow_le _ _ hAmin hMA hCh hAlo hAhi j (fun w => (h2 j hj w).1) v,
    fun v => ?_⟩
  refine (halfStepL_pow_le _ _ hAmin hMA (by positivity) hAlo hAhi m h3 v).trans
    (mul_le_mul_of_nonneg_right ?_ (norm_nonneg v))
  have h4 := htt.trans (min_le_right _ _)
  rw [le_div_iff₀ (by positivity)] at h4
  calc M_A / A_min * st.t ^ (N + 1) = st.t ^ N * (st.t * (M_A / A_min)) := by ring
    _ ≤ st.t ^ N * 1 := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = st.t ^ N := mul_one _

/-! ## 4. The logarithmic inverse bound -/

/-- **Estimate (4), uniform.** There are `C₀, R_F, t₀`, depending only on the parameter bounds, such
that for every torus, horizon, energy and state the row sums of `F` are at most `R_F` and
`A (1 - K)⁻¹` is bounded by `C₀ log(2/t)` in `ℓ∞` and in `B₊`: the fields `hFrow`, `hP_linf` and
`hP_BPlus` of `ResetInputs`. -/
theorem reset_inverse_log (c_r A_min M_G M_A M_r ρ C_met : ℝ) (hcr : 0 < c_r) (hAmin : 0 < A_min)
    (hMA : 0 ≤ M_A) (hMr : 0 ≤ M_r) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    ∃ C₀ R_F t₀ : ℝ, 0 ≤ C₀ ∧ 0 ≤ R_F ∧ 0 < t₀ ∧ t₀ ≤ 1 ∧
      ∀ (L : ℕ) [NeZero L] (_ : 3 ≤ L) (st : GlobalStageState L) (_ : 0 < st.t)
        (_ : ∀ i ∈ st.activeSet, 0 < (st.site i).ℓ) (_ : IsUnit (termBlockReal st).det) (M_a : ℝ),
        st.t ≤ t₀ → ResetCoords st c_r A_min M_G M_A M_a M_r ρ →
        (∀ x y : Torus3D L, (torusL1Dist L x y : ℝ) / 2 - C_met * st.t ^ (-(103 / 100 : ℝ)) ≤
          collapsedDist L st.terminalSet x y) →
        ‖fun i : {x // x ∈ st.activeSet} => st.siteU i.1‖ * Real.log (2 / st.t) ≤ 1 →
        (∀ i : {x // x ∈ st.activeSet}, ∑ j : {x // x ∈ st.activeSet}, st.activeF i j ≤ R_F) ∧
        (∀ v : {x // x ∈ st.activeSet} → ℂ,
          ‖fun i => st.siteA i.1 * ((1 - st.activeK)⁻¹ *ᵥ v) i‖ ≤ resetCinv C₀ st.t * ‖v‖) ∧
        (∀ v : {x // x ∈ st.activeSet} → ℂ,
          weightedBPlus st.activeF st.t (fun i => st.siteA i.1 * ((1 - st.activeK)⁻¹ *ᵥ v) i) ≤
            resetCinv C₀ st.t * weightedBPlus st.activeF st.t v) := by
  obtain ⟨C_h, C₁, t₀, hCh, hC₁, ht₀, ht₀1, H⟩ :=
    reset_uniform_powers c_r A_min M_G M_A M_r ρ C_met hcr hAmin hMA hMr hρ0 hρ1 1
  let R_F : ℝ := rowC c_r A_min M_G M_A M_r
  have hRF : 0 ≤ R_F := rowC_nonneg hcr hAmin hMA hMr
  let C₀ : ℝ := M_A * ((1 / 2) * (C₁ + 2) * C_h + 2 * (Real.sqrt R_F + 1))
  refine ⟨C₀, R_F, t₀, by positivity, hRF, ht₀, ht₀1, ?_⟩
  intro L _ hL st ht hℓ hTT M_a htt hc hmet hUlog
  have ht1 := htt.trans ht₀1
  obtain ⟨h1, h2, _, h4⟩ := H L hL st ht hℓ hTT M_a htt hc hmet hUlog
  have hbr := stage_schur_bridge hL st ht hℓ hTT (fun i hi => lt_of_lt_of_le hc.hcr (hc.hr_im i hi))
  have hK := hbr.2.2.2.2.2.2.1
  have hF := hbr.2.2.2.2.2.2.2.1
  have hBop : Traces.OpNormLe ((stageResetParams st ht hℓ hTT).matB
      (fun k : {x // x ∈ st.activeSet} => (st.site k.1).rExact)) ρ := by
    have h := hc.hB_pre
    rw [hK] at h; exact h
  let ℓ : ℝ := Real.log (2 / st.t)
  have hℓ1 : 1 / 2 ≤ ℓ := log_two_div_ge ht ht1
  let m : ℕ := ⌈C₁ * ℓ⌉₊
  have hm : (m : ℝ) ≤ (C₁ + 2) * ℓ := by
    have := (Nat.ceil_lt_add_one (show 0 ≤ C₁ * ℓ by positivity)).le
    change (m : ℝ) ≤ C₁ * ℓ + 1 at this
    linarith
  have hinv := (stageResetParams st ht hℓ hTT).matInv_linf_and_BPlus_le _ hρ1 hBop m
    (by positivity : (0 : ℝ) ≤ st.t ^ 1) hRF h1 (fun j hj v => (h2 j hj.le v).1)
    (fun j hj v => (h2 j hj.le v).2) h4
  have hst : 0 < Real.sqrt st.t := Real.sqrt_pos.2 ht
  have hst1 : Real.sqrt st.t ≤ 1 := Real.sqrt_le_one.2 ht1
  have hsq : Real.sqrt st.t * Real.sqrt st.t = st.t := Real.mul_self_sqrt ht.le
  have htail : (Real.sqrt R_F / Real.sqrt st.t + 1) * st.t ^ 1 ≤ Real.sqrt R_F + 1 := by
    have h5 : (Real.sqrt R_F / Real.sqrt st.t + 1) * st.t ^ 1 =
        Real.sqrt R_F * Real.sqrt st.t + st.t := by
      rw [pow_one]; nth_rewrite 2 [← hsq]; nth_rewrite 5 [← hsq]; field_simp
    rw [h5]
    have := mul_le_mul_of_nonneg_left hst1 (Real.sqrt_nonneg R_F)
    linarith
  have hhead : (1 / 2) * (m : ℝ) * C_h ≤ (1 / 2) * (C₁ + 2) * C_h * ℓ := by
    have := mul_le_mul_of_nonneg_right hm hCh
    linarith
  have hsq1 : Real.sqrt R_F + 1 ≤ 2 * (Real.sqrt R_F + 1) * ℓ := by
    have : 0 ≤ Real.sqrt R_F + 1 := by positivity
    nlinarith
  have hC₀ : resetCinv C₀ st.t =
      M_A * ((1 / 2) * (C₁ + 2) * C_h * ℓ + 2 * (Real.sqrt R_F + 1) * ℓ) := by
    simp only [resetCinv, C₀, ℓ]; ring
  have hF0 : ∀ i j, 0 ≤ st.activeF i j := fun i j => by
    rw [hF]; exact ResetParams.matF_nonneg _ _ i j
  refine ⟨fun i => by rw [hF]; exact h1 i, fun v => ?_, fun v => ?_⟩
  · have h7 := hinv.2.1 v
    rw [← hK] at h7
    have h8 : (1 / 2) * (m : ℝ) * C_h + st.t ^ 1 ≤
        (1 / 2) * (C₁ + 2) * C_h * ℓ + 2 * (Real.sqrt R_F + 1) * ℓ := by
      rw [pow_one]; linarith [Real.sqrt_nonneg R_F]
    have h9 := h7.trans (mul_le_mul_of_nonneg_right h8 (norm_nonneg v))
    have hnn : 0 ≤ resetCinv C₀ st.t * ‖v‖ := by rw [hC₀]; positivity
    rw [pi_norm_le_iff_of_nonneg hnn]; intro i
    rw [norm_mul, hC₀, mul_assoc]
    exact mul_le_mul (hc.hA_hi i.1 i.2) ((norm_le_pi_norm _ i).trans h9) (norm_nonneg _) hMA
  · have h7 := hinv.2.2 v
    rw [← hK, ← hF] at h7
    have h8 : (1 / 2) * (m : ℝ) * C_h + (Real.sqrt R_F / Real.sqrt st.t + 1) * st.t ^ 1 ≤
        (1 / 2) * (C₁ + 2) * C_h * ℓ + 2 * (Real.sqrt R_F + 1) * ℓ := by linarith
    have h9 := h7.trans (mul_le_mul_of_nonneg_right h8 (weightedBPlus_nonneg _ _ _))
    rw [hC₀, mul_assoc]
    refine (weightedBPlus_mono_ptwise hF0 hMA (v := (1 - st.activeK)⁻¹ *ᵥ v) fun i => ?_).trans
      (mul_le_mul_of_nonneg_left h9 hMA)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hc.hA_hi i.1 i.2) (norm_nonneg _)

end

end Anderson3D.GapAReset2
