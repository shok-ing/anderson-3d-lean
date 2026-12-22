import Anderson3D.GapAReset2Log
import Anderson3D.GapAReset2Commit

/-!
# `ResetInputs` with constants fixed before everything else

`C₀, R_F, K, t₀` depend only on numeric parameter bounds. They come before the scale parameters
(so before `σ`), the horizon, the energy and the state.

* `reset_inputs_uniform`: all of `ResetInputs`, with `C_inv = C₀ log(2/t)`, from the coordinate
  bounds, the collapsed metric bound, `K log(2/t) b ≤ 1` and `K log(2/t) ‖u‖ ≤ b`.
* `first_reset_inputs_uniform`: the same for a `PreResetCore`.
* `second_reset_inputs_uniform`: the same for a `PreCommitCore`.
-/

namespace Anderson3D.GapAReset2

open Anderson3D Anderson3D.StageState Anderson3D.SweepReset Anderson3D.GapCLegal
open AndersonTools
open scoped Matrix

noncomputable section

/-- Coordinate bounds may be weakened. -/
theorem ResetCoords.mono {L : ℕ} [NeZero L] {st : GlobalStageState L}
    {c_r A_min M_G M_A M_a M_r ρ c_r' A_min' M_G' M_A' M_a' M_r' ρ' : ℝ}
    (h : ResetCoords st c_r' A_min' M_G' M_A' M_a' M_r' ρ') (hcr : 0 < c_r) (hAmin : 0 < A_min)
    (h1 : c_r ≤ c_r') (h2 : A_min ≤ A_min') (h3 : M_G' ≤ M_G) (h4 : M_A' ≤ M_A) (h5 : M_a' ≤ M_a)
    (h6 : M_r' ≤ M_r) (h7 : ρ' ≤ ρ) (hρ : ρ < 1) :
    ResetCoords st c_r A_min M_G M_A M_a M_r ρ where
  hcr := hcr
  hAmin := hAmin
  hMG := h.hMG.trans h3
  hMA := h.hMA.trans h4
  hMa := h.hMa.trans h5
  hMr := h.hMr.trans h6
  hρ := hρ
  hr_im := fun i hi => h1.trans (h.hr_im i hi)
  hA_lo := fun i hi => h2.trans (h.hA_lo i hi)
  hA_hi := fun i hi => (h.hA_hi i hi).trans h4
  hGdiag := fun i hi => (h.hGdiag i hi).trans h3
  ha_hi := fun i hi => (h.ha_hi i hi).trans h5
  hr_hi := fun i hi => (h.hr_hi i hi).trans h6
  hB_pre := ⟨h.hB_pre.1.trans h7, fun v => (h.hB_pre.2 v).trans
    (mul_le_mul_of_nonneg_right h7 (Traces.vecNorm_nonneg v))⟩

/-- Upper bound of the Lipschitz constant in `ResetInputs.hcontr`. -/
def lipC (c_r A_min M_G M_A M_a M_r R_F : ℝ) : ℝ :=
  let C_row := max (1 / A_min) M_G; let C_G := Real.sqrt (M_G / c_r); let C_BP := Real.sqrt R_F + 1
  let M_a2 := 2 * M_a + 2 * M_r; let M_G' := M_G + 2 * C_G * C_row * C_BP * (M_r / 2)
  max (2 * M_a / A_min)
    (M_A * (C_G * (2 / c_r) * C_row * C_BP + 4 * C_G ^ 2 * (2 / c_r)) +
      M_a2 * (2 * C_G * C_row * C_BP + 4 * C_G ^ 2) + (2 * M_G' + 4 * C_G ^ 2 * (M_r / 2)))

/-- Upper bound of the remainder constant in `ResetInputs.habsorb`. -/
def absC (c_r A_min M_G M_A M_a M_r R_F : ℝ) : ℝ :=
  let C_row := max (1 / A_min) M_G; let C_G := Real.sqrt (M_G / c_r); let C_BP := Real.sqrt R_F + 1
  let M_a2 := 2 * M_a + 2 * M_r; let M_G' := M_G + 2 * C_G * C_row * C_BP * (M_r / 2)
  max (2 * M_a / A_min)
    (C_BP * (M_A * (C_G * (2 / c_r) * C_row) + M_a2 * (2 * C_G * C_row)) + M_G')

/-- The two constants of `ResetInputs` are at most `lipC` and `absC`. -/
lemma reset_consts_le {t c_r A_min M_G M_A M_a M_r R_F c_r' A_min' M_G' M_A' M_a' M_r' : ℝ}
    (ht : 0 < t) (ht1 : t ≤ 1) (hcr : 0 < c_r) (hAmin : 0 < A_min) (hMG : 0 ≤ M_G') (hMA : 0 ≤ M_A')
    (hMa : 0 ≤ M_a') (hMr : 0 ≤ M_r') (h1 : c_r ≤ c_r') (h1' : c_r' ≤ M_r) (h2 : A_min ≤ A_min')
    (h3 : M_G' ≤ M_G) (h4 : M_A' ≤ M_A) (h5 : M_a' ≤ M_a) (h6 : M_r' ≤ M_r) :
    (let C_row := max (1 / A_min') M_G'; let C_G := Real.sqrt (M_G' / c_r')
     let C_BP := Real.sqrt R_F + Real.sqrt t; let M_a2 := 2 * M_a' + 2 * t * M_r'
     let M_G'' := M_G' + 2 * C_G * C_row * C_BP * (c_r' / 2)
     max (2 * M_a' / A_min')
      (M_A' * (C_G * (2 / c_r') * C_row * C_BP + 4 * C_G ^ 2 * (2 / c_r')) +
        M_a2 * (2 * C_G * C_row * C_BP + 4 * C_G ^ 2) + t * (2 * M_G'' + 4 * C_G ^ 2 * (c_r' / 2)))) ≤
      lipC c_r A_min M_G M_A M_a M_r R_F ∧
    (let C_row := max (1 / A_min') M_G'; let C_G := Real.sqrt (M_G' / c_r')
     let C_BP := Real.sqrt R_F + Real.sqrt t; let M_a2 := 2 * M_a' + 2 * t * M_r'
     let M_G'' := M_G' + 2 * C_G * C_row * C_BP * (c_r' / 2)
     max (2 * M_a' / A_min')
      (C_BP * (M_A' * (C_G * (2 / c_r') * C_row) + M_a2 * (2 * C_G * C_row)) + t * M_G'')) ≤
      absC c_r A_min M_G M_A M_a M_r R_F := by
  have hcr' : 0 < c_r' := hcr.trans_le h1
  have hAmin' : 0 < A_min' := hAmin.trans_le h2
  have hMG' : 0 ≤ M_G := hMG.trans h3
  have hMA' : 0 ≤ M_A := hMA.trans h4
  have hMa' : 0 ≤ M_a := hMa.trans h5
  have hMr' : 0 ≤ M_r := hMr.trans h6
  have hrow : max (1 / A_min') M_G' ≤ max (1 / A_min) M_G :=
    max_le_max (one_div_le_one_div_of_le hAmin h2) h3
  have hrow0 : 0 ≤ max (1 / A_min') M_G' := hMG.trans (le_max_right _ _)
  have hG : Real.sqrt (M_G' / c_r') ≤ Real.sqrt (M_G / c_r) :=
    Real.sqrt_le_sqrt (div_le_div₀ hMG' h3 hcr h1)
  have hG0 := Real.sqrt_nonneg (M_G' / c_r')
  have hBP : Real.sqrt R_F + Real.sqrt t ≤ Real.sqrt R_F + 1 := by
    have := Real.sqrt_le_one.2 ht1; linarith
  have hBP0 : 0 ≤ Real.sqrt R_F + Real.sqrt t := by positivity
  have ha2 : 2 * M_a' + 2 * t * M_r' ≤ 2 * M_a + 2 * M_r := by
    have := mul_le_mul ht1 h6 hMr zero_le_one
    linarith
  have ha20 : 0 ≤ 2 * M_a' + 2 * t * M_r' := by positivity
  have hq : 2 / c_r' ≤ 2 / c_r := div_le_div_of_nonneg_left (by norm_num) hcr h1
  have hq0 : 0 ≤ 2 / c_r' := by positivity
  have hd : c_r' / 2 ≤ M_r / 2 := by linarith
  have hd0 : 0 ≤ c_r' / 2 := by positivity
  have hfst : 2 * M_a' / A_min' ≤ 2 * M_a / A_min :=
    div_le_div₀ (by positivity) (by linarith) hAmin h2
  unfold lipC absC
  dsimp only
  generalize max (1 / A_min') M_G' = a1 at *
  generalize max (1 / A_min) M_G = a2 at *
  generalize Real.sqrt (M_G' / c_r') = g1 at *
  generalize Real.sqrt (M_G / c_r) = g2 at *
  generalize Real.sqrt R_F + Real.sqrt t = p1 at *
  generalize Real.sqrt R_F + 1 = p2 at *
  generalize 2 * M_a' + 2 * t * M_r' = m1 at *
  generalize 2 * M_a + 2 * M_r = m2 at *
  generalize 2 / c_r' = q1 at *
  generalize 2 / c_r = q2 at *
  generalize c_r' / 2 = d1 at *
  generalize M_r / 2 = d2 at *
  have ha2' := hrow0.trans hrow
  have hg2 := hG0.trans hG
  have hp2 := hBP0.trans hBP
  have hm2 := ha20.trans ha2
  have hq2 := hq0.trans hq
  have hd2 := hd0.trans hd
  have hM : M_G' + 2 * g1 * a1 * p1 * d1 ≤ M_G + 2 * g2 * a2 * p2 * d2 := by gcongr
  have hM0 : 0 ≤ M_G' + 2 * g1 * a1 * p1 * d1 := by positivity
  constructor
  · refine max_le_max hfst (add_le_add (by gcongr) ?_)
    have h7 : 2 * (M_G' + 2 * g1 * a1 * p1 * d1) + 4 * g1 ^ 2 * d1 ≤
        2 * (M_G + 2 * g2 * a2 * p2 * d2) + 4 * g2 ^ 2 * d2 := by gcongr
    exact (mul_le_of_le_one_left (by positivity) ht1).trans h7
  · refine max_le_max hfst (add_le_add (by gcongr) ?_)
    exact (mul_le_of_le_one_left hM0 ht1).trans hM

/-- The scalar bookkeeping of the smallness conditions, with `K = 2 + k₁ + 2 k₂ + 6 k₃ + 6 k₄`. -/
lemma small_arith {k₁ k₂ k₃ k₄ ℓ b u : ℝ} (h1 : 0 ≤ k₁) (h2 : 0 ≤ k₂) (h3 : 0 ≤ k₃) (h4 : 0 ≤ k₄)
    (hℓ : 1 / 2 ≤ ℓ) (hb : 0 ≤ b) (hu : 0 ≤ u)
    (hKb : (2 + k₁ + 2 * k₂ + 6 * k₃ + 6 * k₄) * (ℓ * b) ≤ 1)
    (hKu : (2 + k₁ + 2 * k₂ + 6 * k₃ + 6 * k₄) * (ℓ * u) ≤ b) :
    u ≤ b ∧ u * ℓ ≤ 1 ∧ k₁ * (b / 2) ≤ 1 ∧ k₂ * (ℓ * u) ≤ b / 2 ∧ 6 * k₃ * (ℓ * b) ≤ 1 ∧
      6 * k₄ * (ℓ * b) ≤ 1 := by
  have hx : 0 ≤ ℓ * b := by positivity
  have hy : 0 ≤ ℓ * u := by positivity
  have hx2 : b / 2 ≤ ℓ * b := by
    have := mul_le_mul_of_nonneg_right hℓ hb
    linarith
  have hy2 : u / 2 ≤ ℓ * u := by
    have := mul_le_mul_of_nonneg_right hℓ hu
    linarith
  have hkx := mul_le_mul_of_nonneg_left hx2 h1
  rw [mul_comm u ℓ]
  generalize ℓ * b = x at *
  generalize ℓ * u = y at *
  have a1 := mul_nonneg h1 hx
  have a2 := mul_nonneg h2 hx
  have a3 := mul_nonneg h3 hx
  have a4 := mul_nonneg h4 hx
  have b1 := mul_nonneg h1 hy
  have b2 := mul_nonneg h2 hy
  have b3 := mul_nonneg h3 hy
  have b4 := mul_nonneg h4 hy
  have eb : (2 + k₁ + 2 * k₂ + 6 * k₃ + 6 * k₄) * x =
      2 * x + k₁ * x + 2 * (k₂ * x) + 6 * (k₃ * x) + 6 * (k₄ * x) := by ring
  have eu : (2 + k₁ + 2 * k₂ + 6 * k₃ + 6 * k₄) * y =
      2 * y + k₁ * y + 2 * (k₂ * y) + 6 * (k₃ * y) + 6 * (k₄ * y) := by ring
  rw [eb] at hKb
  rw [eu] at hKu
  refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩

/-- **`ResetInputs` with uniform constants.** `C₀, R_F, K, t₀` depend only on the parameter bounds;
the torus, the state and its own sharper bounds come afterwards. -/
theorem reset_inputs_uniform (c_r A_min M_G M_A M_a M_r ρ C_met : ℝ) (hcr : 0 < c_r)
    (hAmin : 0 < A_min) (hMA : 0 ≤ M_A) (hMa : 0 ≤ M_a) (hMr : 0 ≤ M_r) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    ∃ C₀ R_F K t₀ : ℝ, 1 ≤ C₀ ∧ 0 ≤ R_F ∧ 0 < K ∧ 0 < t₀ ∧ t₀ ≤ 1 ∧
      ∀ (L : ℕ) [NeZero L] (_ : 3 ≤ L) (st : GlobalStageState L) (_ : 0 < st.t)
        (_ : ∀ i ∈ st.activeSet, 0 < (st.site i).ℓ) (_ : IsUnit (termBlockReal st).det)
        (c_r' A_min' M_G' M_A' M_a' M_r' ρ' C_met' : ℝ), c_r ≤ c_r' → c_r' ≤ M_r → A_min ≤ A_min' →
        M_G' ≤ M_G → M_A' ≤ M_A → M_a' ≤ M_a → M_r' ≤ M_r → ρ' ≤ ρ → C_met' ≤ C_met → st.t ≤ t₀ →
        ResetCoords st c_r' A_min' M_G' M_A' M_a' M_r' ρ' →
        (∀ x y : Torus3D L, (ResetGeom.torusL1Dist L x y : ℝ) / 2 -
          C_met' * st.t ^ (-(103 / 100 : ℝ)) ≤ ResetGeom.collapsedDist L st.terminalSet x y) →
        ∀ b : ℝ, 0 < b → K * Real.log (2 / st.t) * b ≤ 1 →
          K * Real.log (2 / st.t) * ‖fun i : {x // x ∈ st.activeSet} => st.siteU i.1‖ ≤ b →
          ResetInputs st c_r' A_min' M_G' M_A' M_a' M_r' R_F b (resetCinv C₀ st.t) := by
  obtain ⟨C₀₀, R_F, t₀, hC₀₀, hRF, ht₀, ht₀1, H⟩ :=
    reset_inverse_log c_r A_min M_G M_A M_r ρ C_met hcr hAmin hMA hMr hρ0 hρ1
  let C₀ : ℝ := C₀₀ + 1
  have hC₀1 : 1 ≤ C₀ := by simp only [C₀]; linarith
  have hC₀ : 0 ≤ C₀ := by linarith
  let KL : ℝ := lipC c_r A_min M_G M_A M_a M_r R_F
  let KT : ℝ := absC c_r A_min M_G M_A M_a M_r R_F
  have hf : 0 ≤ 2 * M_a / A_min := by positivity
  have hKL : 0 ≤ KL := hf.trans (le_max_left _ _)
  have hKT : 0 ≤ KT := hf.trans (le_max_left _ _)
  let K : ℝ := 2 + 4 / c_r + 2 * C₀ + 6 * C₀ * (KL + KT)
  have hc4 : 0 < 4 / c_r := by positivity
  have hK : 0 < K := by positivity
  refine ⟨C₀, R_F, K, t₀, hC₀1, hRF, hK, ht₀, ht₀1, ?_⟩
  intro L _ hL st ht hℓ hTT c_r' A_min' M_G' M_A' M_a' M_r' ρ' C_met' h1 h1' h2 h3 h4 h5 h6 h7 h8 htt
    hc hmet b hb hKb hKu
  have ht1 := htt.trans ht₀1
  have hℓ1 := log_two_div_ge ht ht1
  have hCdef : resetCinv C₀ st.t = C₀ * Real.log (2 / st.t) := rfl
  have hCle : resetCinv C₀₀ st.t ≤ resetCinv C₀ st.t :=
    mul_le_mul_of_nonneg_right (by simp only [C₀]; linarith) (by linarith)
  have hun := norm_nonneg (fun i : {x // x ∈ st.activeSet} => st.siteU i.1)
  have hcL := reset_consts_le (R_F := R_F) ht ht1 hcr hAmin hc.hMG hc.hMA hc.hMa hc.hMr h1 h1' h2 h3
    h4 h5 h6
  generalize hu : ‖fun i : {x // x ∈ st.activeSet} => st.siteU i.1‖ = u at *
  generalize hℓd : Real.log (2 / st.t) = ℓ at *
  have hℓ0 : 0 < ℓ := by linarith
  have hC₀KL : 0 ≤ C₀ * KL := by positivity
  have hC₀KT : 0 ≤ C₀ * KT := by positivity
  have hKb' : (2 + 4 / c_r + 2 * C₀ + 6 * (C₀ * KL) + 6 * (C₀ * KT)) * (ℓ * b) ≤ 1 := by
    calc _ = K * ℓ * b := by simp only [K]; ring
      _ ≤ 1 := hKb
  have hKu' : (2 + 4 / c_r + 2 * C₀ + 6 * (C₀ * KL) + 6 * (C₀ * KT)) * (ℓ * u) ≤ b := by
    calc _ = K * ℓ * u := by simp only [K]; ring
      _ ≤ b := hKu
  obtain ⟨hub, huℓ, g1, hs, hbL, hbT⟩ :=
    small_arith hc4.le hC₀ hC₀KL hC₀KT hℓ1 hb.le hun hKb' hKu'
  have hbc : b ≤ c_r / 2 := by
    have g2 : 4 / c_r * (b / 2) = b / (c_r / 2) := by field_simp; norm_num
    rw [g2, div_le_one (by positivity)] at g1; exact g1
  have hc' := hc.mono hcr hAmin h1 h2 h3 h4 h5 h6 h7 hρ1
  have hmet' : ∀ x y : Torus3D L, (ResetGeom.torusL1Dist L x y : ℝ) / 2 -
      C_met * st.t ^ (-(103 / 100 : ℝ)) ≤ ResetGeom.collapsedDist L st.terminalSet x y := fun x y => by
    have := mul_le_mul_of_nonneg_right h8 (Real.rpow_nonneg ht.le (-(103 / 100 : ℝ)))
    linarith [hmet x y]
  obtain ⟨i1, i2, i3⟩ := H L hL st ht hℓ hTT M_a htt hc' hmet' (by rw [hu, hℓd]; exact huℓ)
  have hCnn : 0 ≤ resetCinv C₀ st.t := by rw [hCdef]; positivity
  have hsum : ∀ Q : ℝ, 0 ≤ C₀ * Q → 6 * (C₀ * Q) * (ℓ * b) ≤ 1 →
      C₀ * ℓ * Q * (u + b) ≤ 1 / 2 := by
    intro Q hQ hQb
    calc C₀ * ℓ * Q * (u + b) = C₀ * Q * ℓ * (u + b) := by ring
      _ ≤ C₀ * Q * ℓ * (b + b) := by gcongr
      _ = 2 * (C₀ * Q * (ℓ * b)) := by ring
      _ ≤ 1 / 2 := by linarith
  have hCℓ : 0 ≤ C₀ * ℓ := by positivity
  have hub0 : 0 ≤ u + b := add_nonneg hun hb.le
  have hs1 := hsum KL hC₀KL hbL
  have hs2 := hsum KT hC₀KT hbT
  exact {
    hRF := hRF
    hb := hb
    hbc := hbc.trans (by linarith)
    hCinv := hCnn
    hFrow := i1
    hP_linf := fun v => (i2 v).trans (mul_le_mul_of_nonneg_right hCle (norm_nonneg v))
    hP_BPlus := fun v => (i3 v).trans (mul_le_mul_of_nonneg_right hCle
      (ResetGeom.ResetParams.weightedBPlus_nonneg _ _ _))
    hcontr := by
      have h9 := hcL.1
      rw [hu, hCdef]
      dsimp only at h9 ⊢
      exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h9 hCℓ) hub0).trans hs1
    hself := by rw [hu, hCdef, mul_assoc]; exact hs
    habsorb := by
      have h9 := hcL.2
      rw [hu, hCdef]
      dsimp only at h9 ⊢
      exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h9 hCℓ) hub0).trans hs2 }

/-- **First reset.** `ResetInputs` for every `PreResetCore`, with constants fixed before the scale
parameters (so before `σ`), the horizon, the stage, the energy and the state. -/
theorem first_reset_inputs_uniform (c_r c_A M_G C_A M_aux C_r ρ C_met : ℝ) (hcr : 0 < c_r)
    (hcA : 0 < c_A) (hCA : 0 ≤ C_A) (hMa : 0 ≤ M_aux) (hCr : 0 ≤ C_r) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    ∃ C₀ R_F K t₀ : ℝ, 1 ≤ C₀ ∧ 0 ≤ R_F ∧ 0 < K ∧ 0 < t₀ ∧ t₀ ≤ 1 ∧
      ∀ (P : ScaleParams) (H : HorizonConfig P) (s : ℕ) (st : GlobalStageState H.L)
        (C : PreResetCore P H s st), c_r ≤ P.c_r → c_A ≤ P.c_A → P.C_A ≤ C_A → P.M_aux ≤ M_aux →
        P.C_r ≤ C_r → P.ρ_shift ≤ ρ → P.C_met ≤ C_met → C.M_G ≤ M_G → st.t ≤ t₀ →
        (∀ i ∈ st.activeSet, P.c_ell ≤ (st.site i).ℓ) →
        (∀ i ∈ st.activeSet, |(st.site i).a| ≤ P.M_aux) →
        ∀ b : ℝ, 0 < b → K * Real.log (2 / st.t) * b ≤ 1 →
          K * Real.log (2 / st.t) * ‖fun i : {x // x ∈ st.activeSet} => st.siteU i.1‖ ≤ b →
          ResetInputs st C.c_r_pre C.A_min C.M_G C.M_A P.M_aux C.C_r_pre R_F b
            (resetCinv C₀ st.t) := by
  obtain ⟨C₀, R_F, K, t₀, hC₀, hRF, hK, ht₀, ht₀1, H'⟩ :=
    reset_inputs_uniform c_r c_A M_G C_A M_aux C_r ρ C_met hcr hcA hCA hMa hCr hρ0 hρ1
  refine ⟨C₀, R_F, K, t₀, hC₀, hRF, hK, ht₀, ht₀1, ?_⟩
  intro P H s st C g1 g2 g3 g4 g5 g6 g7 g8 htt hell ha b hb hKb hKu
  have ht : 0 < st.t := C.ht_sw ▸ H.clock_pos (s + 1)
  have hθ := C.hθ0
  have hcp := C.hcr_pos
  have hcC := C.hcr_le
  have hCp : 0 < C.C_r_pre := by linarith
  have hMp := P.hMaux_pos
  have hLθ : 0 ≤ (2 * P.M_aux + 2 * st.t * C.C_r_pre + st.t * C.θ₁) * C.θ₁ := by positivity
  have hrm := C.hr_margin
  have hAm := C.hA_margin
  dsimp only at hAm
  have hρm : C.ρ_pre ≤ P.ρ_shift := by
    have hm := C.hB_margin
    dsimp only at hm
    have k3 := C.hMA
    have k4 := C.hMA'
    have k5 := C.hMdiag
    have hpos : 0 ≤ (st.t * C.M_diag + (4 * (C.M_A + C.M_A') *
        (2 * P.M_aux + 2 * st.t * C.C_r_pre + st.t * C.θ₁) * Real.sqrt (C.M_G / C.c_r_pre) ^ 2 +
        6 * C.M_A ^ 2 * Real.sqrt (C.M_G / C.c_r_pre) ^ 2 / C.c_r_pre) * C.θ₁) / 2 := by positivity
    linarith
  exact H' H.L (by have := H.hL_ge8; omega) st ht
    (fun i hi => lt_of_lt_of_le P.hcell_pos (hell i hi)) C.hTT_sw
    C.c_r_pre C.A_min C.M_G C.M_A P.M_aux C.C_r_pre C.ρ_pre P.C_met
    (by linarith [hrm.1]) (by linarith [hrm.2]) (by linarith [hAm.2.1]) g8
    (by linarith [hAm.2.2.1, hAm.2.2.2]) g4 (by linarith [hrm.2]) (hρm.trans g6) g7 htt
    (C.coords ha) C.hmetric_sw b hb hKb hKu

/-- **Second reset.** `ResetInputs` for every `PreCommitCore` on the commit state, with constants
fixed before the scale parameters, the horizon, the stage, the energy and the state. The collapsed
metric bound is that of the commit state. -/
theorem second_reset_inputs_uniform (c_r c_A M_G C_A M_aux C_r ρ C_met : ℝ) (hcr : 0 < c_r)
    (hcA : 0 < c_A) (hCA : 0 ≤ C_A) (hMa : 0 ≤ M_aux) (hCr : 0 ≤ C_r) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    ∃ C₀ R_F K t₀ : ℝ, 1 ≤ C₀ ∧ 0 ≤ R_F ∧ 0 < K ∧ 0 < t₀ ∧ t₀ ≤ 1 ∧
      ∀ (P : ScaleParams) (H : HorizonConfig P) (η : Torus3D H.L → Bool) (s : ℕ)
        (st : GlobalStageState H.L) (V F : Finset (Torus3D H.L)) (c_r_pre C_r_pre A_min M_A : ℝ)
        (C : PreCommitCore P H η s st V F c_r_pre C_r_pre A_min M_A), 0 < st.t → 0 < c_r_pre →
        c_r_pre ≤ C_r_pre → 0 < A_min → 0 ≤ M_A →
        c_r ≤ P.c_r → c_A ≤ P.c_A → P.C_A ≤ C_A → P.M_aux ≤ M_aux →
        P.C_r ≤ C_r → P.ρ_shift ≤ ρ → P.C_met ≤ C_met → C.M_G ≤ M_G → st.t ≤ t₀ →
        (∀ i ∈ (cst P.σ η st V F).activeSet, c_r_pre ≤ (st.site i).rExact.im ∧
          ‖(st.site i).rExact‖ ≤ C_r_pre) →
        (∀ i ∈ (cst P.σ η st V F).activeSet, A_min ≤ ‖st.siteA i‖ ∧ ‖st.siteA i‖ ≤ M_A) →
        (∀ i ∈ (cst P.σ η st V F).activeSet, |(st.site i).a| ≤ P.M_aux) →
        (∀ i ∈ (cst P.σ η st V F).activeSet, P.c_ell ≤ (st.site i).ℓ) →
        (∀ x y : Torus3D H.L, (ResetGeom.torusL1Dist H.L x y : ℝ) / 2 -
          P.C_met * st.t ^ (-(103 / 100 : ℝ)) ≤
            ResetGeom.collapsedDist H.L (cst P.σ η st V F).terminalSet x y) →
        ∀ b : ℝ, 0 < b → K * Real.log (2 / st.t) * b ≤ 1 →
          K * Real.log (2 / st.t) * ‖fun i : {x // x ∈ (cst P.σ η st V F).activeSet} =>
            (cst P.σ η st V F).siteU i.1‖ ≤ b →
          ResetInputs (cst P.σ η st V F) c_r_pre A_min C.M_G M_A P.M_aux C_r_pre R_F b
            (resetCinv C₀ st.t) := by
  obtain ⟨C₀, R_F, K, t₀, hC₀, hRF, hK, ht₀, ht₀1, H'⟩ :=
    reset_inputs_uniform c_r c_A M_G C_A M_aux C_r ρ C_met hcr hcA hCA hMa hCr hρ0 hρ1
  refine ⟨C₀, R_F, K, t₀, hC₀, hRF, hK, ht₀, ht₀1, ?_⟩
  intro P H η s st V F c_r_pre C_r_pre A_min M_A C ht hcp hcC hAp hMAp g1 g2 g3 g4 g5 g6 g7 g8 htt hr
    hA ha hell hmet b hb hKb hKu
  have hθ := C.hθ0
  have hCp : 0 < C_r_pre := by linarith
  have hMp := P.hMaux_pos
  have hLθ : 0 ≤ (2 * P.M_aux + 2 * st.t * C_r_pre + st.t * C.θ₂) * C.θ₂ := by positivity
  have hrm := C.hr_margin
  have hAm := C.hA_margin
  dsimp only at hAm
  have hρm : C.ρ_comm ≤ P.ρ_shift := by
    have hm := C.hB_margin
    dsimp only at hm
    have k4 := C.hMA'
    have k5 := C.hMdiag
    have hpos : 0 ≤ (st.t * C.M_diag + (4 * (M_A + C.M_A') *
        (2 * P.M_aux + 2 * st.t * C_r_pre + st.t * C.θ₂) * Real.sqrt (C.M_G / c_r_pre) ^ 2 +
        6 * M_A ^ 2 * Real.sqrt (C.M_G / c_r_pre) ^ 2 / c_r_pre) * C.θ₂) / 2 := by positivity
    linarith
  exact H' H.L (by have := H.hL_ge8; omega) (cst P.σ η st V F) ht
    (fun i hi => by
      rw [(StageTrans.applySimultaneousCommit_site_surv st P.σ η V F hi).2.2.2.2.1]
      exact lt_of_lt_of_le P.hcell_pos (hell i hi)) C.hTT_comm
    c_r_pre A_min C.M_G M_A P.M_aux C_r_pre C.ρ_comm P.C_met
    (by linarith [hrm.1]) (by linarith [hrm.2]) (by linarith [hAm.2.1]) g8
    (by linarith [hAm.2.2.1, hAm.2.2.2]) g4 (by linarith [hrm.2]) (hρm.trans g6) g7 htt
    (C.coords ht hcp hcC hAp hMAp hr hA ha) hmet b hb hKb hKu

end

end Anderson3D.GapAReset2
