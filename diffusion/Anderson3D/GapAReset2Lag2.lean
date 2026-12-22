import Anderson3D.GapAReset2Uniform

/-!
# The second reset from lag bounds on the commit state

`second_reset_inputs_of_lag`: `SecondResetInputs`, with the ball radius `1/(K log(2/t))`,
`θ₂ = 2 C_inv U₂` and `ψ₂ = 2 C_inv B₂`, where `U₂` and `B₂` bound the lag of the commit state in sup
norm and in `B₊`. The collapsed metric bound of the commit state is a visible hypothesis.
-/

namespace Anderson3D.GapAReset2

open Anderson3D Anderson3D.StageState Anderson3D.SweepReset Anderson3D.GapCLegal
open AndersonTools

noncomputable section

/-- **`SecondResetInputs` from lag bounds.** `C₀, R_F, K, t₀, C_D` depend only on numeric parameter
bounds and are fixed before the scale parameters, the horizon, the stage, the energy and the state. -/
theorem second_reset_inputs_of_lag (c_r c_A M_G C_A M_aux C_r ρ C_met c_ell : ℝ) (hcr : 0 < c_r)
    (hcA : 0 < c_A) (hCA : 0 ≤ C_A) (hMa : 0 ≤ M_aux) (hCr : 0 ≤ C_r) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hcell : 0 < c_ell) :
    ∃ C₀ R_F K t₀ C_D : ℝ, 1 ≤ C₀ ∧ 0 ≤ R_F ∧ 0 < K ∧ 0 < t₀ ∧ t₀ ≤ 1 ∧ 0 ≤ C_D ∧
      ∀ (P : ScaleParams) (H : HorizonConfig P) (η : Torus3D H.L → Bool) (s : ℕ)
        (st : GlobalStageState H.L) (V F : Finset (Torus3D H.L)) (c_r_pre C_r_pre A_min M_A : ℝ)
        (C : PreCommitCore P H η s st V F c_r_pre C_r_pre A_min M_A), 0 < st.t → 0 < c_r_pre →
        c_r_pre ≤ C_r_pre → 0 < A_min → 0 ≤ M_A →
        c_r ≤ P.c_r → c_A ≤ P.c_A → P.C_A ≤ C_A → P.M_aux ≤ M_aux →
        P.C_r ≤ C_r → P.ρ_shift ≤ ρ → P.C_met ≤ C_met → C.M_G ≤ M_G → c_ell ≤ P.c_ell → st.t ≤ t₀ →
        (∀ i ∈ (cst P.σ η st V F).activeSet, c_r_pre ≤ (st.site i).rExact.im ∧
          ‖(st.site i).rExact‖ ≤ C_r_pre) →
        (∀ i ∈ (cst P.σ η st V F).activeSet, A_min ≤ ‖st.siteA i‖ ∧ ‖st.siteA i‖ ≤ M_A) →
        (∀ i ∈ (cst P.σ η st V F).activeSet, |(st.site i).a| ≤ P.M_aux) →
        (∀ i ∈ (cst P.σ η st V F).activeSet, P.c_ell ≤ (st.site i).ℓ) →
        (∀ x y : Torus3D H.L, (ResetGeom.torusL1Dist H.L x y : ℝ) / 2 -
          P.C_met * st.t ^ (-(103 / 100 : ℝ)) ≤
            ResetGeom.collapsedDist H.L (cst P.σ η st V F).terminalSet x y) →
        ∀ U₂ B₂ : ℝ,
        ‖fun i : {x // x ∈ (cst P.σ η st V F).activeSet} => (cst P.σ η st V F).siteU i.1‖ ≤ U₂ →
        ResetGeom.ResetParams.weightedBPlus (cst P.σ η st V F).activeF st.t
          (fun i => (cst P.σ η st V F).siteU i.1) ≤ B₂ →
        (K * Real.log (2 / st.t)) ^ 2 * U₂ ≤ 1 →
        C.θ₂ = 2 * resetCinv C₀ st.t * U₂ → C.ψ₂ = 2 * resetCinv C₀ st.t * B₂ → C.θ₂ ≤ 1 →
        C_D * C.θ₂ ≤ C.M_diag →
        ∀ c_κ₀ C_κ₀ : ℝ, P.c_κ ≤ c_κ₀ - 2 * C.θ₂ / c_r_pre ^ 2 →
        C_κ₀ + 2 * C.θ₂ / c_r_pre ^ 2 ≤ P.C_κ →
        SecondResetInputs C R_F (1 / (K * Real.log (2 / st.t))) (resetCinv C₀ st.t) c_κ₀ C_κ₀ := by
  obtain ⟨C₀, R_F, K, t₀, hC₀, hRF, hK, ht₀, ht₀1, H'⟩ :=
    second_reset_inputs_uniform c_r c_A M_G C_A M_aux C_r ρ C_met hcr hcA hCA hMa hCr hρ0 hρ1
  refine ⟨C₀, R_F, K, t₀, (1 / c_ell + 1) * ((2 * C_r + 1) / c_ell + 1), hC₀, hRF, hK, ht₀, ht₀1,
    by positivity, ?_⟩
  intro P H η s st V F c_r_pre C_r_pre A_min M_A C ht hcp hcC hAp hMAp g1 g2 g3 g4 g5 g6 g7 g8 g9 htt
    hr hA ha hell hmet U₂ B₂ hU hB hsm hθeq hψeq hθ1 hMd c_κ₀ C_κ₀ hκlo hκhi
  have hℓ := log_two_div_ge ht (htt.trans ht₀1)
  have hKℓ : 0 < K * Real.log (2 / st.t) := mul_pos hK (by linarith)
  have hCi1 : 1 ≤ 2 * resetCinv C₀ st.t := by
    have := mul_le_mul hC₀ hℓ (by norm_num) (by linarith)
    unfold resetCinv; linarith
  let u : ℝ := ‖fun i : {x // x ∈ (cst P.σ η st V F).activeSet} => (cst P.σ η st V F).siteU i.1‖
  have hu0 : 0 ≤ u := norm_nonneg _
  have hU0 : 0 ≤ U₂ := hu0.trans hU
  refine {
    inputs := H' P H η s st V F c_r_pre C_r_pre A_min M_A C ht hcp hcC hAp hMAp g1 g2 g3 g4 g5 g6 g7
      g8 htt hr hA ha hell hmet (1 / (K * Real.log (2 / st.t))) (by positivity)
      (by rw [mul_one_div, div_self hKℓ.ne']) ?_
    hθ := by rw [hθeq]; exact mul_le_mul_of_nonneg_left hU (by linarith)
    hψ := by rw [hψeq]; exact mul_le_mul_of_nonneg_left hB (by linarith)
    hMd := ?_
    hκ_lo := hκlo
    hκ_hi := hκhi }
  · rw [le_div_iff₀ hKℓ]
    calc _ = (K * Real.log (2 / st.t)) ^ 2 * u := by simp only [u]; ring
      _ ≤ (K * Real.log (2 / st.t)) ^ 2 * U₂ := mul_le_mul_of_nonneg_left hU (sq_nonneg _)
      _ ≤ 1 := hsm
  · change (C.θ₂ / P.c_ell + u) * ((2 * C_r_pre + C.θ₂) / P.c_ell + u) ≤ C.M_diag
    have hθ0 := C.hθ0
    have huθ : u ≤ C.θ₂ := by
      rw [hθeq]; exact hU.trans (le_mul_of_one_le_left hU0 hCi1)
    have hCrp : C_r_pre ≤ C_r := by linarith [C.hr_margin.2]
    have hCrp0 : 0 ≤ C_r_pre := by linarith
    have hPc : 0 < P.c_ell := P.hcell_pos
    refine le_trans ?_ hMd
    calc (C.θ₂ / P.c_ell + u) * ((2 * C_r_pre + C.θ₂) / P.c_ell + u)
        ≤ (C.θ₂ / c_ell + C.θ₂) * ((2 * C_r + 1) / c_ell + 1) := by
          have e1 : C.θ₂ / P.c_ell ≤ C.θ₂ / c_ell := by gcongr
          have e2 : (2 * C_r_pre + C.θ₂) / P.c_ell ≤ (2 * C_r + 1) / c_ell := by gcongr
          exact mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
      _ = _ := by ring

end

end Anderson3D.GapAReset2
