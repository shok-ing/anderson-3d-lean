import Anderson3D.GapCLegal

/-!
# Part C: `PreCommitCore`, the part of `PreCommitAnalytic` that does not mention the reset root

`PreCommitCore` has every field of `GapCLegal.PreCommitAnalytic` (verbatim) except the six fields
about the second-reset solution (`hz₂, hBP₂, hU_zero₂, hstored₂, hκ_post, hWdiag₂`).
`PreCommitCore.toAnalytic` puts them back. The six are proved in `GapAReset2Commit.lean`.
-/

namespace Anderson3D.GapAReset2

open Anderson3D Anderson3D.StageState Anderson3D.SweepReset Anderson3D.GapCLegal
open AndersonTools

noncomputable section

/-- Every field of `GapCLegal.PreCommitAnalytic` except the six fields about the reset root. -/
structure PreCommitCore (P : ScaleParams) (H : HorizonConfig P) (η : Torus3D H.L → Bool)
    (s : ℕ) (st : GlobalStageState H.L) (V F : Finset (Torus3D H.L))
    (c_r_pre C_r_pre A_min M_A : ℝ) where
  hTT_comm : IsUnit (termBlockReal (cst P.σ η st V F)).det
  M_A' : ℝ
  M_G : ℝ
  M_diag : ℝ
  ρ_comm : ℝ
  H_comm : ℝ
  C_sp_comm : ℝ
  c_broad_comm : ℝ
  C_broad_comm : ℝ
  D_sharp_comm : ℝ
  C_sharp_comm : ℝ
  θ₂ : ℝ
  ψ₂ : ℝ
  C₁ : ℝ
  C₂ : ℝ
  hcr12 : st.t * (c_r_pre / 2) ≤ 12
  hMA' : 0 ≤ M_A'
  hMG : 0 ≤ M_G
  hMdiag : 0 ≤ M_diag
  hHcomm : 0 ≤ H_comm
  hCsp_comm : 0 ≤ C_sp_comm
  hcb_comm : 0 < c_broad_comm
  hθ0 : 0 ≤ θ₂
  hθ4 : θ₂ / c_r_pre ≤ 1 / 4
  hψ0 : 0 ≤ ψ₂
  hC₁ : 0 < C₁
  hC₂ : 0 < C₂
  hGdiag_comm : ∀ i ∈ (cst P.σ η st V F).activeSet, ‖(cst P.σ η st V F).fullRes i i‖ ≤ M_G
  hr_margin : P.c_r ≤ c_r_pre - θ₂ ∧ C_r_pre + θ₂ ≤ P.C_r
  hA_margin : let L_A := 2 * P.M_aux + 2 * st.t * C_r_pre + st.t * θ₂
    L_A * θ₂ ≤ A_min / 2 ∧ P.c_A ≤ A_min - L_A * θ₂ ∧ M_A + L_A * θ₂ ≤ M_A' ∧ M_A' ≤ P.C_A
  hB_comm : Traces.OpNormLe (((1 : ℂ) / 2) • (1 + (cst P.σ η st V F).activeK)) ρ_comm
  hB_margin : let L_A := 2 * P.M_aux + 2 * st.t * C_r_pre + st.t * θ₂
    let C_G := Real.sqrt (M_G / c_r_pre)
    ρ_comm + (st.t * M_diag + (4 * (M_A + M_A') * L_A * C_G ^ 2 + 6 * M_A ^ 2 * C_G ^ 2 / c_r_pre) * θ₂) / 2 ≤ P.ρ_shift
  hH_in : ∀ i : {x // x ∈ (cst P.σ η st V F).activeSet},
    (cst P.σ η st V F).activeRowFourthSum i ≤ H_comm
  hH_margin : let L_A := 2 * P.M_aux + 2 * st.t * C_r_pre + st.t * θ₂
    let C_row := max (1 / A_min) M_G; let C_G := Real.sqrt (M_G / c_r_pre)
    let C_4 := M_A' * Real.sqrt (4 * C_G * C_row ^ 2 / c_r_pre)
    ((1 + (L_A / A_min) * θ₂) * H_comm ^ (1 / 4 : ℝ) + C_4 * st.t ^ (1 / 4 : ℝ) * ψ₂) ^ 4 ≤
      (3 / 4 : ℝ) * st.t ^ (1 + Freedman.deltaPar)
  hsp_comm : ∀ i ∈ (cst P.σ η st V F).activeSet, ∀ j ∈ (cst P.σ η st V F).activeSet, i ≠ j →
    (cst P.σ η st V F).activeOffDiagWnorm i j ≤
      C_sp_comm * (1 + (ResetGeom.torusLinfDist H.L i j : ℝ)) ^ (-Freedman.betaPar)
  hsp_near : let L_A := 2 * P.M_aux + 2 * st.t * C_r_pre + st.t * θ₂
    let C_row := max (1 / A_min) M_G; let C_G := Real.sqrt (M_G / c_r_pre)
    (1 + (L_A / A_min) * θ₂) * C_sp_comm + 4 * M_A' * C_G * C_row * st.t ^ (-3 * Freedman.betaPar) * ψ₂ ≤ P.C_sp
  hmet_far : P.C_met * st.t ^ (-(103 / 100 : ℝ)) ≤ (1 / 4 : ℝ) * st.t ^ (-3 : ℝ)
  hsp_far : M_A' * (4 / (st.t * (c_r_pre / 2))) * (384 / (c_r_pre * st.t)) *
    (6 / ((c_r_pre / 384) * st.t ^ (-2 : ℝ)) ^ 3) ≤ P.C_sp
  hbroad_comm : ∀ u : {x // x ∈ (cst P.σ η st V F).activeSet} → ℂ, (∑ i, u i = 0) →
    c_broad_comm * (Traces.vecNormSq u + st.t0 * st.t *
      TrialUpdates.torusInvLap H.L ((cst P.σ η st V F).zeroPadActive u)) ≤
        (cst P.σ η st V F).activeInvForm u ∧
    (cst P.σ η st V F).activeInvForm u ≤ C_broad_comm * (Traces.vecNormSq u + st.t0 * st.t *
      TrialUpdates.torusInvLap H.L ((cst P.σ η st V F).zeroPadActive u))
  hsharp_comm : ∀ u : {x // x ∈ (cst P.σ η st V F).activeSet} → ℂ, (∑ i, u i = 0) →
    (cst P.σ η st V F).activeInvForm u ≤ D_sharp_comm * (∑ i : {x // x ∈ (cst P.σ η st V F).activeSet},
      ((cst P.σ η st V F).siteP i.1)⁻¹ ^ 2 * ‖u i‖ ^ 2) +
      C_sharp_comm * st.t * TrialUpdates.torusInvLap H.L ((cst P.σ η st V F).zeroPadActive u)
  hD_nn : 0 ≤ D_sharp_comm
  hD_pre_slack : D_sharp_comm ≤ 1 + P.q * (H.clock s) ^ Freedman.kPar +
    C₁ * (H.clock s) ^ (Freedman.aStarPar / 2)
  hform_margin : let L_A := 2 * P.M_aux + 2 * st.t * C_r_pre + st.t * θ₂
    let ε_form := (5 + 12 * (C_r_pre / c_r_pre) ^ 2) * (θ₂ / c_r_pre)
    let ε_p := 2 * θ₂ / c_r_pre + 2 * L_A * θ₂ / A_min
    ε_form < 1 ∧ ε_p < 1 ∧ P.c_broad ≤ (1 + ε_form)⁻¹ * c_broad_comm ∧
      (1 - ε_form)⁻¹ * C_broad_comm ≤ P.C_broad ∧
      ((1 - ε_form)⁻¹ * (1 + ε_p) ^ 2 - 1) * D_sharp_comm ≤
        C₂ * (H.clock s) ^ (Freedman.sPar / 2) * Real.log (2 / H.clock s) ∧
      (1 - ε_form)⁻¹ * C_sharp_comm ≤ P.C_sharp
  ht_sweep : H.clock s ≤ (((P.q ^ Freedman.kPar - P.q) / 2) / C₁) ^
    ((Freedman.aStarPar / 2 - Freedman.kPar)⁻¹)
  ht_reset2 : let θ := (Freedman.sPar / 2 - Freedman.kPar) / 2
    H.clock s ≤ (((P.q ^ Freedman.kPar - P.q) / 2) / (C₂ * (2 ^ θ / θ))) ^ (θ⁻¹)

/-- Reassembly of `PreCommitAnalytic` from the core and the six reset fields. -/
def PreCommitCore.toAnalytic {P : ScaleParams} {H : HorizonConfig P} {η : Torus3D H.L → Bool}
    {s : ℕ} {st : GlobalStageState H.L} {V F : Finset (Torus3D H.L)}
    {c_r_pre C_r_pre A_min M_A : ℝ} (C : PreCommitCore P H η s st V F c_r_pre C_r_pre A_min M_A)
    (z₂ rStored₂ : {i // i ∈ (cst P.σ η st V F).activeSet} → ℂ)
    (hz₂ : ‖z₂‖ ≤ C.θ₂)
    (hBP₂ : ResetGeom.ResetParams.weightedBPlus (cst P.σ η st V F).activeF st.t z₂ ≤ C.ψ₂)
    (hU_zero₂ : ∀ (ht : 0 < (cst P.σ η st V F).t)
      (hℓ : ∀ i ∈ (cst P.σ η st V F).activeSet, 0 < ((cst P.σ η st V F).site i).ℓ)
      (hTT : IsUnit (termBlockReal (cst P.σ η st V F)).det),
      (stageResetParams (cst P.σ η st V F) ht hℓ hTT).siteU
        ((fun i => ((cst P.σ η st V F).site i.1).rExact) + z₂) = 0)
    (hstored₂ : ∀ i : {x // x ∈ (cst P.σ η st V F).activeSet},
      ‖rStored₂ i - (((cst P.σ η st V F).site i.1).rExact + z₂ i)‖ ≤ st.t ^ (5000 : ℕ))
    (hκ_post : ∀ i : {x // x ∈ (cst P.σ η st V F).activeSet},
      ((cst P.σ η st V F).site i.1).kind = .coupled →
      let κ := (((cst P.σ η st V F).site i.1).a : ℂ) + (((cst P.σ η st V F).site i.1).rExact + z₂ i)⁻¹
      P.c_κ ≤ -κ.im ∧ -κ.im ≤ P.C_κ ∧ ‖κ‖ ≤ P.C_κ)
    (hWdiag₂ : ∀ (ht : 0 < (cst P.σ η st V F).t)
      (hℓ : ∀ i ∈ (cst P.σ η st V F).activeSet, 0 < ((cst P.σ η st V F).site i).ℓ)
      (hTT : IsUnit (termBlockReal (cst P.σ η st V F)).det) (i : {x // x ∈ (cst P.σ η st V F).activeSet}),
      ‖((stageResetParams (cst P.σ η st V F) ht hℓ hTT).siteWdiag
          ((fun k => ((cst P.σ η st V F).site k.1).rExact) + z₂) i) ^ 2 -
        ((stageResetParams (cst P.σ η st V F) ht hℓ hTT).siteWdiag
          (fun k => ((cst P.σ η st V F).site k.1).rExact) i) ^ 2‖ ≤ C.M_diag) :
    PreCommitAnalytic P H η s st V F z₂ rStored₂ c_r_pre C_r_pre A_min M_A :=
  {
    hTT_comm := C.hTT_comm
    M_A' := C.M_A'
    M_G := C.M_G
    M_diag := C.M_diag
    ρ_comm := C.ρ_comm
    H_comm := C.H_comm
    C_sp_comm := C.C_sp_comm
    c_broad_comm := C.c_broad_comm
    C_broad_comm := C.C_broad_comm
    D_sharp_comm := C.D_sharp_comm
    C_sharp_comm := C.C_sharp_comm
    θ₂ := C.θ₂
    ψ₂ := C.ψ₂
    C₁ := C.C₁
    C₂ := C.C₂
    hcr12 := C.hcr12
    hMA' := C.hMA'
    hMG := C.hMG
    hMdiag := C.hMdiag
    hHcomm := C.hHcomm
    hCsp_comm := C.hCsp_comm
    hcb_comm := C.hcb_comm
    hθ0 := C.hθ0
    hθ4 := C.hθ4
    hψ0 := C.hψ0
    hC₁ := C.hC₁
    hC₂ := C.hC₂
    hz₂ := hz₂
    hBP₂ := hBP₂
    hU_zero₂ := hU_zero₂
    hstored₂ := hstored₂
    hGdiag_comm := C.hGdiag_comm
    hr_margin := C.hr_margin
    hA_margin := C.hA_margin
    hκ_post := hκ_post
    hWdiag₂ := hWdiag₂
    hB_comm := C.hB_comm
    hB_margin := C.hB_margin
    hH_in := C.hH_in
    hH_margin := C.hH_margin
    hsp_comm := C.hsp_comm
    hsp_near := C.hsp_near
    hmet_far := C.hmet_far
    hsp_far := C.hsp_far
    hbroad_comm := C.hbroad_comm
    hsharp_comm := C.hsharp_comm
    hD_nn := C.hD_nn
    hD_pre_slack := C.hD_pre_slack
    hform_margin := C.hform_margin
    ht_sweep := C.ht_sweep
    ht_reset2 := C.ht_reset2 }

end

end Anderson3D.GapAReset2
