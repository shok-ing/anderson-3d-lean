import Anderson3D.GapALegal

/-!
# Part A: `PreResetCore`, the part of `PreResetAnalytic` that does not mention the reset root

`PreResetCore P H s st_sweep` has every field of `GapALegal.PreResetAnalytic` (verbatim) except
the six fields about the first-reset solution (`hz₁, hBP₁, hU_zero₁, hstored₁, hκ_post,
hWdiag`). `PreResetCore.toAnalytic` puts them back. The six are proved in `GapAReset2.lean`.
-/

namespace Anderson3D.GapAReset2

open Anderson3D Anderson3D.StageState Anderson3D.SweepReset
open AndersonTools

noncomputable section

/-- Every field of `GapALegal.PreResetAnalytic` except the six fields about the reset root. -/
structure PreResetCore (P : ScaleParams) (H : HorizonConfig P) (s : ℕ)
    (st_sweep : GlobalStageState H.L) where
  hstage_sw : st_sweep.stage = s + 1
  ht_sw : st_sweep.t = H.clock (s + 1)
  ht0_sw : st_sweep.t0 = H.clock 0
  hE_sw : st_sweep.E ∈ Set.Ioo P.u P.v
  hmetric_sw : ∀ x y : Torus3D H.L, (ResetGeom.torusL1Dist H.L x y : ℝ) / 2 -
    P.C_met * st_sweep.t ^ (-(103 / 100 : ℝ)) ≤ ResetGeom.collapsedDist H.L st_sweep.terminalSet x y
  hfrac_sw : H.L ^ 3 ≤ 2 * st_sweep.activeSet.card
  hTT_sw : IsUnit (termBlockReal st_sweep).det
  c_r_pre : ℝ
  C_r_pre : ℝ
  A_min : ℝ
  M_A : ℝ
  M_A' : ℝ
  M_G : ℝ
  M_diag : ℝ
  ρ_pre : ℝ
  H_pre : ℝ
  C_sp_pre : ℝ
  c_broad_pre : ℝ
  C_broad_pre : ℝ
  D_sharp_pre : ℝ
  C_sharp_pre : ℝ
  D_pre1 : ℝ
  C_s_pre1 : ℝ
  θ₁ : ℝ
  ψ₁ : ℝ
  hcr_pos : 0 < c_r_pre
  hcr_le : c_r_pre ≤ C_r_pre
  hcr12 : st_sweep.t * (c_r_pre / 2) ≤ 12
  hAmin : 0 < A_min
  hMA : 0 ≤ M_A
  hMA' : 0 ≤ M_A'
  hMG : 0 ≤ M_G
  hMdiag : 0 ≤ M_diag
  hHpre : 0 ≤ H_pre
  hCsp_pre : 0 ≤ C_sp_pre
  hcb_pre : 0 < c_broad_pre
  hθ0 : 0 ≤ θ₁
  hθ4 : θ₁ / c_r_pre ≤ 1 / 4
  hψ0 : 0 ≤ ψ₁
  hr_pre : ∀ i ∈ st_sweep.activeSet, c_r_pre ≤ (st_sweep.site i).rExact.im ∧
    (st_sweep.site i).rExact.im ≤ C_r_pre ∧ ‖(st_sweep.site i).rExact‖ ≤ C_r_pre
  hA_pre : ∀ i ∈ st_sweep.activeSet, A_min ≤ ‖st_sweep.siteA i‖ ∧ ‖st_sweep.siteA i‖ ≤ M_A ∧
    ‖st_sweep.siteA i - 1‖ ≤ 1 / 3 - (2 * P.M_aux + 2 * st_sweep.t * C_r_pre + st_sweep.t * θ₁) * θ₁
  hGdiag : ∀ i ∈ st_sweep.activeSet, ‖st_sweep.fullRes i i‖ ≤ M_G
  hr_margin : P.c_r ≤ c_r_pre - θ₁ ∧ C_r_pre + θ₁ ≤ P.C_r
  hA_margin : let L_A := 2 * P.M_aux + 2 * st_sweep.t * C_r_pre + st_sweep.t * θ₁
    L_A * θ₁ ≤ A_min / 2 ∧ P.c_A ≤ A_min - L_A * θ₁ ∧ M_A + L_A * θ₁ ≤ M_A' ∧ M_A' ≤ P.C_A
  hB_pre : Traces.OpNormLe (((1 : ℂ) / 2) • (1 + st_sweep.activeK)) ρ_pre
  hB_margin : let L_A := 2 * P.M_aux + 2 * st_sweep.t * C_r_pre + st_sweep.t * θ₁
    let C_G := Real.sqrt (M_G / c_r_pre)
    ρ_pre + (st_sweep.t * M_diag + (4 * (M_A + M_A') * L_A * C_G ^ 2 + 6 * M_A ^ 2 * C_G ^ 2 / c_r_pre) * θ₁) / 2 ≤ P.ρ_shift
  hH_in : ∀ i : {x // x ∈ st_sweep.activeSet}, st_sweep.activeRowFourthSum i ≤ H_pre
  hH_margin : let L_A := 2 * P.M_aux + 2 * st_sweep.t * C_r_pre + st_sweep.t * θ₁
    let C_row := max (1 / A_min) M_G; let C_G := Real.sqrt (M_G / c_r_pre)
    let C_4 := M_A' * Real.sqrt (4 * C_G * C_row ^ 2 / c_r_pre)
    ((1 + (L_A / A_min) * θ₁) * H_pre ^ (1 / 4 : ℝ) + C_4 * st_sweep.t ^ (1 / 4 : ℝ) * ψ₁) ^ 4 ≤
      (3 / 4 : ℝ) * st_sweep.t ^ (1 + Freedman.deltaPar)
  hsp_pre : ∀ i ∈ st_sweep.activeSet, ∀ j ∈ st_sweep.activeSet, i ≠ j →
    st_sweep.activeOffDiagWnorm i j ≤ C_sp_pre * (1 + (ResetGeom.torusLinfDist H.L i j : ℝ)) ^ (-Freedman.betaPar)
  hsp_near : let L_A := 2 * P.M_aux + 2 * st_sweep.t * C_r_pre + st_sweep.t * θ₁
    let C_row := max (1 / A_min) M_G; let C_G := Real.sqrt (M_G / c_r_pre)
    (1 + (L_A / A_min) * θ₁) * C_sp_pre + 4 * M_A' * C_G * C_row * st_sweep.t ^ (-3 * Freedman.betaPar) * ψ₁ ≤ P.C_sp
  hmet_far : P.C_met * st_sweep.t ^ (-(103 / 100 : ℝ)) ≤ (1 / 4 : ℝ) * st_sweep.t ^ (-3 : ℝ)
  hsp_far : M_A' * (4 / (st_sweep.t * (c_r_pre / 2))) * (384 / (c_r_pre * st_sweep.t)) *
    (6 / ((c_r_pre / 384) * st_sweep.t ^ (-2 : ℝ)) ^ 3) ≤ P.C_sp
  hbroad_pre : ∀ u : {x // x ∈ st_sweep.activeSet} → ℂ, (∑ i, u i = 0) →
    c_broad_pre * (Traces.vecNormSq u + st_sweep.t0 * st_sweep.t * TrialUpdates.torusInvLap H.L (st_sweep.zeroPadActive u)) ≤ st_sweep.activeInvForm u ∧
    st_sweep.activeInvForm u ≤ C_broad_pre * (Traces.vecNormSq u + st_sweep.t0 * st_sweep.t * TrialUpdates.torusInvLap H.L (st_sweep.zeroPadActive u))
  hsharp_pre : ∀ u : {x // x ∈ st_sweep.activeSet} → ℂ, (∑ i, u i = 0) →
    st_sweep.activeInvForm u ≤ D_sharp_pre * (∑ i : {x // x ∈ st_sweep.activeSet}, (st_sweep.siteP i.1)⁻¹ ^ 2 * ‖u i‖ ^ 2) +
      C_sharp_pre * st_sweep.t * TrialUpdates.torusInvLap H.L (st_sweep.zeroPadActive u)
  hDsharp_nn : 0 ≤ D_sharp_pre
  hform_margin : let L_A := 2 * P.M_aux + 2 * st_sweep.t * C_r_pre + st_sweep.t * θ₁
    let ε_form := (5 + 12 * (C_r_pre / c_r_pre) ^ 2) * (θ₁ / c_r_pre)
    let ε_p := 2 * θ₁ / c_r_pre + 2 * L_A * θ₁ / A_min
    ε_form < 1 ∧ ε_p < 1 ∧ P.c_broad ≤ (1 + ε_form)⁻¹ * c_broad_pre ∧ (1 - ε_form)⁻¹ * C_broad_pre ≤ P.C_broad ∧
    (1 - ε_form)⁻¹ * (1 + ε_p) ^ 2 * D_sharp_pre ≤ D_pre1 ∧ D_pre1 ≤ 1 + st_sweep.t ^ Freedman.kPar ∧
    (1 - ε_form)⁻¹ * C_sharp_pre ≤ C_s_pre1 ∧ C_s_pre1 ≤ P.C_sharp

/-- Reassembly of `PreResetAnalytic` from the core and the six reset fields. -/
def PreResetCore.toAnalytic {P : ScaleParams} {H : HorizonConfig P} {s : ℕ}
    {st_sweep : GlobalStageState H.L} (C : PreResetCore P H s st_sweep)
    (z₁ rStored₁ : {i // i ∈ st_sweep.activeSet} → ℂ)
    (hz₁ : ‖z₁‖ ≤ C.θ₁)
    (hBP₁ : ResetGeom.ResetParams.weightedBPlus st_sweep.activeF st_sweep.t z₁ ≤ C.ψ₁)
    (hU_zero₁ : ∀ (ht : 0 < st_sweep.t) (hℓ : ∀ i ∈ st_sweep.activeSet, 0 < (st_sweep.site i).ℓ)
      (hTT : IsUnit (termBlockReal st_sweep).det),
      (stageResetParams st_sweep ht hℓ hTT).siteU ((fun i => (st_sweep.site i.1).rExact) + z₁) = 0)
    (hstored₁ : ∀ i : {x // x ∈ st_sweep.activeSet},
      ‖rStored₁ i - ((st_sweep.site i.1).rExact + z₁ i)‖ ≤ st_sweep.t ^ (5000 : ℕ))
    (hκ_post : ∀ i : {x // x ∈ st_sweep.activeSet}, (st_sweep.site i.1).kind = .coupled →
      let κ := ((st_sweep.site i.1).a : ℂ) + ((st_sweep.site i.1).rExact + z₁ i)⁻¹
      P.c_κ ≤ -κ.im ∧ -κ.im ≤ P.C_κ ∧ ‖κ‖ ≤ P.C_κ)
    (hWdiag : ∀ (ht : 0 < st_sweep.t) (hℓ : ∀ i ∈ st_sweep.activeSet, 0 < (st_sweep.site i).ℓ)
      (hTT : IsUnit (termBlockReal st_sweep).det) (i : {x // x ∈ st_sweep.activeSet}),
      ‖((stageResetParams st_sweep ht hℓ hTT).siteWdiag
          ((fun k => (st_sweep.site k.1).rExact) + z₁) i) ^ 2 -
        ((stageResetParams st_sweep ht hℓ hTT).siteWdiag (fun k => (st_sweep.site k.1).rExact) i) ^ 2‖
        ≤ C.M_diag) :
    GapALegal.PreResetAnalytic P H s st_sweep z₁ rStored₁ :=
  {
    hstage_sw := C.hstage_sw
    ht_sw := C.ht_sw
    ht0_sw := C.ht0_sw
    hE_sw := C.hE_sw
    hmetric_sw := C.hmetric_sw
    hfrac_sw := C.hfrac_sw
    hTT_sw := C.hTT_sw
    c_r_pre := C.c_r_pre
    C_r_pre := C.C_r_pre
    A_min := C.A_min
    M_A := C.M_A
    M_A' := C.M_A'
    M_G := C.M_G
    M_diag := C.M_diag
    ρ_pre := C.ρ_pre
    H_pre := C.H_pre
    C_sp_pre := C.C_sp_pre
    c_broad_pre := C.c_broad_pre
    C_broad_pre := C.C_broad_pre
    D_sharp_pre := C.D_sharp_pre
    C_sharp_pre := C.C_sharp_pre
    D_pre1 := C.D_pre1
    C_s_pre1 := C.C_s_pre1
    θ₁ := C.θ₁
    ψ₁ := C.ψ₁
    hcr_pos := C.hcr_pos
    hcr_le := C.hcr_le
    hcr12 := C.hcr12
    hAmin := C.hAmin
    hMA := C.hMA
    hMA' := C.hMA'
    hMG := C.hMG
    hMdiag := C.hMdiag
    hHpre := C.hHpre
    hCsp_pre := C.hCsp_pre
    hcb_pre := C.hcb_pre
    hθ0 := C.hθ0
    hθ4 := C.hθ4
    hψ0 := C.hψ0
    hz₁ := hz₁
    hBP₁ := hBP₁
    hU_zero₁ := hU_zero₁
    hstored₁ := hstored₁
    hr_pre := C.hr_pre
    hA_pre := C.hA_pre
    hGdiag := C.hGdiag
    hr_margin := C.hr_margin
    hA_margin := C.hA_margin
    hκ_post := hκ_post
    hWdiag := hWdiag
    hB_pre := C.hB_pre
    hB_margin := C.hB_margin
    hH_in := C.hH_in
    hH_margin := C.hH_margin
    hsp_pre := C.hsp_pre
    hsp_near := C.hsp_near
    hmet_far := C.hmet_far
    hsp_far := C.hsp_far
    hbroad_pre := C.hbroad_pre
    hsharp_pre := C.hsharp_pre
    hDsharp_nn := C.hDsharp_nn
    hform_margin := C.hform_margin }

end

end Anderson3D.GapAReset2
