import Anderson3D.GapALegalNext
import Anderson3D.MasterRepair2Buffered

/-!
# Part C: legality of the commit + second reset (first part)

The commit-side analogue of `GapALegal` / `GapALegalNext`. This file holds the non-analytic
reductions:

* `BufNested`, `legal_bufP_of_nested`: buffered legality at an inner level `Bi k` gives legality
  over `bufP Bo hO k` when `Bi k` is nested inside `Bo k`. This is the input side of the agreed
  two-level run `Buf s → sweep → BufMid (s+1) → commit → Buf (s+1)`.
* `PreCommitAnalytic`: the hypotheses of `StageTrans.secondReset_legalStageBoundary` left after
  removing the coordinate inputs `hr_comm`, `hA_comm` (restated on the pre-commit state,
  since survivors keep `r` and `A`), the geometry `hmetric_comm`, `hfrac_comm`, and the
  positivity facts `hcr_pos, hcr_le, hAmin, hMA`.
* `commit_legal_of_analytic`: `stage = s + 1 ∧ LegalStageBoundary` of the second-reset state.

The two-level buffered output, the metric slack and the `CommitStepData` constructor are
in the modules `GapCLegalNext`, `GapCLegalNextCommit` and `GapCLegalNextCore`.
-/

namespace Anderson3D.GapCLegal

open Anderson3D Anderson3D.StageState Anderson3D.SweepReset Anderson3D.GapALegal
open AndersonTools

noncomputable section

/-- The commit state `applySimultaneousCommit st σ η V F`. -/
abbrev cst {L : ℕ} [NeZero L] (σ : ℝ) (η : Torus3D L → Bool) (st : GlobalStageState L)
    (V F : Finset (Torus3D L)) : GlobalStageState L :=
  StageTrans.applySimultaneousCommit st σ η V F

/-- The second-reset state (the `st_next` of `CommitStepData.hlegal`). -/
abbrev nst {L : ℕ} [NeZero L] (σ : ℝ) (η : Torus3D L → Bool) (st : GlobalStageState L)
    (V F : Finset (Torus3D L)) (z₂ rStored₂ : {i // i ∈ (cst σ η st V F).activeSet} → ℂ) :
    GlobalStageState L :=
  updateActiveR (cst σ η st V F) (fun i => ((cst σ η st V F).site i.1).rExact + z₂ i) rStored₂

/-! ## 1. Nested buffers -/

/-- `Bi k` is nested inside `Bo k` (every interval of `Bi k` inside that of `Bo k`). -/
structure BufNested {P : ScaleParams} {H : HorizonConfig P} (Bi Bo : StageBuffers P H) (k : ℕ) :
    Prop where
  c_r : Bo.c_r k ≤ Bi.c_r k
  C_r : Bi.C_r k ≤ Bo.C_r k
  c_A : Bo.c_A k ≤ Bi.c_A k
  C_A : Bi.C_A k ≤ Bo.C_A k
  A1 : Bi.A1 k ≤ Bo.A1 k
  M_aux : Bi.M_aux k ≤ Bo.M_aux k
  c_κ : Bo.c_κ k ≤ Bi.c_κ k
  C_κ : Bi.C_κ k ≤ Bo.C_κ k
  C_sp : Bi.C_sp k ≤ Bo.C_sp k
  c_broad : Bo.c_broad k ≤ Bi.c_broad k
  C_broad : Bi.C_broad k ≤ Bo.C_broad k

/-- Buffered legality at level `Bi k` is legality over `bufP Bo k` when `Bi k ⊆ Bo k`. -/
theorem legal_bufP_of_nested {P : ScaleParams} {H : HorizonConfig P} {Bi Bo : StageBuffers P H}
    (hO : StageBuffersOrd Bo) {k : ℕ} (hN : BufNested Bi Bo k) {η : Torus3D H.L → Bool}
    {st : GlobalStageState H.L} (hb : BufferedLegal P H Bi k η st) :
    LegalStageBoundary (bufP Bo hO k) (bufH H hO k) η st := by
  have h := hb.legal
  have ht0 : 0 ≤ st.t0 := by rw [h.t0_eq]; exact (H.clock_pos 0).le
  have ht : 0 ≤ st.t := by rw [h.t_eq]; exact (H.clock_pos _).le
  exact
  { stage_le := h.stage_le
    t_eq := h.t_eq
    t0_eq := h.t0_eq
    E_mem := h.E_mem
    term_true := h.term_true
    coupled_cons := h.coupled_cons
    endpoint_clean := h.endpoint_clean
    inv_right := h.inv_right
    inv_left := h.inv_left
    exact_reset := h.exact_reset
    stored_prec := h.stored_prec
    r_bounds := fun i hi => by
      obtain ⟨h1, h2, h3⟩ := hb.r_buf i hi
      exact ⟨hN.c_r.trans h1, h2.trans hN.C_r, h3.trans hN.C_r⟩
    A_bounds := fun i hi => by
      obtain ⟨h1, h2, -⟩ := hb.A_buf i hi
      exact ⟨hN.c_A.trans h1, h2.trans hN.C_A, (h.A_bounds i hi).2.2⟩
    ell_bounds := h.ell_bounds
    a_bound := fun i hi => (hb.a_buf i hi).trans hN.M_aux
    kappa_bounds := fun i hi hc => by
      obtain ⟨h1, h2, h3⟩ := hb.kappa_buf i hi hc
      exact ⟨hN.c_κ.trans h1, h2.trans hN.C_κ, h3.trans hN.C_κ⟩
    shifted_cap := h.shifted_cap
    fourth_cap := h.fourth_cap
    spatial_decay := fun i hi j hj hij => (hb.spatial_buf i hi j hj hij).trans
      (mul_le_mul_of_nonneg_right hN.C_sp (Real.rpow_nonneg (by positivity) _))
    form_broad := fun z hz => by
      obtain ⟨h1, h2⟩ := hb.broad_buf z hz
      have hw := broad_weight_nonneg st ht0 ht z
      exact ⟨(mul_le_mul_of_nonneg_right hN.c_broad hw).trans h1,
        h2.trans (mul_le_mul_of_nonneg_right hN.C_broad hw)⟩
    form_sharp := h.form_sharp
    collapsed_metric := h.collapsed_metric
    active_frac := h.active_frac }

/-! ## 2. The analytic bundle of the second reset -/

/-- All hypotheses of `StageTrans.secondReset_legalStageBoundary` except the coordinate inputs
`hr_comm`, `hA_comm` (bounds `c_r_pre, C_r_pre, A_min, M_A` are parameters here), the geometry
`hmetric_comm`, `hfrac_comm`, and the positivity facts `hcr_pos, hcr_le, hAmin, hMA`. Verbatim
otherwise; `hU_zero₂` and `hWdiag₂` are stated for all positivity / invertibility proofs. -/
structure PreCommitAnalytic (P : ScaleParams) (H : HorizonConfig P) (η : Torus3D H.L → Bool)
    (s : ℕ) (st : GlobalStageState H.L) (V F : Finset (Torus3D H.L))
    (z₂ rStored₂ : {i // i ∈ (cst P.σ η st V F).activeSet} → ℂ)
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
  hz₂ : ‖z₂‖ ≤ θ₂
  hBP₂ : ResetGeom.ResetParams.weightedBPlus (cst P.σ η st V F).activeF st.t z₂ ≤ ψ₂
  hU_zero₂ : ∀ (ht : 0 < (cst P.σ η st V F).t)
    (hℓ : ∀ i ∈ (cst P.σ η st V F).activeSet, 0 < ((cst P.σ η st V F).site i).ℓ)
    (hTT : IsUnit (termBlockReal (cst P.σ η st V F)).det),
    (stageResetParams (cst P.σ η st V F) ht hℓ hTT).siteU
      ((fun i => ((cst P.σ η st V F).site i.1).rExact) + z₂) = 0
  hstored₂ : ∀ i : {x // x ∈ (cst P.σ η st V F).activeSet},
    ‖rStored₂ i - (((cst P.σ η st V F).site i.1).rExact + z₂ i)‖ ≤ st.t ^ (5000 : ℕ)
  hGdiag_comm : ∀ i ∈ (cst P.σ η st V F).activeSet, ‖(cst P.σ η st V F).fullRes i i‖ ≤ M_G
  hr_margin : P.c_r ≤ c_r_pre - θ₂ ∧ C_r_pre + θ₂ ≤ P.C_r
  hA_margin : let L_A := 2 * P.M_aux + 2 * st.t * C_r_pre + st.t * θ₂
    L_A * θ₂ ≤ A_min / 2 ∧ P.c_A ≤ A_min - L_A * θ₂ ∧ M_A + L_A * θ₂ ≤ M_A' ∧ M_A' ≤ P.C_A
  hκ_post : ∀ i : {x // x ∈ (cst P.σ η st V F).activeSet},
    ((cst P.σ η st V F).site i.1).kind = .coupled →
    let κ := (((cst P.σ η st V F).site i.1).a : ℂ) + (((cst P.σ η st V F).site i.1).rExact + z₂ i)⁻¹
    P.c_κ ≤ -κ.im ∧ -κ.im ≤ P.C_κ ∧ ‖κ‖ ≤ P.C_κ
  hWdiag₂ : ∀ (ht : 0 < (cst P.σ η st V F).t)
    (hℓ : ∀ i ∈ (cst P.σ η st V F).activeSet, 0 < ((cst P.σ η st V F).site i).ℓ)
    (hTT : IsUnit (termBlockReal (cst P.σ η st V F)).det) (i : {x // x ∈ (cst P.σ η st V F).activeSet}),
    ‖((stageResetParams (cst P.σ η st V F) ht hℓ hTT).siteWdiag
        ((fun k => ((cst P.σ η st V F).site k.1).rExact) + z₂) i) ^ 2 -
      ((stageResetParams (cst P.σ η st V F) ht hℓ hTT).siteWdiag
        (fun k => ((cst P.σ η st V F).site k.1).rExact) i) ^ 2‖ ≤ M_diag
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

/-- **Second-reset legality from the analytic bundle** (`StageTrans.secondReset_legalStageBoundary`),
with the coordinate bounds stated on the pre-commit state for the survivors, and the geometry
inputs as hypotheses. -/
theorem commit_legal_of_analytic (P : ScaleParams) (H : HorizonConfig P) (η : Torus3D H.L → Bool)
    {s : ℕ} (hs_clear : s + 1 ≤ H.J_clear) (st : GlobalStageState H.L)
    (hleg1 : LegalStageBoundary P H η st) (hs1 : st.stage = s + 1) (V F : Finset (Torus3D H.L))
    (z₂ rStored₂ : {i // i ∈ (cst P.σ η st V F).activeSet} → ℂ)
    {c_r_pre C_r_pre A_min M_A : ℝ}
    (An : PreCommitAnalytic P H η s st V F z₂ rStored₂ c_r_pre C_r_pre A_min M_A)
    (hcr_pos : 0 < c_r_pre) (hcr_le : c_r_pre ≤ C_r_pre) (hAmin : 0 < A_min) (hMA : 0 ≤ M_A)
    (hmetric : ∀ x y : Torus3D H.L, (ResetGeom.torusL1Dist H.L x y : ℝ) / 2 -
      P.C_met * st.t ^ (-(103 / 100 : ℝ)) ≤
        ResetGeom.collapsedDist H.L (cst P.σ η st V F).terminalSet x y)
    (hfrac : H.L ^ 3 ≤ 2 * (cst P.σ η st V F).activeSet.card)
    (hr_comm : ∀ i ∈ (cst P.σ η st V F).activeSet, c_r_pre ≤ (st.site i).rExact.im ∧
      (st.site i).rExact.im ≤ C_r_pre ∧ ‖(st.site i).rExact‖ ≤ C_r_pre)
    (hA_comm : ∀ i ∈ (cst P.σ η st V F).activeSet, A_min ≤ ‖st.siteA i‖ ∧ ‖st.siteA i‖ ≤ M_A ∧
      ‖st.siteA i - 1‖ ≤ 1 / 3 - (2 * P.M_aux + 2 * st.t * C_r_pre + st.t * An.θ₂) * An.θ₂) :
    (nst P.σ η st V F z₂ rStored₂).stage = s + 1 ∧
      LegalStageBoundary P H η (nst P.σ η st V F z₂ rStored₂) := by
  have hr' : ∀ i ∈ (cst P.σ η st V F).activeSet,
      c_r_pre ≤ ((cst P.σ η st V F).site i).rExact.im ∧
      ((cst P.σ η st V F).site i).rExact.im ≤ C_r_pre ∧
        ‖((cst P.σ η st V F).site i).rExact‖ ≤ C_r_pre :=
    fun i hi => by
      rw [(StageTrans.applySimultaneousCommit_site_surv st P.σ η V F hi).2.2.2.2.2.1]
      exact hr_comm i hi
  have hA' : ∀ i ∈ (cst P.σ η st V F).activeSet,
      A_min ≤ ‖(cst P.σ η st V F).siteA i‖ ∧ ‖(cst P.σ η st V F).siteA i‖ ≤ M_A ∧
      ‖(cst P.σ η st V F).siteA i - 1‖ ≤
        1 / 3 - (2 * P.M_aux + 2 * st.t * C_r_pre + st.t * An.θ₂) * An.θ₂ :=
    fun i hi => by
      rw [StageTrans.applySimultaneousCommit_siteA_surv st P.σ η V F hi]
      exact hA_comm i hi
  exact StageTrans.secondReset_legalStageBoundary P H η hs_clear st hleg1 hs1 V F hmetric hfrac
    An.hTT_comm z₂ rStored₂ hcr_pos hcr_le An.hcr12 hAmin hMA An.hMA' An.hMG An.hMdiag
    An.hHcomm An.hCsp_comm An.hcb_comm An.hθ0 An.hθ4 An.hψ0 An.hC₁ An.hC₂ An.hz₂ An.hBP₂
    (An.hU_zero₂ _ _ _) An.hstored₂ hr' hA' An.hGdiag_comm An.hr_margin An.hA_margin
    An.hκ_post (An.hWdiag₂ _ _ _) An.hB_comm An.hB_margin An.hH_in An.hH_margin An.hsp_comm
    An.hsp_near An.hmet_far An.hsp_far An.hbroad_comm An.hsharp_comm An.hD_nn An.hD_pre_slack
    An.hform_margin An.ht_sweep An.ht_reset2

end

end Anderson3D.GapCLegal
