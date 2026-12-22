import Anderson3D.GapCLegalNextFam
import Anderson3D.GapCFormSharp

/-!
# Part C: the sharp form after the second reset, with its own constant

`LegalStageBoundary.form_sharp` has the fixed constant `P.C_sharp`, but the sweep does not improve the
constant of the lattice term, so the run carries it at stage levels. `commit_sharp_two_level` gives the
sharp form of the commit output with any constant `c` above `(1 - ε_form)⁻¹ * C_sharp_comm`, where
`C_sharp_comm` is the constant on the committed state before the second reset.

Proof: `SweepReset.postReset_legalStageBoundary` with `C_sharp := c`. That theorem has no legality
hypothesis on its input, so nothing about the sharp form of the sweep output is assumed.
-/

namespace Anderson3D.GapCLegal

open scoped BigOperators
open Anderson3D Anderson3D.StageState Anderson3D.SweepReset Anderson3D.GapALegal
open AndersonTools

noncomputable section

/-- `P` with the sharp constant replaced by `c`. -/
def sharpP (P : ScaleParams) (c : ℝ) (hc : 0 < c) : ScaleParams :=
  { P with C_sharp := c, hCsharp_pos := hc }

/-- The same horizon over `sharpP`. -/
def sharpH {P : ScaleParams} (H : HorizonConfig P) (c : ℝ) (hc : 0 < c) :
    HorizonConfig (sharpP P c hc) where
  m := H.m
  hm_pos := H.hm_pos
  L := H.L
  hL_ne := H.hL_ne
  hL_ge8 := H.hL_ge8
  hqm_le := H.hqm_le
  ht0_le1 := H.ht0_le1
  hL_ge_tm20 := H.hL_ge_tm20
  J_clear := H.J_clear
  hJ_le := H.hJ_le
  hJ_z_le := H.hJ_z_le
  hJ_z_ge := H.hJ_z_ge
  κ := H.κ

/-- **The sharp form of the second-reset state with the constant `c`.** -/
theorem commit_sharp_of_analytic (P : ScaleParams) (H : HorizonConfig P) (η : Torus3D H.L → Bool)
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
      ‖st.siteA i - 1‖ ≤ 1 / 3 - (2 * P.M_aux + 2 * st.t * C_r_pre + st.t * An.θ₂) * An.θ₂)
    {c : ℝ} (hc : 0 < c)
    (hcs : (1 - (5 + 12 * (C_r_pre / c_r_pre) ^ 2) * (An.θ₂ / c_r_pre))⁻¹ * An.C_sharp_comm ≤ c) :
    GapCForm.SharpMid (nst P.σ η st V F z₂ rStored₂)
      (1 + (nst P.σ η st V F z₂ rStored₂).t ^ Freedman.kPar) c := by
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
  have hco := StageTrans.applySimultaneousCommit_preserves_coords P H η st hleg1 V F
  have hJ_lt := StageTrans.J_clear_lt_m P H
  have hs_lt_m : (cst P.σ η st V F).stage < H.m := by
    have : (cst P.σ η st V F).stage = st.stage := hco.1
    omega
  have ht_eq_q : (cst P.σ η st V F).t = P.q * H.clock s := by
    have : (cst P.σ η st V F).t = st.t := hco.2.1
    rw [this, hleg1.t_eq, hs1, H.clock_succ s]
  have ht0 : 0 ≤ st.t := by rw [hleg1.t_eq]; exact (H.clock_pos _).le
  have hθ0 := An.hθ0
  have hMa := P.hMaux_pos.le
  have hCr : 0 ≤ C_r_pre := by linarith
  have hfm := An.hform_margin
  have hclose := SweepReset.second_reset_sharp_margin_closure P.hq0 P.hq_lt1 An.hC₁ An.hC₂
    (H.clock_pos s)
    (show 0 ≤ (5 + 12 * (C_r_pre / c_r_pre) ^ 2) * (An.θ₂ / c_r_pre) by positivity) hfm.1
    (show 0 ≤ 2 * An.θ₂ / c_r_pre +
      2 * (2 * P.M_aux + 2 * st.t * C_r_pre + st.t * An.θ₂) * An.θ₂ / A_min by positivity)
    An.hD_pre_slack An.hD_nn hfm.2.2.2.2.1 An.ht_sweep An.ht_reset2
  rw [← ht_eq_q] at hclose
  have hEm : (cst P.σ η st V F).E ∈ Set.Ioo P.u P.v := by
    have : (cst P.σ η st V F).E = st.E := hco.2.2.2.1
    rw [this]; exact hleg1.E_mem
  exact (SweepReset.postReset_legalStageBoundary (sharpP P c hc) (sharpH H c hc) η
    (cst P.σ η st V F) hs_lt_m.le (hco.2.1.trans (hleg1.t_eq.trans (congrArg H.clock hco.1.symm)))
    (hco.2.2.1.trans hleg1.t0_eq) hEm
    hco.2.2.2.2.1 hco.2.2.2.2.2.1 (fun hEq => absurd hEq hs_lt_m.ne) hco.2.2.2.2.2.2.2.2.1
    hco.2.2.2.2.2.2.2.2.2.1 hmetric hfrac An.hTT_comm z₂ rStored₂ hcr_pos hcr_le An.hcr12 hAmin hMA
    An.hMA' An.hMG An.hMdiag An.hHcomm An.hCsp_comm An.hcb_comm An.hθ0 An.hθ4 An.hψ0 An.hz₂ An.hBP₂
    (An.hU_zero₂ _ _ _) An.hstored₂ hr' hA' An.hGdiag_comm An.hr_margin An.hA_margin An.hκ_post
    (An.hWdiag₂ _ _ _) An.hB_comm An.hB_margin An.hH_in An.hH_margin An.hsp_comm An.hsp_near
    An.hmet_far An.hsp_far An.hbroad_comm An.hsharp_comm An.hD_nn
    ⟨hfm.1, hfm.2.1, hfm.2.2.1, hfm.2.2.2.1, hclose, hcs⟩).form_sharp

/-- **The sharp clause of the two-level commit**: the hypotheses of `commit_legal_two_level` and one
inequality for the level `c`. -/
theorem commit_sharp_two_level {P : ScaleParams} {H : HorizonConfig P} {Bf BfMid : StageBuffers P H}
    (hO : StageBuffersOrd Bf) (hOm : StageBuffersOrd BfMid) {Sc : InstallScales}
    (hNum : InstallNumerics P H Sc) {η : Torus3D H.L → Bool} {s : ℕ} (hs_clear : s + 1 ≤ H.J_clear)
    (hN : BufNested BfMid Bf (s + 1)) (st : GlobalStageState H.L)
    (hb : BufLegalMMid P H BfMid Sc (s + 1) η st) (V F : Finset (Torus3D H.L))
    (hV : ClrInstall H.L Sc (s + 1) V)
    (z₂ rStored₂ : {i // i ∈ (cst P.σ η st V F).activeSet} → ℂ)
    (An : PreCommitAnalytic (bufP Bf hO (s + 1)) (bufH H hO (s + 1)) η s st V F z₂ rStored₂
      (BfMid.c_r (s + 1)) (BfMid.C_r (s + 1)) (BfMid.c_A (s + 1)) (BfMid.C_A (s + 1)))
    (hA1_room : BfMid.A1 (s + 1) + (2 * Bf.M_aux (s + 1) + 2 * st.t * BfMid.C_r (s + 1) +
      st.t * An.θ₂) * An.θ₂ ≤ Bf.A1 (s + 1))
    {c : ℝ} (hc : 0 < c)
    (hcs : (1 - (5 + 12 * (BfMid.C_r (s + 1) / BfMid.c_r (s + 1)) ^ 2) *
      (An.θ₂ / BfMid.c_r (s + 1)))⁻¹ * An.C_sharp_comm ≤ c) :
    GapCForm.SharpMid (nst P.σ η st V F z₂ rStored₂)
      (1 + (nst P.σ η st V F z₂ rStored₂).t ^ Freedman.kPar) c := by
  have hsm : s + 1 ≤ H.m := hs_clear.trans H.hJ_le
  have hst : st.t = H.clock (s + 1) := by rw [hb.buf.legal.t_eq, hb.buf.stage_eq]
  have hcA0 : 0 < BfMid.c_A (s + 1) := P.hcA_pos.trans_le (BfMid.hc_A _)
  have hsurv : ∀ i ∈ (cst P.σ η st V F).activeSet, i ∈ st.activeSet := fun i hi =>
    (StageTrans.applySimultaneousCommit_site_surv st P.σ η V F hi).1
  have hcov : InstallCover H.L Sc (outIndex H (s + 1)) (cst P.σ η st V F).terminalSet := by
    rw [StageTrans.applySimultaneousCommit_terminalSet]
    exact commit_cover hs_clear hb.met hV
  exact commit_sharp_of_analytic (bufP Bf hO (s + 1)) (bufH H hO (s + 1)) η hs_clear st
    (legal_bufP_of_nested hO hN hb.buf) hb.buf.stage_eq V F z₂ rStored₂ An
    (P.hcr_pos.trans_le (BfMid.hc_r _)) (hOm.r_le _) hcA0 (hcA0.le.trans (hOm.A_le _))
    (fun x y => by rw [hst]; exact cover_metric hNum hsm hcov x y)
    (cover_active_frac hNum hsm _ hcov) (fun i hi => hb.buf.r_buf i (hsurv i hi))
    (fun i hi => ⟨(hb.buf.A_buf i (hsurv i hi)).1, (hb.buf.A_buf i (hsurv i hi)).2.1, by
      have h1 := (hb.buf.A_buf i (hsurv i hi)).2.2
      have h2 := Bf.hA1 (s + 1)
      change ‖st.siteA i - 1‖ ≤ 1 / 3 -
        (2 * Bf.M_aux (s + 1) + 2 * st.t * BfMid.C_r (s + 1) + st.t * An.θ₂) * An.θ₂
      linarith⟩) hc hcs

end

end Anderson3D.GapCLegal
