import Anderson3D.Buf0Family

/-!
# The canonical initial stage state is buffered at stage `0` (`hbuf0`)

`Stage0StartData P H` records its bounds only with the constants of `P`. The canonical start data
`mkStage0StartData P H …` satisfies the exact stage-0 bounds. To read them off without the private
lemmas of `Stage0Discharge`, the same construction is run over `tightP`, i.e. `P` with the
coordinate, spatial and broad constants replaced by the exact stage-0 ones: the initial state is
definitionally the same (`initStageState_tight`), because the start value `r₀(E)` depends on `P`
only through the band, `σ`, `q` and the horizon.
-/

namespace Anderson3D.Buf0

open Anderson3D Anderson3D.StageState Anderson3D.GapALegal Anderson3D.GapCLegal
open Anderson3D.Stage0Discharge AndersonTools

noncomputable section

/-- Canonical start data from the bundled inclusions. -/
def startData (P : ScaleParams) (H : HorizonConfig P) (I : Incl P)
    (ht0 : H.clock 0 ≤ stage0TimeThresh (bandDelta P.u P.v)) : Stage0StartData P H :=
  mkStage0StartData P H ht0 I.hcr I.hCr I.hcA I.hCA I.hcκ I.hCκ I.hρ I.hCsp I.hcbroad I.hCbroad
    I.hCsharp

/-- `P` with the exact stage-0 constants. -/
def tightP (P : ScaleParams) : ScaleParams :=
  { P with
    c_r := stage0mR (bandDelta P.u P.v), C_r := 2 * stage0MR
    hcr_pos := stage0mR_pos (bandDelta_pos P.hu_gt P.hv_lt)
    hcr_le := by
      have := stage0mR_le_one (bandDelta P.u P.v); unfold stage0MR; linarith
    c_κ := stage0mR (bandDelta P.u P.v) / (4 * stage0MR ^ 2)
    C_κ := (stage0mR (bandDelta P.u P.v))⁻¹
    hcκ_pos := by
      have := stage0mR_pos (bandDelta_pos P.hu_gt P.hv_lt); unfold stage0MR; positivity
    hcκ_le := by
      have hm0 := stage0mR_pos (bandDelta_pos P.hu_gt P.hv_lt)
      have hm1 := stage0mR_le_one (bandDelta P.u P.v)
      have h3 : (1 : ℝ) ≤ (stage0mR (bandDelta P.u P.v))⁻¹ := (one_le_inv₀ hm0).2 hm1
      have h4 : stage0mR (bandDelta P.u P.v) / (4 * stage0MR ^ 2) ≤ 1 := by
        rw [div_le_one (by unfold stage0MR; norm_num)]; unfold stage0MR; linarith
      linarith
    c_A := 999 / 1000, C_A := 1001 / 1000
    hcA_pos := by norm_num
    hcA_le := by norm_num
    C_sp := stage0Csp
    hCsp_ge1 := by unfold stage0Csp stage0Cdec; norm_num
    c_broad := stage0CbroadLo (bandDelta P.u P.v)
    C_broad := stage0CbroadHi (bandDelta P.u P.v)
    hcbroad_pos := stage0CbroadLo_pos (bandDelta_pos P.hu_gt P.hv_lt)
    hcbroad_le := stage0Cbroad_le (bandDelta_pos P.hu_gt P.hv_lt) }

/-- The same horizon over `tightP`. -/
def tightH {P : ScaleParams} (H : HorizonConfig P) : HorizonConfig (tightP P) where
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

lemma tight_incl {P : ScaleParams} (I : Incl P) : Incl (tightP P) where
  hcr := le_rfl
  hCr := le_rfl
  hcA := le_rfl
  hCA := le_rfl
  hcκ := le_rfl
  hCκ := le_rfl
  hρ := I.hρ
  hCsp := le_rfl
  hcbroad := le_rfl
  hCbroad := le_rfl
  hCsharp := I.hCsharp

variable {P : ScaleParams} {H : HorizonConfig P} (I : Incl P)
  (ht0 : H.clock 0 ≤ stage0TimeThresh (bandDelta P.u P.v))

/-- The start values agree definitionally. -/
lemma startData_r0_tight :
    (startData (tightP P) (tightH H) (tight_incl I) ht0).r0 = (startData P H I ht0).r0 := rfl

/-- The initial state built over `tightP` is the one built over `P`. -/
lemma initStageState_tight (E : ℝ) :
    initStageState (tightP P) (tightH H) (startData (tightP P) (tightH H) (tight_incl I) ht0) E =
      initStageState P H (startData P H I ht0) E := rfl

/-- Legality of the initial state with the exact stage-0 constants. -/
theorem init_legal_tight (η : Torus3D H.L → Bool) {E : ℝ} (hE : E ∈ Set.Ioo P.u P.v) :
    LegalStageBoundary (tightP P) (tightH H) η (initStageState P H (startData P H I ht0) E) :=
  initStageState_legal (tightP P) (tightH H) (startData (tightP P) (tightH H) (tight_incl I) ht0)
    η hE

/-- `‖A - 1‖ ≤ 1/1000` at stage `0` (`A = 1 - t₀ r²`, `‖r‖ ≤ 2 stage0MR`). -/
theorem init_A1 (η : Torus3D H.L → Bool) {E : ℝ} (hE : E ∈ Set.Ioo P.u P.v) (i : Torus3D H.L)
    (hi : i ∈ (initStageState P H (startData P H I ht0) E).activeSet) :
    ‖(initStageState P H (startData P H I ht0) E).siteA i - 1‖ ≤ 1 / 1000 := by
  have hr : ‖(startData P H I ht0).r0 E‖ ≤ 2 * stage0MR :=
    ((init_legal_tight I ht0 η hE).r_bounds i hi).2.2
  have hm1 := stage0mR_le_one (bandDelta P.u P.v)
  have htpos := H.clock_pos 0
  have ht : H.clock 0 ≤ stage0mR (bandDelta P.u P.v) / (32016 * stage0MR ^ 2) := by
    have h := ht0
    unfold stage0TimeThresh at h
    exact (((((h.trans (min_le_right _ _)).trans (min_le_right _ _)).trans (min_le_right _ _)).trans
      (min_le_right _ _)).trans (min_le_right _ _)).trans (min_le_left _ _)
  have hA : (initStageState P H (startData P H I ht0) E).siteA i - 1 =
      -((H.clock 0 : ℂ) * (startData P H I ht0).r0 E ^ 2) := by
    simp [GlobalStageState.siteA, initStageState, Replay.A_coupled]
  rw [hA, norm_neg, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg htpos.le]
  have hsq : ‖(startData P H I ht0).r0 E‖ ^ 2 ≤ (2 * stage0MR) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hr 2
  rw [le_div_iff₀ (by unfold stage0MR; norm_num)] at ht
  nlinarith [mul_le_mul_of_nonneg_left hsq htpos.le]

/-- The initial state of the canonical start data is buffered at stage `0`, for every profile. -/
theorem init_buffered (p : Profile) (η : Torus3D H.L → Bool) {E : ℝ} (hE : E ∈ Set.Ioo P.u P.v) :
    BufferedLegal P H (bufOf P H I p) 0 η (initStageState P H (startData P H I ht0) E) := by
  have h := init_legal_tight I ht0 η hE
  have hp := (p.pos 0).le
  exact
  { stage_eq := rfl
    legal := initStageState_legal P H (startData P H I ht0) η hE
    r_buf := fun i hi => by
      obtain ⟨h1, h2, h3⟩ := h.r_bounds i hi
      exact ⟨(lin_le_down I.hcr hp).trans h1, h2.trans (le_lin_up I.hCr hp),
        h3.trans (le_lin_up I.hCr hp)⟩
    A_buf := fun i hi => by
      obtain ⟨h1, h2, -⟩ := h.A_bounds i hi
      exact ⟨(lin_le_down I.hcA hp).trans h1, h2.trans (le_lin_up I.hCA hp),
        (init_A1 I ht0 η hE i hi).trans (le_lin_up (by norm_num) hp)⟩
    a_buf := fun i _ => by
      have h0 : |((initStageState P H (startData P H I ht0) E).site i).a| = 0 := by
        simp [initStageState]
      rw [h0]; exact ((bufOf_ord (H := H) I p).M_aux_pos 0).le
    kappa_buf := fun i hi hc => by
      obtain ⟨h1, h2, h3⟩ := h.kappa_bounds i hi hc
      exact ⟨(lin_le_down I.hcκ hp).trans h1, h2.trans (le_lin_up I.hCκ hp),
        h3.trans (le_lin_up I.hCκ hp)⟩
    spatial_buf := fun i hi j hj hij => (h.spatial_decay i hi j hj hij).trans
      (mul_le_mul_of_nonneg_right (le_lin_up I.hCsp hp) (Real.rpow_nonneg (by positivity) _))
    broad_buf := fun z hz => by
      obtain ⟨h1, h2⟩ := h.form_broad z hz
      have hw := broad_weight_nonneg (initStageState P H (startData P H I ht0) E)
        (H.clock_pos 0).le (H.clock_pos 0).le z
      exact ⟨(mul_le_mul_of_nonneg_right (lin_le_down I.hcbroad hp) hw).trans h1,
        h2.trans (mul_le_mul_of_nonneg_right (le_lin_up I.hCbroad hp) hw)⟩ }

/-- **`hbuf0`** for the canonical start data and the explicit family `Bf`. -/
theorem hbuf0 (π : Par) (η : Torus3D H.L → Bool) :
    Multiscale.MasterRepair2.BufIn P H (BufferedLegal P H (Bf P H I π)) 0 η
      (initStageState P H (startData P H I ht0)) (startData P H I ht0).initCuts :=
  fun _ hE _ => init_buffered I ht0 π.main η hE

/-! ## Specialization to `mkMultiscaleScaleParams` / `mkMultiscaleStartData` -/

section Multiscale

open Anderson3D.Multiscale

variable {a b : ℝ} (ha : -6 < a) (hab : a ≤ b) (hb : b < 6) (q : ℝ) (hq_lo : 3 / 4 < q)
  (hq_lt1 : q < 1) (Nc : ℕ) (hNc : 1 ≤ Nc) (σ : ℝ) (hσ0 : 0 < σ) (hσ_lt : σ < stage0SigmaThresh a b)

lemma multiscale_incl : Incl (mkMultiscaleScaleParams ha hab hb q hq_lo hq_lt1 Nc hNc σ hσ0 hσ_lt) := by
  set P := mkMultiscaleScaleParams ha hab hb q hq_lo hq_lt1 Nc hNc σ hσ0 hσ_lt with hP
  have hδ : 0 < bandDelta P.u P.v := bandDelta_pos P.hu_gt P.hv_lt
  have hm := stage0mR_pos hδ
  have hlo := stage0CbroadLo_pos hδ
  have hhi := hlo.trans_le (stage0Cbroad_le hδ)
  have hcs := stage0Csharp_pos hδ
  exact
  { hcr := by
      change stage0mR (bandDelta P.u P.v) / 2 ≤ stage0mR (bandDelta P.u P.v); linarith
    hCr := by change 2 * stage0MR ≤ 4 * stage0MR; unfold stage0MR; norm_num
    hcA := by change (1 / 2 : ℝ) ≤ 999 / 1000; norm_num
    hCA := by change (1001 / 1000 : ℝ) ≤ 2; norm_num
    hcκ := by
      change stage0mR (bandDelta P.u P.v) / (8 * stage0MR ^ 2) ≤
        stage0mR (bandDelta P.u P.v) / (4 * stage0MR ^ 2)
      unfold stage0MR
      exact div_le_div_of_nonneg_left hm.le (by positivity) (by norm_num)
    hCκ := by
      change (stage0mR (bandDelta P.u P.v))⁻¹ ≤ 2 * (stage0mR (bandDelta P.u P.v))⁻¹
      linarith [inv_pos.mpr hm]
    hρ := by change (9 / 10 : ℝ) ≤ 95 / 100; norm_num
    hCsp := by change stage0Csp ≤ 2 * stage0Csp; unfold stage0Csp stage0Cdec; norm_num
    hcbroad := by
      change stage0CbroadLo (bandDelta P.u P.v) / 2 ≤ stage0CbroadLo (bandDelta P.u P.v); linarith
    hCbroad := by
      change stage0CbroadHi (bandDelta P.u P.v) ≤ 2 * stage0CbroadHi (bandDelta P.u P.v); linarith
    hCsharp := by
      change stage0Csharp (bandDelta P.u P.v) ≤ 2 * stage0Csharp (bandDelta P.u P.v); linarith }

variable (H : HorizonConfig (mkMultiscaleScaleParams ha hab hb q hq_lo hq_lt1 Nc hNc σ hσ0 hσ_lt))
  (ht0 : H.clock 0 ≤ stage0TimeThresh (bandDelta (bandU a b) (bandV a b)))

/-- `mkMultiscaleStartData` is the canonical start data. -/
lemma multiscale_startData_eq :
    mkMultiscaleStartData ha hab hb q hq_lo hq_lt1 Nc hNc σ hσ0 hσ_lt H ht0 =
      startData _ H (multiscale_incl ha hab hb q hq_lo hq_lt1 Nc hNc σ hσ0 hσ_lt) ht0 := rfl

/-- **`hbuf0` for `S0 = mkMultiscaleStartData …`**, verbatim the `StageCoreB.hbuf0` shape. -/
theorem multiscale_hbuf0 (π : Par) :
    ∀ η : Torus3D H.L → Bool,
      MasterRepair2.BufIn _ H (BufferedLegal _ H
          (Bf _ H (multiscale_incl ha hab hb q hq_lo hq_lt1 Nc hNc σ hσ0 hσ_lt) π)) 0 η
        (initStageState _ H (mkMultiscaleStartData ha hab hb q hq_lo hq_lt1 Nc hNc σ hσ0 hσ_lt H ht0))
        (mkMultiscaleStartData ha hab hb q hq_lo hq_lt1 Nc hNc σ hσ0 hσ_lt H ht0).initCuts :=
  fun η => hbuf0 _ ht0 π η

end Multiscale

end

end Anderson3D.Buf0
