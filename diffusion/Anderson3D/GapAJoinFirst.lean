import Anderson3D.GapAJoinCore
import Anderson3D.GapAJoinSite
import Anderson3D.GapAJoinForms
import Anderson3D.GapAJoinRows
import Anderson3D.GapAExec2Run

/-!
# `SweepEndIn` at one energy

`sweepEndIn_of_inputs` builds `GapA.Exec.SweepEndIn`, the input of the first reset, for the end state
`sweepEndM` of the mass-aware sweep. The inputs are those of the row side (`RunInputs`, `RowTails`,
`RowClock`), of the form side (`EnergyRecords`, `KernelRecords`), of the geometry (`OrdInstall`,
`InstallNumerics`), the outcome of the sites (`SweepOutcome`, `SweepOutcomeK`), and that the energy is
no pole of the terminal block. `C₀` and `C_D` are arbitrary, so they can be those of
`stageMap_of_inputs`; the constant `C_b` depends on numeric bounds only.
-/

namespace Anderson3D.GapAJoin

open scoped BigOperators
open Anderson3D Anderson3D.StageState Anderson3D.SweepReset Anderson3D.OrdinaryTile
open Anderson3D.GapALegal Anderson3D.GapALegalForm Anderson3D.Buf0 Anderson3D.GapAReset2
open Anderson3D.GapA.Exec Anderson3D.GapCLegal Anderson3D.FullAssemblyRepaired3
open Anderson3D.Stage0Discharge Anderson3D.GapCForm
open Anderson3D.Multiscale Anderson3D.Multiscale.MasterRepair3
open AndersonTools

noncomputable section

/-- The clock factor of the form errors. -/
def formClk (t : ℝ) : ℝ := t ^ (Freedman.aStarPar / 2)

lemma formClk_pos {t : ℝ} (ht : 0 < t) : 0 < formClk t := Real.rpow_pos_of_pos ht _

/-- The lag exponent is above the exponent of the form errors. -/
lemma lag_le_formClk {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) : t ^ lagExp ≤ formClk t :=
  Real.rpow_le_rpow_of_exponent_ge ht ht1 (by
    unfold lagExp Freedman.aStarPar Freedman.sPar; norm_num)

/-! ## 1. The sharp constant -/

lemma inv_one_sub_le' {e : ℝ} (h0 : 0 ≤ e) (h1 : e ≤ 1 / 2) : (1 - e)⁻¹ ≤ 1 + 2 * e := by
  rw [inv_le_iff_one_le_mul₀ (by linarith)]; nlinarith

/-- **The sharp constant of the sweep end fits below the mid-stage level**, also after the first
reset: `(1 + ε) (1 - e)⁻¹ csMain s ≤ csMid (s + 1)` once `8 e ≤ ε ≤ 1`. -/
theorem cs_fit {P : ScaleParams} {H : HorizonConfig P} {I : Incl P} {π : Par} {s : ℕ} {ε e : ℝ}
    (hR : AllRooms P H I π s ε) (he : 0 ≤ e) (h8 : 8 * e ≤ ε) (hε1 : ε ≤ 1)
    (hS : 2 * stage0Csharp (bandDelta P.u P.v) ≤ P.C_sharp) :
    0 ≤ (1 - e)⁻¹ * csMain P π s ∧ (1 + ε) * ((1 - e)⁻¹ * csMain P π s) ≤ csMid P π (s + 1) ∧
      csMid P π (s + 1) ≤ P.C_sharp := by
  have hε : 0 ≤ ε := by linarith
  have h1 := (cs_rooms hε hR).1
  have h2 := csMain_le I π s
  have h3 : 0 ≤ csMain P π s :=
    (stage0Csharp_pos (bandDelta_pos P.hu_gt P.hv_lt)).le.trans
      (le_lin_up I.hCsharp (π.main.pos s).le)
  have h4 := inv_one_sub_le' he (by linarith)
  have h5 : 0 ≤ (1 - e)⁻¹ := inv_nonneg.2 (by linarith)
  refine ⟨mul_nonneg h5 h3, ?_, lin_le_up I.hCsharp (π.mid.le_one (s + 1))⟩
  have h6 : (1 + ε) * (1 - e)⁻¹ ≤ 1 + 3 / 2 * ε := by
    have h7 := mul_le_mul_of_nonneg_left h4 (by linarith : 0 ≤ 1 + ε)
    nlinarith
  have h8' := mul_le_mul_of_nonneg_right h6 h3
  have h9 := mul_le_mul_of_nonneg_left h2 (by linarith : 0 ≤ 3 / 2 * ε)
  have h10 := mul_le_mul_of_nonneg_left hS (by linarith : 0 ≤ 3 / 2 * ε)
  calc (1 + ε) * ((1 - e)⁻¹ * csMain P π s) = (1 + ε) * (1 - e)⁻¹ * csMain P π s := by ring
    _ ≤ (1 + 3 / 2 * ε) * csMain P π s := h8'
    _ ≤ csMain P π s + 3 * ε * (P.C_sharp - stage0Csharp (bandDelta P.u P.v)) := by nlinarith
    _ ≤ _ := h1

/-! ## 2. One energy -/

/-- The conversion constants fit the parameters at stage `s`. -/
structure SiteFit (P : ScaleParams) (H : HorizonConfig P) (s : ℕ) (c : SiteConst) (e : ℝ) :
    Prop where
  Ma : H.lam ≤ c.Ma
  Cr : P.C_r + 1 ≤ c.Cr
  m : c.m ≤ P.c_A
  e_ge : H.clock s ^ (5000 : ℕ) ≤ c.e
  εc_le : c.εc ≤ e

set_option maxHeartbeats 2000000 in
/-- **Input of the first reset at one energy, for the real sweep.** -/
theorem sweepEndIn_of_inputs
    (c_r c_A C_A M_aux C_r C_met C_sp C_br C₀ C_D κ_sw γ C_e C₁ C₁' : ℝ)
    (hcr : 0 < c_r) (hcA : 0 < c_A) (hCA : 0 ≤ C_A) (hMa : 0 ≤ M_aux) (hCr : 0 ≤ C_r)
    (hCm : 0 ≤ C_met) (hCsp : 0 ≤ C_sp) (hCbr : 0 ≤ C_br) (hC₀ : 1 ≤ C₀) (hCD : 0 ≤ C_D)
    (hκ0 : 0 ≤ κ_sw) (hκ : κ_sw < 3 / 4) (hγ : 0 < γ) (hCe : 0 ≤ C_e) (hC₁ : 10 * C_e ≤ C₁)
    (hC₁' : C₁ < C₁') :
    ∃ C_b : ℝ, 1 ≤ C_b ∧
      ∀ (P : ScaleParams) (H : HorizonConfig P) (ρ_sw : ℝ), c_r ≤ P.c_r → c_A ≤ P.c_A → P.C_A ≤ C_A →
        P.M_aux ≤ M_aux → P.C_r ≤ C_r → P.C_met ≤ C_met → P.C_sp ≤ C_sp → P.C_broad ≤ C_br →
        H.clock 0 ≤ sharpClock P.q C₁' → kappaSw P.q ≤ κ_sw → P.ρ_shift - capGain P.w P.ρ_shift ≤ ρ_sw → ρ_sw + γ ≤ P.ρ_shift →
        WeightRoom P → 2 * stage0Csharp (bandDelta P.u P.v) ≤ P.C_sharp →
        SweepSmall P H → 3 * ((P.C_r + 1) * H.lam) ≤ 1 / 1000 →
        ∀ (I : Incl P) (π : Par) (Sc : InstallScales) (s : ℕ) (ε Kc : ℝ), s < H.m →
          AllRooms P H I π s ε → ε ≤ 1 →
          C_b * (rootEps (H.clock (s + 1)) + formClk (H.clock s)) ≤ ε →
          0 ≤ Kc → CoreSmall P π Kc → InstallNumerics P H Sc →
        ∀ (Ω : Type) (sch : SweepSchedule P H Ω s) (ω : Ω) (d : ∀ k, TileDecision sch k)
          (st0 : GlobalStageState H.L) (τ τ' η : Torus3D H.L → Bool),
          SweepScheduleValid sch → SweepTruth sch ω st0 τ τ' η → TrialsCommitted sch ω d st0 →
          BufB P H I π Sc s η st0 → sharpMain P H π s η st0 →
        ∀ (O : SweepOutcome P H (BfSplice P H I π s) η s st0), SweepOutcomeK O (Kc * H.lam) →
          (sweepEndM sch ω d st0).site = O.states O.n →
          OrdInstall H.L Sc (s + 1) st0.terminalSet (sweepEndM sch ω d st0).terminalSet →
        ∀ (K : RowConst) (R : RunConst) (Rd : ℕ) (H_in C_in : ℝ),
          RunInputs sch ω d st0 K R 4096 Rd H_in C_in → RowTails K R Rd →
          RowClock P (H.clock s) → K.C_ρ ≤ C_r + C_r / c_A →
          (∀ k < sch.order.length, ∀ k' < sch.order.length, k ≠ k' →
            runCol sch k = runCol sch k' → Disjoint (runTest sch d k) (runTest sch d k')) →
        ∀ (c : SiteConst), SiteFit P H s c (C_e * formClk (H.clock s)) →
          EnergyRecords P st0 (sweepN sch d) (sweepSeq sch ω d st0)
            ((BfSplice P H I π s).C_broad s) ((P.c_r / P.C_A) ^ 2) (C_e * formClk (H.clock s)) →
          KernelRecords P st0 (sweepN sch d) (sweepSeq sch ω d st0) (c.ηc (H.clock s)) →
          st0.E ∉ termPoles (sweepEndM sch ω d st0) →
          Nonempty (SweepEndIn P H I π Sc s st0 (sweepEndM sch ω d st0) (coreMG joinΛ c_A C_r)
            joinΛ (C_r + C_r / c_A) κ_sw ρ_sw C₁ C₀ C_D ε) := by
  have hCρ₀ : 0 ≤ C_r + C_r / c_A := by positivity
  obtain ⟨C_b, hCb, Hc⟩ := exists_preResetCore c_r c_A C_A M_aux C_r C_met C_sp C_br joinΛ
    (C_r + C_r / c_A) C₀ C_D κ_sw γ C₁ C₁' hcr hcA hCA hMa hCr hCm hCsp hCbr joinΛ_nn hCρ₀ hC₀ hCD
    hκ0 hκ hγ (by linarith) hC₁'
  have hCb0 : 0 ≤ C_b := zero_le_one.trans hCb
  have hX : 0 ≤ C_b * (12290 + 2 * C_br * C_e) := by positivity
  refine ⟨C_b + C_b * (12290 + 2 * C_br * C_e) + 8 * C_e, by linarith, ?_⟩
  intro P H ρ_sw g1 g2 g3 g4 g5 g6 g7 g8 hcl hκP hρlo hγP hW hSh hSm hA3 I π Sc s ε Kc hs hR hε1 hbud hKc hCore
    hNum Ω sch ω d st0 τ τ' η hV hT hC hB hsharp O hOK hsite hOI K R Rd H_in C_in hRI hRT hRC hKρ
    hdisj c hc hEn hKn hpole
  have ht := H.clock_pos s
  have ht1 := H.clock_le_one s
  have hx := formClk_pos ht
  have hre := rootEps_pos (H.clock_pos (s + 1)) (H.clock_le_one (s + 1))
  obtain ⟨e, hedef⟩ : ∃ e, e = C_e * formClk (H.clock s) := ⟨_, rfl⟩
  obtain ⟨err, herrdef⟩ : ∃ err, err = (12290 + 2 * C_br * C_e) * formClk (H.clock s) := ⟨_, rfl⟩
  have he0 : 0 ≤ e := hedef ▸ mul_nonneg hCe hx.le
  have herr0 : 0 ≤ err := herrdef ▸ mul_nonneg (by positivity) hx.le
  -- the budget covers all displacements
  have hb1 : C_b * (rootEps (H.clock (s + 1)) + err) ≤ ε ∧ 8 * e ≤ ε := by
    have e1 : (C_b + C_b * (12290 + 2 * C_br * C_e) + 8 * C_e) *
        (rootEps (H.clock (s + 1)) + formClk (H.clock s)) =
        C_b * (rootEps (H.clock (s + 1)) + err) + 8 * e + (C_b * formClk (H.clock s) +
          (C_b * (12290 + 2 * C_br * C_e) + 8 * C_e) * rootEps (H.clock (s + 1))) := by
      rw [herrdef, hedef]; ring
    have h1 : 0 ≤ C_b * formClk (H.clock s) := mul_nonneg hCb0 hx.le
    have h2 : 0 ≤ (C_b * (12290 + 2 * C_br * C_e) + 8 * C_e) * rootEps (H.clock (s + 1)) :=
      mul_nonneg (by positivity) hre.le
    have h3 : 0 ≤ C_b * (rootEps (H.clock (s + 1)) + err) := mul_nonneg hCb0 (by linarith)
    rw [e1] at hbud
    constructor <;> linarith
  obtain ⟨hb1, hb8⟩ := hb1
  have he18 : e ≤ 1 / 8 := by linarith
  let B := BfSplice P H I π s
  have hO : StageBuffersOrd B := BfSplice_ord P H I π s
  have hb : BufferedLegal P H B s η st0 := splice_input hB.1.buf
  have hleg := hb.legal
  have hst : st0.t = H.clock s := by rw [hleg.t_eq, hb.stage_eq]
  have hL3 : 3 ≤ H.L := by have := hRI.hL; omega
  have hq := sweepRunM_mass_q sch ω d st0 τ τ' η hV hT hC
  -- sites
  obtain ⟨hr, -, ha⟩ := sweep_r_and_core I π (idx := Par.spliceIdx s) (hidx := Par.spliceIdx_mono s) O
    hOK hKc le_rfl hCore hb hB.2 (sweepEndM sch ω d st0) hsite
  have hfpos := ((π.splice s).pos s).le
  have hA := A_buf_sweepEndM hV hT hC hSm hA3 hb
    (show B.c_A s ≤ 999 / 1000 from lin_le_down I.hcA hfpos)
    (show 1001 / 1000 ≤ B.C_A s from le_lin_up I.hCA hfpos)
    (show 1 / 1000 ≤ B.A1 s from le_lin_up (by norm_num) hfpos)
    (fun i hi => (hr i hi).2.2.trans (B.hC_r s)) ha
  -- rows
  have hKt : K.t = H.clock s := hRI.clock.symm
  obtain ⟨hlag, hfour, hspat⟩ := rows_sweepEnd hRI hq hRT (by rw [hKt]; exact hRC)
    (by rw [hKt]; exact ht1) hdisj hleg.fourth_cap hb.spatial_buf hKρ
  -- forms
  have hrS : ∀ i ∈ st0.activeSet, ‖(st0.site i).rStored‖ ≤ c.Cr := fun i hi => by
    have h1 := hleg.stored_prec i hi
    have h2 := (hleg.r_bounds i hi).2.2
    have h3 : st0.t ^ (5000 : ℕ) ≤ 1 := by rw [hst]; exact pow_le_one₀ ht.le ht1
    have h4 := norm_sub_norm_le (st0.site i).rStored (st0.site i).rExact
    linarith [hc.Cr]
  obtain ⟨hE, hP⟩ := sweepSeq_legal hV hT hC hb.stage_eq hleg c hc.Ma (by linarith [hc.Cr]) hc.m hrS
    (fun i hi => (hleg.stored_prec i hi).trans (by rw [hst]; exact hc.e_ge))
  have hce : 0 ≤ c.e := (pow_nonneg ht.le _).trans hc.e_ge
  have hcMa : 0 ≤ c.Ma := (lam_nonneg' H).trans hc.Ma
  have hcCr : 0 ≤ c.Cr := by have := hc.Cr; have := P.hcr_pos; have := P.hcr_le; linarith
  have hcA0 : 0 ≤ convA c.Ma c.Cr c.e := by unfold convA; positivity
  have hcm := c.m_pos
  have hη0 : 0 ≤ c.ηc (H.clock s) := by unfold SiteConst.ηc; positivity
  have hεc0 : 0 ≤ c.εc := by
    unfold SiteConst.εc
    have h1 : 0 ≤ 2 * convA c.Ma c.Cr c.e / c.m := by positivity
    nlinarith
  have hne : st0.activeSet.Nonempty := by
    rw [← Finset.card_pos]
    have h1 := hleg.active_frac
    have h2 : 0 < H.L ^ 3 := by positivity
    omega
  have hy : 0 ≤ H.clock s ^ Freedman.kPar := Real.rpow_nonneg ht.le _
  have hsh0 : SharpMid st0 (1 + H.clock s ^ Freedman.kPar) (csMain P π s) := by
    have h1 : SharpMid st0 (1 + st0.t ^ Freedman.kPar) (csMain P π s) := hsharp
    rwa [hst] at h1
  rw [← hedef] at hEn hc
  obtain ⟨hsharp_sw, hbroad_sw⟩ := forms_sweepEnd hL3 hW I (π.splice s) hb hne hE hP hεc0
    (sweepEndM_t0 sch ω d st0) hy hsh0 hEn he0 (by linarith)
  have hcap := cap_sweepEnd hL3 hleg hE hP hη0 hKn
  -- the lattice constant
  obtain ⟨hCs0, hCs, hCsm⟩ := cs_fit hR he0 hb8 hε1 hSh
  -- the three rooms
  have hqy1 : P.q * H.clock s ^ Freedman.kPar ≤ 1 := by
    have h1 := Real.rpow_le_one ht.le ht1 Freedman.kPar_pos.le
    have h2 := mul_le_mul P.hq_lt1.le h1 hy zero_le_one
    linarith
  have hqy0 : 0 ≤ P.q * H.clock s ^ Freedman.kPar := mul_nonneg P.hq0.le hy
  have hDle : (1 - e)⁻¹ * ((1 + c.εc) * (1 + P.q * H.clock s ^ Freedman.kPar)) ≤
      1 + P.q * H.clock s ^ Freedman.kPar + C₁ * H.clock s ^ (Freedman.aStarPar / 2) := by
    have h1 := sharp_coeff_le (ε_M := 0) he0 le_rfl he0 hεc0 hc.εc_le (by linarith) hqy0 hqy1
    have h2 : 10 * e ≤ C₁ * formClk (H.clock s) := by
      rw [hedef, ← mul_assoc]; exact mul_le_mul_of_nonneg_right hC₁ hx.le
    rw [sub_zero, inv_one, one_mul, mul_assoc] at h1
    unfold formClk at h2
    linarith
  have hroom : SweepRoom H s (sweepEndM sch ω d st0) κ_sw ρ_sw C₁
      ((1 - e)⁻¹ * ((1 + c.εc) * (1 + P.q * H.clock s ^ Freedman.kPar)))
      ((1 - e)⁻¹ * csMain P π s) := by
    refine ⟨?_, hCs0, hDle, ⟨fun i => (hfour i).trans (mul_le_mul_of_nonneg_right hκP
      (Real.rpow_nonneg (H.clock_pos (s + 1)).le _)), Traces.opNormLe_mono hcap hρlo, hsharp_sw⟩⟩
    have h1 : 0 ≤ (1 - e)⁻¹ := inv_nonneg.2 (by linarith)
    positivity
  -- the facts at the sweep end
  have hrow : rowErr (H.clock s) ≤ err := by
    have h1 := lag_le_formClk ht ht1
    have h2 : 0 ≤ 2 * C_br * C_e * formClk (H.clock s) := by positivity
    unfold rowErr
    rw [herrdef, add_mul]
    linarith
  have hbe : 2 * (e * C_br) ≤ err := by
    rw [herrdef, hedef, add_mul]
    have h2 : 0 ≤ 12290 * formClk (H.clock s) := by positivity
    linarith
  have hBhi : B.C_broad s ≤ C_br := (B.hC_broad s).trans g8
  have hBlo0 : 0 ≤ B.c_broad s := P.hcbroad_pos.le.trans (B.hc_broad s)
  have hBlo : B.c_broad s ≤ C_br := by
    obtain ⟨i, hi⟩ := hne
    obtain ⟨-, -, h1, h2⟩ := portWeight_box hW I (π.splice s) hb i hi
    exact (h1.trans h2).trans hBhi
  obtain ⟨hmet, hfrac⟩ := sweep_metric hNum hs (sweepEndM sch ω d st0) hB.1.met hOI
  have hEsw : (sweepEndM sch ω d st0).E = st0.E := sweepEndM_E sch ω d st0
  have hfacts : SweepEndFacts H B s (sweepEndM sch ω d st0) err := by
    refine ⟨rfl, rfl, (sweepEndM_t0 sch ω d st0).trans hleg.t0_eq, by rw [hEsw]; exact hleg.E_mem,
      hmet, hfrac, (termBlock_isUnit_off_poles _).2 (by rw [hEsw]; exact hpole), hr, hA, ?_, ?_⟩
    · intro i hi j hj hij
      exact (hspat i hi j hj hij).trans (mul_le_mul_of_nonneg_right (by linarith)
        (Real.rpow_nonneg (by positivity) _))
    · intro u hu
      obtain ⟨h1, h2⟩ := hbroad_sw u hu
      have hz : 0 ≤ Traces.vecNormSq u + (sweepEndM sch ω d st0).t0 * (sweepEndM sch ω d st0).t *
          TrialUpdates.torusInvLap H.L ((sweepEndM sch ω d st0).zeroPadActive u) := by
        have k1 : 0 ≤ Traces.vecNormSq u := Finset.sum_nonneg fun _ _ => sq_nonneg _
        have k2 : 0 ≤ (sweepEndM sch ω d st0).t0 := by
          rw [sweepEndM_t0, hleg.t0_eq]; exact (H.clock_pos 0).le
        have k3 : 0 ≤ (sweepEndM sch ω d st0).t := (H.clock_pos (s + 1)).le
        have k4 := GapALegal.invLap_nonneg H.L ((sweepEndM sch ω d st0).zeroPadActive u)
        positivity
      refine ⟨le_trans (mul_le_mul_of_nonneg_right ?_ hz) h1,
        h2.trans (mul_le_mul_of_nonneg_right ?_ hz)⟩
      · have h3 : 1 - e ≤ (1 + e)⁻¹ := by
          rw [le_inv_comm₀ (by linarith) (by linarith), inv_eq_one_div, le_div_iff₀ (by linarith)]
          nlinarith
        have h4 := mul_le_mul_of_nonneg_right h3 hBlo0
        have h5 := mul_le_mul_of_nonneg_left hBlo he0
        have h6 := mul_nonneg he0 hCbr
        change B.c_broad s - err ≤ (1 + e)⁻¹ * B.c_broad s
        linarith
      · have h3 := mul_le_mul_of_nonneg_right (inv_one_sub_le' he0 (by linarith))
          (hBlo0.trans (show B.c_broad s ≤ B.C_broad s by
            obtain ⟨i, hi⟩ := hne
            obtain ⟨-, -, h1, h2⟩ := portWeight_box hW I (π.splice s) hb i hi
            exact h1.trans h2))
        have h5 := mul_le_mul_of_nonneg_left hBhi he0
        change (1 - e)⁻¹ * B.C_broad s ≤ B.C_broad s + err
        linarith
  obtain ⟨C, hMG, hθ, hψ, hMd⟩ := Hc P H g1 g2 g3 g4 g5 g6 g7 g8 hcl B hO s (sweepEndM sch ω d st0)
    joinΛ K.C_ρ ρ_sw _ _ err herr0 hlag hroom hγP hfacts
    (hb1.trans hε1) (hR.splice.mono hb1)
    (((mul_le_mul_of_nonneg_right (by linarith) hCs0).trans hCs).trans hCsm)
  exact ⟨⟨hOI, C, hMG.le, joinΛ, K.C_ρ, _, _, hlag, hroom, hθ, hψ, hMd, hCs⟩⟩

/-! ## 3. The budget -/

/-- **`budget3` covers the displacement of `sweepEndIn_of_inputs`** for `α ≤ a*/2`, `Cθ ≥ 5 C_b`. -/
theorem budget_covers {P : ScaleParams} (H : HorizonConfig P) {α Cθ C_b : ℝ}
    (hα : α ≤ Freedman.aStarPar / 2) (hCb : 0 ≤ C_b) (hC : 5 * C_b ≤ Cθ) (s : ℕ) :
    C_b * (rootEps (H.clock (s + 1)) + formClk (H.clock s)) ≤
      budget3 H α Cθ s := by
  have ht := H.clock_pos (s + 1)
  have ht1 := H.clock_le_one (s + 1)
  have hts := H.clock_pos s
  have hlog : 1 / 2 ≤ Real.log (2 / H.clock (s + 1)) := by
    have h1 : Real.log 2 ≤ Real.log (2 / H.clock (s + 1)) := by
      refine Real.log_le_log (by norm_num) ?_
      rw [le_div_iff₀ ht]; linarith
    linarith [Real.log_two_gt_d9]
  have ha0 : 0 < Freedman.aStarPar / 2 := by
    unfold Freedman.aStarPar Freedman.sPar; norm_num
  have hp := Real.rpow_pos_of_pos ht α
  have h1 : H.clock (s + 1) ^ rootExp ≤ H.clock (s + 1) ^ α :=
    Real.rpow_le_rpow_of_exponent_ge ht ht1 (hα.trans (by
      unfold rootExp lagExp Freedman.aStarPar Freedman.sPar; norm_num))
  have h2 : H.clock (s + 1) ^ (Freedman.aStarPar / 2) ≤ H.clock (s + 1) ^ α :=
    Real.rpow_le_rpow_of_exponent_ge ht ht1 hα
  have h3 : formClk (H.clock s) ≤ 2 * H.clock (s + 1) ^ (Freedman.aStarPar / 2) := by
    have h4 : H.clock s ≤ 2 * H.clock (s + 1) := by
      rw [H.clock_succ]; have := P.hq_lo; nlinarith
    have h5 : (2 : ℝ) ^ (Freedman.aStarPar / 2) ≤ 2 := by
      have := Real.rpow_le_rpow_of_exponent_le (x := 2) (by norm_num)
        (show Freedman.aStarPar / 2 ≤ 1 by unfold Freedman.aStarPar Freedman.sPar; norm_num)
      rwa [Real.rpow_one] at this
    calc formClk (H.clock s) ≤ (2 * H.clock (s + 1)) ^ (Freedman.aStarPar / 2) :=
          Real.rpow_le_rpow hts.le h4 ha0.le
      _ = 2 ^ (Freedman.aStarPar / 2) * H.clock (s + 1) ^ (Freedman.aStarPar / 2) :=
          Real.mul_rpow (by norm_num) ht.le
      _ ≤ _ := mul_le_mul_of_nonneg_right h5 (Real.rpow_nonneg ht.le _)
  have h6 : rootEps (H.clock (s + 1)) ≤ H.clock (s + 1) ^ α * Real.log (2 / H.clock (s + 1)) :=
    mul_le_mul_of_nonneg_right h1 (by linarith)
  have h7 : 2 * H.clock (s + 1) ^ α ≤ 4 * (H.clock (s + 1) ^ α * Real.log (2 / H.clock (s + 1))) := by
    nlinarith
  have h8 : 0 ≤ H.clock (s + 1) ^ α * Real.log (2 / H.clock (s + 1)) :=
    mul_nonneg hp.le (by linarith)
  unfold budget3
  calc _ ≤ C_b * (5 * (H.clock (s + 1) ^ α * Real.log (2 / H.clock (s + 1)))) :=
        mul_le_mul_of_nonneg_left (by linarith) hCb
    _ = 5 * C_b * (H.clock (s + 1) ^ α * Real.log (2 / H.clock (s + 1))) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hC h8

end

end Anderson3D.GapAJoin
