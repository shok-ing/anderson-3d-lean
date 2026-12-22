import Anderson3D.GapCCoreNum

/-!
# Part C, commit core, part 3: the `core` clause of `CommitCoreData` at one energy

`core_clause`: for the committed state, from
* `CommitRows` (rule, metric, local heat facts), the active fraction, invertibility of the terminal
  block,
* the mid-stage buffers `BufferedLegal … BfMid` and the room clause `midRoom`,
* the rooms `Buf0.AllRooms … ε₀` with `Cθ · rootEps t ≤ ε₀`,

there is a `PreCommitCore` over the buffers `Bf (s+1)` with `SecondResetInputs`, displacement within
`ε₀`, and the sharp constant after the reset within `csLevel (s+1)`. The constants `K`, `Cθ` and the
clock threshold are chosen from the reference parameters `P₀`, so before `σ`.
-/

namespace Anderson3D.GapCCore

open Anderson3D Anderson3D.StageState Anderson3D.SweepReset Anderson3D.GapCLegal
open Anderson3D.StageTrans Anderson3D.GapALegal Anderson3D.GapCRow Anderson3D.GapCForm
open Anderson3D.FullAssemblyRepaired3 Anderson3D.Stage0Discharge Anderson3D.Multiscale
open Anderson3D.GapAReset2 AndersonTools

noncomputable section

/-- Clock threshold `ht_reset2` of `PreCommitCore`. -/
def resetClock (q C₂ : ℝ) : ℝ :=
  let θ := (Freedman.sPar / 2 - Freedman.kPar) / 2
  (((q ^ Freedman.kPar - q) / 2) / (C₂ * (2 ^ θ / θ))) ^ (θ⁻¹)

lemma resetClock_pos {q C₂ : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hC₂ : 0 < C₂) : 0 < resetClock q C₂ := by
  have hθ : 0 < (Freedman.sPar / 2 - Freedman.kPar) / 2 := by
    simp only [Freedman.kPar, Freedman.aStarPar, Freedman.sPar]; norm_num
  exact Real.rpow_pos_of_pos (div_pos (half_pos (sharpSlack_pos hq0 hq1)) (by positivity)) _

set_option maxHeartbeats 1600000 in
/-- **The `core` clause of `CommitCoreData` at one energy.** -/
theorem core_clause (P₀ : ScaleParams) {C_out C₁ : ℝ} (hCo : 0 ≤ C_out) (hC₁ : 0 ≤ C₁)
    (hgap : stage0Csharp (bandDelta P₀.u P₀.v) < P₀.C_sharp) :
    ∃ K : ℝ, 0 < K ∧ ∃ Cθ : ℝ, 0 < Cθ ∧ ∃ t₀ : ℝ, 0 < t₀ ∧ t₀ ≤ 1 / 4 ∧
    ∀ (P : ScaleParams) (_ : ParEq P₀ P) (H : HorizonConfig P) (I : Buf0.Incl P) (π : Buf0.Par) (s : ℕ)
      (η : Torus3D H.L → Bool) (st : GlobalStageState H.L) (V F : Finset (Torus3D H.L))
      (leaf : Torus3D H.L → Prop) (ε₀ : ℝ),
      H.clock s ≤ t₀ → CommitRows P H η st V F leaf C_out →
      H.L ^ 3 ≤ 2 * (cst P.σ η st V F).activeSet.card →
      IsUnit (termBlockReal (cst P.σ η st V F)).det →
      BufferedLegal P H (Buf0.BfMid P H I π) (s + 1) η st → midRoom P H π C₁ (s + 1) η st →
      Buf0.AllRooms P H I π s ε₀ → Cθ * rootEps st.t ≤ ε₀ →
      ∃ (C : PreCommitCore (bufP (Buf0.Bf P H I π) (Buf0.Bf_ord P H I π) (s + 1))
          (bufH H (Buf0.Bf_ord P H I π) (s + 1)) η s st V F
          ((Buf0.BfMid P H I π).c_r (s + 1)) ((Buf0.BfMid P H I π).C_r (s + 1))
          ((Buf0.BfMid P H I π).c_A (s + 1)) ((Buf0.BfMid P H I π).C_A (s + 1)))
        (R_F C_inv : ℝ),
        SecondResetInputs C R_F (1 / (K * Real.log (2 / st.t))) C_inv
          ((Buf0.BfMid P H I π).c_κ (s + 1)) ((Buf0.BfMid P H I π).C_κ (s + 1)) ∧
        C.θ₂ ≤ ε₀ ∧
        (2 * (Buf0.Bf P H I π).M_aux (s + 1) + 2 * st.t * (Buf0.BfMid P H I π).C_r (s + 1) +
          st.t * C.θ₂) * C.θ₂ ≤ ε₀ ∧
        (1 - (5 + 12 * ((Buf0.BfMid P H I π).C_r (s + 1) / (Buf0.BfMid P H I π).c_r (s + 1)) ^ 2) *
          (C.θ₂ / (Buf0.BfMid P H I π).c_r (s + 1)))⁻¹ * C.C_sharp_comm ≤ csLevel P π (s + 1) := by
  have hcr₀ := P₀.hcr_pos
  have hcA₀ := P₀.hcA_pos
  have hCr₀ : 0 < P₀.C_r := hcr₀.trans_le P₀.hcr_le
  have hCA₀ : 0 < P₀.C_A := hcA₀.trans_le P₀.hcA_le
  have hCb₀ : 0 < P₀.C_broad := P₀.hcbroad_pos.trans_le P₀.hcbroad_le
  have hs0 : 0 < Freedman.sPar / 2 := by unfold Freedman.sPar; norm_num
  -- the constants
  obtain ⟨Ca, hCa, C₁', hC₁', t₁, ht₁, hforms⟩ := commit_core_unif P₀ hCo hC₁
  obtain ⟨C₀, R_F, K, t₂, C_D, hC₀, hRF, hK, ht₂, ht₂1, hC_D, hreset⟩ :=
    second_reset_inputs_of_lag P₀.c_r P₀.c_A (mG P₀ C_out) P₀.C_A P₀.M_aux P₀.C_r P₀.ρ_shift P₀.C_met
      P₀.c_ell hcr₀ hcA₀ hCA₀.le P₀.hMaux_pos.le hCr₀.le (by linarith [P₀.hρ_lo]) P₀.hρ_lt1 P₀.hcell_pos
  have hC₀0 : 0 ≤ C₀ := by linarith
  have hlag₀ := lagC_nonneg P₀ hCo
  obtain ⟨t₃, ht₃, ht₃4, hmarg⟩ := exists_margins P₀ (C_out := C_out) (C₀ := C₀) (C_D := C_D)
    (kappaMid_pos P₀.hq0).le (kappaMid_lt P₀.hq0 P₀.hq_lt1) (rhoMid_lt P₀).2
  obtain ⟨t₄, ht₄, ht₄1, hlog⟩ := exists_log_sq_le (K := K) hs0
    (by positivity : 0 < 1 / (lagC P₀ C_out + 1))
  set gp : ℝ := P₀.C_sharp - stage0Csharp (bandDelta P₀.u P₀.v) with hgp
  have hgp0 : 0 < gp := sub_pos.2 hgap
  have hCs₀ := P₀.hCsharp_pos
  have hf₀ := cForm_pos P₀
  have hp₀ := cP_pos P₀
  have hth₀ : 0 ≤ thC P₀ C_out C₀ := by unfold thC; positivity
  set th : ℝ := thC P₀ C_out C₀ with hth
  set Cn : ℝ := cForm P₀ * th + 4 * Ca + 1 with hCn
  have hCn0 : 0 < Cn := by positivity
  set Cp : ℝ := cP P₀ * th + 1 with hCp
  have hCp0 : 0 < Cp := by positivity
  set C₂ : ℝ := (2 * (cForm P₀ * th) + 6 * (cP P₀ * th)) * 2 * (2 * (2 + C₁)) + 1 with hC₂
  have hC₂0 : 0 < C₂ := by positivity
  obtain ⟨t₅, ht₅, ht₅4, hroot⟩ := exists_rootEps_le (by positivity : 0 < 1 / (4 * (Cn + Cp)))
  set Cθ : ℝ := |kE P₀ C_out C₀| + 2 * Cn * P₀.C_broad + 2 * Cn * P₀.C_sharp / (3 * gp) with hCθ
  have hCθ0 : 0 < Cθ := by positivity
  have hsc := sharpClock_pos P₀.hq0 P₀.hq_lt1 hC₁'
  have hrc := resetClock_pos P₀.hq0 P₀.hq_lt1 hC₂0
  refine ⟨K, hK, Cθ, hCθ0, min (min (min t₁ t₂) (min t₃ t₄))
    (min t₅ (min (sharpClock P₀.q C₁') (resetClock P₀.q C₂))), by positivity,
    (min_le_right _ _).trans ((min_le_left _ _).trans ht₅4), ?_⟩
  intro P N H I π s η st V F leaf ε₀ hcl R hfrac hTT hb hroom hR hε₀
  simp only [le_min_iff] at hcl
  obtain ⟨⟨⟨k1, k2⟩, k3, k4⟩, k5, k6, k7⟩ := hcl
  -- clocks
  have hT := H.clock_pos s
  have hT1 : H.clock s ≤ 1 := k2.trans ht₂1
  have hst : st.t = P.q * H.clock s := by rw [hb.legal.t_eq, hb.stage_eq, H.clock_succ]
  have hstT : st.t ≤ H.clock s := by rw [hst]; exact mul_le_of_le_one_left hT.le P.hq_lt1.le
  have ht := R.t_pos
  have ht1 := R.t_le1
  set X := rootEps st.t with hX
  have hX0 : 0 < X := rootEps_pos ht ht1
  have hXs : X ≤ 1 / (4 * (Cn + Cp)) := hroot _ ht (hstT.trans k5)
  have hXs' : (Cn + Cp) * X ≤ 1 / 4 := by
    calc _ ≤ (Cn + Cp) * (1 / (4 * (Cn + Cp))) := mul_le_mul_of_nonneg_left hXs (by positivity)
      _ = _ := by field_simp
  have hCnX : Cn * X ≤ 1 / 4 := by linarith [mul_pos hCp0 hX0, add_mul Cn Cp X]
  have hCpX : Cp * X ≤ 1 / 4 := by linarith [mul_pos hCn0 hX0, add_mul Cn Cp X]
  -- constants of `P`
  have eth : thC P C_out C₀ = th := by simp only [hth, thC, lagC, N.C_A]
  have elA : lA P = lA P₀ := by simp only [lA, N.M_aux, N.C_r]
  have ef : cForm P = cForm P₀ := by simp only [cForm, N.c_r, N.C_r]
  have ep : cP P = cP P₀ := by simp only [cP, elA, N.c_r, N.c_A]
  have ek : kE P C_out C₀ = kE P₀ C_out C₀ := by
    simp only [kE, thC, lA, cG, cRow, mG, psC, psiC, defC, lagC, fC, diagC, N.c_r, N.C_r, N.c_A, N.C_A,
      N.M_aux, N.C_sp]
  have emG : mG P C_out = mG P₀ C_out := by simp only [mG, diagC, N.C_r, N.c_A]
  have elag : lagC P C_out = lagC P₀ C_out := by simp only [lagC, N.C_A]
  have eκ : kappaMid P.q = kappaMid P₀.q := by rw [N.q]
  have eρ : rhoMid P = rhoMid P₀ := by simp only [rhoMid, ScaleParams.w, N.q, N.ρ_shift]
  have M := hmarg P N.toNumEq st.t ht (hstT.trans k3)
  -- rooms
  have hε₀0 : 0 ≤ ε₀ := le_trans (by positivity) hε₀
  have hkX : kE P C_out C₀ * X ≤ ε₀ := by
    refine le_trans (mul_le_mul_of_nonneg_right ?_ hX0.le) hε₀
    rw [ek, hCθ]
    have := le_abs_self (kE P₀ C_out C₀)
    have h1 : 0 ≤ 2 * Cn * P₀.C_broad := by positivity
    have h2 : 0 ≤ 2 * Cn * P₀.C_sharp / (3 * gp) := by positivity
    linarith
  have hbrX : 2 * (Cn * X) * P.C_broad ≤ ε₀ := by
    refine le_trans ?_ hε₀
    rw [N.C_broad, show 2 * (Cn * X) * P₀.C_broad = 2 * Cn * P₀.C_broad * X by ring]
    refine mul_le_mul_of_nonneg_right ?_ hX0.le
    have h1 := abs_nonneg (kE P₀ C_out C₀)
    have h2 : 0 ≤ 2 * Cn * P₀.C_sharp / (3 * gp) := by positivity
    rw [hCθ]; linarith
  have hshX : 2 * (Cn * X) * P.C_sharp ≤
      3 * ε₀ * (P.C_sharp - stage0Csharp (bandDelta P.u P.v)) := by
    rw [N.C_sharp, N.u, N.v, ← hgp]
    have h1 : 2 * Cn * P₀.C_sharp / (3 * gp) * X ≤ ε₀ := by
      refine le_trans (mul_le_mul_of_nonneg_right ?_ hX0.le) hε₀
      have h1 := abs_nonneg (kE P₀ C_out C₀)
      have h2 : 0 ≤ 2 * Cn * P₀.C_broad := by positivity
      rw [hCθ]; linarith
    calc _ = 3 * gp * (2 * Cn * P₀.C_sharp / (3 * gp) * X) := by field_simp
      _ ≤ 3 * gp * ε₀ := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = _ := by ring
  -- the two halves
  obtain ⟨ε, c_b, C_b, D, C_sh, he0, he, hcb, hbr, hsh, hD0, hD2, hDs, FM⟩ :=
    hforms P N H I π s η st V F leaf k1 R hfrac hb hroom
  set Bm := Buf0.BfMid P H I π with hBm
  set Bo := Buf0.Bf P H I π with hBo
  have hOm := Buf0.BfMid_ord P H I π
  have hOo := Buf0.Bf_ord P H I π
  obtain ⟨NF, hU, hB, hθE, hLθ, hκθ⟩ := R.nonForm hOm hOo hb hC₀0 hC_D
    (kappaMid_pos P.hq0).le (kappaMid_lt P.hq0 P.hq_lt1).le (hR.commit.mono hkX)
    hroom.shifted hroom.fourth (by rw [eκ, eρ]; exact M)
  set θ := theta2 P C_out C₀ st.t with hθ
  have hθX : θ = th * X := by rw [hθ, theta2_eq, eth]
  have hθ0 : 0 ≤ θ := NF.hθ0
  have hθ1 : θ ≤ 1 := hθE.trans M.e1
  have hcp : 0 < Bm.c_r (s + 1) := P.hcr_pos.trans_le (Bm.hc_r _)
  have hAp : 0 < Bm.c_A (s + 1) := P.hcA_pos.trans_le (Bm.hc_A _)
  have hcC := hOm.r_le (s + 1)
  have hCr0 := hcp.trans_le hcC
  have hMa0 := hOo.M_aux_pos (s + 1)
  have hL0 : 0 ≤ 2 * Bo.M_aux (s + 1) + 2 * st.t * Bm.C_r (s + 1) + st.t * θ := by positivity
  have hL : 2 * Bo.M_aux (s + 1) + 2 * st.t * Bm.C_r (s + 1) + st.t * θ ≤ lA P := by
    have h1 : st.t * Bm.C_r (s + 1) ≤ 1 * P.C_r := mul_le_mul ht1 (Bm.hC_r _) hCr0.le zero_le_one
    have h2 : st.t * θ ≤ 1 := (mul_le_of_le_one_left hθ0 ht1).trans hθ1
    have h3 := Bo.hM_aux (s + 1)
    unfold lA; linarith
  obtain ⟨f0, f1, p0, p1⟩ := form_errs P (Bm.hc_r (s + 1)) hcC (Bm.hC_r (s + 1)) (Bm.hc_A (s + 1))
    hL0 hL hθ0
  set εf := (5 + 12 * (Bm.C_r (s + 1) / Bm.c_r (s + 1)) ^ 2) * (θ / Bm.c_r (s + 1)) with hεf
  set εp := 2 * θ / Bm.c_r (s + 1) +
    2 * (2 * Bo.M_aux (s + 1) + 2 * st.t * Bm.C_r (s + 1) + st.t * θ) * θ / Bm.c_A (s + 1) with hεp
  have f2 : εf ≤ cForm P₀ * th * X := f1.trans (le_of_eq (by rw [ef, hθX]; ring))
  have p2 : εp ≤ cP P₀ * th * X := p1.trans (le_of_eq (by rw [ep, hθX]; ring))
  have hεX : ε ≤ 4 * Ca * X := by
    have h1 := entering_rpow_le ht P.hq_lo hT hst hs0.le (by unfold Freedman.sPar; norm_num)
    have h2 := rpow_le_two_rootEps ht ht1 (e := Freedman.sPar / 2) le_rfl
    calc ε ≤ Ca * H.clock s ^ (Freedman.sPar / 2) := he
      _ ≤ Ca * (4 * X) := mul_le_mul_of_nonneg_left (by linarith) hCa.le
      _ = _ := by ring
  have hsum : εf + ε ≤ Cn * X := by
    have : Cn * X = cForm P₀ * th * X + 4 * Ca * X + X := by rw [hCn]; ring
    linarith
  have f4 : εf ≤ 1 / 4 := by linarith
  have p4 : εp ≤ 1 / 4 := by
    have : Cp * X = cP P₀ * th * X + X := by rw [hCp]; ring
    linarith
  obtain ⟨m1, m2⟩ := FM.broad εf ε₀ f0 f4 hR ((mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hsum zero_le_two) (P.hcbroad_pos.trans_le P.hcbroad_le).le).trans hbrX)
  have m3 := FM.sharp εf ε₀ f0 f4 hε₀0 hR ((mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hsum zero_le_two) P.hCsharp_pos.le).trans hshX)
  have m4 : ((1 - εf)⁻¹ * (1 + εp) ^ 2 - 1) * D ≤
      C₂ * H.clock s ^ (Freedman.sPar / 2) * Real.log (2 / H.clock s) := by
    have h1 := sharp_factor_le f0 (by linarith) p0 (by linarith : εp ≤ 1)
    have h2 := rootEps_le_entering P.hq_lo P.hq_lt1 hT hT1 hst
    set Y := H.clock s ^ (Freedman.sPar / 2) * Real.log (2 / H.clock s) with hY
    have hY0 : 0 ≤ Y := by linarith [hX0]
    have h3 : 2 * εf + 6 * εp ≤ (2 * (cForm P₀ * th) + 6 * (cP P₀ * th)) * (2 * Y) := by
      calc _ ≤ (2 * (cForm P₀ * th) + 6 * (cP P₀ * th)) * X := by linarith
        _ ≤ _ := mul_le_mul_of_nonneg_left h2 (by positivity)
    calc _ ≤ (2 * εf + 6 * εp) * D := mul_le_mul_of_nonneg_right (by linarith) hD0
      _ ≤ (2 * (cForm P₀ * th) + 6 * (cP P₀ * th)) * (2 * Y) * (2 * (2 + C₁)) :=
          mul_le_mul h3 hD2 hD0 (by positivity)
      _ ≤ C₂ * Y := by rw [hC₂]; linarith
      _ = _ := by rw [hY]; ring
  let C : PreCommitCore (bufP Bo hOo (s + 1)) (bufH H hOo (s + 1)) η s st V F
      (Bm.c_r (s + 1)) (Bm.C_r (s + 1)) (Bm.c_A (s + 1)) (Bm.C_A (s + 1)) :=
    { hTT_comm := hTT
      M_A' := _, M_G := _, M_diag := _, ρ_comm := _, H_comm := _, C_sp_comm := _
      c_broad_comm := c_b, C_broad_comm := C_b, D_sharp_comm := D, C_sharp_comm := C_sh
      θ₂ := θ
      ψ₂ := psi2 P C_out C₀ st.t
      C₁ := C₁', C₂ := C₂
      hcr12 := NF.hcr12
      hMA' := NF.hMA'
      hMG := NF.hMG
      hMdiag := NF.hMdiag
      hHcomm := NF.hHcomm
      hCsp_comm := NF.hCsp_comm
      hcb_comm := hcb
      hθ0 := NF.hθ0
      hθ4 := NF.hθ4
      hψ0 := NF.hψ0
      hC₁ := hC₁'
      hC₂ := hC₂0
      hGdiag_comm := NF.hGdiag_comm
      hr_margin := NF.hr_margin
      hA_margin := NF.hA_margin
      hB_comm := NF.hB_comm
      hB_margin := NF.hB_margin
      hH_in := NF.hH_in
      hH_margin := NF.hH_margin
      hsp_comm := NF.hsp_comm
      hsp_near := NF.hsp_near
      hmet_far := NF.hmet_far
      hsp_far := NF.hsp_far
      hbroad_comm := hbr
      hsharp_comm := hsh
      hD_nn := hD0
      hD_pre_slack := hDs
      hform_margin := ⟨show εf < 1 by linarith, show εp < 1 by linarith, m1, m2, m4, m3.trans (csMain_le I π (s + 1))⟩
      ht_sweep := by
        change H.clock s ≤ sharpClock P.q C₁'
        rw [N.q]; exact k6
      ht_reset2 := by
        change H.clock s ≤ resetClock P.q C₂
        rw [N.q]; exact k7 }
  have hsub : ∀ i ∈ (cst P.σ η st V F).activeSet, i ∈ st.activeSet := fun _ hi =>
    (StageTrans.applySimultaneousCommit_site_surv st P.σ η V F hi).1
  have hlagB : (K * Real.log (2 / st.t)) ^ 2 * lagB P C_out st.t ≤ 1 := by
    have h1 := hlog st.t ht (hstT.trans k4)
    unfold lagB
    rw [elag]
    calc _ = lagC P₀ C_out * ((K * Real.log (2 / st.t)) ^ 2 * st.t ^ (Freedman.sPar / 2)) := by ring
      _ ≤ lagC P₀ C_out * (1 / (lagC P₀ C_out + 1)) := mul_le_mul_of_nonneg_left h1 hlag₀
      _ ≤ 1 := by rw [mul_one_div, div_le_one (by positivity)]; linarith
  have hJ := hreset (bufP Bo hOo (s + 1)) (bufH H hOo (s + 1)) η s st V F _ _ _ _ C ht hcp hcC hAp
    (hAp.le.trans (hOm.A_le _)) (N.c_r ▸ Bo.hc_r (s + 1)) (N.c_A ▸ Bo.hc_A (s + 1))
    (N.C_A ▸ Bo.hC_A (s + 1)) (N.M_aux ▸ Bo.hM_aux (s + 1)) (N.C_r ▸ Bo.hC_r (s + 1)) N.ρ_shift.le
    N.C_met.le emG.le N.c_ell.ge (hstT.trans k2)
    (fun i hi => ⟨(hb.r_buf i (hsub i hi)).1, (hb.r_buf i (hsub i hi)).2.2⟩)
    (fun i hi => ⟨(hb.A_buf i (hsub i hi)).1, (hb.A_buf i (hsub i hi)).2.1⟩)
    (fun i hi => (hb.a_buf i (hsub i hi)).trans (by
      change _ ≤ Bo.M_aux (s + 1); linarith [hR.commit.M_aux]))
    (fun i hi => (hb.legal.ell_bounds i (hsub i hi)).1) R.met (lagB P C_out st.t) (bPlusB P C_out st.t)
    hU hB hlagB rfl rfl hθ1 le_rfl (Bm.c_κ (s + 1)) (Bm.C_κ (s + 1))
    (by change Bo.c_κ (s + 1) ≤ Bm.c_κ (s + 1) - 2 * θ / Bm.c_r (s + 1) ^ 2
        linarith [hR.commit.c_κ, hκθ.trans hkX])
    (by change Bm.C_κ (s + 1) + 2 * θ / Bm.c_r (s + 1) ^ 2 ≤ Bo.C_κ (s + 1)
        linarith [hR.commit.C_κ, hκθ.trans hkX])
  exact ⟨C, R_F, resetCinv C₀ st.t, hJ, hθE.trans hkX, hLθ.trans hkX, m3⟩

end

end Anderson3D.GapCCore
