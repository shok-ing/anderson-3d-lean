import Anderson3D.MasterRepairMaster

/-!
# Master repair 3: the repaired master theorem at the CANONICAL stage-0 datum

`MasterRepair.RepairedUniformFamilyS0` asks for the repaired inputs at EVERY
`S0 : Stage0StartData P H`, although its master proof uses only
`S0 := mkMultiscaleStartData …`.  A generic `S0` only meets its bounds with the constants of `P`
themselves, which leaves no buffer at stage 0.  Here:

* `RepairedUniformFamilyCanon`: the same family, but `inputs` / `geometry` and their constant
  bounds are asked only at `mkMultiscaleStartData … H ht0`, for horizons with
  `ht0 : H.clock 0 ≤ stage0TimeThresh …` (which the proof has available);
* `RepairedUniformFamilyCanon.ofS0`: the old all-`S0` family is a special case;
* `anderson3d_pure_AC_of_repaired_family_canon`: the original conclusion.  The proof is that of
  `MasterRepair.anderson3d_pure_AC_of_repaired_family_S0`, with the four uses of the family
  instantiated at `ht0_st0`.
-/

namespace Anderson3D.Multiscale.MasterRepair

open scoped BigOperators ENNReal NNReal Matrix ComplexOrder Classical
open Filter MeasureTheory Set Topology
open Anderson3D
open Anderson3D.Operator
open Anderson3D.StageState
open Anderson3D.Stage0Discharge
open Anderson3D.StageTrans
open AndersonTools

open private torus_error_vanishes_of_t_zero omissionMaskV_flip omissionMaskY_full clearing_mark_prob_bounds horizon_omission_mask_V_props horizon_omission_mask_Y_props horizon_omission_mask_realize from Anderson3D.MasterRepairMaster

noncomputable section

/-- **Repaired uniform family at the canonical stage-0 datum.** As
`MasterRepair.RepairedUniformFamilyS0`, but the inputs and the run-tied geometry contract are only
required for the run started from `mkMultiscaleStartData … H ht0`. -/
structure RepairedUniformFamilyCanon (a b : ℝ) (ha : -6 < a) (hab : a ≤ b) (hb : b < 6) where
  q : ℝ
  hq_lo : 3 / 4 < q
  hq_lt1 : q < 1
  Nc : ℕ
  hNc : 1 ≤ Nc
  σ_exec : ℝ
  hσ_exec_pos : 0 < σ_exec
  C_ord_cut : ℝ
  C_heat_cut : ℝ
  c_fail : ℝ
  γ_fail : ℝ
  C_chi : ℝ
  C_u : ℝ
  C_exp : ℝ
  C_guard : ℝ
  C_clr_rad : ℝ
  c_ord_cut : ℝ
  c_clr_cut : ℝ
  hCord_nn : 0 ≤ C_ord_cut
  hCheat_nn : 0 ≤ C_heat_cut
  hcfail_pos : 0 < c_fail
  hγfail_pos : 0 < γ_fail
  hCchi_ge1 : 1 ≤ C_chi
  hCu_ge1 : 1 ≤ C_u
  hCexp_ge1 : 1 ≤ C_exp
  hCguard_ge1 : 1 ≤ C_guard
  hCclr_ge1 : 1 ≤ C_clr_rad
  hcord_pos : 0 < c_ord_cut
  hcclr_pos : 0 < c_clr_cut
  inputs : ∀ (σ : ℝ) (hσ0 : 0 < σ) (hσ_lt : σ < min σ_exec (stage0SigmaThresh a b))
    (H : HorizonConfig (mkMultiscaleScaleParams ha hab hb q hq_lo hq_lt1 Nc hNc σ hσ0
      (lt_of_lt_of_le hσ_lt (min_le_right _ _))))
    (_ht0 : H.clock 0 ≤ stage0TimeThresh (bandDelta (bandU a b) (bandV a b))),
    GapC.RepairedStageReplayInputs (mkMultiscaleScaleParams ha hab hb q hq_lo hq_lt1 Nc hNc σ hσ0
      (lt_of_lt_of_le hσ_lt (min_le_right _ _))) H
  geometry : ∀ (σ : ℝ) (hσ0 : 0 < σ) (hσ_lt : σ < min σ_exec (stage0SigmaThresh a b))
    (H : HorizonConfig (mkMultiscaleScaleParams ha hab hb q hq_lo hq_lt1 Nc hNc σ hσ0
      (lt_of_lt_of_le hσ_lt (min_le_right _ _))))
    (ht0 : H.clock 0 ≤ stage0TimeThresh (bandDelta (bandU a b) (bandV a b))),
    GapC.RunGeometryContract (mkMultiscaleScaleParams ha hab hb q hq_lo hq_lt1 Nc hNc σ hσ0
      (lt_of_lt_of_le hσ_lt (min_le_right _ _))) H
      (mkMultiscaleStartData ha hab hb q hq_lo hq_lt1 Nc hNc σ hσ0
        (lt_of_lt_of_le hσ_lt (min_le_right _ _)) H ht0) (inputs σ hσ0 hσ_lt H ht0)
  hconsts : ∀ σ hσ0 hσ_lt H ht0,
    let I := inputs σ hσ0 hσ_lt H ht0
    I.sw.C_ord_cut ≤ C_ord_cut ∧
    I.ht.C_heat_cut ≤ C_heat_cut ∧
    c_fail ≤ I.sw.c_tile_fail ∧ γ_fail ≤ I.sw.γ_tile_fail ∧
    c_fail ≤ I.ht.c_heat_fail ∧ γ_fail ≤ I.ht.γ_heat_fail ∧
    I.sw.C_chi ≤ C_chi ∧ I.sw.C_u ≤ C_u
  hgeom_consts : ∀ σ hσ0 hσ_lt H ht0,
    let G := geometry σ hσ0 hσ_lt H ht0
    G.C_exp ≤ C_exp ∧ G.C_guard ≤ C_guard ∧ G.C_clr_rad ≤ C_clr_rad ∧
    G.c_ord_cut ≤ c_ord_cut ∧ G.c_clr_cut ≤ c_clr_cut

/-- The all-`S0` family is a special case of the canonical one. -/
def RepairedUniformFamilyCanon.ofS0 {a b : ℝ} {ha : -6 < a} {hab : a ≤ b} {hb : b < 6}
    (F : RepairedUniformFamilyS0 a b ha hab hb) : RepairedUniformFamilyCanon a b ha hab hb where
  q := F.q
  hq_lo := F.hq_lo
  hq_lt1 := F.hq_lt1
  Nc := F.Nc
  hNc := F.hNc
  σ_exec := F.σ_exec
  hσ_exec_pos := F.hσ_exec_pos
  C_ord_cut := F.C_ord_cut
  C_heat_cut := F.C_heat_cut
  c_fail := F.c_fail
  γ_fail := F.γ_fail
  C_chi := F.C_chi
  C_u := F.C_u
  C_exp := F.C_exp
  C_guard := F.C_guard
  C_clr_rad := F.C_clr_rad
  c_ord_cut := F.c_ord_cut
  c_clr_cut := F.c_clr_cut
  hCord_nn := F.hCord_nn
  hCheat_nn := F.hCheat_nn
  hcfail_pos := F.hcfail_pos
  hγfail_pos := F.hγfail_pos
  hCchi_ge1 := F.hCchi_ge1
  hCu_ge1 := F.hCu_ge1
  hCexp_ge1 := F.hCexp_ge1
  hCguard_ge1 := F.hCguard_ge1
  hCclr_ge1 := F.hCclr_ge1
  hcord_pos := F.hcord_pos
  hcclr_pos := F.hcclr_pos
  inputs := fun σ hσ0 hσ_lt H ht0 => F.inputs σ hσ0 hσ_lt H
    (mkMultiscaleStartData ha hab hb F.q F.hq_lo F.hq_lt1 F.Nc F.hNc σ hσ0
      (lt_of_lt_of_le hσ_lt (min_le_right _ _)) H ht0)
  geometry := fun σ hσ0 hσ_lt H ht0 => F.geometry σ hσ0 hσ_lt H
    (mkMultiscaleStartData ha hab hb F.q F.hq_lo F.hq_lt1 F.Nc F.hNc σ hσ0
      (lt_of_lt_of_le hσ_lt (min_le_right _ _)) H ht0)
  hconsts := fun σ hσ0 hσ_lt H ht0 => F.hconsts σ hσ0 hσ_lt H
    (mkMultiscaleStartData ha hab hb F.q F.hq_lo F.hq_lt1 F.Nc F.hNc σ hσ0
      (lt_of_lt_of_le hσ_lt (min_le_right _ _)) H ht0)
  hgeom_consts := fun σ hσ0 hσ_lt H ht0 => F.hgeom_consts σ hσ0 hσ_lt H
    (mkMultiscaleStartData ha hab hb F.q F.hq_lo F.hq_lt1 F.Nc F.hNc σ hσ0
      (lt_of_lt_of_le hσ_lt (min_le_right _ _)) H ht0)

/-- **Repaired master theorem at the canonical stage-0 datum.** Same conclusion as
`Anderson3D.Multiscale.anderson3d_pure_AC_of_stage_replay_inputs`. -/
theorem anderson3d_pure_AC_of_repaired_family_canon
    {a b : ℝ} (ha : -6 < a) (hab : a ≤ b) (hb : b < 6)
    (F : RepairedUniformFamilyCanon a b ha hab hb) :
    ∃ σ₀ : ℝ, 0 < σ₀ ∧
      ∀ σ : ℝ, 0 < σ → σ < σ₀ →
        ∃ u v : ℝ, -6 < u ∧ u < a ∧ b < v ∧ v < 6 ∧
          ∀ᵐ ω ∂bernoulliMeasure3D,
            (∀ x : Site3D, (spectralMeasure σ ω x).singularPart volume (Set.Ioo u v) = 0) ∧
            (∀ c d : ℝ, u ≤ c → c < d → d ≤ v →
              ∃ x : Site3D, 0 < spectralMeasure σ ω x (Set.Ioo c d)) := by
  have huv := bandUV_spec ha hab hb
  have hδ : 0 < bandDelta (bandU a b) (bandV a b) := bandDelta_pos huv.1 huv.2.2.2.1
  have hq0 : 0 < F.q := by linarith [F.hq_lo]
  have habs_pos : 0 < |Real.log F.q| := abs_pos.mpr (Real.log_neg hq0 F.hq_lt1).ne
  -- Step 1: Collect uniform small-`t` thresholds!
  obtain ⟨t_pend, c_p, htpend_pos, htpend_half, hcp_pos, hξp_pos, hpend_thm⟩ :=
    pendWitness_prob_and_split_uniform hq0 F.hq_lt1 F.Nc F.hCord_nn F.hCheat_nn F.hcfail_pos
      F.hγfail_pos F.hCchi_ge1 F.hCexp_ge1 F.hCguard_ge1
  let ξ_p : ℝ := min (F.γ_fail * Freedman.alphaPar) ((1 / 10 : ℝ) * Freedman.nuPar)
  obtain ⟨t_disc, C_disc, htdisc_pos, _, hCdisc_nn, hdisc_thm⟩ :=
    globalDiscardEvent_prob_le hq0 F.hq_lt1 F.Nc F.hCord_nn F.hCheat_nn F.hcfail_pos
      F.hγfail_pos F.hCchi_ge1
  obtain ⟨t_sp, htsp_pos, _, hsp_thm⟩ := spatialCountAlarm_prob_le_exp_neg_P hq0 F.hq_lt1 F.hCchi_ge1
  let C_cubic : ℝ := (1 + 1 / |Real.log F.q|) * ((F.C_heat_cut + 37) + ((F.Nc : ℝ) + 2) * (F.C_ord_cut + 37))
  let t_dag : ℝ := Real.exp (-(C_cubic / ((F.c_fail / 2) * (min 1 (F.γ_fail / 4)) ^ 4)))
  obtain ⟨t_clr1, htclr1_pos, _, hclr1_bd⟩ :=
    const_mul_rpow_le_rpow (C := 4 * F.C_chi) (β₁ := Freedman.chiPar) (β₂ := Freedman.K0Par)
      (by have := F.hCchi_ge1; positivity) (by unfold Freedman.chiPar Freedman.K0Par; norm_num)
  obtain ⟨t_clr2, htclr2_pos, _, hclr2_bd⟩ :=
    const_mul_rpow_le_rpow (C := F.C_clr_rad) (β₁ := 4) (β₂ := Freedman.K0Par)
      (by have := F.hCclr_ge1; positivity) (by unfold Freedman.K0Par; norm_num)
  let C_clr_vol : ℝ := (5 * F.C_clr_rad) ^ 3 * (2 * Real.exp (Freedman.AtailPar * |Real.log F.q|))
  have hA_gt24 : (24 : ℝ) < Freedman.AtailPar / 2 := by
    unfold Freedman.AtailPar Freedman.alphaPar Freedman.nuPar Freedman.K0Par; norm_num
  obtain ⟨t_clr3, htclr3_pos, _, hclr3_bd⟩ :=
    const_mul_rpow_le_rpow (C := C_clr_vol) (β₁ := 12) (β₂ := Freedman.AtailPar / 2)
      (by dsimp only [C_clr_vol]; have := F.hCclr_ge1; positivity) (by linarith)
  let c_clr0 : ℝ := min (c_p * F.q ^ ξ_p) (F.c_fail / 2)
  have hcclr0_pos : 0 < c_clr0 :=
    lt_min (mul_pos hcp_pos (Real.rpow_pos_of_pos hq0 _)) (by linarith [F.hcfail_pos])
  let c_clr_n : ℝ := c_clr0 / 2
  have hcclrn_pos : 0 < c_clr_n := by dsimp only [c_clr_n]; linarith
  obtain ⟨t_clr4, htclr4_pos, _, hclr4_bd⟩ :=
    poly_log_mul_exp_neg_rpow_le (C_pre := 3 * (5 * F.C_clr_rad) ^ 3) (p_pow := 12)
      (c_e := c_clr0) (c_t := c_clr_n) (γ := ξ_p)
      (by have := F.hCclr_ge1; positivity) (by norm_num) (by dsimp only [c_clr_n]; linarith) hξp_pos
  let t_master : ℝ :=
    min (stage0TimeThresh (bandDelta (bandU a b) (bandV a b))) <|
    min t_pend <| min t_disc <| min t_sp <| min t_dag <|
    min t_clr1 <| min t_clr2 <| min t_clr3 t_clr4
  have htmast_pos : 0 < t_master :=
    lt_min (stage0TimeThresh_pos hδ) <| lt_min htpend_pos <| lt_min htdisc_pos <| lt_min htsp_pos <|
    lt_min (Real.exp_pos _) <| lt_min htclr1_pos <| lt_min htclr2_pos <| lt_min htclr3_pos htclr4_pos
  let σ₀ : ℝ := min F.σ_exec (min (stage0SigmaThresh a b) (Real.sqrt t_master / 2))
  have hσ0_pos : 0 < σ₀ :=
    lt_min F.hσ_exec_pos (lt_min (stage0SigmaThresh_pos ha hab hb) (by positivity))
  refine ⟨σ₀, hσ0_pos, fun σ hσ_pos hσ_lt => ?_⟩
  have hσ_F : σ < min F.σ_exec (stage0SigmaThresh a b) :=
    lt_min (lt_of_lt_of_le hσ_lt (min_le_left _ _))
      (lt_of_lt_of_le hσ_lt ((min_le_right _ _).trans (min_le_left _ _)))
  have hσ_st0 : σ < stage0SigmaThresh a b := lt_of_lt_of_le hσ_F (min_le_right _ _)
  have h4σ2_mast : 4 * σ ^ 2 ≤ t_master := by
    have h1 : σ < Real.sqrt t_master / 2 :=
      lt_of_lt_of_le hσ_lt ((min_le_right _ _).trans (min_le_right _ _))
    have h2 : 2 * σ < Real.sqrt t_master := by linarith
    have hsq := pow_le_pow_left₀ (by linarith) h2.le 2
    rw [Real.sq_sqrt htmast_pos.le] at hsq; linarith
  have h4σ2_le1 : 4 * σ ^ 2 ≤ 1 :=
    h4σ2_mast.trans ((min_le_right _ _).trans ((min_le_left _ _).trans (htpend_half.trans (by norm_num))))
  -- Step 2: Construct `P : ScaleParams` and `(u, v)`!
  let P : ScaleParams := mkMultiscaleScaleParams ha hab hb F.q F.hq_lo F.hq_lt1 F.Nc F.hNc σ hσ_pos hσ_st0
  refine ⟨P.u, P.v, P.hu_gt, huv.2.1, huv.2.2.1, P.hv_lt, ?_⟩
  -- Step 3: Constants for `TraceBridge.ae_pure_ac_and_full_spectrum_of_torus_omission_masks`!
  let K_peak : ℝ := TraceBridge.torusPeakBaseInterval σ P.u P.v P.C_r P.c_r P.C_U
  have hlogK_pos : 0 < Real.log K_peak := Real.log_pos (TraceBridge.torusPeakBaseInterval_gt_one σ P.u P.v P.C_r P.c_r P.C_U)
  let c₁ : ℝ := 1 / (4 * Real.log K_peak)
  have hc1_pos : 0 < c₁ := by dsimp only [c₁]; positivity
  have hc1K : c₁ * Real.log K_peak ≤ 1 / 4 := by
    dsimp only [c₁]; field_simp [hlogK_pos.ne']; exact le_rfl
  let θ₁ : ℝ := 1 - 2 * Freedman.aPar - 3 * Freedman.uPar
  let β₁ : ℝ := 3 * Freedman.uPar
  let θ₂ : ℝ := Freedman.AtailPar / 2
  let β₂ : ℝ := 1 + Freedman.ehPar
  have hθ1_pos : 0 < θ₁ := Freedman.late_cascade_exponent_pos
  have hθ2_pos : 0 < θ₂ := div_pos Freedman.AtailPar_pos two_pos
  have hβ2_pos : 0 < β₂ := by unfold β₂ Freedman.ehPar; norm_num
  let C_ord_p : ℝ := (5 * F.C_u) ^ 3 * (2 * F.q * (1 - F.q))⁻¹
  have hCordp_nn : 0 ≤ C_ord_p := by
    have := sub_pos.mpr F.hq_lt1; have := F.hCu_ge1; dsimp only [C_ord_p]; positivity
  have h1q1_pos : 0 < 1 - F.q ^ θ₁ := sub_pos.mpr (Real.rpow_lt_one hq0.le F.hq_lt1 hθ1_pos)
  have h1q2_pos : 0 < 1 - F.q ^ θ₂ := sub_pos.mpr (Real.rpow_lt_one hq0.le F.hq_lt1 hθ2_pos)
  let C_V_pol : ℝ :=
    125 * (C_ord_p * F.c_ord_cut ^ (θ₁ / β₁) / (1 - F.q ^ θ₁) +
      F.c_clr_cut ^ (θ₂ / β₂) / (1 - F.q ^ θ₂))
  let n₀ : ℕ := max 1 (Nat.ceil (3584 * C_V_pol) + 1)
  have hn0_ge1 : 1 ≤ n₀ := le_max_left _ _
  have hn0_bd : 3584 * C_V_pol ≤ (n₀ : ℝ) := by
    have h1 : (Nat.ceil (3584 * C_V_pol) + 1 : ℕ) ≤ n₀ := le_max_right _ _
    have h2 : (3584 * C_V_pol : ℝ) ≤ (Nat.ceil (3584 * C_V_pol) : ℝ) := Nat.le_ceil _
    have h3 : ((Nat.ceil (3584 * C_V_pol) + 1 : ℕ) : ℝ) ≤ (n₀ : ℝ) := Nat.cast_le.mpr h1
    push_cast at h3; linarith only [h2, h3]
  let ζ : ℝ := ξ_p / β₂
  have hζ0 : 0 < ζ := div_pos hξp_pos hβ2_pos
  have hζ1 : ζ ≤ 1 := by
    dsimp only [ζ, ξ_p, β₂]
    have h1 : min (F.γ_fail * Freedman.alphaPar) ((1 / 10 : ℝ) * Freedman.nuPar) ≤
        (1 / 10 : ℝ) * Freedman.nuPar := min_le_right _ _
    have h2 : (1 / 10 : ℝ) * Freedman.nuPar ≤ 1 + Freedman.ehPar := by
      unfold Freedman.nuPar Freedman.ehPar; norm_num
    exact (div_le_one hβ2_pos).mpr (h1.trans h2)
  let θ_late_raw : ℝ := maskSplitFrac * min θ₁ θ₂
  have hθlate_pos : 0 < θ_late_raw := mul_pos (by unfold maskSplitFrac; norm_num) (lt_min hθ1_pos hθ2_pos)
  let θ : ℝ := min (θ_late_raw / 2) (Freedman.AtailPar / 2 - 61)
  have hθ_pos : 0 < θ := lt_min (by linarith) Freedman.discard_exponent_pos
  let c_Y_raw : ℝ := c_clr_n * (F.c_clr_cut ^ (-ζ))
  have hcYraw_pos : 0 < c_Y_raw := mul_pos hcclrn_pos (Real.rpow_pos_of_pos F.hcclr_pos _)
  let c_Y : ℝ := c_Y_raw / 2
  have hcY_pos : 0 < c_Y := by dsimp only [c_Y]; linarith
  -- Bound `n^3 * exp(-c_Y_raw * n^ζ) ≤ C_n3 * exp(-c_Y * n^ζ)`
  have hn3_exp_bd : ∃ C_n3 : ℝ, 0 ≤ C_n3 ∧
      ∀ n : ℕ, 1 ≤ n → (n : ℝ) ^ 3 * Real.exp (-c_Y_raw * (n : ℝ) ^ ζ) ≤
        C_n3 * Real.exp (-c_Y * (n : ℝ) ^ ζ) := by
    let M : ℕ := Nat.ceil (3 / ζ)
    have hM_ge : (3 : ℝ) ≤ (M : ℝ) * ζ := (div_le_iff₀ hζ0).mp (Nat.le_ceil (3 / ζ))
    let C_n3 : ℝ := (Nat.factorial M : ℝ) / c_Y ^ M
    refine ⟨C_n3, by dsimp only [C_n3]; positivity, fun n hn => ?_⟩
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
    have hpow_le := Real.pow_div_factorial_le_exp (c_Y * (n : ℝ) ^ ζ) (by positivity) M
    have hn3_le : (n : ℝ) ^ 3 ≤ ((n : ℝ) ^ ζ) ^ M := by
      rw [← Real.rpow_natCast ((n : ℝ) ^ ζ) M, ← Real.rpow_mul hn_pos.le, mul_comm ζ (M : ℝ),
        show (n : ℝ) ^ (3 : ℕ) = (n : ℝ) ^ (3 : ℝ) from (Real.rpow_natCast _ 3).symm]
      exact Real.rpow_le_rpow_of_exponent_le hn1 hM_ge
    have hfac_pos : (0 : ℝ) < (Nat.factorial M : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos M)
    have h1 : (n : ℝ) ^ 3 ≤ C_n3 * Real.exp (c_Y * (n : ℝ) ^ ζ) := by
      have hcM : 0 < c_Y ^ M := pow_pos hcY_pos M
      have hmul : (c_Y ^ M * (n : ℝ) ^ 3) / (Nat.factorial M : ℝ) ≤ Real.exp (c_Y * (n : ℝ) ^ ζ) := by
        calc (c_Y ^ M * (n : ℝ) ^ 3) / (Nat.factorial M : ℝ)
            ≤ (c_Y ^ M * ((n : ℝ) ^ ζ) ^ M) / (Nat.factorial M : ℝ) :=
              div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hn3_le hcM.le) hfac_pos.le
          _ = (c_Y * (n : ℝ) ^ ζ) ^ M / (Nat.factorial M : ℝ) := by rw [mul_pow]
          _ ≤ Real.exp (c_Y * (n : ℝ) ^ ζ) := hpow_le
      have h2 := (div_le_iff₀ hfac_pos).mp hmul
      dsimp only [C_n3]; rw [div_mul_eq_mul_div, le_div_iff₀ hcM]; linarith only [h2]
    calc (n : ℝ) ^ 3 * Real.exp (-c_Y_raw * (n : ℝ) ^ ζ)
        ≤ (C_n3 * Real.exp (c_Y * (n : ℝ) ^ ζ)) * Real.exp (-c_Y_raw * (n : ℝ) ^ ζ) :=
          mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
      _ = C_n3 * Real.exp (-c_Y * (n : ℝ) ^ ζ) := by
          rw [mul_assoc, ← Real.exp_add]; congr 2; dsimp only [c_Y]; ring
  obtain ⟨C_n3, _, hCn3_bd⟩ := hn3_exp_bd
  let C_Y_num : ℝ := 125 * (1 - Real.exp (-c_clr_n * (F.q ^ (-ξ_p) - 1)))⁻¹ * C_n3
  let C_Y_late_raw : ℝ := 125 * c₁ ^ 3 * (C_ord_p / (1 - F.q ^ θ₁) + 1 / (1 - F.q ^ θ₂))
  let C_Y : ℝ := max C_Y_num (C_disc + 1)
  have hCY_nn : 0 ≤ C_Y := le_trans (by linarith only [hCdisc_nn]) (le_max_right _ _)
  -- Step 4: Explicit horizon cutoff `m₀` and `(tSeq k, LSeq k)`!
  obtain ⟨t_h1, hth1_pos, _, hh1_bd⟩ :=
    linear_log_le_rpow_neg (C := 4 * c₁ + 10) (α := 1) (by positivity) zero_lt_one
  obtain ⟨t_h2, hth2_pos, _, hh2_bd⟩ :=
    const_mul_rpow_le_rpow (C := 64) (β₁ := 2) (β₂ := 20) (by norm_num) (by norm_num)
  obtain ⟨t_h3, hth3_pos, _, hh3_bd⟩ :=
    linear_log_le_rpow_neg (C := 16 * c₁ + 16) (α := 1 / 20) (by positivity) (by norm_num)
  obtain ⟨t_h4, hth4_pos, _, hh4_bd⟩ :=
    const_mul_rpow_le_rpow (C := 16 * (2 + F.C_u)) (β₁ := 1 / 20) (β₂ := 1 / 10)
      (by have := F.hCu_ge1; positivity) (by norm_num)
  obtain ⟨t_h5, hth5_pos, _, hh5_bd⟩ :=
    linear_log_le_rpow_neg (C := (max 1 C_Y_late_raw) ^ (1 / 3 : ℝ)) (α := θ_late_raw / 6)
      (by positivity) (by positivity)
  let t_hor : ℝ := min (1 / 100) (min t_h1 (min t_h2 (min t_h3 (min t_h4 t_h5))))
  have hthor_pos : 0 < t_hor :=
    lt_min (by norm_num) (lt_min hth1_pos (lt_min hth2_pos (lt_min hth3_pos (lt_min hth4_pos hth5_pos))))
  obtain ⟨m₁, hm₁⟩ := exists_horizon_threshold hq0 F.hq_lt1 hσ_pos
  have htend_raw : Tendsto (fun m : ℕ => Replay.clockM σ F.q m m) atTop (𝓝 0) := by
    have hq_zero : Tendsto (fun m : ℕ => F.q ^ m) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one hq0.le F.hq_lt1
    have hden : Tendsto (fun m : ℕ => 1 - F.q ^ m) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.sub hq_zero
    have hlam : Tendsto (fun m : ℕ => Replay.lambdaSq σ F.q m) atTop (𝓝 (σ ^ 2)) := by
      unfold Replay.lambdaSq
      have hdiv := (tendsto_const_nhds (x := σ ^ 2)).div hden one_ne_zero
      rw [div_one] at hdiv; exact hdiv
    simpa [Replay.clockM] using hlam.mul hq_zero
  obtain ⟨m₂, hm₂⟩ := (Metric.tendsto_atTop.mp htend_raw) t_hor hthor_pos
  let m₀ : ℕ := max m₁ m₂
  let tSeq : ℕ → ℝ := fun k => Replay.clockM σ F.q (m₀ + k) (m₀ + k)
  let LSeq : ℕ → ℕ := fun k => 2 * max 4 (Nat.ceil ((tSeq k) ^ (-20 : ℝ)))
  have hm_spec : ∀ k : ℕ, 0 < m₀ + k ∧ F.q ^ (m₀ + k) ≤ min (3 / 4) (σ ^ 2) := fun k =>
    hm₁ (m₀ + k) (le_trans (le_max_left _ _) (Nat.le_add_right m₀ k))
  have ht_pos : ∀ k : ℕ, 0 < tSeq k := fun k =>
    Replay.clockM_pos hσ_pos hq0 F.hq_lt1 (hm_spec k).1 (m₀ + k)
  have ht_le_hor : ∀ k : ℕ, tSeq k ≤ t_hor := fun k => by
    have h1 := hm₂ (m₀ + k) (le_trans (le_max_right _ _) (Nat.le_add_right m₀ k))
    rw [Real.dist_eq, sub_zero, abs_of_pos (ht_pos k)] at h1; exact h1.le
  have ht_le1 : ∀ k : ℕ, tSeq k ≤ 1 := fun k =>
    (ht_le_hor k).trans ((min_le_left _ _).trans (by norm_num))
  have ht_zero : Tendsto tSeq atTop (𝓝 0) :=
    htend_raw.comp ((tendsto_add_atTop_nat m₀).congr fun k => add_comm k m₀)
  have hL_ge8 : ∀ k : ℕ, 8 ≤ LSeq k := fun k => by
    dsimp only [LSeq]; have := le_max_left 4 (Nat.ceil ((tSeq k) ^ (-20 : ℝ))); omega
  have : ∀ k : ℕ, NeZero (LSeq k) := fun k => ⟨by have := hL_ge8 k; omega⟩
  have hL_ge_tm20 : ∀ k : ℕ, (tSeq k) ^ (-20 : ℝ) ≤ (LSeq k : ℝ) := fun k => by
    dsimp only [LSeq]
    have h1 : (tSeq k) ^ (-20 : ℝ) ≤ (Nat.ceil ((tSeq k) ^ (-20 : ℝ)) : ℝ) := Nat.le_ceil _
    have h2 : (Nat.ceil ((tSeq k) ^ (-20 : ℝ)) : ℝ) ≤
        (max 4 (Nat.ceil ((tSeq k) ^ (-20 : ℝ))) : ℝ) := by exact_mod_cast le_max_right 4 _
    push_cast; linarith [Real.rpow_nonneg (ht_pos k).le (-20 : ℝ)]
  have hL_le4 : ∀ k : ℕ, (LSeq k : ℝ) ≤ 4 * (tSeq k) ^ (-20 : ℝ) := fun k => by
    dsimp only [LSeq]
    have htk := ht_pos k
    have h100 : tSeq k ≤ 1 / 100 := (ht_le_hor k).trans (min_le_left _ _)
    have hge4 : (4 : ℝ) ≤ (tSeq k) ^ (-20 : ℝ) := by
      have h1 := Real.rpow_le_rpow_of_nonpos htk h100 (by norm_num : (-20 : ℝ) ≤ 0)
      have h2 : (4 : ℝ) ≤ (1 / 100 : ℝ) ^ (-20 : ℝ) := by
        rw [show (-20 : ℝ) = -((20 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by norm_num),
          Real.rpow_natCast]; norm_num
      exact h2.trans h1
    have hceil_lt : (Nat.ceil ((tSeq k) ^ (-20 : ℝ)) : ℝ) ≤ 2 * (tSeq k) ^ (-20 : ℝ) := by
      linarith [Nat.ceil_lt_add_one (Real.rpow_nonneg htk.le (-20 : ℝ))]
    have hmax : (max 4 (Nat.ceil ((tSeq k) ^ (-20 : ℝ))) : ℝ) ≤ 2 * (tSeq k) ^ (-20 : ℝ) :=
      max_le (by linarith) hceil_lt
    push_cast; linarith
  have hvanish := torus_error_vanishes_of_t_zero ht_pos ht_zero LSeq hL_ge_tm20
  -- Step 5: Wire DIRECTLY into `TraceBridge.ae_pure_ac_and_full_spectrum_of_torus_omission_masks`!
  refine TraceBridge.ae_pure_ac_and_full_spectrum_of_torus_omission_masks
    σ P.hσ0 P.hσ6 P.hu_spec P.huv.le P.hv_spec LSeq hL_ge8 tSeq ht_pos ht_le1 ht_zero hvanish
    (c_W := P.c_r) (C_W := P.C_r) (C_U := P.C_U) (c₁ := c₁) (C_Y := C_Y) (c_Y := c_Y)
    (C_vol := 27) (ζ := ζ) (θ := θ) (n₀ := n₀)
    P.hcr_pos (le_trans P.hcr_pos.le P.hcr_le) P.hCU_nonneg hn0_ge1 hc1_pos hc1K
    hCY_nn hcY_pos (by norm_num) hζ0 hζ1 hθ_pos ?_
  intro k n hn_ge hn_le
  let H : HorizonConfig P :=
    mkStage0HorizonConfig P h4σ2_le1 (m₀ + k) (hm_spec k).1 (hm_spec k).2 (LSeq k) (hL_ge_tm20 k) Factor.one
  have ht0_le_mast : H.clock 0 ≤ t_master := by
    have hqm34 : F.q ^ (m₀ + k) ≤ 3 / 4 := (hm_spec k).2.trans (min_le_left _ _)
    have h1 : H.clock 0 ≤ 4 * σ ^ 2 := by
      change Replay.lambdaSq σ F.q (m₀ + k) * F.q ^ 0 ≤ 4 * σ ^ 2
      unfold Replay.lambdaSq; rw [pow_zero, mul_one, div_le_iff₀ (by linarith only [hqm34])]
      have hsq := sq_nonneg σ
      nlinarith only [hqm34, hsq]
    exact h1.trans h4σ2_mast
  have ht0_st0 : H.clock 0 ≤ stage0TimeThresh (bandDelta (bandU a b) (bandV a b)) :=
    ht0_le_mast.trans (min_le_left _ _)
  let S0 : Stage0StartData P H :=
    mkMultiscaleStartData ha hab hb F.q F.hq_lo F.hq_lt1 F.Nc F.hNc σ hσ_pos hσ_st0 H ht0_st0
  let I₀ : GapC.RepairedStageReplayInputs P H := F.inputs σ hσ_pos hσ_F H ht0_st0
  let G : GapC.RunGeometryContract P H S0 I₀ := F.geometry σ hσ_pos hσ_F H ht0_st0
  let I : ReplayCore P H := coreOfRun I₀ G
  have hIc0 := F.hconsts σ hσ_pos hσ_F H ht0_st0
  have hGc := F.hgeom_consts σ hσ_pos hσ_F H ht0_st0
  dsimp only at hIc0 hGc
  have hIc : I.sw.C_ord_cut ≤ F.C_ord_cut ∧
      I.ht.C_heat_cut ≤ F.C_heat_cut ∧
      F.c_fail ≤ I.sw.c_tile_fail ∧ F.γ_fail ≤ I.sw.γ_tile_fail ∧
      F.c_fail ≤ I.ht.c_heat_fail ∧ F.γ_fail ≤ I.ht.γ_heat_fail ∧
      I.sw.C_chi ≤ F.C_chi ∧ I.sw.C_u ≤ F.C_u ∧
      I.cm.C_exp ≤ F.C_exp ∧ I.cm.C_guard ≤ F.C_guard ∧ I.cm.C_clr_rad ≤ F.C_clr_rad ∧
      I.cm.c_ord_cut ≤ F.c_ord_cut ∧ I.cm.c_clr_cut ≤ F.c_clr_cut :=
    ⟨hIc0.1, hIc0.2.1, hIc0.2.2.1, hIc0.2.2.2.1, hIc0.2.2.2.2.1, hIc0.2.2.2.2.2.1,
      hIc0.2.2.2.2.2.2.1, hIc0.2.2.2.2.2.2.2, hGc.1, hGc.2.1, hGc.2.2.1, hGc.2.2.2.1, hGc.2.2.2.2⟩
  have ht0_pend : H.clock 0 ≤ t_pend := ht0_le_mast.trans ((min_le_right _ _).trans (min_le_left _ _))
  have ht0_disc : H.clock 0 ≤ t_disc :=
    ht0_le_mast.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have ht0_sp : H.clock 0 ≤ t_sp :=
    ht0_le_mast.trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_left _ _))))
  have ht0_dag : H.clock 0 ≤ t_dag :=
    ht0_le_mast.trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))))
  have ht0_clr1 : H.clock 0 ≤ t_clr1 :=
    ht0_le_mast.trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
        (min_le_left _ _))))))
  have ht0_clr2 : H.clock 0 ≤ t_clr2 :=
    ht0_le_mast.trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans (min_le_left _ _)))))))
  have ht0_clr3 : H.clock 0 ≤ t_clr3 :=
    ht0_le_mast.trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))))))
  have ht0_clr4 : H.clock 0 ≤ t_clr4 :=
    ht0_le_mast.trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))))))
  obtain ⟨hpend_sub, hpend_prob, _, hpend_fl_prob, hpend_num_prob⟩ :=
    hpend_thm P H I rfl rfl ht0_pend hIc.1 hIc.2.1 hIc.2.2.1 hIc.2.2.2.1
      hIc.2.2.2.2.1 hIc.2.2.2.2.2.1 hIc.2.2.2.2.2.2.1 hIc.2.2.2.2.2.2.2.2.1
      hIc.2.2.2.2.2.2.2.2.2.1
  have hdisc_prob :=
    hdisc_thm P H I rfl rfl ht0_disc (hL_le4 k) hIc.1 hIc.2.1 hIc.2.2.1 hIc.2.2.2.1
      hIc.2.2.2.2.2.2.1 (fun x =>
        ((fullProductSpace H.L P.q P.hq0 P.hq_lt1 H.m I.PrivCoord I.PrivVal I.P_priv).eventProb_mono
          (hpend_sub H.J_clear le_rfl x)).trans (hpend_prob H.J_clear le_rfl x))
  obtain ⟨hclr_flip_prob, hclr_num_prob⟩ :=
    clearing_mark_prob_bounds P H I F.hCord_nn F.hCheat_nn F.hcfail_pos F.hγfail_pos
      F.hCchi_ge1 F.hCclr_ge1 hcp_pos hIc.1 hIc.2.1 hIc.2.2.1 hIc.2.2.2.1 hIc.2.2.2.2.1
      hIc.2.2.2.2.2.1 hIc.2.2.2.2.2.2.1 hIc.2.2.2.2.2.2.2.2.2.2.1
      (fun hj1 hlate y => hsp_thm P H rfl ht0_sp hj1 hlate y)
      ht0_dag
      (fun r => hclr3_bd (H.clock r) (H.clock_pos r) ((clock_le_clock0 P H r).trans ht0_clr3))
      (fun r => hclr4_bd (H.clock r) (H.clock_pos r) ((clock_le_clock0 P H r).trans ht0_clr4))
      hpend_fl_prob hpend_num_prob
  have hn1 : 1 ≤ n := le_trans hn0_ge1 hn_ge
  have htm := ht_pos k
  have hzm_nn : 0 ≤ H.zClock H.m := zClock_nonneg P H H.m
  have h4n4 : 4 * n + 4 < H.L := by
    have h1 := hh1_bd (tSeq k) htm ((ht_le_hor k).trans ((min_le_right _ _).trans (min_le_left _ _)))
    have hzm_eq : Replay.logClock (tSeq k) = H.zClock H.m := rfl
    have hn_le' : (n : ℝ) ≤ c₁ * H.zClock H.m := hn_le
    have hle1 : (4 * (n : ℝ) + 4) < (4 * c₁ + 10) * (1 + Replay.logClock (tSeq k)) := by
      rw [hzm_eq]
      have := mul_nonneg hc1_pos.le hzm_nn
      nlinarith only [hn_le', hzm_nn, hc1_pos, this]
    have h3 : (tSeq k) ^ (-1 : ℝ) ≤ (H.L : ℝ) :=
      (Real.rpow_le_rpow_of_exponent_ge htm (ht_le1 k) (by norm_num : (-20 : ℝ) ≤ -1)).trans (hL_ge_tm20 k)
    have hltR : ((4 * n + 4 : ℕ) : ℝ) < (H.L : ℝ) := by push_cast; linarith only [hle1, h1, h3]
    exact_mod_cast hltR
  have hL_met : 4 * (Nat.ceil (2 * (P.C_met * (H.clock H.m) ^ (-(103 / 100 : ℝ)))) + 2) + 2 < H.L := by
    have h2 := hh2_bd (tSeq k) htm
      ((ht_le_hor k).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
    have h2' : 64 * (tSeq k) ^ (-2 : ℝ) ≤ (tSeq k) ^ (-20 : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg htm.le (-22 : ℝ))
      have hL : 64 * (tSeq k) ^ (20 : ℝ) * (tSeq k) ^ (-22 : ℝ) = 64 * (tSeq k) ^ (-2 : ℝ) := by
        rw [mul_assoc, ← Real.rpow_add htm]; congr 2; norm_num
      have hR : (tSeq k) ^ (2 : ℝ) * (tSeq k) ^ (-22 : ℝ) = (tSeq k) ^ (-20 : ℝ) := by
        rw [← Real.rpow_add htm]; congr 1; norm_num
      rwa [hL, hR] at hmul
    have hge1 : (1 : ℝ) ≤ (tSeq k) ^ (-2 : ℝ) := by
      have := Real.rpow_le_rpow_of_nonpos htm (ht_le1 k) (by norm_num : (-2 : ℝ) ≤ 0); simpa using this
    have hB_le : 2 * (P.C_met * (H.clock H.m) ^ (-(103 / 100 : ℝ))) ≤ 4 * (tSeq k) ^ (-2 : ℝ) := by
      change 2 * (2 * (tSeq k) ^ (-(103 / 100 : ℝ))) ≤ 4 * (tSeq k) ^ (-2 : ℝ)
      have := Real.rpow_le_rpow_of_exponent_ge htm (ht_le1 k) (by norm_num : (-2 : ℝ) ≤ -(103 / 100))
      linarith only [this]
    have hc := Nat.ceil_lt_add_one (show 0 ≤ 2 * (P.C_met * (H.clock H.m) ^ (-(103 / 100 : ℝ))) by
      have := P.hCmet_pos; positivity)
    have hL_ge : (tSeq k) ^ (-20 : ℝ) ≤ (H.L : ℝ) := hL_ge_tm20 k
    have hltR : ((4 * (Nat.ceil (2 * (P.C_met * (H.clock H.m) ^ (-(103 / 100 : ℝ)))) + 2) + 2 : ℕ) : ℝ) <
        (H.L : ℝ) := by
      push_cast; linarith only [h2', hge1, hB_le, hc, hL_ge]
    exact_mod_cast hltR
  obtain ⟨hV_marg, hNear_card, hVol_bd, hV_cov0⟩ :=
    horizon_omission_mask_V_props P H I F.hCu_ge1 hIc.2.2.2.2.2.2.2.1 F.hCchi_ge1 hIc.2.2.2.2.2.2.1
      F.hCclr_ge1 hIc.2.2.2.2.2.2.2.2.2.2.1 F.hcord_pos F.hcclr_pos hc1_pos hn0_ge1 hn_ge hn_le
      hclr_flip_prob hn0_bd
      (fun r => hclr1_bd (H.clock r) (H.clock_pos r) ((clock_le_clock0 P H r).trans ht0_clr1))
      (fun r => hclr2_bd (H.clock r) (H.clock_pos r) ((clock_le_clock0 P H r).trans ht0_clr2))
      (hh3_bd (tSeq k) htm ((ht_le_hor k).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans (min_le_left _ _))))))
      (hh4_bd (tSeq k) htm ((ht_le_hor k).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))))))
  have hY_exp :=
    horizon_omission_mask_Y_props P H I F.hCu_ge1 hIc.2.2.2.2.2.2.2.1 F.hcord_pos F.hcclr_pos hc1_pos
      hξp_pos hcclrn_pos hCdisc_nn hn1 hn_le hdisc_prob hclr_flip_prob hclr_num_prob (hCn3_bd n hn1)
      (hh5_bd (tSeq k) htm ((ht_le_hor k).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))))))
  have hReal :=
    horizon_omission_mask_realize P H I (GapC.repairedFinalState P H S0 I₀)
      (GapC.repairedFinalCuts P H S0 I₀)
      (fun ω _ hE hnc => GapC.repairedFinal_legal P H S0 I₀ ω hE hnc)
      (fun ω _ hE hnc => GapC.repairedFinal_evalE P H S0 I₀ ω hE hnc)
      (coreOfRun_endpoint I₀ G) hIc.2.2.2.2.2.2.2.2.2.2.2.1 hIc.2.2.2.2.2.2.2.2.2.2.2.2
      hn1 h4n4 hL_met hpend_sub
  let k₁ : ℕ := firstStageBelow P H H.m ((F.c_ord_cut / (n : ℝ)) ^ (1 / β₁))
  let k₂ : ℕ := firstStageBelow P H H.J_clear ((F.c_clr_cut / (n : ℝ)) ^ (1 / β₂))
  let w_aux : (Torus3D H.L → Bool) → AuxSpace H.L H.m I.PrivCoord I.PrivVal → ℝ :=
    fun _ a => auxWeight H.L P.q P.hq0 P.hq_lt1 H.m I.P_priv a
  let V_mask : (Torus3D H.L → Bool) → AuxSpace H.L H.m I.PrivCoord I.PrivVal → Finset (Torus3D H.L) :=
    fun _ a => omissionMaskV_flip P H I n k₁ k₂ a.1
  let Y_mask : (Torus3D H.L → Bool) → AuxSpace H.L H.m I.PrivCoord I.PrivVal → Finset (Torus3D H.L) :=
    fun η a => omissionMaskY_full P H I n k₁ k₂ (fullReverseCouplingEquiv H.L H.m I.PrivCoord I.PrivVal (η, a))
  let h_near : ℕ := Nat.floor ((tSeq k) ^ (-(1 / 10 : ℝ)))
  let Near : Torus3D H.L → Torus3D H.L → Prop := fun i j => TraceBridge.torusLinfDist H.L i j ≤ h_near
  let Vol : ℕ := (2 * h_near + 1) ^ 3
  exact ⟨AuxSpace H.L H.m I.PrivCoord I.PrivVal, inferInstance, w_aux, V_mask, Y_mask, Near,
    (fun i j => (TraceBridge.torusLinfDist H.L i j).decLe h_near), Vol,
    fun _ a => auxWeight_nonneg H.L P.q P.hq0 P.hq_lt1 H.m I.P_priv a,
    fun _ => sum_auxWeight_eq_one H.L P.q P.hq0 P.hq_lt1 H.m I.P_priv,
    hV_marg, hNear_card, hVol_bd, hV_cov0, hY_exp, hReal⟩

end

end Anderson3D.Multiscale.MasterRepair
