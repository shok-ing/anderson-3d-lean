import Anderson3D.DensMasks
import Anderson3D.MasterRepair3Master

/-!
# Site densities: masks for all path lengths on one sample space

`exists_maskBounds`: for the uniform family of the finished proof there are constants which do not depend on
`σ`, on the horizon or on the volume, and a threshold `t₀` for the first clock, such that on every horizon the
masks `maskV n`, `maskY n` of ALL path lengths `1 ≤ n ≤ z_m` are defined on the one sample space and

* `maskV n i` has probability at most `C_V / n` for given signs,
* `maskY n i` has probability at most `C_Y (exp (-c_Y n^ζ) + t_m^θ)`,
* off the discard event the final pending set is empty and all bad sites of the final active set are in the masks,
* an installation mark of a site after a late stage puts it into the masks.

The choice of the constants is that of the proof of `anderson3d_pure_AC_of_repaired_family_canon`
(`MasterRepair3Master.lean`), without the parts about the sequence of volumes and the covariance of the masks.
-/

namespace Anderson3D.Dens

open scoped BigOperators ENNReal NNReal Matrix ComplexOrder Classical
open Filter MeasureTheory Set Topology
open Anderson3D
open Anderson3D.Operator
open Anderson3D.StageState
open Anderson3D.Stage0Discharge
open Anderson3D.StageTrans
open Anderson3D.Multiscale Anderson3D.Multiscale.MasterRepair
open AndersonTools

open private omissionMaskV_flip omissionMaskY_full clearing_mark_prob_bounds horizon_omission_mask_Y_props
  from Anderson3D.MasterRepairMaster

noncomputable section

/-- Threshold on the clock for ordinary installations at path length `n`. -/
def thOrd (c : ℝ) (n : ℕ) : ℝ := (c / (n : ℝ)) ^ (1 / (3 * Freedman.uPar))

/-- Threshold on the clock for clearing installations at path length `n`. -/
def thClr (c : ℝ) (n : ℕ) : ℝ := (c / (n : ℝ)) ^ (1 / (1 + Freedman.ehPar))

/-- First mask for the path length `n`; it is read off the flips only. -/
def maskV (P : ScaleParams) (H : HorizonConfig P) (I : ReplayCore P H) (co cc : ℝ) (n : ℕ)
    (f : (Torus3D H.L × Fin (H.m - 1)) → Bool) : Finset (Torus3D H.L) :=
  omissionMaskV_flip P H I n (firstStageBelow P H H.m (thOrd co n)) (firstStageBelow P H H.J_clear (thClr cc n)) f

/-- Second mask for the path length `n`; everything on the discard event. -/
def maskY (P : ScaleParams) (H : HorizonConfig P) (I : ReplayCore P H) (co cc : ℝ) (n : ℕ)
    (ω : FullOmega H.L H.m I.PrivCoord I.PrivVal) : Finset (Torus3D H.L) :=
  omissionMaskY_full P H I n (firstStageBelow P H H.m (thOrd co n)) (firstStageBelow P H H.J_clear (thClr cc n)) ω

/-- **The masks of one horizon and their bounds.** -/
structure MaskBounds {P : ScaleParams} {H : HorizonConfig P} {S0 : Stage0StartData P H}
    (I₀ : GapC.RepairedStageReplayInputs P H) (G : GapC.RunGeometryContract P H S0 I₀)
    (co cc C_V C_Y c_Y ζ θ : ℝ) : Prop where
  margV : ∀ n : ℕ, 1 ≤ n → ∀ i : Torus3D H.L,
    ∑ a : AuxSpace H.L H.m I₀.PrivCoord I₀.PrivVal, auxWeight H.L P.q P.hq0 P.hq_lt1 H.m I₀.P_priv a *
      (if i ∈ maskV P H (coreOfRun I₀ G) co cc n a.1 then (1 : ℝ) else 0) ≤ C_V / (n : ℝ)
  probY : ∀ n : ℕ, 1 ≤ n → (n : ℝ) ≤ H.zClock H.m → ∀ i : Torus3D H.L,
    ∑ η : Torus3D H.L → Bool, (TraceBridge.torusProductSpace H.L).prob η *
      (∑ a : AuxSpace H.L H.m I₀.PrivCoord I₀.PrivVal, auxWeight H.L P.q P.hq0 P.hq_lt1 H.m I₀.P_priv a *
        (if i ∈ maskY P H (coreOfRun I₀ G) co cc n
          (fullReverseCouplingEquiv H.L H.m I₀.PrivCoord I₀.PrivVal (η, a)) then (1 : ℝ) else 0)) ≤
      C_Y * (Real.exp (-c_Y * (n : ℝ) ^ ζ) + (H.clock H.m) ^ θ)
  bad : ∀ ω : FullOmega H.L H.m I₀.PrivCoord I₀.PrivVal,
    (∀ n, maskY P H (coreOfRun I₀ G) co cc n ω = Finset.univ) ∨
    ∀ E ∈ Set.Ioo P.u P.v, E ∉ (GapC.repairedFinalCuts P H S0 I₀ ω : Set ℝ) →
      (GapC.repairedFinalState P H S0 I₀ ω E).pendingSet = ∅ ∧
      ∀ n : ℕ, 1 ≤ n → 4 * n + 4 < H.L →
        (TraceBridge.torusGoodSet H.L (GapC.repairedFinalState P H S0 I₀ ω E).activeSet n)ᶜ ⊆
          maskV P H (coreOfRun I₀ G) co cc n (fullOmegaFlips ω) ∪ maskY P H (coreOfRun I₀ G) co cc n ω
  mark : ∀ (ω : FullOmega H.L H.m I₀.PrivCoord I₀.PrivVal) (n j : ℕ) (i : Torus3D H.L), 1 ≤ j → j ≤ H.m →
    H.clock j ≤ thOrd co n → H.clock j ≤ thClr cc n → InstallMark P H S0 I₀ G.C_clr_rad j i ω →
      i ∈ maskV P H (coreOfRun I₀ G) co cc n (fullOmegaFlips ω) ∪ maskY P H (coreOfRun I₀ G) co cc n ω

/-- **Masks for all path lengths, with constants uniform in `σ`, the horizon and the volume.** -/
theorem exists_maskBounds {a b : ℝ} (ha : -6 < a) (hab : a ≤ b) (hb : b < 6)
    (F : RepairedUniformFamilyCanon a b ha hab hb) :
    ∃ t₀ C_V C_Y c_Y ζ θ : ℝ, 0 < t₀ ∧ 0 ≤ C_V ∧ 0 ≤ C_Y ∧ 0 < c_Y ∧ 0 < ζ ∧ 0 < θ ∧
      ∀ (σ : ℝ) (hσ0 : 0 < σ) (hσ_lt : σ < min F.σ_exec (stage0SigmaThresh a b))
        (H : HorizonConfig (mkMultiscaleScaleParams ha hab hb F.q F.hq_lo F.hq_lt1 F.Nc F.hNc σ hσ0
          (lt_of_lt_of_le hσ_lt (min_le_right _ _))))
        (ht0 : H.clock 0 ≤ stage0TimeThresh (bandDelta (bandU a b) (bandV a b))),
        H.clock 0 ≤ t₀ → (H.L : ℝ) ≤ 4 * (H.clock H.m) ^ (-20 : ℝ) →
        MaskBounds (F.inputs σ hσ0 hσ_lt H ht0) (F.geometry σ hσ0 hσ_lt H ht0)
          F.c_ord_cut F.c_clr_cut C_V C_Y c_Y ζ θ := by
  have huv := bandUV_spec ha hab hb
  have hδ : 0 < bandDelta (bandU a b) (bandV a b) := bandDelta_pos huv.1 huv.2.2.2.1
  have hq0 : 0 < F.q := by linarith [F.hq_lo]
  -- Step 1: Collect uniform small-`t` thresholds!
  obtain ⟨t_pend, c_p, htpend_pos, htpend_half, hcp_pos, hξp_pos, hpend_thm⟩ :=
    MasterRepair.pendWitness_prob_and_split_uniform hq0 F.hq_lt1 F.Nc F.hCord_nn F.hCheat_nn F.hcfail_pos
      F.hγfail_pos F.hCchi_ge1 F.hCexp_ge1 F.hCguard_ge1
  let ξ_p : ℝ := min (F.γ_fail * Freedman.alphaPar) ((1 / 10 : ℝ) * Freedman.nuPar)
  obtain ⟨t_disc, C_disc, htdisc_pos, _, hCdisc_nn, hdisc_thm⟩ :=
    MasterRepair.globalDiscardEvent_prob_le hq0 F.hq_lt1 F.Nc F.hCord_nn F.hCheat_nn F.hcfail_pos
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
  let c₁ : ℝ := 1
  have hc1_pos : 0 < c₁ := one_pos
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
  have hCV_nn : 0 ≤ C_V_pol := by
    have := F.hcord_pos; have := F.hcclr_pos; dsimp only [C_V_pol]; positivity
  let ζ : ℝ := ξ_p / β₂
  have hζ0 : 0 < ζ := div_pos hξp_pos hβ2_pos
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
  obtain ⟨t_h5, hth5_pos, _, hh5_bd⟩ :=
    linear_log_le_rpow_neg (C := (max 1 C_Y_late_raw) ^ (1 / 3 : ℝ)) (α := θ_late_raw / 6)
      (by positivity) (by positivity)
  refine ⟨min t_master t_h5, C_V_pol, C_Y, c_Y, ζ, θ, lt_min htmast_pos hth5_pos, hCV_nn, hCY_nn, hcY_pos,
    hζ0, hθ_pos, fun σ hσ_pos hσ_F H ht0_st0 ht0' hL4 => ?_⟩
  let P : ScaleParams := mkMultiscaleScaleParams ha hab hb F.q F.hq_lo F.hq_lt1 F.Nc F.hNc σ hσ_pos
    (lt_of_lt_of_le hσ_F (min_le_right _ _))
  have ht0_le_mast : H.clock 0 ≤ t_master := ht0'.trans (min_le_left _ _)
  let S0 : Stage0StartData P H :=
    mkMultiscaleStartData ha hab hb F.q F.hq_lo F.hq_lt1 F.Nc F.hNc σ hσ_pos
      (lt_of_lt_of_le hσ_F (min_le_right _ _)) H ht0_st0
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
    hdisc_thm P H I rfl rfl ht0_disc hL4 hIc.1 hIc.2.1 hIc.2.2.1 hIc.2.2.2.1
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
  refine ⟨fun n hn i => ?_, fun n hn hn_le i => ?_, fun ω => ?_, fun ω n j i hj1 hjm h1 h2 hm => ?_⟩
  · exact maskV_marginal_aux P H I F.hCu_ge1 hIc.2.2.2.2.2.2.2.1 F.hcord_pos F.hcclr_pos (n₀ := 1) le_rfl hn
      hclr_flip_prob (fun _ => false) i
  · exact horizon_omission_mask_Y_props P H I F.hCu_ge1 hIc.2.2.2.2.2.2.2.1 F.hcord_pos F.hcclr_pos hc1_pos
      hξp_pos hcclrn_pos hCdisc_nn hn (hn_le.trans_eq (one_mul _).symm) hdisc_prob hclr_flip_prob hclr_num_prob
      (hCn3_bd n hn)
      (hh5_bd (H.clock H.m) (H.clock_pos H.m)
        ((clock_le_clock0 P H H.m).trans (ht0'.trans (min_le_right _ _)))) i
  · by_cases hd : ω ∈ globalDiscardEvent P H I
    · left; intro n; ext i
      simp only [Finset.mem_univ, iff_true]
      exact mem_maskY_of_discard I n _ _ hd i
    · right; intro E hE hnc
      have hb := fun n : ℕ =>
        bad_sub_mask P H I (GapC.repairedFinalState P H S0 I₀) (GapC.repairedFinalCuts P H S0 I₀)
          (coreOfRun_endpoint I₀ G) hIc.2.2.2.2.2.2.2.2.2.2.2.1 hIc.2.2.2.2.2.2.2.2.2.2.2.2
          hpend_sub (n := n) ω hd hE hnc
      exact ⟨(hb 1).1, fun n => (hb n).2⟩
  · exact mark_mem_mask I₀ G hpend_sub G.runPending_sub hj1 hjm h1 h2 hm

end

end Anderson3D.Dens
