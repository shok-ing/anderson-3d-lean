import Anderson3D.MasterRepairPending
import Anderson3D.GapCRepair

/-!
# Master repair, part 2: omission masks, endpoint realization and the repaired master theorem

`Anderson3D.Multiscale.anderson3d_pure_AC_of_stage_replay_inputs` consumes a
`UniformStageReplayFamily`, which is uninhabitable (`GapCObstruction.globalDiscardEvent_eventProb_eq_one`):
the endpoint field of the commit contract
quantifies over ARBITRARY legal stage-`H.m` families.  The master proof uses that field exactly once,
in `horizon_omission_mask_realize`, at the run's own final family.

This file:
1. re-elaborates the `StageReplayInputs`-dependent part of `MultiscaleInduction.lean`
   (omission masks, clearing-mark bounds, `V`/`Y` properties) on `ReplayCore` (verbatim proofs);
2. states `horizon_omission_mask_realize` for an abstract run (`st_m`, `cuts`) with legality,
   energy labels and the endpoint property only for THAT run;
3. `coreOfRun`: the `ReplayCore` of Part C's repaired inputs + run-tied geometry contract;
4. `anderson3d_pure_AC_of_repaired_stage_replay_inputs`: the original conclusion, from
   `GapC.RepairedUniformStageReplayFamily`, proved by the original argument with the endpoint
   field supplied by `GapC.RunGeometryContract.endpoint_clean_and_terminal_split` at
   `GapC.repairedFinalState` / `GapC.repairedFinalCuts`.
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

noncomputable section

section OmissionMasksAndMasterPureAC

private lemma eventProb_union_le {Coord : Type*} [Fintype Coord] [DecidableEq Coord]
    {Val : Coord → Type*} [∀ i, Fintype (Val i)] [∀ i, DecidableEq (Val i)]
    (P : Replay.FiniteProductSpace Coord Val) (E₁ E₂ : Finset ((i : Coord) → Val i)) :
    P.eventProb (E₁ ∪ E₂) ≤ P.eventProb E₁ + P.eventProb E₂ := by
  unfold Replay.FiniteProductSpace.eventProb
  have h1 := Finset.sum_union_inter (f := P.prob) (s₁ := E₁) (s₂ := E₂)
  have h2 := Finset.sum_nonneg (s := E₁ ∩ E₂) fun ω _ => P.prob_nonneg ω
  linarith only [h1, h2]

/-- Helper: horizon-`m` threshold for the explicit `LSeq k = 2 * max 4 ⌈(tSeq k)^{-20}⌉` sequence. -/
private lemma torus_error_vanishes_of_t_zero {t : ℕ → ℝ} (ht_pos : ∀ k, 0 < t k)
    (ht_zero : Tendsto t atTop (𝓝 0))
    (L : ℕ → ℕ) (hL_ge : ∀ k, (t k) ^ (-20 : ℝ) ≤ (L k : ℝ)) :
    Tendsto (fun k => (t k)⁻¹ ^ 2 * Real.exp (-(1 / 192 : ℝ) * t k * (L k : ℝ))) atTop (𝓝 0) := by
  refine squeeze_zero_norm' (a := fun k => 192 * (t k) ^ (17 : ℕ)) ?_ ?_
  · have hev : ∀ᶠ k in atTop, t k ≤ 1 := by
      have := ht_zero.eventually (Iio_mem_nhds zero_lt_one)
      exact this.mono fun k hk => hk.le
    refine hev.mono fun k hk1 => ?_
    have htk := ht_pos k
    have hnn : 0 ≤ (t k)⁻¹ ^ 2 * Real.exp (-(1 / 192 : ℝ) * t k * (L k : ℝ)) := by positivity
    rw [Real.norm_of_nonneg hnn]
    have htL : (t k) ^ (-19 : ℝ) ≤ t k * (L k : ℝ) := by
      calc (t k) ^ (-19 : ℝ) = t k * (t k) ^ (-20 : ℝ) := by
            conv_rhs => lhs; rw [← Real.rpow_one (t k)]
            rw [← Real.rpow_add htk]; norm_num
        _ ≤ t k * (L k : ℝ) := mul_le_mul_of_nonneg_left (hL_ge k) htk.le
    have hexp : Real.exp (-(1 / 192 : ℝ) * t k * (L k : ℝ)) ≤ 192 * (t k) ^ (19 : ℕ) := by
      have harg : (1 / 192 : ℝ) * (t k) ^ (-19 : ℝ) ≤ (1 / 192 : ℝ) * t k * (L k : ℝ) := by
        linarith [mul_le_mul_of_nonneg_left htL (by norm_num : (0 : ℝ) ≤ 1 / 192)]
      have h1 : (1 / 192 : ℝ) * (t k) ^ (-19 : ℝ) ≤ Real.exp ((1 / 192 : ℝ) * t k * (L k : ℝ)) :=
        harg.trans (by linarith [Real.add_one_le_exp ((1 / 192 : ℝ) * t k * (L k : ℝ))])
      have hpos_lhs : 0 < (1 / 192 : ℝ) * (t k) ^ (-19 : ℝ) := by positivity
      have hinv := inv_anti₀ hpos_lhs h1
      rw [← Real.exp_neg, show -((1 / 192 : ℝ) * t k * (L k : ℝ)) = -(1 / 192 : ℝ) * t k * (L k : ℝ) by ring] at hinv
      refine hinv.trans_eq ?_
      rw [mul_inv, one_div, inv_inv, ← Real.rpow_neg htk.le, neg_neg,
        show (19 : ℝ) = ((19 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    calc (t k)⁻¹ ^ 2 * Real.exp (-(1 / 192 : ℝ) * t k * (L k : ℝ))
        ≤ (t k)⁻¹ ^ 2 * (192 * (t k) ^ (19 : ℕ)) := mul_le_mul_of_nonneg_left hexp (by positivity)
      _ = 192 * (t k) ^ (17 : ℕ) := by
          rw [show (19 : ℕ) = 17 + 2 by rfl, pow_add]; field_simp [htk.ne']
  · have hpow : Tendsto (fun k => (t k) ^ (17 : ℕ)) atTop (𝓝 ((0 : ℝ) ^ (17 : ℕ))) :=
      ht_zero.pow 17
    rw [zero_pow (by norm_num)] at hpow
    simpa using hpow.const_mul (192 : ℝ)

/-- Flip-only early/mid-stage omission mask `V_flip` (`z_j ≤ b log(1/t_m)`). -/
private def omissionMaskV_flip (P : ScaleParams) (H : HorizonConfig P) (I : ReplayCore P H)
    (n k₁ k₂ : ℕ) (f : (Torus3D H.L × Fin (H.m - 1)) → Bool) : Finset (Torus3D H.L) :=
  Finset.univ.filter fun i =>
    ∃ v : Torus3D H.L, ResetGeom.torusL1Dist H.L i v ≤ 2 * n ∧
      ((∃ j ∈ Finset.Ico k₁ (H.m + 1), 1 ≤ j ∧ H.zClock j ≤ maskSplitFrac * H.zClock H.m ∧
          (H.clock j) ^ Freedman.aPar < H.lam ∧
          f ∈ ordInstallFlipEvent H.L H.m j (Nat.ceil (I.sw.C_u * (H.clock j) ^ (-Freedman.uPar))) v) ∨
       (∃ j ∈ Finset.Ico k₂ (H.J_clear + 1), 1 ≤ j ∧ H.zClock j ≤ maskSplitFrac * H.zClock H.m ∧
          f ∈ clearMarkFlipRaw P H I j v))

private lemma mem_omissionMaskV_flip (P : ScaleParams) (H : HorizonConfig P)
    (I : ReplayCore P H) (n k₁ k₂ : ℕ) (f : (Torus3D H.L × Fin (H.m - 1)) → Bool)
    (i : Torus3D H.L) :
    i ∈ omissionMaskV_flip P H I n k₁ k₂ f ↔
      ∃ v : Torus3D H.L, ResetGeom.torusL1Dist H.L i v ≤ 2 * n ∧
        ((∃ j ∈ Finset.Ico k₁ (H.m + 1), 1 ≤ j ∧ H.zClock j ≤ maskSplitFrac * H.zClock H.m ∧
            (H.clock j) ^ Freedman.aPar < H.lam ∧
            f ∈ ordInstallFlipEvent H.L H.m j (Nat.ceil (I.sw.C_u * (H.clock j) ^ (-Freedman.uPar))) v) ∨
         (∃ j ∈ Finset.Ico k₂ (H.J_clear + 1), 1 ≤ j ∧ H.zClock j ≤ maskSplitFrac * H.zClock H.m ∧
            f ∈ clearMarkFlipRaw P H I j v)) := by
  simp only [omissionMaskV_flip, Finset.mem_filter, Finset.mem_univ, true_and]

/-- Late-stage + numerical + global-discard omission mask `Y_full`. -/
private def omissionMaskY_full (P : ScaleParams) (H : HorizonConfig P) (I : ReplayCore P H)
    (n k₁ k₂ : ℕ) (ω : FullOmega H.L H.m I.PrivCoord I.PrivVal) : Finset (Torus3D H.L) :=
  if ω ∈ globalDiscardEvent P H I then Finset.univ
  else
    Finset.univ.filter fun i =>
      ∃ v : Torus3D H.L, ResetGeom.torusL1Dist H.L i v ≤ 2 * n ∧
        ((∃ j ∈ Finset.Ico k₁ (H.m + 1), 1 ≤ j ∧ maskSplitFrac * H.zClock H.m < H.zClock j ∧
            (H.clock j) ^ Freedman.aPar < H.lam ∧
            fullOmegaFlips ω ∈ ordInstallFlipEvent H.L H.m j
              (Nat.ceil (I.sw.C_u * (H.clock j) ^ (-Freedman.uPar))) v) ∨
         (∃ j ∈ Finset.Ico k₂ (H.J_clear + 1), 1 ≤ j ∧ maskSplitFrac * H.zClock H.m < H.zClock j ∧
            fullOmegaFlips ω ∈ clearMarkFlipRaw P H I j v) ∨
         (∃ j ∈ Finset.Ico k₂ (H.J_clear + 1), 1 ≤ j ∧ ω ∈ clearMarkNum P H I j v))

/-- **Helper 1: Clearing-Mark Flip & Numerical Probability Bounds**:
proves both `Pr(clearMarkFlipRaw j x) ≤ exp(-AtailPar * z_j / 2)` and
`Pr(clearMarkNum j x) ≤ exp(-c_clr_n * t_j^{-ξ_p})` uniformly across all `1 ≤ j ≤ H.J_clear`. -/
private lemma clearing_mark_prob_bounds
    (P : ScaleParams) (H : HorizonConfig P) (I : ReplayCore P H)
    {C_ord C_heat c_fail γ_fail C_chi C_clr_rad c_p : ℝ}
    (hCord : 0 ≤ C_ord) (hCheat : 0 ≤ C_heat) (hcf : 0 < c_fail) (hγf : 0 < γ_fail)
    (_hCchi : 1 ≤ C_chi) (hCclr : 1 ≤ C_clr_rad) (_hcp : 0 < c_p)
    (hCord_le : I.sw.C_ord_cut ≤ C_ord) (hCheat_le : I.ht.C_heat_cut ≤ C_heat)
    (hc_t : c_fail ≤ I.sw.c_tile_fail) (hγ_t : γ_fail ≤ I.sw.γ_tile_fail)
    (hc_h : c_fail ≤ I.ht.c_heat_fail) (hγ_h : γ_fail ≤ I.ht.γ_heat_fail)
    (hCchi_le : I.sw.C_chi ≤ C_chi) (hCclr_le : I.cm.C_clr_rad ≤ C_clr_rad)
    (hsp_bd : ∀ {j : ℕ}, 1 ≤ j → (H.clock j) ^ Freedman.aPar < H.lam → ∀ y : Torus3D H.L,
      (StageState.flipProductSpace H.L P.q P.hq0 P.hq_lt1 H.m).eventProb
        (spatialCountAlarmFlipEvent H.L H.m j (Nat.ceil (C_chi * (H.clock j) ^ (-Freedman.chiPar))) y) ≤
        Real.exp (-(Freedman.PPar * H.zClock j)))
    (ht0_dag :
      let C_cubic := (1 + 1 / |Real.log P.q|) * ((C_heat + 37) + ((P.Nc : ℝ) + 2) * (C_ord + 37))
      H.clock 0 ≤ Real.exp (-(C_cubic / ((c_fail / 2) * (min 1 (γ_fail / 4)) ^ 4))))
    (hclr3_bd : ∀ j : ℕ,
      ((5 * C_clr_rad) ^ 3 * (2 * Real.exp (Freedman.AtailPar * |Real.log P.q|))) *
        (H.clock j) ^ (Freedman.AtailPar / 2) ≤ (H.clock j) ^ (12 : ℝ))
    (hclr4_bd :
      let ξ_p := min (γ_fail * Freedman.alphaPar) ((1 / 10 : ℝ) * Freedman.nuPar)
      let c_clr0 := min (c_p * P.q ^ ξ_p) (c_fail / 2)
      ∀ j : ℕ, 3 * (5 * C_clr_rad) ^ 3 * (1 + H.zClock j) * (H.clock j) ^ (-12 : ℝ) *
        Real.exp (-c_clr0 * (H.clock j) ^ (-ξ_p)) ≤ Real.exp (-(c_clr0 / 2) * (H.clock j) ^ (-ξ_p)))
    (hpend_fl_prob : ∀ j ≤ H.J_clear, ∀ y : Torus3D H.L,
      (StageState.flipProductSpace H.L P.q P.hq0 P.hq_lt1 H.m).eventProb (pendFlipLeavesRaw P H I j y) ≤
        Real.exp (-(Freedman.AtailPar * H.zClock j)))
    (hpend_num_prob :
      let ξ_p := min (γ_fail * Freedman.alphaPar) ((1 / 10 : ℝ) * Freedman.nuPar)
      ∀ j ≤ H.J_clear, ∀ y : Torus3D H.L,
        (fullProductSpace H.L P.q P.hq0 P.hq_lt1 H.m I.PrivCoord I.PrivVal I.P_priv).eventProb
          (pendNumPart P H I j y) ≤ Real.exp (-c_p * Real.exp (ξ_p * H.zClock j))) :
    let ξ_p := min (γ_fail * Freedman.alphaPar) ((1 / 10 : ℝ) * Freedman.nuPar)
    let c_clr_n := min (c_p * P.q ^ ξ_p) (c_fail / 2) / 2
    let P_full := fullProductSpace H.L P.q P.hq0 P.hq_lt1 H.m I.PrivCoord I.PrivVal I.P_priv
    let P_flip := StageState.flipProductSpace H.L P.q P.hq0 P.hq_lt1 H.m
    (∀ j ∈ Finset.Ico 1 (H.J_clear + 1), ∀ x : Torus3D H.L,
      P_flip.eventProb (clearMarkFlipRaw P H I j x) ≤
        Real.exp (-(Freedman.AtailPar * H.zClock j / 2))) ∧
    (∀ j ∈ Finset.Ico 1 (H.J_clear + 1), ∀ x : Torus3D H.L,
      P_full.eventProb (clearMarkNum P H I j x) ≤ Real.exp (-c_clr_n * (H.clock j) ^ (-ξ_p))) := by
  intro ξ_p c_clr_n P_full P_flip
  have hq0 := P.hq0
  have habs_pos : 0 < |Real.log P.q| := abs_pos.mpr (Real.log_neg P.hq0 P.hq_lt1).ne
  let c_clr0 : ℝ := min (c_p * P.q ^ ξ_p) (c_fail / 2)
  have hsites_card : ∀ (j : ℕ) (x : Torus3D H.L),
      ((Finset.univ.filter fun y : Torus3D H.L =>
        (ResetGeom.torusL1Dist H.L x y : ℝ) ≤ I.cm.C_clr_rad * (H.clock j) ^ (-4 : ℝ)).card : ℝ) ≤
        (5 * C_clr_rad) ^ 3 * (H.clock j) ^ (-12 : ℝ) := fun j x => by
    have htj := H.clock_pos j
    let R := Nat.floor (I.cm.C_clr_rad * (H.clock j) ^ (-4 : ℝ))
    have hsub : (Finset.univ.filter fun y : Torus3D H.L =>
          (ResetGeom.torusL1Dist H.L x y : ℝ) ≤ I.cm.C_clr_rad * (H.clock j) ^ (-4 : ℝ)) ⊆
        Finset.univ.filter fun y : Torus3D H.L => ResetGeom.torusL1Dist H.L x y ≤ R :=
      fun y hy => Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.le_floor (Finset.mem_filter.mp hy).2⟩
    have h1 : ((Finset.univ.filter fun y : Torus3D H.L =>
          (ResetGeom.torusL1Dist H.L x y : ℝ) ≤ I.cm.C_clr_rad * (H.clock j) ^ (-4 : ℝ)).card : ℝ) ≤
        (2 * (R : ℝ) + 1) ^ 3 := by
      exact_mod_cast (Finset.card_le_card hsub).trans (ResetGeom.card_torus_l1_ball_le x R)
    have hR : (R : ℝ) ≤ C_clr_rad * (H.clock j) ^ (-4 : ℝ) :=
      (Nat.floor_le (by have := I.cm.hCclr_ge1; positivity)).trans
        (mul_le_mul_of_nonneg_right hCclr_le (Real.rpow_nonneg htj.le _))
    have hge1 : (1 : ℝ) ≤ (H.clock j) ^ (-4 : ℝ) := by
      have := Real.rpow_le_rpow_of_nonpos htj (H.clock_le_one j) (by norm_num : (-4 : ℝ) ≤ 0); simpa using this
    have h2 : 2 * (R : ℝ) + 1 ≤ 5 * C_clr_rad * (H.clock j) ^ (-4 : ℝ) := by
      have := mul_le_mul_of_nonneg_right hCclr (show 0 ≤ (H.clock j) ^ (-4 : ℝ) by positivity)
      linarith only [hR, hge1, this]
    calc _ ≤ (5 * C_clr_rad * (H.clock j) ^ (-4 : ℝ)) ^ 3 :=
          h1.trans (pow_le_pow_left₀ (by positivity) h2 3)
      _ = (5 * C_clr_rad) ^ 3 * (H.clock j) ^ (-12 : ℝ) := by
          rw [mul_pow, ← Real.rpow_natCast ((H.clock j) ^ (-4 : ℝ)) 3, ← Real.rpow_mul htj.le]; norm_num
  refine ⟨fun j hj x => ?_, fun j hj x => ?_⟩
  · -- Part A: `clearMarkFlipRaw`
    have hj1 : 1 ≤ j := (Finset.mem_Ico.mp hj).1
    have hjJ : j ≤ H.J_clear := Nat.lt_succ_iff.mp (Finset.mem_Ico.mp hj).2
    have htj := H.clock_pos j
    let sites := Finset.univ.filter fun y : Torus3D H.L =>
      (ResetGeom.torusL1Dist H.L x y : ℝ) ≤ I.cm.C_clr_rad * (H.clock j) ^ (-4 : ℝ)
    have hstep_z : H.zClock j - |Real.log P.q| ≤ H.zClock (j - 1) := by
      have hj_eq : j = (j - 1) + 1 := by omega
      have hclk : H.clock j = P.q * H.clock (j - 1) := by conv_lhs => rw [hj_eq]; exact H.clock_succ (j - 1)
      unfold HorizonConfig.zClock Replay.logClock
      rw [hclk, show 1 / (P.q * H.clock (j - 1)) = (1 / H.clock (j - 1)) * P.q⁻¹ by
        field_simp [hq0.ne', (H.clock_pos (j - 1)).ne'],
        Real.log_mul (one_div_pos.mpr (H.clock_pos (j - 1))).ne' (inv_pos.mpr hq0).ne',
        Real.log_inv, abs_of_neg (Real.log_neg hq0 P.hq_lt1)]; linarith
    have heach : ∀ y ∈ sites,
        P_flip.eventProb (pendFlipLeavesRaw P H I (j - 1) y ∪
          if (H.clock j) ^ Freedman.aPar < H.lam then
            spatialCountAlarmFlipEvent H.L H.m j
              (Nat.ceil (I.sw.C_chi * (H.clock j) ^ (-Freedman.chiPar))) y else ∅) ≤
          2 * Real.exp (Freedman.AtailPar * |Real.log P.q|) *
            Real.exp (-(Freedman.AtailPar * H.zClock j)) := fun y _ => by
      have h1 : P_flip.eventProb (pendFlipLeavesRaw P H I (j - 1) y) ≤
          Real.exp (Freedman.AtailPar * |Real.log P.q|) *
            Real.exp (-(Freedman.AtailPar * H.zClock j)) := by
        refine (hpend_fl_prob (j - 1) (by omega) y).trans ?_
        rw [← Real.exp_add]
        have hm := mul_le_mul_of_nonneg_left hstep_z Freedman.AtailPar_pos.le
        exact Real.exp_le_exp.mpr (by linarith only [hm])
      have h2 : P_flip.eventProb (if (H.clock j) ^ Freedman.aPar < H.lam then
            spatialCountAlarmFlipEvent H.L H.m j
              (Nat.ceil (I.sw.C_chi * (H.clock j) ^ (-Freedman.chiPar))) y else ∅) ≤
          Real.exp (Freedman.AtailPar * |Real.log P.q|) *
            Real.exp (-(Freedman.AtailPar * H.zClock j)) := by
        split_ifs with hlate
        · have hmono : spatialCountAlarmFlipEvent H.L H.m j
                (Nat.ceil (I.sw.C_chi * (H.clock j) ^ (-Freedman.chiPar))) y ⊆
              spatialCountAlarmFlipEvent H.L H.m j
                (Nat.ceil (C_chi * (H.clock j) ^ (-Freedman.chiPar))) y := fun f hf => by
            simp only [spatialCountAlarmFlipEvent, Finset.mem_filter, Finset.mem_univ, true_and] at hf ⊢
            refine hf.trans (Finset.card_le_card (Finset.filter_subset_filter _ fun u hu => ?_))
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hu).2.trans ?_⟩
            exact Nat.ceil_mono (mul_le_mul_of_nonneg_right hCchi_le (Real.rpow_nonneg htj.le _))
          have hsp := (P_flip.eventProb_mono hmono).trans (hsp_bd hj1 hlate y)
          have hPA : Freedman.AtailPar ≤ Freedman.PPar := by
            unfold Freedman.PPar Freedman.AtailPar Freedman.alphaPar Freedman.nuPar Freedman.K0Par; norm_num
          have h1e : 1 ≤ Real.exp (Freedman.AtailPar * |Real.log P.q|) :=
            Real.one_le_exp (mul_nonneg Freedman.AtailPar_pos.le habs_pos.le)
          have hzm := mul_le_mul_of_nonneg_right hPA (zClock_nonneg P H j)
          calc _ ≤ Real.exp (-(Freedman.PPar * H.zClock j)) := hsp
            _ ≤ Real.exp (-(Freedman.AtailPar * H.zClock j)) :=
                Real.exp_le_exp.mpr (by linarith only [hzm])
            _ ≤ Real.exp (Freedman.AtailPar * |Real.log P.q|) *
                  Real.exp (-(Freedman.AtailPar * H.zClock j)) :=
                le_mul_of_one_le_left (Real.exp_pos _).le h1e
        · simp only [Replay.FiniteProductSpace.eventProb, Finset.sum_empty]; positivity
      have hun := eventProb_union_le P_flip (pendFlipLeavesRaw P H I (j - 1) y)
        (if (H.clock j) ^ Freedman.aPar < H.lam then
          spatialCountAlarmFlipEvent H.L H.m j
            (Nat.ceil (I.sw.C_chi * (H.clock j) ^ (-Freedman.chiPar))) y else ∅)
      linarith only [hun, h1, h2]
    let C_clr_vol : ℝ := (5 * C_clr_rad) ^ 3 * (2 * Real.exp (Freedman.AtailPar * |Real.log P.q|))
    have hclr3' : C_clr_vol * (H.clock j) ^ (-12 : ℝ) ≤ Real.exp (Freedman.AtailPar * H.zClock j / 2) := by
      have hmul := mul_le_mul_of_nonneg_right (hclr3_bd j)
        (Real.rpow_nonneg htj.le (-(12 + Freedman.AtailPar / 2)))
      have hL : C_clr_vol * (H.clock j) ^ (Freedman.AtailPar / 2) *
            (H.clock j) ^ (-(12 + Freedman.AtailPar / 2)) = C_clr_vol * (H.clock j) ^ (-12 : ℝ) := by
        rw [mul_assoc, ← Real.rpow_add htj]; congr 2; ring
      have hR : (H.clock j) ^ (12 : ℝ) * (H.clock j) ^ (-(12 + Freedman.AtailPar / 2)) =
          Real.exp (Freedman.AtailPar * H.zClock j / 2) := by
        rw [← Real.rpow_add htj, show (12 : ℝ) + -(12 + Freedman.AtailPar / 2) = -(Freedman.AtailPar / 2) by ring,
          ← exp_mul_zClock P H j (Freedman.AtailPar / 2)]; congr 1; ring
      rwa [hL, hR] at hmul
    calc P_flip.eventProb (clearMarkFlipRaw P H I j x)
        ≤ ∑ y ∈ sites, P_flip.eventProb _ := P_flip.eventProb_biUnion_le _ _
      _ ≤ (sites.card : ℝ) * (2 * Real.exp (Freedman.AtailPar * |Real.log P.q|) *
            Real.exp (-(Freedman.AtailPar * H.zClock j))) :=
          (Finset.sum_le_sum heach).trans (by rw [Finset.sum_const, nsmul_eq_mul])
      _ ≤ (C_clr_vol * (H.clock j) ^ (-12 : ℝ)) * Real.exp (-(Freedman.AtailPar * H.zClock j)) := by
          have hmul := mul_le_mul_of_nonneg_right (hsites_card j x)
            (by positivity : 0 ≤ 2 * Real.exp (Freedman.AtailPar * |Real.log P.q|) *
              Real.exp (-(Freedman.AtailPar * H.zClock j)))
          dsimp only [C_clr_vol]; linarith only [hmul]
      _ ≤ Real.exp (Freedman.AtailPar * H.zClock j / 2) * Real.exp (-(Freedman.AtailPar * H.zClock j)) :=
          mul_le_mul_of_nonneg_right hclr3' (Real.exp_pos _).le
      _ = Real.exp (-(Freedman.AtailPar * H.zClock j / 2)) := by rw [← Real.exp_add]; congr 1; ring
  · -- Part B: `clearMarkNum`
    have hj1 : 1 ≤ j := (Finset.mem_Ico.mp hj).1
    have hjJ : j ≤ H.J_clear := Nat.lt_succ_iff.mp (Finset.mem_Ico.mp hj).2
    have htj := H.clock_pos j
    let sites := Finset.univ.filter fun y : Torus3D H.L =>
      (ResetGeom.torusL1Dist H.L x y : ℝ) ≤ I.cm.C_clr_rad * (H.clock j) ^ (-4 : ℝ)
    have heach : ∀ y ∈ sites,
        P_full.eventProb (pendNumPart P H I (j - 1) y ∪
          (Finset.univ.filter fun s : Fin H.m => s.val + 1 = j).biUnion fun s =>
            I.sw.ordNumFail s y ∪ I.ht.heatNumFail s y) ≤
          3 * Real.exp (-c_clr0 * (H.clock j) ^ (-ξ_p)) := fun y _ => by
      have h1 : P_full.eventProb (pendNumPart P H I (j - 1) y) ≤
          Real.exp (-c_clr0 * (H.clock j) ^ (-ξ_p)) := by
        refine (hpend_num_prob (j - 1) (by omega) y).trans (Real.exp_le_exp.mpr ?_)
        rw [exp_mul_zClock P H (j - 1) ξ_p]
        have hj_eq : j = (j - 1) + 1 := by omega
        have hclk : H.clock j = P.q * H.clock (j - 1) := by conv_lhs => rw [hj_eq]; exact H.clock_succ (j - 1)
        have hpow : (H.clock (j - 1)) ^ (-ξ_p) = P.q ^ ξ_p * (H.clock j) ^ (-ξ_p) := by
          rw [hclk, Real.mul_rpow hq0.le (H.clock_pos (j - 1)).le, Real.rpow_neg hq0.le]
          field_simp [(Real.rpow_pos_of_pos hq0 ξ_p).ne']
        rw [hpow, neg_mul, neg_mul, ← mul_assoc]
        exact neg_le_neg (mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.rpow_nonneg htj.le _))
      have h2 : P_full.eventProb ((Finset.univ.filter fun s : Fin H.m => s.val + 1 = j).biUnion fun s =>
            I.sw.ordNumFail s y ∪ I.ht.heatNumFail s y) ≤
          2 * Real.exp (-c_clr0 * (H.clock j) ^ (-ξ_p)) := by
        refine (P_full.eventProb_biUnion_le _ _).trans ?_
        have hcard1 : (Finset.univ.filter fun s : Fin H.m => s.val + 1 = j).card ≤ 1 :=
          Finset.card_le_one.mpr fun s₁ hs₁ s₂ hs₂ =>
            Fin.ext (by have := (Finset.mem_filter.mp hs₁).2; have := (Finset.mem_filter.mp hs₂).2; omega)
        have hs_bd : ∀ s ∈ Finset.univ.filter (fun s : Fin H.m => s.val + 1 = j),
            P_full.eventProb (I.sw.ordNumFail s y ∪ I.ht.heatNumFail s y) ≤
              2 * Real.exp (-c_clr0 * (H.clock j) ^ (-ξ_p)) := fun s hs => by
          have hsj : s.val + 1 = j := (Finset.mem_filter.mp hs).2
          have hord : P_full.eventProb (I.sw.ordNumFail s y) ≤
              Real.exp (-(c_fail / 2) * (H.clock j) ^ (-γ_fail)) := by
            obtain ⟨α, _, A, C, Fail, hcnt, hf, hcov⟩ := I.sw.ordNumFail_cyl s y
            have hstep_f : ∀ a ∈ A, P_full.eventProb (Fail a) ≤
                Real.exp (-c_fail * (H.clock (s.val + 1)) ^ (-γ_fail)) * P_full.eventProb (C a) := fun a ha => by
              refine (hf a ha).trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (P_full.eventProb_nonneg _))
              have hts := H.clock_pos (s.val + 1)
              have hpow := Real.rpow_le_rpow_of_exponent_ge hts (H.clock_le_one _) (neg_le_neg hγ_t)
              have hmul := mul_le_mul hc_t hpow (Real.rpow_nonneg hts.le _) (le_trans hcf.le hc_t)
              linarith only [hmul]
            rw [← hsj]
            exact stageReplayDAG_simultaneous_numFail_bound P H P_full I.sw.dagBound
              (C_o := C_ord) (C_h := C_heat) (c_fail := c_fail) (γ_fail := γ_fail) (j := s.val + 1)
              I.sw.hdagBound_pos hCord hCheat hcf hγf
              (fun v hv => (I.sw.hdagBound_ord v hv).trans
                (mul_le_mul_of_nonneg_right hCord_le (by linarith [zClock_nonneg P H v.stageIdx])))
              (fun v hv => (I.ht.hdagBound_heat v hv).trans
                (mul_le_mul_of_nonneg_right hCheat_le (sq_nonneg _)))
              I.sw.dagCuts I.ht.hdag_step (.prelimReset s y) le_rfl A C Fail (I.sw.ordNumFail s y)
              hcnt hstep_f hcov ((clock_le_clock0 P H (s.val + 1)).trans ht0_dag)
          have hheat : P_full.eventProb (I.ht.heatNumFail s y) ≤
              Real.exp (-(c_fail / 2) * (H.clock j) ^ (-γ_fail)) := by
            obtain ⟨α, _, A, C, Fail, hcnt, hf, hcov⟩ := I.ht.heatNumFail_cyl s y (hsj ▸ hjJ)
            have hstep_f : ∀ a ∈ A, P_full.eventProb (Fail a) ≤
                Real.exp (-c_fail * (H.clock (s.val + 1)) ^ (-γ_fail)) * P_full.eventProb (C a) := fun a ha => by
              refine (hf a ha).trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (P_full.eventProb_nonneg _))
              have hts := H.clock_pos (s.val + 1)
              have hpow := Real.rpow_le_rpow_of_exponent_ge hts (H.clock_le_one _) (neg_le_neg hγ_h)
              have hmul := mul_le_mul hc_h hpow (Real.rpow_nonneg hts.le _) (le_trans hcf.le hc_h)
              linarith only [hmul]
            rw [← hsj]
            exact stageReplayDAG_simultaneous_numFail_bound P H P_full I.sw.dagBound
              (C_o := C_ord) (C_h := C_heat) (c_fail := c_fail) (γ_fail := γ_fail) (j := s.val + 1)
              I.sw.hdagBound_pos hCord hCheat hcf hγf
              (fun v hv => (I.sw.hdagBound_ord v hv).trans
                (mul_le_mul_of_nonneg_right hCord_le (by linarith [zClock_nonneg P H v.stageIdx])))
              (fun v hv => (I.ht.hdagBound_heat v hv).trans
                (mul_le_mul_of_nonneg_right hCheat_le (sq_nonneg _)))
              I.sw.dagCuts I.ht.hdag_step (.clearingAnchor s y) le_rfl A C Fail (I.ht.heatNumFail s y)
              hcnt hstep_f hcov ((clock_le_clock0 P H (s.val + 1)).trans ht0_dag)
          have hξ_le_γ : ξ_p ≤ γ_fail := by
            have h1 : ξ_p ≤ γ_fail * Freedman.alphaPar := min_le_left _ _
            have hα1 : Freedman.alphaPar ≤ 1 := by unfold Freedman.alphaPar Freedman.nuPar Freedman.K0Par; norm_num
            have hm := mul_le_mul_of_nonneg_left hα1 hγf.le
            linarith only [h1, hm]
          have hpow_le : (H.clock j) ^ (-ξ_p) ≤ (H.clock j) ^ (-γ_fail) :=
            Real.rpow_le_rpow_of_exponent_ge htj (H.clock_le_one j) (neg_le_neg hξ_le_γ)
          have hexp_le : Real.exp (-(c_fail / 2) * (H.clock j) ^ (-γ_fail)) ≤
              Real.exp (-c_clr0 * (H.clock j) ^ (-ξ_p)) := by
            refine Real.exp_le_exp.mpr ?_
            rw [neg_mul, neg_mul]
            exact neg_le_neg (mul_le_mul (min_le_right _ _) hpow_le (Real.rpow_nonneg htj.le _) (by linarith only [hcf]))
          have hun := eventProb_union_le P_full (I.sw.ordNumFail s y) (I.ht.heatNumFail s y)
          linarith only [hun, hord, hheat, hexp_le]
        calc ∑ s ∈ Finset.univ.filter (fun s : Fin H.m => s.val + 1 = j),
              P_full.eventProb (I.sw.ordNumFail s y ∪ I.ht.heatNumFail s y)
            ≤ ((Finset.univ.filter fun s : Fin H.m => s.val + 1 = j).card : ℝ) *
                (2 * Real.exp (-c_clr0 * (H.clock j) ^ (-ξ_p))) :=
              (Finset.sum_le_sum hs_bd).trans (by rw [Finset.sum_const, nsmul_eq_mul])
          _ ≤ 1 * (2 * Real.exp (-c_clr0 * (H.clock j) ^ (-ξ_p))) :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast hcard1) (by positivity)
          _ = 2 * Real.exp (-c_clr0 * (H.clock j) ^ (-ξ_p)) := one_mul _
      have hun := eventProb_union_le P_full (pendNumPart P H I (j - 1) y)
        ((Finset.univ.filter fun s : Fin H.m => s.val + 1 = j).biUnion fun s =>
          I.sw.ordNumFail s y ∪ I.ht.heatNumFail s y)
      linarith only [hun, h1, h2]
    have h1z : 1 ≤ 1 + H.zClock j := by linarith [zClock_nonneg P H j]
    calc P_full.eventProb (clearMarkNum P H I j x)
        ≤ ∑ y ∈ sites, P_full.eventProb _ := P_full.eventProb_biUnion_le _ _
      _ ≤ (sites.card : ℝ) * (3 * Real.exp (-c_clr0 * (H.clock j) ^ (-ξ_p))) :=
          (Finset.sum_le_sum heach).trans (by rw [Finset.sum_const, nsmul_eq_mul])
      _ ≤ (3 * (5 * C_clr_rad) ^ 3 * (1 + H.zClock j) * (H.clock j) ^ (-12 : ℝ)) *
            Real.exp (-c_clr0 * (H.clock j) ^ (-ξ_p)) := by
          have hmul := mul_le_mul_of_nonneg_right (hsites_card j x)
            (by positivity : 0 ≤ 3 * Real.exp (-c_clr0 * (H.clock j) ^ (-ξ_p)))
          have hnn : 0 ≤ 3 * (5 * C_clr_rad) ^ 3 * (H.clock j) ^ (-12 : ℝ) *
              Real.exp (-c_clr0 * (H.clock j) ^ (-ξ_p)) := by positivity
          have h1 := mul_le_mul_of_nonneg_right h1z hnn
          linarith only [hmul, h1]
      _ ≤ Real.exp (-c_clr_n * (H.clock j) ^ (-ξ_p)) := by
          simpa only [c_clr_n, c_clr0, neg_mul] using hclr4_bd j

/-- **Helper 2: Flip-Only Mask `V` Properties (Obligations 1–4 of `TraceBridge`)**:
proves conditional marginal `≤ 1/3584`, `Near` cardinality `≤ Vol`, `Vol ≤ 27 * t_m^{-3/10}`,
and exact pairwise covariance `0` outside `Near` via `aux_flipOnly_cov_zero`. -/
private lemma horizon_omission_mask_V_props
    (P : ScaleParams) (H : HorizonConfig P) (I : ReplayCore P H)
    {C_u C_chi C_clr_rad c_ord_cut c_clr_cut c₁ : ℝ} {n n₀ : ℕ}
    (hCu : 1 ≤ C_u) (hCu_le : I.sw.C_u ≤ C_u)
    (hCchi : 1 ≤ C_chi) (hCchi_le : I.sw.C_chi ≤ C_chi)
    (_hCclr : 1 ≤ C_clr_rad) (hCclr_le : I.cm.C_clr_rad ≤ C_clr_rad)
    (hcord : 0 < c_ord_cut) (hcclr : 0 < c_clr_cut) (hc1 : 0 < c₁)
    (hn0 : 1 ≤ n₀) (hn_ge : n₀ ≤ n) (hn_le : (n : ℝ) ≤ c₁ * H.zClock H.m)
    (hclr_flip_prob : ∀ j ∈ Finset.Ico 1 (H.J_clear + 1), ∀ x : Torus3D H.L,
      (StageState.flipProductSpace H.L P.q P.hq0 P.hq_lt1 H.m).eventProb (clearMarkFlipRaw P H I j x) ≤
        Real.exp (-(Freedman.AtailPar * H.zClock j / 2)))
    (hn0_bd :
      let θ₁ := 1 - 2 * Freedman.aPar - 3 * Freedman.uPar
      let β₁ := 3 * Freedman.uPar
      let θ₂ := Freedman.AtailPar / 2
      let β₂ := 1 + Freedman.ehPar
      let C_ord_p := (5 * C_u) ^ 3 * (2 * P.q * (1 - P.q))⁻¹
      let C_V_pol := 125 * (C_ord_p * c_ord_cut ^ (θ₁ / β₁) / (1 - P.q ^ θ₁) +
        c_clr_cut ^ (θ₂ / β₂) / (1 - P.q ^ θ₂))
      3584 * C_V_pol ≤ (n₀ : ℝ))
    (hclr1_r : ∀ r : ℕ, 4 * C_chi * (H.clock r) ^ Freedman.K0Par ≤ (H.clock r) ^ Freedman.chiPar)
    (hclr2_r : ∀ r : ℕ, C_clr_rad * (H.clock r) ^ Freedman.K0Par ≤ (H.clock r) ^ (4 : ℝ))
    (hh3 : (16 * c₁ + 16) * (1 + H.zClock H.m) ≤ (H.clock H.m) ^ (-(1 / 20 : ℝ)))
    (hh4 : 16 * (2 + C_u) * (H.clock H.m) ^ (1 / 10 : ℝ) ≤ (H.clock H.m) ^ (1 / 20 : ℝ)) :
    let β₁ := 3 * Freedman.uPar
    let β₂ := 1 + Freedman.ehPar
    let k₁ := firstStageBelow P H H.m ((c_ord_cut / (n : ℝ)) ^ (1 / β₁))
    let k₂ := firstStageBelow P H H.J_clear ((c_clr_cut / (n : ℝ)) ^ (1 / β₂))
    let w_aux : (Torus3D H.L → Bool) → AuxSpace H.L H.m I.PrivCoord I.PrivVal → ℝ :=
      fun _ a => auxWeight H.L P.q P.hq0 P.hq_lt1 H.m I.P_priv a
    let V_mask : (Torus3D H.L → Bool) → AuxSpace H.L H.m I.PrivCoord I.PrivVal → Finset (Torus3D H.L) :=
      fun _ a => omissionMaskV_flip P H I n k₁ k₂ a.1
    let h_near : ℕ := Nat.floor ((H.clock H.m) ^ (-(1 / 10 : ℝ)))
    let Near : Torus3D H.L → Torus3D H.L → Prop := fun i j => TraceBridge.torusLinfDist H.L i j ≤ h_near
    let Vol : ℕ := (2 * h_near + 1) ^ 3
    (∀ η i, ∑ a : AuxSpace H.L H.m I.PrivCoord I.PrivVal,
      w_aux η a * (if i ∈ V_mask η a then (1 : ℝ) else 0) ≤ 1 / 3584) ∧
    (∀ i : Torus3D H.L, (Finset.univ.filter (Near i)).card ≤ Vol) ∧
    ((Vol : ℝ) ≤ 27 * (H.clock H.m) ^ (-(3 / 10 : ℝ))) ∧
    (∀ η, ∀ i j : Torus3D H.L, ¬ Near i j →
      let μ := fun u => ∑ a : AuxSpace H.L H.m I.PrivCoord I.PrivVal,
        w_aux η a * (if u ∈ V_mask η a then (1 : ℝ) else 0)
      ∑ a : AuxSpace H.L H.m I.PrivCoord I.PrivVal,
        w_aux η a * ((if i ∈ V_mask η a then (1 : ℝ) else 0) - μ i) *
          ((if j ∈ V_mask η a then (1 : ℝ) else 0) - μ j) = 0) := by
  intro β₁ β₂ k₁ k₂ w_aux V_mask h_near Near Vol
  let P_flip := StageState.flipProductSpace H.L P.q P.hq0 P.hq_lt1 H.m
  let θ₁ : ℝ := 1 - 2 * Freedman.aPar - 3 * Freedman.uPar
  let θ₂ : ℝ := Freedman.AtailPar / 2
  have hθ1_pos : 0 < θ₁ := Freedman.late_cascade_exponent_pos
  have hθ2_pos : 0 < θ₂ := div_pos Freedman.AtailPar_pos two_pos
  have hV_exp1 : (4 : ℝ) < θ₁ / β₁ := by unfold θ₁ β₁ Freedman.aPar Freedman.uPar; norm_num
  have hV_exp2 : (4 : ℝ) < θ₂ / β₂ := by
    unfold θ₂ β₂ Freedman.AtailPar Freedman.alphaPar Freedman.nuPar Freedman.K0Par Freedman.ehPar; norm_num
  let C_ord_p : ℝ := (5 * C_u) ^ 3 * (2 * P.q * (1 - P.q))⁻¹
  have hCordp_nn : 0 ≤ C_ord_p := by
    have := sub_pos.mpr P.hq_lt1; have := P.hq0; dsimp only [C_ord_p]; positivity
  have h1q1_pos : 0 < 1 - P.q ^ θ₁ := sub_pos.mpr (Real.rpow_lt_one P.hq0.le P.hq_lt1 hθ1_pos)
  have h1q2_pos : 0 < 1 - P.q ^ θ₂ := sub_pos.mpr (Real.rpow_lt_one P.hq0.le P.hq_lt1 hθ2_pos)
  let C_V_pol : ℝ := 125 * (C_ord_p * c_ord_cut ^ (θ₁ / β₁) / (1 - P.q ^ θ₁) +
    c_clr_cut ^ (θ₂ / β₂) / (1 - P.q ^ θ₂))
  have htm := H.clock_pos H.m
  have htm1 := H.clock_le_one H.m
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- (1) Conditional marginal `≤ 1 / 3584`
    intro _ i
    let V_ev : Finset ((Torus3D H.L × Fin (H.m - 1)) → Bool) :=
      Finset.univ.filter fun f => i ∈ omissionMaskV_flip P H I n k₁ k₂ f
    have hmem : ∀ a : AuxSpace H.L H.m I.PrivCoord I.PrivVal,
        (if i ∈ V_mask (fun _ => false) a then (1 : ℝ) else 0) = (if a.1 ∈ V_ev then 1 else 0) :=
      fun a => by simp [V_mask, V_ev]
    have hmarg : ∑ a : AuxSpace H.L H.m I.PrivCoord I.PrivVal,
        w_aux (fun _ => false) a * (if i ∈ V_mask (fun _ => false) a then (1 : ℝ) else 0) =
        P_flip.eventProb V_ev := by
      simp_rw [hmem]; exact aux_flipOnly_marginal H.L P.q P.hq0 P.hq_lt1 H.m I.P_priv V_ev
    change ∑ a : AuxSpace H.L H.m I.PrivCoord I.PrivVal,
        w_aux (fun _ => false) a * (if i ∈ V_mask (fun _ => false) a then (1 : ℝ) else 0) ≤ 1 / 3584
    rw [hmarg]
    let Ball := Finset.univ.filter fun v : Torus3D H.L => ResetGeom.torusL1Dist H.L i v ≤ 2 * n
    let SiteEv : Torus3D H.L → Finset ((Torus3D H.L × Fin (H.m - 1)) → Bool) := fun v =>
      ((Finset.Ico k₁ (H.m + 1)).filter fun j => 1 ≤ j ∧ (H.clock j) ^ Freedman.aPar < H.lam).biUnion
        (fun j => ordInstallFlipEvent H.L H.m j (Nat.ceil (I.sw.C_u * (H.clock j) ^ (-Freedman.uPar))) v) ∪
      ((Finset.Ico k₂ (H.J_clear + 1)).filter fun j => 1 ≤ j).biUnion (fun j => clearMarkFlipRaw P H I j v)
    have hcov : V_ev ⊆ Ball.biUnion SiteEv := fun f hf => by
      obtain ⟨v, hv, hord | hclr⟩ := (mem_omissionMaskV_flip P H I n k₁ k₂ f i).mp (Finset.mem_filter.mp hf).2
      · rcases hord with ⟨j, hj, hj1, _, hlate, hfj⟩
        exact Finset.mem_biUnion.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩,
          Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨j, Finset.mem_filter.mpr ⟨hj, hj1, hlate⟩, hfj⟩)⟩
      · rcases hclr with ⟨j, hj, hj1, _, hfj⟩
        exact Finset.mem_biUnion.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩,
          Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨j, Finset.mem_filter.mpr ⟨hj, hj1⟩, hfj⟩)⟩
    have hn1 : 1 ≤ n := le_trans hn0 hn_ge
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
    have hBall_card : (Ball.card : ℝ) ≤ 125 * (n : ℝ) ^ 3 := by
      have h1 := ResetGeom.card_torus_l1_ball_le i (2 * n)
      have h2 : 2 * (2 * n) + 1 ≤ 5 * n := by omega
      exact (Nat.cast_le.mpr (h1.trans (Nat.pow_le_pow_left h2 3))).trans_eq (by push_cast; ring)
    have hord_sum : ∀ v : Torus3D H.L,
        P_flip.eventProb (((Finset.Ico k₁ (H.m + 1)).filter fun j => 1 ≤ j ∧ (H.clock j) ^ Freedman.aPar < H.lam).biUnion
          (fun j => ordInstallFlipEvent H.L H.m j (Nat.ceil (I.sw.C_u * (H.clock j) ^ (-Freedman.uPar))) v)) ≤
          C_ord_p * c_ord_cut ^ (θ₁ / β₁) / (1 - P.q ^ θ₁) * (n : ℝ) ^ (-(θ₁ / β₁)) := fun v => by
      by_cases hk1 : k₁ ≤ H.m
      · have hcut := (firstStageBelow_spec P H H.m ((c_ord_cut / (n : ℝ)) ^ (1 / β₁))).2 hk1
        refine (P_flip.eventProb_biUnion_le _ _).trans ?_
        have h1 : ∑ j ∈ (Finset.Ico k₁ (H.m + 1)).filter (fun j => 1 ≤ j ∧ (H.clock j) ^ Freedman.aPar < H.lam),
              P_flip.eventProb (ordInstallFlipEvent H.L H.m j
                (Nat.ceil (I.sw.C_u * (H.clock j) ^ (-Freedman.uPar))) v) ≤
            ∑ j ∈ Finset.Ico k₁ (H.m + 1), C_ord_p * (Replay.clock (H.clock 0) P.q j) ^ θ₁ := by
          refine (Finset.sum_le_sum fun j hj => ?_).trans
            (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by
              have := H.clock_pos 0; have := P.hq0; unfold Replay.clock; positivity)
          have hj_f := (Finset.mem_filter.mp hj).2
          have hmono : ordInstallFlipEvent H.L H.m j (Nat.ceil (I.sw.C_u * (H.clock j) ^ (-Freedman.uPar))) v ⊆
              ordInstallFlipEvent H.L H.m j (Nat.ceil (C_u * (H.clock j) ^ (-Freedman.uPar))) v := fun f hf => by
            obtain ⟨u, hu, hfu⟩ := (Finset.mem_filter.mp hf).2
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, u, hu.trans (Nat.ceil_mono
              (mul_le_mul_of_nonneg_right hCu_le (Real.rpow_nonneg (H.clock_pos j).le _))), hfu⟩
          refine (P_flip.eventProb_mono hmono).trans ?_
          rw [← clock_eq_clock0_mul_pow P H j]
          exact ordInstallFlipEvent_prob_le P H hCu hj_f.1 hj_f.2 v
        refine h1.trans ?_
        rw [← Finset.mul_sum]
        have htail := Replay.geom_shell_tail_sum_le (H.clock_pos 0).le P.hq0 P.hq_lt1 hθ1_pos hk1
        have hpow : (Replay.clock (H.clock 0) P.q k₁) ^ θ₁ ≤
            c_ord_cut ^ (θ₁ / β₁) * (n : ℝ) ^ (-(θ₁ / β₁)) := by
          rw [← clock_eq_clock0_mul_pow P H k₁]
          calc (H.clock k₁) ^ θ₁ ≤ ((c_ord_cut / (n : ℝ)) ^ (1 / β₁)) ^ θ₁ :=
                Real.rpow_le_rpow (H.clock_pos k₁).le hcut hθ1_pos.le
            _ = (c_ord_cut / (n : ℝ)) ^ (θ₁ / β₁) := by
                rw [← Real.rpow_mul (div_nonneg hcord.le hn_pos.le), one_div_mul_eq_div]
            _ = c_ord_cut ^ (θ₁ / β₁) * (n : ℝ) ^ (-(θ₁ / β₁)) := by
                rw [Real.div_rpow hcord.le hn_pos.le, Real.rpow_neg hn_pos.le, div_eq_mul_inv]
        calc C_ord_p * ∑ j ∈ Finset.Ico k₁ (H.m + 1), (Replay.clock (H.clock 0) P.q j) ^ θ₁
            ≤ C_ord_p * ((Replay.clock (H.clock 0) P.q k₁) ^ θ₁ / (1 - P.q ^ θ₁)) :=
              mul_le_mul_of_nonneg_left htail hCordp_nn
          _ ≤ C_ord_p * (c_ord_cut ^ (θ₁ / β₁) * (n : ℝ) ^ (-(θ₁ / β₁)) / (1 - P.q ^ θ₁)) :=
              mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hpow h1q1_pos.le) hCordp_nn
          _ = C_ord_p * c_ord_cut ^ (θ₁ / β₁) / (1 - P.q ^ θ₁) * (n : ℝ) ^ (-(θ₁ / β₁)) := by ring
      · have hemp : Finset.Ico k₁ (H.m + 1) = ∅ := Finset.Ico_eq_empty (by omega)
        rw [hemp]; simp [Replay.FiniteProductSpace.eventProb]; positivity
    have hclr_sum : ∀ v : Torus3D H.L,
        P_flip.eventProb (((Finset.Ico k₂ (H.J_clear + 1)).filter fun j => 1 ≤ j).biUnion
          (fun j => clearMarkFlipRaw P H I j v)) ≤
          c_clr_cut ^ (θ₂ / β₂) / (1 - P.q ^ θ₂) * (n : ℝ) ^ (-(θ₂ / β₂)) := fun v => by
      by_cases hk2 : k₂ ≤ H.J_clear
      · have hcut := (firstStageBelow_spec P H H.J_clear ((c_clr_cut / (n : ℝ)) ^ (1 / β₂))).2 hk2
        refine (P_flip.eventProb_biUnion_le _ _).trans ?_
        have h1 : ∑ j ∈ (Finset.Ico k₂ (H.J_clear + 1)).filter (fun j => 1 ≤ j),
              P_flip.eventProb (clearMarkFlipRaw P H I j v) ≤
            ∑ j ∈ Finset.Ico k₂ (H.J_clear + 1), (Replay.clock (H.clock 0) P.q j) ^ θ₂ := by
          refine (Finset.sum_le_sum fun j hj => ?_).trans
            (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by
              have := H.clock_pos 0; have := P.hq0; unfold Replay.clock; positivity)
          have hj_m := Finset.mem_filter.mp hj
          have hmem : j ∈ Finset.Ico 1 (H.J_clear + 1) :=
            Finset.mem_Ico.mpr ⟨hj_m.2, (Finset.mem_Ico.mp hj_m.1).2⟩
          refine (hclr_flip_prob j hmem v).trans_eq ?_
          rw [← clock_eq_clock0_mul_pow P H j, ← exp_neg_mul_zClock P H j θ₂]
          congr 1; dsimp only [θ₂]; ring
        have htail := Replay.geom_shell_tail_sum_le (H.clock_pos 0).le P.hq0 P.hq_lt1 hθ2_pos hk2
        have hpow : (Replay.clock (H.clock 0) P.q k₂) ^ θ₂ ≤
            c_clr_cut ^ (θ₂ / β₂) * (n : ℝ) ^ (-(θ₂ / β₂)) := by
          rw [← clock_eq_clock0_mul_pow P H k₂]
          calc (H.clock k₂) ^ θ₂ ≤ ((c_clr_cut / (n : ℝ)) ^ (1 / β₂)) ^ θ₂ :=
                Real.rpow_le_rpow (H.clock_pos k₂).le hcut hθ2_pos.le
            _ = (c_clr_cut / (n : ℝ)) ^ (θ₂ / β₂) := by
                rw [← Real.rpow_mul (div_nonneg hcclr.le hn_pos.le), one_div_mul_eq_div]
            _ = c_clr_cut ^ (θ₂ / β₂) * (n : ℝ) ^ (-(θ₂ / β₂)) := by
                rw [Real.div_rpow hcclr.le hn_pos.le, Real.rpow_neg hn_pos.le, div_eq_mul_inv]
        calc _ ≤ (Replay.clock (H.clock 0) P.q k₂) ^ θ₂ / (1 - P.q ^ θ₂) := h1.trans htail
          _ ≤ (c_clr_cut ^ (θ₂ / β₂) * (n : ℝ) ^ (-(θ₂ / β₂))) / (1 - P.q ^ θ₂) :=
              div_le_div_of_nonneg_right hpow h1q2_pos.le
          _ = c_clr_cut ^ (θ₂ / β₂) / (1 - P.q ^ θ₂) * (n : ℝ) ^ (-(θ₂ / β₂)) := by ring
      · have hemp : Finset.Ico k₂ (H.J_clear + 1) = ∅ := Finset.Ico_eq_empty (by omega)
        rw [hemp]; simp [Replay.FiniteProductSpace.eventProb]; positivity
    have hsite_bd : ∀ v ∈ Ball, P_flip.eventProb (SiteEv v) ≤
        (C_V_pol / 125) * (n : ℝ) ^ (-4 : ℝ) := fun v _ => by
      have hun := eventProb_union_le P_flip
        (((Finset.Ico k₁ (H.m + 1)).filter fun j => 1 ≤ j ∧ (H.clock j) ^ Freedman.aPar < H.lam).biUnion
          (fun j => ordInstallFlipEvent H.L H.m j (Nat.ceil (I.sw.C_u * (H.clock j) ^ (-Freedman.uPar))) v))
        (((Finset.Ico k₂ (H.J_clear + 1)).filter fun j => 1 ≤ j).biUnion (fun j => clearMarkFlipRaw P H I j v))
      have hn1R : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn1
      have hp1 : (n : ℝ) ^ (-(θ₁ / β₁)) ≤ (n : ℝ) ^ (-4 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hn1R (by linarith only [hV_exp1])
      have hp2 : (n : ℝ) ^ (-(θ₂ / β₂)) ≤ (n : ℝ) ^ (-4 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hn1R (by linarith only [hV_exp2])
      have h1 := (hord_sum v).trans (mul_le_mul_of_nonneg_left hp1 (by positivity))
      have h2 := (hclr_sum v).trans (mul_le_mul_of_nonneg_left hp2 (by positivity))
      change P_flip.eventProb (_ ∪ _) ≤ _
      dsimp only [C_V_pol]; linarith only [hun, h1, h2]
    have hn_ge_n0 : (n₀ : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn_ge
    calc P_flip.eventProb V_ev
        ≤ P_flip.eventProb (Ball.biUnion SiteEv) := P_flip.eventProb_mono hcov
      _ ≤ ∑ v ∈ Ball, P_flip.eventProb (SiteEv v) := P_flip.eventProb_biUnion_le _ _
      _ ≤ (Ball.card : ℝ) * ((C_V_pol / 125) * (n : ℝ) ^ (-4 : ℝ)) :=
          (Finset.sum_le_sum hsite_bd).trans (by rw [Finset.sum_const, nsmul_eq_mul])
      _ ≤ (125 * (n : ℝ) ^ 3) * ((C_V_pol / 125) * (n : ℝ) ^ (-4 : ℝ)) :=
          mul_le_mul_of_nonneg_right hBall_card (by positivity)
      _ = C_V_pol / (n : ℝ) := by
          rw [show (n : ℝ) ^ (3 : ℕ) = (n : ℝ) ^ (3 : ℝ) from (Real.rpow_natCast _ 3).symm,
            show 125 * (n : ℝ) ^ (3 : ℝ) * (C_V_pol / 125 * (n : ℝ) ^ (-4 : ℝ)) =
              C_V_pol * ((n : ℝ) ^ (3 : ℝ) * (n : ℝ) ^ (-4 : ℝ)) by ring,
            ← Real.rpow_add hn_pos, show (3 : ℝ) + -4 = -1 by norm_num, Real.rpow_neg_one, div_eq_mul_inv]
      _ ≤ 1 / 3584 := by rw [div_le_div_iff₀ hn_pos (by norm_num)]; linarith only [hn_ge_n0, hn0_bd]
  · -- (2) `Near` neighborhood cardinality `≤ Vol`
    intro i; exact TraceBridge.card_torusLinfBall_le H.L i h_near
  · -- (3) `Vol ≤ 27 * (H.clock H.m)^{-3/10}`
    have hge1 : (1 : ℝ) ≤ (H.clock H.m) ^ (-(1 / 10 : ℝ)) := by
      have := Real.rpow_le_rpow_of_nonpos htm htm1 (by norm_num : (-(1 / 10 : ℝ)) ≤ 0); simpa using this
    have hh_le : (h_near : ℝ) ≤ (H.clock H.m) ^ (-(1 / 10 : ℝ)) := Nat.floor_le (by positivity)
    have h2h : 2 * (h_near : ℝ) + 1 ≤ 3 * (H.clock H.m) ^ (-(1 / 10 : ℝ)) := by linarith only [hh_le, hge1]
    calc (Vol : ℝ) = (2 * (h_near : ℝ) + 1) ^ 3 := by dsimp only [Vol]; push_cast; rfl
      _ ≤ (3 * (H.clock H.m) ^ (-(1 / 10 : ℝ))) ^ 3 := pow_le_pow_left₀ (by positivity) h2h 3
      _ = 27 * (H.clock H.m) ^ (-(3 / 10 : ℝ)) := by
          rw [mul_pow, ← Real.rpow_natCast ((H.clock H.m) ^ (-(1 / 10 : ℝ))) 3,
            ← Real.rpow_mul htm.le]; norm_num
  · -- (4) Exact pairwise covariance `0` outside `Near`
    intro _ i j hnotNear
    let R_V : ℕ := 2 * n + 2 * Nat.ceil ((H.clock H.m) ^ (-(maskSplitFrac * Freedman.K0Par))) +
      Nat.ceil (C_u * (H.clock H.m) ^ (-(maskSplitFrac * Freedman.uPar)))
    have hRV_lt : 2 * R_V < h_near := by
      have h4' : 16 * (2 + C_u) * (H.clock H.m) ^ (-(1 / 20 : ℝ)) ≤ (H.clock H.m) ^ (-(1 / 10 : ℝ)) := by
        have hmul := mul_le_mul_of_nonneg_right hh4 (Real.rpow_nonneg htm.le (-(3 / 20 : ℝ)))
        have hL : 16 * (2 + C_u) * (H.clock H.m) ^ (1 / 10 : ℝ) * (H.clock H.m) ^ (-(3 / 20 : ℝ)) =
            16 * (2 + C_u) * (H.clock H.m) ^ (-(1 / 20 : ℝ)) := by
          rw [mul_assoc, ← Real.rpow_add htm]; congr 2; norm_num
        have hR : (H.clock H.m) ^ (1 / 20 : ℝ) * (H.clock H.m) ^ (-(3 / 20 : ℝ)) =
            (H.clock H.m) ^ (-(1 / 10 : ℝ)) := by
          rw [← Real.rpow_add htm]; congr 1; norm_num
        rwa [hL, hR] at hmul
      have hzm_nn : 0 ≤ H.zClock H.m := zClock_nonneg P H H.m
      have hbK_le : (H.clock H.m) ^ (-(maskSplitFrac * Freedman.K0Par)) ≤ (H.clock H.m) ^ (-(1 / 20 : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_ge htm htm1 (by linarith [maskSplitFrac_mul_K0_lt])
      have hbu_le : (H.clock H.m) ^ (-(maskSplitFrac * Freedman.uPar)) ≤ (H.clock H.m) ^ (-(1 / 20 : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_ge htm htm1 (by unfold maskSplitFrac Freedman.uPar; norm_num)
      have hge1 : (1 : ℝ) ≤ (H.clock H.m) ^ (-(1 / 20 : ℝ)) := by
        have := Real.rpow_le_rpow_of_nonpos htm htm1 (by norm_num : (-(1 / 20 : ℝ)) ≤ 0); simpa using this
      have hRV_le : (2 * R_V : ℝ) + 2 ≤ (H.clock H.m) ^ (-(1 / 10 : ℝ)) := by
        have hceil1 := Nat.ceil_lt_add_one (Real.rpow_nonneg htm.le (-(maskSplitFrac * Freedman.K0Par)))
        have hceil2 := Nat.ceil_lt_add_one (show 0 ≤ C_u * (H.clock H.m) ^ (-(maskSplitFrac * Freedman.uPar)) by positivity)
        have hCu_le := mul_le_mul_of_nonneg_left hbu_le (le_trans zero_le_one hCu)
        have h2R : (2 * R_V : ℝ) ≤ 4 * (n : ℝ) + 4 * (H.clock H.m) ^ (-(1 / 20 : ℝ)) +
            2 * C_u * (H.clock H.m) ^ (-(1 / 20 : ℝ)) + 6 := by
          dsimp only [R_V]; push_cast; linarith only [hceil1, hceil2, hbK_le, hCu_le]
        have h4n : 4 * (n : ℝ) + 8 ≤ (H.clock H.m) ^ (-(1 / 20 : ℝ)) := by
          have h1 : 4 * (n : ℝ) + 8 ≤ (16 * c₁ + 16) * (1 + H.zClock H.m) := by
            have := mul_nonneg hc1.le hzm_nn
            nlinarith only [hn_le, hzm_nn, hc1, this]
          exact h1.trans hh3
        have hC_ge := mul_le_mul_of_nonneg_right hCu (show 0 ≤ (H.clock H.m) ^ (-(1 / 20 : ℝ)) by positivity)
        linarith only [h2R, h4n, h4', hge1, hC_ge]
      have hfl := Nat.lt_floor_add_one ((H.clock H.m) ^ (-(1 / 10 : ℝ)))
      have hltR : ((2 * R_V : ℕ) : ℝ) < (h_near : ℝ) := by dsimp only [h_near]; push_cast; linarith only [hRV_le, hfl]
      exact_mod_cast hltR
    have hV_dep : ∀ x : Torus3D H.L,
        ResetGeom.dependsOnlyOn
          ((Finset.univ.filter fun u : Torus3D H.L => ResetGeom.torusL1Dist H.L x u ≤ R_V) ×ˢ
            (Finset.univ : Finset (Fin (H.m - 1))))
          (Finset.univ.filter fun f => x ∈ omissionMaskV_flip P H I n k₁ k₂ f) := fun x f₁ f₂ hagree => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, omissionMaskV_flip]
      refine exists_congr fun v => and_congr_right fun hv => or_congr ?_ ?_
      · refine exists_congr fun j => and_congr_right fun _ => and_congr_right fun _ =>
          and_congr_right fun hzj => and_congr_right fun _ => ?_
        refine ordInstallFlipEvent_dependsOnlyOn H.L H.m j _ v f₁ f₂ fun idx hidx => ?_
        have hu := (Finset.mem_filter.mp (Finset.mem_product.mp hidx).1).2
        have hpow_le : (H.clock j) ^ (-Freedman.uPar) ≤ (H.clock H.m) ^ (-(maskSplitFrac * Freedman.uPar)) := by
          rw [← exp_mul_zClock P H j Freedman.uPar, ← exp_mul_zClock P H H.m (maskSplitFrac * Freedman.uPar)]
          have hm := mul_le_mul_of_nonneg_left hzj Freedman.uPar_pos.le
          exact Real.exp_le_exp.mpr (by linarith only [hm])
        have hRu : Nat.ceil (I.sw.C_u * (H.clock j) ^ (-Freedman.uPar)) ≤
            Nat.ceil (C_u * (H.clock H.m) ^ (-(maskSplitFrac * Freedman.uPar))) :=
          Nat.ceil_mono (mul_le_mul hCu_le hpow_le (Real.rpow_nonneg (H.clock_pos j).le _) (le_trans zero_le_one hCu))
        have htri := ResetGeom.torusL1Dist_triangle H.L x v idx.1
        exact hagree idx (Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          by dsimp only [R_V]; omega⟩, Finset.mem_univ _⟩)
      · refine exists_congr fun j => and_congr_right fun _ => and_congr_right fun _ =>
          and_congr_right fun hzj => ?_
        have hchi_le : ∀ r : ℕ, I.sw.C_chi * (H.clock r) ^ (-Freedman.chiPar) + 1 ≤
            (H.clock r) ^ (-Freedman.K0Par) / 2 := fun r => by
          have htr := H.clock_pos r
          have h2 : 4 * C_chi * (H.clock r) ^ (-Freedman.chiPar) ≤ (H.clock r) ^ (-Freedman.K0Par) := by
            have hmul := mul_le_mul_of_nonneg_right (hclr1_r r)
              (Real.rpow_nonneg htr.le (-(Freedman.chiPar + Freedman.K0Par)))
            have hL : 4 * C_chi * (H.clock r) ^ Freedman.K0Par *
                  (H.clock r) ^ (-(Freedman.chiPar + Freedman.K0Par)) =
                4 * C_chi * (H.clock r) ^ (-Freedman.chiPar) := by
              rw [mul_assoc, ← Real.rpow_add htr]; congr 2; ring
            have hR : (H.clock r) ^ Freedman.chiPar *
                  (H.clock r) ^ (-(Freedman.chiPar + Freedman.K0Par)) =
                (H.clock r) ^ (-Freedman.K0Par) := by rw [← Real.rpow_add htr]; congr 1; ring
            rwa [hL, hR] at hmul
          have hge1 : (1 : ℝ) ≤ (H.clock r) ^ (-Freedman.chiPar) := by
            have := Real.rpow_le_rpow_of_nonpos htr (H.clock_le_one r) (neg_nonpos.mpr Freedman.chiPar_pos.le)
            simpa using this
          have hCc := mul_le_mul_of_nonneg_right hCchi_le (Real.rpow_nonneg htr.le (-Freedman.chiPar))
          have hC1 := mul_le_mul_of_nonneg_right hCchi (Real.rpow_nonneg htr.le (-Freedman.chiPar))
          linarith only [h2, hge1, hCc, hC1]
        have hclr_W : I.cm.C_clr_rad * (H.clock j) ^ (-4 : ℝ) ≤ (witnessRadius P H j : ℝ) := by
          have htj := H.clock_pos j
          have h2 : C_clr_rad * (H.clock j) ^ (-4 : ℝ) ≤ (H.clock j) ^ (-Freedman.K0Par) := by
            have hmul := mul_le_mul_of_nonneg_right (hclr2_r j)
              (Real.rpow_nonneg htj.le (-(4 + Freedman.K0Par)))
            have hL : C_clr_rad * (H.clock j) ^ Freedman.K0Par *
                  (H.clock j) ^ (-(4 + Freedman.K0Par)) = C_clr_rad * (H.clock j) ^ (-4 : ℝ) := by
              rw [mul_assoc, ← Real.rpow_add htj]; congr 2; ring
            have hR : (H.clock j) ^ (4 : ℝ) * (H.clock j) ^ (-(4 + Freedman.K0Par)) =
                (H.clock j) ^ (-Freedman.K0Par) := by rw [← Real.rpow_add htj]; congr 1; ring
            rwa [hL, hR] at hmul
          have hW : (H.clock j) ^ (-Freedman.K0Par) ≤ (witnessRadius P H j : ℝ) := by
            unfold witnessRadius; rw [← exp_mul_zClock P H j Freedman.K0Par]; exact Nat.le_ceil _
          exact (mul_le_mul_of_nonneg_right hCclr_le (Real.rpow_nonneg htj.le _)).trans (h2.trans hW)
        refine clearMarkFlipRaw_dependsOnlyOn P H I (hchi_le j) (hchi_le (j - 1)) hclr_W v f₁ f₂ fun idx hidx => ?_
        have hu := (Finset.mem_filter.mp (Finset.mem_product.mp hidx).1).2
        have hW_le : witnessRadius P H j ≤ Nat.ceil ((H.clock H.m) ^ (-(maskSplitFrac * Freedman.K0Par))) := by
          unfold witnessRadius
          refine Nat.ceil_mono ?_
          rw [← exp_mul_zClock P H H.m (maskSplitFrac * Freedman.K0Par)]
          have hm := mul_le_mul_of_nonneg_left hzj Freedman.K0Par_pos.le
          exact Real.exp_le_exp.mpr (by linarith only [hm])
        have htri := ResetGeom.torusL1Dist_triangle H.L x v idx.1
        exact hagree idx (Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          by dsimp only [R_V]; omega⟩, Finset.mem_univ _⟩)
    have hsep : R_V + R_V < ResetGeom.torusLinfDist H.L i j := by
      have hgt : h_near < TraceBridge.torusLinfDist H.L i j := Nat.lt_of_not_ge hnotNear
      rw [← StageState.torusLinfDist_reset_eq_trace] at hgt
      omega
    have hdisj := disjoint_torusL1Ball_of_linf_gt H.L hsep
    have hcov0 := aux_flipOnly_cov_zero H.L P.q P.hq0 P.hq_lt1 H.m I.P_priv hdisj
      (Finset.univ.filter fun f => i ∈ omissionMaskV_flip P H I n k₁ k₂ f)
      (Finset.univ.filter fun f => j ∈ omissionMaskV_flip P H I n k₁ k₂ f)
      (hV_dep i) (hV_dep j)
    simpa [w_aux, V_mask] using hcov0

/-- **Helper 3: Exceptional Mask `Y` Unconditional Expectation Bound (Obligation 5 of `TraceBridge`)**. -/
private lemma horizon_omission_mask_Y_props
    (P : ScaleParams) (H : HorizonConfig P) (I : ReplayCore P H)
    {C_u c_ord_cut c_clr_cut c₁ ξ_p c_clr_n C_disc C_n3 : ℝ} {n : ℕ}
    (hCu : 1 ≤ C_u) (hCu_le : I.sw.C_u ≤ C_u)
    (_hcord : 0 < c_ord_cut) (hcclr : 0 < c_clr_cut) (hc1 : 0 < c₁)
    (hξp : 0 < ξ_p) (hcclrn : 0 < c_clr_n) (hCdisc : 0 ≤ C_disc)
    (hn1 : 1 ≤ n) (hn_le : (n : ℝ) ≤ c₁ * H.zClock H.m)
    (hdisc_prob :
      (fullProductSpace H.L P.q P.hq0 P.hq_lt1 H.m I.PrivCoord I.PrivVal I.P_priv).eventProb
        (globalDiscardEvent P H I) ≤ C_disc * (H.clock H.m) ^ (Freedman.AtailPar / 2 - 61))
    (hclr_flip_prob : ∀ j ∈ Finset.Ico 1 (H.J_clear + 1), ∀ x : Torus3D H.L,
      (StageState.flipProductSpace H.L P.q P.hq0 P.hq_lt1 H.m).eventProb (clearMarkFlipRaw P H I j x) ≤
        Real.exp (-(Freedman.AtailPar * H.zClock j / 2)))
    (hclr_num_prob : ∀ j ∈ Finset.Ico 1 (H.J_clear + 1), ∀ x : Torus3D H.L,
      (fullProductSpace H.L P.q P.hq0 P.hq_lt1 H.m I.PrivCoord I.PrivVal I.P_priv).eventProb
        (clearMarkNum P H I j x) ≤ Real.exp (-c_clr_n * (H.clock j) ^ (-ξ_p)))
    (hCn3_bd :
      let ζ := ξ_p / (1 + Freedman.ehPar)
      let c_Y_raw := c_clr_n * c_clr_cut ^ (-ζ)
      (n : ℝ) ^ 3 * Real.exp (-c_Y_raw * (n : ℝ) ^ ζ) ≤ C_n3 * Real.exp (-(c_Y_raw / 2) * (n : ℝ) ^ ζ))
    (hh5 :
      let θ₁ := 1 - 2 * Freedman.aPar - 3 * Freedman.uPar
      let θ₂ := Freedman.AtailPar / 2
      let C_ord_p := (5 * C_u) ^ 3 * (2 * P.q * (1 - P.q))⁻¹
      let C_Y_late_raw := 125 * c₁ ^ 3 * (C_ord_p / (1 - P.q ^ θ₁) + 1 / (1 - P.q ^ θ₂))
      let θ_late_raw := maskSplitFrac * min θ₁ θ₂
      (max 1 C_Y_late_raw) ^ (1 / 3 : ℝ) * (1 + H.zClock H.m) ≤ (H.clock H.m) ^ (-(θ_late_raw / 6))) :
    let β₁ := 3 * Freedman.uPar
    let β₂ := 1 + Freedman.ehPar
    let k₁ := firstStageBelow P H H.m ((c_ord_cut / (n : ℝ)) ^ (1 / β₁))
    let k₂ := firstStageBelow P H H.J_clear ((c_clr_cut / (n : ℝ)) ^ (1 / β₂))
    let θ₁ := 1 - 2 * Freedman.aPar - 3 * Freedman.uPar
    let θ₂ := Freedman.AtailPar / 2
    let θ := min (maskSplitFrac * min θ₁ θ₂ / 2) (Freedman.AtailPar / 2 - 61)
    let ζ := ξ_p / β₂
    let c_Y := c_clr_n * c_clr_cut ^ (-ζ) / 2
    let C_Y_num := 125 * (1 - Real.exp (-c_clr_n * (P.q ^ (-ξ_p) - 1)))⁻¹ * C_n3
    let C_Y := max C_Y_num (C_disc + 1)
    let w_aux : (Torus3D H.L → Bool) → AuxSpace H.L H.m I.PrivCoord I.PrivVal → ℝ :=
      fun _ a => auxWeight H.L P.q P.hq0 P.hq_lt1 H.m I.P_priv a
    let Y_mask : (Torus3D H.L → Bool) → AuxSpace H.L H.m I.PrivCoord I.PrivVal → Finset (Torus3D H.L) :=
      fun η a => omissionMaskY_full P H I n k₁ k₂ (fullReverseCouplingEquiv H.L H.m I.PrivCoord I.PrivVal (η, a))
    ∀ i : Torus3D H.L,
      ∑ η : Torus3D H.L → Bool, (TraceBridge.torusProductSpace H.L).prob η *
        (∑ a : AuxSpace H.L H.m I.PrivCoord I.PrivVal,
          w_aux η a * (if i ∈ Y_mask η a then (1 : ℝ) else 0)) ≤
        C_Y * (Real.exp (-c_Y * (n : ℝ) ^ ζ) + (H.clock H.m) ^ θ) := by
  intro β₁ β₂ k₁ k₂ θ₁ θ₂ θ ζ c_Y C_Y_num C_Y w_aux Y_mask i
  let P_full := fullProductSpace H.L P.q P.hq0 P.hq_lt1 H.m I.PrivCoord I.PrivVal I.P_priv
  let P_flip := StageState.flipProductSpace H.L P.q P.hq0 P.hq_lt1 H.m
  have hθ1_pos : 0 < θ₁ := Freedman.late_cascade_exponent_pos
  have hθ2_pos : 0 < θ₂ := div_pos Freedman.AtailPar_pos two_pos
  have h1q1_pos : 0 < 1 - P.q ^ θ₁ := sub_pos.mpr (Real.rpow_lt_one P.hq0.le P.hq_lt1 hθ1_pos)
  have h1q2_pos : 0 < 1 - P.q ^ θ₂ := sub_pos.mpr (Real.rpow_lt_one P.hq0.le P.hq_lt1 hθ2_pos)
  have h1qξ_pos : 0 < 1 - Real.exp (-c_clr_n * (P.q ^ (-ξ_p) - 1)) := by
    have hqgt : 1 < P.q ^ (-ξ_p) := by
      rw [Real.rpow_neg P.hq0.le]
      exact one_lt_inv_iff₀.mpr ⟨Real.rpow_pos_of_pos P.hq0 _, Real.rpow_lt_one P.hq0.le P.hq_lt1 hξp⟩
    have hm := mul_pos hcclrn (sub_pos.mpr hqgt)
    exact sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith only [hm]))
  let C_ord_p : ℝ := (5 * C_u) ^ 3 * (2 * P.q * (1 - P.q))⁻¹
  have hCordp_nn : 0 ≤ C_ord_p := by
    have := sub_pos.mpr P.hq_lt1; have := P.hq0; dsimp only [C_ord_p]; positivity
  let θ_late_raw : ℝ := maskSplitFrac * min θ₁ θ₂
  let C_Y_late_raw : ℝ := 125 * c₁ ^ 3 * (C_ord_p / (1 - P.q ^ θ₁) + 1 / (1 - P.q ^ θ₂))
  let Y_ev : Finset (FullOmega H.L H.m I.PrivCoord I.PrivVal) :=
    Finset.univ.filter fun ω => i ∈ omissionMaskY_full P H I n k₁ k₂ ω
  have hmem : ∀ (η : Torus3D H.L → Bool) (a : AuxSpace H.L H.m I.PrivCoord I.PrivVal),
      (if i ∈ Y_mask η a then (1 : ℝ) else 0) =
        (if fullReverseCouplingEquiv H.L H.m I.PrivCoord I.PrivVal (η, a) ∈ Y_ev then 1 else 0) :=
    fun η a => by simp [Y_mask, Y_ev]
  simp_rw [hmem]
  change ∑ η : Torus3D H.L → Bool, (TraceBridge.torusProductSpace H.L).prob η *
      (∑ a : AuxSpace H.L H.m I.PrivCoord I.PrivVal,
        auxWeight H.L P.q P.hq0 P.hq_lt1 H.m I.P_priv a *
          (if fullReverseCouplingEquiv H.L H.m I.PrivCoord I.PrivVal (η, a) ∈ Y_ev then (1 : ℝ) else 0)) ≤ _
  rw [expected_aux_eq_fullEventProb H.L P.q P.hq0 P.hq_lt1 H.m I.P_priv Y_ev]
  let Ball := Finset.univ.filter fun v : Torus3D H.L => ResetGeom.torusL1Dist H.L i v ≤ 2 * n
  let LateFlipRaw : Finset ((Torus3D H.L × Fin (H.m - 1)) → Bool) :=
    Ball.biUnion fun v =>
      ((Finset.Ico k₁ (H.m + 1)).filter fun j =>
          1 ≤ j ∧ maskSplitFrac * H.zClock H.m < H.zClock j ∧ (H.clock j) ^ Freedman.aPar < H.lam).biUnion
        (fun j => ordInstallFlipEvent H.L H.m j (Nat.ceil (I.sw.C_u * (H.clock j) ^ (-Freedman.uPar))) v) ∪
      ((Finset.Ico k₂ (H.J_clear + 1)).filter fun j =>
          1 ≤ j ∧ maskSplitFrac * H.zClock H.m < H.zClock j).biUnion
        (fun j => clearMarkFlipRaw P H I j v)
  let NumEv : Finset (FullOmega H.L H.m I.PrivCoord I.PrivVal) :=
    Ball.biUnion fun v =>
      ((Finset.Ico k₂ (H.J_clear + 1)).filter fun j => 1 ≤ j).biUnion fun j => clearMarkNum P H I j v
  have hY_cov : Y_ev ⊆ globalDiscardEvent P H I ∪ liftFlipEvent (PrivVal := I.PrivVal) LateFlipRaw ∪ NumEv := by
    intro ω hω
    have hi := (Finset.mem_filter.mp hω).2
    dsimp only [omissionMaskY_full] at hi
    by_cases hd : ω ∈ globalDiscardEvent P H I
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ hd)
    · rw [ite_eq_right hd] at hi
      obtain ⟨v, hv, hord | hclr | hnum⟩ := (Finset.mem_filter.mp hi).2
      · rcases hord with ⟨j, hj, hj1, hzj, hlate, hfj⟩
        refine Finset.mem_union_left _ (Finset.mem_union_right _ ?_)
        simp only [liftFlipEvent, Finset.mem_filter, Finset.mem_univ, true_and]
        exact Finset.mem_biUnion.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩,
          Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨j, Finset.mem_filter.mpr ⟨hj, hj1, hzj, hlate⟩, hfj⟩)⟩
      · rcases hclr with ⟨j, hj, hj1, hzj, hfj⟩
        refine Finset.mem_union_left _ (Finset.mem_union_right _ ?_)
        simp only [liftFlipEvent, Finset.mem_filter, Finset.mem_univ, true_and]
        exact Finset.mem_biUnion.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩,
          Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨j, Finset.mem_filter.mpr ⟨hj, hj1, hzj⟩, hfj⟩)⟩
      · rcases hnum with ⟨j, hj, hj1, hωj⟩
        exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩,
          Finset.mem_biUnion.mpr ⟨j, Finset.mem_filter.mpr ⟨hj, hj1⟩, hωj⟩⟩)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  have hBall_card : (Ball.card : ℝ) ≤ 125 * (n : ℝ) ^ 3 := by
    have h1 := ResetGeom.card_torus_l1_ball_le i (2 * n)
    have h2 : 2 * (2 * n) + 1 ≤ 5 * n := by omega
    exact (Nat.cast_le.mpr (h1.trans (Nat.pow_le_pow_left h2 3))).trans_eq (by push_cast; ring)
  have htm := H.clock_pos H.m
  have htm1 := H.clock_le_one H.m
  -- Term 2: `LateFlipRaw`
  have hlate_bd : P_flip.eventProb LateFlipRaw ≤ (H.clock H.m) ^ θ := by
    let k_b : ℕ := firstStageBelow P H H.m ((H.clock H.m) ^ maskSplitFrac)
    have hzm_nn : 0 ≤ H.zClock H.m := zClock_nonneg P H H.m
    have hsite : ∀ v ∈ Ball, P_flip.eventProb (
        ((Finset.Ico k₁ (H.m + 1)).filter fun j =>
            1 ≤ j ∧ maskSplitFrac * H.zClock H.m < H.zClock j ∧ (H.clock j) ^ Freedman.aPar < H.lam).biUnion
          (fun j => ordInstallFlipEvent H.L H.m j (Nat.ceil (I.sw.C_u * (H.clock j) ^ (-Freedman.uPar))) v) ∪
        ((Finset.Ico k₂ (H.J_clear + 1)).filter fun j =>
            1 ≤ j ∧ maskSplitFrac * H.zClock H.m < H.zClock j).biUnion
          (fun j => clearMarkFlipRaw P H I j v)) ≤
        (C_ord_p / (1 - P.q ^ θ₁) + 1 / (1 - P.q ^ θ₂)) * (H.clock H.m) ^ θ_late_raw := fun v _ => by
      have hkb_gt : ∀ j : ℕ, j ≤ H.m → maskSplitFrac * H.zClock H.m < H.zClock j → k_b ≤ j := fun j hjM hzj => by
        by_contra hlt; push Not at hlt
        have hgt := (firstStageBelow_spec P H H.m ((H.clock H.m) ^ maskSplitFrac)).1 j hlt hjM
        have hle_clk : H.clock j ≤ (H.clock H.m) ^ maskSplitFrac := by
          rw [← exp_neg_mul_zClock P H H.m maskSplitFrac, ← Real.rpow_one (H.clock j),
            ← exp_neg_mul_zClock P H j 1]
          exact Real.exp_le_exp.mpr (by linarith only [hzj])
        linarith only [hgt, hle_clk]
      by_cases hkbM : k_b ≤ H.m
      · have hkb_clk := (firstStageBelow_spec P H H.m ((H.clock H.m) ^ maskSplitFrac)).2 hkbM
        have h1 : P_flip.eventProb (((Finset.Ico k₁ (H.m + 1)).filter fun j =>
              1 ≤ j ∧ maskSplitFrac * H.zClock H.m < H.zClock j ∧ (H.clock j) ^ Freedman.aPar < H.lam).biUnion
            (fun j => ordInstallFlipEvent H.L H.m j (Nat.ceil (I.sw.C_u * (H.clock j) ^ (-Freedman.uPar))) v)) ≤
            C_ord_p / (1 - P.q ^ θ₁) * (H.clock H.m) ^ θ_late_raw := by
          refine (P_flip.eventProb_biUnion_le _ _).trans ?_
          have hsub : ((Finset.Ico k₁ (H.m + 1)).filter fun j =>
              1 ≤ j ∧ maskSplitFrac * H.zClock H.m < H.zClock j ∧ (H.clock j) ^ Freedman.aPar < H.lam) ⊆
              Finset.Ico k_b (H.m + 1) := fun j hj => by
            have hm1 := Finset.mem_filter.mp hj
            have hltM : j ≤ H.m := Nat.lt_succ_iff.mp (Finset.mem_Ico.mp hm1.1).2
            exact Finset.mem_Ico.mpr ⟨hkb_gt j hltM hm1.2.2.1, (Finset.mem_Ico.mp hm1.1).2⟩
          have hsum : ∑ j ∈ (Finset.Ico k₁ (H.m + 1)).filter (fun j =>
                1 ≤ j ∧ maskSplitFrac * H.zClock H.m < H.zClock j ∧ (H.clock j) ^ Freedman.aPar < H.lam),
              P_flip.eventProb (ordInstallFlipEvent H.L H.m j
                (Nat.ceil (I.sw.C_u * (H.clock j) ^ (-Freedman.uPar))) v) ≤
              ∑ j ∈ Finset.Ico k_b (H.m + 1), C_ord_p * (Replay.clock (H.clock 0) P.q j) ^ θ₁ := by
            refine (Finset.sum_le_sum fun j hj => ?_).trans
              (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by
                have := H.clock_pos 0; have := P.hq0; unfold Replay.clock; positivity)
            have hj_f := (Finset.mem_filter.mp hj).2
            have hmono : ordInstallFlipEvent H.L H.m j (Nat.ceil (I.sw.C_u * (H.clock j) ^ (-Freedman.uPar))) v ⊆
                ordInstallFlipEvent H.L H.m j (Nat.ceil (C_u * (H.clock j) ^ (-Freedman.uPar))) v := fun f hf => by
              obtain ⟨u, hu, hfu⟩ := (Finset.mem_filter.mp hf).2
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, u, hu.trans (Nat.ceil_mono
                (mul_le_mul_of_nonneg_right hCu_le (Real.rpow_nonneg (H.clock_pos j).le _))), hfu⟩
            refine (P_flip.eventProb_mono hmono).trans ?_
            rw [← clock_eq_clock0_mul_pow P H j]
            exact ordInstallFlipEvent_prob_le P H hCu hj_f.1 hj_f.2.2 v
          have htail := Replay.geom_shell_tail_sum_le (H.clock_pos 0).le P.hq0 P.hq_lt1 hθ1_pos hkbM
          have hpow : (Replay.clock (H.clock 0) P.q k_b) ^ θ₁ ≤ (H.clock H.m) ^ θ_late_raw := by
            rw [← clock_eq_clock0_mul_pow P H k_b]
            calc (H.clock k_b) ^ θ₁ ≤ ((H.clock H.m) ^ maskSplitFrac) ^ θ₁ :=
                  Real.rpow_le_rpow (H.clock_pos k_b).le hkb_clk hθ1_pos.le
              _ = (H.clock H.m) ^ (maskSplitFrac * θ₁) := (Real.rpow_mul htm.le _ _).symm
              _ ≤ (H.clock H.m) ^ θ_late_raw := Real.rpow_le_rpow_of_exponent_ge htm htm1
                  (mul_le_mul_of_nonneg_left (min_le_left θ₁ θ₂) (by unfold maskSplitFrac; norm_num))
          refine hsum.trans ?_; rw [← Finset.mul_sum]
          calc C_ord_p * _ ≤ C_ord_p * ((Replay.clock (H.clock 0) P.q k_b) ^ θ₁ / (1 - P.q ^ θ₁)) :=
                mul_le_mul_of_nonneg_left htail hCordp_nn
            _ ≤ C_ord_p * ((H.clock H.m) ^ θ_late_raw / (1 - P.q ^ θ₁)) :=
                mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hpow h1q1_pos.le) hCordp_nn
            _ = C_ord_p / (1 - P.q ^ θ₁) * (H.clock H.m) ^ θ_late_raw := by ring
        have h2 : P_flip.eventProb (((Finset.Ico k₂ (H.J_clear + 1)).filter fun j =>
              1 ≤ j ∧ maskSplitFrac * H.zClock H.m < H.zClock j).biUnion
            (fun j => clearMarkFlipRaw P H I j v)) ≤
            1 / (1 - P.q ^ θ₂) * (H.clock H.m) ^ θ_late_raw := by
          refine (P_flip.eventProb_biUnion_le _ _).trans ?_
          have hsub : ((Finset.Ico k₂ (H.J_clear + 1)).filter fun j =>
              1 ≤ j ∧ maskSplitFrac * H.zClock H.m < H.zClock j) ⊆ Finset.Ico k_b (H.m + 1) := fun j hj => by
            have hm1 := Finset.mem_filter.mp hj
            have hjJ : j ≤ H.J_clear := Nat.lt_succ_iff.mp (Finset.mem_Ico.mp hm1.1).2
            exact Finset.mem_Ico.mpr ⟨hkb_gt j (le_trans hjJ H.hJ_le) hm1.2.2, by have := H.hJ_le; omega⟩
          have hsum : ∑ j ∈ (Finset.Ico k₂ (H.J_clear + 1)).filter (fun j =>
                1 ≤ j ∧ maskSplitFrac * H.zClock H.m < H.zClock j),
              P_flip.eventProb (clearMarkFlipRaw P H I j v) ≤
              ∑ j ∈ Finset.Ico k_b (H.m + 1), (Replay.clock (H.clock 0) P.q j) ^ θ₂ := by
            refine (Finset.sum_le_sum fun j hj => ?_).trans
              (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by
                have := H.clock_pos 0; have := P.hq0; unfold Replay.clock; positivity)
            have hj_f := Finset.mem_filter.mp hj
            have hmem : j ∈ Finset.Ico 1 (H.J_clear + 1) :=
              Finset.mem_Ico.mpr ⟨hj_f.2.1, (Finset.mem_Ico.mp hj_f.1).2⟩
            refine (hclr_flip_prob j hmem v).trans_eq ?_
            rw [← clock_eq_clock0_mul_pow P H j, ← exp_neg_mul_zClock P H j θ₂]
            congr 1; dsimp only [θ₂]; ring
          have htail := Replay.geom_shell_tail_sum_le (H.clock_pos 0).le P.hq0 P.hq_lt1 hθ2_pos hkbM
          have hpow : (Replay.clock (H.clock 0) P.q k_b) ^ θ₂ ≤ (H.clock H.m) ^ θ_late_raw := by
            rw [← clock_eq_clock0_mul_pow P H k_b]
            calc (H.clock k_b) ^ θ₂ ≤ ((H.clock H.m) ^ maskSplitFrac) ^ θ₂ :=
                  Real.rpow_le_rpow (H.clock_pos k_b).le hkb_clk hθ2_pos.le
              _ = (H.clock H.m) ^ (maskSplitFrac * θ₂) := (Real.rpow_mul htm.le _ _).symm
              _ ≤ (H.clock H.m) ^ θ_late_raw := Real.rpow_le_rpow_of_exponent_ge htm htm1
                  (mul_le_mul_of_nonneg_left (min_le_right θ₁ θ₂) (by unfold maskSplitFrac; norm_num))
          calc _ ≤ (Replay.clock (H.clock 0) P.q k_b) ^ θ₂ / (1 - P.q ^ θ₂) := hsum.trans htail
            _ ≤ (H.clock H.m) ^ θ_late_raw / (1 - P.q ^ θ₂) := div_le_div_of_nonneg_right hpow h1q2_pos.le
            _ = 1 / (1 - P.q ^ θ₂) * (H.clock H.m) ^ θ_late_raw := by ring
        have hun := eventProb_union_le P_flip
          (((Finset.Ico k₁ (H.m + 1)).filter fun j =>
              1 ≤ j ∧ maskSplitFrac * H.zClock H.m < H.zClock j ∧ (H.clock j) ^ Freedman.aPar < H.lam).biUnion
            (fun j => ordInstallFlipEvent H.L H.m j (Nat.ceil (I.sw.C_u * (H.clock j) ^ (-Freedman.uPar))) v))
          (((Finset.Ico k₂ (H.J_clear + 1)).filter fun j =>
              1 ≤ j ∧ maskSplitFrac * H.zClock H.m < H.zClock j).biUnion (fun j => clearMarkFlipRaw P H I j v))
        linarith only [hun, h1, h2]
      · have he1 : ((Finset.Ico k₁ (H.m + 1)).filter fun j =>
            1 ≤ j ∧ maskSplitFrac * H.zClock H.m < H.zClock j ∧ (H.clock j) ^ Freedman.aPar < H.lam) = ∅ := by
          ext j; simp only [Finset.mem_filter, Finset.mem_Ico, Finset.notMem_empty, iff_false]
          rintro ⟨⟨_, hjM⟩, _, hzj, _⟩; have := hkb_gt j (by omega) hzj; omega
        have he2 : ((Finset.Ico k₂ (H.J_clear + 1)).filter fun j =>
            1 ≤ j ∧ maskSplitFrac * H.zClock H.m < H.zClock j) = ∅ := by
          ext j; simp only [Finset.mem_filter, Finset.mem_Ico, Finset.notMem_empty, iff_false]
          rintro ⟨⟨_, hjJ⟩, _, hzj⟩; have hJ := H.hJ_le; have := hkb_gt j (by omega) hzj; omega
        rw [he1, he2]; simp only [Finset.biUnion_empty, Finset.union_empty,
          Replay.FiniteProductSpace.eventProb, Finset.sum_empty]; positivity
    have hn3 : (n : ℝ) ^ 3 ≤ c₁ ^ 3 * (1 + H.zClock H.m) ^ 3 := by
      have h1 : (n : ℝ) ≤ c₁ * (1 + H.zClock H.m) := by linarith only [hn_le, hc1]
      exact (pow_le_pow_left₀ hn_pos.le h1 3).trans_eq (mul_pow _ _ 3)
    have h5_cube : C_Y_late_raw * (1 + H.zClock H.m) ^ 3 ≤ (H.clock H.m) ^ (-(θ_late_raw / 2)) := by
      have hcube := pow_le_pow_left₀ (by positivity) hh5 3
      rw [mul_pow, ← Real.rpow_natCast ((max 1 C_Y_late_raw) ^ (1 / 3 : ℝ)) 3,
        ← Real.rpow_mul (by positivity), show (1 / 3 : ℝ) * (3 : ℕ) = 1 by norm_num, Real.rpow_one,
        ← Real.rpow_natCast ((H.clock H.m) ^ (-(θ_late_raw / 6))) 3,
        ← Real.rpow_mul htm.le, show -(θ_late_raw / 6) * (3 : ℕ) = -(θ_late_raw / 2) by ring] at hcube
      exact (mul_le_mul_of_nonneg_right (le_max_right 1 C_Y_late_raw) (by positivity)).trans hcube
    calc P_flip.eventProb LateFlipRaw
        ≤ ∑ v ∈ Ball, P_flip.eventProb _ := P_flip.eventProb_biUnion_le _ _
      _ ≤ (Ball.card : ℝ) * ((C_ord_p / (1 - P.q ^ θ₁) + 1 / (1 - P.q ^ θ₂)) * (H.clock H.m) ^ θ_late_raw) :=
          (Finset.sum_le_sum hsite).trans (by rw [Finset.sum_const, nsmul_eq_mul])
      _ ≤ (125 * (c₁ ^ 3 * (1 + H.zClock H.m) ^ 3)) *
            ((C_ord_p / (1 - P.q ^ θ₁) + 1 / (1 - P.q ^ θ₂)) * (H.clock H.m) ^ θ_late_raw) :=
          mul_le_mul_of_nonneg_right (hBall_card.trans (mul_le_mul_of_nonneg_left hn3 (by norm_num)))
            (by positivity)
      _ = (C_Y_late_raw * (1 + H.zClock H.m) ^ 3) * (H.clock H.m) ^ θ_late_raw := by
          dsimp only [C_Y_late_raw]; ring
      _ ≤ (H.clock H.m) ^ (-(θ_late_raw / 2)) * (H.clock H.m) ^ θ_late_raw :=
          mul_le_mul_of_nonneg_right h5_cube (Real.rpow_nonneg htm.le _)
      _ = (H.clock H.m) ^ (θ_late_raw / 2) := by rw [← Real.rpow_add htm]; congr 1; ring
      _ ≤ (H.clock H.m) ^ θ := Real.rpow_le_rpow_of_exponent_ge htm htm1 (min_le_left _ _)
  -- Term 3: `NumEv`
  have hnum_bd : P_full.eventProb NumEv ≤ C_Y_num * Real.exp (-c_Y * (n : ℝ) ^ ζ) := by
    by_cases hk2 : k₂ ≤ H.J_clear
    · have hcut := (firstStageBelow_spec P H H.J_clear ((c_clr_cut / (n : ℝ)) ^ (1 / β₂))).2 hk2
      have hsite : ∀ v ∈ Ball,
          P_full.eventProb (((Finset.Ico k₂ (H.J_clear + 1)).filter fun j => 1 ≤ j).biUnion
            fun j => clearMarkNum P H I j v) ≤
            (1 - Real.exp (-c_clr_n * (P.q ^ (-ξ_p) - 1)))⁻¹ *
              Real.exp (-(c_clr_n * c_clr_cut ^ (-ζ)) * (n : ℝ) ^ ζ) := fun v _ => by
        refine (P_full.eventProb_biUnion_le _ _).trans ?_
        have h1 : ∑ j ∈ (Finset.Ico k₂ (H.J_clear + 1)).filter (fun j => 1 ≤ j),
              P_full.eventProb (clearMarkNum P H I j v) ≤
            ∑ j ∈ Finset.Ico k₂ (H.J_clear + 1),
              Real.exp (-c_clr_n * (Replay.clock (H.clock 0) P.q j) ^ (-ξ_p)) := by
          refine (Finset.sum_le_sum fun j hj => ?_).trans
            (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => (Real.exp_pos _).le)
          have hj_m := Finset.mem_filter.mp hj
          have hmem : j ∈ Finset.Ico 1 (H.J_clear + 1) :=
            Finset.mem_Ico.mpr ⟨hj_m.2, (Finset.mem_Ico.mp hj_m.1).2⟩
          rw [← clock_eq_clock0_mul_pow P H j]
          exact hclr_num_prob j hmem v
        have htail := stretched_exp_clock_tail_sum_le (H.clock_pos 0) P.hq0 P.hq_lt1 hcclrn hξp
          (k := k₂) (m := H.J_clear) (by rw [← clock_eq_clock0_mul_pow P H k₂]; exact H.clock_le_one k₂)
        have hpow_ge : c_clr_cut ^ (-ζ) * (n : ℝ) ^ ζ ≤ (Replay.clock (H.clock 0) P.q k₂) ^ (-ξ_p) := by
          rw [← clock_eq_clock0_mul_pow P H k₂]
          calc c_clr_cut ^ (-ζ) * (n : ℝ) ^ ζ
              = (c_clr_cut / (n : ℝ)) ^ (-ζ) := by
                rw [Real.div_rpow hcclr.le hn_pos.le, Real.rpow_neg hn_pos.le, div_eq_mul_inv, inv_inv]
            _ = ((c_clr_cut / (n : ℝ)) ^ (1 / β₂)) ^ (-ξ_p) := by
                rw [← Real.rpow_mul (div_nonneg hcclr.le hn_pos.le)]; congr 1; dsimp only [ζ]; ring
            _ ≤ (H.clock k₂) ^ (-ξ_p) :=
                Real.rpow_le_rpow_of_nonpos (H.clock_pos k₂) hcut (neg_nonpos.mpr hξp.le)
        refine (h1.trans htail).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (inv_nonneg.mpr h1qξ_pos.le))
        rw [neg_mul, neg_mul, mul_assoc]
        exact neg_le_neg (mul_le_mul_of_nonneg_left hpow_ge hcclrn.le)
      calc P_full.eventProb NumEv
          ≤ ∑ v ∈ Ball, P_full.eventProb _ := P_full.eventProb_biUnion_le _ _
        _ ≤ (Ball.card : ℝ) * ((1 - Real.exp (-c_clr_n * (P.q ^ (-ξ_p) - 1)))⁻¹ *
              Real.exp (-(c_clr_n * c_clr_cut ^ (-ζ)) * (n : ℝ) ^ ζ)) :=
            (Finset.sum_le_sum hsite).trans (by rw [Finset.sum_const, nsmul_eq_mul])
        _ ≤ (125 * (n : ℝ) ^ 3) * ((1 - Real.exp (-c_clr_n * (P.q ^ (-ξ_p) - 1)))⁻¹ *
              Real.exp (-(c_clr_n * c_clr_cut ^ (-ζ)) * (n : ℝ) ^ ζ)) :=
            mul_le_mul_of_nonneg_right hBall_card (by positivity)
        _ = 125 * (1 - Real.exp (-c_clr_n * (P.q ^ (-ξ_p) - 1)))⁻¹ *
              ((n : ℝ) ^ 3 * Real.exp (-(c_clr_n * c_clr_cut ^ (-ζ)) * (n : ℝ) ^ ζ)) := by ring
        _ ≤ 125 * (1 - Real.exp (-c_clr_n * (P.q ^ (-ξ_p) - 1)))⁻¹ *
              (C_n3 * Real.exp (-c_Y * (n : ℝ) ^ ζ)) :=
            mul_le_mul_of_nonneg_left (by simpa only [c_Y, neg_mul] using hCn3_bd) (by positivity)
        _ = C_Y_num * Real.exp (-c_Y * (n : ℝ) ^ ζ) := by dsimp only [C_Y_num]; ring
    · have hemp : Finset.Ico k₂ (H.J_clear + 1) = ∅ := Finset.Ico_eq_empty (by omega)
      have hNe : NumEv = ∅ := by
        ext ω
        simp only [NumEv, hemp, Finset.mem_biUnion, Finset.mem_filter, Finset.notMem_empty,
          false_and, exists_false, and_false]
      have hCn3_nn : 0 ≤ C_n3 := by
        have h1 : (0 : ℝ) ≤ (n : ℝ) ^ 3 * Real.exp (-(c_clr_n * c_clr_cut ^ (-ζ)) * (n : ℝ) ^ ζ) := by positivity
        have h2 := h1.trans (by simpa only [neg_mul] using hCn3_bd)
        exact nonneg_of_mul_nonneg_left h2 (Real.exp_pos _)
      rw [hNe]; simp only [Replay.FiniteProductSpace.eventProb, Finset.sum_empty]
      dsimp only [C_Y_num]; positivity
  -- Combine all 3 terms!
  have hdisc_θ : C_disc * (H.clock H.m) ^ (Freedman.AtailPar / 2 - 61) ≤ C_disc * (H.clock H.m) ^ θ :=
    mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge htm htm1 (min_le_right _ _)) hCdisc
  have hfl_eq := fullProductSpace_liftFlip_eventProb H.L P.q P.hq0 P.hq_lt1 H.m I.P_priv LateFlipRaw
  have hu1 := eventProb_union_le P_full (globalDiscardEvent P H I ∪ liftFlipEvent (PrivVal := I.PrivVal) LateFlipRaw) NumEv
  have hu2 := eventProb_union_le P_full (globalDiscardEvent P H I) (liftFlipEvent (PrivVal := I.PrivVal) LateFlipRaw)
  have hmon := P_full.eventProb_mono hY_cov
  have h1 := mul_le_mul_of_nonneg_right (le_max_left C_Y_num (C_disc + 1)) (Real.exp_pos (-c_Y * (n : ℝ) ^ ζ)).le
  have h2 := mul_le_mul_of_nonneg_right (le_max_right C_Y_num (C_disc + 1)) (Real.rpow_nonneg htm.le θ)
  dsimp only [C_Y]
  linarith only [hmon, hu1, hu2, hfl_eq, hdisc_prob, hdisc_θ, hlate_bd, hnum_bd, h1, h2]

/-- **Endpoint property for ONE given run** (the repaired form of
`CommitResetExecContract.endpoint_clean_and_terminal_split`): the conclusion of the original field,
but only for the run's own family `st_run ω` / `cuts_run ω`, not for arbitrary legal families. -/
def RunEndpointProperty (P : ScaleParams) (H : HorizonConfig P) (I : ReplayCore P H)
    (st_run : FullOmega H.L H.m I.PrivCoord I.PrivVal → ℝ → GlobalStageState H.L)
    (cuts_run : FullOmega H.L H.m I.PrivCoord I.PrivVal → Finset ℝ) : Prop :=
  ∀ (ω : FullOmega H.L H.m I.PrivCoord I.PrivVal),
    (∀ x : Torus3D H.L, ω ∉ I.cm.stagePendingEv H.J_clear x) →
    (∀ (s : Fin H.m) (y : Torus3D H.L), H.J_clear ≤ s.val → ω ∉ I.cm.postCutoffAbort s y) →
    (∀ E ∈ Set.Ioo P.u P.v, E ∉ (cuts_run ω : Set ℝ) → (st_run ω E).pendingSet = ∅) ∧
    (∀ (n k₁ k₂ : ℕ), 1 ≤ n →
      (∀ j, j < k₁ → (I.cm.c_ord_cut / (n : ℝ)) ^ (1 / (3 * Freedman.uPar)) < H.clock j) →
      (∀ j, j < k₂ → (I.cm.c_clr_cut / (n : ℝ)) ^ (1 / (1 + Freedman.ehPar)) < H.clock j) →
      ∀ E ∈ Set.Ioo P.u P.v, E ∉ (cuts_run ω : Set ℝ) →
        ∃ T_ret T_omit : Finset (Torus3D H.L),
          (st_run ω E).terminalSet ⊆ T_ret ∪ T_omit ∧
          (∀ x₀ y : Torus3D H.L,
            (ResetGeom.torusL1Dist H.L x₀ y : ℝ) / 2 - (n : ℝ) / 4 ≤
              ResetGeom.collapsedDist H.L T_ret x₀ y) ∧
          (∀ v ∈ T_omit,
            (∃ j ∈ Finset.Ico k₁ (H.m + 1),
              1 ≤ j ∧ (H.clock j) ^ Freedman.aPar < H.lam ∧
              fullOmegaFlips ω ∈ ordInstallFlipEvent H.L H.m j
                (Nat.ceil (I.sw.C_u * (H.clock j) ^ (-Freedman.uPar))) v) ∨
            (∃ j ∈ Finset.Ico k₂ (H.J_clear + 1), 1 ≤ j ∧
              (∃ y : Torus3D H.L,
                (ResetGeom.torusL1Dist H.L v y : ℝ) ≤ I.cm.C_clr_rad * (H.clock j) ^ (-4 : ℝ) ∧
                (ω ∈ I.cm.stagePendingEv (j - 1) y ∨
                  ∃ (s : Fin H.m), s.val + 1 = j ∧
                    (ω ∈ I.sw.ordNumFail s y ∨ ω ∈ I.ht.heatNumFail s y ∨
                      ((H.clock j) ^ Freedman.aPar < H.lam ∧
                        fullOmegaFlips ω ∈ spatialCountAlarmFlipEvent H.L H.m j
                          (Nat.ceil (I.sw.C_chi * (H.clock j) ^ (-Freedman.chiPar))) y)))))))

/-- **Helper 4: Endpoint Realization & Bolzano–Weierstrass Extension (Obligation 6 of `TraceBridge`)**. -/
private lemma horizon_omission_mask_realize
    (P : ScaleParams) (H : HorizonConfig P) (I : ReplayCore P H)
    (st_run : FullOmega H.L H.m I.PrivCoord I.PrivVal → ℝ → GlobalStageState H.L)
    (cuts_run : FullOmega H.L H.m I.PrivCoord I.PrivVal → Finset ℝ)
    (hrun_legal : ∀ (ω : FullOmega H.L H.m I.PrivCoord I.PrivVal) (E : ℝ), E ∈ Set.Ioo P.u P.v →
      E ∉ (cuts_run ω : Set ℝ) →
      (st_run ω E).stage = H.m ∧ LegalStageBoundary P H (fullOmegaTrueSign ω) (st_run ω E))
    (hrun_evalE : ∀ (ω : FullOmega H.L H.m I.PrivCoord I.PrivVal) (E : ℝ), E ∈ Set.Ioo P.u P.v →
      E ∉ (cuts_run ω : Set ℝ) → (st_run ω E).E = E)
    (hrun_endpoint : RunEndpointProperty P H I st_run cuts_run)
    {c_ord_cut c_clr_cut : ℝ} {n : ℕ}
    (hcord_le : I.cm.c_ord_cut ≤ c_ord_cut) (hcclr_le : I.cm.c_clr_cut ≤ c_clr_cut)
    (hn1 : 1 ≤ n) (h4n4 : 4 * n + 4 < H.L)
    (hL_met : 4 * (Nat.ceil (2 * (P.C_met * (H.clock H.m) ^ (-(103 / 100 : ℝ)))) + 2) + 2 < H.L)
    (hpend_sub : ∀ j ≤ H.J_clear, ∀ x : Torus3D H.L, I.cm.stagePendingEv j x ⊆ pendWitness P H I j x) :
    let β₁ := 3 * Freedman.uPar
    let β₂ := 1 + Freedman.ehPar
    let k₁ := firstStageBelow P H H.m ((c_ord_cut / (n : ℝ)) ^ (1 / β₁))
    let k₂ := firstStageBelow P H H.J_clear ((c_clr_cut / (n : ℝ)) ^ (1 / β₂))
    let V_mask : (Torus3D H.L → Bool) → AuxSpace H.L H.m I.PrivCoord I.PrivVal → Finset (Torus3D H.L) :=
      fun _ a => omissionMaskV_flip P H I n k₁ k₂ a.1
    let Y_mask : (Torus3D H.L → Bool) → AuxSpace H.L H.m I.PrivCoord I.PrivVal → Finset (Torus3D H.L) :=
      fun η a => omissionMaskY_full P H I n k₁ k₂ (fullReverseCouplingEquiv H.L H.m I.PrivCoord I.PrivVal (η, a))
    ∀ η : Torus3D H.L → Bool, ∀ E ∈ Set.Ioo P.u P.v, ∀ a : AuxSpace H.L H.m I.PrivCoord I.PrivVal,
      (Y_mask η a = Finset.univ) ∨
      ∃ (A : Finset (Torus3D H.L)) (d : Torus3D H.L → ℂ)
        (U : Matrix (Torus3D H.L) (Torus3D H.L) ℂ),
        (TraceBridge.torusGoodSet H.L A n)ᶜ ⊆ V_mask η a ∪ Y_mask η a ∧
        (∀ j, j ∉ A → d j = 0) ∧ (∀ j, ‖d j‖ ≤ P.C_r * H.clock H.m) ∧
        (∀ j, 0 ≤ (d j).im) ∧ (∀ j ∈ A, P.c_r * H.clock H.m ≤ (d j).im) ∧
        (TraceBridge.torusHam3DOf H.L P.σ η - (E : ℂ) • 1 - Matrix.diagonal d) * U = 1 ∧
        U * (TraceBridge.torusHam3DOf H.L P.σ η - (E : ℂ) • 1 - Matrix.diagonal d) = 1 ∧
        (∀ j ∈ A, (U j j).im ≤ P.C_U) := by
  intro β₁ β₂ k₁ k₂ V_mask Y_mask η E hE a
  let ω := fullReverseCouplingEquiv H.L H.m I.PrivCoord I.PrivVal (η, a)
  by_cases hd : ω ∈ globalDiscardEvent P H I
  · left; dsimp only [Y_mask, omissionMaskY_full]; rw [ite_eq_left hd]
  · right
    have hnoPend : ∀ x : Torus3D H.L, ω ∉ I.cm.stagePendingEv H.J_clear x := fun x hx =>
      hd (Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨x, Finset.mem_univ _, hx⟩))
    have hnoAbort : ∀ (s : Fin H.m) (y : Torus3D H.L), H.J_clear ≤ s.val → ω ∉ I.cm.postCutoffAbort s y :=
      fun s y hsJ hsy => hd (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
        ⟨(s, y), Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsJ⟩, Finset.mem_univ _⟩, hsy⟩))
    have hη_eq : fullOmegaTrueSign ω = η := fullOmegaTrueSign_coupling H.L H.m I.PrivCoord I.PrivVal η a
    let st_m := st_run ω
    let cuts := cuts_run ω
    have hleg_m : ∀ E' ∈ Set.Ioo P.u P.v, E' ∉ (cuts : Set ℝ) →
        (st_m E').stage = H.m ∧ LegalStageBoundary P H (fullOmegaTrueSign ω) (st_m E') :=
      fun E' hE' hnc => hrun_legal ω E' hE' hnc
    obtain ⟨hclean, hsplit⟩ := hrun_endpoint ω hnoPend hnoAbort
    have hβ1_pos : 0 < β₁ := mul_pos (by norm_num) Freedman.uPar_pos
    have hβ2_pos : 0 < β₂ := by unfold β₂ Freedman.ehPar; norm_num
    refine StageState.realize_extend_to_all_Ioo P.σ η (H.clock_pos H.m) P.hcr_pos (le_trans P.hcr_pos.le P.hcr_le)
      hL_met cuts n (V_mask η a ∪ Y_mask η a) ?_ E hE
    intro E' hE' hnc
    obtain ⟨hstage_m, hleg_raw⟩ := hleg_m E' hE' hnc
    have hleg : LegalStageBoundary P H η (st_m E') := by rwa [hη_eq] at hleg_raw
    have hpend_empty : (st_m E').pendingSet = ∅ := hclean E' hE' hnc
    have hreal := StageState.legal_endpoint_implies_realize P H η (st_m E') hleg hstage_m hpend_empty
    have hE'_eq : (st_m E').E = E' := hrun_evalE ω E' hE' hnc
    have hr1 := hreal.2.2.2.2.1
    have hr2 := hreal.2.2.2.2.2.1
    rw [hE'_eq] at hr1 hr2
    refine ⟨(st_m E').activeSet,
      fun j => if j ∈ (st_m E').activeSet then (H.clock H.m : ℂ) * ((st_m E').site j).rExact else 0,
      (st_m E').fullRes, ?_, ?_, hreal.1, hreal.2.1, hreal.2.2.1, hreal.2.2.2.1,
      hr1, hr2, hreal.2.2.2.2.2.2⟩
    · intro x₀ hx₀
      have hk1_lt : ∀ j, j < k₁ → (I.cm.c_ord_cut / (n : ℝ)) ^ (1 / (3 * Freedman.uPar)) < H.clock j := fun j hj => by
        have hjM : j ≤ H.m := Nat.lt_succ_iff.mp (lt_of_lt_of_le hj (firstStageBelow_le P H H.m _))
        have hlt := (firstStageBelow_spec P H H.m ((c_ord_cut / (n : ℝ)) ^ (1 / β₁))).1 j hj hjM
        have hle_c : (I.cm.c_ord_cut / (n : ℝ)) ^ (1 / β₁) ≤ (c_ord_cut / (n : ℝ)) ^ (1 / β₁) :=
          Real.rpow_le_rpow (div_nonneg I.cm.hc_ord_pos.le (Nat.cast_nonneg n))
            (div_le_div_of_nonneg_right hcord_le (Nat.cast_nonneg n)) (by positivity)
        exact lt_of_le_of_lt hle_c hlt
      have hk2_lt : ∀ j, j < k₂ → (I.cm.c_clr_cut / (n : ℝ)) ^ (1 / (1 + Freedman.ehPar)) < H.clock j := fun j hj => by
        have hjJ : j ≤ H.J_clear := Nat.lt_succ_iff.mp (lt_of_lt_of_le hj (firstStageBelow_le P H H.J_clear _))
        have hlt := (firstStageBelow_spec P H H.J_clear ((c_clr_cut / (n : ℝ)) ^ (1 / β₂))).1 j hj hjJ
        have hle_c : (I.cm.c_clr_cut / (n : ℝ)) ^ (1 / β₂) ≤ (c_clr_cut / (n : ℝ)) ^ (1 / β₂) :=
          Real.rpow_le_rpow (div_nonneg I.cm.hc_clr_pos.le (Nat.cast_nonneg n))
            (div_le_div_of_nonneg_right hcclr_le (Nat.cast_nonneg n)) (by positivity)
        exact lt_of_le_of_lt hle_c hlt
      obtain ⟨T_ret, T_omit, hsub, hmet, homit⟩ := hsplit n k₁ k₂ hn1 hk1_lt hk2_lt E' hE' hnc
      obtain ⟨γ, hγ, hγ_compl⟩ := (StageState.mem_torusGoodSet_compl_iff_fwdPath H.L (st_m E').activeSet n x₀).mp hx₀
      have hγ_term : ∀ idx : Fin (n + 1), γ idx ∈ T_ret ∪ T_omit := fun idx =>
        hsub ((st_m E').terminalSet_eq_compl_activeSet ▸ hγ_compl idx)
      obtain ⟨v, hv_omit, hv_dist⟩ :=
        ResetGeom.no_retained_all_terminal_fwdPath T_ret T_omit x₀ hn1 h4n4 (hmet x₀) γ hγ hγ_term
      have hfl_eq : fullOmegaFlips ω = a.1 := fullOmegaFlips_coupling H.L H.m I.PrivCoord I.PrivVal η a
      rcases homit v hv_omit with
        ⟨j, hj, hj1, hlate, hord_fl⟩ | ⟨j, hj, hj1, y, hvy, hclr_case⟩
      · by_cases hzj : H.zClock j ≤ maskSplitFrac * H.zClock H.m
        · refine Finset.mem_union_left _ ?_
          dsimp only [V_mask]; rw [mem_omissionMaskV_flip]
          refine ⟨v, hv_dist, Or.inl ⟨j, hj, hj1, hzj, hlate, ?_⟩⟩
          rwa [← hfl_eq]
        · push Not at hzj
          refine Finset.mem_union_right _ ?_
          dsimp only [Y_mask, omissionMaskY_full]; rw [ite_eq_right hd]
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, v, hv_dist, Or.inl ⟨j, hj, hj1, hzj, hlate, hord_fl⟩⟩
      · have hjJ : j ≤ H.J_clear := Nat.lt_succ_iff.mp (Finset.mem_Ico.mp hj).2
        have hsplit_clr : fullOmegaFlips ω ∈ clearMarkFlipRaw P H I j v ∨ ω ∈ clearMarkNum P H I j v := by
          rcases hclr_case with hpend_prev | ⟨s, hsj, hord_n | hheat_n | ⟨hlate, hsp_fl⟩⟩
          · by_cases hj_prev : j - 1 = 0
            · rw [hj_prev, I.cm.stagePendingEv_zero] at hpend_prev
              exact (Finset.notMem_empty ω hpend_prev).elim
            · have hpw := hpend_sub (j - 1) (by omega) y hpend_prev
              rw [pendWitness_eq_flip_union_num P H I (Nat.pos_of_ne_zero hj_prev) y] at hpw
              rcases Finset.mem_union.mp hpw with hfl | hnum
              · left
                refine Finset.mem_biUnion.mpr ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvy⟩,
                  Finset.mem_union_left _ (Finset.mem_filter.mp hfl).2⟩
              · right
                refine Finset.mem_biUnion.mpr ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvy⟩,
                  Finset.mem_union_left _ hnum⟩
          · right
            refine Finset.mem_biUnion.mpr ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvy⟩,
              Finset.mem_union_right _ (Finset.mem_biUnion.mpr
                ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsj⟩, Finset.mem_union_left _ hord_n⟩)⟩
          · right
            refine Finset.mem_biUnion.mpr ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvy⟩,
              Finset.mem_union_right _ (Finset.mem_biUnion.mpr
                ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsj⟩, Finset.mem_union_right _ hheat_n⟩)⟩
          · left
            refine Finset.mem_biUnion.mpr ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvy⟩,
              Finset.mem_union_right _ (by rw [ite_eq_left hlate]; exact hsp_fl)⟩
        rcases hsplit_clr with hclr_fl | hclr_num
        · by_cases hzj : H.zClock j ≤ maskSplitFrac * H.zClock H.m
          · refine Finset.mem_union_left _ ?_
            dsimp only [V_mask]
            rw [mem_omissionMaskV_flip]
            refine ⟨v, hv_dist, Or.inr ⟨j, hj, hj1, hzj, ?_⟩⟩
            rwa [← hfl_eq]
          · push Not at hzj
            refine Finset.mem_union_right _ ?_
            dsimp only [Y_mask, omissionMaskY_full]; rw [ite_eq_right hd]
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, v, hv_dist, Or.inr (Or.inl ⟨j, hj, hj1, hzj, hclr_fl⟩)⟩
        · refine Finset.mem_union_right _ ?_
          dsimp only [Y_mask, omissionMaskY_full]; rw [ite_eq_right hd]
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, v, hv_dist, Or.inr (Or.inr ⟨j, hj, hj1, hclr_num⟩)⟩
    · intro x z
      have hm := hleg.collapsed_metric x z
      rw [(st_m E').terminalSet_eq_compl_activeSet] at hm
      rw [hleg.t_eq, hstage_m] at hm
      linarith only [hm]

/-- The `ReplayCore` of Part C's repaired inputs together with a run-tied geometry contract. -/
def coreOfRun {P : ScaleParams} {H : HorizonConfig P} {S0 : Stage0StartData P H}
    (I : GapC.RepairedStageReplayInputs P H) (G : GapC.RunGeometryContract P H S0 I) :
    ReplayCore P H where
  PrivCoord := I.PrivCoord
  instFin := I.instFin
  instDec := I.instDec
  PrivVal := I.PrivVal
  instFinVal := I.instFinVal
  instDecVal := I.instDecVal
  P_priv := I.P_priv
  privSite := I.privSite
  sw := I.sw
  ht := I.ht
  cm :=
    { C_exp := G.C_exp, hCexp_ge1 := G.hCexp_ge1, C_guard := G.C_guard,
      hCguard_ge1 := G.hCguard_ge1, C_clr_rad := G.C_clr_rad, hCclr_ge1 := G.hCclr_ge1,
      c_ord_cut := G.c_ord_cut, hc_ord_pos := G.hc_ord_pos, c_clr_cut := G.c_clr_cut,
      hc_clr_pos := G.hc_clr_pos, stagePendingEv := G.stagePendingEv,
      stagePendingEv_zero := G.stagePendingEv_zero,
      pending_ancestry_bfs := G.pending_ancestry_bfs,
      postCutoffAbort := G.postCutoffAbort, postCutoffAbort_cover := G.postCutoffAbort_cover }

/-- The run of Part C's repaired inputs satisfies the endpoint property, for its own final family. -/
theorem coreOfRun_endpoint {P : ScaleParams} {H : HorizonConfig P} {S0 : Stage0StartData P H}
    (I : GapC.RepairedStageReplayInputs P H) (G : GapC.RunGeometryContract P H S0 I) :
    RunEndpointProperty P H (coreOfRun I G) (GapC.repairedFinalState P H S0 I)
      (GapC.repairedFinalCuts P H S0 I) :=
  fun ω hnoPend hnoAbort => G.endpoint_clean_and_terminal_split ω hnoPend hnoAbort

/-- **Repaired uniform family, indexed by the stage-0 datum.** As
`GapC.RepairedUniformStageReplayFamily`, but the inputs may depend on `S0` as well (the heat-trial
inputs of Part B are read off the run, which starts from `S0`).  The master proof only uses the
inputs at its own `S0`. -/
structure RepairedUniformFamilyS0 (a b : ℝ) (ha : -6 < a) (hab : a ≤ b) (hb : b < 6) where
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
    (_S0 : Stage0StartData (mkMultiscaleScaleParams ha hab hb q hq_lo hq_lt1 Nc hNc σ hσ0
      (lt_of_lt_of_le hσ_lt (min_le_right _ _))) H),
    GapC.RepairedStageReplayInputs (mkMultiscaleScaleParams ha hab hb q hq_lo hq_lt1 Nc hNc σ hσ0
      (lt_of_lt_of_le hσ_lt (min_le_right _ _))) H
  geometry : ∀ (σ : ℝ) (hσ0 : 0 < σ) (hσ_lt : σ < min σ_exec (stage0SigmaThresh a b))
    (H : HorizonConfig (mkMultiscaleScaleParams ha hab hb q hq_lo hq_lt1 Nc hNc σ hσ0
      (lt_of_lt_of_le hσ_lt (min_le_right _ _))))
    (S0 : Stage0StartData (mkMultiscaleScaleParams ha hab hb q hq_lo hq_lt1 Nc hNc σ hσ0
      (lt_of_lt_of_le hσ_lt (min_le_right _ _))) H),
    GapC.RunGeometryContract (mkMultiscaleScaleParams ha hab hb q hq_lo hq_lt1 Nc hNc σ hσ0
      (lt_of_lt_of_le hσ_lt (min_le_right _ _))) H S0 (inputs σ hσ0 hσ_lt H S0)
  hconsts : ∀ σ hσ0 hσ_lt H S0,
    let I := inputs σ hσ0 hσ_lt H S0
    I.sw.C_ord_cut ≤ C_ord_cut ∧
    I.ht.C_heat_cut ≤ C_heat_cut ∧
    c_fail ≤ I.sw.c_tile_fail ∧ γ_fail ≤ I.sw.γ_tile_fail ∧
    c_fail ≤ I.ht.c_heat_fail ∧ γ_fail ≤ I.ht.γ_heat_fail ∧
    I.sw.C_chi ≤ C_chi ∧ I.sw.C_u ≤ C_u
  hgeom_consts : ∀ σ hσ0 hσ_lt H S0,
    let G := geometry σ hσ0 hσ_lt H S0
    G.C_exp ≤ C_exp ∧ G.C_guard ≤ C_guard ∧ G.C_clr_rad ≤ C_clr_rad ∧
    G.c_ord_cut ≤ c_ord_cut ∧ G.c_clr_cut ≤ c_clr_cut

/-- Part C's repaired family is an `S0`-indexed family (inputs not depending on `S0`). -/
def RepairedUniformFamilyS0.ofGapC {a b : ℝ} {ha : -6 < a} {hab : a ≤ b} {hb : b < 6}
    (F : GapC.RepairedUniformStageReplayFamily a b ha hab hb) :
    RepairedUniformFamilyS0 a b ha hab hb where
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
  inputs := fun σ hσ0 hσ_lt H _ => F.inputs σ hσ0 hσ_lt H
  geometry := fun σ hσ0 hσ_lt H S0 => F.geometry σ hσ0 hσ_lt H S0
  hconsts := fun σ hσ0 hσ_lt H _ => F.hconsts σ hσ0 hσ_lt H
  hgeom_consts := fun σ hσ0 hσ_lt H S0 => F.hgeom_consts σ hσ0 hσ_lt H S0

/-- **Repaired master theorem (`S0`-indexed form).** Same conclusion as
`Anderson3D.Multiscale.anderson3d_pure_AC_of_stage_replay_inputs`, from a repaired uniform
family `RepairedUniformFamilyS0` (repaired inputs + run-tied geometry contract), in
which the endpoint property is only required for the run's own final family
`GapC.repairedFinalState` / `GapC.repairedFinalCuts`.  The proof is the original one. -/
theorem anderson3d_pure_AC_of_repaired_family_S0
    {a b : ℝ} (ha : -6 < a) (hab : a ≤ b) (hb : b < 6)
    (F : RepairedUniformFamilyS0 a b ha hab hb) :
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
    mkStage0HorizonConfig P h4σ2_le1 (m₀ + k) (hm_spec k).1 (hm_spec k).2 (LSeq k) (hL_ge_tm20 k)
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
  let I₀ : GapC.RepairedStageReplayInputs P H := F.inputs σ hσ_pos hσ_F H S0
  let G : GapC.RunGeometryContract P H S0 I₀ := F.geometry σ hσ_pos hσ_F H S0
  let I : ReplayCore P H := coreOfRun I₀ G
  have hIc0 := F.hconsts σ hσ_pos hσ_F H S0
  have hGc := F.hgeom_consts σ hσ_pos hσ_F H S0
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

/-- **Repaired master theorem.** Same conclusion as
`Anderson3D.Multiscale.anderson3d_pure_AC_of_stage_replay_inputs`, from Part C's repaired uniform
family `GapC.RepairedUniformStageReplayFamily`. -/
theorem anderson3d_pure_AC_of_repaired_stage_replay_inputs
    {a b : ℝ} (ha : -6 < a) (hab : a ≤ b) (hb : b < 6)
    (F : GapC.RepairedUniformStageReplayFamily a b ha hab hb) :
    ∃ σ₀ : ℝ, 0 < σ₀ ∧
      ∀ σ : ℝ, 0 < σ → σ < σ₀ →
        ∃ u v : ℝ, -6 < u ∧ u < a ∧ b < v ∧ v < 6 ∧
          ∀ᵐ ω ∂bernoulliMeasure3D,
            (∀ x : Site3D, (spectralMeasure σ ω x).singularPart volume (Set.Ioo u v) = 0) ∧
            (∀ c d : ℝ, u ≤ c → c < d → d ≤ v →
              ∃ x : Site3D, 0 < spectralMeasure σ ω x (Set.Ioo c d)) :=
  anderson3d_pure_AC_of_repaired_family_S0 ha hab hb (RepairedUniformFamilyS0.ofGapC F)


end OmissionMasksAndMasterPureAC

end

end Anderson3D.Multiscale.MasterRepair
