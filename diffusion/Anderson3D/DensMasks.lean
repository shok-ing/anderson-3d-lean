import Anderson3D.MasterRepairMaster
import Anderson3D.DensInstall

/-!
# Site densities: the masks as explicit functions of the path length

`MasterRepairMaster.lean` keeps the two masks private and uses them for one path length at a time. This file
opens the private definitions and gives:

* `maskV_marginal_aux`: the first mask has probability at most `C / n` for given signs. The proof is that of the private
  `horizon_omission_mask_V_props` (first clause) of `MasterRepairMaster.lean`, without its last line (`≤ 1/3584`).
* `bad_sub_mask`: off the discard event the final pending set is empty and every bad site of the run's own
  final active set is in the masks. The proof is that of the private `horizon_omission_mask_realize`, which states it
  for an existential active set.
* `mark_mem_mask`: an installation mark (`InstallMark`) at a late stage puts the site into the masks of every
  path length whose thresholds are above the clock.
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

open private eventProb_union_le omissionMaskV_flip mem_omissionMaskV_flip omissionMaskY_full
  from Anderson3D.MasterRepairMaster

noncomputable section

/-! ## 1. The first mask -/

/-- **The first mask has probability at most `C / n`**, for given signs. -/
lemma maskV_marginal_aux
    (P : ScaleParams) (H : HorizonConfig P) (I : ReplayCore P H)
    {C_u c_ord_cut c_clr_cut : ℝ} {n n₀ : ℕ}
    (hCu : 1 ≤ C_u) (hCu_le : I.sw.C_u ≤ C_u)
    (hcord : 0 < c_ord_cut) (hcclr : 0 < c_clr_cut)
    (hn0 : 1 ≤ n₀) (hn_ge : n₀ ≤ n)
    (hclr_flip_prob : ∀ j ∈ Finset.Ico 1 (H.J_clear + 1), ∀ x : Torus3D H.L,
      (StageState.flipProductSpace H.L P.q P.hq0 P.hq_lt1 H.m).eventProb (clearMarkFlipRaw P H I j x) ≤
        Real.exp (-(Freedman.AtailPar * H.zClock j / 2))) :
    let θ₁ := 1 - 2 * Freedman.aPar - 3 * Freedman.uPar
    let θ₂ := Freedman.AtailPar / 2
    let C_ord_p := (5 * C_u) ^ 3 * (2 * P.q * (1 - P.q))⁻¹
    let β₁ := 3 * Freedman.uPar
    let β₂ := 1 + Freedman.ehPar
    let k₁ := firstStageBelow P H H.m ((c_ord_cut / (n : ℝ)) ^ (1 / β₁))
    let k₂ := firstStageBelow P H H.J_clear ((c_clr_cut / (n : ℝ)) ^ (1 / β₂))
    let w_aux : (Torus3D H.L → Bool) → AuxSpace H.L H.m I.PrivCoord I.PrivVal → ℝ :=
      fun _ a => auxWeight H.L P.q P.hq0 P.hq_lt1 H.m I.P_priv a
    let V_mask : (Torus3D H.L → Bool) → AuxSpace H.L H.m I.PrivCoord I.PrivVal → Finset (Torus3D H.L) :=
      fun _ a => omissionMaskV_flip P H I n k₁ k₂ a.1
    ∀ η i, ∑ a : AuxSpace H.L H.m I.PrivCoord I.PrivVal,
      w_aux η a * (if i ∈ V_mask η a then (1 : ℝ) else 0) ≤
        125 * (C_ord_p * c_ord_cut ^ (θ₁ / β₁) / (1 - P.q ^ θ₁) +
          c_clr_cut ^ (θ₂ / β₂) / (1 - P.q ^ θ₂)) / (n : ℝ) := by
  intro θ₁ θ₂ C_ord_p β₁ β₂ k₁ k₂ w_aux V_mask
  let P_flip := StageState.flipProductSpace H.L P.q P.hq0 P.hq_lt1 H.m
  have hθ1_pos : 0 < θ₁ := Freedman.late_cascade_exponent_pos
  have hθ2_pos : 0 < θ₂ := div_pos Freedman.AtailPar_pos two_pos
  have hV_exp1 : (4 : ℝ) < θ₁ / β₁ := by unfold θ₁ β₁ Freedman.aPar Freedman.uPar; norm_num
  have hV_exp2 : (4 : ℝ) < θ₂ / β₂ := by
    unfold θ₂ β₂ Freedman.AtailPar Freedman.alphaPar Freedman.nuPar Freedman.K0Par Freedman.ehPar; norm_num
  have hCordp_nn : 0 ≤ C_ord_p := by
    have := sub_pos.mpr P.hq_lt1; have := P.hq0; dsimp only [C_ord_p]; positivity
  have h1q1_pos : 0 < 1 - P.q ^ θ₁ := sub_pos.mpr (Real.rpow_lt_one P.hq0.le P.hq_lt1 hθ1_pos)
  have h1q2_pos : 0 < 1 - P.q ^ θ₂ := sub_pos.mpr (Real.rpow_lt_one P.hq0.le P.hq_lt1 hθ2_pos)
  let C_V_pol : ℝ := 125 * (C_ord_p * c_ord_cut ^ (θ₁ / β₁) / (1 - P.q ^ θ₁) +
    c_clr_cut ^ (θ₂ / β₂) / (1 - P.q ^ θ₂))
  have htm := H.clock_pos H.m
  have htm1 := H.clock_le_one H.m
  · -- conditional marginal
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
        w_aux (fun _ => false) a * (if i ∈ V_mask (fun _ => false) a then (1 : ℝ) else 0) ≤ C_V_pol / (n : ℝ)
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

/-! ## 2. Bad sites are masked -/

/-- **Bad sites of the final active set are masked**, off the discard event. -/
lemma bad_sub_mask
    (P : ScaleParams) (H : HorizonConfig P) (I : ReplayCore P H)
    (st_run : FullOmega H.L H.m I.PrivCoord I.PrivVal → ℝ → GlobalStageState H.L)
    (cuts_run : FullOmega H.L H.m I.PrivCoord I.PrivVal → Finset ℝ)
    (hrun_endpoint : RunEndpointProperty P H I st_run cuts_run)
    {c_ord_cut c_clr_cut : ℝ} {n : ℕ}
    (hcord_le : I.cm.c_ord_cut ≤ c_ord_cut) (hcclr_le : I.cm.c_clr_cut ≤ c_clr_cut)
    (hpend_sub : ∀ j ≤ H.J_clear, ∀ x : Torus3D H.L, I.cm.stagePendingEv j x ⊆ pendWitness P H I j x)
    (ω : FullOmega H.L H.m I.PrivCoord I.PrivVal) (hd : ω ∉ globalDiscardEvent P H I)
    {E' : ℝ} (hE' : E' ∈ Set.Ioo P.u P.v) (hnc : E' ∉ (cuts_run ω : Set ℝ)) :
    let β₁ := 3 * Freedman.uPar
    let β₂ := 1 + Freedman.ehPar
    let k₁ := firstStageBelow P H H.m ((c_ord_cut / (n : ℝ)) ^ (1 / β₁))
    let k₂ := firstStageBelow P H H.J_clear ((c_clr_cut / (n : ℝ)) ^ (1 / β₂))
    (st_run ω E').pendingSet = ∅ ∧
    (1 ≤ n → 4 * n + 4 < H.L → (TraceBridge.torusGoodSet H.L (st_run ω E').activeSet n)ᶜ ⊆
      omissionMaskV_flip P H I n k₁ k₂ (fullOmegaFlips ω) ∪ omissionMaskY_full P H I n k₁ k₂ ω) := by
  intro β₁ β₂ k₁ k₂
  let st_m := st_run ω
  have hnoPend : ∀ x : Torus3D H.L, ω ∉ I.cm.stagePendingEv H.J_clear x := fun x hx =>
    hd (Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨x, Finset.mem_univ _, hx⟩))
  have hnoAbort : ∀ (s : Fin H.m) (y : Torus3D H.L), H.J_clear ≤ s.val → ω ∉ I.cm.postCutoffAbort s y :=
    fun s y hsJ hsy => hd (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
      ⟨(s, y), Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsJ⟩, Finset.mem_univ _⟩, hsy⟩))
  obtain ⟨hclean, hsplit⟩ := hrun_endpoint ω hnoPend hnoAbort
  have hβ1_pos : 0 < β₁ := mul_pos (by norm_num) Freedman.uPar_pos
  have hβ2_pos : 0 < β₂ := by unfold β₂ Freedman.ehPar; norm_num
  refine ⟨hclean E' hE' hnc, ?_⟩
  intro hn1 h4n4 x₀ hx₀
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
  rcases homit v hv_omit with
    ⟨j, hj, hj1, hlate, hord_fl⟩ | ⟨j, hj, hj1, y, hvy, hclr_case⟩
  · by_cases hzj : H.zClock j ≤ maskSplitFrac * H.zClock H.m
    · refine Finset.mem_union_left _ ?_
      rw [mem_omissionMaskV_flip]
      refine ⟨v, hv_dist, Or.inl ⟨j, hj, hj1, hzj, hlate, hord_fl⟩⟩
    · push Not at hzj
      refine Finset.mem_union_right _ ?_
      dsimp only [omissionMaskY_full]; rw [ite_eq_right hd]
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
        rw [mem_omissionMaskV_flip]
        refine ⟨v, hv_dist, Or.inr ⟨j, hj, hj1, hzj, hclr_fl⟩⟩
      · push Not at hzj
        refine Finset.mem_union_right _ ?_
        dsimp only [omissionMaskY_full]; rw [ite_eq_right hd]
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, v, hv_dist, Or.inr (Or.inl ⟨j, hj, hj1, hzj, hclr_fl⟩)⟩
    · refine Finset.mem_union_right _ ?_
      dsimp only [omissionMaskY_full]; rw [ite_eq_right hd]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, v, hv_dist, Or.inr (Or.inr ⟨j, hj, hj1, hclr_num⟩)⟩

/-! ## 3. A late mark puts the site into the masks -/

/-- `firstStageBelow` is at most any stage below the threshold. -/
lemma firstStageBelow_le_of (P : ScaleParams) (H : HorizonConfig P) {M j : ℕ} {thresh : ℝ} (hj : j ≤ M)
    (h : H.clock j ≤ thresh) : firstStageBelow P H M thresh ≤ j := by
  by_contra hlt
  exact absurd ((firstStageBelow_spec P H M thresh).1 j (not_le.mp hlt) hj) (not_lt.mpr h)

variable {P : ScaleParams} {H : HorizonConfig P} {S0 : Stage0StartData P H}

/-- On the discard event every site is in the second mask. -/
lemma mem_maskY_of_discard (I : ReplayCore P H) (n k₁ k₂ : ℕ) {ω : FullOmega H.L H.m I.PrivCoord I.PrivVal}
    (hd : ω ∈ globalDiscardEvent P H I) (i : Torus3D H.L) : i ∈ omissionMaskY_full P H I n k₁ k₂ ω := by
  unfold omissionMaskY_full; rw [ite_eq_left hd]; exact Finset.mem_univ _

/-- A late mark within distance `2 n` puts the site into the second mask. -/
lemma mem_maskY_of (I : ReplayCore P H) (n k₁ k₂ : ℕ) {ω : FullOmega H.L H.m I.PrivCoord I.PrivVal}
    {i v : Torus3D H.L} (hv : ResetGeom.torusL1Dist H.L i v ≤ 2 * n)
    (h : (∃ j ∈ Finset.Ico k₁ (H.m + 1), 1 ≤ j ∧ maskSplitFrac * H.zClock H.m < H.zClock j ∧
          (H.clock j) ^ Freedman.aPar < H.lam ∧ fullOmegaFlips ω ∈
            ordInstallFlipEvent H.L H.m j (Nat.ceil (I.sw.C_u * (H.clock j) ^ (-Freedman.uPar))) v) ∨
        (∃ j ∈ Finset.Ico k₂ (H.J_clear + 1), 1 ≤ j ∧ maskSplitFrac * H.zClock H.m < H.zClock j ∧
          fullOmegaFlips ω ∈ clearMarkFlipRaw P H I j v) ∨
        (∃ j ∈ Finset.Ico k₂ (H.J_clear + 1), 1 ≤ j ∧ ω ∈ clearMarkNum P H I j v)) :
    i ∈ omissionMaskY_full P H I n k₁ k₂ ω := by
  by_cases hd : ω ∈ globalDiscardEvent P H I
  · exact mem_maskY_of_discard I n k₁ k₂ hd i
  · unfold omissionMaskY_full; rw [ite_eq_right hd]
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, v, hv, h⟩

/-- **A marked site is in the masks** of every path length whose threshold is above the clock. -/
theorem mark_mem_mask (I₀ : GapC.RepairedStageReplayInputs P H) (G : GapC.RunGeometryContract P H S0 I₀)
    (hpend_sub : ∀ j ≤ H.J_clear, ∀ x : Torus3D H.L,
      (coreOfRun I₀ G).cm.stagePendingEv j x ⊆ pendWitness P H (coreOfRun I₀ G) j x)
    (hev : ∀ j ≤ H.J_clear, ∀ y, GapC.runPendingEv P H S0 I₀ j y ⊆ (coreOfRun I₀ G).cm.stagePendingEv j y)
    {n j : ℕ} {th₁ th₂ : ℝ} (hj1 : 1 ≤ j) (hjm : j ≤ H.m) (ht₁ : H.clock j ≤ th₁) (ht₂ : H.clock j ≤ th₂)
    {i : Torus3D H.L} {ω : FullOmega H.L H.m I₀.PrivCoord I₀.PrivVal}
    (hmark : InstallMark P H S0 I₀ G.C_clr_rad j i ω) :
    i ∈ omissionMaskV_flip P H (coreOfRun I₀ G) n (firstStageBelow P H H.m th₁)
        (firstStageBelow P H H.J_clear th₂) (fullOmegaFlips ω) ∪
      omissionMaskY_full P H (coreOfRun I₀ G) n (firstStageBelow P H H.m th₁)
        (firstStageBelow P H H.J_clear th₂) ω := by
  set I : ReplayCore P H := coreOfRun I₀ G with hI
  have hii : ResetGeom.torusL1Dist H.L i i ≤ 2 * n := by rw [ResetGeom.torusL1Dist_self]; exact Nat.zero_le _
  have hk1 : j ∈ Finset.Ico (firstStageBelow P H H.m th₁) (H.m + 1) :=
    Finset.mem_Ico.mpr ⟨firstStageBelow_le_of P H hjm ht₁, by omega⟩
  rcases hmark with ⟨hlate, hfl⟩ | ⟨hjJ, y, hvy, hcase⟩
  · by_cases hzj : H.zClock j ≤ maskSplitFrac * H.zClock H.m
    · refine Finset.mem_union_left _ ?_
      rw [mem_omissionMaskV_flip]
      exact ⟨i, hii, Or.inl ⟨j, hk1, hj1, hzj, hlate, hfl⟩⟩
    · push Not at hzj
      refine Finset.mem_union_right _ ?_
      exact mem_maskY_of I n _ _ hii (Or.inl ⟨j, hk1, hj1, hzj, hlate, hfl⟩)
  · have hk2 : j ∈ Finset.Ico (firstStageBelow P H H.J_clear th₂) (H.J_clear + 1) :=
      Finset.mem_Ico.mpr ⟨firstStageBelow_le_of P H hjJ ht₂, by omega⟩
    have hsplit : fullOmegaFlips ω ∈ clearMarkFlipRaw P H I j i ∨ ω ∈ clearMarkNum P H I j i := by
      rcases hcase with hpend | ⟨s, hsj, hord | hheat | ⟨hlate, hsp⟩⟩
      · have hp := hev (j - 1) (by omega) y hpend
        by_cases hj0 : j - 1 = 0
        · rw [hj0, I.cm.stagePendingEv_zero] at hp
          exact (Finset.notMem_empty ω hp).elim
        · have hpw := hpend_sub (j - 1) (by omega) y hp
          rw [pendWitness_eq_flip_union_num P H I (Nat.pos_of_ne_zero hj0) y] at hpw
          rcases Finset.mem_union.mp hpw with hf | hnum
          · left
            exact Finset.mem_biUnion.mpr ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvy⟩,
              Finset.mem_union_left _ (Finset.mem_filter.mp hf).2⟩
          · right
            exact Finset.mem_biUnion.mpr ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvy⟩,
              Finset.mem_union_left _ hnum⟩
      · right
        exact Finset.mem_biUnion.mpr ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvy⟩,
          Finset.mem_union_right _ (Finset.mem_biUnion.mpr
            ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsj⟩, Finset.mem_union_left _ hord⟩)⟩
      · right
        exact Finset.mem_biUnion.mpr ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvy⟩,
          Finset.mem_union_right _ (Finset.mem_biUnion.mpr
            ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsj⟩, Finset.mem_union_right _ hheat⟩)⟩
      · left
        exact Finset.mem_biUnion.mpr ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvy⟩,
          Finset.mem_union_right _ (by rw [ite_eq_left hlate]; exact hsp)⟩
    rcases hsplit with hf | hnum
    · by_cases hzj : H.zClock j ≤ maskSplitFrac * H.zClock H.m
      · refine Finset.mem_union_left _ ?_
        rw [mem_omissionMaskV_flip]
        exact ⟨i, hii, Or.inr ⟨j, hk2, hj1, hzj, hf⟩⟩
      · push Not at hzj
        refine Finset.mem_union_right _ ?_
        exact mem_maskY_of I n _ _ hii (Or.inr (Or.inl ⟨j, hk2, hj1, hzj, hf⟩))
    · refine Finset.mem_union_right _ ?_
      exact mem_maskY_of I n _ _ hii (Or.inr (Or.inr ⟨j, hk2, hj1, hnum⟩))

end

end Anderson3D.Dens
