import Anderson3D.MsdMask
import Anderson3D.DensMaster

/-!
# The common mask of the finished run: components have all moments

`exists_compBounds`: for the uniform family of the main construction and every power `b ≤ 10 ^ 6` there are constants, free
of `σ`, of the horizon and of the volume, and a threshold for the first clock below which

* `reach`: `P(the component of x in the common mask reaches distance r) ≤ r ^ (-(2 b + 3))` for all sites and all `r ≥ 1`;
* `split`: this event is contained in the union of a flip-only event `flipBad x r` with probability `≤ r ^ (-b)` and an
  event `numBad x r` with probability `≤ C exp (-c r ^ η)`;
* `mark`: every site with an installation mark of some stage is in the mask.

`run_terminal_sub`: at every stage and every energy off the cuts the terminal sites of the run are in the mask.
-/

set_option linter.unusedSectionVars false

namespace Anderson3D.Msd

open scoped BigOperators Classical
open Finset
open Anderson3D Anderson3D.StageState Anderson3D.Stage0Discharge Anderson3D.Multiscale Anderson3D.Multiscale.MasterRepair
open Anderson3D.Dens (InstallMark)
open AndersonTools

open private clearing_mark_prob_bounds from Anderson3D.MasterRepairMaster
open private pendWitness_geom_and_leaf_setup from Anderson3D.MasterRepairPending

noncomputable section

variable {P : ScaleParams} {H : HorizonConfig P}

/-- The measure of the full sample space. -/
abbrev fullP (I : ReplayCore P H) : Replay.FiniteProductSpace (FullCoord H.L H.m I.PrivCoord) (FullVal H.L H.m I.PrivCoord I.PrivVal) :=
  fullProductSpace H.L P.q P.hq0 P.hq_lt1 H.m I.PrivCoord I.PrivVal I.P_priv

/-- The component of `x` in the common mask reaches distance `r`. -/
def reachEv (I : ReplayCore P H) (x : Torus3D H.L) (r : ℕ) : Finset (FullOmega H.L H.m I.PrivCoord I.PrivVal) :=
  RE (torusGeo H.L) (markE I) (tyA H) x r

/-- One flip mark with radius `> √r` near `x`. An event of the flips alone. -/
def flipBad (I : ReplayCore P H) (x : Torus3D H.L) (r : ℕ) : Finset ((Torus3D H.L × Fin (H.m - 1)) → Bool) :=
  Near (torusGeo H.L) (markF I) ((tyF H).filter fun a => Nat.sqrt r < markR I a) x (r + 4)

/-- One numerical mark with radius `> √r` near `x`, or a chain of small marks. -/
def numBad (I : ReplayCore P H) (x : Torus3D H.L) (r : ℕ) : Finset (FullOmega H.L H.m I.PrivCoord I.PrivVal) :=
  DP (torusGeo H.L) (markE I) (markR I) (tyA H) (tyN H) x r

/-- **Bounds for the components of the common mask.** -/
structure CompBounds (I : ReplayCore P H) (b : ℕ) (C c η : ℝ) : Prop where
  supp : ∀ a x, ResetGeom.dependsOnlyOn (coB (torusGeo H.L) (coSite I) x (markR I a)) (markE I a x)
  reach : ∀ r : ℕ, 1 ≤ r → ∀ x, (fullP I).eventProb (reachEv I x r) ≤ 1 / (r : ℝ) ^ (2 * b + 3)
  split : ∀ r x, reachEv I x r ⊆ liftFlipEvent (flipBad I x r) ∪ numBad I x r
  flip : ∀ r : ℕ, 1 ≤ r → ∀ x, (StageState.flipProductSpace H.L P.q P.hq0 P.hq_lt1 H.m).eventProb (flipBad I x r) ≤ 1 / (r : ℝ) ^ b
  num : ∀ r : ℕ, 1 ≤ r → ∀ x, (fullP I).eventProb (numBad I x r) ≤ C * Real.exp (-(c * (r : ℝ) ^ η))

lemma tyA_stage {a : Fin 3 × ℕ} (h : a ∈ tyA H) : 1 ≤ a.2 ∧ a.2 ≤ H.m ∧ (a.1 ≠ 0 → a.2 ≤ H.J_clear) := by
  have hJ := H.hJ_le
  simp only [tyA, tyF, tyN, mem_union, mem_product, mem_singleton, mem_Icc] at h
  rcases h with (h | h) | h
  · exact ⟨h.2.1, h.2.2, fun h0 => absurd h.1 h0⟩
  · exact ⟨h.2.1, h.2.2.trans hJ, fun _ => h.2.2⟩
  · exact ⟨h.2.1, h.2.2.trans hJ, fun _ => h.2.2⟩

/-- **From the marks to the components.** The hypotheses are the supports, the probabilities of the single marks and the two
sums of `mark_moment`. -/
theorem compBounds_of_marks (I : ReplayCore P H) {Cp cn ξ : ℝ} (hCp : 0 ≤ Cp) (hcn : 0 < cn) (hξ : 0 < ξ)
    (hsupp : ∀ a x, ResetGeom.dependsOnlyOn (coB (torusGeo H.L) (coSite I) x (markR I a)) (markE I a x))
    (hprob : ∀ a ∈ tyA H, ∀ x, (fullP I).eventProb (markE I a x) ≤ markP H Cp cn ξ a)
    {b : ℕ} (hb : 4 ≤ b) {ε : ℝ} (hε : 18522 * 1210 ^ (2 * b + 3) * ε ≤ 1)
    (hmom : ∑ a ∈ tyA H, markP H Cp cn ξ a * (markR I a : ℝ) ^ (2 * b + 3 + 3) ≤ ε)
    (hexp : ∑ a ∈ tyN H, markP H Cp cn ξ a * Real.exp (cn / 2 / 4 ^ (ξ / 12) * (markR I a : ℝ) ^ (ξ / 12)) ≤ 1)
    {C c η : ℝ} (h1 : ∀ r : ℕ, 1 ≤ r → r < 14641 → 1 ≤ C * Real.exp (-(c * (r : ℝ) ^ η)))
    (h2 : ∀ r : ℕ, 14641 ≤ r → 1331 * (r : ℝ) ^ 3 * (1 * Real.exp (-(cn / 2 / 4 ^ (ξ / 12) * (Nat.sqrt r : ℝ) ^ (ξ / 12)))) +
        Real.exp (-2 ^ Nat.log 10 (r / Nat.sqrt r)) ≤ C * Real.exp (-(c * (r : ℝ) ^ η))) :
    CompBounds I b C c η := by
  have hp0 : ∀ a, 0 ≤ markP H Cp cn ξ a := fun a => markP_nonneg hCp a
  have hρ : ∀ a ∈ tyA H, 1 ≤ markR I a := fun a _ => by
    unfold markR
    have := H.clock_pos a.2
    split_ifs
    · refine Nat.one_le_iff_ne_zero.2 (Nat.ceil_pos.2 ?_).ne'
      have := I.sw.hCu_ge1; positivity
    · have : 0 < witnessRadius P H a.2 := Nat.ceil_pos.2 (Real.exp_pos _)
      omega
  have hbp : ∀ r x, BP (torusGeo H.L) (markE I) (markR I) (tyF H) x r = liftFlipEvent (flipBad I x r) := by
    intro r x
    ext ω
    simp only [BP, Near, flipBad, liftFlipEvent, mem_biUnion, mem_filter, mem_univ, true_and]
    refine exists_congr fun v => and_congr_right fun _ => exists_congr fun a => and_congr_right fun ha => ?_
    rw [markE, ite_eq_right (ne2_of_tyF ha.1)]
    simp [liftFlipEvent]
  refine ⟨hsupp, fun r hr x => ?_, fun r x => ?_, fun r hr x => ?_, fun r hr x => ?_⟩
  · exact perc_poly (fullP I) hp0 hρ (fun a _ => hsupp a) hprob (by omega) hε hmom r hr x
  · rw [← hbp]
    intro ω hω
    exact mem_union.2 (re_sub_BP_DP' (G := torusGeo H.L) (M := markE I) (markR I) (A := tyA H) (F := tyF H) (N := tyN H)
      (fun j => mem_union) x r ω hω)
  · have h := BP_prob (G := torusGeo H.L) (fullP I) hp0 (subset_union_left (s₁ := tyF H) (s₂ := tyN H)) hprob hε hmom r hr x
    rw [hbp, fullProductSpace_liftFlip_eventProb] at h
    exact h
  · rcases Nat.lt_or_ge r 14641 with hr2 | hr2
    · exact (ep_le_one (fullP I) _).trans (h1 r hr hr2)
    · refine le_trans ?_ (h2 r hr2)
      exact DP_prob_raw (G := torusGeo H.L) (fullP I) hp0 subset_union_right hρ (fun a _ => hsupp a) hprob (by omega) hε hmom
        (by positivity) (by positivity) hexp r hr2 x

/-- Power of the clock used for single failures. -/
def failPow : ℝ := 1000000

/-- **The marks of one horizon and the single failures**, with constants `Cp`, `cn`, `ξ` which will be uniform. -/
structure Marks (I : ReplayCore P H) (Cp cn ξ : ℝ) : Prop where
  supp : ∀ a x, ResetGeom.dependsOnlyOn (coB (torusGeo H.L) (coSite I) x (markR I a)) (markE I a x)
  prob : ∀ a ∈ tyA H, ∀ x, (fullP I).eventProb (markE I a x) ≤ markP H Cp cn ξ a
  pend : ∀ j ≤ H.J_clear, ∀ x, (fullP I).eventProb (I.cm.stagePendingEv j x) ≤ (H.clock j) ^ failPow
  ord : ∀ (s : Fin H.m) (y : Torus3D H.L), (fullP I).eventProb (I.sw.ordNumFail s y) ≤ (H.clock (s.val + 1)) ^ failPow
  heat : ∀ (s : Fin H.m) (y : Torus3D H.L), s.val + 1 ≤ H.J_clear →
    (fullP I).eventProb (I.ht.heatNumFail s y) ≤ (H.clock (s.val + 1)) ^ failPow
  alarm : ∀ j, 1 ≤ j → (H.clock j) ^ Freedman.aPar < H.lam → ∀ y : Torus3D H.L,
    (StageState.flipProductSpace H.L P.q P.hq0 P.hq_lt1 H.m).eventProb
      (spatialCountAlarmFlipEvent H.L H.m j (Nat.ceil (I.sw.C_chi * (H.clock j) ^ (-Freedman.chiPar))) y) ≤ (H.clock j) ^ failPow

/-- **The marks of the uniform family**, with constants uniform in `σ`, the horizon and the volume. -/
theorem exists_marks {a b : ℝ} (ha : -6 < a) (hab : a ≤ b) (hb : b < 6)
    (F : RepairedUniformFamilyCanon a b ha hab hb) :
    ∃ t₀ Cp cn ξ : ℝ, 0 < t₀ ∧ 0 ≤ Cp ∧ 0 < cn ∧ 0 < ξ ∧
      ∀ (σ : ℝ) (hσ0 : 0 < σ) (hσ_lt : σ < min F.σ_exec (stage0SigmaThresh a b))
        (H : HorizonConfig (mkMultiscaleScaleParams ha hab hb F.q F.hq_lo F.hq_lt1 F.Nc F.hNc σ hσ0
          (lt_of_lt_of_le hσ_lt (min_le_right _ _))))
        (ht0 : H.clock 0 ≤ stage0TimeThresh (bandDelta (bandU a b) (bandV a b))),
        H.clock 0 ≤ t₀ →
        Marks (coreOfRun (F.inputs σ hσ0 hσ_lt H ht0) (F.geometry σ hσ0 hσ_lt H ht0)) Cp cn ξ ∧
        ∀ (ω : FullOmega H.L H.m (F.inputs σ hσ0 hσ_lt H ht0).PrivCoord (F.inputs σ hσ0 hσ_lt H ht0).PrivVal) (j : ℕ)
          (i : Torus3D H.L), 1 ≤ j → j ≤ H.m →
          InstallMark _ H (mkMultiscaleStartData ha hab hb F.q F.hq_lo F.hq_lt1 F.Nc F.hNc σ hσ0
            (lt_of_lt_of_le hσ_lt (min_le_right _ _)) H ht0) (F.inputs σ hσ0 hσ_lt H ht0)
            (F.geometry σ hσ0 hσ_lt H ht0).C_clr_rad j i ω →
          Tmask (coreOfRun (F.inputs σ hσ0 hσ_lt H ht0) (F.geometry σ hσ0 hσ_lt H ht0)) ω i := by
  have hq0 : 0 < F.q := by linarith [F.hq_lo]
  obtain ⟨t_pend, c_p, htpend_pos, htpend_half, hcp_pos, hξp_pos, hpend_thm⟩ :=
    MasterRepair.pendWitness_prob_and_split_uniform hq0 F.hq_lt1 F.Nc F.hCord_nn F.hCheat_nn F.hcfail_pos
      F.hγfail_pos F.hCchi_ge1 F.hCexp_ge1 F.hCguard_ge1
  obtain ⟨t_set, c_p', htset_pos, _, _, _, hset_thm⟩ :=
    pendWitness_geom_and_leaf_setup hq0 F.hq_lt1 F.Nc F.hCord_nn F.hCheat_nn F.hcfail_pos
      F.hγfail_pos F.hCchi_ge1 F.hCexp_ge1 F.hCguard_ge1
  set ξ_p : ℝ := min (F.γ_fail * Freedman.alphaPar) ((1 / 10 : ℝ) * Freedman.nuPar) with hξ_p
  obtain ⟨t_sp, htsp_pos, _, hsp_thm⟩ := spatialCountAlarm_prob_le_exp_neg_P hq0 F.hq_lt1 F.hCchi_ge1
  let C_cubic : ℝ := (1 + 1 / |Real.log F.q|) * ((F.C_heat_cut + 37) + ((F.Nc : ℝ) + 2) * (F.C_ord_cut + 37))
  let t_dag : ℝ := Real.exp (-(C_cubic / ((F.c_fail / 2) * (min 1 (F.γ_fail / 4)) ^ 4)))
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
  -- components
  let Cp : ℝ := (5 * F.C_u) ^ 3 * (2 * F.q * (1 - F.q))⁻¹
  have hCp : 0 ≤ Cp := by
    have := sub_pos.mpr F.hq_lt1; have := F.hCu_ge1; dsimp only [Cp]; positivity
  obtain ⟨t_ord, htord_pos, _, hord_bd⟩ :=
    exp_neg_rpow_le_exp_neg_mul_log (c_e := F.c_fail / 2) (γ := F.γ_fail) (P_exp := failPow)
      (by linarith [F.hcfail_pos]) F.hγfail_pos (by norm_num [failPow])
  let t_all : ℝ := min t_pend <| min t_set <| min t_sp <| min t_dag <| min t_clr2 <| min t_clr3 <| min t_clr4 t_ord
  have htall : 0 < t_all :=
    lt_min htpend_pos <| lt_min htset_pos <| lt_min htsp_pos <| lt_min (Real.exp_pos _) <| lt_min htclr2_pos <|
      lt_min htclr3_pos <| lt_min htclr4_pos htord_pos
  refine ⟨t_all, Cp, c_clr_n, ξ_p, htall, hCp, hcclrn_pos, hξp_pos, fun σ hσ_pos hσ_F H ht0_st0 ht0 => ?_⟩
  have r1 := ht0.trans (min_le_right _ _)
  have r2 := r1.trans (min_le_right _ _)
  have r3 := r2.trans (min_le_right _ _)
  have r4 := r3.trans (min_le_right _ _)
  have r5 := r4.trans (min_le_right _ _)
  have r6 := r5.trans (min_le_right _ _)
  have ht_pend : H.clock 0 ≤ t_pend := ht0.trans (min_le_left _ _)
  have ht_set : H.clock 0 ≤ t_set := r1.trans (min_le_left _ _)
  have ht_sp : H.clock 0 ≤ t_sp := r2.trans (min_le_left _ _)
  have ht_dag : H.clock 0 ≤ t_dag := r3.trans (min_le_left _ _)
  have ht_clr2 : H.clock 0 ≤ t_clr2 := r4.trans (min_le_left _ _)
  have ht_clr3 : H.clock 0 ≤ t_clr3 := r5.trans (min_le_left _ _)
  have ht_clr4 : H.clock 0 ≤ t_clr4 := r6.trans (min_le_left _ _)
  have ht_ord : H.clock 0 ≤ t_ord := r6.trans (min_le_right _ _)
  let P : ScaleParams := mkMultiscaleScaleParams ha hab hb F.q F.hq_lo F.hq_lt1 F.Nc F.hNc σ hσ_pos
    (lt_of_lt_of_le hσ_F (min_le_right _ _))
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
      I.cm.C_exp ≤ F.C_exp ∧ I.cm.C_guard ≤ F.C_guard ∧ I.cm.C_clr_rad ≤ F.C_clr_rad :=
    ⟨hIc0.1, hIc0.2.1, hIc0.2.2.1, hIc0.2.2.2.1, hIc0.2.2.2.2.1, hIc0.2.2.2.2.2.1,
      hIc0.2.2.2.2.2.2.1, hIc0.2.2.2.2.2.2.2, hGc.1, hGc.2.1, hGc.2.2.1⟩
  obtain ⟨i1, i2, i3, i4, i5, i6, i7, i8, i9, i10, i11⟩ := hIc
  obtain ⟨hpend_sub, hpend_prob, _, hpend_fl_prob, hpend_num_prob⟩ :=
    hpend_thm P H I rfl rfl ht_pend i1 i2 i3 i4 i5 i6 i7 i9 i10
  obtain ⟨hchi_small, h11_small, hr_rad, _⟩ := hset_thm P H I rfl rfl ht_set i1 i2 i3 i4 i5 i6 i7 i9 i10
  obtain ⟨hclr_flip_prob, hclr_num_prob⟩ :=
    clearing_mark_prob_bounds P H I F.hCord_nn F.hCheat_nn F.hcfail_pos F.hγfail_pos
      F.hCchi_ge1 F.hCclr_ge1 hcp_pos i1 i2 i3 i4 i5 i6 i7 i11
      (fun hj1 hlate y => hsp_thm P H rfl ht_sp hj1 hlate y)
      ht_dag
      (fun r => hclr3_bd (H.clock r) (H.clock_pos r) ((clock_le_clock0 P H r).trans ht_clr3))
      (fun r => hclr4_bd (H.clock r) (H.clock_pos r) ((clock_le_clock0 P H r).trans ht_clr4))
      hpend_fl_prob hpend_num_prob
  have hclr : ∀ j : ℕ, I.cm.C_clr_rad * (H.clock j) ^ (-4 : ℝ) ≤ (witnessRadius P H j : ℝ) := fun j => by
    have htj := H.clock_pos j
    have h1 := hclr2_bd (H.clock j) htj ((clock_le_clock0 P H j).trans ht_clr2)
    have h2 : (H.clock j) ^ (-Freedman.K0Par) ≤ (witnessRadius P H j : ℝ) := by
      unfold witnessRadius; rw [← exp_mul_zClock P H j Freedman.K0Par]; exact Nat.le_ceil _
    refine ((mul_le_mul_of_nonneg_right i11 (by positivity)).trans ?_).trans h2
    have h3 : 0 < (H.clock j) ^ (-4 - Freedman.K0Par) := by positivity
    have h4 := mul_le_mul_of_nonneg_right h1 h3.le
    rw [mul_assoc, ← Real.rpow_add htj, ← Real.rpow_add htj] at h4
    rwa [show Freedman.K0Par + (-4 - Freedman.K0Par) = -4 by ring, show 4 + (-4 - Freedman.K0Par) = -Freedman.K0Par by ring] at h4
  have hprob : ∀ a ∈ tyA H, ∀ x, (fullP I).eventProb (markE I a x) ≤ markP H Cp c_clr_n ξ_p a := by
    rintro ⟨i, j⟩ ha x
    obtain ⟨hj1, _, hjJ⟩ := tyA_stage ha
    simp only at hj1 hjJ
    have htj := H.clock_pos j
    have hIco : i ≠ 0 → j ∈ Ico 1 (H.J_clear + 1) := fun h => mem_Ico.2 ⟨hj1, Nat.lt_succ_of_le (hjJ h)⟩
    by_cases h2 : i = 2
    · subst h2
      have h := hclr_num_prob j (hIco (by decide)) x
      have e1 : markE I (2, j) x = MasterRepair.clearMarkNum P H I j x := by simp [markE]
      have e2 : markP H Cp c_clr_n ξ_p (2, j) = Real.exp (-(c_clr_n * (H.clock j) ^ (-ξ_p))) := by simp [markP]
      rw [neg_mul] at h
      rw [e1, e2]; exact h
    · have e : (fullP I).eventProb (markE I (i, j) x) =
          (StageState.flipProductSpace H.L P.q P.hq0 P.hq_lt1 H.m).eventProb (markF I (i, j) x) := by
        rw [markE, ite_eq_right (show (i, j).1 ≠ 2 from h2)]
        exact fullProductSpace_liftFlip_eventProb _ _ _ _ _ _ _
      rw [e]
      by_cases h0 : i = 0
      · subst h0
        have e2 : markP H Cp c_clr_n ξ_p (0, j) = Cp * (H.clock j) ^ (1 - 2 * Freedman.aPar - 3 * Freedman.uPar) := by simp [markP]
        rw [e2]
        by_cases hlate : (H.clock j) ^ Freedman.aPar < H.lam
        · have e3 : markF I (0, j) x = ordInstallFlipEvent H.L H.m j (Nat.ceil (I.sw.C_u * (H.clock j) ^ (-Freedman.uPar))) x := by
            simp [markF, hlate]
          rw [e3]
          refine (ordInstallFlipEvent_prob_le P H I.sw.hCu_ge1 hj1 hlate x).trans
            (mul_le_mul_of_nonneg_right ?_ (by positivity))
          have := sub_pos.mpr F.hq_lt1
          have hu := I.sw.hCu_ge1
          exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (by linarith) 3)
            (show 0 ≤ (2 * F.q * (1 - F.q))⁻¹ by positivity)
        · have e3 : markF I (0, j) x = ∅ := by simp [markF, hlate]
          rw [e3]
          simp only [Replay.FiniteProductSpace.eventProb, sum_empty]; positivity
      · have h1 : i = 1 := by omega
        subst h1
        have := hclr_flip_prob j (hIco (by decide)) x
        have e2 : markP H Cp c_clr_n ξ_p (1, j) = (H.clock j) ^ (Freedman.AtailPar / 2) := by simp [markP]
        have e3 : markF I (1, j) x = MasterRepair.clearMarkFlipRaw P H I j x := by simp [markF]
        rw [e2, e3, ← exp_neg_mul_zClock P H j (Freedman.AtailPar / 2)]
        refine this.trans (le_of_eq ?_)
        congr 1; ring
  have hz : ∀ j, 0 ≤ H.zClock j := zClock_nonneg P H
  have hAt : failPow ≤ Freedman.AtailPar := by
    unfold failPow Freedman.AtailPar Freedman.alphaPar Freedman.nuPar Freedman.K0Par; norm_num
  have hPR : failPow ≤ Freedman.PPar := by
    unfold failPow Freedman.PPar Freedman.AtailPar Freedman.alphaPar Freedman.nuPar Freedman.K0Par; norm_num
  have hpow : ∀ (B : ℝ), failPow ≤ B → ∀ j, Real.exp (-(B * H.zClock j)) ≤ (H.clock j) ^ failPow := fun B hB j => by
    rw [← exp_neg_mul_zClock P H j failPow]
    exact Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right hB (hz j)))
  have hfail : ∀ j, Real.exp (-(F.c_fail / 2) * (H.clock j) ^ (-F.γ_fail)) ≤ (H.clock j) ^ failPow := fun j => by
    refine (hord_bd (H.clock j) (H.clock_pos j) ((clock_le_clock0 P H j).trans ht_ord)).trans (le_of_eq ?_)
    rw [← exp_neg_mul_zClock P H j failPow]; rfl
  have hstep : ∀ {c g : ℝ}, F.c_fail ≤ c → F.γ_fail ≤ g → ∀ j, Real.exp (-c * (H.clock j) ^ (-g)) ≤
      Real.exp (-F.c_fail * (H.clock j) ^ (-F.γ_fail)) := fun {c g} hc hg j => by
    refine Real.exp_le_exp.2 ?_
    have hts := H.clock_pos j
    have h1 := Real.rpow_le_rpow_of_exponent_ge hts (H.clock_le_one j) (neg_le_neg hg)
    have h2 := mul_le_mul hc h1 (Real.rpow_nonneg hts.le _) (F.hcfail_pos.le.trans hc)
    linarith only [h2]
  refine ⟨⟨markE_supp I hchi_small h11_small hr_rad hclr, hprob, fun j hj x => ?_, fun s y => ?_, fun s y hs => ?_,
    fun j hj1 hlate y => ?_⟩, fun ω j i hj1 hjm hmark => ?_⟩
  · exact (((fullP I).eventProb_mono (hpend_sub j hj x)).trans (hpend_prob j hj x)).trans (hpow _ hAt j)
  · refine le_trans ?_ (hfail (s.val + 1))
    obtain ⟨α, _, A, C, Fail, hcnt, hf, hcov⟩ := I.sw.ordNumFail_cyl s y
    exact stageReplayDAG_simultaneous_numFail_bound P H (fullP I) I.sw.dagBound
      (C_o := F.C_ord_cut) (C_h := F.C_heat_cut) (c_fail := F.c_fail) (γ_fail := F.γ_fail) (j := s.val + 1)
      I.sw.hdagBound_pos F.hCord_nn F.hCheat_nn F.hcfail_pos F.hγfail_pos
      (fun v hv => (I.sw.hdagBound_ord v hv).trans
        (mul_le_mul_of_nonneg_right i1 (by linarith [zClock_nonneg P H v.stageIdx])))
      (fun v hv => (I.ht.hdagBound_heat v hv).trans (mul_le_mul_of_nonneg_right i2 (sq_nonneg _)))
      I.sw.dagCuts I.ht.hdag_step (.prelimReset s y) le_rfl A C Fail (I.sw.ordNumFail s y)
      hcnt (fun a ha => (hf a ha).trans (mul_le_mul_of_nonneg_right (hstep i3 i4 _) ((fullP I).eventProb_nonneg _)))
      hcov ((clock_le_clock0 P H (s.val + 1)).trans ht_dag)
  · refine le_trans ?_ (hfail (s.val + 1))
    obtain ⟨α, _, A, C, Fail, hcnt, hf, hcov⟩ := I.ht.heatNumFail_cyl s y hs
    exact stageReplayDAG_simultaneous_numFail_bound P H (fullP I) I.sw.dagBound
      (C_o := F.C_ord_cut) (C_h := F.C_heat_cut) (c_fail := F.c_fail) (γ_fail := F.γ_fail) (j := s.val + 1)
      I.sw.hdagBound_pos F.hCord_nn F.hCheat_nn F.hcfail_pos F.hγfail_pos
      (fun v hv => (I.sw.hdagBound_ord v hv).trans
        (mul_le_mul_of_nonneg_right i1 (by linarith [zClock_nonneg P H v.stageIdx])))
      (fun v hv => (I.ht.hdagBound_heat v hv).trans (mul_le_mul_of_nonneg_right i2 (sq_nonneg _)))
      I.sw.dagCuts I.ht.hdag_step (.clearingAnchor s y) le_rfl A C Fail (I.ht.heatNumFail s y)
      hcnt (fun a ha => (hf a ha).trans (mul_le_mul_of_nonneg_right (hstep i5 i6 _) ((fullP I).eventProb_nonneg _)))
      hcov ((clock_le_clock0 P H (s.val + 1)).trans ht_dag)
  · have hmono : spatialCountAlarmFlipEvent H.L H.m j (Nat.ceil (I.sw.C_chi * (H.clock j) ^ (-Freedman.chiPar))) y ⊆
        spatialCountAlarmFlipEvent H.L H.m j (Nat.ceil (F.C_chi * (H.clock j) ^ (-Freedman.chiPar))) y := fun f hf => by
      simp only [spatialCountAlarmFlipEvent, mem_filter, mem_univ, true_and] at hf ⊢
      refine hf.trans (card_le_card (filter_subset_filter _ fun u hu => ?_))
      refine mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hu).2.trans ?_⟩
      exact Nat.ceil_mono (mul_le_mul_of_nonneg_right i7 (Real.rpow_nonneg (H.clock_pos j).le _))
    exact (((StageState.flipProductSpace H.L P.q P.hq0 P.hq_lt1 H.m).eventProb_mono hmono).trans
      (hsp_thm P H rfl ht_sp hj1 hlate y)).trans (hpow _ hPR j)
  have hty : ∀ k : Fin 3, (k ≠ 0 → j ≤ H.J_clear) → (k, j) ∈ tyA H := by
    intro k hk
    simp only [tyA, tyF, tyN, mem_union, mem_product, mem_singleton, mem_Icc]
    have : k = 0 ∨ k = 1 ∨ k = 2 := by omega
    rcases this with h | h | h
    · exact Or.inl (Or.inl ⟨h, hj1, hjm⟩)
    · exact Or.inl (Or.inr ⟨h, hj1, hk (by rw [h]; decide)⟩)
    · exact Or.inr ⟨h, hj1, hk (by rw [h]; decide)⟩
  have hflip : ∀ (k : Fin 3), k ≠ 2 → (k ≠ 0 → j ≤ H.J_clear) → fullOmegaFlips ω ∈ markF I (k, j) i → Tmask I ω i := by
    intro k hk2 hk h
    refine ⟨(k, j), hty k hk, ?_⟩
    rw [markE, ite_eq_right (show (k, j).1 ≠ 2 from hk2)]
    exact mem_filter.2 ⟨mem_univ _, h⟩
  rcases hmark with ⟨hlate, hfl⟩ | ⟨hjJ, y, hvy, hcase⟩
  · refine hflip 0 (by decide) (fun h => absurd rfl h) ?_
    simp only [markF, ite_true]
    rw [ite_eq_left hlate]; exact hfl
  · have hsite : y ∈ univ.filter fun y : Torus3D H.L =>
        (ResetGeom.torusL1Dist H.L i y : ℝ) ≤ I.cm.C_clr_rad * (H.clock j) ^ (-4 : ℝ) := mem_filter.2 ⟨mem_univ _, hvy⟩
    have hsplit : fullOmegaFlips ω ∈ MasterRepair.clearMarkFlipRaw P H I j i ∨ ω ∈ MasterRepair.clearMarkNum P H I j i := by
      rcases hcase with hpend | ⟨s, hsj, hord | hheat | ⟨hlate, hsp⟩⟩
      · have hp : ω ∈ I.cm.stagePendingEv (j - 1) y := G.runPending_sub (j - 1) (by omega) y hpend
        by_cases hj0 : j - 1 = 0
        · rw [hj0, I.cm.stagePendingEv_zero] at hp
          exact (notMem_empty ω hp).elim
        · have hpw := hpend_sub (j - 1) (by omega) y hp
          rw [MasterRepair.pendWitness_eq_flip_union_num P H I (Nat.pos_of_ne_zero hj0) y] at hpw
          rcases mem_union.mp hpw with hf | hnum
          · exact Or.inl (mem_biUnion.mpr ⟨y, hsite, mem_union_left _ (mem_filter.mp hf).2⟩)
          · exact Or.inr (mem_biUnion.mpr ⟨y, hsite, mem_union_left _ hnum⟩)
      · exact Or.inr (mem_biUnion.mpr ⟨y, hsite, mem_union_right _ (mem_biUnion.mpr
          ⟨s, mem_filter.mpr ⟨mem_univ _, hsj⟩, mem_union_left _ hord⟩)⟩)
      · exact Or.inr (mem_biUnion.mpr ⟨y, hsite, mem_union_right _ (mem_biUnion.mpr
          ⟨s, mem_filter.mpr ⟨mem_univ _, hsj⟩, mem_union_right _ hheat⟩)⟩)
      · exact Or.inl (mem_biUnion.mpr ⟨y, hsite, mem_union_right _ (by rw [ite_eq_left hlate]; exact hsp)⟩)
    rcases hsplit with h | h
    · exact hflip 1 (by decide) (fun _ => hjJ) (by simpa [markF] using h)
    · refine ⟨(2, j), hty 2 (fun _ => hjJ), ?_⟩
      rw [markE, ite_eq_left rfl]; exact h

/-- **Components of the common mask, with constants uniform in `σ`, the horizon and the volume.** -/
theorem exists_compBounds {a b : ℝ} (ha : -6 < a) (hab : a ≤ b) (hb : b < 6)
    (F : RepairedUniformFamilyCanon a b ha hab hb) {n : ℕ} (hn : 4 ≤ n) (hn' : n ≤ 10 ^ 6) :
    ∃ t₀ C c η : ℝ, 0 < t₀ ∧ 0 < C ∧ 0 < c ∧ 0 < η ∧
      ∀ (σ : ℝ) (hσ0 : 0 < σ) (hσ_lt : σ < min F.σ_exec (stage0SigmaThresh a b))
        (H : HorizonConfig (mkMultiscaleScaleParams ha hab hb F.q F.hq_lo F.hq_lt1 F.Nc F.hNc σ hσ0
          (lt_of_lt_of_le hσ_lt (min_le_right _ _))))
        (ht0 : H.clock 0 ≤ stage0TimeThresh (bandDelta (bandU a b) (bandV a b))),
        H.clock 0 ≤ t₀ →
        CompBounds (coreOfRun (F.inputs σ hσ0 hσ_lt H ht0) (F.geometry σ hσ0 hσ_lt H ht0)) n C c η ∧
        ∀ (ω : FullOmega H.L H.m (F.inputs σ hσ0 hσ_lt H ht0).PrivCoord (F.inputs σ hσ0 hσ_lt H ht0).PrivVal) (j : ℕ)
          (i : Torus3D H.L), 1 ≤ j → j ≤ H.m →
          InstallMark _ H (mkMultiscaleStartData ha hab hb F.q F.hq_lo F.hq_lt1 F.Nc F.hNc σ hσ0
            (lt_of_lt_of_le hσ_lt (min_le_right _ _)) H ht0) (F.inputs σ hσ0 hσ_lt H ht0) (F.geometry σ hσ0 hσ_lt H ht0).C_clr_rad j i ω →
          Tmask (coreOfRun (F.inputs σ hσ0 hσ_lt H ht0) (F.geometry σ hσ0 hσ_lt H ht0)) ω i := by
  have hq0 : 0 < F.q := by linarith [F.hq_lo]
  obtain ⟨t_mk, Cp, cn, ξ, htmk, hCp, hcn, hξ, hmk⟩ := exists_marks ha hab hb F
  set ε : ℝ := min 1 (1 / (18522 * 1210 ^ (2 * n + 3))) with hε
  have hε0 : 0 < ε := lt_min one_pos (by positivity)
  have hε1 : 18522 * 1210 ^ (2 * n + 3) * ε ≤ 1 := by
    have h := min_le_right (1 : ℝ) (1 / (18522 * 1210 ^ (2 * n + 3)))
    have h0 : (0 : ℝ) < 18522 * 1210 ^ (2 * n + 3) := by positivity
    calc _ ≤ 18522 * 1210 ^ (2 * n + 3) * (1 / (18522 * 1210 ^ (2 * n + 3))) := mul_le_mul_of_nonneg_left h h0.le
      _ = 1 := mul_one_div_cancel h0.ne'
  obtain ⟨t_mom, htmom_pos, _, hmom⟩ := mark_moment hq0 F.hq_lt1 F.hCu_ge1 hCp hcn hξ (K := 2 * n + 3 + 3)
    (by have : (n : ℝ) ≤ 10 ^ 6 := by exact_mod_cast hn'
        push_cast; linarith) hε0
  obtain ⟨C, c, η, hC, hc, hη, hnum1, hnum2⟩ := dp_num (c₁ := cn / 2 / 4 ^ (ξ / 12)) (η := ξ / 12) (C₁ := 1)
    (by positivity) (by positivity) zero_le_one
  refine ⟨min t_mk t_mom, C, c, η, lt_min htmk htmom_pos, hC, hc, hη, fun σ hσ_pos hσ_F H ht0_st0 ht0 => ?_⟩
  obtain ⟨hM, hcover⟩ := hmk σ hσ_pos hσ_F H ht0_st0 (ht0.trans (min_le_left _ _))
  have i8 := (F.hconsts σ hσ_pos hσ_F H ht0_st0).2.2.2.2.2.2.2
  obtain ⟨m1, m2⟩ := hmom _ H (coreOfRun (F.inputs σ hσ_pos hσ_F H ht0_st0) (F.geometry σ hσ_pos hσ_F H ht0_st0)) rfl
    (ht0.trans (min_le_right _ _)) i8
  exact ⟨compBounds_of_marks _ hCp hcn hξ hM.supp hM.prob hn hε1 m1 (m2.trans (min_le_left _ _)) hnum1 hnum2, hcover⟩

/-- **The mask covers every terminal site**, at every stage and every energy off the cuts. -/
theorem run_terminal_sub {S0 : Stage0StartData P H} {I : GapC.RepairedStageReplayInputs P H}
    {g gL R4 : ℕ → ℝ} {Rc : ℕ → ℕ} {C_clr_rad : ℝ}
    (hP1 : GapC.RunSweepBirthProvenance P H S0 I g gL Rc) (hT1 : GapC.RunSweepInstallProvenance P H S0 I)
    (hT2 : GapC.RunCommitInstallSpecSmall P H S0 I R4 Rc)
    (hN5 : ∀ j, 1 ≤ j → j ≤ H.J_clear → R4 j + g j ≤ C_clr_rad * (H.clock j) ^ (-4 : ℝ))
    {T : FullOmega H.L H.m I.PrivCoord I.PrivVal → Torus3D H.L → Prop}
    (hT : ∀ ω j i, 1 ≤ j → j ≤ H.m → InstallMark P H S0 I C_clr_rad j i ω → T ω i)
    (ω : FullOmega H.L H.m I.PrivCoord I.PrivVal) {k : ℕ} (hk : k ≤ H.m) {E : ℝ} (hE : E ∈ Set.Ioo P.u P.v)
    (hnc : E ∉ ((GapC.repairedRun P H S0 I ω k hk).cuts : Set ℝ)) {v : Torus3D H.L}
    (hv : v ∈ ((GapC.repairedRun P H S0 I ω k hk).state E).terminalSet) : T ω v := by
  obtain ⟨j, j1, j2, j3⟩ := Dens.terminal_late hP1 hT1 hT2 hN5 ω (Nat.zero_le k) hk hE hnc hv
    (by rw [GapC.run_zero_terminal_empty]; exact notMem_empty v)
  exact hT ω j v (by omega) (j2.trans hk) j3

end

end Anderson3D.Msd
