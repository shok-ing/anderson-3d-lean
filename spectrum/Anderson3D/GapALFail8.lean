import Anderson3D.GapAUniform

/-!
# Part A, uniform thresholds: the single-tile bound with its factor

`tile_numFail_prob8_of_fld`: the bound of `tile_numFail_prob_of_fld` in the form `8 exp(-x)`. The
proofs are those of `GapACondTrial` and `GapAUniform` without the last step. It is used to add the
tail of the second Laplacian record (`GapALTrial`) and keep the final form `exp(-x/2)`.
-/

namespace Anderson3D.OrdinaryTile.GapACond

open scoped BigOperators ENNReal NNReal Matrix ComplexOrder Matrix.Norms.L2Operator
open Filter MeasureTheory Set Topology
open Anderson3D
open Anderson3D.StageState
open Anderson3D.GapA
open Anderson3D.GapAUniform
open AndersonTools

noncomputable section

/-- `single_tile_numerical_fail_prob_of_channel_bounds` before the factor `8` is absorbed. -/
theorem single_tile_fail_prob8_of_channel_bounds
    {C_tile A_pass w d_col C_mW C_vW C_bW C_mU C_vU C_bU C_mH C_vH C_bH
      C_S0 C_wS C_errS C_vS C_bS C_mP C_vP C_bP C_mJ C_vJ C_bJ C_mL C_vL C_bL : ℝ}
    (hCt : 1 ≤ C_tile) (hA : 0 < A_pass) (hw0 : 0 < w)
    (hd0 : 0 < d_col) (hd_ub : d_col < 1 / (10 : ℝ) ^ 27)
    (hPos : 0 < C_mW ∧ 0 < C_vW ∧ 0 < C_bW ∧
      0 < C_mU ∧ 0 < C_vU ∧ 0 < C_bU ∧
      0 < C_mH ∧ 0 < C_vH ∧ 0 < C_bH ∧
      1 ≤ C_S0 ∧ 0 < C_wS ∧ 0 < C_errS ∧ 0 < C_vS ∧ 0 < C_bS ∧
      0 < C_mP ∧ 0 < C_vP ∧ 0 < C_bP ∧
      0 < C_mJ ∧ 0 < C_vJ ∧ 0 < C_bJ ∧
      0 < C_mL ∧ 0 < C_vL ∧ 0 < C_bL)
    (hGron : C_wS * (22 + Real.log C_tile) * w < d_col / 4) :
    ∃ t_star : ℝ, 0 < t_star ∧ t_star ≤ 1 / 2 ∧
      ∀ [FeedFam] {P : ScaleParams} {H : HorizonConfig P} {s l : ℕ}
        (T : TileConfig P H s l) (st0 : GlobalStageState H.L)
        (initSign : Torus3D H.L → Bool)
        (hCh : TileChannelStepBounds P H T st0 initSign A_pass),
        T.C_tile = C_tile → P.w = w → P.d_col = d_col → 1 ≤ T.numSlots → T.t ≤ t_star →
        hCh.C_mW = C_mW → hCh.C_vW = C_vW → hCh.C_bW = C_bW →
        hCh.C_mU = C_mU → hCh.C_vU = C_vU → hCh.C_bU = C_bU →
        hCh.C_mH = C_mH → hCh.C_vH = C_vH → hCh.C_bH = C_bH →
        hCh.C_S0 = C_S0 → hCh.C_wS = C_wS → hCh.C_errS = C_errS →
        hCh.C_vS = C_vS → hCh.C_bS = C_bS →
        hCh.C_mP = C_mP → hCh.C_vP = C_vP → hCh.C_bP = C_bP →
        hCh.C_mJ = C_mJ → hCh.C_vJ = C_vJ → hCh.C_bJ = C_bJ →
        hCh.C_mL = C_mL → hCh.C_vL = C_vL → hCh.C_bL = C_bL →
        (tileP T).eventProb (tileNumFailEvent T st0 initSign A_pass) ≤
          8 * Real.exp (-(T.t ^ (-(Freedman.kPar / 10)))) := by
  rcases hPos with ⟨hCmW, hCvW, hCbW, hCmU, hCvU, hCbU, hCmH, hCvH, hCbH,
    hCS0, hCwS, hCerrS, hCvS, hCbS, hCmP, hCvP, hCbP, hCmJ, hCvJ, hCbJ, hCmL, hCvL, hCbL⟩
  obtain ⟨tW, htW, _, hTW⟩ := tile_W_tail_bound hCt hCmW hCvW hCbW
  obtain ⟨tU, htU, _, hTU⟩ := tile_U_tail_bound hCt hCmU hCvU hCbU
  obtain ⟨tH, htH, _, hTH⟩ := tile_H_tail_bound hCt hCmH hCvH hCbH
  obtain ⟨tS, htS, _, hTS⟩ := tile_S_gronwall_tail_bound hCt hCS0 hCwS hCerrS hCvS hCbS hw0 hd0 hd_ub hGron
  obtain ⟨tP, htP, _, hTP⟩ := tile_pass_tail_bound hCt hA hCmP hCvP hCbP
  obtain ⟨tJ, htJ, _, hTJ⟩ := tile_local_matrix_tail_bound hCt hCmJ hCvJ hCbJ
  obtain ⟨tL, htL, _, hTL⟩ := tile_local_matrix_tail_bound hCt hCmL hCvL hCbL
  let t_star : ℝ := min (min (min tW tU) (min tH tS)) (min (min tP tJ) (min tL (1 / 2)))
  have hts_pos : 0 < t_star :=
    lt_min (lt_min (lt_min htW htU) (lt_min htH htS))
      (lt_min (lt_min htP htJ) (lt_min htL (by norm_num)))
  have hts_half : t_star ≤ 1 / 2 :=
    le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _))
  refine ⟨t_star, hts_pos, hts_half, ?_⟩
  intro _ P H s l T st0 initSign hCh hCeq hweq hdeq hN ht_le
    emW evW ebW emU evU ebU emH evH ebH eS0 ewS eeS evS ebS emP evP ebP emJ evJ ebJ emL evL ebL
  let _ : MeasurableSpace (TileOmega P H T) := ⊤
  have htW_le : T.t ≤ tW := le_trans ht_le (le_trans (min_le_left _ _) (le_trans (min_le_left _ _) (min_le_left _ _)))
  have htU_le : T.t ≤ tU := le_trans ht_le (le_trans (min_le_left _ _) (le_trans (min_le_left _ _) (min_le_right _ _)))
  have htH_le : T.t ≤ tH := le_trans ht_le (le_trans (min_le_left _ _) (le_trans (min_le_right _ _) (min_le_left _ _)))
  have htS_le : T.t ≤ tS := le_trans ht_le (le_trans (min_le_left _ _) (le_trans (min_le_right _ _) (min_le_right _ _)))
  have htP_le : T.t ≤ tP := le_trans ht_le (le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (min_le_left _ _)))
  have htJ_le : T.t ≤ tJ := le_trans ht_le (le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (min_le_right _ _)))
  have htL_le : T.t ≤ tL := le_trans ht_le (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _)))
  have hbW := hTW T st0 initSign A_pass hCeq hN htW_le (by simpa only [emW, evW, ebW] using hCh.hW)
  have hbU := hTU T st0 initSign A_pass hCeq hN htU_le (by simpa only [emU, evU, ebU] using hCh.hU)
  have hbH := hTH T st0 initSign A_pass hCeq hN htH_le (by simpa only [emH, evH, ebH] using hCh.hH)
  have hbS := hTS T st0 initSign A_pass hCeq hweq hdeq hN htS_le (by simpa only [eS0, ewS, eeS, evS, ebS] using hCh.hS)
  have hbP := hTP T st0 initSign hCeq hN htP_le (by simpa only [emP, evP, ebP] using hCh.hPass)
  have hbJ := hTJ T st0 initSign A_pass (fun st => st.recJ) hCeq hN htJ_le rfl (by simpa only [emJ, evJ, ebJ] using hCh.hJ)
  have hbL := hTL T st0 initSign A_pass (fun st => st.recL) hCeq hN htL_le rfl (by simpa only [emL, evL, ebL] using hCh.hL)
  -- Union bound across all 7 sets (`1 + 1 + 1 + 1 + 2 + 1 + 1 = 8` copies of `exp(-t^{-(k/10)})`)
  refine tileP_eventProb_le_of_measure_le T _ (by positivity) ?_
  set e := ENNReal.ofReal (Real.exp (-(T.t ^ (-(Freedman.kPar / 10)))))
  have h2e : ENNReal.ofReal (2 * Real.exp (-(T.t ^ (-(Freedman.kPar / 10))))) = e + e := by
    rw [← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le]; congr 1; ring
  have h8e : e + e + e + e + e + e + (e + e) =
      ENNReal.ofReal (8 * Real.exp (-(T.t ^ (-(Freedman.kPar / 10))))) := by
    rw [show e + e + e + e + e + e + (e + e) = (8 : ℕ) • e by abel, nsmul_eq_mul,
      ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    congr 1
  have hle_sum : finProbMeasure (tileP T) {ω | ω ∈ tileNumFailEvent T st0 initSign A_pass} ≤
      e + e + e + e + e + e + (e + e) := by
    have hmem_sub : {ω : TileOmega P H T | ω ∈ tileNumFailEvent T st0 initSign A_pass} ⊆
        {ω | ∃ i ∈ T.Q_test, ∃ j ∈ T.Q_test, ∃ k ≤ T.numSlots,
            (1 / 4 : ℝ) * T.t ^ Freedman.sPar ≤ ‖(runTilePrefix T st0 initSign A_pass k ω).recW i j‖} ∪
        {ω | ∃ i ∈ T.Q_test, ∃ k ≤ T.numSlots,
            (1 / 4 : ℝ) * T.t ^ Freedman.sPar ≤ ‖(runTilePrefix T st0 initSign A_pass k ω).recU i‖} ∪
        {ω | ∃ i ∈ T.Q_test, ∃ k ≤ T.numSlots,
            (1 / 4 : ℝ) * T.Hscale * T.t ^ (Freedman.kPar / 4) ≤ |(runTilePrefix T st0 initSign A_pass k ω).recH i|} ∪
        {ω | ∃ i ∈ T.Q_test, ∃ k ≤ T.numSlots,
            T.t ^ (T.rExp - P.d_col / 2) ≤ (runTilePrefix T st0 initSign A_pass k ω).recS i} ∪
        {ω | ∃ k ≤ T.numSlots, (1 / 4 : ℝ) * T.t ^ (Freedman.aStarPar / 2) ≤ ‖(runTilePrefix T st0 initSign A_pass k ω).recJ‖} ∪
        {ω | ∃ k ≤ T.numSlots, (1 / 4 : ℝ) * T.t ^ (Freedman.aStarPar / 2) ≤ ‖(runTilePrefix T st0 initSign A_pass k ω).recL‖} ∪
        {ω | ∃ i ∈ T.K_0, ∃ j ∈ T.K_0, ∃ k ≤ T.numSlots,
            (3 / 8 : ℝ) * A_pass ≤ ‖(runTilePrefix T st0 initSign A_pass k ω).recPassUnw i j‖ ∨
            (3 / 8 : ℝ) * A_pass ≤ ‖(runTilePrefix T st0 initSign A_pass k ω).recPassWtd i j‖} := by
      intro ω hω
      simp only [Set.mem_ofPred_eq, tileNumFailEvent, Finset.mem_filter, Finset.mem_univ, true_and] at hω
      rcases hω with h1 | h2 | h3 | h4 | h5 | h6 | h7
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h1)))))
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h2)))))
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h3))))
      · exact Or.inl (Or.inl (Or.inl (Or.inr h4)))
      · exact Or.inl (Or.inl (Or.inr h5))
      · exact Or.inl (Or.inr h6)
      · exact Or.inr h7
    calc finProbMeasure (tileP T) {ω | ω ∈ tileNumFailEvent T st0 initSign A_pass}
        ≤ finProbMeasure (tileP T) _ := measure_mono hmem_sub
      _ ≤ _ := le_trans (measure_union_le _ _) (add_le_add
          (le_trans (measure_union_le _ _) (add_le_add
            (le_trans (measure_union_le _ _) (add_le_add
              (le_trans (measure_union_le _ _) (add_le_add
                (le_trans (measure_union_le _ _) (add_le_add
                  (le_trans (measure_union_le _ _) (add_le_add hbW hbU)) hbH)) hbS)) hbJ)) hbL))
          (by rwa [← h2e]))
  have heq_set : {ω : TileOmega P H T |
      (∃ i ∈ T.Q_test, ∃ j ∈ T.Q_test, ∃ k ≤ T.numSlots,
        (1 / 4 : ℝ) * T.t ^ Freedman.sPar ≤ ‖(runTilePrefix T st0 initSign A_pass k ω).recW i j‖) ∨
      (∃ i ∈ T.Q_test, ∃ k ≤ T.numSlots,
        (1 / 4 : ℝ) * T.t ^ Freedman.sPar ≤ ‖(runTilePrefix T st0 initSign A_pass k ω).recU i‖) ∨
      (∃ i ∈ T.Q_test, ∃ k ≤ T.numSlots,
        (1 / 4 : ℝ) * T.Hscale * T.t ^ (Freedman.kPar / 4) ≤ |(runTilePrefix T st0 initSign A_pass k ω).recH i|) ∨
      (∃ i ∈ T.Q_test, ∃ k ≤ T.numSlots,
        T.t ^ (T.rExp - P.d_col / 2) ≤ (runTilePrefix T st0 initSign A_pass k ω).recS i) ∨
      (∃ k ≤ T.numSlots, (1 / 4 : ℝ) * T.t ^ (Freedman.aStarPar / 2) ≤ ‖(runTilePrefix T st0 initSign A_pass k ω).recJ‖) ∨
      (∃ k ≤ T.numSlots, (1 / 4 : ℝ) * T.t ^ (Freedman.aStarPar / 2) ≤ ‖(runTilePrefix T st0 initSign A_pass k ω).recL‖) ∨
      (∃ i ∈ T.K_0, ∃ j ∈ T.K_0, ∃ k ≤ T.numSlots,
        (3 / 8 : ℝ) * A_pass ≤ ‖(runTilePrefix T st0 initSign A_pass k ω).recPassUnw i j‖ ∨
        (3 / 8 : ℝ) * A_pass ≤ ‖(runTilePrefix T st0 initSign A_pass k ω).recPassWtd i j‖)} =
      {ω | ω ∈ tileNumFailEvent T st0 initSign A_pass} := by
    ext ω; simp [tileNumFailEvent]
  rw [heq_set]
  exact hle_sum.trans h8e.le

/-- `tile_numFail_prob_of_fld` before the factor `8` is absorbed, so that one more exponential fits. -/
theorem tile_numFail_prob8_of_fld (P₀ : ScaleParams) (B_cap : ℕ) (hB : 100 ≤ B_cap)
    (C_pre A_pass C_tile : ℝ) (hC_pre : 1 ≤ C_pre) (hA_pass : 1 ≤ A_pass) (hC_tile : 1 ≤ C_tile)
    (hGron : scalarCwS C_pre P₀.c_r P₀.C_r P₀.c_A P₀.C_A * (22 + Real.log C_tile) * P₀.w <
      P₀.d_col / 4) :
    ∃ t_star lam_star : ℝ, 0 < t_star ∧ t_star ≤ 1 / 2 ∧ 0 < lam_star ∧
      ∀ (P : ScaleParams), fld P = fld P₀ → ∀ [FeedFam]
        {H : HorizonConfig P} {s l : ℕ} (T : TileConfig P H s l)
        (st0 : GlobalStageState H.L) (initSign : Torus3D H.L → Bool),
        T.B_cap ≤ B_cap → T.C_tile = C_tile → 1 ≤ T.numSlots →
        T.t ≤ t_star → H.lam ≤ lam_star →
        (∀ k < T.numSlots, ∀ ω : TileOmega P H T,
          (runTilePrefix T st0 initSign A_pass k ω).stopped = false →
          TilePrestateCondP P H T A_pass C_pre (runTilePrefix T st0 initSign A_pass k ω)) →
        (∀ i ∈ T.Q_test, i ∈ (initTileExecState T st0 initSign).curSt.activeSet →
          TrialUpdates.weightedDefectS (tilePhysH T (initTileExecState T st0 initSign))
            (tileDiagU T (initTileExecState T st0 initSign)) i ≤ C_pre * T.M0) →
        (tileP T).eventProb (tileNumFailEvent T st0 initSign A_pass) ≤
          8 * Real.exp (-(T.t ^ (-(Freedman.kPar / 10)))) := by
  obtain ⟨s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, hsc⟩ :=
    tile_scalar_channels_u B_cap C_pre A_pass C_tile hC_pre hA_pass hC_tile
  obtain ⟨m0, m1, m2, m3, m4, m5, m6, m7, hmx⟩ :=
    tile_matrix_channels_u B_cap hB C_pre A_pass C_tile hC_pre hA_pass hC_tile
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
    hpos_sc, _, _⟩ := hsc P₀
  obtain ⟨_, _, _, _, _, _, _, _, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
    hCmJ, hCvJ, hCbJ, hCmL, hCvL, hCbL, ht_mx, _, hlam_mx, _, _⟩ := hmx P₀
  obtain ⟨hCmW, hCvW, hCbW, hCmU, hCvU, hCbU, hCmH, hCvH, hCbH, hCS0, hCerrS, hCvS, hCbS,
      hCmP, hCvP, hCbP, ht_sc, hlam_sc⟩ := hpos_sc
  have hCwS : 0 < scalarCwS C_pre P₀.c_r P₀.C_r P₀.c_A P₀.C_A :=
    scalarCwS_pos hC_pre P₀.hcr_pos P₀.hcr_le P₀.hcA_pos P₀.hcA_le
  have hA0 : 0 < A_pass := by linarith
  obtain ⟨t_m1, ht_m1, ht_m1_half, hm1⟩ :=
    single_tile_fail_prob8_of_channel_bounds (C_tile := C_tile) (A_pass := A_pass)
      (w := P₀.w) (d_col := P₀.d_col) hC_tile hA0 P₀.hw_pos P₀.hd_col_pos
      (lt_of_lt_of_le P₀.hd_col_ub (min_le_left _ _))
      ⟨hCmW, hCvW, hCbW, hCmU, hCvU, hCbU, hCmH, hCvH, hCbH, hCS0, hCwS, hCerrS, hCvS, hCbS,
        hCmP, hCvP, hCbP, hCmJ, hCvJ, hCbJ, hCmL, hCvL, hCbL⟩ hGron
  refine ⟨min t_m1 (min (s16 (fld P₀)) (m6 (fld P₀))), min (s17 (fld P₀)) (m7 (fld P₀)),
    lt_min ht_m1 (lt_min ht_sc ht_mx), (min_le_left _ _).trans ht_m1_half,
    lt_min hlam_sc hlam_mx, ?_⟩
  intro P hP _ H s l T st0 initSign hBle hCt hN ht hlam hpre hSinit
  have hcr : P.c_r = P₀.c_r := congrArg Fld.c_r hP
  have hCr : P.C_r = P₀.C_r := congrArg Fld.C_r hP
  have hcA : P.c_A = P₀.c_A := congrArg Fld.c_A hP
  have hCA : P.C_A = P₀.C_A := congrArg Fld.C_A hP
  have hw : P.w = P₀.w := congrArg Fld.w hP
  have hd : P.d_col = P₀.d_col := congrArg Fld.d_col hP
  have hwS : scalarCwS C_pre P.c_r P.C_r P.c_A P.C_A =
      scalarCwS C_pre P₀.c_r P₀.C_r P₀.c_A P₀.C_A := by rw [hcr, hCr, hcA, hCA]
  obtain ⟨C_mW, C_vW, C_bW, C_mU, C_vU, C_bU, C_mH, C_vH, C_bH, C_S0, C_errS, C_vS, C_bS,
    C_mP, C_vP, C_bP, t_sc, lam_sc, hE, hp, _, hscP⟩ := hsc P
  obtain ⟨C_mJ, C_vJ, C_bJ, C_mL, C_vL, C_bL, t_mx, lam_mx, hE', hq1, hq2, hq3, hq4, hq5, hq6,
    _, _, _, _, hmxP⟩ := hmx P
  rw [hP] at hE hE'
  obtain ⟨e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, e16, e17⟩ := hE
  obtain ⟨f0, f1, f2, f3, f4, f5, f6, f7⟩ := hE'
  obtain ⟨p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14, p15, _, _⟩ := hp
  have ht1 : T.t ≤ t_m1 := ht.trans (min_le_left _ _)
  have ht2 : T.t ≤ t_sc := (ht.trans ((min_le_right _ _).trans (min_le_left _ _))).trans_eq e16.symm
  have ht3 : T.t ≤ t_mx := (ht.trans ((min_le_right _ _).trans (min_le_right _ _))).trans_eq f6.symm
  have hl2 : H.lam ≤ lam_sc := (hlam.trans (min_le_left _ _)).trans_eq e17.symm
  have hl3 : H.lam ≤ lam_mx := (hlam.trans (min_le_right _ _)).trans_eq f7.symm
  obtain ⟨hW, hU, hH, hS, hPass⟩ := hscP T st0 initSign hBle hCt ht2 hl2 hpre hSinit
  obtain ⟨hJ, hL⟩ := hmxP T st0 initSign hBle hCt hN ht3 hl3 hpre
  let hCh : TileChannelStepBounds P H T st0 initSign A_pass :=
    { C_mW := C_mW, C_vW := C_vW, C_bW := C_bW
      C_mU := C_mU, C_vU := C_vU, C_bU := C_bU
      C_mH := C_mH, C_vH := C_vH, C_bH := C_bH
      C_S0 := C_S0, C_wS := scalarCwS C_pre P.c_r P.C_r P.c_A P.C_A
      C_errS := C_errS, C_vS := C_vS, C_bS := C_bS
      C_mP := C_mP, C_vP := C_vP, C_bP := C_bP
      C_mJ := C_mJ, C_vJ := C_vJ, C_bJ := C_bJ
      C_mL := C_mL, C_vL := C_vL, C_bL := C_bL
      hPos := ⟨p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, by rw [hwS]; exact hCwS, p10, p11, p12,
        p13, p14, p15, hq1, hq2, hq3, hq4, hq5, hq6⟩
      hGronwall_w := by rw [hCt, hwS, hw, hd]; exact hGron
      hW := hW, hU := hU, hH := hH, hS := hS, hPass := hPass, hJ := hJ, hL := hL }
  exact hm1 T st0 initSign hCh hCt hw hd hN ht1 e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 hwS e10 e11 e12
    e13 e14 e15 f0 f1 f2 f3 f4 f5

end

end Anderson3D.OrdinaryTile.GapACond
