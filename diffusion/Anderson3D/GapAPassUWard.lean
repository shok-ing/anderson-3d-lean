import Anderson3D.GapAUniformFld
import Anderson3D.GapAPassMatrix
import Anderson3D.GapAUniformWard

/-!
# Part A: `GapAUniformWard` for the run over a passive set

The declarations of `GapAUniformWard` that depend on the run, on the step or on the prestate condition, for the run
`runTilePrefixK` over the passive set `KP T` of `GapAPassLaw`. The proofs are the original ones; passive
entries are taken only at sites of `KP T`. Generated from `GapAUniformWard`.
-/

namespace Anderson3D.OrdinaryTile.GapAPass

open scoped BigOperators ENNReal NNReal Matrix ComplexOrder Matrix.Norms.L2Operator

open Filter MeasureTheory Set Topology

open Anderson3D

open Anderson3D.StageState

open AndersonTools

open Anderson3D.GapAUniform

open private tilePrestate_port_ward_raw_diff from Anderson3D.GapAPassMatrix

noncomputable section

theorem port_ward_local_u (C_pre : ℝ) (hC_pre : 1 ≤ C_pre) :
    ∃ (g0 g1 g2 : Fld → ℝ), ∀ (P : ScaleParams), ∃ (C_ward C_cross t_ward : ℝ),
      (C_ward = g0 (fld P) ∧ C_cross = g1 (fld P) ∧ t_ward = g2 (fld P)) ∧ 0 < C_ward ∧ 0 < C_cross ∧ 0 < t_ward ∧ t_ward ≤ 1 / 2 ∧
      ∀ [PassFam] {H : HorizonConfig P} {s l : ℕ} {T : TileConfig P H s l} {A_pass : ℝ} {st : TileExecState P H T},
        TilePrestateCondKI P H T (KP T) A_pass C_pre st → T.t ≤ t_ward →
        ∀ p : PortIdx T, 0 < tilePortMass2 T st p →
          (∀ y : Torus3D H.L, y ∉ T.Q_0 → (1 / 2 : ℝ) * T.t ^ (-5 : ℝ) ≤ (ResetGeom.torusL1Dist H.L (portSite T p) y : ℝ)) →
          (|(∑ q ∈ Finset.univ.erase p, tilePortP T st q * TrialUpdates.entryF (tilePortT T st) p q) - tilePortP T st p| ≤ C_ward * T.t ^ Freedman.aStarPar) ∧
          (∀ (u : PortIdx T) (V_del : Finset (PortIdx T)),
            ‖∑ q ∈ Finset.univ \ V_del, (tilePortP T st q : ℂ) * star (tilePortT T st u q) * tilePortT T st p q‖ ≤
              C_cross * (‖st.fullG (portSite T u) (portSite T p)‖ + ((V_del.card : ℝ) + 1) * T.t)) := by
  let g0 : Fld → ℝ := fun xF =>
    let P_max : ℝ := xF.C_r / xF.c_A
    let C_d : ℝ := 4 * P_max * (2 * C_pre * xF.C_r + xF.C_r ^ 2) + P_max * C_pre ^ 2
    let C_ward : ℝ := C_pre + xF.C_r ^ 2 * P_max + C_d + 1
    C_ward
  let g1 : Fld → ℝ := fun xF =>
    let P_max : ℝ := xF.C_r / xF.c_A
    let C_d : ℝ := 4 * P_max * (2 * C_pre * xF.C_r + xF.C_r ^ 2) + P_max * C_pre ^ 2
    let C_cross : ℝ := xF.C_A + C_d + 1
    C_cross
  let g2 : Fld → ℝ := fun xF =>
    let P_max : ℝ := xF.C_r / xF.c_A
    let K_tail : ℝ := 2 * P_max * xF.C_A ^ 2 * C_pre ^ 2 * 46656 * (4 * C_pre) ^ 3 * (1 + 8 * C_pre)
    let t1 : ℝ := (1 / (8 * C_pre)) ^ (1 / 3.97 : ℝ)
    let c_exp : ℝ := 1 / (32 * C_pre)
    let t2 : ℝ := Real.sqrt (c_exp ^ 2 / (4 * K_tail))
    let t_ward : ℝ := min (min t1 t2) (1 / 2)
    t_ward
  refine ⟨g0, g1, g2, fun P => ?_⟩
  have hC_pos := lt_of_lt_of_le zero_lt_one hC_pre; have hCA := lt_of_lt_of_le P.hcA_pos P.hcA_le; have hCr := lt_of_lt_of_le P.hcr_pos P.hcr_le
  let P_max : ℝ := P.C_r / P.c_A; have hPmax_pos : 0 < P_max := div_pos hCr P.hcA_pos
  let C_d : ℝ := 4 * P_max * (2 * C_pre * P.C_r + P.C_r ^ 2) + P_max * C_pre ^ 2
  have hCd_pos : 0 < C_d := by positivity
  let C_ward : ℝ := C_pre + P.C_r ^ 2 * P_max + C_d + 1
  let C_cross : ℝ := P.C_A + C_d + 1
  let K_tail : ℝ := 2 * P_max * P.C_A ^ 2 * C_pre ^ 2 * 46656 * (4 * C_pre) ^ 3 * (1 + 8 * C_pre)
  have hKt : 0 < K_tail := by positivity
  let t1 : ℝ := (1 / (8 * C_pre)) ^ (1 / 3.97 : ℝ)
  let c_exp : ℝ := 1 / (32 * C_pre); have hcexp_pos : 0 < c_exp := by positivity
  let t2 : ℝ := Real.sqrt (c_exp ^ 2 / (4 * K_tail))
  let t_ward : ℝ := min (min t1 t2) (1 / 2)
  refine ⟨C_ward, C_cross, t_ward,
    (by exact ⟨rfl, rfl, rfl⟩), by positivity, by positivity, lt_min (lt_min (Real.rpow_pos_of_pos (by positivity) _) (Real.sqrt_pos.mpr (by positivity))) (by norm_num), min_le_right _ _, ?_⟩
  intro _ H s l T A_pass st hpre ht_le p hp_pos hbuf
  have ht_half : T.t ≤ 1 / 2 := le_trans ht_le (min_le_right _ _); have ht1_le : T.t ≤ 1 := by linarith
  have ht_pos := T.t_pos; have hpa := (tilePrestate_portP_bounds hpre p).2.2.2.2 hp_pos |>.2
  obtain ⟨hdiag_diff, hcross_full⟩ := tilePrestate_port_ward_raw_diff hC_pre hpre ht_le p hp_pos hbuf
  constructor
  · have hta : T.t ≤ T.t ^ Freedman.aStarPar := by
      conv_lhs => rw [← Real.rpow_one T.t]
      exact Real.rpow_le_rpow_of_exponent_ge ht_pos ht1_le (by unfold Freedman.aStarPar Freedman.sPar; norm_num)
    have h2 : |Real.sqrt (tilePortMass2 T st p) * ‖tileSiteA T st (portSite T p)‖ * (st.fullG (portSite T p) (portSite T p)).im - tilePortP T st p| ≤
        (C_pre + P.C_r ^ 2 * P_max) * T.t ^ Freedman.aStarPar := by
      unfold tilePortP TrialUpdates.portP; rw [mul_assoc, ← mul_sub, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
      have hsq1 : Real.sqrt (tilePortMass2 T st p) ≤ 1 := by simpa using Real.sqrt_le_sqrt (tilePrestate_portP_bounds hpre p).2.1
      have hsite : |‖tileSiteA T st (portSite T p)‖ * (st.fullG (portSite T p) (portSite T p)).im -
          TrialUpdates.pSite (st.curSt.site (portSite T p)).rExact (tileSiteA T st (portSite T p))| ≤ (C_pre + P.C_r ^ 2 * P_max) * T.t ^ Freedman.aStarPar := by
        by_cases hc : (st.curSt.site (portSite T p)).kind = .coupled
        · have hAne : Replay.A_coupled (st.curSt.site (portSite T p)).a (st.portMass (portSite T p) * T.t) (st.curSt.site (portSite T p)).rExact ≠ 0 := by
            intro h0; have := (hpre.hA_bounds _ hpa).1; simp [tileSiteA, hc, h0] at this; linarith [P.hcA_pos]
          have hnc := TrialUpdates.norm_A_im_G_sub_p_le_coupled (st.curSt.site (portSite T p)).a (st.portMass (portSite T p) * T.t)
            (st.curSt.site (portSite T p)).rExact (st.fullG (portSite T p) (portSite T p)) hAne
          have hU : ‖Replay.U_coupled (st.curSt.site (portSite T p)).a (st.portMass (portSite T p) * T.t) (st.curSt.site (portSite T p)).rExact (st.fullG (portSite T p) (portSite T p))‖ ≤ C_pre * T.t ^ Freedman.aStarPar := by
            simpa [tileDiagU, hc] using hpre.hU_cap _ hpa
          have hpm1 : |st.portMass (portSite T p) * T.t| ≤ T.t := by
            rw [abs_of_nonneg (mul_nonneg (le_trans P.hq0.le (hpre.hpm_act _ hpa).1) ht_pos.le)]; nlinarith [(hpre.hpm_act _ hpa).2]
          have hr2 : ‖(st.curSt.site (portSite T p)).rExact‖ ^ 2 ≤ P.C_r ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hpre.hr_bounds _ hpa).2 2
          have hpbd : |TrialUpdates.pSite (st.curSt.site (portSite T p)).rExact (Replay.A_coupled (st.curSt.site (portSite T p)).a (st.portMass (portSite T p) * T.t) (st.curSt.site (portSite T p)).rExact)| ≤ P_max := by
            unfold TrialUpdates.pSite; rw [abs_of_nonneg (div_nonneg (le_trans P.hcr_pos.le (hpre.hr_bounds _ hpa).1) (norm_nonneg _))]
            exact div_le_div₀ hCr.le (le_trans (le_trans (le_abs_self _) (Complex.abs_im_le_norm _)) (hpre.hr_bounds _ hpa).2) P.hcA_pos (by simpa [tileSiteA, hc] using (hpre.hA_bounds _ hpa).1)
          have h2nd : |st.portMass (portSite T p) * T.t| * ‖(st.curSt.site (portSite T p)).rExact‖ ^ 2 *
              |TrialUpdates.pSite (st.curSt.site (portSite T p)).rExact (Replay.A_coupled (st.curSt.site (portSite T p)).a (st.portMass (portSite T p) * T.t) (st.curSt.site (portSite T p)).rExact)| ≤
              P.C_r ^ 2 * P_max * T.t ^ Freedman.aStarPar := by
            have := mul_le_mul (mul_le_mul hpm1 hr2 (sq_nonneg _) ht_pos.le) hpbd (abs_nonneg _) (by positivity)
            nlinarith [hta, show 0 ≤ P.C_r ^ 2 * P_max by positivity]
          simpa [tileSiteA, hc] using hnc.trans (by linarith)
        · have haux : (st.curSt.site (portSite T p)).kind = .auxiliary := by
            have hnt : (st.curSt.site (portSite T p)).kind ≠ .terminal := (Finset.mem_filter.mp hpa).2
            cases hk : (st.curSt.site (portSite T p)).kind with | terminal => exact absurd hk hnt | coupled => exact absurd hk hc | auxiliary => rfl
          have hell := lt_of_lt_of_le P.hcA_pos (hpre.hell_bounds _ hpa haux).1
          have hna := TrialUpdates.norm_A_im_G_sub_p_le_aux hell (st.curSt.site (portSite T p)).rExact (st.fullG (portSite T p) (portSite T p))
          have hU : ‖Replay.U_aux (st.curSt.site (portSite T p)).ℓ (st.curSt.site (portSite T p)).rExact (st.fullG (portSite T p) (portSite T p))‖ ≤ C_pre * T.t ^ Freedman.aStarPar := by
            simpa [tileDiagU, hc] using hpre.hU_cap _ hpa
          simp only [tileSiteA, hc, ↓reduceIte, Complex.norm_of_nonneg hell.le]
          exact hna.trans (by linarith [show 0 ≤ P.C_r ^ 2 * P_max * T.t ^ Freedman.aStarPar by positivity])
      exact (mul_le_mul hsq1 hsite (abs_nonneg _) zero_le_one).trans (by rw [one_mul])
    have h3 : |tilePortP T st p * TrialUpdates.entryF (tilePortT T st) p p| ≤ P_max * C_pre ^ 2 * T.t := by
      have hF_nn : 0 ≤ TrialUpdates.entryF (tilePortT T st) p p := sq_nonneg _
      rw [abs_of_nonneg (mul_nonneg (tilePrestate_portP_bounds hpre p).2.2.1 hF_nn)]
      exact (mul_le_mul (tilePrestate_portP_bounds hpre p).2.2.2.1 ((tilePrestate_portT_entry_row_fourth hpre ht1_le).1 p p) hF_nn (by positivity)).trans_eq (by ring)
    have hsplit : (∑ q ∈ Finset.univ.erase p, tilePortP T st q * TrialUpdates.entryF (tilePortT T st) p q) - tilePortP T st p =
        ((∑ q : PortIdx T, tilePortP T st q * TrialUpdates.entryF (tilePortT T st) p q) -
          Real.sqrt (tilePortMass2 T st p) * ‖tileSiteA T st (portSite T p)‖ * (st.fullG (portSite T p) (portSite T p)).im) +
        (Real.sqrt (tilePortMass2 T st p) * ‖tileSiteA T st (portSite T p)‖ * (st.fullG (portSite T p) (portSite T p)).im - tilePortP T st p) -
        tilePortP T st p * TrialUpdates.entryF (tilePortT T st) p p := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ p)]; ring
    rw [hsplit]
    set X1 : ℝ := (∑ q : PortIdx T, tilePortP T st q * TrialUpdates.entryF (tilePortT T st) p q) -
      Real.sqrt (tilePortMass2 T st p) * ‖tileSiteA T st (portSite T p)‖ * (st.fullG (portSite T p) (portSite T p)).im
    set X2 : ℝ := Real.sqrt (tilePortMass2 T st p) * ‖tileSiteA T st (portSite T p)‖ * (st.fullG (portSite T p) (portSite T p)).im - tilePortP T st p
    set X3 : ℝ := tilePortP T st p * TrialUpdates.entryF (tilePortT T st) p p
    have htri : |X1 + X2 - X3| ≤ |X1| + |X2| + |X3| := (abs_sub (X1 + X2) X3).trans (add_le_add (abs_add_le X1 X2) le_rfl)
    have h1a : |X1| ≤ (4 * P_max * (2 * C_pre * P.C_r + P.C_r ^ 2) + 1) * T.t ^ Freedman.aStarPar :=
      hdiag_diff.trans (mul_le_mul_of_nonneg_left hta (by positivity))
    have h3a : |X3| ≤ P_max * C_pre ^ 2 * T.t ^ Freedman.aStarPar :=
      h3.trans (mul_le_mul_of_nonneg_left hta (by positivity))
    dsimp only [C_ward, C_d]; linarith
  · intro u V_del
    have hT_pt : ∀ a b : PortIdx T, ‖tilePortT T st a b‖ ≤ C_pre * Real.sqrt T.t := fun a b => by
      have hF := (tilePrestate_portT_entry_row_fourth hpre ht1_le).1 a b
      rw [TrialUpdates.entryF] at hF
      exact (Real.le_sqrt_of_sq_le hF).trans_eq (by rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hC_pos.le])
    have hV_bd : ‖∑ q ∈ V_del, (tilePortP T st q : ℂ) * star (tilePortT T st u q) * tilePortT T st p q‖ ≤
        (P_max * C_pre ^ 2) * (V_del.card : ℝ) * T.t := by
      calc ‖∑ q ∈ V_del, (tilePortP T st q : ℂ) * star (tilePortT T st u q) * tilePortT T st p q‖
          ≤ ∑ q ∈ V_del, ‖(tilePortP T st q : ℂ) * star (tilePortT T st u q) * tilePortT T st p q‖ := norm_sum_le _ _
        _ ≤ ∑ _q ∈ V_del, P_max * C_pre ^ 2 * T.t := Finset.sum_le_sum fun q _ => by
            rw [norm_mul, norm_mul, Complex.norm_of_nonneg (tilePrestate_portP_bounds hpre q).2.2.1, norm_star]
            have h12 := mul_le_mul (hT_pt u q) (hT_pt p q) (norm_nonneg _) (by positivity)
            have h12' : ‖tilePortT T st u q‖ * ‖tilePortT T st p q‖ ≤ C_pre ^ 2 * T.t :=
              h12.trans_eq (by linear_combination C_pre ^ 2 * Real.mul_self_sqrt ht_pos.le)
            rw [mul_assoc]
            exact (mul_le_mul (tilePrestate_portP_bounds hpre q).2.2.2.1 h12' (by positivity) (by positivity)).trans_eq (by ring)
        _ = (P_max * C_pre ^ 2) * (V_del.card : ℝ) * T.t := by rw [Finset.sum_const, nsmul_eq_mul]; ring
    have hsp : ∑ q ∈ Finset.univ \ V_del, (tilePortP T st q : ℂ) * star (tilePortT T st u q) * tilePortT T st p q =
        (∑ q : PortIdx T, (tilePortP T st q : ℂ) * star (tilePortT T st u q) * tilePortT T st p q) -
        ∑ q ∈ V_del, (tilePortP T st q : ℂ) * star (tilePortT T st u q) * tilePortT T st p q := by
      have hs := Finset.sum_sdiff (Finset.subset_univ V_del) (f := fun q => (tilePortP T st q : ℂ) * star (tilePortT T st u q) * tilePortT T st p q)
      linear_combination hs
    rw [hsp]
    have htri := norm_sub_le (∑ q : PortIdx T, (tilePortP T st q : ℂ) * star (tilePortT T st u q) * tilePortT T st p q)
      (∑ q ∈ V_del, (tilePortP T st q : ℂ) * star (tilePortT T st u q) * tilePortT T st p q)
    have hCf := hcross_full u
    have hC1 : P.C_A ≤ C_cross := by dsimp only [C_cross]; linarith
    have hC2 : P_max * C_pre ^ 2 ≤ C_cross := by dsimp only [C_cross, C_d]; linarith [show 0 ≤ 4 * P_max * (2 * C_pre * P.C_r + P.C_r ^ 2) by positivity]
    have hC3 : 4 * P_max * (2 * C_pre * P.C_r + P.C_r ^ 2) + 1 ≤ C_cross := by dsimp only [C_cross, C_d]; linarith [show 0 ≤ P_max * C_pre ^ 2 by positivity]
    calc _ ≤ (P.C_A * ‖st.fullG (portSite T u) (portSite T p)‖ + (4 * P_max * (2 * C_pre * P.C_r + P.C_r ^ 2) + 1) * T.t) +
            (P_max * C_pre ^ 2) * ((V_del.card : ℝ) * T.t) := by linarith
      _ ≤ (C_cross * ‖st.fullG (portSite T u) (portSite T p)‖ + C_cross * T.t) + C_cross * ((V_del.card : ℝ) * T.t) :=
          add_le_add (add_le_add (mul_le_mul_of_nonneg_right hC1 (norm_nonneg _)) (mul_le_mul_of_nonneg_right hC3 ht_pos.le))
            (mul_le_mul_of_nonneg_right hC2 (mul_nonneg (Nat.cast_nonneg _) ht_pos.le))
      _ = C_cross * (‖st.fullG (portSite T u) (portSite T p)‖ + ((V_del.card : ℝ) + 1) * T.t) := by ring

theorem portT_weighted_gram_u (C_pre : ℝ) (hC_pre : 1 ≤ C_pre) :
    ∃ (g0 : Fld → ℝ), ∀ (P : ScaleParams), ∃ (C_8 : ℝ),
      (C_8 = g0 (fld P)) ∧ 0 < C_8 ∧
      ∀ [PassFam] {H : HorizonConfig P} {s l : ℕ} {T : TileConfig P H s l} {A_pass : ℝ} {st : TileExecState P H T},
        TilePrestateCondKI P H T (KP T) A_pass C_pre st → T.t ≤ 1 →
        ∀ p : PortIdx T,
          Traces.OpNormLe (Matrix.diagonal (fun i => tilePortT T st i p) * tilePortT T st)
            (C_8 * T.t ^ ((Freedman.deltaPar / 2 + Freedman.etaPar) / 2)) ∧
          Traces.OpNormLe (Matrix.diagonal (fun i => tilePortT T st i p) * (tilePortT T st).map (starRingEnd ℂ))
            (C_8 * T.t ^ ((Freedman.deltaPar / 2 + Freedman.etaPar) / 2)) := by
  let g0 : Fld → ℝ := fun xF =>
    let C_T_full : ℝ := Real.sqrt (xF.C_A / (xF.q * xF.c_r))
    let C_H_full : ℝ := C_pre + C_pre ^ 4
    let C_col_full : ℝ := 2 * (2 * xF.C_A ^ 2 * (C_pre + xF.C_r) / (xF.q * xF.c_r * xF.c_A) + 2 * xF.C_r ^ 2)
    let C_f_full : ℝ := C_pre ^ 2
    let C_W_full : ℝ := C_pre + xF.C_r
    let C_A_gram : ℝ := Real.sqrt (C_W_full ^ 2 * (C_col_full * 27 * C_f_full + C_H_full ^ 2))
    let C_right : ℝ := Real.sqrt (xF.C_A / (xF.q * xF.c_r))
    let C_8 : ℝ := 2 * (C_T_full + Real.sqrt C_A_gram) * C_right + 2 * C_pre * xF.C_r
    C_8
  refine ⟨g0, fun P => ?_⟩
  have hC_pos := lt_of_lt_of_le zero_lt_one hC_pre; have hCA := lt_of_lt_of_le P.hcA_pos P.hcA_le; have hCr := lt_of_lt_of_le P.hcr_pos P.hcr_le
  let C_T_full : ℝ := Real.sqrt (P.C_A / (P.q * P.c_r))
  let C_H_full : ℝ := C_pre + C_pre ^ 4
  let C_col_full : ℝ := 2 * (2 * P.C_A ^ 2 * (C_pre + P.C_r) / (P.q * P.c_r * P.c_A) + 2 * P.C_r ^ 2)
  let C_f_full : ℝ := C_pre ^ 2
  let C_W_full : ℝ := C_pre + P.C_r
  let C_A_gram : ℝ := Real.sqrt (C_W_full ^ 2 * (C_col_full * 27 * C_f_full + C_H_full ^ 2))
  let C_right : ℝ := Real.sqrt (P.C_A / (P.q * P.c_r))
  let C_8 : ℝ := 2 * (C_T_full + Real.sqrt C_A_gram) * C_right + 2 * C_pre * P.C_r
  refine ⟨C_8,
    (by exact rfl), by have := P.hq0; have := P.hcr_pos; have := P.hcA_pos; positivity, ?_⟩
  intro _ H s l T A_pass st hpre ht1 p
  have ht_pos := T.t_pos; have hsqt := Real.sqrt_pos.mpr ht_pos
  obtain ⟨hH₀, hAG, hGA, hd_nn, hda⟩ := tilePrestate_physOp_decomp hpre
  have hcontr := Traces.dissipative_contraction hH₀ st.curSt.E hd_nn hAG hGA
  have hsqA_bd : ∀ i ∈ st.curSt.activeSet, ‖st.sqrtA i‖ ^ 2 ≤ P.C_A := fun i hi => by
    have hsq := congrArg norm (hpre.hsqA i hi); rw [norm_mul, ← sq] at hsq; exact hsq ▸ (hpre.hA_bounds i hi).2
  -- Full-torus Ward-weighted matrix `T_full i j = 1_{i,j ∈ active} √t sqrtA_i G_{ij} √(portMass_j Im r_j)`
  let T_full : Matrix (Torus3D H.L) (Torus3D H.L) ℂ := fun i j =>
    if i ∈ st.curSt.activeSet ∧ j ∈ st.curSt.activeSet then
      (Real.sqrt T.t : ℂ) * st.sqrtA i * st.fullG i j * (Real.sqrt (st.portMass j * (st.curSt.site j).rExact.im) : ℂ)
    else 0
  have hTfull_op : Traces.OpNormLe T_full (C_T_full / Real.sqrt T.t) := by
    let d : Torus3D H.L → ℂ := fun x => if x ∈ st.curSt.activeSet then ((st.portMass x * T.t : ℝ) : ℂ) * (st.curSt.site x).rExact else 0
    let W : Matrix (Torus3D H.L) (Torus3D H.L) ℂ := Matrix.diagonal fun i => (Real.sqrt (d i).im : ℂ)
    let L_diag : Matrix (Torus3D H.L) (Torus3D H.L) ℂ := Matrix.diagonal fun i =>
      if i ∈ st.curSt.activeSet then st.sqrtA i / (Real.sqrt (st.portMass i * (st.curSt.site i).rExact.im) : ℂ) else 0
    have hfac : T_full = ((Real.sqrt T.t)⁻¹ : ℂ) • (L_diag * (W * st.fullG * W)) := by
      ext i j; simp only [T_full, L_diag, W, Matrix.smul_apply, Matrix.diagonal_mul, Matrix.mul_diagonal, smul_eq_mul]
      by_cases hi : i ∈ st.curSt.activeSet
      · by_cases hj : j ∈ st.curSt.activeSet
        · simp only [hi, hj, and_self, ↓reduceIte]
          have hdi : (d i).im = st.portMass i * (st.curSt.site i).rExact.im * T.t := by rw [(hda i hi).2]; ring
          have hdj : (d j).im = st.portMass j * (st.curSt.site j).rExact.im * T.t := by rw [(hda j hj).2]; ring
          have hpi : 0 < st.portMass i * (st.curSt.site i).rExact.im := mul_pos (lt_of_lt_of_le P.hq0 (hpre.hpm_act i hi).1) (lt_of_lt_of_le P.hcr_pos (hpre.hr_bounds i hi).1)
          have hpj : 0 ≤ st.portMass j * (st.curSt.site j).rExact.im := (mul_pos (lt_of_lt_of_le P.hq0 (hpre.hpm_act j hj).1) (lt_of_lt_of_le P.hcr_pos (hpre.hr_bounds j hj).1)).le
          rw [hdi, hdj, Real.sqrt_mul hpi.le, Real.sqrt_mul hpj]
          have hne : (Real.sqrt (st.portMass i * (st.curSt.site i).rExact.im) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hpi).ne'
          have htn : (Real.sqrt T.t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsqt.ne'
          push_cast; field_simp [hne, htn]
        · have hdj : (d j).im = 0 := by simp [d, hj]
          simp [hi, hj, hdj]
      · simp [hi]
    have hL_op : Traces.OpNormLe L_diag C_T_full := Traces.opNormLe_diagonal _ (Real.sqrt_nonneg _) fun i => by
      split_ifs with hi
      · rw [norm_div, Complex.norm_of_nonneg (Real.sqrt_nonneg _), ← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_div (sq_nonneg _)]
        have h1 : P.q * P.c_r ≤ st.portMass i * (st.curSt.site i).rExact.im := mul_le_mul (hpre.hpm_act i hi).1 (hpre.hr_bounds i hi).1 P.hcr_pos.le (le_trans P.hq0.le (hpre.hpm_act i hi).1)
        exact Real.sqrt_le_sqrt (div_le_div₀ hCA.le (hsqA_bd i hi) (mul_pos P.hq0 P.hcr_pos) h1)
      · rw [norm_zero]; exact Real.sqrt_nonneg _
    rw [hfac]
    have hsm := Traces.opNormLe_smul ((Real.sqrt T.t : ℂ)⁻¹) (Traces.opNormLe_mul hL_op hcontr)
    rw [mul_one, norm_inv, Complex.norm_of_nonneg hsqt.le, inv_mul_eq_div] at hsm; exact hsm
  have hTfull_gram : ∀ i j : Torus3D H.L, ‖(T_full * T_fullᴴ) i j‖ ≤ C_W_full * (1 + (ResetGeom.torusLinfDist H.L i j : ℝ)) ^ (-Freedman.betaPar) := fun i j => by
    by_cases hij_a : i ∈ st.curSt.activeSet ∧ j ∈ st.curSt.activeSet
    · have hmul : (T_full * T_fullᴴ) i j = st.sqrtA i * star (st.sqrtA j) * ((st.fullG i j).im : ℂ) := by
        rw [Matrix.mul_apply, (TrialUpdates.ward_complex_symm_entry_eq hH₀ st.curSt.E hpre.hGsym hAG hGA i j).2, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        by_cases hk : k ∈ st.curSt.activeSet
        · have hd_im := (hda k hk).2
          simp only [hk, ↓reduceIte] at hd_im
          have hT_ik : T_full i k = (Real.sqrt T.t : ℂ) * st.sqrtA i * st.fullG i k * (Real.sqrt (st.portMass k * (st.curSt.site k).rExact.im) : ℂ) := by
            simp [T_full, hij_a.1, hk]
          have hT_jk : T_fullᴴ k j = (Real.sqrt T.t : ℂ) * star (st.sqrtA j) * star (st.fullG j k) * (Real.sqrt (st.portMass k * (st.curSt.site k).rExact.im) : ℂ) := by
            rw [Matrix.conjTranspose_apply]
            have hjk : T_full j k = (Real.sqrt T.t : ℂ) * st.sqrtA j * st.fullG j k * (Real.sqrt (st.portMass k * (st.curSt.site k).rExact.im) : ℂ) := by
              simp [T_full, hij_a.2, hk]
            rw [hjk]; simp only [star_mul, Complex.star_def, Complex.conj_ofReal]; ring
          rw [hT_ik, hT_jk]; simp only [hk, ↓reduceIte]; rw [hd_im]
          have hts : (Real.sqrt T.t : ℂ) * (Real.sqrt T.t : ℂ) = (T.t : ℂ) := by exact_mod_cast Real.mul_self_sqrt ht_pos.le
          have hpk : (Real.sqrt (st.portMass k * (st.curSt.site k).rExact.im) : ℂ) * (Real.sqrt (st.portMass k * (st.curSt.site k).rExact.im) : ℂ) =
              ((st.portMass k : ℝ) : ℂ) * (((st.curSt.site k).rExact.im : ℝ) : ℂ) := by
            rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, Real.mul_self_sqrt (mul_nonneg (le_trans P.hq0.le (hpre.hpm_act k hk).1) (le_trans P.hcr_pos.le (hpre.hr_bounds k hk).1))]
          push_cast
          linear_combination st.sqrtA i * star (st.sqrtA j) * st.fullG i k * star (st.fullG j k) * (st.portMass k * (st.curSt.site k).rExact.im : ℂ) * hts +
            st.sqrtA i * star (st.sqrtA j) * st.fullG i k * star (st.fullG j k) * (Real.sqrt T.t : ℂ) ^ 2 * hpk
        · simp [T_full, hk]
      rw [hmul, norm_mul, norm_mul, norm_star, Complex.norm_real, Real.norm_eq_abs]
      have hG_le : ‖st.sqrtA i‖ * ‖st.sqrtA j‖ * |(st.fullG i j).im| ≤ ‖st.sqrtA i * st.fullG i j * st.sqrtA j‖ := by
        rw [norm_mul, norm_mul]; have := mul_le_mul_of_nonneg_left (Complex.abs_im_le_norm (st.fullG i j)) (mul_nonneg (norm_nonneg (st.sqrtA i)) (norm_nonneg (st.sqrtA j))); linarith
      have hW_le : ‖st.sqrtA i * st.fullG i j * st.sqrtA j‖ ≤ C_W_full * (1 + (ResetGeom.torusLinfDist H.L i j : ℝ)) ^ (-Freedman.betaPar) := by
        have hW := hpre.hW_decay i hij_a.1 j hij_a.2
        have hW_bd : ‖tilePhysW T st i j‖ ≤ C_pre * (1 + (ResetGeom.torusLinfDist H.L i j : ℝ)) ^ (-Freedman.betaPar) := by
          unfold torusSpatialWeight TrialConc.spatialWeight at hW
          rw [Real.rpow_neg (by linarith [Nat.cast_nonneg (α := ℝ) (ResetGeom.torusLinfDist H.L i j)]), ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) (ResetGeom.torusLinfDist H.L i j)]) _)]
          linarith
        by_cases heq : i = j
        · subst heq; simp only [StageState.torusLinfDist_reset_eq_sweep, SweepCommit.torusLinfDist_self, Nat.cast_zero, add_zero, Real.one_rpow, mul_one] at hW_bd ⊢
          have hAG : st.sqrtA i * st.fullG i i * st.sqrtA i = tilePhysW T st i i + if (st.curSt.site i).kind = .coupled then (st.curSt.site i).rExact else 0 := by
            simp only [tilePhysW, TrialUpdates.physW, true_and, decide_eq_true_eq]; split_ifs <;> ring
          rw [hAG]; refine (norm_add_le _ _).trans (add_le_add hW_bd ?_)
          by_cases hc : (st.curSt.site i).kind = .coupled
          · rw [ite_eq_left hc]; exact (hpre.hr_bounds i hij_a.1).2
          · rw [ite_eq_right hc, norm_zero]; exact hCr.le
        · have hAG : st.sqrtA i * st.fullG i j * st.sqrtA j = tilePhysW T st i j := by simp [tilePhysW, TrialUpdates.physW, heq]
          rw [hAG]; exact hW_bd.trans (mul_le_mul_of_nonneg_right (by dsimp only [C_W_full]; linarith) (Real.rpow_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) (ResetGeom.torusLinfDist H.L i j)]) _))
      exact hG_le.trans hW_le
    · have h0 : (T_full * T_fullᴴ) i j = 0 := by
        rw [Matrix.mul_apply]; exact Finset.sum_eq_zero fun k _ => by
          by_cases hi : i ∈ st.curSt.activeSet
          · have hj : j ∉ st.curSt.activeSet := fun h => hij_a ⟨hi, h⟩
            rw [Matrix.conjTranspose_apply]; simp [T_full, hj]
          · simp [T_full, hi]
      rw [h0, norm_zero]; positivity
  -- Apply `TrialUpdates.weighted_gram_diag_opNormLe` to `T_full` with `w_site i = tilePhysH T st i (portSite T p)`!
  let w_site : Torus3D H.L → ℂ := fun i => tilePhysH T st i (portSite T p)
  have hbase := tilePrestate_portT_entry_row_fourth hpre ht1
  have hw4 : ∑ i : Torus3D H.L, ‖w_site i‖ ^ 4 ≤ C_H_full * T.t ^ (1 + Freedman.deltaPar) := by
    by_cases ha : portSite T p ∈ st.curSt.activeSet
    · have hsym : ∀ i, w_site i = tilePhysH T st (portSite T p) i := fun i => by
        dsimp only [w_site]; have hG : st.fullG i (portSite T p) = st.fullG (portSite T p) i := by
          simpa [Matrix.transpose_apply] using congrFun (congrFun hpre.hGsym (portSite T p)) i
        simp only [tilePhysH, tilePhysW, TrialUpdates.physW]
        by_cases hi : i ∈ st.curSt.activeSet
        · by_cases heq : i = portSite T p
          · subst heq; simp [hi]
          · simp only [hi, ha, and_self, ↓reduceIte, heq, Ne.symm heq, false_and, sub_zero, hG]; ring
        · simp [hi]
      simp_rw [hsym]; rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (portSite T p))]
      have hoff : ∑ i ∈ Finset.univ.erase (portSite T p), ‖tilePhysH T st (portSite T p) i‖ ^ 4 = TrialUpdates.rowFourthSumH (tilePhysH T st) (portSite T p) := by
        unfold TrialUpdates.rowFourthSumH TrialUpdates.offDiagF; rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (portSite T p))]
        simp only [ite_true, zero_pow two_ne_zero, zero_add]; exact Finset.sum_congr rfl fun i hi => by simp [Ne.symm (Finset.mem_erase.mp hi).1]; ring
      have hdiag : ‖tilePhysH T st (portSite T p) (portSite T p)‖ ^ 4 ≤ C_pre ^ 4 * T.t ^ (1 + Freedman.deltaPar) := by
        have hW : ‖tilePhysW T st (portSite T p) (portSite T p)‖ ≤ C_pre := by
          have hw := hpre.hW_decay _ ha _ ha
          have hself : torusSpatialWeight H.L (portSite T p) (portSite T p) = 1 := by
            unfold torusSpatialWeight
            exact TrialConc.spatialWeight_self (fun a => by simp [StageState.torusLinfDist_reset_eq_sweep, SweepCommit.torusLinfDist_self]) _
          rwa [hself, one_mul] at hw
        have h1 : ‖tilePhysH T st (portSite T p) (portSite T p)‖ ^ 4 ≤ C_pre ^ 4 * T.t ^ 2 := by
          simp only [tilePhysH, ha, and_self, ↓reduceIte, norm_mul, Complex.norm_of_nonneg hsqt.le, mul_pow]
          have ht2 : Real.sqrt T.t ^ 4 = T.t ^ 2 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, Real.sq_sqrt ht_pos.le]
          rw [ht2, mul_comm]; exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hW 4) (sq_nonneg _)
        have h2 : T.t ^ 2 ≤ T.t ^ (1 + Freedman.deltaPar) := by rw [← Real.rpow_natCast T.t 2]; exact Real.rpow_le_rpow_of_exponent_ge ht_pos ht1 (by unfold Freedman.deltaPar; norm_num)
        exact h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
      have hHc := hpre.hH_cap (portSite T p) ha; unfold TileConfig.Hscale at hHc
      rw [hoff]; dsimp only [C_H_full]; linarith
    · simp [w_site, tilePhysH, ha]; positivity
  have hw2 : ∑ i : Torus3D H.L, ‖w_site i‖ ^ 2 ≤ C_col_full := by
    have hsym : ∀ i, ‖w_site i‖ ^ 2 = ‖tilePhysH T st (portSite T p) i‖ ^ 2 := fun i => by
      dsimp only [w_site]; have hG : st.fullG i (portSite T p) = st.fullG (portSite T p) i := by
        simpa [Matrix.transpose_apply] using congrFun (congrFun hpre.hGsym (portSite T p)) i
      simp only [tilePhysH, tilePhysW, TrialUpdates.physW]
      by_cases hi : i ∈ st.curSt.activeSet
      · by_cases ha : portSite T p ∈ st.curSt.activeSet
        · by_cases heq : i = portSite T p
          · subst heq; simp [hi]
          · simp only [hi, ha, and_self, ↓reduceIte, heq, Ne.symm heq, false_and, sub_zero, hG]; congr 1; ring
        · simp [ha]
      · simp [hi]
    simp_rw [hsym]; exact (hbase.2.1 (portSite T p)).trans_eq (by dsimp only [C_col_full]; ring)
  have hwmax : ∀ i : Torus3D H.L, ‖w_site i‖ ^ 2 ≤ C_f_full * T.t := fun i => by
    dsimp only [w_site, tilePhysH]; split_ifs with h
    · rw [norm_mul, Complex.norm_of_nonneg hsqt.le, mul_pow, Real.sq_sqrt ht_pos.le, mul_comm]
      have hw1 : ‖tilePhysW T st i (portSite T p)‖ ≤ C_pre := by
        have := hpre.hW_decay i h.1 (portSite T p) h.2
        have hge1 : (1 : ℝ) ≤ torusSpatialWeight H.L i (portSite T p) := Real.one_le_rpow (by linarith [Nat.cast_nonneg (α := ℝ) (ResetGeom.torusLinfDist H.L i (portSite T p))]) (by unfold Freedman.betaPar; norm_num)
        nlinarith [norm_nonneg (tilePhysW T st i (portSite T p))]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hw1 2) ht_pos.le
    · simp; positivity
  have hball : ∀ i : Torus3D H.L, ((Finset.univ.filter (fun j : Torus3D H.L => (ResetGeom.torusLinfDist H.L i j : ℝ) ≤ T.t ^ (-(1 / 10 : ℝ)))).card : ℝ) ≤ 27 * T.t ^ (-(3 / 10 : ℝ)) := fun i => by
    let R := Nat.floor (T.t ^ (-(1 / 10 : ℝ)))
    have hge1 : (1 : ℝ) ≤ T.t ^ (-(1 / 10 : ℝ)) := by
      rw [Real.rpow_neg ht_pos.le]; exact (one_le_inv₀ (Real.rpow_pos_of_pos ht_pos _)).mpr (Real.rpow_le_one ht_pos.le ht1 (by norm_num))
    have hsub : Finset.univ.filter (fun j : Torus3D H.L => (ResetGeom.torusLinfDist H.L i j : ℝ) ≤ T.t ^ (-(1 / 10 : ℝ))) ⊆
        Finset.univ.filter (fun j : Torus3D H.L => ResetGeom.torusLinfDist H.L i j ≤ R) := fun j hj =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.le_floor (Finset.mem_filter.mp hj).2⟩
    have hcard : ((Finset.univ.filter (fun j : Torus3D H.L => (ResetGeom.torusLinfDist H.L i j : ℝ) ≤ T.t ^ (-(1 / 10 : ℝ)))).card : ℝ) ≤ (2 * (R : ℝ) + 1) ^ 3 := by
      exact_mod_cast (Finset.card_le_card hsub).trans (card_torusLinfBall_le H.L i R)
    have hRle : (R : ℝ) ≤ T.t ^ (-(1 / 10 : ℝ)) := Nat.floor_le (by positivity)
    have h3 : (2 * (R : ℝ) + 1) ^ 3 ≤ (3 * T.t ^ (-(1 / 10 : ℝ))) ^ 3 := pow_le_pow_left₀ (by positivity) (by linarith) 3
    rw [mul_pow, ← Real.rpow_natCast (T.t ^ (-(1 / 10 : ℝ))) 3, ← Real.rpow_mul ht_pos.le] at h3
    rw [show (3 : ℝ) ^ 3 = 27 by norm_num, show -(1 / 10 : ℝ) * ((3 : ℕ) : ℝ) = -(3 / 10 : ℝ) by push_cast; ring] at h3
    exact hcard.trans h3
  have hgram_full := TrialUpdates.weighted_gram_diag_opNormLe T_full w_site (fun i j => (ResetGeom.torusLinfDist H.L i j : ℝ))
    (η := Freedman.etaPar) ht_pos ht1 (by unfold Freedman.betaPar; norm_num) (le_of_lt TrialUpdates.trial_gram_exponent_margins.1)
    (by unfold Freedman.deltaPar Freedman.etaPar; norm_num) (by positivity) (by positivity) (by have := P.hq0; have := P.hcr_pos; have := P.hcA_pos; positivity)
    (by positivity) (by positivity) (by norm_num) hTfull_op hw4 hw2 hwmax (fun _ _ => Nat.cast_nonneg _) hTfull_gram hball
  -- Lift `OpNormLe (diag(w_site) * T_full)` to `diag(T_{:p}) * tilePortT` AND its conjugate!
  let M_port : Matrix (PortIdx T) (PortIdx T) ℂ :=
    Matrix.diagonal (fun i => tilePortT T st i p) * tilePortT T st
  have hC8_nn : 0 ≤ C_8 * T.t ^ ((Freedman.deltaPar / 2 + Freedman.etaPar) / 2) := by
    have := P.hq0; have := P.hcr_pos; have := P.hcA_pos; positivity
  have h_unconj : Traces.OpNormLe M_port
      (C_8 * T.t ^ ((Freedman.deltaPar / 2 + Freedman.etaPar) / 2)) := by
    refine ⟨hC8_nn, fun u => ?_⟩
    let d_right : Torus3D H.L → ℂ := fun j =>
      if j ∈ st.curSt.activeSet then st.sqrtA j / (Real.sqrt (st.portMass j * (st.curSt.site j).rExact.im) : ℂ) else 0
    have hd_right_bd : ∀ j, ‖d_right j‖ ≤ C_right := fun j => by
      dsimp only [d_right]; split_ifs with hj
      · rw [norm_div, Complex.norm_of_nonneg (Real.sqrt_nonneg _), ← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_div (sq_nonneg _)]
        exact Real.sqrt_le_sqrt (div_le_div₀ hCA.le (hsqA_bd j hj) (mul_pos P.hq0 P.hcr_pos)
          (mul_le_mul (hpre.hpm_act j hj).1 (hpre.hr_bounds j hj).1 P.hcr_pos.le (le_trans P.hq0.le (hpre.hpm_act j hj).1)))
      · rw [norm_zero]; exact Real.sqrt_nonneg _
    let u_push : Torus3D H.L → ℂ := fun j => if hj : j ∈ T.Q_0 then
      (TrialUpdates.qrt (tilePortMass2 T st (resPortOf T j hj)) : ℂ) * u (resPortOf T j hj) +
      (TrialUpdates.qrt (tilePortMass2 T st (bitPortOf T j hj)) : ℂ) * u (bitPortOf T j hj) else 0
    have hq1 : ∀ q : PortIdx T, TrialUpdates.qrt (tilePortMass2 T st q) ^ 2 ≤ 1 := fun q => by
      rw [TrialUpdates.qrt_sq]; simpa using Real.sqrt_le_sqrt (tilePrestate_portP_bounds hpre q).2.1
    have hq1_lin : ∀ q : PortIdx T, TrialUpdates.qrt (tilePortMass2 T st q) ≤ 1 := fun q => by
      have hsq := hq1 q; nlinarith [TrialUpdates.qrt_nonneg (tilePortMass2 T st q)]
    have hpush_sq : Traces.vecNormSq u_push ≤ 2 * Traces.vecNormSq u := by
      unfold Traces.vecNormSq; rw [← Finset.sum_subset (Finset.subset_univ T.Q_0) (fun _ _ hj => by simp [u_push, hj]), ← Finset.sum_coe_sort, portSite_sum_eq_sum_res_add_bit, Finset.mul_sum]
      refine Finset.sum_le_sum fun x _ => ?_; simp only [u_push, x.2, ↓reduceDIte]
      have h2 := (TrialConc.norm_add_sq_and_pow_four_le
        ((TrialUpdates.qrt (tilePortMass2 T st (resPortOf T x.1 x.2)) : ℂ) * u (resPortOf T x.1 x.2))
        ((TrialUpdates.qrt (tilePortMass2 T st (bitPortOf T x.1 x.2)) : ℂ) * u (bitPortOf T x.1 x.2))).1
      rw [norm_mul, norm_mul, Complex.norm_of_nonneg (TrialUpdates.qrt_nonneg _), Complex.norm_of_nonneg (TrialUpdates.qrt_nonneg _), mul_pow, mul_pow] at h2
      nlinarith [hq1 (resPortOf T x.1 x.2), hq1 (bitPortOf T x.1 x.2), sq_nonneg ‖u (resPortOf T x.1 x.2)‖, sq_nonneg ‖u (bitPortOf T x.1 x.2)‖]
    have hpush_n : Traces.vecNorm u_push ≤ Real.sqrt 2 * Traces.vecNorm u := by
      rw [Traces.vecNorm, Traces.vecNorm, ← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]; exact Real.sqrt_le_sqrt hpush_sq
    let y1 : Torus3D H.L → ℂ := (Matrix.diagonal w_site * T_full) *ᵥ (fun j => d_right j * u_push j)
    let y2 : Torus3D H.L → ℂ := fun i =>
      if i ∈ st.curSt.activeSet ∧ (st.curSt.site i).kind = .coupled then
        w_site i * (-((Real.sqrt T.t : ℂ) * (st.curSt.site i).rExact) * u_push i) else 0
    have hphys_decomp : ∀ x j : Torus3D H.L,
        tilePhysH T st x j = T_full x j * d_right j +
          (if x = j ∧ x ∈ st.curSt.activeSet ∧ (st.curSt.site x).kind = .coupled then
            -((Real.sqrt T.t : ℂ) * (st.curSt.site x).rExact) else 0) := fun x j => by
      by_cases hx : x ∈ st.curSt.activeSet
      · by_cases hj : j ∈ st.curSt.activeSet
        · have hpj : 0 < st.portMass j * (st.curSt.site j).rExact.im :=
            mul_pos (lt_of_lt_of_le P.hq0 (hpre.hpm_act j hj).1) (lt_of_lt_of_le P.hcr_pos (hpre.hr_bounds j hj).1)
          have hne : (Real.sqrt (st.portMass j * (st.curSt.site j).rExact.im) : ℂ) ≠ 0 :=
            Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hpj).ne'
          have hTmul : T_full x j * d_right j = (Real.sqrt T.t : ℂ) * (st.sqrtA x * st.fullG x j * st.sqrtA j) := by
            simp only [T_full, d_right, hx, hj, and_self, ↓reduceIte]; field_simp [hne]
          rw [hTmul]; simp only [tilePhysH, tilePhysW, TrialUpdates.physW, hx, hj, and_self, ↓reduceIte]
          by_cases hxj : x = j
          · subst hxj; by_cases hkc : (st.curSt.site x).kind = .coupled
            · simp [hkc]; ring
            · simp [hkc]
          · simp [hxj]
        · have hne : x ≠ j := fun h => hj (h ▸ hx)
          simp [tilePhysH, T_full, d_right, hj, hne]
      · simp [tilePhysH, T_full, hx]
    have hpt_mv : ∀ i : PortIdx T, ‖(M_port *ᵥ u) i‖ ≤ ‖y1 (portSite T i)‖ + ‖y2 (portSite T i)‖ := fun i => by
      have hrow : (M_port *ᵥ u) i =
          (((TrialUpdates.qrt (tilePortMass2 T st i) ^ 2 * TrialUpdates.qrt (tilePortMass2 T st p) : ℝ) : ℂ)) *
            (y1 (portSite T i) + y2 (portSite T i)) := by
        have hsum_q : (tilePortT T st *ᵥ u) i =
            (TrialUpdates.qrt (tilePortMass2 T st i) : ℂ) * (tilePhysH T st *ᵥ u_push) (portSite T i) := by
          simp only [Matrix.mulVec, dotProduct, tilePortT, TrialUpdates.portT]
          rw [portSite_sum_eq_sum_res_add_bit,
            ← Finset.sum_subset (Finset.subset_univ T.Q_0) (fun _ _ hj => by simp [u_push, hj]),
            ← Finset.sum_coe_sort T.Q_0, Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ => ?_
          simp only [u_push, x.2, ↓reduceDIte, portSite_resPortOf, portSite_bitPortOf, Complex.ofReal_mul]; ring
        have hsite_mv : w_site (portSite T i) * (tilePhysH T st *ᵥ u_push) (portSite T i) =
            y1 (portSite T i) + y2 (portSite T i) := by
          have hy1 : y1 (portSite T i) = w_site (portSite T i) * ∑ j : Torus3D H.L, T_full (portSite T i) j * (d_right j * u_push j) := by
            simp [y1, Matrix.mulVec, dotProduct, Matrix.diagonal_mul, Finset.mul_sum, mul_assoc]
          have hy2 : y2 (portSite T i) = w_site (portSite T i) * ∑ j : Torus3D H.L,
              (if portSite T i = j ∧ portSite T i ∈ st.curSt.activeSet ∧ (st.curSt.site (portSite T i)).kind = .coupled then
                -((Real.sqrt T.t : ℂ) * (st.curSt.site (portSite T i)).rExact) else 0) * u_push j := by
            rw [Finset.sum_eq_single (portSite T i)]
            · dsimp only [y2]; by_cases h : portSite T i ∈ st.curSt.activeSet ∧ (st.curSt.site (portSite T i)).kind = .coupled <;> simp [h]
            · intro j _ hne; simp [Ne.symm hne]
            · intro h; exact absurd (Finset.mem_univ _) h
          rw [hy1, hy2, ← mul_add, ← Finset.sum_add_distrib]
          congr 1; simp only [Matrix.mulVec, dotProduct]
          exact Finset.sum_congr rfl fun j _ => by rw [hphys_decomp (portSite T i) j]; ring
        rw [show (M_port *ᵥ u) i = tilePortT T st i p * (tilePortT T st *ᵥ u) i by
          simp [M_port, ← Matrix.mulVec_mulVec, Matrix.mulVec_diagonal]]
        rw [hsum_q]; simp only [tilePortT, TrialUpdates.portT, Complex.ofReal_mul, Complex.ofReal_pow]
        rw [← hsite_mv]; dsimp only [w_site]; ring
      rw [hrow, norm_mul, Complex.norm_of_nonneg (mul_nonneg (sq_nonneg _) (TrialUpdates.qrt_nonneg _))]
      have hfac1 : TrialUpdates.qrt (tilePortMass2 T st i) ^ 2 * TrialUpdates.qrt (tilePortMass2 T st p) ≤ 1 := by
        nlinarith [hq1 i, hq1_lin p, TrialUpdates.qrt_nonneg (tilePortMass2 T st p)]
      exact (mul_le_mul_of_nonneg_right hfac1 (norm_nonneg _)).trans (by rw [one_mul]; exact norm_add_le _ _)
    have hlift_sq : ∀ (g : Torus3D H.L → ℂ), Traces.vecNorm (fun i : PortIdx T => g (portSite T i)) ≤ Real.sqrt 2 * Traces.vecNorm g := fun g => by
      rw [Traces.vecNorm, Traces.vecNorm, ← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
      refine Real.sqrt_le_sqrt ?_
      unfold Traces.vecNormSq; rw [portSite_sum_eq_sum_res_add_bit]
      simp_rw [portSite_resPortOf, portSite_bitPortOf, ← two_mul, ← Finset.mul_sum]
      rw [Finset.sum_coe_sort T.Q_0 (fun x => ‖g x‖ ^ 2)]
      exact mul_le_mul_of_nonneg_left (Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _) (by norm_num)
    have hM_le_add : Traces.vecNorm (M_port *ᵥ u) ≤
        Traces.vecNorm (fun i : PortIdx T => y1 (portSite T i)) + Traces.vecNorm (fun i : PortIdx T => y2 (portSite T i)) := by
      have hle_norm : Traces.vecNorm (M_port *ᵥ u) ≤ Traces.vecNorm (fun i : PortIdx T => ((‖y1 (portSite T i)‖ + ‖y2 (portSite T i)‖ : ℝ) : ℂ)) := by
        rw [Traces.vecNorm, Traces.vecNorm]; refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ => ?_)
        rw [Complex.norm_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
        exact pow_le_pow_left₀ (norm_nonneg _) (hpt_mv i) 2
      have htri := Traces.vecNorm_add_le (fun i : PortIdx T => (‖y1 (portSite T i)‖ : ℂ)) (fun i : PortIdx T => (‖y2 (portSite T i)‖ : ℂ))
      have h1 : Traces.vecNorm (fun i : PortIdx T => (‖y1 (portSite T i)‖ : ℂ)) = Traces.vecNorm (fun i : PortIdx T => y1 (portSite T i)) := by
        simp [Traces.vecNorm, Traces.vecNormSq]
      have h2 : Traces.vecNorm (fun i : PortIdx T => (‖y2 (portSite T i)‖ : ℂ)) = Traces.vecNorm (fun i : PortIdx T => y2 (portSite T i)) := by
        simp [Traces.vecNorm, Traces.vecNormSq]
      have hfun : (fun i : PortIdx T => ((‖y1 (portSite T i)‖ + ‖y2 (portSite T i)‖ : ℝ) : ℂ)) =
          (fun i : PortIdx T => (‖y1 (portSite T i)‖ : ℂ)) + (fun i : PortIdx T => (‖y2 (portSite T i)‖ : ℂ)) :=
        funext fun i => by simp
      rw [h1, h2] at htri; rw [hfun] at hle_norm; exact hle_norm.trans htri
    have hy1_bd : Traces.vecNorm y1 ≤ (C_T_full + Real.sqrt C_A_gram) * T.t ^ ((Freedman.deltaPar / 2 + Freedman.etaPar) / 2) *
        (C_right * Traces.vecNorm u_push) := by
      have h1 := hgram_full.2 (fun j => d_right j * u_push j)
      have hCright_nn : 0 ≤ C_right := Real.sqrt_nonneg _
      have hdu : Traces.vecNorm (fun j => d_right j * u_push j) ≤ C_right * Traces.vecNorm u_push := by
        rw [Traces.vecNorm, Traces.vecNorm, ← Real.sqrt_sq hCright_nn, ← Real.sqrt_mul (sq_nonneg _)]
        refine Real.sqrt_le_sqrt ?_; unfold Traces.vecNormSq; rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun j _ => by rw [norm_mul, mul_pow]; exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hd_right_bd j) 2) (sq_nonneg _)
      exact h1.trans (mul_le_mul_of_nonneg_left hdu (by positivity))
    have hy2_bd : Traces.vecNorm y2 ≤ C_pre * P.C_r * T.t ^ ((Freedman.deltaPar / 2 + Freedman.etaPar) / 2) * Traces.vecNorm u_push := by
      have hte : T.t ≤ T.t ^ ((Freedman.deltaPar / 2 + Freedman.etaPar) / 2) := by
        conv_lhs => rw [← Real.rpow_one T.t]
        exact Real.rpow_le_rpow_of_exponent_ge ht_pos ht1 (by unfold Freedman.deltaPar Freedman.etaPar; norm_num)
      rw [Traces.vecNorm, Traces.vecNorm, ← Real.sqrt_sq (by positivity : 0 ≤ C_pre * P.C_r * T.t ^ ((Freedman.deltaPar / 2 + Freedman.etaPar) / 2)),
        ← Real.sqrt_mul (sq_nonneg _)]
      refine Real.sqrt_le_sqrt ?_; unfold Traces.vecNormSq; rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      dsimp only [y2]; split_ifs with hi
      · rw [norm_mul, norm_mul, norm_neg, norm_mul, Complex.norm_of_nonneg hsqt.le]
        have hw_i : ‖w_site i‖ ≤ C_pre * Real.sqrt T.t := by
          have := hwmax i; rw [← Real.sqrt_sq (norm_nonneg _)]; exact (Real.sqrt_le_sqrt this).trans_eq (by rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hC_pos.le])
        have hfac : ‖w_site i‖ * (Real.sqrt T.t * ‖(st.curSt.site i).rExact‖) ≤ C_pre * P.C_r * T.t ^ ((Freedman.deltaPar / 2 + Freedman.etaPar) / 2) := by
          have h1 := mul_le_mul hw_i (mul_le_mul_of_nonneg_left (hpre.hr_bounds i hi.1).2 hsqt.le) (by positivity) (by positivity)
          have hts := Real.mul_self_sqrt ht_pos.le
          have h2 : C_pre * Real.sqrt T.t * (Real.sqrt T.t * P.C_r) = C_pre * P.C_r * T.t := by
            linear_combination C_pre * P.C_r * hts
          rw [h2] at h1; exact h1.trans (mul_le_mul_of_nonneg_left hte (by positivity))
        rw [show (‖w_site i‖ * (Real.sqrt T.t * ‖(st.curSt.site i).rExact‖ * ‖u_push i‖)) ^ 2 =
          (‖w_site i‖ * (Real.sqrt T.t * ‖(st.curSt.site i).rExact‖)) ^ 2 * ‖u_push i‖ ^ 2 by ring]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hfac 2) (sq_nonneg _)
      · simp; positivity
    have h2sq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    have hb1 : Traces.vecNorm (fun i : PortIdx T => y1 (portSite T i)) ≤
        2 * (C_T_full + Real.sqrt C_A_gram) * C_right * T.t ^ ((Freedman.deltaPar / 2 + Freedman.etaPar) / 2) * Traces.vecNorm u := by
      have h1 := (hlift_sq y1).trans (mul_le_mul_of_nonneg_left (hy1_bd.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpush_n (Real.sqrt_nonneg _)) (by positivity))) (Real.sqrt_nonneg _))
      have heq : Real.sqrt 2 * ((C_T_full + Real.sqrt C_A_gram) * T.t ^ ((Freedman.deltaPar / 2 + Freedman.etaPar) / 2) * (C_right * (Real.sqrt 2 * Traces.vecNorm u))) =
          2 * (C_T_full + Real.sqrt C_A_gram) * C_right * T.t ^ ((Freedman.deltaPar / 2 + Freedman.etaPar) / 2) * Traces.vecNorm u := by
        linear_combination (C_T_full + Real.sqrt C_A_gram) * C_right * T.t ^ ((Freedman.deltaPar / 2 + Freedman.etaPar) / 2) * Traces.vecNorm u * h2sq
      linarith
    have hb2 : Traces.vecNorm (fun i : PortIdx T => y2 (portSite T i)) ≤
        2 * C_pre * P.C_r * T.t ^ ((Freedman.deltaPar / 2 + Freedman.etaPar) / 2) * Traces.vecNorm u := by
      have h2 := (hlift_sq y2).trans (mul_le_mul_of_nonneg_left (hy2_bd.trans (mul_le_mul_of_nonneg_left hpush_n (by positivity))) (Real.sqrt_nonneg _))
      have heq : Real.sqrt 2 * (C_pre * P.C_r * T.t ^ ((Freedman.deltaPar / 2 + Freedman.etaPar) / 2) * (Real.sqrt 2 * Traces.vecNorm u)) =
          2 * C_pre * P.C_r * T.t ^ ((Freedman.deltaPar / 2 + Freedman.etaPar) / 2) * Traces.vecNorm u := by
        linear_combination C_pre * P.C_r * T.t ^ ((Freedman.deltaPar / 2 + Freedman.etaPar) / 2) * Traces.vecNorm u * h2sq
      linarith
    exact hM_le_add.trans (by dsimp only [C_8]; linarith)
  refine ⟨h_unconj, ⟨hC8_nn, fun u => ?_⟩⟩
  let u_conj : PortIdx T → ℂ := fun q => star (u q)
  have hu_eq : Traces.vecNorm u_conj = Traces.vecNorm u := by
    simp [Traces.vecNorm, Traces.vecNormSq, u_conj]
  have hmv_eq : Traces.vecNorm ((Matrix.diagonal (fun i => tilePortT T st i p) * (tilePortT T st).map (starRingEnd ℂ)) *ᵥ u) =
      Traces.vecNorm (M_port *ᵥ u_conj) := by
    unfold Traces.vecNorm; congr 1; unfold Traces.vecNormSq; refine Finset.sum_congr rfl fun i _ => ?_
    have hc : (((tilePortT T st).map (starRingEnd ℂ)) *ᵥ u) i = star ((tilePortT T st *ᵥ u_conj) i) := by
      simp [Matrix.mulVec, dotProduct, u_conj]
    rw [show ((Matrix.diagonal (fun i => tilePortT T st i p) * (tilePortT T st).map (starRingEnd ℂ)) *ᵥ u) i =
        tilePortT T st i p * (((tilePortT T st).map (starRingEnd ℂ)) *ᵥ u) i by
      simp [← Matrix.mulVec_mulVec, Matrix.mulVec_diagonal]]
    rw [show (M_port *ᵥ u_conj) i = tilePortT T st i p * (tilePortT T st *ᵥ u_conj) i by
      simp [M_port, ← Matrix.mulVec_mulVec, Matrix.mulVec_diagonal]]
    rw [hc, norm_mul, norm_mul, norm_star]
  rw [hmv_eq, ← hu_eq]; exact h_unconj.2 u_conj

end

end Anderson3D.OrdinaryTile.GapAPass
