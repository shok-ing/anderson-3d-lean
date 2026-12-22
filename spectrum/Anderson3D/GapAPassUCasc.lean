import Anderson3D.GapAPassUWard
import Anderson3D.GapAUniformCasc

/-!
# Part A: `GapAUniformCasc` for the run over a passive set

The declarations of `GapAUniformCasc` that depend on the run, on the step or on the prestate condition, for the run
`runTilePrefixK` over the passive set `KP T` of `GapAPassLaw`. The proofs are the original ones; passive
entries are taken only at sites of `KP T`. Generated from `GapAUniformCasc`.
-/

namespace Anderson3D.OrdinaryTile.GapAPass

open scoped BigOperators ENNReal NNReal Matrix ComplexOrder Matrix.Norms.L2Operator

open Filter MeasureTheory Set Topology

open Anderson3D

open Anderson3D.StageState

open AndersonTools

open Anderson3D.GapAUniform

open private bfsCascade_root_and_unmarked torusL1Dist_le_three_linf_and_tri from Anderson3D.TileMatrixMoments

open private tile_aux_c_moments tile_coupled_c_moments tile_cascade_woodbury_and_C tile_cascade_dZ_bounds tile_cascade_pert_and_decay tile_cascade_schur_invs from Anderson3D.GapAPassMatrix

noncomputable section

theorem single_slot_c_moments_u (C_pre : ℝ) (hC_pre : 1 ≤ C_pre) :
    ∃ (g0 g1 g2 g3 g4 g5 g6 : Fld → ℝ), ∀ (P : ScaleParams), ∃ (C_ward C_c1 C_c2 C_c4 C_cmax t_c lam_c : ℝ),
      (C_ward = g0 (fld P) ∧ C_c1 = g1 (fld P) ∧ C_c2 = g2 (fld P) ∧ C_c4 = g3 (fld P) ∧ C_cmax = g4 (fld P) ∧ t_c = g5 (fld P) ∧ lam_c = g6 (fld P)) ∧
      0 < C_ward ∧ 0 < C_c1 ∧ 0 < C_c2 ∧ 0 < C_c4 ∧ 0 < C_cmax ∧ 0 < t_c ∧ t_c ≤ 1 / 2 ∧ 0 < lam_c ∧ lam_c ≤ 1 ∧
      ∀ [PassFam] {H : HorizonConfig P} {s l : ℕ} {T : TileConfig P H s l} {A_pass : ℝ} {st : TileExecState P H T},
        TilePrestateCondKI P H T (KP T) A_pass C_pre st → T.t ≤ t_c → H.lam ≤ lam_c →
        ∀ {x : Torus3D H.L}, x ∈ st.remSlots → x ∈ st.curSt.activeSet → x ∈ T.Q_tile → (hx_Q0 : x ∈ T.Q_0) →
        let p_bit := bitPortOf T x hx_Q0
        let T0 := tilePortT T st; let K0 := TrialUpdates.entryK T0; let F0 := TrialUpdates.entryF T0; let P0 := tilePortP T st
        let P_min := Real.sqrt (min P.q P.w) * (P.c_r / P.C_A)
        let D_xx : ℝ := ∑ q ∈ Finset.univ.erase p_bit, P0 p_bit * P0 q * F0 p_bit q
        (‖K0 p_bit p_bit‖ ≤ 1 / 2 ∧ 1 - K0 p_bit p_bit ≠ 0 ∧
          ‖(1 - K0 p_bit p_bit)⁻¹ - 1‖ ≤ 2 * C_pre ^ 2 * T.t ∧ ‖(1 - K0 p_bit p_bit)⁻¹‖ ≤ 2) ∧
        (P_min ^ 2 / 2 ≤ D_xx ∧ D_xx ≠ 0 ∧
          |P0 p_bit ^ 2 / D_xx - 1| ≤ (2 * C_ward / P_min) * T.t ^ Freedman.aStarPar ∧ |P0 p_bit ^ 2 / D_xx| ≤ 2) ∧
        (((st.curSt.site x).kind = .auxiliary ∨ T.allAux = true) →
          let c_aux : Bool → ℂ := fun ξ => (auxSlotUpdate P T.t (st.curSt.site x) ξ (st.fullG x x)).2.2 / ((Real.sqrt (P.w * T.t) : ℝ) : ℂ)
          (∀ ξ : Bool, 1 / 2 ≤ ‖1 + (((Anderson3D.signVal ξ * Real.sqrt (P.w * T.t) : ℝ) : ℂ) +
              ((P.w * T.t : ℝ) : ℂ) * (st.curSt.site x).rExact / ((st.curSt.site x).ℓ : ℂ)) * tilePhysW T st x x‖) ∧
          (∀ ξ : Bool, ‖c_aux ξ‖ ≤ C_cmax) ∧
          ‖((2⁻¹ : ℝ) : ℂ) * (c_aux true + c_aux false)‖ ≤ C_c1 * Real.sqrt T.t * T.t ^ Freedman.aStarPar ∧
          ‖((2⁻¹ : ℝ) : ℂ) * ((c_aux true) ^ 2 + (c_aux false) ^ 2) - 1‖ ≤ C_c2 * T.t ^ Freedman.aStarPar ∧
          |(2⁻¹ : ℝ) * (‖c_aux true‖ ^ 2 + ‖c_aux false‖ ^ 2) - 1| ≤ C_c2 * T.t ^ Freedman.aStarPar ∧
          (2⁻¹ : ℝ) * (‖c_aux true‖ ^ 4 + ‖c_aux false‖ ^ 4) ≤ C_c4) ∧
        (((st.curSt.site x).kind = .coupled ∧ T.allAux = false) →
          let Δ : Bool → ℝ := fun b => (coupledSlotUpdate P H s (st.curSt.site x) (st.savedSign x) b).2.2.1
          let γ : Bool → ℂ := fun b => (Δ b : ℂ) / (1 + (Δ b : ℂ) * tileDiagU T st x)
          let c_id : Bool → ℂ := fun b => γ b / ((Real.sqrt (P.w * T.t) : ℝ) : ℂ)
          (∀ b : Bool, 1 / 2 ≤ ‖1 - (Δ b : ℂ) * (st.curSt.site x).rExact‖ ∧ 1 / 2 ≤ ‖1 + (Δ b : ℂ) * tileDiagU T st x‖) ∧
          ‖c_id false‖ ≤ 2 ∧ (∀ b : Bool, ‖c_id b‖ ≤ C_cmax * (H.lam / Real.sqrt T.t)) ∧
          (¬(T.isLate = true ∧ 1 ≤ s) → H.lam ^ 2 ≤ T.t ^ (2 * Freedman.aPar) ∧
            ∀ b : Bool, ‖c_id b‖ ≤ C_cmax * T.t ^ (Freedman.aPar - 1 / 2)) ∧
          ‖∑ b : Bool, (Replay.flipStepWeight P.q s b : ℂ) * c_id b‖ ≤ C_c1 * Real.sqrt T.t * T.t ^ Freedman.aStarPar ∧
          ‖(∑ b : Bool, (Replay.flipStepWeight P.q s b : ℂ) * (c_id b) ^ 2) - 1‖ ≤ C_c2 * T.t ^ Freedman.aStarPar ∧
          |(∑ b : Bool, Replay.flipStepWeight P.q s b * ‖c_id b‖ ^ 2) - 1| ≤ C_c2 * T.t ^ Freedman.aStarPar ∧
          ∑ b : Bool, Replay.flipStepWeight P.q s b * ‖c_id b‖ ^ 4 ≤ C_c4 * H.lam ^ 2 / T.t) := by
  obtain ⟨gs0_0, _, gs0_2, hu0⟩ := port_ward_local_u C_pre hC_pre
  let g0 : Fld → ℝ := fun xF =>
    let C_ward : ℝ := gs0_0 xF
    C_ward
  let g1 : Fld → ℝ := fun xF =>
    let C_re : ℝ := xF.C_r / xF.c_A
    let C_v : ℝ := 1 + C_re
    let C_W : ℝ := C_pre + C_re
    let C_c1 : ℝ := max (2 * C_pre) (C_pre + C_re ^ 2 * C_W + 2 * C_v ^ 3 * C_W ^ 2)
    C_c1
  let g2 : Fld → ℝ := fun xF =>
    let C_re : ℝ := xF.C_r / xF.c_A
    let C_v : ℝ := 1 + C_re
    let C_W : ℝ := C_pre + C_re
    let C_c2 : ℝ := max (24 * C_pre) (C_re ^ 2 + 12 * C_v ^ 3 * C_W)
    C_c2
  let g3 : Fld → ℝ := fun xF =>
    let C_re : ℝ := xF.C_r / xF.c_A
    let C_v : ℝ := 1 + C_re
    let C_c4 : ℝ := max (64 / xF.w) (16 * C_v ^ 4)
    C_c4
  let g4 : Fld → ℝ := fun xF =>
    let C_re : ℝ := xF.C_r / xF.c_A
    let C_v : ℝ := 1 + C_re
    let C_cmax : ℝ := max (4 / Real.sqrt xF.w) (2 * C_v)
    C_cmax
  let g5 : Fld → ℝ := fun xF =>
    let C_ward : ℝ := gs0_0 xF
    let t_ward : ℝ := gs0_2 xF
    let P_min : ℝ := Real.sqrt (min xF.q xF.w) * (xF.c_r / xF.C_A)
    let C_re : ℝ := xF.C_r / xF.c_A
    let C_v : ℝ := 1 + C_re
    let C_W : ℝ := C_pre + C_re
    let t_K : ℝ := 1 / (2 * C_pre ^ 2)
    let t_D : ℝ := (P_min / (2 * C_ward)) ^ (1 / Freedman.aStarPar)
    let t_v : ℝ := 1 / (2 * C_v * C_W + 1) ^ 2
    let t_c : ℝ := min (min t_ward t_K) (min t_D t_v)
    t_c
  let g6 : Fld → ℝ := fun xF =>
    let lam_c : ℝ := min (1 / (4 * (xF.C_r + C_pre))) 1
    lam_c
  refine ⟨g0, g1, g2, g3, g4, g5, g6, fun P => ?_⟩
  obtain ⟨C_ward, C_cross, t_ward, hE0, hCw, _, htw, htw_half, hward⟩ := hu0 P
  have hC_pos : 0 < C_pre := lt_of_lt_of_le zero_lt_one hC_pre
  have hCA : 0 < P.C_A := lt_of_lt_of_le P.hcA_pos P.hcA_le
  have hCr : 0 < P.C_r := lt_of_lt_of_le P.hcr_pos P.hcr_le
  let P_min : ℝ := Real.sqrt (min P.q P.w) * (P.c_r / P.C_A)
  have hPmin_pos : 0 < P_min := mul_pos (Real.sqrt_pos.mpr (lt_min P.hq0 P.hw_pos)) (div_pos P.hcr_pos hCA)
  let C_re : ℝ := P.C_r / P.c_A; let C_v : ℝ := 1 + C_re; let C_W : ℝ := C_pre + C_re
  let C_c1 : ℝ := max (2 * C_pre) (C_pre + C_re ^ 2 * C_W + 2 * C_v ^ 3 * C_W ^ 2)
  let C_c2 : ℝ := max (24 * C_pre) (C_re ^ 2 + 12 * C_v ^ 3 * C_W)
  let C_c4 : ℝ := max (64 / P.w) (16 * C_v ^ 4)
  let C_cmax : ℝ := max (4 / Real.sqrt P.w) (2 * C_v)
  let t_K : ℝ := 1 / (2 * C_pre ^ 2)
  let t_D : ℝ := (P_min / (2 * C_ward)) ^ (1 / Freedman.aStarPar)
  let t_v : ℝ := 1 / (2 * C_v * C_W + 1) ^ 2
  let t_c : ℝ := min (min t_ward t_K) (min t_D t_v)
  let lam_c : ℝ := min (1 / (4 * (P.C_r + C_pre))) 1
  have htc_pos : 0 < t_c := by
    have ha : 0 < Freedman.aStarPar := by unfold Freedman.aStarPar Freedman.sPar; norm_num
    have hP0 := P.hcA_pos; have := P.hw_pos
    exact lt_min (lt_min htw (by positivity)) (lt_min (Real.rpow_pos_of_pos (by positivity) _) (by positivity))
  have hlc_pos : 0 < lam_c := lt_min (by positivity) zero_lt_one
  refine ⟨C_ward, C_c1, C_c2, C_c4, C_cmax, t_c, lam_c,
    (by obtain ⟨rfl, rfl, rfl⟩ := hE0; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩), hCw,
    lt_of_lt_of_le (by positivity) (le_max_left _ _), lt_of_lt_of_le (by positivity) (le_max_left _ _),
    lt_of_lt_of_le (div_pos (by norm_num) P.hw_pos) (le_max_left _ _),
    lt_of_lt_of_le (div_pos (by norm_num) (Real.sqrt_pos.mpr P.hw_pos)) (le_max_left _ _),
    htc_pos, (min_le_left _ _).trans ((min_le_left _ _).trans htw_half), hlc_pos, min_le_right _ _, ?_⟩
  intro _ H s l T A_pass st hpre ht_le hlam_le x hx_rem hx_act hx_tile hx_Q0 p_bit T0 K0 F0 P0 P_min' D_xx
  have ht_pos := T.t_pos; have ht_ward : T.t ≤ t_ward := ht_le.trans ((min_le_left _ _).trans (min_le_left _ _))
  have ht1 : T.t ≤ 1 := (ht_ward.trans htw_half).trans (by norm_num)
  have hta_le : T.t ^ Freedman.aStarPar ≤ P_min / (2 * C_ward) := by
    have h1 := Real.rpow_le_rpow ht_pos.le (ht_le.trans ((min_le_right _ _).trans (min_le_left _ _)))
      (by unfold Freedman.aStarPar Freedman.sPar; norm_num : (0 : ℝ) ≤ Freedman.aStarPar)
    have ha_ne : Freedman.aStarPar ≠ 0 := by unfold Freedman.aStarPar Freedman.sPar; norm_num
    dsimp only [t_D] at h1; rwa [← Real.rpow_mul (by positivity : 0 ≤ P_min / (2 * C_ward)), one_div_mul_cancel ha_ne, Real.rpow_one] at h1
  have hm_bit : tilePortMass2 T st p_bit = P.w := by
    unfold tilePortMass2; rw [portSite_bitPortOf, portIsBit_bitPortOf]; simp [hx_act, hx_rem]
  have hP_bit_ge : P_min ≤ P0 p_bit := (tilePrestate_portP_pos_of_T_ne hpre).2.1 p_bit (by rw [hm_bit]; exact P.hw_pos.ne')
  have hK_bd : ‖K0 p_bit p_bit‖ ≤ 1 / 2 ∧ 1 - K0 p_bit p_bit ≠ 0 ∧
      ‖(1 - K0 p_bit p_bit)⁻¹ - 1‖ ≤ 2 * C_pre ^ 2 * T.t ∧ ‖(1 - K0 p_bit p_bit)⁻¹‖ ≤ 2 := by
    have hK_le : ‖K0 p_bit p_bit‖ ≤ C_pre ^ 2 * T.t := by
      simpa [K0, TrialUpdates.entryK, TrialUpdates.entryF] using (tilePrestate_portT_entry_row_fourth hpre ht1).1 p_bit p_bit
    have hK_half : ‖K0 p_bit p_bit‖ ≤ 1 / 2 := hK_le.trans (by
      have h1 : T.t ≤ 1 / (2 * C_pre ^ 2) := ht_le.trans ((min_le_left _ _).trans (min_le_right _ _))
      have h2 := mul_le_mul_of_nonneg_left h1 (sq_nonneg C_pre)
      rwa [show C_pre ^ 2 * (1 / (2 * C_pre ^ 2)) = 1 / 2 by field_simp [hC_pos.ne']] at h2)
    have h1K : 1 / 2 ≤ ‖1 - K0 p_bit p_bit‖ := by
      have := norm_sub_norm_le (1 : ℂ) (K0 p_bit p_bit); rw [norm_one] at this; linarith
    have hne : 1 - K0 p_bit p_bit ≠ 0 := norm_pos_iff.mp (by linarith)
    have hdiff : (1 - K0 p_bit p_bit)⁻¹ - 1 = K0 p_bit p_bit / (1 - K0 p_bit p_bit) := by field_simp [hne]; ring
    have hinv_diff : ‖(1 - K0 p_bit p_bit)⁻¹ - 1‖ ≤ 2 * C_pre ^ 2 * T.t := by
      rw [hdiff, norm_div]
      calc ‖K0 p_bit p_bit‖ / ‖1 - K0 p_bit p_bit‖ ≤ (C_pre ^ 2 * T.t) / (1 / 2) :=
            div_le_div₀ (by positivity) hK_le (by norm_num) h1K
        _ = 2 * C_pre ^ 2 * T.t := by ring
    have hinv_le : ‖(1 - K0 p_bit p_bit)⁻¹‖ ≤ 2 := by
      rw [norm_inv]; exact (inv_anti₀ (by norm_num) h1K).trans_eq (by norm_num)
    exact ⟨hK_half, hne, hinv_diff, hinv_le⟩
  have hD_bd : P_min ^ 2 / 2 ≤ D_xx ∧ D_xx ≠ 0 ∧
      |P0 p_bit ^ 2 / D_xx - 1| ≤ (2 * C_ward / P_min) * T.t ^ Freedman.aStarPar ∧ |P0 p_bit ^ 2 / D_xx| ≤ 2 := by
    have hw := (hward hpre ht_ward p_bit (by rw [hm_bit]; exact P.hw_pos) (fun y hy => by
      rw [portSite_bitPortOf]; linarith [hpre.hQ0_buffer x hx_tile y hy, Real.rpow_pos_of_pos ht_pos (-5 : ℝ)])).1
    set S_q := ∑ q ∈ Finset.univ.erase p_bit, P0 q * F0 p_bit q
    have hD_eq : D_xx = P0 p_bit * S_q := by
      dsimp only [D_xx, S_q]; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
    have hCw_half : C_ward * T.t ^ Freedman.aStarPar ≤ P_min / 2 := by
      have := mul_le_mul_of_nonneg_left hta_le hCw.le
      rwa [show C_ward * (P_min / (2 * C_ward)) = P_min / 2 by field_simp [hCw.ne']] at this
    have hSq_ge : P0 p_bit / 2 ≤ S_q := by have h1 := (abs_le.mp hw).1; linarith
    have hSq_pos : 0 < S_q := by linarith
    have hD_ge : P_min ^ 2 / 2 ≤ D_xx := by
      rw [hD_eq]; nlinarith [mul_le_mul hP_bit_ge hP_bit_ge hPmin_pos.le (by linarith)]
    have hD_ne : D_xx ≠ 0 := by have := sq_pos_of_pos hPmin_pos; linarith
    have hrat : P0 p_bit ^ 2 / D_xx - 1 = (P0 p_bit - S_q) / S_q := by
      rw [hD_eq]; have hPne : P0 p_bit ≠ 0 := by linarith
      field_simp [hPne, hSq_pos.ne']
    have hrat_bd : |P0 p_bit ^ 2 / D_xx - 1| ≤ (2 * C_ward / P_min) * T.t ^ Freedman.aStarPar := by
      rw [hrat, abs_div, abs_sub_comm, abs_of_pos hSq_pos]
      calc |S_q - P0 p_bit| / S_q ≤ (C_ward * T.t ^ Freedman.aStarPar) / (P_min / 2) :=
            div_le_div₀ (by positivity) hw (by positivity) (by linarith)
        _ = (2 * C_ward / P_min) * T.t ^ Freedman.aStarPar := by ring
    have hrat_le2 : |P0 p_bit ^ 2 / D_xx| ≤ 2 := by
      have h1 : (2 * C_ward / P_min) * T.t ^ Freedman.aStarPar ≤ 1 := by
        have := mul_le_mul_of_nonneg_left hta_le (show 0 ≤ 2 * C_ward / P_min by positivity)
        rwa [show 2 * C_ward / P_min * (P_min / (2 * C_ward)) = 1 by field_simp [hCw.ne', hPmin_pos.ne']] at this
      have := abs_sub_abs_le_abs_sub (P0 p_bit ^ 2 / D_xx) 1; rw [abs_one] at this; linarith
    exact ⟨hD_ge, hD_ne, hrat_bd, hrat_le2⟩
  have htv : Real.sqrt T.t ≤ 1 / (2 * C_v * C_W + 1) := by
    have h1 := Real.sqrt_le_sqrt (ht_le.trans ((min_le_right _ _).trans (min_le_right _ _)))
    have hpos : 0 < 2 * C_v * C_W + 1 := by have := P.hcA_pos; positivity
    dsimp only [t_v] at h1; rwa [Real.sqrt_div zero_le_one, Real.sqrt_one, Real.sqrt_sq hpos.le] at h1
  exact ⟨hK_bd, hD_bd,
    fun haux_or => tile_aux_c_moments hC_pre hpre ht1 htv (le_max_right _ _) (le_max_right _ _) (le_max_right _ _) (le_max_right _ _) hx_rem hx_act haux_or,
    fun ⟨hcoup, _⟩ => tile_coupled_c_moments hC_pre hpre ht1 (hlam_le.trans (min_le_left _ _)) (le_max_left _ _) (le_max_left _ _) (le_max_left _ _) (le_max_left _ _) hx_rem hx_act hcoup⟩

set_option maxHeartbeats 800000 in
theorem cascade_port_bounds_u (B_cap : ℕ) (hB : 100 ≤ B_cap)
    (C_pre A_pass : ℝ) (hC_pre : 1 ≤ C_pre) (hA_pass : 1 ≤ A_pass) :
    ∃ (g0 g1 g2 g3 : Fld → ℝ), ∀ (P : ScaleParams), ∃ (C_B C_casc t_casc lam_casc : ℝ),
      (C_B = g0 (fld P) ∧ C_casc = g1 (fld P) ∧ t_casc = g2 (fld P) ∧ lam_casc = g3 (fld P)) ∧
      0 < C_B ∧ 0 < C_casc ∧ 0 < t_casc ∧ t_casc ≤ 1 / 2 ∧ 0 < lam_casc ∧ lam_casc ≤ 1 ∧
      ∀ [PassFam] {H : HorizonConfig P} {s l : ℕ} {T : TileConfig P H s l} {st : TileExecState P H T},
        TilePrestateCondKI P H T (KP T) A_pass C_pre st → T.B_cap ≤ B_cap → T.t ≤ t_casc → H.lam ≤ lam_casc →
        T.isLate = true → 1 ≤ s → T.allAux = false →
        ∀ {x : Torus3D H.L} {ω' : TileOmega P H T},
          x ∈ st.remSlots → x ∈ st.curSt.activeSet → (st.curSt.site x).kind = .coupled →
          x ∈ T.Q_tile → (hx_Q0 : x ∈ T.Q_0) →
          (∀ z ∈ (bfsCascade T.B_cap T.R0 (st.curSt.activeSet \ st.curSt.pendingSet) st.savedSign (omegaFinalSign T st.savedSign ω') x).marked,
            ∀ i ∈ st.curSt.activeSet \ (bfsCascade T.B_cap T.R0 (st.curSt.activeSet \ st.curSt.pendingSet) st.savedSign (omegaFinalSign T st.savedSign ω') x).queried,
              T.R0 < ResetGeom.torusLinfDist H.L z i) →
          let elig := st.curSt.activeSet \ st.curSt.pendingSet
          let finSign := omegaFinalSign T st.savedSign ω'
          let cs := bfsCascade T.B_cap T.R0 elig st.savedSign finSign x
          cs.aborted = false →
          let Z := cs.queried
          let dZ : Torus3D H.L → ℂ := fun z =>
            if z ∈ Z then ((P.σ * Anderson3D.signVal (finSign z) : ℝ) : ℂ) - tilePhysDiag T st z else 0
          let siteNew : Torus3D H.L → SiteData := fun i =>
            if i ∈ Z then { (st.curSt.site i) with kind := .terminal, a := P.σ * Anderson3D.signVal (finSign i), clockIdx := H.m }
            else st.curSt.site i
          let V_Z : Finset (PortIdx T) := Finset.univ.filter fun p : PortIdx T => portSite T p ∈ Z ∧ 0 < tilePortMass2 T st p
          ∀ (preNext : TileExecState P H T),
            preNext.curSt = { st.curSt with site := siteNew } →
            preNext.portMass = (fun i => if i ∈ Z then 0 else st.portMass i) →
            preNext.sqrtA = st.sqrtA →
            preNext.fullG = woodburyUpdateRes st.fullG Z dZ →
            (∀ i : Torus3D H.L, i ≠ x → (i ∈ preNext.remSlots ↔ i ∈ st.remSlots)) →
            ∃ (rep : Torus3D H.L → PortIdx T) (C_port : {z // z ∈ Z} → {z // z ∈ Z} → ℂ),
              (x ∈ Z ∧ Z ⊆ st.curSt.activeSet ∧ Z ⊆ T.Q_0 ∧ cs.marked ⊆ Z ∧ cs.marked.card ≤ B_cap ∧
                (Z.card : ℝ) ≤ C_B * T.t ^ (-3 * Freedman.uPar) ∧ (V_Z.card : ℝ) ≤ 2 * C_B * T.t ^ (-3 * Freedman.uPar)) ∧
              (rep x = bitPortOf T x hx_Q0 ∧ ∀ z ∈ Z, portSite T (rep z) = z ∧ rep z ∈ V_Z) ∧
              ((∀ u : PortIdx T, (0 < tilePortMass2 T preNext u ∧ u ∉ V_Z) ↔ (0 < tilePortMass2 T st u ∧ portSite T u ∈ st.curSt.activeSet \ Z)) ∧
               (∀ u : PortIdx T, 0 < tilePortMass2 T preNext u → u ∉ V_Z →
                 tilePortMass2 T preNext u = tilePortMass2 T st u ∧ tilePortP T preNext u = tilePortP T st u) ∧
               (∀ a b : PortIdx T, 0 < tilePortMass2 T preNext a → 0 < tilePortMass2 T preNext b → a ∉ V_Z → b ∉ V_Z →
                 tilePortT T preNext a b - tilePortT T st a b =
                   -∑ z : {z // z ∈ Z}, ∑ z' : {z // z ∈ Z}, C_port z z' * tilePortT T st a (rep z.1) * tilePortT T st (rep z'.1) b) ∧
                preNext.fullGᵀ = preNext.fullG ∧
                (∀ z z' : {z // z ∈ Z}, C_port z' z = C_port z z')) ∧
              ((∀ z z' : {z // z ∈ Z}, ‖C_port z z'‖ ≤ C_casc * (H.lam / Real.sqrt T.t)) ∧
               (∀ z z' : {z // z ∈ Z}, (z.1 ∉ cs.marked ∨ z'.1 ∉ cs.marked) → ‖C_port z z'‖ ≤ C_casc) ∧
               ((cs.marked = {x} ∧ finSign x = !(st.savedSign x) ∧ ∀ z ∈ Z, z ≠ x → finSign z = st.savedSign z) →
                 ∀ hxZ : x ∈ Z,
                   let Δt := (coupledSlotUpdate P H s (st.curSt.site x) (st.savedSign x) true).2.2.1
                   let c_id_true : ℂ := ((Δt : ℂ) / (1 + (Δt : ℂ) * tileDiagU T st x)) / ((Real.sqrt (P.w * T.t) : ℝ) : ℂ)
                   ‖C_port ⟨x, hxZ⟩ ⟨x, hxZ⟩ - c_id_true‖ ≤ C_casc * (Z.card : ℝ))) ∧
              ((∀ u : PortIdx T, portSite T u ∈ st.curSt.activeSet \ Z → ∀ z ∈ cs.marked,
                  ‖tilePortT T st u (rep z)‖ ≤ C_pre * Real.sqrt T.t * T.t ^ (Freedman.betaPar * Freedman.uPar)) ∧
               (let MK : Matrix {v // v ∈ V_Z} {v // v ∈ V_Z} ℂ := 1 - Matrix.of fun u v : {v // v ∈ V_Z} => TrialUpdates.entryK (tilePortT T st) u.1 v.1
                MK * MK⁻¹ = 1 ∧ ∀ a b : {v // v ∈ V_Z}, ‖MK⁻¹ a b‖ ≤ 2) ∧
               (let w0 : PortIdx T → PortIdx T → ℝ := fun a b => tilePortP T st a * tilePortP T st b * TrialUpdates.entryF (tilePortT T st) a b
                let MD : Matrix {v // v ∈ V_Z} {v // v ∈ V_Z} ℝ := fun u v : {v // v ∈ V_Z} => TrialUpdates.graphLaplacian w0 u.1 v.1
                let P_min := Real.sqrt (min P.q P.w) * (P.c_r / P.C_A)
                MD * MD⁻¹ = 1 ∧ ∀ a b : {v // v ∈ V_Z}, |MD⁻¹ a b| ≤ 4 / P_min ^ 2)) := by
  obtain ⟨gs0_0, _, gs0_2, hu0⟩ := port_ward_local_u C_pre hC_pre
  obtain ⟨_, _, _, _, _, gs1_5, gs1_6, hu1⟩ := single_slot_c_moments_u C_pre hC_pre
  let g0 : Fld → ℝ := fun _ =>
    let C_B : ℝ := (4 * (B_cap : ℝ) + 5) ^ 3
    C_B
  let g1 : Fld → ℝ := fun xF =>
    let C_casc : ℝ := (4 / (xF.c_A * Real.sqrt (min xF.q xF.w))) * (2 + C_pre + 2 * xF.C_r)
    C_casc
  let g2 : Fld → ℝ := fun xF =>
    let C_ward : ℝ := gs0_0 xF
    let t_ward : ℝ := gs0_2 xF
    let t_c : ℝ := gs1_5 xF
    let P_min : ℝ := Real.sqrt (min xF.q xF.w) * (xF.c_r / xF.C_A)
    let P_max : ℝ := xF.C_r / xF.c_A
    let C_B : ℝ := (4 * (B_cap : ℝ) + 5) ^ 3
    let t_q0 : ℝ := (1 / (12 * ((B_cap : ℝ) + 1))) ^ (1 / (5 - Freedman.uPar))
    let t_dz : ℝ := (1 / (8 * A_pass * C_B * (1 + C_pre + xF.C_r))) ^ (1 / ((1 / 2 : ℝ) - 3 * Freedman.uPar))
    let t_K : ℝ := min (1 / (4 * C_pre ^ 2)) ((1 / (8 * C_B * C_pre ^ 2)) ^ (1 / (1 - 3 * Freedman.uPar)))
    let t_D : ℝ := min ((P_min / (2 * C_ward)) ^ (1 / Freedman.aStarPar)) ((P_min ^ 2 / (8 * C_B * P_max ^ 2 * C_pre ^ 2)) ^ (1 / (1 - 3 * Freedman.uPar)))
    let t_casc : ℝ := min (min (min t_ward t_c) (min t_q0 t_dz)) (min t_K t_D)
    t_casc
  let g3 : Fld → ℝ := fun xF =>
    let lam_c : ℝ := gs1_6 xF
    let lam_casc : ℝ := min lam_c (min (1 / (8 * A_pass * (B_cap : ℝ) * (2 + C_pre + xF.C_r))) (1 / (16 * A_pass * xF.C_A)))
    lam_casc
  refine ⟨g0, g1, g2, g3, fun P => ?_⟩
  obtain ⟨C_ward, _, t_ward, hE0, hCw, _, htw, htw_half, hward⟩ := hu0 P
  obtain ⟨_, _, _, _, _, t_c, lam_c, hE1, _, _, _, _, _, htc_pos, htc_half, hlc_pos, hlc_le1, hcm_all⟩ := hu1 P
  have hC_pos : 0 < C_pre := lt_of_lt_of_le zero_lt_one hC_pre
  have hA_pos : 0 < A_pass := lt_of_lt_of_le zero_lt_one hA_pass
  have hCA : 0 < P.C_A := lt_of_lt_of_le P.hcA_pos P.hcA_le
  have hCr : 0 < P.C_r := lt_of_lt_of_le P.hcr_pos P.hcr_le
  have hmqw : 0 < min P.q P.w := lt_min P.hq0 P.hw_pos
  let P_min : ℝ := Real.sqrt (min P.q P.w) * (P.c_r / P.C_A)
  let P_max : ℝ := P.C_r / P.c_A
  have hPmin_pos : 0 < P_min := mul_pos (Real.sqrt_pos.mpr hmqw) (div_pos P.hcr_pos hCA)
  have hPmax_pos : 0 < P_max := div_pos hCr P.hcA_pos
  let C_B : ℝ := (4 * (B_cap : ℝ) + 5) ^ 3
  let C_casc : ℝ := (4 / (P.c_A * Real.sqrt (min P.q P.w))) * (2 + C_pre + 2 * P.C_r)
  let t_q0 : ℝ := (1 / (12 * ((B_cap : ℝ) + 1))) ^ (1 / (5 - Freedman.uPar))
  let t_dz : ℝ := (1 / (8 * A_pass * C_B * (1 + C_pre + P.C_r))) ^ (1 / ((1 / 2 : ℝ) - 3 * Freedman.uPar))
  let t_K : ℝ := min (1 / (4 * C_pre ^ 2)) ((1 / (8 * C_B * C_pre ^ 2)) ^ (1 / (1 - 3 * Freedman.uPar)))
  let t_D : ℝ := min ((P_min / (2 * C_ward)) ^ (1 / Freedman.aStarPar))
    ((P_min ^ 2 / (8 * C_B * P_max ^ 2 * C_pre ^ 2)) ^ (1 / (1 - 3 * Freedman.uPar)))
  let t_casc : ℝ := min (min (min t_ward t_c) (min t_q0 t_dz)) (min t_K t_D)
  let lam_casc : ℝ := min lam_c (min (1 / (8 * A_pass * (B_cap : ℝ) * (2 + C_pre + P.C_r))) (1 / (16 * A_pass * P.C_A)))
  have hCB_pos : 0 < C_B := by positivity
  have hCc_pos : 0 < C_casc := mul_pos (div_pos (by norm_num) (mul_pos P.hcA_pos (Real.sqrt_pos.mpr hmqw))) (by linarith)
  have ht_casc_pos : 0 < t_casc := by
    have hB_pos : (0 : ℝ) < (B_cap : ℝ) := by exact_mod_cast (by omega : 0 < B_cap)
    have h1 : 0 < t_q0 := Real.rpow_pos_of_pos (by positivity) _
    have h2 : 0 < t_dz := Real.rpow_pos_of_pos (by positivity) _
    have h3 : 0 < t_K := lt_min (by positivity) (Real.rpow_pos_of_pos (by positivity) _)
    have h4 : 0 < t_D := lt_min (Real.rpow_pos_of_pos (by positivity) _) (Real.rpow_pos_of_pos (by positivity) _)
    exact lt_min (lt_min (lt_min htw htc_pos) (lt_min h1 h2)) (lt_min h3 h4)
  have hlam_casc_pos : 0 < lam_casc := by
    have hB_pos : (0 : ℝ) < (B_cap : ℝ) := by exact_mod_cast (by omega : 0 < B_cap)
    exact lt_min hlc_pos (lt_min (by positivity) (by positivity))
  refine ⟨C_B, C_casc, t_casc, lam_casc,
    (by obtain ⟨rfl, rfl, rfl⟩ := hE0; obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hE1; exact ⟨rfl, rfl, rfl, rfl⟩), hCB_pos, hCc_pos, ht_casc_pos,
    (min_le_left _ _).trans ((min_le_left _ _).trans ((min_le_left _ _).trans htw_half)),
    hlam_casc_pos, (min_le_left _ _).trans hlc_le1, ?_⟩
  intro _ H s l T st hpre hB_le ht_le hlam_le hlate hs1 hallAux x ω' hx_rem hx_act hx_coup hx_tile hx_Q0 hguard elig finSign cs hab Z dZ siteNew V_Z preNext hpre_st hpre_pm hpre_sqA hpre_G hpre_rem
  have ht_pos := T.t_pos; have ht_ward : T.t ≤ t_ward := ht_le.trans ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
  have ht_c : T.t ≤ t_c := ht_le.trans ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
  have ht1 : T.t ≤ 1 := (ht_ward.trans htw_half).trans (by norm_num)
  have hlam_c : H.lam ≤ lam_c := hlam_le.trans (min_le_left _ _)
  have hB_r : (T.B_cap : ℝ) ≤ (B_cap : ℝ) := by exact_mod_cast hB_le
  have hB1 : 1 ≤ T.B_cap := by have := T.hB_ge; omega
  have hbi := bfsCascade_invariants T.B_cap T.R0 hB1 elig st.savedSign finSign x
  have hru := bfsCascade_root_and_unmarked T.B_cap T.R0 elig st.savedSign finSign x
  have hxZ : x ∈ Z := hru.2.1
  have hZ_act : Z ⊆ st.curSt.activeSet := fun z hz => (hbi.1 z hz).elim (fun h => h ▸ hx_act) (fun h => (Finset.mem_sdiff.mp h).1)
  have hZ_K0 : Z ⊆ T.K_0 := fun z hz => (T.hU_cascade_closed x hx_tile z (by simpa [TileConfig.R0, TileConfig.t] using hbi.2.1 z hz)).2
  have hmk_card : cs.marked.card ≤ B_cap := (hbi.2.2.2.1 hab).1.trans hB_le
  have hR0_le : (T.R0 : ℝ) ≤ 2 * T.t ^ (-Freedman.uPar) := by
    have hge1 : (1 : ℝ) ≤ T.t ^ (-Freedman.uPar) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos ht_pos ht1 (by unfold Freedman.uPar; norm_num)
    have hcl : (T.R0 : ℝ) < T.t ^ (-Freedman.uPar) + 1 := Nat.ceil_lt_add_one (Real.rpow_nonneg ht_pos.le _)
    linarith
  have hZ_card : (Z.card : ℝ) ≤ C_B * T.t ^ (-3 * Freedman.uPar) := by
    have hge1 : (1 : ℝ) ≤ T.t ^ (-Freedman.uPar) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos ht_pos ht1 (by unfold Freedman.uPar; norm_num)
    have hlin : (2 * ((T.B_cap + 1) * T.R0) + 1 : ℝ) ≤ (4 * (B_cap : ℝ) + 5) * T.t ^ (-Freedman.uPar) := by nlinarith
    have hc : (Z.card : ℝ) ≤ (2 * ((T.B_cap + 1) * T.R0) + 1 : ℝ) ^ 3 := by exact_mod_cast hbi.2.2.2.2
    calc (Z.card : ℝ) ≤ ((4 * (B_cap : ℝ) + 5) * T.t ^ (-Freedman.uPar)) ^ 3 := hc.trans (pow_le_pow_left₀ (by positivity) hlin 3)
      _ = C_B * (T.t ^ (-Freedman.uPar)) ^ 3 := by rw [mul_pow]
      _ = C_B * T.t ^ (-3 * Freedman.uPar) := by rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul ht_pos.le]; congr 2; push_cast; ring
  have hVZ_card : (V_Z.card : ℝ) ≤ 2 * C_B * T.t ^ (-3 * Freedman.uPar) := by
    have hsub : V_Z ⊆ Z.biUnion (fun z => Finset.univ.filter fun p : PortIdx T => portSite T p = z) := fun p hp =>
      Finset.mem_biUnion.mpr ⟨portSite T p, (Finset.mem_filter.mp hp).2.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
    have hc : V_Z.card ≤ 2 * Z.card := by
      calc V_Z.card ≤ (Z.biUnion (fun z => Finset.univ.filter fun p : PortIdx T => portSite T p = z)).card := Finset.card_le_card hsub
        _ ≤ ∑ z ∈ Z, (Finset.univ.filter fun p : PortIdx T => portSite T p = z).card := Finset.card_biUnion_le
        _ ≤ ∑ _z ∈ Z, 2 := Finset.sum_le_sum fun z _ => portSite_fiber_card_le_two T z
        _ = 2 * Z.card := by simp [mul_comm]
    have hcr : (V_Z.card : ℝ) ≤ 2 * (Z.card : ℝ) := by exact_mod_cast hc
    linarith
  have hZ_buf : ∀ z ∈ Z, (ResetGeom.torusL1Dist H.L x z : ℝ) ≤ (1 / 2 : ℝ) * T.t ^ (-5 : ℝ) := fun z hz => by
    have h1 : (ResetGeom.torusL1Dist H.L x z : ℝ) ≤ 3 * (((T.B_cap + 1) * T.R0 : ℕ) : ℝ) := by
      exact_mod_cast (torusL1Dist_le_three_linf_and_tri x z z).1.trans (Nat.mul_le_mul_left 3 (hbi.2.1 z hz))
    have h2 : 3 * (((T.B_cap + 1) * T.R0 : ℕ) : ℝ) ≤ 6 * ((B_cap : ℝ) + 1) * T.t ^ (-Freedman.uPar) := by
      push_cast; nlinarith [hR0_le, hB_r]
    have h3 : T.t ^ (5 - Freedman.uPar) ≤ 1 / (12 * ((B_cap : ℝ) + 1)) := by
      have hp := Real.rpow_le_rpow ht_pos.le (ht_le.trans ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
        (by unfold Freedman.uPar; norm_num : (0 : ℝ) ≤ 5 - Freedman.uPar)
      dsimp only [t_q0] at hp
      rwa [← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 1 / (12 * ((B_cap : ℝ) + 1))),
        one_div_mul_cancel (by unfold Freedman.uPar; norm_num), Real.rpow_one] at hp
    have hmul : T.t ^ (-Freedman.uPar) = T.t ^ (5 - Freedman.uPar) * T.t ^ (-5 : ℝ) := by rw [← Real.rpow_add ht_pos]; congr 1; ring
    have h4 : 6 * ((B_cap : ℝ) + 1) * T.t ^ (5 - Freedman.uPar) ≤ 1 / 2 := by
      have hpos : (0 : ℝ) < 12 * ((B_cap : ℝ) + 1) := by positivity
      calc 6 * ((B_cap : ℝ) + 1) * T.t ^ (5 - Freedman.uPar)
          ≤ 6 * ((B_cap : ℝ) + 1) * (1 / (12 * ((B_cap : ℝ) + 1))) := mul_le_mul_of_nonneg_left h3 (by positivity)
        _ = 1 / 2 := by field_simp [hpos.ne']; ring
    calc (ResetGeom.torusL1Dist H.L x z : ℝ) ≤ 6 * ((B_cap : ℝ) + 1) * T.t ^ (-Freedman.uPar) := h1.trans h2
      _ = (6 * ((B_cap : ℝ) + 1) * T.t ^ (5 - Freedman.uPar)) * T.t ^ (-5 : ℝ) := by rw [hmul]; ring
      _ ≤ (1 / 2 : ℝ) * T.t ^ (-5 : ℝ) := mul_le_mul_of_nonneg_right h4 (Real.rpow_nonneg ht_pos.le _)
  have hZ_Q0 : Z ⊆ T.Q_0 := fun z hz => by
    by_contra hnot
    have hge := hpre.hQ0_buffer x hx_tile z hnot
    linarith [hZ_buf z hz, Real.rpow_pos_of_pos ht_pos (-5 : ℝ)]
  have hZ_far_Q0 : ∀ z ∈ Z, ∀ y : Torus3D H.L, y ∉ T.Q_0 → (1 / 2 : ℝ) * T.t ^ (-5 : ℝ) ≤ (ResetGeom.torusL1Dist H.L z y : ℝ) := fun z hz y hy => by
    have htri : (ResetGeom.torusL1Dist H.L x y : ℝ) ≤ (ResetGeom.torusL1Dist H.L x z : ℝ) + (ResetGeom.torusL1Dist H.L z y : ℝ) := by
      exact_mod_cast (torusL1Dist_le_three_linf_and_tri x z y).2
    linarith [hpre.hQ0_buffer x hx_tile y hy, hZ_buf z hz]
  -- Pointwise dZ bounds and Neumann condition via helper
  have ht_dz_le : T.t ^ ((1 / 2 : ℝ) - 3 * Freedman.uPar) ≤ 1 / (8 * A_pass * C_B * (1 + C_pre + P.C_r)) := by
    have hp := Real.rpow_le_rpow ht_pos.le (ht_le.trans ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
      (by unfold Freedman.uPar; norm_num : (0 : ℝ) ≤ (1 / 2 : ℝ) - 3 * Freedman.uPar)
    dsimp only [t_dz] at hp
    rwa [← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 1 / (8 * A_pass * C_B * (1 + C_pre + P.C_r))),
      one_div_mul_cancel (by unfold Freedman.uPar; norm_num), Real.rpow_one] at hp
  obtain ⟨hdZ_unm, hdZ_any, hd_sum⟩ := tile_cascade_dZ_bounds hB hC_pre hA_pass hCB_pos hpre ht1 hlate ht_dz_le
    (hlam_le.trans ((min_le_right _ _).trans (min_le_left _ _))) hZ_act
    (fun z hz => aux_not_pending_of_queried hx_coup (hbi.1 z hz)) hbi.2.2.1 hmk_card hZ_card hru.2.2
  have hsr := sigma_sub_reportMag_le H T.hs_lt
  -- Representative port map & exact Woodbury transfer
  let rep : Torus3D H.L → PortIdx T := fun z =>
    if hz : z ∈ Z then if z = x then bitPortOf T z (hZ_Q0 hz) else resPortOf T z (hZ_Q0 hz) else bitPortOf T x hx_Q0
  have hrep_x : rep x = bitPortOf T x hx_Q0 := by
    dsimp only [rep]; rw [dite_eq_left hxZ, ite_eq_left rfl]
  have hrep_prop : ∀ z ∈ Z, portSite T (rep z) = z ∧ min P.q P.w ≤ tilePortMass2 T st (rep z) := fun z hz => by
    dsimp only [rep]; rw [dite_eq_left hz]
    by_cases hzx : z = x
    · rw [ite_eq_left hzx]; subst hzx
      refine ⟨portSite_bitPortOf T z _, ?_⟩
      unfold tilePortMass2; rw [portSite_bitPortOf, portIsBit_bitPortOf]; simp only [hx_act, hx_rem, not_true_eq_false, ↓reduceIte]; exact min_le_right _ _
    · rw [ite_eq_right hzx]
      refine ⟨portSite_resPortOf T z _, ?_⟩
      unfold tilePortMass2; rw [portSite_resPortOf, portIsBit_resPortOf]
      simp only [hZ_act hz, not_true_eq_false, ↓reduceIte, Bool.false_eq_true]
      by_cases hr : z ∈ st.remSlots
      · rw [ite_eq_left hr]; exact min_le_left _ _
      · rw [ite_eq_right hr]; exact (min_le_left _ _).trans (hpre.hpm_act z (hZ_act hz)).1
  have hrep_VZ : ∀ z ∈ Z, portSite T (rep z) = z ∧ rep z ∈ V_Z := fun z hz =>
    ⟨(hrep_prop z hz).1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [(hrep_prop z hz).1]; exact hz, lt_of_lt_of_le hmqw (hrep_prop z hz).2⟩⟩
  have hact_pre : preNext.curSt.activeSet = st.curSt.activeSet \ Z := by
    ext i; simp only [GlobalStageState.activeSet, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and, hpre_st, siteNew]
    by_cases hi : i ∈ Z <;> simp [hi]
  have hsurv_pm : ∀ u : PortIdx T, portSite T u ∈ st.curSt.activeSet \ Z →
      tilePortMass2 T preNext u = tilePortMass2 T st u ∧ tilePortP T preNext u = tilePortP T st u := fun u hu => by
    obtain ⟨huA, huZ⟩ := Finset.mem_sdiff.mp hu
    have hux : portSite T u ≠ x := fun h => huZ (h ▸ hxZ)
    have hpm_eq : tilePortMass2 T preNext u = tilePortMass2 T st u := by
      simp only [tilePortMass2, hact_pre, hu, huA, hpre_pm, ite_eq_right huZ, hpre_rem _ hux, not_true_eq_false, ↓reduceIte]
    refine ⟨hpm_eq, ?_⟩
    unfold tilePortP TrialUpdates.portP tileSiteA
    rw [hpm_eq, hpre_st, hpre_pm]; simp only [siteNew, huZ, ↓reduceIte]
  have hsurv_iff : ∀ u : PortIdx T, (0 < tilePortMass2 T preNext u ∧ u ∉ V_Z) ↔
      (0 < tilePortMass2 T st u ∧ portSite T u ∈ st.curSt.activeSet \ Z) := fun u => by
    constructor
    · rintro ⟨hpos, hnV⟩
      have huA : portSite T u ∈ preNext.curSt.activeSet := by
        by_contra hna; simp [tilePortMass2, hna] at hpos
      rw [hact_pre] at huA; rw [(hsurv_pm u huA).1] at hpos; exact ⟨hpos, huA⟩
    · rintro ⟨hpos, hu⟩
      rw [← (hsurv_pm u hu).1] at hpos
      exact ⟨hpos, fun hV => (Finset.mem_sdiff.mp hu).2 (Finset.mem_filter.mp hV).2.1⟩
  have hd_sum_raw : 2 * A_pass * ∑ z : {z // z ∈ Z}, ‖((P.σ * Anderson3D.signVal (finSign z.1) : ℝ) : ℂ) - tilePhysDiag T st z.1‖ ≤ 1 / 2 := by
    simpa [dZ, ite_eq_left] using hd_sum
  have hdZ_unm_raw : ∀ z ∈ Z, z ∉ cs.marked → ‖((P.σ * Anderson3D.signVal (finSign z) : ℝ) : ℂ) - tilePhysDiag T st z‖ ≤ (1 + C_pre + P.C_r) * Real.sqrt T.t :=
    fun z hz hnm => by simpa [dZ, ite_eq_left hz] using hdZ_unm z hz hnm
  have hdZ_any_raw : ∀ z ∈ Z, ‖((P.σ * Anderson3D.signVal (finSign z) : ℝ) : ℂ) - tilePhysDiag T st z‖ ≤ (2 + C_pre + P.C_r) * H.lam :=
    fun z hz => by simpa [dZ, ite_eq_left hz] using hdZ_any z hz
  obtain ⟨hT_eq, hG'_sym, hC_sym, hC_any, hC_unm⟩ := tile_cascade_woodbury_and_C hC_pre hA_pass hpre rfl hZ_act hZ_K0 hrep_prop
    hsurv_iff hsurv_pm hpre_st hpre_pm hpre_sqA hpre_G hdZ_unm_raw hdZ_any_raw hd_sum_raw
  have hcm_x := (hcm_all hpre ht_c hlam_c hx_rem hx_act hx_tile hx_Q0).2.2.2 ⟨hx_coup, hallAux⟩
  have hCc_ge : (4 / (P.c_A * Real.sqrt P.w)) * (1 + C_pre + 2 * P.C_r) ≤ C_casc := by
    dsimp only [C_casc]
    have h1 : 4 / (P.c_A * Real.sqrt P.w) ≤ 4 / (P.c_A * Real.sqrt (min P.q P.w)) :=
      div_le_div_of_nonneg_left (by norm_num) (mul_pos P.hcA_pos (Real.sqrt_pos.mpr hmqw))
        (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (min_le_right _ _)) P.hcA_pos.le)
    exact mul_le_mul h1 (by linarith) (by linarith) (div_nonneg (by norm_num) (mul_nonneg P.hcA_pos.le (Real.sqrt_nonneg _)))
  have hmp_x : tilePortMass2 T st (rep x) = P.w := by
    rw [hrep_x]; unfold tilePortMass2; rw [portSite_bitPortOf, portIsBit_bitPortOf]; simp [hx_act, hx_rem]
  obtain ⟨hC_pert, hmk_decay⟩ := tile_cascade_pert_and_decay hC_pre hA_pass hpre ht1
    (hlam_le.trans ((min_le_right _ _).trans (min_le_right _ _))) hCc_ge hx_rem hx_act hx_coup hguard
    (hcm_x.1 true).1 (hcm_x.1 true).2 (fun z hz => (hrep_prop z hz).1) hmp_x hZ_act hZ_K0 hd_sum_raw hdZ_unm_raw
  have htK2_le : T.t ^ (1 - 3 * Freedman.uPar) ≤ 1 / (8 * C_B * C_pre ^ 2) := by
    have hp := Real.rpow_le_rpow ht_pos.le (ht_le.trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))))
      (by unfold Freedman.uPar; norm_num : (0 : ℝ) ≤ 1 - 3 * Freedman.uPar)
    rwa [← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 1 / (8 * C_B * C_pre ^ 2)),
      one_div_mul_cancel (by unfold Freedman.uPar; norm_num), Real.rpow_one] at hp
  have htD1_le : T.t ^ Freedman.aStarPar ≤ P_min / (2 * C_ward) := by
    have hp := Real.rpow_le_rpow ht_pos.le (ht_le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
      (by unfold Freedman.aStarPar Freedman.sPar; norm_num : (0 : ℝ) ≤ Freedman.aStarPar)
    rwa [← Real.rpow_mul (by positivity : (0 : ℝ) ≤ P_min / (2 * C_ward)),
      one_div_mul_cancel (by unfold Freedman.aStarPar Freedman.sPar; norm_num), Real.rpow_one] at hp
  have htD2_le : T.t ^ (1 - 3 * Freedman.uPar) ≤ P_min ^ 2 / (8 * C_B * P_max ^ 2 * C_pre ^ 2) := by
    have hp := Real.rpow_le_rpow ht_pos.le (ht_le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
      (by unfold Freedman.uPar; norm_num : (0 : ℝ) ≤ 1 - 3 * Freedman.uPar)
    rwa [← Real.rpow_mul (by positivity : (0 : ℝ) ≤ P_min ^ 2 / (8 * C_B * P_max ^ 2 * C_pre ^ 2)),
      one_div_mul_cancel (by unfold Freedman.uPar; norm_num), Real.rpow_one] at hp
  obtain ⟨hK_inv, hD_inv⟩ := tile_cascade_schur_invs hC_pre hCB_pos hCw hpre ht1 (fun u hu => (Finset.mem_filter.mp hu).2) hVZ_card
    (ht_le.trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))) htK2_le htD1_le htD2_le
    (fun u huZ hu_pos => (hward hpre ht_ward u hu_pos (hZ_far_Q0 (portSite T u) huZ)).1)
  exact ⟨rep, _, ⟨hxZ, hZ_act, hZ_Q0, hbi.2.2.1, hmk_card, hZ_card, hVZ_card⟩, ⟨hrep_x, hrep_VZ⟩,
    ⟨hsurv_iff, fun u h1 h2 => hsurv_pm u ((hsurv_iff u).mp ⟨h1, h2⟩).2, hT_eq, hG'_sym, hC_sym⟩,
    ⟨hC_any, hC_unm, hC_pert⟩, ⟨hmk_decay, hK_inv, hD_inv⟩⟩

end

end Anderson3D.OrdinaryTile.GapAPass
