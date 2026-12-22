import Anderson3D.GapAUniformFld
import Anderson3D.GapAPassScalar2
import Anderson3D.GapAUniformSmall

/-!
# Part A: `GapAUniformSmall` for the run over a passive set

The declarations of `GapAUniformSmall` that depend on the run, on the step or on the prestate condition, for the run
`runTilePrefixK` over the passive set `KP T` of `GapAPassLaw`. The proofs are the original ones; passive
entries are taken only at sites of `KP T`. Generated from `GapAUniformSmall`.
-/

namespace Anderson3D.OrdinaryTile.GapAPass

open scoped BigOperators ENNReal NNReal Matrix ComplexOrder Matrix.Norms.L2Operator

open Filter MeasureTheory Set Topology

open Anderson3D

open Anderson3D.StageState

open AndersonTools

open Anderson3D.GapAUniform

open private rpow_le_of_le_threshold from Anderson3D.TileScalarMoments2

noncomputable section

lemma exists_tileStepSmallParams_u (B_cap : ℕ) (C_pre A_pass : ℝ)
    (hC_ge1 : 1 ≤ C_pre) (hA_ge1 : 1 ≤ A_pass) :
    ∃ (g0 g1 : Fld → ℝ), ∀ (P : ScaleParams), ∃ (t_star lam_star : ℝ),
      (t_star = g0 (fld P) ∧ lam_star = g1 (fld P)) ∧ 0 < t_star ∧ 0 < lam_star ∧
      ∀ [PassFam] {H : HorizonConfig P} {s l : ℕ} (T : TileConfig P H s l),
        T.B_cap ≤ B_cap → T.t ≤ t_star → H.lam ≤ lam_star →
        TileStepSmallParams P H T C_pre ∧
        rowMassDevConst C_pre P.c_r P.C_r P.c_A P.C_A * T.t ^ Freedman.aStarPar ≤ 1 / 2 ∧
        4 * (C_pre + 1) * T.t ^ (Freedman.deltaPar / 2) ≤ 1 ∧
        2 * ((B_cap + 1 : ℕ) : ℝ) * (T.R0 : ℝ) ≤ (1 / 2 : ℝ) * T.t ^ (-3 : ℝ) ∧
        8 * C_pre * T.t ^ (1.97 : ℝ) ≤ 1 ∧
        ((B_cap + 1 : ℕ) : ℝ) * (T.R0 : ℝ) ≤ (1 / 20 : ℝ) * (T.Ralarm : ℝ) ∧
        2 * A_pass * ((B_cap : ℝ) * (2 * H.lam + (C_pre + P.C_r) * Real.sqrt T.t) +
          (5 * ((B_cap + 1 : ℕ) : ℝ)) ^ 3 * T.t ^ (-(3 * Freedman.uPar)) * (C_pre + 1 + P.C_r) * Real.sqrt T.t) ≤ 1 / 2 ∧
        16 * ((B_cap + 1 : ℕ) : ℝ) * (3 : ℝ) ^ Freedman.betaPar * A_pass ^ 2 *
          ((B_cap : ℝ) * (2 * H.lam + (C_pre + P.C_r) * Real.sqrt T.t) +
            (5 * ((B_cap + 1 : ℕ) : ℝ)) ^ 3 * T.t ^ (-(3 * Freedman.uPar)) * (C_pre + 1 + P.C_r) * Real.sqrt T.t) < A_pass / 8 ∧
        (∀ {st : TileExecState P H T}, TilePrestateCondKI P H T (KP T) A_pass C_pre st →
          ∀ i ∈ st.curSt.activeSet,
            ∑ x ∈ st.curSt.activeSet.filter (fun x => T.t ^ (-3 : ℝ) < (ResetGeom.torusLinfDist H.L i x : ℝ)),
              (torusSpatialWeight H.L i x) ^ 2 * ‖tilePhysH T st i x‖ ^ 2 ≤ P.C_A ^ 2 * T.t ^ 4) := by
  obtain ⟨t_exp, ht_exp_pos, ht_exp_half, hfar_exp⟩ := tilePrestate_exp_tail_h_sum_le hC_ge1
  let g0 : Fld → ℝ := fun xF =>
    let M5 : ℝ := (5 * ((B_cap + 1 : ℕ) : ℝ)) ^ 3
    let C_sec : ℝ := slotGammaSecConst C_pre xF.C_r xF.c_A
    let C_dev : ℝ := rowMassDevConst C_pre xF.c_r xF.C_r xF.c_A xF.C_A
    let C_casc_K : ℝ := max ((C_pre + xF.C_r) / xF.c_A) (max (2 * A_pass) (128 * ((B_cap + 1 : ℕ) : ℝ) * (3 : ℝ) ^ Freedman.betaPar * A_pass))
    let D_target : ℝ := 1 / (4 * C_casc_K)
    let c_t_casc : ℝ := ((B_cap + 1 : ℕ) : ℝ) * (C_pre + xF.C_r) + M5 * (C_pre + 1 + xF.C_r)
    let t1 : ℝ := min t_exp ((1 / 2 : ℝ) ^ (1 / (1 - 2 * Freedman.aPar)))
    let t2 : ℝ := min ((1 / (4 * C_pre)) ^ (1 / Freedman.aStarPar)) ((1 / (2 * (1 + xF.C_r / xF.c_A) * C_pre)) ^ (2 : ℝ))
    let t3 : ℝ := min ((1 / (2 * C_sec * C_pre)) ^ (1 / Freedman.aStarPar)) ((1 / (2 * C_sec)) ^ (2 : ℝ))
    let t4 : ℝ := min ((1 / (2 * C_dev)) ^ (1 / Freedman.aStarPar)) ((1 / (4 * (C_pre + 1))) ^ (1 / (Freedman.deltaPar / 2)))
    let t5 : ℝ := min ((1 / (8 * ((B_cap + 1 : ℕ) : ℝ))) ^ (1 / (3 - Freedman.uPar))) ((1 / (8 * C_pre)) ^ (1 / (1.97 : ℝ)))
    let t6 : ℝ := min ((1 / (4 * ((B_cap + 1 : ℕ) : ℝ))) ^ (1 / (Freedman.chiPar - Freedman.uPar))) ((D_target / (2 * c_t_casc)) ^ (1 / (1 / 2 - 3 * Freedman.uPar)))
    let t_star : ℝ := min (min t1 t2) (min (min t3 t4) (min t5 t6))
    t_star
  let g1 : Fld → ℝ := fun xF =>
    let C_casc_K : ℝ := max ((C_pre + xF.C_r) / xF.c_A) (max (2 * A_pass) (128 * ((B_cap + 1 : ℕ) : ℝ) * (3 : ℝ) ^ Freedman.betaPar * A_pass))
    let c_lam : ℝ := max (2 * xF.C_r) (max (((C_pre + xF.C_r) / xF.c_A) * (4 * xF.C_A)) (2 * ((B_cap + 1 : ℕ) : ℝ) * (4 * C_casc_K)))
    let lam_star : ℝ := 1 / (4 * c_lam)
    lam_star
  refine ⟨g0, g1, fun P => ?_⟩
  have hC0 : 0 < C_pre := by linarith
  have hA0 : 0 < A_pass := by linarith
  have hcr := P.hcr_pos; have hcA := P.hcA_pos
  have hCr : 0 < P.C_r := lt_of_lt_of_le hcr P.hcr_le; have hCA : 0 < P.C_A := lt_of_lt_of_le hcA P.hcA_le
  have hB1 : (0 : ℝ) < ((B_cap + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos B_cap
  set M5 : ℝ := (5 * ((B_cap + 1 : ℕ) : ℝ)) ^ 3
  set C_sec := slotGammaSecConst C_pre P.C_r P.c_A
  set C_dev := rowMassDevConst C_pre P.c_r P.C_r P.c_A P.C_A
  have hCsec_pos : 0 < C_sec := by unfold C_sec slotGammaSecConst; positivity
  have hCdev_pos : 0 < C_dev := by unfold C_dev rowMassDevConst; positivity
  set C_casc_K : ℝ := max ((C_pre + P.C_r) / P.c_A) (max (2 * A_pass) (128 * ((B_cap + 1 : ℕ) : ℝ) * (3 : ℝ) ^ Freedman.betaPar * A_pass))
  have hCK_pos : 0 < C_casc_K := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  -- Common `D_casc` target: `C_casc_K * D_casc ≤ 1 / 4` (gives `< 1 / 2` AND `< A_pass / 8`!)
  set D_target : ℝ := 1 / (4 * C_casc_K)
  have hDt_pos : 0 < D_target := by positivity
  set c_lam : ℝ := max (2 * P.C_r) (max (((C_pre + P.C_r) / P.c_A) * (4 * P.C_A)) (2 * ((B_cap + 1 : ℕ) : ℝ) * (4 * C_casc_K)))
  have hclam_pos : 0 < c_lam := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  let lam_star : ℝ := 1 / (4 * c_lam)
  set c_t_casc : ℝ := ((B_cap + 1 : ℕ) : ℝ) * (C_pre + P.C_r) + M5 * (C_pre + 1 + P.C_r)
  have hct_pos : 0 < c_t_casc := by positivity
  let t1 : ℝ := min t_exp ((1 / 2 : ℝ) ^ (1 / (1 - 2 * Freedman.aPar)))
  let t2 : ℝ := min ((1 / (4 * C_pre)) ^ (1 / Freedman.aStarPar)) ((1 / (2 * (1 + P.C_r / P.c_A) * C_pre)) ^ (2 : ℝ))
  let t3 : ℝ := min ((1 / (2 * C_sec * C_pre)) ^ (1 / Freedman.aStarPar)) ((1 / (2 * C_sec)) ^ (2 : ℝ))
  let t4 : ℝ := min ((1 / (2 * C_dev)) ^ (1 / Freedman.aStarPar)) ((1 / (4 * (C_pre + 1))) ^ (1 / (Freedman.deltaPar / 2)))
  let t5 : ℝ := min ((1 / (8 * ((B_cap + 1 : ℕ) : ℝ))) ^ (1 / (3 - Freedman.uPar))) ((1 / (8 * C_pre)) ^ (1 / (1.97 : ℝ)))
  let t6 : ℝ := min ((1 / (4 * ((B_cap + 1 : ℕ) : ℝ))) ^ (1 / (Freedman.chiPar - Freedman.uPar)))
    ((D_target / (2 * c_t_casc)) ^ (1 / (1 / 2 - 3 * Freedman.uPar)))
  let t_star : ℝ := min (min t1 t2) (min (min t3 t4) (min t5 t6))
  have ht_star_pos : 0 < t_star := by
    have ha1 : 0 < 1 - 2 * Freedman.aPar := by unfold Freedman.aPar; norm_num
    have ha2 : 0 < Freedman.aStarPar := by unfold Freedman.aStarPar Freedman.sPar; norm_num
    have hd2 : 0 < Freedman.deltaPar / 2 := by unfold Freedman.deltaPar; norm_num
    have hu3 : 0 < 3 - Freedman.uPar := by unfold Freedman.uPar; norm_num
    have hcu : 0 < Freedman.chiPar - Freedman.uPar := by unfold Freedman.chiPar Freedman.uPar; norm_num
    have h12 : 0 < 1 / 2 - 3 * Freedman.uPar := by unfold Freedman.uPar; norm_num
    dsimp only [t_star, t1, t2, t3, t4, t5, t6]
    exact lt_min (lt_min (lt_min ht_exp_pos (Real.rpow_pos_of_pos (by norm_num) _))
        (lt_min (Real.rpow_pos_of_pos (by positivity) _) (Real.rpow_pos_of_pos (by positivity) _)))
      (lt_min (lt_min (lt_min (Real.rpow_pos_of_pos (by positivity) _) (Real.rpow_pos_of_pos (by positivity) _))
          (lt_min (Real.rpow_pos_of_pos (by positivity) _) (Real.rpow_pos_of_pos (by positivity) _)))
        (lt_min (lt_min (Real.rpow_pos_of_pos (by positivity) _) (Real.rpow_pos_of_pos (by positivity) _))
          (lt_min (Real.rpow_pos_of_pos (by positivity) _) (Real.rpow_pos_of_pos (by positivity) _))))
  refine ⟨t_star, lam_star,
    (by exact ⟨rfl, rfl⟩), ht_star_pos, by positivity, fun [PassFam] {H s l} T hB ht_le hlam_le => ?_⟩
  have ht0 := T.t_pos; have ht1 := T.t_le_one; have hlam_nn : 0 ≤ H.lam := Real.sqrt_nonneg _
  have ht_exp' : T.t ≤ t_exp := ht_le.trans ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
  have ht_half : T.t ≤ 1 / 2 := ht_exp'.trans ht_exp_half
  have ht_small : T.t ^ (1 - 2 * Freedman.aPar) ≤ 1 / 2 := by
    have h := rpow_le_of_le_threshold ht0 (by unfold Freedman.aPar; norm_num : (0 : ℝ) < 1 - 2 * Freedman.aPar) zero_lt_one (by norm_num : (0 : ℝ) < 1 / 2)
      (by simpa using ht_le.trans ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _))))
    simpa using h
  have ht_U : 2 * C_pre * T.t ^ Freedman.aStarPar ≤ 1 / 2 := by
    have h := rpow_le_of_le_threshold ht0 (by unfold Freedman.aStarPar Freedman.sPar; norm_num : (0 : ℝ) < Freedman.aStarPar) (by positivity : 0 < 2 * C_pre) (by norm_num : (0 : ℝ) < 1 / 2)
      (by convert ht_le.trans ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))) using 2; field_simp [hC0.ne']; ring)
    exact h
  have ht_aux : (1 + P.C_r / P.c_A) * C_pre * Real.sqrt T.t ≤ 1 / 2 := by
    rw [Real.sqrt_eq_rpow]
    exact rpow_le_of_le_threshold ht0 (by norm_num : (0 : ℝ) < 1 / 2) (by positivity : 0 < (1 + P.C_r / P.c_A) * C_pre) (by norm_num : (0 : ℝ) < 1 / 2)
      ((ht_le.trans ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))).trans_eq (by
        have hbase : 1 / (2 * (1 + P.C_r / P.c_A) * C_pre) = (1 / 2) / ((1 + P.C_r / P.c_A) * C_pre) := by rw [div_div]; congr 1; ring
        rw [show (1 / (1 / 2 : ℝ) : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, hbase, Real.rpow_two]))
  have ht_sec : C_sec * (C_pre * T.t ^ Freedman.aStarPar + Real.sqrt T.t) ≤ 1 := by
    have h1 := rpow_le_of_le_threshold ht0 (by unfold Freedman.aStarPar Freedman.sPar; norm_num : (0 : ℝ) < Freedman.aStarPar) (by positivity : 0 < C_sec * C_pre) (by norm_num : (0 : ℝ) < 1 / 2)
      (by convert ht_le.trans ((min_le_right _ _).trans ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))) using 2; field_simp)
    have h2 : C_sec * Real.sqrt T.t ≤ 1 / 2 := by
      rw [Real.sqrt_eq_rpow]
      exact rpow_le_of_le_threshold ht0 (by norm_num : (0 : ℝ) < 1 / 2) hCsec_pos (by norm_num : (0 : ℝ) < 1 / 2)
        ((ht_le.trans ((min_le_right _ _).trans ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _))))).trans_eq (by
          have hbase : 1 / (2 * C_sec) = (1 / 2) / C_sec := by rw [div_div]
          rw [show (1 / (1 / 2 : ℝ) : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, hbase, Real.rpow_two]))
    linarith
  have hM_dev : C_dev * T.t ^ Freedman.aStarPar ≤ 1 / 2 :=
    rpow_le_of_le_threshold ht0 (by unfold Freedman.aStarPar Freedman.sPar; norm_num : (0 : ℝ) < Freedman.aStarPar) hCdev_pos (by norm_num : (0 : ℝ) < 1 / 2)
      (by convert ht_le.trans ((min_le_right _ _).trans ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))) using 2; field_simp)
  have hMl_le1 : 4 * (C_pre + 1) * T.t ^ (Freedman.deltaPar / 2) ≤ 1 :=
    rpow_le_of_le_threshold ht0 (by unfold Freedman.deltaPar; norm_num : (0 : ℝ) < Freedman.deltaPar / 2) (by positivity : 0 < 4 * (C_pre + 1)) zero_lt_one
      (ht_le.trans ((min_le_right _ _).trans ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))))
  have hR0_le : (T.R0 : ℝ) ≤ 2 * T.t ^ (-Freedman.uPar) := by
    have hu1 : (1 : ℝ) ≤ T.t ^ (-Freedman.uPar) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos ht0 ht1 (by unfold Freedman.uPar; norm_num)
    have := Nat.ceil_lt_add_one (Real.rpow_nonneg ht0.le (-Freedman.uPar)); unfold TileConfig.R0; linarith
  have hR0_strip : 2 * ((B_cap + 1 : ℕ) : ℝ) * (T.R0 : ℝ) ≤ (1 / 2 : ℝ) * T.t ^ (-3 : ℝ) := by
    have h1 := rpow_le_of_le_threshold ht0 (by unfold Freedman.uPar; norm_num : (0 : ℝ) < 3 - Freedman.uPar) (by positivity : 0 < 8 * ((B_cap + 1 : ℕ) : ℝ)) zero_lt_one
      (ht_le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))))
    have hm := mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg ht0.le (-3 : ℝ))
    have hadd : T.t ^ (3 - Freedman.uPar) * T.t ^ (-3 : ℝ) = T.t ^ (-Freedman.uPar) := by rw [← Real.rpow_add ht0]; congr 1; ring
    have h2 : 8 * ((B_cap + 1 : ℕ) : ℝ) * T.t ^ (-Freedman.uPar) ≤ T.t ^ (-3 : ℝ) := by
      rw [mul_assoc, hadd] at hm; simpa using hm
    have h3 := mul_le_mul_of_nonneg_left hR0_le (show 0 ≤ 2 * ((B_cap + 1 : ℕ) : ℝ) by positivity); linarith
  have hCpre_exp : 8 * C_pre * T.t ^ (1.97 : ℝ) ≤ 1 :=
    rpow_le_of_le_threshold ht0 (by norm_num : (0 : ℝ) < 1.97) (by positivity : 0 < 8 * C_pre) zero_lt_one
      (ht_le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))))
  have hR0_alarm : ((B_cap + 1 : ℕ) : ℝ) * (T.R0 : ℝ) ≤ (1 / 20 : ℝ) * (T.Ralarm : ℝ) := by
    have h1 := rpow_le_of_le_threshold ht0 (by unfold Freedman.chiPar Freedman.uPar; norm_num : (0 : ℝ) < Freedman.chiPar - Freedman.uPar) (by positivity : 0 < 4 * ((B_cap + 1 : ℕ) : ℝ)) zero_lt_one
      (ht_le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))))
    have hm := mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg ht0.le (-Freedman.chiPar))
    have hadd : T.t ^ (Freedman.chiPar - Freedman.uPar) * T.t ^ (-Freedman.chiPar) = T.t ^ (-Freedman.uPar) := by rw [← Real.rpow_add ht0]; congr 1; ring
    have h2 : 4 * ((B_cap + 1 : ℕ) : ℝ) * T.t ^ (-Freedman.uPar) ≤ T.t ^ (-Freedman.chiPar) := by
      rw [mul_assoc, hadd] at hm; simpa using hm
    have hRa : 10 * T.t ^ (-Freedman.chiPar) ≤ (T.Ralarm : ℝ) := Nat.le_ceil _
    have h3 := mul_le_mul_of_nonneg_left hR0_le hB1.le; linarith
  have hclam_H : c_lam * H.lam ≤ 1 / 4 := by
    calc c_lam * H.lam ≤ c_lam * lam_star := mul_le_mul_of_nonneg_left hlam_le hclam_pos.le
      _ = 1 / 4 := by dsimp only [lam_star]; field_simp [hclam_pos.ne']
  have hlam_r : 2 * P.C_r * H.lam ≤ 1 / 2 := by
    have h1 : 2 * P.C_r ≤ c_lam := le_max_left _ _
    exact (mul_le_mul_of_nonneg_right h1 hlam_nn).trans (hclam_H.trans (by norm_num))
  have hneum_ord : ((C_pre + P.C_r) / P.c_A) * (4 * P.C_A * H.lam) ≤ 1 / 2 := by
    have h1 : ((C_pre + P.C_r) / P.c_A) * (4 * P.C_A) ≤ c_lam := le_trans (le_max_left _ _) (le_max_right _ _)
    exact ((le_of_eq (by ring)).trans (mul_le_mul_of_nonneg_right h1 hlam_nn)).trans (hclam_H.trans (by norm_num))
  have hD_small : (B_cap : ℝ) * (2 * H.lam + (C_pre + P.C_r) * Real.sqrt T.t) +
      M5 * T.t ^ (-(3 * Freedman.uPar)) * (C_pre + 1 + P.C_r) * Real.sqrt T.t ≤ D_target := by
    have hB_le : (B_cap : ℝ) ≤ ((B_cap + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ B_cap
    have hlam_part : (B_cap : ℝ) * (2 * H.lam) ≤ D_target / 2 := by
      have h1 : 2 * ((B_cap + 1 : ℕ) : ℝ) * (4 * C_casc_K) ≤ c_lam := le_trans (le_max_right _ _) (le_max_right _ _)
      have h3 : 2 * ((B_cap + 1 : ℕ) : ℝ) * H.lam ≤ D_target / 2 := by
        dsimp only [D_target]; rw [div_div, le_div_iff₀ (by positivity)]
        have hmul := mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right h1 hlam_nn).trans hclam_H) (by norm_num : (0 : ℝ) ≤ 2)
        exact ((le_of_eq (by ring)).trans hmul).trans (by norm_num)
      exact ((mul_le_mul_of_nonneg_right hB_le (by positivity : 0 ≤ 2 * H.lam)).trans_eq (by ring)).trans h3
    have ht_part : (B_cap : ℝ) * ((C_pre + P.C_r) * Real.sqrt T.t) + M5 * T.t ^ (-(3 * Freedman.uPar)) * (C_pre + 1 + P.C_r) * Real.sqrt T.t ≤ D_target / 2 := by
      have h1 := rpow_le_of_le_threshold ht0 (by unfold Freedman.uPar; norm_num : (0 : ℝ) < 1 / 2 - 3 * Freedman.uPar) hct_pos (by positivity : 0 < D_target / 2)
        (by convert ht_le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))) using 2; field_simp [hct_pos.ne'])
      have hsq1 : Real.sqrt T.t ≤ T.t ^ (1 / 2 - 3 * Freedman.uPar) := by
        rw [Real.sqrt_eq_rpow]; exact Real.rpow_le_rpow_of_exponent_ge ht0 ht1 (by unfold Freedman.uPar; norm_num)
      have hsq2 : T.t ^ (-(3 * Freedman.uPar)) * Real.sqrt T.t = T.t ^ (1 / 2 - 3 * Freedman.uPar) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_add ht0]; congr 1; ring
      have ha : (B_cap : ℝ) * ((C_pre + P.C_r) * Real.sqrt T.t) ≤ ((B_cap + 1 : ℕ) : ℝ) * (C_pre + P.C_r) * T.t ^ (1 / 2 - 3 * Freedman.uPar) :=
        (mul_le_mul hB_le (mul_le_mul_of_nonneg_left hsq1 (by positivity)) (by positivity) hB1.le).trans_eq (by ring)
      have hb : M5 * T.t ^ (-(3 * Freedman.uPar)) * (C_pre + 1 + P.C_r) * Real.sqrt T.t = M5 * (C_pre + 1 + P.C_r) * T.t ^ (1 / 2 - 3 * Freedman.uPar) := by
        rw [← hsq2]; ring
      dsimp only [c_t_casc] at h1; linarith
    linarith
  have hneum_casc : ((C_pre + P.C_r) / P.c_A) * ((T.B_cap : ℝ) * (2 * H.lam + (C_pre + P.C_r) * Real.sqrt T.t) +
      (((2 * ((T.B_cap + 1) * T.R0) + 1) ^ 3 : ℕ) : ℝ) * (C_pre + 1 + P.C_r) * Real.sqrt T.t) ≤ 1 / 2 := by
    have hB_le : (T.B_cap : ℝ) ≤ (B_cap : ℝ) := by exact_mod_cast hB
    have hB1' : ((T.B_cap + 1 : ℕ) : ℝ) ≤ ((B_cap + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ hB
    have hm_le : (((2 * ((T.B_cap + 1) * T.R0) + 1) ^ 3 : ℕ) : ℝ) ≤ M5 * T.t ^ (-(3 * Freedman.uPar)) :=
      (m_ball_rpow_le T).trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (by push_cast at hB1' ⊢; linarith) 3) (Real.rpow_nonneg ht0.le _))
    have hinner : (T.B_cap : ℝ) * (2 * H.lam + (C_pre + P.C_r) * Real.sqrt T.t) +
        (((2 * ((T.B_cap + 1) * T.R0) + 1) ^ 3 : ℕ) : ℝ) * (C_pre + 1 + P.C_r) * Real.sqrt T.t ≤ D_target :=
      (add_le_add (mul_le_mul_of_nonneg_right hB_le (by positivity))
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hm_le (by positivity)) (Real.sqrt_nonneg _))).trans hD_small
    calc _ ≤ C_casc_K * D_target := mul_le_mul (le_max_left _ _) hinner (by positivity) hCK_pos.le
      _ = 1 / 4 := by dsimp only [D_target]; field_simp [hCK_pos.ne']
      _ ≤ 1 / 2 := by norm_num
  have hneum_pass : 2 * A_pass * ((B_cap : ℝ) * (2 * H.lam + (C_pre + P.C_r) * Real.sqrt T.t) +
      M5 * T.t ^ (-(3 * Freedman.uPar)) * (C_pre + 1 + P.C_r) * Real.sqrt T.t) ≤ 1 / 2 := by
    calc _ ≤ C_casc_K * D_target := mul_le_mul (le_trans (le_max_left _ _) (le_max_right _ _)) hD_small (by positivity) hCK_pos.le
      _ = 1 / 4 := by dsimp only [D_target]; field_simp [hCK_pos.ne']
      _ ≤ 1 / 2 := by norm_num
  have hclose_small : 16 * ((B_cap + 1 : ℕ) : ℝ) * (3 : ℝ) ^ Freedman.betaPar * A_pass ^ 2 *
      ((B_cap : ℝ) * (2 * H.lam + (C_pre + P.C_r) * Real.sqrt T.t) +
        M5 * T.t ^ (-(3 * Freedman.uPar)) * (C_pre + 1 + P.C_r) * Real.sqrt T.t) < A_pass / 8 := by
    have hK : 128 * ((B_cap + 1 : ℕ) : ℝ) * (3 : ℝ) ^ Freedman.betaPar * A_pass ≤ C_casc_K :=
      le_trans (le_max_right _ _) (le_max_right _ _)
    have h1 : 128 * ((B_cap + 1 : ℕ) : ℝ) * (3 : ℝ) ^ Freedman.betaPar * A_pass *
        ((B_cap : ℝ) * (2 * H.lam + (C_pre + P.C_r) * Real.sqrt T.t) + M5 * T.t ^ (-(3 * Freedman.uPar)) * (C_pre + 1 + P.C_r) * Real.sqrt T.t) ≤ 1 / 4 := by
      calc _ ≤ C_casc_K * D_target := mul_le_mul hK hD_small (by positivity) hCK_pos.le
        _ = 1 / 4 := by dsimp only [D_target]; field_simp [hCK_pos.ne']
    have h2 := mul_le_mul_of_nonneg_right h1 hA0.le; linarith
  exact ⟨⟨ht_half, ht_small, ht_U, ht_aux, ht_sec, hlam_r, hneum_casc, hneum_ord⟩,
    hM_dev, hMl_le1, hR0_strip, hCpre_exp, hR0_alarm, hneum_pass, hclose_small,
    fun hpre i hi => (hfar_exp ht_exp' hpre i hi).1⟩

end

end Anderson3D.OrdinaryTile.GapAPass
