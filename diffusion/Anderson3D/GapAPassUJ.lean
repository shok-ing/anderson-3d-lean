import Anderson3D.GapAPassUCasc
import Anderson3D.GapAPassMatrix
import Anderson3D.GapAUniformJ

/-!
# Part A: `GapAUniformJ` for the run over a passive set

The declarations of `GapAUniformJ` that depend on the run, on the step or on the prestate condition, for the run
`runTilePrefixK` over the passive set `KP T` of `GapAPassLaw`. The proofs are the original ones; passive
entries are taken only at sites of `KP T`. Generated from `GapAUniformJ`.
-/

namespace Anderson3D.OrdinaryTile.GapAPass

open scoped BigOperators ENNReal NNReal Matrix ComplexOrder Matrix.Norms.L2Operator

open Filter MeasureTheory Set Topology

open Anderson3D

open Anderson3D.StageState

open AndersonTools

open Anderson3D.GapAUniform

open private step_J_pt_symm_all step_J_var_unstopped step_J_drift_unstopped from Anderson3D.GapAPassMatrix

noncomputable section

set_option maxHeartbeats 800000 in
theorem step_J_moments_u (B_cap : ℕ) (hB : 100 ≤ B_cap)
    (C_pre A_pass : ℝ) (hC_pre : 1 ≤ C_pre) (hA_pass : 1 ≤ A_pass) :
    ∃ (g0 g1 g2 g3 g4 : Fld → ℝ), ∀ (P : ScaleParams), ∃ (C_mJ C_vJ C_bJ t_J lam_J : ℝ),
      (C_mJ = g0 (fld P) ∧ C_vJ = g1 (fld P) ∧ C_bJ = g2 (fld P) ∧ t_J = g3 (fld P) ∧ lam_J = g4 (fld P)) ∧
      0 < C_mJ ∧ 0 < C_vJ ∧ 0 < C_bJ ∧ 0 < t_J ∧ t_J ≤ 1 / 2 ∧ 0 < lam_J ∧ lam_J ≤ 1 ∧
      ∀ [PassFam] {H : HorizonConfig P} {s l : ℕ} (T : TileConfig P H s l)
        (st0 : GlobalStageState H.L) (initSign : Torus3D H.L → Bool),
        T.B_cap ≤ B_cap → T.t ≤ t_J → H.lam ≤ lam_J →
        (∀ k < T.numSlots, ∀ ω : TileOmega P H T,
          (runTilePrefix T st0 initSign A_pass k ω).stopped = false →
          TilePrestateCondKI P H T (KP T) A_pass C_pre (runTilePrefix T st0 initSign A_pass k ω)) →
        ∀ k < T.numSlots,
          let Δ := fun ω => (runTilePrefix T st0 initSign A_pass (k + 1) ω).recJ -
            (runTilePrefix T st0 initSign A_pass k ω).recJ
          let μ := finCondExp (tileP T) (prefixTranscript T st0 initSign A_pass k) Δ
          (∀ ω, ‖μ ω‖ ≤ C_mJ * T.t ^ Freedman.aStarPar / ((T.numSlots - k : ℕ) : ℝ)) ∧
          (∀ ω, ‖Δ ω - μ ω‖ ≤ C_bJ * T.t ^ Freedman.sPar) ∧
          (∀ ω, ((((C_vJ * T.t ^ Freedman.sPar / ((T.numSlots - k : ℕ) : ℝ) : ℝ) : ℂ) •
              (1 : Matrix (PortIdx T) (PortIdx T) ℂ)) -
            finCondExp (tileP T) (prefixTranscript T st0 initSign A_pass k) (fun ω' => Δ ω' * (Δ ω')ᴴ) ω).PosSemidef) ∧
          (∀ ω, ((((C_vJ * T.t ^ Freedman.sPar / ((T.numSlots - k : ℕ) : ℝ) : ℝ) : ℂ) •
              (1 : Matrix (PortIdx T) (PortIdx T) ℂ)) -
            finCondExp (tileP T) (prefixTranscript T st0 initSign A_pass k) (fun ω' => (Δ ω')ᴴ * Δ ω') ω).PosSemidef) := by
  classical
  obtain ⟨gs0_0, hu0⟩ := portT_weighted_gram_u C_pre hC_pre
  obtain ⟨_, gs1_1, gs1_2, gs1_3, gs1_4, gs1_5, gs1_6, hu1⟩ := single_slot_c_moments_u C_pre hC_pre
  obtain ⟨gs2_0, gs2_1, gs2_2, gs2_3, hu2⟩ := cascade_port_bounds_u B_cap hB C_pre A_pass hC_pre hA_pass
  let g0 : Fld → ℝ := fun xF =>
    let C_c1 : ℝ := gs1_1 xF
    let C_c2 : ℝ := gs1_2 xF
    let C_cmax : ℝ := gs1_4 xF
    let C_B0 : ℝ := gs2_0 xF
    let C_casc0 : ℝ := gs2_1 xF
    let C_row : ℝ := 4 * (2 * xF.C_A ^ 2 * (C_pre + xF.C_r) / (xF.q * xF.c_r * xF.c_A) + 2 * xF.C_r ^ 2)
    let C_T : ℝ := 2 * (xF.C_A / (xF.q * xF.c_r) + xF.C_r)
    let C_B : ℝ := max C_B0 (max 1 ((4 * (B_cap : ℝ) + 5) ^ 3))
    let C_casc : ℝ := max C_casc0 1
    let M_c : ℝ := max C_cmax 2
    let M1 : ℝ := 2 * C_c1
    let M2 : ℝ := C_c2 + 2 * C_pre ^ 2
    let C_mJ : ℝ := (C_row * C_T * M1 + 3 * C_row * C_pre * M1 + C_row ^ 2 * M2) + C_row * C_T * (8 * C_casc * C_B ^ 2 + 16 * (C_casc + M_c) * C_B ^ 3) + 72 * (C_casc + M_c) ^ 2 * C_pre ^ 2 * C_B ^ 5 * (C_row ^ 2 + C_row + 1)
    C_mJ
  let g1 : Fld → ℝ := fun xF =>
    let C_8 : ℝ := gs0_0 xF
    let C_c2 : ℝ := gs1_2 xF
    let C_c4 : ℝ := gs1_3 xF
    let C_B0 : ℝ := gs2_0 xF
    let C_casc0 : ℝ := gs2_1 xF
    let C_row : ℝ := 4 * (2 * xF.C_A ^ 2 * (C_pre + xF.C_r) / (xF.q * xF.c_r * xF.c_A) + 2 * xF.C_r ^ 2)
    let C_H : ℝ := 4 * (C_pre + C_pre ^ 4)
    let C_B : ℝ := max C_B0 (max 1 ((4 * (B_cap : ℝ) + 5) ^ 3))
    let C_casc : ℝ := max C_casc0 1
    let W1 : ℝ := 2 * (1 + C_c2) + 8
    let W2 : ℝ := 4 * (C_c4 + 20)
    let C_vJ : ℝ := (8 * W1 * (C_8 ^ 2 + C_pre ^ 4) * C_row + W2 * C_H * C_row ^ 2) + (24 * C_B ^ 4 * C_casc ^ 2 * C_8 ^ 2 * C_row + 6 * C_B ^ 8 * C_casc ^ 4 * C_H * C_row ^ 2 + 96 * C_B ^ 4 * C_H * C_row ^ 2)
    C_vJ
  let g2 : Fld → ℝ := fun xF =>
    let C_8 : ℝ := gs0_0 xF
    let C_cmax : ℝ := gs1_4 xF
    let C_B0 : ℝ := gs2_0 xF
    let C_casc0 : ℝ := gs2_1 xF
    let C_H : ℝ := 4 * (C_pre + C_pre ^ 4)
    let C_B : ℝ := max C_B0 (max 1 ((4 * (B_cap : ℝ) + 5) ^ 3))
    let C_casc : ℝ := max C_casc0 1
    let M_c : ℝ := max C_cmax 2
    let C_bJ : ℝ := 2 * max (2 * M_c * C_8 * C_pre + (M_c ^ 2 + 2) * C_H) (2 * C_B ^ 2 * C_casc * C_8 * C_pre + C_B ^ 4 * C_casc ^ 2 * C_H + 8 * C_B ^ 2 * C_H)
    C_bJ
  let g3 : Fld → ℝ := fun xF =>
    let t_c : ℝ := gs1_5 xF
    let t_casc : ℝ := gs2_2 xF
    let t_J : ℝ := min t_c t_casc
    t_J
  let g4 : Fld → ℝ := fun xF =>
    let lam_c : ℝ := gs1_6 xF
    let lam_casc : ℝ := gs2_3 xF
    let lam_J : ℝ := min lam_c lam_casc
    lam_J
  refine ⟨g0, g1, g2, g3, g4, fun P => ?_⟩
  obtain ⟨C_8, hE0, hC8, hgram_all⟩ := hu0 P
  obtain ⟨_, C_c1, C_c2, C_c4, C_cmax, t_c, lam_c, hE1, _, hCc1, hCc2, hCc4, hCcm, htc, htc_half, hlc, hlc1, hcm_all⟩ := hu1 P
  obtain ⟨C_B0, C_casc0, t_casc, lam_casc, hE2, hCB0, hCc0, ht_casc, ht_casc_half, hlcasc, hlcasc1, hcp_all⟩ := hu2 P
  have hCA := lt_of_lt_of_le P.hcA_pos P.hcA_le; have hCr := lt_of_lt_of_le P.hcr_pos P.hcr_le
  let C_row : ℝ := 4 * (2 * P.C_A ^ 2 * (C_pre + P.C_r) / (P.q * P.c_r * P.c_A) + 2 * P.C_r ^ 2)
  let C_T : ℝ := 2 * (P.C_A / (P.q * P.c_r) + P.C_r)
  let C_H : ℝ := 4 * (C_pre + C_pre ^ 4)
  have hCrow_pos : 0 < C_row := by have := P.hq0; have := P.hcr_pos; have := P.hcA_pos; positivity
  have hCT_pos : 0 < C_T := by have := P.hq0; have := P.hcr_pos; positivity
  have hCH_pos : 0 < C_H := by positivity
  let C_B : ℝ := max C_B0 (max 1 ((4 * (B_cap : ℝ) + 5) ^ 3))
  let C_casc : ℝ := max C_casc0 1
  let M_c : ℝ := max C_cmax 2
  have hCB1 : 1 ≤ C_B := (le_max_left _ _).trans (le_max_right _ _)
  have hCB_ge0 : C_B0 ≤ C_B := le_max_left _ _
  have hCB_ge3 : (4 * (B_cap : ℝ) + 5) ^ 3 ≤ C_B := (le_max_right _ _).trans (le_max_right _ _)
  have hCc1' : 1 ≤ C_casc := le_max_right _ _
  have hCc_ge0 : C_casc0 ≤ C_casc := le_max_left _ _
  have hMc2 : 2 ≤ M_c := le_max_right _ _
  have hMc1 : 1 ≤ M_c := by linarith
  have hMc_ge : C_cmax ≤ M_c := le_max_left _ _
  let M1 : ℝ := 2 * C_c1; let M2 : ℝ := C_c2 + 2 * C_pre ^ 2
  let C_mJ : ℝ := (C_row * C_T * M1 + 3 * C_row * C_pre * M1 + C_row ^ 2 * M2) +
    C_row * C_T * (8 * C_casc * C_B ^ 2 + 16 * (C_casc + M_c) * C_B ^ 3) +
    72 * (C_casc + M_c) ^ 2 * C_pre ^ 2 * C_B ^ 5 * (C_row ^ 2 + C_row + 1)
  let C_bJ : ℝ := 2 * max (2 * M_c * C_8 * C_pre + (M_c ^ 2 + 2) * C_H)
    (2 * C_B ^ 2 * C_casc * C_8 * C_pre + C_B ^ 4 * C_casc ^ 2 * C_H + 8 * C_B ^ 2 * C_H)
  let W1 : ℝ := 2 * (1 + C_c2) + 8; let W2 : ℝ := 4 * (C_c4 + 20)
  let C_vJ : ℝ := (8 * W1 * (C_8 ^ 2 + C_pre ^ 4) * C_row + W2 * C_H * C_row ^ 2) +
    (24 * C_B ^ 4 * C_casc ^ 2 * C_8 ^ 2 * C_row + 6 * C_B ^ 8 * C_casc ^ 4 * C_H * C_row ^ 2 + 96 * C_B ^ 4 * C_H * C_row ^ 2)
  let t_J : ℝ := min t_c t_casc
  let lam_J : ℝ := min lam_c lam_casc
  have hCbJ_pos : 0 < C_bJ := by
    have h1 : 0 < 2 * M_c * C_8 * C_pre + (M_c ^ 2 + 2) * C_H := by positivity
    dsimp only [C_bJ]
    linarith [le_max_left (2 * M_c * C_8 * C_pre + (M_c ^ 2 + 2) * C_H)
      (2 * C_B ^ 2 * C_casc * C_8 * C_pre + C_B ^ 4 * C_casc ^ 2 * C_H + 8 * C_B ^ 2 * C_H)]
  refine ⟨C_mJ, C_vJ, C_bJ, t_J, lam_J,
    (by obtain rfl := hE0; obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hE1; obtain ⟨rfl, rfl, rfl, rfl⟩ := hE2; exact ⟨rfl, rfl, rfl, rfl, rfl⟩), by positivity, by positivity, hCbJ_pos,
    lt_min htc ht_casc, (min_le_left _ _).trans htc_half, lt_min hlc hlcasc, (min_le_left _ _).trans hlc1, ?_⟩
  intro _ H s l T st0 initSign hB_le ht_le hlam_le hpre_all k hk Δ μ
  have ht_pos := T.t_pos; have ht_c : T.t ≤ t_c := ht_le.trans (min_le_left _ _); have ht_cs : T.t ≤ t_casc := ht_le.trans (min_le_right _ _)
  have ht1 : T.t ≤ 1 := (ht_c.trans htc_half).trans (by norm_num)
  have hlam_c : H.lam ≤ lam_c := hlam_le.trans (min_le_left _ _); have hlam_cs : H.lam ≤ lam_casc := hlam_le.trans (min_le_right _ _)
  have hlam1 : H.lam ≤ 1 := hlam_c.trans hlc1
  have hzero_stop : ∀ ω, (runTilePrefix T st0 initSign A_pass k ω).stopped = true → Δ ω = 0 := fun ω hstop =>
    ((tile_step_increment_cases T st0 initSign A_pass k hk ω).1 hstop).1
  have hpt_symm : ∀ ω : TileOmega P H T, (Δ ω)ᵀ = Δ ω ∧ ‖Δ ω‖ ≤ (C_bJ / 2) * T.t ^ Freedman.sPar := fun ω =>
    step_J_pt_symm_all hC_pre hC8 hCB1 hCB_ge0 hCc1' hCc_ge0 hMc1 hMc2 hMc_ge st0 initSign hB_le ht_c ht_cs ht1 hlam_c hlam_cs hlam1 hpre_all
      (fun hpr ht p => (hgram_all hpr ht p).1)
      (fun {st} hpr ht hl {x} hxr hxa hxt hx0 =>
        let h := hcm_all hpr ht hl hxr hxa hxt hx0
        ⟨h.1.2.1, h.1.2.2.2, h.2.1.2.1, fun ha ξ => ⟨(h.2.2.1 ha).1 ξ, (h.2.2.1 ha).2.1 ξ⟩,
          fun hc => ⟨(h.2.2.2 hc).1, (h.2.2.2 hc).2.1, fun hnl => ((h.2.2.2 hc).2.2.2.1 hnl).2⟩⟩)
      (fun {st} hpr hBl ht hl hlat hs1 ha {x} {ω'} hxr hxa hxc hxt hx0 hd hab preN h1 h2 h3 h4 h5 =>
        let ⟨rep, Cp, hA, _, hC, hD, hE⟩ := hcp_all hpr hBl ht hl hlat hs1 ha hxr hxa hxc hxt hx0 hd hab preN h1 h2 h3 h4 h5
        ⟨rep, Cp, ⟨hA.2.2.2.2.2.1, hA.2.2.2.2.2.2⟩, ⟨hC.2.2.1, hC.2.2.2.1⟩, hD.1, hE.2.1⟩)
      k hk ω
  have hjump : ∀ ω, ‖Δ ω - μ ω‖ ≤ C_bJ * T.t ^ Freedman.sPar := fun ω =>
    centered_jump_le_of_pt T st0 initSign A_pass k Δ (by positivity)
      (fun ω' => (hpt_symm ω').2.trans_eq (by ring)) ω
  have hdrift : ∀ ω, ‖μ ω‖ ≤ C_mJ * T.t ^ Freedman.aStarPar / ((T.numSlots - k : ℕ) : ℝ) := fun ω => by
    have hce := tile_condExp_norm_le_of_sum T st0 initSign A_pass k hk Δ (fun _ => C_mJ * T.t ^ Freedman.aStarPar)
      (fun _ => by positivity) hzero_stop (fun ω0 hns =>
        step_J_drift_unstopped hC_pre hCc1 hCc2 hCB1 hCB_ge0 hCB_ge3 hCc1' hCc_ge0 hMc1 hMc_ge st0 initSign
          hB_le ht_c ht_cs ht1 hlam_c hlam_cs hlam1 k hk ω0 hns (hpre_all k hk ω0 hns)
          (fun hxr hxa hxt hx0 =>
            let h := hcm_all (hpre_all k hk ω0 hns) ht_c hlam_c hxr hxa hxt hx0
            ⟨h.1.2.1, h.1.2.2.1, h.1.2.2.2, h.2.1.2.1,
              fun ha => ⟨(h.2.2.1 ha).1, (h.2.2.1 ha).2.2.1, (h.2.2.1 ha).2.2.2.1⟩,
              fun hc => ⟨(h.2.2.2 hc).1, (h.2.2.2 hc).2.2.1 true, (h.2.2.2 hc).2.2.2.2.1, (h.2.2.2 hc).2.2.2.2.2.1⟩⟩)
          (fun hlat hs1 ha {x} {ω'} hxr hxa hxc hxt hx0 hd hab preN h1 h2 h3 h4 h5 =>
            let ⟨rep, Cp, hA, hB', hC, hD, hE⟩ := hcp_all (hpre_all k hk ω0 hns) hB_le ht_cs hlam_cs hlat hs1 ha hxr hxa hxc hxt hx0 hd hab preN h1 h2 h3 h4 h5
            ⟨rep, Cp, ⟨hA.1, hA.2.2.2.2.2.1, hA.2.2.2.2.2.2⟩, hB', ⟨hC.1, hC.2.2.1, hC.2.2.2.1, hC.2.2.2.2⟩, hD, hE.2.1⟩)) ω
    refine hce.trans ?_; split_ifs
    · exact div_nonneg (by positivity) (Nat.cast_nonneg _)
    · exact le_rfl
  have hvar_R : ∀ ω0, (runTilePrefix T st0 initSign A_pass k ω0).stopped = false → ∀ b : PortIdx T → ℂ,
      ∑ idx : Fin (T.numSlots - k), (2⁻¹ : ℝ) * ∑ ξ : Bool,
        ∑ u : (c : {c // c ∈ stepRestCoords T st0 initSign A_pass k hk ω0}) → TileVal H.L T.numSlots T.U_phys (H.m - s) c.1,
          (∏ c, (tileP T).margin c.1 (u c)) * Traces.vecNormSq (Δ (stepOverride T st0 initSign A_pass k hk ω0 idx ξ u) *ᵥ b) ≤
        C_vJ * T.t ^ Freedman.sPar * Traces.vecNormSq b := fun ω0 hns b =>
    step_J_var_unstopped hC_pre hC8 hCc2 hCc4 hCB1 hCB_ge0 hCB_ge3 hCc1' hCc_ge0 st0 initSign
      hB_le ht1 hlam1 k hk ω0 hns (hpre_all k hk ω0 hns) (fun p => (hgram_all (hpre_all k hk ω0 hns) ht1 p).1)
      (fun hxr hxa hxt hx0 =>
        let h := hcm_all (hpre_all k hk ω0 hns) ht_c hlam_c hxr hxa hxt hx0
        ⟨h.1.2.1, h.1.2.2.2, h.2.1.2.1,
          fun ha => ⟨(h.2.2.1 ha).1, (h.2.2.1 ha).2.2.2.2.1, (h.2.2.1 ha).2.2.2.2.2⟩,
          fun hc => ⟨(h.2.2.2 hc).1, (h.2.2.2 hc).2.1, fun hnl => ((h.2.2.2 hc).2.2.2.1 hnl).1, (h.2.2.2 hc).2.2.2.2.2.2.1, (h.2.2.2 hc).2.2.2.2.2.2.2⟩⟩)
      (fun hlat hs1 ha {x} {ω'} hxr hxa hxc hxt hx0 hd hab preN h1 h2 h3 h4 h5 =>
        let ⟨rep, Cp, hA, hB', hC, hD, hE⟩ := hcp_all (hpre_all k hk ω0 hns) hB_le ht_cs hlam_cs hlat hs1 ha hxr hxa hxc hxt hx0 hd hab preN h1 h2 h3 h4 h5
        ⟨rep, Cp, ⟨hA.2.2.2.2.2.1, hA.2.2.2.2.2.2⟩, fun z hz => (hB'.2 z hz).1, hC.2.2.1, hD.1, hE.2.1.2⟩) b
  have hvar_L : ∀ ω0, (runTilePrefix T st0 initSign A_pass k ω0).stopped = false → ∀ b : PortIdx T → ℂ,
      ∑ idx : Fin (T.numSlots - k), (2⁻¹ : ℝ) * ∑ ξ : Bool,
        ∑ u : (c : {c // c ∈ stepRestCoords T st0 initSign A_pass k hk ω0}) → TileVal H.L T.numSlots T.U_phys (H.m - s) c.1,
          (∏ c, (tileP T).margin c.1 (u c)) * Traces.vecNormSq ((Δ (stepOverride T st0 initSign A_pass k hk ω0 idx ξ u))ᴴ *ᵥ b) ≤
        C_vJ * T.t ^ Freedman.sPar * Traces.vecNormSq b := fun ω0 hns b => by
    have hst_eq : Traces.vecNormSq (fun i => star (b i)) = Traces.vecNormSq b :=
      Finset.sum_congr rfl fun i _ => by rw [norm_star]
    have hrew : ∀ idx ξ u, Traces.vecNormSq ((Δ (stepOverride T st0 initSign A_pass k hk ω0 idx ξ u))ᴴ *ᵥ b) =
        Traces.vecNormSq (Δ (stepOverride T st0 initSign A_pass k hk ω0 idx ξ u) *ᵥ fun i => star (b i)) := fun idx ξ u =>
      vecNormSq_conjTranspose_eq_of_transpose (hpt_symm _).1 b
    simp_rw [hrew]; rw [← hst_eq]; exact hvar_R ω0 hns (fun i => star (b i))
  have hpsd := fun ω => step_PSD_of_quad_sum T st0 initSign A_pass k hk Δ (by positivity) hzero_stop hvar_L hvar_R ω
  exact ⟨hdrift, hjump, fun ω => (hpsd ω).1, fun ω => (hpsd ω).2⟩

end

end Anderson3D.OrdinaryTile.GapAPass
