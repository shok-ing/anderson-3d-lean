import Anderson3D.TileScalarMoments

/-!
# Anderson3D Ordinary Tile Weighted-Defect Channel S Step Moments

Section 5 (scalarCwS, step_S_moments): w-uniform weighted defect channel (hS).
-/

namespace Anderson3D.OrdinaryTile

open scoped BigOperators ENNReal NNReal Matrix ComplexOrder Matrix.Norms.L2Operator
open Filter MeasureTheory Set Topology
open Anderson3D
open Anderson3D.StageState
open AndersonTools

noncomputable section

/-!
================================================================================
## Section 5: Weighted Defect `S_i` Channel
================================================================================
-/

section WeightedDefectSChannel

variable {P : ScaleParams} {H : HorizonConfig P} {s l : ℕ}

/-- Explicit positive `w`-uniform Gronwall drift constant `C_wS` for the weighted-defect
channel `S_i`: strictly **INDEPENDENT** of `P.w`, `P.q`,
`B_cap`, `H.L`, `C_tile`, and `A_pass`. -/
def scalarCwS (C_pre c_r C_r c_A C_A : ℝ) : ℝ :=
  let C_col := physColConst C_pre c_r C_r c_A C_A
  let C_op := physOpConst C_pre c_r C_r C_A
  let C_row := C_col ^ 2 + C_pre ^ 2
  let C_γ1 := slotGammaMeanConst C_pre C_r c_A
  let C_γ4 := slotGammaFourthConst C_r c_A
  let H0 := C_pre + C_pre ^ 4
  let C₁ := C_pre * Real.sqrt 2 * C_op * C_γ1
  let C₂ := Real.sqrt 2 * C_col * C_γ1
  let C₃ := C_row
  let C₅ := 6 * C_row
  let C₄ := max (Real.sqrt (2 * C_row * H0)) (3 * (2 + C_γ4 * C_pre ^ 2) * C_row * H0 + 1)
  2 * C₁ + C₂ * (1 + C₃) + C₄ * C₅ + C₅

lemma scalarCwS_pos {C_pre c_r C_r c_A C_A : ℝ}
    (hC : 1 ≤ C_pre) (hcr : 0 < c_r) (hCr : c_r ≤ C_r) (hcA : 0 < c_A) (hCA : c_A ≤ C_A) :
    0 < scalarCwS C_pre c_r C_r c_A C_A := by
  have hC0 : 0 < C_pre := by linarith
  have hCr0 : 0 < C_r := lt_of_lt_of_le hcr hCr
  have hCA0 : 0 < C_A := lt_of_lt_of_le hcA hCA
  have hcol := physColConst_pos hC hcr hCr hcA hCA
  have hop := physOpConst_pos hC hcr hCr hCA0
  have hg1 : 0 < slotGammaMeanConst C_pre C_r c_A := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hg4 : 0 ≤ slotGammaFourthConst C_r c_A := le_trans (by norm_num) (le_max_left _ _)
  have hC4 : 0 ≤ max (Real.sqrt (2 * (physColConst C_pre c_r C_r c_A C_A ^ 2 + C_pre ^ 2) * (C_pre + C_pre ^ 4)))
      (3 * (2 + slotGammaFourthConst C_r c_A * C_pre ^ 2) * (physColConst C_pre c_r C_r c_A C_A ^ 2 + C_pre ^ 2) * (C_pre + C_pre ^ 4) + 1) :=
    le_trans (Real.sqrt_nonneg _) (le_max_left _ _)
  unfold scalarCwS; dsimp only; positivity

/-- Generic finite expectation-sum commutation for two-term sums (fast, zero `whnf`). -/
private lemma avg_sum_add_comm {ι : Type*} (S : Finset ι) (w : Bool → ℝ) (A B : Bool → Bool → ι → ℝ) :
    (2⁻¹ : ℝ) * ∑ ξ : Bool, ∑ f : Bool, w f * ∑ j ∈ S, (A ξ f j + B ξ f j) =
    (∑ j ∈ S, (1 / 2 : ℝ) * ∑ ξ : Bool, ∑ f : Bool, w f * A ξ f j) +
    (∑ j ∈ S, (1 / 2 : ℝ) * ∑ ξ : Bool, ∑ f : Bool, w f * B ξ f j) := by
  have h1 : ∀ c : ℝ, ∀ F : Bool → Bool → ι → ℝ,
      c * ∑ ξ : Bool, ∑ f : Bool, w f * ∑ j ∈ S, F ξ f j =
      ∑ j ∈ S, c * ∑ ξ : Bool, ∑ f : Bool, w f * F ξ f j := fun c F => by
    simp_rw [Finset.mul_sum]
    have hinner : ∑ ξ : Bool, ∑ f : Bool, ∑ j ∈ S, c * (w f * F ξ f j) =
        ∑ ξ : Bool, ∑ j ∈ S, ∑ f : Bool, c * (w f * F ξ f j) :=
      Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    rw [hinner, Finset.sum_comm]
  have h2 : ∑ ξ : Bool, ∑ f : Bool, w f * ∑ j ∈ S, (A ξ f j + B ξ f j) =
      (∑ ξ : Bool, ∑ f : Bool, w f * ∑ j ∈ S, A ξ f j) +
      (∑ ξ : Bool, ∑ f : Bool, w f * ∑ j ∈ S, B ξ f j) := by
    simp_rw [Finset.sum_add_distrib, mul_add, Finset.sum_add_distrib]
  rw [h2, mul_add, one_div, h1, h1]

/-- Universal entrywise bound `‖stepDispC T st x ξ ω' δ δ'‖ ≤ C₀ / √t`. -/
private lemma stepDispC_entry_norm_le {A_pass C_pre : ℝ} {T : TileConfig P H s l} {st : TileExecState P H T}
    (hpre : TilePrestateCond P H T A_pass C_pre st) (hsm : TileStepSmallParams P H T C_pre)
    {x : Torus3D H.L} (hx_rem : x ∈ st.remSlots) (ξ : Bool) (ω' : TileOmega P H T) (δ δ' : Torus3D H.L) :
    let C_d := 2 + C_pre + P.C_r
    let C₀ := max ((C_d + 2 * ((C_pre + P.C_r) / P.c_A) * C_d ^ 2) / P.c_A) (slotGammaMaxConst P.C_r P.c_A)
    ‖stepDispC T st x ξ ω' δ δ'‖ ≤ C₀ / Real.sqrt T.t := by
  intro C_d C₀
  have ht0 := T.t_pos; have hcA := P.hcA_pos
  have hC0_nn : 0 ≤ C₀ := le_trans (by have : 0 < P.C_r := lt_of_lt_of_le P.hcr_pos P.hcr_le; have : 0 < C_pre := lt_of_lt_of_le zero_lt_one hpre.hC_ge1; positivity) (le_max_left _ _)
  have hgm_nn : 0 ≤ slotGammaMaxConst P.C_r P.c_A := le_trans (by norm_num) (le_max_left _ _)
  by_cases hx_act : x ∈ st.curSt.activeSet
  · have hx_nt : (st.curSt.site x).kind ≠ .terminal := (Finset.mem_filter.mp hx_act).2
    by_cases hcase : ¬((st.curSt.site x).kind = .auxiliary ∨ T.allAux = true) ∧ T.isLate = true ∧ 1 ≤ s ∧ omegaNextFlip T ω' x = true
    · rcases hcase with ⟨hnaux, hlate, hs1, hnf⟩
      have hx_coup : (st.curSt.site x).kind = .coupled := by
        cases hk : (st.curSt.site x).kind with | coupled => rfl | auxiliary => exact absurd (Or.inl hk) hnaux | terminal => exact absurd hk hx_nt
      set finSign := omegaFinalSign T st.savedSign ω'
      set cs := bfsCascade T.B_cap T.R0 (st.curSt.activeSet \ st.curSt.pendingSet) st.savedSign finSign x
      unfold stepDispC; simp only [hx_nt, hnaux, hlate, hs1, hnf, and_self, ↓reduceIte]
      change ‖if cs.aborted = true then 0 else _‖ ≤ _
      cases hab : cs.aborted
      · simp only [Bool.false_eq_true, ↓reduceIte]
        split_ifs with h1 h2
        · have hdet := (tile_cascade_det_bounds hpre hsm.ht_small hsm.ht_U hsm.hlam_r hsm.hneum_casc hsm.hneum_ord hx_rem hx_act hx_coup finSign).2.2.2.1 hab
          have hC := (hdet.2.2.1 ⟨x + δ, h1⟩ ⟨x + δ', h2⟩).2
          have hsqt : T.t ^ (-(1 / 2 : ℝ)) = 1 / Real.sqrt T.t := by
            rw [Real.rpow_neg ht0.le, ← Real.sqrt_eq_rpow, one_div]
          rw [hsqt, mul_one_div] at hC
          exact hC.trans (div_le_div_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _))
        · rw [norm_zero]; exact div_nonneg hC0_nn (Real.sqrt_nonneg _)
        · rw [norm_zero]; exact div_nonneg hC0_nn (Real.sqrt_nonneg _)
      · simp only [↓reduceIte, norm_zero]; exact div_nonneg hC0_nn (Real.sqrt_nonneg _)
    · have hCeq : stepDispC T st x ξ ω' δ δ' =
          if δ = 0 ∧ δ' = 0 then slotGamma T st x ξ (omegaNextFlip T ω' x) / (Real.sqrt T.t : ℂ) else 0 := by
        unfold stepDispC slotGamma; by_cases ha : (st.curSt.site x).kind = .auxiliary ∨ T.allAux = true
        · simp [hx_nt, ha]
        · have hnr : ¬(T.isLate = true ∧ 1 ≤ s ∧ omegaNextFlip T ω' x = true) := fun h => hcase ⟨ha, h⟩
          simp [hx_nt, ha, hnr]
      rw [hCeq]; split_ifs
      · rw [norm_div, Complex.norm_of_nonneg (Real.sqrt_nonneg _)]
        have hslot := tile_single_slot_gamma_and_c_moments hpre hsm.ht_small hsm.ht_U hsm.ht_aux hsm.ht_sec hsm.hlam_r hx_rem hx_act
        have hγ : ‖slotGamma T st x ξ (omegaNextFlip T ω' x)‖ ≤ slotGammaMaxConst P.C_r P.c_A :=
          (hslot.2.2.2.2.2.2.2.2.2.2.2.1 ξ (omegaNextFlip T ω' x)).trans
            (by simpa using mul_le_mul_of_nonneg_left (lam_le_one H) hgm_nn)
        exact div_le_div_of_nonneg_right (hγ.trans (le_max_right _ _)) (Real.sqrt_nonneg _)
      · rw [norm_zero]; exact div_nonneg hC0_nn (Real.sqrt_nonneg _)
  · have ht : (st.curSt.site x).kind = .terminal := by by_contra h; exact hx_act (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    simp [stepDispC, ht]; exact div_nonneg hC0_nn (Real.sqrt_nonneg _)

/-- Envelope & `Fplus`-convolution bounds for the running weighted defect `S_i`. -/
private lemma tilePrestate_Fplus_S_le {A_pass C_pre : ℝ} {T : TileConfig P H s l}
    (st0 : GlobalStageState H.L) (initSign : Torus3D H.L → Bool)
    {k : ℕ} (ω : TileOmega P H T)
    (hstop : (runTilePrefix T st0 initSign A_pass k ω).stopped = false)
    (hpre : TilePrestateCond P H T A_pass C_pre (runTilePrefix T st0 initSign A_pass k ω))
    (hfar : ∀ i ∈ (runTilePrefix T st0 initSign A_pass k ω).curSt.activeSet,
      ∑ x ∈ (runTilePrefix T st0 initSign A_pass k ω).curSt.activeSet.filter
        (fun x => T.t ^ (-3 : ℝ) < (ResetGeom.torusLinfDist H.L i x : ℝ)),
        (torusSpatialWeight H.L i x) ^ 2 * ‖tilePhysH T (runTilePrefix T st0 initSign A_pass k ω) i x‖ ^ 2 ≤ P.C_A ^ 2 * T.t ^ 4)
    (hS_init : ∀ i ∈ T.Q_test, i ∈ (initTileExecState T st0 initSign).curSt.activeSet →
      TrialUpdates.weightedDefectS (tilePhysH T (initTileExecState T st0 initSign))
        (tileDiagU T (initTileExecState T st0 initSign)) i ≤ C_pre * T.M0)
    (hMl_le1 : 4 * (C_pre + 1) * T.t ^ (Freedman.deltaPar / 2) ≤ 1) :
    let st := runTilePrefix T st0 initSign A_pass k ω
    let Fplus := TrialConc.diagAugmentedKernel (TrialConc.offDiagKernel (tilePhysH T st)) (C_pre ^ 2 * T.t)
    let M_l := runningMaxS T st0 initSign A_pass C_pre k ω
    let C_row := physColConst C_pre P.c_r P.C_r P.c_A P.C_A ^ 2 + C_pre ^ 2
    0 ≤ M_l ∧ M_l ≤ (C_pre + 1) * T.Mcap ∧ M_l ≤ 1 ∧
    (∀ i ∈ T.Q_test, i ∈ st.curSt.activeSet → TrialUpdates.weightedDefectS (tilePhysH T st) (tileDiagU T st) i ≤ M_l) ∧
    (∀ i ∈ T.Q_test, i ∈ st.curSt.activeSet →
      ∑ x : Torus3D H.L, Fplus i x * (∑ j : Torus3D H.L, Fplus x j * ‖tileDiagU T st j‖ ^ 2) ≤
        C_row * M_l + (C_row * C_pre ^ 4 + P.C_A ^ 2 * C_row * C_pre ^ 2) * T.t) := by
  intro st Fplus M_l C_row
  have ht0 := T.t_pos; have ht1 := T.t_le_one; have hC0 : 0 < C_pre := lt_of_lt_of_le zero_lt_one hpre.hC_ge1
  have hCA : 0 < P.C_A := lt_of_lt_of_le P.hcA_pos P.hcA_le
  have han := tilePrestate_physH_analytic_bounds hpre
  have hinv := runTilePrefix_structural_invariants T st0 initSign A_pass k ω
  have hM0_nn : 0 ≤ T.M0 := Real.rpow_nonneg ht0.le _
  have hMl_nn : 0 ≤ M_l := le_trans (mul_nonneg hC0.le hM0_nn) (runningMaxS_ge_base T st0 initSign A_pass C_pre k ω)
  have hMc_ge_d2 : T.t ^ (T.rExp - P.d_col / 2) ≤ T.Mcap := by
    unfold TileConfig.Mcap
    have h1 := Real.rpow_le_rpow_of_exponent_ge ht0 ht1 (show T.rExp - P.d_col ≤ T.rExp - P.d_col / 2 by linarith [P.hd_col_pos])
    linarith [Real.rpow_pos_of_pos ht0 (T.rExp - P.d_col)]
  have hMl_Mc : M_l ≤ (C_pre + 1) * T.Mcap := by
    unfold M_l runningMaxS
    have hM0_Mc := (tileConfig_rExp_bounds T).2.2.1
    split_ifs with hne
    · have hsup : T.Q_test.sup' hne (fun j => max 0 (st.recS j)) ≤ T.Mcap := by
        refine Finset.sup'_le hne _ fun j hj => max_le ?_ (((hinv.2.2.2.2 hstop).2.2 j hj).le.trans hMc_ge_d2)
        unfold TileConfig.Mcap; positivity
      have h1 := mul_le_mul_of_nonneg_left hM0_Mc hC0.le; linarith
    · have h1 := mul_le_mul_of_nonneg_left hM0_Mc hC0.le; have hMc_nn : 0 ≤ T.Mcap := by unfold TileConfig.Mcap; positivity
      linarith
  have hMl_1 : M_l ≤ 1 := hMl_Mc.trans ((mul_le_mul_of_nonneg_left (tileConfig_rExp_bounds T).2.2.2.2 (by positivity)).trans (by linarith))
  have hS_le_Ml : ∀ i ∈ T.Q_test, i ∈ st.curSt.activeSet →
      TrialUpdates.weightedDefectS (tilePhysH T st) (tileDiagU T st) i ≤ M_l := fun i hi hiA => by
    have htele := (hinv.2.2.2.2 hstop).2.1 i hiA
    have hi0 : i ∈ (initTileExecState T st0 initSign).curSt.activeSet := hinv.2.2.1 hiA
    have hinit := hS_init i hi hi0
    have hne : T.Q_test.Nonempty := ⟨i, hi⟩
    have hsup : st.recS i ≤ T.Q_test.sup' hne (fun j => max 0 (st.recS j)) :=
      (le_max_right _ _).trans (Finset.le_sup' (fun j => max 0 (st.recS j)) hi)
    have hM_eq : M_l = C_pre * T.M0 + T.Q_test.sup' hne (fun j => max 0 (st.recS j)) := by
      unfold M_l runningMaxS; rw [dite_eq_left hne]
    linarith
  have hF_nn : ∀ a b, 0 ≤ Fplus a b := fun a b =>
    TrialConc.diagAugmentedKernel_nonneg (TrialConc.offDiagKernel_nonneg _) (by positivity) a b
  have hF_row : ∀ a, ∑ b : Torus3D H.L, Fplus a b ≤ C_row := fun a => by
    unfold Fplus TrialConc.diagAugmentedKernel TrialConc.offDiagKernel
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ a)]
    simp only [↓reduceIte, zero_add]
    have hoff : ∑ b ∈ Finset.univ.erase a, ((if a = b then 0 else ‖tilePhysH T st a b‖ ^ 2) + if a = b then C_pre ^ 2 * T.t else 0) ≤
        physColConst C_pre P.c_r P.C_r P.c_A P.C_A ^ 2 :=
      (le_of_eq (Finset.sum_congr rfl fun b hb => by simp only [ite_eq_right (Ne.symm (Finset.mem_erase.mp hb).1), add_zero]; rfl)).trans
        ((Finset.sum_le_univ_sum_of_nonneg (s := Finset.univ.erase a) fun _ => sq_nonneg _).trans (han.2.2.1 a))
    have hdiag : C_pre ^ 2 * T.t ≤ C_pre ^ 2 := by nlinarith [sq_nonneg C_pre]
    dsimp only [C_row]; linarith
  have hU_le_C : ∀ j ∈ st.curSt.activeSet, ‖tileDiagU T st j‖ ≤ C_pre := fun j hj => by
    have ha1 : T.t ^ Freedman.aStarPar ≤ 1 := Real.rpow_le_one ht0.le ht1 (by unfold Freedman.aStarPar Freedman.sPar; norm_num)
    exact (hpre.hU_cap j hj).trans (by nlinarith)
  have hinner_eq : ∀ x ∈ st.curSt.activeSet, ∑ j : Torus3D H.L, Fplus x j * ‖tileDiagU T st j‖ ^ 2 ≤
      TrialUpdates.weightedDefectS (tilePhysH T st) (tileDiagU T st) x + C_pre ^ 4 * T.t := fun x hx => by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ x)]
    have hdiag : Fplus x x * ‖tileDiagU T st x‖ ^ 2 ≤ C_pre ^ 4 * T.t := by
      simp only [Fplus, TrialConc.diagAugmentedKernel, TrialConc.offDiagKernel, ↓reduceIte, zero_add]
      have h2 := pow_le_pow_left₀ (norm_nonneg _) (hU_le_C x hx) 2
      have := mul_le_mul_of_nonneg_left h2 (show 0 ≤ C_pre ^ 2 * T.t by positivity); linarith
    have hoff : ∑ j ∈ Finset.univ.erase x, Fplus x j * ‖tileDiagU T st j‖ ^ 2 =
        TrialUpdates.weightedDefectS (tilePhysH T st) (tileDiagU T st) x := by
      rw [weightedDefectS_eq_erase]
      exact Finset.sum_congr rfl fun j hj => by
        simp only [Fplus, TrialConc.diagAugmentedKernel, TrialConc.offDiagKernel,
          ite_eq_right (Ne.symm (Finset.mem_erase.mp hj).1), add_zero, norm_mul, mul_pow]
    linarith
  refine ⟨hMl_nn, hMl_Mc, hMl_1, hS_le_Ml, fun i hi hiA => ?_⟩
  have hconv_pt : ∀ x : Torus3D H.L, Fplus i x * (∑ j : Torus3D H.L, Fplus x j * ‖tileDiagU T st j‖ ^ 2) ≤
      Fplus i x * (M_l + C_pre ^ 4 * T.t) +
        (if x ∈ st.curSt.activeSet ∧ T.t ^ (-3 : ℝ) < (ResetGeom.torusLinfDist H.L i x : ℝ) then
          (torusSpatialWeight H.L i x) ^ 2 * ‖tilePhysH T st i x‖ ^ 2 * (C_row * C_pre ^ 2) else 0) := fun x => by
    by_cases hxA : x ∈ st.curSt.activeSet
    · by_cases hxQ : x ∈ T.Q_test
      · have h1 := (hinner_eq x hxA).trans (add_le_add (hS_le_Ml x hxQ hxA) le_rfl)
        exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_left h1 (hF_nn i x)) (by split_ifs <;> positivity)
      · by_cases hdist : (ResetGeom.torusLinfDist H.L i x : ℝ) ≤ T.t ^ (-3 : ℝ)
        · have hstrip : TrialUpdates.weightedDefectS (tilePhysH T st) (tileDiagU T st) x ≤ C_pre * T.M0 :=
            hpre.hS_strip x hxA hxQ ⟨i, hi, by rw [torusLinfDist_symm]; exact hdist⟩
          have h1 := (hinner_eq x hxA).trans (add_le_add (hstrip.trans (runningMaxS_ge_base T st0 initSign A_pass C_pre k ω)) le_rfl)
          exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_left h1 (hF_nn i x)) (by split_ifs <;> positivity)
        · have hgt : T.t ^ (-3 : ℝ) < (ResetGeom.torusLinfDist H.L i x : ℝ) := lt_of_not_ge hdist
          have hix : i ≠ x := fun h => by subst h; rw [torusLinfDist_self, Nat.cast_zero] at hgt; linarith [Real.rpow_nonneg ht0.le (-3 : ℝ)]
          have hF_eq : Fplus i x = ‖tilePhysH T st i x‖ ^ 2 := by
            simp [Fplus, TrialConc.diagAugmentedKernel, TrialConc.offDiagKernel, hix]
          have hU_tot : ∑ j : Torus3D H.L, Fplus x j * ‖tileDiagU T st j‖ ^ 2 ≤ C_row * C_pre ^ 2 := by
            have h1 : ∀ j, Fplus x j * ‖tileDiagU T st j‖ ^ 2 ≤ Fplus x j * C_pre ^ 2 := fun j => by
              by_cases hjA : j ∈ st.curSt.activeSet
              · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hU_le_C j hjA) 2) (hF_nn x j)
              · have hxj : x ≠ j := fun h => hjA (h ▸ hxA)
                have hh0 : tilePhysH T st x j = 0 := by simp [tilePhysH, hjA]
                have hF0 : Fplus x j = 0 := by simp [Fplus, TrialConc.diagAugmentedKernel, TrialConc.offDiagKernel, hxj, hh0]
                rw [hF0, zero_mul, zero_mul]
            exact (Finset.sum_le_sum fun j _ => h1 j).trans (by rw [← Finset.sum_mul]; exact mul_le_mul_of_nonneg_right (hF_row x) (sq_nonneg _))
          rw [ite_eq_left ⟨hxA, hgt⟩, hF_eq]
          have hw1 : (1 : ℝ) ≤ (torusSpatialWeight H.L i x) ^ 2 := one_le_pow₀ (torusSpatialWeight_ge1 H.L i x)
          have h2 : ‖tilePhysH T st i x‖ ^ 2 * (∑ j : Torus3D H.L, Fplus x j * ‖tileDiagU T st j‖ ^ 2) ≤
              (torusSpatialWeight H.L i x) ^ 2 * ‖tilePhysH T st i x‖ ^ 2 * (C_row * C_pre ^ 2) :=
            (mul_le_mul_of_nonneg_left hU_tot (sq_nonneg _)).trans
              (mul_le_mul_of_nonneg_right (by simpa using mul_le_mul_of_nonneg_right hw1 (sq_nonneg ‖tilePhysH T st i x‖)) (by positivity))
          exact le_add_of_nonneg_of_le (mul_nonneg (sq_nonneg _) (by positivity)) h2
    · have hix : i ≠ x := fun h => hxA (h ▸ hiA)
      have hh0 : tilePhysH T st i x = 0 := by simp [tilePhysH, hxA]
      have hF0 : Fplus i x = 0 := by simp [Fplus, TrialConc.diagAugmentedKernel, TrialConc.offDiagKernel, hix, hh0]
      rw [hF0, zero_mul, zero_mul, zero_add]; split_ifs <;> positivity
  have hsum := (Finset.sum_le_sum (s := (Finset.univ : Finset (Torus3D H.L))) fun x _ => hconv_pt x).trans_eq (Finset.sum_add_distrib)
  have h1 : ∑ x : Torus3D H.L, Fplus i x * (M_l + C_pre ^ 4 * T.t) ≤ C_row * (M_l + C_pre ^ 4 * T.t) := by
    rw [← Finset.sum_mul]; exact mul_le_mul_of_nonneg_right (hF_row i) (by positivity)
  have h2 : ∑ x : Torus3D H.L, (if x ∈ st.curSt.activeSet ∧ T.t ^ (-3 : ℝ) < (ResetGeom.torusLinfDist H.L i x : ℝ) then
        (torusSpatialWeight H.L i x) ^ 2 * ‖tilePhysH T st i x‖ ^ 2 * (C_row * C_pre ^ 2) else 0) ≤
      P.C_A ^ 2 * C_row * C_pre ^ 2 * T.t := by
    rw [← Finset.sum_filter, show Finset.univ.filter (fun x => x ∈ st.curSt.activeSet ∧ T.t ^ (-3 : ℝ) < (ResetGeom.torusLinfDist H.L i x : ℝ)) =
      st.curSt.activeSet.filter (fun x => T.t ^ (-3 : ℝ) < (ResetGeom.torusLinfDist H.L i x : ℝ)) by ext x; simp, ← Finset.sum_mul]
    have ht4 : T.t ^ 4 ≤ T.t := by
      have : T.t ^ 4 = T.t * T.t ^ 3 := by ring
      rw [this]; nlinarith [pow_le_one₀ ht0.le ht1 (n := 3)]
    calc _ ≤ (P.C_A ^ 2 * T.t ^ 4) * (C_row * C_pre ^ 2) := mul_le_mul_of_nonneg_right (hfar i hiA) (by positivity)
      _ = P.C_A ^ 2 * C_row * C_pre ^ 2 * T.t ^ 4 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left ht4 (by positivity)
  linarith

/-- Explicit positive `S_i` channel jump, drift-error, and variance constants. -/
def constZptS (B_cap : ℕ) (C_pre c_r C_r c_A C_A : ℝ) : ℝ :=
  let C_col := physColConst C_pre c_r C_r c_A C_A
  let G := stepGainConst B_cap C_pre C_r c_A
  let H0 := C_pre + C_pre ^ 4
  let C_d := 2 + C_pre + C_r
  let C₀ := max ((C_d + 2 * ((C_pre + C_r) / c_A) * C_d ^ 2) / c_A) (slotGammaMaxConst C_r c_A)
  let M5 : ℝ := (5 * ((B_cap + 1 : ℕ) : ℝ)) ^ 3
  let C_far := 120 * 8 ^ 5 * C₀ * C_A * C_pre ^ 8 * C_col ^ 2 * M5 ^ 2
  3 * (G ^ 2 * H0 + G * C_far) + 3 * (C_pre ^ 2 * C₀ ^ 2 * H0 * M5 ^ 4) + 3 * (G ^ 2 * C_pre ^ 2 * C₀ ^ 2 * H0 * M5 ^ 4)

def constJumpS (B_cap : ℕ) (C_pre c_r C_r c_A C_A : ℝ) : ℝ :=
  let Zpt := constZptS B_cap C_pre c_r C_r c_A C_A
  let M5 : ℝ := (5 * ((B_cap + 1 : ℕ) : ℝ)) ^ 3
  2 * Real.sqrt Zpt + 3 * Zpt + 2 * M5 * C_pre ^ 4

def constZerrS (B_cap : ℕ) (C_pre c_r C_r c_A C_A : ℝ) : ℝ :=
  let C_col := physColConst C_pre c_r C_r c_A C_A
  let C_d := 2 + C_pre + C_r
  let C₀ := max ((C_d + 2 * ((C_pre + C_r) / c_A) * C_d ^ 2) / c_A) (slotGammaMaxConst C_r c_A)
  let C₁c := 4 * (C_pre + 1 + 2 * C_r) / c_A
  let K := 4 * (C₁c + C₁c ^ 2 + 2 * C₀ + 4 * C₀ ^ 2)
  let M5 : ℝ := (5 * ((B_cap + 1 : ℕ) : ℝ)) ^ 3
  4 * (C_pre ^ 2 + C₀ ^ 2 * C_pre ^ 4 + 2 * C_pre ^ 2 + 2 * slotGammaMaxConst C_r c_A ^ 2 * C_pre ^ 4) * K * C_col ^ 4 * M5 ^ 14

def constErrS (B_cap : ℕ) (C_pre c_r C_r c_A C_A : ℝ) : ℝ :=
  let C_col := physColConst C_pre c_r C_r c_A C_A
  let C_op := physOpConst C_pre c_r C_r C_A
  let C_row := C_col ^ 2 + C_pre ^ 2
  let C_γ1 := slotGammaMeanConst C_pre C_r c_A
  let C_γ4 := slotGammaFourthConst C_r c_A
  let H0 := C_pre + C_pre ^ 4
  let C₁ := C_pre * Real.sqrt 2 * C_op * C_γ1
  let C₂ := Real.sqrt 2 * C_col * C_γ1
  let C₃ := C_row
  let C₅ := 6 * C_row
  let C₄ := max (Real.sqrt (2 * C_row * H0)) (3 * (2 + C_γ4 * C_pre ^ 2) * C_row * H0 + 1)
  let K_hb := C_row * (C_pre ^ 4 + C_row) + C_A ^ 2 * C_row * C_pre ^ 2
  let C_td := 1 + Real.sqrt (C_pre ^ 4 + C_col ^ 2) + Real.sqrt K_hb + 6 * K_hb
  let C_d := 2 + C_pre + C_r
  let C₀ := max ((C_d + 2 * ((C_pre + C_r) / c_A) * C_d ^ 2) / c_A) (slotGammaMaxConst C_r c_A)
  let C₁c := 4 * (C_pre + 1 + 2 * C_r) / c_A
  let K := 4 * (C₁c + C₁c ^ 2 + 2 * C₀ + 4 * C₀ ^ 2)
  let M5 : ℝ := (5 * ((B_cap + 1 : ℕ) : ℝ)) ^ 3
  let Zerr := constZerrS B_cap C_pre c_r C_r c_A C_A
  let C_gm := slotGammaMaxConst C_r c_A
  let C_Z0 := 3 * (C_gm ^ 2 * C_pre ^ 4 * C_col ^ 2 + C_gm ^ 2 * C_pre ^ 4 * C_col ^ 2 + C_gm ^ 4 * C_pre ^ 6 * C_col ^ 2)
  (C₁ * 3 + C₂ * (C₃ + 2) + C₄ * 3) * C_td +
    2 * K * (C_col * C_op * C_pre + C_pre * C_col ^ 4 + 2 * C₀ * C_pre ^ 2 * C_col ^ 4) * M5 ^ 10 +
    2 * Real.sqrt ((C₅ + C₄ * C_td) * Zerr) + Zerr +
    2 * M5 * (2 * Real.sqrt C_Z0 + C_Z0)

def constVarS (B_cap : ℕ) (C_pre c_r C_r c_A C_A : ℝ) : ℝ :=
  let C_col := physColConst C_pre c_r C_r c_A C_A
  let C_row := C_col ^ 2 + C_pre ^ 2
  let C_8 := physGramConst C_pre c_r C_r c_A C_A
  let C_γ4 := slotGammaFourthConst C_r c_A
  let H0 := C_pre + C_pre ^ 4
  let C₅ := 6 * C_row
  let C₄ := max (Real.sqrt (2 * C_row * H0)) (3 * (2 + C_γ4 * C_pre ^ 2) * C_row * H0 + 1)
  let K_hb := C_row * (C_pre ^ 4 + C_row) + C_A ^ 2 * C_row * C_pre ^ 2
  let C_td := 1 + Real.sqrt (C_pre ^ 4 + C_col ^ 2) + Real.sqrt K_hb + 6 * K_hb
  let M5 : ℝ := (5 * ((B_cap + 1 : ℕ) : ℝ)) ^ 3
  let Zpt := constZptS B_cap C_pre c_r C_r c_A C_A
  let Zerr := constZerrS B_cap C_pre c_r C_r c_A C_A
  let Ztot := 2 * (C₅ * (C_pre + 1) + C₄ * C_td) + 2 * Zerr
  let Vpt := 2 * M5 * C_pre ^ 4 + 2 * Zpt
  let Vtot := 4 * C_pre ^ 2 * C_col ^ 2 * M5 + 2 * Ztot
  48 * (2 * C_8 ^ 2 * C_pre ^ 2 + (2 + C_γ4 * C_pre ^ 2) * C_row * H0) +
    16 * Zerr + 4 * Zpt * Ztot + 4 * Vpt * Vtot

lemma constS_pos (B_cap : ℕ) {C_pre c_r C_r c_A C_A : ℝ}
    (hC : 1 ≤ C_pre) (hcr : 0 < c_r) (hCr : c_r ≤ C_r) (hcA : 0 < c_A) (hCA : c_A ≤ C_A) :
    0 < constZptS B_cap C_pre c_r C_r c_A C_A ∧ 0 < constJumpS B_cap C_pre c_r C_r c_A C_A ∧
    0 < constZerrS B_cap C_pre c_r C_r c_A C_A ∧ 0 < constErrS B_cap C_pre c_r C_r c_A C_A ∧
    0 < constVarS B_cap C_pre c_r C_r c_A C_A := by
  have hC0 : 0 < C_pre := by linarith
  have hCr0 : 0 < C_r := lt_of_lt_of_le hcr hCr
  have hCA0 : 0 < C_A := lt_of_lt_of_le hcA hCA
  have hcol := physColConst_pos hC hcr hCr hcA hCA
  have hop := physOpConst_pos hC hcr hCr hCA0
  have hg := stepGainConst_pos B_cap hC hCr0 hcA
  have hB : (0 : ℝ) < ((B_cap + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos B_cap
  have hgm : 0 < slotGammaMaxConst C_r c_A := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hg1 : 0 < slotGammaMeanConst C_pre C_r c_A := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hg4 : 0 ≤ slotGammaFourthConst C_r c_A := le_trans (by norm_num) (le_max_left _ _)
  have hC0m : 0 < max ((2 + C_pre + C_r + 2 * ((C_pre + C_r) / c_A) * (2 + C_pre + C_r) ^ 2) / c_A) (slotGammaMaxConst C_r c_A) :=
    lt_of_lt_of_le hgm (le_max_right _ _)
  have hZpt : 0 < constZptS B_cap C_pre c_r C_r c_A C_A := by unfold constZptS; dsimp only; positivity
  have hJ : 0 < constJumpS B_cap C_pre c_r C_r c_A C_A := by unfold constJumpS; dsimp only; positivity
  have hZerr : 0 < constZerrS B_cap C_pre c_r C_r c_A C_A := by unfold constZerrS; dsimp only; positivity
  have hC4p : 0 < max (Real.sqrt (2 * (physColConst C_pre c_r C_r c_A C_A ^ 2 + C_pre ^ 2) * (C_pre + C_pre ^ 4)))
      (3 * (2 + slotGammaFourthConst C_r c_A * C_pre ^ 2) * (physColConst C_pre c_r C_r c_A C_A ^ 2 + C_pre ^ 2) * (C_pre + C_pre ^ 4) + 1) :=
    lt_of_lt_of_le (by positivity) (le_max_right _ _)
  have hErr : 0 < constErrS B_cap C_pre c_r C_r c_A C_A := by unfold constErrS; dsimp only; positivity
  have h8 := physGramConst_pos hC hcr hCr hcA hCA
  have hVar : 0 < constVarS B_cap C_pre c_r C_r c_A C_A := by unfold constVarS; dsimp only; positivity
  exact ⟨hZpt, hJ, hZerr, hErr, hVar⟩

/-- Factored pointwise `ℓ²` bound on `stepFillU` for `step_S_Z_l2_pt_le`. -/
private lemma step_S_b_l2_pt_le {A_pass C_pre : ℝ} {B_cap : ℕ} {T : TileConfig P H s l} {st : TileExecState P H T}
    (hpre : TilePrestateCond P H T A_pass C_pre st) (hsm : TileStepSmallParams P H T C_pre) (hB : T.B_cap ≤ B_cap)
    {x : Torus3D H.L} (hx_rem : x ∈ st.remSlots) (ξ : Bool) (ω' : TileOmega P H T) :
    let C_d := 2 + C_pre + P.C_r
    let C₀ := max ((C_d + 2 * ((C_pre + P.C_r) / P.c_A) * C_d ^ 2) / P.c_A) (slotGammaMaxConst P.C_r P.c_A)
    let H0 := C_pre + C_pre ^ 4
    let M5 : ℝ := (5 * ((B_cap + 1 : ℕ) : ℝ)) ^ 3
    T.t * ∑ j : Torus3D H.L, ‖stepFillU T st x ξ ω' j‖ ^ 2 ≤
      C₀ ^ 2 * H0 * M5 ^ 4 * T.t ^ (200 * Freedman.sPar) * T.Mcap := by
  intro C_d C₀ H0 M5
  have ht0 := T.t_pos; have ht1 := T.t_le_one; have hcr := P.hcr_pos; have hcA := P.hcA_pos
  have hCr : 0 < P.C_r := lt_of_lt_of_le hcr P.hcr_le; have hC0 : 0 < C_pre := lt_of_lt_of_le zero_lt_one hpre.hC_ge1
  have hH_nn : 0 ≤ T.Hscale := by unfold TileConfig.Hscale; positivity
  have hC0_nn : 0 ≤ C₀ := le_trans (by positivity) (le_max_left _ _)
  have han := tilePrestate_physH_analytic_bounds hpre
  set m_ball : ℝ := (((2 * ((T.B_cap + 1) * T.R0) + 1) ^ 3 : ℕ) : ℝ)
  have hB_cast : ((T.B_cap + 1 : ℕ) : ℝ) ≤ ((B_cap + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ hB
  have hm_B : m_ball ≤ M5 * T.t ^ (-(3 * Freedman.uPar)) :=
    (m_ball_rpow_le T).trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (by push_cast at hB_cast ⊢; linarith) 3) (Real.rpow_nonneg ht0.le _))
  have hcb : ((cascadeDispBall T).card : ℝ) ≤ m_ball := by dsimp only [m_ball]; exact_mod_cast card_cascadeDispBall_le T
  have hbj : ∀ j, T.t * ‖stepFillU T st x ξ ω' j‖ ^ 2 ≤
      (C₀ ^ 2 * m_ball ^ 2 / T.t) * ∑ δ ∈ cascadeDispBall T, ∑ δ' ∈ cascadeDispBall T,
        ‖tilePhysH T st j (x + δ)‖ ^ 2 * ‖tilePhysH T st (x + δ') j‖ ^ 2 := fun j => by
    have hteq : T.t * ‖stepFillU T st x ξ ω' j‖ ^ 2 = ‖stepFillH T st x ξ ω' j j‖ ^ 2 := by
      unfold stepFillU; rw [norm_div, Complex.norm_of_nonneg (Real.sqrt_nonneg _), div_pow, Real.sq_sqrt ht0.le]; field_simp [ht0.ne']
    rw [hteq]
    have htri : ‖stepFillH T st x ξ ω' j j‖ ≤ (C₀ / Real.sqrt T.t) * ∑ δ ∈ cascadeDispBall T, ∑ δ' ∈ cascadeDispBall T,
        ‖tilePhysH T st j (x + δ)‖ * ‖tilePhysH T st (x + δ') j‖ := by
      unfold stepFillH; rw [norm_neg, Finset.mul_sum]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun δ _ => ?_)
      rw [Finset.mul_sum]; refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun δ' _ => ?_)
      rw [norm_mul, norm_mul]
      exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (stepDispC_entry_norm_le hpre hsm hx_rem ξ ω' δ δ') (norm_nonneg _)) (norm_nonneg _)).trans_eq (by ring)
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq ((cascadeDispBall T) ×ˢ (cascadeDispBall T)) (fun _ => (1 : ℝ))
      (fun p => ‖tilePhysH T st j (x + p.1)‖ * ‖tilePhysH T st (x + p.2) j‖)
    simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_product, Finset.sum_product] at hcs
    have hc2 : (((cascadeDispBall T).card * (cascadeDispBall T).card : ℕ) : ℝ) ≤ m_ball ^ 2 := by
      push_cast; rw [sq]; exact mul_le_mul hcb hcb (Nat.cast_nonneg _) (by positivity)
    have hsq_eq : ∑ δ ∈ cascadeDispBall T, ∑ δ' ∈ cascadeDispBall T, (‖tilePhysH T st j (x + δ)‖ * ‖tilePhysH T st (x + δ') j‖) ^ 2 =
        ∑ δ ∈ cascadeDispBall T, ∑ δ' ∈ cascadeDispBall T, ‖tilePhysH T st j (x + δ)‖ ^ 2 * ‖tilePhysH T st (x + δ') j‖ ^ 2 :=
      Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_pow _ _ 2
    have hsq1 := pow_le_pow_left₀ (norm_nonneg _) htri 2
    rw [mul_pow, div_pow, Real.sq_sqrt ht0.le] at hsq1
    have hsq2 : (C₀ ^ 2 / T.t) * (∑ δ ∈ cascadeDispBall T, ∑ δ' ∈ cascadeDispBall T, ‖tilePhysH T st j (x + δ)‖ * ‖tilePhysH T st (x + δ') j‖) ^ 2 ≤
        (C₀ ^ 2 / T.t) * (m_ball ^ 2 * ∑ δ ∈ cascadeDispBall T, ∑ δ' ∈ cascadeDispBall T, ‖tilePhysH T st j (x + δ)‖ ^ 2 * ‖tilePhysH T st (x + δ') j‖ ^ 2) :=
      mul_le_mul_of_nonneg_left (hcs.trans (mul_le_mul hc2 (le_of_eq hsq_eq) (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity))) (by positivity)
    exact (hsq1.trans hsq2).trans_eq (by ring)
  have hpair4 : ∀ δ δ', ∑ j : Torus3D H.L, ‖tilePhysH T st j (x + δ)‖ ^ 2 * ‖tilePhysH T st (x + δ') j‖ ^ 2 ≤ H0 * T.Hscale := fun δ δ' => by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Torus3D H.L)) (fun j => ‖tilePhysH T st j (x + δ)‖ ^ 2) (fun j => ‖tilePhysH T st (x + δ') j‖ ^ 2)
    have h1 : ∑ j : Torus3D H.L, (‖tilePhysH T st j (x + δ)‖ ^ 2) ^ 2 ≤ H0 * T.Hscale := by
      have heq : ∑ j : Torus3D H.L, (‖tilePhysH T st j (x + δ)‖ ^ 2) ^ 2 = ∑ j : Torus3D H.L, ‖tilePhysH T st (x + δ) j‖ ^ 4 :=
        Finset.sum_congr rfl fun j _ => by
          have hsym : tilePhysH T st j (x + δ) = tilePhysH T st (x + δ) j := by simpa [Matrix.transpose_apply] using congrFun (congrFun han.1 (x + δ)) j
          rw [hsym]; ring
      rw [heq]; exact tilePrestate_row_l4_le hpre (x + δ)
    have h2 : ∑ j : Torus3D H.L, (‖tilePhysH T st (x + δ') j‖ ^ 2) ^ 2 ≤ H0 * T.Hscale := by
      have heq : ∑ j : Torus3D H.L, (‖tilePhysH T st (x + δ') j‖ ^ 2) ^ 2 = ∑ j : Torus3D H.L, ‖tilePhysH T st (x + δ') j‖ ^ 4 :=
        Finset.sum_congr rfl fun _ _ => by ring
      rw [heq]; exact tilePrestate_row_l4_le hpre (x + δ')
    refine le_of_sq_le_sq ?_ (mul_nonneg (by positivity) hH_nn)
    rw [sq (H0 * T.Hscale)]; exact hcs.trans (mul_le_mul h1 h2 (Finset.sum_nonneg fun _ _ => by positivity) (mul_nonneg (by positivity) hH_nn))
  have hm4 : m_ball ^ 4 ≤ M5 ^ 4 * T.t ^ (-(12 * Freedman.uPar)) := by
    have h := pow_le_pow_left₀ (by positivity) hm_B 4
    rw [mul_pow, ← Real.rpow_natCast (T.t ^ (-(3 * Freedman.uPar))) 4, ← Real.rpow_mul ht0.le] at h; convert h using 3; push_cast; ring
  have hpowb : T.t ^ (-(12 * Freedman.uPar)) * (T.Hscale / T.t) ≤ T.t ^ (200 * Freedman.sPar) * T.Mcap := by
    unfold TileConfig.Hscale TileConfig.Mcap
    have hrat : T.t ^ (1 + Freedman.deltaPar) / T.t = T.t ^ Freedman.deltaPar := by
      rw [Real.rpow_add ht0, Real.rpow_one]; field_simp [ht0.ne']
    rw [hrat, ← Real.rpow_add ht0]
    have hexp : 200 * Freedman.sPar + (T.rExp - P.d_col) ≤ -(12 * Freedman.uPar) + Freedman.deltaPar := by
      have hhi := (tileConfig_rExp_bounds T).2.1
      have : 200 * Freedman.sPar + (Freedman.deltaPar / 2 + Freedman.etaPar / 4) ≤ -(12 * Freedman.uPar) + Freedman.deltaPar := by
        unfold Freedman.sPar Freedman.deltaPar Freedman.etaPar Freedman.uPar; norm_num
      linarith [P.hd_col_pos]
    exact (Real.rpow_le_rpow_of_exponent_ge ht0 ht1 hexp).trans (by
      rw [Real.rpow_add ht0, mul_left_comm]
      linarith [mul_pos (Real.rpow_pos_of_pos ht0 (200 * Freedman.sPar)) (Real.rpow_pos_of_pos ht0 (T.rExp - P.d_col))])
  have hswap_gen : ∀ (c : ℝ) (F : Torus3D H.L → Torus3D H.L → Torus3D H.L → ℝ),
      ∑ j : Torus3D H.L, c * ∑ δ ∈ cascadeDispBall T, ∑ δ' ∈ cascadeDispBall T, F j δ δ' =
      c * ∑ δ ∈ cascadeDispBall T, ∑ δ' ∈ cascadeDispBall T, ∑ j : Torus3D H.L, F j δ δ' := fun c F => by
    rw [← Finset.mul_sum]; congr 1; rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  have hdd : ∑ δ ∈ cascadeDispBall T, ∑ δ' ∈ cascadeDispBall T,
        ∑ j : Torus3D H.L, ‖tilePhysH T st j (x + δ)‖ ^ 2 * ‖tilePhysH T st (x + δ') j‖ ^ 2 ≤ m_ball ^ 2 * (H0 * T.Hscale) := by
    calc _ ≤ ∑ _δ ∈ cascadeDispBall T, ∑ _δ' ∈ cascadeDispBall T, (H0 * T.Hscale) :=
            Finset.sum_le_sum fun δ _ => Finset.sum_le_sum fun δ' _ => hpair4 δ δ'
      _ = ((cascadeDispBall T).card : ℝ) * (((cascadeDispBall T).card : ℝ) * (H0 * T.Hscale)) := by simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ m_ball * (m_ball * (H0 * T.Hscale)) := mul_le_mul hcb (mul_le_mul hcb le_rfl (mul_nonneg (by positivity) hH_nn) (by positivity)) (by positivity) (by positivity)
      _ = _ := by ring
  rw [Finset.mul_sum]
  calc _ ≤ (C₀ ^ 2 * m_ball ^ 2 / T.t) * ∑ δ ∈ cascadeDispBall T, ∑ δ' ∈ cascadeDispBall T,
          ∑ j : Torus3D H.L, ‖tilePhysH T st j (x + δ)‖ ^ 2 * ‖tilePhysH T st (x + δ') j‖ ^ 2 :=
        (Finset.sum_le_sum fun j _ => hbj j).trans_eq (hswap_gen _ _)
    _ ≤ (C₀ ^ 2 * m_ball ^ 2 / T.t) * (m_ball ^ 2 * (H0 * T.Hscale)) := mul_le_mul_of_nonneg_left hdd (by positivity)
    _ = C₀ ^ 2 * H0 * m_ball ^ 4 * (T.Hscale / T.t) := by ring
    _ ≤ C₀ ^ 2 * H0 * (M5 ^ 4 * T.t ^ (-(12 * Freedman.uPar))) * (T.Hscale / T.t) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm4 (by positivity)) (by positivity)
    _ = C₀ ^ 2 * H0 * M5 ^ 4 * (T.t ^ (-(12 * Freedman.uPar)) * (T.Hscale / T.t)) := by ring
    _ ≤ C₀ ^ 2 * H0 * M5 ^ 4 * (T.t ^ (200 * Freedman.sPar) * T.Mcap) := mul_le_mul_of_nonneg_left hpowb (by positivity)
    _ = _ := by ring

/-- Pointwise `ℓ²` bound on `defectVecInc` for any surviving site `i ∈ T.Q_test`. -/
private lemma step_S_Z_l2_pt_le {A_pass C_pre : ℝ} {B_cap : ℕ} {T : TileConfig P H s l} {st : TileExecState P H T}
    (hpre : TilePrestateCond P H T A_pass C_pre st) (hsm : TileStepSmallParams P H T C_pre) (hB : T.B_cap ≤ B_cap)
    (hR0_strip : 2 * ((B_cap + 1 : ℕ) : ℝ) * (T.R0 : ℝ) ≤ (1 / 2 : ℝ) * T.t ^ (-3 : ℝ))
    (hCpre_exp : 8 * C_pre * T.t ^ (1.97 : ℝ) ≤ 1)
    {x i : Torus3D H.L} (hx_rem : x ∈ st.remSlots) (hx_act : x ∈ st.curSt.activeSet)
    (hguard : (st.curSt.site x).kind = .coupled → ∀ p ∈ st.curSt.pendingSet, 10 * T.B_cap * T.R0 < ResetGeom.torusLinfDist H.L x p)
    (ξ : Bool) (ω' : TileOmega P H T) (hi : i ∈ T.Q_test) (hi' : i ∈ st.curSt.activeSet \ stepZdel T st x ω') :
    ∑ j : Torus3D H.L, ‖TrialConc.defectVecInc (fun j => tilePhysH T st i j) (fun j => stepFillH T st x ξ ω' i j)
      (tileDiagU T st) (fun j => stepFillU T st x ξ ω' j) j‖ ^ 2 ≤
      constZptS B_cap C_pre P.c_r P.C_r P.c_A P.C_A * T.t ^ (200 * Freedman.sPar) * T.Mcap := by
  have ht0 := T.t_pos; have ht1 := T.t_le_one; have hcr := P.hcr_pos; have hcA := P.hcA_pos
  have hCr : 0 < P.C_r := lt_of_lt_of_le hcr P.hcr_le; have hCA : 0 < P.C_A := lt_of_lt_of_le hcA P.hcA_le
  have hC0 : 0 < C_pre := lt_of_lt_of_le zero_lt_one hpre.hC_ge1
  have hH_nn : 0 ≤ T.Hscale := by unfold TileConfig.Hscale; positivity
  have hMc_nn : 0 ≤ T.Mcap := by unfold TileConfig.Mcap; positivity
  have hiA : i ∈ st.curSt.activeSet := (Finset.mem_sdiff.mp hi').1
  have han := tilePrestate_physH_analytic_bounds hpre
  set C_col := physColConst C_pre P.c_r P.C_r P.c_A P.C_A
  set G := stepGainConst B_cap C_pre P.C_r P.c_A
  set H0 := C_pre + C_pre ^ 4
  set C_d := 2 + C_pre + P.C_r
  set C₀ := max ((C_d + 2 * ((C_pre + P.C_r) / P.c_A) * C_d ^ 2) / P.c_A) (slotGammaMaxConst P.C_r P.c_A)
  set m_ball : ℝ := (((2 * ((T.B_cap + 1) * T.R0) + 1) ^ 3 : ℕ) : ℝ)
  set M5 : ℝ := (5 * ((B_cap + 1 : ℕ) : ℝ)) ^ 3
  have hG_pos := stepGainConst_pos B_cap hpre.hC_ge1 hCr hcA
  have hC0_nn : 0 ≤ C₀ := le_trans (by positivity) (le_max_left _ _)
  have hB_cast : ((T.B_cap + 1 : ℕ) : ℝ) ≤ ((B_cap + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ hB
  have hm_B : m_ball ≤ M5 * T.t ^ (-(3 * Freedman.uPar)) :=
    (m_ball_rpow_le T).trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (by push_cast at hB_cast ⊢; linarith) 3) (Real.rpow_nonneg ht0.le _))
  have hcb : ((cascadeDispBall T).card : ℝ) ≤ m_ball := by dsimp only [m_ball]; exact_mod_cast card_cascadeDispBall_le T
  have hU_le_C : ∀ j ∈ st.curSt.activeSet, ‖tileDiagU T st j‖ ≤ C_pre := fun j hj => by
    have ha1 : T.t ^ Freedman.aStarPar ≤ 1 := Real.rpow_le_one ht0.le ht1 (by unfold Freedman.aStarPar Freedman.sPar; norm_num)
    exact (hpre.hU_cap j hj).trans (by nlinarith)
  have hgain := stepFillH_row_gain_B_le hpre hsm hB hx_rem hx_act hguard ξ ω' hi'
  -- Part 1: ∑_j ‖d_j * U_j‖^2
  have h1_dU : ∑ j : Torus3D H.L, ‖stepFillH T st x ξ ω' i j * tileDiagU T st j‖ ^ 2 ≤
      (G ^ 2 * H0 + G * (120 * 8 ^ 5 * C₀ * P.C_A * C_pre ^ 8 * C_col ^ 2 * M5 ^ 2)) * T.t ^ (200 * Freedman.sPar) * T.Mcap := by
    let B2 := (cascadeDispBall T) ×ˢ (cascadeDispBall T)
    let w : Torus3D H.L × Torus3D H.L → ℝ := fun p => ‖stepDispC T st x ξ ω' p.1 p.2‖ * ‖tilePhysH T st i (x + p.1)‖
    set W := ∑ p ∈ B2, w p
    have hW_eq : W = ∑ δ ∈ cascadeDispBall T, ∑ δ' ∈ cascadeDispBall T, ‖stepDispC T st x ξ ω' δ δ'‖ * ‖tilePhysH T st i (x + δ)‖ :=
      Finset.sum_product ..
    have hW_le : W ≤ G * T.t ^ (Freedman.betaPar * Freedman.uPar) := hW_eq ▸ hgain
    have hd_sq : ∀ j, ‖stepFillH T st x ξ ω' i j‖ ^ 2 ≤ W * ∑ p ∈ B2, w p * ‖tilePhysH T st (x + p.2) j‖ ^ 2 := fun j => by
      have htri : ‖stepFillH T st x ξ ω' i j‖ ≤ ∑ p ∈ B2, w p * ‖tilePhysH T st (x + p.2) j‖ := by
        unfold stepFillH; rw [norm_neg, Finset.sum_product]
        exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun δ _ => (norm_sum_le _ _).trans (Finset.sum_le_sum fun δ' _ => by rw [norm_mul, norm_mul]))
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq B2 (fun p => Real.sqrt (w p)) (fun p => Real.sqrt (w p) * ‖tilePhysH T st (x + p.2) j‖)
      have hl : ∑ p ∈ B2, Real.sqrt (w p) * (Real.sqrt (w p) * ‖tilePhysH T st (x + p.2) j‖) = ∑ p ∈ B2, w p * ‖tilePhysH T st (x + p.2) j‖ :=
        Finset.sum_congr rfl fun p _ => by rw [← mul_assoc, Real.mul_self_sqrt (by positivity)]
      have hr1 : ∑ p ∈ B2, (Real.sqrt (w p)) ^ 2 = W := Finset.sum_congr rfl fun p _ => Real.sq_sqrt (by positivity)
      have hr2 : ∑ p ∈ B2, (Real.sqrt (w p) * ‖tilePhysH T st (x + p.2) j‖) ^ 2 = ∑ p ∈ B2, w p * ‖tilePhysH T st (x + p.2) j‖ ^ 2 :=
        Finset.sum_congr rfl fun p _ => by rw [mul_pow, Real.sq_sqrt (by positivity)]
      rw [hl, hr1, hr2] at hcs
      exact (pow_le_pow_left₀ (norm_nonneg _) htri 2).trans hcs
    have hsum_dU : ∑ j : Torus3D H.L, ‖stepFillH T st x ξ ω' i j * tileDiagU T st j‖ ^ 2 ≤
        W * ∑ p ∈ B2, w p * (∑ j : Torus3D H.L, ‖tilePhysH T st (x + p.2) j‖ ^ 2 * ‖tileDiagU T st j‖ ^ 2) := by
      calc ∑ j : Torus3D H.L, ‖stepFillH T st x ξ ω' i j * tileDiagU T st j‖ ^ 2
          ≤ ∑ j : Torus3D H.L, (W * ∑ p ∈ B2, w p * ‖tilePhysH T st (x + p.2) j‖ ^ 2) * ‖tileDiagU T st j‖ ^ 2 :=
            Finset.sum_le_sum fun j _ => by rw [norm_mul, mul_pow]; exact mul_le_mul_of_nonneg_right (hd_sq j) (sq_nonneg _)
        _ = W * ∑ p ∈ B2, w p * ∑ j : Torus3D H.L, ‖tilePhysH T st (x + p.2) j‖ ^ 2 * ‖tileDiagU T st j‖ ^ 2 := by
            simp_rw [mul_assoc, ← Finset.mul_sum]; congr 1; simp_rw [Finset.sum_mul]
            rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun p _ => by simp_rw [mul_assoc]; rw [← Finset.mul_sum]
    have hpt_p : ∀ p ∈ B2, w p * (∑ j : Torus3D H.L, ‖tilePhysH T st (x + p.2) j‖ ^ 2 * ‖tileDiagU T st j‖ ^ 2) ≤
        w p * (H0 * T.Mcap) + 120 * 8 ^ 5 * C₀ * P.C_A * C_pre ^ 8 * C_col ^ 2 * T.t ^ (9 : ℝ) := fun p hp => by
      set z' := x + p.2
      by_cases hz'A : z' ∈ st.curSt.activeSet
      · by_cases hnear : (ResetGeom.torusLinfDist H.L i z' : ℝ) ≤ T.t ^ (-3 : ℝ)
        · have hS_z' : TrialUpdates.weightedDefectS (tilePhysH T st) (tileDiagU T st) z' ≤ C_pre * T.Mcap := by
            by_cases hzQ : z' ∈ T.Q_test
            · exact (hpre.hS_test z' hzQ hz'A).trans (by nlinarith [hpre.hC_ge1])
            · exact (hpre.hS_strip z' hz'A hzQ ⟨i, hi, by rw [torusLinfDist_symm]; exact hnear⟩).trans
                (mul_le_mul_of_nonneg_left (tileConfig_rExp_bounds T).2.2.1 hC0.le)
          have hdiag : ‖tilePhysH T st z' z'‖ ^ 2 * ‖tileDiagU T st z'‖ ^ 2 ≤ C_pre ^ 4 * T.Mcap := by
            have h1 := pow_le_pow_left₀ (norm_nonneg _) (han.2.1 z' z') 2; rw [mul_pow, Real.sq_sqrt ht0.le] at h1
            have h2 := pow_le_pow_left₀ (norm_nonneg _) (hU_le_C z' hz'A) 2
            have ht_Mc : T.t ≤ T.Mcap := by
              unfold TileConfig.Mcap
              have hlt : T.rExp - P.d_col ≤ 1 := by linarith [(tileConfig_rExp_bounds T).2.1, P.hd_col_pos, show Freedman.deltaPar / 2 + Freedman.etaPar / 4 ≤ 1 by unfold Freedman.deltaPar Freedman.etaPar; norm_num]
              have hle := Real.rpow_le_rpow_of_exponent_ge ht0 ht1 hlt; rw [Real.rpow_one] at hle
              linarith [Real.rpow_pos_of_pos ht0 (T.rExp - P.d_col)]
            calc _ ≤ (C_pre ^ 2 * T.t) * C_pre ^ 2 := mul_le_mul h1 h2 (sq_nonneg _) (by positivity)
              _ = C_pre ^ 4 * T.t := by ring
              _ ≤ C_pre ^ 4 * T.Mcap := mul_le_mul_of_nonneg_left ht_Mc (by positivity)
          have htot : ∑ j : Torus3D H.L, ‖tilePhysH T st z' j‖ ^ 2 * ‖tileDiagU T st j‖ ^ 2 ≤ H0 * T.Mcap := by
            rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ z'),
              show ∑ j ∈ Finset.univ.erase z', ‖tilePhysH T st z' j‖ ^ 2 * ‖tileDiagU T st j‖ ^ 2 =
                TrialUpdates.weightedDefectS (tilePhysH T st) (tileDiagU T st) z' by
                rw [weightedDefectS_eq_erase]; exact Finset.sum_congr rfl fun _ _ => by rw [norm_mul, mul_pow]]
            dsimp only [H0]; linarith
          exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_left htot (by positivity)) (by positivity)
        · have hgt : T.t ^ (-3 : ℝ) < (ResetGeom.torusLinfDist H.L i z' : ℝ) := lt_of_not_ge hnear
          have hd1 : ResetGeom.torusLinfDist H.L x (x + p.1) ≤ (T.B_cap + 1) * T.R0 := by
            rw [torusLinfDist_add_right H.L x p.1, ← torusLinfDist_add_right H.L 0 p.1, zero_add]
            exact (Finset.mem_filter.mp (Finset.mem_product.mp hp).1).2
          have hd2 : ResetGeom.torusLinfDist H.L x z' ≤ (T.B_cap + 1) * T.R0 := by
            rw [show z' = x + p.2 from rfl, torusLinfDist_add_right H.L x p.2, ← torusLinfDist_add_right H.L 0 p.2, zero_add]
            exact (Finset.mem_filter.mp (Finset.mem_product.mp hp).2).2
          have hgap : (ResetGeom.torusLinfDist H.L (x + p.1) z' : ℝ) ≤ (1 / 2 : ℝ) * T.t ^ (-3 : ℝ) := by
            have htri := torusLinfDist_triangle H.L (x + p.1) x z'; rw [torusLinfDist_symm H.L (x + p.1) x] at htri
            have hnat : ResetGeom.torusLinfDist H.L (x + p.1) z' ≤ 2 * (B_cap + 1) * T.R0 := by
              have hb1 : (T.B_cap + 1) * T.R0 ≤ (B_cap + 1) * T.R0 := Nat.mul_le_mul_right _ (Nat.succ_le_succ hB)
              calc ResetGeom.torusLinfDist H.L (x + p.1) z' ≤ ResetGeom.torusLinfDist H.L x (x + p.1) + ResetGeom.torusLinfDist H.L x z' := htri
                _ ≤ (T.B_cap + 1) * T.R0 + (T.B_cap + 1) * T.R0 := Nat.add_le_add hd1 hd2
                _ ≤ (B_cap + 1) * T.R0 + (B_cap + 1) * T.R0 := Nat.add_le_add hb1 hb1
                _ = 2 * (B_cap + 1) * T.R0 := by ring
            exact (by exact_mod_cast hnat : (ResetGeom.torusLinfDist H.L (x + p.1) z' : ℝ) ≤ 2 * ((B_cap + 1 : ℕ) : ℝ) * (T.R0 : ℝ)).trans hR0_strip
          have hdist_inf : (1 / 2 : ℝ) * T.t ^ (-3 : ℝ) ≤ (ResetGeom.torusLinfDist H.L i (x + p.1) : ℝ) := by
            have htri : (ResetGeom.torusLinfDist H.L i z' : ℝ) ≤ (ResetGeom.torusLinfDist H.L i (x + p.1) : ℝ) + (ResetGeom.torusLinfDist H.L (x + p.1) z' : ℝ) := by
              exact_mod_cast torusLinfDist_triangle H.L i (x + p.1) z'
            linarith
          have hdist_p1 : (1 / 2 : ℝ) * T.t ^ (-3 : ℝ) ≤ (ResetGeom.torusL1Dist H.L i (x + p.1) : ℝ) :=
            hdist_inf.trans (by exact_mod_cast torusLinfDist_le_torusL1Dist H.L i (x + p.1))
          have hh_p1 : ‖tilePhysH T st i (x + p.1)‖ ≤ 120 * 8 ^ 5 * P.C_A * C_pre ^ 6 * T.t ^ (19 / 2 : ℝ) := by
            by_cases hp1A : x + p.1 ∈ st.curSt.activeSet
            · have hne : i ≠ x + p.1 := fun h => by
                rw [← h, torusLinfDist_self, Nat.cast_zero] at hdist_inf; linarith [Real.rpow_pos_of_pos ht0 (-3 : ℝ)]
              have hC_103 : C_pre * T.t ^ (-1.03 : ℝ) ≤ (1 / 8 : ℝ) * T.t ^ (-3 : ℝ) := by
                have hadd : T.t ^ (1.97 : ℝ) * T.t ^ (-3 : ℝ) = T.t ^ (-1.03 : ℝ) := by rw [← Real.rpow_add ht0]; congr 1; norm_num
                have hm := mul_le_mul_of_nonneg_right hCpre_exp (Real.rpow_nonneg ht0.le (-3 : ℝ))
                linarith [show 8 * C_pre * T.t ^ (1.97 : ℝ) * T.t ^ (-3 : ℝ) = 8 * C_pre * T.t ^ (-1.03 : ℝ) by rw [mul_assoc, hadd]]
              have hG_bd : ‖st.fullG i (x + p.1)‖ ≤ (C_pre / T.t) * Real.exp (-(T.t ^ (-2 : ℝ) / (8 * C_pre))) := by
                refine (hpre.hG_exp i hiA (x + p.1) hp1A).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity))
                have hmax : (1 / 8 : ℝ) * T.t ^ (-3 : ℝ) ≤ max 0 ((ResetGeom.torusL1Dist H.L i (x + p.1) : ℝ) / 2 - C_pre * T.t ^ (-1.03 : ℝ)) :=
                  le_trans (by linarith) (le_max_right 0 _)
                have hm := mul_le_mul_of_nonneg_left hmax (show 0 ≤ T.t / C_pre by positivity)
                have ht2 : T.t * T.t ^ (-3 : ℝ) = T.t ^ (-2 : ℝ) := by
                  conv_lhs => lhs; rw [← Real.rpow_one T.t]
                  rw [← Real.rpow_add ht0]; congr 1; norm_num
                have heq : T.t / C_pre * ((1 / 8 : ℝ) * T.t ^ (-3 : ℝ)) = T.t ^ (-2 : ℝ) / (8 * C_pre) := by rw [← ht2]; ring
                linarith
              have hexp : Real.exp (-(T.t ^ (-2 : ℝ) / (8 * C_pre))) ≤ 120 * (8 * C_pre) ^ 5 * T.t ^ (10 : ℝ) := by
                set y := T.t ^ (-2 : ℝ) / (8 * C_pre)
                rw [Real.exp_neg, ← one_div]
                refine (one_div_le_one_div_of_le (by positivity) (pow_five_div_120_le_exp (by positivity : 0 ≤ y))).trans_eq ?_
                have hy5 : (T.t ^ (-2 : ℝ)) ^ 5 = (T.t ^ (10 : ℝ))⁻¹ := by
                  rw [← Real.rpow_natCast, ← Real.rpow_mul ht0.le, show (-2 : ℝ) * (5 : ℕ) = -(10 : ℝ) by norm_num, Real.rpow_neg ht0.le]
                dsimp only [y]; rw [div_pow, hy5]; field_simp [(Real.rpow_pos_of_pos ht0 (10 : ℝ)).ne', hC0.ne']
              have hh_eq : ‖tilePhysH T st i (x + p.1)‖ ≤ P.C_A * Real.sqrt T.t * ‖st.fullG i (x + p.1)‖ := by
                simp only [tilePhysH, hiA, hp1A, and_self, ↓reduceIte, tilePhysW, TrialUpdates.physW, hne, false_and, sub_zero,
                  norm_mul, Complex.norm_of_nonneg (Real.sqrt_nonneg _)]
                have hA : ‖st.sqrtA i‖ * ‖st.sqrtA (x + p.1)‖ ≤ P.C_A := by
                  refine le_of_sq_le_sq ?_ hCA.le
                  rw [mul_pow, show ‖st.sqrtA i‖ ^ 2 = ‖tileSiteA T st i‖ by rw [← hpre.hsqA i hiA, norm_mul, sq],
                    show ‖st.sqrtA (x + p.1)‖ ^ 2 = ‖tileSiteA T st (x + p.1)‖ by rw [← hpre.hsqA _ hp1A, norm_mul, sq], sq]
                  exact mul_le_mul (hpre.hA_bounds i hiA).2 (hpre.hA_bounds _ hp1A).2 (norm_nonneg _) hCA.le
                calc Real.sqrt T.t * (‖st.sqrtA i‖ * ‖st.fullG i (x + p.1)‖ * ‖st.sqrtA (x + p.1)‖)
                    = (‖st.sqrtA i‖ * ‖st.sqrtA (x + p.1)‖) * (Real.sqrt T.t * ‖st.fullG i (x + p.1)‖) := by ring
                  _ ≤ P.C_A * (Real.sqrt T.t * ‖st.fullG i (x + p.1)‖) := mul_le_mul_of_nonneg_right hA (by positivity)
                  _ = _ := by ring
              calc ‖tilePhysH T st i (x + p.1)‖
                  ≤ P.C_A * Real.sqrt T.t * ((C_pre / T.t) * (120 * (8 * C_pre) ^ 5 * T.t ^ (10 : ℝ))) :=
                    hh_eq.trans (mul_le_mul_of_nonneg_left (hG_bd.trans (mul_le_mul_of_nonneg_left hexp (by positivity))) (by positivity))
                _ = 120 * 8 ^ 5 * P.C_A * C_pre ^ 6 * (Real.sqrt T.t / T.t * T.t ^ (10 : ℝ)) := by ring
                _ = 120 * 8 ^ 5 * P.C_A * C_pre ^ 6 * T.t ^ (19 / 2 : ℝ) := by
                    congr 1; rw [Real.sqrt_eq_rpow, div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add ht0, ← Real.rpow_add ht0]; congr 1; norm_num
            · simp [tilePhysH, hp1A]; positivity
          have hUsum : ∑ j : Torus3D H.L, ‖tilePhysH T st z' j‖ ^ 2 * ‖tileDiagU T st j‖ ^ 2 ≤ C_col ^ 2 * C_pre ^ 2 := by
            have h1 : ∀ j, ‖tilePhysH T st z' j‖ ^ 2 * ‖tileDiagU T st j‖ ^ 2 ≤ ‖tilePhysH T st z' j‖ ^ 2 * C_pre ^ 2 := fun j => by
              by_cases hjA : j ∈ st.curSt.activeSet
              · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hU_le_C j hjA) 2) (sq_nonneg _)
              · simp [tilePhysH, hjA]
            exact (Finset.sum_le_sum fun j _ => h1 j).trans (by rw [← Finset.sum_mul]; exact mul_le_mul_of_nonneg_right (han.2.2.1 z') (sq_nonneg _))
          have hw_le : w p ≤ 120 * 8 ^ 5 * C₀ * P.C_A * C_pre ^ 6 * T.t ^ (9 : ℝ) := by
            dsimp only [w]
            calc _ ≤ (C₀ / Real.sqrt T.t) * (120 * 8 ^ 5 * P.C_A * C_pre ^ 6 * T.t ^ (19 / 2 : ℝ)) :=
                  mul_le_mul (stepDispC_entry_norm_le hpre hsm hx_rem ξ ω' p.1 p.2) hh_p1 (norm_nonneg _) (by positivity)
              _ = 120 * 8 ^ 5 * C₀ * P.C_A * C_pre ^ 6 * (T.t ^ (19 / 2 : ℝ) / Real.sqrt T.t) := by ring
              _ = 120 * 8 ^ 5 * C₀ * P.C_A * C_pre ^ 6 * T.t ^ (9 : ℝ) := by
                  congr 1; rw [Real.sqrt_eq_rpow, div_eq_mul_inv, ← Real.rpow_neg ht0.le, ← Real.rpow_add ht0]; congr 1; norm_num
          exact le_add_of_nonneg_of_le (by positivity) ((mul_le_mul hw_le hUsum (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)).trans_eq (by ring))
      · rw [Finset.sum_eq_zero fun j _ => by simp [tilePhysH, hz'A], mul_zero]; positivity
    have hinner_bd : ∑ p ∈ B2, w p * (∑ j : Torus3D H.L, ‖tilePhysH T st (x + p.2) j‖ ^ 2 * ‖tileDiagU T st j‖ ^ 2) ≤
        W * (H0 * T.Mcap) + 120 * 8 ^ 5 * C₀ * P.C_A * C_pre ^ 8 * C_col ^ 2 * M5 ^ 2 * T.t ^ (9 - 6 * Freedman.uPar) := by
      have h1 := (Finset.sum_le_sum hpt_p).trans_eq (Finset.sum_add_distrib)
      rw [← Finset.sum_mul, Finset.sum_const, nsmul_eq_mul] at h1
      have hB2_c : (B2.card : ℝ) ≤ M5 ^ 2 * T.t ^ (-(6 * Freedman.uPar)) := by
        rw [Finset.card_product, Nat.cast_mul, ← sq]
        have hsq := pow_le_pow_left₀ (Nat.cast_nonneg _) (hcb.trans hm_B) 2
        rw [mul_pow, ← Real.rpow_natCast (T.t ^ (-(3 * Freedman.uPar))) 2, ← Real.rpow_mul ht0.le] at hsq
        convert hsq using 3; push_cast; ring
      have h2 : (B2.card : ℝ) * (120 * 8 ^ 5 * C₀ * P.C_A * C_pre ^ 8 * C_col ^ 2 * T.t ^ (9 : ℝ)) ≤
          120 * 8 ^ 5 * C₀ * P.C_A * C_pre ^ 8 * C_col ^ 2 * M5 ^ 2 * T.t ^ (9 - 6 * Freedman.uPar) := by
        calc _ ≤ (M5 ^ 2 * T.t ^ (-(6 * Freedman.uPar))) * (120 * 8 ^ 5 * C₀ * P.C_A * C_pre ^ 8 * C_col ^ 2 * T.t ^ (9 : ℝ)) :=
              mul_le_mul_of_nonneg_right hB2_c (by positivity)
          _ = 120 * 8 ^ 5 * C₀ * P.C_A * C_pre ^ 8 * C_col ^ 2 * M5 ^ 2 * (T.t ^ (-(6 * Freedman.uPar)) * T.t ^ (9 : ℝ)) := by ring
          _ = _ := by rw [← Real.rpow_add ht0]; congr 2; ring
      linarith
    have hpow1 : T.t ^ (2 * Freedman.betaPar * Freedman.uPar) ≤ T.t ^ (200 * Freedman.sPar) :=
      Real.rpow_le_rpow_of_exponent_ge ht0 ht1 (by unfold Freedman.betaPar Freedman.uPar Freedman.sPar; norm_num)
    have hpow2 : T.t ^ (Freedman.betaPar * Freedman.uPar) * T.t ^ (9 - 6 * Freedman.uPar) ≤ T.t ^ (200 * Freedman.sPar) * T.Mcap := by
      unfold TileConfig.Mcap
      have hexp : 200 * Freedman.sPar + (T.rExp - P.d_col) ≤ Freedman.betaPar * Freedman.uPar + (9 - 6 * Freedman.uPar) := by
        have hhi := (tileConfig_rExp_bounds T).2.1
        have : 200 * Freedman.sPar + (Freedman.deltaPar / 2 + Freedman.etaPar / 4) ≤ Freedman.betaPar * Freedman.uPar + (9 - 6 * Freedman.uPar) := by
          unfold Freedman.sPar Freedman.deltaPar Freedman.etaPar Freedman.betaPar Freedman.uPar; norm_num
        linarith [P.hd_col_pos]
      rw [← Real.rpow_add ht0]
      exact (Real.rpow_le_rpow_of_exponent_ge ht0 ht1 hexp).trans (by
        rw [Real.rpow_add ht0, mul_left_comm]
        linarith [mul_pos (Real.rpow_pos_of_pos ht0 (200 * Freedman.sPar)) (Real.rpow_pos_of_pos ht0 (T.rExp - P.d_col))])
    have hW2 : W ^ 2 ≤ G ^ 2 * T.t ^ (200 * Freedman.sPar) := by
      have hsq := pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => by positivity) hW_le 2
      rw [mul_pow, ← Real.rpow_natCast (T.t ^ _) 2, ← Real.rpow_mul ht0.le] at hsq
      refine hsq.trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
      convert hpow1 using 2; push_cast; ring
    calc _ ≤ W ^ 2 * (H0 * T.Mcap) + W * (120 * 8 ^ 5 * C₀ * P.C_A * C_pre ^ 8 * C_col ^ 2 * M5 ^ 2 * T.t ^ (9 - 6 * Freedman.uPar)) := by
          have := hsum_dU.trans (mul_le_mul_of_nonneg_left hinner_bd (Finset.sum_nonneg fun _ _ => by positivity)); linarith
      _ ≤ (G ^ 2 * T.t ^ (200 * Freedman.sPar)) * (H0 * T.Mcap) +
          (G * T.t ^ (Freedman.betaPar * Freedman.uPar)) * (120 * 8 ^ 5 * C₀ * P.C_A * C_pre ^ 8 * C_col ^ 2 * M5 ^ 2 * T.t ^ (9 - 6 * Freedman.uPar)) :=
          add_le_add (mul_le_mul_of_nonneg_right hW2 (by positivity)) (mul_le_mul_of_nonneg_right hW_le (by positivity))
      _ ≤ (G ^ 2 * H0) * T.t ^ (200 * Freedman.sPar) * T.Mcap +
          G * (120 * 8 ^ 5 * C₀ * P.C_A * C_pre ^ 8 * C_col ^ 2 * M5 ^ 2) * (T.t ^ (200 * Freedman.sPar) * T.Mcap) := by
          have h2 := mul_le_mul_of_nonneg_left hpow2 (show 0 ≤ G * (120 * 8 ^ 5 * C₀ * P.C_A * C_pre ^ 8 * C_col ^ 2 * M5 ^ 2) by positivity)
          linarith
      _ = _ := by ring
  -- Part 2: factored into `step_S_b_l2_pt_le`
  have hb_sum := step_S_b_l2_pt_le hpre hsm hB hx_rem ξ ω'
  -- Part 3: combine d U, h b, d b
  have h2_hb : ∑ j : Torus3D H.L, ‖tilePhysH T st i j * stepFillU T st x ξ ω' j‖ ^ 2 ≤
      C_pre ^ 2 * C₀ ^ 2 * H0 * M5 ^ 4 * T.t ^ (200 * Freedman.sPar) * T.Mcap := by
    have hpt : ∀ j, ‖tilePhysH T st i j * stepFillU T st x ξ ω' j‖ ^ 2 ≤ C_pre ^ 2 * (T.t * ‖stepFillU T st x ξ ω' j‖ ^ 2) := fun j => by
      rw [norm_mul, mul_pow]
      have h1 := pow_le_pow_left₀ (norm_nonneg _) (han.2.1 i j) 2; rw [mul_pow, Real.sq_sqrt ht0.le] at h1
      exact (mul_le_mul_of_nonneg_right h1 (sq_nonneg _)).trans_eq (by ring)
    calc _ ≤ C_pre ^ 2 * (T.t * ∑ j : Torus3D H.L, ‖stepFillU T st x ξ ω' j‖ ^ 2) := by
          rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_le_sum fun j _ => (hpt j).trans_eq (by ring)
      _ ≤ _ := (mul_le_mul_of_nonneg_left hb_sum (sq_nonneg _)).trans_eq (by ring)
  have h3_db : ∑ j : Torus3D H.L, ‖stepFillH T st x ξ ω' i j * stepFillU T st x ξ ω' j‖ ^ 2 ≤
      G ^ 2 * C_pre ^ 2 * C₀ ^ 2 * H0 * M5 ^ 4 * T.t ^ (200 * Freedman.sPar) * T.Mcap := by
    have hd_pt : ∀ j, ‖stepFillH T st x ξ ω' i j‖ ≤ G * C_pre * Real.sqrt T.t := fun j => by
      have htri : ‖stepFillH T st x ξ ω' i j‖ ≤ (∑ δ ∈ cascadeDispBall T, ∑ δ' ∈ cascadeDispBall T,
          ‖stepDispC T st x ξ ω' δ δ'‖ * ‖tilePhysH T st i (x + δ)‖) * (C_pre * Real.sqrt T.t) := by
        unfold stepFillH; rw [norm_neg, Finset.sum_mul]
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun δ _ => ?_)
        rw [Finset.sum_mul]; refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun δ' _ => ?_)
        rw [norm_mul, norm_mul]; exact mul_le_mul_of_nonneg_left (han.2.1 (x + δ') j) (by positivity)
      have hbu1 : T.t ^ (Freedman.betaPar * Freedman.uPar) ≤ 1 := Real.rpow_le_one ht0.le ht1 (by unfold Freedman.betaPar Freedman.uPar; norm_num)
      have hG1 : G * T.t ^ (Freedman.betaPar * Freedman.uPar) ≤ G := mul_le_of_le_one_right hG_pos.le hbu1
      exact htri.trans ((mul_le_mul_of_nonneg_right (hgain.trans hG1) (mul_nonneg hC0.le (Real.sqrt_nonneg _))).trans_eq (by ring))
    have hpt : ∀ j, ‖stepFillH T st x ξ ω' i j * stepFillU T st x ξ ω' j‖ ^ 2 ≤ G ^ 2 * C_pre ^ 2 * (T.t * ‖stepFillU T st x ξ ω' j‖ ^ 2) := fun j => by
      rw [norm_mul, mul_pow]
      have h1 := pow_le_pow_left₀ (norm_nonneg _) (hd_pt j) 2; rw [mul_pow, mul_pow, Real.sq_sqrt ht0.le] at h1
      exact (mul_le_mul_of_nonneg_right h1 (sq_nonneg _)).trans_eq (by ring)
    calc _ ≤ G ^ 2 * C_pre ^ 2 * (T.t * ∑ j : Torus3D H.L, ‖stepFillU T st x ξ ω' j‖ ^ 2) := by
          rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_le_sum fun j _ => (hpt j).trans_eq (by ring)
      _ ≤ _ := (mul_le_mul_of_nonneg_left hb_sum (by positivity)).trans_eq (by ring)
  have h3sq : ∀ a b c : ℂ, ‖a + b + c‖ ^ 2 ≤ 3 * ‖a‖ ^ 2 + 3 * ‖b‖ ^ 2 + 3 * ‖c‖ ^ 2 := fun a b c => by
    have h1 := (norm_add_le (a + b) c).trans (add_le_add (norm_add_le a b) le_rfl)
    have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    nlinarith [sq_nonneg (‖a‖ - ‖b‖), sq_nonneg (‖a‖ - ‖c‖), sq_nonneg (‖b‖ - ‖c‖)]
  calc ∑ j : Torus3D H.L, ‖TrialConc.defectVecInc (fun j => tilePhysH T st i j) (fun j => stepFillH T st x ξ ω' i j)
        (tileDiagU T st) (fun j => stepFillU T st x ξ ω' j) j‖ ^ 2
      ≤ 3 * (∑ j, ‖stepFillH T st x ξ ω' i j * tileDiagU T st j‖ ^ 2) +
        3 * (∑ j, ‖tilePhysH T st i j * stepFillU T st x ξ ω' j‖ ^ 2) +
        3 * (∑ j, ‖stepFillH T st x ξ ω' i j * stepFillU T st x ξ ω' j‖ ^ 2) := by
        simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_le_sum fun j _ => h3sq _ _ _
    _ ≤ constZptS B_cap C_pre P.c_r P.C_r P.c_A P.C_A * T.t ^ (200 * Freedman.sPar) * T.Mcap := by
        unfold constZptS; dsimp only; linarith

/-- Deterministic one-step jump bound for `S_i`. -/
private lemma step_S_pointwise_jump_le {A_pass C_pre : ℝ} {B_cap : ℕ} {T : TileConfig P H s l}
    (st0 : GlobalStageState H.L) (initSign : Torus3D H.L → Bool)
    {k : ℕ} (hk : k < T.numSlots) (hB : T.B_cap ≤ B_cap) (hC_ge1 : 1 ≤ C_pre)
    (hpre_k : ∀ ω, (runTilePrefix T st0 initSign A_pass k ω).stopped = false →
      TilePrestateCond P H T A_pass C_pre (runTilePrefix T st0 initSign A_pass k ω))
    (hsm : TileStepSmallParams P H T C_pre)
    (hR0_strip : 2 * ((B_cap + 1 : ℕ) : ℝ) * (T.R0 : ℝ) ≤ (1 / 2 : ℝ) * T.t ^ (-3 : ℝ))
    (hCpre_exp : 8 * C_pre * T.t ^ (1.97 : ℝ) ≤ 1)
    {i : Torus3D H.L} (hi : i ∈ T.Q_test) (ω : TileOmega P H T) :
    |(runTilePrefix T st0 initSign A_pass (k + 1) ω).recS i - (runTilePrefix T st0 initSign A_pass k ω).recS i| ≤
      constJumpS B_cap C_pre P.c_r P.C_r P.c_A P.C_A * T.t ^ (100 * Freedman.sPar) * T.Mcap := by
  have ht0 := T.t_pos; have ht1 := T.t_le_one; have hcr := P.hcr_pos; have hcA := P.hcA_pos
  have hC0 : 0 < C_pre := by linarith
  have hMc_nn : 0 ≤ T.Mcap := by unfold TileConfig.Mcap; positivity
  have hJ_pos := (constS_pos B_cap hC_ge1 hcr P.hcr_le hcA P.hcA_le).2.1
  set st := runTilePrefix T st0 initSign A_pass k ω
  cases hstop : st.stopped
  · have hpre := hpre_k ω hstop
    have hlen : st.remSlots.length = T.numSlots - k := (runTilePrefix_remSlots_invariants T st0 initSign A_pass k ω).1 hstop hk.le
    set x := st.remSlots[(omegaLehmer T ω ⟨k, hk⟩).val]'(by rw [hlen]; exact (omegaLehmer T ω ⟨k, hk⟩).isLt)
    set ξ := omegaAuxBit T ω ⟨k, hk⟩
    have hself := stepOverride_self T st0 initSign A_pass hk ω
    have hdec := stepTileExec_step_decomp st0 initSign hk ω hstop hpre hsm (omegaLehmer T ω ⟨k, hk⟩) ξ (fun c => ω c.1)
    dsimp only [ξ] at hdec; simp only [hself] at hdec
    rw [hdec.2.2.2.2.2.2.1 i, hdec.1]
    by_cases hi' : i ∈ st.curSt.activeSet \ stepZdel T st x ω
    · rw [ite_eq_left hi']
      have hiA : i ∈ st.curSt.activeSet := (Finset.mem_sdiff.mp hi').1
      have hx_rem : x ∈ st.remSlots := List.getElem_mem _
      by_cases hx_act : x ∈ st.curSt.activeSet
      · have hguard := runTilePrefix_coupled_guard_sep T st0 initSign A_pass k ω x hx_rem
        have hZ_l2 := step_S_Z_l2_pt_le hpre hsm hB hR0_strip hCpre_exp hx_rem hx_act hguard ξ ω hi hi'
        have hwd := TrialConc.weightedDefectStep_eq (fun j => tilePhysH T st i j) (fun j => stepFillH T st x ξ ω i j)
          (tileDiagU T st) (fun j => stepFillU T st x ξ ω j) i
        set Zvec := TrialConc.defectVecInc (fun j => tilePhysH T st i j) (fun j => stepFillH T st x ξ ω i j)
          (tileDiagU T st) (fun j => stepFillU T st x ξ ω j)
        have hsum_eq : ∑ j ∈ Finset.univ.erase i, (‖(tilePhysH T st i j + stepFillH T st x ξ ω i j) * (tileDiagU T st j + stepFillU T st x ξ ω j)‖ ^ 2 -
            ‖tilePhysH T st i j * tileDiagU T st j‖ ^ 2) =
            2 * (∑ j ∈ Finset.univ.erase i, (star (tilePhysH T st i j * tileDiagU T st j) * Zvec j).re) +
              ∑ j ∈ Finset.univ.erase i, ‖Zvec j‖ ^ 2 := by
          rw [Finset.sum_sub_distrib]; exact hwd
        rw [hsum_eq]
        set Zpt := constZptS B_cap C_pre P.c_r P.C_r P.c_A P.C_A
        set M5 : ℝ := (5 * ((B_cap + 1 : ℕ) : ℝ)) ^ 3
        have hZpt_nn : 0 ≤ Zpt := (constS_pos B_cap hC_ge1 hcr P.hcr_le hcA P.hcA_le).1.le
        have hs100 : T.t ^ (200 * Freedman.sPar) ≤ T.t ^ (100 * Freedman.sPar) :=
          Real.rpow_le_rpow_of_exponent_ge ht0 ht1 (by unfold Freedman.sPar; norm_num)
        have hZ_er : ∑ j ∈ Finset.univ.erase i, ‖Zvec j‖ ^ 2 ≤ Zpt * T.t ^ (100 * Freedman.sPar) * T.Mcap :=
          ((Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _).trans hZ_l2).trans
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs100 hZpt_nn) hMc_nn)
        have hlin : |2 * ∑ j ∈ Finset.univ.erase i, (star (tilePhysH T st i j * tileDiagU T st j) * Zvec j).re| ≤
            2 * Real.sqrt Zpt * T.t ^ (100 * Freedman.sPar) * T.Mcap := by
          rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          have h1 : |∑ j ∈ Finset.univ.erase i, (star (tilePhysH T st i j * tileDiagU T st j) * Zvec j).re| ≤
              ∑ j ∈ Finset.univ.erase i, ‖tilePhysH T st i j * tileDiagU T st j‖ * ‖Zvec j‖ :=
            (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ =>
              (Complex.abs_re_le_norm _).trans (by rw [norm_mul, norm_star]))
          have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ.erase i) (fun j => ‖tilePhysH T st i j * tileDiagU T st j‖) (fun j => ‖Zvec j‖)
          have hSi : ∑ j ∈ Finset.univ.erase i, ‖tilePhysH T st i j * tileDiagU T st j‖ ^ 2 ≤ T.Mcap := by
            rw [← weightedDefectS_eq_erase]; exact hpre.hS_test i hi hiA
          have hZ2 : ∑ j ∈ Finset.univ.erase i, ‖Zvec j‖ ^ 2 ≤ Zpt * T.t ^ (200 * Freedman.sPar) * T.Mcap :=
            (Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _).trans hZ_l2
          have hsq_bd : (∑ j ∈ Finset.univ.erase i, ‖tilePhysH T st i j * tileDiagU T st j‖ * ‖Zvec j‖) ^ 2 ≤
              (Real.sqrt Zpt * T.t ^ (100 * Freedman.sPar) * T.Mcap) ^ 2 := by
            refine hcs.trans ((mul_le_mul hSi hZ2 (Finset.sum_nonneg fun _ _ => sq_nonneg _) hMc_nn).trans_eq ?_)
            rw [mul_pow, mul_pow, Real.sq_sqrt hZpt_nn, ← Real.rpow_natCast (T.t ^ _) 2, ← Real.rpow_mul ht0.le]
            have : (100 * Freedman.sPar) * (2 : ℕ) = 200 * Freedman.sPar := by push_cast; ring
            rw [this]; ring
          have hle := le_of_sq_le_sq hsq_bd (by positivity)
          linarith [h1.trans hle]
        have hV_bd : ∑ j ∈ stepZdel T st x ω, ‖(tilePhysH T st i j + stepFillH T st x ξ ω i j) * (tileDiagU T st j + stepFillU T st x ξ ω j)‖ ^ 2 ≤
            (2 * M5 * C_pre ^ 4 + 2 * Zpt) * T.t ^ (100 * Freedman.sPar) * T.Mcap := by
          have han := tilePrestate_physH_analytic_bounds hpre
          have hZ_card : ((stepZdel T st x ω).card : ℝ) ≤ M5 * T.t ^ (-(3 * Freedman.uPar)) := by
            have hsub : stepZdel T st x ω ⊆ Finset.univ.filter (fun z => ResetGeom.torusLinfDist H.L x z ≤ (T.B_cap + 1) * T.R0) :=
              fun z hz => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdec.2.2.1 z hz⟩
            have h1 : ((stepZdel T st x ω).card : ℝ) ≤ (((2 * ((T.B_cap + 1) * T.R0) + 1) ^ 3 : ℕ) : ℝ) := by
              exact_mod_cast (Finset.card_le_card hsub).trans (card_torusLinfBall_le H.L x ((T.B_cap + 1) * T.R0))
            have hB_cast : ((T.B_cap + 1 : ℕ) : ℝ) ≤ ((B_cap + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ hB
            exact h1.trans ((m_ball_rpow_le T).trans (mul_le_mul_of_nonneg_right
              (pow_le_pow_left₀ (by positivity) (by push_cast at hB_cast ⊢; linarith) 3) (Real.rpow_nonneg ht0.le _)))
          have hV1 : ∑ j ∈ stepZdel T st x ω, ‖tilePhysH T st i j * tileDiagU T st j‖ ^ 2 ≤ M5 * C_pre ^ 4 * T.t ^ (100 * Freedman.sPar) * T.Mcap := by
            have hpt : ∀ j ∈ stepZdel T st x ω, ‖tilePhysH T st i j * tileDiagU T st j‖ ^ 2 ≤ C_pre ^ 4 * T.t := fun j hj => by
              have hjA := hdec.2.1 hj
              rw [norm_mul, mul_pow]
              have h1 := pow_le_pow_left₀ (norm_nonneg _) (han.2.1 i j) 2; rw [mul_pow, Real.sq_sqrt ht0.le] at h1
              have ha1 : T.t ^ Freedman.aStarPar ≤ 1 := Real.rpow_le_one ht0.le ht1 (by unfold Freedman.aStarPar Freedman.sPar; norm_num)
              have hUj : ‖tileDiagU T st j‖ ≤ C_pre := (hpre.hU_cap j hjA).trans (by nlinarith [ha1, hC0])
              have h2 := pow_le_pow_left₀ (norm_nonneg _) hUj 2
              exact (mul_le_mul h1 h2 (sq_nonneg _) (by positivity)).trans_eq (by ring)
            have hpow : T.t ^ (-(3 * Freedman.uPar)) * T.t ≤ T.t ^ (100 * Freedman.sPar) * T.Mcap := by
              unfold TileConfig.Mcap
              conv_lhs => rhs; rw [← Real.rpow_one T.t]
              rw [← Real.rpow_add ht0]
              have hexp : 100 * Freedman.sPar + (T.rExp - P.d_col) ≤ -(3 * Freedman.uPar) + 1 := by
                have hhi := (tileConfig_rExp_bounds T).2.1
                have : 100 * Freedman.sPar + (Freedman.deltaPar / 2 + Freedman.etaPar / 4) ≤ -(3 * Freedman.uPar) + 1 := by
                  unfold Freedman.sPar Freedman.deltaPar Freedman.etaPar Freedman.uPar; norm_num
                linarith [P.hd_col_pos]
              exact (Real.rpow_le_rpow_of_exponent_ge ht0 ht1 hexp).trans (by
                rw [Real.rpow_add ht0, mul_left_comm]
                linarith [mul_pos (Real.rpow_pos_of_pos ht0 (100 * Freedman.sPar)) (Real.rpow_pos_of_pos ht0 (T.rExp - P.d_col))])
            calc _ ≤ ((stepZdel T st x ω).card : ℝ) * (C_pre ^ 4 * T.t) :=
                  (Finset.sum_le_sum hpt).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul])
              _ ≤ (M5 * T.t ^ (-(3 * Freedman.uPar))) * (C_pre ^ 4 * T.t) := mul_le_mul_of_nonneg_right hZ_card (by positivity)
              _ = M5 * C_pre ^ 4 * (T.t ^ (-(3 * Freedman.uPar)) * T.t) := by ring
              _ ≤ M5 * C_pre ^ 4 * (T.t ^ (100 * Freedman.sPar) * T.Mcap) := mul_le_mul_of_nonneg_left hpow (by positivity)
              _ = _ := by ring
          calc _ ≤ 2 * (∑ j ∈ stepZdel T st x ω, ‖tilePhysH T st i j * tileDiagU T st j‖ ^ 2) + 2 * (∑ j ∈ stepZdel T st x ω, ‖Zvec j‖ ^ 2) := by
                rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
                refine Finset.sum_le_sum fun j _ => ?_
                have hprod : (tilePhysH T st i j + stepFillH T st x ξ ω i j) * (tileDiagU T st j + stepFillU T st x ξ ω j) =
                    tilePhysH T st i j * tileDiagU T st j + Zvec j := by dsimp only [Zvec, TrialConc.defectVecInc]; ring
                rw [hprod]; exact (TrialConc.norm_add_sq_and_pow_four_le _ _).1
            _ ≤ 2 * (M5 * C_pre ^ 4 * T.t ^ (100 * Freedman.sPar) * T.Mcap) + 2 * (Zpt * T.t ^ (100 * Freedman.sPar) * T.Mcap) :=
                add_le_add (mul_le_mul_of_nonneg_left hV1 (by norm_num))
                  (mul_le_mul_of_nonneg_left (((Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _).trans hZ_l2).trans
                    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs100 hZpt_nn) hMc_nn)) (by norm_num))
            _ = _ := by ring
        have hV_nn : 0 ≤ ∑ j ∈ stepZdel T st x ω, ‖(tilePhysH T st i j + stepFillH T st x ξ ω i j) * (tileDiagU T st j + stepFillU T st x ξ ω j)‖ ^ 2 :=
          Finset.sum_nonneg fun _ _ => sq_nonneg _
        have hZ_nn : 0 ≤ ∑ j ∈ Finset.univ.erase i, ‖Zvec j‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
        have htri := (abs_sub (2 * ∑ j ∈ Finset.univ.erase i, (star (tilePhysH T st i j * tileDiagU T st j) * Zvec j).re + ∑ j ∈ Finset.univ.erase i, ‖Zvec j‖ ^ 2)
          (∑ j ∈ stepZdel T st x ω, ‖(tilePhysH T st i j + stepFillH T st x ξ ω i j) * (tileDiagU T st j + stepFillU T st x ξ ω j)‖ ^ 2)).trans
          (add_le_add ((abs_add_le _ _).trans (add_le_add hlin ((le_of_eq (abs_of_nonneg hZ_nn)).trans hZ_er)))
            ((le_of_eq (abs_of_nonneg hV_nn)).trans hV_bd))
        unfold constJumpS; dsimp only; linarith
      · have ht : (st.curSt.site x).kind = .terminal := by by_contra h; exact hx_act (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
        have hH0 : ∀ a b, stepFillH T st x ξ ω a b = 0 := fun _ _ => by unfold stepFillH; simp [stepDispC, ht]
        have hU0 : ∀ a, stepFillU T st x ξ ω a = 0 := fun _ => by unfold stepFillU; simp [hH0]
        have hZ0 : stepZdel T st x ω = ∅ := by unfold stepZdel; simp [ht]
        have hz : ∑ j ∈ Finset.univ.erase i, (‖(tilePhysH T st i j + stepFillH T st x ξ ω i j) * (tileDiagU T st j + stepFillU T st x ξ ω j)‖ ^ 2 -
            ‖tilePhysH T st i j * tileDiagU T st j‖ ^ 2) = 0 :=
          Finset.sum_eq_zero fun j _ => by rw [hH0, hU0, add_zero, add_zero, sub_self]
        rw [hz, hZ0, Finset.sum_empty, sub_self, abs_zero]; positivity
    · rw [ite_eq_right hi', abs_zero]; positivity
  · change |(stepTileExec T A_pass ω st).recS i - st.recS i| ≤ _
    rw [(stepTileExec_stopped_increments_zero T A_pass ω st hstop).2.2.2.2.1, sub_self, abs_zero]; positivity

/-- Factored `b - b0` cascade error `ℓ²` sum for `step_S_Zerr_l2_sum_le`. -/
private lemma step_S_berr_l2_sum_le {A_pass C_pre : ℝ} {B_cap : ℕ} {T : TileConfig P H s l}
    (st0 : GlobalStageState H.L) (initSign : Torus3D H.L → Bool)
    {k : ℕ} (hk : k < T.numSlots) (hB : T.B_cap ≤ B_cap)
    {i : Torus3D H.L} (ω : TileOmega P H T)
    (hstop : (runTilePrefix T st0 initSign A_pass k ω).stopped = false)
    (hpre : TilePrestateCond P H T A_pass C_pre (runTilePrefix T st0 initSign A_pass k ω))
    (hsm : TileStepSmallParams P H T C_pre) :
    let st := runTilePrefix T st0 initSign A_pass k ω
    have hlen : st.remSlots.length = T.numSlots - k := (runTilePrefix_remSlots_invariants T st0 initSign A_pass k ω).1 hstop hk.le
    let Srest := stepRestCoords T st0 initSign A_pass k hk ω
    let wt := fun u : (c : {c // c ∈ Srest}) → TileVal H.L T.numSlots T.U_phys (H.m - s) c.1 => ∏ c, (tileP T).margin c.1 (u c)
    let C_col := physColConst C_pre P.c_r P.C_r P.c_A P.C_A
    let C_d := 2 + C_pre + P.C_r
    let C₀ := max ((C_d + 2 * ((C_pre + P.C_r) / P.c_A) * C_d ^ 2) / P.c_A) (slotGammaMaxConst P.C_r P.c_A)
    let C₁c := 4 * (C_pre + 1 + 2 * P.C_r) / P.c_A
    let K := 4 * (C₁c + C₁c ^ 2 + 2 * C₀ + 4 * C₀ ^ 2)
    let M5 : ℝ := (5 * ((B_cap + 1 : ℕ) : ℝ)) ^ 3
    ∑ idx : Fin (T.numSlots - k), (2⁻¹ : ℝ) * ∑ ξ : Bool, ∑ u, wt u *
        (let x := st.remSlots[idx.val]'(by rw [hlen]; exact idx.isLt); let ω' := stepOverride T st0 initSign A_pass k hk ω idx ξ u
         let b0 := fun j => (-(stepIdealC T st x ξ ω' 0 0)) * tilePhysH T st j x * tilePhysH T st x j / (Real.sqrt T.t : ℂ)
         ∑ j : Torus3D H.L, (‖tilePhysH T st i j‖ ^ 2 + ‖tilePhysH T st i x‖ ^ 2) * ‖stepFillU T st x ξ ω' j - b0 j‖ ^ 2) ≤
      2 * C_pre ^ 2 * K * C_col ^ 4 * M5 ^ 10 * T.t ^ (1 - 4 * Freedman.aPar - 30 * Freedman.uPar) := by
  intro st hlen Srest wt C_col C_d C₀ C₁c K M5
  have ht0 := T.t_pos; have ht1 := T.t_le_one; have hcr := P.hcr_pos; have hcA := P.hcA_pos
  have hCr : 0 < P.C_r := lt_of_lt_of_le hcr P.hcr_le; have hC0 : 0 < C_pre := lt_of_lt_of_le zero_lt_one hpre.hC_ge1
  have hwt_nn : ∀ u, 0 ≤ wt u := fun u => Finset.prod_nonneg fun c _ => (tileP T).margin_nonneg c.1 (u c)
  have hnd : st.remSlots.Nodup := (runTilePrefix_remSlots_invariants T st0 initSign A_pass k ω).2
  have han := tilePrestate_physH_analytic_bounds hpre
  set m_ball : ℝ := (((2 * ((T.B_cap + 1) * T.R0) + 1) ^ 3 : ℕ) : ℝ)
  have hB_cast : ((T.B_cap + 1 : ℕ) : ℝ) ≤ ((B_cap + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ hB
  have hm_B : m_ball ≤ M5 * T.t ^ (-(3 * Freedman.uPar)) :=
    (m_ball_rpow_le T).trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (by push_cast at hB_cast ⊢; linarith) 3) (Real.rpow_nonneg ht0.le _))
  have hcb : ((cascadeDispBall T).card : ℝ) ≤ m_ball := by dsimp only [m_ball]; exact_mod_cast card_cascadeDispBall_le T
  have hslot : ∀ idx : Fin (T.numSlots - k), let x := st.remSlots[idx.val]'(by rw [hlen]; exact idx.isLt)
      (2⁻¹ : ℝ) * ∑ ξ : Bool, ∑ u, wt u *
        (let ω' := stepOverride T st0 initSign A_pass k hk ω idx ξ u
         let b0 := fun j => (-(stepIdealC T st x ξ ω' 0 0)) * tilePhysH T st j x * tilePhysH T st x j / (Real.sqrt T.t : ℂ)
         ∑ j : Torus3D H.L, (‖tilePhysH T st i j‖ ^ 2 + ‖tilePhysH T st i x‖ ^ 2) * ‖stepFillU T st x ξ ω' j - b0 j‖ ^ 2) ≤
      C_pre ^ 2 * K * m_ball ^ 8 * T.t ^ (1 - 4 * Freedman.aPar) * ∑ δ ∈ cascadeDispBall T, ∑ _δ' ∈ cascadeDispBall T,
        ∑ j : Torus3D H.L, (‖tilePhysH T st i j‖ ^ 2 + ‖tilePhysH T st i x‖ ^ 2) * ‖tilePhysH T st j (x + δ)‖ ^ 2 := fun idx => by
    intro x; have hx_rem : x ∈ st.remSlots := List.getElem_mem _
    by_cases hx_act : x ∈ st.curSt.activeSet
    · have hpt : ∀ ξ u j, let ω' := stepOverride T st0 initSign A_pass k hk ω idx ξ u
          let b0 := (-(stepIdealC T st x ξ ω' 0 0)) * tilePhysH T st j x * tilePhysH T st x j / (Real.sqrt T.t : ℂ)
          ‖stepFillU T st x ξ ω' j - b0‖ ^ 2 ≤ C_pre ^ 2 * m_ball ^ 2 * ∑ δ ∈ cascadeDispBall T, ∑ δ' ∈ cascadeDispBall T,
            ‖stepDispC T st x ξ ω' δ δ' - stepIdealC T st x ξ ω' δ δ'‖ ^ 2 * ‖tilePhysH T st j (x + δ)‖ ^ 2 := fun ξ u j => by
        intro ω' b0
        have hid : (-(stepIdealC T st x ξ ω' 0 0)) * tilePhysH T st j x * tilePhysH T st x j =
            -∑ δ ∈ cascadeDispBall T, ∑ δ' ∈ cascadeDispBall T, stepIdealC T st x ξ ω' δ δ' * tilePhysH T st j (x + δ) * tilePhysH T st (x + δ') j := by
          rw [Finset.sum_eq_single (0 : Torus3D H.L)]
          · rw [Finset.sum_eq_single (0 : Torus3D H.L)]
            · simp
            · intro δ' _ hne; simp [stepIdealC, hne]
            · intro h0; exact absurd (zero_mem_cascadeDispBall T) h0
          · intro δ _ hne; exact Finset.sum_eq_zero fun δ' _ => by simp [stepIdealC, hne]
          · intro h0; exact absurd (zero_mem_cascadeDispBall T) h0
        have hdiff : stepFillU T st x ξ ω' j - b0 =
            (-∑ δ ∈ cascadeDispBall T, ∑ δ' ∈ cascadeDispBall T, (stepDispC T st x ξ ω' δ δ' - stepIdealC T st x ξ ω' δ δ') *
              tilePhysH T st j (x + δ) * tilePhysH T st (x + δ') j) / (Real.sqrt T.t : ℂ) := by
          unfold stepFillU stepFillH; dsimp only [b0]; rw [← sub_div, hid]; congr 1
          rw [sub_neg_eq_add, neg_add_eq_sub, ← neg_sub, ← Finset.sum_sub_distrib]; congr 1
          exact Finset.sum_congr rfl fun δ _ => by rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun δ' _ => by ring
        have htri : ‖stepFillU T st x ξ ω' j - b0‖ ≤ C_pre * ∑ δ ∈ cascadeDispBall T, ∑ δ' ∈ cascadeDispBall T,
            ‖stepDispC T st x ξ ω' δ δ' - stepIdealC T st x ξ ω' δ δ'‖ * ‖tilePhysH T st j (x + δ)‖ := by
          rw [hdiff, norm_div, norm_neg, Complex.norm_of_nonneg (Real.sqrt_nonneg _), div_le_iff₀ (Real.sqrt_pos.mpr ht0)]
          calc _ ≤ ∑ δ ∈ cascadeDispBall T, ∑ δ' ∈ cascadeDispBall T,
                ‖stepDispC T st x ξ ω' δ δ' - stepIdealC T st x ξ ω' δ δ'‖ * ‖tilePhysH T st j (x + δ)‖ * (C_pre * Real.sqrt T.t) :=
              (norm_sum_le _ _).trans (Finset.sum_le_sum fun δ _ => (norm_sum_le _ _).trans (Finset.sum_le_sum fun δ' _ => by
                rw [norm_mul, norm_mul]; exact mul_le_mul_of_nonneg_left (han.2.1 (x + δ') j) (by positivity)))
            _ = _ := by simp_rw [Finset.mul_sum, Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
        have hcs := Finset.sum_mul_sq_le_sq_mul_sq ((cascadeDispBall T) ×ˢ (cascadeDispBall T)) (fun _ => (1 : ℝ))
          (fun p => ‖stepDispC T st x ξ ω' p.1 p.2 - stepIdealC T st x ξ ω' p.1 p.2‖ * ‖tilePhysH T st j (x + p.1)‖)
        simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_product, Finset.sum_product] at hcs
        have hc2 : (((cascadeDispBall T).card * (cascadeDispBall T).card : ℕ) : ℝ) ≤ m_ball ^ 2 := by
          push_cast; rw [sq]; exact mul_le_mul hcb hcb (Nat.cast_nonneg _) (by positivity)
        have hsq : ∑ δ ∈ cascadeDispBall T, ∑ δ' ∈ cascadeDispBall T,
            (‖stepDispC T st x ξ ω' δ δ' - stepIdealC T st x ξ ω' δ δ'‖ * ‖tilePhysH T st j (x + δ)‖) ^ 2 =
            ∑ δ ∈ cascadeDispBall T, ∑ δ' ∈ cascadeDispBall T,
              ‖stepDispC T st x ξ ω' δ δ' - stepIdealC T st x ξ ω' δ δ'‖ ^ 2 * ‖tilePhysH T st j (x + δ)‖ ^ 2 :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_pow _ _ 2
        exact (pow_le_pow_left₀ (norm_nonneg _) htri 2).trans (by
          rw [mul_pow]; exact (mul_le_mul_of_nonneg_left (hcs.trans (mul_le_mul hc2 (le_of_eq hsq) (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity))) (sq_nonneg _)).trans_eq (by ring))
      have hper : ∀ ξ : Bool, ∑ u, wt u * (let ω' := stepOverride T st0 initSign A_pass k hk ω idx ξ u
          let b0 := fun j => (-(stepIdealC T st x ξ ω' 0 0)) * tilePhysH T st j x * tilePhysH T st x j / (Real.sqrt T.t : ℂ)
          ∑ j : Torus3D H.L, (‖tilePhysH T st i j‖ ^ 2 + ‖tilePhysH T st i x‖ ^ 2) * ‖stepFillU T st x ξ ω' j - b0 j‖ ^ 2) ≤
          C_pre ^ 2 * K * m_ball ^ 8 * T.t ^ (1 - 4 * Freedman.aPar) * ∑ δ ∈ cascadeDispBall T, ∑ _δ' ∈ cascadeDispBall T,
            ∑ j : Torus3D H.L, (‖tilePhysH T st i j‖ ^ 2 + ‖tilePhysH T st i x‖ ^ 2) * ‖tilePhysH T st j (x + δ)‖ ^ 2 := fun ξ => by
        have hcm := tile_cascade_error_moments st0 initSign hk ω hstop hpre hsm.ht_small hsm.ht_U hsm.ht_aux hsm.ht_sec hsm.hlam_r hsm.hneum_casc hsm.hneum_ord hx_rem hx_act idx ξ
        refine (Finset.sum_le_sum fun u _ => mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ =>
          mul_le_mul_of_nonneg_left (hpt ξ u j) (by positivity)) (hwt_nn u)).trans ?_
        have hreord : ∑ u, wt u * ∑ j : Torus3D H.L, (‖tilePhysH T st i j‖ ^ 2 + ‖tilePhysH T st i x‖ ^ 2) *
              (C_pre ^ 2 * m_ball ^ 2 * ∑ δ ∈ cascadeDispBall T, ∑ δ' ∈ cascadeDispBall T,
                ‖stepDispC T st x ξ (stepOverride T st0 initSign A_pass k hk ω idx ξ u) δ δ' -
                  stepIdealC T st x ξ (stepOverride T st0 initSign A_pass k hk ω idx ξ u) δ δ'‖ ^ 2 * ‖tilePhysH T st j (x + δ)‖ ^ 2) =
            C_pre ^ 2 * m_ball ^ 2 * ∑ δ ∈ cascadeDispBall T, ∑ δ' ∈ cascadeDispBall T,
              (∑ u, wt u * ‖stepDispC T st x ξ (stepOverride T st0 initSign A_pass k hk ω idx ξ u) δ δ' -
                stepIdealC T st x ξ (stepOverride T st0 initSign A_pass k hk ω idx ξ u) δ δ'‖ ^ 2) *
              ∑ j : Torus3D H.L, (‖tilePhysH T st i j‖ ^ 2 + ‖tilePhysH T st i x‖ ^ 2) * ‖tilePhysH T st j (x + δ)‖ ^ 2 := by
          simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
          calc _ = ∑ j : Torus3D H.L, ∑ δ ∈ cascadeDispBall T, ∑ δ' ∈ cascadeDispBall T, ∑ u,
                C_pre ^ 2 * m_ball ^ 2 * (wt u * ‖stepDispC T st x ξ (stepOverride T st0 initSign A_pass k hk ω idx ξ u) δ δ' -
                  stepIdealC T st x ξ (stepOverride T st0 initSign A_pass k hk ω idx ξ u) δ δ'‖ ^ 2 *
                  ((‖tilePhysH T st i j‖ ^ 2 + ‖tilePhysH T st i x‖ ^ 2) * ‖tilePhysH T st j (x + δ)‖ ^ 2)) :=
                Finset.sum_congr rfl fun j _ => by
                  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun δ _ => ?_
                  rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun δ' _ => Finset.sum_congr rfl fun u _ => by ring
            _ = ∑ δ ∈ cascadeDispBall T, ∑ δ' ∈ cascadeDispBall T, ∑ j : Torus3D H.L, ∑ u,
                C_pre ^ 2 * m_ball ^ 2 * (wt u * ‖stepDispC T st x ξ (stepOverride T st0 initSign A_pass k hk ω idx ξ u) δ δ' -
                  stepIdealC T st x ξ (stepOverride T st0 initSign A_pass k hk ω idx ξ u) δ δ'‖ ^ 2 *
                  ((‖tilePhysH T st i j‖ ^ 2 + ‖tilePhysH T st i x‖ ^ 2) * ‖tilePhysH T st j (x + δ)‖ ^ 2)) := by
                rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun δ _ => Finset.sum_comm
            _ = _ := by
                simp_rw [← Finset.mul_sum]; congr 1
                refine Finset.sum_congr rfl fun δ _ => Finset.sum_congr rfl fun δ' _ => ?_
                rw [Finset.sum_mul]; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
        rw [hreord]
        calc _ ≤ C_pre ^ 2 * m_ball ^ 2 * ∑ δ ∈ cascadeDispBall T, ∑ _δ' ∈ cascadeDispBall T,
              (K * m_ball ^ 6 * T.t ^ (1 - 4 * Freedman.aPar)) *
                ∑ j : Torus3D H.L, (‖tilePhysH T st i j‖ ^ 2 + ‖tilePhysH T st i x‖ ^ 2) * ‖tilePhysH T st j (x + δ)‖ ^ 2 :=
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun δ _ => Finset.sum_le_sum fun δ' _ =>
                mul_le_mul_of_nonneg_right (hcm δ δ' δ δ').2.1 (Finset.sum_nonneg fun _ _ => by positivity)) (by positivity)
          _ = _ := by simp_rw [← Finset.mul_sum]; ring
      have hs := Finset.sum_le_sum fun ξ (_ : ξ ∈ Finset.univ) => hper ξ
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_bool, nsmul_eq_mul, Nat.cast_ofNat] at hs
      have := mul_le_mul_of_nonneg_left hs (by norm_num : (0 : ℝ) ≤ 2⁻¹); linarith
    · have ht : (st.curSt.site x).kind = .terminal := by by_contra h; exact hx_act (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      have h0 : ∀ ξ u j, stepFillU T st x ξ (stepOverride T st0 initSign A_pass k hk ω idx ξ u) j -
          (-(stepIdealC T st x ξ (stepOverride T st0 initSign A_pass k hk ω idx ξ u) 0 0)) * tilePhysH T st j x * tilePhysH T st x j / (Real.sqrt T.t : ℂ) = 0 :=
        fun _ _ _ => by unfold stepFillU stepFillH; simp [stepDispC, stepIdealC, ht]
      simp_rw [h0, norm_zero, zero_pow two_ne_zero, mul_zero, Finset.sum_const_zero, mul_zero, Finset.sum_const_zero, mul_zero]
      exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity)
  refine (Finset.sum_le_sum fun idx _ => hslot idx).trans ?_
  rw [sum_remSlots_idx_eq st.remSlots hnd hlen (fun x => C_pre ^ 2 * K * m_ball ^ 8 * T.t ^ (1 - 4 * Freedman.aPar) *
    ∑ δ ∈ cascadeDispBall T, ∑ _δ' ∈ cascadeDispBall T, ∑ j : Torus3D H.L, (‖tilePhysH T st i j‖ ^ 2 + ‖tilePhysH T st i x‖ ^ 2) * ‖tilePhysH T st j (x + δ)‖ ^ 2)]
  refine (Finset.sum_le_univ_sum_of_nonneg fun _ => mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity)).trans ?_
  rw [← Finset.mul_sum]
  have hinner : ∑ x : Torus3D H.L, ∑ δ ∈ cascadeDispBall T, ∑ _δ' ∈ cascadeDispBall T,
        ∑ j : Torus3D H.L, (‖tilePhysH T st i j‖ ^ 2 + ‖tilePhysH T st i x‖ ^ 2) * ‖tilePhysH T st j (x + δ)‖ ^ 2 ≤
      2 * m_ball ^ 2 * C_col ^ 4 := by
    have h1 : ∀ δ : Torus3D H.L, ∑ x : Torus3D H.L, ∑ j : Torus3D H.L,
          (‖tilePhysH T st i j‖ ^ 2 + ‖tilePhysH T st i x‖ ^ 2) * ‖tilePhysH T st j (x + δ)‖ ^ 2 ≤ 2 * C_col ^ 4 := fun δ => by
      simp_rw [add_mul, Finset.sum_add_distrib]
      have ha : ∑ x : Torus3D H.L, ∑ j : Torus3D H.L, ‖tilePhysH T st i j‖ ^ 2 * ‖tilePhysH T st j (x + δ)‖ ^ 2 ≤ C_col ^ 4 := by
        rw [Finset.sum_comm]
        calc _ = ∑ j : Torus3D H.L, ‖tilePhysH T st i j‖ ^ 2 * ∑ x : Torus3D H.L, ‖tilePhysH T st j (x + δ)‖ ^ 2 :=
              Finset.sum_congr rfl fun j _ => (Finset.mul_sum _ _ _).symm
          _ ≤ ∑ j : Torus3D H.L, ‖tilePhysH T st i j‖ ^ 2 * C_col ^ 2 := Finset.sum_le_sum fun j _ =>
              mul_le_mul_of_nonneg_left (by rw [sum_torus_add_right δ (fun y => ‖tilePhysH T st j y‖ ^ 2)]; exact han.2.2.1 j) (sq_nonneg _)
          _ = (∑ j : Torus3D H.L, ‖tilePhysH T st i j‖ ^ 2) * C_col ^ 2 := (Finset.sum_mul _ _ _).symm
          _ ≤ C_col ^ 2 * C_col ^ 2 := mul_le_mul_of_nonneg_right (han.2.2.1 i) (sq_nonneg _)
          _ = C_col ^ 4 := by ring
      have hb : ∑ x : Torus3D H.L, ∑ j : Torus3D H.L, ‖tilePhysH T st i x‖ ^ 2 * ‖tilePhysH T st j (x + δ)‖ ^ 2 ≤ C_col ^ 4 := by
        calc _ = ∑ x : Torus3D H.L, ‖tilePhysH T st i x‖ ^ 2 * ∑ j : Torus3D H.L, ‖tilePhysH T st (x + δ) j‖ ^ 2 :=
              Finset.sum_congr rfl fun x _ => by
                rw [← Finset.mul_sum]; congr 1; exact Finset.sum_congr rfl fun j _ => by
                  have hsym : tilePhysH T st j (x + δ) = tilePhysH T st (x + δ) j := by simpa [Matrix.transpose_apply] using congrFun (congrFun han.1 (x + δ)) j
                  rw [hsym]
          _ ≤ ∑ x : Torus3D H.L, ‖tilePhysH T st i x‖ ^ 2 * C_col ^ 2 := Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (han.2.2.1 (x + δ)) (sq_nonneg _)
          _ = (∑ x : Torus3D H.L, ‖tilePhysH T st i x‖ ^ 2) * C_col ^ 2 := (Finset.sum_mul _ _ _).symm
          _ ≤ C_col ^ 2 * C_col ^ 2 := mul_le_mul_of_nonneg_right (han.2.2.1 i) (sq_nonneg _)
          _ = C_col ^ 4 := by ring
      linarith
    rw [Finset.sum_comm]
    calc _ = ∑ δ ∈ cascadeDispBall T, ∑ _δ' ∈ cascadeDispBall T, ∑ x : Torus3D H.L, ∑ j : Torus3D H.L,
          (‖tilePhysH T st i j‖ ^ 2 + ‖tilePhysH T st i x‖ ^ 2) * ‖tilePhysH T st j (x + δ)‖ ^ 2 :=
          Finset.sum_congr rfl fun δ _ => Finset.sum_comm
      _ ≤ ∑ δ ∈ cascadeDispBall T, ∑ _δ' ∈ cascadeDispBall T, (2 * C_col ^ 4) := Finset.sum_le_sum fun δ _ => Finset.sum_le_sum fun _ _ => h1 δ
      _ = ((cascadeDispBall T).card : ℝ) * (((cascadeDispBall T).card : ℝ) * (2 * C_col ^ 4)) := by simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ m_ball * (m_ball * (2 * C_col ^ 4)) := mul_le_mul hcb (mul_le_mul hcb le_rfl (by positivity) (by positivity)) (by positivity) (by positivity)
      _ = 2 * m_ball ^ 2 * C_col ^ 4 := by ring
  have hm10 : m_ball ^ 10 ≤ M5 ^ 10 * T.t ^ (-(30 * Freedman.uPar)) := by
    have h := pow_le_pow_left₀ (by positivity) hm_B 10
    rw [mul_pow, ← Real.rpow_natCast (T.t ^ (-(3 * Freedman.uPar))) 10, ← Real.rpow_mul ht0.le] at h; convert h using 3; push_cast; ring
  calc _ ≤ (C_pre ^ 2 * K * m_ball ^ 8 * T.t ^ (1 - 4 * Freedman.aPar)) * (2 * m_ball ^ 2 * C_col ^ 4) := mul_le_mul_of_nonneg_left hinner (by positivity)
    _ = 2 * C_pre ^ 2 * K * C_col ^ 4 * m_ball ^ 10 * T.t ^ (1 - 4 * Freedman.aPar) := by ring
    _ ≤ 2 * C_pre ^ 2 * K * C_col ^ 4 * (M5 ^ 10 * T.t ^ (-(30 * Freedman.uPar))) * T.t ^ (1 - 4 * Freedman.aPar) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm10 (by positivity)) (Real.rpow_nonneg ht0.le _)
    _ = 2 * C_pre ^ 2 * K * C_col ^ 4 * M5 ^ 10 * (T.t ^ (-(30 * Freedman.uPar)) * T.t ^ (1 - 4 * Freedman.aPar)) := by ring
    _ = _ := by rw [← Real.rpow_add ht0]; congr 2; ring

/-- Cascade error `ℓ²` sum `∑ 𝔼[∑_j ‖Z_j - Z0_j‖^2]` for the weighted defect `S_i`. -/
private lemma step_S_Zerr_l2_sum_le {A_pass C_pre : ℝ} {B_cap : ℕ} {T : TileConfig P H s l}
    (st0 : GlobalStageState H.L) (initSign : Torus3D H.L → Bool)
    {k : ℕ} (hk : k < T.numSlots) (hB : T.B_cap ≤ B_cap)
    {i : Torus3D H.L} (ω : TileOmega P H T)
    (hstop : (runTilePrefix T st0 initSign A_pass k ω).stopped = false)
    (hpre : TilePrestateCond P H T A_pass C_pre (runTilePrefix T st0 initSign A_pass k ω))
    (hsm : TileStepSmallParams P H T C_pre) :
    let st := runTilePrefix T st0 initSign A_pass k ω
    let hlen := (runTilePrefix_remSlots_invariants T st0 initSign A_pass k ω).1 hstop hk.le
    let Srest := stepRestCoords T st0 initSign A_pass k hk ω
    let wt := fun u : (c : {c // c ∈ Srest}) → TileVal H.L T.numSlots T.U_phys (H.m - s) c.1 => ∏ c, (tileP T).margin c.1 (u c)
    ∑ idx : Fin (T.numSlots - k), (2⁻¹ : ℝ) * ∑ ξ : Bool, ∑ u, wt u *
      (let x := st.remSlots[idx.val]'(by rw [hlen]; exact idx.isLt)
       let ω' := stepOverride T st0 initSign A_pass k hk ω idx ξ u
       let d0 := fun j => (-(stepIdealC T st x ξ ω' 0 0)) * tilePhysH T st i x * tilePhysH T st x j
       let b0 := fun j => (-(stepIdealC T st x ξ ω' 0 0)) * tilePhysH T st j x * tilePhysH T st x j / (Real.sqrt T.t : ℂ)
       if i ∈ st.curSt.activeSet \ stepZdel T st x ω' then
         ∑ j : Torus3D H.L, ‖TrialConc.defectVecInc (fun j => tilePhysH T st i j) (fun j => stepFillH T st x ξ ω' i j) (tileDiagU T st) (fun j => stepFillU T st x ξ ω' j) j -
           TrialConc.defectVecInc (fun j => tilePhysH T st i j) d0 (tileDiagU T st) b0 j‖ ^ 2
       else 0) ≤
      constZerrS B_cap C_pre P.c_r P.C_r P.c_A P.C_A * T.t ^ (1 - 4 * Freedman.aPar - 42 * Freedman.uPar) := by
  intro st hlen Srest wt
  have ht0 := T.t_pos; have ht1 := T.t_le_one; have hcr := P.hcr_pos; have hcA := P.hcA_pos
  have hCr : 0 < P.C_r := lt_of_lt_of_le hcr P.hcr_le; have hC0 : 0 < C_pre := lt_of_lt_of_le zero_lt_one hpre.hC_ge1
  have hwt_nn : ∀ u, 0 ≤ wt u := fun u => Finset.prod_nonneg fun c _ => (tileP T).margin_nonneg c.1 (u c)
  have hnd : st.remSlots.Nodup := (runTilePrefix_remSlots_invariants T st0 initSign A_pass k ω).2
  have han := tilePrestate_physH_analytic_bounds hpre
  set C_col := physColConst C_pre P.c_r P.C_r P.c_A P.C_A
  set G := stepGainConst B_cap C_pre P.C_r P.c_A
  set C_d := 2 + C_pre + P.C_r
  set C₀ := max ((C_d + 2 * ((C_pre + P.C_r) / P.c_A) * C_d ^ 2) / P.c_A) (slotGammaMaxConst P.C_r P.c_A)
  set C₁c := 4 * (C_pre + 1 + 2 * P.C_r) / P.c_A
  set K := 4 * (C₁c + C₁c ^ 2 + 2 * C₀ + 4 * C₀ ^ 2)
  set m_ball : ℝ := (((2 * ((T.B_cap + 1) * T.R0) + 1) ^ 3 : ℕ) : ℝ)
  set M5 : ℝ := (5 * ((B_cap + 1 : ℕ) : ℝ)) ^ 3
  have hG_pos := stepGainConst_pos B_cap hpre.hC_ge1 hCr hcA
  have hgm_nn : 0 ≤ slotGammaMaxConst P.C_r P.c_A := le_trans (by norm_num) (le_max_left _ _)
  have hC0_nn : 0 ≤ C₀ := le_trans (by positivity) (le_max_left _ _)
  have hB_cast : ((T.B_cap + 1 : ℕ) : ℝ) ≤ ((B_cap + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ hB
  have hm_B : m_ball ≤ M5 * T.t ^ (-(3 * Freedman.uPar)) :=
    (m_ball_rpow_le T).trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (by push_cast at hB_cast ⊢; linarith) 3) (Real.rpow_nonneg ht0.le _))
  have hcb : ((cascadeDispBall T).card : ℝ) ≤ m_ball := by dsimp only [m_ball]; exact_mod_cast card_cascadeDispBall_le T
  have herr_d := step_H_err_l2_sum_le st0 initSign hk hB (i := i) ω hstop hpre hsm
  have hberr_sum := step_S_berr_l2_sum_le (i := i) st0 initSign hk hB ω hstop hpre hsm
  have hpt : ∀ idx ξ u, let x := st.remSlots[idx.val]'(by rw [hlen]; exact idx.isLt); let ω' := stepOverride T st0 initSign A_pass k hk ω idx ξ u
      let d0 := fun j => (-(stepIdealC T st x ξ ω' 0 0)) * tilePhysH T st i x * tilePhysH T st x j
      let b0 := fun j => (-(stepIdealC T st x ξ ω' 0 0)) * tilePhysH T st j x * tilePhysH T st x j / (Real.sqrt T.t : ℂ)
      (if i ∈ st.curSt.activeSet \ stepZdel T st x ω' then
        ∑ j : Torus3D H.L, ‖TrialConc.defectVecInc (fun j => tilePhysH T st i j) (fun j => stepFillH T st x ξ ω' i j) (tileDiagU T st) (fun j => stepFillU T st x ξ ω' j) j -
          TrialConc.defectVecInc (fun j => tilePhysH T st i j) d0 (tileDiagU T st) b0 j‖ ^ 2 else 0) ≤
        4 * (C_pre ^ 2 + C₀ ^ 2 * C_pre ^ 4 * m_ball ^ 4) * ∑ j : Torus3D H.L, ‖stepFillH T st x ξ ω' i j - d0 j‖ ^ 2 +
        4 * (1 + slotGammaMaxConst P.C_r P.c_A ^ 2 * C_pre ^ 2) *
          ∑ j : Torus3D H.L, (‖tilePhysH T st i j‖ ^ 2 + ‖tilePhysH T st i x‖ ^ 2) * ‖stepFillU T st x ξ ω' j - b0 j‖ ^ 2 := fun idx ξ u => by
    intro x ω' d0 b0
    split_ifs with hsurv
    · have hx_rem : x ∈ st.remSlots := List.getElem_mem _
      by_cases hx_act : x ∈ st.curSt.activeSet
      · have hslot := tile_single_slot_gamma_and_c_moments hpre hsm.ht_small hsm.ht_U hsm.ht_aux hsm.ht_sec hsm.hlam_r hx_rem hx_act
        have hγ : ‖slotGamma T st x ξ (omegaNextFlip T ω' x)‖ ≤ slotGammaMaxConst P.C_r P.c_A :=
          (hslot.2.2.2.2.2.2.2.2.2.2.2.1 ξ (omegaNextFlip T ω' x)).trans (by simpa using mul_le_mul_of_nonneg_left (lam_le_one H) hgm_nn)
        have h4sq : ∀ a b c d : ℂ, ‖a + b + c + d‖ ^ 2 ≤ 4 * ‖a‖ ^ 2 + 4 * ‖b‖ ^ 2 + 4 * ‖c‖ ^ 2 + 4 * ‖d‖ ^ 2 := fun a b c d => by
          have h1 := (TrialConc.norm_add_sq_and_pow_four_le (a + b) (c + d)).1
          have h2 := (TrialConc.norm_add_sq_and_pow_four_le a b).1
          have h3 := (TrialConc.norm_add_sq_and_pow_four_le c d).1
          rw [show a + b + c + d = (a + b) + (c + d) by ring]; linarith
        have hb_univ : ∀ j, ‖stepFillU T st x ξ ω' j‖ ≤ C₀ * C_pre ^ 2 * m_ball ^ 2 := fun j => by
          unfold stepFillU stepFillH; rw [norm_div, norm_neg, Complex.norm_of_nonneg (Real.sqrt_nonneg _), div_le_iff₀ (Real.sqrt_pos.mpr ht0)]
          calc ‖∑ δ ∈ cascadeDispBall T, ∑ δ' ∈ cascadeDispBall T, stepDispC T st x ξ ω' δ δ' * tilePhysH T st j (x + δ) * tilePhysH T st (x + δ') j‖
              ≤ ∑ δ ∈ cascadeDispBall T, ∑ δ' ∈ cascadeDispBall T, (C₀ / Real.sqrt T.t) * (C_pre * Real.sqrt T.t) * (C_pre * Real.sqrt T.t) :=
                (norm_sum_le _ _).trans (Finset.sum_le_sum fun δ _ => (norm_sum_le _ _).trans (Finset.sum_le_sum fun δ' _ => by
                  rw [norm_mul, norm_mul]
                  exact mul_le_mul (mul_le_mul (stepDispC_entry_norm_le hpre hsm hx_rem ξ ω' δ δ') (han.2.1 j (x + δ)) (norm_nonneg _) (by positivity))
                    (han.2.1 (x + δ') j) (norm_nonneg _) (by positivity)))
            _ = ((cascadeDispBall T).card : ℝ) * (((cascadeDispBall T).card : ℝ) * (C₀ * C_pre ^ 2 * Real.sqrt T.t)) := by
                simp only [Finset.sum_const, nsmul_eq_mul]; congr 2; field_simp [(Real.sqrt_pos.mpr ht0).ne']
            _ ≤ m_ball * (m_ball * (C₀ * C_pre ^ 2 * Real.sqrt T.t)) :=
                mul_le_mul hcb (mul_le_mul hcb le_rfl (by positivity) (by positivity)) (by positivity) (by positivity)
            _ = C₀ * C_pre ^ 2 * m_ball ^ 2 * Real.sqrt T.t := by ring
        have hj_pt : ∀ j : Torus3D H.L,
            ‖TrialConc.defectVecInc (fun j => tilePhysH T st i j) (fun j => stepFillH T st x ξ ω' i j) (tileDiagU T st) (fun j => stepFillU T st x ξ ω' j) j -
              TrialConc.defectVecInc (fun j => tilePhysH T st i j) d0 (tileDiagU T st) b0 j‖ ^ 2 ≤
            4 * (C_pre ^ 2 + C₀ ^ 2 * C_pre ^ 4 * m_ball ^ 4) * ‖stepFillH T st x ξ ω' i j - d0 j‖ ^ 2 +
            4 * (1 + slotGammaMaxConst P.C_r P.c_A ^ 2 * C_pre ^ 2) * ((‖tilePhysH T st i j‖ ^ 2 + ‖tilePhysH T st i x‖ ^ 2) * ‖stepFillU T st x ξ ω' j - b0 j‖ ^ 2) := fun j => by
          have hdiff : TrialConc.defectVecInc (fun j => tilePhysH T st i j) (fun j => stepFillH T st x ξ ω' i j) (tileDiagU T st) (fun j => stepFillU T st x ξ ω' j) j -
              TrialConc.defectVecInc (fun j => tilePhysH T st i j) d0 (tileDiagU T st) b0 j =
              (stepFillH T st x ξ ω' i j - d0 j) * tileDiagU T st j + tilePhysH T st i j * (stepFillU T st x ξ ω' j - b0 j) +
              (stepFillH T st x ξ ω' i j - d0 j) * stepFillU T st x ξ ω' j + d0 j * (stepFillU T st x ξ ω' j - b0 j) := by
            unfold TrialConc.defectVecInc; ring
          rw [hdiff]
          have h1 : ‖(stepFillH T st x ξ ω' i j - d0 j) * tileDiagU T st j‖ ^ 2 ≤ C_pre ^ 2 * ‖stepFillH T st x ξ ω' i j - d0 j‖ ^ 2 := by
            by_cases hjA : j ∈ st.curSt.activeSet
            · rw [norm_mul, mul_pow, mul_comm]
              have ha1 : T.t ^ Freedman.aStarPar ≤ 1 := Real.rpow_le_one ht0.le ht1 (by unfold Freedman.aStarPar Freedman.sPar; norm_num)
              have hUj : ‖tileDiagU T st j‖ ≤ C_pre := (hpre.hU_cap j hjA).trans (by nlinarith [ha1, hC0])
              have hU := pow_le_pow_left₀ (norm_nonneg _) hUj 2
              exact mul_le_mul_of_nonneg_right hU (sq_nonneg _)
            · have hh0 : ∀ a, tilePhysH T st a j = 0 := fun a => by simp [tilePhysH, hjA]
              have hf0 : stepFillH T st x ξ ω' i j = 0 := by unfold stepFillH; simp [hh0]
              have hd00 : d0 j = 0 := by simp [d0, hh0]
              rw [hf0, hd00, sub_self, zero_mul, norm_zero, zero_pow two_ne_zero, mul_zero]
          have h2 : ‖tilePhysH T st i j * (stepFillU T st x ξ ω' j - b0 j)‖ ^ 2 ≤
              (‖tilePhysH T st i j‖ ^ 2 + ‖tilePhysH T st i x‖ ^ 2) * ‖stepFillU T st x ξ ω' j - b0 j‖ ^ 2 := by
            rw [norm_mul, mul_pow]; exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (sq_nonneg _)) (sq_nonneg _)
          have h3 : ‖(stepFillH T st x ξ ω' i j - d0 j) * stepFillU T st x ξ ω' j‖ ^ 2 ≤
              C₀ ^ 2 * C_pre ^ 4 * m_ball ^ 4 * ‖stepFillH T st x ξ ω' i j - d0 j‖ ^ 2 := by
            rw [norm_mul, mul_pow, mul_comm]
            have hsq := pow_le_pow_left₀ (norm_nonneg _) (hb_univ j) 2
            exact (mul_le_mul_of_nonneg_right hsq (sq_nonneg _)).trans_eq (by ring)
          have h4 : ‖d0 j * (stepFillU T st x ξ ω' j - b0 j)‖ ^ 2 ≤
              slotGammaMaxConst P.C_r P.c_A ^ 2 * C_pre ^ 2 * ((‖tilePhysH T st i j‖ ^ 2 + ‖tilePhysH T st i x‖ ^ 2) * ‖stepFillU T st x ξ ω' j - b0 j‖ ^ 2) := by
            rw [norm_mul, mul_pow]
            have hx_nt : (st.curSt.site x).kind ≠ .terminal := (Finset.mem_filter.mp hx_act).2
            have hd0_le : ‖d0 j‖ ≤ slotGammaMaxConst P.C_r P.c_A * C_pre * ‖tilePhysH T st i x‖ := by
              dsimp only [d0]; unfold stepIdealC; simp only [hx_nt, and_self, ↓reduceIte]
              rw [norm_mul, norm_mul, norm_neg, norm_div, Complex.norm_of_nonneg (Real.sqrt_nonneg _)]
              exact (mul_le_mul (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hγ (Real.sqrt_nonneg _)) (norm_nonneg _)) (han.2.1 x j) (norm_nonneg _) (by positivity)).trans_eq
                (by field_simp [(Real.sqrt_pos.mpr ht0).ne'])
            have hsq := pow_le_pow_left₀ (norm_nonneg _) hd0_le 2
            rw [mul_pow, mul_pow] at hsq
            calc _ ≤ (slotGammaMaxConst P.C_r P.c_A ^ 2 * C_pre ^ 2) * (‖tilePhysH T st i x‖ ^ 2 * ‖stepFillU T st x ξ ω' j - b0 j‖ ^ 2) :=
                  (mul_le_mul_of_nonneg_right hsq (sq_nonneg _)).trans_eq (by ring)
              _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (sq_nonneg _)) (sq_nonneg _)) (by positivity)
          have h4' := h4sq ((stepFillH T st x ξ ω' i j - d0 j) * tileDiagU T st j)
            (tilePhysH T st i j * (stepFillU T st x ξ ω' j - b0 j))
            ((stepFillH T st x ξ ω' i j - d0 j) * stepFillU T st x ξ ω' j)
            (d0 j * (stepFillU T st x ξ ω' j - b0 j))
          linarith
        exact (Finset.sum_le_sum fun j _ => hj_pt j).trans_eq (by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum])
      · have ht : (st.curSt.site x).kind = .terminal := by by_contra h; exact hx_act (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
        have hH0 : ∀ a b, stepFillH T st x ξ ω' a b = 0 := fun _ _ => by unfold stepFillH; simp [stepDispC, ht]
        have hU0 : ∀ a, stepFillU T st x ξ ω' a = 0 := fun _ => by unfold stepFillU; simp [hH0]
        have hd00 : ∀ j, d0 j = 0 := fun _ => by simp [d0, stepIdealC, ht]
        have hb00 : ∀ j, b0 j = 0 := fun _ => by simp [b0, stepIdealC, ht]
        simp [TrialConc.defectVecInc, hH0, hU0, hd00, hb00]
    · exact add_nonneg (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _)) (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => by positivity))
  have hadd_avg : ∀ (a b : ℝ)
      (F G : Fin (T.numSlots - k) → Bool → ((c : {c // c ∈ Srest}) → TileVal H.L T.numSlots T.U_phys (H.m - s) c.1) → ℝ),
      ∑ idx : Fin (T.numSlots - k), (2⁻¹ : ℝ) * ∑ ξ : Bool, ∑ u, wt u * (a * F idx ξ u + b * G idx ξ u) =
      a * (∑ idx : Fin (T.numSlots - k), (2⁻¹ : ℝ) * ∑ ξ : Bool, ∑ u, wt u * F idx ξ u) +
      b * (∑ idx : Fin (T.numSlots - k), (2⁻¹ : ℝ) * ∑ ξ : Bool, ∑ u, wt u * G idx ξ u) := fun a b F G => by
    simp_rw [mul_add, Finset.sum_add_distrib, mul_add, Finset.sum_add_distrib]
    have hfac : ∀ f : Fin (T.numSlots - k) → Bool → ((c : {c // c ∈ Srest}) → TileVal H.L T.numSlots T.U_phys (H.m - s) c.1) → ℝ,
        ∀ c : ℝ, ∑ idx, (2⁻¹ : ℝ) * ∑ ξ, ∑ u, wt u * (c * f idx ξ u) = c * ∑ idx, (2⁻¹ : ℝ) * ∑ ξ, ∑ u, wt u * f idx ξ u := fun f c => by
      simp_rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    rw [hfac F a, hfac G b]
  have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin (T.numSlots - k)))) fun idx _ => mul_le_mul_of_nonneg_left (Finset.sum_le_sum (s := (Finset.univ : Finset Bool)) fun ξ _ => Finset.sum_le_sum (s := Finset.univ) fun u _ =>
    mul_le_mul_of_nonneg_left (hpt idx ξ u) (hwt_nn u)) (by norm_num : (0 : ℝ) ≤ 2⁻¹)
  rw [hadd_avg (4 * (C_pre ^ 2 + C₀ ^ 2 * C_pre ^ 4 * m_ball ^ 4)) (4 * (1 + slotGammaMaxConst P.C_r P.c_A ^ 2 * C_pre ^ 2))] at hsum
  have hM5_ge1 : (1 : ℝ) ≤ M5 := by
    have hB1 : (1 : ℝ) ≤ ((B_cap + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos B_cap
    dsimp only [M5]; exact one_le_pow₀ (by linarith)
  have hM5_10_14 : M5 ^ 10 ≤ M5 ^ 14 := pow_le_pow_right₀ hM5_ge1 (by norm_num)
  have hm4 : m_ball ^ 4 ≤ M5 ^ 4 * T.t ^ (-(12 * Freedman.uPar)) := by
    have h := pow_le_pow_left₀ (by positivity) hm_B 4
    rw [mul_pow, ← Real.rpow_natCast (T.t ^ (-(3 * Freedman.uPar))) 4, ← Real.rpow_mul ht0.le] at h; convert h using 3; push_cast; ring
  have hpow30 : T.t ^ (1 - 4 * Freedman.aPar - 30 * Freedman.uPar) ≤ T.t ^ (1 - 4 * Freedman.aPar - 42 * Freedman.uPar) :=
    Real.rpow_le_rpow_of_exponent_ge ht0 ht1 (by linarith [show (0 : ℝ) ≤ Freedman.uPar by unfold Freedman.uPar; norm_num])
  have hpow42 : T.t ^ (-(12 * Freedman.uPar)) * T.t ^ (1 - 4 * Freedman.aPar - 30 * Freedman.uPar) = T.t ^ (1 - 4 * Freedman.aPar - 42 * Freedman.uPar) := by
    rw [← Real.rpow_add ht0]; congr 1; ring
  have h1a : 4 * C_pre ^ 2 * (K * C_col ^ 4 * M5 ^ 10 * T.t ^ (1 - 4 * Freedman.aPar - 30 * Freedman.uPar)) ≤
      4 * C_pre ^ 2 * K * C_col ^ 4 * M5 ^ 14 * T.t ^ (1 - 4 * Freedman.aPar - 42 * Freedman.uPar) := by
    calc _ ≤ 4 * C_pre ^ 2 * (K * C_col ^ 4 * M5 ^ 14 * T.t ^ (1 - 4 * Freedman.aPar - 42 * Freedman.uPar)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul (mul_le_mul_of_nonneg_left hM5_10_14 (by positivity)) hpow30 (Real.rpow_nonneg ht0.le _) (by positivity)) (by positivity)
      _ = _ := by ring
  have h1b : 4 * (C₀ ^ 2 * C_pre ^ 4 * m_ball ^ 4) * (K * C_col ^ 4 * M5 ^ 10 * T.t ^ (1 - 4 * Freedman.aPar - 30 * Freedman.uPar)) ≤
      4 * (C₀ ^ 2 * C_pre ^ 4) * K * C_col ^ 4 * M5 ^ 14 * T.t ^ (1 - 4 * Freedman.aPar - 42 * Freedman.uPar) := by
    calc _ ≤ 4 * (C₀ ^ 2 * C_pre ^ 4 * (M5 ^ 4 * T.t ^ (-(12 * Freedman.uPar)))) * (K * C_col ^ 4 * M5 ^ 10 * T.t ^ (1 - 4 * Freedman.aPar - 30 * Freedman.uPar)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hm4 (by positivity)) (by norm_num)) (by positivity)
      _ = 4 * (C₀ ^ 2 * C_pre ^ 4) * K * C_col ^ 4 * M5 ^ 14 * (T.t ^ (-(12 * Freedman.uPar)) * T.t ^ (1 - 4 * Freedman.aPar - 30 * Freedman.uPar)) := by ring
      _ = _ := by rw [hpow42]
  have h2a : 4 * (1 + slotGammaMaxConst P.C_r P.c_A ^ 2 * C_pre ^ 2) * (2 * C_pre ^ 2 * K * C_col ^ 4 * M5 ^ 10 * T.t ^ (1 - 4 * Freedman.aPar - 30 * Freedman.uPar)) ≤
      4 * (2 * C_pre ^ 2 + 2 * slotGammaMaxConst P.C_r P.c_A ^ 2 * C_pre ^ 4) * K * C_col ^ 4 * M5 ^ 14 * T.t ^ (1 - 4 * Freedman.aPar - 42 * Freedman.uPar) := by
    calc _ ≤ 4 * (1 + slotGammaMaxConst P.C_r P.c_A ^ 2 * C_pre ^ 2) * (2 * C_pre ^ 2 * K * C_col ^ 4 * M5 ^ 14 * T.t ^ (1 - 4 * Freedman.aPar - 42 * Freedman.uPar)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul (mul_le_mul_of_nonneg_left hM5_10_14 (by positivity)) hpow30 (Real.rpow_nonneg ht0.le _) (by positivity)) (by positivity)
      _ = _ := by ring
  have hd_mul := mul_le_mul_of_nonneg_left herr_d (show 0 ≤ 4 * (C_pre ^ 2 + C₀ ^ 2 * C_pre ^ 4 * m_ball ^ 4) by positivity)
  have hb_mul := mul_le_mul_of_nonneg_left hberr_sum (show 0 ≤ 4 * (1 + slotGammaMaxConst P.C_r P.c_A ^ 2 * C_pre ^ 2) by positivity)
  unfold constZerrS; dsimp only; linarith


/-- One-sided real conditional expectation upper bound directly from `step_condExp_avg_over_rem`. -/
private lemma tile_condExp_real_le_of_sum (T : TileConfig P H s l)
    (st0 : GlobalStageState H.L) (initSign : Torus3D H.L → Bool) (A_pass : ℝ)
    (k : ℕ) (hk : k < T.numSlots) (Δ : TileOmega P H T → ℝ)
    (B : TileOmega P H T → ℝ) (hB_nn : ∀ ω, 0 ≤ B ω)
    (hzero_stop : ∀ ω, (runTilePrefix T st0 initSign A_pass k ω).stopped = true → Δ ω = 0)
    (hsum : ∀ ω, (runTilePrefix T st0 initSign A_pass k ω).stopped = false →
      ∑ idx : Fin (T.numSlots - k), (2⁻¹ : ℝ) * ∑ ξ : Bool,
        ∑ u : (c : {c // c ∈ stepRestCoords T st0 initSign A_pass k hk ω}) → TileVal H.L T.numSlots T.U_phys (H.m - s) c.1,
          (∏ c, (tileP T).margin c.1 (u c)) * Δ (stepOverride T st0 initSign A_pass k hk ω idx ξ u) ≤ B ω)
    (ω : TileOmega P H T) :
    finCondExp (tileP T) (prefixTranscript T st0 initSign A_pass k) Δ ω ≤ B ω / ((T.numSlots - k : ℕ) : ℝ) := by
  have hden_pos : (0 : ℝ) < ((T.numSlots - k : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hk
  have havg := step_condExp_avg_over_rem T st0 initSign A_pass k hk Δ hzero_stop ω
  cases hstop : (runTilePrefix T st0 initSign A_pass k ω).stopped
  · set R := (runTilePrefix T st0 initSign A_pass k ω).readCoords
    by_cases hp : 0 < (tileP T).eventProb (Replay.FiniteProductSpace.cylinder R ω)
    · rw [havg.2 hstop hp, smul_eq_mul, div_eq_inv_mul]
      refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hden_pos.le)
      simpa only [smul_eq_mul] using hsum ω hstop
    · have hp0 : ∑ ω' ∈ Replay.FiniteProductSpace.cylinder R ω, (tileP T).prob ω' = 0 :=
        le_antisymm (le_of_not_gt hp) (Finset.sum_nonneg fun _ _ => (tileP T).prob_nonneg _)
      have h0 : finCondExp (tileP T) (prefixTranscript T st0 initSign A_pass k) Δ ω = 0 := by
        unfold finCondExp; dsimp only; rw [prefixTranscript_fiber_eq_cylinder T st0 initSign A_pass k ω, hp0]; simp
      rw [h0]; exact div_nonneg (hB_nn ω) hden_pos.le
  · rw [havg.1 hstop]; exact div_nonneg (hB_nn ω) hden_pos.le

/-- Factored ideal linear drifts `drift_dU` & `drift_hb` for `step_S_ideal_drift_le`. -/
private lemma step_S_ideal_lin_drifts_le {A_pass C_pre : ℝ} {T : TileConfig P H s l}
    (st0 : GlobalStageState H.L) (initSign : Torus3D H.L → Bool)
    {k : ℕ} {i : Torus3D H.L} (hi : i ∈ T.Q_test) (ω : TileOmega P H T)
    (hstop : (runTilePrefix T st0 initSign A_pass k ω).stopped = false)
    (hpre : TilePrestateCond P H T A_pass C_pre (runTilePrefix T st0 initSign A_pass k ω))
    (hfar : ∀ a ∈ (runTilePrefix T st0 initSign A_pass k ω).curSt.activeSet,
      ∑ x ∈ (runTilePrefix T st0 initSign A_pass k ω).curSt.activeSet.filter
        (fun x => T.t ^ (-3 : ℝ) < (ResetGeom.torusLinfDist H.L a x : ℝ)),
        (torusSpatialWeight H.L a x) ^ 2 * ‖tilePhysH T (runTilePrefix T st0 initSign A_pass k ω) a x‖ ^ 2 ≤ P.C_A ^ 2 * T.t ^ 4)
    (hS_init : ∀ a ∈ T.Q_test, a ∈ (initTileExecState T st0 initSign).curSt.activeSet →
      TrialUpdates.weightedDefectS (tilePhysH T (initTileExecState T st0 initSign))
        (tileDiagU T (initTileExecState T st0 initSign)) a ≤ C_pre * T.M0)
    (hsm : TileStepSmallParams P H T C_pre)
    (hMl_le1 : 4 * (C_pre + 1) * T.t ^ (Freedman.deltaPar / 2) ≤ 1)
    (hiA : i ∈ (runTilePrefix T st0 initSign A_pass k ω).curSt.activeSet) :
    let st := runTilePrefix T st0 initSign A_pass k ω
    let M_l := runningMaxS T st0 initSign A_pass C_pre k ω
    let C_col := physColConst C_pre P.c_r P.C_r P.c_A P.C_A
    let C_op := physOpConst C_pre P.c_r P.C_r P.C_A
    let C_row := C_col ^ 2 + C_pre ^ 2
    let C_γ1 := slotGammaMeanConst C_pre P.C_r P.c_A
    let C₁ := C_pre * Real.sqrt 2 * C_op * C_γ1
    let C₂ := Real.sqrt 2 * C_col * C_γ1
    let C₃ := C_row
    let K_hb := C_row * (C_pre ^ 4 + C_row) + P.C_A ^ 2 * C_row * C_pre ^ 2
    let C_td := 1 + Real.sqrt (C_pre ^ 4 + C_col ^ 2) + Real.sqrt K_hb + 6 * K_hb
    let R : Finset (Torus3D H.L) := st.remSlots.toFinset ∩ st.curSt.activeSet
    let Eγ : Torus3D H.L → ℂ := fun x => (1 / 2 : ℝ) • ∑ ξ : Bool, ∑ f : Bool, Replay.flipStepWeight P.q s f • slotGamma T st x ξ f
    let S_i := TrialUpdates.weightedDefectS (tilePhysH T st) (tileDiagU T st) i
    (∑ j ∈ Finset.univ.erase i, (star (tilePhysH T st i j * tileDiagU T st j) * (TrialConc.sumPrincipalRowMean (tilePhysH T st) Eγ T.t R i j * tileDiagU T st j)).re) ≤
      C₁ * Real.sqrt S_i * (P.w * Real.sqrt (S_i + T.t) + C_td * T.t ^ Freedman.deltaPar) ∧
    (∑ j ∈ Finset.univ.erase i, (star (tilePhysH T st i j * tileDiagU T st j) * (tilePhysH T st i j * TrialConc.sumPrincipalDiagMean (tilePhysH T st) Eγ T.t R j)).re) ≤
      C₂ * Real.sqrt S_i * (P.w * Real.sqrt (C₃ * M_l + C₃ * T.t) + C_td * T.t ^ Freedman.deltaPar) := by
  intro st M_l C_col C_op C_row C_γ1 C₁ C₂ C₃ K_hb C_td R Eγ S_i
  have ht0 := T.t_pos; have ht1 := T.t_le_one; have hcr := P.hcr_pos; have hcA := P.hcA_pos
  have hCr : 0 < P.C_r := lt_of_lt_of_le hcr P.hcr_le; have hCA : 0 < P.C_A := lt_of_lt_of_le hcA P.hcA_le
  have hC0 : 0 < C_pre := lt_of_lt_of_le zero_lt_one hpre.hC_ge1
  have han := tilePrestate_physH_analytic_bounds hpre
  have hFp := tilePrestate_Fplus_S_le st0 initSign ω hstop hpre hfar hS_init hMl_le1
  have hCcol_pos := physColConst_pos hpre.hC_ge1 hcr P.hcr_le hcA P.hcA_le
  have hCop_pos := physOpConst_pos hpre.hC_ge1 hcr P.hcr_le hCA
  have hg1_nn : 0 ≤ C_γ1 := le_trans (by norm_num) (le_max_left _ _)
  set Fplus := TrialConc.diagAugmentedKernel (TrialConc.offDiagKernel (tilePhysH T st)) (C_pre ^ 2 * T.t)
  have hSi_nn : 0 ≤ S_i := by rw [show S_i = ∑ j ∈ Finset.univ.erase i, ‖tilePhysH T st i j * tileDiagU T st j‖ ^ 2 from weightedDefectS_eq_erase ..]; exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hF_nn : ∀ a b, 0 ≤ Fplus a b := fun a b => TrialConc.diagAugmentedKernel_nonneg (TrialConc.offDiagKernel_nonneg _) (by positivity) a b
  have hh_le : ∀ a b, ‖tilePhysH T st a b‖ ^ 2 ≤ Fplus a b := fun a b => by
    unfold Fplus TrialConc.diagAugmentedKernel TrialConc.offDiagKernel; by_cases hab : a = b
    · subst hab; simp only [↓reduceIte, zero_add]; have := pow_le_pow_left₀ (norm_nonneg _) (han.2.1 a a) 2; rwa [mul_pow, Real.sq_sqrt ht0.le] at this
    · simp [hab]
  have hF_row : ∀ a, ∑ b : Torus3D H.L, Fplus a b ≤ C_row := fun a => by
    unfold Fplus TrialConc.diagAugmentedKernel TrialConc.offDiagKernel
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ a)]; simp only [↓reduceIte, zero_add]
    have hoff : ∑ b ∈ Finset.univ.erase a, ((if a = b then 0 else ‖tilePhysH T st a b‖ ^ 2) + if a = b then C_pre ^ 2 * T.t else 0) ≤ C_col ^ 2 :=
      (le_of_eq (Finset.sum_congr rfl fun b hb => by simp only [ite_eq_right (Ne.symm (Finset.mem_erase.mp hb).1), add_zero]; rfl)).trans
        ((Finset.sum_le_univ_sum_of_nonneg (s := Finset.univ.erase a) fun _ => sq_nonneg _).trans (han.2.2.1 a))
    have hd : C_pre ^ 2 * T.t ≤ C_pre ^ 2 := by nlinarith [sq_nonneg C_pre]
    dsimp only [C_row]; linarith
  have hEγ_bd : ∀ x ∈ R, ‖Eγ x‖ ≤ C_γ1 * P.w * T.t * (‖tileDiagU T st x‖ + Real.sqrt T.t) := fun x hx => by
    have hm := (tile_single_slot_gamma_and_c_moments hpre hsm.ht_small hsm.ht_U hsm.ht_aux hsm.ht_sec hsm.hlam_r
      (List.mem_toFinset.mp (Finset.mem_inter.mp hx).1) (Finset.mem_inter.mp hx).2).2.2.1
    simpa only [Eγ, Complex.real_smul, mul_assoc] using hm
  have hsqrt_add : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → Real.sqrt (a + b) ≤ Real.sqrt a + Real.sqrt b := fun a b ha hb => by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    rw [add_sq, Real.sq_sqrt ha, Real.sq_sqrt hb]; linarith [mul_nonneg (Real.sqrt_nonneg a) (Real.sqrt_nonneg b)]
  have hU_le_C : ∀ j ∈ st.curSt.activeSet, ‖tileDiagU T st j‖ ≤ C_pre := fun j hj => by
    have ha1 : T.t ^ Freedman.aStarPar ≤ 1 := Real.rpow_le_one ht0.le ht1 (by unfold Freedman.aStarPar Freedman.sPar; norm_num)
    exact (hpre.hU_cap j hj).trans (by nlinarith)
  have hsqt_d : Real.sqrt T.t ≤ T.t ^ Freedman.deltaPar := by
    rw [Real.sqrt_eq_rpow]; exact Real.rpow_le_rpow_of_exponent_ge ht0 ht1 (by unfold Freedman.deltaPar; norm_num)
  set t_d : ℝ := C_td * T.t ^ Freedman.deltaPar
  let drift_dU := ∑ j ∈ Finset.univ.erase i, (star (tilePhysH T st i j * tileDiagU T st j) * (TrialConc.sumPrincipalRowMean (tilePhysH T st) Eγ T.t R i j * tileDiagU T st j)).re
  let drift_hb := ∑ j ∈ Finset.univ.erase i, (star (tilePhysH T st i j * tileDiagU T st j) * (tilePhysH T st i j * TrialConc.sumPrincipalDiagMean (tilePhysH T st) Eγ T.t R j)).re
  -- Bound 1: drift_dU
  have hdU : drift_dU ≤ C₁ * Real.sqrt S_i * (P.w * Real.sqrt (S_i + T.t) + t_d) := by
    have hop_row : ∀ v : Torus3D H.L → ℂ, ∑ j : Torus3D H.L, ‖∑ x : Torus3D H.L, v x * tilePhysH T st x j‖ ^ 2 ≤ (C_op ^ 2 / T.t) * ∑ x : Torus3D H.L, ‖v x‖ ^ 2 := fun v => by
      have hop := (Traces.opNormLe_iff_sq _ (by positivity)).mp han.2.2.2.1 v
      have hlhs : ∑ j : Torus3D H.L, ‖∑ x : Torus3D H.L, v x * tilePhysH T st x j‖ ^ 2 = Traces.vecNormSq (tilePhysH T st *ᵥ v) :=
        Finset.sum_congr rfl fun j _ => by
          congr 2; simp only [Matrix.mulVec, dotProduct]; exact Finset.sum_congr rfl fun x _ => by
            have hsym : tilePhysH T st j x = tilePhysH T st x j := by simpa [Matrix.transpose_apply] using congrFun (congrFun han.1 x) j
            rw [hsym, mul_comm]
      rw [hlhs]; exact hop.trans_eq (by unfold Traces.vecNormSq; rw [div_pow, Real.sq_sqrt ht0.le])
    have hl2 := TrialConc.principal_row_mean_l2_le (tilePhysH T st) Eγ (tileDiagU T st) R i hCop_pos.le hg1_nn P.hw_pos.le ht0 hop_row hEγ_bd
    have hR_sum : ∑ x ∈ R, ‖tilePhysH T st i x‖ ^ 2 * (‖tileDiagU T st x‖ ^ 2 + T.t) ≤ (S_i + T.t) + (C_pre ^ 4 + C_col ^ 2) * T.t := by
      refine (Finset.sum_le_univ_sum_of_nonneg fun _ => by positivity).trans ?_
      simp_rw [mul_add, Finset.sum_add_distrib]
      rw [← Finset.add_sum_erase Finset.univ (fun x => ‖tilePhysH T st i x‖ ^ 2 * ‖tileDiagU T st x‖ ^ 2) (Finset.mem_univ i),
        show ∑ x ∈ Finset.univ.erase i, ‖tilePhysH T st i x‖ ^ 2 * ‖tileDiagU T st x‖ ^ 2 = S_i by
          dsimp only [S_i]; rw [weightedDefectS_eq_erase]; exact Finset.sum_congr rfl fun _ _ => by rw [norm_mul, mul_pow]]
      have hd : ‖tilePhysH T st i i‖ ^ 2 * ‖tileDiagU T st i‖ ^ 2 ≤ C_pre ^ 4 * T.t := by
        have h1 := pow_le_pow_left₀ (norm_nonneg _) (han.2.1 i i) 2; rw [mul_pow, Real.sq_sqrt ht0.le] at h1
        have h2 := pow_le_pow_left₀ (norm_nonneg _) (hU_le_C i hiA) 2
        exact (mul_le_mul h1 h2 (sq_nonneg _) (by positivity)).trans_eq (by ring)
      have h2 : ∑ x : Torus3D H.L, ‖tilePhysH T st i x‖ ^ 2 * T.t ≤ C_col ^ 2 * T.t := by
        rw [← Finset.sum_mul]; exact mul_le_mul_of_nonneg_right (han.2.2.1 i) ht0.le
      linarith
    have hsqrt_R : Real.sqrt (∑ x ∈ R, ‖tilePhysH T st i x‖ ^ 2 * (‖tileDiagU T st x‖ ^ 2 + T.t)) ≤
        Real.sqrt (S_i + T.t) + Real.sqrt (C_pre ^ 4 + C_col ^ 2) * Real.sqrt T.t := by
      refine (Real.sqrt_le_sqrt hR_sum).trans ((hsqrt_add (S_i + T.t) ((C_pre ^ 4 + C_col ^ 2) * T.t) (by positivity) (by positivity)).trans_eq ?_)
      rw [Real.sqrt_mul (by positivity)]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ.erase i) (fun j => ‖tilePhysH T st i j * tileDiagU T st j‖)
      (fun j => ‖TrialConc.sumPrincipalRowMean (tilePhysH T st) Eγ T.t R i j * tileDiagU T st j‖)
    have hRHS_l2 : ∑ j ∈ Finset.univ.erase i, ‖TrialConc.sumPrincipalRowMean (tilePhysH T st) Eγ T.t R i j * tileDiagU T st j‖ ^ 2 ≤
        C_pre ^ 2 * ∑ j : Torus3D H.L, ‖TrialConc.sumPrincipalRowMean (tilePhysH T st) Eγ T.t R i j‖ ^ 2 := by
      refine (Finset.sum_le_sum fun j _ => ?_).trans ((Finset.sum_le_univ_sum_of_nonneg fun _ => by positivity).trans_eq (Finset.mul_sum _ _ _).symm)
      by_cases hjA : j ∈ st.curSt.activeSet
      · rw [norm_mul, mul_pow, mul_comm]; exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hU_le_C j hjA) 2) (sq_nonneg _)
      · have h0 : TrialConc.sumPrincipalRowMean (tilePhysH T st) Eγ T.t R i j = 0 := by
          unfold TrialConc.sumPrincipalRowMean TrialConc.principalRowInc; exact Finset.sum_eq_zero fun _ _ => by simp [tilePhysH, hjA]
        rw [h0, zero_mul, norm_zero, zero_pow two_ne_zero, mul_zero]
    have hlin_abs : drift_dU ≤ Real.sqrt S_i * (C_pre * Real.sqrt (∑ j : Torus3D H.L, ‖TrialConc.sumPrincipalRowMean (tilePhysH T st) Eγ T.t R i j‖ ^ 2)) := by
      have h1 : drift_dU ≤ ∑ j ∈ Finset.univ.erase i, ‖tilePhysH T st i j * tileDiagU T st j‖ *
          ‖TrialConc.sumPrincipalRowMean (tilePhysH T st) Eγ T.t R i j * tileDiagU T st j‖ :=
        Finset.sum_le_sum fun j _ => (Complex.re_le_norm _).trans (by rw [norm_mul, norm_star])
      refine h1.trans (le_of_sq_le_sq ?_ (by positivity))
      rw [mul_pow, mul_pow, Real.sq_sqrt hSi_nn, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
      have hSi_eq : ∑ j ∈ Finset.univ.erase i, ‖tilePhysH T st i j * tileDiagU T st j‖ ^ 2 = S_i := (weightedDefectS_eq_erase ..).symm
      rw [hSi_eq] at hcs
      exact hcs.trans (mul_le_mul_of_nonneg_left hRHS_l2 hSi_nn)
    have hte_d : P.w * (Real.sqrt (C_pre ^ 4 + C_col ^ 2) * Real.sqrt T.t) ≤ t_d := by
      have hw1 : P.w ≤ 1 := by linarith [P.hw_lt_quarter]
      have h1 : Real.sqrt (C_pre ^ 4 + C_col ^ 2) * Real.sqrt T.t ≤ t_d := by
        calc _ ≤ Real.sqrt (C_pre ^ 4 + C_col ^ 2) * T.t ^ Freedman.deltaPar := mul_le_mul_of_nonneg_left hsqt_d (Real.sqrt_nonneg _)
          _ ≤ C_td * T.t ^ Freedman.deltaPar := mul_le_mul_of_nonneg_right (by dsimp only [C_td]; linarith [Real.sqrt_nonneg K_hb, show 0 ≤ 6 * K_hb by positivity]) (Real.rpow_nonneg ht0.le _)
      exact (mul_le_mul_of_nonneg_right hw1 (by positivity)).trans (by simpa using h1)
    calc drift_dU ≤ Real.sqrt S_i * (C_pre * (Real.sqrt 2 * C_op * C_γ1 * P.w * (Real.sqrt (S_i + T.t) + Real.sqrt (C_pre ^ 4 + C_col ^ 2) * Real.sqrt T.t))) :=
          hlin_abs.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hl2.trans (mul_le_mul_of_nonneg_left hsqrt_R (mul_nonneg (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) hCop_pos.le) hg1_nn) P.hw_pos.le))) hC0.le) (Real.sqrt_nonneg _))
      _ = C₁ * Real.sqrt S_i * (P.w * Real.sqrt (S_i + T.t) + P.w * (Real.sqrt (C_pre ^ 4 + C_col ^ 2) * Real.sqrt T.t)) := by dsimp only [C₁]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add le_rfl hte_d) (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hC0.le (Real.sqrt_nonneg _)) hCop_pos.le) hg1_nn) (Real.sqrt_nonneg _))
  -- Bound 2: drift_hb
  have hhb : drift_hb ≤ C₂ * Real.sqrt S_i * (P.w * Real.sqrt (C₃ * M_l + C₃ * T.t) + t_d) := by
    have hdiag_bd : ∀ j, ‖TrialConc.sumPrincipalDiagMean (tilePhysH T st) Eγ T.t R j‖ ^ 2 ≤
        2 * C_col ^ 2 * C_γ1 ^ 2 * P.w ^ 2 * ∑ x : Torus3D H.L, Fplus j x * (‖tileDiagU T st x‖ ^ 2 + T.t) := fun j => by
      have hcol_sq : ∀ a, ∑ x, ‖tilePhysH T st x a‖ ^ 2 ≤ C_col ^ 2 := fun a => by
        have heq : ∑ x, ‖tilePhysH T st x a‖ ^ 2 = ∑ x, ‖tilePhysH T st a x‖ ^ 2 := Finset.sum_congr rfl fun x _ => by
          have hsym : tilePhysH T st x a = tilePhysH T st a x := by simpa [Matrix.transpose_apply] using congrFun (congrFun han.1 a) x
          rw [hsym]
        rw [heq]; exact han.2.2.1 a
      have hd := (TrialConc.principal_row_mean_linf_and_diag_le han.1 Eγ (tileDiagU T st) R j hCcol_pos.le hg1_nn P.hw_pos.le ht0 hcol_sq hEγ_bd).2
      have hsq := pow_le_pow_left₀ (norm_nonneg _) hd 2
      rw [mul_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),
        Real.sq_sqrt (Finset.sum_nonneg fun _ _ => by positivity)] at hsq
      exact hsq.trans (mul_le_mul_of_nonneg_left ((Finset.sum_le_univ_sum_of_nonneg fun _ => by positivity).trans
        (Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_right (hh_le j x) (by positivity))) (by positivity))
    have hconv_full : ∑ j : Torus3D H.L, Fplus i j * ∑ x : Torus3D H.L, Fplus j x * (‖tileDiagU T st x‖ ^ 2 + T.t) ≤
        (C₃ * M_l + C₃ * T.t) + K_hb * T.t := by
      have hsplit : ∑ j : Torus3D H.L, Fplus i j * ∑ x : Torus3D H.L, Fplus j x * (‖tileDiagU T st x‖ ^ 2 + T.t) =
          (∑ j : Torus3D H.L, Fplus i j * ∑ x : Torus3D H.L, Fplus j x * ‖tileDiagU T st x‖ ^ 2) +
          (∑ j : Torus3D H.L, Fplus i j * ∑ x : Torus3D H.L, Fplus j x * T.t) := by
        rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun j _ => ?_
        rw [← mul_add, ← Finset.sum_add_distrib]; congr 1; exact Finset.sum_congr rfl fun _ _ => by ring
      rw [hsplit]
      have ht_part : ∑ j : Torus3D H.L, Fplus i j * ∑ x : Torus3D H.L, Fplus j x * T.t ≤ C_row ^ 2 * T.t := by
        calc _ ≤ ∑ j : Torus3D H.L, Fplus i j * (C_row * T.t) := Finset.sum_le_sum fun j _ =>
              mul_le_mul_of_nonneg_left (by rw [← Finset.sum_mul]; exact mul_le_mul_of_nonneg_right (hF_row j) ht0.le) (hF_nn i j)
          _ = (∑ j : Torus3D H.L, Fplus i j) * (C_row * T.t) := (Finset.sum_mul _ _ _).symm
          _ ≤ C_row * (C_row * T.t) := mul_le_mul_of_nonneg_right (hF_row i) (by positivity)
          _ = C_row ^ 2 * T.t := by ring
      have hU_part := hFp.2.2.2.2 i hi hiA
      have hC3_nn : 0 ≤ C₃ * T.t := by positivity
      dsimp only [C₃, K_hb]; linarith
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ.erase i) (fun j => ‖tilePhysH T st i j * tileDiagU T st j‖)
      (fun j => ‖tilePhysH T st i j * TrialConc.sumPrincipalDiagMean (tilePhysH T st) Eγ T.t R j‖)
    have hlin_abs : drift_hb ≤ Real.sqrt S_i * Real.sqrt (∑ j : Torus3D H.L, ‖tilePhysH T st i j‖ ^ 2 * ‖TrialConc.sumPrincipalDiagMean (tilePhysH T st) Eγ T.t R j‖ ^ 2) := by
      have h1 : drift_hb ≤ ∑ j ∈ Finset.univ.erase i, ‖tilePhysH T st i j * tileDiagU T st j‖ *
          ‖tilePhysH T st i j * TrialConc.sumPrincipalDiagMean (tilePhysH T st) Eγ T.t R j‖ :=
        Finset.sum_le_sum fun j _ => (Complex.re_le_norm _).trans (by rw [norm_mul, norm_star])
      refine h1.trans (le_of_sq_le_sq ?_ (by positivity))
      rw [mul_pow, Real.sq_sqrt hSi_nn, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => by positivity)]
      have hSi_eq : ∑ j ∈ Finset.univ.erase i, ‖tilePhysH T st i j * tileDiagU T st j‖ ^ 2 = S_i := (weightedDefectS_eq_erase ..).symm
      rw [hSi_eq] at hcs
      have hsub : ∑ j ∈ Finset.univ.erase i, ‖tilePhysH T st i j * TrialConc.sumPrincipalDiagMean (tilePhysH T st) Eγ T.t R j‖ ^ 2 ≤
          ∑ j : Torus3D H.L, ‖tilePhysH T st i j‖ ^ 2 * ‖TrialConc.sumPrincipalDiagMean (tilePhysH T st) Eγ T.t R j‖ ^ 2 :=
        (le_of_eq (Finset.sum_congr rfl fun _ _ => by rw [norm_mul, mul_pow])).trans (Finset.sum_le_univ_sum_of_nonneg fun _ => by positivity)
      exact hcs.trans (mul_le_mul_of_nonneg_left hsub hSi_nn)
    have hsq_in : Real.sqrt (∑ j : Torus3D H.L, ‖tilePhysH T st i j‖ ^ 2 * ‖TrialConc.sumPrincipalDiagMean (tilePhysH T st) Eγ T.t R j‖ ^ 2) ≤
        C₂ * (P.w * Real.sqrt (C₃ * M_l + C₃ * T.t) + t_d) := by
      have h1 : ∑ j : Torus3D H.L, ‖tilePhysH T st i j‖ ^ 2 * ‖TrialConc.sumPrincipalDiagMean (tilePhysH T st) Eγ T.t R j‖ ^ 2 ≤
          (2 * C_col ^ 2 * C_γ1 ^ 2 * P.w ^ 2) * ((C₃ * M_l + C₃ * T.t) + K_hb * T.t) := by
        calc _ ≤ ∑ j : Torus3D H.L, Fplus i j * (2 * C_col ^ 2 * C_γ1 ^ 2 * P.w ^ 2 * ∑ x : Torus3D H.L, Fplus j x * (‖tileDiagU T st x‖ ^ 2 + T.t)) :=
              Finset.sum_le_sum fun j _ => mul_le_mul (hh_le i j) (hdiag_bd j) (sq_nonneg _) (hF_nn i j)
          _ = (2 * C_col ^ 2 * C_γ1 ^ 2 * P.w ^ 2) * ∑ j : Torus3D H.L, Fplus i j * ∑ x : Torus3D H.L, Fplus j x * (‖tileDiagU T st x‖ ^ 2 + T.t) := by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left hconv_full (by positivity)
      have hsqrt1 := Real.sqrt_le_sqrt h1
      have hC2_nn : 0 ≤ C₂ := mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) hCcol_pos.le) hg1_nn
      have hCrow_nn : 0 ≤ C_row := by dsimp only [C_row]; positivity
      have hC3_nn : 0 ≤ C₃ := by dsimp only [C₃]; positivity
      have hKhb_nn : 0 ≤ K_hb := by dsimp only [K_hb]; positivity
      rw [Real.sqrt_mul (by positivity), show Real.sqrt (2 * C_col ^ 2 * C_γ1 ^ 2 * P.w ^ 2) = C₂ * P.w by
        dsimp only [C₂]; rw [show 2 * C_col ^ 2 * C_γ1 ^ 2 * P.w ^ 2 = 2 * (C_col * C_γ1 * P.w) ^ 2 by ring,
          Real.sqrt_mul (by norm_num), Real.sqrt_sq (mul_nonneg (mul_nonneg hCcol_pos.le hg1_nn) P.hw_pos.le)]; ring] at hsqrt1
      have hsqrt2 : Real.sqrt ((C₃ * M_l + C₃ * T.t) + K_hb * T.t) ≤ Real.sqrt (C₃ * M_l + C₃ * T.t) + Real.sqrt K_hb * Real.sqrt T.t := by
        refine (hsqrt_add _ _ (add_nonneg (mul_nonneg hC3_nn hFp.1) (mul_nonneg hC3_nn ht0.le)) (mul_nonneg hKhb_nn ht0.le)).trans_eq ?_; rw [Real.sqrt_mul hKhb_nn]
      have hw_khb : P.w * (Real.sqrt K_hb * Real.sqrt T.t) ≤ t_d := by
        have hw1 : P.w ≤ 1 := by linarith [P.hw_lt_quarter]
        have h2 : Real.sqrt K_hb * Real.sqrt T.t ≤ t_d :=
          (mul_le_mul_of_nonneg_left hsqt_d (Real.sqrt_nonneg _)).trans
            (mul_le_mul_of_nonneg_right (by dsimp only [C_td]; linarith [Real.sqrt_nonneg (C_pre ^ 4 + C_col ^ 2), show 0 ≤ 6 * K_hb by positivity]) (Real.rpow_nonneg ht0.le _))
        exact (mul_le_mul_of_nonneg_right hw1 (by positivity)).trans (by simpa using h2)
      calc _ ≤ C₂ * P.w * (Real.sqrt (C₃ * M_l + C₃ * T.t) + Real.sqrt K_hb * Real.sqrt T.t) := hsqrt1.trans (mul_le_mul_of_nonneg_left hsqrt2 (mul_nonneg hC2_nn P.hw_pos.le))
        _ = C₂ * (P.w * Real.sqrt (C₃ * M_l + C₃ * T.t) + P.w * (Real.sqrt K_hb * Real.sqrt T.t)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add le_rfl hw_khb) (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) hCcol_pos.le) hg1_nn)
    exact (hlin_abs.trans (mul_le_mul_of_nonneg_left hsq_in (Real.sqrt_nonneg _))).trans_eq (by ring)
  exact ⟨hdU, hhb⟩

/-- Factored quadratic ideal sums (`‖d0 U‖²` and `‖h b0‖² + ‖d0 b0‖²`) for `step_S_ideal_drift_le`. -/
private lemma step_S_ideal_quad_sums_le {A_pass C_pre : ℝ} {T : TileConfig P H s l}
    (st0 : GlobalStageState H.L) (initSign : Torus3D H.L → Bool)
    {k : ℕ} (hk : k < T.numSlots) {i : Torus3D H.L} (hi : i ∈ T.Q_test) (ω : TileOmega P H T)
    (hstop : (runTilePrefix T st0 initSign A_pass k ω).stopped = false)
    (hpre : TilePrestateCond P H T A_pass C_pre (runTilePrefix T st0 initSign A_pass k ω))
    (hfar : ∀ a ∈ (runTilePrefix T st0 initSign A_pass k ω).curSt.activeSet,
      ∑ x ∈ (runTilePrefix T st0 initSign A_pass k ω).curSt.activeSet.filter
        (fun x => T.t ^ (-3 : ℝ) < (ResetGeom.torusLinfDist H.L a x : ℝ)),
        (torusSpatialWeight H.L a x) ^ 2 * ‖tilePhysH T (runTilePrefix T st0 initSign A_pass k ω) a x‖ ^ 2 ≤ P.C_A ^ 2 * T.t ^ 4)
    (hS_init : ∀ a ∈ T.Q_test, a ∈ (initTileExecState T st0 initSign).curSt.activeSet →
      TrialUpdates.weightedDefectS (tilePhysH T (initTileExecState T st0 initSign))
        (tileDiagU T (initTileExecState T st0 initSign)) a ≤ C_pre * T.M0)
    (hsm : TileStepSmallParams P H T C_pre)
    (hMl_le1 : 4 * (C_pre + 1) * T.t ^ (Freedman.deltaPar / 2) ≤ 1)
    (hiA : i ∈ (runTilePrefix T st0 initSign A_pass k ω).curSt.activeSet) :
    let st := runTilePrefix T st0 initSign A_pass k ω
    let hlen := (runTilePrefix_remSlots_invariants T st0 initSign A_pass k ω).1 hstop hk.le
    let Srest := stepRestCoords T st0 initSign A_pass k hk ω
    let wt := fun u : (c : {c // c ∈ Srest}) → TileVal H.L T.numSlots T.U_phys (H.m - s) c.1 => ∏ c, (tileP T).margin c.1 (u c)
    let M_l := runningMaxS T st0 initSign A_pass C_pre k ω
    let C_col := physColConst C_pre P.c_r P.C_r P.c_A P.C_A
    let C_row := C_col ^ 2 + C_pre ^ 2
    let C_γ4 := slotGammaFourthConst P.C_r P.c_A
    let H0 := C_pre + C_pre ^ 4
    let K_hb := C_row * (C_pre ^ 4 + C_row) + P.C_A ^ 2 * C_row * C_pre ^ 2
    (∑ idx : Fin (T.numSlots - k), (2⁻¹ : ℝ) * ∑ ξ : Bool, ∑ u, wt u *
      (let x := st.remSlots[idx.val]'(by rw [hlen]; exact idx.isLt); let ω' := stepOverride T st0 initSign A_pass k hk ω idx ξ u
       let d0 := fun j => (-(stepIdealC T st x ξ ω' 0 0)) * tilePhysH T st i x * tilePhysH T st x j
       ∑ j ∈ Finset.univ.erase i, ‖d0 j * tileDiagU T st j‖ ^ 2) ≤
      2 * C_row * P.w * M_l + 2 * K_hb * T.t) ∧
    (∑ idx : Fin (T.numSlots - k), (2⁻¹ : ℝ) * ∑ ξ : Bool, ∑ u, wt u *
      (let x := st.remSlots[idx.val]'(by rw [hlen]; exact idx.isLt); let ω' := stepOverride T st0 initSign A_pass k hk ω idx ξ u
       let d0 := fun j => (-(stepIdealC T st x ξ ω' 0 0)) * tilePhysH T st i x * tilePhysH T st x j
       let b0 := fun j => (-(stepIdealC T st x ξ ω' 0 0)) * tilePhysH T st j x * tilePhysH T st x j / (Real.sqrt T.t : ℂ)
       ∑ j : Torus3D H.L, (‖tilePhysH T st i j * b0 j‖ ^ 2 + ‖d0 j * b0 j‖ ^ 2)) ≤
      (2 + C_γ4 * C_pre ^ 2) * C_row * H0 * T.t ^ Freedman.deltaPar) := by
  intro st hlen Srest wt M_l C_col C_row C_γ4 H0 K_hb
  have ht0 := T.t_pos; have ht1 := T.t_le_one; have hcr := P.hcr_pos; have hcA := P.hcA_pos
  have hC0 : 0 < C_pre := lt_of_lt_of_le zero_lt_one hpre.hC_ge1
  have hnd : st.remSlots.Nodup := (runTilePrefix_remSlots_invariants T st0 initSign A_pass k ω).2
  have han := tilePrestate_physH_analytic_bounds hpre
  have hFp := tilePrestate_Fplus_S_le st0 initSign ω hstop hpre hfar hS_init hMl_le1
  have hg4_nn : 0 ≤ C_γ4 := le_trans (by norm_num) (le_max_left _ _)
  set R : Finset (Torus3D H.L) := st.remSlots.toFinset ∩ st.curSt.activeSet
  set Fplus := TrialConc.diagAugmentedKernel (TrialConc.offDiagKernel (tilePhysH T st)) (C_pre ^ 2 * T.t)
  let Eγ2 : Torus3D H.L → ℝ := fun x => (1 / 2 : ℝ) * ∑ ξ : Bool, ∑ f : Bool, Replay.flipStepWeight P.q s f * ‖slotGamma T st x ξ f‖ ^ 2
  let Eγ4 : Torus3D H.L → ℝ := fun x => (1 / 2 : ℝ) * ∑ ξ : Bool, ∑ f : Bool, Replay.flipStepWeight P.q s f * ‖slotGamma T st x ξ f‖ ^ 4
  have hF_nn : ∀ a b, 0 ≤ Fplus a b := fun a b => TrialConc.diagAugmentedKernel_nonneg (TrialConc.offDiagKernel_nonneg _) (by positivity) a b
  have hh_le : ∀ a b, ‖tilePhysH T st a b‖ ^ 2 ≤ Fplus a b := fun a b => by
    unfold Fplus TrialConc.diagAugmentedKernel TrialConc.offDiagKernel; by_cases hab : a = b
    · subst hab; simp only [↓reduceIte, zero_add]; have := pow_le_pow_left₀ (norm_nonneg _) (han.2.1 a a) 2; rwa [mul_pow, Real.sq_sqrt ht0.le] at this
    · simp [hab]
  have hF_row : ∀ a, ∑ b : Torus3D H.L, Fplus a b ≤ C_row := fun a => by
    unfold Fplus TrialConc.diagAugmentedKernel TrialConc.offDiagKernel
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ a)]; simp only [↓reduceIte, zero_add]
    have hoff : ∑ b ∈ Finset.univ.erase a, ((if a = b then 0 else ‖tilePhysH T st a b‖ ^ 2) + if a = b then C_pre ^ 2 * T.t else 0) ≤ C_col ^ 2 :=
      (le_of_eq (Finset.sum_congr rfl fun b hb => by simp only [ite_eq_right (Ne.symm (Finset.mem_erase.mp hb).1), add_zero]; rfl)).trans
        ((Finset.sum_le_univ_sum_of_nonneg (s := Finset.univ.erase a) fun _ => sq_nonneg _).trans (han.2.2.1 a))
    have hd : C_pre ^ 2 * T.t ≤ C_pre ^ 2 := by nlinarith [sq_nonneg C_pre]
    dsimp only [C_row]; linarith
  have hF_max : ∀ a b, Fplus a b ≤ C_pre ^ 2 * T.t := fun a b => by
    unfold Fplus TrialConc.diagAugmentedKernel TrialConc.offDiagKernel; by_cases hab : a = b
    · subst hab; simp only [↓reduceIte, zero_add, le_rfl]
    · simp only [ite_eq_right hab, add_zero]; have := pow_le_pow_left₀ (norm_nonneg _) (han.2.1 a b) 2; rwa [mul_pow, Real.sq_sqrt ht0.le] at this
  have hF_H : ∀ a, ∑ b : Torus3D H.L, (Fplus a b) ^ 2 ≤ H0 * T.Hscale := fun a => by
    unfold Fplus TrialConc.diagAugmentedKernel TrialConc.offDiagKernel
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ a)]; simp only [↓reduceIte, zero_add]
    have hdiag : (C_pre ^ 2 * T.t) ^ 2 ≤ C_pre ^ 4 * T.Hscale := by
      unfold TileConfig.Hscale; rw [mul_pow, ← pow_mul, ← Real.rpow_natCast T.t 2]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge ht0 ht1 (by unfold Freedman.deltaPar; norm_num)) (by positivity)
    have hoff : ∑ b ∈ Finset.univ.erase a, ((if a = b then 0 else ‖tilePhysH T st a b‖ ^ 2) + if a = b then C_pre ^ 2 * T.t else 0) ^ 2 ≤ C_pre * T.Hscale := by
      have heq : ∑ b ∈ Finset.univ.erase a, ((if a = b then 0 else ‖tilePhysH T st a b‖ ^ 2) + if a = b then C_pre ^ 2 * T.t else 0) ^ 2 =
          ∑ b ∈ Finset.univ.erase a, ‖tilePhysH T st a b‖ ^ 4 :=
        Finset.sum_congr rfl fun b hb => by simp only [ite_eq_right (Ne.symm (Finset.mem_erase.mp hb).1), add_zero]; ring
      rw [heq]; by_cases ha : a ∈ st.curSt.activeSet
      · rw [← rowFourthSumH_eq_erase]; exact hpre.hH_cap a ha
      · rw [Finset.sum_eq_zero fun _ _ => by simp [tilePhysH, ha]]; exact mul_nonneg hC0.le (by unfold TileConfig.Hscale; positivity)
    dsimp only [H0]; linarith
  have hpm := TrialConc.principal_moment_majorants (tilePhysH T st) Fplus (tileDiagU T st) Eγ2 Eγ4 R i
    (by norm_num : (0 : ℝ) ≤ 2) hg4_nn P.hw_pos.le ht0 hF_nn hh_le
    (fun x _ => mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun f _ => mul_nonneg (Replay.flipStepWeight_nonneg P.hq0 P.hq_lt1 s f) (sq_nonneg _)))
    (fun x hx => (tile_single_slot_gamma_and_c_moments hpre hsm.ht_small hsm.ht_U hsm.ht_aux hsm.ht_sec hsm.hlam_r (List.mem_toFinset.mp (Finset.mem_inter.mp hx).1) (Finset.mem_inter.mp hx).2).2.2.2.2.2.1)
    (fun x hx => ((tile_single_slot_gamma_and_c_moments hpre hsm.ht_small hsm.ht_U hsm.ht_aux hsm.ht_sec hsm.hlam_r (List.mem_toFinset.mp (Finset.mem_inter.mp hx).1) (Finset.mem_inter.mp hx).2).2.2.2.2.2.2.1).trans (by
      have hlam1 : H.lam ^ 2 ≤ 1 := by nlinarith [lam_le_one H, show 0 ≤ H.lam from Real.sqrt_nonneg _]
      have hw1 : P.w ≤ 1 := by linarith [P.hw_lt_quarter]
      have hprod : P.w * H.lam ^ 2 ≤ 1 := by nlinarith [P.hw_pos, sq_nonneg H.lam]
      calc C_γ4 * (P.w * T.t) * H.lam ^ 2 = (C_γ4 * T.t) * (P.w * H.lam ^ 2) := by ring
        _ ≤ (C_γ4 * T.t) * 1 := mul_le_mul_of_nonneg_left hprod (mul_nonneg hg4_nn ht0.le)
        _ = C_γ4 * T.t := mul_one _))
    hF_row hF_max hF_H
  have hHrat : H0 * T.Hscale / T.t = H0 * T.t ^ Freedman.deltaPar := by
    unfold TileConfig.Hscale; rw [Real.rpow_add ht0, Real.rpow_one]; field_simp [ht0.ne']
  -- Bound 3 & 4: var_Z and drift_db via marginalization over R + principal_moment_majorants
  have hsum_d0U2 : ∑ idx : Fin (T.numSlots - k), (2⁻¹ : ℝ) * ∑ ξ : Bool, ∑ u, wt u *
        (let x := st.remSlots[idx.val]'(by rw [hlen]; exact idx.isLt); let ω' := stepOverride T st0 initSign A_pass k hk ω idx ξ u
         let d0 := fun j => (-(stepIdealC T st x ξ ω' 0 0)) * tilePhysH T st i x * tilePhysH T st x j
         ∑ j ∈ Finset.univ.erase i, ‖d0 j * tileDiagU T st j‖ ^ 2) ≤
      2 * C_row * P.w * M_l + 2 * K_hb * T.t := by
    have hslot : ∀ idx : Fin (T.numSlots - k), let x := st.remSlots[idx.val]'(by rw [hlen]; exact idx.isLt)
        (2⁻¹ : ℝ) * ∑ ξ : Bool, ∑ u, wt u *
          (let ω' := stepOverride T st0 initSign A_pass k hk ω idx ξ u
           ∑ j ∈ Finset.univ.erase i, ‖((-(stepIdealC T st x ξ ω' 0 0)) * tilePhysH T st i x * tilePhysH T st x j) * tileDiagU T st j‖ ^ 2) =
        if x ∈ st.curSt.activeSet then ∑ j ∈ Finset.univ.erase i, (Eγ2 x * ‖tilePhysH T st i x * tilePhysH T st x j‖ ^ 2 / T.t) * ‖tileDiagU T st j‖ ^ 2 else 0 := fun idx => by
      intro x; have hx_rem : x ∈ st.remSlots := List.getElem_mem _
      by_cases hx_act : x ∈ st.curSt.activeSet
      · rw [ite_eq_left hx_act]; have hx_nt : (st.curSt.site x).kind ≠ .terminal := (Finset.mem_filter.mp hx_act).2
        have hpt : ∀ ξ u, ∑ j ∈ Finset.univ.erase i, ‖((-(stepIdealC T st x ξ (stepOverride T st0 initSign A_pass k hk ω idx ξ u) 0 0)) * tilePhysH T st i x * tilePhysH T st x j) * tileDiagU T st j‖ ^ 2 =
            ∑ j ∈ Finset.univ.erase i, (‖slotGamma T st x ξ (omegaNextFlip T (stepOverride T st0 initSign A_pass k hk ω idx ξ u) x)‖ ^ 2 * ‖tilePhysH T st i x * tilePhysH T st x j‖ ^ 2 / T.t) * ‖tileDiagU T st j‖ ^ 2 :=
          fun ξ u => Finset.sum_congr rfl fun j _ => by
            unfold stepIdealC; simp only [hx_nt, and_self, ↓reduceIte]
            rw [norm_mul, norm_mul, norm_mul, norm_neg, norm_div, Complex.norm_of_nonneg (Real.sqrt_nonneg _),
              mul_pow, mul_pow, mul_pow, div_pow, Real.sq_sqrt ht0.le, norm_mul, mul_pow]; ring
        simp_rw [hpt]
        have havg := avg_over_aux_and_rest_of_nextFlip T st0 initSign A_pass hk ω hstop hx_rem hx_act idx
          (fun ξ f => ∑ j ∈ Finset.univ.erase i, (‖slotGamma T st x ξ f‖ ^ 2 * ‖tilePhysH T st i x * tilePhysH T st x j‖ ^ 2 / T.t) * ‖tileDiagU T st j‖ ^ 2)
        simp only [smul_eq_mul, one_div] at havg; rw [havg]; dsimp only [Eγ2]
        simp_rw [Finset.mul_sum]; conv_lhs => arg 2; ext ξ; rw [Finset.sum_comm]
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ => ?_
        simp only [one_div, Finset.sum_mul, Finset.sum_div]
        exact Finset.sum_congr rfl fun ξ _ => Finset.sum_congr rfl fun f _ => by ring
      · rw [ite_eq_right hx_act]; have ht : (st.curSt.site x).kind = .terminal := by by_contra h; exact hx_act (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
        simp [stepIdealC, ht]
    simp_rw [hslot]
    rw [sum_remSlots_idx_eq st.remSlots hnd hlen (fun x => if x ∈ st.curSt.activeSet then
      ∑ j ∈ Finset.univ.erase i, (Eγ2 x * ‖tilePhysH T st i x * tilePhysH T st x j‖ ^ 2 / T.t) * ‖tileDiagU T st j‖ ^ 2 else 0),
      ← Finset.sum_filter, show st.remSlots.toFinset.filter (fun x => x ∈ st.curSt.activeSet) = R by ext x; simp [R]]
    have h1 := (Finset.sum_le_sum fun x _ => Finset.sum_le_univ_sum_of_nonneg (s := Finset.univ.erase i) fun _ => by
      exact mul_nonneg (div_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun f _ => mul_nonneg (Replay.flipStepWeight_nonneg P.hq0 P.hq_lt1 s f) (sq_nonneg _))) (sq_nonneg _)) ht0.le) (sq_nonneg _)).trans hpm.2.2.1
    have h2 := mul_le_mul_of_nonneg_left (hFp.2.2.2.2 i hi hiA) (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) P.hw_pos.le)
    have hw1 : P.w ≤ 1 := by linarith [P.hw_lt_quarter]
    have hKhb : C_row * C_pre ^ 4 + P.C_A ^ 2 * C_row * C_pre ^ 2 ≤ K_hb := by dsimp only [K_hb]; linarith [sq_nonneg C_row]
    have h3 : 2 * P.w * ((C_row * C_pre ^ 4 + P.C_A ^ 2 * C_row * C_pre ^ 2) * T.t) ≤ 2 * K_hb * T.t :=
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hKhb ht0.le) (mul_nonneg (by norm_num) P.hw_pos.le)).trans
        (by have hKhb_nn : 0 ≤ K_hb := by dsimp only [K_hb]; positivity
            have := mul_le_mul_of_nonneg_right hw1 (show 0 ≤ 2 * (K_hb * T.t) by positivity); linarith)
    linarith
  have hsum_hb_db : ∑ idx : Fin (T.numSlots - k), (2⁻¹ : ℝ) * ∑ ξ : Bool, ∑ u, wt u *
        (let x := st.remSlots[idx.val]'(by rw [hlen]; exact idx.isLt); let ω' := stepOverride T st0 initSign A_pass k hk ω idx ξ u
         let d0 := fun j => (-(stepIdealC T st x ξ ω' 0 0)) * tilePhysH T st i x * tilePhysH T st x j
         let b0 := fun j => (-(stepIdealC T st x ξ ω' 0 0)) * tilePhysH T st j x * tilePhysH T st x j / (Real.sqrt T.t : ℂ)
         ∑ j : Torus3D H.L, (‖tilePhysH T st i j * b0 j‖ ^ 2 + ‖d0 j * b0 j‖ ^ 2)) ≤
      (2 + C_γ4 * C_pre ^ 2) * C_row * H0 * T.t ^ Freedman.deltaPar := by
    have hslot : ∀ idx : Fin (T.numSlots - k), let x := st.remSlots[idx.val]'(by rw [hlen]; exact idx.isLt)
        (2⁻¹ : ℝ) * ∑ ξ : Bool, ∑ u, wt u *
          (let ω' := stepOverride T st0 initSign A_pass k hk ω idx ξ u
           let d0 := fun j => (-(stepIdealC T st x ξ ω' 0 0)) * tilePhysH T st i x * tilePhysH T st x j
           let b0 := fun j => (-(stepIdealC T st x ξ ω' 0 0)) * tilePhysH T st j x * tilePhysH T st x j / (Real.sqrt T.t : ℂ)
           ∑ j : Torus3D H.L, (‖tilePhysH T st i j * b0 j‖ ^ 2 + ‖d0 j * b0 j‖ ^ 2)) =
        if x ∈ st.curSt.activeSet then
          (∑ j : Torus3D H.L, ‖tilePhysH T st i j‖ ^ 2 * (Eγ2 x * ‖tilePhysH T st j x‖ ^ 4 / T.t ^ 2)) +
          (∑ j : Torus3D H.L, Eγ4 x * ‖tilePhysH T st i x‖ ^ 2 * ‖tilePhysH T st x j‖ ^ 6 / T.t ^ 3) else 0 := fun idx => by
      intro x; have hx_rem : x ∈ st.remSlots := List.getElem_mem _
      by_cases hx_act : x ∈ st.curSt.activeSet
      · rw [ite_eq_left hx_act]; have hx_nt : (st.curSt.site x).kind ≠ .terminal := (Finset.mem_filter.mp hx_act).2
        have hsym : ∀ j, tilePhysH T st j x = tilePhysH T st x j := fun j => by simpa [Matrix.transpose_apply] using congrFun (congrFun han.1 x) j
        have hpt : ∀ ξ u, let ω' := stepOverride T st0 initSign A_pass k hk ω idx ξ u
            let d0 := fun j => (-(stepIdealC T st x ξ ω' 0 0)) * tilePhysH T st i x * tilePhysH T st x j
            let b0 := fun j => (-(stepIdealC T st x ξ ω' 0 0)) * tilePhysH T st j x * tilePhysH T st x j / (Real.sqrt T.t : ℂ)
            ∑ j : Torus3D H.L, (‖tilePhysH T st i j * b0 j‖ ^ 2 + ‖d0 j * b0 j‖ ^ 2) =
              ∑ j : Torus3D H.L, (‖tilePhysH T st i j‖ ^ 2 * (‖slotGamma T st x ξ (omegaNextFlip T ω' x)‖ ^ 2 * ‖tilePhysH T st j x‖ ^ 4 / T.t ^ 2) +
                ‖slotGamma T st x ξ (omegaNextFlip T ω' x)‖ ^ 4 * ‖tilePhysH T st i x‖ ^ 2 * ‖tilePhysH T st x j‖ ^ 6 / T.t ^ 3) := fun ξ u => by
          intro ω' d0 b0; refine Finset.sum_congr rfl fun j _ => ?_
          dsimp only [d0, b0]; unfold stepIdealC; simp only [hx_nt, and_self, ↓reduceIte]
          simp only [norm_mul, norm_div, norm_neg, Complex.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, div_pow, Real.sq_sqrt ht0.le, hsym j]; ring
        simp_rw [hpt]
        have havg := avg_over_aux_and_rest_of_nextFlip T st0 initSign A_pass hk ω hstop hx_rem hx_act idx
          (fun ξ f => ∑ j : Torus3D H.L, (‖tilePhysH T st i j‖ ^ 2 * (‖slotGamma T st x ξ f‖ ^ 2 * ‖tilePhysH T st j x‖ ^ 4 / T.t ^ 2) +
            ‖slotGamma T st x ξ f‖ ^ 4 * ‖tilePhysH T st i x‖ ^ 2 * ‖tilePhysH T st x j‖ ^ 6 / T.t ^ 3))
        simp only [smul_eq_mul, one_div] at havg; rw [havg]; dsimp only [Eγ2, Eγ4]
        rw [avg_sum_add_comm]; congr 1
        · refine Finset.sum_congr rfl fun j _ => ?_; simp only [one_div, Finset.mul_sum, Finset.sum_mul, Finset.sum_div]
          exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
        · refine Finset.sum_congr rfl fun j _ => ?_; simp only [one_div, Finset.mul_sum, Finset.sum_mul, Finset.sum_div]
          exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
      · rw [ite_eq_right hx_act]; have ht : (st.curSt.site x).kind = .terminal := by by_contra h; exact hx_act (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
        simp [stepIdealC, ht]
    simp_rw [hslot]
    rw [sum_remSlots_idx_eq st.remSlots hnd hlen (fun x => if x ∈ st.curSt.activeSet then
      (∑ j : Torus3D H.L, ‖tilePhysH T st i j‖ ^ 2 * (Eγ2 x * ‖tilePhysH T st j x‖ ^ 4 / T.t ^ 2)) +
      (∑ j : Torus3D H.L, Eγ4 x * ‖tilePhysH T st i x‖ ^ 2 * ‖tilePhysH T st x j‖ ^ 6 / T.t ^ 3) else 0),
      ← Finset.sum_filter, show st.remSlots.toFinset.filter (fun x => x ∈ st.curSt.activeSet) = R by ext x; simp [R],
      Finset.sum_add_distrib, Finset.sum_comm]
    have hrew : (∑ j : Torus3D H.L, ∑ x ∈ R, ‖tilePhysH T st i j‖ ^ 2 * (Eγ2 x * ‖tilePhysH T st j x‖ ^ 4 / T.t ^ 2)) +
        ∑ x ∈ R, ∑ j : Torus3D H.L, Eγ4 x * ‖tilePhysH T st i x‖ ^ 2 * ‖tilePhysH T st x j‖ ^ 6 / T.t ^ 3 =
        (∑ j : Torus3D H.L, ‖tilePhysH T st i j‖ ^ 2 * ∑ x ∈ R, Eγ2 x * ‖tilePhysH T st j x‖ ^ 4 / T.t ^ 2) +
        ∑ x ∈ R, ∑ j : Torus3D H.L, Eγ4 x * ‖tilePhysH T st i x‖ ^ 2 * ‖tilePhysH T st x j‖ ^ 6 / T.t ^ 3 := by
      congr 1; exact Finset.sum_congr rfl fun j _ => (Finset.mul_sum _ _ _).symm
    rw [hrew]
    calc _ ≤ (2 * P.w + C_γ4 * C_pre ^ 2) * C_row * (H0 * T.Hscale) / T.t := hpm.2.2.2.1
      _ = (2 * P.w + C_γ4 * C_pre ^ 2) * C_row * (H0 * T.Hscale / T.t) := by ring
      _ = (2 * P.w + C_γ4 * C_pre ^ 2) * C_row * (H0 * T.t ^ Freedman.deltaPar) := by rw [hHrat]
      _ ≤ (2 + C_γ4 * C_pre ^ 2) * C_row * (H0 * T.t ^ Freedman.deltaPar) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith [P.hw_lt_quarter]) (by positivity)) (by positivity)
      _ = _ := by ring
  exact ⟨hsum_d0U2, hsum_hb_db⟩

/-- Factored LHS identity for `step_S_ideal_drift_le`: splits ideal `S_i` drift into `2*(drift_dU + drift_hb + drift_db) + var_Z`. -/
private lemma step_S_ideal_lhs_eq {A_pass C_pre : ℝ} {T : TileConfig P H s l}
    (st0 : GlobalStageState H.L) (initSign : Torus3D H.L → Bool)
    {k : ℕ} (hk : k < T.numSlots) {i : Torus3D H.L} (ω : TileOmega P H T)
    (hstop : (runTilePrefix T st0 initSign A_pass k ω).stopped = false)
    (hpre : TilePrestateCond P H T A_pass C_pre (runTilePrefix T st0 initSign A_pass k ω)) :
    let st := runTilePrefix T st0 initSign A_pass k ω
    let hlen := (runTilePrefix_remSlots_invariants T st0 initSign A_pass k ω).1 hstop hk.le
    let Srest := stepRestCoords T st0 initSign A_pass k hk ω
    let wt := fun u : (c : {c // c ∈ Srest}) → TileVal H.L T.numSlots T.U_phys (H.m - s) c.1 => ∏ c, (tileP T).margin c.1 (u c)
    let R : Finset (Torus3D H.L) := st.remSlots.toFinset ∩ st.curSt.activeSet
    let Eγ : Torus3D H.L → ℂ := fun x => (1 / 2 : ℝ) • ∑ ξ : Bool, ∑ f : Bool, Replay.flipStepWeight P.q s f • slotGamma T st x ξ f
    let drift_dU := ∑ j ∈ Finset.univ.erase i, (star (tilePhysH T st i j * tileDiagU T st j) * (TrialConc.sumPrincipalRowMean (tilePhysH T st) Eγ T.t R i j * tileDiagU T st j)).re
    let drift_hb := ∑ j ∈ Finset.univ.erase i, (star (tilePhysH T st i j * tileDiagU T st j) * (tilePhysH T st i j * TrialConc.sumPrincipalDiagMean (tilePhysH T st) Eγ T.t R j)).re
    let drift_db := ∑ idx : Fin (T.numSlots - k), (2⁻¹ : ℝ) * ∑ ξ : Bool, ∑ u, wt u *
      (let x := st.remSlots[idx.val]'(by rw [hlen]; exact idx.isLt); let ω' := stepOverride T st0 initSign A_pass k hk ω idx ξ u
       let d0 := fun j => (-(stepIdealC T st x ξ ω' 0 0)) * tilePhysH T st i x * tilePhysH T st x j
       let b0 := fun j => (-(stepIdealC T st x ξ ω' 0 0)) * tilePhysH T st j x * tilePhysH T st x j / (Real.sqrt T.t : ℂ)
       ∑ j ∈ Finset.univ.erase i, (star (tilePhysH T st i j * tileDiagU T st j) * (d0 j * b0 j)).re)
    let var_Z := ∑ idx : Fin (T.numSlots - k), (2⁻¹ : ℝ) * ∑ ξ : Bool, ∑ u, wt u *
      (let x := st.remSlots[idx.val]'(by rw [hlen]; exact idx.isLt); let ω' := stepOverride T st0 initSign A_pass k hk ω idx ξ u
       let d0 := fun j => (-(stepIdealC T st x ξ ω' 0 0)) * tilePhysH T st i x * tilePhysH T st x j
       let b0 := fun j => (-(stepIdealC T st x ξ ω' 0 0)) * tilePhysH T st j x * tilePhysH T st x j / (Real.sqrt T.t : ℂ)
       ∑ j ∈ Finset.univ.erase i, ‖TrialConc.defectVecInc (fun j => tilePhysH T st i j) d0 (tileDiagU T st) b0 j‖ ^ 2)
    (∑ idx : Fin (T.numSlots - k), (2⁻¹ : ℝ) * ∑ ξ : Bool, ∑ u, wt u *
      (let x := st.remSlots[idx.val]'(by rw [hlen]; exact idx.isLt); let ω' := stepOverride T st0 initSign A_pass k hk ω idx ξ u
       let d0 := fun j => (-(stepIdealC T st x ξ ω' 0 0)) * tilePhysH T st i x * tilePhysH T st x j
       let b0 := fun j => (-(stepIdealC T st x ξ ω' 0 0)) * tilePhysH T st j x * tilePhysH T st x j / (Real.sqrt T.t : ℂ)
       let Z0 := TrialConc.defectVecInc (fun j => tilePhysH T st i j) d0 (tileDiagU T st) b0
       2 * (∑ j ∈ Finset.univ.erase i, (star (tilePhysH T st i j * tileDiagU T st j) * Z0 j).re) + ∑ j ∈ Finset.univ.erase i, ‖Z0 j‖ ^ 2)) =
      2 * (drift_dU + drift_hb + drift_db) + var_Z := by
  intro st hlen Srest wt R Eγ drift_dU drift_hb drift_db var_Z
  have ht0 := T.t_pos
  have hnd : st.remSlots.Nodup := (runTilePrefix_remSlots_invariants T st0 initSign A_pass k ω).2
  have han := tilePrestate_physH_analytic_bounds hpre
  -- Match LHS to `2 * (drift_dU + drift_hb + drift_db) + var_Z`
  have hlhs_eq : (∑ idx : Fin (T.numSlots - k), (2⁻¹ : ℝ) * ∑ ξ : Bool, ∑ u, wt u *
      (let x := st.remSlots[idx.val]'(by rw [hlen]; exact idx.isLt); let ω' := stepOverride T st0 initSign A_pass k hk ω idx ξ u
       let d0 := fun j => (-(stepIdealC T st x ξ ω' 0 0)) * tilePhysH T st i x * tilePhysH T st x j
       let b0 := fun j => (-(stepIdealC T st x ξ ω' 0 0)) * tilePhysH T st j x * tilePhysH T st x j / (Real.sqrt T.t : ℂ)
       let Z0 := TrialConc.defectVecInc (fun j => tilePhysH T st i j) d0 (tileDiagU T st) b0
       2 * (∑ j ∈ Finset.univ.erase i, (star (tilePhysH T st i j * tileDiagU T st j) * Z0 j).re) + ∑ j ∈ Finset.univ.erase i, ‖Z0 j‖ ^ 2)) =
      2 * (drift_dU + drift_hb + drift_db) + var_Z := by
    have hmean_dU : ∑ idx : Fin (T.numSlots - k), (2⁻¹ : ℝ) * ∑ ξ : Bool, ∑ u, wt u *
        (let x := st.remSlots[idx.val]'(by rw [hlen]; exact idx.isLt); let ω' := stepOverride T st0 initSign A_pass k hk ω idx ξ u
         let d0 := fun j => (-(stepIdealC T st x ξ ω' 0 0)) * tilePhysH T st i x * tilePhysH T st x j
         ∑ j ∈ Finset.univ.erase i, (star (tilePhysH T st i j * tileDiagU T st j) * (d0 j * tileDiagU T st j)).re) = drift_dU := by
      have hslot : ∀ idx : Fin (T.numSlots - k), let x := st.remSlots[idx.val]'(by rw [hlen]; exact idx.isLt)
          (2⁻¹ : ℝ) * ∑ ξ : Bool, ∑ u, wt u * ∑ j ∈ Finset.univ.erase i,
            (star (tilePhysH T st i j * tileDiagU T st j) * ((-(stepIdealC T st x ξ (stepOverride T st0 initSign A_pass k hk ω idx ξ u) 0 0)) * tilePhysH T st i x * tilePhysH T st x j * tileDiagU T st j)).re =
          if x ∈ st.curSt.activeSet then ∑ j ∈ Finset.univ.erase i, (star (tilePhysH T st i j * tileDiagU T st j) * (TrialConc.principalRowInc (tilePhysH T st) Eγ T.t x i j * tileDiagU T st j)).re else 0 := fun idx => by
        intro x; have hx_rem : x ∈ st.remSlots := List.getElem_mem _
        by_cases hx_act : x ∈ st.curSt.activeSet
        · rw [ite_eq_left hx_act]; have hx_nt : (st.curSt.site x).kind ≠ .terminal := (Finset.mem_filter.mp hx_act).2
          have hpt : ∀ ξ u, ∑ j ∈ Finset.univ.erase i, (star (tilePhysH T st i j * tileDiagU T st j) * ((-(stepIdealC T st x ξ (stepOverride T st0 initSign A_pass k hk ω idx ξ u) 0 0)) * tilePhysH T st i x * tilePhysH T st x j * tileDiagU T st j)).re =
              ∑ j ∈ Finset.univ.erase i, (star (tilePhysH T st i j * tileDiagU T st j) * ((-(slotGamma T st x ξ (omegaNextFlip T (stepOverride T st0 initSign A_pass k hk ω idx ξ u) x) / (Real.sqrt T.t : ℂ))) * tilePhysH T st i x * tilePhysH T st x j * tileDiagU T st j)).re :=
            fun _ _ => Finset.sum_congr rfl fun _ _ => by unfold stepIdealC; simp only [hx_nt, and_self, ↓reduceIte]
          simp_rw [hpt]
          have havg := avg_over_aux_and_rest_of_nextFlip T st0 initSign A_pass hk ω hstop hx_rem hx_act idx
            (fun ξ f => ∑ j ∈ Finset.univ.erase i, (star (tilePhysH T st i j * tileDiagU T st j) * ((-(slotGamma T st x ξ f / (Real.sqrt T.t : ℂ))) * tilePhysH T st i x * tilePhysH T st x j * tileDiagU T st j)).re)
          simp only [smul_eq_mul, one_div] at havg; rw [havg]
          have hlin : ∀ j, (2⁻¹ : ℝ) * ∑ ξ : Bool, ∑ f : Bool, Replay.flipStepWeight P.q s f *
              (star (tilePhysH T st i j * tileDiagU T st j) * ((-(slotGamma T st x ξ f / (Real.sqrt T.t : ℂ))) * tilePhysH T st i x * tilePhysH T st x j * tileDiagU T st j)).re =
              (star (tilePhysH T st i j * tileDiagU T st j) * (TrialConc.principalRowInc (tilePhysH T st) Eγ T.t x i j * tileDiagU T st j)).re := fun j => by
            have hre : ∀ r : ℝ, ∀ c : ℂ, r * c.re = ((r : ℂ) * c).re := fun r c => by simp
            simp_rw [hre, ← Complex.re_sum, hre]; congr 1; unfold TrialConc.principalRowInc
            have hneg : -(Eγ x) = ((2⁻¹ : ℝ) : ℂ) * ∑ ξ : Bool, ∑ f : Bool, -(((Replay.flipStepWeight P.q s f : ℝ) : ℂ) * slotGamma T st x ξ f) := by
              dsimp only [Eγ]; simp only [one_div, Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_ofNat]
              rw [← mul_neg, ← Finset.sum_neg_distrib]; congr 1; exact Finset.sum_congr rfl fun _ _ => by rw [Finset.sum_neg_distrib]
            rw [hneg]; simp only [Finset.mul_sum, Finset.sum_mul, Finset.sum_div]
            exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
          simp_rw [← hlin, Finset.mul_sum]; conv_lhs => arg 2; ext ξ; rw [Finset.sum_comm]
          rw [Finset.sum_comm]
        · rw [ite_eq_right hx_act]; have ht : (st.curSt.site x).kind = .terminal := by by_contra h; exact hx_act (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
          simp [stepIdealC, ht]
      simp_rw [hslot]
      rw [sum_remSlots_idx_eq st.remSlots hnd hlen (fun x => if x ∈ st.curSt.activeSet then
        ∑ j ∈ Finset.univ.erase i, (star (tilePhysH T st i j * tileDiagU T st j) * (TrialConc.principalRowInc (tilePhysH T st) Eγ T.t x i j * tileDiagU T st j)).re else 0),
        ← Finset.sum_filter, show st.remSlots.toFinset.filter (fun x => x ∈ st.curSt.activeSet) = R by ext x; simp [R], Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ => by unfold TrialConc.sumPrincipalRowMean; rw [Finset.sum_mul, Finset.mul_sum, Complex.re_sum]
    have hmean_hb : ∑ idx : Fin (T.numSlots - k), (2⁻¹ : ℝ) * ∑ ξ : Bool, ∑ u, wt u *
        (let x := st.remSlots[idx.val]'(by rw [hlen]; exact idx.isLt); let ω' := stepOverride T st0 initSign A_pass k hk ω idx ξ u
         let b0 := fun j => (-(stepIdealC T st x ξ ω' 0 0)) * tilePhysH T st j x * tilePhysH T st x j / (Real.sqrt T.t : ℂ)
         ∑ j ∈ Finset.univ.erase i, (star (tilePhysH T st i j * tileDiagU T st j) * (tilePhysH T st i j * b0 j)).re) = drift_hb := by
      have hslot : ∀ idx : Fin (T.numSlots - k), let x := st.remSlots[idx.val]'(by rw [hlen]; exact idx.isLt)
          (2⁻¹ : ℝ) * ∑ ξ : Bool, ∑ u, wt u * ∑ j ∈ Finset.univ.erase i,
            (star (tilePhysH T st i j * tileDiagU T st j) * (tilePhysH T st i j * ((-(stepIdealC T st x ξ (stepOverride T st0 initSign A_pass k hk ω idx ξ u) 0 0)) * tilePhysH T st j x * tilePhysH T st x j / (Real.sqrt T.t : ℂ)))).re =
          if x ∈ st.curSt.activeSet then ∑ j ∈ Finset.univ.erase i, (star (tilePhysH T st i j * tileDiagU T st j) * (tilePhysH T st i j * (-(Eγ x) * (tilePhysH T st j x) ^ 2 / (T.t : ℂ)))).re else 0 := fun idx => by
        intro x; have hx_rem : x ∈ st.remSlots := List.getElem_mem _
        by_cases hx_act : x ∈ st.curSt.activeSet
        · rw [ite_eq_left hx_act]; have hx_nt : (st.curSt.site x).kind ≠ .terminal := (Finset.mem_filter.mp hx_act).2
          have hsym : ∀ j, tilePhysH T st x j = tilePhysH T st j x := fun j => by simpa [Matrix.transpose_apply] using congrFun (congrFun han.1 j) x
          have hpt : ∀ ξ u, ∑ j ∈ Finset.univ.erase i, (star (tilePhysH T st i j * tileDiagU T st j) * (tilePhysH T st i j * ((-(stepIdealC T st x ξ (stepOverride T st0 initSign A_pass k hk ω idx ξ u) 0 0)) * tilePhysH T st j x * tilePhysH T st x j / (Real.sqrt T.t : ℂ)))).re =
              ∑ j ∈ Finset.univ.erase i, (star (tilePhysH T st i j * tileDiagU T st j) * (tilePhysH T st i j * ((-(slotGamma T st x ξ (omegaNextFlip T (stepOverride T st0 initSign A_pass k hk ω idx ξ u) x))) * tilePhysH T st j x ^ 2 / (T.t : ℂ)))).re :=
            fun _ _ => Finset.sum_congr rfl fun j _ => by
              unfold stepIdealC; simp only [hx_nt, and_self, ↓reduceIte]; rw [hsym j]
              have hsq : ((Real.sqrt T.t : ℝ) : ℂ) * ((Real.sqrt T.t : ℝ) : ℂ) = (T.t : ℂ) := by rw [← Complex.ofReal_mul, Real.mul_self_sqrt ht0.le]
              have hne : ((Real.sqrt T.t : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr ht0).ne'
              congr 3; rw [← hsq]; field_simp [hne]
          simp_rw [hpt]
          have havg := avg_over_aux_and_rest_of_nextFlip T st0 initSign A_pass hk ω hstop hx_rem hx_act idx
            (fun ξ f => ∑ j ∈ Finset.univ.erase i, (star (tilePhysH T st i j * tileDiagU T st j) * (tilePhysH T st i j * ((-(slotGamma T st x ξ f)) * tilePhysH T st j x ^ 2 / (T.t : ℂ)))).re)
          simp only [smul_eq_mul, one_div] at havg; rw [havg]
          have hlin : ∀ j, (2⁻¹ : ℝ) * ∑ ξ : Bool, ∑ f : Bool, Replay.flipStepWeight P.q s f *
              (star (tilePhysH T st i j * tileDiagU T st j) * (tilePhysH T st i j * ((-(slotGamma T st x ξ f)) * tilePhysH T st j x ^ 2 / (T.t : ℂ)))).re =
              (star (tilePhysH T st i j * tileDiagU T st j) * (tilePhysH T st i j * (-(Eγ x) * tilePhysH T st j x ^ 2 / (T.t : ℂ)))).re := fun j => by
            have hre : ∀ r : ℝ, ∀ c : ℂ, r * c.re = ((r : ℂ) * c).re := fun r c => by simp
            simp_rw [hre, ← Complex.re_sum, hre]; congr 1
            have hneg : -(Eγ x) = ((2⁻¹ : ℝ) : ℂ) * ∑ ξ : Bool, ∑ f : Bool, -(((Replay.flipStepWeight P.q s f : ℝ) : ℂ) * slotGamma T st x ξ f) := by
              dsimp only [Eγ]; simp only [one_div, Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_ofNat]
              rw [← mul_neg, ← Finset.sum_neg_distrib]; congr 1; exact Finset.sum_congr rfl fun _ _ => by rw [Finset.sum_neg_distrib]
            rw [hneg]; simp only [Finset.mul_sum, Finset.sum_mul, Finset.sum_div]
            exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
          simp_rw [← hlin, Finset.mul_sum]; conv_lhs => arg 2; ext ξ; rw [Finset.sum_comm]
          rw [Finset.sum_comm]
        · rw [ite_eq_right hx_act]; have ht : (st.curSt.site x).kind = .terminal := by by_contra h; exact hx_act (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
          simp [stepIdealC, ht]
      simp_rw [hslot]
      rw [sum_remSlots_idx_eq st.remSlots hnd hlen (fun x => if x ∈ st.curSt.activeSet then
        ∑ j ∈ Finset.univ.erase i, (star (tilePhysH T st i j * tileDiagU T st j) * (tilePhysH T st i j * (-(Eγ x) * tilePhysH T st j x ^ 2 / (T.t : ℂ)))).re else 0),
        ← Finset.sum_filter, show st.remSlots.toFinset.filter (fun x => x ∈ st.curSt.activeSet) = R by ext x; simp [R], Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ => by unfold TrialConc.sumPrincipalDiagMean TrialConc.principalDiagInc; rw [Finset.mul_sum, Finset.mul_sum, Complex.re_sum]
    have hsplit : (∑ idx : Fin (T.numSlots - k), (2⁻¹ : ℝ) * ∑ ξ : Bool, ∑ u, wt u *
        (let x := st.remSlots[idx.val]'(by rw [hlen]; exact idx.isLt); let ω' := stepOverride T st0 initSign A_pass k hk ω idx ξ u
         let d0 := fun j => (-(stepIdealC T st x ξ ω' 0 0)) * tilePhysH T st i x * tilePhysH T st x j
         let b0 := fun j => (-(stepIdealC T st x ξ ω' 0 0)) * tilePhysH T st j x * tilePhysH T st x j / (Real.sqrt T.t : ℂ)
         let Z0 := TrialConc.defectVecInc (fun j => tilePhysH T st i j) d0 (tileDiagU T st) b0
         2 * (∑ j ∈ Finset.univ.erase i, (star (tilePhysH T st i j * tileDiagU T st j) * Z0 j).re) + ∑ j ∈ Finset.univ.erase i, ‖Z0 j‖ ^ 2)) =
        2 * (∑ idx : Fin (T.numSlots - k), (2⁻¹ : ℝ) * ∑ ξ : Bool, ∑ u, wt u *
          (let x := st.remSlots[idx.val]'(by rw [hlen]; exact idx.isLt); let ω' := stepOverride T st0 initSign A_pass k hk ω idx ξ u
           let d0 := fun j => (-(stepIdealC T st x ξ ω' 0 0)) * tilePhysH T st i x * tilePhysH T st x j
           ∑ j ∈ Finset.univ.erase i, (star (tilePhysH T st i j * tileDiagU T st j) * (d0 j * tileDiagU T st j)).re)) +
        2 * (∑ idx : Fin (T.numSlots - k), (2⁻¹ : ℝ) * ∑ ξ : Bool, ∑ u, wt u *
          (let x := st.remSlots[idx.val]'(by rw [hlen]; exact idx.isLt); let ω' := stepOverride T st0 initSign A_pass k hk ω idx ξ u
           let b0 := fun j => (-(stepIdealC T st x ξ ω' 0 0)) * tilePhysH T st j x * tilePhysH T st x j / (Real.sqrt T.t : ℂ)
           ∑ j ∈ Finset.univ.erase i, (star (tilePhysH T st i j * tileDiagU T st j) * (tilePhysH T st i j * b0 j)).re)) +
        2 * drift_db + var_Z := by
      have hlin4 : ∀ F1 F2 F3 F4 : Fin (T.numSlots - k) → Bool → ((c : {c // c ∈ Srest}) → TileVal H.L T.numSlots T.U_phys (H.m - s) c.1) → ℝ,
          ∑ idx, (2⁻¹ : ℝ) * ∑ ξ, ∑ u, wt u * (2 * (F1 idx ξ u + F2 idx ξ u + F3 idx ξ u) + F4 idx ξ u) =
          2 * (∑ idx, (2⁻¹ : ℝ) * ∑ ξ, ∑ u, wt u * F1 idx ξ u) +
          2 * (∑ idx, (2⁻¹ : ℝ) * ∑ ξ, ∑ u, wt u * F2 idx ξ u) +
          2 * (∑ idx, (2⁻¹ : ℝ) * ∑ ξ, ∑ u, wt u * F3 idx ξ u) +
          (∑ idx, (2⁻¹ : ℝ) * ∑ ξ, ∑ u, wt u * F4 idx ξ u) := fun F1 F2 F3 F4 => by
        simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
      dsimp only [drift_db, var_Z]; rw [← hlin4]
      refine Finset.sum_congr rfl fun idx _ => congrArg _ (Finset.sum_congr rfl fun ξ _ => Finset.sum_congr rfl fun u _ => congrArg _ ?_)
      have hlin_pt : ∑ j ∈ Finset.univ.erase i, (star (tilePhysH T st i j * tileDiagU T st j) *
            TrialConc.defectVecInc (fun j => tilePhysH T st i j)
              (fun j => (-(stepIdealC T st (st.remSlots[idx.val]'(by rw [hlen]; exact idx.isLt)) ξ (stepOverride T st0 initSign A_pass k hk ω idx ξ u) 0 0)) * tilePhysH T st i (st.remSlots[idx.val]'(by rw [hlen]; exact idx.isLt)) * tilePhysH T st (st.remSlots[idx.val]'(by rw [hlen]; exact idx.isLt)) j)
              (tileDiagU T st)
              (fun j => (-(stepIdealC T st (st.remSlots[idx.val]'(by rw [hlen]; exact idx.isLt)) ξ (stepOverride T st0 initSign A_pass k hk ω idx ξ u) 0 0)) * tilePhysH T st j (st.remSlots[idx.val]'(by rw [hlen]; exact idx.isLt)) * tilePhysH T st (st.remSlots[idx.val]'(by rw [hlen]; exact idx.isLt)) j / (Real.sqrt T.t : ℂ)) j).re =
          (∑ j ∈ Finset.univ.erase i, (star (tilePhysH T st i j * tileDiagU T st j) *
            (((-(stepIdealC T st (st.remSlots[idx.val]'(by rw [hlen]; exact idx.isLt)) ξ (stepOverride T st0 initSign A_pass k hk ω idx ξ u) 0 0)) * tilePhysH T st i (st.remSlots[idx.val]'(by rw [hlen]; exact idx.isLt)) * tilePhysH T st (st.remSlots[idx.val]'(by rw [hlen]; exact idx.isLt)) j) * tileDiagU T st j)).re) +
          (∑ j ∈ Finset.univ.erase i, (star (tilePhysH T st i j * tileDiagU T st j) *
            (tilePhysH T st i j * ((-(stepIdealC T st (st.remSlots[idx.val]'(by rw [hlen]; exact idx.isLt)) ξ (stepOverride T st0 initSign A_pass k hk ω idx ξ u) 0 0)) * tilePhysH T st j (st.remSlots[idx.val]'(by rw [hlen]; exact idx.isLt)) * tilePhysH T st (st.remSlots[idx.val]'(by rw [hlen]; exact idx.isLt)) j / (Real.sqrt T.t : ℂ)))).re) +
          (∑ j ∈ Finset.univ.erase i, (star (tilePhysH T st i j * tileDiagU T st j) *
            (((-(stepIdealC T st (st.remSlots[idx.val]'(by rw [hlen]; exact idx.isLt)) ξ (stepOverride T st0 initSign A_pass k hk ω idx ξ u) 0 0)) * tilePhysH T st i (st.remSlots[idx.val]'(by rw [hlen]; exact idx.isLt)) * tilePhysH T st (st.remSlots[idx.val]'(by rw [hlen]; exact idx.isLt)) j) *
             ((-(stepIdealC T st (st.remSlots[idx.val]'(by rw [hlen]; exact idx.isLt)) ξ (stepOverride T st0 initSign A_pass k hk ω idx ξ u) 0 0)) * tilePhysH T st j (st.remSlots[idx.val]'(by rw [hlen]; exact idx.isLt)) * tilePhysH T st (st.remSlots[idx.val]'(by rw [hlen]; exact idx.isLt)) j / (Real.sqrt T.t : ℂ)))).re) := by
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ => by unfold TrialConc.defectVecInc; rw [mul_add, mul_add, Complex.add_re, Complex.add_re]
      rw [hlin_pt]
    rw [hsplit, hmean_dU, hmean_hb]; ring
  exact hlhs_eq

/-- Ideal single-slot drift & `Z0` second-moment bounds for `S_i` via `TrialConc.weightedDefect_drift_le`. -/
private lemma step_S_ideal_drift_le {A_pass C_pre : ℝ} {T : TileConfig P H s l}
    (st0 : GlobalStageState H.L) (initSign : Torus3D H.L → Bool)
    {k : ℕ} (hk : k < T.numSlots) {i : Torus3D H.L} (hi : i ∈ T.Q_test) (ω : TileOmega P H T)
    (hstop : (runTilePrefix T st0 initSign A_pass k ω).stopped = false)
    (hpre : TilePrestateCond P H T A_pass C_pre (runTilePrefix T st0 initSign A_pass k ω))
    (hfar : ∀ a ∈ (runTilePrefix T st0 initSign A_pass k ω).curSt.activeSet,
      ∑ x ∈ (runTilePrefix T st0 initSign A_pass k ω).curSt.activeSet.filter
        (fun x => T.t ^ (-3 : ℝ) < (ResetGeom.torusLinfDist H.L a x : ℝ)),
        (torusSpatialWeight H.L a x) ^ 2 * ‖tilePhysH T (runTilePrefix T st0 initSign A_pass k ω) a x‖ ^ 2 ≤ P.C_A ^ 2 * T.t ^ 4)
    (hS_init : ∀ a ∈ T.Q_test, a ∈ (initTileExecState T st0 initSign).curSt.activeSet →
      TrialUpdates.weightedDefectS (tilePhysH T (initTileExecState T st0 initSign))
        (tileDiagU T (initTileExecState T st0 initSign)) a ≤ C_pre * T.M0)
    (hsm : TileStepSmallParams P H T C_pre)
    (hMl_le1 : 4 * (C_pre + 1) * T.t ^ (Freedman.deltaPar / 2) ≤ 1)
    (hiA : i ∈ (runTilePrefix T st0 initSign A_pass k ω).curSt.activeSet) :
    let st := runTilePrefix T st0 initSign A_pass k ω
    let hlen := (runTilePrefix_remSlots_invariants T st0 initSign A_pass k ω).1 hstop hk.le
    let Srest := stepRestCoords T st0 initSign A_pass k hk ω
    let wt := fun u : (c : {c // c ∈ Srest}) → TileVal H.L T.numSlots T.U_phys (H.m - s) c.1 => ∏ c, (tileP T).margin c.1 (u c)
    let M_l := runningMaxS T st0 initSign A_pass C_pre k ω
    let C_col := physColConst C_pre P.c_r P.C_r P.c_A P.C_A
    let C_op := physOpConst C_pre P.c_r P.C_r P.C_A
    let C_row := C_col ^ 2 + C_pre ^ 2
    let C_γ1 := slotGammaMeanConst C_pre P.C_r P.c_A
    let C_γ4 := slotGammaFourthConst P.C_r P.c_A
    let H0 := C_pre + C_pre ^ 4
    let C₁ := C_pre * Real.sqrt 2 * C_op * C_γ1
    let C₂ := Real.sqrt 2 * C_col * C_γ1
    let C₃ := C_row
    let C₅ := 6 * C_row
    let C₄ := max (Real.sqrt (2 * C_row * H0)) (3 * (2 + C_γ4 * C_pre ^ 2) * C_row * H0 + 1)
    let K_hb := C_row * (C_pre ^ 4 + C_row) + P.C_A ^ 2 * C_row * C_pre ^ 2
    let C_td := 1 + Real.sqrt (C_pre ^ 4 + C_col ^ 2) + Real.sqrt K_hb + 6 * K_hb
    (∑ idx : Fin (T.numSlots - k), (2⁻¹ : ℝ) * ∑ ξ : Bool, ∑ u, wt u *
      (let x := st.remSlots[idx.val]'(by rw [hlen]; exact idx.isLt); let ω' := stepOverride T st0 initSign A_pass k hk ω idx ξ u
       let d0 := fun j => (-(stepIdealC T st x ξ ω' 0 0)) * tilePhysH T st i x * tilePhysH T st x j
       let b0 := fun j => (-(stepIdealC T st x ξ ω' 0 0)) * tilePhysH T st j x * tilePhysH T st x j / (Real.sqrt T.t : ℂ)
       let Z0 := TrialConc.defectVecInc (fun j => tilePhysH T st i j) d0 (tileDiagU T st) b0
       2 * (∑ j ∈ Finset.univ.erase i, (star (tilePhysH T st i j * tileDiagU T st j) * Z0 j).re) + ∑ j ∈ Finset.univ.erase i, ‖Z0 j‖ ^ 2) ≤
      scalarCwS C_pre P.c_r P.C_r P.c_A P.C_A * P.w * M_l + (C₁ * 3 + C₂ * (C₃ + 2) + C₄ * 3) * C_td * T.t ^ Freedman.deltaPar) ∧
    (∑ idx : Fin (T.numSlots - k), (2⁻¹ : ℝ) * ∑ ξ : Bool, ∑ u, wt u *
      (let x := st.remSlots[idx.val]'(by rw [hlen]; exact idx.isLt); let ω' := stepOverride T st0 initSign A_pass k hk ω idx ξ u
       let d0 := fun j => (-(stepIdealC T st x ξ ω' 0 0)) * tilePhysH T st i x * tilePhysH T st x j
       let b0 := fun j => (-(stepIdealC T st x ξ ω' 0 0)) * tilePhysH T st j x * tilePhysH T st x j / (Real.sqrt T.t : ℂ)
       let Z0 := TrialConc.defectVecInc (fun j => tilePhysH T st i j) d0 (tileDiagU T st) b0
       ∑ j ∈ Finset.univ.erase i, ‖Z0 j‖ ^ 2) ≤
      C₅ * P.w * M_l + C₄ * C_td * T.t ^ Freedman.deltaPar) := by
  intro st hlen Srest wt M_l C_col C_op C_row C_γ1 C_γ4 H0 C₁ C₂ C₃ C₅ C₄ K_hb C_td
  have ht0 := T.t_pos; have ht1 := T.t_le_one; have hcr := P.hcr_pos; have hcA := P.hcA_pos
  have hCr : 0 < P.C_r := lt_of_lt_of_le hcr P.hcr_le; have hCA : 0 < P.C_A := lt_of_lt_of_le hcA P.hcA_le
  have hC0 : 0 < C_pre := lt_of_lt_of_le zero_lt_one hpre.hC_ge1
  have hFp := tilePrestate_Fplus_S_le st0 initSign ω hstop hpre hfar hS_init hMl_le1
  have hCcol_pos := physColConst_pos hpre.hC_ge1 hcr P.hcr_le hcA P.hcA_le
  have hCop_pos := physOpConst_pos hpre.hC_ge1 hcr P.hcr_le hCA
  have hg1_nn : 0 ≤ C_γ1 := le_trans (by norm_num) (le_max_left _ _)
  have hg4_nn : 0 ≤ C_γ4 := le_trans (by norm_num) (le_max_left _ _)
  have hC4_ge1 : 1 ≤ C₄ := by
    dsimp only [C₄]; refine le_trans ?_ (le_max_right _ _)
    have hCrow_nn : 0 ≤ C_row := by dsimp only [C_row]; positivity
    have hH0_nn : 0 ≤ H0 := by dsimp only [H0]; positivity
    linarith [show 0 ≤ 3 * (2 + C_γ4 * C_pre ^ 2) * C_row * H0 by positivity]
  set R : Finset (Torus3D H.L) := st.remSlots.toFinset ∩ st.curSt.activeSet
  set S_i := TrialUpdates.weightedDefectS (tilePhysH T st) (tileDiagU T st) i
  have hSi_nn : 0 ≤ S_i := by rw [show S_i = ∑ j ∈ Finset.univ.erase i, ‖tilePhysH T st i j * tileDiagU T st j‖ ^ 2 from weightedDefectS_eq_erase ..]; exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hSi_Ml : S_i ≤ M_l := hFp.2.2.2.1 i hi hiA
  let Eγ : Torus3D H.L → ℂ := fun x => (1 / 2 : ℝ) • ∑ ξ : Bool, ∑ f : Bool, Replay.flipStepWeight P.q s f • slotGamma T st x ξ f
  have ht_d_le : T.t ≤ T.t ^ Freedman.deltaPar := by
    conv_lhs => rw [← Real.rpow_one T.t]
    exact Real.rpow_le_rpow_of_exponent_ge ht0 ht1 (by unfold Freedman.deltaPar; norm_num)
  set t_d : ℝ := C_td * T.t ^ Freedman.deltaPar
  have htd_nn : 0 ≤ t_d := by positivity
  have ht_le_td : T.t ≤ t_d := ht_d_le.trans (le_mul_of_one_le_left (Real.rpow_nonneg ht0.le _) (by dsimp only [C_td]; linarith [Real.sqrt_nonneg (C_pre ^ 4 + C_col ^ 2), Real.sqrt_nonneg K_hb, show 0 ≤ 6 * K_hb by positivity]))
  have htd_ge_t : T.t ^ Freedman.deltaPar ≤ t_d := le_mul_of_one_le_left (Real.rpow_nonneg ht0.le _) (by dsimp only [C_td]; linarith [Real.sqrt_nonneg (C_pre ^ 4 + C_col ^ 2), Real.sqrt_nonneg K_hb, show 0 ≤ 6 * K_hb by positivity])
  let drift_dU := ∑ j ∈ Finset.univ.erase i, (star (tilePhysH T st i j * tileDiagU T st j) * (TrialConc.sumPrincipalRowMean (tilePhysH T st) Eγ T.t R i j * tileDiagU T st j)).re
  let drift_hb := ∑ j ∈ Finset.univ.erase i, (star (tilePhysH T st i j * tileDiagU T st j) * (tilePhysH T st i j * TrialConc.sumPrincipalDiagMean (tilePhysH T st) Eγ T.t R j)).re
  let drift_db := ∑ idx : Fin (T.numSlots - k), (2⁻¹ : ℝ) * ∑ ξ : Bool, ∑ u, wt u *
    (let x := st.remSlots[idx.val]'(by rw [hlen]; exact idx.isLt); let ω' := stepOverride T st0 initSign A_pass k hk ω idx ξ u
     let d0 := fun j => (-(stepIdealC T st x ξ ω' 0 0)) * tilePhysH T st i x * tilePhysH T st x j
     let b0 := fun j => (-(stepIdealC T st x ξ ω' 0 0)) * tilePhysH T st j x * tilePhysH T st x j / (Real.sqrt T.t : ℂ)
     ∑ j ∈ Finset.univ.erase i, (star (tilePhysH T st i j * tileDiagU T st j) * (d0 j * b0 j)).re)
  let var_Z := ∑ idx : Fin (T.numSlots - k), (2⁻¹ : ℝ) * ∑ ξ : Bool, ∑ u, wt u *
    (let x := st.remSlots[idx.val]'(by rw [hlen]; exact idx.isLt); let ω' := stepOverride T st0 initSign A_pass k hk ω idx ξ u
     let d0 := fun j => (-(stepIdealC T st x ξ ω' 0 0)) * tilePhysH T st i x * tilePhysH T st x j
     let b0 := fun j => (-(stepIdealC T st x ξ ω' 0 0)) * tilePhysH T st j x * tilePhysH T st x j / (Real.sqrt T.t : ℂ)
     ∑ j ∈ Finset.univ.erase i, ‖TrialConc.defectVecInc (fun j => tilePhysH T st i j) d0 (tileDiagU T st) b0 j‖ ^ 2)
  have hlin_drifts := step_S_ideal_lin_drifts_le (k := k) st0 initSign hi ω hstop hpre hfar hS_init hsm hMl_le1 hiA
  have hdU : drift_dU ≤ C₁ * Real.sqrt S_i * (P.w * Real.sqrt (S_i + T.t) + t_d) := hlin_drifts.1
  have hhb : drift_hb ≤ C₂ * Real.sqrt S_i * (P.w * Real.sqrt (C₃ * M_l + C₃ * T.t) + t_d) := hlin_drifts.2
  have hquad := step_S_ideal_quad_sums_le st0 initSign hk hi ω hstop hpre hfar hS_init hsm hMl_le1 hiA
  have hsum_d0U2 := hquad.1
  have hsum_hb_db := hquad.2
  have hZ_bd : var_Z ≤ C₅ * P.w * M_l + C₄ * t_d := by
    have h3sq : ∀ a b c : ℂ, ‖a + b + c‖ ^ 2 ≤ 3 * ‖a‖ ^ 2 + 3 * ‖b‖ ^ 2 + 3 * ‖c‖ ^ 2 := fun a b c => by
      have h1 := (norm_add_le (a + b) c).trans (add_le_add (norm_add_le a b) le_rfl)
      have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      nlinarith [sq_nonneg (‖a‖ - ‖b‖), sq_nonneg (‖a‖ - ‖c‖), sq_nonneg (‖b‖ - ‖c‖)]
    have hle : var_Z ≤ 3 * (∑ idx : Fin (T.numSlots - k), (2⁻¹ : ℝ) * ∑ ξ : Bool, ∑ u, wt u *
          (let x := st.remSlots[idx.val]'(by rw [hlen]; exact idx.isLt); let ω' := stepOverride T st0 initSign A_pass k hk ω idx ξ u
           let d0 := fun j => (-(stepIdealC T st x ξ ω' 0 0)) * tilePhysH T st i x * tilePhysH T st x j
           ∑ j ∈ Finset.univ.erase i, ‖d0 j * tileDiagU T st j‖ ^ 2)) +
        3 * (∑ idx : Fin (T.numSlots - k), (2⁻¹ : ℝ) * ∑ ξ : Bool, ∑ u, wt u *
          (let x := st.remSlots[idx.val]'(by rw [hlen]; exact idx.isLt); let ω' := stepOverride T st0 initSign A_pass k hk ω idx ξ u
           let d0 := fun j => (-(stepIdealC T st x ξ ω' 0 0)) * tilePhysH T st i x * tilePhysH T st x j
           let b0 := fun j => (-(stepIdealC T st x ξ ω' 0 0)) * tilePhysH T st j x * tilePhysH T st x j / (Real.sqrt T.t : ℂ)
           ∑ j : Torus3D H.L, (‖tilePhysH T st i j * b0 j‖ ^ 2 + ‖d0 j * b0 j‖ ^ 2))) := by
      have hlin2 : ∀ F1 F2 : Fin (T.numSlots - k) → Bool → ((c : {c // c ∈ Srest}) → TileVal H.L T.numSlots T.U_phys (H.m - s) c.1) → ℝ,
          ∑ idx, (2⁻¹ : ℝ) * ∑ ξ, ∑ u, wt u * (3 * F1 idx ξ u + 3 * F2 idx ξ u) =
          3 * (∑ idx, (2⁻¹ : ℝ) * ∑ ξ, ∑ u, wt u * F1 idx ξ u) +
          3 * (∑ idx, (2⁻¹ : ℝ) * ∑ ξ, ∑ u, wt u * F2 idx ξ u) := fun F1 F2 => by
        simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
      dsimp only [var_Z]; rw [← hlin2]
      refine Finset.sum_le_sum fun idx _ => mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ξ _ => Finset.sum_le_sum fun u _ =>
        mul_le_mul_of_nonneg_left ?_ (Finset.prod_nonneg fun c _ => (tileP T).margin_nonneg c.1 (u c))) (by norm_num)
      refine (Finset.sum_le_sum fun j _ => h3sq _ _ _).trans ?_
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
      have hsub := Finset.sum_le_univ_sum_of_nonneg (s := Finset.univ.erase i) (f := fun j => ‖tilePhysH T st i j *
        ((-(stepIdealC T st (st.remSlots[idx.val]'(by rw [hlen]; exact idx.isLt)) ξ (stepOverride T st0 initSign A_pass k hk ω idx ξ u) 0 0)) *
          tilePhysH T st j (st.remSlots[idx.val]'(by rw [hlen]; exact idx.isLt)) * tilePhysH T st (st.remSlots[idx.val]'(by rw [hlen]; exact idx.isLt)) j / (Real.sqrt T.t : ℂ))‖ ^ 2 +
        ‖((-(stepIdealC T st (st.remSlots[idx.val]'(by rw [hlen]; exact idx.isLt)) ξ (stepOverride T st0 initSign A_pass k hk ω idx ξ u) 0 0)) *
          tilePhysH T st i (st.remSlots[idx.val]'(by rw [hlen]; exact idx.isLt)) * tilePhysH T st (st.remSlots[idx.val]'(by rw [hlen]; exact idx.isLt)) j) *
         ((-(stepIdealC T st (st.remSlots[idx.val]'(by rw [hlen]; exact idx.isLt)) ξ (stepOverride T st0 initSign A_pass k hk ω idx ξ u) 0 0)) *
          tilePhysH T st j (st.remSlots[idx.val]'(by rw [hlen]; exact idx.isLt)) * tilePhysH T st (st.remSlots[idx.val]'(by rw [hlen]; exact idx.isLt)) j / (Real.sqrt T.t : ℂ))‖ ^ 2)
        (fun _ => by positivity)
      rw [Finset.sum_add_distrib] at hsub
      exact (le_of_eq (by ring)).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hsub (by norm_num : (0 : ℝ) ≤ 3)))
    have h4a : 3 * (2 + C_γ4 * C_pre ^ 2) * C_row * H0 * T.t ^ Freedman.deltaPar + 6 * K_hb * T.t ≤ C₄ * t_d := by
      have hKhb_nn : 0 ≤ K_hb := by dsimp only [K_hb]; positivity
      have hC4_a : 3 * (2 + C_γ4 * C_pre ^ 2) * C_row * H0 ≤ C₄ := le_trans (le_add_of_nonneg_right zero_le_one) (le_max_right _ _)
      have hCtd_a : 1 + 6 * K_hb ≤ C_td := by
        dsimp only [C_td]
        calc 1 + 6 * K_hb = 1 + 0 + 0 + 6 * K_hb := by ring
          _ ≤ 1 + Real.sqrt (C_pre ^ 4 + C_col ^ 2) + Real.sqrt K_hb + 6 * K_hb :=
            add_le_add (add_le_add (add_le_add le_rfl (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)) le_rfl
      have h1 : 3 * (2 + C_γ4 * C_pre ^ 2) * C_row * H0 + 6 * K_hb ≤ C₄ * C_td :=
        calc 3 * (2 + C_γ4 * C_pre ^ 2) * C_row * H0 + 6 * K_hb
            ≤ C₄ + C₄ * (6 * K_hb) := add_le_add hC4_a (le_mul_of_one_le_left (by positivity) hC4_ge1)
          _ = C₄ * (1 + 6 * K_hb) := by ring
          _ ≤ C₄ * C_td := mul_le_mul_of_nonneg_left hCtd_a (le_trans zero_le_one hC4_ge1)
      have h2 : 6 * K_hb * T.t ≤ 6 * K_hb * T.t ^ Freedman.deltaPar := mul_le_mul_of_nonneg_left ht_d_le (by positivity)
      have h3 := mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg ht0.le Freedman.deltaPar)
      dsimp only [t_d]
      exact (add_le_add le_rfl h2).trans (by rw [← add_mul]; exact h3.trans_eq (by ring))
    have h1 := mul_le_mul_of_nonneg_left hsum_d0U2 (by norm_num : (0 : ℝ) ≤ 3)
    have h2 := mul_le_mul_of_nonneg_left hsum_hb_db (by norm_num : (0 : ℝ) ≤ 3)
    refine hle.trans ((add_le_add h1 h2).trans ?_)
    calc 3 * (2 * C_row * P.w * M_l + 2 * K_hb * T.t) + 3 * ((2 + C_γ4 * C_pre ^ 2) * C_row * H0 * T.t ^ Freedman.deltaPar)
        = C₅ * P.w * M_l + (3 * (2 + C_γ4 * C_pre ^ 2) * C_row * H0 * T.t ^ Freedman.deltaPar + 6 * K_hb * T.t) := by dsimp only [C₅]; ring
      _ ≤ C₅ * P.w * M_l + C₄ * t_d := add_le_add le_rfl h4a
  have hdb : drift_db ≤ C₄ * Real.sqrt (C₅ * P.w * M_l + t_d) * Real.sqrt t_d := by
    have hwt_nn : ∀ u, 0 ≤ wt u := fun u => Finset.prod_nonneg fun c _ => (tileP T).margin_nonneg c.1 (u c)
    -- Bound drift_db by Cauchy-Schwarz over `(idx, ξ, u, j)` between `‖d0 U‖` and `‖h b0‖`!
    have hpt_db : ∀ idx ξ u, let x := st.remSlots[idx.val]'(by rw [hlen]; exact idx.isLt); let ω' := stepOverride T st0 initSign A_pass k hk ω idx ξ u
        let d0 := fun j => (-(stepIdealC T st x ξ ω' 0 0)) * tilePhysH T st i x * tilePhysH T st x j
        let b0 := fun j => (-(stepIdealC T st x ξ ω' 0 0)) * tilePhysH T st j x * tilePhysH T st x j / (Real.sqrt T.t : ℂ)
        ∑ j ∈ Finset.univ.erase i, (star (tilePhysH T st i j * tileDiagU T st j) * (d0 j * b0 j)).re ≤
          Real.sqrt (∑ j ∈ Finset.univ.erase i, ‖d0 j * tileDiagU T st j‖ ^ 2) *
          Real.sqrt (∑ j : Torus3D H.L, ‖tilePhysH T st i j * b0 j‖ ^ 2) := fun idx ξ u => by
      intro x ω' d0 b0
      have h1 : ∑ j ∈ Finset.univ.erase i, (star (tilePhysH T st i j * tileDiagU T st j) * (d0 j * b0 j)).re ≤
          ∑ j ∈ Finset.univ.erase i, ‖d0 j * tileDiagU T st j‖ * ‖tilePhysH T st i j * b0 j‖ :=
        Finset.sum_le_sum fun j _ => (Complex.re_le_norm _).trans (le_of_eq (by simp only [norm_mul, norm_star]; ring))
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ.erase i) (fun j => ‖d0 j * tileDiagU T st j‖) (fun j => ‖tilePhysH T st i j * b0 j‖)
      refine h1.trans (le_of_sq_le_sq ?_ (by positivity))
      rw [mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _), Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
      exact hcs.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _))
    -- Apply AM-GM with scale α = √(2 C_row H0 t_d / (C_5 w M_l + t_d))? Better: Cauchy-Schwarz on the finite sum over `(idx, ξ, u)`!
    let I := Fin (T.numSlots - k) × Bool × ((c : {c // c ∈ Srest}) → TileVal H.L T.numSlots T.U_phys (H.m - s) c.1)
    let A : I → ℝ := fun q =>
      let x := st.remSlots[q.1.val]'(by rw [hlen]; exact q.1.isLt); let ω' := stepOverride T st0 initSign A_pass k hk ω q.1 q.2.1 q.2.2
      let d0 := fun j => (-(stepIdealC T st x q.2.1 ω' 0 0)) * tilePhysH T st i x * tilePhysH T st x j
      Real.sqrt ((2⁻¹ : ℝ) * wt q.2.2) * Real.sqrt (∑ j ∈ Finset.univ.erase i, ‖d0 j * tileDiagU T st j‖ ^ 2)
    let B : I → ℝ := fun q =>
      let x := st.remSlots[q.1.val]'(by rw [hlen]; exact q.1.isLt); let ω' := stepOverride T st0 initSign A_pass k hk ω q.1 q.2.1 q.2.2
      let b0 := fun j => (-(stepIdealC T st x q.2.1 ω' 0 0)) * tilePhysH T st j x * tilePhysH T st x j / (Real.sqrt T.t : ℂ)
      Real.sqrt ((2⁻¹ : ℝ) * wt q.2.2) * Real.sqrt (∑ j : Torus3D H.L, ‖tilePhysH T st i j * b0 j‖ ^ 2)
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset I) A B
    have hA2 : ∑ q : I, (A q) ^ 2 ≤ C₅ * P.w * M_l + t_d := by
      have heq : ∑ q : I, (A q) ^ 2 = ∑ idx : Fin (T.numSlots - k), (2⁻¹ : ℝ) * ∑ ξ : Bool, ∑ u, wt u *
          (let x := st.remSlots[idx.val]'(by rw [hlen]; exact idx.isLt); let ω' := stepOverride T st0 initSign A_pass k hk ω idx ξ u
           let d0 := fun j => (-(stepIdealC T st x ξ ω' 0 0)) * tilePhysH T st i x * tilePhysH T st x j
           ∑ j ∈ Finset.univ.erase i, ‖d0 j * tileDiagU T st j‖ ^ 2) := by
        rw [Fintype.sum_prod_type]; refine Finset.sum_congr rfl fun idx _ => ?_
        rw [Fintype.sum_prod_type, Finset.mul_sum]; refine Finset.sum_congr rfl fun ξ _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun u _ => ?_
        dsimp only [A]; rw [mul_pow, Real.sq_sqrt (mul_nonneg (by norm_num) (hwt_nn u)), Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]; ring
      rw [heq]
      have hKhb_nn : 0 ≤ K_hb := by dsimp only [K_hb]; positivity
      have h2t : 2 * K_hb * T.t ≤ t_d := by
        have h6 : 2 * K_hb ≤ 6 * K_hb := mul_le_mul_of_nonneg_right (by norm_num) hKhb_nn
        have hCtd_6 : 6 * K_hb ≤ C_td := by
          dsimp only [C_td]; exact le_add_of_nonneg_left (add_nonneg (add_nonneg zero_le_one (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _))
        exact (mul_le_mul h6 ht_d_le ht0.le (by positivity)).trans (mul_le_mul_of_nonneg_right hCtd_6 (Real.rpow_nonneg ht0.le _))
      have hMw : 2 * C_row * P.w * M_l ≤ C₅ * P.w * M_l := by
        dsimp only [C₅]; exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num) (by positivity)) P.hw_pos.le) hFp.1
      exact hsum_d0U2.trans (add_le_add hMw h2t)
    have hB2 : ∑ q : I, (B q) ^ 2 ≤ C₄ ^ 2 * t_d := by
      have heq : ∑ q : I, (B q) ^ 2 = ∑ idx : Fin (T.numSlots - k), (2⁻¹ : ℝ) * ∑ ξ : Bool, ∑ u, wt u *
          (let x := st.remSlots[idx.val]'(by rw [hlen]; exact idx.isLt); let ω' := stepOverride T st0 initSign A_pass k hk ω idx ξ u
           let b0 := fun j => (-(stepIdealC T st x ξ ω' 0 0)) * tilePhysH T st j x * tilePhysH T st x j / (Real.sqrt T.t : ℂ)
           ∑ j : Torus3D H.L, ‖tilePhysH T st i j * b0 j‖ ^ 2) := by
        rw [Fintype.sum_prod_type]; refine Finset.sum_congr rfl fun idx _ => ?_
        rw [Fintype.sum_prod_type, Finset.mul_sum]; refine Finset.sum_congr rfl fun ξ _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun u _ => ?_
        dsimp only [B]; rw [mul_pow, Real.sq_sqrt (mul_nonneg (by norm_num) (hwt_nn u)), Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]; ring
      rw [heq]
      have hle_sum : (∑ idx : Fin (T.numSlots - k), (2⁻¹ : ℝ) * ∑ ξ : Bool, ∑ u, wt u *
          (let x := st.remSlots[idx.val]'(by rw [hlen]; exact idx.isLt); let ω' := stepOverride T st0 initSign A_pass k hk ω idx ξ u
           let b0 := fun j => (-(stepIdealC T st x ξ ω' 0 0)) * tilePhysH T st j x * tilePhysH T st x j / (Real.sqrt T.t : ℂ)
           ∑ j : Torus3D H.L, ‖tilePhysH T st i j * b0 j‖ ^ 2)) ≤ (2 + C_γ4 * C_pre ^ 2) * C_row * H0 * T.t ^ Freedman.deltaPar :=
        (Finset.sum_le_sum fun idx _ => mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ξ _ => Finset.sum_le_sum fun u _ =>
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => le_add_of_nonneg_right (sq_nonneg _)) (hwt_nn u)) (by norm_num)).trans hsum_hb_db
      have hC4_sq : (2 + C_γ4 * C_pre ^ 2) * C_row * H0 ≤ C₄ ^ 2 := by
        have hA_nn : 0 ≤ (2 + C_γ4 * C_pre ^ 2) * C_row * H0 := by positivity
        have h1 : (2 + C_γ4 * C_pre ^ 2) * C_row * H0 ≤ C₄ :=
          le_trans ((le_mul_of_one_le_left hA_nn (by norm_num : (1 : ℝ) ≤ 3)).trans_eq (by ring) |>.trans (le_add_of_nonneg_right zero_le_one)) (le_max_right _ _)
        exact h1.trans (by rw [sq]; exact le_mul_of_one_le_right (le_trans zero_le_one hC4_ge1) hC4_ge1)
      exact hle_sum.trans (mul_le_mul hC4_sq htd_ge_t (Real.rpow_nonneg ht0.le _) (sq_nonneg _))
    have hdb_le : drift_db ≤ ∑ q : I, A q * B q := by
      dsimp only [drift_db]; rw [Fintype.sum_prod_type]
      refine Finset.sum_le_sum fun idx _ => ?_; rw [Fintype.sum_prod_type, Finset.mul_sum]
      refine Finset.sum_le_sum fun ξ _ => ?_; rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun u _ => ?_
      have hmul_gen : ∀ w a b : ℝ, 0 ≤ w → (Real.sqrt ((2⁻¹ : ℝ) * w) * a) * (Real.sqrt ((2⁻¹ : ℝ) * w) * b) = 2⁻¹ * (w * (a * b)) := fun w a b hw => by
        have hsq := Real.mul_self_sqrt (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2⁻¹) hw)
        calc _ = (Real.sqrt (2⁻¹ * w) * Real.sqrt (2⁻¹ * w)) * (a * b) := by ring
          _ = (2⁻¹ * w) * (a * b) := by rw [hsq]
          _ = _ := by ring
      dsimp only [A, B]; rw [hmul_gen (wt u) _ _ (hwt_nn u)]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hpt_db idx ξ u) (hwt_nn u)) (by norm_num)
    refine hdb_le.trans (le_of_sq_le_sq ?_ (by positivity))
    rw [mul_pow, mul_pow, Real.sq_sqrt (add_nonneg (mul_nonneg (mul_nonneg (by positivity) P.hw_pos.le) hFp.1) htd_nn), Real.sq_sqrt htd_nn]
    exact (hcs.trans (mul_le_mul hA2 hB2 (Finset.sum_nonneg fun _ _ => sq_nonneg _) (add_nonneg (mul_nonneg (mul_nonneg (by positivity) P.hw_pos.le) hFp.1) htd_nn))).trans_eq (by ring)
  -- Wire into TrialConc.weightedDefect_drift_le
  have hmain := TrialConc.weightedDefect_drift_le hSi_nn hSi_Ml hFp.1 hFp.2.2.1 P.hw_pos.le ht0.le htd_nn htd_nn ht_le_td le_rfl
    (by positivity) (by positivity) (by positivity) (le_trans zero_le_one hC4_ge1) (by positivity) hdU hhb hdb hZ_bd
  have hlhs_eq := step_S_ideal_lhs_eq (i := i) st0 initSign hk ω hstop hpre
  refine ⟨?_, hZ_bd.trans_eq (by dsimp only [t_d]; ring)⟩
  rw [hlhs_eq]
  have hw1 : P.w ≤ 1 := le_trans P.hw_lt_quarter.le (by norm_num)
  have herr_le : (C₁ * (P.w + 2) + C₂ * (P.w * C₃ + 2) + C₄ * 3) * t_d ≤ (C₁ * 3 + C₂ * (C₃ + 2) + C₄ * 3) * C_td * T.t ^ Freedman.deltaPar := by
    have h1 : C₁ * (P.w + 2) + C₂ * (P.w * C₃ + 2) + C₄ * 3 ≤ C₁ * 3 + C₂ * (C₃ + 2) + C₄ * 3 :=
      add_le_add (add_le_add (mul_le_mul_of_nonneg_left (add_le_add hw1 le_rfl |>.trans_eq (by norm_num)) (by positivity))
        (mul_le_mul_of_nonneg_left (add_le_add (mul_le_of_le_one_left (by positivity) hw1) le_rfl) (by positivity))) le_rfl
    exact (mul_le_mul_of_nonneg_right h1 htd_nn).trans_eq (by dsimp only [t_d]; ring)
  have hcw_eq : 2 * C₁ + C₂ * (1 + C₃) + C₄ * C₅ + C₅ = scalarCwS C_pre P.c_r P.C_r P.c_A P.C_A := rfl
  rw [hcw_eq] at hmain
  exact hmain.trans (add_le_add le_rfl herr_le)

/-- Factored geometric torus sum bound for `step_S_rem_lin_drift_le`. -/
private lemma step_S_rem_lin_geom_sums_le {A_pass C_pre : ℝ} {T : TileConfig P H s l} {st : TileExecState P H T}
    (hpre : TilePrestateCond P H T A_pass C_pre st)
    {i : Torus3D H.L} (hi : i ∈ T.Q_test) (hiA : i ∈ st.curSt.activeSet)
    (hMl_le1 : 4 * (C_pre + 1) * T.t ^ (Freedman.deltaPar / 2) ≤ 1)
    (δ δ' : Torus3D H.L) :
    let C_col := physColConst C_pre P.c_r P.C_r P.c_A P.C_A
    let C_op := physOpConst C_pre P.c_r P.C_r P.C_A
    let C_d := 2 + C_pre + P.C_r
    let C₀ := max ((C_d + 2 * ((C_pre + P.C_r) / P.c_A) * C_d ^ 2) / P.c_A) (slotGammaMaxConst P.C_r P.c_A)
    let m_ball : ℝ := (((2 * ((T.B_cap + 1) * T.R0) + 1) ^ 3 : ℕ) : ℝ)
    let v_inner : Torus3D H.L → ℂ := fun y => ∑ j ∈ Finset.univ.erase i, star (tilePhysH T st i j) * tilePhysH T st y j * (‖tileDiagU T st j‖ ^ 2 : ℂ)
    let g1 : Torus3D H.L → ℝ := fun x => ‖tilePhysH T st i (x + δ)‖ * ‖v_inner (x + δ')‖
    let g2 : Torus3D H.L → ℝ := fun x => (C_pre / Real.sqrt T.t) * ∑ j : Torus3D H.L, ‖tilePhysH T st i j‖ ^ 2 * ‖tilePhysH T st j (x + δ)‖ * ‖tilePhysH T st (x + δ') j‖
    let g3 : Torus3D H.L → ℝ := fun x => (C₀ * C_pre ^ 2 / Real.sqrt T.t) * ∑ a ∈ cascadeDispBall T, ∑ _b ∈ cascadeDispBall T,
      ∑ j : Torus3D H.L, (1 / 2 : ℝ) * (‖tilePhysH T st i j‖ ^ 2 * ‖tilePhysH T st j (x + a)‖ ^ 2 + ‖tilePhysH T st i (x + δ)‖ ^ 2 * ‖tilePhysH T st (x + δ') j‖ ^ 2)
    let g4 : Torus3D H.L → ℝ := fun x => (C₀ * C_pre ^ 2 / Real.sqrt T.t) * ∑ j : Torus3D H.L, (1 / 2 : ℝ) *
      (‖tilePhysH T st i j‖ ^ 2 * ‖tilePhysH T st j (x + δ)‖ ^ 2 + ‖tilePhysH T st i x‖ ^ 2 * ‖tilePhysH T st x j‖ ^ 2)
    ∑ x : Torus3D H.L, (g1 x + g2 x + g3 x + g4 x) ≤
      (C_col * C_op * C_pre + C_pre * C_col ^ 4 + (m_ball ^ 2 + 1) * C₀ * C_pre ^ 2 * C_col ^ 4) / Real.sqrt T.t := by
  intro C_col C_op C_d C₀ m_ball v_inner g1 g2 g3 g4
  have ht0 := T.t_pos; have ht1 := T.t_le_one; have hcr := P.hcr_pos; have hcA := P.hcA_pos
  have hCr : 0 < P.C_r := lt_of_lt_of_le hcr P.hcr_le; have hCA : 0 < P.C_A := lt_of_lt_of_le hcA P.hcA_le
  have hC0 : 0 < C_pre := lt_of_lt_of_le zero_lt_one hpre.hC_ge1
  have hCcol_pos := physColConst_pos hpre.hC_ge1 hcr P.hcr_le hcA P.hcA_le
  have hCop_pos := physOpConst_pos hpre.hC_ge1 hcr P.hcr_le hCA
  have hC0_nn : 0 ≤ C₀ := le_trans (by positivity) (le_max_left _ _)
  have han := tilePrestate_physH_analytic_bounds hpre
  have hcb : ((cascadeDispBall T).card : ℝ) ≤ m_ball := by dsimp only [m_ball]; exact_mod_cast card_cascadeDispBall_le T
  have hU_le_C : ∀ j ∈ st.curSt.activeSet, ‖tileDiagU T st j‖ ≤ C_pre := fun j hj => by
    have ha1 : T.t ^ Freedman.aStarPar ≤ 1 := Real.rpow_le_one ht0.le ht1 (by unfold Freedman.aStarPar Freedman.sPar; norm_num)
    exact (hpre.hU_cap j hj).trans (by nlinarith)
  have hSi_le1 : TrialUpdates.weightedDefectS (tilePhysH T st) (tileDiagU T st) i ≤ 1 := by
    have h1 := (hpre.hS_test i hi hiA).trans (tileConfig_rExp_bounds T).2.2.2.2
    nlinarith [hpre.hC_ge1, Real.rpow_nonneg ht0.le (Freedman.deltaPar / 2)]
  simp_rw [Finset.sum_add_distrib]
  have h1 : ∑ x : Torus3D H.L, g1 x ≤ C_col * C_op * C_pre / Real.sqrt T.t := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Torus3D H.L)) (fun x => ‖tilePhysH T st i (x + δ)‖) (fun x => ‖v_inner (x + δ')‖)
    have ha : ∑ x : Torus3D H.L, ‖tilePhysH T st i (x + δ)‖ ^ 2 ≤ C_col ^ 2 := by rw [sum_torus_add_right δ (fun y => ‖tilePhysH T st i y‖ ^ 2)]; exact han.2.2.1 i
    have hb : ∑ x : Torus3D H.L, ‖v_inner (x + δ')‖ ^ 2 ≤ C_op ^ 2 * C_pre ^ 2 / T.t := by
      rw [sum_torus_add_right δ' (fun y => ‖v_inner y‖ ^ 2)]
      let wvec : Torus3D H.L → ℂ := fun j => if j = i then 0 else star (tilePhysH T st i j) * (‖tileDiagU T st j‖ ^ 2 : ℂ)
      have hveq : ∑ y : Torus3D H.L, ‖v_inner y‖ ^ 2 = Traces.vecNormSq (tilePhysH T st *ᵥ wvec) := Finset.sum_congr rfl fun y _ => by
        congr 2; dsimp only [v_inner]; simp only [Matrix.mulVec, dotProduct]
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]; simp only [wvec, ite_true, mul_zero, zero_add]
        exact Finset.sum_congr rfl fun j hj => by rw [ite_eq_right (Finset.mem_erase.mp hj).1]; ring
      have hw2 : ∑ j : Torus3D H.L, ‖wvec j‖ ^ 2 ≤ C_pre ^ 2 := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]; simp only [wvec, ite_true, norm_zero, zero_pow two_ne_zero, zero_add]
        have h1 : ∑ j ∈ Finset.univ.erase i, ‖if j = i then (0 : ℂ) else star (tilePhysH T st i j) * (‖tileDiagU T st j‖ ^ 2 : ℂ)‖ ^ 2 ≤
            C_pre ^ 2 * TrialUpdates.weightedDefectS (tilePhysH T st) (tileDiagU T st) i := by
          rw [weightedDefectS_eq_erase, Finset.mul_sum]; refine Finset.sum_le_sum fun j hj => ?_
          rw [ite_eq_right (Finset.mem_erase.mp hj).1, norm_mul, norm_star, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _), mul_pow, norm_mul, mul_pow]
          by_cases hjA : j ∈ st.curSt.activeSet
          · have hU := pow_le_pow_left₀ (norm_nonneg _) (hU_le_C j hjA) 2
            have := mul_le_mul_of_nonneg_left hU (mul_nonneg (sq_nonneg ‖tilePhysH T st i j‖) (sq_nonneg ‖tileDiagU T st j‖)); linarith
          · simp [tilePhysH, hjA]
        exact h1.trans (by nlinarith [hSi_le1, sq_nonneg C_pre])
      rw [hveq]; have hop := (Traces.opNormLe_iff_sq _ (div_nonneg hCop_pos.le (Real.sqrt_nonneg _))).mp han.2.2.2.1 wvec
      calc _ ≤ (C_op / Real.sqrt T.t) ^ 2 * ∑ j : Torus3D H.L, ‖wvec j‖ ^ 2 := hop
        _ ≤ (C_op ^ 2 / T.t) * C_pre ^ 2 := by rw [div_pow, Real.sq_sqrt ht0.le]; exact mul_le_mul_of_nonneg_left hw2 (by positivity)
        _ = _ := by ring
    refine le_of_sq_le_sq ?_ (div_nonneg (mul_nonneg (mul_nonneg hCcol_pos.le hCop_pos.le) hC0.le) (Real.sqrt_nonneg _))
    rw [div_pow, Real.sq_sqrt ht0.le]; exact (hcs.trans (mul_le_mul ha hb (Finset.sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _))).trans_eq (by ring)
  have h2 : ∑ x : Torus3D H.L, g2 x ≤ C_pre * C_col ^ 4 / Real.sqrt T.t := by
    dsimp only [g2]; rw [← Finset.mul_sum, Finset.sum_comm]
    have hpair : ∀ j, ∑ x : Torus3D H.L, ‖tilePhysH T st j (x + δ)‖ * ‖tilePhysH T st (x + δ') j‖ ≤ C_col ^ 2 := fun j => by
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Torus3D H.L)) (fun x => ‖tilePhysH T st j (x + δ)‖) (fun x => ‖tilePhysH T st (x + δ') j‖)
      have ha : ∑ x : Torus3D H.L, ‖tilePhysH T st j (x + δ)‖ ^ 2 ≤ C_col ^ 2 := by rw [sum_torus_add_right δ (fun y => ‖tilePhysH T st j y‖ ^ 2)]; exact han.2.2.1 j
      have hb : ∑ x : Torus3D H.L, ‖tilePhysH T st (x + δ') j‖ ^ 2 ≤ C_col ^ 2 := by
        rw [sum_torus_add_right δ' (fun y => ‖tilePhysH T st y j‖ ^ 2)]
        have hs : ∀ y, ‖tilePhysH T st y j‖ ^ 2 = ‖tilePhysH T st j y‖ ^ 2 := fun y => by have := congrFun (congrFun han.1 y) j; rw [Matrix.transpose_apply] at this; rw [this]
        simp_rw [hs]; exact han.2.2.1 j
      refine le_of_sq_le_sq ?_ (sq_nonneg _); rw [sq (C_col ^ 2)]; exact hcs.trans (mul_le_mul ha hb (Finset.sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _))
    calc _ = (C_pre / Real.sqrt T.t) * ∑ j : Torus3D H.L, ‖tilePhysH T st i j‖ ^ 2 * ∑ x : Torus3D H.L, ‖tilePhysH T st j (x + δ)‖ * ‖tilePhysH T st (x + δ') j‖ := by
          congr 1; exact Finset.sum_congr rfl fun j _ => by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
      _ ≤ (C_pre / Real.sqrt T.t) * ∑ j : Torus3D H.L, ‖tilePhysH T st i j‖ ^ 2 * C_col ^ 2 :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hpair j) (sq_nonneg _)) (by positivity)
      _ = (C_pre / Real.sqrt T.t) * ((∑ j : Torus3D H.L, ‖tilePhysH T st i j‖ ^ 2) * C_col ^ 2) := by rw [Finset.sum_mul]
      _ ≤ (C_pre / Real.sqrt T.t) * (C_col ^ 2 * C_col ^ 2) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (han.2.2.1 i) (sq_nonneg _)) (by positivity)
      _ = _ := by ring
  have h4pair : ∀ a d1 d2, ∑ x : Torus3D H.L, ∑ j : Torus3D H.L, (1 / 2 : ℝ) *
        (‖tilePhysH T st i j‖ ^ 2 * ‖tilePhysH T st j (x + a)‖ ^ 2 + ‖tilePhysH T st i (x + d1)‖ ^ 2 * ‖tilePhysH T st (x + d2) j‖ ^ 2) ≤ C_col ^ 4 := fun a d1 d2 => by
    simp_rw [← Finset.mul_sum, Finset.sum_add_distrib]
    have ha : ∑ x : Torus3D H.L, ∑ j : Torus3D H.L, ‖tilePhysH T st i j‖ ^ 2 * ‖tilePhysH T st j (x + a)‖ ^ 2 ≤ C_col ^ 4 := by
      rw [Finset.sum_comm]; calc _ = ∑ j, ‖tilePhysH T st i j‖ ^ 2 * ∑ x, ‖tilePhysH T st j (x + a)‖ ^ 2 := Finset.sum_congr rfl fun _ _ => (Finset.mul_sum _ _ _).symm
        _ ≤ ∑ j, ‖tilePhysH T st i j‖ ^ 2 * C_col ^ 2 := Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (by rw [sum_torus_add_right a (fun y => ‖tilePhysH T st j y‖ ^ 2)]; exact han.2.2.1 j) (sq_nonneg _)
        _ = (∑ j, ‖tilePhysH T st i j‖ ^ 2) * C_col ^ 2 := (Finset.sum_mul _ _ _).symm
        _ ≤ C_col ^ 2 * C_col ^ 2 := mul_le_mul_of_nonneg_right (han.2.2.1 i) (sq_nonneg _)
        _ = C_col ^ 4 := by ring
    have hb : ∑ x : Torus3D H.L, ∑ j : Torus3D H.L, ‖tilePhysH T st i (x + d1)‖ ^ 2 * ‖tilePhysH T st (x + d2) j‖ ^ 2 ≤ C_col ^ 4 := by
      calc _ = ∑ x, ‖tilePhysH T st i (x + d1)‖ ^ 2 * ∑ j, ‖tilePhysH T st (x + d2) j‖ ^ 2 := Finset.sum_congr rfl fun _ _ => (Finset.mul_sum _ _ _).symm
        _ ≤ ∑ x, ‖tilePhysH T st i (x + d1)‖ ^ 2 * C_col ^ 2 := Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (han.2.2.1 (x + d2)) (sq_nonneg _)
        _ = (∑ x, ‖tilePhysH T st i (x + d1)‖ ^ 2) * C_col ^ 2 := (Finset.sum_mul _ _ _).symm
        _ ≤ C_col ^ 2 * C_col ^ 2 := mul_le_mul_of_nonneg_right (by rw [sum_torus_add_right d1 (fun y => ‖tilePhysH T st i y‖ ^ 2)]; exact han.2.2.1 i) (sq_nonneg _)
        _ = C_col ^ 4 := by ring
    linarith
  have h3 : ∑ x : Torus3D H.L, g3 x ≤ m_ball ^ 2 * C₀ * C_pre ^ 2 * C_col ^ 4 / Real.sqrt T.t := by
    have hswap3 : ∀ (c : ℝ) (F : Torus3D H.L → Torus3D H.L → Torus3D H.L → ℝ),
        ∑ x : Torus3D H.L, c * ∑ a ∈ cascadeDispBall T, ∑ b ∈ cascadeDispBall T, F x a b =
        c * ∑ a ∈ cascadeDispBall T, ∑ b ∈ cascadeDispBall T, ∑ x : Torus3D H.L, F x a b := fun c F => by
      rw [← Finset.mul_sum]; congr 1; rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    calc ∑ x : Torus3D H.L, g3 x = (C₀ * C_pre ^ 2 / Real.sqrt T.t) * ∑ a ∈ cascadeDispBall T, ∑ _b ∈ cascadeDispBall T, ∑ x, ∑ j,
          (1 / 2 : ℝ) * (‖tilePhysH T st i j‖ ^ 2 * ‖tilePhysH T st j (x + a)‖ ^ 2 + ‖tilePhysH T st i (x + δ)‖ ^ 2 * ‖tilePhysH T st (x + δ') j‖ ^ 2) :=
          hswap3 _ _
      _ ≤ (C₀ * C_pre ^ 2 / Real.sqrt T.t) * ∑ _a ∈ cascadeDispBall T, ∑ _b ∈ cascadeDispBall T, C_col ^ 4 :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun _ _ => h4pair a δ δ') (by positivity)
      _ = (C₀ * C_pre ^ 2 / Real.sqrt T.t) * (((cascadeDispBall T).card : ℝ) * (((cascadeDispBall T).card : ℝ) * C_col ^ 4)) := by simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (C₀ * C_pre ^ 2 / Real.sqrt T.t) * (m_ball * (m_ball * C_col ^ 4)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hcb (mul_le_mul hcb le_rfl (by positivity) (by positivity)) (by positivity) (by positivity)) (by positivity)
      _ = _ := by ring
  have h4 : ∑ x : Torus3D H.L, g4 x ≤ C₀ * C_pre ^ 2 * C_col ^ 4 / Real.sqrt T.t := by
    dsimp only [g4]; rw [← Finset.mul_sum]
    have h0 := h4pair δ 0 0; simp only [add_zero] at h0
    exact (mul_le_mul_of_nonneg_left h0 (by positivity)).trans_eq (by ring)
  have hring : (C_col * C_op * C_pre + C_pre * C_col ^ 4 + (m_ball ^ 2 + 1) * C₀ * C_pre ^ 2 * C_col ^ 4) / Real.sqrt T.t =
      C_col * C_op * C_pre / Real.sqrt T.t + C_pre * C_col ^ 4 / Real.sqrt T.t + m_ball ^ 2 * C₀ * C_pre ^ 2 * C_col ^ 4 / Real.sqrt T.t + C₀ * C_pre ^ 2 * C_col ^ 4 / Real.sqrt T.t := by ring
  linarith

/-- Factored pointwise non-ideal linear error bound for `step_S_rem_lin_drift_le`. -/
private lemma step_S_rem_lin_pt_le {A_pass C_pre : ℝ} {T : TileConfig P H s l}
    (st0 : GlobalStageState H.L) (initSign : Torus3D H.L → Bool)
    {k : ℕ} (hk : k < T.numSlots) {i : Torus3D H.L} (ω : TileOmega P H T)
    (hstop : (runTilePrefix T st0 initSign A_pass k ω).stopped = false)
    (hpre : TilePrestateCond P H T A_pass C_pre (runTilePrefix T st0 initSign A_pass k ω))
    (hsm : TileStepSmallParams P H T C_pre)
    (idx : Fin (T.numSlots - k)) (ξ : Bool)
    (u : (c : {c // c ∈ stepRestCoords T st0 initSign A_pass k hk ω}) → TileVal H.L T.numSlots T.U_phys (H.m - s) c.1) :
    let st := runTilePrefix T st0 initSign A_pass k ω
    have hlen : st.remSlots.length = T.numSlots - k := (runTilePrefix_remSlots_invariants T st0 initSign A_pass k ω).1 hstop hk.le
    let C_d := 2 + C_pre + P.C_r
    let C₀ := max ((C_d + 2 * ((C_pre + P.C_r) / P.c_A) * C_d ^ 2) / P.c_A) (slotGammaMaxConst P.C_r P.c_A)
    let v_inner : Torus3D H.L → ℂ := fun y => ∑ j ∈ Finset.univ.erase i, star (tilePhysH T st i j) * tilePhysH T st y j * (‖tileDiagU T st j‖ ^ 2 : ℂ)
    let g1 : Torus3D H.L → Torus3D H.L → Torus3D H.L → ℝ := fun x δ δ' => ‖tilePhysH T st i (x + δ)‖ * ‖v_inner (x + δ')‖
    let g2 : Torus3D H.L → Torus3D H.L → Torus3D H.L → ℝ := fun x δ δ' =>
      (C_pre / Real.sqrt T.t) * ∑ j : Torus3D H.L, ‖tilePhysH T st i j‖ ^ 2 * ‖tilePhysH T st j (x + δ)‖ * ‖tilePhysH T st (x + δ') j‖
    let g3 : Torus3D H.L → Torus3D H.L → Torus3D H.L → ℝ := fun x δ δ' =>
      (C₀ * C_pre ^ 2 / Real.sqrt T.t) * ∑ a ∈ cascadeDispBall T, ∑ _b ∈ cascadeDispBall T,
        ∑ j : Torus3D H.L, (1 / 2 : ℝ) * (‖tilePhysH T st i j‖ ^ 2 * ‖tilePhysH T st j (x + a)‖ ^ 2 + ‖tilePhysH T st i (x + δ)‖ ^ 2 * ‖tilePhysH T st (x + δ') j‖ ^ 2)
    let g4 : Torus3D H.L → Torus3D H.L → Torus3D H.L → ℝ := fun x δ δ' =>
      (C₀ * C_pre ^ 2 / Real.sqrt T.t) * ∑ j : Torus3D H.L, (1 / 2 : ℝ) *
        (‖tilePhysH T st i j‖ ^ 2 * ‖tilePhysH T st j (x + δ)‖ ^ 2 + ‖tilePhysH T st i x‖ ^ 2 * ‖tilePhysH T st x j‖ ^ 2)
    let x := st.remSlots[idx.val]'(by rw [hlen]; exact idx.isLt)
    let ω' := stepOverride T st0 initSign A_pass k hk ω idx ξ u
    let d0 := fun j => (-(stepIdealC T st x ξ ω' 0 0)) * tilePhysH T st i x * tilePhysH T st x j
    let b0 := fun j => (-(stepIdealC T st x ξ ω' 0 0)) * tilePhysH T st j x * tilePhysH T st x j / (Real.sqrt T.t : ℂ)
    (if i ∈ st.curSt.activeSet \ stepZdel T st x ω' then
      2 * |∑ j ∈ Finset.univ.erase i, (star (tilePhysH T st i j * tileDiagU T st j) *
        (TrialConc.defectVecInc (fun j => tilePhysH T st i j) (fun j => stepFillH T st x ξ ω' i j) (tileDiagU T st) (fun j => stepFillU T st x ξ ω' j) j -
         TrialConc.defectVecInc (fun j => tilePhysH T st i j) d0 (tileDiagU T st) b0 j)).re| else 0) ≤
    2 * ∑ δ ∈ cascadeDispBall T, ∑ δ' ∈ cascadeDispBall T,
      ‖stepDispC T st x ξ ω' δ δ' - stepIdealC T st x ξ ω' δ δ'‖ * (g1 x δ δ' + g2 x δ δ' + g3 x δ δ' + g4 x δ δ') := by
  intro st hlen C_d C₀ v_inner g1 g2 g3 g4
  have ht0 := T.t_pos; have ht1 := T.t_le_one; have hcr := P.hcr_pos; have hcA := P.hcA_pos
  have hCr : 0 < P.C_r := lt_of_lt_of_le hcr P.hcr_le; have hC0 : 0 < C_pre := lt_of_lt_of_le zero_lt_one hpre.hC_ge1
  have hC0_nn : 0 ≤ C₀ := le_trans (by positivity) (le_max_left _ _)
  have han := tilePrestate_physH_analytic_bounds hpre
  have hU_le_C : ∀ j ∈ st.curSt.activeSet, ‖tileDiagU T st j‖ ≤ C_pre := fun j hj => by
    have ha1 : T.t ^ Freedman.aStarPar ≤ 1 := Real.rpow_le_one ht0.le ht1 (by unfold Freedman.aStarPar Freedman.sPar; norm_num)
    exact (hpre.hU_cap j hj).trans (by nlinarith)
  intro x ω' d0 b0; split_ifs with hsurv
  · refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    have hx_rem : x ∈ st.remSlots := List.getElem_mem _
    have hdiff_H : ∀ a b, stepFillH T st x ξ ω' a b - (-(stepIdealC T st x ξ ω' 0 0) * tilePhysH T st a x * tilePhysH T st x b) =
        -∑ δ ∈ cascadeDispBall T, ∑ δ' ∈ cascadeDispBall T, (stepDispC T st x ξ ω' δ δ' - stepIdealC T st x ξ ω' δ δ') * tilePhysH T st a (x + δ) * tilePhysH T st (x + δ') b := fun a b => by
      have hid : (-(stepIdealC T st x ξ ω' 0 0)) * tilePhysH T st a x * tilePhysH T st x b =
          -∑ δ ∈ cascadeDispBall T, ∑ δ' ∈ cascadeDispBall T, stepIdealC T st x ξ ω' δ δ' * tilePhysH T st a (x + δ) * tilePhysH T st (x + δ') b := by
        rw [Finset.sum_eq_single (0 : Torus3D H.L)]
        · rw [Finset.sum_eq_single (0 : Torus3D H.L)]
          · simp
          · intro δ' _ hne; simp [stepIdealC, hne]
          · intro h0; exact absurd (zero_mem_cascadeDispBall T) h0
        · intro δ _ hne; exact Finset.sum_eq_zero fun δ' _ => by simp [stepIdealC, hne]
        · intro h0; exact absurd (zero_mem_cascadeDispBall T) h0
      unfold stepFillH; rw [hid, sub_neg_eq_add, neg_add_eq_sub, ← neg_sub, ← Finset.sum_sub_distrib]; congr 1
      exact Finset.sum_congr rfl fun δ _ => by rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun δ' _ => by ring
    have hsplit : ∑ j ∈ Finset.univ.erase i, (star (tilePhysH T st i j * tileDiagU T st j) *
          (TrialConc.defectVecInc (fun j => tilePhysH T st i j) (fun j => stepFillH T st x ξ ω' i j) (tileDiagU T st) (fun j => stepFillU T st x ξ ω' j) j -
           TrialConc.defectVecInc (fun j => tilePhysH T st i j) d0 (tileDiagU T st) b0 j)).re =
        (∑ j ∈ Finset.univ.erase i, (star (tilePhysH T st i j * tileDiagU T st j) * ((stepFillH T st x ξ ω' i j - d0 j) * tileDiagU T st j)).re) +
        (∑ j ∈ Finset.univ.erase i, (star (tilePhysH T st i j * tileDiagU T st j) * (tilePhysH T st i j * (stepFillU T st x ξ ω' j - b0 j))).re) +
        (∑ j ∈ Finset.univ.erase i, (star (tilePhysH T st i j * tileDiagU T st j) * ((stepFillH T st x ξ ω' i j - d0 j) * stepFillU T st x ξ ω' j)).re) +
        (∑ j ∈ Finset.univ.erase i, (star (tilePhysH T st i j * tileDiagU T st j) * (d0 j * (stepFillU T st x ξ ω' j - b0 j))).re) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by
        have : TrialConc.defectVecInc (fun j => tilePhysH T st i j) (fun j => stepFillH T st x ξ ω' i j) (tileDiagU T st) (fun j => stepFillU T st x ξ ω' j) j -
            TrialConc.defectVecInc (fun j => tilePhysH T st i j) d0 (tileDiagU T st) b0 j =
            (stepFillH T st x ξ ω' i j - d0 j) * tileDiagU T st j + tilePhysH T st i j * (stepFillU T st x ξ ω' j - b0 j) +
            (stepFillH T st x ξ ω' i j - d0 j) * stepFillU T st x ξ ω' j + d0 j * (stepFillU T st x ξ ω' j - b0 j) := by unfold TrialConc.defectVecInc; ring
        rw [this, mul_add, mul_add, mul_add, Complex.add_re, Complex.add_re, Complex.add_re]
    have ht1 : |∑ j ∈ Finset.univ.erase i, (star (tilePhysH T st i j * tileDiagU T st j) * ((stepFillH T st x ξ ω' i j - d0 j) * tileDiagU T st j)).re| ≤
        ∑ δ ∈ cascadeDispBall T, ∑ δ' ∈ cascadeDispBall T, ‖stepDispC T st x ξ ω' δ δ' - stepIdealC T st x ξ ω' δ δ'‖ * g1 x δ δ' := by
      have heq : ∑ j ∈ Finset.univ.erase i, (star (tilePhysH T st i j * tileDiagU T st j) * ((stepFillH T st x ξ ω' i j - d0 j) * tileDiagU T st j)).re =
          (-∑ δ ∈ cascadeDispBall T, ∑ δ' ∈ cascadeDispBall T, (stepDispC T st x ξ ω' δ δ' - stepIdealC T st x ξ ω' δ δ') * tilePhysH T st i (x + δ) * v_inner (x + δ')).re := by
        rw [← Complex.re_sum]; congr 1
        have hj : ∀ j ∈ Finset.univ.erase i, star (tilePhysH T st i j * tileDiagU T st j) * ((stepFillH T st x ξ ω' i j - d0 j) * tileDiagU T st j) =
            -∑ δ ∈ cascadeDispBall T, ∑ δ' ∈ cascadeDispBall T, (stepDispC T st x ξ ω' δ δ' - stepIdealC T st x ξ ω' δ δ') * tilePhysH T st i (x + δ) *
              (star (tilePhysH T st i j) * tilePhysH T st (x + δ') j * (‖tileDiagU T st j‖ ^ 2 : ℂ)) := fun j _ => by
          rw [hdiff_H i j, neg_mul, mul_neg]; congr 1; simp_rw [Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun δ _ => Finset.sum_congr rfl fun δ' _ => ?_
          have hconj : star (tileDiagU T st j) * tileDiagU T st j = (‖tileDiagU T st j‖ ^ 2 : ℂ) := by
            rw [Complex.star_def, Complex.conj_mul']
          rw [star_mul]; linear_combination (stepDispC T st x ξ ω' δ δ' - stepIdealC T st x ξ ω' δ δ') * tilePhysH T st i (x + δ) * star (tilePhysH T st i j) * tilePhysH T st (x + δ') j * hconj
        rw [Finset.sum_congr rfl hj, Finset.sum_neg_distrib]; congr 1
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun δ _ => ?_
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun δ' _ => by dsimp only [v_inner]; rw [Finset.mul_sum]
      rw [heq]; refine (Complex.abs_re_le_norm _).trans ?_; rw [norm_neg]
      exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun δ _ => (norm_sum_le _ _).trans (Finset.sum_le_sum fun δ' _ => by
        dsimp only [g1]; rw [norm_mul, norm_mul, mul_assoc]))
    have ht2 : |∑ j ∈ Finset.univ.erase i, (star (tilePhysH T st i j * tileDiagU T st j) * (tilePhysH T st i j * (stepFillU T st x ξ ω' j - b0 j))).re| ≤
        ∑ δ ∈ cascadeDispBall T, ∑ δ' ∈ cascadeDispBall T, ‖stepDispC T st x ξ ω' δ δ' - stepIdealC T st x ξ ω' δ δ'‖ * g2 x δ δ' := by
      have h1 : |∑ j ∈ Finset.univ.erase i, (star (tilePhysH T st i j * tileDiagU T st j) * (tilePhysH T st i j * (stepFillU T st x ξ ω' j - b0 j))).re| ≤
          ∑ j : Torus3D H.L, (C_pre / Real.sqrt T.t) * ‖tilePhysH T st i j‖ ^ 2 * ∑ δ ∈ cascadeDispBall T, ∑ δ' ∈ cascadeDispBall T,
            ‖stepDispC T st x ξ ω' δ δ' - stepIdealC T st x ξ ω' δ δ'‖ * ‖tilePhysH T st j (x + δ)‖ * ‖tilePhysH T st (x + δ') j‖ := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun j _ => ?_).trans (Finset.sum_le_univ_sum_of_nonneg fun _ => by positivity))
        refine (Complex.abs_re_le_norm _).trans ?_
        rw [norm_mul, norm_star, norm_mul, norm_mul]
        by_cases hjA : j ∈ st.curSt.activeSet
        · have hbdiff : ‖stepFillU T st x ξ ω' j - b0 j‖ ≤ (∑ δ ∈ cascadeDispBall T, ∑ δ' ∈ cascadeDispBall T,
              ‖stepDispC T st x ξ ω' δ δ' - stepIdealC T st x ξ ω' δ δ'‖ * ‖tilePhysH T st j (x + δ)‖ * ‖tilePhysH T st (x + δ') j‖) / Real.sqrt T.t := by
            have hbe : stepFillU T st x ξ ω' j - b0 j = (stepFillH T st x ξ ω' j j - (-(stepIdealC T st x ξ ω' 0 0) * tilePhysH T st j x * tilePhysH T st x j)) / (Real.sqrt T.t : ℂ) := by
              unfold stepFillU; dsimp only [b0]; rw [sub_div]
            rw [hbe, hdiff_H j j, norm_div, norm_neg, Complex.norm_of_nonneg (Real.sqrt_nonneg _)]
            exact div_le_div_of_nonneg_right ((norm_sum_le _ _).trans (Finset.sum_le_sum fun δ _ => (norm_sum_le _ _).trans (Finset.sum_le_sum fun δ' _ => by rw [norm_mul, norm_mul]))) (Real.sqrt_nonneg _)
          calc ‖tilePhysH T st i j‖ * ‖tileDiagU T st j‖ * (‖tilePhysH T st i j‖ * ‖stepFillU T st x ξ ω' j - b0 j‖)
              ≤ ‖tilePhysH T st i j‖ * C_pre * (‖tilePhysH T st i j‖ * ((∑ δ ∈ cascadeDispBall T, ∑ δ' ∈ cascadeDispBall T,
                ‖stepDispC T st x ξ ω' δ δ' - stepIdealC T st x ξ ω' δ δ'‖ * ‖tilePhysH T st j (x + δ)‖ * ‖tilePhysH T st (x + δ') j‖) / Real.sqrt T.t)) :=
                mul_le_mul (mul_le_mul_of_nonneg_left (hU_le_C j hjA) (norm_nonneg _)) (mul_le_mul_of_nonneg_left hbdiff (norm_nonneg _)) (by positivity) (by positivity)
            _ = _ := by ring
        · simp [tilePhysH, hjA]
      refine h1.trans_eq ?_; dsimp only [g2]; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun δ _ => ?_; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun δ' _ => Finset.sum_congr rfl fun j _ => by ring
    have ht3 : |∑ j ∈ Finset.univ.erase i, (star (tilePhysH T st i j * tileDiagU T st j) * ((stepFillH T st x ξ ω' i j - d0 j) * stepFillU T st x ξ ω' j)).re| ≤
        ∑ δ ∈ cascadeDispBall T, ∑ δ' ∈ cascadeDispBall T, ‖stepDispC T st x ξ ω' δ δ' - stepIdealC T st x ξ ω' δ δ'‖ * g3 x δ δ' := by
      have h1 : |∑ j ∈ Finset.univ.erase i, (star (tilePhysH T st i j * tileDiagU T st j) * ((stepFillH T st x ξ ω' i j - d0 j) * stepFillU T st x ξ ω' j)).re| ≤
          ∑ j : Torus3D H.L, ∑ δ ∈ cascadeDispBall T, ∑ δ' ∈ cascadeDispBall T, ∑ a ∈ cascadeDispBall T, ∑ _b ∈ cascadeDispBall T,
            ‖stepDispC T st x ξ ω' δ δ' - stepIdealC T st x ξ ω' δ δ'‖ * (C₀ * C_pre ^ 2 / Real.sqrt T.t) *
            ((1 / 2 : ℝ) * (‖tilePhysH T st i j‖ ^ 2 * ‖tilePhysH T st j (x + a)‖ ^ 2 + ‖tilePhysH T st i (x + δ)‖ ^ 2 * ‖tilePhysH T st (x + δ') j‖ ^ 2)) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun j _ => ?_).trans (Finset.sum_le_univ_sum_of_nonneg fun _ =>
          Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity))
        refine (Complex.abs_re_le_norm _).trans ?_; rw [norm_mul, norm_star, norm_mul, norm_mul]
        by_cases hjA : j ∈ st.curSt.activeSet
        · have hdb : ‖stepFillH T st x ξ ω' i j - d0 j‖ ≤ ∑ δ ∈ cascadeDispBall T, ∑ δ' ∈ cascadeDispBall T,
              ‖stepDispC T st x ξ ω' δ δ' - stepIdealC T st x ξ ω' δ δ'‖ * ‖tilePhysH T st i (x + δ)‖ * ‖tilePhysH T st (x + δ') j‖ := by
            rw [hdiff_H i j, norm_neg]
            exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun δ _ => (norm_sum_le _ _).trans (Finset.sum_le_sum fun δ' _ => by rw [norm_mul, norm_mul]))
          have hbb : ‖stepFillU T st x ξ ω' j‖ ≤ (C₀ * C_pre / Real.sqrt T.t) * ∑ a ∈ cascadeDispBall T, ∑ _b ∈ cascadeDispBall T, ‖tilePhysH T st j (x + a)‖ := by
            unfold stepFillU stepFillH; rw [norm_div, norm_neg, Complex.norm_of_nonneg (Real.sqrt_nonneg _), div_le_iff₀ (Real.sqrt_pos.mpr ht0)]
            calc _ ≤ ∑ a ∈ cascadeDispBall T, ∑ b ∈ cascadeDispBall T, (C₀ / Real.sqrt T.t) * ‖tilePhysH T st j (x + a)‖ * (C_pre * Real.sqrt T.t) :=
                  (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => (norm_sum_le _ _).trans (Finset.sum_le_sum fun b _ => by
                    rw [norm_mul, norm_mul]
                    exact mul_le_mul (mul_le_mul_of_nonneg_right (stepDispC_entry_norm_le hpre hsm hx_rem ξ ω' a b) (norm_nonneg _)) (han.2.1 (x + b) j) (norm_nonneg _) (by positivity)))
              _ = _ := by simp_rw [Finset.mul_sum, Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by field_simp [(Real.sqrt_pos.mpr ht0).ne']
          calc ‖tilePhysH T st i j‖ * ‖tileDiagU T st j‖ * (‖stepFillH T st x ξ ω' i j - d0 j‖ * ‖stepFillU T st x ξ ω' j‖)
              ≤ ‖tilePhysH T st i j‖ * C_pre * ((∑ δ ∈ cascadeDispBall T, ∑ δ' ∈ cascadeDispBall T,
                ‖stepDispC T st x ξ ω' δ δ' - stepIdealC T st x ξ ω' δ δ'‖ * ‖tilePhysH T st i (x + δ)‖ * ‖tilePhysH T st (x + δ') j‖) *
                ((C₀ * C_pre / Real.sqrt T.t) * ∑ a ∈ cascadeDispBall T, ∑ _b ∈ cascadeDispBall T, ‖tilePhysH T st j (x + a)‖)) :=
                mul_le_mul (mul_le_mul_of_nonneg_left (hU_le_C j hjA) (norm_nonneg _)) (mul_le_mul hdb hbb (norm_nonneg _) (by positivity)) (by positivity) (by positivity)
            _ = ∑ δ ∈ cascadeDispBall T, ∑ δ' ∈ cascadeDispBall T, ∑ a ∈ cascadeDispBall T, ∑ _b ∈ cascadeDispBall T,
                ‖stepDispC T st x ξ ω' δ δ' - stepIdealC T st x ξ ω' δ δ'‖ * (C₀ * C_pre ^ 2 / Real.sqrt T.t) *
                ((‖tilePhysH T st i j‖ * ‖tilePhysH T st j (x + a)‖) * (‖tilePhysH T st i (x + δ)‖ * ‖tilePhysH T st (x + δ') j‖)) := by
                simp_rw [Finset.sum_mul, Finset.mul_sum]
                exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
            _ ≤ _ := Finset.sum_le_sum fun δ _ => Finset.sum_le_sum fun δ' _ => Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun _ _ =>
                mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (‖tilePhysH T st i j‖ * ‖tilePhysH T st j (x + a)‖ - ‖tilePhysH T st i (x + δ)‖ * ‖tilePhysH T st (x + δ') j‖)]) (by positivity)
        · simp [tilePhysH, hjA]
      refine h1.trans_eq ?_; dsimp only [g3]; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun δ _ => ?_; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun δ' _ => ?_; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => ?_; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun j _ => by ring
    have ht4 : |∑ j ∈ Finset.univ.erase i, (star (tilePhysH T st i j * tileDiagU T st j) * (d0 j * (stepFillU T st x ξ ω' j - b0 j))).re| ≤
        ∑ δ ∈ cascadeDispBall T, ∑ δ' ∈ cascadeDispBall T, ‖stepDispC T st x ξ ω' δ δ' - stepIdealC T st x ξ ω' δ δ'‖ * g4 x δ δ' := by
      have h1 : |∑ j ∈ Finset.univ.erase i, (star (tilePhysH T st i j * tileDiagU T st j) * (d0 j * (stepFillU T st x ξ ω' j - b0 j))).re| ≤
          ∑ j : Torus3D H.L, ∑ δ ∈ cascadeDispBall T, ∑ δ' ∈ cascadeDispBall T,
            ‖stepDispC T st x ξ ω' δ δ' - stepIdealC T st x ξ ω' δ δ'‖ * (C₀ * C_pre ^ 2 / Real.sqrt T.t) *
            ((1 / 2 : ℝ) * (‖tilePhysH T st i j‖ ^ 2 * ‖tilePhysH T st j (x + δ)‖ ^ 2 + ‖tilePhysH T st i x‖ ^ 2 * ‖tilePhysH T st x j‖ ^ 2)) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun j _ => ?_).trans (Finset.sum_le_univ_sum_of_nonneg fun _ =>
          Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity))
        refine (Complex.abs_re_le_norm _).trans ?_; rw [norm_mul, norm_star, norm_mul, norm_mul]
        by_cases hjA : j ∈ st.curSt.activeSet
        · have hd0 : ‖d0 j‖ ≤ (C₀ / Real.sqrt T.t) * ‖tilePhysH T st i x‖ * ‖tilePhysH T st x j‖ := by
            dsimp only [d0]; rw [norm_mul, norm_mul, norm_neg]
            have hc : ‖stepIdealC T st x ξ ω' 0 0‖ ≤ C₀ / Real.sqrt T.t := by
              by_cases hx_act : x ∈ st.curSt.activeSet
              · have hx_nt : (st.curSt.site x).kind ≠ .terminal := (Finset.mem_filter.mp hx_act).2
                unfold stepIdealC; simp only [hx_nt, and_self, ↓reduceIte, norm_div, Complex.norm_of_nonneg (Real.sqrt_nonneg _)]
                have hslot := tile_single_slot_gamma_and_c_moments hpre hsm.ht_small hsm.ht_U hsm.ht_aux hsm.ht_sec hsm.hlam_r hx_rem hx_act
                have hgm_nn : 0 ≤ slotGammaMaxConst P.C_r P.c_A := le_trans (by norm_num) (le_max_left _ _)
                have hγ := (hslot.2.2.2.2.2.2.2.2.2.2.2.1 ξ (omegaNextFlip T ω' x)).trans (by simpa using mul_le_mul_of_nonneg_left (lam_le_one H) hgm_nn)
                exact div_le_div_of_nonneg_right (hγ.trans (le_max_right _ _)) (Real.sqrt_nonneg _)
              · have ht : (st.curSt.site x).kind = .terminal := by by_contra h; exact hx_act (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
                simp [stepIdealC, ht]; positivity
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc (norm_nonneg _)) (norm_nonneg _)
          have hbdiff : ‖stepFillU T st x ξ ω' j - b0 j‖ ≤ C_pre * ∑ δ ∈ cascadeDispBall T, ∑ δ' ∈ cascadeDispBall T,
              ‖stepDispC T st x ξ ω' δ δ' - stepIdealC T st x ξ ω' δ δ'‖ * ‖tilePhysH T st j (x + δ)‖ := by
            have hbe : stepFillU T st x ξ ω' j - b0 j = (stepFillH T st x ξ ω' j j - (-(stepIdealC T st x ξ ω' 0 0) * tilePhysH T st j x * tilePhysH T st x j)) / (Real.sqrt T.t : ℂ) := by
              unfold stepFillU; dsimp only [b0]; rw [sub_div]
            rw [hbe, hdiff_H j j, norm_div, norm_neg, Complex.norm_of_nonneg (Real.sqrt_nonneg _), div_le_iff₀ (Real.sqrt_pos.mpr ht0)]
            calc _ ≤ ∑ δ ∈ cascadeDispBall T, ∑ δ' ∈ cascadeDispBall T,
                  ‖stepDispC T st x ξ ω' δ δ' - stepIdealC T st x ξ ω' δ δ'‖ * ‖tilePhysH T st j (x + δ)‖ * (C_pre * Real.sqrt T.t) :=
                (norm_sum_le _ _).trans (Finset.sum_le_sum fun δ _ => (norm_sum_le _ _).trans (Finset.sum_le_sum fun δ' _ => by
                  rw [norm_mul, norm_mul]; exact mul_le_mul_of_nonneg_left (han.2.1 (x + δ') j) (by positivity)))
              _ = _ := by simp_rw [Finset.mul_sum, Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
          calc ‖tilePhysH T st i j‖ * ‖tileDiagU T st j‖ * (‖d0 j‖ * ‖stepFillU T st x ξ ω' j - b0 j‖)
              ≤ ‖tilePhysH T st i j‖ * C_pre * (((C₀ / Real.sqrt T.t) * ‖tilePhysH T st i x‖ * ‖tilePhysH T st x j‖) *
                (C_pre * ∑ δ ∈ cascadeDispBall T, ∑ δ' ∈ cascadeDispBall T, ‖stepDispC T st x ξ ω' δ δ' - stepIdealC T st x ξ ω' δ δ'‖ * ‖tilePhysH T st j (x + δ)‖)) :=
                mul_le_mul (mul_le_mul_of_nonneg_left (hU_le_C j hjA) (norm_nonneg _)) (mul_le_mul hd0 hbdiff (norm_nonneg _) (by positivity)) (by positivity) (by positivity)
            _ = ∑ δ ∈ cascadeDispBall T, ∑ δ' ∈ cascadeDispBall T,
                ‖stepDispC T st x ξ ω' δ δ' - stepIdealC T st x ξ ω' δ δ'‖ * (C₀ * C_pre ^ 2 / Real.sqrt T.t) *
                ((‖tilePhysH T st i j‖ * ‖tilePhysH T st j (x + δ)‖) * (‖tilePhysH T st i x‖ * ‖tilePhysH T st x j‖)) := by
                simp_rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
            _ ≤ _ := Finset.sum_le_sum fun δ _ => Finset.sum_le_sum fun δ' _ =>
                mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (‖tilePhysH T st i j‖ * ‖tilePhysH T st j (x + δ)‖ - ‖tilePhysH T st i x‖ * ‖tilePhysH T st x j‖)]) (by positivity)
        · simp [tilePhysH, hjA]
      refine h1.trans_eq ?_; dsimp only [g4]; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun δ _ => ?_; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun δ' _ => Finset.sum_congr rfl fun j _ => by ring
    rw [hsplit]
    have habs4 : ∀ a b c d : ℝ, |a + b + c + d| ≤ |a| + |b| + |c| + |d| := fun a b c d =>
      (abs_add_le (a + b + c) d).trans (add_le_add ((abs_add_le (a + b) c).trans (add_le_add (abs_add_le a b) le_rfl)) le_rfl)
    have htot := (habs4 _ _ _ _).trans (add_le_add (add_le_add (add_le_add ht1 ht2) ht3) ht4)
    refine htot.trans_eq ?_
    simp_rw [mul_add, Finset.sum_add_distrib]
  · exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      mul_nonneg (norm_nonneg _) (add_nonneg (add_nonneg (add_nonneg (by positivity) (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => by positivity)))
        (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity)))
        (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => by positivity))))



/-- Non-ideal linear cascade error drift sum for `S_i` (`2 * ∑ 𝔼[|⟨h_i U, Z - Z0⟩|]`). -/
private lemma step_S_rem_lin_drift_le {A_pass C_pre : ℝ} {B_cap : ℕ} {T : TileConfig P H s l}
    (st0 : GlobalStageState H.L) (initSign : Torus3D H.L → Bool)
    {k : ℕ} (hk : k < T.numSlots) (hB : T.B_cap ≤ B_cap)
    {i : Torus3D H.L} (hi : i ∈ T.Q_test) (ω : TileOmega P H T)
    (hstop : (runTilePrefix T st0 initSign A_pass k ω).stopped = false)
    (hpre : TilePrestateCond P H T A_pass C_pre (runTilePrefix T st0 initSign A_pass k ω))
    (hsm : TileStepSmallParams P H T C_pre)
    (hMl_le1 : 4 * (C_pre + 1) * T.t ^ (Freedman.deltaPar / 2) ≤ 1)
    (hiA : i ∈ (runTilePrefix T st0 initSign A_pass k ω).curSt.activeSet) :
    let st := runTilePrefix T st0 initSign A_pass k ω
    let hlen := (runTilePrefix_remSlots_invariants T st0 initSign A_pass k ω).1 hstop hk.le
    let Srest := stepRestCoords T st0 initSign A_pass k hk ω
    let wt := fun u : (c : {c // c ∈ Srest}) → TileVal H.L T.numSlots T.U_phys (H.m - s) c.1 => ∏ c, (tileP T).margin c.1 (u c)
    let C_col := physColConst C_pre P.c_r P.C_r P.c_A P.C_A
    let C_op := physOpConst C_pre P.c_r P.C_r P.C_A
    let C_d := 2 + C_pre + P.C_r
    let C₀ := max ((C_d + 2 * ((C_pre + P.C_r) / P.c_A) * C_d ^ 2) / P.c_A) (slotGammaMaxConst P.C_r P.c_A)
    let C₁c := 4 * (C_pre + 1 + 2 * P.C_r) / P.c_A
    let K := 4 * (C₁c + C₁c ^ 2 + 2 * C₀ + 4 * C₀ ^ 2)
    let M5 : ℝ := (5 * ((B_cap + 1 : ℕ) : ℝ)) ^ 3
    ∑ idx : Fin (T.numSlots - k), (2⁻¹ : ℝ) * ∑ ξ : Bool, ∑ u, wt u *
      (let x := st.remSlots[idx.val]'(by rw [hlen]; exact idx.isLt); let ω' := stepOverride T st0 initSign A_pass k hk ω idx ξ u
       let d0 := fun j => (-(stepIdealC T st x ξ ω' 0 0)) * tilePhysH T st i x * tilePhysH T st x j
       let b0 := fun j => (-(stepIdealC T st x ξ ω' 0 0)) * tilePhysH T st j x * tilePhysH T st x j / (Real.sqrt T.t : ℂ)
       if i ∈ st.curSt.activeSet \ stepZdel T st x ω' then
         2 * |∑ j ∈ Finset.univ.erase i, (star (tilePhysH T st i j * tileDiagU T st j) *
           (TrialConc.defectVecInc (fun j => tilePhysH T st i j) (fun j => stepFillH T st x ξ ω' i j) (tileDiagU T st) (fun j => stepFillU T st x ξ ω' j) j -
            TrialConc.defectVecInc (fun j => tilePhysH T st i j) d0 (tileDiagU T st) b0 j)).re| else 0) ≤
      2 * K * (C_col * C_op * C_pre + C_pre * C_col ^ 4 + 2 * C₀ * C_pre ^ 2 * C_col ^ 4) * M5 ^ 10 * T.t ^ Freedman.deltaPar := by
  intro st hlen Srest wt C_col C_op C_d C₀ C₁c K M5
  have ht0 := T.t_pos; have ht1 := T.t_le_one; have hcr := P.hcr_pos; have hcA := P.hcA_pos
  have hCr : 0 < P.C_r := lt_of_lt_of_le hcr P.hcr_le; have hCA : 0 < P.C_A := lt_of_lt_of_le hcA P.hcA_le
  have hC0 : 0 < C_pre := lt_of_lt_of_le zero_lt_one hpre.hC_ge1
  have hCcol_pos := physColConst_pos hpre.hC_ge1 hcr P.hcr_le hcA P.hcA_le
  have hCop_pos := physOpConst_pos hpre.hC_ge1 hcr P.hcr_le hCA
  have hC0_nn : 0 ≤ C₀ := le_trans (by positivity) (le_max_left _ _)
  have hwt_nn : ∀ u, 0 ≤ wt u := fun u => Finset.prod_nonneg fun c _ => (tileP T).margin_nonneg c.1 (u c)
  have hnd : st.remSlots.Nodup := (runTilePrefix_remSlots_invariants T st0 initSign A_pass k ω).2
  have han := tilePrestate_physH_analytic_bounds hpre
  set m_ball : ℝ := (((2 * ((T.B_cap + 1) * T.R0) + 1) ^ 3 : ℕ) : ℝ)
  have hB_cast : ((T.B_cap + 1 : ℕ) : ℝ) ≤ ((B_cap + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ hB
  have hm_B : m_ball ≤ M5 * T.t ^ (-(3 * Freedman.uPar)) :=
    (m_ball_rpow_le T).trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (by push_cast at hB_cast ⊢; linarith) 3) (Real.rpow_nonneg ht0.le _))
  have hcb : ((cascadeDispBall T).card : ℝ) ≤ m_ball := by dsimp only [m_ball]; exact_mod_cast card_cascadeDispBall_le T
  have hM5_ge1 : (1 : ℝ) ≤ M5 := one_le_pow₀ (by have h1 : (1 : ℝ) ≤ ((B_cap + 1 : ℕ) : ℝ) := (by exact_mod_cast Nat.succ_pos B_cap); linarith)
  have hU_le_C : ∀ j ∈ st.curSt.activeSet, ‖tileDiagU T st j‖ ≤ C_pre := fun j hj => by
    have ha1 : T.t ^ Freedman.aStarPar ≤ 1 := Real.rpow_le_one ht0.le ht1 (by unfold Freedman.aStarPar Freedman.sPar; norm_num)
    exact (hpre.hU_cap j hj).trans (by nlinarith)
  have hSi_le1 : TrialUpdates.weightedDefectS (tilePhysH T st) (tileDiagU T st) i ≤ 1 := by
    have h1 := (hpre.hS_test i hi hiA).trans (tileConfig_rExp_bounds T).2.2.2.2
    nlinarith [hpre.hC_ge1, Real.rpow_nonneg ht0.le (Freedman.deltaPar / 2)]
  -- Define geometric weight `g(x, δ, δ')` so that per `(idx, ξ, u)` the error is `≤ ∑_{δ,δ'} ‖c - c_ideal‖ * g(x, δ, δ')`!
  let v_inner : Torus3D H.L → ℂ := fun y => ∑ j ∈ Finset.univ.erase i, star (tilePhysH T st i j) * tilePhysH T st y j * (‖tileDiagU T st j‖ ^ 2 : ℂ)
  let g1 : Torus3D H.L → Torus3D H.L → Torus3D H.L → ℝ := fun x δ δ' => ‖tilePhysH T st i (x + δ)‖ * ‖v_inner (x + δ')‖
  let g2 : Torus3D H.L → Torus3D H.L → Torus3D H.L → ℝ := fun x δ δ' =>
    (C_pre / Real.sqrt T.t) * ∑ j : Torus3D H.L, ‖tilePhysH T st i j‖ ^ 2 * ‖tilePhysH T st j (x + δ)‖ * ‖tilePhysH T st (x + δ') j‖
  let g3 : Torus3D H.L → Torus3D H.L → Torus3D H.L → ℝ := fun x δ δ' =>
    (C₀ * C_pre ^ 2 / Real.sqrt T.t) * ∑ a ∈ cascadeDispBall T, ∑ _b ∈ cascadeDispBall T,
      ∑ j : Torus3D H.L, (1 / 2 : ℝ) * (‖tilePhysH T st i j‖ ^ 2 * ‖tilePhysH T st j (x + a)‖ ^ 2 + ‖tilePhysH T st i (x + δ)‖ ^ 2 * ‖tilePhysH T st (x + δ') j‖ ^ 2)
  let g4 : Torus3D H.L → Torus3D H.L → Torus3D H.L → ℝ := fun x δ δ' =>
    (C₀ * C_pre ^ 2 / Real.sqrt T.t) * ∑ j : Torus3D H.L, (1 / 2 : ℝ) *
      (‖tilePhysH T st i j‖ ^ 2 * ‖tilePhysH T st j (x + δ)‖ ^ 2 + ‖tilePhysH T st i x‖ ^ 2 * ‖tilePhysH T st x j‖ ^ 2)
  have hpt := fun idx ξ u => step_S_rem_lin_pt_le (i := i) st0 initSign hk ω hstop hpre hsm idx ξ u
  have hslot : ∀ idx : Fin (T.numSlots - k), let x := st.remSlots[idx.val]'(by rw [hlen]; exact idx.isLt)
      (2⁻¹ : ℝ) * ∑ ξ : Bool, ∑ u, wt u * (2 * ∑ δ ∈ cascadeDispBall T, ∑ δ' ∈ cascadeDispBall T,
        ‖stepDispC T st x ξ (stepOverride T st0 initSign A_pass k hk ω idx ξ u) δ δ' -
          stepIdealC T st x ξ (stepOverride T st0 initSign A_pass k hk ω idx ξ u) δ δ'‖ * (g1 x δ δ' + g2 x δ δ' + g3 x δ δ' + g4 x δ δ')) ≤
      2 * K * m_ball ^ 6 * T.t ^ (1 - 4 * Freedman.aPar) * ∑ δ ∈ cascadeDispBall T, ∑ δ' ∈ cascadeDispBall T,
        (g1 x δ δ' + g2 x δ δ' + g3 x δ δ' + g4 x δ δ') := fun idx => by
    intro x; have hx_rem : x ∈ st.remSlots := List.getElem_mem _
    have hg_nn : ∀ δ δ', 0 ≤ g1 x δ δ' + g2 x δ δ' + g3 x δ δ' + g4 x δ δ' := fun δ δ' =>
      add_nonneg (add_nonneg (add_nonneg (by positivity) (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => by positivity)))
        (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity)))
        (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => by positivity))
    by_cases hx_act : x ∈ st.curSt.activeSet
    · have hper : ∀ ξ : Bool, ∑ u, wt u * (2 * ∑ δ ∈ cascadeDispBall T, ∑ δ' ∈ cascadeDispBall T,
          ‖stepDispC T st x ξ (stepOverride T st0 initSign A_pass k hk ω idx ξ u) δ δ' -
            stepIdealC T st x ξ (stepOverride T st0 initSign A_pass k hk ω idx ξ u) δ δ'‖ * (g1 x δ δ' + g2 x δ δ' + g3 x δ δ' + g4 x δ δ')) ≤
        2 * K * m_ball ^ 6 * T.t ^ (1 - 4 * Freedman.aPar) * ∑ δ ∈ cascadeDispBall T, ∑ δ' ∈ cascadeDispBall T,
          (g1 x δ δ' + g2 x δ δ' + g3 x δ δ' + g4 x δ δ') := fun ξ => by
        have hcm := tile_cascade_error_moments st0 initSign hk ω hstop hpre hsm.ht_small hsm.ht_U hsm.ht_aux hsm.ht_sec hsm.hlam_r hsm.hneum_casc hsm.hneum_ord hx_rem hx_act idx ξ
        have hreord : ∑ u, wt u * (2 * ∑ δ ∈ cascadeDispBall T, ∑ δ' ∈ cascadeDispBall T,
              ‖stepDispC T st x ξ (stepOverride T st0 initSign A_pass k hk ω idx ξ u) δ δ' -
                stepIdealC T st x ξ (stepOverride T st0 initSign A_pass k hk ω idx ξ u) δ δ'‖ * (g1 x δ δ' + g2 x δ δ' + g3 x δ δ' + g4 x δ δ')) =
            2 * ∑ δ ∈ cascadeDispBall T, ∑ δ' ∈ cascadeDispBall T,
              (∑ u, wt u * ‖stepDispC T st x ξ (stepOverride T st0 initSign A_pass k hk ω idx ξ u) δ δ' -
                stepIdealC T st x ξ (stepOverride T st0 initSign A_pass k hk ω idx ξ u) δ δ'‖) * (g1 x δ δ' + g2 x δ δ' + g3 x δ δ' + g4 x δ δ') := by
          simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun δ _ => ?_
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun δ' _ => ?_
          simp_rw [Finset.sum_mul, Finset.mul_sum]; exact Finset.sum_congr rfl fun u _ => by ring
        rw [hreord]
        have hrhs : 2 * K * m_ball ^ 6 * T.t ^ (1 - 4 * Freedman.aPar) * ∑ δ ∈ cascadeDispBall T, ∑ δ' ∈ cascadeDispBall T, (g1 x δ δ' + g2 x δ δ' + g3 x δ δ' + g4 x δ δ') =
            2 * ∑ δ ∈ cascadeDispBall T, ∑ δ' ∈ cascadeDispBall T, (K * m_ball ^ 6 * T.t ^ (1 - 4 * Freedman.aPar)) * (g1 x δ δ' + g2 x δ δ' + g3 x δ δ' + g4 x δ δ') := by
          simp_rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
        rw [hrhs]
        exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun δ _ => Finset.sum_le_sum fun δ' _ =>
          mul_le_mul_of_nonneg_right (hcm δ δ' δ δ').1 (hg_nn δ δ')) (by norm_num)
      have hs := Finset.sum_le_sum fun ξ (_ : ξ ∈ Finset.univ) => hper ξ
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_bool, nsmul_eq_mul, Nat.cast_ofNat] at hs
      have := mul_le_mul_of_nonneg_left hs (by norm_num : (0 : ℝ) ≤ 2⁻¹); linarith
    · have ht : (st.curSt.site x).kind = .terminal := by by_contra h; exact hx_act (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      simp_rw [show ∀ ξ u δ δ', stepDispC T st x ξ (stepOverride T st0 initSign A_pass k hk ω idx ξ u) δ δ' - stepIdealC T st x ξ (stepOverride T st0 initSign A_pass k hk ω idx ξ u) δ δ' = 0 from fun _ _ _ _ => by simp [stepDispC, stepIdealC, ht]]
      simp only [norm_zero, zero_mul, Finset.sum_const_zero, mul_zero]
      exact mul_nonneg (by positivity) (Finset.sum_nonneg fun δ _ => Finset.sum_nonneg fun δ' _ => hg_nn δ δ')
  have hg_sum : ∀ δ δ', ∑ x : Torus3D H.L, (g1 x δ δ' + g2 x δ δ' + g3 x δ δ' + g4 x δ δ') ≤ (C_col * C_op * C_pre + C_pre * C_col ^ 4 + (m_ball ^ 2 + 1) * C₀ * C_pre ^ 2 * C_col ^ 4) / Real.sqrt T.t := fun δ δ' => step_S_rem_lin_geom_sums_le hpre hi hiA hMl_le1 δ δ'
  have hsum1 := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin (T.numSlots - k)))) fun idx _ => (mul_le_mul_of_nonneg_left (Finset.sum_le_sum (s := (Finset.univ : Finset Bool)) fun ξ _ => Finset.sum_le_sum (s := Finset.univ) fun u _ =>
    mul_le_mul_of_nonneg_left (hpt idx ξ u) (hwt_nn u)) (by norm_num : (0 : ℝ) ≤ 2⁻¹)).trans (hslot idx)
  refine hsum1.trans ?_
  rw [sum_remSlots_idx_eq st.remSlots hnd hlen (fun x => 2 * K * m_ball ^ 6 * T.t ^ (1 - 4 * Freedman.aPar) *
    ∑ δ ∈ cascadeDispBall T, ∑ δ' ∈ cascadeDispBall T, (g1 x δ δ' + g2 x δ δ' + g3 x δ δ' + g4 x δ δ'))]
  refine (Finset.sum_le_univ_sum_of_nonneg fun x => mul_nonneg (by positivity) (Finset.sum_nonneg fun δ _ => Finset.sum_nonneg fun δ' _ =>
    add_nonneg (add_nonneg (add_nonneg (by positivity) (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => by positivity)))
      (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity)))
      (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => by positivity)))).trans ?_
  rw [← Finset.mul_sum, Finset.sum_comm]
  have hm_ge1 : (1 : ℝ) ≤ m_ball := by dsimp only [m_ball]; exact_mod_cast Nat.one_le_pow 3 _ (by omega)
  have hm2_ge1 : (1 : ℝ) ≤ m_ball ^ 2 := one_le_pow₀ hm_ge1
  have htot_g : ∑ δ ∈ cascadeDispBall T, ∑ x : Torus3D H.L, ∑ δ' ∈ cascadeDispBall T, (g1 x δ δ' + g2 x δ δ' + g3 x δ δ' + g4 x δ δ') ≤
      m_ball ^ 4 * ((C_col * C_op * C_pre + C_pre * C_col ^ 4 + 2 * C₀ * C_pre ^ 2 * C_col ^ 4) / Real.sqrt T.t) := by
    have hinner : (C_col * C_op * C_pre + C_pre * C_col ^ 4 + (m_ball ^ 2 + 1) * C₀ * C_pre ^ 2 * C_col ^ 4) / Real.sqrt T.t ≤
        m_ball ^ 2 * ((C_col * C_op * C_pre + C_pre * C_col ^ 4 + 2 * C₀ * C_pre ^ 2 * C_col ^ 4) / Real.sqrt T.t) := by
      rw [← mul_div_assoc]; refine div_le_div_of_nonneg_right ?_ (Real.sqrt_nonneg _)
      nlinarith [show 0 ≤ C_col * C_op * C_pre by positivity, show 0 ≤ C_pre * C_col ^ 4 by positivity, show 0 ≤ C₀ * C_pre ^ 2 * C_col ^ 4 by positivity]
    calc _ = ∑ δ ∈ cascadeDispBall T, ∑ δ' ∈ cascadeDispBall T, ∑ x : Torus3D H.L, (g1 x δ δ' + g2 x δ δ' + g3 x δ δ' + g4 x δ δ') :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ ≤ ∑ δ ∈ cascadeDispBall T, ∑ δ' ∈ cascadeDispBall T, m_ball ^ 2 * ((C_col * C_op * C_pre + C_pre * C_col ^ 4 + 2 * C₀ * C_pre ^ 2 * C_col ^ 4) / Real.sqrt T.t) :=
          Finset.sum_le_sum fun δ _ => Finset.sum_le_sum fun δ' _ => (hg_sum δ δ').trans hinner
      _ = ((cascadeDispBall T).card : ℝ) * (((cascadeDispBall T).card : ℝ) * (m_ball ^ 2 * ((C_col * C_op * C_pre + C_pre * C_col ^ 4 + 2 * C₀ * C_pre ^ 2 * C_col ^ 4) / Real.sqrt T.t))) := by
          simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ m_ball * (m_ball * (m_ball ^ 2 * ((C_col * C_op * C_pre + C_pre * C_col ^ 4 + 2 * C₀ * C_pre ^ 2 * C_col ^ 4) / Real.sqrt T.t))) :=
          mul_le_mul hcb (mul_le_mul hcb le_rfl (by positivity) (by positivity)) (by positivity) (by positivity)
      _ = _ := by ring
  have hm10 : m_ball ^ 10 ≤ M5 ^ 10 * T.t ^ (-(30 * Freedman.uPar)) := by
    have h := pow_le_pow_left₀ (by positivity) hm_B 10
    rw [mul_pow, ← Real.rpow_natCast (T.t ^ (-(3 * Freedman.uPar))) 10, ← Real.rpow_mul ht0.le] at h; convert h using 3; push_cast; ring
  have hpow : T.t ^ (-(30 * Freedman.uPar)) * (T.t ^ (1 - 4 * Freedman.aPar) / Real.sqrt T.t) ≤ T.t ^ Freedman.deltaPar := by
    rw [Real.sqrt_eq_rpow, div_eq_mul_inv, ← Real.rpow_neg ht0.le, ← Real.rpow_add ht0, ← Real.rpow_add ht0]
    exact Real.rpow_le_rpow_of_exponent_ge ht0 ht1 (by unfold Freedman.uPar Freedman.aPar Freedman.deltaPar; norm_num)
  calc _ ≤ (2 * K * m_ball ^ 6 * T.t ^ (1 - 4 * Freedman.aPar)) * (m_ball ^ 4 * ((C_col * C_op * C_pre + C_pre * C_col ^ 4 + 2 * C₀ * C_pre ^ 2 * C_col ^ 4) / Real.sqrt T.t)) :=
        mul_le_mul_of_nonneg_left htot_g (by positivity)
    _ = 2 * K * (C_col * C_op * C_pre + C_pre * C_col ^ 4 + 2 * C₀ * C_pre ^ 2 * C_col ^ 4) * m_ball ^ 10 * (T.t ^ (1 - 4 * Freedman.aPar) / Real.sqrt T.t) := by ring
    _ ≤ 2 * K * (C_col * C_op * C_pre + C_pre * C_col ^ 4 + 2 * C₀ * C_pre ^ 2 * C_col ^ 4) * (M5 ^ 10 * T.t ^ (-(30 * Freedman.uPar))) * (T.t ^ (1 - 4 * Freedman.aPar) / Real.sqrt T.t) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm10 (by positivity)) (by positivity)
    _ = 2 * K * (C_col * C_op * C_pre + C_pre * C_col ^ 4 + 2 * C₀ * C_pre ^ 2 * C_col ^ 4) * M5 ^ 10 * (T.t ^ (-(30 * Freedman.uPar)) * (T.t ^ (1 - 4 * Freedman.aPar) / Real.sqrt T.t)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hpow (by positivity)

/-- Expected close-deletion indicator sum bound for `S_i` (`step_S_mean_sum_le`). -/
private lemma step_S_del_prob_sum_le {A_pass : ℝ} {B_cap : ℕ} {T : TileConfig P H s l}
    (st0 : GlobalStageState H.L) (initSign : Torus3D H.L → Bool)
    {k : ℕ} (hk : k < T.numSlots) (hB : T.B_cap ≤ B_cap)
    {i : Torus3D H.L} (ω : TileOmega P H T)
    (hstop : (runTilePrefix T st0 initSign A_pass k ω).stopped = false)
    (cD : ℝ) (hcD : 0 ≤ cD) :
    let st := runTilePrefix T st0 initSign A_pass k ω
    have hlen : st.remSlots.length = T.numSlots - k := (runTilePrefix_remSlots_invariants T st0 initSign A_pass k ω).1 hstop hk.le
    let Srest := stepRestCoords T st0 initSign A_pass k hk ω
    let wt := fun u : (c : {c // c ∈ Srest}) → TileVal H.L T.numSlots T.U_phys (H.m - s) c.1 => ∏ c, (tileP T).margin c.1 (u c)
    ∑ idx : Fin (T.numSlots - k), (2⁻¹ : ℝ) * ∑ ξ : Bool, ∑ u, wt u *
        (let x := st.remSlots[idx.val]'(by rw [hlen]; exact idx.isLt); let ω' := stepOverride T st0 initSign A_pass k hk ω idx ξ u
         if (stepZdel T st x ω').Nonempty ∧ ResetGeom.torusLinfDist H.L i x ≤ (T.B_cap + 1) * T.R0 then cD else 0) ≤
      2 * (5 * ((B_cap + 1 : ℕ) : ℝ)) ^ 3 * cD * T.t ^ Freedman.deltaPar := by
  intro st hlen Srest wt
  have ht0 := T.t_pos; have ht1 := T.t_le_one
  have hwt_nn : ∀ u, 0 ≤ wt u := fun u => Finset.prod_nonneg fun c _ => (tileP T).margin_nonneg c.1 (u c)
  have hnd : st.remSlots.Nodup := (runTilePrefix_remSlots_invariants T st0 initSign A_pass k ω).2
  set m_ball : ℝ := (((2 * ((T.B_cap + 1) * T.R0) + 1) ^ 3 : ℕ) : ℝ)
  set M5 : ℝ := (5 * ((B_cap + 1 : ℕ) : ℝ)) ^ 3
  have hB_cast : ((T.B_cap + 1 : ℕ) : ℝ) ≤ ((B_cap + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ hB
  have hm_B : m_ball ≤ M5 * T.t ^ (-(3 * Freedman.uPar)) :=
    (m_ball_rpow_le T).trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (by push_cast at hB_cast ⊢; linarith) 3) (Real.rpow_nonneg ht0.le _))
  have hslot : ∀ idx : Fin (T.numSlots - k), let x := st.remSlots[idx.val]'(by rw [hlen]; exact idx.isLt)
      (2⁻¹ : ℝ) * ∑ ξ : Bool, ∑ u, wt u *
        (if (stepZdel T st x (stepOverride T st0 initSign A_pass k hk ω idx ξ u)).Nonempty ∧ ResetGeom.torusLinfDist H.L i x ≤ (T.B_cap + 1) * T.R0 then cD else 0) ≤
      if ResetGeom.torusLinfDist H.L i x ≤ (T.B_cap + 1) * T.R0 then (2 * T.t ^ (1 - 2 * Freedman.aPar)) * cD else 0 := fun idx => by
    intro x; have hx_rem : x ∈ st.remSlots := List.getElem_mem _
    by_cases hdist : ResetGeom.torusLinfDist H.L i x ≤ (T.B_cap + 1) * T.R0
    · rw [ite_eq_left hdist]
      have hper : ∀ ξ : Bool, ∑ u, wt u * (if (stepZdel T st x (stepOverride T st0 initSign A_pass k hk ω idx ξ u)).Nonempty ∧ ResetGeom.torusLinfDist H.L i x ≤ (T.B_cap + 1) * T.R0 then cD else 0) ≤
          (2 * T.t ^ (1 - 2 * Freedman.aPar)) * cD := fun ξ => by
        by_cases hx_act : x ∈ st.curSt.activeSet
        · have heq : ∑ u, wt u * (if (stepZdel T st x (stepOverride T st0 initSign A_pass k hk ω idx ξ u)).Nonempty ∧ ResetGeom.torusLinfDist H.L i x ≤ (T.B_cap + 1) * T.R0 then cD else 0) =
              (∑ u ∈ Finset.univ.filter (fun u => (stepZdel T st x (stepOverride T st0 initSign A_pass k hk ω idx ξ u)).Nonempty), wt u) * cD := by
            rw [Finset.sum_mul, Finset.sum_filter]; exact Finset.sum_congr rfl fun u _ => by simp [hdist]
          rw [heq]; exact mul_le_mul_of_nonneg_right (prob_stepZdel_nonempty_le T st0 initSign A_pass hk ω hstop hx_rem hx_act idx ξ) hcD
        · have ht : (st.curSt.site x).kind = .terminal := by by_contra h; exact hx_act (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
          have hz : ∀ u, stepZdel T st x (stepOverride T st0 initSign A_pass k hk ω idx ξ u) = ∅ := fun _ => by unfold stepZdel; simp [ht]
          simp_rw [hz]; simp; positivity
      have hs := Finset.sum_le_sum fun ξ (_ : ξ ∈ Finset.univ) => hper ξ
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_bool, nsmul_eq_mul, Nat.cast_ofNat] at hs
      exact (mul_le_mul_of_nonneg_left hs (by norm_num : (0 : ℝ) ≤ 2⁻¹)).trans_eq (by ring)
    · rw [ite_eq_right hdist]; simp [hdist]
  refine (Finset.sum_le_sum fun idx _ => hslot idx).trans ?_
  rw [sum_remSlots_idx_eq st.remSlots hnd hlen (fun x => if ResetGeom.torusLinfDist H.L i x ≤ (T.B_cap + 1) * T.R0 then (2 * T.t ^ (1 - 2 * Freedman.aPar)) * cD else 0)]
  refine (Finset.sum_le_univ_sum_of_nonneg fun _ => by split_ifs <;> positivity).trans ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hcard : ((Finset.univ.filter fun x : Torus3D H.L => ResetGeom.torusLinfDist H.L i x ≤ (T.B_cap + 1) * T.R0).card : ℝ) ≤ m_ball := by
    dsimp only [m_ball]; exact_mod_cast card_torusLinfBall_le H.L i ((T.B_cap + 1) * T.R0)
  have hpow : T.t ^ (-(3 * Freedman.uPar)) * T.t ^ (1 - 2 * Freedman.aPar) ≤ T.t ^ Freedman.deltaPar := by
    rw [← Real.rpow_add ht0]; exact Real.rpow_le_rpow_of_exponent_ge ht0 ht1 (by unfold Freedman.uPar Freedman.aPar Freedman.deltaPar; norm_num)
  calc _ ≤ (M5 * T.t ^ (-(3 * Freedman.uPar))) * ((2 * T.t ^ (1 - 2 * Freedman.aPar)) * cD) := mul_le_mul_of_nonneg_right (hcard.trans hm_B) (by positivity)
    _ = 2 * M5 * cD * (T.t ^ (-(3 * Freedman.uPar)) * T.t ^ (1 - 2 * Freedman.aPar)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hpow (by positivity)

/-- Factored pointwise one-sided `ΔS_i` decomposition for `step_S_mean_sum_le`. -/
private lemma step_S_mean_pt_le {A_pass C_pre : ℝ} {T : TileConfig P H s l}
    (st0 : GlobalStageState H.L) (initSign : Torus3D H.L → Bool)
    {k : ℕ} (hk : k < T.numSlots) {i : Torus3D H.L} (hi : i ∈ T.Q_test) (ω : TileOmega P H T)
    (hstop : (runTilePrefix T st0 initSign A_pass k ω).stopped = false)
    (hpre : TilePrestateCond P H T A_pass C_pre (runTilePrefix T st0 initSign A_pass k ω))
    (hsm : TileStepSmallParams P H T C_pre)
    (hMl_le1 : 4 * (C_pre + 1) * T.t ^ (Freedman.deltaPar / 2) ≤ 1)
    (hiA : i ∈ (runTilePrefix T st0 initSign A_pass k ω).curSt.activeSet)
    (idx : Fin (T.numSlots - k)) (ξ : Bool)
    (u : (c : {c // c ∈ stepRestCoords T st0 initSign A_pass k hk ω}) → TileVal H.L T.numSlots T.U_phys (H.m - s) c.1) :
    let st := runTilePrefix T st0 initSign A_pass k ω
    have hlen : st.remSlots.length = T.numSlots - k := (runTilePrefix_remSlots_invariants T st0 initSign A_pass k ω).1 hstop hk.le
    let C_col := physColConst C_pre P.c_r P.C_r P.c_A P.C_A
    let C_gm := slotGammaMaxConst P.C_r P.c_A
    let C_Z0 := 3 * (C_gm ^ 2 * C_pre ^ 4 * C_col ^ 2 + C_gm ^ 2 * C_pre ^ 4 * C_col ^ 2 + C_gm ^ 4 * C_pre ^ 6 * C_col ^ 2)
    let x := st.remSlots[idx.val]'(by rw [hlen]; exact idx.isLt)
    let ω' := stepOverride T st0 initSign A_pass k hk ω idx ξ u
    let d0 := fun j => (-(stepIdealC T st x ξ ω' 0 0)) * tilePhysH T st i x * tilePhysH T st x j
    let b0 := fun j => (-(stepIdealC T st x ξ ω' 0 0)) * tilePhysH T st j x * tilePhysH T st x j / (Real.sqrt T.t : ℂ)
    let Z := TrialConc.defectVecInc (fun j => tilePhysH T st i j) (fun j => stepFillH T st x ξ ω' i j) (tileDiagU T st) (fun j => stepFillU T st x ξ ω' j)
    let Z0 := TrialConc.defectVecInc (fun j => tilePhysH T st i j) d0 (tileDiagU T st) b0
    (runTilePrefix T st0 initSign A_pass (k + 1) ω').recS i - (runTilePrefix T st0 initSign A_pass k ω').recS i ≤
      (2 * ∑ j ∈ Finset.univ.erase i, (star (tilePhysH T st i j * tileDiagU T st j) * Z0 j).re + ∑ j ∈ Finset.univ.erase i, ‖Z0 j‖ ^ 2) +
      (if i ∈ st.curSt.activeSet \ stepZdel T st x ω' then
        2 * |∑ j ∈ Finset.univ.erase i, (star (tilePhysH T st i j * tileDiagU T st j) * (Z j - Z0 j)).re| else 0) +
      (2 * Real.sqrt (∑ j ∈ Finset.univ.erase i, ‖Z0 j‖ ^ 2) *
        Real.sqrt (if i ∈ st.curSt.activeSet \ stepZdel T st x ω' then ∑ j : Torus3D H.L, ‖Z j - Z0 j‖ ^ 2 else 0)) +
      (if i ∈ st.curSt.activeSet \ stepZdel T st x ω' then ∑ j : Torus3D H.L, ‖Z j - Z0 j‖ ^ 2 else 0) +
      (if (stepZdel T st x ω').Nonempty ∧ ResetGeom.torusLinfDist H.L i x ≤ (T.B_cap + 1) * T.R0 then
        2 * Real.sqrt C_Z0 + C_Z0 else 0) := by
  intro st hlen C_col C_gm C_Z0
  have ht0 := T.t_pos; have ht1 := T.t_le_one; have hcr := P.hcr_pos; have hcA := P.hcA_pos
  have hC0 : 0 < C_pre := lt_of_lt_of_le zero_lt_one hpre.hC_ge1
  have hgm_nn : 0 ≤ C_gm := le_trans (by norm_num) (le_max_left _ _)
  have han := tilePrestate_physH_analytic_bounds hpre
  have hSi_le1 : TrialUpdates.weightedDefectS (tilePhysH T st) (tileDiagU T st) i ≤ 1 := by
    have h1 := (hpre.hS_test i hi hiA).trans (tileConfig_rExp_bounds T).2.2.2.2
    nlinarith [hpre.hC_ge1, Real.rpow_nonneg ht0.le (Freedman.deltaPar / 2)]
  intro x ω' d0 b0 Z Z0
  have hdec := stepTileExec_step_decomp st0 initSign hk ω hstop hpre hsm idx ξ u
  have hpref := (runTilePrefix_stepOverride_eq T st0 initSign A_pass hk ω idx ξ u).1
  have hΔeq : (runTilePrefix T st0 initSign A_pass (k + 1) ω').recS i - (runTilePrefix T st0 initSign A_pass k ω').recS i =
      if i ∈ st.curSt.activeSet \ stepZdel T st x ω' then
      (∑ j ∈ Finset.univ.erase i, (‖(tilePhysH T st i j + stepFillH T st x ξ ω' i j) * (tileDiagU T st j + stepFillU T st x ξ ω' j)‖ ^ 2 -
        ‖tilePhysH T st i j * tileDiagU T st j‖ ^ 2)) -
      ∑ j ∈ stepZdel T st x ω', ‖(tilePhysH T st i j + stepFillH T st x ξ ω' i j) * (tileDiagU T st j + stepFillU T st x ξ ω' j)‖ ^ 2 else 0 := by
    rw [hpref, hdec.2.2.2.2.2.2.1 i, hdec.1]
  rw [hΔeq]
  by_cases hsurv : i ∈ st.curSt.activeSet \ stepZdel T st x ω'
  · rw [ite_eq_left hsurv, ite_eq_left hsurv, ite_eq_left hsurv]
    have hwd := TrialConc.weightedDefectStep_eq (fun j => tilePhysH T st i j) (fun j => stepFillH T st x ξ ω' i j)
      (tileDiagU T st) (fun j => stepFillU T st x ξ ω' j) i
    rw [Finset.sum_sub_distrib, hwd]
    have hV_nn : 0 ≤ ∑ j ∈ stepZdel T st x ω', ‖(tilePhysH T st i j + stepFillH T st x ξ ω' i j) * (tileDiagU T st j + stepFillU T st x ξ ω' j)‖ ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hlin_d : ∑ j ∈ Finset.univ.erase i, (star (tilePhysH T st i j * tileDiagU T st j) * Z j).re -
        ∑ j ∈ Finset.univ.erase i, (star (tilePhysH T st i j * tileDiagU T st j) * Z0 j).re ≤
        |∑ j ∈ Finset.univ.erase i, (star (tilePhysH T st i j * tileDiagU T st j) * (Z j - Z0 j)).re| := by
      rw [← Finset.sum_sub_distrib]
      have heq : ∑ j ∈ Finset.univ.erase i, ((star (tilePhysH T st i j * tileDiagU T st j) * Z j).re - (star (tilePhysH T st i j * tileDiagU T st j) * Z0 j).re) =
          ∑ j ∈ Finset.univ.erase i, (star (tilePhysH T st i j * tileDiagU T st j) * (Z j - Z0 j)).re :=
        Finset.sum_congr rfl fun j _ => by rw [mul_sub, Complex.sub_re]
      rw [heq]; exact le_abs_self _
    have hsq_d : ∑ j ∈ Finset.univ.erase i, ‖Z j‖ ^ 2 - ∑ j ∈ Finset.univ.erase i, ‖Z0 j‖ ^ 2 ≤
        2 * Real.sqrt (∑ j ∈ Finset.univ.erase i, ‖Z0 j‖ ^ 2) * Real.sqrt (∑ j : Torus3D H.L, ‖Z j - Z0 j‖ ^ 2) +
          ∑ j : Torus3D H.L, ‖Z j - Z0 j‖ ^ 2 := by
      have h1 : ∑ j ∈ Finset.univ.erase i, ‖Z j‖ ^ 2 - ∑ j ∈ Finset.univ.erase i, ‖Z0 j‖ ^ 2 ≤
          2 * ∑ j ∈ Finset.univ.erase i, ‖Z0 j‖ * ‖Z j - Z0 j‖ + ∑ j ∈ Finset.univ.erase i, ‖Z j - Z0 j‖ ^ 2 := by
        rw [← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun j _ => ?_
        have htri : ‖Z j‖ ≤ ‖Z0 j‖ + ‖Z j - Z0 j‖ := by simpa [add_sub_cancel] using norm_add_le (Z0 j) (Z j - Z0 j)
        have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2; nlinarith
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ.erase i) (fun j => ‖Z0 j‖) (fun j => ‖Z j - Z0 j‖)
      have h2 : ∑ j ∈ Finset.univ.erase i, ‖Z0 j‖ * ‖Z j - Z0 j‖ ≤
          Real.sqrt (∑ j ∈ Finset.univ.erase i, ‖Z0 j‖ ^ 2) * Real.sqrt (∑ j : Torus3D H.L, ‖Z j - Z0 j‖ ^ 2) := by
        refine le_of_sq_le_sq ?_ (by positivity)
        rw [mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _), Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
        exact hcs.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _))
      have h3 := Finset.sum_le_univ_sum_of_nonneg (s := Finset.univ.erase i) (f := fun j => ‖Z j - Z0 j‖ ^ 2) (fun _ => sq_nonneg _)
      linarith
    have hdel_nn : 0 ≤ if (stepZdel T st x ω').Nonempty ∧ ResetGeom.torusLinfDist H.L i x ≤ (T.B_cap + 1) * T.R0 then 2 * Real.sqrt C_Z0 + C_Z0 else 0 := by
      split_ifs <;> positivity
    linarith
  · rw [ite_eq_right hsurv, ite_eq_right hsurv, ite_eq_right hsurv]
    have hiZ : i ∈ stepZdel T st x ω' := by by_contra h; exact hsurv (Finset.mem_sdiff.mpr ⟨hiA, h⟩)
    have hcond : (stepZdel T st x ω').Nonempty ∧ ResetGeom.torusLinfDist H.L i x ≤ (T.B_cap + 1) * T.R0 :=
      ⟨⟨i, hiZ⟩, by rw [torusLinfDist_symm]; exact hdec.2.2.1 i hiZ⟩
    rw [ite_eq_left hcond]; simp only [Real.sqrt_zero, mul_zero, add_zero]
    have hx_rem : x ∈ st.remSlots := List.getElem_mem _
    have hZ0_bd : ∑ j ∈ Finset.univ.erase i, ‖Z0 j‖ ^ 2 ≤ C_Z0 := by
      by_cases hx_act : x ∈ st.curSt.activeSet
      · have hx_nt : (st.curSt.site x).kind ≠ .terminal := (Finset.mem_filter.mp hx_act).2
        have hslot := tile_single_slot_gamma_and_c_moments hpre hsm.ht_small hsm.ht_U hsm.ht_aux hsm.ht_sec hsm.hlam_r hx_rem hx_act
        have hγ : ‖slotGamma T st x ξ (omegaNextFlip T ω' x)‖ ≤ C_gm :=
          (hslot.2.2.2.2.2.2.2.2.2.2.2.1 ξ (omegaNextFlip T ω' x)).trans (by simpa using mul_le_mul_of_nonneg_left (lam_le_one H) hgm_nn)
        have hd0_le : ∀ j, ‖d0 j‖ ≤ C_gm * C_pre * ‖tilePhysH T st x j‖ := fun j => by
          dsimp only [d0]; unfold stepIdealC; simp only [hx_nt, and_self, ↓reduceIte]
          rw [norm_mul, norm_mul, norm_neg, norm_div, Complex.norm_of_nonneg (Real.sqrt_nonneg _)]
          exact (mul_le_mul_of_nonneg_right (mul_le_mul (div_le_div_of_nonneg_right hγ (Real.sqrt_nonneg _)) (han.2.1 i x) (norm_nonneg _) (by positivity)) (norm_nonneg _)).trans_eq
            (by field_simp [(Real.sqrt_pos.mpr ht0).ne'])
        have hb0_le : ∀ j, ‖b0 j‖ ≤ C_gm * C_pre ^ 2 := fun j => by
          dsimp only [b0]; unfold stepIdealC; simp only [hx_nt, and_self, ↓reduceIte]
          simp only [norm_div, norm_mul, norm_neg, Complex.norm_of_nonneg (Real.sqrt_nonneg _)]
          exact (div_le_div_of_nonneg_right (mul_le_mul (mul_le_mul (div_le_div_of_nonneg_right hγ (Real.sqrt_nonneg _)) (han.2.1 j x) (norm_nonneg _) (by positivity)) (han.2.1 x j) (norm_nonneg _) (by positivity)) (Real.sqrt_nonneg _)).trans_eq
            (by field_simp [(Real.sqrt_pos.mpr ht0).ne'])
        have h3sq : ∀ a b c : ℂ, ‖a + b + c‖ ^ 2 ≤ 3 * ‖a‖ ^ 2 + 3 * ‖b‖ ^ 2 + 3 * ‖c‖ ^ 2 := fun a b c => by
          have h1 := (norm_add_le (a + b) c).trans (add_le_add (norm_add_le a b) le_rfl)
          have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
          nlinarith [sq_nonneg (‖a‖ - ‖b‖), sq_nonneg (‖a‖ - ‖c‖), sq_nonneg (‖b‖ - ‖c‖)]
        have hU_C : ∀ j ∈ st.curSt.activeSet, ‖tileDiagU T st j‖ ≤ C_pre := fun j hj => by
          have ha1 : T.t ^ Freedman.aStarPar ≤ 1 := Real.rpow_le_one ht0.le ht1 (by unfold Freedman.aStarPar Freedman.sPar; norm_num)
          exact (hpre.hU_cap j hj).trans (by nlinarith)
        refine (Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _).trans ((Finset.sum_le_sum fun j _ => h3sq _ _ _).trans ?_)
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
        have ha : ∑ j : Torus3D H.L, ‖d0 j * tileDiagU T st j‖ ^ 2 ≤ C_gm ^ 2 * C_pre ^ 4 * C_col ^ 2 := by
          calc _ ≤ ∑ j : Torus3D H.L, C_gm ^ 2 * C_pre ^ 4 * ‖tilePhysH T st x j‖ ^ 2 := Finset.sum_le_sum fun j _ => by
                by_cases hjA : j ∈ st.curSt.activeSet
                · rw [norm_mul, mul_pow]
                  have h1 := pow_le_pow_left₀ (norm_nonneg _) (hd0_le j) 2; have h2 := pow_le_pow_left₀ (norm_nonneg _) (hU_C j hjA) 2
                  exact (mul_le_mul h1 h2 (sq_nonneg _) (by positivity)).trans_eq (by ring)
                · simp [d0, tilePhysH, hjA]
            _ = C_gm ^ 2 * C_pre ^ 4 * ∑ j, ‖tilePhysH T st x j‖ ^ 2 := (Finset.mul_sum _ _ _).symm
            _ ≤ _ := mul_le_mul_of_nonneg_left (han.2.2.1 x) (by positivity)
        have hb : ∑ j : Torus3D H.L, ‖tilePhysH T st i j * b0 j‖ ^ 2 ≤ C_gm ^ 2 * C_pre ^ 4 * C_col ^ 2 := by
          calc _ ≤ ∑ j : Torus3D H.L, C_gm ^ 2 * C_pre ^ 4 * ‖tilePhysH T st i j‖ ^ 2 := Finset.sum_le_sum fun j _ => by
                rw [norm_mul, mul_pow]; exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hb0_le j) 2) (sq_nonneg _)).trans_eq (by ring)
            _ = C_gm ^ 2 * C_pre ^ 4 * ∑ j, ‖tilePhysH T st i j‖ ^ 2 := (Finset.mul_sum _ _ _).symm
            _ ≤ _ := mul_le_mul_of_nonneg_left (han.2.2.1 i) (by positivity)
        have hc : ∑ j : Torus3D H.L, ‖d0 j * b0 j‖ ^ 2 ≤ C_gm ^ 4 * C_pre ^ 6 * C_col ^ 2 := by
          calc _ ≤ ∑ j : Torus3D H.L, C_gm ^ 4 * C_pre ^ 6 * ‖tilePhysH T st x j‖ ^ 2 := Finset.sum_le_sum fun j _ => by
                rw [norm_mul, mul_pow]
                exact (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (hd0_le j) 2) (pow_le_pow_left₀ (norm_nonneg _) (hb0_le j) 2) (sq_nonneg _) (by positivity)).trans_eq (by ring)
            _ = C_gm ^ 4 * C_pre ^ 6 * ∑ j, ‖tilePhysH T st x j‖ ^ 2 := (Finset.mul_sum _ _ _).symm
            _ ≤ _ := mul_le_mul_of_nonneg_left (han.2.2.1 x) (by positivity)
        dsimp only [C_Z0]; linarith
      · have ht : (st.curSt.site x).kind = .terminal := by by_contra h; exact hx_act (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
        have hd00 : ∀ j, d0 j = 0 := fun _ => by simp [d0, stepIdealC, ht]
        have hb00 : ∀ j, b0 j = 0 := fun _ => by simp [b0, stepIdealC, ht]
        simp [Z0, TrialConc.defectVecInc, hd00, hb00]; positivity
    have hlin_Z0 : |2 * ∑ j ∈ Finset.univ.erase i, (star (tilePhysH T st i j * tileDiagU T st j) * Z0 j).re| ≤ 2 * Real.sqrt C_Z0 := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      have h1 : |∑ j ∈ Finset.univ.erase i, (star (tilePhysH T st i j * tileDiagU T st j) * Z0 j).re| ≤
          ∑ j ∈ Finset.univ.erase i, ‖tilePhysH T st i j * tileDiagU T st j‖ * ‖Z0 j‖ :=
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => (Complex.abs_re_le_norm _).trans (by rw [norm_mul, norm_star]))
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ.erase i) (fun j => ‖tilePhysH T st i j * tileDiagU T st j‖) (fun j => ‖Z0 j‖)
      have hCZ0_nn : 0 ≤ C_Z0 := by dsimp only [C_Z0]; positivity
      have hle : ∑ j ∈ Finset.univ.erase i, ‖tilePhysH T st i j * tileDiagU T st j‖ * ‖Z0 j‖ ≤ Real.sqrt C_Z0 := by
        refine le_of_sq_le_sq ?_ (Real.sqrt_nonneg _)
        rw [Real.sq_sqrt hCZ0_nn]
        rw [show ∑ j ∈ Finset.univ.erase i, ‖tilePhysH T st i j * tileDiagU T st j‖ ^ 2 = TrialUpdates.weightedDefectS (tilePhysH T st) (tileDiagU T st) i from (weightedDefectS_eq_erase ..).symm] at hcs
        exact hcs.trans ((mul_le_mul hSi_le1 hZ0_bd (Finset.sum_nonneg fun _ _ => sq_nonneg _) zero_le_one).trans_eq (one_mul _))
      linarith [h1.trans hle]
    have hneg : -(2 * ∑ j ∈ Finset.univ.erase i, (star (tilePhysH T st i j * tileDiagU T st j) * Z0 j).re) ≤ 2 * Real.sqrt C_Z0 :=
      (neg_le_abs _).trans hlin_Z0
    have hZ0_nn : 0 ≤ ∑ j ∈ Finset.univ.erase i, ‖Z0 j‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hCZ0_nn : 0 ≤ C_Z0 := by dsimp only [C_Z0]; positivity
    linarith [hCZ0_nn]

/-- Factored Cauchy-Schwarz cross term for `step_S_mean_sum_le`. -/
private lemma step_S_mean_cross_sum_le {A_pass C_pre : ℝ} {B_cap : ℕ} {T : TileConfig P H s l}
    (st0 : GlobalStageState H.L) (initSign : Torus3D H.L → Bool)
    {k : ℕ} (hk : k < T.numSlots) {i : Torus3D H.L} (ω : TileOmega P H T)
    (hstop : (runTilePrefix T st0 initSign A_pass k ω).stopped = false)
    (hpre : TilePrestateCond P H T A_pass C_pre (runTilePrefix T st0 initSign A_pass k ω))
    (hMl_nn : 0 ≤ runningMaxS T st0 initSign A_pass C_pre k ω)
    (hMl_le1 : runningMaxS T st0 initSign A_pass C_pre k ω ≤ 1)
    (hZ0_sum :
      let st := runTilePrefix T st0 initSign A_pass k ω
      let hlen := (runTilePrefix_remSlots_invariants T st0 initSign A_pass k ω).1 hstop hk.le
      let Srest := stepRestCoords T st0 initSign A_pass k hk ω
      let wt := fun u : (c : {c // c ∈ Srest}) → TileVal H.L T.numSlots T.U_phys (H.m - s) c.1 => ∏ c, (tileP T).margin c.1 (u c)
      let C_col := physColConst C_pre P.c_r P.C_r P.c_A P.C_A
      let C_row := C_col ^ 2 + C_pre ^ 2
      let C_γ4 := slotGammaFourthConst P.C_r P.c_A
      let H0 := C_pre + C_pre ^ 4
      let C₅ := 6 * C_row
      let C₄ := max (Real.sqrt (2 * C_row * H0)) (3 * (2 + C_γ4 * C_pre ^ 2) * C_row * H0 + 1)
      let K_hb := C_row * (C_pre ^ 4 + C_row) + P.C_A ^ 2 * C_row * C_pre ^ 2
      let C_td := 1 + Real.sqrt (C_pre ^ 4 + C_col ^ 2) + Real.sqrt K_hb + 6 * K_hb
      ∑ idx : Fin (T.numSlots - k), (2⁻¹ : ℝ) * ∑ ξ : Bool, ∑ u, wt u *
        (let x := st.remSlots[idx.val]'(by rw [hlen]; exact idx.isLt); let ω' := stepOverride T st0 initSign A_pass k hk ω idx ξ u
         let d0 := fun j => (-(stepIdealC T st x ξ ω' 0 0)) * tilePhysH T st i x * tilePhysH T st x j
         let b0 := fun j => (-(stepIdealC T st x ξ ω' 0 0)) * tilePhysH T st j x * tilePhysH T st x j / (Real.sqrt T.t : ℂ)
         let Z0 := TrialConc.defectVecInc (fun j => tilePhysH T st i j) d0 (tileDiagU T st) b0
         ∑ j ∈ Finset.univ.erase i, ‖Z0 j‖ ^ 2) ≤
        C₅ * P.w * runningMaxS T st0 initSign A_pass C_pre k ω + C₄ * C_td * T.t ^ Freedman.deltaPar)
    (hZerr :
      let st := runTilePrefix T st0 initSign A_pass k ω
      let hlen := (runTilePrefix_remSlots_invariants T st0 initSign A_pass k ω).1 hstop hk.le
      let Srest := stepRestCoords T st0 initSign A_pass k hk ω
      let wt := fun u : (c : {c // c ∈ Srest}) → TileVal H.L T.numSlots T.U_phys (H.m - s) c.1 => ∏ c, (tileP T).margin c.1 (u c)
      ∑ idx : Fin (T.numSlots - k), (2⁻¹ : ℝ) * ∑ ξ : Bool, ∑ u, wt u *
        (let x := st.remSlots[idx.val]'(by rw [hlen]; exact idx.isLt); let ω' := stepOverride T st0 initSign A_pass k hk ω idx ξ u
         let d0 := fun j => (-(stepIdealC T st x ξ ω' 0 0)) * tilePhysH T st i x * tilePhysH T st x j
         let b0 := fun j => (-(stepIdealC T st x ξ ω' 0 0)) * tilePhysH T st j x * tilePhysH T st x j / (Real.sqrt T.t : ℂ)
         if i ∈ st.curSt.activeSet \ stepZdel T st x ω' then
           ∑ j : Torus3D H.L, ‖TrialConc.defectVecInc (fun j => tilePhysH T st i j) (fun j => stepFillH T st x ξ ω' i j) (tileDiagU T st) (fun j => stepFillU T st x ξ ω' j) j -
             TrialConc.defectVecInc (fun j => tilePhysH T st i j) d0 (tileDiagU T st) b0 j‖ ^ 2 else 0) ≤
        constZerrS B_cap C_pre P.c_r P.C_r P.c_A P.C_A * T.t ^ (1 - 4 * Freedman.aPar - 42 * Freedman.uPar)) :
    let st := runTilePrefix T st0 initSign A_pass k ω
    let hlen := (runTilePrefix_remSlots_invariants T st0 initSign A_pass k ω).1 hstop hk.le
    let Srest := stepRestCoords T st0 initSign A_pass k hk ω
    let wt := fun u : (c : {c // c ∈ Srest}) → TileVal H.L T.numSlots T.U_phys (H.m - s) c.1 => ∏ c, (tileP T).margin c.1 (u c)
    let C_col := physColConst C_pre P.c_r P.C_r P.c_A P.C_A
    let C_row := C_col ^ 2 + C_pre ^ 2
    let C_γ4 := slotGammaFourthConst P.C_r P.c_A
    let H0 := C_pre + C_pre ^ 4
    let C₅ := 6 * C_row
    let C₄ := max (Real.sqrt (2 * C_row * H0)) (3 * (2 + C_γ4 * C_pre ^ 2) * C_row * H0 + 1)
    let K_hb := C_row * (C_pre ^ 4 + C_row) + P.C_A ^ 2 * C_row * C_pre ^ 2
    let C_td := 1 + Real.sqrt (C_pre ^ 4 + C_col ^ 2) + Real.sqrt K_hb + 6 * K_hb
    ∑ idx : Fin (T.numSlots - k), (2⁻¹ : ℝ) * ∑ ξ : Bool, ∑ u, wt u *
      (let x := st.remSlots[idx.val]'(by rw [hlen]; exact idx.isLt); let ω' := stepOverride T st0 initSign A_pass k hk ω idx ξ u
       let d0 := fun j => (-(stepIdealC T st x ξ ω' 0 0)) * tilePhysH T st i x * tilePhysH T st x j
       let b0 := fun j => (-(stepIdealC T st x ξ ω' 0 0)) * tilePhysH T st j x * tilePhysH T st x j / (Real.sqrt T.t : ℂ)
       let Z := TrialConc.defectVecInc (fun j => tilePhysH T st i j) (fun j => stepFillH T st x ξ ω' i j) (tileDiagU T st) (fun j => stepFillU T st x ξ ω' j)
       let Z0 := TrialConc.defectVecInc (fun j => tilePhysH T st i j) d0 (tileDiagU T st) b0
       2 * Real.sqrt (∑ j ∈ Finset.univ.erase i, ‖Z0 j‖ ^ 2) *
         Real.sqrt (if i ∈ st.curSt.activeSet \ stepZdel T st x ω' then ∑ j : Torus3D H.L, ‖Z j - Z0 j‖ ^ 2 else 0)) ≤
      2 * Real.sqrt ((C₅ + C₄ * C_td) * constZerrS B_cap C_pre P.c_r P.C_r P.c_A P.C_A) * T.t ^ Freedman.deltaPar := by
  intro st hlen Srest wt C_col C_row C_γ4 H0 C₅ C₄ K_hb C_td
  have ht0 := T.t_pos; have ht1 := T.t_le_one; have hcr := P.hcr_pos; have hcA := P.hcA_pos
  have hwt_nn : ∀ u, 0 ≤ wt u := fun u => Finset.prod_nonneg fun c _ => (tileP T).margin_nonneg c.1 (u c)
  let I := Fin (T.numSlots - k) × Bool × ((c : {c // c ∈ Srest}) → TileVal H.L T.numSlots T.U_phys (H.m - s) c.1)
  let A : I → ℝ := fun q =>
    let x := st.remSlots[q.1.val]'(by rw [hlen]; exact q.1.isLt); let ω' := stepOverride T st0 initSign A_pass k hk ω q.1 q.2.1 q.2.2
    let d0 := fun j => (-(stepIdealC T st x q.2.1 ω' 0 0)) * tilePhysH T st i x * tilePhysH T st x j
    let b0 := fun j => (-(stepIdealC T st x q.2.1 ω' 0 0)) * tilePhysH T st j x * tilePhysH T st x j / (Real.sqrt T.t : ℂ)
    let Z0 := TrialConc.defectVecInc (fun j => tilePhysH T st i j) d0 (tileDiagU T st) b0
    Real.sqrt (2⁻¹ * wt q.2.2) * Real.sqrt (∑ j ∈ Finset.univ.erase i, ‖Z0 j‖ ^ 2)
  let B : I → ℝ := fun q =>
    let x := st.remSlots[q.1.val]'(by rw [hlen]; exact q.1.isLt); let ω' := stepOverride T st0 initSign A_pass k hk ω q.1 q.2.1 q.2.2
    let d0 := fun j => (-(stepIdealC T st x q.2.1 ω' 0 0)) * tilePhysH T st i x * tilePhysH T st x j
    let b0 := fun j => (-(stepIdealC T st x q.2.1 ω' 0 0)) * tilePhysH T st j x * tilePhysH T st x j / (Real.sqrt T.t : ℂ)
    let Z := TrialConc.defectVecInc (fun j => tilePhysH T st i j) (fun j => stepFillH T st x q.2.1 ω' i j) (tileDiagU T st) (fun j => stepFillU T st x q.2.1 ω' j)
    let Z0 := TrialConc.defectVecInc (fun j => tilePhysH T st i j) d0 (tileDiagU T st) b0
    Real.sqrt (2⁻¹ * wt q.2.2) * Real.sqrt (if i ∈ st.curSt.activeSet \ stepZdel T st x ω' then ∑ j : Torus3D H.L, ‖Z j - Z0 j‖ ^ 2 else 0)
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset I) A B
  have hA2 : ∑ q : I, (A q) ^ 2 ≤ C₅ + C₄ * C_td := by
    have heq : ∑ q : I, (A q) ^ 2 = ∑ idx : Fin (T.numSlots - k), (2⁻¹ : ℝ) * ∑ ξ : Bool, ∑ u, wt u *
        (let x := st.remSlots[idx.val]'(by rw [hlen]; exact idx.isLt); let ω' := stepOverride T st0 initSign A_pass k hk ω idx ξ u
         let d0 := fun j => (-(stepIdealC T st x ξ ω' 0 0)) * tilePhysH T st i x * tilePhysH T st x j
         let b0 := fun j => (-(stepIdealC T st x ξ ω' 0 0)) * tilePhysH T st j x * tilePhysH T st x j / (Real.sqrt T.t : ℂ)
         ∑ j ∈ Finset.univ.erase i, ‖TrialConc.defectVecInc (fun j => tilePhysH T st i j) d0 (tileDiagU T st) b0 j‖ ^ 2) := by
      rw [Fintype.sum_prod_type]; refine Finset.sum_congr rfl fun idx _ => ?_
      rw [Fintype.sum_prod_type, Finset.mul_sum]; refine Finset.sum_congr rfl fun ξ _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun u _ => ?_
      dsimp only [A]; rw [mul_pow, Real.sq_sqrt (mul_nonneg (by norm_num) (hwt_nn u)), Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]; ring
    rw [heq]
    have h1 : C₅ * P.w * runningMaxS T st0 initSign A_pass C_pre k ω ≤ C₅ := by
      have hw1 : P.w ≤ 1 := by linarith [P.hw_lt_quarter]
      have := mul_le_mul hw1 hMl_le1 hMl_nn zero_le_one
      nlinarith [show 0 ≤ C₅ by positivity]
    have h2 : C₄ * C_td * T.t ^ Freedman.deltaPar ≤ C₄ * C_td := by
      have hd1 : T.t ^ Freedman.deltaPar ≤ 1 := Real.rpow_le_one ht0.le ht1 (by unfold Freedman.deltaPar; norm_num)
      have hC4_nn : 0 ≤ C₄ := le_trans (Real.sqrt_nonneg _) (le_max_left _ _)
      nlinarith [mul_nonneg hC4_nn (show 0 ≤ C_td by positivity)]
    linarith [hZ0_sum]
  have hB2 : ∑ q : I, (B q) ^ 2 ≤ constZerrS B_cap C_pre P.c_r P.C_r P.c_A P.C_A * (T.t ^ Freedman.deltaPar) ^ 2 := by
    have heq : ∑ q : I, (B q) ^ 2 = ∑ idx : Fin (T.numSlots - k), (2⁻¹ : ℝ) * ∑ ξ : Bool, ∑ u, wt u *
        (let x := st.remSlots[idx.val]'(by rw [hlen]; exact idx.isLt); let ω' := stepOverride T st0 initSign A_pass k hk ω idx ξ u
         let d0 := fun j => (-(stepIdealC T st x ξ ω' 0 0)) * tilePhysH T st i x * tilePhysH T st x j
         let b0 := fun j => (-(stepIdealC T st x ξ ω' 0 0)) * tilePhysH T st j x * tilePhysH T st x j / (Real.sqrt T.t : ℂ)
         if i ∈ st.curSt.activeSet \ stepZdel T st x ω' then
           ∑ j : Torus3D H.L, ‖TrialConc.defectVecInc (fun j => tilePhysH T st i j) (fun j => stepFillH T st x ξ ω' i j) (tileDiagU T st) (fun j => stepFillU T st x ξ ω' j) j -
             TrialConc.defectVecInc (fun j => tilePhysH T st i j) d0 (tileDiagU T st) b0 j‖ ^ 2 else 0) := by
      rw [Fintype.sum_prod_type]; refine Finset.sum_congr rfl fun idx _ => ?_
      rw [Fintype.sum_prod_type, Finset.mul_sum]; refine Finset.sum_congr rfl fun ξ _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun u _ => ?_
      dsimp only [B]; rw [mul_pow, Real.sq_sqrt (mul_nonneg (by norm_num) (hwt_nn u)), Real.sq_sqrt (by split_ifs <;> [exact Finset.sum_nonneg fun _ _ => sq_nonneg _; exact le_rfl])]; ring
    rw [heq]
    have hpow : T.t ^ (1 - 4 * Freedman.aPar - 42 * Freedman.uPar) ≤ (T.t ^ Freedman.deltaPar) ^ 2 := by
      rw [← Real.rpow_natCast (T.t ^ _) 2, ← Real.rpow_mul ht0.le]
      exact Real.rpow_le_rpow_of_exponent_ge ht0 ht1 (by unfold Freedman.deltaPar Freedman.aPar Freedman.uPar; norm_num)
    exact hZerr.trans (mul_le_mul_of_nonneg_left hpow (constS_pos B_cap hpre.hC_ge1 hcr P.hcr_le hcA P.hcA_le).2.2.1.le)
  have hrew : ∀ w a b : ℝ, 0 ≤ w → 2⁻¹ * (w * (2 * a * b)) = 2 * ((Real.sqrt (2⁻¹ * w) * a) * (Real.sqrt (2⁻¹ * w) * b)) := fun w a b hw => by
    have hsq := Real.mul_self_sqrt (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2⁻¹) hw)
    calc 2⁻¹ * (w * (2 * a * b)) = 2 * ((2⁻¹ * w) * (a * b)) := by ring
      _ = 2 * ((Real.sqrt (2⁻¹ * w) * Real.sqrt (2⁻¹ * w)) * (a * b)) := by rw [hsq]
      _ = _ := by ring
  have hlhs : (∑ idx : Fin (T.numSlots - k), (2⁻¹ : ℝ) * ∑ ξ : Bool, ∑ u, wt u *
      (let x := st.remSlots[idx.val]'(by rw [hlen]; exact idx.isLt); let ω' := stepOverride T st0 initSign A_pass k hk ω idx ξ u
       let d0 := fun j => (-(stepIdealC T st x ξ ω' 0 0)) * tilePhysH T st i x * tilePhysH T st x j
       let b0 := fun j => (-(stepIdealC T st x ξ ω' 0 0)) * tilePhysH T st j x * tilePhysH T st x j / (Real.sqrt T.t : ℂ)
       let Z := TrialConc.defectVecInc (fun j => tilePhysH T st i j) (fun j => stepFillH T st x ξ ω' i j) (tileDiagU T st) (fun j => stepFillU T st x ξ ω' j)
       let Z0 := TrialConc.defectVecInc (fun j => tilePhysH T st i j) d0 (tileDiagU T st) b0
       2 * Real.sqrt (∑ j ∈ Finset.univ.erase i, ‖Z0 j‖ ^ 2) *
         Real.sqrt (if i ∈ st.curSt.activeSet \ stepZdel T st x ω' then ∑ j : Torus3D H.L, ‖Z j - Z0 j‖ ^ 2 else 0))) =
      2 * ∑ q : I, A q * B q := by
    rw [Fintype.sum_prod_type, Finset.mul_sum]; refine Finset.sum_congr rfl fun idx _ => ?_
    rw [Fintype.sum_prod_type, Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun ξ _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun u _ => ?_
    dsimp only [A, B]; exact hrew (wt u) _ _ (hwt_nn u)
  rw [hlhs]
  have hC4_nn : 0 ≤ C₄ := le_trans (Real.sqrt_nonneg _) (le_max_left _ _)
  have hAB : ∑ q : I, A q * B q ≤ Real.sqrt ((C₅ + C₄ * C_td) * constZerrS B_cap C_pre P.c_r P.C_r P.c_A P.C_A) * T.t ^ Freedman.deltaPar := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, Real.sq_sqrt (mul_nonneg (by positivity) (constS_pos B_cap hpre.hC_ge1 hcr P.hcr_le hcA P.hcA_le).2.2.1.le)]
    exact (hcs.trans (mul_le_mul hA2 hB2 (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity))).trans_eq (by ring)
  linarith

/-- One-sided conditional drift sum bound for `S_i`. -/
private lemma step_S_mean_sum_le {A_pass C_pre : ℝ} {B_cap : ℕ} {T : TileConfig P H s l}
    (st0 : GlobalStageState H.L) (initSign : Torus3D H.L → Bool)
    {k : ℕ} (hk : k < T.numSlots) (hB : T.B_cap ≤ B_cap)
    {i : Torus3D H.L} (hi : i ∈ T.Q_test) (ω : TileOmega P H T)
    (hstop : (runTilePrefix T st0 initSign A_pass k ω).stopped = false)
    (hpre : TilePrestateCond P H T A_pass C_pre (runTilePrefix T st0 initSign A_pass k ω))
    (hfar : ∀ a ∈ (runTilePrefix T st0 initSign A_pass k ω).curSt.activeSet,
      ∑ x ∈ (runTilePrefix T st0 initSign A_pass k ω).curSt.activeSet.filter
        (fun x => T.t ^ (-3 : ℝ) < (ResetGeom.torusLinfDist H.L a x : ℝ)),
        (torusSpatialWeight H.L a x) ^ 2 * ‖tilePhysH T (runTilePrefix T st0 initSign A_pass k ω) a x‖ ^ 2 ≤ P.C_A ^ 2 * T.t ^ 4)
    (hS_init : ∀ a ∈ T.Q_test, a ∈ (initTileExecState T st0 initSign).curSt.activeSet →
      TrialUpdates.weightedDefectS (tilePhysH T (initTileExecState T st0 initSign))
        (tileDiagU T (initTileExecState T st0 initSign)) a ≤ C_pre * T.M0)
    (hsm : TileStepSmallParams P H T C_pre)
    (hMl_le1 : 4 * (C_pre + 1) * T.t ^ (Freedman.deltaPar / 2) ≤ 1) :
    let Δ := fun ω' => (runTilePrefix T st0 initSign A_pass (k + 1) ω').recS i - (runTilePrefix T st0 initSign A_pass k ω').recS i
    ∑ idx : Fin (T.numSlots - k), (2⁻¹ : ℝ) * ∑ ξ : Bool,
      ∑ u : (c : {c // c ∈ stepRestCoords T st0 initSign A_pass k hk ω}) → TileVal H.L T.numSlots T.U_phys (H.m - s) c.1,
        (∏ c, (tileP T).margin c.1 (u c)) * Δ (stepOverride T st0 initSign A_pass k hk ω idx ξ u) ≤
      scalarCwS C_pre P.c_r P.C_r P.c_A P.C_A * P.w * runningMaxS T st0 initSign A_pass C_pre k ω +
        constErrS B_cap C_pre P.c_r P.C_r P.c_A P.C_A * T.t ^ Freedman.deltaPar := by
  intro Δ
  have ht0 := T.t_pos; have ht1 := T.t_le_one; have hcr := P.hcr_pos; have hcA := P.hcA_pos
  have hCr : 0 < P.C_r := lt_of_lt_of_le hcr P.hcr_le; have hCA : 0 < P.C_A := lt_of_lt_of_le hcA P.hcA_le
  have hC0 : 0 < C_pre := lt_of_lt_of_le zero_lt_one hpre.hC_ge1
  set st := runTilePrefix T st0 initSign A_pass k ω
  have hinv := runTilePrefix_remSlots_invariants T st0 initSign A_pass k ω
  have hlen : st.remSlots.length = T.numSlots - k := hinv.1 hstop hk.le
  have hnd : st.remSlots.Nodup := hinv.2
  set Srest := stepRestCoords T st0 initSign A_pass k hk ω
  set wt := fun u : (c : {c // c ∈ Srest}) → TileVal H.L T.numSlots T.U_phys (H.m - s) c.1 => ∏ c, (tileP T).margin c.1 (u c)
  have hwt_nn : ∀ u, 0 ≤ wt u := fun u => Finset.prod_nonneg fun c _ => (tileP T).margin_nonneg c.1 (u c)
  have hFp := tilePrestate_Fplus_S_le st0 initSign ω hstop hpre hfar hS_init hMl_le1
  have hcw_pos := scalarCwS_pos hpre.hC_ge1 hcr P.hcr_le hcA P.hcA_le
  have herr_pos := (constS_pos B_cap hpre.hC_ge1 hcr P.hcr_le hcA P.hcA_le).2.2.2.1
  by_cases hiA : i ∈ st.curSt.activeSet
  · have hid := step_S_ideal_drift_le st0 initSign hk hi ω hstop hpre hfar hS_init hsm hMl_le1 hiA
    have hlin_err := step_S_rem_lin_drift_le st0 initSign hk hB hi ω hstop hpre hsm hMl_le1 hiA
    have hZerr := step_S_Zerr_l2_sum_le st0 initSign hk hB (i := i) ω hstop hpre hsm
    set C_col := physColConst C_pre P.c_r P.C_r P.c_A P.C_A
    set C_row := C_col ^ 2 + C_pre ^ 2
    set C_γ4 := slotGammaFourthConst P.C_r P.c_A
    set H0 := C_pre + C_pre ^ 4
    set C₅ := 6 * C_row
    set C₄ := max (Real.sqrt (2 * C_row * H0)) (3 * (2 + C_γ4 * C_pre ^ 2) * C_row * H0 + 1)
    set K_hb := C_row * (C_pre ^ 4 + C_row) + P.C_A ^ 2 * C_row * C_pre ^ 2
    set C_td := 1 + Real.sqrt (C_pre ^ 4 + C_col ^ 2) + Real.sqrt K_hb + 6 * K_hb
    set C_gm := slotGammaMaxConst P.C_r P.c_A
    set C_Z0 := 3 * (C_gm ^ 2 * C_pre ^ 4 * C_col ^ 2 + C_gm ^ 2 * C_pre ^ 4 * C_col ^ 2 + C_gm ^ 4 * C_pre ^ 6 * C_col ^ 2)
    have hgm_nn : 0 ≤ C_gm := le_trans (by norm_num) (le_max_left _ _)
    have hpt := fun idx ξ u => step_S_mean_pt_le st0 initSign hk hi ω hstop hpre hsm hMl_le1 hiA idx ξ u
    have hcross_sum := step_S_mean_cross_sum_le (B_cap := B_cap) (i := i) st0 initSign hk ω hstop hpre hFp.1 hFp.2.2.1 hid.2 hZerr
    have hdel_sum := step_S_del_prob_sum_le (i := i) st0 initSign hk hB ω hstop (2 * Real.sqrt C_Z0 + C_Z0) (by positivity)
    have hZerr_d : constZerrS B_cap C_pre P.c_r P.C_r P.c_A P.C_A * T.t ^ (1 - 4 * Freedman.aPar - 42 * Freedman.uPar) ≤
        constZerrS B_cap C_pre P.c_r P.C_r P.c_A P.C_A * T.t ^ Freedman.deltaPar :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge ht0 ht1 (by unfold Freedman.deltaPar Freedman.aPar Freedman.uPar; norm_num))
        (constS_pos B_cap hpre.hC_ge1 hcr P.hcr_le hcA P.hcA_le).2.2.1.le
    have hadd5 : ∀ F1 F2 F3 F4 F5 : Fin (T.numSlots - k) → Bool → ((c : {c // c ∈ Srest}) → TileVal H.L T.numSlots T.U_phys (H.m - s) c.1) → ℝ,
        ∑ idx, (2⁻¹ : ℝ) * ∑ ξ, ∑ u, wt u * (F1 idx ξ u + F2 idx ξ u + F3 idx ξ u + F4 idx ξ u + F5 idx ξ u) =
        (∑ idx, (2⁻¹ : ℝ) * ∑ ξ, ∑ u, wt u * F1 idx ξ u) + (∑ idx, (2⁻¹ : ℝ) * ∑ ξ, ∑ u, wt u * F2 idx ξ u) +
        (∑ idx, (2⁻¹ : ℝ) * ∑ ξ, ∑ u, wt u * F3 idx ξ u) + (∑ idx, (2⁻¹ : ℝ) * ∑ ξ, ∑ u, wt u * F4 idx ξ u) +
        (∑ idx, (2⁻¹ : ℝ) * ∑ ξ, ∑ u, wt u * F5 idx ξ u) := fun F1 F2 F3 F4 F5 => by
      simp_rw [mul_add, Finset.sum_add_distrib, mul_add, Finset.sum_add_distrib]
    have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin (T.numSlots - k)))) fun idx _ => mul_le_mul_of_nonneg_left (Finset.sum_le_sum (s := (Finset.univ : Finset Bool)) fun ξ _ => Finset.sum_le_sum (s := Finset.univ) fun u _ =>
      mul_le_mul_of_nonneg_left (hpt idx ξ u) (hwt_nn u)) (by norm_num : (0 : ℝ) ≤ 2⁻¹)
    rw [hadd5] at hsum
    have hall := hsum.trans (add_le_add (add_le_add (add_le_add (add_le_add hid.1 hlin_err) hcross_sum) (hZerr.trans hZerr_d)) hdel_sum)
    exact hall.trans_eq (by unfold constErrS; dsimp only; ring)
  · have h0 : ∀ idx ξ u, Δ (stepOverride T st0 initSign A_pass k hk ω idx ξ u) = 0 := fun idx ξ u => by
      have hdec := stepTileExec_step_decomp st0 initSign hk ω hstop hpre hsm idx ξ u
      have hpref := (runTilePrefix_stepOverride_eq T st0 initSign A_pass hk ω idx ξ u).1
      dsimp only [Δ]; rw [hpref, hdec.2.2.2.2.2.2.1 i, hdec.1]
      have hna : ¬(i ∈ st.curSt.activeSet \ stepZdel T st (st.remSlots[idx.val]'(by rw [hlen]; exact idx.isLt)) (stepOverride T st0 initSign A_pass k hk ω idx ξ u)) := fun h =>
        hiA (Finset.mem_sdiff.mp h).1
      rw [ite_eq_right hna]
    have hzero : ∑ idx : Fin (T.numSlots - k), (2⁻¹ : ℝ) * ∑ ξ : Bool, ∑ u, wt u * Δ (stepOverride T st0 initSign A_pass k hk ω idx ξ u) = 0 :=
      Finset.sum_eq_zero fun idx _ => mul_eq_zero_of_right _ (Finset.sum_eq_zero fun ξ _ => Finset.sum_eq_zero fun u _ => by rw [h0 idx ξ u, mul_zero])
    rw [hzero]
    exact add_nonneg (mul_nonneg (mul_nonneg hcw_pos.le P.hw_pos.le) hFp.1) (mul_nonneg herr_pos.le (Real.rpow_nonneg ht0.le _))

/-- Factored principal linear variance sum `∑ 𝔼[⟨h_i U, Z0⟩²]` for `step_S_var_sum_le`. -/
private lemma step_S_var_Z0_lin_sq_le {A_pass C_pre : ℝ} {T : TileConfig P H s l}
    (st0 : GlobalStageState H.L) (initSign : Torus3D H.L → Bool)
    {k : ℕ} (hk : k < T.numSlots) {i : Torus3D H.L} (hi : i ∈ T.Q_test) (ω : TileOmega P H T)
    (hstop : (runTilePrefix T st0 initSign A_pass k ω).stopped = false)
    (hpre : TilePrestateCond P H T A_pass C_pre (runTilePrefix T st0 initSign A_pass k ω))
    (hsm : TileStepSmallParams P H T C_pre)
    (hiA : i ∈ (runTilePrefix T st0 initSign A_pass k ω).curSt.activeSet) :
    let st := runTilePrefix T st0 initSign A_pass k ω
    have hlen : st.remSlots.length = T.numSlots - k := (runTilePrefix_remSlots_invariants T st0 initSign A_pass k ω).1 hstop hk.le
    let Srest := stepRestCoords T st0 initSign A_pass k hk ω
    let wt := fun u : (c : {c // c ∈ Srest}) → TileVal H.L T.numSlots T.U_phys (H.m - s) c.1 => ∏ c, (tileP T).margin c.1 (u c)
    let C_col := physColConst C_pre P.c_r P.C_r P.c_A P.C_A
    let C_row := C_col ^ 2 + C_pre ^ 2
    let C_γ4 := slotGammaFourthConst P.C_r P.c_A
    let H0 := C_pre + C_pre ^ 4
    let C_8 := physGramConst C_pre P.c_r P.C_r P.c_A P.C_A
    ∑ idx : Fin (T.numSlots - k), (2⁻¹ : ℝ) * ∑ ξ : Bool, ∑ u, wt u *
        (let x := st.remSlots[idx.val]'(by rw [hlen]; exact idx.isLt); let ω' := stepOverride T st0 initSign A_pass k hk ω idx ξ u
         let d0 := fun j => (-(stepIdealC T st x ξ ω' 0 0)) * tilePhysH T st i x * tilePhysH T st x j
         let b0 := fun j => (-(stepIdealC T st x ξ ω' 0 0)) * tilePhysH T st j x * tilePhysH T st x j / (Real.sqrt T.t : ℂ)
         let Z0 := TrialConc.defectVecInc (fun j => tilePhysH T st i j) d0 (tileDiagU T st) b0
         (∑ j ∈ Finset.univ.erase i, (star (tilePhysH T st i j * tileDiagU T st j) * Z0 j).re) ^ 2) ≤
      3 * (2 * C_8 ^ 2 * C_pre ^ 2 + (2 + C_γ4 * C_pre ^ 2) * C_row * H0) * T.t ^ (200 * Freedman.sPar) * T.Mcap ^ 2 := by
  intro st hlen Srest wt C_col C_row C_γ4 H0 C_8
  have ht0 := T.t_pos; have ht1 := T.t_le_one; have hcr := P.hcr_pos; have hcA := P.hcA_pos
  have hCr : 0 < P.C_r := lt_of_lt_of_le hcr P.hcr_le; have hCA : 0 < P.C_A := lt_of_lt_of_le hcA P.hcA_le
  have hC0 : 0 < C_pre := lt_of_lt_of_le zero_lt_one hpre.hC_ge1
  have hH_nn : 0 ≤ T.Hscale := by unfold TileConfig.Hscale; positivity
  have hMc_nn : 0 ≤ T.Mcap := by unfold TileConfig.Mcap; positivity
  have hwt_nn : ∀ u, 0 ≤ wt u := fun u => Finset.prod_nonneg fun c _ => (tileP T).margin_nonneg c.1 (u c)
  have hnd : st.remSlots.Nodup := (runTilePrefix_remSlots_invariants T st0 initSign A_pass k ω).2
  have han := tilePrestate_physH_analytic_bounds hpre
  have hC8_nn : 0 ≤ C_8 := (physGramConst_pos hpre.hC_ge1 hcr P.hcr_le hcA P.hcA_le).le
  have hg4_nn : 0 ≤ C_γ4 := le_trans (by norm_num) (le_max_left _ _)
  have hSi_Mc : TrialUpdates.weightedDefectS (tilePhysH T st) (tileDiagU T st) i ≤ T.Mcap := hpre.hS_test i hi hiA
  have htd_Mc : T.t ^ Freedman.deltaPar ≤ T.t ^ (200 * Freedman.sPar) * T.Mcap := by
    unfold TileConfig.Mcap
    have hexp : 200 * Freedman.sPar + (T.rExp - P.d_col) ≤ Freedman.deltaPar := by
      have hhi := (tileConfig_rExp_bounds T).2.1
      have : 200 * Freedman.sPar + (Freedman.deltaPar / 2 + Freedman.etaPar / 4) ≤ Freedman.deltaPar := by
        unfold Freedman.sPar Freedman.deltaPar Freedman.etaPar; norm_num
      linarith [P.hd_col_pos]
    exact (Real.rpow_le_rpow_of_exponent_ge ht0 ht1 hexp).trans (by
      rw [Real.rpow_add ht0, mul_left_comm]
      linarith [mul_pos (Real.rpow_pos_of_pos ht0 (200 * Freedman.sPar)) (Real.rpow_pos_of_pos ht0 (T.rExp - P.d_col))])
  set R : Finset (Torus3D H.L) := st.remSlots.toFinset ∩ st.curSt.activeSet
  let Eγ2 : Torus3D H.L → ℝ := fun x => (1 / 2 : ℝ) * ∑ ξ : Bool, ∑ f : Bool, Replay.flipStepWeight P.q s f * ‖slotGamma T st x ξ f‖ ^ 2
  let Eγ4 : Torus3D H.L → ℝ := fun x => (1 / 2 : ℝ) * ∑ ξ : Bool, ∑ f : Bool, Replay.flipStepWeight P.q s f * ‖slotGamma T st x ξ f‖ ^ 4
  have h3r : ∀ a b c : ℝ, (a + b + c) ^ 2 ≤ 3 * a ^ 2 + 3 * b ^ 2 + 3 * c ^ 2 := fun a b c => by
    nlinarith [sq_nonneg (a - b), sq_nonneg (a - c), sq_nonneg (b - c)]
  have hd0U_sq : ∑ idx : Fin (T.numSlots - k), (2⁻¹ : ℝ) * ∑ ξ : Bool, ∑ u, wt u *
        (let x := st.remSlots[idx.val]'(by rw [hlen]; exact idx.isLt); let ω' := stepOverride T st0 initSign A_pass k hk ω idx ξ u
         let d0 := fun j => (-(stepIdealC T st x ξ ω' 0 0)) * tilePhysH T st i x * tilePhysH T st x j
         (∑ j ∈ Finset.univ.erase i, (star (tilePhysH T st i j * tileDiagU T st j) * (d0 j * tileDiagU T st j)).re) ^ 2) ≤
      2 * C_8 ^ 2 * C_pre ^ 2 * T.t ^ (200 * Freedman.sPar) * T.Mcap ^ 2 := by
    have hslot : ∀ idx : Fin (T.numSlots - k), let x := st.remSlots[idx.val]'(by rw [hlen]; exact idx.isLt)
        (2⁻¹ : ℝ) * ∑ ξ : Bool, ∑ u, wt u *
          (let ω' := stepOverride T st0 initSign A_pass k hk ω idx ξ u
           (∑ j ∈ Finset.univ.erase i, (star (tilePhysH T st i j * tileDiagU T st j) * (((-(stepIdealC T st x ξ ω' 0 0)) * tilePhysH T st i x * tilePhysH T st x j) * tileDiagU T st j)).re) ^ 2) ≤
        if x ∈ st.curSt.activeSet then
          (Eγ2 x / T.t) * (‖tilePhysH T st i x‖ ^ 2 * ‖∑ j ∈ Finset.univ.erase i, star (tilePhysH T st i j) * tilePhysH T st x j * (‖tileDiagU T st j‖ ^ 2 : ℂ)‖ ^ 2) else 0 := fun idx => by
      intro x; have hx_rem : x ∈ st.remSlots := List.getElem_mem _
      by_cases hx_act : x ∈ st.curSt.activeSet
      · rw [ite_eq_left hx_act]; have hx_nt : (st.curSt.site x).kind ≠ .terminal := (Finset.mem_filter.mp hx_act).2
        have hpt : ∀ ξ u, let ω' := stepOverride T st0 initSign A_pass k hk ω idx ξ u
            (∑ j ∈ Finset.univ.erase i, (star (tilePhysH T st i j * tileDiagU T st j) * (((-(stepIdealC T st x ξ ω' 0 0)) * tilePhysH T st i x * tilePhysH T st x j) * tileDiagU T st j)).re) ^ 2 ≤
            (‖slotGamma T st x ξ (omegaNextFlip T ω' x)‖ ^ 2 / T.t) * (‖tilePhysH T st i x‖ ^ 2 * ‖∑ j ∈ Finset.univ.erase i, star (tilePhysH T st i j) * tilePhysH T st x j * (‖tileDiagU T st j‖ ^ 2 : ℂ)‖ ^ 2) := fun ξ u => by
          intro ω'
          have hpull : ∑ j ∈ Finset.univ.erase i, (star (tilePhysH T st i j * tileDiagU T st j) * (((-(stepIdealC T st x ξ ω' 0 0)) * tilePhysH T st i x * tilePhysH T st x j) * tileDiagU T st j)).re =
              ((-(slotGamma T st x ξ (omegaNextFlip T ω' x) / (Real.sqrt T.t : ℂ))) * tilePhysH T st i x *
                ∑ j ∈ Finset.univ.erase i, star (tilePhysH T st i j) * tilePhysH T st x j * (‖tileDiagU T st j‖ ^ 2 : ℂ)).re := by
            rw [← Complex.re_sum, Finset.mul_sum]; congr 1; refine Finset.sum_congr rfl fun j _ => ?_
            unfold stepIdealC; simp only [hx_nt, and_self, ↓reduceIte]
            have hconj : star (tileDiagU T st j) * tileDiagU T st j = (‖tileDiagU T st j‖ ^ 2 : ℂ) := by
              rw [Complex.star_def, Complex.conj_mul']
            rw [star_mul]; linear_combination (-(slotGamma T st x ξ (omegaNextFlip T ω' x) / (Real.sqrt T.t : ℂ))) * tilePhysH T st i x * star (tilePhysH T st i j) * tilePhysH T st x j * hconj
          rw [hpull]
          have h1 := pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm
            ((-(slotGamma T st x ξ (omegaNextFlip T ω' x) / (Real.sqrt T.t : ℂ))) * tilePhysH T st i x *
              ∑ j ∈ Finset.univ.erase i, star (tilePhysH T st i j) * tilePhysH T st x j * (‖tileDiagU T st j‖ ^ 2 : ℂ))) 2
          rw [sq_abs, norm_mul, norm_mul, norm_neg, norm_div, Complex.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, mul_pow, div_pow, Real.sq_sqrt ht0.le] at h1
          exact h1.trans_eq (by ring)
        have havg := avg_over_aux_and_rest_of_nextFlip T st0 initSign A_pass hk ω hstop hx_rem hx_act idx
          (fun ξ f => (‖slotGamma T st x ξ f‖ ^ 2 / T.t) * (‖tilePhysH T st i x‖ ^ 2 * ‖∑ j ∈ Finset.univ.erase i, star (tilePhysH T st i j) * tilePhysH T st x j * (‖tileDiagU T st j‖ ^ 2 : ℂ)‖ ^ 2))
        simp only [smul_eq_mul, one_div] at havg
        calc _ ≤ (2⁻¹ : ℝ) * ∑ ξ : Bool, ∑ u, wt u * ((‖slotGamma T st x ξ (omegaNextFlip T (stepOverride T st0 initSign A_pass k hk ω idx ξ u) x)‖ ^ 2 / T.t) *
              (‖tilePhysH T st i x‖ ^ 2 * ‖∑ j ∈ Finset.univ.erase i, star (tilePhysH T st i j) * tilePhysH T st x j * (‖tileDiagU T st j‖ ^ 2 : ℂ)‖ ^ 2)) :=
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ξ _ => Finset.sum_le_sum fun u _ => mul_le_mul_of_nonneg_left (hpt ξ u) (hwt_nn u)) (by norm_num)
          _ = _ := by
              rw [havg]; dsimp only [Eγ2]; simp only [one_div, Finset.mul_sum, Finset.sum_mul, Finset.sum_div]
              exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
      · rw [ite_eq_right hx_act]; have ht : (st.curSt.site x).kind = .terminal := by by_contra h; exact hx_act (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
        simp [stepIdealC, ht]
    refine (Finset.sum_le_sum fun idx _ => hslot idx).trans ?_
    rw [sum_remSlots_idx_eq st.remSlots hnd hlen (fun x => if x ∈ st.curSt.activeSet then
      (Eγ2 x / T.t) * (‖tilePhysH T st i x‖ ^ 2 * ‖∑ j ∈ Finset.univ.erase i, star (tilePhysH T st i j) * tilePhysH T st x j * (‖tileDiagU T st j‖ ^ 2 : ℂ)‖ ^ 2) else 0),
      ← Finset.sum_filter, show st.remSlots.toFinset.filter (fun x => x ∈ st.curSt.activeSet) = R by ext x; simp [R]]
    have hE2_le2 : ∀ x ∈ R, Eγ2 x / T.t ≤ 2 := fun x hx => by
      have h1 : Eγ2 x ≤ 2 * P.w * T.t := (tile_single_slot_gamma_and_c_moments hpre hsm.ht_small hsm.ht_U hsm.ht_aux hsm.ht_sec hsm.hlam_r
        (List.mem_toFinset.mp (Finset.mem_inter.mp hx).1) (Finset.mem_inter.mp hx).2).2.2.2.2.2.1
      rw [div_le_iff₀ ht0]; nlinarith [P.hw_lt_quarter, ht0]
    have hdiag_op : ∀ v : Torus3D H.L → ℂ, ∑ x : Torus3D H.L, ‖tilePhysH T st i x * ∑ j : Torus3D H.L, tilePhysH T st x j * v j‖ ^ 2 ≤
        C_8 ^ 2 * T.t ^ (Freedman.deltaPar / 2 + Freedman.etaPar) * ∑ j : Torus3D H.L, ‖v j‖ ^ 2 := fun v => by
      have hop := (Traces.opNormLe_iff_sq _ (mul_nonneg hC8_nn (Real.rpow_nonneg ht0.le _))).mp (han.2.2.2.2 i) v
      have hlhs : ∑ x : Torus3D H.L, ‖tilePhysH T st i x * ∑ j : Torus3D H.L, tilePhysH T st x j * v j‖ ^ 2 =
          Traces.vecNormSq ((Matrix.diagonal (fun x => tilePhysH T st i x) * tilePhysH T st) *ᵥ v) :=
        Finset.sum_congr rfl fun x _ => by
          congr 2; simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.diagonal_apply, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ => by ring
      rw [hlhs]; refine hop.trans_eq ?_
      rw [mul_pow, ← Real.rpow_natCast (T.t ^ _) 2, ← Real.rpow_mul ht0.le]; congr 3; push_cast; ring
    let U_act : Torus3D H.L → ℂ := fun j => if j ∈ st.curSt.activeSet then tileDiagU T st j else 0
    have hU_act_eq : ∀ x, ‖∑ j ∈ Finset.univ.erase i, star (tilePhysH T st i j) * tilePhysH T st x j * (‖tileDiagU T st j‖ ^ 2 : ℂ)‖ ^ 2 =
        ‖∑ j ∈ Finset.univ.erase i, star (tilePhysH T st i j) * tilePhysH T st x j * (‖U_act j‖ ^ 2 : ℂ)‖ ^ 2 := fun x => by
      congr 2; exact Finset.sum_congr rfl fun j _ => by
        by_cases hjA : j ∈ st.curSt.activeSet
        · simp [U_act, hjA]
        · simp [U_act, tilePhysH, hjA]
    have hU_max : ∀ j, ‖U_act j‖ ≤ C_pre := fun j => by
      dsimp only [U_act]; split_ifs with hjA
      · have ha1 : T.t ^ Freedman.aStarPar ≤ 1 := Real.rpow_le_one ht0.le ht1 (by unfold Freedman.aStarPar Freedman.sPar; norm_num)
        exact (hpre.hU_cap j hjA).trans (by nlinarith)
      · rw [norm_zero]; exact hC0.le
    have hwpv := TrialConc.weightedDefect_principal_var_le (tilePhysH T st) U_act i ht0 hU_max hdiag_op
    have hS_act_eq : TrialConc.rowWeightedDefect (TrialConc.offDiagKernel (tilePhysH T st)) U_act i =
        TrialUpdates.weightedDefectS (tilePhysH T st) (tileDiagU T st) i := by
      rw [weightedDefectS_eq_erase]
      unfold TrialConc.rowWeightedDefect TrialConc.offDiagKernel
      refine Finset.sum_congr rfl fun j hj => ?_
      have hij : i ≠ j := Ne.symm (Finset.mem_erase.mp hj).1
      simp only [ite_eq_right hij, norm_mul, mul_pow]
      by_cases hjA : j ∈ st.curSt.activeSet
      · simp [U_act, hjA]
      · simp [U_act, tilePhysH, hjA]
    rw [hS_act_eq] at hwpv
    have hpow_pv : T.t ^ (Freedman.deltaPar / 2 + Freedman.etaPar) ≤ T.t ^ (200 * Freedman.sPar) * T.Mcap := by
      unfold TileConfig.Mcap
      have hexp : 200 * Freedman.sPar + (T.rExp - P.d_col) ≤ Freedman.deltaPar / 2 + Freedman.etaPar := by
        have hhi := (tileConfig_rExp_bounds T).2.1
        have : 200 * Freedman.sPar + (Freedman.deltaPar / 2 + Freedman.etaPar / 4) ≤ Freedman.deltaPar / 2 + Freedman.etaPar := by
          unfold Freedman.sPar Freedman.deltaPar Freedman.etaPar; norm_num
        linarith [P.hd_col_pos]
      exact (Real.rpow_le_rpow_of_exponent_ge ht0 ht1 hexp).trans (by
        rw [Real.rpow_add ht0, mul_left_comm]
        linarith [mul_pos (Real.rpow_pos_of_pos ht0 (200 * Freedman.sPar)) (Real.rpow_pos_of_pos ht0 (T.rExp - P.d_col))])
    calc _ ≤ 2 * ∑ x : Torus3D H.L, ‖tilePhysH T st i x‖ ^ 2 * ‖∑ j ∈ Finset.univ.erase i, star (tilePhysH T st i j) * tilePhysH T st x j * (‖U_act j‖ ^ 2 : ℂ)‖ ^ 2 := by
          rw [Finset.mul_sum]; refine (Finset.sum_le_sum fun x hx => ?_).trans (Finset.sum_le_univ_sum_of_nonneg fun _ => by positivity)
          rw [hU_act_eq x]; exact mul_le_mul_of_nonneg_right (hE2_le2 x hx) (by positivity)
      _ ≤ 2 * (C_8 ^ 2 * T.t ^ (Freedman.deltaPar / 2 + Freedman.etaPar) * C_pre ^ 2 * T.Mcap) :=
          mul_le_mul_of_nonneg_left (hwpv.trans (mul_le_mul_of_nonneg_left hSi_Mc (by positivity))) (by norm_num)
      _ = 2 * C_8 ^ 2 * C_pre ^ 2 * T.t ^ (Freedman.deltaPar / 2 + Freedman.etaPar) * T.Mcap := by ring
      _ ≤ 2 * C_8 ^ 2 * C_pre ^ 2 * (T.t ^ (200 * Freedman.sPar) * T.Mcap) * T.Mcap :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow_pv (by positivity)) hMc_nn
      _ = _ := by ring
  have hhbdb_sq : ∑ idx : Fin (T.numSlots - k), (2⁻¹ : ℝ) * ∑ ξ : Bool, ∑ u, wt u *
        (let x := st.remSlots[idx.val]'(by rw [hlen]; exact idx.isLt); let ω' := stepOverride T st0 initSign A_pass k hk ω idx ξ u
         let d0 := fun j => (-(stepIdealC T st x ξ ω' 0 0)) * tilePhysH T st i x * tilePhysH T st x j
         let b0 := fun j => (-(stepIdealC T st x ξ ω' 0 0)) * tilePhysH T st j x * tilePhysH T st x j / (Real.sqrt T.t : ℂ)
         (∑ j ∈ Finset.univ.erase i, (star (tilePhysH T st i j * tileDiagU T st j) * (tilePhysH T st i j * b0 j)).re) ^ 2 +
         (∑ j ∈ Finset.univ.erase i, (star (tilePhysH T st i j * tileDiagU T st j) * (d0 j * b0 j)).re) ^ 2) ≤
      (2 + C_γ4 * C_pre ^ 2) * C_row * H0 * T.t ^ (200 * Freedman.sPar) * T.Mcap ^ 2 := by
    have hcs_v : ∀ v : Torus3D H.L → ℂ, (∑ j ∈ Finset.univ.erase i, (star (tilePhysH T st i j * tileDiagU T st j) * v j).re) ^ 2 ≤
        T.Mcap * ∑ j : Torus3D H.L, ‖v j‖ ^ 2 := fun v => by
      have h1 : |∑ j ∈ Finset.univ.erase i, (star (tilePhysH T st i j * tileDiagU T st j) * v j).re| ≤
          ∑ j ∈ Finset.univ.erase i, ‖tilePhysH T st i j * tileDiagU T st j‖ * ‖v j‖ :=
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => (Complex.abs_re_le_norm _).trans (by rw [norm_mul, norm_star]))
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ.erase i) (fun j => ‖tilePhysH T st i j * tileDiagU T st j‖) (fun j => ‖v j‖)
      rw [← sq_abs]; rw [show ∑ j ∈ Finset.univ.erase i, ‖tilePhysH T st i j * tileDiagU T st j‖ ^ 2 = TrialUpdates.weightedDefectS (tilePhysH T st) (tileDiagU T st) i from (weightedDefectS_eq_erase ..).symm] at hcs
      exact (pow_le_pow_left₀ (abs_nonneg _) h1 2).trans (hcs.trans (mul_le_mul hSi_Mc (Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _) hMc_nn))
    -- Reuse the exact marginalization of `∑ ‖h b0‖^2 + ‖d0 b0‖^2` from `principal_moment_majorants.2.2.2.1`!
    have hF_nn : ∀ a b, 0 ≤ TrialConc.diagAugmentedKernel (TrialConc.offDiagKernel (tilePhysH T st)) (C_pre ^ 2 * T.t) a b := fun a b =>
      TrialConc.diagAugmentedKernel_nonneg (TrialConc.offDiagKernel_nonneg _) (by positivity) a b
    have hh_le : ∀ a b, ‖tilePhysH T st a b‖ ^ 2 ≤ TrialConc.diagAugmentedKernel (TrialConc.offDiagKernel (tilePhysH T st)) (C_pre ^ 2 * T.t) a b := fun a b => by
      unfold TrialConc.diagAugmentedKernel TrialConc.offDiagKernel; by_cases hab : a = b
      · subst hab; simp only [↓reduceIte, zero_add]; have := pow_le_pow_left₀ (norm_nonneg _) (han.2.1 a a) 2; rwa [mul_pow, Real.sq_sqrt ht0.le] at this
      · simp [hab]
    have hF_row : ∀ a, ∑ b : Torus3D H.L, TrialConc.diagAugmentedKernel (TrialConc.offDiagKernel (tilePhysH T st)) (C_pre ^ 2 * T.t) a b ≤ C_row := fun a => by
      unfold TrialConc.diagAugmentedKernel TrialConc.offDiagKernel
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ a)]; simp only [↓reduceIte, zero_add]
      have hoff : ∑ b ∈ Finset.univ.erase a, ((if a = b then 0 else ‖tilePhysH T st a b‖ ^ 2) + if a = b then C_pre ^ 2 * T.t else 0) ≤ C_col ^ 2 :=
        (le_of_eq (Finset.sum_congr rfl fun b hb => by simp only [ite_eq_right (Ne.symm (Finset.mem_erase.mp hb).1), add_zero]; rfl)).trans
          ((Finset.sum_le_univ_sum_of_nonneg (s := Finset.univ.erase a) fun _ => sq_nonneg _).trans (han.2.2.1 a))
      have hd : C_pre ^ 2 * T.t ≤ C_pre ^ 2 := by nlinarith [sq_nonneg C_pre]
      dsimp only [C_row]; linarith
    have hF_max : ∀ a b, TrialConc.diagAugmentedKernel (TrialConc.offDiagKernel (tilePhysH T st)) (C_pre ^ 2 * T.t) a b ≤ C_pre ^ 2 * T.t := fun a b => by
      unfold TrialConc.diagAugmentedKernel TrialConc.offDiagKernel; by_cases hab : a = b
      · subst hab; simp only [↓reduceIte, zero_add, le_rfl]
      · simp only [ite_eq_right hab, add_zero]; have := pow_le_pow_left₀ (norm_nonneg _) (han.2.1 a b) 2; rwa [mul_pow, Real.sq_sqrt ht0.le] at this
    have hF_H : ∀ a, ∑ b : Torus3D H.L, (TrialConc.diagAugmentedKernel (TrialConc.offDiagKernel (tilePhysH T st)) (C_pre ^ 2 * T.t) a b) ^ 2 ≤ H0 * T.Hscale := fun a => by
      unfold TrialConc.diagAugmentedKernel TrialConc.offDiagKernel
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ a)]; simp only [↓reduceIte, zero_add]
      have hdiag : (C_pre ^ 2 * T.t) ^ 2 ≤ C_pre ^ 4 * T.Hscale := by
        unfold TileConfig.Hscale; rw [mul_pow, ← pow_mul, ← Real.rpow_natCast T.t 2]
        exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge ht0 ht1 (by unfold Freedman.deltaPar; norm_num)) (by positivity)
      have hoff : ∑ b ∈ Finset.univ.erase a, ((if a = b then 0 else ‖tilePhysH T st a b‖ ^ 2) + if a = b then C_pre ^ 2 * T.t else 0) ^ 2 ≤ C_pre * T.Hscale := by
        have heq : ∑ b ∈ Finset.univ.erase a, ((if a = b then 0 else ‖tilePhysH T st a b‖ ^ 2) + if a = b then C_pre ^ 2 * T.t else 0) ^ 2 =
            ∑ b ∈ Finset.univ.erase a, ‖tilePhysH T st a b‖ ^ 4 :=
          Finset.sum_congr rfl fun b hb => by simp only [ite_eq_right (Ne.symm (Finset.mem_erase.mp hb).1), add_zero]; ring
        rw [heq]; by_cases ha : a ∈ st.curSt.activeSet
        · rw [← rowFourthSumH_eq_erase]; exact hpre.hH_cap a ha
        · rw [Finset.sum_eq_zero fun _ _ => by simp [tilePhysH, ha]]; exact mul_nonneg hC0.le (by unfold TileConfig.Hscale; positivity)
      dsimp only [H0]; linarith
    have hpm := (TrialConc.principal_moment_majorants (tilePhysH T st) _ (tileDiagU T st) Eγ2 Eγ4 R i
      (by norm_num : (0 : ℝ) ≤ 2) hg4_nn P.hw_pos.le ht0 hF_nn hh_le
      (fun x _ => mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun f _ => mul_nonneg (Replay.flipStepWeight_nonneg P.hq0 P.hq_lt1 s f) (sq_nonneg _)))
      (fun x hx => (tile_single_slot_gamma_and_c_moments hpre hsm.ht_small hsm.ht_U hsm.ht_aux hsm.ht_sec hsm.hlam_r (List.mem_toFinset.mp (Finset.mem_inter.mp hx).1) (Finset.mem_inter.mp hx).2).2.2.2.2.2.1)
      (fun x hx => ((tile_single_slot_gamma_and_c_moments hpre hsm.ht_small hsm.ht_U hsm.ht_aux hsm.ht_sec hsm.hlam_r (List.mem_toFinset.mp (Finset.mem_inter.mp hx).1) (Finset.mem_inter.mp hx).2).2.2.2.2.2.2.1).trans (by
        have hlam1 : H.lam ^ 2 ≤ 1 := by nlinarith [lam_le_one H, show 0 ≤ H.lam from Real.sqrt_nonneg _]
        have hw1 : P.w ≤ 1 := by linarith [P.hw_lt_quarter]
        have hprod : P.w * H.lam ^ 2 ≤ 1 := by nlinarith [P.hw_pos, sq_nonneg H.lam]
        calc C_γ4 * (P.w * T.t) * H.lam ^ 2 = (C_γ4 * T.t) * (P.w * H.lam ^ 2) := by ring
          _ ≤ (C_γ4 * T.t) * 1 := mul_le_mul_of_nonneg_left hprod (mul_nonneg hg4_nn ht0.le)
          _ = C_γ4 * T.t := mul_one _))
      hF_row hF_max hF_H).2.2.2.1
    have hslot : ∀ idx : Fin (T.numSlots - k), let x := st.remSlots[idx.val]'(by rw [hlen]; exact idx.isLt)
        (2⁻¹ : ℝ) * ∑ ξ : Bool, ∑ u, wt u *
          (let ω' := stepOverride T st0 initSign A_pass k hk ω idx ξ u
           let d0 := fun j => (-(stepIdealC T st x ξ ω' 0 0)) * tilePhysH T st i x * tilePhysH T st x j
           let b0 := fun j => (-(stepIdealC T st x ξ ω' 0 0)) * tilePhysH T st j x * tilePhysH T st x j / (Real.sqrt T.t : ℂ)
           (∑ j ∈ Finset.univ.erase i, (star (tilePhysH T st i j * tileDiagU T st j) * (tilePhysH T st i j * b0 j)).re) ^ 2 +
           (∑ j ∈ Finset.univ.erase i, (star (tilePhysH T st i j * tileDiagU T st j) * (d0 j * b0 j)).re) ^ 2) ≤
        T.Mcap * (if x ∈ st.curSt.activeSet then
          (∑ j : Torus3D H.L, ‖tilePhysH T st i j‖ ^ 2 * (Eγ2 x * ‖tilePhysH T st j x‖ ^ 4 / T.t ^ 2)) +
          (∑ j : Torus3D H.L, Eγ4 x * ‖tilePhysH T st i x‖ ^ 2 * ‖tilePhysH T st x j‖ ^ 6 / T.t ^ 3) else 0) := fun idx => by
      intro x; have hx_rem : x ∈ st.remSlots := List.getElem_mem _
      by_cases hx_act : x ∈ st.curSt.activeSet
      · rw [ite_eq_left hx_act]; have hx_nt : (st.curSt.site x).kind ≠ .terminal := (Finset.mem_filter.mp hx_act).2
        have hsym : ∀ j, tilePhysH T st j x = tilePhysH T st x j := fun j => by simpa [Matrix.transpose_apply] using congrFun (congrFun han.1 x) j
        have hpt : ∀ ξ u, let ω' := stepOverride T st0 initSign A_pass k hk ω idx ξ u
            let d0 := fun j => (-(stepIdealC T st x ξ ω' 0 0)) * tilePhysH T st i x * tilePhysH T st x j
            let b0 := fun j => (-(stepIdealC T st x ξ ω' 0 0)) * tilePhysH T st j x * tilePhysH T st x j / (Real.sqrt T.t : ℂ)
            (∑ j ∈ Finset.univ.erase i, (star (tilePhysH T st i j * tileDiagU T st j) * (tilePhysH T st i j * b0 j)).re) ^ 2 +
            (∑ j ∈ Finset.univ.erase i, (star (tilePhysH T st i j * tileDiagU T st j) * (d0 j * b0 j)).re) ^ 2 ≤
            T.Mcap * ∑ j : Torus3D H.L, (‖tilePhysH T st i j‖ ^ 2 * (‖slotGamma T st x ξ (omegaNextFlip T ω' x)‖ ^ 2 * ‖tilePhysH T st j x‖ ^ 4 / T.t ^ 2) +
              ‖slotGamma T st x ξ (omegaNextFlip T ω' x)‖ ^ 4 * ‖tilePhysH T st i x‖ ^ 2 * ‖tilePhysH T st x j‖ ^ 6 / T.t ^ 3) := fun ξ u => by
          intro ω' d0 b0
          have h1 := add_le_add (hcs_v (fun j => tilePhysH T st i j * b0 j)) (hcs_v (fun j => d0 j * b0 j))
          rw [← mul_add, ← Finset.sum_add_distrib] at h1
          refine h1.trans_eq (congrArg (T.Mcap * ·) (Finset.sum_congr rfl fun j _ => ?_))
          dsimp only [d0, b0]; unfold stepIdealC; simp only [hx_nt, and_self, ↓reduceIte]
          simp only [norm_mul, norm_div, norm_neg, Complex.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, div_pow, Real.sq_sqrt ht0.le, hsym j]; ring
        have havg := avg_over_aux_and_rest_of_nextFlip T st0 initSign A_pass hk ω hstop hx_rem hx_act idx
          (fun ξ f => T.Mcap * ∑ j : Torus3D H.L, (‖tilePhysH T st i j‖ ^ 2 * (‖slotGamma T st x ξ f‖ ^ 2 * ‖tilePhysH T st j x‖ ^ 4 / T.t ^ 2) +
            ‖slotGamma T st x ξ f‖ ^ 4 * ‖tilePhysH T st i x‖ ^ 2 * ‖tilePhysH T st x j‖ ^ 6 / T.t ^ 3))
        simp only [smul_eq_mul, one_div] at havg
        calc _ ≤ (2⁻¹ : ℝ) * ∑ ξ : Bool, ∑ u, wt u * (T.Mcap * ∑ j : Torus3D H.L,
              (‖tilePhysH T st i j‖ ^ 2 * (‖slotGamma T st x ξ (omegaNextFlip T (stepOverride T st0 initSign A_pass k hk ω idx ξ u) x)‖ ^ 2 * ‖tilePhysH T st j x‖ ^ 4 / T.t ^ 2) +
               ‖slotGamma T st x ξ (omegaNextFlip T (stepOverride T st0 initSign A_pass k hk ω idx ξ u) x)‖ ^ 4 * ‖tilePhysH T st i x‖ ^ 2 * ‖tilePhysH T st x j‖ ^ 6 / T.t ^ 3)) :=
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ξ _ => Finset.sum_le_sum fun u _ => mul_le_mul_of_nonneg_left (hpt ξ u) (hwt_nn u)) (by norm_num)
          _ = _ := by
              rw [havg]; dsimp only [Eγ2, Eγ4]
              have hpull : (2⁻¹ : ℝ) * ∑ ξ : Bool, ∑ f : Bool, Replay.flipStepWeight P.q s f *
                    (T.Mcap * ∑ j : Torus3D H.L,
                      (‖tilePhysH T st i j‖ ^ 2 * (‖slotGamma T st x ξ f‖ ^ 2 * ‖tilePhysH T st j x‖ ^ 4 / T.t ^ 2) +
                       ‖slotGamma T st x ξ f‖ ^ 4 * ‖tilePhysH T st i x‖ ^ 2 * ‖tilePhysH T st x j‖ ^ 6 / T.t ^ 3)) =
                  T.Mcap * ((2⁻¹ : ℝ) * ∑ ξ : Bool, ∑ f : Bool, Replay.flipStepWeight P.q s f *
                    ∑ j : Torus3D H.L,
                      (‖tilePhysH T st i j‖ ^ 2 * (‖slotGamma T st x ξ f‖ ^ 2 * ‖tilePhysH T st j x‖ ^ 4 / T.t ^ 2) +
                       ‖slotGamma T st x ξ f‖ ^ 4 * ‖tilePhysH T st i x‖ ^ 2 * ‖tilePhysH T st x j‖ ^ 6 / T.t ^ 3)) := by
                simp_rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
              rw [hpull, avg_sum_add_comm]; congr 1; congr 1
              · refine Finset.sum_congr rfl fun j _ => ?_; simp only [one_div, Finset.mul_sum, Finset.sum_mul, Finset.sum_div]
                exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
              · refine Finset.sum_congr rfl fun j _ => ?_; simp only [one_div, Finset.mul_sum, Finset.sum_mul, Finset.sum_div]
                exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
      · rw [ite_eq_right hx_act, mul_zero]; have ht : (st.curSt.site x).kind = .terminal := by by_contra h; exact hx_act (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
        simp [stepIdealC, ht]
    refine (Finset.sum_le_sum fun idx _ => hslot idx).trans ?_
    rw [← Finset.mul_sum, sum_remSlots_idx_eq st.remSlots hnd hlen (fun x => if x ∈ st.curSt.activeSet then
      (∑ j : Torus3D H.L, ‖tilePhysH T st i j‖ ^ 2 * (Eγ2 x * ‖tilePhysH T st j x‖ ^ 4 / T.t ^ 2)) +
      (∑ j : Torus3D H.L, Eγ4 x * ‖tilePhysH T st i x‖ ^ 2 * ‖tilePhysH T st x j‖ ^ 6 / T.t ^ 3) else 0),
      ← Finset.sum_filter, show st.remSlots.toFinset.filter (fun x => x ∈ st.curSt.activeSet) = R by ext x; simp [R],
      Finset.sum_add_distrib, Finset.sum_comm]
    have hrew : (∑ j : Torus3D H.L, ∑ x ∈ R, ‖tilePhysH T st i j‖ ^ 2 * (Eγ2 x * ‖tilePhysH T st j x‖ ^ 4 / T.t ^ 2)) +
        ∑ x ∈ R, ∑ j : Torus3D H.L, Eγ4 x * ‖tilePhysH T st i x‖ ^ 2 * ‖tilePhysH T st x j‖ ^ 6 / T.t ^ 3 =
        (∑ j : Torus3D H.L, ‖tilePhysH T st i j‖ ^ 2 * ∑ x ∈ R, Eγ2 x * ‖tilePhysH T st j x‖ ^ 4 / T.t ^ 2) +
        ∑ x ∈ R, ∑ j : Torus3D H.L, Eγ4 x * ‖tilePhysH T st i x‖ ^ 2 * ‖tilePhysH T st x j‖ ^ 6 / T.t ^ 3 := by
      congr 1; exact Finset.sum_congr rfl fun j _ => (Finset.mul_sum _ _ _).symm
    rw [hrew]
    have hHrat : H0 * T.Hscale / T.t = H0 * T.t ^ Freedman.deltaPar := by
      unfold TileConfig.Hscale; rw [Real.rpow_add ht0, Real.rpow_one]; field_simp [ht0.ne']
    calc _ ≤ T.Mcap * ((2 * P.w + C_γ4 * C_pre ^ 2) * C_row * (H0 * T.Hscale) / T.t) := mul_le_mul_of_nonneg_left hpm hMc_nn
      _ = T.Mcap * ((2 * P.w + C_γ4 * C_pre ^ 2) * C_row * (H0 * T.Hscale / T.t)) := by ring
      _ = T.Mcap * ((2 * P.w + C_γ4 * C_pre ^ 2) * C_row * (H0 * T.t ^ Freedman.deltaPar)) := by rw [hHrat]
      _ ≤ T.Mcap * ((2 + C_γ4 * C_pre ^ 2) * C_row * (H0 * (T.t ^ (200 * Freedman.sPar) * T.Mcap))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul (mul_le_mul_of_nonneg_right (by linarith [P.hw_lt_quarter]) (by positivity))
            (mul_le_mul_of_nonneg_left htd_Mc (by positivity)) (by positivity) (by positivity)) hMc_nn
      _ = _ := by ring
  have hcomb : ∀ idx ξ u, let x := st.remSlots[idx.val]'(by rw [hlen]; exact idx.isLt); let ω' := stepOverride T st0 initSign A_pass k hk ω idx ξ u
      let d0 := fun j => (-(stepIdealC T st x ξ ω' 0 0)) * tilePhysH T st i x * tilePhysH T st x j
      let b0 := fun j => (-(stepIdealC T st x ξ ω' 0 0)) * tilePhysH T st j x * tilePhysH T st x j / (Real.sqrt T.t : ℂ)
      let Z0 := TrialConc.defectVecInc (fun j => tilePhysH T st i j) d0 (tileDiagU T st) b0
      (∑ j ∈ Finset.univ.erase i, (star (tilePhysH T st i j * tileDiagU T st j) * Z0 j).re) ^ 2 ≤
        3 * (∑ j ∈ Finset.univ.erase i, (star (tilePhysH T st i j * tileDiagU T st j) * (d0 j * tileDiagU T st j)).re) ^ 2 +
        3 * ((∑ j ∈ Finset.univ.erase i, (star (tilePhysH T st i j * tileDiagU T st j) * (tilePhysH T st i j * b0 j)).re) ^ 2 +
             (∑ j ∈ Finset.univ.erase i, (star (tilePhysH T st i j * tileDiagU T st j) * (d0 j * b0 j)).re) ^ 2) := fun idx ξ u => by
    intro x ω' d0 b0 Z0
    have heq : ∑ j ∈ Finset.univ.erase i, (star (tilePhysH T st i j * tileDiagU T st j) * Z0 j).re =
        (∑ j ∈ Finset.univ.erase i, (star (tilePhysH T st i j * tileDiagU T st j) * (d0 j * tileDiagU T st j)).re) +
        (∑ j ∈ Finset.univ.erase i, (star (tilePhysH T st i j * tileDiagU T st j) * (tilePhysH T st i j * b0 j)).re) +
        (∑ j ∈ Finset.univ.erase i, (star (tilePhysH T st i j * tileDiagU T st j) * (d0 j * b0 j)).re) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by dsimp only [Z0, TrialConc.defectVecInc]; rw [mul_add, mul_add, Complex.add_re, Complex.add_re]
    rw [heq]; have := h3r (∑ j ∈ Finset.univ.erase i, (star (tilePhysH T st i j * tileDiagU T st j) * (d0 j * tileDiagU T st j)).re)
      (∑ j ∈ Finset.univ.erase i, (star (tilePhysH T st i j * tileDiagU T st j) * (tilePhysH T st i j * b0 j)).re)
      (∑ j ∈ Finset.univ.erase i, (star (tilePhysH T st i j * tileDiagU T st j) * (d0 j * b0 j)).re); linarith
  have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin (T.numSlots - k)))) fun idx _ => mul_le_mul_of_nonneg_left (Finset.sum_le_sum (s := (Finset.univ : Finset Bool)) fun ξ _ => Finset.sum_le_sum (s := Finset.univ) fun u _ =>
    mul_le_mul_of_nonneg_left (hcomb idx ξ u) (hwt_nn u)) (by norm_num : (0 : ℝ) ≤ 2⁻¹)
  have hadd2 : ∀ F G : Fin (T.numSlots - k) → Bool → ((c : {c // c ∈ Srest}) → TileVal H.L T.numSlots T.U_phys (H.m - s) c.1) → ℝ,
      ∑ idx, (2⁻¹ : ℝ) * ∑ ξ, ∑ u, wt u * (3 * F idx ξ u + 3 * G idx ξ u) =
      3 * (∑ idx, (2⁻¹ : ℝ) * ∑ ξ, ∑ u, wt u * F idx ξ u) + 3 * (∑ idx, (2⁻¹ : ℝ) * ∑ ξ, ∑ u, wt u * G idx ξ u) := fun F G => by
    simp_rw [mul_add, Finset.sum_add_distrib, mul_add, Finset.sum_add_distrib]
    have hfac3 : ∀ f : Fin (T.numSlots - k) → Bool → ((c : {c // c ∈ Srest}) → TileVal H.L T.numSlots T.U_phys (H.m - s) c.1) → ℝ,
        ∑ idx, (2⁻¹ : ℝ) * ∑ ξ, ∑ u, wt u * (3 * f idx ξ u) = 3 * ∑ idx, (2⁻¹ : ℝ) * ∑ ξ, ∑ u, wt u * f idx ξ u := fun f => by
      simp_rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    rw [hfac3 F, hfac3 G]
  rw [hadd2] at hsum
  have h1 := mul_le_mul_of_nonneg_left hd0U_sq (by norm_num : (0 : ℝ) ≤ 3)
  have h2 := mul_le_mul_of_nonneg_left hhbdb_sq (by norm_num : (0 : ℝ) ≤ 3)
  refine hsum.trans ((add_le_add h1 h2).trans_eq ?_)
  dsimp only [C_8, C_row, C_γ4, H0]; ring

/-- Factored expected vanished-set `S_i` sum `∑ 𝔼[V_S]` for `step_S_var_sum_le`. -/
private lemma step_S_var_Vtot_le {A_pass C_pre : ℝ} {B_cap : ℕ} {T : TileConfig P H s l}
    (st0 : GlobalStageState H.L) (initSign : Torus3D H.L → Bool)
    {k : ℕ} (hk : k < T.numSlots) (hB : T.B_cap ≤ B_cap)
    {i : Torus3D H.L} (ω : TileOmega P H T)
    (hstop : (runTilePrefix T st0 initSign A_pass k ω).stopped = false)
    (hpre : TilePrestateCond P H T A_pass C_pre (runTilePrefix T st0 initSign A_pass k ω))
    (hsm : TileStepSmallParams P H T C_pre)
    (Ztot : ℝ)
    (hZ_tot :
      let st := runTilePrefix T st0 initSign A_pass k ω
      have hlen : st.remSlots.length = T.numSlots - k := (runTilePrefix_remSlots_invariants T st0 initSign A_pass k ω).1 hstop hk.le
      let Srest := stepRestCoords T st0 initSign A_pass k hk ω
      let wt := fun u : (c : {c // c ∈ Srest}) → TileVal H.L T.numSlots T.U_phys (H.m - s) c.1 => ∏ c, (tileP T).margin c.1 (u c)
      ∑ idx : Fin (T.numSlots - k), (2⁻¹ : ℝ) * ∑ ξ : Bool, ∑ u, wt u *
        (let x := st.remSlots[idx.val]'(by rw [hlen]; exact idx.isLt); let ω' := stepOverride T st0 initSign A_pass k hk ω idx ξ u
         if i ∈ st.curSt.activeSet \ stepZdel T st x ω' then
           ∑ j ∈ Finset.univ.erase i, ‖TrialConc.defectVecInc (fun j => tilePhysH T st i j) (fun j => stepFillH T st x ξ ω' i j) (tileDiagU T st) (fun j => stepFillU T st x ξ ω' j) j‖ ^ 2 else 0) ≤
        Ztot * T.Mcap) :
    let st := runTilePrefix T st0 initSign A_pass k ω
    have hlen : st.remSlots.length = T.numSlots - k := (runTilePrefix_remSlots_invariants T st0 initSign A_pass k ω).1 hstop hk.le
    let Srest := stepRestCoords T st0 initSign A_pass k hk ω
    let wt := fun u : (c : {c // c ∈ Srest}) → TileVal H.L T.numSlots T.U_phys (H.m - s) c.1 => ∏ c, (tileP T).margin c.1 (u c)
    let C_col := physColConst C_pre P.c_r P.C_r P.c_A P.C_A
    let M5 : ℝ := (5 * ((B_cap + 1 : ℕ) : ℝ)) ^ 3
    ∑ idx : Fin (T.numSlots - k), (2⁻¹ : ℝ) * ∑ ξ : Bool, ∑ u, wt u *
        (let x := st.remSlots[idx.val]'(by rw [hlen]; exact idx.isLt); let ω' := stepOverride T st0 initSign A_pass k hk ω idx ξ u
         if i ∈ st.curSt.activeSet \ stepZdel T st x ω' then
           ∑ j ∈ stepZdel T st x ω', ‖(tilePhysH T st i j + stepFillH T st x ξ ω' i j) * (tileDiagU T st j + stepFillU T st x ξ ω' j)‖ ^ 2 else 0) ≤
      (4 * C_pre ^ 2 * C_col ^ 2 * M5 + 2 * Ztot) * T.Mcap := by
  intro st hlen Srest wt C_col M5
  have ht0 := T.t_pos; have ht1 := T.t_le_one; have hcr := P.hcr_pos; have hcA := P.hcA_pos
  have hC0 : 0 < C_pre := lt_of_lt_of_le zero_lt_one hpre.hC_ge1
  have hMc_nn : 0 ≤ T.Mcap := by unfold TileConfig.Mcap; positivity
  have hwt_nn : ∀ u, 0 ≤ wt u := fun u => Finset.prod_nonneg fun c _ => (tileP T).margin_nonneg c.1 (u c)
  have hnd : st.remSlots.Nodup := (runTilePrefix_remSlots_invariants T st0 initSign A_pass k ω).2
  have han := tilePrestate_physH_analytic_bounds hpre
  set m_ball : ℝ := (((2 * ((T.B_cap + 1) * T.R0) + 1) ^ 3 : ℕ) : ℝ)
  have hB_cast : ((T.B_cap + 1 : ℕ) : ℝ) ≤ ((B_cap + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ hB
  have hm_B : m_ball ≤ M5 * T.t ^ (-(3 * Freedman.uPar)) :=
    (m_ball_rpow_le T).trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (by push_cast at hB_cast ⊢; linarith) 3) (Real.rpow_nonneg ht0.le _))
  set Vtot := 4 * C_pre ^ 2 * C_col ^ 2 * M5 + 2 * Ztot
  have hVhU : ∑ idx : Fin (T.numSlots - k), (2⁻¹ : ℝ) * ∑ ξ : Bool, ∑ u, wt u *
        (let x := st.remSlots[idx.val]'(by rw [hlen]; exact idx.isLt); let ω' := stepOverride T st0 initSign A_pass k hk ω idx ξ u
         if i ∈ st.curSt.activeSet \ stepZdel T st x ω' then ∑ j ∈ stepZdel T st x ω', ‖tilePhysH T st i j * tileDiagU T st j‖ ^ 2 else 0) ≤
      2 * C_pre ^ 2 * C_col ^ 2 * M5 * T.Mcap := by
    have hslot : ∀ idx : Fin (T.numSlots - k), let x := st.remSlots[idx.val]'(by rw [hlen]; exact idx.isLt)
        (2⁻¹ : ℝ) * ∑ ξ : Bool, ∑ u, wt u *
          (let ω' := stepOverride T st0 initSign A_pass k hk ω idx ξ u
           if i ∈ st.curSt.activeSet \ stepZdel T st x ω' then ∑ j ∈ stepZdel T st x ω', ‖tilePhysH T st i j * tileDiagU T st j‖ ^ 2 else 0) ≤
        2 * C_pre ^ 2 * T.t ^ (1 - 2 * Freedman.aPar) * ∑ δ ∈ cascadeDispBall T, ‖tilePhysH T st i (x + δ)‖ ^ 2 := fun idx => by
      intro x; have hx_rem : x ∈ st.remSlots := List.getElem_mem _
      by_cases hx_act : x ∈ st.curSt.activeSet
      · have hper : ∀ ξ : Bool, ∑ u, wt u * (let ω' := stepOverride T st0 initSign A_pass k hk ω idx ξ u
            if i ∈ st.curSt.activeSet \ stepZdel T st x ω' then ∑ j ∈ stepZdel T st x ω', ‖tilePhysH T st i j * tileDiagU T st j‖ ^ 2 else 0) ≤
            2 * C_pre ^ 2 * T.t ^ (1 - 2 * Freedman.aPar) * ∑ δ ∈ cascadeDispBall T, ‖tilePhysH T st i (x + δ)‖ ^ 2 := fun ξ => by
          have hpt : ∀ u, (let ω' := stepOverride T st0 initSign A_pass k hk ω idx ξ u
              if i ∈ st.curSt.activeSet \ stepZdel T st x ω' then ∑ j ∈ stepZdel T st x ω', ‖tilePhysH T st i j * tileDiagU T st j‖ ^ 2 else 0) ≤
              (if (stepZdel T st x (stepOverride T st0 initSign A_pass k hk ω idx ξ u)).Nonempty then C_pre ^ 2 * ∑ δ ∈ cascadeDispBall T, ‖tilePhysH T st i (x + δ)‖ ^ 2 else 0) := fun u => by
            dsimp only; set ω' := stepOverride T st0 initSign A_pass k hk ω idx ξ u
            split_ifs with hsurv hne
            · have hdec := stepTileExec_step_decomp st0 initSign hk ω hstop hpre hsm idx ξ u
              calc ∑ j ∈ stepZdel T st x ω', ‖tilePhysH T st i j * tileDiagU T st j‖ ^ 2
                  ≤ ∑ j ∈ stepZdel T st x ω', C_pre ^ 2 * ‖tilePhysH T st i j‖ ^ 2 := Finset.sum_le_sum fun j hj => by
                    have hjA := hdec.2.1 hj; rw [norm_mul, mul_pow, mul_comm]
                    have ha1 : T.t ^ Freedman.aStarPar ≤ 1 := Real.rpow_le_one ht0.le ht1 (by unfold Freedman.aStarPar Freedman.sPar; norm_num)
                    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) ((hpre.hU_cap j hjA).trans (by nlinarith)) 2) (sq_nonneg _)
                _ = C_pre ^ 2 * ∑ j ∈ stepZdel T st x ω', ‖tilePhysH T st i j‖ ^ 2 := (Finset.mul_sum _ _ _).symm
                _ ≤ C_pre ^ 2 * ∑ δ ∈ cascadeDispBall T, ‖tilePhysH T st i (x + δ)‖ ^ 2 := by
                    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
                    rw [← sum_cascadeDispBall_of_subset hdec.2.2.1 (fun j => ‖tilePhysH T st i j‖ ^ 2)]
                    exact Finset.sum_le_sum fun δ _ => by split_ifs <;> [exact le_rfl; positivity]
            · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]
            · positivity
            · exact le_rfl
          refine (Finset.sum_le_sum fun u _ => mul_le_mul_of_nonneg_left (hpt u) (hwt_nn u)).trans ?_
          have heq : ∑ u, wt u * (if (stepZdel T st x (stepOverride T st0 initSign A_pass k hk ω idx ξ u)).Nonempty then C_pre ^ 2 * ∑ δ ∈ cascadeDispBall T, ‖tilePhysH T st i (x + δ)‖ ^ 2 else 0) =
              (∑ u ∈ Finset.univ.filter (fun u => (stepZdel T st x (stepOverride T st0 initSign A_pass k hk ω idx ξ u)).Nonempty), wt u) * (C_pre ^ 2 * ∑ δ ∈ cascadeDispBall T, ‖tilePhysH T st i (x + δ)‖ ^ 2) := by
            rw [Finset.sum_mul, Finset.sum_filter]; exact Finset.sum_congr rfl fun u _ => by split_ifs <;> ring
          rw [heq]; exact (mul_le_mul_of_nonneg_right (prob_stepZdel_nonempty_le T st0 initSign A_pass hk ω hstop hx_rem hx_act idx ξ) (by positivity)).trans_eq (by ring)
        have hs := Finset.sum_le_sum fun ξ (_ : ξ ∈ Finset.univ) => hper ξ
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_bool, nsmul_eq_mul, Nat.cast_ofNat] at hs
        have := mul_le_mul_of_nonneg_left hs (by norm_num : (0 : ℝ) ≤ 2⁻¹); linarith
      · have ht : (st.curSt.site x).kind = .terminal := by by_contra h; exact hx_act (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
        simp [stepZdel, ht]; exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    refine (Finset.sum_le_sum fun idx _ => hslot idx).trans ?_
    rw [sum_remSlots_idx_eq st.remSlots hnd hlen (fun x => 2 * C_pre ^ 2 * T.t ^ (1 - 2 * Freedman.aPar) * ∑ δ ∈ cascadeDispBall T, ‖tilePhysH T st i (x + δ)‖ ^ 2)]
    refine (Finset.sum_le_univ_sum_of_nonneg fun _ => mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _)).trans ?_
    rw [← Finset.mul_sum, Finset.sum_comm]
    have hcb : ((cascadeDispBall T).card : ℝ) ≤ m_ball := by dsimp only [m_ball]; exact_mod_cast card_cascadeDispBall_le T
    have htd_Mc1 : T.t ^ Freedman.deltaPar ≤ T.Mcap := by
      unfold TileConfig.Mcap
      have hexp : T.rExp - P.d_col ≤ Freedman.deltaPar := by
        have hhi := (tileConfig_rExp_bounds T).2.1
        have : Freedman.deltaPar / 2 + Freedman.etaPar / 4 ≤ Freedman.deltaPar := by unfold Freedman.deltaPar Freedman.etaPar; norm_num
        linarith [P.hd_col_pos]
      exact (Real.rpow_le_rpow_of_exponent_ge ht0 ht1 hexp).trans (by linarith [Real.rpow_pos_of_pos ht0 (T.rExp - P.d_col)])
    have hpow : T.t ^ (1 - 2 * Freedman.aPar) * T.t ^ (-(3 * Freedman.uPar)) ≤ T.Mcap := by
      rw [← Real.rpow_add ht0]
      exact (Real.rpow_le_rpow_of_exponent_ge ht0 ht1 (by unfold Freedman.deltaPar Freedman.aPar Freedman.uPar; norm_num)).trans htd_Mc1
    have hdd : ∑ δ ∈ cascadeDispBall T, ∑ x : Torus3D H.L, ‖tilePhysH T st i (x + δ)‖ ^ 2 ≤ m_ball * C_col ^ 2 := by
      calc _ ≤ ∑ _δ ∈ cascadeDispBall T, C_col ^ 2 := Finset.sum_le_sum fun δ _ => by rw [sum_torus_add_right δ (fun y => ‖tilePhysH T st i y‖ ^ 2)]; exact han.2.2.1 i
        _ = ((cascadeDispBall T).card : ℝ) * C_col ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]
        _ ≤ m_ball * C_col ^ 2 := mul_le_mul_of_nonneg_right hcb (sq_nonneg _)
    calc _ ≤ (2 * C_pre ^ 2 * T.t ^ (1 - 2 * Freedman.aPar)) * (m_ball * C_col ^ 2) := mul_le_mul_of_nonneg_left hdd (by positivity)
      _ ≤ (2 * C_pre ^ 2 * T.t ^ (1 - 2 * Freedman.aPar)) * ((M5 * T.t ^ (-(3 * Freedman.uPar))) * C_col ^ 2) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hm_B (sq_nonneg _)) (by positivity)
      _ = 2 * C_pre ^ 2 * C_col ^ 2 * M5 * (T.t ^ (1 - 2 * Freedman.aPar) * T.t ^ (-(3 * Freedman.uPar))) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hpow (by positivity)
  have hpt : ∀ idx ξ u, let x := st.remSlots[idx.val]'(by rw [hlen]; exact idx.isLt); let ω' := stepOverride T st0 initSign A_pass k hk ω idx ξ u
      (if i ∈ st.curSt.activeSet \ stepZdel T st x ω' then
        ∑ j ∈ stepZdel T st x ω', ‖(tilePhysH T st i j + stepFillH T st x ξ ω' i j) * (tileDiagU T st j + stepFillU T st x ξ ω' j)‖ ^ 2 else 0) ≤
      2 * (if i ∈ st.curSt.activeSet \ stepZdel T st x ω' then ∑ j ∈ stepZdel T st x ω', ‖tilePhysH T st i j * tileDiagU T st j‖ ^ 2 else 0) +
      2 * (if i ∈ st.curSt.activeSet \ stepZdel T st x ω' then
        ∑ j ∈ Finset.univ.erase i, ‖TrialConc.defectVecInc (fun j => tilePhysH T st i j) (fun j => stepFillH T st x ξ ω' i j) (tileDiagU T st) (fun j => stepFillU T st x ξ ω' j) j‖ ^ 2 else 0) := fun idx ξ u => by
    intro x ω'; split_ifs with hsurv
    · have hiZ : i ∉ stepZdel T st x ω' := (Finset.mem_sdiff.mp hsurv).2
      have hsub : stepZdel T st x ω' ⊆ Finset.univ.erase i := fun j hj => Finset.mem_erase.mpr ⟨fun h => hiZ (h ▸ hj), Finset.mem_univ _⟩
      calc _ ≤ 2 * (∑ j ∈ stepZdel T st x ω', ‖tilePhysH T st i j * tileDiagU T st j‖ ^ 2) +
            2 * ∑ j ∈ stepZdel T st x ω', ‖TrialConc.defectVecInc (fun j => tilePhysH T st i j) (fun j => stepFillH T st x ξ ω' i j) (tileDiagU T st) (fun j => stepFillU T st x ξ ω' j) j‖ ^ 2 := by
            rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
            refine Finset.sum_le_sum fun j _ => ?_
            have hprod : (tilePhysH T st i j + stepFillH T st x ξ ω' i j) * (tileDiagU T st j + stepFillU T st x ξ ω' j) =
                tilePhysH T st i j * tileDiagU T st j + TrialConc.defectVecInc (fun j => tilePhysH T st i j) (fun j => stepFillH T st x ξ ω' i j) (tileDiagU T st) (fun j => stepFillU T st x ξ ω' j) j := by
              unfold TrialConc.defectVecInc; ring
            rw [hprod]; exact (TrialConc.norm_add_sq_and_pow_four_le _ _).1
        _ ≤ _ := add_le_add le_rfl (mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => sq_nonneg _) (by norm_num))
    · simp
  have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin (T.numSlots - k)))) fun idx _ => mul_le_mul_of_nonneg_left (Finset.sum_le_sum (s := (Finset.univ : Finset Bool)) fun ξ _ => Finset.sum_le_sum (s := Finset.univ) fun u _ =>
    mul_le_mul_of_nonneg_left (hpt idx ξ u) (hwt_nn u)) (by norm_num : (0 : ℝ) ≤ 2⁻¹)
  have hadd2 : ∀ F G : Fin (T.numSlots - k) → Bool → ((c : {c // c ∈ Srest}) → TileVal H.L T.numSlots T.U_phys (H.m - s) c.1) → ℝ,
      ∑ idx, (2⁻¹ : ℝ) * ∑ ξ, ∑ u, wt u * (2 * F idx ξ u + 2 * G idx ξ u) =
      2 * (∑ idx, (2⁻¹ : ℝ) * ∑ ξ, ∑ u, wt u * F idx ξ u) + 2 * (∑ idx, (2⁻¹ : ℝ) * ∑ ξ, ∑ u, wt u * G idx ξ u) := fun F G => by
    simp_rw [mul_add, Finset.sum_add_distrib, mul_add, Finset.sum_add_distrib]
    have hfac2 : ∀ f : Fin (T.numSlots - k) → Bool → ((c : {c // c ∈ Srest}) → TileVal H.L T.numSlots T.U_phys (H.m - s) c.1) → ℝ,
        ∑ idx, (2⁻¹ : ℝ) * ∑ ξ, ∑ u, wt u * (2 * f idx ξ u) = 2 * ∑ idx, (2⁻¹ : ℝ) * ∑ ξ, ∑ u, wt u * f idx ξ u := fun f => by
      simp_rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    rw [hfac2 F, hfac2 G]
  rw [hadd2] at hsum
  exact hsum.trans ((add_le_add (mul_le_mul_of_nonneg_left hVhU (by norm_num)) (mul_le_mul_of_nonneg_left hZ_tot (by norm_num))).trans_eq (by ring))
-- 3. Combine pointwise `(Δ ω')^2` into the 4 pieces!

/-- Factored pointwise `(ΔS_i)²` bound for `step_S_var_sum_le`. -/
private lemma step_S_var_pt_sq_le {A_pass C_pre : ℝ} {B_cap : ℕ} {T : TileConfig P H s l}
    (st0 : GlobalStageState H.L) (initSign : Torus3D H.L → Bool)
    {k : ℕ} (hk : k < T.numSlots) (hB : T.B_cap ≤ B_cap)
    {i : Torus3D H.L} (hi : i ∈ T.Q_test) (ω : TileOmega P H T)
    (hstop : (runTilePrefix T st0 initSign A_pass k ω).stopped = false)
    (hpre : TilePrestateCond P H T A_pass C_pre (runTilePrefix T st0 initSign A_pass k ω))
    (hsm : TileStepSmallParams P H T C_pre)
    (hR0_strip : 2 * ((B_cap + 1 : ℕ) : ℝ) * (T.R0 : ℝ) ≤ (1 / 2 : ℝ) * T.t ^ (-3 : ℝ))
    (hCpre_exp : 8 * C_pre * T.t ^ (1.97 : ℝ) ≤ 1)
    (hiA : i ∈ (runTilePrefix T st0 initSign A_pass k ω).curSt.activeSet)
    (idx : Fin (T.numSlots - k)) (ξ : Bool)
    (u : (c : {c // c ∈ stepRestCoords T st0 initSign A_pass k hk ω}) → TileVal H.L T.numSlots T.U_phys (H.m - s) c.1) :
    let st := runTilePrefix T st0 initSign A_pass k ω
    have hlen : st.remSlots.length = T.numSlots - k := (runTilePrefix_remSlots_invariants T st0 initSign A_pass k ω).1 hstop hk.le
    let M5 : ℝ := (5 * ((B_cap + 1 : ℕ) : ℝ)) ^ 3
    let Zpt := constZptS B_cap C_pre P.c_r P.C_r P.c_A P.C_A
    let Vpt := 2 * M5 * C_pre ^ 4 + 2 * Zpt
    let x := st.remSlots[idx.val]'(by rw [hlen]; exact idx.isLt)
    let ω' := stepOverride T st0 initSign A_pass k hk ω idx ξ u
    let d0 := fun j => (-(stepIdealC T st x ξ ω' 0 0)) * tilePhysH T st i x * tilePhysH T st x j
    let b0 := fun j => (-(stepIdealC T st x ξ ω' 0 0)) * tilePhysH T st j x * tilePhysH T st x j / (Real.sqrt T.t : ℂ)
    let Z := TrialConc.defectVecInc (fun j => tilePhysH T st i j) (fun j => stepFillH T st x ξ ω' i j) (tileDiagU T st) (fun j => stepFillU T st x ξ ω' j)
    let Z0 := TrialConc.defectVecInc (fun j => tilePhysH T st i j) d0 (tileDiagU T st) b0
    ((runTilePrefix T st0 initSign A_pass (k + 1) ω').recS i - (runTilePrefix T st0 initSign A_pass k ω').recS i) ^ 2 ≤
      16 * (∑ j ∈ Finset.univ.erase i, (star (tilePhysH T st i j * tileDiagU T st j) * Z0 j).re) ^ 2 +
      16 * T.Mcap * (if i ∈ st.curSt.activeSet \ stepZdel T st x ω' then ∑ j : Torus3D H.L, ‖Z j - Z0 j‖ ^ 2 else 0) +
      4 * (Zpt * T.t ^ (200 * Freedman.sPar) * T.Mcap) * (if i ∈ st.curSt.activeSet \ stepZdel T st x ω' then ∑ j ∈ Finset.univ.erase i, ‖Z j‖ ^ 2 else 0) +
      4 * (Vpt * T.t ^ (200 * Freedman.sPar) * T.Mcap) * (if i ∈ st.curSt.activeSet \ stepZdel T st x ω' then
        ∑ j ∈ stepZdel T st x ω', ‖(tilePhysH T st i j + stepFillH T st x ξ ω' i j) * (tileDiagU T st j + stepFillU T st x ξ ω' j)‖ ^ 2 else 0) := by
  intro st hlen M5 Zpt Vpt
  have ht0 := T.t_pos; have ht1 := T.t_le_one; have hcr := P.hcr_pos; have hcA := P.hcA_pos
  have hC0 : 0 < C_pre := lt_of_lt_of_le zero_lt_one hpre.hC_ge1
  have hMc_nn : 0 ≤ T.Mcap := by unfold TileConfig.Mcap; positivity
  have hZpt_nn : 0 ≤ Zpt := (constS_pos B_cap hpre.hC_ge1 hcr P.hcr_le hcA P.hcA_le).1.le
  have han := tilePrestate_physH_analytic_bounds hpre
  have hB_cast : ((T.B_cap + 1 : ℕ) : ℝ) ≤ ((B_cap + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ hB
  have hSi_Mc : TrialUpdates.weightedDefectS (tilePhysH T st) (tileDiagU T st) i ≤ T.Mcap := hpre.hS_test i hi hiA
  have htd_Mc : T.t ^ Freedman.deltaPar ≤ T.t ^ (200 * Freedman.sPar) * T.Mcap := by
    unfold TileConfig.Mcap
    have hexp : 200 * Freedman.sPar + (T.rExp - P.d_col) ≤ Freedman.deltaPar := by
      have hhi := (tileConfig_rExp_bounds T).2.1
      have : 200 * Freedman.sPar + (Freedman.deltaPar / 2 + Freedman.etaPar / 4) ≤ Freedman.deltaPar := by
        unfold Freedman.sPar Freedman.deltaPar Freedman.etaPar; norm_num
      linarith [P.hd_col_pos]
    exact (Real.rpow_le_rpow_of_exponent_ge ht0 ht1 hexp).trans (by
      rw [Real.rpow_add ht0, mul_left_comm]
      linarith [mul_pos (Real.rpow_pos_of_pos ht0 (200 * Freedman.sPar)) (Real.rpow_pos_of_pos ht0 (T.rExp - P.d_col))])
  intro x ω' d0 b0 Z Z0
  have hdec := stepTileExec_step_decomp st0 initSign hk ω hstop hpre hsm idx ξ u
  have hpref := (runTilePrefix_stepOverride_eq T st0 initSign A_pass hk ω idx ξ u).1
  have hΔeq : (runTilePrefix T st0 initSign A_pass (k + 1) ω').recS i - (runTilePrefix T st0 initSign A_pass k ω').recS i =
      if i ∈ st.curSt.activeSet \ stepZdel T st x ω' then
      (∑ j ∈ Finset.univ.erase i, (‖(tilePhysH T st i j + stepFillH T st x ξ ω' i j) * (tileDiagU T st j + stepFillU T st x ξ ω' j)‖ ^ 2 -
        ‖tilePhysH T st i j * tileDiagU T st j‖ ^ 2)) -
      ∑ j ∈ stepZdel T st x ω', ‖(tilePhysH T st i j + stepFillH T st x ξ ω' i j) * (tileDiagU T st j + stepFillU T st x ξ ω' j)‖ ^ 2 else 0 := by
    rw [hpref, hdec.2.2.2.2.2.2.1 i, hdec.1]
  rw [hΔeq]
  by_cases hsurv : i ∈ st.curSt.activeSet \ stepZdel T st x ω'
  · rw [ite_eq_left hsurv, ite_eq_left hsurv, ite_eq_left hsurv, ite_eq_left hsurv]
    have hx_rem : x ∈ st.remSlots := List.getElem_mem _
    by_cases hx_act : x ∈ st.curSt.activeSet
    · have hguard := runTilePrefix_coupled_guard_sep T st0 initSign A_pass k ω x hx_rem
      have hZ_l2 := step_S_Z_l2_pt_le hpre hsm hB hR0_strip hCpre_exp hx_rem hx_act hguard ξ ω' hi hsurv
      have hwd := TrialConc.weightedDefectStep_eq (fun j => tilePhysH T st i j) (fun j => stepFillH T st x ξ ω' i j)
        (tileDiagU T st) (fun j => stepFillU T st x ξ ω' j) i
      rw [Finset.sum_sub_distrib, hwd]
      set L0 := ∑ j ∈ Finset.univ.erase i, (star (tilePhysH T st i j * tileDiagU T st j) * Z0 j).re
      set Lerr := ∑ j ∈ Finset.univ.erase i, (star (tilePhysH T st i j * tileDiagU T st j) * (Z j - Z0 j)).re
      set Z2 := ∑ j ∈ Finset.univ.erase i, ‖Z j‖ ^ 2
      set V := ∑ j ∈ stepZdel T st x ω', ‖(tilePhysH T st i j + stepFillH T st x ξ ω' i j) * (tileDiagU T st j + stepFillU T st x ξ ω' j)‖ ^ 2
      have hLsplit : ∑ j ∈ Finset.univ.erase i, (star (tilePhysH T st i j * tileDiagU T st j) * Z j).re = L0 + Lerr := by
        dsimp only [L0, Lerr]; rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ => by rw [← Complex.add_re, ← mul_add, add_sub_cancel]
      rw [hLsplit]
      have h4r_gen : ∀ a b c d : ℝ, (2 * (a + b) + c - d) ^ 2 ≤ 16 * a ^ 2 + 16 * b ^ 2 + 4 * c ^ 2 + 4 * d ^ 2 := fun a b c d => by
        nlinarith [sq_nonneg (2 * (a + b) - (c - d)), sq_nonneg (2 * a - 2 * b), sq_nonneg (c + d)]
      have h4r := h4r_gen L0 Lerr Z2 V
      have hLerr2 : Lerr ^ 2 ≤ T.Mcap * ∑ j : Torus3D H.L, ‖Z j - Z0 j‖ ^ 2 := by
        have h1 : |Lerr| ≤ ∑ j ∈ Finset.univ.erase i, ‖tilePhysH T st i j * tileDiagU T st j‖ * ‖Z j - Z0 j‖ :=
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => (Complex.abs_re_le_norm _).trans (by rw [norm_mul, norm_star]))
        have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ.erase i) (fun j => ‖tilePhysH T st i j * tileDiagU T st j‖) (fun j => ‖Z j - Z0 j‖)
        rw [← sq_abs]
        rw [show ∑ j ∈ Finset.univ.erase i, ‖tilePhysH T st i j * tileDiagU T st j‖ ^ 2 = TrialUpdates.weightedDefectS (tilePhysH T st) (tileDiagU T st) i from (weightedDefectS_eq_erase ..).symm] at hcs
        exact (pow_le_pow_left₀ (abs_nonneg _) h1 2).trans (hcs.trans (mul_le_mul hSi_Mc (Finset.sum_le_univ_sum_of_nonneg (s := Finset.univ.erase i) fun _ => sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _) hMc_nn))
      have hZ2_pt : Z2 ≤ Zpt * T.t ^ (200 * Freedman.sPar) * T.Mcap := (Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _).trans hZ_l2
      have hV_pt : V ≤ Vpt * T.t ^ (200 * Freedman.sPar) * T.Mcap := by
        have hZ_card : ((stepZdel T st x ω').card : ℝ) ≤ M5 * T.t ^ (-(3 * Freedman.uPar)) := by
          have hsub : stepZdel T st x ω' ⊆ Finset.univ.filter (fun z => ResetGeom.torusLinfDist H.L x z ≤ (T.B_cap + 1) * T.R0) :=
            fun z hz => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdec.2.2.1 z hz⟩
          have h1 : ((stepZdel T st x ω').card : ℝ) ≤ (((2 * ((T.B_cap + 1) * T.R0) + 1) ^ 3 : ℕ) : ℝ) := by
            exact_mod_cast (Finset.card_le_card hsub).trans (card_torusLinfBall_le H.L x ((T.B_cap + 1) * T.R0))
          exact h1.trans ((m_ball_rpow_le T).trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (by push_cast at hB_cast ⊢; linarith) 3) (Real.rpow_nonneg ht0.le _)))
        have hV1 : ∑ j ∈ stepZdel T st x ω', ‖tilePhysH T st i j * tileDiagU T st j‖ ^ 2 ≤ M5 * C_pre ^ 4 * T.t ^ (200 * Freedman.sPar) * T.Mcap := by
          have hpow : T.t ^ (-(3 * Freedman.uPar)) * T.t ≤ T.t ^ (200 * Freedman.sPar) * T.Mcap := by
            conv_lhs => rhs; rw [← Real.rpow_one T.t]
            rw [← Real.rpow_add ht0]
            exact (Real.rpow_le_rpow_of_exponent_ge ht0 ht1 (by unfold Freedman.deltaPar Freedman.uPar; norm_num)).trans htd_Mc
          calc _ ≤ ((stepZdel T st x ω').card : ℝ) * (C_pre ^ 4 * T.t) := by
                refine (Finset.sum_le_sum fun j hj => ?_).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul])
                have hjA := hdec.2.1 hj; rw [norm_mul, mul_pow]
                have h1 := pow_le_pow_left₀ (norm_nonneg _) (han.2.1 i j) 2; rw [mul_pow, Real.sq_sqrt ht0.le] at h1
                have ha1 : T.t ^ Freedman.aStarPar ≤ 1 := Real.rpow_le_one ht0.le ht1 (by unfold Freedman.aStarPar Freedman.sPar; norm_num)
                have hUj : ‖tileDiagU T st j‖ ≤ C_pre := (hpre.hU_cap j hjA).trans (by nlinarith [ha1, hC0])
                have h2 := pow_le_pow_left₀ (norm_nonneg _) hUj 2
                exact (mul_le_mul h1 h2 (sq_nonneg _) (by positivity)).trans_eq (by ring)
            _ ≤ (M5 * T.t ^ (-(3 * Freedman.uPar))) * (C_pre ^ 4 * T.t) := mul_le_mul_of_nonneg_right hZ_card (by positivity)
            _ = M5 * C_pre ^ 4 * (T.t ^ (-(3 * Freedman.uPar)) * T.t) := by ring
            _ ≤ M5 * C_pre ^ 4 * (T.t ^ (200 * Freedman.sPar) * T.Mcap) := mul_le_mul_of_nonneg_left hpow (by positivity)
            _ = _ := by ring
        calc V ≤ 2 * (∑ j ∈ stepZdel T st x ω', ‖tilePhysH T st i j * tileDiagU T st j‖ ^ 2) + 2 * (∑ j ∈ stepZdel T st x ω', ‖Z j‖ ^ 2) := by
              dsimp only [V]; rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
              refine Finset.sum_le_sum fun j _ => ?_
              have hprod : (tilePhysH T st i j + stepFillH T st x ξ ω' i j) * (tileDiagU T st j + stepFillU T st x ξ ω' j) = tilePhysH T st i j * tileDiagU T st j + Z j := by
                dsimp only [Z, TrialConc.defectVecInc]; ring
              rw [hprod]; exact (TrialConc.norm_add_sq_and_pow_four_le _ _).1
          _ ≤ 2 * (M5 * C_pre ^ 4 * T.t ^ (200 * Freedman.sPar) * T.Mcap) + 2 * (Zpt * T.t ^ (200 * Freedman.sPar) * T.Mcap) :=
              add_le_add (mul_le_mul_of_nonneg_left hV1 (by norm_num)) (mul_le_mul_of_nonneg_left ((Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _).trans hZ_l2) (by norm_num))
          _ = _ := by dsimp only [Vpt]; ring
      have hZsq : Z2 ^ 2 ≤ (Zpt * T.t ^ (200 * Freedman.sPar) * T.Mcap) * Z2 := by rw [sq]; exact mul_le_mul_of_nonneg_right hZ2_pt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      have hVsq : V ^ 2 ≤ (Vpt * T.t ^ (200 * Freedman.sPar) * T.Mcap) * V := by rw [sq]; exact mul_le_mul_of_nonneg_right hV_pt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      exact h4r.trans (add_le_add (add_le_add (add_le_add le_rfl ((mul_le_mul_of_nonneg_left hLerr2 (by norm_num)).trans_eq (by ring))) ((mul_le_mul_of_nonneg_left hZsq (by norm_num)).trans_eq (by ring))) ((mul_le_mul_of_nonneg_left hVsq (by norm_num)).trans_eq (by ring)))
    · have ht : (st.curSt.site x).kind = .terminal := by by_contra h; exact hx_act (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      have hH0 : ∀ a b, stepFillH T st x ξ ω' a b = 0 := fun _ _ => by unfold stepFillH; simp [stepDispC, ht]
      have hU0 : ∀ a, stepFillU T st x ξ ω' a = 0 := fun _ => by unfold stepFillU; simp [hH0]
      have hZ0 : stepZdel T st x ω' = ∅ := by unfold stepZdel; simp [ht]
      have hz : ∑ j ∈ Finset.univ.erase i, (‖(tilePhysH T st i j + stepFillH T st x ξ ω' i j) * (tileDiagU T st j + stepFillU T st x ξ ω' j)‖ ^ 2 -
          ‖tilePhysH T st i j * tileDiagU T st j‖ ^ 2) = 0 := Finset.sum_eq_zero fun j _ => by rw [hH0, hU0, add_zero, add_zero, sub_self]
      rw [hz, hZ0, Finset.sum_empty, sub_self, zero_pow two_ne_zero]
      exact add_nonneg (add_nonneg (add_nonneg (by positivity) (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _)))
        (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _))) (mul_nonneg (by positivity) le_rfl)
  · rw [ite_eq_right hsurv, ite_eq_right hsurv, ite_eq_right hsurv, ite_eq_right hsurv]; simp only [zero_pow two_ne_zero, mul_zero, add_zero]; exact mul_nonneg (by norm_num) (sq_nonneg _)

/-- Uncentered conditional variance sum bound for `S_i`. -/
private lemma step_S_var_sum_le {A_pass C_pre : ℝ} {B_cap : ℕ} {T : TileConfig P H s l}
    (st0 : GlobalStageState H.L) (initSign : Torus3D H.L → Bool)
    {k : ℕ} (hk : k < T.numSlots) (hB : T.B_cap ≤ B_cap)
    {i : Torus3D H.L} (hi : i ∈ T.Q_test) (ω : TileOmega P H T)
    (hstop : (runTilePrefix T st0 initSign A_pass k ω).stopped = false)
    (hpre : TilePrestateCond P H T A_pass C_pre (runTilePrefix T st0 initSign A_pass k ω))
    (hfar : ∀ a ∈ (runTilePrefix T st0 initSign A_pass k ω).curSt.activeSet,
      ∑ x ∈ (runTilePrefix T st0 initSign A_pass k ω).curSt.activeSet.filter
        (fun x => T.t ^ (-3 : ℝ) < (ResetGeom.torusLinfDist H.L a x : ℝ)),
        (torusSpatialWeight H.L a x) ^ 2 * ‖tilePhysH T (runTilePrefix T st0 initSign A_pass k ω) a x‖ ^ 2 ≤ P.C_A ^ 2 * T.t ^ 4)
    (hS_init : ∀ a ∈ T.Q_test, a ∈ (initTileExecState T st0 initSign).curSt.activeSet →
      TrialUpdates.weightedDefectS (tilePhysH T (initTileExecState T st0 initSign))
        (tileDiagU T (initTileExecState T st0 initSign)) a ≤ C_pre * T.M0)
    (hsm : TileStepSmallParams P H T C_pre)
    (hMl_le1 : 4 * (C_pre + 1) * T.t ^ (Freedman.deltaPar / 2) ≤ 1)
    (hR0_strip : 2 * ((B_cap + 1 : ℕ) : ℝ) * (T.R0 : ℝ) ≤ (1 / 2 : ℝ) * T.t ^ (-3 : ℝ))
    (hCpre_exp : 8 * C_pre * T.t ^ (1.97 : ℝ) ≤ 1) :
    let Δ := fun ω' => (runTilePrefix T st0 initSign A_pass (k + 1) ω').recS i - (runTilePrefix T st0 initSign A_pass k ω').recS i
    ‖∑ idx : Fin (T.numSlots - k), (2⁻¹ : ℝ) • ∑ ξ : Bool,
      ∑ u : (c : {c // c ∈ stepRestCoords T st0 initSign A_pass k hk ω}) → TileVal H.L T.numSlots T.U_phys (H.m - s) c.1,
        (∏ c, (tileP T).margin c.1 (u c)) • (Δ (stepOverride T st0 initSign A_pass k hk ω idx ξ u)) ^ 2‖ ≤
      constVarS B_cap C_pre P.c_r P.C_r P.c_A P.C_A * T.t ^ (200 * Freedman.sPar) * T.Mcap ^ 2 := by
  intro Δ
  have ht0 := T.t_pos; have ht1 := T.t_le_one; have hcr := P.hcr_pos; have hcA := P.hcA_pos
  have hCr : 0 < P.C_r := lt_of_lt_of_le hcr P.hcr_le; have hCA : 0 < P.C_A := lt_of_lt_of_le hcA P.hcA_le
  have hC0 : 0 < C_pre := lt_of_lt_of_le zero_lt_one hpre.hC_ge1
  have hMc_nn : 0 ≤ T.Mcap := by unfold TileConfig.Mcap; positivity
  have hH_nn : 0 ≤ T.Hscale := by unfold TileConfig.Hscale; positivity
  set st := runTilePrefix T st0 initSign A_pass k ω
  have hinv := runTilePrefix_remSlots_invariants T st0 initSign A_pass k ω
  have hlen : st.remSlots.length = T.numSlots - k := hinv.1 hstop hk.le
  have hnd : st.remSlots.Nodup := hinv.2
  set Srest := stepRestCoords T st0 initSign A_pass k hk ω
  set wt := fun u : (c : {c // c ∈ Srest}) → TileVal H.L T.numSlots T.U_phys (H.m - s) c.1 => ∏ c, (tileP T).margin c.1 (u c)
  have hwt_nn : ∀ u, 0 ≤ wt u := fun u => Finset.prod_nonneg fun c _ => (tileP T).margin_nonneg c.1 (u c)
  rw [Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun _ _ => smul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun u _ => smul_nonneg (hwt_nn u) (sq_nonneg _)))]
  simp only [smul_eq_mul]
  by_cases hiA : i ∈ st.curSt.activeSet
  · have han := tilePrestate_physH_analytic_bounds hpre
    have hFp := tilePrestate_Fplus_S_le st0 initSign ω hstop hpre hfar hS_init hMl_le1
    have hid := step_S_ideal_drift_le st0 initSign hk hi ω hstop hpre hfar hS_init hsm hMl_le1 hiA
    have hZerr := step_S_Zerr_l2_sum_le st0 initSign hk hB (i := i) ω hstop hpre hsm
    set C_col := physColConst C_pre P.c_r P.C_r P.c_A P.C_A
    set C_row := C_col ^ 2 + C_pre ^ 2
    set C_8 := physGramConst C_pre P.c_r P.C_r P.c_A P.C_A
    set C_γ4 := slotGammaFourthConst P.C_r P.c_A
    set H0 := C_pre + C_pre ^ 4
    set C₅ := 6 * C_row
    set C₄ := max (Real.sqrt (2 * C_row * H0)) (3 * (2 + C_γ4 * C_pre ^ 2) * C_row * H0 + 1)
    set K_hb := C_row * (C_pre ^ 4 + C_row) + P.C_A ^ 2 * C_row * C_pre ^ 2
    set C_td := 1 + Real.sqrt (C_pre ^ 4 + C_col ^ 2) + Real.sqrt K_hb + 6 * K_hb
    set M5 : ℝ := (5 * ((B_cap + 1 : ℕ) : ℝ)) ^ 3
    set m_ball : ℝ := (((2 * ((T.B_cap + 1) * T.R0) + 1) ^ 3 : ℕ) : ℝ)
    set Zpt := constZptS B_cap C_pre P.c_r P.C_r P.c_A P.C_A
    set Zerr := constZerrS B_cap C_pre P.c_r P.C_r P.c_A P.C_A
    set Ztot := 2 * (C₅ * (C_pre + 1) + C₄ * C_td) + 2 * Zerr
    set Vpt := 2 * M5 * C_pre ^ 4 + 2 * Zpt
    set Vtot := 4 * C_pre ^ 2 * C_col ^ 2 * M5 + 2 * Ztot
    have hcs_pos := constS_pos B_cap hpre.hC_ge1 hcr P.hcr_le hcA P.hcA_le
    have hZpt_nn : 0 ≤ Zpt := hcs_pos.1.le; have hZerr_nn : 0 ≤ Zerr := hcs_pos.2.2.1.le
    have hC4_nn : 0 ≤ C₄ := le_trans (Real.sqrt_nonneg _) (le_max_left _ _)
    have hC8_nn : 0 ≤ C_8 := (physGramConst_pos hpre.hC_ge1 hcr P.hcr_le hcA P.hcA_le).le
    have hg4_nn : 0 ≤ C_γ4 := le_trans (by norm_num) (le_max_left _ _)
    have hB_cast : ((T.B_cap + 1 : ℕ) : ℝ) ≤ ((B_cap + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ hB
    have hm_B : m_ball ≤ M5 * T.t ^ (-(3 * Freedman.uPar)) :=
      (m_ball_rpow_le T).trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (by push_cast at hB_cast ⊢; linarith) 3) (Real.rpow_nonneg ht0.le _))
    have hSi_Mc : TrialUpdates.weightedDefectS (tilePhysH T st) (tileDiagU T st) i ≤ T.Mcap := hpre.hS_test i hi hiA
    have htd_Mc : T.t ^ Freedman.deltaPar ≤ T.t ^ (200 * Freedman.sPar) * T.Mcap := by
      unfold TileConfig.Mcap
      have hexp : 200 * Freedman.sPar + (T.rExp - P.d_col) ≤ Freedman.deltaPar := by
        have hhi := (tileConfig_rExp_bounds T).2.1
        have : 200 * Freedman.sPar + (Freedman.deltaPar / 2 + Freedman.etaPar / 4) ≤ Freedman.deltaPar := by
          unfold Freedman.sPar Freedman.deltaPar Freedman.etaPar; norm_num
        linarith [P.hd_col_pos]
      exact (Real.rpow_le_rpow_of_exponent_ge ht0 ht1 hexp).trans (by
        rw [Real.rpow_add ht0, mul_left_comm]
        linarith [mul_pos (Real.rpow_pos_of_pos ht0 (200 * Freedman.sPar)) (Real.rpow_pos_of_pos ht0 (T.rExp - P.d_col))])
    have htd_Mc1 : T.t ^ Freedman.deltaPar ≤ T.Mcap :=
      htd_Mc.trans (by have hs1 : T.t ^ (200 * Freedman.sPar) ≤ 1 := Real.rpow_le_one ht0.le ht1 (by unfold Freedman.sPar; norm_num); nlinarith)
    have h42_Mc : T.t ^ (1 - 4 * Freedman.aPar - 42 * Freedman.uPar) ≤ T.t ^ (200 * Freedman.sPar) * T.Mcap :=
      (Real.rpow_le_rpow_of_exponent_ge ht0 ht1 (by unfold Freedman.deltaPar Freedman.aPar Freedman.uPar; norm_num)).trans htd_Mc
    -- 1. Principal variance (factored into `step_S_var_Z0_lin_sq_le`)
    have hZ0_lin_sq := step_S_var_Z0_lin_sq_le st0 initSign hk hi ω hstop hpre hsm hiA
    -- 2. Total `∑ 𝔼[‖Z‖₂²]` and `∑ 𝔼[V_S]`
    have hZ_tot : ∑ idx : Fin (T.numSlots - k), (2⁻¹ : ℝ) * ∑ ξ : Bool, ∑ u, wt u *
          (let x := st.remSlots[idx.val]'(by rw [hlen]; exact idx.isLt); let ω' := stepOverride T st0 initSign A_pass k hk ω idx ξ u
           if i ∈ st.curSt.activeSet \ stepZdel T st x ω' then
             ∑ j ∈ Finset.univ.erase i, ‖TrialConc.defectVecInc (fun j => tilePhysH T st i j) (fun j => stepFillH T st x ξ ω' i j) (tileDiagU T st) (fun j => stepFillU T st x ξ ω' j) j‖ ^ 2 else 0) ≤
        Ztot * T.Mcap := by
      have hpt : ∀ idx ξ u, let x := st.remSlots[idx.val]'(by rw [hlen]; exact idx.isLt); let ω' := stepOverride T st0 initSign A_pass k hk ω idx ξ u
          let d0 := fun j => (-(stepIdealC T st x ξ ω' 0 0)) * tilePhysH T st i x * tilePhysH T st x j
          let b0 := fun j => (-(stepIdealC T st x ξ ω' 0 0)) * tilePhysH T st j x * tilePhysH T st x j / (Real.sqrt T.t : ℂ)
          let Z := TrialConc.defectVecInc (fun j => tilePhysH T st i j) (fun j => stepFillH T st x ξ ω' i j) (tileDiagU T st) (fun j => stepFillU T st x ξ ω' j)
          let Z0 := TrialConc.defectVecInc (fun j => tilePhysH T st i j) d0 (tileDiagU T st) b0
          (if i ∈ st.curSt.activeSet \ stepZdel T st x ω' then ∑ j ∈ Finset.univ.erase i, ‖Z j‖ ^ 2 else 0) ≤
          2 * (∑ j ∈ Finset.univ.erase i, ‖Z0 j‖ ^ 2) +
          2 * (if i ∈ st.curSt.activeSet \ stepZdel T st x ω' then ∑ j : Torus3D H.L, ‖Z j - Z0 j‖ ^ 2 else 0) := fun idx ξ u => by
        intro x ω' d0 b0 Z Z0; split_ifs with hsurv
        · calc ∑ j ∈ Finset.univ.erase i, ‖Z j‖ ^ 2
              ≤ ∑ j ∈ Finset.univ.erase i, (2 * ‖Z0 j‖ ^ 2 + 2 * ‖Z j - Z0 j‖ ^ 2) := Finset.sum_le_sum fun j _ => by
                have h := (TrialConc.norm_add_sq_and_pow_four_le (Z0 j) (Z j - Z0 j)).1; rwa [add_sub_cancel] at h
            _ = 2 * (∑ j ∈ Finset.univ.erase i, ‖Z0 j‖ ^ 2) + 2 * ∑ j ∈ Finset.univ.erase i, ‖Z j - Z0 j‖ ^ 2 := by
                rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
            _ ≤ _ := add_le_add le_rfl (mul_le_mul_of_nonneg_left (Finset.sum_le_univ_sum_of_nonneg (s := Finset.univ.erase i) fun _ => sq_nonneg _) (by norm_num))
        · positivity
      have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin (T.numSlots - k)))) fun idx _ => mul_le_mul_of_nonneg_left (Finset.sum_le_sum (s := (Finset.univ : Finset Bool)) fun ξ _ => Finset.sum_le_sum (s := Finset.univ) fun u _ =>
        mul_le_mul_of_nonneg_left (hpt idx ξ u) (hwt_nn u)) (by norm_num : (0 : ℝ) ≤ 2⁻¹)
      simp_rw [mul_add, Finset.sum_add_distrib, mul_add, Finset.sum_add_distrib] at hsum
      have hfac2 : ∀ f : Fin (T.numSlots - k) → Bool → ((c : {c // c ∈ Srest}) → TileVal H.L T.numSlots T.U_phys (H.m - s) c.1) → ℝ,
          ∑ idx, (2⁻¹ : ℝ) * ∑ ξ, ∑ u, wt u * (2 * f idx ξ u) = 2 * ∑ idx, (2⁻¹ : ℝ) * ∑ ξ, ∑ u, wt u * f idx ξ u := fun f => by
        simp_rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
      rw [hfac2, hfac2] at hsum
      have hZ0_Mc : C₅ * P.w * runningMaxS T st0 initSign A_pass C_pre k ω + C₄ * C_td * T.t ^ Freedman.deltaPar ≤ (C₅ * (C_pre + 1) + C₄ * C_td) * T.Mcap := by
        have hw1 : P.w ≤ 1 := by linarith [P.hw_lt_quarter]
        have h1 : C₅ * P.w * runningMaxS T st0 initSign A_pass C_pre k ω ≤ C₅ * (C_pre + 1) * T.Mcap := by
          have := mul_le_mul hw1 hFp.2.1 hFp.1 zero_le_one
          have := mul_le_mul_of_nonneg_left this (show 0 ≤ C₅ by positivity); linarith
        have h2 := mul_le_mul_of_nonneg_left htd_Mc1 (mul_nonneg hC4_nn (show 0 ≤ C_td by positivity))
        linarith
      have hZerr_Mc : Zerr * T.t ^ (1 - 4 * Freedman.aPar - 42 * Freedman.uPar) ≤ Zerr * T.Mcap :=
        mul_le_mul_of_nonneg_left ((Real.rpow_le_rpow_of_exponent_ge ht0 ht1 (by unfold Freedman.deltaPar Freedman.aPar Freedman.uPar; norm_num)).trans htd_Mc1) hZerr_nn
      dsimp only [Ztot]; linarith [hid.2, hZerr]
    have hV_tot := step_S_var_Vtot_le (i := i) st0 initSign hk hB ω hstop hpre hsm Ztot hZ_tot
    have hpt_sq : ∀ idx ξ u, let x := st.remSlots[idx.val]'(by rw [hlen]; exact idx.isLt); let ω' := stepOverride T st0 initSign A_pass k hk ω idx ξ u
        let d0 := fun j => (-(stepIdealC T st x ξ ω' 0 0)) * tilePhysH T st i x * tilePhysH T st x j
        let b0 := fun j => (-(stepIdealC T st x ξ ω' 0 0)) * tilePhysH T st j x * tilePhysH T st x j / (Real.sqrt T.t : ℂ)
        let Z := TrialConc.defectVecInc (fun j => tilePhysH T st i j) (fun j => stepFillH T st x ξ ω' i j) (tileDiagU T st) (fun j => stepFillU T st x ξ ω' j)
        let Z0 := TrialConc.defectVecInc (fun j => tilePhysH T st i j) d0 (tileDiagU T st) b0
        (Δ ω') ^ 2 ≤
          16 * (∑ j ∈ Finset.univ.erase i, (star (tilePhysH T st i j * tileDiagU T st j) * Z0 j).re) ^ 2 +
          16 * T.Mcap * (if i ∈ st.curSt.activeSet \ stepZdel T st x ω' then ∑ j : Torus3D H.L, ‖Z j - Z0 j‖ ^ 2 else 0) +
          4 * (Zpt * T.t ^ (200 * Freedman.sPar) * T.Mcap) * (if i ∈ st.curSt.activeSet \ stepZdel T st x ω' then ∑ j ∈ Finset.univ.erase i, ‖Z j‖ ^ 2 else 0) +
          4 * (Vpt * T.t ^ (200 * Freedman.sPar) * T.Mcap) * (if i ∈ st.curSt.activeSet \ stepZdel T st x ω' then
            ∑ j ∈ stepZdel T st x ω', ‖(tilePhysH T st i j + stepFillH T st x ξ ω' i j) * (tileDiagU T st j + stepFillU T st x ξ ω' j)‖ ^ 2 else 0) :=
      fun idx ξ u => step_S_var_pt_sq_le st0 initSign hk hB hi ω hstop hpre hsm hR0_strip hCpre_exp hiA idx ξ u
    have hadd4 : ∀ (c1 c2 c3 c4 : ℝ)
        (F1 F2 F3 F4 : Fin (T.numSlots - k) → Bool → ((c : {c // c ∈ Srest}) → TileVal H.L T.numSlots T.U_phys (H.m - s) c.1) → ℝ),
        ∑ idx, (2⁻¹ : ℝ) * ∑ ξ, ∑ u, wt u * (c1 * F1 idx ξ u + c2 * F2 idx ξ u + c3 * F3 idx ξ u + c4 * F4 idx ξ u) =
        c1 * (∑ idx, (2⁻¹ : ℝ) * ∑ ξ, ∑ u, wt u * F1 idx ξ u) + c2 * (∑ idx, (2⁻¹ : ℝ) * ∑ ξ, ∑ u, wt u * F2 idx ξ u) +
        c3 * (∑ idx, (2⁻¹ : ℝ) * ∑ ξ, ∑ u, wt u * F3 idx ξ u) + c4 * (∑ idx, (2⁻¹ : ℝ) * ∑ ξ, ∑ u, wt u * F4 idx ξ u) := fun c1 c2 c3 c4 F1 F2 F3 F4 => by
      simp_rw [mul_add, Finset.sum_add_distrib, mul_add, Finset.sum_add_distrib]
      have hfac : ∀ f : Fin (T.numSlots - k) → Bool → ((c : {c // c ∈ Srest}) → TileVal H.L T.numSlots T.U_phys (H.m - s) c.1) → ℝ,
          ∀ c : ℝ, ∑ idx, (2⁻¹ : ℝ) * ∑ ξ, ∑ u, wt u * (c * f idx ξ u) = c * ∑ idx, (2⁻¹ : ℝ) * ∑ ξ, ∑ u, wt u * f idx ξ u := fun f c => by
        simp_rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
      rw [hfac F1 c1, hfac F2 c2, hfac F3 c3, hfac F4 c4]
    have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin (T.numSlots - k)))) fun idx _ => mul_le_mul_of_nonneg_left (Finset.sum_le_sum (s := (Finset.univ : Finset Bool)) fun ξ _ => Finset.sum_le_sum (s := Finset.univ) fun u _ =>
      mul_le_mul_of_nonneg_left (hpt_sq idx ξ u) (hwt_nn u)) (by norm_num : (0 : ℝ) ≤ 2⁻¹)
    rw [hadd4 16 (16 * T.Mcap) (4 * (Zpt * T.t ^ (200 * Freedman.sPar) * T.Mcap)) (4 * (Vpt * T.t ^ (200 * Freedman.sPar) * T.Mcap))] at hsum
    have h1 := mul_le_mul_of_nonneg_left hZ0_lin_sq (by norm_num : (0 : ℝ) ≤ 16)
    have h2 : 16 * T.Mcap * (Zerr * T.t ^ (1 - 4 * Freedman.aPar - 42 * Freedman.uPar)) ≤ 16 * Zerr * T.t ^ (200 * Freedman.sPar) * T.Mcap ^ 2 := by
      calc _ ≤ 16 * T.Mcap * (Zerr * (T.t ^ (200 * Freedman.sPar) * T.Mcap)) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h42_Mc hZerr_nn) (by positivity)
        _ = _ := by ring
    have h2' := (mul_le_mul_of_nonneg_left hZerr (by positivity : 0 ≤ 16 * T.Mcap)).trans h2
    have h3 : 4 * (Zpt * T.t ^ (200 * Freedman.sPar) * T.Mcap) * (Ztot * T.Mcap) = 4 * Zpt * Ztot * T.t ^ (200 * Freedman.sPar) * T.Mcap ^ 2 := by ring
    have h4 : 4 * (Vpt * T.t ^ (200 * Freedman.sPar) * T.Mcap) * (Vtot * T.Mcap) = 4 * Vpt * Vtot * T.t ^ (200 * Freedman.sPar) * T.Mcap ^ 2 := by ring
    have h3' := (mul_le_mul_of_nonneg_left hZ_tot (by positivity : 0 ≤ 4 * (Zpt * T.t ^ (200 * Freedman.sPar) * T.Mcap))).trans_eq h3
    have h4' := (mul_le_mul_of_nonneg_left hV_tot (by positivity : 0 ≤ 4 * (Vpt * T.t ^ (200 * Freedman.sPar) * T.Mcap))).trans_eq h4
    refine hsum.trans ((add_le_add (add_le_add (add_le_add h1 h2') h3') h4').trans_eq ?_)
    unfold constVarS; dsimp only; ring
  · have h0 : ∀ idx ξ u, Δ (stepOverride T st0 initSign A_pass k hk ω idx ξ u) = 0 := fun idx ξ u => by
      have hdec := stepTileExec_step_decomp st0 initSign hk ω hstop hpre hsm idx ξ u
      have hpref := (runTilePrefix_stepOverride_eq T st0 initSign A_pass hk ω idx ξ u).1
      dsimp only [Δ]; rw [hpref, hdec.2.2.2.2.2.2.1 i, hdec.1]
      have hna : ¬(i ∈ st.curSt.activeSet \ stepZdel T st (st.remSlots[idx.val]'(by rw [hlen]; exact idx.isLt)) (stepOverride T st0 initSign A_pass k hk ω idx ξ u)) := fun h =>
        hiA (Finset.mem_sdiff.mp h).1
      rw [ite_eq_right hna]
    simp_rw [h0, zero_pow two_ne_zero, mul_zero, Finset.sum_const_zero, mul_zero, Finset.sum_const_zero]
    exact mul_nonneg (mul_nonneg (constS_pos B_cap hpre.hC_ge1 hcr P.hcr_le hcA P.hcA_le).2.2.2.2.le (Real.rpow_nonneg ht0.le _)) (sq_nonneg _)

/-- **Channel 3 (`S_i`) One-Step Conditional Moment & Jump Theorem**:
discharges `TileChannelStepBounds.hS` directly from `TilePrestateCond` with `C_S0 := C_pre` and
`C_wS := scalarCwS C_pre P.c_r P.C_r P.c_A P.C_A` (strictly independent of `P.w, P.q, B_cap, H.L`). -/
theorem step_S_moments {A_pass C_pre : ℝ} {B_cap : ℕ} {T : TileConfig P H s l}
    (st0 : GlobalStageState H.L) (initSign : Torus3D H.L → Bool)
    (hB : T.B_cap ≤ B_cap) (hC_ge1 : 1 ≤ C_pre)
    (hpre_all : ∀ k < T.numSlots, ∀ ω, (runTilePrefix T st0 initSign A_pass k ω).stopped = false →
      TilePrestateCond P H T A_pass C_pre (runTilePrefix T st0 initSign A_pass k ω))
    (hfar_all : ∀ k < T.numSlots, ∀ ω, (runTilePrefix T st0 initSign A_pass k ω).stopped = false →
      let st := runTilePrefix T st0 initSign A_pass k ω
      ∀ i ∈ st.curSt.activeSet,
        ∑ x ∈ st.curSt.activeSet.filter (fun x => T.t ^ (-3 : ℝ) < (ResetGeom.torusLinfDist H.L i x : ℝ)),
          (torusSpatialWeight H.L i x) ^ 2 * ‖tilePhysH T st i x‖ ^ 2 ≤ P.C_A ^ 2 * T.t ^ 4)
    (hS_init : ∀ i ∈ T.Q_test, i ∈ (initTileExecState T st0 initSign).curSt.activeSet →
      TrialUpdates.weightedDefectS (tilePhysH T (initTileExecState T st0 initSign))
        (tileDiagU T (initTileExecState T st0 initSign)) i ≤ C_pre * T.M0)
    (hsm : TileStepSmallParams P H T C_pre)
    (hMl_le1 : 4 * (C_pre + 1) * T.t ^ (Freedman.deltaPar / 2) ≤ 1)
    (hR0_strip : 2 * ((B_cap + 1 : ℕ) : ℝ) * (T.R0 : ℝ) ≤ (1 / 2 : ℝ) * T.t ^ (-3 : ℝ))
    (hCpre_exp : 8 * C_pre * T.t ^ (1.97 : ℝ) ≤ 1) :
    let C_S0 := C_pre
    let C_wS := scalarCwS C_pre P.c_r P.C_r P.c_A P.C_A
    let C_errS := constErrS B_cap C_pre P.c_r P.C_r P.c_A P.C_A
    let C_vS := constVarS B_cap C_pre P.c_r P.C_r P.c_A P.C_A
    let C_bS := 2 * constJumpS B_cap C_pre P.c_r P.C_r P.c_A P.C_A
    (1 ≤ C_S0 ∧ 0 < C_wS ∧ 0 < C_errS ∧ 0 < C_vS ∧ 0 < C_bS) ∧
    (∀ i ∈ T.Q_test, ∀ k < T.numSlots,
      let Δ := fun ω => (runTilePrefix T st0 initSign A_pass (k + 1) ω).recS i -
        (runTilePrefix T st0 initSign A_pass k ω).recS i
      let μ := finCondExp (tileP T) (prefixTranscript T st0 initSign A_pass k) Δ
      (∀ ω, μ ω ≤ (C_wS * P.w * runningMaxS T st0 initSign A_pass C_S0 k ω +
        C_errS * T.t ^ Freedman.deltaPar) / ((T.numSlots - k : ℕ) : ℝ)) ∧
      (∀ ω, |Δ ω - μ ω| ≤ C_bS * T.t ^ (100 * Freedman.sPar) * T.Mcap) ∧
      (∀ ω, finCondExp (tileP T) (prefixTranscript T st0 initSign A_pass k) (fun ω' => (Δ ω' - μ ω') ^ 2) ω ≤
        C_vS * T.t ^ (200 * Freedman.sPar) * T.Mcap ^ 2 / ((T.numSlots - k : ℕ) : ℝ))) := by
  intro C_S0 C_wS C_errS C_vS C_bS
  have ht0 := T.t_pos; have hMc_nn : 0 ≤ T.Mcap := by unfold TileConfig.Mcap; positivity
  have hcw := scalarCwS_pos hC_ge1 P.hcr_pos P.hcr_le P.hcA_pos P.hcA_le
  have hcs := constS_pos B_cap hC_ge1 P.hcr_pos P.hcr_le P.hcA_pos P.hcA_le
  have hpos : 1 ≤ C_S0 ∧ 0 < C_wS ∧ 0 < C_errS ∧ 0 < C_vS ∧ 0 < C_bS :=
    ⟨hC_ge1, hcw, hcs.2.2.2.1, hcs.2.2.2.2, by dsimp only [C_bS]; linarith [hcs.2.1]⟩
  refine ⟨hpos, fun i hi k hk => ?_⟩; intro Δ μ
  have hzero_stop : ∀ ω, (runTilePrefix T st0 initSign A_pass k ω).stopped = true → Δ ω = 0 := fun ω hs => by
    change (stepTileExec T A_pass ω (runTilePrefix T st0 initSign A_pass k ω)).recS i - (runTilePrefix T st0 initSign A_pass k ω).recS i = 0
    rw [(stepTileExec_stopped_increments_zero T A_pass ω _ hs).2.2.2.2.1, sub_self]
  refine ⟨fun ω => tile_condExp_real_le_of_sum T st0 initSign A_pass k hk Δ
      (fun ω' => C_wS * P.w * runningMaxS T st0 initSign A_pass C_S0 k ω' + C_errS * T.t ^ Freedman.deltaPar)
      (fun ω' => add_nonneg (mul_nonneg (mul_nonneg hcw.le P.hw_pos.le)
        (le_trans (mul_nonneg (by linarith) (Real.rpow_nonneg ht0.le _)) (runningMaxS_ge_base T st0 initSign A_pass C_S0 k ω')))
        (mul_nonneg hcs.2.2.2.1.le (Real.rpow_nonneg ht0.le _)))
      hzero_stop
      (fun ω' hs => step_S_mean_sum_le st0 initSign hk hB hi ω' hs (hpre_all k hk ω' hs) (hfar_all k hk ω' hs) hS_init hsm hMl_le1) ω,
    fun ω => by
      have h1 := (finCondExp_norm_le_of_pointwise (tileP T) (prefixTranscript T st0 initSign A_pass k) Δ
        (mul_nonneg (mul_nonneg hcs.2.1.le (Real.rpow_nonneg ht0.le _)) hMc_nn)
        (fun ω' => by simpa [Real.norm_eq_abs] using step_S_pointwise_jump_le st0 initSign hk hB hC_ge1 (hpre_all k hk) hsm hR0_strip hCpre_exp hi ω') ω).2
      rw [Real.norm_eq_abs] at h1; dsimp only [C_bS]; linarith,
    fun ω => by
      have hcent := finCondExp_centered_sq_le_sq (tileP T) (prefixTranscript T st0 initSign A_pass k) Δ ω
      have hv : ‖finCondExp (tileP T) (prefixTranscript T st0 initSign A_pass k) (fun ω' => (Δ ω') ^ 2) ω‖ ≤
          C_vS * T.t ^ (200 * Freedman.sPar) * T.Mcap ^ 2 / ((T.numSlots - k : ℕ) : ℝ) :=
        (tile_condExp_norm_le_of_sum T st0 initSign A_pass k hk (fun ω' => (Δ ω') ^ 2)
          (fun _ => C_vS * T.t ^ (200 * Freedman.sPar) * T.Mcap ^ 2)
          (fun _ => mul_nonneg (mul_nonneg hcs.2.2.2.2.le (Real.rpow_nonneg ht0.le _)) (sq_nonneg _))
          (fun ω' hs => by rw [hzero_stop ω' hs, zero_pow two_ne_zero])
          (fun ω' hs => step_S_var_sum_le st0 initSign hk hB hi ω' hs (hpre_all k hk ω' hs) (hfar_all k hk ω' hs) hS_init hsm hMl_le1 hR0_strip hCpre_exp) ω).trans (by
            split_ifs
            · exact div_nonneg (mul_nonneg (mul_nonneg hcs.2.2.2.2.le (Real.rpow_nonneg ht0.le _)) (sq_nonneg _)) (Nat.cast_nonneg _)
            · exact le_rfl)
      exact hcent.trans ((le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hv))⟩

end WeightedDefectSChannel

end

end Anderson3D.OrdinaryTile
