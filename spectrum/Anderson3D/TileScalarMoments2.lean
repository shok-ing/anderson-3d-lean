import Anderson3D.TileScalarMomentsS

/-!
# Anderson3D Ordinary Tile Passive Channel & Master Scalar Export

- Section 6: Passive K_0 × K_0 far martingale + close-reversal omission (step_passive_far_and_close_moments).
- Section 7: Master export theorem (`tile_scalar_channels_of_prestate`) discharging all 5 scalar & passive
  fields (hW, hU, hH, hS, hPass) of TileChannelStepBounds.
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
## Section 6: Passive `K_0 × K_0` Probes — Far Martingale & Close-Reversal Omission
================================================================================
-/

section PassiveChannel

variable {P : ScaleParams} {H : HorizonConfig P} {s l : ℕ}

/-- Explicit positive constants for Channel 4 (passive `K_0 × K_0` probes). -/
def constJumpP (_C_pre A_pass C_r c_A C_A : ℝ) : ℝ :=
  4 * C_A * slotGammaMaxConst C_r c_A * A_pass ^ 2 + 12 * A_pass

def constMeanP (B_cap : ℕ) (C_pre A_pass C_tile c_r C_r c_A C_A : ℝ) : ℝ :=
  let C_col := physColConst C_pre c_r C_r c_A C_A
  let C_γ1 := slotGammaMeanConst C_pre C_r c_A
  let C_gm := slotGammaMaxConst C_r c_A
  let C_d := 2 + C_pre + C_r
  let C₀ := max ((C_d + 2 * ((C_pre + C_r) / c_A) * C_d ^ 2) / c_A) C_gm
  let C₁c := 4 * (C_pre + 1 + 2 * C_r) / c_A
  let K := 4 * (C₁c + C₁c ^ 2 + 2 * C₀ + 4 * C₀ ^ 2)
  let M5 : ℝ := (5 * ((B_cap + 1 : ℕ) : ℝ)) ^ 3
  let C_remS := 4 * (4 * C_pre + C_pre ^ 4 + C_col ^ 2) + C_A ^ 2 * (C_pre ^ 2 + 1)
  let C_w := Real.sqrt (2 * C_remS / c_A ^ 2 + 8 * (C_pre ^ 2 + 1) * A_pass ^ 2)
  C_A * C_γ1 * (C_pre + 1) * (8 * A_pass / (3 * c_r)) +
    2 * C_tile * C_A * C_γ1 * C_w * Real.sqrt (8 * A_pass / (3 * c_r)) +
    432000 * C_A * C_gm * A_pass ^ 2 +
    2 * C_tile * C_A * K * M5 ^ 8 * (8 * A_pass / (3 * c_r))

def constVarP (B_cap : ℕ) (C_pre A_pass C_tile c_r C_r c_A C_A : ℝ) : ℝ :=
  let C_gm := slotGammaMaxConst C_r c_A
  let C_d := 2 + C_pre + C_r
  let C₀ := max ((C_d + 2 * ((C_pre + C_r) / c_A) * C_d ^ 2) / c_A) C_gm
  let C₁c := 4 * (C_pre + 1 + 2 * C_r) / c_A
  let K := 4 * (C₁c + C₁c ^ 2 + 2 * C₀ + 4 * C₀ ^ 2)
  let M5 : ℝ := (5 * ((B_cap + 1 : ℕ) : ℝ)) ^ 3
  let C_unw4 := 28 * (2 * A_pass) ^ 4 + (2 * A_pass) ^ 2 * (8 * A_pass / (3 * c_r))
  let C_wtd4 := (16 * (C_pre + C_pre ^ 4) + C_A ^ 4) / c_A ^ 4 + 16 * A_pass ^ 4
  4 * C_A ^ 2 * C_unw4 +
    16 * C_tile ^ 2 * C_A ^ 2 * Real.sqrt C_wtd4 * Real.sqrt (4 * A_pass ^ 2 * (8 * A_pass / (3 * c_r))) +
    256 * C_tile ^ 2 * C_A ^ 2 * A_pass ^ 3 / (3 * c_r) * K * M5 ^ 10

lemma constP_pos (B_cap : ℕ) {C_pre A_pass C_tile c_r C_r c_A C_A : ℝ}
    (hC : 1 ≤ C_pre) (hA : 1 ≤ A_pass) (hCt : 1 ≤ C_tile) (hcr : 0 < c_r) (hCr : c_r ≤ C_r) (hcA : 0 < c_A) (hCA : c_A ≤ C_A) :
    0 < constJumpP C_pre A_pass C_r c_A C_A ∧
    0 < constMeanP B_cap C_pre A_pass C_tile c_r C_r c_A C_A ∧
    0 < constVarP B_cap C_pre A_pass C_tile c_r C_r c_A C_A := by
  have hC0 : 0 < C_pre := by linarith
  have hA0 : 0 < A_pass := by linarith
  have hCt0 : 0 < C_tile := by linarith
  have hCr0 : 0 < C_r := lt_of_lt_of_le hcr hCr
  have hCA0 : 0 < C_A := lt_of_lt_of_le hcA hCA
  have hB : (0 : ℝ) < ((B_cap + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos B_cap
  have hgm : 0 < slotGammaMaxConst C_r c_A := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hg1 : 0 < slotGammaMeanConst C_pre C_r c_A := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hC0m : 0 < max ((2 + C_pre + C_r + 2 * ((C_pre + C_r) / c_A) * (2 + C_pre + C_r) ^ 2) / c_A) (slotGammaMaxConst C_r c_A) :=
    lt_of_lt_of_le hgm (le_max_right _ _)
  refine ⟨by unfold constJumpP; positivity, by unfold constMeanP; dsimp only; positivity, by unfold constVarP; dsimp only; positivity⟩

private lemma constP_mono_C_tile (B_cap : ℕ) {C_pre A_pass C1 C2 c_r C_r c_A C_A : ℝ}
    (hC : 1 ≤ C_pre) (hA : 1 ≤ A_pass) (hC1 : 1 ≤ C1) (h12 : C1 ≤ C2)
    (hcr : 0 < c_r) (hCr : c_r ≤ C_r) (hcA : 0 < c_A) (hCA : c_A ≤ C_A) :
    constMeanP B_cap C_pre A_pass C1 c_r C_r c_A C_A ≤ constMeanP B_cap C_pre A_pass C2 c_r C_r c_A C_A ∧
    constVarP B_cap C_pre A_pass C1 c_r C_r c_A C_A ≤ constVarP B_cap C_pre A_pass C2 c_r C_r c_A C_A := by
  have hC0 : 0 < C_pre := by linarith
  have hA0 : 0 < A_pass := by linarith
  have hCr0 : 0 < C_r := lt_of_lt_of_le hcr hCr
  have hCA0 : 0 < C_A := lt_of_lt_of_le hcA hCA
  have hB : (0 : ℝ) < ((B_cap + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos B_cap
  have hgm : 0 < slotGammaMaxConst C_r c_A := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hg1 : 0 < slotGammaMeanConst C_pre C_r c_A := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hC0m : 0 < max ((2 + C_pre + C_r + 2 * ((C_pre + C_r) / c_A) * (2 + C_pre + C_r) ^ 2) / c_A) (slotGammaMaxConst C_r c_A) :=
    lt_of_lt_of_le hgm (le_max_right _ _)
  have h12_sq : C1 ^ 2 ≤ C2 ^ 2 := pow_le_pow_left₀ (by linarith) h12 2
  refine ⟨?_, ?_⟩
  · unfold constMeanP; dsimp only
    have ha : 2 * C1 * C_A * slotGammaMeanConst C_pre C_r c_A *
        Real.sqrt (2 * (4 * (4 * C_pre + C_pre ^ 4 + physColConst C_pre c_r C_r c_A C_A ^ 2) + C_A ^ 2 * (C_pre ^ 2 + 1)) / c_A ^ 2 + 8 * (C_pre ^ 2 + 1) * A_pass ^ 2) *
        Real.sqrt (8 * A_pass / (3 * c_r)) ≤
        2 * C2 * C_A * slotGammaMeanConst C_pre C_r c_A *
        Real.sqrt (2 * (4 * (4 * C_pre + C_pre ^ 4 + physColConst C_pre c_r C_r c_A C_A ^ 2) + C_A ^ 2 * (C_pre ^ 2 + 1)) / c_A ^ 2 + 8 * (C_pre ^ 2 + 1) * A_pass ^ 2) *
        Real.sqrt (8 * A_pass / (3 * c_r)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h12 (by norm_num)) hCA0.le) hg1.le) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
    have hb : 2 * C1 * C_A * (4 * (4 * (C_pre + 1 + 2 * C_r) / c_A + (4 * (C_pre + 1 + 2 * C_r) / c_A) ^ 2 +
        2 * max ((2 + C_pre + C_r + 2 * ((C_pre + C_r) / c_A) * (2 + C_pre + C_r) ^ 2) / c_A) (slotGammaMaxConst C_r c_A) +
        4 * max ((2 + C_pre + C_r + 2 * ((C_pre + C_r) / c_A) * (2 + C_pre + C_r) ^ 2) / c_A) (slotGammaMaxConst C_r c_A) ^ 2)) *
        ((5 * ((B_cap + 1 : ℕ) : ℝ)) ^ 3) ^ 8 * (8 * A_pass / (3 * c_r)) ≤
        2 * C2 * C_A * (4 * (4 * (C_pre + 1 + 2 * C_r) / c_A + (4 * (C_pre + 1 + 2 * C_r) / c_A) ^ 2 +
        2 * max ((2 + C_pre + C_r + 2 * ((C_pre + C_r) / c_A) * (2 + C_pre + C_r) ^ 2) / c_A) (slotGammaMaxConst C_r c_A) +
        4 * max ((2 + C_pre + C_r + 2 * ((C_pre + C_r) / c_A) * (2 + C_pre + C_r) ^ 2) / c_A) (slotGammaMaxConst C_r c_A) ^ 2)) *
        ((5 * ((B_cap + 1 : ℕ) : ℝ)) ^ 3) ^ 8 * (8 * A_pass / (3 * c_r)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h12 (by norm_num)) hCA0.le) (by positivity)) (by positivity)) (by positivity)
    exact add_le_add (add_le_add (add_le_add le_rfl ha) le_rfl) hb
  · unfold constVarP; dsimp only
    have ha : 16 * C1 ^ 2 * C_A ^ 2 * Real.sqrt ((16 * (C_pre + C_pre ^ 4) + C_A ^ 4) / c_A ^ 4 + 16 * A_pass ^ 4) *
        Real.sqrt (4 * A_pass ^ 2 * (8 * A_pass / (3 * c_r))) ≤
        16 * C2 ^ 2 * C_A ^ 2 * Real.sqrt ((16 * (C_pre + C_pre ^ 4) + C_A ^ 4) / c_A ^ 4 + 16 * A_pass ^ 4) *
        Real.sqrt (4 * A_pass ^ 2 * (8 * A_pass / (3 * c_r))) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h12_sq (by norm_num)) (sq_nonneg _)) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
    have hb : 256 * C1 ^ 2 * C_A ^ 2 * A_pass ^ 3 / (3 * c_r) *
        (4 * (4 * (C_pre + 1 + 2 * C_r) / c_A + (4 * (C_pre + 1 + 2 * C_r) / c_A) ^ 2 +
        2 * max ((2 + C_pre + C_r + 2 * ((C_pre + C_r) / c_A) * (2 + C_pre + C_r) ^ 2) / c_A) (slotGammaMaxConst C_r c_A) +
        4 * max ((2 + C_pre + C_r + 2 * ((C_pre + C_r) / c_A) * (2 + C_pre + C_r) ^ 2) / c_A) (slotGammaMaxConst C_r c_A) ^ 2)) *
        ((5 * ((B_cap + 1 : ℕ) : ℝ)) ^ 3) ^ 10 ≤
        256 * C2 ^ 2 * C_A ^ 2 * A_pass ^ 3 / (3 * c_r) *
        (4 * (4 * (C_pre + 1 + 2 * C_r) / c_A + (4 * (C_pre + 1 + 2 * C_r) / c_A) ^ 2 +
        2 * max ((2 + C_pre + C_r + 2 * ((C_pre + C_r) / c_A) * (2 + C_pre + C_r) ^ 2) / c_A) (slotGammaMaxConst C_r c_A) +
        4 * max ((2 + C_pre + C_r + 2 * ((C_pre + C_r) / c_A) * (2 + C_pre + C_r) ^ 2) / c_A) (slotGammaMaxConst C_r c_A) ^ 2)) *
        ((5 * ((B_cap + 1 : ℕ) : ℝ)) ^ 3) ^ 10 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h12_sq (by norm_num)) (sq_nonneg _)) (by positivity)) (by positivity)) (by positivity)) (by positivity)
    exact add_le_add (add_le_add le_rfl ha) hb

/-- Uniform `K_0`-diameter spatial weight bound `torusSpatialWeight i j ≤ 2 * T.C_tile * T.t ^ (-7 β)`. -/
private lemma torusSpatialWeight_K0_le {A_pass C_pre : ℝ} {T : TileConfig P H s l} {st : TileExecState P H T}
    (hpre : TilePrestateCond P H T A_pass C_pre st) {i j : Torus3D H.L} (hi : i ∈ T.K_0) (hj : j ∈ T.K_0) :
    torusSpatialWeight H.L i j ≤ 2 * T.C_tile * T.t ^ (-(7 * Freedman.betaPar)) := by
  have ht0 := T.t_pos; have ht1 := T.t_le_one
  have hβ0 : (0 : ℝ) ≤ Freedman.betaPar := by unfold Freedman.betaPar; norm_num
  have hβ1 : Freedman.betaPar ≤ 1 := by unfold Freedman.betaPar; norm_num
  have ht7 : (1 : ℝ) ≤ T.C_tile * T.t ^ (-7 : ℝ) := by
    have h1 := Real.one_le_rpow_of_pos_of_le_one_of_nonpos ht0 ht1 (by norm_num : (-7 : ℝ) ≤ 0)
    nlinarith [T.hC_tile_ge1]
  have h2C : (2 * T.C_tile) ^ Freedman.betaPar ≤ 2 * T.C_tile := by
    conv_rhs => rw [← Real.rpow_one (2 * T.C_tile)]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith [T.hC_tile_ge1]) hβ1
  unfold torusSpatialWeight TrialConc.spatialWeight
  calc (1 + (ResetGeom.torusLinfDist H.L i j : ℝ)) ^ Freedman.betaPar
      ≤ (2 * T.C_tile * T.t ^ (-7 : ℝ)) ^ Freedman.betaPar :=
        Real.rpow_le_rpow (by positivity) (by linarith [hpre.hK0_diam i hi j hj]) hβ0
    _ = (2 * T.C_tile) ^ Freedman.betaPar * (T.t ^ (-7 : ℝ)) ^ Freedman.betaPar :=
        Real.mul_rpow (by linarith [T.hC_tile_ge1]) (Real.rpow_nonneg ht0.le _)
    _ ≤ 2 * T.C_tile * T.t ^ (-(7 * Freedman.betaPar)) := by
        rw [← Real.rpow_mul ht0.le, show (-7 : ℝ) * Freedman.betaPar = -(7 * Freedman.betaPar) by ring]
        exact mul_le_mul_of_nonneg_right h2C (Real.rpow_nonneg ht0.le _)

/-- Passive Ward `ℓ²` bound for any `i ∈ T.K_0`: `T.t * ∑_{x ∈ activeSet} ‖G i x‖^2 ≤ 8 A_pass / (3 c_r)`. -/
private lemma tilePrestate_passive_l2_le {A_pass C_pre : ℝ} {T : TileConfig P H s l} {st : TileExecState P H T}
    (hpre : TilePrestateCond P H T A_pass C_pre st) {i : Torus3D H.L} (hi : i ∈ T.K_0) :
    T.t * ∑ x ∈ st.curSt.activeSet, ‖st.fullG i x‖ ^ 2 ≤ 8 * A_pass / (3 * P.c_r) := by
  have ht0 := T.t_pos; have hcr := P.hcr_pos
  have h1 := (TrialConc.passive_ward_l2_and_fourth_split st.fullG st.curSt.activeSet T.K_0
    (fun a b => (ResetGeom.torusLinfDist H.L a b : ℝ)) (fun x => st.portMass x * T.t * (st.curSt.site x).rExact.im) i
    (c_damp := (3 / 4 : ℝ) * P.c_r) (A_bd := A_pass) (t := T.t) (R := 0) (β := Freedman.betaPar) (N_near := Fintype.card (Torus3D H.L))
    (by positivity) ht0 le_rfl (by unfold Freedman.betaPar; norm_num)
    (tilePrestate_passive_ward hpre i)
    (fun x hx => by
      have hp : (3 / 4 : ℝ) ≤ st.portMass x := le_trans P.hq_lo.le (hpre.hpm_act x hx).1
      have hr := (hpre.hr_bounds x hx).1
      have := mul_le_mul hp hr hcr.le (by linarith)
      have := mul_le_mul_of_nonneg_right this ht0.le; linarith)
    (hpre.hG_pass_im i hi)
    (fun x hx => hpre.hG_pass_unw i hi x (Finset.mem_inter.mp hx).1)
    (fun x hx => hpre.hG_pass_wtd i hi x (Finset.mem_inter.mp hx).1 (Or.inr (Finset.mem_inter.mp hx).2))
    (Finset.card_le_univ _)).1
  exact h1.trans_eq (by field_simp [hcr.ne']; ring)

/-- Spatially-weighted `S`-moment over remaining active slots `R = remSlots ∩ activeSet` valid for EVERY active `i`! -/
private lemma tilePrestate_active_rem_wtd_S_le {A_pass C_pre : ℝ} {T : TileConfig P H s l} {st : TileExecState P H T}
    (hpre : TilePrestateCond P H T A_pass C_pre st)
    (hfar : ∀ a ∈ st.curSt.activeSet,
      ∑ x ∈ st.curSt.activeSet.filter (fun x => T.t ^ (-3 : ℝ) < (ResetGeom.torusLinfDist H.L a x : ℝ)),
        (torusSpatialWeight H.L a x) ^ 2 * ‖tilePhysH T st a x‖ ^ 2 ≤ P.C_A ^ 2 * T.t ^ 4)
    (hrem_sub_test : ∀ x ∈ st.remSlots, x ∈ T.Q_test)
    {i : Torus3D H.L} (hi : i ∈ st.curSt.activeSet) :
    let C_col := physColConst C_pre P.c_r P.C_r P.c_A P.C_A
    ∑ x ∈ st.remSlots.toFinset ∩ st.curSt.activeSet,
      (torusSpatialWeight H.L i x) ^ 2 * ‖tilePhysH T st i x‖ ^ 2 * (‖tileDiagU T st x‖ ^ 2 + T.t) ≤
      (4 * (4 * C_pre + C_pre ^ 4 + C_col ^ 2) + P.C_A ^ 2 * (C_pre ^ 2 + 1)) *
        T.t ^ (Freedman.deltaPar / 2 - 6 * Freedman.betaPar) := by
  intro C_col
  have ht0 := T.t_pos; have ht1 := T.t_le_one; have hC0 : 0 < C_pre := lt_of_lt_of_le zero_lt_one hpre.hC_ge1
  have hCA : 0 < P.C_A := lt_of_lt_of_le P.hcA_pos P.hcA_le
  have han := tilePrestate_physH_analytic_bounds hpre
  set R := st.remSlots.toFinset ∩ st.curSt.activeSet
  by_cases hiQ : i ∈ T.Q_test
  · have h1 := (tilePrestate_wtd_h_moments hpre hfar hi).2.2 hiQ
    refine ((Finset.sum_le_univ_sum_of_nonneg (s := R) fun _ => by positivity).trans h1).trans ?_
    exact mul_le_mul_of_nonneg_right (by linarith [hpre.hC_ge1]) (Real.rpow_nonneg ht0.le _)
  · by_cases hstrip : ∃ q ∈ T.Q_test, (ResetGeom.torusLinfDist H.L i q : ℝ) ≤ T.t ^ (-3 : ℝ)
    · have hSi : TrialUpdates.weightedDefectS (tilePhysH T st) (tileDiagU T st) i ≤ 4 * C_pre * T.t ^ (Freedman.deltaPar / 2) := by
        have h1 := (hpre.hS_strip i hi hiQ hstrip).trans (mul_le_mul_of_nonneg_left ((tileConfig_rExp_bounds T).2.2.1.trans (tileConfig_rExp_bounds T).2.2.2.2) hC0.le)
        linarith
      -- Split `st.curSt.activeSet` into `S_near` (`≤ t^{-3}`) and `S_far` (`> t^{-3}`), identical to `tilePrestate_wtd_h_moments`!
      set S_near := st.curSt.activeSet.filter fun a => (ResetGeom.torusLinfDist H.L i a : ℝ) ≤ T.t ^ (-3 : ℝ)
      set S_far := st.curSt.activeSet.filter fun a => T.t ^ (-3 : ℝ) < (ResetGeom.torusLinfDist H.L i a : ℝ)
      have hsub : R ⊆ st.curSt.activeSet := Finset.inter_subset_right
      refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity).trans ?_
      rw [← Finset.sum_filter_add_sum_filter_not st.curSt.activeSet (fun a => (ResetGeom.torusLinfDist H.L i a : ℝ) ≤ T.t ^ (-3 : ℝ)),
        Finset.sum_congr (show st.curSt.activeSet.filter (fun a => ¬(ResetGeom.torusLinfDist H.L i a : ℝ) ≤ T.t ^ (-3 : ℝ)) = S_far by ext a; simp [S_far, not_le]) (fun _ _ => rfl)]
      have hnear_w2 : ∀ a ∈ S_near, (torusSpatialWeight H.L i a) ^ 2 ≤ 4 * T.t ^ (-(6 * Freedman.betaPar)) := fun a ha => by
        have hβ0 : (0 : ℝ) ≤ Freedman.betaPar := by unfold Freedman.betaPar; norm_num
        have ht3 : (1 : ℝ) ≤ T.t ^ (-3 : ℝ) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos ht0 ht1 (by norm_num)
        have h2b : (2 : ℝ) ^ Freedman.betaPar ≤ 2 := by
          conv_rhs => rw [← Real.rpow_one (2 : ℝ)]
          exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by unfold Freedman.betaPar; norm_num)
        have hw : torusSpatialWeight H.L i a ≤ 2 * T.t ^ (-(3 * Freedman.betaPar)) := by
          unfold torusSpatialWeight TrialConc.spatialWeight
          calc _ ≤ (2 * T.t ^ (-3 : ℝ)) ^ Freedman.betaPar := Real.rpow_le_rpow (by positivity) (by linarith [(Finset.mem_filter.mp ha).2]) hβ0
            _ = 2 ^ Freedman.betaPar * (T.t ^ (-3 : ℝ)) ^ Freedman.betaPar := Real.mul_rpow (by norm_num) (Real.rpow_nonneg ht0.le _)
            _ ≤ 2 * T.t ^ (-(3 * Freedman.betaPar)) := by
                rw [← Real.rpow_mul ht0.le, show (-3 : ℝ) * Freedman.betaPar = -(3 * Freedman.betaPar) by ring]
                exact mul_le_mul_of_nonneg_right h2b (Real.rpow_nonneg ht0.le _)
        have hsq := pow_le_pow_left₀ (torusSpatialWeight_pos H.L i a).le hw 2
        rw [mul_pow, ← Real.rpow_natCast (T.t ^ _) 2, ← Real.rpow_mul ht0.le] at hsq
        refine hsq.trans_eq ?_; norm_num; congr 2; ring
      have hS_all : ∑ a ∈ st.curSt.activeSet, ‖tilePhysH T st i a‖ ^ 2 * (‖tileDiagU T st a‖ ^ 2 + T.t) ≤
          (4 * C_pre + C_pre ^ 4 + C_col ^ 2) * T.t ^ (Freedman.deltaPar / 2) := by
        have ht_le : T.t ≤ T.t ^ (Freedman.deltaPar / 2) := by
          conv_lhs => rw [← Real.rpow_one T.t]
          exact Real.rpow_le_rpow_of_exponent_ge ht0 ht1 (by unfold Freedman.deltaPar; norm_num)
        have hUsum : ∑ a ∈ st.curSt.activeSet, ‖tilePhysH T st i a‖ ^ 2 * ‖tileDiagU T st a‖ ^ 2 ≤ (4 * C_pre + C_pre ^ 4) * T.t ^ (Freedman.deltaPar / 2) := by
          refine (Finset.sum_le_univ_sum_of_nonneg fun _ => by positivity).trans ?_
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i),
            show ∑ a ∈ Finset.univ.erase i, ‖tilePhysH T st i a‖ ^ 2 * ‖tileDiagU T st a‖ ^ 2 = TrialUpdates.weightedDefectS (tilePhysH T st) (tileDiagU T st) i by
              rw [weightedDefectS_eq_erase]; exact Finset.sum_congr rfl fun _ _ => by rw [norm_mul, mul_pow]]
          have hd : ‖tilePhysH T st i i‖ ^ 2 * ‖tileDiagU T st i‖ ^ 2 ≤ C_pre ^ 4 * T.t ^ (Freedman.deltaPar / 2) := by
            have h1 := pow_le_pow_left₀ (norm_nonneg _) (han.2.1 i i) 2; rw [mul_pow, Real.sq_sqrt ht0.le] at h1
            have ha1 : T.t ^ Freedman.aStarPar ≤ 1 := Real.rpow_le_one ht0.le ht1 (by unfold Freedman.aStarPar Freedman.sPar; norm_num)
            have hUi : ‖tileDiagU T st i‖ ≤ C_pre := (hpre.hU_cap i hi).trans (by nlinarith)
            exact (mul_le_mul h1 (pow_le_pow_left₀ (norm_nonneg _) hUi 2) (sq_nonneg _) (by positivity)).trans
              ((by ring_nf; rfl : (C_pre ^ 2 * T.t) * C_pre ^ 2 ≤ C_pre ^ 4 * T.t).trans (mul_le_mul_of_nonneg_left ht_le (by positivity)))
          linarith
        have ht_sum : ∑ a ∈ st.curSt.activeSet, ‖tilePhysH T st i a‖ ^ 2 * T.t ≤ C_col ^ 2 * T.t ^ (Freedman.deltaPar / 2) := by
          rw [← Finset.sum_mul]; exact mul_le_mul ((Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _).trans (han.2.2.1 i)) ht_le ht0.le (sq_nonneg _)
        simp_rw [mul_add]; rw [Finset.sum_add_distrib]; linarith
      have hnear : ∑ a ∈ S_near, (torusSpatialWeight H.L i a) ^ 2 * ‖tilePhysH T st i a‖ ^ 2 * (‖tileDiagU T st a‖ ^ 2 + T.t) ≤
          4 * (4 * C_pre + C_pre ^ 4 + C_col ^ 2) * T.t ^ (Freedman.deltaPar / 2 - 6 * Freedman.betaPar) := by
        calc _ ≤ (4 * T.t ^ (-(6 * Freedman.betaPar))) * ∑ a ∈ S_near, ‖tilePhysH T st i a‖ ^ 2 * (‖tileDiagU T st a‖ ^ 2 + T.t) := by
              rw [Finset.mul_sum]; exact Finset.sum_le_sum fun a ha => by
                have := mul_le_mul_of_nonneg_right (hnear_w2 a ha) (show 0 ≤ ‖tilePhysH T st i a‖ ^ 2 * (‖tileDiagU T st a‖ ^ 2 + T.t) by positivity); linarith
          _ ≤ (4 * T.t ^ (-(6 * Freedman.betaPar))) * ((4 * C_pre + C_pre ^ 4 + C_col ^ 2) * T.t ^ (Freedman.deltaPar / 2)) :=
              mul_le_mul_of_nonneg_left ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by positivity).trans hS_all) (by positivity)
          _ = 4 * (4 * C_pre + C_pre ^ 4 + C_col ^ 2) * (T.t ^ (-(6 * Freedman.betaPar)) * T.t ^ (Freedman.deltaPar / 2)) := by ring
          _ = _ := by rw [← Real.rpow_add ht0]; congr 2; ring
      have hfarS : ∑ a ∈ S_far, (torusSpatialWeight H.L i a) ^ 2 * ‖tilePhysH T st i a‖ ^ 2 * (‖tileDiagU T st a‖ ^ 2 + T.t) ≤
          P.C_A ^ 2 * (C_pre ^ 2 + 1) * T.t ^ (Freedman.deltaPar / 2 - 6 * Freedman.betaPar) := by
        have ht4 : T.t ^ 4 ≤ T.t ^ (Freedman.deltaPar / 2 - 6 * Freedman.betaPar) := by
          rw [← Real.rpow_natCast T.t 4]; exact Real.rpow_le_rpow_of_exponent_ge ht0 ht1 (by unfold Freedman.deltaPar Freedman.betaPar; norm_num)
        calc _ ≤ (C_pre ^ 2 + 1) * ∑ a ∈ S_far, (torusSpatialWeight H.L i a) ^ 2 * ‖tilePhysH T st i a‖ ^ 2 := by
              rw [Finset.mul_sum]; refine Finset.sum_le_sum fun a ha => ?_
              have ha1 : T.t ^ Freedman.aStarPar ≤ 1 := Real.rpow_le_one ht0.le ht1 (by unfold Freedman.aStarPar Freedman.sPar; norm_num)
              have hUa : ‖tileDiagU T st a‖ ≤ C_pre := (hpre.hU_cap a (Finset.mem_filter.mp ha).1).trans (by nlinarith)
              have h2 := pow_le_pow_left₀ (norm_nonneg _) hUa 2
              have := mul_le_mul_of_nonneg_left (show ‖tileDiagU T st a‖ ^ 2 + T.t ≤ C_pre ^ 2 + 1 by linarith)
                (mul_nonneg (sq_nonneg (torusSpatialWeight H.L i a)) (sq_nonneg ‖tilePhysH T st i a‖)); linarith
          _ ≤ (C_pre ^ 2 + 1) * (P.C_A ^ 2 * T.t ^ 4) := mul_le_mul_of_nonneg_left (hfar i hi) (by positivity)
          _ = P.C_A ^ 2 * (C_pre ^ 2 + 1) * T.t ^ 4 := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left ht4 (by positivity)
      linarith
    · push Not at hstrip
      have hsub : R ⊆ st.curSt.activeSet.filter (fun x => T.t ^ (-3 : ℝ) < (ResetGeom.torusLinfDist H.L i x : ℝ)) := fun x hx =>
        Finset.mem_filter.mpr ⟨(Finset.mem_inter.mp hx).2, hstrip x (hrem_sub_test x (List.mem_toFinset.mp (Finset.mem_inter.mp hx).1))⟩
      have ht4 : T.t ^ 4 ≤ T.t ^ (Freedman.deltaPar / 2 - 6 * Freedman.betaPar) := by
        rw [← Real.rpow_natCast T.t 4]; exact Real.rpow_le_rpow_of_exponent_ge ht0 ht1 (by unfold Freedman.deltaPar Freedman.betaPar; norm_num)
      calc _ ≤ (C_pre ^ 2 + 1) * ∑ x ∈ R, (torusSpatialWeight H.L i x) ^ 2 * ‖tilePhysH T st i x‖ ^ 2 := by
            rw [Finset.mul_sum]; refine Finset.sum_le_sum fun x hx => ?_
            have ha1 : T.t ^ Freedman.aStarPar ≤ 1 := Real.rpow_le_one ht0.le ht1 (by unfold Freedman.aStarPar Freedman.sPar; norm_num)
            have hUx : ‖tileDiagU T st x‖ ≤ C_pre := (hpre.hU_cap x (Finset.mem_inter.mp hx).2).trans (by nlinarith)
            have h2 := pow_le_pow_left₀ (norm_nonneg _) hUx 2
            have := mul_le_mul_of_nonneg_left (show ‖tileDiagU T st x‖ ^ 2 + T.t ≤ C_pre ^ 2 + 1 by linarith)
              (mul_nonneg (sq_nonneg (torusSpatialWeight H.L i x)) (sq_nonneg ‖tilePhysH T st i x‖)); linarith
        _ ≤ (C_pre ^ 2 + 1) * (P.C_A ^ 2 * T.t ^ 4) :=
            mul_le_mul_of_nonneg_left ((Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity).trans (hfar i hi)) (by positivity)
        _ = P.C_A ^ 2 * (C_pre ^ 2 + 1) * T.t ^ 4 := by ring
        _ ≤ P.C_A ^ 2 * (C_pre ^ 2 + 1) * T.t ^ (Freedman.deltaPar / 2 - 6 * Freedman.betaPar) := mul_le_mul_of_nonneg_left ht4 (by positivity)
        _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith [show 0 ≤ 4 * (4 * C_pre + C_pre ^ 4 + C_col ^ 2) by positivity]) (Real.rpow_nonneg ht0.le _)

/-- Deterministic far-step jump bound for both `recPassUnwFar` and `recPassWtdFar`. -/
private lemma step_passive_far_jump_le {A_pass C_pre : ℝ} {B_cap : ℕ} {T : TileConfig P H s l}
    (st0 : GlobalStageState H.L) (initSign : Torus3D H.L → Bool)
    {k : ℕ} (hk : k < T.numSlots) (hB : T.B_cap ≤ B_cap) (hC_ge1 : 1 ≤ C_pre) (hA_ge1 : 1 ≤ A_pass)
    (hpre_k : ∀ ω, (runTilePrefix T st0 initSign A_pass k ω).stopped = false →
      TilePrestateCond P H T A_pass C_pre (runTilePrefix T st0 initSign A_pass k ω))
    (hsm : TileStepSmallParams P H T C_pre)
    (hR0_alarm : ((B_cap + 1 : ℕ) : ℝ) * (T.R0 : ℝ) ≤ (1 / 20 : ℝ) * (T.Ralarm : ℝ))
    (hneum_pass : 2 * A_pass * ((B_cap : ℝ) * (2 * H.lam + (C_pre + P.C_r) * Real.sqrt T.t) +
      (5 * ((B_cap + 1 : ℕ) : ℝ)) ^ 3 * T.t ^ (-(3 * Freedman.uPar)) * (C_pre + 1 + P.C_r) * Real.sqrt T.t) ≤ 1 / 2)
    {i j : Torus3D H.L} (hi : i ∈ T.K_0) (hj : j ∈ T.K_0) (ω : TileOmega P H T) :
    ‖(runTilePrefix T st0 initSign A_pass (k + 1) ω).recPassUnwFar i j - (runTilePrefix T st0 initSign A_pass k ω).recPassUnwFar i j‖ ≤
      constJumpP C_pre A_pass P.C_r P.c_A P.C_A * T.t ^ (Freedman.betaPar / 1000) ∧
    ‖(runTilePrefix T st0 initSign A_pass (k + 1) ω).recPassWtdFar i j - (runTilePrefix T st0 initSign A_pass k ω).recPassWtdFar i j‖ ≤
      constJumpP C_pre A_pass P.C_r P.c_A P.C_A * T.t ^ (Freedman.betaPar / 1000) := by
  have ht0 := T.t_pos; have ht1 := T.t_le_one; have hcr := P.hcr_pos; have hcA := P.hcA_pos
  have hCr : 0 < P.C_r := lt_of_lt_of_le hcr P.hcr_le; have hCA : 0 < P.C_A := lt_of_lt_of_le hcA P.hcA_le
  have hA0 : 0 < A_pass := by linarith
  have hC0 : 0 < C_pre := by linarith
  have hlam_nn : 0 ≤ H.lam := Real.sqrt_nonneg _
  have hJp := (constP_pos B_cap hC_ge1 hA_ge1 le_rfl hcr P.hcr_le hcA P.hcA_le).1
  set st := runTilePrefix T st0 initSign A_pass k ω
  cases hstop : st.stopped
  · have hpre := hpre_k ω hstop
    have hlen : st.remSlots.length = T.numSlots - k := (runTilePrefix_remSlots_invariants T st0 initSign A_pass k ω).1 hstop hk.le
    set x := st.remSlots[(omegaLehmer T ω ⟨k, hk⟩).val]'(by rw [hlen]; exact (omegaLehmer T ω ⟨k, hk⟩).isLt)
    set ξ := omegaAuxBit T ω ⟨k, hk⟩
    have hself := stepOverride_self T st0 initSign A_pass hk ω
    have hdec := stepTileExec_step_decomp st0 initSign hk ω hstop hpre hsm (omegaLehmer T ω ⟨k, hk⟩) ξ (fun c => ω c.1)
    dsimp only [ξ] at hdec; rw [hself] at hdec
    change ‖(runTilePrefix T st0 initSign A_pass (k + 1) ω).recPassUnwFar i j - (runTilePrefix T st0 initSign A_pass k ω).recPassUnwFar i j‖ ≤ _ ∧
      ‖(runTilePrefix T st0 initSign A_pass (k + 1) ω).recPassWtdFar i j - (runTilePrefix T st0 initSign A_pass k ω).recPassWtdFar i j‖ ≤ _
    rw [hdec.2.2.2.2.2.2.2.2.1 i j, hdec.2.2.2.2.2.2.2.2.2 i j]
    have hcore : stepIsFar T st x ω i j = true →
        torusSpatialWeight H.L i j * ‖stepFillG T st x ξ ω i j‖ ≤ constJumpP C_pre A_pass P.C_r P.c_A P.C_A * T.t ^ (Freedman.betaPar / 1000) := by
      intro hfar_t
      have hx_rem : x ∈ st.remSlots := List.getElem_mem _
      have hx_tile : x ∈ T.Q_tile := List.mem_toFinset.mpr ((runTilePrefix_structural_invariants T st0 initSign A_pass k ω).1 x hx_rem)
      have hx_K0 : x ∈ T.K_0 := T.hslots_sub_K0 hx_tile
      by_cases hx_act : x ∈ st.curSt.activeSet
      · have hx_nt : (st.curSt.site x).kind ≠ .terminal := (Finset.mem_filter.mp hx_act).2
        by_cases hcase : ¬((st.curSt.site x).kind = .auxiliary ∨ T.allAux = true) ∧ T.isLate = true ∧ 1 ≤ s ∧ omegaNextFlip T ω x = true
        · rcases hcase with ⟨hnaux, hlate, hs1, hnf⟩
          have hx_coup : (st.curSt.site x).kind = .coupled := by
            cases hk' : (st.curSt.site x).kind with | coupled => rfl | auxiliary => exact absurd (Or.inl hk') hnaux | terminal => exact absurd hk' hx_nt
          set finSign := omegaFinalSign T st.savedSign ω
          set cs := bfsCascade T.B_cap T.R0 (st.curSt.activeSet \ st.curSt.pendingSet) st.savedSign finSign x
          cases hab : cs.aborted
          · have hfar_dist : T.Ralarm < 10 * ResetGeom.torusLinfDist H.L i x ∧ T.Ralarm < 10 * ResetGeom.torusLinfDist H.L j x := by
              simp only [stepIsFar, hx_nt, hnaux, hlate, hs1, hnf, or_self, and_self, ↓reduceIte, decide_eq_true_eq] at hfar_t; exact hfar_t
            have hdet := tile_cascade_det_bounds hpre hsm.ht_small hsm.ht_U hsm.hlam_r hsm.hneum_casc hsm.hneum_ord hx_rem hx_act hx_coup finSign
            have hdet_na := hdet.2.2.2.1 hab
            have hbase := bfsCascade_invariants T.B_cap T.R0 (by have := T.hB_ge; omega) (st.curSt.activeSet \ st.curSt.pendingSet) st.savedSign finSign x
            have hZ_K0 : ∀ z ∈ cs.queried, z ∈ T.K_0 := fun z hz => (T.hU_cascade_closed x hx_tile z (hbase.2.1 z hz)).2
            set dZ : Torus3D H.L → ℂ := fun z => if z ∈ cs.queried then ((P.σ * Anderson3D.signVal (finSign z) : ℝ) : ℂ) - tilePhysDiag T st z else 0
            let G_trunc : Matrix (Torus3D H.L) (Torus3D H.L) ℂ := fun a b =>
              if a ∈ T.K_0 ∧ b ∈ T.K_0 ∧ (a ∈ st.curSt.activeSet ∨ b ∈ st.curSt.activeSet) then st.fullG a b else 0
            have hGt_wtd : ∀ a b, torusSpatialWeight H.L a b * ‖G_trunc a b‖ ≤ 2 * A_pass := fun a b => by
              dsimp only [G_trunc]; split_ifs with h
              · exact hpre.hG_pass_wtd a h.1 b h.2.1 h.2.2
              · rw [norm_zero, mul_zero]; positivity
            have hGt_eq : ∀ a ∈ T.K_0, ∀ z ∈ cs.queried, G_trunc a z = st.fullG a z ∧ G_trunc z a = st.fullG z a := fun a ha z hz =>
              ⟨by dsimp only [G_trunc]; exact ite_eq_left ⟨ha, hZ_K0 z hz, Or.inr (hdet.1 hz)⟩, by dsimp only [G_trunc]; exact ite_eq_left ⟨hZ_K0 z hz, ha, Or.inl (hdet.1 hz)⟩⟩
            have hD_le : ∑ z : {z // z ∈ cs.queried}, ‖dZ z.1‖ ≤
                (B_cap : ℝ) * (2 * H.lam + (C_pre + P.C_r) * Real.sqrt T.t) +
                  (5 * ((B_cap + 1 : ℕ) : ℝ)) ^ 3 * T.t ^ (-(3 * Freedman.uPar)) * (C_pre + 1 + P.C_r) * Real.sqrt T.t := by
              have hB_le : (T.B_cap : ℝ) ≤ (B_cap : ℝ) := by exact_mod_cast hB
              have hB1 : ((T.B_cap + 1 : ℕ) : ℝ) ≤ ((B_cap + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ hB
              have hm_le : (((2 * ((T.B_cap + 1) * T.R0) + 1) ^ 3 : ℕ) : ℝ) ≤ (5 * ((B_cap + 1 : ℕ) : ℝ)) ^ 3 * T.t ^ (-(3 * Freedman.uPar)) :=
          (m_ball_rpow_le T).trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (by push_cast at hB1 ⊢; linarith) 3) (Real.rpow_nonneg ht0.le _))
              refine hdet_na.1.trans (add_le_add (mul_le_mul_of_nonneg_right hB_le (by positivity)) ?_)
              calc _ ≤ ((5 * ((B_cap + 1 : ℕ) : ℝ)) ^ 3 * T.t ^ (-(3 * Freedman.uPar))) * (C_pre + 1 + P.C_r) * Real.sqrt T.t :=
                    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hm_le (by positivity)) (Real.sqrt_nonneg _)
                _ = _ := by ring
            have hsmall : 2 * A_pass * ∑ z : {z // z ∈ cs.queried}, ‖dZ z.1‖ ≤ 1 / 2 :=
              (mul_le_mul_of_nonneg_left hD_le (by positivity)).trans hneum_pass
            have hβ0 : (0 : ℝ) ≤ Freedman.betaPar := by unfold Freedman.betaPar; norm_num
            have hd_nn : ∀ a b : Torus3D H.L, (0 : ℝ) ≤ (ResetGeom.torusLinfDist H.L a b : ℝ) := fun _ _ => Nat.cast_nonneg _
            have hd_tri : ∀ a b c : Torus3D H.L, (ResetGeom.torusLinfDist H.L a c : ℝ) ≤ (ResetGeom.torusLinfDist H.L a b : ℝ) + (ResetGeom.torusLinfDist H.L b c : ℝ) :=
              fun a b c => by exact_mod_cast torusLinfDist_triangle H.L a b c
            have hneum := TrialConc.weighted_neumann_divisor_bound (fun a b : {z // z ∈ cs.queried} => G_trunc a.1 b.1) (fun a => dZ a.1)
              (fun a b => torusSpatialWeight H.L a.1 b.1) hA0.le (fun a b => torusSpatialWeight_ge1 H.L a.1 b.1)
              (fun a => torusSpatialWeight_self H.L a.1) (fun a b c => torusSpatialWeight_submul H.L a.1 b.1 c.1)
              (fun a b => hGt_wtd a.1 b.1) (lt_of_le_of_lt hsmall (by norm_num))
            set B_Z : Matrix {z // z ∈ cs.queried} {z // z ∈ cs.queried} ℂ :=
              Matrix.diagonal (fun a => dZ a.1) * (1 + TrialUpdates.blockSub st.fullG cs.queried * Matrix.diagonal (fun a => dZ a.1))⁻¹
            have hGZZ_eq : (fun a b : {z // z ∈ cs.queried} => G_trunc a.1 b.1) = TrialUpdates.blockSub st.fullG cs.queried := by
              ext a b; exact (hGt_eq a.1 (hZ_K0 a.1 a.2) b.1 b.2).1
            have hB_sum : ∑ a : {z // z ∈ cs.queried}, ∑ b : {z // z ∈ cs.queried}, torusSpatialWeight H.L a.1 b.1 * ‖B_Z a b‖ ≤ 1 / (2 * A_pass) := by
              have h1 := hneum.2; rw [hGZZ_eq] at h1
              have hden : (1 / 2 : ℝ) ≤ 1 - 2 * A_pass * ∑ z : {z // z ∈ cs.queried}, ‖dZ z.1‖ := by linarith
              have hnum : ∑ z : {z // z ∈ cs.queried}, ‖dZ z.1‖ ≤ 1 / (4 * A_pass) := by
                rw [le_div_iff₀ (by positivity)]; linarith
              calc _ ≤ (1 / (4 * A_pass)) / (1 / 2) := h1.trans (div_le_div₀ (by positivity) hnum (by norm_num) hden)
                _ = 1 / (2 * A_pass) := by field_simp [hA0.ne']; ring
            set R_min : ℝ := (1 / 2 : ℝ) * T.t ^ (-Freedman.chiPar)
            have hR_far : ∀ a : Torus3D H.L, T.Ralarm < 10 * ResetGeom.torusLinfDist H.L a x →
                ∀ z ∈ cs.queried, R_min ≤ (ResetGeom.torusLinfDist H.L a z : ℝ) := fun a ha z hz => by
              have htri := hd_tri a z x; have hsym : ResetGeom.torusLinfDist H.L z x = ResetGeom.torusLinfDist H.L x z := torusLinfDist_symm H.L z x
              have hxz : (ResetGeom.torusLinfDist H.L x z : ℝ) ≤ (1 / 20 : ℝ) * (T.Ralarm : ℝ) := by
                have hnat : ResetGeom.torusLinfDist H.L x z ≤ (B_cap + 1) * T.R0 := (hbase.2.1 z hz).trans (Nat.mul_le_mul_right _ (Nat.succ_le_succ hB))
                exact (by exact_mod_cast hnat : (ResetGeom.torusLinfDist H.L x z : ℝ) ≤ ((B_cap + 1 : ℕ) : ℝ) * (T.R0 : ℝ)).trans hR0_alarm
              have hax : (T.Ralarm : ℝ) / 10 ≤ (ResetGeom.torusLinfDist H.L a x : ℝ) := by
                have : (T.Ralarm : ℝ) ≤ 10 * (ResetGeom.torusLinfDist H.L a x : ℝ) := by exact_mod_cast ha.le
                linarith
              have hRa : 10 * T.t ^ (-Freedman.chiPar) ≤ (T.Ralarm : ℝ) := Nat.le_ceil _
              rw [hsym] at htri; dsimp only [R_min]; linarith
            have hfar_j : ∀ z' ∈ cs.queried, R_min ≤ (ResetGeom.torusLinfDist H.L z' j : ℝ) := fun z' hz' => by
              rw [torusLinfDist_symm]; exact hR_far j hfar_dist.2 z' hz'
            have hpf := TrialConc.passive_far_reversal_jump_le G_trunc
              (fun a b => if ha : a ∈ cs.queried then if hb : b ∈ cs.queried then B_Z ⟨a, ha⟩ ⟨b, hb⟩ else 0 else 0)
              cs.queried (fun a b => (ResetGeom.torusLinfDist H.L a b : ℝ)) i j hβ0 hA0.le (by positivity)
              hd_nn hd_tri hGt_wtd (hR_far i hfar_dist.1) hfar_j
            -- Rewrite `stepFillG` to match `-∑ a ∈ Z, ∑ b ∈ Z, G_trunc i a * B_Z * G_trunc b j`
            have hfill_eq : stepFillG T st x ξ ω i j =
                -∑ a ∈ cs.queried, ∑ b ∈ cs.queried, G_trunc i a *
                  (if ha : a ∈ cs.queried then if hb : b ∈ cs.queried then B_Z ⟨a, ha⟩ ⟨b, hb⟩ else 0 else 0) * G_trunc b j := by
              have hsqA_ne : ∀ z ∈ cs.queried, st.sqrtA z ≠ 0 := fun z hz h0 => by
                have := (hpre.hA_bounds z (hdet.1 hz)).1; rw [← hpre.hsqA z (hdet.1 hz), h0, mul_zero, norm_zero] at this; linarith
              have hsqt_ne : (Real.sqrt T.t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr ht0).ne'
              unfold stepFillG; congr 1
              rw [← sum_cascadeDispBall_prod_of_subset hbase.2.1 (fun a b => G_trunc i a *
                (if ha : a ∈ cs.queried then if hb : b ∈ cs.queried then B_Z ⟨a, ha⟩ ⟨b, hb⟩ else 0 else 0) * G_trunc b j)]
              refine Finset.sum_congr rfl fun δ _ => Finset.sum_congr rfl fun δ' _ => ?_
              have hab_nt : (bfsCascade T.B_cap T.R0 (st.curSt.activeSet \ st.curSt.pendingSet) st.savedSign (omegaFinalSign T st.savedSign ω) x).aborted ≠ true := by
                change cs.aborted ≠ true; rw [hab]; decide
              dsimp only [stepDispC]
              rw [ite_eq_right hx_nt, ite_eq_right hnaux, ite_eq_left ⟨hlate, hs1, hnf⟩, ite_eq_right hab_nt]
              by_cases h1 : x + δ ∈ cs.queried <;> by_cases h2 : x + δ' ∈ cs.queried
              · have hne1 := hsqA_ne _ h1; have hne2 := hsqA_ne _ h2
                rw [(hGt_eq i hi _ h1).1, (hGt_eq j hj _ h2).2]
                dsimp only [B_Z, dZ, cs, finSign] at h1 h2 ⊢
                simp only [h1, h2, and_self, ↓reduceDIte, ↓reduceIte]
                field_simp [hsqt_ne, hne1, hne2]
              · dsimp only [cs, finSign] at h1 h2 ⊢; simp only [h1, h2, and_false, ↓reduceDIte, ↓reduceIte, mul_zero, zero_mul]
              · dsimp only [cs, finSign] at h1 h2 ⊢; simp only [h1, false_and, ↓reduceDIte, ↓reduceIte, mul_zero, zero_mul]
              · dsimp only [cs, finSign] at h1 h2 ⊢; simp only [h1, false_and, ↓reduceDIte, ↓reduceIte, mul_zero, zero_mul]
            have hB_eq : ∑ a ∈ cs.queried, ∑ b ∈ cs.queried, torusSpatialWeight H.L a b *
                ‖if ha : a ∈ cs.queried then if hb : b ∈ cs.queried then B_Z ⟨a, ha⟩ ⟨b, hb⟩ else 0 else 0‖ =
                ∑ a : {z // z ∈ cs.queried}, ∑ b : {z // z ∈ cs.queried}, torusSpatialWeight H.L a.1 b.1 * ‖B_Z a b‖ := by
              rw [← Finset.sum_attach cs.queried]; refine Finset.sum_congr rfl fun a _ => ?_
              rw [← Finset.sum_attach cs.queried]; refine Finset.sum_congr rfl fun b _ => ?_; simp [a.2, b.2]
            have h3b : (3 : ℝ) ^ Freedman.betaPar ≤ 3 := by
              conv_rhs => rw [← Real.rpow_one (3 : ℝ)]
              exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by unfold Freedman.betaPar; norm_num)
            have h2b : (2 : ℝ) ^ Freedman.betaPar ≤ 2 := by
              conv_rhs => rw [← Real.rpow_one (2 : ℝ)]
              exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by unfold Freedman.betaPar; norm_num)
            have hR_pow : (1 + R_min) ^ (-Freedman.betaPar) ≤ 2 * T.t ^ (Freedman.betaPar / 1000) := by
              have hR_pos : 0 < R_min := by positivity
              have h1 : (1 + R_min) ^ (-Freedman.betaPar) ≤ R_min ^ (-Freedman.betaPar) := by
                rw [Real.rpow_neg (by positivity), Real.rpow_neg hR_pos.le]
                exact inv_anti₀ (Real.rpow_pos_of_pos hR_pos _) (Real.rpow_le_rpow hR_pos.le (by linarith) hβ0)
              have h2 : R_min ^ (-Freedman.betaPar) = 2 ^ Freedman.betaPar * T.t ^ (Freedman.betaPar / 1000) := by
                dsimp only [R_min]; rw [Real.mul_rpow (by norm_num) (Real.rpow_nonneg ht0.le _),
                  show (1 / 2 : ℝ) ^ (-Freedman.betaPar) = 2 ^ Freedman.betaPar by rw [one_div, Real.inv_rpow (by norm_num), Real.rpow_neg (by norm_num), inv_inv],
                  ← Real.rpow_mul ht0.le]; congr 2; unfold Freedman.chiPar; ring
              rw [h2] at h1; exact h1.trans (mul_le_mul_of_nonneg_right h2b (Real.rpow_nonneg ht0.le _))
            rw [hfill_eq, norm_neg]
            calc torusSpatialWeight H.L i j * _
                ≤ 3 ^ Freedman.betaPar * (2 * A_pass) ^ 2 * (1 + R_min) ^ (-Freedman.betaPar) * (1 / (2 * A_pass)) :=
                  hpf.trans (mul_le_mul_of_nonneg_left (hB_eq ▸ hB_sum) (by positivity))
              _ ≤ 3 * (2 * A_pass) ^ 2 * (2 * T.t ^ (Freedman.betaPar / 1000)) * (1 / (2 * A_pass)) :=
                  mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_right h3b (sq_nonneg _)) hR_pow (Real.rpow_nonneg (by positivity) _) (by positivity)) (by positivity)
              _ = 12 * A_pass * T.t ^ (Freedman.betaPar / 1000) := by field_simp [hA0.ne']; ring
              _ ≤ _ := mul_le_mul_of_nonneg_right (by unfold constJumpP; linarith [show 0 ≤ 4 * P.C_A * slotGammaMaxConst P.C_r P.c_A * A_pass ^ 2 by have : 0 ≤ slotGammaMaxConst P.C_r P.c_A := le_trans (by norm_num) (le_max_left _ _); positivity]) (Real.rpow_nonneg ht0.le _)
          · have h0 : ∀ δ δ', stepDispC T st x ξ ω δ δ' = 0 := fun δ δ' => by
              have hab' : (bfsCascade T.B_cap T.R0 (st.curSt.activeSet \ st.curSt.pendingSet) st.savedSign (omegaFinalSign T st.savedSign ω) x).aborted = true := hab
              dsimp only [stepDispC]
              rw [ite_eq_right hx_nt, ite_eq_right hnaux, ite_eq_left ⟨hlate, hs1, hnf⟩, ite_eq_left hab']
            have hG0 : stepFillG T st x ξ ω i j = 0 := by unfold stepFillG; simp [h0]
            rw [hG0, norm_zero, mul_zero]; positivity
        · have hCeq : ∀ δ δ', stepDispC T st x ξ ω δ δ' =
              if δ = 0 ∧ δ' = 0 then slotGamma T st x ξ (omegaNextFlip T ω x) / (Real.sqrt T.t : ℂ) else 0 := fun δ δ' => by
            unfold stepDispC slotGamma; by_cases ha : (st.curSt.site x).kind = .auxiliary ∨ T.allAux = true
            · simp [hx_nt, ha]
            · have hnr : ¬(T.isLate = true ∧ 1 ≤ s ∧ omegaNextFlip T ω x = true) := fun h => hcase ⟨ha, h⟩
              simp [hx_nt, ha, hnr]
          have hGeq : stepFillG T st x ξ ω i j = -((st.sqrtA x * st.sqrtA x) * slotGamma T st x ξ (omegaNextFlip T ω x)) * st.fullG i x * st.fullG x j := by
            unfold stepFillG; rw [Finset.sum_eq_single (0 : Torus3D H.L) (fun δ _ hne => Finset.sum_eq_zero fun δ' _ => by simp [hCeq, hne]) (fun h => absurd (zero_mem_cascadeDispBall T) h),
              Finset.sum_eq_single (0 : Torus3D H.L) (fun δ' _ hne => by simp [hCeq, hne]) (fun h => absurd (zero_mem_cascadeDispBall T) h)]
            simp only [hCeq, and_self, ↓reduceIte, add_zero]
            have hne : (Real.sqrt T.t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr ht0).ne'
            field_simp [hne]
          rw [hGeq, norm_mul, norm_mul, norm_neg, norm_mul, hpre.hsqA x hx_act]
          have hγ := slotGamma_noncascade_norm_le hpre hsm hx_rem hx_act ξ (omegaNextFlip T ω x) hcase
          have hG1 := hpre.hG_pass_wtd i hi x hx_K0 (Or.inr hx_act)
          have hG2 := hpre.hG_pass_wtd x hx_K0 j hj (Or.inl hx_act)
          have hw := torusSpatialWeight_submul H.L i x j
          have ha_pow : T.t ^ Freedman.aPar ≤ T.t ^ (Freedman.betaPar / 1000) :=
            Real.rpow_le_rpow_of_exponent_ge ht0 ht1 (by unfold Freedman.aPar Freedman.betaPar; norm_num)
          calc torusSpatialWeight H.L i j * (‖tileSiteA T st x‖ * ‖slotGamma T st x ξ (omegaNextFlip T ω x)‖ * ‖st.fullG i x‖ * ‖st.fullG x j‖)
              ≤ (torusSpatialWeight H.L i x * torusSpatialWeight H.L x j) * (‖tileSiteA T st x‖ * ‖slotGamma T st x ξ (omegaNextFlip T ω x)‖ * ‖st.fullG i x‖ * ‖st.fullG x j‖) :=
                mul_le_mul_of_nonneg_right hw (by positivity)
            _ = (‖tileSiteA T st x‖ * ‖slotGamma T st x ξ (omegaNextFlip T ω x)‖) * (torusSpatialWeight H.L i x * ‖st.fullG i x‖) * (torusSpatialWeight H.L x j * ‖st.fullG x j‖) := by ring
            _ ≤ (P.C_A * (slotGammaMaxConst P.C_r P.c_A * T.t ^ Freedman.aPar)) * (2 * A_pass) * (2 * A_pass) :=
                mul_le_mul (mul_le_mul (mul_le_mul (hpre.hA_bounds x hx_act).2 hγ (norm_nonneg _) hCA.le) hG1 (mul_nonneg (torusSpatialWeight_pos H.L i x).le (norm_nonneg _)) (by have : 0 ≤ slotGammaMaxConst P.C_r P.c_A := le_trans (by norm_num) (le_max_left _ _); positivity)) hG2 (mul_nonneg (torusSpatialWeight_pos H.L x j).le (norm_nonneg _)) (by have : 0 ≤ slotGammaMaxConst P.C_r P.c_A := le_trans (by norm_num) (le_max_left _ _); positivity)
            _ = 4 * P.C_A * slotGammaMaxConst P.C_r P.c_A * A_pass ^ 2 * T.t ^ Freedman.aPar := by ring
            _ ≤ 4 * P.C_A * slotGammaMaxConst P.C_r P.c_A * A_pass ^ 2 * T.t ^ (Freedman.betaPar / 1000) :=
                mul_le_mul_of_nonneg_left ha_pow (by have : 0 ≤ slotGammaMaxConst P.C_r P.c_A := le_trans (by norm_num) (le_max_left _ _); positivity)
            _ ≤ _ := mul_le_mul_of_nonneg_right (by unfold constJumpP; linarith) (Real.rpow_nonneg ht0.le _)
      · have ht : (st.curSt.site x).kind = .terminal := by by_contra h; exact hx_act (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
        have hG0 : stepFillG T st x ξ ω i j = 0 := by unfold stepFillG; simp [stepDispC, ht]
        rw [hG0, norm_zero, mul_zero]; positivity
    refine ⟨?_, ?_⟩
    · split_ifs with hf
      · have h1 : ‖stepFillG T st x ξ ω i j‖ ≤ torusSpatialWeight H.L i j * ‖stepFillG T st x ξ ω i j‖ := by simpa using mul_le_mul_of_nonneg_right (torusSpatialWeight_ge1 H.L i j) (norm_nonneg _)
        exact h1.trans (hcore hf)
      · rw [norm_zero]; positivity
    · split_ifs with hf
      · rw [norm_mul, Complex.norm_of_nonneg (torusSpatialWeight_pos H.L i j).le]; exact hcore hf.1
      · rw [norm_zero]; positivity
  · change ‖(stepTileExec T A_pass ω st).recPassUnwFar i j - st.recPassUnwFar i j‖ ≤ _ ∧
      ‖(stepTileExec T A_pass ω st).recPassWtdFar i j - st.recPassWtdFar i j‖ ≤ _
    have hz := stepTileExec_stopped_increments_zero T A_pass ω st hstop
    rw [hz.2.2.2.2.2.2.2.2.2.1, hz.2.2.2.2.2.2.2.2.2.2, sub_self, sub_self, norm_zero]; exact ⟨by positivity, by positivity⟩

/-- Factored ideal passive drift bounds (unweighted and weighted) for `step_passive_far_mean_sum_le`. -/
private lemma step_passive_far_mean_ideal_le {A_pass C_pre : ℝ} {T : TileConfig P H s l}
    (st0 : GlobalStageState H.L) (initSign : Torus3D H.L → Bool)
    {k : ℕ} {i j : Torus3D H.L} (hi : i ∈ T.K_0) (hj : j ∈ T.K_0) (ω : TileOmega P H T)
    (hpre : TilePrestateCond P H T A_pass C_pre (runTilePrefix T st0 initSign A_pass k ω))
    (hfar : ∀ a ∈ (runTilePrefix T st0 initSign A_pass k ω).curSt.activeSet,
      ∑ x ∈ (runTilePrefix T st0 initSign A_pass k ω).curSt.activeSet.filter
        (fun x => T.t ^ (-3 : ℝ) < (ResetGeom.torusLinfDist H.L a x : ℝ)),
        (torusSpatialWeight H.L a x) ^ 2 * ‖tilePhysH T (runTilePrefix T st0 initSign A_pass k ω) a x‖ ^ 2 ≤ P.C_A ^ 2 * T.t ^ 4)
    (hsm : TileStepSmallParams P H T C_pre) :
    let st := runTilePrefix T st0 initSign A_pass k ω
    let R := st.remSlots.toFinset ∩ st.curSt.activeSet
    let C_col := physColConst C_pre P.c_r P.C_r P.c_A P.C_A
    let C_γ1 := slotGammaMeanConst C_pre P.C_r P.c_A
    let Eγ : Torus3D H.L → ℂ := fun x => (1 / 2 : ℝ) • ∑ ξ : Bool, ∑ f : Bool, Replay.flipStepWeight P.q s f • slotGamma T st x ξ f
    (‖∑ x ∈ R, -(tileSiteA T st x * Eγ x * st.fullG i x * st.fullG x j)‖ ≤
      P.C_A * C_γ1 * (C_pre + 1) * (8 * A_pass / (3 * P.c_r)) * T.t ^ Freedman.aStarPar) ∧
    ((i ∈ st.curSt.activeSet ∨ j ∈ st.curSt.activeSet) →
      torusSpatialWeight H.L i j * ‖∑ x ∈ R, -(tileSiteA T st x * Eγ x * st.fullG i x * st.fullG x j)‖ ≤
        2 * T.C_tile * P.C_A * C_γ1 * Real.sqrt (2 * (4 * (4 * C_pre + C_pre ^ 4 + C_col ^ 2) + P.C_A ^ 2 * (C_pre ^ 2 + 1)) / P.c_A ^ 2 +
          8 * (C_pre ^ 2 + 1) * A_pass ^ 2) * Real.sqrt (8 * A_pass / (3 * P.c_r)) * T.t ^ Freedman.aStarPar) := by
  intro st R C_col C_γ1 Eγ
  have ht0 := T.t_pos; have ht1 := T.t_le_one; have hcr := P.hcr_pos; have hcA := P.hcA_pos
  have hCr : 0 < P.C_r := lt_of_lt_of_le hcr P.hcr_le; have hCA : 0 < P.C_A := lt_of_lt_of_le hcA P.hcA_le
  have hC0 : 0 < C_pre := lt_of_lt_of_le zero_lt_one hpre.hC_ge1; have hA0 : 0 < A_pass := lt_of_lt_of_le zero_lt_one hpre.hA_ge1; have hCt0 : 0 < T.C_tile := lt_of_lt_of_le zero_lt_one T.hC_tile_ge1
  have hrem_test : ∀ x ∈ st.remSlots, x ∈ T.Q_test := fun x hx => T.hslots_sub_test (List.mem_toFinset.mpr ((runTilePrefix_structural_invariants T st0 initSign A_pass k ω).1 x hx))
  have hg1_nn : 0 ≤ C_γ1 := le_trans (by norm_num) (le_max_left _ _)
  have hGsym_pt : ∀ a b, st.fullG a b = st.fullG b a := fun a b => by simpa [Matrix.transpose_apply] using congrFun (congrFun hpre.hGsym b) a
  have hpl2_i := tilePrestate_passive_l2_le hpre hi
  have hpl2_j := tilePrestate_passive_l2_le hpre hj
  -- Ideal unweighted mean bound
  have hid_unw : ‖∑ x ∈ R, -(tileSiteA T st x * Eγ x * st.fullG i x * st.fullG x j)‖ ≤
      P.C_A * C_γ1 * (C_pre + 1) * (8 * A_pass / (3 * P.c_r)) * T.t ^ Freedman.aStarPar := by
    have hpt : ∀ x ∈ R, ‖-(tileSiteA T st x * Eγ x * st.fullG i x * st.fullG x j)‖ ≤
        P.C_A * C_γ1 * (C_pre + 1) * T.t ^ Freedman.aStarPar * (T.t * ‖st.fullG i x‖ * ‖st.fullG x j‖) := fun x hx => by
      have hx_rem : x ∈ st.remSlots := List.mem_toFinset.mp (Finset.mem_inter.mp hx).1
      have hx_act : x ∈ st.curSt.activeSet := (Finset.mem_inter.mp hx).2
      rw [norm_neg, norm_mul, norm_mul, norm_mul]
      have hm := (tile_single_slot_gamma_and_c_moments hpre hsm.ht_small hsm.ht_U hsm.ht_aux hsm.ht_sec hsm.hlam_r hx_rem hx_act).2.2.1
      have hsqt_a : Real.sqrt T.t ≤ T.t ^ Freedman.aStarPar := by rw [Real.sqrt_eq_rpow]; exact Real.rpow_le_rpow_of_exponent_ge ht0 ht1 (by unfold Freedman.aStarPar Freedman.sPar; norm_num)
      have hU_sqt : ‖tileDiagU T st x‖ + Real.sqrt T.t ≤ (C_pre + 1) * T.t ^ Freedman.aStarPar := by linarith [hpre.hU_cap x hx_act]
      have hw1 : P.w ≤ 1 := by linarith [P.hw_lt_quarter]
      have hE_le : ‖Eγ x‖ ≤ C_γ1 * (C_pre + 1) * T.t ^ Freedman.aStarPar * T.t :=
        hm.trans (by
          calc C_γ1 * (P.w * T.t) * (‖tileDiagU T st x‖ + Real.sqrt T.t)
              ≤ C_γ1 * (1 * T.t) * ((C_pre + 1) * T.t ^ Freedman.aStarPar) :=
                mul_le_mul (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hw1 ht0.le) hg1_nn) hU_sqt (by positivity) (by positivity)
            _ = _ := by ring)
      calc _ ≤ P.C_A * (C_γ1 * (C_pre + 1) * T.t ^ Freedman.aStarPar * T.t) * ‖st.fullG i x‖ * ‖st.fullG x j‖ :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul (hpre.hA_bounds x hx_act).2 hE_le (norm_nonneg _) hCA.le) (norm_nonneg _)) (norm_nonneg _)
        _ = _ := by ring
    have hcs : T.t * ∑ x ∈ R, ‖st.fullG i x‖ * ‖st.fullG x j‖ ≤ 8 * A_pass / (3 * P.c_r) := by
      have h1 := Finset.sum_mul_sq_le_sq_mul_sq R (fun x => ‖st.fullG i x‖) (fun x => ‖st.fullG x j‖)
      have hsub : R ⊆ st.curSt.activeSet := Finset.inter_subset_right
      have ha : T.t * ∑ x ∈ R, ‖st.fullG i x‖ ^ 2 ≤ 8 * A_pass / (3 * P.c_r) :=
        (mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => sq_nonneg _) ht0.le).trans hpl2_i
      have hb : T.t * ∑ x ∈ R, ‖st.fullG x j‖ ^ 2 ≤ 8 * A_pass / (3 * P.c_r) := by
        have hsym : ∑ x ∈ R, ‖st.fullG x j‖ ^ 2 = ∑ x ∈ R, ‖st.fullG j x‖ ^ 2 := Finset.sum_congr rfl fun x _ => by rw [hGsym_pt x j]
        rw [hsym]; exact (mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => sq_nonneg _) ht0.le).trans hpl2_j
      refine le_of_sq_le_sq ?_ (by positivity)
      rw [mul_pow, sq (8 * A_pass / (3 * P.c_r))]
      exact (mul_le_mul_of_nonneg_left h1 (sq_nonneg T.t)).trans ((by ring_nf; rfl : T.t ^ 2 * ((∑ x ∈ R, ‖st.fullG i x‖ ^ 2) * ∑ x ∈ R, ‖st.fullG x j‖ ^ 2) ≤ (T.t * ∑ x ∈ R, ‖st.fullG i x‖ ^ 2) * (T.t * ∑ x ∈ R, ‖st.fullG x j‖ ^ 2)).trans (mul_le_mul ha hb (by positivity) (by positivity)))
    calc _ ≤ ∑ x ∈ R, ‖-(tileSiteA T st x * Eγ x * st.fullG i x * st.fullG x j)‖ := norm_sum_le _ _
      _ ≤ (P.C_A * C_γ1 * (C_pre + 1) * T.t ^ Freedman.aStarPar) * (T.t * ∑ x ∈ R, ‖st.fullG i x‖ * ‖st.fullG x j‖) := by
          rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_le_sum fun x hx => (hpt x hx).trans_eq (by ring)
      _ ≤ (P.C_A * C_γ1 * (C_pre + 1) * T.t ^ Freedman.aStarPar) * (8 * A_pass / (3 * P.c_r)) := mul_le_mul_of_nonneg_left hcs (by positivity)
      _ = _ := by ring
  -- Ideal weighted mean bound (when `i ∈ activeSet ∨ j ∈ activeSet`)
  have hid_wtd : (i ∈ st.curSt.activeSet ∨ j ∈ st.curSt.activeSet) →
      torusSpatialWeight H.L i j * ‖∑ x ∈ R, -(tileSiteA T st x * Eγ x * st.fullG i x * st.fullG x j)‖ ≤
        2 * T.C_tile * P.C_A * C_γ1 * Real.sqrt (2 * (4 * (4 * C_pre + C_pre ^ 4 + C_col ^ 2) + P.C_A ^ 2 * (C_pre ^ 2 + 1)) / P.c_A ^ 2 +
          8 * (C_pre ^ 2 + 1) * A_pass ^ 2) * Real.sqrt (8 * A_pass / (3 * P.c_r)) * T.t ^ Freedman.aStarPar := by
    have hside : ∀ a b : Torus3D H.L, a ∈ T.K_0 → b ∈ T.K_0 → a ∈ st.curSt.activeSet →
        torusSpatialWeight H.L a b * ‖∑ x ∈ R, -(tileSiteA T st x * Eγ x * st.fullG a x * st.fullG x b)‖ ≤
          2 * T.C_tile * P.C_A * C_γ1 * Real.sqrt (2 * (4 * (4 * C_pre + C_pre ^ 4 + C_col ^ 2) + P.C_A ^ 2 * (C_pre ^ 2 + 1)) / P.c_A ^ 2 +
            8 * (C_pre ^ 2 + 1) * A_pass ^ 2) * Real.sqrt (8 * A_pass / (3 * P.c_r)) * T.t ^ Freedman.aStarPar := fun a b ha hb haA => by
      have hpl2_b := tilePrestate_passive_l2_le hpre hb
      have hremS := tilePrestate_active_rem_wtd_S_le hpre hfar hrem_test haA
      have hwG_sum : T.t * ∑ x ∈ R, (torusSpatialWeight H.L a x) ^ 2 * ‖st.fullG a x‖ ^ 2 * (‖tileDiagU T st x‖ + Real.sqrt T.t) ^ 2 ≤
          (2 * (4 * (4 * C_pre + C_pre ^ 4 + C_col ^ 2) + P.C_A ^ 2 * (C_pre ^ 2 + 1)) / P.c_A ^ 2 + 8 * (C_pre ^ 2 + 1) * A_pass ^ 2) *
            T.t ^ (Freedman.deltaPar / 2 - 6 * Freedman.betaPar) := by
        have hpt : ∀ x ∈ R, T.t * ((torusSpatialWeight H.L a x) ^ 2 * ‖st.fullG a x‖ ^ 2 * (‖tileDiagU T st x‖ + Real.sqrt T.t) ^ 2) ≤
            (2 / P.c_A ^ 2) * ((torusSpatialWeight H.L a x) ^ 2 * ‖tilePhysH T st a x‖ ^ 2 * (‖tileDiagU T st x‖ ^ 2 + T.t)) +
              (if x = a then 8 * (C_pre ^ 2 + 1) * A_pass ^ 2 * T.t else 0) := fun x hx => by
          have hxA := (Finset.mem_inter.mp hx).2
          have h2sq : (‖tileDiagU T st x‖ + Real.sqrt T.t) ^ 2 ≤ 2 * (‖tileDiagU T st x‖ ^ 2 + T.t) := by
            have := Real.sq_sqrt ht0.le; nlinarith [sq_nonneg (‖tileDiagU T st x‖ - Real.sqrt T.t)]
          by_cases hxa : x = a
          · subst hxa; rw [ite_eq_left rfl, torusSpatialWeight_self, one_pow, one_mul]
            have ha1 : T.t ^ Freedman.aStarPar ≤ 1 := Real.rpow_le_one ht0.le ht1 (by unfold Freedman.aStarPar Freedman.sPar; norm_num)
            have hUa : ‖tileDiagU T st x‖ ≤ C_pre := (hpre.hU_cap x hxA).trans (by nlinarith)
            have hU2 : ‖tileDiagU T st x‖ ^ 2 + T.t ≤ C_pre ^ 2 + 1 := by have := pow_le_pow_left₀ (norm_nonneg _) hUa 2; linarith
            have hG2 := pow_le_pow_left₀ (norm_nonneg _) (hpre.hG_pass_unw x ha x ha) 2
            exact le_add_of_nonneg_of_le (by positivity) (by nlinarith [mul_le_mul hG2 (h2sq.trans (mul_le_mul_of_nonneg_left hU2 (by norm_num))) (sq_nonneg _) (by positivity)])
          · rw [ite_eq_right hxa, add_zero]
            have hne : a ≠ x := Ne.symm hxa
            have hnorm : ‖tilePhysH T st a x‖ ^ 2 = T.t * ‖tileSiteA T st a‖ * ‖tileSiteA T st x‖ * ‖st.fullG a x‖ ^ 2 := by
              simp only [tilePhysH, haA, hxA, and_self, ↓reduceIte, tilePhysW, TrialUpdates.physW, hne, false_and, sub_zero, norm_mul,
                Complex.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt ht0.le]
              rw [← show ‖st.sqrtA a‖ ^ 2 = ‖tileSiteA T st a‖ by rw [← hpre.hsqA a haA, norm_mul, sq],
                ← show ‖st.sqrtA x‖ ^ 2 = ‖tileSiteA T st x‖ by rw [← hpre.hsqA x hxA, norm_mul, sq]]; ring
            have hG_le : T.t * ‖st.fullG a x‖ ^ 2 ≤ ‖tilePhysH T st a x‖ ^ 2 / P.c_A ^ 2 := by
              rw [le_div_iff₀ (sq_pos_of_pos hcA), hnorm]
              have hA2 : P.c_A ^ 2 ≤ ‖tileSiteA T st a‖ * ‖tileSiteA T st x‖ := by rw [sq]; exact mul_le_mul (hpre.hA_bounds a haA).1 (hpre.hA_bounds x hxA).1 hcA.le (norm_nonneg _)
              have := mul_le_mul_of_nonneg_right hA2 (mul_nonneg ht0.le (sq_nonneg ‖st.fullG a x‖)); linarith
            calc _ = (torusSpatialWeight H.L a x) ^ 2 * (T.t * ‖st.fullG a x‖ ^ 2) * (‖tileDiagU T st x‖ + Real.sqrt T.t) ^ 2 := by ring
              _ ≤ (torusSpatialWeight H.L a x) ^ 2 * (‖tilePhysH T st a x‖ ^ 2 / P.c_A ^ 2) * (2 * (‖tileDiagU T st x‖ ^ 2 + T.t)) :=
                  mul_le_mul (mul_le_mul_of_nonneg_left hG_le (sq_nonneg _)) h2sq (sq_nonneg _) (by positivity)
              _ = _ := by ring
        rw [Finset.mul_sum]; refine (Finset.sum_le_sum hpt).trans ?_
        rw [Finset.sum_add_distrib, ← Finset.mul_sum]
        have hdiag : ∑ x ∈ R, (if x = a then 8 * (C_pre ^ 2 + 1) * A_pass ^ 2 * T.t else 0) ≤ 8 * (C_pre ^ 2 + 1) * A_pass ^ 2 * T.t ^ (Freedman.deltaPar / 2 - 6 * Freedman.betaPar) := by
          have h1 : ∑ x ∈ R, (if x = a then 8 * (C_pre ^ 2 + 1) * A_pass ^ 2 * T.t else 0) ≤ 8 * (C_pre ^ 2 + 1) * A_pass ^ 2 * T.t := by
            rw [Finset.sum_ite_eq']; split_ifs <;> [exact le_rfl; positivity]
          have ht_le : T.t ≤ T.t ^ (Freedman.deltaPar / 2 - 6 * Freedman.betaPar) := by
            conv_lhs => rw [← Real.rpow_one T.t]
            exact Real.rpow_le_rpow_of_exponent_ge ht0 ht1 (by unfold Freedman.deltaPar Freedman.betaPar; norm_num)
          exact h1.trans (mul_le_mul_of_nonneg_left ht_le (by positivity))
        have h1 := mul_le_mul_of_nonneg_left hremS (show 0 ≤ 2 / P.c_A ^ 2 by positivity)
        exact (add_le_add h1 hdiag).trans_eq (by ring)
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq R (fun x => torusSpatialWeight H.L a x * ‖st.fullG a x‖ * (‖tileDiagU T st x‖ + Real.sqrt T.t)) (fun x => ‖st.fullG x b‖)
      have hb_l2 : T.t * ∑ x ∈ R, ‖st.fullG x b‖ ^ 2 ≤ 8 * A_pass / (3 * P.c_r) := by
        have hs : ∑ x ∈ R, ‖st.fullG x b‖ ^ 2 = ∑ x ∈ R, ‖st.fullG b x‖ ^ 2 := Finset.sum_congr rfl fun x _ => by rw [hGsym_pt x b]
        rw [hs]; exact (mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right fun _ _ _ => sq_nonneg _) ht0.le).trans hpl2_b
      have hcs_bd : T.t * ∑ x ∈ R, torusSpatialWeight H.L a x * ‖st.fullG a x‖ * (‖tileDiagU T st x‖ + Real.sqrt T.t) * ‖st.fullG x b‖ ≤
          Real.sqrt (2 * (4 * (4 * C_pre + C_pre ^ 4 + C_col ^ 2) + P.C_A ^ 2 * (C_pre ^ 2 + 1)) / P.c_A ^ 2 + 8 * (C_pre ^ 2 + 1) * A_pass ^ 2) *
            Real.sqrt (8 * A_pass / (3 * P.c_r)) * T.t ^ (Freedman.deltaPar / 4 - 3 * Freedman.betaPar) := by
        refine le_of_sq_le_sq ?_ (by positivity)
        rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity), ← Real.rpow_natCast (T.t ^ _) 2, ← Real.rpow_mul ht0.le]
        have hexp : (Freedman.deltaPar / 4 - 3 * Freedman.betaPar) * (2 : ℕ) = Freedman.deltaPar / 2 - 6 * Freedman.betaPar := by push_cast; ring
        rw [hexp]
        have hl : ∑ x ∈ R, (torusSpatialWeight H.L a x * ‖st.fullG a x‖ * (‖tileDiagU T st x‖ + Real.sqrt T.t)) ^ 2 =
            ∑ x ∈ R, (torusSpatialWeight H.L a x) ^ 2 * ‖st.fullG a x‖ ^ 2 * (‖tileDiagU T st x‖ + Real.sqrt T.t) ^ 2 :=
          Finset.sum_congr rfl fun _ _ => by ring
        rw [hl] at hcs
        calc _ ≤ (T.t * ∑ x ∈ R, (torusSpatialWeight H.L a x) ^ 2 * ‖st.fullG a x‖ ^ 2 * (‖tileDiagU T st x‖ + Real.sqrt T.t) ^ 2) * (T.t * ∑ x ∈ R, ‖st.fullG x b‖ ^ 2) :=
              (mul_le_mul_of_nonneg_left hcs (sq_nonneg T.t)).trans_eq (by ring)
          _ ≤ _ := (mul_le_mul hwG_sum hb_l2 (by positivity) (by positivity)).trans_eq (by ring)
      have hpow : T.t ^ (-(7 * Freedman.betaPar)) * T.t ^ (Freedman.deltaPar / 4 - 3 * Freedman.betaPar) ≤ T.t ^ Freedman.aStarPar := by
        rw [← Real.rpow_add ht0]; exact Real.rpow_le_rpow_of_exponent_ge ht0 ht1 (by unfold Freedman.betaPar Freedman.deltaPar Freedman.aStarPar Freedman.sPar; norm_num)
      calc torusSpatialWeight H.L a b * ‖∑ x ∈ R, -(tileSiteA T st x * Eγ x * st.fullG a x * st.fullG x b)‖
          ≤ ∑ x ∈ R, torusSpatialWeight H.L a b * ‖tileSiteA T st x * Eγ x * st.fullG a x * st.fullG x b‖ := by
            rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => by rw [norm_neg])) (torusSpatialWeight_pos H.L a b).le
        _ ≤ (2 * T.C_tile * T.t ^ (-(7 * Freedman.betaPar)) * P.C_A * C_γ1) *
            (T.t * ∑ x ∈ R, torusSpatialWeight H.L a x * ‖st.fullG a x‖ * (‖tileDiagU T st x‖ + Real.sqrt T.t) * ‖st.fullG x b‖) := by
            rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_le_sum fun x hx => ?_
            have hx_rem : x ∈ st.remSlots := List.mem_toFinset.mp (Finset.mem_inter.mp hx).1
            have hxA := (Finset.mem_inter.mp hx).2
            have hxK0 : x ∈ T.K_0 := T.hslots_sub_K0 (List.mem_toFinset.mpr ((runTilePrefix_structural_invariants T st0 initSign A_pass k ω).1 x hx_rem))
            have hm := (tile_single_slot_gamma_and_c_moments hpre hsm.ht_small hsm.ht_U hsm.ht_aux hsm.ht_sec hsm.hlam_r hx_rem hxA).2.2.1
            have hw1 : P.w ≤ 1 := by linarith [P.hw_lt_quarter]
            have hE : ‖Eγ x‖ ≤ C_γ1 * T.t * (‖tileDiagU T st x‖ + Real.sqrt T.t) :=
              hm.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by nlinarith) hg1_nn) (by positivity))
            rw [norm_mul, norm_mul, norm_mul]
            have hsub := (torusSpatialWeight_submul H.L a x b).trans (mul_le_mul_of_nonneg_left (torusSpatialWeight_K0_le hpre hxK0 hb) (torusSpatialWeight_pos H.L a x).le)
            calc _ ≤ (torusSpatialWeight H.L a x * (2 * T.C_tile * T.t ^ (-(7 * Freedman.betaPar)))) *
                  (P.C_A * (C_γ1 * T.t * (‖tileDiagU T st x‖ + Real.sqrt T.t)) * ‖st.fullG a x‖ * ‖st.fullG x b‖) :=
                  mul_le_mul hsub (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul (hpre.hA_bounds x hxA).2 hE (norm_nonneg _) hCA.le) (norm_nonneg _)) (norm_nonneg _)) (by positivity) (mul_nonneg (torusSpatialWeight_pos H.L a x).le (by positivity))
              _ = _ := by ring
        _ ≤ (2 * T.C_tile * T.t ^ (-(7 * Freedman.betaPar)) * P.C_A * C_γ1) *
            (Real.sqrt (2 * (4 * (4 * C_pre + C_pre ^ 4 + C_col ^ 2) + P.C_A ^ 2 * (C_pre ^ 2 + 1)) / P.c_A ^ 2 + 8 * (C_pre ^ 2 + 1) * A_pass ^ 2) *
              Real.sqrt (8 * A_pass / (3 * P.c_r)) * T.t ^ (Freedman.deltaPar / 4 - 3 * Freedman.betaPar)) :=
            mul_le_mul_of_nonneg_left hcs_bd (by positivity)
        _ = 2 * T.C_tile * P.C_A * C_γ1 * Real.sqrt (2 * (4 * (4 * C_pre + C_pre ^ 4 + C_col ^ 2) + P.C_A ^ 2 * (C_pre ^ 2 + 1)) / P.c_A ^ 2 + 8 * (C_pre ^ 2 + 1) * A_pass ^ 2) *
            Real.sqrt (8 * A_pass / (3 * P.c_r)) * (T.t ^ (-(7 * Freedman.betaPar)) * T.t ^ (Freedman.deltaPar / 4 - 3 * Freedman.betaPar)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hpow (by positivity)
    intro hact; rcases hact with hiA | hjA
    · exact hside i j hi hj hiA
    · have hswap : ∑ x ∈ R, -(tileSiteA T st x * Eγ x * st.fullG i x * st.fullG x j) =
          ∑ x ∈ R, -(tileSiteA T st x * Eγ x * st.fullG j x * st.fullG x i) :=
        Finset.sum_congr rfl fun x _ => by rw [hGsym_pt i x, hGsym_pt x j]; ring
      rw [torusSpatialWeight_symm H.L i j, hswap]; exact hside j i hj hi hjA
  exact ⟨hid_unw, hid_wtd⟩

/-- Factored remainder drift bound (weighted by `w_{ij}`) for `step_passive_far_mean_sum_le`. -/
private lemma step_passive_far_mean_rem_le {A_pass C_pre : ℝ} {B_cap : ℕ} {T : TileConfig P H s l}
    (st0 : GlobalStageState H.L) (initSign : Torus3D H.L → Bool)
    {k : ℕ} (hk : k < T.numSlots) (hB : T.B_cap ≤ B_cap)
    {i j : Torus3D H.L} (hi : i ∈ T.K_0) (hj : j ∈ T.K_0) (ω : TileOmega P H T)
    (hstop : (runTilePrefix T st0 initSign A_pass k ω).stopped = false)
    (hpre : TilePrestateCond P H T A_pass C_pre (runTilePrefix T st0 initSign A_pass k ω))
    (hsm : TileStepSmallParams P H T C_pre) :
    let st := runTilePrefix T st0 initSign A_pass k ω
    let hlen := (runTilePrefix_remSlots_invariants T st0 initSign A_pass k ω).1 hstop hk.le
    let Srest := stepRestCoords T st0 initSign A_pass k hk ω
    let wt := fun u : (c : {c // c ∈ Srest}) → TileVal H.L T.numSlots T.U_phys (H.m - s) c.1 => ∏ c, (tileP T).margin c.1 (u c)
    let Δu := fun ω' => (runTilePrefix T st0 initSign A_pass (k + 1) ω').recPassUnwFar i j - (runTilePrefix T st0 initSign A_pass k ω').recPassUnwFar i j
    let g0 : Fin (T.numSlots - k) → Bool → ((c : {c // c ∈ Srest}) → TileVal H.L T.numSlots T.U_phys (H.m - s) c.1) → ℂ := fun idx ξ u =>
      -((Real.sqrt T.t : ℂ) * st.sqrtA (st.remSlots[idx.val]'(by rw [hlen]; exact idx.isLt)) * st.sqrtA (st.remSlots[idx.val]'(by rw [hlen]; exact idx.isLt)) *
        stepIdealC T st (st.remSlots[idx.val]'(by rw [hlen]; exact idx.isLt)) ξ (stepOverride T st0 initSign A_pass k hk ω idx ξ u) 0 0) *
      st.fullG i (st.remSlots[idx.val]'(by rw [hlen]; exact idx.isLt)) * st.fullG (st.remSlots[idx.val]'(by rw [hlen]; exact idx.isLt)) j
    let C_gm := slotGammaMaxConst P.C_r P.c_A
    let C_d := 2 + C_pre + P.C_r
    let C₀ := max ((C_d + 2 * ((C_pre + P.C_r) / P.c_A) * C_d ^ 2) / P.c_A) C_gm
    let C₁c := 4 * (C_pre + 1 + 2 * P.C_r) / P.c_A
    let K := 4 * (C₁c + C₁c ^ 2 + 2 * C₀ + 4 * C₀ ^ 2)
    let M5 : ℝ := (5 * ((B_cap + 1 : ℕ) : ℝ)) ^ 3
    torusSpatialWeight H.L i j *
      (∑ idx : Fin (T.numSlots - k), (2⁻¹ : ℝ) * ∑ ξ : Bool, ∑ u, wt u *
        ‖Δu (stepOverride T st0 initSign A_pass k hk ω idx ξ u) - g0 idx ξ u‖) ≤
      (432000 * P.C_A * C_gm * A_pass ^ 2 + 2 * T.C_tile * P.C_A * K * M5 ^ 8 * (8 * A_pass / (3 * P.c_r))) * T.t ^ Freedman.aStarPar := by
  intro st hlen Srest wt Δu g0 C_gm C_d C₀ C₁c K M5
  have ht0 := T.t_pos; have ht1 := T.t_le_one; have hcr := P.hcr_pos; have hcA := P.hcA_pos
  have hCr : 0 < P.C_r := lt_of_lt_of_le hcr P.hcr_le; have hCA : 0 < P.C_A := lt_of_lt_of_le hcA P.hcA_le
  have hC0 : 0 < C_pre := lt_of_lt_of_le zero_lt_one hpre.hC_ge1; have hA0 : 0 < A_pass := lt_of_lt_of_le zero_lt_one hpre.hA_ge1; have hCt0 : 0 < T.C_tile := lt_of_lt_of_le zero_lt_one T.hC_tile_ge1
  have hnd : st.remSlots.Nodup := (runTilePrefix_remSlots_invariants T st0 initSign A_pass k ω).2
  have hwt_nn : ∀ u, 0 ≤ wt u := fun u => Finset.prod_nonneg fun c _ => (tileP T).margin_nonneg c.1 (u c)
  have hwij_nn : 0 ≤ torusSpatialWeight H.L i j := (torusSpatialWeight_pos H.L i j).le
  set m_ball : ℝ := (((2 * ((T.B_cap + 1) * T.R0) + 1) ^ 3 : ℕ) : ℝ)
  have hgm_nn : 0 ≤ C_gm := le_trans (by norm_num) (le_max_left _ _)
  have hC0_nn : 0 ≤ C₀ := le_trans (by positivity) (le_max_left _ _)
  have hB_cast : ((T.B_cap + 1 : ℕ) : ℝ) ≤ ((B_cap + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ hB
  have hm_B : m_ball ≤ M5 * T.t ^ (-(3 * Freedman.uPar)) :=
    (m_ball_rpow_le T).trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (by push_cast at hB_cast ⊢; linarith) 3) (Real.rpow_nonneg ht0.le _))
  have hcb : ((cascadeDispBall T).card : ℝ) ≤ m_ball := by dsimp only [m_ball]; exact_mod_cast card_cascadeDispBall_le T
  have hGsym_pt : ∀ a b, st.fullG a b = st.fullG b a := fun a b => by simpa [Matrix.transpose_apply] using congrFun (congrFun hpre.hGsym b) a
  have hpl2_i := tilePrestate_passive_l2_le hpre hi
  have hpl2_j := tilePrestate_passive_l2_le hpre hj
  -- Remainder bound (weighted by `w_{ij}`, hence covers BOTH unweighted and weighted!)
  have hrem_wtd : torusSpatialWeight H.L i j *
        (∑ idx : Fin (T.numSlots - k), (2⁻¹ : ℝ) * ∑ ξ : Bool, ∑ u, wt u *
          ‖Δu (stepOverride T st0 initSign A_pass k hk ω idx ξ u) - g0 idx ξ u‖) ≤
      (432000 * P.C_A * C_gm * A_pass ^ 2 + 2 * T.C_tile * P.C_A * K * M5 ^ 8 * (8 * A_pass / (3 * P.c_r))) * T.t ^ Freedman.aStarPar := by
    -- Split `‖Δu - g0‖` into (A) `stepIsFar = false` (late flip within `Ralarm/10` of `i` or `j`) and (B) `stepIsFar = true` (`stepFillG - g0`)!
    have hpt : ∀ idx ξ u, let x := st.remSlots[idx.val]'(by rw [hlen]; exact idx.isLt); let ω' := stepOverride T st0 initSign A_pass k hk ω idx ξ u
        torusSpatialWeight H.L i j * ‖Δu ω' - g0 idx ξ u‖ ≤
          (if ((st.curSt.site x).kind = .coupled ∧ T.isLate = true ∧ 1 ≤ s ∧ omegaNextFlip T ω' x = true) ∧
              (ResetGeom.torusLinfDist H.L i x ≤ T.Ralarm ∨ ResetGeom.torusLinfDist H.L j x ≤ T.Ralarm) then
            4 * P.C_A * C_gm * A_pass ^ 2 else 0) +
          (torusSpatialWeight H.L i j * (Real.sqrt T.t * P.C_A) * ∑ δ ∈ cascadeDispBall T, ∑ δ' ∈ cascadeDispBall T,
            ‖stepDispC T st x ξ ω' δ δ' - stepIdealC T st x ξ ω' δ δ'‖ *
            (if x + δ ∈ st.curSt.activeSet ∧ x + δ' ∈ st.curSt.activeSet then ‖st.fullG i (x + δ)‖ * ‖st.fullG (x + δ') j‖ else 0)) := fun idx ξ u => by
      intro x ω'
      have hdec := stepTileExec_step_decomp st0 initSign hk ω hstop hpre hsm idx ξ u
      have hpref := (runTilePrefix_stepOverride_eq T st0 initSign A_pass hk ω idx ξ u).1
      have hΔeq : Δu ω' = if stepIsFar T st x ω' i j then stepFillG T st x ξ ω' i j else 0 := by
        dsimp only [Δu]; rw [hpref, hdec.2.2.2.2.2.2.2.2.1 i j]
      rw [hΔeq]
      have hx_rem : x ∈ st.remSlots := List.getElem_mem _
      have hx_K0 : x ∈ T.K_0 := T.hslots_sub_K0 (List.mem_toFinset.mpr ((runTilePrefix_structural_invariants T st0 initSign A_pass k ω).1 x hx_rem))
      by_cases hf : stepIsFar T st x ω' i j = true
      · rw [ite_eq_left hf]
        have hnn1 : 0 ≤ if ((st.curSt.site x).kind = .coupled ∧ T.isLate = true ∧ 1 ≤ s ∧ omegaNextFlip T ω' x = true) ∧
            (ResetGeom.torusLinfDist H.L i x ≤ T.Ralarm ∨ ResetGeom.torusLinfDist H.L j x ≤ T.Ralarm) then 4 * P.C_A * C_gm * A_pass ^ 2 else 0 := by
          split_ifs <;> positivity
        rw [mul_assoc (torusSpatialWeight H.L i j)]
        refine le_add_of_nonneg_of_le hnn1 (mul_le_mul_of_nonneg_left ?_ (torusSpatialWeight_pos H.L i j).le)
        have hdiff : stepFillG T st x ξ ω' i j - g0 idx ξ u = -∑ δ ∈ cascadeDispBall T, ∑ δ' ∈ cascadeDispBall T,
            ((Real.sqrt T.t : ℂ) * st.sqrtA (x + δ) * st.sqrtA (x + δ') * (stepDispC T st x ξ ω' δ δ' - stepIdealC T st x ξ ω' δ δ')) *
              st.fullG i (x + δ) * st.fullG (x + δ') j := by
          have hg0_s : g0 idx ξ u = -∑ δ ∈ cascadeDispBall T, ∑ δ' ∈ cascadeDispBall T,
              ((Real.sqrt T.t : ℂ) * st.sqrtA (x + δ) * st.sqrtA (x + δ') * stepIdealC T st x ξ ω' δ δ') * st.fullG i (x + δ) * st.fullG (x + δ') j := by
            dsimp only [g0, x, ω']; rw [Finset.sum_eq_single (0 : Torus3D H.L)]
            · rw [Finset.sum_eq_single (0 : Torus3D H.L)]
              · simp
              · intro δ' _ hne; simp [stepIdealC, hne]
              · intro h0; exact absurd (zero_mem_cascadeDispBall T) h0
            · intro δ _ hne; exact Finset.sum_eq_zero fun δ' _ => by simp [stepIdealC, hne]
            · intro h0; exact absurd (zero_mem_cascadeDispBall T) h0
          unfold stepFillG; rw [hg0_s, sub_neg_eq_add, neg_add_eq_sub, ← neg_sub, ← Finset.sum_sub_distrib]; congr 1
          exact Finset.sum_congr rfl fun δ _ => by rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun δ' _ => by ring
        rw [hdiff, norm_neg, Finset.mul_sum]
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun δ _ => ?_)
        rw [Finset.mul_sum]; refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun δ' _ => ?_)
        by_cases hact2 : x + δ ∈ st.curSt.activeSet ∧ x + δ' ∈ st.curSt.activeSet
        · rw [ite_eq_left hact2]
          have hA : ‖st.sqrtA (x + δ)‖ * ‖st.sqrtA (x + δ')‖ ≤ P.C_A := by
            refine le_of_sq_le_sq ?_ hCA.le
            rw [mul_pow, show ‖st.sqrtA (x + δ)‖ ^ 2 = ‖tileSiteA T st (x + δ)‖ by rw [← hpre.hsqA _ hact2.1, norm_mul, sq],
              show ‖st.sqrtA (x + δ')‖ ^ 2 = ‖tileSiteA T st (x + δ')‖ by rw [← hpre.hsqA _ hact2.2, norm_mul, sq], sq]
            exact mul_le_mul (hpre.hA_bounds _ hact2.1).2 (hpre.hA_bounds _ hact2.2).2 (norm_nonneg _) hCA.le
          rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_of_nonneg (Real.sqrt_nonneg _)]
          calc Real.sqrt T.t * ‖st.sqrtA (x + δ)‖ * ‖st.sqrtA (x + δ')‖ * ‖stepDispC T st x ξ ω' δ δ' - stepIdealC T st x ξ ω' δ δ'‖ *
                ‖st.fullG i (x + δ)‖ * ‖st.fullG (x + δ') j‖
              = Real.sqrt T.t * (‖st.sqrtA (x + δ)‖ * ‖st.sqrtA (x + δ')‖) * (‖stepDispC T st x ξ ω' δ δ' - stepIdealC T st x ξ ω' δ δ'‖ * (‖st.fullG i (x + δ)‖ * ‖st.fullG (x + δ') j‖)) := by ring
            _ ≤ Real.sqrt T.t * P.C_A * (‖stepDispC T st x ξ ω' δ δ' - stepIdealC T st x ξ ω' δ δ'‖ * (‖st.fullG i (x + δ)‖ * ‖st.fullG (x + δ') j‖)) :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hA (Real.sqrt_nonneg _)) (by positivity)
        · -- Outside activeSet, BOTH `stepDispC` and `stepIdealC` vanish!
          have h0 : stepDispC T st x ξ ω' δ δ' = 0 ∧ stepIdealC T st x ξ ω' δ δ' = 0 := by
            by_cases h00 : δ = 0 ∧ δ' = 0
            · rcases h00 with ⟨rfl, rfl⟩; simp only [add_zero] at hact2
              have ht : (st.curSt.site x).kind = .terminal := by by_contra h; exact hact2 ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩
              exact ⟨by simp [stepDispC, ht], by simp [stepIdealC, ht]⟩
            · refine ⟨?_, by unfold stepIdealC; simp [h00]⟩
              by_cases h1 : (st.curSt.site x).kind = .terminal
              · simp [stepDispC, h1]
              · by_cases h2 : (st.curSt.site x).kind = .auxiliary ∨ T.allAux = true
                · simp [stepDispC, h1, h2, h00]
                · by_cases h3 : T.isLate = true ∧ 1 ≤ s ∧ omegaNextFlip T ω' x = true
                  · dsimp only [stepDispC]; rw [ite_eq_right h1, ite_eq_right h2, ite_eq_left h3]
                    split_ifs with hab hmem1 hmem2
                    · rfl
                    · exfalso
                      have hx_act : x ∈ st.curSt.activeSet := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩
                      have hbase := bfsCascade_invariants T.B_cap T.R0 (by have := T.hB_ge; omega) (st.curSt.activeSet \ st.curSt.pendingSet) st.savedSign (omegaFinalSign T st.savedSign ω') x
                      have hsub : ∀ z ∈ (bfsCascade T.B_cap T.R0 (st.curSt.activeSet \ st.curSt.pendingSet) st.savedSign (omegaFinalSign T st.savedSign ω') x).queried, z ∈ st.curSt.activeSet :=
                        fun z hz => (hbase.1 z hz).elim (fun h => h ▸ hx_act) (fun h => (Finset.mem_sdiff.mp h).1)
                      exact hact2 ⟨hsub _ hmem1, hsub _ hmem2⟩
                    · rfl
                    · rfl
                  · simp [stepDispC, h1, h2, h3, h00]
          rw [h0.1, h0.2, sub_self, mul_zero, zero_mul, zero_mul, norm_zero]; positivity
      · rw [ite_eq_right hf, zero_sub, norm_neg]
        have hf_cond : (st.curSt.site x).kind ≠ .terminal ∧ ¬((st.curSt.site x).kind = .auxiliary ∨ T.allAux = true) ∧
            (T.isLate = true ∧ 1 ≤ s ∧ omegaNextFlip T ω' x = true) ∧
            (ResetGeom.torusLinfDist H.L i x ≤ T.Ralarm ∨ ResetGeom.torusLinfDist H.L j x ≤ T.Ralarm) := by
          unfold stepIsFar at hf; by_cases h1 : (st.curSt.site x).kind = .terminal ∨ (st.curSt.site x).kind = .auxiliary ∨ T.allAux = true
          · simp [h1] at hf
          · rw [ite_eq_right h1] at hf; push Not at h1
            by_cases h2 : T.isLate = true ∧ 1 ≤ s ∧ omegaNextFlip T ω' x = true
            · rw [ite_eq_left h2, decide_eq_true_eq] at hf
              refine ⟨h1.1, fun h => h.elim h1.2.1 h1.2.2, h2, ?_⟩
              by_cases hdi : T.Ralarm < 10 * ResetGeom.torusLinfDist H.L i x
              · right; have hdj : ¬(T.Ralarm < 10 * ResetGeom.torusLinfDist H.L j x) := fun h => hf ⟨hdi, h⟩; omega
              · left; omega
            · rw [ite_eq_right h2] at hf; exact absurd rfl hf
        have hx_act : x ∈ st.curSt.activeSet := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf_cond.1⟩
        have hx_coup : (st.curSt.site x).kind = .coupled := by
          cases hk' : (st.curSt.site x).kind with | coupled => rfl | auxiliary => exact absurd (Or.inl hk') hf_cond.2.1 | terminal => exact absurd hk' hf_cond.1
        rw [ite_eq_left ⟨⟨hx_coup, hf_cond.2.2.1⟩, hf_cond.2.2.2⟩]
        refine le_add_of_le_of_nonneg ?_ (mul_nonneg (mul_nonneg (torusSpatialWeight_pos H.L i j).le (by positivity)) (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity))
        have hne : (Real.sqrt T.t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr ht0).ne'
        have hg0_eq : g0 idx ξ u = -(tileSiteA T st x * slotGamma T st x ξ (omegaNextFlip T ω' x) * st.fullG i x * st.fullG x j) := by
          have hsq : st.sqrtA x * st.sqrtA x = tileSiteA T st x := hpre.hsqA x hx_act
          have hnt : (st.curSt.site x).kind ≠ .terminal := hf_cond.1
          dsimp only [g0, x, ω'] at hsq hnt ⊢; unfold stepIdealC; rw [ite_eq_right hnt, ite_eq_left ⟨rfl, rfl⟩]
          rw [mul_assoc (Real.sqrt T.t : ℂ) _, mul_assoc (Real.sqrt T.t : ℂ), hsq]; field_simp [hne]
        rw [hg0_eq, norm_neg, norm_mul, norm_mul, norm_mul]
        have hslot := tile_single_slot_gamma_and_c_moments hpre hsm.ht_small hsm.ht_U hsm.ht_aux hsm.ht_sec hsm.hlam_r hx_rem hx_act
        have hγ : ‖slotGamma T st x ξ (omegaNextFlip T ω' x)‖ ≤ C_gm :=
          (hslot.2.2.2.2.2.2.2.2.2.2.2.1 ξ (omegaNextFlip T ω' x)).trans (by simpa using mul_le_mul_of_nonneg_left (lam_le_one H) hgm_nn)
        have hw := torusSpatialWeight_submul H.L i x j
        have hG1 := hpre.hG_pass_wtd i hi x hx_K0 (Or.inr hx_act)
        have hG2 := hpre.hG_pass_wtd x hx_K0 j hj (Or.inl hx_act)
        calc torusSpatialWeight H.L i j * (‖tileSiteA T st x‖ * ‖slotGamma T st x ξ (omegaNextFlip T ω' x)‖ * ‖st.fullG i x‖ * ‖st.fullG x j‖)
            ≤ (torusSpatialWeight H.L i x * torusSpatialWeight H.L x j) * (‖tileSiteA T st x‖ * ‖slotGamma T st x ξ (omegaNextFlip T ω' x)‖ * ‖st.fullG i x‖ * ‖st.fullG x j‖) :=
              mul_le_mul_of_nonneg_right hw (by positivity)
          _ = (‖tileSiteA T st x‖ * ‖slotGamma T st x ξ (omegaNextFlip T ω' x)‖) * (torusSpatialWeight H.L i x * ‖st.fullG i x‖) * (torusSpatialWeight H.L x j * ‖st.fullG x j‖) := by ring
          _ ≤ (P.C_A * C_gm) * (2 * A_pass) * (2 * A_pass) :=
              mul_le_mul (mul_le_mul (mul_le_mul (hpre.hA_bounds x hx_act).2 hγ (norm_nonneg _) hCA.le) hG1 (mul_nonneg (torusSpatialWeight_pos H.L i x).le (norm_nonneg _)) (by positivity)) hG2 (mul_nonneg (torusSpatialWeight_pos H.L x j).le (norm_nonneg _)) (by positivity)
          _ = 4 * P.C_A * C_gm * A_pass ^ 2 := by ring
    -- Bound part (A): close late flips (`≤ 432000 * P.C_A * C_gm * A_pass ^ 2 * T.t ^ aStarPar`)
    have hA_sum : ∑ idx : Fin (T.numSlots - k), (2⁻¹ : ℝ) * ∑ ξ : Bool, ∑ u, wt u *
          (let x := st.remSlots[idx.val]'(by rw [hlen]; exact idx.isLt); let ω' := stepOverride T st0 initSign A_pass k hk ω idx ξ u
           if ((st.curSt.site x).kind = .coupled ∧ T.isLate = true ∧ 1 ≤ s ∧ omegaNextFlip T ω' x = true) ∧
              (ResetGeom.torusLinfDist H.L i x ≤ T.Ralarm ∨ ResetGeom.torusLinfDist H.L j x ≤ T.Ralarm) then
             4 * P.C_A * C_gm * A_pass ^ 2 else 0) ≤
        432000 * P.C_A * C_gm * A_pass ^ 2 * T.t ^ Freedman.aStarPar := by
      have hslot : ∀ idx : Fin (T.numSlots - k), let x := st.remSlots[idx.val]'(by rw [hlen]; exact idx.isLt)
          (2⁻¹ : ℝ) * ∑ ξ : Bool, ∑ u, wt u *
            (if ((st.curSt.site x).kind = .coupled ∧ T.isLate = true ∧ 1 ≤ s ∧ omegaNextFlip T (stepOverride T st0 initSign A_pass k hk ω idx ξ u) x = true) ∧
                (ResetGeom.torusLinfDist H.L i x ≤ T.Ralarm ∨ ResetGeom.torusLinfDist H.L j x ≤ T.Ralarm) then 4 * P.C_A * C_gm * A_pass ^ 2 else 0) ≤
          if ResetGeom.torusLinfDist H.L i x ≤ T.Ralarm ∨ ResetGeom.torusLinfDist H.L j x ≤ T.Ralarm then
            (2 * T.t ^ (1 - 2 * Freedman.aPar)) * (4 * P.C_A * C_gm * A_pass ^ 2) else 0 := fun idx => by
        intro x; have hx_rem : x ∈ st.remSlots := List.getElem_mem _
        by_cases hdist : ResetGeom.torusLinfDist H.L i x ≤ T.Ralarm ∨ ResetGeom.torusLinfDist H.L j x ≤ T.Ralarm
        · rw [ite_eq_left hdist]
          have hper : ∀ ξ : Bool, ∑ u, wt u * (if ((st.curSt.site x).kind = .coupled ∧ T.isLate = true ∧ 1 ≤ s ∧ omegaNextFlip T (stepOverride T st0 initSign A_pass k hk ω idx ξ u) x = true) ∧
                (ResetGeom.torusLinfDist H.L i x ≤ T.Ralarm ∨ ResetGeom.torusLinfDist H.L j x ≤ T.Ralarm) then 4 * P.C_A * C_gm * A_pass ^ 2 else 0) ≤
              (2 * T.t ^ (1 - 2 * Freedman.aPar)) * (4 * P.C_A * C_gm * A_pass ^ 2) := fun ξ => by
            by_cases hcond : (st.curSt.site x).kind = .coupled ∧ T.isLate = true ∧ 1 ≤ s
            · have hE1 := (tile_cascade_bad_event_probs T st0 initSign A_pass hk ω hstop hcond.2.1 hcond.2.2 hx_rem hcond.1 idx ξ).1
              have heq : ∑ u, wt u * (if ((st.curSt.site x).kind = .coupled ∧ T.isLate = true ∧ 1 ≤ s ∧ omegaNextFlip T (stepOverride T st0 initSign A_pass k hk ω idx ξ u) x = true) ∧
                    (ResetGeom.torusLinfDist H.L i x ≤ T.Ralarm ∨ ResetGeom.torusLinfDist H.L j x ≤ T.Ralarm) then 4 * P.C_A * C_gm * A_pass ^ 2 else 0) ≤
                  (∑ u ∈ Finset.univ.filter (fun u => omegaNextFlip T (stepOverride T st0 initSign A_pass k hk ω idx ξ u) x = true), wt u) * (4 * P.C_A * C_gm * A_pass ^ 2) := by
                rw [Finset.sum_mul, Finset.sum_filter]; refine Finset.sum_le_sum fun u _ => ?_
                by_cases hnf : omegaNextFlip T (stepOverride T st0 initSign A_pass k hk ω idx ξ u) x = true
                · simp [hcond, hdist, hnf]
                · simp [hcond, hdist, hnf]
              exact heq.trans (mul_le_mul_of_nonneg_right hE1 (by positivity))
            · have h0 : ∀ u, ¬(((st.curSt.site x).kind = .coupled ∧ T.isLate = true ∧ 1 ≤ s ∧ omegaNextFlip T (stepOverride T st0 initSign A_pass k hk ω idx ξ u) x = true) ∧
                  (ResetGeom.torusLinfDist H.L i x ≤ T.Ralarm ∨ ResetGeom.torusLinfDist H.L j x ≤ T.Ralarm)) := fun u h =>
                hcond ⟨h.1.1, h.1.2.1, h.1.2.2.1⟩
              simp [h0]; positivity
          have hs := Finset.sum_le_sum fun ξ (_ : ξ ∈ Finset.univ) => hper ξ
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_bool, nsmul_eq_mul, Nat.cast_ofNat] at hs
          have := mul_le_mul_of_nonneg_left hs (by norm_num : (0 : ℝ) ≤ 2⁻¹); linarith
        · rw [ite_eq_right hdist]; simp [hdist]
      refine (Finset.sum_le_sum fun idx _ => hslot idx).trans ?_
      rw [sum_remSlots_idx_eq st.remSlots hnd hlen (fun x => if ResetGeom.torusLinfDist H.L i x ≤ T.Ralarm ∨ ResetGeom.torusLinfDist H.L j x ≤ T.Ralarm then
        (2 * T.t ^ (1 - 2 * Freedman.aPar)) * (4 * P.C_A * C_gm * A_pass ^ 2) else 0)]
      refine (Finset.sum_le_univ_sum_of_nonneg fun _ => by split_ifs <;> positivity).trans ?_
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      have hcard : ((Finset.univ.filter fun x : Torus3D H.L => ResetGeom.torusLinfDist H.L i x ≤ T.Ralarm ∨ ResetGeom.torusLinfDist H.L j x ≤ T.Ralarm).card : ℝ) ≤
          54000 * T.t ^ (-(3 * Freedman.chiPar)) := by
        have hsub : Finset.univ.filter (fun x : Torus3D H.L => ResetGeom.torusLinfDist H.L i x ≤ T.Ralarm ∨ ResetGeom.torusLinfDist H.L j x ≤ T.Ralarm) ⊆
            (Finset.univ.filter fun x : Torus3D H.L => ResetGeom.torusLinfDist H.L i x ≤ T.Ralarm) ∪
            (Finset.univ.filter fun x : Torus3D H.L => ResetGeom.torusLinfDist H.L j x ≤ T.Ralarm) := fun x hx => by
          rcases (Finset.mem_filter.mp hx).2 with h1 | h2
          · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩)
          · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩)
        have hnat : ((Finset.univ.filter fun x : Torus3D H.L => ResetGeom.torusLinfDist H.L i x ≤ T.Ralarm ∨ ResetGeom.torusLinfDist H.L j x ≤ T.Ralarm).card : ℝ) ≤
            2 * ((2 * T.Ralarm + 1 : ℕ) : ℝ) ^ 3 := by
          have hc := (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add (card_torusLinfBall_le H.L i T.Ralarm) (card_torusLinfBall_le H.L j T.Ralarm)))
          have hc2 : (2 * T.Ralarm + 1) ^ 3 + (2 * T.Ralarm + 1) ^ 3 = 2 * (2 * T.Ralarm + 1) ^ 3 := by ring
          exact_mod_cast hc.trans_eq hc2
        have hchi1 : (1 : ℝ) ≤ T.t ^ (-Freedman.chiPar) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos ht0 ht1 (by unfold Freedman.chiPar; norm_num)
        have hRa_le : (T.Ralarm : ℝ) ≤ 11 * T.t ^ (-Freedman.chiPar) := by
          have := Nat.ceil_lt_add_one (by positivity : 0 ≤ 10 * T.t ^ (-Freedman.chiPar)); unfold TileConfig.Ralarm; linarith
        have h2R : ((2 * T.Ralarm + 1 : ℕ) : ℝ) ≤ 30 * T.t ^ (-Freedman.chiPar) := by push_cast; linarith
        have h3 := pow_le_pow_left₀ (Nat.cast_nonneg _) h2R 3
        rw [mul_pow, ← Real.rpow_natCast (T.t ^ _) 3, ← Real.rpow_mul ht0.le] at h3
        calc _ ≤ 2 * (30 ^ 3 * T.t ^ ((-Freedman.chiPar) * (3 : ℕ))) := hnat.trans (mul_le_mul_of_nonneg_left h3 (by norm_num))
          _ = 54000 * T.t ^ (-(3 * Freedman.chiPar)) := by rw [show (-Freedman.chiPar) * ((3 : ℕ) : ℝ) = -(3 * Freedman.chiPar) by push_cast; ring]; ring
      have hpow : T.t ^ (-(3 * Freedman.chiPar)) * T.t ^ (1 - 2 * Freedman.aPar) ≤ T.t ^ Freedman.aStarPar := by
        rw [← Real.rpow_add ht0]; exact Real.rpow_le_rpow_of_exponent_ge ht0 ht1 (by unfold Freedman.chiPar Freedman.aPar Freedman.aStarPar Freedman.sPar; norm_num)
      calc _ ≤ (54000 * T.t ^ (-(3 * Freedman.chiPar))) * ((2 * T.t ^ (1 - 2 * Freedman.aPar)) * (4 * P.C_A * C_gm * A_pass ^ 2)) :=
            mul_le_mul_of_nonneg_right hcard (by positivity)
        _ = 432000 * P.C_A * C_gm * A_pass ^ 2 * (T.t ^ (-(3 * Freedman.chiPar)) * T.t ^ (1 - 2 * Freedman.aPar)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hpow (by positivity)
    -- Bound part (B): cascade error (`≤ 2 * T.C_tile * P.C_A * K * M5 ^ 8 * (8 * A_pass / (3 * P.c_r)) * T.t ^ aStarPar`)
    have hB_sum : ∑ idx : Fin (T.numSlots - k), (2⁻¹ : ℝ) * ∑ ξ : Bool, ∑ u, wt u *
          (let x := st.remSlots[idx.val]'(by rw [hlen]; exact idx.isLt); let ω' := stepOverride T st0 initSign A_pass k hk ω idx ξ u
           torusSpatialWeight H.L i j * (Real.sqrt T.t * P.C_A) * ∑ δ ∈ cascadeDispBall T, ∑ δ' ∈ cascadeDispBall T,
             ‖stepDispC T st x ξ ω' δ δ' - stepIdealC T st x ξ ω' δ δ'‖ *
             (if x + δ ∈ st.curSt.activeSet ∧ x + δ' ∈ st.curSt.activeSet then ‖st.fullG i (x + δ)‖ * ‖st.fullG (x + δ') j‖ else 0)) ≤
        2 * T.C_tile * P.C_A * K * M5 ^ 8 * (8 * A_pass / (3 * P.c_r)) * T.t ^ Freedman.aStarPar := by
      have hslot : ∀ idx : Fin (T.numSlots - k), let x := st.remSlots[idx.val]'(by rw [hlen]; exact idx.isLt)
          (2⁻¹ : ℝ) * ∑ ξ : Bool, ∑ u, wt u * (torusSpatialWeight H.L i j * (Real.sqrt T.t * P.C_A) * ∑ δ ∈ cascadeDispBall T, ∑ δ' ∈ cascadeDispBall T,
            ‖stepDispC T st x ξ (stepOverride T st0 initSign A_pass k hk ω idx ξ u) δ δ' - stepIdealC T st x ξ (stepOverride T st0 initSign A_pass k hk ω idx ξ u) δ δ'‖ *
            (if x + δ ∈ st.curSt.activeSet ∧ x + δ' ∈ st.curSt.activeSet then ‖st.fullG i (x + δ)‖ * ‖st.fullG (x + δ') j‖ else 0)) ≤
          torusSpatialWeight H.L i j * (Real.sqrt T.t * P.C_A) * (K * m_ball ^ 6 * T.t ^ (1 - 4 * Freedman.aPar)) *
            ∑ δ ∈ cascadeDispBall T, ∑ δ' ∈ cascadeDispBall T,
              (if x + δ ∈ st.curSt.activeSet ∧ x + δ' ∈ st.curSt.activeSet then ‖st.fullG i (x + δ)‖ * ‖st.fullG (x + δ') j‖ else 0) := fun idx => by
        intro x; have hx_rem : x ∈ st.remSlots := List.getElem_mem _
        by_cases hx_act : x ∈ st.curSt.activeSet
        · have hper : ∀ ξ : Bool, ∑ u, wt u * (torusSpatialWeight H.L i j * (Real.sqrt T.t * P.C_A) * ∑ δ ∈ cascadeDispBall T, ∑ δ' ∈ cascadeDispBall T,
              ‖stepDispC T st x ξ (stepOverride T st0 initSign A_pass k hk ω idx ξ u) δ δ' - stepIdealC T st x ξ (stepOverride T st0 initSign A_pass k hk ω idx ξ u) δ δ'‖ *
              (if x + δ ∈ st.curSt.activeSet ∧ x + δ' ∈ st.curSt.activeSet then ‖st.fullG i (x + δ)‖ * ‖st.fullG (x + δ') j‖ else 0)) ≤
            torusSpatialWeight H.L i j * (Real.sqrt T.t * P.C_A) * (K * m_ball ^ 6 * T.t ^ (1 - 4 * Freedman.aPar)) *
              ∑ δ ∈ cascadeDispBall T, ∑ δ' ∈ cascadeDispBall T,
                (if x + δ ∈ st.curSt.activeSet ∧ x + δ' ∈ st.curSt.activeSet then ‖st.fullG i (x + δ)‖ * ‖st.fullG (x + δ') j‖ else 0) := fun ξ => by
            have hcm := tile_cascade_error_moments st0 initSign hk ω hstop hpre hsm.ht_small hsm.ht_U hsm.ht_aux hsm.ht_sec hsm.hlam_r hsm.hneum_casc hsm.hneum_ord hx_rem hx_act idx ξ
            have hreord : ∑ u, wt u * (torusSpatialWeight H.L i j * (Real.sqrt T.t * P.C_A) * ∑ δ ∈ cascadeDispBall T, ∑ δ' ∈ cascadeDispBall T,
                  ‖stepDispC T st x ξ (stepOverride T st0 initSign A_pass k hk ω idx ξ u) δ δ' - stepIdealC T st x ξ (stepOverride T st0 initSign A_pass k hk ω idx ξ u) δ δ'‖ *
                  (if x + δ ∈ st.curSt.activeSet ∧ x + δ' ∈ st.curSt.activeSet then ‖st.fullG i (x + δ)‖ * ‖st.fullG (x + δ') j‖ else 0)) =
                torusSpatialWeight H.L i j * (Real.sqrt T.t * P.C_A) * ∑ δ ∈ cascadeDispBall T, ∑ δ' ∈ cascadeDispBall T,
                  (∑ u, wt u * ‖stepDispC T st x ξ (stepOverride T st0 initSign A_pass k hk ω idx ξ u) δ δ' - stepIdealC T st x ξ (stepOverride T st0 initSign A_pass k hk ω idx ξ u) δ δ'‖) *
                  (if x + δ ∈ st.curSt.activeSet ∧ x + δ' ∈ st.curSt.activeSet then ‖st.fullG i (x + δ)‖ * ‖st.fullG (x + δ') j‖ else 0) := by
              simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun δ _ => ?_
              rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun δ' _ => ?_
              simp_rw [Finset.sum_mul, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
            rw [hreord]; calc _ ≤ torusSpatialWeight H.L i j * (Real.sqrt T.t * P.C_A) * ∑ δ ∈ cascadeDispBall T, ∑ δ' ∈ cascadeDispBall T,
                  (K * m_ball ^ 6 * T.t ^ (1 - 4 * Freedman.aPar)) *
                    (if x + δ ∈ st.curSt.activeSet ∧ x + δ' ∈ st.curSt.activeSet then ‖st.fullG i (x + δ)‖ * ‖st.fullG (x + δ') j‖ else 0) :=
                  mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun δ _ => Finset.sum_le_sum fun δ' _ =>
                    mul_le_mul_of_nonneg_right (hcm δ δ' δ δ').1 (by split_ifs <;> positivity)) (by positivity)
              _ = _ := by simp_rw [← Finset.mul_sum]; ring
          have hs := Finset.sum_le_sum fun ξ (_ : ξ ∈ Finset.univ) => hper ξ
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_bool, nsmul_eq_mul, Nat.cast_ofNat] at hs
          have := mul_le_mul_of_nonneg_left hs (by norm_num : (0 : ℝ) ≤ 2⁻¹); linarith
        · have ht : (st.curSt.site x).kind = .terminal := by by_contra h; exact hx_act (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
          simp_rw [show ∀ ξ u δ δ', stepDispC T st x ξ (stepOverride T st0 initSign A_pass k hk ω idx ξ u) δ δ' - stepIdealC T st x ξ (stepOverride T st0 initSign A_pass k hk ω idx ξ u) δ δ' = 0 from fun _ _ _ _ => by simp [stepDispC, stepIdealC, ht]]
          simp only [norm_zero, zero_mul, Finset.sum_const_zero, mul_zero]
          exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity)
      refine (Finset.sum_le_sum fun idx _ => hslot idx).trans ?_
      rw [sum_remSlots_idx_eq st.remSlots hnd hlen (fun x => torusSpatialWeight H.L i j * (Real.sqrt T.t * P.C_A) * (K * m_ball ^ 6 * T.t ^ (1 - 4 * Freedman.aPar)) *
        ∑ δ ∈ cascadeDispBall T, ∑ δ' ∈ cascadeDispBall T, (if x + δ ∈ st.curSt.activeSet ∧ x + δ' ∈ st.curSt.activeSet then ‖st.fullG i (x + δ)‖ * ‖st.fullG (x + δ') j‖ else 0))]
      refine (Finset.sum_le_univ_sum_of_nonneg fun _ => mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity)).trans ?_
      rw [← Finset.mul_sum, Finset.sum_comm]
      have hpair : ∀ δ δ', ∑ x : Torus3D H.L, (if x + δ ∈ st.curSt.activeSet ∧ x + δ' ∈ st.curSt.activeSet then ‖st.fullG i (x + δ)‖ * ‖st.fullG (x + δ') j‖ else 0) ≤
          (8 * A_pass / (3 * P.c_r)) / T.t := fun δ δ' => by
        have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Torus3D H.L))
          (fun x => if x + δ ∈ st.curSt.activeSet then ‖st.fullG i (x + δ)‖ else 0)
          (fun x => if x + δ' ∈ st.curSt.activeSet then ‖st.fullG (x + δ') j‖ else 0)
        have h1 : ∑ x : Torus3D H.L, (if x + δ ∈ st.curSt.activeSet then ‖st.fullG i (x + δ)‖ else 0) * (if x + δ' ∈ st.curSt.activeSet then ‖st.fullG (x + δ') j‖ else 0) =
            ∑ x : Torus3D H.L, (if x + δ ∈ st.curSt.activeSet ∧ x + δ' ∈ st.curSt.activeSet then ‖st.fullG i (x + δ)‖ * ‖st.fullG (x + δ') j‖ else 0) :=
          Finset.sum_congr rfl fun x _ => by by_cases h1 : x + δ ∈ st.curSt.activeSet <;> by_cases h2 : x + δ' ∈ st.curSt.activeSet <;> simp [h1, h2]
        have ha : ∑ x : Torus3D H.L, (if x + δ ∈ st.curSt.activeSet then ‖st.fullG i (x + δ)‖ else 0) ^ 2 ≤ (8 * A_pass / (3 * P.c_r)) / T.t := by
          rw [sum_torus_add_right δ (fun y => (if y ∈ st.curSt.activeSet then ‖st.fullG i y‖ else 0) ^ 2)]
          have heq : ∑ y : Torus3D H.L, (if y ∈ st.curSt.activeSet then ‖st.fullG i y‖ else 0) ^ 2 = ∑ y ∈ st.curSt.activeSet, ‖st.fullG i y‖ ^ 2 := by
            simp_rw [ite_pow, zero_pow two_ne_zero]
            rw [← Finset.sum_filter, show Finset.univ.filter (fun y => y ∈ st.curSt.activeSet) = st.curSt.activeSet by ext; simp]
          rw [heq, le_div_iff₀' ht0]; exact hpl2_i
        have hb : ∑ x : Torus3D H.L, (if x + δ' ∈ st.curSt.activeSet then ‖st.fullG (x + δ') j‖ else 0) ^ 2 ≤ (8 * A_pass / (3 * P.c_r)) / T.t := by
          rw [sum_torus_add_right δ' (fun y => (if y ∈ st.curSt.activeSet then ‖st.fullG y j‖ else 0) ^ 2)]
          have heq : ∑ y : Torus3D H.L, (if y ∈ st.curSt.activeSet then ‖st.fullG y j‖ else 0) ^ 2 = ∑ y ∈ st.curSt.activeSet, ‖st.fullG j y‖ ^ 2 := by
            simp_rw [ite_pow, zero_pow two_ne_zero]
            rw [← Finset.sum_filter, show Finset.univ.filter (fun y => y ∈ st.curSt.activeSet) = st.curSt.activeSet by ext; simp]
            exact Finset.sum_congr rfl fun y _ => by rw [hGsym_pt y j]
          rw [heq, le_div_iff₀' ht0]; exact hpl2_j
        rw [h1] at hcs; refine le_of_sq_le_sq ?_ (by positivity)
        rw [sq ((8 * A_pass / (3 * P.c_r)) / T.t)]; exact hcs.trans (mul_le_mul ha hb (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity))
      have hinner : ∑ δ ∈ cascadeDispBall T, ∑ x : Torus3D H.L, ∑ δ' ∈ cascadeDispBall T,
            (if x + δ ∈ st.curSt.activeSet ∧ x + δ' ∈ st.curSt.activeSet then ‖st.fullG i (x + δ)‖ * ‖st.fullG (x + δ') j‖ else 0) ≤
          m_ball ^ 2 * ((8 * A_pass / (3 * P.c_r)) / T.t) := by
        calc _ = ∑ δ ∈ cascadeDispBall T, ∑ δ' ∈ cascadeDispBall T, ∑ x : Torus3D H.L,
              (if x + δ ∈ st.curSt.activeSet ∧ x + δ' ∈ st.curSt.activeSet then ‖st.fullG i (x + δ)‖ * ‖st.fullG (x + δ') j‖ else 0) :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ ≤ ∑ _δ ∈ cascadeDispBall T, ∑ _δ' ∈ cascadeDispBall T, ((8 * A_pass / (3 * P.c_r)) / T.t) :=
              Finset.sum_le_sum fun δ _ => Finset.sum_le_sum fun δ' _ => hpair δ δ'
          _ = ((cascadeDispBall T).card : ℝ) * (((cascadeDispBall T).card : ℝ) * ((8 * A_pass / (3 * P.c_r)) / T.t)) := by simp [Finset.sum_const, nsmul_eq_mul]
          _ ≤ m_ball * (m_ball * ((8 * A_pass / (3 * P.c_r)) / T.t)) := mul_le_mul hcb (mul_le_mul hcb le_rfl (by positivity) (by positivity)) (by positivity) (by positivity)
          _ = _ := by ring
      have hm8 : m_ball ^ 8 ≤ M5 ^ 8 * T.t ^ (-(24 * Freedman.uPar)) := by
        have h := pow_le_pow_left₀ (by positivity) hm_B 8
        rw [mul_pow, ← Real.rpow_natCast (T.t ^ (-(3 * Freedman.uPar))) 8, ← Real.rpow_mul ht0.le] at h; convert h using 3; push_cast; ring
      have hpow : T.t ^ (-(7 * Freedman.betaPar)) * T.t ^ (-(24 * Freedman.uPar)) * (Real.sqrt T.t * T.t ^ (1 - 4 * Freedman.aPar) / T.t) ≤ T.t ^ Freedman.aStarPar := by
        rw [Real.sqrt_eq_rpow, div_eq_mul_inv, ← Real.rpow_neg_one, ← mul_assoc, ← mul_assoc, ← Real.rpow_add ht0, ← Real.rpow_add ht0, ← Real.rpow_add ht0, ← Real.rpow_add ht0]
        exact Real.rpow_le_rpow_of_exponent_ge ht0 ht1 (by unfold Freedman.betaPar Freedman.uPar Freedman.aPar Freedman.aStarPar Freedman.sPar; norm_num)
      calc _ ≤ (2 * T.C_tile * T.t ^ (-(7 * Freedman.betaPar))) * (Real.sqrt T.t * P.C_A) * (K * m_ball ^ 6 * T.t ^ (1 - 4 * Freedman.aPar)) * (m_ball ^ 2 * ((8 * A_pass / (3 * P.c_r)) / T.t)) :=
            mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (torusSpatialWeight_K0_le hpre hi hj) (by positivity)) (by positivity)) hinner (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity) (by positivity)
        _ = 2 * T.C_tile * P.C_A * K * m_ball ^ 8 * (8 * A_pass / (3 * P.c_r)) * (T.t ^ (-(7 * Freedman.betaPar)) * (Real.sqrt T.t * T.t ^ (1 - 4 * Freedman.aPar) / T.t)) := by ring
        _ ≤ 2 * T.C_tile * P.C_A * K * (M5 ^ 8 * T.t ^ (-(24 * Freedman.uPar))) * (8 * A_pass / (3 * P.c_r)) * (T.t ^ (-(7 * Freedman.betaPar)) * (Real.sqrt T.t * T.t ^ (1 - 4 * Freedman.aPar) / T.t)) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm8 (by positivity)) (by positivity)) (by positivity)
        _ = 2 * T.C_tile * P.C_A * K * M5 ^ 8 * (8 * A_pass / (3 * P.c_r)) * (T.t ^ (-(7 * Freedman.betaPar)) * T.t ^ (-(24 * Freedman.uPar)) * (Real.sqrt T.t * T.t ^ (1 - 4 * Freedman.aPar) / T.t)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hpow (by positivity)
    have hsum_all := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin (T.numSlots - k)))) fun idx _ =>
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum (s := (Finset.univ : Finset Bool)) fun ξ _ =>
        Finset.sum_le_sum (s := Finset.univ) fun u _ => mul_le_mul_of_nonneg_left (hpt idx ξ u) (hwt_nn u)) (by norm_num : (0 : ℝ) ≤ 2⁻¹)
    have hpull : torusSpatialWeight H.L i j * (∑ idx : Fin (T.numSlots - k), (2⁻¹ : ℝ) * ∑ ξ : Bool, ∑ u, wt u *
          ‖Δu (stepOverride T st0 initSign A_pass k hk ω idx ξ u) - g0 idx ξ u‖) =
        ∑ idx : Fin (T.numSlots - k), (2⁻¹ : ℝ) * ∑ ξ : Bool, ∑ u, wt u *
          (torusSpatialWeight H.L i j * ‖Δu (stepOverride T st0 initSign A_pass k hk ω idx ξ u) - g0 idx ξ u‖) := by
      simp_rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    have hadd2 : ∀ F G : Fin (T.numSlots - k) → Bool → ((c : {c // c ∈ Srest}) → TileVal H.L T.numSlots T.U_phys (H.m - s) c.1) → ℝ,
        ∑ idx, (2⁻¹ : ℝ) * ∑ ξ, ∑ u, wt u * (F idx ξ u + G idx ξ u) =
        (∑ idx, (2⁻¹ : ℝ) * ∑ ξ, ∑ u, wt u * F idx ξ u) + (∑ idx, (2⁻¹ : ℝ) * ∑ ξ, ∑ u, wt u * G idx ξ u) := fun F G => by
      simp_rw [mul_add, Finset.sum_add_distrib, mul_add, Finset.sum_add_distrib]
    rw [hpull]; rw [hadd2] at hsum_all
    exact hsum_all.trans ((add_le_add hA_sum hB_sum).trans_eq (by ring))
  exact hrem_wtd

/-- Conditional drift sum bound for BOTH `recPassUnwFar` and `recPassWtdFar`. -/
private lemma step_passive_far_mean_sum_le {A_pass C_pre : ℝ} {B_cap : ℕ} {T : TileConfig P H s l}
    (st0 : GlobalStageState H.L) (initSign : Torus3D H.L → Bool)
    {k : ℕ} (hk : k < T.numSlots) (hB : T.B_cap ≤ B_cap)
    {i j : Torus3D H.L} (hi : i ∈ T.K_0) (hj : j ∈ T.K_0) (ω : TileOmega P H T)
    (hstop : (runTilePrefix T st0 initSign A_pass k ω).stopped = false)
    (hpre : TilePrestateCond P H T A_pass C_pre (runTilePrefix T st0 initSign A_pass k ω))
    (hfar : ∀ a ∈ (runTilePrefix T st0 initSign A_pass k ω).curSt.activeSet,
      ∑ x ∈ (runTilePrefix T st0 initSign A_pass k ω).curSt.activeSet.filter
        (fun x => T.t ^ (-3 : ℝ) < (ResetGeom.torusLinfDist H.L a x : ℝ)),
        (torusSpatialWeight H.L a x) ^ 2 * ‖tilePhysH T (runTilePrefix T st0 initSign A_pass k ω) a x‖ ^ 2 ≤ P.C_A ^ 2 * T.t ^ 4)
    (hsm : TileStepSmallParams P H T C_pre) :
    let Δu := fun ω' => (runTilePrefix T st0 initSign A_pass (k + 1) ω').recPassUnwFar i j - (runTilePrefix T st0 initSign A_pass k ω').recPassUnwFar i j
    let Δw := fun ω' => (runTilePrefix T st0 initSign A_pass (k + 1) ω').recPassWtdFar i j - (runTilePrefix T st0 initSign A_pass k ω').recPassWtdFar i j
    ‖∑ idx : Fin (T.numSlots - k), (2⁻¹ : ℝ) • ∑ ξ : Bool,
      ∑ u : (c : {c // c ∈ stepRestCoords T st0 initSign A_pass k hk ω}) → TileVal H.L T.numSlots T.U_phys (H.m - s) c.1,
        (∏ c, (tileP T).margin c.1 (u c)) • Δu (stepOverride T st0 initSign A_pass k hk ω idx ξ u)‖ ≤
      constMeanP B_cap C_pre A_pass T.C_tile P.c_r P.C_r P.c_A P.C_A * T.t ^ Freedman.aStarPar ∧
    ‖∑ idx : Fin (T.numSlots - k), (2⁻¹ : ℝ) • ∑ ξ : Bool,
      ∑ u : (c : {c // c ∈ stepRestCoords T st0 initSign A_pass k hk ω}) → TileVal H.L T.numSlots T.U_phys (H.m - s) c.1,
        (∏ c, (tileP T).margin c.1 (u c)) • Δw (stepOverride T st0 initSign A_pass k hk ω idx ξ u)‖ ≤
      constMeanP B_cap C_pre A_pass T.C_tile P.c_r P.C_r P.c_A P.C_A * T.t ^ Freedman.aStarPar := by
  intro Δu Δw
  have ht0 := T.t_pos; have ht1 := T.t_le_one; have hcr := P.hcr_pos; have hcA := P.hcA_pos
  have hCr : 0 < P.C_r := lt_of_lt_of_le hcr P.hcr_le; have hCA : 0 < P.C_A := lt_of_lt_of_le hcA P.hcA_le
  have hC0 : 0 < C_pre := lt_of_lt_of_le zero_lt_one hpre.hC_ge1; have hA0 : 0 < A_pass := lt_of_lt_of_le zero_lt_one hpre.hA_ge1; have hCt0 : 0 < T.C_tile := lt_of_lt_of_le zero_lt_one T.hC_tile_ge1
  set st := runTilePrefix T st0 initSign A_pass k ω
  have hinv := runTilePrefix_remSlots_invariants T st0 initSign A_pass k ω
  have hlen : st.remSlots.length = T.numSlots - k := hinv.1 hstop hk.le
  have hnd : st.remSlots.Nodup := hinv.2
  have hrem_test : ∀ x ∈ st.remSlots, x ∈ T.Q_test := fun x hx => T.hslots_sub_test (List.mem_toFinset.mpr ((runTilePrefix_structural_invariants T st0 initSign A_pass k ω).1 x hx))
  set Srest := stepRestCoords T st0 initSign A_pass k hk ω
  set wt := fun u : (c : {c // c ∈ Srest}) → TileVal H.L T.numSlots T.U_phys (H.m - s) c.1 => ∏ c, (tileP T).margin c.1 (u c)
  have hwt_nn : ∀ u, 0 ≤ wt u := fun u => Finset.prod_nonneg fun c _ => (tileP T).margin_nonneg c.1 (u c)
  set R := st.remSlots.toFinset ∩ st.curSt.activeSet
  set C_col := physColConst C_pre P.c_r P.C_r P.c_A P.C_A
  set C_γ1 := slotGammaMeanConst C_pre P.C_r P.c_A
  set C_gm := slotGammaMaxConst P.C_r P.c_A
  set C_d := 2 + C_pre + P.C_r
  set C₀ := max ((C_d + 2 * ((C_pre + P.C_r) / P.c_A) * C_d ^ 2) / P.c_A) C_gm
  set C₁c := 4 * (C_pre + 1 + 2 * P.C_r) / P.c_A
  set K := 4 * (C₁c + C₁c ^ 2 + 2 * C₀ + 4 * C₀ ^ 2)
  set m_ball : ℝ := (((2 * ((T.B_cap + 1) * T.R0) + 1) ^ 3 : ℕ) : ℝ)
  set M5 : ℝ := (5 * ((B_cap + 1 : ℕ) : ℝ)) ^ 3
  have hgm_nn : 0 ≤ C_gm := le_trans (by norm_num) (le_max_left _ _)
  have hg1_nn : 0 ≤ C_γ1 := le_trans (by norm_num) (le_max_left _ _)
  have hC0_nn : 0 ≤ C₀ := le_trans (by positivity) (le_max_left _ _)
  have hB_cast : ((T.B_cap + 1 : ℕ) : ℝ) ≤ ((B_cap + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ hB
  have hm_B : m_ball ≤ M5 * T.t ^ (-(3 * Freedman.uPar)) :=
    (m_ball_rpow_le T).trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (by push_cast at hB_cast ⊢; linarith) 3) (Real.rpow_nonneg ht0.le _))
  have hcb : ((cascadeDispBall T).card : ℝ) ≤ m_ball := by dsimp only [m_ball]; exact_mod_cast card_cascadeDispBall_le T
  let g0 : Fin (T.numSlots - k) → Bool → ((c : {c // c ∈ Srest}) → TileVal H.L T.numSlots T.U_phys (H.m - s) c.1) → ℂ := fun idx ξ u =>
    -((Real.sqrt T.t : ℂ) * st.sqrtA (st.remSlots[idx.val]'(by rw [hlen]; exact idx.isLt)) * st.sqrtA (st.remSlots[idx.val]'(by rw [hlen]; exact idx.isLt)) *
      stepIdealC T st (st.remSlots[idx.val]'(by rw [hlen]; exact idx.isLt)) ξ (stepOverride T st0 initSign A_pass k hk ω idx ξ u) 0 0) *
    st.fullG i (st.remSlots[idx.val]'(by rw [hlen]; exact idx.isLt)) * st.fullG (st.remSlots[idx.val]'(by rw [hlen]; exact idx.isLt)) j
  let Eγ : Torus3D H.L → ℂ := fun x => (1 / 2 : ℝ) • ∑ ξ : Bool, ∑ f : Bool, Replay.flipStepWeight P.q s f • slotGamma T st x ξ f
  have hGsym_pt : ∀ a b, st.fullG a b = st.fullG b a := fun a b => by simpa [Matrix.transpose_apply] using congrFun (congrFun hpre.hGsym b) a
  have hpl2_i := tilePrestate_passive_l2_le hpre hi
  have hpl2_j := tilePrestate_passive_l2_le hpre hj
  have hg0_avg : ∑ idx : Fin (T.numSlots - k), (2⁻¹ : ℝ) • ∑ ξ : Bool, ∑ u, wt u • g0 idx ξ u =
      ∑ x ∈ R, -(tileSiteA T st x * Eγ x * st.fullG i x * st.fullG x j) := by
    have hslot : ∀ idx : Fin (T.numSlots - k), let x := st.remSlots[idx.val]'(by rw [hlen]; exact idx.isLt)
        (2⁻¹ : ℝ) • ∑ ξ : Bool, ∑ u, wt u • g0 idx ξ u = if x ∈ st.curSt.activeSet then -(tileSiteA T st x * Eγ x * st.fullG i x * st.fullG x j) else 0 := fun idx => by
      intro x; have hx_rem : x ∈ st.remSlots := List.getElem_mem _
      by_cases hx_act : x ∈ st.curSt.activeSet
      · rw [ite_eq_left hx_act]; have hx_nt : (st.curSt.site x).kind ≠ .terminal := (Finset.mem_filter.mp hx_act).2
        have hne : (Real.sqrt T.t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr ht0).ne'
        have hpt : ∀ ξ u, g0 idx ξ u = -(tileSiteA T st x * slotGamma T st x ξ (omegaNextFlip T (stepOverride T st0 initSign A_pass k hk ω idx ξ u) x) * st.fullG i x * st.fullG x j) := fun ξ u => by
          have hsq : st.sqrtA x * st.sqrtA x = tileSiteA T st x := hpre.hsqA x hx_act
          dsimp only [g0, x] at hsq hx_nt ⊢; unfold stepIdealC; rw [ite_eq_right hx_nt, ite_eq_left ⟨rfl, rfl⟩]
          rw [mul_assoc (Real.sqrt T.t : ℂ) _, mul_assoc (Real.sqrt T.t : ℂ), hsq]
          field_simp [hne]
        simp_rw [hpt]
        have havg := avg_over_aux_and_rest_of_nextFlip T st0 initSign A_pass hk ω hstop hx_rem hx_act idx
          (fun ξ f => -(tileSiteA T st x * slotGamma T st x ξ f * st.fullG i x * st.fullG x j))
        rw [havg]; dsimp only [Eγ]
        simp only [Complex.real_smul, one_div, Complex.ofReal_inv, Complex.ofReal_ofNat, Finset.mul_sum, Finset.sum_mul]
        rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun _ _ => ?_
        rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring
      · rw [ite_eq_right hx_act]; have ht : (st.curSt.site x).kind = .terminal := by by_contra h; exact hx_act (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
        dsimp only [g0, x] at ht ⊢; simp [stepIdealC, ht]
    simp_rw [hslot]
    rw [sum_remSlots_idx_eq st.remSlots hnd hlen (fun x => if x ∈ st.curSt.activeSet then -(tileSiteA T st x * Eγ x * st.fullG i x * st.fullG x j) else 0),
      ← Finset.sum_filter, show st.remSlots.toFinset.filter (fun x => x ∈ st.curSt.activeSet) = R by ext x; simp [R]]
  have hid_both := step_passive_far_mean_ideal_le (k := k) st0 initSign hi hj ω hpre hfar hsm
  have hid_unw := hid_both.1
  have hid_wtd := hid_both.2
  have hrem_wtd := step_passive_far_mean_rem_le st0 initSign hk hB hi hj ω hstop hpre hsm
  -- Close BOTH unweighted and weighted goals
  have hrem_unw : ‖∑ idx : Fin (T.numSlots - k), (2⁻¹ : ℝ) • ∑ ξ : Bool, ∑ u, wt u • (Δu (stepOverride T st0 initSign A_pass k hk ω idx ξ u) - g0 idx ξ u)‖ ≤
      (432000 * P.C_A * C_gm * A_pass ^ 2 + 2 * T.C_tile * P.C_A * K * M5 ^ 8 * (8 * A_pass / (3 * P.c_r))) * T.t ^ Freedman.aStarPar := by
    have h1 : ‖∑ idx : Fin (T.numSlots - k), (2⁻¹ : ℝ) • ∑ ξ : Bool, ∑ u, wt u • (Δu (stepOverride T st0 initSign A_pass k hk ω idx ξ u) - g0 idx ξ u)‖ ≤
        ∑ idx : Fin (T.numSlots - k), (2⁻¹ : ℝ) * ∑ ξ : Bool, ∑ u, wt u * ‖Δu (stepOverride T st0 initSign A_pass k hk ω idx ξ u) - g0 idx ξ u‖ :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun idx _ => by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2⁻¹)]
        exact mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun ξ _ =>
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun u _ => by rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hwt_nn u)]))) (by norm_num))
    have hnn : 0 ≤ ∑ idx : Fin (T.numSlots - k), (2⁻¹ : ℝ) * ∑ ξ : Bool, ∑ u, wt u *
        ‖Δu (stepOverride T st0 initSign A_pass k hk ω idx ξ u) - g0 idx ξ u‖ :=
      Finset.sum_nonneg fun _ _ => mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun u _ => mul_nonneg (hwt_nn u) (norm_nonneg _))
    exact h1.trans ((le_mul_of_one_le_left hnn (torusSpatialWeight_ge1 H.L i j)).trans hrem_wtd)
  have hsplit_gen : ∀ F G : Fin (T.numSlots - k) → Bool → ((c : {c // c ∈ Srest}) → TileVal H.L T.numSlots T.U_phys (H.m - s) c.1) → ℂ,
      ∑ idx : Fin (T.numSlots - k), (2⁻¹ : ℝ) • ∑ ξ : Bool, ∑ u, wt u • F idx ξ u =
      (∑ idx : Fin (T.numSlots - k), (2⁻¹ : ℝ) • ∑ ξ : Bool, ∑ u, wt u • G idx ξ u) +
      (∑ idx : Fin (T.numSlots - k), (2⁻¹ : ℝ) • ∑ ξ : Bool, ∑ u, wt u • (F idx ξ u - G idx ξ u)) := fun F G => by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun idx _ => ?_
    rw [← smul_add, ← Finset.sum_add_distrib]
    refine congrArg ((2⁻¹ : ℝ) • ·) (Finset.sum_congr rfl fun ξ _ => ?_)
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun u _ => by rw [← smul_add]; congr 1; abel
  have hsplit_u := hsplit_gen (fun idx ξ u => Δu (stepOverride T st0 initSign A_pass k hk ω idx ξ u)) g0
  refine ⟨?_, ?_⟩
  · rw [hsplit_u]; have htri := (norm_add_le _ _).trans (add_le_add (hg0_avg ▸ hid_unw) hrem_unw)
    unfold constMeanP; dsimp only
    linarith [show 0 ≤ 2 * T.C_tile * P.C_A * C_γ1 * Real.sqrt (2 * (4 * (4 * C_pre + C_pre ^ 4 + C_col ^ 2) + P.C_A ^ 2 * (C_pre ^ 2 + 1)) / P.c_A ^ 2 + 8 * (C_pre ^ 2 + 1) * A_pass ^ 2) * Real.sqrt (8 * A_pass / (3 * P.c_r)) * T.t ^ Freedman.aStarPar by positivity]
  · by_cases hact : i ∈ st.curSt.activeSet ∨ j ∈ st.curSt.activeSet
    · have hact' : i ∈ (runTilePrefix T st0 initSign A_pass k ω).curSt.activeSet ∨ j ∈ (runTilePrefix T st0 initSign A_pass k ω).curSt.activeSet := hact
      have hΔw_eq : ∀ idx ξ u, Δw (stepOverride T st0 initSign A_pass k hk ω idx ξ u) =
          (torusSpatialWeight H.L i j : ℂ) * Δu (stepOverride T st0 initSign A_pass k hk ω idx ξ u) := fun idx ξ u => by
        have hdec := stepTileExec_step_decomp st0 initSign hk ω hstop hpre hsm idx ξ u
        have hpref := (runTilePrefix_stepOverride_eq T st0 initSign A_pass hk ω idx ξ u).1
        dsimp only [Δw, Δu]; rw [hpref, hdec.2.2.2.2.2.2.2.2.1 i j, hdec.2.2.2.2.2.2.2.2.2 i j]
        simp only [hact', and_true]; split_ifs <;> simp
      simp_rw [hΔw_eq]
      have hpull : ∑ idx : Fin (T.numSlots - k), (2⁻¹ : ℝ) • ∑ ξ : Bool, ∑ u, wt u • ((torusSpatialWeight H.L i j : ℂ) * Δu (stepOverride T st0 initSign A_pass k hk ω idx ξ u)) =
          (torusSpatialWeight H.L i j : ℂ) * ∑ idx : Fin (T.numSlots - k), (2⁻¹ : ℝ) • ∑ ξ : Bool, ∑ u, wt u • Δu (stepOverride T st0 initSign A_pass k hk ω idx ξ u) := by
        simp only [Complex.real_smul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
      rw [hpull, norm_mul, Complex.norm_of_nonneg (torusSpatialWeight_pos H.L i j).le, hsplit_u]
      have hrem_norm : torusSpatialWeight H.L i j * ‖∑ idx : Fin (T.numSlots - k), (2⁻¹ : ℝ) • ∑ ξ : Bool, ∑ u, wt u • (Δu (stepOverride T st0 initSign A_pass k hk ω idx ξ u) - g0 idx ξ u)‖ ≤
          (432000 * P.C_A * C_gm * A_pass ^ 2 + 2 * T.C_tile * P.C_A * K * M5 ^ 8 * (8 * A_pass / (3 * P.c_r))) * T.t ^ Freedman.aStarPar := by
        have h1 : ‖∑ idx : Fin (T.numSlots - k), (2⁻¹ : ℝ) • ∑ ξ : Bool, ∑ u, wt u • (Δu (stepOverride T st0 initSign A_pass k hk ω idx ξ u) - g0 idx ξ u)‖ ≤
            ∑ idx : Fin (T.numSlots - k), (2⁻¹ : ℝ) * ∑ ξ : Bool, ∑ u, wt u * ‖Δu (stepOverride T st0 initSign A_pass k hk ω idx ξ u) - g0 idx ξ u‖ :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun idx _ => by
            rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2⁻¹)]
            exact mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun ξ _ =>
              (norm_sum_le _ _).trans (Finset.sum_le_sum fun u _ => by rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hwt_nn u)]))) (by norm_num))
        exact (mul_le_mul_of_nonneg_left h1 (torusSpatialWeight_pos H.L i j).le).trans hrem_wtd
      have hid_w := hid_wtd hact; rw [← hg0_avg] at hid_w
      have htri : torusSpatialWeight H.L i j * ‖(∑ idx, (2⁻¹ : ℝ) • ∑ ξ, ∑ u, wt u • g0 idx ξ u) +
            ∑ idx, (2⁻¹ : ℝ) • ∑ ξ, ∑ u, wt u • (Δu (stepOverride T st0 initSign A_pass k hk ω idx ξ u) - g0 idx ξ u)‖ ≤
          2 * T.C_tile * P.C_A * C_γ1 * Real.sqrt (2 * (4 * (4 * C_pre + C_pre ^ 4 + C_col ^ 2) + P.C_A ^ 2 * (C_pre ^ 2 + 1)) / P.c_A ^ 2 +
            8 * (C_pre ^ 2 + 1) * A_pass ^ 2) * Real.sqrt (8 * A_pass / (3 * P.c_r)) * T.t ^ Freedman.aStarPar +
          (432000 * P.C_A * C_gm * A_pass ^ 2 + 2 * T.C_tile * P.C_A * K * M5 ^ 8 * (8 * A_pass / (3 * P.c_r))) * T.t ^ Freedman.aStarPar := by
        calc _ ≤ torusSpatialWeight H.L i j * (‖∑ idx, (2⁻¹ : ℝ) • ∑ ξ, ∑ u, wt u • g0 idx ξ u‖ +
              ‖∑ idx, (2⁻¹ : ℝ) • ∑ ξ, ∑ u, wt u • (Δu (stepOverride T st0 initSign A_pass k hk ω idx ξ u) - g0 idx ξ u)‖) :=
              mul_le_mul_of_nonneg_left (norm_add_le _ _) (torusSpatialWeight_pos H.L i j).le
          _ = torusSpatialWeight H.L i j * ‖∑ idx, (2⁻¹ : ℝ) • ∑ ξ, ∑ u, wt u • g0 idx ξ u‖ +
              torusSpatialWeight H.L i j * ‖∑ idx, (2⁻¹ : ℝ) • ∑ ξ, ∑ u, wt u • (Δu (stepOverride T st0 initSign A_pass k hk ω idx ξ u) - g0 idx ξ u)‖ := by ring
          _ ≤ _ := add_le_add hid_w hrem_norm
      refine htri.trans ?_
      unfold constMeanP; dsimp only
      have hnn0 : 0 ≤ P.C_A * C_γ1 * (C_pre + 1) * (8 * A_pass / (3 * P.c_r)) * T.t ^ Freedman.aStarPar := by positivity
      exact (le_add_of_nonneg_left hnn0).trans_eq (by ring)
    · have hact' : ¬(i ∈ (runTilePrefix T st0 initSign A_pass k ω).curSt.activeSet ∨ j ∈ (runTilePrefix T st0 initSign A_pass k ω).curSt.activeSet) := hact
      have h0 : ∀ idx ξ u, Δw (stepOverride T st0 initSign A_pass k hk ω idx ξ u) = 0 := fun idx ξ u => by
        have hdec := stepTileExec_step_decomp st0 initSign hk ω hstop hpre hsm idx ξ u
        have hpref := (runTilePrefix_stepOverride_eq T st0 initSign A_pass hk ω idx ξ u).1
        dsimp only [Δw]; rw [hpref, hdec.2.2.2.2.2.2.2.2.2 i j]; simp [hact']
      simp_rw [h0, smul_zero, Finset.sum_const_zero, smul_zero, Finset.sum_const_zero, norm_zero]
      exact mul_nonneg (constP_pos B_cap hpre.hC_ge1 hpre.hA_ge1 T.hC_tile_ge1 hcr P.hcr_le hcA P.hcA_le).2.1.le (Real.rpow_nonneg ht0.le _)

/-- Factored ideal passive variance bounds (unweighted and weighted) for `step_passive_far_var_sum_le`. -/
private lemma step_passive_far_var_ideal_le {A_pass C_pre : ℝ} {T : TileConfig P H s l}
    (st0 : GlobalStageState H.L) (initSign : Torus3D H.L → Bool)
    {k : ℕ} {i j : Torus3D H.L} (hi : i ∈ T.K_0) (hj : j ∈ T.K_0) (ω : TileOmega P H T)
    (hpre : TilePrestateCond P H T A_pass C_pre (runTilePrefix T st0 initSign A_pass k ω))
    (hfar : ∀ a ∈ (runTilePrefix T st0 initSign A_pass k ω).curSt.activeSet,
      ∑ x ∈ (runTilePrefix T st0 initSign A_pass k ω).curSt.activeSet.filter
        (fun x => T.t ^ (-3 : ℝ) < (ResetGeom.torusLinfDist H.L a x : ℝ)),
        (torusSpatialWeight H.L a x) ^ 2 * ‖tilePhysH T (runTilePrefix T st0 initSign A_pass k ω) a x‖ ^ 2 ≤ P.C_A ^ 2 * T.t ^ 4)
    (hsm : TileStepSmallParams P H T C_pre) :
    let st := runTilePrefix T st0 initSign A_pass k ω
    let R := st.remSlots.toFinset ∩ st.curSt.activeSet
    let Eγ2 : Torus3D H.L → ℝ := fun x => (1 / 2 : ℝ) * ∑ ξ : Bool, ∑ f : Bool, Replay.flipStepWeight P.q s f * ‖slotGamma T st x ξ f‖ ^ 2
    (∑ x ∈ R, Eγ2 x * ‖tileSiteA T st x‖ ^ 2 * ‖st.fullG i x‖ ^ 2 * ‖st.fullG x j‖ ^ 2 ≤
      2 * P.C_A ^ 2 * (28 * (2 * A_pass) ^ 4 + (2 * A_pass) ^ 2 * (8 * A_pass / (3 * P.c_r))) * T.t ^ (Freedman.betaPar / 3)) ∧
    ((i ∈ st.curSt.activeSet ∨ j ∈ st.curSt.activeSet) →
      (torusSpatialWeight H.L i j) ^ 2 * (∑ x ∈ R, Eγ2 x * ‖tileSiteA T st x‖ ^ 2 * ‖st.fullG i x‖ ^ 2 * ‖st.fullG x j‖ ^ 2) ≤
        8 * T.C_tile ^ 2 * P.C_A ^ 2 * Real.sqrt ((16 * (C_pre + C_pre ^ 4) + P.C_A ^ 4) / P.c_A ^ 4 + 16 * A_pass ^ 4) *
          Real.sqrt (4 * A_pass ^ 2 * (8 * A_pass / (3 * P.c_r))) * T.t ^ (Freedman.betaPar / 3)) := by
  intro st R Eγ2
  have ht0 := T.t_pos; have ht1 := T.t_le_one; have hcr := P.hcr_pos; have hcA := P.hcA_pos
  have hCr : 0 < P.C_r := lt_of_lt_of_le hcr P.hcr_le; have hCA : 0 < P.C_A := lt_of_lt_of_le hcA P.hcA_le
  have hC0 : 0 < C_pre := lt_of_lt_of_le zero_lt_one hpre.hC_ge1; have hA0 : 0 < A_pass := lt_of_lt_of_le zero_lt_one hpre.hA_ge1; have hCt0 : 0 < T.C_tile := lt_of_lt_of_le zero_lt_one T.hC_tile_ge1
  have hGsym_pt : ∀ a b, st.fullG a b = st.fullG b a := fun a b => by simpa [Matrix.transpose_apply] using congrFun (congrFun hpre.hGsym b) a
  -- Ideal unweighted variance via `TrialConc.passive_ward_l2_and_fourth_split`
  have hid_unw : ∑ x ∈ R, Eγ2 x * ‖tileSiteA T st x‖ ^ 2 * ‖st.fullG i x‖ ^ 2 * ‖st.fullG x j‖ ^ 2 ≤
      2 * P.C_A ^ 2 * (28 * (2 * A_pass) ^ 4 + (2 * A_pass) ^ 2 * (8 * A_pass / (3 * P.c_r))) * T.t ^ (Freedman.betaPar / 3) := by
    have h4split : ∀ a ∈ T.K_0, T.t * ∑ x ∈ T.K_0 ∩ st.curSt.activeSet, ‖st.fullG a x‖ ^ 4 ≤
        (28 * (2 * A_pass) ^ 4 + (2 * A_pass) ^ 2 * (8 * A_pass / (3 * P.c_r))) * T.t ^ (Freedman.betaPar / 3) := fun a ha => by
      set Rrad : ℝ := T.t ^ (-(1 / 6 : ℝ))
      set Nn : ℕ := Nat.ceil (27 * T.t ^ (-(1 / 2 : ℝ)))
      have hR_ge1 : (1 : ℝ) ≤ Rrad := Real.one_le_rpow_of_pos_of_le_one_of_nonpos ht0 ht1 (by norm_num)
      have hnear : ((T.K_0 ∩ st.curSt.activeSet).filter (fun x => (ResetGeom.torusLinfDist H.L a x : ℝ) ≤ Rrad)).card ≤ Nn := by
        have hsub : (T.K_0 ∩ st.curSt.activeSet).filter (fun x => (ResetGeom.torusLinfDist H.L a x : ℝ) ≤ Rrad) ⊆
            Finset.univ.filter (fun x => ResetGeom.torusLinfDist H.L a x ≤ Nat.floor Rrad) := fun x hx =>
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.le_floor (Finset.mem_filter.mp hx).2⟩
        have hc := (Finset.card_le_card hsub).trans (card_torusLinfBall_le H.L a (Nat.floor Rrad))
        have hf : (Nat.floor Rrad : ℝ) ≤ Rrad := Nat.floor_le (by linarith)
        have h3 : ((2 * Nat.floor Rrad + 1 : ℕ) : ℝ) ^ 3 ≤ 27 * T.t ^ (-(1 / 2 : ℝ)) := by
          have h1 : ((2 * Nat.floor Rrad + 1 : ℕ) : ℝ) ≤ 3 * Rrad := by push_cast; linarith
          have h2 := pow_le_pow_left₀ (Nat.cast_nonneg _) h1 3
          have hR3 : Rrad ^ ((3 : ℕ) : ℝ) = T.t ^ (-(1 / 2 : ℝ)) := by
            dsimp only [Rrad]; rw [← Real.rpow_mul ht0.le]; congr 1; push_cast; norm_num
          rw [mul_pow, ← Real.rpow_natCast Rrad 3, hR3] at h2
          exact h2.trans_eq (by norm_num)
        have hcardR : (((T.K_0 ∩ st.curSt.activeSet).filter (fun x => (ResetGeom.torusLinfDist H.L a x : ℝ) ≤ Rrad)).card : ℝ) ≤ (Nn : ℝ) :=
          ((by exact_mod_cast hc : (((T.K_0 ∩ st.curSt.activeSet).filter (fun x => (ResetGeom.torusLinfDist H.L a x : ℝ) ≤ Rrad)).card : ℝ) ≤ ((2 * Nat.floor Rrad + 1 : ℕ) : ℝ) ^ 3).trans h3).trans (Nat.le_ceil _)
        exact_mod_cast hcardR
      have hpw := (TrialConc.passive_ward_l2_and_fourth_split st.fullG st.curSt.activeSet T.K_0
        (fun u v => (ResetGeom.torusLinfDist H.L u v : ℝ)) (fun x => st.portMass x * T.t * (st.curSt.site x).rExact.im) a
        (c_damp := (3 / 4 : ℝ) * P.c_r) (A_bd := A_pass) (t := T.t) (R := Rrad) (β := Freedman.betaPar) (N_near := Nn)
        (by positivity) ht0 (by linarith) (by unfold Freedman.betaPar; norm_num)
        (tilePrestate_passive_ward hpre a)
        (fun x hx => by
          have hp : (3 / 4 : ℝ) ≤ st.portMass x := le_trans P.hq_lo.le (hpre.hpm_act x hx).1
          have := mul_le_mul hp (hpre.hr_bounds x hx).1 hcr.le (by linarith)
          have := mul_le_mul_of_nonneg_right this ht0.le; linarith)
        (hpre.hG_pass_im a ha)
        (fun x hx => hpre.hG_pass_unw a ha x (Finset.mem_inter.mp hx).1)
        (fun x hx => hpre.hG_pass_wtd a ha x (Finset.mem_inter.mp hx).1 (Or.inr (Finset.mem_inter.mp hx).2)) hnear).2
      have hNn_le : (Nn : ℝ) ≤ 28 * T.t ^ (-(1 / 2 : ℝ)) := by
        have ht12 : (1 : ℝ) ≤ T.t ^ (-(1 / 2 : ℝ)) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos ht0 ht1 (by norm_num)
        have := Nat.ceil_lt_add_one (by positivity : 0 ≤ 27 * T.t ^ (-(1 / 2 : ℝ))); dsimp only [Nn]; linarith
      have ht_N : T.t * (Nn : ℝ) ≤ 28 * T.t ^ (Freedman.betaPar / 3) := by
        have hpow : T.t * T.t ^ (-(1 / 2 : ℝ)) ≤ T.t ^ (Freedman.betaPar / 3) := by
          conv_lhs => lhs; rw [← Real.rpow_one T.t]
          rw [← Real.rpow_add ht0]; exact Real.rpow_le_rpow_of_exponent_ge ht0 ht1 (by unfold Freedman.betaPar; norm_num)
        calc T.t * (Nn : ℝ) ≤ T.t * (28 * T.t ^ (-(1 / 2 : ℝ))) := mul_le_mul_of_nonneg_left hNn_le ht0.le
          _ = 28 * (T.t * T.t ^ (-(1 / 2 : ℝ))) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left hpow (by norm_num)
      have h1R : (1 + Rrad) ^ (-(2 * Freedman.betaPar)) ≤ T.t ^ (Freedman.betaPar / 3) := by
        have h1 : (1 + Rrad) ^ (-(2 * Freedman.betaPar)) ≤ Rrad ^ (-(2 * Freedman.betaPar)) := by
          rw [Real.rpow_neg (by positivity), Real.rpow_neg (by linarith)]
          exact inv_anti₀ (Real.rpow_pos_of_pos (by linarith) _) (Real.rpow_le_rpow (by linarith) (by linarith) (by unfold Freedman.betaPar; norm_num))
        refine h1.trans_eq ?_; dsimp only [Rrad]; rw [← Real.rpow_mul ht0.le]; congr 1; ring
      have h2A : 2 * A_pass / ((3 / 4 : ℝ) * P.c_r) = 8 * A_pass / (3 * P.c_r) := by field_simp [hcr.ne']; ring
      rw [h2A] at hpw
      have ht1a := mul_le_mul_of_nonneg_right ht_N (show 0 ≤ (2 * A_pass) ^ 4 by positivity)
      have ht2a := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1R (sq_nonneg (2 * A_pass))) (show 0 ≤ 8 * A_pass / (3 * P.c_r) by positivity)
      linarith
    have hR_sub : R ⊆ T.K_0 ∩ st.curSt.activeSet := fun x hx =>
      Finset.mem_inter.mpr ⟨T.hslots_sub_K0 (List.mem_toFinset.mpr ((runTilePrefix_structural_invariants T st0 initSign A_pass k ω).1 x (List.mem_toFinset.mp (Finset.mem_inter.mp hx).1))), (Finset.mem_inter.mp hx).2⟩
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq R (fun x => ‖st.fullG i x‖ ^ 2) (fun x => ‖st.fullG x j‖ ^ 2)
    have hprod_4 : T.t * ∑ x ∈ R, ‖st.fullG i x‖ ^ 2 * ‖st.fullG x j‖ ^ 2 ≤
        (28 * (2 * A_pass) ^ 4 + (2 * A_pass) ^ 2 * (8 * A_pass / (3 * P.c_r))) * T.t ^ (Freedman.betaPar / 3) := by
      have ha : T.t * ∑ x ∈ R, (‖st.fullG i x‖ ^ 2) ^ 2 ≤ (28 * (2 * A_pass) ^ 4 + (2 * A_pass) ^ 2 * (8 * A_pass / (3 * P.c_r))) * T.t ^ (Freedman.betaPar / 3) := by
        have heq : ∑ x ∈ R, (‖st.fullG i x‖ ^ 2) ^ 2 = ∑ x ∈ R, ‖st.fullG i x‖ ^ 4 := Finset.sum_congr rfl fun _ _ => by ring
        rw [heq]; exact (mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg hR_sub fun _ _ _ => by positivity) ht0.le).trans (h4split i hi)
      have hb : T.t * ∑ x ∈ R, (‖st.fullG x j‖ ^ 2) ^ 2 ≤ (28 * (2 * A_pass) ^ 4 + (2 * A_pass) ^ 2 * (8 * A_pass / (3 * P.c_r))) * T.t ^ (Freedman.betaPar / 3) := by
        have heq : ∑ x ∈ R, (‖st.fullG x j‖ ^ 2) ^ 2 = ∑ x ∈ R, ‖st.fullG j x‖ ^ 4 := Finset.sum_congr rfl fun x _ => by rw [hGsym_pt x j]; ring
        rw [heq]; exact (mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg hR_sub fun _ _ _ => by positivity) ht0.le).trans (h4split j hj)
      refine le_of_sq_le_sq ?_ (by positivity)
      rw [mul_pow, sq ((28 * (2 * A_pass) ^ 4 + (2 * A_pass) ^ 2 * (8 * A_pass / (3 * P.c_r))) * T.t ^ (Freedman.betaPar / 3))]
      exact (mul_le_mul_of_nonneg_left hcs (sq_nonneg T.t)).trans ((by ring_nf; rfl : T.t ^ 2 * ((∑ x ∈ R, (‖st.fullG i x‖ ^ 2) ^ 2) * ∑ x ∈ R, (‖st.fullG x j‖ ^ 2) ^ 2) ≤ _).trans (mul_le_mul ha hb (by positivity) (by positivity)))
    calc _ ≤ (2 * P.C_A ^ 2) * (T.t * ∑ x ∈ R, ‖st.fullG i x‖ ^ 2 * ‖st.fullG x j‖ ^ 2) := by
          rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_le_sum fun x hx => ?_
          have hE2 := (tile_single_slot_gamma_and_c_moments hpre hsm.ht_small hsm.ht_U hsm.ht_aux hsm.ht_sec hsm.hlam_r
            (List.mem_toFinset.mp (Finset.mem_inter.mp hx).1) (Finset.mem_inter.mp hx).2).2.2.2.2.2.1
          have hw1 : P.w ≤ 1 := by linarith [P.hw_lt_quarter]
          have hA2 := pow_le_pow_left₀ (norm_nonneg _) (hpre.hA_bounds x (Finset.mem_inter.mp hx).2).2 2
          have hE2' : Eγ2 x ≤ 2 * T.t := hE2.trans (by nlinarith)
          have h1 := mul_le_mul hE2' hA2 (sq_nonneg _) (by positivity)
          have h2 := mul_le_mul_of_nonneg_right h1 (mul_nonneg (sq_nonneg ‖st.fullG i x‖) (sq_nonneg ‖st.fullG x j‖)); linarith
      _ ≤ _ := (mul_le_mul_of_nonneg_left hprod_4 (by positivity)).trans_eq (by ring)
  -- Ideal weighted variance (when `i ∈ activeSet ∨ j ∈ activeSet`)
  have hid_wtd : (i ∈ st.curSt.activeSet ∨ j ∈ st.curSt.activeSet) →
      (torusSpatialWeight H.L i j) ^ 2 * (∑ x ∈ R, Eγ2 x * ‖tileSiteA T st x‖ ^ 2 * ‖st.fullG i x‖ ^ 2 * ‖st.fullG x j‖ ^ 2) ≤
        8 * T.C_tile ^ 2 * P.C_A ^ 2 * Real.sqrt ((16 * (C_pre + C_pre ^ 4) + P.C_A ^ 4) / P.c_A ^ 4 + 16 * A_pass ^ 4) *
          Real.sqrt (4 * A_pass ^ 2 * (8 * A_pass / (3 * P.c_r))) * T.t ^ (Freedman.betaPar / 3) := by
    have hside : ∀ a b : Torus3D H.L, a ∈ T.K_0 → b ∈ T.K_0 → a ∈ st.curSt.activeSet →
        (torusSpatialWeight H.L a b) ^ 2 * (∑ x ∈ R, Eγ2 x * ‖tileSiteA T st x‖ ^ 2 * ‖st.fullG a x‖ ^ 2 * ‖st.fullG x b‖ ^ 2) ≤
          8 * T.C_tile ^ 2 * P.C_A ^ 2 * Real.sqrt ((16 * (C_pre + C_pre ^ 4) + P.C_A ^ 4) / P.c_A ^ 4 + 16 * A_pass ^ 4) *
            Real.sqrt (4 * A_pass ^ 2 * (8 * A_pass / (3 * P.c_r))) * T.t ^ (Freedman.betaPar / 3) := fun a b ha hb haA => by
      have hwtd4 := (tilePrestate_wtd_h_moments hpre hfar haA).2.1
      have hpl2_b := tilePrestate_passive_l2_le hpre hb
      have hfac1 : T.t * ∑ x ∈ R, (torusSpatialWeight H.L a x) ^ 4 * ‖st.fullG a x‖ ^ 4 ≤
          ((16 * (C_pre + C_pre ^ 4) + P.C_A ^ 4) / P.c_A ^ 4 + 16 * A_pass ^ 4) * T.t ^ (Freedman.deltaPar - 12 * Freedman.betaPar) := by
        have hpt : ∀ x ∈ R, T.t * ((torusSpatialWeight H.L a x) ^ 4 * ‖st.fullG a x‖ ^ 4) ≤
            (1 / (T.t * P.c_A ^ 4)) * ((torusSpatialWeight H.L a x) ^ 4 * ‖tilePhysH T st a x‖ ^ 4) +
              (if x = a then 16 * A_pass ^ 4 * T.t else 0) := fun x hx => by
          have hxA := (Finset.mem_inter.mp hx).2
          by_cases hxa : x = a
          · subst hxa; rw [ite_eq_left rfl, torusSpatialWeight_self, one_pow, one_mul]
            have h4 := pow_le_pow_left₀ (norm_nonneg _) (hpre.hG_pass_unw x ha x ha) 4
            exact le_add_of_nonneg_of_le (by positivity) (by nlinarith [show (2 * A_pass) ^ 4 = 16 * A_pass ^ 4 by ring])
          · rw [ite_eq_right hxa, add_zero]
            have hne : a ≠ x := Ne.symm hxa
            have hnorm : ‖tilePhysH T st a x‖ ^ 2 = T.t * ‖tileSiteA T st a‖ * ‖tileSiteA T st x‖ * ‖st.fullG a x‖ ^ 2 := by
              simp only [tilePhysH, haA, hxA, and_self, ↓reduceIte, tilePhysW, TrialUpdates.physW, hne, false_and, sub_zero, norm_mul,
                Complex.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt ht0.le]
              rw [← show ‖st.sqrtA a‖ ^ 2 = ‖tileSiteA T st a‖ by rw [← hpre.hsqA a haA, norm_mul, sq],
                ← show ‖st.sqrtA x‖ ^ 2 = ‖tileSiteA T st x‖ by rw [← hpre.hsqA x hxA, norm_mul, sq]]; ring
            have hG4 : T.t * ‖st.fullG a x‖ ^ 4 ≤ ‖tilePhysH T st a x‖ ^ 4 / (T.t * P.c_A ^ 4) := by
              rw [le_div_iff₀ (by positivity)]
              have hA2 : P.c_A ^ 2 ≤ ‖tileSiteA T st a‖ * ‖tileSiteA T st x‖ := by rw [sq]; exact mul_le_mul (hpre.hA_bounds a haA).1 (hpre.hA_bounds x hxA).1 hcA.le (norm_nonneg _)
              have hA4 := pow_le_pow_left₀ (sq_nonneg _) hA2 2
              have h4 : ‖tilePhysH T st a x‖ ^ 4 = T.t ^ 2 * (‖tileSiteA T st a‖ * ‖tileSiteA T st x‖) ^ 2 * ‖st.fullG a x‖ ^ 4 := by
                rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, hnorm]; ring
              rw [h4]; have := mul_le_mul_of_nonneg_right hA4 (mul_nonneg (sq_nonneg T.t) (pow_nonneg (norm_nonneg (st.fullG a x)) 4))
              linarith [show (P.c_A ^ 2) ^ 2 = P.c_A ^ 4 by ring]
            calc _ = (torusSpatialWeight H.L a x) ^ 4 * (T.t * ‖st.fullG a x‖ ^ 4) := by ring
              _ ≤ (torusSpatialWeight H.L a x) ^ 4 * (‖tilePhysH T st a x‖ ^ 4 / (T.t * P.c_A ^ 4)) := mul_le_mul_of_nonneg_left hG4 (by positivity)
              _ = _ := by ring
        rw [Finset.mul_sum]; refine (Finset.sum_le_sum hpt).trans ?_
        rw [Finset.sum_add_distrib, ← Finset.mul_sum]
        have h1 : (1 / (T.t * P.c_A ^ 4)) * ∑ x ∈ R, (torusSpatialWeight H.L a x) ^ 4 * ‖tilePhysH T st a x‖ ^ 4 ≤
            ((16 * (C_pre + C_pre ^ 4) + P.C_A ^ 4) / P.c_A ^ 4) * T.t ^ (Freedman.deltaPar - 12 * Freedman.betaPar) := by
          have hsub := (Finset.sum_le_univ_sum_of_nonneg (s := R) fun _ => by positivity).trans hwtd4
          have hrat : T.t ^ (1 + Freedman.deltaPar - 12 * Freedman.betaPar) / T.t = T.t ^ (Freedman.deltaPar - 12 * Freedman.betaPar) := by
            rw [show 1 + Freedman.deltaPar - 12 * Freedman.betaPar = 1 + (Freedman.deltaPar - 12 * Freedman.betaPar) by ring,
              Real.rpow_add ht0, Real.rpow_one]; field_simp [ht0.ne']
          calc _ ≤ (1 / (T.t * P.c_A ^ 4)) * ((16 * (C_pre + C_pre ^ 4) + P.C_A ^ 4) * T.t ^ (1 + Freedman.deltaPar - 12 * Freedman.betaPar)) :=
                mul_le_mul_of_nonneg_left hsub (by positivity)
            _ = ((16 * (C_pre + C_pre ^ 4) + P.C_A ^ 4) / P.c_A ^ 4) * (T.t ^ (1 + Freedman.deltaPar - 12 * Freedman.betaPar) / T.t) := by ring
            _ = _ := by rw [hrat]
        have hdiag : ∑ x ∈ R, (if x = a then 16 * A_pass ^ 4 * T.t else 0) ≤ 16 * A_pass ^ 4 * T.t ^ (Freedman.deltaPar - 12 * Freedman.betaPar) := by
          have h1' : ∑ x ∈ R, (if x = a then 16 * A_pass ^ 4 * T.t else 0) ≤ 16 * A_pass ^ 4 * T.t := by
            rw [Finset.sum_ite_eq']; split_ifs <;> [exact le_rfl; positivity]
          have ht_le : T.t ≤ T.t ^ (Freedman.deltaPar - 12 * Freedman.betaPar) := by
            conv_lhs => rw [← Real.rpow_one T.t]
            exact Real.rpow_le_rpow_of_exponent_ge ht0 ht1 (by unfold Freedman.deltaPar Freedman.betaPar; norm_num)
          exact h1'.trans (mul_le_mul_of_nonneg_left ht_le (by positivity))
        linarith
      have hfac2 : T.t * ∑ x ∈ R, ‖st.fullG x b‖ ^ 4 ≤ 4 * A_pass ^ 2 * (8 * A_pass / (3 * P.c_r)) := by
        have hpt : ∀ x ∈ R, ‖st.fullG x b‖ ^ 4 ≤ 4 * A_pass ^ 2 * ‖st.fullG b x‖ ^ 2 := fun x hx => by
          have hxK0 : x ∈ T.K_0 := T.hslots_sub_K0 (List.mem_toFinset.mpr ((runTilePrefix_structural_invariants T st0 initSign A_pass k ω).1 x (List.mem_toFinset.mp (Finset.mem_inter.mp hx).1)))
          have hG2 := pow_le_pow_left₀ (norm_nonneg _) (hpre.hG_pass_unw x hxK0 b hb) 2
          rw [show ‖st.fullG x b‖ ^ 4 = ‖st.fullG x b‖ ^ 2 * ‖st.fullG x b‖ ^ 2 by ring, ← hGsym_pt x b]
          exact (mul_le_mul_of_nonneg_right hG2 (sq_nonneg _)).trans_eq (by ring)
        calc T.t * ∑ x ∈ R, ‖st.fullG x b‖ ^ 4
            ≤ 4 * A_pass ^ 2 * (T.t * ∑ x ∈ R, ‖st.fullG b x‖ ^ 2) := by
              rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_le_sum fun x hx => by
                have := mul_le_mul_of_nonneg_left (hpt x hx) ht0.le; linarith
          _ ≤ 4 * A_pass ^ 2 * (8 * A_pass / (3 * P.c_r)) := mul_le_mul_of_nonneg_left
              ((mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right fun _ _ _ => sq_nonneg _) ht0.le).trans hpl2_b) (by positivity)
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq R (fun x => (torusSpatialWeight H.L a x) ^ 2 * ‖st.fullG a x‖ ^ 2) (fun x => ‖st.fullG x b‖ ^ 2)
      have hcs_bd : T.t * ∑ x ∈ R, (torusSpatialWeight H.L a x) ^ 2 * ‖st.fullG a x‖ ^ 2 * ‖st.fullG x b‖ ^ 2 ≤
          Real.sqrt ((16 * (C_pre + C_pre ^ 4) + P.C_A ^ 4) / P.c_A ^ 4 + 16 * A_pass ^ 4) *
            Real.sqrt (4 * A_pass ^ 2 * (8 * A_pass / (3 * P.c_r))) * T.t ^ (Freedman.deltaPar / 2 - 6 * Freedman.betaPar) := by
        refine le_of_sq_le_sq ?_ (by positivity)
        rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity), ← Real.rpow_natCast (T.t ^ _) 2, ← Real.rpow_mul ht0.le]
        have hexp : (Freedman.deltaPar / 2 - 6 * Freedman.betaPar) * (2 : ℕ) = Freedman.deltaPar - 12 * Freedman.betaPar := by push_cast; ring
        rw [hexp]
        have hl : ∑ x ∈ R, ((torusSpatialWeight H.L a x) ^ 2 * ‖st.fullG a x‖ ^ 2) ^ 2 = ∑ x ∈ R, (torusSpatialWeight H.L a x) ^ 4 * ‖st.fullG a x‖ ^ 4 :=
          Finset.sum_congr rfl fun _ _ => by ring
        have hr : ∑ x ∈ R, (‖st.fullG x b‖ ^ 2) ^ 2 = ∑ x ∈ R, ‖st.fullG x b‖ ^ 4 := Finset.sum_congr rfl fun _ _ => by ring
        rw [hl, hr] at hcs
        calc _ ≤ (T.t * ∑ x ∈ R, (torusSpatialWeight H.L a x) ^ 4 * ‖st.fullG a x‖ ^ 4) * (T.t * ∑ x ∈ R, ‖st.fullG x b‖ ^ 4) :=
              (mul_le_mul_of_nonneg_left hcs (sq_nonneg T.t)).trans_eq (by ring)
          _ ≤ _ := (mul_le_mul hfac1 hfac2 (by positivity) (by positivity)).trans_eq (by ring)
      have hpow : T.t ^ (-(14 * Freedman.betaPar)) * T.t ^ (Freedman.deltaPar / 2 - 6 * Freedman.betaPar) ≤ T.t ^ (Freedman.betaPar / 3) := by
        rw [← Real.rpow_add ht0]; exact Real.rpow_le_rpow_of_exponent_ge ht0 ht1 (by unfold Freedman.betaPar Freedman.deltaPar; norm_num)
      calc (torusSpatialWeight H.L a b) ^ 2 * ∑ x ∈ R, Eγ2 x * ‖tileSiteA T st x‖ ^ 2 * ‖st.fullG a x‖ ^ 2 * ‖st.fullG x b‖ ^ 2
          ≤ (8 * T.C_tile ^ 2 * P.C_A ^ 2 * T.t ^ (-(14 * Freedman.betaPar))) *
            (T.t * ∑ x ∈ R, (torusSpatialWeight H.L a x) ^ 2 * ‖st.fullG a x‖ ^ 2 * ‖st.fullG x b‖ ^ 2) := by
            rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_le_sum fun x hx => ?_
            have hx_rem : x ∈ st.remSlots := List.mem_toFinset.mp (Finset.mem_inter.mp hx).1
            have hxA := (Finset.mem_inter.mp hx).2
            have hxK0 : x ∈ T.K_0 := T.hslots_sub_K0 (List.mem_toFinset.mpr ((runTilePrefix_structural_invariants T st0 initSign A_pass k ω).1 x hx_rem))
            have hw2 : (torusSpatialWeight H.L a b) ^ 2 ≤ (torusSpatialWeight H.L a x) ^ 2 * (4 * T.C_tile ^ 2 * T.t ^ (-(14 * Freedman.betaPar))) := by
              have h1 := pow_le_pow_left₀ (torusSpatialWeight_pos H.L a b).le ((torusSpatialWeight_submul H.L a x b).trans (mul_le_mul_of_nonneg_left (torusSpatialWeight_K0_le hpre hxK0 hb) (torusSpatialWeight_pos H.L a x).le)) 2
              have hexp2 : -(7 * Freedman.betaPar) * ((2 : ℕ) : ℝ) = -(14 * Freedman.betaPar) := by push_cast; ring
              rw [mul_pow, mul_pow, mul_pow, ← Real.rpow_natCast (T.t ^ _) 2, ← Real.rpow_mul ht0.le, hexp2] at h1
              exact h1.trans_eq (by ring)
            have hE2 := (tile_single_slot_gamma_and_c_moments hpre hsm.ht_small hsm.ht_U hsm.ht_aux hsm.ht_sec hsm.hlam_r hx_rem hxA).2.2.2.2.2.1
            have hw1 : P.w ≤ 1 := by linarith [P.hw_lt_quarter]
            have hE2' : Eγ2 x ≤ 2 * T.t := hE2.trans (by nlinarith)
            have hA2 := pow_le_pow_left₀ (norm_nonneg _) (hpre.hA_bounds x hxA).2 2
            have hE2_nn : 0 ≤ Eγ2 x := mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun f _ => mul_nonneg (Replay.flipStepWeight_nonneg P.hq0 P.hq_lt1 s f) (sq_nonneg _))
            have h1 := mul_le_mul hw2 (mul_le_mul hE2' hA2 (sq_nonneg _) (by positivity)) (mul_nonneg hE2_nn (sq_nonneg _)) (mul_nonneg (sq_nonneg _) (by positivity))
            have h2 := mul_le_mul_of_nonneg_right h1 (mul_nonneg (sq_nonneg ‖st.fullG a x‖) (sq_nonneg ‖st.fullG x b‖)); linarith
        _ ≤ (8 * T.C_tile ^ 2 * P.C_A ^ 2 * T.t ^ (-(14 * Freedman.betaPar))) *
            (Real.sqrt ((16 * (C_pre + C_pre ^ 4) + P.C_A ^ 4) / P.c_A ^ 4 + 16 * A_pass ^ 4) *
              Real.sqrt (4 * A_pass ^ 2 * (8 * A_pass / (3 * P.c_r))) * T.t ^ (Freedman.deltaPar / 2 - 6 * Freedman.betaPar)) :=
            mul_le_mul_of_nonneg_left hcs_bd (by positivity)
        _ = 8 * T.C_tile ^ 2 * P.C_A ^ 2 * Real.sqrt ((16 * (C_pre + C_pre ^ 4) + P.C_A ^ 4) / P.c_A ^ 4 + 16 * A_pass ^ 4) *
            Real.sqrt (4 * A_pass ^ 2 * (8 * A_pass / (3 * P.c_r))) * (T.t ^ (-(14 * Freedman.betaPar)) * T.t ^ (Freedman.deltaPar / 2 - 6 * Freedman.betaPar)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hpow (by positivity)
    intro hact; rcases hact with hiA | hjA
    · exact hside i j hi hj hiA
    · have hswap : ∑ x ∈ R, Eγ2 x * ‖tileSiteA T st x‖ ^ 2 * ‖st.fullG i x‖ ^ 2 * ‖st.fullG x j‖ ^ 2 =
          ∑ x ∈ R, Eγ2 x * ‖tileSiteA T st x‖ ^ 2 * ‖st.fullG j x‖ ^ 2 * ‖st.fullG x i‖ ^ 2 :=
        Finset.sum_congr rfl fun x _ => by rw [hGsym_pt i x, hGsym_pt x j]; ring
      rw [torusSpatialWeight_symm H.L i j, hswap]; exact hside j i hj hi hjA
  exact ⟨hid_unw, hid_wtd⟩

/-- Conditional variance sum bound for BOTH `recPassUnwFar` and `recPassWtdFar`. -/
private lemma step_passive_far_var_sum_le {A_pass C_pre : ℝ} {B_cap : ℕ} {T : TileConfig P H s l}
    (st0 : GlobalStageState H.L) (initSign : Torus3D H.L → Bool)
    {k : ℕ} (hk : k < T.numSlots) (hB : T.B_cap ≤ B_cap)
    {i j : Torus3D H.L} (hi : i ∈ T.K_0) (hj : j ∈ T.K_0) (ω : TileOmega P H T)
    (hstop : (runTilePrefix T st0 initSign A_pass k ω).stopped = false)
    (hpre : TilePrestateCond P H T A_pass C_pre (runTilePrefix T st0 initSign A_pass k ω))
    (hfar : ∀ a ∈ (runTilePrefix T st0 initSign A_pass k ω).curSt.activeSet,
      ∑ x ∈ (runTilePrefix T st0 initSign A_pass k ω).curSt.activeSet.filter
        (fun x => T.t ^ (-3 : ℝ) < (ResetGeom.torusLinfDist H.L a x : ℝ)),
        (torusSpatialWeight H.L a x) ^ 2 * ‖tilePhysH T (runTilePrefix T st0 initSign A_pass k ω) a x‖ ^ 2 ≤ P.C_A ^ 2 * T.t ^ 4)
    (hsm : TileStepSmallParams P H T C_pre) :
    let Δu := fun ω' => (runTilePrefix T st0 initSign A_pass (k + 1) ω').recPassUnwFar i j - (runTilePrefix T st0 initSign A_pass k ω').recPassUnwFar i j
    let Δw := fun ω' => (runTilePrefix T st0 initSign A_pass (k + 1) ω').recPassWtdFar i j - (runTilePrefix T st0 initSign A_pass k ω').recPassWtdFar i j
    ‖∑ idx : Fin (T.numSlots - k), (2⁻¹ : ℝ) • ∑ ξ : Bool,
      ∑ u : (c : {c // c ∈ stepRestCoords T st0 initSign A_pass k hk ω}) → TileVal H.L T.numSlots T.U_phys (H.m - s) c.1,
        (∏ c, (tileP T).margin c.1 (u c)) • ‖Δu (stepOverride T st0 initSign A_pass k hk ω idx ξ u)‖ ^ 2‖ ≤
      constVarP B_cap C_pre A_pass T.C_tile P.c_r P.C_r P.c_A P.C_A * T.t ^ (Freedman.betaPar / 3) ∧
    ‖∑ idx : Fin (T.numSlots - k), (2⁻¹ : ℝ) • ∑ ξ : Bool,
      ∑ u : (c : {c // c ∈ stepRestCoords T st0 initSign A_pass k hk ω}) → TileVal H.L T.numSlots T.U_phys (H.m - s) c.1,
        (∏ c, (tileP T).margin c.1 (u c)) • ‖Δw (stepOverride T st0 initSign A_pass k hk ω idx ξ u)‖ ^ 2‖ ≤
      constVarP B_cap C_pre A_pass T.C_tile P.c_r P.C_r P.c_A P.C_A * T.t ^ (Freedman.betaPar / 3) := by
  intro Δu Δw
  have ht0 := T.t_pos; have ht1 := T.t_le_one; have hcr := P.hcr_pos; have hcA := P.hcA_pos
  have hCr : 0 < P.C_r := lt_of_lt_of_le hcr P.hcr_le; have hCA : 0 < P.C_A := lt_of_lt_of_le hcA P.hcA_le
  have hC0 : 0 < C_pre := lt_of_lt_of_le zero_lt_one hpre.hC_ge1; have hA0 : 0 < A_pass := lt_of_lt_of_le zero_lt_one hpre.hA_ge1; have hCt0 : 0 < T.C_tile := lt_of_lt_of_le zero_lt_one T.hC_tile_ge1
  set st := runTilePrefix T st0 initSign A_pass k ω
  have hinv := runTilePrefix_remSlots_invariants T st0 initSign A_pass k ω
  have hlen : st.remSlots.length = T.numSlots - k := hinv.1 hstop hk.le
  have hnd : st.remSlots.Nodup := hinv.2
  set Srest := stepRestCoords T st0 initSign A_pass k hk ω
  set wt := fun u : (c : {c // c ∈ Srest}) → TileVal H.L T.numSlots T.U_phys (H.m - s) c.1 => ∏ c, (tileP T).margin c.1 (u c)
  have hwt_nn : ∀ u, 0 ≤ wt u := fun u => Finset.prod_nonneg fun c _ => (tileP T).margin_nonneg c.1 (u c)
  set R := st.remSlots.toFinset ∩ st.curSt.activeSet
  set C_gm := slotGammaMaxConst P.C_r P.c_A
  set C_d := 2 + C_pre + P.C_r
  set C₀ := max ((C_d + 2 * ((C_pre + P.C_r) / P.c_A) * C_d ^ 2) / P.c_A) C_gm
  set C₁c := 4 * (C_pre + 1 + 2 * P.C_r) / P.c_A
  set K := 4 * (C₁c + C₁c ^ 2 + 2 * C₀ + 4 * C₀ ^ 2)
  set m_ball : ℝ := (((2 * ((T.B_cap + 1) * T.R0) + 1) ^ 3 : ℕ) : ℝ)
  set M5 : ℝ := (5 * ((B_cap + 1 : ℕ) : ℝ)) ^ 3
  have hC0_nn : 0 ≤ C₀ := le_trans (by positivity) (le_max_left _ _)
  have hB_cast : ((T.B_cap + 1 : ℕ) : ℝ) ≤ ((B_cap + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ hB
  have hm_B : m_ball ≤ M5 * T.t ^ (-(3 * Freedman.uPar)) :=
    (m_ball_rpow_le T).trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (by push_cast at hB_cast ⊢; linarith) 3) (Real.rpow_nonneg ht0.le _))
  have hcb : ((cascadeDispBall T).card : ℝ) ≤ m_ball := by dsimp only [m_ball]; exact_mod_cast card_cascadeDispBall_le T
  have hGsym_pt : ∀ a b, st.fullG a b = st.fullG b a := fun a b => by simpa [Matrix.transpose_apply] using congrFun (congrFun hpre.hGsym b) a
  have hpl2_i := tilePrestate_passive_l2_le hpre hi
  have hpl2_j := tilePrestate_passive_l2_le hpre hj
  let g0 : Fin (T.numSlots - k) → Bool → ((c : {c // c ∈ Srest}) → TileVal H.L T.numSlots T.U_phys (H.m - s) c.1) → ℂ := fun idx ξ u =>
    -((Real.sqrt T.t : ℂ) * st.sqrtA (st.remSlots[idx.val]'(by rw [hlen]; exact idx.isLt)) * st.sqrtA (st.remSlots[idx.val]'(by rw [hlen]; exact idx.isLt)) *
      stepIdealC T st (st.remSlots[idx.val]'(by rw [hlen]; exact idx.isLt)) ξ (stepOverride T st0 initSign A_pass k hk ω idx ξ u) 0 0) *
    st.fullG i (st.remSlots[idx.val]'(by rw [hlen]; exact idx.isLt)) * st.fullG (st.remSlots[idx.val]'(by rw [hlen]; exact idx.isLt)) j
  let Eγ2 : Torus3D H.L → ℝ := fun x => (1 / 2 : ℝ) * ∑ ξ : Bool, ∑ f : Bool, Replay.flipStepWeight P.q s f * ‖slotGamma T st x ξ f‖ ^ 2
  have hg0_sq_eq : ∑ idx : Fin (T.numSlots - k), (2⁻¹ : ℝ) * ∑ ξ : Bool, ∑ u, wt u * ‖g0 idx ξ u‖ ^ 2 =
      ∑ x ∈ R, Eγ2 x * ‖tileSiteA T st x‖ ^ 2 * ‖st.fullG i x‖ ^ 2 * ‖st.fullG x j‖ ^ 2 := by
    have hslot : ∀ idx : Fin (T.numSlots - k), let x := st.remSlots[idx.val]'(by rw [hlen]; exact idx.isLt)
        (2⁻¹ : ℝ) * ∑ ξ : Bool, ∑ u, wt u * ‖g0 idx ξ u‖ ^ 2 =
        if x ∈ st.curSt.activeSet then Eγ2 x * ‖tileSiteA T st x‖ ^ 2 * ‖st.fullG i x‖ ^ 2 * ‖st.fullG x j‖ ^ 2 else 0 := fun idx => by
      intro x; have hx_rem : x ∈ st.remSlots := List.getElem_mem _
      by_cases hx_act : x ∈ st.curSt.activeSet
      · rw [ite_eq_left hx_act]; have hx_nt : (st.curSt.site x).kind ≠ .terminal := (Finset.mem_filter.mp hx_act).2
        have hne : (Real.sqrt T.t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr ht0).ne'
        have hpt : ∀ ξ u, ‖g0 idx ξ u‖ ^ 2 = ‖slotGamma T st x ξ (omegaNextFlip T (stepOverride T st0 initSign A_pass k hk ω idx ξ u) x)‖ ^ 2 *
            ‖tileSiteA T st x‖ ^ 2 * ‖st.fullG i x‖ ^ 2 * ‖st.fullG x j‖ ^ 2 := fun ξ u => by
          have hsq : st.sqrtA x * st.sqrtA x = tileSiteA T st x := hpre.hsqA x hx_act
          dsimp only [g0, x] at hsq hx_nt ⊢; unfold stepIdealC; rw [ite_eq_right hx_nt, ite_eq_left ⟨rfl, rfl⟩]
          rw [mul_assoc (Real.sqrt T.t : ℂ) _, mul_assoc (Real.sqrt T.t : ℂ), hsq]
          rw [norm_mul, norm_mul, norm_neg, norm_mul, norm_mul, norm_div, Complex.norm_of_nonneg (Real.sqrt_nonneg _),
            mul_pow, mul_pow, mul_pow, mul_pow, div_pow, Real.sq_sqrt ht0.le]
          field_simp [ht0.ne']
        simp_rw [hpt]
        have havg := avg_over_aux_and_rest_of_nextFlip T st0 initSign A_pass hk ω hstop hx_rem hx_act idx
          (fun ξ f => ‖slotGamma T st x ξ f‖ ^ 2 * ‖tileSiteA T st x‖ ^ 2 * ‖st.fullG i x‖ ^ 2 * ‖st.fullG x j‖ ^ 2)
        simp only [smul_eq_mul, one_div] at havg; rw [havg]; dsimp only [Eγ2]
        simp only [one_div, Finset.mul_sum, Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
      · rw [ite_eq_right hx_act]; have ht : (st.curSt.site x).kind = .terminal := by by_contra h; exact hx_act (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
        dsimp only [g0, x] at ht ⊢; simp [stepIdealC, ht]
    simp_rw [hslot]
    rw [sum_remSlots_idx_eq st.remSlots hnd hlen (fun x => if x ∈ st.curSt.activeSet then Eγ2 x * ‖tileSiteA T st x‖ ^ 2 * ‖st.fullG i x‖ ^ 2 * ‖st.fullG x j‖ ^ 2 else 0),
      ← Finset.sum_filter, show st.remSlots.toFinset.filter (fun x => x ∈ st.curSt.activeSet) = R by ext x; simp [R]]
  have hid_both := step_passive_far_var_ideal_le (k := k) st0 initSign hi hj ω hpre hfar hsm
  have hid_unw := hid_both.1
  have hid_wtd := hid_both.2
  -- Remainder variance (weighted by `w_{ij}^2`, covers BOTH unweighted and weighted!)
  have hrem_sq : (torusSpatialWeight H.L i j) ^ 2 * (∑ idx : Fin (T.numSlots - k), (2⁻¹ : ℝ) * ∑ ξ : Bool, ∑ u, wt u *
        ‖stepFillG T st (st.remSlots[idx.val]'(by rw [hlen]; exact idx.isLt)) ξ (stepOverride T st0 initSign A_pass k hk ω idx ξ u) i j - g0 idx ξ u‖ ^ 2) ≤
      128 * T.C_tile ^ 2 * P.C_A ^ 2 * A_pass ^ 3 / (3 * P.c_r) * K * M5 ^ 10 * T.t ^ (Freedman.betaPar / 3) := by
    have hslot : ∀ idx : Fin (T.numSlots - k), let x := st.remSlots[idx.val]'(by rw [hlen]; exact idx.isLt)
        (2⁻¹ : ℝ) * ∑ ξ : Bool, ∑ u, wt u *
          ‖stepFillG T st x ξ (stepOverride T st0 initSign A_pass k hk ω idx ξ u) i j - g0 idx ξ u‖ ^ 2 ≤
        T.t * P.C_A ^ 2 * K * m_ball ^ 8 * T.t ^ (1 - 4 * Freedman.aPar) * ∑ δ ∈ cascadeDispBall T, ∑ δ' ∈ cascadeDispBall T,
          (if x + δ ∈ st.curSt.activeSet ∧ x + δ' ∈ T.K_0 then ‖st.fullG i (x + δ)‖ ^ 2 * ‖st.fullG (x + δ') j‖ ^ 2 else 0) := fun idx => by
      intro x; have hx_rem : x ∈ st.remSlots := List.getElem_mem _
      have hx_tile : x ∈ T.Q_tile := List.mem_toFinset.mpr ((runTilePrefix_structural_invariants T st0 initSign A_pass k ω).1 x hx_rem)
      by_cases hx_act : x ∈ st.curSt.activeSet
      · have hpt : ∀ ξ u, let ω' := stepOverride T st0 initSign A_pass k hk ω idx ξ u
            ‖stepFillG T st x ξ ω' i j - g0 idx ξ u‖ ^ 2 ≤ T.t * P.C_A ^ 2 * m_ball ^ 2 * ∑ δ ∈ cascadeDispBall T, ∑ δ' ∈ cascadeDispBall T,
              ‖stepDispC T st x ξ ω' δ δ' - stepIdealC T st x ξ ω' δ δ'‖ ^ 2 *
                (if x + δ ∈ st.curSt.activeSet ∧ x + δ' ∈ T.K_0 then ‖st.fullG i (x + δ)‖ ^ 2 * ‖st.fullG (x + δ') j‖ ^ 2 else 0) := fun ξ u => by
          intro ω'
          have hdiff : stepFillG T st x ξ ω' i j - g0 idx ξ u = -∑ δ ∈ cascadeDispBall T, ∑ δ' ∈ cascadeDispBall T,
              ((Real.sqrt T.t : ℂ) * st.sqrtA (x + δ) * st.sqrtA (x + δ') * (stepDispC T st x ξ ω' δ δ' - stepIdealC T st x ξ ω' δ δ')) *
                st.fullG i (x + δ) * st.fullG (x + δ') j := by
            have hg0_s : g0 idx ξ u = -∑ δ ∈ cascadeDispBall T, ∑ δ' ∈ cascadeDispBall T,
                ((Real.sqrt T.t : ℂ) * st.sqrtA (x + δ) * st.sqrtA (x + δ') * stepIdealC T st x ξ ω' δ δ') * st.fullG i (x + δ) * st.fullG (x + δ') j := by
              dsimp only [g0, x, ω']; rw [Finset.sum_eq_single (0 : Torus3D H.L)]
              · rw [Finset.sum_eq_single (0 : Torus3D H.L)]
                · simp
                · intro δ' _ hne; simp [stepIdealC, hne]
                · intro h0; exact absurd (zero_mem_cascadeDispBall T) h0
              · intro δ _ hne; exact Finset.sum_eq_zero fun δ' _ => by simp [stepIdealC, hne]
              · intro h0; exact absurd (zero_mem_cascadeDispBall T) h0
            unfold stepFillG; rw [hg0_s, sub_neg_eq_add, neg_add_eq_sub, ← neg_sub, ← Finset.sum_sub_distrib]; congr 1
            exact Finset.sum_congr rfl fun δ _ => by rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun δ' _ => by ring
          have htri : ‖stepFillG T st x ξ ω' i j - g0 idx ξ u‖ ≤ (Real.sqrt T.t * P.C_A) * ∑ δ ∈ cascadeDispBall T, ∑ δ' ∈ cascadeDispBall T,
              ‖stepDispC T st x ξ ω' δ δ' - stepIdealC T st x ξ ω' δ δ'‖ *
                (if x + δ ∈ st.curSt.activeSet ∧ x + δ' ∈ T.K_0 then ‖st.fullG i (x + δ)‖ * ‖st.fullG (x + δ') j‖ else 0) := by
            rw [hdiff, norm_neg, Finset.mul_sum]; refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun δ hδ => ?_)
            rw [Finset.mul_sum]; refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun δ' hδ' => ?_)
            have hK0_d' : x + δ' ∈ T.K_0 := (T.hU_cascade_closed x hx_tile (x + δ') (by rw [torusLinfDist_add_right H.L x δ', ← torusLinfDist_add_right H.L 0 δ', zero_add]; exact (Finset.mem_filter.mp hδ').2)).2
            by_cases hact2 : x + δ ∈ st.curSt.activeSet ∧ x + δ' ∈ st.curSt.activeSet
            · rw [ite_eq_left ⟨hact2.1, hK0_d'⟩]
              have hA : ‖st.sqrtA (x + δ)‖ * ‖st.sqrtA (x + δ')‖ ≤ P.C_A := by
                refine le_of_sq_le_sq ?_ hCA.le
                rw [mul_pow, show ‖st.sqrtA (x + δ)‖ ^ 2 = ‖tileSiteA T st (x + δ)‖ by rw [← hpre.hsqA _ hact2.1, norm_mul, sq],
                  show ‖st.sqrtA (x + δ')‖ ^ 2 = ‖tileSiteA T st (x + δ')‖ by rw [← hpre.hsqA _ hact2.2, norm_mul, sq], sq]
                exact mul_le_mul (hpre.hA_bounds _ hact2.1).2 (hpre.hA_bounds _ hact2.2).2 (norm_nonneg _) hCA.le
              rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_of_nonneg (Real.sqrt_nonneg _)]
              calc Real.sqrt T.t * ‖st.sqrtA (x + δ)‖ * ‖st.sqrtA (x + δ')‖ * ‖stepDispC T st x ξ ω' δ δ' - stepIdealC T st x ξ ω' δ δ'‖ * ‖st.fullG i (x + δ)‖ * ‖st.fullG (x + δ') j‖
                  = Real.sqrt T.t * (‖st.sqrtA (x + δ)‖ * ‖st.sqrtA (x + δ')‖) * (‖stepDispC T st x ξ ω' δ δ' - stepIdealC T st x ξ ω' δ δ'‖ * (‖st.fullG i (x + δ)‖ * ‖st.fullG (x + δ') j‖)) := by ring
                _ ≤ Real.sqrt T.t * P.C_A * (‖stepDispC T st x ξ ω' δ δ' - stepIdealC T st x ξ ω' δ δ'‖ * (‖st.fullG i (x + δ)‖ * ‖st.fullG (x + δ') j‖)) :=
                    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hA (Real.sqrt_nonneg _)) (by positivity)
            · have h0 : stepDispC T st x ξ ω' δ δ' = 0 ∧ stepIdealC T st x ξ ω' δ δ' = 0 := by
                by_cases h00 : δ = 0 ∧ δ' = 0
                · rcases h00 with ⟨rfl, rfl⟩; simp only [add_zero] at hact2; exact absurd ⟨hx_act, hx_act⟩ hact2
                · refine ⟨?_, by unfold stepIdealC; simp [h00]⟩
                  by_cases h1 : (st.curSt.site x).kind = .terminal
                  · simp [stepDispC, h1]
                  · by_cases h2 : (st.curSt.site x).kind = .auxiliary ∨ T.allAux = true
                    · simp [stepDispC, h1, h2, h00]
                    · by_cases h3 : T.isLate = true ∧ 1 ≤ s ∧ omegaNextFlip T ω' x = true
                      · dsimp only [stepDispC]; rw [ite_eq_right h1, ite_eq_right h2, ite_eq_left h3]
                        split_ifs with hab hmem1 hmem2
                        · rfl
                        · exfalso
                          have hbase := bfsCascade_invariants T.B_cap T.R0 (by have := T.hB_ge; omega) (st.curSt.activeSet \ st.curSt.pendingSet) st.savedSign (omegaFinalSign T st.savedSign ω') x
                          have hsub : ∀ z ∈ (bfsCascade T.B_cap T.R0 (st.curSt.activeSet \ st.curSt.pendingSet) st.savedSign (omegaFinalSign T st.savedSign ω') x).queried, z ∈ st.curSt.activeSet :=
                            fun z hz => (hbase.1 z hz).elim (fun h => h ▸ hx_act) (fun h => (Finset.mem_sdiff.mp h).1)
                          exact hact2 ⟨hsub _ hmem1, hsub _ hmem2⟩
                        · rfl
                        · rfl
                      · simp [stepDispC, h1, h2, h3, h00]
              rw [h0.1, h0.2, sub_self, mul_zero, zero_mul, zero_mul, norm_zero]; split_ifs <;> positivity
          have hcs := Finset.sum_mul_sq_le_sq_mul_sq ((cascadeDispBall T) ×ˢ (cascadeDispBall T)) (fun _ => (1 : ℝ))
            (fun p => ‖stepDispC T st x ξ ω' p.1 p.2 - stepIdealC T st x ξ ω' p.1 p.2‖ *
              (if x + p.1 ∈ st.curSt.activeSet ∧ x + p.2 ∈ T.K_0 then ‖st.fullG i (x + p.1)‖ * ‖st.fullG (x + p.2) j‖ else 0))
          simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_product, Finset.sum_product] at hcs
          have hc2 : (((cascadeDispBall T).card * (cascadeDispBall T).card : ℕ) : ℝ) ≤ m_ball ^ 2 := by
            push_cast; rw [sq]; exact mul_le_mul hcb hcb (Nat.cast_nonneg _) (by positivity)
          have hsq : ∑ δ ∈ cascadeDispBall T, ∑ δ' ∈ cascadeDispBall T, (‖stepDispC T st x ξ ω' δ δ' - stepIdealC T st x ξ ω' δ δ'‖ *
                (if x + δ ∈ st.curSt.activeSet ∧ x + δ' ∈ T.K_0 then ‖st.fullG i (x + δ)‖ * ‖st.fullG (x + δ') j‖ else 0)) ^ 2 =
              ∑ δ ∈ cascadeDispBall T, ∑ δ' ∈ cascadeDispBall T, ‖stepDispC T st x ξ ω' δ δ' - stepIdealC T st x ξ ω' δ δ'‖ ^ 2 *
                (if x + δ ∈ st.curSt.activeSet ∧ x + δ' ∈ T.K_0 then ‖st.fullG i (x + δ)‖ ^ 2 * ‖st.fullG (x + δ') j‖ ^ 2 else 0) :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by split_ifs <;> ring
          exact (pow_le_pow_left₀ (norm_nonneg _) htri 2).trans (by
            rw [mul_pow, mul_pow, Real.sq_sqrt ht0.le]
            exact (mul_le_mul_of_nonneg_left (hcs.trans (mul_le_mul hc2 (le_of_eq hsq) (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity))) (by positivity)).trans_eq (by ring))
        have hper : ∀ ξ : Bool, ∑ u, wt u * ‖stepFillG T st x ξ (stepOverride T st0 initSign A_pass k hk ω idx ξ u) i j - g0 idx ξ u‖ ^ 2 ≤
            T.t * P.C_A ^ 2 * K * m_ball ^ 8 * T.t ^ (1 - 4 * Freedman.aPar) * ∑ δ ∈ cascadeDispBall T, ∑ δ' ∈ cascadeDispBall T,
              (if x + δ ∈ st.curSt.activeSet ∧ x + δ' ∈ T.K_0 then ‖st.fullG i (x + δ)‖ ^ 2 * ‖st.fullG (x + δ') j‖ ^ 2 else 0) := fun ξ => by
          have hcm := tile_cascade_error_moments st0 initSign hk ω hstop hpre hsm.ht_small hsm.ht_U hsm.ht_aux hsm.ht_sec hsm.hlam_r hsm.hneum_casc hsm.hneum_ord hx_rem hx_act idx ξ
          refine (Finset.sum_le_sum fun u _ => mul_le_mul_of_nonneg_left (hpt ξ u) (hwt_nn u)).trans ?_
          have hreord : ∑ u, wt u * (T.t * P.C_A ^ 2 * m_ball ^ 2 * ∑ δ ∈ cascadeDispBall T, ∑ δ' ∈ cascadeDispBall T,
                ‖stepDispC T st x ξ (stepOverride T st0 initSign A_pass k hk ω idx ξ u) δ δ' - stepIdealC T st x ξ (stepOverride T st0 initSign A_pass k hk ω idx ξ u) δ δ'‖ ^ 2 *
                (if x + δ ∈ st.curSt.activeSet ∧ x + δ' ∈ T.K_0 then ‖st.fullG i (x + δ)‖ ^ 2 * ‖st.fullG (x + δ') j‖ ^ 2 else 0)) =
              T.t * P.C_A ^ 2 * m_ball ^ 2 * ∑ δ ∈ cascadeDispBall T, ∑ δ' ∈ cascadeDispBall T,
                (∑ u, wt u * ‖stepDispC T st x ξ (stepOverride T st0 initSign A_pass k hk ω idx ξ u) δ δ' - stepIdealC T st x ξ (stepOverride T st0 initSign A_pass k hk ω idx ξ u) δ δ'‖ ^ 2) *
                (if x + δ ∈ st.curSt.activeSet ∧ x + δ' ∈ T.K_0 then ‖st.fullG i (x + δ)‖ ^ 2 * ‖st.fullG (x + δ') j‖ ^ 2 else 0) := by
            simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun δ _ => ?_
            rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun δ' _ => ?_
            simp_rw [Finset.sum_mul, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
          rw [hreord]; calc _ ≤ T.t * P.C_A ^ 2 * m_ball ^ 2 * ∑ δ ∈ cascadeDispBall T, ∑ δ' ∈ cascadeDispBall T,
                (K * m_ball ^ 6 * T.t ^ (1 - 4 * Freedman.aPar)) *
                  (if x + δ ∈ st.curSt.activeSet ∧ x + δ' ∈ T.K_0 then ‖st.fullG i (x + δ)‖ ^ 2 * ‖st.fullG (x + δ') j‖ ^ 2 else 0) :=
                mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun δ _ => Finset.sum_le_sum fun δ' _ =>
                  mul_le_mul_of_nonneg_right (hcm δ δ' δ δ').2.1 (by split_ifs <;> positivity)) (by positivity)
            _ = _ := by simp_rw [← Finset.mul_sum]; ring
        have hs := Finset.sum_le_sum fun ξ (_ : ξ ∈ Finset.univ) => hper ξ
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_bool, nsmul_eq_mul, Nat.cast_ofNat] at hs
        have := mul_le_mul_of_nonneg_left hs (by norm_num : (0 : ℝ) ≤ 2⁻¹); linarith
      · have ht : (st.curSt.site x).kind = .terminal := by by_contra h; exact hx_act (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
        have h0 : ∀ ξ u, stepFillG T st x ξ (stepOverride T st0 initSign A_pass k hk ω idx ξ u) i j - g0 idx ξ u = 0 := fun _ _ => by
          unfold stepFillG; dsimp only [g0, x] at ht ⊢; simp [stepDispC, stepIdealC, ht]
        simp_rw [h0, norm_zero, zero_pow two_ne_zero, mul_zero, Finset.sum_const_zero, mul_zero]
        exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity)
    have hsum1 := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin (T.numSlots - k)))) fun idx _ => hslot idx
    rw [sum_remSlots_idx_eq st.remSlots hnd hlen (fun x => T.t * P.C_A ^ 2 * K * m_ball ^ 8 * T.t ^ (1 - 4 * Freedman.aPar) *
      ∑ δ ∈ cascadeDispBall T, ∑ δ' ∈ cascadeDispBall T, (if x + δ ∈ st.curSt.activeSet ∧ x + δ' ∈ T.K_0 then ‖st.fullG i (x + δ)‖ ^ 2 * ‖st.fullG (x + δ') j‖ ^ 2 else 0))] at hsum1
    have hsum2 := hsum1.trans (Finset.sum_le_univ_sum_of_nonneg (s := st.remSlots.toFinset) fun _ => mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity))
    conv_rhs at hsum2 => rw [← Finset.mul_sum, Finset.sum_comm]
    have hpair : ∀ δ δ', ∑ x : Torus3D H.L, (if x + δ ∈ st.curSt.activeSet ∧ x + δ' ∈ T.K_0 then ‖st.fullG i (x + δ)‖ ^ 2 * ‖st.fullG (x + δ') j‖ ^ 2 else 0) ≤
        4 * A_pass ^ 2 * ((8 * A_pass / (3 * P.c_r)) / T.t) := fun δ δ' => by
      have h1 : ∀ x : Torus3D H.L, (if x + δ ∈ st.curSt.activeSet ∧ x + δ' ∈ T.K_0 then ‖st.fullG i (x + δ)‖ ^ 2 * ‖st.fullG (x + δ') j‖ ^ 2 else 0) ≤
          4 * A_pass ^ 2 * (if x + δ ∈ st.curSt.activeSet then ‖st.fullG i (x + δ)‖ ^ 2 else 0) := fun x => by
        split_ifs with h1 h2
        · have hG := pow_le_pow_left₀ (norm_nonneg _) (hpre.hG_pass_unw (x + δ') h1.2 j hj) 2
          exact (mul_le_mul_of_nonneg_left hG (sq_nonneg _)).trans_eq (by ring)
        · exact absurd h1.1 h2
        · positivity
        · simp
      refine (Finset.sum_le_sum fun x _ => h1 x).trans ?_
      rw [← Finset.mul_sum, sum_torus_add_right δ (fun y => if y ∈ st.curSt.activeSet then ‖st.fullG i y‖ ^ 2 else 0),
        ← Finset.sum_filter, show Finset.univ.filter (fun y => y ∈ st.curSt.activeSet) = st.curSt.activeSet by ext; simp]
      exact mul_le_mul_of_nonneg_left ((le_div_iff₀' ht0).mpr hpl2_i) (by positivity)
    have hinner : ∑ δ ∈ cascadeDispBall T, ∑ x : Torus3D H.L, ∑ δ' ∈ cascadeDispBall T,
          (if x + δ ∈ st.curSt.activeSet ∧ x + δ' ∈ T.K_0 then ‖st.fullG i (x + δ)‖ ^ 2 * ‖st.fullG (x + δ') j‖ ^ 2 else 0) ≤
        m_ball ^ 2 * (4 * A_pass ^ 2 * ((8 * A_pass / (3 * P.c_r)) / T.t)) := by
      calc _ = ∑ δ ∈ cascadeDispBall T, ∑ δ' ∈ cascadeDispBall T, ∑ x : Torus3D H.L,
            (if x + δ ∈ st.curSt.activeSet ∧ x + δ' ∈ T.K_0 then ‖st.fullG i (x + δ)‖ ^ 2 * ‖st.fullG (x + δ') j‖ ^ 2 else 0) :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ ≤ ∑ _δ ∈ cascadeDispBall T, ∑ _δ' ∈ cascadeDispBall T, (4 * A_pass ^ 2 * ((8 * A_pass / (3 * P.c_r)) / T.t)) :=
            Finset.sum_le_sum fun δ _ => Finset.sum_le_sum fun δ' _ => hpair δ δ'
        _ = ((cascadeDispBall T).card : ℝ) * (((cascadeDispBall T).card : ℝ) * (4 * A_pass ^ 2 * ((8 * A_pass / (3 * P.c_r)) / T.t))) := by simp [Finset.sum_const, nsmul_eq_mul]
        _ ≤ m_ball * (m_ball * (4 * A_pass ^ 2 * ((8 * A_pass / (3 * P.c_r)) / T.t))) := mul_le_mul hcb (mul_le_mul hcb le_rfl (by positivity) (by positivity)) (by positivity) (by positivity)
        _ = _ := by ring
    have hw2 : (torusSpatialWeight H.L i j) ^ 2 ≤ 4 * T.C_tile ^ 2 * T.t ^ (-(14 * Freedman.betaPar)) := by
      have h1 := pow_le_pow_left₀ (torusSpatialWeight_pos H.L i j).le (torusSpatialWeight_K0_le hpre hi hj) 2
      have hexp2 : -(7 * Freedman.betaPar) * ((2 : ℕ) : ℝ) = -(14 * Freedman.betaPar) := by push_cast; ring
      rw [mul_pow, mul_pow, ← Real.rpow_natCast (T.t ^ _) 2, ← Real.rpow_mul ht0.le, hexp2] at h1
      exact h1.trans_eq (by ring)
    have hm10 : m_ball ^ 10 ≤ M5 ^ 10 * T.t ^ (-(30 * Freedman.uPar)) := by
      have h := pow_le_pow_left₀ (by positivity) hm_B 10
      rw [mul_pow, ← Real.rpow_natCast (T.t ^ (-(3 * Freedman.uPar))) 10, ← Real.rpow_mul ht0.le] at h; convert h using 3; push_cast; ring
    have hpow : T.t ^ (-(14 * Freedman.betaPar)) * T.t ^ (-(30 * Freedman.uPar)) * T.t ^ (1 - 4 * Freedman.aPar) ≤ T.t ^ (Freedman.betaPar / 3) := by
      rw [← Real.rpow_add ht0, ← Real.rpow_add ht0]; exact Real.rpow_le_rpow_of_exponent_ge ht0 ht1 (by unfold Freedman.betaPar Freedman.uPar Freedman.aPar; norm_num)
    have hsum3 := hsum2.trans (mul_le_mul_of_nonneg_left hinner (show 0 ≤ T.t * P.C_A ^ 2 * K * m_ball ^ 8 * T.t ^ (1 - 4 * Freedman.aPar) by positivity))
    calc (torusSpatialWeight H.L i j) ^ 2 * _
        ≤ (4 * T.C_tile ^ 2 * T.t ^ (-(14 * Freedman.betaPar))) *
            (T.t * P.C_A ^ 2 * K * m_ball ^ 8 * T.t ^ (1 - 4 * Freedman.aPar) * (m_ball ^ 2 * (4 * A_pass ^ 2 * ((8 * A_pass / (3 * P.c_r)) / T.t)))) :=
          mul_le_mul hw2 hsum3 (Finset.sum_nonneg fun _ _ => mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun u _ => mul_nonneg (hwt_nn u) (sq_nonneg _))) (by positivity)
      _ = 128 * T.C_tile ^ 2 * P.C_A ^ 2 * A_pass ^ 3 / (3 * P.c_r) * K * m_ball ^ 10 * (T.t ^ (-(14 * Freedman.betaPar)) * T.t ^ (1 - 4 * Freedman.aPar)) := by
          field_simp [ht0.ne', hcr.ne']; ring
      _ ≤ 128 * T.C_tile ^ 2 * P.C_A ^ 2 * A_pass ^ 3 / (3 * P.c_r) * K * (M5 ^ 10 * T.t ^ (-(30 * Freedman.uPar))) * (T.t ^ (-(14 * Freedman.betaPar)) * T.t ^ (1 - 4 * Freedman.aPar)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm10 (by positivity)) (by positivity)
      _ = 128 * T.C_tile ^ 2 * P.C_A ^ 2 * A_pass ^ 3 / (3 * P.c_r) * K * M5 ^ 10 * (T.t ^ (-(14 * Freedman.betaPar)) * T.t ^ (-(30 * Freedman.uPar)) * T.t ^ (1 - 4 * Freedman.aPar)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hpow (by positivity)
  -- Combine `‖Δu‖^2 ≤ 2 ‖g0‖^2 + 2 ‖stepFillG - g0‖^2` for both unweighted and weighted!
  have hpt_u : ∀ idx ξ u, ‖Δu (stepOverride T st0 initSign A_pass k hk ω idx ξ u)‖ ^ 2 ≤
      2 * ‖g0 idx ξ u‖ ^ 2 + 2 * ‖stepFillG T st (st.remSlots[idx.val]'(by rw [hlen]; exact idx.isLt)) ξ (stepOverride T st0 initSign A_pass k hk ω idx ξ u) i j - g0 idx ξ u‖ ^ 2 := fun idx ξ u => by
    have hdec := stepTileExec_step_decomp st0 initSign hk ω hstop hpre hsm idx ξ u
    have hpref := (runTilePrefix_stepOverride_eq T st0 initSign A_pass hk ω idx ξ u).1
    dsimp only [Δu]; rw [hpref, hdec.2.2.2.2.2.2.2.2.1 i j]
    split_ifs
    · have h := (TrialConc.norm_add_sq_and_pow_four_le (g0 idx ξ u) (stepFillG T st (st.remSlots[idx.val]'(by rw [hlen]; exact idx.isLt)) ξ (stepOverride T st0 initSign A_pass k hk ω idx ξ u) i j - g0 idx ξ u)).1
      rwa [add_sub_cancel] at h
    · rw [norm_zero, zero_pow two_ne_zero]; positivity
  have hfac2 : ∀ f : Fin (T.numSlots - k) → Bool → ((c : {c // c ∈ Srest}) → TileVal H.L T.numSlots T.U_phys (H.m - s) c.1) → ℝ,
      ∑ idx, (2⁻¹ : ℝ) * ∑ ξ, ∑ u, wt u * (2 * f idx ξ u) = 2 * ∑ idx, (2⁻¹ : ℝ) * ∑ ξ, ∑ u, wt u * f idx ξ u := fun f => by
    simp_rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have hsum_u : ∑ idx : Fin (T.numSlots - k), (2⁻¹ : ℝ) * ∑ ξ : Bool, ∑ u, wt u * ‖Δu (stepOverride T st0 initSign A_pass k hk ω idx ξ u)‖ ^ 2 ≤
      2 * (∑ idx, (2⁻¹ : ℝ) * ∑ ξ, ∑ u, wt u * ‖g0 idx ξ u‖ ^ 2) +
      2 * (∑ idx, (2⁻¹ : ℝ) * ∑ ξ, ∑ u, wt u * ‖stepFillG T st (st.remSlots[idx.val]'(by rw [hlen]; exact idx.isLt)) ξ (stepOverride T st0 initSign A_pass k hk ω idx ξ u) i j - g0 idx ξ u‖ ^ 2) := by
    have h := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin (T.numSlots - k)))) fun idx _ => mul_le_mul_of_nonneg_left (Finset.sum_le_sum (s := (Finset.univ : Finset Bool)) fun ξ _ => Finset.sum_le_sum (s := Finset.univ) fun u _ =>
      mul_le_mul_of_nonneg_left (hpt_u idx ξ u) (hwt_nn u)) (by norm_num : (0 : ℝ) ≤ 2⁻¹)
    simp_rw [mul_add, Finset.sum_add_distrib, mul_add, Finset.sum_add_distrib] at h; rw [hfac2, hfac2] at h; exact h
  have hrem_unw : ∑ idx : Fin (T.numSlots - k), (2⁻¹ : ℝ) * ∑ ξ : Bool, ∑ u, wt u *
        ‖stepFillG T st (st.remSlots[idx.val]'(by rw [hlen]; exact idx.isLt)) ξ (stepOverride T st0 initSign A_pass k hk ω idx ξ u) i j - g0 idx ξ u‖ ^ 2 ≤
      128 * T.C_tile ^ 2 * P.C_A ^ 2 * A_pass ^ 3 / (3 * P.c_r) * K * M5 ^ 10 * T.t ^ (Freedman.betaPar / 3) := by
    have hw1 : (1 : ℝ) ≤ (torusSpatialWeight H.L i j) ^ 2 := one_le_pow₀ (torusSpatialWeight_ge1 H.L i j)
    have hnn : 0 ≤ ∑ idx : Fin (T.numSlots - k), (2⁻¹ : ℝ) * ∑ ξ : Bool, ∑ u, wt u *
        ‖stepFillG T st (st.remSlots[idx.val]'(by rw [hlen]; exact idx.isLt)) ξ (stepOverride T st0 initSign A_pass k hk ω idx ξ u) i j - g0 idx ξ u‖ ^ 2 :=
      Finset.sum_nonneg fun _ _ => mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun u _ => mul_nonneg (hwt_nn u) (sq_nonneg _))
    exact (le_mul_of_one_le_left hnn hw1).trans hrem_sq
  rw [Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun _ _ => smul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun u _ => smul_nonneg (hwt_nn u) (sq_nonneg _))),
    Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun _ _ => smul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun u _ => smul_nonneg (hwt_nn u) (sq_nonneg _)))]
  simp only [smul_eq_mul]
  refine ⟨?_, ?_⟩
  · rw [hg0_sq_eq] at hsum_u
    refine hsum_u.trans ((add_le_add (mul_le_mul_of_nonneg_left hid_unw (by norm_num)) (mul_le_mul_of_nonneg_left hrem_unw (by norm_num))).trans ?_)
    unfold constVarP; dsimp only
    have hnn0 : 0 ≤ 16 * T.C_tile ^ 2 * P.C_A ^ 2 * Real.sqrt ((16 * (C_pre + C_pre ^ 4) + P.C_A ^ 4) / P.c_A ^ 4 + 16 * A_pass ^ 4) *
        Real.sqrt (4 * A_pass ^ 2 * (8 * A_pass / (3 * P.c_r))) * T.t ^ (Freedman.betaPar / 3) := by positivity
    exact (le_add_of_nonneg_right hnn0).trans_eq (by ring)
  · by_cases hact : i ∈ st.curSt.activeSet ∨ j ∈ st.curSt.activeSet
    · have hact' : i ∈ (runTilePrefix T st0 initSign A_pass k ω).curSt.activeSet ∨ j ∈ (runTilePrefix T st0 initSign A_pass k ω).curSt.activeSet := hact
      have hΔw_eq : ∀ idx ξ u, ‖Δw (stepOverride T st0 initSign A_pass k hk ω idx ξ u)‖ ^ 2 =
          (torusSpatialWeight H.L i j) ^ 2 * ‖Δu (stepOverride T st0 initSign A_pass k hk ω idx ξ u)‖ ^ 2 := fun idx ξ u => by
        have hdec := stepTileExec_step_decomp st0 initSign hk ω hstop hpre hsm idx ξ u
        have hpref := (runTilePrefix_stepOverride_eq T st0 initSign A_pass hk ω idx ξ u).1
        dsimp only [Δw, Δu]; rw [hpref, hdec.2.2.2.2.2.2.2.2.1 i j, hdec.2.2.2.2.2.2.2.2.2 i j]; simp only [hact', and_true]
        split_ifs <;> [rw [norm_mul, Complex.norm_of_nonneg (torusSpatialWeight_pos H.L i j).le, mul_pow]; simp]
      simp_rw [hΔw_eq]
      have hpull : ∑ idx, (2⁻¹ : ℝ) * ∑ ξ, ∑ u, wt u * ((torusSpatialWeight H.L i j) ^ 2 * ‖Δu (stepOverride T st0 initSign A_pass k hk ω idx ξ u)‖ ^ 2) =
          (torusSpatialWeight H.L i j) ^ 2 * ∑ idx, (2⁻¹ : ℝ) * ∑ ξ, ∑ u, wt u * ‖Δu (stepOverride T st0 initSign A_pass k hk ω idx ξ u)‖ ^ 2 := by
        simp_rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
      rw [hpull]; rw [hg0_sq_eq] at hsum_u
      have hm := mul_le_mul_of_nonneg_left hsum_u (sq_nonneg (torusSpatialWeight H.L i j))
      have hmul2 : ∀ w a b : ℝ, w * (2 * a + 2 * b) = 2 * (w * a) + 2 * (w * b) := fun _ _ _ => by ring
      simp only [Nat.cast_ofNat] at hm
      rw [hmul2] at hm
      refine hm.trans ((add_le_add (mul_le_mul_of_nonneg_left (hid_wtd hact) (by norm_num)) (mul_le_mul_of_nonneg_left hrem_sq (by norm_num))).trans ?_)
      unfold constVarP; dsimp only
      have hnn0 : 0 ≤ 4 * P.C_A ^ 2 * (28 * (2 * A_pass) ^ 4 + (2 * A_pass) ^ 2 * (8 * A_pass / (3 * P.c_r))) * T.t ^ (Freedman.betaPar / 3) := by positivity
      exact (le_add_of_nonneg_left hnn0).trans_eq (by ring)
    · have hact' : ¬(i ∈ (runTilePrefix T st0 initSign A_pass k ω).curSt.activeSet ∨ j ∈ (runTilePrefix T st0 initSign A_pass k ω).curSt.activeSet) := hact
      have h0 : ∀ idx ξ u, Δw (stepOverride T st0 initSign A_pass k hk ω idx ξ u) = 0 := fun idx ξ u => by
        have hdec := stepTileExec_step_decomp st0 initSign hk ω hstop hpre hsm idx ξ u
        have hpref := (runTilePrefix_stepOverride_eq T st0 initSign A_pass hk ω idx ξ u).1
        dsimp only [Δw]; rw [hpref, hdec.2.2.2.2.2.2.2.2.2 i j]; simp [hact']
      simp_rw [h0, norm_zero, zero_pow two_ne_zero, mul_zero, Finset.sum_const_zero, mul_zero, Finset.sum_const_zero]
      exact mul_nonneg (constP_pos B_cap hpre.hC_ge1 hpre.hA_ge1 T.hC_tile_ge1 hcr P.hcr_le hcA P.hcA_le).2.2.le (Real.rpow_nonneg ht0.le _)

/-- Deterministic close-reversal omission bound `< A_pass / 8` for BOTH `recPassUnw - recPassUnwFar`
and `recPassWtd - recPassWtdFar`. -/
private lemma step_passive_close_omission_le {A_pass C_pre : ℝ} {B_cap : ℕ} {T : TileConfig P H s l}
    (st0 : GlobalStageState H.L) (initSign : Torus3D H.L → Bool)
    (hB : T.B_cap ≤ B_cap) (hC_ge1 : 1 ≤ C_pre) (hA_ge1 : 1 ≤ A_pass)
    (hpre_all : ∀ k < T.numSlots, ∀ ω, (runTilePrefix T st0 initSign A_pass k ω).stopped = false →
      TilePrestateCond P H T A_pass C_pre (runTilePrefix T st0 initSign A_pass k ω))
    (hsm : TileStepSmallParams P H T C_pre)
    (hneum_pass : 2 * A_pass * ((B_cap : ℝ) * (2 * H.lam + (C_pre + P.C_r) * Real.sqrt T.t) +
      (5 * ((B_cap + 1 : ℕ) : ℝ)) ^ 3 * T.t ^ (-(3 * Freedman.uPar)) * (C_pre + 1 + P.C_r) * Real.sqrt T.t) ≤ 1 / 2)
    (hclose_small : 16 * ((B_cap + 1 : ℕ) : ℝ) * (3 : ℝ) ^ Freedman.betaPar * A_pass ^ 2 *
      ((B_cap : ℝ) * (2 * H.lam + (C_pre + P.C_r) * Real.sqrt T.t) +
        (5 * ((B_cap + 1 : ℕ) : ℝ)) ^ 3 * T.t ^ (-(3 * Freedman.uPar)) * (C_pre + 1 + P.C_r) * Real.sqrt T.t) < A_pass / 8)
    {i j : Torus3D H.L} (hi : i ∈ T.K_0) (hj : j ∈ T.K_0) {k : ℕ} (hk : k ≤ T.numSlots) (ω : TileOmega P H T) :
    ‖(runTilePrefix T st0 initSign A_pass k ω).recPassUnw i j - (runTilePrefix T st0 initSign A_pass k ω).recPassUnwFar i j‖ < A_pass / 8 ∧
    ‖(runTilePrefix T st0 initSign A_pass k ω).recPassWtd i j - (runTilePrefix T st0 initSign A_pass k ω).recPassWtdFar i j‖ < A_pass / 8 := by
  classical
  have ht0 := T.t_pos
  have hA0 : 0 < A_pass := lt_of_lt_of_le zero_lt_one hA_ge1
  have hC0 : 0 < C_pre := lt_of_lt_of_le zero_lt_one hC_ge1
  have hCr : 0 < P.C_r := lt_of_lt_of_le P.hcr_pos P.hcr_le
  have hlam_nn : 0 ≤ H.lam := Real.sqrt_nonneg _
  set D_casc := (B_cap : ℝ) * (2 * H.lam + (C_pre + P.C_r) * Real.sqrt T.t) +
    (5 * ((B_cap + 1 : ℕ) : ℝ)) ^ 3 * T.t ^ (-(3 * Freedman.uPar)) * (C_pre + 1 + P.C_r) * Real.sqrt T.t
  have hD_nn : 0 ≤ D_casc := by
    have : 0 ≤ H.lam := Real.sqrt_nonneg _
    have hC0 : 0 < C_pre := by linarith
    have hCr : 0 < P.C_r := lt_of_lt_of_le P.hcr_pos P.hcr_le; positivity
  let diffU : ℕ → ℂ := fun r =>
    ((runTilePrefix T st0 initSign A_pass (r + 1) ω).recPassUnw i j - (runTilePrefix T st0 initSign A_pass r ω).recPassUnw i j) -
    ((runTilePrefix T st0 initSign A_pass (r + 1) ω).recPassUnwFar i j - (runTilePrefix T st0 initSign A_pass r ω).recPassUnwFar i j)
  let diffW : ℕ → ℂ := fun r =>
    ((runTilePrefix T st0 initSign A_pass (r + 1) ω).recPassWtd i j - (runTilePrefix T st0 initSign A_pass r ω).recPassWtd i j) -
    ((runTilePrefix T st0 initSign A_pass (r + 1) ω).recPassWtdFar i j - (runTilePrefix T st0 initSign A_pass r ω).recPassWtdFar i j)
  have htele : ∀ n, (runTilePrefix T st0 initSign A_pass n ω).recPassUnw i j - (runTilePrefix T st0 initSign A_pass n ω).recPassUnwFar i j =
        ∑ r ∈ Finset.range n, diffU r ∧
      (runTilePrefix T st0 initSign A_pass n ω).recPassWtd i j - (runTilePrefix T st0 initSign A_pass n ω).recPassWtdFar i j =
        ∑ r ∈ Finset.range n, diffW r := fun n => by
    induction n with
    | zero => simp [runTilePrefix, initTileExecState]
    | succ m ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ, ← ih.1, ← ih.2]
      dsimp only [diffU, diffW]; exact ⟨by ring, by ring⟩
  have hstep_bd : ∀ r ∈ Finset.range k,
      (¬isCloseCascadeStep T st0 initSign A_pass ω i j r → diffU r = 0 ∧ diffW r = 0) ∧
      (isCloseCascadeStep T st0 initSign A_pass ω i j r →
        ‖diffU r‖ ≤ 8 * (3 : ℝ) ^ Freedman.betaPar * A_pass ^ 2 * D_casc ∧
        ‖diffW r‖ ≤ 8 * (3 : ℝ) ^ Freedman.betaPar * A_pass ^ 2 * D_casc) := fun r hr => by
    have hr_lt : r < T.numSlots := lt_of_lt_of_le (Finset.mem_range.mp hr) hk
    set st := runTilePrefix T st0 initSign A_pass r ω
    have hidx : st.stepIdx = r := runTilePrefix_stepIdx T st0 initSign A_pass r ω
    have hdiffU_st : diffU r = ((stepTileExec T A_pass ω st).recPassUnw i j - st.recPassUnw i j) -
        ((stepTileExec T A_pass ω st).recPassUnwFar i j - st.recPassUnwFar i j) := rfl
    have hdiffW_st : diffW r = ((stepTileExec T A_pass ω st).recPassWtd i j - st.recPassWtd i j) -
        ((stepTileExec T A_pass ω st).recPassWtdFar i j - st.recPassWtdFar i j) := rfl
    cases hstop : st.stopped
    · have hpre := hpre_all r hr_lt ω hstop
      have hlen : st.remSlots.length = T.numSlots - r := (runTilePrefix_remSlots_invariants T st0 initSign A_pass r ω).1 hstop hr_lt.le
      have hk_st : st.stepIdx < T.numSlots := hidx ▸ hr_lt
      have hrem_lt : (omegaLehmer T ω ⟨st.stepIdx, hk_st⟩).val < st.remSlots.length := by
        rw [hlen, ← hidx]; exact (omegaLehmer T ω ⟨st.stepIdx, hk_st⟩).isLt
      set x := st.remSlots[(omegaLehmer T ω ⟨st.stepIdx, hk_st⟩).val]'hrem_lt
      have hsame_when_not_close : ∀ (hnc : ¬((st.curSt.site x).kind ≠ .terminal ∧ ¬((st.curSt.site x).kind = .auxiliary ∨ T.allAux = true) ∧
          T.isLate = true ∧ 1 ≤ s ∧ omegaNextFlip T ω x = true ∧
          (bfsCascade T.B_cap T.R0 (st.curSt.activeSet \ st.curSt.pendingSet) st.savedSign (omegaFinalSign T st.savedSign ω) x).aborted = false ∧
          (10 * ResetGeom.torusLinfDist H.L i x ≤ T.Ralarm ∨ 10 * ResetGeom.torusLinfDist H.L j x ≤ T.Ralarm))),
          diffU r = 0 ∧ diffW r = 0 := fun hnc => by
        rw [hdiffU_st, hdiffW_st]; dsimp only [stepTileExec]
        rw [dite_eq_left hk_st, ite_eq_right (by rw [hstop]; decide), dite_eq_left hrem_lt]
        have hx_def : st.remSlots[(omegaLehmer T ω ⟨st.stepIdx, hk_st⟩).val]'hrem_lt = x := rfl
        rw [hx_def]
        by_cases hterm : (st.curSt.site x).kind = .terminal
        · rw [ite_eq_left hterm]; simp only [sub_self, and_self]
        · rw [ite_eq_right hterm]
          by_cases haux : (st.curSt.site x).kind = .auxiliary ∨ T.allAux = true
          · rw [ite_eq_left haux]; simp only [advanceTileRecords, ↓reduceIte, true_and, add_sub_cancel_left, sub_self, and_self]
          · rw [ite_eq_right haux]
            by_cases hrev : T.isLate = true ∧ 1 ≤ s ∧ omegaNextFlip T ω x = true
            · rw [ite_eq_left hrev]
              set cs := bfsCascade T.B_cap T.R0 (st.curSt.activeSet \ st.curSt.pendingSet) st.savedSign (omegaFinalSign T st.savedSign ω) x
              cases hab : cs.aborted
              · have hfar : T.Ralarm < 10 * ResetGeom.torusLinfDist H.L i x ∧ T.Ralarm < 10 * ResetGeom.torusLinfDist H.L j x := by
                  by_contra hnot; push Not at hnot
                  have hor : 10 * ResetGeom.torusLinfDist H.L i x ≤ T.Ralarm ∨ 10 * ResetGeom.torusLinfDist H.L j x ≤ T.Ralarm := by
                    by_cases h1 : 10 * ResetGeom.torusLinfDist H.L i x ≤ T.Ralarm
                    · exact Or.inl h1
                    · exact Or.inr (hnot (lt_of_not_ge h1))
                  exact hnc ⟨hterm, haux, hrev.1, hrev.2.1, hrev.2.2, hab, hor⟩
                simp only [Bool.false_eq_true, ↓reduceIte, advanceTileRecords, hfar.1, hfar.2, and_self, decide_true, true_and, add_sub_cancel_left, sub_self]
              · simp only [↓reduceIte, sub_self, and_self]
            · rw [ite_eq_right hrev]; simp only [advanceTileRecords, ↓reduceIte, true_and, add_sub_cancel_left, sub_self, and_self]
      refine ⟨fun hnc => hsame_when_not_close fun hc => hnc ⟨hk_st, hrem_lt, hstop, hc⟩, fun hc => ?_⟩
      rcases hc with ⟨hk', hrem', _, hterm, haux, hlate, hs1, hnf, hab, hclose_dist⟩
      have hx_eq : st.remSlots[(omegaLehmer T ω ⟨st.stepIdx, hk'⟩).val]'hrem' = x := rfl
      rw [hx_eq] at hterm haux hnf hab hclose_dist
      have hx_rem : x ∈ st.remSlots := List.getElem_mem _
      have hx_act : x ∈ st.curSt.activeSet := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hterm⟩
      have hx_coup : (st.curSt.site x).kind = .coupled := by
        cases hk'' : (st.curSt.site x).kind with | coupled => rfl | auxiliary => exact absurd (Or.inl hk'') haux | terminal => exact absurd hk'' hterm
      have hx_tile : x ∈ T.Q_tile := List.mem_toFinset.mpr ((runTilePrefix_structural_invariants T st0 initSign A_pass r ω).1 x hx_rem)
      set finSign := omegaFinalSign T st.savedSign ω
      set cs := bfsCascade T.B_cap T.R0 (st.curSt.activeSet \ st.curSt.pendingSet) st.savedSign finSign x
      set dZ : Torus3D H.L → ℂ := fun z => if z ∈ cs.queried then ((P.σ * Anderson3D.signVal (finSign z) : ℝ) : ℂ) - tilePhysDiag T st z else 0
      have hdet := tile_cascade_det_bounds hpre hsm.ht_small hsm.ht_U hsm.hlam_r hsm.hneum_casc hsm.hneum_ord hx_rem hx_act hx_coup finSign
      have hdet_na := hdet.2.2.2.1 hab
      have hbase := bfsCascade_invariants T.B_cap T.R0 (by have := T.hB_ge; omega) (st.curSt.activeSet \ st.curSt.pendingSet) st.savedSign finSign x
      have hZ_K0 : ∀ z ∈ cs.queried, z ∈ T.K_0 := fun z hz => (T.hU_cascade_closed x hx_tile z (hbase.2.1 z hz)).2
      let G_trunc : Matrix (Torus3D H.L) (Torus3D H.L) ℂ := fun a b =>
        if a ∈ T.K_0 ∧ b ∈ T.K_0 ∧ (a ∈ st.curSt.activeSet ∨ b ∈ st.curSt.activeSet) then st.fullG a b else 0
      have hGt_wtd : ∀ a b, torusSpatialWeight H.L a b * ‖G_trunc a b‖ ≤ 2 * A_pass := fun a b => by
        dsimp only [G_trunc]; split_ifs with h
        · exact hpre.hG_pass_wtd a h.1 b h.2.1 h.2.2
        · rw [norm_zero, mul_zero]; positivity
      have hD_le : ∑ z : {z // z ∈ cs.queried}, ‖dZ z.1‖ ≤ D_casc := by
        have hB_le : (T.B_cap : ℝ) ≤ (B_cap : ℝ) := by exact_mod_cast hB
        have hB1 : ((T.B_cap + 1 : ℕ) : ℝ) ≤ ((B_cap + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ hB
        have hm_le : (((2 * ((T.B_cap + 1) * T.R0) + 1) ^ 3 : ℕ) : ℝ) ≤ (5 * ((B_cap + 1 : ℕ) : ℝ)) ^ 3 * T.t ^ (-(3 * Freedman.uPar)) :=
          (m_ball_rpow_le T).trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (by push_cast at hB1 ⊢; linarith) 3) (Real.rpow_nonneg ht0.le _))
        refine hdet_na.1.trans (add_le_add (mul_le_mul_of_nonneg_right hB_le (by positivity)) ?_)
        calc _ ≤ ((5 * ((B_cap + 1 : ℕ) : ℝ)) ^ 3 * T.t ^ (-(3 * Freedman.uPar))) * (C_pre + 1 + P.C_r) * Real.sqrt T.t :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hm_le (by positivity)) (Real.sqrt_nonneg _)
          _ = _ := by ring
      have hpcl := passive_close_reversal_jump_le G_trunc cs.queried dZ hA0 (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
        hGt_wtd hD_le ((mul_le_mul_of_nonneg_left hD_le (by positivity)).trans hneum_pass) i j
      have hdiff_G : woodburyUpdateRes st.fullG cs.queried dZ i j - st.fullG i j = woodburyUpdateRes G_trunc cs.queried dZ i j - G_trunc i j := by
        unfold woodburyUpdateRes
        have h1 : (fun a b : {z // z ∈ cs.queried} => st.fullG a.1 b.1) = (fun a b : {z // z ∈ cs.queried} => G_trunc a.1 b.1) := by
          ext a b; dsimp only [G_trunc]; rw [ite_eq_left ⟨hZ_K0 a.1 a.2, hZ_K0 b.1 b.2, Or.inl (hdet.1 a.2)⟩]
        simp only [sub_sub_cancel_left, neg_inj]; rw [h1]
        exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by
          dsimp only [G_trunc]
          rw [ite_eq_left ⟨hi, hZ_K0 a.1 a.2, Or.inr (hdet.1 a.2)⟩, ite_eq_left ⟨hZ_K0 b.1 b.2, hj, Or.inl (hdet.1 b.2)⟩]
      have hfar_f : decide (T.Ralarm < 10 * ResetGeom.torusLinfDist H.L i x ∧ T.Ralarm < 10 * ResetGeom.torusLinfDist H.L j x) = false := by
        rw [decide_eq_false_iff_not]; rcases hclose_dist with h1 | h2 <;> omega
      have hdu_eq : diffU r = woodburyUpdateRes st.fullG cs.queried dZ i j - st.fullG i j ∧
          diffW r = if i ∈ st.curSt.activeSet ∨ j ∈ st.curSt.activeSet then
            (torusSpatialWeight H.L i j : ℂ) * (woodburyUpdateRes st.fullG cs.queried dZ i j - st.fullG i j) else 0 := by
        have hterm' : (st.curSt.site x).kind ≠ .terminal := hterm
        have haux' : ¬((st.curSt.site x).kind = .auxiliary ∨ T.allAux = true) := haux
        have hrev' : T.isLate = true ∧ 1 ≤ s ∧ omegaNextFlip T ω x = true := ⟨hlate, hs1, hnf⟩
        have hab_nt : (bfsCascade T.B_cap T.R0 (st.curSt.activeSet \ st.curSt.pendingSet) st.savedSign (omegaFinalSign T st.savedSign ω) x).aborted ≠ true := by
          change cs.aborted ≠ true; rw [hab]; decide
        have hx_def : st.remSlots[(omegaLehmer T ω ⟨st.stepIdx, hk_st⟩).val]'hrem_lt = x := rfl
        rw [hdiffU_st, hdiffW_st]; dsimp only [stepTileExec]
        rw [dite_eq_left hk_st, ite_eq_right (by rw [hstop]; decide), dite_eq_left hrem_lt, hx_def,
          ite_eq_right hterm', ite_eq_right haux', ite_eq_left hrev', ite_eq_right hab_nt]
        simp only [advanceTileRecords, hfar_f, Bool.false_eq_true, false_and, ↓reduceIte, add_sub_cancel_left, sub_zero]
        exact ⟨rfl, rfl⟩
      have h3ge1 : (1 : ℝ) ≤ (3 : ℝ) ^ Freedman.betaPar := Real.one_le_rpow (by norm_num) (by unfold Freedman.betaPar; norm_num)
      refine ⟨?_, ?_⟩
      · rw [hdu_eq.1, hdiff_G]
        calc _ ≤ (2 * A_pass) ^ 2 * (D_casc / (1 - 1 / 2)) := hpcl.1
          _ = 8 * A_pass ^ 2 * D_casc := by ring
          _ ≤ 8 * (3 : ℝ) ^ Freedman.betaPar * A_pass ^ 2 * D_casc := by nlinarith [mul_nonneg (sq_nonneg A_pass) hD_nn]
      · rw [hdu_eq.2, hdiff_G]; split_ifs
        · rw [norm_mul, Complex.norm_of_nonneg (torusSpatialWeight_pos H.L i j).le]
          exact hpcl.2.trans_eq (by ring)
        · rw [norm_zero]; positivity
    · refine ⟨fun _ => ?_, fun hc => by rcases hc with ⟨_, _, hns, _⟩; exact Bool.noConfusion (hstop.symm.trans hns)⟩
      rw [hdiffU_st, hdiffW_st]
      have hz := stepTileExec_stopped_increments_zero T A_pass ω st hstop
      rw [hz.2.2.2.2.2.2.2.1, hz.2.2.2.2.2.2.2.2.1, hz.2.2.2.2.2.2.2.2.2.1, hz.2.2.2.2.2.2.2.2.2.2]
      simp only [sub_self, and_self]
  have hcnt := runTilePrefix_close_reversal_count_le T st0 initSign A_pass k ω i j
    (fun r hr hs => (hpre_all r hr ω hs).hmarks_alarm)
  have hcntR : (((Finset.range k).filter (isCloseCascadeStep T st0 initSign A_pass ω i j)).card : ℝ) ≤ 2 * ((B_cap + 1 : ℕ) : ℝ) := by
    exact_mod_cast hcnt.trans (Nat.mul_le_mul_left 2 (Nat.succ_le_succ hB))
  have hclose_sum : ∀ f : ℕ → ℂ, (∀ r ∈ Finset.range k, ¬isCloseCascadeStep T st0 initSign A_pass ω i j r → f r = 0) →
      (∀ r ∈ Finset.range k, isCloseCascadeStep T st0 initSign A_pass ω i j r → ‖f r‖ ≤ 8 * (3 : ℝ) ^ Freedman.betaPar * A_pass ^ 2 * D_casc) →
      ‖∑ r ∈ Finset.range k, f r‖ < A_pass / 8 := fun f hf0 hfbd => by
    have heq : ∑ r ∈ Finset.range k, f r = ∑ r ∈ (Finset.range k).filter (isCloseCascadeStep T st0 initSign A_pass ω i j), f r := by
      symm; rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun r hr => ?_
      by_cases hc : isCloseCascadeStep T st0 initSign A_pass ω i j r
      · simp [hc]
      · simp [hc, hf0 r hr hc]
    rw [heq]
    calc ‖∑ r ∈ (Finset.range k).filter (isCloseCascadeStep T st0 initSign A_pass ω i j), f r‖
        ≤ ∑ r ∈ (Finset.range k).filter (isCloseCascadeStep T st0 initSign A_pass ω i j), ‖f r‖ := norm_sum_le _ _
      _ ≤ (((Finset.range k).filter (isCloseCascadeStep T st0 initSign A_pass ω i j)).card : ℝ) * (8 * (3 : ℝ) ^ Freedman.betaPar * A_pass ^ 2 * D_casc) :=
          (Finset.sum_le_sum fun r hr => hfbd r (Finset.mem_filter.mp hr).1 (Finset.mem_filter.mp hr).2).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul])
      _ ≤ (2 * ((B_cap + 1 : ℕ) : ℝ)) * (8 * (3 : ℝ) ^ Freedman.betaPar * A_pass ^ 2 * D_casc) := mul_le_mul_of_nonneg_right hcntR (by positivity)
      _ = 16 * ((B_cap + 1 : ℕ) : ℝ) * (3 : ℝ) ^ Freedman.betaPar * A_pass ^ 2 * D_casc := by ring
      _ < A_pass / 8 := hclose_small
  rw [(htele k).1, (htele k).2]
  exact ⟨hclose_sum diffU (fun r hr h => ((hstep_bd r hr).1 h).1) (fun r hr h => ((hstep_bd r hr).2 h).1),
    hclose_sum diffW (fun r hr h => ((hstep_bd r hr).1 h).2) (fun r hr h => ((hstep_bd r hr).2 h).2)⟩

/-- **Channel 4 (Passive `K_0 × K_0` Probes) One-Step Far Martingale & Close-Reversal Omission Theorem**:
discharges BOTH clauses of `TileChannelStepBounds.hPass` directly from `TilePrestateCond`. -/
theorem step_passive_far_and_close_moments {A_pass C_pre C_tile : ℝ} {B_cap : ℕ} {T : TileConfig P H s l}
    (st0 : GlobalStageState H.L) (initSign : Torus3D H.L → Bool)
    (hB : T.B_cap ≤ B_cap) (hCt : T.C_tile = C_tile) (hC_ge1 : 1 ≤ C_pre) (hA_ge1 : 1 ≤ A_pass) (hCt_ge1 : 1 ≤ C_tile)
    (hpre_all : ∀ k < T.numSlots, ∀ ω, (runTilePrefix T st0 initSign A_pass k ω).stopped = false →
      TilePrestateCond P H T A_pass C_pre (runTilePrefix T st0 initSign A_pass k ω))
    (hfar_all : ∀ k < T.numSlots, ∀ ω, (runTilePrefix T st0 initSign A_pass k ω).stopped = false →
      let st := runTilePrefix T st0 initSign A_pass k ω
      ∀ i ∈ st.curSt.activeSet,
        ∑ x ∈ st.curSt.activeSet.filter (fun x => T.t ^ (-3 : ℝ) < (ResetGeom.torusLinfDist H.L i x : ℝ)),
          (torusSpatialWeight H.L i x) ^ 2 * ‖tilePhysH T st i x‖ ^ 2 ≤ P.C_A ^ 2 * T.t ^ 4)
    (hsm : TileStepSmallParams P H T C_pre)
    (hR0_alarm : ((B_cap + 1 : ℕ) : ℝ) * (T.R0 : ℝ) ≤ (1 / 20 : ℝ) * (T.Ralarm : ℝ))
    (hneum_pass : 2 * A_pass * ((B_cap : ℝ) * (2 * H.lam + (C_pre + P.C_r) * Real.sqrt T.t) +
      (5 * ((B_cap + 1 : ℕ) : ℝ)) ^ 3 * T.t ^ (-(3 * Freedman.uPar)) * (C_pre + 1 + P.C_r) * Real.sqrt T.t) ≤ 1 / 2)
    (hclose_small : 16 * ((B_cap + 1 : ℕ) : ℝ) * (3 : ℝ) ^ Freedman.betaPar * A_pass ^ 2 *
      ((B_cap : ℝ) * (2 * H.lam + (C_pre + P.C_r) * Real.sqrt T.t) +
        (5 * ((B_cap + 1 : ℕ) : ℝ)) ^ 3 * T.t ^ (-(3 * Freedman.uPar)) * (C_pre + 1 + P.C_r) * Real.sqrt T.t) < A_pass / 8) :
    let C_mP := constMeanP B_cap C_pre A_pass C_tile P.c_r P.C_r P.c_A P.C_A
    let C_vP := constVarP B_cap C_pre A_pass C_tile P.c_r P.C_r P.c_A P.C_A
    let C_bP := 2 * constJumpP C_pre A_pass P.C_r P.c_A P.C_A
    (0 < C_mP ∧ 0 < C_vP ∧ 0 < C_bP) ∧
    (∀ i ∈ T.K_0, ∀ j ∈ T.K_0, ∀ k < T.numSlots,
      let Δu := fun ω => (runTilePrefix T st0 initSign A_pass (k + 1) ω).recPassUnwFar i j -
        (runTilePrefix T st0 initSign A_pass k ω).recPassUnwFar i j
      let μu := finCondExp (tileP T) (prefixTranscript T st0 initSign A_pass k) Δu
      let Δw := fun ω => (runTilePrefix T st0 initSign A_pass (k + 1) ω).recPassWtdFar i j -
        (runTilePrefix T st0 initSign A_pass k ω).recPassWtdFar i j
      let μw := finCondExp (tileP T) (prefixTranscript T st0 initSign A_pass k) Δw
      (∀ ω, ‖μu ω‖ ≤ C_mP * T.t ^ Freedman.aStarPar / ((T.numSlots - k : ℕ) : ℝ)) ∧
      (∀ ω, ‖Δu ω - μu ω‖ ≤ C_bP * T.t ^ (Freedman.betaPar / 1000)) ∧
      (∀ ω, finCondExp (tileP T) (prefixTranscript T st0 initSign A_pass k) (fun ω' => ‖Δu ω'‖ ^ 2) ω ≤
        C_vP * T.t ^ (Freedman.betaPar / 3) / ((T.numSlots - k : ℕ) : ℝ)) ∧
      (∀ ω, ‖μw ω‖ ≤ C_mP * T.t ^ Freedman.aStarPar / ((T.numSlots - k : ℕ) : ℝ)) ∧
      (∀ ω, ‖Δw ω - μw ω‖ ≤ C_bP * T.t ^ (Freedman.betaPar / 1000)) ∧
      (∀ ω, finCondExp (tileP T) (prefixTranscript T st0 initSign A_pass k) (fun ω' => ‖Δw ω'‖ ^ 2) ω ≤
        C_vP * T.t ^ (Freedman.betaPar / 3) / ((T.numSlots - k : ℕ) : ℝ))) ∧
    (∀ i ∈ T.K_0, ∀ j ∈ T.K_0, ∀ k ≤ T.numSlots, ∀ ω,
      ‖(runTilePrefix T st0 initSign A_pass k ω).recPassUnw i j -
        (runTilePrefix T st0 initSign A_pass k ω).recPassUnwFar i j‖ < A_pass / 8 ∧
      ‖(runTilePrefix T st0 initSign A_pass k ω).recPassWtd i j -
        (runTilePrefix T st0 initSign A_pass k ω).recPassWtdFar i j‖ < A_pass / 8) := by
  intro C_mP C_vP C_bP
  have ht0 := T.t_pos
  have hcp := constP_pos B_cap hC_ge1 hA_ge1 hCt_ge1 P.hcr_pos P.hcr_le P.hcA_pos P.hcA_le
  have hpos : 0 < C_mP ∧ 0 < C_vP ∧ 0 < C_bP := ⟨hcp.2.1, hcp.2.2, by dsimp only [C_bP]; linarith [hcp.1]⟩
  refine ⟨hpos, fun i hi j hj k hk => ?_, fun i hi j hj k hk ω =>
    step_passive_close_omission_le st0 initSign hB hC_ge1 hA_ge1 hpre_all hsm hneum_pass hclose_small hi hj hk ω⟩
  intro Δu μu Δw μw
  have hzu : ∀ ω, (runTilePrefix T st0 initSign A_pass k ω).stopped = true → Δu ω = 0 := fun ω hs => by
    change (stepTileExec T A_pass ω (runTilePrefix T st0 initSign A_pass k ω)).recPassUnwFar i j - _ = 0
    rw [(stepTileExec_stopped_increments_zero T A_pass ω _ hs).2.2.2.2.2.2.2.2.2.1, sub_self]
  have hzw : ∀ ω, (runTilePrefix T st0 initSign A_pass k ω).stopped = true → Δw ω = 0 := fun ω hs => by
    change (stepTileExec T A_pass ω (runTilePrefix T st0 initSign A_pass k ω)).recPassWtdFar i j - _ = 0
    rw [(stepTileExec_stopped_increments_zero T A_pass ω _ hs).2.2.2.2.2.2.2.2.2.2, sub_self]
  refine ⟨fun ω => (tile_condExp_norm_le_of_sum T st0 initSign A_pass k hk Δu (fun _ => C_mP * T.t ^ Freedman.aStarPar)
      (fun _ => mul_nonneg hpos.1.le (Real.rpow_nonneg ht0.le _)) hzu
      (fun ω' hs => (step_passive_far_mean_sum_le st0 initSign hk hB hi hj ω' hs (hpre_all k hk ω' hs) (hfar_all k hk ω' hs) hsm).1.trans (mul_le_mul_of_nonneg_right (constP_mono_C_tile B_cap hC_ge1 hA_ge1 T.hC_tile_ge1 hCt.le P.hcr_pos P.hcr_le P.hcA_pos P.hcA_le).1 (Real.rpow_nonneg ht0.le _))) ω).trans (by
        split_ifs
        · exact div_nonneg (mul_nonneg hpos.1.le (Real.rpow_nonneg ht0.le _)) (Nat.cast_nonneg _)
        · exact le_rfl),
    fun ω => by
      have h1 := (finCondExp_norm_le_of_pointwise (tileP T) (prefixTranscript T st0 initSign A_pass k) Δu
        (mul_nonneg hcp.1.le (Real.rpow_nonneg ht0.le _))
        (fun ω' => (step_passive_far_jump_le st0 initSign hk hB hC_ge1 hA_ge1 (hpre_all k hk) hsm hR0_alarm hneum_pass hi hj ω').1) ω).2
      dsimp only [C_bP]; linarith,
    fun ω => by
      have hv : ‖finCondExp (tileP T) (prefixTranscript T st0 initSign A_pass k) (fun ω' => ‖Δu ω'‖ ^ 2) ω‖ ≤
          C_vP * T.t ^ (Freedman.betaPar / 3) / ((T.numSlots - k : ℕ) : ℝ) :=
        (tile_condExp_norm_le_of_sum T st0 initSign A_pass k hk (fun ω' => ‖Δu ω'‖ ^ 2)
          (fun _ => C_vP * T.t ^ (Freedman.betaPar / 3)) (fun _ => mul_nonneg hpos.2.1.le (Real.rpow_nonneg ht0.le _))
          (fun ω' hs => by rw [hzu ω' hs, norm_zero, zero_pow two_ne_zero])
          (fun ω' hs => (step_passive_far_var_sum_le st0 initSign hk hB hi hj ω' hs (hpre_all k hk ω' hs) (hfar_all k hk ω' hs) hsm).1.trans (mul_le_mul_of_nonneg_right (constP_mono_C_tile B_cap hC_ge1 hA_ge1 T.hC_tile_ge1 hCt.le P.hcr_pos P.hcr_le P.hcA_pos P.hcA_le).2 (Real.rpow_nonneg ht0.le _))) ω).trans (by
            split_ifs
            · exact div_nonneg (mul_nonneg hpos.2.1.le (Real.rpow_nonneg ht0.le _)) (Nat.cast_nonneg _)
            · exact le_rfl)
      exact (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hv),
    fun ω => (tile_condExp_norm_le_of_sum T st0 initSign A_pass k hk Δw (fun _ => C_mP * T.t ^ Freedman.aStarPar)
      (fun _ => mul_nonneg hpos.1.le (Real.rpow_nonneg ht0.le _)) hzw
      (fun ω' hs => (step_passive_far_mean_sum_le st0 initSign hk hB hi hj ω' hs (hpre_all k hk ω' hs) (hfar_all k hk ω' hs) hsm).2.trans (mul_le_mul_of_nonneg_right (constP_mono_C_tile B_cap hC_ge1 hA_ge1 T.hC_tile_ge1 hCt.le P.hcr_pos P.hcr_le P.hcA_pos P.hcA_le).1 (Real.rpow_nonneg ht0.le _))) ω).trans (by
        split_ifs
        · exact div_nonneg (mul_nonneg hpos.1.le (Real.rpow_nonneg ht0.le _)) (Nat.cast_nonneg _)
        · exact le_rfl),
    fun ω => by
      have h1 := (finCondExp_norm_le_of_pointwise (tileP T) (prefixTranscript T st0 initSign A_pass k) Δw
        (mul_nonneg hcp.1.le (Real.rpow_nonneg ht0.le _))
        (fun ω' => (step_passive_far_jump_le st0 initSign hk hB hC_ge1 hA_ge1 (hpre_all k hk) hsm hR0_alarm hneum_pass hi hj ω').2) ω).2
      dsimp only [C_bP]; linarith,
    fun ω => by
      have hv : ‖finCondExp (tileP T) (prefixTranscript T st0 initSign A_pass k) (fun ω' => ‖Δw ω'‖ ^ 2) ω‖ ≤
          C_vP * T.t ^ (Freedman.betaPar / 3) / ((T.numSlots - k : ℕ) : ℝ) :=
        (tile_condExp_norm_le_of_sum T st0 initSign A_pass k hk (fun ω' => ‖Δw ω'‖ ^ 2)
          (fun _ => C_vP * T.t ^ (Freedman.betaPar / 3)) (fun _ => mul_nonneg hpos.2.1.le (Real.rpow_nonneg ht0.le _))
          (fun ω' hs => by rw [hzw ω' hs, norm_zero, zero_pow two_ne_zero])
          (fun ω' hs => (step_passive_far_var_sum_le st0 initSign hk hB hi hj ω' hs (hpre_all k hk ω' hs) (hfar_all k hk ω' hs) hsm).2.trans (mul_le_mul_of_nonneg_right (constP_mono_C_tile B_cap hC_ge1 hA_ge1 T.hC_tile_ge1 hCt.le P.hcr_pos P.hcr_le P.hcA_pos P.hcA_le).2 (Real.rpow_nonneg ht0.le _))) ω).trans (by
            split_ifs
            · exact div_nonneg (mul_nonneg hpos.2.1.le (Real.rpow_nonneg ht0.le _)) (Nat.cast_nonneg _)
            · exact le_rfl)
      exact (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hv)⟩

end PassiveChannel

/-!
================================================================================
## Section 7: Master Scalar & Passive Channel Export (`tile_scalar_channels_of_prestate`)
================================================================================
-/

section MasterScalarChannels

private lemma rpow_le_of_le_threshold {t c α ε : ℝ} (ht0 : 0 < t) (hα : 0 < α) (hc : 0 < c) (hε : 0 < ε)
    (hle : t ≤ (ε / c) ^ (1 / α)) : c * t ^ α ≤ ε := by
  have h1 := Real.rpow_le_rpow ht0.le hle hα.le
  rw [← Real.rpow_mul (div_nonneg hε.le hc.le), one_div_mul_cancel hα.ne', Real.rpow_one] at h1
  exact (mul_le_mul_of_nonneg_left h1 hc.le).trans_eq (mul_div_cancel₀ ε hc.ne')

/-- Derives `TileStepSmallParams` and all 8 auxiliary small-scale thresholds from a single
explicit pair `(t_star, lam_star) > (0, 0)` depending ONLY on `(P, B_cap, C_pre, A_pass)`. -/
private lemma exists_tileStepSmallParams (P : ScaleParams) (B_cap : ℕ) (C_pre A_pass : ℝ)
    (hC_ge1 : 1 ≤ C_pre) (hA_ge1 : 1 ≤ A_pass) :
    ∃ t_star lam_star : ℝ, 0 < t_star ∧ 0 < lam_star ∧
      ∀ {H : HorizonConfig P} {s l : ℕ} (T : TileConfig P H s l),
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
        (∀ {st : TileExecState P H T}, TilePrestateCond P H T A_pass C_pre st →
          ∀ i ∈ st.curSt.activeSet,
            ∑ x ∈ st.curSt.activeSet.filter (fun x => T.t ^ (-3 : ℝ) < (ResetGeom.torusLinfDist H.L i x : ℝ)),
              (torusSpatialWeight H.L i x) ^ 2 * ‖tilePhysH T st i x‖ ^ 2 ≤ P.C_A ^ 2 * T.t ^ 4) := by
  have hC0 : 0 < C_pre := by linarith
  have hA0 : 0 < A_pass := by linarith
  have hcr := P.hcr_pos; have hcA := P.hcA_pos
  have hCr : 0 < P.C_r := lt_of_lt_of_le hcr P.hcr_le; have hCA : 0 < P.C_A := lt_of_lt_of_le hcA P.hcA_le
  have hB1 : (0 : ℝ) < ((B_cap + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos B_cap
  obtain ⟨t_exp, ht_exp_pos, ht_exp_half, hfar_exp⟩ := tilePrestate_exp_tail_h_sum_le hC_ge1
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
  refine ⟨t_star, lam_star, ht_star_pos, by positivity, fun {H s l} T hB ht_le hlam_le => ?_⟩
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

/-- **Master Scalar & Passive Channels Theorem**:
given any `(P : ScaleParams)` and `(B_cap, C_pre, A_pass, C_tile)`, exports explicit positive
constants `(C_mW, C_vW, C_bW, C_mU, C_vU, C_bU, C_mH, C_vH, C_bH, C_S0, C_errS, C_vS, C_bS, C_mP, C_vP, C_bP)`
and thresholds `(t_star, lam_star) > (0, 0)` with `C_S0 = C_pre` and `w`-uniform Gronwall drift
constant `C_wS := scalarCwS C_pre P.c_r P.C_r P.c_A P.C_A` (strictly independent of `P.w, P.q, B_cap, C_tile, A_pass, H.L`),
discharging ALL FIVE scalar & passive fields (`hW, hU, hH, hS, hPass`) of `TileChannelStepBounds`
directly from `TilePrestateCond` and the entering weighted-defect cap `hS_init`! -/
theorem tile_scalar_channels_of_prestate
    (P : ScaleParams) (B_cap : ℕ) (C_pre A_pass C_tile : ℝ)
    (hC_ge1 : 1 ≤ C_pre) (hA_ge1 : 1 ≤ A_pass) (hCt_ge1 : 1 ≤ C_tile) :
    ∃ (C_mW C_vW C_bW C_mU C_vU C_bU C_mH C_vH C_bH C_S0 C_errS C_vS C_bS C_mP C_vP C_bP t_star lam_star : ℝ),
      (0 < C_mW ∧ 0 < C_vW ∧ 0 < C_bW ∧
       0 < C_mU ∧ 0 < C_vU ∧ 0 < C_bU ∧
       0 < C_mH ∧ 0 < C_vH ∧ 0 < C_bH ∧
       1 ≤ C_S0 ∧ 0 < C_errS ∧ 0 < C_vS ∧ 0 < C_bS ∧
       0 < C_mP ∧ 0 < C_vP ∧ 0 < C_bP ∧
       0 < t_star ∧ 0 < lam_star) ∧
      C_S0 = C_pre ∧
      ∀ {H : HorizonConfig P} {s l : ℕ} (T : TileConfig P H s l)
        (st0 : GlobalStageState H.L) (initSign : Torus3D H.L → Bool),
        T.B_cap ≤ B_cap → T.C_tile = C_tile → T.t ≤ t_star → H.lam ≤ lam_star →
        (∀ k < T.numSlots, ∀ ω, (runTilePrefix T st0 initSign A_pass k ω).stopped = false →
          TilePrestateCond P H T A_pass C_pre (runTilePrefix T st0 initSign A_pass k ω)) →
        (∀ i ∈ T.Q_test, i ∈ (initTileExecState T st0 initSign).curSt.activeSet →
          TrialUpdates.weightedDefectS (tilePhysH T (initTileExecState T st0 initSign))
            (tileDiagU T (initTileExecState T st0 initSign)) i ≤ C_pre * T.M0) →
        -- Channel 1A: Physical off-diagonal `W`
        (∀ i ∈ T.Q_test, ∀ j ∈ T.Q_test, ∀ k < T.numSlots,
          let Δ := fun ω => (runTilePrefix T st0 initSign A_pass (k + 1) ω).recW i j -
            (runTilePrefix T st0 initSign A_pass k ω).recW i j
          let μ := finCondExp (tileP T) (prefixTranscript T st0 initSign A_pass k) Δ
          (∀ ω, ‖μ ω‖ ≤ C_mW * T.t ^ (2 * Freedman.sPar) / ((T.numSlots - k : ℕ) : ℝ)) ∧
          (∀ ω, ‖Δ ω - μ ω‖ ≤ C_bW * T.t ^ (100 * Freedman.sPar)) ∧
          (∀ ω, finCondExp (tileP T) (prefixTranscript T st0 initSign A_pass k) (fun ω' => ‖Δ ω'‖ ^ 2) ω ≤
            C_vW * T.t ^ (3 * Freedman.sPar) / ((T.numSlots - k : ℕ) : ℝ))) ∧
        -- Channel 1B: Physical diagonal defect `U`
        (∀ i ∈ T.Q_test, ∀ k < T.numSlots,
          let Δ := fun ω => (runTilePrefix T st0 initSign A_pass (k + 1) ω).recU i -
            (runTilePrefix T st0 initSign A_pass k ω).recU i
          let μ := finCondExp (tileP T) (prefixTranscript T st0 initSign A_pass k) Δ
          (∀ ω, ‖μ ω‖ ≤ C_mU * T.t ^ (2 * Freedman.sPar) / ((T.numSlots - k : ℕ) : ℝ)) ∧
          (∀ ω, ‖Δ ω - μ ω‖ ≤ C_bU * T.t ^ (100 * Freedman.sPar)) ∧
          (∀ ω, finCondExp (tileP T) (prefixTranscript T st0 initSign A_pass k) (fun ω' => ‖Δ ω'‖ ^ 2) ω ≤
            C_vU * T.t ^ (3 * Freedman.sPar) / ((T.numSlots - k : ℕ) : ℝ))) ∧
        -- Channel 2: Fourth-moment sum `H_i`
        (∀ i ∈ T.Q_test, ∀ k < T.numSlots,
          let Δ := fun ω => (runTilePrefix T st0 initSign A_pass (k + 1) ω).recH i -
            (runTilePrefix T st0 initSign A_pass k ω).recH i
          let μ := finCondExp (tileP T) (prefixTranscript T st0 initSign A_pass k) Δ
          (∀ ω, |μ ω| ≤ C_mH * T.t ^ Freedman.kPar * T.Hscale / ((T.numSlots - k : ℕ) : ℝ)) ∧
          (∀ ω, |Δ ω - μ ω| ≤ C_bH * T.t ^ (100 * Freedman.sPar) * T.Hscale) ∧
          (∀ ω, finCondExp (tileP T) (prefixTranscript T st0 initSign A_pass k) (fun ω' => (Δ ω') ^ 2) ω ≤
            C_vH * T.t ^ Freedman.kPar * T.Hscale ^ 2 / ((T.numSlots - k : ℕ) : ℝ))) ∧
        -- Channel 3: Running weighted defect `S_i` with `w`-uniform `scalarCwS`
        (∀ i ∈ T.Q_test, ∀ k < T.numSlots,
          let Δ := fun ω => (runTilePrefix T st0 initSign A_pass (k + 1) ω).recS i -
            (runTilePrefix T st0 initSign A_pass k ω).recS i
          let μ := finCondExp (tileP T) (prefixTranscript T st0 initSign A_pass k) Δ
          (∀ ω, μ ω ≤ (scalarCwS C_pre P.c_r P.C_r P.c_A P.C_A * P.w * runningMaxS T st0 initSign A_pass C_S0 k ω +
            C_errS * T.t ^ Freedman.deltaPar) / ((T.numSlots - k : ℕ) : ℝ)) ∧
          (∀ ω, |Δ ω - μ ω| ≤ C_bS * T.t ^ (100 * Freedman.sPar) * T.Mcap) ∧
          (∀ ω, finCondExp (tileP T) (prefixTranscript T st0 initSign A_pass k) (fun ω' => (Δ ω' - μ ω') ^ 2) ω ≤
            C_vS * T.t ^ (200 * Freedman.sPar) * T.Mcap ^ 2 / ((T.numSlots - k : ℕ) : ℝ))) ∧
        -- Channel 4: Passive `K_0 × K_0` probes (far martingale + close-reversal omission)
        ((∀ i ∈ T.K_0, ∀ j ∈ T.K_0, ∀ k < T.numSlots,
          let Δu := fun ω => (runTilePrefix T st0 initSign A_pass (k + 1) ω).recPassUnwFar i j -
            (runTilePrefix T st0 initSign A_pass k ω).recPassUnwFar i j
          let μu := finCondExp (tileP T) (prefixTranscript T st0 initSign A_pass k) Δu
          let Δw := fun ω => (runTilePrefix T st0 initSign A_pass (k + 1) ω).recPassWtdFar i j -
            (runTilePrefix T st0 initSign A_pass k ω).recPassWtdFar i j
          let μw := finCondExp (tileP T) (prefixTranscript T st0 initSign A_pass k) Δw
          (∀ ω, ‖μu ω‖ ≤ C_mP * T.t ^ Freedman.aStarPar / ((T.numSlots - k : ℕ) : ℝ)) ∧
          (∀ ω, ‖Δu ω - μu ω‖ ≤ C_bP * T.t ^ (Freedman.betaPar / 1000)) ∧
          (∀ ω, finCondExp (tileP T) (prefixTranscript T st0 initSign A_pass k) (fun ω' => ‖Δu ω'‖ ^ 2) ω ≤
            C_vP * T.t ^ (Freedman.betaPar / 3) / ((T.numSlots - k : ℕ) : ℝ)) ∧
          (∀ ω, ‖μw ω‖ ≤ C_mP * T.t ^ Freedman.aStarPar / ((T.numSlots - k : ℕ) : ℝ)) ∧
          (∀ ω, ‖Δw ω - μw ω‖ ≤ C_bP * T.t ^ (Freedman.betaPar / 1000)) ∧
          (∀ ω, finCondExp (tileP T) (prefixTranscript T st0 initSign A_pass k) (fun ω' => ‖Δw ω'‖ ^ 2) ω ≤
            C_vP * T.t ^ (Freedman.betaPar / 3) / ((T.numSlots - k : ℕ) : ℝ))) ∧
         (∀ i ∈ T.K_0, ∀ j ∈ T.K_0, ∀ k ≤ T.numSlots, ∀ ω,
          ‖(runTilePrefix T st0 initSign A_pass k ω).recPassUnw i j -
            (runTilePrefix T st0 initSign A_pass k ω).recPassUnwFar i j‖ < A_pass / 8 ∧
          ‖(runTilePrefix T st0 initSign A_pass k ω).recPassWtd i j -
            (runTilePrefix T st0 initSign A_pass k ω).recPassWtdFar i j‖ < A_pass / 8)) := by
  have hcr := P.hcr_pos; have hcA := P.hcA_pos
  have hCr : 0 < P.C_r := lt_of_lt_of_le hcr P.hcr_le; have hCA : 0 < P.C_A := lt_of_lt_of_le hcA P.hcA_le
  obtain ⟨t_star, lam_star, ht_pos, hlam_pos, hth⟩ := exists_tileStepSmallParams P B_cap C_pre A_pass hC_ge1 hA_ge1
  have hcw := constW_pos B_cap hC_ge1 hcr hCr hcA hCA
  have hch := constH_pos B_cap hC_ge1 hcr P.hcr_le hcA P.hcA_le
  have hcs := constS_pos B_cap hC_ge1 hcr P.hcr_le hcA P.hcA_le
  have hcp := constP_pos B_cap hC_ge1 hA_ge1 hCt_ge1 hcr P.hcr_le hcA P.hcA_le
  refine ⟨constMeanW B_cap C_pre P.c_r P.C_r P.c_A P.C_A, constVarW B_cap C_pre P.C_r P.c_A P.C_A,
    2 * constJumpW B_cap C_pre P.C_r P.c_A,
    constMeanW B_cap C_pre P.c_r P.C_r P.c_A P.C_A, constVarW B_cap C_pre P.C_r P.c_A P.C_A,
    2 * constJumpW B_cap C_pre P.C_r P.c_A,
    constMeanH B_cap C_pre P.c_r P.C_r P.c_A P.C_A, constVarH B_cap C_pre P.c_r P.C_r P.c_A P.C_A,
    2 * constJumpH B_cap C_pre P.C_r P.c_A,
    C_pre, constErrS B_cap C_pre P.c_r P.C_r P.c_A P.C_A, constVarS B_cap C_pre P.c_r P.C_r P.c_A P.C_A,
    2 * constJumpS B_cap C_pre P.c_r P.C_r P.c_A P.C_A,
    constMeanP B_cap C_pre A_pass C_tile P.c_r P.C_r P.c_A P.C_A,
    constVarP B_cap C_pre A_pass C_tile P.c_r P.C_r P.c_A P.C_A,
    2 * constJumpP C_pre A_pass P.C_r P.c_A P.C_A,
    t_star, lam_star,
    ⟨hcw.2.1, hcw.2.2, by linarith [hcw.1], hcw.2.1, hcw.2.2, by linarith [hcw.1],
     hch.2.2.1, hch.2.2.2, by linarith [hch.1], hC_ge1, hcs.2.2.2.1, hcs.2.2.2.2, by linarith [hcs.2.1],
     hcp.2.1, hcp.2.2, by linarith [hcp.1], ht_pos, hlam_pos⟩, rfl, ?_⟩
  intro H s l T st0 initSign hB hCt ht_le hlam_le hpre_all hS_init
  obtain ⟨hsm, hM_dev, hMl_le1, hR0_strip, hCpre_exp, hR0_alarm, hneum_pass, hclose_small, hfar_fn⟩ := hth T hB ht_le hlam_le
  have hfar_all : ∀ k < T.numSlots, ∀ ω, (runTilePrefix T st0 initSign A_pass k ω).stopped = false →
      let st := runTilePrefix T st0 initSign A_pass k ω
      ∀ i ∈ st.curSt.activeSet,
        ∑ x ∈ st.curSt.activeSet.filter (fun x => T.t ^ (-3 : ℝ) < (ResetGeom.torusLinfDist H.L i x : ℝ)),
          (torusSpatialWeight H.L i x) ^ 2 * ‖tilePhysH T st i x‖ ^ 2 ≤ P.C_A ^ 2 * T.t ^ 4 :=
    fun k hk ω hs => hfar_fn (hpre_all k hk ω hs)
  have hWU := step_W_U_moments st0 initSign hB hC_ge1 hpre_all hfar_all hsm
  have hH := step_H_moments st0 initSign hB hC_ge1 hpre_all hsm hM_dev
  have hS := step_S_moments st0 initSign hB hC_ge1 hpre_all hfar_all hS_init hsm hMl_le1 hR0_strip hCpre_exp
  have hP := step_passive_far_and_close_moments st0 initSign hB hCt hC_ge1 hA_ge1 hCt_ge1 hpre_all hfar_all hsm hR0_alarm hneum_pass hclose_small
  exact ⟨hWU.2.1, hWU.2.2, hH.2, hS.2, hP.2⟩

end MasterScalarChannels

end

end Anderson3D.OrdinaryTile
