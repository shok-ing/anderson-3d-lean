import Anderson3D.GapALStepK
import Anderson3D.GapALSlotK

/-!
# Part A, channel `L` in the potential norm: moments of one step

Drift, variance and size of the increment `dLN` at a state with the prestate conditions and the new
broad comparison, given the cascade bounds `CascBd`. The run is the one over the
passive set `KP T`.
-/

namespace Anderson3D.OrdinaryTile.GapAPass

open scoped BigOperators Matrix ComplexOrder Matrix.Norms.L2Operator
open Anderson3D Anderson3D.StageState Anderson3D.GapAL
open AndersonTools

noncomputable section

variable {P : ScaleParams} {H : HorizonConfig P} {s l : ℕ}

/-- `slotW` is linear in its two coefficients. -/
lemma slotW_linear {D : ℕ} {ι : Type*} (S : Finset ι) (T0 : Matrix (Fin D) (Fin D) ℂ) (P0 : Fin D → ℝ)
    (p : Fin D) (w : ι → ℝ) (c : ι → ℂ) (d : ι → ℝ) (a b : Fin D) :
    ∑ i ∈ S, w i * slotW T0 P0 p (c i) (d i) a b =
      slotW T0 P0 p (∑ i ∈ S, (w i : ℂ) * c i) (∑ i ∈ S, w i * d i) a b := by
  unfold slotW
  split_ifs with h
  · have hre : ((∑ i ∈ S, (w i : ℂ) * c i) * star (T0 a b) * T0 a p * T0 p b).re =
        ∑ i ∈ S, w i * (c i * star (T0 a b) * T0 a p * T0 p b).re := by
      rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_mul, Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [show (w i : ℂ) * c i * star (T0 a b) * T0 a p * T0 p b =
        (w i : ℂ) * (c i * star (T0 a b) * T0 a p * T0 p b) by ring, Complex.re_ofReal_mul]
    rw [hre, Finset.mul_sum, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  · simp only [mul_zero, Finset.sum_const_zero]

lemma slotW_zero {D : ℕ} (T0 : Matrix (Fin D) (Fin D) ℂ) (P0 : Fin D → ℝ) (p a b : Fin D) :
    slotW T0 P0 p 0 0 a b = 0 := by
  unfold slotW; split_ifs <;> simp

/-- Average over the bit and the next flip of the single-slot matrices. -/
lemma rieszN_slot_avg (T : TileConfig P H s l) (T0 : Matrix (PortIdx T) (PortIdx T) ℂ)
    (P0 : PortIdx T → ℝ) (p : PortIdx T) (c : Bool → Bool → ℂ) (r : ℝ) :
    (2⁻¹ : ℝ) • ∑ ξ : Bool, ∑ fl : Bool, fw P s fl • rieszN T (slotW T0 P0 p (c ξ fl) (‖c ξ fl‖ ^ 2 - r)) =
      rieszN T (slotW T0 P0 p (((2⁻¹ : ℝ) : ℂ) * ∑ ξ : Bool, ∑ fl : Bool, (fw P s fl : ℂ) * c ξ fl)
        ((2⁻¹ : ℝ) * ∑ ξ : Bool, ∑ fl : Bool, fw P s fl * ‖c ξ fl‖ ^ 2 - r)) := by
  have hw := fw_sum P s
  let w : Bool × Bool → ℝ := fun i => 2⁻¹ * fw P s i.2
  have h1 : (2⁻¹ : ℝ) • ∑ ξ : Bool, ∑ fl : Bool,
      fw P s fl • rieszN T (slotW T0 P0 p (c ξ fl) (‖c ξ fl‖ ^ 2 - r)) =
      ∑ i : Bool × Bool, w i • rieszN T (slotW T0 P0 p (c i.1 i.2) (‖c i.1 i.2‖ ^ 2 - r)) := by
    rw [Fintype.sum_prod_type, Finset.smul_sum]
    refine Finset.sum_congr rfl fun ξ _ => ?_
    rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun fl _ => smul_smul _ _ _
  rw [h1]
  simp only [← rieszN_smul]
  rw [← rieszN_sum]
  refine congrArg (rieszN T) (funext fun a => funext fun b => ?_)
  rw [slotW_linear]
  have h2 : ∑ i : Bool × Bool, (w i : ℂ) * c i.1 i.2 =
      ((2⁻¹ : ℝ) : ℂ) * ∑ ξ : Bool, ∑ fl : Bool, (fw P s fl : ℂ) * c ξ fl := by
    rw [Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ξ _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun fl _ => by dsimp only [w]; push_cast; ring
  have h3 : ∑ i : Bool × Bool, w i * (‖c i.1 i.2‖ ^ 2 - r) =
      (2⁻¹ : ℝ) * ∑ ξ : Bool, ∑ fl : Bool, fw P s fl * ‖c ξ fl‖ ^ 2 - r := by
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_bool, w] at hw ⊢
    linear_combination (-r) * hw
  rw [h2, h3]

variable [PassFam]

section Step

variable (T : TileConfig P H s l) (st0 : GlobalStageState H.L) (initSign : Torus3D H.L → Bool)
  (A_pass : ℝ) (k : ℕ) (hk : k < T.numSlots) (ω : TileOmega P H T)
  (hns : (runTilePrefix T st0 initSign A_pass k ω).stopped = false)

lemma margin_nonneg_rest (u : RestU T st0 initSign A_pass k hk ω) :
    0 ≤ ∏ c, (tileP T).margin c.1 (u c) :=
  Finset.prod_nonneg fun c _ => (tileP T).margin_nonneg c.1 (u c)

lemma dLN_terminal (idx : Fin (T.numSlots - k))
    (hkt : ((runTilePrefix T st0 initSign A_pass k ω).curSt.site
      (slotX T st0 initSign A_pass k hk ω hns idx)).kind = .terminal) (ξ : Bool)
    (u : RestU T st0 initSign A_pass k hk ω) :
    dLN T st0 initSign A_pass k (stepOverride T st0 initSign A_pass k hk ω idx ξ u) = 0 := by
  rw [dLN_eq, (((tile_step_increment_cases T st0 initSign A_pass k hk ω).2 hns idx ξ u).2.1 hkt).2,
    convN_zero]

/-- Constant of the drift. -/
def cDriftN (P : ScaleParams) (C_pre C_ward C_c1 C_c2 K_D : ℝ) : ℝ :=
  cDr P C_pre C_c1 (C_c2 + 2 * C_ward / cPmin P) * cKB P C_pre + K_D

/-- **Drift of one step.** -/
theorem dLN_drift_le {C_pre C_ward C_c1 C_c2 C_c4 C_cmax K_V K_D K_S : ℝ}
    (hCw : 0 < C_ward) (hC1 : 0 < C_c1) (hC2 : 0 < C_c2) (hC4 : 0 < C_c4) (ht1 : T.t ≤ 1)
    (hpre : TilePrestateCondKI P H T (KP T) A_pass C_pre (runTilePrefix T st0 initSign A_pass k ω))
    (hbr : BroadN T C_pre (runTilePrefix T st0 initSign A_pass k ω))
    (hcm : SlotC T (runTilePrefix T st0 initSign A_pass k ω) C_pre C_ward C_c1 C_c2 C_c4 C_cmax)
    (hcb : CascBd T st0 initSign A_pass k hk ω hns K_V K_D K_S) :
    ‖∑ idx : Fin (T.numSlots - k), (2⁻¹ : ℝ) • ∑ ξ : Bool, ∑ u : RestU T st0 initSign A_pass k hk ω,
      (∏ c, (tileP T).margin c.1 (u c)) •
        dLN T st0 initSign A_pass k (stepOverride T st0 initSign A_pass k hk ω idx ξ u)‖ ≤
      cDriftN P C_pre C_ward C_c1 C_c2 K_D * T.t ^ Freedman.aStarPar := by
  classical
  have ht_pos := T.t_pos
  have hPmin := cPmin_pos P
  set st := runTilePrefix T st0 initSign A_pass k ω with hst
  let pOf := slotP T st0 initSign A_pass k hk ω hns
  have hinj : Function.Injective pOf := slotP_inj T st0 initSign A_pass k hk ω hns
  let y := T.t ^ Freedman.aStarPar
  have hy : 0 < y := Real.rpow_pos_of_pos ht_pos _
  -- per slot: a mean weight and the reversal errors
  have hslot : ∀ idx : Fin (T.numSlots - k), ∃ (m1 : ℂ) (m2 : ℝ),
      ‖m1‖ ≤ C_c1 * Real.sqrt T.t * y ∧ |m2| ≤ (C_c2 + 2 * C_ward / cPmin P) * y ∧
      (2⁻¹ : ℝ) • ∑ ξ : Bool, ∑ u : RestU T st0 initSign A_pass k hk ω,
        (∏ c, (tileP T).margin c.1 (u c)) •
          dLN T st0 initSign A_pass k (stepOverride T st0 initSign A_pass k hk ω idx ξ u) =
      rieszN T (slotW (tilePortT T st) (tilePortP T st) (pOf idx) m1 m2) +
        (2⁻¹ : ℝ) • ∑ ξ : Bool, ∑ u : RestU T st0 initSign A_pass k hk ω,
          (∏ c, (tileP T).margin c.1 (u c)) • eN T st0 initSign A_pass k hk ω hns ξ idx u := by
    intro idx
    by_cases hkt : (st.curSt.site (slotX T st0 initSign A_pass k hk ω hns idx)).kind = .terminal
    · refine ⟨0, 0, by rw [norm_zero]; positivity, by rw [abs_zero]; positivity, ?_⟩
      have h0 := dLN_terminal T st0 initSign A_pass k hk ω hns idx hkt
      have hE0 : ∀ ξ u, eN T st0 initSign A_pass k hk ω hns ξ idx u = 0 := fun ξ u => by
        unfold eN
        refine ite_eq_right fun h => ?_
        have h1 := h.1.1
        rw [hkt] at h1; exact absurd h1 (by decide)
      have hw : slotW (tilePortT T st) (tilePortP T st) (pOf idx) 0 0 = fun _ _ => 0 :=
        funext fun a => funext fun b => slotW_zero _ _ _ a b
      simp only [h0, hE0, smul_zero, Finset.sum_const_zero, add_zero]
      rw [hw, rieszN_zero]
    · obtain ⟨⟨hD1, _⟩, c, hcL, hcR, hm1, hm2, _, _⟩ :=
        slot_data T st0 initSign A_pass k hk ω hns hC4 ht1 hpre hcm idx hkt
      have hx_act : slotX T st0 initSign A_pass k hk ω hns idx ∈ st.curSt.activeSet :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hkt⟩
      let r := tilePortP T st (pOf idx) ^ 2 / slotD T st (pOf idx)
      refine ⟨_, (2⁻¹ : ℝ) * ∑ ξ : Bool, ∑ fl : Bool, fw P s fl * ‖c ξ fl‖ ^ 2 - r, hm1, ?_, ?_⟩
      · have h1 : |r - 1| ≤ 2 * C_ward / cPmin P * y := hD1
        rw [show (2⁻¹ : ℝ) * ∑ ξ : Bool, ∑ fl : Bool, fw P s fl * ‖c ξ fl‖ ^ 2 - r =
          ((2⁻¹ : ℝ) * ∑ ξ : Bool, ∑ fl : Bool, fw P s fl * ‖c ξ fl‖ ^ 2 - 1) - (r - 1) by ring]
        exact (abs_sub _ _).trans (by linarith)
      · rw [← rieszN_slot_avg, ← smul_add, ← Finset.sum_add_distrib]
        refine congrArg _ (Finset.sum_congr rfl fun ξ _ => ?_)
        let G : Bool → Matrix (PortIdx T) (PortIdx T) ℂ := fun fl =>
          rieszN T (slotW (tilePortT T st) (tilePortP T st) (pOf idx) (c ξ fl) (‖c ξ fl‖ ^ 2 - r))
        have hmarg := (rest_prob_phys0_and_late_E2 T st0 initSign A_pass k hk ω hns idx ξ
          (slotX_mem T st0 initSign A_pass k hk ω hns idx).1 hx_act).1 G
        have hmarg' : ∑ u : RestU T st0 initSign A_pass k hk ω, (∏ c, (tileP T).margin c.1 (u c)) •
            G (omegaNextFlip T (stepOverride T st0 initSign A_pass k hk ω idx ξ u)
              (slotX T st0 initSign A_pass k hk ω hns idx)) = ∑ fl : Bool, fw P s fl • G fl := hmarg
        rw [← hmarg', ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [← smul_add]
        refine congrArg _ ?_
        by_cases hrev : RevAt T st (slotX T st0 initSign A_pass k hk ω hns idx)
            (stepOverride T st0 initSign A_pass k hk ω idx ξ u)
        · have hG : G (omegaNextFlip T (stepOverride T st0 initSign A_pass k hk ω idx ξ u)
              (slotX T st0 initSign A_pass k hk ω hns idx)) =
              rieszN T (singleSlotLWeight T st (pOf idx)
                (cId T st (slotX T st0 initSign A_pass k hk ω hns idx) true) (slotD T st (pOf idx))) := by
            dsimp only [G]
            rw [hrev.2, hcL hrev.1 ξ, singleSlot_eq_slotW hpre]
          have hE : eN T st0 initSign A_pass k hk ω hns ξ idx u =
              dLN T st0 initSign A_pass k (stepOverride T st0 initSign A_pass k hk ω idx ξ u) -
              rieszN T (singleSlotLWeight T st (pOf idx)
                (cId T st (slotX T st0 initSign A_pass k hk ω hns idx) true) (slotD T st (pOf idx))) := by
            unfold eN; exact ite_eq_left hrev
          rw [hG, hE]; abel
        · have hE : eN T st0 initSign A_pass k hk ω hns ξ idx u = 0 := by
            unfold eN; exact ite_eq_right hrev
          rw [hE, add_zero, hcR ξ u hrev, singleSlot_eq_slotW hpre]
  choose m1 m2 hm1 hm2 hsum using hslot
  let M1 : PortIdx T → ℂ := Function.extend pOf m1 0
  let M2 : PortIdx T → ℝ := Function.extend pOf m2 0
  have hM1 : ∀ p, ‖M1 p‖ ≤ C_c1 * Real.sqrt T.t * y := fun p => by
    by_cases h : ∃ i, pOf i = p
    · obtain ⟨i, rfl⟩ := h
      dsimp only [M1]; rw [hinj.extend_apply]; exact hm1 i
    · dsimp only [M1]; rw [Function.extend_apply' _ _ _ h, Pi.zero_apply, norm_zero]; positivity
  have hM2 : ∀ p, |M2 p| ≤ (C_c2 + 2 * C_ward / cPmin P) * y := fun p => by
    by_cases h : ∃ i, pOf i = p
    · obtain ⟨i, rfl⟩ := h
      dsimp only [M2]; rw [hinj.extend_apply]; exact hm2 i
    · dsimp only [M2]; rw [Function.extend_apply' _ _ _ h, Pi.zero_apply, abs_zero]; positivity
  have hideal : ∑ idx, rieszN T (slotW (tilePortT T st) (tilePortP T st) (pOf idx) (m1 idx) (m2 idx)) =
      rieszN T (idealW (tilePortT T st) (tilePortP T st) M1 M2) := by
    rw [← rieszN_sum]
    refine congrArg (rieszN T) (funext fun a => funext fun b => ?_)
    unfold idealW
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image pOf)) (fun p _ hnot => by
      have h : ¬ ∃ i, pOf i = p := fun ⟨i, hi⟩ => hnot (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, hi⟩)
      dsimp only [M1, M2]
      rw [Function.extend_apply' _ _ _ h, Function.extend_apply' _ _ _ h]
      exact slotW_zero _ _ _ _ _), Finset.sum_image fun i _ j _ h => hinj h]
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp only [M1, M2]; rw [hinj.extend_apply, hinj.extend_apply]
  have h1 := rieszN_ideal_opNorm_le hpre hbr ht1 hC1.le (by positivity) M1 M2 hM1 hM2
  have h2 : ‖(2⁻¹ : ℝ) • ∑ ξ : Bool, ∑ idx : Fin (T.numSlots - k),
      ∑ u : RestU T st0 initSign A_pass k hk ω,
        (∏ c, (tileP T).margin c.1 (u c)) • eN T st0 initSign A_pass k hk ω hns ξ idx u‖ ≤ K_D * y := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2⁻¹), Fintype.sum_bool]
    have := norm_add_le (∑ idx : Fin (T.numSlots - k), ∑ u : RestU T st0 initSign A_pass k hk ω,
        (∏ c, (tileP T).margin c.1 (u c)) • eN T st0 initSign A_pass k hk ω hns true idx u)
      (∑ idx : Fin (T.numSlots - k), ∑ u : RestU T st0 initSign A_pass k hk ω,
        (∏ c, (tileP T).margin c.1 (u c)) • eN T st0 initSign A_pass k hk ω hns false idx u)
    have ht := hcb.drift true
    have hf := hcb.drift false
    linarith
  rw [Finset.sum_congr rfl fun idx _ => hsum idx, Finset.sum_add_distrib, hideal, ← Finset.smul_sum,
    Finset.sum_comm (t := (Finset.univ : Finset Bool))]
  refine (norm_add_le _ _).trans ((add_le_add h1 h2).trans_eq ?_)
  unfold cDriftN; ring

/-- Constant of the variance. -/
def cVarN (P : ScaleParams) (C_pre C_8 C_c2 C_c4 K_V : ℝ) : ℝ :=
  cVar P C_pre * ((1 + C_c2) * cVarS P C_pre C_8 + 2 * (C_c4 + 20) * cKB P C_pre) + K_V

/-- **Variance of one step.** -/
theorem dLN_var_le {C_pre C_ward C_c1 C_c2 C_c4 C_cmax C_8 K_V K_D K_S : ℝ}
    (hC2 : 0 < C_c2) (hC4 : 0 < C_c4) (ht1 : T.t ≤ 1)
    (hpre : TilePrestateCondKI P H T (KP T) A_pass C_pre (runTilePrefix T st0 initSign A_pass k ω))
    (hbr : BroadN T C_pre (runTilePrefix T st0 initSign A_pass k ω))
    (hcm : SlotC T (runTilePrefix T st0 initSign A_pass k ω) C_pre C_ward C_c1 C_c2 C_c4 C_cmax)
    (hgram : ∀ p : PortIdx T,
      Traces.OpNormLe (Matrix.diagonal (fun i => tilePortT T (runTilePrefix T st0 initSign A_pass k ω) i p) *
          tilePortT T (runTilePrefix T st0 initSign A_pass k ω))
        (C_8 * T.t ^ ((Freedman.deltaPar / 2 + Freedman.etaPar) / 2)) ∧
      Traces.OpNormLe (Matrix.diagonal (fun i => tilePortT T (runTilePrefix T st0 initSign A_pass k ω) i p) *
          (tilePortT T (runTilePrefix T st0 initSign A_pass k ω)).map (starRingEnd ℂ))
        (C_8 * T.t ^ ((Freedman.deltaPar / 2 + Freedman.etaPar) / 2)))
    (hcb : CascBd T st0 initSign A_pass k hk ω hns K_V K_D K_S) (b : PortIdx T → ℂ) :
    ∑ idx : Fin (T.numSlots - k), (2⁻¹ : ℝ) * ∑ ξ : Bool, ∑ u : RestU T st0 initSign A_pass k hk ω,
      (∏ c, (tileP T).margin c.1 (u c)) * Traces.vecNormSq
        (dLN T st0 initSign A_pass k (stepOverride T st0 initSign A_pass k hk ω idx ξ u) *ᵥ b) ≤
      cVarN P C_pre C_8 C_c2 C_c4 K_V * T.t ^ Freedman.sPar * Traces.vecNormSq b := by
  classical
  have ht_pos := T.t_pos
  have hC_pos : 0 < C_pre := lt_of_lt_of_le one_pos hpre.hC_ge1
  have hR := cRow_pos P hC_pos
  have hKB := cKB_pos P hC_pos
  have hPm := cPm_pos P
  have hcV : 0 < cVar P C_pre := by unfold cVar; positivity
  set st := runTilePrefix T st0 initSign A_pass k ω with hst
  let pOf := slotP T st0 initSign A_pass k hk ω hns
  have hinj : Function.Injective pOf := slotP_inj T st0 initSign A_pass k hk ω hns
  let f := tInv T *ᵥ b
  let V : PortIdx T → ℝ := slotV T st (cRow P C_pre) f
  let Ed : PortIdx T → ℝ := fun p => T.t * edgeE (tilePortT T st) f p
  have hV0 : ∀ p, 0 ≤ V p := slotV_nonneg T st hR.le f
  have hEd0 : ∀ p, 0 ≤ Ed p := fun p => mul_nonneg ht_pos.le (edgeE_nonneg _ _ _)
  let z := T.t ^ (2 * Freedman.aPar - 1)
  have hz1 : 1 ≤ z := Real.one_le_rpow_of_pos_of_le_one_of_nonpos ht_pos ht1
    (by unfold Freedman.aPar; norm_num)
  let X := cVar P C_pre
  have hw1 := fw_sum P s
  have hw0 := fw_nonneg P s
  -- the slots that are not reversals
  have hslot : ∀ idx : Fin (T.numSlots - k),
      (2⁻¹ : ℝ) * ∑ ξ : Bool, ∑ u : RestU T st0 initSign A_pass k hk ω,
        (∏ c, (tileP T).margin c.1 (u c)) *
          (if RevAt T st (slotX T st0 initSign A_pass k hk ω hns idx)
              (stepOverride T st0 initSign A_pass k hk ω idx ξ u) then 0 else
            Traces.vecNormSq (dLN T st0 initSign A_pass k (stepOverride T st0 initSign A_pass k hk ω idx ξ u) *ᵥ b)) ≤
      X * ((1 + C_c2) * V (pOf idx) + 2 * (C_c4 + 20) * z * Ed (pOf idx)) := by
    intro idx
    have hrhs : 0 ≤ X * ((1 + C_c2) * V (pOf idx) + 2 * (C_c4 + 20) * z * Ed (pOf idx)) := by
      have := hV0 (pOf idx)
      have := hEd0 (pOf idx)
      positivity
    by_cases hkt : (st.curSt.site (slotX T st0 initSign A_pass k hk ω hns idx)).kind = .terminal
    · have h0 := dLN_terminal T st0 initSign A_pass k hk ω hns idx hkt
      have hv0 : Traces.vecNormSq (0 : PortIdx T → ℂ) = 0 := by simp [Traces.vecNormSq]
      simp only [h0, Matrix.zero_mulVec, hv0, ite_self, mul_zero, Finset.sum_const_zero]
      exact hrhs
    · obtain ⟨⟨_, hD2⟩, c, _, hcR, _, hm2, hm4, _⟩ :=
        slot_data T st0 initSign A_pass k hk ω hns hC4 ht1 hpre hcm idx hkt
      have hx_act : slotX T st0 initSign A_pass k hk ω hns idx ∈ st.curSt.activeSet :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hkt⟩
      let L : Prop := LateC T st (slotX T st0 initSign A_pass k hk ω hns idx)
      let r := tilePortP T st (pOf idx) ^ 2 / slotD T st (pOf idx)
      let g : Bool → Bool → ℝ := fun ξ fl => if L ∧ fl = true then 0 else
        Traces.vecNormSq (rieszN T (singleSlotLWeight T st (pOf idx) (c ξ fl) (slotD T st (pOf idx))) *ᵥ b)
      have hmarg : ∀ ξ : Bool, ∑ u : RestU T st0 initSign A_pass k hk ω,
          (∏ c, (tileP T).margin c.1 (u c)) *
          (if RevAt T st (slotX T st0 initSign A_pass k hk ω hns idx)
              (stepOverride T st0 initSign A_pass k hk ω idx ξ u) then 0 else
            Traces.vecNormSq (dLN T st0 initSign A_pass k (stepOverride T st0 initSign A_pass k hk ω idx ξ u) *ᵥ b)) =
          ∑ fl : Bool, fw P s fl * g ξ fl := fun ξ => by
        have h := (rest_prob_phys0_and_late_E2 T st0 initSign A_pass k hk ω hns idx ξ
          (slotX_mem T st0 initSign A_pass k hk ω hns idx).1 hx_act).1 (g ξ)
        simp only [smul_eq_mul] at h
        refine Eq.trans (Finset.sum_congr rfl fun u _ => congrArg _ ?_) h
        by_cases hrev : RevAt T st (slotX T st0 initSign A_pass k hk ω hns idx)
            (stepOverride T st0 initSign A_pass k hk ω idx ξ u)
        · rw [ite_eq_left hrev]; exact (ite_eq_left hrev).symm
        · rw [ite_eq_right hrev, hcR ξ u hrev]; exact (ite_eq_right hrev).symm
      have hg : ∀ ξ fl, g ξ fl ≤ X * (‖c ξ fl‖ ^ 2 * V (pOf idx) +
          2 * ((if L ∧ fl = true then 0 else ‖c ξ fl‖ ^ 4) + 4) * Ed (pOf idx)) := fun ξ fl => by
        have hv := hV0 (pOf idx)
        have he := hEd0 (pOf idx)
        by_cases hL : L ∧ fl = true
        · dsimp only [g]; rw [ite_eq_left hL, ite_eq_left hL]; positivity
        · dsimp only [g]; rw [ite_eq_right hL, ite_eq_right hL]
          refine (rieszN_single_sq_le hpre ht1 (pOf idx) (c ξ fl) (slotD T st (pOf idx)) b).trans ?_
          refine mul_le_mul_of_nonneg_left (add_le_add le_rfl (mul_le_mul_of_nonneg_right ?_ he)) hcV.le
          have h4 : r ^ 2 ≤ 4 := by
            rw [← sq_abs]; exact (pow_le_pow_left₀ (abs_nonneg _) hD2 2).trans_eq (by norm_num)
          change (‖c ξ fl‖ ^ 2 - r) ^ 2 ≤ _
          nlinarith [sq_nonneg (‖c ξ fl‖ ^ 2 + r)]
      have hsum : (2⁻¹ : ℝ) * ∑ ξ : Bool, ∑ fl : Bool, fw P s fl * g ξ fl ≤
          X * (((2⁻¹ : ℝ) * ∑ ξ : Bool, ∑ fl : Bool, fw P s fl * ‖c ξ fl‖ ^ 2) * V (pOf idx) +
            2 * (((2⁻¹ : ℝ) * ∑ ξ : Bool, ∑ fl : Bool, fw P s fl *
              (if L ∧ fl = true then 0 else ‖c ξ fl‖ ^ 4)) + 4) * Ed (pOf idx)) := by
        refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ξ _ => Finset.sum_le_sum fun fl _ =>
          mul_le_mul_of_nonneg_left (hg ξ fl) (hw0 fl)) (by norm_num)).trans_eq ?_
        simp only [Fintype.sum_bool] at hw1 ⊢
        linear_combination (8 * X * Ed (pOf idx)) * hw1
      have hta : T.t ^ Freedman.aStarPar ≤ 1 :=
        Real.rpow_le_one ht_pos.le ht1 (by unfold Freedman.aStarPar Freedman.sPar; norm_num)
      have h2 : (2⁻¹ : ℝ) * ∑ ξ : Bool, ∑ fl : Bool, fw P s fl * ‖c ξ fl‖ ^ 2 ≤ 1 + C_c2 := by
        have := mul_le_mul_of_nonneg_left hta hC2.le
        linarith [(abs_le.mp hm2).2]
      have h4 : (2⁻¹ : ℝ) * (∑ ξ : Bool, ∑ fl : Bool, fw P s fl *
          (if L ∧ fl = true then 0 else ‖c ξ fl‖ ^ 4)) + 4 ≤ (C_c4 + 20) * z := by
        have h5 : (2⁻¹ : ℝ) * (∑ ξ : Bool, ∑ fl : Bool, fw P s fl *
          (if L ∧ fl = true then 0 else ‖c ξ fl‖ ^ 4)) ≤ (C_c4 + 16) * z := hm4
        linarith
      simp only [hmarg]
      refine hsum.trans (mul_le_mul_of_nonneg_left (add_le_add
        (mul_le_mul_of_nonneg_right h2 (hV0 _)) ?_) hcV.le)
      have := mul_le_mul_of_nonneg_right h4 (hEd0 (pOf idx))
      linarith
  -- sums over the slots
  obtain ⟨v, hv⟩ := invT_split (portSite T) (tb_pos T) b
  have hE : tEnergy T f v ≤ Traces.vecNormSq b := hv
  have hE0 : 0 ≤ tEnergy T f v := splitEnergy_nonneg (portSite T) (tb_pos T) f v
  have hsub : ∀ F : PortIdx T → ℝ, (∀ p, 0 ≤ F p) → ∑ idx, F (pOf idx) ≤ ∑ p, F p := fun F hF => by
    rw [← Finset.sum_image (f := F) fun i _ j _ h => hinj h]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun p _ _ => hF p
  have hVs := (hsub V hV0).trans (sum_slotV_le hpre hbr ht1 hgram f v)
  have hEs : ∑ idx, Ed (pOf idx) ≤ T.t * (cKB P C_pre * tEnergy T f v) := by
    refine (hsub Ed hEd0).trans ?_
    dsimp only [Ed]
    rw [← Finset.mul_sum, sum_edgeE_eq]
    exact mul_le_mul_of_nonneg_left (broadN_edge_sum hpre hbr f v) ht_pos.le
  have hzt : z * T.t ≤ T.t ^ Freedman.sPar := by
    calc z * T.t = T.t ^ (2 * Freedman.aPar - 1) * T.t ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = T.t ^ (2 * Freedman.aPar) := by rw [← Real.rpow_add ht_pos]; congr 1; ring
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_ge ht_pos ht1
          (by unfold Freedman.aPar Freedman.sPar; norm_num)
  have hcS : 0 < cVarS P C_pre C_8 := by
    have := cT_pos P
    unfold cVarS; positivity
  let yy := T.t ^ Freedman.sPar
  have hyy : 0 < yy := Real.rpow_pos_of_pos ht_pos _
  have hnonrev : ∑ idx, X * ((1 + C_c2) * V (pOf idx) + 2 * (C_c4 + 20) * z * Ed (pOf idx)) ≤
      X * ((1 + C_c2) * cVarS P C_pre C_8 + 2 * (C_c4 + 20) * cKB P C_pre) * yy *
        Traces.vecNormSq b := by
    rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    have e1 := mul_le_mul_of_nonneg_left hVs (by linarith : (0 : ℝ) ≤ 1 + C_c2)
    have e2 := mul_le_mul_of_nonneg_left hEs (by positivity : (0 : ℝ) ≤ 2 * (C_c4 + 20) * z)
    have e3 := mul_le_mul_of_nonneg_right hzt
      (by positivity : 0 ≤ 2 * (C_c4 + 20) * (cKB P C_pre * tEnergy T f v))
    have e4 := mul_le_mul_of_nonneg_left hE
      (by positivity : 0 ≤ ((1 + C_c2) * cVarS P C_pre C_8 + 2 * (C_c4 + 20) * cKB P C_pre) * yy)
    have e5 : (1 + C_c2) * ∑ idx, V (pOf idx) + 2 * (C_c4 + 20) * z * ∑ idx, Ed (pOf idx) ≤
        ((1 + C_c2) * cVarS P C_pre C_8 + 2 * (C_c4 + 20) * cKB P C_pre) * yy *
          Traces.vecNormSq b := by linarith
    exact (mul_le_mul_of_nonneg_left e5 hcV.le).trans_eq (by ring)
  -- reversals
  have hrevs : (2⁻¹ : ℝ) * ∑ ξ : Bool, ∑ idx : Fin (T.numSlots - k),
      ∑ u : RestU T st0 initSign A_pass k hk ω, (∏ c, (tileP T).margin c.1 (u c)) *
        (if RevAt T st (slotX T st0 initSign A_pass k hk ω hns idx)
            (stepOverride T st0 initSign A_pass k hk ω idx ξ u) then
          Traces.vecNormSq (dLN T st0 initSign A_pass k (stepOverride T st0 initSign A_pass k hk ω idx ξ u) *ᵥ b)
        else 0) ≤ K_V * yy * Traces.vecNormSq b := by
    rw [Fintype.sum_bool]
    have h1 := hcb.var true b
    have h2 := hcb.var false b
    linarith
  have hdec : ∑ idx : Fin (T.numSlots - k), (2⁻¹ : ℝ) * ∑ ξ : Bool, ∑ u : RestU T st0 initSign A_pass k hk ω,
      (∏ c, (tileP T).margin c.1 (u c)) * Traces.vecNormSq
        (dLN T st0 initSign A_pass k (stepOverride T st0 initSign A_pass k hk ω idx ξ u) *ᵥ b) =
      ∑ idx : Fin (T.numSlots - k), (2⁻¹ : ℝ) * ∑ ξ : Bool, ∑ u : RestU T st0 initSign A_pass k hk ω,
        (∏ c, (tileP T).margin c.1 (u c)) *
          (if RevAt T st (slotX T st0 initSign A_pass k hk ω hns idx)
              (stepOverride T st0 initSign A_pass k hk ω idx ξ u) then 0 else
            Traces.vecNormSq (dLN T st0 initSign A_pass k (stepOverride T st0 initSign A_pass k hk ω idx ξ u) *ᵥ b)) +
      (2⁻¹ : ℝ) * ∑ ξ : Bool, ∑ idx : Fin (T.numSlots - k),
        ∑ u : RestU T st0 initSign A_pass k hk ω, (∏ c, (tileP T).margin c.1 (u c)) *
          (if RevAt T st (slotX T st0 initSign A_pass k hk ω hns idx)
              (stepOverride T st0 initSign A_pass k hk ω idx ξ u) then
            Traces.vecNormSq (dLN T st0 initSign A_pass k (stepOverride T st0 initSign A_pass k hk ω idx ξ u) *ᵥ b)
          else 0) := by
    rw [Finset.sum_comm (s := (Finset.univ : Finset Bool)), Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun idx _ => ?_
    rw [← mul_add, ← Finset.sum_add_distrib]
    refine congrArg _ (Finset.sum_congr rfl fun ξ _ => ?_)
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [← mul_add]
    refine congrArg _ ?_
    split_ifs <;> simp
  rw [hdec]
  have h1 := (Finset.sum_le_sum fun idx (_ : idx ∈ Finset.univ) => hslot idx).trans hnonrev
  refine (add_le_add h1 hrevs).trans_eq ?_
  unfold cVarN; ring

/-- Constant of the size of a step. -/
def cStepN (P : ScaleParams) (C_pre C_cmax K_S : ℝ) : ℝ := max (cStep P C_pre (max C_cmax 2)) K_S

/-- **Size of one step**, and Hermitian symmetry. -/
theorem dLN_step_le {C_pre C_ward C_c1 C_c2 C_c4 C_cmax K_V K_D K_S : ℝ} (hC4 : 0 < C_c4)
    (ht1 : T.t ≤ 1)
    (hpre : TilePrestateCondKI P H T (KP T) A_pass C_pre (runTilePrefix T st0 initSign A_pass k ω))
    (hbr : BroadN T C_pre (runTilePrefix T st0 initSign A_pass k ω))
    (hcm : SlotC T (runTilePrefix T st0 initSign A_pass k ω) C_pre C_ward C_c1 C_c2 C_c4 C_cmax)
    (hcb : CascBd T st0 initSign A_pass k hk ω hns K_V K_D K_S)
    (idx : Fin (T.numSlots - k)) (ξ : Bool) (u : RestU T st0 initSign A_pass k hk ω) :
    let Δ := dLN T st0 initSign A_pass k (stepOverride T st0 initSign A_pass k hk ω idx ξ u)
    Δᴴ = Δ ∧ ‖Δ‖ ≤ cStepN P C_pre C_cmax K_S * T.t ^ Freedman.sPar := by
  intro Δ
  have ht_pos := T.t_pos
  have hy : 0 < T.t ^ Freedman.sPar := Real.rpow_pos_of_pos ht_pos _
  have hC_pos : 0 < C_pre := lt_of_lt_of_le one_pos hpre.hC_ge1
  have hM : (0 : ℝ) ≤ max C_cmax 2 := le_trans (by norm_num) (le_max_right _ _)
  have hcs : 0 ≤ cStep P C_pre (max C_cmax 2) := by
    have := cRow_pos P hC_pos
    have := cPm_pos P
    unfold cStep; positivity
  have hcN : 0 ≤ cStepN P C_pre C_cmax K_S := hcs.trans (le_max_left _ _)
  by_cases hkt : ((runTilePrefix T st0 initSign A_pass k ω).curSt.site
      (slotX T st0 initSign A_pass k hk ω hns idx)).kind = .terminal
  · have h0 : Δ = 0 := dLN_terminal T st0 initSign A_pass k hk ω hns idx hkt ξ u
    rw [h0]
    exact ⟨Matrix.conjTranspose_zero, by rw [norm_zero]; positivity⟩
  by_cases hrev : RevAt T (runTilePrefix T st0 initSign A_pass k ω)
      (slotX T st0 initSign A_pass k hk ω hns idx) (stepOverride T st0 initSign A_pass k hk ω idx ξ u)
  · have h := hcb.step idx ξ u hrev
    exact ⟨h.1, h.2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hy.le)⟩
  · obtain ⟨⟨_, hD2⟩, c, _, hcR, _, _, _, hpt⟩ :=
      slot_data T st0 initSign A_pass k hk ω hns hC4 ht1 hpre hcm idx hkt
    have h0 := hcR ξ u hrev
    have h1 : Δ = _ := h0
    rw [h1]
    refine ⟨rieszN_isHermitian T fun a b => ?_, ?_⟩
    · rw [singleSlot_eq_slotW hpre]
      exact slotW_symm (portBd_of_pre hpre ht1).sym _ _ _ a b
    · exact (rieszN_single_opNorm_le hpre hbr ht1 hM _ _ _ (hpt ξ _ hrev) hD2).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) hy.le)

end Step

end

end Anderson3D.OrdinaryTile.GapAPass
